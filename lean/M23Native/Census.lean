/-
Compiled enumeration of a group given by a stabilizer chain.

The census of the elements of `M₂₃` visits all `10 200 960` elements.  That is too much for
the kernel, so the count is evaluated by compiled code (`native_decide`) and the theorems
that use it depend on the correctness of the Lean compiler.  The functions that are
evaluated in this way are the ones in this file, and nothing else.

This file has no imports.  The library that contains it is compiled to native code
(`precompileModules` in `lakefile.toml`).  What the functions compute is proved in
`M23.Census`.

A permutation of `{0, …, 22}` is stored here as the array of its values.  (The codes of
`M23.Kit.Code` are single numbers with 115 binary digits; composing them costs a few
microseconds even in compiled code, composing arrays much less.)
-/

namespace M23.Native

/-- Composition: the array of `i ↦ a (b i)`. -/
def comp (a b : Array Nat) : Array Nat := b.map fun j => a.getD j 0

/-- The sum of `w` over the products `a * e₁ * e₂ * ⋯`, with one factor `eᵢ` from each
list in order. -/
def sumProds (w : Array Nat → Nat) : List (List (Array Nat)) → Array Nat → Nat
  | [], a => w a
  | T :: rest, a => T.foldl (fun acc e => acc + sumProds w rest (comp a e)) 0

/-- Follow the cycle of `i` from the point `p`, reached after `k` steps: the answer is the
number of steps after which the cycle returns to `i`. -/
def periodAux (a : Array Nat) (i : Nat) : Nat → Nat → Nat → Nat
  | 0, _, k => k
  | fuel + 1, p, k => bif Nat.beq p i then k else periodAux a i fuel (a.getD p 0) (k + 1)

/-- The length of the cycle through `i`. -/
def period (a : Array Nat) (i : Nat) : Nat := periodAux a i 23 (a.getD i 0) 1

/-- For `j = 0, …, 23`, the number of entries of the list equal to `j`. -/
def tally (ps : List Nat) : List Nat := (List.range 24).map fun j => ps.countP (Nat.beq j)

/-- The entry `j` of the profile, for `j = 0, …, 23`, is the number of points that lie on
a cycle of length `j`. -/
def profile (a : Array Nat) : List Nat := tally ((List.range 23).map (period a))

/-- Equality of two lists of numbers. -/
def eqList : List Nat → List Nat → Bool
  | [], [] => true
  | x :: l, y :: m => Nat.beq x y && eqList l m
  | _, _ => false

/-- The position of the first entry of the list equal to `l`; the length of the list if
there is none. -/
def indexOf (l : List Nat) : List (List Nat) → Nat
  | [] => 0
  | t :: ts => bif eqList l t then 0 else indexOf l ts + 1

/-- The permutation maps the set with mask `m` and list of points `pts` into itself. -/
def stable (a : Array Nat) (m : Nat) (pts : List Nat) : Bool :=
  pts.all fun p => Nat.testBit m (a.getD p 0)

/-- The number of sets of the list that the permutation maps to themselves. -/
def fixCount (a : Array Nat) (S : List (Nat × List Nat)) : Nat :=
  S.countP fun s => stable a s.1 s.2

/-- The bucket of a permutation: the position of its profile in the list `targets`, if it
maps as many sets of the first family to themselves as of the second; the number
`targets.length + 1` if not. -/
def bucket (A B : List (Nat × List Nat)) (targets : List (List Nat)) (a : Array Nat) : Nat :=
  bif Nat.beq (fixCount a A) (fixCount a B) then indexOf (profile a) targets
  else targets.length + 1

/-- One unit in the counter of the bucket; the counters are the digits in base `2 ^ 32`. -/
def weight (A B : List (Nat × List Nat)) (targets : List (List Nat)) (a : Array Nat) : Nat :=
  Nat.shiftLeft 1 (32 * bucket A B targets a)

/-- The census: the counters of all buckets, over all products of table entries. -/
def census (tabs : List (List (Array Nat))) (A B : List (Nat × List Nat))
    (targets : List (List Nat)) : Nat :=
  sumProds (weight A B targets) tabs (Array.range 23)

end M23.Native
