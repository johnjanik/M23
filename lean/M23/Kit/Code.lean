/-
Permutations of 23 points as natural numbers.

A map `f` from `{0, …, 22}` to itself is stored as the number whose `i`-th digit in
base 32 is `f i`.  The functions in this file are the whole of what the Lean kernel has
to evaluate in the finite checks of this project (`decide +kernel`).  They use only
structural recursion and the arithmetic on numerals that the kernel performs with
big-number arithmetic.

This file has no imports.  `M23.Kit.Perm` relates these numbers to `Equiv.Perm (Fin 23)`
and `M23.Kit.Chain` proves what the tests below establish.
-/

namespace M23.Kit

/-- The `i`-th base 32 digit of `x`: the image of `i` under the map coded by `x`. -/
def ap (x i : Nat) : Nat := Nat.land (Nat.shiftRight x (Nat.mul 5 i)) 31

/-- Horner's rule: `horner f k acc` has the digits `f 0, …, f (k-1)` followed by the
digits of `acc`. -/
def horner (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => horner f k (Nat.add (Nat.shiftLeft acc 5) (f k))

/-- Composition, as a specification: the code of `x ∘ y`. -/
def compSpec (x y : Nat) : Nat := horner (fun i => ap x (ap y i)) 23 0

/-- Composition, written out: this is `compSpec` with the recursion unfolded, which the
kernel evaluates about four times faster. -/
def comp (x y : Nat) : Nat :=
  Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft 0 5) (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 110) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 105) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 100) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 95) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 90) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 85) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 80) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 75) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 70) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 65) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 60) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 55) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 50) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 45) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 40) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 35) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 30) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 25) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 20) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 15) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 10) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 5) 31))) 31)) 5)
    (Nat.land (Nat.shiftRight x (Nat.mul 5 (Nat.land (Nat.shiftRight y 0) 31))) 31)

theorem comp_eq_compSpec (x y : Nat) : comp x y = compSpec x y := rfl

-- The elaborator never needs to look inside `comp`; the kernel is not affected.
attribute [irreducible] comp

/-- The code of the identity. -/
def idCode : Nat := 29435622565346244453937714881988640

theorem idCode_eq : idCode = horner (fun i => i) 23 0 := by decide

/-- `x` and `y` are the codes of two mutually inverse permutations of `{0, …, 22}`, and
neither has digits beyond the 23rd. -/
def isInvPair (x y : Nat) : Bool :=
  Nat.beq x (horner (ap x) 23 0) && Nat.beq y (horner (ap y) 23 0) &&
    (List.range 23).all fun i =>
      Nat.blt (ap x i) 23 && Nat.blt (ap y i) 23 && Nat.beq (ap y (ap x i)) i &&
        Nat.beq (ap x (ap y i)) i

/-- A permutation together with its inverse. -/
abbrev Pair := Nat × Nat

/-- The pair of the identity. -/
def idPair : Pair := (idCode, idCode)

/-- The pair itself, or the pair of the inverse. -/
def pick (e : Pair) (inverted : Bool) : Pair := if inverted then (e.2, e.1) else e

/-- The pair of the product. -/
def mulPair (e f : Pair) : Pair := (comp e.1 f.1, comp f.2 e.2)

/-- Membership in a list of pairs. -/
def memPair (e : Pair) (l : List Pair) : Bool :=
  l.any fun f => Nat.beq e.1 f.1 && Nat.beq e.2 f.2

/-- One step of a straight-line program: the product of two earlier entries, each
possibly inverted. -/
abbrev Instr := Nat × Bool × Nat × Bool

/-- Run a straight-line program, appending one entry for each instruction. -/
def run : List Instr → List Pair → List Pair
  | [], acc => acc
  | (i, fi, j, fj) :: prog, acc =>
    run prog (acc ++ [mulPair (pick (acc.getD i idPair) fi) (pick (acc.getD j idPair) fj)])

/-- Apply the map coded by `x` to the point `pt`, `k` times. -/
def iterAp (x : Nat) : Nat → Nat → Nat
  | 0, pt => pt
  | k + 1, pt => ap x (iterAp x k pt)

/-- `dlog` lists, for each point `i`, an exponent `k` with `x^k 0 = i`.  When this holds
the map coded by `x` is a single cycle through all 23 points. -/
def isDlog (x : Nat) (dlog : List Nat) : Bool :=
  (List.range 23).all fun i => Nat.beq (iterAp x (dlog.getD i 0) 0) i

/-- The code of the map sending `d^k 0` to `w^k 0`, where `dlog` is as in `isDlog` for
`d`.  If `w` is conjugate to `d`, this is the conjugating permutation that fixes `0`. -/
def canon (dlog : List Nat) (w : Nat) : Nat :=
  horner (fun i => iterAp w (dlog.getD i 0) 0) 23 0

/-- The conjugate `g x g⁻¹`, given the codes of `g` and of `g⁻¹`. -/
def conjBy (g : Pair) (x : Nat) : Nat := comp (comp g.1 x) g.2

/-- Membership in a list of numbers. -/
def memNat (x : Nat) (l : List Nat) : Bool := l.any fun y => Nat.beq x y

/-- One printed cycle `(a₁ a₂ … a_k)`, with points numbered from 1 and read in the
right-action convention of the papers (`a₁` goes to `a₂`).  The map coded by `x` is the
inverse function, so it sends `a₂` to `a₁`, …, and `a₁` to `a_k`. -/
def printedCycle (x first : Nat) : List Nat → Bool
  | [] => true
  | [a] => Nat.beq (ap x (first - 1)) (a - 1)
  | a :: b :: rest => Nat.beq (ap x (b - 1)) (a - 1) && printedCycle x first (b :: rest)

/-- `x` is the code of the permutation printed as the given product of disjoint cycles:
each cycle is as in `printedCycle`, and the points in no cycle are fixed. -/
def printed (x : Nat) (cycles : List (List Nat)) : Bool :=
  cycles.all (fun c => printedCycle x (c.headD 0) c) &&
    (List.range 23).all fun i => memNat (i + 1) cycles.flatten || Nat.beq (ap x i) i

/-- One level of a stabilizer chain.

* `b` is the base point of the level;
* `own` lists the strong generators that fix the earlier base points and move `b`;
* `prog` is a straight-line program that produces the transversal from the strong
  generators of this level and of the later ones (a Schreier tree);
* `tab` has, at position `p`, either nothing or a permutation sending `b` to `p`. -/
structure Level where
  b : Nat
  own : List Pair
  prog : List Instr
  tab : List (Option Pair)

/-- The strong generators of a chain: those of every level. -/
def gens : List Level → List Pair
  | [] => []
  | L :: rest => L.own ++ gens rest

/-- The entries of the table of a level. -/
def Level.entries (L : Level) : List Pair := L.tab.filterMap id

/-- The number of entries of the table of a level among the positions `0, …, 22`. -/
def Level.size (L : Level) : Nat :=
  (List.range 23).countP fun p => (L.tab.getD p none).isSome

/-- Strip a number through the chain.  The answer is `true` exactly when the number is a
product of table entries, one from each level in order. -/
def sift : List Level → Nat → Bool
  | [], x => Nat.beq x idCode
  | L :: rest, x =>
    match L.tab.getD (ap x L.b) none with
    | none => false
    | some e => sift rest (comp e.2 x)

/-- Every entry of a table sits at the position of the image of the base point.
The second argument is the position of the head of the list. -/
def tabOK (b : Nat) : List (Option Pair) → Nat → Bool
  | [], _ => true
  | none :: t, p => tabOK b t (p + 1)
  | some e :: t, p => Nat.beq (ap e.1 b) p && tabOK b t (p + 1)

/-- The tests on one level `L` of a chain, `rest` being the later levels. -/
def Level.ok (L : Level) (rest : List Level) : Bool :=
  -- the base point is a point
  Nat.blt L.b 23 &&
  -- each table entry sends the base point to its position
  tabOK L.b L.tab 0 &&
  -- the entry at the base point is the identity
  (match L.tab.getD L.b none with
    | some e => Nat.beq e.1 idCode && Nat.beq e.2 idCode
    | none => false) &&
  -- the strong generators of the later levels fix the base point
  (gens rest).all (fun e => Nat.beq (ap e.1 L.b) L.b) &&
  -- the table entries are products of strong generators of this and later levels
  L.entries.all (fun e => memPair e (run L.prog (idPair :: gens (L :: rest)))) &&
  -- a strong generator times a table entry strips to the identity
  (gens (L :: rest)).all fun s => L.entries.all fun u => sift (L :: rest) (comp s.1 u.1)

/-- The tests on a chain. -/
def wf : List Level → Bool
  | [] => true
  | L :: rest => L.ok rest && wf rest

/-- The code of the `n`-th power. -/
def powCode (x : Nat) : Nat → Nat
  | 0 => idCode
  | n + 1 => comp x (powCode x n)

/-- The codes of all products of table entries, one from each level in order. -/
def allProds : List Level → List Nat
  | [] => [idCode]
  | L :: rest => L.entries.flatMap fun e => (allProds rest).map (comp e.1)

/-- The list is strictly increasing. -/
def sortedLt : List Nat → Bool
  | a :: b :: rest => Nat.blt a b && sortedLt (b :: rest)
  | _ => true

/-- The products of consecutive pairs of entries of a list of permutations, each entry
carrying a number. -/
def pairProds : List (Pair × Nat) → List Nat
  | a :: b :: rest => comp a.1.1 b.1.1 :: pairProds rest
  | _ => []

/-- The tests on an entry `((x, y), k)`: `x` and `y` are the codes of two mutually inverse
permutations, `x` strips to the identity through the chain, it fixes the point `0`, its
`k`-th power is the identity, and `k` is odd. -/
def oddOK (Ls : List Level) (q : Pair × Nat) : Bool :=
  isInvPair q.1.1 q.1.2 && sift Ls q.1.1 && Nat.beq (ap q.1.1 0) 0 &&
    Nat.beq (powCode q.1.1 q.2) idCode && Nat.beq (Nat.mod q.2 2) 1

/-- The list `a, g a g⁻¹, g² a g⁻², …` with `n` terms. -/
def conjOrbit (g : Pair) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, a => a :: conjOrbit g n (conjBy g a)

/-- A binary tree of numbers. -/
inductive Tree where
  | leaf : Tree
  | node : Tree → Nat → Tree → Tree

/-- The numbers in a tree. -/
def Tree.toList : Tree → List Nat
  | .leaf => []
  | .node l k r => l.toList ++ k :: r.toList

/-- Look for `x`, going left when `x` is below the key and right when it is above.
Whatever the shape of the tree, the answer `true` is given only for numbers in it. -/
def Tree.mem (x : Nat) : Tree → Bool
  | .leaf => false
  | .node l k r => bif Nat.blt x k then l.mem x else bif Nat.blt k x then r.mem x else true

/-- A test holds for all numbers in a tree. -/
def Tree.all (p : Nat → Bool) : Tree → Bool
  | .leaf => true
  | .node l k r => l.all p && (p k && r.all p)

end M23.Kit
