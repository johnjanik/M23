/-
Compiled enumerations for Nielsen classes and centralizers.

As in `M23Native.Census`, the functions of this file are evaluated by compiled code
(`native_decide`) over the `10 200 960` elements of `M₂₃`; what they compute is proved in
`M23.ClassCount`.

* `nCensus` counts the elements `h` by the cycle type of `x * (h * y * h⁻¹)`, for two
  fixed permutations `x`, `y`, and by a test for real structures.
* `cenCensus` counts, for each permutation of a list, the elements that commute with it.
-/
import M23Native.Census

namespace M23.Native

/-- The position below `k` at which the array has the value `v`; `0` if there is none. -/
def findIdx (a : Array Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bif Nat.beq (a.getD k 0) v then k else findIdx a v k

/-- The inverse permutation. -/
def invA (a : Array Nat) : Array Nat := (Array.range 23).map fun i => findIdx a i 23

/-- `p * (hu * P) * p = hu * P`, tested at every point. -/
def inverts (p hu P : Array Nat) : Bool :=
  (List.range 23).all fun i =>
    Nat.beq (p.getD (hu.getD (P.getD (p.getD i 0) 0) 0) 0) (hu.getD (P.getD i 0) 0)

/-- One of the permutations `hu * P`, with `P` in the list, is inverted by `p`. -/
def realTest (p hu : Array Nat) (pows : List (Array Nat)) : Bool :=
  pows.any fun P => inverts p hu P

/-- The bucket of `h`.  Let `p = x * h * y * h⁻¹` and let `j` be the position of the
profile of `p` in the list `targets`.  The bucket is `j`, or `j + targets.length + 1`
when `j < targets.length` and the real test holds for `p` and `h * u`. -/
def nBucket (x y u : Array Nat) (pows : List (Array Nat)) (targets : List (List Nat))
    (h : Array Nat) : Nat :=
  bif Nat.blt (indexOf (profile (comp x (comp h (comp y (invA h))))) targets) targets.length
  then
    (bif realTest (comp x (comp h (comp y (invA h)))) (comp h u) pows then
      indexOf (profile (comp x (comp h (comp y (invA h))))) targets + targets.length + 1
    else indexOf (profile (comp x (comp h (comp y (invA h))))) targets)
  else targets.length

/-- One unit in the counter of the bucket; the counters are the digits in base `2 ^ 32`. -/
def nWeight (x y u : Array Nat) (pows : List (Array Nat)) (targets : List (List Nat))
    (h : Array Nat) : Nat :=
  Nat.shiftLeft 1 (32 * nBucket x y u pows targets h)

/-- The counters of all buckets, over all products of table entries. -/
def nCensus (tabs : List (List (Array Nat))) (x y u : Array Nat) (pows : List (Array Nat))
    (targets : List (List Nat)) : Nat :=
  sumProds (nWeight x y u pows targets) tabs (Array.range 23)

/-- `h * x = x * h`, tested at every point. -/
def commutes (h x : Array Nat) : Bool :=
  (List.range 23).all fun i => Nat.beq (h.getD (x.getD i 0) 0) (x.getD (h.getD i 0) 0)

/-- One digit in base `2 ^ 32` for each permutation of the list: `1` when `h` commutes
with it. -/
def flagSum (h : Array Nat) : List (Array Nat) → Nat
  | [] => 0
  | x :: xs => (bif commutes h x then 1 else 0) + 2 ^ 32 * flagSum h xs

/-- For each permutation of the list, the number of products of table entries that
commute with it, as digits in base `2 ^ 32`. -/
def cenCensus (tabs : List (List (Array Nat))) (xs : List (Array Nat)) : Nat :=
  sumProds (fun h => flagSum h xs) tabs (Array.range 23)

end M23.Native
