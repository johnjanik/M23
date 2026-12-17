/-
Compiled enumeration for the class vectors of Result F.

As in `M23Native.Census`, the functions of this file are evaluated by compiled code
(`native_decide`) over the `10 200 960` elements of `M₂₃`; what they compute is proved in
`M23.Kit.Orbit` and `M23.ClassVecSearch`.

* `trans2` tests whether two permutations generate a transitive group, by closing the orbit
  of the point `0` under them (a 23-bit mask, at most 23 steps).
* `vCensus` counts the elements `h` by the cycle type of `y * (h * z * h⁻¹)` among a list of
  targets, by the transitivity of `⟨y, h z h⁻¹⟩`, and by a test for real structures whose
  candidates are `h * u * P` (when `rel`) or `u * P`, for `P` in a list.  The number of fixed
  points, the points `h j` with `y (h (z j)) = h j`, is computed first, without inverting `h`;
  when no target has that many fixed points, the cycle type is not computed.
-/
import M23Native.Classes

namespace M23.Native

/-- The points `i` of the list that lie in the mask `m` contribute their images under the
arrays `a` and `b` to the mask `acc`. -/
def stepAux (a b : Array Nat) (m : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | i :: is, acc => stepAux a b m is
      (bif Nat.testBit m i then acc ||| (1 <<< a.getD i 0) ||| (1 <<< b.getD i 0) else acc)

/-- One step of the orbit closure: the mask `m` with the images of its points. -/
def stepMask (a b : Array Nat) (m : Nat) : Nat := stepAux a b m (List.range 23) m

/-- The orbit closure from the mask `m`, in at most `fuel` steps, stopping at a fixed point. -/
def orbAux (a b : Array Nat) : Nat → Nat → Nat
  | 0, m => m
  | fuel + 1, m => bif Nat.beq (stepMask a b m) m then m else orbAux a b fuel (stepMask a b m)

/-- `⟨a, b⟩` is transitive on the 23 points: the orbit of `0` is everything. -/
def trans2 (a b : Array Nat) : Bool := Nat.beq (orbAux a b 23 1) 8388607

/-- The number of points fixed by `y * (h * z * h⁻¹)`: the points `h j` with
`y (h (z j)) = h j`. -/
def fixConj (y z h : Array Nat) : Nat :=
  (List.range 23).countP fun j => Nat.beq (y.getD (h.getD (z.getD j 0) 0) 0) (h.getD j 0)

/-- The bucket of `h`.  Let `c = h z h⁻¹`, `p = y c`, and `j` the position of the profile of
`p` among the targets.  The bucket is `j`, or `j + targets.length + 1` when the real test holds,
when `j < targets.length` and `⟨y, c⟩` is transitive; otherwise `targets.length`.  When no
target has as many fixed points as `p`, the bucket is `targets.length` at once. -/
def vBucket (y z u : Array Nat) (pows : List (Array Nat)) (rel : Bool)
    (targets : List (List Nat)) (h : Array Nat) : Nat :=
  let f := fixConj y z h
  bif targets.any (fun t => Nat.beq (t.getD 1 0) f) then
    let c := comp h (comp z (invA h))
    let p := comp y c
    let j := indexOf (profile p) targets
    bif Nat.blt j targets.length && trans2 y c then
      (bif realTest p (bif rel then comp h u else u) pows then j + targets.length + 1 else j)
    else targets.length
  else targets.length

/-- One unit in the counter of the bucket; the counters are the digits in base `2 ^ 32`. -/
def vWeight (y z u : Array Nat) (pows : List (Array Nat)) (rel : Bool)
    (targets : List (List Nat)) (h : Array Nat) : Nat :=
  Nat.shiftLeft 1 (32 * vBucket y z u pows rel targets h)

/-- The counters of all buckets, over all products of table entries. -/
def vCensus (tabs : List (List (Array Nat))) (y z u : Array Nat) (pows : List (Array Nat))
    (rel : Bool) (targets : List (List Nat)) : Nat :=
  sumProds (vWeight y z u pows rel targets) tabs (Array.range 23)

end M23.Native
