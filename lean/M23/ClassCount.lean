/-
The compiled counts for Nielsen classes and centralizers.

This file contains two statements that are not checked by the kernel; they are evaluated
by compiled code (`native_decide`), each over the `10 200 960` elements of `M₂₃`.

* `ncensus_eq`: the counters of `M23.Native.nCensus` for `x = g₂`, `y = g₃`.  An element
  `h` is counted by the cycle type of `g₂ * h * g₃ * h⁻¹` (six types) and by the test for
  a real structure.
* `cen_eq`: for `g₁`, `g₂` and the nine permutations of `M23.Data.classRepL`, the number
  of elements of `M₂₃` that commute with it.

What the functions compute is proved, by the kernel, in `M23.Kit.Count`, `M23.ClassReps`
and `M23.ClassVectors`.
-/
import M23.Kit.Count
import M23.CensusCount
import M23.Data.Classes23
import M23.Data.ClassReps
import M23.Data.Generators

namespace Mathieu

open M23.Kit M23.Data M23.Native

/-- The arrays of the powers `g₂ ^ k`, `k < 23`. -/
def powsL : List (Array ℕ) := (List.range 23).map fun k => digs (powCode c2 k)

/-- The cycle types of the classes 3A, 4A, 5A, 6A, 8A, 2A. -/
def typesN : List (List ℕ) :=
  [[3, 3, 3, 3, 3, 3], [4, 4, 4, 4, 2, 2], [5, 5, 5, 5], [6, 6, 3, 3, 2, 2], [8, 8, 4, 2],
    [2, 2, 2, 2, 2, 2, 2, 2]]

/-- Their profiles. -/
def targetsN : List (List ℕ) := typesN.map profOf

/-- The code of an element `u` of `M₂₃` with `u g₂ u⁻¹ = g₃⁻¹`. -/
def uCode : ℕ := (conj23L.getD 21 idPair).1

/-- The expected counters.  Positions `0, …, 5`: the elements `h` for which
`g₂ h g₃ h⁻¹` has the cycle type of 3A, 4A, 5A, 6A, 8A, 2A and the triple has no real
structure; position `6`: all other cycle types; positions `7, …, 12`: the same six cycle
types, with a real structure. -/
def bucketsN : List ℕ :=
  [62422, 326922, 735310, 825240, 1201888, 2116, 6959777, 8464, 22218, 16928, 38088, 0, 1587]

/-- **Compiled count** of the elements `h` of `M₂₃` by the cycle type of
`g₂ h g₃ h⁻¹` and the test for a real structure. -/
theorem ncensus_eq :
    nCensus (rows chain) (digs c2) (digs c3) (digs uCode) powsL targetsN = pack bucketsN := by
  native_decide

/-- The code of the `j`-th permutation whose centralizer is counted: `g₁`, `g₂`, then the
entries of `classRepL`. -/
def cenCode (j : ℕ) : ℕ :=
  if j = 0 then c1 else if j = 1 then c2 else (classRepL.getD (j - 2) idPair).1

/-- The arrays of these eleven permutations. -/
def cenL : List (Array ℕ) := (List.range 11).map fun j => digs (cenCode j)

/-- The expected orders of the centralizers in `M₂₃` of `g₁`, `g₂` and of the
representatives of 3A, 4A, 5A, 6A, 8A, 7A, 11A, 14A, 15A. -/
def cenCounts : List ℕ := [2688, 23, 180, 32, 15, 12, 8, 14, 11, 14, 15]

/-- **Compiled count** of the elements of `M₂₃` that commute with each of the eleven
permutations. -/
theorem cen_eq : cenCensus (rows chain) cenL = pack cenCounts := by
  native_decide

end Mathieu
