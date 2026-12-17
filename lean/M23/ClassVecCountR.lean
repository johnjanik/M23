/-
The compiled count for the rational class vectors of Result F.

This file contains one statement that is not checked by the kernel; it is evaluated by
compiled code (`native_decide`) over the `10 200 960` elements of `M₂₃`, once for each of the
nine searches `5, …, 13` of `M23.Data.ClassVec`, the rational class vectors.  The five other
searches are in `M23.ClassVecCount`; the two files build in parallel.

* `vcensus_eq_r`: the counters of `M23.Native.vCensus`.  An element `h` is counted by the cycle
  type of `y * h * z * h⁻¹` among the classes `C₁` of the search, by the transitivity of
  `⟨y, h z h⁻¹⟩`, and by the test for a real structure.

What the functions compute is proved, by the kernel, in `M23.Kit.Orbit`, `M23.Kit.Count` and
`M23.ClassVecSearch`; the theorems of Result F are in `M23.ClassVectorsAll`.
-/
import M23.Kit.Orbit
import M23.Kit.Count
import M23.CensusCount
import M23.Data.ClassVec

namespace Mathieu

open M23.Kit M23.Data M23.Native

/-- **Compiled count** of the elements `h` of `M₂₃`, for the searches `5, …, 13`. -/
theorem vcensus_eq_r :
    (List.range' 5 9).all (fun i => Nat.beq
      (vCensus (rows chain) (digs (vecY.getD i idPair).1) (digs (vecZ.getD i idPair).1)
        (digs (vecU.getD i idPair).1) ((vecCen.getD i []).map fun e => digs e.1)
        (vecRel.getD i false) ((vecTypes.getD i []).map profOf))
      (pack (vecBuckets.getD i []))) = true := by
  native_decide

end Mathieu
