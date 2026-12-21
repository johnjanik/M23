/-
Compiled counts for three-point Nielsen classes, pairs 6, 7, 8.

The statements of this file are not checked by the kernel; they are evaluated by compiled
code (`native_decide`), each over the `10 200 960` elements of `M₂₃`.  What the function
`M23.Native.tCensus` computes is proved, by the kernel, in `M23.Kit.Trans` and
`M23.ThreePoint`.  The twelve counts are spread over four files so that they can be
evaluated in parallel.
-/
import M23.TriplePass

namespace Mathieu

open M23.Kit M23.Data M23.Native

/-- **Compiled count** for the pair 6. -/
theorem tcensus_6 :
    tCensus (rows chain) (xA 6) (yA 6) (!pC 6) (invsA 6) targetsN =
      pack (bucketsT.getD 6 []) := by
  native_decide

/-- **Compiled count** for the pair 7. -/
theorem tcensus_7 :
    tCensus (rows chain) (xA 7) (yA 7) (!pC 7) (invsA 7) targetsN =
      pack (bucketsT.getD 7 []) := by
  native_decide

/-- **Compiled count** for the pair 8. -/
theorem tcensus_8 :
    tCensus (rows chain) (xA 8) (yA 8) (!pC 8) (invsA 8) targetsN =
      pack (bucketsT.getD 8 []) := by
  native_decide

end Mathieu
