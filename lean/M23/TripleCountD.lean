/-
Compiled counts for three-point Nielsen classes, pairs 9, 10, 11.

The statements of this file are not checked by the kernel; they are evaluated by compiled
code (`native_decide`), each over the `10 200 960` elements of `M₂₃`.  What the function
`M23.Native.tCensus` computes is proved, by the kernel, in `M23.Kit.Trans` and
`M23.ThreePoint`.  The twelve counts are spread over four files so that they can be
evaluated in parallel.
-/
import M23.TriplePass

namespace Mathieu

open M23.Kit M23.Data M23.Native

/-- **Compiled count** for the pair 9. -/
theorem tcensus_9 :
    tCensus (rows chain) (xA 9) (yA 9) (!pC 9) (invsA 9) targetsN =
      pack (bucketsT.getD 9 []) := by
  native_decide

/-- **Compiled count** for the pair 10. -/
theorem tcensus_10 :
    tCensus (rows chain) (xA 10) (yA 10) (!pC 10) (invsA 10) targetsN =
      pack (bucketsT.getD 10 []) := by
  native_decide

/-- **Compiled count** for the pair 11. -/
theorem tcensus_11 :
    tCensus (rows chain) (xA 11) (yA 11) (!pC 11) (invsA 11) targetsN =
      pack (bucketsT.getD 11 []) := by
  native_decide

end Mathieu
