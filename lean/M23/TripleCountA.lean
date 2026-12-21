/-
Compiled counts for three-point Nielsen classes, pairs 0, 1, 2.

The statements of this file are not checked by the kernel; they are evaluated by compiled
code (`native_decide`), each over the `10 200 960` elements of `M₂₃`.  What the function
`M23.Native.tCensus` computes is proved, by the kernel, in `M23.Kit.Trans` and
`M23.ThreePoint`.  The twelve counts are spread over four files so that they can be
evaluated in parallel.
-/
import M23.TriplePass

namespace Mathieu

open M23.Kit M23.Data M23.Native

/-- **Compiled count** for the pair 0. -/
theorem tcensus_0 :
    tCensus (rows chain) (xA 0) (yA 0) (!pC 0) (invsA 0) targetsN =
      pack (bucketsT.getD 0 []) := by
  native_decide

/-- **Compiled count** for the pair 1. -/
theorem tcensus_1 :
    tCensus (rows chain) (xA 1) (yA 1) (!pC 1) (invsA 1) targetsN =
      pack (bucketsT.getD 1 []) := by
  native_decide

/-- **Compiled count** for the pair 2. -/
theorem tcensus_2 :
    tCensus (rows chain) (xA 2) (yA 2) (!pC 2) (invsA 2) targetsN =
      pack (bucketsT.getD 2 []) := by
  native_decide

end Mathieu
