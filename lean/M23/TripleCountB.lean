/-
Compiled counts for three-point Nielsen classes, pairs 3, 4, 5.

The statements of this file are not checked by the kernel; they are evaluated by compiled
code (`native_decide`), each over the `10 200 960` elements of `M₂₃`.  What the function
`M23.Native.tCensus` computes is proved, by the kernel, in `M23.Kit.Trans` and
`M23.ThreePoint`.  The twelve counts are spread over four files so that they can be
evaluated in parallel.
-/
import M23.TriplePass

namespace Mathieu

open M23.Kit M23.Data M23.Native

/-- **Compiled count** for the pair 3. -/
theorem tcensus_3 :
    tCensus (rows chain) (xA 3) (yA 3) (!pC 3) (invsA 3) targetsN =
      pack (bucketsT.getD 3 []) := by
  native_decide

/-- **Compiled count** for the pair 4. -/
theorem tcensus_4 :
    tCensus (rows chain) (xA 4) (yA 4) (!pC 4) (invsA 4) targetsN =
      pack (bucketsT.getD 4 []) := by
  native_decide

/-- **Compiled count** for the pair 5. -/
theorem tcensus_5 :
    tCensus (rows chain) (xA 5) (yA 5) (!pC 5) (invsA 5) targetsN =
      pack (bucketsT.getD 5 []) := by
  native_decide

end Mathieu
