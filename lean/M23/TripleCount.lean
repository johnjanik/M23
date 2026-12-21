/-
The twelve compiled counts for three-point Nielsen classes, collected.
-/
import M23.TripleCountA
import M23.TripleCountB
import M23.TripleCountC
import M23.TripleCountD

namespace Mathieu

open M23.Kit M23.Data M23.Native

/-- The compiled counts for the twelve pairs of classes. -/
theorem tcensus_eq (q : ℕ) (hq : q < 12) :
    tCensus (rows chain) (xA q) (yA q) (!pC q) (invsA q) targetsN =
      pack (bucketsT.getD q []) := by
  interval_cases q
  exacts [tcensus_0, tcensus_1, tcensus_2, tcensus_3, tcensus_4, tcensus_5, tcensus_6,
    tcensus_7, tcensus_8, tcensus_9, tcensus_10, tcensus_11]

end Mathieu
