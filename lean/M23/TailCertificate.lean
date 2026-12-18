import M23Native.TailTensor
import M23.Data.Golay
import M23.Data.Generators

namespace Mathieu.LocalTails
open M23.Data M23.Kit

/-- The compiled moment test, with the same basis and cycle as the Golay development. -/
theorem tensor_check :
    M23.Native.Tail.verify golayBasis.toArray ((Array.range 23).map (ap c2)) = some true := by
  native_decide

end Mathieu.LocalTails
