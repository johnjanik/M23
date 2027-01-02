import M23.Wewers.InfinityPlace
import M23.Wewers.InfinityQuotient
import M23.Wewers.InfinityRoots
/-! A choice of place in the actual splitting field, over the Laurent
parameter at infinity, and an enumeration of the sheets there. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open PowerSeries Infinity
variable (i : Tail) (k : Type) [Field k]
def depth := 11 * i.n
def branch (a : PowerSeries k) := X^i.depth * (1 + X^i.conductor * a)

set_option maxHeartbeats 1200000 in
structure InfinityChart where
  v : i.Closure k →+* Fr k
  base : RatFunc k →+* Fr k
  extendsBase : ∀ b, v (algebraMap (RatFunc k) (i.Closure k) b) = base b
  constants : ∀ a : k, base (RatFunc.C a) = inc k (C a)
  U : PowerSeries k
  hU : constantCoeff U = 1
  powU : U ^ i.n = i.recip (X ^ i.depth)
  target : base RatFunc.X = inc k U / inc k (X^253)
  c : Fin 23 → PowerSeries k
  zero : c 0 = 0
  distinct : Function.Injective (fun j => constantCoeff (c j))
  eqn : ∀ j, i.recip (i.branch k (c j)) = i.recip (X^i.depth) * (1 + X^i.conductor * c j)^23
  label : i.Sheets k ≃ Fin 23
  value : ∀ j, v (label.symm j).val⁻¹ = inc k (i.branch k (c j))

theorem depth_pos : 0 < i.depth := by cases i <;> decide
theorem conductor_pos : 0 < i.conductor := by cases i <;> decide
end Mathieu.LocalTails.Tail
