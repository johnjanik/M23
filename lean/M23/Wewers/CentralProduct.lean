import M23.Wewers.CentralCover

/-! Local expansion at the origin or infinity before taking the Kummer ratio. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial
variable {R : Type*} [CommRing R]

def localProduct (d : ℕ) (α : R) : R[X] :=
  ∏ i : Fin 11, (1 - C (α ^ index i) * X)^n d i

theorem localProduct_zero (d : ℕ) (α : R) : (localProduct d α).eval 0 = 1 := by
  simp [localProduct, eval_prod]

end Mathieu.LocalTails.Central
