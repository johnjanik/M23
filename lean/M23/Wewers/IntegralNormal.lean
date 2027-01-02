import M23.Wewers.IntegralNodePower
import M23.Wewers.IntegralNormalPower

/-! Normality of the actual completed local ring at a node of
nonzero thickness over a complete DVR with 2 invertible. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open IsLocalRing

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R]

theorem hat_normal (c : R) (hc : ¬ IsUnit c) (hc0 : c ≠ 0) (h2 : IsUnit (2 : R)) :
    IsDomain (Hat c hc) ∧ IsIntegrallyClosed (Hat c hc) := by
  obtain ⟨hD,hN⟩ := power_normal c hc hc0 h2
  exact ⟨(power_equiv c hc).injective.isDomain _,
    IsIntegrallyClosed.of_equiv (power_equiv c hc).symm⟩

end Mathieu.LocalTails.IntegralNode
