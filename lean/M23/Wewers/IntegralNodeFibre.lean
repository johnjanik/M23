import M23.Wewers.IntegralNode
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! The closed node, its residue homomorphism and completion. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open IsLocalRing AdicCompletion
variable {R : Type} [CommRing R] [IsLocalRing R] (c : R) (hc : ¬ IsUnit c)

def origin : Chart c →ₐ[R] ResidueField R :=
  point c 0 0 (by
    rw [zero_mul,ResidueField.algebraMap_eq]
    exact ((residue_eq_zero_iff _).mpr hc).symm)

@[simp] theorem origin_u : origin c hc (u c) = 0 := point_u _ _ _ _
@[simp] theorem origin_v : origin c hc (v c) = 0 := point_v _ _ _ _

theorem origin_surjective : Function.Surjective (origin c hc).toRingHom := by
  intro y
  obtain ⟨a,rfl⟩ := residue_surjective y
  exact ⟨algebraMap R _ a,(origin c hc).commutes a⟩

def nodeIdeal := RingHom.ker (origin c hc).toRingHom
abbrev Hat := AdicCompletion (nodeIdeal c hc) (Chart c)

theorem node_maximal : (nodeIdeal c hc).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (origin_surjective c hc)

def completedResidue : Hat c hc →+* ResidueField R :=
  (RingHom.quotientKerEquivOfSurjective (origin_surjective c hc)).toRingHom.comp
    (evalOneₐ (nodeIdeal c hc)).toRingHom

theorem completedResidue_of (x : Chart c) :
    completedResidue c hc (algebraMap (Chart c) (Hat c hc) x) = origin c hc x := by
  change RingHom.quotientKerEquivOfSurjective (origin_surjective c hc)
    (evalOneₐ (nodeIdeal c hc) (of _ _ x)) = _
  rw [evalOneₐ_of]
  exact RingHom.quotientKerEquivOfSurjective_apply_mk (origin_surjective c hc) x

variable [IsNoetherianRing R]

theorem kernel_completedResidue :
    RingHom.ker (completedResidue c hc) =
      (nodeIdeal c hc).map (algebraMap (Chart c) (Hat c hc)) := by
  trans RingHom.ker (evalOneₐ (nodeIdeal c hc)).toRingHom
  · exact RingHom.ker_comp_of_injective (evalOneₐ (nodeIdeal c hc)).toRingHom
      (f := (RingHom.quotientKerEquivOfSurjective (origin_surjective c hc)).toRingHom)
      (RingHom.quotientKerEquivOfSurjective (origin_surjective c hc)).injective
  exact ker_evalOneₐ_eq_map _ (nodeIdeal c hc).fg_of_isNoetherianRing

theorem complete : IsAdicComplete (RingHom.ker (completedResidue c hc)) (Hat c hc) := by
  rw [kernel_completedResidue]
  exact isAdicComplete_self _ (nodeIdeal c hc).fg_of_isNoetherianRing

end Mathieu.LocalTails.IntegralNode
