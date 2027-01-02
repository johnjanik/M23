import M23.Wewers.GlobalCompletionBranchBase

/-! The completed target is flat over the polynomial ring. The ideal
of completion is the inverse image of (π,X) under translation. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open Polynomial IntegralNode IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R]
local notation "S" => PowerSeries R
local notation "j" => (coeToPowerSeries.ringHom (R := R))

def sectionIdeal (w : R) : Ideal R[X] :=
  (baseIdeal R).comap (taylorEquiv w).toRingEquiv.toRingHom

omit [IsAdicComplete (maximalIdeal R) R] in
private theorem polynomial_power (n : ℕ) :
    baseIdeal R ^ n = (seriesIdeal R ^ n).comap j := by
  have mapj : (baseIdeal R).map j = seriesIdeal R := by
    unfold baseIdeal seriesIdeal
    rw [Ideal.map_sup,Ideal.map_map,Ideal.map_span,Set.image_singleton]
    congr 2
    · ext a m; simp
    · simp
  refine le_antisymm (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow,mapj])) ?_
  intro x hx
  apply poly_power
  intro i
  simpa using power_coeff (show j x ∈ seriesIdeal R ^ n from hx) i

theorem section_completion (w : R) :
    ∃ e : AdicCompletion (sectionIdeal w) R[X] ≃+* S,
      ∀ a, e (algebraMap R[X] _ a) = translation w a := by
  let := series_complete (R := R)
  let r := (taylorEquiv w).toRingEquiv.toRingHom
  have hr : Function.Bijective r := (taylorEquiv w).bijective
  apply Infinity.completionEquiv (sectionIdeal w) (seriesIdeal R) (translation w)
  · intro n
    have hpow : (sectionIdeal w ^ n).map r = (seriesIdeal R ^ n).comap j := by
      rw [Ideal.map_pow,sectionIdeal,Ideal.map_comap_of_surjective r hr.2,polynomial_power]
    rw [← Ideal.comap_map_of_bijective r hr (I := sectionIdeal w ^ n),
      hpow,Ideal.comap_comap,translation_taylor]
  · intro y n
    obtain ⟨x,hx⟩ := hr.2 (PowerSeries.trunc n y)
    refine ⟨x,?_⟩
    rw [translation_taylor,RingHom.comp_apply,hx]
    apply in_power
    intro i
    rw [map_sub,coeToPowerSeries.ringHom_apply,Polynomial.coeff_coe,
      PowerSeries.coeff_trunc]
    split
    · simp
    · rename_i h
      simp [Nat.sub_eq_zero_of_le (le_of_not_gt h)]

theorem translation_flat (w : R) : (translation w).Flat := by
  obtain ⟨e,he⟩ := section_completion w
  let q := algebraMap R[X] (AdicCompletion (sectionIdeal w) R[X])
  have h : translation w = e.toRingHom.comp q := RingHom.ext (fun x => (he x).symm)
  rw [h]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance)
    (RingHom.Flat.of_bijective e.bijective)

end Mathieu.LocalTails.Central.Branch
