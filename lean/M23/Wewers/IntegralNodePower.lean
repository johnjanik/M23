import M23.Wewers.IntegralNodeSeries
import M23.Wewers.IntegralNodeFiniteBase
import M23.Wewers.IntegralMap

/-! The completed local equation written as a monic quadratic over
R[[u+v]]. The equivalence retains both of the coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open IsLocalRing Polynomial
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
local notation "j" => (Polynomial.coeToPowerSeries.ringHom (R := R))

private theorem series_levels (n : ℕ) :
    ∃ g : (R[X] ⧸ baseIdeal R ^ n) ≃+* (PowerSeries R ⧸ seriesIdeal R ^ n),
      ∀ x, g (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (j x) := by
  have mapj : (baseIdeal R).map j = seriesIdeal R := by
    unfold baseIdeal seriesIdeal
    rw [Ideal.map_sup,Ideal.map_map,Ideal.map_span,Set.image_singleton]
    congr 2
    · ext a n
      simp
    · simp
  have hj : baseIdeal R ^ n ≤ (seriesIdeal R ^ n).comap j := by
    rw [Ideal.map_le_iff_le_comap.symm,Ideal.map_pow,mapj]
  have inj : (seriesIdeal R ^ n).comap j ≤ baseIdeal R ^ n := by
    intro x hx
    apply poly_power
    intro i
    simpa using power_coeff (show j x ∈ seriesIdeal R ^ n from hx) i
  have hbij : Function.Bijective (Ideal.quotientMap _ _ hj) := by
    refine ⟨Ideal.quotientMap_injective' inj,?_⟩
    intro y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (PowerSeries.trunc n a),?_⟩
    rw [Ideal.quotientMap_mk]
    apply Ideal.Quotient.eq.mpr
    apply in_power
    intro i
    rw [map_sub,Polynomial.coeToPowerSeries.ringHom_apply,Polynomial.coeff_coe,
      PowerSeries.coeff_trunc]
    split
    · simp
    · rename_i h
      simp [Nat.sub_eq_zero_of_le (le_of_not_gt h)]
  exact ⟨RingEquiv.ofBijective _ hbij,fun _ => rfl⟩

variable [IsAdicComplete (maximalIdeal R) R] (c : R) (hc : ¬ IsUnit c)

private theorem power_presentation :
    ∃ e : Hat c hc ≃+* AdjoinRoot ((relation c).map j),
      ∀ x, e (AdicCompletion.of _ _ x) = AdjoinRoot.map j (relation c) _ (dvd_refl _) x := by
  obtain ⟨a,ha,_⟩ := completed c hc
  let := series_complete (R := R)
  obtain ⟨b,hb⟩ := complete_monic j (baseIdeal R) (seriesIdeal R)
    (relation c) (monic c).1 series_levels
  refine ⟨a.trans b,?_⟩
  intro x
  exact (congrArg (fun z : AdicCompletion (thick c) (Chart c) => b z) (ha x)).trans (hb x)

def power_equiv : Hat c hc ≃+* AdjoinRoot ((relation c).map j) :=
  (power_presentation c hc).choose

theorem power_equiv_of (x : Chart c) :
    power_equiv c hc (AdicCompletion.of _ _ x) =
      AdjoinRoot.map j (relation c) _ (dvd_refl _) x :=
  (power_presentation c hc).choose_spec x

theorem coeff_injective : Function.Injective (coeff c hc) := by
  have hdeg : 0 < ((relation c).map j).degree := by
    rw [(monic c).1.degree_map,degree_eq_natDegree (monic c).1.ne_zero,(monic c).2]
    norm_num
  intro x y h
  have hh := congrArg (power_equiv c hc) h
  change power_equiv c hc (AdicCompletion.of _ _ (AdjoinRoot.of (relation c) (C x))) =
    power_equiv c hc (AdicCompletion.of _ _ (AdjoinRoot.of (relation c) (C y))) at hh
  rw [power_equiv_of,power_equiv_of,AdjoinRoot.map_of,AdjoinRoot.map_of] at hh
  exact Polynomial.C_injective (Polynomial.coe_injective R
    (AdjoinRoot.of.injective_of_monic_of_degree_pos ((monic c).1.map j) hdeg hh))

theorem prod_ne_zero {c : R} (hc : ¬ IsUnit c) (hc0 : c ≠ 0) :
    img c hc (u c) * img c hc (v c) ≠ 0 := by
  rw [prod]
  exact (map_ne_zero_iff _ (coeff_injective c hc)).mpr hc0

end Mathieu.LocalTails.IntegralNode
