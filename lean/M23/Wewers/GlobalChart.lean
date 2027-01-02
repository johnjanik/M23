import M23.Wewers.IntegralNormalization

/-! A completed node retains the function field of its algebraic
chart. The sum of the two axes is transcendental by the monic
presentation, so each axis is transcendental at nonzero thickness. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open Polynomial IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] (d : R) (hd : ¬ IsUnit d)

theorem chart_injective : Function.Injective (img d hd) := by
  let j := Polynomial.coeToPowerSeries.ringHom (R := R)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  have e := congrArg (power_equiv d hd) hx
  change power_equiv d hd (AdicCompletion.of _ _ (AdjoinRoot.mk (relation d) p)) = _ at e
  rw [power_equiv_of,map_zero,AdjoinRoot.map,AdjoinRoot.lift_mk,
    ← Polynomial.eval₂_map,← AdjoinRoot.algebraMap_eq,← aeval_def,
    AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero] at e
  exact AdjoinRoot.mk_eq_zero.mpr
    ((Polynomial.map_dvd_map j (Polynomial.coe_injective R) (monic d).1).mp e)

theorem chart_domain [IsDomain (Hat d hd)] : IsDomain (Chart d) :=
  (chart_injective d hd).isDomain (img d hd)

variable {L : Type} [Field L]

omit [IsAdicComplete (maximalIdeal R) R] [IsDiscreteValuationRing R] in
theorem transcendental_axis (φ : Chart d →+* L) (hi : Function.Injective φ)
    (hn : d ≠ 0) [Algebra R L] (hc : ∀ a, φ (algebraMap R _ a) = algebraMap R L a) :
    Transcendental R (φ (u d)) := by
  have hv : φ (u d) * φ (v d) = algebraMap R L d := by rw [← map_mul,uv,hc]
  have hdeg : 0 < (relation d).degree := by
    rw [degree_eq_natDegree (monic d).1.ne_zero,(monic d).2];norm_num
  have inj := hi.comp (AdjoinRoot.of.injective_of_monic_of_degree_pos (monic d).1 hdeg)
  let a : R[X] →ₐ[R] L := { φ.comp (AdjoinRoot.of (relation d)) with commutes' := hc }
  have tr : Transcendental R (a X) := by
    rw [transcendental_iff_injective]
    have e : aeval (a X) = a := Polynomial.algHom_ext (aeval_X _)
    rw [e];exact inj
  have nz : algebraMap R L d ≠ 0 := by
    rw [← hc]
    exact (map_ne_zero_iff a inj).mpr (C_ne_zero.mpr hn)
  have vv : φ (v d) = (φ (u d))⁻¹ * algebraMap R L d := by
    rw [← hv, inv_mul_cancel_left₀ (left_ne_zero_of_mul (hv.trans_ne nz))]
  intro h
  apply tr
  change IsAlgebraic R (φ (AdjoinRoot.of (relation d) X))
  rw [← show u d + v d = AdjoinRoot.of (relation d) X from add_sub_cancel _ _,map_add,vv]
  exact h.add (h.inv.mul (isAlgebraic_algebraMap _))

end Mathieu.LocalTails.IntegralNode
