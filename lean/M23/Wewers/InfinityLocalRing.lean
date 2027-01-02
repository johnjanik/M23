import M23.Wewers.InfinityValuation
import M23.Wewers.InfinityCompletion

/-!
Complete the valuation ring on the quotient in the specified rational
uniformizer z. The substitution X ↦ z preserves order, and the chain rule
preserves the order of the differential since z has order one.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
open PowerSeries IsLocalRing AdicCompletion
open scoped KaehlerDifferential

namespace Infinity
variable {k : Type} [Field k] {K : Type} [Field K]

private theorem parameter_substitution {z : PowerSeries k} (hz : z.order = ↑(1 : ℕ)) :
    Function.Bijective (sub (by decide) hz) := by
  refine ⟨sub_injective _ _,fun y => ?_⟩
  obtain ⟨c,hc,_⟩ := expansion (by decide) hz y
  exact ⟨c 0,by simpa using hc⟩

private theorem derivative_sub_order {z : PowerSeries k} (hz : z.order = ↑(1 : ℕ))
    (r : PowerSeries k) :
    (derivative (sub (by decide) hz r)).order = (derivative r).order := by
  have hu : IsUnit (derivative z) := by
    obtain ⟨u,hu⟩ := (associated_X_pow hz).symm
    rw [pow_one] at hu
    rw [← hu,Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_X,
      isUnit_iff_constantCoeff,map_add,map_mul,constantCoeff_X,zero_mul,zero_add,mul_one]
    exact isUnit_iff_constantCoeff.mp u.isUnit
  have h : derivative (sub (by decide) hz r) = sub (by decide) hz (derivative r) *
      derivative z := by
    have hh := sub_has (by decide) hz
    have eq (b : PowerSeries k) : sub (by decide) hz b = b.subst z :=
      congrFun (coe_substAlgHom hh) b
    rw [eq,eq,derivative_subst hh]
  rw [h,order_mul,order_zero_of_isUnit hu,add_zero,sub_order,Nat.cast_one,one_mul]

theorem completion_in_parameter (v : K →+* Fr k)
    (hc : ∀ a : k, ∃ x : K, v x = inc k (C a)) {π t : K} {z q : PowerSeries k}
    (hp : v π = inc k z) (hz : z.order = ↑(1 : ℕ)) (ht : v t = inc k q) :
    let V := valuationSubring v
    ∃ (e : AdicCompletion (maximalIdeal V) V ≃+* PowerSeries k) (a b : V) (r : PowerSeries k),
      (a : K) = π ∧ (b : K) = t ∧ e (of _ _ a) = X ∧ e (of _ _ b) = r ∧
      r.order = q.order ∧ (derivative r).order = (derivative q).order := by
  intro V
  have hun : Uniform v := by
    obtain ⟨u,hu⟩ := (associated_X_pow hz).symm
    rw [pow_one] at hu
    exact ⟨π,u,by rw [hu,hp],(isUnit_iff_constantCoeff.mp u.isUnit).ne_zero⟩
  obtain ⟨e,he⟩ := completion v hun hc
  let S := RingEquiv.ofBijective _ (parameter_substitution hz)
  let a : V := ⟨π,show integral v π from ⟨_,hp⟩⟩
  let b : V := ⟨t,show integral v t from ⟨_,ht⟩⟩
  refine ⟨e.trans S.symm,a,b,S.symm q,rfl,rfl,?_,?_,?_,?_⟩
  · apply S.injective
    rw [RingEquiv.trans_apply,RingEquiv.apply_symm_apply,he]
    apply inc_inj k
    rw [inc_localSeries]
    exact hp.trans (congrArg (inc k) (sub_X (by decide) hz).symm)
  · rw [RingEquiv.trans_apply,he]
    apply congrArg S.symm
    apply inc_inj k
    rw [inc_localSeries]
    exact ht
  · have h : (S (S.symm q)).order = ↑(1 : ℕ) * (S.symm q).order :=
      sub_order (by decide) hz _
    rwa [S.apply_symm_apply,Nat.cast_one,one_mul,eq_comm] at h
  · have h : (derivative (S (S.symm q))).order = (derivative (S.symm q)).order :=
      derivative_sub_order hz _
    rwa [S.apply_symm_apply,eq_comm] at h

end Infinity

namespace Tail
open Infinity
variable (i : Tail) (k : Type) [Field k] [CharP k 23]
  (K : Type) [Field K] [Algebra k K] [Algebra (i.Source k) K]
  [IsFractionRing (i.Source k) K] [IsScalarTower k (i.Source k) K]

/-- In the completed local ring, X is exactly the indicated rational
parameter, and the series r is the expansion of the target parameter 1/T. -/
theorem completed_pole :
    let F := algebraMap (i.Source k) K
    let π := i.sourceParameter (F (i.coeff k Polynomial.X)) (F (i.radical k))
    ∃ v : K →ₐ[k] Fr k,
      let V := valuationSubring v.toRingHom
      ∃ (e : AdicCompletion (maximalIdeal V) V ≃+* PowerSeries k) (a b : V) (r : PowerSeries k),
        (a : K) = π ∧ (b : K) = (F (i.target k))⁻¹ ∧
        e (of _ _ a) = X ∧ e (of _ _ b) = r ∧ ∃ h : r.order = ↑(23 : ℕ),
        (derivative r).order = ↑(22+2*i.conductor : ℕ) ∧
        Module.annihilator (PowerSeries k) Ω[PowerSeries k⁄(sub (by decide) h).range] =
          (Ideal.span {X} : Ideal (PowerSeries k)) ^ (22 + 2*i.conductor) := by
  intro F π
  obtain ⟨U,q,hU,hu,hq,ho,hd⟩ := i.infinity_quotient k
  obtain ⟨f,hf,hx,ht⟩ := i.quotient_embedding k U q hU hu hq
  obtain ⟨_,z,_,_,hz,hz'⟩ := i.pole_orders k U q hU hq f hx ht
  let v : K →ₐ[k] Fr k := IsFractionRing.liftAlgHom hf
  have hc (a : k) : ∃ x, v.toRingHom x = inc k (C a) := ⟨_,v.commutes a⟩
  have hv (b : i.Source k) : v (F b) = f b := IsFractionRing.lift_algebraMap
    (g := f.toRingHom) hf _
  have hπ : v π = inc k z := by
    have hmap (x y : K) : v (i.sourceParameter x y) = i.sourceParameter (v x) (v y) := by
      cases i <;> simp only [sourceParameter,map_inv₀,map_div₀,map_pow]
    rw [show π = _ from rfl,hmap,hv,hv,hz]
  have hT : v (F (i.target k))⁻¹ = inc k q := by rw [map_inv₀,hv,ht,inv_inv]
  obtain ⟨e,a,b,r,ha,hb,he,he',hor,hdr⟩ := completion_in_parameter v.toRingHom hc
    (π := π) (t := (F (i.target k))⁻¹) hπ hz' hT
  exact ⟨v,e,a,b,r,ha,hb,he,he',hor.trans ho,hdr.trans hd,
    different_power (d := 23) (by decide) (hor.trans ho) (hdr.trans hd)⟩

end Tail
end Mathieu.LocalTails
