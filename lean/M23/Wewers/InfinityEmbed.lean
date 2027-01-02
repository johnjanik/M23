import M23.Wewers.InfinityChart
import M23.Wewers.CentreAction
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! Embed the splitting field at the place above the pole of T. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open PowerSeries Infinity
variable {k : Type} [Field k]

private theorem pole_map (t : PowerSeries k) (ht : t.order = ↑(253 : ℕ)) :
    ∃ b : RatFunc k →+* Fr k, b RatFunc.X = (inc k t)⁻¹ ∧
      ∀ a : k, b (RatFunc.C a) = inc k (C a) := by
  let f := ((inc k).comp (sub (by decide : 0 < 253) ht)).comp
    (Polynomial.coeToPowerSeries.ringHom (R := k))
  have hf : Function.Injective f :=
    (inc_inj k).comp ((sub_injective _ ht).comp (Polynomial.coe_injective k))
  have alg : algebraMap k (Fr k) = (inc k).comp C := by rfl
  have h : Transcendental k (inc k t) := by
    rw [transcendental_iff_injective]
    have e : (Polynomial.aeval (inc k t) : Polynomial k →ₐ[k] Fr k).toRingHom = f := by
      apply Polynomial.ringHom_ext
      · intro a
        change Polynomial.aeval _ _ = inc k (sub _ ht (↑(Polynomial.C a : Polynomial k)))
        rw [Polynomial.aeval_C,alg,Polynomial.coe_C,sub_C]; rfl
      · change Polynomial.aeval _ _ = inc k (sub _ ht (↑(Polynomial.X : Polynomial k)))
        rw [Polynomial.aeval_X,Polynomial.coe_X,sub_X]
    exact (show Function.Injective (Polynomial.aeval (inc k t)).toRingHom by rw [e];exact hf)
  have hi : Transcendental k (inc k t)⁻¹ := fun hh => h (IsAlgebraic.inv_iff.mp hh)
  let e := RatFunc.algEquivOfTranscendental _ hi
  let j := (IntermediateField.adjoin k {(inc k t)⁻¹}).val.comp e.toAlgHom
  refine ⟨j.toRingHom,RatFunc.algEquivOfTranscendental_X _ hi,fun a => ?_⟩
  rw [← RatFunc.algebraMap_eq_C]
  exact j.commutes a

variable (i : Tail) (k : Type) [Field k] [CharP k 23] [IsAlgClosed k]
theorem infinity_chart : Nonempty (i.InfinityChart k) := by
  obtain ⟨U,q,hU,hU',hq,dq,_⟩ := i.infinity_quotient k
  have hx : (X^11 : PowerSeries k).order = ↑(11 : ℕ) := order_X_pow 11
  let m := sub (by decide : 0 < 11) hx
  let V := m U
  have m0 (f : PowerSeries k) : constantCoeff (m f) = constantCoeff f := by
    obtain ⟨g,hg⟩ := X_dvd_iff.mpr (show constantCoeff (f-C (constantCoeff f)) = 0 by simp)
    have e := congrArg m hg
    rw [map_sub,sub_C,map_mul,sub_X] at e
    simpa [sub_eq_zero] using congrArg constantCoeff e
  have hV : constantCoeff V = 1 := (m0 _).trans hU
  have hV' : V^i.n = i.recip (X^i.depth) := by
    rw [show V = _ from rfl,← map_pow,hU',i.recip_map,map_pow,sub_X,← pow_mul,depth]
  have dm : (m q).order = ↑(253 : ℕ) := by
    rw [show m = _ from rfl,sub_order,dq]; norm_num
  obtain ⟨b,hb,hc⟩ := pole_map (m q) dm
  have hx0 := inc_ne (pow_ne_zero 253 (X_ne_zero (R := k)))
  have target : b RatFunc.X = inc k V / inc k (X^253) := by
    have hh : m q * V = X^253 := by rw [show V = _ from rfl,← map_mul,hq,map_pow,sub_X,← pow_mul]
    have hn : m q ≠ 0 := by intro e;rw [e,order_zero] at dm;exact ENat.natCast_ne_top _ dm.symm
    rw [hb,eq_div_iff hx0,← hh,map_mul,← mul_assoc,inv_mul_cancel₀ (inc_ne hn),one_mul]
  obtain ⟨c,h0,hi,he⟩ := i.infinity_roots k
  let w (j : Fin 23) := i.branch k (c j)
  have unit (j : Fin 23) : constantCoeff (1+X^i.conductor * c j) = 1 := by
    rw [map_add,map_one,map_mul,map_pow,constantCoeff_X,zero_pow i.conductor_pos.ne',zero_mul,add_zero]
  have hn (j : Fin 23) : 1+X^i.conductor * c j ≠ 0 :=
    fun h => one_ne_zero ((unit j).symm.trans (by rw [h,map_zero]))
  let r (j : Fin 23) := (inc k (w j))⁻¹
  have inj : Function.Injective r := by
    intro x y h
    have hh := inc_inj k (inv_injective h)
    exact hi (congrArg constantCoeff (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero)
      (add_left_cancel (mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hh))))
  let := b.toAlgebra
  have root (j : Fin 23) : Polynomial.aeval (r j) (i.eliminant k) = 0 := by
    have consts : b.comp (algebraMap k (RatFunc k)) = algebraMap k (Fr k) := RingHom.ext hc
    rw [eliminant,Polynomial.aeval_def,Polynomial.eval₂_sub,Polynomial.eval₂_C,Polynomial.eval₂_map]
    change (i.prodQ k).eval₂ (b.comp _) _ - b _ = 0
    rw [consts,Polynomial.eval₂_eq_eval_map,sub_eq_zero,map_pow,target,div_pow,
      show (i.prodQ k).map (algebraMap k (Fr k)) = i.prodQ (Fr k) by
        cases i <;> simp [prodQ,Q,H,n, Polynomial.map_ofNat]]
    have : CharP (Fr k) 23 := charP_of_injective_algebraMap (algebraMap k (Fr k)).injective 23
    have wn : inc k (w j) ≠ 0 := inc_ne (mul_ne_zero (pow_ne_zero _ X_ne_zero) (hn j))
    rw [show r j = _ from rfl, i.recip_eq _ _ wn, ← i.recip_map,← map_pow (inc k),← map_pow (inc k),
      ← map_pow (inc k),show i.recip (w j) = i.recip (X ^ i.depth) * (1+X^i.conductor * c j)^23 from he j, ← hV']
    have ew : w j ^ 23 = (X^253)^i.n * (1 + X^i.conductor * c j)^23 := by
      unfold w branch
      rw [mul_pow,← pow_mul,← pow_mul,show i.depth * 23 = 253*i.n by cases i <;> decide]
    rw [ew,map_mul,map_mul,mul_div_mul_right _ _ (inc_ne (pow_ne_zero _ (hn j)))]
  obtain ⟨v,e,hv⟩ := roots_equiv (i.eliminant k) (i.generic_degree k) r inj root
  refine ⟨⟨v.toRingHom,b,v.commutes,hc,V,hV,hV',target,c,h0,hi,he,e,fun j => ?_⟩⟩
  change v (e.symm j).val⁻¹ = _
  rw [map_inv₀,hv,e.apply_symm_apply]
  exact inv_inv _
end Mathieu.LocalTails.Tail
