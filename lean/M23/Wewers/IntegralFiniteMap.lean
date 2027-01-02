import M23.Wewers.IntegralFiniteness
import M23.Wewers.IntegralMap
import M23.Wewers.IntegralNodeLevels

/-! Finiteness of the completed map. Each source coordinate raised
to the 253rd power belongs to the pullback of the closed point. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open IsLocalRing
variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {c d : R} {hc : ¬ IsUnit c} {hd : ¬ IsUnit d}

theorem generators (J : Ideal (Hat c hc))
    (h : ∀ r ∈ maximalIdeal R, coeff c hc r ∈ J)
    (a : img c hc (u c) ∈ J) (b : img c hc (v c) ∈ J) :
    RingHom.ker (completedResidue c hc) ≤ J := by
  rw [kernel_completedResidue,Ideal.map_le_iff_le_comap]
  refine le_trans (nodeIdeal_eq c hc).le ?_
  rw [sup_le_iff,
    Ideal.span_singleton_le_iff_mem,thick,Ideal.map_le_iff_le_comap,baseIdeal,sup_le_iff,
    Ideal.map_le_iff_le_comap,Ideal.span_singleton_le_iff_mem]
  refine ⟨⟨h,?_⟩,a⟩
  change img c hc (AdjoinRoot.of (relation c) Polynomial.X) ∈ J
  rw [← show u c + v c = AdjoinRoot.of (relation c) Polynomial.X from add_sub_cancel _ _,map_add]
  exact J.add_mem a b

theorem finite_map (g : Hat d hd →+* Hat c hc)
    (hg : ∀ r, g (coeff d hd r) = coeff c hc r)
    {Z W : Hat c hc} (hw : Z*W = 1)
    (ga : g (img d hd (u d)) = (img c hc (u c)^23*Z)^11)
    (gb : g (img d hd (v d)) = (img c hc (v c)^23*W)^11) :
    g.Finite := by
  let φ := completedResidue c hc
  let I := RingHom.ker (φ.comp g)
  have sur : Function.Surjective (φ.comp g) := by
    intro x
    obtain ⟨r,rfl⟩ := residue_surjective x
    exact ⟨coeff d hd r,by rw [RingHom.comp_apply,hg];exact reduce_coeff c hc r⟩
  have coeff_mem (r : R) (hr : r ∈ maximalIdeal R) : coeff d hd r ∈ I := by
    change φ (g _) = 0
    rw [hg]
    exact (reduce_coeff c hc r).trans ((residue_eq_zero_iff r).mpr hr)
  have u_mem : img d hd (u d) ∈ I := by
    change completedResidue c hc (g _) = 0
    rw [ga,map_pow,map_mul,map_pow,completedResidue_of,origin_u]
    simp
  have v_mem : img d hd (v d) ∈ I := by
    change completedResidue c hc (g _) = 0
    rw [gb,map_pow,map_mul,map_pow,completedResidue_of,origin_v]
    simp
  have em : RingHom.ker (completedResidue d hd) = I :=
    (RingHom.ker_isMaximal_of_surjective _ (surj d hd)).eq_of_le
      (RingHom.ker_isMaximal_of_surjective _ sur).ne_top (generators I coeff_mem u_mem v_mem)
  have : IsAdicComplete I (Hat d hd) := em ▸ complete d hd
  have := complete c hc
  apply finite_local g φ sur
  · unfold φ
    rw [kernel_completedResidue]
    exact (nodeIdeal c hc).fg_of_isNoetherianRing.map _
  have hu := isUnit_of_mul_isUnit_left (show IsUnit (Z*W) by rw [hw]; exact isUnit_one)
  have hv := isUnit_of_mul_isUnit_right (show IsUnit (Z*W) by rw [hw]; exact isUnit_one)
  apply generators (I.map g).radical
  · intro r hr
    exact Ideal.le_radical (hg r ▸ Ideal.mem_map_of_mem g (coeff_mem r hr))
  · have h := Ideal.mem_map_of_mem g u_mem
    rw [ga,mul_pow] at h
    exact Ideal.mem_radical_iff.mpr ⟨23*11,by rw [pow_mul];exact
      ((I.map g).mul_unit_mem_iff_mem (hu.pow 11)).mp h⟩
  · have h := Ideal.mem_map_of_mem g v_mem
    rw [gb,mul_pow] at h
    exact Ideal.mem_radical_iff.mpr ⟨23*11,by rw [pow_mul];exact
      ((I.map g).mul_unit_mem_iff_mem (hv.pow 11)).mp h⟩

end Mathieu.LocalTails.IntegralNode
