import M23.Wewers.IntegralNormalization
import M23.Wewers.InfinitySubstitution
import M23.Wewers.IntegralMatchCompletion

/-! Reduce the source at one axis. Modulo the 253rd power of the
parameter the entire target has constant image. This detects the
degree even though the source is not free over the target crossing. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open IsLocalRing PowerSeries
variable {R : Type} [CommRing R] [IsLocalRing R] (c : R) (hc : ¬ IsUnit c)
local notation "k" => ResidueField R

theorem axis_map :
    ∃ f : Hat c hc →+* PowerSeries k,
      (∀ r, f (coeff c hc r) = C (residue R r)) ∧ f (img c hc (u c)) = X ∧
      f (img c hc (v c)) = 0 := by
  let j := (C : k →+* PowerSeries k).comp (residue R)
  let := j.toAlgebra
  have h : (X : PowerSeries k)*0 = algebraMap R (PowerSeries k) c := by
    change _ = C (residue R c)
    rw [(residue_eq_zero_iff c).mpr hc,map_zero,mul_zero]
  let q := point c X 0 h
  let a : PowerSeries k →ₐ[R] k :=
    { constantCoeff with
      commutes' := by
        intro r
        change constantCoeff (C (residue R r)) = residue R r
        rw [constantCoeff_C] }
  have e : a.comp q = origin c hc := by
    apply ext
    · rw [AlgHom.comp_apply,show q = _ from rfl,point_u,origin_u]
      exact constantCoeff_X
    · rw [AlgHom.comp_apply,show q = _ from rfl,point_v,origin_v,map_zero]
  have ideal (x) (hx : x ∈ nodeIdeal c hc) :
      q.toRingHom x ∈ (Ideal.span {X} : Ideal (PowerSeries k)) := by
    rw [Ideal.mem_span_singleton,X_dvd_iff]
    exact (DFunLike.congr_fun e x).trans (show origin c hc x = 0 from hx)
  obtain ⟨f,hf⟩ := extend _ _ ideal
  exact ⟨f,fun r => (hf _).trans (q.commutes r),
    (hf _).trans (point_u _ _ _ _),(hf _).trans (point_v _ _ _ _)⟩

variable [IsNoetherianRing R] {c hc} {d : R} {hd : ¬ IsUnit d}

theorem axis_constants (g : Hat d hd →+* Hat c hc)
    (hg : ∀ r, g (coeff d hd r) = coeff c hc r)
    {Z W : Hat c hc}
    (ga : g (img d hd (u d)) = (img c hc (u c)^23*Z)^11)
    (gb : g (img d hd (v d)) = (img c hc (v c)^23*W)^11) :
    ∃ f : Hat c hc →+* PowerSeries k, f (img c hc (u c)) = X ∧
      ∀ y n, 0 < n → n < 253 → PowerSeries.coeff n (f (g y)) = 0 := by
  obtain ⟨f,hf,hu,hv⟩ := axis_map c hc
  let J : Ideal (PowerSeries k) := Ideal.span {X^253}
  have h : RingHom.ker (completedResidue d hd) ≤ J.comap (f.comp g) := by
    apply generators
    · intro r hr
      rw [Ideal.mem_comap,RingHom.comp_apply,hg,hf,(residue_eq_zero_iff r).mpr hr,map_zero]
      exact Ideal.zero_mem _
    · rw [Ideal.mem_comap,RingHom.comp_apply,ga,map_pow,map_mul,map_pow,hu,mul_pow,← pow_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [Ideal.mem_comap,RingHom.comp_apply,gb,map_pow,map_mul,map_pow,hv]
      simp
  refine ⟨f,hu,fun y n hn hlt => ?_⟩
  obtain ⟨r,hr⟩ := residue_surjective (completedResidue d hd y)
  have hm : y - coeff d hd r ∈ RingHom.ker (completedResidue d hd) := by
    rw [RingHom.mem_ker,map_sub,reduce_coeff,hr,sub_self]
  have h' := (X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (Ideal.mem_comap.mp (h hm)))) n hlt
  rwa [RingHom.comp_apply,map_sub,hg,map_sub,hf,map_sub,coeff_C,ite_eq_right (by omega),sub_zero] at h'

end Mathieu.LocalTails.IntegralNode
