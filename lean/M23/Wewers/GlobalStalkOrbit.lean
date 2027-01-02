import M23.Wewers.GlobalStalkRegular

/-! The normalization separates all the distinct translates of the
point above infinity. The separator kills the other central components
when we localize at one node. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity IsLocalRing
open scoped Pointwise
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)
local notation "D" => Affine.disk i k

theorem translated_disk (b : M23) (x : i.Closure k) :
    x ∈ F.symm b • valuationSubring p.v ↔
      ∃ d : D, p.tailValue F b d ≠ 0 ∧ x * d.val ∈ D := by
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,← map_inv]
  change F.symm b⁻¹ x ∈ valuationSubring p.v ↔ _
  constructor
  · intro hx
    obtain ⟨u,hu,hunit,hxu⟩ := p.tail_denominators F ⟨_,hx⟩
    let d : D := ⟨_,Affine.disk_mem i k (F.symm b) hu⟩
    have e : p.onTail F b d = u := by
      apply Subtype.ext
      change F.symm b⁻¹ (F.symm b u.val) = _
      rw [← AlgEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl
    refine ⟨d,?_,?_⟩
    · change valueAt p.v (p.onTail F b d) ≠ 0
      rw [e]
      exact (hunit.map _).ne_zero
    · have h := Affine.disk_mem i k (F.symm b) hxu
      change F.symm b (F.symm b⁻¹ x * u.val) ∈ D at h
      rw [map_mul,← AlgEquiv.mul_apply,← map_mul,mul_inv_cancel,map_one] at h
      exact h
  rintro ⟨d,hd,hxd⟩
  have hu : IsUnit (p.onTail F b d) :=
    IsUnit.of_map (valueAt p.v) _ (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨u,hu⟩ := hu.exists_right_inv
  have e : F.symm b⁻¹ d.val * u.val = 1 := congrArg (fun y : valuationSubring p.v => y.val) hu
  have hm := (p.onTail F b ⟨_,hxd⟩ * u).property
  change F.symm b⁻¹ (x*d.val) * u.val ∈ valuationSubring p.v at hm
  rwa [map_mul,mul_assoc,e,mul_one] at hm

variable {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)} {p F}

theorem Aligned.equal_iff (h : p.Aligned P H F) (a b : M23) :
    RingHom.ker (p.tailValue F a) = RingHom.ker (p.tailValue F b) ↔
      (QuotientGroup.mk a : Centre) = QuotientGroup.mk b := by
  rw [← h.same]
  constructor
  · intro e
    ext x
    rw [p.translated_disk F a,p.translated_disk F b]
    simp only [ne_eq,← RingHom.mem_ker,e]
  intro e
  have he : ∀ x, (∃ d : D, p.tailValue F a d ≠ 0 ∧ x*d.val ∈ D) ↔
      ∃ d : D, p.tailValue F b d ≠ 0 ∧ x*d.val ∈ D := fun x => by
    rw [← p.translated_disk F a,← p.translated_disk F b,e]
  have units (b : M23) (x : D) : p.tailValue F b x ≠ 0 ↔
      x.val ≠ 0 ∧ ∃ d : D, p.tailValue F b d ≠ 0 ∧ x.val⁻¹*d.val ∈ D := by
    constructor
    · intro hx
      have hn : x.val ≠ 0 := fun he => hx (by rw [show x = 0 from Subtype.ext he,map_zero])
      exact ⟨hn,x,hx,by rw [inv_mul_cancel₀ hn]; exact (D).one_mem⟩
    · rintro ⟨hn,d,hd,hm⟩ hx
      have eq : x * (⟨_,hm⟩ : D) = d := Subtype.ext (mul_inv_cancel_left₀ hn d.val)
      exact hd (by rw [← eq,map_mul,hx,zero_mul])
  ext x
  rw [RingHom.mem_ker,RingHom.mem_ker,← not_iff_not]
  exact (units a x).trans ((and_congr_right fun _ => he _).trans (units b x).symm)

theorem Aligned.separate (h : p.Aligned P H F) (a b : M23)
    (hne : (QuotientGroup.mk a : Centre) ≠ QuotientGroup.mk b) :
    ∃ d : D, p.tailValue F a d ≠ 0 ∧ p.tailValue F b d = 0 := by
  by_contra! hx
  have le : RingHom.ker (p.tailValue F b) ≤ RingHom.ker (p.tailValue F a) := by
    intro z hz
    by_contra hn
    exact hx z hn hz
  exact hne ((h.equal_iff _ _).mp ((RingHom.ker_isMaximal_of_surjective _ (p.tailValue_surj F b)).eq_of_le
    (RingHom.ker_isMaximal_of_surjective _ (p.tailValue_surj F a)).ne_top le).symm)

theorem Aligned.separator (h : p.Aligned P H F) (b : M23) :
    ∃ d : D, p.tailValue F b d ≠ 0 ∧ ∀ a, (QuotientGroup.mk b : Centre) ≠ QuotientGroup.mk a →
      p.tailValue F a d = 0 := by
  classical
  let J := {a : M23 // (QuotientGroup.mk b : Centre) ≠ QuotientGroup.mk a}
  let := Fintype.ofFinite J
  choose f hf hg using fun a : J => h.separate b a.val a.property
  refine ⟨∏ j : J, f j,?_,fun a ha => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hf j)
  · rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨a,ha⟩ : J)) (hg ⟨a,ha⟩)

end Mathieu.LocalTails.Tail.InfinityChart
