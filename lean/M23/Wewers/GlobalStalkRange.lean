import M23.Wewers.GlobalStalkExtend

/-! The image of the germ map at one attachment can be characterized
componentwise. A function with zero germ is supported on the other
central components. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity IsLocalRing
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}
local notation "D" => Affine.disk i k

theorem Aligned.extend_one (h : p.Aligned P H F) (b : M23) (x : p.localPair)
    (hl : x.val.1.val ∈ A) (ht : x.val.2.val ∈ D) : ∃ y, p.germ F b y = x := by
  classical
  let C : Centre := QuotientGroup.mk b
  obtain ⟨r,hr,hb⟩ := representatives_at b
  let t : D := ⟨_,Affine.disk_mem i k (F.symm b) ht⟩
  have he : p.onTail F b t = x.val.2 := by
    apply Subtype.ext
    change F.symm b⁻¹ (F.symm b x.val.2.val) = _
    rw [← AlgEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one];rfl
  let s : Centre → A := fun c => if c = C then ⟨_,hl⟩
      else ⟨_,scalarLine_mem (p.tailValue F (r c) t)⟩
  have hs : onLine k (s C) = x.val.1 := by
    rw [show s C = _ from ite_eq_left rfl]
    rfl
  have compat (c : Centre) : valueAt (atZero k) (onLine k (s c)) = p.tailValue F (r c) t := by
    by_cases hc : c = C
    · rw [hc,hs,show r C = b from hb,tailValue,RingHom.comp_apply,he]
      exact x.property
    · unfold s
      rw [ite_eq_right hc]
      exact scalarLine_val _
  obtain ⟨y,hy,ht'⟩ := h.extend_functions r hr s t compat
  have e : y.val.1 b = s C := (congrArg y.val.1 hb.symm).trans (hy C)
  exact ⟨y,Subtype.ext (Prod.ext ((congrArg (onLine k) e).trans hs)
    ((congrArg (p.onTail F b) ht').trans he))⟩

theorem Aligned.cancel_germ (h : p.Aligned P H F) (b : M23)
    {x y : p.chart F} (he : p.germ F b x = p.germ F b y) :
    ∃ z ∈ (p.stalk F b).primeCompl, z * x = z * y := by
  classical
  let C : Centre := QuotientGroup.mk b
  obtain ⟨r,hr,hb⟩ := representatives_at b
  obtain ⟨d,hd,he'⟩ := h.separator b
  let s : Centre → A := fun c => ⟨_,scalarLine_mem (p.tailValue F (r c) d)⟩
  have compat (c : Centre) : valueAt (atZero k) (onLine k (s c)) = p.tailValue F (r c) d :=
    scalarLine_val _
  obtain ⟨z,hz,ht⟩ := h.extend_functions r hr s d compat
  obtain ⟨hl,ht'⟩ := (p.germ_eq_iff F b x y).mp he
  refine ⟨z,(p.stalk_nonzero F b z).mpr (by rwa [ht]),h.determine r hr ?_ ?_⟩
  · intro c
    change (z.val.1 (r c)).val * (x.val.1 (r c)).val =
      (z.val.1 (r c)).val * (y.val.1 (r c)).val
    by_cases hc : c = C
    · rw [hc,show r C = b from hb,hl]
    · have hzero : (s c).val = 0 := by
        change RatFunc.C (p.tailValue F (r c) d) = 0
        rw [he' _ (by rw [hr];exact Ne.symm hc),map_zero]
      rw [hz,hzero,zero_mul,zero_mul]
  · exact congrArg (z.val.2 * ·) ht'

end Mathieu.LocalTails.Tail.InfinityChart
