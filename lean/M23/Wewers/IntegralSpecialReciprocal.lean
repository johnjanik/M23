import M23.Wewers.IntegralSpecialCentre
import M23.Wewers.IntegralSpecialLaurent

/-! Glue the two central opens using the same component representatives
on both sides. The transition inverts the rational coordinate on each
component. The formula is checked on the entire localized ring. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking
variable {i i' : Tail} {k : Type} [Field k] [CharP k 23]
    {p : i.InfinityChart k} {p' : i'.InfinityChart k}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
    {P' H' : Subgroup (i'.Closure k ≃ₐ[RatFunc k] i'.Closure k)}
    {F' : (i'.Closure k ≃ₐ[RatFunc k] i'.Closure k) ≃* M23}

theorem Aligned.centre_equiv (h : p.Aligned P H F) (r : Centre → M23)
    (hr : ∀ c, QuotientGroup.mk (r c) = c) (t : p.chart F)
    (hzero : t.val.2 = 0) (hpow : ∀ b, (t.val.1 b).val = RatFunc.X^253) :
    ∃ e : Localization.Away t ≃+* laurent k,
      ∀ x : p.chart F, ∀ c, (e (algebraMap _ _ x)).val c = (x.val.1 (r c)).val := by
  obtain ⟨l,hi,he,hl⟩ := h.centre_localization r hr t hzero hpow
  have hrange : Set.range l = (laurent k : Set (Centre → RatFunc k)) := hl
  let m := l.codRestrict (laurent k) fun x => by
    change l x ∈ (laurent k : Set (Centre → RatFunc k))
    rw [← hrange]
    exact ⟨x,rfl⟩
  have hm : Function.Bijective m := by
    refine ⟨fun _ _ e => hi (congrArg Subtype.val e),?_⟩
    intro z
    obtain ⟨a,ha⟩ := (show z.val ∈ Set.range l by rw [hrange]; exact z.property)
    exact ⟨a,Subtype.ext ha⟩
  exact ⟨RingEquiv.ofBijective m hm,he⟩

set_option maxHeartbeats 800000 in
theorem Aligned.reciprocal (h : p.Aligned P H F) (h' : p'.Aligned P' H' F')
    (r : Centre → M23) (hr : ∀ c, QuotientGroup.mk (r c) = c)
    (t : p.chart F) (hzero : t.val.2 = 0) (hpow : ∀ b, (t.val.1 b).val = RatFunc.X^253)
    (t' : p'.chart F') (hzero' : t'.val.2 = 0) (hpow' : ∀ b, (t'.val.1 b).val = RatFunc.X^253) :
    ∃ (e : Localization.Away t ≃+* laurent k) (e' : Localization.Away t' ≃+* laurent k)
      (g : Localization.Away t ≃+* Localization.Away t'),
      (∀ x : p.chart F, ∀ c, (e (algebraMap _ _ x)).val c = (x.val.1 (r c)).val) ∧
      (∀ x : p'.chart F', ∀ c, (e' (algebraMap _ _ x)).val c = (x.val.1 (r c)).val) ∧
      ∀ x c, (e' (g x)).val c = invert k ((e x).val c) := by
  obtain ⟨e,he⟩ := h.centre_equiv r hr t hzero hpow
  obtain ⟨e',he'⟩ := h'.centre_equiv r hr t' hzero' hpow'
  refine ⟨e,e',(e.trans (flipLaurent k)).trans e'.symm,he,he',fun x c => ?_⟩
  exact (congrArg (fun y : laurent k => y.val c)
    (e'.apply_symm_apply (flipLaurent k (e x)))).trans (flipLaurent_apply _ _)

end Mathieu.LocalTails.Tail.InfinityChart
