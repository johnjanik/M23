import M23.Wewers.IntegralStretch
import M23.Wewers.IntegralSpecialAtlas

/-! Equivariance of the reciprocal transition. For each translated
representative the change of representative is the same element of
inertia on both sides, and the two scales multiply to one. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking

theorem lift_move {A : Type} [CommRing A] (f : A →+* A) (t : A) (h : f t = t) :
    ∃ l : Localization.Away t →+* Localization.Away t,
      ∀ x, l (algebraMap A _ x) = algebraMap A _ (f x) := by
  let g := (algebraMap A (Localization.Away t)).comp f
  have hu : IsUnit (g t) := by
    rw [show g t = _ from RingHom.comp_apply _ _ _,h]
    exact IsLocalization.Away.algebraMap_isUnit t
  exact ⟨IsLocalization.Away.lift t hu,IsLocalization.Away.lift_eq t hu⟩

variable {i i' : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
  {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
  {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
  {p' : i'.InfinityChart k}
  {P' H' : Subgroup (i'.Closure k ≃ₐ[RatFunc k] i'.Closure k)}
  {F' : (i'.Closure k ≃ₐ[RatFunc k] i'.Closure k) ≃* M23}
  {j : Position} {r : Centre → M23}

set_option maxHeartbeats 800000 in
theorem Aligned.local_coordinate (h : p.Aligned P H F)
    {t : p.chart F} {e : Localization.Away t ≃+* laurent k}
    (he : ∀ a : p.chart F, ∀ c, (e (algebraMap _ _ a)).val c = (a.val.1 (r c)).val)
    (g : M23) {l : Localization.Away t →+* Localization.Away t}
    (hl : ∀ a, l (algebraMap _ _ a) = algebraMap _ _ (p.chartAction F g a))
    (c d : Centre) (x : inertia) (hx : r d * x.val = g⁻¹*r c)
    (z : Localization.Away t) : (e (l z)).val c =
      stretch (h.nonzero x) ((e z).val d) := by
  let E (a : Centre) := (Pi.evalRingHom (fun _ : Centre => RatFunc k) a).comp
    ((laurent k).subtype.comp e.toRingHom)
  have en : (E c).comp l = (stretch (h.nonzero x)).toRingHom.comp (E d) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers t)
    apply RingHom.ext
    intro a
    change (e (l (algebraMap _ _ a))).val c =
      stretch (h.nonzero x) ((e (algebraMap _ _ a)).val d)
    rw [hl,he,he,← h.coordinate,hx]
    rfl
  exact DFunLike.congr_fun en z

set_option maxHeartbeats 900000 in
theorem Special.transition (h : p.Special P H F j (2 : k)⁻¹)
    (h' : p'.Special P' H' F' j (2 : k)) (hr : ∀ c, QuotientGroup.mk (r c) = c)
    {t : p.chart F} {t' : p'.chart F'}
    (ht : ∀ g, p.chartAction F g t = t) (ht' : ∀ g, p'.chartAction F' g t' = t')
    {e : Localization.Away t ≃+* laurent k} {e' : Localization.Away t' ≃+* laurent k}
    (he : ∀ a : p.chart F, ∀ c, (e (algebraMap _ _ a)).val c = (a.val.1 (r c)).val)
    (he' : ∀ a : p'.chart F', ∀ c, (e' (algebraMap _ _ a)).val c = (a.val.1 (r c)).val) :
    ∃ w : Localization.Away t ≃+* Localization.Away t',
      (∀ z c, (e' (w z)).val c = invert k ((e z).val c)) ∧
      ∀ g : M23, ∃ (l : Localization.Away t →+* Localization.Away t)
        (l' : Localization.Away t' →+* Localization.Away t'),
        (∀ a, l (algebraMap _ _ a) = algebraMap _ _ (p.chartAction F g a)) ∧
        (∀ a, l' (algebraMap _ _ a) = algebraMap _ _ (p'.chartAction F' g a)) ∧
        ∀ z, w (l z) = l' (w z) := by
  let w := (e.trans (flipLaurent k)).trans e'.symm
  have hw (z) (c) : (e' (w z)).val c = invert k ((e z).val c) :=
    (congrArg (fun y : laurent k => y.val c)
      (e'.apply_symm_apply (flipLaurent k (e z)))).trans (flipLaurent_apply _ _)
  refine ⟨w,hw,fun g => ?_⟩
  obtain ⟨l,hl⟩ := lift_move _ _ (ht g)
  obtain ⟨l',hl'⟩ := lift_move _ _ (ht' g)
  refine ⟨l,l',hl,hl',fun z => e'.injective (Subtype.ext (funext fun c => ?_))⟩
  let b := g⁻¹*r c
  let d : Centre := QuotientGroup.mk b
  let x : inertia := ⟨(r d)⁻¹*b,QuotientGroup.eq.mp (hr d)⟩
  have hx : r d * x.val = g⁻¹*r c := mul_inv_cancel_left _ _
  rw [hw,h.aligned.local_coordinate he g hl c d x hx,
    h'.aligned.local_coordinate he' g hl' c d x hx,hw]
  exact invert_stretch _ _ (h.inverse_characters h' x) _

end Mathieu.LocalTails.Tail.InfinityChart
