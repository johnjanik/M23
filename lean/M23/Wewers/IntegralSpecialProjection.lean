import M23.Wewers.IntegralSpecialTarget
import M23.Wewers.IntegralSpecialAtlas

/-! The maps of the punctured charts are induced by the finite crossing
map itself. After projecting to each component the diagrams agree on
the whole localization. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
variable {A B : Type} [CommRing A] [CommRing B]

def localPull (f : A →+* B) (t : A) : Localization.Away t →+* Localization.Away (f t) :=
  IsLocalization.Away.lift t
    (g := (algebraMap B (Localization.Away (f t))).comp f)
    (IsLocalization.Away.algebraMap_isUnit (f t))

theorem localPull_apply (f : A →+* B) (t x : A) :
    localPull f t (algebraMap _ _ x) = algebraMap _ _ (f x) :=
  IsLocalization.Away.lift_eq t _ _

theorem from_axis {L : Type} [CommRing L] {t : A} (u v : Localization.Away t →+* L)
    (h : ∀ x : A, u (algebraMap _ _ x) = v (algebraMap _ _ x)) : ∀ x, u x = v x :=
  DFunLike.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers t) (j := u) (k := v)
    (RingHom.ext h))

end Mathieu.LocalTails.Marking

namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
    {l : cross k →+* p.chart F}

theorem project_centre
    (hl : ∀ x, (l x).val = (fun _ => polyPower k (left k x),Affine.toDisk i k (right k x)))
    {f} (hf : Puncture (axisU k) (restrictU k) f) (r : Centre → M23)
    (e : Localization.Away (l (axisU k)) ≃+* laurent k)
    (he : ∀ x : p.chart F, ∀ c, (e (algebraMap _ _ x)).val c = (x.val.1 (r c)).val)
    (x : Localization.Away (axisU k)) (c : Centre) :
    (e (localPull l _ x)).val c = power k (f x) := by
  let v := (Pi.evalRingHom (fun _ : Centre => RatFunc k) c).comp (laurent k).subtype
  refine from_axis ((v.comp e.toRingHom).comp (localPull l (axisU k)))
    ((power k).toRingHom.comp f) ?_ x
  intro b
  change (e (localPull l (axisU k) (algebraMap _ _ b))).val c = power k (f _)
  rw [localPull_apply,he,hl,hf.2.1]
  rfl

theorem project_tail
    (hl : ∀ x, (l x).val = (fun _ => polyPower k (left k x),Affine.toDisk i k (right k x)))
    {f} {g : Localization.Away (Polynomial.X : Polynomial k) →+* RatFunc k} (hf : Puncture (axisV k) (restrictV k) f)
    (d : Localization.Away (axisV k) ≃+* Localization.Away (Polynomial.X : Polynomial k))
    (hd : ∀ x, g (d x) = invert k (f x))
    (e : Localization.Away (l (axisV k)) →+* i.Closure k)
    (he : ∀ b : p.chart F, e (algebraMap _ _ b) = b.val.2.val)
    (x : Localization.Away (axisV k)) :
    e (localPull l _ x) = algebraMap (RatFunc k) _ (g (d x)) := by
  refine from_axis (e.comp (localPull l (axisV k)))
    ((algebraMap (RatFunc k) _).comp (g.comp d.toRingHom)) ?_ x
  intro b
  change e (localPull l (axisV k) (algebraMap _ _ b)) =
    algebraMap (RatFunc k) _ (g (d (algebraMap _ _ b)))
  rw [localPull_apply,he,hl,hd,hf.2.1]
  exact Affine.toDisk_val i k _

end Mathieu.LocalTails.Tail.InfinityChart
