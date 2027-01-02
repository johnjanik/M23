import M23.Wewers.IntegralNode
import Mathlib.RingTheory.Localization.Away.Basic

/-! Actual transition maps of affine coordinate algebras. At the
overlap between the two middle charts the parameter is inverted.
The same operation joins each outer chart to its tail line. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open Polynomial IsLocalization.Away

variable (R : Type) [CommRing R]
variable {B D : Type} [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]
def Axis (x : B) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra R A] (a : A), IsUnit a → ∃! f : B →ₐ[R] A, f x = a
def Glue (x : B) (y : D) : Prop :=
  ∃ e : Localization.Away x ≃ₐ[R] Localization.Away y,
    e (algebraMap B _ x) * algebraMap D _ y = 1

theorem line : Axis R (X : R[X]) := by
  intro A _ _ a _
  exact ⟨aeval a,aeval_X a,fun f hf => Polynomial.algHom_ext (hf.trans (aeval_X a).symm)⟩

theorem axes (c : R) : Axis R (u c) ∧ Axis R (v c) := by
  constructor
  · intro A _ _ a ha
    obtain ⟨b,hb⟩ := ha.exists_right_inv
    have h : a * (b * algebraMap R A c) = algebraMap R A c := by rw [← mul_assoc,hb,one_mul]
    refine ⟨point c _ _ h,point_u _ _ _ _,fun f hf => ext _ (hf.trans (point_u _ _ _ _).symm) ?_⟩
    apply ha.mul_left_cancel
    rw [point_v,h,← hf,← map_mul,uv,f.commutes]
  · intro A _ _ a ha
    obtain ⟨b,hb⟩ := ha.exists_right_inv
    have h : b * algebraMap R A c * a = algebraMap R A c := by
      rw [mul_comm _ a,← mul_assoc,hb,one_mul]
    refine ⟨point c _ _ h,point_v _ _ _ _,fun f hf => ext _ ?_ (hf.trans (point_v _ _ _ _).symm)⟩
    apply ha.mul_right_cancel
    rw [point_u,h,← hf,← map_mul,uv,f.commutes]

variable {R} {x : B} {y : D}
abbrev loc (x : B) := algebraMap B (Localization.Away x) x

private theorem transition (hx : Axis R x) (y : D) :
    ∃ e : Localization.Away x →ₐ[R] Localization.Away y, e (loc x) * loc y = 1 := by
  have hy : IsUnit (loc y) := algebraMap_isUnit y
  obtain ⟨b,hb⟩ := hy.exists_right_inv
  have hu : IsUnit b := isUnit_of_mul_isUnit_right (x := loc y) (hb ▸ isUnit_one)
  obtain ⟨f,hf,_⟩ := hx _ b hu
  refine ⟨liftAlgHom x (f := f) (hf.symm ▸ hu),?_⟩
  have hx' : IsUnit (f x) := hf.symm ▸ hu
  change lift x (g := f.toRingHom) hx' (algebraMap B _ x) * loc y = 1
  rw [lift_eq]
  change f x * loc y = 1
  rw [hf,mul_comm,hb]

private theorem roundtrip (hx : Axis R x)
    {f : Localization.Away x →ₐ[R] Localization.Away y}
    {g : Localization.Away y →ₐ[R] Localization.Away x}
    (hf : f (loc x) * loc y = 1) (hg : g (loc y) * loc x = 1) :
    g.comp f = AlgHom.id R _ := by
  have h : IsUnit (loc x) := algebraMap_isUnit x
  refine IsLocalization.algHom_ext (Submonoid.powers x) ((hx _ _ h).unique ?_ rfl)
  change g (f (loc x)) = loc x
  apply (isUnit_of_mul_isUnit_left (y := loc x) (show IsUnit (g (loc y) * loc x) by
    rw [hg]; exact isUnit_one)).mul_left_cancel
  rw [hg,← map_mul,mul_comm,hf,map_one]

theorem glue (hx : Axis R x) (hy : Axis R y) : Glue R x y := by
  obtain ⟨f,hf⟩ := transition hx y
  obtain ⟨g,hg⟩ := transition hy x
  exact ⟨AlgEquiv.ofAlgHom f g (roundtrip hy hg hf) (roundtrip hx hf hg),hf⟩

end Mathieu.LocalTails.IntegralNode
