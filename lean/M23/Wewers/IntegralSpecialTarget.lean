import M23.Wewers.IntegralSpecialAxis
import M23.Wewers.IntegralSpecialRight
import M23.Wewers.IntegralSpecialLaurent

/-! The punctured axes of the target are Laurent lines. The transition
inverts the respective coordinates, both between the two crossing charts
and between a crossing chart and its ordinary outer affine line. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open Tail.InfinityChart
variable {k : Type} [Field k] {A B : Type} [CommRing A] [CommRing B]
local notation "P" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}
local notation "z" => (RatFunc.X : RatFunc k)

def LaurentSet (k : Type) [Field k] : Set (RatFunc k) :=
  {x | ∃ n : ℕ, RatFunc.X^n*x ∈ Algebra.adjoin k {RatFunc.X}}

theorem invert_mem {x : RatFunc k} (h : x ∈ LaurentSet k) : invert k x ∈ LaurentSet k := by
  obtain ⟨n,hn⟩ := h
  let f : laurent k := ⟨fun _ => x,n,fun _ => hn⟩
  obtain ⟨m,hm⟩ := (flipLaurent k f).property
  exact ⟨m,hm baseCentre⟩

structure AxisData (t : A) (a : A →+* RatFunc k) : Prop where
  parameter : a t = RatFunc.X
  cancel : ∀ x y, a x = a y → t*x = t*y
  polynomial : ∀ x, a x ∈ P
  onto : ∀ x ∈ P, ∃ b, a b = x

def Puncture (t : A) (a : A →+* RatFunc k) (l : Localization.Away t →+* RatFunc k) : Prop :=
  Function.Injective l ∧ (∀ x, l (algebraMap A _ x) = a x) ∧ Set.range l = LaurentSet k

theorem AxisData.puncture {t : A} {a : A →+* RatFunc k} (h : AxisData t a) :
    ∃ l, Puncture t a l := by
  have hu : IsUnit (a t) := isUnit_iff_ne_zero.mpr (h.parameter.trans_ne RatFunc.X_ne_zero)
  let l : Localization.Away t →+* RatFunc k := IsLocalization.Away.lift t hu
  have hl (x : A) : l (algebraMap _ _ x) = a x := IsLocalization.Away.lift_eq t hu _
  refine ⟨l,?_,hl,?_⟩
  · apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers t) l).mpr
    intro x y
    refine ⟨congrArg l,fun he => ?_⟩
    rw [hl,hl] at he
    apply (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).mul_left_cancel
    rw [← map_mul,← map_mul,h.cancel _ _ he]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj t y
    have he := congrArg l hb
    rw [map_mul,map_pow,hl,h.parameter,hl,mul_comm] at he
    exact ⟨n,he.symm ▸ h.polynomial b⟩
  rintro ⟨n,hn⟩
  obtain ⟨b,hb⟩ := h.onto _ hn
  let s : Localization.Away t := IsLocalization.Away.invSelf t
  have hs : z * l s = 1 := by
    rw [← h.parameter,← hl,← map_mul,IsLocalization.Away.mul_invSelf,map_one]
  refine ⟨algebraMap _ _ b * s^n,?_⟩
  rw [map_mul,hl,hb,map_pow,mul_comm _ x,mul_assoc,← mul_pow,hs,one_pow,mul_one]

theorem transition {t : A} {a : A →+* RatFunc k} {s : B} {b : B →+* RatFunc k}
    (ha : AxisData t a) (hb : AxisData s b) {f g} (hf : Puncture t a f) (hg : Puncture s b g) :
    ∃ e : Localization.Away t ≃+* Localization.Away s,
      (∀ x, g (e x) = invert k (f x)) ∧
      e (algebraMap _ _ t) = IsLocalization.Away.invSelf s := by
  let u := (invert k).toRingEquiv.toRingHom.comp f
  have he : Set.range u = Set.range g := by
    rw [hg.2.2]
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact invert_mem (hf.2.2 ▸ Set.mem_range_self a)
    · intro hx
      have hm : invert k x ∈ Set.range f := by rw [hf.2.2]; exact invert_mem hx
      obtain ⟨w,hw⟩ := hm
      exact ⟨w,(congrArg (invert k) hw).trans (invert_involutive x)⟩
  obtain ⟨e,h⟩ := equiv_of_common_range ((invert k).injective.comp hf.1) hg.1 he
  refine ⟨e,h,?_⟩
  apply (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).mul_left_cancel
  rw [IsLocalization.Away.mul_invSelf]
  apply hg.1
  rw [map_mul,map_one,h,hg.2.1,hb.parameter]
  change z * invert k (f _) = 1
  rw [hf.2.1,ha.parameter,invert_X,mul_inv_cancel₀ RatFunc.X_ne_zero]

variable (k : Type) [Field k]
def axisU : cross k := ⟨(RatFunc.X,0),axis_left k⟩
def axisV : cross k := ⟨(0,RatFunc.X),axis_right k⟩
def restrictU := (RingHom.fst _ _).comp (cross k).subtype
def restrictV := (RingHom.snd _ _).comp (cross k).subtype
def restrictLine := algebraMap (Polynomial k) (RatFunc k)

theorem central_data : AxisData (axisU k) (restrictU k) := by
  refine ⟨rfl,?_,fun x => x.property.2.1,fun x hx => ⟨diagonal k ⟨x,hx⟩,rfl⟩⟩
  intro x y h
  refine Subtype.ext (Prod.ext (congrArg (RatFunc.X * ·) h) ?_)
  exact (zero_mul x.val.2).trans (zero_mul y.val.2).symm

theorem outer_data : AxisData (axisV k) (restrictV k) := by
  refine ⟨rfl,?_,fun x => x.property.2.2,fun x hx => ⟨diagonal k ⟨x,hx⟩,rfl⟩⟩
  intro x y h
  refine Subtype.ext (Prod.ext ?_ (congrArg (RatFunc.X * ·) h))
  exact (zero_mul x.val.1).trans (zero_mul y.val.1).symm

theorem line_data : AxisData (Polynomial.X : Polynomial k) (restrictLine k) := by
  refine ⟨RatFunc.algebraMap_X,?_,?_,?_⟩
  · intro x y h
    rw [IsFractionRing.injective (Polynomial k) (RatFunc k) h]
  · intro x
    rw [restrictLine,← RatFunc.aeval_X_left_eq_algebraMap]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  · intro x hx
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨p,rfl⟩ := hx
    exact ⟨p,(RatFunc.aeval_X_left_eq_algebraMap p).symm⟩

theorem target_centre :
    ∃ f, Puncture (axisU k) (restrictU k) f := (central_data k).puncture

def TargetTransitions : Prop :=
  ∃ f g h, Puncture (axisU k) (restrictU k) f ∧ Puncture (axisV k) (restrictV k) g ∧
    Puncture (Polynomial.X : Polynomial k) (restrictLine k) h ∧
    ∃ (e : Localization.Away (axisU k) ≃+* Localization.Away (axisU k))
      (d : Localization.Away (axisV k) ≃+* Localization.Away (Polynomial.X : Polynomial k)),
      (∀ x, f (e x) = invert k (f x)) ∧
      e (algebraMap _ _ (axisU k)) = IsLocalization.Away.invSelf (axisU k) ∧
      (∀ x, h (d x) = invert k (g x)) ∧
      d (algebraMap _ _ (axisV k)) = IsLocalization.Away.invSelf (Polynomial.X : Polynomial k) ∧
      ∀ x, power k (f (e x)) = invert k (power k (f x))

theorem target_transitions : TargetTransitions k := by
  obtain ⟨f,hf⟩ := target_centre k
  obtain ⟨g,hg⟩ := (outer_data k).puncture
  obtain ⟨h,hh⟩ := (line_data k).puncture
  obtain ⟨e,he,he'⟩ := transition (central_data k) (central_data k) hf hf
  obtain ⟨d,hd,hd'⟩ := transition (outer_data k) (line_data k) hg hh
  exact ⟨f,g,h,hf,hg,hh,e,d,he,he',hd,hd',fun x => by rw [he,invert_power]⟩

end Mathieu.LocalTails.Marking
