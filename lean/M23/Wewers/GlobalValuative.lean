import M23.Wewers.GlobalLabel
import M23.Wewers.GlobalProperTarget

/-! Valuative extension above a chosen target chart. Integrality forces
the image of every source function into the valuation ring. Uniqueness
also compares extensions on actual principal-open transitions. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Marking Tail Tail.InfinityChart
variable {A B : Type} [CommRing A] [CommRing B]

def Extends (f : A →+* B) : Prop :=
  ∀ (L : Type) [Field L] (V : ValuationSubring L) (x : A →+* V) (y : B →+* L),
    (∀ a, y (f a) = x a) →
      ∃! z : B →+* V, (∀ a, z (f a) = x a) ∧ ∀ b, y b = (z b : L)

theorem extends_integral (f : A →+* B) (hf : f.IsIntegral) : Extends f := by
  intro L _ V x y h
  have hy (b : B) : y b ∈ V := by
    have hint := (hf b).map y
    rw [show y.comp f = (algebraMap V L).comp x from RingHom.ext h] at hint
    obtain ⟨v,hv⟩ := (isIntegrallyClosed_iff L).mp
      (inferInstance : IsIntegrallyClosed V) hint.of_comp
    exact hv ▸ v.property
  let z : B →+* V := y.codRestrict V hy
  refine ⟨z,⟨fun a => Subtype.ext (h a),fun _ => rfl⟩,?_⟩
  exact fun w hw => RingHom.ext fun b => Subtype.ext (hw.2 b).symm

theorem agree_on_open {L : Type} [Field L] (V : ValuationSubring L)
    (a : A) (b : B) (e : Localization.Away a ≃+* Localization.Away b)
    (x : A →+* V) (y : B →+* V) (ha : IsUnit (x a)) (hb : IsUnit (y b))
    (eq : ∀ t, (x t : L) =
      (IsLocalization.Away.lift b hb (e (algebraMap A _ t)) : L)) :
    (IsLocalization.Away.lift a ha : Localization.Away a →+* V) =
      (IsLocalization.Away.lift b hb).comp e.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro t
    rw [RingHom.comp_apply,IsLocalization.Away.lift_eq]
    exact Subtype.ext (eq t)

variable {k : Type} [Field k] [CharP k 23] {i : Tail} {p : i.InfinityChart k}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}

def ChartExtension (p : i.InfinityChart k) (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23) :
    Prop :=
  Extends (algebraMap (Polynomial k) (FinitePlace.Base i k)) ∧
    (∀ l, p.Presents F l → Extends l)

theorem chart_extension (h : p.PointedCharts F) : ChartExtension p F :=
  ⟨extends_integral _ (RingHom.finite_algebraMap.mpr h.affine.finite).to_isIntegral,
    fun l hl => extends_integral l hl.2.1.to_isIntegral⟩

theorem finite_extension {R : Type} [CommRing R] [IsDomain R] {E : Type}
    [Field E] [Algebra (Central.quotientBase (FractionRing R)) E]
    {f : A →+* Central.quotientBase (FractionRing R)} (h : FiniteChart f E) :
    let := ((algebraMap (Central.quotientBase (FractionRing R)) E).comp f).toAlgebra
    Extends (algebraMap A (integralClosure A E)) :=
  extends_integral _ (RingHom.finite_algebraMap.mpr h.finite).to_isIntegral

end Mathieu.LocalTails.Global
