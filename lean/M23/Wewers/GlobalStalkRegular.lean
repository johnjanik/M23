import M23.Wewers.GlobalStalkDenominator

/-! The denominators used in the two branches are functions on the
actual central and tail affine charts. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
open Marking Infinity IsLocalRing
namespace Marking
open scoped IntermediateField
variable {k : Type} [Field k]
local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}

theorem polynomial_reg (x : A) :
    ∃ f : Polynomial k, atZero k x.val = inc k ↑f := by
  obtain ⟨x,hx⟩ := x
  have h : x ∈ A := hx
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨f,hf⟩ := h
  change Polynomial.aeval RatFunc.X f = x at hf
  rw [RatFunc.aeval_X_left_eq_algebraMap] at hf
  exact ⟨f,(congrArg (atZero k) hf.symm).trans (atZero_poly f)⟩

variable (k)
def onLine :
    Algebra.adjoin k {(RatFunc.X : RatFunc k)} →+* valuationSubring (atZero k) :=
  (A).val.toRingHom.codRestrict (valuationSubring (atZero k)).toSubring fun x => by
    obtain ⟨f,hf⟩ := polynomial_reg x
    exact ⟨_,hf⟩

theorem line_denominators :
    Denominators (A).toSubring (valuationSubring (atZero k)) := by
  have : IsPrincipalIdealRing (A).toSubring :=
    IsPrincipalIdealRing.of_surjective
      (Polynomial.algEquivOfTranscendental k _ RatFunc.transcendental_X).toRingEquiv
      (Polynomial.algEquivOfTranscendental k _ RatFunc.transcendental_X).surjective
  have : IsFractionRing (A).toSubring (RatFunc k) := by
    apply IsFractionRing.of_field
    intro z
    have hz : z ∈ k⟮(RatFunc.X : RatFunc k)⟯ := by rw [RatFunc.adjoin_X]; trivial
    obtain ⟨a,ha,b,hb,e⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
    exact ⟨⟨_,ha⟩,⟨_,hb⟩,e⟩
  apply dedekind_denominators
  exact fun x hx => (onLine k ⟨x,hx⟩).property
variable {k}

def scalarLine (a : k) : valuationSubring (atZero k) :=
  ⟨RatFunc.C a,show integral _ _ from ⟨_,atZero_C a⟩⟩

theorem scalarLine_mem (a : k) : (scalarLine a).val ∈ A :=
  (A).algebraMap_mem a

theorem scalarLine_val (a : k) : valueAt (atZero k) (scalarLine a) = a := by
  change PowerSeries.constantCoeff (localSeries _ _) = a
  have e : localSeries (atZero k) (scalarLine a) = PowerSeries.C a :=
    inc_inj k ((inc_localSeries _ _).trans (atZero_C a))
  rw [e,PowerSeries.constantCoeff_C]

end Marking

namespace Tail.InfinityChart
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)
local notation "D" => Affine.disk i k

include F in
theorem tail_denominators : Denominators D (valuationSubring p.v) := by
  obtain ⟨_,hD,hF,_⟩ := Affine.normalization i (invert k) F
  have : IsDedekindDomain D := hD
  have : IsFractionRing D (i.Closure k) := hF
  exact dedekind_denominators D _ fun x hx => Affine.disk_regular p ⟨x,hx⟩

def scalarTail (a : k) : valuationSubring p.v :=
  ⟨algebraMap (RatFunc k) _ (RatFunc.C a),show integral _ _ from
    ⟨_,(p.extendsBase _).trans (p.constants _)⟩⟩

omit [CharP k 23] in
theorem scalarTail_mem (a : k) : (p.scalarTail a).val ∈ D := by
  rw [Affine.disk_iff,show (p.scalarTail a).val = _ from (Affine.chart_C i (invert k) a).symm]
  exact RingHom.isIntegralElem_map _

omit [CharP k 23] in
theorem scalarTail_val (a : k) : valueAt p.v (p.scalarTail a) = a := by
  change PowerSeries.constantCoeff (localSeries _ _) = a
  have e : localSeries p.v (p.scalarTail a) = PowerSeries.C a :=
    inc_inj k ((inc_localSeries _ _).trans ((p.extendsBase _).trans (p.constants a)))
  rw [e,PowerSeries.constantCoeff_C]

def onTail (b : M23) : D →+* valuationSubring p.v :=
  ((F.symm b⁻¹).toAlgHom.toRingHom.comp (D).subtype).codRestrict _ fun x =>
    Affine.disk_regular p ⟨_,Affine.disk_mem i k _ x.property⟩

def tailValue (b : M23) : D →+* k := (valueAt p.v).comp (p.onTail F b)

theorem tailValue_surj (b : M23) : Function.Surjective (p.tailValue F b) := by
  intro a
  refine ⟨⟨_,p.scalarTail_mem a⟩,?_⟩
  have e : p.onTail F b ⟨_,p.scalarTail_mem a⟩ = p.scalarTail a :=
    Subtype.ext ((F.symm b⁻¹).commutes _)
  exact (congrArg (valueAt p.v) e).trans (p.scalarTail_val _)

end Tail.InfinityChart
end Mathieu.LocalTails
