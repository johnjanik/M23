import M23.Wewers.IntegralNode
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Finiteness

/-! Finiteness of the actual integral closures. For a node chart
A = R₀[u,v]/(uv-d), use the finite faithful subring R = R₀[u+v].
The trace argument over R applies to the same closure because A is
integral over R. This does not require a normality assumption on A. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open IntegralNode Polynomial
open scoped nonZeroDivisors

variable {A B : Type} [CommRing A] [Field B] [CharZero B]

theorem normalization_finite (R : Type) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [IsNoetherianRing R] [IsDomain A]
    [Algebra R A] [Module.Finite R A] [FaithfulSMul R A]
    (f : A →+* B) (hf : let := f.toAlgebra; IsFractionRing A B)
    (E : Type) [Field E] [Algebra B E] [FiniteDimensional B E] :
    let := ((algebraMap B E).comp f).toAlgebra
    Module.Finite A (integralClosure A E) := by
  let := f.toAlgebra
  have : IsFractionRing A B := hf
  let := ((algebraMap B E).comp f).toAlgebra
  let := (f.comp (algebraMap R A)).toAlgebra
  let := ((algebraMap A E).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower A B E := .of_algebraMap_eq' rfl
  have : IsScalarTower R A B := .of_algebraMap_eq' rfl
  have : IsScalarTower R A E := .of_algebraMap_eq' rfl
  have : IsScalarTower R B E := .of_algebraMap_eq' rfl
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr
    ((IsFractionRing.injective A B).comp (FaithfulSMul.algebraMap_injective R A))
  let K := FractionRing R
  let := FractionRing.liftAlgebra R B
  let := ((algebraMap B E).comp (algebraMap K B)).toAlgebra
  have : CharZero K := (algebraMap K B).charZero
  have : IsScalarTower K B E := .of_algebraMap_eq' rfl
  have : IsScalarTower R K E := IsScalarTower.to₁₂₄ R K B E
  have : FiniteDimensional K B := Module.Finite.of_isLocalization R A R⁰
  have : FiniteDimensional K E := Module.Finite.trans B E
  let D := integralClosure A E
  have : IsIntegralClosure D R E := by
    refine ⟨Subtype.val_injective,fun hx => ⟨⟨_,hx.tower_top⟩,rfl⟩,?_⟩
    rintro ⟨z,rfl⟩
    exact isIntegral_trans (A := A) _ z.property
  have : Module.Finite R D := IsIntegralClosure.finite R K E D
  exact Module.Finite.of_restrictScalars_finite R A D

variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

theorem chart_finite (d : R) [IsDomain (Chart d)] (f : Chart d →+* B)
    (hf : let := f.toAlgebra; IsFractionRing (Chart d) B)
    (E : Type) [Field E] [Algebra B E] [FiniteDimensional B E] :
    let := ((algebraMap B E).comp f).toAlgebra
    Module.Finite (Chart d) (integralClosure (Chart d) E) := by
  obtain ⟨hm,hd⟩ := monic d
  have : Module.Finite R[X] (Chart d) := hm.finite_adjoinRoot
  have : FaithfulSMul R[X] (Chart d) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (AdjoinRoot.of.injective_of_monic_of_degree_pos hm
      (natDegree_pos_iff_degree_pos.mp (by rw [hd]; decide)))
  exact normalization_finite R[X] f hf E

theorem line_finite (f : R[X] →+* B)
    (hf : let := f.toAlgebra; IsFractionRing R[X] B)
    (E : Type) [Field E] [Algebra B E] [FiniteDimensional B E] :
    let := ((algebraMap B E).comp f).toAlgebra
    Module.Finite R[X] (integralClosure R[X] E) :=
  normalization_finite R[X] f hf E

end Mathieu.LocalTails.Global
