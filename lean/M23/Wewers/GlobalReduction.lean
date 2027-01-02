import M23.Wewers.GlobalReductionDVR
import M23.Wewers.GlobalReductionFraction

/-! Identification of the integral closure in the specified degree-23
extension. This uses the image of the chosen root in that field. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Polynomial
variable {A L K E : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field L] [Field K] [Field E] [Algebra K E]

theorem reduced_normalization (φ : A →+* L) (hs : Function.Surjective φ) {π : A}
    (hk : RingHom.ker φ = Ideal.span {π}) (P : A[X]) (hm : P.Monic)
    (hd : P.natDegree = 23) (hi : Irreducible (P.map φ))
    (f : A →+* K) (hf : let := f.toAlgebra; IsFractionRing A K)
    (he : Module.finrank K E = 23) (y : E) (hy : P.eval₂ ((algebraMap K E).comp f) y = 0) :
    Function.Injective (AdjoinRoot.lift _ _ hy) ∧
    ∀ z : E, ((algebraMap K E).comp f).IsIntegralElem z ↔
      ∃ t : AdjoinRoot P, AdjoinRoot.lift _ _ hy t = z := by
  obtain ⟨hD,hL,hV,_⟩ := reduction φ hs hk P hm hd hi
  let := f.toAlgebra
  have : IsFractionRing A K := hf
  let := ((algebraMap K E).comp f).toAlgebra
  let := (AdjoinRoot.lift _ _ hy).toAlgebra
  have : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A (AdjoinRoot P) E :=
    IsScalarTower.of_algebraMap_eq fun _ => (AdjoinRoot.lift_of hy).symm
  have : Module.Finite A (AdjoinRoot P) := Module.Finite.of_basis (AdjoinRoot.powerBasis' hm).basis
  have hr : Module.finrank A (AdjoinRoot P) = 23 := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' hm).basis]
    simp [AdjoinRoot.powerBasis',hd]
  have : IsFractionRing (AdjoinRoot P) E := fraction_of_rank (FractionRing (AdjoinRoot P)) he hr
  have : IsIntegralClosure (AdjoinRoot P) A E :=
    IsIntegralClosure.of_isIntegrallyClosed (AdjoinRoot P) A E
  exact ⟨IsFractionRing.injective (AdjoinRoot P) E,
    fun _ => IsIntegralClosure.isIntegral_iff (A:=AdjoinRoot P)⟩

end Mathieu.LocalTails.Global
