import M23.Wewers.CentralAction
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
A common polynomial equation over a coefficient ring and the central
degree after including the quotient by the order-eleven action. This
calculation concerns the generic points of the components. It does not
identify the normalization at the two attachment nodes.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial
open scoped IntermediateField

section Integral
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Clear denominators before reducing the coefficients. -/
def integralEquation (η ζ : R) (j : Position) : R[X][X] :=
  C (factors (11-jump j) η (ζ ^ exponent (flip j))) * X ^ 23 -
    C (factors (11-jump j) η 1)

theorem integralEquation_map (φ : R →+* S) (η ζ : R) (j : Position) :
    (integralEquation η ζ j).map (Polynomial.mapRingHom φ) =
      integralEquation (φ η) (φ ζ) j := by
  unfold integralEquation
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_C]
  change C ((factors _ _ _).map φ) * _ - C ((factors _ _ _).map φ) = _
  rw [factors_map, factors_map, map_pow, map_one]

end Integral

variable {K : Type*} [Field K]

/-- At the generic point of the central coordinate, the cleared
equation differs from the monic one only by a nonzero scalar. -/
theorem generic_equation (η ζ : K) (j : Position) :
    ∃ a : RatFunc K, a ≠ 0 ∧
      (integralEquation η ζ j).map (algebraMap K[X] (RatFunc K)) =
        C a * equation η ζ j := by
  refine ⟨algebraMap K[X] (RatFunc K) (factors (11-jump j) η (location ζ (flip j))),
    RatFunc.algebraMap_ne_zero (factors_ne_zero _ _ _), ?_⟩
  unfold integralEquation equation ratio location
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, mul_sub, ← map_mul, mul_div_cancel₀ _
    (RatFunc.algebraMap_ne_zero (factors_ne_zero _ _ _))]

/-- The base coordinate v = a^11 inside K(a). -/
abbrev quotientBase (K : Type*) [Field K] : IntermediateField K (RatFunc K) :=
  K⟮(RatFunc.X : RatFunc K) ^ 11⟯

theorem quotient_degree (K : Type*) [Field K] :
    Module.finrank (quotientBase K) (RatFunc K) = 11 := by
  unfold quotientBase
  rw [RatFunc.finrank_eq_max_natDegree, ← RatFunc.algebraMap_X, ← map_pow,
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_X_pow, natDegree_one]
  decide

/-- After adjoining the actual Kummer coordinate one obtains the
degree 253 extension above v. -/
theorem total_degree (η ζ : K) (j : Position) :
    Module.finrank (quotientBase K) (Cover η ζ j) = 253 := by
  rw [← Module.finrank_mul_finrank (quotientBase K) (RatFunc K) (Cover η ζ j),
    degree, quotient_degree]

end Mathieu.LocalTails.Central
