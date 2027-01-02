import M23.Wewers.GlobalVertical
import M23.Wewers.GlobalCompletionBranchField

/-! The coefficient of the central Kummer equation is integral at
the vertical prime. One element realizes both the generic coefficient
and its reduction, with no change of Kummer generator. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Central Central.Branch IsLocalRing Polynomial
variable {R A : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [CommRing A] [Algebra R[X] A]
local notation "k" => ResidueField R
local notation "K" => FractionRing R
local notation "ρ" => residue R
local notation "ι" => algebraMap R K

omit [IsDomain R] in
theorem denominator_unit (η ζ : R) (j : Position)
    (hloc : IsLocalization (verticalPrime R).primeCompl A) :
    IsUnit (algebraMap R[X] A (denominator η ζ j)) := by
  have hy : (denominator η ζ j).map ρ ≠ 0 := by
    rw [denominator,factors_map]
    exact factors_ne_zero _ _ _
  exact IsLocalization.map_units A (⟨denominator η ζ j,fun h => hy (RingHom.mem_ker.mp h)⟩ :
    (verticalPrime R).primeCompl)

theorem vertical_rhs (η ζ : R) (j : Position)
    (α : A →+* RatFunc K) (φ : A →+* RatFunc k)
    (hα : ∀ p, α (algebraMap R[X] A p) = generic R p)
    (hφ : ∀ p, φ (algebraMap R[X] A p) = algebraMap (Polynomial k) (RatFunc k) (p.map ρ))
    (hloc : IsLocalization (verticalPrime R).primeCompl A) :
    ∃ b : A, (X^23-C b).map α = equation (ι η) (ι ζ) j ∧
      (X^23-C b).map φ = equation (ρ η) (ρ ζ) j := by
  obtain ⟨v,hv⟩ := (denominator_unit η ζ j hloc).exists_right_inv
  let b := algebraMap R[X] A (numerator η j) * v
  have hb : b * algebraMap R[X] A (denominator η ζ j) = algebraMap R[X] A (numerator η j) := by
    unfold b
    rw [mul_assoc,mul_comm v,hv,mul_one]
  refine ⟨b,?_,?_⟩
  · have he := congrArg α hb
    rw [_root_.map_mul,hα,hα] at he
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,Branch.generic_equation,
      (eq_div_iff (generic_denominator η ζ j)).mpr he]
  · have he := congrArg φ hb
    rw [_root_.map_mul,hφ,hφ] at he
    have hu := (denominator_unit η ζ j hloc).map φ
    rw [hφ] at hu
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,(eq_div_iff hu.ne_zero).mpr he]
    unfold equation ratio location numerator denominator
    rw [factors_map,factors_map,map_one,_root_.map_pow]

end Mathieu.LocalTails.Global
