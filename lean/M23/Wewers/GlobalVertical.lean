import M23.Wewers.GlobalCompletionBranchBase
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! The generic point of the special affine line. Its local ring is
a DVR with the original uniformizer, fraction field K(X), and residue
field k(X). Both maps agree with the specified polynomial maps. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Central.Branch IsLocalRing Polynomial

abbrev verticalPrime (R : Type) [CommRing R] [IsLocalRing R] : Ideal R[X] :=
  RingHom.ker (Polynomial.mapRingHom (residue R))

instance verticalPrime_prime (R : Type) [CommRing R] [IsLocalRing R] :
    (verticalPrime R).IsPrime := RingHom.ker_isPrime _

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
local notation "k" => ResidueField R
local notation "K" => FractionRing R
local notation "ρ" => residue R
local notation "J" => verticalPrime R
local notation "A" => Localization.AtPrime J
local notation "B" => RatFunc K
local notation "D" => RatFunc k

theorem vertical_maximal (hπ : Irreducible π) :
    maximalIdeal A = Ideal.span {algebraMap R[X] A (C π)} := by
  have h : J = Ideal.span {C π} := by
    unfold verticalPrime
    rw [Polynomial.ker_mapRingHom,ker_residue,hπ.maximalIdeal_eq,Ideal.map_span,
      Set.image_singleton]
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal J A]
  exact (congrArg (Ideal.map (algebraMap R[X] A)) h).trans (by
    rw [Ideal.map_span,Set.image_singleton])

theorem vertical_dvr (hπ : Irreducible π) : IsDiscreteValuationRing A := by
  have hn : ¬ IsField A := by
    rw [isField_iff_maximalIdeal_eq,vertical_maximal hπ,Ideal.span_singleton_eq_bot,
      IsLocalization.to_map_eq_zero_iff A (Ideal.primeCompl_le_nonZeroDivisors J)]
    exact C_ne_zero.mpr hπ.ne_zero
  exact ((IsDiscreteValuationRing.TFAE A hn).out 1 5).mpr
    (show (maximalIdeal A).IsPrincipal from ⟨⟨_,vertical_maximal hπ⟩⟩)

theorem vertical_fraction :
    ∃ α : A →+* B, (let := α.toAlgebra; IsFractionRing A B) ∧
      ∀ p, α (algebraMap R[X] A p) = generic R p := by
  have hu (p : (verticalPrime R).primeCompl) : IsUnit (generic R p.val) := by
    apply isUnit_iff_ne_zero.mpr
    exact (map_ne_zero_iff _ generic_injective).mpr
      (nonZeroDivisors.ne_zero (Ideal.primeCompl_le_nonZeroDivisors J p.property))
  let α : A →+* B := IsLocalization.lift hu
  have he (p : R[X]) : α (algebraMap R[X] A p) = generic R p := IsLocalization.lift_eq hu _
  refine ⟨α,?_,he⟩
  let := (generic R).toAlgebra
  let := α.toAlgebra
  have : IsFractionRing R[X] B := generic_fraction
  have : IsScalarTower R[X] A B := IsScalarTower.of_algebraMap_eq fun p => (he p).symm
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (verticalPrime R).primeCompl A B

theorem vertical_residue :
    ∃ φ : A →+* D, Function.Surjective φ ∧
      ∀ p, φ (algebraMap R[X] A p) = algebraMap (Polynomial k) D (p.map ρ) := by
  let f := (algebraMap (Polynomial k) D).comp (mapRingHom ρ)
  have hu (p : (verticalPrime R).primeCompl) : IsUnit (f p.val) := by
    apply isUnit_iff_ne_zero.mpr
    exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial k) D)).mpr
      (fun h => p.property (RingHom.mem_ker.mpr h))
  let φ : A →+* D := IsLocalization.lift hu
  have he (p : R[X]) : φ (algebraMap R[X] A p) = algebraMap (Polynomial k) D (p.map ρ) :=
    IsLocalization.lift_eq hu p
  refine ⟨φ,?_,he⟩
  intro z
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective (Polynomial k) z
  obtain ⟨u,rfl⟩ := Polynomial.map_surjective ρ residue_surjective x
  obtain ⟨v,rfl⟩ := Polynomial.map_surjective ρ residue_surjective y
  let b : (verticalPrime R).primeCompl := ⟨v,fun h =>
    nonZeroDivisors.ne_zero hy (RingHom.mem_ker.mp h)⟩
  refine ⟨IsLocalization.mk' A u b, (eq_div_iff (hu b).ne_zero).mpr ?_⟩
  rw [← he,← show φ (algebraMap R[X] A b.val) = f b.val from he _,← _root_.map_mul]
  exact congrArg φ (IsLocalization.mk'_spec A u b)

theorem vertical (hπ : Irreducible π) :
    ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : IsLocalRing S)
      (_ : IsDiscreteValuationRing S) (_ : Algebra R[X] S)
      (α : S →+* B) (φ : S →+* D),
      (let := α.toAlgebra; IsFractionRing S B) ∧ Function.Surjective φ ∧
      (∀ p, α (algebraMap R[X] S p) = generic R p) ∧
      (∀ p, φ (algebraMap R[X] S p) = algebraMap (Polynomial k) D (p.map ρ)) ∧
      IsLocalization (verticalPrime R).primeCompl S ∧
      RingHom.ker φ = Ideal.span {algebraMap R[X] S (C π)} := by
  obtain ⟨α,ha,he⟩ := vertical_fraction (R := R)
  obtain ⟨φ,hs,hf⟩ := vertical_residue (R := R)
  exact ⟨A,inferInstance,inferInstance,inferInstance,vertical_dvr hπ,inferInstance,α,φ,ha,hs,he,hf,inferInstance,
    (eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective φ hs)).trans (vertical_maximal hπ)⟩

end Mathieu.LocalTails.Global
