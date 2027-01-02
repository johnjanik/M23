import M23.Wewers.IntegralBranchFactors
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! Normalization criterion for the integral monic chart. Irreducibility
of Z^23 - t^m U follows from its t-adic order. A single denominator for
the candidate normal ring proves equality of fraction fields. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch

section
variable {A B : Type} [CommRing A] [CommRing B] [IsDomain B]

/-- The fraction field and the integral closure use the same embedding. -/
def Normalization (g : A →+* B) : Prop :=
  letI := ((algebraMap B (FractionRing B)).comp g).toAlgebra
  Function.Injective g ∧ g.Finite ∧ IsFractionRing A (FractionRing B) ∧
    IsIntegralClosure B A (FractionRing B)

theorem normal_of_denominator [IsIntegrallyClosed B] {g : A →+* B}
    (hi : Function.Injective g) (hf : g.Finite)
    {D : B} (hne : D ≠ 0) (hd : ∀ y : B, ∃ x : A, g x = D*y) : Normalization g := by
  let i := algebraMap B (FractionRing B)
  have ii : Function.Injective i := IsFractionRing.injective _ _
  let := (i.comp g).toAlgebra
  have : FaithfulSMul A (FractionRing B) :=
    (faithfulSMul_iff_algebraMap_injective A _).mpr (ii.comp hi)
  refine ⟨hi,hf,IsFractionRing.of_field A (FractionRing B) ?_,ii,?_⟩
  · intro z
    obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective B z
    obtain ⟨a,ha⟩ := hd x
    obtain ⟨b,hb⟩ := hd y
    refine ⟨a,b,?_⟩
    change i x / i y = i (g a) / i (g b)
    rw [ha,hb,map_mul,map_mul,mul_div_mul_left _ _ ((map_ne_zero_iff i ii).mpr hne)]
  · intro x
    constructor
    · intro hx
      exact IsIntegrallyClosed.isIntegral_iff.mp
        (RingHom.IsIntegralElem.of_comp (f := g) (g := i) hx)
    · rintro ⟨y,rfl⟩
      exact (hf.to_isIntegral y).map i

end

open PowerSeries
variable {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
local notation "S" => PowerSeries R

def eqn (F : S) : Polynomial S := Polynomial.X^23 - Polynomial.C F

theorem domain_of_coprime {m : ℕ} (hm : m.Coprime 23) {U : S} (hu : IsUnit U) :
    IsDomain (AdjoinRoot (eqn (X^m*U))) := by
  have hh : (eqn (X^m*U)).Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  apply AdjoinRoot.isDomain_of_prime
  apply irreducible_iff_prime.mp
  apply (hh.irreducible_iff_irreducible_map_fraction_map (K := FractionRing S)).mpr
  rw [eqn,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C]
  apply irreducible_X_pow_sub_C_of_prime (by decide)
  intro x hx
  have hi : IsIntegral S x := IsIntegral.of_pow (by decide : 0 < 23)
    (by rw [hx]; exact isIntegral_algebraMap)
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [← map_pow] at hx
  have h := congrArg (fun s : S => s.order.toNat) ((IsFractionRing.injective _ _) hx)
  rw [order_pow,nsmul_eq_mul,ENat.toNat_mul,ENat.toNat_natCast,order_mul,order_X_pow,
    order_zero_of_isUnit hu,add_zero,ENat.toNat_natCast] at h
  exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 23)).mp hm.symm ⟨_,h.symm⟩

omit [IsPrincipalIdealRing R] in
theorem injective_on_chart {F : S} [IsDomain (AdjoinRoot (eqn F))]
    (g : AdjoinRoot (eqn F) →+* S)
    (hi : Function.Injective (g.comp (AdjoinRoot.of (eqn F)))) : Function.Injective g := by
  have hm : (eqn F).Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have := hm.finite_adjoinRoot
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  obtain ⟨r,hr,y,hy⟩ := (IsIntegral.of_finite S x).isAlgebraic.exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  apply hr
  apply hi
  rw [map_zero,RingHom.comp_apply,← AdjoinRoot.algebraMap_eq,hy,map_mul,hx,zero_mul]

end Mathieu.LocalTails.Central.Branch
