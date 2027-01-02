import M23.CentralDatum
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
The explicit degree-23 extension above the central cyclic coordinate.
Use roots of unity in the two products, so the same equation has meaning
over an integral coefficient ring, its fraction field and its residue field.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial

/-- Discrete logarithms of the labelled square residues with respect to 2. -/
def index (i : Fin 11) : ℕ := ![0,1,8,2,9,3,5,10,7,4,6] i

section
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Product for a marked orbit. The denominator uses the same exponents,
corresponding to the opposite residue class. -/
def factors (d : ℕ) (η u : R) : R[X] :=
  ∏ i : Fin 11, (X - C (u * η ^ index i)) ^ n d i

theorem factors_map (φ : R →+* S) (d : ℕ) (η u : R) :
    (factors d η u).map φ = factors d (φ η) (φ u) := by
  simp only [factors, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_mul, map_mul, map_pow]

end
variable {K : Type*} [Field K] {η r ζ : K}

private theorem mult_pow {P : K[X]} (hp : P ≠ 0) (x : K) (m : ℕ) :
    rootMultiplicity x (P^m) = m * rootMultiplicity x P := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih, Nat.succ_mul]

theorem factors_ne_zero (d : ℕ) (η u : K) : factors d η u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _)

theorem factors_at_one (d : ℕ) (hη : IsPrimitiveRoot η 11) :
    rootMultiplicity 1 (factors d η 1) = 1 := by
  let F := fun i : Fin 11 => (X - C ((1 : K) * η ^ index i)) ^ n d i
  have first : F 0 = X - C 1 := by
    have h : n d 0 = 1 := by
      unfold n
      rw [show z 0 = 1 from rfl, Nat.cast_one, one_pow]; rfl
    simp only [F,h,show index 0 = 0 from rfl,pow_zero,mul_one,pow_one]
  let Q := ∏ i ∈ Finset.univ.erase (0 : Fin 11), F i
  have hn : ¬ Q.IsRoot 1 := by
    rw [IsRoot.def]
    unfold Q
    rw [eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    rw [show F i = _ from rfl, eval_pow, eval_sub, eval_X, eval_C, one_mul]
    apply pow_ne_zero
    apply sub_ne_zero.mpr
    intro h
    have l := (show ∀ i, index i < 11 by decide) i
    have e := hη.pow_inj (by decide : 0 < 11) l ((pow_zero η).trans h)
    exact (Finset.mem_erase.mp hi).1 ((show ∀ i, 0 = index i → i = 0 by decide) i e)
  have e : F 0 * Q = factors d η 1 := Finset.mul_prod_erase _ F (Finset.mem_univ _)
  have he : F 0 * Q ≠ 0 := e.symm ▸ factors_ne_zero _ _ _
  rw [← e, rootMultiplicity_mul he, rootMultiplicity_eq_zero hn, first,
    rootMultiplicity_X_sub_C_self, add_zero]

theorem factors_away (d : ℕ) (hη : IsPrimitiveRoot η 11) (hr : r^11 ≠ 1) :
    rootMultiplicity 1 (factors d η r) = 0 := by
  apply rootMultiplicity_eq_zero
  rw [IsRoot.def, factors, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  rw [eval_pow, eval_sub, eval_X, eval_C]
  apply pow_ne_zero
  apply sub_ne_zero.mpr
  intro h
  apply hr
  have u := congrArg (· ^ 11) h.symm
  rwa [mul_pow, ← pow_mul, Nat.mul_comm (index i), pow_mul, hη.pow_eq_one, one_pow,
    mul_one, one_pow] at u

def ratio (d : ℕ) (η r : K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (factors d η 1) / algebraMap K[X] (RatFunc K) (factors d η r)

theorem ratio_ne_zero (d : ℕ) (η r : K) : ratio d η r ≠ 0 := by
  have ne (u : K) := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr
    (factors_ne_zero d η u)
  exact div_ne_zero (ne 1) (ne r)

/-- The principal divisor has multiplicity one at the distinguished pole
of the logarithmic differential. This rules out a 23rd power in either
characteristic, independently of the choice of constant field. -/
theorem ratio_not_power (d : ℕ) (hη : IsPrimitiveRoot η 11) (hr : r ^ 11 ≠ 1)
    (b : RatFunc K) : b ^ 23 ≠ ratio d η r := by
  intro h
  let φ := algebraMap K[X] (RatFunc K)
  have inj := RatFunc.algebraMap_injective K
  have h1 : φ b.denom ≠ 0 := (map_ne_zero_iff _ inj).mpr b.denom_ne_zero
  have h2 : φ (factors d η r) ≠ 0 := (map_ne_zero_iff _ inj).mpr (factors_ne_zero _ _ _)
  have e : b.num ^ 23 * factors d η r = factors d η 1 * b.denom ^ 23 := by
    apply inj
    rw [map_mul,map_pow,map_mul,map_pow]
    apply (div_eq_div_iff (pow_ne_zero _ h1) h2).mp
    rw [← div_pow, RatFunc.num_div_denom]
    exact h
  have hright := mul_ne_zero (factors_ne_zero d η 1) (pow_ne_zero 23 b.denom_ne_zero)
  have hleft := e.symm ▸ hright
  have hn : b.num ≠ 0 := fun hb => hleft (by rw [hb,zero_pow (by decide : 23 ≠ 0),zero_mul])
  have he := congrArg (rootMultiplicity (1 : K)) e
  rw [rootMultiplicity_mul hleft,rootMultiplicity_mul hright,mult_pow hn,
    mult_pow b.denom_ne_zero,factors_away d hη hr,factors_at_one d hη] at he
  omega

/-- The second orbit starts at the inverse of the supplied marked location. -/
theorem second_mark (hz : IsPrimitiveRoot ζ 12) (j : Position) :
    location ζ (flip j) ^ 11 = location ζ j := by
  rw [← (location_signature hz j).2.2, ← pow_mul, show 23 * 11 = 12 * 21 + 1 by decide,
    pow_succ, pow_mul]
  have h : location ζ j ^ 12 = 1 := by
    unfold location
    rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  rw [h, one_pow, one_mul]

def equation (η ζ : K) (j : Position) : (RatFunc K)[X] :=
  X^23 - C (ratio (11-jump j) η (location ζ (flip j)))

abbrev Cover (η ζ : K) (j : Position) := AdjoinRoot (equation η ζ j)

theorem equation_irreducible (hη : IsPrimitiveRoot η 11) (hz : IsPrimitiveRoot ζ 12)
    (j : Position) : Irreducible (equation η ζ j) := by
  apply irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 23)
  apply ratio_not_power _ hη
  rw [second_mark hz j]
  exact (location_signature hz j).1

theorem degree (η ζ : K) (j : Position) : Module.finrank (RatFunc K) (Cover η ζ j) = 23 := by
  have h : Monic (equation η ζ j) := monic_X_pow_sub_C _ (by decide)
  rw [(AdjoinRoot.powerBasis' h).finrank, AdjoinRoot.powerBasis'_dim, equation,
    natDegree_X_pow_sub_C]

theorem root_equation (η ζ : K) (j : Position) :
    AdjoinRoot.root (equation η ζ j) ^ 23 =
      AdjoinRoot.of (equation η ζ j) (ratio (11-jump j) η (location ζ (flip j))) := by
  have h := AdjoinRoot.mk_self (f := equation η ζ j)
  unfold equation at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] at h
  exact h

theorem separable [CharZero K] (η ζ : K) (j : Position) : (equation η ζ j).Separable :=
  separable_X_pow_sub_C _ (by norm_num) (ratio_ne_zero _ _ _)

section Residue
variable [CharP K 23]

theorem primitive_two : IsPrimitiveRoot (2 : K) 11 := by
  have hz : IsPrimitiveRoot (2 : ZMod 23) 11 := by
    rw [IsPrimitiveRoot.iff (by decide : 0 < 11)]
    refine ⟨by decide, fun i hi h ↦ ?_⟩
    exact (show ∀ j : Fin 11, 0 < j.val → (2 : ZMod 23) ^ j.val ≠ 1 by decide) ⟨i,h⟩ hi
  simpa only [map_ofNat] using hz.map_of_injective (ZMod.castHom_injective K (n := 23))

theorem two_index (i : Fin 11) : (2 : K)^index i = z i := by
  have h : ∀ a, (2 : ZMod 23)^index a = z a := by decide
  simpa only [map_pow,map_natCast,map_ofNat] using
    congrArg (ZMod.castHom (dvd_refl 23) K) (h i)

theorem ratio_eq_kummer (d : ℕ) (r : K) :
    ratio d 2 r = kummer d RatFunc.X (RatFunc.C r) := by
  have e (u : K) : algebraMap K[X] (RatFunc K) (factors d 2 u) =
      orbit d RatFunc.X (RatFunc.C u) := by
    simp only [factors, orbit, map_prod, map_pow, map_sub, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, two_index, map_mul, map_natCast]
  rw [ratio,e,e,map_one]
  rfl

theorem purely_inseparable (hz : IsPrimitiveRoot ζ 12) (j : Position) :
    IsPurelyInseparable (RatFunc K) (Cover 2 ζ j) := by
  let E := equation 2 ζ j
  have : Fact (Irreducible E) := ⟨equation_irreducible primitive_two hz j⟩
  have : CharP (AdjoinRoot E) 23 := CharP.of_ringHom_of_ne_zero (AdjoinRoot.of E) 23 (by decide)
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  rw [isPurelyInseparable_iff_pow_mem (RatFunc K) 23]
  intro x
  refine ⟨1, ?_⟩
  rw [pow_one]
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, add_pow_char]
    exact Subring.add_mem _ hp hq
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_pow, ← pow_mul, Nat.mul_comm k,
      pow_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, root_equation]
    exact ⟨a^23 * ratio (11 - jump j) 2 (location ζ (flip j)) ^ k, by
      rw [map_mul,map_pow,map_pow]; rfl⟩

end Residue
end Mathieu.LocalTails.Central
