import M23.Wewers.CentralWitness
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Expand the integral monic equation on each of the 22 marked sections.
The two orbits stay disjoint modulo 23. On the second orbit the relevant
exponent of the integral coordinate Z = B Y is 22 times the exponent of B. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open IsLocalRing

variable {R : Type} [CommRing R]
def scale (ζ : R) (j : Position) (bottom : Bool) : R :=
  if bottom then ζ ^ exponent (flip j) else 1

def point (η ζ : R) (j : Position) (bottom : Bool) (i : Fin 11) :=
  scale ζ j bottom * η ^ index i

def weight (j : Position) (bottom : Bool) (i : Fin 11) :=
  if bottom then n (11-jump j) i * 22 else n (11-jump j) i

theorem weight_coprime (j : Position) (bottom : Bool) (i : Fin 11) :
    Nat.Coprime (weight j bottom i) 23 := by
  have h : 11-jump j = 3 ∨ 11-jump j = 4 := by unfold jump; split <;> decide
  have hn : ∀ l, Nat.Coprime (n (11-jump j) l) 23 := by
    rcases h with h|h <;> rw [h] <;> decide +kernel
  cases bottom
  · exact hn i
  · exact (hn i).mul_left (by decide)

private theorem point_inj {k : Type} [Field k] {η ζ : k}
    (hη : IsPrimitiveRoot η 11) (hζ : IsPrimitiveRoot ζ 12)
    (j : Position) : Function.Injective (fun v : Bool × Fin 11 => point η ζ j v.1 v.2) := by
  have hs (b : Bool) : scale ζ j b ≠ 0 := by
    cases b
    · exact one_ne_zero
    · exact pow_ne_zero _ (hζ.ne_zero (by decide))
  have hp (b : Bool) (i : Fin 11) : point η ζ j b i ^ 11 = scale ζ j b ^ 11 := by
    rw [point,mul_pow,← pow_mul,Nat.mul_comm (index i),pow_mul,hη.pow_eq_one,one_pow,mul_one]
  rintro ⟨b,i⟩ ⟨c,l⟩ (e : point η ζ j b i = point η ζ j c l)
  have be : b = c := by
    have he := congrArg (· ^ 11) e
    rw [hp,hp] at he
    have h : scale ζ j true ^ 11 ≠ scale ζ j false ^ 11 := by
      change location ζ (flip j) ^ 11 ≠ (1 : k) ^ 11
      rw [second_mark hζ,one_pow]
      exact (location_signature hζ j).1
    cases b <;> cases c
    · rfl
    · exact (h he.symm).elim
    · exact (h he).elim
    · rfl
  subst c
  have hi := show ∀ m, index m < 11 by decide
  have eq := hη.pow_inj (hi i) (hi l) (mul_left_cancel₀ (hs b) e)
  rw [(show ∀ x y, index x = index y → x = y by decide) i l eq]

variable [IsDomain R] [IsLocalRing R] [CharP (ResidueField R) 23] {η ζ : R}

theorem separate (hη : IsPrimitiveRoot η 11) (hζ : IsPrimitiveRoot ζ 12) (j : Position)
    {s t : Bool × Fin 11} (hne : s ≠ t) :
    IsUnit (point η ζ j s.1 s.2 - point η ζ j t.1 t.2) := by
  have : NeZero ((11 : ℕ) : ResidueField R) := NeZero.of_not_dvd _ (by decide : ¬23 ∣ 11)
  have : NeZero ((12 : ℕ) : ResidueField R) := NeZero.of_not_dvd _ (by decide : ¬23 ∣ 12)
  have h := point_inj (primitive_specialize (residue R) (by decide : 0 < 11) hη)
    (primitive_specialize (residue R) (by decide : 0 < 12) hζ) j
  rw [← residue_ne_zero_iff_isUnit,map_sub,sub_ne_zero]
  simpa only [point,scale,apply_ite,map_one,map_pow,map_mul] using h.ne hne

open PowerSeries
omit [IsDomain R] [IsLocalRing R] [CharP (ResidueField R) 23] in
def translated (η ζ : R) (j : Position) (s : Bool × Fin 11) (b : Bool) : PowerSeries R :=
  Polynomial.eval₂ C (X + C (point η ζ j s.1 s.2)) (factors (11-jump j) η (scale ζ j b))

def sectionRHS (η ζ : R) (j : Position) (b : Bool) (i : Fin 11) : PowerSeries R :=
  translated η ζ j (b,i) false * (translated η ζ j (b,i) true)^22

private theorem orbit (hη : IsPrimitiveRoot η 11) (hζ : IsPrimitiveRoot ζ 12) (j : Position)
    (s : Bool × Fin 11) (b : Bool) :
    ∃ U : PowerSeries R, IsUnit U ∧ translated η ζ j s b =
      X^(if s.1 = b then n (11-jump j) s.2 else 0) * U := by
  let t (i : Fin 11) := (X + C (point η ζ j s.1 s.2) - C (point η ζ j b i)) ^ n (11-jump j) i
  have eq : translated η ζ j s b = ∏ i, t i := by
    simp only [translated,factors,Polynomial.eval₂_finsetProd,Polynomial.eval₂_pow,Polynomial.eval₂_sub,
      Polynomial.eval₂_X,Polynomial.eval₂_C,t,point]
  have unit (i : Fin 11) (h : s ≠ (b,i)) : IsUnit (t i) := by
    apply IsUnit.pow
    rw [isUnit_iff_constantCoeff,map_sub,map_add,constantCoeff_X,zero_add,
      constantCoeff_C,constantCoeff_C]
    exact separate hη hζ j h
  rw [eq]
  split
  · rename_i h
    refine ⟨∏ i ∈ Finset.univ.erase s.2, t i,?_,?_⟩
    · apply Finset.prod_induction _ IsUnit (fun _ _ x y => x.mul y) isUnit_one
      intro i hi
      exact unit i fun e => (Finset.mem_erase.mp hi).1 (congrArg Prod.snd e.symm)
    · rw [← Finset.mul_prod_erase _ t (Finset.mem_univ s.2)]
      simp [t,h]
  · rename_i h
    refine ⟨∏ i, t i,?_,by simp⟩
    apply Finset.prod_induction _ IsUnit (fun _ _ x y => x.mul y) isUnit_one
    exact fun i _ => unit i fun e => h (congrArg Prod.fst e)

theorem factor_section (hη : IsPrimitiveRoot η 11) (hζ : IsPrimitiveRoot ζ 12)
    (j : Position) (b : Bool) (i : Fin 11) :
    ∃ U : PowerSeries R, IsUnit U ∧ sectionRHS η ζ j b i = X^weight j b i * U := by
  obtain ⟨A,hA,ea⟩ := orbit hη hζ j (b,i) false
  obtain ⟨B,hB,eb⟩ := orbit hη hζ j (b,i) true
  refine ⟨A * B^22,hA.mul (hB.pow 22),?_⟩
  rw [sectionRHS,ea,eb]
  cases b <;> simp [weight,mul_pow,pow_mul] <;> ring

end Mathieu.LocalTails.Central.Branch
