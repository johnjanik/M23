import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Rescale a Kummer coordinate 1 + λ^h X. The integral polynomial below
is defined before reduction, without dividing by an element of the base
ring. Its special fibre is the Artin–Schreier polynomial X^23 - X.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial
variable {R S : Type} [CommRing R] [CommRing S]

def scaledPower (h : ℕ) (lam : R) : R[X] :=
  X^23 - ∑ i ∈ Finset.range 22,
    ((Nat.choose 23 (i + 1) / 23 : ℕ) : R[X]) * (C (lam ^ h)) ^ i * X ^ (i+1)

private theorem scaled_term (u : R[X]) (hu : u ^ 22 = -23)
    (i : ℕ) (hi : i ∈ Finset.range 22) :
    (u * X) ^ (i + 1) * (Nat.choose 23 (i+1) : R[X]) =
      -(u ^ 23 * (((Nat.choose 23 (i+1) / 23 : ℕ) : R[X]) * u ^ i * X ^ (i+1))) := by
  have hp : Nat.Prime 23 := by decide
  have hd := hp.dvd_choose_self (Nat.succ_ne_zero i)
    (show i + 1 < 23 by have := Finset.mem_range.mp hi; omega)
  have e := congrArg (fun n : ℕ => (n : R[X])) (Nat.mul_div_cancel' hd)
  simp only [Nat.cast_mul, Nat.cast_ofNat] at e
  rw [← e, mul_pow, pow_succ u i, pow_succ u 22, hu]
  ring

/-- The cleared identity holds even if the base has zero divisors. -/
theorem scaledPower_identity (h : ℕ) (lam : R) (e : lam ^ (22 * h) = -23) :
    (1 + C (lam ^ h) * X)^23 - 1 = C (lam ^ (23*h)) * scaledPower h lam := by
  let u := C (lam ^ h)
  have hu : u ^ 22 = -23 := by
    unfold u
    rw [← map_pow, ← pow_mul, Nat.mul_comm h 22, e, map_neg, map_ofNat]
  have top : C (lam ^ (23*h)) = u ^ 23 := by
    rw [Nat.mul_comm, pow_mul, map_pow]
  rw [scaledPower, top, add_comm, add_pow, Finset.sum_range_succ _ 23,
    Finset.sum_range_succ' _ 22]
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
  rw [Finset.sum_congr rfl (fun i hi => scaled_term u hu i hi), Finset.sum_neg_distrib,
    ← Finset.mul_sum, mul_pow]
  change -(u ^ 23 * _) + 1 + (u ^ 23 * X ^ 23) - 1 = _
  unfold u
  ring

theorem scaledPower_map (h : ℕ) (lam : R) (hh : 0 < h) (φ : R →+* S) (hφ : φ lam = 0) :
    (scaledPower h lam).map φ = X^23 - X := by
  rw [scaledPower, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    simp [hφ, zero_pow hh.ne', zero_pow hb]
  · simp

end Mathieu.LocalTails.Central
