import M23.Wewers.CentralAction
import M23.Wewers.CentralProduct

/-! Normalize the actual Kummer equation in the two attachment coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial
variable {K : Type*} [Field K] {η : K}

/-- The coordinate at the primitive attachment is a itself. -/
theorem value_origin (d : ℕ) (hη : IsPrimitiveRoot η 11) (r x : K) (hr : r ≠ 0) :
    value d η r x = (r ^ (∑ i : Fin 11, n d i))⁻¹ *
      ((localProduct d (η^10)).eval x / (localProduct d (η^10)).eval (r⁻¹*x)) := by
  have hi : η ^ 10 = η⁻¹ := by
    apply mul_right_cancel₀ (hη.ne_zero (by decide))
    rw [← pow_succ, show 10 + 1 = 11 from rfl, hη.pow_eq_one,
      inv_mul_cancel₀ (hη.ne_zero (by decide))]
  simp only [localProduct,eval_prod,eval_pow,eval_sub,eval_one,eval_mul,eval_C,eval_X,hi,inv_pow]
  rw [← Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  let u := η ^ index i
  have hu : u ≠ 0 := pow_ne_zero _ (hη.ne_zero (by decide))
  have a : x-u = -u * (1-u⁻¹*x) := by
    field_simp
    ring
  have b : x-r*u = -(r*u) * (1-u⁻¹*(r⁻¹*x)) := by
    field_simp
    ring
  have e : term η r x i = r⁻¹ * ((1-u⁻¹*x) / (1-u⁻¹*(r⁻¹*x))) := by
    change (x-u)/(x-r*u) = _
    rw [a,b,mul_div_mul_comm,neg_div_neg_eq,mul_comm r u,← div_div,div_self hu,one_div]
  rw [e,mul_pow,inv_pow,div_pow]

/-- At the new attachment the coordinate is a⁻¹. -/
theorem value_infinity (d : ℕ) (η r x : K) (hx : x ≠ 0) :
    value d η r x⁻¹ = (localProduct d η).eval x / (localProduct d η).eval (r*x) := by
  simp only [localProduct,eval_prod,eval_pow,eval_sub,eval_one,eval_mul,eval_C,eval_X]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have e : term η r x⁻¹ i = (1 - η^index i*x) / (1-η^index i*(r*x)) := by
    unfold term
    rw [← mul_div_mul_right _ _ hx,sub_mul,sub_mul,inv_mul_cancel₀ hx,mul_comm r, mul_assoc]
  rw [e,div_pow]

theorem sum_exponents (d : ℕ) (hd : d = 3 ∨ d = 4) :
    (∑ i : Fin 11, n d i) = 4 * 23 := by
  rcases hd with rfl | rfl <;> decide +kernel

theorem inverse_mark {ζ : K} (hz : IsPrimitiveRoot ζ 12) (j : Position) :
    (location ζ (flip j))⁻¹ = location ζ j := by
  have h : location ζ (flip j) ^ 12 = 1 := by
    unfold location
    rw [← pow_mul,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← second_mark hz j, mul_comm, ← pow_succ]
  exact h

/-- The scalar in the primitive chart is itself a 23rd power, with
a specified root, over the original coefficient field. -/
theorem marked_origin {ζ : K} (hη : IsPrimitiveRoot η 11) (hz : IsPrimitiveRoot ζ 12)
    (j : Position) (x : K) :
    value (11-jump j) η (location ζ (flip j)) x = (location ζ j ^ 4)^23 *
      ((localProduct (11-jump j) (η^10)).eval x /
        (localProduct (11-jump j) (η^10)).eval (location ζ j * x)) := by
  have hr : location ζ (flip j) ≠ 0 := pow_ne_zero _ (hz.ne_zero (by decide))
  have hd : 11 - jump j = 3 ∨ 11 - jump j = 4 := by unfold jump; split <;> decide
  rw [value_origin _ hη _ _ hr, sum_exponents _ hd, ← inv_pow, inverse_mark hz j, pow_mul]

/-- The new chart uses the conjugate marked point. -/
theorem marked_infinity (η ζ : K) (j : Position) (x : K) (hx : x ≠ 0) :
    value (11-jump j) η (location ζ (flip j)) x⁻¹ = (localProduct (11-jump j) η).eval x /
      (localProduct (11-jump j) η).eval (location ζ (flip j) * x) :=
  value_infinity _ _ _ _ hx

end Mathieu.LocalTails.Central
