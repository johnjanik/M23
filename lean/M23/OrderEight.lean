/-
Elements of order `8` are not inverted by involutions [GM, Proposition 7.4].

A cover with class vector `(8A, 23A, 23B)` that is defined over `ℝ` would give an involution
`c₀` of `M₂₃`, or the identity, with `c₀ x c₀ = x⁻¹` for an element `x` of order `8`.  This
file proves that there is none (`not_inverted_of_orderOf_eq_eight`).

The proof is checked by the kernel.  An element of order `8` is conjugate in `M₂₃` to an
element of the subgroup `Syl` of order `128` (Sylow's theorem, as in `M23.Sylow`); that
subgroup has `16` elements of order `8`, and the kernel checks for each of them, and for
each of the `3795` involutions `t` of `M₂₃`, that `(t y)² ≠ 1`.
-/
import M23.Sylow

namespace Mathieu

open M23.Kit M23.Data

/-- For each element `y` of `Syl` with `y⁴ ≠ 1` and each involution `t` of `M₂₃`, the
product `t y` is not an involution. -/
theorem syl8_check :
    (allProds sylChain).all (fun y =>
      Nat.beq (powCode y 4) idCode ||
        classTree.all (fun t => !Nat.beq (comp (comp t y) (comp t y)) idCode)) = true := by
  decide +kernel

/-- **[GM, Proposition 7.4].**  If `x ∈ M₂₃` has order `8` and `τ ∈ M₂₃` satisfies `τ² = 1`,
then `τ` does not invert `x`. -/
theorem not_inverted_of_pow_eight {x τ : P23} (hx : x ∈ M23) (h8 : x ^ 8 = 1) (h4 : x ^ 4 ≠ 1)
    (hτ : τ ∈ M23) (h2 : τ * τ = 1) : τ * x * τ⁻¹ ≠ x⁻¹ := by
  intro hinv
  have hτinv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_left h2
  rw [hτinv] at hinv
  by_cases hτ1 : τ = 1
  · subst hτ1
    rw [one_mul, mul_one] at hinv
    have hxx : x * x = 1 := by
      nth_rewrite 1 [hinv]
      exact inv_mul_cancel x
    have e : x ^ 4 = (x * x) ^ 2 := by rw [← pow_two, ← pow_mul]
    exact h4 (by rw [e, hxx, one_pow])
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨h, hh, hy⟩ := exists_conj_mem_of_card Syl_le (p := 2) (n := 7) (m := 79695)
    (by rw [card_Syl]; norm_num) (by rw [card_M23]; norm_num) (by decide) hx (k := 3)
    (by simpa using h8)
  have h2' : ∀ z : P23, τ * (τ * z) = z := fun z => by rw [← mul_assoc, h2, one_mul]
  have hk : ∀ z : P23, τ * (x * (τ * z)) = x⁻¹ * z := fun z => by
    rw [← mul_assoc, ← mul_assoc, hinv]
  -- the conjugates
  have ht2 : h * τ * h⁻¹ * (h * τ * h⁻¹) = 1 := by
    simp only [mul_assoc, inv_mul_cancel_left, h2', mul_inv_cancel]
  have ht1 : h * τ * h⁻¹ ≠ 1 := fun e => hτ1 (conj_eq_one_iff.mp e)
  have key : h * τ * h⁻¹ * (h * x * h⁻¹) * (h * τ * h⁻¹ * (h * x * h⁻¹)) = 1 := by
    simp only [mul_assoc, inv_mul_cancel_left, hk, mul_inv_cancel]
  have hy4 : (h * x * h⁻¹) ^ 4 ≠ 1 := by
    rw [conj_pow]
    exact fun e => h4 (conj_eq_one_iff.mp e)
  -- the kernel check
  have hmemT : code (h * τ * h⁻¹) ∈ classTree.toList :=
    (mem_classTree_iff _).mpr
      (involution_conj (M23.mul_mem (M23.mul_mem hh hτ) (M23.inv_mem hh)) ht2 ht1)
  have hmemY : code (h * x * h⁻¹) ∈ allProds sylChain :=
    mem_allProds sylChain (by rw [sylChain_main.1]; exact hy)
  have hc := List.all_eq_true.mp syl8_check _ hmemY
  rw [Bool.or_eq_true] at hc
  rcases hc with hc | hc
  · rw [nat_beq_iff, ← code_pow, ← code_one, code_inj] at hc
    exact hy4 hc
  · have := Tree.all_spec hc _ hmemT
    rw [Bool.not_eq_true', ← code_mul, ← code_mul, key, code_one] at this
    rw [nat_beq_iff.mpr rfl] at this
    cases this

/-- **[GM, Proposition 7.4].**  No involution of `M₂₃` inverts an element of order `8`: the
class vector `(8A, 23A, 23B)` has no real structure. -/
theorem not_inverted_of_orderOf_eq_eight {x τ : P23} (hx : x ∈ M23) (h8 : orderOf x = 8)
    (hτ : τ ∈ M23) (h2 : τ * τ = 1) : τ * x * τ⁻¹ ≠ x⁻¹ :=
  not_inverted_of_pow_eight hx (by rw [← h8]; exact pow_orderOf_eq_one x)
    (pow_ne_one_of_lt_orderOf (by norm_num) (by rw [h8]; norm_num)) hτ h2

end Mathieu
