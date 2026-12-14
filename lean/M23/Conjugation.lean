/-
Complex conjugation for the three real classes [GM, Section 7.2].

A triple `(g₁, b, c)` of the Nielsen class represents a real cover exactly when there is
`c₀` in `M₂₃` with

  `c₀ g₁ c₀⁻¹ = g₁⁻¹`,  `c₀ b c₀⁻¹ = c⁻¹`,  `c₀ c c₀⁻¹ = b⁻¹`;

this is the statement that the class is fixed by `(a, b, c) ↦ (a⁻¹, c⁻¹, b⁻¹)`
(`Mathieu.kappa_T_fixed`: rows `0, 1, 4` of Table 1).  This file proves, for these three
rows:

* `c₀` exists and is unique, even among all permutations of the 23 points;
* it is an involution commuting with `g₁`, and `g₁ = c₀ · (b c₀ b⁻¹)` is a product of two
  commuting conjugate involutions;
* `c₀` fixes `7` points, of which `3` are fixed by `g₁` [GM, Theorem 7.2 (i)].

With a real base point, `c₀` is the action of complex conjugation on the fibre; that
statement is geometry and is not formalized.
-/
import M23.Achiral
import M23.Normalizer

namespace Mathieu

open M23.Kit M23.Data Nielsen

/-- The element `c₀` of row `i` of Table 1.  It has the stated properties for the rows
fixed by `π`, that is `i = 0, 1, 4`. -/
def c₀ (i : Fin 7) : P23 := hκ i

@[codes] theorem code_c₀ (i : Fin 7) : code (c₀ i) = (kappaL.getD i idPair).1 := code_hκ i
@[codes] theorem code_c₀_inv (i : Fin 7) : code (c₀ i)⁻¹ = (kappaL.getD i idPair).2 :=
  code_hκ_inv i

theorem c₀_mem (i : Fin 7) : c₀ i ∈ M23 := hκ_mem i

/-- A permutation commuting with `g₁` and with `b i` is the identity. -/
theorem eq_one_of_commute_b (i : Fin 7) {τ : P23} (h1 : τ * g₁ = g₁ * τ)
    (h2 : τ * b i = b i * τ) : τ = 1 := by
  have hle : Subgroup.closure {g₁, b i} ≤ Subgroup.centralizer {τ} := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact Subgroup.mem_centralizer_iff.mpr (by rintro _ rfl; exact h1)
    · exact Subgroup.mem_centralizer_iff.mpr (by rintro _ rfl; exact h2)
  exact eq_one_of_commute h1 (Subgroup.mem_centralizer_iff.mp (hle (g₂_mem_closure i)) τ rfl)

theorem c₀_g₁ (i : Fin 7) : c₀ i * g₁ * (c₀ i)⁻¹ = g₁⁻¹ := by
  have h := congrArg (·⁻¹) (hκ_a i)
  simpa [mul_assoc, c₀] using h

section real

variable {i : Fin 7} (hi : π i = i)
include hi

theorem c₀_b : c₀ i * b i * (c₀ i)⁻¹ = (c i)⁻¹ := by
  have h := congrArg (·⁻¹) (hκ_c i)
  rw [hi] at h
  simpa [mul_assoc, c₀] using h

theorem c₀_c : c₀ i * c i * (c₀ i)⁻¹ = (b i)⁻¹ := by
  have h := congrArg (·⁻¹) (hκ_b i)
  rw [hi] at h
  simpa [mul_assoc, c₀] using h

/-- **Uniqueness of `c₀`**: a permutation of the 23 points that inverts `g₁` and carries
`b i` to `(c i)⁻¹` is `c₀ i`. -/
theorem c₀_unique {x : P23} (h1 : x * g₁ * x⁻¹ = g₁⁻¹) (h2 : x * b i * x⁻¹ = (c i)⁻¹) :
    x = c₀ i := by
  have e1 : (c₀ i)⁻¹ * x * g₁ = g₁ * ((c₀ i)⁻¹ * x) := by
    have h := c₀_g₁ i
    rw [← h1] at h
    calc (c₀ i)⁻¹ * x * g₁ = (c₀ i)⁻¹ * (x * g₁ * x⁻¹) * x := by group
      _ = (c₀ i)⁻¹ * (c₀ i * g₁ * (c₀ i)⁻¹) * x := by rw [h]
      _ = g₁ * ((c₀ i)⁻¹ * x) := by group
  have e2 : (c₀ i)⁻¹ * x * b i = b i * ((c₀ i)⁻¹ * x) := by
    have h := c₀_b hi
    rw [← h2] at h
    calc (c₀ i)⁻¹ * x * b i = (c₀ i)⁻¹ * (x * b i * x⁻¹) * x := by group
      _ = (c₀ i)⁻¹ * (c₀ i * b i * (c₀ i)⁻¹) * x := by rw [h]
      _ = b i * ((c₀ i)⁻¹ * x) := by group
  exact inv_mul_eq_one.mp (eq_one_of_commute_b i e1 e2) |>.symm

omit hi in
/-- `c₀` commutes with `g₁`. -/
theorem c₀_comm (i : Fin 7) : c₀ i * g₁ = g₁ * c₀ i := by
  have h := c₀_g₁ i
  have hg : g₁⁻¹ = g₁ := inv_eq_of_mul_eq_one_left g₁_mul_self
  rw [hg] at h
  calc c₀ i * g₁ = c₀ i * g₁ * (c₀ i)⁻¹ * c₀ i := by group
    _ = g₁ * c₀ i := by rw [h]

/-- `c₀` is an involution: its square commutes with `g₁` and with `b i`. -/
theorem c₀_sq : c₀ i * c₀ i = 1 := by
  have e1 : c₀ i * c₀ i * g₁ = g₁ * (c₀ i * c₀ i) := by
    rw [mul_assoc, c₀_comm, ← mul_assoc, c₀_comm, mul_assoc]
  have e2 : c₀ i * c₀ i * b i = b i * (c₀ i * c₀ i) := by
    have hb := c₀_b hi
    have hc := c₀_c hi
    calc c₀ i * c₀ i * b i = c₀ i * (c₀ i * b i * (c₀ i)⁻¹) * c₀ i := by group
      _ = c₀ i * (c i)⁻¹ * c₀ i := by rw [hb]
      _ = (c₀ i * c i * (c₀ i)⁻¹)⁻¹ * c₀ i * c₀ i := by group
      _ = b i * (c₀ i * c₀ i) := by rw [hc]; group
  exact eq_one_of_commute_b i e1 e2

/-- `g₁` is the product of the two commuting conjugate involutions `c₀` and `b c₀ b⁻¹`. -/
theorem g₁_eq_mul : g₁ = c₀ i * (b i * c₀ i * (b i)⁻¹) := by
  have hprod : g₁ * b i * c i = 1 := g₁_mul_b_mul_c i
  have hc : (c i)⁻¹ = g₁ * b i := (eq_inv_of_mul_eq_one_left hprod).symm ▸ rfl
  have h := c₀_b hi
  rw [hc] at h
  have hinv : (c₀ i)⁻¹ = c₀ i := inv_eq_of_mul_eq_one_left (c₀_sq hi)
  rw [hinv] at h
  -- `c₀ b c₀ = g₁ b`
  calc g₁ = g₁ * b i * (b i)⁻¹ := by group
    _ = c₀ i * b i * c₀ i * (b i)⁻¹ := by rw [h]
    _ = c₀ i * (b i * c₀ i * (b i)⁻¹) := by group

/-- `c₀` fixes exactly `7` points. -/
theorem card_fix_c₀ : (Finset.univ.filter fun x : Fin 23 => c₀ i x = x).card = 7 := by
  rcases (π_fixed i).mp hi with rfl | rfl | rfl <;> decide +kernel

/-- **[GM, Theorem 7.2 (i)]**: `Fix(c₀)` meets `Fix(g₁)` in `3` points. -/
theorem card_fix_c₀_g₁ :
    (Finset.univ.filter fun x : Fin 23 => c₀ i x = x ∧ g₁ x = x).card = 3 := by
  rcases (π_fixed i).mp hi with rfl | rfl | rfl <;> decide +kernel

/-- `c₀ g₁`, the action of conjugation on the fibre over the other real interval, also
fixes `7` points. -/
theorem card_fix_c₀_mul_g₁ :
    (Finset.univ.filter fun x : Fin 23 => c₀ i (g₁ x) = x).card = 7 := by
  rcases (π_fixed i).mp hi with rfl | rfl | rfl <;> decide +kernel

end real

/-- **Real structure of the three real classes** [GM, Section 7.2].  For `i = 0, 1, 4`
there is exactly one permutation `c₀` with `c₀ g₁ c₀⁻¹ = g₁⁻¹`, `c₀ bᵢ c₀⁻¹ = cᵢ⁻¹`; it lies
in `M₂₃`, is an involution, commutes with `g₁`, and also satisfies `c₀ cᵢ c₀⁻¹ = bᵢ⁻¹`. -/
theorem real_structure {i : Fin 7} (hi : π i = i) :
    (∃! x : P23, x * g₁ * x⁻¹ = g₁⁻¹ ∧ x * b i * x⁻¹ = (c i)⁻¹) ∧
      c₀ i ∈ M23 ∧ c₀ i * c₀ i = 1 ∧ c₀ i * g₁ = g₁ * c₀ i ∧
      c₀ i * c i * (c₀ i)⁻¹ = (b i)⁻¹ :=
  ⟨⟨c₀ i, ⟨c₀_g₁ i, c₀_b hi⟩, fun _ hx => c₀_unique hi hx.1 hx.2⟩,
    c₀_mem i, c₀_sq hi, c₀_comm i, c₀_c hi⟩

end Mathieu
