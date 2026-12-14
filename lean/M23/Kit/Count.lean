/-
Counting lemmas for the compiled enumerations of `M23Native.Classes`.

* `ncard_eq_mul_of_fibers`: a set mapped to a set with all fibers of the same size.
* `card_flag`: reading the counters of a sum of flags.
* What the compiled functions `invA`, `inverts`, `realTest`, `commutes`, `flagSum`
  compute on the arrays of permutations.
-/
import M23Native.Classes
import M23.Kit.Enum

namespace M23.Kit

open M23.Native

/-! ### Fibers -/

/-- If `f` maps `S` into `T` and every fiber over a point of `T` has `n` elements, then
`S` has `n * |T|` elements. -/
theorem ncard_eq_mul_of_fibers {α β : Type*} [Finite α] [Finite β] (f : α → β) (S : Set α)
    (T : Set β) (hST : ∀ a ∈ S, f a ∈ T) (n : ℕ)
    (hfib : ∀ y ∈ T, {a | a ∈ S ∧ f a = y}.ncard = n) : S.ncard = n * T.ncard := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have h1 : ∀ a ∈ S.toFinset, f a ∈ T.toFinset := fun a ha => by
    rw [Set.mem_toFinset] at ha ⊢
    exact hST a ha
  have h2 : ∀ y ∈ T.toFinset, (S.toFinset.filter fun a => f a = y).card = n := by
    intro y hy
    rw [Set.mem_toFinset] at hy
    rw [← hfib y hy, Set.ncard_eq_toFinset_card']
    congr 1
    ext a
    simp
  rw [Set.ncard_eq_toFinset_card' S, Set.ncard_eq_toFinset_card' T,
    Finset.card_eq_sum_card_fiberwise h1, Finset.sum_const_nat h2, mul_comm]

/-- **Reading a sum of flags.**  If the weight of an element is the sum of `(2 ^ 32) ^ j`
over the flags `j < m` that it has, the number of elements with the flag `k` is the `k`-th
digit of the total weight in base `2 ^ 32`. -/
theorem card_flag {α : Type*} (s : Finset α) (f : ℕ → α → Bool) (m : ℕ)
    (hs : s.card < 2 ^ 32) {k : ℕ} (hk : k < m) :
    (s.filter fun x => f k x = true).card =
      (∑ x ∈ s, ∑ j ∈ Finset.range m, cond (f j x) 1 0 * (2 ^ 32) ^ j) / (2 ^ 32) ^ k %
        2 ^ 32 := by
  have e : ∀ j, ∑ x ∈ s, cond (f j x) 1 0 * (2 ^ 32) ^ j =
      (s.filter fun x => f j x = true).card * (2 ^ 32) ^ j := by
    intro j
    rw [← Finset.sum_mul, Finset.card_filter (fun x => f j x = true) s]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    cases f j x <;> simp
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => e j]
  exact (digit_sum (2 ^ 32) (by norm_num) m (fun j => (s.filter fun x => f j x = true).card)
    (fun j _ => lt_of_le_of_lt (Finset.card_filter_le s _) hs) k hk).symm

/-! ### What the compiled functions compute -/

theorem findIdx_arr (σ : P23) (i : Fin 23) :
    ∀ k, k ≤ 23 → ((σ⁻¹ i : Fin 23) : ℕ) < k → findIdx (arr σ) i k = ((σ⁻¹ i : Fin 23) : ℕ)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, hk, h => by
    have hk' : k < 23 := hk
    show (bif Nat.beq ((arr σ).getD k 0) i then k else findIdx (arr σ) i k) = _
    rw [show (arr σ).getD k 0 = ((σ ⟨k, hk'⟩ : Fin 23) : ℕ) from arr_getD σ ⟨k, hk'⟩]
    by_cases e : ((σ ⟨k, hk'⟩ : Fin 23) : ℕ) = i
    · rw [nat_beq_iff.mpr e, Bool.cond_true]
      have e' : σ ⟨k, hk'⟩ = i := Fin.ext e
      rw [← e']
      simp
    · have hb : Nat.beq ((σ ⟨k, hk'⟩ : Fin 23) : ℕ) i = false := by
        rw [← Bool.not_eq_true, nat_beq_iff]
        exact e
      rw [hb, Bool.cond_false]
      refine findIdx_arr σ i k (by omega) ?_
      have hne : ((σ⁻¹ i : Fin 23) : ℕ) ≠ k := by
        intro h'
        apply e
        have e' : σ⁻¹ i = ⟨k, hk'⟩ := Fin.ext h'
        rw [← e']
        simp
      omega

/-- The compiled inverse. -/
theorem invA_arr (σ : P23) : invA (arr σ) = arr σ⁻¹ := by
  apply Array.ext
  · simp [invA, arr]
  · intro i h1 h2
    have hi : i < 23 := by simpa [arr] using h2
    have key := findIdx_arr σ ⟨i, hi⟩ 23 le_rfl (σ⁻¹ ⟨i, hi⟩).isLt
    simp only [invA, Array.getElem_map, Array.getElem_range]
    rw [show findIdx (arr σ) i 23 = _ from key]
    simp [arr]

theorem inverts_arr (p hu P : P23) :
    inverts (arr p) (arr hu) (arr P) = true ↔ p * (hu * P) * p = hu * P := by
  unfold inverts
  rw [List.all_eq_true]
  constructor
  · intro h
    ext i : 1
    have := h i (List.mem_range.mpr i.isLt)
    simp only [arr_getD, nat_beq_iff] at this
    exact Fin.ext this
  · intro h i hi
    obtain ⟨i, rfl⟩ : ∃ j : Fin 23, (j : ℕ) = i := ⟨⟨i, List.mem_range.mp hi⟩, rfl⟩
    simp only [arr_getD, nat_beq_iff]
    exact congrArg (fun τ : P23 => ((τ i : Fin 23) : ℕ)) h

theorem realTest_arr (p hu : P23) (L : List P23) :
    realTest (arr p) (arr hu) (L.map arr) = true ↔ ∃ P ∈ L, p * (hu * P) * p = hu * P := by
  unfold realTest
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp ha
    exact ⟨P, hP, (inverts_arr p hu P).mp h⟩
  · rintro ⟨P, hP, h⟩
    exact ⟨arr P, List.mem_map_of_mem hP, (inverts_arr p hu P).mpr h⟩

theorem commutes_arr (h x : P23) : commutes (arr h) (arr x) = true ↔ h * x = x * h := by
  unfold commutes
  rw [List.all_eq_true]
  constructor
  · intro H
    ext i : 1
    have := H i (List.mem_range.mpr i.isLt)
    simp only [arr_getD, nat_beq_iff] at this
    exact Fin.ext this
  · intro H i hi
    obtain ⟨i, rfl⟩ : ∃ j : Fin 23, (j : ℕ) = i := ⟨⟨i, List.mem_range.mp hi⟩, rfl⟩
    simp only [arr_getD, nat_beq_iff]
    exact congrArg (fun τ : P23 => ((τ i : Fin 23) : ℕ)) H

theorem flagSum_eq (h : Array ℕ) :
    ∀ xs : List (Array ℕ), flagSum h xs =
      ∑ j ∈ Finset.range xs.length, cond (commutes h (xs.getD j #[])) 1 0 * (2 ^ 32) ^ j
  | [] => rfl
  | x :: xs => by
    have e1 : ∀ j, cond (commutes h ((x :: xs).getD (j + 1) #[])) 1 0 * (2 ^ 32) ^ (j + 1) =
        2 ^ 32 * (cond (commutes h (xs.getD j #[])) 1 0 * (2 ^ 32) ^ j) := by
      intro j
      rw [List.getD_cons_succ, pow_succ]
      ring
    rw [List.length_cons, Finset.sum_range_succ', Finset.sum_congr rfl fun j _ => e1 j,
      ← Finset.mul_sum, ← flagSum_eq h xs]
    show (bif commutes h x then 1 else 0) + 2 ^ 32 * flagSum h xs =
      2 ^ 32 * flagSum h xs + cond (commutes h x) 1 0 * (2 ^ 32) ^ 0
    rw [pow_zero, mul_one, add_comm]

end M23.Kit
