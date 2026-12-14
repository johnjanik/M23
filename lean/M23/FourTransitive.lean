/-
`M₂₃` is 4-transitive on the 23 points.

The stabilizer chain of `M23.Data.chain` has the base points `0, 1, 2, 3, 4, 5`.  For
`i < 4` its table at level `i` has, for every point `p` other than `0, …, i - 1`, an
element of `M₂₃` that fixes `0, …, i - 1` and sends `i` to `p`.  The kernel checks this
directly on the 86 entries (`level_check`); `level_entry` is the statement, also for the
levels `4` and `5`, which are used in `M23.AutSteiner`.

* `fourTransitive`: `MulAction.IsMultiplyPretransitive M23 (Fin 23) 4`.
* `exists_mem_apply`: every injective map from four points to the 23 points is the
  restriction of an element of `M₂₃` (the four points being `0, 1, 2, 3`).
-/
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import M23.Group
import M23.Kit.Lists

namespace Mathieu

open M23.Kit M23.Data

/-- The table of level `i` of the chain. -/
def lvTab (i : ℕ) : List (Option Pair) :=
  match chain.drop i with
  | L :: _ => L.tab
  | [] => []

/-- The test on the entry at position `p` of level `i`: it is there, it is a pair of an
element of `M₂₃`, it fixes `0, …, i - 1` and sends `i` to `p`. -/
def entryOK (i p : ℕ) : Bool :=
  match (lvTab i).getD p none with
  | none => false
  | some e => isInvPair e.1 e.2 && sift chain e.1 && Nat.beq (ap e.1 i) p &&
      (List.range i).all fun j => Nat.beq (ap e.1 j) j

/-- The positions of level `i` that have an entry. -/
def present (i : ℕ) : List ℕ :=
  (List.range 23).filter fun p => ((lvTab i).getD p none).isSome

theorem level_check :
    (List.range 6).all (fun i => (present i).all fun p => entryOK i p) = true := by
  decide +kernel

/-- For `i < 4` the entries of level `i` are at the positions `i, …, 22`. -/
theorem present_check :
    (List.range 4).all (fun i => (List.range 23).all fun p =>
      Nat.blt p i || memNat p (present i)) = true := by
  decide +kernel

/-- For every entry of the first six levels: an element of `M₂₃` that fixes the earlier
base points and sends the base point `i` to the position of the entry. -/
theorem level_entry {i p : ℕ} (hi : i < 6) (hp : p ∈ present i) :
    ∃ (hi' : i < 23) (hp' : p < 23), ∃ σ ∈ M23, σ ⟨i, hi'⟩ = ⟨p, hp'⟩ ∧
      ∀ j : Fin 23, j.val < i → σ j = j := by
  have hp23 : p < 23 := List.mem_range.mp (List.mem_of_mem_filter hp)
  have h := List.all_eq_true.mp (all_range level_check hi) p hp
  unfold entryOK at h
  cases he : (lvTab i).getD p none with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    simp only [Bool.and_eq_true, nat_beq_iff, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hi' : i < 23 := by omega
    refine ⟨hi', hp23, ofPair _ _ h1, ?_, ?_, ?_⟩
    · rw [mem_M23_iff, code_ofPair]
      exact h2
    · apply Fin.ext
      have := ap_code_fin (ofPair _ _ h1) ⟨i, hi'⟩
      rw [code_ofPair] at this
      rw [← this]
      exact h3
    · intro j hj
      apply Fin.ext
      have := ap_code_fin (ofPair _ _ h1) j
      rw [code_ofPair] at this
      rw [← this]
      exact h4 j hj

/-- One step: an element `g` of `M₂₃` can be changed, without changing its values at
`0, …, i - 1`, so that it sends `i` to a given point `t` that is not among those values. -/
theorem extend_step {i : ℕ} (hi : i < 4) {g : P23} (hg : g ∈ M23) (t : Fin 23)
    (ht : ∀ j : Fin 23, j.val < i → g j ≠ t) :
    ∃ g' ∈ M23, g' ⟨i, by omega⟩ = t ∧ ∀ j : Fin 23, j.val < i → g' j = g j := by
  have hp : (g⁻¹ t).val ∈ present i := by
    have h := all_range (all_range present_check hi) (g⁻¹ t).isLt
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exfalso
      refine ht (g⁻¹ t) (nat_blt_iff.mp h) ?_
      exact g.apply_symm_apply t
    · exact memNat_iff.mp h
  obtain ⟨_, _, σ, hσ, h1, h2⟩ := level_entry (show i < 6 by omega) hp
  refine ⟨g * σ, M23.mul_mem hg hσ, ?_, fun j hj => ?_⟩
  · rw [Equiv.Perm.mul_apply, h1]
    exact g.apply_symm_apply t
  · rw [Equiv.Perm.mul_apply, h2 j hj]

/-- Every injective map from `{0, 1, 2, 3}` to the 23 points extends to an element of
`M₂₃`. -/
theorem exists_mem_apply (x : Fin 4 ↪ Fin 23) :
    ∃ g ∈ M23, ∀ i : Fin 4, g ⟨i.val, by omega⟩ = x i := by
  have hx : ∀ {a b : Fin 4}, a ≠ b → x a ≠ x b := fun h e => h (x.injective e)
  obtain ⟨g0, m0, a0, -⟩ := extend_step (i := 0) (by norm_num) M23.one_mem (x 0)
    (fun j hj => absurd hj (Nat.not_lt_zero _))
  have a0 : g0 0 = x 0 := a0
  obtain ⟨g1, m1, a1, b1⟩ := extend_step (i := 1) (by norm_num) m0 (x 1) (fun j hj => by
    obtain rfl : j = 0 := Fin.ext (by omega)
    rw [a0]
    exact hx (by decide))
  have a1 : g1 1 = x 1 := a1
  obtain ⟨g2, m2, a2, b2⟩ := extend_step (i := 2) (by norm_num) m1 (x 2) (fun j hj => by
    have hj' : j = 0 ∨ j = 1 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext h)
    rcases hj' with rfl | rfl
    · rw [b1 0 (by norm_num), a0]
      exact hx (by decide)
    · rw [a1]
      exact hx (by decide))
  have a2 : g2 2 = x 2 := a2
  obtain ⟨g3, m3, a3, b3⟩ := extend_step (i := 3) (by norm_num) m2 (x 3) (fun j hj => by
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by
      have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hj' with rfl | rfl | rfl
    · rw [b2 0 (by norm_num), b1 0 (by norm_num), a0]
      exact hx (by decide)
    · rw [b2 1 (by norm_num), a1]
      exact hx (by decide)
    · rw [a2]
      exact hx (by decide))
  have a3 : g3 3 = x 3 := a3
  refine ⟨g3, m3, fun i => ?_⟩
  fin_cases i
  · exact (b3 0 (by norm_num)).trans ((b2 0 (by norm_num)).trans ((b1 0 (by norm_num)).trans a0))
  · exact (b3 1 (by norm_num)).trans ((b2 1 (by norm_num)).trans a1)
  · exact (b3 2 (by norm_num)).trans a2
  · exact a3

/-- **[GM, Section 2.1].**  `M₂₃` is 4-transitive on the 23 points. -/
theorem fourTransitive : MulAction.IsMultiplyPretransitive M23 (Fin 23) 4 := by
  rw [MulAction.isMultiplyPretransitive_iff]
  intro x y
  obtain ⟨g, hg, hgx⟩ := exists_mem_apply x
  obtain ⟨h, hh, hhy⟩ := exists_mem_apply y
  refine ⟨⟨h * g⁻¹, M23.mul_mem hh (M23.inv_mem hg)⟩, ?_⟩
  refine Function.Embedding.ext fun i => ?_
  rw [smul_apply]
  show (h * g⁻¹) (x i) = y i
  rw [← hgx i, ← hhy i, Equiv.Perm.mul_apply]
  congr 1
  exact g.symm_apply_apply _

end Mathieu
