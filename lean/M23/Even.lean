/-
The cycle types of the generators; `M₂₃` consists of even permutations.

* `cycleType_g₁`, `cycleType_g₂`, `cycleType_g₃`: `g₁` is a product of eight
  transpositions (so it fixes seven points), and `g₂`, `g₃` are cycles through all 23
  points.
* `M23_le_alternatingGroup`: every element of `M₂₃` is an even permutation.

The cycle types are read off the profile of a permutation, which the kernel computes
(`cycleType_eq_iff` in `M23.Census`; that theorem does not use the compiled census).
-/
import Mathlib.GroupTheory.SpecificGroups.Alternating
import M23.Census

namespace Mathieu

open M23.Kit M23.Data M23.Native

theorem cycleType_g₁ : g₁.cycleType = {2, 2, 2, 2, 2, 2, 2, 2} :=
  (cycleType_eq_iff g₁ (t := [2, 2, 2, 2, 2, 2, 2, 2]) (by decide)).mpr (by decide +kernel)

theorem cycleType_g₂ : g₂.cycleType = {23} :=
  (cycleType_eq_iff g₂ (t := [23]) (by decide)).mpr (by decide +kernel)

theorem cycleType_g₃ : g₃.cycleType = {23} :=
  (cycleType_eq_iff g₃ (t := [23]) (by decide)).mpr (by decide +kernel)

/-- `g₁` fixes exactly seven points. -/
theorem card_fixedPoints_g₁ : (Finset.univ.filter fun i : Fin 23 => g₁ i = i).card = 7 := by
  have h := Equiv.Perm.sum_cycleType g₁
  rw [cycleType_g₁] at h
  have h2 : g₁.support.card = 16 := by rw [← h]; rfl
  have h3 : (Finset.univ.filter fun i : Fin 23 => g₁ i = i) = g₁.supportᶜ := by
    ext i
    simp [Equiv.Perm.mem_support]
  rw [h3, Finset.card_compl, h2, Fintype.card_fin]

theorem sign_g₁ : Equiv.Perm.sign g₁ = 1 := by
  rw [Equiv.Perm.sign_of_cycleType, cycleType_g₁]
  decide

theorem sign_g₂ : Equiv.Perm.sign g₂ = 1 := by
  rw [Equiv.Perm.sign_of_cycleType, cycleType_g₂]
  decide

theorem sign_g₃ : Equiv.Perm.sign g₃ = 1 := by
  rw [Equiv.Perm.sign_of_cycleType, cycleType_g₃]
  decide

/-- **[GM, Section 1.5].**  `M₂₃` lies in the alternating group. -/
theorem M23_le_alternatingGroup : M23 ≤ alternatingGroup (Fin 23) := by
  rw [M23, Subgroup.closure_le]
  rintro x (rfl | rfl)
  · exact Equiv.Perm.mem_alternatingGroup.mpr sign_g₁
  · exact Equiv.Perm.mem_alternatingGroup.mpr sign_g₂

theorem sign_of_mem {σ : P23} (hσ : σ ∈ M23) : Equiv.Perm.sign σ = 1 :=
  Equiv.Perm.mem_alternatingGroup.mp (M23_le_alternatingGroup hσ)

end Mathieu
