import M23.Wewers.InfinityConductor
import M23.Wewers.TailEquations

/-!
For a transitive wild subgroup of order 23, the permutation conductor
determines the ratio of the lower jump to the tame index. The numerical
test of the four quotient differents allows only index eleven.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Infinity

variable {G : Type} [Group G]

theorem upper_and_conductor_index (π : G →* Equiv.Perm (Fin 23)) (D P : Subgroup G)
    (m : ℕ) (hm : 0 < m) (hD : Nat.card D = 23*m) (hP : Nat.card P = 23) (hp : P ≤ D)
    (tr : ∀ x y : Fin 23, ∃ σ ∈ P, π σ x = y)
    (s : ℕ) (I : ℕ → Subgroup G) (i0 : I 0 = D)
    (iw : ∀ n, 1 ≤ n → n ≤ s → I n = P) (it : ∀ n, s < n → I n = ⊥) :
    herbrand I s = (s : ℚ) / m ∧ artin π I s = 22 + 22*(s : ℚ)/m := by
  have hD' : orbitCount π D = 1 := by
    apply orbitCount_transitive
    intro x y
    obtain ⟨g,hg,e⟩ := tr x y
    exact ⟨g,hp hg,e⟩
  have hP' := orbitCount_transitive π P tr
  have hh : herbrand I s = (s : ℚ)/m := by
    calc
      _ = ∑ _ ∈ Finset.range s, (1 : ℚ) / m := by
        refine Finset.sum_congr rfl ?_
        intro n hn
        rw [iw _ (Nat.succ_pos n) (Finset.mem_range.mp hn),i0,hD,hP]
        push_cast
        simpa only [mul_one] using mul_div_mul_left (1 : ℚ) (m : ℚ) (show (23 : ℚ) ≠ 0 by norm_num)
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one_div]
  refine ⟨hh,?_⟩
  have partialSum (r : ℕ) (hr : s ≤ r) : artin π I r = herbrand I s * 22 + 22 := by
    rw [artin_stable π I it r hr,artin,Finset.sum_range_succ']
    congr 1
    · rw [herbrand,Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro n hn
      rw [iw _ (Nat.succ_pos n) (Finset.mem_range.mp hn),hP']
      norm_num
    · have hm' : (Nat.card D : ℚ) ≠ 0 := by
        rw [hD,Nat.cast_mul]
        exact mul_ne_zero (by norm_num) (by exact_mod_cast hm.ne')
      rw [i0,hD',div_self hm']
      norm_num
  rw [partialSum s le_rfl,hh]
  ring

theorem tame_index_dvd (D P : Subgroup G) (m : ℕ) (hD : Nat.card D = 23*m)
    (hle : D ≤ Subgroup.normalizer (P : Set G))
    (hnorm : Nat.card (Subgroup.normalizer (P : Set G)) = 253) : m ∣ 11 := by
  have h := Subgroup.card_dvd_of_le hle
  rw [hD,hnorm,show 253 = 23*11 by decide] at h
  exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 23)).mp h

theorem tame_index_forced (i : Tail) (m s : ℕ) (hm : m ∣ 11)
    (eq : (22 : ℚ) + 22*s/m = 22 + 2*(i.conductor : ℚ)) :
    m = 11 ∧ s = i.conductor := by
  have h := add_left_cancel eq
  rcases (show Nat.Prime 11 by decide).eq_one_or_self_of_dvd m hm with e|e
  · rw [e,Nat.cast_one,div_one] at h
    have hh : 22*s = 2*i.conductor := by exact_mod_cast h
    have bad : ¬ 22 ∣ 2*i.conductor := by cases i <;> decide
    exact (bad ⟨s,hh.symm⟩).elim
  · rw [e] at h
    have h' : (2 : ℚ) * s = 2 * (i.conductor : ℚ) := by
      calc
        _ = (22 : ℚ) * s / ((11 : ℕ) : ℚ) := by push_cast; ring
        _ = _ := h
    have := mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) h'
    exact ⟨e,by exact_mod_cast this⟩

end Mathieu.LocalTails.Infinity
