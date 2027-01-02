import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Herbrand's function at an integer argument and the Artin conductor
sum of the permutation representation. Its invariant dimension is the
number of orbits on the 23 sheets. The calculation allows any cutoff at
or beyond the last nontrivial lower group.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Infinity

variable {G : Type} [Group G]

def orbitSetoid (π : G →* Equiv.Perm (Fin 23)) (J : Subgroup G) : Setoid (Fin 23) where
  r x y := ∃ g ∈ J, π g x = y
  iseqv := by
    constructor
    · intro x
      exact ⟨1,J.one_mem,by rw [map_one];rfl⟩
    · rintro x y ⟨g,hg,rfl⟩
      refine ⟨g⁻¹,J.inv_mem hg,?_⟩
      rw [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one]
      rfl
    · rintro x y z ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
      exact ⟨h*g,J.mul_mem hh hg,by rw [map_mul,Equiv.Perm.mul_apply]⟩

def orbitCount (π : G →* Equiv.Perm (Fin 23)) (J : Subgroup G) : ℕ :=
  Nat.card (Quotient (orbitSetoid π J))

theorem orbitCount_transitive (π : G →* Equiv.Perm (Fin 23)) (J : Subgroup G)
    (tr : ∀ x y, ∃ g ∈ J, π g x = y) : orbitCount π J = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,⟨Quotient.mk _ 0⟩⟩
  intro x y
  exact Quotient.inductionOn₂ x y fun a b => Quotient.sound (tr a b)

theorem orbitCount_bot (π : G →* Equiv.Perm (Fin 23)) :
    orbitCount π ⊥ = 23 := by
  let f := Quotient.mk (orbitSetoid π ⊥)
  have hi : Function.Injective f := by
    intro a b h
    obtain ⟨g,hg,hg'⟩ := Quotient.exact h
    rw [Subgroup.mem_bot.mp hg,map_one] at hg'
    exact hg'
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,Quotient.exists_rep⟩).symm).trans (Nat.card_fin _)

/-- Integrate the index reciprocal over the unit intervals (0,1],...,(s−1,s]. -/
def herbrand (I : ℕ → Subgroup G) (s : ℕ) : ℚ :=
  ∑ n ∈ Finset.range s, (Nat.card (I (n+1)) : ℚ) / Nat.card (I 0)

/-- Partial sum up to and including the lower index m. -/
def artin (π : G →* Equiv.Perm (Fin 23)) (I : ℕ → Subgroup G) (m : ℕ) : ℚ :=
  ∑ n ∈ Finset.range (m+1),
    (Nat.card (I n) : ℚ) / Nat.card (I 0) * (23 - (orbitCount π (I n) : ℚ))

theorem artin_stable (π : G →* Equiv.Perm (Fin 23)) (I : ℕ → Subgroup G)
    {s : ℕ} (it : ∀ n, s < n → I n = ⊥) (m : ℕ) (hm : s ≤ m) :
    artin π I m = artin π I s := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih,artin,Finset.sum_range_succ,it (n+1) (Nat.lt_succ_of_le hn),orbitCount_bot]
    simp [artin]

theorem upper_and_conductor_until (π : G →* Equiv.Perm (Fin 23)) (D P : Subgroup G)
    (hD : Nat.card D = 253) (hP : Nat.card P = 23) (hp : P ≤ D)
    (tr : ∀ x y : Fin 23, ∃ σ ∈ P, π σ x = y)
    (s : ℕ) (I : ℕ → Subgroup G) (i0 : I 0 = D)
    (iw : ∀ n, 1 ≤ n → n ≤ s → I n = P) (it : ∀ n, s < n → I n = ⊥)
    (m : ℕ) (hm : s ≤ m) :
    herbrand I s = (s : ℚ) / 11 ∧ artin π I m = 22 + 2*(s : ℚ) := by
  have hD' : orbitCount π D = 1 := by
    apply orbitCount_transitive
    intro x y
    obtain ⟨g,hg,e⟩ := tr x y
    exact ⟨g,hp hg,e⟩
  have hP' := orbitCount_transitive π P tr
  have hh : herbrand I s = (s : ℚ)/11 := by
    calc
      _ = ∑ _ ∈ Finset.range s, (23 : ℚ) / 253 := by
        refine Finset.sum_congr rfl ?_
        intro n hn
        rw [iw _ (Nat.succ_pos n) (Finset.mem_range.mp hn),i0,hD,hP]
        norm_num
      _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring
  refine ⟨hh,?_⟩
  rw [artin_stable π I it m hm]
  unfold artin
  rw [Finset.sum_range_succ']
  calc
    _ = herbrand I s * 22 + 22 := by
      congr 1
      · rw [herbrand,Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro n hn
        rw [iw _ (Nat.succ_pos n) (Finset.mem_range.mp hn),hP']
        norm_num
      · rw [i0,hD,hD']
        norm_num
    _ = _ := by rw [hh];ring

theorem upper_and_conductor (π : G →* Equiv.Perm (Fin 23)) (D P : Subgroup G)
    (hD : Nat.card D = 253) (hP : Nat.card P = 23) (hp : P ≤ D)
    (tr : ∀ x y : Fin 23, ∃ σ ∈ P, π σ x = y)
    (s : ℕ) (I : ℕ → Subgroup G) (i0 : I 0 = D)
    (iw : ∀ n, 1 ≤ n → n ≤ s → I n = P) (it : ∀ n, s < n → I n = ⊥) :
    herbrand I s = (s : ℚ) / 11 ∧ artin π I s = 22 + 2*(s : ℚ) :=
  upper_and_conductor_until π D P hD hP hp tr s I i0 iw it s le_rfl

end Mathieu.LocalTails.Infinity
