/-
Result E (i) [GM, Proposition 7.1]: the real roots of a polynomial whose Galois group lies
in `M₂₃`.

* `involution_fix`: an element of `M₂₃` of order at most `2` is the identity or its fixed
  points form a heptad of the Steiner system;
* `real_roots_heptad`: let `f` be a polynomial over `ℚ` with `23` complex roots, labelled
  so that the Galois group acts through `M₂₃`.  Then all the roots are real, or the real
  roots form a heptad;
* `card_real_roots`: in particular `f` has `23` or `7` real roots.

Complex conjugation is an element of the Galois group of order at most `2` (Mathlib), and
the roots it fixes are the real ones.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import M23.Sylow
import M23.Steiner

namespace Mathieu

open M23.Kit Polynomial

/-! ### Fixed points of involutions -/

/-- The fixed points of a permutation of the 23 points. -/
def fix (x : P23) : Finset (Fin 23) := Finset.univ.filter fun i => x i = i

theorem mem_fix {x : P23} {i : Fin 23} : i ∈ fix x ↔ x i = i := by simp [fix]

theorem fix_conj (h x : P23) : fix (h * x * h⁻¹) = (fix x).image h := by
  ext i
  simp only [mem_fix, Finset.mem_image, Equiv.Perm.mul_apply]
  constructor
  · intro hi
    refine ⟨h⁻¹ i, h.injective ?_, Equiv.apply_symm_apply h i⟩
    rw [hi]
    exact (Equiv.apply_symm_apply h i).symm
  · rintro ⟨j, hj, rfl⟩
    have : h⁻¹ (h j) = j := Equiv.symm_apply_apply h j
    rw [this, hj]

/-- **Involutions fix a heptad** [GM, Proposition 7.1].  An element of `M₂₃` of order at
most `2` is the identity, or its fixed points form a heptad. -/
theorem involution_fix {x : P23} (hx : x ∈ M23) (h2 : x * x = 1) :
    x = 1 ∨ IsHeptad (fix x) := by
  by_cases h1 : x = 1
  · exact Or.inl h1
  · obtain ⟨h, hh, rfl⟩ := involution_conj hx h2 h1
    exact Or.inr ⟨h, hh, fix_conj h g₁⟩

/-- An element of `M₂₃` of order at most `2` fixes `23` or `7` points. -/
theorem involution_fix_card {x : P23} (hx : x ∈ M23) (h2 : x * x = 1) :
    (fix x).card = 23 ∨ (fix x).card = 7 := by
  rcases involution_fix hx h2 with rfl | h
  · left
    simp [fix]
  · exact Or.inr h.card

/-! ### Complex conjugation on the roots -/

section Roots

attribute [local instance] Polynomial.Gal.splits_ℚ_ℂ

/-- Complex conjugation as a permutation of the complex roots of `f`: the image of an
element of the Galois group of `f`. -/
noncomputable def conjRoots (f : ℚ[X]) : Equiv.Perm (f.rootSet ℂ) :=
  Gal.galActionHom f ℂ (Gal.restrict f ℂ (Complex.conjAe.restrictScalars ℚ))

theorem conjRoots_apply (f : ℚ[X]) (z : f.rootSet ℂ) :
    (conjRoots f z : ℂ) = starRingEnd ℂ (z : ℂ) :=
  Gal.galActionHom_restrict f ℂ _ z

theorem conjRoots_eq_iff (f : ℚ[X]) (z : f.rootSet ℂ) : conjRoots f z = z ↔ (z : ℂ).im = 0 := by
  rw [Subtype.ext_iff, conjRoots_apply]
  exact Complex.conj_eq_iff_im

theorem conjRoots_conjRoots (f : ℚ[X]) (z : f.rootSet ℂ) : conjRoots f (conjRoots f z) = z := by
  apply Subtype.ext
  rw [conjRoots_apply, conjRoots_apply, Complex.conj_conj]

/-- **Result E (i)** [GM, Theorem E (i), Proposition 7.1].  Let `f` be a polynomial over
`ℚ` and `e` a labelling of its complex roots by the 23 points such that every element of
the Galois group of `f` acts by a permutation in `M₂₃`.  Then all the roots of `f` are
real, or the labels of the real roots form a heptad of the Steiner system. -/
theorem real_roots_heptad (f : ℚ[X]) (e : f.rootSet ℂ ≃ Fin 23)
    (hG : ∀ σ : f.Gal, e.permCongr (Gal.galActionHom f ℂ σ) ∈ M23) :
    (∀ z : f.rootSet ℂ, (z : ℂ).im = 0) ∨
      IsHeptad (Finset.univ.filter fun i => ((e.symm i : f.rootSet ℂ) : ℂ).im = 0) := by
  have hx : e.permCongr (conjRoots f) ∈ M23 := hG _
  have happ : ∀ i, e.permCongr (conjRoots f) i = e (conjRoots f (e.symm i)) := fun i =>
    Equiv.permCongr_apply e (conjRoots f) i
  have h2 : e.permCongr (conjRoots f) * e.permCongr (conjRoots f) = 1 := by
    ext i
    rw [Equiv.Perm.mul_apply, happ, happ, Equiv.symm_apply_apply, conjRoots_conjRoots,
      Equiv.apply_symm_apply, Equiv.Perm.one_apply]
  have hfix : fix (e.permCongr (conjRoots f)) =
      Finset.univ.filter fun i => ((e.symm i : f.rootSet ℂ) : ℂ).im = 0 := by
    ext i
    rw [mem_fix, happ, Finset.mem_filter, ← conjRoots_eq_iff]
    simp only [Finset.mem_univ, true_and]
    exact (Equiv.eq_symm_apply e).symm
  rcases involution_fix hx h2 with h | h
  · left
    intro z
    rw [← conjRoots_eq_iff]
    have h3 := happ (e z)
    rw [h, Equiv.Perm.one_apply, Equiv.symm_apply_apply] at h3
    exact (e.injective h3).symm
  · right
    rw [← hfix]
    exact h

/-- The number of real roots, in terms of a labelling of the complex roots. -/
theorem ncard_rootSet_real (f : ℚ[X]) (e : f.rootSet ℂ ≃ Fin 23) :
    (f.rootSet ℝ).ncard =
      (Finset.univ.filter fun i => ((e.symm i : f.rootSet ℂ) : ℂ).im = 0).card := by
  have hf : f ≠ 0 := by
    have hne : (f.rootSet ℂ).Nonempty := ⟨_, (e.symm 0).2⟩
    intro h0
    rw [h0, rootSet_zero] at hne
    exact Set.not_nonempty_empty hne
  have inj : Function.Injective (IsScalarTower.toAlgHom ℚ ℝ ℂ) := (algebraMap ℝ ℂ).injective
  have key : IsScalarTower.toAlgHom ℚ ℝ ℂ '' f.rootSet ℝ =
      (fun i : Fin 23 => ((e.symm i : f.rootSet ℂ) : ℂ)) ''
        ↑(Finset.univ.filter fun i => ((e.symm i : f.rootSet ℂ) : ℂ).im = 0) := by
    ext z
    simp only [Set.mem_image, mem_rootSet_of_ne hf, Finset.coe_filter, Finset.mem_univ,
      true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hz : IsScalarTower.toAlgHom ℚ ℝ ℂ r ∈ f.rootSet ℂ := by
        rw [mem_rootSet_of_ne hf, aeval_algHom_apply, hr, map_zero]
      refine ⟨e ⟨_, hz⟩, ?_, ?_⟩
      · rw [Equiv.symm_apply_apply]
        exact Complex.ofReal_im r
      · rw [Equiv.symm_apply_apply]
    · rintro ⟨i, hi, rfl⟩
      have hz := (e.symm i).2
      rw [mem_rootSet_of_ne hf] at hz
      have hre : IsScalarTower.toAlgHom ℚ ℝ ℂ ((e.symm i : f.rootSet ℂ) : ℂ).re =
          ((e.symm i : f.rootSet ℂ) : ℂ) := by
        apply Complex.ext
        · rfl
        · rw [hi]
          rfl
      exact ⟨_, inj (by rw [← aeval_algHom_apply, hre, hz, map_zero]), hre⟩
  rw [← Set.ncard_image_of_injective _ inj, key,
    Set.ncard_image_of_injective _ (fun i j h => e.symm.injective (Subtype.ext h)),
    Set.ncard_coe_finset]

/-- **Result E (i), the count.**  Under the same hypotheses `f` has `23` or `7` real
roots. -/
theorem card_real_roots (f : ℚ[X]) (e : f.rootSet ℂ ≃ Fin 23)
    (hG : ∀ σ : f.Gal, e.permCongr (Gal.galActionHom f ℂ σ) ∈ M23) :
    (f.rootSet ℝ).ncard = 23 ∨ (f.rootSet ℝ).ncard = 7 := by
  rw [ncard_rootSet_real f e]
  rcases real_roots_heptad f e hG with h | h
  · left
    rw [Finset.filter_true_of_mem (fun i _ => h _), Finset.card_univ, Fintype.card_fin]
  · exact Or.inr h.card

end Roots

end Mathieu
