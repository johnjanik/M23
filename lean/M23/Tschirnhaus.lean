/-
Covariants are Tschirnhaus maps [GM, Proposition 8.2].

Let `K` be a field of characteristic 0, finite and Galois over `ℚ`, and `α₀, …, α₂₂ ∈ K` distinct roots of a polynomial
`f ≠ 0` over `ℚ` of degree at most 23, labelled so that the Galois group acts on them through
`M₂₃` (`ActsThroughM23`: every automorphism permutes the `αᵢ` by an element of `M₂₃`, and every
element of `M₂₃` arises).  Let `D₀, …, D₂₂ ∈ ℚ[x₀, …, x₂₂]` be an `M₂₃`-covariant:
`rename g Dᵢ = D_{g i}` for `g ∈ M₂₃`.  Then there is a unique `P ∈ ℚ[x]` of degree at most 22
with `Dᵢ(α) = P(αᵢ)` for every `i` (`exists_unique_tschirnhaus`).

Proof.  The automorphisms fixing `α₀` act through the stabilizer of the point `0` in `M₂₃`,
which fixes `D₀`; so they fix `D₀(α)`, which lies in `ℚ(α₀)` by the Galois correspondence and
is `P(α₀)` with `deg P < [ℚ(α₀) : ℚ] = 23` (`natDegree_minpoly`: `f` bounds the degree, and
the 23 roots `αᵢ`, conjugate to `α₀`, are roots of the minimal polynomial).  Applying the
automorphisms gives `Dᵢ(α) = P(αᵢ)` for every `i`.
-/
import M23.HeptadSums
import Mathlib.FieldTheory.Galois.Basic

namespace Mathieu

open M23.Kit Polynomial IntermediateField

variable {K : Type*} [Field K] [CharZero K]

/-- The Galois group of `K / ℚ` acts on `α₀, …, α₂₂` through `M₂₃`: every automorphism permutes
them by an element of `M₂₃`, and every element of `M₂₃` arises. -/
structure ActsThroughM23 (α : Fin 23 → K) : Prop where
  mem : ∀ σ : K ≃ₐ[ℚ] K, ∃ g ∈ M23, ∀ i, σ (α i) = α (g i)
  surj : ∀ g ∈ M23, ∃ σ : K ≃ₐ[ℚ] K, ∀ i, σ (α i) = α (g i)

/-- An `M₂₃`-covariant: a tuple of polynomials permuted by `M₂₃` as the variables are. -/
def IsCovariant (D : Fin 23 → MvPolynomial (Fin 23) ℚ) : Prop :=
  ∀ g ∈ M23, ∀ i, MvPolynomial.rename g (D i) = D (g i)

/-- An automorphism acting on the roots by `g ∈ M₂₃` maps `Dᵢ(α)` to `D_{g i}(α)`. -/
theorem aeval_covariant {D : Fin 23 → MvPolynomial (Fin 23) ℚ} (hD : IsCovariant D)
    {α : Fin 23 → K} {σ : K ≃ₐ[ℚ] K} {g : P23} (hg : g ∈ M23) (hσ : ∀ i, σ (α i) = α (g i))
    (i : Fin 23) :
    σ (MvPolynomial.aeval α (D i)) = MvPolynomial.aeval α (D (g i)) := by
  have h1 : σ (MvPolynomial.aeval α (D i)) =
      MvPolynomial.aeval (fun j => σ (α j)) (D i) :=
    MvPolynomial.comp_aeval_apply α (σ : K →ₐ[ℚ] K) (D i)
  rw [h1, ← hD g hg i, MvPolynomial.aeval_rename, show (fun j => σ (α j)) = α ∘ ⇑g from funext hσ]

theorem exists_mem_M23_apply_zero (j : Fin 23) : ∃ g ∈ M23, g 0 = j := by
  by_cases hj : j = 1
  · obtain ⟨g, hg, h0, -⟩ := two_transitive (i := 0) (j := 1) (k := 1) (l := 0)
      (by decide) (by decide)
    exact ⟨g, hg, hj ▸ h0⟩
  · obtain ⟨g, hg, h0, -⟩ := two_transitive (i := 0) (j := 1) (k := j) (l := 1)
      (by decide) hj
    exact ⟨g, hg, h0⟩

/-- **The roots have degree 23.** -/
theorem natDegree_minpoly [FiniteDimensional ℚ K] {α : Fin 23 → K}
    (hα : Function.Injective α) (hG : ActsThroughM23 α) {f : ℚ[X]} (hf0 : f ≠ 0)
    (hf : f.natDegree ≤ 23) (hroot : aeval (α 0) f = 0) :
    (minpoly ℚ (α 0)).natDegree = 23 := by
  classical
  have hint : IsIntegral ℚ (α 0) := IsIntegral.of_finite ℚ (α 0)
  apply le_antisymm
  · exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ (α 0) hroot) hf0).trans hf
  · -- the 23 roots are conjugate to `α₀`, hence roots of the minimal polynomial
    have hroots : ∀ j, aeval (α j) (minpoly ℚ (α 0)) = 0 := by
      intro j
      obtain ⟨g, hg, hg0⟩ := exists_mem_M23_apply_zero j
      obtain ⟨σ, hσ⟩ := hG.surj g hg
      rw [← hg0, ← hσ 0, aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
    have hm0 : (minpoly ℚ (α 0)).map (algebraMap ℚ K) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr (minpoly.ne_zero hint)
    have hsub : (Finset.univ.image α).val ⊆ ((minpoly ℚ (α 0)).map (algebraMap ℚ K)).roots := by
      intro x hx
      rw [Finset.mem_val, Finset.mem_image] at hx
      obtain ⟨j, -, hj⟩ := hx
      rw [← hj, mem_roots hm0, IsRoot.def, eval_map_algebraMap]
      exact hroots j
    have h := card_le_degree_of_subset_roots hsub
    rw [Finset.card_image_of_injective _ hα, Finset.card_univ, Fintype.card_fin,
      natDegree_map] at h
    exact h

/-- **[GM, Proposition 8.2]: covariants are Tschirnhaus maps.** -/
theorem exists_unique_tschirnhaus [FiniteDimensional ℚ K] [IsGalois ℚ K] {α : Fin 23 → K}
    (hα : Function.Injective α) (hG : ActsThroughM23 α) {f : ℚ[X]} (hf0 : f ≠ 0)
    (hf : f.natDegree ≤ 23) (hroot : aeval (α 0) f = 0)
    {D : Fin 23 → MvPolynomial (Fin 23) ℚ} (hD : IsCovariant D) :
    ∃! P : ℚ[X], P.natDegree ≤ 22 ∧ ∀ i, MvPolynomial.aeval α (D i) = aeval (α i) P := by
  have hint : IsIntegral ℚ (α 0) := IsIntegral.of_finite ℚ (α 0)
  have hdeg := natDegree_minpoly hα hG hf0 hf hroot
  -- `D₀(α)` is fixed by the automorphisms fixing `α₀`, so it lies in `ℚ(α₀)`
  have hfix : MvPolynomial.aeval α (D 0) ∈
      IntermediateField.fixedField (IntermediateField.fixingSubgroup ℚ⟮α 0⟯) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hσ0 : σ (α 0) = α 0 :=
      (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ (α 0)
        (IntermediateField.mem_adjoin_simple_self ℚ (α 0))
    obtain ⟨g, hg, hσg⟩ := hG.mem σ
    have hg0 : g 0 = 0 := hα ((hσg 0).symm.trans hσ0)
    rw [aeval_covariant hD hg hσg 0, hg0]
  rw [IsGalois.fixedField_fixingSubgroup] at hfix
  obtain ⟨P, hPdeg, hP⟩ :=
    (IntermediateField.adjoin.powerBasis hint).exists_eq_aeval ⟨_, hfix⟩
  have hP0 : MvPolynomial.aeval α (D 0) = aeval (α 0) P := by
    have := congrArg Subtype.val hP
    simpa using this
  have hPdeg' : P.natDegree ≤ 22 := by
    have : P.natDegree < 23 := by simpa [hdeg] using hPdeg
    omega
  -- all the other roots, by the automorphisms
  have hall : ∀ i, MvPolynomial.aeval α (D i) = aeval (α i) P := by
    intro i
    obtain ⟨g, hg, hg0⟩ := exists_mem_M23_apply_zero i
    obtain ⟨σ, hσ⟩ := hG.surj g hg
    rw [← hg0, ← aeval_covariant hD hg hσ 0, hP0, ← hσ 0, aeval_algEquiv, AlgHom.comp_apply]
    rfl
  refine ⟨P, ⟨hPdeg', hall⟩, fun Q ⟨hQdeg, hQ⟩ => ?_⟩
  -- uniqueness: `P - Q` vanishes at `α₀` and has degree below 23
  have hsub : aeval (α 0) (Q - P) = 0 := by
    rw [map_sub, ← hQ 0, ← hall 0, sub_self]
  have h0 := eq_zero_of_dvd_of_natDegree_lt (minpoly.dvd ℚ (α 0) hsub)
    (by rw [hdeg]; exact lt_of_le_of_lt (natDegree_sub_le Q P) (by omega))
  exact sub_eq_zero.mp h0

end Mathieu
