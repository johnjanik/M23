/-
The labelling criterion with `T₅` [GM, Proposition 5.1], for an automorphism acting as a
`23`-cycle.

Let `K` be a field of characteristic 0, finite and Galois over `ℚ`, and `β₀, …, β₂₂ ∈ K` distinct,
labelled so that the automorphisms act on them through `M₂₃` (`ActsThroughM23`).  Let `φ` be an
automorphism acting on the `βⱼ` as an element of order 23 (in [GM], a Frobenius element at a
prime where `f` is irreducible), and label the roots by its powers: `αₖ = β (ρ k)` with
`φ (αₖ) = α_{k+1}` (`exists_shift_labelling`).  Then:

* exactly one of the cyclic Steiner systems `S₊`, `S₋` is preserved by the automorphisms acting
  on the `αₖ` (`labelling_criterion`): by Lemma 2.1 the labelled group, a conjugate of `M₂₃`
  containing the shift, preserves one of them; if it preserved the other as well, the negation
  `i ↦ -i`, conjugated back, would normalize `M₂₃`, so lie in it, and would map the blocks of `S₊`
  to blocks of `S₋` and of `S₊` alike, which the block `supp g₊` excludes;
* for that one, `T₅ = ∑_{B} (∑_{i∈B} αᵢ)⁵` over its blocks is fixed by every automorphism, so is
  rational; if the `βⱼ` are algebraic integers it is an integer, and if `|ι βⱼ| ≤ M` for an
  embedding `ι : K → ℂ` then `|T₅| ≤ 253 (7M)⁵` (`labelling_criterion_int`).

Not formalized: that a Frobenius element at a prime where `f` is irreducible acts as a
`23`-cycle (Dedekind), and the `p`-adic computation of `T₅^±`.
-/
import M23.Tschirnhaus
import M23.CyclicSteiner
import M23.AutSteiner
import M23.Normalizer

namespace Mathieu

open M23.Kit M23.Data PermModule

local notation "𝔽" => ZMod 2

variable {K : Type*} [Field K] [CharZero K]

/-- The cyclic Golay code `G₊` (`true`) or `G₋` (`false`). -/
noncomputable def cycCode (ε : Bool) : Submodule 𝔽 (Fin 23 → 𝔽) := if ε then Gplus else Gminus

open Classical in
/-- The blocks of the Steiner system of `cycCode ε`. -/
noncomputable def blocksOf (ε : Bool) : Finset (Finset (Fin 23)) :=
  Finset.univ.filter (IsBlock (cycCode ε))

theorem mem_blocksOf {ε : Bool} {B : Finset (Fin 23)} : B ∈ blocksOf ε ↔ IsBlock (cycCode ε) B := by
  classical
  simp [blocksOf]

theorem card_blocksOf (ε : Bool) : (blocksOf ε).card = 253 := by
  rw [← Set.ncard_coe_finset]
  have : (↑(blocksOf ε) : Set (Finset (Fin 23))) = {s | IsBlock (cycCode ε) s} := by
    ext s
    simp [mem_blocksOf]
  rw [this]
  cases ε
  · exact ncard_blocks_Gminus
  · exact ncard_blocks_Gplus

/-- `T₅` for the labelling `α` and the system of `cycCode ε`. -/
noncomputable def T5 (α : Fin 23 → K) (ε : Bool) : K :=
  ∑ B ∈ blocksOf ε, (∑ i ∈ B, α i) ^ 5

/-- The automorphisms of `K` preserve the Steiner system of `cycCode ε` on the labels `α`. -/
def Preserves (α : Fin 23 → K) (ε : Bool) : Prop :=
  ∀ σ : K ≃ₐ[ℚ] K, ∃ π : P23, (∀ k, σ (α k) = α (π k)) ∧
    ∀ B, IsBlock (cycCode ε) B → IsBlock (cycCode ε) (B.image π)

/-! ### A block of `S₊` that is not a block of `S₋` -/

theorem vec_gPlus_mem : vec 23 gPlusMask ∈ Gplus := by
  rw [← coeffVec_gPlus]
  exact Submodule.subset_span ⟨0, by simp⟩

theorem vec_gPlus_not_mem : vec 23 gPlusMask ∉ Gminus := by
  intro h1
  rw [Gminus_eq] at h1
  obtain ⟨x, hx, e⟩ := exists_comb_of rfl h1
  have h2 : popc (gPlusMask ^^^ comb minusBasis x) 23 = 0 := by
    rw [← hammingNorm_vec, vec_xor, e,
      show vec 23 (comb minusBasis x) + vec 23 (comb minusBasis x) = 0 from
        funext fun i => CharTwo.add_self_eq_zero _, hammingNorm_zero]
  have h3 := all_range plus_not_minus_check hx
  rw [h2] at h3
  exact absurd h3 (by decide)

/-- The support of `g₊`. -/
def blockB0 : Finset (Fin 23) := supp (vec 23 gPlusMask)

theorem isBlock_B0 : IsBlock Gplus blockB0 := by
  refine ⟨by rw [blockB0, ind_supp]; exact vec_gPlus_mem, ?_⟩
  rw [blockB0, card_supp, hammingNorm_vec]
  decide

theorem not_isBlock_B0 : ¬ IsBlock Gminus blockB0 := fun h =>
  vec_gPlus_not_mem (by rw [← ind_supp (vec 23 gPlusMask)]; exact h.1)

theorem image_neg_eq (s : Finset (Fin 23)) : s.image (-·) = s.image cycNeg :=
  Finset.image_congr fun i _ => (cycNeg_apply i).symm

theorem image_cycNeg_cycNeg (s : Finset (Fin 23)) : (s.image cycNeg).image cycNeg = s := by
  rw [Finset.image_image]
  conv_rhs => rw [← Finset.image_id (s := s)]
  congr 1
  funext i
  simp [cycNeg_apply]

/-- Negation exchanges the blocks of `S₊` and `S₋`. -/
theorem isBlock_neg (ε : Bool) (B : Finset (Fin 23)) :
    IsBlock (cycCode ε) B ↔ IsBlock (cycCode (!ε)) (B.image cycNeg) := by
  cases ε
  · simp only [cycCode, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [isBlock_neg_iff, image_neg_eq, image_cycNeg_cycNeg]
  · simp only [cycCode, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [isBlock_neg_iff, image_neg_eq]

/-- Negation does not preserve the blocks of either system. -/
theorem not_neg_preserves (ε : Bool) :
    ¬ ∀ B, IsBlock (cycCode ε) B → IsBlock (cycCode ε) (B.image cycNeg) := by
  intro h
  cases ε
  · -- `S₋`: the image of `B₀` is a block of `S₋`, and its image `B₀` would be one too
    have h1 : IsBlock Gminus (blockB0.image cycNeg) := (isBlock_neg true blockB0).mp isBlock_B0
    have h2 := h _ h1
    rw [image_cycNeg_cycNeg] at h2
    exact not_isBlock_B0 h2
  · -- `S₊`: `B₀` is a block of `S₊`, so its image would be a block of both
    have h1 : IsBlock Gplus (blockB0.image cycNeg) := h _ isBlock_B0
    have h2 := (isBlock_neg true _).mp h1
    rw [image_cycNeg_cycNeg] at h2
    exact not_isBlock_B0 h2

/-! ### The labelled group -/

/-- An element of order `23` of `M₂₃` has a labelling by its powers: `c (ρ k) = ρ (k + 1)`. -/
theorem exists_shift_labelling {c : P23} (hc : c ∈ M23) (h23 : c ^ 23 = 1) (h1 : c ≠ 1) :
    ∃ ρ : P23, ∀ k, c (ρ k) = ρ (k + 1) := by
  obtain ⟨τ, hτ⟩ := exists_labelling (M23.inv_mem hc) (by rw [inv_pow, h23, inv_one])
    (fun h => h1 (inv_eq_one.mp h))
  refine ⟨τ⁻¹, fun k => ?_⟩
  have e : c * τ⁻¹ = τ⁻¹ * cycShift := by
    rw [← hτ]
    group
  have := congrArg (fun π : P23 => π k) e
  simpa [Equiv.Perm.mul_apply, cycShift_apply] using this

/-- The labelled group: an automorphism acting on the `β` by `g` acts on the labels by
`ρ⁻¹ g ρ`. -/
theorem act_labels {β : Fin 23 → K} {ρ : P23} {σ : K ≃ₐ[ℚ] K} {g : P23}
    (hσ : ∀ j, σ (β j) = β (g j)) (k : Fin 23) :
    σ ((β ∘ ρ) k) = (β ∘ ρ) ((ρ⁻¹ * g * ρ) k) := by
  simp [Equiv.Perm.mul_apply, hσ]

/-- **[GM, Proposition 5.1], the systems**: exactly one of `S₊`, `S₋` is preserved by the
automorphisms acting on the labels `β ∘ ρ`, and its `T₅` is rational. -/
theorem labelling_criterion [FiniteDimensional ℚ K] [IsGalois ℚ K] {β : Fin 23 → K}
    (hβ : Function.Injective β) (hG : ActsThroughM23 β) {φ : K ≃ₐ[ℚ] K} {ρ : P23}
    (hφ : ∀ k, φ (β (ρ k)) = β (ρ (k + 1))) :
    ∃ ε : Bool, Preserves (β ∘ ρ) ε ∧ ¬ Preserves (β ∘ ρ) (!ε) ∧
      T5 (β ∘ ρ) ε ∈ Set.range (algebraMap ℚ K) := by
  -- `φ` acts on the `β` by `c = ρ shift ρ⁻¹ ∈ M₂₃`
  obtain ⟨c, hc, hφc⟩ := hG.mem φ
  have hcρ : ρ * cycShift * ρ⁻¹ = c := by
    ext j
    apply congrArg Fin.val
    apply hβ
    have h1 := hφ (ρ⁻¹ j)
    rw [hφc] at h1
    simp only [Equiv.Perm.mul_apply, cycShift_apply, Equiv.Perm.coe_inv,
      Equiv.apply_symm_apply] at h1 ⊢
    exact h1.symm
  -- Lemma 2.1 for `τ = ρ⁻¹`
  have hshift : (ρ⁻¹)⁻¹ * cycShift * ρ⁻¹ ∈ M23 := by rw [inv_inv, hcρ]; exact hc
  obtain ⟨ε, hε⟩ : ∃ ε : Bool, ∀ s, IsHeptad s ↔ IsBlock (cycCode ε) (s.image ⇑(ρ⁻¹)) := by
    rcases steiner_of_shift hshift with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  have hblock : ∀ B, IsBlock (cycCode ε) B ↔ IsHeptad (B.image ρ) := by
    intro B
    rw [hε, Finset.image_image]
    conv_lhs => rw [← Finset.image_id (s := B)]
    congr! 2
    funext i
    simp
  -- the labelled group preserves the system of `ε`
  have hpres : ∀ g ∈ M23, ∀ B, IsBlock (cycCode ε) B →
      IsBlock (cycCode ε) (B.image (ρ⁻¹ * g * ρ)) := by
    intro g hg B hB
    rw [hblock] at hB ⊢
    rw [Finset.image_image]
    have : ⇑ρ ∘ ⇑(ρ⁻¹ * g * ρ) = ⇑g ∘ ⇑ρ := by
      funext i
      simp
    rw [this, ← Finset.image_image]
    exact hB.image hg
  have hP : Preserves (β ∘ ρ) ε := by
    intro σ
    obtain ⟨g, hg, hσ⟩ := hG.mem σ
    exact ⟨ρ⁻¹ * g * ρ, act_labels hσ, hpres g hg⟩
  refine ⟨ε, hP, ?_, ?_⟩
  · -- the other system is not preserved
    intro hQ
    -- every `ρ⁻¹ g ρ` preserves the system of `!ε`
    have hQ' : ∀ g ∈ M23, ∀ B, IsBlock (cycCode (!ε)) B →
        IsBlock (cycCode (!ε)) (B.image (ρ⁻¹ * g * ρ)) := by
      intro g hg B hB
      obtain ⟨σ, hσ⟩ := hG.surj g hg
      obtain ⟨π, hπ, hπB⟩ := hQ σ
      have : π = ρ⁻¹ * g * ρ := by
        ext k
        apply congrArg Fin.val
        apply (hβ.comp ρ.injective)
        rw [← hπ k, act_labels hσ k]
      exact this ▸ hπB B hB
    -- so `x = ρ ν ρ⁻¹` normalizes `M₂₃`
    let x : P23 := ρ * cycNeg * ρ⁻¹
    have hneg : cycNeg⁻¹ = cycNeg := inv_eq_of_mul_eq_one_right cycNeg_mul_self
    have hx_inv : x⁻¹ = x := by
      simp only [x, mul_inv_rev, inv_inv, mul_assoc, hneg]
    have hconj : ∀ g ∈ M23, x * g * x⁻¹ ∈ M23 := by
      intro g hg
      apply mem_M23_of_pres
      intro s hs
      -- `s.image ρ⁻¹` is a block of `ε`; push it through `ν`, then `ρ⁻¹ g ρ`, then `ν`
      have hB : IsBlock (cycCode ε) (s.image ⇑(ρ⁻¹)) := (hε s).mp hs
      have h1 := (isBlock_neg ε _).mp hB
      have h2 := hQ' g hg _ h1
      have h3 := (isBlock_neg (!ε) _).mp h2
      rw [Bool.not_not] at h3
      rw [hε]
      convert h3 using 1
      simp only [Finset.image_image, x, hx_inv]
      congr 1
      funext i
      simp
    have hxM : x ∈ M23 := by
      rw [← normalizer_M23, Subgroup.mem_normalizer_iff]
      intro h
      constructor
      · exact hconj h
      · intro hh
        have := hconj _ hh
        have hxx : x * x = 1 := by
          calc x * x = x⁻¹ * x := by rw [hx_inv]
            _ = 1 := inv_mul_cancel x
        rwa [hx_inv, show x * (x * h * x) * x = (x * x) * h * (x * x) by group,
          hxx, one_mul, mul_one] at this
    -- then `ν` preserves the blocks of `ε`, which is false
    apply not_neg_preserves ε
    intro B hB
    rw [hblock] at hB ⊢
    have := hB.image hxM
    convert this using 1
    simp only [Finset.image_image, x]
    congr 1
    funext i
    simp
  · -- `T₅` of the preserved system is fixed by every automorphism
    rw [IsGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    obtain ⟨π, hπ, hπB⟩ := hP σ
    unfold T5
    rw [map_sum]
    simp only [map_pow, map_sum, hπ]
    have himg : (blocksOf ε).image (fun B => B.image π) = blocksOf ε := by
      apply Finset.eq_of_subset_of_card_le
      · intro B hB
        obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hB
        exact mem_blocksOf.mpr (hπB _ (mem_blocksOf.mp hB'))
      · rw [Finset.card_image_of_injective _ (Finset.image_injective π.injective)]
    conv_rhs => rw [← himg]
    rw [Finset.sum_image (fun B _ B' _ h => Finset.image_injective π.injective h)]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_image (fun i _ j _ h => π.injective h)]

/-- **[GM, Proposition 5.1], the integer `T₅`**: if the roots are algebraic integers and
`|ι βⱼ| ≤ M` for an embedding `ι : K → ℂ`, the `T₅` of the preserved system is an integer of
absolute value at most `253 (7M)⁵`. -/
theorem labelling_criterion_int [FiniteDimensional ℚ K] [IsGalois ℚ K] {β : Fin 23 → K}
    (hβ : Function.Injective β) (hG : ActsThroughM23 β) {φ : K ≃ₐ[ℚ] K} {ρ : P23}
    (hφ : ∀ k, φ (β (ρ k)) = β (ρ (k + 1))) (hint : ∀ j, IsIntegral ℤ (β j))
    (ι : K →+* ℂ) {M : ℝ} (hM : ∀ j, ‖ι (β j)‖ ≤ M) :
    ∃ ε : Bool, Preserves (β ∘ ρ) ε ∧ ¬ Preserves (β ∘ ρ) (!ε) ∧
      ∃ n : ℤ, T5 (β ∘ ρ) ε = n ∧ |(n : ℝ)| ≤ 253 * (7 * M) ^ 5 := by
  obtain ⟨ε, hP, hQ, q, hq⟩ := labelling_criterion hβ hG hφ
  refine ⟨ε, hP, hQ, ?_⟩
  -- `T₅` is an algebraic integer
  have hT : IsIntegral ℤ (T5 (β ∘ ρ) ε) := by
    unfold T5
    refine IsIntegral.sum _ fun B _ => (IsIntegral.sum _ fun i _ => hint _).pow 5
  have hqint : IsIntegral ℤ q := by
    rw [← hq] at hT
    exact (isIntegral_algHom_iff ((Algebra.ofId ℚ K).restrictScalars ℤ)
      (algebraMap ℚ K).injective).mp hT
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqint
  refine ⟨n, by rw [← hq]; simp, ?_⟩
  -- the bound, through `ι`
  have hval : (ι (T5 (β ∘ ρ) ε) : ℂ) = (n : ℂ) := by rw [← hq]; simp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hBnd : ∀ B ∈ blocksOf ε, ‖ι (∑ i ∈ B, (β ∘ ρ) i)‖ ≤ 7 * M := by
    intro B hB
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hc : B.card = 7 := (mem_blocksOf.mp hB).2
    calc ∑ i ∈ B, ‖ι ((β ∘ ρ) i)‖ ≤ ∑ _i ∈ B, M := Finset.sum_le_sum fun i _ => hM _
      _ = 7 * M := by rw [Finset.sum_const, hc, nsmul_eq_mul]; norm_num
  have h1 : ‖ι (T5 (β ∘ ρ) ε)‖ ≤ 253 * (7 * M) ^ 5 := by
    unfold T5
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ B ∈ blocksOf ε, ‖ι ((∑ i ∈ B, (β ∘ ρ) i) ^ 5)‖
        ≤ ∑ _B ∈ blocksOf ε, (7 * M) ^ 5 := by
          refine Finset.sum_le_sum fun B hB => ?_
          rw [map_pow, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hBnd B hB) 5
      _ = 253 * (7 * M) ^ 5 := by rw [Finset.sum_const, card_blocksOf, nsmul_eq_mul]; norm_num
  rw [hval] at h1
  simpa [Complex.norm_intCast] using h1

/-- **[GM, Proposition 5.1], from an automorphism of order 23 on the roots**: if `φ` acts on the
`β` by an element `c` of order `23` of `M₂₃` (as a Frobenius element at a prime where `f` is
irreducible does), the roots have a labelling by the powers of `φ`, and exactly one of `S₊`, `S₋`
is preserved on it, with rational `T₅`. -/
theorem labelling_of_order_23 [FiniteDimensional ℚ K] [IsGalois ℚ K] {β : Fin 23 → K}
    (hβ : Function.Injective β) (hG : ActsThroughM23 β) {φ : K ≃ₐ[ℚ] K} {c : P23}
    (hc : c ∈ M23) (h23 : c ^ 23 = 1) (h1 : c ≠ 1) (hφ : ∀ j, φ (β j) = β (c j)) :
    ∃ ρ : P23, (∀ k, φ (β (ρ k)) = β (ρ (k + 1))) ∧
      ∃ ε : Bool, Preserves (β ∘ ρ) ε ∧ ¬ Preserves (β ∘ ρ) (!ε) ∧
        T5 (β ∘ ρ) ε ∈ Set.range (algebraMap ℚ K) := by
  obtain ⟨ρ, hρ⟩ := exists_shift_labelling hc h23 h1
  have hφρ : ∀ k, φ (β (ρ k)) = β (ρ (k + 1)) := fun k => by rw [hφ, hρ]
  exact ⟨ρ, hφρ, labelling_criterion hβ hG hφρ⟩

end Mathieu
