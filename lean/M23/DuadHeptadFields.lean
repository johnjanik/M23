/-
Duad fields and heptad fields [GM, Corollary 6.2], up to Gassmann's criterion.

Let `K` be a field of characteristic 0, finite and Galois over `ℚ`, and `α₀, …, α₂₂ ∈ K` distinct,
labelled so that the automorphisms of `K` act on them through `M₂₃` (`ActsThroughM23`), as for the
roots of an `M₂₃`-polynomial in its splitting field.  For a duad `d` and a heptad `H`:

* the duad field `ℚ(∑_{i∈d} αᵢ)` and the heptad field `ℚ(∑_{i∈H} αᵢ)` have degree 253
  (`finrank_duadField`, `finrank_heptadField`): the conjugates of a duad sum are the 253 duad
  sums, distinct by Lemma 5.4, and likewise for heptads;
* they are not isomorphic (`duadField_not_equiv_heptadField`): an isomorphism would extend to an
  automorphism of `K` conjugating the stabilizer of the heptad into that of the duad, which
  Section 6 excludes (`stabilizers_not_conj`);
* every automorphism of `K` fixes as many conjugates of the duad sum as of the heptad sum
  (`ncard_fixed_conj_duad_eq_heptad`): the two permutation characters of the Galois group are
  equal, which is Gassmann equivalence (Proposition 6.1, which uses the compiled census).

The other part of Corollary 6.2, that the two fields have the same Dedekind zeta function,
follows from these by Gassmann's criterion (Perlis's theorem): it is
`dedekindZeta_duadField_eq_heptadField` in `M23.DuadHeptadZeta`.
-/
import M23.Tschirnhaus
import M23.Census
import M23.Centralizer

namespace Mathieu

open M23.Kit IntermediateField

variable {K : Type*} [Field K] [CharZero K]

/-- The sum of the roots over `s`. -/
def rootSum (α : Fin 23 → K) (s : Finset (Fin 23)) : K := ∑ i ∈ s, α i

theorem ActsThroughM23.realizes {α : Fin 23 → K} (hG : ActsThroughM23 α) : RealizesM23 α :=
  fun g hg => by
    obtain ⟨σ, hσ⟩ := hG.surj g hg
    exact ⟨σ.toRingEquiv, hσ⟩

theorem rootSum_apply {α : Fin 23 → K} {σ : K ≃ₐ[ℚ] K} {g : P23} (hσ : ∀ i, σ (α i) = α (g i))
    (s : Finset (Fin 23)) : σ (rootSum α s) = rootSum α (s.image g) := by
  unfold rootSum
  rw [map_sum, Finset.sum_image (fun x _ y _ h => g.injective h)]
  exact Finset.sum_congr rfl fun i _ => hσ i

theorem rootSum_inj {α : Fin 23 → K} (hα : Function.Injective α) (hG : ActsThroughM23 α)
    {s t : Finset (Fin 23)} (hst : s.card = t.card) (h : rootSum α s = rootSum α t) : s = t := by
  by_contra hne
  exact sums_ne hα hG.realizes hst hne h

/-- The automorphisms of `K` fixing `x` are those fixing `ℚ(x)`. -/
theorem fixingSubgroup_adjoin_simple (x : K) :
    (ℚ⟮x⟯).fixingSubgroup = MulAction.stabilizer Gal(K/ℚ) x := by
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
  constructor
  · intro h
    exact h x (mem_adjoin_simple_self ℚ x)
  · intro hx y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz => rw [Set.mem_singleton_iff.mp hz]; exact hx
    | algebraMap r => exact σ.commutes r
    | add a b _ _ ha hb => rw [map_add, ha, hb]
    | inv a _ ha => rw [map_inv₀, ha]
    | mul a b _ _ ha hb => rw [map_mul, ha, hb]

/-- The degree of `ℚ(x)` is the number of conjugates of `x`. -/
theorem finrank_adjoin_eq_ncard_orbit [FiniteDimensional ℚ K] [IsGalois ℚ K] (x : K) :
    Module.finrank ℚ ℚ⟮x⟯ = (MulAction.orbit Gal(K/ℚ) x).ncard := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixingSubgroup_adjoin_simple,
    MulAction.index_stabilizer]

/-- The conjugates of a root sum are the root sums over the images of `s` under `M₂₃`. -/
theorem orbit_rootSum {α : Fin 23 → K} (hG : ActsThroughM23 α) (s : Finset (Fin 23)) :
    MulAction.orbit Gal(K/ℚ) (rootSum α s) =
      rootSum α '' {t | ∃ g ∈ M23, t = s.image g} := by
  ext y
  simp only [MulAction.mem_orbit_iff, Set.mem_image, Set.mem_ofPred_eq, AlgEquiv.smul_def]
  constructor
  · rintro ⟨σ, rfl⟩
    obtain ⟨g, hg, hσ⟩ := hG.mem σ
    exact ⟨s.image g, ⟨g, hg, rfl⟩, (rootSum_apply hσ s).symm⟩
  · rintro ⟨t, ⟨g, hg, rfl⟩, rfl⟩
    obtain ⟨σ, hσ⟩ := hG.surj g hg
    exact ⟨σ, rootSum_apply hσ s⟩

theorem images_duad {d : Finset (Fin 23)} (hd : d.card = 2) :
    {t | ∃ g ∈ M23, t = d.image g} = {t : Finset (Fin 23) | t.card = 2} := by
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, -, rfl⟩
    rw [Finset.card_image_of_injective _ g.injective, hd]
  · intro ht
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hd
    obtain ⟨c, e, hce, rfl⟩ := Finset.card_eq_two.mp ht
    obtain ⟨g, hg, hga, hgb⟩ := two_transitive hab hce
    exact ⟨g, hg, by rw [Finset.image_insert, Finset.image_singleton, hga, hgb]⟩

theorem images_heptad {H : Finset (Fin 23)} (hH : IsHeptad H) :
    {t | ∃ g ∈ M23, t = H.image g} = {t : Finset (Fin 23) | IsHeptad t} := by
  ext t
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact hH.image hg
  · rintro ⟨ρ', hρ', rfl⟩
    obtain ⟨ρ, hρ, rfl⟩ := hH
    refine ⟨ρ' * ρ⁻¹, M23.mul_mem hρ' (M23.inv_mem hρ), ?_⟩
    rw [Finset.image_image]
    congr 1
    funext i
    simp

theorem ncard_orbit_duad {α : Fin 23 → K} (hα : Function.Injective α) (hG : ActsThroughM23 α)
    {d : Finset (Fin 23)} (hd : d.card = 2) :
    (MulAction.orbit Gal(K/ℚ) (rootSum α d)).ncard = 253 := by
  have hinj : Set.InjOn (rootSum α) {t : Finset (Fin 23) | t.card = 2} :=
    fun s hs t ht h => rootSum_inj hα hG (by rw [Set.mem_ofPred_eq.mp hs, Set.mem_ofPred_eq.mp ht]) h
  rw [orbit_rootSum hG, images_duad hd, hinj.ncard_image, ncard_duads]

theorem ncard_orbit_heptad {α : Fin 23 → K} (hα : Function.Injective α) (hG : ActsThroughM23 α)
    {H : Finset (Fin 23)} (hH : IsHeptad H) :
    (MulAction.orbit Gal(K/ℚ) (rootSum α H)).ncard = 253 := by
  have hinj : Set.InjOn (rootSum α) {t : Finset (Fin 23) | IsHeptad t} :=
    fun s hs t ht h => rootSum_inj hα hG
      (by rw [(Set.mem_ofPred_eq.mp hs).card, (Set.mem_ofPred_eq.mp ht).card]) h
  rw [orbit_rootSum hG, images_heptad hH, hinj.ncard_image, ncard_heptads]

/-- **The duad field has degree 253.** -/
theorem finrank_duadField [FiniteDimensional ℚ K] [IsGalois ℚ K] {α : Fin 23 → K}
    (hα : Function.Injective α) (hG : ActsThroughM23 α) {d : Finset (Fin 23)} (hd : d.card = 2) :
    Module.finrank ℚ ℚ⟮rootSum α d⟯ = 253 := by
  rw [finrank_adjoin_eq_ncard_orbit, ncard_orbit_duad hα hG hd]

/-- **The heptad field has degree 253.** -/
theorem finrank_heptadField [FiniteDimensional ℚ K] [IsGalois ℚ K] {α : Fin 23 → K}
    (hα : Function.Injective α) (hG : ActsThroughM23 α) {H : Finset (Fin 23)} (hH : IsHeptad H) :
    Module.finrank ℚ ℚ⟮rootSum α H⟯ = 253 := by
  rw [finrank_adjoin_eq_ncard_orbit, ncard_orbit_heptad hα hG hH]

/-- **The duad field and the heptad field are not isomorphic.** -/
theorem duadField_not_equiv_heptadField [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {α : Fin 23 → K} (hα : Function.Injective α) (hG : ActsThroughM23 α)
    {d H : Finset (Fin 23)} (hd : d.card = 2) (hH : IsHeptad H) :
    IsEmpty (ℚ⟮rootSum α d⟯ ≃ₐ[ℚ] ℚ⟮rootSum α H⟯) := by
  refine ⟨fun φ => ?_⟩
  -- an automorphism `τ` of `K` mapping the duad sum into the heptad field
  let τ : Gal(K/ℚ) := φ.liftNormal K
  have hτ : τ (rootSum α d) ∈ ℚ⟮rootSum α H⟯ := by
    have := AlgEquiv.liftNormal_commutes φ K ⟨rootSum α d, mem_adjoin_simple_self ℚ _⟩
    simp only [IntermediateField.algebraMap_apply] at this
    rw [show τ (rootSum α d) = _ from this]
    exact (φ ⟨rootSum α d, mem_adjoin_simple_self ℚ _⟩).2
  obtain ⟨t, ht, hτt⟩ := hG.mem τ
  have hτinv : ∀ i, τ⁻¹ (α i) = α ((t : P23)⁻¹ i) := by
    intro i
    have := hτt ((t : P23)⁻¹ i)
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
    rw [← this]
    simp only [AlgEquiv.coe_inv, AlgEquiv.symm_apply_apply, Equiv.Perm.coe_inv]
  -- every element of the stabilizer of `H` is conjugated by `t⁻¹` into that of `d`
  have key : ∀ g ∈ M23, H.image g = H → d.image ((t : P23)⁻¹ * g * t) = d := by
    intro g hg hgH
    obtain ⟨σ, hσ⟩ := hG.surj g hg
    have hσH : σ (rootSum α H) = rootSum α H := by rw [rootSum_apply hσ, hgH]
    have hfix : σ ∈ (ℚ⟮rootSum α H⟯).fixingSubgroup := by
      rw [fixingSubgroup_adjoin_simple, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      exact hσH
    have h1 : σ (τ (rootSum α d)) = τ (rootSum α d) :=
      (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hfix _ hτ
    have hconj : ∀ i, (τ⁻¹ * σ * τ) (α i) = α (((t : P23)⁻¹ * g * t) i) := by
      intro i
      simp only [AlgEquiv.mul_apply, Equiv.Perm.mul_apply, hτt, hσ, hτinv]
    have h2 : (τ⁻¹ * σ * τ) (rootSum α d) = rootSum α d := by
      simp only [AlgEquiv.mul_apply, h1, AlgEquiv.coe_inv, AlgEquiv.symm_apply_apply]
    rw [rootSum_apply hconj] at h2
    exact rootSum_inj hα hG (by rw [Finset.card_image_of_injective _ (Equiv.injective _)]) h2
  -- with `H = fix₁.image ρ`, this contradicts Section 6
  obtain ⟨ρ, hρ, rfl⟩ := hH
  apply stabilizers_not_conj hd ((t : P23)⁻¹ * ρ)
  intro σ' ⟨hσ', hfix⟩
  have hg : ρ * σ' * ρ⁻¹ ∈ M23 := M23.mul_mem (M23.mul_mem hρ hσ') (M23.inv_mem hρ)
  have hgH : (fix₁.image ρ).image (ρ * σ' * ρ⁻¹) = fix₁.image ρ := by
    rw [Finset.image_image]
    conv_rhs => rw [← hfix, Finset.image_image]
    congr 1
    funext i
    simp
  have := key _ hg hgH
  refine ⟨?_, ?_⟩
  · simpa [mul_assoc] using
      M23.mul_mem (M23.mul_mem (M23.inv_mem ht) hg) ht
  · convert this using 2
    group

/-- **Gassmann equivalence of the duad and heptad fields**: every automorphism of `K` fixes as
many conjugates of the duad sum as of the heptad sum.  This uses Proposition 6.1, from the
compiled census. -/
theorem ncard_fixed_conj_duad_eq_heptad {α : Fin 23 → K} (hα : Function.Injective α)
    (hG : ActsThroughM23 α) (σ : Gal(K/ℚ)) {d H : Finset (Fin 23)} (hd : d.card = 2)
    (hH : IsHeptad H) :
    {y ∈ MulAction.orbit Gal(K/ℚ) (rootSum α d) | σ y = y}.ncard =
      {y ∈ MulAction.orbit Gal(K/ℚ) (rootSum α H) | σ y = y}.ncard := by
  obtain ⟨g, hg, hσ⟩ := hG.mem σ
  have hfix : ∀ S : Set (Finset (Fin 23)), (∀ s ∈ S, ∀ t ∈ S, s.card = t.card) →
      (∀ s ∈ S, s.image g ∈ S) →
      {y ∈ rootSum α '' S | σ y = y} = rootSum α '' {s | s ∈ S ∧ s.image g = s} := by
    intro S hS hS'
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hy⟩
      rw [rootSum_apply hσ] at hy
      exact ⟨s, ⟨hs, rootSum_inj hα hG (hS _ (hS' s hs) s hs) hy⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hgs⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, by rw [rootSum_apply hσ, hgs]⟩
  have hinj : ∀ S : Set (Finset (Fin 23)), (∀ s ∈ S, ∀ t ∈ S, s.card = t.card) →
      Set.InjOn (rootSum α) {s | s ∈ S ∧ s.image g = s} :=
    fun S hS s hs t ht h => rootSum_inj hα hG (hS s hs.1 t ht.1) h
  have hD : ∀ s ∈ {t : Finset (Fin 23) | t.card = 2}, ∀ t ∈ {t : Finset (Fin 23) | t.card = 2},
      s.card = t.card := fun s hs t ht => by rw [Set.mem_ofPred_eq.mp hs, Set.mem_ofPred_eq.mp ht]
  have hHp : ∀ s ∈ {t : Finset (Fin 23) | IsHeptad t}, ∀ t ∈ {t : Finset (Fin 23) | IsHeptad t},
      s.card = t.card :=
    fun s hs t ht => by rw [(Set.mem_ofPred_eq.mp hs).card, (Set.mem_ofPred_eq.mp ht).card]
  rw [orbit_rootSum hG, images_duad hd, orbit_rootSum hG, images_heptad hH,
    hfix _ hD (fun s hs => by
      rw [Set.mem_ofPred_eq, Finset.card_image_of_injective _ g.injective]; exact hs),
    hfix _ hHp (fun s hs => (Set.mem_ofPred_eq.mp hs).image hg),
    (hinj _ hD).ncard_image, (hinj _ hHp).ncard_image]
  exact card_fixed_duads_eq_card_fixed_heptads hg

end Mathieu
