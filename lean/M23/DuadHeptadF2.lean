/-
The duad and heptad permutation modules of `M₂₃` are not isomorphic over `𝔽₂`.

The stabilizers in `M₂₃` of a duad and of a heptad are not conjugate (`M23.Centralizer`), yet
their permutation characters agree, `1 + 22 + 230`; so the fields they cut out have the same
zeta function (`M23.DuadHeptadZeta`) and the permutation modules `ℚ[duads]` and `ℚ[heptads]`
are isomorphic.  Over `𝔽₂` they are not (`no_equivariant_equiv`).  Over `ℤ_ℓ` they are
isomorphic exactly for `ℓ ≠ 2, 3` (`scripts/integral_gassmann.py`), so the two Artin motives
are isomorphic with rational coefficients and not with integral ones.

Proof.  Let `φ : 𝔽₂[duads] → 𝔽₂[heptads]` be an `M₂₃`-equivariant linear isomorphism, and
`ψ : 𝔽₂[heptads] → 𝔽₂²³` the map sending a heptad to its indicator vector.  The image of `ψ`
is the Golay code `G`, of dimension `12`, and `T = ψ ∘ φ` is equivariant with the same image.
The image `v = T(δ_{01})` of the duad `{0, 1}` is a codeword fixed by the stabilizer of
`{0, 1}`.  Two elements of that stabilizer, `s₁` of order `4` and `s₂` of order `3`, fix only
the codewords `0` and `𝟙` (a check over the `4096` codewords), so `v ∈ {0, 𝟙}`.  Both are fixed
by `M₂₃`, which is transitive on duads, so `T` sends every duad to `v` and its image has
dimension at most `1`, not `12`.
-/
import M23.HeptadSums

namespace Mathieu

open M23.Kit M23.Data PermModule Module

local notation "𝔽" => ZMod 2

/-! ### Duads, heptads and their permutation modules -/

/-- The `253` duads: the sets of two points. -/
abbrev Duad := {s : Finset (Fin 23) // s.card = 2}

/-- The `253` heptads of the Steiner system `S(4, 7, 23)`. -/
abbrev Heptad := {s : Finset (Fin 23) // IsHeptad s}

noncomputable instance : Fintype Heptad := Fintype.ofFinite Heptad

/-- A permutation of the points acting on duads. -/
def duadMap (σ : P23) (d : Duad) : Duad :=
  ⟨d.1.image σ, by rw [Finset.card_image_of_injective _ σ.injective]; exact d.2⟩

/-- An element of `M₂₃` acting on heptads. -/
def heptadMap {σ : P23} (hσ : σ ∈ M23) (h : Heptad) : Heptad :=
  ⟨h.1.image σ, h.2.image hσ⟩

theorem duadMap_inv_duadMap (σ : P23) (d : Duad) : duadMap σ⁻¹ (duadMap σ d) = d :=
  Subtype.ext (by simp [duadMap, Finset.image_image, Function.comp_def])

theorem duadMap_duadMap_inv (σ : P23) (d : Duad) : duadMap σ (duadMap σ⁻¹ d) = d :=
  Subtype.ext (by simp [duadMap, Finset.image_image, Function.comp_def])

theorem heptadMap_inv_heptadMap {σ : P23} (hσ : σ ∈ M23) (h : Heptad) :
    heptadMap (M23.inv_mem hσ) (heptadMap hσ h) = h :=
  Subtype.ext (by simp [heptadMap, Finset.image_image, Function.comp_def])

theorem heptadMap_heptadMap_inv {σ : P23} (hσ : σ ∈ M23) (h : Heptad) :
    heptadMap hσ (heptadMap (M23.inv_mem hσ) h) = h :=
  Subtype.ext (by simp [heptadMap, Finset.image_image, Function.comp_def])

/-- The permutation module `𝔽₂[duads]`: `σ` sends `f` to `d ↦ f (σ⁻¹ d)`. -/
def duadRep (σ : P23) : (Duad → 𝔽) →ₗ[𝔽] (Duad → 𝔽) where
  toFun f d := f (duadMap σ⁻¹ d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The permutation module `𝔽₂[heptads]`: `σ ∈ M₂₃` sends `f` to `h ↦ f (σ⁻¹ h)`. -/
def heptadRep {σ : P23} (hσ : σ ∈ M23) : (Heptad → 𝔽) →ₗ[𝔽] (Heptad → 𝔽) where
  toFun f h := f (heptadMap (M23.inv_mem hσ) h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The basis vector of a duad. -/
def duadVec (d : Duad) : Duad → 𝔽 := fun e => if d = e then 1 else 0

theorem duadRep_vec (σ : P23) (d : Duad) : duadRep σ (duadVec d) = duadVec (duadMap σ d) := by
  funext e
  show (if d = duadMap σ⁻¹ e then (1 : 𝔽) else 0) = if duadMap σ d = e then 1 else 0
  have key : d = duadMap σ⁻¹ e ↔ duadMap σ d = e := by
    constructor
    · rintro rfl
      exact duadMap_duadMap_inv σ e
    · rintro rfl
      exact (duadMap_inv_duadMap σ d).symm
  by_cases h : duadMap σ d = e
  · rw [ite_eq_left (key.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt key.mp h), ite_eq_right h]

/-! ### Heptads span the Golay code -/

/-- `𝔽₂[heptads] → 𝔽₂²³`: a heptad goes to its indicator vector. -/
noncomputable def heptadSum : (Heptad → 𝔽) →ₗ[𝔽] (Fin 23 → 𝔽) where
  toFun f := ∑ h, f h • ind h.1
  map_add' f g := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

theorem heptadSum_apply (f : Heptad → 𝔽) : heptadSum f = ∑ h, f h • ind h.1 := rfl

theorem heptadSum_mem (f : Heptad → 𝔽) : heptadSum f ∈ golay :=
  Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ h.2.mem_golay

/-- Every codeword is a sum of heptads. -/
theorem golay_le_range : golay ≤ LinearMap.range heptadSum := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨σ, hσ, rfl⟩
  let h : Heptad := ⟨fix₁.image σ, ⟨σ, hσ, rfl⟩⟩
  refine ⟨fun e => if h = e then 1 else 0, ?_⟩
  rw [heptadSum_apply, Finset.sum_eq_single h
    (fun e _ he => by rw [ite_eq_right (Ne.symm he), zero_smul]) (by simp), ite_eq_left rfl, one_smul,
    ← ind_fix₁, permRep_ind]

/-- `ψ` is `M₂₃`-equivariant. -/
theorem heptadSum_rep {σ : P23} (hσ : σ ∈ M23) (f : Heptad → 𝔽) :
    heptadSum (heptadRep hσ f) = permRep 𝔽 23 σ (heptadSum f) := by
  let e : Heptad ≃ Heptad :=
    { toFun := heptadMap hσ
      invFun := heptadMap (M23.inv_mem hσ)
      left_inv := heptadMap_inv_heptadMap hσ
      right_inv := heptadMap_heptadMap_inv hσ }
  rw [heptadSum_apply, heptadSum_apply, map_sum]
  simp only [map_smul, permRep_ind]
  exact (Fintype.sum_equiv e (fun h => f h • ind (h.1.image σ))
    (fun h => f (heptadMap (M23.inv_mem hσ) h) • ind h.1)
    (fun h => by
      show f h • ind (h.1.image σ) = f (heptadMap _ (heptadMap hσ h)) • ind (h.1.image σ)
      rw [heptadMap_inv_heptadMap])).symm

/-! ### Two elements of the stabilizer of the duad `{0, 1}` -/

/-- The code of `s₁`, of order `4`; it exchanges `0` and `1`. -/
def cs₁ : ℕ := 22890528267810529268807166865836033
/-- The code of `s₁⁻¹`. -/
def cs₁inv : ℕ := 9600162726300764361840072792016897
/-- The code of `s₂`, of order `3`; it fixes `0` and `1`. -/
def cs₂ : ℕ := 25212871087634949343415153547890720
/-- The code of `s₂⁻¹`. -/
def cs₂inv : ℕ := 18379274409690480207461046189147168

def s₁ : P23 := ofPair cs₁ cs₁inv (by decide +kernel)
def s₂ : P23 := ofPair cs₂ cs₂inv (by decide +kernel)

theorem s₁_mem : s₁ ∈ M23 := by
  rw [mem_M23_iff, s₁, code_ofPair]
  decide +kernel

theorem s₂_mem : s₂ ∈ M23 := by
  rw [mem_M23_iff, s₂, code_ofPair]
  decide +kernel

theorem s₁_zero : s₁ 0 = 1 := Fin.ext (by rw [← ap_code_fin, s₁, code_ofPair]; decide +kernel)
theorem s₁_one : s₁ 1 = 0 := Fin.ext (by rw [← ap_code_fin, s₁, code_ofPair]; decide +kernel)
theorem s₂_zero : s₂ 0 = 0 := Fin.ext (by rw [← ap_code_fin, s₂, code_ofPair]; decide +kernel)
theorem s₂_one : s₂ 1 = 1 := Fin.ext (by rw [← ap_code_fin, s₂, code_ofPair]; decide +kernel)

/-- The duad `{0, 1}`. -/
def d₀ : Duad := ⟨{0, 1}, by decide⟩

theorem duadMap_s₁ : duadMap s₁ d₀ = d₀ := Subtype.ext (by
  show ({0, 1} : Finset (Fin 23)).image s₁ = {0, 1}
  rw [Finset.image_insert, Finset.image_singleton, s₁_zero, s₁_one, Finset.pair_comm])

theorem duadMap_s₂ : duadMap s₂ d₀ = d₀ := Subtype.ext (by
  show ({0, 1} : Finset (Fin 23)).image s₂ = {0, 1}
  rw [Finset.image_insert, Finset.image_singleton, s₂_zero, s₂_one])

/-- `M₂₃` is transitive on duads. -/
theorem exists_duadMap (d : Duad) : ∃ σ ∈ M23, duadMap σ d₀ = d := by
  obtain ⟨a, b, hab, hd⟩ := Finset.card_eq_two.mp d.2
  obtain ⟨σ, hσ, h0, h1⟩ := two_transitive (show (0 : Fin 23) ≠ 1 by decide) hab
  refine ⟨σ, hσ, Subtype.ext ?_⟩
  show ({0, 1} : Finset (Fin 23)).image σ = d.1
  rw [Finset.image_insert, Finset.image_singleton, h0, h1, hd]

/-! ### The codewords fixed by `s₁` and `s₂` -/

/-- Bits `0, …, 22` of two numbers agree. -/
def agree (a b : ℕ) : Bool := (List.range 23).all fun i => a.testBit i == b.testBit i

theorem vec_eq_of_agree {a b : ℕ} (h : agree a b = true) : vec 23 a = vec 23 b := by
  funext i
  have := all_range h i.isLt
  simp only [beq_iff_eq] at this
  simp [vec, this]

theorem agree_of_vec_eq {a b : ℕ} (h : vec 23 a = vec 23 b) : agree a b = true := by
  refine List.all_eq_true.mpr fun i hi => ?_
  have := congrFun h ⟨i, List.mem_range.mp hi⟩
  simp only [vec] at this
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

/-- Of the `4096` codewords, only `0` and `𝟙` are fixed by both `s₁` and `s₂`. -/
theorem stab_fix_check :
    (List.range 4096).all (fun x =>
      !(agree (actMask cs₁inv (comb golayBasis x)) (comb golayBasis x) &&
          agree (actMask cs₂inv (comb golayBasis x)) (comb golayBasis x)) ||
        agree (comb golayBasis x) 0 || agree (comb golayBasis x) (2 ^ 23 - 1)) = true := by
  decide +kernel

theorem fixed_golay {c : Fin 23 → 𝔽} (hc : c ∈ golay) (h₁ : permRep 𝔽 23 s₁ c = c)
    (h₂ : permRep 𝔽 23 s₂ c = c) : c = 0 ∨ c = one 𝔽 23 := by
  obtain ⟨x, hx, rfl⟩ := exists_code hc
  have hc := all_range stab_fix_check hx
  rw [permRep_vec, s₁, code_ofPair_inv] at h₁
  rw [permRep_vec, s₂, code_ofPair_inv] at h₂
  simp only [agree_of_vec_eq h₁, agree_of_vec_eq h₂, Bool.and_self, Bool.not_true,
    Bool.false_or, Bool.or_eq_true] at hc
  rcases hc with h | h
  · exact Or.inl (by rw [vec_eq_of_agree h, vec_zero])
  · exact Or.inr (by rw [vec_eq_of_agree h, vec_full])

/-! ### The theorem -/

/-- **An equivariant map from `𝔽₂[duads]` to the Golay code has rank at most `1`**: it sends
every duad to the image `v ∈ {0, 𝟙}` of `{0, 1}`. -/
theorem duad_image_le {T : (Duad → 𝔽) →ₗ[𝔽] (Fin 23 → 𝔽)}
    (hT : ∀ σ ∈ M23, ∀ f, T (duadRep σ f) = permRep 𝔽 23 σ (T f))
    (hG : ∀ f, T f ∈ golay) (f : Duad → 𝔽) :
    T f ∈ Submodule.span 𝔽 {T (duadVec d₀)} := by
  have hfix : ∀ s ∈ M23, duadMap s d₀ = d₀ →
      permRep 𝔽 23 s (T (duadVec d₀)) = T (duadVec d₀) := by
    intro s hs hd
    rw [← hT s hs, duadRep_vec, hd]
  have hv := fixed_golay (hG _) (hfix s₁ s₁_mem duadMap_s₁) (hfix s₂ s₂_mem duadMap_s₂)
  have hall : ∀ d, T (duadVec d) = T (duadVec d₀) := by
    intro d
    obtain ⟨σ, hσ, rfl⟩ := exists_duadMap d
    rw [← duadRep_vec, hT σ hσ]
    rcases hv with h | h
    · rw [h, map_zero]
    · rw [h, permRep_one]
  rw [Submodule.mem_span_singleton]
  refine ⟨∑ d, f d, ?_⟩
  have hf : f = ∑ d, f d • duadVec d := pi_eq_sum_univ f
  conv_rhs => rw [hf, map_sum]
  simp only [map_smul, hall, Finset.sum_smul]

/-- **The permutation modules of `M₂₃` on duads and on heptads are not isomorphic over `𝔽₂`.** -/
theorem no_equivariant_equiv :
    ¬ ∃ φ : (Duad → 𝔽) ≃ₗ[𝔽] (Heptad → 𝔽),
      ∀ σ (hσ : σ ∈ M23) (f : Duad → 𝔽), φ (duadRep σ f) = heptadRep hσ (φ f) := by
  rintro ⟨φ, hφ⟩
  let T : (Duad → 𝔽) →ₗ[𝔽] (Fin 23 → 𝔽) := heptadSum ∘ₗ φ.toLinearMap
  have hT : ∀ σ ∈ M23, ∀ f, T (duadRep σ f) = permRep 𝔽 23 σ (T f) := by
    intro σ hσ f
    show heptadSum (φ (duadRep σ f)) = permRep 𝔽 23 σ (heptadSum (φ f))
    rw [hφ σ hσ, heptadSum_rep]
  have hle : golay ≤ Submodule.span 𝔽 {T (duadVec d₀)} := by
    intro c hc
    obtain ⟨g, rfl⟩ := golay_le_range hc
    have h := duad_image_le hT (fun f => heptadSum_mem _) (φ.symm g)
    have e : T (φ.symm g) = heptadSum g := by
      show heptadSum (φ (φ.symm g)) = heptadSum g
      rw [LinearEquiv.apply_symm_apply]
    rwa [e] at h
  have h12 := Submodule.finrank_mono hle
  rw [finrank_golay] at h12
  have h1 := finrank_span_le_card (R := 𝔽) ({T (duadVec d₀)} : Set (Fin 23 → 𝔽))
  simp only [Set.toFinset_singleton, Finset.card_singleton] at h1
  omega

end Mathieu
