/-
Two cyclic Steiner systems and the sign of an element of order `23` [GM, Lemma 2.1 and
Definition 2.2].

* **Lemma 2.1 for conjugates of `M₂₃`.**  If a conjugate `τ M₂₃ τ⁻¹` of `M₂₃` in `Sym(23)`
  contains the shift `i ↦ i + 1`, its Steiner system `τ(S)` is `S₊` or `S₋`
  (`map_golay_of_shift`, `steiner_of_shift`).
* **Definition 2.2.**  Label the points by the powers of an element `σ` of order `23` of `M₂₃`.
  The labelled system is `S₊` or `S₋`, and which one does not depend on the labelling: this is
  the sign of `σ` (`IsPlus`, `IsMinus`, `isPlus_or_isMinus`, `not_isPlus_and_isMinus`).  The sign
  of `σᵏ` is that of `σ` when `k` is a nonzero square modulo `23` and the other one when it is not
  (`isPlus_pow_iff`), and `g₂` has sign `-`, `g₃` sign `+` (`isMinus_g₂`, `isPlus_g₃`).

Convention.  The papers let permutations act on the right, and `Mathieu.M23` enters each printed
permutation as the inverse function (README, Conventions).  So the printed `σ` moves the point
`x` to `σ⁻¹ x` here, and a labelling of the points `σⁱ(x₀)` by `i`, as in [GM], is a
permutation `τ` with `τ (σ⁻ⁱ x₀) = i`, that is `τ σ⁻¹ τ⁻¹ = shift`.

Proof of Lemma 2.1: the conjugate `τ⁻¹ (shift) τ` has order `23`, so it is conjugate in `M₂₃` to
`g₂` or to `g₃`, hence `g₂` or `g₂⁻¹`; two permutations conjugating `g₂` to the same element
differ by an element of its centralizer `⟨g₂⟩ ≤ M₂₃`.  So `τ(S)` is the image of `S` under one of
two fixed labellings `α₊`, `α₋`, and the kernel checks that these map the Golay code onto `G₊`
and onto `G₋`.
-/
import M23.CyclicCodes
import M23.Classes23

namespace Mathieu

open M23.Kit M23.Data PermModule

local notation "𝔽" => ZMod 2

/-! ### Images of codes under permutations -/

theorem permRep_apply_inv (σ : P23) (v : Fin 23 → 𝔽) :
    permRep 𝔽 23 σ (permRep 𝔽 23 σ⁻¹ v) = v := by
  rw [← Parabolic.map_mul_apply, mul_inv_cancel]
  simp

theorem permRep_inv_apply (σ : P23) (v : Fin 23 → 𝔽) :
    permRep 𝔽 23 σ⁻¹ (permRep 𝔽 23 σ v) = v := by
  rw [← Parabolic.map_mul_apply, inv_mul_cancel]
  simp

theorem map_permRep_mul (C : Submodule 𝔽 (Fin 23 → 𝔽)) (a b : P23) :
    C.map (permRep 𝔽 23 (a * b)) = (C.map (permRep 𝔽 23 b)).map (permRep 𝔽 23 a) := by
  rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]

theorem mem_map_permRep {σ : P23} {C : Submodule 𝔽 (Fin 23 → 𝔽)} {v : Fin 23 → 𝔽} :
    permRep 𝔽 23 σ v ∈ C.map (permRep 𝔽 23 σ) ↔ v ∈ C := by
  constructor
  · rintro ⟨w, hw, e⟩
    have h := congrArg (permRep 𝔽 23 σ⁻¹) e
    rw [permRep_inv_apply, permRep_inv_apply] at h
    rwa [← h]
  · exact Submodule.mem_map_of_mem

/-- A permutation that maps `C` into `D`, and whose inverse maps `D` into `C`, maps `C` onto
`D`. -/
theorem map_eq_of_maps {σ : P23} {C D : Submodule 𝔽 (Fin 23 → 𝔽)}
    (h1 : ∀ v ∈ C, permRep 𝔽 23 σ v ∈ D) (h2 : ∀ v ∈ D, permRep 𝔽 23 σ⁻¹ v ∈ C) :
    C.map (permRep 𝔽 23 σ) = D := by
  apply le_antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact h1 v hv
  · intro v hv
    exact ⟨permRep 𝔽 23 σ⁻¹ v, h2 v hv, permRep_apply_inv σ v⟩

/-- `M₂₃` maps the Golay code onto itself. -/
theorem map_golay_of_mem {σ : P23} (hσ : σ ∈ M23) : golay.map (permRep 𝔽 23 σ) = golay :=
  map_eq_of_maps (fun _ hv => golay_stable σ hσ hv)
    (fun _ hv => golay_stable σ⁻¹ (M23.inv_mem hσ) hv)

/-- Codes with the same image under `τ` give the same blocks. -/
theorem isHeptad_iff_of_map {τ : P23} {C : Submodule 𝔽 (Fin 23 → 𝔽)}
    (h : golay.map (permRep 𝔽 23 τ) = C) (s : Finset (Fin 23)) :
    IsHeptad s ↔ IsBlock C (s.image τ) := by
  rw [isHeptad_iff]
  show _ ↔ ind (s.image τ) ∈ C ∧ (s.image τ).card = 7
  rw [← permRep_ind, ← h, mem_map_permRep, Finset.card_image_of_injective _ τ.injective]

/-! ### Two labellings -/

/-- The labelling by the powers of the function `g₂`: `α₊ (g₂ⁱ 0) = i`. -/
def alphaP : P23 := ofPair cAlphaP cAlphaPInv (by decide +kernel)

/-- The labelling by the powers of the function `g₂⁻¹`: `α₋ (g₂⁻ⁱ 0) = i`. -/
def alphaM : P23 := ofPair cAlphaM cAlphaMInv (by decide +kernel)

@[codes] theorem code_alphaP : code alphaP = cAlphaP := code_ofPair _ _ _
@[codes] theorem code_alphaP_inv : code alphaP⁻¹ = cAlphaPInv := code_ofPair_inv _ _ _
@[codes] theorem code_alphaM : code alphaM = cAlphaM := code_ofPair _ _ _
@[codes] theorem code_alphaM_inv : code alphaM⁻¹ = cAlphaMInv := code_ofPair_inv _ _ _

theorem alphaP_conj : alphaP * g₂ * alphaP⁻¹ = cycShift := by
  rw [← code_inj, code_mul, code_mul, code_alphaP, code_g₂, code_alphaP_inv, code_cycShift]
  decide +kernel

theorem alphaM_conj : alphaM * g₂⁻¹ * alphaM⁻¹ = cycShift := by
  rw [← code_inj, code_mul, code_mul, code_alphaM, code_g₂_inv, code_alphaM_inv, code_cycShift]
  decide +kernel

theorem alphaP_check :
    alphaPCert.map Prod.fst = golayBasis ∧
      alphaPCert.all (fun p => Nat.beq (actMask cAlphaPInv p.1) (comb plusBasis p.2)) = true := by
  decide +kernel

theorem alphaPInv_check :
    alphaPInvCert.map Prod.fst = plusBasis ∧
      alphaPInvCert.all (fun p => Nat.beq (actMask cAlphaP p.1) (comb golayBasis p.2)) = true := by
  decide +kernel

theorem alphaM_check :
    alphaMCert.map Prod.fst = golayBasis ∧
      alphaMCert.all (fun p => Nat.beq (actMask cAlphaMInv p.1) (comb minusBasis p.2)) = true := by
  decide +kernel

theorem alphaMInv_check :
    alphaMInvCert.map Prod.fst = minusBasis ∧
      alphaMInvCert.all (fun p => Nat.beq (actMask cAlphaM p.1) (comb golayBasis p.2)) = true := by
  decide +kernel

/-- The labelling by the powers of `g₂` maps the Golay code onto `G₊`. -/
theorem map_alphaP : golay.map (permRep 𝔽 23 alphaP) = Gplus := by
  have h1 : spanL 23 golayBasis ≤ (spanL 23 plusBasis).comap (permRep 𝔽 23 alphaP) :=
    spanL_map alphaP_check.1 (by rw [code_alphaP_inv]; exact alphaP_check.2)
  have h2 : spanL 23 plusBasis ≤ (spanL 23 golayBasis).comap (permRep 𝔽 23 alphaP⁻¹) :=
    spanL_map alphaPInv_check.1 (by rw [inv_inv, code_alphaP]; exact alphaPInv_check.2)
  rw [golay_eq, Gplus_eq]
  exact map_eq_of_maps (fun v hv => h1 hv) (fun v hv => h2 hv)

/-- The labelling by the powers of `g₂⁻¹` maps the Golay code onto `G₋`. -/
theorem map_alphaM : golay.map (permRep 𝔽 23 alphaM) = Gminus := by
  have h1 : spanL 23 golayBasis ≤ (spanL 23 minusBasis).comap (permRep 𝔽 23 alphaM) :=
    spanL_map alphaM_check.1 (by rw [code_alphaM_inv]; exact alphaM_check.2)
  have h2 : spanL 23 minusBasis ≤ (spanL 23 golayBasis).comap (permRep 𝔽 23 alphaM⁻¹) :=
    spanL_map alphaMInv_check.1 (by rw [inv_inv, code_alphaM]; exact alphaMInv_check.2)
  rw [golay_eq, Gminus_eq]
  exact map_eq_of_maps (fun v hv => h1 hv) (fun v hv => h2 hv)

/-! ### Two cyclic Steiner systems (Lemma 2.1) -/

/-- A permutation commuting with `g₂` is a power of `g₂`, so it lies in `M₂₃`. -/
theorem mem_M23_of_commute {c : P23} (h : c * g₂ = g₂ * c) : c ∈ M23 := by
  obtain ⟨k, rfl⟩ := commute_full_cycle (dlog := dlog2) (by rw [code_g₂]; exact dlog2_ok) h
  exact pow_mem g₂_mem k

/-- Two permutations conjugating `g₂` to the same element differ by an element of `M₂₃`. -/
theorem mem_of_conj_eq {ρ α : P23} (h : ρ * g₂ * ρ⁻¹ = α * g₂ * α⁻¹) : α⁻¹ * ρ ∈ M23 := by
  apply mem_M23_of_commute
  calc α⁻¹ * ρ * g₂ = α⁻¹ * (ρ * g₂ * ρ⁻¹) * ρ := by group
    _ = α⁻¹ * (α * g₂ * α⁻¹) * ρ := by rw [h]
    _ = g₂ * (α⁻¹ * ρ) := by group

theorem cycShift_pow_23 : cycShift ^ 23 = 1 := by
  rw [← code_inj, code_pow, code_cycShift, code_one]
  decide +kernel

theorem cycShift_ne_one : cycShift ≠ 1 := by
  intro h
  have h0 : cycShift 0 = 0 := by rw [h]; rfl
  rw [cycShift_apply] at h0
  exact absurd h0 (by decide)

theorem conj_inv_conj_pow (τ x : P23) (n : ℕ) : (τ⁻¹ * x * τ) ^ n = τ⁻¹ * x ^ n * τ := by
  have h : (τ⁻¹ * x * τ⁻¹⁻¹) ^ n = τ⁻¹ * x ^ n * τ⁻¹⁻¹ := conj_pow
  rwa [inv_inv] at h

/-- **Two cyclic Steiner systems [GM, Lemma 2.1].**  If the conjugate `τ M₂₃ τ⁻¹` contains the
shift, then `τ` maps the Golay code onto `G₊` or onto `G₋`. -/
theorem map_golay_of_shift {τ : P23} (h : τ⁻¹ * cycShift * τ ∈ M23) :
    golay.map (permRep 𝔽 23 τ) = Gplus ∨ golay.map (permRep 𝔽 23 τ) = Gminus := by
  have h23 : (τ⁻¹ * cycShift * τ) ^ 23 = 1 := by
    rw [conj_inv_conj_pow, cycShift_pow_23, mul_one, inv_mul_cancel]
  have h1 : τ⁻¹ * cycShift * τ ≠ 1 := by
    intro h1
    apply cycShift_ne_one
    have h2 : cycShift = τ * (τ⁻¹ * cycShift * τ) * τ⁻¹ := by group
    rw [h2, h1]
    group
  rcases conj_of_order_23 h h23 h1 with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
  · left
    have e1 : (τ * k⁻¹) * g₂ * (τ * k⁻¹)⁻¹ = alphaP * g₂ * alphaP⁻¹ := by
      rw [alphaP_conj, ← e]
      group
    have hm := mem_of_conj_eq e1
    have hτ : τ = alphaP * (alphaP⁻¹ * (τ * k⁻¹)) * k := by group
    rw [hτ, map_permRep_mul, map_permRep_mul, map_golay_of_mem hk, map_golay_of_mem hm,
      map_alphaP]
  · right
    obtain ⟨u, hu, eu⟩ := g₃_conj_inv
    have e1 : (τ * k⁻¹ * u) * g₂⁻¹ * (τ * k⁻¹ * u)⁻¹ = alphaM * g₂⁻¹ * alphaM⁻¹ := by
      rw [alphaM_conj]
      calc (τ * k⁻¹ * u) * g₂⁻¹ * (τ * k⁻¹ * u)⁻¹ = τ * k⁻¹ * (u * g₂⁻¹ * u⁻¹) * k * τ⁻¹ := by
            group
        _ = τ * k⁻¹ * (k * (τ⁻¹ * cycShift * τ) * k⁻¹) * k * τ⁻¹ := by rw [eu, e]
        _ = cycShift := by group
    have e2 : (τ * k⁻¹ * u) * g₂ * (τ * k⁻¹ * u)⁻¹ = alphaM * g₂ * alphaM⁻¹ := by
      calc (τ * k⁻¹ * u) * g₂ * (τ * k⁻¹ * u)⁻¹
          = ((τ * k⁻¹ * u) * g₂⁻¹ * (τ * k⁻¹ * u)⁻¹)⁻¹ := by group
        _ = (alphaM * g₂⁻¹ * alphaM⁻¹)⁻¹ := by rw [e1]
        _ = alphaM * g₂ * alphaM⁻¹ := by group
    have hm := mem_of_conj_eq e2
    have hτ : τ = alphaM * (alphaM⁻¹ * (τ * k⁻¹ * u)) * u⁻¹ * k := by group
    rw [hτ, map_permRep_mul, map_permRep_mul, map_permRep_mul, map_golay_of_mem hk,
      map_golay_of_mem (M23.inv_mem hu), map_golay_of_mem hm, map_alphaM]

/-- **[GM, Lemma 2.1], for the Steiner systems.**  If the conjugate `τ M₂₃ τ⁻¹` contains the
shift, then its Steiner system `τ(S)` is `S₊` or `S₋`. -/
theorem steiner_of_shift {τ : P23} (h : τ⁻¹ * cycShift * τ ∈ M23) :
    (∀ s, IsHeptad s ↔ IsBlock Gplus (s.image τ)) ∨
      (∀ s, IsHeptad s ↔ IsBlock Gminus (s.image τ)) := by
  rcases map_golay_of_shift h with e | e
  · exact Or.inl (isHeptad_iff_of_map e)
  · exact Or.inr (isHeptad_iff_of_map e)

/-- The same, for a subgroup `H = τ M₂₃ τ⁻¹` of `Sym(ℤ/23)` that contains the shift. -/
theorem steiner_of_shift_mem {τ : P23}
    (h : cycShift ∈ M23.map (MulAut.conj τ).toMonoidHom) :
    (∀ s, IsHeptad s ↔ IsBlock Gplus (s.image τ)) ∨
      (∀ s, IsHeptad s ↔ IsBlock Gminus (s.image τ)) := by
  apply steiner_of_shift
  rw [Subgroup.mem_map_equiv] at h
  simpa using h

/-! ### The sign of an element of order `23` (Definition 2.2) -/

/-- **`σ` has sign `+`** [GM, Definition 2.2]: the labelling of the points by the powers of `σ`
transports `S` to `S₊`.  A labelling is a `τ` with `τ σ⁻¹ τ⁻¹ = shift` (see the convention in
the header). -/
def IsPlus (σ : P23) : Prop :=
  ∃ τ : P23, τ * σ⁻¹ * τ⁻¹ = cycShift ∧ golay.map (permRep 𝔽 23 τ) = Gplus

/-- **`σ` has sign `-`**: the labelling by the powers of `σ` transports `S` to `S₋`. -/
def IsMinus (σ : P23) : Prop :=
  ∃ τ : P23, τ * σ⁻¹ * τ⁻¹ = cycShift ∧ golay.map (permRep 𝔽 23 τ) = Gminus

theorem shift_mem_of_labelling {σ τ : P23} (hσ : σ ∈ M23) (h : τ * σ⁻¹ * τ⁻¹ = cycShift) :
    τ⁻¹ * cycShift * τ ∈ M23 := by
  rw [← h]
  have : τ⁻¹ * (τ * σ⁻¹ * τ⁻¹) * τ = σ⁻¹ := by group
  rw [this]
  exact M23.inv_mem hσ

/-- An element of order `23` of `M₂₃` has a labelling. -/
theorem exists_labelling {σ : P23} (hσ : σ ∈ M23) (h23 : σ ^ 23 = 1) (h1 : σ ≠ 1) :
    ∃ τ : P23, τ * σ⁻¹ * τ⁻¹ = cycShift := by
  rcases conj_of_order_23 hσ h23 h1 with ⟨k, -, e⟩ | ⟨k, -, e⟩
  · refine ⟨alphaM * k, ?_⟩
    rw [← alphaM_conj, ← e]
    group
  · obtain ⟨u, -, eu⟩ := g₃_conj_inv
    refine ⟨alphaP * u⁻¹ * k, ?_⟩
    have e3 : k * σ⁻¹ * k⁻¹ = u * g₂ * u⁻¹ := by
      have h3 : (k * σ * k⁻¹)⁻¹ = (u * g₂⁻¹ * u⁻¹)⁻¹ := by rw [e, eu]
      calc k * σ⁻¹ * k⁻¹ = (k * σ * k⁻¹)⁻¹ := by group
        _ = (u * g₂⁻¹ * u⁻¹)⁻¹ := h3
        _ = u * g₂ * u⁻¹ := by group
    calc alphaP * u⁻¹ * k * σ⁻¹ * (alphaP * u⁻¹ * k)⁻¹
        = alphaP * u⁻¹ * (k * σ⁻¹ * k⁻¹) * u * alphaP⁻¹ := by group
      _ = alphaP * u⁻¹ * (u * g₂ * u⁻¹) * u * alphaP⁻¹ := by rw [e3]
      _ = alphaP * g₂ * alphaP⁻¹ := by group
      _ = cycShift := alphaP_conj

/-- The centralizer of the shift consists of its powers. -/
theorem commute_cycShift {c : P23} (h : c * cycShift = cycShift * c) :
    ∃ k : ℕ, c = cycShift ^ k := by
  have hc : (alphaP⁻¹ * c * alphaP) * g₂ = g₂ * (alphaP⁻¹ * c * alphaP) := by
    calc (alphaP⁻¹ * c * alphaP) * g₂ = alphaP⁻¹ * (c * (alphaP * g₂ * alphaP⁻¹)) * alphaP := by
          group
      _ = alphaP⁻¹ * ((alphaP * g₂ * alphaP⁻¹) * c) * alphaP := by rw [alphaP_conj, h]
      _ = g₂ * (alphaP⁻¹ * c * alphaP) := by group
  obtain ⟨k, hk⟩ := commute_full_cycle (dlog := dlog2) (by rw [code_g₂]; exact dlog2_ok) hc
  refine ⟨k, ?_⟩
  have h2 : c = alphaP * (alphaP⁻¹ * c * alphaP) * alphaP⁻¹ := by group
  rw [h2, hk, ← alphaP_conj, conj_pow]

theorem Gplus_shift_pow (k : ℕ) : ∀ v ∈ Gplus, permRep 𝔽 23 (cycShift ^ k) v ∈ Gplus :=
  pow_stable (fun _ hv => Gplus_shift hv) k

theorem Gminus_shift_pow (k : ℕ) : ∀ v ∈ Gminus, permRep 𝔽 23 (cycShift ^ k) v ∈ Gminus :=
  pow_stable (fun _ hv => Gminus_shift hv) k

/-- The image of `S` under a labelling depends only on `σ`. -/
theorem map_labelling_eq {σ τ τ' : P23} (hσ : σ ∈ M23) (h : τ * σ⁻¹ * τ⁻¹ = cycShift)
    (h' : τ' * σ⁻¹ * τ'⁻¹ = cycShift) :
    golay.map (permRep 𝔽 23 τ') = golay.map (permRep 𝔽 23 τ) := by
  have hc : (τ' * τ⁻¹) * cycShift = cycShift * (τ' * τ⁻¹) := by
    calc (τ' * τ⁻¹) * cycShift = τ' * τ⁻¹ * (τ * σ⁻¹ * τ⁻¹) := by rw [h]
      _ = τ' * σ⁻¹ * τ'⁻¹ * (τ' * τ⁻¹) := by group
      _ = cycShift * (τ' * τ⁻¹) := by rw [h']
  obtain ⟨k, hk⟩ := commute_cycShift hc
  have hτ : τ' = cycShift ^ k * τ := by rw [← hk]; group
  rw [hτ, map_permRep_mul]
  rcases map_golay_of_shift (shift_mem_of_labelling hσ h) with e | e
  · rw [e]
    have h1 : ∀ v ∈ Gplus, permRep 𝔽 23 (cycShift ^ k)⁻¹ v ∈ Gplus := by
      intro v hv
      have h23 : (cycShift ^ k)⁻¹ = cycShift ^ (22 * k) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_add, show k + 22 * k = 23 * k by ring, pow_mul,
          cycShift_pow_23, one_pow]
      rw [h23]
      exact Gplus_shift_pow _ v hv
    exact map_eq_of_maps (Gplus_shift_pow k) h1
  · rw [e]
    have h1 : ∀ v ∈ Gminus, permRep 𝔽 23 (cycShift ^ k)⁻¹ v ∈ Gminus := by
      intro v hv
      have h23 : (cycShift ^ k)⁻¹ = cycShift ^ (22 * k) := by
        rw [inv_eq_iff_mul_eq_one, ← pow_add, show k + 22 * k = 23 * k by ring, pow_mul,
          cycShift_pow_23, one_pow]
      rw [h23]
      exact Gminus_shift_pow _ v hv
    exact map_eq_of_maps (Gminus_shift_pow k) h1

/-- **Every element of order `23` of `M₂₃` has a sign.** -/
theorem isPlus_or_isMinus {σ : P23} (hσ : σ ∈ M23) (h23 : σ ^ 23 = 1) (h1 : σ ≠ 1) :
    IsPlus σ ∨ IsMinus σ := by
  obtain ⟨τ, h⟩ := exists_labelling hσ h23 h1
  rcases map_golay_of_shift (shift_mem_of_labelling hσ h) with e | e
  · exact Or.inl ⟨τ, h, e⟩
  · exact Or.inr ⟨τ, h, e⟩

/-- **The sign is well defined**: no element of `M₂₃` has both signs. -/
theorem not_isPlus_and_isMinus {σ : P23} (hσ : σ ∈ M23) : ¬ (IsPlus σ ∧ IsMinus σ) := by
  rintro ⟨⟨τ, h, e⟩, ⟨τ', h', e'⟩⟩
  have := map_labelling_eq hσ h h'
  rw [e, e'] at this
  exact Gplus_ne_Gminus this.symm

/-- **`g₂` has sign `-`.** -/
theorem isMinus_g₂ : IsMinus g₂ := ⟨alphaM, alphaM_conj, map_alphaM⟩

/-- **`g₃` has sign `+`.** -/
theorem isPlus_g₃ : IsPlus g₃ := by
  obtain ⟨u, hu, eu⟩ := g₃_conj_inv
  refine ⟨alphaP * u⁻¹, ?_, ?_⟩
  · calc alphaP * u⁻¹ * g₃⁻¹ * (alphaP * u⁻¹)⁻¹
        = alphaP * u⁻¹ * (u * g₂⁻¹ * u⁻¹)⁻¹ * u * alphaP⁻¹ := by rw [eu]; group
      _ = alphaP * g₂ * alphaP⁻¹ := by group
      _ = cycShift := alphaP_conj
  · rw [map_permRep_mul, map_golay_of_mem (M23.inv_mem hu), map_alphaP]

/-! ### The sign of a power -/

section Powers

open Fin.NatCast

theorem cycShift_pow_apply (k : ℕ) (i : Fin 23) : (cycShift ^ k) i = i + (k : Fin 23) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, cycShift_apply, Nat.cast_succ, add_assoc]

/-- Every nonzero residue `k` modulo `23` has an inverse `±2ʲ`, with the sign `+` exactly when
`k` is a square. -/
theorem inverse_check : ∀ k : Fin 23, k ≠ 0 → ∃ j < 11,
    ((2 : Fin 23) ^ j * k = 1 ∧ ∃ r : Fin 23, k = r * r) ∨
      (-(2 : Fin 23) ^ j * k = 1 ∧ ¬ ∃ r : Fin 23, k = r * r) := by
  decide

theorem cycMul2_pow_11 : cycMul2 ^ 11 = 1 := by
  rw [← code_inj, code_pow, code_cycMul2, code_one]
  decide +kernel

theorem cycMul2_pow_inv (j : ℕ) : (cycMul2 ^ j)⁻¹ = cycMul2 ^ (10 * j) := by
  rw [inv_eq_iff_mul_eq_one, ← pow_add, show j + 10 * j = 11 * j by ring, pow_mul,
    cycMul2_pow_11, one_pow]

theorem map_Gplus_mul2_pow (j : ℕ) : Gplus.map (permRep 𝔽 23 (cycMul2 ^ j)) = Gplus :=
  map_eq_of_maps (pow_stable (fun _ hv => Gplus_mul2 hv) j)
    (by rw [cycMul2_pow_inv]; exact pow_stable (fun _ hv => Gplus_mul2 hv) _)

theorem map_Gminus_mul2_pow (j : ℕ) : Gminus.map (permRep 𝔽 23 (cycMul2 ^ j)) = Gminus :=
  map_eq_of_maps (pow_stable (fun _ hv => Gminus_mul2 hv) j)
    (by rw [cycMul2_pow_inv]; exact pow_stable (fun _ hv => Gminus_mul2 hv) _)

theorem map_neg_Gminus : Gminus.map (permRep 𝔽 23 cycNeg) = Gplus :=
  map_eq_of_maps (fun _ hv => Gminus_neg hv) (by
    rw [show cycNeg⁻¹ = cycNeg from inv_eq_of_mul_eq_one_right cycNeg_mul_self]
    exact fun _ hv => Gplus_neg hv)

/-- A labelling of `σ` gives one of `σᵏ`: if `μ` sends `i` to `m i` with `m k = 1`, then
`μ τ` labels `σᵏ`. -/
theorem labelling_pow {σ τ μ : P23} {k : ℕ} {m : Fin 23} (h : τ * σ⁻¹ * τ⁻¹ = cycShift)
    (hμ : ∀ i, μ i = m * i) (hm : m * (k : Fin 23) = 1) :
    (μ * τ) * (σ ^ k)⁻¹ * (μ * τ)⁻¹ = cycShift := by
  have e1 : τ * (σ ^ k)⁻¹ * τ⁻¹ = cycShift ^ k := by
    rw [← h, ← inv_pow, conj_pow]
  have e2 : μ * cycShift ^ k = cycShift * μ := by
    apply Equiv.ext
    intro i
    simp only [Equiv.Perm.mul_apply, cycShift_pow_apply, cycShift_apply, hμ]
    rw [mul_add, hm]
  calc (μ * τ) * (σ ^ k)⁻¹ * (μ * τ)⁻¹ = μ * (τ * (σ ^ k)⁻¹ * τ⁻¹) * μ⁻¹ := by group
    _ = μ * cycShift ^ k * μ⁻¹ := by rw [e1]
    _ = cycShift := by rw [e2]; group

/-- **The sign of a power [GM, Section 2.1]**: for `k` prime to `23`, `σᵏ` has the sign of `σ`
when `k` is a square modulo `23`, and the other sign when it is not.  That is, the sign of `σᵏ`
is the Legendre symbol `(k/23)` times the sign of `σ`. -/
theorem sign_pow {σ : P23} {k : ℕ} (hk : (k : Fin 23) ≠ 0) :
    ((∃ r : Fin 23, (k : Fin 23) = r * r) → (IsPlus σ → IsPlus (σ ^ k)) ∧
        (IsMinus σ → IsMinus (σ ^ k))) ∧
      ((¬ ∃ r : Fin 23, (k : Fin 23) = r * r) → (IsPlus σ → IsMinus (σ ^ k)) ∧
        (IsMinus σ → IsPlus (σ ^ k))) := by
  obtain ⟨j, -, hj⟩ := inverse_check (k : Fin 23) hk
  rcases hj with ⟨hm, hsq⟩ | ⟨hm, hsq⟩
  · have hμ : ∀ i, (cycMul2 ^ j) i = 2 ^ j * i := cycMul2_pow_apply j
    refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd hsq h⟩
    · rintro ⟨τ, h, e⟩
      exact ⟨cycMul2 ^ j * τ, labelling_pow h hμ hm,
        by rw [map_permRep_mul, e, map_Gplus_mul2_pow]⟩
    · rintro ⟨τ, h, e⟩
      exact ⟨cycMul2 ^ j * τ, labelling_pow h hμ hm,
        by rw [map_permRep_mul, e, map_Gminus_mul2_pow]⟩
  · have hμ : ∀ i, (cycNeg * cycMul2 ^ j) i = -(2 : Fin 23) ^ j * i := by
      intro i
      rw [Equiv.Perm.mul_apply, cycMul2_pow_apply, cycNeg_apply, neg_mul]
    refine ⟨fun h => absurd h hsq, fun _ => ⟨?_, ?_⟩⟩
    · rintro ⟨τ, h, e⟩
      exact ⟨cycNeg * cycMul2 ^ j * τ, labelling_pow h hμ hm,
        by rw [map_permRep_mul, e, map_permRep_mul, map_Gplus_mul2_pow, map_neg_Gplus]⟩
    · rintro ⟨τ, h, e⟩
      exact ⟨cycNeg * cycMul2 ^ j * τ, labelling_pow h hμ hm,
        by rw [map_permRep_mul, e, map_permRep_mul, map_Gminus_mul2_pow, map_neg_Gminus]⟩

/-- **The sign of a power, as an equivalence**: for `σ` of sign `+` and `k` prime to `23`,
`σᵏ` has sign `+` exactly when `k` is a square modulo `23`. -/
theorem isPlus_pow_iff {σ : P23} (hσ : σ ∈ M23) (hp : IsPlus σ) {k : ℕ} (hk : (k : Fin 23) ≠ 0) :
    IsPlus (σ ^ k) ↔ ∃ r : Fin 23, (k : Fin 23) = r * r := by
  constructor
  · intro h
    by_contra hsq
    exact not_isPlus_and_isMinus (pow_mem hσ k) ⟨h, ((sign_pow hk).2 hsq).1 hp⟩
  · intro hsq
    exact ((sign_pow hk).1 hsq).1 hp

end Powers

end Mathieu
