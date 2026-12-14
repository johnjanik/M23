/-
The Golay code of `M₂₃`.

The fixed points of the involution `g₁` form a heptad.  The Golay code `G` is the span in
`𝔽₂^23` of the indicator vectors of its images under `M₂₃`; it is stable under `M₂₃` by
definition.  This file proves [GM, Section 2.3]:

* `G` has `4096` elements, so dimension `12`, and minimum weight `7`;
* the orthogonal of `G` is its even part `G ∩ P0`, so `G = G^⊥ ⊕ ⟨𝟙⟩`;
* `G` is perfect: every vector is at distance at most `3` from exactly one codeword,
  because `2¹² (1 + 23 + 253 + 1771) = 2²³`.

The finite checks are on bit masks (`M23.Kit.Bits`): a basis of `G` is given by the images
of the heptad under the first twelve powers of `g₂`.
-/
import Batteries.Data.Nat.Bitwise.Lemmas
import M23.Passport
import M23.Kit.Bits
import M23.Data.Golay

namespace Mathieu

open M23.Kit M23.Data PermModule PerfectCode Module

local notation "𝔽" => ZMod 2

/-- The indicator vector of the fixed points of `g₁`. -/
def heptad₀ : Fin 23 → 𝔽 := fun i => if g₁ i = i then 1 else 0

/-- The binary Golay code: the span of the images of the heptad `Fix(g₁)` under `M₂₃`. -/
def golay : Submodule 𝔽 (Fin 23 → 𝔽) :=
  Submodule.span 𝔽 {v | ∃ σ ∈ M23, v = permRep 𝔽 23 σ heptad₀}

/-- `M₂₃` preserves the Golay code. -/
theorem golay_stable : ∀ σ ∈ M23, golay ≤ golay.comap (permRep 𝔽 23 σ) := by
  intro σ hσ
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨τ, hτ, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, ← Parabolic.map_mul_apply]
  exact Submodule.subset_span ⟨σ * τ, mul_mem hσ hτ, rfl⟩

/-! ### A basis -/

theorem heptad_check : ∀ i < 23, (ap c1 i = i ↔ Nat.testBit heptadMask i = true) := by
  decide +kernel

theorem heptad₀_eq : heptad₀ = vec 23 heptadMask := by
  funext i
  have h := heptad_check i i.isLt
  have h1 : ap c1 i = g₁ i := by
    rw [← code_g₁]
    exact ap_code_fin g₁ i
  rw [h1, ← Fin.ext_iff] at h
  simp only [heptad₀, vec, h]

theorem basis_check :
    golayBasis = (List.range 12).map (fun j => actMask (powCode c2inv j) heptadMask) := by
  decide +kernel

theorem basis_mem {b : ℕ} (hb : b ∈ golayBasis) : vec 23 b ∈ golay := by
  rw [basis_check, List.mem_map] at hb
  obtain ⟨j, -, rfl⟩ := hb
  have h : vec 23 (actMask (powCode c2inv j) heptadMask) = permRep 𝔽 23 (g₂ ^ j) heptad₀ := by
    rw [heptad₀_eq, permRep_vec, ← inv_pow, code_pow, code_g₂_inv]
  rw [h]
  exact Submodule.subset_span ⟨g₂ ^ j, pow_mem g₂_mem j, rfl⟩

theorem stab_check₁ :
    golayStab1.map Prod.fst = golayBasis ∧
      golayStab1.all (fun p => Nat.beq (actMask c1inv p.1) (comb golayBasis p.2)) = true := by
  decide +kernel

theorem stab_check₂ :
    golayStab2.map Prod.fst = golayBasis ∧
      golayStab2.all (fun p => Nat.beq (actMask c2inv p.1) (comb golayBasis p.2)) = true := by
  decide +kernel

theorem spanL_stable {σ : P23} {stab : List (ℕ × ℕ)} (h1 : stab.map Prod.fst = golayBasis)
    (h2 : stab.all (fun p => Nat.beq (actMask (code σ⁻¹) p.1) (comb golayBasis p.2)) = true) :
    spanL 23 golayBasis ≤ (spanL 23 golayBasis).comap (permRep 𝔽 23 σ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b, hb, rfl⟩
  rw [← h1, List.mem_map] at hb
  obtain ⟨p, hp, rfl⟩ := hb
  have := List.all_eq_true.mp h2 p hp
  rw [nat_beq_iff] at this
  rw [SetLike.mem_coe, Submodule.mem_comap, permRep_vec, this]
  exact vec_comb_mem 23 golayBasis p.2

theorem spanL_stable_M23 {σ : P23} (hσ : σ ∈ M23) :
    spanL 23 golayBasis ≤ (spanL 23 golayBasis).comap (permRep 𝔽 23 σ) := by
  let N : Submonoid P23 :=
    { carrier := {σ | spanL 23 golayBasis ≤ (spanL 23 golayBasis).comap (permRep 𝔽 23 σ)}
      one_mem' := by
        intro v hv
        simpa using hv
      mul_mem' := by
        intro a b ha hb v hv
        rw [Submodule.mem_comap, Parabolic.map_mul_apply]
        exact ha (hb hv) }
  have hN : Submonoid.closure {g₁, g₂} ≤ N := by
    rw [Submonoid.closure_le]
    rintro s (rfl | rfl)
    · exact spanL_stable stab_check₁.1 (by rw [code_g₁_inv]; exact stab_check₁.2)
    · exact spanL_stable stab_check₂.1 (by rw [code_g₂_inv]; exact stab_check₂.2)
  have : σ ∈ Submonoid.closure {g₁, g₂} := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]
    exact hσ
  exact hN this

/-- The Golay code is spanned by twelve heptads. -/
theorem golay_eq : golay = spanL 23 golayBasis := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨σ, hσ, rfl⟩
    refine spanL_stable_M23 hσ ?_
    rw [heptad₀_eq]
    exact vec_mem_spanL (by decide)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    exact basis_mem hb

/-! ### Weights -/

theorem weight_check :
    (List.range 4096).all
      (fun x => Nat.beq x 0 || Nat.ble 7 (popc (comb golayBasis x) 23)) = true := by
  decide +kernel

theorem weight_spec {x : ℕ} (hx : x < 4096) : x = 0 ∨ 7 ≤ popc (comb golayBasis x) 23 := by
  have := all_range weight_check hx
  simpa [Nat.ble_eq] using this

theorem exists_code {c : Fin 23 → 𝔽} (hc : c ∈ golay) :
    ∃ x < 4096, c = vec 23 (comb golayBasis x) := by
  rw [golay_eq] at hc
  exact exists_comb 23 golayBasis hc

/-- The minimum weight of the Golay code is at least `7`. -/
theorem min_weight {c : Fin 23 → 𝔽} (hc : c ∈ golay) (h0 : c ≠ 0) : 7 ≤ hammingNorm c := by
  obtain ⟨x, hx, rfl⟩ := exists_code hc
  rw [hammingNorm_vec]
  rcases weight_spec hx with rfl | h
  · exact absurd (by rw [comb_zero, vec_zero]) h0
  · exact h

/-- The Golay code has `2¹²` elements. -/
theorem card_golay : Nat.card golay = 4096 := by
  let f : Fin 4096 → golay := fun x =>
    ⟨vec 23 (comb golayBasis x), by rw [golay_eq]; exact vec_comb_mem _ _ _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h1 : vec 23 (comb golayBasis x) = vec 23 (comb golayBasis y) :=
        congrArg Subtype.val hxy
      have h2 : vec 23 (comb golayBasis ((x : ℕ) ^^^ (y : ℕ))) = 0 := by
        rw [comb_xor, vec_xor, h1]
        funext i
        exact CharTwo.add_self_eq_zero _
      have h3 : popc (comb golayBasis ((x : ℕ) ^^^ (y : ℕ))) 23 = 0 := by
        rw [← hammingNorm_vec, h2, hammingNorm_zero]
      have h4 : (x : ℕ) ^^^ (y : ℕ) < 4096 := Nat.xor_lt_two_pow (n := 12) x.isLt y.isLt
      rcases weight_spec h4 with h | h
      · exact Fin.ext (Nat.xor_eq_zero_iff.mp h)
      · omega
    · rintro ⟨c, hc⟩
      obtain ⟨x, hx, rfl⟩ := exists_code hc
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_fin]

/-- The Golay code has dimension `12`. -/
theorem finrank_golay : finrank 𝔽 golay = 12 := by
  have h := Module.natCard_eq_pow_finrank (K := 𝔽) (V := golay)
  rw [card_golay, Nat.card_zmod] at h
  exact Nat.pow_right_injective (le_refl 2) (h.symm.trans (by norm_num : (4096 : ℕ) = 2 ^ 12))

/-! ### Duality -/

theorem ones_check : comb golayBasis golayOnes = 2 ^ 23 - 1 := by decide +kernel

/-- The vector of all ones is in the Golay code. -/
theorem one_mem_golay : one 𝔽 23 ∈ golay := by
  rw [golay_eq, ← vec_full, ← ones_check]
  exact vec_comb_mem _ _ _

theorem gram_check :
    golayBasis.all (fun b => golayBasis.all fun b' =>
      Nat.beq (popc (Nat.land b b') 23 % 2) ((popc b 23 % 2) * (popc b' 23 % 2))) = true := by
  decide +kernel

/-- On the Golay code, `u · v = (u · 𝟙)(v · 𝟙)`. -/
theorem dot_golay {u v : Fin 23 → 𝔽} (hu : u ∈ golay) (hv : v ∈ golay) :
    dot 𝔽 23 u v = dot 𝔽 23 (one 𝔽 23) u * dot 𝔽 23 (one 𝔽 23) v := by
  rw [golay_eq] at hu hv
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨b, hb, rfl⟩ := hu
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b', hb', rfl⟩ := hv
      have h := List.all_eq_true.mp (List.all_eq_true.mp gram_check b hb) b' hb'
      rw [nat_beq_iff] at h
      have h' : popc (b &&& b') 23 % 2 = (popc b 23 % 2) * (popc b' 23 % 2) := h
      rw [dot_vec, dot_one_vec, dot_one_vec, ← ZMod.natCast_mod (popc (b &&& b') 23) 2, h',
        Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod]
    | zero => simp
    | add v w _ _ hv hw => rw [map_add, map_add, hv, hw, mul_add]
    | smul c v _ hv => rw [map_smul, map_smul, hv, smul_eq_mul, smul_eq_mul, mul_left_comm]
  | zero => simp
  | add u w _ _ hu hw => rw [map_add, LinearMap.add_apply, map_add, hu, hw, add_mul]
  | smul c u _ hu =>
    rw [map_smul, LinearMap.smul_apply, map_smul, hu, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- **`G^⊥ = G ∩ P0`** [GM, (1)]. -/
theorem golay_orth : (dot 𝔽 23).orthogonal golay = golay ⊓ P0 𝔽 23 := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro u hu c hc
    show dot 𝔽 23 c u = 0
    rw [dot_golay hc hu.1, show dot 𝔽 23 (one 𝔽 23) u = 0 from hu.2, mul_zero]
  · have h1 := LinearMap.BilinForm.finrank_orthogonal (dot_nondegenerate (k := 𝔽) (n := 23))
      golay
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq golay (P0 𝔽 23)
    have h3 := Submodule.finrank_le (golay ⊔ P0 𝔽 23)
    have h4 := finrank_P0 (k := 𝔽) (n := 23) (by decide)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1 h3
    rw [finrank_golay] at h1 h2
    omega

/-! ### Perfectness -/

/-- The number of vectors of weight at most `e` in `𝔽₂^n`. -/
theorem card_ball (n e : ℕ) :
    Nat.card {u : Fin n → 𝔽 // hammingNorm u ≤ e} = ∑ k ∈ Finset.range (e + 1), n.choose k := by
  classical
  let supp : (Fin n → 𝔽) ≃ Finset (Fin n) :=
    { toFun := fun u => Finset.univ.filter fun i => u i ≠ 0
      invFun := fun s i => if i ∈ s then 1 else 0
      left_inv := fun u => funext fun i => by
        have h01 : ∀ a : 𝔽, a ≠ 0 → a = 1 := by decide
        by_cases h : u i = 0
        · simp [h]
        · simp [h01 _ h]
      right_inv := fun s => by
        ext i
        simp }
  have e1 : {u : Fin n → 𝔽 // hammingNorm u ≤ e} ≃ {s : Finset (Fin n) // s.card ≤ e} :=
    supp.subtypeEquiv fun u => Iff.rfl
  rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have e2 : (Finset.univ.filter fun s : Finset (Fin n) => s.card ≤ e) =
      (Finset.range (e + 1)).biUnion fun k => Finset.powersetCard k Finset.univ := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [e2, Finset.card_biUnion]
  · simp [Finset.card_powersetCard]
  · intro i _ j _ hij
    exact Finset.pairwise_disjoint_powersetCard _ hij

/-- **The Golay code is perfect** [GM, Section 2.3]: it has odd length, its orthogonal is
its even part, and every vector has exactly one codeword at distance at most `3`. -/
theorem golay_perfect : IsPerfect golay 3 where
  odd := by decide
  radius := by norm_num
  orth := golay_orth
  leader := by
    let φ : {u : Fin 23 → 𝔽 // hammingNorm u ≤ 3} × golay → (Fin 23 → 𝔽) :=
      fun p => p.1.1 + p.2.1
    have hinj : Function.Injective φ := by
      rintro ⟨⟨u, hu⟩, ⟨c, hc⟩⟩ ⟨⟨u', hu'⟩, ⟨c', hc'⟩⟩ h
      have h' : u + c = u' + c' := h
      have h1 : u - u' = c' - c := by
        rw [sub_eq_sub_iff_add_eq_add, h', add_comm]
      have h2 : u - u' ∈ golay := by
        rw [h1]
        exact golay.sub_mem hc' hc
      have h3 : u - u' = 0 := by
        by_contra hne
        have := min_weight h2 hne
        have := hammingNorm_sub_le u u'
        omega
      have h4 : u = u' := sub_eq_zero.mp h3
      subst h4
      have h5 : c = c' := add_left_cancel h'
      subst h5
      rfl
    have hcard : Nat.card ({u : Fin 23 → 𝔽 // hammingNorm u ≤ 3} × golay) =
        Nat.card (Fin 23 → 𝔽) := by
      rw [Nat.card_prod, card_ball, card_golay, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
      decide
    have hbij := (Nat.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩
    intro v
    obtain ⟨⟨⟨u, hu⟩, ⟨c, hc⟩⟩, h⟩ := hbij.2 v
    have h' : u + c = v := h
    have hvu : v - u = c := by
      rw [← h']
      abel
    refine ⟨u, ⟨hu, by rw [hvu]; exact hc⟩, ?_⟩
    rintro u' ⟨hu', hc'⟩
    have := @hinj (⟨⟨u', hu'⟩, ⟨v - u', hc'⟩⟩) (⟨⟨u, hu⟩, ⟨c, hc⟩⟩) (by
      show u' + (v - u') = u + c
      rw [h']
      abel)
    exact congrArg (fun p => p.1.1) this

end Mathieu
