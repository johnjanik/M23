/-
The Steiner system `S(4, 7, 23)` of `M₂₃` [GM, Section 2.1].

The heptads are the images of `Fix(g₁)` under `M₂₃`.  This file proves:

* a set of points is a heptad exactly when it has `7` elements and its indicator vector
  lies in the Golay code (`isHeptad_iff`): `M₂₃` is transitive on the words of weight `7`;
* there are `253` heptads (`ncard_heptads`);
* two distinct heptads have at most `3` points in common (`heptad_inter`);
* every set of `4` points lies in exactly one heptad (`steiner`).

The last two statements are deduced from the Golay code and need no enumeration of
`4`-subsets: the sum of two heptads is a code word, so it has weight at least `7`; and since
the code is perfect, a vector of weight `4` is at distance `3` from a code word, which is
then a heptad containing its support.
-/
import M23.Golay
import M23.Data.Steiner

namespace Mathieu

open M23.Kit M23.Data PermModule PerfectCode

local notation "𝔽" => ZMod 2

/-! ### Sets of points and vectors -/

/-- The indicator vector of a set of points. -/
def ind (s : Finset (Fin 23)) : Fin 23 → 𝔽 := fun i => if i ∈ s then 1 else 0

/-- The support of a vector. -/
def supp (v : Fin 23 → 𝔽) : Finset (Fin 23) := Finset.univ.filter fun i => v i ≠ 0

theorem ind_ne_zero {s : Finset (Fin 23)} {i : Fin 23} : ind s i ≠ 0 ↔ i ∈ s := by
  unfold ind
  split <;> simp_all

theorem supp_ind (s : Finset (Fin 23)) : supp (ind s) = s := by
  ext i
  simp [supp, ind_ne_zero]

theorem ind_supp (v : Fin 23 → 𝔽) : ind (supp v) = v := by
  funext i
  have key : ∀ a : 𝔽, (if a ≠ 0 then (1 : 𝔽) else 0) = a := by decide
  simpa [ind, supp] using key (v i)

theorem ind_injective : Function.Injective ind :=
  Function.LeftInverse.injective supp_ind

theorem hammingNorm_ind (s : Finset (Fin 23)) : hammingNorm (ind s) = s.card :=
  congrArg Finset.card (supp_ind s)

theorem card_supp (v : Fin 23 → 𝔽) : (supp v).card = hammingNorm v := rfl

theorem permRep_ind (σ : P23) (s : Finset (Fin 23)) :
    permRep 𝔽 23 σ (ind s) = ind (s.image σ) := by
  funext i
  have h : σ⁻¹ i ∈ s ↔ i ∈ s.image σ := by
    rw [Finset.mem_image]
    constructor
    · intro h
      exact ⟨σ⁻¹ i, h, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      simpa using hj
  simp only [permRep_apply, ind, h]

theorem card_common (s t : Finset (Fin 23)) :
    (Finset.univ.filter fun i => ind s i ≠ 0 ∧ ind t i ≠ 0).card = (s ∩ t).card := by
  congr 1
  ext i
  simp [ind_ne_zero]

theorem add_eq_zero_iff_eq (u v : Fin 23 → 𝔽) : u + v = 0 ↔ u = v := by
  rw [← ZModModule.sub_eq_add, sub_eq_zero]

/-! ### Heptads -/

/-- The fixed points of `g₁`. -/
def fix₁ : Finset (Fin 23) := Finset.univ.filter fun i => g₁ i = i

theorem ind_fix₁ : ind fix₁ = heptad₀ := by
  funext i
  simp [ind, fix₁, heptad₀]

/-- The heptads: the images of `Fix(g₁)` under `M₂₃`. -/
def IsHeptad (s : Finset (Fin 23)) : Prop := ∃ σ ∈ M23, s = fix₁.image σ

theorem isHeptad_fix₁ : IsHeptad fix₁ := ⟨1, M23.one_mem, by simp⟩

/-- `M₂₃` permutes the heptads. -/
theorem IsHeptad.image {s : Finset (Fin 23)} (h : IsHeptad s) {σ : P23} (hσ : σ ∈ M23) :
    IsHeptad (s.image σ) := by
  obtain ⟨τ, hτ, rfl⟩ := h
  refine ⟨σ * τ, M23.mul_mem hσ hτ, ?_⟩
  rw [Finset.image_image]
  rfl

/-! ### The words of weight `7` -/

theorem heptad_weight : popc heptadMask 23 = 7 := by decide +kernel

theorem reps_check :
    heptadReps.all (fun e => isInvPair e.1 e.2 && sift chain e.1) = true := by
  decide +kernel

theorem list_check :
    heptadList = heptadReps.flatMap (fun e => shifts c2inv 23 (actMask e.2 heptadMask)) := by
  decide +kernel

theorem seven_check :
    (List.range 4096).all (fun x =>
      !(Nat.beq (popc (comb golayBasis x) 23) 7) ||
        memNat (comb golayBasis x) heptadList) = true := by
  decide +kernel

theorem count_check :
    ((List.range 4096).filter fun x => Nat.beq (popc (comb golayBasis x) 23) 7).length =
      253 := by
  decide +kernel

/-- **Transitivity on the words of weight `7`.**  Every word of weight `7` of the Golay
code is the image of the heptad `Fix(g₁)` under an element of `M₂₃`. -/
theorem weight7_orbit {c : Fin 23 → 𝔽} (hc : c ∈ golay) (h7 : hammingNorm c = 7) :
    ∃ σ ∈ M23, c = permRep 𝔽 23 σ heptad₀ := by
  obtain ⟨x, hx, rfl⟩ := exists_code hc
  rw [hammingNorm_vec] at h7
  have h1 := all_range seven_check hx
  rw [h7] at h1
  simp only [Nat.beq_refl, Bool.not_true, Bool.false_or, memNat_iff] at h1
  rw [list_check, List.mem_flatMap] at h1
  obtain ⟨e, he, hmem⟩ := h1
  have h2 := List.all_eq_true.mp reps_check e he
  simp only [Bool.and_eq_true] at h2
  obtain ⟨hinv, hsift⟩ := h2
  have hw : ofPair e.1 e.2 hinv ∈ M23 := by
    rw [mem_M23_iff, code_ofPair]
    exact hsift
  have hmem' : comb golayBasis x ∈
      shifts (code g₂⁻¹) 23 (actMask (code (ofPair e.1 e.2 hinv)⁻¹) heptadMask) := by
    rw [code_g₂_inv, code_ofPair_inv]
    exact hmem
  obtain ⟨j, -, hj⟩ := mem_shifts 23 _ _ hmem'
  refine ⟨g₂ ^ j * ofPair e.1 e.2 hinv, M23.mul_mem (pow_mem g₂_mem j) hw, ?_⟩
  rw [hj, ← permRep_vec, heptad₀_eq, Parabolic.map_mul_apply]

theorem hammingNorm_heptad₀ : hammingNorm heptad₀ = 7 := by
  rw [heptad₀_eq, hammingNorm_vec, heptad_weight]

/-- **Heptads are the words of weight `7`**: a set of points is a heptad exactly when it
has `7` elements and its indicator vector lies in the Golay code. -/
theorem isHeptad_iff (s : Finset (Fin 23)) : IsHeptad s ↔ ind s ∈ golay ∧ s.card = 7 := by
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [← permRep_ind, ← hammingNorm_ind, ← permRep_ind, hammingNorm_permRep, ind_fix₁]
    exact ⟨Submodule.subset_span ⟨σ, hσ, rfl⟩, hammingNorm_heptad₀⟩
  · rintro ⟨hc, h7⟩
    rw [← hammingNorm_ind] at h7
    obtain ⟨σ, hσ, e⟩ := weight7_orbit hc h7
    refine ⟨σ, hσ, ind_injective ?_⟩
    rw [e, ← ind_fix₁, permRep_ind]

theorem IsHeptad.card {s : Finset (Fin 23)} (h : IsHeptad s) : s.card = 7 :=
  ((isHeptad_iff s).mp h).2

theorem IsHeptad.mem_golay {s : Finset (Fin 23)} (h : IsHeptad s) : ind s ∈ golay :=
  ((isHeptad_iff s).mp h).1

/-! ### The Steiner property -/

/-- Two distinct heptads have at most `3` points in common. -/
theorem heptad_inter {s t : Finset (Fin 23)} (hs : IsHeptad s) (ht : IsHeptad t)
    (hne : s ≠ t) : (s ∩ t).card ≤ 3 := by
  have h1 : ind s + ind t ∈ golay := golay.add_mem hs.mem_golay ht.mem_golay
  have h2 : ind s + ind t ≠ 0 := fun h =>
    hne (ind_injective ((add_eq_zero_iff_eq _ _).mp h))
  have h3 := min_weight h1 h2
  have h4 := hammingNorm_add (ind s) (ind t)
  rw [card_common, hammingNorm_ind, hammingNorm_ind, hs.card, ht.card] at h4
  omega

/-- **The Steiner system `S(4, 7, 23)`**: every set of four points lies in exactly one
heptad. -/
theorem steiner (s : Finset (Fin 23)) (hs : s.card = 4) : ∃! h, IsHeptad h ∧ s ⊆ h := by
  -- the code word nearest to the indicator vector of `s`
  obtain ⟨u, ⟨hu, hc⟩, -⟩ := golay_perfect.leader (ind s)
  rw [ZModModule.sub_eq_add] at hc
  have hne : ind s + u ≠ 0 := by
    intro h
    have e := (add_eq_zero_iff_eq _ _).mp h
    rw [← e, hammingNorm_ind, hs] at hu
    omega
  have h7 := min_weight hc hne
  have hadd := hammingNorm_add (ind s) u
  rw [hammingNorm_ind, hs] at hadd
  have hcard : hammingNorm (ind s + u) = 7 := by omega
  have hdisj : (Finset.univ.filter fun i => ind s i ≠ 0 ∧ u i ≠ 0).card = 0 := by omega
  have hh : IsHeptad (supp (ind s + u)) := by
    rw [isHeptad_iff, ind_supp, card_supp]
    exact ⟨hc, hcard⟩
  have hsub : s ⊆ supp (ind s + u) := by
    intro i hi
    have hui : u i = 0 := by
      by_contra hui
      have : i ∈ Finset.univ.filter fun i => ind s i ≠ 0 ∧ u i ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, ind_ne_zero.mpr hi, hui⟩
      rw [Finset.card_eq_zero.mp hdisj] at this
      simp at this
    have : (ind s + u) i ≠ 0 := by
      rw [Pi.add_apply, hui, add_zero]
      exact ind_ne_zero.mpr hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, this⟩
  refine ⟨supp (ind s + u), ⟨hh, hsub⟩, ?_⟩
  rintro h' ⟨hh', hsub'⟩
  by_contra hne'
  have h3 := heptad_inter hh' hh hne'
  have h4 : s.card ≤ (h' ∩ supp (ind s + u)).card :=
    Finset.card_le_card (Finset.subset_inter hsub' hsub)
  omega

/-! ### The number of heptads -/

theorem comb_injOn {x y : ℕ} (hx : x < 4096) (hy : y < 4096)
    (h : vec 23 (comb golayBasis x) = vec 23 (comb golayBasis y)) : x = y := by
  have h2 : vec 23 (comb golayBasis (x ^^^ y)) = 0 := by
    rw [comb_xor, vec_xor, h]
    funext i
    exact CharTwo.add_self_eq_zero _
  have h3 : popc (comb golayBasis (x ^^^ y)) 23 = 0 := by
    rw [← hammingNorm_vec, h2, hammingNorm_zero]
  have h4 : x ^^^ y < 4096 := Nat.xor_lt_two_pow (n := 12) hx hy
  rcases weight_spec h4 with h | h
  · exact Nat.xor_eq_zero_iff.mp h
  · omega

/-- **There are `253` heptads.** -/
theorem ncard_heptads : {s : Finset (Fin 23) | IsHeptad s}.ncard = 253 := by
  let f : ℕ → Finset (Fin 23) := fun x => supp (vec 23 (comb golayBasis x))
  let L := (List.range 4096).filter fun x => Nat.beq (popc (comb golayBasis x) 23) 7
  have hL : ∀ x, x ∈ L ↔ x < 4096 ∧ popc (comb golayBasis x) 23 = 7 := by
    intro x
    simp [L]
  have himg : {s : Finset (Fin 23) | IsHeptad s} = f '' {x | x ∈ L} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hs
      obtain ⟨x, hx, e⟩ := exists_code hs.mem_golay
      refine ⟨x, (hL x).mpr ⟨hx, ?_⟩, ?_⟩
      · rw [← hammingNorm_vec, ← e, hammingNorm_ind, hs.card]
      · show supp (vec 23 (comb golayBasis x)) = s
        rw [← e, supp_ind]
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨-, h7⟩ := (hL x).mp hx
      rw [isHeptad_iff]
      refine ⟨?_, ?_⟩
      · show ind (supp (vec 23 (comb golayBasis x))) ∈ golay
        rw [ind_supp, golay_eq]
        exact vec_comb_mem _ _ _
      · show (supp (vec 23 (comb golayBasis x))).card = 7
        rw [card_supp, hammingNorm_vec, h7]
  have hinj : Set.InjOn f {x | x ∈ L} := by
    intro x hx y hy hxy
    have e : vec 23 (comb golayBasis x) = vec 23 (comb golayBasis y) := by
      have := congrArg ind hxy
      simpa only [f, ind_supp] using this
    exact comb_injOn ((hL x).mp hx).1 ((hL y).mp hy).1 e
  have hnodup : L.Nodup := List.Nodup.filter _ List.nodup_range
  rw [himg, hinj.ncard_image, ← List.coe_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hnodup]
  exact count_check

end Mathieu
