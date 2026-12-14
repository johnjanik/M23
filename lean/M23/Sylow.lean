/-
One class of involutions [GM, Section 2.2].

* `involution_conj`: every involution of `M₂₃` is conjugate in `M₂₃` to `g₁`;
* `mem_classTree_iff`, `ncard_C2A`: the class `2A` of `g₁` has `3795` elements;
* `card_centralizer_G₁`: the centralizer of `g₁` in `M₂₃` has order `2688`.

The proof of the first statement uses Sylow's theorem from Mathlib.  A subgroup `Syl` of
`M₂₃` of order `128 = 2⁷` is given by a stabilizer chain, which the kernel checks; its
index `79695` is odd, so every involution of `M₂₃` is conjugate to an element of `Syl`.
The kernel lists the `128` elements of `Syl`, and for each of the `35` involutions among
them it checks an explicit element of `M₂₃` conjugating `g₁` to it.

For the count, the `3795` permutations of the list `classTree` are involutions of `M₂₃`
(kernel), so they are conjugates of `g₁`; the converse is in `M23.Passport`.
-/
import Mathlib.GroupTheory.Sylow
import M23.Passport
import M23.Data.Sylow

namespace Mathieu

open M23.Kit M23.Data

/-! ### Sylow's theorem in the form used here -/

/-- Let `P ≤ G` be subgroups with `|P| = pⁿ` and `|G| = pⁿ m`, `p` not dividing `m`.
Then every element of `G` whose order is a power of `p` is conjugate in `G` to an element
of `P`. -/
theorem exists_conj_mem_of_card {Γ : Type*} [Group Γ] {G P : Subgroup Γ} [Finite G]
    (hle : P ≤ G) {p n m : ℕ} [Fact p.Prime] (hP : Nat.card P = p ^ n)
    (hG : Nat.card G = p ^ n * m) (hm : ¬p ∣ m) {x : Γ} (hx : x ∈ G) {k : ℕ}
    (hxk : x ^ p ^ k = 1) : ∃ h ∈ G, h * x * h⁻¹ ∈ P := by
  have hcard : Nat.card (P.subgroupOf G) = p ^ n := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, hP]
  have hidx : (P.subgroupOf G).index = m := by
    have h1 := (P.subgroupOf G).card_mul_index
    rw [hcard, hG] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos n) h1
  let S : Sylow p G := (IsPGroup.of_card hcard).toSylow (by rw [hidx]; exact hm)
  have hz : IsPGroup p (Subgroup.zpowers (⟨x, hx⟩ : G)) := by
    rintro ⟨y, hy⟩
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
    simp only [Subgroup.coe_pow, Subgroup.coe_zpow, Subgroup.coe_one]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxk, one_zpow]
  obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q S
  have hxQ : (⟨x, hx⟩ : G) ∈ (Q : Subgroup G) := hQ (Subgroup.mem_zpowers _)
  have h2 : g * ⟨x, hx⟩ * g⁻¹ ∈ ((g • Q : Sylow p G) : Subgroup G) := by
    rw [Sylow.coe_subgroup_smul]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ hxQ
  rw [hg] at h2
  exact ⟨g, g.2, Subgroup.mem_subgroupOf.mp h2⟩

/-! ### A Sylow 2-subgroup -/

/-- A subgroup of `M₂₃` of order `128`, contained in the centralizer of `g₁`. -/
def Syl : Subgroup P23 := Subgroup.closure (genSet sylChain)

theorem sylChain_wf : wf sylChain = true := by decide +kernel

theorem sylChain_gens :
    (gens sylChain).all (fun e => isInvPair e.1 e.2 && sift chain e.1) = true := by
  decide +kernel

theorem sylChain_sizes : (sylChain.map Level.size).prod = 128 := by decide +kernel

/-- A pair of codes that passes the tests is the pair of an element of `M₂₃`. -/
theorem valid_of_sift {e : Pair} (h : (isInvPair e.1 e.2 && sift chain e.1) = true) :
    Valid M23 e := by
  simp only [Bool.and_eq_true] at h
  exact ⟨ofPair e.1 e.2 h.1, by rw [mem_M23_iff, code_ofPair]; exact h.2,
    isPairOf_ofPair _ _ _⟩

theorem sylChain_valid : ∀ e ∈ gens sylChain, Valid M23 e := fun e he =>
  valid_of_sift (List.all_eq_true.mp sylChain_gens e he)

theorem Syl_le : Syl ≤ M23 := by
  rw [Syl, Subgroup.closure_le]
  intro σ hσ
  obtain ⟨υ, hυ, hp⟩ := sylChain_valid _ hσ
  have : σ = υ := IsPairOf.injective rfl hp
  rw [SetLike.mem_coe, this]
  exact hυ

theorem sylChain_main :
    prodSet sylChain = (Syl : Set P23) ∧ (prodSet sylChain).ncard = 128 := by
  obtain ⟨ha, -, hc⟩ := chain_main sylChain (fun e he => by
    obtain ⟨σ, -, hσ⟩ := sylChain_valid e he
    exact ⟨σ, hσ⟩) sylChain_wf
  exact ⟨ha, by rw [hc, sylChain_sizes]⟩

theorem card_Syl : Nat.card Syl = 128 := by
  rw [← sylChain_main.2, sylChain_main.1]
  exact Nat.card_coe_set_eq (Syl : Set P23)

/-! ### The involutions of the Sylow subgroup -/

theorem sylConj_check :
    sylConj.all (fun e => isInvPair e.1 e.2 && sift chain e.1) = true := by
  decide +kernel

theorem syl_check :
    (allProds sylChain).all (fun x =>
      Nat.beq x idCode || !Nat.beq (comp x x) idCode ||
        memNat x (sylConj.map fun e => conjBy e c1)) = true := by
  decide +kernel

/-- Every involution of `Syl` is conjugate to `g₁` in `M₂₃`. -/
theorem Syl_involution {y : P23} (hy : y ∈ Syl) (h2 : y * y = 1) (h1 : y ≠ 1) :
    ∃ h ∈ M23, y = h * g₁ * h⁻¹ := by
  have hy' : y ∈ prodSet sylChain := by
    rw [sylChain_main.1]
    exact hy
  have h := List.all_eq_true.mp syl_check _ (mem_allProds sylChain hy')
  simp only [Bool.or_eq_true, nat_beq_iff, Bool.not_eq_true', memNat_iff] at h
  rcases h with (h | h) | h
  · exact absurd (code_injective (by rw [h, code_one])) h1
  · rw [← code_mul, h2, code_one] at h
    have h3 : Nat.beq idCode idCode = true := nat_beq_iff.mpr rfl
    rw [h3] at h
    cases h
  · obtain ⟨e, he, hc⟩ := List.mem_map.mp h
    obtain ⟨τ, hτ, hp⟩ := valid_of_sift (List.all_eq_true.mp sylConj_check e he)
    refine ⟨τ, hτ, code_injective ?_⟩
    rw [← hc, ← conjBy_code, code_g₁]
    have : e = (code τ, code τ⁻¹) := hp
    rw [this]

/-! ### One class of involutions -/

/-- **Every involution of `M₂₃` is conjugate to `g₁`** [GM, Section 2.2]. -/
theorem involution_conj {x : P23} (hx : x ∈ M23) (h2 : x * x = 1) (h1 : x ≠ 1) :
    ∃ h ∈ M23, x = h * g₁ * h⁻¹ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨h, hh, hy⟩ := exists_conj_mem_of_card Syl_le (p := 2) (n := 7) (m := 79695)
    (by rw [card_Syl]; norm_num) (by rw [card_M23]; norm_num) (by decide) hx (k := 1)
    (by rw [pow_one, pow_two]; exact h2)
  have hy2 : h * x * h⁻¹ * (h * x * h⁻¹) = 1 := by
    have : h * x * h⁻¹ * (h * x * h⁻¹) = h * (x * x) * h⁻¹ := by group
    rw [this, h2, mul_one, mul_inv_cancel]
  obtain ⟨t, ht, e⟩ := Syl_involution hy hy2 (fun e => h1 (conj_eq_one_iff.mp e))
  refine ⟨h⁻¹ * t, M23.mul_mem (M23.inv_mem hh) ht, ?_⟩
  have : x = h⁻¹ * (h * x * h⁻¹) * h := by group
  rw [this, e]
  group

/-- In terms of conjugacy classes of the group `M₂₃`. -/
theorem involution_mem_C2A {x : M23} (h2 : x * x = 1) (h1 : x ≠ 1) :
    ConjClasses.mk x = C2A := by
  obtain ⟨h, hh, e⟩ := involution_conj x.2 (congrArg Subtype.val h2)
    (fun e => h1 (Subtype.ext e))
  rw [C2A, eq_comm, mk_eq_mk_iff]
  exact ⟨h, hh, e.symm⟩

/-! ### The number of involutions -/

theorem classTree_check :
    classTree.all (fun x => isInvPair x x && sift chain x && !Nat.beq x idCode) = true := by
  decide +kernel

theorem classTree_sorted : sortedLt classTree.toList = true := by decide +kernel

theorem classTree_length : classTree.toList.length = 3795 := by decide +kernel

/-- The numbers in the list `classTree` are the codes of the involutions of `M₂₃`. -/
theorem exists_of_mem_classTree {x : ℕ} (hx : x ∈ classTree.toList) :
    ∃ σ ∈ M23, code σ = x ∧ σ * σ = 1 ∧ σ ≠ 1 := by
  have h := Tree.all_spec classTree_check x hx
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hinv, hsift⟩, hne⟩ := h
  refine ⟨ofPair x x hinv, by rw [mem_M23_iff, code_ofPair]; exact hsift, code_ofPair _ _ _,
    ?_, fun e => ?_⟩
  · have : (ofPair x x hinv)⁻¹ = ofPair x x hinv :=
      code_injective (by rw [code_ofPair_inv, code_ofPair])
    have hmul : (ofPair x x hinv)⁻¹ * ofPair x x hinv = 1 := inv_mul_cancel _
    rwa [this] at hmul
  · have h3 : code (ofPair x x hinv) = idCode := by rw [e, code_one]
    rw [code_ofPair] at h3
    rw [h3] at hne
    have h4 : Nat.beq idCode idCode = true := nat_beq_iff.mpr rfl
    rw [h4] at hne
    cases hne

/-- **The class `2A`**: a permutation is a conjugate of `g₁` in `M₂₃` exactly when its code
is in the list `classTree`. -/
theorem mem_classTree_iff (σ : P23) :
    code σ ∈ classTree.toList ↔ ∃ h ∈ M23, σ = h * g₁ * h⁻¹ := by
  constructor
  · intro hσ
    obtain ⟨τ, hτ, hc, h2, h1⟩ := exists_of_mem_classTree hσ
    obtain rfl : τ = σ := code_injective hc
    exact involution_conj hτ h2 h1
  · rintro ⟨h, hh, rfl⟩
    exact conj_g₁_mem_classTree hh

/-- There are `3795` conjugates of `g₁`. -/
theorem ncard_conj_g₁ : {σ : P23 | ∃ h ∈ M23, σ = h * g₁ * h⁻¹}.ncard = 3795 := by
  have himg : M23.Kit.code '' {σ : P23 | ∃ h ∈ M23, σ = h * g₁ * h⁻¹} =
      (classTree.toList.toFinset : Set ℕ) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.coe_toFinset]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact (mem_classTree_iff σ).mpr hσ
    · intro hx
      obtain ⟨σ, -, hc, -, -⟩ := exists_of_mem_classTree hx
      exact ⟨σ, (mem_classTree_iff σ).mp (hc ▸ hx), hc⟩
  rw [← Set.ncard_image_of_injective _ code_injective, himg, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (sortedLt_nodup classTree_sorted), classTree_length]

/-- **The class `2A` has `3795` elements.** -/
theorem ncard_C2A : C2A.carrier.ncard = 3795 := by
  rw [← ncard_conj_g₁, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext σ
  simp only [Set.mem_image, Set.mem_ofPred_eq, ConjClasses.mem_carrier_iff_mk_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [C2A, eq_comm, mk_eq_mk_iff] at hx
    obtain ⟨h, hh, e⟩ := hx
    exact ⟨h, hh, e.symm⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨⟨h * g₁ * h⁻¹, M23.mul_mem (M23.mul_mem hh g₁_mem) (M23.inv_mem hh)⟩, ?_, rfl⟩
    rw [C2A, eq_comm, mk_eq_mk_iff]
    exact ⟨h, hh, rfl⟩

/-- **The centralizer of `g₁` in `M₂₃` has order `2688`.** -/
theorem card_centralizer_G₁ : Nat.card (Subgroup.centralizer {G₁} : Subgroup M23) = 2688 := by
  have h1 := Subgroup.card_mul_index (MulAction.stabilizer (ConjAct M23) G₁)
  rw [MulAction.index_stabilizer, ConjAct.orbit_eq_carrier_conjClasses] at h1
  have h2 : (ConjClasses.mk G₁).carrier.ncard = 3795 := ncard_C2A
  have h3 : Nat.card (ConjAct M23) = 10200960 := card_M23
  rw [h2, h3] at h1
  rw [Subgroup.nat_card_centralizer_nat_card_stabilizer]
  exact Nat.eq_of_mul_eq_mul_right (show 0 < 3795 by norm_num) (h1.trans (by norm_num))

end Mathieu
