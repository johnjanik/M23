/-
The elements of order 23 of `M₂₃` ([GM, Section 2.1], [Janik26, Section 2]).

* `centralizer_g₂`: the centralizer of `g₂` in `Sym(23)` is `⟨g₂⟩`.
* `conj_of_order_23`, `mk_eq_C23A_or_C23B`: every element of order 23 of `M₂₃` is
  conjugate in `M₂₃` to `g₂` or to `g₃` (not to both: `C23A_ne_C23B`).
* `g₃_conj_inv`, `C23B_eq_mk_inv`: `g₃` is conjugate to `g₂⁻¹`, so `23B = 23A⁻¹`.
* `conj_g₂_iff_even`, `conj_g₃_iff_odd`: an element `x` of order 23 lies in the class of
  `g₂` exactly when the permutations of the 23 points that conjugate `g₂` to `x` are
  even, and in the class of `g₃` exactly when they are odd.

By Sylow's theorem an element of order 23 is conjugate to a power `g₂ ^ k`
(`exists_conj_pow_g₂`).  `M23.Data.conj23L` lists, for `k = 1, …, 22`, an element of
`M₂₃` that conjugates `g₂ ^ k` to `g₂` or to `g₃`; the kernel checks the list.  For the
signs: the permutations conjugating `g₂` to a given `x` form a coset of the centralizer
`⟨g₂⟩`, so they have one sign; elements of `M₂₃` are even (`M23.Even`), and the
permutation `ν` that fixes `0` and inverts `g₂` is a product of eleven transpositions.

[Janik26] J. A. Janik, Real structure in the Nielsen class (2, 23A, 23B) of M23.
-/
import M23.Even
import M23.Normalizer
import M23.Data.Classes23

namespace Mathieu

open M23.Kit M23.Data M23.Native

/-- The centralizer of `g₂` in `Sym(23)` is `⟨g₂⟩`. -/
theorem centralizer_g₂ : Subgroup.centralizer {g₂} = Subgroup.zpowers g₂ := by
  ext τ
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    obtain ⟨k, rfl⟩ := commute_full_cycle (dlog := dlog2) (by rw [code_g₂]; exact dlog2_ok)
      (h g₂ rfl).symm
    exact Subgroup.npow_mem_zpowers _ _
  · rintro hτ x hx
    rw [Set.mem_singleton_iff.mp hx]
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
    exact ((Commute.refl g₂).zpow_right z).eq

/-! ### Two classes -/

theorem conj23_check :
    (List.range 22).all (fun j =>
      isInvPair (conj23L.getD j idPair).1 (conj23L.getD j idPair).2 &&
      sift chain (conj23L.getD j idPair).1 &&
      (Nat.beq (conjBy (conj23L.getD j idPair) (powCode c2 (j + 1))) c2 ||
        Nat.beq (conjBy (conj23L.getD j idPair) (powCode c2 (j + 1))) c3)) = true := by
  decide +kernel

theorem conj23_inv_check : conjBy (conj23L.getD 21 idPair) (powCode c2 22) = c3 := by
  decide +kernel

/-- For `j < 22`, an element of `M₂₃` whose pair is the entry `j` of `conj23L`. -/
theorem conj23_entry {j : ℕ} (hj : j < 22) :
    ∃ h ∈ M23, IsPairOf h (conj23L.getD j idPair) ∧
      (h * g₂ ^ (j + 1) * h⁻¹ = g₂ ∨ h * g₂ ^ (j + 1) * h⁻¹ = g₃) := by
  have hc := all_range conj23_check hj
  simp only [Bool.and_eq_true, Bool.or_eq_true, nat_beq_iff] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  have hp : IsPairOf (ofPair _ _ h1) (conj23L.getD j idPair) := isPairOf_ofPair _ _ h1
  have e : conjBy (conj23L.getD j idPair) (powCode c2 (j + 1)) =
      code (ofPair _ _ h1 * g₂ ^ (j + 1) * (ofPair _ _ h1)⁻¹) := by
    rw [← conjBy_code, code_ofPair, code_ofPair_inv, code_pow, code_g₂]
  refine ⟨ofPair _ _ h1, ?_, hp, ?_⟩
  · rw [mem_M23_iff, code_ofPair]
    exact h2
  · rw [e] at h3
    rcases h3 with h3 | h3
    · exact Or.inl (code_injective (h3.trans code_g₂.symm))
    · exact Or.inr (code_injective (h3.trans code_g₃.symm))

/-- A nontrivial power of `g₂` is conjugate in `M₂₃` to `g₂` or to `g₃`. -/
theorem pow_g₂_conj {k : ℕ} (hk : k % 23 ≠ 0) :
    ∃ h ∈ M23, h * g₂ ^ k * h⁻¹ = g₂ ∨ h * g₂ ^ k * h⁻¹ = g₃ := by
  obtain ⟨j, hj⟩ : ∃ j, k % 23 = j + 1 := ⟨k % 23 - 1, by omega⟩
  have hj22 : j < 22 := by
    have := Nat.mod_lt k (show 23 > 0 by norm_num)
    omega
  obtain ⟨h, hh, -, e⟩ := conj23_entry hj22
  rw [g₂_pow_mod k, hj]
  exact ⟨h, hh, e⟩

/-- **[GM, Section 2.1].**  Every element of order 23 of `M₂₃` is conjugate in `M₂₃` to
`g₂` or to `g₃`. -/
theorem conj_of_order_23 {y : P23} (hy : y ∈ M23) (h23 : y ^ 23 = 1) (hy1 : y ≠ 1) :
    (∃ h ∈ M23, h * y * h⁻¹ = g₂) ∨ ∃ h ∈ M23, h * y * h⁻¹ = g₃ := by
  obtain ⟨h, hh, k, hk⟩ := exists_conj_pow_g₂ hy h23
  have hk0 : k % 23 ≠ 0 := by
    intro h0
    rw [g₂_pow_mod, h0, pow_zero] at hk
    exact hy1 (conj_eq_one_iff.mp hk)
  obtain ⟨u, hu, e⟩ := pow_g₂_conj hk0
  have e2 : u * h * y * (u * h)⁻¹ = u * g₂ ^ k * u⁻¹ := by
    rw [← hk]
    group
  rcases e with e | e
  · exact Or.inl ⟨u * h, M23.mul_mem hu hh, e2.trans e⟩
  · exact Or.inr ⟨u * h, M23.mul_mem hu hh, e2.trans e⟩

/-- `g₃` is conjugate in `M₂₃` to `g₂⁻¹`. -/
theorem g₃_conj_inv : ∃ h ∈ M23, h * g₂⁻¹ * h⁻¹ = g₃ := by
  obtain ⟨h, hh, hp, -⟩ := conj23_entry (show 21 < 22 by norm_num)
  refine ⟨h, hh, ?_⟩
  have e22 : g₂⁻¹ = g₂ ^ 22 := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', g₂_pow]
  rw [e22]
  apply code_injective
  rw [← conjBy_code, code_pow, code_g₂, code_g₃, ← conj23_inv_check]
  rw [IsPairOf] at hp
  rw [hp]

/-- The class of an element of order 23 is `23A` or `23B`. -/
theorem mk_eq_C23A_or_C23B {y : M23} (hy : orderOf y = 23) :
    ConjClasses.mk y = C23A ∨ ConjClasses.mk y = C23B := by
  have h23 : (y : P23) ^ 23 = 1 := by
    have := pow_orderOf_eq_one y
    rw [hy] at this
    exact congrArg Subtype.val this
  have hy1 : (y : P23) ≠ 1 := by
    intro h
    have : y = 1 := Subtype.ext h
    rw [this, orderOf_one] at hy
    omega
  rcases conj_of_order_23 y.2 h23 hy1 with ⟨h, hh, e⟩ | ⟨h, hh, e⟩
  · exact Or.inl (mk_eq_mk_iff.mpr ⟨h, hh, e⟩)
  · exact Or.inr (mk_eq_mk_iff.mpr ⟨h, hh, e⟩)

/-- **`23B = 23A⁻¹`.** -/
theorem C23B_eq_mk_inv : C23B = ConjClasses.mk G₂⁻¹ := by
  obtain ⟨h, hh, e⟩ := g₃_conj_inv
  refine mk_eq_mk_iff.mpr ⟨h⁻¹, M23.inv_mem hh, ?_⟩
  show h⁻¹ * g₃ * h⁻¹⁻¹ = g₂⁻¹
  rw [← e]
  group

/-! ### Signs -/

theorem nu_pair : isInvPair (muL.getD 21 idPair).1 (muL.getD 21 idPair).2 = true := by
  decide +kernel

/-- The permutation that fixes `0` and conjugates `g₂` to `g₂⁻¹`. -/
def ν : P23 := ofPair _ _ nu_pair

theorem nu_check : conjBy (muL.getD 21 idPair) c2 = c2inv := by decide +kernel

theorem ν_conj : ν * g₂ * ν⁻¹ = g₂⁻¹ := by
  apply code_injective
  rw [← conjBy_code, ν, code_ofPair, code_ofPair_inv, code_g₂, code_g₂_inv]
  exact nu_check

theorem cycleType_ν : ν.cycleType = {2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2} :=
  (cycleType_eq_iff ν (t := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]) (by decide)).mpr
    (by decide +kernel)

/-- `ν` is an odd permutation. -/
theorem sign_ν : Equiv.Perm.sign ν = -1 := by
  rw [Equiv.Perm.sign_of_cycleType, cycleType_ν]
  decide

/-- The permutations conjugating `g₂` to one and the same permutation have the same
sign. -/
theorem sign_eq_of_conj {τ τ' : P23} (h : τ * g₂ * τ⁻¹ = τ' * g₂ * τ'⁻¹) :
    Equiv.Perm.sign τ = Equiv.Perm.sign τ' := by
  have hc : τ'⁻¹ * τ * g₂ = g₂ * (τ'⁻¹ * τ) := by
    calc τ'⁻¹ * τ * g₂ = τ'⁻¹ * (τ * g₂ * τ⁻¹) * τ := by group
      _ = τ'⁻¹ * (τ' * g₂ * τ'⁻¹) * τ := by rw [h]
      _ = g₂ * (τ'⁻¹ * τ) := by group
  obtain ⟨k, hk⟩ := commute_full_cycle (dlog := dlog2) (by rw [code_g₂]; exact dlog2_ok) hc
  have e : τ = τ' * g₂ ^ k := by
    rw [← hk]
    group
  rw [e, map_mul, map_pow, sign_g₂, one_pow, mul_one]

theorem sign_of_conj_g₂ {x τ : P23} (hx : ∃ h ∈ M23, h * g₂ * h⁻¹ = x)
    (hτ : τ * g₂ * τ⁻¹ = x) : Equiv.Perm.sign τ = 1 := by
  obtain ⟨h, hh, e⟩ := hx
  rw [sign_eq_of_conj (hτ.trans e.symm), sign_of_mem hh]

/-- A conjugate of `g₃` in `M₂₃` is a conjugate of `g₂` by an odd permutation. -/
theorem exists_odd_conj {x : P23} (hx : ∃ h ∈ M23, h * g₃ * h⁻¹ = x) :
    ∃ τ : P23, τ * g₂ * τ⁻¹ = x ∧ Equiv.Perm.sign τ = -1 := by
  obtain ⟨h, hh, e⟩ := hx
  obtain ⟨u, hu, eu⟩ := g₃_conj_inv
  refine ⟨h * u * ν, ?_, ?_⟩
  · rw [← e, ← eu, ← ν_conj]
    group
  · rw [map_mul, map_mul, sign_of_mem hh, sign_of_mem hu, sign_ν, one_mul, one_mul]

theorem sign_of_conj_g₃ {x τ : P23} (hx : ∃ h ∈ M23, h * g₃ * h⁻¹ = x)
    (hτ : τ * g₂ * τ⁻¹ = x) : Equiv.Perm.sign τ = -1 := by
  obtain ⟨τ', e, hs⟩ := exists_odd_conj hx
  rw [sign_eq_of_conj (hτ.trans e.symm), hs]

/-- **[GM, Section 2.1].**  An element `x` of order 23 of `M₂₃` is conjugate to `g₂` in
`M₂₃` exactly when every permutation of the 23 points conjugating `g₂` to `x` is even. -/
theorem conj_g₂_iff_even {x : P23} (hx : x ∈ M23) (h23 : x ^ 23 = 1) (hx1 : x ≠ 1) :
    (∃ h ∈ M23, h * g₂ * h⁻¹ = x) ↔
      ∀ τ : P23, τ * g₂ * τ⁻¹ = x → Equiv.Perm.sign τ = 1 := by
  constructor
  · exact fun h τ hτ => sign_of_conj_g₂ h hτ
  · intro hall
    rcases conj_of_order_23 hx h23 hx1 with ⟨h, hh, e⟩ | ⟨h, hh, e⟩
    · exact ⟨h⁻¹, M23.inv_mem hh, by rw [← e]; group⟩
    · exfalso
      obtain ⟨τ, hτ, hs⟩ := exists_odd_conj (x := x) ⟨h⁻¹, M23.inv_mem hh, by rw [← e]; group⟩
      rw [hall τ hτ] at hs
      revert hs
      decide

/-- An element `x` of order 23 of `M₂₃` is conjugate to `g₃` in `M₂₃` exactly when every
permutation of the 23 points conjugating `g₂` to `x` is odd. -/
theorem conj_g₃_iff_odd {x : P23} (hx : x ∈ M23) (h23 : x ^ 23 = 1) (hx1 : x ≠ 1) :
    (∃ h ∈ M23, h * g₃ * h⁻¹ = x) ↔
      ∀ τ : P23, τ * g₂ * τ⁻¹ = x → Equiv.Perm.sign τ = -1 := by
  constructor
  · exact fun h τ hτ => sign_of_conj_g₃ h hτ
  · intro hall
    rcases conj_of_order_23 hx h23 hx1 with ⟨h, hh, e⟩ | ⟨h, hh, e⟩
    · exfalso
      have h1 : h⁻¹ * g₂ * h⁻¹⁻¹ = x := by rw [← e]; group
      have hs := hall h⁻¹ h1
      rw [sign_of_mem (M23.inv_mem hh)] at hs
      revert hs
      decide
    · exact ⟨h⁻¹, M23.inv_mem hh, by rw [← e]; group⟩

end Mathieu
