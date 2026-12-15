/-
The automorphism group of the Steiner system `S(4, 7, 23)` is `M₂₃`
([Janik26, Lemma 7.1]; [GM, Section 2.1]).

* `mem_M23_of_pres`: a permutation of the 23 points that maps heptads to heptads lies in
  `M₂₃`.
* `AutS`, `AutS_eq`: the group of the permutations `σ` such that a set `s` is a heptad
  exactly when `σ(s)` is one, and `AutS = M23`.

Proof.  Let `σ` map heptads to heptads.  A heptad that contains four fixed points of `σ`
is mapped to itself, because four points lie in one heptad only (`Pres.image_eq`).

1. `M₂₃` is 4-transitive (`M23.FourTransitive`), so after multiplication by an element of
   `M₂₃` the points `0, 1, 2, 3` are fixed.
2. The heptad `B` through `0, 1, 2, 3` is then mapped to itself.  It contains `4`, so `4`
   goes to one of the three points of `B` other than `0, 1, 2, 3`, and these are the
   three positions of level `4` of the stabilizer chain (`present4_check`).  After
   multiplication by the entry of the chain the point `4` is fixed.
3. The point `5` is outside `B`, so it goes to one of the 16 points outside `B`, the
   positions of level `5` (`present5_check`).  After another multiplication `0, …, 5` are
   fixed.
4. A permutation that maps heptads to heptads and fixes `0, …, 5` is the identity: the
   kernel checks a list of 17 steps (`cert_check`), each of which names two heptads with
   four known fixed points whose common points are known to be fixed except for one,
   which is therefore fixed as well.

[Janik26] J. A. Janik, Real structure in the Nielsen class (2, 23A, 23B) of M23.
-/
import M23.Steiner
import M23.FourTransitive
import M23.Data.AutSteiner

namespace Mathieu

open M23.Kit M23.Data PermModule PerfectCode

/-! ### Heptads from masks -/

theorem mem_supp_vec (m : ℕ) (i : Fin 23) : i ∈ supp (vec 23 m) ↔ m.testBit i = true := by
  simp [supp, vec]

theorem card_supp_vec (m : ℕ) : (supp (vec 23 m)).card = popc m 23 := by
  rw [card_supp, hammingNorm_vec]

/-- A word of weight `7` of the Golay code, given by its coordinates, is a heptad. -/
theorem isHeptad_comb {x : ℕ} (h7 : popc (comb golayBasis x) 23 = 7) :
    IsHeptad (supp (vec 23 (comb golayBasis x))) := by
  rw [isHeptad_iff, ind_supp, card_supp_vec, golay_eq]
  exact ⟨vec_comb_mem _ _ _, h7⟩

/-! ### Permutations that map heptads to heptads -/

/-- `σ` maps heptads to heptads. -/
def Pres (σ : P23) : Prop := ∀ s, IsHeptad s → IsHeptad (s.image σ)

theorem pres_of_mem {σ : P23} (hσ : σ ∈ M23) : Pres σ := fun _ hs => hs.image hσ

theorem Pres.mul {σ τ : P23} (hσ : Pres σ) (hτ : Pres τ) : Pres (σ * τ) := by
  intro s hs
  have := hσ _ (hτ s hs)
  rwa [Finset.image_image] at this

/-- `σ` fixes the points of the mask `F`. -/
def FixOn (σ : P23) (F : ℕ) : Prop := ∀ i : Fin 23, F.testBit i = true → σ i = i

theorem fixOn_low {σ : P23} {n : ℕ} (h : ∀ j : Fin 23, j.val < n → σ j = j) :
    FixOn σ (2 ^ n - 1) := by
  intro i hi
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff] at hi
  exact h i hi

/-- A heptad with four fixed points is mapped to itself. -/
theorem Pres.image_eq {σ : P23} (h : Pres σ) {F x : ℕ} (hF : FixOn σ F)
    (h7 : popc (comb golayBasis x) 23 = 7) (h4 : 4 ≤ popc (comb golayBasis x &&& F) 23) :
    (supp (vec 23 (comb golayBasis x))).image σ = supp (vec 23 (comb golayBasis x)) := by
  have hH := isHeptad_comb h7
  by_contra hne
  have h3 := heptad_inter (h _ hH) hH hne
  have hsub : supp (vec 23 (comb golayBasis x &&& F)) ⊆
      (supp (vec 23 (comb golayBasis x))).image σ ∩ supp (vec 23 (comb golayBasis x)) := by
    intro i hi
    rw [mem_supp_vec, Nat.testBit_and, Bool.and_eq_true] at hi
    have hi1 : i ∈ supp (vec 23 (comb golayBasis x)) := (mem_supp_vec _ _).mpr hi.1
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨i, hi1, hF i hi.2⟩, hi1⟩
  have := Finset.card_le_card hsub
  rw [card_supp_vec] at this
  omega

/-- A heptad with four fixed points: a point lies in it exactly when its image does. -/
theorem Pres.testBit_apply {σ : P23} (h : Pres σ) {F x : ℕ} (hF : FixOn σ F)
    (h7 : popc (comb golayBasis x) 23 = 7) (h4 : 4 ≤ popc (comb golayBasis x &&& F) 23)
    (i : Fin 23) :
    (comb golayBasis x).testBit (σ i) = (comb golayBasis x).testBit i := by
  have e := h.image_eq hF h7 h4
  rw [Bool.eq_iff_iff, ← mem_supp_vec, ← mem_supp_vec]
  constructor
  · intro hi
    rw [← e] at hi
    obtain ⟨y, hy, hyi⟩ := Finset.mem_image.mp hi
    rwa [← σ.injective hyi]
  · intro hi
    rw [← e]
    exact Finset.mem_image_of_mem _ hi

/-! ### The certificate for the points `6, …, 22` -/

/-- The test on a step `(x₁, x₂, p)` when the points of the mask `F` are fixed: the two
words are heptads with four points in `F`, both contain `p`, and their common points lie
in `F` or are `p`. -/
def stepOK (F : ℕ) (s : ℕ × ℕ × ℕ) : Bool :=
  Nat.beq (popc (comb golayBasis s.1) 23) 7 && Nat.beq (popc (comb golayBasis s.2.1) 23) 7 &&
  Nat.ble 4 (popc (Nat.land (comb golayBasis s.1) F) 23) &&
  Nat.ble 4 (popc (Nat.land (comb golayBasis s.2.1) F) 23) &&
  Nat.blt s.2.2 23 && tb (comb golayBasis s.1) s.2.2 && tb (comb golayBasis s.2.1) s.2.2 &&
  Nat.beq (Nat.lor (Nat.land (comb golayBasis s.1) (comb golayBasis s.2.1))
      (Nat.lor F (Nat.pow 2 s.2.2)))
    (Nat.lor F (Nat.pow 2 s.2.2))

/-- The steps are valid in turn and at the end all 23 points are fixed. -/
def runCert : List (ℕ × ℕ × ℕ) → ℕ → Bool
  | [], F => Nat.beq F (2 ^ 23 - 1)
  | s :: l, F => stepOK F s && runCert l (Nat.lor F (Nat.pow 2 s.2.2))

theorem cert_check : runCert autCert 63 = true := by decide +kernel

theorem stepOK_sound {σ : P23} (h : Pres σ) {F : ℕ} (hF : FixOn σ F) {s : ℕ × ℕ × ℕ}
    (hs : stepOK F s = true) : FixOn σ (F ||| 2 ^ s.2.2) := by
  unfold stepOK at hs
  simp only [Bool.and_eq_true, nat_beq_iff, nat_blt_iff, Nat.ble_eq, tb_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩ := hs
  have a8' : (comb golayBasis s.1 &&& comb golayBasis s.2.1) ||| (F ||| 2 ^ s.2.2) =
      F ||| 2 ^ s.2.2 := a8
  have b1 : (comb golayBasis s.1).testBit (σ ⟨s.2.2, a5⟩) = true :=
    (h.testBit_apply hF a1 a3 ⟨s.2.2, a5⟩).trans a6
  have b2 : (comb golayBasis s.2.1).testBit (σ ⟨s.2.2, a5⟩) = true :=
    (h.testBit_apply hF a2 a4 ⟨s.2.2, a5⟩).trans a7
  have b3 : (F ||| 2 ^ s.2.2).testBit (σ ⟨s.2.2, a5⟩) = true := by
    rw [← a8', Nat.testBit_or, Nat.testBit_and, b1, b2]
    rfl
  have hp : σ ⟨s.2.2, a5⟩ = ⟨s.2.2, a5⟩ := by
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff] at b3
    rcases b3 with b | b
    · exact σ.injective (hF _ b)
    · exact Fin.ext b.symm
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff] at hi
  rcases hi with hi | hi
  · exact hF i hi
  · have : i = ⟨s.2.2, a5⟩ := Fin.ext hi.symm
    rw [this, hp]

theorem runCert_sound {σ : P23} (h : Pres σ) (l : List (ℕ × ℕ × ℕ)) :
    ∀ F : ℕ, FixOn σ F → runCert l F = true → σ = 1 := by
  induction l with
  | nil =>
    intro F hF hr
    have e : F = 2 ^ 23 - 1 := nat_beq_iff.mp hr
    ext i : 1
    rw [Equiv.Perm.one_apply]
    refine hF i ?_
    rw [e, Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
    exact i.isLt
  | cons s l ih =>
    intro F hF hr
    have hr' : stepOK F s = true ∧ runCert l (F ||| 2 ^ s.2.2) = true :=
      Bool.and_eq_true_iff.mp hr
    exact ih _ (stepOK_sound h hF hr'.1) hr'.2

/-- A permutation that maps heptads to heptads and fixes `0, …, 5` is the identity. -/
theorem eq_one_of_pres {σ : P23} (h : Pres σ) (hfix : ∀ j : Fin 23, j.val < 6 → σ j = j) :
    σ = 1 :=
  runCert_sound h autCert 63 (fixOn_low (n := 6) hfix) cert_check

/-! ### The levels `4` and `5` -/

/-- The heptad through `0, 1, 2, 3`, as a mask. -/
abbrev maskB : ℕ := comb golayBasis autB

/-- `B` is a heptad through `0, 1, 2, 3, 4` that does not contain `5`. -/
theorem maskB_check :
    (Nat.beq (popc maskB 23) 7 && Nat.ble 4 (popc (Nat.land maskB 15) 23) &&
      Nat.ble 4 (popc (Nat.land maskB 31) 23) && tb maskB 4 && !(tb maskB 5)) = true := by
  decide +kernel

/-- The points of `B` other than `0, 1, 2, 3` are positions of level `4`. -/
theorem present4_check :
    (List.range 23).all (fun q => !(tb maskB q) || tb 15 q || memNat q (present 4)) = true := by
  decide +kernel

/-- The points outside `B` are positions of level `5`. -/
theorem present5_check :
    (List.range 23).all (fun q => tb maskB q || memNat q (present 5)) = true := by
  decide +kernel

theorem maskB_facts :
    popc maskB 23 = 7 ∧ 4 ≤ popc (maskB &&& 15) 23 ∧ 4 ≤ popc (maskB &&& 31) 23 ∧
      maskB.testBit 4 = true ∧ maskB.testBit 5 = false := by
  have c := maskB_check
  simp only [Bool.and_eq_true, nat_beq_iff, Nat.ble_eq, tb_eq, Bool.not_eq_true'] at c
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := c
  exact ⟨c1, c2, c3, c4, c5⟩

theorem localize4 {τ : P23} (hτ : Pres τ) (hfix : ∀ j : Fin 23, j.val < 4 → τ j = j) :
    (τ ⟨4, by norm_num⟩).val ∈ present 4 := by
  obtain ⟨c1, c2, -, c4, -⟩ := maskB_facts
  have hF : FixOn τ 15 := fixOn_low (n := 4) hfix
  have b1 : maskB.testBit (τ ⟨4, by norm_num⟩) = true :=
    (hτ.testBit_apply hF c1 c2 ⟨4, by norm_num⟩).trans c4
  have b2 : (15 : ℕ).testBit (τ ⟨4, by norm_num⟩) = false := by
    by_contra hb
    rw [Bool.not_eq_false] at hb
    have e := τ.injective (hF _ hb)
    rw [e] at hb
    revert hb
    decide
  have k := all_range present4_check (τ ⟨4, by norm_num⟩).isLt
  simp only [Bool.or_eq_true, Bool.not_eq_true', tb_eq] at k
  rcases k with (k | k) | k
  · rw [b1] at k
    cases k
  · rw [b2] at k
    cases k
  · exact memNat_iff.mp k

theorem localize5 {τ : P23} (hτ : Pres τ) (hfix : ∀ j : Fin 23, j.val < 5 → τ j = j) :
    (τ ⟨5, by norm_num⟩).val ∈ present 5 := by
  obtain ⟨c1, -, c3, -, c5⟩ := maskB_facts
  have hF : FixOn τ 31 := fixOn_low (n := 5) hfix
  have b1 : maskB.testBit (τ ⟨5, by norm_num⟩) = false :=
    (hτ.testBit_apply hF c1 c3 ⟨5, by norm_num⟩).trans c5
  have k := all_range present5_check (τ ⟨5, by norm_num⟩).isLt
  simp only [Bool.or_eq_true, tb_eq] at k
  rcases k with k | k
  · rw [b1] at k
    cases k
  · exact memNat_iff.mp k

/-- If `τ` fixes `0, …, i - 1` and sends `i` to a position of level `i`, then an element
of `M₂₃` brings it to a permutation that fixes `0, …, i`. -/
theorem level_step {i : ℕ} (hi : i < 6) (hi23 : i < 23) {τ : P23} (hτ : Pres τ)
    (hfix : ∀ j : Fin 23, j.val < i → τ j = j) (hp : (τ ⟨i, hi23⟩).val ∈ present i) :
    ∃ h ∈ M23, Pres (h⁻¹ * τ) ∧ ∀ j : Fin 23, j.val < i + 1 → (h⁻¹ * τ) j = j := by
  obtain ⟨_, _, h, hh, e, hfx⟩ := level_entry hi hp
  refine ⟨h, hh, (pres_of_mem (M23.inv_mem hh)).mul hτ, ?_⟩
  intro j hj
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
  · rw [hfix j hj, hfx j hj]
  · have ej : j = ⟨i, hi23⟩ := Fin.ext hj
    rw [ej, e]

/-! ### The theorem -/

/-- **[Janik26, Lemma 7.1].**  A permutation of the 23 points that maps heptads to
heptads lies in `M₂₃`. -/
theorem mem_M23_of_pres {σ : P23} (h : Pres σ) : σ ∈ M23 := by
  let x : Fin 4 ↪ Fin 23 := ⟨fun i => σ ⟨i.val, by omega⟩, fun a b hab =>
    Fin.ext (Fin.mk.inj (σ.injective hab))⟩
  obtain ⟨g, hg, hgx⟩ := exists_mem_apply x
  have h0 : Pres (g⁻¹ * σ) := (pres_of_mem (M23.inv_mem hg)).mul h
  have f0 : ∀ j : Fin 23, j.val < 4 → (g⁻¹ * σ) j = j := by
    intro j hj
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
    exact (hgx ⟨j.val, hj⟩).symm
  obtain ⟨h4, hh4, h1, f1⟩ := level_step (by norm_num) (by norm_num) h0 f0 (localize4 h0 f0)
  obtain ⟨h5, hh5, h2, f2⟩ := level_step (by norm_num) (by norm_num) h1 f1 (localize5 h1 f1)
  have e := eq_one_of_pres h2 f2
  have e2 : σ = g * h4 * h5 := by
    calc σ = g * h4 * h5 * (h5⁻¹ * (h4⁻¹ * (g⁻¹ * σ))) := by group
      _ = g * h4 * h5 := by rw [e, mul_one]
  rw [e2]
  exact M23.mul_mem (M23.mul_mem hg hh4) hh5

/-- The automorphism group of the Steiner system: the permutations `σ` for which a set
is a heptad exactly when its image under `σ` is one. -/
def AutS : Subgroup P23 where
  carrier := {σ | ∀ s, IsHeptad (s.image σ) ↔ IsHeptad s}
  one_mem' := fun s => by
    show IsHeptad (s.image (1 : P23)) ↔ IsHeptad s
    rw [show s.image (1 : P23) = s from by simp]
  mul_mem' := by
    intro σ τ hσ hτ s
    show IsHeptad (s.image (σ * τ)) ↔ IsHeptad s
    rw [show s.image (σ * τ) = (s.image τ).image σ from by rw [Finset.image_image]; rfl]
    exact (hσ _).trans (hτ s)
  inv_mem' := by
    intro σ hσ s
    show IsHeptad (s.image (σ⁻¹ : P23)) ↔ IsHeptad s
    have e : (s.image (σ⁻¹ : P23)).image σ = s := by
      rw [Finset.image_image]
      simp
    rw [← hσ (s.image (σ⁻¹ : P23)), e]

theorem mem_AutS {σ : P23} : σ ∈ AutS ↔ ∀ s, IsHeptad (s.image σ) ↔ IsHeptad s := Iff.rfl

/-- **[Janik26, Lemma 7.1].**  The automorphism group of the Steiner system `S(4, 7, 23)`
is `M₂₃`. -/
theorem AutS_eq : AutS = M23 := by
  ext σ
  constructor
  · exact fun h => mem_M23_of_pres fun s hs => (h s).mpr hs
  · intro hσ s
    constructor
    · intro hs
      have e : (s.image σ).image (σ⁻¹ : P23) = s := by
        rw [Finset.image_image]
        simp
      rw [← e]
      exact hs.image (M23.inv_mem hσ)
    · exact fun hs => hs.image hσ

end Mathieu
