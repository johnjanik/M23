/-
**Result F: the 57 rational three-point class vectors of `M₂₃`** ([GM, §7]).

The class vectors are those of `data/m23_three_point_nielsen.json`: three rational classes at
real branch points, or a rational class `C` at `0` and a pair `X`, `X⁻¹` of irrational classes
at two complex conjugate points, with a degree 23 cover of nonnegative genus.  For each, the
number of inner classes of generating triples with product one, and the number of these
classes fixed by complex conjugation:

* `pairPassports_spec`: the 30 vectors `(C, X, X⁻¹)`; conjugation acts by `kappaCls`;
* `rationalPassports_spec`: the 27 vectors of three rational classes; conjugation acts by
  `rhoCls`, which inverts the first two entries.

In particular `(2A, 7A, 7B)` has no generating triple, `22` class vectors have covers but no
real one, and `34` have real covers (`passports_census`).

How the counts are proved.  Fix `y ∈ C₂`, `z ∈ C₃`.  Every class of the Nielsen class has a
representative `triV y z h = ((y c)⁻¹, y, c)` with `c = h z h⁻¹`, and exactly
`|C(y)| |C(z)|` elements `h` give each class (`ncard_search`).  The triple of `h` lies in the
Nielsen class of `C₁` exactly when `y c` has the cycle type of `C₁` and `⟨y, c⟩` is transitive
(`triV_mem_iff`), and its class is real exactly when one of the elements `h w` (conjugate
pairs) or `u w` (rational vectors, `u y u⁻¹ = y⁻¹`), `w ∈ C(y)`, inverts `y c`
(`kappa_triV_iff`, `rho_triV_iff`).  The compiled counts `vcensus_eq` and `vcensus_eq_r`
count the elements `h` of `M₂₃` by these tests, for fourteen pairs `(y, z)`.

**Trust.**  The theorems of this file depend on the four compiled counts `census_eq`, `cen_eq`,
`vcensus_eq` and `vcensus_eq_r`.  The names 7A and 7B (and 11A, …, 15B) are a convention:
7A is the class of the representative `rep 5` of `M23.ClassReps`, 7B the class of its inverse.

[GM] The Golay code in the mod 2 cohomology of M23-curves, `paper/golay_m23.tex`.
-/
import M23.ClassVecSearch
import M23.ClassVecCount
import M23.ClassVecCountR

namespace Mathieu

open M23.Kit M23.Data M23.Native Nielsen Nielsen.Triple

/-! ### The compiled counts -/

theorem vcensus_spec {i : ℕ} (hi : i < 14) :
    vCensus (rows chain) (digs (vecY.getD i idPair).1) (digs (vecZ.getD i idPair).1)
        (digs (vecU.getD i idPair).1) ((vecCen.getD i []).map fun e => digs e.1)
        (vecRel.getD i false) ((vecTypes.getD i []).map profOf) =
      pack (vecBuckets.getD i []) := by
  by_cases h5 : i < 5
  · exact nat_beq_iff.mp (all_range vcensus_eq h5)
  · exact nat_beq_iff.mp (List.all_eq_true.mp vcensus_eq_r i (mem_range'_5 (by omega) hi))

theorem vWeight_eq (y z u : Array ℕ) (pows : List (Array ℕ)) (rel : Bool) (T : List (List ℕ))
    (h : Array ℕ) : vWeight y z u pows rel T h = 2 ^ (32 * vBucket y z u pows rel T h) := by
  unfold vWeight
  rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]

open Classical in
/-- The total weight over the elements of `M₂₃`, for the search `i`. -/
theorem vsum {i : ℕ} (hi : i < 14) :
    ∑ σ ∈ Finset.univ.filter (· ∈ M23), 2 ^ (32 * vb i σ) = pack (vecBuckets.getD i []) := by
  rw [← vcensus_spec hi, vCensus, range_eq_arr, sumProds_chain _ chain valid_gens' chain_wf 1]
  refine Finset.sum_congr ?_ fun σ _ => ?_
  · ext σ
    simp [prodSet_chain]
  · rw [one_mul, vWeight_eq, vb, ← cenList_arr, ← code_vy, ← code_vz, ← code_vu, digs_code,
      digs_code, digs_code]
    rfl

theorem vpack_digits :
    (List.range 14).all (fun i => (List.range (2 * nT i + 1)).all (fun k =>
      Nat.beq (pack (vecBuckets.getD i []) / 2 ^ (32 * k) % 2 ^ 32)
        ((vecBuckets.getD i []).getD k 0))) = true := by
  decide +kernel

/-- The counter `k` of the search `i`. -/
def bk (i k : ℕ) : ℕ := (vecBuckets.getD i []).getD k 0

open Classical in
/-- The number of elements of `M₂₃` in each bucket. -/
theorem card_vb {i : ℕ} (hi : i < 14) {k : ℕ} (hk : k < 2 * nT i + 1) :
    ((Finset.univ.filter (· ∈ M23)).filter fun σ => vb i σ = k).card = bk i k := by
  rw [card_bucket _ (vb i) (2 * nT i + 1) (fun σ _ => vb_lt i σ)
    (by rw [card_M23_filter]; norm_num) hk, vsum hi]
  exact nat_beq_iff.mp (List.all_eq_true.mp (all_range vpack_digits hi) k (List.mem_range.mpr hk))

open Classical in
theorem card_type_trans {i : ℕ} (hi : i < 14) {j : ℕ} (hj : j < nT i) :
    ((Finset.univ.filter (· ∈ M23)).filter fun σ => jV i σ = j ∧ trV i σ = true).card =
      bk i j + bk i (j + nT i + 1) := by
  have hsplit : ((Finset.univ.filter (· ∈ M23)).filter fun σ => jV i σ = j ∧ trV i σ = true) =
      ((Finset.univ.filter (· ∈ M23)).filter fun σ => vb i σ = j) ∪
      ((Finset.univ.filter (· ∈ M23)).filter fun σ => vb i σ = j + nT i + 1) := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(vb_eq_iff i σ hj).1, (vb_eq_iff i σ hj).2]
    cases realV i σ <;> simp
  rw [hsplit, Finset.card_union_of_disjoint, card_vb hi (by omega), card_vb hi (by omega)]
  rw [Finset.disjoint_filter]
  intro σ _ h1 h2
  omega

open Classical in
theorem card_vtype_real {i : ℕ} (hi : i < 14) {j : ℕ} (hj : j < nT i) :
    ((Finset.univ.filter (· ∈ M23)).filter fun σ =>
      (jV i σ = j ∧ trV i σ = true) ∧ realV i σ = true).card = bk i (j + nT i + 1) := by
  rw [← card_vb hi (k := j + nT i + 1) (by omega)]
  refine congrArg Finset.card (Finset.filter_congr fun σ _ => ?_)
  rw [(vb_eq_iff i σ hj).2, and_assoc]

/-! ### From elements to classes -/

/-- The elements `h` whose triple lies in the Nielsen class. -/
theorem ncard_Ni_V {i : ℕ} (hi : i < 14) {j : ℕ} (hj : j < nT i) :
    {h : M23 | triV (VY i) (VZ i) h ∈
      Ni (rcl (c1 i j)) (ConjClasses.mk (VY i)) (ConjClasses.mk (VZ i))}.ncard =
      bk i j + bk i (j + nT i + 1) := by
  classical
  refine Eq.trans ?_ (card_type_trans hi hj)
  refine Eq.trans ?_ (ncard_subtype fun σ => jV i σ = j ∧ trV i σ = true)
  exact congrArg Set.ncard (Set.ext fun h => triV_mem_iff hi hj h)

/-- The elements `h` whose triple lies in the Nielsen class and has a real structure, for the
conjugate pairs. -/
theorem ncard_Ni_real_pair {i : ℕ} (hi : i < 5) {j : ℕ} (hj : j < nT i) :
    {h : M23 | triV (VY i) (VZ i) h ∈
        Ni (rcl (c1 i j)) (ConjClasses.mk (VY i)) (ConjClasses.mk (VZ i)) ∧
      kappaCls (cls (triV (VY i) (VZ i) h)) = cls (triV (VY i) (VZ i) h)}.ncard =
      bk i (j + nT i + 1) := by
  classical
  refine Eq.trans ?_ (card_vtype_real (by omega) hj)
  refine Eq.trans ?_
    (ncard_subtype fun σ => (jV i σ = j ∧ trV i σ = true) ∧ realV i σ = true)
  refine congrArg Set.ncard (Set.ext fun h => ?_)
  show (_ ∧ _) ↔ (_ ∧ _)
  rw [triV_mem_iff (by omega) hj h, kappa_triV_iff hi h]

/-- The same for the rational class vectors. -/
theorem ncard_Ni_real_rat {i : ℕ} (h5 : 5 ≤ i) (hi : i < 14) {j : ℕ} (hj : j < nT i) :
    {h : M23 | triV (VY i) (VZ i) h ∈
        Ni (rcl (c1 i j)) (ConjClasses.mk (VY i)) (ConjClasses.mk (VZ i)) ∧
      rhoCls (cls (triV (VY i) (VZ i) h)) = cls (triV (VY i) (VZ i) h)}.ncard =
      bk i (j + nT i + 1) := by
  classical
  refine Eq.trans ?_ (card_vtype_real hi hj)
  refine Eq.trans ?_
    (ncard_subtype fun σ => (jV i σ = j ∧ trV i σ = true) ∧ realV i σ = true)
  refine congrArg Set.ncard (Set.ext fun h => ?_)
  show (_ ∧ _) ↔ (_ ∧ _)
  rw [triV_mem_iff hi hj h, rho_triV_iff h5 hi h]

/-! ### The centralizers -/

open Classical in
theorem natCard_centralizer (y : M23) :
    Nat.card (Subgroup.centralizer ({y} : Set M23)) =
      ((Finset.univ.filter (· ∈ M23)).filter fun σ : P23 => σ * y = y * σ).card := by
  classical
  have e : ((Subgroup.centralizer ({y} : Set M23) : Subgroup M23) : Set M23) =
      {h : M23 | (h : P23) * y = y * h} := by
    ext h
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun hc => congrArg Subtype.val hc.eq, fun hc => Subtype.ext hc⟩
  rw [← ncard_subtype, ← e, ← Nat.card_coe_set_eq]
  rfl

open Classical in
theorem card_C_VY {i : ℕ} (hi : i < 14) :
    Nat.card (Subgroup.centralizer ({VY i} : Set M23)) = cenCounts.getD (yIdx.getD i 0) 0 := by
  rw [natCard_centralizer]
  exact card_cen_vy hi

theorem card_C_VZ_pair {i : ℕ} (hi : i < 5) :
    Nat.card (Subgroup.centralizer ({VZ i} : Set M23)) = cenCounts.getD (yIdx.getD i 0) 0 := by
  classical
  rw [natCard_centralizer, ← card_cen_vy (by omega)]
  refine congrArg Finset.card (Finset.filter_congr fun σ _ => ?_)
  show σ * vz i = vz i * σ ↔ σ * vy i = vy i * σ
  rw [vz_eq_inv hi]
  exact Commute.inv_right_iff

theorem card_C_VZ {i : ℕ} (h5 : 5 ≤ i) (hi : i < 14) :
    Nat.card (Subgroup.centralizer ({VZ i} : Set M23)) = cenCounts.getD (zIdx.getD i 0) 0 := by
  classical
  rw [natCard_centralizer]
  have e : cenL.getD (zIdx.getD i 0) #[] = arr (vz i) := by
    rw [cenL_getD (zIdx_lt h5 hi), ← code_vz_idx h5 hi, digs_code]
  refine Eq.trans ?_ (card_commutes (zIdx_lt h5 hi))
  refine congrArg Finset.card (Finset.filter_congr fun σ _ => ?_)
  rw [e, commutes_arr]
  exact Iff.rfl

/-- `|C(y)| |C(z)|` for the search `i`. -/
def Kc (i : ℕ) : ℕ :=
  cenCounts.getD (yIdx.getD i 0) 0 *
    cenCounts.getD (if i < 5 then yIdx.getD i 0 else zIdx.getD i 0) 0

theorem card_C_mul {i : ℕ} (hi : i < 14) :
    Nat.card (Subgroup.centralizer ({VY i} : Set M23)) *
      Nat.card (Subgroup.centralizer ({VZ i} : Set M23)) = Kc i := by
  by_cases h5 : i < 5
  · simp only [Kc, h5, ↓reduceIte]
    rw [card_C_VY hi, card_C_VZ_pair h5]
  · simp only [Kc, h5, ↓reduceIte]
    rw [card_C_VY hi, card_C_VZ (by omega) hi]

theorem Kc_pos' : (List.range 14).all (fun i => Nat.blt 0 (Kc i)) = true := by decide +kernel

theorem Kc_pos {i : ℕ} (hi : i < 14) : 0 < Kc i := nat_blt_iff.mp (all_range Kc_pos' hi)

/-! ### The counts of classes -/

/-- `|C(y)| |C(z)|` times the size of the Nielsen class is the number of elements `h`. -/
theorem ncard_NiIn_V {i : ℕ} (hi : i < 14) {j : ℕ} (hj : j < nT i) :
    Kc i * (NiIn (rcl (c1 i j)) (ConjClasses.mk (VY i)) (ConjClasses.mk (VZ i))).ncard =
      bk i j + bk i (j + nT i + 1) := by
  have h := ncard_search (y := VY i) (z := VZ i) (rcl (c1 i j)) (fun _ => True)
  simp only [and_true, Set.ofPred_mem_eq] at h
  rw [card_C_mul hi, ncard_Ni_V hi hj] at h
  exact h.symm

theorem ncard_real_pair_V {i : ℕ} (hi : i < 5) {j : ℕ} (hj : j < nT i) :
    Kc i * {x ∈ NiIn (rcl (c1 i j)) (ConjClasses.mk (VY i)) (ConjClasses.mk (VZ i)) |
      kappaCls x = x}.ncard = bk i (j + nT i + 1) := by
  have h := ncard_search (y := VY i) (z := VZ i) (rcl (c1 i j)) (fun x => kappaCls x = x)
  rw [card_C_mul (by omega), ncard_Ni_real_pair hi hj] at h
  exact h.symm

theorem ncard_real_rat_V {i : ℕ} (h5 : 5 ≤ i) (hi : i < 14) {j : ℕ} (hj : j < nT i) :
    Kc i * {x ∈ NiIn (rcl (c1 i j)) (ConjClasses.mk (VY i)) (ConjClasses.mk (VZ i)) |
      rhoCls x = x}.ncard = bk i (j + nT i + 1) := by
  have h := ncard_search (y := VY i) (z := VZ i) (rcl (c1 i j)) (fun x => rhoCls x = x)
  rw [card_C_mul hi, ncard_Ni_real_rat h5 hi hj] at h
  exact h.symm

theorem passport_pair {i : ℕ} (hi : i < 5) {j : ℕ} (hj : j < nT i)
    {C₁ C₂ C₃ : ConjClasses M23} (e1 : rcl (c1 i j) = C₁) (e2 : ConjClasses.mk (VY i) = C₂)
    (e3 : ConjClasses.mk (VZ i) = C₃) {n r : ℕ}
    (hn : Kc i * n = bk i j + bk i (j + nT i + 1)) (hr : Kc i * r = bk i (j + nT i + 1)) :
    (NiIn C₁ C₂ C₃).ncard = n ∧ {x ∈ NiIn C₁ C₂ C₃ | kappaCls x = x}.ncard = r := by
  subst e1 e2 e3
  have hK := Kc_pos (show i < 14 by omega)
  exact ⟨Nat.eq_of_mul_eq_mul_left hK ((ncard_NiIn_V (by omega) hj).trans hn.symm),
    Nat.eq_of_mul_eq_mul_left hK ((ncard_real_pair_V hi hj).trans hr.symm)⟩

theorem passport_rat {i : ℕ} (h5 : 5 ≤ i) (hi : i < 14) {j : ℕ} (hj : j < nT i)
    {C₁ C₂ C₃ : ConjClasses M23} (e1 : rcl (c1 i j) = C₁) (e2 : ConjClasses.mk (VY i) = C₂)
    (e3 : ConjClasses.mk (VZ i) = C₃) {n r : ℕ}
    (hn : Kc i * n = bk i j + bk i (j + nT i + 1)) (hr : Kc i * r = bk i (j + nT i + 1)) :
    (NiIn C₁ C₂ C₃).ncard = n ∧ {x ∈ NiIn C₁ C₂ C₃ | rhoCls x = x}.ncard = r := by
  subst e1 e2 e3
  have hK := Kc_pos hi
  exact ⟨Nat.eq_of_mul_eq_mul_left hK ((ncard_NiIn_V hi hj).trans hn.symm),
    Nat.eq_of_mul_eq_mul_left hK ((ncard_real_rat_V h5 hi hj).trans hr.symm)⟩

/-! ### The irrational classes -/

/-- The class 7A: the class of the representative `rep 5`, of order 7. -/
def C7A : ConjClasses M23 := ConjClasses.mk ⟨rep 5, rep_mem (by norm_num)⟩

/-- The class 7B: the class of the inverse of `rep 5`. -/
def C7B : ConjClasses M23 := ConjClasses.mk (⟨rep 5, rep_mem (by norm_num)⟩ : M23)⁻¹

/-- The class 11A: the class of the representative `rep 6`, of order 11. -/
def C11A : ConjClasses M23 := ConjClasses.mk ⟨rep 6, rep_mem (by norm_num)⟩

/-- The class 11B: the class of the inverse of `rep 6`. -/
def C11B : ConjClasses M23 := ConjClasses.mk (⟨rep 6, rep_mem (by norm_num)⟩ : M23)⁻¹

/-- The class 14A: the class of the representative `rep 7`, of order 14. -/
def C14A : ConjClasses M23 := ConjClasses.mk ⟨rep 7, rep_mem (by norm_num)⟩

/-- The class 14B: the class of the inverse of `rep 7`. -/
def C14B : ConjClasses M23 := ConjClasses.mk (⟨rep 7, rep_mem (by norm_num)⟩ : M23)⁻¹

/-- The class 15A: the class of the representative `rep 8`, of order 15. -/
def C15A : ConjClasses M23 := ConjClasses.mk ⟨rep 8, rep_mem (by norm_num)⟩

/-- The class 15B: the class of the inverse of `rep 8`. -/
def C15B : ConjClasses M23 := ConjClasses.mk (⟨rep 8, rep_mem (by norm_num)⟩ : M23)⁻¹

/-- The classes of `y` in the fourteen searches. -/
def c2L : List (ConjClasses M23) :=
  [C7A, C11A, C14A, C15A, C23A, C8A, C4A, C5A, C5A, C5A, C6A, C6A, C4A, C4A]

/-- The classes of `z` in the fourteen searches. -/
def c3L : List (ConjClasses M23) :=
  [C7B, C11B, C14B, C15B, C23B, C8A, C8A, C5A, C6A, C8A, C6A, C8A, C5A, C6A]

theorem VY_eq_of_code {i : ℕ} {x : M23} (h : (vecY.getD i idPair).1 = code (x : P23)) :
    VY i = x :=
  Subtype.ext (code_injective (by show code (vy i) = _; rw [code_vy, h]))

theorem VZ_eq_of_code {i : ℕ} {x : M23} (h : (vecZ.getD i idPair).1 = code (x : P23)) :
    VZ i = x :=
  Subtype.ext (code_injective (by show code (vz i) = _; rw [code_vz, h]))

theorem VY_four : VY 4 = G₂ :=
  VY_eq_of_code (by show _ = code g₂; rw [code_g₂]; decide +kernel)

theorem mk_VY_eq {i : ℕ} (hi : i < 14) : ConjClasses.mk (VY i) = c2L.getD i C2A := by
  interval_cases i
  · rw [VY_eq_of_code (x := ⟨rep 5, rep_mem (by norm_num)⟩) (by rw [code_rep]; decide +kernel)]
    rfl
  · rw [VY_eq_of_code (x := ⟨rep 6, rep_mem (by norm_num)⟩) (by rw [code_rep]; decide +kernel)]
    rfl
  · rw [VY_eq_of_code (x := ⟨rep 7, rep_mem (by norm_num)⟩) (by rw [code_rep]; decide +kernel)]
    rfl
  · rw [VY_eq_of_code (x := ⟨rep 8, rep_mem (by norm_num)⟩) (by rw [code_rep]; decide +kernel)]
    rfl
  · rw [VY_four]
    rfl
  all_goals first
    | (rw [VY_eq_of_code (x := Rep 4) (by rw [Rep, code_rep]; decide +kernel)]; rfl)
    | (rw [VY_eq_of_code (x := Rep 1) (by rw [Rep, code_rep]; decide +kernel)]; rfl)
    | (rw [VY_eq_of_code (x := Rep 2) (by rw [Rep, code_rep]; decide +kernel)]; rfl)
    | (rw [VY_eq_of_code (x := Rep 3) (by rw [Rep, code_rep]; decide +kernel)]; rfl)

theorem mk_VZ_eq {i : ℕ} (hi : i < 14) : ConjClasses.mk (VZ i) = c3L.getD i C2A := by
  by_cases h5 : i < 5
  · rw [VZ_eq_inv h5]
    have e := mk_VY_eq (show i < 14 by omega)
    interval_cases i
    · rw [VY_eq_of_code (x := ⟨rep 5, rep_mem (by norm_num)⟩) (by rw [code_rep]; decide +kernel)]
      rfl
    · rw [VY_eq_of_code (x := ⟨rep 6, rep_mem (by norm_num)⟩) (by rw [code_rep]; decide +kernel)]
      rfl
    · rw [VY_eq_of_code (x := ⟨rep 7, rep_mem (by norm_num)⟩) (by rw [code_rep]; decide +kernel)]
      rfl
    · rw [VY_eq_of_code (x := ⟨rep 8, rep_mem (by norm_num)⟩) (by rw [code_rep]; decide +kernel)]
      rfl
    · rw [VY_four]
      exact C23B_eq_mk_inv.symm
  · interval_cases i
    all_goals first
      | (rw [VZ_eq_of_code (x := Rep 4) (by rw [Rep, code_rep]; decide +kernel)]; rfl)
      | (rw [VZ_eq_of_code (x := Rep 2) (by rw [Rep, code_rep]; decide +kernel)]; rfl)
      | (rw [VZ_eq_of_code (x := Rep 3) (by rw [Rep, code_rep]; decide +kernel)]; rfl)

/-! ### The theorems -/

/-- A three-point class vector, with the size of its inner Nielsen class of generating triples
with product one and the number of these classes fixed by complex conjugation. -/
structure Passport where
  C₁ : ConjClasses M23
  C₂ : ConjClasses M23
  C₃ : ConjClasses M23
  size : ℕ
  real : ℕ

/-- The 27 rational class vectors, as in `data/m23_three_point_nielsen.json`. -/
def rationalPassports : List Passport :=
  [⟨C2A, C8A, C8A, 28, 0⟩, ⟨C3A, C4A, C8A, 54, 0⟩, ⟨C3A, C5A, C5A, 30, 0⟩, ⟨C3A, C5A, C6A, 70, 4⟩,
    ⟨C3A, C5A, C8A, 170, 0⟩, ⟨C3A, C6A, C6A, 120, 16⟩, ⟨C3A, C6A, C8A, 350, 0⟩,
    ⟨C3A, C8A, C8A, 568, 0⟩, ⟨C4A, C4A, C5A, 104, 2⟩, ⟨C4A, C4A, C6A, 192, 14⟩,
    ⟨C4A, C4A, C8A, 568, 0⟩, ⟨C4A, C5A, C5A, 396, 4⟩, ⟨C4A, C5A, C6A, 776, 22⟩,
    ⟨C4A, C5A, C8A, 1484, 0⟩, ⟨C4A, C6A, C6A, 1220, 56⟩, ⟨C4A, C6A, C8A, 2534, 0⟩,
    ⟨C4A, C8A, C8A, 4208, 0⟩, ⟨C5A, C5A, C5A, 972, 0⟩, ⟨C5A, C5A, C6A, 2178, 24⟩,
    ⟨C5A, C5A, C8A, 3288, 0⟩, ⟨C5A, C6A, C6A, 3416, 90⟩, ⟨C5A, C6A, C8A, 5666, 0⟩,
    ⟨C5A, C8A, C8A, 8816, 0⟩, ⟨C6A, C6A, C6A, 4860, 114⟩, ⟨C6A, C6A, C8A, 7940, 0⟩,
    ⟨C6A, C8A, C8A, 12584, 0⟩, ⟨C8A, C8A, C8A, 17760, 0⟩]

/-- The 30 conjugate-pair class vectors `(C, X, X⁻¹)`, as in
`data/m23_three_point_nielsen.json`. -/
def pairPassports : List Passport :=
  [⟨C2A, C7A, C7B, 0, 0⟩, ⟨C2A, C11A, C11B, 22, 4⟩, ⟨C2A, C14A, C14B, 17, 3⟩,
    ⟨C2A, C15A, C15B, 24, 2⟩, ⟨C2A, C23A, C23B, 7, 3⟩, ⟨C3A, C7A, C7B, 100, 8⟩,
    ⟨C3A, C11A, C11B, 344, 18⟩, ⟨C3A, C14A, C14B, 303, 15⟩, ⟨C3A, C15A, C15B, 264, 20⟩,
    ⟨C3A, C23A, C23B, 134, 16⟩, ⟨C4A, C7A, C7B, 995, 21⟩, ⟨C4A, C11A, C11B, 2390, 58⟩,
    ⟨C4A, C14A, C14B, 1879, 55⟩, ⟨C4A, C15A, C15B, 1480, 54⟩, ⟨C4A, C23A, C23B, 660, 42⟩,
    ⟨C5A, C7A, C7B, 1994, 22⟩, ⟨C5A, C11A, C11B, 4874, 54⟩, ⟨C5A, C14A, C14B, 3627, 37⟩,
    ⟨C5A, C15A, C15B, 3381, 43⟩, ⟨C5A, C23A, C23B, 1422, 32⟩, ⟨C6A, C7A, C7B, 3470, 40⟩,
    ⟨C6A, C11A, C11B, 6750, 96⟩, ⟨C6A, C14A, C14B, 4328, 102⟩, ⟨C6A, C15A, C15B, 3859, 103⟩,
    ⟨C6A, C23A, C23B, 1632, 72⟩, ⟨C8A, C7A, C7B, 4848, 0⟩, ⟨C8A, C11A, C11B, 9648, 0⟩,
    ⟨C8A, C14A, C14B, 5888, 0⟩, ⟨C8A, C15A, C15B, 5424, 0⟩, ⟨C8A, C23A, C23B, 2272, 0⟩]

/-- **[GM, §7], the rational class vectors.**  For three real branch points, the inner Nielsen
class of each of the 27 rational class vectors has the listed size, and the listed number of
its classes is fixed by complex conjugation. -/
theorem rationalPassports_spec : ∀ v ∈ rationalPassports,
    (NiIn v.C₁ v.C₂ v.C₃).ncard = v.size ∧
      {x ∈ NiIn v.C₁ v.C₂ v.C₃ | rhoCls x = x}.ncard = v.real := by
  intro v hv
  simp only [rationalPassports, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact passport_rat (i := 5) (j := 0) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 6) (j := 0) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 7) (j := 0) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 8) (j := 0) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 9) (j := 0) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 10) (j := 0) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 11) (j := 0) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 5) (j := 1) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 12) (j := 0) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 13) (j := 0) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 6) (j := 1) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 7) (j := 1) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 8) (j := 1) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 9) (j := 1) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 10) (j := 1) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 11) (j := 1) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 5) (j := 2) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 7) (j := 2) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 8) (j := 2) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 9) (j := 2) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 10) (j := 2) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 11) (j := 2) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 5) (j := 3) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 10) (j := 3) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 11) (j := 3) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 5) (j := 4) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_rat (i := 5) (j := 5) (by norm_num) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)

/-- **[GM, §7], the conjugate-pair class vectors.**  For `C` at `0` and `X`, `X⁻¹` at two
complex conjugate points, the inner Nielsen class of each of the 30 class vectors
`(C, X, X⁻¹)` has the listed size, and the listed number of its classes is fixed by complex
conjugation. -/
theorem pairPassports_spec : ∀ v ∈ pairPassports,
    (NiIn v.C₁ v.C₂ v.C₃).ncard = v.size ∧
      {x ∈ NiIn v.C₁ v.C₂ v.C₃ | kappaCls x = x}.ncard = v.real := by
  intro v hv
  simp only [pairPassports, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact passport_pair (i := 0) (j := 0) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 1) (j := 0) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 2) (j := 0) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 3) (j := 0) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 4) (j := 0) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 0) (j := 1) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 1) (j := 1) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 2) (j := 1) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 3) (j := 1) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 4) (j := 1) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 0) (j := 2) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 1) (j := 2) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 2) (j := 2) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 3) (j := 2) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 4) (j := 2) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 0) (j := 3) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 1) (j := 3) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 2) (j := 3) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 3) (j := 3) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 4) (j := 3) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 0) (j := 4) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 1) (j := 4) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 2) (j := 4) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 3) (j := 4) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 4) (j := 4) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 0) (j := 5) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 1) (j := 5) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 2) (j := 5) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 3) (j := 5) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)
  · exact passport_pair (i := 4) (j := 5) (by norm_num) (by decide +kernel) rfl
      (mk_VY_eq (by norm_num)) (mk_VZ_eq (by norm_num)) (by decide +kernel) (by decide +kernel)

/-- **[GM, §7].**  Of the 57 class vectors, one has no generating triple, `22` have covers but
no real one, and `34` have real covers. -/
theorem passports_census :
    (rationalPassports ++ pairPassports).length = 57 ∧
      ((rationalPassports ++ pairPassports).filter fun v => v.size = 0).length = 1 ∧
      ((rationalPassports ++ pairPassports).filter fun v => v.size ≠ 0 ∧ v.real = 0).length =
        22 ∧
      ((rationalPassports ++ pairPassports).filter fun v => v.real ≠ 0).length = 34 := by
  decide +kernel

/-- **[GM, §7].**  The class vector `(2A, 7A, 7B)` has no generating triple. -/
theorem ncard_2A_7A_7B : (NiIn C2A C7A C7B).ncard = 0 :=
  (pairPassports_spec ⟨C2A, C7A, C7B, 0, 0⟩ (by simp [pairPassports])).1

/-- **[GM, §7].**  The class vector `(2A, 14A, 14B)`: `17` covers, three of them real. -/
theorem ncard_2A_14A_14B :
    (NiIn C2A C14A C14B).ncard = 17 ∧ {x ∈ NiIn C2A C14A C14B | kappaCls x = x}.ncard = 3 :=
  pairPassports_spec ⟨C2A, C14A, C14B, 17, 3⟩ (by simp [pairPassports])

end Mathieu
