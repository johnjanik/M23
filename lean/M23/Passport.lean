/-
The Nielsen class `(2A, 23A, 23B)` of `M₂₃`.

Main results.

* `NiIn_eq`, `ncard_NiIn`: the inner Nielsen class of the three conjugacy classes of
  `g₁`, `g₂`, `g₃` consists of exactly seven classes of triples, represented by the seven
  rows `T 0, …, T 6` of [Janik26, Table 1].  This is the count `|Ni^in| = 7` of
  [HJLPPZ26, Section 3] and [Janik26, Section 2].
* `C2A_ne_C23A`, `C2A_ne_C23B`, `C23A_ne_C23B`: the three conjugacy classes are distinct;
  in particular `g₂` and `g₃` are not conjugate in `M₂₃`.

How the count is proved.  Let `(x, y, z)` be a triple in the Nielsen class.  After a
simultaneous conjugation `y = g₂`, and then `z = (x g₂)⁻¹`.

1. `x` is conjugate to `g₁`.  The 3795 conjugates of `g₁` are listed in `classTree`; the
   kernel checks that the list contains `g₁` and is closed under conjugation by `g₁` and
   `g₂` (`conj_g₁_mem_classTree`).
2. `x g₂` is conjugate to `g₃⁻¹`.  For full cycles this is decided by one membership
   test (`M23.Kit.Conj`).  The kernel runs the test on the 3795 candidates; 161 pass
   (`filter_check`).
3. The 161 are the conjugates of seven elements `aᵢ = kᵢ g₁ kᵢ⁻¹` by the 23 powers of
   `g₂` (`orbitL_eq`), where `kᵢ ∈ M₂₃` carries row `i` of Table 1 to `(aᵢ, g₂, ·)`.
   So every triple is conjugate to a row of Table 1 (`exhaust`).
4. Two rows are not conjugate: a conjugating element would yield a power of `g₂`
   carrying `aᵢ` to `aⱼ`, and the seven lists of 23 are disjoint (`distinct_core`).
5. Each row generates `M₂₃`: `g₂` is written as a word in `g₁` and `bᵢ`
   (`g₂_mem_closure`).

[Janik26] J. A. Janik, Real structure in the Nielsen class (2, 23A, 23B) of M23.
[HJLPPZ26] X. Huang, B. Jackson, K.-H. Lee, B. Poonen, R. Pries, S. Zhang, The Mathieu
group M23 is a Galois group over Q.
-/
import M23.Group
import M23.Nielsen
import M23.Kit.Lists
import M23.Data.Nielsen
import M23.Data.Involutions

namespace Mathieu

open M23.Kit M23.Data Nielsen

/-! ### Table 1 -/

theorem bL_ok : bL.all (fun e => isInvPair e.1 e.2) = true := by decide +kernel
theorem cL_ok : cL.all (fun e => isInvPair e.1 e.2) = true := by decide +kernel
theorem kL_ok : kL.all (fun e => isInvPair e.1 e.2) = true := by decide +kernel
theorem mL_ok : mL.all (fun e => isInvPair e.1 e.2) = true := by decide +kernel

/-- The 23-cycle in the second column of row `i` of [Janik26, Table 1]. -/
def b (i : Fin 7) : P23 := permAt bL bL_ok i

/-- The 23-cycle in the third column of row `i` of [Janik26, Table 1]. -/
def c (i : Fin 7) : P23 := permAt cL cL_ok i

/-- An element of `M₂₃` conjugating `b i` to `g₂`. -/
def k (i : Fin 7) : P23 := permAt kL kL_ok i

/-- An element of `M₂₃` conjugating `c i` to `g₃`. -/
def m (i : Fin 7) : P23 := permAt mL mL_ok i

@[codes] theorem code_b (i : Fin 7) : code (b i) = (bL.getD i idPair).1 := code_permAt _ _ _
@[codes] theorem code_b_inv (i : Fin 7) : code (b i)⁻¹ = (bL.getD i idPair).2 :=
  code_permAt_inv _ _ _
@[codes] theorem code_c (i : Fin 7) : code (c i) = (cL.getD i idPair).1 := code_permAt _ _ _
@[codes] theorem code_c_inv (i : Fin 7) : code (c i)⁻¹ = (cL.getD i idPair).2 :=
  code_permAt_inv _ _ _
@[codes] theorem code_k (i : Fin 7) : code (k i) = (kL.getD i idPair).1 := code_permAt _ _ _
@[codes] theorem code_k_inv (i : Fin 7) : code (k i)⁻¹ = (kL.getD i idPair).2 :=
  code_permAt_inv _ _ _
@[codes] theorem code_m (i : Fin 7) : code (m i) = (mL.getD i idPair).1 := code_permAt _ _ _
@[codes] theorem code_m_inv (i : Fin 7) : code (m i)⁻¹ = (mL.getD i idPair).2 :=
  code_permAt_inv _ _ _

/-- The fourteen permutations are the ones printed in [Janik26, Table 1]. -/
theorem table_as_printed :
    (List.range 7).all (fun i =>
      printed (bL.getD i idPair).1 (bCycles.getD i []) &&
        printed (cL.getD i idPair).1 (cCycles.getD i [])) = true := by
  decide +kernel

theorem g₁_mul_b_mul_c (i : Fin 7) : g₁ * b i * c i = 1 := by
  fin_cases i <;> by_codes

theorem b_mem (i : Fin 7) : b i ∈ M23 := by fin_cases i <;> mem_M23
theorem c_mem (i : Fin 7) : c i ∈ M23 := by fin_cases i <;> mem_M23
theorem k_mem (i : Fin 7) : k i ∈ M23 := by fin_cases i <;> mem_M23
theorem m_mem (i : Fin 7) : m i ∈ M23 := by fin_cases i <;> mem_M23

theorem k_conj (i : Fin 7) : k i * b i * (k i)⁻¹ = g₂ := by fin_cases i <;> by_codes
theorem m_conj (i : Fin 7) : m i * c i * (m i)⁻¹ = g₃ := by fin_cases i <;> by_codes

/-! ### The conjugacy class of `g₁` -/

theorem classTree_g₁ : classTree.mem c1 = true := by decide +kernel

theorem classTree_closed₁ :
    classTree.all (fun y => classTree.mem (conjBy (c1, c1inv) y)) = true := by
  decide +kernel

theorem classTree_closed₂ :
    classTree.all (fun y => classTree.mem (conjBy (c2, c2inv) y)) = true := by
  decide +kernel

/-- Every conjugate of `g₁` in `M₂₃` is in the list. -/
theorem conj_g₁_mem_classTree {h : P23} (hh : h ∈ M23) :
    code (h * g₁ * h⁻¹) ∈ classTree.toList := by
  refine conj_mem_tree (S := {g₁, g₂}) ?_ ?_ hh
  · rw [code_g₁]
    exact Tree.mem_spec classTree_g₁
  · rintro s (rfl | rfl)
    · rw [code_g₁, code_g₁_inv]
      exact classTree_closed₁
    · rw [code_g₂, code_g₂_inv]
      exact classTree_closed₂

/-! ### The candidates for the first entry -/

theorem dlog2_ok : isDlog c2 dlog2 = true := by decide +kernel
theorem dlog3inv_ok : isDlog c3inv dlog3inv = true := by decide +kernel

/-- The test that `x g₂` passes when it is conjugate to `g₃⁻¹` in `M₂₃`. -/
def survives (x : ℕ) : Bool := sift chain (canon dlog3inv (comp x c2))

/-- The code of `aᵢ = kᵢ g₁ kᵢ⁻¹`. -/
def aCode (i : ℕ) : ℕ := conjBy (kL.getD i idPair) c1

theorem aCode_eq (i : Fin 7) : aCode i = code (k i * g₁ * (k i)⁻¹) := by
  simp only [codes]
  rfl

/-- Of the 3795 conjugates of `g₁`, the ones passing the test are in the list `orbitL`. -/
theorem filter_check :
    classTree.all (fun x => !survives x || memNat x orbitL) = true := by
  decide +kernel

/-- The list `orbitL` consists of the conjugates of the `aᵢ` by the powers of `g₂`. -/
theorem orbitL_eq :
    orbitL = (List.range 7).flatMap fun i => conjOrbit (c2, c2inv) 23 (aCode i) := by
  decide +kernel

/-- The seven lists of conjugates are disjoint. -/
theorem distinct_check :
    (List.range 7).all (fun i => (List.range 7).all fun j =>
      Nat.beq i j || !memNat (aCode j) (conjOrbit (c2, c2inv) 23 (aCode i))) = true := by
  decide +kernel

theorem g₂_pow : g₂ ^ 23 = 1 := by by_codes

/-- A triple `(x, g₂, (x g₂)⁻¹)` in the Nielsen class is conjugate to a row of Table 1. -/
theorem exhaust_core {x : P23} (hx : ∃ h ∈ M23, h * g₁ * h⁻¹ = x)
    (hc : ∃ h ∈ M23, h * g₃⁻¹ * h⁻¹ = x * g₂) :
    ∃ i : Fin 7, ∃ h ∈ M23, h * g₁ * h⁻¹ = x ∧ h * b i * h⁻¹ = g₂ := by
  obtain ⟨h, hh, rfl⟩ := hx
  have h1 := conj_g₁_mem_classTree hh
  obtain ⟨τ, hτ, hcode, -⟩ := exists_canon_of_conj (H := M23) (M23.inv_mem g₃_mem)
    (dlog := dlog3inv) (by rw [code_g₃_inv]; exact dlog3inv_ok) hc
  have e : code (h * g₁ * h⁻¹ * g₂) = comp (code (h * g₁ * h⁻¹)) c2 := by
    rw [code_mul, code_g₂]
  have h2 : survives (code (h * g₁ * h⁻¹)) = true := by
    show sift chain (canon dlog3inv (comp (code (h * g₁ * h⁻¹)) c2)) = true
    rw [← e, ← hcode]
    exact (mem_M23_iff τ).mp hτ
  have h3 := Tree.all_spec filter_check _ h1
  rw [h2] at h3
  simp only [Bool.not_true, Bool.false_or, memNat_iff] at h3
  rw [orbitL_eq, List.mem_flatMap] at h3
  obtain ⟨i, hi, h4⟩ := h3
  rw [List.mem_range] at hi
  rw [show aCode i = aCode ((⟨i, hi⟩ : Fin 7) : ℕ) from rfl, aCode_eq, ← code_g₂,
    ← code_g₂_inv, mem_conjOrbit] at h4
  obtain ⟨n, -, h6⟩ := h4
  have h7 := code_injective h6
  refine ⟨⟨i, hi⟩, g₂ ^ n * k ⟨i, hi⟩, M23.mul_mem (M23.pow_mem g₂_mem n) (k_mem _), ?_, ?_⟩
  · rw [h7]
    group
  · calc g₂ ^ n * k ⟨i, hi⟩ * b ⟨i, hi⟩ * (g₂ ^ n * k ⟨i, hi⟩)⁻¹
        = g₂ ^ n * (k ⟨i, hi⟩ * b ⟨i, hi⟩ * (k ⟨i, hi⟩)⁻¹) * (g₂ ^ n)⁻¹ := by group
      _ = g₂ := by
        rw [k_conj]
        group

/-- An element of `Sym(23)` carrying one row of Table 1 to another fixes the row. -/
theorem distinct_core {i j : Fin 7} {h : P23} (h1 : h * g₁ * h⁻¹ = g₁)
    (h2 : h * b i * h⁻¹ = b j) : i = j := by
  have hc : k j * h * (k i)⁻¹ * g₂ * (k j * h * (k i)⁻¹)⁻¹ = g₂ := by
    calc k j * h * (k i)⁻¹ * g₂ * (k j * h * (k i)⁻¹)⁻¹
        = k j * h * (k i)⁻¹ * (k i * b i * (k i)⁻¹) * (k j * h * (k i)⁻¹)⁻¹ := by rw [k_conj]
      _ = k j * (h * b i * h⁻¹) * (k j)⁻¹ := by group
      _ = g₂ := by rw [h2, k_conj]
  have hcomm : k j * h * (k i)⁻¹ * g₂ = g₂ * (k j * h * (k i)⁻¹) := by
    calc k j * h * (k i)⁻¹ * g₂
        = k j * h * (k i)⁻¹ * g₂ * (k j * h * (k i)⁻¹)⁻¹ * (k j * h * (k i)⁻¹) := by group
      _ = g₂ * (k j * h * (k i)⁻¹) := by rw [hc]
  obtain ⟨n, hn⟩ := commute_full_cycle (dlog := dlog2) (by rw [code_g₂]; exact dlog2_ok) hcomm
  have h3 : k j * h * (k i)⁻¹ * (k i * g₁ * (k i)⁻¹) * (k j * h * (k i)⁻¹)⁻¹
      = k j * g₁ * (k j)⁻¹ := by
    calc k j * h * (k i)⁻¹ * (k i * g₁ * (k i)⁻¹) * (k j * h * (k i)⁻¹)⁻¹
        = k j * (h * g₁ * h⁻¹) * (k j)⁻¹ := by group
      _ = k j * g₁ * (k j)⁻¹ := by rw [h1]
  rw [hn, pow_eq_pow_mod n g₂_pow] at h3
  have h5 : aCode j ∈ conjOrbit (c2, c2inv) 23 (aCode i) := by
    rw [aCode_eq i, aCode_eq j, ← code_g₂, ← code_g₂_inv, mem_conjOrbit]
    exact ⟨n % 23, Nat.mod_lt _ (by norm_num), by rw [h3]⟩
  have h6 := all_range (all_range distinct_check i.isLt) j.isLt
  rw [memNat_iff.mpr h5] at h6
  simp only [Bool.not_true, Bool.or_false, nat_beq_iff] at h6
  exact Fin.ext h6

/-! ### Generation -/

theorem gen_check :
    (List.range 7).all (fun i => memPair (c2, c2inv)
      (run (genProgs.getD i []) [idPair, (c1, c1inv), bL.getD i idPair])) = true := by
  decide +kernel

/-- `g₂` is a product of `g₁`, `b i` and their inverses. -/
theorem g₂_mem_closure (i : Fin 7) : g₂ ∈ Subgroup.closure {g₁, b i} := by
  have h := all_range gen_check i.isLt
  rw [memPair_iff] at h
  have hv : ∀ e ∈ [idPair, (c1, c1inv), bL.getD i idPair],
      Valid (Subgroup.closure {g₁, b i}) e := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact valid_idPair _
    · exact ⟨g₁, Subgroup.subset_closure (by simp), isPairOf_ofPair _ _ _⟩
    · exact ⟨b i, Subgroup.subset_closure (by simp), isPairOf_permAt _ _ _⟩
  obtain ⟨σ, hσ, hp⟩ := run_valid _ _ hv _ h
  have e : σ = g₂ := hp.injective (isPairOf_ofPair _ _ _)
  exact e ▸ hσ

/-! ### The Nielsen class -/

/-- `g₁` as an element of the group `M₂₃`. -/
abbrev G₁ : M23 := ⟨g₁, g₁_mem⟩

/-- `g₂` as an element of the group `M₂₃`. -/
abbrev G₂ : M23 := ⟨g₂, g₂_mem⟩

/-- `g₃` as an element of the group `M₂₃`. -/
abbrev G₃ : M23 := ⟨g₃, g₃_mem⟩

/-- The conjugacy class of the involution `g₁`. -/
def C2A : ConjClasses M23 := ConjClasses.mk G₁

/-- The conjugacy class of the 23-cycle `g₂`. -/
def C23A : ConjClasses M23 := ConjClasses.mk G₂

/-- The conjugacy class of the 23-cycle `g₃`. -/
def C23B : ConjClasses M23 := ConjClasses.mk G₃

/-- Row `i` of [Janik26, Table 1]: the triple `(g₁, bᵢ, cᵢ)`. -/
def T (i : Fin 7) : Triple M23 := ⟨G₁, ⟨b i, b_mem i⟩, ⟨c i, c_mem i⟩⟩

/-- Conjugacy in the group `M₂₃`, in terms of permutations. -/
theorem mk_eq_mk_iff {x y : M23} :
    ConjClasses.mk x = ConjClasses.mk y ↔ ∃ h ∈ M23, h * (x : P23) * h⁻¹ = y := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, u.2, congrArg Subtype.val hu⟩
  · rintro ⟨h, hh, e⟩
    exact ⟨⟨h, hh⟩, Subtype.ext e⟩

/-- Three elements of a subgroup `H` generate `H` as a group as soon as they generate a
subgroup of `Sym(23)` containing `H`. -/
theorem closure_eq_top_of {H : Subgroup P23} {x y z : H}
    (h : H ≤ Subgroup.closure {(x : P23), (y : P23), (z : P23)}) :
    Subgroup.closure {x, y, z} = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hw : (w : P23) ∈ Subgroup.closure {(x : P23), (y : P23), (z : P23)} := h w.2
  have him : ({(x : P23), (y : P23), (z : P23)} : Set P23) = H.subtype '' {x, y, z} := by
    simp [Set.image_insert_eq]
  rw [him, ← MonoidHom.map_closure, Subgroup.mem_map] at hw
  obtain ⟨v, hv, hvw⟩ := hw
  have e : v = w := Subtype.ext hvw
  exact e ▸ hv

/-- The rows of Table 1 are in the Nielsen class. -/
theorem T_mem (i : Fin 7) : T i ∈ Ni C2A C23A C23B := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · exact mk_eq_mk_iff.mpr ⟨k i, k_mem i, k_conj i⟩
  · exact mk_eq_mk_iff.mpr ⟨m i, m_mem i, m_conj i⟩
  · exact Subtype.ext (g₁_mul_b_mul_c i)
  · apply closure_eq_top_of
    show M23 ≤ Subgroup.closure {g₁, b i, c i}
    have hsub : Subgroup.closure {g₁, b i} ≤ Subgroup.closure {g₁, b i, c i} :=
      Subgroup.closure_mono (by
        rintro x (rfl | rfl)
        · simp
        · simp)
    rw [M23, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact hsub (g₂_mem_closure i)

/-- Every triple in the Nielsen class is conjugate to a row of Table 1. -/
theorem exhaust {t : Triple M23} (ht : t ∈ Ni C2A C23A C23B) : ∃ i, cls t = cls (T i) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := ht
  obtain ⟨u, hu, hub⟩ := mk_eq_mk_iff.mp h2
  obtain ⟨v, hv, hva⟩ := mk_eq_mk_iff.mp h1.symm
  obtain ⟨w, hw, hwc⟩ := mk_eq_mk_iff.mp h3.symm
  have hp : (t.a : P23) * t.b * t.c = 1 := congrArg Subtype.val h4
  have hab : (t.a : P23) * t.b = (t.c : P23)⁻¹ := eq_inv_of_mul_eq_one_left hp
  have hx1 : ∃ h ∈ M23, h * g₁ * h⁻¹ = u * t.a * u⁻¹ :=
    ⟨u * v, M23.mul_mem hu hv, by
      rw [← hva]
      group⟩
  have hx2 : ∃ h ∈ M23, h * g₃⁻¹ * h⁻¹ = u * t.a * u⁻¹ * g₂ := by
    refine ⟨u * w, M23.mul_mem hu hw, ?_⟩
    calc u * w * g₃⁻¹ * (u * w)⁻¹ = u * (w * g₃ * w⁻¹)⁻¹ * u⁻¹ := by group
      _ = u * ((t.a : P23) * t.b) * u⁻¹ := by rw [hwc, hab]
      _ = u * t.a * u⁻¹ * (u * t.b * u⁻¹) := by group
      _ = u * t.a * u⁻¹ * g₂ := by rw [hub]
  obtain ⟨i, h, hh, e1, e2⟩ := exhaust_core hx1 hx2
  refine ⟨i, ?_⟩
  symm
  rw [cls_eq_iff]
  refine ⟨⟨u⁻¹ * h, M23.mul_mem (M23.inv_mem hu) hh⟩, ?_⟩
  have ea : u⁻¹ * h * g₁ * (u⁻¹ * h)⁻¹ = t.a := by
    calc u⁻¹ * h * g₁ * (u⁻¹ * h)⁻¹ = u⁻¹ * (h * g₁ * h⁻¹) * u := by group
      _ = t.a := by
        rw [e1]
        group
  have eb : u⁻¹ * h * b i * (u⁻¹ * h)⁻¹ = t.b := by
    calc u⁻¹ * h * b i * (u⁻¹ * h)⁻¹ = u⁻¹ * (h * b i * h⁻¹) * u := by group
      _ = u⁻¹ * (u * t.b * u⁻¹) * u := by rw [e2, hub]
      _ = t.b := by group
  have ec : u⁻¹ * h * c i * (u⁻¹ * h)⁻¹ = t.c := by
    have e3 : c i = (g₁ * b i)⁻¹ := eq_inv_of_mul_eq_one_right (g₁_mul_b_mul_c i)
    have e4 : (t.c : P23) = ((t.a : P23) * t.b)⁻¹ := eq_inv_of_mul_eq_one_right hp
    rw [e4, ← ea, ← eb, e3]
    group
  exact Triple.ext (Subtype.ext ea) (Subtype.ext eb) (Subtype.ext ec)

/-- Different rows of Table 1 are not conjugate. -/
theorem cls_T_injective : Function.Injective fun i => cls (T i) := by
  intro i j hij
  obtain ⟨h, hh⟩ := cls_eq_iff.mp hij
  have ha : (h : P23) * g₁ * (h : P23)⁻¹ = g₁ :=
    congrArg (fun t : Triple M23 => (t.a : P23)) hh
  have hb : (h : P23) * b i * (h : P23)⁻¹ = b j :=
    congrArg (fun t : Triple M23 => (t.b : P23)) hh
  exact distinct_core ha hb

/-- **The Nielsen class.**  The inner Nielsen class `(2A, 23A, 23B)` of `M₂₃` consists of
the classes of the seven rows of [Janik26, Table 1]. -/
theorem NiIn_eq : NiIn C2A C23A C23B = Set.range fun i => cls (T i) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨i, hi⟩ := exhaust ht
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨T i, T_mem i, rfl⟩

/-- **`|Ni^in(2A, 23A, 23B)| = 7`.** -/
theorem ncard_NiIn : (NiIn C2A C23A C23B).ncard = 7 := by
  rw [NiIn_eq, ← Set.image_univ, Set.ncard_image_of_injective _ cls_T_injective,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### The three conjugacy classes are distinct -/

theorem g₂_sq_ne : g₂ * g₂ ≠ 1 := by
  intro h
  have := congrArg M23.Kit.code h
  simp only [codes] at this
  revert this
  decide +kernel

theorem g₃_sq_ne : g₃ * g₃ ≠ 1 := by
  intro h
  have := congrArg M23.Kit.code h
  simp only [codes] at this
  revert this
  decide +kernel

theorem sq_conj_g₁ (u : P23) : u * g₁ * u⁻¹ * (u * g₁ * u⁻¹) = 1 := by
  calc u * g₁ * u⁻¹ * (u * g₁ * u⁻¹) = u * (g₁ * g₁) * u⁻¹ := by group
    _ = 1 := by
      rw [g₁_mul_self]
      group

theorem C2A_ne_C23A : C2A ≠ C23A := by
  intro h
  obtain ⟨u, -, hu⟩ := mk_eq_mk_iff.mp h
  have hu' : u * g₁ * u⁻¹ = g₂ := hu
  have h2 := sq_conj_g₁ u
  rw [hu'] at h2
  exact g₂_sq_ne h2

theorem C2A_ne_C23B : C2A ≠ C23B := by
  intro h
  obtain ⟨u, -, hu⟩ := mk_eq_mk_iff.mp h
  have hu' : u * g₁ * u⁻¹ = g₃ := hu
  have h2 := sq_conj_g₁ u
  rw [hu'] at h2
  exact g₃_sq_ne h2

theorem not_conj_check : sift chain (canon dlog2 c3) = false := by decide +kernel

/-- `g₂` and `g₃` are not conjugate in `M₂₃`: the classes `23A` and `23B` are distinct. -/
theorem C23A_ne_C23B : C23A ≠ C23B := by
  intro h
  obtain ⟨u, hu, e⟩ := mk_eq_mk_iff.mp h
  obtain ⟨τ, hτ, hcode, -⟩ := exists_canon_of_conj (H := M23) g₂_mem (dlog := dlog2)
    (by rw [code_g₂]; exact dlog2_ok) ⟨u, hu, e⟩
  rw [mem_M23_iff, hcode, code_g₃, not_conj_check] at hτ
  cases hτ

end Mathieu
