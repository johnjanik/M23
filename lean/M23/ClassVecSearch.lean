/-
The fourteen searches of Result F: their entries, the real tests, and the buckets of the
compiled count.

* `rhoCls`: complex conjugation on classes of triples for three real branch points, with the
  base point on the real segment between the first two; `rhoCls_cls_iff`: a class with product
  one is fixed exactly when some element inverts its first two entries.
* The entries `vy i`, `vz i`, `vu i` of the search `i` lie in `M₂₃`; `vy i` is one of the
  elements of `cenL`, so its centralizer has the order of the compiled count `cen_eq`, and the
  list `cenP i 0, cenP i 1, …` is that centralizer (`mem_cen_iff`).
* `kappa_triV_iff`, `rho_triV_iff`: the class of a triple `triV y z h` has a real structure
  exactly when one of the candidates of the compiled test inverts `y (h z h⁻¹)`.
* `vb_eq`: the bucket of `σ` in the compiled count, in terms of the cycle type of
  `vy i (σ vz i σ⁻¹)`, the transitivity of `⟨vy i, σ vz i σ⁻¹⟩` and the real test.

Everything here is checked by the kernel.  Some theorems depend on the compiled counts
`cen_eq` (the orders of the centralizers, through `card_commutes`) and `census_eq` (the classes
3A, …, 8A are determined by their cycle types); the audit lists them.
-/
import M23.ClassVecTheory
import M23.Kit.Orbit
import M23.Data.ClassVec
import M23.Sylow
import M23.Even

namespace Nielsen

variable {G : Type*} [Group G]

namespace Triple

/-- Complex conjugation on triples, for three real branch points and a real base point between
the first two: it inverts the loops around these two points,
`(a, b, c) ↦ (a⁻¹, b⁻¹, b c⁻¹ b⁻¹)`. -/
def rho (t : Triple G) : Triple G := ⟨t.a⁻¹, t.b⁻¹, t.b * t.c⁻¹ * t.b⁻¹⟩

theorem rho_conj (h : G) (t : Triple G) : rho (conj h t) = conj h (rho t) := by
  ext <;> simp [rho, conj, mul_assoc]

end Triple

open Triple

/-- The map induced by `rho` on classes. -/
def rhoCls : Cls G → Cls G :=
  Quotient.map rho (by rintro t t' ⟨h, rfl⟩; exact ⟨h, (rho_conj h t).symm⟩)

@[simp] theorem rhoCls_cls (t : Triple G) : rhoCls (cls t) = cls (rho t) := rfl

/-- **Real classes for three real branch points.**  A class of triples with product one is
fixed by `rhoCls` exactly when some element inverts its first two entries. -/
theorem rhoCls_cls_iff {t : Triple G} (ht : t.prod = 1) :
    rhoCls (cls t) = cls t ↔ ∃ τ : G, τ * t.a * τ⁻¹ = t.a⁻¹ ∧ τ * t.b * τ⁻¹ = t.b⁻¹ := by
  rw [rhoCls_cls, eq_comm, cls_eq_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨τ, congrArg Triple.a hτ, congrArg Triple.b hτ⟩
  · rintro ⟨τ, ha, hb⟩
    refine ⟨τ, Triple.ext ha hb ?_⟩
    have hp : t.a * t.b * t.c = 1 := ht
    have hc : t.c = t.b⁻¹ * t.a⁻¹ := by
      calc t.c = (t.a * t.b)⁻¹ * (t.a * t.b * t.c) := by group
        _ = t.b⁻¹ * t.a⁻¹ := by rw [hp]; group
    have ha' : τ * t.a⁻¹ * τ⁻¹ = t.a := by
      calc τ * t.a⁻¹ * τ⁻¹ = (τ * t.a * τ⁻¹)⁻¹ := by group
        _ = t.a := by rw [ha]; group
    have hb' : τ * t.b⁻¹ * τ⁻¹ = t.b := by
      calc τ * t.b⁻¹ * τ⁻¹ = (τ * t.b * τ⁻¹)⁻¹ := by group
        _ = t.b := by rw [hb]; group
    show τ * t.c * τ⁻¹ = t.b * t.c⁻¹ * t.b⁻¹
    rw [hc]
    calc τ * (t.b⁻¹ * t.a⁻¹) * τ⁻¹ = (τ * t.b⁻¹ * τ⁻¹) * (τ * t.a⁻¹ * τ⁻¹) := by group
      _ = t.b * t.a := by rw [ha', hb']
      _ = t.b * (t.b⁻¹ * t.a⁻¹)⁻¹ * t.b⁻¹ := by group

end Nielsen

namespace Mathieu

open M23.Kit M23.Data M23.Native Nielsen Nielsen.Triple

/-! ### The real tests, in a group -/

/-- **Conjugate pairs.**  The class of `triV y y⁻¹ h` is fixed by `kappaCls` exactly when some
`h w` with `w` commuting with `y` inverts `p = y (h y⁻¹ h⁻¹)`, that is `p (h w) p = h w`. -/
theorem kappa_triV_iff_comm (y h : M23) :
    kappaCls (cls (triV y y⁻¹ h)) = cls (triV y y⁻¹ h) ↔
      ∃ w : M23, w * y = y * w ∧
        (y * (h * y⁻¹ * h⁻¹)) * (h * w) * (y * (h * y⁻¹ * h⁻¹)) = h * w := by
  set c := h * y⁻¹ * h⁻¹ with hc
  set p := y * c with hp
  rw [kappaCls_cls, cls_eq_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    have e1 : τ * (y * c)⁻¹⁻¹ * τ⁻¹ = (y * c)⁻¹ := congrArg Triple.a hτ
    have e3 : τ * y⁻¹ * τ⁻¹ = c := congrArg Triple.c hτ
    refine ⟨h⁻¹ * τ, ?_, ?_⟩
    · have hw : h⁻¹ * τ * y⁻¹ * (h⁻¹ * τ)⁻¹ = y⁻¹ := by
        calc h⁻¹ * τ * y⁻¹ * (h⁻¹ * τ)⁻¹ = h⁻¹ * (τ * y⁻¹ * τ⁻¹) * h := by group
          _ = y⁻¹ := by rw [e3, hc]; group
      calc h⁻¹ * τ * y = (h⁻¹ * τ * y⁻¹ * (h⁻¹ * τ)⁻¹)⁻¹ * (h⁻¹ * τ) := by group
        _ = y * (h⁻¹ * τ) := by rw [hw]; group
    · have e1' : τ * p * τ⁻¹ = p⁻¹ := by rw [hp, ← e1, inv_inv]
      calc p * (h * (h⁻¹ * τ)) * p = p * (τ * p * τ⁻¹) * τ := by group
        _ = h * (h⁻¹ * τ) := by rw [e1']; group
  · rintro ⟨w, hw, e⟩
    have hwy : w * y⁻¹ * w⁻¹ = y⁻¹ := by
      calc w * y⁻¹ * w⁻¹ = y⁻¹ * (y * w) * y⁻¹ * w⁻¹ := by group
        _ = y⁻¹ * (w * y) * y⁻¹ * w⁻¹ := by rw [hw]
        _ = y⁻¹ := by group
    have e1 : (h * w) * p * (h * w)⁻¹ = p⁻¹ := by
      calc (h * w) * p * (h * w)⁻¹ = p⁻¹ * (p * (h * w) * p) * (h * w)⁻¹ := by group
        _ = p⁻¹ := by rw [e]; group
    have e3 : (h * w) * y⁻¹ * (h * w)⁻¹ = c := by
      calc (h * w) * y⁻¹ * (h * w)⁻¹ = h * (w * y⁻¹ * w⁻¹) * h⁻¹ := by group
        _ = c := by rw [hwy, hc]
    refine ⟨h * w, Triple.ext ?_ ?_ ?_⟩
    · show (h * w) * (y * c)⁻¹⁻¹ * (h * w)⁻¹ = (y * c)⁻¹
      rw [inv_inv, ← hp, e1]
    · show (h * w) * c⁻¹ * (h * w)⁻¹ = y
      have hcp : c⁻¹ = p⁻¹ * y := by rw [hp]; group
      calc (h * w) * c⁻¹ * (h * w)⁻¹
          = ((h * w) * p * (h * w)⁻¹)⁻¹ * ((h * w) * y⁻¹ * (h * w)⁻¹)⁻¹ := by rw [hcp]; group
        _ = y := by rw [e1, e3, hp]; group
    · exact e3

/-- **Three real branch points.**  If `u y u⁻¹ = y⁻¹`, the class of `triV y z h` is fixed by
`rhoCls` exactly when some `u w` with `w` commuting with `y` inverts `p = y (h z h⁻¹)`. -/
theorem rho_triV_iff_comm (y z u h : M23) (hu : u * y * u⁻¹ = y⁻¹) :
    rhoCls (cls (triV y z h)) = cls (triV y z h) ↔
      ∃ w : M23, w * y = y * w ∧
        (y * (h * z * h⁻¹)) * (u * w) * (y * (h * z * h⁻¹)) = u * w := by
  set p := y * (h * z * h⁻¹) with hp
  rw [rhoCls_cls_iff (prod_triV y z h)]
  constructor
  · rintro ⟨τ, e1, e2⟩
    have e1' : τ * p * τ⁻¹ = p⁻¹ := by
      have : τ * p⁻¹ * τ⁻¹ = p := by simpa [triV, hp] using e1
      calc τ * p * τ⁻¹ = (τ * p⁻¹ * τ⁻¹)⁻¹ := by group
        _ = p⁻¹ := by rw [this]
    have e2' : τ * y * τ⁻¹ = y⁻¹ := e2
    refine ⟨u⁻¹ * τ, ?_, ?_⟩
    · have hw : u⁻¹ * τ * y * (u⁻¹ * τ)⁻¹ = y := by
        calc u⁻¹ * τ * y * (u⁻¹ * τ)⁻¹ = u⁻¹ * (τ * y * τ⁻¹) * u := by group
          _ = u⁻¹ * (u * y * u⁻¹) * u := by rw [e2', hu]
          _ = y := by group
      calc u⁻¹ * τ * y = (u⁻¹ * τ * y * (u⁻¹ * τ)⁻¹) * (u⁻¹ * τ) := by group
        _ = y * (u⁻¹ * τ) := by rw [hw]
    · calc p * (u * (u⁻¹ * τ)) * p = p * (τ * p * τ⁻¹) * τ := by group
        _ = u * (u⁻¹ * τ) := by rw [e1']; group
  · rintro ⟨w, hw, e⟩
    refine ⟨u * w, ?_, ?_⟩
    · show u * w * (y * (h * z * h⁻¹))⁻¹ * (u * w)⁻¹ = (y * (h * z * h⁻¹))⁻¹⁻¹
      rw [← hp, inv_inv]
      calc u * w * p⁻¹ * (u * w)⁻¹ = ((u * w) * p * (u * w)⁻¹)⁻¹ := by group
        _ = (p⁻¹ * (p * (u * w) * p) * (u * w)⁻¹)⁻¹ := by group
        _ = p := by rw [e]; group
    · show u * w * y * (u * w)⁻¹ = y⁻¹
      calc u * w * y * (u * w)⁻¹ = u * (w * y) * w⁻¹ * u⁻¹ := by group
        _ = u * (y * w) * w⁻¹ * u⁻¹ := by rw [hw]
        _ = y⁻¹ := by rw [← hu]; group

/-! ### The entries of the searches -/

theorem vecY_ok : vecY.all (fun e => isInvPair e.1 e.2) = true := by decide +kernel

theorem vecZ_ok : vecZ.all (fun e => isInvPair e.1 e.2) = true := by decide +kernel

theorem vecU_ok : vecU.all (fun e => isInvPair e.1 e.2) = true := by decide +kernel

/-- The entry `y` of the search `i`. -/
def vy (i : ℕ) : P23 := permAt vecY vecY_ok i

/-- The entry `z` of the search `i`. -/
def vz (i : ℕ) : P23 := permAt vecZ vecZ_ok i

/-- The entry `u` of the search `i`: the identity for the conjugate pairs, an element inverting
`y` for the rational class vectors. -/
def vu (i : ℕ) : P23 := permAt vecU vecU_ok i

theorem code_vy (i : ℕ) : code (vy i) = (vecY.getD i idPair).1 := code_permAt _ _ i

theorem code_vz (i : ℕ) : code (vz i) = (vecZ.getD i idPair).1 := code_permAt _ _ i

theorem code_vu (i : ℕ) : code (vu i) = (vecU.getD i idPair).1 := code_permAt _ _ i

theorem sift_idCode : sift chain idCode = true := by decide +kernel

/-- An entry of a list of pairs whose first codes pass the membership test lies in `M₂₃`. -/
theorem sift_getD {l : List Pair}
    (h : (List.range l.length).all (fun i => sift chain (l.getD i idPair).1) = true) (i : ℕ) :
    sift chain (l.getD i idPair).1 = true := by
  by_cases hi : i < l.length
  · exact all_range h hi
  · rw [List.getD_eq_default _ _ (by omega)]
    exact sift_idCode

theorem vecY_mem :
    (List.range vecY.length).all (fun i => sift chain (vecY.getD i idPair).1) = true := by
  decide +kernel

theorem vecZ_mem :
    (List.range vecZ.length).all (fun i => sift chain (vecZ.getD i idPair).1) = true := by
  decide +kernel

theorem vecU_mem :
    (List.range vecU.length).all (fun i => sift chain (vecU.getD i idPair).1) = true := by
  decide +kernel

theorem vy_mem (i : ℕ) : vy i ∈ M23 := by
  rw [mem_M23_iff, code_vy]
  exact sift_getD vecY_mem i

theorem vz_mem (i : ℕ) : vz i ∈ M23 := by
  rw [mem_M23_iff, code_vz]
  exact sift_getD vecZ_mem i

theorem vu_mem (i : ℕ) : vu i ∈ M23 := by
  rw [mem_M23_iff, code_vu]
  exact sift_getD vecU_mem i

/-- The entries as elements of the group `M₂₃`. -/
def VY (i : ℕ) : M23 := ⟨vy i, vy_mem i⟩

/-- The entry `z` as an element of the group `M₂₃`. -/
def VZ (i : ℕ) : M23 := ⟨vz i, vz_mem i⟩

/-- The entry `u` as an element of the group `M₂₃`. -/
def VU (i : ℕ) : M23 := ⟨vu i, vu_mem i⟩

/-- The position of `y` in the list `cenL` of `M23.ClassCount`, for each search. -/
def yIdx : List ℕ := [7, 8, 9, 10, 1, 6, 3, 4, 4, 4, 5, 5, 3, 3]

/-- The position of `z` in `cenL`, for the rational searches `5, …, 13`. -/
def zIdx : List ℕ := [0, 0, 0, 0, 0, 6, 6, 4, 5, 6, 5, 6, 4, 5]

theorem vecY_idx :
    (List.range 14).all (fun i => Nat.blt (yIdx.getD i 0) 11 &&
      Nat.beq (vecY.getD i idPair).1 (cenCode (yIdx.getD i 0))) = true := by
  decide +kernel

theorem vecZ_idx :
    (List.range' 5 9).all (fun i => Nat.blt (zIdx.getD i 0) 11 &&
      Nat.beq (vecZ.getD i idPair).1 (cenCode (zIdx.getD i 0))) = true := by
  decide +kernel

/-- For the conjugate pairs, `z = y⁻¹` and `u = 1`. -/
theorem vecZ_pair :
    (List.range 5).all (fun i => Nat.beq (vecZ.getD i idPair).1 (vecY.getD i idPair).2 &&
      Nat.beq (vecU.getD i idPair).1 idCode) = true := by
  decide +kernel

/-- For the rational searches, `u y u⁻¹ = y⁻¹`. -/
theorem vecU_inv :
    (List.range' 5 9).all (fun i => Nat.beq
      (M23.Kit.comp (M23.Kit.comp (vecU.getD i idPair).1 (vecY.getD i idPair).1)
        (vecU.getD i idPair).2) (vecY.getD i idPair).2) = true := by
  decide +kernel

theorem yIdx_lt {i : ℕ} (hi : i < 14) : yIdx.getD i 0 < 11 := by
  have := all_range vecY_idx hi
  simp only [Bool.and_eq_true, nat_blt_iff] at this
  exact this.1

theorem code_vy_idx {i : ℕ} (hi : i < 14) : code (vy i) = cenCode (yIdx.getD i 0) := by
  have := all_range vecY_idx hi
  simp only [Bool.and_eq_true, nat_beq_iff] at this
  rw [code_vy]
  exact this.2

theorem mem_range'_5 {i : ℕ} (h5 : 5 ≤ i) (hi : i < 14) : i ∈ List.range' 5 9 := by
  rw [List.mem_range'_1]
  omega

theorem zIdx_lt {i : ℕ} (h5 : 5 ≤ i) (hi : i < 14) : zIdx.getD i 0 < 11 := by
  have := List.all_eq_true.mp vecZ_idx i (mem_range'_5 h5 hi)
  simp only [Bool.and_eq_true, nat_blt_iff] at this
  exact this.1

theorem code_vz_idx {i : ℕ} (h5 : 5 ≤ i) (hi : i < 14) : code (vz i) = cenCode (zIdx.getD i 0) := by
  have := List.all_eq_true.mp vecZ_idx i (mem_range'_5 h5 hi)
  simp only [Bool.and_eq_true, nat_beq_iff] at this
  rw [code_vz]
  exact this.2

theorem vz_eq_inv {i : ℕ} (hi : i < 5) : vz i = (vy i)⁻¹ := by
  have := all_range vecZ_pair hi
  simp only [Bool.and_eq_true, nat_beq_iff] at this
  apply code_injective
  rw [code_vz, vy, code_permAt_inv]
  exact this.1

theorem vu_eq_one {i : ℕ} (hi : i < 5) : vu i = 1 := by
  have := all_range vecZ_pair hi
  simp only [Bool.and_eq_true, nat_beq_iff] at this
  apply code_injective
  rw [code_vu, code_one]
  exact this.2

theorem vu_inv {i : ℕ} (h5 : 5 ≤ i) (hi : i < 14) : vu i * vy i * (vu i)⁻¹ = (vy i)⁻¹ := by
  have := List.all_eq_true.mp vecU_inv i (mem_range'_5 h5 hi)
  rw [nat_beq_iff] at this
  apply code_injective
  rw [code_mul, code_mul, code_vu, code_vy, vu, code_permAt_inv, vy, code_permAt_inv]
  exact this

theorem VZ_eq_inv {i : ℕ} (hi : i < 5) : VZ i = (VY i)⁻¹ := Subtype.ext (vz_eq_inv hi)

theorem VU_inv {i : ℕ} (h5 : 5 ≤ i) (hi : i < 14) : VU i * VY i * (VU i)⁻¹ = (VY i)⁻¹ :=
  Subtype.ext (vu_inv h5 hi)

/-! ### The centralizers -/

theorem vecCen_length : vecCen.length = 14 := by decide +kernel

theorem vecCen_ok' :
    (List.range 14).all (fun i => (vecCen.getD i []).all (fun e => isInvPair e.1 e.2)) = true := by
  decide +kernel

theorem vecCen_ok (i : ℕ) : (vecCen.getD i []).all (fun e => isInvPair e.1 e.2) = true := by
  by_cases hi : i < 14
  · exact all_range vecCen_ok' hi
  · rw [List.getD_eq_default _ _ (by rw [vecCen_length]; omega)]
    rfl

/-- The `k`-th element of the centralizer list of the search `i`. -/
def cenP (i k : ℕ) : P23 := permAt (vecCen.getD i []) (vecCen_ok i) k

/-- The length of the centralizer list of the search `i`. -/
def cenLen (i : ℕ) : ℕ := (vecCen.getD i []).length

/-- The centralizer list of the search `i`. -/
def cenList (i : ℕ) : List P23 := (List.range (cenLen i)).map (cenP i)

theorem vecCen_mem :
    (List.range 14).all (fun i => (vecCen.getD i []).all (fun e => sift chain e.1)) = true := by
  decide +kernel

theorem vecCen_comm :
    (List.range 14).all (fun i => (vecCen.getD i []).all (fun e =>
      Nat.beq (M23.Kit.comp e.1 (vecY.getD i idPair).1)
        (M23.Kit.comp (vecY.getD i idPair).1 e.1))) = true := by
  decide +kernel

theorem vecCen_nodup :
    (List.range 14).all (fun i => decide ((vecCen.getD i []).map Prod.fst).Nodup) = true := by
  decide +kernel

theorem vecCen_len :
    (List.range 14).all (fun i =>
      Nat.beq (vecCen.getD i []).length (cenCounts.getD (yIdx.getD i 0) 0)) = true := by
  decide +kernel

theorem all_getD {l : List Pair} {p : Pair → Bool} (h : l.all p = true) {k : ℕ}
    (hk : k < l.length) : p (l.getD k idPair) = true := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.all_eq_true.mp h _ (List.getElem_mem hk)

theorem code_cenP (i k : ℕ) : code (cenP i k) = ((vecCen.getD i []).getD k idPair).1 :=
  code_permAt _ _ k

theorem cenP_mem {i : ℕ} (hi : i < 14) {k : ℕ} (hk : k < cenLen i) :
    cenP i k ∈ M23 ∧ cenP i k * vy i = vy i * cenP i k := by
  constructor
  · rw [mem_M23_iff, code_cenP]
    exact all_getD (p := fun e => sift chain e.1) (all_range vecCen_mem hi) hk
  · apply code_injective
    have := all_getD (all_range vecCen_comm hi) hk
    rw [nat_beq_iff] at this
    rw [code_mul, code_mul, code_cenP, code_vy]
    exact this

open Classical in
/-- The order of the centralizer of `vy i` in `M₂₃` (the compiled count `cen_eq`). -/
theorem card_cen_vy {i : ℕ} (hi : i < 14) :
    ((Finset.univ.filter (· ∈ M23)).filter fun σ : P23 => σ * vy i = vy i * σ).card =
      cenCounts.getD (yIdx.getD i 0) 0 := by
  have e : cenL.getD (yIdx.getD i 0) #[] = arr (vy i) := by
    rw [cenL_getD (yIdx_lt hi), ← code_vy_idx hi, digs_code]
  refine Eq.trans ?_ (card_commutes (yIdx_lt hi))
  refine congrArg Finset.card (Finset.filter_congr fun σ _ => ?_)
  rw [e, commutes_arr]

theorem cenP_injOn {i : ℕ} (hi : i < 14) :
    Set.InjOn (cenP i) (Finset.range (cenLen i) : Set ℕ) := by
  intro k hk k' hk' e
  have hk1 : k < cenLen i := Finset.mem_range.mp hk
  have hk2 : k' < cenLen i := Finset.mem_range.mp hk'
  have hc := congrArg M23.Kit.code e
  rw [code_cenP, code_cenP, List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at hc
  have hn : ((vecCen.getD i []).map Prod.fst).Nodup := of_decide_eq_true (all_range vecCen_nodup hi)
  have := (List.Nodup.getElem_inj_iff hn (i := k) (j := k')
    (hi := by rw [List.length_map]; exact hk1) (hj := by rw [List.length_map]; exact hk2)).mp
  apply this
  simpa using hc

/-- **The centralizer list.**  The elements of `M₂₃` commuting with `vy i` are the elements of
the list. -/
theorem mem_cen_iff {i : ℕ} (hi : i < 14) {w : P23} :
    w ∈ M23 ∧ w * vy i = vy i * w ↔ ∃ k < cenLen i, cenP i k = w := by
  classical
  constructor
  · intro hw
    set S := (Finset.univ.filter (· ∈ M23)).filter fun σ : P23 => σ * vy i = vy i * σ with hS
    set T := (Finset.range (cenLen i)).image (cenP i) with hT
    have hTS : T ⊆ S := by
      intro σ hσ
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hσ
      have := cenP_mem hi (Finset.mem_range.mp hk)
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact this
    have hTc : T.card = cenLen i := by
      rw [hT, Finset.card_image_of_injOn (cenP_injOn hi), Finset.card_range]
    have hSc : S.card = cenLen i := by
      rw [hS, card_cen_vy hi]
      exact (nat_beq_iff.mp (all_range vecCen_len hi)).symm
    have hEq : T = S := Finset.eq_of_subset_of_card_le hTS (by rw [hTc, hSc])
    have hwS : w ∈ S := by
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hw
    rw [← hEq] at hwS
    obtain ⟨k, hk, e⟩ := Finset.mem_image.mp hwS
    exact ⟨k, Finset.mem_range.mp hk, e⟩
  · rintro ⟨k, hk, rfl⟩
    exact cenP_mem hi hk

theorem mem_cenList_iff {i : ℕ} (hi : i < 14) {w : P23} :
    w ∈ cenList i ↔ w ∈ M23 ∧ w * vy i = vy i * w := by
  rw [mem_cen_iff hi, cenList, List.mem_map]
  simp only [List.mem_range]

/-- The arrays of the centralizer list are those of the data. -/
theorem cenList_arr (i : ℕ) :
    (cenList i).map arr = (vecCen.getD i []).map fun e => digs e.1 := by
  apply List.ext_getElem
  · simp [cenList, cenLen]
  · intro k h1 h2
    simp only [cenList, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
    rw [← digs_code, code_cenP, List.getD_eq_getElem _ _ (by simpa [cenList, cenLen] using h1)]

/-! ### The classes `C₁` -/

/-- The cycle types of the six rational classes 2A, 3A, 4A, 5A, 6A, 8A. -/
def rtypes : List (List ℕ) :=
  [[2, 2, 2, 2, 2, 2, 2, 2], [3, 3, 3, 3, 3, 3], [4, 4, 4, 4, 2, 2], [5, 5, 5, 5],
    [6, 6, 3, 3, 2, 2], [8, 8, 4, 2]]

/-- The six rational classes 2A, 3A, 4A, 5A, 6A, 8A of `M₂₃`. -/
def rcl : ℕ → ConjClasses M23
  | 0 => C2A
  | 1 => C3A
  | 2 => C4A
  | 3 => C5A
  | 4 => C6A
  | _ => C8A

/-- **The class 2A is determined by the cycle type** `2⁸ 1⁷`: all involutions of `M₂₃` are
conjugate. -/
theorem mk_eq_C2A_iff (a : M23) :
    ConjClasses.mk a = C2A ↔ (a : P23).cycleType = ((rtypes.getD 0 []) : Multiset ℕ) := by
  have h2 : ((rtypes.getD 0 []) : Multiset ℕ) = g₁.cycleType := by rw [cycleType_g₁]; rfl
  rw [h2]
  constructor
  · intro h
    rw [C2A, mk_eq_mk_iff] at h
    obtain ⟨u, -, e⟩ := h
    rw [← Equiv.Perm.cycleType_conj (σ := (a : P23)) (τ := u), e]
  · intro h
    apply involution_mem_C2A
    · have ho : orderOf (a : P23) = 2 := by
        rw [← Equiv.Perm.lcm_cycleType, h, cycleType_g₁]
        rfl
      apply Subtype.ext
      show (a : P23) * a = 1
      rw [← pow_two, ← ho, pow_orderOf_eq_one]
    · intro e
      rw [e, cycleType_g₁] at h
      exact absurd h (by simp)

/-- The six classes are determined by their cycle types. -/
theorem mk_eq_rcl_iff {n : ℕ} (hn : n < 6) (a : M23) :
    ConjClasses.mk a = rcl n ↔ (a : P23).cycleType = ((rtypes.getD n []) : Multiset ℕ) := by
  interval_cases n
  · exact mk_eq_C2A_iff a
  · exact mk_eq_Cl_iff 0 a
  · exact mk_eq_Cl_iff 1 a
  · exact mk_eq_Cl_iff 2 a
  · exact mk_eq_Cl_iff 3 a
  · exact mk_eq_Cl_iff 4 a

theorem rtypes_lcm : ∀ n < 6, ¬ ((rtypes.getD n [] : Multiset ℕ)).lcm ∣ 253 := by decide +kernel

/-- An element with one of the six cycle types has order not dividing `253`. -/
theorem rtype_pow_ne {n : ℕ} (hn : n < 6) {x : P23}
    (hx : x.cycleType = (rtypes.getD n [] : Multiset ℕ)) : x ^ 253 ≠ 1 := by
  intro h
  have hd := orderOf_dvd_of_pow_eq_one h
  rw [← Equiv.Perm.lcm_cycleType, hx] at hd
  exact rtypes_lcm n hn hd

/-- The classes `C₁` of each search, as positions in `rtypes`. -/
def c1Idx : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5],
    [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5], [1, 2], [1, 2, 3], [1, 2, 3], [1, 2, 3],
    [1, 2, 3, 4], [1, 2, 3, 4], [2], [2]]

theorem vecTypes_check :
    (List.range 14).all (fun i =>
      decide (vecTypes.getD i [] = (c1Idx.getD i []).map (rtypes.getD · [])) &&
        (c1Idx.getD i []).all (fun n => Nat.blt n 6) &&
        decide ((vecTypes.getD i []).map profOf).Nodup &&
        (vecTypes.getD i []).all (fun t => t.all fun n => Nat.ble 2 n && Nat.ble n 23)) = true := by
  decide +kernel

/-- The number of classes `C₁` of the search `i`. -/
def nT (i : ℕ) : ℕ := (vecTypes.getD i []).length

/-- The position in `rtypes` of the `j`-th class `C₁` of the search `i`. -/
def c1 (i j : ℕ) : ℕ := (c1Idx.getD i []).getD j 0

theorem c1_spec {i : ℕ} (hi : i < 14) {j : ℕ} (hj : j < nT i) :
    c1 i j < 6 ∧ (vecTypes.getD i []).getD j [] = rtypes.getD (c1 i j) [] := by
  have h := all_range vecTypes_check hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, -⟩, -⟩ := h
  have hj' : j < (c1Idx.getD i []).length := by
    have := congrArg List.length h1
    rw [List.length_map] at this
    rw [← this]
    exact hj
  refine ⟨?_, ?_⟩
  · have := List.all_eq_true.mp h2 _ (List.getElem_mem hj')
    rw [c1, List.getD_eq_getElem _ _ hj']
    exact nat_blt_iff.mp this
  · rw [h1, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj'), List.getElem_map, c1,
      List.getD_eq_getElem _ _ hj']

theorem types_valid {i : ℕ} (hi : i < 14) {j : ℕ} (hj : j < nT i) :
    ∀ n ∈ (vecTypes.getD i []).getD j [], 2 ≤ n ∧ n ≤ 23 := by
  have h := all_range vecTypes_check hi
  simp only [Bool.and_eq_true] at h
  have h4 := List.all_eq_true.mp h.2 _ (List.getElem_mem hj)
  rw [List.getD_eq_getElem _ _ hj]
  intro n hn
  have := List.all_eq_true.mp h4 n hn
  simp only [Bool.and_eq_true, Nat.ble_eq] at this
  exact this

theorem tgts_nodup {i : ℕ} (hi : i < 14) : ((vecTypes.getD i []).map profOf).Nodup := by
  have h := all_range vecTypes_check hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-! ### The buckets of the compiled count -/

/-- `σ (vz i) σ⁻¹`. -/
def cV (i : ℕ) (σ : P23) : P23 := σ * (vz i * σ⁻¹)

/-- `vy i (σ (vz i) σ⁻¹)`. -/
def pV (i : ℕ) (σ : P23) : P23 := vy i * cV i σ

/-- The profiles of the classes `C₁` of the search `i`. -/
def tgts (i : ℕ) : List (List ℕ) := (vecTypes.getD i []).map profOf

/-- The position of the profile of `pV i σ` among the targets. -/
def jV (i : ℕ) (σ : P23) : ℕ := indexOf (profile (arr (pV i σ))) (tgts i)

/-- The compiled test for the transitivity of `⟨vy i, cV i σ⟩`. -/
def trV (i : ℕ) (σ : P23) : Bool := trans2 (arr (vy i)) (arr (cV i σ))

/-- The compiled test for a real structure. -/
def realV (i : ℕ) (σ : P23) : Bool :=
  realTest (arr (pV i σ)) (bif vecRel.getD i false then arr (σ * vu i) else arr (vu i))
    ((cenList i).map arr)

/-- The bucket of `σ` in the compiled count of the search `i`. -/
def vb (i : ℕ) (σ : P23) : ℕ :=
  vBucket (arr (vy i)) (arr (vz i)) (arr (vu i)) ((cenList i).map arr) (vecRel.getD i false)
    (tgts i) (arr σ)

/-- The entry for the fixed points in a profile. -/
theorem profile_getD_one (σ : P23) :
    (profile (arr σ)).getD 1 0 = (Finset.univ.filter fun i : Fin 23 => σ i = i).card := by
  rw [profile_arr, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact per_eq_one_iff

/-- The compiled number of fixed points of `y (σ ζ σ⁻¹)`. -/
theorem fixConj_arr (y ζ σ : P23) :
    fixConj (arr y) (arr ζ) (arr σ) =
      (Finset.univ.filter fun i : Fin 23 => (y * (σ * (ζ * σ⁻¹))) i = i).card := by
  unfold fixConj
  rw [countP_range]
  apply Finset.card_equiv σ
  intro j
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, arr_getD, nat_beq_iff, Fin.val_inj, Equiv.Perm.mul_apply,
    Equiv.Perm.coe_inv, Equiv.symm_apply_apply]

theorem mem_of_indexOf_lt {l : List ℕ} :
    ∀ {ts : List (List ℕ)}, indexOf l ts < ts.length → l ∈ ts
  | [], h => absurd h (by simp [indexOf])
  | t :: ts, h => by
    unfold indexOf at h
    cases e : eqList l t
    · rw [e, Bool.cond_false, List.length_cons] at h
      exact List.mem_cons_of_mem _ (mem_of_indexOf_lt (by omega))
    · rw [eqList_iff.mp e]
      exact List.mem_cons_self

/-- The bucket without the test on fixed points, when that test is implied. -/
theorem vBucket_eq (y z u : Array ℕ) (pows : List (Array ℕ)) (rel : Bool)
    (targets : List (List ℕ)) (h : Array ℕ)
    (hfix : Nat.blt (indexOf (profile (M23.Native.comp y (M23.Native.comp h
        (M23.Native.comp z (invA h))))) targets) targets.length = true →
      targets.any (fun t => Nat.beq (t.getD 1 0) (fixConj y z h)) = true) :
    vBucket y z u pows rel targets h =
      bif Nat.blt (indexOf (profile (M23.Native.comp y (M23.Native.comp h
          (M23.Native.comp z (invA h))))) targets) targets.length &&
          trans2 y (M23.Native.comp h (M23.Native.comp z (invA h))) then
        (bif realTest (M23.Native.comp y (M23.Native.comp h (M23.Native.comp z (invA h))))
            (bif rel then M23.Native.comp h u else u) pows then
          indexOf (profile (M23.Native.comp y (M23.Native.comp h
            (M23.Native.comp z (invA h))))) targets + targets.length + 1
        else indexOf (profile (M23.Native.comp y (M23.Native.comp h
            (M23.Native.comp z (invA h))))) targets)
      else targets.length := by
  unfold vBucket
  dsimp only
  cases hb : targets.any (fun t => Nat.beq (t.getD 1 0) (fixConj y z h))
  · have hj : Nat.blt (indexOf (profile (M23.Native.comp y (M23.Native.comp h
        (M23.Native.comp z (invA h))))) targets) targets.length = false := by
      cases h' : Nat.blt (indexOf (profile (M23.Native.comp y (M23.Native.comp h
        (M23.Native.comp z (invA h))))) targets) targets.length
      · rfl
      · rw [hfix h'] at hb
        cases hb
    rw [hj, Bool.false_and, Bool.cond_false, Bool.cond_false]
  · rw [Bool.cond_true]

theorem vb_eq (i : ℕ) (σ : P23) :
    vb i σ = bif Nat.blt (jV i σ) (nT i) && trV i σ then
      (bif realV i σ then jV i σ + nT i + 1 else jV i σ) else nT i := by
  have ec : M23.Native.comp (arr σ) (M23.Native.comp (arr (vz i)) (invA (arr σ))) =
      arr (cV i σ) := by
    rw [invA_arr, comp_arr, comp_arr]
    rfl
  have ep : M23.Native.comp (arr (vy i)) (arr (cV i σ)) = arr (pV i σ) := comp_arr _ _
  have eu : M23.Native.comp (arr σ) (arr (vu i)) = arr (σ * vu i) := comp_arr _ _
  have hlen : (tgts i).length = nT i := by simp [tgts, nT]
  unfold vb
  rw [vBucket_eq _ _ _ _ _ _ _ ?_]
  · rw [ec, ep, eu, hlen]
    rfl
  · rw [ec, ep]
    intro hlt
    have hmem := mem_of_indexOf_lt (nat_blt_iff.mp hlt)
    refine List.any_eq_true.mpr ⟨_, hmem, ?_⟩
    rw [nat_beq_iff, profile_getD_one, fixConj_arr]
    rfl

theorem jV_le (i : ℕ) (σ : P23) : jV i σ ≤ nT i := by
  have := indexOf_le (profile (arr (pV i σ))) (tgts i)
  simpa [jV, tgts, nT] using this

theorem vb_lt (i : ℕ) (σ : P23) : vb i σ < 2 * nT i + 1 := by
  have hj := jV_le i σ
  rw [vb_eq]
  cases h1 : Nat.blt (jV i σ) (nT i) && trV i σ
  · rw [Bool.cond_false]
    omega
  · have h6 : jV i σ < nT i := by
      simp only [Bool.and_eq_true] at h1
      exact nat_blt_iff.mp h1.1
    rw [Bool.cond_true]
    cases realV i σ
    · rw [Bool.cond_false]
      omega
    · rw [Bool.cond_true]
      omega

theorem vb_eq_iff (i : ℕ) (σ : P23) {j : ℕ} (hj : j < nT i) :
    (vb i σ = j ↔ jV i σ = j ∧ trV i σ = true ∧ realV i σ = false) ∧
      (vb i σ = j + nT i + 1 ↔ jV i σ = j ∧ trV i σ = true ∧ realV i σ = true) := by
  rw [vb_eq]
  by_cases hlt : jV i σ < nT i
  · rw [nat_blt_iff.mpr hlt, Bool.true_and]
    cases h2 : trV i σ
    · rw [Bool.cond_false]
      refine ⟨⟨fun h => absurd h (by omega), ?_⟩, ⟨fun h => absurd h (by omega), ?_⟩⟩ <;>
        rintro ⟨-, h, -⟩ <;> cases h
    · rw [Bool.cond_true]
      cases h3 : realV i σ
      · rw [Bool.cond_false]
        exact ⟨⟨fun h => ⟨h, rfl, rfl⟩, fun h => h.1⟩,
          ⟨fun h => absurd h (by omega), fun h => absurd h.2.2 Bool.false_ne_true⟩⟩
      · rw [Bool.cond_true]
        exact ⟨⟨fun h => absurd h (by omega), fun h => absurd h.2.2.symm Bool.false_ne_true⟩,
          ⟨fun h => ⟨by omega, rfl, rfl⟩, fun h => by rw [h.1]⟩⟩
  · have h1 : Nat.blt (jV i σ) (nT i) = false := by
      cases h : Nat.blt (jV i σ) (nT i)
      · rfl
      · exact absurd (nat_blt_iff.mp h) hlt
    rw [h1, Bool.false_and, Bool.cond_false]
    refine ⟨⟨fun h => absurd h (by omega), ?_⟩, ⟨fun h => absurd h (by omega), ?_⟩⟩ <;>
      rintro ⟨h, -, -⟩ <;> omega

theorem jV_eq_iff {i : ℕ} (hi : i < 14) {j : ℕ} (hj : j < nT i) (σ : P23) :
    jV i σ = j ↔ (pV i σ).cycleType = ((vecTypes.getD i []).getD j [] : Multiset ℕ) := by
  rw [jV, indexOf_eq_iff _ (tgts i) (tgts_nodup hi) j (by simpa [tgts, nT] using hj),
    cycleType_eq_iff (pV i σ) (types_valid hi hj)]
  simp only [tgts, List.getElem_map, List.getD_eq_getElem _ _ hj]
  exact eq_comm

theorem trV_iff (i : ℕ) (σ : P23) :
    trV i σ = true ↔ ∀ j : Fin 23, ∃ g ∈ Subgroup.closure ({vy i, cV i σ} : Set P23), g 0 = j :=
  trans2_iff _ _

/-! ### The triples of the searches -/

theorem coe_conjV (i : ℕ) (h : M23) : ((h * VZ i * h⁻¹ : M23) : P23) = cV i h := by
  show (h : P23) * vz i * (h : P23)⁻¹ = (h : P23) * (vz i * (h : P23)⁻¹)
  exact mul_assoc _ _ _

/-- The triple of `h` lies in the Nielsen class of the `j`-th class `C₁` exactly when the
compiled tests for the cycle type and for transitivity hold. -/
theorem triV_mem_iff {i : ℕ} (hi : i < 14) {j : ℕ} (hj : j < nT i) (h : M23) :
    triV (VY i) (VZ i) h ∈ Ni (rcl (c1 i j)) (ConjClasses.mk (VY i)) (ConjClasses.mk (VZ i)) ↔
      jV i h = j ∧ trV i h = true := by
  obtain ⟨hn, ht⟩ := c1_spec hi hj
  rw [triV_mem_Ni_iff (mk_eq_rcl_iff hn) (fun x hx => rtype_pow_ne hn hx) h, coe_conjV,
    jV_eq_iff hi hj, trV_iff, ht]
  rfl

/-- **The real test for the conjugate pairs.** -/
theorem kappa_triV_iff {i : ℕ} (hi : i < 5) (h : M23) :
    kappaCls (cls (triV (VY i) (VZ i) h)) = cls (triV (VY i) (VZ i) h) ↔ realV i h = true := by
  rw [VZ_eq_inv hi, kappa_triV_iff_comm]
  have hrel : vecRel.getD i false = true := by interval_cases i <;> rfl
  unfold realV
  rw [hrel, Bool.cond_true, vu_eq_one hi, mul_one, realTest_arr]
  constructor
  · rintro ⟨w, hw, e⟩
    refine ⟨(w : P23), (mem_cenList_iff (by omega)).mpr ⟨w.2, congrArg Subtype.val hw⟩, ?_⟩
    have := congrArg Subtype.val e
    simpa [pV, cV, VY, vz_eq_inv hi, mul_assoc] using this
  · rintro ⟨P, hP, e⟩
    obtain ⟨hPm, hPc⟩ := (mem_cenList_iff (by omega)).mp hP
    refine ⟨⟨P, hPm⟩, Subtype.ext hPc, Subtype.ext ?_⟩
    simpa [pV, cV, VY, vz_eq_inv hi, mul_assoc] using e

/-- **The real test for the rational class vectors.** -/
theorem rho_triV_iff {i : ℕ} (h5 : 5 ≤ i) (hi : i < 14) (h : M23) :
    rhoCls (cls (triV (VY i) (VZ i) h)) = cls (triV (VY i) (VZ i) h) ↔ realV i h = true := by
  rw [rho_triV_iff_comm (VY i) (VZ i) (VU i) h (VU_inv h5 hi)]
  have hrel : vecRel.getD i false = false := by interval_cases i <;> rfl
  unfold realV
  rw [hrel, Bool.cond_false, realTest_arr]
  constructor
  · rintro ⟨w, hw, e⟩
    refine ⟨(w : P23), (mem_cenList_iff hi).mpr ⟨w.2, congrArg Subtype.val hw⟩, ?_⟩
    have := congrArg Subtype.val e
    simpa [pV, cV, VY, VZ, VU, mul_assoc] using this
  · rintro ⟨P, hP, e⟩
    obtain ⟨hPm, hPc⟩ := (mem_cenList_iff hi).mp hP
    refine ⟨⟨P, hPm⟩, Subtype.ext hPc, Subtype.ext ?_⟩
    simpa [pV, cV, VY, VZ, VU, mul_assoc] using e

end Mathieu
