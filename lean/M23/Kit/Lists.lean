/-
What the list and tree tests of `M23.Kit.Code` establish.
-/
import M23.Kit.Conj

namespace M23.Kit

theorem memNat_iff {x : ℕ} {l : List ℕ} : memNat x l = true ↔ x ∈ l := by
  simp only [memNat, List.any_eq_true, nat_beq_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · exact fun h => ⟨x, h, rfl⟩

theorem all_range {n : ℕ} {p : ℕ → Bool} (h : (List.range n).all p = true) {i : ℕ}
    (hi : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hi)

/-! ### Trees -/

theorem Tree.mem_spec {x : ℕ} : ∀ {t : Tree}, t.mem x = true → x ∈ t.toList
  | .leaf, h => by simp [Tree.mem] at h
  | .node l k r, h => by
    simp only [Tree.mem] at h
    simp only [Tree.toList, List.mem_append, List.mem_cons]
    cases h1 : Nat.blt x k with
    | true =>
      simp only [h1, Bool.cond_true] at h
      exact Or.inl (Tree.mem_spec h)
    | false =>
      simp only [h1, Bool.cond_false] at h
      cases h2 : Nat.blt k x with
      | true =>
        simp only [h2, Bool.cond_true] at h
        exact Or.inr (Or.inr (Tree.mem_spec h))
      | false =>
        have n1 : ¬ x < k := fun hlt => by rw [nat_blt_iff.mpr hlt] at h1; cases h1
        have n2 : ¬ k < x := fun hlt => by rw [nat_blt_iff.mpr hlt] at h2; cases h2
        exact Or.inr (Or.inl (by omega))

theorem Tree.all_spec {p : ℕ → Bool} : ∀ {t : Tree}, t.all p = true → ∀ x ∈ t.toList, p x = true
  | .leaf, _, x, hx => by simp [Tree.toList] at hx
  | .node l k r, h, x, hx => by
    simp only [Tree.all, Bool.and_eq_true] at h
    simp only [Tree.toList, List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact Tree.all_spec h.1 x hx
    · exact h.2.1
    · exact Tree.all_spec h.2.2 x hx

/-! ### Powers and conjugates -/

@[codes] theorem code_pow (σ : P23) (n : ℕ) : code (σ ^ n) = powCode (code σ) n := by
  induction n with
  | zero => rw [pow_zero, code_one]; rfl
  | succ n ih => rw [pow_succ', code_mul, ih]; rfl

theorem conjBy_code (γ α : P23) :
    conjBy (code γ, code γ⁻¹) (code α) = code (γ * α * γ⁻¹) := by
  rw [code_mul, code_mul]
  rfl

/-- The list `conjOrbit` consists of the conjugates by the first `n` powers. -/
theorem mem_conjOrbit (γ : P23) (n : ℕ) (α : P23) (y : ℕ) :
    y ∈ conjOrbit (code γ, code γ⁻¹) n (code α) ↔
      ∃ k < n, y = code (γ ^ k * α * (γ ^ k)⁻¹) := by
  induction n generalizing α with
  | zero => simp [conjOrbit]
  | succ n ih =>
    rw [conjOrbit, conjBy_code, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, Nat.succ_pos n, by simp⟩
      · refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
        rw [pow_succ]
        simp [mul_assoc]
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero => exact Or.inl (by simp)
      | succ k =>
        refine Or.inr ⟨k, Nat.lt_of_succ_lt_succ hk, ?_⟩
        rw [pow_succ]
        simp [mul_assoc]

/-- A set of permutations that is represented in a tree and is closed under conjugation
by generators contains whole conjugacy classes of the group generated. -/
theorem conj_mem_tree {t : Tree} {S : Set P23} {g : P23} (hg : code g ∈ t.toList)
    (hS : ∀ s ∈ S, t.all (fun y => t.mem (conjBy (code s, code s⁻¹) y)) = true)
    {h : P23} (hh : h ∈ Subgroup.closure S) : code (h * g * h⁻¹) ∈ t.toList := by
  let M : Submonoid P23 :=
    { carrier := {h | ∀ x : P23, code x ∈ t.toList → code (h * x * h⁻¹) ∈ t.toList}
      one_mem' := by
        intro x hx
        simpa using hx
      mul_mem' := by
        intro a b ha hb x hx
        have := ha _ (hb x hx)
        simpa [mul_assoc] using this }
  have hM : Submonoid.closure S ≤ M := by
    rw [Submonoid.closure_le]
    intro s hs x hx
    have h1 := Tree.mem_spec (Tree.all_spec (hS s hs) _ hx)
    rwa [conjBy_code] at h1
  have hh' : h ∈ Submonoid.closure S := by
    rw [← Subgroup.closure_toSubmonoid_of_finite]
    exact hh
  exact hM hh' g hg

/-- A list that passes the test `sortedLt` is strictly increasing. -/
theorem sortedLt_spec : ∀ {l : List ℕ}, sortedLt l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [sortedLt, Bool.and_eq_true, Nat.blt_eq] at h
    have ih := sortedLt_spec (l := b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨fun c hc => ?_, ih⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 c hc)

theorem sortedLt_nodup {l : List ℕ} (h : sortedLt l = true) : l.Nodup :=
  (sortedLt_spec h).imp ne_of_lt

/-! ### Permutations from a list of pairs -/

theorem isInvPair_getD {l : List Pair} (h : l.all (fun e => isInvPair e.1 e.2) = true) (i : ℕ) :
    isInvPair (l.getD i idPair).1 (l.getD i idPair).2 = true := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => decide +kernel
  | some e => exact List.all_eq_true.mp h e (List.mem_of_getElem? hi)

/-- The permutation at position `i` of a list of pairs that pass the test `isInvPair`. -/
def permAt (l : List Pair) (h : l.all (fun e => isInvPair e.1 e.2) = true) (i : ℕ) : P23 :=
  ofPair _ _ (isInvPair_getD h i)

theorem code_permAt (l : List Pair) (h : l.all (fun e => isInvPair e.1 e.2) = true) (i : ℕ) :
    code (permAt l h i) = (l.getD i idPair).1 := code_ofPair _ _ _

theorem code_permAt_inv (l : List Pair) (h : l.all (fun e => isInvPair e.1 e.2) = true) (i : ℕ) :
    code (permAt l h i)⁻¹ = (l.getD i idPair).2 := code_ofPair_inv _ _ _

theorem isPairOf_permAt (l : List Pair) (h : l.all (fun e => isInvPair e.1 e.2) = true) (i : ℕ) :
    IsPairOf (permAt l h i) (l.getD i idPair) := isPairOf_ofPair _ _ _

/-! ### Elements of odd order -/

theorem mem_pairProds {x : ℕ} : ∀ {l : List (Pair × ℕ)}, x ∈ pairProds l →
    ∃ a ∈ l, ∃ b ∈ l, x = comp a.1.1 b.1.1
  | [], h => by simp [pairProds] at h
  | [_], h => by simp [pairProds] at h
  | a :: b :: rest, h => by
    rw [pairProds, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, by simp, b, by simp, rfl⟩
    · obtain ⟨a', ha', b', hb', e⟩ := mem_pairProds h
      exact ⟨a', by simp [ha'], b', by simp [hb'], e⟩

/-- What the test `oddOK` says. -/
theorem oddOK_spec {Ls : List Level} {q : Pair × ℕ} (h : oddOK Ls q = true) :
    ∃ τ : P23, code τ = q.1.1 ∧ sift Ls (code τ) = true ∧ τ 0 = 0 ∧ Odd q.2 ∧ τ ^ q.2 = 1 := by
  simp only [oddOK, Bool.and_eq_true, nat_beq_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨ofPair _ _ h1, code_ofPair _ _ _, ?_, ?_, Nat.odd_iff.mpr h5, ?_⟩
  · rw [code_ofPair]
    exact h2
  · have := (ap_code_eq_iff (ofPair _ _ h1) 0 (by decide)).mp (by rw [code_ofPair]; exact h3)
    exact this
  · apply code_injective
    rw [code_pow, code_ofPair, code_one]
    exact h4

end M23.Kit
