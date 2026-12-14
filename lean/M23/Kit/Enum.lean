/-
Sums over the elements of a group given by a stabilizer chain.

`M23Native.Census` has a compiled function `sumProds` that adds up a weight over all products
of table entries of a chain, with permutations stored as arrays.  This file proves what it
computes: the sum of the weight over the elements of the group (`sumProds_chain`), each
element being counted once.  It also has the lemma that reads off the counters of a census
whose weights are powers of `2 ^ 32` (`card_bucket`).
-/
import M23Native.Census
import M23.Kit.Chain

namespace M23.Kit

open M23.Native

/-! ### Permutations as arrays -/

/-- The array of the values of a permutation. -/
def arr (σ : P23) : Array ℕ := Array.ofFn fun i : Fin 23 => (σ i : ℕ)

theorem arr_getD (σ : P23) (i : Fin 23) : (arr σ).getD i 0 = σ i := by
  have h : (i : ℕ) < (arr σ).size := by simp [arr]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]
  simp [arr]

theorem comp_arr (ρ σ : P23) : Native.comp (arr ρ) (arr σ) = arr (ρ * σ) := by
  apply Array.ext
  · simp [Native.comp, arr]
  · intro i h1 h2
    have hi : i < 23 := by simpa [arr] using h2
    have e : (arr σ)[i]'(by simp [arr, hi]) = ((σ ⟨i, hi⟩ : Fin 23) : ℕ) := by simp [arr]
    simp only [Native.comp, Array.getElem_map]
    rw [e, arr_getD]
    simp [arr]

/-- The array of the digits of a code. -/
def digs (x : ℕ) : Array ℕ := Array.ofFn fun i : Fin 23 => ap x i

theorem digs_code (σ : P23) : digs (code σ) = arr σ := by
  unfold digs arr
  congr 1
  funext i
  exact ap_code_fin σ i

theorem range_eq_arr : Array.range 23 = arr 1 := by
  apply Array.ext
  · simp [arr]
  · intro i h1 h2
    simp [arr]

/-! ### The tables of a chain -/

/-- The entries of the table of a level, by position. -/
def Level.row (L : Level) : List Pair := (List.range 23).filterMap fun p => L.tab.getD p none

/-- The tables of a chain, as lists of arrays. -/
def rows (Ls : List Level) : List (List (Array ℕ)) :=
  Ls.map fun L => L.row.map fun e => digs e.1

theorem Level.mem_row {L : Level} {e : Pair} :
    e ∈ L.row ↔ ∃ p < 23, L.tab.getD p none = some e := by
  simp [Level.row, List.mem_filterMap]

theorem Level.row_nodup {L : Level} {rest : List Level} (hok : L.ok rest = true) :
    L.row.Nodup := by
  obtain ⟨-, htab, -, -, -, -⟩ := Level.ok_spec hok
  refine List.Nodup.filterMap (fun p q e hp hq => ?_) List.nodup_range
  rw [Option.mem_def] at hp hq
  rw [← htab p e hp, ← htab q e hq]

/-- A product of a table entry and an element of the later levels determines both. -/
theorem prodSet_injOn {L : Level} {rest : List Level}
    (hv : ∀ e ∈ gens (L :: rest), ∃ σ : P23, IsPairOf σ e) (hw : wf (L :: rest) = true) :
    Set.InjOn (fun p : P23 × P23 => p.1 * p.2) (L.set ×ˢ prodSet rest) := by
  simp only [wf, Bool.and_eq_true] at hw
  obtain ⟨hok, hw'⟩ := hw
  obtain ⟨hb, -, -, -, -, -⟩ := Level.ok_spec hok
  obtain ⟨iha, -, -⟩ := chain_main rest
    (fun e he => hv e (by rw [gens_cons]; exact List.mem_append_right _ he)) hw'
  have hfirst : ∀ u : P23, ∀ h ∈ prodSet rest, ap (code (u * h)) L.b = ap (code u) L.b := by
    intro u h hh
    rw [iha] at hh
    rw [ap_code_mul _ _ _ hb, Level.fix_of_mem hok hh]
  rintro ⟨u, h⟩ ⟨hu, hh⟩ ⟨u', h'⟩ ⟨hu', hh'⟩ heq
  simp only at heq hu hh hu' hh'
  have h1 : L.tab.getD (ap (code u) L.b) none = some (code u, code u⁻¹) := hu
  have h2 : L.tab.getD (ap (code u') L.b) none = some (code u', code u'⁻¹) := hu'
  have h3 : ap (code u) L.b = ap (code u') L.b := by
    rw [← hfirst u h hh, ← hfirst u' h' hh', heq]
  rw [h3, h2] at h1
  have : u = u' := code_injective (congrArg Prod.fst (Option.some.inj h1)).symm
  subst this
  rw [mul_left_cancel heq]

theorem foldl_add_eq {α : Type*} (f : α → ℕ) (l : List α) (a : ℕ) :
    l.foldl (fun acc e => acc + f e) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

open Classical in
/-- **What the compiled sum computes.**  For a chain that passes the tests, `sumProds`
is the sum of the weight over the products of table entries, each product once. -/
theorem sumProds_chain (w : Array ℕ → ℕ) :
    ∀ Ls : List Level, (∀ e ∈ gens Ls, ∃ σ : P23, IsPairOf σ e) → wf Ls = true →
      ∀ ρ : P23, sumProds w (rows Ls) (arr ρ) =
        ∑ σ ∈ Finset.univ.filter (· ∈ prodSet Ls), w (arr (ρ * σ))
  | [], _, _, ρ => by
    have h : (Finset.univ.filter (· ∈ prodSet [])) = ({1} : Finset P23) := by
      ext σ
      simp [prodSet]
    rw [h, Finset.sum_singleton, mul_one]
    rfl
  | L :: rest, hv, hw, ρ => by
    have hw0 := hw
    simp only [wf, Bool.and_eq_true] at hw
    obtain ⟨hok, hw'⟩ := hw
    obtain ⟨hb, htab, -, -, -, -⟩ := Level.ok_spec hok
    have hv' : ∀ e ∈ gens rest, ∃ σ : P23, IsPairOf σ e := fun e he =>
      hv e (by rw [gens_cons]; exact List.mem_append_right _ he)
    have ih := sumProds_chain w rest hv' hw'
    -- the table as a set of permutations
    let A : Finset P23 := Finset.univ.filter (· ∈ L.set)
    let B : Finset P23 := Finset.univ.filter (· ∈ prodSet rest)
    let pairOf : P23 → Pair := fun u => (code u, code u⁻¹)
    have hpair : Function.Injective pairOf := fun u u' h =>
      code_injective (congrArg Prod.fst h)
    have hrow : L.row.toFinset = A.image pairOf := by
      ext e
      simp only [List.mem_toFinset, Level.mem_row, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, A]
      constructor
      · rintro ⟨p, -, he⟩
        obtain ⟨υ, -, hυ⟩ := Level.entries_valid hok hv e (getD_some_mem_entries he)
        rw [IsPairOf] at hυ
        subst hυ
        refine ⟨υ, ?_, rfl⟩
        show L.tab.getD (ap (code υ) L.b) none = some (code υ, code υ⁻¹)
        rw [htab p _ he, he]
      · rintro ⟨u, hu, rfl⟩
        exact ⟨ap (code u) L.b, ap_code_lt u _ hb, hu⟩
    -- the left side
    have hleft : sumProds w (rows (L :: rest)) (arr ρ) =
        ∑ u ∈ A, ∑ t ∈ B, w (arr (ρ * u * t)) := by
      show (L.row.map fun e => digs e.1).foldl
        (fun acc e => acc + sumProds w (rows rest) (Native.comp (arr ρ) e)) 0 = _
      rw [foldl_add_eq, zero_add, List.map_map,
        ← List.sum_toFinset _ (Level.row_nodup hok), hrow, Finset.sum_image
          (fun u _ u' _ h => hpair h)]
      refine Finset.sum_congr rfl fun u _ => ?_
      show sumProds w (rows rest) (Native.comp (arr ρ) (digs (code u))) = _
      rw [digs_code, comp_arr, ih]
    -- the right side
    have hinj := prodSet_injOn hv hw0
    have himg : (Finset.univ.filter (· ∈ prodSet (L :: rest))) =
        (A ×ˢ B).image fun p : P23 × P23 => p.1 * p.2 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Prod.exists, prodSet, Set.mem_mul, A, B]
      constructor
      · rintro ⟨u, hu, h, hh, rfl⟩
        exact ⟨u, h, ⟨hu, hh⟩, rfl⟩
      · rintro ⟨u, h, ⟨hu, hh⟩, rfl⟩
        exact ⟨u, hu, h, hh, rfl⟩
    rw [hleft, himg, Finset.sum_image, Finset.sum_product]
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => ?_
      rw [mul_assoc]
    · intro p hp q hq h
      refine hinj ?_ ?_ h
      · simpa [A, B] using hp
      · simpa [A, B] using hq

/-! ### Reading the counters -/

/-- The digits in base `Q` of a sum `∑ c j * Q ^ j` with `c j < Q`. -/
theorem digit_sum (Q : ℕ) (hQ : 0 < Q) :
    ∀ (m : ℕ) (c : ℕ → ℕ), (∀ j < m, c j < Q) → ∀ k < m,
      (∑ j ∈ Finset.range m, c j * Q ^ j) / Q ^ k % Q = c k
  | 0, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | m + 1, c, hc, k, hk => by
    have e : ∑ j ∈ Finset.range (m + 1), c j * Q ^ j =
        c 0 + Q * ∑ j ∈ Finset.range m, c (j + 1) * Q ^ j := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]
      ring
    rw [e]
    cases k with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hc 0 (Nat.succ_pos m))]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hQ,
        Nat.div_eq_of_lt (hc 0 (Nat.succ_pos m)), zero_add]
      exact digit_sum Q hQ m (fun j => c (j + 1)) (fun j hj => hc (j + 1) (by omega)) k
        (by omega)

/-- **Reading a census.**  If every element of `s` has a bucket below `m` and the weight of
an element is `2 ^ (32 * bucket)`, the number of elements in bucket `k` is the `k`-th digit
of the total weight in base `2 ^ 32`. -/
theorem card_bucket {α : Type*} (s : Finset α) (b : α → ℕ) (m : ℕ)
    (hb : ∀ x ∈ s, b x < m) (hs : s.card < 2 ^ 32) {k : ℕ} (hk : k < m) :
    (s.filter fun x => b x = k).card = (∑ x ∈ s, 2 ^ (32 * b x)) / 2 ^ (32 * k) % 2 ^ 32 := by
  classical
  have e : ∑ x ∈ s, 2 ^ (32 * b x) =
      ∑ j ∈ Finset.range m, (s.filter fun x => b x = j).card * (2 ^ 32) ^ j := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := b) (t := Finset.range m)
      (fun x hx => Finset.mem_range.mpr (hb x hx))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2, one_mul, pow_mul]
  rw [e, pow_mul, digit_sum (2 ^ 32) (by norm_num) m _ (fun j _ =>
    lt_of_le_of_lt (Finset.card_filter_le _ _) hs) k hk]

end M23.Kit
