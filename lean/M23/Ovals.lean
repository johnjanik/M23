/-
The graph of real points of the three real covers [GM, Theorem 7.2 (ii)].

For a row `(g₁, bᵢ, cᵢ)` of Table 1 fixed by complex conjugation, with real structure `c₀`,
the real points of the fibre above a point `t > 0` are `A = Fix(c₀)` and above `t < 0`
they are `B = Fix(c₀ g₁)`, seven each.  Following real points along the real line gives a
graph on `A ⊔ B`:

* through `t = ∞`, the point `x ∈ A` continues to `m x ∈ B`, where `m = cᵢ⁻¹` or `m = bᵢ`
  according to the orientation convention (in the notation of the paper, which composes
  from left to right, `x ↦ x^{g₃}` or `x ↦ x^{g₂⁻¹}`);
* through `t = 0`, a point of `A` fixed by `g₁` continues to the same point of `B`, and
  the other points of `A`, and of `B`, are joined in pairs `{x, g₁ x}`.

The connected components of this graph are the components of the real locus.

* `card_ovals`, `card_ovals'`: the graph has `2` components for row 1, the row of the
  rational cover, and `1` for rows 0 and 4, with either convention.

The components are given as lists of vertices in which consecutive vertices are adjacent;
the kernel checks that the lists cover the vertices and that no edge joins two lists.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import M23.Conjugation
import M23.Data.Ovals

namespace Mathieu

open M23.Kit M23.Data

/-! ### Counting components from a list of chains -/

/-- In a list whose consecutive entries are adjacent, every entry is reachable from the
first, inside the graph induced on a set containing the entries. -/
theorem reachable_of_chain {α : Type*} (G : SimpleGraph α) (S : Set α) :
    ∀ (t : List α) (a : α) (ha : a ∈ S), (∀ x ∈ t, x ∈ S) →
      (∀ p ∈ (a :: t).zip t, G.Adj p.1 p.2) → ∀ x (hx : x ∈ S), x ∈ a :: t →
        (G.induce S).Reachable ⟨a, ha⟩ ⟨x, hx⟩
  | [], a, ha, _, _, x, hx, hmem => by
    obtain rfl : x = a := by simpa using hmem
    exact SimpleGraph.Reachable.refl _
  | b :: t, a, ha, hS, hc, x, hx, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact SimpleGraph.Reachable.refl _
    · have hb : b ∈ S := hS b List.mem_cons_self
      have hab : G.Adj a b := hc (a, b) (by simp)
      have ih := reachable_of_chain G S t b hb (fun y hy => hS y (List.mem_cons_of_mem _ hy))
        (fun p hp => hc p (by
          rw [List.zip_cons_cons]
          exact List.mem_cons_of_mem _ hp)) x hx hmem'
      have hadj : (G.induce S).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
      exact hadj.reachable.trans ih

/-- **Components from chains.**  Let `L` be a list of nonempty lists of vertices, without
repetition, such that consecutive entries of each list are adjacent, the entries are
exactly the elements of `S`, and two entries that are equal or adjacent belong to the same
list.  Then the graph induced on `S` has as many connected components as `L` has lists. -/
theorem card_connectedComponent_induce {α : Type*} (G : SimpleGraph α) (S : Set α)
    (L : List (List α)) (hS : ∀ v, v ∈ S ↔ ∃ l ∈ L, v ∈ l)
    (hchain : ∀ l ∈ L, ∀ p ∈ l.zip l.tail, G.Adj p.1 p.2)
    (hsep : ∀ l ∈ L, ∀ l' ∈ L, ∀ v ∈ l, ∀ w ∈ l', v = w ∨ G.Adj v w → l = l')
    (hne : ∀ l ∈ L, l ≠ []) (hnd : L.Nodup) :
    Nat.card (G.induce S).ConnectedComponent = L.length := by
  classical
  have hmemS : ∀ l ∈ L, ∀ v ∈ l, v ∈ S := fun l hl v hv => (hS v).mpr ⟨l, hl, hv⟩
  choose! cls hcls using fun v : α => (hS v).mp
  have huniq : ∀ v ∈ S, ∀ l ∈ L, v ∈ l → cls v = l := fun v hv l hl hvl =>
    hsep _ (hcls v hv).1 _ hl v (hcls v hv).2 v hvl (Or.inl rfl)
  have hadj : ∀ v w : S, (G.induce S).Adj v w → cls v = cls w := fun v w h =>
    hsep _ (hcls v v.2).1 _ (hcls w w.2).1 v (hcls v v.2).2 w (hcls w w.2).2 (Or.inr h)
  have hwalk : ∀ (v w : S), (G.induce S).Walk v w → cls v = cls w := by
    intro v w p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  -- two vertices of the same list are reachable from each other
  have hin : ∀ l ∈ L, ∀ v w : S, (v : α) ∈ l → (w : α) ∈ l → (G.induce S).Reachable v w := by
    intro l hl v w hv hw
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (hne l hl)
    have ha : a ∈ S := hmemS _ hl a List.mem_cons_self
    have key := reachable_of_chain G S t a ha
      (fun y hy => hmemS _ hl y (List.mem_cons_of_mem _ hy)) (hchain _ hl)
    exact (key v v.2 hv).symm.trans (key w w.2 hw)
  let F : (G.induce S).ConnectedComponent → {l // l ∈ L} :=
    SimpleGraph.ConnectedComponent.lift (fun v => ⟨cls v, (hcls v v.2).1⟩)
      (fun v w p _ => Subtype.ext (hwalk v w p))
  have hinj : Function.Injective F := by
    intro c d
    induction c, d using SimpleGraph.ConnectedComponent.ind₂ with
    | h v w =>
      intro h
      have h1 : cls v = cls w := congrArg Subtype.val h
      apply SimpleGraph.ConnectedComponent.sound
      exact hin _ (hcls v v.2).1 v w (hcls v v.2).2 (h1 ▸ (hcls w w.2).2)
  have hsurj : Function.Surjective F := by
    rintro ⟨l, hl⟩
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (hne l hl)
    have ha : a ∈ S := hmemS _ hl a List.mem_cons_self
    exact ⟨(G.induce S).connectedComponentMk ⟨a, ha⟩,
      Subtype.ext (huniq a ha _ hl List.mem_cons_self)⟩
  rw [Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩), ← List.toFinset_card_of_nodup hnd,
    ← Set.ncard_coe_finset, List.coe_toFinset]
  exact Nat.card_coe_set_eq {l | l ∈ L}

/-! ### The graph -/

/-- The vertices: `(false, x)` for a point `x` fixed by `c₀`, a real point above `t > 0`;
`(true, x)` for a point `x` fixed by `c₀ g₁`, a real point above `t < 0`. -/
def ovalVertices (i : Fin 7) : Set (Bool × Fin 23) :=
  {v | (bif v.1 then c₀ i * g₁ else c₀ i) v.2 = v.2}

/-- The edges, directed from `v` to `w`: through `∞` by the permutation `m`; through `0`
at a point fixed by `g₁`; through `0` at a ramification point. -/
def ovalRel (m : P23) (v w : Bool × Fin 23) : Prop :=
  (v.1 = false ∧ w.1 = true ∧ w.2 = m v.2) ∨
    (v.1 = false ∧ w.1 = true ∧ w.2 = v.2 ∧ g₁ v.2 = v.2) ∨ (v.1 = w.1 ∧ w.2 = g₁ v.2)

instance (m : P23) : DecidableRel (ovalRel m) := fun v w => by
  unfold ovalRel
  infer_instance

/-- The graph of real points of row `i`, with the edges through `∞` given by `m`. -/
def ovalGraph (i : Fin 7) (m : P23) : SimpleGraph (ovalVertices i) :=
  (SimpleGraph.fromRel (ovalRel m)).induce (ovalVertices i)

/-- The edges through `∞` are well defined: `cᵢ⁻¹` and `bᵢ` both carry `Fix(c₀)` to
`Fix(c₀ g₁)`. -/
theorem oval_infinity {i : Fin 7} (hi : π i = i) {x : Fin 23} (hx : c₀ i x = x) :
    (c₀ i * g₁) ((c i)⁻¹ x) = (c i)⁻¹ x ∧ (c₀ i * g₁) (b i x) = b i x := by
  have hprod : g₁ * b i * c i = 1 := g₁_mul_b_mul_c i
  have hinv : (c₀ i)⁻¹ = c₀ i := inv_eq_of_mul_eq_one_left (c₀_sq hi)
  have hb := c₀_b hi
  have hc := c₀_c hi
  rw [hinv] at hb hc
  have e1 : c₀ i * g₁ * (c i)⁻¹ = (c i)⁻¹ * c₀ i := by
    have h1 : g₁ * (c i)⁻¹ = g₁ * (g₁ * b i) := by
      rw [← eq_inv_of_mul_eq_one_left hprod]
    have h2 : g₁ * (g₁ * b i) = b i := by rw [← mul_assoc, g₁_mul_self, one_mul]
    calc c₀ i * g₁ * (c i)⁻¹ = c₀ i * (g₁ * (c i)⁻¹) := by group
      _ = c₀ i * b i := by rw [h1, h2]
      _ = c₀ i * b i * c₀ i * c₀ i := by rw [mul_assoc (c₀ i * b i), c₀_sq hi, mul_one]
      _ = (c i)⁻¹ * c₀ i := by rw [hb]
  have e2 : c₀ i * g₁ * b i = b i * c₀ i := by
    have h1 : g₁ * b i = (c i)⁻¹ := (eq_inv_of_mul_eq_one_left hprod)
    calc c₀ i * g₁ * b i = c₀ i * (g₁ * b i) := by group
      _ = c₀ i * (c i)⁻¹ := by rw [h1]
      _ = (c₀ i * c i * c₀ i)⁻¹ * c₀ i := by
        rw [mul_inv_rev, mul_inv_rev, hinv, mul_assoc, mul_assoc, c₀_sq hi, mul_one]
      _ = b i * c₀ i := by rw [hc, inv_inv]
  constructor
  · have := congrArg (fun σ : P23 => σ x) e1
    simpa [Equiv.Perm.mul_apply, hx] using this
  · have := congrArg (fun σ : P23 => σ x) e2
    simpa [Equiv.Perm.mul_apply, hx] using this

/-! ### The kernel checks -/

/-- The statement checked by the kernel for a row `i`, a permutation `m` and a list of
chains `L`. -/
def OvalCert (i : Fin 7) (m : P23) (L : List (List (Bool × Fin 23))) : Prop :=
  (∀ v : Bool × Fin 23, (bif v.1 then c₀ i * g₁ else c₀ i) v.2 = v.2 ↔ ∃ l ∈ L, v ∈ l) ∧
    (∀ l ∈ L, ∀ p ∈ l.zip l.tail, p.1 ≠ p.2 ∧ (ovalRel m p.1 p.2 ∨ ovalRel m p.2 p.1)) ∧
    (∀ l ∈ L, ∀ l' ∈ L, ∀ v ∈ l, ∀ w ∈ l',
      v = w ∨ (v ≠ w ∧ (ovalRel m v w ∨ ovalRel m w v)) → l = l') ∧
    (∀ l ∈ L, l ≠ []) ∧ L.Nodup

instance (i : Fin 7) (m : P23) (L : List (List (Bool × Fin 23))) :
    Decidable (OvalCert i m L) := by
  unfold OvalCert
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_)) <;>
    infer_instance

theorem card_of_cert {i : Fin 7} {m : P23} {L : List (List (Bool × Fin 23))}
    (h : OvalCert i m L) : Nat.card (ovalGraph i m).ConnectedComponent = L.length :=
  card_connectedComponent_induce _ _ L h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem cert0c : OvalCert 0 (c 0)⁻¹ ovals0c := by decide +kernel
theorem cert1c : OvalCert 1 (c 1)⁻¹ ovals1c := by decide +kernel
theorem cert4c : OvalCert 4 (c 4)⁻¹ ovals4c := by decide +kernel
theorem cert0b : OvalCert 0 (b 0) ovals0b := by decide +kernel
theorem cert1b : OvalCert 1 (b 1) ovals1b := by decide +kernel
theorem cert4b : OvalCert 4 (b 4) ovals4b := by decide +kernel

/-- **The number of components of the real locus** [GM, Theorem 7.2 (ii), Result E (iii)]:
the graph of real points has `2` components for row 1, the row of the cover of Huang et
al., and `1` for each of the two other real rows. -/
theorem card_ovals :
    Nat.card (ovalGraph 1 (c 1)⁻¹).ConnectedComponent = 2 ∧
      Nat.card (ovalGraph 0 (c 0)⁻¹).ConnectedComponent = 1 ∧
      Nat.card (ovalGraph 4 (c 4)⁻¹).ConnectedComponent = 1 :=
  ⟨card_of_cert cert1c, card_of_cert cert0c, card_of_cert cert4c⟩

/-- The same count with the other orientation convention for the loop through `∞`. -/
theorem card_ovals' :
    Nat.card (ovalGraph 1 (b 1)).ConnectedComponent = 2 ∧
      Nat.card (ovalGraph 0 (b 0)).ConnectedComponent = 1 ∧
      Nat.card (ovalGraph 4 (b 4)).ConnectedComponent = 1 :=
  ⟨card_of_cert cert1b, card_of_cert cert0b, card_of_cert cert4b⟩

end Mathieu
