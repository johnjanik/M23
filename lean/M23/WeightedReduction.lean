import M23.TensorDescent

/- Reduction with root weight one and parameter weight 23. -/
namespace Mathieu.LocalTails
open Polynomial
noncomputable section
abbrev Powers := Fin 5 → ℕ
variable {k R : Type} [Field k] [CommRing R]
variable (p : k[X] →+* R) (r : Fin 23 → R)

def word (e : Powers) (v : Tuple5) := ∏ i, r (v i) ^ e i

def single (i : Fin 5) (n : ℕ) : Powers := fun j => if j = i then n else 0

theorem sum_single (i : Fin 5) (n : ℕ) : ∑ j, single i n j = n := by simp [single]

theorem word_add (a b : Powers) : word r (a+b) = word r a * word r b := by
  funext v
  simp [word, pow_add, Finset.prod_mul_distrib]

theorem word_single (i : Fin 5) (n : ℕ) (v : Tuple5) :
    word r (single i n) v = r (v i) ^ n := by
  simp [word, single]

/-- Finite sums of monomials of weight at most w, evaluated on all ordered tuples. -/
inductive Bound (w : ℕ) : (Tuple5 → R) → Prop
  | term (a : k[X]) (e : Powers) (h : 23*a.natDegree + ∑ i, e i ≤ w) :
      Bound w (fun v => p a * word r e v)
  | add {f g} : Bound w f → Bound w g → Bound w (f+g)

variable {p r} {w u : ℕ} {f g : Tuple5 → R}
namespace Bound

theorem mono (h : Bound p r w f) (le : w ≤ u) : Bound p r u f := by
  induction h with
  | term a e ha => exact .term a e (ha.trans le)
  | add _ _ ih jh => exact .add ih jh

theorem scalar (a : k[X]) (h : 23*a.natDegree ≤ w) : Bound p r w (fun _ => p a) := by
  simpa [word] using (Bound.term (p := p) (r := r) (w := w) a (fun _ => 0) (by simpa))

theorem coord (i : Fin 5) : Bound p r 1 (fun v => r (v i)) := by
  simpa [word_single] using (Bound.term (p := p) (r := r) (w := 1) 1 (single i 1)
    (by rw [sum_single]; simp))

theorem mul (hf : Bound p r w f) (hg : Bound p r u g) : Bound p r (w+u) (f*g) := by
  induction hf with
  | add _ _ ih jh => rw [add_mul]; exact .add ih jh
  | term a e ha =>
    induction hg with
    | add _ _ ih jh => rw [mul_add]; exact .add ih jh
    | term b d hb =>
      have hw : 23*(a*b).natDegree + ∑ i, (e+d) i ≤ w+u := by
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        have := natDegree_mul_le (p := a) (q := b)
        omega
      convert Bound.term (p := p) (r := r) (a*b) (e+d) hw using 1
      funext v
      simp only [Pi.mul_apply, map_mul, word_add]
      ring

theorem sub (hf : Bound p r w f) (hg : Bound p r w g) : Bound p r w (f-g) := by
  have a : Bound p r 0 (fun _ => p (-1)) := scalar _ (by simp)
  have b : Bound p r w (-g) := by
    simpa [show (fun _ : Tuple5 => (-1:R)) = -1 from rfl] using a.mul hg
  rw [sub_eq_add_neg]
  exact .add hf b

theorem sum {ι : Type} (s : Finset ι) (a : ι → Tuple5 → R)
    (h : ∀ i ∈ s, Bound p r w (a i)) : Bound p r w (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    simpa using! (scalar (p := p) (r := r) (w := w) 0 (by simp))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact .add (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem prod {ι : Type} (s : Finset ι) (a : ι → Tuple5 → R) (d : ι → ℕ)
    (h : ∀ i ∈ s, Bound p r (d i) (a i)) :
    Bound p r (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    simpa using! (scalar (p := p) (r := r) (w := 0) 1 (by simp))
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

end Bound

structure Relation (p : k[X] →+* R) (r : Fin 23 → R) where
  q : Fin 23 → k[X]
  cost : ∀ j, 23*(q j).natDegree + j.val ≤ 23
  eqn : ∀ i, r i ^ 23 = ∑ j : Fin 23, p (q j) * r i ^ j.val

def Reduced (p : k[X] →+* R) (r : Fin 23 → R) (w : ℕ) (f : Tuple5 → R) :=
  ∃ c : Tuple5 → k[X], (∀ e, 23*(c e).natDegree ≤ w) ∧
    ∀ v, (∑ e, p (c e) * word r (fun i => (e i).val) v) = f v

theorem Reduced.add (a : Reduced p r w f) (b : Reduced p r w g) :
    Reduced p r w (f+g) := by
  obtain ⟨c,hc,ec⟩ := a
  obtain ⟨d,hd,ed⟩ := b
  refine ⟨c+d, fun e => ?_, fun v => ?_⟩
  · rw [Pi.add_apply]
    have := natDegree_add_le (c e) (d e)
    specialize hc e
    specialize hd e
    omega
  · simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, ec, ed]

theorem Reduced.sum {ι : Type} (s : Finset ι) (a : ι → Tuple5 → R)
    (h : ∀ i, Reduced p r w (a i)) : Reduced p r w (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem Relation.reduceTerm (rel : Relation p r) (a : k[X]) (e : Powers)
    (ha : 23*a.natDegree + ∑ i, e i ≤ w) :
    Reduced p r w (fun v => p a * word r e v) := by
  classical
  by_cases small : ∀ i, e i < 23
  · let d : Tuple5 := fun i => ⟨e i, small i⟩
    refine ⟨fun j => if j = d then a else 0, fun j => ?_, fun v => ?_⟩
    · dsimp only; split
      · omega
      · simp
    · rw [Finset.sum_eq_single d]
      · simp [d]
      · intro b _ ne; simp [ne]
      · simp
  push Not at small
  obtain ⟨i,hi⟩ := small
  let b := e - single i 23
  have eq : e = b + single i 23 := by
    funext j
    simp only [b, Pi.add_apply, Pi.sub_apply, single]
    split <;> subst_vars <;> omega
  have size : (∑ j, e j) = (∑ j, b j) + 23 := by
    conv => lhs; rw [eq]
    simp only [Pi.add_apply, Finset.sum_add_distrib, sum_single]
  let terms (j : Fin 23) (v : Tuple5) := p (a * rel.q j) * word r (b + single i j.val) v
  have expand : (fun v => p a * word r e v) = ∑ j, terms j := by
    funext v
    conv => lhs; rw [eq, word_add, Pi.mul_apply, word_single, rel.eqn]
    simp only [Finset.sum_apply, terms, word_add, Pi.mul_apply, word_single, map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [expand]
  apply Reduced.sum
  intro j
  apply rel.reduceTerm
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_single]
  have := natDegree_mul_le (p := a) (q := rel.q j)
  have := rel.cost j
  omega
termination_by ∑ i, e i
decreasing_by simp only [Pi.add_apply, Finset.sum_add_distrib, sum_single]; unfold b at size; omega

theorem Bound.reduce (h : Bound p r w f) (rel : Relation p r) : Reduced p r w f := by
  induction h with
  | term a e ha => exact rel.reduceTerm a e ha
  | add _ _ ih jh => exact ih.add jh

def slot (p : k[X] →+* R) (r : Fin 23 → R) (a : k[X]) (i : Fin 5) (v : Tuple5) :=
  a.eval₂ (p.comp C) (r (v i))

theorem slot_bound (a : k[X]) (i : Fin 5) :
    Bound p r a.natDegree (slot p r a i) := by
  have eq : slot p r a i = ∑ j ∈ Finset.range (a.natDegree+1),
      fun v => p (C (a.coeff j)) * word r (single i j) v := by
    funext v
    simp only [slot, eval₂_eq_sum_range, RingHom.comp_apply, Finset.sum_apply, word_single]
  rw [eq]
  apply Bound.sum
  intro j hj
  apply Bound.term
  rw [sum_single, natDegree_C, mul_zero, zero_add]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

theorem Bound.action (h : Bound p r w f) {L : Type} [Field L] (emb : R →+* L)
    (σ : M23.Kit.P23) (g : L ≃+* L) (fix : ∀ a, g (emb (p a)) = emb (p a))
    (perm : ∀ i, g (emb (r i)) = emb (r (σ i))) (v : Tuple5) :
    g (emb (f v)) = emb (f (σ ∘ v)) := by
  induction h with
  | add _ _ ih jh => simp only [Pi.add_apply, map_add, ih, jh]
  | term a e _ => simp only [map_mul, fix, word, map_prod, map_pow, perm, Function.comp_apply]

def vand (r : Fin 23 → R) : Tuple5 → R :=
  ∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, ((fun v => r (v j)) - (fun v => r (v i)))

theorem vand_bound : Bound p r 10 (vand r) := by
  have eq : (∑ i : Fin 5, ∑ _ ∈ Finset.Ioi i, 1 : ℕ) = 10 := by decide
  rw [← eq]
  exact Bound.prod _ _ _ fun i _ => Bound.prod _ _ (fun _ => 1) fun j _ =>
    (Bound.coord j).sub (Bound.coord i)

theorem vand_ne [IsDomain R] (inj : Function.Injective r) (v : Tuple5) :
    vand r v ≠ 0 ↔ (labels v).card = 5 := by
  have h : (labels v).card = 5 ↔ Function.Injective v := by
    simpa [labels] using (Finset.card_image_iff (s := Finset.univ) (f := v))
  rw [h]
  simp only [vand, Finset.prod_apply, Pi.sub_apply, Finset.prod_ne_zero_iff,
    sub_ne_zero, ne_eq, inj.eq_iff, Finset.mem_Ioi, Finset.mem_univ, forall_true_left]
  constructor
  · intro hyp i j e
    rcases lt_trichotomy i j with l|l|l
    · exact (hyp i j l e.symm).elim
    · exact l
    · exact (hyp j i l e).elim
  · exact fun hv i j hlt e => hlt.ne (hv e.symm)

end
end Mathieu.LocalTails
