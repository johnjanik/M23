import M23.TailCentres
import M23.TailRecurrence
import Mathlib.Data.Fin.Tuple.Sort

namespace Mathieu.LocalTails.Series
open PowerSeries
noncomputable section
variable {k : Type} [Field k]

theorem sorted_pass (r : Fin 23 → PowerSeries k)
    (h : ∀ e : Tuple5, Antitone e → ∀ m < 11, (∑ i, (e i).val) < 23*m →
      coeff m (moment r e) = 0) : Pass r := by
  intro e m hm hw
  let σ := Tuple.sortDesc e
  have eq : moment r (e ∘ σ) = moment r e := by
    unfold moment
    apply Finset.sum_congr rfl
    intro H _
    exact Equiv.prod_comp σ (fun i => ∑ j ∈ H, r j ^ (e i).val)
  rw [← eq]
  apply h _ (Tuple.antitone_sortDesc e) _ hm
  exact (Equiv.sum_comp σ (fun i => (e i).val)).trans_lt hw

theorem seed (S : Centre k) (e : Tuple5) :
    coeff 0 (moment S.lift e) = ∑ H ∈ design, ∏ i, ∑ j ∈ H, S.a j ^ (e i).val := by
  simp only [coeff_zero_eq_constantCoeff_apply, moment, map_sum, map_prod, map_pow,
    fun i => (S.spec i).2.1]

private theorem product_rule (f : Fin 5 → PowerSeries k) (s : Finset (Fin 5)) :
    derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, derivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
      Finset.sum_insert hi, Finset.erase_insert hi, add_comm, mul_comm _ (derivative _),
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
    rw [Finset.erase_insert_of_ne ne, Finset.prod_insert (by simp [hi]), mul_left_comm]

abbrev Matrix23 (R : Type) := Fin 23 → Fin 23 → R

def row {R : Type} [CommRing R] (A : Matrix23 R) (m : Tuple5 → R) (e : Tuple5) :=
  ∑ i, ∑ j, A (e i) j * m (Function.update e i j)

/-- The Leibniz rule and the sum over heptads give the full five-slot
system from a single 23-by-23 operator on powers of one root. -/
theorem tensor_rule (r : Fin 23 → PowerSeries k) (t : PowerSeries k)
    (A : Matrix23 (PowerSeries k))
    (slot : ∀ a b : Fin 23, t * derivative (r a ^ b.val) =
      ∑ j : Fin 23, A b j * r a ^ j.val) (e : Tuple5) :
    t * derivative (moment r e) = row A (moment r) e := by
  let f (H : Finset (Fin 23)) (b : Fin 23) := ∑ a ∈ H, r a ^ b.val
  have one (H : Finset (Fin 23)) (b : Fin 23) :
      t * derivative (f H b) = ∑ j, A b j * f H j := by
    simp only [f, map_sum, Finset.mul_sum, slot]
    exact Finset.sum_comm
  have term (H : Finset (Fin 23)) :
      t * derivative (∏ i, f H (e i)) =
        ∑ i, ∑ j, A (e i) j * ∏ l, f H (Function.update e i j l) := by
    rw [product_rule, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, one, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc, ← Finset.mul_prod_erase Finset.univ
      (fun l => f H (Function.update e i j l)) hi, Function.update_self]
    congr 2
    apply Finset.prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]
  change t * derivative (∑ H ∈ design, ∏ i, f H (e i)) = _
  rw [map_sum, Finset.mul_sum]
  simp_rw [term]
  rw [Finset.sum_comm]
  unfold row
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [moment, Finset.mul_sum, f]

theorem recurrence (r : Fin 23 → PowerSeries k) (t : k) (A B : Matrix23 k)
    (slot : ∀ a b : Fin 23, (X+C t) * derivative (r a ^ b.val) =
      ∑ j : Fin 23, (C (A b j) + (X+C t) * C (B b j)) * r a ^ j.val)
    (e : Tuple5) (n : ℕ) :
    t * (n+1 : k) * coeff (n+1) (moment r e) =
      row A (fun d => coeff n (moment r d)) e +
      t * row B (fun d => coeff n (moment r d)) e +
      (if n = 0 then 0 else row B (fun d => coeff (n-1) (moment r d)) e) -
      (n : k) * coeff n (moment r e) := by
  let lift (a : Matrix23 k) : Matrix23 (PowerSeries k) := fun i j => C (a i j)
  have h := tensor_rule r (X+C t) (fun i j => C (A i j) + (X+C t) * C (B i j)) slot e
  have ode : (X+C t) * derivative (moment r e) =
      row (lift A) (moment r) e + (X+C t) * row (lift B) (moment r) e := by
    rw [h]
    simp only [row, lift, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  simpa only [row, lift, map_sum, coeff_C_mul] using taylor_row t _ _ _ ode n

def asPoly (v : Fin 23 → k) : Polynomial k :=
  ∑ j : Fin 23, Polynomial.C (v j) * Polynomial.X ^ j.val

theorem slot_of_division (S : Centre k) (t : k) (ht : S.t = Polynomial.X + Polynomial.C t)
    (g : Polynomial k) (factor : S.P = g * Polynomial.derivative S.P) (A B : Matrix23 k)
    (divide : ∀ b : Fin 23, Polynomial.derivative (Polynomial.X ^ b.val) * g =
      asPoly (A b) + S.P * asPoly (B b)) (a b : Fin 23) :
    (X+C t) * derivative (S.lift a ^ b.val) =
      ∑ j : Fin 23, (C (A b j) + (X+C t) * C (B b j)) * S.lift a ^ j.val := by
  have root : Polynomial.aeval (S.lift a) S.P = X + C t := by
    have h := (S.spec a).1
    rw [ht, map_add] at h
    have c : (param.comp Polynomial.C : k →+* PowerSeries k) = C := RingHom.ext Polynomial.coe_C
    rw [c, show param (Polynomial.X : Polynomial k) = X from Polynomial.coe_X,
      show param (Polynomial.C t) = C t from Polynomial.coe_C t] at h
    rwa [Polynomial.aeval_def, PowerSeries.algebraMap_eq]
  have h := euler_slot t _ _ _ _ _ _ root factor (divide b)
  simpa only [asPoly, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    PowerSeries.algebraMap_eq, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc] using h

/-- A finite table satisfying the initial values and ten update equations
is forced to be the actual moment table through order ten. -/
theorem verify_rows (S : Centre k) (t : k) (A B : Matrix23 k)
    (unit : ∀ n : ℕ, n < 10 → t * (n+1 : k) ≠ 0)
    (slot : ∀ a b : Fin 23, (X+C t) * derivative (S.lift a ^ b.val) =
      ∑ j : Fin 23, (C (A b j) + (X+C t) * C (B b j)) * S.lift a ^ j.val)
    (table : ℕ → Tuple5 → k)
    (initial : ∀ e, table 0 e = ∑ H ∈ design, ∏ i, ∑ j ∈ H, S.a j ^ (e i).val)
    (step : ∀ (n : ℕ), n < 10 → ∀ e, t * (n+1 : k) * table (n+1) e =
      row A (table n) e + t * row B (table n) e +
      (if n = 0 then 0 else row B (table (n-1)) e) - (n : k) * table n e)
    (test : ∀ e, Antitone e → ∀ n < 11, (∑ i, (e i).val) < 23*n → table n e = 0) :
    Pass S.lift := by
  have agree (m : ℕ) (hm : m < 11) : table m = fun d => coeff m (moment S.lift d) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => exact funext fun e => (initial e).trans (seed S e).symm
      | succ n =>
        funext e
        apply mul_left_cancel₀ (unit n (by omega))
        rw [step n (by omega), recurrence S.lift t A B slot e n, ih n (by omega) (by omega),
          ih (n-1) (by omega) (by omega)]
  apply sorted_pass
  intro e he n hn w
  have h := test e he n hn w
  rwa [agree n hn] at h

/-- Finite field identities needed from the numerical verifier, for a
specific labelling of the centre. Only orders zero through ten are used. -/
structure Certificate (S : Centre k) (t : k) (g : Polynomial k) where
  A : Matrix23 k
  B : Matrix23 k
  table : ℕ → Tuple5 → k
  divide : ∀ b : Fin 23, Polynomial.derivative (Polynomial.X ^ b.val) * g =
    asPoly (A b) + S.P * asPoly (B b)
  initial : ∀ e, table 0 e = ∑ H ∈ design, ∏ i, ∑ j ∈ H, S.a j ^ (e i).val
  step : ∀ (n : ℕ), n < 10 → ∀ e, t * (n+1 : k) * table (n+1) e =
    row A (table n) e + t * row B (table n) e +
    (if n = 0 then 0 else row B (table (n-1)) e) - (n : k) * table n e
  test : ∀ e, Antitone e → ∀ n < 11, (∑ i, (e i).val) < 23*n → table n e = 0

open M23.Kit in
theorem case_group [CharP k 23] (c : Case) (i : k) (hi : i^2 = 2*i-5)
    (S : Centre k) (hp : S.P = c.polynomial k)
    (ht : S.t = Polynomial.X + Polynomial.C (Case.value i c))
    (cert : Certificate S (Case.value i c) (c.quotient.map (ZMod.castHom (dvd_refl 23) k)))
    {H : Subgroup P23} {L : Type} [Field L]
    (emb : PowerSeries k →+* L) (he : Function.Injective emb)
    (act : ∀ σ ∈ H, ∃ g : L ≃+* L, (∀ a : Polynomial k, g (emb (param a)) = emb (param a)) ∧
      ∀ j, g (emb (S.lift j)) = emb (S.lift (σ j)))
    (tr : ∀ j : Fin 23, ∃ σ ∈ H, σ 0 = j)
    {x : P23} (hx : x ∈ H) (ord : x ^ 253 ≠ 1) : H = M23 := by
  apply S.group _ emb he act tr hx ord
  refine verify_rows S _ cert.A cert.B ?_ ?_ cert.table cert.initial cert.step cert.test
  · intro n hn
    apply mul_ne_zero (Case.value_ne i hi c)
    rw [← Nat.cast_succ, Ne, CharP.cast_eq_zero_iff k 23]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  · apply slot_of_division S _ ht _ _ _ _ cert.divide
    rw [hp, Case.polynomial, Polynomial.derivative_map, mul_comm,
      ← Polynomial.map_mul, ← c.factor]

end
end Mathieu.LocalTails.Series
