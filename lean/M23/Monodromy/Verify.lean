import M23.Monodromy.Sorted
import M23.Monodromy.Seed

/-!
Soundness of the finite computation. The candidate rows are arbitrary.
The rank function may even have collisions, since the equations are
tested on all sorted tuples and the lookup key is permutation invariant.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Marked
open M23.Native.Marked Series PowerSeries

variable {K : Type} [Field K] [CharP K 23]

def table (K : Type) [Field K] (M : Array Row) (n : Nat) (e : Tuple5) : K :=
  (read (stage M n) e : K)

private theorem weight_eq (e : Tuple5) : weight e = ∑ i, (e i).val := by
  rw [weight,List.map_ofFn,List.sum_ofFn];rfl

def matrix (K : Type) [Field K] (A : Matrix) : Matrix23 K :=
  fun a b => (entry A a b : K)

omit [CharP K 23] in
private theorem apply_eq (A : Matrix) (M : Array Row) (n : Nat) (e : Tuple5) :
    (applyRow A (stage M n) e : K) = row (matrix K A) (table K M n) e := by
  have replace (b : Fin 5) (c : Fin 23) : change e b c = Function.update e b c := by
    funext a
    by_cases h : a = b
    · subst a; simp [change]
    · simp [change,h]
  unfold applyRow row
  simp only [← List.ofFn_eq_map,List.sum_ofFn,Nat.cast_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  dsimp only [matrix,table]
  split
  · rename_i h; simp [h]
  · rw [Nat.cast_mul, replace]

private theorem right_eq (t n : Nat) (hn : n < 10) (A B : Matrix) (M : Array Row) (e : Tuple5) :
    (rhs A B t n (stage M (n-1)) (stage M n) e : K) =
      row (matrix K A) (table K M n) e + (t : K) * row (matrix K B) (table K M n) e +
      (if n = 0 then 0 else row (matrix K B) (table K M (n-1)) e) -
      (n : K) * table K M n e := by
  have he : ((23 - n : Nat) : K) = -(n : K) := by
    rw [Nat.cast_sub (by omega),CharP.cast_eq_zero K 23,zero_sub]
  rw [rhs,cast_mod23]
  simp only [Nat.cast_add,Nat.cast_mul,apply_eq,apply_ite Nat.cast,Nat.cast_zero,he,
    neg_mul,sub_eq_add_neg,table]

/-- All coordinates of the seed, all update equations, and every
required zero in the triangular region are checked at their actual keys. -/
theorem pass_of_check (u : K) (hu : u^5 = u+2) (x : Pt → Five)
    (t : Nat) (A B : Matrix) (h : check M23.Data.heptadList x t A B = true)
    (S : Centre K) (hs : ∀ j, S.a j = value u (x j))
    (ht : ∀ n : Nat, n < 10 → (t : K) * (n+1 : K) ≠ 0)
    (slot : ∀ a b : Fin 23, (X+C (t : K)) * derivative (S.lift a ^ b.val) =
      ∑ j : Fin 23, (C (matrix K A b j) + (X+C (t : K)) * C (matrix K B b j)) *
        S.lift a ^ j.val) :
    Pass S.lift := by
  let vs := M23.Data.heptadList.map (M23.Native.Marked.block x)
  let seeds := ordered.map (fun e => (e,initial vs e))
  let M := build A B t seeds
  unfold check at h
  dsimp only at h
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h
  rw [List.all_eq_true] at h₀ h₁
  have first (e : Tuple5) (he : Antitone e) :
      table K M 0 e = coeff 0 (moment S.lift e) := by
    have hx : (e,initial vs e) ∈ seeds :=
      List.mem_map.mpr ⟨e,mem_ordered e he,rfl⟩
    have heq := h₀ (e,initial vs e) hx
    simp only [decide_eq_true_eq] at heq
    have hc : initial vs e = scalar (read (stage M 0) e) := heq
    have hv := congrArg (value u) hc
    rw [value_scalar] at hv
    rw [seed]
    simp only [hs]
    exact hv.symm.trans (seed_value u hu x e)
  have checked (n : Nat) (hn : n < 10) (e : Tuple5) (he : Antitone e) :
      t*(n+1)*read (stage M (n+1)) e % 23 = rhs A B t n (stage M (n-1)) (stage M n) e ∧
      (weight e < 23*(n+1) → read (stage M (n+1)) e = 0) := by
    have hh := h₁ n (List.mem_range.mpr hn)
    rw [List.all_eq_true] at hh
    have hz := hh e (mem_ordered e he)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hz
    exact hz
  have agree (n : Nat) (hn : n < 11) : table K M n = fun e => coeff n (moment S.lift e) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      funext d
      let e := d ∘ Tuple.sortDesc d
      have he : Antitone e := Tuple.antitone_sortDesc d
      have hsrt : table K M n d = table K M n e := by
        unfold table M23.Native.Marked.read e
        rw [key_sort]
      rw [hsrt,← moment_sort S.lift d]
      change table K M n e = coeff n (moment S.lift e)
      cases n with
      | zero => exact first e he
      | succ n =>
        have hh : n < 10 := Nat.lt_of_succ_lt_succ hn
        have hc := congrArg (fun a : Nat => (a : K)) (checked n hh e he).1
        change (↑(t*(n+1)*read (stage M (n+1)) e % 23) : K) = _ at hc
        rw [cast_mod23,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
          right_eq _ _ hh, ih n (by omega) (by omega), ih (n-1) (by omega) (by omega)] at hc
        apply mul_left_cancel₀ (ht n hh)
        rw [recurrence S.lift (t : K) _ _ slot e n]
        exact hc
  apply sorted_pass
  intro e he n hn hw
  cases n with
  | zero => simp at hw
  | succ n =>
    have hz := (checked n (Nat.lt_of_succ_lt_succ hn) e he).2 (by rwa [weight_eq])
    have hq := congrFun (agree (n+1) hn) e
    unfold table at hq
    rw [hz,Nat.cast_zero] at hq
    exact hq.symm

end Mathieu.LocalTails.Marked
