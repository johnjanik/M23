import M23.Monodromy.Data
import M23.Wewers.TailClosure
import M23.MomentRecurrence

/-!
Verify all one-slot Euler divisions over the prime field by comparing
coefficients. The argument includes the leading term and coefficients
above the degree bound. It uses only kernel reduction on finite tables.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open M23.Native.Marked Polynomial

def matrixOver (K : Type) [Field K] (A : M23.Native.Marked.Matrix) :
    Series.Matrix23 K := fun a b => (entry A a b : K)

def euler (i : Tail) (K : Type) [Field K] : K[X] :=
  Series.asPoly (fun a => ((i.eulerVector[a.val]?.getD 0 : ℕ) : K))

private abbrev Terms := List (ℕ × ℕ)

private def terms : Tail → Terms
  | prim7 => [(23,1),(9,7),(2,18)]
  | prim8 => [(23,1),(15,12),(13,16),(11,11),(9,16),(7,7),(5,11),(3,15),(1,3)]
  | new14 => [(23,1),(9,5),(2,6)]
  | new15 => [(23,1),(13,22),(8,5),(3,21)]

private def powers (S : Terms) (K : Type) [Field K] : K[X] :=
  (S.map fun z => C (z.2 : K) * X ^ z.1).sum

private def extend (x : Pt → ℕ) (k : ℕ) := if h : k < 23 then x ⟨k,h⟩ else 0

private def shifted (a : ℕ) (x : Pt → ℕ) (k : ℕ) :=
  if a ≤ k then extend x (k-a) else 0

private def convolution (S : Terms) (x : Pt → ℕ) (k : ℕ) :=
  (S.map fun z => z.2 * shifted z.1 x k).sum

private def checkRow (i : Tail) (b : Pt) (k : Fin 46) : Prop :=
  (b.val * shifted (b.val-1) (fun a => i.eulerVector[a.val]?.getD 0) k.val) % 23 =
    (extend (entry i.remainderMatrix b) k.val +
      convolution i.terms (entry i.quotientMatrix b) k.val) % 23

private instance (i : Tail) (b : Pt) (k : Fin 46) : Decidable (i.checkRow b k) := by
  unfold checkRow
  infer_instance

set_option maxHeartbeats 3000000 in
private theorem checkRows (i : Tail) : ∀ b k, i.checkRow b k := by
  cases i <;> decide +kernel

local notation "F" => ZMod 23
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

private theorem prime_terms (i : Tail) : i.prodQ F = powers i.terms F := by
  cases i <;> simp [prodQ,Q,H,n,terms,powers] <;> ring_nf <;> reduce_mod_char
  ring_nf
  reduce_mod_char

private theorem asPoly_coeff (x : Pt → ℕ) (k : ℕ) :
    (Series.asPoly (fun a => (x a : F))).coeff k = (extend x k : F) := by
  rw [Series.asPoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [extend]
  split
  · rename_i h
    rw [Finset.sum_eq_single ⟨k,h⟩]
    · simp
    · intro b _ hb
      exact ite_eq_right (fun e => hb (Fin.ext e.symm))
    · simp
  · rename_i h
    rw [Finset.sum_eq_zero]
    · simp
    · intro b _
      exact ite_eq_right (by omega)

private theorem shifted_coeff (x : Pt → ℕ) (a k : ℕ) :
    (X^a * Series.asPoly (fun l => (x l : F))).coeff k = (shifted a x k : F) := by
  rw [coeff_X_pow_mul',asPoly_coeff,shifted]
  split <;> simp

private theorem convolution_coeff (S : Terms) (x : Pt → ℕ) (k : ℕ) :
    (powers S F * Series.asPoly (fun l => (x l : F))).coeff k = (convolution S x k : F) := by
  induction S with
  | nil => simp [powers,convolution]
  | cons z zs ih =>
    simp only [powers,List.map_cons,List.sum_cons,add_mul,coeff_add,mul_assoc,coeff_C_mul,
      shifted_coeff] at *
    simp only [convolution,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul] at *
    rw [ih]

private theorem degree_bound (x : Pt → F) : (Series.asPoly x).natDegree ≤ 22 :=
  natDegree_sum_le_of_forall_le _ _ (fun j _ =>
    (natDegree_C_mul_X_pow_le _ j.val).trans (by omega))

private theorem prime_division (i : Tail) (b : Pt) :
    derivative (X ^ b.val) * i.euler F =
      Series.asPoly (matrixOver F i.remainderMatrix b) +
        i.prodQ F * Series.asPoly (matrixOver F i.quotientMatrix b) := by
  ext k
  rw [derivative_X_pow]
  by_cases hk : k < 46
  · unfold matrixOver
    have h := congrArg (fun n : ℕ => (n : F)) (i.checkRows b ⟨k,hk⟩)
    rw [mul_assoc,coeff_C_mul,euler,shifted_coeff,coeff_add,
      asPoly_coeff,prime_terms,convolution_coeff]
    simpa only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul] using h
  · have h₁ := degree_bound (fun a => (i.eulerVector[a.val]?.getD 0 : F))
    change (i.euler F).natDegree ≤ 22 at h₁
    have h₂ := degree_bound (matrixOver F i.remainderMatrix b)
    have h₃ := degree_bound (matrixOver F i.quotientMatrix b)
    rw [coeff_eq_zero_of_natDegree_lt,coeff_eq_zero_of_natDegree_lt]
    · refine lt_of_le_of_lt (natDegree_add_le_of_le h₂
        ((natDegree_mul_le).trans (Nat.add_le_add (i.prod_monic F).2.le h₃))) ?_
      omega
    · refine lt_of_le_of_lt (natDegree_mul_le.trans
        (Nat.add_le_add (natDegree_C_mul_X_pow_le _ _) h₁)) ?_
      omega

private def eulerTerms : Tail → Terms
  | prim7 => [(1,12),(8,22),(15,19)]
  | prim8 => [(1,1),(3,13),(5,5),(7,10),(9,17)]
  | new14 => [(1,12),(8,11),(15,22)]
  | new15 => [(1,8),(6,18),(11,7)]

private theorem euler_terms (i : Tail) : i.euler F = powers i.eulerTerms F := by
  have num : ∀ b : Pt, i.eulerVector[b.val]?.getD 0 =
      (i.eulerTerms.map fun z => if b.val = z.1 then z.2 else 0).sum :=
    by cases i <;> decide +kernel
  have aux (S : Terms) (k : ℕ) :
      (powers S F).coeff k = (((S.map fun z => if k = z.1 then z.2 else 0).sum : ℕ) : F) := by
    induction S with
    | nil => simp [powers]
    | cons z zs ih =>
      simp only [powers,List.map_cons,List.sum_cons,coeff_add,coeff_C_mul_X_pow,
        Nat.cast_add] at *
      rw [ih]
      split <;> simp
  ext k
  rw [euler,asPoly_coeff,aux,extend]
  split
  · rename_i h
    rw [num]
  · rename_i h
    have big : ∀ z ∈ i.eulerTerms, k ≠ z.1 := by
      have le : ∀ z ∈ i.eulerTerms, z.1 < 23 := by cases i <;> decide
      intro z hz
      exact ne_of_gt (lt_of_lt_of_le (le z hz) (le_of_not_gt h))
    have nil : ∀ S : Terms, (∀ z ∈ S, k ≠ z.1) →
        (S.map fun z => if k = z.1 then z.2 else 0).sum = 0 := by
      intro S hs
      induction S with
      | nil => rfl
      | cons z zs ih =>
        simp only [List.map_cons,List.sum_cons,ite_eq_right (hs z (List.mem_cons_self ..)),
          ih (fun x hx => hs x (List.mem_cons_of_mem _ hx)),add_zero]
    rw [nil _ big]

private theorem prime_factor (i : Tail) :
    i.prodQ F = i.euler F * derivative (i.prodQ F) := by
  rw [prime_terms,euler_terms]
  cases i <;> simp only [terms,eulerTerms,powers,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,derivative_mul,derivative_X_pow,derivative_add,
     map_natCast,derivative_natCast] <;>
    ring_nf <;> reduce_mod_char

variable {K : Type} [Field K] [CharP K 23]
private theorem base_change (i : Tail) :
    (i.prodQ F).map (ZMod.castHom (dvd_refl 23) K) = i.prodQ K := by
  obtain ⟨hq,hh,_⟩ := i.map_equations F (ZMod.castHom (dvd_refl 23) K)
  rw [prodQ,Polynomial.map_mul,Polynomial.map_pow,hq,hh,prodQ]

private theorem data_change (x : Pt → ℕ) :
    (Series.asPoly (fun b => (x b : F))).map (ZMod.castHom (dvd_refl 23) K) =
    Series.asPoly (fun b => (x b : K)) := by
  simp [Series.asPoly,Polynomial.map_sum]

theorem euler_factor (i : Tail) : i.prodQ K = i.euler K * derivative (i.prodQ K) := by
  have h := congrArg (Polynomial.map (ZMod.castHom (dvd_refl 23) K)) i.prime_factor
  rwa [Polynomial.map_mul,← derivative_map,base_change,euler,data_change] at h

theorem factor_poly (i : Tail) (K : Type) [Field K] [CharP K 23] :
    ∃ g : K[X], i.prodQ K = g * derivative (i.prodQ K) :=
  ⟨i.euler K,i.euler_factor⟩

theorem euler_division (i : Tail) (b : Pt) :
    derivative (X ^ b.val) * i.euler K =
      Series.asPoly (matrixOver K i.remainderMatrix b) +
        i.prodQ K * Series.asPoly (matrixOver K i.quotientMatrix b) := by
  have h := congrArg (Polynomial.map (ZMod.castHom (dvd_refl 23) K)) (i.prime_division b)
  unfold matrixOver at h ⊢
  rw [Polynomial.map_mul,← derivative_map,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_add,
    Polynomial.map_mul,base_change,euler,data_change,data_change,data_change] at h
  exact h

open PowerSeries in
theorem slot (i : Tail) (S : Series.Centre K) (hp : S.P = i.prodQ K)
    (ht : S.t = Polynomial.X + Polynomial.C (i.centreValue : K)) :
    ∀ a b : Fin 23, (PowerSeries.X+PowerSeries.C (i.centreValue : K)) *
      PowerSeries.derivative (S.lift a ^ b.val) = ∑ j : Fin 23,
        (PowerSeries.C (matrixOver K i.remainderMatrix b j) +
         (PowerSeries.X+PowerSeries.C (i.centreValue : K)) *
           PowerSeries.C (matrixOver K i.quotientMatrix b j)) * S.lift a ^ j.val := by
  apply Series.slot_of_division S _ ht (i.euler K)
  · rw [hp];exact i.euler_factor
  · rw [hp];exact i.euler_division

end Mathieu.LocalTails.Tail
