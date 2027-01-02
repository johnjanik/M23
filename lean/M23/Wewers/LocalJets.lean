import M23.Wewers.CentralProduct
import M23.Wewers.TailEquations

/-!
Coefficients at the two tame marks of the auxiliary Kummer equation.
The small tables are verified from a logarithmic derivative recurrence.
In particular the lower terms at a fresh tail have degrees divisible
by 3 or 4 and cancel in the marked ratio.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial Central
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
local notation "k" => ZMod 23

def delta : Tail → ℕ
  | prim7 | new15 => 4
  | prim8 | new14 => 3

def direction {R : Type*} [CommRing R] (i : Tail) (η : R) : R :=
  if i.conductor < 11 then η^10 else η

def m (i : Tail) := i.conductor % 11

variable (i : Tail)
abbrev orbitPoly := localProduct i.delta (i.direction (2 : k))
private def a (j : Fin 11) := i.direction (2 : k) ^ index j

private theorem moment (b : ℕ) (hb : b < 11) :
    ∑ j : Fin 11, (Central.n i.delta j : k) * a i j ^ (b+1) =
      if b = i.m - 1 then 11 else 0 := by
  suffices ∀ v : Fin 11, ∑ j : Fin 11, (Central.n i.delta j : k) * a i j ^ (v.val+1) =
      if v.val = i.m - 1 then 11 else 0 from this ⟨b,hb⟩
  cases i <;> decide +kernel

private theorem single (j : Fin 11) :
    let f : k[X] := 1-C (a i j)*X
    derivative (f ^ Central.n i.delta j) * (X^11 - 1) =
      f ^ Central.n i.delta j * ∑ b ∈ Finset.range 11,
        C ((Central.n i.delta j : k) * a i j ^ (b+1)) * X^b := by
  intro f
  let v := C (a i j) * X
  have hv : v ^ 11 = X ^ 11 := by
    have h : ∀ l, a i l ^ 11 = 1 := by cases i <;> decide +kernel
    unfold v; rw [mul_pow,← map_pow,h,map_one,one_mul]
  have sum : ∑ b ∈ Finset.range 11, C ((Central.n i.delta j : k) * a i j ^ (b+1)) * X^b =
      C (Central.n i.delta j : k) * C (a i j) * ∑ b ∈ Finset.range 11, v ^ b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold v
    rw [map_mul,pow_succ,map_mul,map_pow,mul_pow]
    ring
  have df : derivative f = -C (a i j) := by simp [f]
  have hn : ∀ l, 0 < Central.n i.delta l := by cases i <;> decide +kernel
  have e : f ^ Central.n i.delta j = f ^ (Central.n i.delta j - 1) * f := by
    rw [← pow_succ,Nat.sub_add_cancel (hn j)]
  rw [sum,derivative_pow,df,e,← hv,← geom_sum_mul]
  change _ = _ * (1-v) * _
  ring

theorem orbit_derivative :
    derivative i.orbitPoly * (X^11-1) = C 11 * (i.orbitPoly * X^(i.m-1)) := by
  let F := fun j : Fin 11 => (1 - C (a i j)*X) ^ Central.n i.delta j
  let M := fun (j : Fin 11) (b : ℕ) => C ((Central.n i.delta j : k) * a i j ^ (b+1)) * X^b
  change derivative (∏ j, F j) * _ = C 11 * ((∏ j, F j) * _)
  rw [derivative_prod_finset,Finset.sum_mul]
  have e (j : Fin 11) : (∏ l ∈ Finset.univ.erase j, F l) * derivative (F j) * (X^11-1) =
      (∏ l, F l) * ∑ b ∈ Finset.range 11, M j b := by
    have h : derivative (F j) * (X^11-1) = F j * ∑ b ∈ Finset.range 11, M j b := single i j
    rw [mul_assoc,h,← mul_assoc,Finset.prod_erase_mul _ F (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl (fun j _ => e j),← Finset.mul_sum, Finset.sum_comm]
  have term (b : ℕ) (hb : b ∈ Finset.range 11) :
      ∑ j, M j b = if b = i.m - 1 then C 11 * X^b else 0 := by
    unfold M
    rw [← Finset.sum_mul, ← map_sum,moment i b (Finset.mem_range.mp hb)]
    split <;> simp
  rw [Finset.sum_congr rfl term]
  have hm : i.m-1 < 11 := by cases i <;> decide
  simp only [Finset.sum_ite_eq',Finset.mem_range,ite_eq_left hm]
  ring

def jet (r : ℕ) : k :=
  let t : Fin 16 → ℕ := match i with
    | prim7 => ![1,0,0,0,0,0,0,5,0,0,0,0,0,0,1,0]
    | prim8 => ![1,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0]
    | new14 => ![1,0,0,4,0,0,8,0,0,3,0,0,3,0,14,7]
    | new15 => ![1,0,0,0,3,0,0,0,16,0,0,0,16,0,0,10]
  t (Fin.ofNat 16 r)

private theorem recurrence (r : ℕ) (hr : r < 15) :
    (if 11 ≤ r then i.jet (r-11+1) * (↑(r-11)+1) else 0) - i.jet (r+1) * (↑r+1) =
      11 * (if i.m-1 ≤ r then i.jet (r-(i.m-1)) else 0) := by
  revert hr
  generalize h : r = s
  intro hs
  interval_cases s <;> cases i <;> decide +kernel

theorem jet_eq (r : ℕ) (hr : r < 16) : i.orbitPoly.coeff r = i.jet r := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero =>
      rw [coeff_zero_eq_eval_zero,orbitPoly,localProduct_zero]
      cases i <;> decide
    | succ r =>
      have eq := congrArg (fun p : k[X] => p.coeff r) i.orbit_derivative
      rw [mul_sub,mul_one,coeff_sub,coeff_mul_X_pow',coeff_derivative,
        coeff_derivative,coeff_C_mul,coeff_mul_X_pow'] at eq
      have hh := i.recurrence r (by omega)
      have hb : i.orbitPoly.coeff (r-(i.m-1)) = i.jet (r-(i.m-1)) :=
        ih _ (by omega) (by omega)
      rw [hb] at eq
      have aux : (if 11 ≤ r then i.orbitPoly.coeff (r-11+1) * (↑(r-11)+1) else (0:k)) =
          (if 11 ≤ r then i.jet (r-11+1) * (↑(r-11)+1) else 0) := by
        split
        · rw [ih _ (by omega) (by omega)]
        · rfl
      rw [aux] at eq
      have hn : (↑r + 1 : k) ≠ 0 := by
        have h : ∀ v : Fin 15, (↑v.val + 1 : k) ≠ 0 := by decide
        exact h ⟨r,by omega⟩
      exact mul_right_cancel₀ hn (sub_right_injective (eq.trans hh.symm))

end Mathieu.LocalTails.Tail
