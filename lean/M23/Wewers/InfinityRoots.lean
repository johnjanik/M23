import M23.Wewers.InfinityRecip
import M23.Wewers.InfinityHensel
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
Simultaneous splitting near infinity. Write w = t^(11n) and q = t^s
for s the proposed lower jump. Then w^r = q^22. Substituting w(1+qZ)
for w and cancelling q^23 gives a monic polynomial reducing to
Z^23 - r G(0) Z. Its 23 distinct residue roots give all 23 sheets.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
variable (i : Tail)
variable {k : Type} [Field k]
local notation "A" => PowerSeries k
local notation "π₀" => PowerSeries.constantCoeff (R := k)

private def expansion (w : A) : A[X] :=
  (1+X)^i.gap * i.rest (C w * (1+X))

private theorem expansion_degree (w : A) : (i.expansion w).natDegree ≤ 22 := by
  cases i <;> simp only [expansion,gap,rest] <;> compute_degree!

private theorem expand_difference (w u : A) :
    i.recip (w * (1+u)) = i.recip w + w^i.gap * u * (i.expansion w).divX.eval u := by
  have E (a : A) : (i.expansion w).eval a = (1+a)^i.gap * i.rest (w*(1+a)) := by
    have e := i.rest_map (evalRingHom a) (C w * (1+X))
    change (i.rest (C w * (1+X))).eval a = i.rest ((C w * (1+X)).eval a) at e
    simp only [eval_mul,eval_C,eval_add,eval_one,eval_X] at e
    rw [expansion,eval_mul,eval_pow,eval_add,eval_one,eval_X,e]
  have h := congrArg (eval u) (X_mul_divX_add (i.expansion w))
  rw [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero,E,E,add_zero,one_pow,one_mul,
    mul_one] at h
  rw [recip,recip,mul_pow,mul_assoc (w^i.gap),← h]
  ring

private theorem expansion_mod (w : A) (hw : π₀ w = 0) :
    ((i.expansion w).divX.map π₀).eval 0 = (i.gap : k) * i.rest (0 : k) := by
  have d : (i.expansion w).map π₀ = (1+X)^i.gap * C (i.rest (0 : k)) := by
    have e := i.rest_map (mapRingHom π₀) (C w * (1+X))
    change (i.rest (C w * (1+X))).map π₀ = i.rest ((C w * (1+X)).map π₀) at e
    simp only [Polynomial.map_mul,Polynomial.map_C,hw,C_0,zero_mul] at e
    rw [expansion,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_one,
      Polynomial.map_X,e]
    rw [i.rest_map (C : k →+* k[X]),map_zero]
  have c := congrArg (fun f => (derivative f).eval 0) d
  rw [← coeff_zero_eq_eval_zero,coeff_derivative,coeff_map,
      derivative_mul,derivative_pow,derivative_add,derivative_one,derivative_X,derivative_C] at c
  rw [← coeff_zero_eq_eval_zero,coeff_map,coeff_divX]
  simpa using c

private def shear (w q : A) : A[X] :=
  X^23 - C (i.recip w)⁻¹ * (X * (i.expansion w).divX.comp (C q * X))

private theorem shear_monic (w q : A) : (i.shear w q).Monic := by
  refine (monic_X_pow _).sub_of_left (degree_le_natDegree.trans_lt ?_)
  rw [degree_X_pow]
  norm_cast
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  apply lt_of_le_of_lt natDegree_mul_le
  apply lt_of_le_of_lt (Nat.add_le_add_left natDegree_comp_le _)
  have e := i.expansion_degree w
  have h : (C q * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans_eq natDegree_X
  rw [natDegree_X,natDegree_divX_eq_natDegree_tsub_one]
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : (i.expansion w).natDegree-1 ≤ 21) |>.trans
    (Nat.mul_le_mul_left 21 h)) 1) (by decide)

private theorem shear_mod (w q : A) (hw : π₀ w = 0) (hq : π₀ q = 0) :
    (i.shear w q).map π₀ = X^23 - X * C ((i.gap : k) * i.rest (0 : k)) := by
  rw [shear, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
    Polynomial.map_C, PowerSeries.constantCoeff_inv,i.recip_const w hw,inv_one,C_1,one_mul,
    Polynomial.map_mul, Polynomial.map_X,map_comp,Polynomial.map_mul, Polynomial.map_C,hq,
    C_0,zero_mul,← C_0,comp_C,i.expansion_mod w hw]

variable [CharP k 23]

private theorem shear_solve (w q b : A) (hw : π₀ w = 0) (hq : w^i.gap = q^22)
    (hb : (i.shear w q).IsRoot b) :
    i.recip (w*(1 + q*b)) = i.recip w * (1 + q*b)^23 := by
  rw [IsRoot.def,shear,eval_sub,sub_eq_zero,eval_pow,eval_X,eval_mul,eval_C,
      eval_mul,eval_X,eval_comp,eval_mul,eval_C,eval_X] at hb
  have h' : i.recip w * b^23 = b * (i.expansion w).divX.eval (q*b) := by
    rw [hb,← mul_assoc,PowerSeries.mul_inv_cancel _ (by rw [i.recip_const w hw];exact one_ne_zero),
      one_mul]
  have : CharP A 23 := charP_of_injective_ringHom (PowerSeries.C (R := k)).injective 23
  rw [i.expand_difference,hq,add_pow_char,one_pow,mul_pow,mul_add,mul_one,
    show i.recip w * (q^23 * b^23) = q^23 * (i.recip w * b^23) by ring,h']
  ring

private theorem shear_roots [IsAlgClosed k] (w q : A) (hw : π₀ w = 0) (hq : π₀ q = 0) :
    ∃ c : Fin 23 → A, c 0 = 0 ∧ Function.Injective (fun j => π₀ (c j)) ∧
      ∀ j, (i.shear w q).IsRoot (c j) := by
  let d : k := (i.gap : k) * i.rest 0
  have hd : d ≠ 0 := by
    apply mul_ne_zero _ (i.rest_zero k)
    rw [Ne,CharP.cast_eq_zero_iff k 23]
    cases i <;> decide
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq d (show 0 < 22 by decide)
  have hn : u ≠ 0 := by
    rintro rfl
    exact hd (hu.symm.trans (zero_pow (by decide)))
  have step (j : Fin 23) : ∃ b : A, (i.shear w q).IsRoot b ∧ π₀ b = j.val*u ∧
      (j = 0 → b = 0) := by
    by_cases hj : j = 0
    · subst j
      refine ⟨0,?_,by simp,fun _ => rfl⟩
      simp [shear,IsRoot.def]
    have red : (i.shear w q).map π₀ = X^23 - X * C d := i.shear_mod w q hw hq
    have h : (X^23 - X * C d).IsRoot (j.val*u) := by
      rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_mul,eval_X,eval_C,mul_pow,
        ← frobenius_def,_root_.map_natCast,pow_succ,hu]
      ring
    have h' : (X^23 - X * C d).derivative.eval (j.val*u) ≠ 0 := by
      rw [derivative_sub,derivative_X_pow,derivative_mul,derivative_X,derivative_C,
        CharP.cast_eq_zero k 23]
      simpa using hd
    rw [← red] at h h'
    obtain ⟨b,hb,he⟩ := series_hensel _ (i.shear_monic w q) _ h h'
    exact ⟨b,hb,he,fun h0 => (hj h0).elim⟩
  choose c hc he hzero using step
  refine ⟨c,hzero 0 rfl,?_,hc⟩
  intro a b e
  simp only [he] at e
  exact Fin.ext (CharP.natCast_injOn_Iio k 23 a.isLt b.isLt (mul_right_cancel₀ hn e))

theorem infinity_roots (k : Type) [Field k] [CharP k 23] [IsAlgClosed k] :
    ∃ c : Fin 23 → PowerSeries k, c 0 = 0 ∧
      Function.Injective (fun j => PowerSeries.constantCoeff (c j)) ∧
      ∀ j, i.recip (PowerSeries.X^(11*i.n) * (1 + PowerSeries.X^i.conductor * c j)) =
        i.recip (PowerSeries.X^(11*i.n) : PowerSeries k) *
          (1 + PowerSeries.X^i.conductor * c j)^23 := by
  let w : PowerSeries k := PowerSeries.X^(11*i.n)
  let q : PowerSeries k := PowerSeries.X^i.conductor
  have hw : PowerSeries.constantCoeff w = 0 := by
    rw [show w = _ from rfl,_root_.map_pow,PowerSeries.constantCoeff_X,
      zero_pow (by cases i <;> decide)]
  have hq : PowerSeries.constantCoeff q = 0 := by
    rw [show q = _ from rfl,_root_.map_pow,PowerSeries.constantCoeff_X,
      zero_pow (by cases i <;> decide)]
  have h : w^i.gap = q^22 := by
    unfold w q
    rw [← pow_mul,← pow_mul,Nat.mul_assoc,i.gap_n]
    congr 1
    omega
  obtain ⟨c,hc,hi,hs⟩ := i.shear_roots w q hw hq
  exact ⟨c,hc,hi,fun j => i.shear_solve w q _ hw h (hs j)⟩

end Mathieu.LocalTails.Tail
