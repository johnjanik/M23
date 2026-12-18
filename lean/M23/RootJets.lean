import M23.MomentJets
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.Inverse

namespace Mathieu.LocalTails
open Polynomial
noncomputable section
variable {k A : Type} [Field k] [CommRing A]

def layer (P : k[X]) (j : ℕ) := divX^[j+1] P

theorem layer_degree (P : k[X]) (j : ℕ) :
    (layer P j).natDegree = P.natDegree - (j+1) := by
  unfold layer
  induction j with
  | zero => exact natDegree_divX_eq_natDegree_tsub_one
  | succ j ih =>
    rw [Function.iterate_succ_apply', natDegree_divX_eq_natDegree_tsub_one, ih]
    omega

/-- Horner expansion of the divided difference in the second argument. -/
theorem divided (f : k →+* A) (y : A) (N : ℕ) (P : k[X]) (h : P.natDegree ≤ N) :
    P.map f - C (P.eval₂ f y) =
      (X - C y) * ∑ j : Fin N, C (y^j.val) * (layer P j.val).map f := by
  induction N generalizing P with
  | zero =>
    rw [eq_C_of_natDegree_le_zero h]
    simp
  | succ n ih =>
    have ihP := ih P.divX (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
    have decomp : P.map f = X * P.divX.map f + C (f (P.coeff 0)) := by
      simpa only [Polynomial.map_add, Polynomial.map_mul, map_X, map_C] using congrArg (Polynomial.map f) (X_mul_divX_add P).symm
    have evalP : P.eval₂ f y = y * P.divX.eval₂ f y + f (P.coeff 0) := by
      simpa only [map_add, map_mul, coe_eval₂RingHom, eval₂_X, eval₂_C] using congrArg (eval₂RingHom f y) (X_mul_divX_add P).symm
    have shift (j : Fin n) : C (y ^ j.succ.val) * (layer P j.succ.val).map f =
        C y * (C (y ^ j.val) * (layer P.divX j.val).map f) := by
      simp only [Fin.val_succ, pow_succ', map_mul, mul_assoc]
      unfold layer
      rw [Function.iterate_succ_apply]
    rw [decomp, evalP, map_add, map_mul, Fin.sum_univ_succ]
    simp only [shift, ← Finset.mul_sum, Fin.val_zero, pow_zero, map_one, one_mul]
    change _ = (X - C y) * (P.divX.map f + _)
    linear_combination C y * ihP

/-- Monicity makes every replacement cost at most 23. -/
def rootRelation {R : Type} [CommRing R] (p : k[X] →+* R) (r : Fin 23 → R)
    (P : k[X]) (deg : P.natDegree = 23) (mon : P.Monic)
    (t : k[X]) (ht : t.natDegree ≤ 1)
    (roots : ∀ i, P.eval₂ (p.comp C) (r i) = p t) : Relation p r where
  q j := (if j.val = 0 then t else 0) - C (P.coeff j.val)
  cost j := by
    split
    · rename_i h
      rw [h]
      have a := natDegree_sub_le t (C (P.coeff 0))
      rw [natDegree_C] at a
      omega
    · simp
  eqn i := by
    have h := roots i
    rw [eval₂_eq_sum_range, deg, Finset.sum_range_succ, ← deg, coeff_natDegree,
      mon, map_one, one_mul, deg] at h
    rw [Fin.sum_univ_eq_sum_range (fun j => p ((if j = 0 then t else 0) -
      C (P.coeff j)) * r i ^ j) 23]
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite p, map_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ite_true,
      pow_zero, mul_one, RingHom.comp_apply] at *
    exact eq_sub_of_add_eq' h

namespace Series

abbrev I (k : Type) [Field k] : Ideal (PowerSeries k) :=
  Ideal.span {PowerSeries.X ^ 11}

abbrev Jet (k : Type) [Field k] := PowerSeries k ⧸ I k
def cut : PowerSeries k →+* Jet k := Ideal.Quotient.mk _
def param : k[X] →+* PowerSeries k := Polynomial.coeToPowerSeries.ringHom

theorem kernel (a : k[X]) : cut (param a) = 0 ↔ X^11 ∣ a := by
  rw [cut, Ideal.Quotient.eq_zero_iff_mem, I, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
  simp only [show param a = (a : PowerSeries k) from rfl, coeff_coe]

theorem truncate (m : PowerSeries k) :
    cut (param (PowerSeries.trunc 11 m)) = cut m := by
  rw [cut, Ideal.Quotient.eq, I, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  intro i hi
  rw [map_sub, show param (PowerSeries.trunc 11 m) = (↑(PowerSeries.trunc 11 m) : PowerSeries k)
    from rfl, coeff_coe, PowerSeries.coeff_trunc, ite_eq_left hi, sub_self]

theorem cost (m : PowerSeries k) (w : ℕ)
    (h : ∀ i < 11, w < 23*i → PowerSeries.coeff i m = 0) :
    23 * (PowerSeries.trunc 11 m).natDegree ≤ w := by
  by_contra! big
  have lt := PowerSeries.natDegree_trunc_lt m 10
  have e := h _ lt big
  have zero : PowerSeries.trunc 11 m = 0 := by
    rw [← leadingCoeff_eq_zero, ← coeff_natDegree, PowerSeries.coeff_trunc, ite_eq_left lt, e]
  simp [zero] at big


instance jetNontrivial : Nontrivial (Jet k) := by
  rw [Jet, Ideal.Quotient.nontrivial_iff, I, ne_eq, Ideal.span_singleton_eq_top,
    PowerSeries.isUnit_iff_constantCoeff]
  simp

def moment (r : Fin 23 → PowerSeries k) (e : Tuple5) : PowerSeries k :=
  ∑ H ∈ design, ∏ i, ∑ j ∈ H, r j ^ (e i).val

/-- Precisely the vanishing region of the finite computation, expressed
in terms of the ordered formal roots. -/
def Pass (r : Fin 23 → PowerSeries k) : Prop :=
  ∀ (e : Tuple5) (m : ℕ), m < 11 → (∑ i, (e i).val) < 23*m →
    PowerSeries.coeff m (moment r e) = 0

def assemble {R : Type} [CommRing R] [IsDomain R] (φ : k[X] →+* R) (π : R →+* A)
    (ker : ∀ a, π (φ a) = 0 → X^11 ∣ a)
    (P : k[X]) (deg : P.natDegree = 23) (mon : P.Monic)
    (t : k[X]) (ht : t.natDegree ≤ 1) (r : Fin 23 → R)
    (roots : ∀ i, P.eval₂ (φ.comp C) (r i) = φ t)
    (separate : ∀ i j, i ≠ j → IsUnit (π (r j) - π (r i)))
    (simple : ∀ i, IsUnit ((derivative P).eval₂ (φ.comp C) (r i)))
    (M : Tuple5 → k[X]) (weight : ∀ e, 23*(M e).natDegree ≤ ∑ i, (e i).val)
    (approx : ∀ e, π (φ (M e)) = ∑ H ∈ design, ∏ i, ∑ j ∈ H, π (r j) ^ (e i).val) :
    MomentJets k R A where
  p := φ
  r := r
  rel := rootRelation φ r P deg mon t ht roots
  cut := π
  kernel := ker
  sep := separate
  F := P.map (π.comp (φ.comp C)) - C (π (φ t))
  L j := ∑ n : Fin 23, C (π (r j)^n.val) *
    (layer P n.val).map (π.comp (φ.comp C))
  factor i := by
    have h := divided (π.comp (φ.comp C)) (π (r i)) 23 P deg.le
    rwa [← hom_eval₂, roots] at h
  slope := derivative P
  slopeDeg := (natDegree_derivative_le P).trans (by omega)
  slopeEval i := by rw [derivative_sub, derivative_C, sub_zero, derivative_map, eval_map, hom_eval₂]
  simple i := by
    rw [derivative_sub, derivative_C, sub_zero, derivative_map, eval_map, ← hom_eval₂]
    exact (simple i).map _
  layer j := layer P j.val
  deg j := by rw [layer_degree, deg]; omega
  expand i j := by simp only [eval_finsetSum, eval_mul, eval_C, eval_map, hom_eval₂]
  M := M
  cost := weight
  moments := approx

def jets (P : k[X]) (deg : P.natDegree = 23) (mon : P.Monic)
    (t : k[X]) (ht : t.natDegree ≤ 1) (r : Fin 23 → PowerSeries k)
    (roots : ∀ i, P.eval₂ (param.comp C) (r i) = param t)
    (sep : Function.Injective fun i => PowerSeries.constantCoeff (r i))
    (simple : ∀ i, IsUnit ((derivative P).eval₂ (param.comp C) (r i)))
    (pass : Pass r) : MomentJets k (PowerSeries k) (Jet k) := by
  refine assemble param cut (fun a => (kernel a).mp) P deg mon t ht r roots ?_ simple
    (fun e => PowerSeries.trunc 11 (moment r e)) (fun e => cost _ _ (pass e)) ?_
  · intro i j ne
    rw [← map_sub]
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, isUnit_iff_ne_zero, sub_ne_zero]
    exact fun e => ne (sep e.symm)
  · intro e
    rw [truncate]
    simp only [moment, map_sum, map_prod, map_pow]

end Series
end
end Mathieu.LocalTails
