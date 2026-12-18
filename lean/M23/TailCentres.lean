import M23.HenselTails
import Mathlib.Tactic.ComputeDegree

namespace Mathieu.LocalTails.Series
open Polynomial
noncomputable section

inductive Case | seven | eight | fifteen

namespace Case
local notation "F" => ZMod 23
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

def poly : Case → F[X]
  | seven => X^23 + 5*X^9 + 6*X^2
  | eight => X^23 + 12*X^15 + 16*X^13 + 11*X^11 + 16*X^9 + 7*X^7 + 11*X^5 + 15*X^3 + 3*X
  | fifteen => X^23 + 22*X^13 + 5*X^8 + 21*X^3

def quotient : Case → F[X]
  | seven => 22*X^15 + 11*X^8 + 12*X
  | eight => 17*X^9 + 10*X^7 + 5*X^5 + 13*X^3 + X
  | fifteen => 7*X^11 + 18*X^6 + 8*X

theorem mon (c : Case) : c.poly.Monic := by cases c <;> simp only [poly] <;> monicity!
theorem deg (c : Case) : c.poly.natDegree = 23 := by cases c <;> simp only [poly] <;> compute_degree!

theorem factor (c : Case) : c.poly = derivative c.poly * c.quotient := by
  cases c <;> simp only [poly, quotient, derivative_mul, derivative_X_pow, derivative_add, derivative_ofNat, derivative_X, map_natCast] <;>
    ring_nf <;> reduce_mod_char

variable {k : Type} [Field k] [CharP k 23]

def polynomial (c : Case) (k : Type) [Field k] [CharP k 23] : k[X] :=
  c.poly.map (ZMod.castHom (dvd_refl 23) k)

theorem divides (c : Case) : derivative (c.polynomial k) ∣ c.polynomial k := by
  unfold polynomial
  refine ⟨c.quotient.map (ZMod.castHom (dvd_refl 23) k), ?_⟩
  rw [derivative_map, ← Polynomial.map_mul, ← c.factor]

def value (i : k) : Case → k
  | seven => 1
  | eight => i + 4
  | fifteen => 2

theorem value_ne (i : k) (hi : i^2 = 2*i-5) (c : Case) : value i c ≠ 0 := by
  have h29 : (29 : k) ≠ 0 := by
    have h : (29 : ZMod 23) ≠ 0 := by decide
    simpa only [map_ofNat] using (map_ne_zero_iff (ZMod.castHom (dvd_refl 23) k)
      (ZMod.castHom (dvd_refl 23) k).injective).mpr h
  cases c with
  | seven => exact one_ne_zero
  | eight =>
    intro h
    change i + 4 = 0 at h
    rw [eq_neg_of_add_eq_zero_left h] at hi
    apply h29
    linear_combination hi
  | fifteen =>
    have h : (2 : ZMod 23) ≠ 0 := by decide
    simpa only [value, map_ofNat] using (map_ne_zero_iff (ZMod.castHom (dvd_refl 23) k)
      (ZMod.castHom (dvd_refl 23) k).injective).mpr h

theorem simple_fibre (c : Case) {t : k} (ht : t ≠ 0) :
    (c.polynomial k - C t).Separable := by
  rw [separable_def, derivative_sub, derivative_C, sub_zero]
  obtain ⟨q,hq⟩ := c.divides (k := k)
  have h : IsCoprime (-C t) (derivative (c.polynomial k)) := by
    refine ⟨-C t⁻¹,0,?_⟩
    rw [neg_mul_neg, ← map_mul, inv_mul_cancel₀ ht, map_one, zero_mul, add_zero]
  simpa only [← hq, sub_eq_neg_add] using h.add_mul_left_left q

theorem exists_centre [IsAlgClosed k] (i : k) (hi : i^2 = 2*i-5) (c : Case) :
    ∃ S : Centre k, S.P = c.polynomial k ∧ S.t = X + C (value i c) := by
  classical
  let t := value i c
  have ht := value_ne i hi c
  let Q := c.polynomial k - C t
  have mon : (c.polynomial k).Monic := c.mon.map _
  have deg : (c.polynomial k).natDegree = 23 := (c.mon.natDegree_map _).trans c.deg
  have d : Q.natDegree = 23 := natDegree_sub_C.trans deg
  have ne : Q ≠ 0 := by intro e; simp [e] at d
  have card : Q.roots.toFinset.card = 23 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (c.simple_fibre ht)),
      ← (IsAlgClosed.splits Q).natDegree_eq_card_roots, d]
  let e := (Finset.equivFinOfCardEq card).symm
  let a (j : Fin 23) := (e j).val
  have root (j) : (c.polynomial k).eval (a j) = t := by
    have h := (mem_roots ne).mp (Multiset.mem_toFinset.mp (e j).property)
    change (c.polynomial k - C t).eval (a j) = 0 at h
    rwa [eval_sub, eval_C, sub_eq_zero] at h
  have simple (j) : (derivative (c.polynomial k)).eval (a j) ≠ 0 := by
    obtain ⟨q,hq⟩ := c.divides (k := k)
    intro h
    apply ht
    change t = 0
    rw [← root j, hq, eval_mul, h, zero_mul]
  refine ⟨⟨c.polynomial k,deg,mon,X + C t,by compute_degree!,a,
    fun x y h => e.injective (Subtype.ext h), ?_, simple⟩,rfl,rfl⟩
  intro j
  simp [root]

end Case
end
end Mathieu.LocalTails.Series
