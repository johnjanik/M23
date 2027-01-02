import M23.Wewers.TailClosure
import Mathlib.RingTheory.PowerSeries.Basic

/-!
At infinity let w = 1/x. In characteristic 23 the reciprocal polynomial
w^23 f(1/w) has the form 1 + w^r G(w), with G(0) nonzero.
The exponent r controls the first nonconstant term and the scale of
the differences between sheets.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial
variable (i : Tail)

def gap : Tail → ℕ
  | prim7 => 14
  | prim8 => 8
  | new14 => 14
  | new15 => 10

theorem gap_pos : 0 < i.gap := by cases i <;> decide

theorem gap_n : i.n * i.gap = 2 * i.conductor := by cases i <;> decide

variable {R S : Type} [CommRing R] [CommRing S]

def rest (w : R) : R :=
  match i with
  | prim7 => 7 + 18*w^7
  | prim8 => 12 + 16*w^2 + 11*w^4 + 16*w^6 + 7*w^8 + 11*w^10 + 15*w^12 + 3*w^14
  | new14 => 5 + 6*w^7
  | new15 => 22 + 5*w^5 + 21*w^10

def recip (w : R) := 1 + w^i.gap * i.rest w

theorem rest_map (φ : R →+* S) (w : R) : φ (i.rest w) = i.rest (φ w) := by
  cases i <;> simp [rest, map_ofNat]

theorem recip_map (φ : R →+* S) (w : R) : φ (i.recip w) = i.recip (φ w) := by
  simp [recip, rest_map]

theorem recip_const {k : Type} [Field k] (x : PowerSeries k)
    (h : PowerSeries.constantCoeff x = 0) : PowerSeries.constantCoeff (i.recip x) = 1 := by
  rw [recip_map,h,recip,zero_pow i.gap_pos.ne',zero_mul,add_zero]

variable (k : Type) [Field k] [CharP k 23]

theorem rest_zero : i.rest (0 : k) ≠ 0 := by
  have nz (a : ℕ) (ha : ¬ 23 ∣ a) : (a : k) ≠ 0 :=
    fun e => ha ((CharP.cast_eq_zero_iff k 23 a).mp e)
  cases i <;> norm_num [rest]
  · exact_mod_cast nz 7 (by decide)
  · exact_mod_cast nz 12 (by decide)
  · exact_mod_cast nz 5 (by decide)
  · exact_mod_cast nz 22 (by decide)

theorem recip_eq (w : k) (hw : w ≠ 0) : (i.prodQ k).eval w⁻¹ = i.recip w / w^23 := by
  apply (eq_div_iff (pow_ne_zero _ hw)).mpr
  have hz : (23 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 23
  cases i <;> simp [prodQ, Q, H, n, recip, rest, gap, eval_ofNat] <;>
    field_simp
  · linear_combination (2*w^7 + 30*w^14 + 150*w^21) * hz
  · linear_combination (w^2 + 9*w^4 + 39*w^6 + 76*w^8 + 24*w^10 - 125*w^12 -
      160*w^14 - 17*w^16 + 83*w^18 + 55*w^20 + 11*w^22) * hz
  · linear_combination (w^7 + 6*w^14 + 5*w^21) * hz
  · linear_combination (w^5 + 4*w^10 + 9*w^15 + 5*w^20) * hz

end Mathieu.LocalTails.Tail
