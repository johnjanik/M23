import M23.LocalTails
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Nilpotent.Basic

/-!
Integral equations for the two pairs of degree-23 quotient covers.
The factorization in the first row matters over rings with 23 nonzero.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
open Polynomial

inductive Tail where
  | prim7 | prim8 | new14 | new15
  deriving DecidableEq

namespace Tail

def primitive (j : Position) : Tail := if jump j = 7 then prim7 else prim8
def fresh (j : Position) : Tail := if jump j = 7 then new15 else new14

def conductor : Tail → ℕ
  | prim7 => 7
  | prim8 => 8
  | new14 => 14
  | new15 => 15

theorem jumps : ∀ j : Position, (primitive j).conductor = jump j ∧
    (fresh j).conductor = 22 - jump j := by decide

def n : Tail → ℕ
  | prim7 => 1
  | prim8 | new14 => 2
  | new15 => 3

variable (i : Tail) (R : Type) [CommRing R]

def Q : R[X] :=
  match i with
  | prim7 => (X^8 + 17*X)^2 * (X^7+12)
  | prim8 => X^3+X
  | new14 => X^7+1
  | new15 => X^5+17

def H : R[X] :=
  match i with
  | prim7 => 1
  | prim8 => (X^4+6*X^2+4)^2 * (X^2-1)
  | new14 => X^8+11*X
  | new15 => X^6+2*X

def critical : R[X] :=
  match i with
  | prim7 => X^8+17*X
  | prim8 => X^4+6*X^2+4
  | new14 | new15 => 1

def errorTerm : R[X] :=
  match i with
  | prim7 => X^14+15*X^7+17
  | prim8 => X^8+4*X^6+X^4-2*X^2-1
  | new14 => X^14+5*X^7
  | new15 => X^10+14*X^5+4

def residue : Tail → ℕ
  | prim7 => 17
  | prim8 => 19
  | new14 => 22
  | new15 => 10

def cofactor : R[X] := 23 * i.errorTerm R + i.residue

/-- On y^n=Q(x), the determinant for the equations Q(x)-y^n=0,
yH(x)-T=0 is Q'H+nQH'. -/
theorem jacobian :
    derivative (i.Q R) * i.H R + (i.n : R[X]) * i.Q R * derivative (i.H R) =
      i.critical R * i.cofactor R := by
  cases i <;> norm_num [Q, H, critical, cofactor, residue, errorTerm, n,
    derivative_mul, derivative_pow, derivative_add, derivative_sub, map_ofNat] <;> ring

theorem unit_residue (h : IsNilpotent (23 : R)) : IsUnit (i.residue : R) := by
  have aux (u v w : R) (he : v * u = w * 23 + 1) : IsUnit u := by
    apply isUnit_of_mul_isUnit_right (x := v)
    rw [he]
    apply IsNilpotent.isUnit_add_one
    obtain ⟨m,hm⟩ := h
    exact ⟨m,by rw [mul_pow,hm,mul_zero]⟩
  cases i
  · exact aux _ 19 14 (by norm_num [residue])
  · exact aux _ 17 14 (by norm_num [residue])
  · exact aux _ 22 21 (by norm_num [residue])
  · exact aux _ 7 3 (by norm_num [residue])

theorem unit_cofactor (h : IsNilpotent (23 : R)) : IsUnit (i.cofactor R) := by
  have e : IsUnit (i.residue : R[X]) := by simpa using (i.unit_residue R h).map C
  refine IsNilpotent.isUnit_add_right_of_commute ?_ e (Commute.all _ _)
  have h' : IsNilpotent (23 : R[X]) := by simpa only [map_ofNat] using h.map (C : R →+* R[X])
  obtain ⟨m,hm⟩ := h'
  exact ⟨m,by rw [mul_pow,hm,zero_mul]⟩

theorem monic_degree [Nontrivial R] :
    (i.Q R).Monic ∧ (i.H R).Monic ∧ 0 < i.n ∧
    (i.Q R).natDegree + i.n * (i.H R).natDegree = 23 := by
  have aux (P : R[X]) (m : ℕ) (h : P.natDegree ≤ m) (e : P.coeff m = 1) :
      P.Monic ∧ P.natDegree = m :=
    ⟨monic_of_natDegree_le_of_coeff_eq_one m h e,
      natDegree_eq_of_le_of_coeff_ne_zero h (by rw [e]; exact one_ne_zero)⟩
  cases i
  · have hq := aux (Q prim7 R) 23 (by simp only [Q]; compute_degree!) (by simp only [Q]; compute_degree!)
    have hh := aux (H prim7 R) 0 (by simp only [H]; compute_degree!) (by simp only [H]; compute_degree!)
    exact ⟨hq.1,hh.1,by decide,by rw [hq.2,hh.2]; decide⟩
  · have hq := aux (Q prim8 R) 3 (by simp only [Q]; compute_degree!) (by simp only [Q]; compute_degree!)
    have hh := aux (H prim8 R) 10 (by simp only [H]; compute_degree!) (by simp only [H]; compute_degree!)
    exact ⟨hq.1,hh.1,by decide,by rw [hq.2,hh.2]; decide⟩
  · have hq := aux (Q new14 R) 7 (by simp only [Q]; compute_degree!) (by simp only [Q]; compute_degree!)
    have hh := aux (H new14 R) 8 (by simp only [H]; compute_degree!) (by simp only [H]; compute_degree!)
    exact ⟨hq.1,hh.1,by decide,by rw [hq.2,hh.2]; decide⟩
  · have hq := aux (Q new15 R) 5 (by simp only [Q]; compute_degree!) (by simp only [Q]; compute_degree!)
    have hh := aux (H new15 R) 6 (by simp only [H]; compute_degree!) (by simp only [H]; compute_degree!)
    exact ⟨hq.1,hh.1,by decide,by rw [hq.2,hh.2]; decide⟩

theorem map_equations {S : Type} [CommRing S] (φ : R →+* S) :
    (i.Q R).map φ = i.Q S ∧ (i.H R).map φ = i.H S ∧
      (i.critical R).map φ = i.critical S := by
  cases i <;> simp [Q,H,critical]

end Tail
end Mathieu.LocalTails
