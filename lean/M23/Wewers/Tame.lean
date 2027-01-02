import M23.Wewers.TailEtale

/-!
Tame charts of the degree-23 quotient at all nilpotent coefficient levels.
The primitive charts have T = D²B with B a unit along D = 0. The new
charts are formally étale on the entire affine line.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial TailBasis IsLocalization

variable (i : Tail) (R : Type) [CommRing R]

abbrev Source := chart (i.Q R) i.n
abbrev coeff := inc (i.Q R) i.n
abbrev radical := y (i.Q R) i.n
abbrev target := parameter (i.Q R) (i.H R) i.n
abbrev D := i.coeff R (i.critical R)
abbrev openChart := Localization.Away (i.target R)

theorem basis [Nontrivial R] :
    letI := coverModule (i.Q R) (i.H R) i.n
    Nonempty (Module.Basis (Fin 23) R[X] (i.Source R)) := by
  obtain ⟨hq,hh,hn,hd⟩ := i.monic_degree R
  exact rank23 _ _ _ hq hh hn hd

def remaining : i.Source R :=
  match i with
  | prim7 => prim7.coeff R (X^7+12)
  | prim8 => prim8.radical R * prim8.coeff R (X^2-1)
  | new14 => new14.target R
  | new15 => new15.target R

theorem factor : i.target R = i.D R ^ 2 * i.remaining R := by
  have e := power (i.Q R) i.n
  cases i with
  | prim7 =>
    rw [show prim7.n = 1 from rfl,pow_one] at e
    change prim7.radical R = prim7.coeff R ((X^8+17*X)^2*(X^7+12)) at e
    rw [map_mul,map_pow] at e
    change prim7.radical R * prim7.coeff R 1 = _ ^ 2 * prim7.coeff R (X^7+12)
    rw [map_one,mul_one]; exact e
  | prim8 =>
    change prim8.radical R * prim8.coeff R ((X^4+6*X^2+4)^2*(X^2-1)) =
      prim8.coeff R (X^4+6*X^2+4) ^ 2 * (prim8.radical R * prim8.coeff R (X^2-1))
    rw [map_mul,map_pow,mul_left_comm]
  | new14 | new15 => simp only [D,critical,map_one,one_pow,one_mul,remaining]

theorem principal_etale (hp : IsNilpotent (23 : R)) :
    (aeval (R := R) (algebraMap (i.Source R) (i.openChart R) (i.target R))).toRingHom.FormallyEtale := by
  have hn : 0 < i.n := by cases i <;> decide
  apply formally_etale (i.Q R) (i.H R) i.n (i.target R) hn
  let f := algebraMap (i.Source R) (i.openChart R)
  have hd : IsUnit (f (i.D R)) := by
    have e : IsUnit (f (i.target R)) := Away.algebraMap_isUnit _
    apply isUnit_of_dvd_unit (_root_.map_dvd f _) e
    rw [factor,pow_two,mul_assoc]
    exact dvd_mul_right _ _
  rw [jac,jacobian,map_mul,map_mul]
  exact hd.mul (((i.unit_cofactor R hp).map (i.coeff R)).map f)

theorem new_etale (hp : IsNilpotent (23 : R)) (h : i = new14 ∨ i = new15) :
    (aeval (R := R) (i.target R)).toRingHom.FormallyEtale := by
  have : Away (1 : i.Source R) (i.Source R) := by
    apply IsLocalization.self
    rintro _ ⟨m,rfl⟩
    change IsUnit ((1 : i.Source R)^m)
    exact isUnit_one.pow _
  have hn : 0 < i.n := by cases i <;> decide
  apply formally_etale (D := i.Source R) (i.Q R) (i.H R) i.n 1 hn
  have he : i.critical R = 1 := by rcases h with rfl|rfl <;> rfl
  rw [jac,jacobian,he,one_mul,Algebra.algebraMap_self_apply]
  exact (i.unit_cofactor R hp).map _

private def remainderTerm : R[X] :=
  match i with
  | prim7 => 7*X^6
  | prim8 => 4*X*(X^3+X) + (3*X^2+1)*(X^2-1)
  | new14 | new15 => i.cofactor R

private theorem first_order (h : i = prim7 ∨ i = prim8) :
    i.coeff R (i.cofactor R) =
      2 * i.coeff R (derivative (i.critical R)) * i.remaining R *
        ((i.n : i.Source R) * i.radical R ^ (i.n-1)) +
      i.D R * i.coeff R (i.remainderTerm R) := by
  rcases h with rfl|rfl
  · have e : prim7.cofactor R =
        2 * derivative (prim7.critical R) * (X^7+12) +
        prim7.critical R * prim7.remainderTerm R := by
      norm_num [critical,cofactor,errorTerm,residue,remainderTerm,derivative_add,
        derivative_mul,derivative_pow,map_ofNat]
      ring
    rw [e, map_add, map_mul, map_mul, map_mul, map_ofNat]
    have hp : prim7.radical R ^ (prim7.n-1) = 1 := pow_zero _
    rw [hp, show (prim7.n : prim7.Source R) = 1 from Nat.cast_one,one_mul,mul_one]
    rfl
  · have e : prim8.cofactor R =
        4 * derivative (prim8.critical R) * (X^2-1) * prim8.Q R +
        prim8.critical R * prim8.remainderTerm R := by
      norm_num [critical,cofactor,errorTerm,residue,remainderTerm,Q,derivative_add,
        derivative_mul,derivative_pow,map_ofNat]
      ring
    have hq : prim8.coeff R (prim8.Q R) = prim8.radical R ^ 2 := (power _ _).symm
    rw [e, map_add, map_mul, map_mul, map_mul, map_mul, map_ofNat,hq]
    have hp : prim8.radical R ^ (prim8.n-1) = prim8.radical R := pow_one _
    rw [hp, show (prim8.n : prim8.Source R) = 2 by norm_num [n]]
    simp only [D,remaining]
    ring

/-- Along the critical divisor the coefficient of D² is invertible.
The two other units give the triangular Jacobian of the equations
D(x)=s and y^n=Q(x), so D is itself a local parameter there. -/
theorem tame_at (hp : IsNilpotent (23 : R)) {S : Type} [CommRing S]
    (φ : i.Source R →+* S) (hz : φ (i.D R) = 0) :
    IsUnit (2 : S) ∧ IsUnit (φ (i.coeff R (derivative (i.critical R)))) ∧
    IsUnit (φ (i.remaining R)) ∧
    IsUnit (φ ((i.n : i.Source R) * i.radical R ^ (i.n-1))) := by
  by_cases h : i = prim7 ∨ i = prim8
  · have hu := ((i.unit_cofactor R hp).map (i.coeff R)).map φ
    rw [first_order i R h, map_add, map_mul φ (i.D R), hz, zero_mul, add_zero,
      map_mul,map_mul,map_mul,map_ofNat] at hu
    have h₁ := isUnit_of_mul_isUnit_left hu
    have h₂ := isUnit_of_mul_isUnit_left h₁
    exact ⟨isUnit_of_mul_isUnit_left h₂,isUnit_of_mul_isUnit_right h₂,
      isUnit_of_mul_isUnit_right h₁,isUnit_of_mul_isUnit_right hu⟩
  · have he : i.critical R = 1 := by cases i <;> first | rfl | simp at h
    rw [D, he,map_one,map_one] at hz
    have := subsingleton_of_zero_eq_one hz.symm
    exact ⟨isUnit_of_subsingleton _,isUnit_of_subsingleton _,
      isUnit_of_subsingleton _,isUnit_of_subsingleton _⟩

end Mathieu.LocalTails.Tail
