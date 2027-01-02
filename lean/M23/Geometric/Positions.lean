import M23.Geometric.Symbols

/-!
The root ζ = 8 − 11i yields the normalized positions in the same orientation as
the two residual coordinates of the sextic. We check the constants in
characteristic 23 before using the model labels.
-/
set_option autoImplicit false
namespace M23Audit.Chart
open Mathieu.LocalTails
noncomputable section
variable {k : Type*} [Field k]

def zeta (i : k) : k := 8-11*i
def pos (j : Fin 7) : Position := ![0,1,2,3,3,4,4] j
def markedValue (i : k) (j : Fin 7) : k :=
  if j = 0 then -1 else if j.val < 3 then 18*(symbols i j).1 else 11+(symbols i j).1

theorem pos_F (j : Fin 7) : pos (F j) = flip (pos j) := by
  exact (show ∀ x, pos (F x) = flip (pos x) by decide) j

theorem pos_I (j : Fin 7) : pos (I j) = pos j := by
  exact (show ∀ x, pos (I x) = pos x by decide) j

variable [CharP k 23] {i : k}

theorem zeta_three (hi : i^2 = -1) : (zeta i)^3 = i := by
  have p : (23 : k) = 0 := pzero
  unfold zeta
  linear_combination (2904-1331*i)*hi - (104+34*i)*p

theorem zeta_four (hi : i^2 = -1) : (zeta i)^4 = 11+8*i := by
  rw [show 4=3+1 by decide,pow_succ,zeta_three hi]
  unfold zeta
  linear_combination -11*hi

theorem zeta_six (hi : i^2 = -1) : (zeta i)^6 = -1 := by
  rw [show 6=3*2 by decide,pow_mul,zeta_three hi,hi]

theorem zeta_eight (hi : i^2 = -1) : (zeta i)^8 = 11-8*i := by
  have p : (23 : k) = 0 := pzero
  rw [show 8=4*2 by decide,pow_mul,zeta_four hi]
  linear_combination 64*hi + (2+8*i)*p

theorem zeta_nine (hi : i^2 = -1) : (zeta i)^9 = -i := by
  rw [show 9=6+3 by decide,pow_add,zeta_six hi,zeta_three hi,neg_one_mul]

theorem primitive (hi : i^2 = -1) : IsPrimitiveRoot (zeta i) 12 := by
  have p : (23 : k) = 0 := pzero
  have h12 : (zeta i)^12 = 1 := by
    rw [show 12=6*2 by decide,pow_mul,zeta_six hi]
    norm_num
  have h6 : (zeta i)^6 ≠ 1 := by
    intro e
    rw [zeta_six hi] at e
    apply one_ne_zero (α:=k)
    linear_combination 11*e + p
  have h4 : (zeta i)^4 ≠ 1 := by
    intro e
    have a := zeta_four hi
    have b := zeta_eight hi
    rw [show (zeta i)^8 = 1 by rw [show 8=4*2 by decide,pow_mul,e,one_pow]] at b
    rw [e] at a
    apply one_ne_zero (α:=k)
    linear_combination 8*a + 8*b + 7*p
  have d := orderOf_dvd_of_pow_eq_one h12
  have hd := Nat.le_of_dvd (by decide : 0 < 12) d
  have cert : ∀ m : Fin 13, m.val ∣ 12 → ¬m.val ∣ 6 → ¬m.val ∣ 4 → m.val = 12 := by decide
  apply IsPrimitiveRoot.iff_orderOf.mpr
  exact cert ⟨_,Nat.lt_succ_of_le hd⟩ d
    (fun h => h6 (orderOf_dvd_iff_pow_eq_one.mp h)) (fun h => h4 (orderOf_dvd_iff_pow_eq_one.mp h))

theorem location_pos (hi : i^2 = -1) (j : Fin 7) :
    location (zeta i) (pos j) = markedValue i j := by
  have p : (23 : k) = 0 := pzero
  fin_cases j <;> simp [location,exponent,pos,markedValue,symbols,
    zeta_three hi,zeta_four hi,zeta_six hi,zeta_eight hi,zeta_nine hi]
  all_goals first | linear_combination (-7*i)*p | linear_combination (7*i)*p | ring

end
end M23Audit.Chart
