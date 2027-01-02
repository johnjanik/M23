import M23.Geometric.TraceCoordinate
import M23.Geometric.Coordinates

/-!
Transport the Newton residual coordinates in the trace sextic to the integral
branch coordinates. The displayed ratio identities avoid dividing by a
nonunit. Only their unit denominators are inverted in the residue field.
-/
set_option autoImplicit false
noncomputable section
namespace M23Audit.Hurwitz.Trace
open Chart
variable {R k : Type*} [CommRing R] [Field k] [CharP k 23] {π : R}

def d₂ (b : Branch π) := (b.x + 8)^2
def n₂ (b : Branch π) := π^2 * d₂ b - b.y * (b.x + 4)
def d₄ (b : Branch π) := b.x - 5
def n₄ (b : Branch π) :=
  9*π^6*d₄ b + 6*π^2*(b.x+8)*(9-b.x)*d₄ b + (9-b.x)^2*b.y

theorem quadratic_fraction (hp : π^4 = -23) (b : Branch π) :
    (coord b.x - 5) * d₂ b = π^2 * n₂ b := by
  rw [quadratic_shift, ← hp]
  unfold n₂ d₂
  linear_combination (b.x + 4) * b.hy

theorem quartic_fraction (hp : π^4 = -23) (b : Branch π) :
    (coord b.x + 1)^2 * d₄ b = π^2 * n₄ b := by
  have h : coord b.x + 1 = 3*π^4 + (b.x+8)*(9-b.x) := by
    rw [quartic_shift,hp]; ring
  rw [h]
  unfold n₄ d₄
  linear_combination -(9-b.x)^2 * b.hy

variable (r : R →+* k) (rp : r π = 0)
def U (b : Branch π) := r (n₂ b) / r (d₂ b)
def V (b : Branch π) := r (n₄ b) / r (d₄ b)

include rp

theorem quadratic_residual (b : Branch π) (hx : r b.x = 5) :
    r (d₂ b) ≠ 0 ∧ U r b = 19*r b.y ∧ U r b ^ 2 = 15 ∧ 10*(18*r b.y) = U r b := by
  have p : (23 : k) = 0 := pzero
  have dh : r (d₂ b) = 8 := by
    rw [d₂,map_pow,map_add,map_ofNat,hx]
    linear_combination 7*p
  have dn : r (d₂ b) ≠ 0 := by
    rw [dh]
    exact_mod_cast (show ((8:ℕ):k) ≠ 0 from fun h =>
      (by decide : ¬23 ∣ 8) ((CharP.cast_eq_zero_iff k 23 8).mp h))
  have b2 : r b.y ^ 2 = 11 := by
    rcases alternatives r rp b with h | h
    · exact h.2.1
    · have e : (13:k) = 0 := by linear_combination h.1 - hx
      exfalso
      apply one_ne_zero (α:=k)
      linear_combination 16*e - 9*p
  have hu : U r b = 19*r b.y := by
    unfold U
    rw [div_eq_iff dn,n₂,map_sub,map_mul,map_mul,map_pow,rp,map_add,hx,map_ofNat,dh]
    linear_combination -7*(r b.y)*p
  refine ⟨dn,hu,?_,?_⟩
  · rw [hu]
    linear_combination 361*b2 + 172*p
  · rw [hu]
    linear_combination 7*(r b.y)*p

theorem quartic_residual (b : Branch π) (hx : r b.x = -8) :
    r (d₄ b) ≠ 0 ∧ V r b = -r b.y ∧ V r b ^ 2 = 5 ∧ 11+r b.y = 11-V r b := by
  have p : (23 : k) = 0 := pzero
  have dh : r (d₄ b) = -13 := by
    rw [d₄,map_sub,map_ofNat,hx]
    ring
  have dn : r (d₄ b) ≠ 0 := by
    rw [dh]
    apply neg_ne_zero.mpr
    exact_mod_cast (show ((13:ℕ):k) ≠ 0 from fun h =>
      (by decide : ¬23 ∣ 13) ((CharP.cast_eq_zero_iff k 23 13).mp h))
  have b2 : r b.y ^ 2 = 5 := by
    rcases alternatives r rp b with h | h
    · have e : (13:k) = 0 := by linear_combination hx - h.1
      exfalso
      apply one_ne_zero (α:=k)
      linear_combination 16*e - 9*p
    · exact h.2.1
  have hv : V r b = -r b.y := by
    unfold V
    rw [div_eq_iff dn]
    simp only [n₄,map_add,map_mul,map_pow,map_sub,map_ofNat,rp,hx,dh]
    linear_combination 12*(r b.y)*p
  exact ⟨dn,hv,by rw [hv,neg_sq,b2],by rw [hv,sub_neg_eq_add]⟩

end M23Audit.Hurwitz.Trace
