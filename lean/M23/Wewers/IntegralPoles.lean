import M23.Wewers.IntegralDifferential
import M23.Wewers.IntegralMatchGroup

/-! The logarithmic residues are the signed exponents of the two
marked wild orbits. The sign distinguishes the two Mathieu classes. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial M23.Kit M23.Data
variable {k : Type} [Field k] [CharP k 23] {ζ : k}

def polePoly (b : k) := (X^11-1)*(X^11-C b)
def simpleResidue (b : k) (j : Position) (x : k) (r : k) : Prop :=
  (polePoly b).eval x = 0 ∧ (polePoly b).derivative.eval x ≠ 0 ∧
  11*(1-b)*x^(jump j-1) / (polePoly b).derivative.eval x = r ∧ r ≠ 0

private theorem weight_at {d : ℕ} (hd : d = 3 ∨ d = 4)
    (l : Fin 11) {r : k} (hr : r^d = 1) :
    (n d l : k)*(r*z l)^10 = (r*z l)^(10-d) := by
  have eq : (n d l : k) = (z l : k)^(11-d) := by
    have e : (n d l : ZMod 23) = (z l : ZMod 23)^(11-d) := ZMod.natCast_zmod_val _
    simpa only [map_natCast,map_pow] using congrArg (ZMod.castHom (dvd_refl 23) k) e
  have t : (n d l : k)*(r*z l)^d = 1 := by
    rw [eq,mul_pow,hr,one_mul,← pow_add,Nat.sub_add_cancel (by omega : d ≤ 11),root]
  conv_lhs => rw [show 10 = d+(10-d) from (by omega),pow_add,← mul_assoc,t,one_mul]

omit [CharP k 23] in
private theorem deriv_at (b x : k) :
    (polePoly b).derivative.eval x =
      11*x^10*(x^11-b)+(x^11-1)*(11*x^10) := by
  norm_num [polePoly,derivative_mul]

theorem signed_residues (hz : IsPrimitiveRoot ζ 12) (j : Position) (l : Fin 11) :
    let b := location ζ j
    let r := location ζ (flip j)
    let m := n (11-jump j) l
    simpleResidue b j (z l) m ∧ simpleResidue b j (r*z l) (-m) ∧
    ConjClasses.mk (G₂^m) = C23A ∧ ConjClasses.mk (G₂^m)⁻¹ = C23B ∧ C23A ≠ C23B := by
  intro b r m
  have hd : 11-jump j = 3 ∨ 11-jump j = 4 := by unfold jump;split <;> decide
  have hr : r^(11-jump j) = 1 := by
    rw [show jump j = jump (flip j) from (show ∀ l, jump l = jump (flip l) by decide) j]
    exact (location_signature hz _).2.1
  have hn : (11:k) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=11),Ne,CharP.cast_eq_zero_iff k 23];decide
  have h1 : 1-b ≠ 0 := sub_ne_zero.mpr (location_signature hz j).1.symm
  have h2 : b-1 ≠ 0 := sub_ne_zero.mpr (location_signature hz j).1
  have ha : (z l : k)^11 = 1 := root l
  have hb : (r*z l)^11 = b := by rw [mul_pow,ha,mul_one];exact second_mark hz j
  have hz' : (z l : k) ≠ 0 := fun e => zero_ne_one (by simpa only [e,zero_pow (by decide : 11 ≠ 0)] using ha)
  have hr' : r*z l ≠ 0 := mul_ne_zero (pow_ne_zero _ (hz.ne_zero (by decide))) hz'
  have ea : (m:k)*(z l:k)^10 = (z l:k)^(jump j-1) := by
    simpa only [one_mul,show 10-(11-jump j) = jump j-1 by unfold jump;split <;> decide] using
      weight_at hd l (one_pow (11-jump j) : (1:k)^(11-jump j) = 1)
  have eb : (m:k)*(r*z l)^10 = (r*z l)^(jump j-1) := by
    simpa only [show 10-(11-jump j) = jump j-1 by unfold jump;split <;> decide] using weight_at hd l hr
  have nz : (m:k) ≠ 0 := fun h => pow_ne_zero _ hz' (ea.symm.trans (by rw [h,zero_mul]))
  have da : (polePoly b).derivative.eval (z l : k) ≠ 0 := by simp [deriv_at,ha,hn,hz',h1]
  have db : (polePoly b).derivative.eval (r*z l) ≠ 0 := by simp [deriv_at,hb,hn,hr',h2]
  refine ⟨⟨by simp [polePoly,ha],da,?_,nz⟩,⟨by simp [polePoly,hb],db,?_,neg_ne_zero.mpr nz⟩,
    Marking.ordered j l⟩
  · rw [div_eq_iff da,deriv_at,ha,← ea];ring
  · rw [div_eq_iff db,deriv_at,hb,← eb];ring

end Mathieu.LocalTails.Central
