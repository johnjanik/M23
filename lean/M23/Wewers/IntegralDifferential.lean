import M23.Wewers.IntegralDerivation
import M23.Wewers.CentralLocal

/-! The differential of the actual reduced Kummer ratio. The two
coordinates on the central projective line are a and 1/a. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial
variable {k : Type} [Field k] [CharP k 23] {ζ : k}

def omegaAt (b : k) (j : Position) (x : k) :=
  11*(1-b)*x^(jump j-1) / ((x^11-1)*(x^11-b))

omit [CharP k 23] in
theorem coord_ne (a : k) : (RatFunc.X : RatFunc k)^11 ≠ RatFunc.C a := by
  have h := RatFunc.algebraMap_ne_zero (X_pow_sub_C_ne_zero (by decide : 0 < 11) a)
  rwa [map_sub,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C,sub_ne_zero] at h

theorem actual_dlog (hz : IsPrimitiveRoot ζ 12) (j : Position) :
    let f := ratio (11-jump j) 2 (location ζ (flip j))
    f ≠ 0 ∧ coordinateDerivative k f / f = omegaAt (RatFunc.C (location ζ j)) j RatFunc.X := by
  intro f
  let r := RatFunc.C (location ζ (flip j))
  have hd : 11-jump j = 3 ∨ 11-jump j = 4 := by unfold jump;split <;> decide
  have hr : r^(11-jump j) = 1 := by
    rw [show r = _ from rfl,← map_pow,show jump j = jump (flip j) from
      (show ∀ l, jump l = jump (flip l) by decide) j,(location_signature hz _).2.1,map_one]
  have h1 : (RatFunc.X : RatFunc k)^11 ≠ 1 := by simpa using coord_ne (1:k)
  have he : r^11 = RatFunc.C (location ζ j) := by
    rw [show r = _ from rfl,← map_pow,second_mark hz j]
  have e := logarithmic (coordinateDerivative k) _ hd RatFunc.X r coordinate_X
    (coordinate_C _) hr h1 (by rw [he];exact coord_ne _)
  rw [he,show 10-(11-jump j) = jump j-1 by unfold jump;split <;> decide] at e
  unfold f
  rw [ratio_eq_kummer]
  exact e

theorem omega_character (b x : k) (j : Position) :
    omegaAt b j (2*x) * 2 = 2^(jump j) * omegaAt b j x := by
  unfold omegaAt
  rw [mul_pow,mul_pow (2:k) x 11,primitive_two.pow_eq_one,one_mul,div_mul_eq_mul_div,mul_div_assoc']
  congr 1
  unfold jump
  split <;> norm_num <;> ring

omit [CharP k 23] in
theorem infinity_expression (b x : k) (j : Position) (hx : x ≠ 0) :
    omegaAt b j x⁻¹ * (-(x^2)⁻¹) =
      -(11*(1-b))*x^(22-jump j-1) / ((1-x^11)*(1-b*x^11)) := by
  have eq (a : k) : x⁻¹^11-a = (1-a*x^11)/x^11 := by
    rw [inv_pow]
    field_simp
  unfold omegaAt
  rw [eq 1,eq b,one_mul,div_mul_div_comm,div_div_eq_mul_div,div_mul_eq_mul_div]
  congr 1
  unfold jump
  split <;> norm_num <;> field_simp

/-- An order certificate in a fixed coordinate. Both residual polynomials
are units at the origin, so equality away from zero on the inverse chart
cannot hide an additional zero or pole there. -/
def OrderAtZero (f : k → k) (n : ℕ) : Prop :=
  ∃ A B : k[X], A.eval 0 ≠ 0 ∧ B.eval 0 ≠ 0 ∧
    ∀ x : k, x ≠ 0 → f x = x^n * A.eval x / B.eval x

theorem order_witnesses (hz : IsPrimitiveRoot ζ 12) (j : Position) :
    let b := location ζ j
    OrderAtZero (omegaAt b j) (jump j-1) ∧
    OrderAtZero (fun x => omegaAt b j x⁻¹ * (-(x^2)⁻¹)) (22-jump j-1) := by
  intro b
  have nb : b ≠ 0 := pow_ne_zero _ (hz.ne_zero (by decide))
  have ne : 1-b ≠ 0 := sub_ne_zero.mpr (location_signature hz j).1.symm
  have h11 : (11:k) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=11),Ne,CharP.cast_eq_zero_iff k 23];decide
  refine ⟨⟨C (11*(1-b)),(X^11-1)*(X^11-C b),?_,?_,fun x _ => ?_⟩,
    ⟨C (-(11*(1-b))),(1-X^11)*(1-C b*X^11),?_,?_,fun x hx => ?_⟩⟩
  · rw [eval_C];exact mul_ne_zero h11 ne
  · simpa using nb
  · simp only [omegaAt,eval_C,eval_mul,eval_sub,eval_pow,eval_X,eval_one,mul_comm (11*(1-b))]
  · rw [eval_C]; exact neg_ne_zero.mpr (mul_ne_zero h11 ne)
  · simp
  · dsimp only
    rw [infinity_expression b x j hx]
    simp only [eval_C,eval_mul,eval_sub,eval_pow,eval_X,eval_one,mul_comm (-(11*(1-b)))]

end Mathieu.LocalTails.Central
