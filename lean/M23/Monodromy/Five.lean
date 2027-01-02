import M23.Monodromy.Data
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Interpretation of the finite arithmetic directly in the chosen field.
No assumption about an implementation of finite extensions is needed. -/
set_option autoImplicit false
namespace Mathieu.LocalTails.Marked
open M23.Native.Marked Polynomial
variable {K : Type} [Field K] [CharP K 23] (u : K)

def value (x : Five) : K :=
  x.a + x.b*u + x.c*u^2 + x.d*u^3 + x.e*u^4

theorem root_exists (k : Type) [Field k] [IsAlgClosed k] : ∃ z : k, z^5 = z+2 := by
  have h : (X^5 - (X+2) : k[X]).natDegree = 5 := by compute_degree!
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ (show (X^5 - (X+2) : k[X]).degree ≠ 0 from (natDegree_pos_iff_degree_pos.mp (by rw [h]; decide)).ne')
  exact ⟨z,by simpa [IsRoot.def,sub_eq_zero,eval_ofNat] using hz⟩

omit [CharP K 23] in
@[simp] theorem value_scalar (n : Nat) : value u (scalar n) = n := by simp [value,scalar]

theorem cast_mod23 (a : Nat) : ((a%23 : Nat) : K) = a := by
  have h := congrArg (fun z : Nat => (z : K)) (Nat.mod_add_div a 23)
  rw [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero K 23,zero_mul,add_zero] at h
  exact h

theorem value_plus (x y : Five) : value u (plus x y) = value u x + value u y := by
  simp only [value,plus,cast_mod23,Nat.cast_add]
  ring

variable (hu : u^5 = u+2)
include hu

theorem value_times (x y : Five) : value u (times x y) = value u x * value u y := by
  simp only [value,times,cast_mod23,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination -((x.b:K)*y.e+x.c*y.d+x.d*y.c+x.e*y.b +
    ((x.c:K)*y.e+x.d*y.d+x.e*y.c)*u + ((x.d:K)*y.e+x.e*y.d)*u^2 + (x.e:K)*y.e*u^3) * hu

theorem value_power (x : Five) (n : Nat) : value u (power x n) = (value u x)^n := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,value_times u hu,ih,pow_succ]

end Mathieu.LocalTails.Marked
