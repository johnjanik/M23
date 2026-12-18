/- The two-coordinate representation used by the executable verifier. -/
import M23Native.TailTensor
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

namespace Mathieu.LocalTails
open M23.Native.Tail
variable {k : Type*} [Field k] [CharP k 23]

def decode (i : k) (x : ℕ) := ((x % 23 : ℕ) : k) + ((x / 23 : ℕ) : k) * i

private theorem unpack (i : k) (a b : ℕ) :
    decode i (a%23 + 23*(b%23)) = (a : k) + (b : k) * i := by
  have eq (n : ℕ) : ((n%23 : ℕ) : k) = n := by
    calc
      _ = ((n%23 + 23*(n/23) : ℕ) : k) := by
        push_cast
        rw [show (23 : k) = 0 by simpa using CharP.cast_eq_zero k 23, zero_mul, add_zero]
      _ = _ := by rw [Nat.mod_add_div]
  unfold decode
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by decide : 0 < 23),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), zero_add, eq, eq]

theorem decode_add (i : k) (x y : ℕ) :
    decode i (add x y) = decode i x + decode i y := by
  unfold add
  rw [unpack]
  unfold decode
  push_cast
  ring

theorem decode_mul (i : k) (hi : i^2 = 2*i-5) (x y : ℕ) :
    decode i (mul x y) = decode i x * decode i y := by
  unfold mul
  rw [unpack]
  unfold decode
  push_cast
  have h : (18 : k) = -5 := by
    rw [← add_eq_zero_iff_eq_neg]
    convert CharP.cast_eq_zero k 23 using 1
    norm_num
  rw [h]
  linear_combination - ((x/23 : ℕ) : k) * ((y/23 : ℕ) : k) * hi

end Mathieu.LocalTails
