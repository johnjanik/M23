/- The formal differential identities used by the finite tensor test. -/
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Mathieu.LocalTails
open PowerSeries
variable {k : Type*} [Field k]

/-- Apply the Euler operator to an arbitrary polynomial in a formal root.
For P = X^j the division identity is the one checked by the sparse rows. -/
theorem euler_slot (t : k) (r : PowerSeries k) (f g P a b : Polynomial k)
    (root : Polynomial.aeval r f = X + C t)
    (factor : f = g * Polynomial.derivative f)
    (division : Polynomial.derivative P * g = a + f * b) :
    (X + C t) * derivative (Polynomial.aeval r P) =
      Polynomial.aeval r a + (X + C t) * Polynomial.aeval r b := by
  have diff := congrArg (derivative (R := k)) root
  rw [Derivation.map_aeval, smul_eq_mul, derivative_X_add_C] at diff
  have dr : (X + C t) * derivative r = Polynomial.aeval r g := by
    rw [← root, factor, map_mul, mul_assoc, diff, mul_one]
  rw [Derivation.map_aeval, smul_eq_mul, mul_left_comm, dr, ← map_mul,
    division, map_add, map_mul, root]

/-- Coefficient recurrence for one row of t M' = A M + t B M.
Here U and V denote the series in that row of A M and B M. -/
theorem taylor_row (t : k) (M U V : PowerSeries k)
    (ode : (X + C t) * derivative M = U + (X + C t) * V) (n : ℕ) :
    t * (n + 1 : k) * coeff (n+1) M =
      coeff n U + t * coeff n V + (if n = 0 then 0 else coeff (n-1) V) -
        (n : k) * coeff n M := by
  have h := congrArg (coeff n) ode
  cases n with
  | zero =>
    simp only [add_mul, map_add, coeff_zero_X_mul, coeff_C_mul, coeff_derivative,
      Nat.cast_zero, zero_add, mul_one] at h
    simpa using h
  | succ n =>
    simp only [add_mul, map_add, coeff_succ_X_mul, coeff_C_mul, coeff_derivative,
      Nat.cast_succ] at h
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Nat.cast_succ]
    linear_combination h

end Mathieu.LocalTails
