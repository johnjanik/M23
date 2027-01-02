import M23.Wewers.TameParameter
import M23.Wewers.TailPoints
import M23.Wewers.TailCompletion

/-!
The two pairs of tame quotient charts at every coefficient level.
Equality of marked equations on the special fibre alone is insufficient.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial

variable (i : Tail) (R : Type) [CommRing R]

/-- Formal étaleness away from zero and a parameter of exact order two
along the critical divisor. The new charts are unramified even over zero. -/
structure TameChart : Prop where
  rank : letI := TailBasis.coverModule (i.Q R) (i.H R) i.n
         Nonempty (Module.Basis (Fin 23) R[X] (i.Source R))
  open_etale :
    (aeval (R := R) (algebraMap (i.Source R) (i.openChart R) (i.target R))).toRingHom.FormallyEtale
  fresh_etale : i = new14 ∨ i = new15 →
    (aeval (R := R) (i.target R)).toRingHom.FormallyEtale
  double : i.target R = i.D R ^ 2 * i.remaining R
  units : ∀ {S : Type} [CommRing S] (φ : i.Source R →+* S), φ (i.D R) = 0 →
    IsUnit (2 : S) ∧ IsUnit (φ (i.remaining R))
  parameter : ∀ {S : Type} [CommRing S] [Algebra R S] (I : Ideal S), I^2 = ⊥ →
    ∀ (F : i.Source R →ₐ[R] S ⧸ I), F (i.D R) = 0 →
    ∀ s ∈ I, ∃! L : i.Source R →ₐ[R] S, (Ideal.Quotient.mkₐ R I).comp L = F ∧ L (i.D R) = s

theorem tame_chart [Nontrivial R] (hp : IsNilpotent (23 : R)) : i.TameChart R := by
  refine ⟨i.basis R,i.principal_etale R hp,i.new_etale R hp,i.factor R,?_,?_⟩
  · intro S _ φ hz
    have h := i.tame_at R hp φ hz
    exact ⟨h.1,h.2.2.1⟩
  · intro S _ _ I hI F hz s hs
    exact i.lift_parameter hp I hI F hz s hs

theorem tame_levels (n : ℕ) : i.TameChart (ZMod (23^(n+1))) := by
  have : Nontrivial (ZMod (23^(n+1))) :=
    ZMod.nontrivial_iff.mpr (ne_of_gt (one_lt_pow₀ (by decide) (Nat.succ_ne_zero n)))
  apply i.tame_chart
  exact ⟨n+1,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (23^(n+1))⟩

/-- A negative control. Every lift of this nonzero critical x-value
misses the marked zero for the expanded equation modulo 23². -/
theorem expanded_fails :
    prim7.Q (ZMod 23) = X^23 + 7*X^9 + 18*X^2 ∧
    (prim7.critical (ZMod 23)).eval 18 = 0 ∧
    (23 : ZMod 529) ≠ 0 ∧
    ∀ t : ZMod 529, (prim7.Q (ZMod 529)).eval (18+23*t) = 0 ∧
      (X^23 + 7*X^9 + 18*X^2 : (ZMod 529)[X]).eval (18+23*t) = 23 := by
  refine ⟨(tail7 X).1,by simp [critical,eval_ofNat]; decide +kernel,by decide,?_⟩
  intro t
  have ht : (23*t)^2 = 0 := by rw [mul_pow,show (23:ZMod 529)^2 = 0 by decide,zero_mul]
  have test (p : (ZMod 529)[X]) (a : ZMod 529) (e : p.eval 18 = a)
      (d : p.derivative.eval 18 * 23 = 0) : p.eval (18+23*t) = a := by
    rw [eval_add_of_sq_eq_zero _ _ _ ht,e,← mul_assoc,d,zero_mul,add_zero]
  constructor
  · apply test <;> simp [Q,eval_ofNat,derivative_mul,derivative_pow,map_ofNat] <;> decide +kernel
  · apply test <;> simp [eval_ofNat,derivative_mul,derivative_pow,map_ofNat] <;> decide +kernel

end Mathieu.LocalTails.Tail
