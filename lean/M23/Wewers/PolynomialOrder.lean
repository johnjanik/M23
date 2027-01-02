import M23.Wewers.SeriesRotation
import M23.Wewers.TailClosure

/-!
An order witness on each polynomial cover f(X) = t, before passage
to t = T^n. For jump 8 take the double point at X=1. The other
three have multiplicity 2, 2 and 3 at X=0.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial

variable (i : Tail) (K : Type) [Field K] [CharP K 23]

theorem multiple_point :
    ∃ (c : K) (e : ℕ) (Q : K[X]), 0 < e ∧ (e : K) ≠ 0 ∧ ¬ e ∣ 253 ∧
      i.prodQ K = (X-C c)^e * Q ∧ Q.eval c ≠ 0 := by
  have nz (a : ℕ) (h : ¬ 23 ∣ a) : (a : K) ≠ 0 :=
    fun z => h ((CharP.cast_eq_zero_iff K 23 a).mp z)
  cases i
  · refine ⟨0,2,(X^7+17)^2*(X^7+12),by decide,nz _ (by decide),by decide,?_,?_⟩
    · simp [prodQ,Q,H,n]; ring
    · norm_num
      exact_mod_cast nz 3468 (by decide)
  · refine ⟨1,2,(X^3+X)*(X^4+6*X^2+4)^4*(X+1)^2,
      by decide,nz _ (by decide),by decide,?_,?_⟩
    · simp [prodQ,Q,H,n]
      rw [show (X^2 - 1 : K[X]) = (X-1)*(X+1) by ring]
      ring
    · norm_num
      exact_mod_cast nz 117128 (by decide)
  · refine ⟨0,2,(X^7+1)*(X^7+11)^2,by decide,nz _ (by decide),by decide,?_,?_⟩
    · simp [prodQ,Q,H,n]; ring
    · norm_num
      exact_mod_cast nz 121 (by decide)
  · refine ⟨0,3,(X^5+17)*(X^5+2)^3,by decide,nz _ (by decide),by decide,?_,?_⟩
    · simp [prodQ,Q,H,n]; ring
    · norm_num
      exact_mod_cast nz 136 (by decide)

theorem polynomial_order :
    ∃ σ : ((i.prodQ K).map (algebraMap K (RatFunc K)) - C RatFunc.X).Gal,
      σ^253 ≠ 1 := by
  obtain ⟨c,e,q,he,he',hm,h,hc⟩ := i.multiple_point K
  exact Ramified.polynomial_order _ q (by rw [(i.prod_monic K).2];decide) c e _ he he' h hc hm

theorem prim7_order : ∃ σ : (prim7.eliminant K).Gal, σ^253 ≠ 1 := by
  let P (t : RatFunc K) := ∃ σ : ((prim7.prodQ K).map (algebraMap K (RatFunc K)) - C t).Gal,
    σ^253 ≠ 1
  exact (congrArg P (pow_one RatFunc.X)).mpr (prim7.polynomial_order K)

end Mathieu.LocalTails.Tail
