import M23.Wewers.TailEquations
import Mathlib.RingTheory.Etale.StandardEtale

/-! The two-equation infinitesimal lifting problem for a radical tail.
The proof works at the points y = 0 as well. It never divides by y. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  (Q H : R[X]) (n : ℕ)

def det (x y : B) :=
  aeval x (derivative Q) * aeval x H +
    (n : B) * y^(n-1) * (y * aeval x (derivative H))

theorem det_eq {x y : B} (hn : 0 < n) (hy : y^n = aeval x Q) :
    det Q H n x y = aeval x (derivative Q * H + (n : R[X]) * Q * derivative H) := by
  simp only [det, map_mul, map_add, map_natCast, ← hy]
  rw [show y^n = y^(n-1) * y by rw [← pow_succ, Nat.sub_add_cancel hn]]
  ring

variable (I : Ideal B) (hI : I^2 = ⊥)

private theorem newton {a b c d e l : B} (he : e ∈ I) (hl : l ∈ I)
    (hu : IsUnit (a*d + b*c)) :
    ∃! p : B × B, p.1 ∈ I ∧ p.2 ∈ I ∧ e + a*p.1 - b*p.2 = 0 ∧
      l + c*p.1 + d*p.2 = 0 := by
  obtain ⟨u,hu'⟩ := hu.exists_right_inv
  refine ⟨(-(d*e + b*l)*u, (c*e-a*l)*u), ⟨?_,?_,?_,?_⟩, ?_⟩
  · exact I.mul_mem_right _ (I.neg_mem (I.add_mem (I.mul_mem_left _ he) (I.mul_mem_left _ hl)))
  · exact I.mul_mem_right _ (I.sub_mem (I.mul_mem_left _ he) (I.mul_mem_left _ hl))
  · dsimp; linear_combination -e * hu'
  · dsimp; linear_combination -l * hu'
  · rintro ⟨r,s⟩ ⟨_,_,hr,hs⟩
    dsimp at hr hs
    apply Prod.ext <;> dsimp
    · linear_combination d*u*hr + b*u*hs - r*hu'
    · linear_combination a*u*hs - c*u*hr - s*hu'

include hI in
/-- Lift both coordinates simultaneously through an arbitrary square-zero
ideal. The parameter t has a prescribed lift. -/
theorem lift_point (t : B) (x y : B ⧸ I)
    (hy : y ^ n = aeval x Q) (ht : y * aeval x H = Ideal.Quotient.mk I t)
    (hu : IsUnit (det Q H n x y)) :
    ∃! p : B × B, Ideal.Quotient.mk I p.1 = x ∧ Ideal.Quotient.mk I p.2 = y ∧
      p.2 ^ n = aeval p.1 Q ∧ p.2 * aeval p.1 H = t := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  let m := Ideal.Quotient.mkₐ R I
  have he : aeval x Q - y^n ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m _ = 0
    rw [map_sub, map_pow, ← aeval_algHom_apply, sub_eq_zero]
    exact hy.symm
  have hl : y * aeval x H - t ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change m _ = 0
    rw [map_sub, map_mul, ← aeval_algHom_apply, sub_eq_zero]
    exact ht
  have unit : IsUnit (det Q H n x y) := by
    apply (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2,hI⟩).mp
    change IsUnit (m _)
    simp only [det, map_add, map_mul, map_pow, map_natCast, ← aeval_algHom_apply]
    exact hu
  have corr (a b : B) (ha : a ∈ I) (hb : b ∈ I) :
      ((y+b)^n = aeval (x+a) Q ∧ (y+b)*aeval (x+a) H = t) ↔
      (aeval x Q - y^n + aeval x (derivative Q)*a - (n:B)*y^(n-1)*b = 0 ∧
       y * aeval x H - t + (y * aeval x (derivative H))*a + aeval x H*b = 0) := by
    have ha2 : a^2 = 0 := hI.le (Ideal.pow_mem_pow ha 2)
    have hb2 : b^2 = 0 := hI.le (Ideal.pow_mem_pow hb 2)
    have hab : a*b = 0 := ((pow_two I).symm.trans hI).le (Ideal.mul_mem_mul ha hb)
    have e := eval_add_of_sq_eq_zero (X^n : B[X]) y b hb2
    simp only [derivative_X_pow, eval_mul, eval_pow, eval_X, eval_C] at e
    rw [e, aeval_add_of_sq_eq_zero Q x a ha2, aeval_add_of_sq_eq_zero H x a ha2]
    constructor
    · rintro ⟨e₁,e₂⟩
      constructor
      · linear_combination -e₁
      · linear_combination e₂ - aeval x (derivative H)*hab
    · rintro ⟨e₁,e₂⟩
      constructor
      · linear_combination -e₁
      · linear_combination e₂ + aeval x (derivative H)*hab
  obtain ⟨⟨a,b⟩,⟨ha,hb,eq⟩,uniq⟩ := newton I he hl unit
  refine ⟨(x+a,y+b),⟨?_,?_,(corr a b ha hb).mpr eq⟩,?_⟩
  · exact map_add _ _ _ |>.trans (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,add_zero])
  · exact map_add _ _ _ |>.trans (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero])
  rintro ⟨u,v⟩ ⟨hx,hy,e⟩
  have hu := Ideal.Quotient.eq.mp hx
  have hv := Ideal.Quotient.eq.mp hy
  have p := uniq (u-x,v-y) ⟨hu,hv,(corr _ _ hu hv).mp (by rw [add_sub_cancel,add_sub_cancel]; exact e)⟩
  change (u-x,v-y) = (a,b) at p
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
  simp
end Mathieu.LocalTails.Tail
