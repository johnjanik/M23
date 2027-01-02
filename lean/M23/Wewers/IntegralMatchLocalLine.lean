import M23.Wewers.IntegralMatchLocal

/-! The local ring of the rational line at coordinate zero and
the restriction of series substitution to rational functions. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open PowerSeries Infinity
variable {E k : Type} [Field E] [Field k]

def atZero (k : Type) [Field k] : RatFunc k →+* Fr k :=
  IsFractionRing.map (j := Polynomial.coeToPowerSeries.ringHom (R := k))
    (Polynomial.coe_injective k)

theorem atZero_poly (a : Polynomial k) :
    atZero k (algebraMap (Polynomial k) _ a) = inc k ↑a := by
  unfold atZero IsFractionRing.map inc
  simp

theorem atZero_C (a : k) : atZero k (RatFunc.C a) = inc k (C a) := by
  rw [← RatFunc.algebraMap_C,atZero_poly,Polynomial.coe_C]

theorem atZero_X : atZero k RatFunc.X = inc k X := by
  rw [← RatFunc.algebraMap_X,atZero_poly,Polynomial.coe_X]

theorem atZero_point : RationalPoint (atZero k) :=
  ⟨⟨RatFunc.X,1,by rw [mul_one,atZero_X],by simp⟩,fun a => ⟨_,atZero_C a⟩⟩

theorem regular_sub (w : E →+* Fr k) (s : PowerSeries k →+* PowerSeries k)
    (hs : Function.Injective s) (h : ∀ a, s (C a) = C a)
    (hc : ∀ c : k, ∃ a, w a = inc k (C c)) (hx : ∃ a, w a = inc k (s X))
    (y : PowerSeries k) (hy : ∃ a, atZero k a = inc k y) :
    ∃ a, w a = inc k (s y) := by
  have pol (p : Polynomial k) : ∃ a, w a = inc k (s (↑p : PowerSeries k)) := by
    induction p using Polynomial.induction_on with
    | C c => rw [Polynomial.coe_C,h]; exact hc c
    | add a b ha hb =>
      obtain ⟨x,hx⟩ := ha
      obtain ⟨z,hz⟩ := hb
      exact ⟨x+z,by rw [map_add,hx,hz,Polynomial.coe_add,map_add,map_add]⟩
    | monomial n a ha =>
      obtain ⟨x,hx⟩ := hx
      obtain ⟨b,hb⟩ := hc a
      exact ⟨b * x^(n+1),by rw [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,
        Polynomial.coe_C,map_mul,map_pow,map_mul,map_pow,h,map_mul,map_pow,hx,hb]⟩
  obtain ⟨a,ha⟩ := hy
  let e : Fr k →+* Fr k := IsFractionRing.map hs
  have eq (z : PowerSeries k) : e (inc k z) = inc k (s z) := by
    unfold e inc IsFractionRing.map
    simp
  rw [← eq,← ha]
  clear ha
  induction a using RatFunc.induction_on with
  | f a b _ =>
    obtain ⟨c,hc⟩ := pol a
    obtain ⟨d,hd⟩ := pol b
    exact ⟨c/d,by rw [map_div₀,hc,hd,map_div₀,atZero_poly,atZero_poly,map_div₀,eq,eq]⟩

end Mathieu.LocalTails.Marking
