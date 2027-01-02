import M23.Wewers.IntegralMatchLocalLine

/-! Evaluation of a regular rational function commutes with substitution
by the image of the coordinate at the branch. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open PowerSeries Infinity
variable {k : Type} [Field k] {q : PowerSeries k}

theorem evaluate_sub_order {d : ℕ} (hd : 0 < d) (hq : q.order = d)
    (σ : RatFunc k →+* Fr k) (hx : σ RatFunc.X = inc k q)
    (hc : ∀ c : k, σ (RatFunc.C c) = inc k (C c))
    (a : RatFunc k) (u : PowerSeries k) (hu : atZero k a = inc k u) :
    σ a = inc k (Infinity.sub hd hq u) := by
  let f : Fr k →+* Fr k := IsFractionRing.map (sub_injective hd hq)
  have eq (t : PowerSeries k) : f (inc k t) = inc k (Infinity.sub hd hq t) := by
    unfold f inc IsFractionRing.map
    simp
  have pol : σ.comp (algebraMap (Polynomial k) (RatFunc k)) =
      (f.comp (atZero k)).comp (algebraMap (Polynomial k) (RatFunc k)) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,RatFunc.algebraMap_C,hc,atZero_C,eq,sub_C]
    · simp only [RingHom.comp_apply,RatFunc.algebraMap_X,hx,atZero_X,eq,sub_X]
  have hp (p : Polynomial k) : σ (algebraMap (Polynomial k) (RatFunc k) p) =
      f (atZero k (algebraMap (Polynomial k) (RatFunc k) p)) := RingHom.congr_fun pol p
  rw [← eq,← hu]
  clear hu
  induction a using RatFunc.induction_on with
  | f a b _ => rw [map_div₀,hp,hp,map_div₀,map_div₀]

theorem evaluate_sub (hq : q.order = ↑(253 : ℕ))
    (σ : RatFunc k →+* Fr k) (hx : σ RatFunc.X = inc k q)
    (hc : ∀ c : k, σ (RatFunc.C c) = inc k (C c))
    (a : RatFunc k) (u : PowerSeries k) (hu : atZero k a = inc k u) :
    σ a = inc k (Infinity.sub (by decide) hq u) :=
  evaluate_sub_order (by decide) hq σ hx hc a u hu

end Mathieu.LocalTails.Marking
