import M23.Wewers.GlobalRegularMap

/-! Closed-point tests on both sides of the pointed affine presentation.
Every marked attachment contracts to the actual crossing. Both tail
normalizations, including the finite branch marks, are regular. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)

structure Regular : Prop where
  target_line : RegularClosed (Polynomial k)
  target_cross : ∀ (J : Ideal (cross k)) [J.IsMaximal], DiscreteStalk J ↔ J ≠ crossing k
  target_node : Ordinary (algebraMap (cross k) (Localization.AtPrime (crossing k)))
    ((LocalPair.expand (atZero k) (atZero k)).comp (crossGerm k))
  centre : RegularClosed (Algebra.adjoin k {(RatFunc.X : RatFunc k)})
  tail : ∀ e : RatFunc k ≃ₐ[k] RatFunc k, let := (Affine.chart i e).toAlgebra
    RegularClosed (integralClosure (Polynomial k) (i.Closure k))
  source : ∀ (J : Ideal (p.chart F)) [J.IsMaximal], DiscreteStalk J ↔ ¬∃ b, J = p.stalk F b
  singular : ∀ b, ¬IsDomain (p.chartLocal F b)
  branches : ∀ (l : cross k →+* p.chart F),
    (∀ x, (l x).val = (fun _ => polyPower k (left k x),Affine.toDisk i k (right k x))) →
    p.BranchMap F l
  contraction : ∀ (l : cross k →+* p.chart F),
    (∀ x, (l x).val = (fun _ => polyPower k (left k x),Affine.toDisk i k (right k x))) →
    ∀ b, (p.stalk F b).comap l = crossing k

variable {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)} {p F}

theorem Aligned.regular (h : p.Aligned P H F) : p.Regular F := by
  refine ⟨regular_polynomial k,regular_cross,crossing_ordinary k,regular_line k,
    fun e => regular_normalization e F,h.regular_iff,h.singular,fun _ hl => affine_node_map hl,?_⟩
  intro l hl b
  ext x
  rw [Ideal.mem_comap,mem_stalk_iff,← germ_equal,hl,crossing_mem]
  change axisValue k (polyPower k (left k x)) = 0 ↔ _
  rw [origin_power]

end Mathieu.LocalTails.Tail.InfinityChart
