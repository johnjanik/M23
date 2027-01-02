import M23.Wewers.GlobalRegularChart
import M23.Wewers.GlobalStalkResult

/-! A marked local pullback is singular. Together with the pointwise
regularity off the crossing, this detects the entire nodal locus. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
open Marking Infinity
namespace Marking
open PowerSeries
variable {k : Type} [Field k]

private theorem nonzero_branch {L : Type} [Field L] {v : L →+* Fr k} (hv : Uniform v) :
    ∃ y : valuationSubring v, y ≠ 0 ∧ valueAt v y = 0 := by
  obtain ⟨x,a,hx,ha⟩ := hv
  let y : valuationSubring v := ⟨x,show integral _ _ from ⟨_,hx⟩⟩
  have e : localSeries v y = X*a := inc_inj k ((inc_localSeries _ _).trans hx)
  refine ⟨y,?_,?_⟩
  · intro h
    rw [h,map_zero] at e
    have hn : a ≠ 0 := fun h => ha (by rw [h,map_zero])
    exact mul_ne_zero X_ne_zero hn e.symm
  · change constantCoeff (localSeries v y) = 0
    rw [e,map_mul,constantCoeff_X,zero_mul]

theorem singular_pair {L M : Type} [Field L] [Field M] {v : L →+* Fr k} {w : M →+* Fr k}
    (hv : Uniform v) (hw : Uniform w) : ¬IsDomain (LocalPair v w) := by
  obtain ⟨x,hx,hx'⟩ := nonzero_branch hv
  obtain ⟨y,hy,hy'⟩ := nonzero_branch hw
  let a : LocalPair v w := ⟨(x,0),hx'.trans (map_zero (valueAt w)).symm⟩
  let b : LocalPair v w := ⟨(0,y),(map_zero (valueAt v)).trans hy'.symm⟩
  have ha : a ≠ 0 := fun e => hx (congrArg (fun z : LocalPair v w => z.val.1) e)
  have hb : b ≠ 0 := fun e => hy (congrArg (fun z : LocalPair v w => z.val.2) e)
  intro h
  exact mul_ne_zero ha hb (Subtype.ext (Prod.ext (mul_zero _) (zero_mul _)))

end Marking
namespace Tail.InfinityChart
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}

theorem Aligned.singular (h : p.Aligned P H F) (b : M23) :
    ¬IsDomain (Localization.AtPrime (p.stalk F b)) := by
  intro hD
  exact singular_pair (atZero_point (k:=k)).1 p.uniform
    (Function.Injective.isDomain (h.stalkEquiv b).symm (h.stalkEquiv b).symm.injective)

theorem Aligned.regular_iff (h : p.Aligned P H F) (J : Ideal (p.chart F)) [J.IsMaximal] :
    DiscreteStalk J ↔ ¬∃ b, J = p.stalk F b := by
  constructor
  · rintro ⟨hd,_⟩ ⟨b,rfl⟩
    exact h.singular b hd
  intro hn
  obtain ⟨l,_,_,hl,_⟩ := h.finite_chart
  by_cases he : l (leftAxis k) ∈ J
  · have hv : l (rightAxis k) ∉ J := fun ht => hn ((h.node_fibre hl J).mp ⟨he,ht⟩)
    apply h.regular_tail J hv
    rw [hl]
    change (fun _ : M23 => polyPower k 0) = 0
    rw [map_zero]
    rfl
  · apply h.regular_centre J he
    rw [hl]
    exact map_zero (Affine.toDisk i k)

end Tail.InfinityChart
end Mathieu.LocalTails
