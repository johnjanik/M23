import M23.Wewers.GlobalRegularNode
import M23.Wewers.GlobalRegularTarget

/-! The only closed point of the target chart with non-DVR stalk
is the common origin. Its completed local ring is the ordinary node. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open Infinity IsLocalRing Tail.InfinityChart
variable {k : Type} [Field k]
local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}

private theorem axis_factor (x : A) (h : axisValue k x = 0) :
    ∃ y : A, x.val = RatFunc.X * y.val := by
  obtain ⟨p,hp⟩ := polynomial_reg x
  have hs : localSeries (atZero k) (onLine k x) = ↑p :=
    inc_inj k ((inc_localSeries _ _).trans hp)
  change PowerSeries.constantCoeff (localSeries _ _) = 0 at h
  rw [hs,Polynomial.constantCoeff_coe] at h
  obtain ⟨q,hq⟩ := Polynomial.X_dvd_iff.mpr h
  let m := algebraMap (Polynomial k) (RatFunc k)
  have hm : m q ∈ A := by
    unfold m
    rw [← RatFunc.aeval_X_left_eq_algebraMap]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  refine ⟨⟨_,hm⟩,?_⟩
  have e := (atZero k).injective (hp.trans (atZero_poly p).symm)
  change x.val = RatFunc.X * m q
  rw [e,hq,map_mul,RatFunc.algebraMap_X]

theorem regular_cross (J : Ideal (cross k)) [hJ : J.IsMaximal] :
    DiscreteStalk J ↔ J ≠ crossing k := by
  constructor
  · rintro ⟨hd,_⟩ rfl
    exact singular_pair (atZero_point (k:=k)).1 (atZero_point (k:=k)).1
      (Function.Injective.isDomain (crossingEquiv k).symm (crossingEquiv k).symm.injective)
  intro hn
  by_cases hl : axisU k ∈ J
  · by_cases hr : axisV k ∈ J
    · exfalso
      apply hn
      symm
      apply (crossing_maximal k).eq_of_le hJ.ne_top
      intro x hx
      have he := (crossing_mem k x).mp hx
      obtain ⟨a,ha⟩ := axis_factor _ he
      obtain ⟨b,hb⟩ := axis_factor _ ((cross_agree k x).symm.trans he)
      have e : x = axisU k * diagonal k a + axisV k * diagonal k b := by
        apply Subtype.ext
        apply Prod.ext
        · change (left k x).val = RatFunc.X*a.val + 0*b.val
          rw [ha,zero_mul,add_zero]
        · change (right k x).val = 0*a.val + RatFunc.X*b.val
          rw [hb,zero_mul,zero_add]
      rw [e]
      exact J.add_mem (J.mul_mem_right _ hl) (J.mul_mem_right _ hr)
    · exact regular_away _ (right_surjective k) (regular_line k) J hr
        (fun x y e => (outer_data k).cancel x y (congrArg Subtype.val e))
  · exact regular_away _ (left_surjective k) (regular_line k) J hl
      (fun x y e => (central_data k).cancel x y (congrArg Subtype.val e))

theorem crossing_ordinary (k : Type) [Field k] :
    Ordinary (algebraMap (cross k) (Localization.AtPrime (crossing k)))
      ((LocalPair.expand (atZero k) (atZero k)).comp (crossGerm k)) := by
  obtain ⟨m,hm⟩ := complete_of_pair (crossingEquiv k) atZero_point atZero_point
  refine ⟨m,fun x => ?_⟩
  rw [hm,crossing_equiv]
  rfl

end Mathieu.LocalTails.Marking
