import M23.Wewers.GlobalStalk
import M23.Wewers.GlobalQuotientPair
import M23.Wewers.IntegralSpecialTarget

/-! Stalk of the actual target crossing. It is the equal-residue
pullback of the two rational-line valuation rings. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open Infinity IsLocalRing Tail.InfinityChart
variable (k : Type) [Field k]
local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}

theorem cross_agree (x : cross k) : axisValue k (left k x) = axisValue k (right k x) := by
  obtain ⟨z,hz⟩ := x.property.1
  have el : LocalPair.L _ _ z = onLine k (left k x) := Subtype.ext (congrArg Prod.fst hz)
  have er : LocalPair.R _ _ z = onLine k (right k x) := Subtype.ext (congrArg Prod.snd hz)
  change valueAt _ (onLine k _) = valueAt _ (onLine k _)
  rw [← el,← er]
  exact z.property

def crossGerm : cross k →+* baseNode k :=
  (((onLine k).comp (left k)).prod ((onLine k).comp (right k))).codRestrict _
    (cross_agree k)

theorem crossGerm_inj : Function.Injective (crossGerm k) :=
  fun _ _ e => Subtype.ext (congrArg (baseFunctions k) e)

def crossing : Ideal (cross k) := (maximalIdeal (baseNode k)).comap (crossGerm k)

theorem crossing_mem (x : cross k) : x ∈ crossing k ↔ axisValue k (left k x) = 0 :=
  LocalPair.maximal _ _ _

instance crossing_maximal : (crossing k).IsMaximal := by
  rw [show crossing k = RingHom.ker ((axisValue k).comp (left k)) from
    Ideal.ext (crossing_mem k)]
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨diagonal k ⟨_,scalarLine_mem c⟩,scalarLine_val c⟩

theorem cross_local :
    let := (crossGerm k).toAlgebra
    IsLocalization.AtPrime (baseNode k) (crossing k) := by
  let := (crossGerm k).toAlgebra
  refine ⟨⟨fun y => ?_,fun z => ?_,fun {x y} e => ?_⟩⟩
  · have h : crossGerm k y.val ∉ maximalIdeal (baseNode k) := y.property
    rwa [mem_maximalIdeal,mem_nonunits_iff,not_not] at h
  · have exists_pre (x : baseNode k) (hl : x.val.1.val ∈ A) (hr : x.val.2.val ∈ A) :
        ∃ b, crossGerm k b = x :=
      ⟨⟨_,⟨x,rfl⟩,hl,hr⟩,rfl⟩
    obtain ⟨u,hu,eu,hzu⟩ := (line_denominators k).normalize
      (fun c => ⟨_,scalarLine_mem c,scalarLine_val c⟩) z.val.1
    obtain ⟨v,hv,ev,hzv⟩ := (line_denominators k).normalize
      (fun c => ⟨_,scalarLine_mem c,scalarLine_val c⟩) z.val.2
    let d : baseNode k := ⟨(u,v),eu.trans ev.symm⟩
    obtain ⟨a,ha⟩ := exists_pre d hu hv
    obtain ⟨b,hb⟩ := exists_pre (z*d) hzu hzv
    have hm : a ∉ crossing k := by
      change crossGerm k a ∉ maximalIdeal (baseNode k)
      rw [ha,LocalPair.maximal]
      exact eu.trans_ne one_ne_zero
    refine ⟨(b,⟨a,hm⟩),?_⟩
    change z * crossGerm k a = crossGerm k b
    rw [ha,hb]
  · exact ⟨1,congrArg ((1 : cross k) * ·) (crossGerm_inj k e)⟩

def crossingEquiv : Localization.AtPrime (crossing k) ≃+* baseNode k :=
  let := (crossGerm k).toAlgebra
  let := cross_local k
  (IsLocalization.algEquiv (crossing k).primeCompl _ _).toRingEquiv

theorem crossing_equiv (x : cross k) :
    crossingEquiv k (algebraMap _ _ x) = crossGerm k x := by
  let := (crossGerm k).toAlgebra
  have := cross_local k
  exact (IsLocalization.algEquiv (crossing k).primeCompl
    (Localization.AtPrime (crossing k)) (baseNode k)).commutes x

end Mathieu.LocalTails.Marking
