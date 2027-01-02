import M23.Wewers.IntegralTransition
import M23.Wewers.IntegralSpecialProjection

/-! The actual finite chart maps and the isomorphisms used to glue
their localizations. The transition is equivariant on every element. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking

variable {i i' : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
  (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)
  (q : i'.InfinityChart k) (G : (i'.Closure k ≃ₐ[RatFunc k] i'.Closure k) ≃* M23)

def Presents (l : cross k →+* p.chart F) : Prop :=
  Function.Injective l ∧ l.Finite ∧
  (∀ x, (l x).val = (fun _ => polyPower k (left k x),Affine.toDisk i k (right k x))) ∧
  (∀ g x, p.chartAction F g (l x) = l x) ∧
  p.TailOpen F (l (rightAxis k))

def Joined : Prop :=
  TargetTransitions k ∧
  ∃ (l : cross k →+* p.chart F) (m : cross k →+* q.chart G),
    p.Presents F l ∧ q.Presents G m ∧
    ∃ r : Centre → M23, (∀ c, QuotientGroup.mk (r c) = c) ∧
    let t := l (leftAxis k)
    let u := m (leftAxis k)
    ∃ (e : Localization.Away t ≃+* laurent k) (e' : Localization.Away u ≃+* laurent k)
      (w : Localization.Away t ≃+* Localization.Away u),
      (∀ a : p.chart F, ∀ c, (e (algebraMap _ _ a)).val c = (a.val.1 (r c)).val) ∧
      (∀ a : q.chart G, ∀ c, (e' (algebraMap _ _ a)).val c = (a.val.1 (r c)).val) ∧
      (∀ z c, (e' (w z)).val c = invert k ((e z).val c)) ∧
      (∃ (f : Localization.Away (axisU k) →+* RatFunc k)
        (d : Localization.Away (axisU k) ≃+* Localization.Away (axisU k)),
        Puncture (axisU k) (restrictU k) f ∧ (∀ x, f (d x) = invert k (f x)) ∧
        ∀ x, w (localPull l (axisU k) x) = localPull m (axisU k) (d x)) ∧
      ∀ g : M23, ∃ (b : Localization.Away t →+* Localization.Away t)
        (b' : Localization.Away u →+* Localization.Away u),
        (∀ a, b (algebraMap _ _ a) = algebraMap _ _ (p.chartAction F g a)) ∧
        (∀ a, b' (algebraMap _ _ a) = algebraMap _ _ (q.chartAction G g a)) ∧
        ∀ z, w (b z) = b' (w z)

variable {p F q G} {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
    {P' H' : Subgroup (i'.Closure k ≃ₐ[RatFunc k] i'.Closure k)} {j : Position}

set_option maxHeartbeats 1000000 in
theorem Special.join (a : p.Special P H F j (2 : k)⁻¹) (b : q.Special P' H' G j (2 : k)) :
    p.Joined F q G := by
  obtain ⟨l,hi,hf,he,ha,ht,⟨r,hr⟩,hc⟩ := a.aligned.atlas
  obtain ⟨m,ki,kf,ke,ka,kt,_,kc⟩ := b.aligned.atlas
  obtain ⟨e,eh⟩ := hc r hr
  obtain ⟨e',eh'⟩ := kc r hr
  obtain ⟨w,hw,hm⟩ := a.transition b hr (fun g => ha g _) (fun g => ka g _) eh eh'
  refine ⟨target_transitions k,l,m,⟨hi,hf,he,ha,ht⟩,⟨ki,kf,ke,ka,kt⟩,r,hr,e,e',w,eh,eh',hw,?_,hm⟩
  obtain ⟨f,_,_,hf',_,_,d,_,hd,_,_,_,hpow⟩ := target_transitions k
  refine ⟨f,d,hf',hd,fun x => e'.injective (Subtype.ext (funext fun c => ?_))⟩
  exact (hw _ c).trans ((congrArg (invert k) (project_centre he hf' r e eh x c)).trans
    ((hpow x).symm.trans (project_centre ke hf' r e' eh' (d x) c).symm))

end Mathieu.LocalTails.Tail.InfinityChart
