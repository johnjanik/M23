import M23.Wewers.GlobalStalk

/-! Every marked stalk of the actual finite chart has an ordinary
double point as its completion. The maps respect every translate and
the given stabilizer action on both completed branches. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
open Infinity IsLocalRing Marking
namespace Marking
open PowerSeries
variable {E F k : Type} [Field E] [Field F] [Field k]
    {v : E →+* Fr k} {w : F →+* Fr k}

theorem complete_of_pair {B : Type} [CommRing B] [IsLocalRing B]
    (e : B ≃+* LocalPair v w) (hv : RationalPoint v) (hw : RationalPoint w) :
    ∃ m : AdicCompletion (maximalIdeal B) B ≃+* Node k,
    ∀ x, m (AdicCompletion.of _ _ x) = LocalPair.expand v w (e x) := by
  have := Node.complete (k := k)
  let f := (LocalPair.expand v w).comp e.toRingHom
  change ∃ m : AdicCompletion (maximalIdeal B) B ≃+* Node k,
    ∀ x, m (AdicCompletion.of _ _ x) = f x
  apply completionEquiv _ (Node.origin k) f
  · intro n
    have ha : (maximalIdeal B).map e.toRingHom = maximalIdeal (LocalPair v w) := by
      have : IsLocalHom e.toRingHom := ⟨fun x hx => by have hs : IsUnit (e.symm (e x)) := hx.map e.symm; simpa using hs⟩
      rw [← maximalIdeal_comap e.toRingHom]
      exact Ideal.map_comap_of_surjective e.toRingHom e.surjective _
    rw [← Ideal.comap_map_of_bijective (I := maximalIdeal B ^ n) e.toRingHom e.bijective,Ideal.map_pow,ha,
      LocalPair.powers v w hv hw]
    rfl
  intro y n
  obtain ⟨a,ha⟩ := dense v hv.1 hv.2 (Node.left y) (n+1)
  obtain ⟨b,hb⟩ := dense w hw.1 hw.2 (Node.right y) (n+1)
  have h {x z : PowerSeries k} (he : X^(n+1) ∣ x-z) : constantCoeff x = constantCoeff z := by
    have hh := X_dvd_iff.mp ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans he)
    rwa [map_sub,sub_eq_zero] at hh
  have he : valueAt v a = valueAt w b := (h ha).symm.trans ((Node.residue y).trans (h hb))
  obtain ⟨x,hx⟩ := e.surjective (⟨(a,b),he⟩ : LocalPair v w)
  refine ⟨x,?_⟩
  change y - LocalPair.expand v w (e x) ∈ _
  rw [hx,Node.origin_power,map_sub,map_sub]
  exact ⟨(pow_dvd_pow _ n.le_succ).trans ha,(pow_dvd_pow _ n.le_succ).trans hb⟩

end Marking

namespace Tail.InfinityChart
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}

abbrev chartLocal (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23) (b : M23) :=
  Localization.AtPrime (p.stalk F b)

def completedGerm (p : i.InfinityChart k) (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)
    (b : M23) (a : p.chart F) : AdicCompletion (maximalIdeal (p.chartLocal F b)) (p.chartLocal F b) :=
  AdicCompletion.of _ _ (algebraMap (p.chart F) (p.chartLocal F b) a)

theorem Aligned.completed_nodes (h : p.Aligned P H F) :
    ∃ e : ∀ b, AdicCompletion (maximalIdeal (p.chartLocal F b)) (p.chartLocal F b) ≃+* Node k,
    (∀ b x, e b (AdicCompletion.of _ _ x) = p.localExpansion (h.stalkEquiv b x)) ∧
    (∀ b (x : p.chart F), e b (p.completedGerm F b x) = p.localExpansion (p.germ F b x)) ∧
    (∀ (g b : M23) (x : p.chart F), e (g*b) (p.completedGerm F (g*b) (p.chartAction F g x)) = e b (p.completedGerm F b x)) ∧
    (∀ (d : p.D) (b : M23) (x : p.chart F), e (b*F d.val) (p.completedGerm F (b*F d.val) x) =
      p.nodeAction d⁻¹ (e b (p.completedGerm F b x))) := by
  choose e he using fun b => complete_of_pair (h.stalkEquiv b) atZero_point p.tail_point
  have eq (b x) : e b (p.completedGerm F b x) = p.localExpansion (p.germ F b x) := by
    rw [completedGerm,he,h.stalk_equiv]
  exact ⟨e,he,eq,fun g b x => by rw [eq,eq,germ_translate],
    fun d b x => by rw [eq,eq,germ_action]⟩

end Tail.InfinityChart
end Mathieu.LocalTails
