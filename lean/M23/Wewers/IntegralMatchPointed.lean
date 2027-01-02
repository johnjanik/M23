import M23.Wewers.IntegralMatchInduced

/-! The group, incidence and completed-node parts of the special datum
over k. These statements concern the chosen points of the tail function
fields, their G-orbits and the local equations of their union with the
induced central components. They leave global curve realization separate. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Marking Infinity
open scoped Pointwise
variable {k : Type} [Field k] [CharP k 23]

namespace InfinityChart
variable {i : Tail}
local notation "G" => AlgEquiv (RatFunc k) (Closure i k) (Closure i k)

/-- Data at one of the two attachments. Both attachments use the same
marked subgroups, the same central component labels and the same indexing
of the wild exponents. -/
structure Special (p : i.InfinityChart k) (P H : Subgroup G)
    (F : G ≃* M23) (j : Position) (a : k) : Prop where
  aligned : p.Aligned P H F
  horizontal_tangent : ∃ g : p.D, g.val ∈ H ∧ F g.val = horizontal j ∧ p.character g = a
  conjugation : G₂ * horizontal j = horizontal j * G₂ ^ Central.multiplier (11-jump j)
  classes : ∀ l : Fin 11, let u := G₂ ^ Central.n (11-jump j) l
                          ConjClasses.mk u = C23A ∧ ConjClasses.mk u⁻¹ = C23B ∧ C23A ≠ C23B
  generation : inertia ⊔ F.toMonoidHom.range = ⊤
  semidirect : Disjoint wild tame ∧ wild ⊔ tame = inertia ∧ Nat.card inertia = 253
  intersection : tame ⊓ p.D.map F.toMonoidHom = tame
  nodes : Function.Injective aligned.node ∧
    Set.range aligned.node = MulAction.orbit G (valuationSubring p.v)
  pairing : ∀ (C : Centre) (W : ValuationSubring (i.Closure k)),
    aligned.node C = W ↔ ∃ b : M23, b • C = baseCentre ∧ F.symm b • W = valuationSubring p.v
  equivariance : ∀ (b : M23) (C : Centre), aligned.node (b • C) = F.symm b • aligned.node C
  centres : Nat.card Centre = 40320
  connected : ∀ x y, Relation.EqvGen adjacent x y
  stable : ∀ v, 3 ≤ Nat.card (Flags v)
  faithful : Function.Injective p.nodeAction
  product : ∃ (r : Centre → M23) (e : p.inducedNodes F ≃+* (Centre → Node k)),
    (∀ c, QuotientGroup.mk (r c) = c) ∧ ∀ x c, e x c = x.val (r c)
  local_maps :
    ∃ (q : PowerSeries k) (hq : q.order = ↑(253 : ℕ)) (l : Node k →+* p.inducedNodes F),
      p.base RatFunc.X⁻¹ = inc k q ∧ Function.Injective l ∧
      (∀ (x : Node k) (b : M23), Node.left ((l x).val b) =
        Infinity.sub (by decide) (PowerSeries.order_X_pow 253) (Node.left x)) ∧
      (∀ (x : Node k) (b : M23), Node.right ((l x).val b) =
        Infinity.sub (by decide) hq (Node.right x)) ∧
      (∀ g : M23, ∀ x, p.inducedAction F g (l x) = l x)

theorem Aligned.special {p : i.InfinityChart k} {P H : Subgroup G} {F : G ≃* M23}
    (h : p.Aligned P H F) (j : Position) (a : k)
    (hs : ∃ g : p.D, g.val ∈ H ∧ F g.val = horizontal j ∧ p.character g = a) :
    p.Special P H F j a := by
  obtain ⟨hd,hg,hc⟩ := h.semidirect
  obtain ⟨q,hq,f,hf,hi,hl,hr,he,_⟩ := h.glued_map
  exact ⟨h,hs,horizontal_relation j,ordered j,h.generation.1,h.semidirect,h.generation.2,
    ⟨h.node_injective,h.node_range⟩,h.match_iff,h.node_equivariant,centre_count hc,
    Marking.connected,Marking.stable hd hg hc,p.nodeAction_faithful,h.product_nodes,
    ⟨q,hq,f,hf,hi,hl,hr,he⟩⟩

end InfinityChart

def Pointed (i : Tail) (k : Type) [Field k] [CharP k 23] (j : Position) (a : k) : Prop :=
  ∃ (p : i.InfinityChart k) (P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k))
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23), p.Special P H F j a

namespace InfinityChart
variable {j : Position}

theorem Ramification.pointed_primitive {p : (primitive j).InfinityChart k}
    {P H : Subgroup ((primitive j).Closure k ≃ₐ[RatFunc k] (primitive j).Closure k)}
    (h : p.Ramification P H)
    (f : ((primitive j).Closure k ≃ₐ[RatFunc k] (primitive j).Closure k) ≃* M23) :
    (primitive j).Pointed k j (2 : k)⁻¹ := by
  obtain ⟨c,g,hc,hg,he,ht⟩ := h.mark_primitive f
  exact ⟨p,P,H,_,hc.special _ _ ⟨g,hg,he,ht⟩⟩

theorem Ramification.pointed_fresh {p : (fresh j).InfinityChart k}
    {P H : Subgroup ((fresh j).Closure k ≃ₐ[RatFunc k] (fresh j).Closure k)}
    (h : p.Ramification P H)
    (f : ((fresh j).Closure k ≃ₐ[RatFunc k] (fresh j).Closure k) ≃* M23) :
    (fresh j).Pointed k j (2 : k) := by
  obtain ⟨c,g,hc,hg,he,ht⟩ := h.mark_fresh f
  exact ⟨p,P,H,_,hc.special _ _ ⟨g,hg,he,ht⟩⟩

end InfinityChart
end Mathieu.LocalTails.Tail
