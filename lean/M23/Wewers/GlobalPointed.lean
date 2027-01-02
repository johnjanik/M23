import M23.Wewers.GlobalFlags
import M23.Wewers.GlobalFiniteContraction
import M23.Wewers.GlobalRegular
import M23.Wewers.GlobalFiniteMarks
import M23.Wewers.GlobalStalkResult
import M23.Wewers.GlobalQuotient

/-! Marked stability for the affine presentation. The two nodal orbits
are counted as sets of actual maximal ideals. The tame orbit occurs on
the finite normalization away from the overlap T ≠ 0. The wild points
on the central lines avoid both 0 and infinity. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Marking InfinityChart
variable {k : Type} [Field k] [CharP k 23] {j : Position}

namespace InfinityChart
variable {i : Tail} {p : i.InfinityChart k}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}

theorem Nodes.closed_count (h : p.Nodes F) :
    Nat.card (Set.range (p.stalk F)) = 40320 := by
  let f : Centre → Ideal (p.chart F) := fun c => p.stalk F c.out
  have he (c d : Centre) : f c = f d ↔ c = d := by
    unfold f
    rw [h.distinct,show (QuotientGroup.mk c.out : Centre) = c from Quotient.out_eq' c,
      show (QuotientGroup.mk d.out : Centre) = d from Quotient.out_eq' d]
  have hr : Set.range (p.stalk F) = Set.range f := by
    ext J
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨QuotientGroup.mk b,(h.distinct _ _).mpr (Quotient.out_eq' _)⟩
    · rintro ⟨c,rfl⟩
      exact ⟨c.out,rfl⟩
  rw [hr,Nat.card_range_of_injective (show Function.Injective f from fun _ _ => (he _ _).mp)]
  exact h.count

structure PointedCharts {i : Tail} (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23) : Prop where
  nodes : p.Nodes F
  count : Nat.card (Set.range (p.stalk F)) = 40320
  regular : p.Regular F
  quotient : p.MarkedQuotient F
  affine : FinitePlace.Marked i k F

theorem Aligned.pointed_charts [IsAlgClosed k]
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
    (h : p.Aligned P H F) : p.PointedCharts F :=
  ⟨h.nodes,h.nodes.closed_count,h.regular,h.quotient,FinitePlace.marked i k F⟩

end InfinityChart

/-- All charts use the chosen pair of Galois identifications, including
the exact crossing quotient and the finite branch calculations. -/
structure PointedGeometry (j : Position) (p : (primitive j).InfinityChart k)
    (q : (fresh j).InfinityChart k)
    (F : ((primitive j).Closure k ≃ₐ[RatFunc k] (primitive j).Closure k) ≃* M23)
    (G : ((fresh j).Closure k ≃ₐ[RatFunc k] (fresh j).Closure k) ≃* M23) : Prop where
  first : p.PointedCharts F
  second : q.PointedCharts G
  central : (∃ ζ : k, IsPrimitiveRoot ζ 12) ∧ ∀ ζ : k, IsPrimitiveRoot ζ 12 → CentralPoints ζ j
  wild : ∀ ζ : k, IsPrimitiveRoot ζ 12 → p.WildFlags F ζ j
  sections : ∀ ζ : k, IsPrimitiveRoot ζ 12 → p.Sections F ζ j
  horizontal : ∀ ζ : k, IsPrimitiveRoot ζ 12 →
    (∃ α : RatFunc k ≃ₐ[k] RatFunc k, α RatFunc.X = RatFunc.C 2 * RatFunc.X) ∧
    ∀ α : RatFunc k ≃ₐ[k] RatFunc k, α RatFunc.X = RatFunc.C 2 * RatFunc.X →
      CharacterCompatibility j ζ p F q G α
  primitive_count : Nat.card (Set.range (p.stalk F) ⊕ FinitePlace.marks (primitive j) k) = 5140800
  fresh_free : ∀ (J : Ideal (FinitePlace.Base (fresh j) k)) [J.IsMaximal],
    Algebra.IsUnramifiedAt (Polynomial k) J
  vertices : Nat.card Vertex = 40322
  edges : Nat.card Edge = 80640
  connected : ∀ x y, Relation.EqvGen adjacent x y
  stable : ∀ v, 3 ≤ Nat.card (Flags v)
  atlas : p.Joined F q G
  projection : ∃ l : targetRings k →+* p.joint F q G, Function.Injective l ∧
    (∀ x, (l x).val = pullFunctions k (primitive j) (fresh j) x.val) ∧
    ∀ g x, p.jointAction F q G g (l x) = l x

def GlobalPointed (k : Type) [Field k] [CharP k 23] (j : Position) : Prop :=
  ∃ (p : (primitive j).InfinityChart k) (q : (fresh j).InfinityChart k)
    (P H : Subgroup ((primitive j).Closure k ≃ₐ[RatFunc k] (primitive j).Closure k))
    (P' H' : Subgroup ((fresh j).Closure k ≃ₐ[RatFunc k] (fresh j).Closure k))
    (F : ((primitive j).Closure k ≃ₐ[RatFunc k] (primitive j).Closure k) ≃* M23)
    (G : ((fresh j).Closure k ≃ₐ[RatFunc k] (fresh j).Closure k) ≃* M23),
    ∃ (a : p.Special P H F j (2 : k)⁻¹) (b : q.Special P' H' G j (2 : k)),
      (∀ x : inertia, a.aligned.markedCharacter x * b.aligned.markedCharacter x = 1) ∧
      PointedGeometry j p q F G

theorem GlobalPointed.special_map (h : GlobalPointed k j) : SpecialMap k j := by
  obtain ⟨p,q,P,H,Q,J,F,G,a,b,hi,hg⟩ := h
  exact ⟨p,q,P,H,Q,J,F,G,a,b,hi,hg.atlas,hg.projection⟩

theorem global_pointed [IsAlgClosed k] (hp : (primitive j).Pointed k j (2 : k)⁻¹)
    (hq : (fresh j).Pointed k j (2 : k)) : GlobalPointed k j := by
  obtain ⟨p,P,H,F,a⟩ := hp
  obtain ⟨q,Q,J,G,b⟩ := hq
  have u := a.aligned.pointed_charts
  have v := b.aligned.pointed_charts
  refine ⟨p,q,P,H,Q,J,F,G,a,b,a.inverse_characters b,u,v,
    ⟨central_root k,fun _ hz => central_points hz j⟩,fun _ hz => a.wild_flags hz,
    fun _ hz => a.aligned.sections hz j,?_,?_,?_,?_,?_,
    a.connected,a.stable,a.join b,a.aligned.joint_map b.aligned⟩
  · intro ζ hz
    obtain ⟨_,_,α,_,_,_,_,_,_,hα,_⟩ := Central.reduced_action hz j
    exact ⟨⟨α,hα⟩,a.character_compatibility b hz⟩
  · have hi : primitive j = prim7 ∨ primitive j = prim8 := by unfold primitive;split <;> simp
    have hc := (u.affine.primitive hi).1
    have := Nat.finite_of_card_ne_zero (hc.trans_ne (by decide))
    have := Nat.finite_of_card_ne_zero (u.count.trans_ne (by decide))
    rw [Nat.card_sum,u.count,hc]
  · intro r hr
    exact (v.affine.free r (by unfold fresh;split <;> simp)).1
  · rw [Vertex,Nat.card_sum,a.centres,Nat.card_fin]
  · rw [Edge,Nat.card_prod,a.centres,Nat.card_fin]

end Mathieu.LocalTails.Tail
