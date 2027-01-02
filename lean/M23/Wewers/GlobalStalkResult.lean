import M23.Wewers.GlobalStalkComplete
import M23.Wewers.GlobalStalkFibre

/-! The chart over either special crossing has exactly one orbit of
40,320 closed nodes. Each local comparison uses the given chart map
to its two component fields. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking IsLocalRing
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)

def Ordinary {B : Type} [CommRing B] [IsLocalRing B] {C : Type} [CommRing C]
    (u : C →+* B) (v : C →+* Node k) : Prop :=
  ∃ e : AdicCompletion (maximalIdeal B) B ≃+* Node k, ∀ z, e (AdicCompletion.of _ _ (u z)) = v z

structure Nodes : Prop where
  count : Nat.card Centre = 40320
  maximal : ∀ b, (p.stalk F b).IsMaximal
  distinct : ∀ a b, p.stalk F a = p.stalk F b ↔ (QuotientGroup.mk a : Centre) = QuotientGroup.mk b
  translate : ∀ a b, (p.stalk F (a*b)).comap (p.chartAction F a) = p.stalk F b
  fibre : ∀ (l : cross k →+* p.chart F),
    (∀ x, (l x).val = (fun _ => polyPower k (left k x),Affine.toDisk i k (right k x))) →
    ∀ (J : Ideal (p.chart F)) [J.IsPrime],
      l (leftAxis k) ∈ J ∧ l (rightAxis k) ∈ J ↔ ∃ b, J = p.stalk F b
  local_ring : ∀ b, ∃ e : p.chartLocal F b ≃+* p.localPair,
    ∀ x, e (algebraMap _ _ x) = p.germ F b x
  ordinary : ∀ b, Ordinary (algebraMap (p.chart F) (p.chartLocal F b))
    (p.localExpansion.comp (p.germ F b))
  action : ∀ b (d : p.D) x, p.localExpansion (p.germ F (b * F d.val) x) =
    p.nodeAction d⁻¹ (p.localExpansion (p.germ F b x))

variable {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)} {p F}

theorem Aligned.nodes (h : p.Aligned P H F) : p.Nodes F := by
  obtain ⟨e,_,he,_⟩ := h.completed_nodes
  exact ⟨centre_count h.semidirect.2.2,h.stalk_maximal,h.stalk_eq,node_translate,
    fun _ hl => h.node_fibre hl,fun b => ⟨h.stalkEquiv b,h.stalk_equiv b⟩,
    fun b => ⟨e b,he b⟩,p.germ_action F⟩

end Mathieu.LocalTails.Tail.InfinityChart
