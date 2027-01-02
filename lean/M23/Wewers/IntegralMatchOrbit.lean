import M23.Wewers.IntegralMatch
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The two ends of a central component have the same stabilizer D.
For a given marked tail the translates of its distinguished point are
actual valuation rings. Their unique pairing with the central components
is exactly the simultaneous-translate condition of Wewers §2.2.3. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
namespace Marking
open Subgroup

abbrev Centre := M23 ⧸ inertia
abbrev baseCentre : Centre := QuotientGroup.mk (1 : M23)

theorem tame_le : tame ≤ inertia := zpowers_le.mpr mu_inertia

theorem intersection : tame ⊓ inertia = tame := inf_eq_left.mpr tame_le

theorem base_fixed (a : M23) : a • baseCentre = baseCentre ↔ a ∈ inertia := by
  change QuotientGroup.mk (a*1) = (QuotientGroup.mk (1 : M23) : Centre) ↔ _
  rw [eq_comm,QuotientGroup.eq,inv_one,one_mul,mul_one]

end Marking

namespace Tail.InfinityChart
open Marking Infinity
open scoped Pointwise
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
local notation "G" => AlgEquiv (RatFunc k) (Closure i k) (Closure i k)
variable {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
variable {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}

theorem Aligned.semidirect (h : p.Aligned P H F) :
    Disjoint wild tame ∧ wild ⊔ tame = inertia ∧ Nat.card inertia = 253 := by
  rw [← h.wild_image,← h.tame_image,← h.inertia_image,← Subgroup.map_sup,
    h.ram.generate,Subgroup.card_map_of_injective F.injective]
  refine ⟨?_,rfl,h.ram.card⟩
  refine disjoint_iff_inf_le.mpr fun x hx => ?_
  have he := h.ram.disjoint.le_bot
    (show F.symm x ∈ P ⊓ H from
     ⟨Subgroup.mem_map_equiv.mp hx.1,Subgroup.mem_map_equiv.mp hx.2⟩)
  exact Subgroup.mem_bot.mpr (F.symm.injective ((Subgroup.mem_bot.mp he).trans
    (map_one F.symm).symm))

theorem Aligned.generation (h : p.Aligned P H F) :
    inertia ⊔ F.toMonoidHom.range = ⊤ ∧
    tame ⊓ p.D.map F.toMonoidHom = tame := by
  rw [h.inertia_image,intersection,MonoidHom.range_eq_top.mpr F.surjective,sup_top_eq]
  exact ⟨rfl,rfl⟩

theorem Aligned.fixed (h : p.Aligned P H F) (a : M23) :
    F.symm a • valuationSubring p.v = valuationSubring p.v ↔ a ∈ inertia := by
  rw [← h.inertia_image,Subgroup.mem_map_equiv,h.ram.decomposition]
  exact MulAction.mem_stabilizer_iff.symm

theorem Aligned.same (h : p.Aligned P H F) (a b : M23) :
    F.symm a • valuationSubring p.v = F.symm b • valuationSubring p.v ↔
      (QuotientGroup.mk a : Centre) = QuotientGroup.mk b := by
  rw [QuotientGroup.eq,← h.fixed,map_mul,map_inv,mul_smul,inv_smul_eq_iff,eq_comm]

/-- A node upstairs on a connected tail, indexed by the corresponding
copy of the central component. -/
def Aligned.node (h : p.Aligned P H F) (C : Centre) : ValuationSubring (i.Closure k) :=
  Quotient.liftOn C (fun a => F.symm a • valuationSubring p.v)
    (fun a b hab => (h.same a b).mpr (Quotient.sound hab))

theorem Aligned.node_mk (h : p.Aligned P H F) (a : M23) :
    h.node (QuotientGroup.mk a) = F.symm a • valuationSubring p.v := rfl

theorem Aligned.node_base (h : p.Aligned P H F) :
    h.node baseCentre = valuationSubring p.v := by
  rw [baseCentre,h.node_mk,map_one,one_smul]

theorem Aligned.node_injective (h : p.Aligned P H F) : Function.Injective h.node := by
  intro x y
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
  exact (h.same a b).mp

theorem Aligned.node_range (h : p.Aligned P H F) :
    Set.range h.node = MulAction.orbit G (valuationSubring p.v) := by
  ext W
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨C,rfl⟩
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective C
    exact ⟨F.symm a,rfl⟩
  · rintro ⟨g,rfl⟩
    exact ⟨QuotientGroup.mk (F g),by rw [h.node_mk,F.symm_apply_apply]⟩

theorem Aligned.node_equivariant (h : p.Aligned P H F) (a : M23) (C : Centre) :
    h.node (a • C) = F.symm a • h.node C := by
  obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective C
  change h.node (QuotientGroup.mk (a*b)) = _
  rw [h.node_mk,h.node_mk,map_mul,mul_smul]

theorem Aligned.match_iff (h : p.Aligned P H F) (C : Centre)
    (W : ValuationSubring (i.Closure k)) :
    h.node C = W ↔ ∃ a : M23, a • C = baseCentre ∧ F.symm a • W = valuationSubring p.v := by
  constructor
  · rintro rfl
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective C
    have eq : b⁻¹ • (QuotientGroup.mk b : Centre) = baseCentre := by
      change QuotientGroup.mk (b⁻¹*b) = _
      rw [inv_mul_cancel]
    exact ⟨b⁻¹,eq,by rw [← h.node_equivariant,eq,h.node_base]⟩
  · rintro ⟨a,ha,he⟩
    apply MulAction.injective (F.symm a)
    dsimp only
    rw [← h.node_equivariant,ha,h.node_base,he]

end Tail.InfinityChart
end Mathieu.LocalTails
