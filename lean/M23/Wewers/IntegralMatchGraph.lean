import M23.Wewers.IntegralMatchOrbit

/-!
Incidence of the induced central components and the two connected
tails. Count both sets of wild markings on every central component.
The resulting marked graph is connected and every component has at
least three special points even before adding the finite tame branches.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
open Subgroup
open scoped Pointwise

/-- Each of the two ordered wild orbits has stabilizer P. -/
abbrev WildOrbit := M23 ⧸ wild
def overCentre : WildOrbit → Centre := quotientMapOfLE le_normalizer

theorem overCentre_equivariant (g : M23) (m : WildOrbit) :
    overCentre (g • m) = g • overCentre m := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective m
  rfl

theorem mark_count (hd : Disjoint wild tame) (hs : wild ⊔ tame = inertia) (C : Centre) :
    Nat.card {m : WildOrbit // overCentre m = C} = 11 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective C
  let f : tame → {m : WildOrbit // overCentre m = QuotientGroup.mk a} :=
    fun u => ⟨QuotientGroup.mk (a*u.val),QuotientGroup.mk_mul_of_mem a (tame_le u.property)⟩
  have hi : Function.Injective f := by
    intro u v e
    have eq : (QuotientGroup.mk (a*u.val) : WildOrbit) = QuotientGroup.mk (a*v.val) :=
      congrArg Subtype.val e
    rw [QuotientGroup.eq,mul_inv_rev,mul_assoc,inv_mul_cancel_left] at eq
    exact Subtype.ext (inv_mul_eq_one.mp (Subgroup.mem_bot.mp (hd.le_bot
      (show u.val⁻¹*v.val ∈ wild ⊓ tame from
        ⟨eq,tame.mul_mem (tame.inv_mem u.property) v.property⟩))))
  have hf : Function.Surjective f := by
    rintro ⟨m,hm⟩
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective m
    change (QuotientGroup.mk b : Centre) = QuotientGroup.mk a at hm
    have hd' : a⁻¹*b ∈ (inertia : Set M23) := QuotientGroup.eq.mp hm.symm
    rw [← hs,sup_comm,coe_mul_of_left_le_normalizer_right _ _ tame_le] at hd'
    obtain ⟨x,hx,y,hy,he⟩ := hd'
    change x * y = a⁻¹ * b at he
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    change (QuotientGroup.mk (a*x) : WildOrbit) = QuotientGroup.mk b
    rw [← QuotientGroup.mk_mul_of_mem (a*x) hy,mul_assoc,he,mul_inv_cancel_left]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hf⟩),tame,Nat.card_zpowers,
    orderOf_eq_prime mu_power mu_nontrivial]

theorem centre_count (hD : Nat.card inertia = 253) : Nat.card Centre = 40320 := by
  have h := inertia.card_mul_index
  rw [hD,Subgroup.index_eq_card,card_M23] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 253) h

abbrev Side := Fin 2
abbrev Vertex := Centre ⊕ Side
abbrev Edge := Centre × Side

/-- Left ends are central, right ends are tails. The tail end of the
edge (C,t) is the translate indexed by C on tail t. -/
def adjacent (x y : Vertex) : Prop :=
  ∃ e : Edge, x = Sum.inl e.1 ∧ y = Sum.inr e.2

theorem connected (x y : Vertex) : Relation.EqvGen adjacent x y := by
  have edge (c : Centre) (t : Side) :
      Relation.EqvGen adjacent (.inl c) (.inr t) := .rel _ _ ⟨(c,t),rfl,rfl⟩
  have path (v : Vertex) : Relation.EqvGen adjacent v (.inr 0) := by
    cases v with
    | inl c => exact edge c 0
    | inr t => exact .trans _ _ _ (.symm _ _ (edge baseCentre t)) (edge baseCentre 0)
  exact .trans _ _ _ (path x) (.symm _ _ (path y))

/-- This counts only nodes on a tail. On the centre it counts both
nodes and the two distinct families of wild markings. -/
def Flags : Vertex → Type
  | .inl c => Side ⊕ (Side × {m : WildOrbit // overCentre m = c})
  | .inr _ => Centre

theorem stable (hd : Disjoint wild tame) (hs : wild ⊔ tame = inertia)
    (hD : Nat.card inertia = 253) (v : Vertex) :
    3 ≤ Nat.card (Flags v) := by
  cases v with
  | inl c =>
    rw [Flags,Nat.card_sum,Nat.card_prod,mark_count hd hs c,Nat.card_fin]
    decide
  | inr t =>
    rw [Flags,centre_count hD]
    decide

end Mathieu.LocalTails.Marking
