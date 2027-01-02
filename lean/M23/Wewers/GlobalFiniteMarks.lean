import M23.Wewers.GlobalFiniteResult

/-! The quotient and geometric marking on each finite tail chart. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.FinitePlace
open Polynomial
open scoped Pointwise
variable (i : Tail) (k : Type) [Field k] [CharP k 23] [IsAlgClosed k]
local notation "B" => Base i k
local notation "L" => i.Closure k
local notation "G" => (L ≃ₐ[RatFunc k] L)

omit [IsAlgClosed k] in
theorem fixed (F : G ≃* M23) (x : B) :
    (∀ g, action i k F g x = x) ↔ ∃ a : k[X], algebraMap k[X] B a = x := by
  have := (normalization i k).2.2.2
  constructor
  · intro h
    apply Algebra.IsInvariant.isInvariant («G» := G)
    intro g
    simpa only [action_eq,F.symm_apply_apply] using h (F g)
  · rintro ⟨a,rfl⟩ g
    exact (action i k F g).commutes a

def marks : Set (Ideal B) := {q | q.IsMaximal ∧ baseT i k ∈ q}

omit [IsAlgClosed k] in
theorem marked_orbit (q : Ideal B) (hq : q ∈ marks i k) :
    marks i k = MulAction.orbit G q := by
  obtain ⟨hm,ht⟩ := hq
  obtain ⟨_,_,_,_⟩ := normalization i k
  ext r
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨hr,ht'⟩
    have := over_zero i k q ht
    have := over_zero i k r ht'
    exact Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {X} : Ideal k[X]) q r G
  · rintro ⟨g,rfl⟩
    have he : baseT i k ∈ g • q := by
      have h := Ideal.smul_mem_pointwise_smul g _ q ht
      rwa [baseT,smul_algebraMap] at h
    refine ⟨(Ideal.IsPrime.smul (I := q) g).isMaximal ?_,he⟩
    intro e
    rw [e] at he
    exact baseT_nonzero i k he

theorem marked_count (F : G ≃* M23) (hi : i = prim7 ∨ i = prim8) :
    Nat.card (marks i k) = 5100480 := by
  obtain ⟨q,hq,h⟩ := ramified i k hi
  have ht : baseT i k ∈ q := Ideal.pow_le_self (by decide : 2 ≠ 0) h
  rw [marked_orbit i k q ⟨hq,ht⟩,Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G q),
    ← Subgroup.index_eq_card,stabilizer]
  have hc := (q.inertia G).card_mul_index
  rw [card_two i k q hi ht,Nat.card_congr F.toEquiv,card_M23] at hc
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hc

attribute [local instance] constants

structure Marked (F : G ≃* M23) : Prop where
  finite : Module.Finite k[X] B
  regular : IsDedekindDomain B
  field : IsFractionRing B L
  equivariance : ∀ b x, (action i k F b x).val = F.symm b x.val
  quotient : ∀ x, (∀ g, action i k F g x = x) ↔ ∃ a : k[X], algebraMap k[X] B a = x
  rational : ∀ (q : Ideal B) [q.IsMaximal],
    Function.Bijective (algebraMap k (B ⧸ q))
  free : ∀ (q : Ideal B) [q.IsMaximal], (¬ ((i = prim7 ∨ i = prim8) ∧ baseT i k ∈ q)) →
    Algebra.IsUnramifiedAt k[X] q ∧ MulAction.stabilizer G q = ⊥
  primitive : (i = prim7 ∨ i = prim8) →
    Nat.card (marks i k) = 5100480 ∧
      ∀ q ∈ marks i k, marks i k = MulAction.orbit G q ∧
        q.ramificationIdx k[X] = 2 ∧ Nat.card (q.inertia G) = 2 ∧
        ∃ g : M23, g ≠ 1 ∧ g*g = 1 ∧ ConjClasses.mk g = C2A ∧
          (∀ b : M23, F.symm b • q = q ↔ b = 1 ∨ b = g) ∧
          (∀ b : M23, (∀ x : B, action i k F b x - x ∈ q) ↔ b = 1 ∨ b = g)

theorem marked (F : G ≃* M23) : Marked i k F := by
  obtain ⟨a,b,c,_⟩ := normalization i k
  refine ⟨a,b,c,fun g x => congrArg Subtype.val (action_eq i k F g x),
    fixed i k F,rational i k,off_mark i k,fun hi => ⟨marked_count i k F hi,?_⟩⟩
  rintro q ⟨hm,ht⟩
  exact ⟨marked_orbit i k q ⟨hm,ht⟩,tame_class i k F q hi ht⟩

end Mathieu.LocalTails.Tail.FinitePlace
