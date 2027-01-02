import M23.Wewers.GlobalFinitePrime
import M23.Sylow

/-! Finite branch on the Galois closures. For an arbitrary labelling
of the Galois action by M23, the unique nontrivial stabilizer element
above a primitive mark has class 2A. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.FinitePlace
open Polynomial
open scoped Pointwise
variable (i : Tail) (k : Type) [Field k] [CharP k 23] [IsAlgClosed k]
local notation "B" => Base i k
local notation "L" => i.Closure k
local notation "G" => (L ≃ₐ[RatFunc k] L)
attribute [local instance] constants acted

/- The base map on the affine chart with the identity coordinate. -/
omit [CharP k 23] [IsAlgClosed k] in
theorem chart_eq : Affine.chart i (AlgEquiv.refl (R := k)) = algebraMap k[X] L := by
  rw [IsScalarTower.algebraMap_eq k[X] (RatFunc k) L]
  rfl

/-- All finite closed points are rational over k. -/
theorem rational (q : Ideal B) [q.IsMaximal] :
    Function.Bijective (algebraMap k (B ⧸ q)) := by
  have := (normalization i k).1
  have : IsScalarTower k k[X] B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FiniteType k B :=
    Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have : Algebra.FiniteType k (B ⧸ q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k q) Ideal.Quotient.mk_surjective
  let := Ideal.Quotient.field q
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ q)
  have := Algebra.IsIntegral.of_finite k (B ⧸ q)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

theorem stabilizer (q : Ideal B) [q.IsMaximal] :
    MulAction.stabilizer G q = q.inertia G := by
  refine le_antisymm ?_ (Ideal.inertia_le_stabilizer _)
  intro g hg x
  obtain ⟨a,ha⟩ := (rational i k q).surjective (Ideal.Quotient.mk q x)
  have h : x - algebraMap k[X] B (algebraMap k k[X] a) ∈ q :=
    Ideal.Quotient.eq.mp ha.symm
  have hs := Ideal.smul_mem_pointwise_smul g _ q h
  rw [MulAction.mem_stabilizer_iff.mp hg,smul_sub,smul_algebraMap] at hs
  change g • x - x ∈ q
  simpa only [sub_sub_sub_cancel_right] using q.sub_mem hs h

theorem off_mark (q : Ideal B) [q.IsMaximal]
    (h : ¬ ((i = prim7 ∨ i = prim8) ∧ baseT i k ∈ q)) :
    Algebra.IsUnramifiedAt k[X] q ∧ MulAction.stabilizer G q = ⊥ := by
  have := residue_perfect k (q.under k[X])
  have := (normalization i k).1
  rw [stabilizer,← Ideal.ramificationIdx_eq_one_iff]
  exact unramified i k q h

/- A label F acts on the normalization exactly as on the function field. -/
omit [CharP k 23] [IsAlgClosed k] in
def action (F : G ≃* M23) : M23 ≃* (B ≃ₐ[k[X]] B) :=
  F.symm.trans (galRestrict k[X] (RatFunc k) L B)

omit [CharP k 23] [IsAlgClosed k] in
theorem action_eq (F : G ≃* M23) (g : M23) (x : B) :
    action i k F g x = F.symm g • x :=
  Subtype.ext (algebraMap_galRestrict_apply k[X] (F.symm g) x)

theorem tame_class (F : G ≃* M23) (q : Ideal B) [q.IsMaximal]
    (hi : i = prim7 ∨ i = prim8) (ht : baseT i k ∈ q) :
    q.ramificationIdx k[X] = 2 ∧ Nat.card (q.inertia G) = 2 ∧
      ∃ g : M23, g ≠ 1 ∧ g*g = 1 ∧ ConjClasses.mk g = C2A ∧
        (∀ b : M23, F.symm b • q = q ↔ b = 1 ∨ b = g) ∧
        (∀ b : M23, (∀ x : B, action i k F b x - x ∈ q) ↔ b = 1 ∨ b = g) := by
  have hc := card_two i k q hi ht
  obtain ⟨σ,hσ⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp ((branch_iff i k q).mpr ⟨hi,ht⟩)
  have hn : σ.val ≠ 1 := fun e => hσ (Subtype.ext e)
  have h2 : σ * σ = 1 := by
    have e := pow_card_eq_one' (x := σ)
    rwa [hc,pow_two] at e
  have ne : F σ.val ≠ 1 := (map_ne_one_iff _ F.injective).mpr hn
  have sq : F σ.val * F σ.val = 1 := by
    rw [← map_mul,show σ.val * σ.val = 1 from congrArg Subtype.val h2,map_one]
  have he (b : M23) : F.symm b ∈ q.inertia G ↔ b = 1 ∨ b = F σ.val := by
    constructor
    · intro hb
      by_cases eb : b = 1
      · exact Or.inl eb
      have := (normalization i k).2.1
      have hne := (map_ne_one_iff _ F.symm.injective).mpr eb
      have eq := common_move (baseT_nonzero i k) q (into i k) (into_injective i k)
        (into_act i k) (fun _ _ e => (i.generic_chart_action k).2 (Equiv.ext e))
        hb σ.property hne hn
      exact Or.inr ((F.apply_symm_apply b).symm.trans (congrArg F eq))
    · rintro (rfl|rfl)
      · rw [map_one]; exact Subgroup.one_mem _
      · rw [F.symm_apply_apply]; exact σ.property
  refine ⟨(inertia_card i k q).symm.trans hc,hc,F σ.val,ne,sq,involution_mem_C2A sq ne,?_,?_⟩
  · intro b
    rw [← MulAction.mem_stabilizer_iff,stabilizer]
    exact he b
  · intro b
    simp only [action_eq]
    exact he b

end Mathieu.LocalTails.Tail.FinitePlace
