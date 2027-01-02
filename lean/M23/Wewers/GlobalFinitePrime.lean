import M23.Wewers.GlobalFiniteSheets
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Jacobson.Ring

/-! Existence of a ramified point above the finite branch, using
lying over at an actual critical point of the quotient curve. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.FinitePlace
open Polynomial TailBasis
variable (i : Tail) (k : Type) [Field k] [CharP k 23] [IsAlgClosed k]
local notation "B" => Base i k
local notation "L" => i.Closure k
local notation "G" => (L ≃ₐ[RatFunc k] L)
attribute [local instance] constants

theorem critical_point (hi : i = prim7 ∨ i = prim8) :
    ∃ φ : i.Source k →ₐ[k] k, φ (i.D k) = 0 := by
  obtain ⟨⟨⟨x,y⟩,hy,hx⟩⟩ := (Nat.card_pos_iff.mp
    ((i.critical_card k hi).symm ▸ (by decide : 0 < 8) :
      0 < Nat.card {p : k × k // p.2 ^ i.n = (i.Q k).eval p.1 ∧
        (i.critical k).eval p.1 = 0})).1
  obtain ⟨φ,hx',_⟩ := chart_point (i.Q k) i.n x y (by simpa using hy)
  refine ⟨φ,?_⟩
  rw [D,coeff,← coordinates,hx']
  simpa using hx

theorem ramified (hi : i = prim7 ∨ i = prim8) :
    ∃ q : Ideal B, q.IsMaximal ∧ baseT i k ∈ q^2 := by
  obtain ⟨φ,hφ⟩ := critical_point i k hi
  obtain ⟨f⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card (i.GenericPoint k L)
    by rw [i.generic_points k];decide)).1
  let j := into i k f
  let := cover (i.Q k) (i.H k) i.n
  let := (cover (i.Q k) (i.H k) i.n).toSMul
  let := j.val.toRingHom.toAlgebra
  have : IsScalarTower k[X] (i.Source k) B :=
    IsScalarTower.of_algebraMap_eq (S := i.Source k) (A := B) fun a => Subtype.ext (polynomial_base i k f a).symm
  have : Algebra.IsIntegral (i.Source k) B := Algebra.IsIntegral.tower_top k[X]
  have := RingHom.ker_isPrime φ
  obtain ⟨q,_,hq,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ)
    (⊥ : Ideal B) (by
      rw [Ideal.under_def,Ideal.comap_bot_of_injective (algebraMap (i.Source k) B) (sheet_embedding i k f)]
      exact bot_le)
  have hd : d j ∈ q := by
    change i.D k ∈ q.under (i.Source k)
    rw [he]
    exact hφ
  have h2 := (q^2 : Ideal B).mul_mem_right (u j) (Ideal.pow_mem_pow hd 2)
  rw [product] at h2
  have := (normalization i k).2.1
  refine ⟨q,hq.isMaximal ?_,h2⟩
  intro e
  have hm : baseT i k ∈ q := Ideal.pow_le_self (by decide : 2 ≠ 0) h2
  rw [e] at hm
  exact baseT_nonzero i k hm

omit [CharP k 23] in
theorem residue_perfect (p : Ideal k[X]) [p.IsMaximal] : PerfectField p.ResidueField := by
  have : Algebra.FiniteType k p.ResidueField :=
    Algebra.FiniteType.trans (S := k[X]) inferInstance inferInstance
  have := finite_of_finite_type_of_isJacobsonRing k p.ResidueField
  exact PerfectField.of_ringEquiv (RingEquiv.ofBijective (algebraMap k p.ResidueField)
    IsAlgClosed.algebraMap_bijective_of_isIntegral)

omit [CharP k 23] [IsAlgClosed k] in
theorem faithful : FaithfulSMul k[X] B := by
  apply (faithfulSMul_iff_algebraMap_injective k[X] B).mpr
  intro x y e
  apply IsFractionRing.injective k[X] (RatFunc k)
  apply (algebraMap (RatFunc k) L).injective
  rw [← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  exact congrArg Subtype.val e

theorem inertia_card (q : Ideal B) [q.IsMaximal] :
    Nat.card (q.inertia G) = q.ramificationIdx k[X] := by
  obtain ⟨hf,_,_,hg⟩ := normalization i k
  have := faithful i k
  have : Module.IsTorsionFree k[X] B := by infer_instance
  have := residue_perfect k (q.under k[X])
  rw [Ideal.card_inertia_eq_ramificationIdxIn (q.under k[X]) q,
    Ideal.ramificationIdxIn_eq_ramificationIdx _ q G]

omit [CharP k 23] [IsAlgClosed k] in
theorem over_zero (q : Ideal B) [q.IsMaximal] (ht : baseT i k ∈ q) :
    q.LiesOver (Ideal.span {X} : Ideal k[X]) := by
  have hp := ((Ideal.span_singleton_prime (X_ne_zero (R := k))).mpr prime_X).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp X_ne_zero)
  exact ⟨hp.eq_of_le (Ideal.IsMaximal.under k[X] q).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr ht)⟩

/-- All primes over the primitive finite branch have exact inertia order two. -/
theorem card_two (q : Ideal B) [q.IsMaximal] (hi : i = prim7 ∨ i = prim8)
    (ht : baseT i k ∈ q) : Nat.card (q.inertia G) = 2 := by
  refine le_antisymm (bound i k q).1 ?_
  obtain ⟨r,hr,ht2⟩ := ramified i k hi
  have hrt : baseT i k ∈ r := Ideal.pow_le_self (by decide : 2 ≠ 0) ht2
  have := over_zero i k q ht
  have := over_zero i k r hrt
  obtain ⟨_,_,_,_⟩ := normalization i k
  have := faithful i k
  let p : Ideal k[X] := Ideal.span {X}
  have hn : p.map (algebraMap k[X] B) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (mt Ideal.span_singleton_eq_bot.mp X_ne_zero)
  rw [inertia_card i k q, Ideal.ramificationIdx_eq_of_isGaloisGroup p q r G,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p r hn]
  apply (Ideal.finiteMultiplicity hr.ne_top hn).le_multiplicity_of_pow_dvd
  rw [Ideal.dvd_iff_le]
  unfold p
  rw [Ideal.map_span,Set.image_singleton,Ideal.span_singleton_le_iff_mem]
  exact ht2

theorem branch_iff (q : Ideal B) [q.IsMaximal] :
    q.inertia G ≠ ⊥ ↔ (i = prim7 ∨ i = prim8) ∧ baseT i k ∈ q := by
  refine ⟨(bound i k q).2,fun ⟨hi,ht⟩ e => ?_⟩
  have h := Subgroup.card_eq_one.mpr e
  rw [card_two i k q hi ht] at h
  exact (by decide : 2 ≠ 1) h

theorem unramified (q : Ideal B) [q.IsMaximal]
    (h : ¬ ((i = prim7 ∨ i = prim8) ∧ baseT i k ∈ q)) :
    q.ramificationIdx k[X] = 1 ∧ q.inertia G = ⊥ := by
  rw [← inertia_card i k q,Subgroup.card_eq_one]
  exact and_self_iff.mpr (not_not.mp (mt (branch_iff i k q).mp h))

end Mathieu.LocalTails.Tail.FinitePlace
