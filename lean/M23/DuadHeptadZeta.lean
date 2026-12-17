/-
Duad fields and heptad fields have the same Dedekind zeta function [GM, Corollary 6.2].

Let `K` be a number field, Galois over `ℚ`, and `α₀, …, α₂₂ ∈ K` distinct, labelled so that the
automorphisms of `K` act on them through `M₂₃` (`ActsThroughM23`).  For a duad `d` and a heptad
`H`, the duad field `ℚ(∑_{i∈d} αᵢ)` and the heptad field `ℚ(∑_{i∈H} αᵢ)` are not isomorphic
(`duadField_not_equiv_heptadField`), but:

* `natCard_fixedBy_quotient_stabilizer`: the fixed points of `g` on the cosets of the stabilizer of
  `x` correspond to the conjugates of `x` that `g` fixes;
* `card_fixedBy_duad_eq_heptad`: so the permutation characters of `Gal(K/ℚ)` on the cosets of the
  two stabilizers agree, by Proposition 6.1 (`ncard_fixed_conj_duad_eq_heptad`);
* `dedekindZeta_duadField_eq_heptadField`: the two fields have the same Dedekind zeta function,
  by Perlis's theorem (`Perlis.dedekindZeta_eq`) and the Galois correspondence.
-/
import M23.DuadHeptadFields
import M23.PerlisZeta

namespace Mathieu

open M23.Kit IntermediateField NumberField MulAction

theorem orbitEquivQuotientStabilizer_symm_smul {G X : Type*} [Group G] [MulAction G X] (x : X)
    (g : G) (q : G ⧸ stabilizer G x) :
    (((orbitEquivQuotientStabilizer G x).symm (g • q)) : X) =
      g • ((orbitEquivQuotientStabilizer G x).symm q : X) := by
  induction q using QuotientGroup.induction_on with
  | H a =>
    rw [MulAction.Quotient.smul_coe, orbitEquivQuotientStabilizer_symm_apply,
      orbitEquivQuotientStabilizer_symm_apply, smul_eq_mul, mul_smul]

/-- The fixed points of `g` on the cosets of the stabilizer of `x` correspond to the conjugates of
`x` that `g` fixes. -/
theorem natCard_fixedBy_quotient_stabilizer {G X : Type*} [Group G] [MulAction G X] (x : X)
    (g : G) :
    Nat.card (fixedBy (G ⧸ stabilizer G x) g) = {y ∈ orbit G x | g • y = y}.ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr ((Equiv.subtypeEquiv (orbitEquivQuotientStabilizer G x).symm
    fun q => ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ orbit G x) fun y => g • y = y))
  rw [mem_fixedBy, ← orbitEquivQuotientStabilizer_symm_smul, Subtype.coe_inj,
    (orbitEquivQuotientStabilizer G x).symm.injective.eq_iff]

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

omit [IsGalois ℚ K] in
/-- **The permutation characters agree**: every automorphism of `K` fixes as many cosets of the
stabilizer of the duad sum as of the stabilizer of the heptad sum. -/
theorem card_fixedBy_duad_eq_heptad {α : Fin 23 → K} (hα : Function.Injective α)
    (hG : ActsThroughM23 α) {d H : Finset (Fin 23)} (hd : d.card = 2) (hH : IsHeptad H)
    (σ : Gal(K/ℚ)) :
    Nat.card (fixedBy (Gal(K/ℚ) ⧸ stabilizer Gal(K/ℚ) (rootSum α d)) σ) =
      Nat.card (fixedBy (Gal(K/ℚ) ⧸ stabilizer Gal(K/ℚ) (rootSum α H)) σ) := by
  rw [natCard_fixedBy_quotient_stabilizer, natCard_fixedBy_quotient_stabilizer]
  exact ncard_fixed_conj_duad_eq_heptad hα hG σ hd hH

/-- **Corollary 6.2.**  The duad field and the heptad field have the same Dedekind zeta function,
though they are not isomorphic (`duadField_not_equiv_heptadField`). -/
theorem dedekindZeta_duadField_eq_heptadField {α : Fin 23 → K} (hα : Function.Injective α)
    (hG : ActsThroughM23 α) {d H : Finset (Fin 23)} (hd : d.card = 2) (hH : IsHeptad H) :
    dedekindZeta ℚ⟮rootSum α d⟯ = dedekindZeta ℚ⟮rootSum α H⟯ := by
  have h := Perlis.dedekindZeta_eq (stabilizer Gal(K/ℚ) (rootSum α d))
    (stabilizer Gal(K/ℚ) (rootSum α H)) (card_fixedBy_duad_eq_heptad hα hG hd hH)
  rwa [← fixingSubgroup_adjoin_simple, ← fixingSubgroup_adjoin_simple,
    IsGalois.fixedField_fixingSubgroup, IsGalois.fixedField_fixingSubgroup] at h

end Mathieu
