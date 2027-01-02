import M23.Wewers.IntegralDVRComplete
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic

/-! A totally ramified extension by a root of X^e+p. Its reduction is
the reduction of the constant coefficient. The uniformizer, residue
field, adic completeness and module rank are all computed here. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.RamifiedBase
open Polynomial IsLocalRing

variable {A k : Type} [CommRing A] [Field k]
variable (p : A) (e : ℕ)

def poly := X ^ e + C p
abbrev Ext := AdjoinRoot (poly p e)
abbrev π := AdjoinRoot.root (poly p e)

theorem root_pow : π p e ^ e = -(algebraMap A (Ext p e) p) := by
  have he := AdjoinRoot.eval₂_root (poly p e)
  rw [poly,eval₂_add,eval₂_pow,eval₂_X,eval₂_C] at he
  exact eq_neg_of_add_eq_zero_left he

variable {p e} (he : 0 < e) (f : A →+* k) (hker : RingHom.ker f = Ideal.span {p})

include he hker in
private theorem reduce_eq : (poly p e).eval₂ f 0 = 0 := by
  rw [poly,eval₂_add,eval₂_pow,eval₂_X,eval₂_C,zero_pow he.ne',zero_add,
    ← RingHom.mem_ker,hker,Ideal.mem_span_singleton]

def reduce (he : 0 < e) (f : A →+* k) (hker : RingHom.ker f = Ideal.span {p}) :
    Ext p e →+* k :=
  AdjoinRoot.lift f 0 (reduce_eq he f hker)

theorem reduction_surjective (hf : Function.Surjective f) :
    Function.Surjective (reduce he f hker) := by
  intro z
  obtain ⟨a,rfl⟩ := hf z
  exact ⟨AdjoinRoot.of _ a, AdjoinRoot.lift_of _⟩

theorem reduction_ker : RingHom.ker (reduce he f hker) = Ideal.span {π p e} := by
  apply le_antisymm
  · intro x hx
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      rw [RingHom.mem_ker,reduce,AdjoinRoot.lift_mk,eval₂_at_zero,← RingHom.mem_ker,
        hker,Ideal.mem_span_singleton] at hx
      have hc : π p e ∣ AdjoinRoot.of (poly p e) (q.coeff 0) := by
        apply dvd_trans _ (map_dvd (AdjoinRoot.of _) hx)
        have h := dvd_pow_self (π p e) he.ne'
        rw [root_pow,dvd_neg] at h
        exact h
      have h := map_dvd (AdjoinRoot.mk (poly p e)) (X_dvd_sub_C (p := q))
      rw [map_sub,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at h
      exact Ideal.mem_span_singleton.mpr ((dvd_sub_left hc).mp h)
  · rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    exact AdjoinRoot.lift_root _

section Domain
variable [IsDomain A] [IsDiscreteValuationRing A]

include he in
theorem prime_poly (hp : Irreducible p) : Prime (poly p e) := by
  have prime : Prime p := irreducible_iff_prime.mp hp
  have hP := (Ideal.span_singleton_prime hp.ne_zero).mpr prime
  have hm : (poly p e).Monic := monic_X_pow_add_C p he.ne'
  apply irreducible_iff_prime.mp
  refine Polynomial.IsEisensteinAt.irreducible
    (hm.isEisensteinAt_of_mem_of_notMem hP.ne_top ?_ ?_) hP hm.isPrimitive ?_
  · intro i hi
    rw [poly,natDegree_X_pow_add_C] at hi
    rw [poly,coeff_add,coeff_X_pow,ite_eq_right hi.ne,zero_add,coeff_C,Ideal.mem_span_singleton]
    split <;> simp
  · rw [poly,coeff_add,coeff_X_pow,ite_eq_right he.ne,zero_add,coeff_C_zero,
      Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    rintro ⟨a,ha⟩
    apply hp.not_isUnit
    exact isUnit_of_dvd_one ⟨a,mul_left_cancel₀ hp.ne_zero
      (by rw [mul_one,← mul_assoc,← sq]; exact ha)⟩
  · rwa [poly,natDegree_X_pow_add_C]

include he in
theorem finite_degree : Module.finrank A (Ext p e) = e := by
  have hm : (poly p e).Monic := monic_X_pow_add_C p he.ne'
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' hm).basis]
  simp [AdjoinRoot.powerBasis',poly]

include he in
theorem base_injective : Function.Injective (algebraMap A (Ext p e)) :=
  AdjoinRoot.of.injective_of_degree_ne_zero
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp
      (show 0 < (poly p e).natDegree by rwa [poly,natDegree_X_pow_add_C])))

include he in
omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem complete [IsAdicComplete (Ideal.span {p}) A] :
    IsAdicComplete (Ideal.span {π p e}) (Ext p e) := by
  have hm : (poly p e).Monic := monic_X_pow_add_C p he.ne'
  have hc : IsAdicComplete (Ideal.span {π p e} ^ e) (Ext p e) := by
    rw [Ideal.span_singleton_pow,root_pow,Ideal.span_singleton_neg,
      ← Set.image_singleton, ← Ideal.map_span, IsAdicComplete.map_algebraMap_iff]
    exact complete_basis (AdjoinRoot.powerBasis' hm).basis _
  exact complete_of_pow _ he

include he hker in
theorem dvr [IsAdicComplete (Ideal.span {p}) A] (hp : Irreducible p)
    (hf : Function.Surjective f) :
    let : IsDomain (Ext p e) := AdjoinRoot.isDomain_of_prime (prime_poly he hp)
    ∃ (_ : IsLocalRing (Ext p e)) (_ : IsDiscreteValuationRing (Ext p e)),
      maximalIdeal (Ext p e) = Ideal.span {π p e} ∧
      IsAdicComplete (maximalIdeal (Ext p e)) (Ext p e) ∧
      Nonempty (ResidueField (Ext p e) ≃+* k) := by
  let : IsDomain (Ext p e) := AdjoinRoot.isDomain_of_prime (prime_poly he hp)
  let J : Ideal (Ext p e) := Ideal.span {π p e}
  have hJ : J.IsMaximal := by
    unfold J
    rw [← reduction_ker he f hker]
    exact RingHom.ker_isMaximal_of_surjective _ (reduction_surjective he f hker hf)
  have hc : IsAdicComplete J (Ext p e) := complete he
  have hl := isLocalRing_of_isAdicComplete_maximal J
  have eq : maximalIdeal (Ext p e) = J := (eq_maximalIdeal hJ).symm
  have hm : (poly p e).Monic := monic_X_pow_add_C p he.ne'
  have : Module.Finite A (Ext p e) := Module.Finite.of_basis (AdjoinRoot.powerBasis' hm).basis
  have := IsNoetherianRing.of_finite A (Ext p e)
  have ne : ¬IsField (Ext p e) := by
    rw [isField_iff_maximalIdeal_eq,eq,show J = Ideal.span {π p e} from rfl,Ideal.span_singleton_eq_bot]
    intro hz
    have h := root_pow p e
    rw [hz,zero_pow he.ne',eq_neg_iff_add_eq_zero,zero_add] at h
    exact hp.ne_zero (base_injective he (h.trans (map_zero _).symm))
  have hd : IsDiscreteValuationRing (Ext p e) :=
    ((IsDiscreteValuationRing.TFAE _ ne).out 5 1).mp (by
      rw [eq]
      exact ⟨π p e,rfl⟩)
  refine ⟨hl,hd,eq,by rw [eq]; exact hc,?_⟩
  change Nonempty ((Ext p e ⧸ maximalIdeal (Ext p e)) ≃+* k)
  rw [eq,show J = Ideal.span {π p e} from rfl,← reduction_ker he f hker]
  exact ⟨RingHom.quotientKerEquivOfSurjective (reduction_surjective he f hker hf)⟩

end Domain
end Mathieu.LocalTails.Central.RamifiedBase
