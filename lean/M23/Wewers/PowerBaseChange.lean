import M23.Wewers.PolynomialRecognition
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
Pass from f(X) - t to f(X) - T^n. The splitting field after base
change contains the old splitting field. Its Galois action restricts on
the labelled sheets. Since n is at most three, the factor 5 in the
order of M23 survives. Transitivity then suffices for recognition.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial M23.Kit
open scoped IntermediateField

def mapDegree {F E : Type} [Field F] [Field E] (f : F →+* E) : ℕ :=
  letI := f.toAlgebra
  Module.finrank F E

theorem mapDegree_comp {F A E : Type} [Field F] [Field A] [Field E] [Algebra A E]
    (e : F ≃+* A) :
    mapDegree ((algebraMap A E).comp e.toRingHom) = Module.finrank A E := by
  let := ((algebraMap A E).comp e.toRingHom).toAlgebra
  exact Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl E) rfl

private theorem transport_aux {F E L : Type} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    (p : F[X]) (q : E[X]) (hq : q = p.map (algebraMap F E))
    (h : (q.map (algebraMap E L)).Splits) :
    Module.finrank F p.SplittingField ∣ Module.finrank F E * Module.finrank E L ∧
    ∃ b : q.rootSet L ≃ p.rootSet p.SplittingField,
      ∀ τ : L ≃ₐ[E] L, ∃ σ : p.Gal, ∀ x y : q.rootSet L,
        τ x.val = y.val → b y = σ • b x := by
  have spl : Fact ((p.map (algebraMap F L)).Splits) := by
    constructor
    rw [IsScalarTower.algebraMap_eq F E L, ← Polynomial.map_map, ← hq]
    exact h
  constructor
  · rw [Module.finrank_mul_finrank F E L]
    exact ⟨_,(Module.finrank_mul_finrank F p.SplittingField L).symm⟩
  · have es : q.rootSet L = p.rootSet L := by rw [hq,rootSet_map]
    let g := Gal.rootsEquivRootsAux p L
    let h : q.rootSet L ≃ p.rootSet L := Equiv.subtypeEquivRight fun x => by rw [es]
    refine ⟨h.trans g.symm,fun τ => ?_⟩
    let ρ := τ.restrictScalars F
    refine ⟨Gal.restrict p L ρ,fun x y he => ?_⟩
    change g.symm (h y) = Gal.restrict p L ρ • g.symm (h x)
    apply g.injective
    rw [g.apply_symm_apply]
    apply Subtype.ext
    exact he.symm.trans (Gal.restrict_smul (p := p) ρ (h x)).symm

theorem map_transport {F E : Type} [Field F] [Field E] (p : F[X]) (q : E[X])
    (f : F →+* E) (hq : q = p.map f) (hp : p.Separable) (m : ℕ)
    (hm : mapDegree f = m) :
    Nat.card p.Gal ∣ m * Nat.card q.Gal ∧
    ∃ b : q.rootSet q.SplittingField ≃ p.rootSet p.SplittingField,
      ∀ τ : q.Gal, ∃ σ : p.Gal, ∀ x, b (τ • x) = σ • b x := by
  let instFE := f.toAlgebra
  change Module.finrank F E = m at hm
  let instFL : Algebra F q.SplittingField :=
    Algebra.compHom q.SplittingField (algebraMap F E)
  have tower := IsScalarTower.of_algebraMap_eq' (R := F) (S := E) (A := q.SplittingField) rfl
  obtain ⟨hd,b,hb⟩ := transport_aux (L := q.SplittingField) p q hq (SplittingField.splits q)
  refine ⟨?_,b,fun τ => ?_⟩
  · have sep : q.Separable := hq.symm ▸ hp.map
    rw [Gal.card_of_separable hp, Gal.card_of_separable sep, ← hm]
    exact hd
  · obtain ⟨σ,hσ⟩ := hb τ
    exact ⟨σ,fun x => hσ x (τ • x) rfl⟩

variable (i : Tail) (K : Type) [Field K]

theorem power_map :
    ∃ f : RatFunc K →+* RatFunc K, i.eliminant K = (i.polynomial K).map f ∧
      mapDegree f = i.n := by
  let x : RatFunc K := RatFunc.X ^ i.n
  have hx : Transcendental K x := RatFunc.transcendental_X.pow (i.monic_degree K).2.2.1
  let e := RatFunc.algEquivOfTranscendental x hx
  let A := K⟮x⟯
  let f := A.val.comp e.toAlgHom
  refine ⟨f.toRingHom,?_,?_⟩
  · have hf : f.toRingHom RatFunc.X = x := RatFunc.algEquivOfTranscendental_X x hx
    rw [polynomial,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_map,hf]
    rw [show f.toRingHom.comp (algebraMap K (RatFunc K)) = algebraMap K (RatFunc K)
      from f.comp_algebraMap]
    rfl
  · have deg : Module.finrank A (RatFunc K) = i.n := by
      unfold A x
      rw [RatFunc.finrank_eq_max_natDegree, ← RatFunc.algebraMap_X, ← _root_.map_pow,
        RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_X_pow, natDegree_one,
        max_eq_left (Nat.zero_le _)]
    have hh := mapDegree_comp (E := RatFunc K) e.toRingEquiv
    exact hh.trans deg

theorem poly_group_order (h : i.Recognized K) : Nat.card (i.polynomial K).Gal = 10200960 := by
  obtain ⟨e,he⟩ := h
  have E := (MonoidHom.ofInjective (i.polyPermutation_injective K e)).trans
    (MulEquiv.subgroupCongr he)
  exact (Nat.card_congr E.toEquiv).trans card_M23

variable [CharP K 23]

/-- A fifth-order element survives the small change of parameter. -/
theorem power_order (h : i.Recognized K) : ∃ τ : (i.eliminant K).Gal, orderOf τ = 5 := by
  obtain ⟨f,hq,hm⟩ := i.power_map K
  have hd := (map_transport _ _ f hq (i.polySeparable K) _ hm).1
  rw [i.poly_group_order K h] at hd
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply exists_prime_orderOf_dvd_card
  rw [← Nat.card_eq_fintype_card]
  have h5 := dvd_trans (show 5 ∣ 10200960 by decide) hd
  exact ((show Nat.Prime 5 by decide).dvd_mul.mp h5).resolve_left (by cases i <;> decide)

/-- Transfer the relation independently of either group identification.
All 23 roots use the same bijection, for every Galois automorphism. -/
theorem power_preserves
    (pres : ∃ e : i.PolySheets K ≃ Fin 23, ∀ σ, respectsFive (i.polyPermutation K e σ)) :
    ∃ e : i.Sheets K ≃ Fin 23, ∀ τ, respectsFive (i.permutation K e τ) := by
  obtain ⟨e,he⟩ := pres
  obtain ⟨f,hq,hm⟩ := i.power_map K
  obtain ⟨b,hb⟩ := (map_transport _ _ f hq (i.polySeparable K) _ hm).2
  let E := b.trans e
  refine ⟨E,fun τ => ?_⟩
  obtain ⟨σ,hσ⟩ := hb τ
  have eq : i.polyPermutation K e σ = i.permutation K E τ := by
    apply Equiv.ext
    intro x
    obtain ⟨s,rfl⟩ := E.surjective x
    rw [i.permutation_apply]
    change i.polyPermutation K e σ (e (b s)) = e (b (τ • s))
    rw [i.polyPermutation_apply,hσ]
  exact eq ▸ he σ

end Mathieu.LocalTails.Tail
