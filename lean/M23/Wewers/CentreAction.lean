import M23.Wewers.PolynomialAction
import M23.MomentRecurrence

/-!
Transfer the formal moment test to the genuine polynomial splitting
field. The Galois action is used only on the image of that field.
A generic automorphism need not act continuously on the power series.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial Series M23.Kit

section Formal
variable {K : Type} [Field K]
local notation "A" => PowerSeries K
local notation "L" => FractionRing (PowerSeries K)
local notation "F" => RatFunc K
local notation "φ" => algebraMap (PowerSeries K) (FractionRing (PowerSeries K))

private theorem translate (t : K) :
    ∃ ψ : F →+* L, ψ RatFunc.X = φ (param (X + C t)) ∧
      ψ.comp (algebraMap K F) = (φ).comp (param.comp C) ∧
      ∀ p : K[X], ∃ q : F, ψ q = φ (param p) := by
  let e := taylorEquiv t
  let f : K[X] →+* L := (φ).comp (param.comp e.toRingEquiv.toRingHom)
  have hi : Function.Injective f := (IsFractionRing.injective A L).comp
    ((Polynomial.coe_injective K).comp e.injective)
  let ψ : F →+* L := IsFractionRing.lift hi
  have h (p : K[X]) : ψ (algebraMap K[X] F p) = φ (param (taylor t p)) :=
    IsFractionRing.lift_algebraMap hi _
  refine ⟨ψ,?_,?_,?_⟩
  · rw [← RatFunc.algebraMap_X,h,taylor_X]
  · apply RingHom.ext
    intro a
    rw [RingHom.comp_apply,RatFunc.algebraMap_eq_C,← RatFunc.algebraMap_C,h,taylor_C]
    rfl
  · intro p
    obtain ⟨q,hq⟩ := e.surjective p
    refine ⟨algebraMap K[X] F q,?_⟩
    rw [h,show taylor t q = p from hq]

/-- A full set of distinct roots in L labels the abstract splitting
field without a choice of automorphism extending beyond the roots. -/
private theorem roots_equiv {Uf Ul : Type} [Field Uf] [Field Ul] [Algebra Uf Ul]
    (f : Uf[X]) (d : f.natDegree = 23) (r : Fin 23 → Ul) (hi : Function.Injective r)
    (hr : ∀ j, aeval (r j) f = 0) :
    ∃ (ι : f.SplittingField →ₐ[Uf] Ul) (e : f.rootSet f.SplittingField ≃ Fin 23),
      ∀ s, ι s.val = r (e s) := by
  classical
  have hn : f ≠ 0 := by intro h; rw [h,natDegree_zero] at d; contradiction
  let q := f.map (algebraMap Uf Ul)
  have dq : q.natDegree = 23 := (natDegree_map _).trans d
  have hnq : q ≠ 0 := Polynomial.map_ne_zero hn
  let U := Finset.univ.image r
  have hu : U.card = 23 := (Finset.card_image_of_injective _ hi).trans (by simp)
  have hsub : U ⊆ q.roots.toFinset := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hnq,IsRoot.def,eval_map_algebraMap,hr]
  have le := Finset.card_le_card hsub
  have up := (Multiset.toFinset_card_le q.roots).trans (card_roots' q)
  have spl : q.Splits := splits_iff_card_roots.mpr
    (le_antisymm (card_roots' q) ((dq.trans hu.symm).le.trans (le.trans (Multiset.toFinset_card_le _))))
  have eq := Finset.eq_of_subset_of_card_le hsub (by omega)
  let ι : f.SplittingField →ₐ[Uf] Ul := SplittingField.lift f spl
  have im := (SplittingField.splits f).image_rootSet ι
  have iff (x : Ul) : x ∈ f.rootSet Ul ↔ ∃ j, r j = x := by
    rw [mem_rootSet_of_ne hn,← eval_map_algebraMap,← IsRoot.def,← mem_roots hnq,
      ← Multiset.mem_toFinset,← eq, Finset.mem_image]
    simp
  have has (s : f.rootSet f.SplittingField) : ∃ j, r j = ι s.val :=
    (iff _).mp (im ▸ (Set.mem_image_of_mem ι s.property))
  choose e he using has
  have hbij : Function.Bijective e := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact ι.injective ((he x).symm.trans ((congrArg r h).trans (he y)))
    · intro j
      have hx := (iff _).mpr ⟨j,rfl⟩
      rw [← im] at hx
      obtain ⟨x,hx,h⟩ := hx
      exact ⟨⟨x,hx⟩,hi ((he _).trans h)⟩
  exact ⟨ι, Equiv.ofBijective e hbij,fun s => (he s).symm⟩

private theorem transport {E : Type} [Field E]
    (ι : E →+* L) (σ : E ≃+* E) (q : P23) (r : Fin 23 → A)
    (hc : ∀ a : K[X], ∃ b, ι b = φ (param a) ∧ σ b = b)
    (hr : ∀ j, ∃ z, ι z = φ (r j) ∧ ι (σ z) = φ (r (q j)))
    {n : ℕ} {B : Tuple5 → A} (h : Bound param r n B) (v : Tuple5) :
    ∃ z, ι z = φ (B v) ∧ ι (σ z) = φ (B (q ∘ v)) := by
  induction h with
  | term a d _ =>
    obtain ⟨b,hb,hσ⟩ := hc a
    choose z hz hz' using hr
    refine ⟨b * word z d v,?_,?_⟩
    · simp only [word,map_mul,map_prod,map_pow,hb,hz]
    · simp only [word,map_mul,map_prod,map_pow,hσ,hb,hz',Function.comp_apply]
  | add _ _ h g =>
    obtain ⟨x,hx,hx'⟩ := h
    obtain ⟨y,hy,hy'⟩ := g
    exact ⟨x+y,by rw [map_add,hx,hy,Pi.add_apply,map_add],
      by rw [map_add,map_add,hx',hy',Pi.add_apply,map_add]⟩

/-- Transport the five-set relation using the particular Hensel
labelling that passed the moment test. -/
theorem pass_preserves (S : Centre K) (t₀ : K) (ht : S.t = X + C t₀)
    (pass : Pass S.lift) (f : F[X])
    (hf : f = S.P.map (algebraMap K F) - C RatFunc.X) :
    ∃ e : f.rootSet f.SplittingField ≃ Fin 23, ∀ σ : f.Gal,
      respectsFive (e.permCongr (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField) σ)) := by
  obtain ⟨ψ,hX,hC,hp⟩ := translate t₀
  let : Algebra F L := ψ.toAlgebra
  have d : f.natDegree = 23 := by rw [hf,natDegree_sub_C,S.mon.natDegree_map,S.deg]
  let r (j : Fin 23) := φ (S.lift j)
  have hφ := IsFractionRing.injective A L
  have hi : Function.Injective r := by
    intro j l e
    have h := congrArg PowerSeries.constantCoeff (hφ e)
    rw [(S.spec j).2.1,(S.spec l).2.1] at h
    exact S.sep h
  have hr (j : Fin 23) : aeval (r j) f = 0 := by
    rw [hf,aeval_def,eval₂_sub,eval₂_C,eval₂_map]
    change S.P.eval₂ (ψ.comp (algebraMap K F)) (φ (S.lift j)) - ψ RatFunc.X = 0
    rw [hX,hC,← hom_eval₂,(S.spec j).1,ht,sub_self]
  obtain ⟨ι,e,he⟩ := roots_equiv f d r hi hr
  refine ⟨e,fun σ => ?_⟩
  let q := e.permCongr (MulAction.toPermHom f.Gal (f.rootSet f.SplittingField) σ)
  have hc (a : K[X]) : ∃ b, ι b = φ (param a) ∧ σ b = b := by
    obtain ⟨z,hz⟩ := hp a
    exact ⟨algebraMap F _ z,(ι.commutes z).trans hz,σ.commutes z⟩
  have hs (j : Fin 23) : ∃ z, ι z = φ (S.lift j) ∧ ι (σ z) = φ (S.lift (q j)) := by
    refine ⟨(e.symm j).val,?_,?_⟩
    · rw [he,e.apply_symm_apply]
    · exact he (σ • e.symm j)
  let T := S.data pass
  apply T.interpolation.preservesFive
  intro v hv hn
  obtain ⟨z,hz,hσ⟩ := transport ι.toRingHom σ.toRingEquiv q S.lift hc hs
    (B := T.B) T.numerator v
  change T.B (q ∘ v) = 0 at hn
  have ee : z = 0 := by
    rw [hn,map_zero] at hσ
    exact σ.injective ((ι.injective (hσ.trans (map_zero ι).symm)).trans (map_zero σ).symm)
  rw [ee,map_zero] at hz
  exact hv (hφ (hz.symm.trans (map_zero φ).symm))

theorem centre_preserves (i : Tail) (S : Centre K) (hp : S.P = i.prodQ K) (t₀ : K)
    (ht : S.t = X + C t₀) (pass : Pass S.lift) :
    ∃ e : i.PolySheets K ≃ Fin 23, ∀ σ, respectsFive (i.polyPermutation K e σ) :=
  pass_preserves S t₀ ht pass (i.polynomial K) (by rw [hp]; rfl)

end Formal
end Mathieu.LocalTails.Tail
