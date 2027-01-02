import M23.Wewers.InfinityDensity
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! The completion of the valuation ring of the original field is
the full formal power series ring in the chosen local parameter. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Infinity
open PowerSeries IsLocalRing AdicCompletion

section Limits
variable {R S : Type} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S)

private theorem completionMap (e : ∀ n : ℕ, (R ⧸ I ^ n) ≃+* (S ⧸ J ^ n))
    (h : ∀ {m n : ℕ} (hm : m ≤ n) (x : R ⧸ I^n),
      Ideal.Quotient.factorPow J hm (e n x) = e m (Ideal.Quotient.factorPow I hm x)) :
    ∃ f : AdicCompletion I R →+* AdicCompletion J S,
      ∀ (n : ℕ) x, evalₐ J n (f x) = e n (evalₐ I n x) := by
  let f (n : ℕ) := (e n).toRingHom.comp (evalₐ I n).toRingHom
  have hd : ∀ {m n : ℕ} (hm : m ≤ n),
      (Ideal.Quotient.factorPow J hm).comp (f n) = f m := by
    intro m n hm
    ext x
    change Ideal.Quotient.factorPow J hm (e n (evalₐ I n x)) = e m (evalₐ I m x)
    rw [h]
    congr 1
    obtain ⟨a,rfl⟩ := mk_surjective I R x
    rw [evalₐ_mk,evalₐ_mk]
    exact AdicCompletion.Ideal.mk_eq_mk I hm a
  exact ⟨liftRingHom J f hd,evalₐ_liftRingHom J f hd⟩

private theorem completionEquiv [IsAdicComplete J S] (f : R →+* S)
    (hc : ∀ n : ℕ, I^n = (J^n).comap f)
    (hd : ∀ (y : S) (n : ℕ), ∃ x, y - f x ∈ J^n) :
    ∃ e : AdicCompletion I R ≃+* S, ∀ x, e (of I R x) = f x := by
  have hb (n : ℕ) : Function.Bijective (Ideal.quotientMap (J^n) f (hc n).le) := by
    refine ⟨Ideal.quotientMap_injective' (hc n).ge,?_⟩
    intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x,hx⟩ := hd z n
    exact ⟨Ideal.Quotient.mk _ x,(Ideal.Quotient.eq.mpr hx).symm⟩
  let e (n : ℕ) := RingEquiv.ofBijective _ (hb n)
  have he : ∀ {m n : ℕ} (hm : m ≤ n) (x : R ⧸ I^n),
      Ideal.Quotient.factorPow J hm (e n x) = e m (Ideal.Quotient.factorPow I hm x) := by
    intro m n hm x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  obtain ⟨g,hg⟩ := completionMap I J e he
  obtain ⟨j,hj⟩ := completionMap J I (fun n => (e n).symm) (by
    intro m n hm x
    apply (e m).injective
    rw [← he,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply])
  have hgj : g.comp j = RingHom.id _ := by
    apply RingHom.ext
    intro x
    apply ext_evalₐ
    intro n
    rw [RingHom.comp_apply,hg,hj,RingEquiv.apply_symm_apply,RingHom.id_apply]
  have hjg : j.comp g = RingHom.id _ := by
    apply RingHom.ext
    intro x
    apply ext_evalₐ
    intro n
    rw [RingHom.comp_apply,hj,hg,RingEquiv.symm_apply_apply,RingHom.id_apply]
  refine ⟨(RingEquiv.ofRingHom g j hgj hjg).trans (ofAlgEquiv J).symm.toRingEquiv,?_⟩
  intro x
  change (ofAlgEquiv J).symm (g (of I R x)) = f x
  apply (ofAlgEquiv J).injective
  rw [AlgEquiv.apply_symm_apply,ofAlgEquiv_apply]
  apply ext_evalₐ
  intro n
  rw [hg,evalₐ_of,evalₐ_of]
  rfl

end Limits

variable {k E : Type} [Field k] [Field E] (v : E →+* Fr k)

/-- The identification of the completed local ring extends the given
Laurent expansion on every integral element. -/
theorem completion (hu : Uniform v) (hc : ∀ a : k, ∃ x : E, v x = inc k (C a)) :
    ∃ e : AdicCompletion (maximalIdeal (valuationSubring v)) (valuationSubring v) ≃+*
      PowerSeries k, ∀ x, e (of _ _ x) = localSeries v x := by
  apply completionEquiv _ (Ideal.span {X}) (localSeries v)
  · intro n
    ext x
    rw [mem_maximalIdeal_pow_iff v hu,Ideal.mem_comap,Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
  · intro y n
    obtain ⟨x,hx⟩ := dense v hu hc y n
    exact ⟨x,by rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton]⟩

end Mathieu.LocalTails.Infinity
