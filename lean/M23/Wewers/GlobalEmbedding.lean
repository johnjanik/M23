import M23.Wewers.GlobalBase

/-! Embed the single generic Kummer field, retaining the marked
coordinate (or its reciprocal) and the constant factor on Y. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Central IntegralNode Polynomial
open scoped IntermediateField

variable {R K L : Type} [CommRing R] [IsDomain R] [Field K] [Field L]

theorem lift_generic (σ : K →+* L) (η ζ : K) (j : Position) (w y : L)
    (hw : let := σ.toAlgebra; Transcendental K w)
    (hy : y^23 = value (11-jump j) (σ η) (location (σ ζ) (flip j)) w) :
    let P := equation η ζ j
    ∃ ι : Cover η ζ j →+* L,
      (∀ r, ι (AdjoinRoot.of P (RatFunc.C r)) = σ r) ∧
      ι (AdjoinRoot.of P RatFunc.X) = w ∧ ι (AdjoinRoot.root P) = y := by
  let := σ.toAlgebra
  let τ := (K⟮w⟯).val.comp (RatFunc.algEquivOfTranscendental w hw).toAlgHom
  have tc (k : K) : τ.toRingHom (RatFunc.C k) = σ k := τ.commutes k
  have tx : τ.toRingHom RatFunc.X = w := RatFunc.algEquivOfTranscendental_X w hw
  have root : eval₂ τ.toRingHom y (equation η ζ j) = 0 := by
    rw [equation,eval₂_sub,eval₂_X_pow,eval₂_C,sub_eq_zero,ratio_eq_value,hy]
    simp only [value,term,location,map_prod,map_pow,map_div₀,map_sub,map_mul,tx,tc]
  refine ⟨AdjoinRoot.lift _ _ root,fun r => ?_,?_,AdjoinRoot.lift_root root⟩
  · rw [AdjoinRoot.lift_of,tc]
  · rw [AdjoinRoot.lift_of,tx]

variable [Algebra R K] [IsFractionRing R K]

theorem axis (d : R) (hd : d ≠ 0) (φ : Chart d →+* L) (hi : Function.Injective φ)
    (σ : K →+* L) (hc : ∀ r, φ (algebraMap R _ r) = σ (algebraMap R K r))
    (x : L) (hu : φ (u d) = x^11) (rev : Bool) :
    let := σ.toAlgebra
    Transcendental K (oriented rev x) := by
  let := σ.toAlgebra
  let := (σ.comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have tr := transcendental_axis d φ hi hd hc
  rw [hu] at tr
  intro _ h
  apply tr
  apply (IsFractionRing.isAlgebraic_iff R K L).mpr
  apply IsAlgebraic.pow
  cases rev
  · exact h
  · change IsAlgebraic K x⁻¹ at h
    simpa using h.inv

omit [IsFractionRing R K] [IsDomain R] in
theorem square (d : R) (rev : Bool) (φ : Chart d →+* L)
    (σ : K →+* L) (hc : ∀ r, φ (algebraMap R _ r) = σ (algebraMap R K r))
    (x : L) (hu : φ (u d) = x^11) (hn : x ≠ 0)
    {η ζ : K} {j : Position} (ι : Cover η ζ j →+* L)
    (hC : ∀ r, ι (AdjoinRoot.of (equation η ζ j) (RatFunc.C r)) = σ r)
    (hX : ι (AdjoinRoot.of (equation η ζ j) RatFunc.X) = oriented rev x) :
    ∀ a, ι (algebraMap (quotientBase K) (Cover η ζ j) (chartBase K d rev a)) = φ a := by
  let f := ι.comp ((algebraMap (quotientBase K) (Cover η ζ j)).comp (chartBase K d rev))
  have eq : f = φ := by
    apply point_unique
    · intro r
      simp only [f,RingHom.comp_apply,hc]
      rw [chartBase_C (K := K) d rev r]
      exact hC _
    · simp only [f,RingHom.comp_apply,hu]
      rw [chartBase_u (K := K) d rev]
      have e : ι (algebraMap (quotientBase K) (Central.Cover η ζ j) (baseX K)) =
          (oriented rev x)^11 := by
        change ι (AdjoinRoot.of (equation η ζ j) (RatFunc.X ^ 11)) = _
        rw [map_pow,map_pow,hX]
      cases rev
      · exact e
      · let p := ι.comp (algebraMap (quotientBase K) (Central.Cover η ζ j))
        change p ((baseX K)⁻¹) = _
        rw [map_inv₀,RingHom.comp_apply,e];simp [oriented]
    · rw [hu];exact pow_ne_zero _ hn
  exact DFunLike.congr_fun eq

end Mathieu.LocalTails.Global
