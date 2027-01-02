import M23.Wewers.CentralModel

/-! Explicit normalization of the reduced central function field.
Write z for the parameter on the source and a = z^23. Frobenius exchanges
the two labels in each pair of locations. Thus Y on the source uses the
unflipped location, whereas Y^23 uses the flipped one in the equation
over k(a). The simple zero at a = 1 rules out descent of Y to k(a). -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial
open scoped IntermediateField

variable {k : Type} [Field k]

/-- The relative Frobenius on the coordinate alone, fixing all constants. -/
theorem central_parameter (k : Type) [Field k] :
    ∃ σ : RatFunc k →ₐ[k] RatFunc k, σ RatFunc.X = RatFunc.X^23 := by
  let a := (RatFunc.X : RatFunc k)^23
  have ht : Transcendental k a := RatFunc.transcendental_X.pow (by decide)
  let φ : k[X] →ₐ[k] RatFunc k := aeval a
  have hin : Function.Injective φ := transcendental_iff_injective.mp ht
  let h := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ hin
  refine ⟨RatFunc.liftAlgHom φ h, ?_⟩
  rw [← RatFunc.algebraMap_X]
  have e := RatFunc.liftAlgHom_apply_div φ h X 1
  rw [map_one,map_one,div_one,div_one] at e
  rw [e,show φ X = a from aeval_X a]
  unfold a
  rw [RatFunc.algebraMap_X]

/-- Explicit rational coordinate Y on the central source. -/
def reducedY (ζ : k) (j : Position) : RatFunc k :=
  ratio (11-jump j) 2 (location ζ j)

theorem reduced_degree (k : Type) [Field k] (n : ℕ) :
    Module.finrank k⟮(RatFunc.X : RatFunc k)^n⟯ (RatFunc k) = n := by
  rw [RatFunc.finrank_eq_max_natDegree, ← RatFunc.algebraMap_X, ← map_pow,
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_X_pow, natDegree_one,
    max_eq_left (Nat.zero_le n)]

variable [CharP k 23] {ζ : k}

theorem reducedY_equation (hz : IsPrimitiveRoot ζ 12) (j : Position) :
    reducedY ζ j ^ 23 =
      value (11-jump j) (RatFunc.C 2) (RatFunc.C (location ζ (flip j))) (RatFunc.X^23) := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hf : frobenius (RatFunc k) 23 (RatFunc.C (location ζ j)) =
      RatFunc.C (location ζ (flip j)) := by
    rw [frobenius_def,← map_pow,(location_signature hz j).2.2]
  rw [reducedY,ratio_eq_value,← frobenius_def]
  simp only [value,term,map_prod,map_pow,map_div₀,map_sub,map_mul,hf,map_ofNat,
    frobenius_def 23 (RatFunc.X : RatFunc k)]

private theorem reducedY_pullback (hz : IsPrimitiveRoot ζ 12) (j : Position)
    (σ : RatFunc k →ₐ[k] RatFunc k) (hs : σ RatFunc.X = RatFunc.X^23) :
    reducedY ζ j ^ 23 = σ (ratio (11-jump j) 2 (location ζ (flip j))) := by
  have hc (u : k) : σ (RatFunc.C u) = RatFunc.C u := σ.commutes u
  rw [reducedY_equation hz j,ratio_eq_value]
  simp only [value,term,map_prod,map_pow,map_div₀,map_sub,map_mul,hs,hc]

theorem reducedY_not_mem (hz : IsPrimitiveRoot ζ 12) (j : Position) :
    reducedY ζ j ∉ k⟮(RatFunc.X : RatFunc k)^23⟯ := by
  obtain ⟨σ,hs⟩ := central_parameter k
  have he : k⟮(RatFunc.X : RatFunc k)^23⟯ ≤ σ.fieldRange :=
    IntermediateField.adjoin_simple_le_iff.mpr (AlgHom.mem_fieldRange.mpr ⟨_,hs⟩)
  intro hy
  obtain ⟨u,hu⟩ := AlgHom.mem_fieldRange.mp (he hy)
  apply ratio_not_power (11-jump j) primitive_two
    (show location ζ (flip j)^11 ≠ 1 by rw [second_mark hz j]; exact (location_signature hz j).1) u
  apply σ.injective
  change σ (u^23) = σ (ratio (11-jump j) 2 (location ζ (flip j)))
  rw [map_pow,hu,reducedY_pullback hz j σ hs]

theorem reducedY_generates (hz : IsPrimitiveRoot ζ 12) (j : Position) :
    IntermediateField.adjoin k {(RatFunc.X : RatFunc k)^23, reducedY ζ j} = ⊤ := by
  let F := k⟮(RatFunc.X : RatFunc k)^23⟯
  let E := IntermediateField.adjoin k {(RatFunc.X : RatFunc k)^23, reducedY ζ j}
  have h : F ≤ E :=
    IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.subset_adjoin k _ (by simp))
  have : IsSimpleOrder (IntermediateField F (RatFunc k)) :=
    IntermediateField.isSimpleOrder_of_finrank_prime F _ (by
      unfold F
      rw [reduced_degree k 23]
      decide)
  rcases IsSimpleOrder.eq_bot_or_eq_top (IntermediateField.extendScalars h) with he|he
  · have hy : reducedY ζ j ∈ IntermediateField.extendScalars h :=
      IntermediateField.subset_adjoin k _ (by simp)
    rw [he,IntermediateField.mem_bot] at hy
    obtain ⟨y,hy⟩ := hy
    exact (reducedY_not_mem hz j (hy ▸ y.property)).elim
  · apply top_unique
    intro x _
    exact (IntermediateField.mem_extendScalars h).mp (by rw [he]; trivial)

/-- Isomorphism of the reduced central function field with k(z). Its
values on a, Y and t record the full map to the base. -/
theorem reduced_central_map (hz : IsPrimitiveRoot ζ 12) (j : Position) :
    ∃ e : Cover 2 ζ j ≃ₐ[k] RatFunc k,
      e (AdjoinRoot.of (equation 2 ζ j) RatFunc.X) = RatFunc.X^23 ∧
      e (AdjoinRoot.root (equation 2 ζ j)) = reducedY ζ j ∧
      e (AdjoinRoot.of (equation 2 ζ j) (RatFunc.X^11)) = RatFunc.X^253 ∧
      Module.finrank k⟮(RatFunc.X : RatFunc k)^253⟯ (RatFunc k) = 253 := by
  obtain ⟨σ,hs⟩ := central_parameter k
  let p := equation 2 ζ j
  have : Fact (Irreducible p) := ⟨equation_irreducible primitive_two hz j⟩
  have h : eval₂ σ.toRingHom (reducedY ζ j) p = 0 := by
    unfold p equation
    rw [eval₂_sub,eval₂_X_pow,eval₂_C,sub_eq_zero]
    exact reducedY_pullback hz j σ hs
  let f : Cover 2 ζ j →ₐ[k] RatFunc k := AdjoinRoot.liftAlgHom p σ (reducedY ζ j) h
  have ha : f (AdjoinRoot.of p RatFunc.X) = RatFunc.X^23 :=
    (AdjoinRoot.liftAlgHom_of _ σ _ h _).trans hs
  have hy : f (AdjoinRoot.root p) = reducedY ζ j := AdjoinRoot.liftAlgHom_root _ σ _ h
  have hf : ⊤ ≤ f.fieldRange := by
    rw [← reducedY_generates hz j,IntermediateField.adjoin_le_iff]
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|hx
    · exact AlgHom.mem_fieldRange.mpr ⟨_,ha⟩
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact AlgHom.mem_fieldRange.mpr ⟨_,hy⟩
  have hb : Function.Bijective f :=
    ⟨f.injective,fun x ↦ AlgHom.mem_fieldRange.mp (hf (show x ∈ ⊤ from trivial))⟩
  refine ⟨AlgEquiv.ofBijective f hb,ha,hy,?_,reduced_degree k 253⟩
  change f (AdjoinRoot.of p (RatFunc.X^11)) = RatFunc.X^253
  rw [map_pow,map_pow,ha,← pow_mul]

end Mathieu.LocalTails.Central
