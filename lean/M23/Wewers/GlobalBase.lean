import M23.Wewers.GlobalChart
import M23.Wewers.CentralModel

/-! The two target charts live in a single rational field. On the new
side the first coordinate is the reciprocal of the primitive one. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Central IntegralNode
variable {R K B L : Type} [CommRing R] [IsDomain R] [Field K] [Field B] [Field L]

def oriented (rev : Bool) (x : B) := if rev then x⁻¹ else x

theorem oriented_twice (rev : Bool) (x : B) : oriented rev (oriented rev x) = x := by
  cases rev <;> simp [oriented]

def baseX (K : Type) [Field K] : quotientBase K :=
  ⟨RatFunc.X^11,IntermediateField.subset_adjoin K _ (Set.mem_singleton _)⟩

theorem baseX_ne (K : Type) [Field K] (rev : Bool) : oriented rev (baseX K) ≠ 0 := by
  have h : baseX K ≠ 0 := fun e =>
    pow_ne_zero 11 RatFunc.X_ne_zero (congrArg Subtype.val e)
  cases rev <;> simp [oriented,h]

omit [IsDomain R] in
theorem baseX_generate [Algebra R K] [IsFractionRing R K]
    (M : Subfield (quotientBase K))
    (hc : ∀ r : R, algebraMap K (quotientBase K) (algebraMap R K r) ∈ M)
    (ht : baseX K ∈ M) : M = ⊤ := by
  apply top_unique
  rintro ⟨x,hx⟩ htop
  clear htop
  induction hx using IntermediateField.adjoin_induction K with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ht
  | algebraMap k =>
    obtain ⟨r,s,_,rfl⟩ := IsFractionRing.div_surjective R k
    change algebraMap K (quotientBase K) _ ∈ M
    rw [map_div₀];exact M.div_mem (hc _) (hc _)
  | add _ _ _ _ ha hb => exact M.add_mem ha hb
  | mul _ _ _ _ ha hb => exact M.mul_mem ha hb
  | inv _ _ ha => exact M.inv_mem ha

theorem fraction_of_generate (f : R →+* B) (hi : Function.Injective f)
    (gen : ∀ M : Subfield B, (∀ x, f x ∈ M) → M = ⊤) :
    let := f.toAlgebra
    IsFractionRing R B := by
  let := f.toAlgebra
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr hi
  let e : FractionRing R →+* B := IsFractionRing.lift hi
  have top := gen e.fieldRange (fun x => ⟨_,IsFractionRing.lift_algebraMap hi x⟩)
  apply IsFractionRing.of_field
  intro x
  obtain ⟨z,rfl⟩ := (show x ∈ e.fieldRange from top.symm ▸ Subfield.mem_top x)
  obtain ⟨u,v,_,rfl⟩ := IsFractionRing.div_surjective R z
  refine ⟨u,v,?_⟩
  rw [map_div₀]
  exact congrArg₂ (· / ·) (IsFractionRing.lift_algebraMap hi _) (IsFractionRing.lift_algebraMap hi _)

variable [Algebra R K] [IsFractionRing R K]
def pointHom (i : R →+* B) (d : R) (t : B) (ht : t ≠ 0) : Chart d →+* B :=
  let := i.toAlgebra
  (point d t (t⁻¹ * i d) (mul_inv_cancel_left₀ ht _)).toRingHom

omit [IsDomain R] in
theorem pointHom_u (i : R →+* B) (d : R) (t : B) (ht : t ≠ 0) :
    pointHom i d t ht (u d) = t := by
  let := i.toAlgebra
  exact point_u d t (t⁻¹ * i d) (mul_inv_cancel_left₀ ht _)

omit [IsDomain R] in
theorem pointHom_C (i : R →+* B) (d : R) (t : B) (ht : t ≠ 0) (r : R) :
    pointHom i d t ht (algebraMap R _ r) = i r := by
  let := i.toAlgebra
  exact (point d t (t⁻¹ * i d) (mul_inv_cancel_left₀ ht _)).commutes r

def chartBase (K : Type) [Field K] [Algebra R K] (d : R) (rev : Bool) :
    Chart d →+* quotientBase K :=
  pointHom ((algebraMap K (quotientBase K)).comp (algebraMap R K))
    d (oriented rev (baseX K)) (baseX_ne K rev)

omit [IsDomain R] [IsFractionRing R K] in
theorem chartBase_u (d : R) (rev : Bool) :
    chartBase K d rev (u d) = oriented rev (baseX K) := pointHom_u _ _ _ _

omit [IsDomain R] [IsFractionRing R K] in
theorem chartBase_C (d : R) (rev : Bool) (r : R) :
    chartBase K d rev (algebraMap R _ r) =
      algebraMap K (quotientBase K) (algebraMap R K r) := pointHom_C _ _ _ _ _

omit [IsDomain R] in
theorem chart_fraction (d : R) [IsDomain (Chart d)] (rev : Bool)
    (hi : Function.Injective (chartBase K d rev)) :
    let := (chartBase K d rev).toAlgebra
    IsFractionRing (Chart d) (quotientBase K) := by
  apply fraction_of_generate _ hi
  intro M hm
  apply baseX_generate (R := R)
  · intro r
    rw [← chartBase_C d rev];exact hm _
  · have h := hm (u d)
    rw [chartBase_u] at h
    cases rev
    · exact h
    · change (baseX K)⁻¹ ∈ M at h
      simpa using M.inv_mem h

omit [IsDomain R] in
theorem point_unique {d : R} {f g : Chart d →+* L}
    (hc : ∀ r, f (algebraMap R _ r) = g (algebraMap R _ r))
    (hu : f (u d) = g (u d)) (hn : g (u d) ≠ 0) : f = g := by
  let := (g.comp (algebraMap R (Chart d))).toAlgebra
  let a : Chart d →ₐ[R] L := { f with commutes' := hc }
  let b : Chart d →ₐ[R] L := { g with commutes' := fun _ => rfl }
  have eq : a = b := by
    refine IntegralNode.ext d (f := a) (g := b) hu ?_
    change f (v d) = g (v d)
    apply mul_left_cancel₀ hn
    conv_lhs => rw [← hu,← map_mul,uv,hc]
    rw [← map_mul,uv]
  exact congrArg AlgHom.toRingHom eq

end Mathieu.LocalTails.Global
