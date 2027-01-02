import M23.Wewers.GlobalStalk
import Mathlib.NumberTheory.RamificationInertia.Galois

/-! Every prime on the affine normalized tail above 1/T = 0 is a
translate of the chosen place. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity Polynomial
open scoped Pointwise
variable {k : Type} [Field k]

private theorem over_zero {B : Type} [CommRing B] [Algebra k[X] B] (I : Ideal B)
    [h : I.IsPrime] (he : algebraMap k[X] B X ∈ I) :
    I.LiesOver (Ideal.span {(X : k[X])}) := by
  have hm : (Ideal.span {(X : k[X])}).IsMaximal := by
    have e : RingHom.ker (evalRingHom (0 : k)) = Ideal.span {X} := by simp [ker_evalRingHom]
    rw [← e]
    exact RingHom.ker_isMaximal_of_surjective _ fun a => ⟨C a,eval_C⟩
  exact ⟨hm.eq_of_le (Ideal.comap_isPrime (algebraMap k[X] B) I).ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr he)⟩

private theorem transitive {K L : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (u : k[X] →+* K) (hu : let := u.toAlgebra; IsFractionRing k[X] K) :
    let := ((algebraMap K L).comp u).toAlgebra
    let B := integralClosure k[X] L
    ∀ (I J : Ideal B), I.IsPrime → J.IsPrime →
      algebraMap k[X] B X ∈ I → algebraMap k[X] B X ∈ J →
      ∃ σ : L ≃ₐ[K] L, ∀ x : B, x ∈ J ↔ ∃ y : B, y ∈ I ∧ y.val = σ⁻¹ x.val := by
  let := u.toAlgebra
  have : IsFractionRing k[X] K := hu
  let := ((algebraMap K L).comp u).toAlgebra
  have : IsScalarTower k[X] K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let B := integralClosure k[X] L
  have : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  let := IsIntegralClosure.MulSemiringAction k[X] K L B
  have := IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) k[X] B K L
  intro _ _ I J hI hJ hi hj
  have := over_zero I hi
  have := over_zero J hj
  obtain ⟨σ,hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Ideal.span {(X : k[X])}) I J (L ≃ₐ[K] L)
  refine ⟨σ,fun x => ?_⟩
  have he : (σ⁻¹ • (x : B)).val = σ⁻¹ x.val := by
    exact algebraMap_galRestrict_apply k[X] σ⁻¹ x
  rw [← hσ,Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact ⟨fun h => ⟨_,h,he⟩,fun ⟨y,hy,ey⟩ => (show y = σ⁻¹ • x from Subtype.ext (ey.trans he.symm)) ▸ hy⟩

variable {i : Tail} [CharP k 23] (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)
local notation "D" => Affine.disk i k

def tailAxis (i : Tail) (k : Type) [Field k] : Affine.disk i k :=
  Affine.toDisk i k ⟨RatFunc.X,Algebra.self_mem_adjoin_singleton k _⟩

omit [CharP k 23] in
theorem tailAxis_val : (tailAxis i k).val = algebraMap (RatFunc k) _ RatFunc.X⁻¹ := by
  unfold tailAxis
  rw [Affine.toDisk_val]
  exact congrArg (algebraMap _ _) (invert_X k)

theorem tailAxis_zero (b : M23) : p.tailValue F b (tailAxis i k) = 0 := by
  obtain ⟨u,hu,_⟩ := p.base_order
  have e : localSeries p.v (p.onTail F b (tailAxis i k)) = PowerSeries.X^253 * u := by
    apply inc_inj k
    rw [inc_localSeries]
    change p.v (F.symm b⁻¹ (tailAxis i k).val) = _
    rw [tailAxis_val,(F.symm b⁻¹).commutes,p.extendsBase,hu]
  change PowerSeries.constantCoeff (localSeries _ _) = 0
  rw [e];simp

theorem tailAxis_fibre (J : Ideal D) [hJ : J.IsPrime] (hj : tailAxis i k ∈ J) :
    ∃ b, J = RingHom.ker (p.tailValue F b) := by
  have := i.generic_galois k
  let I := RingHom.ker (p.tailValue F 1)
  have hi : tailAxis i k ∈ I := p.tailAxis_zero F _
  have hI : I.IsPrime := RingHom.ker_isPrime _
  let := (Affine.chart i (invert k)).toAlgebra
  let B := integralClosure k[X] (i.Closure k)
  have hx : algebraMap k[X] B X = (show B from tailAxis i k) := by
    apply Subtype.ext
    change Affine.chart i (invert k) X = (tailAxis i k).val
    rw [Affine.chart_X,invert_X,tailAxis_val]
  obtain ⟨σ,hσ⟩ := transitive (L := i.Closure k) (Affine.coordinate (invert k))
    (Affine.fraction _) I J hI hJ (Eq.mpr (congrArg (fun z : D => z ∈ I) hx) hi)
      (Eq.mpr (congrArg (fun z : D => z ∈ J) hx) hj)
  refine ⟨F σ,?_⟩
  ext x
  refine (hσ x).trans ?_
  rw [RingHom.mem_ker]
  have eq (y : D) (e : y.val = σ⁻¹ x.val) : p.tailValue F 1 y = p.tailValue F (F σ) x := by
    apply congrArg (valueAt p.v)
    apply Subtype.ext
    change F.symm (1 : M23)⁻¹ y.val = F.symm (F σ)⁻¹ x.val
    rw [inv_one,map_one,map_inv,F.symm_apply_apply,e];rfl
  constructor
  · rintro ⟨y,hy,e⟩
    exact (eq y e).symm.trans hy
  · intro h
    let y : D := ⟨_,Affine.disk_mem i k σ⁻¹ x.property⟩
    exact ⟨y,(eq y rfl).trans h,rfl⟩

end Mathieu.LocalTails.Tail.InfinityChart
