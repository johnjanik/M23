import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Clearing a common denominator makes linear independence on fraction
fields detect injectivity on the integral tensor product. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open TensorProduct
variable {A B S E L : Type} [CommRing A] [IsDomain A] [Field B] [Algebra A B]
  [IsFractionRing A B] [CommRing S] [Algebra A S]
  [Field E] [Algebra A E] [Algebra B E] [IsScalarTower A B E]
  [Field L] [Algebra A L] [Algebra S L] [IsScalarTower A S L]
  {ι : Type} [Fintype ι]

omit [IsDomain A] in
theorem clear (b : Module.Basis ι B E) (z : S ⊗[A] E) :
    ∃ d ∈ nonZeroDivisors A, ∃ s : ι → S, d • z = ∑ i, s i ⊗ₜ[A] b i := by
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A)
      Finset.univ (fun i => b.repr y i)
    choose c hc using fun i => hd i (Finset.mem_univ _)
    refine ⟨d.val,d.property,fun i => c i • x,?_⟩
    have e : d.val • y = ∑ i, c i • b i := by
      calc
        _ = d.val • ∑ i, (b.repr y) i • b i := by rw [b.sum_repr]
        _ = _ := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [← smul_assoc,← hc i,algebraMap_smul]
    rw [← TensorProduct.tmul_smul,e,TensorProduct.tmul_sum]
    simp only [TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨a,ha,u,hu⟩ := hx
    obtain ⟨b',hb,v,hv⟩ := hy
    refine ⟨a*b',mul_mem ha hb,fun i => b' • u i + a • v i,?_⟩
    rw [smul_add,mul_comm a b',mul_smul,hu,mul_comm b' a,mul_smul,hv,
      Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
    simp only [TensorProduct.add_tmul,TensorProduct.smul_tmul']

def extend (S : Type) [CommRing S] [Algebra A S] [Algebra S L] [IsScalarTower A S L]
    {D : Type} [CommRing D] [Algebra A D] (f : D →ₐ[A] L) : S ⊗[A] D →ₐ[S] L :=
  Algebra.TensorProduct.lift (Algebra.ofId S L) f (fun _ _ => Commute.all _ _)

theorem extend_injective (f : E →ₐ[A] L) (b : Module.Basis ι B E)
    (h : LinearIndependent S (fun i => f (b i))) :
    Function.Injective (extend S f) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨d,hd,u,hu⟩ := clear b z
  have he : ∑ i, u i • f (b i) = 0 := by
    have e := congrArg (extend S f) hu.symm
    rw [map_sum,AlgHom.map_smul_of_tower,hz,smul_zero] at e
    simpa only [extend,Algebra.TensorProduct.lift_tmul,Algebra.ofId_apply,Algebra.smul_def] using e
  have hw : d • z = 0 := by simp [hu,Fintype.linearIndependent_iff.mp h u he]
  have dn := nonZeroDivisors.ne_zero hd
  have hunit : IsUnit (algebraMap A E d) := isUnit_iff_ne_zero.mpr
    (by
      rw [IsScalarTower.algebraMap_apply A B E]
      exact (map_ne_zero_iff _ (algebraMap B E).injective).mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective A B)).mpr dn))
  have hu' := hunit.map (Algebra.TensorProduct.includeRight (A := S) (R := A))
  rw [AlgHom.commutes] at hu'
  apply hu'.mul_left_cancel
  rw [mul_zero,← Algebra.smul_def,hw]

variable [Module.Flat A S]
omit [IsDomain A] in
theorem sub_injective (f : E →ₐ[A] L) (hi : Function.Injective (extend S f))
    (D : Subalgebra A E) : Function.Injective (extend S (f.comp D.val)) := by
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
    D.val.toLinearMap (show Function.Injective D.val from Subtype.val_injective)
  have eq (x : S ⊗[A] D) :
      extend S (f.comp D.val) x = extend S f (D.val.toLinearMap.lTensor S x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul x y => rw [LinearMap.lTensor_tmul];rfl
  exact fun x y e => h (hi ((eq x).symm.trans (e.trans (eq y))))

end Mathieu.LocalTails.Global
