import Mathlib.Algebra.QuadraticAlgebra.Integral
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! A squarefree, nonunit discriminant gives a normal quadratic domain.
Trace and norm recover integrality of the second coordinate, without
requiring a factorization of a uniformizer in the quadratic ring. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open QuadraticAlgebra

variable {A : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  [DecompositionMonoid A]
variable {K : Type} [Field K] [Algebra A K] [IsFractionRing A K]

omit [IsDomain A] in
private theorem squarefree_denominator {d : A} (hd : Squarefree d) (h0 : d ≠ 0)
    {w : K} (hw : algebraMap A K d * w^2 ∈ Set.range (algebraMap A K)) :
    w ∈ Set.range (algebraMap A K) := by
  obtain ⟨s,hs⟩ := hw
  have hr : IsIntegral A ((algebraMap A K d * w)^2) := by
    apply IsIntegrallyClosed.isIntegral_iff.mpr
    exact ⟨d*s, by rw [map_mul,hs]; ring⟩
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 2) hr
  have dr : d ∣ r^2 := by
    refine ⟨s, IsFractionRing.injective A K ?_⟩
    rw [map_pow,hr,map_mul,hs]
    ring
  obtain ⟨u,hu⟩ := (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp dr
  rw [hu,map_mul] at hr
  exact ⟨u,mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr h0) hr⟩

omit [IsDomain A] [DecompositionMonoid A] in
private theorem discr_no_root {a b : A}
    (hd : Squarefree (b^2+4*a)) (hu : ¬ IsUnit (b^2+4*a))
    (x : K) : x^2 ≠ algebraMap A K a + algebraMap A K b*x := by
  intro hx
  have h : algebraMap A K (b^2+4*a) = (2*x - algebraMap A K b)^2 := by
    rw [map_add,map_pow,map_mul,map_ofNat]
    linear_combination -4 * hx
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := A) (x := 2*x - algebraMap A K b) (by decide : 0 < 2)
    (IsIntegrallyClosed.isIntegral_iff.mpr ⟨_,h⟩)
  have e : b^2+4*a = z*z :=
    IsFractionRing.injective A K (by rw [map_mul,hz,h,sq])
  exact hu (e.symm ▸ (hd z (dvd_of_eq e.symm)).mul (hd z (dvd_of_eq e.symm)))

omit [IsDomain A] in
private theorem quadratic_coordinates {a b : A}
    (hd : Squarefree (b^2+4*a)) (h0 : b^2+4*a ≠ 0)
    {x : QuadraticAlgebra K (algebraMap A K a) (algebraMap A K b)} (hx : IsIntegral A x) :
    ∃ y : QuadraticAlgebra A a b, baseChange K a b y = x := by
  obtain ⟨⟨t,ht⟩,⟨n,hn⟩⟩ := QuadraticAlgebra.isIntegral_iff.mp hx
  have hi : x.im ∈ Set.range (algebraMap A K) := by
    apply squarefree_denominator hd h0
    refine ⟨t^2 - 4*n, ?_⟩
    simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,ht,hn,trace_def,norm_def]
    ring
  obtain ⟨r,hr⟩ := re_mem_range_of_im_mem_range ⟨a,rfl⟩ ⟨b,rfl⟩ hx hi
  obtain ⟨s,hs⟩ := hi
  exact ⟨⟨r,s⟩,QuadraticAlgebra.ext hr hs⟩

theorem quadratic_normal {a b : A} (hd : Squarefree (b^2+4*a))
    (h0 : b^2+4*a ≠ 0) (hu : ¬ IsUnit (b^2+4*a)) :
    IsDomain (QuadraticAlgebra A a b) ∧ IsIntegrallyClosed (QuadraticAlgebra A a b) := by
  let K := FractionRing A
  let B := QuadraticAlgebra A a b
  let L := QuadraticAlgebra K (algebraMap A K a) (algebraMap A K b)
  have : Fact (∀ x : K, x^2 ≠ algebraMap A K a + algebraMap A K b*x) :=
    ⟨discr_no_root hd hu⟩
  let : Algebra B L := (baseChange K a b).toAlgebra
  have : IsScalarTower A B L := IsScalarTower.of_algHom (baseChange K a b)
  have hi : Function.Injective (algebraMap B L) := baseChange_injective K a b
  have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).mpr hi
  have : IsIntegrallyClosedIn B L := by
    refine isIntegrallyClosedIn_iff.mpr ⟨hi,?_⟩
    intro x hx
    exact quadratic_coordinates hd h0 (isIntegral_trans x hx)
  exact ⟨hi.isDomain _,IsIntegrallyClosed.of_isIntegrallyClosedIn B L⟩

end Mathieu.LocalTails.IntegralNode
