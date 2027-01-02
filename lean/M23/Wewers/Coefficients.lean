import M23.Wewers.Density
import M23.Wewers.Finite
import M23.Wewers.Reduction

/-!
Coefficient reduction, including between nilpotent levels. Here z can be
any base scalar, independent of the parameter t defining the chart.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Affine
open IsLocalization TensorProduct
variable {R : Type} [CommRing R] [IsNoetherianRing R] (t : R)
  {A C : Type} [CommRing A] [Algebra R A] [CommRing C] [Algebra R C]
  [Algebra (Hat t) C] [IsScalarTower R (Hat t) C]
  (j : C →ₐ[Hat t] (Hat t ⊗[R] A)) [Algebra C (Hat t ⊗[R] A)]
  [Away (algebraMap (Hat t) C (inc t t)) (Hat t ⊗[R] A)]
  (hj : ∀ c, algebraMap C (Hat t ⊗[R] A) c = j c)
  (hc : IsLeftRegular (algebraMap R C t))

local notation "W" => (Hat t ⊗[R] A)
local notation "f" => openMap t A
local notation "g" => j.restrictScalars R
include hj hc

/-- On the overlap, sections killed by z are differences of sections
already killed by z on the two charts. Flatness is used only for the
completion of the base. -/
theorem torsion_difference (z : R) (x : W) (hx : z • x = 0) :
    ∃ a c, x = f a - g c ∧ z • a = 0 ∧ z • c = 0 := by
  let m := z • (LinearMap.id : A →ₗ[R] A)
  have h : m.lTensor (Hat t) x = 0 := by
    unfold m
    rwa [LinearMap.lTensor_smul, LinearMap.lTensor_id, LinearMap.smul_apply, LinearMap.id_apply]
  obtain ⟨y,hy⟩ := (Module.Flat.lTensor_exact (Hat t) m.exact_subtype_ker_map x).mp h
  obtain ⟨a,d,hd⟩ := dense_image t j hj m.ker.subtype 0 y
  rw [hy, pow_zero, one_smul] at hd
  have ha : z • (a : A) = 0 := a.property
  have eq : x = f (a : A) - g (-d) := by rw [map_neg, sub_neg_eq_add]; exact hd
  refine ⟨a, -d, eq, ha, ?_⟩
  have inj : Function.Injective (g) := by
    intro x y hxy
    rw [IsScalarTower.algebraMap_apply R (Hat t) C] at hc
    apply inject (U := W) (algebraMap (Hat t) C (inc t t)) hc
    rw [hj, hj]
    exact hxy
  apply inj
  rw [map_smul, map_zero]
  rw [eq, smul_sub, ← map_smul, ha, map_zero, zero_sub, neg_eq_zero] at hx
  exact hx

/-- Reducing the three input algebras modulo z, with commuting
restriction maps, reduces the glued source by the same ideal. -/
theorem coefficient_reduction {A' C' W' : Type} [CommRing A'] [CommRing C'] [CommRing W']
    [Algebra R A'] [Algebra R C'] [Algebra R W']
    (f' : A' →ₐ[R] W') (g' : C' →ₐ[R] W')
    (a : A →ₐ[R] A') (c : C →ₐ[R] C') (w : W →ₐ[R] W')
    (hf : ∀ x, w (f x) = f' (a x)) (hg : ∀ x, w (g x) = g' (c x))
    (z : R) (sa : Function.Surjective a) (sc : Function.Surjective c)
    (ka : ∀ x, a x = 0 ↔ algebraMap R A z ∣ x)
    (kc : ∀ x, c x = 0 ↔ algebraMap R C z ∣ x)
    (kw : ∀ x, w x = 0 ↔ algebraMap R W z ∣ x) :
    ∃ e : (Glued t j ⧸ Ideal.span {algebraMap R (Glued t j) z}) ≃ₐ[R] Pairs f' g',
      ∀ x, e (Ideal.Quotient.mk _ x) = Pairs.reduce f g f' g' a c w hf hg x := by
  refine Pairs.reduction_equiv f g f' g' a c w hf hg z sa sc ka kc kw ?_
    (torsion_difference t j hj hc z)
  intro x
  obtain ⟨u,v,h,_⟩ := torsion_difference t j hj hc 0 x (zero_smul R x)
  exact ⟨u,v,h⟩

end Mathieu.LocalTails.Affine
