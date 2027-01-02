import M23.AffinePatch
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.TensorProduct.Basic

/-!
For a cover on an open and a cover on the formal neighbourhood,
identify the punctured formal cover with the base change of the open
cover. Clearing denominators and approximating coefficients gives a
decomposition of every overlap element modulo every power of t.
-/
set_option autoImplicit false
namespace Mathieu.LocalTails.Affine
open AdicCompletion IsLocalization TensorProduct
open scoped Pointwise
variable {R : Type} [CommRing R] (t : R)

/-- Every completed coefficient can be approximated modulo t^n by an
element of the original ring, even if R is not t-adically separated. -/
theorem approximate (n : ℕ) (s : Hat t) :
    ∃ (r : R) (u : Hat t), s = inc t r + inc t t ^ n * u := by
  let I : Ideal R := Ideal.span {t}
  have fg : I.FG := Submodule.fg_span_singleton t
  obtain ⟨r,hr⟩ := Submodule.Quotient.mk_surjective _ (eval I R n s)
  have h : s - inc t r ∈ I ^ n • (⊤ : Submodule R (Hat t)) := by
    rw [pow_smul_top_eq_ker_eval fg, LinearMap.mem_ker, map_sub, sub_eq_zero]
    change eval I R n s = eval I R n (of I R r)
    rw [eval_of, Submodule.mkQ_apply, hr]
  unfold I at h
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at h
  obtain ⟨u,_,hu⟩ := h
  refine ⟨r,u,?_⟩
  rw [Algebra.smul_def, map_pow] at hu
  exact (sub_eq_iff_eq_add'.mp hu.symm)

variable {A C : Type} [CommRing A] [CommRing C] [Algebra R A] [Algebra (Hat t) C]
variable (j : C →ₐ[Hat t] (Hat t ⊗[R] A)) [Algebra C (Hat t ⊗[R] A)]
    (hj : ∀ c, algebraMap C (Hat t ⊗[R] A) c = j c)
    [Away (algebraMap (Hat t) C (inc t t)) (Hat t ⊗[R] A)]
include hj

/-- Approximate a tensor in the image of a submodule using an open
section in the same submodule. In particular this works for torsion
sections when passing between two nilpotent coefficient levels. -/
theorem dense_image {M : Type} [AddCommGroup M] [Module R M]
    (l : M →ₗ[R] A) (n : ℕ) (w : Hat t ⊗[R] M) :
    ∃ (x : M) (d : C), l.lTensor (Hat t) w = 1 ⊗ₜ[R] (l x) + inc t t ^ n • j d := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a,c,ha⟩ := hx
    obtain ⟨b,d,hb⟩ := hy
    exact ⟨a+b,c+d,by rw [map_add, ha, hb, map_add, tmul_add, map_add, smul_add,
      add_add_add_comm]⟩
  | tmul s x =>
    rw [LinearMap.lTensor_tmul]
    let a := l x
    obtain ⟨k,c,hc⟩ := Away.surj (algebraMap (Hat t) C (inc t t)) (1 ⊗ₜ[R] a : (Hat t ⊗[R] A))
    rw [hj, hj, AlgHom.commutes, mul_comm, ← map_pow, ← Algebra.smul_def] at hc
    obtain ⟨r,u,hs⟩ := approximate t (n+k) s
    refine ⟨r • x, u • c, ?_⟩
    rw [map_smul]
    change s ⊗ₜ[R] a = 1 ⊗ₜ[R] (r • a) + _
    have h₁ : (inc t r) ⊗ₜ[R] a = 1 ⊗ₜ[R] (r • a) := by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    have h₂ (v : Hat t) : v ⊗ₜ[R] a = v • (1 ⊗ₜ[R] a : (Hat t ⊗[R] A)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hs, add_tmul, h₁, h₂, pow_add, mul_assoc, mul_comm (inc t t ^ k),
      mul_smul, mul_smul, hc, map_smul]

/-- Approximate an arbitrary overlap section using the open piece.
The error lies in the image of t^n times the formal piece. -/
theorem dense_overlap (n : ℕ) (w : (Hat t ⊗[R] A)) :
    ∃ (a : A) (d : C), w = 1 ⊗ₜ[R] a + inc t t ^ n • j d := by
  simpa only [LinearMap.lTensor_id, LinearMap.id_apply] using
    dense_image t j hj (LinearMap.id : A →ₗ[R] A) n w

/-- Every formal section is congruent to an open section on the overlap. -/
theorem dense_open (n : ℕ) (c : C) :
    ∃ (a : A) (d : C), j c = 1 ⊗ₜ[R] a + inc t t ^ n • j d :=
  dense_overlap t j hj n (j c)

end Mathieu.LocalTails.Affine
