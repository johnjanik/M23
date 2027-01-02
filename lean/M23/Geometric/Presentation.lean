import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.ComputeDegree

/-!
The candidate coefficient algebra for the seven covers. The sextic is the one in
`m23golay/data.py` (coefficients in ascending order). This file proves facts about
the algebra itself, independently of a geometric identification of the covers.
-/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace M23Audit.Hurwitz

def f {R : Type*} [CommRing R] (x : R) : R :=
  x^6 - x^5 - 3*x^4 - 3*x^3 + x^2 + 5*x + 4

def poly : ℚ[X] := X * f X

abbrev A := AdjoinRoot poly

abbrev Root (K : Type*) [Field K] := {x : K // x = 0 ∨ f x = 0}

theorem degree : poly.natDegree = 7 := by unfold poly f; compute_degree!

variable (K : Type*) [Field K] [Algebra ℚ K]

theorem eval_iff (x : K) : aeval x poly = 0 ↔ x = 0 ∨ f x = 0 := by
  simp [poly, f, mul_eq_zero,map_ofNat]

def homEquiv : (A →ₐ[ℚ] K) ≃ Root K where
  toFun φ := ⟨φ (AdjoinRoot.root poly), (eval_iff K _).mp (AdjoinRoot.aeval_algHom_eq_zero poly φ)⟩
  invFun x := AdjoinRoot.liftAlgHom poly (Algebra.ofId ℚ K) x.val ((eval_iff K _).mpr x.property)
  left_inv φ := AdjoinRoot.liftAlgHom_eq_algHom poly φ
  right_inv _ := Subtype.ext (AdjoinRoot.liftAlgHom_root _ _ _ _)

@[simp] theorem homEquiv_apply (φ : A →ₐ[ℚ] K) :
    (homEquiv K φ).val = φ (AdjoinRoot.root poly) := rfl

@[simp] theorem homEquiv_action (σ : K ≃ₐ[ℚ] K) (φ : A →ₐ[ℚ] K) :
    (homEquiv K (σ.toAlgHom.comp φ)).val = σ (homEquiv K φ).val := rfl

/-- An explicit rational Bézout identity witnesses separability. -/
theorem sep : poly.Separable := by
  let a : ℚ[X] := -(1071*X^5) + 932*X^4 + 2311*X^3 + 1530*X^2 + 93*X - 2092
  let b : ℚ[X] := 153*X^6 - 155*X^5 - 461*X^4 - 413*X^3 + 75*X^2 + 827*X + 506
  have h : a * poly + b * derivative poly = 2024 := by
    unfold a b poly f
    simp [derivative_mul,derivative_pow,map_ofNat]
    ring
  apply (separable_def' _).mpr
  refine ⟨C (2024:ℚ)⁻¹ * a, C (2024:ℚ)⁻¹ * b, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← map_ofNat (C : ℚ →+* ℚ[X]) 2024, ← map_mul,
    inv_mul_cancel₀ (by norm_num), map_one]

theorem card (h : (poly.map (algebraMap ℚ K)).Splits) : Nat.card (A →ₐ[ℚ] K) = 7 := by
  let e : Root K ≃ poly.rootSet K := (Equiv.refl K).subtypeEquiv (fun x => by
    rw [Equiv.refl_apply,mem_rootSet_of_ne sep.ne_zero,eval_iff])
  rw [Nat.card_congr (homEquiv K), Nat.card_congr e, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree sep h, degree]

end M23Audit.Hurwitz
