import M23.Wewers.TailBasis
import M23.Wewers.TailNewton
import Mathlib.RingTheory.Localization.Away.Basic

/-! Formal étaleness on the single open where the computed determinant
is invertible. These are the actual algebras of the four quotient charts. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial TailBasis IsLocalization
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  (Q H : R[X]) (n : ℕ)

abbrev jac := derivative Q * H + (n : R[X]) * Q * derivative H

theorem coordinates (F : chart Q n →ₐ[R] B) (P : R[X]) :
    aeval (F (inc Q n X)) P = F (inc Q n P) :=
  AlgHom.congr_fun (Polynomial.algHom_ext (f := aeval (F (inc Q n X)))
    (g := F.comp (inc Q n)) (aeval_X _)) P

theorem chart_ext {F G : chart Q n →ₐ[R] B}
    (hx : F (inc Q n X) = G (inc Q n X)) (hy : F (y Q n) = G (y Q n)) : F = G :=
  AdjoinRoot.algHom_ext' (Polynomial.algHom_ext hx) hy

theorem chart_point (x z : B) (hz : z ^ n = aeval x Q) :
    ∃ F : chart Q n →ₐ[R] B, F (inc Q n X) = x ∧ F (y Q n) = z := by
  let F := AdjoinRoot.liftAlgHom (X^n - C Q) (aeval x) z (by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero]
    exact hz)
  refine ⟨F, ?_, AdjoinRoot.liftAlgHom_root _ _ _ _⟩
  exact (AdjoinRoot.liftAlgHom_of _ _ _ _ X).trans (aeval_X x)

theorem lift_chart (hn : 0 < n) (I : Ideal B) (hI : I^2 = ⊥) (t : B)
    (F : chart Q n →ₐ[R] B ⧸ I)
    (ht : F (parameter Q H n) = Ideal.Quotient.mk I t)
    (hu : IsUnit (F (inc Q n (jac Q H n)))) :
    ∃! L : chart Q n →ₐ[R] B, (Ideal.Quotient.mkₐ R I).comp L = F ∧
      L (parameter Q H n) = t := by
  have hy : F (y Q n) ^ n = aeval (F (inc Q n X)) Q := by
    rw [coordinates, ← map_pow, power]
  have ht' : F (y Q n) * aeval (F (inc Q n X)) H = Ideal.Quotient.mk I t := by
    rw [coordinates, ← map_mul]; exact ht
  have hu' : IsUnit (det Q H n (F (inc Q n X)) (F (y Q n))) := by
    rw [det_eq Q H n hn hy, coordinates]; exact hu
  obtain ⟨⟨a,b⟩,⟨ha,hb,eq₁,eq₂⟩,unique⟩ :=
    lift_point Q H n I hI t _ _ hy ht' hu'
  obtain ⟨L,hx,hz⟩ := chart_point Q n a b eq₁
  refine ⟨L,⟨chart_ext Q n ?_ ?_,?_⟩,?_⟩
  · rw [AlgHom.comp_apply,hx]; exact ha
  · rw [AlgHom.comp_apply,hz]; exact hb
  · rw [parameter,map_mul,hz,← coordinates,hx]; exact eq₂
  · rintro G ⟨hG,hGt⟩
    have p := unique (G (inc Q n X), G (y Q n))
      ⟨AlgHom.congr_fun hG _,AlgHom.congr_fun hG _,by
        dsimp only; rw [coordinates,← map_pow,power],by
        dsimp only; rw [coordinates,← map_mul]; exact hGt⟩
    exact chart_ext Q n ((congrArg Prod.fst p).trans hx.symm)
      ((congrArg Prod.snd p).trans hz.symm)

section
variable {D : Type} [CommRing D] [Algebra R D] [Algebra (chart Q n) D]
  [IsScalarTower R (chart Q n) D]

/-- Use the specified T-coordinate as structure map on the localization. -/
theorem formally_etale (b : chart Q n) [Away b D] (hn : 0 < n)
    (h : IsUnit (algebraMap (chart Q n) D (inc Q n (jac Q H n)))) :
    (aeval (R := R) (algebraMap (chart Q n) D (parameter Q H n))).toRingHom.FormallyEtale := by
  let q := IsScalarTower.toAlgHom R (chart Q n) D
  let t := parameter Q H n
  let := (aeval (R := R) (q t)).toRingHom.toAlgebra
  have : IsScalarTower R R[X] D :=
    IsScalarTower.of_algebraMap_eq fun r => ((aeval (R := R) (q t)).commutes r).symm
  change Algebra.FormallyEtale R[X] D
  apply Algebra.FormallyEtale.iff_comp_bijective.mpr
  intro S _ _ I hI
  let := Algebra.compHom S (algebraMap R R[X])
  have : IsScalarTower R R[X] S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let m := Ideal.Quotient.mkₐ R I
  rw [Function.bijective_iff_existsUnique]
  intro F
  have ht : F (q t) = m (algebraMap R[X] S X) := by
    have e : algebraMap R[X] D X = q t := aeval_X _
    rw [← e, F.commutes]; rfl
  obtain ⟨L,⟨hl,hl'⟩,uniq⟩ := lift_chart Q H n hn I hI (algebraMap R[X] S X)
    ((F.restrictScalars R).comp q) ht (h.map F)
  have hb : ∀ w : Submonoid.powers b, IsUnit (L w) := by
    intro w
    apply (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2,hI⟩).mp
    change IsUnit (((Ideal.Quotient.mkₐ R I).comp L) w)
    rw [hl]
    exact (IsLocalization.map_units D w).map F
  let U : D →ₐ[R] S := IsLocalization.liftAlgHom hb
  have he (x : chart Q n) : U (q x) = L x := IsLocalization.lift_eq hb x
  have eq : U.comp (IsScalarTower.toAlgHom R R[X] D) = IsScalarTower.toAlgHom R R[X] S := by
    apply Polynomial.algHom_ext
    change U (aeval (q t) X) = algebraMap R[X] S X
    rw [aeval_X,he]; exact hl'
  let E : D →ₐ[R[X]] S := { U.toRingHom with commutes' := AlgHom.congr_fun eq }
  refine ⟨E,?_,?_⟩
  · apply AlgHom.restrictScalars_injective R
    apply IsLocalization.algHom_ext (Submonoid.powers b)
    apply AlgHom.ext
    intro x
    change m (U (q x)) = F (q x)
    rw [he]; exact AlgHom.congr_fun hl x
  · intro G hG
    apply AlgHom.restrictScalars_injective R
    apply IsLocalization.algHom_ext (Submonoid.powers b)
    have same : (G.restrictScalars R).comp q = L := by
      apply uniq
      refine ⟨AlgHom.ext fun x => AlgHom.congr_fun hG (q x),?_⟩
      change G (q t) = algebraMap R[X] S X
      rw [← (show algebraMap R[X] D X = q t from aeval_X _), G.commutes]
    exact AlgHom.ext fun x => (AlgHom.congr_fun same x).trans (he x).symm
end
end Mathieu.LocalTails.Tail
