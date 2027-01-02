import M23.Wewers.GlobalReductionMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.LinearAlgebra.Dimension.Free

/-! A finite normal order whose rank equals the field degree already
has the full fraction field, in the specified embedding. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global

variable {A B K E : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Field K] [Field E] [Algebra A B] [Algebra A K] [IsFractionRing A K]
    [Algebra K E] [Algebra A E] [IsScalarTower A K E]
    [Module.Finite A B] [Algebra B E] [IsScalarTower A B E]

include A K in
theorem order_injective : Function.Injective (algebraMap B E) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply Ideal.eq_bot_of_under_eq_bot (R:=A)
  have hf : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective A K)
  apply le_bot_iff.mp
  intro a ha
  rw [Ideal.mem_under,RingHom.mem_ker,← IsScalarTower.algebraMap_apply A B E] at ha
  exact hf (ha.trans (map_zero _).symm)

theorem fraction_of_rank (F : Type) [Field F] [Algebra B F] [IsFractionRing B F]
    (he : Module.finrank K E = 23) (hb : Module.finrank A B = 23) :
    IsFractionRing B E := by
  have hi : Function.Injective (algebraMap A B) := by
    intro x y h
    apply IsFractionRing.injective A K
    apply (algebraMap K E).injective
    rw [← IsScalarTower.algebraMap_apply A K E,← IsScalarTower.algebraMap_apply A K E,
      IsScalarTower.algebraMap_apply A B E,IsScalarTower.algebraMap_apply A B E,h]
  let φ : K →+* F := IsFractionRing.map hi
  let j : A →+* F := (algebraMap B F).comp (algebraMap A B)
  let := j.toAlgebra
  let := φ.toAlgebra
  have : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq (R:=A) (S:=B) (A:=F) fun _ => rfl
  have : IsScalarTower A K F := IsScalarTower.of_algebraMap_eq (R:=A) (S:=K) (A:=F) fun a => by
    change j a = φ (algebraMap A K a)
    simp [j,φ,IsFractionRing.map]
  have hd : Module.finrank K F = 23 := (IsFractionRing.finrank_eq A K B F).trans hb
  have : FiniteDimensional K F := FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  have : FiniteDimensional K E := FiniteDimensional.of_finrank_pos (by rw [he]; decide)
  have hinj := order_injective (A:=A) (K:=K) (B:=B) (E:=E)
  let u : F →+* E := IsFractionRing.lift hinj
  have hu (x : B) : u (algebraMap B F x) = algebraMap B E x :=
    IsFractionRing.lift_algebraMap hinj _
  have hc : u.comp (algebraMap K F) = algebraMap K E := by
    apply IsFractionRing.ringHom_ext (A:=A)
    intro a
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply A K E,
      ← IsScalarTower.algebraMap_apply A K F,IsScalarTower.algebraMap_apply A B F,
      hu,← IsScalarTower.algebraMap_apply A B E]
  let w : F →ₐ[K] E := {u with commutes' := DFunLike.congr_fun hc}
  have hs : Function.Surjective u :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=w.toLinearMap) (hd.trans he.symm)).mp u.injective
  let v : F →ₐ[B] E := {u with commutes' := hu}
  exact IsFractionRing.of_algEquiv (AlgEquiv.ofBijective v ⟨u.injective,hs⟩)

end Mathieu.LocalTails.Global
