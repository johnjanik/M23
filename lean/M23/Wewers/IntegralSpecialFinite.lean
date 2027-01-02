import M23.Wewers.IntegralSpecialCross
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Noetherian.Basic

/-! Finiteness of the affine coordinate ring obtained by identifying
the endpoint values of finitely many branches. We use the ambient
direct product as a finite module over the target. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking
variable {A B D I : Type} [CommRing A] [CommRing B] [CommRing D]
    {u : A →+* B} {v : A →+* D}

theorem finite_prod (hu : u.Finite) (hv : v.Finite) : (u.prod v).Finite := by
  let := u.toAlgebra
  let := v.toAlgebra
  have : Module.Finite A B := hu
  have : Module.Finite A D := hv
  exact RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite A (B × D))

theorem finite_pi [Finite I] (hu : u.Finite) :
    (RingHom.pi (f := fun _ : I => B) (fun _ => u)).Finite := by
  let := u.toAlgebra
  have : Module.Finite A B := hu
  exact RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite A (I → B))

theorem finite_subring [IsNoetherianRing A] (i : B →+* D) (hi : Function.Injective i)
    (g : A →+* B) (hg : (i.comp g).Finite) : g.Finite := by
  let := g.toAlgebra
  let := (i.comp g).toAlgebra
  have : Module.Finite A D := hg
  let e : B →ₐ[A] D := { i with commutes' := fun _ => rfl }
  exact Module.Finite.of_injective e.toLinearMap hi

theorem finite_induced [IsNoetherianRing A] [Finite I] (hu : u.Finite) (hv : v.Finite)
    {C : Subring ((I → B) × D)} (g : A →+* C) (hg : ∀ a, (g a).val = ((fun _ => u a), v a)) :
    g.Finite := by
  apply finite_subring C.subtype Subtype.val_injective
  have e : C.subtype.comp g = (RingHom.pi (f := fun _ : I => B) (fun _ => u)).prod v :=
    RingHom.ext hg
  rw [e]
  exact finite_prod (finite_pi hu) hv

variable (k : Type) [Field k]
local notation "P" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}

theorem polynomial_noetherian : IsNoetherianRing (P) :=
  Algebra.FiniteType.isNoetherianRing k _

theorem diagonal_finite : (diagonal k).Finite := by
  have := polynomial_noetherian k
  apply finite_subring ((left k).prod (right k))
  · intro x y h
    exact Subtype.ext (Prod.ext
      (congrArg (fun a => a.1.val) h) (congrArg (fun a => a.2.val) h))
  · exact finite_prod (RingHom.Finite.id (P)) (RingHom.Finite.id (P))

theorem cross_noetherian : IsNoetherianRing (cross k) := by
  let := (diagonal k).toAlgebra
  have := polynomial_noetherian k
  have : Module.Finite (P) (cross k) := diagonal_finite k
  exact isNoetherian_of_tower (P) (inferInstance : IsNoetherian (P) (cross k))

end Mathieu.LocalTails.Marking
