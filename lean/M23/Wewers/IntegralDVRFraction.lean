import M23.Wewers.IntegralDVR
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.LinearAlgebra.Dimension.Free

/-! The fraction field of the common coefficient ring is a finite
extension of the fraction field of the Witt vectors, of degree 18480. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.RamifiedBase

private theorem rank_fraction {A B : Type} [CommRing A] [CommRing B] [IsDomain A]
    [IsDomain B] [Algebra A B] (hi : Function.Injective (algebraMap A B)) :
    ∃ f : FractionRing A →+* FractionRing B,
      (∀ a : A, f (algebraMap A (FractionRing A) a) =
        algebraMap B (FractionRing B) (algebraMap A B a)) ∧
      Module.finrank f.fieldRange (FractionRing B) = Module.finrank A B := by
  let K := FractionRing A
  let L := FractionRing B
  let i := (algebraMap B L).comp (algebraMap A B)
  have inj : Function.Injective i := (IsFractionRing.injective B L).comp hi
  let f : K →+* L := IsFractionRing.lift inj
  have ext (a : A) : f (algebraMap A K a) = i a := IsFractionRing.lift_algebraMap inj a
  refine ⟨f,ext,?_⟩
  let := f.toAlgebra
  let := i.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := L) (fun _ => rfl)
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := K) (A := L) (fun x => (ext x).symm)
  let g : K →+* f.fieldRange :=
    { toFun := fun x => ⟨f x,f.mem_fieldRange_self x⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y => Subtype.ext (map_mul f x y)
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun x y => Subtype.ext (map_add f x y) }
  have sur : Function.Surjective g := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let e := RingEquiv.ofBijective g ⟨g.injective,sur⟩
  rw [← Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl L) rfl,
    IsFractionRing.finrank_eq A K B L]

open WittBase

theorem fraction_degree (k : Type) [Field k] [CharP k 23] [IsAlgClosed k] :
    letI : IsDomain (Coeff k) := domain k
    ∃ f : FractionRing (W k) →+* FractionRing (Coeff k),
      (∀ a : W k, f (algebraMap (W k) (FractionRing (W k)) a) =
        algebraMap (Coeff k) (FractionRing (Coeff k)) (algebraMap (W k) (Coeff k) a)) ∧
      Module.finrank f.fieldRange (FractionRing (Coeff k)) = 18480 := by
  let : IsDomain (Coeff k) := domain k
  obtain ⟨f,h,e⟩ := rank_fraction (A := W k) (B := Coeff k)
    (base_injective (by decide : 0 < 18480))
  exact ⟨f,h,e.trans (rank k)⟩

end Mathieu.LocalTails.Central.RamifiedBase
