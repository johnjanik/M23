import M23.Wewers.InfinityExpansion
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.LinearAlgebra.Dimension.Free

/-! The induced inclusion of Laurent series fields has degree equal
to the order of the image of the target parameter. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Infinity
open PowerSeries

section
variable {A B K L : Type} [CommRing A] [CommRing B] [IsDomain A]
  [Field K] [Field L] [Algebra A K] [Algebra B L]
  [IsFractionRing A K] [IsFractionRing B L]

private theorem rank_of_expansion {d : ℕ} (a : A →+* B) (b : K →+* L)
    (h : ∀ x, b (algebraMap A K x) = algebraMap B L (a x)) (v : Fin d → B)
    (hv : ∀ y, ∃! c : Fin d → A, (∑ i, a (c i) * v i) = y) :
    Module.finrank b.fieldRange L = d := by
  let := a.toAlgebra
  let := b.toAlgebra
  let := ((algebraMap B L).comp a).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := L) (fun _ => rfl)
  have := IsScalarTower.of_algebraMap_eq (R := A) (S := K) (A := L) (fun x => (h x).symm)
  let F : (Fin d → A) →ₗ[A] B :=
    { toFun := fun c => ∑ i, a (c i) * v i
      map_add' := by intro c c'; simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro r c
        change (∑ i, a ((r • c) i) * v i) = a r * ∑ i, a (c i) * v i
        simp only [Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,Finset.mul_sum] }
  let g : K →+* b.fieldRange :=
    { toFun := fun x => ⟨b x,b.mem_fieldRange_self x⟩
      map_one' := Subtype.ext (map_one b)
      map_mul' := fun x y => Subtype.ext (map_mul b x y)
      map_zero' := Subtype.ext (map_zero b)
      map_add' := fun x y => Subtype.ext (map_add b x y) }
  have sur : Function.Surjective g := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let e := RingEquiv.ofBijective g ⟨g.injective,sur⟩
  have E := LinearEquiv.ofBijective F ((Function.bijective_iff_existsUnique F).2 hv)
  rw [← Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl L) rfl,
    IsFractionRing.finrank_eq A K B L,← E.finrank_eq,Module.finrank_pi,Fintype.card_fin]
end

theorem field_degree {k : Type} [Field k] {d : ℕ} {t : PowerSeries k}
    (hd : 0 < d) (ht : t.order = d) :
    Module.finrank (fracSub hd ht).fieldRange (FractionRing (PowerSeries k)) = d :=
  rank_of_expansion (sub hd ht) (fracSub hd ht) (fracSub_apply hd ht)
    (fun i => X ^ i.val) (expansion hd ht)

end Mathieu.LocalTails.Infinity
