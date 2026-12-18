/- The affine étale boundary step of Wewers §4.2.3.
   Algebra maps are contravariant to maps of the two boundary covers. -/
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Etale.Basic

namespace Mathieu.LocalTails
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra.FormallyEtale R A]

theorem adic_ext (J : Ideal B) [IsAdicComplete J B] {f g : A →ₐ[R] B}
    (h : ∀ x, Ideal.Quotient.mk J (f x) = Ideal.Quotient.mk J (g x)) : f = g := by
  refine Algebra.FormallyUnramified.ext_of_iInf J ?_ h
  apply eq_bot_iff.mpr
  intro x hx
  apply Ideal.mem_bot.mpr
  apply IsHausdorff.haus' (I := J)
  intro n
  simpa [SModEq.zero] using (Ideal.mem_iInf.mp hx n)

/-- Any isomorphism on the closed fibres of two complete formally étale
algebras lifts uniquely. In particular the lifted maps are inverse, with
no arbitrary choice of inverse on the thickening. -/
theorem boundary_lift [Algebra.FormallyEtale R B]
    (I : Ideal A) (J : Ideal B) [IsAdicComplete I A] [IsAdicComplete J B]
    (e : (A ⧸ I) ≃ₐ[R] (B ⧸ J)) :
    ∃! u : A ≃ₐ[R] B, ∀ x, Ideal.Quotient.mk J (u x) = e (Ideal.Quotient.mk I x) := by
  obtain ⟨f,hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (e.toAlgHom.comp (Ideal.Quotient.mkₐ R I))
  obtain ⟨g,hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ R J))
  have F (x) : Ideal.Quotient.mk J (f x) = e (Ideal.Quotient.mk I x) := AlgHom.congr_fun hf x
  have G (x) : Ideal.Quotient.mk I (g x) = e.symm (Ideal.Quotient.mk J x) := AlgHom.congr_fun hg x
  have fg : f.comp g = AlgHom.id R B := adic_ext J fun x =>
    (F (g x)).trans ((congrArg e (G x)).trans (e.apply_symm_apply _))
  have gf : g.comp f = AlgHom.id R A := adic_ext I fun x =>
    (G (f x)).trans ((congrArg e.symm (F x)).trans (e.symm_apply_apply _))
  refine ⟨AlgEquiv.ofAlgHom f g fg gf, F, ?_⟩
  intro u hu
  have eq : u.toAlgHom = f := adic_ext J fun x => (hu x).trans (F x).symm
  exact AlgEquiv.ext (fun x => AlgHom.congr_fun eq x)

/-- Equivariance lifts element by element. -/
theorem boundary_commutes (J : Ideal B) [IsAdicComplete J B]
    (u : A ≃ₐ[R] B) (a : A ≃ₐ[R] A) (b : B ≃ₐ[R] B)
    (h : ∀ x, Ideal.Quotient.mk J (u (a x)) = Ideal.Quotient.mk J (b (u x))) :
    ∀ x, u (a x) = b (u x) :=
  AlgHom.congr_fun (adic_ext J (f := u.toAlgHom.comp a.toAlgHom)
    (g := b.toAlgHom.comp u.toAlgHom) h)

structure BoundaryProblem where
  base : Type
  left : Type
  right : Type
  [br : CommRing base]
  [lr : CommRing left]
  [rr : CommRing right]
  [la : Algebra base left]
  [ra : Algebra base right]
  [le : Algebra.FormallyEtale base left]
  [re : Algebra.FormallyEtale base right]
  I : Ideal left
  J : Ideal right
  [lc : IsAdicComplete I left]
  [rc : IsAdicComplete J right]
  special : (left ⧸ I) ≃ₐ[base] (right ⧸ J)

namespace BoundaryProblem
attribute [local instance] br lr rr la ra le re lc rc

def Solution (P : BoundaryProblem) :=
  {u : P.left ≃ₐ[P.base] P.right //
    ∀ x, Ideal.Quotient.mk P.J (u x) = P.special (Ideal.Quotient.mk P.I x)}

noncomputable instance (P : BoundaryProblem) : Unique P.Solution :=
  let h := boundary_lift P.I P.J P.special
  { default := ⟨h.choose, h.choose_spec.1⟩
    uniq := fun x => Subtype.ext (h.choose_spec.2 x.val x.property) }

end BoundaryProblem
end Mathieu.LocalTails
