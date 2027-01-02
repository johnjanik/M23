import M23.Wewers.GlobalReduction
import M23.Wewers.GlobalSpecialize

/-! A single normalized order with its inclusion and its quotient.
All compatible actions on the intermediate line specialize on the
whole order, even in the purely inseparable residual extension. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Polynomial IsLocalRing
variable {A L K : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field L] [Field K]

omit [IsDomain A] [IsDiscreteValuationRing A] in
theorem order_quotient (φ : A →+* L) (hs : Function.Surjective φ) {π : A}
    (hk : RingHom.ker φ = Ideal.span {π}) (P : A[X]) (Q : L[X]) (eq : P.map φ = Q) :
    ∃ r : AdjoinRoot P →+* AdjoinRoot Q,
      Function.Surjective r ∧ RingHom.ker r = Ideal.span {AdjoinRoot.of P π} ∧
      (∀ a, r (AdjoinRoot.of P a) = AdjoinRoot.of Q (φ a)) ∧
      r (AdjoinRoot.root P) = AdjoinRoot.root Q := by
  subst Q
  exact ⟨reduceRoot φ P,reduceRoot_surj φ P hs,reduceRoot_ker φ P hs hk,
    fun a => AdjoinRoot.map_of _ _ _ _ a, AdjoinRoot.map_root _ _ _ _⟩

variable {E F : Type} [Field E] [Field F]
def Order (f : A →+* E) (p : A →+* F) (π : A) (y : E) (w : F) : Prop :=
  ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsLocalRing O)
    (_ : IsDiscreteValuationRing O) (j : A →+* O) (i : O →+* E) (r : O →+* F) (Y : O),
    Function.Injective i ∧ Function.Surjective r ∧
    RingHom.ker r = maximalIdeal O ∧ maximalIdeal O = Ideal.span {j π} ∧
    (∀ a, i (j a) = f a) ∧ (∀ a, r (j a) = p a) ∧ i Y = y ∧ r Y = w ∧
    (∀ z, f.IsIntegralElem z ↔ ∃ t, i t = z) ∧
    ∀ (σ : E ≃+* E) (α : F ≃+* F),
      (∀ a, ∃ b, σ (f a) = f b ∧ α (p a) = p b) →
      ∀ x, ∃ t, i t = σ (i x) ∧ r t = α (r x)

variable [CharP L 23]

theorem order_at (φ : A →+* L) (hs : Function.Surjective φ) {π : A}
    (hk : RingHom.ker φ = Ideal.span {π}) (f : A →+* K)
    (hf : let := f.toAlgebra; IsFractionRing A K) (b : A)
    {U : K[X]} {V : L[X]} [Fact (Irreducible U)] [Fact (Irreducible V)]
    (he : Module.finrank K (AdjoinRoot U) = 23)
    (hU : (X^23-C b).map f = U) (hV : (X^23-C b).map φ = V) :
    Order ((AdjoinRoot.of U).comp f) ((AdjoinRoot.of V).comp φ) π
      (AdjoinRoot.root U) (AdjoinRoot.root V) := by
  let P := X^23 - C b
  let y := AdjoinRoot.root U
  have hm : P.Monic := monic_X_pow_sub_C _ (by decide)
  have hd : P.natDegree = 23 := natDegree_X_pow_sub_C _
  have hi : Irreducible (P.map φ) := hV.symm ▸ (Fact.out : Irreducible V)
  obtain ⟨dom,loc,dvr,_,_,max⟩ := reduction φ hs hk P hm hd hi
  obtain ⟨r,sr,kr,rc,ry⟩ := order_quotient φ hs hk P V hV
  have hy : P.eval₂ ((AdjoinRoot.of U).comp f) y = 0 := by
    rw [← eval₂_map,show P.map f = U from hU]
    exact AdjoinRoot.eval₂_root U
  let i := AdjoinRoot.lift _ _ hy
  obtain ⟨inj,gen⟩ := reduced_normalization φ hs hk P hm hd hi f hf he y hy
  have ic (a) : i (AdjoinRoot.of P a) = ((AdjoinRoot.of U).comp f) a := AdjoinRoot.lift_of hy
  have iy : i (AdjoinRoot.root P) = y := AdjoinRoot.lift_root hy
  refine ⟨AdjoinRoot P,inferInstance,dom,loc,dvr,AdjoinRoot.of P,i,r,AdjoinRoot.root P,
    inj,sr,kr.trans max.symm,max,ic,rc,iy,ry,gen,?_⟩
  have : CharP (AdjoinRoot V) 23 := ⟨fun n => by
    rw [← map_natCast (AdjoinRoot.of V),map_eq_zero_iff _ (AdjoinRoot.of V).injective,
      CharP.cast_eq_zero_iff L 23]⟩
  apply specialize _ ((AdjoinRoot.of V).comp φ) P i r inj gen ic rc b
  rw [iy]
  change (X^23 - C b).eval₂ _ y = 0 at hy
  rwa [eval₂_sub,eval₂_X_pow,eval₂_C,sub_eq_zero] at hy

end Mathieu.LocalTails.Global
