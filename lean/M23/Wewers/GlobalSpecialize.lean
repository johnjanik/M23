import M23.Wewers.GlobalOpen
import M23.Wewers.GlobalCompletionReduction

/-! To check equivariance on the whole normalized order, first clear
denominators on the intermediate line. The 23rd power then determines
the action on the residual root by injectivity of Frobenius. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Polynomial
variable {A S E F : Type} [CommRing A] [CommRing S] [Field E] [Field F]

theorem local_pair (M : Submonoid S) [Algebra S A] [IsLocalization M A]
    (f : A →+* E) (p : A →+* F) (σ : E ≃+* E) (α : F ≃+* F) (s : S →+* S)
    (hm : ∀ t, t ∈ M → s t ∈ M)
    (hf : ∀ t, σ (f (algebraMap S A t)) = f (algebraMap S A (s t)))
    (hp : ∀ t, α (p (algebraMap S A t)) = p (algebraMap S A (s t))) :
    ∀ a, ∃ b, σ (f a) = f b ∧ α (p a) = p b := by
  intro a
  obtain ⟨⟨r,t⟩,ha⟩ := IsLocalization.surj M a
  change a * algebraMap S A t = algebraMap S A r at ha
  have unit := IsLocalization.map_units A (⟨s t,hm t t.property⟩ : M)
  obtain ⟨b,hb⟩ := unit.exists_left_inv
  have eq : (algebraMap S A (s r) * b) * algebraMap S A (s t) = algebraMap S A (s r) := by
    rw [mul_assoc,hb,mul_one]
  refine ⟨algebraMap S A (s r) * b,?_,?_⟩
  · apply (unit.map f).mul_right_cancel
    change _ * f (algebraMap S A (s t)) = _ * f (algebraMap S A (s t))
    rw [← map_mul f,eq,← hf,← hf,← map_mul,← map_mul,ha]
  · apply (unit.map p).mul_right_cancel
    change _ * p (algebraMap S A (s t)) = _ * p (algebraMap S A (s t))
    rw [← map_mul p,eq,← hp,← hp,← map_mul,← map_mul,ha]

variable [CharP F 23]

theorem specialize (f : A →+* E) (p : A →+* F) (P : A[X]) (i : AdjoinRoot P →+* E)
    (r : AdjoinRoot P →+* F) (hi : Function.Injective i)
    (hs : ∀ z, f.IsIntegralElem z ↔ ∃ t, i t = z)
    (ic : ∀ a, i (AdjoinRoot.of P a) = f a) (rc : ∀ a, r (AdjoinRoot.of P a) = p a)
    (b : A) (hb : i (AdjoinRoot.root P)^23 = f b)
    (σ : E ≃+* E) (α : F ≃+* F)
    (h : ∀ a, ∃ c, σ (f a) = f c ∧ α (p a) = p c) :
    ∀ x, ∃ y, i y = σ (i x) ∧ r y = α (r x) := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have root : ∃ y, i y = σ (i (AdjoinRoot.root P)) ∧ r y = α (r (AdjoinRoot.root P)) := by
    obtain ⟨c,hc,hc'⟩ := h b
    have hpow : σ (i (AdjoinRoot.root P))^23 = f c := by rw [← map_pow,hb,hc]
    have hint : f.IsIntegralElem (σ (i (AdjoinRoot.root P))) := by
      let := f.toAlgebra
      exact ⟨X^23-C c,monic_X_pow_sub_C _ (by decide),by
        rw [eval₂_sub,eval₂_X_pow,eval₂_C,hpow]; exact sub_self _⟩
    obtain ⟨y,hy⟩ := (hs _).mp hint
    have hy' : y^23 = AdjoinRoot.of P c := hi (by rw [map_pow,hy,hpow,ic])
    have hx' : AdjoinRoot.root P ^ 23 = AdjoinRoot.of P b := hi (by rw [map_pow,hb,ic])
    refine ⟨y,hy,frobenius_inj F 23 ?_⟩
    rw [frobenius_def,frobenius_def,← map_pow,← map_pow α,← map_pow,hy',hx',rc,rc,hc']
  intro x
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective x
  induction q using Polynomial.induction_on' with
  | add _ _ hu hv =>
      obtain ⟨u,h₁,h₂⟩ := hu
      obtain ⟨v,h₃,h₄⟩ := hv
      exact ⟨u+v,by rw [map_add,h₁,h₃,map_add,map_add,map_add],
        by rw [map_add,h₂,h₄,map_add,map_add,map_add]⟩
  | monomial n a =>
      obtain ⟨c,hc,hc'⟩ := h a
      obtain ⟨y,hy,hy'⟩ := root
      refine ⟨AdjoinRoot.of P c * y^n,?_⟩
      simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,
        ic,rc,hy,hy',hc,hc',and_self]

end Mathieu.LocalTails.Global
