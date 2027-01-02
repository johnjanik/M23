import M23.AffinePatch

/-!
The completed chart can be recovered from a glued algebra once its projection
is dense and reflects divisibility by the powers of the parameter. The
thickening and completion statements do not require either algebra to be flat.
-/

set_option autoImplicit false
namespace Mathieu.LocalTails.Affine
open AdicCompletion
variable {R : Type} [CommRing R] (t : R)
variable {B C : Type} [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
variable (f : B →ₐ[R] C)
local notation "IB" => Ideal.span {algebraMap R B t}
local notation "IC" => Ideal.span {algebraMap R C t}

private theorem map_power (n : ℕ) (b : B) (hb : b ∈ IB ^ n) : f b ∈ IC ^ n := by
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hb ⊢
  simpa only [map_pow,AlgHom.commutes] using map_dvd f hb

/-- Recovery on one infinitesimal thickening. -/
theorem recover_thickening (n : ℕ)
    (surj : ∀ c : C, ∃ b : B, (algebraMap R C t)^n ∣ c - f b)
    (reflect : ∀ b : B, (algebraMap R C t)^n ∣ f b → (algebraMap R B t)^n ∣ b) :
    ∃ e : (B ⧸ IB ^ n) ≃ₐ[R] (C ⧸ IC ^ n),
      ∀ b, e (Ideal.Quotient.mk (IB ^ n) b) = Ideal.Quotient.mk (IC ^ n) (f b) := by
  let g := Ideal.Quotient.liftₐ (IB ^ n) ((Ideal.Quotient.mkₐ R (IC ^ n)).comp f)
    (fun b hb => Ideal.Quotient.eq_zero_iff_mem.mpr (map_power t f n b hb))
  have hg (b) : g (Ideal.Quotient.mk (IB ^ n) b) = Ideal.Quotient.mk (IC ^ n) (f b) := rfl
  have bij : Function.Bijective g := by
    constructor
    · intro x y h
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hg,hg,Ideal.Quotient.eq,←map_sub,Ideal.span_singleton_pow,
        Ideal.mem_span_singleton] at h
      rw [Ideal.Quotient.eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      exact reflect _ h
    · intro x
      obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b,hb⟩ := surj c
      refine ⟨Ideal.Quotient.mk (IB ^ n) b, ?_⟩
      rw [hg,eq_comm,Ideal.Quotient.eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
      exact hb
  exact ⟨AlgEquiv.ofBijective g bij,hg⟩

/-- A map inducing isomorphisms on all thickenings recovers the complete
target, with the given map as its restriction to the original algebra. -/
theorem recover_completion [IsAdicComplete IC C]
    (surj : ∀ (n : ℕ) (c : C), ∃ b : B, (algebraMap R C t)^n ∣ c - f b)
    (reflect : ∀ (n : ℕ) (b : B), (algebraMap R C t)^n ∣ f b → (algebraMap R B t)^n ∣ b) :
    ∃ e : AdicCompletion IB B ≃ₐ[R] C, ∀ b, e (algebraMap B _ b) = f b := by
  choose e he using fun n => recover_thickening t f n (surj n) (reflect n)
  let g := fun n => (e n).symm.toAlgHom.comp (Ideal.Quotient.mkₐ R (IC ^ n))
  have gf (n) (b) : g n (f b) = Ideal.Quotient.mk (IB ^ n) b := by
    change (e n).symm (Ideal.Quotient.mk (IC ^ n) (f b)) = _
    exact (e n).symm_apply_eq.mpr (he n b).symm
  have coh : ∀ {m n : ℕ} (le : m ≤ n),
      (Ideal.Quotient.factorₐ R (show IB ^ n ≤ IB ^ m from Ideal.pow_le_pow_right le)).comp
        (g n) = g m := by
    intro m n le
    ext c
    obtain ⟨b,h⟩ := surj n c
    have h' : c - f b ∈ IC ^ n := by rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    have eq (k : ℕ) (hk : k ≤ n) : g k c = g k (f b) :=
      congrArg (e k).symm (Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right hk h'))
    rw [AlgHom.comp_apply,eq n le_rfl,gf,eq m le,gf]
    rfl
  let G := AdicCompletion.liftAlgHom IB g coh
  have Gval (n : ℕ) (c : C) : evalₐ IB n (G c) = g n c :=
    evalₐ_liftAlgHom _ _ _ _ _
  have inj : Function.Injective G := by
    intro x y h
    apply of_injective IC C
    apply ext_evalₐ
    intro n
    rw [evalₐ_of,evalₐ_of]
    apply (e n).symm.injective
    exact (Gval n x).symm.trans ((congrArg (evalₐ IB n) h).trans (Gval n y))
  have onto : Function.Surjective G := by
    intro x
    obtain ⟨a,rfl⟩ := mk_surjective IB B x
    have cauchy : ∀ {m n : ℕ}, m ≤ n →
        f (a.val m) ≡ f (a.val n) [SMOD (IC ^ m • ⊤ : Ideal C)] := by
      intro m n le
      have h := congrArg (e m) (AdicCompletion.Ideal.mk_eq_mk IB le a).symm
      rw [he,he,Ideal.Quotient.eq] at h
      simpa only [SModEq.sub_mem, smul_eq_mul,Ideal.mul_top] using h
    obtain ⟨L,hL⟩ := IsPrecomplete.prec' (I:=IC) (fun n => f (a.val n)) cauchy
    refine ⟨L,ext_evalₐ fun n => ?_⟩
    rw [Gval,evalₐ_mk,← gf]
    apply congrArg (e n).symm
    apply Eq.symm
    apply Ideal.Quotient.eq.mpr
    simpa only [SModEq.sub_mem, smul_eq_mul,Ideal.mul_top] using hL n
  let E := AlgEquiv.ofBijective G ⟨inj,onto⟩
  refine ⟨E.symm,fun b => E.symm_apply_eq.mpr ?_⟩
  apply ext_evalₐ
  intro n
  change evalₐ IB n (of IB B b) = evalₐ IB n (G (f b))
  rw [evalₐ_of,Gval,gf]

end Mathieu.LocalTails.Affine
