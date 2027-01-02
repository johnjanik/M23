import M23.Wewers.IntegralNodeFibre

/-! Extend an actual local map of node charts to the completions. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open AdicCompletion IsLocalRing

theorem extend {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} (J : Ideal B)
    [IsAdicComplete J B] (f : A →+* B) (hf : ∀ a ∈ I, f a ∈ J) :
    ∃ g : AdicCompletion I A →+* B, ∀ a, g (of I A a) = f a := by
  have H (n : ℕ) : (I^n).map f ≤ J^n := by
    rw [Ideal.map_pow]
    have h : I.map f ≤ J := Ideal.map_le_iff_le_comap.mpr hf
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ];exact Ideal.mul_mono ih h
  let F (n : ℕ) := Ideal.Quotient.lift (I^n) ((Ideal.Quotient.mk (J^n)).comp f)
    (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.map_le_iff_le_comap.mp (H n) ha))
  let G (n : ℕ) := (F n).comp (evalₐ I n).toRingHom
  have hg : ∀ {m n : ℕ} (h : m ≤ n), (Ideal.Quotient.factorPow J h).comp (G n) = G m := by
    intro m n h
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := mk_surjective I A x
    change Ideal.Quotient.factorPow J h (F n (evalₐ I n (mk I A a))) = F m (evalₐ I m (mk I A a))
    rw [evalₐ_mk,evalₐ_mk,← AdicCompletion.Ideal.mk_eq_mk I h a]
    rfl
  refine ⟨(ofAlgEquiv J).symm.toRingEquiv.toRingHom.comp (liftRingHom J G hg),fun a => ?_⟩
  change (ofAlgEquiv J).symm _ = _
  apply (ofAlgEquiv J).symm_apply_eq.mpr
  apply ext_evalₐ
  intro n
  change evalₐ J n (liftRingHom J G hg (of I A a)) = evalₐ J n (of J B (f a))
  rw [evalₐ_liftRingHom,evalₐ_of]
  change F n (evalₐ I n (of I A a)) = _
  rw [evalₐ_of]
  rfl

variable {R : Type} [CommRing R] [IsLocalRing R] (c : R) (hc : ¬ IsUnit c)
abbrev img := algebraMap (Chart c) (Hat c hc)
def coeff : R →+* Hat c hc := (img c hc).comp (algebraMap R (Chart c))

theorem reduce_coeff (a : R) : completedResidue c hc (coeff c hc a) = residue R a :=
  (completedResidue_of c hc _).trans ((origin c hc).commutes a)

theorem surj : Function.Surjective (completedResidue c hc) := by
  intro b
  obtain ⟨a,rfl⟩ := residue_surjective b
  exact ⟨_,reduce_coeff c hc a⟩

theorem prod : img c hc (u c) * img c hc (v c) = coeff c hc c := by
  rw [← map_mul,uv]
  rfl

variable [IsNoetherianRing R]

theorem node_map (d : R) (hd : ¬ IsUnit d) (a b : Hat c hc)
    (ha : completedResidue c hc a = 0) (hb : completedResidue c hc b = 0)
    (hab : a*b = coeff c hc d) :
    ∃ g : Hat d hd →+* Hat c hc, g (img d hd (u d)) = a ∧ g (img d hd (v d)) = b ∧
      ∀ r : R, g (coeff d hd r) = coeff c hc r := by
  let := (coeff c hc).toAlgebra
  let f : Chart d →ₐ[R] Hat c hc := point d a b hab
  let e : Hat c hc →ₐ[R] ResidueField R :=
    { (completedResidue c hc) with commutes' := reduce_coeff c hc }
  have eq : e.comp f = origin d hd := by
    apply IntegralNode.ext
    · rw [AlgHom.comp_apply,origin_u,show f = _ from rfl,point_u]
      exact ha
    · rw [AlgHom.comp_apply,origin_v,show f = _ from rfl,point_v]
      exact hb
  let := complete c hc
  obtain ⟨g,hg⟩ := extend (I := nodeIdeal d hd) (RingHom.ker (completedResidue c hc))
    f.toRingHom (fun x hx => (DFunLike.congr_fun eq x).trans (show origin d hd x = 0 from hx))
  exact ⟨g,(hg _).trans (point_u _ _ _ _),(hg _).trans (point_v _ _ _ _),
    fun r => (hg _).trans (f.commutes r)⟩

end Mathieu.LocalTails.IntegralNode
