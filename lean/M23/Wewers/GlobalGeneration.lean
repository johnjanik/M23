import M23.Wewers.GlobalCompare
import M23.Wewers.IntegralNormalization

/-! Recover enough integral parameters to generate the completed node
over the completed target by Nakayama's lemma. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open IsLocalRing
variable {A B k : Type} [CommRing A] [CommRing B] [Field k]
    (φ : B →+* k) [IsAdicComplete (RingHom.ker φ) B]
    (C : Subring B)

theorem subring_radical [Module.Finite C B] (hs : Function.Surjective φ) :
    RingHom.ker (φ.comp (C).subtype) ≤ Ring.jacobson C := by
  intro x hx
  change φ (x : B) = 0 at hx
  apply Ring.mem_jacobson_iff.mpr
  intro y
  let a := x*y+1
  have ha : φ (a : B) ≠ 0 := by
    change φ ((x : B)*y+1) ≠ 0
    rw [map_add,map_mul,hx,zero_mul,zero_add,map_one]
    exact one_ne_zero
  exact isUnit_of_map_unit (algebraMap C B) a (Central.chart_unit φ hs ha)

theorem subring_generation (g : A →+* B) (hf : g.Finite) (hs : Function.Surjective (φ.comp g))
    (hg : ∀ r, g r ∈ C)
    (hm : RingHom.ker φ ≤ (RingHom.ker (φ.comp (C).subtype)).map (C).subtype) :
    C = ⊤ := by
  let I := RingHom.ker (φ.comp (C).subtype)
  let N := LinearMap.range (Algebra.ofId C B).toLinearMap
  have hf' : (C).subtype.Finite :=
    RingHom.Finite.of_comp_finite (f := g.codRestrict C hg) hf
  have : Module.Finite C B := hf'
  have h : (⊤ : Submodule C B) ≤ N := by
    apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (subring_radical φ C (Function.Surjective.of_comp hs))
    rw [Ideal.smul_top_eq_map]
    intro y _
    obtain ⟨r,hr⟩ := hs (φ y)
    refine Submodule.mem_sup.mpr ⟨g r,⟨⟨g r,hg r⟩,rfl⟩,y-g r,hm ?_,by abel⟩
    change φ _ = 0
    rw [map_sub,← show φ (g r) = φ y from hr,sub_self]
  apply top_unique
  intro b _
  obtain ⟨z,hz⟩ := h (show b ∈ (⊤ : Submodule C B) from Submodule.mem_top)
  exact (show (z : B) = b from hz) ▸ z.property

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {c d : R} {hc : ¬ IsUnit c} {hd : ¬ IsUnit d} [IsDomain (Hat c hc)]
local notation "ι" => algebraMap (Hat c hc) (FractionRing (Hat c hc))

theorem global_generation (i : Tail) (g : Hat d hd →+* Hat c hc) (hf : g.Finite)
    (hg : ∀ r, g (coeff d hd r) = coeff c hc r)
    {Z W : Hat c hc} (hw : Z*W = 1) (hp : img c hc (u c)*img c hc (v c) ≠ 0)
    {E : Type} [Field E] (σ : E →+* FractionRing (Hat c hc))
    (ht : ι (coeff c hc c) ∈ σ.fieldRange)
    (hx : ι (img c hc (u c)^23*Z) ∈ σ.fieldRange)
    (hy : ι (1+img c hc (u c)^i.conductor) ∈ σ.fieldRange) :
    Global.Generates g σ := by
  intro M hM hσ
  have H (r : R) : coeff c hc r ∈ M := hg r ▸ hM (coeff d hd r)
  let φ := completedResidue c hc
  have hs : Function.Surjective (φ.comp g) := by
    intro x
    obtain ⟨r,rfl⟩ := residue_surjective x
    exact ⟨coeff d hd r,by rw [RingHom.comp_apply,hg];exact reduce_coeff c hc r⟩
  have := complete c hc
  apply subring_generation φ M g hf hs hM
  let J := (RingHom.ker (φ.comp M.subtype)).map M.subtype
  have inc (x) (h : x ∈ M) (e : φ x = 0) : x ∈ J :=
    Ideal.mem_map_of_mem M.subtype (show (⟨x,h⟩ : M) ∈ RingHom.ker (φ.comp M.subtype) from e)
  obtain ⟨n,ha,ht⟩ := parameters i hp hw σ.fieldRange (by rw [prod]; exact ht) hx hy
  apply generators J
  · intro r hr
    exact inc _ (H r) ((reduce_coeff c hc r).trans ((residue_eq_zero_iff r).mpr hr))
  · have h := J.mul_mem_right (Z^n) (inc _ (hσ _ ha) (by
      unfold φ; rw [map_mul,completedResidue_of,origin_u,zero_mul]))
    rwa [mul_assoc,← mul_pow,mul_comm W,hw,one_pow,mul_one] at h
  · have h := J.mul_mem_right (W^n) (inc _ (hσ _ ht) (by
      unfold φ; rw [map_mul,completedResidue_of,origin_v,zero_mul]))
    rwa [mul_assoc,← mul_pow,hw,one_pow,mul_one] at h

end Mathieu.LocalTails.IntegralNode
