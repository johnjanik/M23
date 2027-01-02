import M23.Wewers.IntegralBirational
import M23.Wewers.IntegralFiniteMap
import M23.Wewers.IntegralNodeCover

/-! Recover both parameters up to units from the Kummer coordinates.
The second is obtained using the nonzero smoothing parameter. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.IntegralNode
open IsLocalRing
section
variable {B : Type} [CommRing B] [IsDomain B]
local notation "ι" => algebraMap B (FractionRing B)

theorem parameters (i : Tail) {a t Z W : B} (ha : a*t ≠ 0) (hw : Z*W = 1)
    (L : Subfield (FractionRing B)) (ht : ι (a*t) ∈ L)
    (hx : ι (a^23*Z) ∈ L) (hy : ι (1+a^i.conductor) ∈ L) :
    ∃ n : ℕ, ι (a*W^n) ∈ L ∧ ι (t*Z^n) ∈ L := by
  obtain ⟨m,n,he⟩ := (show ∀ i : Tail, ∃ m n : Fin 24, m.val*i.conductor = 1+23*n.val by
    intro j; cases j <;> decide) i
  have h₁ := left_ne_zero_of_mul ha
  have h₂ := left_ne_zero_of_mul (show Z*W ≠ 0 by rw [hw]; exact one_ne_zero)
  have h₃ := right_ne_zero_of_mul (show Z*W ≠ 0 by rw [hw]; exact one_ne_zero)
  have hid : (a*W^n.val) * (a^23*Z)^n.val = (a^i.conductor)^m.val := by
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm i.conductor,he,pow_add,pow_one,
      mul_mul_mul_comm,← mul_pow,mul_comm W,hw,one_pow,mul_one]
  have hinj := IsFractionRing.injective B (FractionRing B)
  have hd : ι ((a^23*Z)^n.val) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ h₁) h₂))
  have hq : ι (a*W^n.val) ∈ L := by
    rw [← mul_div_cancel_right₀ (ι (a*W^n.val)) hd,← map_mul,hid,map_pow,map_pow ι (a^23*Z)]
    apply L.div_mem _ (L.pow_mem hx _)
    apply L.pow_mem
    simpa only [← map_one ι,← map_sub,add_sub_cancel_left] using L.sub_mem hy L.one_mem
  refine ⟨n.val,hq,?_⟩
  have hn : ι (a*W^n.val) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (mul_ne_zero h₁ (pow_ne_zero _ h₃))
  rw [← mul_div_cancel_right₀ (ι (t*Z^n.val)) hn,← map_mul,mul_mul_mul_comm,
    ← mul_pow,hw,one_pow,mul_one,mul_comm t]
  exact L.div_mem ht hq

end
variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {c d : R} {hc : ¬ IsUnit c} {hd : ¬ IsUnit d} [IsDomain (Hat c hc)]
local notation "ι" => algebraMap (Hat c hc) (FractionRing (Hat c hc))

theorem node_generation (i : Tail) (g : Hat d hd →+* Hat c hc) (hf : g.Finite)
    (hg : ∀ r, g (coeff d hd r) = coeff c hc r)
    {Z W : Hat c hc} (hw : Z*W = 1) (hp : img c hc (u c)*img c hc (v c) ≠ 0)
    (L : Subfield (FractionRing (Hat c hc))) (hL : ∀ r, ι (g r) ∈ L)
    (hx : ι (img c hc (u c)^23*Z) ∈ L) (hy : ι (1+img c hc (u c)^i.conductor) ∈ L) :
    L = ⊤ := by
  have H (r : R) : ι (coeff c hc r) ∈ L := hg r ▸ hL (coeff d hd r)
  let φ := completedResidue c hc
  have hs : Function.Surjective (φ.comp g) := by
    intro x
    obtain ⟨r,rfl⟩ := residue_surjective x
    exact ⟨coeff d hd r,by rw [RingHom.comp_apply,hg];exact reduce_coeff c hc r⟩
  have := complete c hc
  apply local_generation φ L g hf hs hL
  let C := L.toSubring.comap ι
  let J := (RingHom.ker (φ.comp C.subtype)).map C.subtype
  have inc (x) (h : ι x ∈ L) (e : φ x = 0) : x ∈ J :=
    Ideal.mem_map_of_mem C.subtype (show (⟨x,h⟩ : C) ∈ RingHom.ker (φ.comp C.subtype) from e)
  obtain ⟨n,ha,ht⟩ := parameters i hp hw L (by rw [prod]; exact H c) hx hy
  apply generators J
  · intro r hr
    exact inc _ (H r) ((reduce_coeff c hc r).trans ((residue_eq_zero_iff r).mpr hr))
  · have h := J.mul_mem_right (Z^n) (inc _ ha (by
      unfold φ; rw [map_mul,completedResidue_of,origin_u,zero_mul]))
    rwa [mul_assoc,← mul_pow,mul_comm W,hw,one_pow,mul_one] at h
  · have h := J.mul_mem_right (W^n) (inc _ ht (by
      unfold φ; rw [map_mul,completedResidue_of,origin_v,zero_mul]))
    rwa [mul_assoc,← mul_pow,hw,one_pow,mul_one] at h

end Mathieu.LocalTails.IntegralNode
