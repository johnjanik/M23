import M23.Wewers.GlobalStalk
import M23.Wewers.IntegralSpecialAtlas

/-! Killing the base parameter on the central lines kills their
vanishing functions up to nilpotents. Thus any prime of the crossing
chart over the node descends to the affine tail. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity IsLocalRing
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}
local notation "D" => Affine.disk i k

def tailRestrict (p : i.InfinityChart k) (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23) :
    p.chart F →+* D := (RingHom.snd _ _).comp (p.chart F).subtype

theorem Aligned.tail_surj (h : p.Aligned P H F) : Function.Surjective (p.tailRestrict F) := by
  obtain ⟨r,hr⟩ := representatives
  intro d
  let s : Centre → A := fun c => ⟨_,scalarLine_mem (p.tailValue F (r c) d)⟩
  obtain ⟨z,_,ht⟩ := h.extend_functions r hr s d (fun _ => scalarLine_val _)
  exact ⟨z,ht⟩

omit [CharP k 23] in
private theorem polynomial_zero (z : A) (h : valueAt (atZero k) (onLine k z) = 0) :
    ∃ a : A, RatFunc.X * a.val = z.val := by
  obtain ⟨f,he⟩ := polynomial_reg z
  have e : localSeries (atZero k) (onLine k z) = ↑f :=
    inc_inj k ((inc_localSeries _ _).trans he)
  change PowerSeries.constantCoeff (localSeries _ _) = 0 at h
  rw [e,Polynomial.constantCoeff_coe] at h
  have hd : Polynomial.X ∣ f := Polynomial.X_dvd_iff.mpr h
  obtain ⟨a,ha⟩ := hd
  let m := algebraMap (Polynomial k) (RatFunc k)
  have hm : m a ∈ A := by
    unfold m
    rw [← RatFunc.aeval_X_left_eq_algebraMap]
    exact Polynomial.aeval_mem_adjoin_singleton _ _
  refine ⟨⟨_,hm⟩,(atZero k).injective ?_⟩
  change atZero k (RatFunc.X*m a) = _
  unfold m
  rw [he,ha,map_mul,atZero_X,atZero_poly,Polynomial.coe_mul,Polynomial.coe_X,map_mul]

theorem Aligned.kill_central (h : p.Aligned P H F) {u : p.chart F}
    (hu : ∀ b, (u.val.1 b).val = RatFunc.X^253)
    (x : p.chart F) (hx : x.val.2 = 0) : u ∣ x^254 := by
  obtain ⟨r,hr⟩ := representatives
  have zero (c : Centre) : valueAt (atZero k) (onLine k (x.val.1 (r c))) = 0 := by
    rw [germ_equal p F (r c) x,hx,map_zero]
  choose a ha using fun c => polynomial_zero _ (zero c)
  let s : Centre → A := fun c => x.val.1 (r c) * (a c)^253
  have hs (c : Centre) : valueAt (atZero k) (onLine k (s c)) = p.tailValue F (r c) 0 := by
    unfold s
    rw [map_mul,map_mul,zero,zero_mul,map_zero]
  obtain ⟨y,hy,ht⟩ := h.extend_functions r hr s 0 hs
  refine ⟨y,h.determine r hr ?_ ?_⟩
  · intro c
    change (x.val.1 (r c)).val ^ 254 = (u.val.1 (r c)).val * (y.val.1 (r c)).val
    rw [hu,hy]
    change _ = RatFunc.X^253 * ((x.val.1 (r c)).val * (a c).val^253)
    rw [mul_left_comm,← mul_pow,ha,pow_succ' _ 253]
  · change x.val.2 ^ 254 = u.val.2 * y.val.2
    rw [hx,ht,zero_pow (by decide : 254 ≠ 0),mul_zero]

end Mathieu.LocalTails.Tail.InfinityChart
