import M23.Wewers.GlobalRegularComponents

/-! Closed points away from the marked fibre lie on a unique smooth
branch. The supporting functions on the central components add up to
the pullback of the target axis. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}

def centreRestrict (p : i.InfinityChart k) (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)
    (b : M23) : p.chart F →+* A :=
  (Pi.evalRingHom (fun _ : M23 => ↥A) b).comp ((RingHom.fst _ _).comp (p.chart F).subtype)

theorem Aligned.centre_surj (h : p.Aligned P H F) (b : M23) :
    Function.Surjective (p.centreRestrict F b) := by
  intro a
  let u := valueAt (atZero k) (onLine k a)
  let z : p.localPair := ⟨(onLine k a,p.scalarTail u),(p.scalarTail_val _).symm⟩
  obtain ⟨x,hx⟩ := h.extend_one b z a.property (p.scalarTail_mem u)
  exact ⟨x,Subtype.ext (congrArg (fun y : p.localPair => y.val.1.val) hx)⟩

private theorem component_sum {R S α : Type} [CommRing R] [CommRing S] [Fintype α]
    (f : R →+* S) (a : α → R) : f (∑ i, a i) = ∑ i, f (a i) := map_sum f _ _

theorem Aligned.regular_centre (h : p.Aligned P H F)
    (J : Ideal (p.chart F)) [J.IsMaximal] {u : p.chart F} (hu : u ∉ J) (hz : u.val.2 = 0) :
    DiscreteStalk J := by
  classical
  let := Fintype.ofFinite Centre
  obtain ⟨r,hr⟩ := representatives
  let s : Centre → Centre → A := fun a c => if a = c then u.val.1 (r c) else 0
  have comp (a c : Centre) :
      valueAt (atZero k) (onLine k (s a c)) = p.tailValue F (r c) 0 := by
    unfold s
    split
    · rw [germ_equal,hz]
    · rw [map_zero,map_zero,map_zero]
  choose d hd ht using fun a => h.extend_functions r hr (s a) 0 (comp a)
  have e : ∑ a, d a = u := by
    apply h.determine r hr
    · intro c
      apply congrArg Subtype.val
      change p.centreRestrict F (r c) (∑ a, d a) = _
      rw [component_sum]
      change ∑ a, (d a).val.1 (r c) = _
      simp only [hd,s,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    · change p.tailRestrict F (∑ a, d a) = _
      rw [component_sum,hz]
      change ∑ a, (d a).val.2 = _
      simp only [ht,Finset.sum_const_zero]
  obtain ⟨a,ha⟩ : ∃ a, d a ∉ J := by
    by_contra! hh
    exact hu (e ▸ J.sum_mem (fun b _ => hh b))
  apply regular_away _ (h.centre_surj (r a)) (regular_line k) J ha
  intro x y hxy
  change x.val.1 (r a) = y.val.1 (r a) at hxy
  apply h.determine r hr
  · intro c
    apply congrArg Subtype.val
    change (d a).val.1 (r c)*x.val.1 (r c) = (d a).val.1 (r c)*y.val.1 (r c)
    rw [hd]
    by_cases hc : a = c
    · rw [← hc,hxy]
    · rw [show s a c = 0 from ite_eq_right hc,zero_mul,zero_mul]
  · change (d a).val.2*x.val.2 = (d a).val.2*y.val.2
    rw [ht,zero_mul,zero_mul]

theorem Aligned.regular_tail (h : p.Aligned P H F)
    (J : Ideal (p.chart F)) [J.IsMaximal] {v : p.chart F} (hv : v ∉ J) (hz : v.val.1 = 0) :
    DiscreteStalk J := by
  have hr : RegularClosed (Affine.disk i k) := regular_normalization (invert k) F
  apply regular_away _ h.tail_surj hr J hv
  intro x y e
  change x.val.2 = y.val.2 at e
  apply Subtype.ext
  change (v.val.1*x.val.1,v.val.2*x.val.2) = (v.val.1*y.val.1,v.val.2*y.val.2)
  rw [hz,e,zero_mul,zero_mul]

end Mathieu.LocalTails.Tail.InfinityChart
