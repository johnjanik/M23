import M23.Wewers.GlobalStalkRadical
import M23.Wewers.GlobalStalkTail

/-! There are no further points over the crossing. The closed points
are exactly the stalk ideals of the given orbit, indexed without
multiplicity by the central components. This concerns the underlying
points, not the lengths of the nonreduced scheme-theoretic fibre. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}

theorem mem_stalk_iff (b : M23) (x : p.chart F) :
    x ∈ p.stalk F b ↔ p.tailValue F b x.val.2 = 0 := by
  change p.germ F b x ∈ IsLocalRing.maximalIdeal _ ↔ _
  rw [Marking.LocalPair.maximal,← p.germ_equal F b x]
  rfl

theorem stalk_comap (b : M23) :
    p.stalk F b = (RingHom.ker (p.tailValue F b)).comap (p.tailRestrict F) :=
  Ideal.ext fun x => mem_stalk_iff b x

theorem Aligned.stalk_eq (h : p.Aligned P H F) (a b : M23) :
    p.stalk F a = p.stalk F b ↔ (QuotientGroup.mk a : Centre) = QuotientGroup.mk b := by
  rw [stalk_comap,stalk_comap,h.equal_iff a b |>.symm]
  exact (Ideal.comap_injective_of_surjective _ h.tail_surj).eq_iff

theorem Aligned.node_fibre (h : p.Aligned P H F)
    {l : cross k →+* p.chart F}
    (he : ∀ x, (l x).val = (fun _ => polyPower k (left k x),Affine.toDisk i k (right k x)))
    (J : Ideal (p.chart F)) [hp : J.IsPrime] :
    l (leftAxis k) ∈ J ∧ l (rightAxis k) ∈ J ↔ ∃ b : M23, J = p.stalk F b := by
  let f := p.tailRestrict F
  have hl : f (l (leftAxis k)) = 0 := by
    change (l _).val.2 = _
    rw [he]
    exact map_zero (Affine.toDisk i k)
  have hr : f (l (rightAxis k)) = tailAxis i k := by
    change (l _).val.2 = _
    rw [he];rfl
  have hu (b) : ((l (leftAxis k)).val.1 b).val = RatFunc.X^253 := by
    rw [he];exact power_X k
  constructor
  · rintro ⟨h₁,h₂⟩
    have hk : RingHom.ker f ≤ J := by
      intro x hx
      apply hp.mem_of_pow_mem 254
      exact J.mem_of_dvd (h.kill_central hu x hx) h₁
    have hj : (J.map f).IsPrime := Ideal.map_isPrime_of_surjective h.tail_surj hk
    obtain ⟨b,hb⟩ := p.tailAxis_fibre F (J.map f) (hr ▸ Ideal.mem_map_of_mem f h₂)
    refine ⟨b,?_⟩
    rw [stalk_comap,← hb,Ideal.comap_map_of_surjective _ h.tail_surj]
    exact (sup_eq_left.mpr hk).symm
  rintro ⟨b,hb⟩
  rw [hb,mem_stalk_iff,mem_stalk_iff]
  change p.tailValue F b (f _) = 0 ∧ p.tailValue F b (f _) = 0
  rw [hl,hr,map_zero,p.tailAxis_zero,and_self]

theorem node_translate (a b : M23) :
    (p.stalk F (a*b)).comap (p.chartAction F a) = p.stalk F b := by
  ext x
  change p.germ F (a*b) (p.chartAction F a x) ∈ IsLocalRing.maximalIdeal _ ↔
    p.germ F b x ∈ IsLocalRing.maximalIdeal _
  rw [germ_translate]

end Mathieu.LocalTails.Tail.InfinityChart
