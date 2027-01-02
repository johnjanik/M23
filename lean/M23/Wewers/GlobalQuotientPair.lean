import M23.Wewers.GlobalQuotientAxis
import M23.Wewers.GlobalQuotientTail

/-! The affine fixed ring, including the common residue condition at
the attaching point. These comparisons are inside the component fields. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails
open Marking Infinity
namespace Marking
open PowerSeries
variable {k : Type} [Field k]
local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}
local notation "B" => Algebra.adjoin k {(RatFunc.X : RatFunc k)^11}

def axisValue (k : Type) [Field k] :
    Algebra.adjoin k {(RatFunc.X : RatFunc k)} →+* k :=
  (valueAt (atZero k)).comp (onLine k)

theorem origin_power (a : A) : axisValue k (polyPower k a) = axisValue k a := by
  let z := localSeries (atZero k) (onLine k a)
  have h : atZero k (power k a.val) =
      inc k (Infinity.sub (by decide) (order_X_pow 253) z) := by
    refine evaluate_sub (order_X_pow 253) ((atZero k).comp (power k).toRingHom)
      ?_ ?_ a.val z (inc_localSeries _ (onLine k a)).symm
    · change atZero k (power k RatFunc.X) = _
      rw [power_X,map_pow,atZero_X,map_pow]
    · intro d
      change atZero k (power k (RatFunc.C d)) = _
      rw [show power k (RatFunc.C d) = RatFunc.C d from (power k).commutes d,atZero_C]
  have e : localSeries (atZero k) (onLine k (polyPower k a)) =
      Infinity.sub (by decide) (order_X_pow 253) z := inc_inj k ((inc_localSeries _ _).trans h)
  change constantCoeff (localSeries _ _) = constantCoeff z
  rw [e,Node.preserves_sub]

theorem scaled_fixed {u : k} (hu : u^11 = 1) (a : A) (ha : a.val ∈ B) :
    rescale u (localSeries (atZero k) (onLine k a)) = localSeries (atZero k) (onLine k a) := by
  have H (z : RatFunc k) (hz : z ∈ B) : ∃ t, atZero k z = inc k t ∧ rescale u t = t := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = RatFunc.X^11 := hx
      refine ⟨X^11,by rw [map_pow,atZero_X,map_pow],?_⟩
      rw [map_pow,rescale_X,mul_pow,← map_pow,hu,map_one,one_mul]
    | algebraMap r =>
      refine ⟨C r,atZero_C r,?_⟩
      apply PowerSeries.ext
      intro n
      rw [coeff_rescale,coeff_C]
      split
      · subst n; rw [pow_zero,one_mul]
      · rw [mul_zero]
    | add x y _ _ hx hy =>
      obtain ⟨s,hs,es⟩ := hx
      obtain ⟨t,ht,et⟩ := hy
      exact ⟨s+t,by rw [map_add,hs,ht,map_add],by rw [map_add,es,et]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨s,hs,es⟩ := hx
      obtain ⟨t,ht,et⟩ := hy
      exact ⟨s*t,by rw [map_mul,hs,ht,map_mul],by rw [map_mul,es,et]⟩
  obtain ⟨t,ht,et⟩ := H _ ha
  rwa [show localSeries (atZero k) (onLine k a) = t from inc_inj k ((inc_localSeries _ _).trans ht)]

end Marking

namespace Tail.InfinityChart
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)
local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}
local notation "B" => Algebra.adjoin k {(RatFunc.X : RatFunc k)^11}

theorem chart_fixed (x : p.chart F) :
    (∀ g, p.chartAction F g x = x) ↔
    ∃ a b : A, a.val ∈ B ∧ x.val = (fun _ => a,Affine.toDisk i k b) := by
  constructor
  · intro hx
    have hc (c : M23) : x.val.1 c = x.val.1 1 := by
      have h : x.val.1 (c⁻¹*c) = x.val.1 c := congrArg (fun y : p.chart F => y.val.1 c) (hx c)
      rwa [inv_mul_cancel,eq_comm] at h
    obtain ⟨b,hb⟩ := Affine.invariant_disk x.val.2 (fun g => by
      have h : F.symm (F g) x.val.2.val = x.val.2.val :=
        congrArg (fun y : p.chart F => y.val.2.val) (hx (F g))
      rwa [F.symm_apply_apply] at h)
    refine ⟨x.val.1 1,b,?_,Prod.ext (funext hc) hb.symm⟩
    obtain ⟨d,hd⟩ := (p.character_range 2).mpr Central.primitive_two.pow_eq_one
    have e := congrArg Node.left (p.germ_action F 1 d⁻¹ x)
    rw [inv_inv,nodeAction_left,hd] at e
    change localSeries (atZero k) (onLine k (x.val.1 _)) =
      PowerSeries.rescale _ (localSeries (atZero k) (onLine k (x.val.1 1))) at e
    rw [hc] at e
    exact central_fixed Central.primitive_two.inv _ e.symm
  rintro ⟨a,b,_,e⟩ g
  apply Subtype.ext
  refine Prod.ext (funext fun c => ?_) (Subtype.ext ?_)
  · change x.val.1 (g⁻¹*c) = x.val.1 c
    rw [e]
  · change F.symm g x.val.2.val = x.val.2.val
    rw [e]
    exact (F.symm g).commutes _

variable {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)} {p F}

theorem Aligned.tail_origin (h : p.Aligned P H F) (b : A) :
    p.tailValue F 1 (Affine.toDisk i k b) = axisValue k b := by
  obtain ⟨l,_,_,he,_⟩ := h.finite_chart
  have e := p.germ_equal F 1 (l (diagonal k b))
  rw [he] at e
  exact e.symm.trans (origin_power b)

theorem Aligned.invariant_pair (h : p.Aligned P H F) (a b : A) (ha : a.val ∈ B) :
    (fun _ => a,Affine.toDisk i k b) ∈ p.chart F ↔ axisValue k a = axisValue k b := by
  constructor
  · intro hx
    exact (p.germ_equal F 1 ⟨_,hx⟩).trans (h.tail_origin b)
  intro he
  let t := p.onTail F 1 (Affine.toDisk i k b)
  let z : p.localPair := ⟨(onLine k a,t),he.trans (h.tail_origin b).symm⟩
  let y := p.localExpansion z
  have hy : p.v (Affine.toDisk i k b).val = inc k (Node.right y) := by
    have ht : t.val = (Affine.toDisk i k b).val := by
      change F.symm (1 : M23)⁻¹ _ = _
      rw [inv_one,map_one]; rfl
    rw [← ht]
    exact (inc_localSeries _ _).symm
  have hy' (d : p.D) : y = p.nodeAction d⁻¹ y := by
    apply Node.ext
    · rw [nodeAction_left]
      exact (scaled_fixed (by rw [inv_pow,(p.character_spec d⁻¹).1,inv_one]) a ha).symm
    · rw [nodeAction_right]
      have e := (p.localAction_extends d⁻¹).2 _ _ hy
      rw [Affine.toDisk_val,(d⁻¹).val.commutes] at e
      exact inc_inj k (hy.symm.trans e)
  let f : p.inducedNodes F := ⟨fun _ => y,fun _ d => hy' d⟩
  let r : p.regularNodes F := ⟨f,fun _ => ⟨z,rfl⟩⟩
  refine ⟨r,fun c => ⟨(inc_localSeries _ (onLine k a)).symm,?_⟩⟩
  change p.v (F.symm c⁻¹ (Affine.toDisk i k b).val) = inc k (Node.right y)
  rw [← hy,Affine.toDisk_val,(F.symm c⁻¹).commutes]

end Tail.InfinityChart
end Mathieu.LocalTails
