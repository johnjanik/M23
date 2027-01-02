import M23.Wewers.IntegralFunctions
import M23.Wewers.IntegralEvaluation
import M23.Wewers.IntegralMatchLocalMap

/-! Semilocal functions at both orbits of nodes. Use one rational function
on each tail, and one per translate of the common centre. Matching is
imposed simultaneously on every translate, before completion. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)
local notation "K" => RatFunc k

def Matching (a : M23 → K) (t : i.Closure k) : Prop :=
  ∃ y : p.regularNodes F, ∀ b : M23,
    atZero k (a b) = inc k (Node.left (y.val.val b)) ∧
    p.v (F.symm b⁻¹ t) = inc k (Node.right (y.val.val b))

theorem translate_matching {a : M23 → K} {t : i.Closure k} (ha : p.Matching F a t) (g : M23) :
    p.Matching F (fun b => a (g⁻¹*b)) (F.symm g t) := by
  obtain ⟨y,hy⟩ := ha
  refine ⟨p.regularAction F g y,fun b => ?_⟩
  obtain ⟨l,r⟩ := hy (g⁻¹*b)
  rw [mul_inv_rev,inv_inv,map_mul,AlgEquiv.mul_apply] at r
  exact ⟨l,r⟩

theorem match_one : p.Matching F (fun _ => 1) 1 :=
  ⟨1,fun b => by change atZero k 1 = inc k (Node.left 1) ∧ p.v (F.symm b⁻¹ 1) = inc k (Node.right 1); simp⟩
theorem match_zero : p.Matching F (fun _ => 0) 0 :=
  ⟨0,fun b => by change atZero k 0 = inc k (Node.left 0) ∧ p.v (F.symm b⁻¹ 0) = inc k (Node.right 0); simp⟩

variable {a b : M23 → RatFunc k} {s t : i.Closure k}
theorem match_add (ha : p.Matching F a s) (hb : p.Matching F b t) :
    p.Matching F (fun g => a g + b g) (s+t) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine ⟨x+y,fun g => ?_⟩
  change atZero k (a g + b g) = inc k (Node.left (x.val.val g + y.val.val g)) ∧
    p.v (F.symm g⁻¹ (s+t)) = inc k (Node.right (x.val.val g + y.val.val g))
  simp only [and_self,map_add,(hx g).1,(hx g).2,(hy g).1,(hy g).2]

theorem match_mul (ha : p.Matching F a s) (hb : p.Matching F b t) :
    p.Matching F (fun g => a g * b g) (s*t) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  refine ⟨x*y,fun g => ?_⟩
  change atZero k (a g * b g) = inc k (Node.left (x.val.val g * y.val.val g)) ∧
    p.v (F.symm g⁻¹ (s*t)) = inc k (Node.right (x.val.val g * y.val.val g))
  simp only [and_self,map_mul,(hx g).1,(hx g).2,(hy g).1,(hy g).2]

theorem match_neg (ha : p.Matching F a s) :
    p.Matching F (fun g => -a g) (-s) := by
  obtain ⟨x,hx⟩ := ha
  refine ⟨-x,fun g => ?_⟩
  change atZero k (-a g) = inc k (Node.left (-x.val.val g)) ∧ p.v (F.symm g⁻¹ (-s)) = inc k (Node.right (-x.val.val g))
  simp only [and_self,map_neg,(hx g).1,(hx g).2]

abbrev baseNode (k : Type) [Field k] := LocalPair (atZero k) (atZero k)
def baseFunctions (k : Type) [Field k] : baseNode k →+* RatFunc k × RatFunc k :=
  let v := atZero k
  ((valuationSubring v).subtype.comp (LocalPair.L v v)).prod
    ((valuationSubring v).subtype.comp (LocalPair.R v v))

variable {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)} {p F}

theorem Aligned.matches (h : p.Aligned P H F) (a c : K)
    (hr : (a,c) ∈ (baseFunctions k).range) :
    p.Matching F (fun _ => power k a) (algebraMap K (i.Closure k) (invert k c)) := by
  obtain ⟨q,hq,l,he,_,hl,hr',_⟩ := h.regular_map
  obtain ⟨x,hx⟩ := hr
  let v := atZero k
  let y := LocalPair.expand v v x
  have ey : atZero k a = inc k (Node.left y) := by
    rw [← show ((baseFunctions k) x).1 = a from congrArg Prod.fst hx]
    exact (inc_localSeries v (LocalPair.L v v x)).symm
  have ez : atZero k c = inc k (Node.right y) := by
    rw [← show ((baseFunctions k) x).2 = c from congrArg Prod.snd hx]
    exact (inc_localSeries v (LocalPair.R v v x)).symm
  refine ⟨l x,fun b => ?_⟩
  rw [hl,hr',(F.symm b⁻¹).commutes,p.extendsBase]
  constructor
  · refine evaluate_sub (PowerSeries.order_X_pow 253) ((atZero k).comp (power k).toRingHom)
      ?_ ?_ a _ ey
    · change atZero k (power k RatFunc.X) = _
      rw [power_X,map_pow,atZero_X,map_pow]
    · intro d
      change atZero k (power k (RatFunc.C d)) = _
      rw [show power k (RatFunc.C d) = RatFunc.C d from (power k).commutes d,atZero_C]
  · refine evaluate_sub hq (p.base.comp (invert k).toRingEquiv.toRingHom) ?_ ?_ c _ ez
    · change p.base (invert k RatFunc.X) = _
      rw [invert_X,he]
    · intro d
      change p.base (invert k (RatFunc.C d)) = _
      rw [show invert k (RatFunc.C d) = RatFunc.C d from (invert k).commutes d,p.constants]

end Mathieu.LocalTails.Tail.InfinityChart
