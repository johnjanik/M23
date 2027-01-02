import M23.Wewers.GlobalStalkGerm
import M23.Wewers.IntegralStretch

/-! Exact gluing criterion for central polynomials and tail functions.
The only condition is equality of their values at the marked pairs. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity IsLocalRing
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}
local notation "D" => Affine.disk i k

omit [CharP k 23] in
private theorem stretch_mem {u : k} (hu : u ≠ 0) (x : A) : stretch hu x.val ∈ A := by
  have incl : (A).map (stretch hu) ≤ A := by
    rw [AlgHom.map_adjoin_singleton,stretch_X]
    exact Algebra.adjoin_singleton_le ((A).mul_mem ((A).algebraMap_mem _) (Algebra.self_mem_adjoin_singleton _ _))
  exact incl ⟨x.val,x.property,rfl⟩

theorem Aligned.extend_functions (h : p.Aligned P H F)
    (r : Centre → M23) (hr : ∀ c, QuotientGroup.mk (r c) = c)
    (s : Centre → A) (t : D)
    (e : ∀ c, valueAt (atZero k) (onLine k (s c)) = p.tailValue F (r c) t) :
    ∃ x : p.chart F, (∀ c, x.val.1 (r c) = s c) ∧ x.val.2 = t := by
  let w : Centre → p.localPair := fun c => ⟨(onLine k (s c),p.onTail F (r c) t),e c⟩
  obtain ⟨y,hy⟩ := (h.eval_bijective r hr).2 (fun c => p.localExpansion (w c))
  have yr (c : Centre) : y.val (r c) = p.localExpansion (w c) := congrFun hy c
  have yl (c : Centre) : atZero k (s c).val = inc k (Node.left (y.val (r c))) := by
    rw [yr]
    exact (inc_localSeries _ (onLine k (s c))).symm
  have yt (c : Centre) : p.v (F.symm (r c)⁻¹ t.val) = inc k (Node.right (y.val (r c))) := by
    rw [yr]
    exact (inc_localSeries _ (p.onTail F (r c) t)).symm
  have reg (b : M23) : (∃ a : A, atZero k a.val = inc k (Node.left (y.val b))) ∧
      p.v (F.symm b⁻¹ t.val) = inc k (Node.right (y.val b)) := by
    let c : Centre := QuotientGroup.mk b
    let d : inertia := ⟨(r c)⁻¹*b,QuotientGroup.eq.mp (hr c)⟩
    have de : r c * F (h.pull d).val = b := by
      rw [h.pull_val,F.apply_symm_apply]
      exact mul_inv_cancel_left _ _
    have ey := y.property (r c) (h.pull d)
    rw [de] at ey
    rw [ey,p.nodeAction_right]
    constructor
    · change ∃ a : A, atZero k a.val = inc k
        (PowerSeries.rescale (p.character (h.pull d)⁻¹⁻¹) (Node.left (y.val (r c))))
      rw [inv_inv]
      exact ⟨⟨_,stretch_mem (h.nonzero d) (s c)⟩,
        stretch_series (h.nonzero d) _ (s c).property _ (yl c)⟩
    · rw [← (p.localAction_extends (h.pull d)⁻¹).2 _ _ (yt c)]
      have ee : F.symm b⁻¹ = ((h.pull d)⁻¹).val * F.symm (r c)⁻¹ := by
        conv_lhs => rw [← de,mul_inv_rev,map_mul,map_inv,F.symm_apply_apply]
        rfl
      rw [ee,AlgEquiv.mul_apply]
  choose a ha using fun b => (reg b).1
  have ry : y ∈ p.regularNodes F := by
    intro b
    exact (LocalPair.range _ _ _).mpr ⟨⟨_,ha b⟩,⟨_,(reg b).2⟩⟩
  have hm : p.Matching F (fun b => (a b).val) t.val :=
    ⟨⟨y,ry⟩,fun b => ⟨ha b,(reg b).2⟩⟩
  refine ⟨⟨(a,t),hm⟩,fun c => ?_,rfl⟩
  exact Subtype.ext ((atZero k).injective ((ha _).trans (yl c).symm))

theorem representatives_at (b : M23) :
    ∃ r : Centre → M23, (∀ c, QuotientGroup.mk (r c) = c) ∧ r (QuotientGroup.mk b) = b := by
  classical
  let C : Centre := QuotientGroup.mk b
  refine ⟨fun c => if c = C then b else c.out,?_,ite_eq_left rfl⟩
  intro c
  dsimp only
  split
  · exact ‹c = C›.symm
  · exact Quotient.out_eq' _

end Mathieu.LocalTails.Tail.InfinityChart
