import M23.Wewers.InfinityUniform
import M23.Wewers.InfinityMoves
import M23.Wewers.InfinityDetection
import M23.Wewers.TailMonodromy
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
The decomposition group of the actual function field acts affinely
on the leading terms of the 23 reciprocal roots. A sheet image and
a scalar on the cotangent line determine a group element uniquely.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open PowerSeries Infinity
variable {i : Tail} {k : Type} [Field k] (p : i.InfinityChart k)
local notation "G" => AlgEquiv (RatFunc k) (Closure i k) (Closure i k)

abbrev D := decomposition (RatFunc k) p.v
abbrev act : G →* Equiv.Perm (Fin 23) := i.permutation k p.label
def coord (j : Fin 23) := (p.label.symm j).val⁻¹

theorem coord_apply (g : G) (j : Fin 23) :
    g (p.coord j) = p.coord (p.act g j) := by
  have e : p.act g j = p.label (g • p.label.symm j) := by
    have h := i.permutation_apply k p.label g (p.label.symm j)
    rw [p.label.apply_symm_apply] at h
    exact h
  rw [e,coord,coord,p.label.symm_apply_apply,map_inv₀]
  rfl

theorem constants_in_base (a : k) :
    ∃ b : RatFunc k, p.v (algebraMap (RatFunc k) (i.Closure k) b) = inc k (C a) :=
  ⟨RatFunc.C a,(p.extendsBase _).trans (p.constants _)⟩

theorem at_zero (g : G) : Infinity.lower p.v 0 g ↔ g ∈ p.D :=
  lower_zero_iff p.v p.constants_in_base g

theorem difference (j l : Fin 23) :
    p.v (p.coord j - p.coord l) =
      inc k (X^(i.depth+i.conductor) * (p.c j - p.c l)) := by
  rw [map_sub,coord,coord,p.value,p.value,← map_sub,branch,branch,pow_add]
  congr 1
  ring

theorem affine_action {g : G} {a : k} (h : Tangent p.v g a) (j l : Fin 23) :
    constantCoeff (p.c (p.act g j)) - constantCoeff (p.c (p.act g l)) =
      a^(i.depth+i.conductor) * (constantCoeff (p.c j) - constantCoeff (p.c l)) := by
  rw [← map_sub,← map_sub]
  apply h.read _ _ _ _ (p.difference j l)
  rw [map_sub,coord_apply,coord_apply,difference]

theorem pair_unique {g h : G} {a : k} (hg : Tangent p.v g a) (hh : Tangent p.v h a)
    (he : p.act g 0 = p.act h 0) : g = h := by
  apply i.permutation_injective k p.label
  apply Equiv.ext
  intro j
  apply p.distinct
  apply sub_left_inj.mp
  exact (p.affine_action hg j 0).trans (by rw [he];exact (p.affine_action hh j 0).symm)

theorem fixed_series {R : PowerSeries k} (h : (X*R).order = ↑(1:ℕ))
    (he : fracSub (Nat.zero_lt_succ 0) h (p.base RatFunc.X) = p.base RatFunc.X)
    (x : RatFunc k) :
    fracSub (Nat.zero_lt_succ 0) h (p.v (algebraMap (RatFunc k) (i.Closure k) x)) =
    p.v (algebraMap (RatFunc k) (i.Closure k) x) := by
  rw [p.extendsBase]
  let f := (fracSub (Nat.zero_lt_succ 0) h).comp p.base
  have hf : f.comp (algebraMap (Polynomial k) (RatFunc k)) =
      p.base.comp (algebraMap (Polynomial k) (RatFunc k)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,RatFunc.algebraMap_C,f,p.constants,inc,fracSub_apply,sub_C]
    · rw [RingHom.comp_apply,RingHom.comp_apply,RatFunc.algebraMap_X]
      exact he
  change f x = p.base x
  induction x using RatFunc.induction_on with
  | f a b _ =>
    rw [map_div₀,map_div₀]
    exact congrArg₂ (· / ·) (DFunLike.congr_fun hf a) (DFunLike.congr_fun hf b)

variable [CharP k 23]

theorem scalar {g : G} (hg : g ∈ p.D) : ∃ a : k, a^11 = 1 ∧ Tangent p.v g a := by
  obtain ⟨a,h⟩ := has_tangent p.v p.uniform p.constants_in_base hg
  obtain ⟨f,hf,hc⟩ := p.base_order
  let y := algebraMap (RatFunc k) (i.Closure k) (RatFunc.X⁻¹)
  have hy : p.v y = inc k (X^253*f) := (p.extendsBase _).trans hf
  have e := h.read y 253 f f hy (by rw [show y = _ from rfl,g.commutes];exact hy)
  rw [hc,mul_one] at e
  refine ⟨a,?_,h⟩
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply frobenius_inj k 23
  change (a^11)^23 = (1 : k)^23
  rw [← pow_mul,one_pow]
  exact e.symm

theorem realize (j : Fin 23) (a : k) (ha : a^11 = 1) :
    ∃ g ∈ p.D, p.act g 0 = j ∧ Tangent p.v g a ∧
      (a=1 → Infinity.lower p.v i.conductor g) ∧
      (a=1 → j≠0 → ¬ Infinity.lower p.v (i.conductor+1) g) := by
  obtain ⟨R,h,hR,hj,hx,lo,hi⟩ := p.moves j a ha
  obtain ⟨g,hg,he⟩ := restrict_sub p.v h (p.fixed_series h hx)
  refine ⟨g,hg,?_,hR ▸ sub_tangent p.v g h he,
    fun e => (sub_iff p.v p.uniform g h he _).mpr (lo e),
    fun e hn H => hi e hn ((sub_iff p.v p.uniform g h he _).mp H)⟩
  have hz : p.v (p.coord 0) = inc k (X^i.depth) := by
    rw [coord,p.value,branch,p.zero,mul_zero,add_zero,mul_one]
  have H := he _ _ hz
  rw [map_pow,sub_X,hj,← p.value,coord_apply] at H
  exact p.label.symm.injective (Subtype.ext (inv_injective (p.v.injective H)))

end Mathieu.LocalTails.Tail.InfinityChart
