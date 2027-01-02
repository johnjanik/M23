import M23.Wewers.IntegralJointOpen
import M23.Wewers.IntegralSpecialBase
import M23.Wewers.IntegralSpecialFinite
import M23.Wewers.IntegralSpecialTail

/-! Affine special source over a crossing. On each centre take polynomial
functions, and on the tail take the normalization over k[1/T]. Equal
residues at identified points and descent of the central coordinates
are imposed by Matching. The resulting map is finite and equivariant. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)
local notation "A" => Algebra.adjoin k {(RatFunc.X : RatFunc k)}
local notation "D" => Affine.disk i k

def chart : Subring ((M23 → ↥A) × ↥D) where
  carrier := {x | p.Matching F (fun b => (x.1 b).val) x.2.val}
  zero_mem' := p.match_zero F
  one_mem' := p.match_one F
  add_mem' hx hy := p.match_add F hx hy
  mul_mem' hx hy := p.match_mul F hx hy
  neg_mem' hx := p.match_neg F hx

def move (g : M23) : p.chart F →+* p.chart F where
  toFun x := ⟨(fun b => x.val.1 (g⁻¹*b), ⟨_,Affine.disk_mem i k (F.symm g) x.val.2.property⟩),
    p.translate_matching F x.property g⟩
  map_one' := Subtype.ext (Prod.ext rfl (Subtype.ext (map_one _)))
  map_zero' := Subtype.ext (Prod.ext rfl (Subtype.ext (map_zero _)))
  map_add' _ _ := Subtype.ext (Prod.ext rfl (Subtype.ext (map_add _ _ _)))
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (Subtype.ext (map_mul _ _ _)))

def chartAction : M23 →* (p.chart F →+* p.chart F) where
  toFun := p.move F
  map_one' := by
    apply RingHom.ext
    intro x
    refine Subtype.ext (Prod.ext (funext fun b => ?_) (Subtype.ext ?_))
    · change x.val.1 ((1 : M23)⁻¹*b) = x.val.1 b
      rw [inv_one,one_mul]
    · change F.symm 1 x.val.2.val = x.val.2.val
      rw [map_one];rfl
  map_mul' g h := by
    apply RingHom.ext
    intro x
    refine Subtype.ext (Prod.ext (funext fun b => ?_) (Subtype.ext ?_))
    · change x.val.1 ((g*h)⁻¹*b) = x.val.1 (h⁻¹*(g⁻¹*b))
      rw [mul_inv_rev,mul_assoc]
    · change F.symm (g*h) x.val.2.val = F.symm g (F.symm h x.val.2.val)
      rw [map_mul];rfl

theorem chart_right (x : D) :
    ∃ y : p.chart F, y.val.1 = 0 ∧ y.val.2.val =
      algebraMap (RatFunc k) _ RatFunc.X⁻¹ * x.val := by
  let t : A := ⟨RatFunc.X,Algebra.self_mem_adjoin_singleton k _⟩
  have e : (Affine.toDisk i k t).val = algebraMap (RatFunc k) _ RatFunc.X⁻¹ := by
    rw [Affine.toDisk_val,show t.val = RatFunc.X from rfl,invert_X]
  refine ⟨⟨(0,Affine.toDisk i k t * x),?_⟩,rfl,congrArg (· * x.val) e⟩
  change p.Matching F (fun _ => 0) ((Affine.toDisk i k t).val * x.val)
  rw [e]
  exact p.extend_right F x.val (fun b => Affine.disk_regular p
    ⟨_,Affine.disk_mem i k (F.symm b⁻¹) x.property⟩)

variable {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)} {p F}

theorem Aligned.finite_chart (h : p.Aligned P H F) :
    ∃ l : cross k →+* p.chart F, Function.Injective l ∧ l.Finite ∧
      (∀ x, (l x).val = (fun _ => polyPower k (left k x),Affine.toDisk i k (right k x))) ∧
      ∀ g x, p.chartAction F g (l x) = l x := by
  let u := (polyPower k).comp (left k)
  let v := (Affine.toDisk i k).comp (right k)
  let f := (RingHom.pi (f := fun _ : M23 => ↥A) (fun _ => u)).prod v
  have mem (x : cross k) : f x ∈ p.chart F := h.matches _ _ x.property.1
  let l := f.codRestrict (p.chart F) mem
  have := cross_noetherian k
  have hu : u.Finite := (polyPower_finite k).comp (RingHom.Finite.of_surjective _ (left_surjective k))
  have hv : v.Finite := (Affine.toDisk_finite i k).comp
    (RingHom.Finite.of_surjective _ (right_surjective k))
  refine ⟨l,?_,finite_induced hu hv l (fun _ => rfl),fun _ => rfl,?_⟩
  · intro x y e
    have he := congrArg (fun z : p.chart F => (z.val.1 1).val) e
    have he' := congrArg (fun z : p.chart F => z.val.2.val) e
    exact Subtype.ext (Prod.ext ((power k).injective he) ((invert k).injective
      ((algebraMap (RatFunc k) (i.Closure k)).injective he')))
  · intro g x
    exact Subtype.ext (Prod.ext rfl (Subtype.ext ((F.symm g).commutes _)))

end Mathieu.LocalTails.Tail.InfinityChart
