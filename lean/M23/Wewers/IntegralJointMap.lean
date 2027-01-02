import M23.Wewers.IntegralJoint
import M23.Wewers.IntegralMatchInverse

/-! The simultaneous special map on functions regular at the nodes.
The last two target coordinates are 1/T on the respective tails. The
same central rational function is read in the two reciprocal charts. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking
variable {i i' : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23) (p' : i'.InfinityChart k)
    (F' : (i'.Closure k ≃ₐ[RatFunc k] i'.Closure k) ≃* M23)
local notation "K" => RatFunc k
local notation "S" => (M23 → K) × i.Closure k × i'.Closure k

def targetRings (k : Type) [Field k] : Subring (RatFunc k × RatFunc k × RatFunc k) :=
  let B := (baseFunctions k).range
  let l := RingHom.fst (RatFunc k) (RatFunc k × RatFunc k)
  let r := RingHom.snd (RatFunc k) (RatFunc k × RatFunc k)
  B.comap (l.prod ((RingHom.fst _ _).comp r)) ⊓
    B.comap (((invert k).toRingEquiv.toRingHom.comp l).prod ((RingHom.snd _ _).comp r))

def joint : Subring S where
  carrier := {x | p.Matching F x.1 x.2.1 ∧
    p'.Matching F' (fun b => invert k (x.1 b)) x.2.2}
  zero_mem' := ⟨p.match_zero F,by simpa only [Prod.fst_zero,Prod.snd_zero,Pi.zero_apply,map_zero] using p'.match_zero F'⟩
  one_mem' := ⟨p.match_one F,by simpa only [Prod.fst_one,Prod.snd_one,Pi.one_apply,map_one] using p'.match_one F'⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨p.match_add F hx.1 hy.1,?_⟩
    simp only [Prod.fst_add,Pi.add_apply,map_add]
    exact p'.match_add F' hx.2 hy.2
  mul_mem' := by
    intro x y hx hy
    refine ⟨p.match_mul F hx.1 hy.1,?_⟩
    simp only [Prod.fst_mul,Pi.mul_apply,map_mul]
    exact p'.match_mul F' hx.2 hy.2
  neg_mem' := by
    intro x hx
    refine ⟨p.match_neg F hx.1,?_⟩
    simp only [Prod.fst_neg,Pi.neg_apply,map_neg]
    exact p'.match_neg F' hx.2

def jointTranslate (g : M23) : p.joint F p' F' →+* p.joint F p' F' where
  toFun x := ⟨(fun b => x.val.1 (g⁻¹*b), F.symm g x.val.2.1, F'.symm g x.val.2.2),
    p.translate_matching F x.property.1 g,p'.translate_matching F' x.property.2 g⟩
  map_one' := Subtype.ext (Prod.ext rfl (Prod.ext (map_one _) (map_one _)))
  map_zero' := Subtype.ext (Prod.ext rfl (Prod.ext (map_zero _) (map_zero _)))
  map_add' _ _ := Subtype.ext (Prod.ext rfl (Prod.ext (map_add _ _ _) (map_add _ _ _)))
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (Prod.ext (map_mul _ _ _) (map_mul _ _ _)))

def jointAction : M23 →* (p.joint F p' F' →+* p.joint F p' F') where
  toFun := p.jointTranslate F p' F'
  map_one' := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    change ((fun b => x.val.1 ((1 : M23)⁻¹*b)), F.symm 1 x.val.2.1, F'.symm 1 x.val.2.2) = x.val
    simp
  map_mul' g h := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    change ((fun b => x.val.1 ((g*h)⁻¹*b)), F.symm (g*h) x.val.2.1, F'.symm (g*h) x.val.2.2) =
      ((fun b => x.val.1 (h⁻¹*(g⁻¹*b))), F.symm g (F.symm h x.val.2.1),
        F'.symm g (F'.symm h x.val.2.2))
    simp only [mul_inv_rev,mul_assoc,map_mul,AlgEquiv.mul_apply]

def pullFunctions (k : Type) [Field k] (i i' : Tail) :
    RatFunc k × RatFunc k × RatFunc k →+* (M23 → RatFunc k) × i.Closure k × i'.Closure k where
  toFun x := (fun _ => power k x.1,algebraMap _ _ (invert k x.2.1),algebraMap _ _ (invert k x.2.2))
  map_one' := by simp; rfl
  map_zero' := by simp; rfl
  map_add' _ _ := by simp; rfl
  map_mul' _ _ := by simp; rfl

variable {p F p' F'} {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
    {P' H' : Subgroup (i'.Closure k ≃ₐ[RatFunc k] i'.Closure k)}

theorem Aligned.joint_map (h : p.Aligned P H F) (h' : p'.Aligned P' H' F') :
    ∃ l : targetRings k →+* p.joint F p' F', Function.Injective l ∧
      (∀ x, (l x).val = pullFunctions k i i' x.val) ∧
      ∀ g x, p.jointAction F p' F' g (l x) = l x := by
  have mem (x : targetRings k) : pullFunctions k i i' x.val ∈ p.joint F p' F' := by
    refine ⟨h.matches _ _ x.property.1,?_⟩
    change p'.Matching F' (fun _ => invert k (power k x.val.1)) _
    rw [invert_power]
    exact h'.matches _ _ x.property.2
  let l := ((pullFunctions k i i').comp (targetRings k).subtype).codRestrict (p.joint F p' F') mem
  refine ⟨l,?_,fun _ => rfl,?_⟩
  · intro x y he
    have e : pullFunctions k i i' x.val = pullFunctions k i i' y.val := congrArg Subtype.val he
    have u := congrArg (fun z => z.1 1) e
    have v := congrArg (fun z => z.2.1) e
    have w := congrArg (fun z => z.2.2) e
    exact Subtype.ext (Prod.ext ((power k).injective u) (Prod.ext
      ((invert k).injective ((algebraMap K (i.Closure k)).injective v))
      ((invert k).injective ((algebraMap K (i'.Closure k)).injective w))))
  · intro g x
    exact Subtype.ext (Prod.ext rfl (Prod.ext ((F.symm g).commutes _) ((F'.symm g).commutes _)))

end Mathieu.LocalTails.Tail.InfinityChart
