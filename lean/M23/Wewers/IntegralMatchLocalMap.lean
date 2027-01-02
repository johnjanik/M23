import M23.Wewers.IntegralMatchLocalLine

/-! Restrict the induced maps to functions regular at the actual
branch points. The group still acts by translation. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity PowerSeries
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
  (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)

abbrev localPair := LocalPair (atZero k) p.v
abbrev localExpansion := LocalPair.expand (atZero k) p.v

omit [CharP k 23] in
theorem tail_point : RationalPoint p.v := ⟨p.uniform,fun a =>
  ⟨algebraMap (RatFunc k) _ (RatFunc.C a),(p.extendsBase _).trans (p.constants a)⟩⟩

omit [CharP k 23] in
theorem localPair_completion :
    ∃ e : AdicCompletion (IsLocalRing.maximalIdeal p.localPair) p.localPair ≃+* Node k,
      ∀ x, e (AdicCompletion.of _ _ x) = p.localExpansion x :=
  LocalPair.completed _ _ atZero_point p.tail_point

theorem action_regular (g : p.D) (z : Node k) (hz : z ∈ p.localExpansion.range) :
    p.nodeAction g z ∈ p.localExpansion.range := by
  obtain ⟨hl,⟨b,hb⟩⟩ := (LocalPair.range _ _ z).mp hz
  rw [localExpansion,LocalPair.range,nodeAction_left,nodeAction_right]
  refine ⟨?_,⟨g.val b,(p.localAction_extends g).2 _ _ hb⟩⟩
  have hn : p.character g ≠ 0 := by
    intro h
    have ha := (p.character_spec g).1
    rw [h,zero_pow (by decide : 11 ≠ 0)] at ha
    exact zero_ne_one ha
  apply regular_sub _ _ (rescale_injective (inv_ne_zero hn)) _ atZero_point.2 _ _ hl
  · intro a
    apply PowerSeries.ext
    intro n
    rw [coeff_rescale,coeff_C]
    split
    · subst n
      rw [pow_zero,one_mul]
    · rw [mul_zero]
  · exact ⟨RatFunc.C (p.character g)⁻¹ * RatFunc.X,by
      rw [map_mul,atZero_C,atZero_X,rescale_X,map_mul]⟩

def regularNodes : Subring (p.inducedNodes F) where
  carrier := {x | ∀ b, x.val b ∈ p.localExpansion.range}
  zero_mem' := fun _ => Subring.zero_mem _
  one_mem' := fun _ => Subring.one_mem _
  add_mem' := fun hx hy b => Subring.add_mem _ (hx b) (hy b)
  mul_mem' := fun hx hy b => Subring.mul_mem _ (hx b) (hy b)
  neg_mem' := fun hx b => Subring.neg_mem _ (hx b)

def regularAction : M23 →* (p.regularNodes F →+* p.regularNodes F) where
  toFun g := ((p.inducedAction F g).comp (p.regularNodes F).subtype).codRestrict _
    (fun x b => x.property (g⁻¹*b))
  map_one' := RingHom.ext fun x => Subtype.ext (DFunLike.congr_fun (map_one (p.inducedAction F)) x.val)
  map_mul' g h := RingHom.ext fun x => Subtype.ext
    (DFunLike.congr_fun (map_mul (p.inducedAction F) g h) x.val)

theorem regularAction_eval (g b : M23) (x : p.regularNodes F) :
    (p.regularAction F g x).val.val (g*b) = x.val.val b :=
  p.inducedAction_eval F g b x.val

variable {p F} {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}

theorem Aligned.product_local (h : p.Aligned P H F) :
    ∃ (r : Centre → M23) (e : p.regularNodes F ≃+* (Centre → p.localPair)),
      (∀ c, QuotientGroup.mk (r c) = c) ∧
      ∀ x c, p.localExpansion (e x c) = x.val.val (r c) := by
  obtain ⟨r,E,hr,he⟩ := h.product_nodes
  have ex (x : p.regularNodes F) (c : Centre) :
      ∃ z, p.localExpansion z = x.val.val (r c) := x.property _
  choose f hf using ex
  have inj := LocalPair.injective (atZero k) p.v
  let t : p.regularNodes F →+* (Centre → p.localPair) := {
    toFun := f
    map_zero' := funext fun c => inj (by rw [hf,Pi.zero_apply,map_zero]; rfl)
    map_one' := funext fun c => inj (by rw [hf,Pi.one_apply,map_one]; rfl)
    map_mul' := fun x y => funext fun c => inj (by rw [hf,Pi.mul_apply,map_mul,hf,hf]; rfl)
    map_add' := fun x y => funext fun c => inj (by rw [hf,Pi.add_apply,map_add,hf,hf]; rfl) }
  have hb : Function.Bijective t := by
    constructor
    · intro x y eq
      apply Subtype.ext
      apply E.injective
      funext c
      rw [he,he,← hf,← hf]
      exact congrArg p.localExpansion (congrFun eq c)
    intro a
    let x := E.symm (fun c => p.localExpansion (a c))
    have hx (c : Centre) : x.val (r c) = p.localExpansion (a c) := by
      rw [← he,show x = _ from rfl,E.apply_symm_apply]
    have reg : x ∈ p.regularNodes F := by
      intro b
      let c : Centre := QuotientGroup.mk b
      have hd : F.symm ((r c)⁻¹*b) ∈ p.D := by
        rw [← Subgroup.mem_map_equiv,h.inertia_image]
        exact QuotientGroup.eq.mp (hr c)
      let d : p.D := ⟨_,hd⟩
      have de : r c * F d.val = b := by
        change _ * F (F.symm _) = _
        rw [F.apply_symm_apply,mul_inv_cancel_left]
      have e := x.property (r c) d
      rw [de,hx] at e
      rw [e]
      exact p.action_regular _ _ ⟨_,rfl⟩
    refine ⟨⟨x,reg⟩,funext fun c => inj ?_⟩
    exact (hf _ c).trans (hx c)
  exact ⟨r,RingEquiv.ofBijective t hb,hr,hf⟩


/-- The invariant map on the uncompleted local rings extends on every
translate to the degree-253 branch substitutions of the formal map. -/
theorem Aligned.regular_map (h : p.Aligned P H F) :
    let v := atZero k
    ∃ (q : PowerSeries k) (hq : q.order = ↑(253 : ℕ))
      (l : LocalPair v v →+* p.regularNodes F),
      p.base RatFunc.X⁻¹ = inc k q ∧ Function.Injective l ∧
      (∀ x b, Node.left ((l x).val.val b) =
        Infinity.sub (by decide) (order_X_pow 253) (Node.left (LocalPair.expand v v x))) ∧
      (∀ x b, Node.right ((l x).val.val b) =
        Infinity.sub (by decide) hq (Node.right (LocalPair.expand v v x))) ∧
      (∀ g x, p.regularAction F g (l x) = l x) := by
  let v := atZero k
  obtain ⟨q,hq,f,hf,hi,hl,hr,he,_⟩ := h.glued_map
  have reg (x : LocalPair v v) : f (LocalPair.expand v v x) ∈ p.regularNodes F := by
    intro b
    obtain ⟨a,c⟩ := (LocalPair.range v v _).mp
      (show LocalPair.expand v v x ∈ (LocalPair.expand v v).range from ⟨x,rfl⟩)
    rw [localExpansion,LocalPair.range,hl,hr]
    constructor
    · apply regular_sub _ _ (sub_injective _ _) (sub_C _ _) atZero_point.2 _ _ a
      exact ⟨RatFunc.X^253,by rw [map_pow,atZero_X,sub_X,map_pow]⟩
    · apply regular_sub _ _ (sub_injective _ _) (sub_C _ _) p.tail_point.2 _ _ c
      exact ⟨algebraMap (RatFunc k) _ RatFunc.X⁻¹,by rw [sub_X,p.extendsBase,hf]⟩
  let l := (f.comp (LocalPair.expand v v)).codRestrict (p.regularNodes F) reg
  exact ⟨q,hq,l,hf,fun _ _ eq => LocalPair.injective v v (hi (congrArg Subtype.val eq)),
    fun _ _ => hl _ _,fun _ _ => hr _ _,fun g x => Subtype.ext (he g _)⟩

end Mathieu.LocalTails.Tail.InfinityChart
