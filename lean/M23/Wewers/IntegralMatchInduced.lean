import M23.Wewers.IntegralMatchNode

/-! Induce the completed node ring from its actual decomposition group.
Elements are compatible families on all translates. Evaluation at one
representative per central component recovers the unrestricted product
and left translation gives the full Mathieu action. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking
open scoped Pointwise
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
local notation "G" => AlgEquiv (RatFunc k) (Closure i k) (Closure i k)

def inducedNodes (F : G ≃* M23) : Subring (M23 → Node k) where
  carrier := {f | ∀ (a : M23) (g : p.D), f (a * F g.val) = p.nodeAction g⁻¹ (f a)}
  one_mem' := fun _ g => (map_one (p.nodeAction g⁻¹)).symm
  zero_mem' := fun _ g => (map_zero (p.nodeAction g⁻¹)).symm
  add_mem' := by
    intro f h hf hh a g
    rw [Pi.add_apply,Pi.add_apply,map_add,hf a g,hh a g]
  neg_mem' := by
    intro f hf a g
    rw [Pi.neg_apply,Pi.neg_apply,map_neg,hf a g]
  mul_mem' := by
    intro f h hf hh a g
    rw [Pi.mul_apply,Pi.mul_apply,map_mul,hf a g,hh a g]

variable (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)

def translate (a : M23) : p.inducedNodes F →+* p.inducedNodes F where
  toFun x := ⟨fun b => x.val (a⁻¹*b),fun b g => by
    dsimp only
    rw [← mul_assoc];exact x.property _ g⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def inducedAction : M23 →* (p.inducedNodes F →+* p.inducedNodes F) where
  toFun := p.translate F
  map_one' := RingHom.ext fun x => Subtype.ext (funext fun b => by
    change x.val ((1 : M23)⁻¹*b) = x.val b
    rw [inv_one,one_mul])
  map_mul' a b := RingHom.ext fun x => Subtype.ext (funext fun c => by
    change x.val ((a*b)⁻¹*c) = x.val (b⁻¹*(a⁻¹*c))
    rw [mul_inv_rev,mul_assoc])

theorem inducedAction_eval (a b : M23) (x : p.inducedNodes F) :
    (p.inducedAction F a x).val (a*b) = x.val b := by
  change x.val (a⁻¹*(a*b)) = x.val b
  rw [inv_mul_cancel_left]

/-- The induced action at the distinguished node recovers the action on
the two branches, with the original convention for field automorphisms. -/
theorem inducedAction_base (g : p.D) (x : p.inducedNodes F) :
    (p.inducedAction F (F g.val) x).val 1 = p.nodeAction g (x.val 1) := by
  change x.val ((F g.val)⁻¹*1) = _
  have h := x.property 1 g⁻¹
  rw [Subgroup.coe_inv,map_inv,one_mul,inv_inv] at h
  rwa [mul_one]

def evalNodes (r : Centre → M23) : p.inducedNodes F →+* (Centre → Node k) where
  toFun x c := x.val (r c)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

variable {p F} {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}

theorem Aligned.eval_bijective (h : p.Aligned P H F) (r : Centre → M23)
    (hr : ∀ c, QuotientGroup.mk (r c) = c) :
    Function.Bijective (p.evalNodes F r) := by
  let Q : M23 → Centre := QuotientGroup.mk
  have hd (a : M23) : F.symm ((r (Q a))⁻¹*a) ∈ p.D := by
    rw [← Subgroup.mem_map_equiv,h.inertia_image]
    exact QuotientGroup.eq.mp (hr (Q a))
  let d : M23 → p.D := fun a => ⟨_,hd a⟩
  have de (a : M23) : r (Q a) * F (d a).val = a := by
    change _ * F (F.symm _) = _
    rw [F.apply_symm_apply,mul_inv_cancel_left]
  constructor
  · intro x y he
    apply Subtype.ext
    funext a
    have e : x.val (r (Q a)) = y.val (r (Q a)) := congrFun he (Q a)
    calc
      _ = p.nodeAction (d a)⁻¹ (x.val (r (Q a))) := by
          simpa only [de] using x.property (r (Q a)) (d a)
      _ = _ := by rw [e,← y.property,de]
  · intro f
    have qa (a : M23) (g : p.D) : Q (a * F g.val) = Q a := by
      apply QuotientGroup.mk_mul_of_mem
      rw [← h.inertia_image]
      exact ⟨g.val,g.property,rfl⟩
    have da (a : M23) (g : p.D) : d (a * F g.val) = d a*g := by
      apply Subtype.ext
      apply F.injective
      apply mul_left_cancel (a := r (Q a))
      rw [Subgroup.coe_mul,map_mul,← mul_assoc,de]
      simpa only [qa] using de (a * F g.val)
    have dr (c : Centre) : d (r c) = 1 := by
      have eq := de (r c)
      rw [show Q (r c) = c from hr c,mul_eq_left] at eq
      exact Subtype.ext (F.injective (eq.trans (map_one F).symm))
    refine ⟨⟨fun a => p.nodeAction (d a)⁻¹ (f (Q a)),?_⟩,?_⟩
    · intro a g
      dsimp only
      rw [qa,da,mul_inv_rev,map_mul]
      rfl
    · funext c
      change p.nodeAction (d (r c))⁻¹ (f (Q (r c))) = f c
      rw [show Q (r c) = c from hr c,dr,inv_one,map_one]
      rfl

theorem Aligned.product_nodes (h : p.Aligned P H F) :
    ∃ (r : Centre → M23) (e : p.inducedNodes F ≃+* (Centre → Node k)),
      (∀ c, QuotientGroup.mk (r c) = c) ∧ ∀ x c, e x c = x.val (r c) := by
  choose r hr using (QuotientGroup.mk_surjective (s := inertia))
  exact ⟨r,RingEquiv.ofBijective _ (h.eval_bijective r hr),hr,fun _ _ => rfl⟩

/-- The same map on every translated node is invariant under the
full Mathieu action and restricts to the pointed branch maps. -/
theorem Aligned.glued_map (h : p.Aligned P H F) :
    ∃ (q : PowerSeries k) (hq : q.order = ↑(253 : ℕ)) (l : Node k →+* p.inducedNodes F),
      p.base RatFunc.X⁻¹ = Infinity.inc k q ∧ Function.Injective l ∧
      (∀ (a : Node k) (b : M23), Node.left ((l a).val b) =
        Infinity.sub (by decide) (PowerSeries.order_X_pow 253) (Node.left a)) ∧
      (∀ (a : Node k) (b : M23), Node.right ((l a).val b) =
        Infinity.sub (by decide) hq (Node.right a)) ∧
      (∀ g : M23, ∀ a, p.inducedAction F g (l a) = l a) ∧
      (∀ (a : M23) (C : Centre), h.node (a • C) = F.symm a • h.node C) := by
  obtain ⟨q,hq,f,hf,hi,hl,hr,he⟩ := p.node_map
  let L : Node k →+* p.inducedNodes F := {
    toFun := fun x => ⟨fun _ => f x,fun _ g => (he g⁻¹ x).symm⟩
    map_zero' := Subtype.ext (funext fun _ => map_zero _)
    map_one' := Subtype.ext (funext fun _ => map_one _)
    map_mul' := fun x y => Subtype.ext (funext fun _ => map_mul _ x y)
    map_add' := fun x y => Subtype.ext (funext fun _ => map_add _ x y) }
  exact ⟨q,hq,L,hf,fun x y e => hi (congrFun (congrArg Subtype.val e) 1),
    fun a _ => hl a,fun a _ => hr a,fun _ _ => rfl,h.node_equivariant⟩

end Mathieu.LocalTails.Tail.InfinityChart
