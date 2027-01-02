import M23.Wewers.IntegralMatchAction
import M23.Wewers.IntegralMatchPair
import M23.Wewers.IntegralMatchGraph

/-!
Map of the two-branch completed special nodes. The central parameter
maps to X^253 and the tail parameter is the expansion of 1/T in the
pointed splitting field. The inertia action is faithful and fixes the
entire target ring. On the central branch it uses the inverse tangent
character, whose values are verified by the marking theorems.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open PowerSeries Marking Infinity
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
local notation "S" => PowerSeries k

theorem preserves_localAction (g : p.D) : Node.Preserves (p.localAction g) :=
  Node.preserves_of _ (p.localAction_extends g).1 (p.extension_exists g).choose_spec.2.1

omit [CharP k 23] in
private theorem preserves_rescale (a : k) : Node.Preserves (rescale a) := by
  intro x
  rw [← coeff_zero_eq_constantCoeff,coeff_rescale,pow_zero,one_mul]

def nodeAction : p.D →* (Node k →+* Node k) where
  toFun g := Node.pair (rescale (p.character g⁻¹)) (p.localAction g)
    (preserves_rescale _) (p.preserves_localAction g)
  map_one' := by
    apply RingHom.ext
    intro x
    apply Node.ext
    · change rescale (p.character (1 : p.D)⁻¹) (Node.left x) = Node.left x
      rw [inv_one,map_one,rescale_one]
      rfl
    · change p.localAction 1 (Node.right x) = Node.right x
      rw [map_one]
      rfl
  map_mul' g h := by
    apply RingHom.ext
    intro x
    apply Node.ext
    · change rescale (p.character (g*h)⁻¹) (Node.left x) =
        rescale (p.character g⁻¹) (rescale (p.character h⁻¹) (Node.left x))
      rw [mul_inv_rev,map_mul,rescale_mul,RingHom.comp_apply]
    · change p.localAction (g*h) (Node.right x) =
        p.localAction g (p.localAction h (Node.right x))
      rw [map_mul]
      rfl

theorem nodeAction_left (g : p.D) (a : Node k) :
    Node.left (p.nodeAction g a) = rescale ((p.character g)⁻¹) (Node.left a) := by
  have hh : p.character g⁻¹ = (p.character g)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,inv_mul_cancel,map_one]
  rw [← hh]
  rfl

theorem nodeAction_right (g : p.D) (a : Node k) :
    Node.right (p.nodeAction g a) = p.localAction g (Node.right a) := rfl

theorem nodeAction_faithful : Function.Injective p.nodeAction := by
  intro g h he
  apply p.localAction_injective
  apply RingHom.ext
  intro a
  exact congrArg Node.right (DFunLike.congr_fun he (Node.diag a))

omit [CharP k 23] in
private theorem fixed_on_sub (f : S →+* S) {q : S} (hq : q.order = ↑(253 : ℕ))
    (hc : ∀ a, f (C a) = C a) (he : f q = q) (x : S) :
    f (Infinity.sub (by decide) hq x) = Infinity.sub (by decide) hq x := by
  let t := Infinity.sub (by decide) hq
  have H : f.comp t = t := by
    apply Node.end_ext
    · intro a
      rw [RingHom.comp_apply,hc' a,hc]
    · rw [RingHom.comp_apply,show t X = q from sub_X _ _,he]
    · rw [X_dvd_iff,Node.preserves_sub (by decide) hq,constantCoeff_X]
  exact DFunLike.congr_fun H x
where
  hc' (a : k) : Infinity.sub (by decide) hq (C a) = C a := sub_C _ _ _

omit [CharP k 23] in
private theorem rescale_C (a b : k) : rescale a (C b) = C b :=
  by
    apply PowerSeries.ext
    intro n
    rw [coeff_rescale,coeff_C]
    split
    · subst n
      rw [pow_zero,one_mul]
    · rw [mul_zero]

/-- One formal map covering a chosen node. Each branch map has
order 253, measured in the corresponding normalized local parameter. -/
theorem node_map :
    ∃ (q : S) (hq : q.order = ↑(253 : ℕ)) (l : Node k →+* Node k),
      p.base RatFunc.X⁻¹ = inc k q ∧ Function.Injective l ∧
      (∀ a, Node.left (l a) =
        Infinity.sub (by decide) (order_X_pow 253) (Node.left a)) ∧
      (∀ a, Node.right (l a) = Infinity.sub (by decide) hq (Node.right a)) ∧
      (∀ g : p.D, ∀ a, p.nodeAction g (l a) = l a) := by
  obtain ⟨u,h,hc⟩ := p.base_order
  let q := X^253 * u
  have hq : q.order = ↑(253 : ℕ) := by
    have hu := PowerSeries.isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff u)
      from hc ▸ isUnit_one)
    rw [show q = _ from rfl,order_mul,order_X_pow,order_zero_of_isUnit hu,add_zero]
  let t := Infinity.sub (by decide : 0 < 253) (order_X_pow (R := k) 253)
  let r := Infinity.sub (by decide) hq
  let l := Node.pair t r (Node.preserves_sub _ _) (Node.preserves_sub _ _)
  refine ⟨q,hq,l,h,?_,fun _ => rfl,fun _ => rfl,?_⟩
  · intro a b e
    exact Node.ext (sub_injective (by decide : 0 < 253) (order_X_pow 253)
      (congrArg Node.left e)) (sub_injective (by decide) hq (congrArg Node.right e))
  · intro g a
    apply Node.ext
    · change rescale (p.character g⁻¹) (t (Node.left a)) = t (Node.left a)
      apply fixed_on_sub _ (order_X_pow 253) (rescale_C _)
      rw [map_pow,rescale_X,mul_pow,← map_pow,
        show p.character g⁻¹ ^ 253 = (p.character g⁻¹ ^ 11)^23 by rw [← pow_mul],
        (p.character_spec g⁻¹).1,one_pow,map_one,one_mul]
    · exact fixed_on_sub _ hq (p.extension_exists g).choose_spec.2.1
        (p.localAction_fixed g q h) (Node.right a)

end Mathieu.LocalTails.Tail.InfinityChart
