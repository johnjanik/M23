import M23.Wewers.GlobalRegularAxes

/-! The homomorphisms on both completed branches are the extensions
of the actual affine chart map, on every translate at once. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Infinity PowerSeries
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}

def BranchMap (p : i.InfinityChart k)
    (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)
    (l : cross k →+* p.chart F) : Prop :=
    ∃ (q : PowerSeries k) (hq : q.order = ↑(253 : ℕ)) (m : Node k →+* Node k),
      p.base RatFunc.X⁻¹ = inc k q ∧ Function.Injective m ∧
      (∀ a, Node.left (m a) = Infinity.sub (by decide) (order_X_pow 253) (Node.left a)) ∧
      (∀ a, Node.right (m a) = Infinity.sub (by decide) hq (Node.right a)) ∧
      (∀ g : p.D, ∀ a, p.nodeAction g (m a) = m a) ∧
      ∀ b x, p.localExpansion (p.germ F b (l x)) =
        m (LocalPair.expand (atZero k) (atZero k) (crossGerm k x))

theorem affine_node_map {l : cross k →+* p.chart F}
    (hl : ∀ x, (l x).val = (fun _ => polyPower k (left k x),Affine.toDisk i k (right k x))) :
    p.BranchMap F l := by
  obtain ⟨q,hq,m,hb,hi,hL,hR,hg⟩ := p.node_map
  refine ⟨q,hq,m,hb,hi,hL,hR,hg,fun b x => ?_⟩
  apply Node.ext
  · rw [hL]
    apply inc_inj k
    change inc k (localSeries _ (onLine k ((l x).val.1 b))) = _
    rw [inc_localSeries,hl]
    refine evaluate_sub (order_X_pow 253) ((atZero k).comp (power k).toRingHom)
      ?_ ?_ (left k x).val _ (inc_localSeries _ (onLine k (left k x))).symm
    · change atZero k (power k RatFunc.X) = _
      rw [power_X,map_pow,atZero_X,map_pow]
    · intro d
      change atZero k (power k (RatFunc.C d)) = _
      rw [show power k (RatFunc.C d) = RatFunc.C d from (power k).commutes d,atZero_C]
  · rw [hR]
    apply inc_inj k
    change inc k (localSeries _ (p.onTail F b (l x).val.2)) = _
    rw [inc_localSeries,hl]
    change p.v (F.symm b⁻¹ (Affine.toDisk i k (right k x)).val) = _
    rw [Affine.toDisk_val,(F.symm b⁻¹).commutes,p.extendsBase]
    refine evaluate_sub hq (p.base.comp (invert k).toRingEquiv.toRingHom)
      ?_ ?_ (right k x).val _ (inc_localSeries _ (onLine k (right k x))).symm
    · change p.base (invert k RatFunc.X) = _
      rw [invert_X,hb]
    · intro d
      change p.base (invert k (RatFunc.C d)) = _
      rw [show invert k (RatFunc.C d) = RatFunc.C d from (invert k).commutes d,p.constants]

end Mathieu.LocalTails.Tail.InfinityChart
