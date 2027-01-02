import M23.Wewers.IntegralResult
import M23.Wewers.IntegralPaired

/-! The capstone uses the same identifications on the two finite
affine charts, on the simultaneous ring and on the completed nodes. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Marking InfinityChart
variable {k : Type} [Field k] [CharP k 23] {j : Position}


/-- A presentation by finite crossing charts with pointed tail fields,
a single marked stabilizer, and the map on the joint ring at the nodes. -/
def SpecialMap (k : Type) [Field k] [CharP k 23] (j : Position) : Prop :=
  ∃ (p : (primitive j).InfinityChart k) (q : (fresh j).InfinityChart k)
    (P H : Subgroup ((primitive j).Closure k ≃ₐ[RatFunc k] (primitive j).Closure k))
    (P' H' : Subgroup ((fresh j).Closure k ≃ₐ[RatFunc k] (fresh j).Closure k))
    (F : ((primitive j).Closure k ≃ₐ[RatFunc k] (primitive j).Closure k) ≃* M23)
    (G : ((fresh j).Closure k ≃ₐ[RatFunc k] (fresh j).Closure k) ≃* M23),
    ∃ (a : p.Special P H F j (2 : k)⁻¹) (b : q.Special P' H' G j (2 : k)),
      (∀ x : inertia, a.aligned.markedCharacter x * b.aligned.markedCharacter x = 1) ∧
      p.Joined F q G ∧
      ∃ l : targetRings k →+* p.joint F q G, Function.Injective l ∧
        (∀ x, (l x).val = pullFunctions k (primitive j) (fresh j) x.val) ∧
        ∀ g x, p.jointAction F q G g (l x) = l x

theorem special_map (hp : (primitive j).Pointed k j (2 : k)⁻¹)
    (hq : (fresh j).Pointed k j (2 : k)) : SpecialMap k j := by
  obtain ⟨p,P,H,F,a⟩ := hp
  obtain ⟨q,Q,J,G,b⟩ := hq
  exact ⟨p,q,P,H,Q,J,F,G,a,b,a.inverse_characters b,a.join b,
    a.aligned.joint_map b.aligned⟩

end Mathieu.LocalTails.Tail
