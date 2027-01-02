import M23.Wewers.IntegralMatchPointed

/-! Compare the two tangent characters on the entire common marked
stabilizer. Their product is trivial both on the wild kernel and on
the horizontal cyclic subgroup, which together generate inertia. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking Subgroup
variable {i i' : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
  {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
  {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
  {p' : i'.InfinityChart k}
  {P' H' : Subgroup (i'.Closure k ≃ₐ[RatFunc k] i'.Closure k)}
  {F' : (i'.Closure k ≃ₐ[RatFunc k] i'.Closure k) ≃* M23}
  {j : Position} {a : k}

def Aligned.pull (h : p.Aligned P H F) : inertia ≃* p.D where
  toFun x := ⟨F.symm x.val,by rw [← mem_map_equiv,h.inertia_image]; exact x.property⟩
  invFun g := ⟨F g.val,by rw [← h.inertia_image]; exact ⟨_,g.property,rfl⟩⟩
  left_inv x := Subtype.ext (F.apply_symm_apply x.val)
  right_inv g := Subtype.ext (F.symm_apply_apply g.val)
  map_mul' x y := Subtype.ext (map_mul F.symm x.val y.val)

theorem Aligned.pull_val (h : p.Aligned P H F) (x : inertia) :
    (h.pull x).val = F.symm x.val := rfl

def Aligned.markedCharacter (h : p.Aligned P H F) : inertia →* k :=
  p.character.comp h.pull.toMonoidHom

theorem Aligned.marked_kernel (h : p.Aligned P H F) (x : inertia) :
    h.markedCharacter x = 1 ↔ x.val ∈ wild := by
  change p.character (h.pull x) = 1 ↔ _
  rw [h.ram.kernel,h.pull_val,← mem_map_equiv,h.wild_image]

theorem Special.marked_horizontal (h : p.Special P H F j a) :
    h.aligned.markedCharacter ⟨horizontal j,horizontal_inertia j⟩ = a := by
  obtain ⟨g,_,he,hg⟩ := h.horizontal_tangent
  have hh : h.aligned.pull ⟨horizontal j,horizontal_inertia j⟩ = g :=
    Subtype.ext ((congrArg F.symm he.symm).trans (F.symm_apply_apply _))
  change p.character (h.aligned.pull _) = _
  rw [hh,hg]

theorem Special.inverse_of_product (h : p.Special P H F j a)
    {b : k} (h' : p'.Special P' H' F' j b) (hab : a*b = 1) (x : inertia) :
    h.aligned.markedCharacter x * h'.aligned.markedCharacter x = 1 := by
  let m := h.aligned.markedCharacter * h'.aligned.markedCharacter
  let S := m.ker.map inertia.subtype
  have hw : wild ≤ S := by
    intro y hy
    have hy' : y ∈ inertia := (show wild ≤ inertia by rw [← h.semidirect.2.1]; exact le_sup_left) hy
    let z : inertia := ⟨y,hy'⟩
    refine ⟨z,?_,rfl⟩
    change h.aligned.markedCharacter z * h'.aligned.markedCharacter z = 1
    rw [(h.aligned.marked_kernel z).mpr hy,(h'.aligned.marked_kernel z).mpr hy,one_mul]
  have ht : tame ≤ S := by
    rw [← horizontal_generates j,zpowers_le]
    refine ⟨⟨horizontal j,horizontal_inertia j⟩,?_,rfl⟩
    change m ⟨horizontal j,horizontal_inertia j⟩ = 1
    rw [show m = _ from rfl,MonoidHom.mul_apply,
      h.marked_horizontal,h'.marked_horizontal,hab]
  have hs : inertia ≤ S := by rw [← h.semidirect.2.1];exact sup_le hw ht
  obtain ⟨z,hz,he⟩ := hs x.property
  have e : z = x := Subtype.ext he
  subst z
  exact hz

theorem Special.inverse_characters (h : p.Special P H F j (2 : k)⁻¹)
    (h' : p'.Special P' H' F' j (2 : k)) (x : inertia) :
    h.aligned.markedCharacter x * h'.aligned.markedCharacter x = 1 :=
  h.inverse_of_product h' (inv_mul_cancel₀ ((Central.primitive_two (K := k)).ne_zero (by decide))) x

/-- The two actions on the central branches scale their respective
parameters by one character and its inverse. -/
theorem Special.central_scales (h : p.Special P H F j (2 : k)⁻¹)
    (h' : p'.Special P' H' F' j (2 : k)) (x : inertia) (z z' : Node k) :
    Node.left (p.nodeAction (h.aligned.pull x) z) =
        PowerSeries.rescale (h'.aligned.markedCharacter x) (Node.left z) ∧
    Node.left (p'.nodeAction (h'.aligned.pull x) z') =
        PowerSeries.rescale (h'.aligned.markedCharacter x)⁻¹ (Node.left z') := by
  have hx : (p.character (h.aligned.pull x))⁻¹ = h'.aligned.markedCharacter x :=
    inv_eq_of_mul_eq_one_right (h.inverse_characters h' x)
  rw [nodeAction_left,nodeAction_left,hx]
  exact ⟨rfl,rfl⟩

end Mathieu.LocalTails.Tail.InfinityChart
