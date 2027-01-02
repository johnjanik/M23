import M23.Wewers.GlobalCharacter
import M23.Wewers.GlobalRegular

/-! Contraction of the wild markings under the crossing chart. Each
source section gives a regular closed point above its specified base
coordinate, disjoint from the attaching nodes. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.InfinityChart
open Marking
variable {i : Tail} {k : Type} [Field k] [CharP k 23] {p : i.InfinityChart k}
    {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}
    {F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23}
    {ζ : k} {j : Position}
local notation "Z" => (RatFunc.X : RatFunc k)
local notation "A" => Algebra.adjoin k {Z}
local notation "T" => (Subtype.mk RatFunc.X (Algebra.self_mem_adjoin_singleton k RatFunc.X) : A)

omit [CharP k 23] in
theorem value_power (u : k) (x : A) :
    valueOnLine u (polyPower k x) = valueOnLine (u^253) x := by
  obtain ⟨f,rfl⟩ := (Polynomial.algEquivOfTranscendental k Z RatFunc.transcendental_X).surjective x
  rw [Polynomial.algEquivOfTranscendental_apply]
  have e : polyPower k (Polynomial.aeval T f) = Polynomial.aeval (T^253) f := by
    apply Subtype.ext
    rw [polyPower_apply]
    change power k ((A).val (Polynomial.aeval T f)) = (A).val (Polynomial.aeval (T^253) f)
    rw [← Polynomial.aeval_algHom_apply,← Polynomial.aeval_algHom_apply,
      ← Polynomial.aeval_algHom_apply,map_pow]
    exact congrArg (fun z => Polynomial.aeval z f) (power_X k)
  rw [e,← Polynomial.aeval_algHom_apply,← Polynomial.aeval_algHom_apply,map_pow,
    value_parameter,value_parameter]

theorem mark_target (hz : IsPrimitiveRoot ζ 12) (j : Position) (s : Bool) (m : Fin 11) :
    centralMark ζ j (s,m)^253 = if s then location ζ j else 1 := by
  have hv := (location_signature hz (flip j)).2.2
  rw [(show ∀ j, flip (flip j) = j by decide) j] at hv
  rw [show 253 = 11*23 by decide,pow_mul,mark_eleven hz]
  cases s
  · exact one_pow _
  · exact hv

def Sections (p : i.InfinityChart k) (F : (i.Closure k ≃ₐ[RatFunc k] i.Closure k) ≃* M23)
    (ζ : k) (j : Position) : Prop :=
  ∀ l, p.Presents F l → ∀ (r : M23) (s : Bool) (m : Fin 11),
    let u := centralMark ζ j (s,m)
    let I := RingHom.ker (p.readMark F r u)
    let b := if s then location ζ j else 1
    (∀ x, p.readMark F r u (l x) = valueOnLine b (left k x)) ∧
      I.comap l = RingHom.ker ((valueOnLine b).toRingHom.comp (left k)) ∧
      I.comap l ≠ crossing k ∧ ∃ _ : I.IsMaximal, DiscreteStalk I

theorem Aligned.sections (h : p.Aligned P H F) (hz : IsPrimitiveRoot ζ 12) (j : Position) :
    p.Sections F ζ j := by
  intro l hl r s m u I b
  have hm := hl.2.2.1
  have hu : u ≠ 0 := (central_distinct hz j).2 _
  have hi : I.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (h.read_surjective r u hu)
  have he (x) : p.readMark F r u (l x) = valueOnLine b (left k x) := by
    change valueOnLine u ((l x).val.1 r) = _
    rw [hm]
    exact (value_power u _).trans (by rw [show u^253 = b from mark_target hz j s m])
  have hn : I.comap l ≠ crossing k := by
    intro ec
    have hx : leftAxis k ∈ I.comap l := by
      rw [ec,crossing_mem,cross_agree]
      exact map_zero _
    change p.readMark F r u (l (leftAxis k)) = 0 at hx
    rw [he] at hx
    change valueOnLine b T = 0 at hx
    rw [value_parameter] at hx
    exact pow_ne_zero 253 hu ((mark_target hz j s m).trans hx)
  refine ⟨he,?_,hn,hi,(h.regular.source I).mpr ?_⟩
  · ext x
    change p.readMark F r u (l x) = 0 ↔ valueOnLine b (left k x) = 0
    rw [he]
  · rintro ⟨g,hg⟩
    exact hn (hg.symm ▸ h.regular.contraction l hm g)

end Mathieu.LocalTails.Tail.InfinityChart
