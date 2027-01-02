import M23.Wewers.InfinityCharacter
import M23.Wewers.InfinityEmbed
import M23.Wewers.InfinityDegree
import M23.Wewers.InfinityIndex
import M23.Wewers.InfinitySquare
import M23.Wewers.InfinityWildDifferent
import M23.Wewers.InfinityLocalRing

/-! Pointed local theorem for the Mathieu tails. The splitting field, its
valuation ring and the tangent character are fixed throughout. Recognition
of the ambient permutation group is used only in the labelled corollary. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open PowerSeries Infinity IsLocalRing
open scoped KaehlerDifferential WithZero

namespace InfinityChart
variable {i : Tail} {k : Type} [Field k] [CharP k 23] (p : i.InfinityChart k)
local notation "G" => AlgEquiv (RatFunc k) (Closure i k) (Closure i k)

/-- The wild inertia and a tame complement inside the actual Galois group.
The filtration is checked on all elements of the valuation ring. -/
structure Ramification (P H : Subgroup G) : Prop where
  dvr : IsDiscreteValuationRing (valuationSubring p.v)
  decomposition : p.D = (valuationSubring p.v).decompositionSubgroup (RatFunc k)
  inertia : (valuationSubring p.v).inertiaSubgroup (RatFunc k) = ⊤
  card : Nat.card p.D = 253
  wild : Nat.card P = 23
  tame : Nat.card H = 11
  normalized : p.D ≤ Subgroup.normalizer (P : Set G)
  disjoint : Disjoint P H
  generate : P ⊔ H = p.D
  lower_groups : ∀ r g, g ∈ p.filtration P r ↔ Infinity.lower p.v r g
  character_image : ∀ a : k, a ∈ Set.range p.character ↔ a^11 = 1
  kernel : ∀ g : p.D, p.character g = 1 ↔ g.val ∈ P
  upper : herbrand (p.filtration P) i.conductor = (i.conductor : ℚ) / 11
  conductor : artin p.act (p.filtration P) i.conductor = 22 + 2*(i.conductor : ℚ)

theorem ramification [IsAlgClosed k] : ∃ P H, p.Ramification P H := by
  obtain ⟨P,H,hP,hH,_,_,hn,hd,hs,hg,hu,ha⟩ := p.groups
  refine ⟨P,H,discrete p.v p.uniform,decomposition_eq p.v (RatFunc k),
    inertia_eq_top p.v (RatFunc k) p.constants_in_base,p.inertia_card,hP,hH,hn,hd,hs,
    hg,p.character_range,?_,hu,ha⟩
  intro g
  rw [p.character_kernel,← hg]
  simp [filtration,show 1 ≤ i.conductor from i.conductor_pos]

variable {p} {P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)}

theorem Ramification.normalizer (h : p.Ramification P H) (e : G ≃* Mathieu.M23) :
    p.D = Subgroup.normalizer (P : Set G) :=
  inertia_normalizer e p.D P h.card h.wild h.normalized

theorem Ramification.lower_iff (h : p.Ramification P H) (r : ℕ)
    (g : (valuationSubring p.v).decompositionSubgroup (RatFunc k)) :
    (g : G) ∈ p.filtration P r ↔
      ∀ x : valuationSubring p.v, g • x - x ∈ maximalIdeal (valuationSubring p.v)^(r+1) :=
  (h.lower_groups r g.val).trans (lower_iff_maximalIdeal p.v (RatFunc k) p.uniform r g)

/-- An explicit test of both sides of the last lower break. The witness
moves sheet zero to sheet one, so it cannot be the identity. -/
theorem Ramification.exact_jump (h : p.Ramification P H) :
    ∃ g ∈ P, p.act g 0 = 1 ∧ Infinity.lower p.v i.conductor g ∧
      ¬ Infinity.lower p.v (i.conductor+1) g := by
  obtain ⟨g,hg,hm⟩ := wild_transitive p.act (i.permutation_injective k p.label) P h.wild 0 1
  refine ⟨g,hg,hm,?_,?_⟩
  · rw [← h.lower_groups]
    simpa [filtration,ne_of_gt i.conductor_pos] using hg
  · rw [← h.lower_groups]
    simp only [filtration,Nat.succ_ne_zero,ite_false,Nat.not_succ_le_self,Subgroup.mem_bot]
    intro e
    rw [e,map_one] at hm
    exact zero_ne_one hm

/-- The cotangent character distinguishes all elements of the complement. -/
theorem Ramification.tame_faithful (h : p.Ramification P H)
    (g u : p.D) (hg : g.val ∈ H) (hu : u.val ∈ H) (he : p.character g = p.character u) :
    g = u := by
  have hp := (h.kernel (g*u⁻¹)).mp (by
    rw [map_mul,he,← map_mul,mul_inv_cancel,map_one])
  have one := Disjoint.le_bot h.disjoint (show (g*u⁻¹).val ∈ P ⊓ H from
    ⟨hp,H.mul_mem hg (H.inv_mem hu)⟩)
  exact mul_inv_eq_one.mp (Subtype.ext (Subgroup.mem_bot.mp one))

omit [CharP k 23] in
theorem completed_ring (p : i.InfinityChart k) :
    ∃ e : AdicCompletion (maximalIdeal (valuationSubring p.v)) (valuationSubring p.v) ≃+*
      PowerSeries k, ∀ x, e (AdicCompletion.of _ _ x) = localSeries p.v x :=
  completion p.v p.uniform fun a =>
    ⟨algebraMap (RatFunc k) _ (RatFunc.C a),(p.extendsBase _).trans (p.constants a)⟩

set_option maxHeartbeats 1200000 in
/-- In the same chart the degree-23 quotient different has exponent equal
to the Artin sum. The degree-253 different includes the tame contribution. -/
theorem Ramification.differents (h : p.Ramification P H) :
    ∃ (q : PowerSeries k) (f : i.Source k →ₐ[k] Fr k),
      Function.Injective f ∧ f (i.coeff k Polynomial.X) = (inc k (X^i.n))⁻¹ ∧
      f (i.target k) = (inc k q)⁻¹ ∧
      p.v (p.label.symm 0).val⁻¹ = inc k (up k (X^i.n)) ∧
      p.base (RatFunc.X⁻¹) = inc k (up k q) ∧
      (∃ g : i.GenericPoint k (i.Closure k), i.genericPointEquiv k _ g = p.label.symm 0 ∧
        ∀ x, p.v (g.val x) = fracUp k (f x)) ∧
      ∃ (h₁ : q.order = ↑(23 : ℕ)) (h₂ : (up k q).order = ↑(253 : ℕ)),
      Module.finrank (fracSub (by decide) h₁).fieldRange (Fr k) = 23 ∧
      Module.finrank (fracSub (by decide) h₂).fieldRange (Fr k) = 253 ∧
      (derivative q).order = ↑(22 + 2*i.conductor : ℕ) ∧
      artin p.act (p.filtration P) i.conductor = ((derivative q).order.toNat : ℚ) ∧
      Module.annihilator (PowerSeries k) Ω[PowerSeries k⁄(sub (by decide) h₁).range] =
        (Ideal.span {X} : Ideal (PowerSeries k)) ^ (22 + 2*i.conductor) ∧
      Module.annihilator (PowerSeries k) Ω[PowerSeries k⁄(sub (by decide) h₂).range] =
        (Ideal.span {X} : Ideal (PowerSeries k)) ^ (252 + 22*i.conductor) := by
  obtain ⟨U,q,hU,hu,hq,h₁,hd⟩ := i.infinity_quotient k
  obtain ⟨f,hf,hx,ht⟩ := i.quotient_embedding k U q hU hu hq
  obtain ⟨_,hb,hr⟩ := p.tower U q hU hu hq
  obtain ⟨_,h₂,hd₂⟩ := up_different q h₁ hd
  refine ⟨q,f,hf,hx,ht,hr,hb,p.square q f hx ht hr hb,h₁,h₂,
    field_degree (d := 23) (by decide) h₁,
    field_degree (by decide) h₂,hd,?_,different_power (d := 23) (by decide) h₁ hd,hd₂⟩
  rw [h.conductor,hd,ENat.toNat_natCast]
  norm_num

end InfinityChart

/-- Construct the quotient function field and discharge the
fraction-field hypothesis on the pole statements. -/
theorem quotient_place (i : Tail) (k : Type) [Field k] [CharP k 23] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Algebra (i.Source k) K)
      (_ : IsFractionRing (i.Source k) K) (_ : IsScalarTower k (i.Source k) K),
      ∃! v : Valuation K ℤᵐ⁰, v.IsTrivialOn k ∧ Function.Surjective v ∧
        1 < v (algebraMap (i.Source k) K (i.target k)) := by
  obtain ⟨U,q,hU,hu,hq,_,_⟩ := i.infinity_quotient k
  obtain ⟨f,hf,_,_⟩ := i.quotient_embedding k U q hU hu hq
  let : IsDomain (i.Source k) := Function.Injective.isDomain f hf
  let K := FractionRing (i.Source k)
  exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    i.normalized_pole_unique k K⟩

/-- No place, inertia or ramification hypothesis is required. -/
theorem inertia_at_infinity (i : Tail) (k : Type) [Field k] [CharP k 23] [IsAlgClosed k] :
    ∃ (p : i.InfinityChart k) (P H : Subgroup (i.Closure k ≃ₐ[RatFunc k] i.Closure k)),
      p.Ramification P H := by
  obtain ⟨p⟩ := i.infinity_chart k
  exact ⟨p,p.ramification⟩

end Mathieu.LocalTails.Tail
