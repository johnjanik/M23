import M23.Wewers.KummerTails
import M23.Wewers.CentralAffine
import M23.Wewers.CentralWitness
import M23.Wewers.TameLevels
import M23.Wewers.TailMonodromy
import M23.Wewers.AuxiliaryGeneric

/-!
Both attachment coordinates of one and the same marked central equation.
This is a statement about the equations, their transforms and the tame
quotients. No identification of marked boundary algebras is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial Central IsLocalRing

private theorem indices : ∀ j : Position,
    (primitive j).delta = 11-jump j ∧ (fresh j).delta = 11-jump j ∧
    (primitive j).conductor < 11 ∧ ¬(fresh j).conductor < 11 ∧
    jump (flip j) = jump j := by decide

variable {R K k : Type} [CommRing R] [Field K] [Field k]
  {ι : R →+* K} {φ : R →+* k} {η ζ ξ : R}

def normalized (i : Tail) (α c x : K) :=
  (i.numerator α).eval x / (i.denominator α c).eval x

theorem marked_charts (g : GeometricData ι φ η ζ ξ) (j : Position) :
    let b := location (ι ζ) j
    let r := location (ι ζ) (flip j)
    (∀ x : K, value (11-jump j) (ι η) r x =
      (b^4)^23 * (primitive j).normalized (ι η) b x) ∧
    (∀ x : K, x ≠ 0 → value (11-jump j) (ι η) r x⁻¹ =
      (fresh j).normalized (ι η) r x) := by
  obtain ⟨ha,hb,hp,hf,_⟩ := indices j
  constructor
  · intro x
    simpa only [normalized,denominator,numerator,direction,ite_eq_left hp,ha,eval_comp,eval_mul,
      eval_C,eval_X] using marked_origin (g.eta.map_of_injective g.inj)
        (g.zeta.map_of_injective g.inj) j x
  · intro x hx
    simpa only [normalized,denominator,numerator,direction,ite_eq_right hf,hb,eval_comp,eval_mul,
      eval_C,eval_X] using marked_infinity (ι η) (ι ζ) j x hx

variable [CharP k 23]
open WittBase
attribute [local instance] Auxiliary.model_domain Auxiliary.model_free FractionRing.liftAlgebra

/-- The local equations and the two special-fibre covers use a common
coefficient map. The tame conditions also hold after arbitrary base change
to a nontrivial ring where 23 is nilpotent. -/
structure Attachment (i : Tail) (φ : R →+* k) (η c : R) : Prop where
  transform : ∃ ϖ D L, i.Transform η c ϖ φ D L
  residue : Auxiliary.Verified i (0 : k)
  auxiliary_galois : IsGalois (FractionRing k[X]) (FractionRing (Auxiliary.Model i (0 : k)))
  auxiliary_degree : Module.finrank (FractionRing k[X]) (FractionRing (Auxiliary.Model i (0 : k))) = 253
  tame : ∀ (S : Type) [CommRing S] [Nontrivial S], IsNilpotent (23 : S) → i.TameChart S
  tower : ∀ n : ℕ, i.TameChart (ZMod (23^(n+1)))
  completed : letI := i.completedMap.toAlgebra
              Nonempty (Module.Basis (Fin 23) Disk i.Completed)
  generic_sheets : Fintype.card (i.Sheets k) = 23
  splitting : IsSplittingField (i.LiftBase k) (i.LiftField k) (i.liftedEquation k)
  base : i.LiftBase k = (WittFixed.fracMap (RatFunc k) (i.Closure k)).fieldRange

theorem attachment (g : GeometricData ι φ η ζ ξ) (j : Position)
    (i : Tail) (hd : i.delta = 11-jump j) : i.Attachment φ η (ζ^exponent j) := by
  have hc : (ζ^exponent j)^i.delta = 1 := by
    have hm : ∀ l, 12 ∣ exponent l * (11 - jump l) := by decide
    obtain ⟨a,ha⟩ := hm j
    rw [hd,← pow_mul,ha,pow_mul,g.zeta.pow_eq_one,one_pow]
  have hn : φ (ζ^exponent j) ≠ 1 := by
    rw [map_pow]; exact (location_signature g.red_zeta j).1
  obtain ⟨ϖ,e,hz⟩ := g.scales i.conductor (by cases i <;> decide)
  exact ⟨⟨ϖ,i.transform g.label hc φ hn e hz⟩, Auxiliary.model _ _,
    (Auxiliary.model_galois _ _).1, Auxiliary.model_finrank _ _,
    fun S _ _ => i.tame_chart S, i.tame_levels, i.completedMap_basis,
    i.generic_sheets k, i.lifted_closure k, i.lifted_base k⟩

theorem attachments (g : GeometricData ι φ η ζ ξ) (j : Position) :
    (primitive j).Attachment φ η (ζ^exponent j) ∧
    (fresh j).Attachment φ η (ζ^exponent (flip j)) := by
  obtain ⟨ha,hb,_,_,hf⟩ := indices j
  exact ⟨attachment g j _ ha, attachment g (flip j) _ (by rw [hf]; exact hb)⟩

/-- All five positions, both directions and all coefficient levels.
The mixed-characteristic witness is a local domain, with no discreteness
or global gluing claim. -/
theorem two_tails :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : CharZero A) (_ : IsLocalRing A)
      (_ : CharP (ResidueField A) 23), ∃ a b u : A,
        GeometricData (algebraMap A (FractionRing A)) (residueClosure A) a b u ∧
        ∀ j : Position,
          Module.finrank A[X] (AffineCover X (C a) (C b) j) = 253 ∧
          (primitive j).Attachment (residueClosure A) a (b^exponent j) ∧
          (fresh j).Attachment (residueClosure A) a (b^exponent (flip j)) := by
  obtain ⟨A,inst,hd,hc,hl,hr,a,b,u,g⟩ := geometric_witness
  exact ⟨A,inst,hd,hc,hl,hr,a,b,u,g,fun j => ⟨(affine_line a b j).2.2,attachments g j⟩⟩

end Mathieu.LocalTails.Tail
