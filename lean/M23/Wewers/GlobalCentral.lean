import M23.Wewers.GlobalOrder
import M23.Wewers.GlobalScaling
import M23.Wewers.GlobalVerticalEquation
import M23.Wewers.GlobalCompletionBranchQuotient

/-! Specialization at the generic point of the central component.
The ring under consideration is the localization of the global
integral closure. It is a DVR in the specified Kummer field. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Central Central.Branch Polynomial IsLocalRing

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
local notation "K" => FractionRing R
local notation "k" => ResidueField R
local notation "ρ" => IsLocalRing.residue R
local notation "ι" => algebraMap R (FractionRing R)
local notation "B" => RatFunc (FractionRing R)
local notation "D" => RatFunc (ResidueField R)

def CentralOrder (π η ζ : R) (j : Position) : Prop :=
  let U := equation (ι η) (ι ζ) j
  let V := equation 2 (ρ ζ) j
  let E := AdjoinRoot U
  let F := AdjoinRoot V
  let u := AdjoinRoot.of U
  let v := AdjoinRoot.of V
  let M := (verticalPrime R).primeCompl
  ∃ (hu : Irreducible U) (hv : Irreducible V),
    letI : Fact (Irreducible U) := ⟨hu⟩
    letI : Fact (Irreducible V) := ⟨hv⟩
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : IsLocalRing A)
      (_ : IsDiscreteValuationRing A) (_ : Algebra R[X] A) (l : A →+* B) (m : A →+* D),
      let f := u.comp l
      let p := v.comp m
      IsLocalization M A ∧
      (∀ q, l (algebraMap R[X] A q) = generic R q) ∧
      (∀ q, m (algebraMap R[X] A q) = algebraMap (Polynomial k) D (q.map ρ)) ∧
      (∀ z, f.IsIntegralElem z ↔ ∃ t : M,
        (u.comp (generic R)).IsIntegralElem (u (generic R t) * z)) ∧
      Order f p (algebraMap R[X] A (C π)) (AdjoinRoot.root U) (AdjoinRoot.root V) ∧
      ∀ (σ : E ≃+* E) (α : F ≃+* F),
        (∀ c, σ (u (RatFunc.C c)) = u (RatFunc.C c)) →
        (∀ c, α (v (RatFunc.C c)) = v (RatFunc.C c)) →
        σ (u RatFunc.X) = u (RatFunc.C (ι η)) * u RatFunc.X →
        α (v RatFunc.X) = v (RatFunc.C 2) * v RatFunc.X →
        ∀ a, ∃ b, σ (f a) = f b ∧ α (p a) = p b

variable [CharP (ResidueField R) 23]

set_option maxHeartbeats 900000 in
theorem central_order {π η ζ : R} (hπ : Irreducible π)
    (hη : IsPrimitiveRoot η 11) (hz : IsPrimitiveRoot ζ 12) (he : ρ η = 2)
    (hz' : IsPrimitiveRoot (ρ ζ) 12) (j : Position) : CentralOrder π η ζ j := by
  let U := equation (ι η) (ι ζ) j
  let V := equation 2 (ρ ζ) j
  let u := AdjoinRoot.of U
  let v := AdjoinRoot.of V
  have hu : Irreducible U := equation_irreducible
    (hη.map_of_injective (IsFractionRing.injective R K))
    (hz.map_of_injective (IsFractionRing.injective R K)) j
  have hv : Irreducible V := equation_irreducible primitive_two hz' j
  have : Fact (Irreducible U) := ⟨hu⟩
  have : Fact (Irreducible V) := ⟨hv⟩
  obtain ⟨A,cr,dom,loc,dvr,alg,l,m,frac,surj,hl,hm,localA,kern⟩ := vertical hπ
  obtain ⟨b,h₁,h₂⟩ := vertical_rhs η ζ j l m hl hm localA
  rw [he] at h₂
  refine ⟨hu,hv,A,cr,dom,loc,dvr,alg,l,m,localA,hl,hm,?_,
    order_at m surj kern l frac b (U := U) (V := V) (degree _ _ _) h₁ h₂,?_⟩
  · exact restrict_iff (verticalPrime R).primeCompl (u.comp (generic R)) (u.comp l)
      (fun t => congrArg u (hl t))
  · intro σ α hc hd hx hy
    apply scaling_pair η (u.comp l) (v.comp m) σ α
    · intro t
      rw [RingHom.comp_apply,hm,map_eq_zero_iff _ v.injective]
      exact map_eq_zero_iff _ (IsFractionRing.injective (Polynomial k) D)
    · intro r
      rw [RingHom.comp_apply,hl,generic_C];exact hc _
    · simp only [RingHom.comp_apply,hl,generic_C,generic_X]
      exact hx
    · intro r
      rw [RingHom.comp_apply,hm,map_C,RatFunc.algebraMap_C];exact hd _
    · simp only [RingHom.comp_apply,hm,map_C,map_X,RatFunc.algebraMap_C,RatFunc.algebraMap_X,he]
      exact hy

end Mathieu.LocalTails.Global
