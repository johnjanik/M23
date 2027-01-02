import M23.Wewers.GlobalCompletionBranchScale

/-! Coordinate formulas for the transported generators. The wild
generator acts on q by ξ^a, where ma = 1 modulo 23. This calculation
uses the cleared coordinate, also along the pole orbit. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open PowerSeries Global
variable {R : Type} [CommRing R] [IsDomain R]
local notation "K" => FractionRing R
local notation "B" => RatFunc (FractionRing R)
local notation "S" => PowerSeries R
local notation "L" => FractionRing (PowerSeries R)
local notation "j₀" => algebraMap (PowerSeries R) (FractionRing (PowerSeries R))
local notation "ρ" => algebraMap R (FractionRing R)
variable {E : Type} [Field E] [Algebra (RatFunc (FractionRing R)) E] [FiniteDimensional (RatFunc (FractionRing R)) E]

theorem vertical_disk {w ξ : R} {f : S →+* S} {ι : E →+* L}
    (h : Compared (generic R) (translation w) f ι)
    (hi : Function.Injective f) (hc : ∀ r, f (C r) = C r)
    (hs : ∀ p, ι (algebraMap B E (generic R p)) = j₀ (f (translation w p)))
    {z : S} {a b : ℕ} (hq : z^a = f X ^ b * X)
    (τ : E ≃+* E) (ht : ∀ r, τ (algebraMap B E r) = algebraMap B E r)
    {Z : E} (hz : ι Z = j₀ z) (hz' : τ Z = algebraMap B E (RatFunc.C (ρ ξ)) * Z) :
    ∃ r : S ≃+* S, (∀ p, r (f p) = f p) ∧ (∀ x, fraction r (ι x) = ι (τ x)) ∧
      r z = C ξ * z ∧ r X = C ξ ^ a * X := by
  obtain ⟨r,⟨hr,he⟩,_⟩ := h.transfer h generic_fraction (RingEquiv.refl _)
    (RingEquiv.refl _) τ (fun _ => rfl) (fun p => ht (generic R p))
  change ∀ p, r (f p) = f p at hr
  have hv : ι (algebraMap B E (RatFunc.C (ρ ξ))) = j₀ (C ξ) := by
    rw [← generic_C,hs,show translation w (Polynomial.C ξ) = C ξ from Polynomial.eval₂_C _ _,hc]
  have hZ : r z = C ξ * z := by
    apply IsFractionRing.injective S L
    rw [← fraction_apply,← hz,he,hz',map_mul,hv,hz,map_mul]
  refine ⟨r,hr,he,hZ,?_⟩
  have hn := (map_ne_zero_iff f hi).mpr (X_ne_zero (R := R))
  apply mul_left_cancel₀ (pow_ne_zero b hn)
  have hu := congrArg r hq
  rw [map_pow,hZ,mul_pow,hq,map_mul,map_pow,hr] at hu
  rw [← hu,mul_left_comm]

omit [FiniteDimensional (RatFunc (FractionRing R)) E] in
theorem horizontal_poly {η : R} (hη : IsPrimitiveRoot η 11) (σ : E ≃+* E)
    (hx : σ (algebraMap B E RatFunc.X) = algebraMap B E (RatFunc.C (ρ η)) *
      algebraMap B E RatFunc.X)
    (hc : ∀ c, σ (algebraMap B E (RatFunc.C c)) = algebraMap B E (RatFunc.C c)) :
    ∀ p, σ (algebraMap B E (generic R p)) = algebraMap B E (generic R (rotatePoly hη p)) := by
  let j := (algebraMap B E).comp (generic R)
  have eq : σ.toRingHom.comp j = j.comp (scalePoly η) := by
    apply Polynomial.ringHom_ext
    · intro r
      change σ (algebraMap B E (generic R (Polynomial.C r))) =
        algebraMap B E (generic R (scalePoly η (Polynomial.C r)))
      rw [scalePoly_C,generic_C,hc]
    · change σ (algebraMap B E (generic R Polynomial.X)) =
        algebraMap B E (generic R (scalePoly η Polynomial.X))
      rw [scalePoly_X,map_mul,map_mul,generic_X,generic_C,hx]
  exact DFunLike.congr_fun eq

theorem horizontal_disk {η ζ : R} (hη : IsPrimitiveRoot η 11)
    (j : Position) (s : Bool) (i : Fin 11)
    {f f' : S →+* S} {ι ι' : E →+* L}
    (h : Compared (generic R) (translation (point η ζ j s (rotate i))) f ι)
    (h' : Compared (generic R) (translation (point η ζ j s i)) f' ι')
    (σ : E ≃+* E)
    (hx : σ (algebraMap B E RatFunc.X) = algebraMap B E (RatFunc.C (ρ η)) *
      algebraMap B E RatFunc.X)
    (hc : ∀ c, σ (algebraMap B E (RatFunc.C c)) = algebraMap B E (RatFunc.C c)) :
    ∃! r : S ≃+* S, (∀ y, r (f y) = f' (rescale η y)) ∧
      ∀ z, fraction r (ι z) = ι' (σ z) :=
  h.transfer h' generic_fraction (rotatePoly hη) (rotateSeries hη) σ
    (rotated_translation hη ζ j s i) (horizontal_poly hη σ hx hc)

end Mathieu.LocalTails.Central.Branch
