import M23.Wewers.GlobalNodeField
import M23.Wewers.GlobalCompletionAction

/-! Transport on the node and on every coefficient reduction.
The coordinate over the opposite attachment has inverse weight. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Central
variable {R S T G : Type} [CommRing R] [CommRing S] [CommRing T] [Group G]

def Levels [Algebra S T] (φ : G →* (T ≃ₐ[S] T)) (c : R →+* T) : Prop :=
  ∀ r, let I := Ideal.span {c r}
       ∃ α : G →* ((T ⧸ I) ≃+* (T ⧸ I)),
         ∀ σ t, α σ (Ideal.Quotient.mk I t) = Ideal.Quotient.mk I (φ σ t)

theorem levels [Algebra S T] (φ : G →* (T ≃ₐ[S] T)) (c : R →+* T)
    (hc : ∀ r, ∃ t, algebraMap S T t = c r) : Levels φ c := by
  intro r I
  obtain ⟨t,ht⟩ := hc r
  have eq (σ : G) : I = I.map (φ σ).toRingEquiv.toRingHom := by
    unfold I
    rw [Ideal.map_span,Set.image_singleton,← ht]
    exact congrArg (fun x => Ideal.span {x}) ((φ σ).commutes t).symm
  let e (σ : G) := Ideal.quotientEquiv I I (φ σ).toRingEquiv (eq σ)
  have he (σ : G) (x : T) : e σ (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I (φ σ x) :=
    Ideal.quotientEquiv_mk _ _ _ _ _
  have one : e 1 = 1 := by
    apply RingEquiv.ext
    intro x
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [he,map_one];rfl
  have mul (a b : G) : e (a*b) = e a * e b := by
    apply RingEquiv.ext
    intro x
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective x
    change _ = e a (e b (Ideal.Quotient.mk I t))
    rw [he,he,he,map_mul];rfl
  exact ⟨⟨⟨e,one⟩,mul⟩,he⟩

variable [IsDomain R] [IsDomain T]
local notation "K" => FractionRing R
local notation "ρ" => algebraMap R (FractionRing R)
local notation "l" => algebraMap T (FractionRing T)

def Weights {η ζ : R} {j : Position} {rev : Bool} {c : R →+* T}
    {x y : T} {ι : Cover (ρ η) (ρ ζ) j →+* FractionRing T}
    (_ : Coordinates η ζ j rev c x y ι)
    (σ : Cover (ρ η) (ρ ζ) j ≃+* Cover (ρ η) (ρ ζ) j) (e : T ≃+* T) : Prop :=
  let u := AdjoinRoot.of (equation (ρ η) (ρ ζ) j)
  let Y := AdjoinRoot.root (equation (ρ η) (ρ ζ) j)
  (σ (u RatFunc.X) = u (RatFunc.C (ρ η)) * u RatFunc.X →
    e x = c (if rev then η^10 else η) * x) ∧
  ∀ ξ : R, σ (u RatFunc.X) = u RatFunc.X → σ Y = u (RatFunc.C (ρ ξ)) * Y →
    e x = x ∧ e y = c ξ * y

theorem weights {η ζ : R} {j : Position} {rev : Bool} {c : R →+* T}
    {x y : T} {ι : Cover (ρ η) (ρ ζ) j →+* FractionRing T}
    (h : Coordinates η ζ j rev c x y ι)
    (σ : Cover (ρ η) (ρ ζ) j ≃+* Cover (ρ η) (ρ ζ) j) (e : T ≃+* T)
    (hc : ∀ r, e (c r) = c r) (he : ∀ z, fraction e (ι z) = ι (σ z))
    (hη : IsPrimitiveRoot η 11) (hz : IsPrimitiveRoot ζ 12) :
    Weights h σ e := by
  obtain ⟨hC,hx,hy⟩ := h
  have hi := IsFractionRing.injective T (FractionRing T)
  have eq : l (e x) = oriented rev (ι (σ (AdjoinRoot.of (equation (ρ η) (ρ ζ) j) RatFunc.X))) := by
    rw [← he,hx]
    cases rev <;> simp [oriented,fraction_apply]
  constructor
  · intro hs
    apply hi
    rw [eq,hs,map_mul,hC,hx,map_mul]
    have hpow : l (c η)^10 = (l (c η))⁻¹ := by
      symm
      apply inv_eq_of_mul_eq_one_left
      rw [← pow_succ,← map_pow,← map_pow,hη.pow_eq_one,map_one,map_one]
    cases rev <;> simp [oriented,hpow,mul_comm]
  · intro ξ hs hy'
    refine ⟨hi (by rw [eq,hs,hx,oriented_twice]),hi ?_⟩
    have hn : l (c ζ) ≠ 0 := ((hz.isUnit (by decide)).map ((l).comp c)).ne_zero
    have hF : fraction e (factor rev j (l (c ζ))) = factor rev j (l (c ζ)) := by
      cases rev <;> simp [factor,location,fraction_apply,hc]
    have H := he (AdjoinRoot.root (equation (ρ η) (ρ ζ) j))
    rw [hy,hy',map_mul ι,hC,hy,map_mul,hF,fraction_apply,mul_left_comm (l (c ξ))] at H
    rw [map_mul]
    exact mul_left_cancel₀ (factor_ne rev j hn) H

end Mathieu.LocalTails.Global
