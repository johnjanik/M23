import M23.Wewers.GlobalOpen
import M23.Wewers.GlobalCompletionBranchQuotient

/-! Four affine base charts and the central line, all embedded in
K(a^11). Restricting their integral closures gives literally the same
functions on every adjacent open, equivariantly. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open IntegralNode Central Polynomial
variable {R E : Type} [CommRing R] [IsDomain R] [Field E]
local notation "K" => FractionRing R
local notation "Q" => (quotientBase (FractionRing R))
local notation "ρ" => algebraMap R (FractionRing R)

def tailBase (d : R) (rev : Bool) : R[X] →+* Q :=
  eval₂RingHom ((algebraMap K Q).comp ρ) (chartBase K d rev (v d))⁻¹

theorem tailBase_C (d : R) (rev : Bool) (r : R) :
    tailBase d rev (C r) = algebraMap K Q (ρ r) := eval₂_C _ _

theorem tailBase_X (d : R) (rev : Bool) :
    tailBase d rev X = (chartBase K d rev (v d))⁻¹ := eval₂_X _ _

theorem base_v_ne (d : R) (hd : d ≠ 0) (rev : Bool) : chartBase K d rev (v d) ≠ 0 := by
  apply right_ne_zero_of_mul (a := chartBase K d rev (u d))
  rw [← map_mul,uv,chartBase_C]
  exact (map_ne_zero_iff _ (algebraMap K Q).injective).mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hd)

variable [Algebra (quotientBase (FractionRing R)) E]
local notation "ι" => algebraMap (quotientBase (FractionRing R)) E

def Overlap {A B : Type} [CommRing A] [CommRing B] (f : A →+* Q) (g : B →+* Q)
    (x : A) (y : B) (E : Type) [Field E] [Algebra Q E] : Prop :=
  f x * g y = 1 ∧
  ∀ z : E, Away ((algebraMap Q E).comp f) x z ↔ Away ((algebraMap Q E).comp g) y z

theorem attach (d : R) (hd : d ≠ 0) (rev : Bool) :
    Overlap (chartBase K d rev) (tailBase d rev) (v d) X E := by
  have h : chartBase K d rev (v d) * tailBase d rev X = 1 := by
    rw [tailBase_X,mul_inv_cancel₀ (base_v_ne d hd rev)]
  refine ⟨h,overlap _ _ _ _ ?_ ?_ (axes R _).2 (line R)⟩
  · intro r
    change ι (chartBase K d rev (algebraMap R _ r)) = ι (tailBase d rev (C r))
    rw [chartBase_C,tailBase_C]
  · rw [RingHom.comp_apply,RingHom.comp_apply,← map_mul,h,map_one]

theorem middle (d d' : R) :
    Overlap (chartBase K d false) (chartBase K d' true) (u d) (u d') E := by
  have h : chartBase K d false (u d) * chartBase K d' true (u d') = 1 := by
    rw [chartBase_u,chartBase_u]
    exact mul_inv_cancel₀ (baseX_ne K false)
  refine ⟨h,overlap _ _ _ _ ?_ ?_ (axes R _).1 (axes R _).1⟩
  · intro r
    simp only [RingHom.comp_apply,chartBase_C]
  · rw [RingHom.comp_apply,RingHom.comp_apply,← map_mul,h,map_one]

theorem central (d : R) :
    Overlap (Branch.base R) (chartBase K d true) X (u d) E := by
  have h : Branch.base R X * chartBase K d true (u d) = 1 := by
    rw [chartBase_u,show Branch.base R X = baseX K from eval₂_X _ _]
    exact mul_inv_cancel₀ (baseX_ne K false)
  refine ⟨h,overlap _ _ _ _ ?_ ?_ (line R) (axes R _).1⟩
  · intro r
    change ι (Branch.base R (C r)) = ι (chartBase K d true (algebraMap R _ r))
    rw [Branch.base_C,chartBase_C]
  · rw [RingHom.comp_apply,RingHom.comp_apply,← map_mul,h,map_one]

theorem away_action {A : Type} [CommRing A] (f : A →+* Q) (x : A)
    (σ : E ≃ₐ[Q] E) (z : E) :
    Away ((ι).comp f) x (σ z) ↔ Away ((ι).comp f) x z := by
  have h (τ : E ≃ₐ[Q] E) (w : E) (hw : Away ((ι).comp f) x w) :
      Away ((ι).comp f) x (τ w) := by
    obtain ⟨n,hn⟩ := hw
    refine ⟨n,?_⟩
    simpa only [map_mul,map_pow,RingHom.comp_apply,AlgEquiv.commutes] using invariant f τ _ hn
  exact ⟨fun hz => by simpa using h σ.symm _ hz,h σ z⟩

end Mathieu.LocalTails.Global
