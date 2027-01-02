import M23.Wewers.CentralGalois
import M23.Wewers.GlobalGroup
import M23.Wewers.IntegralMatchPointed

/-! Transport of the chosen pair of deck generators. All equations
refer to the automorphisms on the marked branch disks, including the
specific Kummer correction in the image of the generator Y. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Global
open Central Marking Polynomial

theorem multiplier_values (j : Position) :
    multiplier (11-jump j) = 3 ∨ multiplier (11-jump j) = 13 := by
  revert j
  decide +kernel

def markedHorizontal (j : Position) : inertia := ⟨Marking.horizontal j,horizontal_inertia j⟩
def markedVertical : inertia := ⟨G₂,(show wild ≤ inertia from Subgroup.le_normalizer)
  (Subgroup.mem_zpowers G₂)⟩

theorem marked_generators (j : Position) :
    markedVertical * markedHorizontal j =
      markedHorizontal j * markedVertical ^ multiplier (11-jump j) ∧
    markedVertical * markedHorizontal j ≠ markedHorizontal j * markedVertical := by
  have he : markedVertical * markedHorizontal j =
      markedHorizontal j * markedVertical ^ multiplier (11-jump j) :=
    Subtype.ext (horizontal_relation j)
  refine ⟨he,?_⟩
  intro eq
  have ho : orderOf markedVertical = 23 := by
    have : Fact (Nat.Prime 23) := ⟨by decide⟩
    exact orderOf_eq_prime (Subtype.ext wild_power)
      (fun e => wild_nontrivial (congrArg Subtype.val e))
  have hh := mul_left_cancel (he.symm.trans eq)
  have hn : markedVertical ^ multiplier (11-jump j) = markedVertical ^ 1 :=
    hh.trans (pow_one _).symm
  rw [pow_eq_pow_iff_modEq,ho] at hn
  exact (show ∀ j, ¬ multiplier (11-jump j) ≡ 1 [MOD 23] by decide +kernel) j hn

variable {K : Type} [Field K] {η ζ ξ : K}
variable {j : Position}
local notation "Q" => quotientBase K
local notation "E" => Cover η ζ j
local notation "P" => equation η ζ j
local notation "u" => AdjoinRoot.of P
local notation "y" => AdjoinRoot.root P
local notation "G" => (E ≃ₐ[Q] E)

private theorem on_ratfunc {L : Type} [Field L] (f g : RatFunc K →+* L)
    (hc : ∀ c, f (RatFunc.C c) = g (RatFunc.C c)) (hx : f RatFunc.X = g RatFunc.X) :
    f = g := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
  apply Polynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,RingHom.comp_apply,RatFunc.algebraMap_C,hc]
  · rw [RingHom.comp_apply,RingHom.comp_apply,RatFunc.algebraMap_X,hx]

variable [Fact (Irreducible (equation η ζ j))]

theorem deck_card (j : Position) [Fact (Irreducible (equation η ζ j))]
    (hη : IsPrimitiveRoot η 11) (hξ : IsPrimitiveRoot ξ 23) :
    Nat.card (Cover η ζ j ≃ₐ[Q] Cover η ζ j) = 253 := by
  have : FiniteDimensional Q (Cover η ζ j) := .of_finrank_pos (by rw [total_degree]; decide)
  have := galois (ζ := ζ) j hη hξ
  rw [IsGalois.card_aut_eq_finrank,total_degree]

theorem deck_generators (hξ : IsPrimitiveRoot ξ 23) (σ τ : G)
    (hσ : σ (u RatFunc.X) = u (RatFunc.C η) * u RatFunc.X)
    (hc : ∀ c, σ (u (RatFunc.C c)) = u (RatFunc.C c))
    (hy : σ y = y ^ multiplier (11-jump j) * u (correction (11-jump j)
      (RatFunc.C η) (RatFunc.C (location ζ (flip j))) RatFunc.X))
    (hτ : τ y = u (RatFunc.C ξ) * y) (ht : ∀ p, τ (u p) = u p) :
    τ*σ = σ*τ^multiplier (11-jump j) ∧ τ*σ ≠ σ*τ := by
  let m := multiplier (11-jump j)
  let w := u (RatFunc.C ξ)
  have hw : IsPrimitiveRoot w 23 :=
    (hξ.map_of_injective RatFunc.C_injective).map_of_injective (AdjoinRoot.of P).injective
  have hn : y ≠ 0 := by
    intro e
    have hr := root_equation η ζ j
    rw [e,zero_pow (by decide : 23 ≠ 0)] at hr
    exact ((map_ne_zero_iff _ (AdjoinRoot.of P).injective).mpr (ratio_ne_zero _ _ _)) hr.symm
  have py (n : ℕ) : (τ ^ n) y = w ^ n * y := by
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul,AlgEquiv.one_apply]
    | succ n ih =>
      unfold w at ih ⊢
      rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,ht,hτ,← mul_assoc,← pow_succ]
  have pu (n : ℕ) (p) : (τ ^ n) (u p) = u p := by
    induction n with
    | zero => rw [pow_zero,AlgEquiv.one_apply]
    | succ n ih => rw [pow_succ',AlgEquiv.mul_apply,ih,ht]
  have e : (τ * σ) y = w ^ m * σ y := by
    rw [AlgEquiv.mul_apply,hy,map_mul,ht,map_pow,hτ,mul_pow,mul_assoc]
  refine ⟨?_,?_⟩
  · suffices he : (τ*σ).toAlgHom = (σ*τ^m).toAlgHom from
      AlgEquiv.ext (AlgHom.congr_fun he)
    apply AdjoinRoot.algHom_ext'
    · apply AlgHom.ext
      intro p
      suffices he : (τ*σ).toRingEquiv.toRingHom.comp u = (σ*τ^m).toRingEquiv.toRingHom.comp u
        from DFunLike.congr_fun he p
      apply on_ratfunc
      · intro c
        change τ (σ (u (RatFunc.C c))) = σ ((τ^m) (u (RatFunc.C c)))
        rw [hc,ht,pu,hc]
      · change τ (σ (u RatFunc.X)) = σ ((τ^m) (u RatFunc.X))
        rw [pu,hσ,map_mul,ht,ht]
    · change (τ*σ) y = σ ((τ^m) y)
      rw [e,py,map_mul,map_pow,show σ w = w from hc ξ]
  · intro he
    rw [he,AlgEquiv.mul_apply,hτ,map_mul,hc] at e
    have ha : w ^ 1 = w ^ m := (pow_one _).trans
      (mul_right_cancel₀ ((map_ne_zero_iff _ σ.injective).mpr hn) e)
    exact (show ∀ j, 1 ≠ multiplier (11-jump j) by decide +kernel) j
      (hw.pow_inj (by decide) ((show ∀ j, multiplier (11-jump j) < 23 by decide +kernel) j) ha)

/-- The given pair of horizontal and vertical actions on the Kummer
field determines a labelling by the marked inertia on the special map. -/
theorem deck_transport (hη : IsPrimitiveRoot η 11) (hξ : IsPrimitiveRoot ξ 23)
    (hd : Nat.card inertia = 253) (σ τ : G)
    (hσ : σ (u RatFunc.X) = u (RatFunc.C η) * u RatFunc.X)
    (hc : ∀ c, σ (u (RatFunc.C c)) = u (RatFunc.C c))
    (hy : σ y = y ^ multiplier (11-jump j) * u (correction (11-jump j)
      (RatFunc.C η) (RatFunc.C (location ζ (flip j))) RatFunc.X))
    (hτ : τ y = u (RatFunc.C ξ) * y) (ht : ∀ p, τ (u p) = u p) :
    ∃ e : G ≃* inertia, (e σ).val = Marking.horizontal j ∧ (e τ).val = G₂ := by
  obtain ⟨hr,hn⟩ := deck_generators (η := η) (ζ := ζ) (j := j) hξ σ τ hσ hc hy hτ ht
  obtain ⟨hr',hn'⟩ := marked_generators j
  obtain ⟨e,hs,ht'⟩ := deck_equiv (deck_card (ζ := ζ) j hη hξ) hd σ τ
    (markedHorizontal j) markedVertical (multiplier_values j) hr hr' hn hn'
  exact ⟨e,congrArg Subtype.val hs,congrArg Subtype.val ht'⟩

end Mathieu.LocalTails.Global
