import M23.Wewers.CentralModel
import Mathlib.FieldTheory.Galois.Basic

/-!
Explicit deck transformations of the generic central extension over K(a^11).
The two eigenvalues force the automorphism group to have order 11 · 23.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central
open Polynomial
variable {K : Type*} [Field K] {η ζ : K}

private theorem scaling (hη : IsPrimitiveRoot η 11) :
    ∃ σ : RatFunc K →ₐ[quotientBase K] RatFunc K,
      σ RatFunc.X = RatFunc.C η * RatFunc.X ∧ ∀ c : K, σ (RatFunc.C c) = RatFunc.C c := by
  let x := RatFunc.C η * RatFunc.X
  have ht : Transcendental K x := by
    intro h
    have a := (isAlgebraic_algebraMap (A := RatFunc K) η⁻¹).mul h
    change IsAlgebraic K (RatFunc.C η⁻¹ * (RatFunc.C η * RatFunc.X)) at a
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hη.ne_zero (by decide)), map_one, one_mul] at a
    exact RatFunc.transcendental_X a
  let φ : K[X] →ₐ[K] RatFunc K := aeval x
  have hin : Function.Injective φ := transcendental_iff_injective.mp ht
  let σ := RatFunc.liftAlgHom φ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ hin)
  have hx : σ RatFunc.X = x := by
    rw [← RatFunc.algebraMap_X]
    have e := RatFunc.liftAlgHom_apply_div φ
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective φ hin) X 1
    rw [map_one, map_one, div_one, div_one] at e
    exact e.trans (aeval_X x)
  have fix : σ.comp (quotientBase K).val = (quotientBase K).val := by
    apply IntermediateField.adjoin_algHom_ext
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    change σ (RatFunc.X ^ 11) = RatFunc.X ^ 11
    rw [map_pow, hx, show x = _ from rfl, mul_pow, ← map_pow, hη.pow_eq_one, map_one, one_mul]
  exact ⟨{ σ.toRingHom with commutes' := fun c => AlgHom.congr_fun fix c },
    hx, fun c => σ.commutes c⟩

private theorem X_away (u : K) : (RatFunc.X : RatFunc K)^11 ≠ RatFunc.C u := by
  intro h
  have e : (X : K[X]) ^ 11 = C u := by
    apply RatFunc.algebraMap_injective
    rwa [map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have e' := congrArg natDegree e
  rw [natDegree_X_pow,natDegree_C] at e'
  exact absurd e' (by decide)

private theorem transformed_ratio (hη : IsPrimitiveRoot η 11)
    (σ : RatFunc K →ₐ[quotientBase K] RatFunc K)
    (hx : σ RatFunc.X = RatFunc.C η * RatFunc.X)
    (hc : ∀ c : K, σ (RatFunc.C c) = RatFunc.C c)
    (d : ℕ) (hd : d = 3 ∨ d = 4) (r : K) :
    σ (ratio d η r) = ratio d η r ^ multiplier d *
      correction d (RatFunc.C η) (RatFunc.C r) RatFunc.X ^ 23 := by
  rw [ratio_eq_value, ← covariance d hd (hη.map_of_injective RatFunc.C_injective)
    _ _ (by simpa only [map_one] using X_away (1 : K))
    (by rw [← map_pow]; exact X_away _)]
  simp only [value, term, map_prod, map_pow, map_div₀, map_sub, map_mul, hx, hc]

variable (j : Position) [Fact (Irreducible (equation η ζ j))]

private theorem extend (σ : RatFunc K →ₐ[quotientBase K] RatFunc K) (b : Cover η ζ j)
    (hb : b^23 = AdjoinRoot.of (equation η ζ j)
      (σ (ratio (11-jump j) η (location ζ (flip j))))) :
    ∃ τ : Cover η ζ j ≃ₐ[quotientBase K] Cover η ζ j,
      τ (AdjoinRoot.root (equation η ζ j)) = b ∧
      ∀ a, τ (AdjoinRoot.of (equation η ζ j) a) = AdjoinRoot.of (equation η ζ j) (σ a) := by
  let i := (IsScalarTower.toAlgHom (quotientBase K) (RatFunc K) (Cover η ζ j)).comp σ
  have h : (equation η ζ j).eval₂ i.toRingHom b = 0 := by
    change eval₂ i.toRingHom b (X ^ 23 - C (ratio (11-jump j) η (location ζ (flip j)))) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    exact hb
  let E : Cover η ζ j →ₐ[quotientBase K] Cover η ζ j := AdjoinRoot.liftAlgHom (equation η ζ j) i b h
  have : FiniteDimensional (quotientBase K) (Cover η ζ j) :=
    FiniteDimensional.of_finrank_pos (by rw [total_degree]; decide)
  exact ⟨AlgEquiv.ofBijective E (AlgHom.bijective (S := Cover η ζ j) E), AdjoinRoot.liftAlgHom_root _ i b h,
    fun a => AdjoinRoot.liftAlgHom_of _ i b h a⟩

local notation "q" => equation η ζ j
local notation "a" => AdjoinRoot.of q RatFunc.X
local notation "y" => AdjoinRoot.root q
local notation "G" => (Cover η ζ j ≃ₐ[quotientBase K] Cover η ζ j)

/-- A lift of the generator of the order-eleven action on the a-line. -/
theorem horizontal (hη : IsPrimitiveRoot η 11) :
    ∃ σ : G, σ a = AdjoinRoot.of q (RatFunc.C η) * a ∧
      (∀ c : K, σ (AdjoinRoot.of q (RatFunc.C c)) = AdjoinRoot.of q (RatFunc.C c)) ∧
      (∀ b, ∃ c, σ (AdjoinRoot.of q b) = AdjoinRoot.of q c) ∧
      σ y = y ^ multiplier (11-jump j) * AdjoinRoot.of q
        (correction (11-jump j) (RatFunc.C η) (RatFunc.C (location ζ (flip j))) RatFunc.X) := by
  obtain ⟨φ,hx,hc⟩ := scaling hη
  let d := 11-jump j
  let r := location ζ (flip j)
  have hd : d = 3 ∨ d = 4 := by unfold d jump; split <;> decide
  let b := y ^ multiplier d *
    AdjoinRoot.of q (correction d (RatFunc.C η) (RatFunc.C r) RatFunc.X)
  have hb : b ^ 23 = AdjoinRoot.of q (φ (ratio d η r)) := by
    unfold b
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, root_equation,
      transformed_ratio hη φ hx hc d hd, map_mul, map_pow, map_pow]
  obtain ⟨σ,hy,he⟩ := extend j φ b hb
  refine ⟨σ,?_,?_,fun c => ⟨_,he c⟩,hy⟩
  · rw [he,hx,map_mul]
  · intro c
    rw [he,hc]

/-- Multiplication of the Kummer coordinate fixes the full a-line. -/
theorem vertical (ξ : K) (hξ : IsPrimitiveRoot ξ 23) :
    ∃ τ : G, τ y = AdjoinRoot.of q (RatFunc.C ξ) * y ∧
      ∀ b : RatFunc K, τ (AdjoinRoot.of q b) = AdjoinRoot.of q b := by
  let φ := AlgHom.id (↥(quotientBase K)) (RatFunc K)
  let b := AdjoinRoot.of q (RatFunc.C ξ) * y
  have hb : b ^ 23 = AdjoinRoot.of q
      (φ (ratio (11-jump j) η (location ζ (flip j)))) := by
    unfold b
    rw [mul_pow, ← map_pow, ← map_pow, hξ.pow_eq_one, map_one, map_one,
      one_mul, root_equation]
    rfl
  exact extend j φ b hb

private theorem eigen_dvd {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (σ : E ≃ₐ[F] E) {x u : E} (hx : x ≠ 0) (hu : IsPrimitiveRoot u n)
    (h : σ x = u * x) (fixed : σ u = u) :
    n ∣ Nat.card (E ≃ₐ[F] E) := by
  have e (m : ℕ) : (σ ^ m) x = u ^ m * x := by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_mul, AlgEquiv.one_apply]
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, fixed, h,
        ← mul_assoc, ← pow_succ]
  apply (hu.pow_eq_one_iff_dvd _).mp
  apply mul_right_cancel₀ hx
  rw [← e, pow_card_eq_one', AlgEquiv.one_apply, one_mul]

private theorem root_ne_zero : y ≠ 0 := by
  intro h
  have e := root_equation η ζ j
  rw [h,zero_pow (by decide : 23 ≠ 0)] at e
  exact ((map_ne_zero_iff _ (AdjoinRoot.of q).injective).mpr (ratio_ne_zero _ _ _)) e.symm

/-- The two generators do not commute. Conjugation by the inverse of
the horizontal generator raises the vertical one to 13 or 3. -/
theorem conjugation (hη : IsPrimitiveRoot η 11) {ξ : K} (hξ : IsPrimitiveRoot ξ 23) :
    ∃ σ τ : G, τ * σ = σ * τ ^ multiplier (11-jump j) ∧ τ * σ ≠ σ * τ := by
  obtain ⟨σ,_,hc,hs,hy⟩ := horizontal (ζ := ζ) j hη
  obtain ⟨τ,ht,hb⟩ := vertical (η := η) (ζ := ζ) j ξ hξ
  let u := AdjoinRoot.of q (RatFunc.C ξ)
  let m := multiplier (11-jump j)
  have hu : IsPrimitiveRoot u 23 :=
    (hξ.map_of_injective RatFunc.C_injective).map_of_injective (AdjoinRoot.of q).injective
  have e (k : ℕ) : (τ ^ k) y = u ^ k * y := by
    induction k with
    | zero => rw [pow_zero,pow_zero,one_mul,AlgEquiv.one_apply]
    | succ k ih =>
      unfold u at ih ⊢
      rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,hb,ht,← mul_assoc,← pow_succ]
  have f (k : ℕ) (b : RatFunc K) : (τ ^ k) (AdjoinRoot.of q b) = AdjoinRoot.of q b := by
    induction k with
    | zero => rw [pow_zero,AlgEquiv.one_apply]
    | succ k ih => rw [pow_succ',AlgEquiv.mul_apply,ih,hb]
  have E : (τ * σ) y = u ^ m * σ y := by
    rw [AlgEquiv.mul_apply, hy, map_mul, hb, map_pow, ht, mul_pow, mul_assoc]
  refine ⟨σ,τ,?_,?_⟩
  · suffices H : (τ * σ).toAlgHom = (σ * τ ^ m).toAlgHom from
      AlgEquiv.ext (AlgHom.congr_fun H)
    apply AdjoinRoot.algHom_ext'
    · apply AlgHom.ext
      intro b
      obtain ⟨c,h⟩ := hs b
      change τ (σ (AdjoinRoot.of q b)) = σ ((τ^m) (AdjoinRoot.of q b))
      rw [h,hb,f,h]
    · change (τ * σ) y = σ ((τ^m) y)
      rw [E,e,map_mul,map_pow,show σ u = u from hc ξ]
  · intro h
    rw [h,AlgEquiv.mul_apply,ht,map_mul,hc] at E
    have he : u ^ 1 = u ^ m := by
      rw [pow_one]
      exact mul_right_cancel₀ ((map_ne_zero_iff _ σ.injective).mpr (root_ne_zero j)) E
    have hm : m = 13 ∨ m = 3 := by
      unfold m jump
      split <;> decide +kernel
    exact (by omega : 1 ≠ m) (hu.pow_inj (by decide) (by omega) he)

/-- With a primitive 23rd root of unity in the constants the generic
extension is Galois. Both deck transformations are constructed above. -/
theorem galois (hη : IsPrimitiveRoot η 11) {ξ : K} (hξ : IsPrimitiveRoot ξ 23) :
    IsGalois (quotientBase K) (Cover η ζ j) := by
  have : FiniteDimensional (quotientBase K) (Cover η ζ j) :=
    FiniteDimensional.of_finrank_pos (by rw [total_degree]; decide)
  obtain ⟨σ,hx,hc,_⟩ := horizontal (ζ := ζ) j hη
  obtain ⟨τ,hy,hb⟩ := vertical (η := η) (ζ := ζ) j ξ hξ
  have inj := (AdjoinRoot.of q).injective
  have ha : a ≠ 0 := (map_ne_zero_iff _ inj).mpr RatFunc.X_ne_zero
  have hk := root_ne_zero (η := η) (ζ := ζ) j
  have div11 := eigen_dvd σ ha
    ((hη.map_of_injective RatFunc.C_injective).map_of_injective inj) hx (hc η)
  have div23 := eigen_dvd τ hk
    ((hξ.map_of_injective RatFunc.C_injective).map_of_injective inj) hy (hb _)
  have low := (show Nat.Coprime 11 23 by decide).mul_dvd_of_dvd_of_dvd div11 div23
  apply IsGalois.of_card_aut_eq_finrank
  apply le_antisymm
  · rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  · rw [total_degree]
    exact Nat.le_of_dvd Nat.card_pos low

omit [Fact (Irreducible (equation η ζ j))] in
/-- Both cyclotomic choices and the marked location determine a
nonabelian Galois extension of degree 253 with no irreducibility input. -/
theorem generic_cover (hη : IsPrimitiveRoot η 11) (hz : IsPrimitiveRoot ζ 12)
    {ξ : K} (hξ : IsPrimitiveRoot ξ 23) :
    letI : Fact (Irreducible q) := ⟨equation_irreducible hη hz j⟩
    IsGalois (quotientBase K) (Cover η ζ j) ∧ Module.finrank (quotientBase K) (Cover η ζ j) = 253 ∧
      ∃ σ τ : G, τ * σ = σ * τ ^ multiplier (11-jump j) ∧ τ * σ ≠ σ * τ := by
  let : Fact (Irreducible q) := ⟨equation_irreducible hη hz j⟩
  exact ⟨galois j hη hξ,total_degree η ζ j,conjugation j hη hξ⟩

end Mathieu.LocalTails.Central
