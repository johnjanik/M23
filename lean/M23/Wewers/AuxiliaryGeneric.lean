import M23.Wewers.Auxiliary
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Algebraic.Integral

/-!
Generic connectedness of the reduced auxiliary covers.
The sum of the roots of a proper monic factor, divided by its degree,
would solve the Artin–Schreier equation over the ground field. A rational
solution over the x-line is integral and therefore polynomial. Its degree
at infinity is incompatible with the prescribed conductor.
-/

set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Auxiliary

open Polynomial AdjoinRoot
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

private theorem asMonic {R : Type} [CommRing R] [Nontrivial R] (a : R) :
    (X ^ 23 - X - C a).Monic := by
  apply Monic.sub_of_left
  · apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast (by decide : 1 < 23)
  · apply lt_of_le_of_lt degree_C_le
    apply natDegree_pos_iff_degree_pos.mp
    rw [natDegree_X_pow_sub_X (by decide : 1 < 23)]
    decide

section ArtinSchreier
variable {F : Type} [Field F] [CharP F 23]

private theorem sum_roots_as (a : F) (s : Multiset F) (hs : ∀ r ∈ s, r ^ 23 - r = a) :
    s.sum ^ 23 - s.sum = (s.card : F) * a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
    have ht := hs r (Multiset.mem_cons_self _ _)
    have hu := ih fun t h => hs t (Multiset.mem_cons_of_mem h)
    rw [Multiset.sum_cons, add_pow_char, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    rw [add_sub_add_comm, ht, hu, add_mul, one_mul, add_comm]

private theorem as_factor (a : F) (f : F[X]) (hf : f.Monic)
    (hd : f ∣ X ^ 23 - X - C a) :
    (-f.nextCoeff) ^ 23 - -f.nextCoeff = (f.natDegree : F) * a := by
  let L := AlgebraicClosure F
  let φ := algebraMap F L
  have h := IsAlgClosed.splits (f.map φ)
  have hh : ∀ r ∈ (f.map φ).roots, r ^ 23 - r = φ a := by
    intro r hr
    obtain ⟨g,hg⟩ := Polynomial.map_dvd φ hd
    have hzero : ((X ^ 23 - X - C a).map φ).eval r = 0 := by
      rw [hg, eval_mul, (mem_roots (hf.map φ).ne_zero).mp hr, zero_mul]
    simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
      eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hzero
  apply φ.injective
  rw [map_sub, map_pow, map_neg, map_mul, map_natCast, ← nextCoeff_map φ.injective,
    h.nextCoeff_eq_neg_sum_roots_of_monic (hf.map φ), neg_neg, ← natDegree_map (p := f) φ,
    h.natDegree_eq_card_roots]
  exact sum_roots_as _ _ hh

theorem as_irreducible (a : F) (ha : ∀ r : F, r ^ 23 - r ≠ a) :
    Irreducible (X ^ 23 - X - C a) := by
  have hm := asMonic a
  have hd : (X ^ 23 - X - C a).natDegree = 23 := by
    rw [natDegree_sub_C, natDegree_X_pow_sub_X (by decide : 1 < 23)]
  refine hm.irreducible_iff_natDegree.mpr ⟨hm.natDegree_pos.mp (by omega), ?_⟩
  intro f g hf hg e
  by_contra! h
  rw [← e, natDegree_mul hf.ne_zero hg.ne_zero] at hd
  have hn : (f.natDegree : F) ≠ 0 := by rw [Ne, CharP.cast_eq_zero_iff F 23]; omega
  have hp : (f.natDegree : F) ^ 23 = f.natDegree := by
    exact map_natCast (frobenius F 23) _
  apply ha (-f.nextCoeff / f.natDegree)
  rw [div_pow, hp, ← sub_div, as_factor a f hf ⟨g,e.symm⟩, mul_div_cancel_left₀ _ hn]

end ArtinSchreier

section PolynomialLine
variable {K : Type} [Field K]

private theorem no_polynomial_solution (f : K[X]) (lo : 0 < f.natDegree)
    (hi : f.natDegree < 23) (r : K[X]) : r ^ 23 - r ≠ f := by
  intro e
  by_cases h : r.natDegree = 0
  · have hle := natDegree_sub_le (r ^ 23) r
    rw [e, natDegree_pow, h] at hle
    omega
  · have hl : r.natDegree < (r ^ 23).natDegree := by rw [natDegree_pow]; omega
    rw [← e, natDegree_sub_eq_left_of_natDegree_lt hl, natDegree_pow] at hi
    omega

private theorem as_polynomial_irreducible [CharP K 23] (f : K[X]) (lo : 0 < f.natDegree)
    (hi : f.natDegree < 23) :
    Irreducible (X ^ 23 - X - C f) := by
  let F := FractionRing K[X]
  have hm := asMonic f
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := F)).mpr
  rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  apply as_irreducible
  intro r hr
  have hint : IsIntegral K[X] r := by
    refine ⟨_, hm, ?_⟩
    rw [eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hr, sub_self]
  obtain ⟨s,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  apply no_polynomial_solution f lo hi s
  apply IsFractionRing.injective K[X] F
  rw [map_sub, map_pow]
  exact hr

variable (K)

/-- The intermediate x-line of the degree-eleven cover is a polynomial line. -/
def cyclicLine : Cyclic (X : K[X]) ≃+* K[X] := by
  let φ : K[X] →+* K[X] := eval₂RingHom C (X ^ 11)
  have hr : (cyclicPoly (X : K[X])).eval₂ φ X = 0 := by
    simp only [cyclicPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, φ, coe_eval₂RingHom, sub_self]
  let ψ := (of (cyclicPoly (X : K[X]))).comp C
  refine RingEquiv.ofRingHom (lift φ X hr) (eval₂RingHom ψ (x₀ (X : K[X]))) ?_ ?_
  · apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, RingHom.id_apply, coe_eval₂RingHom, eval₂_C,
        ψ, lift_of, φ]
    · simp only [RingHom.comp_apply, RingHom.id_apply, coe_eval₂RingHom, eval₂_X,
        x₀, lift_root]
  · apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, RingHom.id_apply, lift_of, φ, coe_eval₂RingHom,
          eval₂_C, ψ]
      · simp only [RingHom.comp_apply, RingHom.id_apply, lift_of, φ, coe_eval₂RingHom,
          eval₂_X, eval₂_pow, cyclic_eq]
    · simp only [RingHom.comp_apply, RingHom.id_apply, lift_root, coe_eval₂RingHom, eval₂_X, x₀]

theorem cyclicLine_x : cyclicLine K (x₀ (X : K[X])) = X :=
  lift_root (f := cyclicPoly (X : K[X])) (by simp [cyclicPoly])

theorem cyclicLine_of (u : K[X]) :
    cyclicLine K (of (cyclicPoly X) u) = u.eval₂ C (X ^ 11) :=
  lift_of (f := cyclicPoly (X : K[X])) (by simp [cyclicPoly])

end PolynomialLine

section ModelDomain
variable {K : Type} [Field K] (i : Tail) (w : K)

def radicand : K[X] :=
  cyclicLine K (of (cyclicPoly X) (coefficient i w)) * X ^ character i

theorem radicand_degree : (radicand i w).natDegree = i.conductor := by
  rw [radicand, cyclicLine_of, coefficient]
  split
  · rename_i h
    rw [eval₂_one, one_mul, natDegree_X_pow, character, Nat.mod_eq_of_lt h]
  · rename_i h
    have hdeg : (X ^ 11 + C w).natDegree = 11 := by rw [natDegree_add_C, natDegree_X_pow]
    have hn : X ^ 11 + C w ≠ 0 :=
      ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg]; decide)
    rw [eval₂_add, eval₂_X, eval₂_C, natDegree_mul hn (pow_ne_zero _ X_ne_zero),
      hdeg, natDegree_X_pow]
    cases i <;> revert h <;> decide

variable [CharP K 23]

theorem model_prime : Prime (asPoly (X : K[X]) (coefficient i w) (character i)) := by
  rw [← MulEquiv.prime_iff (Polynomial.mapEquiv (cyclicLine K)), Polynomial.mapEquiv_apply,
    asPoly, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
    map_mul, map_pow]
  change Prime (X ^ 23 - X - C (cyclicLine K (of _ (coefficient i w)) *
    cyclicLine K (x₀ (X : K[X])) ^ character i))
  rw [cyclicLine_x]
  apply Irreducible.prime
  apply as_polynomial_irreducible (radicand i w)
  · rw [radicand_degree]; cases i <;> decide
  · rw [radicand_degree]; cases i <;> decide

theorem model_domain : IsDomain (Model i w) :=
  AdjoinRoot.isDomain_of_prime (model_prime i w)

end ModelDomain

section FractionExtension
variable {R B : Type} [CommRing R] [CommRing B] [IsDomain R] [IsDomain B]
  [Algebra R B] [Module.Free R B]

attribute [local instance] FractionRing.liftAlgebra

/-- The deck transformations extend to automorphisms of the actual fraction field. -/
def fractionDeck (e : B ≃ₐ[R] B) : FractionRing B ≃ₐ[FractionRing R] FractionRing B := by
  let d : FractionRing B ≃ₐ[R] FractionRing B := IsFractionRing.algEquivOfAlgEquiv e
  refine AlgEquiv.ofRingEquiv (f := d.toRingEquiv) ?_
  let f := algebraMap (FractionRing R) (FractionRing B)
  suffices h : d.toRingEquiv.toRingHom.comp f = f from DFunLike.congr_fun h
  apply IsFractionRing.ringHom_ext (A := R)
  intro r
  change d (algebraMap (FractionRing R) (FractionRing B) (algebraMap R (FractionRing R) r)) =
    algebraMap (FractionRing R) (FractionRing B) (algebraMap R (FractionRing R) r)
  rw [← IsScalarTower.algebraMap_apply, d.commutes]

theorem fractionDeck_apply (e : B ≃ₐ[R] B) (z : B) :
    fractionDeck e (algebraMap B (FractionRing B) z) = algebraMap B (FractionRing B) (e z) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap e z

theorem fractionDeck_injective :
    Function.Injective (fractionDeck (R := R) (B := B)) := by
  intro d e h
  ext z
  apply IsFractionRing.injective B (FractionRing B)
  rw [← fractionDeck_apply, h, fractionDeck_apply]

theorem fractionDeck_mul (d e : B ≃ₐ[R] B) :
    fractionDeck (d * e) = fractionDeck d * fractionDeck e := by
  let u := fractionDeck (d * e)
  let v := fractionDeck d * fractionDeck e
  suffices h : u.toRingEquiv.toRingHom = v.toRingEquiv.toRingHom from
    AlgEquiv.ext fun z => DFunLike.congr_fun h z
  apply IsFractionRing.ringHom_ext (A := B)
  intro z
  change fractionDeck (d * e) (algebraMap B (FractionRing B) z) =
    (fractionDeck d * fractionDeck e) (algebraMap B (FractionRing B) z)
  rw [fractionDeck_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, fractionDeck_apply,
    fractionDeck_apply]

private theorem fraction_galois [Module.Finite R B] (G : Subgroup (B ≃ₐ[R] B))
    (hG : Nat.card G = Module.finrank R B) (hpos : 0 < Module.finrank R B) :
    IsGalois (FractionRing R) (FractionRing B) ∧
      Function.Bijective (fun d : G => fractionDeck d.val) := by
  let F := FractionRing R
  let L := FractionRing B
  have h : Module.finrank F L = Module.finrank R B := IsFractionRing.finrank_eq R F B L
  have : Module.Finite F L := Module.finite_of_finrank_pos (h.symm ▸ hpos)
  let ι := fun d : G => fractionDeck d.val
  have inj : Function.Injective ι := fractionDeck_injective.comp Subtype.val_injective
  have le : Nat.card (L ≃ₐ[F] L) ≤ Nat.card G := by
    rw [hG, ← h]
    refine le_trans ?_ (card_algHom_le_finrank F L L)
    apply Nat.card_le_card_of_injective (fun d : L ≃ₐ[F] L => d.toAlgHom)
    intro d e he
    ext z
    exact AlgHom.congr_fun he z
  have he := le_antisymm le (Nat.card_le_card_of_injective ι inj)
  refine ⟨IsGalois.of_card_aut_eq_finrank F L (he.trans (hG.trans h.symm)), ?_⟩
  let := Fintype.ofFinite G
  let := Fintype.ofFinite (L ≃ₐ[F] L)
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact he.symm⟩

end FractionExtension

section Generic

variable {K : Type} [Field K] (i : Tail) (w : K) [CharP K 23]

theorem model_free : Module.Free K[X] (Model i w) := (model i w).free

attribute [local instance] model_domain model_free FractionRing.liftAlgebra

theorem model_finrank :
    Module.finrank (FractionRing K[X]) (FractionRing (Model i w)) = 253 :=
  (IsFractionRing.finrank_eq K[X] (FractionRing K[X]) (Model i w)
    (FractionRing (Model i w))).trans (model i w).rank

/-- The full generic Galois group consists of the explicitly constructed rotations
and translations. The field is the fraction field of the affine cover itself. -/
theorem model_galois :
    IsGalois (FractionRing K[X]) (FractionRing (Model i w)) ∧
      Function.Bijective (fun d : modelGroup i w => fractionDeck d.val) := by
  have := (model i w).finite
  exact fraction_galois (modelGroup i w)
    ((model i w).symmetries.trans (model i w).rank.symm)
    (by rw [(model i w).rank]; decide)

def modelGaloisEquiv : modelGroup i w ≃* (FractionRing (Model i w) ≃ₐ[FractionRing K[X]]
    FractionRing (Model i w)) where
  toEquiv := Equiv.ofBijective _ (model_galois i w).2
  map_mul' d e := fractionDeck_mul d.val e.val

theorem modelGaloisEquiv_apply (d : modelGroup i w) (z : Model i w) :
    modelGaloisEquiv i w d (algebraMap _ (FractionRing (Model i w)) z) =
      algebraMap _ (FractionRing (Model i w)) (d.val z) :=
  fractionDeck_apply d.val z

end Generic

end Mathieu.LocalTails.Auxiliary
