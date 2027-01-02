import M23.Wewers.Example
import Mathlib.RingTheory.TensorProduct.Pi

/-!
Split degree two with a prescribed transposition on the punctured chart.
The chosen idempotent on the open must change labels on the formal side.
-/

set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Affine.Split
open IdentityChart IsLocalization
open scoped TensorProduct
variable {R : Type} [CommRing R] (t : R)

private theorem prod_dvd (x y : R × R) :
    x ∣ y ↔ x.1 ∣ y.1 ∧ x.2 ∣ y.2 := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨⟨a.1,rfl⟩,⟨a.2,rfl⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨(a,b),Prod.ext ha hb⟩

private theorem prod_complete [IsAdicComplete (Ideal.span {t}) R] :
    IsAdicComplete (Ideal.span {(t,t)}) (R × R) := by
  let I : Ideal R := Ideal.span {t}
  let J : Ideal (R × R) := Ideal.span {(t,t)}
  have mod (n : ℕ) (x y : R × R) :
      x ≡ y [SMOD (J ^ n • ⊤ : Ideal (R × R))] ↔
        x.1 ≡ y.1 [SMOD (I ^ n • ⊤ : Ideal R)] ∧ x.2 ≡ y.2 [SMOD (I ^ n • ⊤ : Ideal R)] := by
    simp only [I,J,SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, prod_dvd]
    rfl
  refine { haus' := ?_, prec' := ?_ }
  · intro x h
    exact Prod.ext (IsHausdorff.haus' (I := I) x.1 fun n => ((mod n x 0).mp (h n)).1)
      (IsHausdorff.haus' (I := I) x.2 fun n => ((mod n x 0).mp (h n)).2)
  · intro f h
    obtain ⟨a,ha⟩ := IsPrecomplete.prec' (I := I) (fun n => (f n).1)
      (fun le => ((mod _ _ _).mp (h le)).1)
    obtain ⟨b,hb⟩ := IsPrecomplete.prec' (I := I) (fun n => (f n).2)
      (fun le => ((mod _ _ _).mp (h le)).2)
    exact ⟨(a,b),fun n => (mod n _ _).mpr ⟨ha n,hb n⟩⟩

private theorem clear_pair {S : Type} [CommRing S] [Algebra R S] [Away t S] (x y : S) :
    ∃ (n : ℕ) (a b : R), x * algebraMap R S t ^ n = algebraMap R S a ∧
      y * algebraMap R S t ^ n = algebraMap R S b := by
  obtain ⟨k,a,ha⟩ := Away.surj t x
  obtain ⟨m,b,hb⟩ := Away.surj t y
  refine ⟨k+m,a*t^m,b*t^k,?_,?_⟩
  · rw [pow_add, ← mul_assoc, ha, map_mul, map_pow]
  · rw [Nat.add_comm, pow_add, ← mul_assoc, hb, map_mul, map_pow]

abbrev A := U t × U t
abbrev C := Hat t × Hat t
abbrev Overlap := Hat t ⊗[R] A t
abbrev split : Overlap t ≃ₐ[Hat t] W t × W t :=
  Algebra.TensorProduct.prodRight R (Hat t) (Hat t) (U t) (U t)

abbrev swap : C t →ₐ[Hat t] Overlap t :=
  (split t).symm.toAlgHom.comp (((j t).comp (AlgHom.snd _ _ _)).prod
    ((j t).comp (AlgHom.fst _ _ _)))

theorem swap_apply (c : C t) : split t (swap t c) = (j t c.2, j t c.1) :=
  (split t).apply_symm_apply _

theorem open_apply (a : A t) :
    split t (openMap t (A t) a) = (openMap t (U t) a.1, openMap t (U t) a.2) :=
  Algebra.TensorProduct.prodRight_tmul _ _ _ _ _ _ _

theorem swap_injective [IsNoetherianRing R] (ht : IsLeftRegular t) :
    Function.Injective (swap t) := by
  have hi : Function.Injective (j t) := inject (U := W t) (inc t t) (regular t ht)
  intro c d h
  have e := congrArg (split t) h
  rw [swap_apply, swap_apply] at e
  exact Prod.ext (hi (congrArg Prod.snd e)) (hi (congrArg Prod.fst e))

theorem swap_away [IsNoetherianRing R] (ht : IsLeftRegular t) :
    letI := (swap t).toRingHom.toAlgebra
    Away (algebraMap (Hat t) (C t) (inc t t)) (Overlap t) := by
  let := (swap t).toRingHom.toAlgebra
  let z := algebraMap (Hat t) (C t) (inc t t)
  have hz : split t (swap t z) = (j t (inc t t),j t (inc t t)) := swap_apply t z
  refine Away.mk z ?_ ?_ ?_
  · change IsUnit (swap t z)
    rw [← isUnit_map_iff (split t), hz, Prod.isUnit_iff]
    exact ⟨Away.algebraMap_isUnit (inc t t),Away.algebraMap_isUnit (inc t t)⟩
  · intro w
    obtain ⟨n,a,b,ha,hb⟩ := clear_pair (inc t t) (split t w).1 (split t w).2
    refine ⟨n,(b,a),(split t).injective ?_⟩
    change split t (w * swap t z ^ n) = split t (swap t (b,a))
    rw [map_mul, map_pow, hz, swap_apply]
    exact Prod.ext ha hb
  · intro a b e
    exact ⟨0, by rw [swap_injective t ht e]⟩

theorem patch [IsNoetherianRing R] (ht : IsLeftRegular t) : Effective t (swap t) := by
  have hc := complete t
  have : IsAdicComplete (Ideal.span {algebraMap R (C t) t}) (C t) := prod_complete (inc t t)
  let := (swap t).toRingHom.toAlgebra
  have : Away (algebraMap (Hat t) (C t) (inc t t)) (Overlap t) := swap_away t ht
  apply effective t (U t) (swap t) (fun _ => rfl)
  intro x y h
  exact Prod.ext (regular t ht (congrArg Prod.fst h)) (regular t ht (congrArg Prod.snd h))

abbrev u : R × R →ₐ[R] A t :=
  ((Algebra.ofId R (U t)).comp (AlgHom.fst _ _ _)).prod
    ((Algebra.ofId R (U t)).comp (AlgHom.snd _ _ _))

abbrev v : R × R →ₐ[R] C t :=
  ((Algebra.ofId R (Hat t)).comp (AlgHom.snd _ _ _)).prod
    ((Algebra.ofId R (Hat t)).comp (AlgHom.fst _ _ _))

/-- The glued algebra has rank two. Its formal restriction interchanges
the sheets, whereas the open restriction keeps their original order. -/
theorem source [IsNoetherianRing R] (ht : IsLeftRegular t) :
    ∃! e : (R × R) ≃ₐ[R] Glued t (swap t),
      (Pairs.left (openMap t (A t)) ((swap t).restrictScalars R)).comp e.toAlgHom = u t ∧
      (Pairs.right (openMap t (A t)) ((swap t).restrictScalars R)).comp e.toAlgHom = v t := by
  have hu := Away.algebraMap_isUnit (S := U t) t
  refine Pairs.unique_of_reflect (openMap t (A t)) ((swap t).restrictScalars R) t
    (Prod.isUnit_iff.mpr ⟨hu,hu⟩)
    (swap_injective t ht) (u t) (v t) ?_ ?_ ?_ ?_
  · intro d
    apply (split t).injective
    change split t (openMap t (A t) (u t d)) = split t (swap t (v t d))
    rw [open_apply, swap_apply]
    have h (r : R) : openMap t (U t) (algebraMap R (U t) r) = j t (inc t r) :=
      ((openMap t (U t)).commutes r).trans (((j t).restrictScalars R).commutes r).symm
    exact Prod.ext (h d.1) (h d.2)
  · intro x y h
    have hi := inject (U := U t) t ht
    exact Prod.ext (hi (congrArg Prod.fst h)) (hi (congrArg Prod.snd h))
  · intro x
    obtain ⟨n,a,b,ha,hb⟩ := clear_pair t x.1 x.2
    exact ⟨n,(a,b),Prod.ext ha hb⟩
  · intro n d hd
    rw [prod_dvd] at hd ⊢
    exact ⟨descend t n hd.2,descend t n hd.1⟩

/-- The pair of equal labels fails the overlap equation. Changing the
formal label alone makes the same open idempotent glue. -/
theorem switch_test [Nontrivial (W t)] :
    openMap t (A t) (1,0) ≠ swap t (1,0) ∧
    openMap t (A t) (1,0) = swap t (0,1) := by
  constructor
  · intro h
    have e := congrArg (split t) h
    rw [open_apply, swap_apply] at e
    have he : openMap t (U t) 1 = j t 0 := congrArg Prod.fst e
    rw [map_one,map_zero] at he
    exact one_ne_zero he
  · apply (split t).injective
    rw [open_apply, swap_apply]
    simp

abbrev straight : C t →ₐ[Hat t] Overlap t :=
  (split t).symm.toAlgHom.comp (((j t).comp (AlgHom.fst _ _ _)).prod
    ((j t).comp (AlgHom.snd _ _ _)))

/-- Forgetting the labels loses the difference between the two gluings.
The isomorphism fixes the open projection and swaps the completed one. -/
def relabel : Glued t (straight t) ≃ₐ[R] Glued t (swap t) where
  toFun b := ⟨(b.val.1,b.val.2.swap),b.property⟩
  invFun b := ⟨(b.val.1,b.val.2.swap),b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem straight_pair : openMap t (A t) (1,0) = straight t (1,0) := by
  apply (split t).injective
  have hs : split t (straight t (1,0)) = (j t 1,j t 0) := (split t).apply_symm_apply _
  rw [open_apply, hs]
  simp

/-- Preserving both marked restrictions is impossible after changing
the overlap by the transposition, even for a function on pair rings. -/
theorem no_preserving_map [Nontrivial (W t)] :
    ¬ ∃ F : Glued t (straight t) → Glued t (swap t),
      (∀ b, Pairs.left _ _ (F b) = Pairs.left _ _ b) ∧
      (∀ b, Pairs.right _ _ (F b) = Pairs.right _ _ b) := by
  rintro ⟨F,hl,hr⟩
  let b : Glued t (straight t) := ⟨((1,0),(1,0)),straight_pair t⟩
  have he := Pairs.match_on_overlap _ _ (F b)
  rw [hl b, hr b] at he
  exact (switch_test t).1 he

structure Control : Prop where
  effective : Effective t (swap t)
  projective : Module.Projective R (Glued t (swap t))
  splitSource : Nonempty ((R × R) ≃ₐ[R] Glued t (swap t))
  unchanged : openMap t (A t) (1,0) = straight t (1,0)
  mismatch : openMap t (A t) (1,0) ≠ swap t (1,0)
  matched : openMap t (A t) (1,0) = swap t (0,1)

theorem controls [IsNoetherianRing R] [Nontrivial (W t)] (ht : IsLeftRegular t) :
    Control t := by
  have h := patch t ht
  obtain ⟨e,_⟩ := (source t ht).exists
  exact ⟨h,h.projective (U t),⟨e⟩,straight_pair t,(switch_test t).1,(switch_test t).2⟩

theorem split23 : Control (23 : ℤ) := by
  have := controls23.overlap
  exact controls (23 : ℤ) (fun _ _ h => mul_left_cancel₀ (by decide : (23 : ℤ) ≠ 0) h)

end Mathieu.LocalTails.Affine.Split
