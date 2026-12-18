/- The affine completion/localization square used in patching. -/
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.Localization.Away.Basic

namespace Mathieu.LocalTails.Affine
open AdicCompletion IsLocalization
noncomputable section
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (t : R)
abbrev Hat := AdicCompletion (Ideal.span {t}) R
abbrev inc := algebraMap R (Hat t)

theorem regular (ht : IsLeftRegular t) : IsLeftRegular (inc t t) := by
  have h : Function.Injective (t • (LinearMap.id : R →ₗ[R] R)) := ht
  have m := AdicCompletion.map_injective (Ideal.span {t}) h
  have eq (x : Hat t) :
      AdicCompletion.map (Ideal.span {t}) (t • (LinearMap.id : R →ₗ[R] R)) x = inc t t * x := by
    rw [← Algebra.smul_def]
    apply AdicCompletion.ext
    intro n
    rw [AdicCompletion.map_val_apply]
    change _ = t • x.val n
    obtain ⟨y,hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
    rw [← hy, LinearMap.reduceModIdeal_apply]
    rfl
  intro x y e
  apply m
  rw [eq, eq]
  exact e

omit [IsNoetherianRing R] in
/-- Divisibility by powers of t descends along completion, even if
the original ring is not t-adically separated. -/
theorem descend {a : R} (n : ℕ) (h : inc t t ^ n ∣ inc t a) : t^n ∣ a := by
  let J : Ideal R := Ideal.span {t}
  obtain ⟨b,hb⟩ := h
  have ev (x : R) : evalₐ J n (inc t x) = Ideal.Quotient.mk (J^n) x := by
    exact (evalₐ J n).commutes x
  have z : Ideal.Quotient.mk (J^n) (t^n) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    unfold J
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have e := congrArg (evalₐ J n) hb
  rw [map_mul, ← map_pow (inc t), ev, ev, z, zero_mul, Ideal.Quotient.eq_zero_iff_mem] at e
  unfold J at e
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at e

variable {U V : Type} [CommRing U] [Algebra R U] [Away t U]
    [CommRing V] [Algebra (Hat t) V] [Away (inc t t) V]

omit [IsNoetherianRing R] in
theorem restrict (a : R) :
    Away.map U V (inc t) t (algebraMap R U a) = algebraMap (Hat t) V (inc t a) := by
  unfold Away.map
  rw [IsLocalization.map_eq]

omit [IsNoetherianRing R] in
theorem inject (ht : IsLeftRegular t) : Function.Injective (algebraMap R U) := by
  intro x y h
  obtain ⟨m,hm⟩ := Away.exists_of_eq t h
  exact ht.pow m hm

/-- Compatible functions on the punctured open and the formal neighbourhood
glue uniquely. The overlap is the localization of the completed ring. -/
theorem glue (ht : IsLeftRegular t) (u : U) (v : Hat t)
    (h : Away.map U V (inc t) t u = algebraMap (Hat t) V v) :
    ∃! a : R, algebraMap R U a = u ∧ inc t a = v := by
  obtain ⟨n,b,hb⟩ := Away.surj t u
  have e := congrArg (Away.map U V (inc t) t) hb
  rw [map_mul, map_pow, restrict, restrict, h, ← map_pow, ← map_mul] at e
  obtain ⟨m,hm⟩ := Away.exists_of_eq (inc t t) e
  have q : v * inc t t ^ n = inc t b := (regular t ht).pow m hm
  obtain ⟨a,ha⟩ := descend t n (a := b) ⟨v, q.symm.trans (mul_comm _ _)⟩
  subst b
  refine ⟨a, ⟨?_,?_⟩, fun y hy => inject (U := U) t ht (hy.1.trans ?_)⟩
  · apply ((Away.algebraMap_isUnit (S := U) t).pow n).mul_right_cancel
    rw [hb, map_mul, map_pow, mul_comm]
  · apply (regular t ht).pow n
    dsimp only
    rw [mul_comm _ v, q, map_mul, map_pow]
  · apply ((Away.algebraMap_isUnit (S := U) t).pow n).mul_right_cancel
    rw [hb, map_mul, map_pow, mul_comm]

/-- Morphisms to any affine target glue uniquely. This concerns maps
out of a given affine source, not the construction of the source itself. -/
theorem glueHom {B : Type} [CommRing B] (ht : IsLeftRegular t) (u : B →+* U) (v : B →+* Hat t)
    (h : ∀ x, Away.map U V (inc t) t (u x) = algebraMap (Hat t) V (v x)) :
    ∃! f : B →+* R, (algebraMap R U).comp f = u ∧ (inc t).comp f = v := by
  choose f hf using fun x => (glue t ht (u x) (v x) (h x)).exists
  have hu (x) := (hf x).1
  let F : B →+* R :=
    { toFun := f
      map_one' := inject (U := U) t ht (by rw [hu, map_one, map_one])
      map_mul' := fun a b => inject (U := U) t ht (by rw [hu, map_mul, map_mul, hu, hu])
      map_zero' := inject (U := U) t ht (by rw [hu, u.map_zero, (algebraMap R U).map_zero])
      map_add' := fun a b => inject (U := U) t ht (by rw [hu, map_add, map_add, hu, hu]) }
  refine ⟨F, ⟨RingHom.ext hu, RingHom.ext fun x => (hf x).2⟩, ?_⟩
  intro g hg
  exact RingHom.ext fun x => inject (U := U) t ht
    ((RingHom.congr_fun hg.1 x).trans (hu x).symm)

omit [IsNoetherianRing R] in
/-- Equality on the open implies equality globally, so checking each
group element on that open suffices for equivariance of a glued map. -/
theorem commute {B : Type} [CommRing B] (ht : IsLeftRegular t)
    (f : B →+* R) (a : B ≃+* B) (b : R ≃+* R)
    (h : ∀ x, algebraMap R U (f (a x)) = algebraMap R U (b (f x))) :
    ∀ x, f (a x) = b (f x) := fun x => inject (U := U) t ht (h x)

end
end Mathieu.LocalTails.Affine
