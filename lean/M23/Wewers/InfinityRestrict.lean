import M23.Wewers.InfinityPlace

/-! Restriction to the normal function field and the effect of a
change of uniformizer on arbitrary integral elements. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Infinity
open PowerSeries

variable {k : Type} [Field k]

theorem sub_depth {R : PowerSeries k} (h : (X*R).order = ↑(1:ℕ)) (n : ℕ)
    (hd : (X : PowerSeries k)^n ∣ X*R-X) (a : PowerSeries k) :
    (X : PowerSeries k)^n ∣ sub (Nat.zero_lt_succ 0) h a - a := by
  induction n generalizing a with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    let b := mk fun j => coeff (j+1) a
    have hb : a = X * b + C (constantCoeff a) := eq_X_mul_shift_add_const a
    have h' := ih ((pow_dvd_pow _ (Nat.le_succ _)).trans hd) b
    let r := sub (Nat.zero_lt_succ 0) h
    have hs : r a - a = (X*R-X) * r b + X*(r b-b) := by
      calc
        _ = r (X*b+C (constantCoeff a)) - (X*b+C (constantCoeff a)) :=
          congrArg (fun y => r y - y) hb
        _ = _ := by
          rw [map_add,map_mul,show r X = X*R from sub_X _ h,
            show r (C (constantCoeff a)) = C (constantCoeff a) from sub_C _ h _,
            add_sub_add_right_eq_sub,sub_mul,mul_sub,sub_add_sub_cancel]
    rw [hs]
    apply dvd_add (dvd_mul_of_dvd_left hd _)
    rw [pow_succ']
    exact mul_dvd_mul_left _ h'

variable {F E : Type} [Field F] [Field E] [Algebra F E] [Normal F E]
  [Finite (E ≃ₐ[F] E)] (v : E →+* Fr k)

theorem restrict_sub {R : PowerSeries k} (h : (X*R).order = ↑(1:ℕ))
    (hf : ∀ x : F, fracSub (Nat.zero_lt_succ 0) h (v (algebraMap F E x)) =
      v (algebraMap F E x)) :
    ∃ g : E ≃ₐ[F] E, g ∈ decomposition F v ∧
      ∀ x a, v x = inc k a → v (g x) = inc k (sub (Nat.zero_lt_succ 0) h a) := by
  let := v.toAlgebra
  let := (v.comp (algebraMap F E)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := F) (S := E) (A := Fr k) (fun _ => rfl)
  let σ : Fr k →ₐ[F] Fr k := { fracSub (Nat.zero_lt_succ 0) h with commutes' := hf }
  let g := σ.restrictNormal' E
  have hg (x : E) (a : PowerSeries k) (ha : v x = inc k a) :
      v (g x) = inc k (sub (Nat.zero_lt_succ 0) h a) := by
    have he : v (g x) = σ (v x) := σ.restrictNormal_commutes E x
    rw [he,ha]
    exact fracSub_apply _ h a
  refine ⟨g,lower_decomposition (r := 0) ?_,hg⟩
  intro x a ha
  refine ⟨_,hg x a ha,sub_depth h 1 ?_ a⟩
  rw [pow_one]
  exact dvd_sub (dvd_mul_right _ _) (dvd_refl _)

end Mathieu.LocalTails.Infinity
