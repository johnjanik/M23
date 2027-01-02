import M23.Wewers.TameLevels
import Mathlib.RingTheory.Filtration

/-! Separation of two quotient sheets with a common reduction at a
finite place. At a simple point the target is a parameter. At a critical
point comparison uses the parameter D and the unit in T = D² U. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail.FinitePlace
open Polynomial TailBasis
variable {k B : Type} [Field k] [CharP k 23] [CommRing B] [Algebra k B]
    {i : Tail} (q : Ideal B) [q.IsMaximal]

theorem nil23 (k : Type) [Field k] [CharP k 23] : IsNilpotent (23 : k) :=
  ⟨1,by simpa using CharP.cast_eq_zero k 23⟩

omit [q.IsMaximal] in
theorem lift_unit (a : B) (ha : IsUnit (Ideal.Quotient.mk q a)) (n : ℕ) :
    IsUnit (Ideal.Quotient.mk (q^n) a) := by
  obtain ⟨x,hx⟩ := ha.exists_right_inv
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hm : a*b-1 ∈ q := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,map_mul,map_one,hx,sub_self])
  have hh : IsNilpotent (Ideal.Quotient.mk (q^n) (a*b-1)) :=
    ⟨n,by rw [← map_pow];exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hm n)⟩
  have he := hh.isUnit_add_one
  rw [map_sub,map_one,sub_add_cancel,map_mul] at he
  exact isUnit_of_mul_isUnit_left he

omit [CharP k 23] in
private theorem simple {A : Type} [CommRing A] [Algebra k A] (P : k[X])
    {x y : A} (hxy : (x-y)^2 = 0)
    (hx : aeval x P = aeval y P) (hu : IsUnit (aeval x (derivative P))) : x = y := by
  have hd : (y-x)^2 = 0 := (sub_sq_comm _ _).trans hxy
  have h := aeval_add_of_sq_eq_zero P x (y-x) hd
  rw [add_sub_cancel,← hx] at h
  apply Eq.symm
  apply sub_eq_zero.mp
  exact hu.mul_left_cancel (by rw [mul_zero]; exact (left_eq_add.mp h))

omit [CharP k 23] in
private theorem by_parameter {A : Type} [CommRing A] [Algebra k A]
    (f g : i.Source k →ₐ[k] A)
    (e : ∀ x, (f x - g x)^2 = 0)
    (hd : IsUnit (f (i.coeff k (derivative (i.critical k)))))
    (hy : IsUnit (f ((i.n : i.Source k) * i.radical k ^ (i.n-1))))
    (he : f (i.D k) = g (i.D k)) : f = g := by
  have hx : f (i.coeff k X) = g (i.coeff k X) := by
    apply simple (i.critical k) (e _)
    · rw [coordinates,coordinates];exact he
    · rw [coordinates];exact hd
  apply chart_ext _ _ hx
  apply simple (X^i.n : k[X]) (e _)
  · rw [map_pow,map_pow,aeval_X,aeval_X,← map_pow,← map_pow,power,← coordinates,
      ← coordinates _ _ g (i.Q k),hx]
  · rw [derivative_X_pow,map_mul,aeval_C,map_natCast,map_pow,aeval_X]
    rw [map_mul,map_natCast,map_pow] at hy
    exact hy

omit [q.IsMaximal] in
private theorem at_jump {d d' u u' l : B}
    (hd : d ∈ q) (he : l*d = d'*u') (hu : l*d' = d*u)
    (hl : IsUnit (Ideal.Quotient.mk q (l+u')))
    (n : ℕ) (hn : u-u' ∈ q^n) : d-d' ∈ q^(n+1) := by
  have eq : (l+u') * (d-d') = d*(u'-u) := by linear_combination he - hu
  have hm : d*(u'-u) ∈ q^(n+1) := by
    rw [pow_succ']
    exact Ideal.mul_mem_mul hd (by simpa only [neg_sub] using (q^n).neg_mem hn)
  rw [← eq] at hm
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (lift_unit q _ hl (n+1)).mul_left_cancel
  rw [mul_zero,← map_mul];exact Ideal.Quotient.eq_zero_iff_mem.mpr hm

theorem equal [IsDomain B] [IsNoetherianRing B]
    (f g : i.Source k →ₐ[k] B)
    (hr : ∀ x, f x - g x ∈ q)
    (ht : f (i.target k) = g (i.target k))
    (hc : f (i.D k) ∈ q →
      ∃ l : B, l * f (i.D k) = g (i.D k) * g (i.remaining k) ∧
        l * g (i.D k) = f (i.D k) * f (i.remaining k) ∧
        IsUnit (Ideal.Quotient.mk q (l + g (i.remaining k)))) : f = g := by
  let := Ideal.Quotient.field q
  have lift (n : ℕ) : ∀ x, f x - g x ∈ q^n := by
    induction n with
    | zero => intro x;rw [pow_zero,Ideal.one_eq_top];exact Submodule.mem_top
    | succ n ih =>
      by_cases h : n = 0
      · subst n;rw [zero_add,pow_one]; exact hr
      let M := Ideal.Quotient.mkₐ k (q^(n+1))
      let F := M.comp f
      let G := M.comp g
      have hs (x) : (F x - G x)^2 = 0 := by
        change (M (f x) - M (g x))^2 = 0
        rw [← map_sub,sq,← map_mul]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [pow_succ];exact Ideal.mul_mem_mul (ih x) (hr x)
      suffices F = G from fun x => Ideal.Quotient.eq.mp (AlgHom.congr_fun this x)
      by_cases hz : f (i.D k) ∈ q
      · obtain ⟨l,h₁,h₂,hl⟩ := hc hz
        obtain ⟨_,hd,_,hy⟩ := i.tame_at k (nil23 k) ((Ideal.Quotient.mk q).comp f.toRingHom)
          (Ideal.Quotient.eq_zero_iff_mem.mpr hz)
        exact by_parameter F G hs (lift_unit q _ hd _) (lift_unit q _ hy _)
          (Ideal.Quotient.eq.mpr (at_jump q hz h₁ h₂ hl _ (ih _)))
      let I := (q^n).map (Ideal.Quotient.mk (q^(n+1)))
      have hi : I^2 = ⊥ := by
        apply bot_unique
        rw [show I = _ from rfl,← Ideal.map_pow,← pow_mul]
        exact (Ideal.map_mono (Ideal.pow_le_pow_right
          (show n+1 ≤ n*2 by omega))).trans (Ideal.map_quotient_self _).le
      let φ := Ideal.Quotient.mkₐ k I
      have hh : φ.comp F = φ.comp G := by
        apply AlgHom.ext; intro x
        apply Ideal.Quotient.eq.mpr
        change M (f x) - M (g x) ∈ I
        rw [← map_sub];exact Ideal.mem_map_of_mem _ (ih x)
      have hj : IsUnit ((φ.comp F) (i.coeff k (jac (i.Q k) (i.H k) i.n))) := by
        rw [jac,jacobian,map_mul,map_mul]
        exact ((lift_unit q _ (isUnit_iff_ne_zero.mpr (mt Ideal.Quotient.eq_zero_iff_mem.mp hz))
          _).map φ).mul (((i.unit_cofactor k (nil23 k)).map (i.coeff k)).map (φ.comp F))
      exact (lift_chart _ _ _ (i.monic_degree k).2.2.1 I hi (F (i.target k))
        (φ.comp F) rfl hj).unique ⟨rfl,rfl⟩ ⟨hh.symm,congrArg M ht.symm⟩
  apply AlgHom.ext
  intro x
  apply sub_eq_zero.mp
  exact Ideal.mem_bot.mp ((Ideal.iInf_pow_eq_bot_of_isDomain q
    (Ideal.IsMaximal.ne_top ‹q.IsMaximal›)).le (Ideal.mem_iInf.mpr (fun n => lift n x)))

end Mathieu.LocalTails.Tail.FinitePlace
