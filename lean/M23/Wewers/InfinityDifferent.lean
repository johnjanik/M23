import M23.Wewers.InfinityExpansion
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
The relative Kähler different of the substitution X ↦ t is generated
by t'. Here we use ordinary algebraic differentials. The expansion
theorem makes them finite, so the Krull intersection theorem gives
the formal chain rule for their universal derivation.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Infinity
open PowerSeries KaehlerDifferential
open scoped KaehlerDifferential

variable {k : Type} [Field k]
local notation "S" => PowerSeries k

private theorem continuous_rule (R : Subring S) (hC : ∀ a : k, C a ∈ R)
    {M : Type} [AddCommGroup M] [Module R M] [Module S M] [Module.Finite S M]
    (D : Derivation R S M) (f : S) :
    D f = derivative f • D X := by
  let err (z : S) := D z - derivative z • D X
  have step (z : S) : ∃ y : S, err z = (X : S) • err y := by
    let y := mk (fun p => coeff (p+1) z)
    let a := constantCoeff z
    have ha : D (C a) = 0 := D.map_algebraMap (⟨_,hC a⟩ : R)
    have he : z = X * y + C a := eq_X_mul_shift_add_const z
    refine ⟨y,?_⟩
    conv => lhs; rw [he]
    simp only [err,map_add,Derivation.leibniz,derivative_C,derivative_X,ha,add_zero,
      smul_eq_mul,mul_one,add_smul,mul_smul,smul_sub]
    abel
  have div (n : ℕ) (z : S) : ∃ v : M, err z = (X : S)^n • v := by
    induction n generalizing z with
    | zero => exact ⟨err z,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy⟩ := step z
      obtain ⟨v,hv⟩ := ih y
      exact ⟨v,by rw [hy,hv,pow_succ',mul_smul]⟩
  let I : Ideal S := Ideal.span {X}
  have hi : I ≠ ⊤ := by
    rw [show I = _ from rfl,Ne,Ideal.span_singleton_eq_top,isUnit_iff_constantCoeff,
      constantCoeff_X]
    exact not_isUnit_zero
  suffices err f ∈ (⊥ : Submodule S M) from sub_eq_zero.mp this
  rw [← I.iInf_pow_smul_eq_bot_of_isLocalRing hi,Submodule.mem_iInf]
  intro n
  obtain ⟨v,hv⟩ := div n f
  rw [hv]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton X)) _)
    (Submodule.mem_top : v ∈ (⊤ : Submodule S M))

variable {d : ℕ} {t : PowerSeries k} (hd : 0 < d) (ht : t.order = ↑d)

theorem finite_range : Module.Finite (sub hd ht).range S := by
  let R := (sub hd ht).range
  let F : (Fin d → R) →ₗ[R] S :=
    { toFun := fun c => ∑ i, c i • (X : S)^i.val
      map_add' := by intros; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,
        RingHom.id_apply] }
  apply Module.Finite.of_surjective F
  intro f
  obtain ⟨c,hc,_⟩ := expansion hd ht f
  exact ⟨fun i => ⟨_,(sub hd ht).mem_range_self (c i)⟩,hc⟩

private def quotientDerivation :
    Derivation (sub hd ht).range S (S ⧸ Ideal.span {derivative t}) := by
  let I : Ideal S := Ideal.span {derivative t}
  let q := Ideal.Quotient.mk I
  have zero (a : (sub hd ht).range) : q (derivative (a : S)) = 0 := by
    obtain ⟨a, f, rfl⟩ := a
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change derivative (substAlgHom (R := k) (sub_has hd ht) f) ∈ Ideal.span {derivative t}
    rw [coe_substAlgHom,derivative_subst (sub_has hd ht)]
    exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))
  have prod (x y : S) : q (derivative (x*y)) = x • q (derivative y) + y • q (derivative x) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
    simp only [Algebra.smul_def,Ideal.Quotient.algebraMap_eq,q]
  refine Derivation.mk' { toFun := fun x => q (derivative x)
                          map_add' := fun x y => by rw [map_add,map_add]
                          map_smul' := ?_ } prod
  intro r x
  change q (derivative ((r : S) * x)) = r • q (derivative x)
  rw [prod,zero,smul_zero,add_zero]
  rfl

theorem different_eq :
    Module.annihilator S Ω[S⁄(sub hd ht).range] = Ideal.span {derivative t} := by
  let R := (sub hd ht).range
  have hc (a : k) : C a ∈ R := ⟨_,sub_C hd ht a⟩
  have h : t ∈ R := ⟨_,sub_X hd ht⟩
  let : Module.Finite R S := finite_range hd ht
  let : Algebra.FiniteType R S := Module.Finite.finiteType S
  apply le_antisymm
  · intro a ha
    let δ := quotientDerivation hd ht
    have eq := congrArg δ.liftKaehlerDifferential
      ((Module.mem_annihilator.mp ha) (D R S X))
    rw [map_smul,Derivation.liftKaehlerDifferential_comp_D,map_zero] at eq
    let I : Ideal S := Ideal.span {derivative t}
    change a • Ideal.Quotient.mk I (derivative X) = 0 at eq
    rw [derivative_X,map_one,Algebra.smul_def,mul_one,Ideal.Quotient.algebraMap_eq] at eq
    exact Ideal.Quotient.eq_zero_iff_mem.mp eq
  · rw [Ideal.span_singleton_le_iff_mem,Module.mem_annihilator]
    have hz : derivative t • D R S X = 0 := by
      rw [← continuous_rule R hc (D R S) t]
      exact (D R S).map_algebraMap (⟨_,h⟩ : R)
    intro x
    have hx : x ∈ Submodule.span S (Set.range (D R S)) := by
      rw [span_range_derivation];exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z,rfl⟩ := hy
      rw [continuous_rule R hc (D R S) z,smul_comm,hz,smul_zero]
    | zero => exact smul_zero _
    | add y z _ _ hy hz => rw [smul_add,hy,hz,add_zero]
    | smul a y _ hy => rw [smul_comm,hy,smul_zero]

end Mathieu.LocalTails.Infinity
