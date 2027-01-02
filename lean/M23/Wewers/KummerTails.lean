import M23.Wewers.LocalJets
import M23.Wewers.KummerScale
import M23.Wewers.KummerRHS
import M23.Wewers.CentralLocal
import M23.Wewers.Auxiliary

/-!
At each attachment expand the normalized Kummer ratio P(x)/P(cx).
The congruence on η is modulo 23 in the coefficient ring itself. Reduction
only modulo the maximal ideal would not justify division by ϖ^(23h).
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial Central
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
variable {R S : Type} [CommRing R] [CommRing S] (i : Tail)

def numerator (η : R) := localProduct i.delta (i.direction η)
def denominator (η c : R) := (i.numerator η).comp (C c * X)
def difference (η c : R) := i.numerator η - i.denominator η c

private theorem scale_coeff (p : R[X]) (c : R) (r : ℕ) :
    (p.comp (C c * X)).coeff r = p.coeff r * c^r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, add_mul]
  | monomial n u =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, pow_comp, C_comp, X_comp,
      mul_pow, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split
    · subst_vars; rfl
    · rw [zero_mul]

theorem difference_coeff (η c : R) (r : ℕ) :
    (i.difference η c).coeff r = (i.numerator η).coeff r * (1-c^r) := by
  rw [difference,denominator,coeff_sub,scale_coeff,mul_sub,mul_one]

theorem jet_map {η : R} (hη : (23 : R) ∣ η - 2) (φ : R →+* S)
    (hφ : (23 : S) = 0) (ψ : ZMod 23 →+* S) (r : ℕ) (hr : r < 16) :
    φ ((i.numerator η).coeff r) = ψ (i.jet r) := by
  have he : φ η = 2 := by
    have hd := map_dvd φ hη
    rwa [map_ofNat,hφ,zero_dvd_iff,map_sub,map_ofNat,sub_eq_zero] at hd
  rw [← i.jet_eq r hr, ← coeff_map, ← coeff_map]
  simp [numerator,orbitPoly,localProduct,Polynomial.map_prod,direction,apply_ite φ,apply_ite ψ,he,map_ofNat]

theorem below_jump {η c : R} (hη : (23 : R) ∣ η - 2) (hc : c^i.delta = 1)
    (r : ℕ) (hr : r < i.conductor) : (23 : R) ∣ (i.difference η c).coeff r := by
  have h16 : r < 16 := hr.trans (by cases i <;> decide)
  have tab : ∀ v : Fin 16, v.val < i.conductor → i.jet v.val = 0 ∨ i.delta ∣ v.val :=
    by cases i <;> decide +kernel
  rw [difference_coeff]
  rcases tab ⟨r,h16⟩ hr with hz | ⟨l,hl⟩
  · apply dvd_mul_of_dvd_left
    let I := Ideal.span {(23 : R)}
    let φ := Ideal.Quotient.mk I
    have hφ : (23 : R ⧸ I) = 0 := by
      rw [← map_ofNat φ,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr dvd_rfl
    let ψ := ZMod.castHom (ringChar.dvd (by simpa using hφ : (↑(23 : ℕ) : R ⧸ I) = 0)) (R ⧸ I)
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [i.jet_map hη φ hφ ψ r h16, show i.jet r = 0 from hz, map_zero]
  · change r = i.delta * l at hl
    rw [hl,pow_mul,hc,one_pow,sub_self,mul_zero]
    exact dvd_zero _

variable {K : Type} [Field K] [CharP K 23]

theorem at_jump {η c : R} (hη : (23 : R) ∣ η - 2) (hc : c^i.delta = 1)
    (φ : R →+* K) (hne : φ c ≠ 1) :
    φ ((i.difference η c).coeff i.conductor) ≠ 0 := by
  have nz : i.jet i.conductor ≠ 0 := by cases i <;> decide +kernel
  have hφ : (23 : K) = 0 := by simpa using CharP.cast_eq_zero K 23
  let ψ := ZMod.castHom (dvd_refl 23) K
  rw [difference_coeff,map_mul,i.jet_map hη φ hφ ψ _ (by cases i <;> decide),
    map_sub,map_one,map_pow]
  refine mul_ne_zero ((map_ne_zero ψ).mpr nz) (sub_ne_zero.mpr ?_)
  intro he
  obtain ⟨a,ha⟩ : i.delta ∣ i.conductor+1 := by cases i <;> decide
  have h := congrArg φ (show c^(i.conductor+1) = 1 by rw [ha,pow_mul,hc,one_pow])
  rw [map_pow,map_one,pow_succ,← he,one_mul] at h
  exact hne h

/-- Coalescing marks erase the leading coefficient. -/
theorem at_jump_iff {η c : R} (hη : (23 : R) ∣ η - 2) (hc : c^i.delta = 1)
    (φ : R →+* K) :
    φ ((i.difference η c).coeff i.conductor) ≠ 0 ↔ φ c ≠ 1 := by
  refine ⟨fun hn e => hn ?_, i.at_jump hη hc φ⟩
  rw [difference_coeff,map_mul,map_sub,map_one,map_pow,e,one_pow,sub_self,mul_zero]

/-- On the new tail the degree 3 or 4 term is an obstruction to
the proposed jump unless the residual ratio is a root of unity. -/
theorem fresh_obstruction {η : R} (hη : (23 : R) ∣ η - 2) (c : R)
    (φ : R →+* K) (hi : i = new14 ∨ i = new15) :
    i.delta < i.conductor ∧
      (φ ((i.difference η c).coeff i.delta) = 0 ↔ φ c ^ i.delta = 1) := by
  have nz : i.jet i.delta ≠ 0 := by rcases hi with rfl|rfl <;> decide +kernel
  have hp : (23 : K) = 0 := by simpa using CharP.cast_eq_zero K 23
  let ψ := ZMod.castHom (dvd_refl 23) K
  refine ⟨by cases i <;> decide,?_⟩
  rw [difference_coeff,map_mul,i.jet_map hη φ hp ψ _ (by cases i <;> decide),
    map_sub,map_one,map_pow,mul_eq_zero,or_iff_right ((map_ne_zero ψ).mpr nz),sub_eq_zero,eq_comm]

/-- A cleared transform, including the denominator and both residue
equations. The coefficient L is nonzero before the final change of scale. -/
structure Transform (η c ϖ : R) (φ : R →+* K) (D : R[X]) (L : K) : Prop where
  scale : ϖ^(22*i.conductor) = -23
  vanishes : φ ϖ = 0
  equation : ∀ x y : R, (1+ϖ^i.conductor*y)^23 *
      (i.denominator η c).eval (ϖ^23*x) - (i.numerator η).eval (ϖ^23*x) =
      ϖ^(23*i.conductor) * ((scaledPower i.conductor ϖ).eval y *
        (i.denominator η c).eval (ϖ^23*x) - D.eval x)
  left : (scaledPower i.conductor ϖ).map φ = X^23-X
  unit : ((i.denominator η c).comp (C (ϖ^23) * X)).map φ = 1
  right : D.map φ = C L * X^i.conductor
  exact_order : L ≠ 0

theorem transform {η c ϖ : R} (hη : (23 : R) ∣ η - 2) (hc : c^i.delta = 1)
    (φ : R →+* K) (hne : φ c ≠ 1) (e : ϖ^(22*i.conductor) = -23) (hz : φ ϖ = 0) :
    ∃ D L, i.Transform η c ϖ φ D L := by
  have hh : 0 < i.conductor := by cases i <;> decide
  obtain ⟨D,eq,hD⟩ := scaled_rhs (i.difference η c) i.conductor hh (by cases i <;> decide)
    ϖ φ e hz (by simp [difference_coeff]) (fun r _ => i.below_jump hη hc r)
  refine ⟨D,_,e,hz,?_,scaledPower_map _ _ hh _ hz,?_,hD,i.at_jump hη hc φ hne⟩
  · intro x y
    have lhs := congrArg (eval y) (scaledPower_identity i.conductor ϖ e)
    have rhs := congrArg (eval x) eq
    simp only [difference,eval_comp,eval_sub,eval_pow,eval_add,eval_mul,eval_C,
      eval_X,eval_one] at lhs rhs
    rw [sub_eq_iff_eq_add.mp lhs, sub_eq_iff_eq_add.mp rhs]
    ring
  · simp [denominator, Polynomial.map_comp,hz,numerator,localProduct,Polynomial.map_prod,eval_prod]

/-- After rescaling the first coordinate, the model satisfies the
reduced equation. The base coordinate changes by the eleventh power. -/
theorem Transform.normalize {k : Type} [Field k] [CharP k 23] [IsAlgClosed k]
    {i : Tail} {η c ϖ : R} {φ : R →+* k} {D : R[X]} {L : k}
    (t : i.Transform η c ϖ φ D L) :
    ∃ a : k, a ≠ 0 ∧ (D.map φ).comp (C a * X) = X^i.conductor ∧
      (C a * X : k[X])^11 = C (a^11) * X^11 ∧
      aeval (Auxiliary.modelY i (0 : k)) ((scaledPower i.conductor ϖ).map φ) =
        aeval (Auxiliary.modelX i (0 : k)) ((D.map φ).comp (C a * X)) := by
  have hh : 0 < i.conductor := by cases i <;> decide
  obtain ⟨a,e⟩ := IsAlgClosed.exists_pow_nat_eq L⁻¹ hh
  have eq : (D.map φ).comp (C a * X) = X^i.conductor := by
    rw [t.right,mul_comp,C_comp,pow_comp,X_comp,mul_pow,← map_pow,e,← mul_assoc,
      ← map_mul,mul_inv_cancel₀ t.exact_order,map_one,one_mul]
  refine ⟨a,fun ha => ?_,eq,by rw [mul_pow,map_pow],?_⟩
  · rw [ha,zero_pow hh.ne'] at e
    exact inv_ne_zero t.exact_order e.symm
  · rw [t.left,eq,map_sub,map_pow,aeval_X,map_pow,aeval_X,Auxiliary.pure]

end Mathieu.LocalTails.Tail
