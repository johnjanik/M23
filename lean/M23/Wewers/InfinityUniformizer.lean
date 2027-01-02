import M23.Wewers.InfinityPole

/-! The proposed uniformizers have order one in the quotient expansion.
The pole order of y is the degree of Q, as follows by reversing H. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open PowerSeries Infinity

variable (i : Tail) (k : Type) [Field k]

def sourceParameter {E : Type*} [Field E] (x y : E) : E :=
  match i with
  | prim7 => x⁻¹
  | prim8 => x/y
  | new14 => x^3/y
  | new15 => y/x^2

private theorem reverse_monic (p : Polynomial k) (hp : p.Monic) (w : PowerSeries k)
    (hw : constantCoeff w = 0) (hn : inc k w ≠ 0) :
    ∃ A : PowerSeries k, constantCoeff A = 1 ∧
      Polynomial.aeval (inc k w)⁻¹ p = inc k A * (inc k w)⁻¹ ^ p.natDegree := by
  let x := (inc k w)⁻¹
  let A := Polynomial.aeval w p.reverse
  refine ⟨A,?_,?_⟩
  · have id' : constantCoeff.comp (algebraMap k (PowerSeries k)) = RingHom.id k := by
      ext; simp
    unfold A; rw [Polynomial.aeval_def,Polynomial.hom_eval₂,id',Polynomial.eval₂_id,
      hw,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse,hp.leadingCoeff]
  · have ha : inc k A = Polynomial.eval₂ (algebraMap k (Fr k)) (inc k w) p.reverse := by
      unfold A; rw [Polynomial.aeval_def,Polynomial.hom_eval₂]
      rfl
    let := invertibleOfNonzero (inv_ne_zero hn)
    have he := Polynomial.eval₂_reverse_mul_pow (algebraMap k (Fr k)) (inc k w)⁻¹ p
    rw [invOf_eq_inv,inv_inv] at he
    rw [Polynomial.aeval_def,ha,he]

private theorem parameter_formula (a b : Fr k) (ha : a ≠ 0) (hb : b ≠ 0) :
    i.sourceParameter ((a^i.n)⁻¹) ((a^(i.Q k).natDegree*b)⁻¹) =
    a * (match i with | prim7 => 1 | prim8 | new14 => b | new15 => b⁻¹) := by
  cases i with
  | prim7 => simp [sourceParameter,n]
  | prim8 =>
    have d : (prim8.Q k).natDegree = 3 := by simp only [Q]; compute_degree!
    rw [d];simp only [sourceParameter,n];field_simp
  | new14 =>
    have d : (new14.Q k).natDegree = 7 := by simp only [Q]; compute_degree!
    rw [d];simp only [sourceParameter,n];field_simp
  | new15 =>
    have d : (new15.Q k).natDegree = 5 := by simp only [Q]; compute_degree!
    rw [d];simp only [sourceParameter,n];field_simp

theorem pole_orders (U q : PowerSeries k) (hU : constantCoeff U = 1) (hq : q*U = X^23)
    (f : i.Source k →ₐ[k] Fr k)
    (hx : f (i.coeff k Polynomial.X) = (inc k (X^i.n))⁻¹)
    (ht : f (i.target k) = (inc k q)⁻¹) :
    ∃ r z : PowerSeries k,
      (f (i.radical k))⁻¹ = inc k r ∧ r.order = ↑(i.Q k).natDegree ∧
      i.sourceParameter (f (i.coeff k Polynomial.X)) (f (i.radical k)) = inc k z ∧
      z.order = 1 := by
  obtain ⟨_,hh,hn,hd⟩ := i.monic_degree k
  have ha := inc_ne (X_ne_zero (R := k))
  have hw := inc_ne (pow_ne_zero i.n (X_ne_zero (R := k)))
  have hq' : q ≠ 0 := left_ne_zero_of_mul (hq ▸ pow_ne_zero 23 X_ne_zero)
  have hU' := ne_zero_of_eq_one hU
  obtain ⟨A,hA,hp⟩ := reverse_monic k _ hh _ (by rw [map_pow,constantCoeff_X,zero_pow hn.ne']) hw
  let B := A * U⁻¹
  have hB : constantCoeff B = 1 := by simp [B,hA,hU]
  have b : inc k B ≠ 0 := inc_ne (fun h => zero_ne_one
    ((map_zero constantCoeff).symm.trans ((congrArg constantCoeff h).symm.trans hB)))
  have eq : f (i.radical k) = ((inc k X)^(i.Q k).natDegree * inc k B)⁻¹ := by
    have hf : f (i.radical k) * Polynomial.aeval (inc k (X^i.n))⁻¹ (i.H k) = (inc k q)⁻¹ := by
      rw [← hx,coeff,coordinates,← map_mul]
      exact ht
    have ht' : q = X^23 * U⁻¹ := by
      rw [← hq,mul_assoc,PowerSeries.mul_inv_cancel _ hU',mul_one]
    have he : f (i.radical k) * ((inc k X)^(i.Q k).natDegree * inc k B) = 1 := by
      rw [hp,ht',map_mul (inc k) (X^23),map_pow,map_pow,inv_pow,← pow_mul] at hf
      have e : f (i.radical k) * (inc k A * ((inc k X)^(i.n*(i.H k).natDegree))⁻¹) *
          ((inc k X)^23 * inc k U⁻¹) = 1 := by
        rw [hf,← map_pow,← map_mul,← ht',inv_mul_cancel₀ (inc_ne hq')]
      rw [← hd,pow_add] at e
      rw [show B = _ from rfl,map_mul]
      field_simp at e
      convert e using 1; ring
    exact eq_inv_of_mul_eq_one_left he
  let V := match i with | prim7 => (1 : PowerSeries k) | prim8 | new14 => B | new15 => B⁻¹
  have hV : constantCoeff V = 1 := by cases i <;> simp [V,hB]
  refine ⟨X^(i.Q k).natDegree * B,X*V,?_,?_,?_,?_⟩
  · rw [eq,inv_inv,map_mul (inc k) (X^_),map_pow]
  · rw [order_mul, order_X_pow,order_zero_of_isUnit (isUnit_iff_constantCoeff.mpr
      (show IsUnit (constantCoeff B) from hB ▸ isUnit_one)),add_zero]
  · rw [hx,map_pow,eq,parameter_formula _ _ _ _ ha b,map_mul (inc k) X V]
    have hi : inc k B⁻¹ = (inc k B)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul,PowerSeries.inv_mul_cancel _ (ne_zero_of_eq_one hB),map_one]
    cases i <;> simp only [V,hi,map_one]
  · rw [order_mul,order_X,order_zero_of_isUnit (isUnit_iff_constantCoeff.mpr
      (show IsUnit (constantCoeff V) from hV ▸ isUnit_one)),add_zero]

end Mathieu.LocalTails.Tail
