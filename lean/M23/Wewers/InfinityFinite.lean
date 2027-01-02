import M23.Wewers.TameLevels
import M23.Wewers.InfinityHensel
import M23.Wewers.InfinityQuotient

/-!
For each critical point of a finite quotient chart lift its coordinates
with critical parameter D = X. The image of T has exact order two
and its differential has exact order one. Away from this locus the
Jacobian is a unit. This gives the finite part of the degree check.
-/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Tail
open Polynomial
variable {k : Type} [Field k]

private theorem lift_coord (P : k[X]) (hm : P.Monic) (hd : 0 < P.natDegree)
    (s : PowerSeries k) (a : k) (ha : P.eval a = PowerSeries.constantCoeff s)
    (hu : P.derivative.eval a ≠ 0) :
    ∃ x : PowerSeries k, PowerSeries.constantCoeff x = a ∧ aeval x P = s := by
  let φ := algebraMap k (PowerSeries k)
  let Q := P.map φ - C s
  have hm' : Q.Monic := by
    apply (hm.map φ).sub_of_left
    apply lt_of_le_of_lt degree_C_le
    rw [hm.degree_map,degree_eq_natDegree hm.ne_zero]
    exact_mod_cast hd
  have e : Q.map PowerSeries.constantCoeff = P - C (PowerSeries.constantCoeff s) := by
    have id' : PowerSeries.constantCoeff.comp φ = RingHom.id k := by
      ext a
      simp [φ]
    rw [show Q = _ from rfl,Polynomial.map_sub,map_map,id',map_id,Polynomial.map_C]
  obtain ⟨x,hx,hc⟩ := series_hensel Q hm' a
    (by rw [e,IsRoot.def,eval_sub,eval_C,ha,sub_self])
    (by rw [e,derivative_sub,derivative_C,sub_zero];exact hu)
  rw [IsRoot.def,show Q = _ from rfl,eval_sub,eval_C,eval_map,sub_eq_zero] at hx
  exact ⟨x,hc,hx⟩

private theorem coord_const (P : k[X]) (x : PowerSeries k) :
    PowerSeries.constantCoeff (aeval x P) = P.eval (PowerSeries.constantCoeff x) := by
  have e : PowerSeries.constantCoeff.comp (algebraMap k (PowerSeries k)) = RingHom.id k := by
    ext a
    simp
  rw [aeval_def,hom_eval₂,e,eval₂_id]

variable (i : Tail) [CharP k 23]

private theorem prime_zero (k : Type) [Field k] [CharP k 23] : IsNilpotent (23 : k) := by
  exact ⟨1,by simpa using CharP.cast_eq_zero k 23⟩

omit [CharP k 23] in
private theorem critical_degree (x : k) (hx : (i.critical k).eval x = 0) :
    (i.critical k).Monic ∧ 0 < (i.critical k).natDegree := by
  cases i
  · refine ⟨monic_of_natDegree_le_of_coeff_eq_one 8
      (by simp only [critical]; compute_degree!) (by simp only [critical]; compute_degree!),?_⟩
    exact lt_of_lt_of_le (by decide : 0 < 8) (le_natDegree_of_ne_zero
      (by show (X^8+17*X : k[X]).coeff 8 ≠ 0; rw [show (X^8+17*X : k[X]).coeff 8 = 1 by
        compute_degree!]; exact one_ne_zero))
  · refine ⟨monic_of_natDegree_le_of_coeff_eq_one 4
      (by simp only [critical]; compute_degree!) (by simp only [critical]; compute_degree!),?_⟩
    exact lt_of_lt_of_le (by decide : 0 < 4) (le_natDegree_of_ne_zero
      (by show (X^4+6*X^2+4 : k[X]).coeff 4 ≠ 0; rw [show (X^4+6*X^2+4 : k[X]).coeff 4 = 1 by
        compute_degree!]; exact one_ne_zero))
  · simp [critical] at hx
  · simp [critical] at hx

theorem finite_critical_series (x y : k) (hy : y^i.n = (i.Q k).eval x)
    (hx : (i.critical k).eval x = 0) :
    ∃ L : i.Source k →ₐ[k] PowerSeries k,
      PowerSeries.constantCoeff (L (i.coeff k X)) = x ∧
      PowerSeries.constantCoeff (L (i.radical k)) = y ∧ L (i.D k) = PowerSeries.X ∧
      (L (i.target k)).order = 2 ∧ (PowerSeries.derivative (L (i.target k))).order = 1 := by
  obtain ⟨F,fx,fy⟩ := chart_point (i.Q k) i.n x y (by simpa [aeval_def] using hy)
  have ev (P : k[X]) : F (i.coeff k P) = P.eval x := by
    rw [coeff,← coordinates,fx,aeval_def];rfl
  have hF : F (i.D k) = 0 := (ev _).trans hx
  obtain ⟨h2,hd,_,hn⟩ := i.tame_at k (prime_zero k) F.toRingHom hF
  change IsUnit (F (i.coeff k _)) at hd
  rw [ev,isUnit_iff_ne_zero] at hd
  change IsUnit (F ((i.n : i.Source k) * i.radical k ^ (i.n-1))) at hn
  rw [map_mul,map_natCast,map_pow,radical,fy,isUnit_iff_ne_zero] at hn
  obtain ⟨hm,hp⟩ := i.critical_degree x hx
  obtain ⟨a,ha,ha'⟩ := lift_coord _ hm hp PowerSeries.X x (by rw [hx, PowerSeries.constantCoeff_X]) hd
  obtain ⟨b,hb,hb'⟩ := lift_coord (X^i.n) (monic_X_pow _)
    (by rw [natDegree_X_pow]; exact (i.monic_degree k).2.2.1) (aeval a (i.Q k)) y
    (by rw [coord_const,ha,eval_pow,eval_X,hy])
    (by rw [derivative_X_pow,eval_mul,eval_C,eval_pow,eval_X];exact hn)
  rw [map_pow,aeval_X] at hb'
  obtain ⟨L,hxL,hyL⟩ := chart_point (i.Q k) i.n a b hb'
  have hD : L (i.D k) = PowerSeries.X := by rw [D,coeff,← coordinates,hxL,ha']
  let φ := PowerSeries.constantCoeff.comp L.toRingHom
  have hd' : φ (i.D k) = 0 := by
    change PowerSeries.constantCoeff (L (i.D k)) = 0
    rw [hD, PowerSeries.constantCoeff_X]
  have hv := (i.tame_at k (prime_zero k) φ hd').2.2.1
  change IsUnit (PowerSeries.constantCoeff (L (i.remaining k))) at hv
  refine ⟨L,by rw [coeff,hxL,ha],by rw [radical,hyL,hb],hD,?_⟩
  rw [factor,map_mul,map_pow,hD]
  constructor
  · rw [PowerSeries.order_mul,PowerSeries.order_X_pow,
      PowerSeries.order_zero_of_isUnit (PowerSeries.isUnit_iff_constantCoeff.mpr hv),add_zero]
    rfl
  · have hz := Ramified.derivative_leading _ (isUnit_iff_ne_zero.mp hv) 2
      (by simpa using isUnit_iff_ne_zero.mp h2)
    rw [map_add,PowerSeries.derivative_one,zero_add] at hz
    exact hz

/-- The only finite support of the ramification divisor. -/
abbrev CriticalPoint (k : Type) [Field k] :=
  {p : k × k // p.2^i.n = (i.Q k).eval p.1 ∧ (i.critical k).eval p.1 = 0}

theorem unit_away_critical (x : k) (hx : (i.critical k).eval x ≠ 0) :
    IsUnit ((jac (i.Q k) (i.H k) i.n).eval x) := by
  rw [jac, jacobian,eval_mul]
  exact (isUnit_iff_ne_zero.mpr hx).mul ((i.unit_cofactor k (prime_zero k)).map (evalRingHom x))

theorem finite_critical_count (k : Type) [Field k] [CharP k 23] [IsAlgClosed k] :
    Nat.card (i.CriticalPoint k) = if i = prim7 ∨ i = prim8 then 8 else 0 := by
  split
  · exact i.critical_card k ‹_›
  · rename_i h
    have he : i.critical k = 1 := by cases i <;> first | rfl | simp at h
    have : IsEmpty (i.CriticalPoint k) := ⟨fun z => by
      obtain ⟨z,_,eq⟩ := z
      rw [he,eval_one] at eq
      exact one_ne_zero eq⟩
    exact Nat.card_of_isEmpty

/-- Numerical Riemann–Hurwitz check against the candidate genus from
the radical equation. This computes both sides of the identity without
assuming the genus of a smooth projective completion. -/
theorem degree_check (k : Type) [Field k] [CharP k 23] [IsAlgClosed k]
    (q : PowerSeries k) (hq : (PowerSeries.derivative q).order = ↑(22+2*i.conductor : ℕ))
    : 2 * ((i.n - 1) * ((i.Q k).natDegree - 1) / 2) + 44 =
      Nat.card (i.CriticalPoint k) + (PowerSeries.derivative q).order.toNat := by
  rw [i.finite_critical_count k,hq,ENat.toNat_natCast]
  cases i with
  | prim7 => simp [n,conductor]
  | prim8 =>
    have d : (prim8.Q k).natDegree = 3 := by simp only [Q]; compute_degree!
    rw [d]; decide
  | new14 =>
    have d : (new14.Q k).natDegree = 7 := by simp only [Q]; compute_degree!
    rw [d]; decide
  | new15 =>
    have d : (new15.Q k).natDegree = 5 := by simp only [Q]; compute_degree!
    rw [d]; decide

end Mathieu.LocalTails.Tail
