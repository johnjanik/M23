import M23.Geometric.Readout
import M23.Geometric.Place
import M23.Geometric.ExplicitField
import M23.Geometric.JointDescent

/-!
Compute the permutations from a prime, a fourth root of -23, and a square root
of -1 in a normal field. No Galois permutation, orbit computation or global
Galois group identification is an input to the existence theorem.
-/
set_option autoImplicit false
noncomputable section
namespace M23Audit.Chart
open NumberField Hurwitz Ideal ResidueAction
open Mathieu.LocalTails
set_option maxHeartbeats 1500000

variable {K : Type*} [Field K] [NumberField K]
structure Realization (Q : Ideal (𝓞 K)) (π i : 𝓞 K) where
  order : Pt K ≃ Fin 7
  isMax : Q.IsMaximal
  read : letI := isMax
         letI := Ideal.Quotient.field Q
         ∀ x, Reads Q π (coord x) (symbols (Ideal.Quotient.mk Q i) (order x))
  τ : Gal(K/ℚ)
  φ : Gal(K/ℚ)
  inert : τ ∈ Q.inertia Gal(K/ℚ)
  negates : τ (π : K) = -(π : K)
  frobenius : IsArithFrobAt ℤ φ Q
  fixes : φ (π : K) = (π : K)
  actI : ∀ x, order (τ.toAlgHom.comp x) = I (order x)
  actF : ∀ x, order (φ.toAlgHom.comp x) = F (order x)

variable (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(23:ℤ)})]

theorem realize [IsGalois ℚ K] (tameK : ¬ 23 ∣ Nat.card Gal(K/ℚ))
    (spl : (poly.map (algebraMap ℚ K)).Splits)
    {π i : 𝓞 K} (hp : π^4 = -23) (hi : i^2 = -1) :
    Nonempty (Realization Q π i) := by
  have := maximal Q
  have := characteristic Q
  let := Ideal.Quotient.field Q
  let r := Ideal.Quotient.mk Q
  have rp : r π = 0 := by
    apply (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp
    rw [← map_pow,hp,map_neg,map_ofNat,pzero,neg_zero]
  have ri : (r i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  obtain ⟨e,he⟩ := labels Q π hp (r i) ri spl
  obtain ⟨τ,φ,ht,hn,hf,hfix⟩ := exists_local_generators Q tameK π hp
  refine ⟨⟨e,maximal Q,he,τ,φ,ht,hn,hf,hfix,?_,?_⟩⟩
  · intro x
    apply identify Q π rp he
    rw [← inertia_list]
    exact read_i Q π ht hn (he x)
  · intro x
    apply identify Q π rp he
    rw [← frob_list ri]
    exact read_f Q π hf hfix (he x)

theorem at_prime (q : Ideal (𝓞 N)) [q.IsPrime] [q.LiesOver (span {(23:ℤ)})]
    {π i : 𝓞 N} (hp : π^4 = -23) (hi : i^2 = -1) :
    Nonempty (Realization q π i) :=
  realize q tame poly_splits hp hi

theorem inhabited :
    ∃ (q : Ideal (𝓞 N)) (π i : 𝓞 N), q.IsPrime ∧ q.LiesOver (span {(23:ℤ)}) ∧
      π^4 = -23 ∧ i^2 = -1 ∧ Nonempty (Realization q π i) := by
  obtain ⟨q,hq,h23⟩ := exists_place N
  obtain ⟨π,hp⟩ := exists_pi
  obtain ⟨i,hi⟩ := exists_i
  exact ⟨q,π,i,hq,h23,hp,hi,at_prime q hp hi⟩

end M23Audit.Chart
