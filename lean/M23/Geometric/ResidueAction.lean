import M23.Frobenius

/-!
Arithmetic actions at a fixed prime of a Galois number field over 23.
-/

set_option autoImplicit false
namespace M23Audit.ResidueAction
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩
open NumberField Ideal
variable {K : Type*} [Field K] [NumberField K]

theorem exists_frob (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(23 : ℤ)})]
    [IsGalois ℚ K] : ∃ φ : Gal(K/ℚ), IsArithFrobAt ℤ φ Q := by
  have hp0 : span {(23 : ℤ)} ≠ ⊥ := by rw [Ne, span_singleton_eq_bot]; decide
  have := Ring.HasFiniteQuotients.finiteQuotient (ne_bot_of_liesOver_of_ne_bot hp0 Q)
  exact IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) Q

theorem frob_eval (Q : Ideal (𝓞 K)) [Q.LiesOver (span {(23 : ℤ)})]
    {φ : Gal(K/ℚ)} (hφ : IsArithFrobAt ℤ φ Q) (a b : 𝓞 K)
    (h : φ (a : K) = (b : K)) :
    Ideal.Quotient.mk Q b = Ideal.Quotient.mk Q a ^ 23 := by
  have h1 := hφ.mk_apply a
  have h2 : MulSemiringAction.toAlgHom ℤ (𝓞 K) φ a = b := by
    ext
    exact h
  rw [Mathieu.card_quotient_under 23 Q, h2] at h1
  exact h1

theorem inertia_eval (Q : Ideal (𝓞 K)) {τ : Gal(K/ℚ)} (hτ : τ ∈ Q.inertia Gal(K/ℚ))
    (a b : 𝓞 K) (h : τ (a : K) = (b : K)) :
    Ideal.Quotient.mk Q b = Ideal.Quotient.mk Q a := by
  have h2 : τ • a = b := by ext; exact h
  rw [← h2, Ideal.Quotient.eq]
  exact hτ a


variable [IsGalois ℚ K]

/-- The trace of an integral element whose conjugates all vanish at Q
is divisible by 23 in the integer ring, even at a ramified prime. -/
private theorem trace_dvd (Q : Ideal (𝓞 K)) [Q.LiesOver (span {(23 : ℤ)})]
    (y : 𝓞 K) (hy : ∀ g : Gal(K/ℚ), g • y ∈ Q) :
    (23 : 𝓞 K) ∣ ∑ g : Gal(K/ℚ), g • y := by
  have hi (a : Gal(K/ℚ)) : a • (∑ g : Gal(K/ℚ), g • y) = ∑ g : Gal(K/ℚ), g • y := by
    change (MulSemiringAction.toRingHom _ _ a) _ = _
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun g => (mul_smul a g y).symm)
  obtain ⟨b,hb⟩ := Algebra.IsInvariant.isInvariant (A := ℤ) _ hi
  have hq : (algebraMap ℤ (𝓞 K)) b ∈ Q := hb.symm ▸ Q.sum_mem (fun g _ => hy g)
  have hd : (23 : ℤ) ∣ b := mem_span_singleton.mp ((mem_of_liesOver Q _ _).mpr hq)
  rw [← hb]
  simpa using map_dvd (algebraMap ℤ (𝓞 K)) hd

/-- Insert interpolation factors into the trace. Each step uses linearity
over the coefficient ring after expanding the factor. -/
private theorem weighted_trace_dvd (Q : Ideal (𝓞 K)) [Q.LiesOver (span {(23 : ℤ)})]
    (x : Gal(K/ℚ) → 𝓞 K) (S : Finset Gal(K/ℚ)) (y : 𝓞 K)
    (hy : ∀ g : Gal(K/ℚ), g • y ∈ Q) :
    (23 : 𝓞 K) ∣ ∑ g : Gal(K/ℚ), (g • y) * ∏ t ∈ S, (g • x t - t • x t) := by
  classical
  induction S using Finset.induction_on generalizing y with
  | empty => simpa using trace_dvd Q y hy
  | @insert a S ha ih =>
    have h (g : Gal(K/ℚ)) :
        (g • y) * ∏ t ∈ insert a S, (g • x t - t • x t) =
        (g • (x a * y)) * (∏ t ∈ S, (g • x t - t • x t)) -
          (a • x a) * ((g • y) * (∏ t ∈ S, (g • x t - t • x t))) := by
      rw [Finset.prod_insert ha, smul_mul']
      ring
    simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact dvd_sub (ih (x a * y) (fun g => by rw [smul_mul']; exact Q.mul_mem_left _ (hy g)))
      (dvd_mul_of_dvd_right (ih y hy) _)

/-- A square root of -23 is moved by the inertia group at every prime over 23.
The proof uses the trace weighted by functions separating every non-inertia element. -/
theorem inertia_moves_sqrt (Q : Ideal (𝓞 K)) [hQ : Q.IsPrime] [Q.LiesOver (span {(23 : ℤ)})]
    (hp : ¬ 23 ∣ Nat.card Gal(K/ℚ)) (y : 𝓞 K) (hy : y ^ 2 = -23) :
    ∃ τ : Gal(K/ℚ), τ ∈ Q.inertia Gal(K/ℚ) ∧ τ • y ≠ y := by
  classical
  by_contra! hfix
  let I := Q.inertia Gal(K/ℚ)
  have hp23 : (23 : 𝓞 K) ∈ Q := by
    have h := (mem_of_liesOver Q (span {(23 : ℤ)}) 23).mp (mem_span_singleton.mpr dvd_rfl)
    simpa using h
  have hyQ (g : Gal(K/ℚ)) : g • y ∈ Q := by
    apply hQ.mem_of_pow_mem 2
    change (MulSemiringAction.toRingHom _ _ g y)^2 ∈ Q
    rw [← map_pow,hy,map_neg,map_ofNat]
    exact Q.neg_mem hp23
  have sep (t : Gal(K/ℚ)) : ∃ x : 𝓞 K, t ∉ I → t • x - x ∉ Q := by
    by_cases ht : t ∈ I
    · exact ⟨0, fun hn => (hn ht).elim⟩
    change t ∉ Q.inertia Gal(K/ℚ) at ht
    rw [mem_inertia] at ht
    push Not at ht
    obtain ⟨x,hx⟩ := ht
    exact ⟨x,fun _ => hx⟩
  choose x hx using sep
  let S := Finset.univ.filter fun t => t ∉ I
  let W (g : Gal(K/ℚ)) := ∏ t ∈ S, (g • x t - t • x t)
  have van (g : Gal(K/ℚ)) (hg : g ∉ I) : W g = 0 :=
    Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩) (sub_self _)
  have good : W 1 ∉ Q := by
    unfold W
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro t ht
    rw [one_smul, Ne, Ideal.Quotient.eq_zero_iff_mem]
    intro hmem
    apply hx t (Finset.mem_filter.mp ht).2
    simpa using Q.neg_mem hmem
  let U := Finset.univ.filter fun t => t ∈ I
  let z := ∑ g ∈ U, W g
  have hz : z ∉ Q := by
    have hres (g : Gal(K/ℚ)) (hg : g ∈ U) : Ideal.Quotient.mk Q (W g) = Ideal.Quotient.mk Q (W 1) := by
      have hin : g ∈ Q.inertia Gal(K/ℚ) := (Finset.mem_filter.mp hg).2
      unfold W
      rw [map_prod,map_prod]
      apply Finset.prod_congr rfl
      intro t _
      rw [one_smul,map_sub,map_sub,Ideal.Quotient.eq.mpr (hin (x t))]
    have eq : Ideal.Quotient.mk Q z = Ideal.Quotient.mk Q ((U.card : 𝓞 K) * W 1) := by
      unfold z
      rw [map_mul,map_natCast,map_sum,Finset.sum_congr rfl hres,
        Finset.sum_const,nsmul_eq_mul]
    have hU : U.card = Nat.card I := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_subtype (fun t => t ∈ I)).symm
    have hcard : (U.card : 𝓞 K) ∉ Q := by
      intro hm
      have hm' : algebraMap ℤ (𝓞 K) (U.card : ℤ) ∈ Q := by simpa using hm
      have hd := mem_span_singleton.mp ((mem_of_liesOver Q (span {(23 : ℤ)}) _).mpr hm')
      have hd' : 23 ∣ U.card := by exact_mod_cast hd
      rw [hU] at hd'
      exact hp (dvd_trans hd' I.card_subgroup_dvd_card)
    rw [← Ideal.Quotient.eq_zero_iff_mem,eq,Ideal.Quotient.eq_zero_iff_mem]
    exact hQ.mul_notMem hcard good
  have hd : (23 : 𝓞 K) ∣ y*z := by
    have eq : y*z = ∑ g : Gal(K/ℚ), (g • y) * W g := by
      change y * (∑ g ∈ U, W g) = _
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl (g := fun g => (g • y) * W g) ?_).trans
        (Finset.sum_subset (Finset.filter_subset _ _) ?_)
      · intro g hg
        rw [hfix g (Finset.mem_filter.mp hg).2]
      · intro g hg hgu
        rw [van g (fun h => hgu (Finset.mem_filter.mpr ⟨hg,h⟩)),mul_zero]
    rw [eq]
    exact weighted_trace_dvd Q x S y hyQ
  obtain ⟨a,ha⟩ := hd
  have hne : y ≠ 0 := by intro e; rw [e] at hy; norm_num at hy
  have he : z = -(y*a) := by
    apply mul_left_cancel₀ hne
    rw [ha, mul_neg, ← mul_assoc, ← sq, hy, neg_mul, neg_neg]
  apply hz
  rw [he]
  exact Q.neg_mem (Q.mul_mem_right _ (by simpa using hyQ 1))


omit [IsGalois ℚ K] in
/-- In odd residue characteristic, inertia fixes any square root of -1. -/
theorem inertia_fixes_i (Q : Ideal (𝓞 K)) [hQ : Q.IsPrime] [Q.LiesOver (span {(23 : ℤ)})]
    {τ : Gal(K/ℚ)} (hτ : τ ∈ Q.inertia Gal(K/ℚ)) {i : K} (hi : i ^ 2 = -1) :
    τ i = i := by
  have hτi : (τ i) ^ 2 = i ^ 2 := by rw [← map_pow,hi,map_neg,map_one]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hτi with he|he
  · exact he
  let j : 𝓞 K := ⟨i,IsIntegral.of_pow (show 0 < 2 by decide) (hi.symm ▸ isIntegral_one.neg)⟩
  have hs : τ • j = -j := RingOfIntegers.ext he
  have hj : j ^ 2 = -1 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow,map_neg,map_one]
    exact hi
  have hn : (2 : 𝓞 K) ∉ Q := by
    intro hm
    have h2 : algebraMap ℤ (𝓞 K) 2 ∈ Q := by simpa using hm
    have hd := mem_span_singleton.mp ((mem_of_liesOver Q (span {(23 : ℤ)}) _).mpr h2)
    exact (by decide : ¬ (23 : ℤ) ∣ 2) hd
  have hmem := hτ j
  rw [hs,show -j - j = -(2 * j) by ring,neg_mem_iff] at hmem
  have hm := (hQ.mem_or_mem hmem).resolve_left hn
  have h1 : j^2 ∈ Q := by rw [sq]; exact Q.mul_mem_left _ hm
  rw [hj, neg_mem_iff] at h1
  exact (hQ.ne_top ((eq_top_iff_one Q).mpr h1)).elim

omit [IsGalois ℚ K] in
/-- Left multiplication by inertia preserves arithmetic Frobenius at Q. -/
theorem inertia_mul_frob (Q : Ideal (𝓞 K)) {τ φ : Gal(K/ℚ)}
    (hτ : τ ∈ Q.inertia Gal(K/ℚ)) (hφ : IsArithFrobAt ℤ φ Q) :
    IsArithFrobAt ℤ (τ * φ) Q := by
  intro a
  change (τ * φ) • a - a ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q
  rw [mul_smul, ← sub_add_sub_cancel (τ • φ • a) (φ • a)]
  exact Q.add_mem (hτ _) (hφ a)

/-- The inertia group is transitive on the four roots of X^4+23.
A quarter-turn detected on the square is a quarter-turn on the root,
because the quotient is a fourth root of unity fixed by inertia. -/
theorem quarter_turn (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(23 : ℤ)})]
    (hp : ¬ 23 ∣ Nat.card Gal(K/ℚ)) (π : 𝓞 K) (hπ : π ^ 4 = -23) :
    ∃ τ : Gal(K/ℚ), τ ∈ Q.inertia Gal(K/ℚ) ∧ τ (τ (π : K)) = -(π : K) ∧
      (τ (π : K)) ^ 2 = -(π : K) ^ 2 := by
  obtain ⟨τ, hτ,hmove⟩ := inertia_moves_sqrt Q hp (π^2) (by rw [← pow_mul]; exact hπ)
  have h4 : (π : K)^4 = -23 := by
    change (algebraMap (𝓞 K) K π)^4 = _
    rw [← map_pow,hπ,map_neg,map_ofNat]
  have hn : (π : K) ≠ 0 := by intro he; rw [he] at h4; norm_num at h4
  have h2 : (τ (π : K))^2 = -(π : K)^2 := by
    have h : ((τ (π : K))^2)^2 = ((π : K)^2)^2 := by
      rw [← pow_mul, ← pow_mul,show 2*2 = 4 by decide,← map_pow,h4,map_neg,map_ofNat]
    apply (eq_or_eq_neg_of_sq_eq_sq _ _ h).resolve_left
    intro eq
    apply hmove
    apply RingOfIntegers.ext
    change τ (algebraMap (𝓞 K) K (π^2)) = algebraMap (𝓞 K) K (π^2)
    rw [map_pow,map_pow]
    exact eq
  let i := τ (π : K)/(π : K)
  have hi : i^2 = -1 := by rw [show i = _ from rfl,div_pow,h2,neg_div,div_self (pow_ne_zero _ hn)]
  have he : τ (π : K) = i * (π : K) := (div_mul_cancel₀ _ hn).symm
  refine ⟨τ,hτ,?_,h2⟩
  rw [he,map_mul,inertia_fixes_i Q hτ hi,he,← mul_assoc,← sq,hi,neg_one_mul]


/-- Inertia and arithmetic Frobenius can be chosen in the subgroup fixing √(-23).
The former negates the quartic uniformizer. The latter fixes it. -/
theorem exists_local_generators (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(23 : ℤ)})]
    (hp : ¬ 23 ∣ Nat.card Gal(K/ℚ)) (π : 𝓞 K) (hπ : π ^ 4 = -23) :
    ∃ τ φ : Gal(K/ℚ), τ ∈ Q.inertia Gal(K/ℚ) ∧ τ (π : K) = -(π : K) ∧
      IsArithFrobAt ℤ φ Q ∧ φ (π : K) = (π : K) := by
  obtain ⟨w,hw,hwπ,hw2⟩ := quarter_turn Q hp π hπ
  have hin : w * w ∈ Q.inertia Gal(K/ℚ) := (Q.inertia Gal(K/ℚ)).mul_mem hw hw
  obtain ⟨σ,hσ⟩ := exists_frob Q
  have h4 : (π : K)^4 = -23 := by
    change (algebraMap (𝓞 K) K π)^4 = _
    rw [← map_pow,hπ,map_neg,map_ofNat]
  have h : ((σ (π : K))^2)^2 = ((π : K)^2)^2 := by
    rw [← pow_mul, ← pow_mul,show 2*2 = 4 by decide,← map_pow,h4,map_neg,map_ofNat]
  obtain ⟨f,hf,hf2⟩ : ∃ f : Gal(K/ℚ), IsArithFrobAt ℤ f Q ∧
      (f (π : K)) ^ 2 = (π : K)^2 := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with e|e
    · exact ⟨σ,hσ,e⟩
    · refine ⟨w*σ,inertia_mul_frob Q hw hσ,?_⟩
      rw [AlgEquiv.mul_apply,← map_pow,e,map_neg,map_pow,hw2,neg_neg]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hf2 with e|e
  · exact ⟨w*w,f,hin,hwπ,hf,e⟩
  · refine ⟨w*w,(w*w)*f,hin,hwπ,inertia_mul_frob Q hin hf,?_⟩
    rw [AlgEquiv.mul_apply,e,map_neg,AlgEquiv.mul_apply,hwπ,neg_neg]

end M23Audit.ResidueAction
