/-
The class vectors `(C, 23A, 23B)` of `M₂₃` for `C` = 3A, 4A, 5A, 6A, 8A
([GM, Theorem E (iv) and Proposition 7.4]).

Main results.

* `mk_eq_Cl_iff`: the class `Cl k` consists of the elements of `M₂₃` with the cycle type
  of the `k`-th representative.
* `ncard_classVectors`: the inner Nielsen classes `Ni^in(C, 23A, 23B)` have
  `134, 660, 1422, 1632, 2272` elements.
* `ncard_real_classVectors`: of these, `16, 42, 32, 72, 0` are fixed by `kappaCls`, the
  action of complex conjugation for real branch points.

How the counts are proved.  Every class of triples has a representative
`((g₂ c)⁻¹, g₂, c)` with `c = h g₃ h⁻¹` (`exists_tri`).  Two elements `h`, `h'` give the
same class exactly when `h' = z h w` with `z ∈ ⟨g₂⟩` and `w ∈ ⟨g₃⟩`; the `529` products
are distinct (`tri_fiber`).  A triple of this shape generates `M₂₃` as soon as the first
entry has the cycle type of `C`: the group is transitive and has an element whose order
does not divide `253` (`eq_M23_of_transitive`).  So

  `529 * |Ni^in(C, 23A, 23B)| = #{h ∈ M₂₃ : g₂ h g₃ h⁻¹ has the cycle type of C}`,

and the right side is a digit of the compiled count `ncensus_eq`.  The class of the triple
of `h` is fixed by `kappaCls` exactly when one of the 23 elements `h u g₂ ^ i`, where
`u g₂⁻¹ u⁻¹ = g₃`, inverts `g₂ h g₃ h⁻¹` (`kappa_tri_iff`); the compiled count applies
this test.

**Trust.**  The theorems of this file depend on the three compiled counts `census_eq`,
`cen_eq` and `ncensus_eq`.

[GM] The Golay code in the mod 2 cohomology of M23-curves, `paper/golay_m23.tex`.
-/
import M23.ClassReps
import M23.Classes23
import M23.Transitive

namespace Mathieu

open M23.Kit M23.Data M23.Native Nielsen Nielsen.Triple

/-! ### The five classes -/

/-- The representative with index `k`, as an element of `M₂₃`. -/
def Rep (k : Fin 5) : M23 := ⟨rep k, rep_mem (by omega)⟩

/-- The conjugacy classes 3A, 4A, 5A, 6A, 8A of `M₂₃`, for `k = 0, …, 4`. -/
def Cl (k : Fin 5) : ConjClasses M23 := ConjClasses.mk (Rep k)

/-- The cycle type of the class with index `k`. -/
def ctype (k : Fin 5) : Multiset ℕ := (repTypes.getD k [] : Multiset ℕ)

/-- **The five classes are determined by the cycle type.** -/
theorem mk_eq_Cl_iff (k : Fin 5) (a : M23) :
    ConjClasses.mk a = Cl k ↔ (a : P23).cycleType = ctype k := by
  constructor
  · intro h
    obtain ⟨u, -, e⟩ := (mk_eq_mk_iff (x := a) (y := Rep k)).mp h
    rw [ctype, ← cycleType_rep (k := k) (by omega),
      ← Equiv.Perm.cycleType_conj (σ := (a : P23)) (τ := u), e]
    rfl
  · intro h
    obtain ⟨u, hu, e⟩ := conj_rep_of_cycleType (k := k) (by omega) a.2 h
    exact ((mk_eq_mk_iff (x := Rep k) (y := a)).mpr ⟨u, hu, e⟩).symm

theorem ctype_lcm : ∀ k : Fin 5, ¬ (ctype k).lcm ∣ 253 := by decide +kernel

/-- An element with one of the five cycle types has order not dividing `253`. -/
theorem ctype_pow_ne (k : Fin 5) {x : P23} (hx : x.cycleType = ctype k) : x ^ 253 ≠ 1 := by
  intro h
  have hd := orderOf_dvd_of_pow_eq_one h
  rw [← Equiv.Perm.lcm_cycleType, hx] at hd
  exact ctype_lcm k hd

/-! ### The two elements of order 23 -/

theorem g₃_pow : g₃ ^ 23 = 1 := by by_codes

theorem g₃_ne_one : g₃ ≠ 1 := by
  intro h
  have := congrArg M23.Kit.code h
  simp only [codes] at this
  revert this
  decide +kernel

theorem G₂_pow : G₂ ^ 23 = 1 := Subtype.ext g₂_pow

theorem G₃_pow : G₃ ^ 23 = 1 := Subtype.ext g₃_pow

theorem orderOf_G₂ : orderOf G₂ = 23 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  exact orderOf_eq_prime G₂_pow fun h => g₂_ne_one (congrArg Subtype.val h)

theorem orderOf_G₃ : orderOf G₃ = 23 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  exact orderOf_eq_prime G₃_pow fun h => g₃_ne_one (congrArg Subtype.val h)

theorem commute_of_mem_zpowers {G : Type*} [Group G] {a z : G} (hz : z ∈ Subgroup.zpowers a) :
    z * a = a * z := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  exact ((Commute.refl a).zpow_left n).eq

/-- The centralizer of `g₂` in `M₂₃` is `⟨g₂⟩`. -/
theorem mem_zpowers_G₂ {z : M23} (h : z * G₂ = G₂ * z) : z ∈ Subgroup.zpowers G₂ := by
  obtain ⟨n, hn⟩ := commute_full_cycle (d := g₂) (dlog := dlog2)
    (by rw [code_g₂]; exact dlog2_ok) (congrArg Subtype.val h)
  have e : z = G₂ ^ n := Subtype.ext hn
  rw [e]
  exact Subgroup.npow_mem_zpowers _ _

/-- The centralizer of `g₃` in `M₂₃` is `⟨g₃⟩`. -/
theorem mem_zpowers_G₃ {w : M23} (h : w * G₃ = G₃ * w) : w ∈ Subgroup.zpowers G₃ := by
  have hc : Commute (w : P23) g₃ := congrArg Subtype.val h
  obtain ⟨n, hn⟩ := commute_full_cycle (d := g₃⁻¹) (dlog := dlog3inv)
    (by rw [code_g₃_inv]; exact dlog3inv_ok) hc.inv_right.eq
  have e : w = G₃⁻¹ ^ n := Subtype.ext hn
  rw [e, inv_pow]
  exact Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers _ _)

/-! ### The triples `((g₂ c)⁻¹, g₂, c)` -/

/-- The triple `((g₂ c)⁻¹, g₂, c)`. -/
def triC (c : M23) : Triple M23 := ⟨(G₂ * c)⁻¹, G₂, c⟩

/-- The conjugate `h g₃ h⁻¹`. -/
def cOf (h : M23) : M23 := h * G₃ * h⁻¹

/-- The triple of `h`: `((g₂ c)⁻¹, g₂, c)` with `c = h g₃ h⁻¹`. -/
def tri (h : M23) : Triple M23 := triC (cOf h)

theorem prod_triC (c : M23) : (triC c).prod = 1 := by
  show (G₂ * c)⁻¹ * G₂ * c = 1
  group

theorem conj_triC {z : M23} (hz : z * G₂ = G₂ * z) (c : M23) :
    conj z (triC c) = triC (z * c * z⁻¹) := by
  have e : z * G₂ * z⁻¹ = G₂ := by rw [hz]; group
  refine Triple.ext ?_ e rfl
  show z * (G₂ * c)⁻¹ * z⁻¹ = (G₂ * (z * c * z⁻¹))⁻¹
  conv_rhs => rw [← e]
  group

/-- The elements `h` for which `g₂ * h g₃ h⁻¹` has the cycle type of the class `k`. -/
def HC (k : Fin 5) : Set M23 := {h | ((G₂ * cOf h : M23) : P23).cycleType = ctype k}

/-- A triple `((g₂ c)⁻¹, g₂, c)` with `c` in 23B and `g₂ c` of the cycle type of the
class `k` is in the Nielsen class: it generates `M₂₃`. -/
theorem triC_mem_Ni {k : Fin 5} {c : M23} (hc : ConjClasses.mk c = C23B)
    (ht : ((G₂ * c : M23) : P23).cycleType = ctype k) : triC c ∈ Ni (Cl k) C23A C23B := by
  have ha : (((G₂ * c)⁻¹ : M23) : P23).cycleType = ctype k := by
    rw [← ht]
    exact Equiv.Perm.cycleType_inv _
  refine ⟨(mk_eq_Cl_iff k _).mpr ha, rfl, hc, prod_triC c, ?_⟩
  apply closure_eq_top_of
  show M23 ≤ Subgroup.closure {(((G₂ * c)⁻¹ : M23) : P23), g₂, (c : P23)}
  have hle : Subgroup.closure {(((G₂ * c)⁻¹ : M23) : P23), g₂, (c : P23)} ≤ M23 := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    exacts [((G₂ * c)⁻¹ : M23).2, g₂_mem, c.2]
  have hg : g₂ ∈ Subgroup.closure {(((G₂ * c)⁻¹ : M23) : P23), g₂, (c : P23)} :=
    Subgroup.subset_closure (by simp)
  have ha' : (((G₂ * c)⁻¹ : M23) : P23) ∈
      Subgroup.closure {(((G₂ * c)⁻¹ : M23) : P23), g₂, (c : P23)} :=
    Subgroup.subset_closure (by simp)
  refine (eq_M23_of_transitive hle (fun i => ?_) ha' (ctype_pow_ne k ha)).ge
  exact ⟨g₂ ^ dlog2.getD i 0, Subgroup.pow_mem _ hg _,
    isDlog_spec (d := g₂) (by rw [code_g₂]; exact dlog2_ok) i⟩

theorem tri_mem_Ni {k : Fin 5} {h : M23} (hh : h ∈ HC k) : tri h ∈ Ni (Cl k) C23A C23B :=
  triC_mem_Ni (Nielsen.mk_conj h G₃) hh

theorem mem_HC_of_tri {k : Fin 5} {h : M23} (ht : tri h ∈ Ni (Cl k) C23A C23B) : h ∈ HC k := by
  have h1 := (mk_eq_Cl_iff k _).mp ht.1
  show ((G₂ * cOf h : M23) : P23).cycleType = ctype k
  rw [← h1]
  exact (Equiv.Perm.cycleType_inv _).symm

/-- Every triple of the Nielsen class is conjugate to the triple of some `h`. -/
theorem exists_tri {k : Fin 5} {t : Triple M23} (ht : t ∈ Ni (Cl k) C23A C23B) :
    ∃ h ∈ HC k, cls (tri h) = cls t := by
  obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    (ht.2.1 : ConjClasses.mk t.b = ConjClasses.mk G₂))
  have ht' := conj_mem_Ni u ht
  obtain ⟨v, hv⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
    (ht'.2.2.1.symm : ConjClasses.mk G₃ = ConjClasses.mk (conj u t).c))
  have hb : (conj u t).b = G₂ := hu
  have hp : (conj u t).a * (conj u t).b * (conj u t).c = 1 := ht'.2.2.2.1
  have e : tri v = conj u t := by
    refine Triple.ext ?_ hb.symm hv
    show (G₂ * (v * G₃ * v⁻¹))⁻¹ = (conj u t).a
    rw [hv, ← hb]
    exact (eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hp)).symm
  refine ⟨v, mem_HC_of_tri (by rw [e]; exact ht'), ?_⟩
  rw [e, cls_conj]

/-- **The fibers have `529 = 23 · 23` elements.**  The elements `h` whose triple is
conjugate to the triple of `h₀` are the products `z h₀ w` with `z ∈ ⟨g₂⟩`, `w ∈ ⟨g₃⟩`,
and these products are distinct. -/
theorem tri_fiber {k : Fin 5} {h₀ : M23} (h0 : h₀ ∈ HC k) :
    {h : M23 | h ∈ HC k ∧ cls (tri h) = cls (tri h₀)}.ncard = 529 := by
  let ψ : Subgroup.zpowers G₂ × Subgroup.zpowers G₃ → M23 := fun p => p.1 * h₀ * p.2
  have hset : {h : M23 | h ∈ HC k ∧ cls (tri h) = cls (tri h₀)} = Set.range ψ := by
    ext h
    constructor
    · rintro ⟨-, e⟩
      obtain ⟨z, hz⟩ := cls_eq_iff.mp e
      have hb : z * G₂ * z⁻¹ = G₂ := congrArg Triple.b hz
      have hc : z * (h * G₃ * h⁻¹) * z⁻¹ = h₀ * G₃ * h₀⁻¹ := congrArg Triple.c hz
      have hz2 : z * G₂ = G₂ * z := by
        calc z * G₂ = z * G₂ * z⁻¹ * z := by group
          _ = G₂ * z := by rw [hb]
      have hw : h₀⁻¹ * z * h * G₃ = G₃ * (h₀⁻¹ * z * h) := by
        calc h₀⁻¹ * z * h * G₃
            = h₀⁻¹ * (z * (h * G₃ * h⁻¹) * z⁻¹) * h₀ * (h₀⁻¹ * z * h) := by group
          _ = G₃ * (h₀⁻¹ * z * h) := by rw [hc]; group
      refine ⟨(⟨z⁻¹, Subgroup.inv_mem _ (mem_zpowers_G₂ hz2)⟩,
        ⟨h₀⁻¹ * z * h, mem_zpowers_G₃ hw⟩), ?_⟩
      show z⁻¹ * h₀ * (h₀⁻¹ * z * h) = h
      group
    · rintro ⟨⟨⟨z, hz⟩, ⟨w, hw⟩⟩, rfl⟩
      have hz2 := commute_of_mem_zpowers hz
      have hw2 := commute_of_mem_zpowers hw
      have e : tri (z * h₀ * w) = conj z (tri h₀) := by
        rw [tri, tri, conj_triC hz2]
        congr 1
        show z * h₀ * w * G₃ * (z * h₀ * w)⁻¹ = z * (h₀ * G₃ * h₀⁻¹) * z⁻¹
        calc z * h₀ * w * G₃ * (z * h₀ * w)⁻¹
            = z * h₀ * (w * G₃) * w⁻¹ * h₀⁻¹ * z⁻¹ := by group
          _ = z * (h₀ * G₃ * h₀⁻¹) * z⁻¹ := by rw [hw2]; group
      show z * h₀ * w ∈ HC k ∧ cls (tri (z * h₀ * w)) = cls (tri h₀)
      refine ⟨mem_HC_of_tri ?_, ?_⟩
      · rw [e]
        exact conj_mem_Ni z (tri_mem_Ni h0)
      · rw [e, cls_conj]
  have hinj : Function.Injective ψ := by
    rintro ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ ⟨⟨z', hz'⟩, ⟨w', hw'⟩⟩ e
    have e' : z * h₀ * w = z' * h₀ * w' := e
    have hd : z'⁻¹ * z = 1 := by
      by_contra hne
      have hdz : z'⁻¹ * z ∈ Subgroup.zpowers G₂ :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ hz') hz
      have hG : G₂ ∈ Subgroup.zpowers (z'⁻¹ * z) := mem_zpowers_symm G₂_pow hdz hne
      have hv : w' * w⁻¹ ∈ Subgroup.zpowers G₃ :=
        Subgroup.mul_mem _ hw' (Subgroup.inv_mem _ hw)
      have hv2 := commute_of_mem_zpowers hv
      have hd' : z'⁻¹ * z = h₀ * (w' * w⁻¹) * h₀⁻¹ := by
        calc z'⁻¹ * z = z'⁻¹ * (z * h₀ * w) * w⁻¹ * h₀⁻¹ := by group
          _ = z'⁻¹ * (z' * h₀ * w') * w⁻¹ * h₀⁻¹ := by rw [e']
          _ = h₀ * (w' * w⁻¹) * h₀⁻¹ := by group
      have hdc : Commute (z'⁻¹ * z) (cOf h₀) := by
        show z'⁻¹ * z * (h₀ * G₃ * h₀⁻¹) = h₀ * G₃ * h₀⁻¹ * (z'⁻¹ * z)
        rw [hd']
        calc h₀ * (w' * w⁻¹) * h₀⁻¹ * (h₀ * G₃ * h₀⁻¹)
            = h₀ * (w' * w⁻¹ * G₃) * h₀⁻¹ := by group
          _ = h₀ * (G₃ * (w' * w⁻¹)) * h₀⁻¹ := by rw [hv2]
          _ = h₀ * G₃ * h₀⁻¹ * (h₀ * (w' * w⁻¹) * h₀⁻¹) := by group
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hG
      have hGc : Commute G₂ (cOf h₀) := by
        rw [← hm]
        exact hdc.zpow_left m
      have h23 : (G₂ * cOf h₀) ^ 23 = 1 := by
        rw [hGc.mul_pow, G₂_pow, cOf, conj_pow, G₃_pow]
        group
      have h253 : (G₂ * cOf h₀) ^ 253 = 1 := by
        rw [show 253 = 23 * 11 from rfl, pow_mul, h23, one_pow]
      exact ctype_pow_ne k h0 (congrArg Subtype.val h253)
    have hzz : z' = z := inv_mul_eq_one.mp hd
    subst hzz
    have hww : w = w' := mul_left_cancel e'
    subst hww
    rfl
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
    Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, orderOf_G₂, orderOf_G₃]

/-- `529 * |Ni^in(C, 23A, 23B)|` is the number of `h` with `g₂ h g₃ h⁻¹` of the cycle
type of `C`. -/
theorem ncard_HC_eq (k : Fin 5) : (HC k).ncard = 529 * (NiIn (Cl k) C23A C23B).ncard :=
  ncard_eq_mul_of_fibers (fun h : M23 => cls (tri h)) (HC k) (NiIn (Cl k) C23A C23B)
    (fun h hh => ⟨tri h, tri_mem_Ni hh, rfl⟩) 529 (by
      rintro y ⟨t, ht, rfl⟩
      obtain ⟨h₀, h0, e⟩ := exists_tri ht
      rw [← e]
      exact tri_fiber h0)

/-- The elements `h` whose triple has a real structure. -/
def HR (k : Fin 5) : Set M23 := {h | h ∈ HC k ∧ kappaCls (cls (tri h)) = cls (tri h)}

theorem ncard_HR_eq (k : Fin 5) :
    (HR k).ncard = 529 * {y ∈ NiIn (Cl k) C23A C23B | kappaCls y = y}.ncard :=
  ncard_eq_mul_of_fibers (fun h : M23 => cls (tri h)) (HR k)
    {y ∈ NiIn (Cl k) C23A C23B | kappaCls y = y}
    (fun h hh => ⟨⟨tri h, tri_mem_Ni hh.1, rfl⟩, hh.2⟩) 529 (by
      rintro y ⟨⟨t, ht, rfl⟩, hy⟩
      obtain ⟨h₀, h0, e⟩ := exists_tri ht
      rw [← e] at hy ⊢
      have hs : {a : M23 | a ∈ HR k ∧ cls (tri a) = cls (tri h₀)} =
          {h : M23 | h ∈ HC k ∧ cls (tri h) = cls (tri h₀)} := by
        ext h
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, by rw [h2]; exact hy⟩, h2⟩
      exact hs ▸ tri_fiber h0)

/-! ### The compiled count -/

/-- `g₂ * σ g₃ σ⁻¹`. -/
def pOf (σ : P23) : P23 := g₂ * (σ * (g₃ * σ⁻¹))

theorem coe_p (h : M23) : ((G₂ * cOf h : M23) : P23) = pOf h := by
  show g₂ * ((h : P23) * g₃ * (h : P23)⁻¹) = g₂ * ((h : P23) * (g₃ * (h : P23)⁻¹))
  rw [mul_assoc (h : P23)]

/-- The bucket of `σ` in the compiled count `ncensus_eq`. -/
def nb (σ : P23) : ℕ := nBucket (digs c2) (digs c3) (digs uCode) powsL targetsN (arr σ)

/-- The position of the profile of `g₂ σ g₃ σ⁻¹` in the list of the six cycle types. -/
def jOf (σ : P23) : ℕ := indexOf (profile (arr (pOf σ))) targetsN

/-- The compiled test for a real structure. -/
def realB (σ : P23) : Bool := realTest (arr (pOf σ)) (comp (arr σ) (digs uCode)) powsL

theorem targetsN_length : targetsN.length = 6 := rfl

theorem targetsN_nodup : targetsN.Nodup := by decide +kernel

theorem typesN_valid : ∀ k < 6, ∀ n ∈ typesN.getD k [], 2 ≤ n ∧ n ≤ 23 := by decide

theorem targetsN_getElem {k : ℕ} (hk : k < 6) :
    targetsN[k]'(by rw [targetsN_length]; exact hk) = profOf (typesN.getD k []) := by
  interval_cases k <;> rfl

theorem typesN_getD (k : Fin 5) : (typesN.getD k [] : Multiset ℕ) = ctype k := by
  fin_cases k <;> rfl

theorem nb_eq (σ : P23) :
    nb σ = bif Nat.blt (jOf σ) 6 then (bif realB σ then jOf σ + 6 + 1 else jOf σ) else 6 := by
  have e : comp (digs c2) (comp (arr σ) (comp (digs c3) (invA (arr σ)))) = arr (pOf σ) := by
    rw [invA_arr, ← code_g₂, ← code_g₃, digs_code, digs_code, comp_arr, comp_arr, comp_arr]
    rfl
  unfold nb nBucket
  rw [e]
  rfl

theorem jOf_le (σ : P23) : jOf σ ≤ 6 := indexOf_le _ targetsN

theorem nb_lt (σ : P23) : nb σ < 13 := by
  have hj := jOf_le σ
  rw [nb_eq]
  cases h1 : Nat.blt (jOf σ) 6
  · rw [Bool.cond_false]
    norm_num
  · have h6 : jOf σ < 6 := nat_blt_iff.mp h1
    rw [Bool.cond_true]
    cases realB σ
    · rw [Bool.cond_false]
      omega
    · rw [Bool.cond_true]
      omega

theorem nb_eq_iff (σ : P23) {k : ℕ} (hk : k < 6) :
    (nb σ = k ↔ jOf σ = k ∧ realB σ = false) ∧ (nb σ = k + 7 ↔ jOf σ = k ∧ realB σ = true) := by
  rw [nb_eq]
  cases h1 : Nat.blt (jOf σ) 6
  · have h6 : ¬ jOf σ < 6 := by
      rw [← nat_blt_iff, h1]
      exact Bool.false_ne_true
    rw [Bool.cond_false]
    exact ⟨⟨fun h => by omega, fun h => by have := h.1; omega⟩,
      ⟨fun h => by omega, fun h => by have := h.1; omega⟩⟩
  · have h6 : jOf σ < 6 := nat_blt_iff.mp h1
    rw [Bool.cond_true]
    cases realB σ
    · rw [Bool.cond_false]
      exact ⟨⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩,
        ⟨fun h => by omega, fun h => absurd h.2 Bool.false_ne_true⟩⟩
    · rw [Bool.cond_true]
      exact ⟨⟨fun h => by omega, fun h => absurd h.2.symm Bool.false_ne_true⟩,
        ⟨fun h => ⟨by omega, rfl⟩, fun h => by have := h.1; omega⟩⟩

theorem jOf_eq_iff (σ : P23) {k : ℕ} (hk : k < 6) :
    jOf σ = k ↔ (pOf σ).cycleType = (typesN.getD k [] : Multiset ℕ) := by
  rw [jOf, indexOf_eq_iff _ targetsN targetsN_nodup k (by rw [targetsN_length]; exact hk),
    cycleType_eq_iff (pOf σ) (typesN_valid k hk), targetsN_getElem hk]
  exact eq_comm

theorem nWeight_eq (x y u : Array ℕ) (pows : List (Array ℕ)) (T : List (List ℕ))
    (h : Array ℕ) : nWeight x y u pows T h = 2 ^ (32 * nBucket x y u pows T h) := by
  unfold nWeight
  rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, one_mul]

open Classical in
/-- The total weight over the elements of `M₂₃`. -/
theorem ncensus_sum :
    ∑ σ ∈ Finset.univ.filter (· ∈ M23), 2 ^ (32 * nb σ) = pack bucketsN := by
  rw [← ncensus_eq, nCensus, range_eq_arr, sumProds_chain _ chain valid_gens' chain_wf 1]
  refine Finset.sum_congr ?_ fun σ _ => ?_
  · ext σ
    simp [prodSet_chain]
  · rw [one_mul, nWeight_eq]
    rfl

theorem packN_digits :
    (List.range 13).all (fun k =>
      Nat.beq (pack bucketsN / 2 ^ (32 * k) % 2 ^ 32) (bucketsN.getD k 0)) = true := by
  decide +kernel

open Classical in
/-- The number of elements of `M₂₃` in each bucket. -/
theorem card_nb {k : ℕ} (hk : k < 13) :
    ((Finset.univ.filter (· ∈ M23)).filter fun σ => nb σ = k).card = bucketsN.getD k 0 := by
  rw [card_bucket _ nb 13 (fun σ _ => nb_lt σ) (by rw [card_M23_filter]; norm_num) hk,
    ncensus_sum]
  exact nat_beq_iff.mp (all_range packN_digits hk)

open Classical in
/-- The number of `σ ∈ M₂₃` with `g₂ σ g₃ σ⁻¹` of the cycle type of the class `k`. -/
theorem card_type (k : Fin 5) :
    ((Finset.univ.filter (· ∈ M23)).filter fun σ => (pOf σ).cycleType = ctype k).card =
      bucketsN.getD k 0 + bucketsN.getD (k + 7) 0 := by
  have hk6 : (k : ℕ) < 6 := by omega
  have hsplit : ((Finset.univ.filter (· ∈ M23)).filter fun σ => (pOf σ).cycleType = ctype k) =
      ((Finset.univ.filter (· ∈ M23)).filter fun σ => nb σ = k) ∪
      ((Finset.univ.filter (· ∈ M23)).filter fun σ => nb σ = k + 7) := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(nb_eq_iff σ hk6).1, (nb_eq_iff σ hk6).2, jOf_eq_iff σ hk6, typesN_getD]
    cases realB σ <;> simp
  rw [hsplit, Finset.card_union_of_disjoint, card_nb (by omega), card_nb (by omega)]
  rw [Finset.disjoint_filter]
  intro σ _ h1 h2
  omega

open Classical in
/-- The number of those that pass the test for a real structure. -/
theorem card_type_real (k : Fin 5) :
    ((Finset.univ.filter (· ∈ M23)).filter fun σ =>
      (pOf σ).cycleType = ctype k ∧ realB σ = true).card = bucketsN.getD (k + 7) 0 := by
  have hk6 : (k : ℕ) < 6 := by omega
  rw [← card_nb (k := k + 7) (by omega)]
  refine congrArg Finset.card (Finset.filter_congr fun σ _ => ?_)
  rw [(nb_eq_iff σ hk6).2, jOf_eq_iff σ hk6, typesN_getD]

open Classical in
/-- Sets of elements of `M₂₃` and filters of `Sym(23)`. -/
theorem ncard_subtype (P : P23 → Prop) [DecidablePred P] :
    {h : M23 | P (h : P23)}.ncard = ((Finset.univ.filter (· ∈ M23)).filter P).card := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, ← Set.ncard_coe_finset]
  congr 1
  ext σ
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hP, rfl⟩
    exact ⟨h.2, hP⟩
  · rintro ⟨hσ, hP⟩
    exact ⟨⟨σ, hσ⟩, hP, rfl⟩

theorem ncard_HC (k : Fin 5) : (HC k).ncard = bucketsN.getD k 0 + bucketsN.getD (k + 7) 0 := by
  classical
  refine Eq.trans ?_ (card_type k)
  refine Eq.trans ?_ (ncard_subtype fun σ => (pOf σ).cycleType = ctype k)
  refine congrArg Set.ncard (Set.ext fun h => ?_)
  show ((G₂ * cOf h : M23) : P23).cycleType = ctype k ↔ (pOf h).cycleType = ctype k
  rw [coe_p]

/-! ### The test for a real structure -/

/-- An element `u` of `M₂₃` with `u g₂⁻¹ u⁻¹ = g₃` and the code `uCode`. -/
theorem exists_U : ∃ U ∈ M23, code U = uCode ∧ U * g₂⁻¹ * U⁻¹ = g₃ := by
  obtain ⟨h, hh, hp, -⟩ := conj23_entry (show 21 < 22 by norm_num)
  rw [IsPairOf] at hp
  refine ⟨h, hh, ?_, ?_⟩
  · rw [uCode, hp]
  · have e22 : g₂⁻¹ = g₂ ^ 22 := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', g₂_pow]
    rw [e22]
    apply code_injective
    rw [← conjBy_code, code_pow, code_g₂, code_g₃, ← conj23_inv_check, hp]

theorem powsL_eq : powsL = ((List.range 23).map fun i => g₂ ^ i).map arr := by
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  show digs (powCode c2 i) = arr (g₂ ^ i)
  rw [← digs_code, code_pow, code_g₂]

/-- What the compiled test computes. -/
theorem realB_iff {σ U : P23} (hU : code U = uCode) :
    realB σ = true ↔ ∃ i < 23, pOf σ * (σ * U * g₂ ^ i) * pOf σ = σ * U * g₂ ^ i := by
  unfold realB
  rw [← hU, digs_code, comp_arr, powsL_eq, realTest_arr]
  constructor
  · rintro ⟨P, hP, e⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hP
    exact ⟨i, List.mem_range.mp hi, e⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨g₂ ^ i, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, e⟩

/-- The elements `τ` with `τ p τ⁻¹ = p⁻¹` and `τ g₂⁻¹ τ⁻¹ = h g₃ h⁻¹` are among the
`23` elements `h u g₂ ^ i`. -/
theorem real_iff {U : P23} (hU : U ∈ M23) (hconj : U * g₂⁻¹ * U⁻¹ = g₃) {h : P23}
    (hh : h ∈ M23) :
    (∃ τ ∈ M23, τ * pOf h * τ⁻¹ = (pOf h)⁻¹ ∧ τ * g₂⁻¹ * τ⁻¹ = h * g₃ * h⁻¹) ↔
      ∃ i < 23, pOf h * (h * U * g₂ ^ i) * pOf h = h * U * g₂ ^ i := by
  constructor
  · rintro ⟨τ, -, e1, e3⟩
    have hw : (h * U)⁻¹ * τ * g₂⁻¹ = g₂⁻¹ * ((h * U)⁻¹ * τ) := by
      calc (h * U)⁻¹ * τ * g₂⁻¹
          = U⁻¹ * (h⁻¹ * (τ * g₂⁻¹ * τ⁻¹) * h) * U * ((h * U)⁻¹ * τ) := by group
        _ = g₂⁻¹ * ((h * U)⁻¹ * τ) := by rw [e3, ← hconj]; group
    have hw2 : (h * U)⁻¹ * τ * g₂ = g₂ * ((h * U)⁻¹ * τ) :=
      (Commute.inv_right_iff.mp (show Commute ((h * U)⁻¹ * τ) g₂⁻¹ from hw)).eq
    obtain ⟨n, hn⟩ := commute_full_cycle (d := g₂) (dlog := dlog2)
      (by rw [code_g₂]; exact dlog2_ok) hw2
    refine ⟨n % 23, Nat.mod_lt _ (by norm_num), ?_⟩
    have hτ : h * U * g₂ ^ (n % 23) = τ := by
      rw [← g₂_pow_mod, ← hn]
      group
    rw [hτ]
    calc pOf h * τ * pOf h = pOf h * (τ * pOf h * τ⁻¹) * τ := by group
      _ = τ := by rw [e1]; group
  · rintro ⟨i, -, e⟩
    refine ⟨h * U * g₂ ^ i, M23.mul_mem (M23.mul_mem hh hU) (M23.pow_mem g₂_mem i), ?_, ?_⟩
    · calc h * U * g₂ ^ i * pOf h * (h * U * g₂ ^ i)⁻¹
          = (pOf h)⁻¹ * (pOf h * (h * U * g₂ ^ i) * pOf h) * (h * U * g₂ ^ i)⁻¹ := by group
        _ = (pOf h)⁻¹ := by rw [e]; group
    · have hc : g₂ ^ i * g₂⁻¹ * (g₂ ^ i)⁻¹ = g₂⁻¹ := by
        have : Commute (g₂ ^ i) g₂⁻¹ := ((Commute.refl g₂).inv_right).pow_left i
        rw [this.eq]
        group
      calc h * U * g₂ ^ i * g₂⁻¹ * (h * U * g₂ ^ i)⁻¹
          = h * (U * (g₂ ^ i * g₂⁻¹ * (g₂ ^ i)⁻¹) * U⁻¹) * h⁻¹ := by
            simp only [mul_inv_rev, mul_assoc]
        _ = h * g₃ * h⁻¹ := by rw [hc, hconj]

/-- **The test for a real structure.**  The class of the triple of `h` is fixed by
`kappaCls` exactly when the compiled test holds. -/
theorem kappa_tri_iff (h : M23) :
    kappaCls (cls (tri h)) = cls (tri h) ↔ realB (h : P23) = true := by
  obtain ⟨U, hU, hcode, hconj⟩ := exists_U
  rw [realB_iff hcode, ← real_iff hU hconj h.2, kappaCls_cls, cls_eq_iff]
  constructor
  · rintro ⟨τ, hτ⟩
    have ha : τ * (G₂ * cOf h) * τ⁻¹ = (G₂ * cOf h)⁻¹ := by
      have := congrArg Triple.a hτ
      simpa [conj, kappa, tri, triC] using this
    have hc : τ * G₂⁻¹ * τ⁻¹ = cOf h := congrArg Triple.c hτ
    refine ⟨τ, τ.2, ?_, congrArg Subtype.val hc⟩
    rw [← coe_p]
    exact congrArg Subtype.val ha
  · rintro ⟨τ, hτ, e1, e3⟩
    have hp : pOf h = g₂ * ((h : P23) * g₃ * (h : P23)⁻¹) := (coe_p h).symm
    rw [hp] at e1
    refine ⟨⟨τ, hτ⟩, Triple.ext ?_ ?_ ?_⟩
    · apply Subtype.ext
      show τ * (g₂ * ((h : P23) * g₃ * (h : P23)⁻¹))⁻¹⁻¹ * τ⁻¹ =
        (g₂ * ((h : P23) * g₃ * (h : P23)⁻¹))⁻¹
      rw [inv_inv]
      exact e1
    · apply Subtype.ext
      show τ * ((h : P23) * g₃ * (h : P23)⁻¹)⁻¹ * τ⁻¹ = g₂
      calc τ * ((h : P23) * g₃ * (h : P23)⁻¹)⁻¹ * τ⁻¹
          = (τ * (g₂ * ((h : P23) * g₃ * (h : P23)⁻¹)) * τ⁻¹)⁻¹ * (τ * g₂⁻¹ * τ⁻¹)⁻¹ := by
            group
        _ = g₂ := by rw [e1, e3]; group
    · exact Subtype.ext e3

theorem ncard_HR (k : Fin 5) : (HR k).ncard = bucketsN.getD (k + 7) 0 := by
  classical
  refine Eq.trans ?_ (card_type_real k)
  refine Eq.trans ?_
    (ncard_subtype fun σ => (pOf σ).cycleType = ctype k ∧ realB σ = true)
  refine congrArg Set.ncard (Set.ext fun h => ?_)
  show (((G₂ * cOf h : M23) : P23).cycleType = ctype k ∧
    kappaCls (cls (tri h)) = cls (tri h)) ↔
      ((pOf h).cycleType = ctype k ∧ realB (h : P23) = true)
  rw [coe_p, kappa_tri_iff]

/-! ### The theorems -/

/-- The sizes of the five inner Nielsen classes. -/
def sizesF : List ℕ := [134, 660, 1422, 1632, 2272]

/-- The numbers of classes fixed by complex conjugation. -/
def realsF : List ℕ := [16, 42, 32, 72, 0]

theorem countsF_check :
    ∀ k : Fin 5, bucketsN.getD k 0 + bucketsN.getD (k + 7) 0 = 529 * sizesF.getD k 0 ∧
      bucketsN.getD (k + 7) 0 = 529 * realsF.getD k 0 := by
  decide

/-- **[GM, Theorem E (iv)]**, general form: the size of `Ni^in(C, 23A, 23B)`. -/
theorem ncard_classVector (k : Fin 5) :
    (NiIn (Cl k) C23A C23B).ncard = sizesF.getD k 0 := by
  have h := ncard_HC_eq k
  rw [ncard_HC, (countsF_check k).1] at h
  exact (Nat.eq_of_mul_eq_mul_left (by norm_num) h).symm

/-- **[GM, Proposition 7.4]**, general form: the number of classes of `Ni^in(C, 23A, 23B)`
fixed by complex conjugation. -/
theorem ncard_real_classVector (k : Fin 5) :
    {y ∈ NiIn (Cl k) C23A C23B | kappaCls y = y}.ncard = realsF.getD k 0 := by
  have h := ncard_HR_eq k
  rw [ncard_HR, (countsF_check k).2] at h
  exact (Nat.eq_of_mul_eq_mul_left (by norm_num) h).symm

/-- The class 3A: the elements of cycle type `3⁶ 1⁵`. -/
abbrev C3A : ConjClasses M23 := Cl 0

/-- The class 4A: the elements of cycle type `4⁴ 2² 1³`. -/
abbrev C4A : ConjClasses M23 := Cl 1

/-- The class 5A: the elements of cycle type `5⁴ 1³`. -/
abbrev C5A : ConjClasses M23 := Cl 2

/-- The class 6A: the elements of cycle type `6² 3² 2² 1`. -/
abbrev C6A : ConjClasses M23 := Cl 3

/-- The class 8A: the elements of cycle type `8² 4 2 1`. -/
abbrev C8A : ConjClasses M23 := Cl 4

/-- **[GM, Theorem E (iv)].**  The inner Nielsen classes `Ni^in(C, 23A, 23B)` for
`C` = 3A, 4A, 5A, 6A, 8A have `134, 660, 1422, 1632, 2272` elements. -/
theorem ncard_classVectors :
    (NiIn C3A C23A C23B).ncard = 134 ∧ (NiIn C4A C23A C23B).ncard = 660 ∧
      (NiIn C5A C23A C23B).ncard = 1422 ∧ (NiIn C6A C23A C23B).ncard = 1632 ∧
      (NiIn C8A C23A C23B).ncard = 2272 :=
  ⟨ncard_classVector 0, ncard_classVector 1, ncard_classVector 2, ncard_classVector 3,
    ncard_classVector 4⟩

/-- **[GM, Proposition 7.4].**  Of these classes `16, 42, 32, 72, 0` are fixed by complex
conjugation. -/
theorem ncard_real_classVectors :
    {y ∈ NiIn C3A C23A C23B | kappaCls y = y}.ncard = 16 ∧
      {y ∈ NiIn C4A C23A C23B | kappaCls y = y}.ncard = 42 ∧
      {y ∈ NiIn C5A C23A C23B | kappaCls y = y}.ncard = 32 ∧
      {y ∈ NiIn C6A C23A C23B | kappaCls y = y}.ncard = 72 ∧
      {y ∈ NiIn C8A C23A C23B | kappaCls y = y}.ncard = 0 :=
  ⟨ncard_real_classVector 0, ncard_real_classVector 1, ncard_real_classVector 2,
    ncard_real_classVector 3, ncard_real_classVector 4⟩

end Mathieu
