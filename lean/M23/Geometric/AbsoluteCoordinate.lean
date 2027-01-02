import M23.Geometric.TraceCoordinate

/-!
The absolute coordinate in the reconstructed model. For a fixed choice of
s = √(−23), exactly one of the two reciprocal roots has the specified
orientation. Changing s inverts that root.
-/
set_option autoImplicit false
noncomputable section
namespace M23Audit.Hurwitz.Trace

def h {R : Type*} [CommRing R] (a : R) :=
  a^12 - 6*a^11 + 20*a^10 - 32*a^9 + 44*a^8 - 22*a^7 + 6*a^6
    - 22*a^5 + 44*a^4 - 32*a^3 + 20*a^2 - 6*a + 1

def w {R : Type*} [CommRing R] (x : R) := 4-9*x-x^2+2*x^3

variable {K : Type*} [Field K] [CharZero K]

def absolute (x s : K) := (coord x - s*w x/23)/2

omit [CharZero K] in
theorem reciprocal {a : K} (ha : a ≠ 0) : h a = a^6 * g (a+a⁻¹) := by
  unfold h g
  field_simp
  ring

omit [CharZero K] in
theorem relation {x : K} (hx : f x = 0) : w x ^ 2 = -23 * (coord x ^ 2 - 4) := by
  unfold f at hx
  unfold w coord
  linear_combination 4*hx

theorem absolute_mul {x s : K} (hx : f x = 0) (hs : s^2 = -23) :
    absolute x s * absolute x (-s) = 1 := by
  unfold absolute
  linear_combination -(w x)^2 / 2116 * hs + (1/92)*relation hx

theorem absolute_inv {x s : K} (hx : f x = 0) (hs : s^2 = -23) :
    (absolute x s)⁻¹ = absolute x (-s) :=
  inv_eq_of_mul_eq_one_right (absolute_mul hx hs)

theorem absolute_trace {x s : K} (hx : f x = 0) (hs : s^2 = -23) :
    absolute x s + (absolute x s)⁻¹ = coord x := by
  rw [absolute_inv hx hs]
  unfold absolute
  ring

theorem absolute_root {x s : K} (hx : f x = 0) (hs : s^2 = -23) :
    h (absolute x s) = 0 := by
  have a : absolute x s ≠ 0 := left_ne_zero_of_mul_eq_one (absolute_mul hx hs)
  rw [reciprocal a,absolute_trace hx hs,maps hx,mul_zero]

private theorem diff_ne {x a : K} (hx : f x = 0) (ha : a ≠ 0)
    (ht : a+a⁻¹ = coord x) : a-a⁻¹ ≠ 0 := by
  intro e
  apply den_ne (by norm_num : (2:K) ≠ 0) (maps hx)
  rw [den,← ht]
  have h' : a*a⁻¹ = 1 := mul_inv_cancel₀ ha
  linear_combination 2*(a-a⁻¹)*e + 8*h'

private theorem recover {x a : K} (hx : f x = 0) (ha : a ≠ 0)
    (ht : a+a⁻¹ = coord x) :
    (w x / (a-a⁻¹))^2 = -23 ∧ absolute x (w x / (a-a⁻¹)) = a := by
  have d := diff_ne hx ha ht
  have m : w x ^ 2 = -23*(a-a⁻¹)^2 := by
    rw [relation hx,← ht]
    linear_combination -92*(mul_inv_cancel₀ ha)
  constructor
  · rw [div_pow,m,mul_div_cancel_right₀ _ (pow_ne_zero _ d)]
  · unfold absolute
    rw [← ht]
    rw [div_mul_eq_mul_div, ← sq, m, mul_div_assoc, sq, mul_div_cancel_right₀ _ d]
    ring

abbrev Pair (K : Type*) [Field K] :=
  {x : K // f x = 0} × {s : K // s^2 = -23}

def absoluteMap (p : Pair K) : {a : K // h a = 0} :=
  ⟨absolute p.1 p.2,absolute_root p.1.property p.2.property⟩

theorem bijective : Function.Bijective (absoluteMap (K:=K)) := by
  have two : (2:K) ≠ 0 := by norm_num
  constructor
  · rintro ⟨⟨x,hx⟩,⟨s,hs⟩⟩ ⟨⟨y,hy⟩,⟨t,ht⟩⟩ e
    have eq : absolute x s = absolute y t := congrArg Subtype.val e
    have xy : x = y := by
      have c : coord x = coord y := by
        rw [← absolute_trace hx hs,eq,absolute_trace hy ht]
      exact congrArg Subtype.val ((rootEquiv two).injective
        (show rootEquiv two ⟨x,hx⟩ = rootEquiv two ⟨y,hy⟩ from Subtype.ext c))
    subst y
    have ne : w x ≠ 0 := by
      have a : absolute x s ≠ 0 := left_ne_zero_of_mul_eq_one (absolute_mul hx hs)
      have d := diff_ne hx a (absolute_trace hx hs)
      intro ez
      apply d
      rw [absolute_inv hx hs]
      simp [absolute,ez]
    refine Prod.ext rfl (Subtype.ext ?_)
    change s = t
    apply mul_right_cancel₀ ne
    unfold absolute at eq
    linear_combination -46*eq
  · rintro ⟨a,ha⟩
    have hn : a ≠ 0 := by rintro rfl; norm_num [h] at ha
    have hg : g (a+a⁻¹) = 0 :=
      (mul_eq_zero.mp ((reciprocal hn).symm.trans ha)).resolve_left (pow_ne_zero _ hn)
    let x := (rootEquiv two).symm ⟨a+a⁻¹,hg⟩
    have ht : a+a⁻¹ = coord x.val :=
      congrArg Subtype.val ((rootEquiv two).apply_symm_apply ⟨a+a⁻¹,hg⟩).symm
    obtain ⟨hs,e⟩ := recover x.property hn ht
    exact ⟨⟨x,⟨_,hs⟩⟩,Subtype.ext e⟩

def absoluteEquiv : Pair K ≃ {a : K // h a = 0} := Equiv.ofBijective absoluteMap bijective

theorem absolute_action [Algebra ℚ K] (σ : K ≃ₐ[ℚ] K) (x s : K) :
    σ (absolute x s) = absolute (σ x) (σ s) := by
  simp only [absolute,w,coord,map_div₀,map_sub,map_add,map_mul,map_pow,map_ofNat]

end M23Audit.Hurwitz.Trace
