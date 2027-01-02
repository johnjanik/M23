import M23.Wewers.IntegralMatchPair
import M23.Wewers.InfinityCompletion

/-! Powers of the node ideal amount to the two simultaneous congruences
on the axes. In particular the full series pullback is complete. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Marking.Node
open PowerSeries

theorem pair_power {A S : Type} [CommRing A] [CommRing S] (L R : A →+* S)
    (ht : ∀ {a b}, L a = L b → R a = R b → a = b)
    (hs : ∀ s, ∃ a, L a = s ∧ R a = s) (x y : A) (t : S)
    (lx : L x = t) (ly : L y = 0) (rx : R x = 0) (ry : R y = t)
    (I : Ideal A) (hi : ∀ a, a ∈ I ↔ t ∣ L a ∧ t ∣ R a) (a : A) (n : ℕ) :
    a ∈ I^n ↔ t^n ∣ L a ∧ t^n ∣ R a := by
  have proj (f : A →+* S) (hf : ∀ b ∈ I, t ∣ f b) (ha : a ∈ I^n) : t^n ∣ f a := by
    have h : I.map f ≤ Ideal.span {t} := Ideal.map_le_iff_le_comap.mpr
      fun b hb => Ideal.mem_span_singleton.mpr (hf b hb)
    have hh := Ideal.mem_map_of_mem f ha
    rw [Ideal.map_pow] at hh
    have h' : (I.map f)^n ≤ (Ideal.span {t})^n := pow_le_pow_left' h _
    rw [Ideal.span_singleton_pow] at h'
    exact Ideal.mem_span_singleton.mp (h' hh)
  constructor
  · exact fun ha => ⟨proj L (fun b h => ((hi b).mp h).1) ha,
      proj R (fun b h => ((hi b).mp h).2) ha⟩
  rintro ⟨⟨b,hb⟩,⟨c,hc⟩⟩
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨u,hu,_⟩ := hs b
  obtain ⟨v,_,hv⟩ := hs c
  have h : a = x^n*u + y^n*v := by
    apply ht
    · rw [map_add,map_mul,map_pow,map_mul,map_pow,lx,ly,zero_pow hn,zero_mul,add_zero,hu,hb]
    · rw [map_add,map_mul,map_pow,map_mul,map_pow,rx,ry,zero_pow hn,zero_mul,zero_add,hv,hc]
  have hx : x ∈ I := (hi x).mpr (by simp [lx,rx])
  have hy : y ∈ I := (hi y).mpr (by simp [ly,ry])
  rw [h]
  exact (I^n).add_mem ((I^n).mul_mem_right u (Ideal.pow_mem_pow hx n))
    ((I^n).mul_mem_right v (Ideal.pow_mem_pow hy n))

variable {k : Type} [Field k]
local notation "S" => PowerSeries k

def origin (k : Type) [Field k] : Ideal (Node k) := RingHom.ker (constantCoeff.comp left)

theorem origin_power (a : Node k) (n : ℕ) :
    a ∈ origin k ^ n ↔ X^n ∣ left a ∧ X^n ∣ right a := by
  refine pair_power (A := Node k) (left (k := k)) right (fun hl hr => ext hl hr) (fun s => ⟨diag s,rfl,rfl⟩)
    u v X rfl rfl rfl rfl _ ?_ a n
  intro b
  rw [origin,RingHom.mem_ker,RingHom.comp_apply,X_dvd_iff,X_dvd_iff,residue,and_self]

abbrev seriesIdeal (K : Type) [Field K] := (Ideal.span {X} : Ideal (PowerSeries K))

private theorem congr_iff (a b : Node k) (n : ℕ) :
    a ≡ b [SMOD (origin k ^ n • ⊤ : Ideal (Node k))] ↔
      left a ≡ left b [SMOD ((seriesIdeal k) ^ n • ⊤ : Ideal S)] ∧
      right a ≡ right b [SMOD ((seriesIdeal k) ^ n • ⊤ : Ideal S)] := by
  simp only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,seriesIdeal,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton,origin_power,map_sub]

theorem complete : IsAdicComplete (origin k) (Node k) where
  haus' x h := by
    apply ext
    · exact (IsHausdorff.eq_iff_smodEq (I := (seriesIdeal k))).mpr fun n => ((congr_iff _ _ _).mp (h n)).1
    · exact (IsHausdorff.eq_iff_smodEq (I := (seriesIdeal k))).mpr fun n => ((congr_iff _ _ _).mp (h n)).2
  prec' x h := by
    obtain ⟨a,ha⟩ := IsPrecomplete.prec' (I := (seriesIdeal k)) (fun n => left (x n))
      (fun le => ((congr_iff _ _ _).mp (h le)).1)
    obtain ⟨b,hb⟩ := IsPrecomplete.prec' (I := (seriesIdeal k)) (fun n => right (x n))
      (fun le => ((congr_iff _ _ _).mp (h le)).2)
    have m := ha 1
    have n := hb 1
    simp only [SModEq.sub_mem,smul_eq_mul,Ideal.mul_top,pow_one,seriesIdeal,Ideal.mem_span_singleton,
      X_dvd_iff,map_sub,sub_eq_zero] at m n
    exact ⟨⟨(a,b),m.symm.trans ((residue _).trans n)⟩,fun i =>
      (congr_iff _ _ _).mpr ⟨ha i,hb i⟩⟩

end Mathieu.LocalTails.Marking.Node
