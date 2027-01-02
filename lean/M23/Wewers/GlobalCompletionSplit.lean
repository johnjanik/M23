import M23.Wewers.GlobalCompletionSplitClosure

/-! The eleven completed wild disks over each quotient mark. The
base change uses the full normalization over R[t] and is evaluated
on every integral function in the given eleven field embeddings. -/
set_option autoImplicit false
noncomputable section
namespace Mathieu.LocalTails.Central.Branch
open Polynomial TensorProduct Global IsLocalRing
private theorem forget_comparison {A B S T E : Type} [CommRing A] [Field B] [CommRing S]
    [CommRing T] [IsDomain T] [Field E] [Algebra B E] {α : A →+* B} {t : A →+* S}
    {f : S →+* T} {ι : E →+* FractionRing T} (h : Compared α t f ι) :
    let := t.toAlgebra
    let := ((algebraMap B E).comp α).toAlgebra
    let D := integralClosure A E
    ∃ q : S ⊗[A] D ≃+* T, ∀ a z, algebraMap T (FractionRing T) (q (a ⊗ₜ[A] z)) =
      algebraMap T (FractionRing T) (f a) * ι z.val := by
  let := t.toAlgebra
  let := f.toAlgebra
  let := ((algebraMap B E).comp α).toAlgebra
  obtain ⟨p,hp⟩ := h
  exact ⟨p.toRingEquiv,hp⟩

variable {R : Type} [CommRing R]

theorem expand_span (p : R[X]) :
    ∃ c : Fin 11 → R[X], ∑ i, expand R 11 (c i) * X^i.val = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨a,rfl⟩ := hp
      obtain ⟨b,rfl⟩ := hq
      exact ⟨a+b,by simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]⟩
  | monomial n r =>
      let k : Fin 11 := ⟨n%11,Nat.mod_lt _ (by decide)⟩
      refine ⟨fun i => if i = k then C r * X^(n/11) else 0,?_⟩
      rw [Finset.sum_eq_single k]
      · simp only [ite_true]
        rw [map_mul,expand_C,map_pow,expand_X,← pow_mul,mul_assoc,← pow_add,
          show 11*(n/11)+k.val = n from Nat.div_add_mod n 11,C_mul_X_pow_eq_monomial]
      · intro l _ h
        simp only [ite_eq_right h,map_zero,zero_mul]
      · exact fun h => (h (Finset.mem_univ _)).elim

variable [IsDomain R]
local notation "K" => FractionRing R
local notation "B" => RatFunc (FractionRing R)
local notation "Q" => (quotientBase (FractionRing R))
local notation "S" => PowerSeries R
local notation "L" => FractionRing (PowerSeries R)
local notation "j₀" => algebraMap (PowerSeries R) (FractionRing (PowerSeries R))

open PowerSeries in
def Simultaneous {E : Type} [Field E] [Algebra B E]
    (η ζ : R) (j : Position) (s : Bool)
    (f : Fin 11 → S →+* S) (ι : Fin 11 → E →+* L) : Prop :=
  let d := scale ζ j s ^ 11
  let w := point η ζ j s
  let := (translation d).toAlgebra
  let := ((algebraMap Q E).comp (base R)).toAlgebra
  let D := integralClosure (Polynomial R) E
  ∃ (e : Fin 11 → S ≃+* S) (q : S ⊗[Polynomial R] D ≃+* (Fin 11 → S)),
    (∀ i r, e i (PowerSeries.C r) = PowerSeries.C r) ∧
    (∀ i, e i PowerSeries.X = (PowerSeries.X + PowerSeries.C (w i))^11 - PowerSeries.C d) ∧
    (∀ i, constantCoeff ((e i).symm (PowerSeries.X + PowerSeries.C (w i))) = w i) ∧
    (∀ i p, e i (translation d p) = translation (w i) (expand R 11 p)) ∧
    ∀ a z i, j₀ (q (a ⊗ₜ[Polynomial R] z) i) = j₀ (f i (e i a)) * ι i z.val

variable [IsLocalRing R] [CharP (ResidueField R) 23] {η ζ : R}

set_option maxHeartbeats 500000 in
theorem split_sections {E : Type} [Field E] [Algebra B E]
    (hη : IsPrimitiveRoot η 11) (hζ : IsPrimitiveRoot ζ 12)
    (j : Position) (s : Bool) (f : Fin 11 → S →+* S) (ι : Fin 11 → E →+* L)
    (h : ∀ i, Compared (generic R) (translation (point η ζ j s i)) (f i) (ι i)) :
    Simultaneous η ζ j s f ι := by
  let d := scale ζ j s ^ 11
  let w := point η ζ j s
  have all (i) : ∃ e : S ≃+* S, (∀ r, e (PowerSeries.C r) = PowerSeries.C r) ∧
      e PowerSeries.X = (PowerSeries.X + PowerSeries.C (w i))^11 - PowerSeries.C d ∧
      PowerSeries.constantCoeff (e.symm (PowerSeries.X + PowerSeries.C (w i))) = w i ∧
      ∀ p, e (translation d p) = translation (w i) (expand R 11 p) :=
    completed_parameter hη hζ j s i
  choose e hc hx hb he using all
  have sep (i l : Fin 11) (hne : i ≠ l) : IsUnit ((e i).symm (translation (w i) X) -
      (e l).symm (translation (w l) X)) := by
    have ht (k) : translation (w k) X = PowerSeries.X + PowerSeries.C (w k) := eval₂_X _ _
    rw [PowerSeries.isUnit_iff_constantCoeff,map_sub,ht,ht,hb,hb]
    exact separate hη hζ j (s := (s,i)) (t := (s,l)) (fun e => hne (congrArg Prod.snd e))
  have hg : ((algebraMap B E).comp (generic R)).comp (expand R 11).toRingHom =
      (algebraMap Q E).comp (base R) := by
    rw [IsScalarTower.algebraMap_eq Q B E,RingHom.comp_assoc,RingHom.comp_assoc,base_factor]
  obtain ⟨q,hq⟩ := split_closure (expand R 11).toRingHom (translation d)
    ((algebraMap B E).comp (generic R)) ((algebraMap Q E).comp (base R)) hg
    (closure_eq (R := R) E) X expand_span (fun i => translation (w i)) e he sep
    (j₀) f ι (fun i => forget_comparison (h i))
  exact ⟨e,q,hc,hx,hb,he,hq⟩

end Mathieu.LocalTails.Central.Branch
