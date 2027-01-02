import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Algebra.ZMod

/-!
A finite certificate on reduced canonical forms. Coefficients are written as
a + 23*b for a + b*y. The lists give the four homogeneous variable indices
with repetitions for powers. Source data and reduction are checked separately
by check_models.py. This checks singular points and the ratios of sections.
-/
set_option autoImplicit false
namespace M23Audit.Pointed

abbrev Form := List (ℕ × List (Fin 4))
structure Chart where
  quad : Form
  cubic : Form
  num : Form
  den : Form
  point : Fin 4 → ℕ
  scale : ℕ
  ratio : ℕ
  inverse : ℕ

variable {R S : Type*} [CommRing R] [CommRing S]

def unpack (y : R) (n : ℕ) : R := ↑(n % 23) + ↑(n / 23)*y

def mon (p : Fin 4 → R) : List (Fin 4) → R
  | [] => 1
  | j::js => p j * mon p js

/-- Formal partial derivative of the monomial at the given point. -/
def grad (p : Fin 4 → R) (i : Fin 4) : List (Fin 4) → R
  | [] => 0
  | j::js => (if i = j then mon p js else 0) + p j * grad p i js

def evaluate (y : R) (v : List (Fin 4) → R) : Form → R
  | [] => 0
  | (a,l)::f => unpack y a * v l + evaluate y v f

def pt (y : R) (c : Chart) (i : Fin 4) := unpack y (c.point i)

def value (y : R) (c : Chart) := evaluate y (mon (pt y c))
def partialAt (y : R) (c : Chart) (i : Fin 4) := evaluate y (grad (pt y c) i)

def Checked (y : R) (c : Chart) (u : R) : Prop :=
  pt y c 0 = 1 ∧ value y c c.quad = 0 ∧ value y c c.cubic = 0 ∧
  (∀ i, partialAt y c i c.cubic = unpack y c.ratio * partialAt y c i c.quad) ∧
  unpack y c.inverse * (c.scale * value y c c.den) = 1 ∧
  u^23 * (c.scale * value y c c.den) = value y c c.num

theorem unpack_map (φ : R →+* S) (y : R) (n : ℕ) :
    unpack (φ y) n = φ (unpack y n) := by simp [unpack]

theorem val_map (φ : R →+* S) (y : R) (p : List (Fin 4) → R) (q : List (Fin 4) → S)
    (h : ∀ v, q v = φ (p v)) (f : Form) :
    evaluate (φ y) q f = φ (evaluate y p f) := by
  induction f with
  | nil => simp [evaluate]
  | cons a f ih =>
    rcases a with ⟨a,l⟩
    rw [evaluate, evaluate, unpack_map, h, ih, map_add, map_mul]

theorem checked_map (φ : R →+* S) (y : R) (c : Chart) (u : R)
    (h : Checked y c u) : Checked (φ y) c (φ u) := by
  have p (i) : pt (φ y) c i = φ (pt y c i) := unpack_map φ y (c.point i)
  have m (l) : mon (pt (φ y) c) l = φ (mon (pt y c) l) := by
    induction l with
    | nil => exact (map_one φ).symm
    | cons i t ih => rw [mon, mon, p, ih, map_mul]
  have g (i l) : grad (pt (φ y) c) i l = φ (grad (pt y c) i l) := by
    induction l with
    | nil => exact (map_zero φ).symm
    | cons j t ih => simp only [grad, m, p, ih, map_add, map_mul, apply_ite φ, map_zero]
  have v (f) : value (φ y) c f = φ (value y c f) := val_map φ y _ _ m f
  have d (i f) : partialAt (φ y) c i f = φ (partialAt y c i f) := val_map φ y _ _ (g i) f
  obtain ⟨p0,hq,hc,hd,hi,hv⟩ := h
  refine ⟨by rw [p,p0,map_one],by rw [v,hq,map_zero],by rw [v,hc,map_zero],?_,?_,?_⟩
  · intro i
    rw [d, d, hd, map_mul, unpack_map]
  · rw [v, unpack_map, ← map_natCast φ, ← map_mul, ← map_mul, hi, map_one]
  · rw [v, v, ← map_natCast φ, ← map_mul, ← map_pow, ← map_mul, hv]

abbrev Q (m : ZMod 23) := QuadraticAlgebra (ZMod 23) m 0
def w (m : ZMod 23) : Q m := ⟨0,1⟩

variable {k : Type*} [Field k] [CharP k 23]

theorem descend (m : ℕ) (c : Chart) (u : Q m)
    (hc : Checked (w m) c u) (y : k) (hy : y^2 = (m : k)) :
    ∃ φ : Q m →+* k, φ (w m) = y ∧ Checked y c (φ u) := by
  let := ZMod.algebra k 23
  have hs : y * y = (m : ZMod 23) • (1:k) + (0 : ZMod 23) • y := by
    rw [← pow_two, hy, zero_smul, add_zero, Algebra.smul_def, mul_one, map_natCast]
  let φ := (QuadraticAlgebra.lift (a := (m : ZMod 23)) (b := 0) ⟨y,hs⟩).toRingHom
  have he : φ (w m) = y := by
    change (0 : ZMod 23) • (1:k) + (1 : ZMod 23) • y = y
    simp
  exact ⟨φ,he,he ▸ checked_map φ (w m) c u hc⟩
def zero : Chart where
  quad := [(1,[0,2]), (1,[0,3]), (22,[1,1]), (22,[1,2]),
    (7,[1,3]), (18,[2,2]), (16,[2,3]), (16,[3,3])]
  cubic := [(18,[0,0,3]), (18,[0,1,3]), (11,[0,3,3]), (5,[1,1,1]),
    (18,[1,1,2]), (9,[1,1,3]), (5,[1,2,2]), (9,[1,2,3]),
    (19,[1,3,3]), (1,[2,2,2]), (11,[2,3,3]), (11,[3,3,3])]
  num := [(1,[1,1,2,2,2]), (7,[1,1,1,1,2]), (4,[1,1,1,1,1]), (20,[0,1,2,2,2]),
    (13,[0,1,1,2,3]), (13,[0,1,1,2,2]), (4,[0,1,1,1,3]), (8,[0,1,1,1,2]),
    (10,[0,1,1,1,1]), (13,[0,0,2,2,2]), (4,[0,0,1,2,3]), (19,[0,0,1,2,2]),
    (15,[0,0,1,1,3]), (11,[0,0,1,1,2]), (5,[0,0,1,1,1]), (9,[0,0,0,2,3]),
    (3,[0,0,0,2,2]), (7,[0,0,0,1,3]), (14,[0,0,0,1,2]), (4,[0,0,0,1,1]),
    (4,[0,0,0,0,3]), (19,[0,0,0,0,2])]
  den := [(1,[1,1,2,2,2]), (22,[1,1,1,2,3]), (18,[1,1,1,2,2]), (8,[1,1,1,1,3]),
    (3,[1,1,1,1,2]), (2,[1,1,1,1,1]), (4,[0,1,2,2,2]), (6,[0,1,1,2,3]),
    (14,[0,1,1,2,2]), (8,[0,1,1,1,3]), (15,[0,1,1,1,2]), (4,[0,1,1,1,1]),
    (16,[0,0,2,2,2]), (12,[0,0,1,2,3]), (9,[0,0,1,2,2]), (17,[0,0,1,1,3]),
    (8,[0,0,1,1,2]), (12,[0,0,1,1,1]), (20,[0,0,0,2,3]), (4,[0,0,0,2,2]),
    (9,[0,0,0,1,3]), (5,[0,0,0,1,2]), (10,[0,0,0,1,1]), (6,[0,0,0,0,3]),
    (5,[0,0,0,0,2]), (10,[0,0,0,0,1]), (5,[0,0,0,0,0])]
  point := ![1, 11, 10, 22]
  scale := 7
  ratio := 11
  inverse := 19

def five : Chart where
  quad := [(1,[0,2]), (1,[0,3]), (22,[1,1]), (22,[1,2]),
    (465,[1,3]), (271,[2,2]), (10,[2,3]), (121,[3,3])]
  cubic := [(527,[0,0,3]), (527,[0,1,3]), (120,[0,3,3]), (25,[1,1,1]),
    (104,[1,1,2]), (324,[1,1,3]), (507,[1,2,2]), (441,[1,2,3]),
    (227,[1,3,3]), (1,[2,2,2]), (267,[2,2,3]), (197,[2,3,3]),
    (7,[3,3,3])]
  num := [(1,[1,1,2,2,2]), (284,[1,1,1,1,2]), (120,[1,1,1,1,1]), (14,[0,1,2,2,2]),
    (394,[0,1,1,2,3]), (108,[0,1,1,2,2]), (11,[0,1,1,1,3]), (518,[0,1,1,1,2]),
    (400,[0,1,1,1,1]), (255,[0,0,2,2,2]), (195,[0,0,1,2,3]), (136,[0,0,1,2,2]),
    (42,[0,0,1,1,3]), (450,[0,0,1,1,2]), (88,[0,0,1,1,1]), (28,[0,0,0,2,3]),
    (490,[0,0,0,2,2]), (456,[0,0,0,1,3]), (445,[0,0,0,1,2]), (139,[0,0,0,1,1]),
    (42,[0,0,0,0,3]), (413,[0,0,0,0,2])]
  den := [(365,[1,1,2,2,2]), (336,[1,1,1,2,3]), (352,[1,1,1,2,2]), (513,[1,1,1,1,3]),
    (250,[1,1,1,1,2]), (230,[1,1,1,1,1]), (13,[0,1,2,2,2]), (97,[0,1,1,2,3]),
    (297,[0,1,1,2,2]), (310,[0,1,1,1,3]), (137,[0,1,1,1,2]), (148,[0,1,1,1,1]),
    (502,[0,0,2,2,2]), (99,[0,0,1,2,3]), (346,[0,0,1,2,2]), (466,[0,0,1,1,3]),
    (295,[0,0,1,1,2]), (156,[0,0,1,1,1]), (413,[0,0,0,2,3]), (355,[0,0,0,2,2]),
    (437,[0,0,0,1,3]), (339,[0,0,0,1,2]), (497,[0,0,0,1,1]), (67,[0,0,0,0,3]),
    (439,[0,0,0,0,2]), (417,[0,0,0,0,1]), (417,[0,0,0,0,0])]
  point := ![1, 206, 516, 137]
  scale := 1
  ratio := 91
  inverse := 419

def negEight : Chart where
  quad := [(1,[0,2]), (1,[0,3]), (22,[1,1]), (22,[1,2]),
    (397,[1,3]), (349,[2,2]), (189,[2,3]), (186,[3,3])]
  cubic := [(134,[0,0,3]), (134,[0,1,3]), (446,[0,3,3]), (418,[1,1,1]),
    (437,[1,1,2]), (290,[1,1,3]), (338,[1,2,2]), (320,[1,2,3]),
    (81,[1,3,3]), (1,[2,2,2]), (326,[2,2,3]), (455,[2,3,3]),
    (190,[3,3,3])]
  num := [(1,[1,1,2,2,2]), (133,[1,1,1,1,2]), (125,[1,1,1,1,1]), (218,[0,1,2,2,2]),
    (512,[0,1,1,2,3]), (350,[0,1,1,2,2]), (86,[0,1,1,1,3]), (233,[0,1,1,1,1]),
    (316,[0,0,2,2,2]), (8,[0,0,1,2,3]), (513,[0,0,1,2,2]), (103,[0,0,1,1,3]),
    (435,[0,0,1,1,2]), (157,[0,0,1,1,1]), (505,[0,0,0,2,3]), (327,[0,0,0,2,2]),
    (41,[0,0,0,1,3]), (233,[0,0,0,1,2]), (432,[0,0,0,1,1]), (162,[0,0,0,0,3]),
    (120,[0,0,0,0,2])]
  den := [(384,[1,1,2,2,2]), (247,[1,1,1,2,3]), (297,[1,1,1,2,2]), (327,[1,1,1,1,3]),
    (482,[1,1,1,1,2]), (372,[1,1,1,1,1]), (259,[0,1,2,2,2]), (449,[0,1,1,2,3]),
    (227,[0,1,1,2,2]), (324,[0,1,1,1,3]), (50,[0,1,1,1,2]), (303,[0,1,1,1,1]),
    (446,[0,0,2,2,2]), (288,[0,0,1,2,3]), (325,[0,0,1,2,2]), (142,[0,0,1,1,3]),
    (312,[0,0,1,1,2]), (371,[0,0,1,1,1]), (50,[0,0,0,2,3]), (9,[0,0,0,2,2]),
    (343,[0,0,0,1,3]), (427,[0,0,0,1,2]), (418,[0,0,0,1,1]), (8,[0,0,0,0,3]),
    (404,[0,0,0,0,2]), (289,[0,0,0,0,1]), (387,[0,0,0,0,0])]
  point := ![1, 151, 173, 209]
  scale := 1
  ratio := 198
  inverse := 258

def secondary : Chart := { negEight with
  point := ![1, 383, 75, 62]
  ratio := 290
  inverse := 526 }

set_option maxHeartbeats 2500000
set_option maxRecDepth 2048

private theorem testFive : Checked (w 11) five (18*w 11) := by unfold Checked; decide +kernel
private theorem testNegEight : Checked (w 5) negEight (11+w 5) := by unfold Checked; decide +kernel
private theorem testZero : Checked (w 0) zero (-1) := by unfold Checked; decide +kernel
private theorem testSecondary : Checked (w 5) secondary 1 := by unfold Checked; decide +kernel

theorem chart_five (y : k) (hy : y^2 = 11) : Checked y five (18*y) := by
  obtain ⟨φ,hφ,h⟩ := descend 11 five (18*w 11) testFive y (by simpa)
  change φ (w 11) = y at hφ
  rwa [map_mul,map_ofNat,hφ] at h

theorem chart_negEight (y : k) (hy : y^2 = 5) : Checked y negEight (11+y) := by
  obtain ⟨φ,hφ,h⟩ := descend 5 negEight (11+w 5) testNegEight y (by simpa)
  change φ (w 5) = y at hφ
  rwa [map_add,map_ofNat,hφ] at h

theorem chart_zero : Checked (0:k) zero (-1) := by
  obtain ⟨φ,_,h⟩ := descend 0 zero (-1) testZero (0:k) (by simp)
  rwa [map_neg,map_one] at h

theorem chart_secondary (y : k) (hy : y^2 = 5) : Checked y secondary 1 := by
  obtain ⟨φ,_,h⟩ := descend 5 secondary 1 testSecondary y (by simpa)
  rwa [map_one] at h


end M23Audit.Pointed
