# Independent check of Theorem 2.2 and Theorem 2.3 of notes/M23_Artin_shadows.tex, with GAP's
# own M23 (MathieuGroup(23)) and the MeatAxe, sharing no code with scripts/integral_gassmann.py.
# Run:  gap -q scripts/gap/verify_integral.g
SizeScreen([4000, 4000]);
out := function(key, val) Print(key, "\t", val, "\n"); end;;
G := MathieuGroup(23);;
t := Representative(First(ConjugacyClasses(G), c -> Order(Representative(c)) = 2));;
B0 := Filtered([1 .. 23], x -> x ^ t = x);;
duads := Set(Orbit(G, [1, 2], OnSets));;
heptads := Set(Orbit(G, B0, OnSets));;
indicator := function(b) if b then return 1; else return 0; fi; end;;
A := List([0 .. 2], k -> List(duads, d -> List(heptads, h -> indicator(Size(Intersection(d, h)) = k))));;
out("ORBIT_SIZES", List(A, M -> Sum(List(M, Sum))));

# 1. MeatAxe: are the permutation modules isomorphic over GF(l)?
for l in [2, 3, 5, 7, 11, 23] do
  F := GF(l);
  Md := PermutationGModule(Action(G, duads, OnSets), F);
  Mh := PermutationGModule(Action(G, heptads, OnSets), F);
  # the two actions must come from the same generators of G
  out(Concatenation("MEATAXE_", String(l)), MTX.IsomorphismModules(Md, Mh) <> fail);
od;

# 2. ranks of every combination modulo 2 and 3 (projective points)
Al := 0;; pts := 0;;
for l in [2, 3] do
  F := GF(l);
  Al := List(A, M -> M * One(F));;
  pts := Filtered(Tuples(Elements(F), 3), v -> not IsZero(v) and
           First(v, x -> not IsZero(x)) = One(F));;
  out(Concatenation("MAXRANK_", String(l)),
      Maximum(List(pts, v -> RankMat(v[1] * Al[1] + v[2] * Al[2] + v[3] * Al[3]))));
od;

# 3. exact determinants
d := DeterminantMat(A[1] + A[2] - 11 * A[3]);;
out("DET_U", [AbsInt(d) = 2^789 * 3^378, Collected(Factors(AbsInt(d)))]);
d2 := DeterminantMat(A[3]);;
out("DET_A2", [AbsInt(d2) = 7 * 2^285 * 3^127]);
pred := function(a, b, c) return 2^263 * 3^126 * AbsInt(120*a + 112*b + 21*c)
          * AbsInt(-5*a + 3*b + 2*c)^22 * AbsInt(a - 2*b + c)^230; end;;
ok := ForAll([[1, 0, 0], [0, 1, 0], [2, -1, 3], [5, -2, -4]],
        v -> AbsInt(DeterminantMat(v[1] * A[1] + v[2] * A[2] + v[3] * A[3])) = pred(v[1], v[2], v[3]));;
out("DET_FORMULA", ok);

# 4. Theorem 2.3 by linear algebra over GF(2): the Golay code is spanned by the heptads; the
#    codewords fixed by the stabilizer of a duad are 0 and the all-ones word
F := GF(2);;
ind := s -> List([1 .. 23], i -> indicator(i in s) * One(F));;
golay := VectorSpace(F, List(heptads, ind));;
S := Stabilizer(G, [1, 2], OnSets);;
fixed := Filtered(Elements(golay), v -> ForAll(GeneratorsOfGroup(S),
           g -> Permuted(v, g) = v));;
out("GOLAY_DIM_AND_FIXED", [Dimension(golay), List(fixed, v -> Number(v, x -> not IsZero(x)))]);
QUIT;
