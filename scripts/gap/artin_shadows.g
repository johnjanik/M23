# Character-table facts behind the shadow test matrix (notes/M23_Artin_shadows.tex, Section 4).
# Run:  gap -q scripts/gap/artin_shadows.g   (GAP 4.12 or later with CTblLib)
# Prints one fact per line, as `KEY <tab> value`; scripts/shadow_matrix.py parses them.
SizeScreen([4000, 4000]);
LoadPackage("ctbllib");;
out := function(key, val) Print(key, "\t", val, "\n"); end;;

tbl := CharacterTable("M23");;
names := ClassNames(tbl);;
ords := OrdersClassRepresentatives(tbl);;
sizes := SizesConjugacyClasses(tbl);;
irr := Irr(tbl);;
out("CLASSES", names);
out("ORDERS", ords);
out("CLASS_SIZES", sizes);
for k in [2, 3, 5, 7, 11, 22] do out(Concatenation("POWERMAP_", String(k)), PowerMap(tbl, k)); od;

# irreducible characters: degree, conductor of the field of values, irrational values
qstr := function(x)
  if IsRat(x) then return String(x); fi;
  return Quadratic(x).ATLAS;
end;;
for i in [1 .. Length(irr)] do
  out(Concatenation("IRR_", String(i)),
      [irr[i][1], Conductor(irr[i]), List(irr[i], qstr)]);
od;

# eigenvalue multiplicities of an element of order 23 on each irreducible:
# EigenvaluesChar(tbl, chi, i)[k] is the multiplicity of E(23)^k (k = 1..23)
c23 := Filtered([1 .. Length(names)], i -> ords[i] = 23);;
for i in [1 .. Length(irr)] do
  out(Concatenation("EIG23_", String(i)), List(c23, c -> EigenvaluesChar(tbl, irr[i], c)));
od;

# the permutation group, its points, duads and heptads
G := MathieuGroup(23);;
t := Representative(First(ConjugacyClasses(G), c -> Order(Representative(c)) = 2));;
B0 := Filtered([1 .. 23], x -> x ^ t = x);;
duads := Orbit(G, [1, 2], OnSets);;
heptads := Orbit(G, B0, OnSets);;
out("SIZES", [Size(G), Length(B0), Length(duads), Length(heptads)]);
SD := Stabilizer(G, [1, 2], OnSets);;
SH := Stabilizer(G, B0, OnSets);;
out("STABILIZERS", [Size(SD), Size(SH), IsConjugate(SymmetricGroup(23), SD, SH),
                    StructureDescription(SD), StructureDescription(SH)]);

# for each class of G: order, centralizer order, cycle types on points, duads and heptads
for c in ConjugacyClasses(G) do
  g := Representative(c);
  out("GCLASS", [Order(g), Size(Centralizer(G, g)),
                 CycleLengths(g, [1 .. 23]),
                 Collected(CycleLengths(g, duads, OnSets)),
                 Collected(CycleLengths(g, heptads, OnSets))]);
od;

# permutation characters on the library table, from fixed-point counts matched by
# (order, centralizer order); algebraically conjugate classes get equal values
cent := SizesCentralizers(tbl);;
fixcount := function(g, set, act) return Number(set, s -> act(s, g) = s); end;;
pi := List([1 .. 3], k -> []);;
for i in [1 .. Length(names)] do
  g := Representative(First(ConjugacyClasses(G),
         c -> Order(Representative(c)) = ords[i] and Size(Centralizer(G, Representative(c))) = cent[i]));
  pi[1][i] := fixcount(g, [1 .. 23], OnPoints);
  pi[2][i] := fixcount(g, duads, OnSets);
  pi[3][i] := fixcount(g, heptads, OnSets);
od;
out("PERMCHAR_POINTS", pi[1]);
out("PERMCHAR_DUADS", pi[2]);
out("PERMCHAR_HEPTADS", pi[3]);
for k in [1 .. 3] do
  out(Concatenation("DECOMP_", String(k)),
      List(irr, chi -> ScalarProduct(tbl, chi, ClassFunction(tbl, pi[k]))));
od;

# rational irreducible characters: Galois orbits of Irr
out("RATIONAL_IRR_DEGREES",
    List(RationalizedMat(irr), chi -> chi[1]));
out("RATIONAL_IRR_EQUAL_ON_23",
    ForAll(RationalizedMat(irr), chi -> chi[c23[1]] = chi[c23[2]]));
QUIT;
