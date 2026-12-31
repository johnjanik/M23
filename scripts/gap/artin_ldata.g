# Local data of the Artin L-functions of an M23-field at its ramified primes, and the character
# table of M23 in a form that Python can read.  Called by scripts/artin_ldata.py:
#
#   gap -q <file defining TARGETS> scripts/gap/artin_ldata.g
#
# TARGETS is a list of records
#   rec(name, p, tom, isize, stem, vdisc)
# with tom the class of the decomposition group D in the table of marks of M23, isize the order
# of the inertia group I, stem the pairs [e, f] of the primes of the stem field above p and vdisc
# the valuation of the discriminant of the stem field (all from data/artin_entropy.json).
#
# For each target and each irreducible character chi (in the order of the library table):
#
#   conductor exponent   f(chi) = codim V^I + b |P|/|I| codim V^P,
#
# P the Sylow p-subgroup of I.  The formula holds when the ramification filtration is
# I > P = ... = P > 1 with one break b, which is the case when no proper nontrivial subgroup of P
# is normal in I; the script checks this, and finds b from vdisc, the conductor exponent of the
# permutation character on points.
#
#   Euler factor   det(1 - Frob T | V^I) = prod_k (1 - E(n)^k T)^m_k,   n = |D/I|,
#
# for every generator of D/I.  The lines printed list the distinct vectors m; there is one unless
# chi takes irrational values on D.
#
# Characters are evaluated on elements of the concrete group: the character table of the group of
# the table of marks is computed and matched with the library table.  The match is unique up to
# the table automorphisms, and every number printed is invariant under them, apart from the
# choice between two vectors m in the irrational case.
SizeScreen([8000, 8000]);
LoadPackage("tomlib");;
LoadPackage("ctbllib");;
tom := TableOfMarks("M23");;
G := UnderlyingGroup(tom);;
pts := MovedPoints(G);;
lib := CharacterTable("M23");;
ct := CharacterTable(G);;
tr := TransformingPermutationsCharacterTables(ct, lib);;
if tr = fail then Error("the computed table does not match the library table"); fi;
ccl := ConjugacyClasses(ct);;
ords := OrdersClassRepresentatives(lib);;
irr := Irr(lib);;
nccl := Length(ords);;

# the class of the library table that contains g
libClass := function(g)
  local o, c;
  o := Order(g);
  c := Filtered([1 .. nccl], i -> ords[i ^ tr.columns] = o);
  if Length(c) = 1 then return c[1] ^ tr.columns; fi;
  return First(c, i -> g in ccl[i]) ^ tr.columns;
end;;

quad := function(z)
  local q;
  q := Quadratic(z);
  return [q.a, q.b, q.root, q.d];
end;;

# ---------------------------------------------------------------- the table
Print("NAMES\t", List(ClassNames(lib, "ATLAS"), x -> x), "\n");
Print("ORDERS\t", ords, "\n");
Print("CENTRALIZERS\t", SizesCentralizers(lib), "\n");
Print("POWER2\t", PowerMap(lib, 2), "\n");
Print("INDICATORS\t", Indicator(lib, 2), "\n");
Print("AUTOMORPHISMS\t", Size(AutomorphismsOfTable(lib)), "\n");
Print("VALUES\t", List(irr, chi -> List(chi, quad)), "\n");
# multiplicity of E(n)^k, k = 1 .. n, among the eigenvalues of an element of each class
Print("EIGENVALUES\t", List(irr, chi -> List([1 .. nccl], c -> EigenvaluesChar(lib, chi, c))), "\n");

# ---------------------------------------------------------------- ramified primes
ef := function(D, I, set, act)
  return SortedList(List(Orbits(D, set, act),
    O -> [Length(Orbit(I, O[1], act)), Length(O) / Length(Orbit(I, O[1], act))]));
end;;

D := 0;; I := 0;; P := 0;; b := 0;; n := 0;; elsI := 0;; t := 0;;   # globals of the loop, used inside functions
for T in TARGETS do
  D := RepresentativeTom(tom, T.tom);
  cands := Filtered(NormalSubgroups(D), I -> Size(I) = T.isize and IsCyclic(FactorGroup(D, I))
             and ef(D, I, pts, OnPoints) = SortedList(T.stem));
  if Length(cands) <> 1 then Error("the inertia group is not determined"); fi;
  I := cands[1];
  P := SylowSubgroup(I, T.p);
  if not IsNormal(I, P) or not IsCyclic(FactorGroup(I, P)) then Error("not a local group"); fi;
  single := ForAll(NormalSubgroups(I), N -> not (IsSubgroup(P, N) and Size(N) > 1 and Size(N) < Size(P)));
  if not single then Error("more than one break is possible"); fi;
  c0 := 23 - Length(Orbits(I, pts));
  if Size(P) = 1 then
    b := 0;
    if T.vdisc <> c0 then Error("tame discriminant"); fi;
  else
    c1 := 23 - Length(Orbits(P, pts));
    b := (T.vdisc - c0) * Size(I) / (Size(P) * c1);
    if not IsPosInt(b) then Error("the break is not a positive integer"); fi;
  fi;
  n := Size(D) / Size(I);
  # generators of D/I; those that act on I/P as x -> x^p, or as its inverse, are the candidates
  # for Frobenius (the two conventions for the action differ by an inversion)
  gens := Filtered(List(RightTransversal(D, I)), F -> Size(ClosureGroup(I, F)) = Size(D));
  frob := Filtered(gens, F -> ForAll(GeneratorsOfGroup(I), x -> x ^ F * (x ^ T.p) ^ -1 in P)
                           or ForAll(GeneratorsOfGroup(I), x -> (x ^ T.p) ^ F * x ^ -1 in P));
  if Length(frob) = 0 then Error("no Frobenius"); fi;
  elsI := Elements(I);;
  clI := List(elsI, libClass);;
  clP := List(Elements(P), libClass);;
  # classes of the elements of the cosets F^k I
  cosets := List(frob, F -> List([0 .. n - 1], k -> List(elsI, h -> libClass(F ^ k * h))));;
  rows := [];
  for chi in irr do
    dimI := Sum(clI, c -> chi[c]) / Size(I);
    dimP := Sum(clP, c -> chi[c]) / Size(P);
    f := (chi[1] - dimI) + b * Size(P) / Size(I) * (chi[1] - dimP);
    if not (IsInt(f) and IsInt(dimI) and f >= 0) then Error("conductor"); fi;
    mults := [];
    for cs in cosets do
      t := List(cs, cl -> Sum(cl, c -> chi[c]) / Size(I));          # t[k+1] = tr(F^k | V^I)
      m := List([1 .. n], j -> Sum([0 .. n - 1], k -> t[k + 1] * E(n) ^ (-j * k)) / n);
      if not ForAll(m, x -> IsInt(x) and x >= 0) or Sum(m) <> dimI then Error("multiplicities"); fi;
      AddSet(mults, m);
    od;
    Add(rows, [f, dimI, mults]);
  od;
  Print("LOCAL\t", T.name, "\t", T.p, "\t",
        [Size(D), Size(I), Size(P), b, n, Length(frob)], "\t", rows, "\n");
od;
QUIT;
