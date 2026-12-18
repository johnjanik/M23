# Decomposition and inertia groups of an M23-polynomial at a ramified prime, as subgroups of M23
# up to conjugacy, from local data:
#   stem    - the pairs [e, f] of the primes of the stem field (degree 23) over p,
#   duads, heptads - the local degrees e*f of the primes of the two fields of degree 253.
# A pair (D, I) is admissible if D is a subgroup of M23 (all 204 classes, from the table of
# marks) whose orbit lengths on points, duads and heptads are the given local degrees, and I is
# a normal subgroup of D with D/I cyclic, whose orbits inside each D-orbit on points have the
# length e of the corresponding prime, with a normal Sylow p-subgroup P and I/P cyclic, and a
# generator of D/I acting on I/P as x -> x^p (Frobenius on tame inertia).
# For every admissible pair the script prints the pairs [e, f] on points, duads and heptads.
# Run:  gap -q <file defining TARGETS> scripts/gap/local_groups.g
SizeScreen([4000, 4000]);
LoadPackage("tomlib");;
tom := TableOfMarks("M23");;
G := UnderlyingGroup(tom);;
t := Representative(First(ConjugacyClasses(G), c -> Order(Representative(c)) = 2));;
pts := MovedPoints(G);;   # the table of marks' group moves 23 points, not necessarily 1..23
B0 := Filtered(pts, x -> x ^ t = x);;
duads := Orbit(G, pts{[1, 2]}, OnSets);;
heptads := Orbit(G, B0, OnSets);;
reps := List([1 .. Length(OrdersTom(tom))], i -> RepresentativeTom(tom, i));;
lens := function(U, set, act) return SortedList(List(Orbits(U, set, act), Length)); end;;
sigPts := List(reps, U -> lens(U, pts, OnPoints));;
sigDuads := List(reps, U -> lens(U, duads, OnSets));;
sigHeptads := List(reps, U -> lens(U, heptads, OnSets));;

# [e, f] of the primes above p in the field of the G-set `set`, for decomposition group D and
# inertia group I: one prime per D-orbit, e = length of the I-orbits in it, f = number of them
ef := function(D, I, set, act)
  return SortedList(List(Orbits(D, set, act),
    O -> [Length(Orbit(I, O[1], act)), Length(O) / Length(Orbit(I, O[1], act))]));
end;;

admissible := function(D, I, p, stem)
  local P, F, gens, x, ok, k;
  if not IsCyclic(FactorGroup(D, I)) then return false; fi;
  if ef(D, I, pts, OnPoints) <> SortedList(stem) then return false; fi;
  P := SylowSubgroup(I, p);
  if not IsNormal(I, P) or not IsCyclic(FactorGroup(I, P)) then return false; fi;
  # a generator of D/I acting on I/P as the p-th power map
  gens := Filtered(List(RightTransversal(D, I)),
            F -> Size(ClosureGroup(I, F)) = Size(D));
  for F in gens do
    ok := ForAll(GeneratorsOfGroup(I), x -> x ^ F * (x ^ p) ^ -1 in P);
    if ok then return true; fi;
  od;
  return false;
end;;

if Length(pts) <> 23 or Length(B0) <> 7 or Length(duads) <> 253 or Length(heptads) <> 253 then
  Error("unexpected action");
fi;
ptsTarget := 0;; cands := 0;; results := 0;; D := 0;;
for T in TARGETS do
  ptsTarget := SortedList(List(T.stem, x -> x[1] * x[2]));
  cands := Filtered([1 .. Length(reps)], i -> sigPts[i] = ptsTarget
             and sigDuads[i] = SortedList(T.duads) and sigHeptads[i] = SortedList(T.heptads));
  results := [];
  for i in cands do
    D := reps[i];
    for I in NormalSubgroups(D) do
      if admissible(D, I, T.p, T.stem) then
        Add(results, [i, Size(D), Size(I), StructureDescription(D), StructureDescription(I),
                      ef(D, I, duads, OnSets), ef(D, I, heptads, OnSets)]);
      fi;
    od;
  od;
  Print("LOCAL\t", T.name, "\t", T.p, "\t", Length(cands), "\t", results, "\n");
od;
QUIT;
