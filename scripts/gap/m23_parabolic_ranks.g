# Ranks of the Galois representations H^1(P^1, j_* V) attached to the M23 cover of [HJLPPZ26],
# for V an irreducible representation of M23:
#     h(V) = dim V - dim V^{g1} - dim V^{g2} - dim V^{g3}      (V irreducible, not trivial).
# Part 1: the 17 complex characters (character table library); the sum of chi(1) h(chi) must be
# twice the genus of the Galois closure.  Part 2: some 2-modular irreducibles, found with the
# MeatAxe inside tensor powers of the two 11-dimensional constituents of F_2^23.
#   gap -q scripts/gap/m23_parabolic_ranks.g < /dev/null
t := CharacterTable("M23");;
names := ClassNames(t);;
i2 := Position(names, "2a");; ia := Position(names, "23a");; ib := Position(names, "23b");;
tot := 0;;
Print("complex characters: degree, field, h\n");
for chi in Irr(t) do
  d := chi[1];
  if d = 1 then h := 0; else h := d - (d + chi[i2]) / 2 - 2 * (d + 11 * (chi[ia] + chi[ib])) / 23; fi;
  tot := tot + d * h;
  Print("  ", d, "  conductor of the character field ", Conductor(List(chi)), "  h = ", h, "\n");
od;
Print("sum of chi(1) h(chi) = ", tot, " ; 2 g(Y) = ", 2 + Size(t) * (1 - 1/2 - 2/23), "\n");

g1 := (1,11)(2,23)(3,8)(4,16)(5,21)(7,20)(15,19)(18,22);;
g2 := (1,2,3,4,10,11,12,7,19,18,8,6,9,16,17,21,22,5,14,20,13,15,23);;
G := Group(g1, g2);;
M := PermutationGModule(G, GF(2));;
fixdim := function(A) return Length(NullspaceMat(A - A^0)); end;;
rank := function(N)
  local A1, A2, A3;
  A1 := N.generators[1]; A2 := N.generators[2]; A3 := (A1 * A2)^-1;
  return [N.dimension, fixdim(A1), fixdim(A2), N.dimension - fixdim(A1) - fixdim(A2) - fixdim(A3),
          MTX.IsAbsolutelyIrreducible(N), TraceMat(A2)];
end;;
cf := Filtered(MTX.CompositionFactors(M), N -> N.dimension = 11);;
Print("2-modular: [dim, fix(g1), fix(g2), h, abs. irreducible, trace of g2]\n");
seen := [];;
show := function(label, md)
  local c, N, r;
  Print(" ", label, " (dimension ", md.dimension, "):\n");
  for c in MTX.CollectedFactors(md) do
    N := c[1]; r := rank(N);
    Print("    multiplicity ", c[2], "  ", r, "\n");
  od;
end;;
show("11a", cf[1]); show("11b", cf[2]);
show("exterior square of 11a", WedgeGModule(cf[1]));
show("exterior square of 11b", WedgeGModule(cf[2]));
show("11a tensor 11b", TensorProductGModule(cf[1], cf[2]));
show("11a tensor 11a", TensorProductGModule(cf[1], cf[1]));
QUIT;
