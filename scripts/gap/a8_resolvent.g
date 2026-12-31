# The eight letters of GL(4,2) = A_8 in terms of the 15 nonzero vectors of F_2^4.
#
# A vector is labelled by the integer whose binary digits are its coordinates, so the points are
# 1 .. 15 and the group G of all linear maps is a permutation group on them.  H is a subgroup of
# index 8 (isomorphic to A_7).  The script finds an orbit O of H on subsets of the points whose
# stabilizer in G is H; the eight images of O under G are permuted by G as the eight letters.
# With roots x_1 .. x_15 of a polynomial whose Galois group acts through G, the eight numbers
#     sum over the subsets T of an image of O of prod_{i in T} x_i
# are the roots of a resolvent of degree 8.  Called by scripts/a8_field.py:
#
#   gap -q scripts/gap/a8_resolvent.g
SizeScreen([8000, 8000]);
V := Filtered(Elements(GF(2)^4), v -> not IsZero(v));;
lab := v -> Sum([1 .. 4], i -> IntFFE(v[i]) * 2 ^ (i - 1));;
V := SortedList(V, function(a, b) return lab(a) < lab(b); end);;
if List(V, lab) <> [1 .. 15] then Error("labels"); fi;
G := Action(GL(4, 2), V, OnRight);;
H := First(List(ConjugacyClassesMaximalSubgroups(G), Representative), h -> Index(G, h) = 8);;
found := false;; imgs := 0;; O := 0;; k := 0;;
for k in [2, 3, 4] do
  if not found then
    for O in Orbits(H, Combinations([1 .. 15], k), OnSets) do
      if not found and Size(Stabilizer(G, Set(O), OnSetsSets)) = Size(H) then
        imgs := Orbit(G, Set(O), OnSetsSets);
        if Length(imgs) <> 8 then Error("images"); fi;
        Print("SIZE\t", [k, Length(O)], "\n");
        Print("ORBITS\t", imgs, "\n");
        found := true;
      fi;
    od;
  fi;
od;
QUIT;
