/-
The twelve pairs of classes for the three-point Nielsen classes of `M₂₃`, and the
expected values of the compiled counts.

For the pair `q`, the elements are `x = rep (pI q)` and `y = rep (pJ q)` or its inverse
(`pC q`); see `M23.Data.passL`.  The numbers of `bucketsT` are the values that the
compiled counts of `M23.TripleCountA`, …, `M23.TripleCountD` confirm.
-/
import M23.ClassCount
import M23.Data.Triples
import M23Native.Triples

namespace Mathieu

open M23.Kit M23.Data M23.Native

/-- The position in `classRepL` of the element `x` of the pair `q`. -/
def pI (q : ℕ) : ℕ := (passL.getD q (0, 0, false)).1

/-- The position in `classRepL` of the element `y` of the pair `q`. -/
def pJ (q : ℕ) : ℕ := (passL.getD q (0, 0, false)).2.1

/-- Whether `y` is the inverse of the element of position `pJ q`. -/
def pC (q : ℕ) : Bool := (passL.getD q (0, 0, false)).2.2

/-- The array of `x`. -/
def xA (q : ℕ) : Array ℕ := digs (classRepL.getD (pI q) idPair).1

/-- The array of `y`. -/
def yA (q : ℕ) : Array ℕ :=
  bif pC q then digs (classRepL.getD (pJ q) idPair).2 else digs (classRepL.getD (pJ q) idPair).1

/-- The arrays of the elements used by the test for a real structure: the entries of
`auxL` that belong to `x`. -/
def invsA (q : ℕ) : List (Array ℕ) :=
  (List.range (auxOff.getD (pI q + 1) 0 - auxOff.getD (pI q) 0)).map fun k =>
    digs (auxL.getD (auxOff.getD (pI q) 0 + k) idPair).1

/-- The expected counters, one list for each pair.  With `c = h y h⁻¹`, positions
`0, …, 5`: the elements `h` for which `x c` has the cycle type of 3A, 4A, 5A, 6A, 8A, 2A,
the group of `x` and `c` is transitive and the test for a real structure fails; position
`6`: all other elements with a decided transitivity test; positions `7, …, 12`: as
`0, …, 5`, with a real structure; position `13`: undecided transitivity test. -/
def bucketsT : List (List ℕ) :=
   [[36352, 269312, 564224, 805376, 1136640, 1792, 7387264, 0, 0, 0, 0, 0, 0, 0],
    [33600, 243264, 543936, 762240, 1208064, 0, 7409856, 0, 0, 0, 0, 0, 0, 0],
    [20400, 178080, 394560, 679920, 1057920, 0, 7870080, 0, 0, 0, 0, 0, 0, 0],
    [13824, 145408, 379904, 648704, 1077248, 0, 7935872, 0, 0, 0, 0, 0, 0, 0],
    [14976, 167616, 478944, 683424, 1143360, 0, 7672896, 2304, 8064, 12960, 16416, 0, 0, 0],
    [11880, 135720, 387720, 598680, 1019880, 0, 8021880, 720, 3960, 4320, 16200, 0, 0, 0],
    [6750, 88200, 218700, 484650, 739800, 0, 8656560, 0, 900, 0, 5400, 0, 0, 0],
    [0, 0, 104448, 182272, 581632, 0, 9316224, 0, 0, 2048, 14336, 0, 0, 0],
    [18032, 190904, 386512, 672280, 950208, 0, 7965188, 1568, 4116, 4312, 7840, 0, 0, 0],
    [39446, 282172, 583220, 805134, 1167408, 2178, 7293572, 2178, 7018, 6534, 11616, 0, 484, 0],
    [56448, 357504, 703640, 828296, 1154048, 2744, 7056728, 2940, 10780, 7252, 19992, 0, 588, 0],
    [54900, 320850, 751050, 845100, 1220400, 4950, 6953760, 4500, 12150, 9675, 23175, 0, 450, 0]]

/-- The sizes of the inner Nielsen classes `Ni^in(C, [x], [y])`: one list for each pair,
with `C` = 3A, 4A, 5A, 6A, 8A, 2A. -/
def sizesT : List (List ℕ) :=
   [[568, 4208, 8816, 12584, 17760, 28],
    [350, 2534, 5666, 7940, 12584, 0],
    [170, 1484, 3288, 5666, 8816, 0],
    [54, 568, 1484, 2534, 4208, 0],
    [120, 1220, 3416, 4860, 7940, 0],
    [70, 776, 2178, 3416, 5666, 0],
    [30, 396, 972, 2178, 3288, 0],
    [0, 0, 104, 192, 568, 0],
    [100, 995, 1994, 3470, 4848, 0],
    [344, 2390, 4874, 6750, 9648, 22],
    [303, 1879, 3627, 4328, 5888, 17],
    [264, 1480, 3381, 3859, 5424, 24]]

/-- The numbers of classes fixed by complex conjugation. -/
def realsT : List (List ℕ) :=
   [[0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0],
    [16, 56, 90, 114, 0, 0],
    [4, 22, 24, 90, 0, 0],
    [0, 4, 0, 24, 0, 0],
    [0, 0, 2, 14, 0, 0],
    [8, 21, 22, 40, 0, 0],
    [18, 58, 54, 96, 0, 4],
    [15, 55, 37, 102, 0, 3],
    [20, 54, 43, 103, 0, 2]]

end Mathieu
