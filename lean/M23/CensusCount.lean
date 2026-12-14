/-
The compiled count of the census of `M₂₃`.

This file contains the one statement of the census that is not checked by the kernel:
`census_eq`, proved by `native_decide`.  It says that the compiled function
`M23.Native.census`, applied to the tables of the stabilizer chain of `M₂₃`, the lists of
duads and heptads and the profiles of twelve cycle types, returns the fourteen counters
`buckets`.  The evaluation visits the `10 200 960` elements of `M₂₃` and takes about a
minute.

What the function computes is proved in `M23.Kit.Enum` and `M23.Census`, by the kernel.
-/
import M23.Kit.Enum
import M23.Data.Chain
import M23.Data.Steiner

namespace Mathieu

open M23.Kit M23.Data M23.Native

/-- The profile of a cycle type, given as the list of the lengths of the cycles of length
at least two. -/
def profOf (t : List ℕ) : List ℕ :=
  (List.range 24).map fun j => if j = 0 then 0 else if j = 1 then 23 - t.sum else j * t.count j

/-- The masks of a list, each with the list of its points. -/
def withPts (l : List ℕ) : List (ℕ × List ℕ) :=
  l.map fun m => (m, (List.range 23).filter (Nat.testBit m))

/-- The `253` duads as masks. -/
def duadList : List ℕ :=
  (List.range 23).flatMap fun a => (List.range a).map fun b => 2 ^ a ||| 2 ^ b

/-- [GM, Table 1].  The cycle types of the elements of `M₂₃`, as the lists of the lengths
of the cycles of length at least two, and the number of elements of each type. -/
def table1 : List (List ℕ × ℕ) :=
  [([], 1),
   ([2, 2, 2, 2, 2, 2, 2, 2], 3795),
   ([3, 3, 3, 3, 3, 3], 56672),
   ([4, 4, 4, 4, 2, 2], 318780),
   ([5, 5, 5, 5], 680064),
   ([6, 6, 3, 3, 2, 2], 850080),
   ([7, 7, 7], 1457280),
   ([8, 8, 4, 2], 1275120),
   ([11, 11], 1854720),
   ([14, 7, 2], 1457280),
   ([15, 5, 3], 1360128),
   ([23], 887040)]

/-- The profiles of the twelve cycle types. -/
def targets : List (List ℕ) := table1.map fun p => profOf p.1

/-- The expected counters: the twelve cycle types, then the elements of any other cycle
type, then the elements that do not fix as many duads as heptads. -/
def buckets : List ℕ := table1.map Prod.snd ++ [0, 0]

/-- The counters packed as digits in base `2 ^ 32`. -/
def pack : List ℕ → ℕ
  | [] => 0
  | c :: l => c + 2 ^ 32 * pack l

/-- **The compiled count.**  This is the only statement of the census that is not checked by
the kernel: it is evaluated by compiled code. -/
theorem census_eq :
    census (rows chain) (withPts duadList) (withPts heptadList) targets = pack buckets := by
  native_decide

end Mathieu
