/- Numerical part of the direct moment test in characteristic 23.
   Pure total functions, with unbounded natural numbers. The soundness
   proof checks every retrieved entry, including the initial values.
   No correctness assumption about the rank or table generator is needed. -/
namespace M23.Native.Marked

/-- Coordinates in the basis 1, u, ..., u^4 with u^5 = u + 2. -/
structure Five where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  deriving DecidableEq, Inhabited

def scalar (a : Nat) : Five := ⟨a,0,0,0,0⟩

def plus (x y : Five) : Five :=
  ⟨(x.a+y.a)%23, (x.b+y.b)%23, (x.c+y.c)%23, (x.d+y.d)%23, (x.e+y.e)%23⟩

def times (x y : Five) : Five :=
  let p := x.b*y.e+x.c*y.d+x.d*y.c+x.e*y.b
  let q := x.c*y.e+x.d*y.d+x.e*y.c
  let r := x.d*y.e+x.e*y.d
  let s := x.e*y.e
  ⟨(x.a*y.a + 2*p)%23,
   (x.a*y.b+x.b*y.a + p+2*q)%23,
   (x.a*y.c+x.b*y.b+x.c*y.a + q+2*r)%23,
   (x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a + r+2*s)%23,
   (x.a*y.e+x.b*y.d+x.c*y.c+x.d*y.b+x.e*y.a + s)%23⟩

def power (x : Five) : Nat → Five
  | 0 => scalar 1
  | n+1 => times (power x n) x

abbrev Pt := Fin 23
abbrev Exps := Fin 5 → Pt
abbrev Matrix := Array (Array Nat)
def entry (A : Matrix) (i j : Pt) := (A[i.val]?.getD #[])[j.val]?.getD 0

def points (m : Nat) := (List.finRange 23).filter (fun j => m.testBit j.val)

def block (x : Pt → Five) (m : Nat) : Array Five :=
  Array.ofFn (fun e : Pt => ((points m).map (fun j => power (x j) e.val)).foldl plus (scalar 0))

def atExp (v : Array Five) (e : Pt) := v[e.val]?.getD (scalar 0)

def term (e : Exps) (v : Array Five) :=
  times (times (atExp v (e 0)) (atExp v (e 1)))
    (times (atExp v (e 2)) (times (atExp v (e 3)) (atExp v (e 4))))

def initial (vs : List (Array Five)) (e : Exps) : Five :=
  (vs.map (term e)).foldl plus (scalar 0)

def five (a b c d e : Pt) : Exps
  | ⟨0,_⟩ => a
  | ⟨1,_⟩ => b
  | ⟨2,_⟩ => c
  | ⟨3,_⟩ => d
  | ⟨4,_⟩ => e

def below (a : Pt) := (List.finRange 23).filter (fun b => decide (b ≤ a))

def ordered : List Exps :=
  (List.finRange 23).flatMap fun a => (below a).flatMap fun b =>
    (below b).flatMap fun c => (below c).flatMap fun d => (below d).map (five a b c d)

/-- Permutation invariant lookup key, used only to accelerate the check. -/
def rankList : List Pt → Nat
  | [a,b,c,d,e] =>
    a.val*(a.val+1)*(a.val+2)*(a.val+3)*(a.val+4)/120 +
    b.val*(b.val+1)*(b.val+2)*(b.val+3)/24 +
    c.val*(c.val+1)*(c.val+2)/6 + d.val*(d.val+1)/2 + e.val
  | _ => 0

def key (e : Exps) := rankList ((List.ofFn e).mergeSort (fun x y => decide (y ≤ x)))

abbrev Row := Array Nat
def read (p : Row) (e : Exps) : Nat := p[key e]?.getD 0

def change (e : Exps) (i : Fin 5) (j : Pt) : Exps := fun l => if l = i then j else e l

def applyRow (A : Matrix) (p : Row) (e : Exps) : Nat :=
  ((List.finRange 5).map fun i =>
    ((List.finRange 23).map fun j =>
      let w := entry A (e i) j
      if w = 0 then 0 else w * read p (change e i j)).sum).sum

def rhs (A B : Matrix) (t n : Nat) (prev cur : Row) (e : Exps) : Nat :=
  (applyRow A cur e + t * applyRow B cur e +
    (if n = 0 then 0 else applyRow B prev e) + (23-n)*read cur e) % 23

def weight (e : Exps) := ((List.ofFn e).map Fin.val).sum

/-- Build candidate rows. The verifier below rechecks the initial row
and every transition by multiplication, independent of this inverse. -/
def build (A B : Matrix) (t : Nat) (seeds : List (Exps × Five)) : Array Row :=
  let first := (seeds.map (fun z => z.2.a)).toArray
  (List.range 10).foldl (fun out n =>
    let prev := out[n-1]?.getD #[]
    let cur := out[n]?.getD #[]
    let inv := ((List.range 23).find? (fun u => t*(n+1)*u % 23 == 1)).getD 0
    out.push ((ordered.map (fun e => inv * rhs A B t n prev cur e % 23)).toArray)) #[first]

def stage (M : Array Row) (n : Nat) : Row := M[n]?.getD #[]

def check (masks : List Nat) (x : Pt → Five) (t : Nat) (A B : Matrix) : Bool :=
  let vs := masks.map (block x)
  let seeds := ordered.map (fun e => (e, initial vs e))
  let M := build A B t seeds
  seeds.all (fun z => decide (z.2 = scalar (read (stage M 0) z.1))) &&
  (List.range 10).all (fun n => ordered.all fun e =>
    let u := read (stage M (n+1)) e
    decide (t*(n+1)*u % 23 = rhs A B t n (stage M (n-1)) (stage M n) e) &&
    decide (weight e < 23*(n+1) → u = 0))

end M23.Native.Marked
