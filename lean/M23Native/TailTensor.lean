/- Executable five-slot moment test. No file inputs or external arithmetic.
   Elements a + b i of F_529 are a + 23*b, i² = 2*i - 5.
   All arithmetic uses unbounded naturals. -/
namespace M23.Native.Tail

abbrev Vec := Array Nat
@[inline] def add (x y : Nat) :=
  (x%23+y%23)%23 + 23*((x/23+y/23)%23)
@[inline] def mul (x y : Nat) :=
  let a := x%23
  let b := x/23
  let c := y%23
  let d := y/23
  (a*c+18*b*d)%23 + 23*((a*d+b*c+2*b*d)%23)

def vec (f : Nat → Nat) : Vec := (Array.range 23).map f
def unitVec (j : Nat) := vec fun i => if i == j then 1 else 0
def plus (a b : Vec) := vec fun j => add a[j]! b[j]!

/-- Divide by X^23 + f, returning remainder and quotient. -/
def divide (f a : Vec) : Vec × Vec := Id.run do
  let mut p := a
  let mut q := Array.replicate 23 0
  for n in [:22] do
    let j := 21-n
    let u := p[j+23]!
    q := q.set! j u
    if u != 0 then
      for l in [:23] do
        p := p.set! (j+l) (add p[j+l]! (mul (mul 22 u) f[l]!))
  return (p.extract 0 23, q)

def product (f a b : Vec) : Vec := Id.run do
  let mut p := Array.replicate 45 0
  for j in [:23] do
    for l in [:23] do
      p := p.set! (j+l) (add p[j+l]! (mul a[j]! b[l]!))
  return (divide f p).1

def frobenius (f a : Vec) : Vec := Id.run do
  let mut b := a
  for j in [:9] do
    b := product f b b
    if j == 4 || j == 8 then b := product f b a -- 512+16+1
  return b

/-- Prime degree. A 23-cycle on X in the quotient witnesses splitting
after extension. Also check that every pairwise difference is a unit
by testing the full Vandermonde via its square. -/
def orbit (f : Vec) : Option (Array Vec) := do
  let mut a := unitVec 1
  let mut roots := #[]
  for _ in [:23] do
    roots := roots.push a
    a := frobenius f a
  guard (a == unitVec 1 && roots[1]! != a)
  let mut d := unitVec 0
  for j in [:23] do
    for l in [:j] do
      d := product f d (vec fun k => add roots[j]![k]! (mul 22 roots[l]![k]!))
  let sq := product f d d
  guard (sq[0]! != 0 && sq.extract 1 23 == Array.replicate 22 0)
  return roots

/-- Reconstruct the weight-seven words in cyclic coordinates, then
check their partition into free translation orbits. -/
def blocks (basis cycle : Vec) : Option (Array Vec) := do
  let mut labels := #[]
  let mut x := 0
  for _ in [:23] do
    guard (!labels.contains x && x < 23)
    labels := labels.push x
    x := cycle[x]!
  guard (x == 0)
  let mut hs := #[]
  for m in [:4096] do
    let mut w := 0
    for j in [:12] do
      if m.testBit j then w := w ^^^ basis[j]!
    let h := (Array.range 23).filter fun j => w.testBit labels[j]!
    if h.size == 7 then hs := hs.push h
  guard (hs.size == 253)
  let mut reps := #[]
  let mut seen := #[]
  for h in hs do
    if !seen.contains h then
      reps := reps.push h
      for r in [:23] do
        let u := (h.map fun j => (j+r)%23).qsort (· < ·)
        guard (hs.contains u && !seen.contains u)
        seen := seen.push u
  guard (reps.size == 11)
  for j in [:253] do
    for l in [:j] do
      guard ((hs[j]!.filter fun i => hs[l]!.contains i).size < 4)
  return reps

/-- Colexicographic order, largest exponent first. -/
def tuples : Array Vec := Id.run do
  let mut out := #[]
  for a in [:23] do
    for b in [:a+1] do
      for c in [:b+1] do
        for d in [:c+1] do
          for e in [:d+1] do out := out.push #[a,b,c,d,e]
  return out

def pair (a b : Nat) := a*(a+1)/2+b
def triple (a b c : Nat) := a*(a+1)*(a+2)/6 + pair b c
def rank (t : Vec) :=
  let a := t[0]!
  let b := t[1]!
  a*(a+1)*(a+2)*(a+3)*(a+4)/120 + b*(b+1)*(b+2)*(b+3)/24 +
    triple t[2]! t[3]! t[4]!

def dot (a b : Vec) : Nat := Id.run do
  let mut z := 0
  for j in [:23] do z := add z (mul a[j]! b[j]!)
  return z

def moments (f : Vec) (hs : Array Vec) (rev : Bool) : Option Vec := do
  let roots ← orbit f
  let mut powers := #[Array.replicate 23 (unitVec 0)]
  let mut trace := #[]
  for n in [:45] do
    let row := powers[n]!
    let tr := row.foldl plus (vec fun _ => 0)
    guard (tr.extract 1 23 == Array.replicate 22 0)
    trace := trace.push tr[0]!
    powers := powers.push ((Array.range 23).map fun j => product f row[j]! roots[j]!)
  let mut out := Array.replicate tuples.size 0
  for h in hs do
    let v := (Array.range 23).map fun n =>
      h.foldl (fun z r => plus z powers[n]![if rev then (23-r)%23 else r]!) (vec fun _ => 0)
    let mut p := #[]
    let mut q := #[]
    for a in [:23] do
      for b in [:a+1] do
        let ab := product f v[a]! v[b]!
        p := p.push (vec fun j => dot ab (trace.extract j (j+23)))
        for c in [:b+1] do q := q.push (product f ab v[c]!)
    for j in [:tuples.size] do
      let t := tuples[j]!
      let z := dot p[pair t[0]! t[1]!]! q[triple t[2]! t[3]! t[4]!]!
      out := out.set! j (add out[j]! z)
  return out

/-- One-slot reductions for t d/dt. Verify the proposed quotient g=f/f'
by convolution, including the leading coefficient. -/
def rows (f g : Vec) : Option (Array (Array (Nat × Nat × Nat))) := do
  let mut fg := Array.replicate 45 0
  for j in [1:23] do
    for l in [:23] do
      let u := mul (mul j f[j]!) g[l]!
      fg := fg.set! (j+l-1) (add fg[j+l-1]! u)
  guard (fg == f ++ #[1] ++ Array.replicate 21 0)
  let mut table := #[#[]]
  for j in [1:23] do
    let mut p := Array.replicate 45 0
    for l in [:23] do p := p.set! (j+l-1) (mul j g[l]!)
    let (a,b) := divide f p
    let mut row := #[]
    for l in [:23] do
      if a[l]! != 0 || b[l]! != 0 then row := row.push (l,a[l]!,b[l]!)
    table := table.push row
  return table

def test (hs : Array Vec) (f g : Vec) (t : Nat) (rev : Bool) : Option Bool := do
  let table ← rows f g
  let mut cur ← moments (f.set! 0 (mul 22 t)) hs rev
  let mut prev := Array.replicate tuples.size 0
  for k in [:10] do
    let some inv := (Array.range 529).find? (fun x => mul x (mul (k+1) t) == 1)
      | return false
    let mut next := #[]
    for j in [:tuples.size] do
      let e := tuples[j]!
      let mut z := mul ((23-k)%23) cur[j]!
      for i in [:5] do
        for (l,a,b) in table[e[i]!]! do
          let r := rank ((e.set! i l).qsort (· > ·))
          z := add z (add (mul (add a (mul t b)) cur[r]!) (mul b prev[r]!))
      let v := mul inv z
      if v != 0 && e.foldl (· + ·) 0 < 23*(k+1) then return false
      next := next.push v
    prev := cur
    cur := next
  return true

def poly (l : List (Nat × Nat)) := l.foldl (fun a p => a.set! p.1 p.2) (vec fun _ => 0)

def verify (basis cycle : Vec) : Option Bool := do
  let hs ← blocks basis cycle
  guard (tuples.size == 80730)
  for j in [:tuples.size] do guard (rank tuples[j]! == j)
  guard (← test hs (poly [(9,5),(2,6)]) (poly [(15,22),(8,11),(1,12)]) 1 false)
  guard (← test hs (poly [(15,12),(13,16),(11,11),(9,16),(7,7),(5,11),(3,15),(1,3)])
    (poly [(9,17),(7,10),(5,5),(3,13),(1,1)]) 27 true)
  test hs (poly [(13,22),(8,5),(3,21)]) (poly [(11,7),(6,18),(1,8)]) 2 false

end M23.Native.Tail
