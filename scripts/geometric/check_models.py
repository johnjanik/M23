"""Reduce the pinned canonical equations, check singularities and compare Pointed.lean.

Usage: python3 check_models.py /path/to/frontier-math-m23-cover-investigation/data
A second argument can set the path to Pointed.lean. No third-party libraries.
"""
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit("Enable assertions")

HERE = Path(__file__).resolve().parent
DATA = Path(sys.argv[1]) if len(sys.argv)>1 else HERE/"ref"
LEAN = Path(sys.argv[2]) if len(sys.argv)>2 else HERE.parents[1]/"lean"/"M23"/"Geometric"/"Pointed.lean"
DIGESTS = {
    "algebra": "10052c4ccace3cbeae0af7a307f01b6fc38c0b07404e99dd457c698fba07538a",
    "canonical_models": "f1594e9e85f3b19927938be1fa391afdb8f4ccc5a3db3ea41a2b2ab426a8e2c4",
    "degree23_maps": "86cdbd314d01a9123aed0b6890fa4316b4303782b1d69563e020b6ede62a6c2a",
}


def load(stem):
    blob = (DATA/("hurwitz_"+stem+"_candidate.json")).read_bytes()
    assert sha256(blob).hexdigest() == DIGESTS[stem]
    return json.loads(blob)


def rat(record):
    if isinstance(record,dict):
        return Fraction(record["numerator"],record["denominator"])
    return Fraction(record)


def sextic_reduce(coeff):
    coeff = list(map(Fraction,coeff))
    while len(coeff)>6:
        n=coeff.pop()
        for i,t in enumerate([4,5,1,-3,-3,-1]):
            coeff[-6+i] -= t*n
    return (coeff+[Fraction(0)]*6)[:6]


class Number:
    """r(x)+s*q(x) in the explicit algebra, with s^2 = -23 and f(x) = 0."""
    def __init__(self,r=(0,),q=(0,)):
        self.r, self.q = sextic_reduce(r),sextic_reduce(q)

    def __add__(self,other):
        return Number([a+b for a,b in zip(self.r,other.r)],
                      [a+b for a,b in zip(self.q,other.q)])

    def __mul__(self,other):
        if not isinstance(other,Number):
            return Number([a*other for a in self.r],[a*other for a in self.q])
        r=[0]*11
        q=[0]*11
        for j,(a,b) in enumerate(zip(self.r,self.q)):
            for k,(x,y) in enumerate(zip(other.r,other.q)):
                r[j+k] += a*x-23*b*y
                q[j+k] += a*y+b*x
        return Number(r,q)

    def __eq__(self,other):
        return self.r == other.r and self.q == other.q


def powers(a):
    p=[Number([1])]
    for _ in range(12):
        p.append(p[-1]*a)
    return p


def evaluate(coeff,pows):
    coeff=list(coeff)
    assert len(coeff) <= len(pows)
    return sum((a*b for a,b in zip(pows,coeff)),Number())


def r23(a):
    return a.numerator*pow(a.denominator,-1,23)%23


def val23(coeff,x):
    return sum(x**j*t for j,t in enumerate(coeff)) % 23


def reduce_number(a,w):
    # s*q = -(23q)/s. Divide the reduction of 23q by m,
    # then use (m/s) mod the prime as the residue generator Y.
    p=list(map(r23,a.r))
    q=[r23(t*23) for t in a.q]
    m=[-320,-16,11,1]
    b=[0]*3
    for j in range(2,-1,-1):
        b[j]=q[j+3]%23
        for l,z in enumerate(m):
            q[j+l]-=b[j]*z
    assert all(v%23==0 for v in q)
    return val23(p,w)+23*(-val23(b,w)%23)


def integral_basis(record,canonical):
    weights=record["sextic_component"]["integral_basis_coordinates"]
    rows=canonical["integral_basis_power_coefficients"]
    assert len(weights)==len(rows)==12 and all(len(r)==12 for r in rows)
    return [sum(rat(x)*rat(t) for x,t in zip(weights,col)) for col in zip(*rows)]


def orient(canonical,algebra):
    # The absolute generator has two signs. Fix one by testing
    # the exact relative equation of the canonical coefficient J.
    roots = []
    sextic=next(q for q in algebra["exact_factors"] if len(q["coefficients_ascending"])==7)
    rel = [Number([rat(r["rational_part"])],[rat(r["sqrt_minus_23_part"])])
           for r in sextic["coefficients_ascending"]]
    for sign in [-1,1]:
        a=Number([1,Fraction(1,2),-Fraction(1,2)],
                 [Fraction(t*sign,46) for t in (4,-9,-1,2)])
        p=powers(a)
        assert evaluate(map(rat,canonical["absolute_field_polynomial_coefficients_ascending"]),p)==Number()
        assert canonical['quadric']['monomials'][6]==[1,3]
        J=evaluate(integral_basis(canonical['quadric']['coefficients'][6],canonical),p)
        if evaluate(rel,powers(J))==Number():
            roots.append((sign,p))
    assert len(roots)==1 and roots[0][0]==-1
    print("Absolute generator checked. The J equation selects the minus sign.")
    return roots[0][1]


def forms(w,canonical,maps,pows):
    branch = "sextic" if w else "degree_one"
    rec=next(r for r in maps["components"] if r["component"]==branch)
    def coeff(t):
        if w:
            return reduce_number(evaluate(integral_basis(t,canonical),pows),w)
        t=t["degree_one_component"]
        r23(rat(t["sqrt_minus_23_part"]))
        return r23(rat(t["rational_part"]))

    def val(t):
        seq=list(map(rat,t["coefficient_power_basis"]))
        if w:
            assert len(seq)==12
            return reduce_number(evaluate(seq,pows),w)
        assert len(seq)==2
        r23(seq[1])
        return r23(seq[0])

    def section(name):
        return {tuple(t["monomial"]):val(t) for t in rec[name]}

    def curve(name):
        table=canonical[name]
        return {tuple(m.count(i) for i in range(4)):coeff(v) for m,v in
                zip(table["monomials"],table["coefficients"],strict=True)}

    return curve('quadric'),curve('petri_cubic'),section('numerator'),section('normalized_denominator' if w else 'denominator')


def render(name,forms,pt,h,v,scale):
    # Compare the exact packed arrays byte for byte, including monomial order.
    lines=[f'def {name} : Chart where']
    for label,form in zip(['quad','cubic','num','den'], forms,strict=True):
        vals=[f"({a},[{','.join(str(i) for i,m in enumerate(ms) for _ in range(m))}])"
              for ms,a in form.items() if a]
        lines.append('  '+label+' := ['+',\n    '.join(', '.join(vals[j:j+4]) for j in range(0,len(vals),4))+']')
    lines.append(f'  point := !{pt}\n  scale := {scale}\n  ratio := {h}\n  inverse := {v}\n')
    return '\n'.join(lines)


@lru_cache(None)
def monomials(n,d):
    if n==1:
        return [(d,)]
    return [(j,*m) for j in range(d+1) for m in monomials(n-1,d-j)]


def verify_singular(sq,forms,points):
    """Bound the projective singular length and match truncated local lengths."""
    assert pow(sq,11,23)==22
    @lru_cache(None)
    def plus(a,b):
        return (a%23+b%23)%23+23*((a//23+b//23)%23)
    @lru_cache(None)
    def mul(a,b):
        r,s=a%23,a//23
        t,u=b%23,b//23
        return (r*t+sq*s*u)%23+23*((r*u+s*t)%23)
    @lru_cache(None)
    def inv(a):
        assert a
        return next(t for t in range(1,529) if mul(a,t)==1)
    def put(row,key,c):
        if c:
            z=plus(row.get(key,0),c)
            if z:
                row[key]=z
            else:
                del row[key]
    def addmul(r,s):
        return tuple(i+j for i,j in zip(r,s))
    def diff(f,i):
        return {tuple(d-int(j==i) for j,d in enumerate(m)):mul(c,m[i])
                for m,c in f.items() if m[i] and c}
    def multadd(out,f,g,s):
        for i,a in f.items():
            for j,b in g.items():
                put(out,addmul(i,j),mul(s,mul(a,b)))
    def rank(rows):
        basis={}
        for row in rows:
            while row:
                j=max(row)
                c=row[j]
                if j not in basis:
                    v=inv(c)
                    basis[j]={k:mul(a,v) for k,a in row.items()}
                    break
                neg=mul(22,c)
                for k,a in basis[j].items():
                    put(row,k,mul(neg,a))
        return len(basis)

    Q,C,_,_=forms
    gens=[Q,C]
    for i,j in combinations(range(4),2):
        minor={}
        multadd(minor,diff(Q,i),diff(C,j),1)
        multadd(minor,diff(Q,j),diff(C,i),22)
        if minor:
            gens.append(minor)
    def mac(d,kill_x0):
        for f in gens:
            s=sum(next(iter(f)))
            if s>d:
                continue
            for alpha in monomials(4,d-s):
                yield {addmul(alpha,m):c for m,c in f.items() if c}
        if kill_x0:
            for m in monomials(4,d):
                if m[0]:
                    yield {m:1}
    # If degree d modulo x0 is zero, every monomial reduces after setting
    # x0=1 to degree <d. The degree-d quotient surjects onto the affine algebra.
    for d in range(3,11):
        cap=len(monomials(4,d))
        if rank(mac(d,True))==cap:
            bound=cap-rank(mac(d,False))
            if bound==8:
                break
    else:
        raise AssertionError("No global length bound at the expected degrees")
    def translate(f,p):
        out={}
        for m,a in f.items():
            for alpha in product(*(range(i+1) for i in m[1:])):
                b=a
                for j,(deg,r) in enumerate(zip(m[1:],alpha)):
                    b=mul(b,comb(deg,r))
                    for _ in range(deg-r):
                        b=mul(b,p[1+j])
                put(out,alpha,b)
        return out
    def local(p):
        for f in gens:
            g=translate(f,p)
            assert not g.get((0,0,0))
            for degree in range(8):
                for n in monomials(3,degree):
                    yield {addmul(m,n):a for m,a in g.items() if sum(m)+degree<8}
    dims=[sum(len(monomials(3,j)) for j in range(8))-rank(local(p)) for p in points]
    assert sum(dims)==bound
    print("Projective length bound",bound,"at degree",d,"local quotient lengths",dims)
    return dims


def main():
    canonical=load('canonical_models')
    maps=load('degree23_maps')
    pows=orient(canonical,load('algebra'))
    src=LEAN.read_text()
    for name,w,pt,h,v in [
        ('zero',0,[1,11,10,22],11,19),
        ('five',5,[1,206,516,137],91,419),
        ('negEight',-8,[1,151,173,209],198,258),
    ]:
        vals=forms(w,canonical,maps,pows)
        assert render(name,vals,pt,h,v,1 if w else 7) in src
        print(name,"all four reduced forms match the Lean chart.")
        points=[pt] if w!=-8 else [pt,[1,383,75,62]]
        lengths=verify_singular(11 if w!=-8 else 5,vals,points)
        assert lengths==([8] if w!=-8 else [6,2])
    print("The distinguished singular point is the unique largest-length one in each chart.")
    print("The rational chart uses the scaling lambda mod 23 = 7, checked separately by scale_branch.py.")


if __name__=="__main__":
    main()
