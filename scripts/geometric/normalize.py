"""Polynomial certificates of the three pointed special-fibre normalizations.

Run with the data/ directory of the pinned Le Lay repository as first argument.
The polynomials were found by interpolation and are checked by coefficient
identities. Interpolation is not part of the verification.
"""
from check_models import (DIGESTS, load, orient, forms, reduce_number, integral_basis,
                          evaluate, r23, rat)
from functools import lru_cache

DIGESTS["marked_points"]="129fb6c72262ddd14b18dd034d94f662cdf36de7e0eb432a725dcfc1283f0185"

# Four polynomials of degree at most six, written in ascending order.
# a+23*b packs a+b*Y as in Pointed.lean.
PARAM = {
    0: [[3,20,9,9,15,13,4],[0,4,1,16,12,1,2],
        [0,0,13,8,12,14,2],[0,0,0,2,4,15,1]],
    5: [[320,255,171,258,506,526,304],[0,449,493,309,107,335,411],
        [0,0,233,408,429,516,519],[0,0,0,482,489,310,1]],
    -8: [[166,280,377,414,130,297,502],[0,464,168,137,412,237,310],
         [0,0,287,76,478,418,521],[0,0,0,305,269,330,1]],
}


def check(w,models,mark):
    sq = 5 if w==-8 else 11
    coordinates=PARAM[w]
    assert all(len(p)==7 for p in coordinates)
    assert coordinates[3][6]==1
    def plus(a,b):
        return (a%23+b%23)%23+23*((a//23+b//23)%23)
    @lru_cache(None)
    def mul(a,b):
        r,s=a%23,a//23
        t,u=b%23,b//23
        return (r*t+sq*s*u)%23+23*((r*u+s*t)%23)
    def inv(a):
        return next(t for t in range(1,529) if mul(a,t)==1)
    def trim(p):
        while p and p[-1]==0:
            p.pop()
        return p
    def remainder(p,q):
        p=p[:]
        while len(p)>=len(q):
            r=mul(22,mul(p[-1],inv(q[-1])))
            for k,c in enumerate(q):
                j=len(p)-len(q)+k
                p[j]=plus(p[j],mul(r,c))
            trim(p)
        return p
    def product(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j]=plus(c[i+j],mul(x,y))
        return c
    def pullback(form):
        result=[0]*31
        for mon,coeff in form.items():
            p=[coeff]
            for j,d in enumerate(mon):
                for _ in range(d):
                    p=product(p,coordinates[j])
            for j,t in enumerate(p):
                result[j]=plus(result[j],t)
        return trim(result)
    def at(t):
        values=[]
        for p in coordinates:
            y=0
            for c in reversed(p):
                y=plus(mul(t,y),c)
            values.append(y)
        return values
    def agrees(a,b):
        return b[0]==1 and a[0]!=0 and a==[mul(a[0],v) for v in b]

    # No common zero on the affine chart. At infinity P_3 has leading term 1.
    g=coordinates[0]
    for p in coordinates[1:]:
        h=p
        while h:
            g,h=h,remainder(g,h)
    assert len(g)==1
    Q,C,N,D=map(pullback,models)
    assert not Q and not C
    assert len(D)==8 and N==[0]*23+[mul(7 if w==0 else 1,c) for c in D]
    assert agrees(at(0),mark[0])
    assert agrees([p[6] for p in coordinates],mark[1])
    points={
        0: [(22,[1,11,10,22])],
        5: [(23*18,[1,206,516,137])],
        -8:[(11+23,[1,151,173,209]),(1,[1,383,75,62])],
    }
    for t,p in points[w]:
        assert agrees(at(t),p)
    print("Chart",w,"base-point-free sextics, Q=C=0, N=t^23*D_norm, both marks and all singular positions verified")


def main():
    can=load('canonical_models')
    maps=load('degree23_maps')
    marked=load("marked_points")
    pows=orient(can,load("algebra"))
    assert marked["b_coordinates"]==[1,0,0,0]
    for w in (0,5,-8):
        if w:
            def coeff(row):
                return reduce_number(evaluate(integral_basis({"sextic_component":row},can),pows),w)
            c=[coeff(r) for r in marked["c_coordinates"]["sextic_component"]]
        else:
            def value(r):
                r23(rat(r['sqrt_minus_23_part']))
                return r23(rat(r['rational_part']))
            c=[value(r) for r in marked["c_coordinates"]["degree_one_component"]]
        check(w,forms(w,can,maps,pows),[marked['b_coordinates'],c])


if __name__=="__main__":
    main()
