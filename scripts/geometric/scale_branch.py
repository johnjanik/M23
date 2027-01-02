"""Independent 23-adic jet test of the third-branch scaling, via check_models.py."""
from check_models import load,rat
p=23
K=23**4
# Arithmetic in Z[s]/(s^2+23,23^4), encoded a+K*b
def add(x,y):
    return (x%K+y%K)%K + K*((x//K+y//K)%K)
def mul(x,y):
    a,b=x%K,x//K
    c,d=y%K,y//K
    return (a*c-p*b*d)%K + K*((a*d+b*c)%K)
def scale(a,x):
    return a*(x%K)%K + K*(a*(x//K)%K)
def neg(x):
    return scale(-1,x)
def inv(x):
    a,b=x%K,x//K
    return scale(pow(a*a+p*b*b,-1,K),a+K*((-b)%K))
def reduce(t):
    return t.numerator*pow(t.denominator,-1,K)%K
def pair(a,b):
    return reduce(rat(a)) + K*reduce(rat(b))
def read():
    canonical=load("canonical_models")
    maps=load("degree23_maps")
    rec=next(r for r in maps["components"] if r["component"]=="degree_one")
    def coeff(t):
        x=t["degree_one_component"]
        return pair(x["rational_part"],x["sqrt_minus_23_part"])
    def curve(name):
        d=canonical[name]
        return [(m,coeff(c)) for m,c in zip(d['monomials'],d['coefficients'],strict=True)]
    def section(name):
        return [([i for i,m in enumerate(t["monomial"]) for _ in range(m)],
                pair(*t['coefficient_power_basis'])) for t in rec[name]]
    return [curve('quadric'),curve('petri_cubic'),section('denominator'),section('numerator')]
def evaluate(f,v,n,g=-1):
    answer=[0]*(n+1)
    for mon,c in f:
        if g>=0:
            c=scale(mon.count(g),c)
            if c==0:
                continue
            mon=list(mon)
            mon.remove(g)
        r=[c]+[0]*n
        for i in mon:
            if i==0:
                continue
            z=[0]*(n+1)
            for j,a in enumerate(r):
                for k,b in enumerate(v[i][:n+1-j]):
                    z[j+k]=add(z[j+k],mul(a,b))
            r=z
        answer=list(map(add,answer,r))
    return answer
def solve(matrix):
    A=[row[:] for row in matrix]
    for i in range(3):
        j=next(j for j in range(i,3) if A[j][i]%23)
        A[i],A[j]=A[j],A[i]
        a=inv(A[i][i])
        A[i]=[mul(a,x) for x in A[i]]
        for j in range(3):
            if j!=i:
                t=neg(A[j][i])
                A[j]=[add(x,mul(t,y)) for x,y in zip(A[j],A[i])]
    return [row[-1] for row in A]
def valuation(x):
    for j in range(8):
        if (x % K if j%2==0 else x//K) % (23**(j//2+1)):
            return j
    return 8
def main():
    n=13
    Q,C,D,N=read()
    v=[[z]+[0]*n for z in [1,9,18,17]]
    def jac():
        return [[evaluate(f,v,0,k)[0] for k in (1,2,3)] for f in [Q,C,D]]
    print("Jacobian mod 23",[[x%23 for x in row] for row in jac()])
    for j in range(n+1):
        for _ in range(4 if j==0 else 1):
            B=jac()
            for row,f in zip(B,[Q,C,D]):
                row.append(add(int(f is D and j==1),neg(evaluate(f,v,j)[j])))
            for k,t in enumerate(solve(B),1):
                v[k][j]=add(v[k][j],t)
    assert evaluate(Q,v,n)==evaluate(C,v,n)==[0]*(n+1)
    assert evaluate(D,v,n)==[0,1]+[0]*(n-1)
    a=evaluate(N,v,n)
    critical=[scale(i-1,x) for i,x in enumerate(a)]
    orders=list(map(valuation,critical))
    print("N'(0) mod 23",a[1]%23)
    print("s-adic orders of T*N'(T)-N(T) through degree",n,"(8 means at least 8)",orders)
    assert a[1]%23==7 and orders[:11]==[8,8,4,3,3,3,3,3,3,3,2]
    print('The jet forces a critical value of residue 7 by Weierstrass preparation (see notes/geometric-local-23.md).')
if __name__=="__main__":
    main()
