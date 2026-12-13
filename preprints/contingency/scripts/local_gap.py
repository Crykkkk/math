"""Exact 3-by-3 test for the three-row rectangle spectral bound.
Run uv run --with python-flint==0.9.0 python scripts/local_gap.py
No floating point eigensolvers. All arithmetic is over integers.
"""
from itertools import combinations_with_replacement
from math import lcm
from hashlib import sha256
from flint import fmpz_mat
import sys

def cases(b):
    # First two column sums a<=b, third at least b. Any row cap >=a+b
    # can be clipped to a+b. A zero row is treated separately in the text.
    for a in range(1,b+1):
        for r in combinations_with_replacement(range(1,a+b+1),3):
            if r[2]==a+b or sum(r)>=a+2*b:
                yield a,b,r

def schur(a,b,r):
    def columns(n):
        return [(i,j,n-i-j) for i in range(min(r[0],n)+1)
                for j in range(max(0,n-i-r[2]),min(n-i,r[1])+1)]
    X,Y=columns(a),columns(b)
    size=len(X)+len(Y)
    deg=[0]*size
    colors={}
    M=[[0]*size for _ in range(size)]
    for i,x in enumerate(X):
        for j,y in enumerate(Y,len(X)):
            z=tuple(t+u for t,u in zip(x,y))
            if any(t>u for t,u in zip(z,r)):continue
            colors.setdefault(z,[]).extend((i,j))
            M[i][j]=M[j][i]=-1
            deg[i]+=1
            deg[j]+=1
    assert min(deg)>0
    for i in range(size):
        M[i][i]=deg[i]
    # L is the graph Laplacian of compatible X,Y pairs. Each color z=x+y
    # is a matching, so the two lists of endpoints are disjoint without repeats.
    den=lcm(*(len(s)//2 for s in colors.values()))
    M=[[den*v for v in row] for row in M]
    for s in colors.values():
        assert len(s)==len(set(s))
        weight=den//(len(s)//2)
        for i in s:
            for j in s:
                M[i][j]-=weight
    assert all(sum(M[i])==-2*den*deg[i] for i in range(size))
    return M

def certify(M):
    # det(t I + M). One sign change bounds the number of negative eigenvalues.
    p=(-fmpz_mat(M)).charpoly().coeffs()[::-1]
    signs=[1 if x>0 else -1 for x in p if x]
    assert p[0]==1 and len(p)==len(M)+1
    assert signs==sorted(signs,reverse=True) and signs[-1]==-1
    return len(p)-len(signs),','.join(map(str,p))

def run(b):
    n=s=z=0
    h=sha256()
    for a,b,r in cases(b):
        M=schur(a,b,r)
        nullity,cs=certify(M)
        h.update(f'{a} {b} {r} {cs}\n'.encode('ascii'))
        n+=1
        s+=int(nullity>0)
        z=max(z,nullity)
    print(b,n,s,z,h.hexdigest(),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    print('second_sum cases singular max_nullity polynomial_sha256',flush=True)
    for b in range(1,1+int(sys.argv[1]) if len(sys.argv)>1 else 11):run(b)
