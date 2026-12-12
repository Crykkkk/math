"""Cross-check the finite spectral certificate via a different enumeration
and fraction-free positive definiteness. Requires python-flint 0.9.0.
"""
import sys
from math import lcm
from itertools import combinations_with_replacement
from flint import fmpz_mat

def vectors(t, caps):
    x,y,z=caps
    for i in range(min(x,t)+1):
        for j in range(max(0,t-i-z),min(y,t-i)+1):
            yield (i,j,t-i-j)

def pivots(a,b,r):
    # First enumerate the level a+b. Split each point independently.
    S=[]
    nx={}; ny={}
    for z in vectors(a+b,r):
        pairs=[]
        for x in vectors(a,z):
            y=tuple(s-t for s,t in zip(z,x))
            pairs.append((nx.setdefault(x,len(nx)),ny.setdefault(y,len(ny))))
        S.append(pairs)
    m,n=len(nx),len(nx)+len(ny)
    M=[[0]*n for _ in range(n)]
    degree=[0]*n
    D=lcm(*(len(pairs) for pairs in S))
    N=sum(map(len,S))
    for pairs in S:
        ids=[]
        for i,j in pairs:
            j+=m
            M[i][i]+=D
            M[j][j]+=D
            M[i][j]-=D
            M[j][i]-=D
            degree[i]+=1
            degree[j]+=1
            ids += [i,j]
        for i in ids:
            for j in ids:
                M[i][j]-=D//len(pairs)
    # S*1=-2d, so adding d*d^t/N annihilates the constant. Drop one vertex.
    C=fmpz_mat([[N*u+D*p*q for u,q in zip(row[:-1],degree[:-1])]
        for row,p in zip(M[:-1],degree[:-1])])
    assert C==C.transpose()
    h=n-1
    P,L,B,U=C.fflu()
    if U[h-1,h-1]==0 or any(P[i,i]!=1 for i in range(h)):
        # The first rank rows of P*C span the row space. Positive
        # definiteness of the corresponding principal block suffices.
        rank=C.rank()
        idx=[next(j for j in range(h) if P[i,j]) for i in range(rank)]
        A=fmpz_mat([[C[i,j] for j in idx] for i in idx])
        P,L,B,U=A.fflu()
    else:rank=h
    assert all(P[i,i]==1 and B[i,i]>0 and U[i,i]>0 for i in range(rank))
    assert L.transpose()==U
    return h-rank

def run(b):
    cnt=s=z=0
    for a in range(1,b+1):
        for r in combinations_with_replacement(range(1,a+b+1),3):
            if max(r)<a+b and sum(r)-a-b<b:continue
            v=pivots(a,b,r)
            cnt+=1
            s+=v>0
            z=max(v,z)
    print(b,cnt,s,z,flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    for b in range(1,1+int(sys.argv[1]) if len(sys.argv)>1 else 11):run(b)
