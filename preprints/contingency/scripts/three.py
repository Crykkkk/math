"""Exact arithmetic for the nested-quantile comparison in the three-row proof.
Uses only Python's standard library. Finite checks do not prove the theorem.
"""
from itertools import combinations_with_replacement
from fractions import Fraction as F
from collections import Counter
import sys

def conv(caps):
    t=[1]
    for n in caps:
        out=[0]*(len(t)+n)
        for i,x in enumerate(t):
            for j in range(n+1):
                out[i+j]+=x
        t=out
    return t

def pairs(u,v):
    # Integer common refinement of two discrete inverse CDFs.
    r,s=sum(u),sum(v)
    i=j=0; p=u[0]*s; q=v[0]*r
    while i<len(u) and j<len(v):
        mass=min(p,q)
        if mass: yield i,j,mass
        p-=mass; q-=mass
        if not p:
            i+=1
            if i<len(u):p=u[i]*s
        if not q:
            j+=1
            if j<len(v):q=v[j]*r

def verify(a,K,caps,b,tally):
    t=conv(caps)
    T=[t[b-s] if 0<=b-s<len(t) else 0 for s in range(a+K)]
    A=[T[k:k+a+1] for k in range(K)]
    B=[T[k:k+a] for k in range(K+1)]
    U,V=[list(map(sum,R)) for R in [A,B]]
    X,Y=sum(U),sum(V)
    assert X>=Y>0 and X*a<=Y*(a+1)
    seenA=Counter(); seenB=Counter()
    G=Counter(); jumps=Counter()
    for k,l,m in pairs(U,V):
        assert k<=l<=k+1
        if l==k+1:jumps[k]+=m
        for i,j,n in pairs(A[k],B[l]):
            mass=F(m*n,U[k]*V[l])
            assert j<=i<=j+1 and abs(i+k-j-l)<=1
            seenA[k,i]+=mass
            seenB[l,j]+=mass
            if i+k==j+l:G[k]+=mass
            tally['joint atoms']+=1
    assert all(seenA[k,j]==w*Y for k,row in enumerate(A) for j,w in enumerate(row))
    assert all(seenB[k,j]==w*X for k,row in enumerate(B) for j,w in enumerate(row))
    assert sum(G.values())*100>=X*Y
    for k,u in enumerate(U):
        if not u:continue
        p=F(jumps[k],u*Y); top=F(A[k][-1],u); bottom=F(A[k][0],u)
        g=G[k]/(u*Y)
        assert g>=(1-p)*(1-top)**a+p*(1-bottom)**a
        high=2*(a+1)*top>3
        low=2*(a+1)*bottom>3
        if high:
            assert bottom*(a+1)<=1
            assert p*3>=min(1,F(k+1,a+1))
        if low:
            assert top*(a+1)<=1
            assert (1-p)*3>=min(1,F(K-k,a+1))
        if (high and 4*(k+1)<a+1) or (low and 4*(K-k)<a+1):
            d=a//2
            z=k+d if high else k-d
            assert 4*min(z+1,K-z)>=a+1
            assert (sum(A[k][d:]) if high else sum(A[k][:a-d+1]))*2>=u
            assert U[z]*2>=u
            tally['exceptional indices']+=1
        else:assert g*50>=1
        tally['positive layers']+=1
    tally['channels']+=1

def run(big):
    z=Counter()
    for length in range(4 if big else 3):
        for caps in combinations_with_replacement(range(1,5 if big else 4),length):
            for K in range(1,10 if big else 6):
                for a in range(1,K+1):
                    for b in range(a+K+sum(caps)):
                        verify(a,K,caps,b,z)
    print(dict(z))
if __name__=='__main__':
    if not __debug__:raise RuntimeError("Run without -O")
    run('--all' in sys.argv)
