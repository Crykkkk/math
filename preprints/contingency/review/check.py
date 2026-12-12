"""Exact finite checks for the draft. Run with Python 3.9+ without -O."""
from itertools import product,combinations
from collections import Counter
from math import prod
from fractions import Fraction

def tables(r,c):
    if len(r)==1:
        if sum(c)==r[0]:
            yield c
        return
    for row in product(*(range(1+min(x,r[0])) for x in c)):
        if sum(row)!=r[0]:
            continue
        for rest in tables(r[1:],tuple(x-y for x,y in zip(c,row))):
            yield row+rest

def old_claims():
    assert len(list(tables((4,4),(4,4))))==5
    assert sum(x<=1 and y>=2 for x,y in product(range(5),repeat=2))==6
    v=Counter(x[0] for x in tables((1,10,10),(1,10,10)))
    assert v=={0:40,1:11} and 40**9>51**8
    print("KPC checks: 6 > 5 forced crossings, 40^9 > 51^8.")

def coupling():
    tests=0
    for a,b in product(range(33),repeat=2):
        for s in range(a+b):
            x,y=[range(max(0,t-b),1+min(t,a)) for t in (s,s+1)]
            # Use all atoms of a common refinement of the two quantile intervals.
            for i in range(len(x)*len(y)):
                delta=y[i//len(x)]-x[i//len(y)]
                assert delta in (0,1) and 1-delta in (0,1)
                tests+=1
    print(tests,"quantile subintervals, all neighboring sums, capacities 0 through 32.")

def basis():
    count=0
    for m,n,lim in [(2,3,4),(3,3,2),(3,4,1)]:
        h=(m-1)*(n-1)
        cells=list(range(m*n))
        rects=[]
        for i,j in combinations(range(m),2):
            for k,l in combinations(range(n),2):
                pos=(i*n+k,i*n+l,j*n+k,j*n+l)
                rects.append((pos,[Fraction((z==pos[0])+(z==pos[3])-(z==pos[1])-(z==pos[2])) for z in cells]))
        for x in product(range(lim+1),repeat=m*n):
            r=[sum(x[j*n:(j+1)*n]) for j in range(m)]
            c=[sum(x[j::n]) for j in range(n)]
            if max(r)!=r[-1] or max(c)!=c[-1]:continue
            s=[min(a,b)+1 for a in r for b in c]
            free=prod(s[i*n+j] for i in range(m-1) for j in range(n-1))
            lengths=[1+min(x[a],x[d])+min(x[b],x[e]) for (a,b,e,d),_ in rects]
            rows={}
            chosen=1
            for t in sorted(range(len(rects)),key=lambda t:-lengths[t]):
                v=rects[t][1][:]
                for k,w in rows.items():
                    if v[k]:v=[a-v[k]*b for a,b in zip(v,w)]
                if any(v):
                    k=next(k for k,val in enumerate(v) if val)
                    rows[k]=[a/v[k] for a in v]
                    chosen*=lengths[t]
                if len(rows)==h:break
            assert len(rows)==h
            assert free*prod(1+y for y in x)**4 <= chosen*prod(s)**4
            count+=1
    print(count,"tables pass the product version of the basis inequality.")

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O.")
    old_claims()
    coupling()
    basis()
