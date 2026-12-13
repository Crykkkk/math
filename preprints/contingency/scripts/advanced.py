"""Finite regression checks for the new proofs. Python >=3.9, standard library.
Use --all for the largest threshold masks. Do not run with -O.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
import sys
from check import tables


def thresholds(p,q):
    # Reconstruct the charges in the proof. The mask has no isolated vertices.
    tested=0
    K=F(2*(p-1),p)
    for mask in range(1<<(p*q)):
        rows=[{a for a in range(q) if mask>>(i*q+a)&1} for i in range(p)]
        if not all(rows) or len(set().union(*rows))<q:
            continue
        deg=Counter(j for row in rows for j in row)
        beta=[F(1,p)*(1+F(p-1,deg[c])) for c in range(q)]
        pivot_loss=0
        rects=Counter()
        by_missing=Counter()
        awake=0
        for i,j in combinations(range(p),2):
            A,B=rows[i],rows[j]
            overlap=A&B
            pivot_loss+=q-1-max(0,len(overlap)-1)
            for c in A^B:
                by_missing[j if c in A else i,c]+=beta[c]
            awake+=len(A-B)*len(B-A)+len(overlap)*len(A^B)
            if overlap:
                for c in A^B:
                    rects[(i,j,min(overlap),c)]=beta[c]
            else:
                shift=F(2,p*(len(A)+len(B)))
                for a in A:
                    for b in B:
                        rects[(i,j,a,b)]=(beta[a]-shift)/len(B)+(beta[b]-shift)/len(A)
        delta=F(2,p)*pivot_loss
        assert sum(rects.values())==delta
        assert max(by_missing.values(),default=0)<=2
        assert max(rects.values(),default=0)<=K and min(rects.values(),default=0)>=0
        assert (delta==K*awake)==(not awake or (p==q and all(len(r)==1 for r in rows)))
        tested+=1
    return tested


def margins(x,m,n):
    return tuple(sum(x[i*n:(i+1)*n]) for i in range(m)),tuple(sum(x[j::n]) for j in range(n))


def points(r,c):
    m,n=len(r),len(c)
    T=list(tables(r,c))
    counts=[len({x[i*n:(i+1)*n] for x in T}) for i in range(m)]
    k=min(m,n)
    for x in T:
        ray=[1]*m
        P=1
        for i,j in combinations(range(m),2):
            for a,b in combinations(range(n),2):
                l=1+min(x[i*n+a],x[j*n+b])+min(x[i*n+b],x[j*n+a])
                ray[i]*=l
                ray[j]*=l
                P*=l
        assert all(a<=b for a,b in zip(counts,ray))
        assert len(T)**k<=P**(2*k-2)
    return len(T)


def partial(r,c,R,C,tally):
    m,n=len(r),len(c)
    N=m*n
    U=max(R,C,2)
    block={i*n+j for i in range(m) for j in range(n) if r[i]>=R and c[j]>=C}
    small=sorted(set(range(N))-block)
    if not small:return
    S=set(small)
    def upd(x,*pairs):
        z=list(x)
        for i,w in pairs:z[i]+=w
        return tuple(z)
    groups=defaultdict(list)
    def project(x):return tuple(x[i] if i in S else 0 for i in range(N))
    for x in tables(r,c):
        groups[project(x)].append(x)
    tot=sum(map(len,groups.values()))
    # A reverse repair enumerates all positive profiles with their exact weights.
    wt=Counter()
    repair={}
    zchild=Counter()
    mom=Counter()
    for z,grp in groups.items():
        wt[z,z]=len(grp)
        repair[z,z]=z
        for si,s in enumerate(small):
            prefix=(s,tuple(z[j] for j in small[:si]))
            zchild[prefix,z[s]]+=len(grp)
            for t in small:
                if t==s:continue
                v=t//n*n+s%n
                num=sum(x[v]>0 for x in grp)
                if not num:continue
                a=upd(z,(v,-1)) if v in S else z
                x,q=upd(a,(t,1)),upd(a,(s,1))
                assert min(x+q)>=0 and max(x+q)<=U and (x,q) not in wt
                wt[x,q]=num
                repair[x,q]=z
                if t>s:
                    assert tuple(x[h] for h in small[:si])==prefix[1]
                    mom[prefix,x[s]+1]+=x[t]*(U+1-x[t])*num
    # Build cliques from positive profiles without enumerating the ambient box.
    displays=defaultdict(list)
    for x,q in wt:
        for t in small:
            for theta in (0,1):
                if (theta and x[t]>=U) or (not theta and q[t]==0):continue
                a=upd(x,(t,1)) if theta else x
                b=upd(q,(t,-1)) if not theta else q
                dif=[i for i in small if a[i]!=b[i]]
                if len(dif)!=1 or dif[0]>t:continue
                s=dif[0]
                assert a[s]==b[s]+1
                displays[s,a].append((t,theta,x,q))
    seen=set()
    for (s,a),nodes in displays.items():
        def corrected(node):
            t,theta,x,q=node
            v=s//n*n+t%n
            h=upd(a,(s,-1),(t,-theta),(v,int(v in S)))
            assert h==repair[x,q]
            return h
        for X,Y in combinations(nodes,2):
            edge=frozenset((X[2:],Y[2:]))
            assert edge not in seen
            seen.add(edge)
            z,w=corrected(X),corrected(Y)
            if sum(z)<sum(w):z,w=w,z
            alpha=sum(abs(zi-wi) for zi,wi in zip(z,w))
            assert alpha<=4
            dr,dc=margins(tuple(zi-wi for zi,wi in zip(z,w)),m,n)
            # dr, dc are changes to the residual margins on the block.
            assert min(dr+dc)>=-1 and sum(v<0 for v in dr+dc)<=1
            delta=sum(dr)
            assert delta==sum(dc)>=0
            assert sum(map(abs,dr+dc))+delta<=alpha
            for start in groups[z]:
                # Check reachability independently of the displacement rule.
                distance=min(sum(abs(u-v) for u,v in zip(start,end)) for end in groups[w])
                assert distance<=2*alpha
                tally['lift starts']+=1
                tally['max distance']=max(distance,tally['max distance'])
            tally['clique edges']+=1
            tally['B deletion needed']+=int(any(x<0 for x in dr+dc))
    for key,l in zchild:
        a,b=zchild[key,l-1],zchild[key,l]
        if not a or not b:continue
        C0,C1,C2=(mom[key,l+h] for h in [-1,0,1])
        # Clear denominators in the retained resistance R_l and moment cap.
        assert a*b*(a+b+2*C1)-C0*b*b-C2*a*a>=0
        assert 4*C1<=len(small)*(U+1)**2*max(a,b)
        tally['positive cuts']+=1
    tally['profiles']+=len(wt)
    tally['decompositions']+=1
    tally['proper blocks']+=int(len(block)>1 and len(groups)>1 and tot>len(groups))


def compositions(s,m):
    if m==1:
        if s>0:yield (s,)
        return
    for a in range(1,s-m+2):
        for r in compositions(s-a,m-1):
            yield (a,)+r


def run(big):
    for p,q in [(3,2),(3,3),(3,4)]+([(3,5),(4,4),(5,3)] if big else []):
        print('threshold masks',p,q,thresholds(p,q),flush=True)
    tally=Counter()
    for N in range(3,8 if big else 7):
        for r,c in product(compositions(N,3),repeat=2):
            tally['atoms']+=points(r,c)
            for R,C in [(2,2),(3,2),(2,3),(N+1,N+1)]:
                partial(r,c,R,C,tally)
    for r,c in [((1,3,4),(1,3,4)),((2,3,4),(3,2,1,3)),((2,4,4),(4,5,1)),((1,2,1,3),(2,3,2)),((1,2,1,4),(1,1,3,3)),((5,5,5),(5,5,5))]:
        tally['atoms']+=points(r,c)
        for R,C in [(2,2),(3,2),(3,4),(4,3),(6,6)]:
            partial(r,c,R,C,tally)
    print(dict(tally))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Please run without -O')
    run('--all' in sys.argv)
