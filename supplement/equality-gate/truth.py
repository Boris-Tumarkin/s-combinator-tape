"""Independent raw binary-tree test. No algebra, simulator or machine imports."""
from functools import lru_cache
from itertools import product

S=()
def h(x):return S,x
def p(x,y):return h(x),y
def d(x):return p(S,x)
G=p(h(S),h(S))
K=p(h(G),h(G))
O=(p(h(K),S),p(G,G))
def packet(z):return p(d(h(z)),p(z,d(h(z))))
@lru_cache(None)
def normal(t):
    if not t:return True
    l,r=t
    return normal(l) and normal(r) and (not l or not l[0])
def children(t):
    if normal(t):return
    l,r=t
    if normal(l) and normal(r):
        (_,u),v=l
        yield ((u,r),(v,r))
    else:
        for a in children(l):yield (a,r)
        for b in children(r):yield (l,b)
@lru_cache(None)
def head(t):
    if not t:return '-'
    l,r=t
    return (('F' if not normal(r) else 'L') if not normal(l) else
            ('R' if not normal(r) else '-'))
def follow(t,w):
    for k in w:
        if head(t)!=('F' if k in '01' else k.upper()):return
        t=t[int(k in '1r')]
    return t

def test(i,j):
    # The token is an ordinary normal pair with two distinct sealed children.
    X=d(d(d(O[1])))
    C=p(d(K),O[1])
    T=p(C,X)
    W=(p(G,h(T)),h(T))[j]
    Y=(d(p(T,h(W))),packet(T))[j]
    target=T,Y
    init=O[i],W
    @lru_cache(None)
    def exposed(t):
        return bool(t and (t[0]==T or t[0]==C or exposed(t[0]) or exposed(t[1])))
    @lru_cache(None)
    def found(t):
        return bool(t and (t==target or found(t[0]) or found(t[1])))
    seen=set()
    frontier={init}
    hits=0
    bound=60 if i!=j else 32
    for n in range(bound+1):
        later=set()
        for t in frontier:
            if t in seen:continue
            seen.add(t)
            paths=[f for w in ('1rllrl','rl') if (f:=follow(t,w)) is not None]
            if i==j and found(t):
                # The active child may outrun the sibling that stabilizes a label.
                assert not paths or paths==[target]
                assert next(children(target))==((C,Y),(X,Y))
                hits+=1
                continue
            assert not paths and not exposed(t),(i,j,n,head(t))
            if n==bound:continue  # one can starve the match by reducing only the trap
            successors=set(children(t))
            assert successors
            later.update(successors)
        frontier=later
        if not frontier:break
    assert bool(hits)==(i==j)
    print('stored',i,'offer',j,'distinct trees',len(seen),
          'last depth',n,'target reached',bool(hits))

if __name__=='__main__':
    for i,j in product(range(2),repeat=2):test(i,j)
