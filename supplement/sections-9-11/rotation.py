"""A comparison rule S a b c -> (S a b c)(S b c a)."""
from functools import lru_cache
from itertools import product
from random import Random

S=()
def red(a,b,c):return (((S,a),b),c)
def args(t):
    row=[]
    while t:
        t,r=t
        row.append(r)
    return row[::-1] if len(row)==3 else None
def rotate(a,b,c):return red(a,b,c),red(b,c,a)

def evaluate(t,d):
    return d[evaluate(t[0],d)][evaluate(t[1],d)] if t else 0

def solve(t,d):
    def join(A,B):return {d[i][j] for i in A for j in B}
    @lru_cache(None)
    def states(t):
        if not t:return {0}
        abc=args(t)
        if not abc:return join(states(t[0]),states(t[1]))
        a,b,c=map(states,abc)
        sets=[join(join(join({0},i),j),k) for i,j,k in [(a,b,c),(b,c,a),(c,a,b)]]
        while True:
            more=[x|join(x,sets[(i+1)%3]) for i,x in enumerate(sets)]
            if more==sets:return sets[0]
            sets=more
    return states(t)

def tick(t):
    if not t:return t
    l,r=t
    a,b=tick(l),tick(r)
    if a!=l or b!=r:return a,b
    x=args(t)
    return rotate(*x) if x else t

def step(t):
    if t:
        l,r=t
        for a in step(l):yield a,r
        for b in step(r):yield l,b
        x=args(t)
        if x:yield rotate(*x)

def synchronous(t,d):
    # Mark the original innermost sites. Ordinary pairs are structural.
    cells=[]
    def mark(v):
        if not v:return None
        a,b=mark(v[0]),mark(v[1])
        xyz=args(v)
        if xyz and a is None and b is None:
            x,y,z=xyz
            cells.append(tuple(evaluate(red(*o),d) for o in [(x,y,z),(y,z,x),(z,x,y)]))
            return len(cells)-1
        if a is None and b is None:return None
        return a,b
    shape=mark(t)
    def state(v,m):
        if m is None:return evaluate(v,d)
        if isinstance(m,int):return cells[m][0]
        return d[state(v[0],m[0])][state(v[1],m[1])]
    seen={}
    values=[]
    while tuple(cells) not in seen:
        seen[tuple(cells)]=len(values)
        values.append(state(t,shape))
        cells=[(d[a][b],d[b][c],d[c][a]) for a,b,c in cells]
    return values,seen[tuple(cells)]

if __name__=='__main__':
    h=(S,S)
    p=red(S,h,S)
    starts=[S,h,p,(p,p),red(h,p,S),red(p,h,p)]
    rng=Random(91)
    cases=0
    for _ in range(60):
        d=[[rng.randrange(3) for _ in range(3)] for _ in range(3)]
        for t in starts:
            allowed=solve(t,d)
            seq,period=synchronous(t,d)
            assert set(seq)<=allowed
            v=t
            for k in range(8):
                idx=k if k<len(seq) else period+(k-period)%(len(seq)-period)
                assert seq[idx]==evaluate(v,d)
                v=tick(v)
            layer={t}
            for _ in range(4):
                layer={u for v in layer for u in step(v)}
                assert all(evaluate(v,d) in allowed for v in layer)
            cases+=1
    print(cases,'comparisons of predicted parallel states and bounded asynchronous inclusions')
