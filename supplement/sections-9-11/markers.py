"""Exact ground-subtree cutoff for parallel innermost S.
Theorem 9 and Figure 11, https://www.cs.ru.nl/~henk/BEKW.pdf
(Waldmann's classification, as numbered there; infinity = 38).
We encode the constructor rows as cases, derive the other applications
from the S equation, then check the entire finite model.
"""
from itertools import product
from functools import lru_cache
from star import Trees

INF=38

def algebra():
    d=[[INF]*39 for _ in range(39)]
    for i in range(38):
        d[0][i]={0:1,1:2,2:3,3:4,13:4,7:8,9:10,15:10,11:12,19:20,32:21,36:21}.get(
            i,5 if i in (4,8,10,12,14,16,17,18) else 6)
        d[1][i]={0:7,1:9,2:11,3:13,4:14,7:15,9:15,8:16,10:17,12:18,20:21,22:23}.get(i,i)
        g=i in (7,9,15)
        d[2][i]=(19,22,24)[i] if i<3 else (26 if g else 25) if i<29 else (
            30 if i==30 else 29 if i in (29,34,35) else 31)
        short=i in (2,3,7,9,11,13,15)
        for k,first in [(3,(27,28)),(4,(31,31)),(12,(37,31))]:
            d[k][i]=first[i] if i<2 else 29 if short or i in (19,32,36) else 30
        d[5][i]=29 if i==0 else 30
        d[6][i]=30
        for k,b in [(8,32),(10,36)]:
            d[k][i]=b+i if i<2 else (34 if k==8 else 35) if g else 30 if i==30 else 29
        d[20][i]=29 if short or i<2 else 30
        d[21][i]=29 if g or i<2 else 30
    change=True
    while change:
        change=False
        for x,y,z in product(range(38),repeat=3):
            p=d[d[0][x]][y]
            q=d[d[x][z]][d[y][z]]
            if q!=INF and d[p][z]==INF:
                d[p][z]=q
                change=True
    for x,y,z in product(range(39),repeat=3):
        assert d[d[d[0][x]][y]][z]==d[d[x][z]][d[y][z]]
    return d

D=algebra()

class Marker(Trees):
    @lru_cache(None)
    def state(self,t):
        if not t:return 0
        a,b=self.node[t]
        return D[self.state(a)][self.state(b)]
    @lru_cache(None)
    def leaves(self,t):
        if not t:return 1
        a,b=self.node[t]
        return self.leaves(a)+self.leaves(b)

    def open_sites(self,t,m):
        """True if some current application might later fire with < m leaves
        in its third operand. A conservative test suffices."""
        @lru_cache(None)
        def possible(v):
            if not v:return False
            a,b=self.node[v]
            return (self.arity[v]<0 and self.leaves(b)<m and
                    self.state(a)!=INF and self.state(b)!=INF) or possible(a) or possible(b)
        return possible(t)

    def prefix(self,t,m):
        while True:
            yield t
            if not self.open_sites(t,m):return
            t=self.tick(t)

    def small(self,t,m):
        todo=[t]
        done=set()
        while todo:
            u=todo.pop()
            if u in done:continue
            done.add(u)
            if u:todo.extend(self.node[u])
        return {u for u in done if self.leaves(u)<=m}

    def first(self,t,targets):
        if not targets:return None
        m=max(map(self.leaves,targets))
        for n,s in enumerate(self.prefix(t,m)):
            if self.small(s,m).intersection(targets):return n
        return None

def test():
    T=Marker()
    levels=[[],[0]]
    for n in range(2,12):
        levels.append([T.a(i,j) for k in range(1,n) for i in levels[k] for j in levels[n-k]])
    checked=endless=bound=0
    for row in levels:
        for t in row:
            endless+=T.state(t)==INF
            checked+=1
            earlier=set()
            for n,v in enumerate(T.prefix(t,7)):
                earlier.update(T.small(v,7))
            bound=max(bound,n)
            if T.state(t)!=INF:
                assert T.arity[v]>=0 or T.leaves(v)>7
            for _ in range(8):
                v=T.tick(v)
                assert T.small(v,7)<=earlier
    print('seeds',checked,'nonterminating',endless,'max stop tick',bound,'size bound 7')
    # All 39 states are reachable. This also allows comparing the model
    # to a published transition table without encoding a state permutation.
    reached={0}
    while True:
        r=reached|{D[i][j] for i in reached for j in reached}
        if r==reached:break
        reached=r
    assert reached==set(range(39))
    print('S equation checked on',39**3,'triples')
if __name__=='__main__':test()
