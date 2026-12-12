"""Finite return tests with the normalization algebra used by markers.py."""
from markers import D,INF
from itertools import product

s=range(INF)
domains=[frozenset(i for i in s if row[i]!=INF) for row in D[:INF]]
assert all(x<=y or y<=x for x,y in product(domains,repeat=2))
print('distinct return domains by size',sorted(map(len,set(domains))))
def bracket(x):return D[0][x]
def pair(x,y):return D[bracket(x)][y]
def cell(i,x):return pair(bracket(i),bracket(x))
G=pair(1,1)
actions={pair(x,y) for x,y in product(s,repeat=2)}
tags={pair(a,G) for a in actions}
for _ in range(11):tags|={pair(0,i) for i in tags}
print('tag states',sorted(tags),'cell states',sorted({cell(i,x) for i,x in product(tags,s)}))
assert all(cell(i,x)==30 for i,x in product(tags,s))
def closure(R):
    while True:
        nextset=R|{D[i][j] for i in R for j in s}|{D[j][i] for i in R for j in s}
        if nextset==R:return R
        R=nextset
R=closure({30})-{INF}
print('normal carriers of a cell',sorted(R))
for x in sorted(R):
    print(x,[y for y in sorted(R) if D[x][y]!=INF])
assert R=={6,25,29,30}
assert all(D[i][j] in (30,INF) for i,j in product(R,repeat=2))
chain=[38,30,29,25,6]
for a in range(39):
    for row in ([D[a][i] for i in chain],[D[i][a] for i in chain]):
        assert all(i in chain for i in row)
        assert sorted(row,key=chain.index)==row,(a,row)
print('verified 78 monotone actions on',chain)
