from star import Trees
from tape import seed,Read
from itertools import product
import random

def ordinary(word,script):
    stacks={'L':[],'R':list(reversed(word))}
    out=[]
    for i,(d,w) in enumerate(script):
        s=stacks[d].pop() if stacks[d] else '0'
        stacks['L' if d=='R' else 'R'].append(w)
        out.append((s,i+1))
    return out

def commands(script):
    def move(i):
        if i==len(script):return None
        d,w=script[i]
        return d,lambda s:(w,i+1)
    return move

def explicit(rounds=36):
    T=Trees()
    start=seed(T,'01','10')
    raw=start
    a=Read(T.shape,'01','0')
    b=Read(T.view,'01','0')
    scripts=list(product(product('LR','01'),repeat=2))
    best=0
    for n in range(rounds):
        for s in scripts:
            m=commands(s)
            actual=list(a.trace(raw,0,m))
            lazy=list(b.trace((start,n),0,m))
            want=ordinary('10',s)
            assert actual==lazy==want[:len(actual)],(s,n,actual,lazy,want)
            best=max(best,len(actual))
        raw=T.tick(raw)
    print('explicit snapshots',n+1,'scripts',len(scripts),'longest trace',best,'DAG nodes',len(T.node))
    assert best>=1

def check():
    T=Trees()
    r=Read(T.view,'01','0')
    count=0
    for word in ('','0','1','01','1001'):
        start=seed(T,'01',word)
        for script in product(product('LR','01'),repeat=5):
            actual=list(r.trace((start,500),0,commands(script)))
            want=ordinary(word,script)
            assert actual==want,(word,script,actual,want)
            count+=1
    print(count,'five-step scripts checked')
    rng=random.Random(108)
    word='10011010'
    start=seed(T,'01',word)
    for i in range(24):
        script=[(rng.choice('LR'),rng.choice('01')) for _ in range(80)]
        want=ordinary(word,script)
        actual=list(r.trace((start,50000),0,commands(script)))
        assert actual==want,(word,script,actual,want)
    print(i+1,'long scripts checked',len(T.node),'DAG nodes')

if __name__=='__main__':
    import sys
    explicit(48 if '--large' in sys.argv else 36)
    check()
