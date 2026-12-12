from machines import increment,switch,drift,Compile
from test_run import replay,sparse
from decode import final,arg0
from marker import compare
from readout import Read
from inline import SLOTS
from itertools import product

def reference(c,machine,word):
    _,_,table,q,halt=machine
    tape=dict(enumerate(word))
    i=0
    for _ in range(500):
        if q==halt:
            return c.state[q],c.r,sorted((n-i,c.data[s]) for n,s in tape.items() if s!=c.blank)
        tape[i],d,q=table[q,tape.get(i,c.blank)]
        i+=1 if d=='R' else -1
    raise ValueError('unexpected positive')

def check(machine,word,age,expected):
    c=Compile(*machine)
    T=c.T
    seed=c.seed(word)
    # Literal complete trees and recovery of the initial X.
    v=seed
    for n in range(13):
        if n:assert arg0(T,v)==T.node[seed][1]
        a,b=[],[]
        assert Read(T.shape).run(v,a.append)==Read(T.view).run((seed,n),b.append) and a==b
        v=T.tick(v)
    yes,events,raw=sparse(T,seed,age)
    compare(T,raw)
    assert yes==expected
    ok,out=replay(c,machine,word,events)
    assert ok==yes
    assert final(T,raw)==(reference(c,machine,word) if yes else None)
    print('input',word or '(empty)','budget',age,'accept',yes,'crossings',
          sum(type(i)==int for i in events),'output',out or '-',flush=True)
    T.view.cache_clear()
    T.finish.cache_clear()
    T.tick.cache_clear()
if __name__=='__main__':
    for a in ['_1','_0123456']:
        for w in ['','11']:check((['halt'],a,{},'halt','halt'),w,2048,True)
    check(switch(),'1',8192,True)
    check(switch(),'0',4096,False)
    check(drift(),'11',4096,False)
    check(increment(),'0',262144,True)
    check(increment(),'11',262144,True)
