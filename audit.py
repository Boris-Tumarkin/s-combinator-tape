"""Cross-check bottom-up acceptance on actual S trees, including long paths.
For the sparse check, the probe only decides which branches to expand.
Every change of tree uses the S rule at an innermost position.
"""
from star import Trees
from tape import seed,Read
from automaton import Automaton
from demo import compile_tm,addition,decode

def whole():
    T=Trees()
    def machine(sought):
        def move(q):
            if q=='done':return None
            return 'R',lambda s: ('1','done' if s==sought else 'wait')
        return move
    automata=[Automaton('01','0',['wait','done'],machine(s),'wait') for s in '01']
    stream=[seed(T,'01',s) for s in ['0','1']]
    first=[None,None]
    for n in range(35):
        for i,t in enumerate(stream):
            for j,d in enumerate(automata):
                yes=d.accepts(T,t)
                decoded=list(Read(T.shape,'01','0').trace(t,'wait',machine(str(j))))
                assert yes==bool(decoded and decoded[-1][1]=='done')
                if yes:
                    assert i==j
                    if first[i] is None:first[i]=n
                elif i==j:assert first[i] is None
        stream=[T.tick(t) for t in stream]
    assert None not in first
    print('Complete parallel trees, first hits',first,'opposite tests never accepted in 35 ticks')

def sparse(T,start,age,table):
    seen=set()
    def probe(h):
        seen.add(h)
        return T.view(h)
    done,result=decode(table,'scan','01_','_',probe,(start,age))
    realized={}
    # Child handles have smaller age, or equal age and a lower topological id.
    for original,time in sorted(seen,key=lambda pair:(pair[1],pair[0])):
        t,n=initial=original,time
        while T.arity[t]<0:
            l,r=T.node[t]
            al,ar=T.finish(l,n),T.finish(r,n)
            # Independently realize each requested finite return by rewriting.
            def advance(x,a):
                if a is None:
                    if (x,n) in seen:assert (x,n) in realized
                    return realized.get((x,n),x)
                for _ in range(a[1]):x=T.tick(x)
                assert T.arity[x]>=0 and x==a[0]
                return x
            left,right=advance(l,al),advance(r,ar)
            t=T.a(left,right)
            if al is None or ar is None or T.arity[t]>=0:break
            k=max(al[1],ar[1])
            if k==n:break
            assert n>k and T.arity[left]==2 and T.arity[right]>=0
            t=T.contract(left,right)
            n-=k+1
        assert T.shape(t)[0]==T.view(initial)[0]
        realized[initial]=t
    raw=realized[start,age]
    assert decode(table,'scan','01_','_',T.shape,raw)==(done,result)
    return raw,done,result

def trials():
    T=Trees()
    table=addition()
    states,move=compile_tm(table)
    detector=Automaton('01_','_',states,move,('scan',0))
    passed=0
    for x in (0,1,2,5,7,11,42,255,2026):
        word=bin(x)[2:]
        seedterm=seed(T,'01_',word)
        for age in [30,120,350,750,1800,10000]:
            raw,halt,out=sparse(T,seedterm,age,table)
            assert detector.accepts(T,raw)==halt
            assert bin(x+1)[2:].startswith(out)
            if halt:assert out==bin(x+1)[2:]
            passed+=int(halt)
        assert halt
    print('54 sparse innermost reducts verified,',passed,'positive,',54-passed,'negative')

if __name__=='__main__':
    whole()
    trials()
