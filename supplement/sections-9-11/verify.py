from machines import increment,drift,switch
from inline import Compile,SLOTS
from paths import reader_path,paths,witness
from test_inline import sparse
from decode import decode
from itertools import product
from local_checks import example
from dfa import START,step

def reference(c,machine,word):
    _,_,table,q,halt=machine
    tape=dict(enumerate(word))
    i=0
    for _ in range(1000):
        if q==halt:
            return c.state[q],c.r,{n-i:c.data[s] for n,s in tape.items() if s!=c.blank}
        tape[i],d,q=table[q,tape.get(i,c.blank)]
        i+=1 if d=='R' else -1
    raise ValueError('unexpected positive')

def verify(machine,words,age):
    c=Compile(*machine)
    T=c.T
    positive=0
    for word in words:
        seed=c.seed(word)
        verdict,events,t=sparse(T,seed,age)
        path=reader_path(T,t)
        assert list(paths(T,t))==([] if path is None else [path])
        if not verdict:
            assert path is None
            assert not list(paths(T,t,True))
        else:
            ref=reference(c,machine,word)
            assert decode(T,t,path)==ref
            raw=witness(T,seed,path)
            assert list(paths(T,raw,True))==[path]
            assert decode(T,raw,path)==ref
            positive+=1
        T.view.cache_clear()
        T.finish.cache_clear()
        T.tick.cache_clear()
    print('inputs',len(words),'accepting paths, guarded witnesses and decoded tapes',positive,flush=True)
    return positive

if __name__=='__main__':
    words=[''.join(p) for n in range(5) for p in product('01',repeat=n)]
    for machine,age,n in [(increment,32768,31),(drift,4096,0),(switch,4096,15)]:
        print(machine.__name__,flush=True)
        assert verify(machine(),words,age)==n
    # Halt at entry, one-bit and three-bit data alphabets.
    for alpha in ['_1','_0123456']:
        assert verify((['done'],alpha,{},'done','done'),['','1','11'],512)==3
