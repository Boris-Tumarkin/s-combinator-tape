"""Adversarial replay. The reference TM and Python stacks are test oracles only."""
from itertools import product
from machines import increment, drift, switch, Compile
from inline import measure,flip
from readout import Read
from intervals import audit

def replay(c,machine,word,events):
    _,_,table,q,halt=machine
    stacks={'L':[], 'R':list(reversed(c.state[q]+c.data[c.blank]
                                       if not word else ''.join(
        ('0'*c.k if j else c.state[q])+c.data[s] for j,s in enumerate(word))))}
    tape=dict(enumerate(word))
    head=0
    gap=0
    orient='R'
    block=c.k+c.r
    output=''
    crossed=0
    def bit(i):
        return (stacks['R'][gap-1-i] if i>=gap and i-gap<len(stacks['R']) else
                stacks['L'][i-gap] if i<gap and gap-i<=len(stacks['L']) else '0')
    for event in events:
        if event=='halt':
            assert q==halt
            return True,output
        if event=='reset':
            old=tape.get(head,c.blank)
            if q=='print' and old!=c.blank:output+=old
            w,d,q=table[q,old]
            tape[head]=w
            head+=1 if d=='R' else -1
            assert gap==head*block and orient=='R'
            lo=min([0,head,*tape.keys()])-1
            hi=max([0,head,*tape.keys()])+1
            for j in range(lo,hi+1):
                expected=(c.state[q] if j==head else '0'*c.k)+c.data[tape.get(j,c.blank)]
                actual=''.join(bit(j*block+k) for k in range(block))
                assert actual==expected,(head,j,expected,actual)
            continue
        d,s,w=event
        physical=orient if d=='R' else flip(orient)
        old=stacks[physical].pop() if stacks[physical] else '0'
        assert s==old
        orient=flip(physical)
        stacks[orient].append(w)
        gap+=1 if physical=='R' else -1
        crossed+=1
    return False,output

def sparse(T,t,age):
    # Build a concrete innermost reduct by expanding the queried paths.
    # The time bound selects work. T.tick and T.contract realize it.
    seen=set()
    def probe(h):
        seen.add(h)
        return T.view(h)
    events=[]
    verdict=Read(probe).run((t,age),events.append)
    made={}
    for key in sorted(seen,key=lambda h:(h[1],h[0])):
        v,n=key
        while T.arity[v]<0:
            l,r=T.node[v]
            a,b=T.finish(l,n),T.finish(r,n)
            def child(x,ans):
                if ans is None:
                    return made[(x,n)] if (x,n) in seen else x
                for _ in range(ans[1]):x=T.tick(x)
                assert x==ans[0] and T.arity[x]>=0
                return x
            f,z=child(l,a),child(r,b)
            v=T.a(f,z)
            if a is None or b is None or T.arity[v]>=0:break
            k=max(a[1],b[1])
            if k==n:break
            assert T.arity[f]==2 and T.arity[z]>=0
            v=T.contract(f,z)
            n-=k+1
        made[key]=v
        assert T.shape(v)[0]==T.view(key)[0]
    raw=made[t,age]
    check=[]
    assert Read(T.shape).run(raw,check.append)==verdict
    assert check==events
    return verdict,events,raw

def test(make,age):
    machine=make()
    c=Compile(*machine)
    T=c.T
    accepted=total=0
    resets=[]
    for n in range(5):
        for bits in product('01',repeat=n):
            word=''.join(bits)
            t=c.seed(word)
            verdict,events,raw=sparse(T,t,age)
            if verdict:
                assert audit(T,raw)==sum(isinstance(e,tuple) for e in events)
            ok,out=replay(c,machine,word,events)
            assert ok==verdict
            if make==increment:
                value=bin(int(word or '0',2)+1)[2:].zfill(len(word))
                assert verdict and out==value,(word,verdict,out,value)
            elif make==drift:
                assert not verdict
            else:assert verdict==word.startswith('1')
            resets.append(events.count('reset'))
            if word=='1111':
                print(make.__name__,'1111 input leaves, reachable nodes, height',*measure(T,t))
                print('  sparse witness reachable nodes and height',*measure(T,raw)[1:])
            accepted+=int(verdict)
            total+=1
            T.view.cache_clear()
            T.finish.cache_clear()
            T.tick.cache_clear()
    print(make.__name__,total,'words, parallel bound',age,'accepted',accepted,
          'resets',min(resets),max(resets),flush=True)
if __name__=='__main__':
    test(increment,32768)
    test(drift,4096)
    test(switch,4096)
