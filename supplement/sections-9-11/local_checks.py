"""Literal local reductions and short full parallel runs. No return shortcuts
are used to build the explicit terms on the reference side of either check.
"""
from inline import Compile,TAGS,SLOTS
from paths import paths
from machines import drift,increment,switch
from readout import Read

def example():
    c=Compile(*drift())
    T=c.T
    p,h,a,d=T.p,T.h,T.a,T.d
    B,G,P=p(h(0),0),c.g,c.base
    def tag(i,action):
        t=p(action,G)
        for _ in range(i):t=d(t)
        return t
    def cell(i,action,x):return p(h(tag(i,action)),h(x))
    def step(t,path=''):
        u,v=T.node[t]
        if path:
            if path[0]=='0':return a(step(u,path[1:]),v)
            return a(u,step(v,path[1:]))
        assert T.arity[u]==2 and T.arity[v]>=0
        return T.contract(u,v)
    M=cell(9,c.jump,P)
    X=p(P,p(P,M))
    A=c.stop
    for bit,j in [('0',2),('1',8)]:
        W=cell(j,A,X)
        Z=p(P,W)
        Y=p(X,Z)
        J=p(B,h(h(tag(j,A))))
        K=p(h(J),0)
        t=a(K,X)
        for path in ('','','0','00','00','0','01'):
            t=step(t,path)
        focus='010'
        def at(t,path):
            for b in path:t=T.node[t][int(b)]
            return t
        assert at(t,focus)==a(X,W)
        for path in ('','1','11','11','111','111'):
            t=step(t,focus+path)
        assert at(t,focus+'110')==a(tag(9,c.jump),Z)
        assert at(t,focus+'1110')==a(tag(j,A),Y)
        for arm,n in [('110',9),('1110',j)]:
            for k in range(n+1):t=step(t,focus+arm+'1'*k)
        old,tail,(fresh,nxt)=Read(T.shape).seek(at(t,focus),'R')
        assert (old,tail)==('1','R') and fresh==TAGS[j]==(bit,'L','R')
        assert nxt==a(A,Y)
        # Both branches reach a stop pattern if one ignores the old bit.
        for suffix in ('','1'):t=step(t,focus+'1110'+'1'*j+'0'+suffix)
        assert T.shape(at(t,focus+'1110'+'1'*j+'01'))[0]=='F'
        # Supply the missing root and five slot edges by literal menu steps.
        # The two copy variants have the same continuation.
        entries=[c.missing]*32
        for symbol,code in [('0',2),('1',8)]:
            index=SLOTS.index(('R',symbol,symbol,'R'))
            entries[index]=p(h(p(B,h(h(tag(code,A))))),0)
        while len(entries)>1:
            entries=[p(x,y) for x,y in zip(entries[::2],entries[1::2])]
        route='1'+format(SLOTS.index(('R',bit,bit,'R')),'05b')
        v=a(p(G,entries[0]),X)
        for i in range(len(route)):v=step(v,route[:i])
        assert at(v,route)==a(K,X)
        def plug(v,path):
            if not path:return t
            l,r=T.node[v]
            return a(l,plug(r,path[1:])) if path[0]=='1' else a(plug(l,path[1:]),r)
        full=plug(v,route)
        for strict in (False,True):
            accepted=list(paths(T,full,strict))
            assert len(accepted)==int(bit=='1')
            assert bool(accepted)==Read(T.shape).run(full)
        print('proposed',bit,'old',old,'stop on branch, guard passes',old==bit)

def compare():
    count=0
    for make in [drift,switch,increment]:
        c=Compile(*make())
        T=c.T
        for w in ['','01','1111']:
            seed=c.seed(w)
            full=seed
            for n in range(17):
                agenda=[(full,(seed,n))]
                seen=set()
                while agenda:
                    t,handle=agenda.pop()
                    if (t,handle) in seen:continue
                    seen.add((t,handle))
                    lab,l,r=T.shape(t)
                    observed,x,y=T.view(handle)
                    assert lab==observed
                    if lab in 'LF':agenda.append((l,x))
                    if lab in 'RF':agenda.append((r,y))
                assert Read(T.shape).run(full)==Read(T.view).run((seed,n))
                count+=1
                if n<16:full=T.tick(full)
    print(count,'full parallel snapshots checked through tick 16')

if __name__=='__main__':
    example()
    compare()
