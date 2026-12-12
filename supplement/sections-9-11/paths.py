"""Recognize every accepting path on explicit S snapshots, including the guarded variant."""
from dfa import START,END,step
from inline import TAGS,SLOTS,flip
from readout import Read
from intervals import check

def ir(T,t):
    if not t:return False
    f,x=T.node[t]
    return T.arity[f]==2 and T.arity[x]>=0

def first(T,p):return T.node[T.node[p][0]][1]

def special(T,t,continuing):
    if not ir(T,t):return False
    f,x=T.node[t]
    if T.arity[x]!=2 or T.arity[first(T,x)]!=2:return False
    if not continuing:return T.arity[first(T,f)] in (0,1)
    z=T.node[f][1]
    return T.arity[first(T,f)]==2 and T.arity[z]==2 and T.arity[first(T,z)]==1

def tag(T,t,strict):
    for j in TAGS:
        lab,l,r=T.shape(t)
        if lab=='F':
            if not strict or ir(T,l) and ir(T,r):return j
            return
        if lab!='R':return
        t=r

def role(q):
    return q[0] if isinstance(q,tuple) else ''

def edge(T,t,q,b,strict):
    lab,l,r=T.shape(t)
    if lab=='F':
        state=role(q)
        if state=='cell' and b:
            j=tag(T,l,strict)
            if not j:return
            if strict and (T.shape(r)[0]!='F' or not special(T,T.node[r][1],True)):return
            return '1'+j[0]+j[1]
        if state=='other' and not b:
            e,x,y=T.shape(r)
            if e!='F' or strict and not special(T,y,False):return
            j=tag(T,x,strict)
            if j:return '0'+j[2]
            return
        if state in ('L','rL') and not b:
            if T.shape(r)[0]=='R' and (not strict or ir(T,T.node[r][1])):return '0W'
            return
        if strict and not ir(T,l if b else r):return
        return str(b)
    if (lab,b) in (('L',0),('R',1)):return lab.lower()

def paths(T,t,strict=False):
    todo=[(t,START,None)]
    while todo:
        x,q,path=todo.pop()
        lab,l,r=T.shape(x)
        if q==END and lab=='F' and (not strict or ir(T,l) and ir(T,r)):
            p=path
            bits=[]
            while p is not None:
                p,b=p
                bits.append(b)
            yield bits[::-1]
        if lab=='-':continue
        for b in range(2):
            c=edge(T,x,q,b,strict)
            if c is None:continue
            nxt=step(q,c)
            if nxt is not None:todo.append(((l,r)[b],nxt,(path,b)))

def reader_path(T,t):
    last=None
    def shape(cur):
        nonlocal last
        last=cur
        v,_,_=cur
        lab,l,r=T.shape(v)
        return lab,(l,cur,0),(r,cur,1)
    if not Read(shape).run((t,None,None)):return None
    path=[]
    while last[1] is not None:
        path.append(last[2])
        last=last[1]
    path.reverse()
    check(T,t,path)
    return path

def witness(T,seed,bits):
    # Build a new reduct from the unreduced seed. Leave unused calls closed.
    def expose(t,want):
        for _ in range(8):
            lab=T.shape(t)[0]
            if lab in want:return t
            assert lab=='-' or lab=='L' and 'R' in want
            t=T.tick(t)
        raise ValueError('unexpected local latency')
    def mark(t):
        t=expose(t,'RF')
        l,r=T.node[t]
        return t if T.shape(t)[0]=='F' else T.a(l,mark(r))
    x=seed
    q=START
    frames=[]
    for b in bits:
        x=expose(x,'FR' if b else ('L' if role(q)=='last' else 'F'))
        l,r=T.node[x]
        state=role(q)
        if state=='cell':
            l=mark(l)
            r=expose(r,'F')
        elif state=='other':
            r=expose(r,'F')
            u,v=T.node[r]
            r=T.a(mark(u),v)
        elif state in ('L','rL') and not b:r=expose(r,'R')
        x=T.a(l,r)
        c=edge(T,x,q,b,True)
        assert c is not None,(q,T.shape(x),b)
        q=step(q,c)
        assert q is not None
        frames.append((b,l if b else r))
        x=(l,r)[b]
    assert q==END
    x=expose(x,'F')
    for b,y in reversed(frames):x=T.a(y,x) if b else T.a(x,y)
    return x
