"""Fixed final-tape decoder. Its inputs are a tree and a certified address only."""
from inline import TAGS,SLOTS
from dfa import START,step
from paths import edge,first,paths

def arg(T,t):
    # Recover z from any innermost stage of G.z (or its frozen initial call).
    f,z=T.node[t]
    if T.arity[z]<0:return T.node[T.node[f][1]][1]
    return z if first(T,f)!=0 else T.node[z][1]

def cell(T,x):
    # Plain environment. Return history-independent pointers and tag.
    rest=T.node[x][1]
    v=first(T,rest)
    m=T.node[rest][1]
    u=T.node[T.node[m][1]][1]
    i=T.node[first(T,m)][1]
    n=0
    while first(T,i)==0:
        i=T.node[i][1]
        n+=1
    return v,u,TAGS[n],first(T,i)

def stack(T,x,d):
    result=[]
    while d!='E':
        if first(T,x)==0:
            x=T.node[x][1]
            if first(T,x)==0:break # P
        v,u,(s,b,c),_=cell(T,x)
        if d=='R':
            result.append(s)
            x,d=u,b
        elif not v:break
        else:x,d=v,c
    return ''.join(result)

def decode(T,t,bits):
    x=arg(T,T.node[t][0])
    header=cell(T,x)[3]
    h=0
    while first(T,header)==0:
        h+=1
        header=T.node[header][1]
    assert h>=1
    q=START
    state=[]
    for b in bits:
        if q=='reset':state.clear()
        if isinstance(q,tuple) and q[0]=='last':state.append(SLOTS[q[1]][1])
        q=step(q,edge(T,t,q,b,False))
        t=T.node[t][b]
    k=len(state)
    assert k
    y=arg(T,T.node[t][0])
    left=stack(T,y,'R')
    assert left.startswith('0'*k)
    left=left[k:][::-1]
    right=''.join(state)+stack(T,y,'L')
    block=k+h
    left='0'*(-len(left)%block)+left
    right+='0'*(-len(right)%block)
    tape={}
    for start in range(-len(left),len(right),block):
        x=(left if start<0 else right)
        i=start%len(x)
        assert x[i:i+k]==(''.join(state) if start==0 else '0'*k)
        data=x[i+k:i+block]
        if '1' in data:tape[start//block]=data
    return ''.join(state),h,tape

def final_tape(T,t,strict=False):
    path=next(paths(T,t,strict),None)
    return None if path is None else decode(T,t,path)
