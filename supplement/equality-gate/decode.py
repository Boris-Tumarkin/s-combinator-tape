"""Read the actual tape at halt, with no reference machine or previous snapshot."""
from readout import Read
def first(T,x):return T.node[T.node[x][0]][1]
def last(T,x):return T.node[x][1]

def record(T,y):
    # The outer box of a link exposes (record,inner environment).
    z=last(T,y)
    packet=first(T,z)
    return first(T,packet),last(T,packet)

def unbox(T,y):
    for _ in range(3):_,y=record(T,y)
    return y

def arg0(T,t):
    # Recover the input environment from the left arm of P0.X.
    y=T.node[t][0]
    if T.shape(y)[0]=='-':return last(T,y)
    o=T.node[y][0]
    if T.shape(o)[0]=='-':
        # O0.X or <K,X>.[X]. First field of O0 is a bracket.
        return last(T,o) if T.arity[first(T,T.node[o][0])]==1 else last(T,last(T,o))
    a=T.node[o][0] # K.[X] or Z.Z or (G.Z)([X].Z)
    if T.shape(a)[0]=='L':return first(T,last(T,a))
    z=last(T,a)
    return last(T,z) if T.arity[z]==1 else last(T,last(T,z))

def data(T,x):
    rest=last(T,x)
    m=last(T,rest)
    i=last(T,first(T,m))
    n=0
    while first(T,i)==0:i=last(T,i);n+=1
    return first(T,rest),last(T,last(T,m)),'ELR'[n],first(T,i)

def word(T,x,d):
    out=[]
    while d!='E':
        if first(T,x)==0:
            x=last(T,x)
            if first(T,x)==0:break
        v,u,c,_=data(T,x)
        if d=='L':
            if not v:break
            x,d=unbox(T,v),c
            continue
        r,_=record(T,first(T,x))
        def bit(r):
            # First field of O1 is a pair. First field of O0 is a bracket.
            return '1' if T.arity[first(T,first(T,r))]==2 else '0'
        out.append(bit(r))
        assert bit(last(T,r))=='0'
        x=unbox(T,u)
        d='R' if bit(last(T,last(T,r)))=='1' else 'L'
    return ''.join(out)

def final(T,t):
    seen=[]
    events=[]
    def shape(x):
        seen[:]=[x]
        return T.shape(x)
    if not Read(shape).run(t,events.append):return None
    fork=seen[0]
    g=T.node[fork][0]
    f,z=T.node[g]
    if T.arity[z]<0:y=last(T,last(T,f))
    elif first(T,f)==0:y=last(T,z)
    else:y=z
    state=''
    for e in events:
        if e=='reset':state=''
        elif e!='halt':state+=str((e%12)//6)
    k=len(state)
    h=0
    header=data(T,arg0(T,t))[3]
    while first(T,header)==0:
        h+=1
        header=last(T,header)
    assert k>0 and h>0
    left=word(T,y,'R')
    assert left.startswith('0'*k)
    left=left[k:][::-1]
    right=state+word(T,y,'L')
    b=k+h
    left='0'*(-len(left)%b)+left
    right+='0'*(-len(right)%b)
    tape=[]
    allbits=left+right
    for i in range(0,len(allbits),b):
        j=(i-len(left))//b
        assert allbits[i:i+k]==(state if j==0 else '0'*k)
        value=allbits[i+k:i+b]
        if '1' in value:tape.append((j,value))
    return state,h,tape
