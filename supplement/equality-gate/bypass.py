"""Literal witnesses for two transitions and a limit of physical gating.
Only T.tick on a selected subterm, rebuilding ancestors, advances the tree."""
from inline import Compile,SLOTS,CODE
from readout import Read,Wait
from marker import compare
from decode import final

def build(old,guess,tail,divert):
    # One bit codes the state. Read 0 leads directly to the stop action.
    q=['done','drift'][old]
    c=Compile(['done','drift'],'_1',{('drift',s):(s,'R','drift') for s in '_1'},q,'done')
    T=c.T
    seed=c.seed('')
    slot=SLOTS.index(('R',str(guess),'0',tail))
    frames=[]
    def follow(x,word):
        for k in word:
            want='F' if k in '01' else k.upper()
            for _ in range(10):
                if T.shape(x)[0]==want:break
                x=T.tick(x)
            else:raise AssertionError((k,T.shape(x)[0]))
            a,b=T.node[x]
            right=k in '1r'
            frames.append((right,a if right else b))
            x=b if right else a
        return x
    x=follow(seed,'11'+format(slot,'05b'))
    for i,b in enumerate(str(guess)+CODE[tail]):
        x=follow(x,('00rl1' if b=='0' else '0r1')+'rl1'*i)
        if i==divert:
            # Illicitly substitute the empty history base for the top of R.
            x=follow(x,'0'+'rl1'*3+'rr0'+'1'*i+'0')
        else:
            x=follow(x,'0rl0'+'1'*i+'0')
        assert T.node[x][0]==c.gates[int(b)]
        x=follow(x,('1rllrl' if b=='0' else 'rl')+'0')
    x=follow(x,'1110rl'+'rl1'*3+'1110'+'r'*'ELR'.index(tail)+'0')
    assert T.node[x][0]==c.stop
    x=follow(x,'r')
    assert T.shape(T.tick(x))[0]=='F'
    x=T.tick(x)
    while frames:
        right,y=frames.pop()
        x=T.a(y,x) if right else T.a(x,y)
    accepted=Read(T.shape).run(x)
    assert accepted==(divert is None)
    compare(T,x)
    if accepted:assert final(T,x)==('0',1,[])
    print('top',old,'guess',guess,'tail guess',tail,'diversion',divert,
          'stop fork present, reader accepts',accepted)

if __name__=='__main__':
    build(0,0,'R',None)
    build(1,0,'R',0)
    # First pointer bit diverted from R=01 to E=10 cannot suffice alone.
    # Instead divert the last bit to the empty record's 0, matching L=00.
    build(0,0,'L',2)
