"""Check the FO slot markers on a successful raw path."""
from readout import Read
from indexed import Read as Indexed
from inline import SLOTS

def compare(T,t):
    last=None
    def view(handle):
        nonlocal last
        last=handle
        x,_,_=handle
        lab,l,r=T.shape(x)
        return lab,(l,handle,'0' if lab=='F' else 'l'),(r,handle,'1' if lab=='F' else 'r')
    events=[]
    yes=Read(view).run((t,None,None),events.append)
    other=[]
    assert Indexed(T.shape).run(t,other.append)==yes
    assert other==[SLOTS[i][:3] if type(i)==int else i for i in events]
    if not yes:return
    edges=[]
    while last[1] is not None:
        _,last,c=last
        edges.append(c)
    word=''.join(edges[::-1])
    starts=[]
    for i in range(6,len(word)):
        if word[i]!='r' or not set(word[i-6:i])<=set('01'):continue
        if word.startswith('rl1',i):starts.append(i-7)
        if word.startswith('r1',i):starts.append(i-6)
    assert starts[0]==2
    assert [int(word[p:p+5],2) for p in starts]==[e for e in events if type(e)==int]
