"""Check a proposed halt path by the interval characterization of the paper.
The Python loops evaluate the specified predicates. No TM data are available.
"""
from inline import TAGS,SLOTS,flip
from readout import Read

def check(T,root,path):
    nodes=[]
    word=''
    for side in path:
        nodes.append(root)
        label,l,r=T.shape(root)
        assert label=='F' or (label,side) in [('L',0),('R',1)]
        word+=str(side) if label=='F' else label.lower()
        root=(l,r)[side]
    assert T.shape(root)[0]=='F'
    cuts=[i for i,c in enumerate(word) if c=='l']
    assert cuts and cuts[0]==8 and word.startswith('1')

    def mark(v):
        n=0
        while T.shape(v)[0]=='R':
            v=T.node[v][1]
            n+=1
        assert T.shape(v)[0]=='F' and n<len(TAGS)
        return TAGS[n]

    def history(i):
        while word[i:i+2]!='rr':
            i+=int(word[i]=='r')
            assert word[i]=='0'
            i+=1
        return i

    for k,l in enumerate(cuts):
        assert word[l-2:l]=='0r'
        d,s,w,a=SLOTS[int(word[l-7:l-2],2)]
        j=TAGS.index((w,flip(d),a))
        i=l+1
        empty=False
        while d=='L' and word[i:i+2]!='rr':
            i+=int(word[i]=='r')
            v=nodes[i]
            if word[i]=='0':
                assert T.shape(T.node[v][1])[0]=='R'
                d='E'
                i+=1
                break
            assert word[i:i+2]=='10'
            cell=T.node[nodes[i+1]][1]
            assert T.shape(cell)[0]=='F'
            d=mark(T.node[cell][0])[2]
            i+=2
        if d=='E':i=history(i)
        if word[i:i+2]=='rr':
            assert (s,a)==('0','E')
            assert word[i:i+5]=='rr0r0'
            i+=5
        else:
            assert d=='R'
            i+=int(word[i]=='r')
            assert word[i:i+4] in ('1110','1r10')
            assert mark(T.node[nodes[i+2]][0])[:2]==(s,a)
            i+=4
        assert word[i:i+j+1]=='r'*j+'0'
        i+=j+1
        if k==len(cuts)-1:
            assert word[i:]=='r'
        else:
            target=cuts[k+1]-7
            if i<target:
                assert word[i:i+5]=='rr0r0'
                i=history(i+5)
                assert word[i:i+3]=='rr1'
                i+=3
            assert i==target
    return len(cuts)

def audit(T,root):
    # Recover the address of the final fork selected by the path reader.
    last=None
    def view(cursor):
        nonlocal last
        last=cursor
        x,parent,side=cursor
        lab,l,r=T.shape(x)
        return lab,(l,cursor,0),(r,cursor,1)
    assert Read(view).run((root,None,None))
    path=[]
    while last[1] is not None:
        path.append(last[2])
        last=last[1]
    return check(T,root,path[::-1])
