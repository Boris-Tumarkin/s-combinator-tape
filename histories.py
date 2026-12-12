"""Finite-history relation of Section 7.6 on a single raw tree.
Test program for nondeterministic crossing machines. No scheduling input.
"""
from itertools import product
from certificates import Builder
from tape import catalogue, Early
from automaton import Automaton


class Histories:
    def __init__(self, T, alphabet, blank):
        self.T = T
        self.tags = catalogue(alphabet)
        self.blank = blank

    def ir(self, v, special=False):
        if not v:
            return False
        T = self.T
        l, r = T.node[v]
        if T.arity[l] != 2 or T.arity[r] < 0:
            return False
        def first(z):
            return T.node[T.node[z][0]][1]
        return not special or (T.arity[first(l)] in (0,1) and T.arity[r] == 2
                               and T.arity[first(r)] == 2)

    def edge(self, v, label, bit, special=False):
        found, l, r = self.T.shape(v)
        if found != label:
            raise Early
        if label == 'F' and not self.ir((r,l)[bit], special):
            raise Early
        return (l,r)[bit]

    def stop(self, v):
        label,l,r = self.T.shape(v)
        return label == 'F' and self.ir(l) and self.ir(r)

    def cell(self,v,side_test=False):
        if self.T.shape(v)[0]=='R':
            v=self.edge(v,'R',1)
        v=self.edge(v,'F',0,True)
        for tag in self.tags:
            if self.T.shape(v)[0]=='F':
                if side_test and not self.stop(v):
                    raise Early
                return tag,self.edge(v,'F',0)
            v=self.edge(v,'R',1)
        raise Early

    def crossing(self,v,d,i):
        v=self.edge(v,'F',1)
        j,n=i,len(self.tags)
        while n>1:
            right=j>=n//2
            v=self.edge(v,'F',int(right))
            if right:j,n=j-n//2,n-n//2
            else:n//=2
        v=self.edge(self.edge(self.edge(v,'F',0),'R',1),'L',0)
        while True:
            if self.T.shape(v)[0]=='F':
                fresh=self.edge(self.edge(v,'F',0),'R',1)
                tag,g=self.cell(fresh)
                if tag!=self.tags[i]:raise Early
                symbol,ptr=self.blank,'E'
                break
            fork=self.edge(v,'R',1)
            if d=='R':
                (symbol,ptr,_),g=self.cell(self.edge(fork,'F',1))
                break
            if d=='E':
                v=self.edge(fork,'F',0)
            else:
                lab,v,r=self.T.shape(fork)
                if lab!='F':raise Early
                (_,_,d),_=self.cell(r,True)
        if ptr!=self.tags[i][2]:raise Early
        v=self.edge(self.edge(g,'R',1),'F',0)
        while self.T.shape(v)[0]!='F':
            v=self.edge(self.edge(v,'R',1),'F',0)
        return symbol,v

    def read(self,root,initial,rules):
        todo=[(root,initial,'R',())]
        while todo:
            v,q,orient,history=todo.pop()
            if self.stop(v):
                yield history
            for name,physical,need,write,end in rules.get(q,()):
                side='R' if physical==orient else 'L'
                for i,(w,t,_) in enumerate(self.tags):
                    if w!=write or t==side:continue
                    try:
                        actual,nxt=self.crossing(v,side,i)
                    except Early:
                        continue
                    if need==actual:
                        todo.append((nxt,end,'L' if physical=='R' else 'R',history+(name,)))


def measure(T, root):
    pending, seen = [root], set()
    while pending:
        v=pending.pop()
        if v in seen:continue
        seen.add(v)
        if v:pending.extend(T.node[v])
    leaves,depth={0:1},{0:0}
    for v in sorted(seen-{0}):
        a,b=T.node[v]
        leaves[v]=leaves[a]+leaves[b]
        depth[v]=1+max(depth[a],depth[b])
    return leaves[root],len(seen),depth[root]


def check():
    # Two controls, both directions and writes. Two distinct rule names
    # can encode the same motion, leading to different subsequent controls.
    rules={0:[],1:[]}
    for q,d,s,w in product(range(2),'LR','01','01'):
        if q==1 and s==w:continue
        rules[q].append(((q,d,s,w,0),d,s,w,int(s)))
        if d=='L':rules[q].append(((q,d,s,w,1),d,s,w,1-int(s)))
    tested=histories=0
    for word in ('','10'):
        for length in range(4):
            for ops in product(product('LR','01'),repeat=length):
                stacks={'L':[],'R':list(reversed(word))}
                runs=[(0,())]
                for d,w in ops:
                    s=stacks[d].pop() if stacks[d] else '0'
                    stacks['R' if d=='L' else 'L'].append(w)
                    runs=[(n,h+(name,)) for q,h in runs for name,x,y,z,n in rules[q]
                          if (x,y,z)==(d,s,w)]
                def move(k):
                    if k==length:return None
                    return ops[k][0],lambda s:(ops[k][1],k+1)
                b=Builder('01','0',word)
                root=b.run(0,move)
                reader=Histories(b.T,'01','0')
                got=set(reader.read(root,0,rules))
                want={h for q,h in runs}
                assert got==want,(word,ops,got,want)
                histories+=len(got)
                tested+=1
    print('Nondeterministic histories:',tested,'trees,',histories,'matching histories')


def sizes():
    from demo import addition,compile_tm
    states,move=compile_tm(addition())
    detector=Automaton('01_','_',states,move,('scan',0),guarded=True)
    for word in ('0','11','101','1111'):
        b=Builder('01_','_',word)
        root=b.run(('scan',0),move)
        assert detector.accepts(b.T,root)
        print(word,len(b.moves),*measure(b.T,root))


if __name__=='__main__':
    check()
    print('Input contractions leaves reachable_DAG_nodes height_in_edges')
    sizes()
