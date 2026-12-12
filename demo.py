"""Turing machine in, trace out. The observation sees only one S snapshot."""
from star import Trees
from tape import seed,Read
from automaton import Automaton

def compile_tm(table):
    # Keys are (state, scanned). Values are (write, motion, next, output).
    # Missing states halt. A left move takes two more crossings after the write.
    live={q for q,s in table}
    states=live|{v[2] for v in table.values()}
    controls=[(q,j) for q in states for j in range(3)]
    def move(state):
        q,j=state
        if j:return 'L',lambda s:(s,(q,j-1))
        if q not in live:return None
        def transfer(s):
            w,d,p,_=table[q,s]
            return w,(p,2 if d=='L' else 0)
        return 'R',transfer
    return controls,move

def decode(table,q,alphabet,blank,shape,tree):
    _,move=compile_tm(table)
    state=(q,0)
    reader=Read(shape,alphabet,blank)
    out=''
    if shape(tree)[0]!='F':return False,out
    for s,end in reader.trace(tree,state,move):
        if state[1]==0:out+=table[state[0],s][3]
        state=end
    return move(state) is None,out

def addition():
    # Input and output are most significant bit first.
    table={}
    for s in '01':table['scan',s]=(s,'R','scan','')
    table['scan','_']=('_','L','carry','')
    table['carry','1']=('0','L','carry','')
    for s in '0_':table['carry',s]=('1','L','home','')
    for s in '01':table['home',s]=(s,'L','home','')
    table['home','_']=('_','R','print','')
    for s in '01':table['print',s]=(s,'R','print',s)
    table['print','_']=('_','R','halt','')
    return table

if __name__=='__main__':
    T=Trees()
    table=addition()
    states,move=compile_tm(table)
    a=Automaton('01_','_',states,move,('scan',0))
    print('Detector uses',len(a.bits),'Boolean flags and',len(a.rules),'clauses')
    for n in (0,1,2,3,5,7,11,15,42,127,255,2026):
        word=bin(n)[2:]
        t=seed(T,'01_',word)
        halted,out=decode(table,'scan','01_','_',T.view,(t,10000))
        print(word,'->',out,'halt' if halted else 'partial')
        assert halted and out==bin(n+1)[2:]
