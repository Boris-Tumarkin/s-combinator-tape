"""Fixed reader. The stored symbol is absent from the tag alphabet."""
TAGS='ELR'

class Wait(Exception):pass

class Read:
    def __init__(self,shape):self.shape=shape
    def path(self,x,word):
        for b in word:
            lab,l,r=self.shape(x)
            if lab!=('F' if b in '01' else b.upper()):raise Wait
            x=l if b in '0l' else r
        return x
    def tag(self,x):
        for j in TAGS:
            if self.shape(x)[0]=='F':return j,self.path(x,'0')
            x=self.path(x,'r')
        raise Wait
    def seek(self,x,d,index=None):
        # Query 0, 1 or 2. None commits the new cell.
        path=self.path
        while True:
            if self.shape(x)[0]=='R':
                x=path(x,'r')
                if self.shape(x)[0]=='R':
                    if index is not None:return path(x,'r0'+'1'*index+'0')
                    return self.tag(path(x,'r10r0'))[1]
            if d=='E':
                x=path(x,'0'+'rl1'*3)
                continue
            if d=='R' and index is not None:
                return path(x,'0rl0'+'1'*index+'0')
            rest=path(x,'1')
            if self.shape(rest)[0]=='R':
                if d=='L':
                    x,d=path(x,'0'+'rl1'*3),'E'
                    continue
                cell=path(rest,'r')
            else:cell=path(rest,'1')
            if d=='R':return self.tag(path(cell,'10'))[1]
            c,_=self.tag(path(cell,'l' if self.shape(cell)[0]=='L' else '0'))
            if d=='L':
                x,d=path(rest,'0'+'rl1'*3),c
                continue

    def crossing(self,x,i):
        d='L' if i<12 else 'R'
        launch=self.path(x,format(i,'05b'))
        for index in range(3):
            offer=self.path(launch,'0')
            enter='0rl1' if self.shape(offer)[0]=='F' else 'r1'
            search=self.path(offer,enter+'rl1'*index)
            gate=self.seek(search,d,index)
            packet=self.path(gate,'1rllrl' if self.shape(gate)[0]=='F' else 'rl')
            launch=self.path(packet,'0')
        commit=self.path(launch,'111')
        search=self.path(commit,'0rl'+'rl1'*3)
        return self.seek(search,d)
    def restart(self,y):
        while True:
            if self.shape(y)[0]=='R':
                y=self.path(y,'r')
                if self.shape(y)[0]=='R':return self.path(y,'r11')
            y=self.path(y,'0'+'rl1'*3)
    def run(self,root,emit=None):
        try:
            x=self.path(root,'11')
            while True:
                if self.shape(x)[0]=='R':
                    y=self.path(x,'r')
                    if self.shape(y)[0]=='F':
                        if emit:emit('halt')
                        return True
                    x=self.restart(self.path(y,'r0r'))
                    if emit:emit('reset')
                    continue
                for i in range(24):
                    try:nxt=self.crossing(x,i)
                    except Wait:continue
                    if emit:emit(i)
                    x=nxt
                    break
                else:return False
        except Wait:return False
