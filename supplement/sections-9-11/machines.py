"""Small examples. No machine-specific code in the observer."""
from inline import Compile

def increment():
    # Scan over the binary word, carry leftwards, then print MSB first.
    t={}
    for s in '01':
        t['scan',s]=s,'R','scan'
        t['home',s]=s,'L','home'
        t['print',s]=s,'R','print'
    t['scan','_']='_','L','carry'
    t['carry','1']='0','L','carry'
    for s in '0_':t['carry',s]='1','L','home'
    t['home','_']='_','R','print'
    t['print','_']='_','R','done'
    return ['scan','carry','home','print','done'],'_01',t,'scan','done'

def drift():
    return ['q','halt'],'_01',{('q',s):(s,'R','q') for s in '_01'},'q','halt'

def switch():
    t={('q',s):(s,'R','halt' if s=='1' else 'loop') for s in '_01'}
    t.update({('loop',s):(s,'L','loop') for s in '_01'})
    return ['q','loop','halt'],'_01',t,'q','halt'
