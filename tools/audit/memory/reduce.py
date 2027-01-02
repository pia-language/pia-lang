# Usage: python3 reduce.py <piac> <file>...
# Cuts lines, then parts in brackets, from programs that loans.py or
# states.py found, while each is still proved and still returns 2.
import subprocess,sys,os,re,tempfile
from concurrent.futures import ThreadPoolExecutor
piac=sys.argv[1]
def bad(src):
    if 'ensures result <> 2' not in src: return False
    with tempfile.TemporaryDirectory() as d:
        open(d+'/a.pia','w').write(src)
        try: r=subprocess.run([piac,'--emit=obj','--no-lint','-o',d+'/a.o',d+'/a.pia'],capture_output=True,timeout=20)
        except subprocess.TimeoutExpired: return False
        if r.returncode: return False
        subprocess.run(['cc','-no-pie',d+'/a.o','-o',d+'/a'],capture_output=True)
        try: return subprocess.run([d+'/a'],timeout=5).returncode==2
        except Exception: return False
def groups(s):
    st=[];out=[]
    for i,c in enumerate(s):
        if c in '(': st.append(i)
        elif c==')' and st: out.append((st.pop(),i+1))
    return sorted(out,key=lambda g:g[0]-g[1])
def red(f):
    s=open(f).read()
    if not bad(s): return f,None
    k=s.index('let f (')
    again=True
    while again:
        again=False
        L=s.split('\n')
        i=0
        while i<len(L):
            t='\n'.join(L[:i]+L[i+1:])
            if bad(t): L=t.split('\n');again=True
            else: i+=1
        s='\n'.join(L)
        k=s.index('let f (')
        for a,b in groups(s[k:]):
            t=s[:k+a]+'()'+s[k+b:]
            if b-a>2 and bad(t): s=t;again=True;break
        for m in re.finditer(r'if c then (\([^()]*\)|[^()]*?) else \(\)',s):
            t=s[:m.start()]+m.group(1)+s[m.end():]
            if bad(t): s=t;again=True;break
    return f,s
with ThreadPoolExecutor(4) as e:
    for f,s in e.map(red,sys.argv[2:]):
        print('==',f); print(s[s.index('let f ('):] if s else 'not false'); sys.stdout.flush()
