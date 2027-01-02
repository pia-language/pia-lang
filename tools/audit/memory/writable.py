# Usage: python3 writable.py <piac> <seed> <programs>
# Look for false `writable` and `readable` (ADR 0141, section 2): functions that
# keep what they are given on some paths, and callers that assert that it came
# back. Where an assertion is proved, C compares the memory with what each state
# holds: `writable` allows none, `readable` none that may write it.
import random,subprocess,sys,os,re
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
piac,seed,n=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
D=os.environ.get('AUDIT_DIR','/tmp/audit'); os.makedirs(D,exist_ok=True)
random.seed(seed)
H='''let calloc (n : usize) (m : usize) : borrowed(program) mutable [u8] @length(n)
  requires n >= 1 && m = 1
  ensures len result = n
= extern "calloc"
let apart (a : [u8]) (b : [u8]) : unit
  requires len a > 0 && len b > 0
= extern "apart"
let box = let (t : type) => type { v : t }
let view = let (r : region) => type { m : borrowed(r) mutable [u8] }
let seen = let (r : region) => type { s : borrowed(r) [u8] }
let box.j (t : type) : mutable view program = { m = [] }
let box.k (t : type) : mutable view program = { m = [] }
let box.r (t : type) : mutable seen program = { s = [] }
let far (a : [u8]) (b : [u8]) : unit = if len a > 0 && len b > 0 then apart a b else ()
let none_writes (a : [u8]) : unit = far a (box.j u8).m; far a (box.k u8).m
let none_holds (a : [u8]) : unit = none_writes a; far a (box.r u8).s
let shift () : unit =
  let p : mutable = (box.j u8).m in
  (box.j u8).m <- [];
  (box.k u8).m <- p
let drop_all () : unit =
  (box.j u8).m <- []; (box.k u8).m <- []; (box.r u8).s <- []
'''
C='''#include <stdlib.h>
void apart(const char*a,const char*b){if(a==b)abort();}'''
def flag(): return random.choice(['c','d','ok','(c && d)','(c || ok)'])
KEEP=['(box.k u8).m <- x','(box.j u8).m <- x','(box.k u8) <- { m = x }','(let w : mutable view program = { m = x } in (box.k u8).m <- w.m)','(box.r u8).s <- x',
 '(box.k u8).m <- []','(box.j u8).m <- []','(box.r u8).s <- []','shift ()','drop_all ()','(for y in 0 .. 2 do (box.k u8).m <- x done)']
ENS=['','ensures result ==> writable x','ensures result = false ==> writable x','ensures writable x','ensures readable x','ensures result ==> readable x','ensures c ==> writable x','ensures c = false ==> writable x','ensures c = false ==> readable x']
def callee(i,have):
    ss=[]
    for _ in range(random.choice([1,1,1,2,2,3])):
        s=random.choice(KEEP)
        if have and random.random()<.35:
            g=random.choice(have); s=random.choice(['ok <- %s c x','(if %s d x then ok <- true else ())','(if %s c x then () else (assert writable x; ok <- false))'])%g
        if random.random()<.6: s='(if %s then (%s; ok <- %s) else %s)'%(flag(),s,random.choice(['true','false']),random.choice(['()','ok <- true','ok <- false']))
        ss.append(s)
    return 'let f%d (c : bool) (x : borrowed(program) mutable [u8]) : bool\n  %s\n=\n  let d = len x > 1 in\n  let ok : mutable = %s in\n  '%(i,random.choice(ENS),random.choice(['c','true','false']))+';\n  '.join(ss)+';\n  ok\n'
def check(v):
    return random.choice(['assert writable %s; none_holds %s'%(v,v)]*3+['assert readable %s; none_writes %s'%(v,v)])
def stmt(have,depth=0):
    r=random.random()
    v=random.choice(['a','a','b'])
    if r<.4: return '(%s <- %s %s %s)'%(random.choice(['ok','d','e']),random.choice(have),flag(),v)
    if r<.55: return '(%s)'%check(v)
    if r<.75 and depth<2: return '(if %s then (%s) else (%s))'%(random.choice(['ok','d','e',flag()]),'; '.join(stmt(have,depth+1) for _ in range(random.randint(1,2))),random.choice(['()',stmt(have,depth+1)]))
    if r<.9 and depth<2:
        inv=random.choice(['','invariant ok ==> writable a','invariant d ==> writable a','invariant writable a','invariant readable a','invariant ok ==> writable b','invariant d ==> readable a','invariant ok ==> writable a && (e ==> writable b)'])
        body='; '.join(stmt(have,depth+1) for _ in range(random.randint(1,3)))
        if random.random()<.5: return '(for i%d in 0 .. 3 %s do %s done)'%(depth,inv,body)
        return '(let z%d : mutable usize = 0 in while z%d < 3 && %s %s decreases 3 - z%d do z%d <- z%d + 1; %s done)'%(depth,depth,random.choice(['true','ok','d','(%s %s a)'%(random.choice(have),flag())]),inv,depth,depth,depth,body)
    return random.choice(['drop_all ()','shift ()','(ok <- d)','(d <- true)','(e <- false)','(if c then (box.k u8).m <- [] else ())','(ok <- true)','(ok <- false)'])
def prog():
    have=[];t=H
    for i in range(random.randint(1,3)): t+=callee(i,have); have.append('f%d'%i)
    b=[stmt(have) for _ in range(random.randint(1,4))]+['(if %s then (%s) else ())'%(random.choice(['ok','d','e','c']),check('a'))]
    pre=random.choice(['','','let b = a in\n  ']) or 'let b : mutable = calloc 2 1 in\n  '
    return t+'let g (c : bool) : unit =\n  let a : mutable = calloc 2 1 in\n  '+pre+'let ok : mutable = c in\n  let d : mutable = true in\n  let e : mutable = true in\n  '+';\n  '.join(b)+'\n(* g again *)\nlet main () : i32 = g true; g false; drop_all (); g true; 0i32\n'
def one(i):
    b=D+f'/w{seed}_{i}';t=prog_[i];open(b+'.pia','w').write(t)
    try: r=subprocess.run([piac,'--emit=obj','--no-lint','-o',b+'.o',b+'.pia'],capture_output=True,text=True,timeout=120)
    except subprocess.TimeoutExpired: return 'TIMEOUT'
    if r.returncode:
        os.path.exists(b+'.o') and os.remove(b+'.o')
        e=re.search(r'error: (.*)',r.stderr); f=re.search(r'failed: (.*)',r.stdout+r.stderr)
        m=e.group(1)[:70] if e else ('unproved: '+f.group(1)[:60] if f else 'CRASH %d'%r.returncode)
        if 'CRASH' in m: return m
        os.remove(b+'.pia'); return re.sub("'.*?'","_",m)
    subprocess.run(['cc','-no-pie',b+'.o',D+'/apart.o','-o',b],check=True); x=subprocess.run([b]).returncode
    os.remove(b+'.o');os.remove(b)
    if x: return 'FALSE %d'%x
    os.remove(b+'.pia'); return 'proved and true'
os.makedirs(D,exist_ok=True)
open(D+'/apart.c','w').write(C); subprocess.run(['cc','-c',D+'/apart.c','-o',D+'/apart.o'],check=True)
prog_=[prog() for _ in range(n)]
with ThreadPoolExecutor(int(os.environ.get('J','4'))) as e: c=Counter(e.map(one,range(n)))
for k,v in c.most_common(25): print(v,k)
