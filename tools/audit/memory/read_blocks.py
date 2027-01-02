# Usage: python3 read_blocks.py <piac> <seed> <programs>
# Look for `read` blocks (ADR 0141, step 4) that piac accepts although their body
# writes what they read, or leaves it in one more state. C keeps a copy of the
# memory at the start of the block and compares after each statement and at the
# end. NOREAD=1 leaves the blocks out and keeps the checks, which must then find
# some: it shows that the checks can fail.
import random,subprocess,sys,os,re
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
piac,seed,n=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); NOREAD=os.environ.get('NOREAD')
D=os.environ.get('AUDIT_DIR','/tmp/audit'); os.makedirs(D,exist_ok=True)
random.seed(seed)
H='''let calloc (n : usize) (m : usize) : borrowed(program) mutable [u8] @length(n)
  requires n >= 1 && m = 1
  ensures len result = n
= extern "calloc"
let c_start (a : [u8]) (n : usize) : unit
  requires len a > 0
= extern "c_start"
let c_same (a : [u8]) (n : usize) : unit
  requires len a > 0
= extern "c_same"
let c_held (a : [u8]) (b : [u8]) (k : u32) : unit
  requires len a > 0 && len b > 0
= extern "c_held"
let start (a : [u8]) : unit = if len a > 0 then c_start a (len a) else ()
let same (a : [u8]) : unit = if len a > 0 then c_same a (len a) else ()
let held (a : [u8]) (b : [u8]) (k : u32) : unit = if len a > 0 && len b > 0 then c_held a b k else ()
let box = let (t : type) => type { v : t }
let view = let (r : region) => type { m : borrowed(r) mutable [u8] }
let seen = let (r : region) => type { s : borrowed(r) [u8] }
let duo = let (r : region) => type { l : borrowed(r) mutable [u8]; n : u8 }
let box.j (t : type) : mutable view program = { m = [] }
let box.k (t : type) : mutable view program = { m = [] }
let box.r (t : type) : mutable seen program = { s = [] }
let before (a : [u8]) : unit = start a; held a (box.j u8).m 0; held a (box.k u8).m 1; held a (box.r u8).s 2
let after (a : [u8]) : unit = same a; held a (box.j u8).m 4; held a (box.k u8).m 5; held a (box.r u8).s 6
let inc (x : u8) (k : u8) : u8 @overflow(wrap) = x + k
let bump (x : inout mutable [u8]) : unit = if len x > 0 then x.[0] <- inc x.[0] 1 else ()
let last (x : inout mutable [u8]) : unit = let k = len x in if k > 0 then x.[k - 1] <- inc x.[k - 1] 1 else ()
let put (x : inout mutable [u8]) (v : u8) : unit = for i in 0 .. len x do x.[i] <- v done
let sum (x : [u8]) : u8 = let t : mutable = 0u8 in for i in 0 .. len x do t <- inc t x.[i] done; t
let head (x : inout mutable [u8]) : borrowed(x) mutable [u8] = if len x > 2 then x.[0 .. 2] else x.[0 .. len x]
let tail (x : inout mutable [u8]) : borrowed(x) mutable [u8] = if len x > 2 then x.[2 .. len x] else x.[0 .. len x]
let pick (r : region) (c : bool) (x : view r) (y : view r) : view r = if c then x else y
let keepj (x : borrowed(program) mutable [u8]) : unit = (box.j u8).m <- x
let keepr (x : borrowed(program) [u8]) : unit = (box.r u8).s <- x
let maybe (c : bool) (x : borrowed(program) mutable [u8]) : unit = if c then (box.k u8).m <- x else ()
let give_k () : borrowed(program) mutable [u8] = let p : mutable = (box.k u8).m in (box.k u8).m <- []; p
let give_j () : borrowed(program) mutable [u8] = let p : mutable = (box.j u8).m in (box.j u8).m <- []; p
let poke (r : inout mutable view program) : unit = if len r.m > 0 then r.m.[0] <- inc r.m.[0] 7 else ()
let viaj () : unit = let p : mutable = give_j () in (if len p > 0 then p.[0] <- inc p.[0] 3 else ()); (box.j u8).m <- p
let viak () : unit = let p : mutable = give_k () in (if len p > 1 then p.[1] <- inc p.[1] 5 else ()); (box.k u8).m <- p
let shift () : unit =
  let p : mutable = (box.j u8).m in
  (box.j u8).m <- [];
  (box.k u8).m <- p
let drop_all () : unit = (box.j u8).m <- []; (box.k u8).m <- []; (box.r u8).s <- []
let bufs (xs : inout mutable [view program]) : unit = if len xs > 1 then (let w : mutable = xs.[1] in poke w) else ()
'''
C='''#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static unsigned char c[64];static int had[4];
static const char*at;
void c_start(const char*a,size_t n){memcpy(c,a,n);memset(had,0,sizeof had);at=a;}
void c_same(const char*a,size_t n){if(memcmp(c,a,n))abort();}
void c_held(const char*a,const char*b,unsigned k){int same=((uintptr_t)a>>4)==((uintptr_t)b>>4);if(k<4)had[k]=same;else if(same&&!had[0]&&!had[1]&&!had[2])abort();}'''
NAMES=['a','a','a','b','s','p','q']
def flag(): return random.choice(['c','d','true'])
def write(v):
    return random.choice(['bump %s','last %s','put %s 7','(if len %s > 1 then %s.[1] <- 3 else ())','(if len %s > 0 then %s.[0] <- 4 else ())','(for w in 0 .. len %s do %s.[w] <- 6 done)','bump %s']).replace('%s',v)
def stmt(depth=0):
    r=random.random(); v=random.choice(NAMES)
    if r<.3: return write(v)
    if r<.4: return 't <- inc t (sum '+v+')'
    if r<.52: return random.choice(['keepj a','keepr a','maybe %s a'%flag(),'(box.k u8).m <- a','(box.r u8).s <- a','keepj b','(box.k u8).m <- b','maybe %s b'%flag(),'xs.[1] <- { m = a }','xs.[1] <- { m = b }','(box.k u8).m <- s'])
    if r<.64: return random.choice(['viaj ()','viak ()','shift ()','drop_all ()','(let w : mutable view program = { m = give_k () } in poke w)','(let w : mutable = give_j () in if len w > 0 then w.[0] <- 2 else ())','bufs xs','(let w : mutable = xs.[1] in poke w)','(let w : mutable = xs.[0] in poke w)','poke e','(let w : mutable = (box.k u8) in poke w)'])
    if r<.72: return random.choice(['g.n <- 3','(if len g.l > 0 then g.l.[0] <- inc g.l.[0] 1 else ())','bump g.l','g <- { l = b; n = 1 }','t <- g.n','d <- c'])
    if r<.8: return '(let h%d : mutable = %s in %s)'%(depth,random.choice(['head a','tail a','head b','a.[0 .. len a]','(if %s then s else b)'%flag(),'(let { m } = pick %s { m = a } { m = b } in m)'%flag(),'(let { m } = pick %s { m = s } { m = p } in m)'%flag()]),write('h%d'%depth))
    if depth>1: return '()'
    if r<.9: return '(if %s then (%s) else (%s))'%(flag(),stmt(depth+1),stmt(depth+1))
    if r<.95: return '(for i%d in 0 .. 2 do %s done)'%(depth,seq(depth+1))
    return '(let z%d : mutable usize = 0 in while z%d < 2 decreases 2 - z%d do z%d <- z%d + 1; %s done)'%((depth,)*5+(seq(depth+1),))
def seq(depth): return '; '.join(stmt(depth) for _ in range(random.randint(1,2)))
def block():
    v=random.choice(['a','a','b','s','p','q'])
    body='; '.join(x+'; same '+v for x in (stmt() for _ in range(random.randint(1,3))))
    k='read %s do before %s; %s; after %s done'%(v,v,body,v)
    if NOREAD: k='(before %s; %s; after %s)'%(v,body,v)
    if random.random()<.2: k='(for r in 0 .. 2 do %s; %s done)'%(k,stmt(1))
    if random.random()<.15: k='(if %s then (%s) else ())'%(flag(),k)
    return k
def prog():
    pre=lambda v: random.choice(['%s.[0 .. 2]'%v,'%s.[1 .. 4]'%v,'%s.[2 .. 4]'%v,'head %s'%v,'tail %s'%v,v])
    b=[stmt() for _ in range(random.randint(0,3))]+[block()]+[stmt() for _ in range(random.randint(0,1))]
    q=random.choice(['(let { m } = pick c { m = a } { m = b } in m)','a.[0 .. 2]','(if c then a else b)','b.[1 .. 3]'])
    return H+'''let f (c : bool) : unit =
  let a : mutable = calloc 4 1 in
  let b : mutable = %s in
  let s : mutable = %s in
  let p : mutable = %s in
  let q : mutable = %s in
  let e : mutable view program = { m = %s } in
  let xs : mutable [view program; 2] = [e; %s] in
  let g : mutable duo program = { l = %s; n = 0 } in
  let t : mutable = 0u8 in
  let d : mutable = true in
  %s
let main () : i32 = f true; drop_all (); f false; 0i32
'''%(random.choice(['calloc 4 1','calloc 4 1','calloc 4 1','a']),pre('a'),pre(random.choice('ab')),q,random.choice(['a','b','[]','s']),random.choice(['e','e','{ m = a }','{ m = b }']),random.choice(['a','b','calloc 3 1']),';\n  '.join(b))
def one(i):
    b=D+f'/r{seed}_{i}';open(b+'.pia','w').write(prog_[i])
    try: r=subprocess.run([piac,'--emit=obj','--no-lint','--allow-unproved=f','-o',b+'.o',b+'.pia'],capture_output=True,text=True,timeout=120)
    except subprocess.TimeoutExpired: return 'TIMEOUT'
    if r.returncode:
        os.path.exists(b+'.o') and os.remove(b+'.o')
        e=re.search(r'error: (.*)',r.stderr); f=re.search(r'failed: (.*)',r.stdout+r.stderr)
        m=e.group(1)[:110] if e else ('unproved: '+f.group(1)[:60] if f else 'CRASH %d'%r.returncode)
        if 'CRASH' in m: return m
        if not os.environ.get('KEEP'): os.remove(b+'.pia')
        return re.sub(r"'.*?'|\d+","_",m)
    if 'failed: this does not overlap' in r.stdout+r.stderr: os.remove(b+'.o'); os.remove(b+'.pia'); return 'overlap goal failed'
    subprocess.run(['cc','-no-pie',b+'.o',D+'/c.o','-o',b],check=True); x=subprocess.run([b]).returncode
    os.remove(b+'.o');os.remove(b)
    if x: return 'FALSE %d'%x
    os.remove(b+'.pia'); return 'accepted and true'
os.makedirs(D,exist_ok=True)
open(D+'/c.c','w').write(C); subprocess.run(['cc','-c',D+'/c.c','-o',D+'/c.o'],check=True)
prog_=[prog() for _ in range(n)]
with ThreadPoolExecutor(int(os.environ.get('J','4'))) as e: c=Counter(e.map(one,range(n)))
for k,v in c.most_common(30): print(v,k)
