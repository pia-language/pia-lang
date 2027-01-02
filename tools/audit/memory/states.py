# Usage: python3 states.py <piac> <seed> <programs>
# Look for false proofs: programs proved to never return 2 that do.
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
let box = let (t : type) => type { v : t }
let view = let (r : region) => type { m : borrowed(r) mutable [u8] }
let box.j (t : type) : mutable view program = { m = [] }
let box.k (t : type) : mutable view program = { m = [] }

let shift () : unit =
  let p : mutable = (box.j u8).m in
  (box.j u8).m <- [];
  (box.k u8).m <- p

'''
H+='''let give_up () : borrowed(program) mutable [u8] =
  let p : mutable = (box.k u8).m in
  (box.k u8).m <- [];
  p
let give_j () : borrowed(program) mutable [u8] =
  let p : mutable = (box.j u8).m in
  (box.j u8).m <- [];
  p
let whole () : view program =
  let p : mutable = (box.k u8).m in
  (box.k u8).m <- [];
  { m = p }
let pull (r : inout mutable view program) : unit =
  let p : mutable = (box.k u8).m in
  (box.k u8).m <- [];
  r.m <- p
let poke (r : inout mutable view program) : unit =
  if len r.m > 0 then r.m.[0] <- (if r.m.[0] = 9 then 7 else 9) else ()
let bump () : unit =
  let p : mutable = give_up () in
  (if len p > 0 then p.[0] <- (if p.[0] = 9 then 7 else 9) else ());
  (box.k u8).m <- p
'''
S=['(if c then pull q else ())','(if c then pull p else ())','(if c then () else pull q)','(if len q.m > 0 then poke q else ())','(if c then p <- { m = [] } else pull p)','(if len p.m > 0 then pull p else ())','(box.k u8).m <- p.m','(box.j u8).m <- p.m','(box.k u8).m <- q.m','(box.k u8).m <- calloc 1 1','(box.j u8).m <- calloc 1 1','(box.k u8) <- p',
'p <- { m = (box.k u8).m }','p <- { m = (box.j u8).m }','q <- { m = give_up () }','q <- { m = give_j () }','q <- { m = calloc 1 1 }','p <- { m = calloc 1 1 }','q <- { m = [] }','p <- { m = [] }',
'shift ()','pull q','q <- whole ()','let z = p.m in (box.k u8).m <- z','(if c then shift () else ())','(if c then (box.k u8).m <- p.m else ())','for y in 0 .. 0 do p <- { m = [] } done','(box.k u8).m <- (box.j u8).m','(box.j u8).m <- []','(box.k u8).m <- []']
P=['poke q','bump ()','(let b : mutable = give_up () in if len b > 0 then b.[0] <- (if b.[0] = 9 then 7 else 9) else ())','(let b : mutable = whole () in poke b)']
def probe():
    return '(if len p.m > 0 then (let x = p.m.[0] in %s; if len p.m > 0 then (if p.m.[0] <> x then r <- 2 else ()) else ()) else ())'%random.choice(P)
def body(k):
    ss=[random.choice(S) for _ in range(k)]+[probe()]
    if random.random()<.6: random.shuffle(ss)
    return ['(%s)'%s for s in ss]
def prog():
    pre=[ '(%s)'%random.choice(S) for _ in range(random.randint(0,2))]
    shape=random.choice(['line','for','while','cond'])
    b=';\n    '.join(body(random.randint(1,3)))
    if shape=='line': main=b
    elif shape=='for': main='for i in 0 .. 3 invariant r <> 2 do\n    '+b+'\n  done'
    elif shape=='while': main='while i < 3 invariant r <> 2 && i <= 3 decreases 3 - i do\n    '+b+';\n    i <- i + 1\n  done'
    else: main='while (%s;\n    i < 3) invariant r <> 2 && i <= 3 decreases 3 - i do\n    '%b+';\n    '.join(body(1)[:1])+';\n    i <- i + 1\n  done'
    ini='let i : mutable usize = 0 in\n  ' if shape in('while','cond') else ''
    return H+'let f (c : bool) : i32\n  ensures result <> 2\n=\n  let r : mutable i32 = 0 in\n  let p : mutable view program = { m = calloc 1 1 } in\n  let q : mutable view program = { m = calloc 1 1 } in\n  '+ini+''.join(s+';\n  ' for s in pre)+main+';\n  r\nlet main () : i32 = f true\n'
def one(i):
    b=D+f'/{seed}_{i}';open(b+'.pia','w').write(prog_[i])
    r=subprocess.run([piac,'--emit=obj','--no-lint','-o',b+'.o',b+'.pia'],capture_output=True,text=True)
    if r.returncode:
        os.path.exists(b+'.o') and os.remove(b+'.o')
        e=re.search(r'error: (.*)',r.stderr); m=e.group(1)[:60] if e else ('unproved' if 'failed:' in r.stdout+r.stderr else 'crash %d'%r.returncode)
        os.remove(b+'.pia'); return re.sub("'.*?'","_",m)
    subprocess.run(['cc','-no-pie',b+'.o','-o',b]); x=subprocess.run([b]).returncode
    os.remove(b+'.o');os.remove(b)
    if x==2: return 'FALSE PROOF'
    os.remove(b+'.pia'); return 'proved, exit %d'%x
prog_=[prog() for _ in range(n)]
with ThreadPoolExecutor(int(os.environ.get('J','4'))) as e: c=Counter(e.map(one,range(n)))
for k,v in c.most_common(12): print(v,k)
