# Usage: python3 keeps.py <piac> <seed> <programs>
# Look for false proofs: programs proved to never return 2 that do. Here f calls
# functions whose parameters borrow from `program`, with random bodies, some of
# which keep what they are given (Stores.cpp, ADR 0141 step 2).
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
CS=['(if len x > 0 then (if x.[0] = 9 then t <- 1 else ()) else ())','(let w : mutable view program = { m = x } in poke w)','(let w : mutable view program = { m = x } in (if c then poke w else ()))',
'keep x','(if c then keep x else ())','(if c then () else keep x)','(let w : mutable view program = { m = x } in keep w.m)','(let w : mutable view program = { m = [] } in (if c then w <- { m = x } else ()); (if len w.m > 0 then keep w.m else ()))',
'(box.k u8).m <- x','(box.j u8).m <- x.[0 .. len x]','(box.k u8) <- { m = x }','bump ()','shift ()','(for i in 0 .. 2 do (let w : mutable view program = { m = x } in poke w) done)',
'(let w : mutable view program = { m = [] } in for i in 0 .. 3 do (if len w.m > 0 then keep w.m else ()); w <- { m = x } done)','(t <- t + len x % 2)','(let z = x in t <- len z % 2)','(let w : mutable view program = { m = [] } in pull w; (box.k u8).m <- x)','(t <- %s c x)','(t <- %s c x)','(t <- %s c x)','(t <- %s 1u8 c x)']
def callee(name,gen,others):
    k=random.randint(1,2); ss=[]
    for _ in range(k):
        q=random.choice(CS)
        while '%s' in q and not [o for o in others if o[1]==('1u8' in q)]: q=random.choice(CS)
        if '%s' in q: q=q%random.choice([o[0] for o in others if o[1]==('1u8' in q)])
        ss.append(q)
    return 'let %s %s(c : bool) (x : borrowed(program) mutable [u8]) : usize =\n  let t : mutable usize = 0 in\n  '%(name,'(t : type) (y : t) ' if gen else '')+';\n  '.join(ss).replace('t <- t + usize','t <- usize').replace('t <- t + len','t <- len')+';\n  t\n'
H+="let keep (x : borrowed(program) mutable [u8]) : unit = (box.k u8).m <- x\n"
def prog():
    have=[];txt=''
    for i in range(random.randint(1,3)):
        g=random.random()<.3
        txt+=callee('f%d'%i,g,have); have.append(('f%d'%i,g))
    def call(v):
        n,g=random.choice(have); c=random.choice(['c','false','true'])
        return '(let n%d = %s %s%s %s in ())'%(random.randint(0,9999),n,'1u8 ' if g else '',c,v)
    A=['p.m','q.m','(box.k u8).m','(box.j u8).m']
    W=lambda:[call(random.choice(A[:2])) for _ in range(4)]+[call(random.choice(A)),'poke p','poke q','bump ()','(if c then %s else ())'%call('p.m'),'(if len p.m > 0 then %s else ())'%call('p.m.[0 .. 1]')]
    def pr():
        return '(if len p.m > 0 then (let x = p.m.[0] in %s; if len p.m > 0 then (if p.m.[0] <> x then r <- 2 else ()) else ()) else ())'%random.choice(P+['(let v = p.m in %s)'%call('q.m'),call('q.m'),call('p.m'),call('p.m')])
    b=[random.choice(S+W()*3) for _ in range(random.randint(1,3))]+[pr()]
    if random.random()<.3: random.shuffle(b)
    main=';\n    '.join('(%s)'%x for x in b)
    if random.random()<.4: main='for i in 0 .. 3 invariant r <> 2 do\n    '+main+'\n  done'
    f='let f (c : bool) : i32\n  ensures result <> 2\n=\n  let r : mutable i32 = 0 in\n  let p : mutable view program = { m = calloc 1 1 } in\n  let q : mutable view program = { m = calloc 1 1 } in\n  '+main+';\n  r\n'
    return H+txt+f+'let main () : i32 = f true\n'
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
