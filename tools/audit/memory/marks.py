# Usage: python3 marks.py <piac> <seed> <programs>
# Look for interface marks that miss what a call keeps: random functions, whose
# `@derived(stores(...))` is read from the source (src/syntax/Stores.cpp), against
# what IRGen finds in their bodies (ADR 0141 step 2b). `missed` should be 0; a mark
# that says too much is counted as `kept, not needed`.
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
    for i in range(random.randint(1,4)):
        txt+=callee('f%d'%i,False,have); have.append(('f%d'%i,False))
    sig=''.join('  let %s : (c : bool) -> (x : borrowed(program) mutable [u8]) -> usize%%s\n'%n for n,_ in have)
    return len(have),'module Z : z\n\ninterface z = sig\n'+sig+'end\n\n'+H+txt
def one(i):
    n,src=prog_[i]; d=D+f'/m{seed}_{i}'; os.makedirs(d,exist_ok=True); f=d+'/z.pia'
    open(f,'w').write(src.replace('usize%s\n','usize\n'))
    run=lambda *a: subprocess.run([piac,'--no-lint',*a,f],capture_output=True,text=True)
    r=run('--emit=interface','-o',d)
    if r.returncode: return ['interface: '+r.stderr[:80]]
    marks=re.findall(r'let f\d.*',open(d+'/Z.z.piai').read())
    r=run('--verify'); out=[]
    if 'did not see it' in r.stderr: return ['missed '+f]
    e=re.search(r'error: (.*)',r.stderr)
    if e: subprocess.run(['rm','-r',d]); return ['refused: '+re.sub("'.*?'","_",e.group(1)[:70])]
    # What the body really keeps: promise that nothing is, and see who objects.
    open(f,'w').write(src.replace('usize%s\n','usize @stores()\n')); q=run('--verify')
    for k,m in enumerate(marks):
        lie=("'f%d' says by @stores"%k) in q.stderr
        said='stores("x")' in m
        out.append('kept' if lie and said else 'kept, not needed' if said else 'missed '+f if lie else 'not kept')
    if not any('needed' in o or 'missed' in o for o in out): subprocess.run(['rm','-r',d])
    return out
prog_=[prog() for _ in range(n)]
with ThreadPoolExecutor(int(os.environ.get('J','4'))) as e: c=Counter(o for l in e.map(one,range(n)) for o in l)
for k,v in c.most_common(12): print(v,k)
