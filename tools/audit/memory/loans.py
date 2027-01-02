# Usage: python3 loans.py <piac> <seed> <programs>
# Look for false proofs about loans of locals: programs proved to never return
# 2 that do. Buffers xs, ys; views v, w; a record of views h; loans in loops,
# branches and calls. A round trip writes a buffer (or a view) between two
# reads of a view.
import random,subprocess,sys,os,re
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
piac,seed,n=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
D=os.environ.get('AUDIT_DIR','/tmp/audit'); os.makedirs(D,exist_ok=True)
random.seed(seed)
H='''let view = type { at : [i32]; n : i32 }
let duo = type { a : view; b : view }
let cell = type { arr : [i32; 2]; k : i32 }
let mk (xs : borrowed [i32]) : borrowed(xs) view
  ensures result.at = xs
= { at = xs; n = 0 }
let pick (a : borrowed view) : borrowed(a) [i32]
  ensures result = a.at
= a.at
let first (d : borrowed duo) (c : bool) : borrowed(d) [i32]
  ensures len result = len d.a.at || len result = len d.b.at
= if c then d.a.at else d.b.at
let bump (@keeps h : inout mutable [i32]) : unit = if len h > 0 then h.[0] <- (if h.[0] = 9 then 7 else 9) else ()
let bumpb (@keeps h : inout mutable cell) : unit = h.arr.[0] <- (if h.arr.[0] = 9 then 7 else 9)
let poke (v : inout mutable view) : unit = if len v.at > 0 then v.at.[0] <- (if v.at.[0] = 9 then 7 else 9) else ()
let pokeb (d : inout mutable duo) : unit = if len d.b.at > 0 then d.b.at.[0] <- (if d.b.at.[0] = 9 then 7 else 9) else ()
let fresh (h : out mutable [i32]) : unit = for i in 0 .. len h do h.[i] <- 4 done

'''
W=['xs.[0] <- (if xs.[0] = 9 then 7 else 9)','ys.[0] <- (if ys.[0] = 9 then 7 else 9)','bump xs','bump ys','bumpb b','b.arr.[0] <- (if b.arr.[0] = 9 then 7 else 9)','bump b.arr','xs <- [5; 5]','ys <- [5; 5]','fresh xs','fresh ys.[0 .. 1]','(let s : mutable = xs.[0 .. 1] in s.[0] <- (if s.[0] = 9 then 7 else 9))','(let s : mutable = ys.[..] in bump s)','b <- { arr = [6; 6]; k = 2 }','(let g = (let [inout xs] (u : i32) : unit => xs.[0] <- u) in g (if xs.[0] = 9 then 7 else 9))']+['poke v','poke w','poke h.a','pokeb h','(let m : mutable view = v in poke m)']*3
V=['v','w','h.a','h.b']
E=['mk xs','mk ys','mk b.arr','mk xs.[0 .. 1]','mk ys.[1 .. 2]','v','w','h.a','h.b','mk (first h c)','{ at = first h c; n = 4 }','{ at = xs; n = 1 }','{ at = b.arr; n = 1 }','{ at = ys.[0 .. 1]; n = 1 }','{ at = pick v; n = 2 }','{ at = pick h.b; n = 2 }','{ at = w.at; n = 2 }','{ at = z; n = 3 }','(if c then v else w)','(if c then mk xs else w)','(let s = xs.[..] in mk s)']
def st(d=0):
    k=random.random()
    if k<.35: return 'v <- '+random.choice(E)
    if k<.6: return 'w <- '+random.choice(E)
    if k<.7: return 'h <- { a = %s; b = %s }'%(random.choice(E),random.choice(E))
    if k<.73: return random.choice(['h.a <- ','h.b <- '])+random.choice(E)
    if k<.76: return random.choice(['v.at <- ','w.at <- ','h.b.at <- '])+random.choice(['xs','ys.[0 .. 1]','pick w','h.a.at','w.at'])
    if k<.8 or d>1: return random.choice(W)
    if k<.9: return '(if c then %s else %s)'%(st(d+1),random.choice(['()',st(d+1)]))
    if k<.95: return 'for j in 0 .. 2 do %s done'%st(d+1)
    return '(let t = %s in %s <- t)'%(random.choice(E),random.choice(['v','w']))
def probe():
    v=random.choice(['v.at','w.at','h.a.at','h.b.at','z','xs','ys','b.arr'])
    w=random.choice(W)
    if random.random()<.25: w='(if c then %s else ())'%w
    if random.random()<.15: w='%s; %s'%(st(),w)
    return '(if len %s > 0 then (let x = %s.[0] in %s; if len %s > 0 then (if %s.[0] <> x then r <- 2 else ()) else ()) else ())'%(v,v,w,v,v)
def body(k):
    ss=[st() for _ in range(k)]+[probe()]
    random.shuffle(ss)
    return ['(%s)'%s for s in ss]
def prog():
    pre=['(%s)'%st() for _ in range(random.randint(0,3))]
    shape=random.choice(['line','for','while','cond'])
    b=';\n    '.join(body(random.randint(1,3)))
    if shape=='line': main=b
    elif shape=='for': main='for i in 0 .. 3 invariant r <> 2 do\n    '+b+'\n  done'
    elif shape=='while': main='while i < 3 invariant r <> 2 && i <= 3 decreases 3 - i do\n    '+b+';\n    i <- i + 1\n  done'
    else: main='while (%s;\n    i < 3) invariant r <> 2 && i <= 3 decreases 3 - i do\n    '%b+';\n    '.join(body(1)[:1])+';\n    i <- i + 1\n  done'
    ini='let i : mutable usize = 0 in\n  ' if shape in('while','cond') else ''
    return H+'''let f (c : bool) : i32
  ensures result <> 2
=
  let r : mutable i32 = 0 in
  let xs : mutable [i32; 2] = [1; 1] in
  let ys : mutable [i32; 2] = [1; 1] in
  let b : mutable cell = { arr = [1; 1]; k = 0 } in
  let v : mutable view = %s in
  let w : mutable view = %s in
  let h : mutable duo = { a = mk xs; b = mk ys } in
  let z = %s in
  '''%(random.choice(['mk xs','mk ys']),random.choice(['mk ys','mk b.arr']),random.choice(['xs.[..]','pick v','w.at','h.b.at','first h c']))+ini+''.join(s+';\n  ' for s in pre)+main+';\n  r\nlet main () : i32 = f true\n'
def one(i):
    b=f'{D}/{seed}_{i}';open(b+'.pia','w').write(prog_[i])
    try: r=subprocess.run([piac,'--emit=obj','--no-lint','-o',b+'.o',b+'.pia'],capture_output=True,text=True,timeout=60)
    except subprocess.TimeoutExpired: os.remove(b+'.pia'); return 'timeout'
    if r.returncode:
        os.path.exists(b+'.o') and os.remove(b+'.o')
        e=re.search(r'error: (.*)',r.stderr); m=e.group(1)[:90] if e else ('unproved' if 'failed:' in r.stdout+r.stderr else 'crash %d'%r.returncode)
        if not m.startswith(('crash','operand')) and not os.environ.get('KEEP'): os.remove(b+'.pia')
        return re.sub('[0-9]+:[0-9]+','N',re.sub("'.*?'","_",m))
    subprocess.run(['cc','-no-pie',b+'.o','-o',b]); x=subprocess.run([b]).returncode
    os.remove(b+'.o');os.remove(b)
    if x==2: return 'FALSE PROOF'
    os.remove(b+'.pia'); return 'proved, exit %d'%x
prog_=[prog() for _ in range(n)]
with ThreadPoolExecutor(int(os.environ.get('J','4'))) as e: c=Counter(e.map(one,range(n)))
for k,v in c.most_common(20): print(v,k)
