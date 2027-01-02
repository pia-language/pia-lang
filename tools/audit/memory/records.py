# Usage: python3 records.py <piac> <seed> <programs>
# loans.py, with records of two buffers that are built just before a write.
import os,random,sys
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'loans.py')).read()
src=src.replace("let mk (xs","let pair = type { a : [i32]; b : [i32] }\nlet nest = type { p : pair; c : [i32] }\nlet mk (xs",1)
i=src.index("def body(k)")
src=src[:i]+'''
S=['xs','ys','z','v.at','w.at','h.a.at','h.b.at','b.arr','xs.[0 .. 1]','xs.[1 .. 2]','ys.[0 .. 1]','pick v','pick w','first h c','bs','cv','cv.[0 .. 1]','(if c then v.at else w.at)']
def probe():
    s,t,u=(random.choice(S) for _ in range(3)); w=random.choice(W+['set_bs','cv.[0] <- (if cv.[0] = 9 then 7 else 9)','bump cv'][1:])
    n=random.random()
    if n<.3: pre='let m = { p = { a = %s; b = %s }; c = %s } in '%(s,t,u); r=random.choice(['m.p.a','m.p.b','m.c'])
    elif n<.5: pre='let q : pair = { a = %s; b = %s } in let m : nest = { p = q; c = %s } in '%(s,t,u); r=random.choice(['m.p.a','m.p.b','m.c','q.a'])
    elif n<.7: pre='let q = %s in let m : pair = { a = q; b = %s } in '%(s,t); r=random.choice(['m.a','m.b','q'])
    else: pre='let m : pair = { a = %s; b = %s } in '%(s,t); r=random.choice(['m.a','m.b'])
    if n<.3: pre=pre.replace('let m =','let m : nest =')
    k=random.choice([r,r,s])
    if random.random()<.2: w='(if c then %s else ())'%w
    return '(if len xs > 0 then (%sif len %s > 0 then (let x = %s.[0] in %s; if len %s > 0 then (if %s.[0] <> x then r <- 2 else ()) else ()) else ()) else ())'%(pre,r,r,w,k,r)
'''+src[i:]
src=src.replace("random.choice(['xs.[..]','pick v','w.at','h.b.at','first h c']))+ini","random.choice(['xs.[..]','pick v','w.at','h.b.at','first h c']))+BS+ini")
src=src.replace("def prog():","BS='let bs : mutable [i32; 2] = [1; 1] in\\n  let cv : mutable [i32] = bs.[..] in\\n  '\ndef prog():",1)
src=src.replace("range(random.randint(0,3))","range(random.randint(0,1))").replace("body(random.randint(1,3))","body(random.choice([0,0,1]))")
src=src.replace("most_common(20)","most_common(30)")
exec(compile(src,'fz','exec'))
