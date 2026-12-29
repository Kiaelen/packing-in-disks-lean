"""Pack the optional C++ search output into kernel-checkable Lean certificates.

Run in a scratch directory containing cells.txt, edges.txt and tree.txt.
The generated files need no C++ or Python to be checked by Lean.
"""
from functools import lru_cache
from pathlib import Path

if not __debug__:
    raise RuntimeError('Run without -O so that packing checks are enabled.')

def rows(name):
    return [list(map(int,z.split())) for z in Path(name+'.txt').read_text().splitlines()]

cells=rows('cells')
edges=rows('edges')
nodes=rows('tree')
if (len(cells), len(edges), len(nodes)) != (2275, 9618, 37706):
    raise ValueError('Witness layout changed. Keep the archived payloads and review the new search.')

def field(v,b):
    assert 0<=v<(1<<b)
    return v

def pack_cell(row):
    a,b,c,d,l,u,*cuts=row
    return field(a,17)+(field(b,17)<<17)+(field(c,17)<<34)+(field(d,17)<<51)+(field(l+1440,13)<<68)+(field(u+1440,13)<<81)

def pack_edge(row):
    i,j,p=row
    return field(i,12)+(field(j,12)<<12)+(field(p,14)<<24)

def catalog(name, data, stride, pagesize=256):
    def tree(start,end,pad):
        if end-start<=pagesize:
            v=sum(field(data[j],stride)<<((j-start)*stride) for j in range(start,end))
            return f'0x{v:X}'
        mid=((start+end)//2+pagesize//2)//pagesize*pagesize
        assert start<mid<end
        return f'if i < {mid} then\n{pad}  '+tree(start,mid,pad+'  ')+f'\n{pad}else\n{pad}  '+tree(mid,end,pad+'  ')
    body=tree(0,len(data),'  ')
    return f'def {name} (i : ℕ) : ℕ :=\n  let b : ℕ :=\n    '+body.replace('\n','\n  ')+f'\n  (b >>> ((i &&& {pagesize-1}) * {stride})) &&& {(1<<stride)-1}\n'

def prefix(*imports):
    return 'module\n'+''.join('public import '+m+'\n' for m in imports)+'\n@[expose] public section\nnamespace Twelve.Three\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 32768\n'

if __name__=='__main__':
    Path('ThreeTables.lean').write_text(prefix('ThreeAtlas')+catalog('rows',list(map(pack_cell,cells)),96)+'\n'+catalog('edgeRows',list(map(pack_edge,edges)),40),encoding='utf8')

def span_code(name,predicate,pieces):
    def join(v):
        if len(v)==1: return v[0]
        t=len(v)//2
        return '(combine '+join(v[:t])+' '+join(v[t:])+')'
    s=''
    labels=[]
    for i,n,body in pieces:
        label=name+str(i)
        s+=f'\nprivate theorem {label} : Span {predicate} {i} {i+n} := {body}\n'
        labels.append(label)
    s+=f'\ntheorem {name} : Span {predicate} {pieces[0][0]} {pieces[-1][0]+pieces[-1][1]} :=\n  {join(labels)}\n'
    return s

if __name__=='__main__':
    pieces=[]
    for i in range(0,len(edges),192):
        n=min(len(edges)-i,192)
        pieces.append((i,n,f'edgeSpan {i} {n} (by decide +kernel)'))
    Path('ThreeEdges.lean').write_text(prefix('ThreeBlock')+span_code('edgeChecked','edgeOK',pieces)+'\n#print axioms edgeChecked\n',encoding='utf8')

def pack_cuts(row):
    cuts=row[6:]
    if not cuts:
        return (0,40)
    lengths=[]
    i=0
    for stop in [2880,2880,2880,2880,1440]:
        while cuts[i]!=stop:
            i+=1
        i+=1
        lengths.append(i)
    assert i==len(cuts)
    head=field(i,8)+sum(field(z,8)<<(8*(k+1)) for k,z in enumerate(lengths[:4]))
    return (head+sum(field(z,12)<<(40+12*k) for k,z in enumerate(cuts)),40+12*len(cuts))

if __name__=='__main__':
    pieces=[]
    i=n=payload=bits=0
    for j,row in enumerate(cells):
        val,size=pack_cuts(row)
        payload+=val<<bits
        bits+=size
        n+=1
        if bits>=9600 or j+1==len(cells):
            pieces.append((i,n,f'cutSpan {i} {n} 0x{payload:X} (by decide +kernel)'))
            i+=n;n=bits=payload=0
    Path('ThreeCuts.lean').write_text(prefix('ThreeCutBlock')+span_code('cutChecked','cutOK',pieces)+'\n#print axioms cutChecked\n',encoding='utf8')



edge_ids={(i,j):t+1 for t,(i,j,p) in enumerate(edges)}
@lru_cache(maxsize=None)
def outline(n):
    *_,d,l,r=nodes[n]
    if d==-1:
        return 1,1
    lm,ld=outline(l)
    rm,rd=outline(r)
    return (1+lm+rm,1+max(ld,rd))

def children(n):
    *_,d,l,r=nodes[n]
    return d,nodes[l][d//2],nodes[r][d//2]

def pack_tree(n):
    i,j,k,a,b,c,d,l,r=nodes[n]
    if d==-1:
        ix=[(i,j),(j,k),(k,i),(j,i),(k,j),(i,k)]
        v=sum(field(edge_ids.get(z,0),14)<<(3+14*r) for r,z in enumerate(ix))
        return 7+v,87
    d,u,v=children(n)
    xl,nl=pack_tree(l)
    xr,nr=pack_tree(r)
    head=field(d,3)+(field(u,12)<<3)+(field(v,12)<<15)+(field(nl,17)<<27)
    return head+(xl<<44)+(xr<<(44+nl)),44+nl+nr

roots=[n for n,row in enumerate(nodes) if row[:3]==[0,0,0]]
assert len(roots)==12

def mk_tree(names,limit=255):
    out=prefix('ThreeTree')
    def add(n):
        nonlocal out
        i,j,k,a,b,c,d,l,r=nodes[n]
        m,depth=outline(n)
        if m<=limit:
            payload,size=pack_tree(n)
            expr=f'closeTree _ _ {depth} 0x{payload:X} (by decide +kernel)'
        else:
            add(l);add(r)
            d,u,v=children(n)
            expr=f'merge {d} {u} {v} (by decide +kernel) node{l} node{r}'
        pre='private ' if n not in names else ''
        out+=f'\n{pre}theorem node{n} : Closed ⟨{a},{b},{c}⟩ ⟨{i},{j},{k}⟩ :=\n  {expr}\n'
    for n in names:
        add(n)
    return out

if __name__=='__main__':
    Path('ThreeSearch.lean').write_text(mk_tree(roots)+'\n#print axioms node5479\n',encoding='utf8')
    cases=[]
    for a in [0,1,2]:
        group=[n for n in roots if nodes[n][3]==a]
        bs=' ∨ '.join(f'b={nodes[n][4]}' for n in group)
        cases.append(f'  · have hb : {bs} := by omega')
        cases.append('    rcases hb with '+'|'.join(['rfl']*len(group)))
        for n in group:
            c=nodes[n][5]
            cases.append(f'    · have hc : c={c} := by omega')
            cases.append('      subst c')
            cases.append(f'      exact node{n}')
    proofs='\n'.join(cases)
    final=prefix('ThreeSearch')+f"""
private theorem all_triples (a b c : ℕ) (hs : a+b+c=7) (hab : a ≤ b) (hac : a < c) :
    Closed ⟨a,b,c⟩ root := by
  have h : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases h with rfl|rfl|rfl
{proofs}

theorem triple_impossible : TripleTest := scene_reduction all_triples

theorem threeExcluded : TenMeasure.ThreeExcluded := reduction triple_impossible

end Twelve.Three
#print axioms Twelve.Three.triple_impossible
#print axioms Twelve.Three.threeExcluded
"""
    Path('ThreeFinal.lean').write_text(final,encoding='utf8')
