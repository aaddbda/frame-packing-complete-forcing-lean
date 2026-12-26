"""Independent exact checker. Uses only Python's standard library.
All masks use the sorted dual endpoints, except S in the C++ census.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
from functools import lru_cache
import csv, sys, json
root=Path(__file__).resolve().parents[1]/'results'
def bits(s):
    while s:
        yield s&-s
        s &= s-1

def read(line):
    t,r=line.split()
    rot=[[ord(c)-97 for c in w] for w in r.split(',')]
    assert int(t)==len(rot)
    dart={(i,j):(j,rot[j][rot[j].index(i)-1]) for i,w in enumerate(rot) for j in w}
    assert len(dart)==6*len(rot)-12
    e0=[d for d in dart if d[0]<d[1]]
    E=sorted(e0)
    # Walk oriented faces. Each 3-orbit gives a vertex of the cubic graph.
    point={}
    for d in dart:
        f=dart[d];g=dart[f]
        assert dart[g]==d and d!=f
        point[d]=min(d,f,g)
    G={v:{} for v in point.values()}
    faces=[0]*len(rot)
    for k,(i,j) in enumerate(E):
        u,v=point[i,j],point[j,i]
        assert u!=v and v not in G[u]
        G[u][v]=G[v][u]=1<<k
        faces[i]|=1<<k;faces[j]|=1<<k
    assert len(G)==2*len(rot)-4 and all(len(w)==3 for w in G.values())
    col={min(G):0}; todo=list(col)
    for u in todo:
        for v in G[u]:
            if v not in col:
                col[v]=1-col[u];todo.append(v)
            assert col[v]!=col[u]
    assert len(col)==len(G)
    # Permanent by subset recursion on one shore, retaining the actual monomials.
    B=sorted(v for v in G if col[v]==0)
    W=sorted(v for v in G if col[v]==1)
    A=[[(1<<W.index(v),w) for v,w in G[u].items()] for u in B]
    @lru_cache(None)
    def perm(mask):
        if mask==0:return (0,)
        return tuple(m|e for j,e in A[mask.bit_count()-1] if j&mask for m in perm(mask^j))
    pm=perm((1<<len(B))-1)
    perm.cache_clear()
    return rot,E,e0,G,faces,pm

def face_pack(rot,E):
    # Two facial frames meet on a given edge. The conflict graph is
    # bipartite (the three bichromatic dual subgraphs, with split vertices).
    F=[]
    for i,v in enumerate(rot):
        for parity in [0,1]:
            F.append(sum(1<<E.index(tuple(sorted((i,j)))) for j in v[parity::2]))
    adj=[[j for j,g in enumerate(F) if f&g and i!=j] for i,f in enumerate(F)]
    side={}
    for u in range(len(F)):
        if u in side:continue
        side[u]=0;q=[u]
        for i in q:
            for j in adj[i]:
                if j not in side:side[j]=1-side[i];q.append(j)
                assert side[j]!=side[i]
    mt={}
    def augment(i,seen):
        for j in adj[i]:
            if j in seen:continue
            seen.add(j)
            if j not in mt or augment(mt[j],seen):mt[j]=i;return True
        return False
    L={i for i in side if not side[i]}
    for i in sorted(L):augment(i,set())
    Z=L-set(mt.values());queue=sorted(Z)
    for i in queue:
        for j in adj[i]:
            if j not in Z and (not side[i] or mt[i]==j):
                Z.add(j);queue.append(j)
    P=[f for i,f in enumerate(F) if (i in L)==(i in Z)]
    assert len(P)==len(F)-len(mt)
    return P

def pack(rows,k,free):
    # Exhaust every way to use a scarce edge, including leaving it unused.
    if not k:return []
    R=[r for r in rows if r&free==r]
    if len(R)<k or sum(r.bit_count() for r in R[:k])>free.bit_count():return None
    used=0;ans=[]
    for r in R:
        if not used&r:
            ans.append(r);used|=r
            if len(ans)==k:return ans
    count=Counter(b for r in R for b in bits(r))
    b=min(count,key=count.get)
    for r in R:
        if r&b:
            ans=pack(R,k-1,free^r)
            if ans is not None:return [r]+ans
    return pack(R,k,free^b)

def transversal(rows,k):
    # Independent decision search: branch by inclusion or deletion of
    # a high-frequency edge of the shortest unsatisfied constraint.
    if not rows:return 0
    if not k or 0 in rows:return None
    target=min(rows,key=int.bit_count)
    freq=Counter(b for r in rows for b in bits(r) if b&target)
    b=max(freq,key=freq.get)
    sub=transversal([r for r in rows if not r&b],k-1)
    if sub is not None:return sub|b
    if b==target:return None
    return transversal([r&~b for r in rows],k)

def minimal(pm):
    allrows=sorted({m&~n for m in pm for n in pm if m!=n},key=lambda x:(x.bit_count(),x))
    rows=[]
    for r in allrows:
        if not any(r&u==u for u in rows):rows.append(r)
    return rows

def check(line,d):
    rot,E,e0,G,F,pm=read(line)
    i=d['id'];k=d['cf']
    assert len(pm)==d['pm']
    S=sum(1<<E.index(e0[b.bit_length()-1]) for b in bits(d['S']))
    assert S.bit_count()==k
    # For all graphs test the ordered condition using bitsets of matchings.
    owns=[0]*len(E)
    for j,m in enumerate(pm):
        for b in bits(m&S):owns[b.bit_length()-1]|=1<<j
    for j,m in enumerate(pm):
        common=(1<<len(pm))-1
        for b in bits(m&S):common&=owns[b.bit_length()-1]
        assert common==1<<j
    P=face_pack(rot,E)
    assert len(P)==d['fac']
    record={'id':i,'pack':P}
    if i<=55 or k!=len(P) or k!=d['Cl']+d['Fr']:
        # Explicitly grow disjoint families of alternating faces.
        best=fr=0
        for m in pm:
            alt=[f for f in F if (f&m).bit_count()*2==f.bit_count()]
            fr=max(fr,len(alt))
            if len(alt)<=best:continue
            def visit(left,used,size):
                nonlocal best
                best=max(best,size)
                while left and size+len(left)>best:
                    f=left.pop()
                    if not f&used:visit(left.copy(),used|f,size+1)
            visit(alt,0,0)
        assert (best,fr)==(d['Cl'],d['Fr'])
        rows=minimal(pm)
        record.update(rows=len(rows),Cl=best,Fr=fr)
        if k>len(P):
            for target in range(k,len(P),-1):
                ans=pack([r for r in rows if r.bit_count()<=5],target,(1<<len(E))-1)
                if ans is None:ans=pack(rows,target,(1<<len(E))-1)
                if ans is not None:
                    P=ans;break
            record['pack']=P
        if len(P)<k:
            assert transversal(rows,k-1) is None
        # A witness for the upper bound and an independent lower certificate.
        assert all(S&r for r in rows)
        assert all(r in rows or any(r&x==x for x in rows) for r in P)
    assert len(P)<=k and all(not a&b for a,b in combinations(P,2))
    # For facial frames flip the face. Nonfacial packing members above
    # are minimal ordered differences, hence frames of one component.
    pmset=set(pm)
    for r in P:
        if i<=55 or k!=d['fac'] or k!=d['Cl']+d['Fr']:
            if r in rows:continue
        assert any(any(m&f==r and m^f in pmset for m in pm)
                   for f in F if r&f==r and 2*r.bit_count()==f.bit_count())
    return record
def main():
    lines=(root/'triangulations.txt').read_text().splitlines()
    records=list(csv.DictReader((root/'census.csv').open()))
    assert len(lines)==len(records)==2306
    out=[];gaps=[]
    for i,(line,row) in enumerate(zip(lines,records),1):
        d={k:int(v) for k,v in row.items()};assert d['id']==i
        c=check(line,d)
        if len(c['pack'])<d['cf']:
            gaps.append((i,len(c['pack']),d['cf']));print('strict gap',gaps[-1],flush=True)
        out.append(json.dumps(c,separators=(',',':'))+'\n')
    path=root/'packing.jsonl'
    if sys.argv[1:]==['--check']:assert path.read_text()==''.join(out)
    elif sys.argv[1:]==['--write']:path.write_text(''.join(out))
    else:raise SystemExit('use --check or --write')
    print('independent:',len(out),'graphs,',sum('"rows"' in s for s in out),'full difference lists, gaps:',gaps)
if __name__=='__main__':main()
