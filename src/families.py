"""Direct primal constructions, deterministic family tests and compact certificates."""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
import sys,json
from independent import read,bits,root
def edge(x,y):return tuple(sorted((x,y)))
def build(par):
    theta=len(par)==3
    rows=[];marks=set();internal=set();faces=[];offset=2 if theta else 0
    for i,p in enumerate(par):
        n=2*p+int(theta)
        a=list(range(offset,offset+2*n,2));b=list(range(offset+1,offset+2*n,2))
        offset+=2*n;rows.append((a,b))
        for j in range(n):
            w=edge(a[j],b[j]);internal.add(w)
            if j%2==(0 if theta and i<2 else 1):marks.add(w)
            if j+1==n:continue
            faces.append([a[j],a[j+1],b[j+1],b[j]])
            for v in (a,b):internal.add(edge(v[j],v[j+1]))
            if theta:
                X=(0<j<n-2) if i<2 else j<2
                row=(1-j%2) if X else j%2
            else:row=j%2
            v=rows[-1][row]
            marks.add(edge(v[j],v[j+1]))
    E=set(internal)
    if theta:
        for i,(a,b) in enumerate(rows):
            d,e=rows[i-1];f,g=rows[(i+1)%3]
            E.update([edge(0,a[0]),edge(1,b[-1]),edge(b[0],f[-1])])
            faces.extend([[0]+a+[e[0],d[0]],[1]+b[::-1]+[f[-1],g[-1]]])
    else:
        A,B=rows
        for i,j in product(range(2),repeat=2):E.add(edge(A[j][-i],B[i][-j]))
        marks.add(edge(A[0][0],B[0][0]))
        for U,V in [(A,B),(B,A)]:
            for r in range(2):faces.append(U[r]+[V[1][-r],V[0][-r]])
    E=sorted(E);assert marks<=set(E)
    adj=[{} for _ in range(offset)]
    for i,(a,b) in enumerate(E):adj[a][b]=adj[b][a]=1<<i
    assert all(len(w)==3 for w in adj)
    assert offset+len(faces)==len(E)+2
    F=[]
    for v in faces:
        assert len(set(v))==len(v) and len(v)%2==0
        F.append(sum(adj[a][b] for a,b in zip(v,v[1:]+v[:1])))
    assert all(sum((f>>i)&1 for f in F)==2 for i in range(len(E)))
    assert all((f&g).bit_count()<=1 for f,g in combinations(F,2))
    col={0:0};q=[0]
    for a in q:
        for b in adj[a]:
            if b not in col:col[b]=1-col[a];q.append(b)
            assert col[b]!=col[a]
    assert len(q)==offset
    for u,v in combinations(range(offset),2):
        w=next(t for t in range(3) if t!=u and t!=v)
        seen={u,v,w};q=[w]
        for a in q:
            for b in adj[a]:
                if b not in seen:seen.add(b);q.append(b)
        assert len(q)==offset-2
    S=sum(1<<i for i,e in enumerate(E) if e in marks)
    I=sum(1<<i for i,e in enumerate(E) if e in internal)
    return E,adj,faces,F,S,I

def count(par):
    def tile(n):
        a,b=1,1
        for _ in range(n):a,b=b,a+b
        return a
    if len(par)==2:
        a,b=(2*p for p in par)
        return tile(a)*tile(b)+tile(a-2)*tile(b-2)+2*tile(a-1)+2*tile(b-1)
    total=0
    for i,j,c in product(range(3),range(3),range(8)):
        t=1
        for k,p in enumerate(par):
            L=int(i==k);R=int(j==k);C=(c>>k)&1;D=(c>>((k-1)%3))&1
            if L+D!=C+R:t=0;break
            if L==C:t*=tile(2*p+1-L-R)
        total+=t
    return total

def theta_witnesses(par,E,m):
    """Produce forcing and anti-forcing sets of a given matching as in Section 5."""
    index={e:1<<i for i,e in enumerate(E)}
    def b(u,v):return index[edge(u,v)]
    u=2
    G=[]
    for p in par:
        a=list(range(u,u+4*p+2,2));d=[v+1 for v in a];u+=4*p+2
        G.append((a,d))
    C=[b(d[0],G[(i+1)%3][0][-1]) for i,(a,d) in enumerate(G)]
    c=sum(bool(w&m) for w in C)
    force=anti=0
    if c==1:
        anti=sum(w for w in C if not w&m)
    for i,(a,d) in enumerate(G):
        p=par[i];n=2*p
        V=[b(x,y) for x,y in zip(a,d)]
        X=[b(z[j],z[j+1]) for j in range(n) for z in [a if j%2 else d]]
        Y=[b(z[j],z[j+1]) for j in range(n) for z in [d if j%2 else a]]
        if m&sum(X)==sum(X) or m&sum(Y)==sum(Y):
            if not m&sum(X):X,Y=Y,X
            force|=X[0]|X[1]
            anti|=V[2]|sum(Y[1:])
            continue
        L=bool(C[i]&m);R=bool(C[i-1]&m)
        H=[j for j in range(n) if X[j]&m]
        assert H==[j for j in range(n) if Y[j]&m]
        if c==1 and (L or R):
            force|=sum(V[::2])&m
            force|=sum((X[j] if 0<j<n-1 else Y[j]) for j in H)
        else:
            force|=sum(V[1::2])&m
            force|=sum((X[j] if j<2 else Y[j]) for j in H)
        # When all strips are ordinary only newly paired gaps entirely
        # inside the current residual interval need individual marks.
        holes=[j for j in range(n) if j not in H and
               not(c==1 and ((j==0 and L) or (j==n-1 and R)))]
        assert len(holes)>=(1 if c==1 else 2)
        anti|=sum(V[j+(j%2==0)] for j in H)
        anti|=X[holes[0]]|sum(Y[j] for j in holes[1:])
    assert force.bit_count()<=sum(par) and not force&~m
    assert anti.bit_count()<=2*sum(par) and not anti&m
    return force,anti

def double_witnesses(par,E,m,S,I):
    """Construct the two matching-specific bounds. Rails X and Y alternate rows."""
    index={e:1<<i for i,e in enumerate(E)}
    def b(u,v):return index[edge(u,v)]
    used=(m&~I).bit_count()
    assert used in (0,2,4)
    force=S&m if used!=2 else 0
    anti=S&~m if used==0 else 0
    offset=0
    for i,p in enumerate(par):
        n=2*p-1
        A=list(range(offset,offset+4*p,2));offset+=4*p
        V=[b(v,v+1) for v in A]
        X=[b(v+1-j%2,v+3-j%2) for j,v in enumerate(A[:-1])]
        Y=[b(v+j%2,v+2+j%2) for j,v in enumerate(A[:-1])]
        H=sum(Y)+sum(V[1::2])
        if used==2:
            if bool(m&X[0])!=bool(m&Y[0]):
                force|=m&(X[0]|X[1]|Y[0]|Y[1])
                anti|=(sum(X[1:])+sum(Y[1:])+V[2])&~m
            else:
                force|=H&m
                anti|=H&~m
        elif used==4:
            if i==0:anti|=((H^Y[0])|X[0]|V[0])&~m
            else:anti|=(H^Y[0]^Y[-1])&~m
    assert force.bit_count()<=sum(par) and not force&~m
    assert anti.bit_count()<=2*sum(par)-1 and not anti&m
    return force,anti

def evaluate(par):
    E,G,faces,F,S,I=build(par)
    theta=len(par)==3;P=sum(par);n=len(G)
    cf=3*P+(2 if theta else -1)
    fr=2*P-2+(min(2,par.count(2)) if theta else 0)
    assert S.bit_count()==cf
    # Memoized counting by the first uncovered primal vertex. Does not
    # enumerate millions of matchings in the long examples.
    def step(L):
        x=(L&-L).bit_length()-1
        for y,w in G[x].items():
            if L>>y&1:yield L^(1<<x)^(1<<y),w
    @lru_cache(None)
    def number(L):
        return sum(number(q) for q,w in step(L)) if L else 1
    def match(L):
        if not L:yield 0;return
        for q,w in step(L):
            if number(q):
                for m in match(q):yield m|w
    allv=(1<<n)-1;pm=number(allv)
    assert pm==count(par)
    info=dict(parameters=par,n=n,pm=pm,cf_formula=cf,F_formula=P,Af_formula=2*P-(not theta),Fr_formula=fr,full=(pm<=30000))
    if pm<=30000:
        M=list(match(allv)); assert len(M)==pm
        owns=[0]*len(E);best=0
        for i,m in enumerate(M):
            for b in bits(m):owns[b.bit_length()-1]|=1<<i
            best=max(best,sum(2*(f&m).bit_count()==f.bit_count() for f in F))
        assert best==fr,(par,best,fr)
        for i,m in enumerate(M):
            common=(1<<pm)-1
            for b in bits(m&S):common&=owns[b.bit_length()-1]
            assert common==1<<i
            if theta:
                # PM indices sharing all but at most one internal edge.
                z=w=(1<<pm)-1
                for b in bits(m&I):
                    d=owns[b.bit_length()-1]
                    w=(w&d)|z;z&=d
                assert w==1<<i
                force,anti=theta_witnesses(par,E,m)
            else:
                force,anti=double_witnesses(par,E,m,S,I)
            a=b=(1<<pm)-1
            for bit in bits(force):a&=owns[bit.bit_length()-1]
            for bit in bits(anti):b&=~owns[bit.bit_length()-1]
            assert a==b==1<<i,(par,i,m,force,anti)
    if par in [(2,2,2),(3,3)]:
        info.update(edges=E,cycles=faces,marks=[j for j in range(len(E)) if S>>j&1])
        # Identify the generator entry by propagating the isomorphism
        # across a rooted directed edge of the oriented triangulation.
        idx=790 if theta else 26
        line=(root/'triangulations.txt').read_text().splitlines()[idx-1]
        R=read(line)[0]
        dual=[[next(j for j,g in enumerate(F) if j!=i and g&G[u][v])
               for u,v in zip(face,face[1:]+face[:1])] for i,face in enumerate(faces)]
        def extend(a,b,dirn):
            D={0:a,dual[0][0]:b};todo=[0,dual[0][0]]
            for u in todo:
                w=R[D[u]]
                if len(w)!=len(dual[u]):return
                x=next(z for z in dual[u] if z in D)
                shift=w.index(D[x])-dirn*dual[u].index(x)
                for j,v in enumerate(dual[u]):
                    y=w[(shift+dirn*j)%len(w)]
                    if v not in D:
                        if y in D.values():return
                        D[v]=y;todo.append(v)
                    if D[v]!=y:return
            return [D[z] for z in range(len(R))]
        # The supplied face walks need not be consistently oriented.
        seen={0};queue=[0]
        for u in queue:
            for v in dual[u]:
                if v in seen:continue
                a,b=faces[u],faces[v]
                if set(zip(a,a[1:]+a[:1]))&set(zip(b,b[1:]+b[:1])):dual[v].reverse();faces[v]=b[:1]+b[:0:-1]
                seen.add(v);queue.append(v)
        info['cycles']=faces
        info['census_id']=idx
        info['dual_map']=next(t for a in range(len(R)) for b in R[a] for d in [1,-1] if (t:=extend(a,b,d)))
        for a,adj in enumerate(dual):
            assert {info['dual_map'][j] for j in adj}==set(R[info['dual_map'][a]])
    number.cache_clear()
    return info
def main():
    tests=[(3,3),(3,4),(4,4),(3,5),(8,12),(14,16),
           (2,2,2),(2,2,3),(2,3,2),(3,2,2),(3,3,2),(2,3,4),(3,3,3),
           (4,3,3),(5,6,7),(8,9,11)]
    data=[]
    for par in tests:
        d=evaluate(par);data.append(d)
        print(par,d['n'],d['pm'],'full' if d['full'] else 'count + structure')
    output=json.dumps(data,indent=2)+'\n'
    path=root/'families.json'
    if sys.argv[1:]==['--write']:path.write_text(output)
    elif sys.argv[1:]==['--check']:assert path.read_text()==output
    else:raise SystemExit('use --check or --write')
if __name__=='__main__':main()
