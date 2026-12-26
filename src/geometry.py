"""Compare the labelled triangles, face phases and conflicts to primal cycles."""
from families import build, edge
from itertools import combinations
from independent import root
import json

def check(par):
    E,G,faces,F,_,_=build(par)
    T=len(par)==3
    n=[2*p-(not T) for p in par]
    count=len(par)
    tops=[('t',i) for i in range(count)]
    bots=[('b',i) for i in range(count)]
    labels=[('s',i,z) for i,N in enumerate(n) for z in range(N)]
    labels+= [t for pair in zip(tops,bots) for t in pair]
    assert len(set(labels))==len(faces)==len(labels)
    boundaries=dict(zip(labels,faces))
    def cycle(face):
        return [edge(a,b) for a,b in zip(face,face[1:]+face[:1])]
    def phases(face):
        e=cycle(face)
        return {frozenset(e[::2]),frozenset(e[1::2])}
    tri=[frozenset(tops),frozenset(bots)] if T else []
    ladders=[]
    for i,N in enumerate(n):
        P=len(tri)
        a=list(range(P,P+2*(N+1),2)); b=[v+1 for v in a]
        ladders.append((a,b))
        x,y=(tops[(i+1)%3],bots[i-1]) if T else (tops[1-i],bots[1-i])
        chain=[x]+[('s',i,z) for z in range(N)]+[y]
        for u,v in zip(chain,chain[1:]):
            tri.extend(frozenset([w,u,v]) for w in (tops[i],bots[i]))
    assert len(tri)==len(set(tri))==len(G)
    for v,t in enumerate(tri):
        assert t=={k for k,face in boundaries.items() if v in face}
    assert set(E)=={(u,v) for u,v in combinations(range(len(G)),2) if len(tri[u]&tri[v])==2}
    conflict=set()
    def meets(a,b):conflict.add(frozenset([a,b]))
    for i,(a,b) in enumerate(ladders):
        N=n[i]
        for z in range(N):
            sq=('s',i,z)
            for t in (tops[i],bots[i]):meets(t,sq)
            if z:meets(sq,('s',i,z-1))
            assert phases(boundaries[sq])=={
                frozenset([edge(a[z],b[z]),edge(a[z+1],b[z+1])]),
                frozenset([edge(a[z],a[z+1]),edge(b[z],b[z+1])])}
        if T:
            j=(i+1)%3
            c,d=ladders[i-1]; g,h=ladders[j]
            P=edge(0,a[0]); Q=edge(1,b[-1]); C=edge(b[0],g[-1])
            Pa=edge(0,c[0]); Ca=edge(d[0],a[-1]); Qb=edge(1,h[-1])
            up=([Pa,Ca],[P,edge(c[0],d[0])])
            dn=([Q,edge(g[-1],h[-1])],[Qb,C])
            for u,v in [(tops[i],tops[j]),(bots[i],bots[j]),(bots[i],tops[j]),
                        (('s',i,0),tops[j]),(bots[i],('s',j,n[j]-1))]:meets(u,v)
        else:
            j=1-i; c,d=ladders[j]
            up=([edge(c[0],d[0])],[edge(a[0],c[0]),edge(a[-1],d[0])])
            dn=([edge(c[-1],d[-1])],[edge(b[0],c[-1]),edge(b[-1],d[-1])])
            for u in (tops[i],bots[i]):
                for v in (tops[j],bots[j]):meets(u,v)
            meets(tops[i],('s',j,0));meets(bots[i],('s',j,n[j]-1))
        for row,face,extra in [(a,tops[i],up),(b,bots[i],dn)]:
            rail=[edge(x,y) for x,y in zip(row,row[1:])]
            assert phases(boundaries[face])=={frozenset(rail[r::2]+extra[r]) for r in [0,1]}
    assert conflict=={frozenset([a,b]) for a,b in combinations(labels,2)
                      if set(boundaries[a])&set(boundaries[b])}
    return len(tri),len(faces)*2
if __name__=='__main__':
    data=json.loads((root/'families.json').read_text())
    tests=[check(row['parameters']) for row in data]
    print('Dual/primal checks:',len(tests),'cases,',sum(i for i,j in tests),
          'vertices,',sum(j for i,j in tests),'facial frames, all conflicts checked')
