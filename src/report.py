"""Regenerate the tables and check the published scope claims."""
from independent import root
import csv,sys,json
from collections import Counter
def main():
    C=list(csv.DictReader((root/'census.csv').open()))
    A=list(csv.DictReader((root/'extrema.csv').open()))
    W=[json.loads(r) for r in (root/'packing.jsonl').read_text().splitlines()]
    assert len(C)==len(A)==len(W)==2306
    counts=Counter();total=Counter();freq=Counter()
    gaps=[];exception=[]
    for ix,(c,a,w) in enumerate(zip(C,A,W),1):
        c={k:int(v) for k,v in c.items()}
        a={k:int(v) for k,v in a.items()}
        assert c['id']==a['id']==w['id']==ix
        assert all(c[k]==a[k] for k in ['n','Cl','Fr','cf'])
        n=c['n'];cf=c['cf'];nu=len(w['pack'])
        freq[n]+=1
        assert a['max_same']<=a['F']+a['Af']
        assert a['max_same']<=nu<=cf
        assert cf>=c['fac']>=2*c['a']+c['b']
        assert cf>=c['Cl']+c['Fr'] and cf>=a['F']+a['Af']
        pure=c['sq']+c['hex']==n//2+2
        if pure:
            assert c['sq']==6 and c['a']==c['Cl']==a['F']
            assert c['Fr']==c['a']+c['b']==a['Af']
            assert cf==c['Cl']+c['Fr']==nu
        if nu<cf:gaps.append(ix)
        if cf>c['Cl']+c['Fr']:exception.append(ix)
        for k,v in dict(graphs=1,pm=c['pm'],only46=pure,only468=c['sq']+c['hex']+c['oct']==n//2+2,
                        above_Cl_Fr=cf>c['Cl']+c['Fr'],above_face=cf>c['fac'],
                        above_pack=cf>nu,above_F_Af=cf>a['F']+a['Af']).items():
            counts[n,k]+=v;total[k]+=v
    assert [freq[n] for n in range(8,33,2)]==[1,0,1,1,2,2,8,8,32,57,185,466,1543]
    assert gaps==[790,1566] and exception[0]==26
    assert list(total.values())==[2306,1611416,28,946,49,46,2,10]
    table='n,'+','.join(total)+'\n'
    for n in range(8,33,2):table+=str(n)+','+','.join(str(counts[n,k]) for k in total)+'\n'
    table+='total,'+','.join(map(str,total.values()))+'\n'
    if sys.argv[1:]==['--write']:(root/'summary.csv').write_text(table)
    elif sys.argv[1:]==['--check']:assert table==(root/'summary.csv').read_text()
    else:raise SystemExit('use --check or --write')
    print(table,end='')
if __name__=='__main__':main()
