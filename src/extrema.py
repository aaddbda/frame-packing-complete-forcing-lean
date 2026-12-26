"""Independent lower and upper checks for matching-specific maxima on a sample."""
from independent import root,read,transversal
import csv

def minimum_rows(seq):
    rows=[]
    for r in sorted(set(seq),key=lambda x:(x.bit_count(),x)):
        if not any(r&u==u for u in rows):rows.append(r)
    return rows

def check(line,d):
    pm=read(line)[-1]
    for key in ('F','Af'):
        k=int(d[key])
        attained=False
        for m in pm:
            rows=minimum_rows((m&~n if key=='F' else n&~m) for n in pm if m!=n)
            if not attained and transversal(rows,k-1) is not None:continue
            attained=True
            assert transversal(rows,k) is not None,(d['id'],key,m)
        assert attained,(d['id'],key)
def main():
    n=0
    rows=list(csv.DictReader((root/'extrema.csv').open()))
    for line,d in zip((root/'triangulations.txt').read_text().splitlines(),rows):
        if int(d['id'])<=55 or int(d['id']) in [790,1566]:
            check(line,d);n+=1
    assert n==57
    print('Independent F and Af lower/upper checks:',n)
if __name__=='__main__':main()
