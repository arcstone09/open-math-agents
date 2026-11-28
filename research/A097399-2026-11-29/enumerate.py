"""Exact exhaustive certificate for all n, not a finite sampling of n."""
from itertools import permutations
from collections import defaultdict
import json
from pathlib import Path

def det(p):
    a,b,c,d,e,f,g,h,i=p
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def coeff(p):
    a,b,c,d,e,f,g,h,i=p
    # Coefficient of n in det(p+nJ), using row subtraction.
    s=(e-b)*(i-c)-(f-c)*(h-b)-(d-a)*(i-c)+(f-c)*(g-a)+(d-a)*(h-b)-(e-b)*(g-a)
    return s,det(p)

best={}
counts=defaultdict(int)
checks=[-10**9]*5
witness={}
for p in permutations(range(-4,5)):
    s,b=coeff(p)
    assert det(tuple(x+1 for x in p))==s+b
    v=(b,s+b,2*s+b,12*s+b,s)
    assert all(x<=y for x,y in zip(v,(86,104,172,972,81)))
    checks=[max(x,y) for x,y in zip(checks,v)]
    counts[s,b]+=1
    if s not in best or b>best[s][0]:best[s]=(b,p)
    for n in (0,1,2,12,13):
        if n not in witness or s*n+b>witness[n]['value']:
            witness[n]={'value':s*n+b,'slope':s,'intercept':b,'offsets':p}
print('permutations:',sum(counts.values()))
print('distinct (s,b):',len(counts))
print('maxima b,s+b,2s+b,12s+b,s:', checks)
print('witnesses:',json.dumps(witness,indent=2))
# Upper hull for every real n, useful as an independent check.
from fractions import Fraction
hull=[]
for s,(b,p) in sorted(best.items()):
    start=None
    while hull:
        sp,bp,pp,tp=hull[-1]
        start=Fraction(bp-b,s-sp)
        if tp is None or start>tp:break
        hull.pop()
    hull.append((s,b,p,start if hull else None))
print('upper hull (s,b,start):',[(s,b,str(t)) for s,b,p,t in hull])
out={'permutations':sum(counts.values()),'coefficient_pairs':len(counts),'bounds':checks,'witnesses':witness,'upper_hull':[{'s':s,'b':b,'start':str(t),'offsets':p}for s,b,p,t in hull]}
Path(__file__).with_name('certificate.json').write_text(json.dumps(out,indent=2)+'\n')
Path(__file__).with_name('slope_bounds.tsv').write_text('slope\tmax_intercept\toffsets\n'+''.join(f'{s}\t{b}\t{p}\n' for s,(b,p) in sorted(best.items())))
