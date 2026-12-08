import json
from pathlib import Path
from functools import lru_cache
from math import gcd, prod
from sympy import factorint
import verify_699_i4 as a
import verify_699_i5 as b
fac={}; witnesses={}
@lru_cache(None)
def certified(v):
    ff={int(p):int(e) for p,e in factorint(v).items()}
    assert prod(p**e for p,e in ff.items())==v
    fac[v]=ff
    for p in ff:
        if p==2 or p in witnesses:continue
        wits={}
        for q in certified(p-1):
            w=2
            while not (pow(w,p-1,p)==1 and gcd(pow(w,(p-1)//q,p)-1,p)==1):
                w+=1
                assert w<p
            wits[q]=w
        witnesses[p]=wits
    return ff
a.prime_factors=b.prime_factors=certified
a.main()
b.main()
Path('round17/factors.json').write_text(json.dumps({'factorizations':fac,'witnesses':witnesses},sort_keys=True,separators=(',',':')))
print(len(fac),len(witnesses))
