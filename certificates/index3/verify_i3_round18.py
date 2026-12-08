"""Exact cubic low-label row check. Run with Python 3.8+ and SymPy, without -O."""
from math import prod, gcd, comb
from collections import Counter
from functools import lru_cache
from sympy import factorint, isprime

def active_part(x):
    while not x%2:
        x //= 2
    return x//3 if x%3==0 and x%9 else x

@lru_cache(8192)
def components(x):
    fs = factorint(x)
    assert all(2 <= p < 2**64 and isprime(p) and k>=1 for p,k in fs.items())
    out=sorted([int(p**k) for p,k in fs.items()],reverse=True)
    assert prod(out)==x
    return out

def low(n):
    a,b,c=map(active_part,(n,n-1,n-2))
    residues=[0]
    modulus=a
    for d in components(b):
        inv=pow(modulus,-1,d)
        lifted=[]
        for v in residues:
            for k in (0,1):
                j=v+modulus*((k-v)*inv%d)
                if 2*j<n:
                    lifted.append(j)
        if not lifted:
            return []
        residues,modulus=lifted,modulus*d
    return [j for v in residues for j in range(v,(n+1)//2,modulus)
            if j>=4 and j*(j-1)*(j-2)%c==0]

def main():
    if not __debug__:
        raise RuntimeError('run without -O')
    counts=Counter()
    for t in range(2,65):
        power=1<<t
        A=1
        while 3*A**3<power and (n:=power*A)<=2**64:
            if n>=8:
                counts['all']+=1
                counts['small']+=int(n<=10**12)
                counts['new']+=int(n>10**19)
                cand=low(n)
                if cand:
                    raise RuntimeError((n,cand))
            A+=2
    assert counts['small']==2184
    print(counts)
    for n in range(8,201):
        for j in range(4,n//2+1):
            d=gcd(comb(n,3),comb(n,j))
            assert d & (d-1)
if __name__=='__main__':
    main()
