"""Verify all factorizations and reconstruct the i=3 sieve without SymPy."""
from pathlib import Path
from functools import lru_cache
import json
from math import prod, comb, gcd

HERE = Path(__file__).parent
def require(ok, msg):
    if not ok:
        raise ValueError(msg)

@lru_cache(None)
def prime(p):
    require(2 <= p < 2**64, ("outside certified range", p))
    bases = (2,3,5,7,11,13,17,19,23,29,31,37)
    if p in bases:
        return True
    if any(p % a == 0 for a in bases):
        return False
    # Sorenson--Webster: no composite below 2^64 is a strong
    # pseudoprime to the first twelve prime bases.
    d = p-1
    while d%2 == 0:
        d //= 2
    for a in bases:
        k = d
        x = pow(a, k, p)
        if x == 1:
            continue
        while x != p-1 and 2*k < p-1:
            x = x*x % p
            k *= 2
        if x != p-1:
            return False
    return True

def active(x):
    x //= x & -x
    return x//3 if x%3 == 0 and x%9 else x

def verify():
    raw = json.loads((HERE/"factors.json").read_text())
    factors = {}
    for num, pairs in raw.items():
        v = int(num)
        require(len({p for p,e in pairs}) == len(pairs), v)
        require(all(type(e) is int and e>0 and prime(p) for p,e in pairs), v)
        powers = sorted((p**e for p,e in pairs), reverse=True)
        require(prod(powers) == v, v)
        factors[v] = powers
    used = set()
    total = small = large = 0
    for t in range(2,65):
        q = 1 << t
        for A in range(1,2**64//q+1,2):
            if 3*A**3 >= q:
                break
            n = A*q
            if n < 8:
                continue
            total += 1
            small += n <= 10**12
            large += n > 10**19
            b = active(n-1)
            used.add(b)
            modulus = active(n)
            residues = [0]
            for d in factors[b]:
                inv = pow(modulus,-1,d)
                residues = [w for v in residues for k in (0,1)
                            if 2*(w := v+modulus*((k-v)*inv%d)) < n]
                modulus *= d
                if not residues:
                    break
            c = active(n-2)
            for v in residues:
                for j in range(v,(n+1)//2,modulus):
                    require(j<4 or j*(j-1)*(j-2)%c != 0, ("survivor",n,j))
    require(used == set(factors), "row coverage")
    require((total,small,large)==(142897,2184,19961), "row counts")
    for n in range(8,201):
        for j in range(4,n//2+1):
            d = gcd(comb(n,3),comb(n,j))
            require(d & (d-1), (n,j))
    print(f"{total} rows; {len(used)} complete factorizations; no surviving low-label point.")
if __name__=="__main__":
    verify()
