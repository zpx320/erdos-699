"""Offline Lucas primality and complete-factorization certificate verifier."""
import json
from functools import lru_cache
from math import gcd, prod
from pathlib import Path

DATA = json.loads(Path(__file__).with_name("factors.json").read_text())

@lru_cache(None)
def prime_factors(value):
    raw = DATA["factorizations"][str(value)]
    factors = {int(p): e for p, e in raw.items()}
    if not all(2 <= p <= value and isinstance(e, int) and e > 0 for p, e in factors.items()):
        raise ValueError("Invalid factor")
    if prod(p**e for p, e in factors.items()) != value:
        raise ValueError("Incomplete factorization")
    for p in factors:
        if p == 2:
            continue
        for q in prime_factors(p-1):
            w = DATA["witnesses"][str(p)][str(q)]
            if pow(w, p-1, p) != 1 or gcd(pow(w,(p-1)//q,p)-1,p) != 1:
                raise ValueError("Invalid Lucas witness")
    return factors
