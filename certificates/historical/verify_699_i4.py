"""Exact exclusions for Erdos 699 at i=4, up to and including 2**1024.
Python 3.8+ with SymPy (factor proposals only, certified below). Run without -O so verification assertions execute.
"""
from math import comb, gcd, prod
from functools import lru_cache
from sympy import factorint

LIMIT_BITS = 1024


def rough(value):
    for prime in (2, 3):
        while value % prime == 0:
            value //= prime
    return value


def coarse_rows(bits):
    """Enumerate all split-position CRT representatives satisfying n^7 < (2UV)^6."""
    limit = 1 << bits
    rows = set()
    V = 3
    while V <= limit:
        inverse = 1
        for exponent in range(1, bits + 1):
            U = 1 << exponent
            inverse = (inverse + (inverse % 2) * V) // 2
            # (2UV)^(6/7) <= 2^ceil(6*(1+exponent+bit_length(V))/7).
            ceiling_bits = (6 * (1 + exponent + V.bit_length()) + 6) // 7
            max_n = min(limit, 1 << ceiling_bits)
            for gap in (1, 2, 3):
                residue = (gap * inverse) % V
                for multiplier, first_offset in ((residue, 0), (-residue % V, gap)):
                    base = U * multiplier + first_offset
                    if base > max_n:
                        continue
                    for n in range(base, min(base + 4 - gap, max_n + 1)):
                        if n >= 100 and n**7 < (2 * U * V)**6:
                            rows.add(n)
        V *= 3
    return rows


@lru_cache(None)
def prime_factors(value):
    """Check the product and recursively certify every proposed prime by Lucas."""
    factors = {int(p): int(e) for p, e in factorint(value).items()}
    assert all(p >= 2 and e >= 1 for p, e in factors.items())
    assert prod(p**e for p, e in factors.items()) == value
    for p in factors:
        if p == 2:
            continue
        for q in prime_factors(p-1):
            # A witness for each q forces the full q-part of p-1 into the
            # multiplicative order modulo every prime divisor of p.
            for witness in range(2, p):
                if (pow(witness, p-1, p) == 1
                        and gcd(pow(witness, (p-1)//q, p)-1, p) == 1):
                    break
            else:
                raise ValueError(f"No primality certificate for {p}")
    return factors


def low_indices(n):
    parts = [rough(n - r) for r in range(4)]
    # At row offset zero the whole rough modulus divides j, even if composite.
    modulus = parts[0]
    residues = [0]
    components = sorted(((q, r) for r in range(1, 4)
                         for p, e in prime_factors(parts[r]).items() for q in [p**e]), reverse=True)
    for q, r in components:
        inverse = pow(modulus, -1, q)
        new_residues = []
        for value in residues:
            for k in range(r + 1):
                rep = value + modulus * (((k - value) * inverse) % q)
                if rep <= n // 2:
                    new_residues.append(rep)
        residues = new_residues
        modulus *= q
    # Recheck all four original divisibilities on each surviving representative.
    for rep in residues:
        for j in range(rep, n // 2 + 1, modulus):
            if j >= 5 and all(prod(j-k for k in range(r+1)) % parts[r] == 0
                              for r in range(4)):
                yield j


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # Check all ten multiplicities. The conic is smooth at its listed zeros.
    for x in range(4):
        for y in range(4-x):
            order = (3*(x == 0) + 3*(y == 0) + 2*(x == 1) + 2*(y == 1)
                     + 2*(x+y == 2) + 3*(x+y == 3)
                     + (x*x + x*y + y*y - 3*x - 3*y + 2 == 0))
            assert order >= 6
    assert all(rough(gcd(comb(n, 4), comb(n, j))) > 1
               for n in range(10, 100) for j in range(5, n//2+1))
    rows = coarse_rows(LIMIT_BITS)
    # Cross-check the exponent-pair enumeration against direct tests at small n.
    for n in range(100, 20000):
        for r in range(4):
            U = (n-r) & -(n-r)
            for s in range(4):
                if s == r:
                    continue
                V = 1
                while (n-s) % (3*V) == 0:
                    V *= 3
                if U >= 2 and V >= 3 and n**7 < (2*U*V)**6:
                    assert n in rows
    def passes_bound(n):
        V4 = prod(rough(n-r) for r in range(4))
        return 1024 * V4**6 < n**8 * (n-2)**6 * (n-3)**3
    survivors = sorted(n for n in rows if passes_bound(n))
    points = [(n, j) for n in survivors for j in low_indices(n)]
    print("CRT rows:", len(rows), "largest:", max(rows))
    print("After polynomial bound:", len(survivors), "low-label points:", points)
    assert (len(rows), len(survivors), points) == (333, 197, [])


if __name__ == "__main__":
    main()
