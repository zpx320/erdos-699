"""Index 5 companion to verify_699_i4.py. Put both files in the same directory."""
from math import prod
from verify_699_i4 import LIMIT_BITS, prime_factors, rough


def rough_labels(n):
    parts = [rough(n-r) for r in range(5)]
    # If 5 occurs exactly once in the numerator, it cancels from n choose 5.
    for i, value in enumerate(parts):
        if value % 5 == 0 and value % 25:
            parts[i] //= 5
    return parts


def eligible_indices(n):
    parts = rough_labels(n)
    residues = [0]
    mod = parts[0]
    components = sorted(((p**a, r) for r in range(1, 5)
                         for p, a in prime_factors(parts[r]).items()), reverse=True)
    for q, r in components:
        inv = pow(mod, -1, q)
        lifted = []
        for x in residues:
            for k in range(r+1):
                y = x + mod*((k-x)*inv % q)
                if y <= n//2:
                    lifted.append(y)
        residues = lifted
        mod *= q
    return [j for x in residues for j in range(x, n//2+1, mod) if j > 5]


def coarse_rows():
    limit = 1 << LIMIT_BITS
    rows = set()
    V = 3
    while V <= limit:
        inverse = 1
        for a in range(1, LIMIT_BITS+1):
            U = 1 << a
            inverse = (inverse + (inverse % 2)*V)//2
            bits = (5*(5+a+V.bit_length())+6)//7
            upper = min(limit, 1 << bits)
            for gap in range(1, 5):
                residue = (inverse*gap) % V
                for h, offset in ((residue, 0), (-residue % V, gap)):
                    base = U*h+offset
                    if base > upper:
                        continue
                    for n in range(base, min(base+5-gap, upper+1)):
                        if n >= 4096 and n**7 < (27*U*V)**5:
                            rows.add(n)
        V *= 3
    return rows


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rows = coarse_rows()
    remaining = [n for n in sorted(rows)
                 if 4096*(prod(rough(n-r) for r in range(5))//5)**5 < n**18]
    pts = [(n, j) for n in list(range(12,4096))+remaining for j in eligible_indices(n)]
    # High Lucas digits decide any low-label survivors.
    def lucas(n, j, p):
        while j:
            if j % p > n % p:
                return False
            n, j = n//p, j//p
        return True
    bad = [(n,j) for n,j in pts if all(lucas(n,j,p)
           for part in rough_labels(n) for p in prime_factors(part))]
    print("CRT rows:", len(rows), "polynomial survivors:", len(remaining))
    print("Low-label points:", pts, "bad:", bad)
    assert not bad


if __name__ == "__main__":
    main()
