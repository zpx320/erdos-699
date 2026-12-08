"""Bounded-cofactor exclusion using the effective height estimate of round 16."""
from math import gcd

MAX_EXP = 40_000_000
MIN_EXP = 600
MAX_A = 30_000

def minimum_log(target, p, q, precision=48):
    """Return the smallest discrete logarithm, or None if none is in range."""
    mod, order, m = 1, 1, 0
    for _ in range(precision):
        mod *= q
        step = pow(p, order, mod)
        # The order grows by a factor dividing q, except that the initial
        # group modulo q has order q-1.
        mult, value = 1, step
        while value != 1:
            mult += 1
            value = value*step % mod
        value = pow(p, m, mod)
        for digit in range(mult):
            if value == target % mod:
                break
            value = value*step % mod
        else:
            return None
        m += digit*order
        order *= mult
        if m > MAX_EXP:
            return None
    assert order > MAX_EXP
    return m

def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert MAX_A * 3**MIN_EXP < 2**1024-3
    results = []
    for p,q in ((2,3),(3,2)):
        modulus=q**48
        cache={}
        for a in range(1, MAX_A+1):
            if a % p == 0:
                continue
            for d in (-3,-2,-1,1,2,3):
                qpart = q if d % q == 0 else 1
                if a % qpart or gcd(a//qpart, q) != 1:
                    continue
                target = (d//qpart)*pow(a//qpart, -1, modulus)%modulus
                if target not in cache:
                    cache[target] = minimum_log(target,p,q)
                m = cache[target]
                if m is not None and m > MIN_EXP:
                    results.append((p,q,a,d,m))
    print("Surviving bounded-cofactor residue classes:", results)
    assert not results

if __name__ == "__main__":
    main()
