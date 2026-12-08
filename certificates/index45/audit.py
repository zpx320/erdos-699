"""Compare exact CRT row sets, enumerating powers of 3 modulo powers of 2."""
from verify_699_i4 import LIMIT_BITS, coarse_rows as rows4
from verify_699_i5 import coarse_rows as rows5

def reverse_rows(index):
    limit = 1 << LIMIT_BITS
    start, coefficient, power = (100, 2, 6) if index == 4 else (4096, 27, 5)
    rows = set()
    for a in range(1, LIMIT_BITS+1):
        u = 1 << a
        inv3 = pow(3, -1, u)
        inverse, v = inv3, 3
        while v <= limit:
            rhs = coefficient*u*v
            # Relaxed power-of-two upper cutoff followed by exact comparison.
            bits = (rhs.bit_length()*power+6)//7
            high = min(limit, 1 << bits)
            for gap in range(1, index):
                residue = gap*inverse % u
                for mult, offset in ((residue,0),(-residue % u,gap)):
                    base = mult*v+offset
                    if base > high:
                        continue
                    for n in range(base,min(base+index-gap,high+1)):
                        if n>=start and n**7 < rhs**power:
                            rows.add(n)
            inverse = inverse*inv3 % u
            v *= 3
    return rows

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for i, original in ((4,rows4(LIMIT_BITS)), (5,rows5())):
        independent = reverse_rows(i)
        # The relaxed old enumeration may include a noncanonical offset for a
        # nonmaximal tiny modulus. Compare actual integer sets, not counts.
        assert original == independent, sorted(original ^ independent)
        print("reverse CRT comparison", i, len(independent))
