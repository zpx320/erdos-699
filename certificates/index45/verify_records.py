"""Check every archived record, including records not reached by a search."""
from certificate import DATA,prime_factors

covered = set()
for v in DATA["factorizations"]:
    covered.update(prime_factors(int(v)))
if covered - {2} != set(map(int,DATA["witnesses"])):
    raise ValueError("prime-witness coverage mismatch")
for p, witnesses in DATA["witnesses"].items():
    if set(map(int,witnesses)) != set(prime_factors(int(p)-1)):
        raise ValueError(("unexpected witness keys",p))
print(len(DATA["factorizations"]), "factorizations;",len(covered-{2}),"certified odd primes")
