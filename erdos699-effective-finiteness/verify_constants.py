"""Optional exact arithmetic checks; no prime/zero search or proof audit."""
from fractions import Fraction as F
from math import ceil

# The uniform exponent for larger i follows algebraically in Lemma 2.1.
for i, h, rho, ratio in ((4, 2, F(17, 6), F(7, 6)),
                         (5, 2, F(18, 5), F(7, 5)),
                         (6, 3, F(30, 7), F(8, 7))):
    assert 2 * (i - rho) / h == ratio >= F(8, 7)
assert F(4 * 6, 3 * 7) == F(8, 7)
assert 1 - F(6, 7) * F(10, 9) == F(1, 21)

# Main finite-index interval: compare logarithms without forming M**M.
M = 2**100
assert 3*21*101 + 70*(300 + 100*M) < 3*2**113
assert 1 + 700*M < 2**113
# Coarse confinement: exp(72) < 2**110 since log(2) > 2/3.
assert 72 < 110*F(2, 3)
assert 100*F(2, 3) > 64

# Cubic constants and elimination.
assert 2**1182*3**955 < 2**2700
assert 3**17 < 2**27 and 3**3 < 2**5
eta = F(1, 10)
lam = F(11, 12)
assert F(1, 2) - 2*eta - 3*eta*lam == F(1, 40)
assert 40*(1+2*eta) == 48
assert 40*(1-eta)*(1+lam) == 69

# Analytic short-interval proof, using only elementary exponent comparisons.
assert 25 + 5*401 - 2048 == -18
assert 2060 - 2048 == 12
assert 2**12 == 4096
err = F(128, 2**4096) + F(256, 2**400) + F(8, 2**1024)
assert err < F(1, 2**390) < F(1, 2**338)
assert F(4*1024**2, 2**512) == F(1, 2**490) < F(1, 2**338)

# Theorem A of OpenAI, epsilon = 1/9. L = log2(K) = T_5(top).
epsilon = F(1, 9)
N = 1 + ceil(1 / epsilon)
top = 10**15 * N
assert 1 + epsilon == F(10, 9) and top == 10**16
# L >= 2**top > 2**2060 by monotonicity.
assert top > 2060
assert 900 + 48*2**2060 > 2**113

# Appendix only (sharper bound for general K, numerical inputs).
assert 21*12 + F(70, 3)*16258 < 400000
assert 1 + 7*16225 < 400000
assert F(87, 1000)*6000/10**3 < 1
assert 900 + 48*2**2060 > 400000
print('All optional exact arithmetic checks passed.')
print('The general prime-pair exponent is proved algebraically in the text.')
print('No enumeration of indices, counterexamples, primes, or zeta zeros was performed.')
print('No independent mathematical proof audit was performed.')
