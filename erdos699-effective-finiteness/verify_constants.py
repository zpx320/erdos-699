"""Exact elementary checks only; not a proof audit or a counterexample search."""
from fractions import Fraction as F
from math import isqrt
M = 1475
primes = [p for p in range(2, M) if all(p % d for d in range(2, isqrt(p)+1))]
ratios = []
for i in range(4, M+1):
    h = sum(p < i for p in primes)
    k = 2*i//3
    rho = F(17,6) if i == 4 else F(3*k*(k+1),2*(3*k-i+1))
    eta = F(2)*(i-rho)/h
    assert eta >= F(8,7), (i,eta)
    ratios.append((eta,i))
assert min(ratios) == (F(8,7),6)
C = M**M
assert C < 2**16225
assert M**3*C < 2**16258
assert C**7 < 2**400000
# Cube the constant in the bound for i>=4 to avoid fractional exponents.
assert (2*M)**63*(M**3*C)**70 < 2**1200000
assert 2**1182*3**955 < 2**2700
assert 3**17 < 2**27 and 3**3 < 2**5
# Verify the two heights' elimination and the abc exponent.
delta=F(1,10); lam=F(11,12)
assert F(1,2)-2*delta-3*delta*lam == F(1,40)
assert 40*(1+2*delta) == 48
assert 40*(1-delta)*(1+lam) == 69
assert (1-F(6,7)*F(10,9)) == F(1,21)
assert 12*8+90 == 186
# Comparison of all-index bounds for the announced K: log2(K)>2**186.
assert 900+48*2**186 > 400000
print('All elementary constant checks passed.')
print('Minimum pair-extraction exponent: 8/7 at i=6.')
print('1472 indices checked, i=4 through i=1475.')
print('No counterexample search or independent proof audit was performed.')
