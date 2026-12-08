"""Exact integer checks of the two exponent eliminations; geometric inputs external."""
from fractions import Fraction as F
from math import lcm
def parameters(d):
    lam = (1+d)/(1+2*d)
    return lam, F(1,2)-2*d-3*d*lam
d = F(1,10)
lam,gamma = parameters(d)
assert (lam,gamma)==(F(11,12),F(1,40))
assert (1+2*d)/gamma==48
assert (1-d)*(1+lam)/gamma==69
assert 1728**120*3**12*3888**110*108**11 < 2**2700
d = F(1,34)
lam,gamma = parameters(d)
exps = [F(1), d, lam, d*lam, 64*gamma]
scale = lcm(*(x.denominator for x in exps))
i,j,k,l,m = [int(x*scale) for x in exps]
assert 1728**i * 3**j * 3888**k * 108**l < 2**m
print("Both constant comparisons pass.")
