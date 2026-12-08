"""Print exact primitive addends and sum for a supplied nondegenerate row/column."""
import sys
from fractions import Fraction
from math import gcd

def primitive(left,right,total):
    if min(left,right,total)<=0 or left+right!=total:
        raise ValueError("nonpositive summand or failed identity")
    g=gcd(left,right)
    return left//g,right//g,total//g

def certificates(n,j):
    if not (4<=j and 2*j<n):
        raise ValueError("outside interior")
    s=gcd(n,j)
    N,H=n//s,j//s
    m=Fraction(3*H*(N-H),n-1)
    w0=2*m*(N-2*H)/(n-2)
    Z=4*m*m*(s*s*m-3)/(n-2)**2
    if any(v.denominator!=1 for v in (m,w0,Z)):
        raise ValueError("row does not meet the integral certificate hypotheses")
    m,w0,Z=map(int,(m,w0,Z))
    first=primitive(3*w0*w0,Z*N*N,4*m**3)
    j=max((j,n-j),key=lambda k:gcd(k,n-1))
    f=Fraction(j*(n-j),(n-1)*(n-2))
    a,b=f.numerator,f.denominator
    f=Fraction(j,n-1)
    u,v=f.numerator,f.denominator
    w=v-u
    C=a*v*v-b*u*w
    return first,primitive(C*C,a*v**3*(2*b*w-a*v),b*C*n*w*w)
if __name__=='__main__':
    print(*certificates(*map(int,sys.argv[1:])),sep='\n')
