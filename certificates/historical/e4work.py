import sys
from math import gcd,comb,prod
def smoothfree(v):
    for p in (2,3):
        while v%p==0:v//=p
    return v
def scan(K):
    hi=1<<K
    rows=set()
    v=1
    while v*3<=hi:
        v*=3
        x=1
        for a in range(1,K+1):
            x=(x+(x&1)*v)//2
            U=1<<a
            t=min(K+1,(6*(a+v.bit_length()+1)+6)//7)
            bound=min(hi,1<<t)
            mx=bound//U
            for delta in range(1,4):
                w=(x*delta)%v
                for h,offset in ((w,0),((-w)%v,delta)):
                    if h>mx: continue
                    base=h*U+offset
                    for n in range(base,base+4-delta):
                        if 100<=n<=hi and n**7<(2*U*v)**6:
                            rows.add(n)
    def viable(n):
        v=prod(smoothfree(n-i) for i in range(4))
        return 1024*v**6 < n**8*(n-2)**6*(n-3)**3
    left=sorted(n for n in rows if viable(n))
    print('count',len(rows),'max',max(rows),'left',len(left),left)
    import sympy
    def lows(n):
        from itertools import product
        factors=[]
        for i in range(4):
            powers=sympy.factorint(smoothfree(n-i))
            for p,ex in powers.items():
                assert sympy.isprime(p)
                factors.append((int(p**ex),i))
        factors.sort(reverse=True)
        vals=[0];mod=1
        for q,r in factors:
            inv=pow(mod,-1,q)
            vals=[x+mod*((k-x)*inv%q) for x in vals for k in range(r+1) if x+mod*((k-x)*inv%q)<=n//2]
            mod*=q
            if not vals:break
        return [j for j in vals if 5<=j<=n//2]
    print('low',[(n,jj) for n in left if (jj:=lows(n))])
    print('small',[(n,j) for n in range(10,100) for j in range(5,n//2+1) if smoothfree(gcd(comb(n,4),comb(n,j)))==1])
scan(int(sys.argv[1]))
