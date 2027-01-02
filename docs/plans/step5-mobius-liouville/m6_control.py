# M6: integer-supported +-1 multiplicative control f = mu*chi with sparse sign flips on S (p = 1 mod 4)
import numpy as np, sys
N=10**7; beta0=float(sys.argv[1]) if len(sys.argv)>1 else 0.9
isp=np.ones(N+1,bool); isp[:2]=False
for i in range(2,int(N**.5)+1):
    if isp[i]: isp[i*i::i]=False
P=np.nonzero(isp)[0]
f=np.ones(N+1,np.int8); f[0]=0; f[0::2]=0
m=np.ones(N+1,np.int8); m[0]=0; m[0::2]=0   # mu*chi_{-4}
acc=0.0; cnt=0; nS=0
for p in P[1:]:
    p=int(p)
    if p%4==1:
        acc+=p**(beta0-1)
        if cnt<acc: fp=1; cnt+=1
        else: fp=-1
        mp=-1
    else: fp=1; mp=1
    if fp==-1: f[p::p]*=-1
    if mp==-1: m[p::p]*=-1
    if p*p<=N: f[p*p::p*p]=0; m[p*p::p*p]=0
Mf=np.cumsum(f,dtype=np.int64); Mm=np.cumsum(m,dtype=np.int64)
print("beta0",beta0,"#S(1e7)",cnt)
for x in [10**k for k in range(3,8)]+[3*10**6]:
    print(x, "M_f",Mf[x],"M_f/x^b",round(Mf[x]/x**beta0,4),"M_mu_chi",Mm[x],"max|M_mu_chi|/sqrt",round(np.abs(Mm[1:x+1]).max()/x**.5,3))
