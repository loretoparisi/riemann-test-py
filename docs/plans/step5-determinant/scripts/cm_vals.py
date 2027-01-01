import sys, math
from cm_taylor import run, vp
N = int(sys.argv[1])
A = run(N)
ps = [5,13,17,29,7,11,19,23,31,43]
print("n   " + " ".join(f"{p:>4d}" for p in ps) + "   log|a|-log n!  (n/2)log... ")
for m,a in enumerate(A):
    n=2*m
    if n % 20 or n==0: continue
    num=a.numerator
    print(f"{n:4d}" + " ".join(f"{vp(num,p):>4d}" for p in ps), f"  {math.log(abs(num))-math.log(a.denominator)-math.lgamma(n+1):9.2f}", f" den={a.denominator.bit_length()}bits, v2,v3 of den:",vp(a.denominator,2),vp(a.denominator,3))
