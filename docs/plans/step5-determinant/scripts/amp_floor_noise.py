# T5: floor noise of m independent factors (m*floor(a/p)) vs one joint object (floor(m*a/p)).
import sympy, math
x = 2000; a = 10**6 + 7
P = list(sympy.primerange(2, x+1))
for m in [1, 4, 16, 64]:
    sep = sum((m*a/p - m*(a//p))*math.log(p) for p in P)
    joint = sum((m*a/p - (m*a)//p)*math.log(p) for p in P)
    print(f"m={m:3d}  separate-floor loss={sep:10.1f}  joint-floor loss={joint:8.1f}  (theta(x)={sum(map(math.log,P)):.1f})")
