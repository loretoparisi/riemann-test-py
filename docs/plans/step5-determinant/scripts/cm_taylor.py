"""Taylor coefficients of E_4 at the CM point tau=i (K=Q(i)).
f_[0]=E4, f_[r+1] = theta f_[r] - r(k+r-1)/144 E4 f_[r-1]  (Zagier, 1-2-3 of modular forms, Prop. 17),
theta = Serre derivative acting on Q[E4,E6] by theta E4 = -E6/3, theta E6 = -E4^2/2.
At tau=i, E2*(i)=0 and E6(i)=0, so f_[2m](i) = a_m * E4(i)^(1+m), a_m in Q.
We study: (1) p-adic valuations of a_m for split (p=1 mod 4) vs inert (p=3 mod 4) primes;
(2) archimedean size log|a_m| vs log (2m)!.
Polynomials stored as dict {(i,j): Fraction} for E4^i E6^j."""
import sys, math, json
from fractions import Fraction
from sympy import factorint, primerange

def theta(P):
    Q = {}
    for (i, j), c in P.items():
        if i:
            key = (i - 1, j + 1); Q[key] = Q.get(key, 0) + c * i * Fraction(-1, 3)
        if j:
            key = (i + 2, j - 1); Q[key] = Q.get(key, 0) + c * j * Fraction(-1, 2)
    return {k: v for k, v in Q.items() if v}

def run(N, k=4):
    f_prev = None
    f = {(1, 0): Fraction(1)}  # E4
    out = []
    for r in range(N + 1):
        if r % 2 == 0:
            a = sum(c for (i, j), c in f.items() if j == 0)
            out.append(a)
        nxt = theta(f)
        if f_prev is not None:
            c = Fraction(-r * (k + r - 1), 144)
            for (i, j), v in f_prev.items():
                key = (i + 1, j); nxt[key] = nxt.get(key, 0) + c * v
            nxt = {kk: vv for kk, vv in nxt.items() if vv}
        f_prev, f = f, nxt
    return out

def vp(x, p):
    x = abs(x); v = 0
    while x and x % p == 0:
        x //= p; v += 1
    return v

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 120
    A = run(N)
    rows = []
    for m, a in enumerate(A):
        n = 2 * m
        if a == 0:
            rows.append((n, None)); continue
        num, den = a.numerator, a.denominator
        row = {"n": n, "log|a|": math.log(abs(num)) - math.log(den),
               "log n!": math.lgamma(n + 1), "den_primes": sorted(factorint(den).keys())}
        # valuations of numerator at primes 5..n+5 split by class
        sp, inr = [], []
        for p in primerange(5, n + 6):
            v = vp(num, p)
            vf = sum(n // p**e for e in range(1, 20))  # v_p(n!)
            (sp if p % 4 == 1 else inr).append((p, v, vf))
        row["split"] = sp; row["inert"] = inr
        rows.append((n, row))
    for n, row in rows:
        if row is None or n % 10: continue
        print(f"n={n:4d} log|a|-log n! = {row['log|a|']-row['log n!']:9.3f}  den primes {row['den_primes']}")
        print("   split (p,v_p(num),v_p(n!)):", row["split"][:8])
        print("   inert (p,v_p(num),v_p(n!)):", row["inert"][:8])
