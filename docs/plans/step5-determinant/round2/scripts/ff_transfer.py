"""Function-field transfer check (s5det round 2). Light, single-threaded.

A. Stepanov-Bombieri count for E: y^2 = x^3 - x (the CM curve of chi_{-4}) over F_q, q = p^2,
   p inert in Q(i). Riemann-Roch parameters (g = 1, q0 = p):
     m = q0 - 1 (injectivity of leading pole orders mod q0),
     n minimal with (m+1-g)(n+1-g) > q0*m + n + 1 - g (kernel of the shadow map),
   gives N <= 1 + m + q0*n.  Balance: gain q0*(N-1) <= cost q0*m + q*n  (PF on the curve).
B. Frobenius-free analogue over Z[i]: Bhargava factorial
     log n!_K = sum_P log N(P) * sum_j floor(n / N(P)^j)  ==  sum_{k>=1} psi_K(n/k)  (identity),
   and the per-prime multiplicity cost: v_P(n!_K) <= n/(N(P)-1), i.e. vanishing of order k at all
   residues mod P costs degree >= k(N(P)-1): linear in k, no free multiplicity.
C. Ring endomorphisms of Z[i] are id, conj; neither is a Frobenius lift at p = 2 (no Lambda-ring).
"""
import math
from sympy import primerange

def fq_points_E(p):
    # F_{p^2} = F_p[i], i^2 = -1 (p = 3 mod 4). Count affine solutions of y^2 = x^3 - x, plus infinity.
    els = [(a, b) for a in range(p) for b in range(p)]
    mul = lambda u, v: ((u[0]*v[0] - u[1]*v[1]) % p, (u[0]*v[1] + u[1]*v[0]) % p)
    sq = {}
    for y in els:
        s = mul(y, y); sq[s] = sq.get(s, 0) + 1
    N = 1
    for x in els:
        r = mul(mul(x, x), x); r = ((r[0] - x[0]) % p, (r[1] - x[1]) % p)
        N += sq.get(r, 0)
    return N

def bombieri(q0, g=1):
    m = q0 - 1
    n = 2 * g - 1
    while (m + 1 - g) * (n + 1 - g) <= q0 * m + n + 1 - g:
        n += 1
    return m, n, 1 + m + q0 * n

print("A. Stepanov-Bombieri on y^2=x^3-x over F_{p^2}")
print(" p   q     N=#E    (p+1)^2  bound   bound-(q+1)  /sqrt q   gain q0(N-1)  cost q0*m+q*n")
for p in [3, 7, 11, 19, 23, 31, 43]:
    q = p * p
    N = fq_points_E(p)
    assert N == (p + 1) ** 2, (p, N)          # maximal curve: Frobenius^2 = -p
    m, n, B = bombieri(p)
    assert N <= B
    gain, cost = p * (N - 1), p * m + q * n
    assert gain <= cost
    print(f"{p:3d} {q:5d} {N:7d} {(p+1)**2:8d} {B:7d} {B-q-1:9d} {(B-q-1)/p:9.3f} {gain:12d} {cost:12d}")

print("\nB. Z[i] Bhargava factorial vs sum_k psi_K(n/k)")
def prime_ideals_upto(X):
    out = []  # (norm, count of prime ideals with that norm)
    for p in primerange(2, X + 1):
        if p == 2: out.append((2, 1))
        elif p % 4 == 1: out.append((p, 2))
        elif p * p <= X: out.append((p * p, 1))
    return out

def log_fact_K(n):
    s = 0.0
    for Nm, c in prime_ideals_upto(n):
        e, t = 0, Nm
        while t <= n: e += n // t; t *= Nm
        s += c * e * math.log(Nm)
    return s

def psi_K(t):
    s = 0.0
    for Nm, c in prime_ideals_upto(int(t)):
        t2 = Nm
        while t2 <= t: s += c * math.log(Nm); t2 *= Nm
    return s

for n in [50, 200, 1000, 3000]:
    lhs = log_fact_K(n); rhs = sum(psi_K(n / k) for k in range(1, n + 1))
    assert abs(lhs - rhs) < 1e-6 * max(1, lhs)
    # per-prime multiplicity cost bound, inert P=(3) (N=9) and split P=(2+i) (N=5)
    for Nm in (9, 5):
        e, t = 0, Nm
        while t <= n: e += n // t; t *= Nm
        assert e <= n / (Nm - 1)
    print(f" n={n:5d}  log n!_K={lhs:12.3f}  sum psi_K(n/k)={rhs:12.3f}  (n log n={n*math.log(n):12.3f})")

print("\nC. endomorphisms of Z[i] and Frobenius lifts")
def in_2Zi(a, b): return a % 2 == 0 and b % 2 == 0
# i^2 = -1 ; candidates psi(i) = i (id) or -i (conj): need psi(i) - i^2 in 2 Z[i]
print(" id  :", in_2Zi(0 + 1, 1), "   conj:", in_2Zi(0 + 1, -1), " (both False => no Frobenius lift at 2)")
for p in [3, 7, 11]:   # inert: z^p == conj(z) mod p for all z  (global Artin symbol has degree 1)
    ok = True
    for a in range(p):
        for b in range(p):
            za, zb = 1, 0
            for _ in range(p): za, zb = (za*a - zb*b) % p, (za*b + zb*a) % p
            ok &= (za, zb) == (a % p, (-b) % p)
    print(f" p={p}: z^p == conj(z) mod p on Z[i]/p : {ok}")
