"""Round 2 (level-prime / Selmer candidate): valuations of Hurwitz numbers H_{4k}, k = 1..16.

Hurwitz numbers are the Z[i] analogue of Bernoulli numbers (CM L-values of the Hecke
character of Q(i), normalised by the period).  We test the candidate "replace the
Selmer control (ell-adic control of L-value ratios) by elementary Kummer / von Staudt
congruences over Z[i]":

  * DEN(n)  = log den(H_n)               (von Staudt-Hurwitz: elementary, predicted)
  * INERT(n)= sum_{p = 3 mod 4} v_p(num H_n) log p   (Katz-type forced divisibility)
  * FREE(n) = log num(H_n) - INERT(n) - (2,5-adic part)  (what Selmer control must bound)
  * SIZE(n) = log |H_n|

Normalisation: wp'' = 6 wp^2 - g2/2, g2 = 4, g3 = 0, wp = z^-2 + sum c_k z^{4k-2},
c_k = 2^{4k} H_{4k} / (4k (4k-2)!).  Check: H_4 = 1/10, H_8 = 3/10, H_12 = 567/130.
"""
from fractions import Fraction
from math import factorial, log
import sympy

K = 16
# recurrence: coefficient of z^{4k-4} in wp'' = 6 wp^2 - 2
c = {}
for k in range(1, K + 1):
    # wp'' term: (4k-2)(4k-3) c_k ; 6 wp^2 term: 12 c_k (cross with z^-2) + 6 sum_{i+j=k} c_i c_j
    s = sum(c[i] * c[k - i] for i in range(1, k))
    rhs = 6 * s - (2 if k == 1 else 0)
    c[k] = Fraction(rhs) / ((4 * k - 2) * (4 * k - 3) - 12)
H = {4 * k: c[k] * 4 * k * factorial(4 * k - 2) / Fraction(2) ** (4 * k) for k in c}
assert H[4] == Fraction(1, 10) and H[8] == Fraction(3, 10) and H[12] == Fraction(567, 130)


def vp(x, p):
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


print(f"{'k':>3} {'n':>3} {'SIZE':>8} {'DEN':>6} {'vS-pred':>7} {'INERT':>8} {'Leg3':>8} "
      f"{'FREE':>8} {'FREE/SIZE':>9} {'largest p|free':>14}")
rows = []
for k in range(1, K + 1):
    n = 4 * k
    h = H[n]
    num, den = h.numerator, h.denominator
    # von Staudt-Hurwitz prediction: primes p = 1 mod 4 with (p-1) | n, and 2 ... up to bounded extra
    vs = sum(log(p) for p in sympy.primerange(3, n + 2) if p % 4 == 1 and n % (p - 1) == 0)
    inert = sum(vp(num, p) * log(p) for p in sympy.primerange(3, 4 * n) if p % 4 == 3)
    leg = sum(sympy.multiplicity(p, factorial(n)) * log(p)
              for p in sympy.primerange(3, n + 1) if p % 4 == 3)  # inert part of n!
    small = sum(vp(num, p) * log(p) for p in (2, 5))
    free = log(num) - inert - small
    # largest prime factor of the free cofactor (trial division to 10^6, then primality)
    cof = num
    for p in sympy.primerange(2, 4 * n):
        while cof % p == 0:
            cof //= p
    f = sympy.factorint(cof, limit=10**6)
    big = max(f) if f else 1
    rows.append((k, n, log(abs(h)), log(den), vs, inert, leg, free))
    print(f"{k:3d} {n:3d} {log(abs(h)):8.2f} {log(den):6.2f} {vs:7.2f} {inert:8.2f} {leg:8.2f} "
          f"{free:8.2f} {free / max(log(abs(h)), 1e-9):9.3f} {('%.3g' % big):>14}")

# Growth of FREE: fit FREE(n) ~ alpha * n log n
import numpy as np
ns = np.array([r[1] for r in rows[4:]], float)
fr = np.array([r[7] for r in rows[4:]])
alpha = float(np.linalg.lstsq((ns * np.log(ns))[:, None], fr, rcond=None)[0][0])
print(f"fit FREE(n) ~ {alpha:.3f} * n log n  (n = 20..64)")
print("max |DEN - vS-pred| =", max(abs(r[3] - r[4]) for r in rows))
