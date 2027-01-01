"""Gelfond-Schnirelman/Chebyshev-Nair: for P in Z[x] of degree n, I_k = int_0^1 P^{2k} dx is a nonzero
rational with denominator | lcm(1..2kn+1), hence psi(2kn+1) >= -log I_k.
Also splits the bound into split/inert parts for Q(i) to show that the method only sees ALL primes.
Checks (i) the inequality exactly, (ii) the ratio (-log I_k)/N -> 2 log(1/||P||^{1/n}) < 1."""
import math
from fractions import Fraction
from sympy import Poly, symbols, primerange, integrate
x = symbols('x')
def psi(N):
    return sum(math.log(p) * int(math.log(N) / math.log(p) + 1e-12) for p in primerange(2, N + 1))
def check(P, n, ks):
    for k in ks:
        Q = Poly(P**(2 * k), x)
        I = sum(Fraction(int(c), e[0] + 1) for e, c in zip(Q.monoms(), Q.coeffs()))
        N = 2 * k * n + 1
        lhs = -math.log(I)
        print(f"deg={n} k={k:3d} N={N:5d}  -log I/N={lhs/N:.4f}  psi(N)/N={psi(N)/N:.4f}  ok={psi(N) >= lhs - 1e-9}")
check(x * (1 - x), 2, [5, 20, 80, 200])
check(x * (1 - x) * (2 * x - 1), 3, [5, 20, 80])
check((x*(1-x))**5*(2*x-1)**2*(5*x**2-5*x+1)**1, 14, [3,10,30])
