import numpy as np
from math import factorial
B2 = [1/6, -1/30, 1/42, -1/30, 5/66, -691/2730, 7/6]
def hurwitz(s, a, N):
    n = np.arange(N) + a
    S = np.sum(np.exp(-s*np.log(n)))
    x = N + a
    S += x**(1-s)/(s-1) + 0.5*x**(-s)
    fac = s; term_pow = x**(-s-1)
    for k in range(1, 8):
        S += B2[k-1]/factorial(2*k) * fac * term_pow
        fac = fac*(s+2*k-1)*(s+2*k); term_pow = term_pow / x**2
    return S
def Lchi4(s):
    N = int(abs(s.imag)) + 50
    return 4**(-s)*(hurwitz(s, 0.25, N) - hurwitz(s, 0.75, N))
