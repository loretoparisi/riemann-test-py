"""Strand M1: light, UNCERTIFIED float numerics for M(x, chi_-4) and
S(x) = sum_{n<=x} mu(n) chi_-4(n) / n.

Quick pytest entry point: ``check(10**5)`` returns a dict of statistics and
asserts the elementary bound |S(x)| <= (4/pi) * (3/2 + 1/(2x)) proved in
m1-explicit-mertens.md (section 3).
"""
import math
import numpy as np


def mobius_sieve(N):
    """mu(n) for 0 <= n <= N (mu[0] = 0), linear-ish numpy sieve."""
    mu = np.ones(N + 1, dtype=np.int8)
    mu[0] = 0
    is_comp = np.zeros(N + 1, dtype=bool)
    for p in range(2, N + 1):
        if is_comp[p]:
            continue
        is_comp[2 * p::p] = True
        mu[p::p] *= -1
        pp = p * p
        if pp <= N:
            mu[pp::pp] = 0
    return mu


def chi4(N):
    n = np.arange(N + 1)
    c = np.zeros(N + 1, dtype=np.int8)
    c[n % 4 == 1] = 1
    c[n % 4 == 3] = -1
    return c


def check(N=10**5):
    mu = mobius_sieve(N)
    a = (mu.astype(np.int64) * chi4(N).astype(np.int64))
    M = np.cumsum(a)                       # M(n, chi)
    n = np.arange(N + 1, dtype=np.float64)
    n[0] = 1.0
    S = np.cumsum(a / n)                   # S(n) = sum mu chi / n
    x = np.arange(1, N + 1, dtype=np.float64)
    Mx, Sx = M[1:], S[1:]
    target = 4.0 / math.pi                 # 1/L(1, chi_-4)
    bound = (4.0 / math.pi) * (1.5 + 1.0 / (2.0 * x))
    assert np.all(np.abs(Sx) <= bound + 1e-9), "elementary bound violated"
    r = np.abs(Mx) / np.sqrt(x)
    tail = x >= 100
    out = {
        "N": N,
        "M(N)": int(Mx[-1]),
        "max|M|/sqrt(x)": float(r.max()),
        "argmax": int(x[r.argmax()]),
        "max|S|": float(np.abs(Sx).max()),
        "argmax|S|": int(x[np.abs(Sx).argmax()]),
        "S(N)": float(Sx[-1]),
        "S(N)-4/pi": float(Sx[-1] - target),
        "max_{x>=100} |S-4/pi|*sqrt(x)": float((np.abs(Sx - target) * np.sqrt(x))[tail].max()),
        "first x with |S(x)|>1": (int(x[np.argmax(np.abs(Sx) > 1)]) if np.any(np.abs(Sx) > 1) else None),
        "fraction x in [N/10,N] with |S|>1": float(np.mean(np.abs(Sx[N // 10:]) > 1)),
    }
    return out


if __name__ == "__main__":
    import sys
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
    for k, v in check(N).items():
        print(f"{k}: {v}")
