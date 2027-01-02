"""Strand M3 numerics: a bounded multiplicative "planted-zero" control (O-BM).

Construction (see m3-multiplicative.md, Section 3):
f is completely multiplicative, f(2) = 0, f(p) in {-1, +1} for odd p,
f(p) = chi_{-4}(p) except on a thin set of primes chosen greedily so that

    S(x) = sum_{p <= x} (f(p) - chi(p)) log p  tracks  T(x) = -x^b / b.

Then F(s) = sum f(n) n^{-s} = L(s, chi_{-4}) * (s - b) * H(s) with H holomorphic
and non-vanishing near s = b, so 1/F = sum mu(n) f(n) n^{-s} has a pole at s = b
and M_f(x) = sum_{n <= x} mu(n) f(n) is of size x^b, while |mu f| <= 1.

All numbers are uncertified floats.
"""
from __future__ import annotations

import math
import sys

import numpy as np


def chi4(n: int) -> int:
    r = n % 4
    return 1 if r == 1 else (-1 if r == 3 else 0)


def spf_sieve(n: int) -> np.ndarray:
    spf = np.zeros(n + 1, dtype=np.int64)
    for p in range(2, int(n**0.5) + 1):
        if spf[p] == 0:
            block = spf[p * p :: p]
            block[block == 0] = p
            spf[p * p :: p] = block
    idx = np.nonzero(spf == 0)[0]
    spf[idx] = idx
    return spf


def build_planted_f(primes: np.ndarray, b: float):
    """Greedy choice of f(p) in {+-1}; returns dict p -> f(p), max |S - T|, #flips."""
    f = {}
    S = 0.0
    maxerr = 0.0
    flips = 0
    for p in primes:
        p = int(p)
        if p == 2:
            f[p] = 0
            continue
        c = chi4(p)
        T = -(p**b - 3.0**b) / b
        lp = math.log(p)
        alt = S - 2 * c * lp  # effect of flipping f(p) = -chi(p)
        if abs(alt - T) < abs(S - T):
            f[p] = -c
            S = alt
            flips += 1
        else:
            f[p] = c
        maxerr = max(maxerr, abs(S - T))
    return f, maxerr, flips


def mobius_twisted(N: int, spf: np.ndarray, fp: dict | None):
    """g(n) = mu(n) * f(n) with f completely multiplicative given by fp (or chi4)."""
    g = np.zeros(N + 1, dtype=np.int8)
    g[1] = 1
    for n in range(2, N + 1):
        p = int(spf[n])
        m = n // p
        if m % p == 0:
            g[n] = 0
        else:
            v = fp[p] if fp is not None else chi4(p)
            g[n] = -v * g[m]
    return g


def run(N: int = 10**4, b: float = 0.8):
    spf = spf_sieve(N)
    primes = np.nonzero(spf[2:] == np.arange(2, N + 1))[0] + 2
    fp, maxerr, flips = build_planted_f(primes, b)
    g_f = mobius_twisted(N, spf, fp)
    g_c = mobius_twisted(N, spf, None)
    Mf = np.cumsum(g_f.astype(np.int64))
    Mc = np.cumsum(g_c.astype(np.int64))
    # pretentious distance D^2(f, chi; N) = sum (1 - f(p) chi(p)) / p over odd p
    D2 = sum((1 - fp[p] * chi4(p)) / p for p in map(int, primes) if p > 2)
    rows = []
    x = 100
    while x <= N:
        rows.append((x, Mf[x] / x**b, Mc[x] / x**0.5, Mf[x] / x, Mc[x] / x))
        x *= 10
    # short-interval averages (Matomaki-Radziwill shape), h = 50, x in [N/2, N]
    h = 50
    xs = np.arange(N // 2, N - h)
    short_f = np.abs(Mf[xs + h] - Mf[xs]) / h
    short_c = np.abs(Mc[xs + h] - Mc[xs]) / h
    return dict(N=N, b=b, maxerr=maxerr, flips=flips, nprimes=len(primes), D2=D2,
                rows=rows, short_f=float(short_f.mean()), short_c=float(short_c.mean()),
                maxabs_f=int(np.abs(g_f).max()))


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 2 * 10**6
    for b in (0.8, 0.7):
        r = run(N, b)
        print(f"N={r['N']} b={b} primes={r['nprimes']} flips={r['flips']} "
              f"max|S-T|={r['maxerr']:.2f} D^2(f,chi;N)={r['D2']:.4f} max|mu f|={r['maxabs_f']}")
        print("   x        M_f/x^b    M_chi/x^0.5   M_f/x      M_chi/x")
        for x, a1, a2, a3, a4 in r["rows"]:
            print(f"  {x:>9d} {a1:10.4f} {a2:12.4f} {a3:10.5f} {a4:10.5f}")
        print(f"  mean |short sum|/h (h=50, x in [N/2,N]): f {r['short_f']:.4f}  chi {r['short_c']:.4f}")
    # O-FE local inverse coefficients (unbounded): 1/((1+p^{b-s})(1+p^{1-b-s})) at p^k
    p, b = 3, 0.8
    coeffs = [sum((-1) ** k * p ** (j * b + (k - j) * (1 - b)) for j in range(k + 1)) for k in range(6)]
    print("O-FE inverse local coefficients at 3^k, b=0.8:", [f"{c:.2f}" for c in coeffs])


if __name__ == "__main__":
    main()
