"""Independent review numerics for the Step 5 Moebius/Liouville scout (uncertified floats).

Run: OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python mobliou_review.py [N]
Written independently of m1..m6 scripts (own sieves).
"""
import math
import os
import sys

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
import mpmath as mp


def primes(n):
    s = np.ones(n + 1, bool)
    s[:2] = False
    for p in range(2, int(n ** 0.5) + 1):
        if s[p]:
            s[p * p::p] = False
    return np.nonzero(s)[0]


def muchi_lamchi(n, P):
    """mu*chi_{-4} and lambda*chi_{-4} on [0, n] (int8), via -chi(p) sign flips."""
    g = np.zeros(n + 1, np.int8)
    g[1::2] = 1
    lam = g.copy()
    for p in P[1:]:
        p = int(p)
        c = 1 if p % 4 == 1 else -1
        if c == 1:                 # mu(p)chi(p) = -1, lambda(p)chi(p) = -1
            g[p::p] *= -1
        q = p
        while q <= n:               # lambda chi(p^k) = (-c)^k : flip per power iff c = 1
            if c == 1:
                lam[q::q] *= -1
            q *= p
        if c == -1:                 # (-c) = +1: no sign change; only zero out squares for mu
            pass
        if p * p <= n:
            g[p * p::p * p] = 0
    return g, lam


def slope_running_max(A, lo, hi):
    x = np.unique(np.logspace(math.log10(lo), math.log10(hi), 60).astype(np.int64))
    rm = np.maximum.accumulate(np.abs(A[: hi + 1]).astype(float))
    return np.polyfit(np.log(x), np.log(rm[x]), 1)[0]


def main(N):
    P = primes(N)
    g, lam = muchi_lamchi(N, P)
    M = np.cumsum(g.astype(np.int64))
    L = np.cumsum(lam.astype(np.int64))
    x = np.arange(100, N + 1)
    r = np.abs(M[x]) / np.sqrt(x)
    i = int(r.argmax())
    print(f"[1] M(N)={M[N]}  max|M|/sqrt x on [100,N] = {r[i]:.4f} at x={x[i]} (M={M[x[i]]})")
    print(f"    slope of running max |M| on [1e3,N] = {slope_running_max(M, 1e3, N):.3f}")
    print(f"[2] min_{{1<=x<=N}} L(x,chi) = {L[1:].min()}  (all >0: {bool((L[1:] > 0).all())})  "
          f"L(637054) = {L[637054] if N >= 637054 else 'n/a'}  L(N)={L[N]}  L(N)/sqrtN={L[N]/math.sqrt(N):.4f}")
    xx = np.arange(1000, N + 1)
    print(f"    min L/sqrt x on [1e3,N] = {(L[xx]/np.sqrt(xx)).min():.4f}, max = {(L[xx]/np.sqrt(xx)).max():.4f}")
    # S(3), max |S| and the pi/2 identity
    n = np.arange(1, N + 1, dtype=float)
    S = np.cumsum(g[1:] / n)
    T = np.cumsum(lam[1:] / n)
    print(f"[3] S(3)={S[2]:.6f} (4/3={4/3:.6f}); max|S|={np.abs(S).max():.5f} at x={int(np.abs(S).argmax())+1}; "
          f"S(N)-4/pi={S[-1]-4/math.pi:.2e}; T(N)-pi/2={T[-1]-math.pi/2:.2e}")
    mp.mp.dps = 30
    beta = lambda s: mp.nsum(lambda k: (-1) ** k / (2 * k + 1) ** s, [0, mp.inf])
    Lh = beta(mp.mpf(1) / 2)
    print(f"[4] L(1/2,chi_-4) = {mp.nstr(Lh, 15)}; 1/(2L(1/2)) = {mp.nstr(1/(2*Lh), 10)}; "
          f"(3/4)zeta(2)/(pi/4) - pi/2 = {mp.nstr(mp.mpf(3)/4*mp.zeta(2)/(mp.pi/4) - mp.pi/2, 5)}")
    # O-FE p=5, beta0=0.8
    A, B = 5 ** 0.8, 5 ** 0.2
    MG = np.zeros(N + 1)
    k = 0
    idx = np.arange(N + 1)
    while 5 ** k <= N:
        h = (-1) ** k * (A ** (k + 1) - B ** (k + 1)) / (A - B)
        MG += h * M[idx // 5 ** k]
        k += 1
    print(f"[5] O-FE: slope of running max |M_G| on [1e3,N] = {slope_running_max(MG, 1e3, N):.4f}; "
          f"max|M_G|/x on [N/10,N] = {(np.abs(MG[N//10:])/np.arange(N//10, N+1)).max():.4f}")
    # DH off-line zero
    kap = (math.sqrt(10 - 2 * math.sqrt(5)) - 2) / (math.sqrt(5) - 1)
    rho = mp.mpc("0.808517", "85.699348")
    hz = lambda a, s: mp.zeta(s, mp.mpf(a) / 5) * mp.power(5, -s)
    fval = hz(1, rho) + kap * hz(2, rho) - kap * hz(3, rho) - hz(4, rho)
    print(f"[6] DH kappa={kap:.6f}, |f(0.808517+85.699348i)| = {mp.nstr(abs(fval), 4)}")
    # Non-real ±1 planted control (oscillating target), rho0 = 0.8 + 10i
    M2 = min(N, 2 * 10 ** 6)
    b0, g0 = 0.8, 10.0
    r0 = complex(b0, g0)
    Pm = P[(P > 2) & (P <= M2)]
    Ssum, maxerr, flips = 0.0, 0.0, 0
    fpos = np.ones(M2 + 1, np.int8)
    fpos[0::2] = 0
    for p in Pm:
        p = int(p)
        c = 1 if p % 4 == 1 else -1
        Tp = -2 * ((p ** r0 - 3 ** r0) / r0).real
        alt = Ssum - 2 * c * math.log(p)
        fp = c
        if abs(alt - Tp) < abs(Ssum - Tp):
            Ssum, fp, flips = alt, -c, flips + 1
        if p > 1000:
            maxerr = max(maxerr, abs(Ssum - Tp))
        if fp == 1:                  # mu f(p) = -1
            fpos[p::p] *= -1
        if p * p <= M2:
            fpos[p * p::p * p] = 0
    Mf = np.cumsum(fpos.astype(np.int64))
    xs = np.unique(np.logspace(4, math.log10(M2), 400).astype(np.int64))
    y = Mf[xs] / xs ** b0
    Xd = np.column_stack([np.cos(g0 * np.log(xs)), np.sin(g0 * np.log(xs))])
    coef, *_ = np.linalg.lstsq(Xd, y, rcond=None)
    res = np.linalg.norm(y - Xd @ coef) / np.linalg.norm(y)
    print(f"[7] complex O-BM rho0=0.8+10i, N={M2}: flips={flips}, max|S-T| (p>1e3)={maxerr:.1f}, "
          f"M_f/x^0.8 ~ a cos(10 log x)+b sin(10 log x): a,b={coef[0]:.3f},{coef[1]:.3f}, "
          f"amp={math.hypot(*coef):.3f}, rel.residual={res:.3f}; max|M_f|/x^0.8={np.abs(y).max():.3f}")
    Mc2 = M[xs] / xs ** b0
    print(f"    reference: same fit for M(x,chi)/x^0.8 gives amp="
          f"{math.hypot(*np.linalg.lstsq(Xd, Mc2, rcond=None)[0]):.4f}")


if __name__ == "__main__":
    main(int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 7)
