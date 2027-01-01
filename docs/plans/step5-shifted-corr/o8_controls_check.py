#!/usr/bin/env python3
"""Numerical checks of the S4 planted-zero controls O8', O8, O8'' for chi = chi_{-4}.

Uncertified IEEE floats (mpmath at 30 digits for L-values and roots). Evidence, not proof.

What is computed (precise definitions)
--------------------------------------
chi = chi_{-4}. Lambda = von Mangoldt. u_p = p^{b0-1}.

O8'  F(s) = L(s,chi) / zeta_K(s+1-b0), zeta_K = zeta * L(.,chi) (K = Q(i)).
     mu_K := Dirichlet inverse of 1*chi (the coefficients of 1/zeta_K, i.e. Moebius of Z[i]
     pushed forward to norms: mu_K(p) = -2, mu_K(p^2) = 1 for p = 1 mod 4; mu_K(p^2) = -1 for
     p = 3 mod 4; mu_K(2) = -1; all other prime powers 0).
     f = chi * (mu_K(n) n^{b0-1}) is built by a multiplicative sieve from the local table of s4
     section 3, and cross-checked against the literal Dirichlet convolution for n <= 2000.
     mu_F = coefficients of 1/F = zeta_K(s+1-b0)/L(s,chi) (local table of s4), cross-checked as
     the Dirichlet inverse of f for n <= 2000.
     Lambda_F(n) = Lambda(n) [chi(n) - (1+chi(n)) n^{b0-1}]  (from -F'/F).
O8   S = greedy set of primes p = 1 mod 4: p in S iff #S(p-) < T1(p) = sum_{q<=p, q prime,
     q = 1 mod 4} q^{b0-1}. f completely multiplicative, f(p) = -chi(p) for p in S, chi(p) else.
     Lambda_F = Lambda f, mu_F = mu f.
O8'' F_d(s) = L(s,chi) P_d(2^{-s}), P_d(X) = 1 - X - ... - X^d.

C_G(h;x) = sum_{n<=x} Lambda_G(n) Lambda_G(n+h);  psi_G(x) = sum_{n<=x} Lambda_G(n).
D(f,chi;x)^2 = sum_{p<=x} (1 - f(p) chi(p))/p.
Smoothed value (heuristic): S_N(sigma) = sum_{n<=NMAX} f(n) n^{-sigma} exp(-n/N); by Mellin
(Gamma(w) N^w) this tends to F(sigma) when F is holomorphic with moderate growth on
Re s > sigma - (small); poles of F sit at rho_K - 1 + b0 (Re = b0 - 1/2 under GRH).

Usage: OMP_NUM_THREADS=1 python o8_controls_check.py   -> o8_controls_results.json
"""
from __future__ import annotations

import json
import math
import os
import resource
import time

import mpmath as mp
import numpy as np
from scipy.special import exp1

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "o8_controls_results.json")
BETAS = (0.6, 0.75, 0.9)
HS = (2, 4, 6)
XMAX = 10 ** 7
XS = (10 ** 5, 10 ** 6, 3 * 10 ** 6, 10 ** 7)
NBOUND = 10 ** 6  # range for the |f|, |mu_F| <= 1 checks
mp.mp.dps = 30


# ----------------------------------------------------------------- basics
def primes_upto(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    s[4::2] = False
    for i in range(3, int(n ** 0.5) + 1, 2):
        if s[i]:
            s[i * i :: 2 * i] = False
    return np.nonzero(s)[0].astype(np.int64)


def chi_arr(n):
    k = np.arange(n + 1) % 4
    return np.where(k == 1, 1, np.where(k == 3, -1, 0)).astype(np.int8)


def lambda_arr(n, primes):
    lam = np.zeros(n + 1)
    lam[primes] = np.log(primes.astype(float))
    for p in primes[primes <= int(n ** 0.5)]:
        q = int(p) * int(p)
        while q <= n:
            lam[q] = math.log(p)
            q *= int(p)
    return lam


def mult_sieve(n, primes, local):
    """Multiplicative function with f(p^k) = local(p, k) (p an int array for k = 1)."""
    f = np.ones(n + 1)
    f[0] = 0.0
    r = int(n ** 0.5)
    small = primes[primes <= r]
    large = primes[primes > r]
    for p in small:
        p = int(p)
        k, q = 1, p
        while q <= n:
            idx = np.arange(q, n + 1, q)
            idx = idx[(idx // q) % p != 0]
            f[idx] *= local(np.array([p]), k)[0]
            k += 1
            q *= p
    vals = local(large, 1)
    for p, v in zip(large.tolist(), vals.tolist()):
        f[p::p] *= v
    return f


def o8p_local_f(b0):
    def loc(p, k):
        u = p.astype(float) ** (b0 - 1)
        r = p % 4
        if k == 1:
            return np.where(p == 2, -u, np.where(r == 1, 1 - 2 * u, -1.0))
        return np.where(p == 2, 0.0, np.where(r == 1, (1 - u) ** 2, (-1.0) ** k * (1 - u * u)))
    return loc


def o8p_local_mu(b0):
    def loc(p, k):
        u = p.astype(float) ** (b0 - 1)
        r = p % 4
        m1 = (k + 1) * u ** k - k * u ** (k - 1)
        m3 = u ** (2 * (k // 2))
        return np.where(p == 2, u ** k, np.where(r == 1, m1, m3))
    return loc


def dirichlet_conv(a, b, n):
    c = np.zeros(n + 1)
    for d in range(1, n + 1):
        if a[d] != 0:
            c[d::d][: n // d] += a[d] * b[1 : n // d + 1]
    return c


def dirichlet_inverse(a, n):
    inv = np.zeros(n + 1)
    acc = np.zeros(n + 1)
    for d in range(1, n + 1):
        inv[d] = 1.0 / a[1] if d == 1 else -acc[d] / a[1]
        if inv[d] != 0 and 2 * d <= n:
            acc[2 * d :: d] += inv[d] * a[2 : n // d + 1]
    return inv


def corr(a, h, xs):
    """C(h;x) for x in xs: cumulative sums of a[n] a[n+h]."""
    prod = a[1 : XMAX + 1] * a[1 + h : XMAX + 1 + h]
    cs = np.cumsum(prod)
    return [float(cs[x - 1]) for x in xs]


def L_chi(s):
    return mp.dirichlet(s, [0, 1, 0, -1])


def zeta_K(w):
    return mp.zeta(w) * L_chi(w)


def smoothed(f, logn, n, sigma, N):
    w = np.exp(-sigma * logn - n / N)
    return float(f[1 : len(n) + 1] @ w)


# ----------------------------------------------------------------- main
def main():
    t0 = time.time()
    M = XMAX + max(HS) + 2
    primes = primes_upto(M)
    chi = chi_arr(M)
    lam = lambda_arr(M, primes)
    lchi = lam * chi
    nn = np.arange(M + 1, dtype=float)
    nn[0] = 1.0
    n_all = np.arange(1, XMAX + 1, dtype=float)
    logn = np.log(n_all)
    res = {
        "label": "uncertified floats (IEEE double; mpmath 30 digits for L-values/roots); evidence not proof",
        "xmax": XMAX, "x_grid": list(XS), "h": list(HS), "betas": list(BETAS),
        "definitions": __doc__.split("What is computed (precise definitions)")[1].split("Usage:")[0].strip(),
    }
    Cchi = {h: corr(lchi, h, XS) for h in HS}
    psichi = np.cumsum(lchi[1 : XMAX + 1])
    res["C_chi"] = {str(h): Cchi[h] for h in HS}

    # --------------------------------------------------------- O8'
    o8p = {}
    sig_off = (-0.08, -0.04, -0.02, 0.0, 0.02, 0.05, 0.1, 0.2)
    Ns = (1e5, 3e5, 1e6)
    for b0 in BETAS:
        d = {}
        nb = NBOUND
        f = mult_sieve(XMAX, primes[primes <= XMAX], o8p_local_f(b0))
        mu = mult_sieve(nb, primes[primes <= nb], o8p_local_mu(b0))
        d["max_abs_f_n_le_1e6"] = float(np.max(np.abs(f[1 : nb + 1])))
        d["max_abs_muF_n_le_1e6"] = float(np.max(np.abs(mu[1 : nb + 1])))
        d["max_abs_muF_2_le_n_le_1e6"] = float(np.max(np.abs(mu[2 : nb + 1])))
        d["argmax_abs_muF_n_ge_2"] = int(np.argmax(np.abs(mu[2 : nb + 1])) + 2)
        d["min_muF"] = float(np.min(mu[1 : nb + 1]))
        # cross-check against literal convolutions, n <= 2000
        n0 = 2000
        ones = np.ones(n0 + 1); ones[0] = 0
        one_chi = dirichlet_conv(ones, chi[: n0 + 1].astype(float), n0)
        muK = dirichlet_inverse(one_chi, n0)
        g = np.zeros(n0 + 1)
        g[1:] = muK[1:] * np.arange(1, n0 + 1, dtype=float) ** (b0 - 1)
        f_conv = dirichlet_conv(chi[: n0 + 1].astype(float), g, n0)
        d["sieve_vs_convolution_maxdiff_f"] = float(np.max(np.abs(f_conv[1:] - f[1 : n0 + 1])))
        muF_inv = dirichlet_inverse(f[: n0 + 1], n0)
        d["sieve_vs_inverse_maxdiff_muF"] = float(np.max(np.abs(muF_inv[1:] - mu[1 : n0 + 1])))
        d["muK_first"] = [int(round(v)) for v in muK[1:26]]
        # Lambda_F
        lf = lam * (chi - (1 + chi) * nn ** (b0 - 1))
        d["max_abs_LambdaF_over_Lambda"] = float(np.max(np.abs(lf[2:]) / np.where(lam[2:] > 0, lam[2:], 1)))
        psiF = np.cumsum(lf[1 : XMAX + 1])
        d["dpsi_over_xb0"] = [float((psiF[x - 1] - psichi[x - 1]) / x ** b0) for x in XS]
        d["dpsi_target"] = -1 / b0
        d["dC_over_xb0"] = {}
        d["transfer_ratio"] = {}
        for h in HS:
            cf = corr(lf, h, XS)
            dc = [cf[i] - Cchi[h][i] for i in range(len(XS))]
            d["dC_over_xb0"][str(h)] = [dc[i] / XS[i] ** b0 for i in range(len(XS))]
            d["transfer_ratio"][str(h)] = [abs(dc[i]) / (8 * math.log(XS[i] + h) ** 2 * XS[i] ** b0 / b0)
                                           for i in range(len(XS))]
        # smoothed partial sums vs exact F = L/zeta_K(s+1-b0) (known continuation)
        rows = []
        for so in sig_off:
            s = b0 + so
            exact = float(L_chi(s) / zeta_K(s + 1 - b0)) if so != 0 else 0.0
            sm = [smoothed(f, logn, n_all, s, N) for N in Ns]
            rows.append({"sigma": s, "exact": exact, "smoothed": sm})
        d["F_real_axis"] = {"N": list(Ns), "rows": rows,
                            "slope_at_b0_exact": float(4 / mp.pi * L_chi(b0))}
        o8p[str(b0)] = d
        del f, mu, lf, psiF
    res["O8prime"] = o8p

    # --------------------------------------------------------- O8
    o8 = {}
    p1 = primes[(primes % 4 == 1) & (primes <= XMAX)]
    for b0 in BETAS:
        d = {}
        T1 = np.cumsum(p1.astype(float) ** (b0 - 1))
        inS = np.zeros(len(p1), dtype=bool)
        cnt = 0
        for i in range(len(p1)):
            if cnt < T1[i]:
                inS[i] = True
                cnt += 1
        S = p1[inS]
        cntS = np.cumsum(inS)
        E1 = cntS - T1
        d["max_abs_E1"] = float(np.max(np.abs(E1)))
        d["size_S"] = int(len(S))
        d["S_first"] = S[:15].tolist()
        d["countS_over_asymp"] = [float(np.sum(S <= x) / (x ** b0 / (2 * b0 * math.log(x)))) for x in XS]
        d["D2"] = [float(2 * np.sum(1.0 / S[S <= x])) for x in XS]
        d["D2_tail_est_E1"] = [float(exp1((1 - b0) * math.log(x))) for x in XS]
        d["D2_limit_est"] = d["D2"][-1] + d["D2_tail_est_E1"][-1]
        lamS = np.ones(M + 1, dtype=np.int8)
        for p in S.tolist():
            q = p
            while q <= M:
                lamS[q::q] *= -1
                q *= p
        f = (chi * lamS).astype(np.int8)
        ff = f[: XMAX + 1].astype(float)
        lf = lam * f
        d["max_abs_LambdaF_minus_abs_Lambdachi"] = float(np.max(np.abs(np.abs(lf) - np.abs(lchi))))
        psiF = np.cumsum(lf[1 : XMAX + 1])
        d["dpsi_over_xb0"] = [float((psiF[x - 1] - psichi[x - 1]) / x ** b0) for x in XS]
        d["dpsi_target"] = -1 / b0
        d["dC_over_xb0"] = {}
        d["transfer_ratio"] = {}
        for h in HS:
            cf = corr(lf, h, XS)
            dc = [cf[i] - Cchi[h][i] for i in range(len(XS))]
            d["dC_over_xb0"][str(h)] = [dc[i] / XS[i] ** b0 for i in range(len(XS))]
            d["transfer_ratio"][str(h)] = [abs(dc[i]) / (8 * math.log(XS[i] + h) ** 2 * XS[i] ** b0 / b0)
                                           for i in range(len(XS))]
        # F(sigma): Euler product over S (sigma > b0, with E1 tail) and smoothed sums
        Sf = S.astype(float)
        rows = []
        for so in sig_off:
            s = b0 + so
            Ls = float(L_chi(s))
            if so > 0:
                logprod = float(np.sum(np.log((1 - Sf ** -s) / (1 + Sf ** -s))))
                tail = -float(exp1(so * math.log(XMAX)))
                euler_trunc = Ls * math.exp(logprod)
                euler_tail = Ls * math.exp(logprod + tail)
            else:
                euler_trunc = euler_tail = None
            sm = [smoothed(ff, logn, n_all, s, N) for N in Ns]
            rows.append({"sigma": s, "L": Ls, "euler_trunc": euler_trunc,
                         "euler_with_tail": euler_tail, "smoothed": sm})
        d["F_real_axis"] = {"N": list(Ns), "rows": rows, "label": "heuristic"}
        o8[str(b0)] = d
        del f, ff, lf, lamS, psiF
    res["O8"] = o8

    # --------------------------------------------------------- O8''
    o8pp = {}
    for dd in (2, 3, 4, 5, 8):
        e = {}
        P = lambda z: 1 - sum(z ** k for k in range(1, dd + 1))
        z = mp.findroot(P, mp.mpf("0.6"))
        b0 = -mp.log(z, 2)
        e["z"] = float(z)
        e["beta0"] = float(b0)
        e["F_abs_at_zeros"] = []
        for k in (0, 1, 2):
            s = b0 + 2j * mp.pi * k / mp.log(2)
            e["F_abs_at_zeros"].append(float(abs(L_chi(s) * P(mp.power(2, -s)))))
        e["L_abs_at_zeros"] = [float(abs(L_chi(b0 + 2j * mp.pi * k / mp.log(2)))) for k in (0, 1, 2)]
        rts = np.roots([-1.0] * dd + [1.0])  # coefficients of -X^d - ... - X + 1
        other = sorted(abs(r) for r in rts if abs(r - float(z)) > 1e-9)
        e["min_abs_other_roots_X"] = float(other[0])
        e["max_re_other_zeros"] = float(max(-math.log2(a) for a in other))
        # coefficients: literal convolution chi * c  vs closed form, periodicity mod 2^{d+2}
        n0 = 20000
        c = np.zeros(n0 + 1); c[1] = 1
        for k in range(1, dd + 1):
            if 2 ** k <= n0:
                c[2 ** k] = -1
        fd = dirichlet_conv(chi[: n0 + 1].astype(float), c, n0)
        per = 2 ** (dd + 2)
        e["period"] = per
        e["periodic"] = bool(np.all(fd[1 + per :] == fd[1 : n0 + 1 - per]))
        e["period_sum"] = float(np.sum(fd[1 : per + 1]))
        e["max_abs_f"] = float(np.max(np.abs(fd[1:])))
        e["not_periodic_mod_half"] = bool(np.any(fd[1 + per // 2 :] != fd[1 : n0 + 1 - per // 2]))
        o8pp[str(dd)] = e
    res["O8pp"] = o8pp
    res["runtime_s"] = time.time() - t0
    res["peak_rss_gb"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6
    with open(OUT, "w") as fh:
        json.dump(res, fh, indent=1)
    print(f"wrote {OUT} in {res['runtime_s']:.1f}s, peak RSS {res['peak_rss_gb']:.2f} GB")


if __name__ == "__main__":
    main()
