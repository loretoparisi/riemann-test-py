"""Strand M4 light numerics (uncertified floats).

Liouville twisted by chi_{-4}: L(x,chi) = sum_{n<=x} lambda(n) chi(n), its sign,
T(x) = sum lambda chi(n)/n vs pi/2, and partial sums D_N(s) of 1/L(s,chi).
Run:  python m4_check.py [N]      (default 10**7)
pytest: test_m4_fast (N = 2*10**5).
"""
import sys
import numpy as np
import mpmath as mp


def sieve(N):
    """Return (lam, mu, chi) arrays on 0..N (int8)."""
    spf = np.zeros(N + 1, dtype=np.int32)
    for p in range(2, int(N ** 0.5) + 1):
        if spf[p] == 0:
            blk = spf[p * p::p]
            blk[blk == 0] = p
    idx = np.arange(N + 1, dtype=np.int64)
    spf[spf == 0] = idx[spf == 0].astype(np.int32)  # primes (and 0,1 placeholders)
    Omega = np.zeros(N + 1, dtype=np.int16)
    mu = np.zeros(N + 1, dtype=np.int8)
    mu[1] = 1
    for n in range(2, N + 1):
        p = spf[n]
        m = n // p
        Omega[n] = Omega[m] + 1
        mu[n] = 0 if (m % p == 0) else -mu[m]
    lam = np.where(Omega % 2 == 0, 1, -1).astype(np.int8)
    lam[0] = 0
    r = idx % 4
    chi = np.where(r == 1, 1, np.where(r == 3, -1, 0)).astype(np.int8)
    return lam, mu, chi


def sieve_fast(N):
    """Vectorised sieve of Omega and mu (faster for 10^7)."""
    Omega = np.zeros(N + 1, dtype=np.int8)
    sqfree = np.ones(N + 1, dtype=bool)
    omega = np.zeros(N + 1, dtype=np.int8)
    is_p = np.ones(N + 1, dtype=bool)
    is_p[:2] = False
    for p in range(2, int(N ** 0.5) + 1):
        if is_p[p]:
            is_p[p * p::p] = False
    for p in np.nonzero(is_p)[0]:
        p = int(p)
        omega[p::p] += 1
        pk = p
        while pk <= N:
            Omega[pk::pk] += 1
            pk *= p
        if p * p <= N:
            sqfree[p * p::p * p] = False
    lam = np.where(Omega % 2 == 0, 1, -1).astype(np.int8)
    lam[0] = 0
    mu = np.where(sqfree, np.where(omega % 2 == 0, 1, -1), 0).astype(np.int8)
    mu[0] = 0
    r = np.arange(N + 1) % 4
    chi = np.where(r == 1, 1, np.where(r == 3, -1, 0)).astype(np.int8)
    return lam, mu, chi


def analyse(N):
    lam, mu, chi = sieve_fast(N)
    a = (lam.astype(np.int64) * chi)
    Lx = np.cumsum(a)
    n = np.arange(N + 1, dtype=np.float64)
    out = {}
    L_half = float(mp.dirichlet(0.5, [0, 1, 0, -1]))
    c = 1.0 / (2 * L_half)          # predicted main term c*sqrt(x)
    out["L(1/2,chi)"] = L_half
    out["c=1/(2L(1/2))"] = c
    xs = np.arange(1, N + 1)
    Lv = Lx[1:]
    out["#x<=N with L(x,chi)<0"] = int(np.sum(Lv < 0))
    out["#x<=N with L(x,chi)<=0"] = int(np.sum(Lv <= 0))
    neg = np.nonzero(Lv <= 0)[0]
    out["first x with L<=0"] = int(xs[neg[0]]) if len(neg) else None
    out["last x<=N with L<=0"] = int(xs[neg[-1]]) if len(neg) else None
    out["min L(x)"] = int(Lv.min())
    nrm = Lv / np.sqrt(xs)
    tail = xs >= 1000
    out["mean L/sqrt x (x>=1e3)"] = float(nrm[tail].mean())
    out["min L/sqrt x (x>=1e3)"] = float(nrm[tail].min())
    out["max L/sqrt x (x>=1e3)"] = float(nrm[tail].max())
    # log-density of L(x)>0 on [1,N] (integer steps, weight 1/x)
    w = 1.0 / xs
    out["logdens(L>0)"] = float(np.sum(w * (Lv > 0)) / np.sum(w))
    # T(x) = sum lambda chi / n vs pi/2, predicted T - pi/2 ~ -c/sqrt(x)
    T = np.cumsum(a[1:] / n[1:])
    dT = (T - np.pi / 2) * np.sqrt(xs)
    out["T(N)-pi/2"] = float(T[-1] - np.pi / 2)
    out["#x in[1e3,N] with T(x)>=pi/2"] = int(np.sum((T >= np.pi / 2) & tail))
    out["mean sqrt(x)(T-pi/2) (x>=1e3)"] = float(dT[tail].mean())
    # Moebius twisted partial sums
    m = (mu.astype(np.int64) * chi)
    M = np.cumsum(m)
    out["max |M(x,chi)|/sqrt x (x>=1e3)"] = float(np.max(np.abs(M[1:][tail]) / np.sqrt(xs[tail])))
    # D_N(s) partial sums of 1/L at a few s
    nz = np.nonzero(m)[0]
    mv = m[nz].astype(np.float64)
    ln = np.log(nz.astype(np.float64))
    res = {}
    for s in [1.0, 0.75, 0.6, complex(0.5, 6.020948904697597), complex(1.0, 6.020948904697597)]:
        Ds = {}
        for NN in [N // 100, N // 10, N]:
            k = nz <= NN
            Ds[NN] = complex(np.sum(mv[k] * np.exp(-s * ln[k])))
        tgt = 1 / complex(mp.dirichlet(s, [0, 1, 0, -1]))
        res[str(s)] = (Ds, tgt)
    out["D_N"] = res
    return out


def test_m4_fast():
    o = analyse(2 * 10 ** 5)
    assert abs(o["L(1/2,chi)"] - 0.6676914571896) < 1e-9
    # main-term sign: L(x,chi) normalised mean close to c ~ 0.749
    assert 0.4 < o["mean L/sqrt x (x>=1e3)"] < 1.1
    # Sum lambda chi / n -> pi/2 from below on average
    assert abs(o["T(N)-pi/2"]) < 0.02
    assert o["mean sqrt(x)(T-pi/2) (x>=1e3)"] < 0
    D, tgt = o["D_N"]["1.0"]
    assert abs(D[max(D)] - 4 / np.pi) < 1e-2


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 7
    o = analyse(N)
    for k, v in o.items():
        if k != "D_N":
            print(f"{k}: {v}")
    for s, (D, tgt) in o["D_N"].items():
        print(f"s={s}: 1/L={tgt:.6f}; " + "; ".join(f"D_{NN}={D[NN]:.6f}" for NN in D))
