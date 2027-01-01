"""Weil explicit formula and small-support Weil positivity for L(s, chi_{-4}).

Evidence only (no proof). Run with OMP_NUM_THREADS=1.

Conventions: f real, supp f in [-L/2, L/2], F = f * f~, supp F in [-L, L],
h(r) = int F(x) e^{irx} dx = |fhat(r)|^2 on the real line.
Explicit formula (chi_{-4}: q = 4, odd, a = 1, real, primitive):
  sum_gamma h(gamma) = (1/2pi) int h(r) Omega(r) dr - sum_n Lam(n) chi(n) n^{-1/2} (F(log n) + F(-log n)),
  Omega(r) = log(q/pi) + Re psi((1/2 + a + i r)/2).
Step 1 checks this identity against 2072 zeros (gamma <= 2099.5).
Step 2 computes lambda_min(L) of the archimedean form A and of the full form W on a sine basis.
"""
import numpy as np
from scipy.special import digamma

import os
# Zeros of L(s, chi_-4) up to height 2099.5 (2072 values, e.g. from PARI lfunzeros); path via env var.
ZEROS = np.load(os.environ.get("CHI4_ZEROS_NPY", "chi4_zeros.npy"))
Q, A_PAR = 4.0, 1.0


def chi4(n):
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)


def vonmangoldt_table(nmax):
    lam = np.zeros(nmax + 1)
    for p in range(2, nmax + 1):
        if all(p % d for d in range(2, int(p**0.5) + 1)):
            pk = p
            while pk <= nmax:
                lam[pk] = np.log(p)
                pk *= p
    return lam


def fhat_sine(k, L, r):
    """Fourier transform of sin(k pi (x + L/2)/L) on [-L/2, L/2]."""
    c, a = L / 2, k * np.pi / L
    t1 = np.exp(1j * a * c) * 2 * c * np.sinc((r + a) * c / np.pi)
    t2 = np.exp(-1j * a * c) * 2 * c * np.sinc((r - a) * c / np.pi)
    return (t1 - t2) / (2j)


def omega(r):
    return np.log(Q / np.pi) + np.real(digamma((0.5 + A_PAR + 1j * r) / 2))


def forms(L, K, R=3000.0, nr=600001):
    r = np.linspace(-R, R, nr)
    dr = r[1] - r[0]
    Fh = np.array([fhat_sine(k, L, r) for k in range(1, K + 1)])
    Om = omega(r)
    A = np.real((Fh * Om) @ Fh.conj().T) * dr / (2 * np.pi)
    # tail |r| > R: |fhat|^2 ~ C/r^4 is negligible for K <= 12, R = 3000
    G = np.real(Fh @ Fh.conj().T) * dr / (2 * np.pi)  # should be (L/2) I
    # prime part: C_jk(u) = int phi_j(x) phi_k(x - u) dx
    nmax = int(np.exp(L)) + 1
    lam = vonmangoldt_table(nmax)
    x = np.linspace(-L / 2, L / 2, 4001)
    dx = x[1] - x[0]
    phi = lambda k, y: np.where(np.abs(y) <= L / 2, np.sin(k * np.pi * (y + L / 2) / L), 0.0)
    P = np.zeros((K, K))
    for n in range(2, nmax + 1):
        if lam[n] == 0 or chi4(n) == 0 or np.log(n) >= L:
            continue
        u, w = np.log(n), lam[n] * chi4(n) / np.sqrt(n)
        for j in range(K):
            for k in range(K):
                cp = np.trapezoid(phi(j + 1, x) * phi(k + 1, x - u), dx=dx)
                cm = np.trapezoid(phi(j + 1, x) * phi(k + 1, x + u), dx=dx)
                P[j, k] += w * (cp + cm)
    P = (P + P.T) / 2
    return A, P, G


def zero_side(L, K, c):
    g = ZEROS
    fh = sum(ci * fhat_sine(k + 1, L, g) for k, ci in enumerate(c))
    s = 2 * np.sum(np.abs(fh) ** 2)  # zeros come in +-gamma (chi real)
    # tail beyond T: density (1/2pi) log(q r / 2pi) per sign
    T = g[-1]
    rt = np.linspace(T, 2e5, 2000001)
    fht = sum(ci * fhat_sine(k + 1, L, rt) for k, ci in enumerate(c))
    s += 2 * np.trapezoid(np.abs(fht) ** 2 * np.log(Q * rt / (2 * np.pi)) / (2 * np.pi), rt)
    return s


if __name__ == "__main__":
    rng = np.random.default_rng(0)
    print("== Step 1: explicit-formula check (formula side vs zero side) ==")
    for L in [1.0, 2.0, 3.0]:
        K = 6
        A, P, G = forms(L, K)
        assert np.allclose(G, (L / 2) * np.eye(K), atol=1e-4)
        c = rng.standard_normal(K) / np.arange(1, K + 1) ** 2
        lhs = c @ (A - P) @ c
        print(f"L={L}: formula W={lhs:.6f}  zero sum={zero_side(L, K, c):.6f}")
    print("== Step 2: lambda_min of A (archimedean only) and W = A - P, normalised by ||f||^2 ==")
    print("   L     lam_min(A)   lam_min(W)   primes with log n < L")
    for L in [0.25, 0.5, 0.75, 1.0, np.log(3) - 1e-3, 1.25, 1.5, 1.75, 2.0, 2.5, 3.0]:
        K = 10
        A, P, G = forms(L, K)
        Gi = np.linalg.inv(np.linalg.cholesky(G))
        la = np.linalg.eigvalsh(Gi @ A @ Gi.T).min()
        lw = np.linalg.eigvalsh(Gi @ (A - P) @ Gi.T).min()
        ps = [n for n in range(3, int(np.exp(L)) + 1) if np.log(n) < L and chi4(n) != 0
              and all(n % p for p in range(2, n)) ]
        print(f"{L:6.4f}  {la:+.6f}   {lw:+.6f}   {ps}")
