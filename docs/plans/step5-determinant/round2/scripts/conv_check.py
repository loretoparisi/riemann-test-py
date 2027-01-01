"""Rayleigh-Ritz convergence of lambda_min(A) (archimedean form of chi_{-4}) in the basis size K,
and the crossing point L_A where lambda_min(A) changes sign. Evidence only."""
import sys
import numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from weil_small_support_chi4 import fhat_sine, omega

def lam_A(L, K, R=3000.0, nr=400001):
    r = np.linspace(-R, R, nr); dr = r[1] - r[0]
    Fh = np.array([fhat_sine(k, L, r) for k in range(1, K + 1)])
    A = np.real((Fh * omega(r)) @ Fh.conj().T) * dr / (2 * np.pi)
    return np.linalg.eigvalsh(A / (L / 2)).min()

for K in [4, 8, 12, 16]:
    print("L=log3 K=%d lam_min(A)=%.6f" % (K, lam_A(np.log(3), K)))
lo, hi = 1.1, 1.4
for _ in range(25):
    m = (lo + hi) / 2
    lo, hi = (m, hi) if lam_A(m, 12) > 0 else (lo, m)
print("crossing L_A ~ %.4f (K=12)  exp(L_A)=%.4f" % (lo, np.exp(lo)))
