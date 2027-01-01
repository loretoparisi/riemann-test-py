import sys, numpy as np
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from weil_small_support_chi4 import fhat_sine, omega
def lam_A(L, K, R=6000.0, nr=800001):
    r = np.linspace(-R, R, nr); dr = r[1] - r[0]
    Fh = np.array([fhat_sine(k, L, r) for k in range(1, K + 1)])
    A = np.real((Fh * omega(r)) @ Fh.conj().T) * dr / (2 * np.pi)
    return np.linalg.eigvalsh(A / (L / 2)).min()
for K in [24, 32]:
    print("L=log3 K=%d lam_min(A)=%.6f" % (K, lam_A(np.log(3), K)))
lo, hi = 1.1, 1.3
for _ in range(18):
    m = (lo + hi) / 2
    lo, hi = (m, hi) if lam_A(m, 24) > 0 else (lo, m)
print("crossing L_A ~ %.4f (K=24)" % lo)
