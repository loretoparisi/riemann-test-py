"""Crude, proof-friendly sufficient condition for A(f) >= 0 (archimedean form of chi_{-4}).
For supp f in [-c, c]: |fhat(r)|^2 <= 2c ||f||^2 (Cauchy-Schwarz), so the mass of |fhat|^2/(2 pi) on
|r| < R is <= kappa ||f||^2, kappa = 2 R c / pi. Omega is even, increasing in |r| (checked on a grid here;
a proof uses psi' > 0 / the series for Re psi), so
  A(f) >= [Omega(R) (1 - kappa) + Omega(0) kappa] ||f||^2   whenever kappa <= 1 and Omega(R) >= 0.
Report the largest c for which some R makes the bracket positive, i.e. the largest F-support 2c."""
import numpy as np
from scipy.special import digamma
om = lambda r: np.log(4 / np.pi) + np.real(digamma(0.75 + 0.5j * r))
r = np.linspace(0, 200, 200001)
assert np.all(np.diff(om(r)) > 0)
print("Omega(0) = %.6f, zero of Omega at r0 ~ %.4f" % (om(0), r[np.argmax(om(r) > 0)]))
R = r[om(r) > 0]
c = np.pi * om(R) / (2 * R * (om(R) - om(0)))
i = np.argmax(c)
print("best R = %.3f, c_max = %.5f, F-support [-%.5f, %.5f] vs log 3 = %.5f" % (R[i], c[i], 2 * c[i], 2 * c[i], np.log(3)))
