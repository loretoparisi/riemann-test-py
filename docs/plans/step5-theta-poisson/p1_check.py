"""P1 light numerics (uncertified floats): heat flow H_t for chi_{-4} and the O-FE control.

Conventions (ours, not Polymath's): s = 1/2 + i z,
  Xi_chi(z) = (4/pi)^{(s+1)/2} Gamma((s+1)/2) L(s, chi_{-4}) = int_R Phi(u) e^{izu} du,
  Phi(u) = 2 theta(e^{2|u|}) e^{3|u|/2},  theta(t) = sum_{n>=1} n chi(n) e^{-pi n^2 t/4}  (= eta(it)^3 > 0).
  H_t(z) = int_R e^{t u^2} Phi(u) e^{izu} du,   so  d/dt H_t = -d^2/dz^2 H_t.
  A zero rho = beta + i gamma corresponds to z = gamma - i(beta - 1/2); trivial strip |Im z| <= 1/2,
  so de Bruijn gives Lambda_chi <= 1/8 here (= 1/2 in Polymath scaling z_P = 2z, t_P = 4t).
O-FE: G(s) = L(s)(1+p^{b0-s})(1+p^{1-b0-s}) gives Xi_G(z) = Xi_chi(z) * 2(cos(z a) + cosh(delta a)),
  a = log p, delta = b0 - 1/2, kernel Phi_G(u) = Phi(u+a) + Phi(u-a) + 2 cosh(delta a) Phi(u) > 0.
"""
import numpy as np
import mpmath as mp
from scipy.optimize import fsolve

P, B0 = 5, 0.8
A = np.log(P)
DELTA = B0 - 0.5
U = np.linspace(-12.0, 12.0, 24001)   # trapezoid on the full line (integrand even, super-exp decay)
DU = U[1] - U[0]


def theta(t):
    k = np.arange(0, 12)[:, None]
    return np.sum((-1.0) ** k * (2 * k + 1) * np.exp(-np.pi * (2 * k + 1) ** 2 * t[None, :] / 4), axis=0)


def phi(u):
    v = np.abs(u)
    x = np.exp(np.minimum(2 * v, 8.0))           # theta(e^{16}) underflows to 0 anyway
    return 2 * theta(x) * np.exp(1.5 * v)


PHI = phi(U)
PHI_G = phi(U + A) + phi(U - A) + 2 * np.cosh(DELTA * A) * PHI


def H(t, z, kern=PHI_G):
    z = np.atleast_1d(np.asarray(z, dtype=complex))
    w = np.exp(t * U ** 2) * kern
    return (np.cos(np.outer(z, U)) @ w) * DU


def Hz(t, z, kern=PHI_G):
    z = np.atleast_1d(np.asarray(z, dtype=complex))
    w = np.exp(t * U ** 2) * kern * (-U)
    return (np.sin(np.outer(z, U)) @ w) * DU


def xi_chi_mpmath(z):
    s = mp.mpf(1) / 2 + 1j * mp.mpmathify(z)
    L = mp.dirichlet(s, [0, 1, 0, -1])
    return complex((4 / mp.pi) ** ((s + 1) / 2) * mp.gamma((s + 1) / 2) * L)


def newton(t, z0):
    z = complex(z0)
    for _ in range(60):
        dz = H(t, z)[0] / Hz(t, z)[0]
        z -= dz
        if abs(dz) < 1e-13:
            break
    return z


def collision(k):
    """Track planted zero z_k(t) = (2k+1)pi/a + i*delta upward in t, then solve H=H'=0 on the real axis."""
    z = complex((2 * k + 1) * np.pi / A, DELTA)
    t, dt, path = 0.0, 0.002, []
    while True:
        z = newton(t, z)
        path.append((t, z))
        if abs(z.imag) < 0.03 or t > 0.2:
            break
        t += dt
    f = lambda v: [H(v[1], v[0])[0].real, Hz(v[1], v[0])[0].real]
    x, ts = fsolve(f, [z.real, t + z.imag ** 2 / 2])
    return path, x, ts


def checks():
    out = {}
    # 1. normalisation of the theta integral vs mpmath
    for z in [0.0, 3.0, 6.020948904697596]:
        out[f"Xi_chi({z:.3f}) integral vs mpmath"] = (H(0, z, PHI)[0].real, xi_chi_mpmath(z).real)
    # 2. positivity of kernels
    out["min Phi, min Phi_G on |u|<3"] = (PHI[np.abs(U) < 3].min(), PHI_G[np.abs(U) < 3].min())
    # 3. planted zero of O-FE at t = 0
    z0 = complex(np.pi / A, DELTA)
    out["|H_0^G(planted)| / |H_0^G(real part)|"] = abs(H(0, z0)[0]) / abs(H(0, z0.real)[0])
    return out


if __name__ == "__main__":
    for k_, v in checks().items():
        print(k_, v)
    for k in range(6):
        path, x, ts = collision(k)
        g = (2 * k + 1) * np.pi / A
        print(f"pair k={k}: gamma={g:.4f}, collision at x={x:.5f}, t*={ts:.5f}"
              f"  (pure-pair de Bruijn bound delta^2/2={DELTA**2/2:.4f}); "
              f"Im z at t=0.01: {[p[1].imag for p in path if abs(p[0]-0.01)<1e-9]}")
