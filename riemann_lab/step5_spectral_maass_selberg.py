"""Step 5, candidate S1: Maass-Selberg (truncated Eisenstein) positivity for PSL2(Z[i]) (numerical evidence only).

Setting (Elstrodt-Grunewald-Mennicke normalisation, hyperbolic 3-space, Laplace eigenvalue s(2 - s), unitary axis
Re s = 1).  The Eisenstein series of PSL2(Z[i]) has constant term y^s + phi(s) y^(2 - s) with

    phi(s) = xi_K(s - 1) / xi_K(s) = (pi / (s - 1)) zeta_K(s - 1) / zeta_K(s),   K = Q(i),
    xi_K(s) = 4^(s/2) Gamma_C(s) zeta_K(s) = 2 Lambda_zeta(s) Lambda_chi(s),  xi_K(s) = xi_K(1 - s),
    Lambda_zeta(s) = Gamma_R(s) zeta(s),  Lambda_chi(s) = 4^(s/2) Gamma_R(s + 1) L(s, chi_-4),
    Gamma_R(s) = pi^(-s/2) Gamma(s/2), Gamma_C(s) = 2 (2 pi)^(-s) Gamma(s) = Gamma_R(s) Gamma_R(s + 1).

By the functional equation phi(s) = xi_K(2 - s) / xi_K(s), phi(s) phi(2 - s) = 1, |phi(1 + it)| = 1.
Maass-Selberg (cusp cross-section factor A > 0 dropped), s = sigma + it, sigma != 1, t != 0, T >= 1:

    MS_T(s) = (T^(2 sigma - 2) - |phi(s)|^2 T^(2 - 2 sigma)) / (2 sigma - 2) - Im(phi(s) T^(-2it)) / t  = ||Lambda^T E(s)||^2 / A >= 0,
    MS_T(1 + it) = 2 log T + w(t) - Im(phi(1 + it) T^(-2it)) / t,   w(t) = -Re phi'/phi(1 + it) = 2 Re xi'/xi(1 + it).

The same formula is evaluated for "fake" scattering functions phi_X(s) = Lambda_X(2 - s) / Lambda_X(s) built from any
completed function with Lambda_X(s) = Lambda_X(1 - s) and real coefficients (these satisfy phi phi(2 - s) = 1 and
|phi| = 1 on Re s = 1 but come from no automorphic form):
    "zetaK"    the genuine Bianchi phi (positivity is a theorem here),
    "chi4"     Lambda_chi alone,
    "planted"  xi_K(s) * N(s), N(s) = ((s - b)^2 + g^2)((s - 1 + b)^2 + g^2) with rho0 = b + ig = 0.8 + 8i
               (an entire function with the same functional equation and an off-line zero quartet),
    "DH"       Davenport-Heilbronn f (odd, mod 5, root number +1), Lambda_f(s) = 5^(s/2) Gamma_R(s + 1) f(s).
A zero rho = beta + i gamma of Lambda_X is a POLE of phi_X at s = rho (Re s = beta < 1 if beta < 1) and a ZERO of
phi_X at s = 1 + rho and s = 2 - conj(rho).
"""
from __future__ import annotations

import math

import mpmath as mp
import numpy as np
from scipy.special import loggamma

from riemann_lab.s33_gram import hurwitz

KAPPA = (math.sqrt(10 - 2 * math.sqrt(5)) - 2) / (math.sqrt(5) - 1)
RHO0 = complex(0.8, 8.0)
RHO_OUT = complex(1.1, 8.0)
MODELS = ("zetaK", "chi4", "planted", "DH")


def _lgR(s):
    """log Gamma_R(s)."""
    return -0.5 * s * math.log(math.pi) + loggamma(0.5 * s)


def _zeta(s, N=200):
    return hurwitz(s, 1.0, N)


def _L4(s, N=200):
    return np.exp(-s * math.log(4)) * (hurwitz(s, 0.25, N) - hurwitz(s, 0.75, N))


def _fDH(s, N=200):
    return np.exp(-s * math.log(5)) * (hurwitz(s, .2, N) + KAPPA * hurwitz(s, .4, N) - KAPPA * hurwitz(s, .6, N)
                                       - hurwitz(s, .8, N))


def _N(s, rho0=RHO0):
    b, g = rho0.real, rho0.imag
    return ((s - b) ** 2 + g ** 2) * ((s - 1 + b) ** 2 + g ** 2)


def log_Lambda(model, s, N=200):
    """log of the completed function (branch irrelevant: only differences of logs at two points are exponentiated)."""
    s = np.asarray(s, dtype=complex)
    with np.errstate(all="ignore"):
        lchi = 0.5 * s * math.log(4) + _lgR(s + 1) + np.log(_L4(s, N))
        if model == "chi4":
            return lchi
        if model == "DH":
            return 0.5 * s * math.log(5) + _lgR(s + 1) + np.log(_fDH(s, N))
        lk = math.log(2) + _lgR(s) + np.log(_zeta(s, N)) + lchi
        if model == "zetaK":
            return lk
        if model == "planted":
            return lk + np.log(_N(s))
        if model == "planted_out":                    # control: quartet with beta = 1.1 > 1 (outside the strip)
            return lk + np.log(_N(s, RHO_OUT))
    raise ValueError(model)


def phi(model, s, N=200):
    """phi_X(s) = Lambda_X(2 - s) / Lambda_X(s) (= Lambda_X(s - 1)/Lambda_X(s))."""
    s = np.asarray(s, dtype=complex)
    return np.exp(log_Lambda(model, 2 - s, N) - log_Lambda(model, s, N))


def phi_K_direct(s):
    """Check of the normalisation: (pi/(s - 1)) zeta_K(s - 1)/zeta_K(s), mpmath."""
    s = mp.mpc(s)
    zK = lambda w: mp.zeta(w) * mp.dirichlet(w, [0, 1, 0, -1])
    return mp.pi / (s - 1) * zK(s - 1) / zK(s)


def ms(model, s, T=1.0, N=200):
    """Maass-Selberg expression MS_T(s) off the unitary axis (sigma != 1)."""
    s = np.asarray(s, dtype=complex)
    p = phi(model, s, N)
    sg, t = s.real, s.imag
    return ((T ** (2 * sg - 2) - np.abs(p) ** 2 * T ** (2 - 2 * sg)) / (2 * sg - 2)
            - np.imag(p * T ** (-2j * t)) / t)


def winding(model, t, h=1e-5, N=200):
    """w(t) = -Re phi'/phi(1 + it) = 2 Re Lambda'/Lambda(1 + it) (central difference of log Lambda in sigma)."""
    t = np.asarray(t, dtype=float)
    d = log_Lambda(model, 1 + h + 1j * t, N) - log_Lambda(model, 1 - h + 1j * t, N)
    return np.real(d) / h                              # 2 Re Lambda'/Lambda = d/dsigma (2 log|Lambda|)


def ms_line(model, t, T=1.0, N=200):
    t = np.asarray(t, dtype=float)
    p = phi(model, 1 + 1j * t, N)
    return 2 * math.log(T) + winding(model, t, N=N) - np.imag(p * T ** (-2j * t)) / t


def winding_zero_sum(zeros, t):
    """Hadamard form of w(t): sum over zeros rho (both signs of gamma, all of them) of 2(1 - beta)/((1-beta)^2+(t-gamma)^2)."""
    t = np.asarray(t, dtype=float)[..., None]
    z = np.asarray(zeros, dtype=complex)
    return np.sum(2 * (1 - z.real) / ((1 - z.real) ** 2 + (t - z.imag) ** 2), axis=-1)


def grid_min(model, sigmas, t, Ts=(1.0, 1.25, 2.0, 4.0), N=200):
    """min of MS_T over a (sigma, t) grid; returns (min, sigma, t, T)."""
    best = (np.inf, None, None, None)
    S = np.asarray(sigmas)[:, None] + 1j * np.asarray(t)[None, :]
    for T in Ts:
        v = ms(model, S, T, N)
        i = np.unravel_index(np.nanargmin(v), v.shape)
        if v[i] < best[0]:
            best = (float(v[i]), float(S[i].real), float(S[i].imag), T)
    return best


def line_min(model, t, Ts=(1.0, 1.25, 2.0, 4.0), N=200):
    best = (np.inf, None, None)
    for T in Ts:
        v = ms_line(model, t, T, N)
        i = int(np.nanargmin(v))
        if v[i] < best[0]:
            best = (float(v[i]), float(t[i]), T)
    return best


def dh_zero(guess, dps=25):
    """Refine a zero of the Davenport-Heilbronn function with mpmath."""
    with mp.workdps(dps):
        k = (mp.sqrt(10 - 2 * mp.sqrt(5)) - 2) / (mp.sqrt(5) - 1)
        f = lambda w: mp.dirichlet(w, [0, 1, k, -k, -1])
        r = mp.findroot(f, mp.mpc(complex(guess)))
        return complex(r), float(abs(f(r)))


def chi4_zeros(n=6):
    """First n ordinates of zeros of L(s, chi_-4) on the line (mpmath Hardy-type sign scan + findroot)."""
    with mp.workdps(20):
        L = lambda w: mp.dirichlet(w, [0, 1, 0, -1])
        Z = lambda t: L(mp.mpf(1) / 2 + 1j * t) * mp.exp(1j * (t / 2 * mp.log(4 / mp.pi) + mp.im(mp.loggamma((1.5 + 1j * t) / 2))))
        out, t, prev = [], mp.mpf("0.5"), None
        while len(out) < n:
            v = mp.re(Z(t))
            if prev is not None and prev * v < 0:
                out.append(float(mp.findroot(lambda x: mp.re(Z(x)), (t - 0.1, t), solver="anderson")))
            prev, t = v, t + 0.1
        return out
