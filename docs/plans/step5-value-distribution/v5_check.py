"""V5 light numerics: Littlewood's lemma vs the Bohr-Jessen mean of log|L| (uncertified floats).

For f = L(s, chi_-4) and for the O-FE control
    G(s) = L(s, chi_-4) (1 + p^{b0 - s}) (1 + p^{1 - b0 - s}),   p = 5, b0 = 0.7,
compute M_f(sigma, T) = (1/T) int_0^T log|f(sigma + i t)| dt and check Littlewood's identity
    int_0^T log|f(sigma+it)| dt - int_0^T log|f(s1+it)| dt + int_sigma^s1 arg f(u+iT) du
        = 2 pi sum_{beta > sigma, 0 < gamma <= T} (beta - sigma)
(arg f(u) = 0 on the real axis since f(u) > 0 there).  G's planted zeros are
b0 + i pi (2k+1)/log p (and their FE partners on Re s = 1 - b0 < sigma, which do not count).

Functions are deterministic and small; `quick_check()` is cheap enough for a pytest.
"""
from __future__ import annotations

import math
import sys

import numpy as np
import flint

CHI = flint.dirichlet_char(4, 3)
P, B0 = 5, 0.7
S1 = 3.0


def log_L(sigma: float, t: float) -> complex:
    """Principal log of L(sigma+it, chi_-4) (float, uncertified)."""
    v = complex(flint.acb(sigma, t).dirichlet_l(CHI))
    return complex(math.log(abs(v)), math.atan2(v.imag, v.real))


def log_factor(sigma: float, t: float, p: int = P, b0: float = B0) -> complex:
    """log of (1 + p^{b0-s})(1 + p^{1-b0-s}) (principal logs of each factor)."""
    s = complex(sigma, t)
    a = 1 + p ** (b0 - s)
    b = 1 + p ** (1 - b0 - s)
    return complex(np.log(a) + np.log(b))


def logabs(f: str, sigma: float, t: float) -> float:
    v = log_L(sigma, t).real
    if f == "G":
        v += log_factor(sigma, t).real
    return v


_GL_X, _GL_W = np.polynomial.legendre.leggauss(16)


def vertical_integral(f: str, sigma: float, T: float, panel: float = 0.5) -> float:
    """int_0^T log|f(sigma+it)| dt by composite 16-point Gauss-Legendre."""
    n = max(1, int(math.ceil(T / panel)))
    h = T / n
    tot = 0.0
    for k in range(n):
        a = k * h
        for x, w in zip(_GL_X, _GL_W):
            tot += w * (h / 2) * logabs(f, sigma, a + (x + 1) * h / 2)
    return tot


def horizontal_arg_integral(f: str, sigma: float, T: float, du: float = 0.002) -> float:
    """int_sigma^S1 arg f(u+iT) du, arg continuous from u = S1 (where |arg| < pi/2)."""
    us = np.arange(S1, sigma - 1e-12, -du)
    if us[-1] > sigma + 1e-12:
        us = np.append(us, sigma)
    vals = []
    for u in us:
        z = log_L(u, T)
        if f == "G":
            z += log_factor(u, T)
        vals.append(z.imag)
    args = np.unwrap(np.array(vals))
    # trapezoid in decreasing u; integral from sigma to S1 is minus the signed sum
    return float(-np.trapezoid(args, us))


def planted_sum(f: str, sigma: float, T: float, p: int = P, b0: float = B0) -> float:
    """Predicted sum_{beta>sigma, 0<gamma<=T} (beta - sigma): GRH-verified L has none here;
    G adds b0 + i pi(2k+1)/log p when sigma < b0 (and 1-b0 < sigma)."""
    if f == "L" or sigma >= b0:
        return 0.0
    K = int(math.floor((T * math.log(p) / math.pi - 1) / 2)) + 1  # k = 0..K-1
    K = max(K, 0)
    return K * (b0 - sigma)


def littlewood(f: str, sigma: float, T: float) -> dict:
    V = vertical_integral(f, sigma, T)
    V1 = vertical_integral(f, S1, T, panel=1.0)
    H = horizontal_arg_integral(f, sigma, T)
    inferred = (V - V1 + H) / (2 * math.pi)
    return dict(f=f, sigma=sigma, T=T, mean=V / T, V=V, V1=V1, H=H,
                inferred=inferred, predicted=planted_sum(f, sigma, T),
                bj_mean_pred=(math.log(P) * (B0 - sigma) if (f == "G" and sigma < B0) else 0.0))


def quick_check() -> list[dict]:
    """Cheap run (T = 40) for pytest: inferred sum should match the planted sum."""
    return [littlewood(f, s, 40.0) for f in ("L", "G") for s in (0.6, 0.75)]


def main(Ts=(100.0, 300.0, 500.0), sigmas=(0.6, 0.65, 0.75)):
    print("f sigma T | mean(1/T int log|f|) | BJ-mean pred | V1/T | H | inferred Sum(b-s) | planted Sum(b-s)")
    for f in ("L", "G"):
        for s in sigmas:
            for T in Ts:
                r = littlewood(f, s, T)
                print(f"{f} {s:.2f} {T:5.0f} | {r['mean']:+.5f} | {r['bj_mean_pred']:+.5f} | "
                      f"{r['V1']/T:+.2e} | {r['H']:+.4f} | {r['inferred']:+.5f} | {r['predicted']:+.5f}",
                      flush=True)


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "quick":
        for r in quick_check():
            print(r)
    else:
        main()
