"""Step 5 (classical): positivity polynomials and the de la Vallee Poussin width constant (numerics, numpy only).

Honest label: classical and elementary; it does not advance RH/GRH. Companion of
`lean/RiemannLab/PositivityWidth.lean`:

* max_{t > 0} (B/(t+1) - A/t) = (sqrt(B) - sqrt(A))^2, attained at t = sqrt(A)/(sqrt(B) - sqrt(A));
* if B/(delta+eta) <= A/delta + C for all delta > 0, then eta >= kappa = (sqrt(B) - sqrt(A))^2 / C;
* 3 + 4 cos(t) + cos(2t) = 2 (1 + cos t)^2 (a0 = 3, a1 = 4);
* P2(t) = (1 + cos t)(1/2 + cos t)^2 = 5/4 + 2 cos t + cos 2t + 1/4 cos 3t (a0 = 5/4, a1 = 2).
"""

from __future__ import annotations

import numpy as np

COEFFS_341 = (3.0, 4.0, 1.0)
COEFFS_P2 = (5.0 / 4.0, 2.0, 1.0, 1.0 / 4.0)


def cos_poly(coeffs, theta):
    theta = np.asarray(theta, dtype=float)
    return sum(c * np.cos(k * theta) for k, c in enumerate(coeffs))


def p341_factored(theta):
    return 2.0 * (1.0 + np.cos(theta)) ** 2


def p2_factored(theta):
    c = np.cos(theta)
    return (1.0 + c) * (0.5 + c) ** 2


def width_gain(A, B, t):
    """B/(t+1) - A/t."""
    t = np.asarray(t, dtype=float)
    return B / (t + 1.0) - A / t


def argmax_t(A, B):
    return np.sqrt(A) / (np.sqrt(B) - np.sqrt(A))


def width_sq(A, B):
    return (np.sqrt(B) - np.sqrt(A)) ** 2


def kappa(A, B, C=1.0):
    """Width constant kappa = (sqrt(B) - sqrt(A))^2 / C."""
    return width_sq(A, B) / C


def summary(C=1.0):
    return {
        "kappa_341": kappa(COEFFS_341[0], COEFFS_341[1], C),
        "kappa_P2": kappa(COEFFS_P2[0], COEFFS_P2[1], C),
    }


if __name__ == "__main__":
    print(summary())
