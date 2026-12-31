"""Step 5 numerics: Omega_+ for psi (and the split / non-split chi_{-4} sums) and truncated
Pick positivity of the chi_{-4} counterterm.

Honesty label: everything in this module is numerical evidence or a sanity check of a
mechanism, NOT proof. The proofs are the Lean theorems: the Omega_+ statement (via Landau's
theorem with the first zero 1/2 + i 14.1347... of zeta) and the truncated Pick inequality
(given the box certificate for the edge terms). Nothing here is imported by Lean.

Part 1 (Omega_+ evidence). Lean statement being formalised: for every beta < 1/2 and every C,

    psi(n) > n + C n^beta   for infinitely many n,

and the same for the split sum sum_{k <= n} Lambda(k) (1 + chi_{-4}(k)) and the non-split sum
sum_{k <= n} Lambda(k) (1 - chi_{-4}(k)). Input zeros: zeta(1/2 + i gamma) = 0 for
gamma = 14.134725..., while L(1/2 + i gamma, chi_{-4}) != 0 there (so the zero of zeta is not
cancelled in psi +- psi_chi). Objects:

* ``omega_sums(N)``: {"psi", "split", "nonsplit"} partial sums for 0 <= n <= N (numpy sieve).
* ``sup_ratio(N, beta, which)``: max_{1 <= n <= N} (S(n) - n)/n^beta.
* ``first_witness(S, C, beta)``: smallest n >= 1 with S(n) > n + C n^beta (or None).
* ``L_chi4(s)``: L(s, chi_{-4}) = 4^{-s} (zeta(s, 1/4) - zeta(s, 3/4)) (Hurwitz zeta).

Part 2 (truncated Pick positivity, target (3)). Definitions:

    phi(s) = 1/L(1 - 2s, chi_{-4}),   C_chi = phi(0) = 1/L(1, chi_{-4}) = 4/pi,
    H(s)   = Gamma(s) (phi(s) - C_chi)            (removable singularity at s = 0),
    C_Y(alpha) = (1/2 pi) int_{-Y}^{Y} |H(1 - alpha + i y)|^2 dy,
    P_jk   = C_Y((a_j + a_k)/2)   for nodes a_j in (3/4, 1).

Mechanism (contour shift): with G_jk = (1/2 pi) int_{-Y}^{Y} H(1-a_j+iy) conj H(1-a_k+iy) dy
(a Gram matrix, hence PSD), F(s) = H(s) H(2 - a_j - a_k - s) is analytic on the strip
0 < Re s < 1/4 if L(w, chi_{-4}) has no zeros on 1/2 < Re w < 1 there, and shifting the
segment from Re s = 1 - a_j to Re s = 1 - (a_j + a_k)/2 leaves only two horizontal edges at
|Im s| = Y of length |a_j - a_k|/2. Hence |P_jk - G_jk| <= (1/2 pi) |a_j - a_k| max_edge |H|^2
and lambda_min(P) >= -edge_bound with

    edge_bound = (1/pi) Gamma(1 - a_max)^2 (M + 4/pi)^2 e^{-pi Y} sum_{j,k} |a_j - a_k|,

where M bounds |1/L(1 - 2s)| on the edges (here M is SAMPLED numerically: evidence only;
|Gamma(s + iY)|^2 <= Gamma(s)^2 e^{-pi Y} is used in the heuristic form of the box certificate).

Planted control: phi_pl(s) = 1/(L(w) B(w)), w = 1 - 2s, with the Blaschke-type ratio
B(w) = (w - w0)(w - conj w0)/((w - (1 - conj w0))(w - (1 - w0))) (B -> 1 at infinity),
w0 = 0.9 + 5i. phi_pl has poles at Re s = (1 - 0.9)/2 = 0.05, i.e. on the line alpha* =
(1 + beta0)/2 = 0.95, and H_pl(s) = Gamma(s) (phi_pl(s) - phi_pl(0)) (constant chosen so that
H_pl stays regular at s = 0). Then C_Y blows up like 1/|alpha - 0.95| and P becomes indefinite.

Measured on 2026-12-31 (venv python, numpy sieve, double-precision Hurwitz zeta for the Pick
grid, mpmath dps = 20 cross-check; ``report()`` reproduces these):

    sup_{n <= N} (S(n) - n)/n^0.3,  N = 10^3 .. 10^7
    psi       1.698   2.988   6.403   8.768  13.711
    split     4.218   7.034  12.816  24.949  25.194
    nonsplit  3.897   6.569  11.484  20.390  28.866
    smallest n with S(n) > n + C n^0.3, C = 1, 2, 5:
    psi 113, 1621, 24113;  split 41, 113, 2861;  nonsplit 23, 83, 1579
    gamma_1 = 14.1347251417347, |L(1/2 + i gamma_1, chi_{-4})| = 2.2285140349

    Pick, Y = 20, nodes 3/4 + e^{-4}, 3/4 + e^{-2.5}, 0.88, 0.93, 0.968, 0.99:
    chi_{-4}: lambda_min = 2.1263e-10, lambda_max = 0.55004, M (sampled) = 2.344,
              edge_bound = 6.65e-23, quadrature error |P - G| ~ 2e-15
    planted : lambda_min = -0.18497, lambda_max = 0.48145 (indefinite, Gram G still PSD)
"""

from __future__ import annotations

import math

import mpmath
import numpy as np

from riemann_lab.step5_mellin import von_mangoldt_sieve

CHI4 = np.array([0, 1, 0, -1], dtype=np.int64)
C_CHI = 4.0 / math.pi  # 1/L(1, chi_{-4}) = 4/pi

# Ordinates of the first zeros of L(1/2 + i t, chi_{-4}) (mpmath findroot, 2026-12-31). Used only
# as quadrature breakpoints (the integrand of C_Y peaks at y = t/2 as alpha -> 3/4+).
L_CHI4_ZEROS = (
    6.020948904697597, 10.243770304166555, 12.988098012312422, 16.342607104587223,
    18.291993196123535, 21.45061134398346, 23.27837652045953, 25.72875642508873,
    28.359634343025327, 29.656384014593154, 32.59218652711716, 34.19995750921315,
    36.14288045830314, 38.51192314171869, 40.322674066690546,
)

PLANTED_W0 = complex(0.9, 5.0)
ALPHA_STAR_PLANTED = (1 + PLANTED_W0.real) / 2  # 0.95


# ---------------------------------------------------------------------------------------------
# Part 1: Omega_+ evidence


def omega_sums(N: int, lam: np.ndarray | None = None) -> dict[str, np.ndarray]:
    """{"psi", "split", "nonsplit"}[n] for 0 <= n <= N:
    sum_{k<=n} Lambda(k), sum Lambda(k)(1 + chi_{-4}(k)), sum Lambda(k)(1 - chi_{-4}(k))."""
    if lam is None:
        lam = von_mangoldt_sieve(N)
    lam = lam[: N + 1]
    chi = CHI4[np.arange(N + 1) % 4]
    return {
        "psi": np.cumsum(lam),
        "split": np.cumsum(lam * (1 + chi)),
        "nonsplit": np.cumsum(lam * (1 - chi)),
    }


def sup_ratio(N: int, beta: float, which: str = "psi", S: np.ndarray | None = None) -> float:
    """max_{1 <= n <= N} (S(n) - n)/n^beta. Numerical evidence only (finite range)."""
    if S is None:
        S = omega_sums(N)[which]
    n = np.arange(1, N + 1, dtype=np.float64)
    return float(np.max((S[1 : N + 1] - n) / n**beta))


def argsup_ratio(N: int, beta: float, S: np.ndarray) -> int:
    """argmax_{1 <= n <= N} (S(n) - n)/n^beta."""
    n = np.arange(1, N + 1, dtype=np.float64)
    return int(np.argmax((S[1 : N + 1] - n) / n**beta)) + 1


def first_witness(S: np.ndarray, C: float, beta: float) -> int | None:
    """Smallest n >= 1 (within the array) with S(n) > n + C n^beta, or None."""
    n = np.arange(1, len(S), dtype=np.float64)
    hit = np.nonzero(S[1:] > n + C * n**beta)[0]
    return int(hit[0]) + 1 if len(hit) else None


def witnesses(S: np.ndarray, C: float, beta: float) -> np.ndarray:
    """All n >= 1 (within the array) with S(n) > n + C n^beta."""
    n = np.arange(1, len(S), dtype=np.float64)
    return np.nonzero(S[1:] > n + C * n**beta)[0] + 1


def L_chi4(s):
    """L(s, chi_{-4}) = 4^{-s} (zeta(s, 1/4) - zeta(s, 3/4)) at the current mpmath precision."""
    s = mpmath.mpmathify(s)
    return mpmath.power(4, -s) * (mpmath.zeta(s, mpmath.mpf(1) / 4) - mpmath.zeta(s, mpmath.mpf(3) / 4))


def L_chi4_fp(w: complex) -> complex:
    """Double-precision L(w, chi_{-4}) via mpmath.fp Hurwitz zeta (fast, ~1e-14 relative)."""
    fp = mpmath.fp
    return complex(fp.power(4, -w) * (fp.zeta(w, 0.25) - fp.zeta(w, 0.75)))


def zeta_first_zero(dps: int = 20):
    with mpmath.workdps(dps):
        return mpmath.im(mpmath.zetazero(1))


# ---------------------------------------------------------------------------------------------
# Part 2: truncated Pick matrices of the counterterm


def blaschke_planted(w: complex, w0: complex = PLANTED_W0) -> complex:
    """B(w) = (w - w0)(w - conj w0)/((w - (1 - conj w0))(w - (1 - w0))); B -> 1 at infinity."""
    w0c = w0.conjugate()
    return (w - w0) * (w - w0c) / ((w - (1 - w0c)) * (w - (1 - w0)))


def phi_fp(s: complex, planted: bool = False) -> complex:
    w = 1 - 2 * s
    v = 1.0 / L_chi4_fp(w)
    if planted:
        v /= blaschke_planted(w)
    return v


def phi0(planted: bool = False) -> float:
    """phi(0): 4/pi (unplanted) or 4/(pi B(1)) (planted)."""
    if not planted:
        return C_CHI
    return float((C_CHI / blaschke_planted(1.0 + 0j)).real)


def H_fp(s: complex, planted: bool = False) -> complex:
    """Gamma(s) (phi(s) - phi(0)), double precision (s != 0)."""
    return complex(mpmath.fp.gamma(s)) * (phi_fp(s, planted) - phi0(planted))


def H_mp(s, planted: bool = False):
    """Gamma(s) (phi(s) - phi(0)) at the current mpmath precision (s != 0)."""
    s = mpmath.mpmathify(s)
    w = 1 - 2 * s
    v = 1 / L_chi4(w)
    c = 4 / mpmath.pi
    if planted:
        w0 = mpmath.mpc(PLANTED_W0.real, PLANTED_W0.imag)

        def B(z):
            return (z - w0) * (z - mpmath.conj(w0)) / ((z - (1 - mpmath.conj(w0))) * (z - (1 - w0)))

        v = v / B(w)
        c = c / B(mpmath.mpf(1))
    return mpmath.gamma(s) * (v - c)


def singular_ys(Y: float, planted: bool = False, y_cut: float = 13.0) -> list[float]:
    """y-locations where |H(1 - alpha + i y)| can peak (y >= 0): t/2 for the L-zeros t (peaks as
    alpha -> 3/4+), and Im of the planted pole. Only y < y_cut is graded: beyond it the Gamma
    factor e^{-pi y} < 1e-17 makes the peaks negligible at the node distances used here."""
    ys = [t / 2 for t in L_CHI4_ZEROS if t / 2 < min(Y, y_cut)]
    if planted:
        ys.append(abs(PLANTED_W0.imag) / 2)
    return sorted(ys)


def y_grid(Y: float, singular=(), h0: float = 0.5, levels: int = 9, order: int = 10):
    """Composite Gauss-Legendre nodes/weights on [0, Y]: unit pieces plus geometric grading
    y_s +- h0 2^{-k} (k = 0..levels) around each singular y_s (resolves peaks of width >= ~h0
    2^{-levels})."""
    br = set(float(k) for k in range(int(math.floor(Y)) + 1)) | {float(Y)}
    for ys in singular:
        for k in range(levels + 1):
            for sgn in (-1, 1):
                b = ys + sgn * h0 * 2.0**-k
                if 0 < b < Y:
                    br.add(b)
        br.add(ys)
    br = np.array(sorted(br))
    x, w = np.polynomial.legendre.leggauss(order)
    a, b = br[:-1], br[1:]
    nodes = (0.5 * (b - a)[:, None] * x[None, :] + 0.5 * (a + b)[:, None]).ravel()
    weights = (0.5 * (b - a)[:, None] * w[None, :]).ravel()
    return nodes, weights


class PickBuilder:
    """Evaluates H on lines Re s = 1 - alpha over a fixed y-grid and caches the samples.

    By the reality of chi_{-4}, H(sigma - i y) = conj H(sigma + i y), so integrals over [-Y, Y]
    are twice the real part of integrals over [0, Y].
    """

    def __init__(self, Y: float = 20.0, planted: bool = False, levels: int = 10, order: int = 14):
        self.Y = Y
        self.planted = planted
        self.y, self.wts = y_grid(Y, singular_ys(Y, planted), levels=levels, order=order)
        self._cache: dict[float, np.ndarray] = {}

    def samples(self, alpha: float) -> np.ndarray:
        key = round(float(alpha), 15)
        if key not in self._cache:
            sig = 1.0 - key
            self._cache[key] = np.array([H_fp(complex(sig, yy), self.planted) for yy in self.y])
        return self._cache[key]

    def C(self, alpha: float) -> float:
        """C_Y(alpha) = (1/2 pi) int_{-Y}^{Y} |H(1 - alpha + i y)|^2 dy."""
        f = self.samples(alpha)
        return float(2 * np.sum(self.wts * np.abs(f) ** 2) / (2 * math.pi))

    def pick(self, nodes) -> np.ndarray:
        """P_jk = C_Y((a_j + a_k)/2)."""
        a = np.asarray(nodes, dtype=float)
        n = len(a)
        P = np.empty((n, n))
        for j in range(n):
            for k in range(j, n):
                P[j, k] = P[k, j] = self.C(0.5 * (a[j] + a[k]))
        return P

    def gram(self, nodes) -> np.ndarray:
        """G_jk = (1/2 pi) int_{-Y}^{Y} H(1-a_j+iy) conj H(1-a_k+iy) dy (PSD by construction)."""
        F = np.array([self.samples(a) for a in nodes])
        G = (F * self.wts[None, :]) @ F.conj().T
        return 2 * G.real / (2 * math.pi)


def counterterm_Y_mp(alpha: float, Y: float = 20.0, planted: bool = False, dps: int = 20):
    """C_Y(alpha) with mpmath at ``dps`` digits: mp.quad (tanh-sinh) over unit pieces of [0, Y]
    plus breakpoints at the singular ys; doubled by the reality symmetry."""
    with mpmath.workdps(dps):
        sig = 1 - mpmath.mpf(alpha)
        br = sorted(set([mpmath.mpf(k) for k in range(int(Y) + 1)] + [mpmath.mpf(Y)]
                        + [mpmath.mpf(v) for v in singular_ys(Y, planted)]))
        f = lambda y: abs(H_mp(mpmath.mpc(sig, y), planted)) ** 2  # noqa: E731
        val = mpmath.quad(f, br, maxdegree=6)
        return 2 * val / (2 * mpmath.pi)


def alpha_nodes_log(us) -> np.ndarray:
    """alpha = 3/4 + e^{-u}: nodes accumulating at the left edge 3/4."""
    return 0.75 + np.exp(-np.asarray(us, dtype=float))


def edge_M(nodes, Y: float, planted: bool = False, n_sigma: int = 7, n_y: int = 5) -> float:
    """Sampled max of |phi(sigma +- i y)| for sigma in [1 - a_max, 1 - a_min], y in [Y, Y + 1].
    EVIDENCE ONLY (sampled, not a certified bound)."""
    a = np.asarray(nodes, dtype=float)
    m = 0.0
    for sig in np.linspace(1 - a.max(), 1 - a.min(), n_sigma):
        for yy in np.linspace(Y, Y + 1, n_y):
            for sgn in (1, -1):
                m = max(m, abs(phi_fp(complex(sig, sgn * yy), planted)))
    return m


def edge_bound(nodes, Y: float, M: float) -> float:
    """(1/pi) Gamma(1 - a_max)^2 (M + 4/pi)^2 e^{-pi Y} sum_{j,k} |a_j - a_k|."""
    a = np.asarray(nodes, dtype=float)
    s = float(np.sum(np.abs(a[:, None] - a[None, :])))
    return math.gamma(1 - a.max()) ** 2 * (M + C_CHI) ** 2 * math.exp(-math.pi * Y) * s / math.pi


def edge_direct(nodes, Y: float, planted: bool = False, n_sigma: int = 9) -> float:
    """Sampled (1/2 pi) max_edge |H|^2 * sum_{j,k} |a_j - a_k|: the direct (sharper) edge size."""
    a = np.asarray(nodes, dtype=float)
    m = max(abs(H_fp(complex(sig, Y), planted)) for sig in np.linspace(1 - a.max(), 1 - a.min(), n_sigma))
    return m**2 * float(np.sum(np.abs(a[:, None] - a[None, :]))) / (2 * math.pi)


# Default node set: two nodes near 3/4 on the u-grid, nodes on both sides of 0.95, one near 1.
# No midpoint equals 0.95 exactly (the planted line), the closest is 0.949.
DEFAULT_NODES = np.concatenate([alpha_nodes_log([4.0, 2.5]), [0.88, 0.93, 0.968, 0.99]])


def eig_summary(P: np.ndarray) -> tuple[float, float]:
    """(lambda_min, lambda_max) of the symmetric matrix P."""
    ev = np.linalg.eigvalsh(P)
    return float(ev[0]), float(ev[-1])


def report(N: int = 10**7, Y: float = 20.0) -> None:  # pragma: no cover - manual report
    lam = von_mangoldt_sieve(N)
    sums = omega_sums(N, lam)
    Ns = [10**k for k in range(3, int(round(math.log10(N))) + 1)]
    for which, S in sums.items():
        row = [sup_ratio(M, 0.3, which, S) for M in Ns]
        print(which, "sup (S-n)/n^0.3:", " ".join(f"{v:.3f}" for v in row))
        print("   witnesses C=1,2,5:", [first_witness(S, C, 0.3) for C in (1, 2, 5)])
    print("gamma_1 =", zeta_first_zero(), " |L(1/2+i gamma_1)| =",
          abs(L_chi4(mpmath.mpc(0.5, zeta_first_zero()))))
    for planted in (False, True):
        pb = PickBuilder(Y, planted)
        P = pb.pick(DEFAULT_NODES)
        lo, hi = eig_summary(P)
        M = edge_M(DEFAULT_NODES, Y, planted)
        print("planted" if planted else "chi_-4", "nodes", np.round(DEFAULT_NODES, 4),
              f"lmin={lo:.4e} lmax={hi:.4e} ratio={lo / hi:.3e} M={M:.3f}"
              f" edge={edge_bound(DEFAULT_NODES, Y, M):.3e}")


if __name__ == "__main__":  # pragma: no cover
    report()
