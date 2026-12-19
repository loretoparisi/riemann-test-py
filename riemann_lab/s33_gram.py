"""S3.3, sub-problem 2: Gram / Hankel positivity criteria (numerical evidence, not proof).

chi = chi_{-4} (GRH-true as far as computed) against the planted off-line zero model D(w) = L(w, chi)(1 - 2^(beta0 - w))
of `converse` (real zero beta0 = 0.8 and its log 2-periodic copies; alpha* = (1 + beta0)/2 = 0.9).

Candidates.

(A) Exponential convexity of the counterterm (the candidate that separates).
    N(alpha) = int_0^oo |f|^2 x^(1-2alpha) dx = int_R e^(-2 alpha u) w(u) du, w(u) = |f(e^u)|^2 e^(2u) >= 0, is a
    two-sided Laplace transform of a positive density. Hence for any nodes a_j where it is finite the Pick matrix
    P_jk = N((a_j + a_k)/2) is positive semidefinite (sum_jk xi_j xi_k N((a_j+a_k)/2) = int |sum_j xi_j x^(-a_j)|^2
    |f|^2 x dx). On equally spaced nodes P is the Hankel matrix of s_l = N(a_0 + l h/2) = int t^l dnu, t = e^(-h u) > 0:
    a Stieltjes moment sequence. The counterterm C(alpha) = (1/2pi) int |H(1-alpha+iy)|^2 dy, H(s) = Gamma(s)(1/L(1-2s)
    - 1/L(1)), is finite at every alpha whose line avoids the poles of H. Under GRH C = N on (3/4, 1)
    (Lean: normF_eq_counterterm), so every Pick matrix of C on (3/4, 1) is PSD. An off-line zero at beta puts poles of H
    on Re s = (1-beta)/2: C(alpha) ~ sum |R|^2 / (2|alpha - alpha*|) on BOTH sides of alpha* = (1+beta)/2 (on the left
    side C is the norm of f minus the residue terms, again a Laplace transform), so C cannot be log-convex across
    alpha*: a 2 x 2 Pick determinant C(a)C(b) - C((a+b)/2)^2 turns negative for a < alpha* < b near-symmetric.

(B) Moment Hankel matrices at a single alpha (mu_k = int |f|^2 x^(1-2alpha) (log x)^k dx = (-1/2)^k N^(k)(alpha)), the
    Gram matrix of the tower shifts G_jk = sum_(m<N) c_(m+j) conj c_(m+k), and the Gram matrix of the level truncations
    <P_j f, P_k f> = S_min(j,k): all Gram matrices, PSD for both models by construction. They see the off-line zero only
    through a growth rate (the trace, i.e. the tower norm itself). Not criteria beyond the norm.

(C) Fallback: LP (HiGHS simplex) feasibility of a positive measure on a u-grid with the sampled Laplace values C(a_l):
    the closest positive-measure fit has zero residual for chi4 and a residual of O(1) for straddling planted samples.
"""
from __future__ import annotations

import math
import time

import mpmath as mp
import numpy as np
from scipy.special import loggamma

from . import converse as cv, hecke, hlr, majorana_counterterm as mc

BETA0 = cv.BETA0
ALPHA_STAR = (1 + BETA0) / 2
LOG2 = math.log(2.0)

# ------------------------------------------------------------------ vectorised L(w, chi_-4) (Euler-Maclaurin)
_B2K = [mp.bernoulli(2 * k) / mp.factorial(2 * k) for k in range(1, 15)]
_B2K = np.array([float(b) for b in _B2K])


def hurwitz(w: np.ndarray, a: float, N: int = 200, nb: int = 12) -> np.ndarray:
    """zeta(w, a) by Euler-Maclaurin with N direct terms and nb Bernoulli corrections (vectorised over complex w;
    accurate to ~1e-15 relative for |Im w| <= 100)."""
    w = np.asarray(w, dtype=complex)
    n = np.arange(N, dtype=float) + a
    lw = -w[..., None] * np.log(n)
    tot = np.exp(lw).sum(axis=-1)
    A = N + a
    lA = math.log(A)
    tot = tot + np.exp((1 - w) * lA) / (w - 1) + 0.5 * np.exp(-w * lA)
    poch = w.copy()                                      # (w)_(2k-1)
    for k in range(1, nb + 1):
        tot = tot + _B2K[k - 1] * poch * np.exp((-w - 2 * k + 1) * lA)
        poch = poch * (w + 2 * k - 1) * (w + 2 * k)
    return tot


def L4(w: np.ndarray) -> np.ndarray:
    """L(w, chi_-4) = 4^-w (zeta(w, 1/4) - zeta(w, 3/4))."""
    w = np.asarray(w, dtype=complex)
    return np.exp(-w * math.log(4)) * (hurwitz(w, 0.25) - hurwitz(w, 0.75))


class Model:
    """H(s) = Gamma(s)(1/D(1-2s) - 1/D(1)) for D = L(chi_-4) (planted=False) or L (1 - 2^(beta0 - w)) (planted=True).
    `peaks(alpha)`: (ordinates y >= 0, distance) of the poles of H nearest to the line Re s = 1 - alpha."""

    def __init__(self, planted: bool, beta0: float = BETA0, gammas=None):
        self.planted = planted
        self.beta0 = beta0
        chi = cv.chi4()
        self.inv1 = float(mp.re(cv.inv_D(chi, mp.mpf(beta0), mp.mpf(1)))) if planted else float(mp.re(hlr.inv_L1(chi)))
        self.gammas = np.asarray(gammas if gammas is not None else [], dtype=float)
        self.name = f"planted beta0={beta0}" if planted else "chi4 (true)"

    def D(self, w):
        v = L4(w)
        if self.planted:
            v = v * (1 - np.exp((self.beta0 - w) * LOG2))
        return v

    def H(self, s):
        s = np.asarray(s, dtype=complex)
        return np.exp(loggamma(s)) * (1 / self.D(1 - 2 * s) - self.inv1)

    def peaks(self, alpha: float, Y: float):
        out = []
        if len(self.gammas):
            out += [(g / 2, abs(alpha - 0.75)) for g in self.gammas if g / 2 < Y]
        if self.planted:
            d = abs(alpha - (1 + self.beta0) / 2)
            k = 0
            while math.pi * k / LOG2 < Y:
                out.append((math.pi * k / LOG2, d))
                k += 1
        return out


def _panels(alpha: float, model: Model, Y: float, width: float):
    pts = set(np.arange(0.0, Y + 1e-12, width).round(12).tolist())
    for y0, d in model.peaks(alpha, Y):
        d = max(d, 1e-6)
        r = d / 4
        while r < 2 * width:
            for y in (y0 - r, y0 + r):
                if 0 < y < Y:
                    pts.add(y)
            r *= 2
        pts.add(y0)
    return np.array(sorted(pts))


_GL = {n: np.polynomial.legendre.leggauss(n) for n in (8, 12, 16, 24, 32)}


def counterterm(model: Model, alpha: float, Y: float = 40.0, width: float = 0.5, n_gl: int = 16) -> float:
    """C(alpha) = (1/2pi) int_R |H(1-alpha+iy)|^2 dy = (1/pi) int_0^Y (|H(conj s)| = |H(s)|, real coefficients),
    composite Gauss-Legendre, panels graded geometrically towards the pole ordinates."""
    e = _panels(alpha, model, Y, width)
    a, b = e[:-1], e[1:]
    xg, wg = _GL[n_gl]
    y = ((b - a)[:, None] / 2) * xg[None, :] + ((b + a)[:, None] / 2)
    g = np.abs(model.H((1 - alpha) + 1j * y)) ** 2
    return float(np.sum((b - a) / 2 * (g @ wg)) / math.pi)


# ------------------------------------------------------------------ Pick / Hankel matrices of C
def pick(Cf, nodes) -> np.ndarray:
    nodes = np.asarray(nodes, dtype=float)
    M = (nodes[:, None] + nodes[None, :]) / 2
    vals = {}
    out = np.empty_like(M)
    for i in range(len(nodes)):
        for j in range(len(nodes)):
            key = round(M[i, j], 12)
            if key not in vals:
                vals[key] = Cf(key)
            out[i, j] = vals[key]
    return out


def scaled_eigs(P: np.ndarray) -> np.ndarray:
    """Eigenvalues of D^(-1/2) P D^(-1/2), D = diag P (a 'correlation' scaling: PSD-ness unchanged, conditioning better)."""
    d = 1 / np.sqrt(np.diag(P))
    return np.linalg.eigvalsh(P * d[:, None] * d[None, :])


def pair_defect(Cf, a: float, b: float) -> float:
    """1 - C((a+b)/2)^2/(C(a)C(b)): >= 0 for every log-convex C (exponential convexity, 2 nodes)."""
    return 1 - Cf((a + b) / 2) ** 2 / (Cf(a) * Cf(b))


# ------------------------------------------------------------------ fallback: LP for a positive measure
def lp_fit(Cf, nodes, u_grid=None):
    """min sum_l |sum_i nu_i e^(-2 a_l u_i) - C(a_l)| / C(a_l) over nu >= 0 on a u-grid (HiGHS simplex): the closest
    positive measure to the sampled two-sided Laplace values. Returns (relative L1 residual, max relative error)."""
    from scipy.optimize import linprog
    nodes = np.asarray(nodes, float)
    u = np.concatenate([np.linspace(-15, 60, 301), np.geomspace(61, 5000, 200)]) if u_grid is None else u_grid
    c = np.array([Cf(a) for a in nodes])
    lA = -2 * nodes[:, None] * u[None, :] - np.log(c)[:, None]
    A = np.exp(lA - lA.max(axis=0)[None, :])          # columns rescaled (nu_i absorbs the scale)
    L, n = A.shape
    # variables: nu (n), r+ (L), r- (L);  A nu - r+ + r- = 1
    cost = np.concatenate([np.zeros(n), np.ones(2 * L)])
    Aeq = np.hstack([A, -np.eye(L), np.eye(L)])
    res = linprog(cost, A_eq=Aeq, b_eq=np.ones(L), bounds=[(0, None)] * (n + 2 * L), method="highs-ds")
    nu = res.x[:n]
    err = np.abs(A @ nu - 1)
    return float(res.fun), float(err.max())


# ------------------------------------------------------------------ tower Gram matrices
def tower(planted: bool, alpha: float, nmax: int, K: int = 2 ** 15) -> np.ndarray:
    chi = cv.chi4()
    c = cv.tower_coeffs(chi, alpha, nmax, K) if planted else mc.tower_coeffs_f(chi, alpha, nmax, K)
    return c.real


def shift_gram(c: np.ndarray, n: int, N: int) -> np.ndarray:
    """G_jk = sum_(m<N) c_(m+j) c_(m+k), j, k < n: the Gram matrix of the shifted tower sequences."""
    V = np.array([c[j:j + N] for j in range(n)])
    return V @ V.T


def window_hankel(c: np.ndarray, M: int, n: int) -> np.ndarray:
    """B_jk = (-1)^(M+j+k) c_(M+j+k): the Hankel window of the de-alternated tower coefficients."""
    idx = M + np.arange(n)[:, None] + np.arange(n)[None, :]
    return ((-1.0) ** idx) * c[idx]


def residue_sum_true(T: float = 30.0, beta0=None) -> float:
    """sum over zeros rho = 1/2 + i gamma, |gamma| < T, of |R_rho|^2/2, R_rho = Gamma((1-rho)/2)/(2 L'(rho)):
    the predicted limit of (alpha - 3/4) C(alpha) as alpha -> 3/4+."""
    chi = cv.chi4()
    g = hecke.line_zeros(chi, T)
    L = hlr.L_of(chi)
    tot = 0.0
    with mp.workdps(20):
        for gm in g:
            rho = mp.mpc(0.5, gm)
            R = mp.gamma((1 - rho) / 2) / (2 * mp.diff(L, rho))
            if beta0 is not None:
                R = R / (1 - mp.mpf(2) ** (mp.mpf(beta0) - rho))
            tot += 2 * float(abs(R) ** 2) / 2          # rho and its conjugate
    return tot, g


# ------------------------------------------------------------------ report
def _fmt(v):
    return " ".join(f"{x:+.3e}" for x in v)


def run(quick: bool = False) -> str:
    t0 = time.time()
    out = ["== riemann-lab S3.3 sub-problem 2: Gram / Hankel positivity (numerical evidence, not proof) ==",
           f"   chi = chi_-4 vs planted D = L (1 - 2^(beta0 - w)), beta0 = {BETA0}, alpha* = {ALPHA_STAR}", ""]
    Ksum, gam = residue_sum_true(30.0)
    T = Model(False, gammas=gam)
    Pm = Model(True, gammas=gam)
    CT = lambda a: counterterm(T, a)
    CP = lambda a: counterterm(Pm, a)

    # ---- 0. validation
    out.append("[0] counterterm quadrature (numpy Euler-Maclaurin L, graded Gauss-Legendre)")
    w = np.array([0.6 + 3j, 0.8 - 40j, 0.55 + 80j])
    Lm = np.array([complex(hlr.L_of(cv.chi4())(mp.mpc(x))) for x in w])
    out.append(f"    |L4_numpy / L_mpmath - 1| max over 3 points (|Im w| <= 80): {np.max(np.abs(L4(w) / Lm - 1)):.1e}")
    for a, ref in ((0.8, 0.110460611273), (0.9, 0.089046392708)):
        c16, c32 = CT(a), counterterm(T, a, n_gl=32, width=0.25)
        out.append(f"    true    C({a}) = {c16:.12f} (ref majorana_ct 3.3 {ref}); n_gl 16 vs 32: {abs(c16 / c32 - 1):.1e}")
    c16, c32 = CP(0.95), counterterm(Pm, 0.95, n_gl=32, width=0.25)
    out.append(f"    planted C(0.95) = {c16:.6f} (x side: N_(1e8) of M_D - C0 e^-x + tail c^2 X^-0.1/0.1 = 829.96364, converse.MD; converse's 1794.006 is the norm of M_D itself, C = 0); n_gl 16 vs 32: {abs(c16 / c32 - 1):.1e}")
    out.append("")

    # ---- 1. singular behaviour: interior pole (planted) and the boundary alpha -> 3/4
    out.append("[1] where C blows up: |alpha - alpha_sing| C(alpha) -> sum |R|^2 / 2")
    c0 = cv.lead_coeff(cv.chi4(), BETA0)
    pred = sum(abs(cv.planted_coeff(cv.chi4(), BETA0, k)[1]) ** 2 for k in range(-6, 7)) / 2
    for side, sgn in (("left ", -1), ("right", +1)):
        vals = [abs(e) * CP(ALPHA_STAR + sgn * e) for e in (1e-2, 1e-3, 1e-4)]
        out.append(f"    planted, alpha* {side}: eps = 1e-2, 1e-3, 1e-4: |eps| C = " + ", ".join(f"{v:.5f}" for v in vals)
                   + f"  (sum_k |c_k|^2/2 = {pred:.5f}, c_0^2/2 = {c0 ** 2 / 2:.5f})")
    Kp = residue_sum_true(30.0, BETA0)[0]
    for name, Cf, K in (("true   ", CT, Ksum), ("planted", CP, Kp)):
        es = (1e-3, 1e-4, 1e-5)
        vals = [e * Cf(0.75 + e) for e in es]
        ext = float(np.polyfit(es, vals, 2)[-1])          # eps C = K + A eps + B eps^2
        out.append(f"    {name}, alpha -> 3/4+: eps = 1e-3, 1e-4, 1e-5: eps C = " + ", ".join(f"{v:.4e}" for v in vals)
                   + f"; quadratic extrapolation to 0: {ext:.4e} (sum_rho |R_rho|^2/2, |gamma| < 30: {K:.4e}, ratio {ext / K:.5f})")
    out.append("    (planted: R_rho / (1 - 2^(beta0 - rho)); the boundary blow-up at 3/4 is present in BOTH models: not a criterion)")
    out.append("")

    # ---- 2. two-node log-convexity defect
    out.append("[2] two-node exponential convexity: defect(a, b) = 1 - C((a+b)/2)^2 / (C(a) C(b)) >= 0 iff log-midpoint-convex")
    grid = np.round(np.arange(0.77, 0.991, 0.02 if quick else 0.01), 4)
    for name, Cf in (("true   ", CT), ("planted", CP)):
        cache = {}
        Cc = lambda a, Cf=Cf, cache=cache: cache.setdefault(round(a, 6), Cf(a))
        D = []
        for i, a in enumerate(grid):
            for b in grid[i + 1:]:
                if abs((a + b) / 2 - ALPHA_STAR) < 1e-9 or abs(a - ALPHA_STAR) < 1e-9 or abs(b - ALPHA_STAR) < 1e-9:
                    continue
                D.append((a, b, pair_defect(Cc, a, b)))
        dv = np.array([d for _, _, d in D])
        neg = [(a, b) for a, b, d in D if d < 0]
        strad = [(a, b) for a, b, _ in D if a < ALPHA_STAR < b]
        same = [d for a, b, d in D if not (a < ALPHA_STAR < b)]
        out.append(f"    {name}: {len(D)} pairs on [0.77, 0.99]; min defect {dv.min():+.3e}; negative: {len(neg)}"
                   f" (straddling alpha*: {len(strad)}); min over same-side pairs {min(same):+.3e}")
        if neg:
            a, b = neg[0]
            out.append(f"             e.g. a = {a}, b = {b}: C(a) = {Cc(a):.4g}, C(b) = {Cc(b):.4g}, C(mid) = {Cc((a + b) / 2):.4g}")
    out.append("")

    # ---- 3. n-node Pick / Stieltjes Hankel, lambda_min of the scaled matrix
    out.append("[3] n-node Pick matrices P_jk = C((a_j+a_k)/2), equally spaced nodes (Hankel of a Stieltjes sequence);"
               " lambda_min of diag-scaled P (and of the shifted Hankel, nodes + h/2)")
    for lo, hi, tag in ((0.77, 0.98, "straddles alpha*"), (0.91, 0.99, "right of alpha*"), (0.77, 0.89, "left of alpha*"),
                        (0.835, 0.865, "local at 0.85 ~ moment Hankel"), (0.935, 0.965, "local at 0.95 ~ moment Hankel")):
        for name, Cf in (("true   ", CT), ("planted", CP)):
            row = []
            for n in (2, 3, 4, 5):
                nodes = np.linspace(lo, hi, n)
                h = nodes[1] - nodes[0]
                e1 = scaled_eigs(pick(Cf, nodes))[0]
                sh = nodes + h / 2
                e2 = scaled_eigs(pick(Cf, sh))[0] if sh[-1] < 1 else float("nan")
                mark = "*" if sh[0] < ALPHA_STAR < sh[-1] and not lo < ALPHA_STAR < hi else ""
                row.append(f"n={n}: {e1:+.2e}/{e2:+.2e}{mark}")
            out.append(f"    [{lo}, {hi}] ({tag}) {name}: " + "; ".join(row))
    out.append("    (* = the shifted nodes straddle alpha*; nan = shifted nodes leave (3/4, 1). Local rows: equally spaced nodes"
               " h -> 0 give the confluent Hankel of derivatives, i.e. the log-moment Hankel (mu_(j+k)) at one alpha)")
    # local convergence of the smallest eigenvalue in the quadrature
    nodes = np.linspace(0.77, 0.98, 4)
    e_a = scaled_eigs(pick(CT, nodes))[0]
    e_b = scaled_eigs(pick(lambda a: counterterm(T, a, n_gl=32, width=0.25), nodes))[0]
    out.append(f"    quadrature stability, true, n = 4 on [0.77, 0.98]: lambda_min {e_a:.6e} vs {e_b:.6e} (n_gl 16 vs 32)")
    out.append("")

    # ---- 4. LP fallback
    out.append("[4] fallback: LP (HiGHS dual simplex) closest positive measure nu on a u = log x grid [-15, 5000] with"
               " int e^(-2 a_l u) dnu = C(a_l)")
    for lo, hi in ((0.77, 0.98), (0.91, 0.99)):
        nodes = np.linspace(lo, hi, 8)
        for name, Cf in (("true   ", CT), ("planted", CP)):
            r1, rmax = lp_fit(Cf, nodes)
            out.append(f"    nodes {lo}..{hi} (8) {name}: L1 relative residual {r1:.2e}, max {rmax:.2e}")
    out.append("")

    # ---- 5. tower Gram matrices (candidate ii) and the level truncations (iii)
    out.append("[5] tower Gram matrices G_jk(N) = sum_(m<N) c_(m+j) c_(m+k) (n = 8) and Hankel windows of (-1)^m c_m")
    Ns = (64, 256, 1024, 4096)
    for a in ((0.8, 0.95) if quick else (0.8, 0.85, 0.95)):
        for name, pl in (("true   ", False), ("planted", True)):
            c = tower(pl, a, 4096 + 64)
            lmin, lmax = [], []
            for N in Ns:
                ev = np.linalg.eigvalsh(shift_gram(c, 8, N))
                lmin.append(ev[0])
                lmax.append(ev[-1])
            slope = math.log(abs((lmax[3] - lmax[2]) / (lmax[2] - lmax[1]))) / math.log(4)
            neg = [int(np.sum(np.linalg.eigvalsh(window_hankel(c, M, 6)) < 0)) for M in (0, 256, 2048)]
            out.append(f"    alpha {a} {name}: lambda_min at N = {Ns}: {_fmt(lmin)}; lambda_max {_fmt(lmax)}"
                       f" (log_4 dyadic increment ratio {slope:+.3f}); window Hankel #neg eig at M = 0, 256, 2048: {neg}")
        out.append(f"        (prediction for that ratio, planted: 1 + beta0 - 2 alpha = {1 + BETA0 - 2 * a:+.2f}; true: 3/2 - 2 alpha = {1.5 - 2 * a:+.2f}, oscillating)")
    c = tower(True, 0.85, 64)
    S = np.cumsum(c ** 2)
    Gmin = S[np.minimum.outer(np.arange(16), np.arange(16))]
    out.append(f"    level-truncation Gram <P_j f, P_k f> = S_min(j,k) (16 x 16, planted 0.85): det / prod c_m^2 - 1 ="
               f" {np.linalg.det(Gmin) / np.prod(c[:16] ** 2) - 1:.1e}, lambda_min {np.linalg.eigvalsh(Gmin)[0]:.3e} > 0")
    out.append("")

    out.append("[verdict]")
    out.append("    PSD for both models (not criteria): moment Hankels at a single alpha, tower shift Grams, the level-truncation")
    out.append("    Gram S_min(j,k), Pick matrices of C on nodes on one side of alpha*. They see the zero only as the growth of")
    out.append("    the trace (= the tower norm) and are discharged as criteria.")
    out.append("    Separates: exponential convexity of the counterterm across (3/4, 1). True chi4: every Pick matrix PSD")
    out.append("    (two-node defects >= 0 on the whole grid). Planted: C ~ sum|c_k|^2 / (2|alpha - alpha*|) from both sides,")
    out.append("    two-node defects < 0 for straddling pairs, Pick lambda_min < 0, LP finds no positive measure.")
    out.append("    Precision: double-precision C (n_gl 16 vs 32 agree to ~1e-14); the n = 5 local (h = 0.0075) Pick matrices")
    out.append("    sit at that floor (|lambda_min| ~ 1e-14), so n <= 4 is the converged range for local Hankels.")
    out.append("    Honest limit: a PSD Pick matrix at finitely many nodes never proves GRH; one negative determinant (with")
    out.append("    certified C values) refutes it. The criterion is the counterterm Laplace structure, i.e. a finite-node")
    out.append("    certificate that C has an interior singularity, equivalent in content to the Lean GRH <=> counterterm.")
    out.append(f"\ndone in {time.time() - t0:.1f}s")
    return "\n".join(out)


if __name__ == "__main__":
    print(run())
