"""S3.3b, Stream B steps 3-4: ridge-regularised Gram systems, accelerated solvers, log-barrier continuation.

Numerical evidence only; nothing here bears on GRH beyond checking finite-dimensional linear algebra and the
already-known boundary pole of the counterterm.

Step 3 (Pillar 3 of docs/plans/s33b-laguerre-diffusion-semigroup-bridge.md).
    Nyman-Beurling G_N (Vasyunin closed form, float64 here, checked against nyman_beurling.gram_entry in mpmath and
    against nyman_beurling.distances), b_k = (log k + 1 - gamma)/k, ||chi||^2 = 1.

    Ridge: J_N(lam) = min_w ||chi - E_N w||^2 + lam ||w||^2 = 1 - b^T (G + lam)^-1 b,  w_lam = (G + lam)^-1 b.
    In the eigenbasis G = sum mu_i q_i q_i^T, beta_i = q_i . b:
        J = 1 - sum beta_i^2/(mu_i+lam),     J' = sum beta_i^2/(mu_i+lam)^2 = ||w_lam||^2,
        R = ||chi - E w||^2 = J - lam ||w||^2 = 1 - sum beta_i^2 (mu_i + 2 lam)/(mu_i+lam)^2,
        R' = 2 lam sum beta_i^2/(mu_i+lam)^3 = 2 lam w^T (G+lam)^-1 w.
    Differences are evaluated in cancellation-free form, J(l2) - J(l1) = (l2 - l1) sum beta^2/((mu+l1)(mu+l2)).
    Monotone in N: Cholesky G + lam = L L^T, y = L^-1 b gives J_n(lam) = 1 - sum_{i<n} y_i^2 for every n <= N.

    Solvers on (G + lam) w = b to relative error 1e-8 (oracle: Cholesky solution): GD, Jacobi-GD, CG, Jacobi-PCG,
    Chebyshev (exact spectral bounds), Anderson(m=6) on the Jacobi-Richardson map. Work = matrix-vector products.

Step 4 (Pillar 4). h(u) = C(3/4 + e^-u), C = s33_gram.counterterm for chi_-4 (true L). B = sum_rho |R_rho|^2/2
    (s33_gram.residue_sum_true). Checks: e^-u h(u) -> B, the ratio |h''|/|h'| on u in [log 4, 14], and the cost of an
    alpha-scan on a uniform alpha grid vs a uniform u (geometric alpha) grid at equal interpolation accuracy.
"""
from __future__ import annotations

import math
import time

import mpmath as mp
import numpy as np
from scipy.interpolate import CubicSpline

from . import nyman_beurling as nb, s33_gram as S

EULER = 0.5772156649015329
TOL = 1e-8


# ------------------------------------------------------------------ Nyman-Beurling Gram matrix (float64)
def nb_gram(N: int) -> np.ndarray:
    """G_hk = A(h', k')/gcd(h, k) by Vasyunin's formula, vectorised V sums in float64."""
    cot = {k: 1 / np.tan(np.pi * np.arange(1, k) / k) for k in range(2, N + 1)}

    def V(h, k):
        if k == 1:
            return 0.0
        m = np.arange(1, k)
        return float(((m * h) % k) @ cot[k]) / k

    c = (math.log(2 * math.pi) - EULER) / 2
    G = np.empty((N, N))
    for h in range(1, N + 1):
        for k in range(h, N + 1):
            d = math.gcd(h, k)
            hh, kk = h // d, k // d
            A = (c * (1 / hh + 1 / kk) + (kk - hh) / (2 * hh * kk) * math.log(hh / kk)
                 - math.pi / (2 * hh * kk) * (V(hh, kk) + V(kk, hh)))
            G[h - 1, k - 1] = G[k - 1, h - 1] = A / d
    return G


def nb_rhs(N: int) -> np.ndarray:
    k = np.arange(1, N + 1)
    return (np.log(k) + 1 - EULER) / k


# ------------------------------------------------------------------ ridge path (Theorem 3.1)
class Ridge:
    def __init__(self, G: np.ndarray, b: np.ndarray, chi2: float = 1.0):
        self.G, self.b, self.chi2 = G, b, chi2
        self.mu, Q = np.linalg.eigh(G)
        self.beta2 = (Q.T @ b) ** 2

    def J(self, lam):
        return self.chi2 - np.sum(self.beta2 / (self.mu + lam))

    def w2(self, lam):                          # ||w_lam||^2 = J'(lam)
        return np.sum(self.beta2 / (self.mu + lam) ** 2)

    def R(self, lam):
        return self.chi2 - np.sum(self.beta2 * (self.mu + 2 * lam) / (self.mu + lam) ** 2)

    def dR(self, lam):
        return 2 * lam * np.sum(self.beta2 / (self.mu + lam) ** 3)

    def dJ_diff(self, l1, l2):                  # J(l2) - J(l1), cancellation free
        return (l2 - l1) * np.sum(self.beta2 / ((self.mu + l1) * (self.mu + l2)))

    def dR_diff(self, l1, l2):                  # R(l2) - R(l1) = sum beta^2 (l2-l1)(l1 l2 + ... ) exact rational form
        m = self.mu
        # R = chi2 - sum beta^2 (m + 2l)/(m+l)^2 ; f(l) = (m+2l)/(m+l)^2, f(l1) - f(l2) = (l2-l1)(l1 m + l2 m + 2 l1 l2)/((m+l1)^2 (m+l2)^2)
        return (l2 - l1) * np.sum(self.beta2 * (m * (l1 + l2) + 2 * l1 * l2) / ((m + l1) ** 2 * (m + l2) ** 2))

    def d2(self):
        return self.chi2 - np.sum(self.beta2 / self.mu)

    def gap_bound(self):                        # J(lam) - d^2 <= lam b^T G^-2 b
        return np.sum(self.beta2 / self.mu ** 2)


def J_all_n(G: np.ndarray, b: np.ndarray, lam: float) -> np.ndarray:
    """J_n(lam) for n = 1..N from one Cholesky of G + lam I (leading principal blocks = nested spans)."""
    L = np.linalg.cholesky(G + lam * np.eye(len(b)))
    from scipy.linalg import solve_triangular
    y = solve_triangular(L, b, lower=True)
    return 1 - np.cumsum(y ** 2), y


def ridge_mp(N: int, lam, dps: int = 50):
    """J_N(lam) and R_N(lam) in mpmath (Gram entries by nyman_beurling.gram_entry)."""
    with mp.workdps(dps):
        cot = nb._cot_tables(N)
        G = mp.matrix(N, N)
        for h in range(1, N + 1):
            for k in range(h, N + 1):
                G[h - 1, k - 1] = G[k - 1, h - 1] = nb.gram_entry(h, k, cot)
        b = mp.matrix([(mp.log(k) + 1 - mp.euler) / k for k in range(1, N + 1)])
        out = []
        for l in lam:
            A = G + mp.mpf(l) * mp.eye(N)
            w = mp.lu_solve(A, b)
            J = 1 - (b.T * w)[0]
            R = J - mp.mpf(l) * (w.T * w)[0]
            out.append((float(J), float(R)))
        return out, np.array([[float(G[i, j]) for j in range(N)] for i in range(N)])


# ------------------------------------------------------------------ iterative solvers (work = matvecs)
def _done(w, ws, nws):
    return np.linalg.norm(w - ws) / nws < TOL


def gd(A, b, ws, P=None, cap=50000):
    d = np.ones(len(b)) if P is None else P
    s = 1 / np.sqrt(d)
    ev = np.linalg.eigvalsh(A * s[:, None] * s[None, :])
    eta = 2 / (ev[0] + ev[-1])
    rho = (ev[-1] - ev[0]) / (ev[-1] + ev[0])
    w = np.zeros_like(b)
    nws = np.linalg.norm(ws)
    for k in range(1, cap + 1):
        w = w + eta * (b - A @ w) / d
        if _done(w, ws, nws):
            return k, rho
    return None, rho                            # cap reached


def predicted_iters(rho):
    return math.ceil(math.log(TOL) / math.log(rho)) if rho < 1 else math.inf


def cg(A, b, ws, P=None, cap=100000, x0=None, nws=None):
    dinv = np.ones(len(b)) if P is None else 1 / P
    x = np.zeros_like(b) if x0 is None else x0.copy()
    r = b - A @ x
    mv = 0 if x0 is None else 1
    z = dinv * r
    p = z.copy()
    rz = r @ z
    nws = np.linalg.norm(ws) if nws is None else nws
    if _done(x, ws, nws):
        return mv, x
    for k in range(1, cap + 1):
        Ap = A @ p
        mv += 1
        a = rz / (p @ Ap)
        x = x + a * p
        r = r - a * Ap
        if _done(x, ws, nws):
            return mv, x
        z = dinv * r
        rz2 = r @ z
        p = z + (rz2 / rz) * p
        rz = rz2
    return None, x


def chebyshev(A, b, ws, lo, hi, cap=100000):
    """Chebyshev iteration (Saad, Iterative Methods, Alg. 12.1) with spectral interval [lo, hi]."""
    theta, delta = (hi + lo) / 2, (hi - lo) / 2
    sigma = theta / delta
    x = np.zeros_like(b)
    r = b - A @ x
    rho = 1 / sigma
    d = r / theta
    nws = np.linalg.norm(ws)
    for k in range(1, cap + 1):
        x = x + d
        r = r - A @ d
        if _done(x, ws, nws):
            return k
        rho1 = 1 / (2 * sigma - rho)
        d = rho1 * rho * d + 2 * rho1 / delta * r
        rho = rho1
    return None


def anderson(A, b, ws, P=None, m: int = 6, cap=100000, x0=None):
    """Anderson(m) (type II, Walker-Ni, no damping) on T(w) = w + eta P^-1 (b - A w), eta optimal for P^-1 A."""
    d = np.ones(len(b)) if P is None else P
    s = 1 / np.sqrt(d)
    ev = np.linalg.eigvalsh(A * s[:, None] * s[None, :])
    eta = 2 / (ev[0] + ev[-1])
    x = np.zeros_like(b) if x0 is None else x0.copy()
    nws = np.linalg.norm(ws)
    f = eta * (b - A @ x) / d
    dX, dF = [], []
    for k in range(1, cap + 1):
        if dF:
            Fm, Xm = np.array(dF).T, np.array(dX).T
            g = np.linalg.lstsq(Fm, f, rcond=None)[0]
            xn = x + f - (Xm + Fm) @ g
        else:
            xn = x + f
        fn = eta * (b - A @ xn) / d
        dX.append(xn - x)
        dF.append(fn - f)
        if len(dF) > m:
            dX.pop(0)
            dF.pop(0)
        x, f = xn, fn
        if _done(x, ws, nws):
            return k
    return None


def bench(G, b, lam, gd_cap=50000):
    A = G + lam * np.eye(len(b))
    ws = np.linalg.solve(A, b)
    D = np.diag(A).copy()
    ev = np.linalg.eigvalsh(A)
    s = 1 / np.sqrt(D)
    evj = np.linalg.eigvalsh(A * s[:, None] * s[None, :])
    out = {"kappa": ev[-1] / ev[0], "kappa_jac": evj[-1] / evj[0]}
    t = time.perf_counter()
    k, rho = gd(A, b, ws, cap=gd_cap)
    out["GD"] = (k, predicted_iters(rho), time.perf_counter() - t)
    t = time.perf_counter()
    k, rho = gd(A, b, ws, P=D, cap=gd_cap)
    out["JacGD"] = (k, predicted_iters(rho), time.perf_counter() - t)
    t = time.perf_counter()
    out["CG"] = (cg(A, b, ws)[0], None, time.perf_counter() - t)
    t = time.perf_counter()
    out["PCG"] = (cg(A, b, ws, P=D)[0], None, time.perf_counter() - t)
    t = time.perf_counter()
    out["Cheb"] = (chebyshev(A, b, ws, ev[0], ev[-1]), None, time.perf_counter() - t)
    t = time.perf_counter()
    out["And6"] = (anderson(A, b, ws), None, time.perf_counter() - t)
    t = time.perf_counter()
    out["JacAnd6"] = (anderson(A, b, ws, P=D), None, time.perf_counter() - t)
    t = time.perf_counter()
    for _ in range(20):
        np.linalg.solve(A, b)
    out["direct_s"] = (time.perf_counter() - t) / 20
    return out


def lam_path(G, b, lams, warm: bool, solver: str = "CG"):
    """Total matvecs to solve (G + lam) w = b along a decreasing geometric lam grid, cold or warm started."""
    tot, x = 0, None
    for lam in lams:
        A = G + lam * np.eye(len(b))
        ws = np.linalg.solve(A, b)
        x0 = x if warm else None
        if solver == "CG":
            mv, x = cg(A, b, ws, x0=x0)
        else:
            mv, x = cg(A, b, ws, P=np.diag(A).copy(), x0=x0)
        tot += mv
    return tot


# ------------------------------------------------------------------ splittings (monDEQ / Douglas-Rachford check)
def splitting_check(A):
    D = np.diag(np.diag(A))
    T = np.triu(np.tril(A, 1), -1)
    s = 1 / np.sqrt(np.diag(A))
    smax = np.linalg.eigvalsh(A * s[:, None] * s[None, :])[0]   # A - s D >= 0 iff s <= lambda_min(D^-1/2 A D^-1/2)
    return {"lmin_offdiag": np.linalg.eigvalsh(A - D)[0], "lmin_offtri": np.linalg.eigvalsh(A - T)[0],
            "trace_offdiag": float(np.trace(A - D)), "lmin_tri": np.linalg.eigvalsh(T)[0], "s_max": smax}


# ------------------------------------------------------------------ step 4: log-barrier coordinate
def chi4_model():
    B, g = S.residue_sum_true(30.0)
    return S.Model(False, gammas=g), B


def h_of_u(M, u):
    return S.counterterm(M, 0.75 + math.exp(-u))


def h_derivs(M, u, du=0.05):
    """h, h', h'' by 5-point central differences in u (O(du^4))."""
    v = [h_of_u(M, u + j * du) for j in (-2, -1, 0, 1, 2)]
    h1 = (v[0] - 8 * v[1] + 8 * v[3] - v[4]) / (12 * du)
    h2 = (-v[0] + 16 * v[1] - 30 * v[2] + 16 * v[3] - v[4]) / (12 * du ** 2)
    return v[2], h1, h2


def scan_error(xs_nodes, vals, xs_test, ref, transform):
    sp = CubicSpline(xs_nodes, vals)
    approx = transform(xs_test, sp(xs_test))
    return float(np.max(np.abs(approx / ref - 1)))


# ------------------------------------------------------------------ report
def run(quick: bool = False) -> str:
    t0 = time.time()
    out = ["== riemann-lab S3.3b Stream B steps 3-4: ridge Gram solvers and log-barrier continuation"
           " (numerical evidence, not proof) ==", ""]
    Ns = (25, 50, 100) if quick else (25, 50, 100, 200)

    # ---- 3.0 Gram validation
    out.append("[3.0] Nyman-Beurling Gram matrix: float64 Vasyunin vs mpmath")
    G25 = nb_gram(25)
    with mp.workdps(40):
        cot = nb._cot_tables(25)
        Gm = np.array([[float(nb.gram_entry(h, k, cot)) for k in range(1, 26)] for h in range(1, 26)])
    out.append(f"    N=25: max |G_float64 - G_mp| = {np.abs(G25 - Gm).max():.1e}")
    Gs = {N: nb_gram(N) for N in Ns}
    bs = {N: nb_rhs(N) for N in Ns}
    for N in Ns:
        d2mp = nb.distances(N, 40)[-1] if (N <= 100 or not quick) else float("nan")
        Rd = Ridge(Gs[N], bs[N])
        ev = Rd.mu
        out.append(f"    N={N:3d}: lambda_min {ev[0]:.4e}, lambda_max {ev[-1]:.4f}, kappa {ev[-1] / ev[0]:.4e}"
                   f" (kappa/N^2 = {ev[-1] / ev[0] / N ** 2:.2f}); d_N^2 float64 {Rd.d2():.12f}, mpmath(40) {d2mp:.12f}")
    out.append("")

    # ---- 3.1 ridge theorem
    out.append("[3.1] Theorem 3.1 on G_N (lam on a geometric grid 1e-1 .. 1e-12, 111 points)")
    lams = np.geomspace(1e-1, 1e-12, 111)
    for N in Ns:
        Rd = Ridge(Gs[N], bs[N])
        dJ = [Rd.dJ_diff(l2, l1) for l1, l2 in zip(lams[:-1], lams[1:])]      # J(l1) - J(l2) with l1 > l2
        dR = [Rd.dR_diff(l2, l1) for l1, l2 in zip(lams[:-1], lams[1:])]
        fd = []
        for l in (1e-2, 1e-4, 1e-6):
            h = l * 1e-3
            fdJ = Rd.dJ_diff(l - h, l + h) / (2 * h)
            fdR = Rd.dR_diff(l - h, l + h) / (2 * h)
            fd.append(max(abs(fdJ / Rd.w2(l) - 1), abs(fdR / Rd.dR(l) - 1)))
        gap = max((Rd.J(l) - Rd.d2()) / (l * Rd.gap_bound()) for l in lams[-30:])
        lam_min_check = min(Rd.J(l) - Rd.R(l) for l in lams)
        out.append(f"    N={N:3d}: min J(l_i)-J(l_i+1) {min(dJ):.3e} > 0, min R(l_i)-R(l_i+1) {min(dR):.3e} > 0;"
                   f" FD check of J'=||w||^2, R'=2 lam w^T(G+lam)^-1 w: max rel {max(fd):.1e};"
                   f" J(1e-1) {Rd.J(1e-1):.6f} -> J(1e-12) {Rd.J(1e-12):.12f}, R(1e-1) {Rd.R(1e-1):.6f},"
                   f" d_N^2 {Rd.d2():.12f}; max (J-d^2)/(lam b^T G^-2 b) over lam<=1e-9: {gap:.6f} (<= 1),"
                   f" b^T G^-2 b = {Rd.gap_bound():.4e}; min (J-R) = lam||w||^2 >= {lam_min_check:.1e}")
    mpv, _ = ridge_mp(25, (1e-1, 1e-10), dps=50)
    Rd = Ridge(Gs[25], bs[25])
    out.append(f"    mpmath(50 dps) N=25: J(1e-1) = {mpv[0][0]:.12f} (float64 {Rd.J(1e-1):.12f}), R(1e-1) = {mpv[0][1]:.12f};"
               f" J(1e-10) = {mpv[1][0]:.12f}, R(1e-10) = {mpv[1][1]:.12f}  (plan: 0.179475, 0.086035, 0.015520009835,"
               f" 0.015520009301)")
    Nmax = Ns[-1]
    rows = []
    for lam in (1e-2, 1e-6, 1e-10):
        Jn, y = J_all_n(Gs[Nmax], bs[Nmax], lam)
        rows.append(f"lam={lam:.0e}: J_n for n=25,50,100,{Nmax} = " + ", ".join(f"{Jn[n - 1]:.8f}" for n in (25, 50, 100, Nmax))
                    + f", max_n (J_n+1 - J_n) = {np.max(np.diff(Jn)):.2e} (= -min y_i^2 <= 0)")
    out.append("    J_n(lam) monotone in n (Cholesky y = L^-1 b, J_n = 1 - sum_{i<n} y_i^2):")
    out += ["        " + r for r in rows]
    out.append("")

    # ---- 3.2 solvers
    out.append("[3.2] solvers on (G_N + lam I) w = b to ||w - w*||/||w*|| < 1e-8; matvecs (GD: '>cap' with the"
               " contraction-factor prediction ceil(log 1e-8 / log rho))")
    out.append("      N    lam   kappa    kappa_Jac |      GD (pred) |   JacGD (pred) |  CG | PCG | Cheb | And6 | JacAnd6 | direct ms")
    lam_list = (1e-2, 1e-4, 1e-6) if quick else (1e-2, 1e-4, 1e-6, 1e-8)
    table = {}
    for N in Ns:
        for lam in lam_list:
            r = bench(Gs[N], bs[N], lam, gd_cap=20000 if quick else 50000)
            table[(N, lam)] = r
            f = lambda key: (f"{r[key][0]:6d}" if r[key][0] else "  >cap") + f" ({r[key][1]:7d})"
            g = lambda key: f"{r[key][0]}" if r[key][0] else ">cap"
            out.append(f"    {N:4d} {lam:6.0e} {r['kappa']:8.2e} {r['kappa_jac']:8.2e} | {f('GD')} | {f('JacGD')} |"
                       f" {g('CG'):>3} | {g('PCG'):>3} | {g('Cheb'):>4} | {g('And6'):>4} | {g('JacAnd6'):>7} | {1e3 * r['direct_s']:.3f}")
    r = table[(25, 1e-4)]
    out.append(f"    plan check N=25, lam=1e-4: kappa {r['kappa']:.3e} (plan 2.23e3), kappa_Jac {r['kappa_jac']:.3e} (plan 7.92e2);"
               f" Cheb {r['Cheb'][0]} (plan 442), Jacobi+Anderson(6) {r['JacAnd6'][0]} (plan 108), CG {r['CG'][0]}, PCG {r['PCG'][0]};"
               f" GD needs {r['GD'][0] or '>cap'} (pred {r['GD'][1]}), JacGD {r['JacGD'][0] or '>cap'} (pred {r['JacGD'][1]})")
    # contraction factor of Jacobi-Richardson vs observed
    A = Gs[25] + 1e-4 * np.eye(25)
    D = np.diag(A).copy()
    s = 1 / np.sqrt(D)
    ev = np.linalg.eigvalsh(A * s[:, None] * s[None, :])
    eta = 2 / (ev[0] + ev[-1])
    Tm = np.eye(25) - eta * (A * s[:, None] * s[None, :])
    rhoP = np.linalg.norm(Tm, 2)
    out.append(f"    ContractingWith check (N=25, lam=1e-4, P = diag A): ||I - eta P^-1/2 A P^-1/2||_2 = {rhoP:.8f},"
               f" (kappa-1)/(kappa+1) = {(ev[-1] / ev[0] - 1) / (ev[-1] / ev[0] + 1):.8f}")
    # lam-continuation, warm vs cold
    lamsP = np.geomspace(1e-1, 1e-8, 22)
    for N in (Ns[1], Ns[-1]):
        c, w = lam_path(Gs[N], bs[N], lamsP, False), lam_path(Gs[N], bs[N], lamsP, True)
        cp, wp = lam_path(Gs[N], bs[N], lamsP, False, "PCG"), lam_path(Gs[N], bs[N], lamsP, True, "PCG")
        out.append(f"    lam-continuation N={N}, 22 geometric lam in [1e-8, 1e-1]: CG matvecs cold {c}, warm {w};"
                   f" PCG cold {cp}, warm {wp}")
    out.append("")

    # ---- 3.3 splittings
    out.append("[3.3] monotone splittings A = B1 + B2 (Douglas-Rachford / monDEQ need B1, B2 >= 0)")
    for N in (25, Ns[-1]):
        sc = splitting_check(Gs[N] + 1e-4 * np.eye(N))
        out.append(f"    N={N}, lam=1e-4: lambda_min(A - diag A) {sc['lmin_offdiag']:+.4f} (trace {sc['trace_offdiag']:.1e}: zero"
                   f" trace => indefinite for ANY nonzero symmetric A), lambda_min(A - tri A) {sc['lmin_offtri']:+.4f},"
                   f" lambda_min(tri A) {sc['lmin_tri']:+.4f}; valid shifted split A = (A - sD) + sD for 0 <= s <="
                   f" {sc['s_max']:.4e}")
    out.append("")

    # ---- 3.4 Laguerre side: Pick matrices of C
    out.append("[3.4] Laguerre side: Pick matrices P_jk = C((a_j+a_k)/2) of chi4 (s33_gram), ridge prediction of node n+1")
    M, B = chi4_model()
    Cf = lambda a: S.counterterm(M, a)
    for n in (3, 4):
        nodes = np.linspace(0.77, 0.98, n + 1)
        P = S.pick(Cf, nodes)
        Pn, bv, c = P[:n, :n], P[:n, n], P[n, n]
        Rd = Ridge(Pn, bv, chi2=c)
        schur = np.linalg.det(P) / np.linalg.det(Pn)
        ls = np.geomspace(1e-2, 1e-14, 13)
        mono = min(Rd.dJ_diff(l2, l1) for l1, l2 in zip(ls[:-1], ls[1:]))
        out.append(f"    n={n}: kappa(P_n) {Rd.mu[-1] / Rd.mu[0]:.2e}; J(lam) monotone (min step {mono:.2e});"
                   f" d^2 = C(a_n) - b^T P^-1 b = {Rd.d2():.4e} = Schur complement det P_(n+1)/det P_n {schur:.4e}"
                   f" (> 0 <=> P_(n+1) PD given P_n PD); J(1e-14) - d^2 = {Rd.J(1e-14) - Rd.d2():.1e}")
    out.append("    (n <= 5, kappa up to ~1e7: direct Cholesky; iterative solvers are not meaningful at this size)")
    out.append("")

    # ---- 4. log barrier
    out.append(f"[4.1] h(u) = C(3/4 + e^-u), chi4; B = sum_rho |R_rho|^2/2 (|gamma| < 30) = {B:.6e}")
    us = [1.5, 2.5, 4.0, 6.0, 8.0, 10.0, 12.0, 13.8]
    vals = [(u, math.exp(-u) * h_of_u(M, u)) for u in us]
    out.append("    e^-u h(u) = eps C(3/4+eps): " + ", ".join(f"u={u}: {v:.6e}" for u, v in vals))
    uf = np.array([9.0, 10.0, 11.0, 12.0, 13.0])
    yf = np.array([math.exp(-u) * h_of_u(M, u) for u in uf])
    X = np.vstack([np.ones_like(uf), np.exp(-uf), np.exp(-2 * uf)]).T
    coef = np.linalg.lstsq(X, yf, rcond=None)[0]
    out.append(f"    fit eps C = B' + c0 eps + c1 eps^2 on eps = e^-9..e^-13: B' = {coef[0]:.6e} (B' / B - 1 = {coef[0] / B - 1:+.1e}),"
               f" c0 = C_reg(3/4) = {coef[1]:.6f}, c1 = C_reg'(3/4) = {coef[2]:.5f}")
    out.append("[4.2] (L0, L1) ratio |h''|/|h'| (5-point differences, du = 0.05) and raw-alpha ratio |C''|/|C'|")
    ug = np.arange(1.40, 14.01, 0.2 if quick else 0.1)
    rat, rat_a, sgn = [], [], []
    for u in ug:
        h0, h1, h2 = h_derivs(M, u)
        rat.append(abs(h2) / abs(h1))
        e = math.exp(-u)
        C1 = -h1 / e                                    # dC/dalpha = h'(u) du/dalpha, du/dalpha = -1/eps
        C2 = (h2 + h1) / e ** 2                         # d2C/dalpha2 = (h'' + h') / eps^2
        rat_a.append(abs(C2 / C1))
        sgn.append(h2)
    rat, rat_a, sgn = np.array(rat), np.array(rat_a), np.array(sgn)
    i0 = int(np.argmin(rat))
    zc = ug[np.where(np.diff(np.sign(sgn)) != 0)[0]]
    pred_zero = 0.5 * math.log(-coef[2] / coef[0]) if coef[2] < 0 else float("nan")
    for u in (1.4, 1.9, 2.3, 2.8, 3.5, 4.2, 4.8, 5.5, 6.0, 7.0, 8.0, 10.0, 12.0, 14.0):
        j = int(np.argmin(np.abs(ug - u)))
        out.append(f"      u={ug[j]:5.2f} (alpha={0.75 + math.exp(-ug[j]):.6f}): |h''|/|h'| = {rat[j]:.4f}; |C''|/|C'| = {rat_a[j]:.4g}")
    out.append(f"    over u in [1.4, 14]: max |h''|/|h'| = {rat.max():.4f} at u = {ug[int(np.argmax(rat))]:.2f},"
               f" min {rat.min():.4f} at u = {ug[i0]:.2f}; h'' changes sign at u ~ {zc.tolist()}"
               f" (model B e^u + c1 e^-u = 0: u = {pred_zero:.3f}); h' > 0 throughout: {bool(all(h_derivs(M, u)[1] > 0 for u in ug[::10]))}")
    pre = ug < zc[0] if len(zc) else ug < 4.4
    out.append(f"    before the sign change (h'' < 0, regular part dominates): max |h''|/|h'| = {rat[pre].max():.4f} at"
               f" u = {ug[pre][int(np.argmax(rat[pre]))]:.2f}; after it (pole dominates, h'' > 0): ratio increases to 1")
    u_hi = ug[ug >= 10]
    out.append(f"    ratio for u >= 10: {rat[ug >= 10].min():.5f} .. {rat[ug >= 10].max():.5f} (asymptote L1 = 1,"
               f" model 1 - 2|c1| e^-2u / B: {1 - 2 * abs(coef[2]) * math.exp(-2 * u_hi[0]) / coef[0]:.5f} at u = {u_hi[0]:.1f})")

    # ---- 4.3 scan cost: uniform alpha vs uniform u
    out.append("[4.3] alpha-scan: cubic-spline reconstruction of C on [3/4 + eps_min, 0.99], max rel. error on 120 test points")
    rng = np.random.default_rng(1)
    for eps_min in (1e-3, 1e-5):
        u_lo, u_hi_ = -math.log(0.24), -math.log(eps_min)
        ut = np.sort(rng.uniform(u_lo, u_hi_, 120))
        ref = np.array([h_of_u(M, u) for u in ut])
        at = 0.75 + np.exp(-ut)
        tc = time.perf_counter()
        res_u, res_a = [], []
        for n in (9, 17, 33, 65) if quick else (9, 17, 33, 65, 129):
            un = np.linspace(u_lo, u_hi_, n)
            hv = np.array([h_of_u(M, u) for u in un])
            e1 = scan_error(un, hv * np.exp(-un), ut, ref, lambda x, y: y * np.exp(x))      # spline of eps C in u
            e2 = scan_error(un, np.log(hv), ut, ref, lambda x, y: np.exp(y))               # spline of log h in u
            an = np.linspace(0.75 + eps_min, 0.99, n)
            cv_ = np.array([S.counterterm(M, a) for a in an])
            e3 = scan_error(an, cv_, at, ref, lambda x, y: y)        # spline of C in alpha
            res_u.append((n, e1, e2))
            res_a.append((n, e3))
        dt = time.perf_counter() - tc
        npts = sum(r[0] for r in res_u) * 2
        out.append(f"    eps_min = {eps_min:.0e} (u in [{u_lo:.2f}, {u_hi_:.2f}]), cost/point {dt / npts * 1e3:.0f} ms:")
        for (n, e1, e2), (_, e3) in zip(res_u, res_a):
            out.append(f"      n = {n:4d}: u-grid spline(eps C) {e1:.2e}, u-grid spline(log h) {e2:.2e}, alpha-grid spline(C) {e3:.2e}")
    tcost = []
    for e in (1e-1, 1e-3, 1e-5):
        t = time.perf_counter()
        for _ in range(3):
            S.counterterm(M, 0.75 + e)
        tcost.append((time.perf_counter() - t) / 3)
    out.append("    cost per C evaluation (s): " + ", ".join(f"eps={e:.0e}: {c * 1e3:.0f} ms" for e, c in zip((1e-1, 1e-3, 1e-5), tcost))
               + "; C is a direct graded quadrature (no iterative state), so 'warm start' has nothing to reuse")
    out.append("")
    out.append(f"done in {time.time() - t0:.1f}s")
    return "\n".join(out)


if __name__ == "__main__":
    print(run())
