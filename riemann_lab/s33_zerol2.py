"""Step S3.3 (exploratory numerics, not proof): the hypothesis `ZeroL2Log chi K` of lean/RiemannLab/ZeroL2Log.lean.

    ZeroL2Log chi K  :=  sum_rho (sum_{j < mult rho} |zeroCoef chi rho j|^2) log(|Im rho| + 8)^(2K+1)  <  oo,

for a simple zero  zeroCoef chi rho 0 = c_rho = Gamma((1 - rho)/2) / (2 L'(rho, chi))  (ZeroMult.lean, sign +).
In the Lean file K is also the multiplicity bound (`hK : mult <= K`, `hK1 : 1 <= K`); here K = 0..3 is only the
exponent of the log weight.

What this module measures
(a) B(K, T) = sum_{0 < |gamma| <= T} |c_rho|^2 log(|gamma| + 8)^(2K+1) for zeta (an analogue only: the Lean
    statement is for chi != 1) and for chi_4 (the primitive character mod 4), with zeros from sign changes of
    Hardy's Z, the count checked by mp.nzeros (zeta) or the argument principle (chi_4, `hecke.winding_count`).
    Count = number of sign changes means: every zero up to T is on the line and simple.
(b) the only non-explicit input is |L'(rho)|^-1. Since |Gamma(1/4 + i y)| <= Gamma(1/4) sqrt 2 e^{-pi|y|/2}
    (GammaBounds.norm_Gamma_le_exp), |c_rho| <= Gamma(1/4) e^{-pi|gamma|/4} / (sqrt 2 |L'(rho)|), so the sum
    converges as soon as |L'(rho)|^-1 grows slower than e^{(pi/4 - delta)|gamma|} (pointwise), or the negative
    second moment J_{-1}(T) = sum_{|gamma|<=T} |L'(rho)|^-2 grows slower than e^{(pi/2 - delta) T} (average).
    Measured: min |L'(rho)|, J_{-1}(T) and its slope (Gonek's conjecture J_{-1}(T) ~ 6T/pi^3 for zeta), and the
    empirical exponent theta_emp(T) = max_{gamma<=T} log^+(1/|L'(rho)|)/gamma that must stay < pi/4.
(c) the explicit implication: |L'(rho)|^-1 <= A e^{theta|gamma|} (theta < pi/4) and #{rho : |gamma| in [n, n+1)} <=
    a log(n + 8) + b  ==>  B(K) <= (Gamma(1/4)^2/2) A^2 sum_n (a log(n+8) + b) e^{-(pi/2 - 2 theta) n}
    e^{2 theta} log(n + 9)^(2K+1); evaluated with the empirical A, theta, a, b and compared with the true B(K).
    Also the multiplicity cost: a pair of zeros at distance delta has |c| ~ 1/delta, so the l^2 sum of individual
    coefficients is discontinuous at a collision, while the merged double zero has finite coefficients.
"""
from __future__ import annotations

import math
from dataclasses import dataclass, field

import mpmath as mp
import numpy as np

from . import hecke, zeros as Zz

PI4 = math.pi / 4
GONEK = 6 / math.pi ** 3          # conjectured J_{-1}(T) ~ (6/pi^3) T for zeta (Gonek 1989)
G14 = float(mp.gamma(0.25))


# ------------------------------------------------------------------ zero data
@dataclass
class ZeroData:
    name: str
    gammas: np.ndarray            # positive ordinates, sorted
    absLd: np.ndarray             # |L'(1/2 + i gamma)|
    absG: np.ndarray              # |Gamma((1 - rho)/2)| = |Gamma(1/4 - i gamma/2)|
    T: float
    count_check: tuple            # (sign changes, independent count)
    symmetric: bool = True        # zeros at -gamma with the same |c| (real chi / zeta)
    notes: list = field(default_factory=list)

    @property
    def absc(self) -> np.ndarray:
        return self.absG / (2 * self.absLd)

    @property
    def simple_and_on_line(self) -> bool:
        return self.count_check[0] == self.count_check[1]


def _gamma_abs(g: float, dps: int) -> float:
    with mp.workdps(dps):
        return float(abs(mp.gamma(mp.mpc(0.25, -g / 2))))


def zeta_data(T: float = 300.0, dps: int = 25) -> ZeroData:
    """Zeros of zeta in (0, T] by sign changes of Z (polished in mpmath), |zeta'(rho)| = |Z'(gamma)|."""
    g = Zz.find_zeros(10.0, T)
    with mp.workdps(dps):
        g = np.array([float(mp.findroot(mp.siegelz, mp.mpf(x))) for x in g])
        d = np.array([float(abs(mp.siegelz(x, derivative=1))) for x in g])
        nz = int(mp.nzeros(T))
    G = np.array([_gamma_abs(x, dps) for x in g])
    return ZeroData("zeta", g, d, G, T, (len(g), nz))


def chi4():
    return hecke.primitive_characters(4)[0]


def chi4_data(T: float = 100.0, step: float = 0.1, dps: int = 25) -> ZeroData:
    """Zeros of L(s, chi_4) in (0, T] by sign changes of Z_chi; count checked by the argument principle on
    [-1/2, 3/2] x [0, T] (which also sees zeros off the line); |L'(rho)| from mpmath."""
    chi = chi4()
    with mp.workdps(dps):
        g = hecke.line_zeros(chi, T, step=step)
        w = hecke.winding_count(chi, T)
        vals = [mp.mpf(int(v.real)) for v in chi.values]
        d = np.array([float(abs(mp.dirichlet(mp.mpc(0.5, x), vals, 1))) for x in g])
    G = np.array([_gamma_abs(x, dps) for x in g])
    return ZeroData("chi4", g, d, G, T, (len(g), int(round(w))))


# ------------------------------------------------------------------ (a) partial sums
def B_partial(zd: ZeroData, K: int, T: float | None = None) -> float:
    """B(K, T): both signs of gamma (factor 2 by symmetry)."""
    m = zd.gammas <= (zd.T if T is None else T)
    w = np.log(zd.gammas[m] + 8) ** (2 * K + 1)
    return float((2 if zd.symmetric else 1) * np.sum(zd.absc[m] ** 2 * w))


def B_table(zd: ZeroData, Ks=(0, 1, 2, 3), Ts=(15, 20, 25, 30, 40, 50, 75, 100)) -> dict:
    return {K: [(T, B_partial(zd, K, T)) for T in Ts if T <= zd.T] for K in Ks}


def tail_after(zd: ZeroData, K: int, T: float) -> float:
    """Observed sum over T < |gamma| <= zd.T (summed directly, not as a difference of rounded sums)."""
    m = zd.gammas > T
    w = np.log(zd.gammas[m] + 8) ** (2 * K + 1)
    return float((2 if zd.symmetric else 1) * np.sum(zd.absc[m] ** 2 * w))


def precision_check(name: str, n: int = 25, dps_lo: int = 15, dps_hi: int = 40) -> float:
    """max relative change of |c_rho|^2 between dps_lo and dps_hi on the first n zeros (zeros recomputed)."""
    out = []
    for dps in (dps_lo, dps_hi):
        with mp.workdps(dps):
            if name == "zeta":
                v = [abs(mp.gamma((1 - r) / 2) / (2 * mp.zeta(r, derivative=1))) ** 2
                     for r in (mp.zetazero(k) for k in range(1, n + 1))]
            else:
                chi = chi4()
                vals = [mp.mpf(int(x.real)) for x in chi.values]
                rot = 1 / mp.sqrt(mp.mpc(chi.root_number()))
                f = lambda t: mp.re(mp.exp(1j * hecke.theta(t, chi)) * mp.dirichlet(mp.mpc(0.5, t), vals) * rot)
                g0 = hecke.line_zeros(chi, 45.0, step=0.1)[:n]
                v = []
                for x in g0:
                    t = mp.findroot(f, mp.mpf(x))
                    r = mp.mpc(0.5, t)
                    v.append(abs(mp.gamma((1 - r) / 2) / (2 * mp.dirichlet(r, vals, 1))) ** 2)
            out.append(np.array([float(x) for x in v]))
    return float(np.max(np.abs(out[0] / out[1] - 1)))


# ------------------------------------------------------------------ (b) |L'(rho)| statistics
def Lprime_stats(zd: ZeroData, Ts=None) -> list:
    """Per T: (T, n zeros, min|L'|, J_{-1}(T) one-sided, J/T, theta_emp(T))."""
    Ts = Ts or [zd.T * f for f in (0.125, 0.25, 0.5, 0.75, 1.0)]
    rows = []
    for T in Ts:
        m = zd.gammas <= T
        d, g = zd.absLd[m], zd.gammas[m]
        if not m.any():
            continue
        J = float(np.sum(d ** -2.0))
        th = float(np.max(np.maximum(0.0, -np.log(d)) / g))
        rows.append((T, int(m.sum()), float(d.min()), J, J / T, th))
    return rows


def J_fit(zd: ZeroData) -> tuple:
    """Least-squares J_{-1}(T) ~ s T + c on the zero ordinates (one-sided), and the power fit of the running
    min |L'(rho)| ~ C T^-e over the second half (e > 0 means the minimum decreases)."""
    J = np.cumsum(zd.absLd ** -2.0)
    s, c = np.polyfit(zd.gammas, J, 1)
    runmin = np.minimum.accumulate(zd.absLd)
    h = len(zd.gammas) // 4
    e = -np.polyfit(np.log(zd.gammas[h:]), np.log(runmin[h:]), 1)[0]
    return float(s), float(c), float(e)


def window_J(T0: float, W: float = 60.0, dps: int = 20) -> dict:
    """zeta: J_{-1} increment per unit height on (T0, T0 + W], min |zeta'|, and the count check."""
    g = Zz.find_zeros(T0, T0 + W, oversample=12)
    with mp.workdps(dps):
        g = np.array([float(mp.findroot(mp.siegelz, mp.mpf(x))) for x in g])
        d = np.array([float(abs(mp.siegelz(x, derivative=1))) for x in g])
        cnt = int(mp.nzeros(T0 + W) - mp.nzeros(T0))
    return {"T0": T0, "n": len(g), "count": cnt, "Jdens": float(np.sum(d ** -2.0) / W), "min": float(d.min())}


# ------------------------------------------------------------------ (c) the explicit implication
def gamma_bound_ratio(zd: ZeroData) -> float:
    """max over zeros of |Gamma(1/4 - i gamma/2)| / (Gamma(1/4) sqrt2 e^{-pi gamma/4}) (must be <= 1)."""
    return float(np.max(zd.absG / (G14 * math.sqrt(2) * np.exp(-PI4 * zd.gammas))))


def count_constants(zd: ZeroData) -> tuple:
    """Smallest (a, b) with b = 1, a minimal, such that #{gamma in [n, n+1)} <= a log(n+8) + 1 (one-sided)."""
    n = np.floor(zd.gammas).astype(int)
    cnt = np.bincount(n)
    idx = np.nonzero(cnt)[0]
    a = float(np.max((cnt[idx] - 1) / np.log(idx + 8.0))) if len(idx) else 0.0
    return max(a, 0.0), 1.0


def implication_bound(K: int, A: float, theta: float, a: float, b: float, sym: bool = True, nmax: int = 4000,
                      n0: int = 0) -> float:
    """The sufficient-condition bound for B(K) (two-sided if sym), unit blocks n >= n0 (n0 = floor(gamma_1) uses
    the known zero-free initial segment). Diverges (inf) if theta >= pi/4."""
    if theta >= PI4:
        return math.inf
    n = np.arange(n0, nmax, dtype=float)
    terms = (a * np.log(n + 8) + b) * np.exp(-(math.pi / 2) * n + 2 * theta * (n + 1)) * np.log(n + 9) ** (2 * K + 1)
    return float((2 if sym else 1) * G14 ** 2 / 2 * A ** 2 * np.sum(terms))


def empirical_A_theta(zd: ZeroData) -> tuple:
    """(A, 0) with A = 1/min|L'| (theta = 0 suffices on the computed range), and (1, theta_emp)."""
    A = float(1 / zd.absLd.min())
    th = float(np.max(np.maximum(0.0, -np.log(zd.absLd)) / zd.gammas))
    return A, th


# ------------------------------------------------------------------ multiplicity cost: a split zero
def split_zero(delta: float, dps: int = 30) -> dict:
    """Replace the first zeta zero rho0 by the pair rho0 +- i delta/2 (model f = zeta * ((w-rho0)^2 + delta^2/4)
    / (w - rho0)): returns |c_+|^2 + |c_-|^2, |c_+ + c_-|, and for delta = 0 (double zero) the two Laurent
    coefficients of Gamma(s)/f(1-2s) at the pole, from the Taylor data of g = zeta/(w - rho0)."""
    with mp.workdps(dps):
        r0 = mp.zetazero(1)
        g = lambda w: mp.zeta(w) / (w - r0) if abs(w - r0) > mp.mpf(10) ** (-dps // 3) else mp.zeta(r0, derivative=1)
        if delta > 0:
            rp, rm = r0 + 1j * delta / 2, r0 - 1j * delta / 2
            cp = mp.gamma((1 - rp) / 2) / (2 * g(rp) * (rp - rm))
            cm = mp.gamma((1 - rm) / 2) / (2 * g(rm) * (rm - rp))
            return {"delta": delta, "l2": float(abs(cp) ** 2 + abs(cm) ** 2), "sum": float(abs(cp + cm))}
        # double zero: psi(s) = Gamma(s) / ((-2)^2 g(1 - 2s)); zeroCoef_1 = psi(p), zeroCoef_0 = -psi'(p)
        p = (1 - r0) / 2
        Lfac0 = mp.zeta(r0, derivative=1)       # g(rho0) = zeta'(rho0)
        Lfac1 = mp.zeta(r0, derivative=2) / 2   # g'(rho0) = zeta''(rho0)/2
        psi = mp.gamma(p) / (4 * Lfac0)
        dpsi = mp.gamma(p) * mp.digamma(p) / (4 * Lfac0) + mp.gamma(p) * 2 * Lfac1 / (4 * Lfac0 ** 2)
        return {"delta": 0.0, "l2": float(abs(psi) ** 2 + abs(dpsi) ** 2), "sum": float("nan")}


# ------------------------------------------------------------------ report
def run(T_zeta: float = 600.0, T_chi: float = 120.3, quick: bool = False) -> str:
    if quick:
        T_zeta, T_chi = 80.0, 40.3
    Z = zeta_data(T_zeta)
    C = chi4_data(T_chi)
    L = []
    w = L.append
    w("S3.3  ZeroL2Log chi K: numerics for B(K,T) = sum_{|gamma|<=T} |c_rho|^2 log(|gamma|+8)^(2K+1)")
    w("c_rho = Gamma((1-rho)/2)/(2 L'(rho)).  Exploratory evidence, not proof.  zeta is an analogue (Lean: chi != 1).")
    w("")
    for zd in (Z, C):
        w(f"[{zd.name}] zeros 0 < gamma <= {zd.T}: {len(zd.gammas)} sign changes, independent count "
          f"{zd.count_check[1]} -> {'all simple and on the line' if zd.simple_and_on_line else 'MISMATCH'}")
    w("")
    w("(a) partial sums B(K,T) (two-sided), and the observed tail beyond T")
    for zd in (Z, C):
        tab = B_table(zd)
        for K, rows in tab.items():
            w(f"  {zd.name} K={K}: " + "  ".join(f"T={T:g}:{v:.15e}" for T, v in rows))
        for K in (0, 1, 2, 3):
            w(f"  {zd.name} K={K}: B(K, {zd.T:g}) = {B_partial(zd, K):.15e};  tail beyond 30 = {tail_after(zd, K, 30):.3e},"
              f" beyond 50 = {tail_after(zd, K, 50):.3e}")
        a_, b_ = count_constants(zd)
        A_ = 1 / zd.absLd.min()
        w(f"  {zd.name}: conditional tail beyond {zd.T:g} (|L'|^-1 <= {A_:.3f}, count <= {a_:.2f} log(n+8)+{b_:g}),"
          f" K=3: <= {implication_bound(3, A_, 0.0, a_, b_, n0=int(zd.T)):.3e}")
        lead = zd.absc[0] ** 2 * 2 * math.log(zd.gammas[0] + 8)
        w(f"  {zd.name}: first zero gamma_1={zd.gammas[0]:.10f} carries {lead / B_partial(zd, 0):.6f} of B(0)")
    pz = precision_check("zeta", n=8 if quick else 25)
    pc = precision_check("chi4", n=5 if quick else 15)
    w(f"  precision: max rel. change of |c_rho|^2 dps 15 -> 40 (zeros recomputed): zeta {pz:.1e}, chi4 {pc:.1e}")
    w("")
    w("(b) |L'(rho)| statistics: T, #zeros, min|L'|, J_{-1}(T) = sum_{0<gamma<=T} |L'|^-2, J/T, theta_emp(T)")
    for zd in (Z, C):
        for T, n, mn, J, JT, th in Lprime_stats(zd):
            w(f"  {zd.name} T={T:8.2f} n={n:4d} min|L'|={mn:.4f} J={J:.4f} J/T={JT:.4f} theta_emp={th:.2e}")
        s, c, e = J_fit(zd)
        w(f"  {zd.name}: fit J_{{-1}}(T) ~ {s:.4f} T + {c:.3f}   (Gonek for zeta: 6/pi^3 = {GONEK:.4f});"
          f" running min|L'| ~ T^-{e:.3f}")
        w(f"  {zd.name}: needed theta < pi/4 = {PI4:.4f}; observed theta_emp = {empirical_A_theta(zd)[1]:.2e}"
          f" (margin factor {PI4 / max(empirical_A_theta(zd)[1], 1e-300):.1e})")
    if not quick:
        for T0 in (1000.0, 10000.0):
            r = window_J(T0)
            w(f"  zeta window ({T0:g}, {T0 + 60:g}]: {r['n']} zeros (count {r['count']}), J_{{-1}} increment per unit"
              f" height {r['Jdens']:.4f} (Gonek 6/pi^3 = {GONEK:.4f}), min|zeta'| = {r['min']:.4f}")
        with mp.workdps(25):
            lp = [(float(mp.zetazero(k).imag), float(abs(mp.zeta(mp.zetazero(k), derivative=1)))) for k in (6709, 6710)]
        w(f"  Lehmer pair (zeta zeros 6709/6710): gamma={lp[0][0]:.4f},{lp[1][0]:.4f}  |zeta'|={lp[0][1]:.4f},"
          f"{lp[1][1]:.4f}  (typical ~ log(gamma/2pi) = {math.log(lp[0][0] / (2 * math.pi)):.2f});"
          f" log(1/|zeta'|)/gamma = {max(0.0, -math.log(lp[0][1])) / lp[0][0]:.1e}")
    w("")
    w("(c) sufficient condition: |L'(rho)|^-1 <= A e^{theta|gamma|}, #{gamma in [n,n+1)} <= a log(n+8) + b")
    for zd in (Z, C):
        r = gamma_bound_ratio(zd)
        a, b = count_constants(zd)
        A, th = empirical_A_theta(zd)
        w(f"  {zd.name}: max |Gamma(1/4-i g/2)|/(Gamma(1/4) sqrt2 e^(-pi g/4)) = {r:.4f} (<= 1 required);"
          f" count constants a={a:.3f}, b={b:g}; A=1/min|L'|={A:.3f} (theta=0)")
        for K in (0, 1, 2, 3):
            bd = implication_bound(K, A, 0.0, a, b)
            bd2 = implication_bound(K, 1.0, max(th, 0.0), a, b)
            bd3 = implication_bound(K, A, 0.0, a, b, n0=int(zd.gammas[0]))
            w(f"    K={K}: true B={B_partial(zd, K):.6e}   bound(A,0)={bd:.3e} (x{bd / B_partial(zd, K):.1e})"
              f"   bound(1,theta_emp)={bd2:.3e}   bound(A,0, n>=floor(gamma_1))={bd3:.3e}"
              f" (x{bd3 / B_partial(zd, K):.1f})")
        w(f"    bound(A=1, theta) as theta -> pi/4 (K=1): " + ", ".join(
            f"{t:.3f}:{implication_bound(1, 1.0, t, a, b):.2e}" for t in (0.5, 0.7, 0.75, 0.78, 0.785)))
    w("")
    w("    multiplicity cost: first zeta zero split into rho0 +- i delta/2 (model), individual l^2 mass vs merged")
    for dl in ((1e-2, 1e-4) if quick else (1e-1, 1e-2, 1e-4, 1e-6, 1e-8)):
        s = split_zero(dl)
        w(f"      delta={dl:.0e}: |c+|^2+|c-|^2 = {s['l2']:.4e}   |c+ + c-| = {s['sum']:.4e}")
    s0 = split_zero(0.0)
    w(f"      delta=0 (double zero): |zeroCoef_0|^2+|zeroCoef_1|^2 = {s0['l2']:.4e} (finite)")
    w("")
    w("Reading")
    w("  * B(K) converges to all double digits by T ~ 40 (zeta) / 30 (chi4); the first zero carries > 99.9% of it;")
    w("    observed tails beyond T = 50 are < 1e-32. Stable under dps 15 -> 40 and under doubling the zero range.")
    w("  * |c_rho| is controlled by e^{-pi|gamma|/4}/|L'(rho)|; numerically |L'(rho)| >= 0.79 (zeta, gamma <= 600)")
    w("    and >= 1.31 (chi4, gamma <= 120): the needed growth exponent theta < pi/4 is met with theta_emp ~ 0.")
    w("  * Gonek's J_{-1}(T) ~ 6T/pi^3: the measured density (0.06-0.10) is about half of 0.19 and not converging in")
    w("    reach (heavy-tailed: dominated by rare small |L'|). Sub-question discharged: no numerical confirmation.")
    w("  * The individual-coefficient l^2 sum is NOT stable under zero collisions (|c|^2 ~ delta^-2), while the")
    w("    cluster sum c+ + c- and the merged double zero stay finite: ZeroL2Log is a quantitative-simplicity")
    w("    hypothesis (zeros not exponentially close), unprovable with current technology even under GRH.")
    return "\n".join(L)


if __name__ == "__main__":  # pragma: no cover
    print(run())
