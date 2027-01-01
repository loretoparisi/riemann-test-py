"""F4 numerics (uncertified floats): the Weil explicit formula for L(s, chi_{-4}) and the
mean-square window.

Sections
  A. zeros of L(s, chi_{-4}) up to height T by sign changes of the real function
     Xi(t) = (4/pi)^{(s+1)/2} Gamma((s+1)/2) L(s), s = 1/2 + it.
  B. explicit-formula check with a Gaussian test function (normalisation of W).
  C. Weil quadratic form on g supported in [-a, a]: elementary lower bound c(a) and the
     numerical minimum eigenvalue lambda_min(a) (piecewise-constant g, tent kernels).
  D. mean square M(X) = int_X^{2X} psi(x, chi)^2 dx / x^2 for chi_{-4} and for the
     control O8' (Lambda_F = Lambda [chi - (1 + chi) n^{b0 - 1}]).

Weil form (chi real primitive mod q, parity a, b = 1/4 + a/2, f even real):
  W(f) = (log(q/pi) + digamma(b)) f(0) + int_0^oo K(u) (f(0) - f(u)) du
         - 2 sum_n Lambda(n) chi(n) n^{-1/2} f(log n),     K(u) = 2 e^{-2bu} / (1 - e^{-2u}),
and W(f) = sum_rho fhat(gamma_rho), fhat(r) = int f(u) e^{iru} du, rho = 1/2 + i gamma.
"""
import math
import numpy as np
import mpmath as mp
from scipy import integrate
from scipy.special import digamma

Q, PAR = 4, 1
B = 0.25 + PAR / 2.0
CONST = math.log(Q / math.pi) + float(digamma(B))


def chi4(n):
    n = np.asarray(n)
    return np.where(n % 2 == 0, 0, np.where(n % 4 == 1, 1, -1))


def xi_line(t):
    s = mp.mpf(0.5) + 1j * mp.mpf(t)
    v = (mp.mpf(Q) / mp.pi) ** ((s + PAR) / 2) * mp.gamma((s + PAR) / 2) * mp.dirichlet(s, [0, 1, 0, -1])
    return float(mp.re(v))


def zeros_chi4(T=25.0, step=0.05):
    mp.mp.dps = 20
    ts = np.arange(0.5, T, step)
    vals = [xi_line(t) for t in ts]
    out = []
    for i in range(len(ts) - 1):
        if vals[i] == 0 or vals[i] * vals[i + 1] < 0:
            out.append(float(mp.findroot(xi_line, (ts[i], ts[i + 1]), solver="anderson")))
    return np.array(out)


def lambda_table(N):
    """von Mangoldt Lambda(n) for n <= N (float64)."""
    lam = np.zeros(N + 1)
    sieve = np.ones(N + 1, dtype=bool)
    sieve[:2] = False
    for p in range(2, int(N ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = False
    primes = np.nonzero(sieve)[0]
    lam[primes] = np.log(primes)
    k = 2
    while 2 ** k <= N:
        ps = primes[primes <= int(round(N ** (1.0 / k))) + 1]
        ps = ps[ps ** k <= N]
        lam[ps ** k] = np.log(ps)
        k += 1
    return lam


LAM_SMALL = lambda_table(10 ** 5)


def K(u):
    return 2.0 * np.exp(-2 * B * u) / (-np.expm1(-2 * u))


def weil_even(f, f0, umax=60.0, nmax=10 ** 5, pts=None):
    """W(f) for an even real f given on u >= 0 (vectorised callable), f0 = f(0)."""
    arch = CONST * f0 + integrate.quad(lambda u: K(u) * (f0 - f(u)), 0, umax, limit=400, points=pts)[0]
    n = np.arange(2, nmax + 1)
    lam = LAM_SMALL[2:nmax + 1]
    m = lam != 0
    primes = 2.0 * np.sum(lam[m] * chi4(n[m]) * n[m] ** -0.5 * f(np.log(n[m])))
    return arch - primes


def check_explicit_formula(s=0.4, zeros=None):
    """Gaussian f(u) = exp(-u^2/(2 s^2)); fhat(r) = sqrt(2 pi) s exp(-s^2 r^2/2)."""
    f = lambda u: np.exp(-np.asarray(u) ** 2 / (2 * s * s))
    W = weil_even(f, 1.0, umax=40 * s)
    zs = 2.0 * np.sum(math.sqrt(2 * math.pi) * s * np.exp(-s * s * zeros ** 2 / 2))
    return W, zs


def c_elem(a):
    """Elementary lower bound: W(g*g~) >= ||g||^2 c(a) for supp g in [-a,a], 2a < log 2."""
    return CONST + integrate.quad(K, 2 * a, 60.0)[0]


def tent_w(d, delta):
    """W of the tent of height delta, half-width delta, centred at d >= 0 (even part)."""
    if d == 0:
        arch = CONST * delta + integrate.quad(lambda u: K(u) * min(u, delta), 0, 60.0, points=[delta], limit=200)[0]
        tent = lambda u: np.maximum(0.0, delta - np.abs(u))
        fe = tent
    else:
        lo, hi = d - delta, d + delta
        arch = -0.5 * integrate.quad(lambda u: K(u) * max(0.0, delta - abs(u - d)), max(lo, 0.0), hi,
                                     points=[d], limit=200)[0]
        fe = lambda u: 0.5 * np.maximum(0.0, delta - np.abs(u - d))
    n_hi = int(math.exp(d + delta)) + 1
    n = np.arange(2, min(n_hi, len(LAM_SMALL) - 1) + 1)
    lam = LAM_SMALL[n]
    m = lam != 0
    primes = 2.0 * np.sum(lam[m] * chi4(n[m]) * n[m] ** -0.5 * fe(np.log(n[m])))
    return arch - primes


def lambda_min(a, N=120):
    delta = 2 * a / N
    w = np.array([tent_w(k * delta, delta) for k in range(N)])
    M = w[np.abs(np.subtract.outer(np.arange(N), np.arange(N)))]
    return float(np.linalg.eigvalsh(M)[0] / delta)


def mean_square(X_list, b0=0.75, N=None):
    N = N or 2 * max(X_list) + 2
    lam = lambda_table(N)
    n = np.arange(N + 1)
    c = chi4(n).astype(float)
    lc = lam * c
    lf = lam * (c - (1 + c) * np.where(n > 0, n, 1.0) ** (b0 - 1.0))
    out = []
    for name, arr in (("chi", lc), ("O8p", lf)):
        psi = np.cumsum(arr)
        res = []
        for X in X_list:
            k = np.arange(X, 2 * X)
            res.append(float(np.sum(psi[k] ** 2 * (1.0 / k - 1.0 / (k + 1)))))
        out.append((name, res))
    return dict(out)


def grh_diag_constant():
    """sum_rho 1/(rho(1-rho)) = 2 xi'/xi(1) = log(q/pi) + digamma((1+a)/2) + 2 L'/L(1)."""
    mp.mp.dps = 20
    L1 = mp.dirichlet(1, [0, 1, 0, -1])
    dL1 = mp.dirichlet(1, [0, 1, 0, -1], derivative=1)
    return float(mp.log(Q / mp.pi) + mp.digamma((1 + PAR) / 2.0) + 2 * dL1 / L1)


if __name__ == "__main__":
    zs = zeros_chi4(25.0)
    print("A. zeros gamma <= 25:", np.round(zs, 6))
    for s in (0.4, 0.5, 0.7):
        W, Z = check_explicit_formula(s, zs)
        print(f"B. s={s}: W(prime+arch) = {W:.10f}, zero side = {Z:.10f}, diff = {W - Z:.2e}")
    print(f"C. CONST = log(4/pi)+digamma(3/4) = {CONST:.6f}")
    a0 = float(mp.findroot(lambda a: c_elem(float(a)), 0.1))
    print(f"C. elementary positivity radius a0 (c(a0)=0): {a0:.6f}; log2/2 = {math.log(2)/2:.6f}")
    for a in (0.1, 0.2, 0.3, 0.3466, 0.5, 1.0, 1.5, 2.0, 2.5, 3.0):
        print(f"C. a={a}: c(a)={c_elem(a) if 2*a < math.log(2) else float('nan'):.4f}  "
              f"lambda_min N=80: {lambda_min(a, 80):.5f}  N=160: {lambda_min(a, 160):.5f}")
    S = grh_diag_constant()
    print(f"D. sum_rho 1/(rho(1-rho)) = {S:.6f}; GRH diagonal prediction ln2*S = {math.log(2)*S:.6f}")
    Xs = [10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 5 * 10 ** 6]
    ms = mean_square(Xs)
    b0 = 0.75
    for X, mc, mf in zip(Xs, ms["chi"], ms["O8p"]):
        pred = X ** (2 * b0 - 1) * (2 ** (2 * b0 - 1) - 1) / ((2 * b0 - 1) * b0 ** 2)
        print(f"D. X={X:>8}: M_chi={mc:.4f}  M_O8'={mf:.3f}  M_O8'/X^(2b0-1)-model={mf/pred:.4f}")
