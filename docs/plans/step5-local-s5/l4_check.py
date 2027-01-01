"""L4 numerics (uncertified floats): local explicit formula of a planted local factor, and the
Weil form of L(s, chi_{-4}) against worst-case unitary prime data.

  A. Poisson identity (local explicit formula) for the O-FE factor P(p^{-s}) = (1+p^{b0-s})(1+p^{1-b0-s}):
     sum over its zeros of fhat(gamma) = 2 log p f(0) + 2 log p sum_{j>=1} (-1)^j (p^{j tau}+p^{-j tau}) f(j log p),
     tau = b0 - 1/2.  (Gaussian f.)
  B. Weil form W(g*g~) on supp g in [-a,a] (piecewise-constant g, tent kernels, as in f4_check.py), with the
     prime coefficients c(n) = Re(alpha_p^m) of n = p^m replaced by worst-case values:
       chi   : the true chi_{-4}(n)                                 (reference)
       A1    : c(n) in [-1,1] independently for every prime power   (O7-like, no multiplicativity, p=2 free)
       A2    : c(p^m) = cos(m th_p) (multiplicative unitary, p=2 free); equals A1 for a < log4/2 = 0.693, and
               a*(A1) < 0.693, so a*(A2) = a*(A1) (not computed separately)
       A3    : as A2 but c(2^m) = 0 (ramified at 2, as conductor 4 requires)
     lambda_min is concave in the vector c, so the minimum over the box [-1,1]^n is at a sign vertex (A1, and
     A3 below a = log 9/2 where every odd prime power <= e^{2a} is a prime).  Threshold a* = first a with
     lambda_min < 0.
  C. Large support: g = 1_[-a,a] (f = tent), arch(f) grows like O(a), worst-case unitary prime side like e^a.
"""
import itertools
import math
import os

os.environ.setdefault("OMP_NUM_THREADS", "1")
import numpy as np
from scipy import integrate
from scipy.special import digamma

Q, PAR = 4, 1
B = 0.25 + PAR / 2.0
CONST = math.log(Q / math.pi) + float(digamma(B))


def K(u):
    return 2.0 * np.exp(-2 * B * u) / (-np.expm1(-2 * u))


def chi4(n):
    return 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)


def prime_powers(N):
    out = []
    for n in range(2, N + 1):
        for p in range(2, n + 1):
            if n % p == 0:
                m, k = n, 0
                while m % p == 0:
                    m //= p
                    k += 1
                if m == 1:
                    out.append((n, p, k))
                break
    return out


# ---------------- A. local explicit formula ----------------
def section_a(p=3, b0=0.8, s=0.6, K_=4000):
    L = math.log(p)
    tau = b0 - 0.5
    fhat = lambda r: math.sqrt(2 * math.pi) * s * np.exp(-s * s * r * r / 2)
    f = lambda u: math.exp(-u * u / (2 * s * s))
    t = (2 * np.arange(-K_, K_) + 1) * math.pi / L
    zero_side = float(np.sum(np.real(fhat(t - 1j * tau) + fhat(t + 1j * tau))))
    rhs = 2 * L * f(0) + 2 * L * sum((-1) ** j * (p ** (j * tau) + p ** (-j * tau)) * f(j * L) for j in range(1, 60))
    return zero_side, rhs


# ---------------- B. Weil form with adversarial unitary coefficients ----------------
def arch_tent(d, delta):
    if d == 0:
        return CONST * delta + integrate.quad(lambda u: K(u) * min(u, delta), 0, 60.0, points=[delta], limit=200)[0]
    lo, hi = d - delta, d + delta
    return -0.5 * integrate.quad(lambda u: K(u) * max(0.0, delta - abs(u - d)), max(lo, 0.0), hi,
                                 points=[d], limit=200)[0]


def tent_even(d, delta, u):
    if d == 0:
        return max(0.0, delta - abs(u))
    return 0.5 * max(0.0, delta - abs(u - d))


def build(a, N):
    """Return arch matrix A and per-prime-power matrices Bn (so form = A - sum c_n Bn), all / delta."""
    delta = 2 * a / N
    idx = np.abs(np.subtract.outer(np.arange(N), np.arange(N)))
    arch = np.array([arch_tent(k * delta, delta) for k in range(N)])
    A = arch[idx] / delta
    pps = [x for x in prime_powers(int(math.exp(2 * a)) + 1) if math.log(x[0]) < 2 * a]
    Bs = []
    for n, p, m in pps:
        w = np.array([2 * math.log(p) * n ** -0.5 * tent_even(k * delta, delta, math.log(n)) for k in range(N)])
        Bs.append(w[idx] / delta)
    return A, pps, Bs


def lmin(M):
    return float(np.linalg.eigvalsh(M)[0])


def section_b(a, N=60):
    A, pps, Bs = build(a, N)
    out = {}
    out["chi"] = lmin(A - sum(chi4(n) * Bn for (n, p, m), Bn in zip(pps, Bs))) if Bs else lmin(A)
    # A1: independent signs on all prime powers
    best = math.inf
    for sg in itertools.product((-1, 1), repeat=len(Bs)):
        best = min(best, lmin(A - sum(c * Bn for c, Bn in zip(sg, Bs))))
    out["A1"] = best if Bs else lmin(A)
    # A3: c(2^m) = 0, independent signs on odd prime powers (exact while all odd prime powers are primes)
    odd = [(x, Bn) for x, Bn in zip(pps, Bs) if x[1] != 2]
    best = math.inf
    for sg in itertools.product((-1, 1), repeat=len(odd)):
        best = min(best, lmin(A - sum(c * Bn for c, (x, Bn) in zip(sg, odd))))
    out["A3"] = best if odd else lmin(A)
    out["pp"] = [x[0] for x in pps]
    return out


def threshold(key, lo, hi, N=60, it=14):
    """bisection for the first a with lambda_min(key) < 0 (assumes sign change in [lo,hi])."""
    for _ in range(it):
        mid = 0.5 * (lo + hi)
        if section_b(mid, N)[key] >= 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# ---------------- C. tent test function, large support ----------------
def section_c(a):
    f0 = 2 * a
    f = lambda u: max(0.0, 2 * a - abs(u))
    arch = CONST * f0 + integrate.quad(lambda u: K(u) * (f0 - f(u)), 0, 60.0, points=[2 * a], limit=400)[0]
    worst = sum(2 * math.log(p) * n ** -0.5 * f(math.log(n))
                for n, p, m in prime_powers(int(math.exp(2 * a)) + 1) if p != 2)
    true = sum(2 * math.log(p) * chi4(n) * n ** -0.5 * f(math.log(n))
               for n, p, m in prime_powers(int(math.exp(2 * a)) + 1))
    return arch, worst, arch - true


if __name__ == "__main__":
    zs, rhs = section_a()
    print(f"A. O-FE p=3 b0=0.8: planted-zero sum = {zs:.12f}, local prime side = {rhs:.12f}, diff = {zs-rhs:.1e}")
    for a in (0.30, 0.34, 0.36, 0.40, 0.45, 0.50, 0.55, 0.60, 0.70, 0.80, 0.90, 1.00):
        r = section_b(a)
        print(f"B. a={a:.2f} pp<=e^2a={r['pp']}: lmin chi={r['chi']:.4f}  A1={r['A1']:.4f}  A3={r['A3']:.4f}")
    for NN in (60, 90):
        t1 = threshold("A1", 0.3466, 0.6, N=NN)
        t3 = threshold("A3", 0.5493, 1.0, N=NN)
        print(f"B. thresholds (N={NN}): a*(A1) = {t1:.4f} (log2/2 = {math.log(2)/2:.4f}); "
              f"a*(A3) = {t3:.4f} (log3/2 = {math.log(3)/2:.4f})")
    r90 = section_b(1.0, 90)
    print(f"B. N=90 at a=1.00: lmin chi={r90['chi']:.2e} (discretisation floor; cf. N=60 above)")
    for a in (1.0, 2.0, 3.0, 4.0, 5.0):
        arch, worst, true = section_c(a)
        print(f"C. tent a={a}: arch={arch:.3f}  worst unitary odd prime side={worst:.3f}  "
              f"arch-worst={arch-worst:.3f}  true W(chi)={true:.3f}  e^a={math.exp(a):.1f}")
