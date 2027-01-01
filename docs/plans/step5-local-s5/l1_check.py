"""L1 check (Step 5, local-S5 scout): majorant / dominance methods against O-FE and O8'.

Uncertified floats (mpmath at 30 digits, plain float sums). Runs in a few seconds.

Checks
  C1  Turan/majorant "series dominance" for O-FE:
        D_nu(sigma) = sum_n |Lambda_G(n)| (log n)^nu n^-sigma  versus
        Z_nu(sigma) = sum_n  Lambda(n)   (log n)^nu n^-sigma = (-d/dsigma)^nu (-zeta'/zeta)(sigma).
      O-FE violates |Lambda_G(n)| <= Lambda(n) at the powers of p, but the excess
      E_nu = sum_m (|Lambda_G(p^m)| - log p)^+ (m log p)^nu p^(-m sigma) is tiny relative to Z_nu,
      because the zeta pole at 1 is closer to sigma than p^(beta0) "pole" at beta0.
  C2  Jensen mean of log|P(p^{-s})| on Re s = sigma (one period in t) against
      log^+(|alpha| p^-sigma) + log^+(|beta| p^-sigma): the density-type statistic that DOES see O-FE.
  C3  O8' pointwise dominance |Lambda_F(n)| <= Lambda(n) (from the closed form), n <= 2*10^5.
"""
import os

os.environ.setdefault("OMP_NUM_THREADS", "1")

import mpmath as mp

mp.mp.dps = 30

P = 3
BETA0 = mp.mpf("0.8")
ALPHA = -(mp.mpf(P) ** BETA0)
BETA = -(mp.mpf(P) ** (1 - BETA0))
CHI_P = -1  # chi_{-4}(3) = -1


def lam_G_pm(m):
    """Lambda_G(p^m) for O-FE: Lambda_chi(p^m) - log p (alpha^m + beta^m)."""
    lp = mp.log(P)
    return lp * (CHI_P ** m) - lp * (ALPHA ** m + BETA ** m)


def z_nu(sigma, nu_max):
    """Z_nu(sigma) = (-1)^nu d^nu/dsigma^nu [-zeta'/zeta](sigma).

    Taylor coefficients of zeta at sigma from mp.zeta(s, derivative=k), then power-series
    division for zeta'/zeta.
    """
    n = nu_max + 2
    a = [mp.zeta(sigma, derivative=k) / mp.factorial(k) for k in range(n)]  # zeta Taylor coeffs
    d = [(k + 1) * a[k + 1] for k in range(n - 1)]  # zeta' Taylor coeffs
    q = []  # q = zeta'/zeta Taylor coeffs
    for k in range(n - 1):
        q.append((d[k] - sum(q[j] * a[k - j] for j in range(k))) / a[0])
    # -zeta'/zeta has Taylor coeffs -q[k]; k-th derivative = -q[k] k!
    return [(-1) ** k * (-q[k]) * mp.factorial(k) for k in range(nu_max + 1)]


def c1():
    print("C1  O-FE (p=3, beta0=0.8): excess of one bad prime vs the zeta majorant")
    print("    sigma     nu   E_nu/Z_nu          ((sigma-1)/(sigma-beta0))^(nu+1)")
    lp = mp.log(P)
    for sigma in (mp.mpf("1.1"), mp.mpf("1.02")):
        nus = [0, 2, 5, 10, 20]
        Z = z_nu(sigma, max(nus))
        for nu in nus:
            E = mp.mpf(0)
            for m in range(1, 4000):
                term = (abs(lam_G_pm(m)) - lp) * (m * lp) ** nu * mp.mpf(P) ** (-m * sigma)
                if term > 0:
                    E += term
                if m > 50 and abs(term) < mp.mpf(10) ** (-45) * (Z[nu] + 1):
                    break
            ref = ((sigma - 1) / (sigma - BETA0)) ** (nu + 1)
            print(f"    {float(sigma):5.2f}  {nu:4d}   {float(E / Z[nu]):.3e}          {float(ref):.3e}")


def c2():
    print("C2  Jensen mean of log|P(p^-s)| over one t-period (sees O-FE; a (c)-type statistic)")
    per = 2 * mp.pi / mp.log(P)
    for sigma in (mp.mpf("0.9"), mp.mpf("0.7"), mp.mpf("0.5")):
        f = lambda t: mp.log(abs((1 - ALPHA * mp.mpf(P) ** (-(sigma + 1j * t))) *
                                 (1 - BETA * mp.mpf(P) ** (-(sigma + 1j * t)))))
        # split the period at the planted-zero ordinate t = pi/log p to help quadrature
        mean = mp.quad(f, [0, per / 2, per]) / per
        pred = max(mp.mpf(0), mp.log(abs(ALPHA) * mp.mpf(P) ** (-sigma))) + \
            max(mp.mpf(0), mp.log(abs(BETA) * mp.mpf(P) ** (-sigma)))
        print(f"    sigma={float(sigma):.2f}  mean={float(mean):+.10f}  Jensen={float(pred):+.10f}")


def c3(N=200000, beta0=0.75):
    print(f"C3  O8' (beta0={beta0}): max_n |Lambda_F(n)|/Lambda(n) over prime powers n <= {N}")
    sieve = bytearray([1]) * (N + 1)
    sieve[0] = sieve[1] = 0
    for i in range(2, int(N ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
    worst = 0.0
    for p in range(2, N + 1):
        if not sieve[p]:
            continue
        n = p
        while n <= N:
            chi = 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)
            ratio = abs(chi - (1 + chi) * n ** (beta0 - 1))  # Lambda_F(n)/Lambda(n)
            worst = max(worst, ratio)
            n *= p
    print(f"    max ratio = {worst:.6f}  (<= 1 means pointwise dominance holds at every prime power)")


if __name__ == "__main__":
    c1()
    c2()
    c3()
