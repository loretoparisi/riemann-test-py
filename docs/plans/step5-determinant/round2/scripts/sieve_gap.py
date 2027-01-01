"""Round 2 (sieve candidate): numerical gap between the one-sided Landau input for chi_-4
and what sieve upper bounds (Brun-Titchmarsh, Selberg Lambda^2) give, for x <= X.

Quantities (all exact integer-prime computations up to X):
  psi(x), psi_chi(x) = sum_{n<=x} Lambda(n) chi_-4(n), psi_K = psi + psi_chi,
  theta1(x) = sum_{p<=x, p=1 mod 4} log p.
Lean input (zeroFree_chi4_of_psi_le): psi_K(n) <= n + C n^beta.
Sieve replacement: psi_K = 2*theta1 + rest(x) exactly; replace theta1 by a sieve upper bound.
"""
import numpy as np, sys, math, json

X = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6

sieve = np.ones(X + 1, dtype=bool); sieve[:2] = False
for p in range(2, int(X**0.5) + 1):
    if sieve[p]:
        sieve[p*p::p] = False
primes = np.nonzero(sieve)[0]
Lam = np.zeros(X + 1)
for p in primes:
    lp = math.log(p); q = p
    while q <= X:
        Lam[q] = lp; q *= p
n = np.arange(X + 1)
chi = np.zeros(X + 1); chi[n % 4 == 1] = 1; chi[n % 4 == 3] = -1
psi = np.cumsum(Lam); psichi = np.cumsum(Lam * chi); psiK = psi + psichi
th1w = np.zeros(X + 1); p1 = primes[primes % 4 == 1]; th1w[p1] = np.log(p1)
theta1 = np.cumsum(th1w)
rest = psiK - 2 * theta1            # prime 2, inert squares, higher powers: O(sqrt x)
pi_arr = np.cumsum(sieve)

xs = np.arange(100, X + 1)
out = {}
out["min_psichi_over_sqrt"] = float(np.min(psichi[xs] / np.sqrt(xs)))
out["argmin_psichi"] = int(xs[np.argmin(psichi[xs] / np.sqrt(xs))])
out["max_psiK_minus_x_over_sqrt"] = float(np.max((psiK[xs] - xs) / np.sqrt(xs)))
out["argmax_psiK"] = int(xs[np.argmax((psiK[xs] - xs) / np.sqrt(xs))])
out["max_rest_over_sqrt"] = float(np.max(np.abs(rest[xs]) / np.sqrt(xs)))

# odd squarefree d with 1/phi(d) for Selberg's G(z)
def G_table(zmax):
    mu2 = np.ones(zmax + 1, dtype=bool); mu2[0] = False
    for p in primes[primes * primes <= zmax]:
        mu2[p*p::p*p] = False
    phi = np.arange(zmax + 1, dtype=float)
    for p in primes[primes <= zmax]:
        phi[p::p] *= (1 - 1.0 / p)
    w = np.zeros(zmax + 1); d = np.arange(zmax + 1)
    ok = mu2 & (d % 2 == 1); w[ok] = 1.0 / phi[ok]
    return np.cumsum(w)          # G(z) = sum_{d<=z}
zmax = int(X**0.5) + 2
G = G_table(zmax)

samples = sorted(set(int(v) for v in np.unique(np.logspace(3, math.log10(X), 60).astype(int))))
rows = []
for x in samples:
    lx = math.log(x)
    # Montgomery-Vaughan Brun-Titchmarsh: pi(x;4,1) <= 2x/(phi(4) log(x/4))
    bt = 2 * x / (2 * math.log(x / 4))
    # Selberg Lambda^2: pi(x;4,1) <= pi(z) + (x/4)/G(z) + z^2   (|lambda_d| <= 1), optimise z
    best = min(pi_arr[z] + (x / 4) / G[z] + z * z for z in range(2, min(zmax, int(x**0.5)) + 1))
    UK_bt = 2 * lx * bt + rest[x]
    UK_sel = 2 * lx * best + rest[x]
    rows.append(dict(x=x, psiK_over_x=psiK[x] / x, BT_over_x=UK_bt / x, Sel_over_x=UK_sel / x,
                     gap_BT_over_sqrt=(UK_bt - x) / math.sqrt(x),
                     gap_Sel_over_sqrt=(UK_sel - x) / math.sqrt(x),
                     true_over_sqrt=(psiK[x] - x) / math.sqrt(x),
                     # lower bound on psi_chi from total prime count + BT for the inert class
                     psichi_LB_over_sqrt=(psi[x] - 2 * lx * bt - 2 * math.sqrt(x) * 1.0) / math.sqrt(x)))
out["rows"] = rows
print(json.dumps({k: v for k, v in out.items() if k != "rows"}, indent=1))
print(f"{'x':>9} {'psiK/x':>8} {'BT/x':>7} {'Sel/x':>7} {'true/sqrt':>10} {'BTgap/sqrt':>11} {'Selgap/sqrt':>12} {'chiLB/sqrt':>11}")
for r in rows[::6] + [rows[-1]]:
    print(f"{r['x']:>9} {r['psiK_over_x']:8.4f} {r['BT_over_x']:7.3f} {r['Sel_over_x']:7.3f} "
          f"{r['true_over_sqrt']:10.3f} {r['gap_BT_over_sqrt']:11.1f} {r['gap_Sel_over_sqrt']:12.1f} {r['psichi_LB_over_sqrt']:11.1f}")
