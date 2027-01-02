"""Strand M2 light numerics (uncertified floats).
M(x,chi) = sum mu(n)chi_{-4}(n), L(x,chi) = sum lambda(n)chi_{-4}(n), x <= N.
Counts sign changes, max |.|/sqrt(x), and the same statistics after adding a
planted off-line-zero term 2 Re(c x^{rho0}/rho0) (O8-type model, not an exact
Moebius function of O8)."""
import numpy as np, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**7
# linear-ish sieve for mu and Omega parity
mu = np.ones(N+1, dtype=np.int8); lam = np.ones(N+1, dtype=np.int8)
isp = np.ones(N+1, dtype=bool); isp[:2] = False
for p in range(2, int(N**0.5)+1):
    if isp[p]:
        isp[p*p::p] = False
primes = np.nonzero(isp)[0]
for p in primes:
    mu[p::p] *= -1
    pp = p*p
    if pp <= N:
        mu[pp::pp] = 0
    q = p
    while q <= N:
        lam[q::q] *= -1
        q *= p
mu[0] = 0; lam[0] = 0
n = np.arange(N+1)
chi = np.where(n % 4 == 1, 1, np.where(n % 4 == 3, -1, 0)).astype(np.int8)
def stats(S, name):
    x = np.arange(1, N+1, dtype=np.float64)
    s = S[1:]
    nz = s[s != 0]
    sc = int(np.count_nonzero(np.diff(np.sign(nz)) != 0))
    r = np.abs(s)/np.sqrt(x)
    i = int(np.argmax(r[99:]))+100
    mx, mn = s.max(), s.min()
    frac_pos = float(np.mean(s > 0)); frac_neg = float(np.mean(s < 0))
    # sign changes per decade
    dec = []
    for k in range(1, int(np.log10(N))+1):
        a, b = 10**(k-1), 10**k
        seg = s[a-1:b]; seg = seg[seg != 0]
        dec.append(int(np.count_nonzero(np.diff(np.sign(seg)) != 0)))
    print(f"{name}: signchanges={sc} per-decade={dec} max|S|/sqrt(x) (x>=100)={r[99:].max():.4f} at x={i} "
          f"max={mx} min={mn} frac>0={frac_pos:.3f} frac<0={frac_neg:.3f}")
    return s
M = np.cumsum(mu.astype(np.int64)*chi); L = np.cumsum(lam.astype(np.int64)*chi)
s = stats(M, "M(x,chi-4)")
stats(L, "L(x,chi-4)")
# planted-zero model: add 2Re(c x^rho0/rho0), rho0=beta0+i gamma0
x = np.arange(0, N+1, dtype=np.float64); x[0] = 1.0
for beta0, gamma0, c in [(0.75, 5.0, 0.05), (0.6, 20.0, 0.2), (0.9, 3.0, 0.01)]:
    rho = complex(beta0, gamma0)
    term = 2*np.real(c*np.exp(rho*np.log(x))/rho)
    term[0] = 0
    Mp = np.rint(M + term).astype(np.int64)
    stats(Mp, f"M+planted(b={beta0},g={gamma0},c={c})")
    # growth ratio vs x^beta0 in last decade
    r = np.abs(Mp[N//10:])/x[N//10:]**beta0
    print(f"   max |M+planted|/x^b0 on [N/10,N] = {r.max():.4f}; max/sqrt(x) = {(np.abs(Mp[N//10:])/np.sqrt(x[N//10:])).max():.3f}")
