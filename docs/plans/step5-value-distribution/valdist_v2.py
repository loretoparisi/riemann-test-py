# V2 light numerics (uncertified floats): Bohr-Jessen distribution of log L(sigma+it, chi_-4)
# vs random Euler product; Jensen function mean log|F|; small-value frequency L vs O-FE G.
import numpy as np, mpmath as mp, time, sys
mp.mp.dps = 15
rng = np.random.default_rng(20270102)
CHI = [0, 1, 0, -1]
p0, b0 = 3, 0.75   # O-FE planted prime and line
sys.path.insert(0,'/workspace/claude-loop/scripts-v2')
from fastL import Lchi4
def L(s): return Lchi4(complex(s))
def planted(s): return (1 + p0**(b0 - s)) * (1 + p0**(1 - b0 - s))
def sample_L(sig, n, T0=1000., T1=20000.):
    ts = rng.uniform(T0, T1, n)
    return ts, np.array([L(mp.mpc(sig, t)) for t in ts])
# random model
from sympy import primerange
P = np.array(list(primerange(3, 200000)), dtype=float)
chi = np.where(P % 4 == 1, 1.0, -1.0)
def rand_model(sig, n, planted_p=False):
    out = np.empty(n, complex); w = chi * P**(-sig)
    i3 = np.where(P == p0)[0][0]
    for a in range(0, n, 200):
        m = min(200, n - a)
        th = rng.uniform(0, 2*np.pi, (m, P.size)); X = np.exp(1j*th)
        lg = -np.log(1 - w*X).sum(1)
        v = np.exp(lg)
        if planted_p:
            x = X[:, i3]   # same X_p as the Euler factor at p0 (X_p ~ p^{-it})
            v = v * (1 + p0**(b0-sig)*x) * (1 + p0**(1-b0-sig)*x)
        out[a:a+m] = v
    return out
t0 = time.time()
res = {}
for sig, n in [(0.75, 40000), (0.7, 20000), (0.6, 20000), (0.9, 20000)]:
    ts, Lv = sample_L(sig, n)
    Gv = Lv * np.array([complex(planted(complex(sig, t))) for t in ts])
    R = rand_model(sig, 40000); RG = rand_model(sig, 40000, True)
    res[sig] = (Lv, Gv, R, RG)
    print(f"sigma={sig} n={n} time={time.time()-t0:.0f}s")
    lL, lR = np.log(np.abs(Lv)), np.log(np.abs(R))
    print(f"  mean log|L| = {lL.mean():+.4f} (se {lL.std()/np.sqrt(n):.4f}); random model {lR.mean():+.4f}; sd {lL.std():.4f} vs {lR.std():.4f}")
    lG, lRG = np.log(np.abs(Gv)), np.log(np.abs(RG))
    print(f"  mean log|G| = {lG.mean():+.4f} (se {lG.std()/np.sqrt(n):.4f}); model {lRG.mean():+.4f}; Jensen prediction max(0,(b0-sig)log p0) = {max(0,(b0-sig)*np.log(p0)):.4f}")
    # KS distance log|L| vs model, and arg L
    xs = np.sort(lL); F = np.searchsorted(np.sort(lR), xs)/lR.size
    print(f"  KS(log|L|, model) = {np.max(np.abs(F - np.arange(1, n+1)/n)):.4f}  (sqrt(1/n) ~ {1/np.sqrt(n):.4f})")
    qs = [0.01, 0.1, 0.5, 0.9, 0.99]
    print("  quantiles log|L|:", np.round(np.quantile(lL, qs), 3), " model:", np.round(np.quantile(lR, qs), 3))
    for eps in [0.3, 0.1, 0.03, 0.01, 0.003]:
        print(f"  eps={eps}: P(|L|<eps)={np.mean(np.abs(Lv)<eps):.5f} model={np.mean(np.abs(R)<eps):.5f} | P(|G|<eps)={np.mean(np.abs(Gv)<eps):.5f} model={np.mean(np.abs(RG)<eps):.5f}")
    sys.stdout.flush()
print(f"total {time.time()-t0:.0f}s")
