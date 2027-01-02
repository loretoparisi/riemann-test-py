# V4 light numerics (uncertified floats). a-points of L(s,chi_-4) and of the O-FE control in a rectangle
# sigma in [s1,s2], t in [T0,T0+H], via the argument principle; plus Bohr-Jessen random-model prediction.
import mpmath as mp, numpy as np, time, sys
mp.mp.dps = 15
chi = [0, 1, 0, -1]
def L(s): return mp.dirichlet(s, chi)
p, b0 = 3, 0.75
def E(s): return (1 + mp.power(p, b0 - s)) * (1 + mp.power(p, 1 - b0 - s))
CACHE = {}
def count(f, a, s1, s2, T0, H, h=0.02):
    # boundary: bottom, right, top, left (counterclockwise)
    pts = []
    n = int(round((s2 - s1) / h)) + 1
    m = int(round(H / h)) + 1
    pts += [mp.mpc(s1 + (s2 - s1) * k / (n - 1), T0) for k in range(n)]
    pts += [mp.mpc(s2, T0 + H * k / (m - 1)) for k in range(1, m)]
    pts += [mp.mpc(s2 - (s2 - s1) * k / (n - 1), T0 + H) for k in range(1, n)]
    pts += [mp.mpc(s1, T0 + H - H * k / (m - 1)) for k in range(1, m)]
    key = (s1, s2, T0, H, h)
    if key not in CACHE: CACHE[key] = (pts, [L(z) for z in pts])
    pts, Lv = CACHE[key]
    vals = [(l if f is L else l * E(z)) - a for z, l in zip(pts, Lv)]
    tot, mx = 0.0, 0.0
    for u, v in zip(vals, vals[1:] + vals[:1]):
        d = float(mp.arg(v / u)); tot += d; mx = max(mx, abs(d))
    return tot / (2 * np.pi), mx
def model_density(a, s1, s2, N=100000, P=2000, seed=1):
    # phi_a(sigma) = E log|Z_sigma - a|; a-point density per unit t = (phi_a'(s2) - phi_a'(s1)) / (2 pi)
    rng = np.random.default_rng(seed)
    ps = [q for q in range(3, P) if all(q % r for r in range(2, int(q**0.5) + 1))]
    th = rng.uniform(0, 2 * np.pi, (N, len(ps))).astype(np.float64)
    cs = np.array([chi[q % 4] for q in ps], float); lp = np.log(ps)
    def phi(sig):
        logZ = -np.log(1 - cs * np.exp(1j * th) * np.exp(-sig * lp)).sum(axis=1)
        return np.mean(np.log(np.abs(np.exp(logZ) - a)))
    e = 0.01
    d2 = (phi(s2 + e) - phi(s2 - e)) / (2 * e); d1 = (phi(s1 + e) - phi(s1 - e)) / (2 * e)
    return (d2 - d1) / (2 * np.pi)

s1,s2,T0,H=0.6,0.9,200.0,50.0
for a in [0.5,1.5]:
    c,mx=count(L,a,s1,s2,T0,H,h=0.005); print(f"refined h=0.005 L a={a}: {c:.3f} max step {mx:.2f}",flush=True)
G=lambda s: L(s)*E(s)
for a in [0,0.5]:
    c,mx=count(G,a,s1,s2,T0,H,h=0.005); print(f"refined h=0.005 O-FE a={a}: {c:.3f} max step {mx:.2f}",flush=True)
for a in [0.5,1.5]:
    print(f"random model (N=60000,P=2000) a={a}: density x H = {model_density(a,s1,s2,N=60000,P=2000,seed=2)*H:.2f}",flush=True)
