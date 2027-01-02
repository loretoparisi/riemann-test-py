# V1 toy: O-FE factor E(s)=(1+p^{b-s})(1+p^{1-b-s}) is exactly periodic in t (period 2pi/log p);
# G = L(s,chi_-4) E(s). Uncertified floats.
import mpmath as mp, numpy as np
mp.mp.dps = 15
p, b = 3, 0.8
lp = mp.log(p)
E = lambda s: (1 + mp.power(p, b - s))*(1 + mp.power(p, 1 - b - s))
L = lambda s: mp.dirichlet(s, [0, 1, 0, -1])
G = lambda s: L(s)*E(s)
rho = mp.mpc(b, mp.pi/lp)             # planted zero of E (p^{b-s} = -1)
print("planted zero rho* =", rho, " |G(rho*+2pi i k/log p)| for k=0,10,100:",
      [float(abs(G(rho + 2j*mp.pi*k/lp))) for k in (0, 10, 100)])
# E-recurrence density on disk K = {|s-rho*| <= r}: fraction of tau in [0,T] with max_K |E(s+i tau)-E(s)| < eps
r, eps = 0.05, 0.1
pts = [rho + r*mp.exp(2j*mp.pi*j/16) for j in range(16)]
taus = np.linspace(0, 500, 50001)
ok = 0
for t in taus:
    if max(abs(E(s + 1j*t) - E(s)) for s in pts) < eps: ok += 1
print(f"E-recurrence density (r={r}, eps={eps}): {ok/len(taus):.4f}")
# G-recurrence on the lattice tau_k = 2 pi k/log p (E recurs exactly): relative error is L's self-approximation error
best = []
for k in range(1, 401):
    t = 2*mp.pi*k/lp
    num = max(abs(G(s + 1j*t) - G(s)) for s in pts[::2])
    den = max(abs(G(s)) for s in pts[::2])
    best.append((float(num/den), k))
best.sort()
print("best relative max_K |G(s+i tau_k)-G(s)|/max_K|G| over k<=400:", best[:5])
print("median:", best[len(best)//2])
