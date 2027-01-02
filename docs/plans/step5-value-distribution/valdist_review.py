import mpmath as mp, numpy as np, time
mp.mp.dps = 20
t0=time.time()
# 1. DH zero (independent: mpmath.dirichlet, chi mod 5 with chi(2)=i)
chi = [0, 1, 1j, -1j, -1]          # chi(0..4): chi(1)=1, chi(2)=i, chi(3)=-i, chi(4)=-1
chib = [0, 1, -1j, 1j, -1]
s5 = mp.sqrt(5)
kappa = (mp.sqrt(10-2*s5)-2)/(s5-1)
def dh(s):
    return 0.5*(1-1j*kappa)*mp.dirichlet(s, chi) + 0.5*(1+1j*kappa)*mp.dirichlet(s, chib)
rho0 = mp.mpc('0.808517182', '85.699348485')
print("kappa", kappa)
print("|DH(rho_claimed)|", abs(dh(rho0)))
rho = mp.findroot(dh, rho0)
print("refined DH zero", rho, "|DH|", abs(dh(rho)))
print("|L5|,|L5b| at rho", abs(mp.dirichlet(rho,chi)), abs(mp.dirichlet(rho,chib)))
# FE check for DH: Lambda(s)=(5/pi)^{s/2} Gamma((s+1)/2) f(s)  (odd characters)
for s in [mp.mpc(0.8,5.3), mp.mpc(0.3,40.1)]:
    lam = lambda w: (5/mp.pi)**(w/2)*mp.gamma((w+1)/2)*dh(w)
    print("DH FE residual", s, abs(lam(s)-lam(1-s))/abs(lam(s)))
# 3. V3 |F| range
for sig in [0.6, 0.75, 0.8]:
    p, b = 3.0, 0.8
    a = abs(1-p**(b-sig))*abs(1-p**(1-b-sig)); A = (1+p**(b-sig))*(1+p**(1-b-sig))
    tt = np.linspace(1, 200, 8001)
    F = np.abs((1+p**(b-sig-1j*tt))*(1+p**(1-b-sig-1j*tt)))
    print(f"V3 sigma={sig}: a={a:.5f} A={A:.5f}  grid min={F.min():.5f} max={F.max():.5f}")
    # exhaustive check over a full period of the phase
    th = np.linspace(0, 2*np.pi, 200001)
    Fth = np.abs((1+p**(b-sig)*np.exp(-1j*th))*(1+p**(1-b-sig)*np.exp(-1j*th)))
    print(f"   full-phase min={Fth.min():.6f} max={Fth.max():.6f}")
print("time", time.time()-t0, flush=True)
# 2. O-FE Jensen mean, p=5, b0=0.7, sigma=0.6
chi4 = [0, 1, 0, -1]
p, b0, sig = 5, 0.7, 0.6
def G(s):
    return mp.dirichlet(s, chi4)*(1+mp.power(p, b0-s))*(1+mp.power(p, 1-b0-s))
print("L(0.6,chi4)>0:", mp.dirichlet(0.6, chi4))
xg, wg = np.polynomial.legendre.leggauss(16)
mp.mp.dps = 15
for T in [100, 300, 500]:
    tot = 0.0
    edges = np.arange(0, T+1e-9, 0.5)
    for lo, hi in zip(edges[:-1], edges[1:]):
        m, h = (lo+hi)/2, (hi-lo)/2
        for x, w in zip(xg, wg):
            tot += w*h*float(mp.log(abs(G(mp.mpc(sig, m+h*x)))))
    print(f"O-FE Jensen mean T={T}: {tot/T:.5f}  target (b0-sig)log5={(b0-sig)*np.log(5):.5f}  time {time.time()-t0:.0f}s", flush=True)
