"""P3 checks (uncertified floats, float64 numpy + a few mpmath values).
theta_{chi_-4} = eta(it)^3, positivity, Mellin normalisation, positivity-only
zero-free rectangle, log-concavity of the even kernel, controls O-FE and DH.
Deterministic, a few seconds."""
import numpy as np
import mpmath as mp

PI = np.pi
U = np.linspace(-12, 12, 24001)          # u = log t grid; kernels decay double-exponentially
DU = U[1] - U[0]

def theta(t):
    """sum n chi_-4(n) e^{-pi n^2 t/4}; for t<1 use theta(t)=t^{-3/2} theta(1/t)."""
    t = np.asarray(t, float)
    tt = np.where(t < 1, 1 / t, t)
    n = np.arange(1, 40, 2)[:, None]
    s = (n * np.where(n % 4 == 1, 1, -1) * np.exp(-PI * n**2 * tt / 4)).sum(0)
    return np.where(t < 1, tt**1.5 * s, s)

def eta3(t):
    t = np.asarray(t, float)
    n = np.arange(1, 400)[:, None]
    return np.exp(-PI * t / 4) * np.prod((1 - np.exp(-2 * PI * n * t))**3, axis=0)

KAP = (np.sqrt(10 - 2 * np.sqrt(5)) - 2) / (np.sqrt(5) - 1)
A_DH = np.array([0, 1, KAP, -KAP, -1])

def theta_DH(t):
    """DH kernel sum n a(n) e^{-pi n^2 t/5}, a = Re((1-i kappa) chi_5) style real coefficients."""
    t = np.asarray(t, float)
    tt = np.where(t < 1, 1 / t, t)
    n = np.arange(1, 60)[:, None]
    s = (n * A_DH[n % 5] * np.exp(-PI * n**2 * tt / 5)).sum(0)
    return np.where(t < 1, tt**1.5 * s, s)

def theta_DH_direct(t):
    n = np.arange(1, 400)[:, None]
    return (n * A_DH[n % 5] * np.exp(-PI * n**2 * np.asarray(t, float) / 5)).sum(0)

def kernel(th):
    return th(np.exp(U)) * np.exp(0.75 * U)   # Phi(u); Lambda(1/2+z) = int Phi(u) e^{uz/2} du

def theta_OFE(p, b0):
    """kernel of p^s Lambda_G(s), G = L(s,chi_-4)(1+p^{b0-s})(1+p^{1-b0-s})."""
    c = p**b0 + p**(1 - b0)
    return lambda t: theta(t / p**2) / p + c * theta(t) + p**2 * theta(p**2 * t)

def Lam_quad(Phi, z):
    return np.sum(Phi * np.exp(U * z / 2)) * DU

def Lam_exact(s):
    s = mp.mpc(s)
    return complex((4 / mp.pi)**((s + 1) / 2) * mp.gamma((s + 1) / 2) * mp.dirichlet(s, [0, 1, 0, -1]))

def y_quad(Phi, x):
    """cos v >= 1 - v^2/2  =>  Re Lambda(1/2+x+iy) >= F - (y^2/2)F'' > 0 for |y| < sqrt(2F/F'')."""
    F = np.sum(Phi * np.cosh(U * x / 2)) * DU
    F2 = np.sum(Phi * U**2 * np.cosh(U * x / 2)) * DU / 4
    return np.sqrt(2 * F / F2)

def y_re(Phi, x, ymax=200.0):
    """first y>0 where Re Lambda(1/2+x+iy) = int Phi cosh(ux/2) cos(uy/2) du vanishes."""
    ys = np.arange(0, ymax, 0.01)
    w = Phi * np.cosh(U * x / 2)
    vals = np.array([np.sum(w * np.cos(U * y / 2)) for y in ys])
    k = np.argmax(vals <= 0)
    return ys[k] if k > 0 else np.inf

def max_logconc(Phi, umax):
    m = np.abs(U) <= umax
    m &= Phi > 1e-200
    g = np.log(Phi[m])
    return np.max(np.diff(g, 2)) / DU**2

def main():
    out = {}
    ts = np.array([0.2, 0.5, 1.0, 1.7, 3.0])
    out['rel err theta vs eta^3'] = np.max(np.abs(theta(ts) - eta3(ts)) / eta3(ts))
    tg = np.exp(np.linspace(-6, 6, 4001))
    out['max rel err theta vs eta^3 on t in [e^-3,e^3]'] = np.max(np.abs(theta(tg[1000:3001]) - eta3(tg[1000:3001])) / eta3(tg[1000:3001]))
    out['min theta(t) t in [e^-3,e^3] (>0)'] = theta(tg[1000:3001]).min()
    lt = np.log(theta(np.linspace(0.05, 20, 4000)))
    out['max d2/dt2 log theta (t in [.05,20]; <0 = log-concave)'] = np.max(np.diff(lt, 2))
    Phi = kernel(theta)
    out['Phi even: max|Phi(u)-Phi(-u)|/max'] = np.max(np.abs(Phi - Phi[::-1])) / Phi.max()
    errs = [abs(Lam_quad(Phi, s - 0.5) - Lam_exact(s)) / abs(Lam_exact(s)) for s in (0.5, 0.2, 0.5 + 3j, 0.8 + 4j)]
    out['Mellin rel err (no factor 1/2)'] = max(errs)
    out['Lambda(1/2)'] = Lam_quad(Phi, 0).real
    for x in (0.0, 0.25, 0.5):
        out[f'chi4 y_quad x={x}'] = y_quad(Phi, x)
        out[f'chi4 y_Re   x={x}'] = y_re(Phi, x)
    out['chi4 max (log Phi)'' |u|<=4'] = max_logconc(Phi, 4)
    # DH
    tt = np.array([1.3, 2.0, 3.0])
    out['DH FE err theta(1/t)-t^1.5 theta(t)'] = np.max(np.abs(theta_DH_direct(1 / tt) - tt**1.5 * theta_DH_direct(tt)))
    out['DH theta vs direct rel err t=0.5'] = abs(theta_DH(np.array([0.5]))[0] - theta_DH_direct(np.array([0.5]))[0]) / abs(theta_DH_direct(np.array([0.5]))[0])
    out['DH min theta(t) t in [e^-3,e^3]'] = theta_DH(tg[1000:3001]).min()
    out['DH min theta(t)/leading on [1,e^3]'] = np.min(theta_DH(tg[2000:3001]) / np.exp(-PI * tg[2000:3001] / 5))
    PhiD = kernel(theta_DH)
    out['DH y_quad x=0'] = y_quad(PhiD, 0)
    out['DH y_Re   x=0'] = y_re(PhiD, 0)
    out['DH max (log Phi)'' |u|<=4'] = max_logconc(PhiD, 4)
    for p in (3.0, 101.0):
        PhiO = kernel(theta_OFE(p, 0.75))
        out[f'OFE p={p:g} min Phi'] = PhiO.min()
        out[f'OFE p={p:g} y_quad x=0'] = y_quad(PhiO, 0)
        out[f'OFE p={p:g} y_Re x=0.25 (zero at y=pi/log p={PI/np.log(p):.4f})'] = y_re(PhiO, 0.25)
        out[f'OFE p={p:g} max (log Phi)'' |u|<=8'] = max_logconc(PhiO, 8)
    return out

if __name__ == '__main__':
    for k, v in main().items():
        print(f'{k:60s} {v:.8g}')
