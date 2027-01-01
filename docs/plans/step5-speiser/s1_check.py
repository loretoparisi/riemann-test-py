"""S1 light numerics: zeros of L'(s, chi_-4), DH', O-FE', O8c' relative to Re s = 1/2.

Uncertified floats (mpmath, dps 15). Zero counts use the argument principle on rectangle
boundaries with adaptive subdivision (each step's arg increment kept below 0.4 rad).
A count is reported together with min |f| on the boundary as a sanity flag.

Usage: OMP_NUM_THREADS=1 python s1_check.py
"""
import math
import time

import mpmath as mp

mp.mp.dps = 15
T0 = time.time()

CHI4 = [0, 1, 0, -1]
I = 1j
CHI5 = [0, 1, I, -I, -1]       # chi mod 5 with chi(2) = i (odd: chi(-1) = chi(4) = -1)
CHI5B = [0, 1, -I, I, -1]      # conjugate character
KAPPA = (math.sqrt(10 - 2 * math.sqrt(5)) - 2) / (math.sqrt(5) - 1)   # tan(theta)


def L4(s, d=0):
    return mp.dirichlet(s, CHI4, d)


def dh(s, d=0):
    """Davenport-Heilbronn f(s) = ((1-i k)/2) L(s,chi) + ((1+i k)/2) L(s,chibar), k = tan theta."""
    return (1 - I * KAPPA) / 2 * mp.dirichlet(s, CHI5, d) + (1 + I * KAPPA) / 2 * mp.dirichlet(s, CHI5B, d)


def Lam(f, q, s):
    """Completed odd-character normalisation (q/pi)^{(s+1)/2} Gamma((s+1)/2) f(s)."""
    return (q / mp.pi) ** ((s + 1) / 2) * mp.gamma((s + 1) / 2) * f(s)


# ---- O-FE: G = L(s,chi_-4)(1 + p^{b-s})(1 + p^{1-b-s}) ----
P_OFE, B_OFE = 3, 0.75


def ofe(s, d=0):
    lp = math.log(P_OFE)
    a = 1 + P_OFE ** (B_OFE - s)
    b = 1 + P_OFE ** (1 - B_OFE - s)
    if d == 0:
        return L4(s) * a * b
    da = -lp * P_OFE ** (B_OFE - s)
    db = -lp * P_OFE ** (1 - B_OFE - s)
    return L4(s, 1) * a * b + L4(s) * (da * b + a * db)


# ---- O8c: planted FE-symmetric quadruple, removing two true on-line zeros ----
RHO0 = mp.mpc(0.75, 30.0)


def o8c_setup():
    # two true zeros of L(s,chi_-4) near t = 6.02 and 10.24 (found by findroot)
    g1 = mp.findroot(lambda t: L4(0.5 + 1j * t), 6.02).real
    g2 = mp.findroot(lambda t: L4(0.5 + 1j * t), 10.24).real
    return [mp.mpc(0.5, g1), mp.mpc(0.5, g2)]


def o8c_factory(r_true):
    num = [RHO0, 1 - mp.conj(RHO0), mp.conj(RHO0), 1 - RHO0]
    den = [r_true[0], mp.conj(r_true[0]), r_true[1], mp.conj(r_true[1])]

    def Q(s):
        v = mp.mpf(1)
        for a in num:
            v *= (s - a)
        for b in den:
            v /= (s - b)
        return v

    def dlogQ(s):
        return sum(1 / (s - a) for a in num) - sum(1 / (s - b) for b in den)

    def F(s, d=0):
        if d == 0:
            return L4(s) * Q(s)
        return (L4(s, 1) + L4(s) * dlogQ(s)) * Q(s)

    return F


# ---- argument principle ----
def winding(f, s0, s1, s2, s3, h=0.1):
    """Number of zeros of f inside the rectangle with corners s0->s1->s2->s3 (counterclockwise)."""
    corners = [s0, s1, s2, s3, s0]
    total = 0.0
    fmin = float("inf")
    nev = 0
    for a, b in zip(corners[:-1], corners[1:]):
        n = max(1, int(abs(b - a) / h))
        pts = [a + (b - a) * k / n for k in range(n + 1)]
        vals = [complex(f(p)) for p in pts]
        nev += len(pts)
        stack = list(zip(pts[:-1], pts[1:], vals[:-1], vals[1:]))
        while stack:
            za, zb, fa, fb = stack.pop()
            fmin = min(fmin, abs(fa), abs(fb))
            da = math.atan2((fb / fa).imag, (fb / fa).real)
            if abs(da) > 0.4 and abs(zb - za) > 1e-6:
                zm = (za + zb) / 2
                fm = complex(f(zm))
                nev += 1
                stack.append((za, zm, fa, fm))
                stack.append((zm, zb, fm, fb))
            else:
                total += da
    return total / (2 * math.pi), fmin, nev


def box(f, s_lo, s_hi, t_lo, t_hi, h=0.1):
    return winding(f, complex(s_lo, t_lo), complex(s_hi, t_lo), complex(s_hi, t_hi), complex(s_lo, t_hi), h)


def report(name, f, s_lo, s_hi, t_lo, t_hi, h=0.1):
    w, fmin, nev = box(f, s_lo, s_hi, t_lo, t_hi, h)
    print(f"  {name:38s} box sigma[{s_lo},{s_hi}] t[{t_lo},{t_hi}]: winding = {w:+.4f}  "
          f"(min|f| on boundary {fmin:.2e}, {nev} evals, {time.time()-T0:.0f}s)", flush=True)
    return round(w)


def locate(fd, s_lo, s_hi, t_lo, t_hi, ds=0.05, dt=0.1):
    """Grid minimum of |fd| then findroot; returns list of roots in the box."""
    best = []
    ns, nt = int((s_hi - s_lo) / ds) + 1, int((t_hi - t_lo) / dt) + 1
    grid = [[abs(fd(complex(s_lo + i * ds, t_lo + j * dt))) for j in range(nt)] for i in range(ns)]
    for i in range(ns):
        for j in range(nt):
            v = grid[i][j]
            nb = [grid[a][b] for a in (i - 1, i, i + 1) for b in (j - 1, j, j + 1)
                  if 0 <= a < ns and 0 <= b < nt and (a, b) != (i, j)]
            if all(v <= u for u in nb):
                best.append(complex(s_lo + i * ds, t_lo + j * dt))
    roots = []
    for z0 in best:
        try:
            r = complex(mp.findroot(fd, mp.mpc(z0)))
        except Exception:
            continue
        if s_lo - 0.05 <= r.real <= s_hi + 0.05 and t_lo - 0.1 <= r.imag <= t_hi + 0.1 \
                and all(abs(r - q) > 1e-6 for q in roots):
            roots.append(r)
    return roots


def main():
    print("S1 Speiser / Levinson-Montgomery light numerics (uncertified floats)")
    print(f"kappa = tan theta = {KAPPA:.12f}")

    # ---------- 1. FE checks ----------
    print("\n[1] functional equation checks, |Lam(s) - Lam(1-s)| / |Lam(s)|")
    for s in [mp.mpc(0.3, 7.1), mp.mpc(0.9, 23.4), mp.mpc(-0.4, 85.0)]:
        a, b = Lam(L4, 4, s), Lam(L4, 4, 1 - s)
        c, d = Lam(dh, 5, s), Lam(dh, 5, 1 - s)
        print(f"  s={complex(s)}: chi_-4 rel.err {float(abs(a-b)/abs(a)):.1e};  DH rel.err {float(abs(c-d)/abs(c)):.1e}")
    # O-FE: conductor 4 p^2, same gamma factor
    for s in [mp.mpc(0.3, 7.1), mp.mpc(0.9, 23.4)]:
        a, b = Lam(ofe, 4 * P_OFE ** 2, s), Lam(ofe, 4 * P_OFE ** 2, 1 - s)
        print(f"  O-FE s={complex(s)}: rel.err {float(abs(a-b)/abs(a)):.1e}")

    # sign of Re L'/L on the critical line = (1/2) Re Delta'/Delta (odd, conductor q)
    for q in (4, 5):  # q = 36 (O-FE): log(q/pi) > -Re psi(3/4), so t* = 0
        g = lambda t: -mp.log(q / mp.pi) - mp.re(mp.digamma(mp.mpf(3) / 4 + 1j * t / 2))
        ts = mp.findroot(g, 2.0)
        print(f"  q={q}: (1/2)Re Delta'/Delta(1/2+it) < 0 exactly for t > t* = {float(ts):.4f}")

    dl4 = lambda s: L4(s, 1)
    ddh = lambda s: dh(s, 1)
    dofe = lambda s: ofe(s, 1)

    # ---------- 2. L(s,chi_-4) and L' ----------
    TT = 60.0
    print(f"\n[2] L(s,chi_-4), L'(s,chi_-4), 1 <= t <= {TT}")
    nL = report("N_L (zeros of L)", L4, -0.5, 1.5, 1.0, TT)
    nLs = report("zeros of L in 0<sigma<0.49", L4, 0.0, 0.49, 1.0, TT)
    nR = report("zeros of L' in 1/2<sigma<5", dl4, 0.5, 5.0, 1.0, TT)
    nS = report("zeros of L' in 0<sigma<1/2 (Speiser)", dl4, 0.0, 0.5, 1.0, TT)
    nN = report("zeros of L' in -5<sigma<0", dl4, -5.0, 0.0, 1.0, TT)
    nLow = report("zeros of L' low box", dl4, -5.0, 5.0, 0.01, 1.0, h=0.05)
    pred = nL - TT / (2 * math.pi) * math.log(3)
    print(f"  Berndt-type prediction N_L - (T/2pi) log 3 = {pred:.2f}  vs  N_L'(right) = {nR}")
    # real zeros of L' in (-5, 5)
    rz = []
    xs = [-5 + 0.01 * k for k in range(1001)]
    vals = [float(mp.re(L4(x, 1))) for x in xs]
    for x0, x1, v0, v1 in zip(xs, xs[1:], vals, vals[1:]):
        if v0 * v1 < 0:
            rz.append(float(mp.findroot(lambda x: mp.re(L4(x, 1)), (x0 + x1) / 2)))
    print(f"  real zeros of L' in (-5,5): {[round(r, 6) for r in rz]}")
    # first few zeros of L' right of the line
    few = locate(dl4, 0.5, 2.0, 1.0, 20.0)
    print("  zeros of L' in [0.5,2]x[1,20]: " + ", ".join(f"{z.real:.6f}+{z.imag:.6f}i" for z in sorted(few, key=lambda z: z.imag)))

    # ---------- 3. DH and DH' ----------
    TD = 90.0
    print(f"\n[3] Davenport-Heilbronn f and f', 1 <= t <= {TD}")
    rho = complex(mp.findroot(dh, mp.mpc(0.808, 85.699)))
    rhor = complex(mp.findroot(dh, mp.mpc(0.192, 85.699)))
    print(f"  off-line zero of f: {rho.real:.6f}+{rho.imag:.6f}i ; reflected zero: {rhor.real:.6f}+{rhor.imag:.6f}i")
    report("zeros of f in 0<sigma<0.49", dh, 0.0, 0.49, 1.0, TD)
    report("zeros of f in 0.51<sigma<1", dh, 0.51, 1.0, 1.0, TD)
    nDS = report("zeros of f' in 0<sigma<1/2 (Speiser)", ddh, 0.0, 0.5, 1.0, TD)
    report("zeros of f' in -5<sigma<0", ddh, -5.0, 0.0, 1.0, TD)
    r = locate(ddh, 0.0, 0.5, 84.0, 87.5)
    print("  zeros of f' in [0,0.5]x[84,87.5]: " + ", ".join(f"{z.real:.6f}+{z.imag:.6f}i" for z in r))
    for z in r:
        print(f"    distance to reflected zero 1-conj(rho): {abs(z - rhor):.4f}")
    rr = locate(ddh, 0.5, 1.2, 84.0, 87.5)
    print("  zeros of f' in [0.5,1.2]x[84,87.5]: " + ", ".join(f"{z.real:.6f}+{z.imag:.6f}i" for z in rr))

    # ---------- 4. O-FE and O8c ----------
    print(f"\n[4] O-FE G = L(1+{P_OFE}^(b-s))(1+{P_OFE}^(1-b-s)), b={B_OFE}, 1 <= t <= {TT}")
    nlines = sum(1 for k in range(100) if 0 < (2 * k + 1) * math.pi / math.log(P_OFE) <= TT)
    print(f"  planted zeros on sigma = 1-b with 0<t<=T: {nlines}")
    report("zeros of G in 0<sigma<0.49", ofe, 0.0, 0.49, 1.0, TT)
    report("zeros of G' in 0<sigma<1/2 (Speiser)", dofe, 0.0, 0.5, 1.0, TT)
    report("zeros of G' in -5<sigma<0", dofe, -5.0, 0.0, 1.0, TT)

    r_true = o8c_setup()
    F = o8c_factory(r_true)
    dF = lambda s: F(s, 1)
    print(f"\n[4b] O8c: planted rho0 = {complex(RHO0)} and its FE/conj images; removed zeros at t = "
          f"{float(r_true[0].imag):.4f}, {float(r_true[1].imag):.4f}")
    for s in [mp.mpc(0.3, 7.7), mp.mpc(0.9, 23.4)]:
        a, b = Lam(F, 4, s), Lam(F, 4, 1 - s)
        print(f"  FE rel.err at {complex(s)}: {float(abs(a-b)/abs(a)):.1e}")
    report("zeros of F' in 0<sigma<0.45 (Speiser)", dF, 0.0, 0.45, 1.0, TT)
    r = locate(dF, 0.013, 0.5, 28.517, 31.5)  # grid offset avoids the planted zero 0.25+30i exactly
    print("  zeros of F' in [0.013,0.5]x[28.517,31.5]: " + ", ".join(f"{z.real:.6f}+{z.imag:.6f}i" for z in r))

    print(f"\ntotal wall time {time.time()-T0:.0f}s")


if __name__ == "__main__":
    main()
