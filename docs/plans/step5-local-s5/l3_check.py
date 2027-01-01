"""L3 float check (uncertified): per-prime positivity for O-FE vs L(s, chi_-4).

O-FE: G(s) = L(s,chi_-4) (1 + p^{b0-s})(1 + p^{1-b0-s}), p = 3, b0 = 0.8.
Local power sums at p: c_m = chi(p)^m - alpha^m - beta^m, alpha = -p^b0, beta = -p^(1-b0).
Planted zero height t0 = pi/log p.

1. dVP 3 + 4cos + cos2 combination at s = sigma + i t0, companion for 2t0 = principal mod 4:
   D(sigma) = -3 zeta'/zeta(sigma) - 4 Re G'/G(sigma + i t0) - Re L0'/L0(sigma + 2 i t0),
   L0(s) = zeta(s)(1 - 2^{-s}). Report the p = 3 local part (negative) and the total.
2. Rankin square local series at p: R_p(sigma) = sum_m |c_m|^2 p^{-m sigma} / m
   (diverges for sigma <= 2 b0 = 1.6 > 1): Landau pole in sigma > 1.
3. Same quantities for L(s, chi_-4) itself (c_m = chi(p)^m): local part >= 0, R_p bounded.
4. "No Kuenneth for zeros": |zeta| and |L(chi_-4)| at 1/2 + 2 i gamma_1(chi_-4) are not ~0.
Run: OMP_NUM_THREADS=1 /workspace/claude-loop/.venv/bin/python l3_check.py  (a few seconds)
"""
import mpmath as mp

mp.mp.dps = 30
p, b0 = 3, mp.mpf("0.8")
alpha, beta = -mp.mpf(p) ** b0, -mp.mpf(p) ** (1 - b0)
chi = lambda n: 0 if n % 2 == 0 else (1 if n % 4 == 1 else -1)
t0 = mp.pi / mp.log(p)


def c_ofe(m):
    return chi(p) ** m - alpha**m - beta**m


def c_chi(m):
    return mp.mpf(chi(p)) ** m


def local_dvp(cfun, sigma, t, M=200):
    """p-part of  sum Lambda(n) n^-sigma [3 + 4 Re(c n^{-it}) + Re(chi0 n^{-2it})]."""
    s = mp.mpf(0)
    for m in range(1, M + 1):
        w = mp.log(p) * mp.mpf(p) ** (-m * sigma)
        s += w * (3 + 4 * mp.re(cfun(m) * mp.expj(-m * t * mp.log(p))) + mp.cos(2 * m * t * mp.log(p)))
    return s


def Lchi(s, d=0):
    return mp.dirichlet(s, [0, 1, 0, -1], derivative=d)


def logderG(s):
    X = mp.mpf(p) ** (-s)
    P = (1 - alpha * X) * (1 - beta * X)
    dP = (-(alpha + beta) + 2 * alpha * beta * X) * (-mp.log(p) * X)
    return Lchi(s, 1) / Lchi(s) + dP / P


def logderL0(s):
    return mp.zeta(s, derivative=1) / mp.zeta(s) + mp.log(2) * 2 ** (-s) / (1 - 2 ** (-s))


def total_dvp(sigma, t, use_G):
    ld = logderG(sigma + 1j * t) if use_G else Lchi(sigma + 1j * t, 1) / Lchi(sigma + 1j * t)
    z = mp.zeta(sigma, derivative=1) / mp.zeta(sigma)
    return -3 * z - 4 * mp.re(ld) - mp.re(logderL0(sigma + 2j * t))


def rankin_local(cfun, sigma, M):
    return mp.nsum(lambda m: abs(cfun(int(m))) ** 2 * mp.mpf(p) ** (-m * sigma) / m, [1, M])


if __name__ == "__main__":
    print(f"O-FE p={p} b0={b0}: planted zero at {b0}+{mp.nstr(t0, 8)}i, |G|=",
          mp.nstr(abs(Lchi(b0 + 1j * t0) * (1 - alpha * p ** (-(b0 + 1j * t0))) * (1 - beta * p ** (-(b0 + 1j * t0)))), 3))
    print("m, c_m(O-FE), per-term dVP bracket at t0 (unitary would be >= 0):")
    for m in range(1, 6):
        br = 3 + 4 * mp.re(c_ofe(m) * mp.expj(-m * t0 * mp.log(p))) + mp.cos(2 * m * t0 * mp.log(p))
        print(f"  {m}  {mp.nstr(c_ofe(m), 6):>10}  {mp.nstr(br, 6)}")
    print("sigma | p-part(O-FE) | p-part(chi) | total D (O-FE) | total D (chi)")
    for sg in ["1.001", "1.01", "1.05", "1.2", "1.5", "1.55", "1.6", "2.0", "2.9", "3.0"]:
        sg = mp.mpf(sg)
        print(f"  {mp.nstr(sg, 4):>6} {mp.nstr(local_dvp(c_ofe, sg, t0), 6):>12} {mp.nstr(local_dvp(c_chi, sg, t0), 6):>10}"
              f" {mp.nstr(total_dvp(sg, t0, True), 6):>14} {mp.nstr(total_dvp(sg, t0, False), 6):>12}")
    r1 = mp.findroot(lambda x: total_dvp(x, t0, True), (mp.mpf("1.5"), mp.mpf("1.55")), solver="anderson")
    r2 = mp.findroot(lambda x: total_dvp(x, t0, True), (mp.mpf("2.8"), mp.mpf("2.9")), solver="anderson")
    print(f"total D (O-FE) < 0 on ({mp.nstr(r1, 5)}, {mp.nstr(r2, 5)}) (sign changes located by root finding)")
    print("Rankin-square local series at p (partial sums M=50,100,200); diverges iff sigma <= 2*b0 = 1.6:")
    for sg in ["1.7", "1.6", "1.5", "1.1"]:
        sg = mp.mpf(sg)
        vals = [mp.nstr(rankin_local(c_ofe, sg, M), 6) for M in (50, 100, 200)]
        print(f"  O-FE sigma={sg}: {vals};  chi: {mp.nstr(rankin_local(c_chi, sg, 200), 6)}")
    g1 = mp.mpf("6.020948904697596654")
    s2 = mp.mpf("0.5") + 2j * g1
    print("No Kuenneth for zeros: |zeta(1/2+2i g1)| =", mp.nstr(abs(mp.zeta(s2)), 6),
          " |L(1/2+2i g1, chi_-4)| =", mp.nstr(abs(Lchi(s2)), 6),
          " |L(1/2+i g1, chi_-4)| =", mp.nstr(abs(Lchi(mp.mpf('0.5') + 1j * g1)), 3))
