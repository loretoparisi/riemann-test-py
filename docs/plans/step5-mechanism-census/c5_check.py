"""Strand c5 numerical checks (light, deterministic, < 30 s). Uncertified floats (mpmath).

1. Polya-type first-term approximant  A_c(s) = L0(s) + L0(1-s),  L0(s) = c^((s+1)/2) Gamma((s+1)/2),
   i.e. the Mellin transform of the symmetrised n = 1 theta term for an odd character of "conductor" c*pi.
   In the box Re s in [-0.9, 1.9], Im s in [1, T] (no poles there: poles only on the real axis)
   the argument-principle zero count equals the number of sign changes of A_c on Re s = 1/2,
   i.e. all zeros in the box are on the line, for c = 4/pi (chi_-4), 5/pi (DH, odd chars mod 5)
   and 36/pi (O-FE first term, conductor 4p^2 with p = 3).  So this approximant does not separate DH / O-FE.
2. The O-FE kernel factor Q(z) = 2(cos(a z) + cosh(delta a)) is the Fourier transform of the three-point
   measure delta_{-a} + 2cosh(delta a) delta_0 + delta_a; it vanishes at z = pi/a + i delta (non-real),
   and 2 alpha cos(a z) + beta is real-rooted iff beta <= 2 alpha (here beta/2alpha = cosh(delta a) > 1).
3. Taylor sections of the Laguerre-Polya function cos(sqrt x) = sum (-x)^k/(2k)! are not all real-rooted,
   and Hutchinson's ratio q_k = a_k^2/(a_{k-1} a_{k+1}) tends to 1 < 4: section real-rootedness is not
   inherited from LP membership, so it carries no zero information.
"""
import math

import mpmath as mp

mp.mp.dps = 30


def L0(s, c):
    return mp.power(c, (s + 1) / 2) * mp.gamma((s + 1) / 2)


def A(s, c):
    return L0(s, c) + L0(1 - s, c)


def _phase_change(f, pts):
    tot = mp.mpf(0)
    prev = f(pts[0])
    for z in pts[1:]:
        cur = f(z)
        d = mp.arg(cur / prev)
        tot += d
        prev = cur
    return tot


def zeros_in_box(c, t0=1.0, t1=30.0, x0=-0.9, x1=1.9, n=600):
    f = lambda s: A(s, c)
    corners = [mp.mpc(x0, t0), mp.mpc(x1, t0), mp.mpc(x1, t1), mp.mpc(x0, t1), mp.mpc(x0, t0)]
    pts = []
    for a, b in zip(corners[:-1], corners[1:]):
        m = n if abs(b - a) > 5 else n // 4
        pts += [a + (b - a) * k / m for k in range(m)]
    pts.append(corners[-1])
    return int(mp.nint(_phase_change(f, pts) / (2 * mp.pi)))


def line_sign_changes(c, t0=1.0, t1=30.0, n=3000):
    cnt = 0
    prev = mp.re(A(mp.mpc(0.5, t0), c))
    for k in range(1, n + 1):
        t = t0 + (t1 - t0) * k / n
        cur = mp.re(A(mp.mpc(0.5, t), c))
        if cur * prev < 0:
            cnt += 1
        prev = cur
    return cnt


def check_polya_first_term():
    out = {}
    for name, c in [("chi4", 4 / mp.pi), ("DH", 5 / mp.pi), ("OFE_p3", 36 / mp.pi)]:
        zb, zl = zeros_in_box(c), line_sign_changes(c)
        assert zb == zl and zb > 0, (name, zb, zl)
        out[name] = zb
    return out


def check_ofe_three_point(p=5, b0=0.8):
    a, d = mp.log(p), mp.mpf(b0) - mp.mpf(1) / 2
    z = mp.mpc(mp.pi / a, d)
    Q = 2 * (mp.cos(a * z) + mp.cosh(d * a))
    assert abs(Q) < 1e-20
    assert mp.cosh(d * a) > 1
    return float(abs(Q))


def check_sections(nmax=14):
    nonreal_degrees = []
    for n in range(2, nmax + 1):
        coeffs = [mp.mpf(-1) ** k / mp.factorial(2 * k) for k in range(n, -1, -1)]
        roots = mp.polyroots(coeffs, maxsteps=200, extraprec=200)
        if any(abs(mp.im(r)) > 1e-10 * (1 + abs(r)) for r in roots):
            nonreal_degrees.append(n)
    assert nonreal_degrees, "expected some section with non-real zeros"
    q = [(1 / math.factorial(2 * k)) ** 2 / (1 / math.factorial(2 * k - 2) / math.factorial(2 * k + 2))
         for k in range(1, 30)]
    assert q[-1] < 1.2 and all(x < 4 for x in q[1:])
    return nonreal_degrees


if __name__ == "__main__":
    print("first-term approximant zeros (box == line):", check_polya_first_term())
    print("O-FE three-point |Q| at non-real point:", check_ofe_three_point())
    print("cos(sqrt x) section degrees with non-real zeros:", check_sections())
