"""Run only section [4] of s1_check.py (O-FE and O8c), reusing its functions.

Sections [1]-[3] (FE checks, chi_-4, Davenport-Heilbronn) take about 45 min of wall time.
This driver reproduces the O-FE and O8c numbers on their own. Uncertified floats.
"""
import math
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import mpmath as mp  # noqa: E402

import s1_check as S  # noqa: E402


def o8c_fprime_root(guess=mp.mpc(0.39, 29.93)):
    """findroot for the O8c F' zero near the planted pair (locate() misses it on its grid)."""
    F = S.o8c_factory(S.o8c_setup())
    with mp.workdps(20):
        z = mp.findroot(lambda s: F(s, 1), guess)
        res = abs(F(z, 1))
    print(f"  O8c F' zero by findroot: {float(z.real):.6f}+{float(z.imag):.6f}i, |F'| = {float(res):.1e}, "
          f"distance to 0.25+30i = {float(abs(z - mp.mpc(0.25, 30))):.4f}")
    return z


def main():
    t0 = time.time()
    TT = 60.0
    dofe = lambda s: S.ofe(s, 1)
    print(f"[4] O-FE G = L(1+{S.P_OFE}^(b-s))(1+{S.P_OFE}^(1-b-s)), b={S.B_OFE}, 1 <= t <= {TT}")
    nlines = sum(1 for k in range(100) if 0 < (2 * k + 1) * math.pi / math.log(S.P_OFE) <= TT)
    print(f"  planted zeros on sigma = 1-b with 0<t<=T: {nlines}")
    S.report("zeros of G in 0<sigma<0.49", S.ofe, 0.0, 0.49, 1.0, TT)
    S.report("zeros of G' in 0<sigma<1/2 (Speiser)", dofe, 0.0, 0.5, 1.0, TT)
    S.report("zeros of G' in -5<sigma<0", dofe, -5.0, 0.0, 1.0, TT)

    r_true = S.o8c_setup()
    F = S.o8c_factory(r_true)
    dF = lambda s: F(s, 1)
    print(f"\n[4b] O8c: planted rho0 = {complex(S.RHO0)} and its FE/conj images; removed zeros at t = "
          f"{float(r_true[0].imag):.4f}, {float(r_true[1].imag):.4f}")
    for s in [mp.mpc(0.3, 7.7), mp.mpc(0.9, 23.4)]:
        a, b = S.Lam(F, 4, s), S.Lam(F, 4, 1 - s)
        print(f"  FE rel.err at {complex(s)}: {float(abs(a-b)/abs(a)):.1e}")
    S.report("zeros of F' in 0<sigma<0.45 (Speiser)", dF, 0.0, 0.45, 1.0, TT)
    r = S.locate(dF, 0.013, 0.5, 28.517, 31.5)
    print("  zeros of F' in [0.013,0.5]x[28.517,31.5]: " + ", ".join(f"{z.real:.6f}+{z.imag:.6f}i" for z in r))
    o8c_fprime_root()
    print(f"\nsection [4] wall time {time.time()-t0:.0f}s")


if __name__ == "__main__":
    if "--root-only" in sys.argv:
        o8c_fprime_root()
    else:
        main()
