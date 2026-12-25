"""Command line: python -m riemann_lab {report,extended,ramanujan,majorana,hlr,combined,majorana-hp,majorana-reg,majorana-ct,majorana-cl,converse,uncond,endpoint,zfr,zeta-u4,zeta-s32,s4-track1,s4-track3-pick,s4-track3-kernels,lean,plots,verify,turing} ..."""
from __future__ import annotations

import argparse
import time

from . import criteria, explicit_formula, primes, rmt, toy_trace, zeros


def report(quick: bool = False):
    t0 = time.time()
    N = 10**5 if quick else 10**6
    print("== riemann-lab report: numerical checks of RH and its equivalents ==\n")
    rep, z = zeros.verify_window(100, 1000 if quick else 5000)
    print("[zeros]   ", rep)
    print("[gram]    ", zeros.gram_law_stats(0, 1000))
    print("[primes]  ", primes.check_schoenfeld(N))
    r = criteria.robin_bruteforce(N)
    print(f"[robin]    n in (5040, {N}]: holds={r['holds']}, max ratio {r['max_ratio']:.6f} at n={r['argmax_n']} (e^γ={r['e_gamma']:.6f})")
    ca = criteria.robin_at_ca(2000 if quick else 20000)
    print(f"[robin-CA] {ca['count']} colossally abundant n up to 10^{ca['log10_n_max']:.0f}: holds={ca['holds']}, max ratio {ca['max_ratio']:.7f}")
    lg = criteria.lagarias_bruteforce(N)
    print(f"[lagarias] n <= {N}: holds={lg['holds']}")
    m = criteria.mertens_summary(N)
    print(f"[mertens]  x <= {N}: max |M(x)|/sqrt(x) = {m['max_abs_M_over_sqrt_x']:.4f} at x={m['at_x']}")
    lam = criteria.li_coefficients(20)
    print(f"[li]       lambda_1..20 all positive: {(lam > 0).all()}  (lambda_1 = {lam[0]:.12f})")
    first = zeros.first_zeros(60)
    print("[explicit] Weil/Guinand formula, Gaussian test function at r0=20:\n" +
          "\n".join("           " + line for line in str(explicit_formula.check(first, 20.0, 1.0)).splitlines()))
    print("[toy]      Masullo toy trace (spectral vs geometric):", toy_trace.demo(7.0, 0.6, 0.8))
    if not quick:
        _, zz = zeros.verify_window(1e5, 1.02e5)
        print("[gue]      KS distance of spacings near t=1e5:", rmt.ks_distances(rmt.spacings(zz)))
    print(f"\ndone in {time.time() - t0:.1f}s")


def main(argv=None):
    p = argparse.ArgumentParser(prog="riemann_lab")
    sub = p.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("report", help="run every check and print a summary")
    r.add_argument("--quick", action="store_true")
    pl = sub.add_parser("plots", help="write the example figures")
    pl.add_argument("--out", default="plots")
    e = sub.add_parser("extended", help="Turing, de Bruijn-Newman, Nyman-Beurling, Weil, rigorous Li, Riesz, Redheffer")
    e.add_argument("--quick", action="store_true")
    e.add_argument("--only", nargs="*", help="subset, e.g. turing de_bruijn_newman nyman_beurling weil li_rigorous riesz redheffer")
    rm = sub.add_parser("ramanujan", help="Ramanujan x Masullo: Master Theorem, Hardy-Littlewood-Ramanujan, Dirichlet L zeros, tau")
    rm.add_argument("--quick", action="store_true")
    rm.add_argument("--only", nargs="*", help="subset, e.g. rmt_mellin hardy_littlewood_ramanujan hecke_zeros "
                    "hecke_explicit_formula zero_multiplicities euler_products ramanujan_robin ramanujan_tau")
    mj = sub.add_parser("majorana", help="Majorana x Masullo: infinite-component tower, discrete series = Hardy-Sobolev "
                        "lines, local RH, Xi expansion, stars of Jensen polynomials, BdG vs quadratic L, Thomas-Fermi, "
                        "Norton-Sakuma algebras and moonshine")
    mj.add_argument("--quick", action="store_true")
    mj.add_argument("--only", nargs="*", help="subset, e.g. majorana_tower discrete_series_hardy_sobolev "
                    "local_rh_majorana_basis xi_discrete_series_expansion majorana_stars_jensen "
                    "majorana_random_matrices_quadratic_L majorana_thomas_fermi majorana_algebras_moonshine")
    hl = sub.add_parser("hlr", help="Hardy-Littlewood-Ramanujan reformulation of GRH: Mellin strip, Hardy's hypothesis "
                        "at the edge, Moebius sums to 1e11, alpha beta = pi/q, amplitude, off-line-zero sensitivity")
    hl.add_argument("--quick", action="store_true")
    hl.add_argument("--only", nargs="*", help="subset, e.g. mellin_strip hardy_hypothesis_edge moebius_large_x "
                    "reciprocity amplitude sensitivity")
    cb = sub.add_parser("combined", help="Ramanujan + Majorana + Masullo: one norm four ways (line norm, D+_alpha, "
                        "Mellin side), blow-up at the critical line, off-line-zero control")
    cb.add_argument("--quick", action="store_true")
    cb.add_argument("--only", nargs="*", help="subset, e.g. line_norm majorana_holomorphic critical_blowup "
                    "off_line_control visibility")
    mh = sub.add_parser("majorana-hp", help="Majorana's infinite-component tower as a Hilbert-Polya frame: oscillator "
                        "singleton, boost spectral measure, combined norm as a tower sum, zeros as point spectrum, "
                        "off-line-zero control")
    mh.add_argument("--quick", action="store_true")
    mh.add_argument("--only", nargs="*", help="subset, e.g. oscillator_singleton boost_spectral_measure tower_norm "
                    "boost_point_spectrum off_line_control")
    mr = sub.add_parser("majorana-reg", help="Majorana regularisation of the combined norm: tower cut-off and Tikhonov "
                        "on the boost, with an off-line-zero model; is the regularised criterion still GRH?")
    mr.add_argument("--quick", action="store_true")
    mr.add_argument("--only", nargs="*", help="subset, e.g. tower_coefficients tower_cutoff_true tower_cutoff_offline "
                    "tikhonov_critical verdict")
    mc = sub.add_parser("majorana-ct", help="Majorana counterterm at a fixed cutoff: Delta_T = N_T - C(alpha), C read off L "
                        "on Re w = 2alpha - 1; sign test for off-line zeros (Lean: grh_iff_counterterm)")
    mc.add_argument("--quick", action="store_true")
    mc.add_argument("--only", nargs="*", help="subset, e.g. counterterm_plancherel cutoff_true_below cutoff_offline_sign "
                    "tower_counterterm verdict")
    cl = sub.add_parser("majorana-cl", help="Majorana tower cutoff law: C(alpha) - S_n ~ (B_chi/h)(2n)^(-2h), corrected and "
                        "Richardson excess for off-line models, (alpha - 3/4) C(alpha) -> B_chi")
    cl.add_argument("--quick", action="store_true")
    cl.add_argument("--only", nargs="*", help="subset, e.g. tower_coeffs cutoff_law corrected_detect richardson_free "
                    "counterterm_blowup verdict")
    cv = sub.add_parser("converse", help="Step 1 converse on a planted off-line zero: D = L(chi_-4)(1 - 2^beta0 2^-w), "
                        "M_D ~ c x^(-(1-beta0)/2), norm divergent exactly for alpha <= (1+beta0)/2, tower, DH Mellin side")
    cv.add_argument("--quick", action="store_true")
    cv.add_argument("--only", nargs="*", help="subset, e.g. identity leading_coeff slopes threshold convergence tower "
                    "dh_mellin verdict")
    un = sub.add_parser("uncond", help="Step 2 U1 unconditional statements: M_chi -> 0 vs the zero expansion to 1e11, "
                        "tail int_1^oo |M|^2 x^(1-2alpha) for alpha > 1, divergence at 0 for alpha >= 1, planted-zero rate")
    un.add_argument("--quick", action="store_true")
    un.add_argument("--only", nargs="*", help="subset, e.g. decay tail zero_end planted verdict")
    ep = sub.add_parser("endpoint", help="Step 2 alpha = 1 endpoint: int_0^oo |f_chi|^2 dx/x = C(1) = (1/2pi) int |H(it)|^2 dt "
                        "(no GRH), Parseval in Majorana's tower at alpha = 1, size of 1/L(1 + it)")
    ep.add_argument("--quick", action="store_true")
    ep.add_argument("--only", nargs="*", help="subset, e.g. mellin x_side tower inv_L_bound verdict")
    zf = sub.add_parser("zfr", help="Step 2 U3 decay from the zero-free region: the region R(c), the shifted Mellin "
                        "contour |f_chi(x)| <= B(x) with T = sqrt(log x), decay shape, N_alpha bound shape for alpha < 1, "
                        "and the steps of the Lean proof of the region (3-4-1 for -L'/L, 1/L and L'/L << log t)")
    zf.add_argument("--quick", action="store_true")
    zf.add_argument("--only", nargs="*", help="subset, e.g. region contour shape n_alpha proof verdict")
    zu = sub.add_parser("zeta-u4", help="Step 2 U4 zeta case: H = Gamma(s)/zeta(1-2s) analytic at 0 (= -2), Mellin identity, "
                        "x^(1/4)|M_zeta| bounded to 1e11, norms on (3/4, 1) = line integrals and the blow-up at 3/4, "
                        "planted zero threshold; writes results/zeta_u4_report.txt")
    zu.add_argument("--quick", action="store_true")
    zu.add_argument("--only", nargs="*", help="subset, e.g. analytic mellin rh-signature norms planted verdict")
    zs = sub.add_parser("zeta-s32", help="Step 3 S3.2 zeta parity: |1/Z1| on 1 <= Re w <= 3, endpoint Plancherel "
                        "int |M_zeta|^2 dx/x = C_zeta(1), tower Parseval at alpha = 1 and bounded tower on (3/4, 1), "
                        "zero-free region for zeta, exp(-c' sqrt(log x)) decay and truncated norms; "
                        "writes results/zeta_s32_report.txt")
    zs.add_argument("--quick", action="store_true")
    zs.add_argument("--only", nargs="*", help="subset, e.g. inv-zeta1 endpoint tower region decay verdict")
    s4 = sub.add_parser("s4-track1", help="Step 4 Track 1: stored S3.4 tower tail exponents vs e*(alpha) = 2alpha - 1 - "
                        "Theta (Theta = 1/2 true L, beta planted); writes results/s4_track1.json")
    s4.add_argument("--no-lead", action="store_true", help="stored fits only, no closed-form finite-n diagnosis")
    t3 = sub.add_parser("s4-track3-pick", help="Step 4 Track 3: Pick matrices C((a_j+a_k)/2) of the counterterm on u-grid "
                        "node sets for the 12 S3.4 characters and planted / moved-pair controls, complete-monotonicity "
                        "signs, minimal detectable beta0 - 1/2, Gram vs Pick; writes results/s4_track3/pick_campaign.json "
                        "and results/s4_track3_pick_report.txt")
    t3.add_argument("--quick", action="store_true", help="small grids (minutes)")
    t3.add_argument("--procs", type=int, default=None, help="worker processes (default min(4, cpu count))")
    s43 = sub.add_parser("s4-track3-kernels", help="Step 4 Track 3: second-kernel candidates K1 (one-sided x^(1/4) bound), "
                         "K1' (Pick form), K2 (P - P^T), K3 (negative-eigenvalue count) on true L and planted controls; "
                         "writes results/s4_track3/kernels.json and results/s4_track3_kernels_report.txt")
    s43.add_argument("--quick", action="store_true")
    ln = sub.add_parser("lean", help="Lean 4 + Mathlib: build lean/, audit axioms (proved vs sorry), numeric cross-check")
    ln.add_argument("--skip-build", action="store_true")
    ln.add_argument("--skip-numerics", action="store_true")
    v = sub.add_parser("verify", help="Turing-style check that all zeros in (T1,T2] are on the line")
    v.add_argument("T1", type=float)
    v.add_argument("T2", type=float)
    tu = sub.add_parser("turing", help="Turing's method: N(T) at both ends from the S(t) integral bound, no argument principle")
    tu.add_argument("T1", type=float)
    tu.add_argument("T2", type=float)
    a = p.parse_args(argv)
    if a.cmd == "report":
        report(a.quick)
    elif a.cmd == "extended":
        from . import extended
        extended.run(a.quick, a.only)
    elif a.cmd == "ramanujan":
        from . import ramanujan_checks
        ramanujan_checks.run(a.quick, a.only)
    elif a.cmd == "majorana":
        from . import majorana_checks
        majorana_checks.run(a.quick, a.only)
    elif a.cmd == "hlr":
        from . import hlr_checks
        hlr_checks.run(a.quick, a.only)
    elif a.cmd == "combined":
        from . import combined_checks
        combined_checks.run(a.quick, a.only)
    elif a.cmd == "majorana-hp":
        from . import majorana_hp_checks
        majorana_hp_checks.run(a.quick, a.only)
    elif a.cmd == "majorana-reg":
        from . import majorana_reg_checks
        majorana_reg_checks.run(a.quick, a.only)
    elif a.cmd == "majorana-ct":
        from . import majorana_counterterm_checks
        majorana_counterterm_checks.run(a.quick, a.only)
    elif a.cmd == "majorana-cl":
        from . import majorana_cutoff_checks
        majorana_cutoff_checks.run(a.quick, a.only)
    elif a.cmd == "converse":
        from . import converse_checks
        converse_checks.run(a.quick, a.only)
    elif a.cmd == "uncond":
        from . import uncond_checks
        uncond_checks.run(a.quick, a.only)
    elif a.cmd == "endpoint":
        from . import endpoint_checks
        endpoint_checks.run(a.quick, a.only)
    elif a.cmd == "zfr":
        from . import zfr_checks
        zfr_checks.run(a.quick, a.only)
    elif a.cmd == "zeta-u4":
        from . import zeta_u4_checks
        zeta_u4_checks.run(a.quick, a.only)
    elif a.cmd == "zeta-s32":
        from . import zeta_s32_checks
        zeta_s32_checks.run(a.quick, a.only)
    elif a.cmd == "s4-track1":
        import sys
        from . import s4_track1
        sys.exit(0 if s4_track1.run(lead=not a.no_lead)["summary"]["result"] == "PASS" else 1)
    elif a.cmd == "s4-track3-pick":
        from . import s4_track3_pick
        print("\n".join(s4_track3_pick.run(quick=a.quick, procs=a.procs)["report"]))
    elif a.cmd == "s4-track3-kernels":
        from . import s4_track3_kernels
        s4_track3_kernels.run(quick=a.quick)
    elif a.cmd == "lean":
        import sys
        from . import lean_bridge
        sys.exit(0 if lean_bridge.run(a.skip_build, a.skip_numerics) else 1)
    elif a.cmd == "turing":
        from . import turing
        print(turing.turing_verify(a.T1, a.T2))
    elif a.cmd == "plots":
        from . import plots
        for path in plots.make_all(a.out):
            print("wrote", path)
    else:
        rep, _ = zeros.verify_window(a.T1, a.T2)
        print(rep)


if __name__ == "__main__":
    main()
