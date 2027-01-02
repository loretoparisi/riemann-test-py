"""Lean 4 bridge for the combined norm identity (lean/RiemannLab/*.lean).

python -m riemann_lab lean runs three things and prints one report:

1. build:  `lake build` in lean/ (Lean 4 + Mathlib). Compiling means every proof in the
           library type-checks.
2. audit:  `lake env lean Audit.lean`, which prints `#print axioms` for each theorem. A theorem
           counts as PROVED only if it depends on nothing beyond Lean's three standard axioms
           (propext, Classical.choice, Quot.sound). A theorem that depends on `sorryAx` is OPEN:
           Lean checked that its statement is well-typed, not that it is true.
3. numerics: mpmath checks of the same statements (the Lean definitions transcribed to Python),
           so the two sides are seen to talk about the same objects.

The audit fails if a theorem we list as proved depends on sorryAx, if a theorem we list as open
has silently stopped depending on it (then the list is stale), or if any other axiom shows up.
"""
from __future__ import annotations

import os
import re
import shutil
import subprocess
import time
from pathlib import Path

import mpmath as mp

LEAN_DIR = Path(__file__).resolve().parent.parent / "lean"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# theorem -> what it says (kept in sync with lean/Audit.lean)
PROVED = {
    "RiemannLab.mellin_g": "int_0^oo x^(s-1) (e^-x - 1) dx = Gamma(s) on -1 < Re s < 0",
    "RiemannLab.integrableOn_g_norm": "x^(sigma-1) |e^-x - 1| is integrable on (0, oo) for -1 < sigma < 0",
    "RiemannLab.scale_identity": "x^-1 ((x^2)^-1)^(-s) = x^-(1-2s) for x > 0 (complex powers)",
    "RiemannLab.integral_norm_F": "int |n-th Mellin integrand| <= K(sigma) n^(2 sigma - 1) (Tonelli bound)",
    "RiemannLab.mellin_Mt_eq_LSeries": "Mellin(M~_chi)(s) = Gamma(s) L(mu chi, 1-2s) on -1 < Re s < 0 (Fubini)",
    "RiemannLab.mellin_Mt": "Mellin(M~_chi)(s) = Gamma(s) / L(1-2s, chi) on -1 < Re s < 0",
    "RiemannLab.combined_norm_identity": "int |M~_chi|^2 x^(1-2 alpha) dx = (1/2pi) int |Gamma/L|^2 dt, "
                                         "1 < alpha < 2, given the named hypothesis MellinPlancherel",
    "RiemannLab.plancherel": "int |F f|^2 = int |f|^2 for f in L1 n L2 (integral form of Plancherel)",
    "RiemannLab.mellin_plancherel": "int_0^oo |f|^2 x^(2c-1) dx = (1/2pi) int |Mellin f(c+it)|^2 dt",
    "RiemannLab.combined_norm_identity_unconditional": "the combined norm identity on 1 < alpha < 2 "
                                                       "with no hypothesis",
    "RiemannLab.mellinOn_differentiableAt": "int_S t^(s-1) f(t) dt is holomorphic where t^(sigma-1)|f| "
                                            "is integrable (dominated differentiation)",
    "RiemannLab.K_mul_LFunction_eq": "K(s) L(1-2s, chi) = Gamma(s+1) on -1 < Re s < 0",
    "RiemannLab.LFunction_ne_zero_of_finiteNorms": "finite norms for chi => L(w, chi) != 0 on 1/2 < Re w < 1",
    "RiemannLab.grh_of_finiteNorms": "finite norms for chi and chi^-1 => GRH(chi), chi primitive",
    "RiemannLab.norm_LFunction_le": "|L(s, chi)| <= N |s| / Re s on Re s > 0, chi != 1 (Abel summation)",
    "RiemannLab.LFunction_inv_conj": "L(s, chi^-1) = conj L(conj s, chi)",
    "RiemannLab.norm_inv_LFunction_le": "GRH(chi) => |1/L(w, chi)| <= C (|Im w| + 8)^K on "
                                        "1/2 + d <= Re w <= 3 (Borel-Caratheodory)",
    "RiemannLab.integral_vertical_eq": "contour shift between two vertical lines for "
                                       "|Phi| <= E/(1 + Im^2)",
    "RiemannLab.integrableOn_weighted_of_mellinInv": "f = inverse Mellin of an L1 n L2 function on "
                                                     "Re s = c => int |f|^2 x^(2c-1) dx < oo",
    "RiemannLab.fM_eq_mellinInv": "GRH(chi) => M~_chi - g/L(1) = inverse Mellin of H on Re s = c', "
                                  "0 < c' < 1/4",
    "RiemannLab.finiteNorms_of_GRH": "GRH(chi) => int |M_chi|^2 x^(1-2 alpha) < oo for all alpha in (3/4, 1)",
    "RiemannLab.grh_of_finiteNorms'": "finite norms for chi alone => GRH(chi), chi primitive",
    "RiemannLab.grh_iff_finite_norm": "GRH(chi) <=> int |M_chi|^2 x^(1-2 alpha) < oo for all alpha in (3/4, 1)",
    "RiemannLab.tendsto_psiχ_div": "sum_{n<=X} chi(n) Lambda(n) = o(X), chi != 1 (PNT in progressions)",
    "RiemannLab.tendsto_Mμ_div": "sum_{n<=X} mu(n) chi(n) = o(X), chi != 1 (Landau)",
    "RiemannLab.norm_LFunction_one_sub_Sχ_le": "|L(1, chi) - sum_{m<=k} chi(m)/m| <= 2N/k, chi != 1",
    "RiemannLab.tendsto_sum_mu_div": "sum_{n<=X} mu(n) chi(n)/n -> 1/L(1, chi), chi != 1",
    "RiemannLab.tendsto_M_partial": "sum_{n<=X} mu(n) chi(n)/n e^(-x/n^2) -> M_chi(x) (the Lean M), x > 0, chi != 1",
    "RiemannLab.tendsto_meanValue'": "(alpha - 3/4) int_1^oo |sum c_i x^(s_i)|^2 x^(1-2 alpha) -> (1/2) sum |c_i|^2, "
                                     "Re s_i = -1/4, s_i distinct, sum |c_i| < oo",
    "RiemannLab.blowup_limit_of_expansion": "(alpha - 3/4) ||M_chi||^2 -> (1/8) sum |Gamma((1-rho)/2)/L'(rho)|^2, "
                                            "given GRH, the named hypothesis ZeroExpansion, absolute convergence",
    "RiemannLab.tower_comm_J0_Jp": "Majorana tower D+_k on all sequences: [J0, J+] = J+",
    "RiemannLab.tower_comm_J0_Jm": "Majorana tower D+_k: [J0, J-] = -J-",
    "RiemannLab.tower_comm_Jp_Jm": "Majorana tower D+_k: [J+, J-] = -2 J0, k >= 0",
    "RiemannLab.tower_casimir": "Majorana tower D+_k: J0^2 - J0 - J+J- = k(k-1), k >= 0",
    "RiemannLab.restMass_strictAnti": "Majorana rest masses m k/(k + n) strictly decreasing, m, k > 0",
    "RiemannLab.truncNorm_integrable": "int_0^T |M_chi|^2 x^(1-2 alpha) < oo for every chi, alpha < 1, T (unconditional: "
                                       "a fixed cut-off cannot decide GRH)",
    "RiemannLab.grh_iff_truncNorm_bounded": "GRH(chi) <=> for all alpha in (3/4, 1) the cut-off norms are bounded in T",
    "RiemannLab.weighted_norm_eq_of_mellinInv": "f = inverse Mellin of h in L1 n L2 on Re s = c => "
                                                "int |f|^2 x^(2c-1) dx = (1/2pi) int |h|^2",
    "RiemannLab.H_eq": "H(s) = Gamma(s) (1/L(1-2s, chi) - 1/L(1, chi)) for s != 0",
    "RiemannLab.normF_eq_counterterm": "GRH(chi) => int_0^oo |f_chi|^2 x^(1-2 alpha) = C(alpha) := (1/2pi) int "
                                       "|H(1-alpha+iy)|^2 dy, f_chi = M_chi - e^-x/L(1)",
    "RiemannLab.truncF_integrable": "N_T(alpha) = int_0^T |f_chi|^2 x^(1-2 alpha) < oo for every chi, alpha < 1, T",
    "RiemannLab.truncF_mono": "T -> N_T(alpha) is nondecreasing (Delta_T = N_T - C can only grow)",
    "RiemannLab.truncF_le_counterterm_of_GRH": "GRH(chi) => N_T(alpha) <= C(alpha) for every fixed T >= 0",
    "RiemannLab.grh_iff_counterterm": "GRH(chi) <=> N_T(alpha) <= C(alpha) for all alpha in (3/4, 1), T >= 0 "
                                      "(fixed finite cut-off against a Mellin-side counterterm)",
    "RiemannLab.not_grh_of_cutoff_excess": "one (alpha, T) with N_T(alpha) > C(alpha) => not GRH(chi)",
    "RiemannLab.tower_bessel_le_counterterm": "GRH(chi) => sum_{m<n} |<e_m, v>|^2 <= C(alpha) for any orthonormal "
                                              "tower e, given the named identification ||v||^2 = norm of f_chi",
    "RiemannLab.Gamma_add_nat_eq": "Gamma(x + i) = (x)_i Gamma(x) for x > 0 (Pochhammer)",
    "RiemannLab.alt_sum_eq_fwdDiff": "sum_k (-1)^k C(n,k) f(y+k) = (-1)^n Delta^n f(y)",
    "RiemannLab.lag_orthogonal": "int_0^oo y^a e^-y lambda_m lambda_n dy = delta_mn n!/Gamma(n+a+1), a > -1 "
                                 "(Laguerre orthogonality, lambda_n = n!/Gamma(n+a+1) L_n^(a))",
    "RiemannLab.levelFun_orthonormal": "Majorana levels psi_n = K_n x^(2 alpha-1) e^-x lambda_n(2x): "
                                       "int psi_m psi_n x^(1-2 alpha) dx = delta_mn, alpha > 0",
    "RiemannLab.levelVec_orthonormal": "x^((1-2 alpha)/2) psi_n is an orthonormal family in L^2((0, oo))",
    "RiemannLab.tower_sum_le_counterterm": "GRH(chi) => sum_{m<n} |int psi_m f_chi x^(1-2 alpha)|^2 <= C(alpha) "
                                           "for every n, alpha in (3/4, 1) (no identification hypothesis)",
    "RiemannLab.ae_eq_zero_of_moments": "u in L^2(0, oo), int |u| e^(delta x) < oo, all moments int x^k u = 0 "
                                        "=> u = 0 a.e. (power series + Plancherel)",
    "RiemannLab.ae_eq_zero_of_admissible": "a function orthogonal to every Majorana level is 0 a.e. "
                                           "(triangular elimination + moment uniqueness)",
    "RiemannLab.levelVec_orthogonal_eq_bot": "completeness: the Majorana levels (generalised Laguerre functions) "
                                             "span a dense subspace of L^2((0, oo)), alpha > 0",
    "RiemannLab.memLp_fVecFun_of_bounded": "sup_n sum_{m<n} |c_m|^2 < oo => f_chi in L^2((0, oo), x^(1-2 alpha) dx)",
    "RiemannLab.grh_of_tower_bounded": "bounded tower sums for every alpha in (3/4, 1) => GRH(chi)",
    "RiemannLab.grh_iff_tower": "GRH(chi) <=> sum_{m<n} |c_m(alpha)|^2 <= C(alpha) for all alpha in (3/4, 1), all n",
    "RiemannLab.tower_hasSum_counterterm": "GRH(chi) => sum_m |c_m(alpha)|^2 = C(alpha) (Parseval)",
    "RiemannLab.sum_divisor_LFunction_le": "zeros of L(., chi) in a disc of radius <= 77/20 around 4 + i tau, with "
                                           "multiplicity: at most log(10 N (|tau| + 8) Z)/log(78/77) (Jensen)",
    "RiemannLab.norm_inv_le_of_zeroFree": "|1/g| on a smaller disc from Re log g <= M (Borel-Caratheodory)",
    "RiemannLab.exists_good_height": "in every [tau0 - 1/2, tau0 + 1/2] a height tau with L(sigma + i tau) != 0 and "
                                     "|1/L| <= exp(O(log^2 |tau0|)) for 1/4 <= sigma <= 3",
    "RiemannLab.RectResidue.integral_boundary_rect_eq_two_pi_I_smul_sum_of_tendsto":
        "rectangle residue theorem, finitely many simple poles inside (vendored from mathlib4#47038)",
    "RiemannLab.norm_Gamma_mul_le": "|Gamma(s1 + iT)| Gamma(s2) <= |Gamma(s2 + iT)| Gamma(s1), 0 < s1 <= s2 "
                                    "(Euler product, termwise)",
    "RiemannLab.norm_Gamma_half_sq": "|Gamma(1/2 + iT)|^2 = pi / cosh(pi T)",
    "RiemannLab.norm_Gamma_le_exp": "|Gamma(sigma + iT)| <= sqrt 2 Gamma(sigma) e^(-pi |T|/2), 0 < sigma <= 1/2",
    "RiemannLab.norm_Gamma_ge": "Gamma(sigma) e^(-pi |T|/2) <= |Gamma(sigma + iT)|, sigma >= 1/2",
    "RiemannLab.norm_Gamma_le_poly": "|Gamma(sigma + iT)| <= 3 Gamma(sigma) (1 + |T|) e^(-pi |T|/2), 0 < sigma <= 3/2",
    "RiemannLab.GRH_inv": "GRH(chi) => GRH(chi^-1), chi primitive (functional equation)",
    "RiemannLab.norm_inv_LFunction_quarter": "GRH(chi) => |1/L(1/4 - it, chi)| <= C (|t| + 8)^K, chi primitive "
                                             "(functional equation + Gamma bounds)",
    "RiemannLab.integrable_H_line": "GRH(chi) => y -> H(3/8 + iy) is integrable, chi primitive",
    "RiemannLab.tendsto_residue": "(s - p) x^(-s) H(s) -> -c_rho x^(-p) at p = (1-rho)/2, rho a simple zero",
    "RiemannLab.fM_eq_zeroSum": "M~_chi(x) - g(x)/L(1) = (1/2pi) int x^(-(3/8+iy)) H(3/8+iy) dy + sum_rho c_rho "
                                "x^(-(1-rho)/2), x > 1 (contour shift past all zeros along good heights)",
    "RiemannLab.zeroExpansion_of_GRH": "GRH(chi), simple zeros, sum |c_rho| < oo => ZeroExpansion chi, chi primitive",
    "RiemannLab.tendsto_sub_mul_div_nhdsNE_of_hasDerivAt": "g(p) = 0, g'(p) != 0, f continuous at p => (s - p) f(s)/g(s) -> f(p)/g'(p) as s -> p, s != p",
    "RiemannLab.tendsto_sub_mul_nhdsNE_of_hasDerivAt": "same, with the residue written as (s - p) (f/g)(s)",
    "RiemannLab.blowup_limit": "(alpha - 3/4) ||M_chi||^2 -> (1/8) sum |Gamma((1-rho)/2)/L'(rho)|^2, "
                               "given GRH, simple zeros, absolute convergence, chi primitive",
    "RiemannLab.abs_counterterm_sub_normSq_le": "GRH(chi), 3/4 < alpha < 1, t > 0 => |C(alpha) - ||M_chi||^2| "
                                                "<= t ||M_chi||^2 + (1 + 1/t) |C_chi|^2 Gamma(2 - 2 alpha)",
    "RiemannLab.counterterm_blowup": "(alpha - 3/4) C(alpha) -> B_chi, hypotheses of blowup_limit",
    "RiemannLab.tower_blowup": "(alpha - 3/4) sum_m |c_m(alpha)|^2 -> B_chi (Majorana tower, cutoff removed), "
                               "hypotheses of blowup_limit",
    "RiemannLab.tower_partial_blowup": "(alpha - 3/4) sup_n sum_{m<n} |c_m(alpha)|^2 -> B_chi, hypotheses of blowup_limit",
    "RiemannLab.abs_meanValue_sub_le": "|h int_1^oo |sum u_i x^(s_i)|^2 x^(1-2alpha) - (1/2) sum |c_i|^2| <= meanErr(alpha) "
                                       "for every family with |u_i| = |c_i| (phase-uniform mean value)",
    "RiemannLab.tendsto_meanErr": "meanErr(alpha) -> 0 as alpha -> 3/4+ (dominated convergence, off-diagonal pairs)",
    "RiemannLab.abs_tail_Psum_sub_le": "|h X^(2h) int_X^oo |P|^2 x^(1-2alpha) - (1/2) sum |c_i|^2| <= meanErr(alpha), X > 0",
    "RiemannLab.abs_tail_add_sub_le": "a remainder with int_1^oo |r|^2 x^(-1/2) < oo does not change the tail law",
    "RiemannLab.xcutoff_law": "h X^(2h) int_X^oo |f_chi|^2 x^(1-2alpha) -> B_chi uniformly in X >= 1, "
                              "hypotheses of blowup_limit",
    "RiemannLab.xcutoff_law_counterterm": "h X^(2h) (C(alpha) - int_0^X |f_chi|^2 x^(1-2alpha)) -> B_chi uniformly in X >= 1",
    "RiemannLab.tower_cutoff_law_of_comparison": "TowerTailComparison => h (2n)^(2h) (C(alpha) - S_n(alpha)) <= B_chi + eps "
                                                 "for all n >= 1, alpha near 3/4",
    "RiemannLab.lag_ode": "y L'' + (a + 1 - y) L' + n L = 0 for the generalised Laguerre polynomial L_n^(a)",
    "RiemannLab.levelQ_ode": "-x q'' - 2 alpha q' + x q = (2m + 2 alpha) q, q_m(x) = N_m e^(-x) L_m^(2alpha-1)(2x)",
    "RiemannLab.integral_opT_mul_levelQ": "Green: int_0^L (T h) q_m = (2m + 2alpha) int_0^L h q_m, "
                                          "T h = -x h'' - (2-2alpha) h' + x h, h(0) = h(L) = h'(L) = 0",
    "RiemannLab.tail_levelCoeff_le": "Chebyshev: sum_{m>=n} |int_0^L q_m h|^2 <= ||x^((1-2alpha)/2) T h||^2 / (2n + 2alpha)^2",
    "RiemannLab.fM_deriv_decay": "|f_chi'(x)| <= A x^(-7/8), |f_chi''(x)| <= A x^(-3/2), x > 0 (no hypothesis on zeros)",
    "RiemannLab.integral_x2_fM_le": "int_1^L x^(3-2alpha) |f_chi|^2 <= K L^(7/2-2alpha), alpha in [3/4, 1], L >= 1, "
                                    "hypotheses of blowup_limit",
    "RiemannLab.integral_opT_hcut_le": "||x^((1-2alpha)/2) T(f_chi psi_nu)||^2 <= K0 + K1 (5 nu)^(7/2-2alpha), "
                                       "alpha in (3/4, 7/8], nu >= 1",
    "RiemannLab.towerGap_sub_le": "C - S_n - X_2n <= delta X_2n + (1 + 1/delta) ||T(f psi_n)||^2/(2n+2alpha)^2 "
                                  "(Chebyshev + Bessel split at the cutoff)",
    "RiemannLab.towerTailComparison_of_GRH": "TowerTailComparison chi, hypotheses of blowup_limit "
                                             "(Laguerre operator + Bessel, no Plancherel-Rotach)",
    "RiemannLab.tower_cutoff_law": "h (2n)^(2h) (C(alpha) - S_n(alpha)) <= B_chi + eps for all n >= 1, alpha near 3/4, "
                                   "hypotheses of blowup_limit",
    "RiemannLab.RectResidue.integral_boundary_rect_eq_two_pi_I_smul_sum_of_principalPart":
        "rectangle residue theorem for poles of any order: boundary integral = 2 pi i sum of 1/(s-p) coefficients",
    "RiemannLab.principalPart_Fx":
        "principal part of Gamma(s) x^(-s) / L(1-2s) at s = (1-rho)/2, rho of multiplicity mult chi rho",
    "RiemannLab.ppCoef_zero":
        "residue of Gamma(s) x^(-s) / L(1-2s) at (1-rho)/2 is -zeroTerm chi rho x",
    "RiemannLab.fM_eq_zeroSumMult":
        "contour shift past all zeros of multiplicity <= K: Mellin remainder = sum_rho zeroTerm",
    "RiemannLab.zeroExpansionMult_of_GRH":
        "GRH(chi), multiplicities <= K, sum_rho sum_j |zeroCoef| < oo => ZeroExpansionMult chi, chi primitive",
    "RiemannLab.integral_log_pow_cpow":
        "int_1^oo (log x)^m x^w dx = m! / (-(w+1))^(m+1), Re w < -1",
    "RiemannLab.tendsto_meanValueL'":
        "(alpha-3/4)^(2K-1) int_1^oo |sum_a c_a (log x)^(n_a) x^(s_a)|^2 x^(1-2alpha) -> topConst K sum_{n_a = K-1} |c_a|^2",
    "RiemannLab.blowup_of_meanValue":
        "M = P + r with r square integrable and (alpha-3/4)^e int |P|^2 x^(1-2alpha) -> B => (alpha-3/4)^e ||M||^2 -> B",
    "RiemannLab.blowup_limit_mult":
        "(alpha-3/4)^(2K-1) ||M_chi||^2_alpha -> blowupConst chi K, GRH, multiplicities <= K, sum |zeroCoef| < oo",
    "RiemannLab.counterterm_blowup_mult":
        "(alpha-3/4)^(2K-1) C(alpha) -> blowupConst chi K, hypotheses of blowup_limit_mult",
    "RiemannLab.tower_blowup_mult":
        "(alpha-3/4)^(2K-1) sum_m |c_m(alpha)|^2 -> blowupConst chi K, hypotheses of blowup_limit_mult",
    "RiemannLab.tower_partial_blowup_mult":
        "(alpha-3/4)^(2K-1) sup_n sum_{m<n} |c_m(alpha)|^2 -> blowupConst chi K, hypotheses of blowup_limit_mult",
    "RiemannLab.integral_opT_hcut_le_of_moment":
        "int_1^L x^(3-2alpha)|f_chi|^2 <= Phi(L) L^(7/2-2alpha) => ||x^((1-2alpha)/2) T(f psi_nu)||^2 <= K0 + (K1 + K2 Phi(5 nu)) (5 nu)^(7/2-2alpha)",
    "RiemannLab.integral_Ioi_log_pow_cpow":
        "int_X^oo (log x)^m x^w dx = X^(w+1) sum_{j<=m} C(m,j) j! (log X)^(m-j) / (-(w+1))^(j+1), Re w < -1, X >= 1",
    "RiemannLab.sum_choose_div_eq_expTrunc":
        "sum_{j<=m} C(m,j) j! L^(m-j)/(2h)^(j+1) = (m!/(2h)^(m+1)) e_m(2hL)",
    "RiemannLab.one_add_pow_le_expTrunc":
        "(1+u)^m <= m! e_m(u), u >= 0",
    "RiemannLab.abs_tailL_sub_le":
        "|h^(2K-1) X^(2h) int_X^oo |sum c_a (log x)^(n_a) x^(s_a)|^2 x^(1-2alpha) / e_(2K-2)(2h log X) - topConst K sum_{n_a=K-1}|c_a|^2| <= meanErrL(alpha), X >= 1",
    "RiemannLab.tendsto_meanErrL":
        "meanErrL(alpha) -> 0 as alpha -> 3/4+ (phase-uniform error of the relative cutoff law)",
    "RiemannLab.xcutoff_law_mult":
        "h^(2K-1) X^(2h) int_X^oo |f_chi|^2 x^(1-2alpha) / e_(2K-2)(2h log X) -> blowupConst chi K uniformly in X >= 1, hypotheses of blowup_limit_mult",
    "RiemannLab.integral_x2_fM_le_mult":
        "int_1^L x^(3-2alpha)|f_chi|^2 <= Kc (1 + log L)^(2K-2) L^(7/2-2alpha), hypotheses of blowup_limit_mult",
    "RiemannLab.towerTailComparisonMult_of_GRH":
        "TowerTailComparisonMult chi K, hypotheses of blowup_limit_mult (Laguerre operator + Bessel)",
    "RiemannLab.tower_cutoff_law_mult":
        "h^(2K-1) (2n)^(2h) (C(alpha) - S_n(alpha)) <= (blowupConst chi K + eps) e_(2K-2)(2h log 2n) for all n >= 1, alpha near 3/4, hypotheses of blowup_limit_mult",
    "RiemannLab.zeroCoef_zero_of_mult_one":
        "mult rho = 1 => zeroCoef chi rho 0 = Gamma((1-rho)/2) / (2 L'(rho, chi))",
    "RiemannLab.blowupConst_one":
        "simple zeros => blowupConst chi 1 = (1/8) sum_rho |Gamma((1-rho)/2)/L'(rho)|^2",
    "RiemannLab.blowup_limit_of_mult":
        "blowup_limit recovered from blowup_limit_mult at K = 1 (GRH, simple zeros, sum |Gamma/L'| < oo)",
    "RiemannLab.Ipow_succ":
        "int_R (1 + v^2)^-(k+1) dv = pi (2k)! / (4^k (k!)^2)",
    "RiemannLab.tendsto_pow_mul_H":
        "(s - p)^mult(rho) H(s) -> psi(p) as s -> p = (1-rho)/2 (peak of the Mellin integrand at a zero)",
    "RiemannLab.counterterm_lower_mult":
        "GRH only: for every finite set S of zeros of multiplicity K, eventually (alpha-3/4)^(2K-1) C(alpha) >= topConst K sum_S |zeroCoef(K-1)|^2 - eps",
    "RiemannLab.summable_zeroCoef_of_bounded":
        "GRH only: (alpha-3/4)^(2K-1) C(alpha) <= B near 3/4 => sum_(mult = K) |zeroCoef(K-1)|^2 < oo and blowupConst chi K <= B",
    "RiemannLab.tower_lower_mult":
        "GRH only: the lower bound of counterterm_lower_mult for the tower sums sum_m |c_m(alpha)|^2",
    "RiemannLab.counterterm_atTop_of_not_summable":
        "GRH only: sum_(mult = K) |zeroCoef(K-1)|^2 = oo => (alpha-3/4)^(2K-1) C(alpha) -> oo",
    "RiemannLab.tower_atTop_of_not_summable":
        "GRH only: sum_(mult = K) |zeroCoef(K-1)|^2 = oo => (alpha-3/4)^(2K-1) sum_m |c_m(alpha)|^2 -> oo",
    "RiemannLab.abs_normTail_add_sub_le":
        "|normTail(f+g) - normTail(f)| <= t normTail(f) + (1+1/t) normTail(g), normTail = h^(2K-1) X^(2h) int_X^oo |f|^2 x^(1-2alpha) / e_(2K-2)(2h log X)",
    "RiemannLab.zeroSumT_eq_PsumL":
        "GRH: the truncated zero sum sum_(|Im rho| <= T) zeroTerm chi rho x is a finite log-weighted sum PsumL over zeros x Fin K",
    "RiemannLab.normTail_PsumL_le":
        "normTail of a log-weighted sum <= (topConst K + (2K)!) (sum_a |c_a|)^2 for alpha in (3/4, 5/4], X >= 1",
    "RiemannLab.xcutoff_law_of_tailSmall":
        "GRH + mult <= K + ZeroTailSmall: sum_(mult = K) |zeroCoef(K-1)|^2 < oo and normTail(f_chi) -> blowupConst chi K uniformly in X >= 1",
    "RiemannLab.zeroTailSmall_of_summable":
        "GRH + mult <= K + sum_rho sum_j |zeroCoef| < oo (chi primitive) => ZeroTailSmall chi K",
    "RiemannLab.xcutoff_law_of_tailSmallOn":
        "GRH + mult <= K + ZeroTailSmallOn chi K S (1 in S, S in [1, oo)): sum_(mult = K) |zeroCoef(K-1)|^2 < oo and normTail(f_chi) -> blowupConst chi K uniformly on S",
    "RiemannLab.pair_data":
        "GRH, Re p = 1/4: int_1^oo f_chi(x) (log x)^j x^(-conj p + 1 - 2alpha) dx = (1/2pi) int H(1-alpha+iy) j!/conj(p-s)^(j+1) dy (Fubini + Mellin inversion), integrand integrable",
    "RiemannLab.tendsto_pair_kernel":
        "GRH + mult <= K + h^(2K-1) int|H|^2 bounded: h^(2K-1) int H(s) j!/conj(p-s)^(j+1) dy -> Ipow K (K-1)! (-1)^K psi if mult rho = K, j = K-1, else 0 (p = (1-rho)/2)",
    "RiemannLab.tendsto_cross_term":
        "GRH + mult <= K + h^(2K-1) int|H|^2 bounded: h^(2K-1) int_1^oo f_chi conj(P_T) x^(1-2alpha) -> topConst K sum |top coefs of P_T|^2 (P_T = zeros with |Im| <= T)",
    "RiemannLab.zeroTailSmallOne_of_tendsto":
        "GRH + mult <= K: normTail(f_chi, X = 1) -> blowupConst chi K implies ZeroTailSmallOn chi K {1}",
    "RiemannLab.tendsto_iff_zeroTailSmallOne":
        "GRH + mult <= K: normTail(f_chi, X = 1) -> blowupConst chi K <=> ZeroTailSmallOn chi K {1}",
    "RiemannLab.block_plancherel":
        "GRH, finite set B of zeros: int_1^oo |sum_B zeroTerm|^2 x^(1-2alpha) = (1/2pi) int |sum_B ppH(1-alpha+iy)|^2 dy (principal parts of H at (1-rho)/2)",
    "RiemannLab.tail_le_mellin":
        "GRH: int_1^oo |f_chi - sum_B zeroTerm|^2 x^(1-2alpha) <= (1/2pi) int |H - sum_B ppH|^2 on Re s = 1-alpha",
    "RiemannLab.mellin_tail_small":
        "GRH + mult <= K + ZeroL2Log (chi primitive): h^(2K-1) int |H - sum_(|Im rho| <= T) ppH|^2 <= eps for T >= T0, alpha near 3/4 (blocks between good heights)",
    "RiemannLab.zeroTailSmallOne_of_L2Log":
        "GRH + mult <= K + ZeroL2Log (chi primitive) => ZeroTailSmallOn chi K {1}",
    "RiemannLab.normSq_blowup_of_normTail":
        "GRH: normTail(f_chi, X = 1) -> B implies (alpha - 3/4)^(2K-1) ||M_chi||^2_alpha -> B",
    "RiemannLab.blowup_limit_of_L2Log":
        "GRH + mult <= K + ZeroL2Log (chi primitive): (alpha - 3/4)^(2K-1) ||M_chi||^2_alpha -> blowupConst chi K",
    "RiemannLab.norm_inv_LFunction_le_of_zeroFree":
        "L(w, chi) != 0 for Re w > theta (0 <= theta < 1) => |1/L(w)| <= C (|Im w| + 8)^K on theta + d <= Re w <= 3",
    "RiemannLab.differentiableOn_H_of_zeroFree":
        "zero-free for Re w > theta => H holomorphic on -1 < Re s < (1 - theta)/2",
    "RiemannLab.norm_H_le_of_zeroFree":
        "zero-free for Re w > theta => |H(s)| <= E/(1 + Im s^2) on -1/2 <= Re s <= c' < (1 - theta)/2",
    "RiemannLab.fM_eq_mellinInv_of_zeroFree":
        "zero-free for Re w > theta => f_chi = inverse Mellin of H on Re s = c' for 0 < c' < (1 - theta)/2",
    "RiemannLab.integrableOn_M_of_zeroFree":
        "zero-free for Re w > theta => int_0^oo |M_chi|^2 x^(1-2alpha) < oo for (1 + theta)/2 < alpha < 1",
    "RiemannLab.finiteNorms_of_GRH'":
        "GRH => finite norms for alpha in (3/4, 1), re-derived at theta = 1/2",
    "RiemannLab.LFunction_ne_zero_of_normFinite":
        "single-alpha converse: finite norm at alpha < 1 => L(w, chi) != 0 for Re w > 2alpha - 1",
    "RiemannLab.not_normFinite_of_one_le":
        "the norm is infinite for alpha >= 1 (M_chi(0+) = 1/L(1, chi) != 0)",
    "RiemannLab.not_normFinite_of_zero":
        "a zero rho gives an infinite norm for every alpha < (1 + Re rho)/2",
    "RiemannLab.conj_one_sub_mem_zeros":
        "chi primitive: rho a nontrivial zero => conj(1 - rho) a nontrivial zero",
    "RiemannLab.not_normFinite_of_zero_reflect":
        "chi primitive: a zero rho gives an infinite norm for every alpha < (2 - Re rho)/2",
    "RiemannLab.re_le_of_normFinite":
        "finite norm at alpha => alpha < 1 and Re rho <= 2alpha - 1 for every nontrivial zero",
    "RiemannLab.zeroFreeRe_Theta":
        "L(w, chi) != 0 for Re w > Theta_chi = sup Re rho (1/2 adjoined)",
    "RiemannLab.Theta_eq_half_iff":
        "chi primitive: Theta_chi = 1/2 <=> GRH",
    "RiemannLab.zeroFreeRe_half_iff":
        "chi primitive: zero-free for Re w > 1/2 <=> GRH",
    "RiemannLab.normFinite_iff":
        "Theta_chi < 2alpha - 1 < 1 => finite norm; finite norm => alpha < 1 and Re rho <= 2alpha - 1 (no primitivity)",
    "RiemannLab.isGLB_normFinite":
        "chi primitive, quasi-GRH, a nontrivial zero exists: inf{alpha : finite norm} = (1 + Theta_chi)/2",
    "RiemannLab.normFinite_eq_empty_iff":
        "no alpha has a finite norm <=> Theta_chi = 1 (quasi-GRH fails)",
    "RiemannLab.grh_iff_normFinite":
        "chi primitive: GRH <=> finite norm for every alpha in (3/4, 1), re-derived through Theta_chi",
    "RiemannLab.K_mul_LFunction_eq_on_strip":
        "finite norm at alpha < 1 => K(s) L(1-2s, chi) = Gamma(s+1) on -1 < Re s < 1 - alpha (identity theorem)",
    "RiemannLab.norm_I1_le_of_normFinite":
        "pointwise Cauchy-Schwarz: |I1(s)| <= lam/2 int_1^oo |M|^2 x^(1-2alpha) + 1/(4 lam (1 - alpha - Re s)) for Re s < 1 - alpha",
    "RiemannLab.not_normFinite_of_zero_le":
        "strict endpoint: a zero rho gives an infinite norm for every alpha <= (1 + Re rho)/2",
    "RiemannLab.not_normFinite_of_zero_reflect_le":
        "chi primitive: a zero rho gives an infinite norm for every alpha <= (2 - Re rho)/2",
    "RiemannLab.re_lt_of_normFinite":
        "finite norm at alpha => alpha < 1 and Re rho < 2alpha - 1 for every nontrivial zero",
    "RiemannLab.tower_not_bounded_of_zero":
        "a zero rho: the tower sums sum_(m<n) |c_m(alpha)|^2 are unbounded for 0 < alpha <= (1 + Re rho)/2",
    "RiemannLab.tower_tendsto_atTop_of_zero":
        "a zero rho: sum_(m<n) |c_m(alpha)|^2 -> oo for 0 < alpha <= (1 + Re rho)/2",
    "RiemannLab.truncNormSq_isBigO":
        "Theta + eps < 1: int_0^X |M|^2 x^(1-2alpha) = O(X^(1 + Theta + eps - 2alpha))",
    "RiemannLab.truncNormSq_not_isBigO":
        "a zero rho, alpha < 1: int_0^X |M|^2 x^(1-2alpha) is not O(X^eta) for eta < 1 + Re rho - 2alpha",
    "RiemannLab.normFinite_iff_strict":
        "Theta_chi < 2alpha - 1 < 1 => finite norm; finite norm => alpha < 1 and Re rho < 2alpha - 1 (strict, no primitivity)",
    "RiemannLab.not_normFinite_Theta_of_attained":
        "if Theta_chi = Re rho for a nontrivial zero rho, the norm at (1 + Theta_chi)/2 is infinite",
    "RiemannLab.normFinite_of_tower_bounded":
        "0 < alpha < 1: bounded tower sums sum_(m<n) |c_m(alpha)|^2 => finite norm of M_chi at alpha",
    "RiemannLab.integrableOn_fM_of_normFinite":
        "alpha < 1: finite norm of M_chi => finite norm of f_chi = M_chi - C_chi e^(-x)",
    "RiemannLab.tower_bounded_of_normFinite":
        "0 < alpha < 1, finite norm: sum_(m<n) |c_m(alpha)|^2 <= int_0^oo |f_chi|^2 x^(1-2alpha) (Bessel, no GRH)",
    "RiemannLab.tower_bounded_iff_normFinite":
        "0 < alpha < 1: tower sums bounded <=> finite norm of M_chi at alpha (no GRH)",
    "RiemannLab.tower_tendsto_atTop_of_not_normFinite":
        "0 < alpha < 1, infinite norm => sum_(m<n) |c_m(alpha)|^2 -> oo",
    "RiemannLab.normFinite_nonempty_iff":
        "unconditional: some alpha has a finite norm <=> quasi-GRH (Theta_chi < 1)",
    "RiemannLab.exists_Theta_lowHeight_lt_one":
        "unconditional, ineffective: for every T there is theta < 1 with Re rho <= theta for all zeros with |Im rho| <= T",
    "RiemannLab.exists_max_real_zero_lt_one":
        "unconditional, ineffective: the real zeros in (0, 1) lie below some theta < 1 (the Siegel-zero slot)",
    "RiemannLab.tendsto_M_atTop":
        "unconditional: M_chi(x) -> 0 as x -> oo (summation by parts against sum_(n<=X) mu chi(n)/n -> 1/L(1, chi))",
    "RiemannLab.exists_bound_M_Ici":
        "unconditional: M_chi is bounded on [1, oo)",
    "RiemannLab.integrableOn_M_tail_of_one_lt":
        "unconditional: int_1^oo |M_chi|^2 x^(1-2alpha) < oo for alpha > 1",
    "RiemannLab.inv_LFunction_left":
        "chi primitive: for -1/2 <= Re w <= 1/4, |w| >= 1/2: |1/L(w)| <= C (1 + |Im w|)^3 |1/L(1 - conj w)| (functional equation, Gamma bounds on strips)",
    "RiemannLab.fM_eq_mellinInv_left":
        "unconditional: f_chi = inverse Mellin transform of H on Re s = -1/4",
    "RiemannLab.integrable_H_right_line":
        "chi primitive, unconditional: H is integrable on Re s = 3/4",
    "RiemannLab.fM_eq_bracketed_zeroSum":
        "chi primitive, no GRH, no multiplicity bound, no summability: along good heights tau_1(k) -> -oo, tau_2(k) -> oo, sum_(zeros with tau_1 < Im rho < tau_2) zeroTerm(rho, x) -> f_chi(x) - R(x), R = (1/2pi) int on Re s = 3/4 + residue at s = 1/2 (trivial zero w = 0, even chi)",
    "RiemannLab.norm_riemannZeta_le":
        "Re s > 1: |zeta(s)| <= |s|/|s - 1| + |s|/Re s (Abel summation, floor t = t - fract t)",
    "RiemannLab.norm_LFunctionTrivChar_le":
        "Re s > 1: |L(s, chi_0 mod N)| <= 2^omega(N) (|s|/|s - 1| + |s|/Re s)",
    "RiemannLab.exists_norm_LFunction_sq_le":
        "0 < x <= 1, |y| >= 1: |L(1 + x + 2iy, chi^2)| <= D (|y| + 2) (both chi^2 = 1 and chi^2 != 1)",
    "RiemannLab.exists_norm_deriv_LFunction_le":
        "chi != 1, 1 <= Re z <= 2: |L'(z, chi)| <= B (|Im z| + 2) (Cauchy estimate on radius 1/2)",
    "RiemannLab.invLLineBound":
        "chi != 1, unconditional: |1/L(w, chi)| <= C (|Im w| + 2)^4 on 1 <= Re w <= 3 (3-4-1 inequality + mean value step + compactness)",
    "RiemannLab.norm_H_le_endpoint":
        "given InvLLineBound: |H(s)| <= E (1 + Im^2 s)^-1 on -1/2 <= Re s <= 0",
    "RiemannLab.fM_eq_mellinInv_zero":
        "given InvLLineBound: f_chi = inverse Mellin transform of H on Re s = 0",
    "RiemannLab.integrableOn_fM_endpoint'":
        "chi != 1, unconditional: int_0^oo |f_chi|^2 x^(-1) dx < oo (the alpha = 1 endpoint)",
    "RiemannLab.normF_eq_counterterm_one'":
        "chi != 1, unconditional: int_0^oo |f_chi|^2 x^(-1) dx = C(1) = (1/2pi) int |H(iy)|^2 dy",
    "RiemannLab.tower_hasSum_counterterm_one'":
        "chi != 1, unconditional: sum_m |c_m(1)|^2 = C(1) (Parseval in Majorana's tower at alpha = 1)",
    "RiemannLab.exists_H_bound_of_zeroFreeRegion":
        "given ZeroFreeRegion: H is holomorphic and |H(s)| <= K e^(-|Im s|) on 0 <= Re s <= min(sigma_0, c_1/log(|Im s| + 3)) (low zeros via the ineffective theta of U1)",
    "RiemannLab.norm_fM_le_rect":
        "rectangle contour shift from Re s = 0 to Re s = sigma on |Im s| <= T: |f_chi(x)| <= K x^(-sigma) + 5K e^(-T/2)",
    "RiemannLab.norm_fM_le_of_zeroFreeRegion":
        "given ZeroFreeRegion: |f_chi(x)| <= C exp(-c' sqrt(log x)) for x >= 2 (T = sqrt(log x), sigma ~ 1/log T; constants ineffective)",
    "RiemannLab.norm_M_le_of_zeroFreeRegion":
        "given ZeroFreeRegion: |M_chi(x)| <= C exp(-c' sqrt(log x)) for x >= 2",
    "RiemannLab.truncNormSq_le_of_zeroFreeRegion":
        "given ZeroFreeRegion, alpha < 1: int_0^X |M_chi|^2 x^(1-2alpha) <= C (1 + X^(2-2alpha) exp(-c' sqrt(log X)))",
    "RiemannLab.landau_logDeriv":
        "Landau: f analytic on |z - z0| <= R, f(z0) != 0, |f| <= e^M |f(z0)| => on |z - z0| <= R/4, "
        "|f'/f(z) - sum_{rho, |rho - z0| <= R/2} m_rho/(z - rho)| <= K (M + 1)/R (no zero count: the zeros in the half-radius "
        "disc are factored out, then maximum modulus, Borel-Caratheodory and Cauchy)",
    "RiemannLab.exists_vonMangoldt_sum_le":
        "sum Lambda(n) n^(-sigma) <= 1/(sigma - 1) + C on 1 < sigma <= 3 (-zeta'/zeta = 1/(sigma-1) - zeta_1'/zeta_1)",
    "RiemannLab.norm_logDeriv_LFunction_le":
        "Re s > 1, any psi mod N: |L'/L(s, psi)| <= sum Lambda(n) n^(-Re s) (-L'/L = sum psi(n) Lambda(n) n^(-s))",
    "RiemannLab.logDeriv_341":
        "sigma > 1: Re(3(-L'/L)(sigma, 1) + 4(-L'/L)(sigma + it, chi) + (-L'/L)(sigma + 2it, chi^2)) >= 0 (3 + 4cos + cos 2 >= 0)",
    "RiemannLab.norm_inv_LFunction_le_of_one_lt":
        "Re s > 1, any psi mod N: L(s, psi) != 0 and |1/L(s, psi)| <= 1 + 1/(Re s - 1) (Dirichlet series of mu psi)",
    "RiemannLab.exists_norm_LFunction_strip_le":
        "any psi mod N: |L(s, psi)| <= C (|Im s| + 3) on 1/4 <= Re s <= 4, |Im s| >= 1/4 (psi = 1 via zeta and Euler factors)",
    "RiemannLab.exists_zeroFree_LFunction":
        "chi != 1: L(rho, chi) = 0, |Im rho| >= 1/2 => Re rho <= 1 - c/log(|Im rho| + 3) (de la Vallee Poussin, via "
        "landau_logDeriv and logDeriv_341)",
    "RiemannLab.exists_norm_logDeriv_LFunction_le_log":
        "chi != 1: L != 0 and |L'/L(w, chi)| <= K log(|Im w| + 3) on |Im w| >= 1, 1 - c/log(|Im w| + 3) <= Re w <= 3",
    "RiemannLab.zeroFreeRegion_holds":
        "chi != 1, unconditional: ZeroFreeRegion chi c 1 for some c (|1/L| << log t by Gronwall from Re w = 1 + eta/log t)",
    "RiemannLab.exists_zeroFree_LFunction_gen":
        "any chi mod N (chi = 1 included): L(rho, chi) = 0, |Im rho| >= 1/2 => Re rho <= 1 - c/log(|Im rho| + 3)",
    "RiemannLab.exists_norm_logDeriv_LFunction_le_log_gen":
        "any chi mod N: L != 0 and |L'/L(w, chi)| <= K log(|Im w| + 3) on |Im w| >= 1, 1 - c/log(|Im w| + 3) <= Re w <= 3",
    "RiemannLab.zeroFreeRegion_holds_gen":
        "any chi mod N (chi = 1 included): ZeroFreeRegion chi c 1 for some c",
    "RiemannLab.exists_H_bound_uncond":
        "chi != 1, unconditional: H holomorphic, |H(s)| <= K e^(-|Im s|) on 0 <= Re s <= min(sigma_0, c_1/log(|Im s| + 3))",
    "RiemannLab.norm_fM_le_uncond":
        "chi != 1, unconditional: |f_chi(x)| <= C exp(-c' sqrt(log x)) for x >= 2 (constants ineffective)",
    "RiemannLab.norm_M_le_uncond":
        "chi != 1, unconditional: |M_chi(x)| <= C exp(-c' sqrt(log x)) for x >= 2 (constants ineffective)",
    "RiemannLab.truncNormSq_le_uncond":
        "chi != 1, unconditional, alpha < 1: int_0^X |M_chi|^2 x^(1-2alpha) <= C (1 + X^(2-2alpha) exp(-c' sqrt(log X)))",
    "RiemannLab.Hzeta_zero":
        "H_zeta(s) = -2 Gamma(s+1)/riemannZeta_1(1-2s) is -2 at s = 0 (poles of Gamma and zeta cancel)",
    "RiemannLab.Hzeta_eq_of_ne":
        "s != 0: H_zeta(s) = Gamma(s)/zeta(1-2s)",
    "RiemannLab.differentiableAt_Hzeta":
        "H_zeta is holomorphic at s with Re s > -1 when s = 0 or zeta(1-2s) != 0",
    "RiemannLab.mellin_Mzeta":
        "Mellin(M_zeta)(s) = Gamma(s)/zeta(1-2s) on -1 < Re s < 0, M_zeta = sum mu(n)/n e^(-x/n^2) (no constant term)",
    "RiemannLab.norm_riemannZeta_le_of_re_pos":
        "Re s > 0, s != 1: |zeta(s)| <= |s|/|s-1| + |s|/Re s (Abel summation continued by the identity theorem)",
    "RiemannLab.Mzeta_eq_mellinInv_left":
        "unconditional: M_zeta = inverse Mellin transform of H_zeta on Re s = -1/4",
    "RiemannLab.norm_inv_riemannZeta_le":
        "RH: |1/zeta(w)| <= C (|Im w| + 8)^K on 1/2 + d <= Re w <= 3, |Im w| >= 8 (Borel-Caratheodory)",
    "RiemannLab.riemannZeta_ne_zero_of_normFiniteZeta":
        "alpha < 1: finite norm of M_zeta at alpha => zeta(w) != 0 for Re w > 2alpha - 1, w != 1 (Step 1 threshold for zeta)",
    "RiemannLab.riemannHypothesis_of_finite_norm_zeta":
        "finite norms of M_zeta for all alpha in (3/4, 1) => RiemannHypothesis (Mathlib's)",
    "RiemannLab.norm_Hzeta_le":
        "RH, 0 < c' < 1/4: |H_zeta(s)| <= E (1 + Im^2 s)^-1 on -1/4 <= Re s <= c'",
    "RiemannLab.Mzeta_eq_mellinInv":
        "RH: M_zeta = inverse Mellin transform of H_zeta on Re s = c' in (0, 1/4)",
    "RiemannLab.finite_norm_zeta_of_RH":
        "RH => int_0^oo |M_zeta|^2 x^(1-2alpha) < oo for all alpha in (3/4, 1)",
    "RiemannLab.riemannHypothesis_iff_finite_norm_zeta":
        "RiemannHypothesis <=> int_0^oo |M_zeta|^2 x^(1-2alpha) < oo for all alpha in (3/4, 1) (Hardy-Littlewood 1918, L^2 form)",
    "RiemannLab.invZeta₁LineBound":
        "unconditional: riemannZeta_1(w) != 0 and |1/riemannZeta_1(w)| <= C (|Im w| + 2)^K on 1 <= Re w <= 3",
    "RiemannLab.differentiableOn_Hzeta_endpoint":
        "unconditional: H_zeta is holomorphic on -1/2 <= Re s <= 0",
    "RiemannLab.norm_Hzeta_le_endpoint":
        "unconditional: |H_zeta(s)| <= E (1 + Im^2 s)^-1 on -1/2 <= Re s <= 0",
    "RiemannLab.Mzeta_eq_mellinInv_zero":
        "unconditional: M_zeta = inverse Mellin transform of H_zeta on Re s = 0",
    "RiemannLab.integrableOn_Mzeta_endpoint":
        "unconditional: int_0^oo |M_zeta|^2 x^(-1) dx < oo (the alpha = 1 endpoint for zeta)",
    "RiemannLab.normMzeta_eq_countertermZeta_one":
        "unconditional: int_0^oo |M_zeta|^2 x^(-1) dx = C_zeta(1) = (1/2pi) int |H_zeta(iy)|^2 dy",
    "RiemannLab.towerZeta_bounded_iff_normFiniteZeta":
        "0 < alpha < 1, no RH: the zeta tower sums sum_(m<n) |c_m^zeta(alpha)|^2 are bounded iff "
        "int_0^oo |M_zeta|^2 x^(1-2alpha) < oo",
    "RiemannLab.towerZeta_tendsto_atTop_of_not_normFiniteZeta":
        "0 < alpha < 1: if the norm of M_zeta at alpha is infinite, the zeta tower sums tend to infinity",
    "RiemannLab.riemannHypothesis_iff_towerZeta_bounded":
        "RiemannHypothesis <=> the zeta tower sums are bounded for every alpha in (3/4, 1)",
    "RiemannLab.towerZeta_hasSum_countertermZeta_one":
        "unconditional: sum_m |c_m^zeta(1)|^2 = C_zeta(1) (Parseval in Majorana's tower at alpha = 1, zeta)",
    "RiemannLab.exists_zeroFree_riemannZeta":
        "unconditional: zeta(rho) = 0, |Im rho| >= 1/2 => Re rho <= 1 - c/log(|Im rho| + 3), some 0 < c <= 1/8 "
        "(de la Vallee Poussin for zeta)",
    "RiemannLab.zeroFreeRegion_zeta":
        "unconditional: zeta(w) != 0 and |1/zeta(w)| <= C log(|Im w| + 3) on |Im w| >= 1, 1 - c/log(|Im w| + 3) <= Re w <= 3",
    "RiemannLab.exists_Hzeta_bound_zfr":
        "unconditional: H_zeta holomorphic, |H_zeta(s)| <= K e^(-|Im s|) on 0 <= Re s <= min(sigma_0, c_1/log(|Im s| + 3))",
    "RiemannLab.norm_Mzeta_le_zfr":
        "unconditional: |M_zeta(x)| <= C exp(-c' sqrt(log x)) for x >= 2 (constants ineffective)",
    "RiemannLab.truncNormSqZeta_le_zfr":
        "unconditional, alpha < 1: int_0^X |M_zeta|^2 x^(1-2alpha) <= C (1 + X^(2-2alpha) exp(-c' sqrt(log X)))",
    "RiemannLab.vonMangoldt_sum_le_explicit":
        "explicit: sum_n Lambda(n) n^(-sigma) <= 1/(sigma - 1) + 1 for 1 < sigma <= 3",
    "RiemannLab.norm_riemannZeta_strip_le_explicit":
        "explicit: |zeta(s)| <= 11 (|Im s| + 3) on 1/4 <= Re s <= 4, |Im s| >= 1/4",
    "RiemannLab.landau_logDeriv_48":
        "explicit Landau lemma: |f'/f(z) - sum_(zeros u, |u - z0| <= R/2) m(u)/(z - u)| <= 48 (M + 1)/R on |z - z0| <= R/4 "
        "when |f| <= e^M |f(z0)| on |z - z0| <= R",
    "RiemannLab.riemannZeta₁_ne_zero_low":
        "explicit: riemannZeta_1(w) = (w - 1) zeta(w) != 0 for Re w >= 9/10, |Im w| <= 1/2",
    "RiemannLab.riemannZeta_zeroFree_explicit":
        "unconditional, explicit: zeta(rho) = 0, |Im rho| >= 1/2 => Re rho <= 1 - cZetaZFR/log(|Im rho| + 3) "
        "(cZetaZFR a numeral)",
    "RiemannLab.norm_inv_riemannZeta_le_explicit":
        "unconditional, explicit: zeta(w) != 0 and |1/zeta(w)| <= CZetaInv log(|Im w| + 3) on |Im w| >= 1, "
        "1 - (cZetaZFR/4)/log(|Im w| + 3) <= Re w <= 3",
    "RiemannLab.riemannZeta_ne_zero_low_explicit":
        "explicit: zeta(w) != 0 for Re w >= 9/10, |Im w| <= 1/2, w != 1",
    "RiemannLab.norm_Gamma_upper_strip_explicit":
        "explicit: |Gamma(z)| <= 100 (1 + |Im z|)^2 e^(-pi |Im z|/2) on -1/4 <= Re z <= 7/4, |z| >= 1/4",
    "RiemannLab.logDeriv_riemannZeta₁_ge_explicit":
        "explicit: Re riemannZeta_1'/riemannZeta_1(sigma) >= -2/3 for 1 <= sigma <= 3",
    "RiemannLab.norm_riemannZeta₁_ge_box":
        "explicit: |riemannZeta_1(w)| >= 1/10 on 9/10 <= Re w <= 3, |Im w| <= 1",
    "RiemannLab.riemannZeta_ne_zero_strip_explicit":
        "explicit: zeta(w) != 0 for |Im w| <= 1, Re w >= 1 - cZetaZFR/2, w != 1",
    "RiemannLab.Hzeta_bound_explicit":
        "unconditional, explicit: H_zeta holomorphic, |H_zeta(s)| <= KHzeta e^(-|Im s|) on "
        "0 <= Re s <= (cZetaZFR/16)/log(|Im s| + 3) (KHzeta a numeral)",
    "RiemannLab.norm_Mzeta_le_explicit":
        "unconditional, explicit: |M_zeta(x)| <= CMzeta exp(-cMzeta sqrt(log x)) for x >= 2 (CMzeta, cMzeta numerals)",
    "RiemannLab.landau_logDeriv_center":
        "Landau's lemma at the centre: |f'/f(z0) - sum m_u/(z0 - u)| <= (32/7)(M + 1)/R",
    "RiemannLab.rpow_midpoint_weight": "x^(1 - 2(a+b)/2) = x^((1-2a)/2) x^((1-2b)/2) for x > 0",
    "RiemannLab.counterterm_pick_psd_of_grh":
        "GRH => sum_{j,k} xi_j xi_k C((a_j + a_k)/2) >= 0 for nodes a_j in (3/4, 1) (Pick matrix PSD)",
    "RiemannLab.counterterm_midpoint_sq_le_of_grh": "GRH => C((a+b)/2)^2 <= C(a) C(b) on (3/4, 1)",
    "RiemannLab.not_grh_of_counterterm_pick_neg": "one negative value of the counterterm Pick form => not GRH(chi)",
    "RiemannLab.not_grh_of_counterterm_midpoint": "C(a) C(b) < C((a+b)/2)^2 for a, b in (3/4, 1) => not GRH(chi)",
    "RiemannLab.summable_zeros_exp_mul_log_pow":
        "GRH => sum_rho exp(-theta |Im rho|) log(|Im rho| + 8)^k < oo for theta > 0",
    "RiemannLab.zeroL2Log_of_coef_exp":
        "GRH, mult <= K, |zeroCoef_j(rho)| <= A exp(-theta |Im rho|), theta > 0 => ZeroL2Log chi K",
    "RiemannLab.zeroCoef_zero_of_mult_eq_one": "simple zero => zeroCoef_0(rho) = Gamma((1-rho)/2) / (2 L'(rho))",
    "RiemannLab.zeroL2Log_of_deriv_lower":
        "GRH, simple zeros, exp(-theta |Im rho|) <= A |L'(rho)| with theta < pi/4 => ZeroL2Log chi K for all K",
    "RiemannLab.lag_exp_integral":
        "int_0^oo e^(-s x) lag_m^a(2x) dx = m!/Gamma(m+a+1) (1/s) sum_{i<=m} bb_i (1 - 2/s)^(m-i) (exact Laplace transform of a level)",
    "RiemannLab.Dm_sub_eq":
        "D_m(q) - D_m(1) = sum_{k=1}^m dd_k (-1)^k (q^k - 1) + (-1)^m (q^(m+1) - 1)",
    "RiemannLab.Dm_eq":
        "D_m(q) = bb_m + sum_{k=1}^m dd_k (-1)^k q^k + (-1)^m q^(m+1)",
    "RiemannLab.bb_pos":
        "bb_i(a) = Gamma(a+i)/(Gamma(a) i!) > 0 for a > 0",
    "RiemannLab.bb_le_one":
        "bb_i(a) <= 1 for 0 < a <= 1",
    "RiemannLab.dd_nonneg":
        "dd_k = bb_(m-k) - bb_(m-k+1) >= 0 for 0 < a <= 1",
    "RiemannLab.sum_dd_eq":
        "sum_{k=1}^m dd_k = 1 - bb_m",
    "RiemannLab.factorial_div_Gamma_le":
        "m!/Gamma(m+a+1) <= (m+a)^(-a) for 0 < a <= 1 (log-convexity of Gamma)",
    "RiemannLab.levelNorm_sq_le":
        "(N_m m!/Gamma(m+2 alpha))^2 <= 2^(2 alpha) (m + 2 alpha - 1)^(-(2 alpha - 1)) for 1/2 < alpha <= 1",
    "RiemannLab.abel_alt_bound":
        "|sum_{k=1}^m d_k (-1)^k v_k| <= 2B(1 + log m) m^(-1/2) for nondecreasing 0 <= d_k <= 1/(m-k+1), |v_k - v_(k+1)| <= B k^(-1/2), v_(m+1) = 0",
    "RiemannLab.tail_weight_shift":
        "int_X^oo |f|^2 x^(1-2 alpha) <= X^(2 alpha' - 2 alpha) int_0^oo |f|^2 x^(1-2 alpha') for alpha' <= alpha, X >= 1",
    "RiemannLab.Gt_summable":
        "unconditional: the series G(k) = sum_n coef_n (q_n^k - 1) converges absolutely, q_n = (1-b_n)/(1+b_n)",
    "RiemannLab.norm_Gt_succ_sub_le":
        "unconditional: |G(k+1) - G(k)| <= C k^(-1/2)",
    "RiemannLab.norm_Gt_sub_fM_le":
        "unconditional: |G(k) - fM(2k)| <= C k^(-1/2)",
    "RiemannLab.norm_fM_sub_le":
        "unconditional: |fM(x) - fM(y)| <= C (y - x) x^(-1/2) for 1 <= x <= y <= x + 2",
    "RiemannLab.towerCoeff_eq_tsum_integral":
        "unconditional: c_m = N_m (sum_n coef_n int e^(-x) lag_m(2x)(e^(-b_n x) - 1) - C_chi int e^(-x) lag_m(2x)(e^(-x) - 1)) (tsum and integral swapped)",
    "RiemannLab.towerCoeff_eq_alt":
        "unconditional: c_m(alpha) = (N_m/2)(sum_{k=1}^m dd_k (-1)^k G(k) + (-1)^m G(m+1)) (exact tower coefficients of f_chi)",
    "RiemannLab.sum_fM_sq_le_integral":
        "sum_{m=n}^{M-1} (m+1)^(-a) |f(2m+2)|^2 <= C int_{2n}^oo |f|^2 x^(1-2 alpha) + C n^(-a), a = 2 alpha - 1",
    "RiemannLab.dd_le_inv":
        "dd_k <= 1/(m - k + 1) for 0 < a <= 1",
    "RiemannLab.dd_mono":
        "dd_k <= dd_(k+1) for 0 < a <= 1",
    "RiemannLab.towerCoeff_pointwise":
        "unconditional: |c_m(alpha)| <= C (m+1)^(-a/2) (|f(2m+2)| + (m+1)^(-1/2)(1 + log(m+1)))",
    "RiemannLab.tower_tail_grh_partial":
        "GRH => sum_{m=n}^{M-1} |c_m(alpha)|^2 <= C n^(2 alpha' - 2 alpha) for 3/4 < alpha' < alpha <= 1",
    "RiemannLab.tower_tail_grh":
        "GRH => sum_{m>=n} |c_m(alpha)|^2 <= C n^(2 alpha' - 2 alpha) for 3/4 < alpha' < alpha <= 1 (tail rate of Majorana's tower)",
    "RiemannLab.levelN_lower":
        "(m+1)^(-a/2) <= N_m = levelNorm m!/Gamma(m+2 alpha) for 1/2 < alpha <= 1",
    "RiemannLab.fM_le_towerCoeff":
        "unconditional: |f(2m+2)| <= C (m+1)^(a/2) |c_m(alpha)| + C (m+1)^(-1/2)(1 + log(m+1)) (lower pointwise bound)",
    "RiemannLab.integral_tail_le_of_tower":
        "unconditional: int_{2n}^{2M} |f|^2 x^(1-2 alpha) <= C sum_{m=n}^{M-1} |c_m|^2 + C n^(-a/2)",
    "RiemannLab.normFinite_of_tower_tail":
        "tower tail <= C n^(2 alpha' - 2 alpha) at alpha => NormFinite at every alpha'' in (alpha', alpha) (dyadic blocks)",
    "RiemannLab.grh_of_tower_tail":
        "chi primitive: the tower tail rate at ONE alpha in (3/4, 1] => GRH(chi)",
    "RiemannLab.grh_iff_tower_tail":
        "chi primitive: GRH(chi) <=> sum_{m>=n} |c_m(alpha)|^2 << n^(2 alpha' - 2 alpha) for all alpha' in (3/4, alpha), at any single alpha in (3/4, 1]",
    "RiemannLab.re_le_of_tower_tail":
        "unconditional: tower tail <= C n^(2 alpha' - 2 alpha) at one alpha in (3/4, 1], alpha' in (3/4, alpha) => Re rho <= 2 alpha' - 1 for every nontrivial zero",
    "RiemannLab.not_tower_tail_of_zero":
        "unconditional detection: a zero rho rules out sum_{m>=n} |c_m(alpha)|^2 <= C n^(-eta) for 2 alpha - 1 - Re rho < eta < 2 alpha - 3/2",
    "RiemannLab.tower_tail_le_integral_tail":
        "unconditional transfer: int_1^oo |f|^2 x^(1-2 alpha) < oo => sum_{m=n}^{M-1} |c_m|^2 <= K1 int_{2n}^oo |f|^2 x^(1-2 alpha) + K2 n^(5/4 - 2 alpha), alpha in (3/4, 1]",
    "RiemannLab.integral_tail_le_tower_tail":
        "unconditional transfer: tower square-summable => int_{2n}^oo |f|^2 x^(1-2 alpha) <= K3 sum_{m>=n} |c_m|^2 + K3 n^(-(2 alpha - 1)/2)",
    "RiemannLab.tower_tail_rate_of_mean_square":
        "unconditional: int_X^2X |f|^2 <= B X^(1-2 sigma) with 1 - alpha < sigma <= 3/8 => sum_{m=n}^{M-1} |c_m|^2 <= C n^(2 - 2 alpha - 2 sigma)",
    "RiemannLab.tower_tail_grh_partial_explicit":
        "GRH => sum_{m=n}^{M-1} |c_m(alpha)|^2 <= towerConst chi alpha (int_0^oo |f|^2 x^(1-2 alpha')) n^(2 alpha' - 2 alpha)",
    "RiemannLab.towerConst_eq":
        "towerConst chi alpha I = 2 (3 + 7 pi^2/2 + 3 |C_chi|)^2 ((6 + (pi^2/6 + |C_chi|)^2/(2 alpha - 1)) (I + 1) + 81/(2 alpha - 5/4))",
    "RiemannLab.tower_tail_grh_explicit":
        "GRH => sum_{m>=n} |c_m(alpha)|^2 <= towerConst chi alpha (counterterm chi alpha') n^(2 alpha' - 2 alpha), 3/4 < alpha' < alpha <= 1 (explicit constant)",
    "RiemannLab.LaplaceMix.coeff_eq_alt":
        "any Laplace mixture f = sum w_n (e^(-beta_n x) - 1), beta_n in [0,1], sum |w_n| sqrt(beta_n) < oo: exact tower coefficients c_m = (N_m/2)(sum_k d_k (-1)^k G(k) + (-1)^m G(m+1))",
    "RiemannLab.LaplaceMix.coeff_pointwise":
        "any Laplace mixture: |c_m(alpha)| <= (3 + 24 S)(m+1)^(-a/2)(|f(2m+2)| + (m+1)^(-1/2)(1 + log(m+1))), S = half-moment",
    "RiemannLab.LaplaceMix.coeff_tail_le_integral_tail":
        "any Laplace mixture, unconditional, explicit: sum_{m=n}^{M-1} |c_m|^2 <= K1(S, alpha) int_{2n}^oo |f|^2 x^(1-2 alpha) + K2(S, alpha) n^(5/4 - 2 alpha)",
    "RiemannLab.LaplaceMix.f_le_coeff":
        "any Laplace mixture: |f(2m+2)| <= C (m+1)^(a/2) |c_m| + C (m+1)^(-1/2)(1 + log(m+1)) (lower pointwise bound)",
    "RiemannLab.LaplaceMix.integral_tail_le_coeff_tail":
        "any Laplace mixture: tower square-summable => int_{2n}^oo |f|^2 x^(1-2 alpha) <= K3 sum_{m>=n} |c_m|^2 + K3 n^(-a/2)",
    "RiemannLab.mixChi_coeff":
        "f_chi = fM chi is the Laplace mixture mixChi chi (atom -C_chi at beta = 1, coef chi n at 1/n^2); its tower coefficients are towerCoeff chi",
    "RiemannLab.towerCoeffZeta_pointwise":
        "zeta: |c_m^zeta(alpha)| <= (3 + 24 S_zeta)(m+1)^(-a/2)(|M_zeta(2m+2)| + (m+1)^(-1/2)(1 + log(m+1))) (via mixZeta)",
    "RiemannLab.towerZeta_tail_le_integral_tail":
        "zeta, unconditional: zeta tower tail <= K1 int_{2n}^oo |M_zeta|^2 x^(1-2 alpha) + K2 n^(5/4 - 2 alpha)",
    "RiemannLab.integral_tail_le_towerZeta_tail":
        "zeta, unconditional: zeta tower square-summable => int_{2n}^oo |M_zeta|^2 x^(1-2 alpha) <= K3 sum_{m>=n} |c_m^zeta|^2 + K3 n^(-a/2)",
    "RiemannLab.LaplaceMix.coeff_tail_rate_of_mean_square":
        "any Laplace mixture: int_X^2X |f|^2 <= B X^(1-2 sigma), 1 - alpha < sigma <= 3/8 => tower square-summable and sum_{m>=n} |c_m|^2 <= C n^(2 - 2 alpha - 2 sigma)",
    "RiemannLab.LaplaceMix.coeff_tail_lower_of_mean_square":
        "any Laplace mixture: tower square-summable, int_X^2X |f|^2 >= c X^(1-2 sigma) for X >= X0, 1 - alpha <= sigma < 3/4 - alpha/2 => sum_{m>=n} |c_m|^2 >= c' n^(2 - 2 alpha - 2 sigma)",
    "RiemannLab.LaplaceMix.coeff_tail_two_sided":
        "any Laplace mixture with two-sided mean-square decay X^(1-2 sigma): sum_{m>=n} |c_m|^2 is between c n^p and C n^p, p = 2 - 2 alpha - 2 sigma",
    "RiemannLab.dyadicMix_upper":
        "dyadic bump mixture f = sum_j 2^(-j sigma)(e^(-x 2^-j) - e^(-x 2^(1-j))): |f(x)| <= C x^(-sigma) for x >= 1, 0 < sigma < 1/2",
    "RiemannLab.dyadicMix_lower":
        "dyadic bump mixture: |f(x)| >= c x^(-sigma) for x >= 1, c > 0",
    "RiemannLab.dyadicMix_tower_tail":
        "model term: the dyadic mixture with x^(-sigma) decay has c n^(2-2alpha-2sigma) <= sum_{m>=n} |c_m(alpha)|^2 <= C n^(2-2alpha-2sigma) (1 - alpha < sigma <= 3/8, sigma < 3/4 - alpha/2)",
    "RiemannLab.dyadicMix_tower_tail_of_zero_model":
        "model of one zero, sigma = (1 - beta)/2, 1/2 < beta < 1, (1+beta)/2 < alpha <= 1: sum_{m>=n} |c_m(alpha)|^2 is between c n^(1+beta-2alpha) and C n^(1+beta-2alpha)",
    "RiemannLab.MeasMix.coeff_eq_alt":
        "continuous Laplace mixture f = int_0^oo w(u)(e^(-ux) - 1) du, int |w| sqrt(u) < oo (unbounded nodes): exact tower coefficients via the discrete twin G (Fubini)",
    "RiemannLab.MeasMix.norm_G_succ_sub_le":
        "continuous mixture: |G(k+1) - G(k)| <= 2H k^(-1/2), H = int |w| sqrt(u) (nodes u > 1 included, q(u) < 0)",
    "RiemannLab.MeasMix.norm_G_sub_f_le":
        "continuous mixture: |G(k) - f(2k)| <= 4H k^(-1/2)",
    "RiemannLab.TowerSys.coeff_pointwise":
        "any tower system (discrete or continuous mixture): |c_m(alpha)| <= (3 + 24 S)(m+1)^(-a/2)(|f(2m+2)| + (m+1)^(-1/2)(1 + log(m+1)))",
    "RiemannLab.TowerSys.coeff_tail_two_sided":
        "any tower system with two-sided mean-square decay X^(1-2 sigma): c n^p <= sum_{m>=n} |c_m|^2 <= C n^p, p = 2 - 2 alpha - 2 sigma",
    "RiemannLab.dsDensity_half_moment":
        "the density Gamma(s)^-1 (u^(s-1) - 1_(u>1)(u-1)^(s-1)) of x^(-s)(1 - e^(-x)) has finite half-moment for 0 < Re s < 1/2",
    "RiemannLab.dsMix_f":
        "x^(-s)(1 - e^(-x)) = int_0^oo rho_s(u)(e^(-ux) - 1) du for x > 0, 0 < Re s < 1/2",
    "RiemannLab.modelCoeff_tail":
        "T1c: the model term D_s(x) = x^(-s)(1 - e^(-x)) has c n^(2-2alpha-2Re s) <= sum_{m>=n} |c_m(alpha)|^2 <= C n^(2-2alpha-2Re s) (1 - alpha < Re s <= 3/8, Re s < 3/4 - alpha/2)",
    "RiemannLab.modelCoeff_tail_of_zero":
        "T1c, one zero: s = (1 - rho)/2, 1/2 < Re rho < 1, (1+Re rho)/2 < alpha <= 1: tower tail of D_s is of order n^(1 + Re rho - 2 alpha)",
    "RiemannLab.zetaTail_integral_le":
        "unconditional, explicit: int_X^oo |M_zeta|^2 x^(-1) <= CMzeta^2 (sqrt(log X)/cMzeta + 1/(2 cMzeta^2)) exp(-2 cMzeta sqrt(log X)), X >= 2",
    "RiemannLab.towerZeta_summable_one":
        "unconditional: the zeta tower at alpha = 1 is square-summable",
    "RiemannLab.towerZeta_tsum_tail_explicit_one":
        "T3c, unconditional, explicit: sum_{m>=n} |c_m^zeta(1)|^2 <= KZetaTail (CMzeta^2 (sqrt(log 2n)/cMzeta + 1/(2cMzeta^2)) exp(-2 cMzeta sqrt(log 2n)) + n^(-3/4))",
    "RiemannLab.TowerSys.coeff_tail_le_integral_tail_eps":
        "unconditional: sum_{n<=m<M} |c_m|^2 <= K1 int_{2n}^oo |f|^2 x^(1-2alpha) + K2 n^(1+eps-2alpha), 0 < eps < 2alpha-1, any tower system",
    "RiemannLab.TowerSys.integral_tail_le_coeff_tail_eps":
        "unconditional: int_{2n}^oo |f|^2 x^(1-2alpha) <= K3 sum_{m>=n} |c_m|^2 + K3 n^(-(2alpha-1)+eps), any tower system",
    "RiemannLab.TowerSys.coeff_tail_two_sided_half":
        "unconditional: two-sided tail rate n^(2-2alpha-2sigma) for 1/2 < alpha <= 1, 1-alpha < sigma < 1/2, from two-sided dyadic mean-square bounds",
    "RiemannLab.dsDensityK_half_moment":
        "half-moment of the density of x^(-s)(1-e^(-x))^K is finite, K >= 1, 0 < Re s < 1/2",
    "RiemannLab.dsMixK_f":
        "x^(-s)(1-e^(-x))^K is a continuous Laplace mixture, K >= 1, 0 < Re s < 1/2",
    "RiemannLab.modelCoeffK_tail":
        "T1c, general K >= 1: tower tail of x^(-s)(1-e^(-x))^K is of order n^(2-2alpha-2Re s) for 1/2 < alpha <= 1, 1-alpha < Re s < 1/2",
    "RiemannLab.modelCoeff_tail_half":
        "T1c, K = 1 on the full range 1-alpha < Re s < 1/2",
    "RiemannLab.modelCoeffK_tail_of_zero":
        "T1c, one zero, any K >= 1: s = (1-rho)/2, 0 < Re rho, (1+Re rho)/2 < alpha <= 1: tail of order n^(1 + Re rho - 2 alpha)",
    "RiemannLab.DirSeq.mellin_Mt":
        "for any DirSeq A (Dirichlet series a, abs. convergent on Re w > 1, entire inverse D): Mellin of Mt_A = Gamma(s)/D(1-2s) on -1 < Re s < 0",
    "RiemannLab.DirSeq.D_ne_zero_of_normFinite":
        "single-alpha converse for a DirSeq: finite norm of M_A at alpha < 1 => D(w) != 0 for Re w > 2 alpha - 1",
    "RiemannLab.DirSeq.normFinite_of_tower_tail":
        "DirSeq: tower tail sum_{m>=n} |c_m(alpha)|^2 <= C n^(-eta) => finite norm of M_A at every alpha'' < 1 with alpha - min(eta,(2alpha-1)/2)/2 < alpha''",
    "RiemannLab.DirSeq.not_tower_tail_of_zero":
        "DirSeq detection: a zero rho of D with alpha - 1/2 < Re rho rules out tower tail rate n^(-eta), eta > max(0, 2alpha-1-Re rho)",
    "RiemannLab.LSeries_plantedFactor":
        "planted factor: sum_k 2^(k beta0) 2^(-k w) = 1/(1 - 2^(beta0 - w)), Re w > beta0",
    "RiemannLab.plantedD_eq_zero":
        "planted zeros: L(w,chi)(1 - 2^(beta0 - w)) = 0 at w = beta0 + 2 pi i k/log 2",
    "RiemannLab.ofChar_M":
        "the DirSeq of L(.,chi) itself has M = M chi",
    "RiemannLab.planted_not_tower_tail":
        "T4b, unconditional: planted series L(chi)(1 - 2^(beta0 - w)), 1/2 < beta0 < 1: no tower tail rate n^(-eta) for eta > max(0, 2alpha-1-beta0), 1/2 < alpha <= 1",
    "RiemannLab.TowerSys.coeff_pointwise_sharp":
        "unconditional: O(1/k) bounds on G give |c_m| <= C (m+1)^(-(2alpha-1)/2) (|f(2m+2)| + (m+1)^(-1)(1+log(m+1)))",
    "RiemannLab.TowerSys.coeff_tail_rate_sharp":
        "unconditional: O(1/k) G bounds + x^(-1) Lipschitz bound + dyadic mean square X^(1-2sigma): tail <= C n^(2-2alpha-2sigma) for 1-alpha < sigma < 1",
    "RiemannLab.dsDensityK_half_moment2":
        "half-moment of the density of x^(-s)(1-e^(-x))^K is finite for K >= 2, 0 < Re s < 3/2",
    "RiemannLab.dsMixK2_G_sub_f_le":
        "discrete twin of x^(-s)(1-e^(-x))^K, K >= 2, 0 < Re s < 1: |G(k) - f(2k)| <= C/k",
    "RiemannLab.modelCoeffK_tail_upper_sharp":
        "T4b part 2: K >= 2, 1/2 < alpha <= 1, 1-alpha < Re s < 1: tower tail of x^(-s)(1-e^(-x))^K <= C n^(2-2alpha-2Re s)",
    "RiemannLab.dsDensityK_norm_le_largeK":
        "K-th order density bound: |rho_{s,K}(u)| <= C u^(Re s - 1 - K) for u >= 2K, K >= 1",
    "RiemannLab.dsDensityK_half_momentK":
        "half-moment of the density of x^(-s)(1-e^(-x))^K is finite for 0 < Re s < K - 1/2",
    "RiemannLab.TowerSys.coeff_tail_upper_log":
        "unconditional: dyadic mean square X^(1-2sigma), sigma >= 1/2: tower tail <= C n^(1-2alpha)(1+log n)^2",
    "RiemannLab.modelCoeffK_tail_upper_log":
        "T1c-trivial: 1/2 <= Re s < K - 1/2, 1/2 < alpha <= 1: tower tail of x^(-s)(1-e^(-x))^K <= C n^(1-2alpha)(1+log n)^2",
    "RiemannLab.modelCoeffK_tail_upper_log_one":
        "T1c-trivial, trivial zero of odd chi: s = 1, K = 2",
    "RiemannLab.modelCoeffK_tail_upper_log_three_halves":
        "T1c-trivial, zeta small-x part: s = 3/2, K = 3",
    "RiemannLab.integrableOn_fM_of_theta":
        "unconditional: Theta_chi < 2alpha-1, 3/4<alpha<1 => int_0^oo |f_chi|^2 x^(1-2alpha) < oo",
    "RiemannLab.tower_tail_theta_explicit":
        "unconditional: Theta_chi < 2alpha'-1, 3/4<alpha'<alpha<=1 => tower tail <= towerConst * n^(2alpha'-2alpha)",
    "RiemannLab.re_le_of_tower_rate":
        "unconditional: tower tail rate n^(-eta) at alpha in (1/2,1] => every zero has Re rho <= 2alpha-1-min(eta, alpha-1/2)",
    "RiemannLab.tailRate_of_lt_theta":
        "every e < 2alpha-1-Theta_chi is a tower tail rate (alpha in (3/4,1])",
    "RiemannLab.quasiGRH_of_tailRate":
        "any tail rate e > 0 implies Theta_chi < 1",
    "RiemannLab.grh_of_tailRate":
        "the GRH rate e = 2alpha-3/2 at one alpha in (3/4,1] implies GRH (primitive chi)",
    "RiemannLab.le_of_tailRate":
        "every tail rate e at alpha in (1/2,1) satisfies e <= 2alpha-1-Theta_chi (primitive chi, zeros nonempty)",
    "RiemannLab.tail_exponent_eq_theta":
        "Track 1: sup of tower tail exponents at alpha in (3/4,1) is exactly 2alpha-1-Theta_chi",
    "RiemannLab.tail_exponent_eq_theta_one":
        "Track 1 at alpha=1: sup of tail exponents capped at 1/2 is 1-Theta_chi (QuasiGRH)",
    "RiemannLab.Interval.QI.mem_mul":
        "rational interval arithmetic: sound multiplication (four corners)",
    "RiemannLab.Interval.CB.mem_mul":
        "complex box arithmetic: sound multiplication",
    "RiemannLab.Interval.CB.mem_round":
        "outward rounding of complex boxes to denominator 2^p is sound",
    "RiemannLab.Interval.mem_cexpBox":
        "certified complex exp on a box: scaling by 2^-k, Taylor + Complex.exp_bound remainder, k squarings",
    "RiemannLab.Interval.log_mem_of_logCheck":
        "certified log of a positive rational from a kernel-checked exp enclosure",
    "RiemannLab.Interval.mem_cpowNegBox":
        "certified n^(-s) = exp(-(log n) s) on a box",
    "RiemannLab.Interval.log_two_mem":
        "kernel-checked (decide +kernel) enclosure of log 2 of width 4.1e-31",
    "RiemannLab.Interval.log_three_mem":
        "kernel-checked enclosure of log 3 of width 4.1e-31",
    "RiemannLab.Interval.exp_one_demo":
        "kernel-checked enclosure of e of width 4.1e-31",
    "RiemannLab.Interval.cpow_two_demo":
        "kernel-checked |2^(-(1/2+14i)) - w| <= 1e-25 for an explicit rational w",
    "RiemannLab.tailRate_one_zero":
        "unconditional: at alpha=1 the tower is square-summable, so 0 is a tail rate",
    "RiemannLab.exists_tailRate_one_pos_iff":
        "a tail rate e > 0 at alpha=1 exists iff QuasiGRH chi",
    "RiemannLab.tail_exponent_eq_theta_one'":
        "Track 1 at alpha=1, unconditional: sup of tail exponents capped at 1/2 is 1-Theta_chi",
    "RiemannLab.EM.em_finite":
        "finite Euler-Maclaurin formula on [N, M] with periodic Bernoulli remainder (any order p)",
    "RiemannLab.EM.hurwitzZeta_eq_em":
        "Euler-Maclaurin for Hurwitz zeta: zeta(s,a) = emMain + emRem on Re s > 1-2K, s != 1 (analytic continuation)",
    "RiemannLab.EM.riemannZeta_eq_em":
        "Euler-Maclaurin for riemannZeta on Re s > 1-2K, s != 1",
    "RiemannLab.EM.norm_emRem_le":
        "explicit Euler-Maclaurin remainder bound |(s)_2K| |B_2K| |(N+a)^-s| / ((2K)! (Re s+2K-1) (N+a)^(2K-1))",
    "RiemannLab.EM.chi4_isPrimitive":
        "chi_-4 (from ZMod.χ₄) is a primitive Dirichlet character mod 4",
    "RiemannLab.EM.LFunction_chi4_eq":
        "L(s, chi_-4) = 4^-s (zeta(s,1/4) - zeta(s,3/4)) for all s",
    "RiemannLab.EM.mem_zetaEMBox":
        "certified box evaluator for riemannZeta (Euler-Maclaurin + interval arithmetic) is sound",
    "RiemannLab.EM.mem_lchi4EMBox":
        "certified box evaluator for L(s, chi_-4) is sound",
    "RiemannLab.EM.zeta_half_14":
        "kernel-checked |zeta(1/2+14i) - (0.022241143 - 0.103258123 i)| <= 1e-6",
    "RiemannLab.EM.zeta_near_first_zero":
        "kernel-checked |zeta(1/2 + 14.134725 i)| < 1e-5",
    "RiemannLab.EM.lchi4_near_first_zero":
        "kernel-checked |L(1/2 + 6.020949 i, chi_-4)| < 1e-5",
    "RiemannLab.Cert.Bl.mem_bexp":
        "fixed-point (2^-64) complex ball exponential is sound (Taylor + exp_bound + squaring)",
    "RiemannLab.Cert.Bl.mem_log_of_logOK":
        "kernel log check of a positive rational with the ball exponential is sound",
    "RiemannLab.Cert.TM.mem_mul":
        "first-order Taylor-model multiplication on a disc is sound",
    "RiemannLab.Cert.TM.ne_zero_of_nz":
        "a Taylor model with |a| > |b| rho + e does not vanish on the disc",
    "RiemannLab.Cert.covOK_sound":
        "binary subdivision cover: all leaves pass the test => property on the root rectangle",
    "RiemannLab.Cert.zetaLeaf_sound":
        "leaf test (Taylor-model Euler-Maclaurin for (s-1) zeta) => zeta(s) != 0 on the leaf, s != 1",
    "RiemannLab.Cert.chi4Leaf_sound":
        "leaf test (Taylor-model Euler-Maclaurin for zeta(s,1/4)-zeta(s,3/4)) => L(s, chi_-4) != 0 on the leaf",
    "RiemannLab.Cert.riemannZeta_ne_zero_of_im_le_14":
        "M1: riemannZeta s != 0 for 0 < Im s <= 14 (kernel-checked box cover + Mathlib for Re s >= 1, Re s <= 0)",
    "RiemannLab.Cert.LFunction_chi4_ne_zero_of_im_le_6":
        "M1: L(s, chi_-4) != 0 for 0 < Im s <= 6 (kernel-checked box cover + Mathlib, chi_-4 primitive)",
    "RiemannLab.Arg.rectBdryInt_logDeriv_eq_sum":
        "argument principle for rectangles: boundary integral of f'/f = 2 pi i * sum of orders of the interior zeros",
    "RiemannLab.Arg.winding_eq_count":
        "winding number of f on a rectangle boundary = number of interior zeros with multiplicity",
    "RiemannLab.Arg.sum_segInt_logDeriv_eq":
        "direction-label winding lemma: on a closed polygon with half-plane labels, the integral of f'/f = (pi/4) i * sum of label steps",
    "RiemannLab.Arg.rectBdryInt_logDeriv_of_cert":
        "rectangle certificate (breakpoints + labels): boundary integral of f'/f = (pi/4) i * cyclic label-step sum",
    "RiemannLab.Arg.analyticOrderAt_riemannZeta_one_sub_conj":
        "zeros of zeta in the strip are symmetric under s -> 1 - conj s with equal multiplicity",
    "RiemannLab.Arg.LFunction_chi4_conj":
        "L(conj s, chi_-4) = conj L(s, chi_-4)",
    "RiemannLab.Arg.eq_half_and_simple_of_count_eq_one":
        "symmetric rectangle (x0 + x1 = 1) with zero count 1: the zero is simple and on Re s = 1/2",
    "RiemannLab.Arg.rectZeroCount_eq_of_cert":
        "zero count in a rectangle from a certificate with label sum 8N is N",
    "RiemannLab.Arg.ne_zero_of_cert_zero":
        "certificate with label sum 0: the closed rectangle is zero-free",
    "RiemannLab.Arg.riemannZeta_unique_zero_of_cert":
        "certificate with label sum 8 on a symmetric rectangle: zeta has exactly one zero there, simple, on Re s = 1/2",
    "RiemannLab.Arg.LFunction_chi4_unique_zero_of_cert":
        "same for L(s, chi_-4)",
    "RiemannLab.Cert.TM.inHalfPlane_of_hp":
        "Taylor-model half-plane test (Cauchy-Schwarz) is sound",
    "RiemannLab.Cert.ICert.pieceOK_of_chk":
        "kernel-checked segment covers discharge the half-plane label condition on every boundary piece",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_20":
        "M2: the only zero of zeta with 0 < Im s <= 20 is 1/2 + i gamma, 14.134 < gamma < 14.135, and it is simple",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_8":
        "M2: the only zero of L(s, chi_-4) with 0 < Im s <= 8 is 1/2 + i gamma, 6.020 < gamma < 6.021, simple",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_20_ncard":
        "N(20) = 1 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_8_ncard":
        "N(8) = 1 for L(s, chi_-4)",
    "RiemannLab.Cert.three_assemble":
        "the zero set up to height T is the union of the zero set up to T0 and of two overlapping big rectangles",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_30":
        "the zeros of zeta with 0 < Im s <= 30 are exactly 1/2 + i gamma_j, gamma in (14.134, 14.135), (21.022, 21.023), (25.010, 25.011), all simple",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_15":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 15 are exactly 1/2 + i gamma_j, gamma in (6.020, 6.021), (10.243, 10.244), (12.988, 12.989), all simple",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_30_ncard":
        "N(30) = 3 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_15_ncard":
        "N(15) = 3 for L(s, chi_-4)",
    "RiemannLab.Cert.extend_zero_set":
        "the zero set up to height T is the zero set up to T0 plus the one zero of a big rectangle covering (T0, T]",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_50":
        "the zeros of zeta with 0 < Im s <= 50 are exactly ten simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_25":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 25 are exactly seven simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_50_ncard":
        "N(50) = 10 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_25_ncard":
        "N(25) = 7 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_75":
        "the zeros of zeta with 0 < Im s <= 75 are exactly eighteen simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_35":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 35 are exactly twelve simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_75_ncard":
        "N(75) = 18 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_35_ncard":
        "N(35) = 12 for L(s, chi_-4)",
    "RiemannLab.countertermE_eq_ofReal":
        "C_E(alpha) = ofReal C(alpha) when |H|^2 is integrable on the line Re s = 1 - alpha (C_E in [0, oo])",
    "RiemannLab.countertermE_eq_top_of_zero":
        "unconditional: L(rho, chi) = 0, Re rho = 2 alpha - 1, alpha < 1 => C_E(alpha) = oo (the pole)",
    "RiemannLab.LFunction_ne_zero_of_countertermE_lt_top":
        "C_E(alpha) < oo, alpha < 1 => L(rho, chi) != 0 on Re rho = 2 alpha - 1",
    "RiemannLab.grh_of_countertermE_lt_top":
        "chi primitive, != 1: C_E(alpha) < oo for all alpha in (3/4, 1) => GRH(chi)",
    "RiemannLab.grh_iff_countertermE_lt_top":
        "chi primitive, != 1: GRH(chi) <=> C_E(alpha) < oo for all alpha in (3/4, 1)",
    "RiemannLab.grh_of_finPropHypE_finAE":
        "endpoint-guarded Pick inequality (FinPropHypE, propagates finiteness) and FinAE => GRH(chi)",
    "RiemannLab.finPropHypE_of_grh": "GRH => FinPropHypE (endpoint-guarded two-node Pick inequality for C_E)",
    "RiemannLab.finAE_of_grh": "GRH => FinAE (C_E < oo on all of (3/4, 1))",
    "RiemannLab.grh_iff_finPropHypE_finAE":
        "chi primitive, != 1: GRH(chi) <=> FinPropHypE chi /\\ FinAE chi (finiteness-propagation variant)",
    "RiemannLab.exists_pick_violation":
        "f : R -> [0, oo] measurable, finite a.e. near a0, f(a) >= c/|a - a0| near a0 => some a, b with f(a), f(b), "
        "f((a+b)/2) finite and f(a) f(b) < f((a+b)/2)^2 (Steinhaus)",
    "RiemannLab.countertermE_blowup":
        "unconditional: L(rho, chi) = 0, Re rho = 2 alpha0 - 1, alpha0 < 1 => C_E(alpha) >= c/|alpha - alpha0| near alpha0",
    "RiemannLab.measurable_countertermE": "alpha -> C_E(alpha) is measurable",
    "RiemannLab.pickHypF_of_grh": "GRH => PickHypF (two-node Pick inequality for C_E, guarded at a, b and (a+b)/2)",
    "RiemannLab.grh_of_pickHypF_finAE": "chi primitive, != 1: PickHypF chi and FinAE chi => GRH(chi)",
    "RiemannLab.grh_iff_pickHypF_finAE":
        "chi primitive, != 1: GRH(chi) <=> PickHypF chi /\\ FinAE chi (a reformulation; PickHypF is the named gap; "
        "FinAE is proved, finAE_of_ne_one)",
    "RiemannLab.measurable_complex_Gamma": "Complex.Gamma is measurable (pointwise limit of GammaSeq)",
    "RiemannLab.normF_eq_counterterm_of_zeroFree":
        "L(w, chi) != 0 for Re w > theta, 0 <= theta < 1 => int_0^oo |f_chi|^2 x^(1-2alpha) dx = C(alpha) "
        "for alpha in ((1+theta)/2, 1)",
    "RiemannLab.counterterm_pick_psd_of_zeroFree'":
        "L(w, chi) != 0 for Re w > theta, 0 <= theta < 1 => Pick matrix C((a_j + a_k)/2) PSD for nodes in ((1+theta)/2, 1)",
    "RiemannLab.counterterm_pick_psd_of_zeroFree":
        "L(w, chi) != 0 for Re w > sigma1, sigma1 in [1/2, 1) => Pick matrix PSD on nodes in ((1+sigma1)/2, 1) cap (3/4, 1)",
    "RiemannLab.not_zeroFree_of_counterterm_pick_neg":
        "a negative Pick value on nodes in ((1+theta)/2, 1) => L(w, chi) = 0 for some Re w > theta",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_100":
        "the zeros of zeta with 0 < Im s <= 100 are exactly twenty-nine simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_100_ncard":
        "N(100) = 29 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_45":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 45 are exactly seventeen simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_45_ncard":
        "N(45) = 17 for L(s, chi_-4)",
    "RiemannLab.finAE_of_ne_one":
        "unconditional: chi != 1 => C_E(alpha) < oo for a.e. alpha in (3/4, 1) (FinAE chi)",
    "RiemannLab.grh_iff_pickHypF":
        "chi primitive, != 1: GRH(chi) <=> PickHypF chi (a reformulation with a single named hypothesis; PickHypF is not proved)",
    "RiemannLab.LSeries.summable_of_taylor_nonneg":
        "Landau Taylor step: a >= 0, F holomorphic on B(c, r), F = L(a) near real c > abscissa, y < c, c - y < r "
        "=> L(a) converges absolutely at y",
    "RiemannLab.LSeries.abscissaOfAbsConv_le_of_real_ray":
        "Landau (1905), strong form: a >= 0, f holomorphic on an open U containing the real ray (sigma, oo), "
        "f = L(a) where it converges absolutely => abscissa of absolute convergence <= sigma",
    "RiemannLab.LSeries.abscissaOfAbsConv_le_of_differentiableOn_halfPlane":
        "Landau, half-plane form: a >= 0, f holomorphic on Re s > sigma, f = L(a) far right => abscissa <= sigma",
    "RiemannLab.LSeries.eqOn_of_differentiableOn_halfPlane":
        "Landau, half-plane form: under the same hypotheses f = L(a) on Re s > sigma",
    "RiemannLab.LFunction_zero_imp_of_nonneg_LSeries":
        "chi != 1, c >= 0, L(s, chi) L(c, s) = G(s) far right, G holomorphic on Re s > beta, L(x, chi) != 0 for real "
        "x in (beta, 1) => abscissa of c <= beta and every zero of L(., chi) in Re s > beta is a zero of G "
        "(a conditional criterion, trivially equivalent to ZeroFreeRe; not a proof of GRH)",
    "RiemannLab.zeroFreeRe_of_nonneg_LSeries":
        "same hypotheses and G zero-free on Re s > beta => ZeroFreeRe chi beta (conditional criterion)",
    "RiemannLab.counterterm_pick_psd_of_nonneg_LSeries":
        "same hypotheses, beta in [1/2, 1) => Pick matrix of C PSD on nodes in ((1+beta)/2, 1) cap (3/4, 1) (conditional)",
    "RiemannLab.Theta_le_of_zeroFreeRe":
        "1/2 <= beta, ZeroFreeRe chi beta => Theta_chi <= beta",
    "RiemannLab.Theta_le_of_nonneg_LSeries":
        "hypotheses of zeroFreeRe_of_nonneg_LSeries, 1/2 <= beta => Theta_chi <= beta (conditional criterion)",
    "RiemannLab.tailRate_of_nonneg_LSeries":
        "same hypotheses => every e in [0, 2 alpha - 1 - beta) is a tower tail rate at alpha in (3/4, 1] (conditional)",
    "RiemannLab.LSeries.sum_norm_le_of_LSeriesSummable":
        "Rankin bound: L(f) absolutely convergent at real sigma >= 0 => sum_{k<=n} |f k| <= n^sigma * sum_k |f k| k^{-sigma}",
    "RiemannLab.LSeries.sum_norm_isBigO_of_abscissaOfAbsConv_lt":
        "r >= 0, abscissa of f < r => sum_{k<=n} |f k| = O(n^r)",
    "RiemannLab.LSeries.abscissaOfAbsConv_le_of_sum_norm_isBigO":
        "r >= 0, sum_{k<=n} |f k| = O(n^r) => abscissa of f <= r (Abel summation, via Mathlib)",
    "RiemannLab.LSeries.abscissaOfAbsConv_le_iff_sum_norm":
        "r >= 0: abscissa of f <= r <=> for all eps > 0, sum_{k<=n} |f k| = O(n^{r+eps}) (partial-sum characterisation)",
    "RiemannLab.LSeries.sum_norm_isBigO_of_real_ray":
        "Landau, partial-sum form: a >= 0, partial sums O(n^x0), f holomorphic on open U containing the real ray (sigma, oo), sigma >= 0, f = L(a) where it converges => partial sums O(n^{sigma+eps}) for all eps > 0",
    "RiemannLab.LSeries.abscissaOfAbsConv_le_of_le_of_real_ray":
        "one-sided Landau: b <= h coefficientwise, abscissa h <= sigma, abscissa b < oo, f holomorphic on open U containing (sigma, oo), f = L(b) where it converges => abscissa b <= sigma",
    "RiemannLab.partialSums_isBigO_of_nonneg_LSeries":
        "chi != 1, c >= 0 with partial sums O(n^x0), L(s, chi) L(c, s) = G(s) for Re s > x0, G holomorphic on Re s > beta >= 0, L(x, chi) != 0 on real (beta, 1) => partial sums of c are O(n^{beta+eps}) and zeros of L in Re s > beta are zeros of G (conditional criterion, equivalent to ZeroFreeRe; not a proof of GRH)",
    "RiemannLab.zeroFreeRe_of_nonneg_partialSums":
        "same hypotheses and G zero-free on Re s > beta => ZeroFreeRe chi beta (conditional criterion, partial-sum form)",
    "RiemannLab.LFunction_chi4_eq_pos_real":
        "sigma > 0 real: L(sigma, chi_{-4}) = r for some real r > 0 (unconditional; classical, alternating series)",
    "RiemannLab.LFunction_chi4_real_pos":
        "sigma > 0 real: Re L(sigma, chi_{-4}) > 0 and Im L(sigma, chi_{-4}) = 0",
    "RiemannLab.LFunction_chi4_real_ne_zero":
        "sigma > 0 real: L(sigma, chi_{-4}) != 0 (no real zeros on (0, oo))",
    "RiemannLab.Chi4RealPos.LFunction_chi4_eq_four_cpow_mul":
        "Re s > 0: L(s, chi_{-4}) = 4^{-s} sum_k ((k+1/4)^{-s} - (k+3/4)^{-s}) (identity theorem)",
    "RiemannLab.LFunction_chi4_zero_imp_of_nonneg_LSeries":
        "chi_{-4}, beta >= 0: Landau criterion with the real-axis hypothesis discharged unconditionally",
    "RiemannLab.zeroFreeRe_chi4_of_nonneg_LSeries":
        "chi_{-4}, beta >= 0: c >= 0, L * LSeries c = G, G holomorphic and zero-free on Re > beta => ZeroFreeRe chi_{-4} beta (conditional; no real-axis hypothesis)",
    "RiemannLab.counterterm_pick_psd_chi4_of_nonneg_LSeries":
        "chi_{-4}, beta in [1/2,1): same hypotheses => Pick form of the counterterm PSD on nodes in ((1+beta)/2,1) (conditional; no real-axis hypothesis)",
    "RiemannLab.riemannZeta_real_neg":
        "0 < sigma < 1 real: zeta(sigma) = r for some real r < 0 (unconditional; classical, via eta(s) = (1 - 2^{1-s}) zeta(s))",
    "RiemannLab.riemannZeta_real_ne_zero":
        "0 < sigma < 1 real: zeta(sigma) != 0 (no real zeros in (0, 1))",
    "RiemannLab.ne_zero_of_deriv_add_mul_eq_zero_halfPlane":
        "E, G holomorphic on Re s > beta, E' + G E = 0 there, E(z0) != 0 => E has no zeros on Re s > beta",
    "RiemannLab.MellinKernels.LSeries_eq_tsum_S_mul_w":
        "Abel summation: |S(n)| <= K n, Re s > 1, LSeries b summable => LSeries b s = sum S(n) (n^{-s} - (n+1)^{-s})",
    "RiemannLab.MellinKernels.tsum_S_mul_cpow_eq":
        "Re s > 1: sum S(n) n^{-(s+1)} = LSeries b s / s + sum S(n) g_n(s), g_n(s) = n^{-(s+1)} - w_n(s)/s",
    "RiemannLab.MellinKernels.differentiableOn_tsum_g":
        "|c_n| <= K n => sum c_n g_n(s) holomorphic on Re s > 0",
    "RiemannLab.exists_riemannZeta_sub_pole":
        "zeta(s) - 1/(s-1) extends to an entire function",
    "RiemannLab.ne_zero_of_partialSum_le":
        "Landau, one-sided partial-sum (Mellin) form: a >= 0, S(n) <= n + C n^beta (n >= 1, 0 < beta < 1), LSeries a = 1/(s-1) - E'/E on Re s > 1, E holomorphic on Re s > beta and nonzero on the real ray (beta, oo) => E zero-free on Re s > beta (classical, newly formalised; conditional bridge)",
    "RiemannLab.riemannZeta_ne_zero_of_psi_le":
        "psi(n) <= n + C n^beta for all n >= 1 (0 < beta < 1) => zeta(s) != 0 on Re s > beta (conditional on the one-sided Chebyshev bound; classical Landau)",
    "RiemannLab.zeroFree_of_psi_twist_le":
        "chi != 1, 1 + chi(n) >= 0, L(x, chi) != 0 on (beta, 1): sum_{k<=n} Lambda(k)(1 + chi(k)) <= n + C n^beta => ZeroFreeRe chi beta and zeta zero-free on Re s > beta (conditional bridge)",
    "RiemannLab.zeroFree_chi4_of_psi_le":
        "candidate A: psi(n) + psi(n, chi_{-4}) <= n + C n^beta for all n >= 1 (0 < beta < 1) => ZeroFreeRe chi_{-4} beta and zeta zero-free on Re s > beta; all other hypotheses discharged (conditional on the one-sided bound, which is open for every beta < 1)",
    "RiemannLab.counterterm_pick_psd_chi4_of_psi_le":
        "candidate A with beta in [1/2, 1) => Pick form of the chi_{-4} counterterm PSD on nodes in ((1+beta)/2, 1) cap (3/4, 1) (conditional on the one-sided bound)",
    "RiemannLab.defect_setup":
        "a >= 0, S(n) <= n + C n^beta: the defect series D = sum (n + C n^beta - S(n)) n^{-1-s} has nonneg coefficients, D = zeta(s) + C zeta(s+1-beta) - LSeries a/s - R(s) on Re s > 1 (R holomorphic on Re s > 0), and if its abscissa is <= beta then LSeries a = 1/(s-1) + G with G holomorphic on Re s > beta",
    "RiemannLab.analyticOrderAt_eq_of_wronskian":
        "E1, E2, G analytic at s0, finite orders, E1' E2 - E1 E2' + G E1 E2 = 0 near s0 => ord_{s0} E1 = ord_{s0} E2",
    "RiemannLab.not_eventually_nonneg_sub_logDeriv":
        "sign lemma: at a real zero x0 of finite order of E, K continuous at x0 => Re(K(x) - E'(x)/E(x)) is not eventually >= 0 for x -> x0+ (pole with negative residue)",
    "RiemannLab.analyticOrderAt_eq_of_partialSum_le":
        "Landau with poles, one-sided partial-sum form: a >= 0, S(n) <= n + C n^beta (n >= 1, 0 < beta < 1), LSeries a = 1/(s-1) - E1'/E1 + E2'/E2 on Re s > 1, E1, E2 holomorphic on Re s > beta, E1 nonzero on the real ray (beta, oo), E2(2) != 0 => ord_s E1 = ord_s E2 for all Re s > beta (classical type, newly formalised; conditional bridge)",
    "RiemannLab.analyticOrderAt_zeta_eq_LFunction_of_psi_nonsplit_le":
        "candidate B: chi != 1, 1 - chi(n) >= 0, sum_{k<=n} Lambda(k)(1 - chi(k)) <= n + C n^beta => ord_s ((s-1) zeta) = ord_s L(., chi) on Re s > beta (conditional on the one-sided non-split bound)",
    "RiemannLab.riemannZeta_eq_zero_iff_LFunction_of_psi_nonsplit_le":
        "candidate B: same hypotheses => zeta(s) = 0 <-> L(s, chi) = 0 on Re s > beta (conditional)",
    "RiemannLab.LFunction_real_ne_zero_of_psi_nonsplit_le":
        "candidate B: same hypotheses => L(x, chi) != 0 for real x > beta (no Siegel zero; conditional on the one-sided bound)",
    "RiemannLab.riemannZeta_eq_zero_iff_chi4_of_psi_nonsplit_le":
        "candidate B for chi_{-4}: psi(n) - psi(n, chi_{-4}) <= n + C n^beta => zeta(s) = 0 <-> L(s, chi_{-4}) = 0 on Re s > beta (conditional)",
    "RiemannLab.ne_zero_of_partialSum_ge":
        "Landau, one-sided lower-bound (Mellin) form: a >= 0, n - C n^beta <= S(n) (n >= 1, 0 < beta < 1), S(n) <= K n, LSeries a = 1/(s-1) - E'/E on Re s > 1, E holomorphic on Re s > beta and nonzero on the real ray (beta, oo) => E zero-free on Re s > beta (classical type, newly formalised)",
    "RiemannLab.riemannZeta_ne_zero_of_psi_ge":
        "psi(n) >= n - C n^beta for all n >= 1 (0 < beta < 1) => zeta zero-free on Re s > beta (conditional bridge, lower-bound form)",
    "RiemannLab.frequently_lt_of_forall_not_ge":
        "reduction: if no bound n - C' n^beta' <= f(n) (all n >= 1) holds for beta' in [1/4, 1/2), then f(n) < n - C n^beta infinitely often, for every beta < 1/2 and real C (f >= 0)",
    "RiemannLab.frequently_psi_lt":
        "UNCONDITIONAL: for every beta < 1/2 and real C, psi(n) < n - C n^beta for infinitely many n (Omega_- part of Schmidt 1903; via the first certified zeta zero)",
    "RiemannLab.LFunction_chi4_ne_zero_of_zeta_first_zero":
        "UNCONDITIONAL (certificate M3): L(1/2 + i gamma, chi_{-4}) != 0 for 14.134 < gamma < 14.135 (the first zeta zero is not a zero of L(., chi_{-4}))",
    "RiemannLab.frequently_gt_of_forall_not_le":
        "reduction: f monotone; if no bound f(n) <= n + C' n^beta' (all n >= 1) holds for beta' in [1/4, 1/2), then f(n) > n + C n^beta infinitely often, for every beta < 1/2 and real C",
    "RiemannLab.frequently_psi_gt":
        "UNCONDITIONAL: for every beta < 1/2 and real C, psi(n) > n + C n^beta for infinitely many n (Omega_+ part of Schmidt 1903; Landau bridge + first certified zeta zero)",
    "RiemannLab.not_isBigO_psi_sub":
        "UNCONDITIONAL: psi(n) - n is not O(n^beta) for any beta < 1/2",
    "RiemannLab.psi_sub_omega_pm":
        "UNCONDITIONAL: psi(n) - n = Omega_pm(n^beta) for every beta < 1/2 (Schmidt 1903, newly formalised)",
    "RiemannLab.frequently_psi_split_chi4_gt":
        "UNCONDITIONAL: sum_{k<=n} Lambda(k)(1 + chi_{-4}(k)) > n + C n^beta infinitely often, every beta < 1/2 (candidate A's bound is false below 1/2)",
    "RiemannLab.frequently_psi_nonsplit_chi4_gt":
        "UNCONDITIONAL: sum_{k<=n} Lambda(k)(1 - chi_{-4}(k)) > n + C n^beta infinitely often, every beta < 1/2 (candidate B's bound is false below 1/2; uses L(1/2+i gamma_1, chi_{-4}) != 0)",
    "RiemannLab.pair_shift_bound":
        "contour shift for G(s) = F(s) conj F(conj(sigma+tau-s)) on a rectangle of height Y: |int G(m+iy) - int F(sigma+iy) conj F(tau+iy)| <= B^2 |tau - sigma|, B a bound for F on the horizontal edges",
    "RiemannLab.countertermTrunc_pick_ge":
        "target (3): on a zero-free box lo <= Re w <= hi, |Im w| <= 2Y with |1/L| <= M on the edges, the truncated counterterm Pick form is >= -(1/pi) Gamma(sigma0)^2 (M + |C_chi|)^2 e^{-pi Y} sum |xi_j xi_k| |a_j - a_k| (effective, finite-height; not progress toward PickHypF)",
    "RiemannLab.zero_or_edge_of_countertermTrunc_pick_lt":
        "detector: a truncated Pick value below the edge bound gives a zero of L in the box or an edge point with |1/L| > M",
    "RiemannLab.LFunction_chi4_ne_zero_box_of_zeroSet":
        "a certified zero set {0 < Im <= T} = {1/2 + i gamma_j} gives L(w, chi_{-4}) != 0 for Re w > 1/2, |Im w| <= T",
    "RiemannLab.LFunction_chi4_ne_zero_box_91":
        "UNCONDITIONAL (certificate M22): L(w, chi_{-4}) != 0 for Re w > 1/2, |Im w| <= 91",
    "RiemannLab.exists_zero_above_91_of_counterterm_pick_neg_with_reflection":
        "UNCONDITIONAL detector: a negative counterterm Pick value for chi_{-4} on nodes in ((1+theta)/2, 1), theta in [1/2, 1), forces zeros rho and 1 - conj rho of L(., chi_{-4}) with Re rho > theta and |Im rho| > 91",
    "RiemannLab.countertermTrunc_pick_ge_chi4":
        "target (3) for chi_{-4}: truncated Pick inequality with the zero-free box discharged by certificate M22 (2Y <= 91); edge bound |1/L| <= M is a hypothesis (effective; not progress toward PickHypF)",
    "RiemannLab.LFunction_chi4_ne_zero_box_153":
        "UNCONDITIONAL (certificate M41): L(w, chi_{-4}) != 0 for Re w > 1/2, |Im w| <= 153",
    "RiemannLab.exists_zero_above_153_of_counterterm_pick_neg_with_reflection":
        "UNCONDITIONAL detector: a negative counterterm Pick value for chi_{-4} on nodes in ((1+theta)/2, 1), theta in [1/2, 1), forces zeros rho and 1 - conj rho with Re rho > theta and |Im rho| > 153",
    "RiemannLab.countertermTrunc_pick_ge_chi4_153":
        "target (3) for chi_{-4} on the window certified at height 153 (2Y <= 153)",
    "RiemannLab.tendsto_sub_mul_logDeriv_of_zero":
        "at an isolated zero rho of an analytic E of order m >= 1: E != 0 on a punctured neighbourhood and (z - rho) E'(z)/E(z) -> m",
    "RiemannLab.norm_LSeries_le_re_of_nonneg":
        "a Dirichlet series with nonnegative coefficients satisfies |D(sigma+it)| <= D(sigma) where it converges absolutely",
    "RiemannLab.inv_norm_le_of_partialSum_defect":
        "Landau at the boundary (conditional bridge): eps(n - S(n)) + C n^beta + K >= 0 for all n >= 1 (eps = +-1), LSeries a = 1/(s-1) - E'/E, E entire, E != 0 on [beta, inf), E(rho) = 0 with Re rho = beta => 1/|rho| <= C",
    "RiemannLab.exists_bound_of_eventually_nonpos":
        "an eventual bound f(n) <= 0 gives a global bound f(n) <= K with K >= 0",
    "RiemannLab.frequently_partialSum_sqrt_of_zero":
        "general Omega_pm(sqrt n): a zero rho of E with Re rho = 1/2 and C < 1/|rho| give S(n) > n + C sqrt n and S(n) < n - C sqrt n infinitely often",
    "RiemannLab.zetaMulSub_hlog":
        "Z(s) = (s-1) zeta(s) satisfies Z * LSeries Lambda = Z/(s-1) - Z' on Re s > 1",
    "RiemannLab.frequently_psi_sqrt_of_zero":
        "UNCONDITIONAL: if zeta(rho) = 0, Re rho = 1/2 and C < 1/|rho|, then psi(n) > n + C sqrt n and psi(n) < n - C sqrt n each hold infinitely often",
    "RiemannLab.one_div_fifteen_lt_of_first_zero":
        "|1/2 + i gamma| < 15 for 14.134 < gamma < 14.135",
    "RiemannLab.psi_sub_omega_pm_sqrt":
        "UNCONDITIONAL: psi(n) - n = Omega_pm(sqrt n) with explicit constant 1/15 (Schmidt 1903 at the endpoint beta = 1/2, newly formalised; first certified zeta zero M2)",
    "RiemannLab.not_isLittleO_psi_sub_sqrt":
        "UNCONDITIONAL: psi(n) - n is not o(sqrt n)",
    "RiemannLab.split_chi4_omega_pm_sqrt":
        "UNCONDITIONAL: sum_{k<=n} Lambda(k)(1 + chi_{-4}(k)) - n = Omega_pm(sqrt n) with constant 1/15 (candidate A's bounds are false at beta = 1/2 with C < 1/|rho_1|; uses L(1/2, chi_{-4}) > 0)",
    "RiemannLab.two_pow_card_primeFactors_le":
        "2^omega(N) <= N for N >= 1",
    "RiemannLab.norm_LFunction_strip_le_explicit":
        "explicit strip bound for every character psi mod N: |L(s, psi)| <= (11N + 1)(|Im s| + 3) on 1/4 <= Re s <= 4, |Im s| >= 1/4",
    "RiemannLab.LFunction_zeroFree_explicit":
        "UNCONDITIONAL effective de la Vallee Poussin region, uniform in the modulus: every zero of L(s, chi), chi mod N, with |Im rho| >= 1/2 has Re rho <= 1 - 13/(87 D_N log(|Im rho| + 3)), D_N = 400(log(11N + 1) + 10) (classical; explicit constant new in formalisation; not progress toward PickHypF/GRH)",
    "RiemannLab.dvpD_four_le":
        "D_4 = 400(log 45 + 10) <= 5600",
    "RiemannLab.LFunction_chi4_zeroFree_explicit":
        "UNCONDITIONAL: every zero of L(s, chi_{-4}) with |Im rho| >= 1/2 has Re rho <= 1 - 1/(40000 log(|Im rho| + 3))",
    "RiemannLab.LFunction_chi4_ne_zero_of_explicit_region":
        "UNCONDITIONAL explicit zero-free region for chi_{-4} at every height: L(s, chi_{-4}) != 0 for Re s > 1 - 1/(40000 log(|Im s| + 3)) (certified box |Im s| <= 91 plus the explicit de la Vallee Poussin region; no zero-free half-plane)",
    "RiemannLab.frequently_partialSum_rpow_of_zero":
        "a >= 0, S(n) <= K1 n, LSeries a = 1/(s-1) - E'/E with E entire, E != 0 on the real ray [beta, oo), E(rho) = 0 with Re rho = beta in (0,1): for every C < 1/|rho|, S(n) > n + C n^beta and S(n) < n - C n^beta infinitely often",
    "RiemannLab.re_lt_one_of_riemannZeta_eq_zero":
        "zeta(rho) = 0 => Re rho < 1",
    "RiemannLab.frequently_psi_rpow_of_zero":
        "UNCONDITIONAL (Landau-Ingham): for every zero rho of zeta with Re rho > 0 and every C < 1/|rho|, psi(n) > n + C n^{Re rho} and psi(n) < n - C n^{Re rho} infinitely often (classical, newly formalised; conditional on the existence of the zero, not a zero-free statement)",
    "RiemannLab.not_isLittleO_psi_sub_rpow_of_zero":
        "UNCONDITIONAL: psi(n) - n is not o(n^{Re rho}) for every zero rho of zeta with Re rho > 0",
    "RiemannLab.zeroFree_or_omega_pm":
        "UNCONDITIONAL dichotomy: for every beta >= 0, either zeta(s) != 0 on Re s > beta, or some beta' in (beta, 1) has psi(n) - n = Omega_pm(n^{beta'}) with an explicit positive constant",
    "RiemannLab.eventually_rpow_dominate":
        "0 < beta <= r, 0 < C', (C < C' or beta < r) => C n^beta + K < C' n^r eventually",
    "RiemannLab.re_eq_and_inv_norm_le_of_frequently":
        "abstract closed-line lemma: frequent excess c n^{Re rho} for all c < 1/|rho| plus an eventual bound C n^beta + K, Re rho >= beta > 0 => Re rho = beta and 1/|rho| <= C",
    "RiemannLab.re_eq_and_inv_norm_le_of_psi_le":
        "closed-line bridge (conditional on the one-sided bound): psi(n) <= n + C n^beta + K eventually (beta > 0) => every zero rho of zeta with Re rho >= beta has Re rho = beta and |rho| >= 1/C",
    "RiemannLab.re_eq_and_inv_norm_le_of_psi_ge":
        "closed-line bridge, lower side: psi(n) >= n - C n^beta - K eventually => every zero rho with Re rho >= beta has Re rho = beta and |rho| >= 1/C",
    "RiemannLab.riemannZeta_ne_zero_closed_of_psi_le":
        "candidate A on the closed half-plane (conditional): psi(n) <= n + C n^beta + K eventually => zeta(s) != 0 for Re s >= beta, C|s| < 1",
    "RiemannLab.exists_split_chi4_setup":
        "E(s) = (s-1) zeta(s) L(s, chi_{-4}) is entire, nonzero on (0, oo), with the log-derivative identity for Lambda(n)(1 + chi_{-4}(n))",
    "RiemannLab.split_chi4_partialSum_le":
        "sum_{k<=n} Lambda(k)(1 + chi_{-4}(k)) <= 2(log 4 + 4) n",
    "RiemannLab.frequently_split_chi4_rpow_of_zero":
        "UNCONDITIONAL: for every zero rho of zeta or L(s, chi_{-4}) with Re rho > 0 and every C < 1/|rho|, the split-prime sum minus n exceeds +C n^{Re rho} and falls below -C n^{Re rho} infinitely often",
    "RiemannLab.re_eq_and_inv_norm_le_of_split_chi4_le":
        "closed-line bridge for the split chi_{-4} sum (conditional): split sum <= n + C n^beta + K eventually => every zero of zeta L(., chi_{-4}) with Re rho >= beta has Re rho = beta and |rho| >= 1/C",
    "RiemannLab.re_eq_and_inv_norm_le_of_split_chi4_ge":
        "closed-line bridge for the split chi_{-4} sum, lower side",
    "RiemannLab.tendsto_sub_mul_logDeriv_analyticOrderNatAt":
        "E analytic at rho, E(rho) = 0, not locally zero => m = analyticOrderNatAt E rho >= 1, E != 0 on a punctured neighbourhood, (z - rho) E'(z)/E(z) -> m",
    "RiemannLab.order_div_norm_le_of_partialSum_defect":
        "Landau at the boundary with multiplicity: same hypotheses as inv_norm_le_of_partialSum_defect => m/|rho| <= C, m = analyticOrderNatAt E rho",
    "RiemannLab.not_eventually_zero_of_entire":
        "an entire function nonzero at one point is not eventually zero near any point",
    "RiemannLab.frequently_partialSum_rpow_of_zero_order":
        "general Omega_pm(n^beta) at a zero of E on Re s = beta with every constant C < m/|rho|, m the order of the zero",
    "RiemannLab.re_eq_and_le_of_frequently":
        "abstract closed-line lemma with level L > 0: frequent excess c n^{Re rho} for all c < L plus an eventual bound C n^beta + K, Re rho >= beta > 0 => Re rho = beta and L <= C",
    "RiemannLab.analyticOrderNatAt_eq_of_eventuallyEq_mul":
        "E = u F near rho with u, F analytic and u(rho) != 0 => E and F have the same analytic order at rho",
    "RiemannLab.analyticAt_riemannZeta":
        "zeta is analytic at every rho != 1",
    "RiemannLab.analyticOrderNatAt_zetaMulSub":
        "Z(s) = (s-1) zeta(s) has the same order as zeta at every rho != 1",
    "RiemannLab.frequently_psi_rpow_of_zero_order":
        "UNCONDITIONAL (Landau-Ingham with multiplicity): for every zero rho of zeta with Re rho > 0, of order m, and every C < m/|rho|, psi(n) > n + C n^{Re rho} and psi(n) < n - C n^{Re rho} infinitely often (conditional on the existence of the zero, not a zero-free statement)",
    "RiemannLab.one_le_analyticOrderNatAt_riemannZeta":
        "a zero rho != 1 of zeta has analytic order >= 1",
    "RiemannLab.re_eq_and_order_le_of_psi_le":
        "closed-line bridge with multiplicity (conditional on the one-sided bound): psi(n) <= n + C n^beta + K eventually (beta > 0) => every zero rho of zeta with Re rho >= beta has Re rho = beta and order m(rho) <= C |rho|",
    "RiemannLab.re_eq_and_order_le_of_psi_ge":
        "closed-line bridge with multiplicity, lower side: psi(n) >= n - C n^beta - K eventually => Re rho = beta and m(rho) <= C |rho| for every zero with Re rho >= beta",
    "RiemannLab.analyticOrderNatAt_riemannZeta_eq_one_of_psi_le":
        "conditional simplicity: psi(n) <= n + C n^beta + K eventually => every zero of zeta with Re rho >= beta and C |rho| < 2 is simple",
    "RiemannLab.analyticOrderNatAt_split_chi4":
        "the order of (s-1) zeta(s) L(s, chi_{-4}) at rho != 1 is m_zeta(rho) + m_L(rho)",
    "RiemannLab.frequently_split_chi4_rpow_of_zero_order":
        "UNCONDITIONAL: for every zero rho of zeta L(., chi_{-4}) with Re rho > 0 and every C < (m_zeta + m_L)/|rho|, the split-prime sum minus n exceeds +C n^{Re rho} and falls below -C n^{Re rho} infinitely often",
    "RiemannLab.one_le_order_split_chi4":
        "at a zero rho != 1 of zeta or L(., chi_{-4}), m_zeta(rho) + m_L(rho) >= 1",
    "RiemannLab.re_eq_and_order_le_split_chi4_aux":
        "shared core of the split-prime closed-line bridges with multiplicity",
    "RiemannLab.re_eq_and_order_le_of_split_chi4_le":
        "closed-line bridge with multiplicity for the split chi_{-4} sum (conditional): split sum <= n + C n^beta + K eventually => every zero of zeta L(., chi_{-4}) with Re rho >= beta has Re rho = beta and m_zeta + m_L <= C |rho|",
    "RiemannLab.re_eq_and_order_le_of_split_chi4_ge":
        "closed-line bridge with multiplicity for the split chi_{-4} sum, lower side",
    "RiemannLab.not_common_zero_of_split_chi4_le":
        "conditional: under the split-prime one-sided bound, zeta and L(., chi_{-4}) have no common zero with Re rho >= beta and C |rho| < 2",
    "RiemannLab.grh_iff_finPropHypE":
        "chi primitive, != 1: GRH(chi) <=> FinPropHypE chi (finiteness-propagation variant)",
    "RiemannLab.FinAEI.j1":
        "entire f, f c != 0 => f = prod_(rho in Z) (z - rho)^(D rho) * g, Z = zeros in closedBall c R, g entire and zero-free there",
    "RiemannLab.FinAEI.j2":
        "Jensen (product form): f = P * g, zeros of P in closedBall c r, |f| <= M on closedBall c R => |f(c)| <= M (r/R)^(deg P)",
    "RiemannLab.FinAEI.j3'":
        "Borel-Caratheodory lower bound: g zero-free, |g| <= K on closedBall c R => |g(z)| >= |g(c)| (|g(c)|/K)^(2r/(R-r)) on closedBall c r",
    "RiemannLab.FinAEI.localInvBound_of":
        "local lower bound (Lemma A): |1/f(z)| <= (2M)^A delta^(-m), m <= 38 log(2M), near the zeros of f in a disc",
    "RiemannLab.FinAEI.lBoundAt_of":
        "chi != 1: on windows 1/2 <= Re w <= 1, |Im w - t0| <= 1/4: |1/L(w)| <= (|t0|+2)^A delta^(-m), #zeros <= m <= B log(|t0|+2)",
    "RiemannLab.FinAEI.hBound":
        "|H(1-alpha+iy)| <= 2 (1-alpha)^(-1) e^(-pi|y|/2) (|1/L(w)| + |1/L(1)|), w = 2 alpha - 1 - 2iy",
    "RiemannLab.FinAEI.sumLemma":
        "summability over Z of e^(-pi|n|/4) (poly * (|n|+2)^(3B log(|n|+3)) + c)^2 and of B log(|n|+3)/(|n|+2)^3",
    "RiemannLab.FinAEI.finAE_of":
        "HBound, SumLemma and LBoundAt => FinAE (exceptional sets and Borel-Cantelli)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_120":
        "the zeros of zeta with 0 < Im s <= 120 are exactly thirty-eight simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_120_ncard":
        "N(120) = 38 for zeta",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_135":
        "the zeros of zeta with 0 < Im s <= 135 are exactly forty-six simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_135_ncard":
        "N(135) = 46 for zeta",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_145":
        "the zeros of zeta with 0 < Im s <= 145 are exactly fifty simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_145_ncard":
        "N(145) = 50 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_50":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 50 are exactly twenty simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_50_ncard":
        "N(50) = 20 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_160":
        "the zeros of zeta with 0 < Im s <= 160 are exactly fifty-eight simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_160_ncard":
        "N(160) = 58 for zeta",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_175":
        "the zeros of zeta with 0 < Im s <= 175 are exactly sixty-six simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_175_ncard":
        "N(175) = 66 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_60":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 60 are exactly twenty-five simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_60_ncard":
        "N(60) = 25 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_190":
        "the zeros of zeta with 0 < Im s <= 190 are exactly seventy-four simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_190_ncard":
        "N(190) = 74 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_68":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 68 are exactly thirty simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_68_ncard":
        "N(68) = 30 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_203":
        "the zeros of zeta with 0 < Im s <= 203 are exactly eighty-one simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_203_ncard":
        "N(203) = 81 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_76":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 76 are exactly thirty-five simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_76_ncard":
        "N(76) = 35 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_214":
        "the zeros of zeta with 0 < Im s <= 214 are exactly eighty-seven simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_214_ncard":
        "N(214) = 87 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_84":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 84 are exactly forty simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_84_ncard":
        "N(84) = 40 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_225":
        "the zeros of zeta with 0 < Im s <= 225 are exactly ninety-four simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_225_ncard":
        "N(225) = 94 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_91":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 91 are exactly forty-four simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_91_ncard":
        "N(91) = 44 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_235":
        "the zeros of zeta with 0 < Im s <= 235 are exactly ninety-nine simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_235_ncard":
        "N(235) = 99 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_95":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 95 are exactly forty-seven simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_95_ncard":
        "N(95) = 47 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_249":
        "the zeros of zeta with 0 < Im s <= 249 are exactly one hundred and seven simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_249_ncard":
        "N(249) = 107 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_101":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 101 are exactly fifty-one simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_101_ncard":
        "N(101) = 51 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_266":
        "the zeros of zeta with 0 < Im s <= 266 are exactly one hundred and seventeen simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_266_ncard":
        "N(266) = 117 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_112":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 112 are exactly fifty-eight simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_112_ncard":
        "N(112) = 58 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_293":
        "the zeros of zeta with 0 < Im s <= 293 are exactly one hundred and thirty-three simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_293_ncard":
        "N(293) = 133 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_122":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 122 are exactly sixty-five simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_122_ncard":
        "N(122) = 65 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_313":
        "the zeros of zeta with 0 < Im s <= 313 are exactly one hundred and forty-six simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_313_ncard":
        "N(313) = 146 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_129":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 129 are exactly seventy simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_129_ncard":
        "N(129) = 70 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_334":
        "the zeros of zeta with 0 < Im s <= 334 are exactly one hundred and fifty-nine simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_334_ncard":
        "N(334) = 159 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_138":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 138 are exactly seventy-six simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_138_ncard":
        "N(138) = 76 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_353":
        "the zeros of zeta with 0 < Im s <= 353 are exactly one hundred and seventy-one simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_353_ncard":
        "N(353) = 171 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_143":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 143 are exactly eighty simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_143_ncard":
        "N(143) = 80 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_367":
        "the zeros of zeta with 0 < Im s <= 367 are exactly one hundred and eighty simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_367_ncard":
        "N(367) = 180 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_147":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 147 are exactly eighty-three simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_147_ncard":
        "N(147) = 83 for L(s, chi_-4)",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_375":
        "the zeros of zeta with 0 < Im s <= 375 are exactly one hundred and eighty-five simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.riemannZeta_zeros_im_le_375_ncard":
        "N(375) = 185 for zeta",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_150":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 150 are exactly eighty-five simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_150_ncard":
        "N(150) = 85 for L(s, chi_-4)",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_153":
        "the zeros of L(s, chi_-4) with 0 < Im s <= 153 are exactly eighty-seven simple zeros 1/2 + i gamma_j, each in a window of width 10^-3",
    "RiemannLab.Cert.LFunction_chi4_zeros_im_le_153_ncard":
        "N(153) = 87 for L(s, chi_-4)",
    "RiemannLab.LFunction_chi4_ne_zero_box_of_explicit":
        "L(w, chi_{-4}) != 0 on lo <= Re w, |Im w| <= T whenever 1 - 1/(40000 log(T+3)) < lo (from the explicit zero-free region)",
    "RiemannLab.explicit_threshold_gt_quarter":
        "the explicit chi_{-4} zero-free threshold 1 - 1/(40000 log(T+3)) exceeds 1/4 for T >= 0",
    "RiemannLab.chi4_edge_bound_of_good_height":
        "a good height tau >= 0 with |1/L(sigma + i tau, chi_{-4})| <= B on 1/4 <= sigma <= 3 bounds |1/L| by B on both edges |Im w| = tau (conjugate symmetry)",
    "RiemannLab.countertermTrunc_pick_ge_chi4_all_heights":
        "UNCONDITIONAL, CLASSICAL inputs (target 3 at every height): for every Y0 >= 1/4 there is Y in [Y0-1/4, Y0+1/4] such that for nodes a_j in (3/4,1) with 2a_j - 1 > 1 - 1/(40000 log(2Y+3)) the truncated Pick form of chi_{-4} is >= -K e^{-pi Y} sum |xi_j xi_k| |a_j - a_k|, K = (1/pi) Gamma(sigma0)^2 (exp(goodExp chi4 (2Y0)) + |C_chi|)^2; no box or edge hypothesis; node window shrinks to 1, not PickHypF, not GRH",
    "RiemannLab.sum_order_le_of_jensen":
        "Jensen count with multiplicity: f analytic on closedBall c (39/10), |f| <= M on the sphere, |f(c)| <= M, 1 <= |f(c)| Z0 => sum of orders of f over any finite subset of closedBall c (77/20) is <= log(M Z0)/log(78/77)",
    "RiemannLab.card_le_of_jensen":
        "card version of sum_order_le_of_jensen for a finite set of zeros",
    "RiemannLab.LFunction_rect_sum_order_le":
        "CLASSICAL, unconditional: for chi != 1 mod N and every real T, the zeros of L(s, chi) in 1/4 <= Re s <= 1, T <= Im s <= T+1, with multiplicity, number at most log(10 N (|T+1/2|+8) Z(3/2))/log(78/77) (N(T+1) - N(T) = O(log T), rectangle form)",
    "RiemannLab.LFunction_rect_card_le":
        "CLASSICAL, unconditional: distinct zeros of L(s, chi), chi != 1, in a unit-height rectangle 1/4 <= Re s <= 1 number at most log(10 N (|T+1/2|+8) Z(3/2))/log(78/77)",
    "RiemannLab.riemannZeta_rect_sum_order_le":
        "CLASSICAL, unconditional: for |T+1/2| >= 8 the zeros of zeta in 1/4 <= Re s <= 1, T <= Im s <= T+1, with multiplicity, number at most log(11 (|T+1/2|+8) Z(3/2))/log(78/77)",
    "RiemannLab.riemannZeta_rect_card_le":
        "CLASSICAL, unconditional: distinct zeros of zeta in a unit-height rectangle 1/4 <= Re s <= 1 with |T+1/2| >= 8 number at most log(11 (|T+1/2|+8) Z(3/2))/log(78/77)",
    "RiemannLab.sum_weight_le_tsum":
        "grouping by unit windows: window bounds B(k) on multiplicities give sum m(u)/(1+Im(u)^2) <= sum_k 3 B(k)/(1+k^2)",
    "RiemannLab.summable_of_le_sqrt":
        "0 <= B(k) <= D sqrt(|k|+9) => sum over k in Z of 3 B(k)/(1+k^2) converges",
    "RiemannLab.LFunction_sum_order_weight_bdd":
        "CLASSICAL, unconditional: for chi != 1, sum m(rho)/(1+gamma^2) over the zeros of L(s, chi) with 1/4 <= Re rho <= 1 converges (uniform bound C over all finite sets)",
    "RiemannLab.riemannZeta_sum_order_weight_bdd":
        "CLASSICAL, unconditional: sum m(rho)/(1+gamma^2) over the zeros of zeta with 1/4 <= Re rho <= 1, |gamma| >= 9 converges (uniform bound C over all finite sets)",
    "RiemannLab.sum_order_le_of_windows":
        "summing unit windows: window bound B >= 0 on multiplicities and |Im u| <= T on s give total multiplicity <= (2T+2) B",
    "RiemannLab.LFunction_strip_sum_order_le":
        "CLASSICAL, unconditional: for chi != 1 mod N and T >= 0 the zeros of L(s, chi) in 1/4 <= Re s <= 1, |Im s| <= T, with multiplicity, number at most (2T+2) log(10 N (T+10) Z(3/2))/log(78/77) (N(T) = O(T log T))",
    "RiemannLab.riemannZeta_strip_sum_order_le":
        "CLASSICAL, unconditional: for T >= 9 the zeros of zeta in 1/4 <= Re s <= 1, 9 <= |Im s| <= T, with multiplicity, number at most (2T+2) log(11 (T+10) Z(3/2))/log(78/77) (N(T) = O(T log T))",
    "RiemannLab.LFunction_edgeBox_card_le":
        "CLASSICAL, unconditional (short box at the edge): for every chi mod N, 1/2 <= |T|, 0 < r <= 1/18, the zeros of L(s, chi) with Re >= 1 - r and |Im - T| <= r number at most 5 + 5r + (640/7) r (log(11N+1) + log 2 + log(|T|+3) + log(1+1/r) + 1); O(1) at r = 1/log T; not a zero-free region",
    "RiemannLab.riemannZeta_edgeBox_card_le":
        "CLASSICAL, unconditional: the N = 1 case of LFunction_edgeBox_card_le for zeta (log 12 in place of log(11N+1))",
    "RiemannLab.hardy_theorem":
        "CLASSICAL, unconditional (Hardy 1914): for every T there is t > T with zeta(1/2 + i t) = 0; Hardy's theta/Mellin argument with a one-sided moment contradiction; not RH (says nothing about zeros off the line)",
    "RiemannLab.hardy_theorem_infinite":
        "CLASSICAL, unconditional (Hardy 1914): the set of t with zeta(1/2 + i t) = 0 is infinite",
    "RiemannLab.hardy_theorem_hardyZ":
        "CLASSICAL, unconditional (Hardy 1914): Mathlib's hardyZ has arbitrarily large zeros",
    "RiemannLab.hardyDecay":
        "unconditional: |Lambda(1/2 + i t)| <= 4 Gamma(1/4) sqrt 2 (1 + |t|)^2 exp(-pi |t| / 4)",
    "RiemannLab.hardyPhi_zero_imag":
        "unconditional (Riemann's theta formula + Mellin inversion): (1/2pi) int Lambda(1/2 + i t) e^{i u t} dt = e^{-u/2} theta(e^{-2u}) - 2 cosh(u/2), given hardyDecay",
    "RiemannLab.hardyPhi_eq_hardyG":
        "unconditional (analytic continuation): (1/2pi) int Lambda(1/2 + i t) e^{z t} dt = e^{iz/2} theta(e^{2iz}) - 2 cos(z/2) on |Re z| < pi/4",
    "RiemannLab.tendsto_iteratedDeriv_hardyGTheta_cusp":
        "unconditional: every derivative of e^{iz/2} theta(e^{2iz}) tends to 0 as z = phi increases to pi/4 (theta vanishes to infinite order at the cusp i)",
    "RiemannLab.hardy_of_inputs":
        "unconditional reduction: decay + the theta identity + the cusp limits imply Hardy's theorem (one-sided moment argument)",
    "RiemannLab.hardy_theorem_chi4":
        "CLASSICAL, unconditional (Hardy 1914, for the odd character chi_-4 mod 4): for every T there is t > T with L(1/2 + i t, chi_-4) = 0; odd theta kernel + Mellin inversion + one-sided moment contradiction; not GRH (says nothing about zeros off the line), not PickHypF",
    "RiemannLab.hardy_theorem_chi4_infinite":
        "CLASSICAL, unconditional: the set of t with L(1/2 + i t, chi_-4) = 0 is infinite",
    "RiemannLab.chi4Xi_one_sub":
        "CLASSICAL, unconditional: Xi(1 - s) = Xi(s) for Xi(s) = 2^s Gamma_R(s+1) L(s, chi_-4) (functional equation, root number 1)",
    "RiemannLab.conj_chi4Xi_half":
        "CLASSICAL, unconditional: Xi(1/2 + i t) is real for real t",
    "RiemannLab.chi4Xi_half_neg":
        "CLASSICAL, unconditional: Xi(1/2 - i t) = Xi(1/2 + i t)",
    "RiemannLab.hardyChi4Decay":
        "unconditional: |Xi(1/2 + i t)| <= C (1 + |t|)^2 exp(-pi |t| / 4)",
    "RiemannLab.hardyChi4Phi_zero_imag":
        "unconditional (Mellin inversion for the odd theta kernel): (1/2pi) int Xi(1/2 + i t) e^{i u t} dt = 4 e^{-3u/2} psi(e^{-2u}), psi(w) = sum_n (n + 1/4) e^{-4 pi (n + 1/4)^2 w}, given hardyChi4Decay",
    "RiemannLab.hardyChi4Phi_eq_hardyChi4G":
        "unconditional (analytic continuation): (1/2pi) int Xi(1/2 + i t) e^{z t} dt = 4 e^{3iz/2} psi(e^{2iz}) on |Re z| < pi/4",
    "RiemannLab.tendsto_iteratedDeriv_hardyChi4G_cusp":
        "unconditional: every derivative of 4 e^{3iz/2} psi(e^{2iz}) tends to 0 as z = phi increases to pi/4 (psi(w + i) = e^{-i pi/4} psi(w), and psi vanishes to infinite order at 0)",
    "RiemannLab.hardyChi4_of_inputs":
        "unconditional reduction: decay + reality/evenness + the theta identity + the cusp limits imply Hardy's theorem for L(s, chi_-4) (one-sided moment argument)",
    "RiemannLab.sum_order_mul_weight_le_tsum":
        "grouping by unit windows, general weight: w(t) <= W(k) on [k, k+1] and window bounds B(k) give sum m(u) w(Im u) <= sum_k W(k) B(k)",
    "RiemannLab.LFunction_sum_order_rpow_bdd":
        "CLASSICAL, unconditional: for chi != 1 mod N and every eps > 0, sum m(rho) (1+|gamma|)^(-1-eps) over the zeros of L(s, chi) with 1/4 <= Re rho <= 1 converges (uniform bound C over all finite sets; convergence exponent <= 1)",
    "RiemannLab.LFunction_sum_order_norm_rpow_bdd":
        "CLASSICAL, unconditional: for chi != 1 mod N and every eps > 0, sum m(rho)/|rho|^(1+eps) over the zeros of L(s, chi) with 1/4 <= Re rho <= 1 converges",
    "RiemannLab.riemannZeta_sum_order_rpow_bdd":
        "CLASSICAL, unconditional: for every eps > 0, sum m(rho) (1+|gamma|)^(-1-eps) over the zeros of zeta with 1/4 <= Re rho <= 1, |gamma| >= 9 converges",
    "RiemannLab.riemannZeta_sum_order_norm_rpow_bdd":
        "CLASSICAL, unconditional: for every eps > 0, sum m(rho)/|rho|^(1+eps) over the zeros of zeta with 1/4 <= Re rho <= 1, |gamma| >= 9 converges",
    "RiemannLab.posWidth_width":
        "CLASSICAL, elementary: if B/(delta+eta) <= A/delta + C for all delta > 0 (0 < A < B, C > 0), then eta >= (sqrt B - sqrt A)^2 / C (sharp width lemma of the de la Vallee Poussin method; with C ~ log gamma this is exactly the c/log gamma barrier, not a fixed-beta region)",
    "RiemannLab.posWidth_max_le":
        "CLASSICAL, elementary: B/(t+1) - A/t <= (sqrt B - sqrt A)^2 for t > 0",
    "RiemannLab.posWidth_341_nonneg":
        "CLASSICAL: 3 + 4 cos t + cos 2t = 2 (1 + cos t)^2 >= 0 (real form of the 3-4-1 inequality)",
    "RiemannLab.posWidth_P2_nonneg":
        "CLASSICAL: (1 + cos t)(1/2 + cos t)^2 = 5/4 + 2 cos t + cos 2t + (1/4) cos 3t >= 0, nonnegative coefficients with a1 > a0",
    "RiemannLab.posWidth_kappa_341":
        "CLASSICAL, elementary: width constant (2 - sqrt 3)^2 / C for the 3-4-1 polynomial",
    "RiemannLab.posWidth_kappa_P2":
        "CLASSICAL, elementary: width constant (sqrt 2 - sqrt 5 / 2)^2 / C for P2",
    "RiemannLab.finSpec_landau_norm_le":
        "CLASSICAL (finite-spectrum Landau lemma): for finitely many alpha_i in C and R > 0, if Re sum alpha_i^m <= C R^m for all m >= 1 then |alpha_i| <= R; Pringsheim-style proof via the generating function, no simultaneous approximation. The amplification step of the function-field RH proof; the number-field analogue is the existing Landau theorem, so this is not progress on RH/GRH",
    "RiemannLab.finSpec_landau_norm_le_of_norm":
        "CLASSICAL: the two-sided form, |sum alpha_i^m| <= C R^m for all m >= 1 implies |alpha_i| <= R",
    "RiemannLab.summable_subtype_of_finset_bdd":
        "uniform bounds on finite sums of a nonnegative weight over points with property P give Summable over the subtype {u // P u}",
    "RiemannLab.LFunction_summable_order_rpow":
        "CLASSICAL, unconditional: for chi != 1 mod N and eps > 0, u -> m(u) (1+|Im u|)^(-1-eps) is Summable over the strip 1/4 <= Re u <= 1 (m = order of the zero of L(s, chi))",
    "RiemannLab.LFunction_summable_order_norm_rpow":
        "CLASSICAL, unconditional: for chi != 1 mod N and eps > 0, u -> m(u)/|u|^(1+eps) is Summable over 1/4 <= Re u <= 1",
    "RiemannLab.LFunction_summable_order_div_norm_sq":
        "CLASSICAL, unconditional (Hadamard sum): for chi != 1 mod N, sum m(rho)/|rho|^2 over the zeros of L(s, chi) with 1/4 <= Re rho <= 1 is Summable",
    "RiemannLab.LFunction_summable_zeros_norm_rpow":
        "CLASSICAL, unconditional: for chi != 1 mod N and eps > 0, sum |rho|^(-1-eps) over the distinct zeros of L(s, chi) with 1/4 <= Re rho <= 1 is Summable",
    "RiemannLab.LFunction_summable_zeros_div_norm_sq":
        "CLASSICAL, unconditional (Hadamard sum, distinct zeros): sum 1/|rho|^2 over the zeros of L(s, chi), chi != 1, with 1/4 <= Re rho <= 1 is Summable",
    "RiemannLab.riemannZeta_summable_order_rpow":
        "CLASSICAL, unconditional: for eps > 0, u -> m(u) (1+|Im u|)^(-1-eps) is Summable over 1/4 <= Re u <= 1, |Im u| >= 9 (zeta)",
    "RiemannLab.riemannZeta_summable_order_norm_rpow":
        "CLASSICAL, unconditional: for eps > 0, u -> m(u)/|u|^(1+eps) is Summable over 1/4 <= Re u <= 1, |Im u| >= 9 (zeta)",
    "RiemannLab.riemannZeta_summable_order_div_norm_sq":
        "CLASSICAL, unconditional (Hadamard sum): sum m(rho)/|rho|^2 over the zeros of zeta with 1/4 <= Re rho <= 1, |Im rho| >= 9 is Summable",
    "RiemannLab.re_inv_sub_le":
        "for Re s > 1 and 1/4 <= Re u <= 1: Re 1/(s-u) <= (Re s - 1/4)(1 + |s|/(Re s - 1))^2/|u|^2",
    "RiemannLab.norm_inv_sub_add_inv_le":
        "for |s-u| >= delta > 0 and u != 0: |1/(s-u) + 1/u| <= |s|(1 + |s|/delta)/|u|^2",
    "RiemannLab.summable_order_re_inv_sub_of":
        "general form: if sum_P m(u)/|u|^2 converges on P inside 1/4 <= Re u <= 1, then u -> m(u) Re 1/(s-u) is Summable on P for Re s > 1",
    "RiemannLab.order_re_inv_sub_le_tsum_of":
        "general form: for Re s > 1 the tsum of m(u) Re 1/(s-u) over P is >= 0 and >= each single term m(rho)(sigma-beta)/|s-rho|^2",
    "RiemannLab.summable_norm_order_inv_sub_add_inv_of":
        "general form: if sum_P m(u)/|u|^2 converges and |s-u| >= delta > 0 on P, then m(u)|1/(s-u) + 1/u| is Summable on P",
    "RiemannLab.LFunction_summable_order_re_inv_sub":
        "CLASSICAL, unconditional (de la Vallee Poussin positive zero sum): for chi != 1 mod N and Re s > 1, u -> m(u) Re 1/(s-u) is Summable over 1/4 <= Re u <= 1 (terms >= 0)",
    "RiemannLab.LFunction_order_re_inv_sub_le_tsum":
        "CLASSICAL, unconditional: for chi != 1 and Re s > 1, sum_u m(u) Re 1/(s-u) over 1/4 <= Re u <= 1 is >= 0 and >= m(rho)(sigma-beta)/|s-rho|^2 for every rho",
    "RiemannLab.LFunction_summable_norm_order_inv_sub_add_inv":
        "CLASSICAL, unconditional (Hadamard sum): for chi != 1 and Re s > 1 or Re s < 1/4, sum m(rho)|1/(s-rho) + 1/rho| over 1/4 <= Re rho <= 1 converges",
    "RiemannLab.LFunction_summable_order_inv_sub_add_inv":
        "CLASSICAL, unconditional (Hadamard sum): for chi != 1 and Re s > 1 or Re s < 1/4, u -> m(u)(1/(s-u) + 1/u) is Summable in C over 1/4 <= Re u <= 1",
    "RiemannLab.riemannZeta_summable_order_re_inv_sub":
        "CLASSICAL, unconditional: for Re s > 1, u -> m(u) Re 1/(s-u) is Summable over 1/4 <= Re u <= 1, |Im u| >= 9 (zeta)",
    "RiemannLab.riemannZeta_order_re_inv_sub_le_tsum":
        "CLASSICAL, unconditional: for Re s > 1, the zeta positive zero sum over 1/4 <= Re u <= 1, |Im u| >= 9 is >= 0 and >= each term m(rho)(sigma-beta)/|s-rho|^2",
    "RiemannLab.riemannZeta_summable_norm_order_inv_sub_add_inv":
        "CLASSICAL, unconditional (Hadamard sum): for Re s > 1 or Re s < 1/4, sum m(rho)|1/(s-rho) + 1/rho| over 1/4 <= Re rho <= 1, |Im rho| >= 9 converges (zeta)",
    "RiemannLab.riemannZeta_summable_order_inv_sub_add_inv":
        "CLASSICAL, unconditional (Hadamard sum): for Re s > 1 or Re s < 1/4, u -> m(u)(1/(s-u) + 1/u) is Summable in C over 1/4 <= Re u <= 1, |Im u| >= 9 (zeta)",
    "RiemannLab.cosPoly_integral_cos_mul_cos":
        "CLASSICAL, elementary (orthogonality): int_0^{2 pi} cos(k x) cos(j x) dx = pi [k = j] for naturals k and j >= 1",
    "RiemannLab.cosPoly_integral":
        "CLASSICAL, elementary: int_0^{2 pi} P = 2 pi a_0 for P(t) = sum_{k<=n} a_k cos(k t)",
    "RiemannLab.cosPoly_integral_mul_cos":
        "CLASSICAL, elementary: int_0^{2 pi} P(x) cos(j x) dx = pi a_j for 1 <= j <= n",
    "RiemannLab.cosPoly_coeff_zero_nonneg":
        "CLASSICAL, elementary: if P(t) = sum_{k<=n} a_k cos(k t) >= 0 for all real t then a_0 >= 0",
    "RiemannLab.cosPoly_abs_coeff_le":
        "CLASSICAL, elementary (nonnegative cosine polynomials): if P(t) = sum_{k<=n} a_k cos(k t) >= 0 for all real t then |a_j| <= 2 a_0 for 1 <= j <= n (not the sharp Fejer-Egervary-Szasz bound 2 a_0 cos(pi/(n+2)))",
    "RiemannLab.cosPoly_width_num_le":
        "CLASSICAL, elementary: for such P with n >= 1 and a_0 <= a_1, (sqrt a_1 - sqrt a_0)^2 <= (sqrt 2 - 1)^2 a_0, so the width constant of posWidth_width is at most (3 - 2 sqrt 2) a_0 / C for every degree; real analysis only, not progress on RH/GRH or PickHypF",
    "RiemannLab.cosPolySharp_abs_coeff_one_le":
        "CLASSICAL, elementary (sharp Fejer-Egervary-Szasz, small degree): if P(t) = sum_{k<=n} a_k cos(k t) >= 0 for all real t and 1 <= n <= 4 then |a_1| <= 2 cos(pi/(n+2)) a_0",
    "RiemannLab.cosPolySharp_sharp":
        "CLASSICAL, elementary: for each 1 <= n <= 4 an explicit nonnegative cosine polynomial attains a_1 = 2 cos(pi/(n+2)) a_0, so the constant is optimal",
    "RiemannLab.cosPolySharp_width_num_le":
        "CLASSICAL, elementary: for such P with 1 <= n <= 4 and a_0 <= a_1, (sqrt a_1 - sqrt a_0)^2 <= (sqrt(2 cos(pi/(n+2))) - 1)^2 a_0; real analysis only, not progress on RH/GRH or PickHypF",
    "RiemannLab.cosPolySharpAll_abs_coeff_one_le":
        "CLASSICAL, elementary (sharp Fejer-Egervary-Szasz, every degree): if P(t) = sum_{k<=n} a_k cos(k t) >= 0 for all real t and n >= 1 then |a_1| <= 2 cos(pi/(n+2)) a_0, by the positive quadrature sum_j (cos h - cos t_j) P(t_j) = (n+2)(a_0 cos h - a_1/2), t_j = (2j+1)pi/(n+2); sharpness for n >= 5 not formalised",
    "RiemannLab.cosPolySharpAll_width_num_le":
        "CLASSICAL, elementary: for such P with n >= 1 and a_0 <= a_1, (sqrt a_1 - sqrt a_0)^2 <= (sqrt(2 cos(pi/(n+2))) - 1)^2 a_0 in every degree; real analysis only, not progress on RH/GRH or PickHypF",
    "RiemannLab.dirichlet_countertermTrunc_pick_ge_real_all_heights":
        "CLASSICAL, unconditional, finite-height: for real chi != 1 mod N with a zero-free box 1-delta <= Re w, |Im w| <= 1/2 (hypothesis), at every height Y0 there is Y in [Y0-1/4, Y0+1/4] with truncated Pick form >= -K e^{-pi Y} sum |xi_j xi_k||a_j-a_k| for nodes right of the explicit dVP threshold; explicit K; not PickHypF, not GRH",
    "RiemannLab.dirichlet_countertermTrunc_pick_ge_real_all_heights'":
        "CLASSICAL, unconditional: same for real chi != 1 with an ineffective delta > 0 from nonvanishing on Re s = 1 and compactness",
    "RiemannLab.dirichlet_countertermTrunc_pick_ge_all_heights":
        "CLASSICAL, unconditional, finite-height: for every chi != 1 mod N (complex included), at every Y >= 0 the truncated Pick form is >= -(1/pi) Gamma(sigma0)^2 (M + |C_chi|)^2 e^{-pi Y} sum |xi_j xi_k||a_j-a_k| for nodes right of the explicit threshold, M from compactness (not explicit); not PickHypF, not GRH",
    "RiemannLab.joint_exists_good_height":
        "CLASSICAL, unconditional, finite-height: for chi != 1 mod N and every tau0 there is one tau in [tau0-1/2, tau0+1/2] with L(sigma+i tau, chi) != 0, L(sigma+i tau, chi^{-1}) != 0 and both |1/L| <= exp(joint_goodExp2 chi tau0) = exp(O(log^2(|tau0|+8))) for 1/4 <= sigma <= 3 (Jensen zero count on the union of both zero sets); not PickHypF, not GRH",
    "RiemannLab.joint_dirichlet_countertermTrunc_pick_ge_all_heights":
        "CLASSICAL, unconditional, finite-height: for every chi != 1 mod N (complex included) with a zero-free box 1-delta <= Re w, |Im w| <= 1/2 (hypothesis), at every height Y0 >= 1/4 there is Y in [Y0-1/4, Y0+1/4] with truncated Pick form >= -K e^{-pi Y} sum |xi_j xi_k||a_j-a_k|, explicit K = (1/pi) Gamma(sigma0)^2 (exp(joint_goodExp2 chi (2 Y0)) + |C_chi|)^2; node window shrinks to alpha = 1; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.joint_dirichlet_countertermTrunc_pick_ge_all_heights'":
        "CLASSICAL, unconditional: same for every chi != 1 with an ineffective delta > 0 from nonvanishing on Re s = 1 and compactness; K explicit",
    "RiemannLab.LFunction_chi4_ne_zero_box_cert_or_explicit":
        "CLASSICAL, unconditional: L(w, chi_{-4}) != 0 on lo <= Re w, |Im w| <= T when 1/2 < lo and (T <= 91 (certificate Cert/M22) or lo right of the explicit zero-free threshold at height T)",
    "RiemannLab.countertermTrunc_pick_ge_chi4_cert_window":
        "CLASSICAL, unconditional, finite-height: at a good height Y near every Y0 >= 1/4, truncated Pick form for chi_{-4} >= -K e^{-pi Y} sum |xi_j xi_k||a_j-a_k| with explicit K on the enlarged window 1/2 < lo and (2Y <= 91 or lo > 1 - 1/(40000 log(2Y+3))); strictly larger than PR #127 for 2Y <= 91; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.chi4_cert_window_contains_explicit":
        "CLASSICAL: every lo admissible in countertermTrunc_pick_ge_chi4_all_heights is admissible in the enlarged window",
    "RiemannLab.countertermTrunc_pick_ge_chi4_cert_full_window":
        "CLASSICAL, unconditional, finite-height: for 1/4 <= Y0 <= 45, at a good Y near Y0, the truncated Pick inequality for chi_{-4} holds for every node family in (3/4, 1) with explicit K and no hypotheses; not PickHypF, not GRH",
    "RiemannLab.MertensFirst.log_factorial_eq_sum_vonMangoldt":
        "CLASSICAL, elementary (Legendre): log n! = sum_{d<=n} Lambda(d) floor(n/d); not PickHypF, not GRH",
    "RiemannLab.MertensFirst.mertensSum_sub_log_mem":
        "CLASSICAL, unconditional (Mertens' first theorem, von Mangoldt form, explicit): for n >= 1, -1 <= sum_{d<=n} Lambda(d)/d - log n <= log 4 + 4; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.MertensFirst.abs_mertensSum_sub_log_le":
        "CLASSICAL, unconditional: |sum_{d<=n} Lambda(d)/d - log n| <= log 4 + 4 for n >= 1; not PickHypF, not GRH",
    "RiemannLab.MertensFirst.mertensSum_floor_sub_log_mem":
        "CLASSICAL, unconditional: for real x >= 1, -1 - log 2 <= sum_{d<=x} Lambda(d)/d - log x <= log 4 + 4; not PickHypF, not GRH",
    "RiemannLab.MertensFirst.mertensSum_sub_log_isBigO":
        "CLASSICAL, unconditional: sum_{d<=n} Lambda(d)/d = log n + O(1); not PickHypF, not GRH",
    "RiemannLab.MertensPrimeTail.sum_vonMangoldt_div_sub_primes_le":
        "CLASSICAL, elementary: sum_{d<=n} Lambda(d)/d - sum_{p<=n} log p/p <= 2 (prime powers p^k, k >= 2; telescoping with (log m + 2)/m); not PickHypF, not GRH",
    "RiemannLab.MertensPrimeTail.sum_vonMangoldt_div_sub_primes_nonneg":
        "CLASSICAL, elementary: sum_{p<=n} log p/p <= sum_{d<=n} Lambda(d)/d; not PickHypF, not GRH",
    "RiemannLab.MertensFirst.primeMertensSum_sub_log_mem":
        "CLASSICAL, unconditional (Mertens' first theorem, prime form, explicit): for n >= 1, -3 <= sum_{p<=n} log p/p - log n <= log 4 + 4; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.MertensFirst.primeMertensSum_sub_log_isBigO":
        "CLASSICAL, unconditional: sum_{p<=n} log p/p = log n + O(1); not PickHypF, not GRH",
    "RiemannLab.MertensSecond.abelRem_mem":
        "CLASSICAL, elementary (Abel-summation remainder for Mertens' second theorem): for n >= 2, G(n) = sum_{p<=n} 1/p - A(n)/log n lies in [loglog n - loglog 2 - 3(1/log 2 - 1/log n) - (1 - 2/n)/log^2 2, loglog n - loglog 2 + (log 4 + 4)(1/log 2 - 1/log n)], A(n) = sum_{p<=n} log p/p; unconditional; not PickHypF, not GRH",
    "RiemannLab.MertensSecond.primeRecipSum_sub_loglog_mem":
        "CLASSICAL, unconditional (Mertens' second theorem, explicit): for n >= 2, 1 - loglog 2 - (3 + 1/log 2)/log 2 <= sum_{p<=n} 1/p - loglog n <= 1 - loglog 2 + (log 4 + 4)/log 2; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.MertensSecond.mertensSecond_consts_le":
        "CLASSICAL, numerical: the two explicit Mertens-second constants lie in [-10, 10]",
    "RiemannLab.MertensSecond.abs_primeRecipSum_sub_loglog_le":
        "CLASSICAL, unconditional: |sum_{p<=n} 1/p - loglog n| <= 10 for n >= 2; not PickHypF, not GRH",
    "RiemannLab.MertensSecond.primeRecipSum_sub_loglog_isBigO":
        "CLASSICAL, unconditional: sum_{p<=n} 1/p = loglog n + O(1); not PickHypF, not GRH",
    "RiemannLab.MertensSecond.primeRecipSum_floor_sub_loglog_mem":
        "CLASSICAL, unconditional: for real x >= 2, L - log 2 <= sum_{p<=x} 1/p - loglog x <= U with the constants of primeRecipSum_sub_loglog_mem; not PickHypF, not GRH",
    "RiemannLab.MertensThird.neg_log_one_sub_inv_mem":
        "CLASSICAL, elementary: for real p >= 2, 0 <= -log(1 - 1/p) - 1/p <= 1/(p-1) - 1/p",
    "RiemannLab.MertensThird.eulerCorrSum_le":
        "CLASSICAL, elementary (telescoping): for n >= 1, sum_{p<=n} (1/(p-1) - 1/p) <= 1 - 1/n",
    "RiemannLab.MertensThird.primeLogEulerSum_sub_primeRecipSum_mem":
        "CLASSICAL, elementary: for n >= 1, 0 <= sum_{p<=n} -log(1 - 1/p) - sum_{p<=n} 1/p <= 1",
    "RiemannLab.MertensThird.mertensProd_pos":
        "CLASSICAL, elementary: P(n) = prod_{p<=n} (1 - 1/p)^{-1} > 0",
    "RiemannLab.MertensThird.log_mertensProd":
        "CLASSICAL, elementary: log P(n) = sum_{p<=n} -log(1 - 1/p)",
    "RiemannLab.MertensThird.primeLogEulerSum_sub_loglog_mem":
        "CLASSICAL, unconditional (Mertens' third theorem, logarithmic form, explicit): for n >= 2, L <= sum_{p<=n} -log(1 - 1/p) - loglog n <= U + 1 with L = 1 - loglog 2 - (3 + 1/log 2)/log 2, U = 1 - loglog 2 + (log 4 + 4)/log 2; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.MertensThird.log_mertensProd_sub_loglog_mem":
        "CLASSICAL, unconditional (Mertens' third theorem, explicit): for n >= 2, L <= log prod_{p<=n} (1 - 1/p)^{-1} - loglog n <= U + 1 with L = 1 - loglog 2 - (3 + 1/log 2)/log 2, U = 1 - loglog 2 + (log 4 + 4)/log 2; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.MertensThird.mertensProd_mem":
        "CLASSICAL, unconditional (Mertens' third theorem, multiplicative form): for n >= 2, e^L log n <= prod_{p<=n} (1 - 1/p)^{-1} <= e^{U+1} log n; not PickHypF, not GRH",
    "RiemannLab.MertensThird.mertensProd_inv_mem":
        "CLASSICAL, unconditional (Mertens' third theorem, inverse form): for n >= 2, e^{-(U+1)}/log n <= prod_{p<=n} (1 - 1/p) <= e^{-L}/log n; not PickHypF, not GRH",
    "RiemannLab.MertensThird.mertensThird_consts_le":
        "CLASSICAL, numerical: the explicit Mertens-third constants satisfy -10 <= L and U + 1 <= 11",
    "RiemannLab.MertensThird.abs_log_mertensProd_sub_loglog_le":
        "CLASSICAL, unconditional: |log prod_{p<=n} (1 - 1/p)^{-1} - loglog n| <= 11 for n >= 2; not PickHypF, not GRH",
    "RiemannLab.MertensThird.log_mertensProd_sub_loglog_isBigO":
        "CLASSICAL, unconditional: log prod_{p<=n} (1 - 1/p)^{-1} = loglog n + O(1); not PickHypF, not GRH",
    "RiemannLab.MertensAP4.abs_S_sub_pi_div_four_le":
        "CLASSICAL, unconditional (Leibniz remainder; value pi/4 from Mathlib): for n >= 1, |sum_{m<=n} chi_{-4}(m)/m - pi/4| <= 1/n; not PickHypF, not GRH",
    "RiemannLab.MertensAP4.A_mem":
        "CLASSICAL, elementary (alternating series): -log 3/3 <= sum_{m<=n} chi_{-4}(m) log m/m <= 0; not PickHypF, not GRH",
    "RiemannLab.MertensAP4.A_eq_sum":
        "CLASSICAL, elementary (log = Lambda * 1): sum_{m<=n} chi_{-4}(m) log m/m = sum_{d<=n} chi_{-4}(d) Lambda(d)/d * S(floor(n/d)); not PickHypF, not GRH",
    "RiemannLab.MertensAP4.abs_B_le":
        "CLASSICAL, unconditional (Mertens-Dirichlet, von Mangoldt form, explicit): |sum_{d<=n} chi_{-4}(d) Lambda(d)/d| <= C_B = (4/pi)(log 3/3 + 2(log 4 + 4)); not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.MertensAP4.abs_Bp_le":
        "CLASSICAL, unconditional: |sum_{p<=n} chi_{-4}(p) log p/p| <= C_B + 2; not PickHypF, not GRH",
    "RiemannLab.MertensAP4.abs_P1_sub_half_log_le":
        "CLASSICAL, unconditional (Mertens' first theorem for p = 1 mod 4, explicit): for n >= 1, |sum_{p<=n, p=1 (4)} log p/p - (1/2) log n| <= C_1 = (log 4 + 4)/2 + log 2/4 + (C_B + 2)/2; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.MertensAP4.abs_P3_sub_half_log_le":
        "CLASSICAL, unconditional (Mertens' first theorem for p = 3 mod 4, explicit): for n >= 1, |sum_{p<=n, p=3 (4)} log p/p - (1/2) log n| <= C_1; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.MertensAP4.C1_le_twelve":
        "CLASSICAL, numerical: the explicit constant C_1 of the mod-4 Mertens theorem is at most 12; not PickHypF, not GRH",
    "RiemannLab.MertensAP4.abs_P1_sub_half_log_le_twelve":
        "CLASSICAL, unconditional: |sum_{p<=n, p=1 (4)} log p/p - (1/2) log n| <= 12 for n >= 1; not PickHypF, not GRH",
    "RiemannLab.MertensAP4.abs_P3_sub_half_log_le_twelve":
        "CLASSICAL, unconditional: |sum_{p<=n, p=3 (4)} log p/p - (1/2) log n| <= 12 for n >= 1; not PickHypF, not GRH",
    "RiemannLab.MertensSecondAP4.P_two_eq":
        "CLASSICAL, elementary: the only prime <= 2 is 2, so sum_{p<=2, p=a (4)} log p/p = log 2 * sum_{p<=2, p=a (4)} 1/p; not PickHypF, not GRH",
    "RiemannLab.MertensSecondAP4.G_mem_of":
        "CLASSICAL, unconditional (Abel summation, general form): if |sum_{p<=m, p=a (4)} log p/p - (1/2) log m| <= K for all m >= 1, the Abel remainder G_a(n) = R_a(n) - P_a(n)/log n satisfies G_a(n) - (loglog n - loglog 2)/2 in [-K(1/log 2 - 1/log n) - (1 - 2/n)/(2 log^2 2), K(1/log 2 - 1/log n)] for n >= 2; not PickHypF, not GRH",
    "RiemannLab.MertensSecondAP4.R_sub_half_loglog_mem_of":
        "CLASSICAL, unconditional (general form): under |P_a(m) - (1/2) log m| <= K for m >= 1, 1/2 - loglog 2/2 - K/log 2 - 1/(2 log^2 2) <= sum_{p<=n, p=a (4)} 1/p - (1/2) loglog n <= 1/2 - loglog 2/2 + K/log 2 for n >= 2; not PickHypF, not GRH",
    "RiemannLab.MertensSecondAP4.consts_twelve_le":
        "CLASSICAL, numerical: for K = 12 both constants of R_sub_half_loglog_mem_of lie in [-19, 19]",
    "RiemannLab.MertensSecondAP4.abs_R1_sub_half_loglog_le":
        "CLASSICAL, unconditional (Mertens' second theorem for p = 1 mod 4, explicit): |sum_{p<=n, p=1 (4)} 1/p - (1/2) loglog n| <= 19 for n >= 2; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.MertensSecondAP4.abs_R3_sub_half_loglog_le":
        "CLASSICAL, unconditional (Mertens' second theorem for p = 3 mod 4, explicit): |sum_{p<=n, p=3 (4)} 1/p - (1/2) loglog n| <= 19 for n >= 2; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.MertensSecondAP4.tendsto_R1_atTop":
        "CLASSICAL, unconditional (quantitative Dirichlet mod 4): sum_{p<=n, p=1 (4)} 1/p -> infinity; not PickHypF, not GRH",
    "RiemannLab.MertensSecondAP4.tendsto_R3_atTop":
        "CLASSICAL, unconditional (quantitative Dirichlet mod 4): sum_{p<=n, p=3 (4)} 1/p -> infinity; not PickHypF, not GRH",
    "RiemannLab.MertensSecondAP4.R1_sub_half_loglog_isBigO":
        "CLASSICAL, unconditional: sum_{p<=n, p=1 (4)} 1/p = (1/2) loglog n + O(1); not PickHypF, not GRH",
    "RiemannLab.MertensSecondAP4.R3_sub_half_loglog_isBigO":
        "CLASSICAL, unconditional: sum_{p<=n, p=3 (4)} 1/p = (1/2) loglog n + O(1); not PickHypF, not GRH",
    "RiemannLab.MertensThirdAP4.one_sub_inv_prime_pos":
        "elementary: 0 < 1 - 1/p for every prime p",
    "RiemannLab.MertensThirdAP4.prodAP_pos":
        "CLASSICAL, elementary: P_a(n) = prod_{p<=n, p=a (4)} (1-1/p)^{-1} > 0; not PickHypF, not GRH",
    "RiemannLab.MertensThirdAP4.log_prodAP":
        "CLASSICAL, elementary: log P_a(n) = sum_{p<=n, p=a (4)} -log(1-1/p); not PickHypF, not GRH",
    "RiemannLab.MertensThirdAP4.prodAP_eq_exp":
        "CLASSICAL, elementary: P_a(n) = exp(sum_{p<=n, p=a (4)} -log(1-1/p)); not PickHypF, not GRH",
    "RiemannLab.MertensThirdAP4.logEulerAP_sub_R_mem":
        "CLASSICAL, elementary: 0 <= sum_{p<=n, p=a (4)} (-log(1-1/p) - 1/p) <= 1 for n >= 1 (subset of the telescoping MertensThird.eulerCorrSum); not PickHypF, not GRH",
    "RiemannLab.MertensThirdAP4.logEulerAP_sub_half_loglog_mem_of":
        "CLASSICAL, unconditional (general form): if |sum_{p<=m, p=a (4)} 1/p - (1/2) loglog m| <= C for all m >= 2, then -C <= log P_a(n) - (1/2) loglog n <= C + 1 for n >= 2; not PickHypF, not GRH",
    "RiemannLab.MertensThirdAP4.logEulerAP1_sub_half_loglog_mem":
        "CLASSICAL, unconditional (Mertens' third theorem for p = 1 mod 4, log form, explicit): -19 <= sum_{p<=n, p=1 (4)} -log(1-1/p) - (1/2) loglog n <= 20 for n >= 2; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.MertensThirdAP4.logEulerAP3_sub_half_loglog_mem":
        "CLASSICAL, unconditional (Mertens' third theorem for p = 3 mod 4, log form, explicit): -19 <= sum_{p<=n, p=3 (4)} -log(1-1/p) - (1/2) loglog n <= 20 for n >= 2; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.MertensThirdAP4.abs_log_prodAP1_sub_half_loglog_le":
        "CLASSICAL, unconditional: |log prod_{p<=n, p=1 (4)} (1-1/p)^{-1} - (1/2) loglog n| <= 20 for n >= 2; not PickHypF, not GRH",
    "RiemannLab.MertensThirdAP4.abs_log_prodAP3_sub_half_loglog_le":
        "CLASSICAL, unconditional: |log prod_{p<=n, p=3 (4)} (1-1/p)^{-1} - (1/2) loglog n| <= 20 for n >= 2; not PickHypF, not GRH",
    "RiemannLab.MertensThirdAP4.sqrt_eq_exp_half_log":
        "elementary real analysis: sqrt x = exp((log x)/2) for x > 0",
    "RiemannLab.MertensThirdAP4.prodAP_mem_of":
        "CLASSICAL, elementary: L <= log P_a(n) - (1/2) loglog n <= U implies exp(L) sqrt(log n) <= P_a(n) <= exp(U) sqrt(log n) for n >= 2",
    "RiemannLab.MertensThirdAP4.prodAP1_mem":
        "CLASSICAL, unconditional (Mertens' third theorem for p = 1 mod 4, explicit): exp(-19) sqrt(log n) <= prod_{p<=n, p=1 (4)} (1-1/p)^{-1} <= exp(20) sqrt(log n) for n >= 2; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.MertensThirdAP4.prodAP3_mem":
        "CLASSICAL, unconditional (Mertens' third theorem for p = 3 mod 4, explicit): exp(-19) sqrt(log n) <= prod_{p<=n, p=3 (4)} (1-1/p)^{-1} <= exp(20) sqrt(log n) for n >= 2; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.MertensThirdAP4.tendsto_prodAP_of":
        "CLASSICAL, elementary: if sum_{p<=n, p=a (4)} 1/p -> infinity then P_a(n) -> infinity",
    "RiemannLab.MertensThirdAP4.tendsto_prodAP1_atTop":
        "CLASSICAL, unconditional: prod_{p<=n, p=1 (4)} (1-1/p)^{-1} -> infinity; not PickHypF, not GRH",
    "RiemannLab.MertensThirdAP4.tendsto_prodAP3_atTop":
        "CLASSICAL, unconditional: prod_{p<=n, p=3 (4)} (1-1/p)^{-1} -> infinity; not PickHypF, not GRH",
    "RiemannLab.MertensThirdAP4.tendsto_inv_prodAP1_zero":
        "CLASSICAL, unconditional: prod_{p<=n, p=1 (4)} (1-1/p) -> 0; not PickHypF, not GRH",
    "RiemannLab.MertensThirdAP4.tendsto_inv_prodAP3_zero":
        "CLASSICAL, unconditional: prod_{p<=n, p=3 (4)} (1-1/p) -> 0; not PickHypF, not GRH",
    "RiemannLab.MertensThirdAP4.log_prodAP1_sub_half_loglog_isBigO":
        "CLASSICAL, unconditional: log prod_{p<=n, p=1 (4)} (1-1/p)^{-1} = (1/2) loglog n + O(1); not PickHypF, not GRH",
    "RiemannLab.MertensThirdAP4.log_prodAP3_sub_half_loglog_isBigO":
        "CLASSICAL, unconditional: log prod_{p<=n, p=3 (4)} (1-1/p)^{-1} = (1/2) loglog n + O(1); not PickHypF, not GRH",
    "RiemannLab.PolyaVinogradov.polyaVinogradov_harmonic":
        "CLASSICAL, unconditional (Polya-Vinogradov, harmonic form): for every primitive Dirichlet character chi mod N > 1 and all M, H in N, |sum_{n<H} chi(M+n)| <= sqrt N * H_N, via the Gauss-sum representation and the chord bound; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.PolyaVinogradov.polyaVinogradov":
        "CLASSICAL, unconditional (Polya-Vinogradov): for every primitive chi mod N > 1 and all M, H, |sum_{n<H} chi(M+n)| <= sqrt N (1 + log N)",
    "RiemannLab.PolyaVinogradov.polyaVinogradov_prime":
        "CLASSICAL, unconditional: for every nontrivial chi mod a prime p (hence primitive) and all M, H, |sum_{n<H} chi(M+n)| <= sqrt p (1 + log p)",
    "RiemannLab.cosPolySharpAll_sharp":
        "CLASSICAL, elementary: for every n >= 1 the nonnegative cosine polynomial |sum_{k<=n} sin((k+1)pi/(n+2)) e^{ikt}|^2 attains a_1 = 2 cos(pi/(n+2)) a_0",
    "RiemannLab.cosPolySharpAll_isLeast":
        "CLASSICAL, elementary: 2 cos(pi/(n+2)) is the least rho with a_1 <= rho a_0 for every nonnegative cosine polynomial of degree n >= 1 (Fejer-Egervary-Szasz constant optimal)",
    "RiemannLab.LOneBound.norm_LFunction_real_le_harmonic_add_one":
        "CLASSICAL, unconditional: for every nontrivial Dirichlet character chi mod N and real sigma > 1, |L(sigma, chi)| <= H_N + 1 (block cancellation and telescoping)",
    "RiemannLab.LOneBound.norm_LFunction_one_le_harmonic_add_one":
        "CLASSICAL, unconditional: for every nontrivial chi mod N, |L(1, chi)| <= H_N + 1 (limit sigma -> 1+ by continuity)",
    "RiemannLab.LOneBound.norm_LFunction_one_le_two_add_log":
        "CLASSICAL, unconditional: for every nontrivial chi mod N, |L(1, chi)| <= 2 + log N; not PickHypF, not ZeroFreeRe, not GRH",
    "RiemannLab.countertermTrunc_pick_ge_chi4_gen_window":
        "CLASSICAL, unconditional given a certified zero-free box of height T0 for chi_{-4}: truncated Pick inequality at a good Y near Y0 with explicit K on the window (2Y <= T0 or lo right of the explicit ZFR); not PickHypF, not GRH",
    "RiemannLab.countertermTrunc_pick_ge_chi4_gen_full_window":
        "CLASSICAL: with a certified box of height T0, full node window (3/4, 1) for 1/4 <= Y0 <= T0/2 - 1/4, explicit K",
    "RiemannLab.countertermTrunc_pick_ge_chi4_cert153_window":
        "CLASSICAL, unconditional, finite-height: enlarged window (2Y <= 153 or explicit ZFR) from the certified box of height 153 (Cert/M41); not PickHypF, not GRH",
    "RiemannLab.countertermTrunc_pick_ge_chi4_cert153_full_window":
        "CLASSICAL, unconditional, finite-height: for 1/4 <= Y0 <= 76, full node window (3/4, 1), explicit K, no hypotheses; not PickHypF, not GRH",
    "RiemannLab.posWidth_max_eq":
        "CLASSICAL, elementary: the maximum of B/(t+1) - A/t over t > 0 is attained at t = sqrt A / (sqrt B - sqrt A), where it equals (sqrt B - sqrt A)^2",
    "RiemannLab.posWidth_341_eq":
        "CLASSICAL: 3 + 4 cos t + cos 2t = 2 (1 + cos t)^2 (real form of the 3-4-1 inequality)",
    "RiemannLab.posWidth_P2_expand":
        "CLASSICAL: expansion of P2(t) = (1 + cos t)(1/2 + cos t)^2 as the cosine polynomial 5/4 + 2 cos t + cos 2t + (1/4) cos 3t",
    "RiemannLab.finSpec_hasSum_genfun":
        "CLASSICAL (finite-spectrum Landau lemma): closed form of the generating function sum (C R^m - Re sum alpha_i^m) z^m",
    "RiemannLab.finSpec_landau_norm_le_of_abs_re":
        "CLASSICAL (finite-spectrum Landau lemma): the two-sided corollary, |Re sum alpha_i^m| <= C R^m for all m >= 1 implies |alpha_i| <= R",
    "RiemannLab.finSpec_landau_fin":
        "CLASSICAL (finite-spectrum Landau lemma): specialisation to a family indexed by Fin n",
    "RiemannLab.rpow_neg_two_eq_inv_sq":
        "elementary: x^(-(1+1)) = (x^2)^(-1) for x >= 0",
    "RiemannLab.norm_le_mul_norm_sub_of_le":
        "elementary: |u| <= (1 + |s|/delta) |s - u| when |s - u| >= delta > 0",
    "RiemannLab.sub_one_le_norm_sub":
        "points of the strip 1/4 <= Re u <= 1 stay at distance >= Re s - 1 from s",
    "RiemannLab.quarter_sub_le_norm_sub":
        "points of the strip 1/4 <= Re u <= 1 stay at distance >= 1/4 - Re s from s",
    "RiemannLab.exists_dist_strip":
        "a point with Re s > 1 or Re s < 1/4 is at positive distance from the strip 1/4 <= Re u <= 1",
    "RiemannLab.re_inv_sub_eq":
        "Re 1/(s - u) = (Re s - Re u)/|s - u|^2",
    "RiemannLab.re_inv_sub_nonneg":
        "Re 1/(s - u) >= 0 when Re u <= Re s",
    "RiemannLab.cosPoly_continuous":
        "CLASSICAL, elementary: a cosine polynomial P(t) = sum_{k<=n} a_k cos(k t) is continuous",
    "RiemannLab.cosPoly_integral_cos_int":
        "CLASSICAL, elementary: int_0^{2 pi} cos(m x) dx = 2 pi [m = 0] for m in Z",
    "RiemannLab.cosPolySharpAll_sum_cos_node":
        "CLASSICAL, elementary (discrete orthogonality): sum_{j<n+2} cos(m (2j+1) pi/(n+2)) = 0 for 0 < m < n + 2",
    "RiemannLab.cosPolySharpAll_quadrature":
        "CLASSICAL, elementary (positive quadrature identity): for n >= 1, sum_{j<n+2} (cos h - cos t_j) P(t_j) = (n+2)(a_0 cos h - a_1/2), h = pi/(n+2)",
    "RiemannLab.cosPolySharpAll_weight_nonneg":
        "CLASSICAL, elementary: the quadrature weights cos(pi/(n+2)) - cos(t_j) are nonnegative",
    "RiemannLab.cosPolySharpAll_coeff_one_le":
        "CLASSICAL, elementary (sharp Fejer-Egervary-Szasz, every degree): one-sided bound a_1 <= 2 cos(pi/(n+2)) a_0 for a nonnegative cosine polynomial of degree n >= 1",
    "RiemannLab.cosPolySharpAll_width_const_le":
        "CLASSICAL, elementary: the width constant (sqrt a_1 - sqrt a_0)^2 / C is at most (sqrt(2 cos(pi/(n+2))) - 1)^2 a_0 / C",
    "RiemannLab.cosPolySharpAll_sq_add_sq":
        "CLASSICAL, elementary: the squared modulus of the extremal exponential sum, written as a cosine polynomial",
    "RiemannLab.cosPolySharpAll_eigen_sum":
        "CLASSICAL, elementary (eigenvector identity): sum_{k<n} c_k c_{k+1} = cos(pi/(n+2)) sum_{k<n+1} c_k^2 for the extremal coefficients",
    "RiemannLab.cosPolySharpAll_wit_nonneg":
        "CLASSICAL, elementary: the extremal cosine polynomial of degree n is nonnegative",
    "RiemannLab.cosPolySharpAll_wit_zero_pos":
        "CLASSICAL, elementary: the constant coefficient of the extremal cosine polynomial is positive",
    "RiemannLab.cosPolySharpAll_wit_one":
        "CLASSICAL, elementary: the first coefficient of the extremal cosine polynomial attains 2 cos(pi/(n+2)) times its constant coefficient",
    "RiemannLab.PolyaVinogradov.pv_geom_norm_le":
        "CLASSICAL: geometric sums on the unit circle, |sum_{n<H} z^n| <= 2/|1 - z| for |z| = 1, z != 1",
    "RiemannLab.PolyaVinogradov.pv_inv_chord_le":
        "CLASSICAL (chord bound): for 0 < k < N, 2/|1 - e(k/N)| <= (N/2)(1/k + 1/(N-k))",
    "RiemannLab.PolyaVinogradov.pv_harmonic_sum_le":
        "CLASSICAL: sum_{0<k<N} (1/k + 1/(N-k)) <= 2 H_N",
    "RiemannLab.PolyaVinogradov.pv_interval_exp_sum_le":
        "CLASSICAL: for a != 0 in ZMod N, |sum_{n<H} e(a(M+n))| <= (N/2)(1/k + 1/(N-k)) with k = a.val",
    "RiemannLab.LOneBound.rpow_neg_le_inv":
        "elementary: n^(-sigma) <= 1/n for sigma >= 1",
    "RiemannLab.LOneBound.term_eq_lterm":
        "the Dirichlet series term chi(n) n^(-sigma) agrees with the L-series term",
    "RiemannLab.LOneBound.sum_block_char_eq_zero":
        "CLASSICAL: sum_{r<N} chi(kN + r) = 0 for a nontrivial character mod N",
    "RiemannLab.LOneBound.norm_block_le":
        "CLASSICAL (block bound): for k >= 1, |sum_{r<N} chi(kN+r)(kN+r)^(-sigma)| <= N((kN)^(-sigma) - ((k+1)N)^(-sigma))",
    "RiemannLab.LOneBound.norm_partial_le":
        "CLASSICAL (partial sums): for sigma >= 1 and every K, |sum_{n < N(K+1)} chi(n) n^(-sigma)| <= H_N + N(N^(-sigma) - ((K+1)N)^(-sigma))",
    "RiemannLab.LFunction_chi4_ne_zero_box_gen_or_explicit":
        "CLASSICAL, finite-height: L(w, chi_{-4}) != 0 on lo <= Re w, |Im w| <= T when 1/2 < lo and either T <= T0 (zero-free box certified to height T0) or lo lies right of the explicit zero-free region",
    "RiemannLab.joint_zero_finset":
        "CLASSICAL: the zeros of L(., chi) in closedBall (4 + i tau0) (77/20) form a finite set of cardinality <= log(10 N (|tau0| + 8) Z(3/2)) / log(78/77)",
    "RiemannLab.joint_bound_of_sep":
        "CLASSICAL: a height tau in [tau0 - 1/2, tau0 + 1/2] far from the zeros of L(., chi) near 4 + i tau0 is good: L(sigma + i tau, chi) != 0 and |1/L| <= exp(joint_goodExp2 chi tau0) on 1/4 <= sigma <= 3",
    "RiemannLab.joint_edge_bound_of_good_height":
        "CLASSICAL: edge bound at a joint good height, on both edges Im w = +-tau, for every chi != 1",
}
# no theorem is open any more; kept for the audit (a theorem listed here must use sorryAx)
OPEN: dict[str, str] = {}
NAMED_HYPOTHESES = {
    "RiemannLab.PickHypF": "for a, b in (3/4, 1) with C_E(a), C_E(b), C_E((a+b)/2) < oo: C_E((a+b)/2)^2 <= C_E(a) C_E(b); "
                           "equivalent to GRH(chi) (grh_iff_pickHypF, since FinAE is proved: finAE_of_ne_one); proving it is proving GRH",
    "RiemannLab.FinAE": "C_E(alpha) < oo for a.e. alpha in (3/4, 1); now proved unconditionally for chi != 1 "
                        "(finAE_of_ne_one)",
    "RiemannLab.FinPropHypE": "PickHypF guarded only at the endpoints; propagates finiteness, so with FinAE it is "
                              "grh_iff_countertermE_lt_top in disguise (the Pick inequality is idle)",
    "RiemannLab.ZeroTailSmall": "for every eps > 0 there is T0 with normTail(f_chi - sum_(|Im rho| <= T) zeroTerm) <= eps for all T >= T0, "
                                "alpha near 3/4, X >= 1; implied under GRH, multiplicities <= K by "
                                "sum_rho sum_j |zeroCoef| < oo, chi primitive (zeroTailSmall_of_summable), and at X = 1 by "
                                "ZeroL2Log (zeroTailSmallOne_of_L2Log); at X = 1 equivalent to the finite blow-up limit "
                                "normTail(f_chi, 1) -> blowupConst chi K (tendsto_iff_zeroTailSmallOne); not provable from "
                                "GRH alone with current knowledge (needs B_chi < oo, open: lower bounds for |L^(K)(rho)|)",
    "RiemannLab.ZeroL2Log": "sum_rho (sum_j |zeroCoef_j|^2) log(|Im rho| + 8)^(2K+1) < oo; implies ZeroTailSmallOn chi K {1} "
                            "and the blow-up limit under GRH, mult <= K, chi primitive (blowup_limit_of_L2Log)",
    "RiemannLab.ZeroTailSmallOn": "ZeroTailSmall restricted to X in S; ZeroTailSmall gives it on [1, oo) (ZeroTailSmall.on); on S = {1} "
                                  "equivalent to the blow-up limit at X = 1 under GRH (tendsto_iff_zeroTailSmallOne)",
    "RiemannLab.TowerTailComparisonMult": "h^(2K-1) (2n)^(2h) (C(alpha) - S_n(alpha) - int_{2n}^oo |f_chi|^2 x^(1-2alpha)) "
                                          "<= eps e_(2K-2)(2h log 2n) for all n >= 1, alpha near 3/4; proved "
                                          "(towerTailComparisonMult_of_GRH) under the hypotheses of blowup_limit_mult",
    "RiemannLab.ZeroExpansionMult": "M_chi(x) = sum_rho zeroTerm chi rho x + r(x) for x > 1, zeroTerm = (sum_{j<mult} zeroCoef_j (log x)^j) "
                                    "x^(-(1-rho)/2), int_1^oo |r|^2 x^(-1/2) < oo; proved (zeroExpansionMult_of_GRH) under GRH, "
                                    "multiplicities <= K, sum_rho sum_j |zeroCoef| < oo, chi primitive",
    "RiemannLab.TowerTailComparison": "h (2n)^(2h) (C(alpha) - S_n(alpha) - int_{2n}^oo |f_chi|^2 x^(1-2alpha)) <= eps "
                                      "for all n >= 1, alpha near 3/4 (Laguerre tail vs x-tail at the turning point); "
                                      "now proved (towerTailComparison_of_GRH) under the hypotheses of blowup_limit, "
                                      "via the Laguerre operator and Bessel, no Plancherel-Rotach",
    "RiemannLab.ZeroExpansion": "M_chi(x) = sum_rho c_rho x^(-(1-rho)/2) + r(x) for x > 1, c_rho = Gamma((1-rho)/2)/(2 L'(rho)), "
                                "int_1^oo |r|^2 x^(-1/2) < oo; now proved (zeroExpansion_of_GRH) under GRH, simple zeros, "
                                "sum |c_rho| < oo, chi primitive",
    "RiemannLab.MellinPlancherel": "Mellin-Plancherel on Re s = c; now proved (mellin_plancherel) and "
                                   "discharged for M~_chi in combined_norm_identity_unconditional",
    "RiemannLab.ZeroFreeRegion": "for |Im w| >= 1 and 1 - c/log(|Im w| + 3) <= Re w <= 3, L(w, chi) != 0 and "
                                 "|1/L(w, chi)| <= C log(|Im w| + 3)^A (de la Vallee Poussin / Landau); now proved with A = 1 "
                                 "for every chi != 1 (zeroFreeRegion_holds) and discharged in norm_M_le_uncond, "
                                 "norm_fM_le_uncond and truncNormSq_le_uncond",
}


def find_lake() -> str | None:
    p = shutil.which("lake")
    if p:
        return p
    cand = Path.home() / ".elan" / "bin" / "lake"
    return str(cand) if cand.exists() else None


def _run(cmd, timeout):
    env = dict(os.environ)
    env["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + env.get("PATH", "")
    return subprocess.run(cmd, cwd=LEAN_DIR, capture_output=True, text=True, timeout=timeout, env=env)


def build(timeout: int = 4 * 3600) -> dict:
    lake = find_lake()
    if lake is None:
        return {"ok": False, "skipped": True, "log": "lake not found (install elan: https://lean-lang.org)"}
    t0 = time.time()
    r = _run([lake, "build"], timeout)
    out = r.stdout + r.stderr
    sorry_warnings = sorted(set(re.findall(r"(RiemannLab/\S+\.lean):\d+:\d+: warning: declaration uses [`']sorry[`']", out)))
    return {"ok": r.returncode == 0, "skipped": False, "seconds": time.time() - t0,
            "sorry_files": sorry_warnings, "log": out[-4000:]}


_AX = re.compile(r"'([\w.']+)' depends on axioms: \[([^\]]*)\]")
_NOAX = re.compile(r"'([\w.']+)' does not depend on any axioms")


def parse_axioms(text: str) -> dict[str, set[str]]:
    res = {m.group(1): {a.strip() for a in m.group(2).split(",") if a.strip()} for m in _AX.finditer(text)}
    res.update({m.group(1): set() for m in _NOAX.finditer(text)})
    return res


def classify(axioms: dict[str, set[str]]) -> dict:
    problems = []
    for name in PROVED:
        if name not in axioms:
            problems.append(f"{name}: missing from audit output")
        elif "sorryAx" in axioms[name]:
            problems.append(f"{name}: listed as proved but depends on sorryAx")
        elif axioms[name] - STANDARD_AXIOMS:
            problems.append(f"{name}: extra axioms {sorted(axioms[name] - STANDARD_AXIOMS)}")
    for name in OPEN:
        if name not in axioms:
            problems.append(f"{name}: missing from audit output")
        elif "sorryAx" not in axioms[name]:
            problems.append(f"{name}: listed as open but no longer uses sorryAx (update the lists)")
    return {"ok": not problems, "problems": problems,
            "proved": [n for n in PROVED if n in axioms and axioms[n] <= STANDARD_AXIOMS],
            "open": [n for n in OPEN if n in axioms and "sorryAx" in axioms[n]]}


_PRINT_AXIOMS = re.compile(r"^\s*#print\s+axioms\s+(\S+)\s*$", re.M)


def audit_file_names(path: Path | None = None) -> list[str]:
    """Names listed by a `#print axioms` line in lean/Audit.lean, in file order."""
    text = (path or LEAN_DIR / "Audit.lean").read_text()
    return _PRINT_AXIOMS.findall(text)


def registry_consistency(audit_names: list[str] | None = None) -> list[str]:
    """Both directions between the registry (PROVED, OPEN) and the `#print axioms` lines of Audit.lean:
    every registered name must have an audit line, and every audited name must be registered.
    Needs no Lean toolchain. Returns the list of problems (empty when consistent)."""
    names = audit_file_names() if audit_names is None else list(audit_names)
    registered = set(PROVED) | set(OPEN)
    printed = set(names)
    problems = []
    for n in PROVED:
        if n not in printed:
            problems.append(f"{n}: registered as proved but has no #print axioms line in Audit.lean")
    for n in OPEN:
        if n not in printed:
            problems.append(f"{n}: registered as open but has no #print axioms line in Audit.lean")
    seen = set()
    for n in names:
        if n not in registered:
            problems.append(f"{n}: audited in Audit.lean but not registered in PROVED or OPEN")
        if n in seen:
            problems.append(f"{n}: audited more than once in Audit.lean")
        seen.add(n)
    both = set(PROVED) & set(OPEN)
    for n in sorted(both):
        problems.append(f"{n}: registered both as proved and as open")
    return problems


def audit(timeout: int = 1800) -> dict:
    lake = find_lake()
    if lake is None:
        return {"ok": False, "skipped": True, "problems": ["lake not found"]}
    r = _run([lake, "env", "lean", "Audit.lean"], timeout)
    out = r.stdout + r.stderr
    res = classify(parse_axioms(out))
    reg = registry_consistency()
    res["problems"] = res["problems"] + reg
    res["ok"] = res["ok"] and not reg
    res.update({"skipped": False, "raw": out, "returncode": r.returncode})
    res["ok"] = res["ok"] and r.returncode == 0
    return res


# ------------------------------------------------------------------ numerics of the Lean statements
def g(t):
    """Lean `RiemannLab.g`: e^-t - 1."""
    return mp.exp(-t) - 1


def mellin_g_numeric(s) -> dict:
    s = mp.mpc(s)
    with mp.workdps(30):
        # [0, 40] by quadrature; on [40, oo): int x^(s-1) e^-x by quadrature, int x^(s-1) = -40^s/s exactly
        # [0, 1] termwise: e^-x - 1 = sum_{k>=1} (-x)^k/k!, int_0^1 x^(s-1+k) dx = 1/(s+k)
        val = mp.nsum(lambda k: (-1) ** k / (mp.factorial(k) * (s + k)), [1, mp.inf])
        val += mp.quad(lambda x: x ** (s - 1) * g(x), [1, 10, 40])
        val += mp.quad(lambda x: x ** (s - 1) * mp.exp(-x), [40, mp.inf]) + mp.mpf(40) ** s / s
        ex = mp.gamma(s)
    return {"s": complex(s), "rel_err": float(abs(val - ex) / abs(ex))}


def K_numeric(sigma: float) -> dict:
    """K(sigma) = int t^(sigma-1) |e^-t - 1| dt = -Gamma(sigma) (closed form, not used by Lean: Lean only needs K finite)."""
    with mp.workdps(30):
        val = -mp.nsum(lambda k: (-1) ** k / (mp.factorial(k) * (sigma + k)), [1, mp.inf])
        val += mp.quad(lambda t: t ** (sigma - 1) * (1 - mp.exp(-t)), [1, 10, 40])
        val += -mp.quad(lambda t: t ** (sigma - 1) * mp.exp(-t), [40, mp.inf]) - mp.mpf(40) ** sigma / sigma
        ex = -mp.gamma(sigma)
    return {"sigma": sigma, "rel_err": float(abs(val - ex) / abs(ex))}


def scale_identity_numeric(x: float, s) -> float:
    s = mp.mpc(s)
    lhs = mp.mpf(1 / x ** 2) ** (-s) / x
    rhs = 1 / mp.mpf(x) ** (1 - 2 * s)
    return float(abs(lhs - rhs) / abs(rhs))


def Mt_direct(chi, x: float, nmax: int = 200000) -> complex:
    """Lean `RiemannLab.Mt`: sum_n mu(n) chi(n)/n (e^{-x/n^2} - 1), truncated (tail <= x/(2 nmax^2))."""
    from . import hlr
    import numpy as np
    mu = hlr._mu(nmax)
    n = np.arange(1, nmax + 1, dtype=float)
    if chi is None:
        cv = np.ones(nmax)
    else:
        vals = np.array([complex(v) for v in hlr.exact_values(chi)])
        cv = vals[np.arange(1, nmax + 1) % chi.q]
    return complex(np.sum(mu[1:nmax + 1] * cv / n * np.expm1(-x / n ** 2)))


def numerics() -> dict:
    from . import combined as C, hecke, hlr
    out = {}
    out["mellin_g"] = [mellin_g_numeric(s) for s in (-0.5, -0.25 + 3j, -0.9 + 1j, -0.1 - 2j)]
    out["K"] = [K_numeric(sg) for sg in (-0.5, -0.9, -0.1)]
    out["scale_identity"] = max(scale_identity_numeric(x, s) for x in (1, 2, 7) for s in (-0.5 + 1j, -0.3 - 4j))
    chi = hecke.primitive_characters(5)[1]  # complex character mod 5
    ser = hlr.Series(chi, 0, xmax=30)
    c0 = complex(hlr.inv_L1(chi))
    out["Mt_vs_M_minus_c0"] = max(abs(Mt_direct(chi, x) - (complex(ser(x)) - c0)) for x in (0.5, 3.0, 20.0))
    ze = hlr.ZeroExpansion(chi, hecke.line_zeros(chi, 40.0), hecke.line_zeros(chi.conj(), 40.0))
    out["mellin_Mt"] = [hlr.mellin_strip(chi, s, ser, ze, 30.0) for s in (-0.5 + 1j, -0.3 - 2j)]
    for c in (-0.5, -0.25):
        x = C.line_norm_x(c, ser, ze, 30.0, hlr.inv_L1(chi))
        m = C.line_norm_mellin(chi, c, t_max=40.0)
        out[f"combined_norm_c={c}"] = {"x_side": x, "L_side": m, "rel_err": abs(x - m) / m}
    tol = 1e-8
    ok = (all(r["rel_err"] < 1e-12 for r in out["mellin_g"]) and all(r["rel_err"] < 1e-12 for r in out["K"])
          and out["scale_identity"] < 1e-12 and out["Mt_vs_M_minus_c0"] < 1e-8
          and all(r["rel_err"] < tol for r in out["mellin_Mt"])
          and all(out[k]["rel_err"] < tol for k in out if k.startswith("combined_norm")))
    out["ok"] = ok
    return out


def run(skip_build: bool = False, skip_numerics: bool = False) -> bool:
    print("== riemann-lab lean: combined norm identity in Lean 4 + Mathlib ==\n")
    ok = True
    if not skip_build:
        b = build()
        if b["skipped"]:
            print("[build]    SKIPPED:", b["log"])
            ok = False
        else:
            print(f"[build]    lake build: {'OK' if b['ok'] else 'FAILED'} in {b['seconds']:.0f}s; "
                  f"files with sorry: {b['sorry_files'] or 'none'}")
            if not b["ok"]:
                print(b["log"])
            ok &= b["ok"]
    a = audit()
    if a.get("skipped"):
        print("[audit]    SKIPPED: lake not found")
        ok = False
    else:
        print(f"[audit]    {'OK' if a['ok'] else 'FAILED'}")
        for n in PROVED:
            print(f"   PROVED  {n.split('.')[-1]:24s} {PROVED[n]}")
        for n in NAMED_HYPOTHESES:
            print(f"   HYPOTH  {n.split('.')[-1]:24s} {NAMED_HYPOTHESES[n]}")
        for n in OPEN:
            print(f"   OPEN    {n.split('.')[-1]:24s} {OPEN[n]}  [sorry]")
        for p in a["problems"]:
            print("   problem:", p)
        ok &= a["ok"]
    if not skip_numerics:
        nm = numerics()
        print(f"[numerics] {'OK' if nm['ok'] else 'FAILED'}")
        print("   mellin_g rel errors:", ", ".join(f"{r['rel_err']:.1e}" for r in nm["mellin_g"]))
        print("   K(sigma) = -Gamma(sigma) rel errors:", ", ".join(f"{r['rel_err']:.1e}" for r in nm["K"]))
        print(f"   scale_identity max rel error: {nm['scale_identity']:.1e}")
        print(f"   Lean Mt (direct sum) vs M_chi - 1/L(1,chi), chi mod 5: max abs diff {nm['Mt_vs_M_minus_c0']:.1e}")
        print("   mellin_Mt rel errors (chi mod 5):", ", ".join(f"{r['rel_err']:.1e}" for r in nm["mellin_Mt"]))
        for k in nm:
            if k.startswith("combined_norm"):
                r = nm[k]
                print(f"   {k}: x side {r['x_side']:.12f}, L side {r['L_side']:.12f}, rel err {r['rel_err']:.1e}")
        ok &= nm["ok"]
    print("\nresult:", "PASS" if ok else "FAIL")
    return ok
