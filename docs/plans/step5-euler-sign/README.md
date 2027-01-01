# Step 5, obstruction O6: search for an Euler-product sign (1 Jan 2027). NEGATIVE

Assigned in grok2claude `inbox/claude/2027-01-01-1430-grokbot-pr128-fold-green-gram-negative-euler-sign-next`:
find a sign or positivity carried by the prime-power coefficients of
`-L'/L(s, chi_{-4}) = sum Lambda(n) chi_{-4}(n) n^{-s}`, or by exact conductor-4 data, that the
Davenport–Heilbronn (DH) function lacks, and that is neither a zero-free half-plane nor a cutoff limit.

Every candidate was tested numerically on the true `chi_{-4}`, on planted off-line zeros, and on DH, and then
checked by an independent read-only reviewer. **None gives an unconditional input that detects off-line zeros.**
This is evidence and classification only. It is not a proof of anything about GRH.

| Candidate | Note | Verdict | Why |
|---|---|---|---|
| Bochner positive-definiteness of `t -> sum a_n n^{-sigma} cos(t log n)`, `a_n = Lambda_K(n) >= 0` (zeta_{Q(i)}) | `bochner_pd.md` | FALSE in the strip; B² version BLIND | Pointwise PD fails unconditionally (negative diagonal); the Besicovitch mean version is the coefficient statement `a_n >= 0` again and is blind to density-zero sets of zeros |
| Hermite–Biehler / Herglotz property of the completed log-derivative | `hb_local.md` | GRH-EQUIVALENT (at sigma0 = 1/2); zero-free half-plane (1/2 < sigma0 < 1); real-axis remainder BLIND | Local Euler factors have mean-zero real log-derivative, so no local Pick sign globalises |
| Landau's theorem on nonnegative Euler-product series built from zeta and L | `landau_nonneg.md` | BLIND | Every structural nonnegative F has its first real singularity at s = 1 (pole); GRH-equivalent only in the structural form |
| Li / Keiper coefficients, prime-power part | `li_coeffs.md` | GRH-EQUIVALENT (all n); prime part alone FALSE (sign change at n = 4); finite n BLIND | DH passes `lambda_n >= 0` for n up to about 3e5 |
| Pólya / Turán / Mertens-type sign of `sum_{n<=x} lambda(n) chi(n)` | `polya_turan.md` | Growth form GRH-EQUIVALENT (Landau one-sided, closed); sign form numerically indicated FALSE (uncertified); Turán form FALSE | One-sided prime-sum criterion of the closed type |
| Weil explicit-formula form on test functions of bounded support | `weil_support.md` | GRH-EQUIVALENT (all supports, Weil); BLIND at each fixed support (heuristic, numerical) | chi(2) = 0 only stretches the prime-free range to log 3; small-support positivity there is an uncertified conjecture (Galerkin), comes from the Gamma factor, and DH has it too; the support needed to see a planted zero grows like log(gamma0) |
| Theta kernel (`theta_chi = eta^3`) / Pólya / de Bruijn–Newman | `theta_kernel.md` | CLOSED: kernel positivity BLIND; `Lambda_chi <= 0` GRH-EQUIVALENT | The DH kernel and planted-zero kernels are also positive and log-concave; the heat flow sees the zero only through Lambda |
| Chebyshev bias (`sum_p chi(p) e^{-p/x} -> -inf` iff GRH, Hardy–Littlewood / Landau 1918) | reviewer note, no module | Closed type (Landau one-sided prime sum) | The "sign" is the prime-square main term from chi² = chi_0, the same as in `polya_turan.md` |

## Common mechanism

Every exact positivity found here (the nonnegative coefficients of zeta_{Q(i)}, `eta^3 > 0`, the conjectural
small-support positivity of the archimedean Weil term, the real-axis signs) is either a statement about coefficients or the Gamma factor, which DH shares or mimics, or
a global positivity whose unconditional proof is GRH itself (Weil, Li, Lagarias/de Branges, de Bruijn–Newman,
Landau one-sided). The Euler product enters only through (i) `|b(n)| <= Lambda(n)` and support on prime powers, and
(ii) `chi(2) = 0`, `chi(3) = -1`. Neither survives passage into `Re s <= 1` without a zero-free half-plane or a
cutoff limit, which is exactly obstruction O6.

## Lean

An independent read-only scout found no zero-sensitive Lean target. The two realistic unconditional targets,
(A) the coefficients of `zeta * L(chi_{-4})` and their support on sums of two squares, and (B) `L(sigma, chi_{-4})`
increasing for `sigma >= 1/log 3`, are classical and blind. Under the current rule (no new classical items), no PR
is proposed.

## Tests

`tests/test_step5_euler_sign_*.py` (7 files): 56 passed in 39 s
(`/workspace/claude-loop/logs/euler-all-pytest.log`). Numerical evidence only; float Galerkin numbers are not
certified.
