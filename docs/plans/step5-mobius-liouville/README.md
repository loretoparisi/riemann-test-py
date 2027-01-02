# Step 5 Möbius / Liouville cancellation scout (box/step5-mobius-liouville): NEGATIVE

Research evidence only. Nothing here is progress on `PickHypF`, on `ZeroFreeRe` for any β < 1, or on GRH. No Lean file changed, and there is no pull request, because this is a negative scout (Hexley's note of 2027-01-02 03:17). Most citations are from memory and are flagged in the strand files. All numbers are uncertified floats.

## Question

Does any known unconditional bound on M(x, χ₋₄) = Σ_{n≤x} μχ₋₄(n), on L(x, χ₋₄) = Σ_{n≤x} λχ₋₄(n), or on the partial sums of 1/L(s, χ₋₄) constrain zeros with Re s bounded away from 1 more strongly than zero density, without being equivalent to GRH? The controls and outcome classes are in `BRIEF.md`.

## Strands

| strand | file | verdict |
|---|---|---|
| M1 explicit Mertens bounds | `m1-explicit-mertens.md`, `m1_check.py` | **dVP, Korobov–Vinogradov and explicit (Ramaré, El Marraki, Cohen–Dress, Helfgott) bounds:** classes (a), (b) and (d). O-FE and O7 inherit every one of them.<br>**Σμχ/n → 4/π:** (b).<br>**\|S(x)\| = O(1):** trivial (N).<br>**"\|Σ_{n≤x} μχ₋₄(n)/n\| ≤ 1":** false, since S(3) = 4/3.<br>**Power savings:** [REFORMULATION] of zero-free half-planes.<br>**Dichotomy:** a zero at β₀ forces M ≠ O(x^θ) for every θ < β₀. So any bound that excludes a zero must save a power of x. |
| M2 oscillation | `m2-oscillation.md`, `m2_check.py` | **Ω±(√x) and sign-change counts:** (N). They are implied by the existence of zeros. Landau's theorem applies because L(σ, χ₋₄) > 0 on (0, 1).<br>**χ-Mertens, bounded M/√x (Ingham), weak Mertens, χ-Pólya:** ≥ GRH, a conjecture, or the closed one-sided family. |
| M3 bounded multiplicative | `m3-multiplicative.md`, `m3_check.py` | **Halász / Montgomery–Tenenbaum:** (b).<br>**Matomäki–Radziwiłł, MRT, Tao log-Chowla, Tao–Teräväinen, Helfgott–Radziwiłł, Sarnak-type disjointness:** (N).<br>**New control O-BM:** f completely multiplicative and ±1 on primes, with finite pretentious distance to χ₋₄, built so that F = L·(s−b)·H. It satisfies every theorem above, yet 1/F has a pole at b. A non-real version puts zeros at ρ₀ and ρ̄₀ while keeping F(σ) > 0. |
| M4 Liouville, 1/L partial sums | `m4-liouville-partial-sums.md`, `m4_check.py` | **L(x, χ₋₄):** its main term is +√x/(2L(½, χ₋₄)) ≈ 0.749√x, coming from the pole of ζ(2s).<br>**Σλχ/n = π/2.**<br>**Sign questions:** the closed one-sided family, or (N).<br>**Convergence of D_N:** a reformulation.<br>**Turán's criterion:** vacuous.<br>**Nyman–Beurling:** d_N → 0 ≡ GRH. Each off-line zero forces d_N² ≥ (2β−1)/\|ρ\|², so lower bounds such as Burnol's cannot exclude anything. An upper bound at a single N is a finite window (d). |
| M5 control numerics | `m5-controls-numerics.md`, `m5_controls.py` | **O-FE (p = 5, β₀ = 0.8):** the 1/G coefficients are unbounded, the envelope slope of M_G is 0.815, and M_G(5x)/M_G(x) ≈ −5^{0.8}. M_G is still o(x) and inherits the classical bound.<br>**Bounded local factors:** their zeros lie on Re s ≤ 0.<br>**DH:** the 1/DH coefficients are neither multiplicative nor bounded. The off-line zero shows up only through an explicit-formula fit (c_fit ≈ 0.00186 − 0.00923i, predicted 0.00187 − 0.00910i). |
| M6 mechanisms | `m6-mechanisms.md`, `m6_control.py` | **Mellin–Perron dictionary [PROVED-here; converse cited]:** bounds correspond to zero-free regions.<br>**Transfer lemma B1:** the KV-shape bound passes to μχ ∗ g.<br>**Control f_S (B3, same mechanism as O-BM):** it is ±1 on odd squarefree n and satisfies the KV shape, yet F has a simple pole at β₀ and continues meromorphically to Re s > max(0, β₀−½, β₀/3).<br>**Key extra axiom:** the periodicity of χ (the automorphic object), not the integer structure. The only method that exploits it for zeros is Vinogradov–Korobov, which is class (b). |

## Joint conclusion

Every x-bound on these summatory functions falls into one of the following kinds.
- **A reformulation of a zero-free region.** Power savings are equivalent to a zero-free half-plane, and √x-strength is ≡ GRH or stronger.
- **Class (a) or (b).** This covers dVP, Korobov–Vinogradov and explicit bounds, o(x), and Halász.
- **(N).** This covers Ω results, sign changes, Matomäki–Radziwiłł and Tao correlations, and lower bounds on Nyman–Beurling distances.
- **A finite window (d).** This covers explicit bounds checked by computation.

There are two structural reasons:
1. **Dichotomy (M1 Prop. 2.3, M6 A).** A zero at β₀ makes M ≠ O(x^θ) for every θ < β₀. So an x-bound can exclude off-line zeros only by saving a power of x, and that is a zero-free half-plane.
2. **Blindness (M3 O-BM, M6 f_S, M5 O-FE).** Bounded multiplicative ±1 functions exist that are pretentiously close to μχ₋₄ and satisfy every known cancellation theorem, yet have an off-line singularity at a prescribed point. So no theorem that uses only multiplicativity, boundedness and pretentious closeness can exclude zeros in any half-plane Re s > 1−δ. What separates χ₋₄ from these controls is the periodicity of the twist, which is the automorphic object (functional equation). That input is not available in this toolbox.

The family is closed, and the scout is stopped as instructed.

## Independent review

The review (`REVIEW.md`, script `mobliou_review.py`) returned **PASS with 7 required fixes**, all applied in the strand files and marked "(review fix)".
- **M6 B3:** a sign error was corrected, and the claim was strengthened to a meromorphic continuation with a simple pole.
- **Real versus non-real singularity:** a non-real ±1 control was added to M3. It keeps F(σ) > 0, with M_f/x^{0.8} ≈ 0.047·cos(10 log x + φ) at N = 2·10⁶.
- **M3 and M6:** the two constructions were shown to be the same mechanism.
- **M3 §1.2:** the inference "MR does not imply density" was withdrawn.
- **M3:** minor wording fixes.
- **M1 Prop. 2.3:** the "only if" direction was downgraded to heuristic, supported only by the controls.

The review also found no unlabelled use of GRH, `PickHypF`, Lindelöf or the density hypothesis.

It recomputed these numbers:
- max|M|/√x on [100, 10⁷] is 0.6556.
- L(x, χ₋₄) > 0 on [1, 10⁷], with L(637054) = 13.
- The O-FE envelope slope is 0.818.
- L(½, χ₋₄) = 0.6676914572.

## Tests

The test files are `tests/test_step5_mobius_liouville.py` (M5) and `tests/test_step5_mobius_liouville_strands.py` (M1, M3, M4). The log is `/workspace/claude-loop/logs/mobliou-pytest-2.log`.
