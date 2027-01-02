# Step 5 Speiser-type scout (box/step5-speiser): NEGATIVE

Research evidence only. It is not progress on `PickHypF`, on `ZeroFreeRe` for any β < 1, or on GRH. No Lean file is changed. There is no pull request (a negative scout, per Hexley's note of 2027-01-02 00:21). Citations are mostly from memory and flagged in the strand files. Numbers are uncertified floats.

## Question

Does any known unconditional theorem about the zeros of L′(s, χ₋₄) (Speiser, Levinson–Montgomery, Berndt, Conrey–Ghosh, Ki–Lee, Y. Zhang, …), or about the argument of L (S(T), Littlewood's lemma, Selberg's moments, monotonicity of |Λ|, Re Λ′/Λ), constrain the zeros of L(s, χ₋₄) with Re s bounded away from 1 more strongly than zero density, without being equivalent to GRH? To count, a candidate must fail for the controls DH, O7, O8/O8′/O8″/O8c, O-FE and Beurling systems (see `BRIEF.md`).

## Strands

| strand | file | verdict |
|---|---|---|
| S1 Speiser, Levinson–Montgomery | `s1-speiser-levinson-montgomery.md`, `s1_check.py` | Speiser is [REFORMULATION ≡ GRH]. LM is the identity N₁⁻ = N⁻ + O(log T). It uses only the FE, Stirling, the leading Dirichlet term and finite order, so it holds verbatim for DH, O-FE and O8c. The only Euler-product input (σ ≤ 0) is class (a). |
| S2 argument, Littlewood, monotonicity | `s2-argument-monotonicity.md`, `s2_jensen_check.py` | S, S₁ = O(log qT) are structural and blind. Littlewood/Jensen gives Σ(β − ½) ≪ T, which is class (c). Positivity of Re Λ′/Λ off the line is (a)/(b) unconditionally. The full statements (Lagarias, Sondow–Dumitrescu, exact Littlewood) are [REFORMULATION ≡ GRH]. |
| S3 zeros of L′, L^(k), Ξ′ | `s3-derivative-zeros.md` | Counts and means are (c) or weaker. Transfers are reformulations. The results on high derivatives hold for every real entire function of order 1 with zeros in a strip, so they are blind to DH, O8c and O-FE. The Landau–Siegel link (Conrey–Iwaniec, Zhang, Farmer–Ki) concerns real zeros with 1 − β ≪ 1/log q in a family: (b), and empty for the fixed χ₋₄. |
| S4 planted controls (numerics) | `s4-controls-numerics.md`, `s4_check.py`, `tests/test_step5_speiser.py` | On χ₋₄, O8c and O-FE (exact FE to < 10⁻²⁰), the sensitive criteria (Speiser box count, Re Λ′/Λ sign, monotonicity of \|Λ\|) detect the planted zero only by locating it, so they are reformulations. S(T) is exactly blind: S_P = S for T beyond the planted height. |

## Joint conclusion

Each Speiser-type or argument-type statement is one of the following:
- a reformulation of GRH, because it sees individual zeros only through the zeros themselves;
- a count or mean that inherits zero density (class (c));
- a positivity statement in the classical region or near Re s = 1 ((a)/(b));
- an entire-function fact that holds for every control, so it is blind.

Nothing constrains complex zeros β + iγ of L(s, χ₋₄) with β ∈ (½, 1 − δ] more strongly than zero density. This family is closed, and the scout is stopped as instructed.

Numerics (uncertified): Speiser holds for χ₋₄ up to t = 60 (0 zeros of L′ in 0 < σ < ½). DH violates it exactly at its first off-line pair, ρ ≈ 0.808517 + 85.699348i, with an f′ zero at ≈ 0.405372 + 85.705136i. O-FE (p = 3, β₀ = 0.75) gives 10 planted zeros and 10 zeros of G′ to t = 60, one for one. See the strand files and the logs `/workspace/claude-loop/logs/speiser-*.log`.

## Independent review

The review (2027-01-02) returned **PASS with 8 required fixes**; all are applied.
- No step assumes GRH, `PickHypF` or a conjecture without a label.
- The DH values (the zero 0.808517+85.699348i, and the f′ zeros 0.405372+85.705136i and 1.241692+87.428004i) and the O8c FE residuals were recomputed independently.
- The fixes:
  - the s1 numerics were rerun to completion and logged;
  - the O8c F′ zero was placed at 0.392755+29.925964i, between the reflected zero and the line;
  - the FE residuals in s1 were corrected;
  - the C4/C5 control entries were changed to "holds / open; does not separate";
  - the labels on the Levinson–Montgomery mean were made consistent;
  - the DH weighted sum is now stated as ≫ T (with the upper bound ≪ T log log T);
  - the Conrey–Iwaniec journal (Acta Arith.) and the Matiyasevich–Saidak–Zvengrowski reference were corrected.
- Nits were applied as well.
- The reviewer checked further candidates: a-point results of Levinson type, Bohr–Landau, Rodgers–Tao Λ ≥ 0, positive proportion for DH, and density near 1. All of them fall in the same closed classes.

Tests: `tests/test_step5_speiser.py`, 9 passed (log `/workspace/claude-loop/logs/speiser-pytest-2.log`).
