# Majorana tower cutoff law: done criteria (written before building the checks)

## The question

`grh_iff_tower` (Lean) says GRH ⇔ S_n(α) = Σ_{m<n}|c_m(α)|² ≤ C(α) for every α ∈ (3/4, 1) and every level n, with
c_m the coefficients of f_χ = M_χ − e^{−x}/L(1, χ) in Majorana's basis
ψ_m(t) = N_m t^{2α−1} e^{−t} L_m^{(2α−1)}(2t) of L²(t^{1−2α} dt). Under GRH, `tower_hasSum_counterterm` gives S_n → C(α).
`tower_blowup` (Lean, `TowerBlowup.lean`) gives (α − 3/4) C(α) → B_χ = (1/8) Σ_ρ |Γ((1−ρ)/2)/L′(ρ)|². Neither says how fast S_n
reaches C(α) at a fixed α, that is, what the cutoff at level n leaves out.

## The law

Put h = α − 3/4. Under GRH, with simple zeros and Σ_ρ |Γ((1−ρ)/2)/L′(ρ)| < ∞, for large x, f_χ(x) = Σ_ρ c_ρ x^{−(1−ρ)/2} + O(x^{−3/8}), with |c_ρ| = |Γ/L′|/2
(`zeroExpansion_of_GRH`). So |f_χ|² has mean 2B_χ x^{−1/2} (Parseval for almost periodic functions). The basis function
ψ_m lives on t ≲ 2m, the turning point of L_m(2t)e^{−t}. So the levels m ≥ n carry the part of the norm beyond t ≈ 2n:

    C(α) − S_n(α) ≈ ∫_{2n}^∞ 2B_χ t^{−1/2} t^{1−2α} dt = (B_χ/h) (2n)^{−2h}.            (*)

This is the cutoff counterterm with an explicit constant. At fixed n, as h ↓ 0, the tail is ~ B_χ/h, which is
`tower_blowup` (S_n stays bounded); at fixed α it predicts the zero-driven rate n^{−2h}. At fixed α it is not a limit
in n: the off-diagonal zero pairs add X^{−2h+iδ}/(2h − iδ), of the same order as B/h, so r_n oscillates around 0
with an amplitude that grows with h. The rate n^{−2(1−α)} of `majorana-reg` came from M_χ(0) ≠ 0, which f_χ
removes. The residual r_n = (S_n + (B/h)(2n)^{−2h} − C)/((B/h)(2n)^{−2h}) measures how far (*) holds.

An off-line zero β > 2α − 1 makes S_n − C grow like n^{β+1−2α}, so the corrected excess
D̂_n = S_n + (B/h)(2n)^{−2h} − C turns positive earlier than the raw excess S_n − C. That correction uses B_χ from the
zeros on the line. A B-free alternative is Richardson extrapolation with the known rate 2h,
Ê_n = S_n + (S_n − S_{n/2}) 2^{−2h}/(1 − 2^{−2h}).

## Models

χ4 with its first zero pair replaced by β ± iγ₁, 1 − β ± iγ₁, as in `majorana-ct` (`majorana_reg.model_terms`). The
counterterm of a model is computed by `majorana_counterterm.counterterm(chi, α, terms)`. B_χ in the correction is that
of the true L (zeros with |γ| < 40).

Numerical evidence, not proof. A check is CONSISTENT only if every item holds.

| # | Check | Done when |
|---|-------|-----------|
| 1 | `tower-coeffs` | f_χ coefficients for χ4 and χ3_1 at α = 0.8: partial sums S_n at FFT sizes 2^16 and 2^17 agree to 1e-9 relative for n = 8 … 16384 |
| 2 | `cutoff-law` | χ4 and χ3_1 at α ∈ {0.76, 0.8, 0.85, 0.9, 0.95}, n = 8, 16, … , 16384: χ4 has \|r_n\| ≤ 0.1 for 512 ≤ n ≤ 16384 and mean r_n over those n within 0.05 of 0; χ3_1 has \|r_n\| ≤ 0.1 at n ∈ {8192, 16384}; for both, the scale κ fitted from the mean of h(C − S_n)n^{2h}/B over the asymptotic window is within 10% of 2, at every α |
| 3 | `corrected-detect` | models (β, α) ∈ {(0.8, 0.8), (0.8, 0.85), (0.7, 0.8), (0.6, 0.76)}: the first n with D̂_n > 0.25·(B/h)(2n)^{−2h} is at most a quarter of the first n with S_n − C > 0 (raw crossing, reported); (0.8, 0.95), no crossed zero: D̂_n < 0 at every n; true χ4 and χ3_1: r_n ≤ 0.25 at every n (no false alarm) |
| 4 | `richardson-free` | B-free Richardson on the same data: report the largest Ê_n − C over the true L for n ≥ 512 (the false-alarm level), and for each model the first n where Ê_n − C exceeds that level, compared to the raw crossing. CONSISTENT when the table prints; the finding is whatever it shows |
| 5 | `counterterm-blowup` | χ4 and χ3_1: h·C(3/4 + h) at h = 10h₀, h₀, 0.1h₀, 0.01h₀ (h₀ = B/C(0.8)), Mellin side with breakpoints at y = −γ/2: error ratios per decade in [5, 20] and the quadratic Richardson limit within 1e-6 relative of B_χ (the numerical form of `counterterm_blowup`) |
| 6 | `verdict` | prints the table: raw cutoff, corrected cutoff (*), Richardson, what is proved in Lean (`grh_iff_tower`, `tower_hasSum_counterterm`, `tower_blowup`, `tower_partial_blowup`) and what is numerical ((*), the scale 2n, the detection levels) |

Iterate: run → any NOT CONSISTENT → fix numerics or the test (log why) → rerun until 6/6 in one pass.

## Amendments

1. A scouting run (χ4 and χ3_1, the models above, FFT 2^17, n ≤ 16384) preceded these criteria and fixed the grid and
   the thresholds. It found \|r_n\| ≤ 0.08 for χ4 from n = 512, χ3_1 entering the asymptotic regime only from n ≈ 4096
   (its small B_χ = 1.9e-6 makes the pre-asymptotic part dominate longer), and B-free Richardson residuals up to 1.7
   times the tail for the true χ4 at n ≈ 256–512.
2. After full pass 1: check 4 took its false-alarm level over χ4 and χ3_1 together, in absolute terms. χ3_1 has a
   4× larger C(α) and is still pre-asymptotic at n = 512, so its Richardson error (7e-3) set a level no χ4 model can
   reach. The models are χ4, so the level is now taken over the true χ4 only. Check 4 is report-only, so this changes
   no verdict, only the comparison it prints.
3. After full pass 2: even over χ4 alone, one absolute level for all α is set by α = 0.76. There the factor
   2^{−2h}/(1 − 2^{−2h}) is 71 and amplifies the pre-asymptotic part. Each model is now compared with the true χ4 at
   its own α. Report-only, as in amendment 2.
4. Two checks added after pass 3, before they were built. They separate where the law lives. A Lean proof can split
   the law into an x-side law, uniform in the cutoff X as α ↓ 3/4 (`xcutoff_law`), and a comparison of the Laguerre
   tail with the x-tail at the turning point. At a fixed α no limit in n exists, because the off-diagonal zero pairs
   oscillate; that is why the residuals of check 2 are bounded but do not converge to 0.

| # | Check | Done when |
|---|-------|-----------|
| 7 | `xside-law` | χ4 at the five α, N_X = ∫_0^X \|f_χ\|² x^{1−2α} dx from the Möbius sum (no zeros), X = 2n for n = 512 … 16384: the residual r^x = (N_X + (B/h)X^{−2h} − C)/((B/h)X^{−2h}) has \|r^x\| ≤ 0.1, and the x-side scale κ_x fitted as in check 2 (from the mean of h X^{2h}(C − N_X)/B = κ_x^{−2h}) is within 0.1 of 1 at every α |
| 8 | `tail-comparison` | the same data: ρ_n = (C − S_n)/(C − N_{2n}) is within 0.1 of 1 for 512 ≤ n ≤ 16384 at every α, and the leak N_{2n} − S_n is reported relative to the tail |
5. After an outside review of pass 3: (a) the scale κ enters the tail only through κ^{−2h}, so at α = 0.76 a 10% error
   in κ moves the tail by 0.2%. The \|r_n\| bound of check 2 is the real test, and the report now also prints
   (κ/2)^{−2h} − 1. (b) The Richardson levels of check 4 were set after full runs (amendments 2, 3) and are marked
   post hoc in the verdict. (c) The B used by check 3 comes from the zeros on the line. For an L with an off-line
   zero, h·C(3/4 + h) has no limit, because C(α) diverges already at α = (1+β)/2 > 3/4. So B cannot be read off C
   without assuming the low zeros; check 3 stays a conditional test.
