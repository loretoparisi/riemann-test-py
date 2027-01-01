# Step 5 / Gram cutoff: Pick = Gram, the residue gap, and symmetric node pairs

Status: theory note (paper level, not formalised). Date: 2027-01-01.
Lean sources: `Counterterm.lean` (`counterterm`, `H_eq`), `GRHToNorm.lean` (`phi`, `H`, `fM`),
`CountertermPickF.lean` (`PickHypF`), `CountertermPickZeroFree.lean`
(`normF_eq_counterterm_of_zeroFree`, `counterterm_pick_psd_of_zeroFree'`), `ZeroCount.lean`
(`exists_good_height`, `exists_factor_zeros`, `norm_inv_le_of_zeroFree`).

## 0. Notation

* `H_χ(s) = Γ(s+1)·dslope φ 0 s = Γ(s)(1/L(1−2s,χ) − C_χ)`, `C_χ = 1/L(1,χ)`; removable at `s=0`.
  Write `K_χ(s) = Γ(s)/L(1−2s,χ)`, so `H_χ = K_χ − C_χ Γ`.
* `w = 1 − 2s`. Node `a` ↦ s-line `c = 1 − a` ↦ w-line `Re w = 2a − 1`.
  `a ∈ (3/4,1)` ⇔ `c ∈ (0,1/4)` ⇔ `Re w ∈ (1/2,1)`.
* Zero `ρ = β + iγ` of `L(·,χ)` (multiplicity `m_ρ`) gives a pole of `H_χ` at
  `s_ρ = (1−ρ)/2`, `Re s_ρ = (1−β)/2`. Trivial zeros give poles at `Re s ≥ 1/2`; `Γ` poles are at
  `s ≤ −1`; neither meets `0 < Re s < 1/2`.
* `H^*(s) := conj H_χ(conj s) = H_{χ̄}(s)` (Γ is real, `conj L(conj w,χ) = L(w,χ̄)`,
  `conj C_χ = C_{χ̄}`). Poles of `H^*` are at `conj s_ρ = s_{conj ρ}` (zeros of `L(·,χ̄)`).
* Nodes `a_j`, `c_j = 1 − a_j`, `σ = c_j + c_k`, midpoint line `m = σ/2 = 1 − (a_j+a_k)/2`.
* `P_jk = counterterm χ ((a_j+a_k)/2) = (1/2π)∫|H(m+iy)|² dy`,
  `G_jk = (1/2π)∫ H(c_j+iy) conj H(c_k+iy) dy` (Hermitian, PSD: `Σ ξ̄_j ξ_k G_jk = (1/2π)∫|Σ ξ_k H(c_k+iy)|² ≥ 0`).

## 1. What the Pick entry is, and P = G

**The kernel.** For `s = c_j + iy`: `conj H(c_k + iy) = H^*(c_k − iy) = H^*(σ − s)`. Put

    F_jk(s) := H_χ(s) · H^*(σ − s)     (depends on (j,k) only through σ; F_jk = F_kj).

Then, as contour integrals `(1/2πi)∫_{(c)} … ds` upward,

    G_jk = (1/2πi) ∫_{(c_j)} F ds,   G_kj = conj G_jk = (1/2πi) ∫_{(c_k)} F ds,
    P_jk = (1/2πi) ∫_{(m)}  F ds,   because F(m+iy) = H(m+iy)·conj H(m+iy) = |H(m+iy)|².

So **the Pick entry is exactly `|H|²` on the midpoint line, also for complex χ**; the
`H·H^*` product is the holomorphic continuation of `|H|²` off the midpoint line, not a
different entry. For real χ, `H^* = H`, `F = H(s)H(σ−s)`, and `G_jk ∈ ℝ` (substitute `y ↦ −y`).

**Reflection symmetry.** `F(σ − conj s) = conj F(s)` (direct check). Hence `F` is real on the
line `m`, poles of `F` come in mirror pairs `p ↔ σ − conj p` across `Re s = m`, and
`Res_{σ−conj p} F = − conj Res_p F`.

**Theorem 1 (P = G on a pole-free window).** Let `c_min = min c_j`, `c_max = max c_j`. Assume
(Z) `L(w,χ) ≠ 0` for `2a_min − 1 ≤ Re w ≤ 2a_max − 1` (all heights), and
(D) `|H(s)| ≤ E (1 + Im² s)^{-1}` on `c_min ≤ Re s ≤ c_max`.
Then `P_jk = G_jk` for all `j,k`, `G` is real symmetric, and `Σ ξ_j ξ_k P_jk ≥ 0` for real `ξ`.

Proof. `F` is holomorphic on the closed strip between `c_j` and `m` (the reflected poles
`σ − conj s_ρ` lie in the strip iff `s_ρ` does, and (Z) excludes both). By (D),
`|F(x+iT)| ≤ E²(1+T²)^{-2}`, so the horizontal sides of the rectangle `[c_j, m] × [−T, T]`
vanish and Cauchy gives `∫_{(m)} F = ∫_{(c_j)} F`. `P_jk ∈ ℝ` then forces `G_jk ∈ ℝ`. ∎

**(D) from a margin.** If (Z) holds on the larger open strip `(2a_min−1−δ, 2a_max−1+δ)`, every
`w` of the closed strip is at distance ≥ δ from all zeros. Factoring the `O(log T)` zeros of a
unit disc (`exists_factor_zeros`) and applying `norm_inv_le_of_zeroFree` to the quotient (the
`exists_good_height` mechanism, now with separation δ given for free) yields
`|1/L(w)| ≤ exp(A(δ) log² (|Im w|+2))`, which `|Γ(s)| ≍ |y|^{c−1/2} e^{−π|y|/2}` absorbs: (D).

**Relation to `normF_eq_counterterm_of_zeroFree`.** That theorem assumes a *half-plane*
`Re w > θ` and proves both `P_jk` and `G_jk` equal `∫_0^∞ |f_χ|² x^{c_j+c_k−1} dx` (Mellin–
Plancherel; PSD is then a pointwise square). Theorem 1 needs only a *strip*; zeros with
`Re w > 2a_max − 1` are allowed. In that case `P_jk = G_jk = ∫_0^∞ |f_W|² x^{σ−1} dx`, where
`f_W(x) = (1/2πi)∫_{(c)} H(s) x^{−s} ds` (any `c` in the strip) is **not** `f_χ`: it is
`f_χ` minus the residues `Res_{s_ρ}(H(s)x^{−s})` of all zeros with `Re w > 2a_max − 1`
(conditionally convergent over good heights). The half-plane case is the special case
`f_W = f_χ`.

## 2. The residue formula for P − G

**Theorem 2.** Let `c_j < c_k` (i.e. `a_j > a_k`), no zero of `L(·,χ)` on the three w-lines
`2a_j−1, 2a_k−1, a_j+a_k−1`, and `H ∈ L²` on the three s-lines (= `countertermE` finite at
`a_j, a_k, (a_j+a_k)/2`: the `PickHypF` guard). Then, with `T_n → ∞` good heights
(`exists_good_height`: `|1/L| ≤ exp(goodExp)` on `Im w = ±T_n`, `Re w ∈ [1/4,3]`; note that
`F(x+iT) = H(x+iT)·conj H(σ−x+iT)` uses `H_χ` at the **same** height, so one good height for
χ suffices),

    P_jk − G_jk = S_jk := lim_n Σ_{p : c_j < Re p < m, |Im p| < T_n} Res_p F,
    P_jk − Re G_jk = Re S_jk,     P_jk − G_kj = conj S_jk = −Σ_{m < Re p < c_k} Res_p F.

(Rectangle `[c_j, m] × [−T_n, T_n]`, counterclockwise; horizontal sides `→ 0` because
`|Γ(s)Γ(σ−s)| ≍ T^{σ−1} e^{−πT}` beats `exp(2·goodExp) = exp(O(log² T))`.)

**Poles in `c_j < Re s < m` (w-coordinates).**
* (A) `p = s_ρ` (pole of `H`) iff `β ∈ (a_j+a_k−1, 2a_j−1)`: zeros between the midpoint w-line
  and the outer line `2a_j − 1`.
* (B) `p = σ − conj s_ρ` (pole of `H^*(σ−s)`) iff `β ∈ (2a_k−1, a_j+a_k−1)`: zeros between the
  inner line and the midpoint line, reflected across `Re s = m`.
Equivalently: every zero with `β` strictly between the outer lines `2a_k−1` and `2a_j−1`
contributes once; its contribution is attached to the half (c_j side) in which either it or its
mirror lies. Poles exactly on `Re s = m` make `P_jk = +∞` (a double-order non-integrable
singularity of `|H|²`).

**Simple zero, explicit residue.** Let `R_ρ = Res_{s_ρ} H = −Γ(s_ρ)/(2 L'(ρ,χ))`
(`L(1−2s) ≈ −2L'(ρ)(s − s_ρ)`). Define the **mirror point** of ρ across the midpoint w-line
`Re w = 1 − σ`:

    ρ^♯ := 2(1−σ) − conj ρ = (2(1−σ) − β) + iγ       (same height γ).

Since `1 − 2(σ − conj s_ρ) = ρ^♯` and `conj Γ(σ − conj s_ρ) = Γ(σ − s_ρ)`:

    (A)  Res_{s_ρ} F      =  R_ρ · H^*(σ − s_ρ)
                          = −Γ(s_ρ) Γ(σ − s_ρ) / (2 L'(ρ,χ)) · ( conj(1/L(ρ^♯,χ)) − conj C_χ ),
    (B)  Res_{σ−conj s_ρ} F = −conj(R_ρ) · H(σ − conj s_ρ) = −conj( Res_{s_ρ} F ).

So `S_jk = Σ_{(A)} Res_{s_ρ}F − Σ_{(B)} conj Res_{s_ρ}F`, and the real part entering the Pick
form is `Re S_jk = Σ_{(A)} Re Res_{s_ρ}F − Σ_{(B)} Re Res_{s_ρ}F` with the single expression
`Res_{s_ρ}F` above for every zero between the outer lines.

**Multiplicity.** If `s_ρ` is a pole of order `m_ρ` of `H` with principal part
`Σ_{i=1}^{m_ρ} b_i (s−s_ρ)^{−i}`, and `ρ^♯` is not a zero (generic), then
`Res_{s_ρ} F = Σ_{i=1}^{m_ρ} b_i · (−1)^{i−1} (H^*)^{(i−1)}(σ − s_ρ)/(i−1)!`. If `ρ^♯` is also a
zero (e.g. the symmetric case of §3), `s_ρ` is a pole of order `m_ρ + m_{ρ^♯}` of `F` and the
residue is the corresponding Laurent coefficient of the product.

**Sign structure.** None is forced. `Res_{s_ρ}F` has modulus
`≍ γ^{σ−1} e^{−πγ/2} / (|L'(ρ)| |L(ρ^♯)|)` and phase
`arg Γ(s_ρ)Γ(σ−s_ρ) − arg L'(ρ) − arg L(ρ^♯) ≈ (σ − (1−β)) log(γ/2) − arg L'(ρ) − arg L(ρ^♯)`.
One regime *is* signed: when ρ approaches the midpoint w-line (`β → 1−σ`),
`L(ρ^♯) ≈ L'(ρ)(ρ^♯ − ρ) = 2(1−σ−β) L'(ρ)`, the phases of `L'` cancel, and
`Res_{s_ρ}F ≈ Γ(s_ρ)Γ(σ−s_ρ) / (4|L'(ρ)|² (β − (1−σ)))` with `Γ(s_ρ)Γ(σ−s_ρ) → |Γ(m−iγ/2)|² > 0`.
In case (A) (`β > 1−σ`) this is `→ +∞`; in case (B) (`β < 1−σ`) it is `→ −∞`, and the `−conj`
of (B) turns it into `+∞` again: `Re S_jk → +∞` from both sides.
This is exactly the blow-up `countertermE_blowup` that `grh_of_pickHypF_finAE` exploits:
Pick fails only when the residue beats the Cauchy–Schwarz slack,

    2×2 Pick fails ⇔ P_jk > sqrt(P_jj P_kk) ⇔ Re G_jk + Re S_jk > sqrt(G_jj G_kk)
    (diagonal: P_jj = G_jj always, same line; |G_jk| ≤ sqrt(G_jj G_kk) always).

**Numerical check (toy planted zero).** Replace `L(w,χ)` by `w − ρ` (so `L' = 1`, a single
simple "zero", genuinely complex: `H^* ≠ H`):
`H(s) = Γ(s)(1/(1−2s−ρ) − 1/(1−ρ))`, `ρ = 0.86 + 3.7i`, `Re s_ρ = 0.07`. mpmath quadrature
(`dps = 30`, breakpoints at `Im s_ρ`) vs the residue formula:

| c_j, c_k | pole case | P − G (quadrature) | S (residue formula) |
|---|---|---|---|
| 0.03, 0.20 | (A) | 0.0325296010627 + 0.00365375430i | 0.0325296010627 + 0.00365375430i |
| 0.20, 0.03 | (B) | 0.0325296010627 − 0.00365375430i | same, conj |
| 0.05, 0.10 | (A) | 0.279441385117 + 0.00352840976i | 0.279441385117 + 0.00352840976i |
| 0.12, 0.20 | none | ~1e−35 | 0 |
| 0.02, 0.05 | none | ~2e−18 | 0 |

For this toy `L(ρ^♯) = 2(1−σ−β)` is real, so `Re S > 0` for `γ ∈ {0.5,…,9}`; the phase
`(σ−1+β) log(γ/2)` only rotates it past `π/2` for `γ ≳ 10^3`, and for a true `L` the extra phases
`arg L'(ρ) + arg L(ρ^♯)` are uncontrolled. Script (run with the project venv or any mpmath):

```python
import mpmath as mp; mp.mp.dps = 30
rho = mp.mpc(0.86, 3.7); sr = (1-rho)/2; R = -mp.gamma(sr)/2
H  = lambda s: mp.gamma(s)*(1/(1-2*s-rho) - 1/(1-rho))
Hs = lambda s: mp.conj(H(mp.conj(s)))
BP = [-mp.inf,-20,sr.imag-.5,sr.imag-.05,sr.imag,sr.imag+.05,sr.imag+.5,0,20,mp.inf]
P = lambda m: mp.quad(lambda y: abs(H(m+1j*y))**2, BP)/(2*mp.pi)
G = lambda a,b: mp.quad(lambda y: H(a+1j*y)*mp.conj(H(b+1j*y)), BP)/(2*mp.pi)
cj, ck = 0.03, 0.2; m = (cj+ck)/2; sig = cj+ck
print(P(m)-G(cj,ck), R*Hs(sig-sr))          # case (A): agree to 12 digits
```

## 3. Functional-equation mirror and symmetric node pairs

**The FE in s.** For primitive χ mod q, parity κ, root number ε (`|ε| = 1`):
the zero map `ρ ↦ 1 − conj ρ` (reflection across `Re w = 1/2`) becomes, with `w = 1 − 2s`,

    s ↦ s' = 1/2 − conj s       (reflection across Re s = 1/4),
    line c ↦ 1/2 − c,   node a ↦ 3/2 − a,   w-line u ↦ 1 − u.

So `a ∈ (3/4,1)` (w-lines `(1/2,1)`) mirrors to `a' ∈ (1/2,3/4)` (w-lines `(0,1/2)`, s-lines
`(1/4,1/2)`). The FE of `K = Γ(s)/L(1−2s)` is (checked numerically to 1e−20 for the even
quadratic character mod 5 and for χ_{−4}):

    κ = 0:  K_χ(s) = ε̄ (q/π)^{1/2−2s}            K_χ̄(1/2 − s),
    κ = 1:  K_χ(s) = ε̄ (q/π)^{1/2−2s} cot(πs)   K_χ̄(1/2 − s).

Consequences. (i) Even χ: `|K(c+iy)| = (q/π)^{1/2−2c}|K(1/2−c+iy)|` exactly, hence
`C_K(α) = (q/π)^{4α−3} C_K(3/2−α)` for `C_K(α) = (1/2π)∫|K(1−α+iy)|²`; a log-linear factor, so
the Pick form of `C_K` on nodes `a_j` equals the Pick form on mirror nodes `3/2 − a_j` with
weights `η_j = ξ_j (q/π)^{2a_j − 3/2}` (a congruence; PSD is equivalent on the two windows, with
no sign gained). (ii) Odd χ: the factor `|cot(π(c+iy))|` is not constant (→ 1 as `|y|→∞`), so
even this congruence is only asymptotic. (iii) For the actual counterterm `H = K − C_χ Γ` the
inhomogeneous `−C_χ Γ` breaks the symmetry in both cases; no exact FE for `𝓒` itself.

**Meaning of the mirror window.** For `a ∈ (1/2,3/4)` the number `counterterm χ a` is still a
line integral, but it is never the `f_χ`-norm: the s-line lies right of every critical-line pole
`Re s_ρ = 1/4`, and `∫_0^∞|f_χ|² x^{1−2a} = ∞` there unconditionally (critical zeros exist).
Under GRH, the mirror strip `0 < Re w < 1/2` is zero-free, so Theorem 1 applies there too and
the mirror-window Pick matrix is the Gram matrix of `f_+ = f_χ − Σ_ρ Res_{s_ρ}(H x^{−s})` (all
zeros subtracted). The two windows are separated by the line `Re s = 1/4` carrying infinitely
many poles; no Pick or Gram statement crosses it.

**Symmetric pairs `(a, 3/2 − a)`.** Then `c_j + c_k = σ = 1/2`, midpoint `m = 1/4`
(`Re w = 1/2`, node 3/4):
* `P_jk = 𝓒(3/4) = +∞` unconditionally: `L(·,χ)` has zeros on `Re w = 1/2` (Hardy's theorem
  for Dirichlet L; numerically e.g. `1/2 + 6.0209…i` for χ_{−4}) and a simple zero already
  makes `|H(1/4+iy)|² ≍ |y−y_0|^{−2}` non-integrable. (In Lean, `counterterm χ (3/4)` is a junk
  value; `PickHypF` nodes are in `(3/4,1)` and never reach it.)
* With `σ = 1/2`, `ρ^♯ = 1 − conj ρ` *is the FE partner*, a zero. So the pole sets of `H(s)`
  and `H^*(1/2 − s)` coincide: every off-line zero gives a pole of `F` of order
  `m_ρ + m_{1−conj ρ}` (double for simple zeros), and in the even case
  `F(s) ≈ K(s)K^*(1/2−s) = ε̄ (q/π)^{1/2−2s} K_χ̄(1/2−s)²` (up to `C_χ Γ` terms): a phase times
  a square, but its double-pole residues involve `L''`-type Laurent data, with no forced sign.
* `G_jk` is finite (Cauchy–Schwarz) but `P_jk − G_jk = +∞`: the critical-line poles sit on the
  Pick contour itself. **No cancellation, no sign: symmetric pairs are degenerate.**

## 4. Verdict

* **Not a positivity source.** `G` is PSD by construction; `P − G = S` is the residue sum over
  zeros between the outer w-lines. Pick PSD ⇔ `ξᵀ(Re S)ξ ≥ −ξᵀGξ` for all ξ, a statement about
  zero locations and `L'(ρ)`, `L(ρ^♯)`. Globally (all nodes in `(3/4,1)`) this is
  `grh_iff_pickHypF_finAE` again: the residue picture is a reformulation, equivalent to GRH.
* **Detection power is exponentially weak.** `|Res| ≍ γ^{σ−1}e^{−πγ/2}/(|L'(ρ)||L(ρ^♯)|)`: an
  off-line zero at height γ moves the Pick form by `e^{−πγ/2}` unless a node midpoint lies within
  `≈ e^{−πγ/2}` (in w) of it. Truncated/numerical Pick tests cannot see high off-line zeros; and
  the tail `Σ_{γ>T_0}` cannot be bounded unconditionally (no lower bound for `|L'(ρ)|`,
  `|L(ρ^♯)|`).
* **FE symmetry**: exact congruence between windows `(3/4,1)` and `(1/2,3/4)` for `K` and even χ
  only; gives nothing new; symmetric pairs have an infinite entry.

**Small genuinely new Lean-provable statements.**
1. `pick_eq_gram_of_strip` (Theorem 1, with (D) as a hypothesis): under `∀ w, u₁ ≤ Re w ≤ u₂ →
   L(w,χ) ≠ 0` and the strip decay bound, `counterterm χ ((a+b)/2) = (1/2π)∫ H(1−a+iy)·conj
   H(1−b+iy) dy` for `a, b ∈ [(1+u₁)/2, (1+u₂)/2]`, and the Pick form is `≥ 0`. Ingredients
   exist: rectangle Cauchy (`RectResidue.lean`), `integrable_vertical`, decay as in
   `norm_H_le_of_zeroFree`. This strictly generalises `counterterm_pick_psd_of_zeroFree'`
   (half-plane → strip; zeros to the right allowed). Cost: low with (D) assumed; medium to derive
   (D) from a δ-margin via `exists_factor_zeros` + `norm_inv_le_of_zeroFree`.
2. Local converse (with the blow-up + Steinhaus argument of `grh_of_pickHypF_finAE`, unchanged):
   a guarded Pick inequality on a node window `W ⊂ (3/4,1)` plus FinAE on `W` implies `L` has no
   zero with `Re w ∈ 2W − 1`. Together with 1: **local Pick on W ⇔ zero-free w-strip 2W−1**
   (mod FinAE, margin). Still a reformulation, localised.
3. Unconditional caveat: no full-height strip in `(1/2,1)` is known zero-free, so 1 is never
   applicable unconditionally; only finite-height versions (as in `Chi4PickTruncAllHeights`,
   good heights + verified zeros) are unconditional, and their tails are the GRH-hard part.
