import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Order
import RiemannLab.ContourShift

/-!
# Zeros of finite multiplicity: the principal part of `x^{-s} H(s)`

Let `ρ` be a zero of `L(s, χ)` of multiplicity `k = mult χ ρ` (the analytic order), `χ ≠ 1`.
Near `ρ`, `L(w) = (w - ρ)^k Lfac(w)` with `Lfac` analytic and `Lfac(ρ) ≠ 0`. Hence, near
`p = (1 - ρ)/2`, `L(1 - 2s) = (s - p)^k (-2)^k Lfac(1 - 2s)` and

  `x^{-s} H(s) = (s - p)^{-k} φ(s) + (regular)`,  `φ(s) = x^{-s} ψ(s)`,  `ψ = Γ / ((-2)^k Lfac(1-2·))`.

Taylor's theorem for `φ` at `p` (`AnalyticAt.exists_eq_sum_add_pow_mul`) gives the principal part
`Σ_{j<k} (s - p)^{-(j+1)} φ^{(k-1-j)}(p)/(k-1-j)!` (`principalPart_Fx`). By Leibniz's rule and
`d^i/ds^i x^{-s} = (-log x)^i x^{-s}`, the residue (`j = 0`) is `-zeroTerm χ ρ x`, where

  `zeroTerm χ ρ x = (Σ_{j<k} zeroCoef χ ρ j (log x)^j) x^{-(1-ρ)/2}`,
  `zeroCoef χ ρ j = -((-1)^j/j!) ψ^{(k-1-j)}(p)/(k-1-j)!`

(`ppCoef_zero`). For a simple zero, `zeroTerm` is the old `resCoef χ ρ x^{-(1-ρ)/2}`.
-/

open Complex Filter Topology DirichletCharacter Set
open scoped Nat

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-! ### Multiplicity and the factor `Lfac` -/

lemma analyticAt_LFunction (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (w : ℂ) :
    AnalyticAt ℂ (LFunction χ) w :=
  (differentiable_LFunction hχ).analyticAt w

lemma analyticOrderAt_LFunction_ne_top (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (w : ℂ) :
    analyticOrderAt (LFunction χ) w ≠ ⊤ := by
  have h2 : analyticOrderAt (LFunction χ) 2 ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr
      (.inr (LFunction_ne_zero_of_one_le_re χ (s := 2) (.inl hχ) (by norm_num)))]
    exact ENat.zero_ne_top
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U := univ)
    (fun w _ => analyticAt_LFunction χ hχ w) isPreconnected_univ (mem_univ 2) (mem_univ w) h2

/-- The multiplicity of `ρ` as a zero of `L(s, χ)` (`0` if `L(ρ, χ) ≠ 0`). -/
def mult (χ : DirichletCharacter ℂ N) (ρ : ℂ) : ℕ := analyticOrderNatAt (LFunction χ) ρ

lemma exists_Lfac (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (ρ : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
      ∀ᶠ w in 𝓝 ρ, LFunction χ w = (w - ρ) ^ mult χ ρ * g w := by
  obtain ⟨g, hg, hg0, hfg⟩ := (analyticAt_LFunction χ hχ ρ).analyticOrderAt_ne_top.mp
    (analyticOrderAt_LFunction_ne_top χ hχ ρ)
  exact ⟨g, hg, hg0, hfg.mono fun w hw => by simpa [mult, smul_eq_mul] using hw⟩

/-- `L(w, χ) = (w - ρ)^{mult χ ρ} Lfac χ ρ w` near `ρ`, with `Lfac χ ρ` analytic and nonzero at `ρ`
(`Lfac_spec`). -/
def Lfac (χ : DirichletCharacter ℂ N) (ρ : ℂ) : ℂ → ℂ :=
  Classical.epsilon fun g : ℂ → ℂ => AnalyticAt ℂ g ρ ∧ g ρ ≠ 0 ∧
    ∀ᶠ w in 𝓝 ρ, LFunction χ w = (w - ρ) ^ mult χ ρ * g w

lemma Lfac_spec (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (ρ : ℂ) :
    AnalyticAt ℂ (Lfac χ ρ) ρ ∧ Lfac χ ρ ρ ≠ 0 ∧
      ∀ᶠ w in 𝓝 ρ, LFunction χ w = (w - ρ) ^ mult χ ρ * Lfac χ ρ w :=
  Classical.epsilon_spec (exists_Lfac χ hχ ρ)

lemma one_le_mult (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : LFunction χ ρ = 0) : 1 ≤ mult χ ρ := by
  rcases Nat.eq_zero_or_pos (mult χ ρ) with h | h
  · obtain ⟨-, h0, hev⟩ := Lfac_spec χ hχ ρ
    have := hev.self_of_nhds
    rw [h, pow_zero, one_mul, hρ] at this
    exact absurd this.symm h0
  · exact h

/-- Near `p = (1-ρ)/2`: `L(1 - 2s) = (s - p)^k ((-2)^k Lfac(1 - 2s))`. -/
lemma eventually_L_eq (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (ρ : ℂ) :
    ∀ᶠ s in 𝓝 ((1 - ρ) / 2), LFunction χ (1 - 2 * s) =
      (s - (1 - ρ) / 2) ^ mult χ ρ * ((-2) ^ mult χ ρ * Lfac χ ρ (1 - 2 * s)) := by
  have hc : Tendsto (fun s : ℂ => 1 - 2 * s) (𝓝 ((1 - ρ) / 2)) (𝓝 ρ) := by
    have : Continuous fun s : ℂ => 1 - 2 * s := by fun_prop
    convert this.tendsto ((1 - ρ) / 2) using 2
    ring
  filter_upwards [hc.eventually (Lfac_spec χ hχ ρ).2.2] with s hs
  rw [hs, ← mul_assoc, ← mul_pow]
  congr 2
  ring

lemma analyticAt_Lfac_comp (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (ρ : ℂ) :
    AnalyticAt ℂ (fun s => Lfac χ ρ (1 - 2 * s)) ((1 - ρ) / 2) := by
  have ha : AnalyticAt ℂ (Lfac χ ρ) (1 - 2 * ((1 - ρ) / 2)) := by
    rw [show (1 : ℂ) - 2 * ((1 - ρ) / 2) = ρ by ring]
    exact (Lfac_spec χ hχ ρ).1
  have hl : AnalyticAt ℂ (fun s : ℂ => 1 - 2 * s) ((1 - ρ) / 2) := by fun_prop
  exact AnalyticAt.comp (g := Lfac χ ρ) (f := fun s : ℂ => 1 - 2 * s) ha hl

lemma Lfac_comp_ne_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (ρ : ℂ) :
    Lfac χ ρ (1 - 2 * ((1 - ρ) / 2)) ≠ 0 := by
  rw [show (1 : ℂ) - 2 * ((1 - ρ) / 2) = ρ by ring]
  exact (Lfac_spec χ hχ ρ).2.1

/-! ### `ψ`, the coefficients and the zero term -/

/-- `ψ(s) = Γ(s) / ((-2)^k Lfac(1 - 2s))`, analytic at `(1-ρ)/2`; `Γ(s)/L(1-2s) = (s-p)^{-k} ψ(s)`. -/
def psiZ (χ : DirichletCharacter ℂ N) (ρ s : ℂ) : ℂ :=
  Gamma s / ((-2) ^ mult χ ρ * Lfac χ ρ (1 - 2 * s))

/-- `φ(s) = x^{-s} ψ(s)`. -/
def phiZ (χ : DirichletCharacter ℂ N) (ρ : ℂ) (x : ℝ) (s : ℂ) : ℂ := (x : ℂ) ^ (-s) * psiZ χ ρ s

/-- Coefficient of `(log x)^j` in the zero term of `ρ` (`j < mult χ ρ`). -/
def zeroCoef (χ : DirichletCharacter ℂ N) (ρ : ℂ) (j : ℕ) : ℂ :=
  -((-1) ^ j / (j ! : ℂ)) *
    (iteratedDeriv (mult χ ρ - 1 - j) (psiZ χ ρ) ((1 - ρ) / 2) / ((mult χ ρ - 1 - j) ! : ℂ))

/-- The contribution of the zero `ρ` to `M_χ(x)`: `x^{-(1-ρ)/2}` times a polynomial in `log x` of
degree `< mult χ ρ`. -/
def zeroTerm (χ : DirichletCharacter ℂ N) (ρ : ℂ) (x : ℝ) : ℂ :=
  (∑ j ∈ Finset.range (mult χ ρ), zeroCoef χ ρ j * (Real.log x : ℂ) ^ j) *
    (x : ℂ) ^ (-((1 - ρ) / 2))

/-- Coefficient of `(s - p)^{-(j+1)}` in the principal part of `x^{-s} H(s)` at `p = (1-ρ)/2`. -/
def ppCoef (χ : DirichletCharacter ℂ N) (ρ : ℂ) (x : ℝ) (j : ℕ) : ℂ :=
  iteratedDeriv (mult χ ρ - 1 - j) (phiZ χ ρ x) ((1 - ρ) / 2) / ((mult χ ρ - 1 - j) ! : ℂ)

lemma analyticAt_Gamma_of_re_pos {p : ℂ} (hp : 0 < p.re) : AnalyticAt ℂ Gamma p := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
  have hU : {s : ℂ | 0 < s.re} ∈ 𝓝 p :=
    (isOpen_lt continuous_const continuous_re).mem_nhds hp
  filter_upwards [hU] with s hs
  refine differentiableAt_Gamma s fun m h => ?_
  have := congrArg re h
  simp only [neg_re, natCast_re] at this
  have hs' : 0 < s.re := hs
  linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

lemma re_half_pos {ρ : ℂ} (hre : ρ.re < 1) : 0 < ((1 - ρ) / 2).re := by
  have : ((1 - ρ) / 2).re = (1 - ρ.re) / 2 := by simp
  rw [this]
  linarith

lemma analyticAt_psiZ (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ} (hre : ρ.re < 1) :
    AnalyticAt ℂ (psiZ χ ρ) ((1 - ρ) / 2) :=
  (analyticAt_Gamma_of_re_pos (re_half_pos hre)).div
    (analyticAt_const.mul (analyticAt_Lfac_comp χ hχ ρ))
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Lfac_comp_ne_zero χ hχ ρ))

lemma analyticAt_cpow_neg {x : ℝ} (hx : 0 < x) (p : ℂ) :
    AnalyticAt ℂ (fun s : ℂ => (x : ℂ) ^ (-s)) p := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  exact (differentiable_id.neg.const_cpow (Or.inl hx')).analyticAt p

lemma analyticAt_phiZ (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ} (hre : ρ.re < 1)
    {x : ℝ} (hx : 0 < x) : AnalyticAt ℂ (phiZ χ ρ x) ((1 - ρ) / 2) :=
  (analyticAt_cpow_neg hx _).mul (analyticAt_psiZ χ hχ hre)

/-! ### Taylor's theorem at `p` and the iterated derivatives of `x^{-s}` -/

/-- Taylor's theorem at `p` with remainder `(s - p)^n F(s)`, `F` continuous at `p`. -/
lemma exists_taylor {u : ℂ → ℂ} {p : ℂ} (hu : AnalyticAt ℂ u p) (n : ℕ) :
    ∃ F : ℂ → ℂ, ContinuousAt F p ∧ ∀ s, u s =
      (∑ i ∈ Finset.range n, (s - p) ^ i / (i ! : ℂ) * iteratedDeriv i u p) +
        (s - p) ^ n * F s := by
  have h0 : AnalyticAt ℂ (fun t => u (t + p)) 0 := by
    have hu' : AnalyticAt ℂ u (0 + p) := by rwa [zero_add]
    have hl : AnalyticAt ℂ (fun t : ℂ => t + p) 0 := by fun_prop
    exact AnalyticAt.comp (g := u) (f := fun t : ℂ => t + p) hu' hl
  obtain ⟨F, hF, hFeq⟩ := h0.exists_eq_sum_add_pow_mul n
  refine ⟨fun s => F (s - p), ?_, fun s => ?_⟩
  · have hc : ContinuousAt F (p - p) := by rw [sub_self]; exact hF.continuousAt
    exact ContinuousAt.comp (g := F) (f := fun s => s - p) (x := p) hc
      (continuousAt_id.sub continuousAt_const)
  · have h := hFeq (s - p)
    simp only [sub_add_cancel, smul_eq_mul] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_comp_add_const]
    simp

lemma iteratedDeriv_cpow_neg {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun s : ℂ => c ^ (-s)) = fun s => (-Complex.log c) ^ n * c ^ (-s) := by
  induction n with
  | zero => funext s; simp
  | succ n ih =>
    have hd : deriv (fun s : ℂ => c ^ (-s)) = fun s => (-Complex.log c) * c ^ (-s) := by
      funext s
      have := (hasDerivAt_neg' (x := s)).const_cpow (c := c) (.inl hc)
      rw [this.deriv]
      ring
    rw [iteratedDeriv_succ', hd]
    funext s
    have h := iteratedDeriv_const_mul_field (n := n) (x := s) (-Complex.log c)
      (fun s : ℂ => c ^ (-s))
    rw [h, ih, pow_succ]
    ring

/-! ### The principal part -/

/-- Algebra for `principalPart_Fx`. -/
private lemma pp_alg {X G D y0 A P F s : ℂ} (hs : s ≠ 0) (hP : P ≠ 0) (hD : D ≠ 0)
    (h : X * (G / D) = A + P * F) :
    X * (s * G * (((P * D)⁻¹ - y0) / s)) - P⁻¹ * A = F - X * G * y0 := by
  obtain rfl : A = X * (G / D) - P * F := by rw [h]; ring
  field_simp
  ring

/-- **Principal part of `x^{-s} H(s)` at `p = (1-ρ)/2`** for a zero `ρ` of multiplicity `k`:
`(s - p) (x^{-s} H(s) - Σ_{j<k} (s - p)^{-(j+1)} ppCoef j) → 0`. -/
theorem principalPart_Fx (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hρ : ρ ∈ zeros χ) :
    Tendsto (fun s => (s - (1 - ρ) / 2) * (Fx χ x s - ∑ j ∈ Finset.range (mult χ ρ),
      (s - (1 - ρ) / 2) ^ (-((j : ℤ) + 1)) * ppCoef χ ρ x j)) (𝓝[≠] ((1 - ρ) / 2)) (𝓝 0) := by
  have hk1 : 1 ≤ mult χ ρ := one_le_mult χ hχ hρ.2.2
  have hpre : 0 < ((1 - ρ) / 2).re := re_half_pos hρ.2.1
  have hp0 : (1 - ρ) / 2 ≠ 0 := fun h => by rw [h, zero_re] at hpre; exact lt_irrefl _ hpre
  obtain ⟨F, hFc, hFeq⟩ := exists_taylor (analyticAt_phiZ χ hχ hρ.2.1 hx) (mult χ ρ)
  -- the regular part
  have hEc : ContinuousAt (fun s => F s - (x : ℂ) ^ (-s) * Gamma s * phi χ 0) ((1 - ρ) / 2) :=
    hFc.sub (((analyticAt_cpow_neg hx _).continuousAt.mul
      (analyticAt_Gamma_of_re_pos hpre).continuousAt).mul continuousAt_const)
  have hlim : Tendsto (fun s => (s - (1 - ρ) / 2) *
      (F s - (x : ℂ) ^ (-s) * Gamma s * phi χ 0)) (𝓝[≠] ((1 - ρ) / 2)) (𝓝 0) := by
    have : Tendsto (fun s => (s - (1 - ρ) / 2) * (F s - (x : ℂ) ^ (-s) * Gamma s * phi χ 0))
        (𝓝 ((1 - ρ) / 2)) (𝓝 (((1 - ρ) / 2 - (1 - ρ) / 2) *
          (F ((1 - ρ) / 2) - (x : ℂ) ^ (-((1 - ρ) / 2)) * Gamma ((1 - ρ) / 2) * phi χ 0))) :=
      ((continuousAt_id.sub continuousAt_const).mul hEc).tendsto
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hD : ∀ᶠ s in 𝓝 ((1 - ρ) / 2), Lfac χ ρ (1 - 2 * s) ≠ 0 :=
    (analyticAt_Lfac_comp χ hχ ρ).continuousAt.eventually_ne (Lfac_comp_ne_zero χ hχ ρ)
  have hne0 : ∀ᶠ s in 𝓝 ((1 - ρ) / 2), s ≠ 0 := isOpen_ne.mem_nhds hp0
  filter_upwards [nhdsWithin_le_nhds (eventually_L_eq χ hχ ρ), nhdsWithin_le_nhds hD,
    nhdsWithin_le_nhds hne0, self_mem_nhdsWithin] with s hLs hDs hs0 hsp
  have hsp' : s - (1 - ρ) / 2 ≠ 0 := sub_ne_zero.2 hsp
  congr 1
  -- the principal part as `(s - p)^{-k} × (Taylor polynomial)`
  have hpp : ∑ j ∈ Finset.range (mult χ ρ), (s - (1 - ρ) / 2) ^ (-((j : ℤ) + 1)) * ppCoef χ ρ x j =
      ((s - (1 - ρ) / 2) ^ mult χ ρ)⁻¹ * ∑ i ∈ Finset.range (mult χ ρ),
        (s - (1 - ρ) / 2) ^ i / (i ! : ℂ) * iteratedDeriv i (phiZ χ ρ x) ((1 - ρ) / 2) := by
    rw [← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik := Finset.mem_range.mp hi
    rw [ppCoef, show mult χ ρ - 1 - (mult χ ρ - 1 - i) = i by omega]
    have hexp : (-(((mult χ ρ - 1 - i : ℕ) : ℤ) + 1)) = (i : ℤ) + (-(mult χ ρ : ℤ)) := by omega
    rw [hexp, zpow_add₀ hsp', zpow_neg, zpow_natCast, zpow_natCast]
    ring
  rw [hpp, Fx, H_eq_of_ne χ hs0, Gamma_add_one s hs0,
    show phi χ s = ((s - (1 - ρ) / 2) ^ mult χ ρ * ((-2) ^ mult χ ρ * Lfac χ ρ (1 - 2 * s)))⁻¹
      by rw [phi, hLs]]
  have h := hFeq s
  rw [show phiZ χ ρ x s = (x : ℂ) ^ (-s) *
    (Gamma s / ((-2) ^ mult χ ρ * Lfac χ ρ (1 - 2 * s))) from rfl] at h
  exact (pp_alg hs0 (pow_ne_zero _ hsp') (mul_ne_zero (pow_ne_zero _ (by norm_num)) hDs) h).symm

/-! ### The residue -/

/-- **The residue** of `x^{-s} H(s)` at `(1-ρ)/2` is `-zeroTerm χ ρ x`. -/
theorem ppCoef_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hρ : ρ ∈ zeros χ) : ppCoef χ ρ x 0 = -zeroTerm χ ρ x := by
  have hk1 : 1 ≤ mult χ ρ := one_le_mult χ hχ hρ.2.2
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  obtain ⟨n, hn⟩ : ∃ n, mult χ ρ = n + 1 := ⟨mult χ ρ - 1, by omega⟩
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (ofReal_log hx.le).symm
  have hmul : iteratedDeriv n (phiZ χ ρ x) ((1 - ρ) / 2) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) *
        ((-(Real.log x : ℂ)) ^ i * (x : ℂ) ^ (-((1 - ρ) / 2))) *
          iteratedDeriv (n - i) (psiZ χ ρ) ((1 - ρ) / 2) := by
    have h := iteratedDeriv_fun_mul (n := n) (x := (1 - ρ) / 2)
      (f := fun s : ℂ => (x : ℂ) ^ (-s)) (g := psiZ χ ρ)
      ((analyticAt_cpow_neg hx _).contDiffAt) ((analyticAt_psiZ χ hχ hρ.2.1).contDiffAt)
    simp only [iteratedDeriv_cpow_neg hx', hlog] at h
    exact h
  rw [ppCoef, zeroTerm, hn, show n + 1 - 1 - 0 = n by omega, hmul, Finset.sum_div,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [zeroCoef, hn, show n + 1 - 1 - i = n - i by omega]
  have hfac : (n.choose i : ℂ) * (i ! : ℂ) * ((n - i) ! : ℂ) = (n ! : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have hi0 : (i ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hni0 : ((n - i) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - i)
  have hc0 : (n.choose i : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hin).ne'
  rw [← hfac, neg_pow (Real.log x : ℂ)]
  field_simp

end RiemannLab
