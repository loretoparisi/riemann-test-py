import RiemannLab.LandauZeroFree

/-!
# Partial-sum and one-sided forms of Landau's theorem (Step 5, target (2'))

This file restates the Landau criterion of `LandauNonneg.lean` and `LandauZeroFree.lean` in
terms of **partial sums** `A(n) = Σ_{k ≤ n} ‖a_k‖`, and extends it from nonnegative
coefficients to coefficients that are only **bounded above** by a convergent majorant.

* `LSeries.sum_norm_le_of_LSeriesSummable`: if `LSeries a` converges absolutely at a real
  `σ ≥ 0`, then `A(n) ≤ n^σ · Σ_k ‖a_k‖ k^{-σ}` for every `n` (the elementary Abel/Rankin bound).
* `LSeries.abscissaOfAbsConv_le_iff_sum_norm`: for `r ≥ 0`, the abscissa of absolute convergence
  is `≤ r` if and only if `A(n) = O(n^{r+ε})` for every `ε > 0`. The direction `⇐` uses
  Mathlib's `LSeriesSummable_of_sum_norm_bigO` (Abel summation); `⇒` is the bound above.
* `LSeries.sum_norm_isBigO_of_real_ray` (**Landau, partial-sum form**): if `a ≥ 0`, `A(n)` is
  polynomially bounded, and `LSeries a` continues holomorphically to an open set containing the
  real ray `(σ, ∞)` with `σ ≥ 0`, then `A(n) = O(n^{σ+ε})` for every `ε > 0`. For `a ≥ 0` we have
  `‖a_k‖ = a_k`, so `A(n)` is the plain partial sum `Σ_{k ≤ n} a_k`.
* `LSeries.abscissaOfAbsConv_le_of_le_of_real_ray` (**one-sided Landau**): if `b ≤ h`
  coefficientwise (complex order: `h_k - b_k` is real and `≥ 0`), the abscissa of `h` is `≤ σ`,
  the abscissa of `b` is finite, and `LSeries b` continues holomorphically to an open set
  containing `(σ, ∞)`, then the abscissa of `b` is `≤ σ`. Landau's theorem is the case `h = 0`.
* `zeroFreeRe_of_nonneg_partialSums`, `partialSums_isBigO_of_nonneg_LSeries`: the Dirichlet `L`
  criterion of `LandauZeroFree.lean` with the convergence hypothesis on the auxiliary series
  replaced by a polynomial bound on its partial sums, and the conclusion that its partial sums are
  then `O(n^{β+ε})`.

**Honesty label.** The equivalence `abscissa ≤ r ⇔ A(n) = O(n^{r+ε})` and the one-sided extension
are classical (Landau 1905; see e.g. Montgomery–Vaughan, *Multiplicative Number Theory I*, §1.3
and Lemma 15.1). They are newly formalised here. The `L`-function statements remain conditional
criteria, equivalent to `ZeroFreeRe χ β`; they prove neither `PickHypF` nor GRH. The point of the
partial-sum form is that the remaining arithmetic input is now a one-sided counting bound
`Σ_{n ≤ x} c_n ≤ C x^{x₀}` (any polynomial rate) plus a zero-free holomorphic `G`, which is the
shape such inputs take in explicit-formula arguments.
-/

open Complex LSeries Filter Asymptotics Finset
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

/-! ### Partial sums versus the abscissa of absolute convergence -/

/-- Rankin-type bound: if `LSeries f` converges absolutely at real `σ ≥ 0`, then
`Σ_{k=1}^n ‖f k‖ ≤ n^σ · Σ_k ‖term f σ k‖`. -/
theorem LSeries.sum_norm_le_of_LSeriesSummable {f : ℕ → ℂ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hf : LSeriesSummable f σ) (n : ℕ) :
    ∑ k ∈ Icc 1 n, ‖f k‖ ≤ (n : ℝ) ^ σ * ∑' k, ‖term f σ k‖ := by
  have hs : Summable fun k => ‖term f σ k‖ := summable_norm_iff.mpr hf
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ σ := by positivity
  calc ∑ k ∈ Icc 1 n, ‖f k‖ ≤ ∑ k ∈ Icc 1 n, (n : ℝ) ^ σ * ‖term f σ k‖ := by
        apply sum_le_sum
        intro k hk
        obtain ⟨hk1, hkn⟩ := mem_Icc.mp hk
        have hk0 : k ≠ 0 := by omega
        simp only [norm_term_eq, hk0, ↓reduceIte, ofReal_re]
        have hkpos : (0 : ℝ) < (k : ℝ) ^ σ :=
          Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hk0) σ
        have hkn' : (k : ℝ) ^ σ ≤ (n : ℝ) ^ σ :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkn) hσ
        rw [mul_div_assoc', le_div_iff₀ hkpos]
        nlinarith [norm_nonneg (f k)]
    _ = (n : ℝ) ^ σ * ∑ k ∈ Icc 1 n, ‖term f σ k‖ := by rw [mul_sum]
    _ ≤ (n : ℝ) ^ σ * ∑' k, ‖term f σ k‖ := by
        gcongr
        exact hs.sum_le_tsum _ (fun k _ => norm_nonneg _)

/-- If the abscissa of absolute convergence is `< r` with `r ≥ 0`, the partial sums of `‖f k‖`
are `O(n^r)`. -/
theorem LSeries.sum_norm_isBigO_of_abscissaOfAbsConv_lt {f : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : LSeries.abscissaOfAbsConv f < r) :
    (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n ↦ (n : ℝ) ^ r := by
  have hs : LSeriesSummable f r :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using h)
  refine IsBigO.of_bound (∑' k, ‖term f r k‖) (Eventually.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _),
    Real.norm_of_nonneg (by positivity), mul_comm]
  exact LSeries.sum_norm_le_of_LSeriesSummable hr hs n

/-- Abel summation (Mathlib): polynomially bounded partial sums bound the abscissa. -/
theorem LSeries.abscissaOfAbsConv_le_of_sum_norm_isBigO {f : ℕ → ℂ} {r : ℝ}
    (hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n ↦ (n : ℝ) ^ r) (hr : 0 ≤ r) :
    LSeries.abscissaOfAbsConv f ≤ r :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_of_sum_norm_bigO hO hr (by rw [ofReal_re]; exact hy)

/-- **Partial-sum characterisation of the abscissa.** For `r ≥ 0`,
`σ_a(f) ≤ r ⇔ ∀ ε > 0, Σ_{k ≤ n} ‖f k‖ = O(n^{r+ε})`. -/
theorem LSeries.abscissaOfAbsConv_le_iff_sum_norm {f : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r) :
    LSeries.abscissaOfAbsConv f ≤ r ↔ ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n ↦ (n : ℝ) ^ (r + ε) := by
  constructor
  · intro h ε hε
    refine LSeries.sum_norm_isBigO_of_abscissaOfAbsConv_lt (by linarith) (lt_of_le_of_lt h ?_)
    exact_mod_cast (by linarith : r < r + ε)
  · intro h
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => ?_
    have hε : 0 < (y - r) / 2 := by linarith
    exact LSeriesSummable_of_sum_norm_bigO (h _ hε) (by linarith)
      (by rw [ofReal_re]; linarith)

/-! ### Landau's theorem, partial-sum form -/

/-- **Landau, partial-sum form.** If `a ≥ 0`, `Σ_{k ≤ n} ‖a k‖ = O(n^{x₀})` for some `x₀ ≥ 0`, and
`LSeries a` agrees with a function `f` holomorphic on an open set containing the real ray
`(σ, ∞)`, `σ ≥ 0`, then `Σ_{k ≤ n} ‖a k‖ = O(n^{σ+ε})` for every `ε > 0`. -/
theorem LSeries.sum_norm_isBigO_of_real_ray {a : ℕ → ℂ} (ha : 0 ≤ a) {σ x₀ : ℝ}
    (hσ : 0 ≤ σ) (hx₀ : 0 ≤ x₀)
    (hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n ↦ (n : ℝ) ^ x₀)
    {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hray : ∀ x : ℝ, σ < x → (x : ℂ) ∈ U) (hf : DifferentiableOn ℂ f U)
    (hfeq : ∀ s ∈ U, LSeries.abscissaOfAbsConv a < s.re → f s = LSeries a s) :
    ∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖a k‖) =O[atTop] fun n ↦ (n : ℝ) ^ (σ + ε) :=
  (LSeries.abscissaOfAbsConv_le_iff_sum_norm hσ).mp
    (LSeries.abscissaOfAbsConv_le_of_real_ray ha hU hray hf hfeq
      (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_sum_norm_isBigO hO hx₀)
        (EReal.coe_lt_top _)))

/-! ### One-sided Landau: coefficients bounded above by a convergent majorant -/

/-- `σ_a(g - f) ≤ max (σ_a f) (σ_a g)`. -/
theorem LSeries.abscissaOfAbsConv_sub_le (f g : ℕ → ℂ) :
    LSeries.abscissaOfAbsConv (g - f) ≤
      max (LSeries.abscissaOfAbsConv f) (LSeries.abscissaOfAbsConv g) := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun y hy => ?_
  have hg : LSeriesSummable g y :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using (le_max_right _ _).trans_lt hy)
  have hf : LSeriesSummable f y :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using (le_max_left _ _).trans_lt hy)
  exact hg.sub hf

/-- **One-sided Landau theorem.** Let `b ≤ h` coefficientwise (so `h - b ≥ 0`), with
`σ_a(h) ≤ σ` and `σ_a(b) < ⊤`. If `LSeries b` agrees, where it converges absolutely, with a
function `f` holomorphic on an open set `U` containing the real ray `(σ, ∞)`, then `σ_a(b) ≤ σ`.
(Landau's theorem is the case `h = 0`, applied to `b = -a`.) -/
theorem LSeries.abscissaOfAbsConv_le_of_le_of_real_ray {b h : ℕ → ℂ} (hbh : b ≤ h) {σ : ℝ}
    (hh : LSeries.abscissaOfAbsConv h ≤ σ)
    {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hray : ∀ x : ℝ, σ < x → (x : ℂ) ∈ U) (hf : DifferentiableOn ℂ f U)
    (hfeq : ∀ s ∈ U, LSeries.abscissaOfAbsConv b < s.re → f s = LSeries b s)
    (hfin : LSeries.abscissaOfAbsConv b < ⊤) :
    LSeries.abscissaOfAbsConv b ≤ σ := by
  set a : ℕ → ℂ := h - b with ha_def
  have ha : 0 ≤ a := fun n => sub_nonneg.mpr (hbh n)
  have hba : b = h - a := by rw [ha_def, sub_sub_cancel]
  -- `σ_a(b) ≤ max (σ_a a) σ` and `σ_a(a) ≤ max (σ_a b) σ`.
  have hb_le : LSeries.abscissaOfAbsConv b ≤ max (LSeries.abscissaOfAbsConv a) σ := by
    rw [hba]
    exact (LSeries.abscissaOfAbsConv_sub_le a h).trans (max_le_max le_rfl hh)
  have ha_le : LSeries.abscissaOfAbsConv a ≤ max (LSeries.abscissaOfAbsConv b) σ :=
    (LSeries.abscissaOfAbsConv_sub_le b h).trans (max_le_max le_rfl hh)
  have hafin : LSeries.abscissaOfAbsConv a < ⊤ :=
    lt_of_le_of_lt ha_le (max_lt hfin (EReal.coe_lt_top σ))
  set V : Set ℂ := U ∩ {s : ℂ | σ < s.re} with hV_def
  have hV : IsOpen V := hU.inter (isOpen_lt continuous_const continuous_re)
  have hrayV : ∀ x : ℝ, σ < x → (x : ℂ) ∈ V := fun x hx =>
    ⟨hray x hx, show σ < (x : ℂ).re by rw [ofReal_re]; exact hx⟩
  have hLh : DifferentiableOn ℂ (LSeries h) V :=
    (LSeries_differentiableOn h).mono fun s hs =>
      show LSeries.abscissaOfAbsConv h < (s.re : EReal) from
        lt_of_le_of_lt hh (by exact_mod_cast hs.2)
  have hF : DifferentiableOn ℂ (fun s => LSeries h s - f s) V :=
    hLh.sub (hf.mono Set.inter_subset_left)
  have hFeq : ∀ s ∈ V, LSeries.abscissaOfAbsConv a < s.re →
      (fun s => LSeries h s - f s) s = LSeries a s := by
    intro s hs has
    have hσs : (σ : EReal) < s.re := by exact_mod_cast hs.2
    have hbs : LSeries.abscissaOfAbsConv b < s.re := lt_of_le_of_lt hb_le (max_lt has hσs)
    have hsh : LSeriesSummable h s :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (lt_of_le_of_lt hh hσs)
    have hsb : LSeriesSummable b s := LSeriesSummable_of_abscissaOfAbsConv_lt_re hbs
    simp only
    rw [hfeq s hs.1 hbs, ha_def, LSeries_sub hsh hsb]
  have hale : LSeries.abscissaOfAbsConv a ≤ σ :=
    LSeries.abscissaOfAbsConv_le_of_real_ray ha hV hrayV hF hFeq hafin
  exact hb_le.trans (max_le hale le_rfl)

/-! ### Dirichlet `L`-functions: the criterion with partial sums -/

variable {N : ℕ} [NeZero N]

/-- **Partial-sum Landau criterion for `L(s, χ)`.** If `c ≥ 0` has polynomially bounded partial
sums `Σ_{k ≤ n} ‖c k‖ = O(n^{x₀})` (`x₀ ≥ 0`), `L(s,χ) · LSeries c s = G s` for `Re s > x₀`, `G` is
holomorphic on `Re s > β ≥ 0`, and `L(x, χ) ≠ 0` for real `x ∈ (β, 1)`, then the partial sums of
`c` are `O(n^{β+ε})` for every `ε > 0`, and every zero of `L(·, χ)` with `Re w > β` is a zero
of `G`. -/
theorem partialSums_isBigO_of_nonneg_LSeries (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {β x₀ : ℝ} (hβ : 0 ≤ β) (hx₀ : 0 ≤ x₀) {c : ℕ → ℂ} (hc : 0 ≤ c)
    (hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖c k‖) =O[atTop] fun n ↦ (n : ℝ) ^ x₀)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {s | β < s.re})
    (hrel : ∀ s : ℂ, x₀ < s.re → DirichletCharacter.LFunction χ s * _root_.LSeries c s = G s)
    (hreal : ∀ x : ℝ, β < x → x < 1 → DirichletCharacter.LFunction χ x ≠ 0) :
    (∀ ε : ℝ, 0 < ε →
      (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖c k‖) =O[atTop] fun n ↦ (n : ℝ) ^ (β + ε)) ∧
    ∀ w : ℂ, β < w.re → DirichletCharacter.LFunction χ w = 0 → G w = 0 := by
  have h := LFunction_zero_imp_of_nonneg_LSeries χ hχ hc
    (LSeries.abscissaOfAbsConv_le_of_sum_norm_isBigO hO hx₀) hG hrel hreal
  exact ⟨(LSeries.abscissaOfAbsConv_le_iff_sum_norm hβ).mp h.1, h.2⟩

/-- If moreover `G` is zero-free on `Re w > β`, then `ZeroFreeRe χ β`. -/
theorem zeroFreeRe_of_nonneg_partialSums (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {β x₀ : ℝ} (hx₀ : 0 ≤ x₀) {c : ℕ → ℂ} (hc : 0 ≤ c)
    (hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖c k‖) =O[atTop] fun n ↦ (n : ℝ) ^ x₀)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {s | β < s.re})
    (hrel : ∀ s : ℂ, x₀ < s.re → DirichletCharacter.LFunction χ s * _root_.LSeries c s = G s)
    (hreal : ∀ x : ℝ, β < x → x < 1 → DirichletCharacter.LFunction χ x ≠ 0)
    (hGne : ∀ w : ℂ, β < w.re → G w ≠ 0) :
    ZeroFreeRe χ β :=
  zeroFreeRe_of_nonneg_LSeries χ hχ hc
    (LSeries.abscissaOfAbsConv_le_of_sum_norm_isBigO hO hx₀) hG hrel hreal hGne

end RiemannLab
