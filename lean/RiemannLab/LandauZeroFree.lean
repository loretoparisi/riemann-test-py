import RiemannLab.CountertermPickZeroFree
import RiemannLab.LandauNonneg

/-!
# Landau's theorem and zeros of Dirichlet `L`-functions

If `L(s, χ) · Σ c_n n^{-s} = G(s)` on a right half-plane, with `c_n ≥ 0`, `G` holomorphic on
`Re s > β`, and `L(x, χ) ≠ 0` for real `x ∈ (β, 1)`, then (strong Landau theorem,
`LandauNonneg.lean`) the series converges absolutely on `Re s > β` and every zero of `L(·, χ)`
there is a zero of `G` (`LFunction_zero_imp_of_nonneg_LSeries`). Consequences: `ZeroFreeRe χ β`
when `G` is zero-free (`zeroFreeRe_of_nonneg_LSeries`) and Pick positivity of the counterterm on
nodes in `((1+β)/2, 1)` (`counterterm_pick_psd_of_nonneg_LSeries`).

**Honesty label.** This is a conditional criterion. It is trivially equivalent to `ZeroFreeRe χ β`
(take `c = δ₁`, `G = L(·, χ)`), so it proves neither `PickHypF` nor GRH. Its content is that the
positivity of the coefficients reduces the input about `L(·, χ)` itself to the real axis
(Landau); the hypothesis that `G` is zero-free on `Re s > β` remains a condition on the whole
half-plane. This is the shape of the one-sided criterion used in arithmetic approaches.
-/

open Complex Set Filter Topology DirichletCharacter
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]


/-- `{s | e < re s}` is convex for `e : EReal`, `e < ⊤`. -/
lemma convex_ereal_lt_re {e : EReal} (he : e < ⊤) : Convex ℝ {s : ℂ | e < (s.re : EReal)} := by
  induction e using EReal.rec with
  | bot => simpa using convex_univ
  | coe r => simpa [EReal.coe_lt_coe_iff] using convex_halfSpace_re_gt r
  | top => exact absurd he (lt_irrefl _)

lemma isOpen_ereal_lt_re (e : EReal) : IsOpen {s : ℂ | e < (s.re : EReal)} :=
  isOpen_lt continuous_const (continuous_coe_real_ereal.comp continuous_re)

/-- Identity-theorem step: `L · LSeries c = G` on `{β < re} ∩ {σ_c < re}`. -/
lemma LFunction_mul_LSeries_eq_of_rel (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {β x₀ : ℝ}
    {c : ℕ → ℂ} (hx₀ : LSeries.abscissaOfAbsConv c ≤ x₀)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {s | β < s.re})
    (hrel : ∀ s : ℂ, x₀ < s.re → LFunction χ s * _root_.LSeries c s = G s) :
    ∀ s : ℂ, β < s.re → LSeries.abscissaOfAbsConv c < (s.re : EReal) →
      LFunction χ s * _root_.LSeries c s = G s := by
  set W : Set ℂ := {s | β < s.re} ∩ {s | LSeries.abscissaOfAbsConv c < (s.re : EReal)} with hW
  have hfin : LSeries.abscissaOfAbsConv c < ⊤ := lt_of_le_of_lt hx₀ (EReal.coe_lt_top _)
  have hWo : IsOpen W := (isOpen_lt continuous_const continuous_re).inter (isOpen_ereal_lt_re _)
  have hWc : Convex ℝ W := (convex_halfSpace_re_gt β).inter (convex_ereal_lt_re hfin)
  have h1 : AnalyticOnNhd ℂ (fun s => LFunction χ s * _root_.LSeries c s) W :=
    (((differentiable_LFunction hχ).differentiableOn).mul
      ((LSeries_differentiableOn c).mono fun s (hs : s ∈ W) => hs.2)).analyticOnNhd hWo
  have h2 : AnalyticOnNhd ℂ G W := (hG.mono fun s (hs : s ∈ W) => hs.1).analyticOnNhd hWo
  set z₀ : ℂ := ((max x₀ β + 1 : ℝ) : ℂ)
  have hz₀re : z₀.re = max x₀ β + 1 := by simp [z₀]
  have hz₀ : z₀ ∈ W := by
    refine ⟨show β < z₀.re by rw [hz₀re]; linarith [le_max_right x₀ β], ?_⟩
    show LSeries.abscissaOfAbsConv c < (z₀.re : EReal)
    refine lt_of_le_of_lt hx₀ ?_
    rw [hz₀re, EReal.coe_lt_coe_iff]; linarith [le_max_left x₀ β]
  have hev : (fun s => LFunction χ s * _root_.LSeries c s) =ᶠ[𝓝 z₀] G := by
    have ho : IsOpen {s : ℂ | x₀ < s.re} := isOpen_lt continuous_const continuous_re
    refine Filter.eventually_of_mem (ho.mem_nhds ?_) fun s hs => hrel s hs
    show x₀ < z₀.re
    rw [hz₀re]; linarith [le_max_left x₀ β]
  intro s hs hsc
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hWc.isPreconnected hz₀ hev ⟨hs, hsc⟩

/-- **Landau for `L(s, χ) · LSeries c`.** If `c ≥ 0`, `L(s,χ) · LSeries c s = G s` for
`Re s > x₀`, `G` is holomorphic on `Re s > β`, and `L(x, χ) ≠ 0` for real `x ∈ (β, 1)`, then the
abscissa of `c` is `≤ β` and every zero of `L(·, χ)` with `Re w > β` is a zero of `G`. -/
theorem LFunction_zero_imp_of_nonneg_LSeries (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {β x₀ : ℝ}
    {c : ℕ → ℂ} (hc : 0 ≤ c) (hx₀ : LSeries.abscissaOfAbsConv c ≤ x₀)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {s | β < s.re})
    (hrel : ∀ s : ℂ, x₀ < s.re → LFunction χ s * _root_.LSeries c s = G s)
    (hreal : ∀ x : ℝ, β < x → x < 1 → LFunction χ x ≠ 0) :
    LSeries.abscissaOfAbsConv c ≤ β ∧ ∀ w : ℂ, β < w.re → LFunction χ w = 0 → G w = 0 := by
  have heq := LFunction_mul_LSeries_eq_of_rel χ hχ hx₀ hG hrel
  have hfin : LSeries.abscissaOfAbsConv c < ⊤ := lt_of_le_of_lt hx₀ (EReal.coe_lt_top _)
  set U : Set ℂ := {s | β < s.re} ∩ {s | LFunction χ s ≠ 0} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter
      (isOpen_ne_fun (differentiable_LFunction hχ).continuous continuous_const)
  have hray : ∀ x : ℝ, β < x → (x : ℂ) ∈ U := by
    intro x hx
    refine ⟨by simpa using hx, ?_⟩
    show LFunction χ x ≠ 0
    rcases lt_or_ge x 1 with h | h
    · exact hreal x hx h
    · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simpa using h)
  have hf : DifferentiableOn ℂ (fun s => G s / LFunction χ s) U :=
    (hG.mono fun s (hs : s ∈ U) => hs.1).div ((differentiable_LFunction hχ).differentiableOn)
      fun s hs => hs.2
  have hfeq : ∀ s ∈ U, LSeries.abscissaOfAbsConv c < s.re →
      (fun s => G s / LFunction χ s) s = _root_.LSeries c s := by
    intro s hs hsc
    simp only
    rw [← heq s hs.1 hsc, mul_div_cancel_left₀ _ hs.2]
  have hle := LSeries.abscissaOfAbsConv_le_of_real_ray hc hUo hray hf hfeq hfin
  refine ⟨hle, fun w hw hL => ?_⟩
  have hwc : LSeries.abscissaOfAbsConv c < (w.re : EReal) :=
    lt_of_le_of_lt hle (EReal.coe_lt_coe_iff.mpr hw)
  rw [← heq w hw hwc, hL, zero_mul]

/-- If moreover `G` has no zeros on `Re w > β`, then `L(·, χ)` is zero-free there. -/
theorem zeroFreeRe_of_nonneg_LSeries (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {β x₀ : ℝ}
    {c : ℕ → ℂ} (hc : 0 ≤ c) (hx₀ : LSeries.abscissaOfAbsConv c ≤ x₀)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {s | β < s.re})
    (hrel : ∀ s : ℂ, x₀ < s.re → LFunction χ s * _root_.LSeries c s = G s)
    (hreal : ∀ x : ℝ, β < x → x < 1 → LFunction χ x ≠ 0)
    (hGne : ∀ w : ℂ, β < w.re → G w ≠ 0) :
    ZeroFreeRe χ β := fun w hw hL =>
  hGne w hw ((LFunction_zero_imp_of_nonneg_LSeries χ hχ hc hx₀ hG hrel hreal).2 w hw hL)

/-- **Pick positivity from a nonnegative Dirichlet series.** Under the hypotheses of
`zeroFreeRe_of_nonneg_LSeries` with `β ∈ [1/2, 1)`, the Pick form of `𝓒` is PSD on nodes in
`((1+β)/2, 1) ∩ (3/4, 1)`. -/
theorem counterterm_pick_psd_of_nonneg_LSeries (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {β x₀ : ℝ} (hβ : β ∈ Ico (1 / 2 : ℝ) 1)
    {c : ℕ → ℂ} (hc : 0 ≤ c) (hx₀ : LSeries.abscissaOfAbsConv c ≤ x₀)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {s | β < s.re})
    (hrel : ∀ s : ℂ, x₀ < s.re → LFunction χ s * _root_.LSeries c s = G s)
    (hreal : ∀ x : ℝ, β < x → x < 1 → LFunction χ x ≠ 0)
    (hGne : ∀ w : ℂ, β < w.re → G w ≠ 0)
    {n : ℕ} (a ξ : Fin n → ℝ) (ha : ∀ j, a j ∈ Ioo ((1 + β) / 2) 1 ∩ Ioo (3 / 4 : ℝ) 1) :
    0 ≤ ∑ j, ∑ k, ξ j * ξ k * counterterm χ ((a j + a k) / 2) :=
  counterterm_pick_psd_of_zeroFree χ hχ hβ
    (zeroFreeRe_of_nonneg_LSeries χ hχ hc hx₀ hG hrel hreal hGne) a ξ ha

end RiemannLab
