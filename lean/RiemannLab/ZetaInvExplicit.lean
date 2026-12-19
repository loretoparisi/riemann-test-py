import RiemannLab.ZetaZFRExplicit
import Mathlib.Analysis.ODE.Gronwall

/-!
# An effective bound for `1/ζ` in the zero-free region

`‖1/ζ(w)‖ ≤ CZetaInv · log(|Im w| + 3)` for `|Im w| ≥ 1`,
`1 - (cZetaZFR / 4) / log(|Im w| + 3) ≤ Re w ≤ 3`, with explicit `CZetaInv` (the proof of
`ZFRProof.lean` with the explicit inputs). Also an explicit low-height zero-free strip for `ζ`.
-/

open Complex Set Filter Topology DirichletCharacter Metric

noncomputable section

namespace RiemannLab

private lemma zinv_inv_sub_le {a b : ℂ} {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hb : 0 < b.re)
    (him : a.im = b.im) (hkab : k * a.re ≤ b.re) (hba : b.re ≤ a.re) :
    ‖1 / b - 1 / a‖ ≤ (1 / k) * (1 / a).re := by
  have ha : 0 < a.re := by linarith
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  have hb0 : b ≠ 0 := fun h => by rw [h] at hb; simp at hb
  have hsub : 1 / b - 1 / a = (a - b) / (b * a) := by field_simp
  have hab : a - b = ((a.re - b.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb0
  have hka : k * ‖a‖ ≤ ‖b‖ := by
    have h2 : (k * ‖a‖) ^ 2 ≤ ‖b‖ ^ 2 := by
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
        him]
      have hk2 : k ^ 2 ≤ 1 := by nlinarith
      have hy : 0 ≤ b.im * b.im := mul_self_nonneg _
      have hx : (k * a.re) * (k * a.re) ≤ b.re * b.re := by
        have : 0 ≤ k * a.re := by positivity
        nlinarith
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) hnb.le (by norm_num)).mp h2
  rw [hsub, norm_div, norm_mul, hab, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith), one_div a, Complex.inv_re, Complex.normSq_eq_norm_sq]
  calc (a.re - b.re) / (‖b‖ * ‖a‖) ≤ a.re / (k * ‖a‖ * ‖a‖) := by
        gcongr
        · linarith
      _ = 1 / k * (a.re / ‖a‖ ^ 2) := by field_simp

private lemma zinv_sum_le (S : Finset ℂ) (m : ℂ → ℕ) (z w : ℂ) {k : ℝ} (hk : 0 < k)
    (hk1 : k ≤ 1)
    (h : ∀ u ∈ S, 0 < (w - u).re ∧ (z - u).im = (w - u).im ∧ k * (z - u).re ≤ (w - u).re ∧
      (w - u).re ≤ (z - u).re) :
    ‖∑ u ∈ S, (m u : ℂ) / (w - u)‖ ≤ (1 + 1 / k) * ‖∑ u ∈ S, (m u : ℂ) / (z - u)‖ := by
  have hsplit : ∑ u ∈ S, (m u : ℂ) / (w - u) = ∑ u ∈ S, (m u : ℂ) / (z - u) +
      ∑ u ∈ S, (m u : ℂ) * (1 / (w - u) - 1 / (z - u)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hre : (∑ u ∈ S, (m u : ℂ) / (z - u)).re = ∑ u ∈ S, (m u : ℝ) * (1 / (z - u)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [div_eq_mul_one_div, show ((m u : ℂ)) = ((m u : ℝ) : ℂ) by simp, Complex.re_ofReal_mul]
  have hE : ‖∑ u ∈ S, (m u : ℂ) * (1 / (w - u) - 1 / (z - u))‖ ≤
      (1 / k) * ‖∑ u ∈ S, (m u : ℂ) / (z - u)‖ := by
    calc ‖∑ u ∈ S, (m u : ℂ) * (1 / (w - u) - 1 / (z - u))‖
        ≤ ∑ u ∈ S, ‖(m u : ℂ) * (1 / (w - u) - 1 / (z - u))‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ S, (m u : ℝ) * ((1 / k) * (1 / (z - u)).re) := by
          refine Finset.sum_le_sum fun u hu => ?_
          obtain ⟨h1, h2, h3, h4⟩ := h u hu
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (zinv_inv_sub_le hk hk1 h1 h2 h3 h4) (by positivity)
      _ = (1 / k) * (∑ u ∈ S, (m u : ℂ) / (z - u)).re := by
          rw [hre, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      _ ≤ (1 / k) * ‖∑ u ∈ S, (m u : ℂ) / (z - u)‖ := by
          gcongr; exact Complex.re_le_norm _
  rw [hsplit]
  calc _ ≤ ‖∑ u ∈ S, (m u : ℂ) / (z - u)‖ + ‖∑ u ∈ S, (m u : ℂ) * (1 / (w - u) - 1 / (z - u))‖ :=
        norm_add_le _ _
    _ ≤ _ := by linarith

private lemma zinv_one_le_log {y : ℝ} (hy : 1 ≤ |y|) : 1 ≤ Real.log (|y| + 3) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

private lemma zinv_c_pos : 0 < cZetaZFR := by norm_num [cZetaZFR]

private lemma zinv_c_le : cZetaZFR ≤ 1 / 8 := by norm_num [cZetaZFR]

private lemma zinv_logDeriv_le {s : ℂ} (hs : 1 < s.re) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re) := by
  have := norm_logDeriv_LFunction_le (1 : DirichletCharacter ℂ 1) hs
  rwa [LFunction_modOne_eq] at this

private lemma zinv_inv_le {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s ≠ 0 ∧ ‖(riemannZeta s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  have := norm_inv_LFunction_le_of_one_lt (1 : DirichletCharacter ℂ 1) hs
  rwa [LFunction_modOne_eq] at this

private lemma zinv_log22 : Real.log (2 * 11) ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h4]
  have : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := by gcongr; linarith
  norm_num at this ⊢; linarith

/-- The explicit log-derivative constant: `(4 + 1/(4c)) · 2129`. -/
private def zinvK : ℝ := (4 + 1 / (4 * cZetaZFR)) * 2129

set_option maxHeartbeats 1000000 in
private theorem zinv_logDeriv_log : ∀ w : ℂ, 1 ≤ |w.im| →
    1 - (cZetaZFR / 4) / Real.log (|w.im| + 3) ≤ w.re →
      w.re ≤ 3 → riemannZeta w ≠ 0 ∧
        ‖deriv riemannZeta w / riemannZeta w‖ ≤ zinvK * Real.log (|w.im| + 3) := by
  have hc₀ := zinv_c_pos
  have hc₀8 := zinv_c_le
  set c₀ := cZetaZFR with hc₀def
  have hzf := riemannZeta_zeroFree_explicit
  have hΛ := vonMangoldt_sum_le_explicit
  have hstrip := norm_riemannZeta_strip_le_explicit
  have hland := landau_logDeriv_48
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (c₀ / 4) / (1 / 16 + c₀ / 2) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hk1 : k ≤ 1 := by rw [hk, div_le_one (by positivity)]; linarith
  have hKk : zinvK = (2 + 1 / k) * 2129 := by
    rw [zinvK, hk, ← hc₀def]; field_simp; ring
  rw [hKk]
  have hlog22 := zinv_log22
  have hlogCS : 0 ≤ Real.log (2 * 11) := Real.log_nonneg (by norm_num)
  have hk' : 1 ≤ 2 + 1 / k := by have : 0 < 1 / k := by positivity
                                 linarith
  have hanalytic : AnalyticOnNhd ℂ riemannZeta {z : ℂ | z.im ≠ 0} := by
    have hd : DifferentiableOn ℂ riemannZeta {z : ℂ | z.im ≠ 0} := fun z hz =>
      (differentiableAt_riemannZeta (fun h => hz (by rw [h, one_im]))).differentiableWithinAt
    exact hd.analyticOnNhd (isOpen_ne_fun continuous_im continuous_const)
  intro w hw1 hwl hw3
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (|w.im| + 3) := ⟨_, rfl⟩
  rw [← hℓ] at hwl ⊢
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ zinv_one_le_log hw1
  have hℓ0 : 0 < ℓ := by linarith
  have hexpℓ : Real.exp ℓ = |w.im| + 3 := by rw [hℓ, Real.exp_log (by positivity)]
  obtain ⟨q, hq⟩ : ∃ q, q = c₀ / 4 / ℓ := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = 1 / 16 / ℓ := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have he0 : 0 < e := by rw [he]; positivity
  have hq32 : q ≤ 1 / 32 := by
    rw [hq, div_le_iff₀ hℓ0]; nlinarith
  have he16 : e ≤ 1 / 16 := by
    rw [he, div_le_iff₀ hℓ0]; nlinarith
  rw [← hq] at hwl
  have hL0 : riemannZeta w ≠ 0 := by
    intro h
    have h1 := hzf w h (by linarith)
    rw [← hℓ] at h1
    have : q < c₀ / ℓ := by rw [hq]; exact div_lt_div_of_pos_right (by linarith) hℓ0
    linarith
  refine ⟨hL0, ?_⟩
  have hKℓ : (16 + 1) * ℓ ≤ (2 + 1 / k) * 2129 * ℓ := by
    have : (16 + 1 : ℝ) ≤ (2 + 1 / k) * 2129 := by nlinarith
    nlinarith
  rcases le_or_gt (1 + e) w.re with hbig | hsmall
  · have hre1 : 1 < w.re := by linarith
    have hinv : 1 / (w.re - 1) ≤ 16 * ℓ := by
      rw [div_le_iff₀ (by linarith)]
      have : e * ℓ = 1 / 16 := by rw [he]; field_simp
      nlinarith
    calc ‖deriv riemannZeta w / riemannZeta w‖
        ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-w.re) :=
          zinv_logDeriv_le hre1
      _ ≤ 1 / (w.re - 1) + 1 := hΛ _ hre1 hw3
      _ ≤ (2 + 1 / k) * 2129 * ℓ := by nlinarith
  · set t := w.im with ht
    obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℂ, s₁ = ((1 + e : ℝ) : ℂ) + (t : ℂ) * I := ⟨_, rfl⟩
    have hs₁re : s₁.re = 1 + e := by rw [hs₁]; simp
    have hs₁im : s₁.im = t := by rw [hs₁]; simp
    have hs₁1 : 1 < s₁.re := by rw [hs₁re]; linarith
    obtain ⟨hLs₁0, hLs₁inv⟩ := zinv_inv_le hs₁1
    have he16ℓ : 1 / (s₁.re - 1) = 16 * ℓ := by
      rw [hs₁re, he]; field_simp; ring
    rw [he16ℓ, norm_inv] at hLs₁inv
    have hLs₁pos : 0 < ‖riemannZeta s₁‖ := norm_pos_iff.mpr hLs₁0
    have hLs₁low : 1 ≤ (1 + 16 * ℓ) * ‖riemannZeta s₁‖ := by
      rw [inv_le_iff_one_le_mul₀ hLs₁pos] at hLs₁inv; linarith
    obtain ⟨M, hM⟩ : ∃ M, M = Real.log (2 * 11) + 17 * ℓ := ⟨_, rfl⟩
    have hM0 : 0 ≤ M := by rw [hM]; positivity
    have hexpM : Real.exp M = 2 * 11 * (|t| + 3) * Real.exp (16 * ℓ) := by
      rw [hM, show 17 * ℓ = ℓ + 16 * ℓ by ring, ← add_assoc, Real.exp_add, Real.exp_add,
        Real.exp_log (by norm_num), hexpℓ]
    have h16 : 1 + 16 * ℓ ≤ Real.exp (16 * ℓ) := by linarith [Real.add_one_le_exp (16 * ℓ)]
    have hbound : ∀ z ∈ closedBall s₁ (1 / 2),
        ‖riemannZeta z‖ ≤ Real.exp M * ‖riemannZeta s₁‖ := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - s₁)).trans hz))
      have him := (abs_le.mp ((Complex.abs_im_le_norm (z - s₁)).trans hz))
      simp only [sub_re, sub_im, hs₁re, hs₁im] at hre him
      have hzim : 1 / 4 ≤ |z.im| := by
        rcases le_or_gt 0 t with h0 | h0
        · rw [abs_of_nonneg h0] at hw1
          rw [le_abs]; left; linarith
        · rw [abs_of_neg h0] at hw1
          rw [le_abs]; right; linarith
      have hzim' : |z.im| ≤ |t| + 1 := by
        have := abs_sub_abs_le_abs_sub z.im t
        have : |z.im - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have h1 := hstrip z (by linarith) (by linarith) hzim
      have h2 : 2 * 11 * (|t| + 3) ≤ Real.exp M * ‖riemannZeta s₁‖ := by
        rw [hexpM]
        have h3 : (0 : ℝ) ≤ 2 * 11 * (|t| + 3) := by positivity
        calc 2 * 11 * (|t| + 3) ≤ 2 * 11 * (|t| + 3) * ((1 + 16 * ℓ) * ‖riemannZeta s₁‖) :=
              le_mul_of_one_le_right h3 hLs₁low
          _ ≤ 2 * 11 * (|t| + 3) * (Real.exp (16 * ℓ) * ‖riemannZeta s₁‖) := by gcongr
          _ = _ := by ring
      nlinarith
    have hsub : closedBall s₁ (1 / 2) ⊆ {z : ℂ | z.im ≠ 0} := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have him := (abs_le.mp ((Complex.abs_im_le_norm (z - s₁)).trans hz))
      simp only [sub_im, hs₁im] at him
      show z.im ≠ 0
      intro h0
      rw [h0] at him
      have : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    obtain ⟨S, m, hS, -, happrox⟩ := hland riemannZeta s₁ (1 / 2) M (by norm_num) hM0
      (hanalytic.mono hsub) hLs₁0 hbound
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 48 * (M + 1) / (1 / 2) := ⟨_, rfl⟩
    have hEle : E ≤ 2 * 48 * (4 + 18) * ℓ := by
      have h1 : Real.log (2 * 11) + 17 * ℓ + 1 ≤ (4 + 18) * ℓ := by nlinarith
      calc E = 2 * 48 * (Real.log (2 * 11) + 17 * ℓ + 1) := by rw [hE, hM]; ring
        _ ≤ 2 * 48 * ((4 + 18) * ℓ) := by gcongr
        _ = _ := by ring
    have hE0 : 0 ≤ E := by rw [hE]; positivity
    have hws₁ : w - s₁ = ((w.re - (1 + e) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hs₁re, hs₁im, ht]
    have hwball : w ∈ closedBall s₁ (1 / 2 / 4) := by
      rw [mem_closedBall, dist_eq_norm, hws₁, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      linarith
    have hs₁ball : s₁ ∈ closedBall s₁ (1 / 2 / 4) := mem_closedBall_self (by norm_num)
    have hA1 := happrox s₁ hs₁ball hLs₁0
    rw [← hE] at hA1
    have hA2 := happrox w hwball hL0
    rw [← hE] at hA2
    have hzeros : ∀ u ∈ S, 0 < (w - u).re ∧ (s₁ - u).im = (w - u).im ∧
        k * (s₁ - u).re ≤ (w - u).re ∧ (w - u).re ≤ (s₁ - u).re := by
      intro u hu
      obtain ⟨hu0, hud, -⟩ := hS u hu
      have hre := abs_le.mp ((Complex.abs_re_le_norm (u - s₁)).trans hud)
      have him := abs_le.mp ((Complex.abs_im_le_norm (u - s₁)).trans hud)
      simp only [sub_re, sub_im, hs₁re, hs₁im] at hre him
      have huim : 1 / 2 ≤ |u.im| := by
        rcases le_or_gt 0 t with h0 | h0
        · rw [abs_of_nonneg h0] at hw1
          rw [le_abs]; left; linarith
        · rw [abs_of_neg h0] at hw1
          rw [le_abs]; right; linarith
      have huim' : |u.im| ≤ |t| + 1 := by
        have := abs_sub_abs_le_abs_sub u.im t
        have : |u.im - t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hlogu : Real.log (|u.im| + 3) ≤ 2 * ℓ := by
        rw [hℓ, show (2 : ℝ) * Real.log (|t| + 3) = Real.log ((|t| + 3) ^ 2) by
          rw [Real.log_pow]; norm_num]
        exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
      have hlogu0 : 0 < Real.log (|u.im| + 3) := Real.log_pos (by linarith)
      have hure := hzf u hu0 huim
      have h2q : c₀ / (2 * ℓ) ≤ c₀ / Real.log (|u.im| + 3) :=
        div_le_div_of_nonneg_left hc₀.le hlogu0 hlogu
      have h2q' : c₀ / (2 * ℓ) = 2 * q := by rw [hq]; field_simp; ring
      have hkq : k = q / (e + 2 * q) := by
        rw [hk, hq, he]; field_simp; ring
      simp only [sub_re, sub_im, hs₁re, hs₁im, ht]
      refine ⟨by linarith, trivial, ?_, by linarith⟩
      rw [hkq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show e + 2 * q ≤ 1 + e - u.re by linarith)
        (show 0 ≤ e + q by positivity)]
    have hsum := zinv_sum_le S m s₁ w hk0 hk1 hzeros
    have hs₁log : ‖deriv riemannZeta s₁ / riemannZeta s₁‖ ≤ 16 * ℓ + 1 := by
      calc _ ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s₁.re) :=
            zinv_logDeriv_le hs₁1
        _ ≤ 1 / (s₁.re - 1) + 1 := hΛ _ hs₁1 (by rw [hs₁re]; linarith)
        _ = 16 * ℓ + 1 := by rw [he16ℓ]
    have hX : ‖∑ u ∈ S, (m u : ℂ) / (s₁ - u)‖ ≤ 16 * ℓ + 1 + E := by
      have := norm_sub_norm_le (∑ u ∈ S, (m u : ℂ) / (s₁ - u))
        (deriv riemannZeta s₁ / riemannZeta s₁)
      rw [norm_sub_rev] at this
      linarith
    have hW : ‖deriv riemannZeta w / riemannZeta w‖ ≤
        ‖∑ u ∈ S, (m u : ℂ) / (w - u)‖ + E := by
      have := norm_sub_norm_le (deriv riemannZeta w / riemannZeta w)
        (∑ u ∈ S, (m u : ℂ) / (w - u))
      linarith
    have hBℓ : 16 * ℓ + 1 + E ≤ 2129 * ℓ := by nlinarith
    have hk2 : 0 ≤ 1 + 1 / k := by positivity
    calc ‖deriv riemannZeta w / riemannZeta w‖
        ≤ (1 + 1 / k) * (16 * ℓ + 1 + E) + (16 * ℓ + 1 + E) := by
          have := mul_le_mul_of_nonneg_left hX hk2
          have : E ≤ 16 * ℓ + 1 + E := by nlinarith
          linarith
      _ = (2 + 1 / k) * (16 * ℓ + 1 + E) := by ring
      _ ≤ (2 + 1 / k) * (2129 * ℓ) := by gcongr
      _ = (2 + 1 / k) * 2129 * ℓ := by ring

/-- The explicit constant in `‖1/ζ‖ ≪ log t`. -/
def CZetaInv : ℝ := Real.exp (1700 / cZetaZFR)

private lemma zinv_const_le :
    2 * Real.exp (zinvK * (1 + cZetaZFR / 4)) ≤ CZetaInv := by
  have hc₀ := zinv_c_pos
  have hc₀8 := zinv_c_le
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc 2 * Real.exp (zinvK * (1 + cZetaZFR / 4))
      ≤ Real.exp 1 * Real.exp (zinvK * (1 + cZetaZFR / 4)) := by gcongr
    _ = Real.exp (1 + zinvK * (1 + cZetaZFR / 4)) := by rw [Real.exp_add]
    _ ≤ CZetaInv := by
      rw [CZetaInv]
      apply Real.exp_le_exp.mpr
      rw [zinvK, le_div_iff₀ hc₀]
      have : (1 + (4 + 1 / (4 * cZetaZFR)) * 2129 * (1 + cZetaZFR / 4)) * cZetaZFR =
          cZetaZFR + 2129 * (4 * cZetaZFR + 1 / 4) * (1 + cZetaZFR / 4) := by
        field_simp
      rw [this]
      nlinarith

theorem norm_inv_riemannZeta_le_explicit : ∀ w : ℂ, 1 ≤ |w.im| →
    1 - (cZetaZFR / 4) / Real.log (|w.im| + 3) ≤ w.re → w.re ≤ 3 →
      riemannZeta w ≠ 0 ∧ ‖(riemannZeta w)⁻¹‖ ≤ CZetaInv * Real.log (|w.im| + 3) := by
  have hlog := zinv_logDeriv_log
  have hc0 := zinv_c_pos
  set c := cZetaZFR / 4 with hcdef
  have hc : 0 < c := by positivity
  set KL := zinvK with hKLdef
  have hKL : 0 ≤ KL := by rw [hKLdef, zinvK]; positivity
  have hconst := zinv_const_le
  rw [← hcdef, ← hKLdef] at hconst
  have hX0 : 0 ≤ KL * (1 + c) := by positivity
  have hX1 : 1 ≤ Real.exp (KL * (1 + c)) := Real.one_le_exp hX0
  intro w hw1 hwl hw3
  obtain ⟨hL0, -⟩ := hlog w hw1 hwl hw3
  refine ⟨hL0, ?_⟩
  have hℓ1' : 1 ≤ Real.log (|w.im| + 3) := zinv_one_le_log hw1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hconst (by linarith))
  set t := w.im with ht
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (|t| + 3) := ⟨_, rfl⟩
  rw [← hℓ] at hwl ⊢
  have hℓ1 : 1 ≤ ℓ := hℓ ▸ zinv_one_le_log hw1
  have hℓ0 : 0 < ℓ := by linarith
  have hLw : 0 < ‖riemannZeta w‖ := norm_pos_iff.mpr hL0
  rw [norm_inv]
  rcases le_or_gt (1 + 1 / ℓ) w.re with hbig | hsmall
  · have hre1 : 1 < w.re := by have : 0 < 1 / ℓ := by positivity
                               linarith
    have h := (zinv_inv_le hre1).2
    rw [norm_inv] at h
    have hinv : 1 / (w.re - 1) ≤ ℓ := by
      rw [div_le_iff₀ (by linarith)]
      have : 1 / ℓ * ℓ = 1 := by field_simp
      nlinarith
    nlinarith
  · obtain ⟨b, hb⟩ : ∃ b, b = 1 + 1 / ℓ := ⟨_, rfl⟩
    rw [← hb] at hsmall
    have hb2 : b ≤ 2 := by
      rw [hb]; have : 1 / ℓ ≤ 1 := by rw [div_le_one hℓ0]; exact hℓ1
      linarith
    set g : ℝ → ℂ := fun x => riemannZeta ((x : ℂ) + (t : ℂ) * I) with hg
    have hgw : g w.re = riemannZeta w := by
      simp only [hg, ht]; rw [Complex.re_add_im]
    have hpt : ∀ x : ℝ, ((x : ℂ) + (t : ℂ) * I).re = x ∧ ((x : ℂ) + (t : ℂ) * I).im = t := by
      intro x; simp
    have hderiv : ∀ x : ℝ, HasDerivAt g (deriv riemannZeta ((x : ℂ) + (t : ℂ) * I)) x := by
      intro x
      have hne1 : (x : ℂ) + (t : ℂ) * I ≠ 1 := by
        intro h
        have := congrArg Complex.im h
        rw [(hpt x).2, one_im] at this
        rw [this, abs_zero] at hw1
        linarith
      have h1 := (differentiableAt_riemannZeta hne1).hasDerivAt
      have h2 : HasDerivAt (fun z : ℂ => z + (t : ℂ) * I) 1 (x : ℂ) :=
        (hasDerivAt_id _).add_const _
      have h3 := h1.comp (x : ℂ) h2
      rw [mul_one] at h3
      exact h3.comp_ofReal
    have hcont : ContinuousOn g (Icc w.re b) := fun x _ =>
      (hderiv x).continuousAt.continuousWithinAt
    have hbound : ∀ x ∈ Ico w.re b,
        ‖deriv riemannZeta ((x : ℂ) + (t : ℂ) * I)‖ ≤ (KL * ℓ) * ‖g x‖ + 0 := by
      intro x hx
      obtain ⟨hre, him⟩ := hpt x
      have hcond1 : 1 ≤ |((x : ℂ) + (t : ℂ) * I).im| := by rw [him]; exact hw1
      have hcond2 : 1 - c / Real.log (|((x : ℂ) + (t : ℂ) * I).im| + 3) ≤
          ((x : ℂ) + (t : ℂ) * I).re := by rw [him, hre, ← hℓ]; linarith [hx.1]
      have hcond3 : ((x : ℂ) + (t : ℂ) * I).re ≤ 3 := by rw [hre]; linarith [hx.2]
      obtain ⟨hne, hle⟩ := hlog _ hcond1 hcond2 hcond3
      rw [him, ← hℓ] at hle
      have : deriv riemannZeta ((x : ℂ) + (t : ℂ) * I) =
          (deriv riemannZeta ((x : ℂ) + (t : ℂ) * I) / riemannZeta ((x : ℂ) + (t : ℂ) * I)) *
            g x := by
        simp only [hg]; rw [div_mul_cancel₀ _ hne]
      rw [this, norm_mul, add_zero]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont
      (fun x _ => (hderiv x).hasDerivWithinAt) (le_refl ‖g w.re‖) hbound b
      ⟨hsmall.le, le_refl b⟩
    rw [gronwallBound_ε0, hgw] at hgr
    have hexp : Real.exp (KL * ℓ * (b - w.re)) ≤ Real.exp (KL * (1 + c)) := by
      apply Real.exp_le_exp.mpr
      have h1 : ℓ * (b - w.re) ≤ 1 + c := by
        have : ℓ * (b - w.re) ≤ ℓ * (1 / ℓ + c / ℓ) := by
          apply mul_le_mul_of_nonneg_left _ hℓ0.le; rw [hb]; linarith
        have h2 : ℓ * (1 / ℓ + c / ℓ) = 1 + c := by field_simp
        linarith
      calc KL * ℓ * (b - w.re) = KL * (ℓ * (b - w.re)) := by ring
        _ ≤ KL * (1 + c) := by gcongr
    have hs₁1 : 1 < ((b : ℂ) + (t : ℂ) * I).re := by
      rw [(hpt b).1, hb]; have : 0 < 1 / ℓ := by positivity
      linarith
    obtain ⟨hLs₁0, hLs₁inv⟩ := zinv_inv_le hs₁1
    have hreb : ((b : ℂ) + (t : ℂ) * I).re - 1 = 1 / ℓ := by rw [(hpt b).1, hb]; ring
    rw [norm_inv, hreb, one_div_one_div] at hLs₁inv
    change ‖g b‖⁻¹ ≤ 1 + ℓ at hLs₁inv
    have hLs₁pos : 0 < ‖g b‖ := norm_pos_iff.mpr hLs₁0
    have hlow : 1 ≤ (1 + ℓ) * ‖g b‖ := by
      rw [inv_le_iff_one_le_mul₀ hLs₁pos] at hLs₁inv; linarith
    have h3 : 1 ≤ (1 + ℓ) * Real.exp (KL * (1 + c)) * ‖riemannZeta w‖ := by
      calc 1 ≤ (1 + ℓ) * ‖g b‖ := hlow
        _ ≤ (1 + ℓ) * (‖riemannZeta w‖ * Real.exp (KL * ℓ * (b - w.re))) := by gcongr
        _ ≤ (1 + ℓ) * (‖riemannZeta w‖ * Real.exp (KL * (1 + c))) := by gcongr
        _ = _ := by ring
    rw [inv_le_iff_one_le_mul₀ hLw]
    calc 1 ≤ (1 + ℓ) * Real.exp (KL * (1 + c)) * ‖riemannZeta w‖ := h3
      _ ≤ 2 * Real.exp (KL * (1 + c)) * ℓ * ‖riemannZeta w‖ := by
          have : (1 + ℓ) * Real.exp (KL * (1 + c)) ≤ 2 * Real.exp (KL * (1 + c)) * ℓ := by
            nlinarith
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := by ring

theorem riemannZeta_ne_zero_low_explicit : ∀ w : ℂ, 9 / 10 ≤ w.re → |w.im| ≤ 1 / 2 → w ≠ 1 →
    riemannZeta w ≠ 0 := by
  intro w hre him hw1
  rw [riemannZeta_eq_inv_sub_mul hw1]
  exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hw1)) (riemannZeta₁_ne_zero_low w hre him)

end RiemannLab
