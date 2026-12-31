import RiemannLab.LandauMellin

/-!
# The defect series of a one-sided partial-sum bound

Shared machinery for the pole variant of the one-sided Mellin form of Landau's theorem
(`LandauMellinPoles.lean`), extracted from the proof of `ne_zero_of_partialSum_le`
(`LandauMellin.lean`).

Let `a ≥ 0` with `S(n) = Σ_{k ≤ n} a k ≤ n + C n^β` for `n ≥ 1` (`0 < β < 1`, `C ≥ 0`). The defect
`T(n) = n + C n^β - S(n) ≥ 0` defines the nonnegative Dirichlet series `D = LSeries d`,
`d n = T(n)/n`, and (`defect_setup`):

* `abscissaOfAbsConv d ≤ 1`;
* on `Re s > 1`, `D(s) = ζ(s) + C ζ(s+1-β) - (LSeries a s / s + R s)`, with `R` holomorphic on
  `Re s > 0`;
* if `abscissaOfAbsConv d ≤ β`, then `LSeries a = 1/(s-1) + G` on `Re s > 1` with `G`
  holomorphic on `Re s > β`.
-/

open Complex Set Filter Topology
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open MellinKernels

theorem defect_setup {a : ℕ → ℂ} (ha : 0 ≤ a) {β C : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hC : 0 ≤ C) (hS : ∀ n : ℕ, 1 ≤ n → (S a n).re ≤ n + C * (n : ℝ) ^ β) :
    ∃ d : ℕ → ℂ, 0 ≤ d ∧ LSeries.abscissaOfAbsConv d ≤ 1 ∧
      (∃ R : ℂ → ℂ, DifferentiableOn ℂ R {s | 0 < s.re} ∧
        ∀ s : ℂ, 1 < s.re → LSeries d s =
          riemannZeta s + C * riemannZeta (s + 1 - β) - (LSeries a s / s + R s)) ∧
      (LSeries.abscissaOfAbsConv d ≤ β → ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | β < s.re} ∧
        ∀ s : ℂ, 1 < s.re → LSeries a s = 1 / (s - 1) + G s) := by
  have hSnn : ∀ n, 0 ≤ S a n := fun n => Finset.sum_nonneg fun k _ => ha k
  have hSre : ∀ n, S a n = ((S a n).re : ℂ) := fun n =>
    (Complex.ext rfl (by simp [(Complex.nonneg_iff.mp (hSnn n)).2.symm]))
  have hSre0 : ∀ n, 0 ≤ (S a n).re := fun n => (Complex.nonneg_iff.mp (hSnn n)).1
  have hS0 : S a 0 = 0 := by simp [S]
  have hpow : ∀ n : ℕ, (n : ℝ) ^ β ≤ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hβ0.ne']
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simpa using Real.rpow_le_rpow_of_exponent_le h1 hβ1.le
  have hSle : ∀ n : ℕ, (S a n).re ≤ (1 + C) * n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hS0]
    · nlinarith [hS n hn, hpow n]
  have hSnorm : ∀ n : ℕ, ‖S a n‖ ≤ (1 + C) * n := by
    intro n
    rw [hSre n, Complex.norm_real, Real.norm_of_nonneg (hSre0 n)]
    exact hSle n
  -- the nonnegative defect `T(n) = n + C n^β - S(n)`
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, ∀ n, T n = n + C * (n : ℝ) ^ β - (S a n).re := ⟨_, fun _ => rfl⟩
  have hT0 : T 0 = 0 := by simp [hT, hS0, Real.zero_rpow hβ0.ne']
  have hTnn : ∀ n, 0 ≤ T n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hT0]
    · rw [hT]; linarith [hS n hn]
  have hTle : ∀ n : ℕ, T n ≤ (1 + C) * n := by
    intro n; rw [hT]; nlinarith [hSre0 n, hpow n]
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, ∀ n, d n = ((T n / n : ℝ) : ℂ) := ⟨_, fun _ => rfl⟩
  have hdnn : 0 ≤ d := fun n => by
    rw [hd, Pi.zero_apply]
    exact Complex.zero_le_real.mpr (div_nonneg (hTnn n) (Nat.cast_nonneg n))
  have hdfin : LSeries.abscissaOfAbsConv d ≤ 1 := by
    have := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (f := d) (x := 0)
      ⟨1 + C, fun n hn => by
        have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        rw [hd, Complex.norm_real, Real.rpow_zero, mul_one]
        rw [Real.norm_of_nonneg (div_nonneg (hTnn n) hn'.le), div_le_iff₀ hn']
        exact hTle n⟩
    simpa using this
  -- the remainder `R(s) = Σ S(n) g_n(s)`
  obtain ⟨R, hR⟩ : ∃ R : ℂ → ℂ, R = fun s => ∑' n, S a n * MellinKernels.g n s := ⟨_, rfl⟩
  have hRd : DifferentiableOn ℂ R {s | 0 < s.re} := hR ▸ differentiableOn_tsum_g hS0 hSnorm
  obtain ⟨Z₀, hZ₀d, hZ₀⟩ := exists_riemannZeta_sub_pole
  have hLd : ∀ s : ℂ, 1 < s.re → LSeries d s = riemannZeta s + C * riemannZeta (s + 1 - β) -
      (LSeries a s / s + R s) := by
    intro s hs
    have hsne : s ≠ 0 := by
      intro h; rw [h, zero_re] at hs; linarith
    have hsb : 1 < (s + 1 - β).re := by simp; linarith
    have hsbne : s + 1 - (β : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    -- termwise identity
    have hterm : ∀ n : ℕ, LSeries.term d s n = 1 / (n : ℂ) ^ s +
        C * (1 / (n : ℂ) ^ (s + 1 - β)) - S a n * (n : ℂ) ^ (-(s + 1)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [LSeries.term_def, hS0, zero_cpow hsne, zero_cpow hsbne]
      · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [LSeries.term_def, if_neg hn.ne', hd, hT]
        have hcast : (((n : ℝ) + C * (n : ℝ) ^ β - (S a n).re) / n : ℝ) =
            ((n : ℂ) + C * (n : ℂ) ^ (β : ℂ) - S a n) / n := by
          push_cast
          rw [← hSre n, Complex.ofReal_cpow (Nat.cast_nonneg n)]
          push_cast; ring
        rw [hcast, cpow_neg, cpow_add _ _ hn0, cpow_sub _ _ hn0, cpow_add _ _ hn0, cpow_one]
        have h1 : (n : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn0)
        have h2 : (n : ℂ) ^ (β : ℂ) ≠ 0 := by
          exact cpow_ne_zero_iff.mpr (Or.inl hn0)
        field_simp
    have hA : Summable fun n : ℕ => 1 / (n : ℂ) ^ s := summable_one_div_nat_cpow.mpr hs
    have hB : Summable fun n : ℕ => 1 / (n : ℂ) ^ (s + 1 - β) :=
      summable_one_div_nat_cpow.mpr hsb
    have hD : Summable fun n : ℕ => S a n * (n : ℂ) ^ (-(s + 1)) := by
      refine Summable.of_norm_bounded
        ((Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).mul_left (1 + C)) ?_
      intro n
      rw [norm_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hS0]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg le_rfl _)
      · rw [Complex.norm_natCast_cpow_of_pos hn]
        have hnr : (0 : ℝ) < n := by exact_mod_cast hn
        calc ‖S a n‖ * (n : ℝ) ^ (-(s + 1)).re ≤ (1 + C) * n * (n : ℝ) ^ (-(s + 1)).re :=
              mul_le_mul_of_nonneg_right (hSnorm n) (Real.rpow_nonneg hnr.le _)
          _ = (1 + C) * (n : ℝ) ^ (-s.re) := by
              rw [mul_assoc]; congr 1
              rw [show (-(s + 1)).re = -s.re - 1 by simp; ring, Real.rpow_sub hnr, Real.rpow_one]
              field_simp
    have hLd : LSeries d s = riemannZeta s + C * riemannZeta (s + 1 - β) -
        (LSeries a s / s + R s) := by
      rw [LSeries, tsum_congr hterm, Summable.tsum_sub (hA.add (hB.mul_left (C : ℂ))) hD, Summable.tsum_add hA
        (hB.mul_left (C : ℂ)), tsum_mul_left, ← zeta_eq_tsum_one_div_nat_cpow hs,
        ← zeta_eq_tsum_one_div_nat_cpow hsb, tsum_S_mul_cpow_eq hSnorm hs (LSeriesSummable_of_nonneg_of_S_le ha hSnorm hs), hR]
    exact hLd
  refine ⟨d, hdnn, hdfin, ⟨R, hRd, hLd⟩, fun hdβ => ?_⟩
  -- summability of the defect series on `Re s > β`
  have hsumT : ∀ σ : ℝ, β < σ → Summable fun n : ℕ => ‖((T n : ℝ) : ℂ)‖ * (n : ℝ) ^ (-σ - 1) := by
    intro σ hσ
    have hL : LSeriesSummable d σ :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (lt_of_le_of_lt hdβ (by simpa using hσ))
    refine (summable_norm_iff.mpr hL).congr fun n => ?_
    rw [LSeries.norm_term_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hT0]
    · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      rw [if_neg hn.ne', hd, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (hTnn n) hnr.le), Real.norm_of_nonneg (hTnn n),
        ofReal_re, Real.rpow_sub hnr, Real.rpow_one, Real.rpow_neg hnr.le]
      field_simp
  have hsumH : ∀ σ : ℝ, β < σ →
      Summable fun n : ℕ => ‖(((n : ℝ) ^ β : ℝ) : ℂ)‖ * (n : ℝ) ^ (-σ - 1) := by
    intro σ hσ
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_nat_rpow.mpr (by linarith : β - σ - 1 < -1))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hβ0.ne']
      exact Real.rpow_nonneg le_rfl _
    · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnr.le _), ← Real.rpow_add hnr]
      apply le_of_eq; congr 1; ring
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ, Φ = fun s => ∑' n : ℕ, ((T n : ℝ) : ℂ) * MellinKernels.w n s :=
    ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, H = fun s => ∑' n : ℕ, (((n : ℝ) ^ β : ℝ) : ℂ) * MellinKernels.w n s :=
    ⟨_, rfl⟩
  have hΦd : DifferentiableOn ℂ Φ {s | β < s.re} :=
    hΦ ▸ differentiableOn_tsum_w (by simp [hT0]) hβ0.le hsumT
  have hHd : DifferentiableOn ℂ H {s | β < s.re} :=
    hH ▸ differentiableOn_tsum_w (by simp [Real.zero_rpow hβ0.ne']) hβ0.le hsumH
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun s => Z₀ s + C * H s - Φ s := ⟨_, rfl⟩
  have hGd : DifferentiableOn ℂ G {s | β < s.re} := by
    rw [hG]; exact (hZ₀d.differentiableOn.add ((differentiableOn_const _).mul hHd)).sub hΦd
  -- `LSeries a = 1/(s-1) + G` on `Re s > 1` (partial summation)
  have hS1 : ∀ n, S (1 : ℕ → ℂ) n = n := by intro n; simp [S]
  refine ⟨G, hGd, ?_⟩
  intro s hs
  have hs0' : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hwb : ∀ (c : ℕ → ℂ), c 0 = 0 → Summable (fun n : ℕ => ‖c n‖ * (n : ℝ) ^ (-s.re - 1)) →
      Summable fun n => c n * MellinKernels.w n s := by
    intro c hc0 hc
    refine Summable.of_norm_bounded (hc.mul_left ‖s‖) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc0]
    · rw [norm_mul]
      calc ‖c n‖ * ‖MellinKernels.w n s‖ ≤ ‖c n‖ * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) :=
            mul_le_mul_of_nonneg_left (norm_w_le hn hs0') (norm_nonneg _)
        _ = ‖s‖ * (‖c n‖ * (n : ℝ) ^ (-s.re - 1)) := by ring
  have h1 : Summable fun n : ℕ => (n : ℂ) * MellinKernels.w n s := by
    simpa [hS1] using summable_S_mul_w (b := 1) (K := 1) (fun n => by simp [hS1]) hs
  have h2 := hwb _ (by simp [Real.zero_rpow hβ0.ne']) (hsumH s.re (by linarith))
  have h3 := hwb _ (by simp [hT0]) (hsumT s.re (by linarith))
  have hsplit : ∀ n, S a n * MellinKernels.w n s = (n : ℂ) * MellinKernels.w n s +
      C * ((((n : ℝ) ^ β : ℝ) : ℂ) * MellinKernels.w n s) -
      ((T n : ℝ) : ℂ) * MellinKernels.w n s := by
    intro n
    rw [hSre n, hT]; push_cast; ring
  have hzeta : riemannZeta s = ∑' n : ℕ, (n : ℂ) * MellinKernels.w n s := by
    rw [← LSeries_one_eq_riemannZeta hs,
      LSeries_eq_tsum_S_mul_w (b := 1) (K := 1) (fun n => by simp [hS1]) hs
      (LSeriesSummable_of_nonneg_of_S_le (fun n => by simp) (K := 1) (fun n => by simp [hS1]) hs)]
    simp [hS1]
  rw [LSeries_eq_tsum_S_mul_w hSnorm hs (LSeriesSummable_of_nonneg_of_S_le ha hSnorm hs), tsum_congr hsplit, Summable.tsum_sub (h1.add (h2.mul_left (C : ℂ))) h3,
    Summable.tsum_add h1 (h2.mul_left (C : ℂ)), tsum_mul_left, ← hzeta, hZ₀ s hs1, hG, hH, hΦ]
  ring

end RiemannLab
