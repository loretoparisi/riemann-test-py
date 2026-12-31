import RiemannLab.LandauMellin

/-!
# Landau's theorem, one-sided *lower* partial-sum (Mellin) form

Mirror of `ne_zero_of_partialSum_le` (`LandauMellin.lean`) for a one-sided **lower** bound.
Let `a ≥ 0` with partial sums `S(n) = Σ_{1 ≤ k ≤ n} a k` satisfying `S(n) ≥ n - C n^β` for all
`n ≥ 1` (`0 < β < 1`, `C ≥ 0`) and the Chebyshev-type upper bound `S(n) ≤ K n`, and suppose
`LSeries a = 1/(s-1) - E'/E` on `Re s > 1`, for some `E` holomorphic on `Re s > β` and nonzero on
the real ray `(β, ∞)`. Then `E` has no zeros on `Re s > β` (`ne_zero_of_partialSum_ge`).

**Proof.** The defect `T(n) = S(n) - n + C n^β` is `≥ 0` (and `T(n) ≤ (K + C) n`). Its Dirichlet
series `D(s) = Σ T(n) n^{-1-s}` has nonnegative coefficients, and on `Re s > 1`
`D(s) = LSeries a s / s + R(s) - ζ(s) + C ζ(s+1-β)` with `R(s) = Σ S(n) g_n(s)` holomorphic on
`Re s > 0` (`MellinKernels.lean`; this is where `S(n) ≤ K n` is used). Hence `E · D` continues to
`Re s > β`, and `D = (E·D)/E` near the real ray, so Landau's theorem (`LandauNonneg.lean`) gives
absolute convergence of `D` on `Re s > β`. Partial summation then gives
`LSeries a s = 1/(s-1) + G(s)` with `G = (ζ - 1/(s-1)) - C Σ n^β w_n + Σ T(n) w_n` holomorphic on
`Re s > β`, so `E' + G E = 0` there and `E` is zero-free (`LogDerivZeroFree.lean`).

**Honesty label.** Classical (Landau 1905; the lower-bound form underlies E. Schmidt's 1903
`Ω₋` theorem), newly formalised here, discrete Abel-summation version. The one-sided bound is an
input, not proved. See `OmegaPsiLower.lean` for the unconditional application to `ψ`.
-/

open Complex Set Filter Topology
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open MellinKernels

/-- **Landau's theorem, one-sided lower partial-sum (Mellin) form.**
Let `a ≥ 0` with partial sums `S(n) = Σ_{k ≤ n} a k ≥ n - C n^β` for all `n ≥ 1`
(`0 < β < 1`, `C ≥ 0`) and `S(n) ≤ K n` for all `n` (a Chebyshev-type upper bound). Let `E` be
holomorphic on `Re s > β`, nonzero on the real ray `(β, ∞)`, with
`E(s) · LSeries a s = E(s)/(s-1) - E'(s)` on `Re s > 1`. Then `E` has no zeros on `Re s > β`. -/
theorem ne_zero_of_partialSum_ge {a : ℕ → ℂ} (ha : 0 ≤ a) {β C : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hC : 0 ≤ C) (hS : ∀ n : ℕ, 1 ≤ n → (n : ℝ) - C * (n : ℝ) ^ β ≤ (S a n).re)
    {K : ℝ} (hK : ∀ n : ℕ, (S a n).re ≤ K * n)
    {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E {s | β < s.re})
    (hreal : ∀ x : ℝ, β < x → E x ≠ 0)
    (hlog : ∀ s : ℂ, 1 < s.re → E s * LSeries a s = E s / (s - 1) - deriv E s) :
    ∀ s : ℂ, β < s.re → E s ≠ 0 := by
  have hΩo : IsOpen {s : ℂ | β < s.re} := isOpen_lt continuous_const continuous_re
  -- partial sums are real and nonnegative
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
  have hK0 : 0 ≤ K := by simpa using (hSre0 1).trans (hK 1)
  have hSnorm : ∀ n : ℕ, ‖S a n‖ ≤ K * n := by
    intro n
    rw [hSre n, Complex.norm_real, Real.norm_of_nonneg (hSre0 n)]
    exact hK n
  -- the nonnegative defect `T(n) = S(n) - n + C n^β`
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, ∀ n, T n = (S a n).re - n + C * (n : ℝ) ^ β := ⟨_, fun _ => rfl⟩
  have hT0 : T 0 = 0 := by simp [hT, hS0, Real.zero_rpow hβ0.ne']
  have hTnn : ∀ n, 0 ≤ T n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hT0]
    · rw [hT]; linarith [hS n hn]
  have hTle : ∀ n : ℕ, T n ≤ (K + C) * n := by
    intro n; rw [hT]
    have h1 := mul_le_mul_of_nonneg_left (hpow n) hC
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [hK n]
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, ∀ n, d n = ((T n / n : ℝ) : ℂ) := ⟨_, fun _ => rfl⟩
  have hdnn : 0 ≤ d := fun n => by
    rw [hd, Pi.zero_apply]
    exact Complex.zero_le_real.mpr (div_nonneg (hTnn n) (Nat.cast_nonneg n))
  have hdfin : LSeries.abscissaOfAbsConv d ≤ 1 := by
    have := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (f := d) (x := 0)
      ⟨K + C, fun n hn => by
        have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        rw [hd, Complex.norm_real, Real.rpow_zero, mul_one]
        rw [Real.norm_of_nonneg (div_nonneg (hTnn n) hn'.le), div_le_iff₀ hn']
        exact hTle n⟩
    simpa using this
  -- the remainder `R(s) = Σ S(n) g_n(s)`
  obtain ⟨R, hR⟩ : ∃ R : ℂ → ℂ, R = fun s => ∑' n, S a n * MellinKernels.g n s := ⟨_, rfl⟩
  have hRd : DifferentiableOn ℂ R {s | 0 < s.re} := hR ▸ differentiableOn_tsum_g hS0 hSnorm
  obtain ⟨Z₀, hZ₀d, hZ₀⟩ := exists_riemannZeta_sub_pole
  have hζshift : DifferentiableOn ℂ (fun s => riemannZeta (s + 1 - β)) {s : ℂ | β < s.re} := by
    intro s hs
    have hs' : s + 1 - β ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      have hsβ : β < s.re := hs
      linarith
    exact ((differentiableAt_riemannZeta hs').comp s
      (((differentiableAt_id.add_const 1).sub_const (β : ℂ)))).differentiableWithinAt
  have hs0 : ∀ s ∈ {s : ℂ | β < s.re}, s ≠ 0 := by
    intro s hs h
    have hsβ : β < s.re := hs
    rw [h, zero_re] at hsβ; linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, Q = fun s =>
      E s * (R s - Z₀ s - 1 / s + C * riemannZeta (s + 1 - β)) - deriv E s / s := ⟨_, rfl⟩
  have hQd : DifferentiableOn ℂ Q {s | β < s.re} := by
    rw [hQ]
    have hinv : DifferentiableOn ℂ (fun s : ℂ => 1 / s) {s : ℂ | β < s.re} :=
      (differentiableOn_const 1).div differentiableOn_id hs0
    refine (hE.mul ((((hRd.mono ?_).sub (hZ₀d.differentiableOn)).sub hinv).add
      ((differentiableOn_const _).mul hζshift))).sub
      ((hE.deriv hΩo).div differentiableOn_id hs0)
    intro s (hs : β < s.re); show 0 < s.re; linarith
  -- the identity `E · LSeries d = Q` on `Re s > 1`
  have hrel : ∀ s : ℂ, 1 < s.re → E s * LSeries d s = Q s := by
    intro s hs
    have hsβ : β < s.re := by linarith
    have hsne : s ≠ 0 := hs0 s hsβ
    have hs1 : s - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hsb : 1 < (s + 1 - β).re := by simp; linarith
    have hsbne : s + 1 - (β : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    -- termwise identity
    have hterm : ∀ n : ℕ, LSeries.term d s n = S a n * (n : ℂ) ^ (-(s + 1)) - 1 / (n : ℂ) ^ s +
        C * (1 / (n : ℂ) ^ (s + 1 - β)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [LSeries.term_def, hS0, zero_cpow hsne, zero_cpow hsbne]
      · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [LSeries.term_def, ite_eq_right hn.ne', hd, hT]
        have hcast : (((S a n).re - (n : ℝ) + C * (n : ℝ) ^ β) / n : ℝ) =
            (S a n - (n : ℂ) + C * (n : ℂ) ^ (β : ℂ)) / n := by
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
        ((Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).mul_left K) ?_
      intro n
      rw [norm_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hS0]
        exact mul_nonneg hK0 (Real.rpow_nonneg le_rfl _)
      · rw [Complex.norm_natCast_cpow_of_pos hn]
        have hnr : (0 : ℝ) < n := by exact_mod_cast hn
        calc ‖S a n‖ * (n : ℝ) ^ (-(s + 1)).re ≤ K * n * (n : ℝ) ^ (-(s + 1)).re :=
              mul_le_mul_of_nonneg_right (hSnorm n) (Real.rpow_nonneg hnr.le _)
          _ = K * (n : ℝ) ^ (-s.re) := by
              rw [mul_assoc]; congr 1
              rw [show (-(s + 1)).re = -s.re - 1 by simp; ring, Real.rpow_sub hnr, Real.rpow_one]
              field_simp
    have hLd : LSeries d s = (LSeries a s / s + R s) - riemannZeta s +
        C * riemannZeta (s + 1 - β) := by
      rw [LSeries, tsum_congr hterm, Summable.tsum_add (hD.sub hA) (hB.mul_left (C : ℂ)),
        Summable.tsum_sub hD hA, tsum_mul_left, ← zeta_eq_tsum_one_div_nat_cpow hs,
        ← zeta_eq_tsum_one_div_nat_cpow hsb, tsum_S_mul_cpow_eq hSnorm hs (LSeriesSummable_of_nonneg_of_S_le ha hSnorm hs), hR]
    have hζ := hZ₀ s (fun h => hs1 (by rw [h, sub_self]))
    have key : 1 / (s - 1) / s - 1 / (s - 1) + 1 / s = 0 := by
      field_simp; ring
    rw [hLd, hζ, hQ]
    linear_combination (1 / s) * hlog s hs + E s * key
  have hrelW := mul_LSeries_eq_of_rel hdfin hE hQd hrel
  -- Landau
  have hUo : IsOpen ({s : ℂ | β < s.re} ∩ E ⁻¹' {0}ᶜ) := hE.continuousOn.isOpen_inter_preimage hΩo isOpen_compl_singleton
  have hray : ∀ x : ℝ, β < x → (x : ℂ) ∈ {s : ℂ | β < s.re} ∩ E ⁻¹' {0}ᶜ := fun x hx =>
    ⟨show β < (x : ℂ).re by simpa using hx, hreal x hx⟩
  have hdβ : LSeries.abscissaOfAbsConv d ≤ β := by
    refine LSeries.abscissaOfAbsConv_le_of_real_ray hdnn hUo hray
      (f := fun s => Q s / E s) ((hQd.mono inter_subset_left).div
        (hE.mono inter_subset_left) fun s hs => hs.2) ?_ (lt_of_le_of_lt hdfin (EReal.coe_lt_top _))
    intro s hs hsc
    show Q s / E s = _
    rw [← hrelW s hs.1 hsc, mul_div_cancel_left₀ _ hs.2]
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
      rw [ite_eq_right hn.ne', hd, Complex.norm_real, Complex.norm_real,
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
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun s => Z₀ s - C * H s + Φ s := ⟨_, rfl⟩
  have hGd : DifferentiableOn ℂ G {s | β < s.re} := by
    rw [hG]; exact (hZ₀d.differentiableOn.sub ((differentiableOn_const _).mul hHd)).add hΦd
  -- `LSeries a = 1/(s-1) + G` on `Re s > 1` (partial summation)
  have hS1 : ∀ n, S (1 : ℕ → ℂ) n = n := by intro n; simp [S]
  have hLa : ∀ s : ℂ, 1 < s.re → LSeries a s = 1 / (s - 1) + G s := by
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
    have hsplit : ∀ n, S a n * MellinKernels.w n s = (n : ℂ) * MellinKernels.w n s -
        C * ((((n : ℝ) ^ β : ℝ) : ℂ) * MellinKernels.w n s) +
        ((T n : ℝ) : ℂ) * MellinKernels.w n s := by
      intro n
      rw [hSre n, hT]; push_cast; ring
    have hzeta : riemannZeta s = ∑' n : ℕ, (n : ℂ) * MellinKernels.w n s := by
      rw [← LSeries_one_eq_riemannZeta hs,
        LSeries_eq_tsum_S_mul_w (b := 1) (K := 1) (fun n => by simp [hS1]) hs
        (LSeriesSummable_of_nonneg_of_S_le (fun n => by simp) (K := 1) (fun n => by simp [hS1]) hs)]
      simp [hS1]
    rw [LSeries_eq_tsum_S_mul_w hSnorm hs (LSeriesSummable_of_nonneg_of_S_le ha hSnorm hs), tsum_congr hsplit, Summable.tsum_add (h1.sub (h2.mul_left (C : ℂ))) h3,
      Summable.tsum_sub h1 (h2.mul_left (C : ℂ)), tsum_mul_left, ← hzeta, hZ₀ s hs1, hG, hH, hΦ]
    ring
  -- `E' + G E = 0` on `Re s > β`
  have hF : DifferentiableOn ℂ (fun s => deriv E s + G s * E s) {s | β < s.re} :=
    (hE.deriv hΩo).add (hGd.mul hE)
  have hF0 : Set.EqOn (fun s => deriv E s + G s * E s) 0 {s | β < s.re} := by
    refine (hF.analyticOnNhd hΩo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_re_gt β).isPreconnected (z₀ := 2) (by show β < (2 : ℂ).re; simp; linarith) ?_
    have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show 1 < (2 : ℂ).re by simp)] with s hs
    have h := hlog s hs
    rw [hLa s hs] at h
    show deriv E s + G s * E s = 0
    linear_combination h
  have hE2 : E 2 ≠ 0 := by
    have := hreal 2 (by linarith)
    simpa using this
  exact ne_zero_of_deriv_add_mul_eq_zero_halfPlane hE hGd (fun s hs => hF0 hs)
    (z₀ := 2) (by simp; linarith) hE2

end RiemannLab
