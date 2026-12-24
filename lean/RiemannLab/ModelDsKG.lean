import RiemannLab.ModelDsK2
import RiemannLab.MeasMixSys

/-!
# `O(1/k)` bounds on the discrete twin of `x^{-s}(1 - e^{-x})^K`, `K ≥ 2`, `0 < Re s < 1`

For the mixture `dsMixK2` (`ModelDsK2.lean`), with `q(u) = (1-u)/(1+u)`:

* `G(k+1) - G(k) = ∫ ρ(u) q(u)^k (q(u) - 1) du`. On `(0, 1]`, `|q - 1| ≤ 2u`, `0 ≤ q^k ≤ e^{-2ku}`
  and `|ρ(u)| ≤ C u^{Re s - 1}`, so the part is `≤ C Γ(Re s + 1) (2k)^{-Re s - 1}`. On `(1, ∞)`,
  `|q| ≤ 1`, `|q|^k ≤ (u+1)/(2k)` (from `e^{-y} ≤ 1/y` and `|q| ≤ e^{-2/(u+1)}`) and
  `|ρ(u)| ≤ C u^{Re s - 3}` for `u ≥ 2K`, so the part is `O(1/k)`.
* `G(k) - f(2k) = ∫ ρ(u) (q(u)^k - e^{-2ku}) du`. On `(0, 1]`, `0 ≤ q ≤ e^{-2u}` and
  `|e^{-2u} - q| ≤ C u³`, so `|q^k - e^{-2ku}| ≤ k C u³ e^{-2(k-1)u}` and the part is
  `O(k^{-Re s - 2})`. On `(1, ∞)`, `|q^k - e^{-2ku}| ≤ |q|^k + e^{-2ku}` with
  `e^{-2ku} ≤ 1/(2ku) ≤ 1/(2k)`, and the bounds above give `O(1/k)` for `Re s < 1`.

**Proved here (no `sorry`).** `dsMixK2_G_succ_sub_le`, `dsMixK2_G_sub_f_le`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace RiemannLab

/-! ### Real kernel bounds -/

/-- `t e^{-t} ≤ 1`. -/
private lemma dsKG_mul_exp_neg_le (t : ℝ) : t * Real.exp (-t) ≤ 1 := by
  have h1 := Real.add_one_le_exp t
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-t)]

/-- `t² e^{-t} ≤ 2` for `t ≥ 0`. -/
private lemma dsKG_sq_mul_exp_neg_le {t : ℝ} (ht : 0 ≤ t) : t ^ 2 * Real.exp (-t) ≤ 2 := by
  have h1 := Real.quadratic_le_exp_of_nonneg ht
  have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-t)
  nlinarith [mul_le_mul_of_nonneg_right h1 h3.le, sq_nonneg t]

/-- For `u ≥ 1`: `|q(u)|^k · 2k ≤ u + 1`. -/
private lemma dsKG_abs_qOf_pow_large {u : ℝ} (hu : 1 ≤ u) (k : ℕ) :
    |qOf u| ^ k * (2 * k) ≤ u + 1 := by
  have hu1 : 0 < u + 1 := by linarith
  have hq0 : qOf u ≤ 0 := by
    rw [qOf]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hp : |qOf u| = -(2 / (u + 1)) + 1 := by
    rw [abs_of_nonpos hq0, qOf]; field_simp; ring
  have hpe : |qOf u| ≤ Real.exp (-(2 / (u + 1))) := hp ▸ Real.add_one_le_exp _
  have hpk : |qOf u| ^ k ≤ Real.exp (-(2 / (u + 1))) ^ k :=
    pow_le_pow_left₀ (abs_nonneg _) hpe k
  have he : Real.exp (-(2 / (u + 1))) ^ k = Real.exp (-(2 * k / (u + 1))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 := dsKG_mul_exp_neg_le (2 * k / (u + 1))
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  calc |qOf u| ^ k * (2 * k) ≤ Real.exp (-(2 * k / (u + 1))) * (2 * k) := by
        rw [← he]; gcongr
    _ = (2 * k / (u + 1) * Real.exp (-(2 * k / (u + 1)))) * (u + 1) := by
        field_simp
    _ ≤ 1 * (u + 1) := by gcongr
    _ = u + 1 := one_mul _

private lemma dsKG_abs_qOf_le_one {u : ℝ} (hu : 0 ≤ u) : |qOf u| ≤ 1 := by
  rw [abs_le, qOf]; constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith

/-- `|q^k (q - 1)| · k ≤ 2 (u + 1)`. -/
private lemma dsKG_incr_le {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : 1 ≤ k) :
    |qOf u ^ k * (qOf u - 1)| * k ≤ 2 * (u + 1) := by
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  rw [abs_mul, abs_pow]
  rcases le_or_gt u 1 with hu1 | hu1
  · have hq0 := qOf_nonneg hu.le hu1
    have hqe := qOf_le_exp hu.le hu1
    have h1 := one_sub_qOf_le hu.le
    have hq1 := qOf_le_one hu.le
    have hqk : |qOf u| ^ k ≤ Real.exp (-(k * u)) := by
      rw [abs_of_nonneg hq0, show -((k : ℝ) * u) = k * (-u) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ hq0 hqe k
    have hd : |qOf u - 1| ≤ 2 * u := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact h1
    have h3 := dsKG_mul_exp_neg_le (k * u)
    calc |qOf u| ^ k * |qOf u - 1| * k ≤ Real.exp (-(k * u)) * (2 * u) * k := by gcongr
      _ = 2 * (k * u * Real.exp (-(k * u))) := by ring
      _ ≤ 2 * 1 := by gcongr
      _ ≤ 2 * (u + 1) := by linarith
  · have h1 := dsKG_abs_qOf_pow_large hu1.le k
    have hq0 : qOf u ≤ 0 := by
      rw [qOf]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hqm : -1 ≤ qOf u := by rw [qOf, le_div_iff₀ (by linarith)]; linarith
    have hd : |qOf u - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    calc |qOf u| ^ k * |qOf u - 1| * k ≤ |qOf u| ^ k * 2 * k := by gcongr
      _ = |qOf u| ^ k * (2 * k) := by ring
      _ ≤ u + 1 := h1
      _ ≤ 2 * (u + 1) := by linarith

/-- `|q^k - e^{-2ku}| · k ≤ 6 (u + 1)`. -/
private lemma dsKG_diff_le {u : ℝ} (hu : 0 < u) {k : ℕ} (hk : 1 ≤ k) :
    |qOf u ^ k - Real.exp (-(u * (2 * k)))| * k ≤ 6 * (u + 1) := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hk0 := hkpos.le
  rcases le_or_gt u 1 with hu1 | hu1
  · have hq0 := qOf_nonneg hu.le hu1
    have hqe := qOf_le_exp hu.le hu1
    have hqk : qOf u ^ k ≤ Real.exp (-(k * u)) := by
      rw [show -((k : ℝ) * u) = k * (-u) by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ hq0 hqe k
    have hE0 : 0 ≤ Real.exp (-(u * (2 * k))) := (Real.exp_pos _).le
    have hEk : Real.exp (-(u * (2 * k))) ≤ Real.exp (-(k * u)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hq0k : 0 ≤ qOf u ^ k := pow_nonneg hq0 k
    rcases le_or_gt u (1 / 4) with hb4 | hb4
    · set E := Real.exp (-(2 * u)) with hEdef
      have hE : Real.exp (-(u * (2 * k))) = E ^ k := by
        rw [show -(u * (2 * k)) = k * (-(2 * u)) by ring, Real.exp_nat_mul]
      have hEe : E ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
      have hmax : max |qOf u| |E| ≤ Real.exp (-u) := by
        rw [abs_of_nonneg hq0, abs_of_pos (Real.exp_pos _)]; exact max_le hqe hEe
      have hpow : max |qOf u| |E| ^ (k - 1) ≤ 3 * Real.exp (-(k * u)) := by
        refine (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax (k - 1)).trans ?_
        rw [← Real.exp_nat_mul]
        have : Real.exp (((k - 1 : ℕ) : ℝ) * -u) = Real.exp (-(k * u)) * Real.exp u := by
          rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hk]; push_cast; ring
        rw [this]
        have : Real.exp u ≤ 3 := by
          have := Real.exp_one_lt_d9
          have := Real.exp_le_exp.mpr hu1
          linarith
        nlinarith [Real.exp_pos (-(k * u))]
      rw [hE]
      have hd := abs_qOf_sub_exp_le hu.le hb4
      have hsq := dsKG_sq_mul_exp_neg_le (mul_nonneg hk0 hu.le)
      calc |qOf u ^ k - E ^ k| * k ≤ (|qOf u - E| * k * max |qOf u| |E| ^ (k - 1)) * k := by
            gcongr; exact abs_pow_sub_pow_le _ _ _
        _ ≤ (u ^ 3 * k * (3 * Real.exp (-(k * u)))) * k := by gcongr
        _ = 3 * u * ((k * u) ^ 2 * Real.exp (-(k * u))) := by ring
        _ ≤ 3 * 1 * 2 := by gcongr
        _ ≤ 6 * (u + 1) := by linarith
    · have habs : |qOf u ^ k - Real.exp (-(u * (2 * k)))| ≤ Real.exp (-(k * u)) := by
        rw [abs_le]; constructor <;> linarith
      have h3 := dsKG_mul_exp_neg_le (k * u)
      have hEp := Real.exp_pos (-(k * u))
      calc |qOf u ^ k - Real.exp (-(u * (2 * k)))| * k ≤ Real.exp (-(k * u)) * k := by
            gcongr
        _ ≤ 4 := by nlinarith [mul_pos hEp hkpos]
        _ ≤ 6 * (u + 1) := by linarith
  · have h1 := dsKG_abs_qOf_pow_large hu1.le k
    have h2 := dsKG_mul_exp_neg_le (u * (2 * k))
    have hE := Real.exp_pos (-(u * (2 * k)))
    have hs : |qOf u ^ k - Real.exp (-(u * (2 * k)))| ≤ |qOf u| ^ k + Real.exp (-(u * (2 * k))) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_pow, abs_of_pos hE]
    calc |qOf u ^ k - Real.exp (-(u * (2 * k)))| * k
        ≤ (|qOf u| ^ k + Real.exp (-(u * (2 * k)))) * k := by gcongr
      _ ≤ 6 * (u + 1) := by
        nlinarith [mul_nonneg (mul_nonneg hE.le hk0) (show (0:ℝ) ≤ u - 1 by linarith)]

/-! ### Integrals against the density -/

private lemma dsKG_integrable {s : ℂ} {K : ℕ} (hK : 2 ≤ K) (hs : 0 < s.re) (hs1 : s.re < 1) :
    IntegrableOn (fun u => ‖dsDensityK s K u‖ * (u + 1)) (Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := dsDensityK_norm_le_large s hK
  have hK2 : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : (0:ℝ) < 2 * K := by linarith
  have hsplit : Ioi (0:ℝ) = Ioc 0 (2 * (K:ℝ)) ∪ Ioi (2 * (K:ℝ)) := (Ioc_union_Ioi_eq_Ioi hK0.le).symm
  rw [hsplit]
  have hmeas : AEStronglyMeasurable (fun u => ‖dsDensityK s K u‖ * (u + 1)) volume :=
    ((dsDensityK_measurable s K).norm.mul (measurable_id.add_const 1)).aestronglyMeasurable
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' ((dsDensityK_integrableOn_Ioc K hs (2 * K)).mul_const (2 * K + 1))
      hmeas.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
    rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_pos (by linarith [hu.1] : (0:ℝ) < u + 1)]
    exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) (norm_nonneg _)
  · have hint : IntegrableOn (fun u : ℝ => (2 * C) * u ^ (s.re - 2)) (Ioi (2 * K)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hK0).const_mul _
    refine Integrable.mono' hint hmeas.restrict ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu' : 2 * (K:ℝ) < u := hu
    have hu0 : 0 < u := by linarith
    rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < u + 1)]
    have h1 := hC u hu'.le
    have h2 : u ^ (s.re - 3) * u = u ^ (s.re - 2) := by
      rw [← Real.rpow_add_one hu0.ne']; congr 1; ring
    calc ‖dsDensityK s K u‖ * (u + 1) ≤ (C * u ^ (s.re - 3)) * (2 * u) :=
          mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      _ = (2 * C) * (u ^ (s.re - 3) * u) := by ring
      _ = _ := by rw [h2]

private lemma dsKG_norm_integral_le {s : ℂ} {K : ℕ} (hK : 2 ≤ K) (hs : 0 < s.re)
    (hs1 : s.re < 1) {c : ℝ → ℂ} (hc : ContinuousOn c (Ioi 0)) {B : ℝ}
    (hb : ∀ u ∈ Ioi (0:ℝ), ‖c u‖ ≤ B * (u + 1)) :
    IntegrableOn (fun u => dsDensityK s K u * c u) (Ioi 0) ∧
      ‖∫ u in Ioi (0:ℝ), dsDensityK s K u * c u‖ ≤
        B * ∫ u in Ioi (0:ℝ), ‖dsDensityK s K u‖ * (u + 1) := by
  have hI := dsKG_integrable hK hs hs1
  have hle : ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))),
      ‖dsDensityK s K u * c u‖ ≤ B * (‖dsDensityK s K u‖ * (u + 1)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    rw [norm_mul]
    calc ‖dsDensityK s K u‖ * ‖c u‖ ≤ ‖dsDensityK s K u‖ * (B * (u + 1)) :=
          mul_le_mul_of_nonneg_left (hb u hu) (norm_nonneg _)
      _ = _ := by ring
  refine ⟨Integrable.mono' (hI.const_mul B)
    ((dsDensityK_measurable s K).aestronglyMeasurable.mul
      (hc.aestronglyMeasurable measurableSet_Ioi)) hle, ?_⟩
  calc _ ≤ ∫ u in Ioi (0:ℝ), B * (‖dsDensityK s K u‖ * (u + 1)) :=
        norm_integral_le_of_norm_le (hI.const_mul B) hle
    _ = _ := integral_const_mul _ _

private lemma dsKG_continuousOn_qpow (k : ℕ) :
    ContinuousOn (fun u : ℝ => (qOf u : ℂ) ^ k - 1) (Ioi 0) := by
  have hq : ContinuousOn qOf (Ioi 0) := by
    unfold qOf
    exact (continuousOn_const.sub continuousOn_id).div (continuousOn_const.add continuousOn_id)
      fun u (hu : 0 < u) => by change (1:ℝ) + u ≠ 0; positivity
  exact ((Complex.continuous_ofReal.comp_continuousOn hq).pow k).sub continuousOn_const

private lemma dsKG_continuousOn_g (x : ℝ) :
    ContinuousOn (fun u : ℝ => g (u * x)) (Ioi 0) :=
  (continuous_g.comp (continuous_id.mul continuous_const)).continuousOn

private lemma dsKG_norm_qpow_le {u : ℝ} (hu : 0 < u) (k : ℕ) :
    ‖(qOf u : ℂ) ^ k - 1‖ ≤ 2 * (u + 1) := by
  have hq := dsKG_abs_qOf_le_one hu.le
  calc ‖(qOf u : ℂ) ^ k - 1‖ ≤ ‖(qOf u : ℂ)‖ ^ k + ‖(1:ℂ)‖ :=
        (norm_sub_le _ _).trans (by rw [norm_pow])
    _ ≤ 1 + 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_one]
        gcongr; exact pow_le_one₀ (abs_nonneg _) hq
    _ ≤ 2 * (u + 1) := by linarith

private lemma dsKG_norm_g_le {u x : ℝ} (hu : 0 < u) (hx : 0 ≤ x) :
    ‖g (u * x)‖ ≤ 1 * (u + 1) := by
  have h2 := Real.exp_pos (-(u * x))
  have h3 : Real.exp (-(u * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

theorem dsMixK2_G_succ_sub_le {s : ℂ} {K : ℕ} (hK : 2 ≤ K) (hs : 0 < s.re) (hs1 : s.re < 1) :
    ∃ C, ∀ k : ℕ, 1 ≤ k →
      ‖(dsMixK2 s K hK hs (by linarith)).G (k + 1) - (dsMixK2 s K hK hs (by linarith)).G k‖ ≤
        C * (k : ℝ) ^ (-1 : ℝ) := by
  refine ⟨2 * ∫ u in Ioi (0:ℝ), ‖dsDensityK s K u‖ * (u + 1), fun k hk => ?_⟩
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  rw [Real.rpow_neg_one]
  show ‖(∫ u in Ioi (0:ℝ), dsDensityK s K u * ((qOf u : ℂ) ^ (k + 1) - 1)) -
      ∫ u in Ioi (0:ℝ), dsDensityK s K u * ((qOf u : ℂ) ^ k - 1)‖ ≤ _
  have h1 := (dsKG_norm_integral_le hK hs hs1 (dsKG_continuousOn_qpow (k + 1))
    (fun u hu => dsKG_norm_qpow_le hu (k + 1))).1
  have h2 := (dsKG_norm_integral_le hK hs hs1 (dsKG_continuousOn_qpow k)
    (fun u hu => dsKG_norm_qpow_le hu k)).1
  rw [← integral_sub h1 h2]
  simp_rw [← mul_sub]
  have h := (dsKG_norm_integral_le hK hs hs1
    (c := fun u => ((qOf u : ℂ) ^ (k + 1) - 1) - ((qOf u : ℂ) ^ k - 1))
    ((dsKG_continuousOn_qpow (k + 1)).sub (dsKG_continuousOn_qpow k)) (B := 2 / k)
    (fun u hu => by
      have hc : ((qOf u : ℂ) ^ (k + 1) - 1) - ((qOf u : ℂ) ^ k - 1)
          = ((qOf u ^ k * (qOf u - 1) : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hkpos]
      exact dsKG_incr_le hu hk)).2
  calc _ ≤ _ := h
    _ = _ := by ring

theorem dsMixK2_G_sub_f_le {s : ℂ} {K : ℕ} (hK : 2 ≤ K) (hs : 0 < s.re) (hs1 : s.re < 1) :
    ∃ C, ∀ k : ℕ, 1 ≤ k →
      ‖(dsMixK2 s K hK hs (by linarith)).G k - (dsMixK2 s K hK hs (by linarith)).f (2 * k)‖ ≤
        C * (k : ℝ) ^ (-1 : ℝ) := by
  refine ⟨6 * ∫ u in Ioi (0:ℝ), ‖dsDensityK s K u‖ * (u + 1), fun k hk => ?_⟩
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hk2 : (0:ℝ) ≤ 2 * k := by positivity
  rw [Real.rpow_neg_one]
  show ‖(∫ u in Ioi (0:ℝ), dsDensityK s K u * ((qOf u : ℂ) ^ k - 1)) -
      ∫ u in Ioi (0:ℝ), dsDensityK s K u * g (u * (2 * k))‖ ≤ _
  have h1 := (dsKG_norm_integral_le hK hs hs1 (dsKG_continuousOn_qpow k)
    (fun u hu => dsKG_norm_qpow_le hu k)).1
  have h2 := (dsKG_norm_integral_le hK hs hs1 (dsKG_continuousOn_g (2 * k))
    (fun u hu => dsKG_norm_g_le hu hk2)).1
  rw [← integral_sub h1 h2]
  simp_rw [← mul_sub]
  have h := (dsKG_norm_integral_le hK hs hs1
    (c := fun u => ((qOf u : ℂ) ^ k - 1) - g (u * (2 * k)))
    ((dsKG_continuousOn_qpow k).sub (dsKG_continuousOn_g (2 * k))) (B := 6 / k)
    (fun u hu => by
      have hc : ((qOf u : ℂ) ^ k - 1) - g (u * (2 * k))
          = ((qOf u ^ k - Real.exp (-(u * (2 * k))) : ℝ) : ℂ) := by
        simp only [g]; push_cast; ring
      rw [hc, Complex.norm_real, Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hkpos]
      exact dsKG_diff_le hu hk)).2
  calc _ ≤ _ := h
    _ = _ := by ring

end RiemannLab
