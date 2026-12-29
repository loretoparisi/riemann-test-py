import RiemannLab.FinAE.Interface

/-!
# Lemma A (`LocalInvBound`) from J1, J2, J3

Radii: centre `c`, `R₂ = 19/5`, `r₁ = 37/10`, `r = 18/5`.

The factor `2` coming from `‖f c‖ ≥ 1/2` is absorbed into `(2M)^A` thanks to the hypothesis
`1 ≤ M` (without it the statement fails: `f ≡ 1/2`, `M = 1/2`). The core estimate is
`localInv_core`, with an explicit factor `2`.
-/

open Complex Metric Set Filter

noncomputable section

namespace RiemannLab.FinAEI

lemma norm_prod_pow_ge {Z : Finset ℂ} {D : ℂ → ℕ} {z : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ ρ ∈ Z, δ ≤ ‖z - ρ‖) : δ ^ (∑ ρ ∈ Z, D ρ) ≤ ‖∏ ρ ∈ Z, (z - ρ) ^ D ρ‖ := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  gcongr with ρ hρ
  rw [norm_pow]; exact pow_le_pow_left₀ hδ (h ρ hρ) _

lemma norm_prod_pow_le {Z : Finset ℂ} {D : ℂ → ℕ} {z : ℂ} {a : ℝ}
    (h : ∀ ρ ∈ Z, ‖z - ρ‖ ≤ a) : ‖∏ ρ ∈ Z, (z - ρ) ^ D ρ‖ ≤ a ^ (∑ ρ ∈ Z, D ρ) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  gcongr with ρ hρ
  rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h ρ hρ) _

lemma pow_le_rpow_of_le_log {x y : ℝ} {m : ℕ} (hx : 1 ≤ x) (hy : 0 < y)
    (hm : (m : ℝ) ≤ 38 * Real.log y) : x ^ m ≤ y ^ (38 * Real.log x) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_def_of_pos hy, ← Real.exp_log (pow_pos hx0 m), Real.log_pow]
  apply Real.exp_le_exp.mpr
  have := Real.log_nonneg hx
  nlinarith

lemma log_ratio_bound : (1 : ℝ) / 38 ≤ Real.log (38 / 37) := by
  have := Real.one_sub_inv_le_log_of_pos (x := 38 / 37) (by norm_num)
  norm_num at this ⊢; linarith

/-- The core estimate, with an explicit factor `2`. -/
theorem localInv_core (h1 : J1) (h2 : J2) (h3 : J3) (f : ℂ → ℂ) (c : ℂ) (M : ℝ)
    (hf : Differentiable ℂ f) (hc : 1 / 2 ≤ ‖f c‖)
    (hM : ∀ z ∈ closedBall c (19 / 5), ‖f z‖ ≤ M) :
    ∃ (Z : Finset ℂ) (m : ℕ),
      (∀ ρ, ρ ∈ Z ↔ (ρ ∈ closedBall c (37 / 10) ∧ f ρ = 0)) ∧ Z.card ≤ m ∧
      (m : ℝ) ≤ 38 * Real.log (2 * M) ∧ 1 ≤ 2 * M ∧
      ∀ z ∈ closedBall c (18 / 5), ∀ δ : ℝ, 0 < δ → (∀ ρ ∈ Z, δ ≤ ‖z - ρ‖) →
        ‖f z‖⁻¹ ≤ 2 * (2 * M) ^ (72 + 38 * Real.log (37 ^ 73)) * (δ ^ m)⁻¹ := by
  have hc0 : f c ≠ 0 := by intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hcM : ‖f c‖ ≤ M := hM c (mem_closedBall_self (by norm_num))
  have h2M : 1 ≤ 2 * M := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨Z, D, g, hZ, hD, hg, hg0, hfac⟩ := h1 f c (37 / 10) hf hc0 (by norm_num)
  set m := ∑ ρ ∈ Z, D ρ with hm_def
  have hZball : ∀ ρ ∈ Z, ρ ∈ closedBall c (37 / 10) := fun ρ hρ => ((hZ ρ).1 hρ).1
  have hcard : Z.card ≤ m := by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum hD
  -- Jensen: the number of zeros
  have hJ := h2 f g c (37 / 10) (19 / 5) M Z D (by norm_num) (by norm_num) hg hZball hfac hM
  have hJ' : (38 / 37 : ℝ) ^ m ≤ 2 * M := by
    have e : (37 / 10 : ℝ) / (19 / 5) = (38 / 37)⁻¹ := by norm_num
    rw [e, inv_pow] at hJ
    have hp : 0 < (38 / 37 : ℝ) ^ m := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hp] at hJ
    nlinarith
  have hmlog : (m : ℝ) ≤ 38 * Real.log (2 * M) := by
    have h := Real.log_le_log (by positivity) hJ'
    rw [Real.log_pow] at h
    have := log_ratio_bound
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  refine ⟨Z, m, hZ, hcard, hmlog, h2M, ?_⟩
  -- upper bound for `g` (maximum modulus)
  set K := M * 10 ^ m with hK
  have hgK : ∀ z ∈ closedBall c (37 / 10), ‖g z‖ ≤ K := by
    have hfr : ∀ z ∈ frontier (ball c (19 / 5)), ‖g z‖ ≤ K := by
      intro z hz
      rw [frontier_ball c (by norm_num), mem_sphere, dist_eq_norm] at hz
      have hP : (1 / 10 : ℝ) ^ m ≤ ‖∏ ρ ∈ Z, (z - ρ) ^ D ρ‖ := by
        apply norm_prod_pow_ge (by norm_num)
        intro ρ hρ
        have h := hZball ρ hρ
        rw [mem_closedBall, dist_eq_norm] at h
        have h' := norm_sub_norm_le (z - c) (ρ - c)
        have e : z - c - (ρ - c) = z - ρ := by ring
        rw [e] at h'; linarith
      have hfz := hM z (by rw [mem_closedBall, dist_eq_norm]; linarith)
      rw [hfac z, norm_mul] at hfz
      have hp : 0 < (1 / 10 : ℝ) ^ m := by positivity
      have h3 : (1 / 10 : ℝ) ^ m * ‖g z‖ ≤ M :=
        le_trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _)) hfz
      rw [hK]
      have e : (10 : ℝ) ^ m = ((1 / 10 : ℝ) ^ m)⁻¹ := by rw [← inv_pow]; norm_num
      rw [e, ← div_eq_mul_inv, le_div_iff₀ hp]; linarith
    intro z hz
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg.diffContOnCl hfr
    rw [closure_ball c (by norm_num)]
    exact closedBall_subset_closedBall (by norm_num) hz
  -- lower bound for `‖g c‖`
  have hgc0 : 0 < ‖g c‖ := norm_pos_iff.mpr (hg0 c (mem_closedBall_self (by norm_num)))
  have hgc : ‖g c‖⁻¹ ≤ 2 * (37 / 10 : ℝ) ^ m := by
    have hP : ‖∏ ρ ∈ Z, (c - ρ) ^ D ρ‖ ≤ (37 / 10 : ℝ) ^ m := by
      apply norm_prod_pow_le
      intro ρ hρ
      have h := hZball ρ hρ
      rw [mem_closedBall, dist_comm, dist_eq_norm] at h; exact h
    rw [hfac c, norm_mul] at hc
    have h : 1 / 2 ≤ (37 / 10 : ℝ) ^ m * ‖g c‖ :=
      le_trans hc (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
    rw [inv_eq_one_div, div_le_iff₀ hgc0]; linarith
  -- Borel–Carathéodory
  have hKpos : 0 < K := by positivity
  intro z hz δ hδ hzρ
  have hJ3 := h3 g c (18 / 5) (37 / 10) K (by norm_num) (by norm_num) hg hg0 hgK z hz
  have e72 : (2 * (18 / 5 : ℝ) / (37 / 10 - 18 / 5)) = ((72 : ℕ) : ℝ) := by norm_num
  rw [e72, Real.rpow_natCast] at hJ3
  have ht : 0 < ‖g c‖ / K := div_pos hgc0 hKpos
  have htinv : (‖g c‖ / K)⁻¹ ≤ 2 * M * 37 ^ m := by
    rw [inv_div, div_eq_mul_inv]
    calc K * ‖g c‖⁻¹ ≤ K * (2 * (37 / 10) ^ m) := mul_le_mul_of_nonneg_left hgc hKpos.le
      _ = 2 * M * 37 ^ m := by
          rw [hK, show (37 : ℝ) = 10 * (37 / 10) by norm_num, mul_pow]; ring
  have hgz : ‖g z‖⁻¹ ≤ ‖g c‖⁻¹ * ((‖g c‖ / K)⁻¹) ^ 72 := by
    rw [inv_pow, ← mul_inv]
    exact inv_anti₀ (by positivity) hJ3
  have hy : ((37 : ℝ) ^ 73) ^ m = ((37 : ℝ) ^ m) ^ 73 := by
    rw [← pow_mul, mul_comm, pow_mul]
  have hgz2 : ‖g z‖⁻¹ ≤ 2 * (2 * M) ^ 72 * ((37 : ℝ) ^ 73) ^ m := by
    calc ‖g z‖⁻¹ ≤ ‖g c‖⁻¹ * ((‖g c‖ / K)⁻¹) ^ 72 := hgz
      _ ≤ (2 * (37 / 10) ^ m) * (2 * M * 37 ^ m) ^ 72 := by
          apply mul_le_mul hgc (pow_le_pow_left₀ (by positivity) htinv _) (by positivity)
            (by positivity)
      _ ≤ (2 * 37 ^ m) * (2 * M * 37 ^ m) ^ 72 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (37 / 10 : ℝ) ^ m ≤ 37 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          linarith
      _ = 2 * (2 * M) ^ 72 * ((37 : ℝ) ^ 73) ^ m := by
          rw [hy]; generalize (37 : ℝ) ^ m = y; ring
  have hx : ((37 : ℝ) ^ 73) ^ m ≤ (2 * M) ^ (38 * Real.log (37 ^ 73)) :=
    pow_le_rpow_of_le_log (one_le_pow₀ (by norm_num)) (by linarith) hmlog
  have hP := norm_prod_pow_ge (D := D) hδ.le hzρ
  rw [hfac z, norm_mul, mul_inv]
  calc ‖∏ ρ ∈ Z, (z - ρ) ^ D ρ‖⁻¹ * ‖g z‖⁻¹
      ≤ (δ ^ m)⁻¹ * (2 * (2 * M) ^ 72 * ((37 : ℝ) ^ 73) ^ m) :=
        mul_le_mul (inv_anti₀ (by positivity) hP) hgz2 (by positivity) (by positivity)
    _ ≤ (δ ^ m)⁻¹ * (2 * (2 * M) ^ 72 * (2 * M) ^ (38 * Real.log (37 ^ 73))) := by
        gcongr
    _ = 2 * (2 * M) ^ (72 + 38 * Real.log (37 ^ 73)) * (δ ^ m)⁻¹ := by
        rw [Real.rpow_add (by linarith) 72 (38 * Real.log (37 ^ 73)),
          show (72 : ℝ) = ((72 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        generalize (2 * M) ^ (38 * Real.log (37 ^ 73)) = X
        ring

lemma log_37_pow_nonneg : 0 ≤ Real.log ((37 : ℝ) ^ 73) :=
  Real.log_nonneg (one_le_pow₀ (by norm_num))

/-- **Lemma A**, with `A = 73 + 38 log (37^73)`, `B = 38`. -/
theorem localInvBound_of (h1 : J1) (h2 : J2) (h3 : J3) : LocalInvBound := by
  refine ⟨1 + (72 + 38 * Real.log (37 ^ 73)), 38, ?_, by norm_num, ?_⟩
  · have := log_37_pow_nonneg; linarith
  intro f c M hf hc hM1 hM
  obtain ⟨Z, m, hZ, hcard, hm, h2M, hb⟩ := localInv_core h1 h2 h3 f c M hf hc hM
  refine ⟨Z, m, hZ, hcard, hm, ?_⟩
  intro z hz δ hδ _ hzρ
  refine le_trans (hb z hz δ hδ hzρ) ?_
  rw [Real.rpow_add (by linarith) 1 (72 + 38 * Real.log (37 ^ 73)), Real.rpow_one]
  gcongr
  linarith

end RiemannLab.FinAEI
