import RiemannLab.ZeroL2Log

/-!
# Sufficient conditions for `ZeroL2Log`

`ZeroL2Log χ K` (`ZeroL2Log.lean`) asks for `Σ_ρ (Σ_{j < mult ρ} ‖zeroCoef χ ρ j‖²) log(|Im ρ| + 8)^{2K+1} < ∞`.
Under GRH the zeros in each unit block of heights number `≪ log(|Im ρ| + 8)` (`blk_log_bounds`), so any
exponential decay of the coefficients suffices. For simple zeros, `zeroCoef χ ρ 0 = Γ((1-ρ)/2) / (2 L′(ρ))`
and `|Γ(1/4 + iy)| ≪ e^{-π|y|/2}`, so a lower bound `|L′(ρ)| ≫ e^{-θ|Im ρ|}` with `θ < π/4` suffices.

**Proved here (no `sorry`).**

* `summable_zeros_exp_mul_log_pow`: under GRH, `Σ_ρ e^{-θ|Im ρ|} log(|Im ρ| + 8)^k < ∞` for `θ > 0`.
* `zeroL2Log_of_coef_exp`: exponential decay `‖zeroCoef χ ρ j‖ ≤ A e^{-θ|Im ρ|}` and bounded multiplicity
  give `ZeroL2Log χ K`.
* (`ZeroL2LogSimple.lean`) `zeroL2Log_of_deriv_lower`: simple zeros and `e^{-θ|Im ρ|} ≤ A ‖L′(ρ)‖`
  with `θ < π/4` give `ZeroL2Log χ K` for every `K`.

Neither input is known, even under GRH: zeros are not known to be simple, and no lower bound for
`|L′(ρ)|` is known. Numerically (`riemann_lab/s33_zerol2.py`) the empirical exponent is `θ ≈ 0.016` for `ζ`.
-/

open Complex Set Filter DirichletCharacter
open scoped Nat

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- `(r + 8)^m e^{-θ r} ≤ m! θ^{-m} e^{8θ}` for `r ≥ 0`. -/
private lemma suff_pow_mul_exp_le {θ r : ℝ} (hθ : 0 < θ) (hr : 0 ≤ r) (m : ℕ) :
    (r + 8) ^ m * Real.exp (-θ * r) ≤ (m ! : ℝ) / θ ^ m * Real.exp (8 * θ) := by
  have h := Real.pow_div_factorial_le_exp (θ * (r + 8)) (by positivity) m
  have hf : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hθm : 0 < θ ^ m := pow_pos hθ m
  rw [div_le_iff₀ hf, mul_pow] at h
  have he : Real.exp (θ * (r + 8)) * Real.exp (-θ * r) = Real.exp (8 * θ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE := Real.exp_pos (-θ * r)
  rw [div_mul_eq_mul_div, le_div_iff₀ hθm]
  calc (r + 8) ^ m * Real.exp (-θ * r) * θ ^ m
      = θ ^ m * (r + 8) ^ m * Real.exp (-θ * r) := by ring
    _ ≤ Real.exp (θ * (r + 8)) * (m ! : ℝ) * Real.exp (-θ * r) :=
        mul_le_mul_of_nonneg_right h hE.le
    _ = (m ! : ℝ) * Real.exp (8 * θ) := by rw [mul_right_comm, he, mul_comm]

/-- `log(r + 8)^{k+1} e^{-θ r} ≤ M (1 + r²/4)⁻¹` for `r ≥ 0`. -/
private lemma suff_log_pow_mul_exp_le {θ r : ℝ} (hθ : 0 < θ) (hr : 0 ≤ r) (k : ℕ) :
    Real.log (r + 8) ^ (k + 1) * Real.exp (-θ * r) ≤
      ((k + 3) ! : ℝ) / θ ^ (k + 3) * Real.exp (8 * θ) * (1 + (r / 2) ^ 2)⁻¹ := by
  have hq : 0 < 1 + (r / 2) ^ 2 := by positivity
  rw [le_mul_inv_iff₀ hq]
  have hL0 : 0 ≤ Real.log (r + 8) := Real.log_nonneg (by linarith)
  have hL : Real.log (r + 8) ≤ r + 8 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < r + 8); linarith
  have h1 : 1 + (r / 2) ^ 2 ≤ (r + 8) ^ 2 := by nlinarith
  have hE := Real.exp_pos (-θ * r)
  calc Real.log (r + 8) ^ (k + 1) * Real.exp (-θ * r) * (1 + (r / 2) ^ 2)
      ≤ (r + 8) ^ (k + 1) * Real.exp (-θ * r) * (r + 8) ^ 2 := by
        gcongr
    _ = (r + 8) ^ (k + 3) * Real.exp (-θ * r) := by ring
    _ ≤ _ := suff_pow_mul_exp_le hθ hr (k + 3)

/-- Under GRH, `Σ_ρ e^{-θ|Im ρ|} log(|Im ρ| + 8)^k < ∞` for every `θ > 0` and `k`. -/
theorem summable_zeros_exp_mul_log_pow (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    Summable fun ρ : zeros χ =>
      Real.exp (-θ * |(ρ : ℂ).im|) * Real.log (|(ρ : ℂ).im| + 8) ^ k := by
  classical
  obtain ⟨t, ht1, -, ht3⟩ := exists_block_heights χ hχ
  obtain ⟨c, hc, hb⟩ := blk_log_bounds χ hχ hGRH ht1
  set f : zeros χ → ℝ := fun ρ =>
    Real.exp (-θ * |(ρ : ℂ).im|) * Real.log (|(ρ : ℂ).im| + 8) ^ k with hfdef
  set M : ℝ := ((k + 3) ! : ℝ) / θ ^ (k + 3) * Real.exp (8 * θ) with hM
  have hM0 : 0 ≤ M := by positivity
  set D : ℤ → ℝ := fun n => 6 * c * M * (1 + (n : ℝ) ^ 2)⁻¹ with hD
  have hDs : Summable D := (summable_inv_one_add_sq_int.mul_left (6 * c * M))
  have hf0 : ∀ ρ, 0 ≤ f ρ := fun ρ =>
    mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.log_nonneg (by linarith [abs_nonneg (ρ : ℂ).im])) _)
  -- per-zero bound
  have hpt : ∀ n : ℤ, ∀ ρ ∈ blk χ hχ t n, ((blk χ hχ t n).card : ℝ) * f ρ ≤ D n := by
    intro n ρ hρ
    have hcard := (hb n ρ hρ).2
    have hρ' := (mem_blk χ hχ t n ρ).mp hρ
    have h1 := ht1 n
    have h2 := ht1 (n + 1)
    push_cast at h2
    set γ := (ρ : ℂ).im with hγ
    set r := |γ| with hr
    have hr0 : 0 ≤ r := abs_nonneg _
    have hL0 : 0 ≤ Real.log (r + 8) := Real.log_nonneg (by linarith)
    have hE := Real.exp_pos (-θ * r)
    have hkey := suff_log_pow_mul_exp_le hθ hr0 k
    have hy : (1 + (r / 2) ^ 2)⁻¹ ≤ 6 * (1 + (n : ℝ) ^ 2)⁻¹ := by
      have hsq : (r / 2) ^ 2 = (-γ / 2) ^ 2 := by rw [hr, div_pow, sq_abs]; ring
      rw [hsq]
      exact inv_one_add_sq_le_six (by linarith [hρ'.1, h1.1]) (by linarith [hρ'.2, h2.2])
    calc ((blk χ hχ t n).card : ℝ) * f ρ
        ≤ (c * Real.log (r + 8)) * (Real.exp (-θ * r) * Real.log (r + 8) ^ k) :=
          mul_le_mul_of_nonneg_right hcard (hf0 ρ)
      _ = c * (Real.log (r + 8) ^ (k + 1) * Real.exp (-θ * r)) := by ring
      _ ≤ c * (M * (1 + (r / 2) ^ 2)⁻¹) := by gcongr
      _ ≤ c * (M * (6 * (1 + (n : ℝ) ^ 2)⁻¹)) := by gcongr
      _ = D n := by rw [hD]; ring
  have hblk : ∀ n : ℤ, ∑ ρ ∈ blk χ hχ t n, f ρ ≤ D n := by
    intro n
    rcases (blk χ hχ t n).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty]
      simp only [hD]; positivity
    · have hcpos : (0 : ℝ) < (blk χ hχ t n).card := by exact_mod_cast hne.card_pos
      calc ∑ ρ ∈ blk χ hχ t n, f ρ ≤ ∑ ρ ∈ blk χ hχ t n, D n / (blk χ hχ t n).card :=
            Finset.sum_le_sum fun ρ hρ => by
              rw [le_div_iff₀ hcpos, mul_comm]; exact hpt n ρ hρ
        _ = D n := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcpos.ne']
  choose idx hidx using exists_blk χ hχ hGRH ht1 ht3
  refine summable_of_sum_le (c := ∑' n, D n) (fun ρ => hf0 ρ) fun u => ?_
  set S := u.image idx
  have hsub : u ⊆ S.biUnion (blk χ hχ t) := fun ρ hρ =>
    Finset.mem_biUnion.mpr ⟨idx ρ, Finset.mem_image_of_mem _ hρ, hidx ρ⟩
  calc ∑ ρ ∈ u, f ρ ≤ ∑ ρ ∈ S.biUnion (blk χ hχ t), f ρ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ρ _ _ => hf0 ρ
    _ = ∑ n ∈ S, ∑ ρ ∈ blk χ hχ t n, f ρ :=
        Finset.sum_biUnion (fun m _ n _ hmn => blk_disjoint χ hχ ht1 hmn)
    _ ≤ ∑ n ∈ S, D n := Finset.sum_le_sum fun n _ => hblk n
    _ ≤ ∑' n, D n := hDs.sum_le_tsum _ fun n _ => by simp only [hD]; positivity

/-- **Exponentially decaying coefficients give `ZeroL2Log`.** -/
theorem zeroL2Log_of_coef_exp (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {K : ℕ}
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) {A θ : ℝ} (hθ : 0 < θ)
    (hc : ∀ ρ : zeros χ, ∀ j < mult χ ρ, ‖zeroCoef χ ρ j‖ ≤ A * Real.exp (-θ * |(ρ : ℂ).im|)) :
    ZeroL2Log χ K := by
  have hs := (summable_zeros_exp_mul_log_pow χ hχ hGRH (mul_pos two_pos hθ) (2 * K + 1)).mul_left
    ((K : ℝ) * A ^ 2)
  refine hs.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
  · exact mul_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _)
      (pow_nonneg (Real.log_nonneg (by linarith [abs_nonneg (ρ : ℂ).im])) _)
  · have hL0 : 0 ≤ Real.log (|(ρ : ℂ).im| + 8) ^ (2 * K + 1) :=
      pow_nonneg (Real.log_nonneg (by linarith [abs_nonneg (ρ : ℂ).im])) _
    have hsq : ∀ j ∈ Finset.range (mult χ ρ),
        ‖zeroCoef χ ρ j‖ ^ 2 ≤ A ^ 2 * Real.exp (-(2 * θ) * |(ρ : ℂ).im|) := by
      intro j hj
      have h := hc ρ j (Finset.mem_range.mp hj)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      calc ‖zeroCoef χ ρ j‖ ^ 2 ≤ (A * Real.exp (-θ * |(ρ : ℂ).im|)) ^ 2 := h2
        _ = A ^ 2 * Real.exp (-(2 * θ) * |(ρ : ℂ).im|) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hsum : (∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ ^ 2) ≤
        (K : ℝ) * (A ^ 2 * Real.exp (-(2 * θ) * |(ρ : ℂ).im|)) := by
      calc _ ≤ ∑ j ∈ Finset.range (mult χ ρ), A ^ 2 * Real.exp (-(2 * θ) * |(ρ : ℂ).im|) :=
            Finset.sum_le_sum hsq
        _ = (mult χ ρ : ℝ) * (A ^ 2 * Real.exp (-(2 * θ) * |(ρ : ℂ).im|)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ _ := by
            gcongr
            exact_mod_cast hK ρ ρ.2
    calc _ ≤ (K : ℝ) * (A ^ 2 * Real.exp (-(2 * θ) * |(ρ : ℂ).im|)) *
          Real.log (|(ρ : ℂ).im| + 8) ^ (2 * K + 1) := mul_le_mul_of_nonneg_right hsum hL0
      _ = _ := by ring

end RiemannLab
