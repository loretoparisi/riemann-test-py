import Mathlib

/-!
# Finite-spectrum Landau lemma (one-sided power-sum bound forces the spectral radius)

Classical result (finite-spectrum analogue of Landau's lemma on Dirichlet series with
nonnegative coefficients; it is the "amplification" step of the function-field RH proof).
It is **not** progress on RH/GRH.

Let `α : ι → ℂ` be a finite family, `R > 0`, `C : ℝ`. If
`Re (∑ i, α i ^ m) ≤ C * R ^ m` for every `m ≥ 1`, then `‖α i‖ ≤ R` for every `i`.

Proof (Landau/Pringsheim type, no simultaneous approximation): enlarge `C` so that the
coefficients `b m = C R^m - Re (∑ α_i^m)` are nonnegative for all `m ≥ 0`. Suppose
`ρ = max ‖α i‖ > R`, attained at `j`. For `|z| < 1/ρ`,
`F z = ∑ b m z^m = C/(1-Rz) - (1/2) ∑_i (1/(1-α_i z) + 1/(1-conj α_i z))`.
Nonnegativity gives `‖F z‖ ≤ F r` (`r = |z|`), and `F r ≤ C/(1-Rr)` because
`Re (1/(1-w)) ≥ 0` for `|w| < 1`. At `z = r · conj (α j) / ρ` we have `α j z = ρ r`, so
`-Re F z ≥ 1/(2(1-ρr)) - |C|/(1-Rr)`, which is unbounded as `r → 1/ρ`; contradiction.

The lower one-sided analogue (`Re (∑ α_i^m) ≥ -C R^m` ⇒ `‖α i‖ ≤ R`) is false
(take a single `α = 2`, `R = 1`, `C = 0`), so it is not stated.
-/

namespace RiemannLab

open Complex ComplexConjugate

/-- `Re (1/(1-w)) ≥ 0` on the open unit disc. -/
lemma finSpec_re_inv_one_sub_nonneg {w : ℂ} (hw : ‖w‖ < 1) : 0 ≤ ((1 - w)⁻¹).re := by
  rw [Complex.inv_re]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  have := Complex.re_le_norm w
  simp only [sub_re, one_re]
  linarith

/-- Closed form of the generating function `∑ (C R^m - Re ∑ α_i^m) z^m`. -/
lemma finSpec_hasSum_genfun {ι : Type*} [Fintype ι] (α : ι → ℂ) (R C : ℝ) {z : ℂ}
    (hRz : ‖(R : ℂ) * z‖ < 1) (hα : ∀ i, ‖α i * z‖ < 1) (hα' : ∀ i, ‖conj (α i) * z‖ < 1) :
    HasSum (fun m : ℕ => ((C * R ^ m - (∑ i, α i ^ m).re : ℝ) : ℂ) * z ^ m)
      (C * (1 - R * z)⁻¹ - (∑ i, ((1 - α i * z)⁻¹ + (1 - conj (α i) * z)⁻¹)) / 2) := by
  have hterm : ∀ m : ℕ, ((C * R ^ m - (∑ i, α i ^ m).re : ℝ) : ℂ) * z ^ m
      = C * ((R : ℂ) * z) ^ m - (∑ i, ((α i * z) ^ m + (conj (α i) * z) ^ m)) / 2 := by
    intro m
    have hre := Complex.re_eq_add_conj (∑ i, α i ^ m)
    push_cast
    rw [hre, map_sum]
    simp only [map_pow, mul_pow, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  simp_rw [hterm]
  refine ((hasSum_geometric_of_norm_lt_one hRz).mul_left (C : ℂ)).sub ?_
  refine HasSum.div_const ?_ 2
  exact hasSum_sum fun i _ =>
    (hasSum_geometric_of_norm_lt_one (hα i)).add (hasSum_geometric_of_norm_lt_one (hα' i))

/-- **Finite-spectrum Landau lemma.** A one-sided upper bound
`Re (∑ i, α i ^ m) ≤ C R^m` for all `m ≥ 1` forces `‖α i‖ ≤ R` for all `i`. -/
theorem finSpec_landau_norm_le {ι : Type*} [Fintype ι] (α : ι → ℂ) {R C : ℝ} (hR : 0 < R)
    (h : ∀ m : ℕ, 1 ≤ m → (∑ i, α i ^ m).re ≤ C * R ^ m) (i : ι) : ‖α i‖ ≤ R := by
  by_contra hlt
  push Not at hlt
  have : Nonempty ι := ⟨i⟩
  -- enlarge `C` so that all coefficients (also `m = 0`) are nonnegative
  set C' : ℝ := max C (Fintype.card ι) with hC'
  have hb : ∀ m : ℕ, 0 ≤ C' * R ^ m - (∑ i, α i ^ m).re := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hC']
    · have h1 := h m hm
      have : C * R ^ m ≤ C' * R ^ m :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hR.le _)
      linarith
  -- the maximal modulus
  obtain ⟨j, hj⟩ := Finite.exists_max (fun i => ‖α i‖)
  set ρ : ℝ := ‖α j‖ with hρ
  have hRρ : R < ρ := lt_of_lt_of_le hlt (hj i)
  have hρpos : 0 < ρ := hR.trans hRρ
  -- parameters
  have hq : 0 < 1 - R / ρ := by
    rw [sub_pos, div_lt_one hρpos]; exact hRρ
  set K : ℝ := 2 * |C'| / (1 - R / ρ) with hK
  have hK0 : 0 ≤ K := div_nonneg (by positivity) hq.le
  set δ : ℝ := 1 / (2 * K + 2) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    rw [hδ, div_lt_one (by positivity)]; linarith
  set r : ℝ := (1 - δ) / ρ with hr
  have hrpos : 0 < r := div_pos (by linarith) hρpos
  have hρr : ρ * r = 1 - δ := by rw [hr]; field_simp
  have hρr1 : ρ * r < 1 := by rw [hρr]; linarith
  have hRr : R * r ≤ R / ρ := by
    rw [hr, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by nlinarith) hρpos.le
  have hRr1 : R * r < 1 := by
    have : R / ρ < 1 := by linarith
    linarith
  have hqr : 0 < 1 - R * r := by linarith
  -- the point `z`
  set z : ℂ := (r : ℂ) * conj (α j) / (ρ : ℂ) with hz
  have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρpos.ne'
  have hnz : ‖z‖ = r := by
    rw [hz, norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hrpos.le, Real.norm_of_nonneg hρpos.le, ← hρ]
    field_simp
  have hαz : α j * z = ((ρ * r : ℝ) : ℂ) := by
    rw [hz]
    have hmc : α j * conj (α j) = ((ρ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hρ]
    have hre : α j * ((r : ℂ) * conj (α j) / (ρ : ℂ)) = (r : ℂ) * (α j * conj (α j)) / ρ := by
      ring
    rw [hre, hmc]
    push_cast
    field_simp
  -- norm bounds for the two evaluation points `z` and `r`
  have hb1 : ∀ w : ℂ, ‖w‖ = r → ‖(R : ℂ) * w‖ < 1 := by
    intro w hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, hw]; exact hRr1
  have hb2 : ∀ w : ℂ, ‖w‖ = r → ∀ i, ‖α i * w‖ < 1 := by
    intro w hw i
    rw [norm_mul, hw]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hj i) hrpos.le) hρr1
  have hb3 : ∀ w : ℂ, ‖w‖ = r → ∀ i, ‖conj (α i) * w‖ < 1 := by
    intro w hw i
    rw [norm_mul, Complex.norm_conj, hw]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hj i) hrpos.le) hρr1
  have hnr : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hrpos.le]
  set b : ℕ → ℝ := fun m => C' * R ^ m - (∑ i, α i ^ m).re with hbdef
  set F : ℂ → ℂ := fun w =>
    C' * (1 - R * w)⁻¹ - (∑ i, ((1 - α i * w)⁻¹ + (1 - conj (α i) * w)⁻¹)) / 2 with hF
  have hSz : HasSum (fun m : ℕ => (b m : ℂ) * z ^ m) (F z) :=
    finSpec_hasSum_genfun α R C' (hb1 z hnz) (hb2 z hnz) (hb3 z hnz)
  have hSr : HasSum (fun m : ℕ => (b m : ℂ) * (r : ℂ) ^ m) (F r) :=
    finSpec_hasSum_genfun α R C' (hb1 _ hnr) (hb2 _ hnr) (hb3 _ hnr)
  have hSrR : HasSum (fun m : ℕ => b m * r ^ m) (F r).re := by
    have := Complex.hasSum_re hSr
    convert this using 1
    funext m
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnorm : (fun m : ℕ => ‖(b m : ℂ) * z ^ m‖) = fun m => b m * r ^ m := by
    funext m
    rw [norm_mul, norm_pow, hnz, Complex.norm_real, Real.norm_of_nonneg (hb m)]
  -- `‖F z‖ ≤ F r`
  have hFz_le : ‖F z‖ ≤ (F r).re := by
    have hsum : Summable (fun m : ℕ => ‖(b m : ℂ) * z ^ m‖) := by
      rw [hnorm]; exact hSrR.summable
    have := norm_tsum_le_tsum_norm hsum
    rw [hSz.tsum_eq, hnorm, hSrR.tsum_eq] at this
    exact this
  -- `F r ≤ C' / (1 - R r)`
  have hRe_sum_nonneg : ∀ w : ℂ, ‖w‖ = r →
      0 ≤ ((∑ i, ((1 - α i * w)⁻¹ + (1 - conj (α i) * w)⁻¹)) / 2).re := by
    intro w hw
    rw [Complex.div_ofNat_re, Complex.re_sum]
    apply div_nonneg _ (by norm_num)
    apply Finset.sum_nonneg
    intro i _
    rw [Complex.add_re]
    exact add_nonneg (finSpec_re_inv_one_sub_nonneg (hb2 w hw i))
      (finSpec_re_inv_one_sub_nonneg (hb3 w hw i))
  have hFr_le : (F r).re ≤ C' / (1 - R * r) := by
    have h0 := hRe_sum_nonneg _ hnr
    have hc : ((C' : ℂ) * (1 - (R : ℂ) * (r : ℂ))⁻¹).re = C' / (1 - R * r) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]
    simp only [hF, Complex.sub_re]
    rw [hc]
    linarith
  -- lower bound for `-Re F z`
  have hfirst : |((C' : ℂ) * (1 - (R : ℂ) * z)⁻¹).re| ≤ |C'| / (1 - R * r) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left (abs_nonneg _) hqr
    have h1 := norm_sub_norm_le (1 : ℂ) ((R : ℂ) * z)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, hnz] at h1
    linarith
  have hsingle : (1 - (ρ * r)) ⁻¹ / 2 ≤
      ((∑ i, ((1 - α i * z)⁻¹ + (1 - conj (α i) * z)⁻¹)) / 2).re := by
    rw [Complex.div_ofNat_re, Complex.re_sum]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hnn : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ ((1 - α i * z)⁻¹ + (1 - conj (α i) * z)⁻¹).re := by
      intro i _
      rw [Complex.add_re]
      exact add_nonneg (finSpec_re_inv_one_sub_nonneg (hb2 z hnz i))
        (finSpec_re_inv_one_sub_nonneg (hb3 z hnz i))
    refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ j))
    have hj1 : ((1 - α j * z)⁻¹).re = (1 - ρ * r)⁻¹ := by
      rw [hαz, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
        Complex.ofReal_re]
    rw [Complex.add_re, hj1]
    linarith [finSpec_re_inv_one_sub_nonneg (hb3 z hnz j)]
  have hReFz : (1 - (ρ * r)) ⁻¹ / 2 - |C'| / (1 - R * r) ≤ ‖F z‖ := by
    have hneg : -(F z).re ≤ ‖F z‖ := by
      have := Complex.abs_re_le_norm (F z)
      linarith [neg_abs_le (F z).re, neg_le_abs (F z).re]
    have hre : (F z).re = ((C' : ℂ) * (1 - (R : ℂ) * z)⁻¹).re -
        ((∑ i, ((1 - α i * z)⁻¹ + (1 - conj (α i) * z)⁻¹)) / 2).re := by
      simp only [hF, Complex.sub_re]
    have := le_abs_self (((C' : ℂ) * (1 - (R : ℂ) * z)⁻¹).re)
    linarith
  -- combine
  have hmain : (1 - (ρ * r)) ⁻¹ / 2 ≤ 2 * |C'| / (1 - R * r) := by
    have h3 : C' / (1 - R * r) ≤ |C'| / (1 - R * r) :=
      div_le_div_of_nonneg_right (le_abs_self _) hqr.le
    have h4 : 2 * |C'| / (1 - R * r) = |C'| / (1 - R * r) + |C'| / (1 - R * r) := by ring
    linarith
  have hK' : 2 * |C'| / (1 - R * r) ≤ K := by
    rw [hK]
    apply div_le_div_of_nonneg_left (by positivity) hq
    linarith
  have hval : (1 - (ρ * r)) ⁻¹ / 2 = K + 1 := by
    rw [hρr, sub_sub_cancel, hδ, one_div, inv_inv]; ring
  linarith

/-- Two-sided corollary: `|Re (∑ i, α i ^ m)| ≤ C R^m` for all `m ≥ 1` gives `‖α i‖ ≤ R`. -/
theorem finSpec_landau_norm_le_of_abs_re {ι : Type*} [Fintype ι] (α : ι → ℂ) {R C : ℝ}
    (hR : 0 < R) (h : ∀ m : ℕ, 1 ≤ m → |(∑ i, α i ^ m).re| ≤ C * R ^ m) (i : ι) :
    ‖α i‖ ≤ R :=
  finSpec_landau_norm_le α hR (fun m hm => (le_abs_self _).trans (h m hm)) i

/-- Corollary: a bound `‖∑ i, α i ^ m‖ ≤ C R^m` for all `m ≥ 1` gives `‖α i‖ ≤ R`. -/
theorem finSpec_landau_norm_le_of_norm {ι : Type*} [Fintype ι] (α : ι → ℂ) {R C : ℝ}
    (hR : 0 < R) (h : ∀ m : ℕ, 1 ≤ m → ‖∑ i, α i ^ m‖ ≤ C * R ^ m) (i : ι) :
    ‖α i‖ ≤ R :=
  finSpec_landau_norm_le α hR (fun m hm => (Complex.re_le_norm _).trans (h m hm)) i

/-- Specialisation to `Fin n → ℂ`. -/
theorem finSpec_landau_fin {n : ℕ} (α : Fin n → ℂ) {R C : ℝ} (hR : 0 < R)
    (h : ∀ m : ℕ, 1 ≤ m → (∑ i, α i ^ m).re ≤ C * R ^ m) (i : Fin n) : ‖α i‖ ≤ R :=
  finSpec_landau_norm_le α hR h i

end RiemannLab
