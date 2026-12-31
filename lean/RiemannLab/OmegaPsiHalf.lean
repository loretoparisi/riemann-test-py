import RiemannLab.LandauMellinLimit
import RiemannLab.OmegaPsi

/-!
# Schmidt's theorem at the exponent `1/2`: `ψ(n) − n = Ω±(√n)` (unconditional)

`OmegaPsi.lean` proves `ψ(n) − n = Ω±(n^β)` for every `β < 1/2`; the qualitative Landau bridge
cannot reach `β = 1/2`, since the zeros it detects must lie strictly to the right of `β`. The
boundary form of Landau's theorem (`LandauMellinLimit.lean`) closes the endpoint with an explicit
constant: a zero `ρ` of `ζ` on the critical line forbids each one-sided bound
`ψ(n) ≤ n + C √n + K`, resp. `ψ(n) ≥ n − C √n − K`, whenever `C < 1/|ρ|`.

Main results (all unconditional):

* `frequently_psi_sqrt_of_zero`: if `ζ(ρ) = 0` with `Re ρ = 1/2` and `C < 1/‖ρ‖`, then
  `ψ(n) > n + C √n` and `ψ(n) < n − C √n` each hold for infinitely many `n`.
* `psi_sub_omega_pm_sqrt`: the same with the explicit constant `C = 1/15`, using the first
  certified zero `ρ₁ = 1/2 + iγ₁`, `14.134 < γ₁ < 14.135` (`Cert/M2.lean`), so `|ρ₁| < 15`.
* `not_isLittleO_psi_sub_sqrt`: `ψ(n) − n ≠ o(√n)`.
* `split_chi4_omega_pm_sqrt`: the same `Ω±(√n)` statement, with `C = 1/15`, for the split-prime
  sum `Σ_{k ≤ n} Λ(k)(1 + χ₋₄(k)) = ψ(n) + ψ(n, χ₋₄)` (Dedekind zeta of `ℚ(i)`); the real-axis
  input `L(1/2, χ₋₄) ≠ 0` comes from `Chi4RealPos.lean`.

**Honesty label.** Classical (E. Schmidt 1903; Landau; Ingham, Ch. V), newly formalised. These
results settle the endpoint `β = 1/2` of the one-sided bounds of candidates A and B
(`docs/plans/step5-arith-input-candidates.md`): those bounds are false at `β = 1/2` with any
constant `C < 1/|ρ₁| ≈ 0.0707`. They say nothing about `β ∈ (1/2, 1)`, where the bounds are
equivalent (up to `ε`) to open zero-free half-planes. Nothing here proves RH, GRH or `PickHypF`.
-/

open Complex Set Filter Topology DirichletCharacter ArithmeticFunction
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open MellinKernels
open RiemannLab.EM (chi4 chi4_ne_one)

/-- An eventual bound `f n ≤ 0` becomes a global bound `f n ≤ K` with `K ≥ 0`. -/
lemma exists_bound_of_eventually_nonpos {f : ℕ → ℝ} (h : ∀ᶠ n in atTop, f n ≤ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, f n ≤ K := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  refine ⟨∑ n ∈ Finset.range N, |f n|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun n => |f n|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hn))
  · exact (hN n hn).trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- **`Ω±(√n)` from a zero on the line `Re s = 1/2`** (general form). Let `a ≥ 0` with
`S(n) ≤ K₁ n`, `E` entire with `LSeries a = 1/(s-1) - E'/E` on `Re s > 1`, nonzero on `[1/2, ∞)`,
and `E(ρ) = 0` with `Re ρ = 1/2`. Then for every `C < 1/‖ρ‖`, `S(n) > n + C √n` and
`S(n) < n − C √n` each hold for infinitely many `n`. -/
theorem frequently_partialSum_sqrt_of_zero {a : ℕ → ℂ} (ha : 0 ≤ a) {K₁ : ℝ}
    (hSK : ∀ n : ℕ, (S a n).re ≤ K₁ * n) {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    (hreal : ∀ x : ℝ, 1 / 2 ≤ x → E x ≠ 0)
    (hlog : ∀ s : ℂ, 1 < s.re → E s * LSeries a s = E s / (s - 1) - deriv E s)
    {ρ : ℂ} (hρ : ρ.re = 1 / 2) (hρ0 : E ρ = 0) {C : ℝ} (hC : C < 1 / ‖ρ‖) :
    (∃ᶠ n : ℕ in atTop, (n : ℝ) + C * Real.sqrt n < (S a n).re) ∧
      ∃ᶠ n : ℕ in atTop, (S a n).re < (n : ℝ) - C * Real.sqrt n := by
  have hsq : ∀ n : ℕ, Real.sqrt n = (n : ℝ) ^ (1 / 2 : ℝ) := fun n => Real.sqrt_eq_rpow _
  constructor
  · by_contra h
    rw [not_frequently] at h
    obtain ⟨K, hK, hKb⟩ := exists_bound_of_eventually_nonpos
      (f := fun n => (S a n).re - n - C * Real.sqrt n)
      (h.mono fun n hn => by push_neg at hn; linarith)
    have := inv_norm_le_of_partialSum_defect ha (C := C) (ε := 1) (.inl rfl) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) hK hSK (fun n _ => by have := hKb n; rw [← hsq]; linarith) hE hreal hlog
      hρ hρ0
    linarith
  · by_contra h
    rw [not_frequently] at h
    obtain ⟨K, hK, hKb⟩ := exists_bound_of_eventually_nonpos
      (f := fun n => (n : ℝ) - C * Real.sqrt n - (S a n).re)
      (h.mono fun n hn => by push_neg at hn; linarith)
    have := inv_norm_le_of_partialSum_defect ha (C := C) (ε := -1) (.inr rfl)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hK hSK
      (fun n _ => by have := hKb n; rw [← hsq]; linarith) hE hreal hlog hρ hρ0
    linarith

/-- `Z(s) = (s - 1) ζ(s)` satisfies the logarithmic-derivative identity for `Λ`. -/
lemma zetaMulSub_hlog {Z : ℂ → ℂ} (hZ : ∀ s : ℂ, s ≠ 1 → Z s = (s - 1) * riemannZeta s) :
    ∀ s : ℂ, 1 < s.re →
      Z s * LSeries (fun n => (Λ n : ℂ)) s = Z s / (s - 1) - deriv Z s := by
  intro s hs
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, zetaMulSub_deriv hZ hs1, hZ s hs1]
  field_simp
  ring

/-- **`ψ(n) − n = Ω±(√n)` from any zero of `ζ` on the critical line** (unconditional). If
`ζ(ρ) = 0`, `Re ρ = 1/2` and `C < 1/‖ρ‖`, then `ψ(n) > n + C √n` and `ψ(n) < n − C √n` each hold
for infinitely many `n`. -/
theorem frequently_psi_sqrt_of_zero {ρ : ℂ} (hρ : ρ.re = 1 / 2) (hρ0 : riemannZeta ρ = 0)
    {C : ℝ} (hC : C < 1 / ‖ρ‖) :
    (∃ᶠ n : ℕ in atTop, (n : ℝ) + C * Real.sqrt n < ∑ k ∈ Finset.Icc 1 n, Λ k) ∧
      ∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, Λ k < (n : ℝ) - C * Real.sqrt n := by
  obtain ⟨Z, hZd, hZ1, hZ⟩ := exists_zetaMulSub
  have ha : 0 ≤ (fun n => (Λ n : ℂ)) := fun n => Complex.zero_le_real.mpr vonMangoldt_nonneg
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at hρ; norm_num at hρ
  have h := frequently_partialSum_sqrt_of_zero ha (K₁ := Real.log 4 + 4)
    (fun n => by rw [S_re_ofReal]; exact sum_Icc_vonMangoldt_le n) hZd
    (fun x hx => zetaMulSub_real_ne_zero hZ1 hZ (by linarith)) (zetaMulSub_hlog hZ) hρ
    (by rw [hZ ρ hρ1, hρ0, mul_zero]) hC
  simp only [S_re_ofReal] at h
  exact h

/-- The first zero `ρ₁ = 1/2 + iγ₁` of `ζ` has `‖ρ₁‖ < 15`, so `1/15 < 1/‖ρ₁‖`. -/
lemma one_div_fifteen_lt_of_first_zero {γ : ℝ} (hγ1 : 14134 / 1000 < γ) (hγ2 : γ < 14135 / 1000) :
    (1 : ℝ) / 15 < 1 / ‖(1 / 2 + γ * I : ℂ)‖ := by
  have hle : ‖(1 / 2 + γ * I : ℂ)‖ ≤ 1 / 2 + γ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    norm_num
  have hpos : 0 < ‖(1 / 2 + γ * I : ℂ)‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    have := congrArg Complex.re h
    simp at this
  exact one_div_lt_one_div_of_lt hpos (by linarith)

/-- **Schmidt's theorem: `ψ(n) − n = Ω±(√n)`** (unconditional), with the explicit constant
`1/15`: both `ψ(n) > n + √n/15` and `ψ(n) < n − √n/15` hold for infinitely many `n`. -/
theorem psi_sub_omega_pm_sqrt :
    (∃ᶠ n : ℕ in atTop, (n : ℝ) + 1 / 15 * Real.sqrt n < ∑ k ∈ Finset.Icc 1 n, Λ k) ∧
      ∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, Λ k < (n : ℝ) - 1 / 15 * Real.sqrt n := by
  obtain ⟨γ, hγ1, hγ2, h0⟩ := exists_riemannZeta_first_zero
  exact frequently_psi_sqrt_of_zero (by simp) h0 (one_div_fifteen_lt_of_first_zero hγ1 hγ2)

/-- **`ψ(n) − n` is not `o(√n)`** (unconditional). -/
theorem not_isLittleO_psi_sub_sqrt :
    ¬ (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, Λ k - (n : ℝ)) =o[atTop]
      fun n : ℕ => Real.sqrt n := by
  intro hO
  have hc := hO.bound (show (0 : ℝ) < 1 / 15 by norm_num)
  obtain ⟨n, hgt, hle⟩ := (psi_sub_omega_pm_sqrt.1.and_eventually hc).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hle
  linarith [le_abs_self (∑ k ∈ Finset.Icc 1 n, Λ k - (n : ℝ))]

/-- **Split primes of `ℚ(i)`: `Σ_{k ≤ n} Λ(k)(1 + χ₋₄(k)) − n = Ω±(√n)`** (unconditional), with
the explicit constant `1/15`. -/
theorem split_chi4_omega_pm_sqrt :
    (∃ᶠ n : ℕ in atTop, (n : ℝ) + 1 / 15 * Real.sqrt n <
        (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re) ∧
      ∃ᶠ n : ℕ in atTop, (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re <
        (n : ℝ) - 1 / 15 * Real.sqrt n := by
  obtain ⟨Z, hZd, hZ1, hZ⟩ := exists_zetaMulSub
  set a : ℕ → ℂ := fun n => (Λ n : ℂ) * (1 + chi4 n) with ha_def
  have ha : 0 ≤ a := fun n =>
    mul_nonneg (Complex.zero_le_real.mpr vonMangoldt_nonneg) (one_add_chi4_nonneg n)
  have hLd : Differentiable ℂ (LFunction chi4) := differentiable_LFunction chi4_ne_one
  set E : ℂ → ℂ := fun s => Z s * LFunction chi4 s with hE_def
  have hEd : Differentiable ℂ E := hZd.mul hLd
  have hlog : ∀ s : ℂ, 1 < s.re → E s * LSeries a s = E s / (s - 1) - deriv E s := by
    intro s hs
    have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
    have hL : LFunction chi4 s ≠ 0 := LFunction_ne_zero_of_one_le_re chi4 (.inl chi4_ne_one) hs.le
    have hev : (LSeries fun n : ℕ => chi4 n) =ᶠ[𝓝 s] LFunction chi4 := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show s ∈ {t : ℂ | 1 < t.re} from hs)] with t ht
      exact (LFunction_eq_LSeries chi4 ht).symm
    have hsplit : LSeries a s = LSeries (fun n => (Λ n : ℂ)) s +
        LSeries ((fun n : ℕ => chi4 n) * fun n : ℕ => (Λ n : ℂ)) s := by
      rw [← LSeries_add (LSeriesSummable_vonMangoldt hs)
        (chi4.LSeriesSummable_twist_vonMangoldt hs)]
      congr 1; ext n; simp [ha_def]; ring
    have hdE : deriv E s = deriv Z s * LFunction chi4 s + Z s * deriv (LFunction chi4) s := by
      have h : HasDerivAt (fun t => Z t * LFunction chi4 t)
          (deriv Z s * LFunction chi4 s + Z s * deriv (LFunction chi4) s) s :=
        (hZd s).hasDerivAt.mul (hLd s).hasDerivAt
      rw [hE_def, h.deriv]
    rw [hsplit, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
      chi4.LSeries_twist_vonMangoldt_eq hs, hev.deriv_eq, hev.eq_of_nhds, hdE]
    simp only [hE_def]
    rw [zetaMulSub_deriv hZ hs1, hZ s hs1]
    field_simp
    ring
  have hreal : ∀ x : ℝ, 1 / 2 ≤ x → E x ≠ 0 := fun x hx =>
    mul_ne_zero (zetaMulSub_real_ne_zero hZ1 hZ (by linarith))
      (LFunction_chi4_real_ne_zero (by linarith))
  have hSK : ∀ n : ℕ, (S a n).re ≤ (2 * (Real.log 4 + 4)) * n := by
    intro n
    have hre : ∀ k, (a k).re ≤ 2 * Λ k := by
      intro k
      have hχ : (1 + chi4 k).re ≤ 2 := by
        have h1 : (chi4 k).re ≤ 1 := (Complex.re_le_norm _).trans (chi4.norm_le_one k)
        simp only [add_re, one_re]; linarith
      have hΛ := (vonMangoldt_nonneg : 0 ≤ Λ k)
      simp only [ha_def, Complex.re_ofReal_mul]
      nlinarith
    calc (S a n).re = ∑ k ∈ Finset.Icc 1 n, (a k).re := by simp [S, Complex.re_sum]
      _ ≤ ∑ k ∈ Finset.Icc 1 n, 2 * Λ k := Finset.sum_le_sum fun k _ => hre k
      _ = 2 * ∑ k ∈ Finset.Icc 1 n, Λ k := by rw [Finset.mul_sum]
      _ ≤ 2 * ((Real.log 4 + 4) * n) := by linarith [sum_Icc_vonMangoldt_le n]
      _ = _ := by ring
  obtain ⟨γ, hγ1, hγ2, h0⟩ := exists_riemannZeta_first_zero
  have hρ1 : (1 / 2 + γ * I : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  exact frequently_partialSum_sqrt_of_zero ha hSK hEd hreal hlog (by simp)
    (by rw [hE_def]; simp only; rw [hZ _ hρ1, h0, mul_zero, zero_mul])
    (one_div_fifteen_lt_of_first_zero hγ1 hγ2)

end RiemannLab
