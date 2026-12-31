import RiemannLab.LandauMellinNonsplit
import RiemannLab.Chi4FirstZetaZero
import RiemannLab.OmegaPsiLower

/-!
# Unconditional `Ω₊` theorems for prime sums below exponent `1/2` (Schmidt type)

The one-sided Landau bridges of Step 5 (`LandauMellinPrimes.lean`, `LandauMellinNonsplit.lean`)
turn a one-sided bound `S(n) ≤ n + C n^β` into a statement about zeros on `Re s > β`. Combined with
the first certified zero of `ζ` (`Cert/M2.lean`: `ζ(1/2 + iγ₁) = 0`, `14.134 < γ₁ < 14.135`), whose
real part `1/2` exceeds `β` when `β < 1/2`, they give **unconditional** results: no such bound
holds for `β < 1/2`, so the error terms are `Ω₊(n^β)`.

Main results (all unconditional; `β < 1/2`, any real `C`):

* `frequently_psi_gt`: `ψ(n) > n + C n^β` for infinitely many `n`, where
  `ψ(n) = Σ_{k ≤ n} Λ(k)` (E. Schmidt 1903: `ψ(x) − x = Ω₊(x^{1/2 − ε})`).
* `not_isBigO_psi_sub`: `ψ(n) − n ≠ O(n^β)`.
* `psi_sub_omega_pm`: both signs, `ψ(n) − n = Ω±(n^β)`, with `frequently_psi_lt`
  (`OmegaPsiLower.lean`, from the lower-bound Landau bridge `LandauMellinLower.lean`).
* `frequently_psi_split_chi4_gt`: the same for the split-prime sum `Σ_{k ≤ n} Λ(k)(1 + χ₋₄(k))`
  (the prime sum of the Dedekind zeta function of `ℚ(i)`).
* `frequently_psi_nonsplit_chi4_gt`: the same for the non-split sum
  `Σ_{k ≤ n} Λ(k)(1 − χ₋₄(k))`. Here the bridge only gives that the zeros of `ζ` and `L(·, χ₋₄)`
  coincide on `Re s > β`; the certificate `Cert/M3.lean` shows `L(1/2 + iγ₁, χ₋₄) ≠ 0`
  (`Chi4FirstZetaZero.lean`), which breaks the coincidence.

**Honesty label.** Classical theorems (Schmidt, Landau), newly formalised. They show that the
one-sided bounds of candidates A and B in `docs/plans/step5-arith-input-candidates.md` are *false*
for every `β < 1/2`, so the Landau bridges are sharp at `β = 1/2`. They say nothing about
`β ∈ [1/2, 1)`, where the bounds are equivalent (up to `ε`) to the open zero-free half-planes.
Nothing here proves RH, GRH or `PickHypF`.
-/

open Complex Set Filter Topology DirichletCharacter ArithmeticFunction
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open RiemannLab.EM (chi4 chi4_ne_one)

/-- The first zero of `ζ` (from the certificate `Cert/M2.lean`). -/
lemma exists_riemannZeta_first_zero :
    ∃ γ : ℝ, 14134 / 1000 < γ ∧ γ < 14135 / 1000 ∧ riemannZeta (1 / 2 + γ * I) = 0 := by
  obtain ⟨γ, h1, h2, hset, -⟩ := Cert.riemannZeta_zeros_im_le_20
  have hmem : (1 / 2 + γ * I : ℂ) ∈
      {s : ℂ | riemannZeta s = 0 ∧ 0 < s.im ∧ s.im ≤ 20} := by
    rw [hset]; rfl
  exact ⟨γ, h1, h2, hmem.1⟩

/-- **From "no one-sided bound" to `Ω₊`.** Let `f` be monotone. If, for every `β' ∈ [1/4, 1/2)`
and `C' ≥ 0`, the bound `f(n) ≤ n + C' n^{β'}` fails for some `n ≥ 1`, then for every `β < 1/2`
and every real `C`, `f(n) > n + C n^β` for infinitely many `n`. -/
theorem frequently_gt_of_forall_not_le {f : ℕ → ℝ} (hmono : Monotone f)
    (hno : ∀ β' C' : ℝ, 1 / 4 ≤ β' → β' < 1 / 2 → 0 ≤ C' →
      ¬ ∀ n : ℕ, 1 ≤ n → f n ≤ n + C' * (n : ℝ) ^ β')
    {β : ℝ} (hβ : β < 1 / 2) (C : ℝ) :
    ∃ᶠ n : ℕ in atTop, (n : ℝ) + C * (n : ℝ) ^ β < f n := by
  by_contra h
  rw [not_frequently] at h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h
  set β' : ℝ := max β (1 / 4) with hβ'
  set C' : ℝ := |C| + |f N₀| with hC'
  refine hno β' C' (le_max_right _ _) (max_lt hβ (by norm_num)) (by positivity) fun n hn => ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow1 : 1 ≤ (n : ℝ) ^ β' := Real.one_le_rpow hn1 (by positivity)
  have hpowle : (n : ℝ) ^ β ≤ (n : ℝ) ^ β' := Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)
  have hpow0 : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg (by positivity) _
  rcases le_or_gt N₀ n with hN | hN
  · have h1 := not_lt.mp (hN₀ n hN)
    have h2 : C * (n : ℝ) ^ β ≤ |C| * (n : ℝ) ^ β' :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) hpow0).trans
        (mul_le_mul_of_nonneg_left hpowle (abs_nonneg C))
    have h3 : 0 ≤ |f N₀| * (n : ℝ) ^ β' := by positivity
    nlinarith
  · have h1 : f n ≤ f N₀ := hmono hN.le
    have h2 : f N₀ ≤ |f N₀| * (n : ℝ) ^ β' :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hpow1)
    have h3 : 0 ≤ |C| * (n : ℝ) ^ β' := by positivity
    have h4 : (0 : ℝ) ≤ n := by positivity
    nlinarith

/-- Partial sums of a sequence with nonnegative real parts are monotone. -/
lemma monotone_re_partialSum {a : ℕ → ℂ} (ha : ∀ k, 0 ≤ (a k).re) :
    Monotone fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, a k).re := by
  intro m n hmn
  simp only [Complex.re_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
    fun k _ _ => ha k

/-- **`ψ(n) − n = Ω₊(n^β)` for every `β < 1/2`** (unconditional). -/
theorem frequently_psi_gt {β : ℝ} (hβ : β < 1 / 2) (C : ℝ) :
    ∃ᶠ n : ℕ in atTop, (n : ℝ) + C * (n : ℝ) ^ β < ∑ k ∈ Finset.Icc 1 n, Λ k := by
  refine frequently_gt_of_forall_not_le ?_ ?_ hβ C
  · intro m n hmn
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
      fun k _ _ => vonMangoldt_nonneg
  · intro β' C' h1 h2 hC hbound
    have hz := riemannZeta_ne_zero_of_psi_le (by linarith) (by linarith) hC hbound
    obtain ⟨γ, -, -, h0⟩ := exists_riemannZeta_first_zero
    exact hz _ (by simp; linarith) h0

/-- **`ψ(n) − n` is not `O(n^β)` for any `β < 1/2`** (unconditional). -/
theorem not_isBigO_psi_sub {β : ℝ} (hβ : β < 1 / 2) :
    ¬ (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, Λ k - (n : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ β := by
  intro hO
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨n, hgt, hle⟩ := ((frequently_psi_gt hβ c).and_eventually hc).exists
  have hpow0 : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow0] at hle
  linarith [le_abs_self (∑ k ∈ Finset.Icc 1 n, Λ k - (n : ℝ))]

/-- **Split primes of `ℚ(i)`:** `Σ_{k ≤ n} Λ(k)(1 + χ₋₄(k)) > n + C n^β` infinitely often, for
every `β < 1/2` and real `C` (unconditional). -/
theorem frequently_psi_split_chi4_gt {β : ℝ} (hβ : β < 1 / 2) (C : ℝ) :
    ∃ᶠ n : ℕ in atTop, (n : ℝ) + C * (n : ℝ) ^ β <
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re := by
  refine frequently_gt_of_forall_not_le
    (f := fun n => (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re) ?_ ?_ hβ C
  · exact monotone_re_partialSum fun k => (Complex.nonneg_iff.mp
      (mul_nonneg (Complex.zero_le_real.mpr vonMangoldt_nonneg) (one_add_chi4_nonneg k))).1
  · intro β' C' h1 h2 hC hbound
    have hz := (zeroFree_chi4_of_psi_le (by linarith) (by linarith) hC hbound).2
    obtain ⟨γ, -, -, h0⟩ := exists_riemannZeta_first_zero
    exact hz _ (by simp; linarith) h0

/-- **Non-split primes of `ℚ(i)`:** `Σ_{k ≤ n} Λ(k)(1 − χ₋₄(k)) > n + C n^β` infinitely often,
for every `β < 1/2` and real `C` (unconditional). The Landau bridge (candidate B) would force
`ζ(s) = 0 ⇔ L(s, χ₋₄) = 0` on `Re s > β`, contradicted at the first zero of `ζ`. -/
theorem frequently_psi_nonsplit_chi4_gt {β : ℝ} (hβ : β < 1 / 2) (C : ℝ) :
    ∃ᶠ n : ℕ in atTop, (n : ℝ) + C * (n : ℝ) ^ β <
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 - chi4 k)).re := by
  refine frequently_gt_of_forall_not_le
    (f := fun n => (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 - chi4 k)).re) ?_ ?_ hβ C
  · exact monotone_re_partialSum fun k => (Complex.nonneg_iff.mp
      (mul_nonneg (Complex.zero_le_real.mpr vonMangoldt_nonneg) (one_sub_chi4_nonneg k))).1
  · intro β' C' h1 h2 hC hbound
    have hiff := riemannZeta_eq_zero_iff_chi4_of_psi_nonsplit_le (by linarith) (by linarith) hC
      hbound
    obtain ⟨γ, hγ1, hγ2, h0⟩ := exists_riemannZeta_first_zero
    exact LFunction_chi4_ne_zero_of_zeta_first_zero γ hγ1 hγ2
      ((hiff _ (by simp; linarith)).mp h0)

/-- **Schmidt's theorem below `1/2`: `ψ(n) − n = Ω±(n^β)` for every `β < 1/2`**
(unconditional). For every real `C`, both `ψ(n) > n + C n^β` and `ψ(n) < n − C n^β` hold for
infinitely many `n`. -/
theorem psi_sub_omega_pm {β : ℝ} (hβ : β < 1 / 2) (C : ℝ) :
    (∃ᶠ n : ℕ in atTop, (n : ℝ) + C * (n : ℝ) ^ β < ∑ k ∈ Finset.Icc 1 n, Λ k) ∧
      ∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, Λ k < (n : ℝ) - C * (n : ℝ) ^ β :=
  ⟨frequently_psi_gt hβ C, frequently_psi_lt hβ C⟩

end RiemannLab
