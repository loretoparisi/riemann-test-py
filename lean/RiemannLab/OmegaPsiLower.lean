import RiemannLab.LandauMellinLower
import RiemannLab.LandauMellinPrimes
import RiemannLab.Cert.M2

/-!
# Unconditional `Ω₋` theorem for `ψ` below exponent `1/2` (Schmidt type)

The lower-bound form of the one-sided Landau bridge (`LandauMellinLower.lean`) turns a one-sided
bound `ψ(n) ≥ n - C n^β` (with Chebyshev's `ψ(n) ≤ (log 4 + 4) n`, Mathlib) into a zero-free
half-plane `Re s > β` for `ζ` (`riemannZeta_ne_zero_of_psi_ge`). Combined with the first
certified zero of `ζ` (`Cert/M2.lean`: `ζ(1/2 + iγ₁) = 0`, `14.134 < γ₁ < 14.135`), whose real
part `1/2` exceeds `β` when `β < 1/2`, this gives the **unconditional** result

* `frequently_psi_lt`: for every `β < 1/2` and every real `C`, `ψ(n) < n - C n^β` for
  infinitely many `n`, where `ψ(n) = Σ_{k ≤ n} Λ(k)`; i.e. `ψ(x) - x = Ω₋(x^β)`
  (E. Schmidt 1903: `ψ(x) - x = Ω_±(x^{1/2 - ε})`).

**Honesty label.** Classical theorem (Schmidt 1903, Landau), newly formalised; unconditional.
-/

open Complex Set Filter Topology ArithmeticFunction
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open MellinKernels

/-- Chebyshev's upper bound in the form `Σ_{k ∈ [1, n]} Λ(k) ≤ (log 4 + 4) n` (Mathlib). -/
lemma sum_Icc_vonMangoldt_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, Λ k ≤ (Real.log 4 + 4) * n := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) n)
  rw [Chebyshev.psi, Nat.floor_natCast] at h
  have hI : Finset.Icc 1 n = Finset.Ioc 0 n := by
    simpa using Finset.Icc_add_one_left_eq_Ioc (0 : ℕ) n
  rw [hI]; exact h

/-- **One-sided lower Chebyshev bound ⇒ zero-free half-plane for `ζ`.** If
`ψ(n) ≥ n - C n^β` for all `n ≥ 1` (`0 < β < 1`, `C ≥ 0`), then `ζ(s) ≠ 0` for `Re s > β`. -/
theorem riemannZeta_ne_zero_of_psi_ge {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n → (n : ℝ) - C * (n : ℝ) ^ β ≤ ∑ k ∈ Finset.Icc 1 n, Λ k) :
    ∀ s : ℂ, β < s.re → riemannZeta s ≠ 0 := by
  obtain ⟨Z, hZd, hZ1, hZ⟩ := exists_zetaMulSub
  have ha : 0 ≤ (fun n => (Λ n : ℂ)) := fun n =>
    Complex.zero_le_real.mpr vonMangoldt_nonneg
  have hS : ∀ n : ℕ, 1 ≤ n → (n : ℝ) - C * (n : ℝ) ^ β ≤ (S (fun k => (Λ k : ℂ)) n).re := by
    intro n hn; rw [S_re_ofReal]; exact hψ n hn
  have hK : ∀ n : ℕ, (S (fun k => (Λ k : ℂ)) n).re ≤ (Real.log 4 + 4) * n := by
    intro n; rw [S_re_ofReal]; exact sum_Icc_vonMangoldt_le n
  have hlog : ∀ s : ℂ, 1 < s.re →
      Z s * LSeries (fun n => (Λ n : ℂ)) s = Z s / (s - 1) - deriv Z s := by
    intro s hs
    have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, zetaMulSub_deriv hZ hs1, hZ s hs1]
    field_simp
    ring
  have hE := ne_zero_of_partialSum_ge ha hβ0 hβ1 hC hS hK hZd.differentiableOn
    (fun x hx => zetaMulSub_real_ne_zero hZ1 hZ (by linarith)) hlog
  intro s hs
  rcases eq_or_ne s 1 with rfl | hs1
  · exact riemannZeta_ne_zero_of_one_le_re (by simp)
  · intro h0
    exact hE s hs (by rw [hZ s hs1, h0, mul_zero])

/-- The first zero of `ζ` (from the certificate `Cert/M2.lean`). -/
private lemma exists_riemannZeta_first_zero' :
    ∃ γ : ℝ, 14134 / 1000 < γ ∧ γ < 14135 / 1000 ∧ riemannZeta (1 / 2 + γ * I) = 0 := by
  obtain ⟨γ, h1, h2, hset, -⟩ := Cert.riemannZeta_zeros_im_le_20
  have hmem : (1 / 2 + γ * I : ℂ) ∈
      {s : ℂ | riemannZeta s = 0 ∧ 0 < s.im ∧ s.im ≤ 20} := by
    rw [hset]; rfl
  exact ⟨γ, h1, h2, hmem.1⟩

/-- **From "no one-sided lower bound" to `Ω₋`.** Let `f ≥ 0`. If, for every `β' ∈ [1/4, 1/2)`
and `C' ≥ 0`, the bound `n - C' n^{β'} ≤ f(n)` fails for some `n ≥ 1`, then for every `β < 1/2`
and every real `C`, `f(n) < n - C n^β` for infinitely many `n`. -/
theorem frequently_lt_of_forall_not_ge {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hno : ∀ β' C' : ℝ, 1 / 4 ≤ β' → β' < 1 / 2 → 0 ≤ C' →
      ¬ ∀ n : ℕ, 1 ≤ n → (n : ℝ) - C' * (n : ℝ) ^ β' ≤ f n)
    {β : ℝ} (hβ : β < 1 / 2) (C : ℝ) :
    ∃ᶠ n : ℕ in atTop, f n < (n : ℝ) - C * (n : ℝ) ^ β := by
  by_contra h
  rw [not_frequently] at h
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h
  set β' : ℝ := max β (1 / 4) with hβ'
  set C' : ℝ := |C| + N₀ with hC'
  refine hno β' C' (le_max_right _ _) (max_lt hβ (by norm_num)) (by positivity) fun n hn => ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow1 : 1 ≤ (n : ℝ) ^ β' := Real.one_le_rpow hn1 (by positivity)
  have hpowle : (n : ℝ) ^ β ≤ (n : ℝ) ^ β' := Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)
  have hpow0 : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg (by positivity) _
  have hN0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  rcases le_or_gt N₀ n with hN | hN
  · have h1 := not_lt.mp (hN₀ n hN)
    have h2 : C * (n : ℝ) ^ β ≤ |C| * (n : ℝ) ^ β' :=
      (mul_le_mul_of_nonneg_right (le_abs_self C) hpow0).trans
        (mul_le_mul_of_nonneg_left hpowle (abs_nonneg C))
    have h3 : 0 ≤ (N₀ : ℝ) * (n : ℝ) ^ β' := by positivity
    nlinarith
  · have hNn : (n : ℝ) < N₀ := by exact_mod_cast hN
    have h2 : (N₀ : ℝ) ≤ N₀ * (n : ℝ) ^ β' := le_mul_of_one_le_right hN0 hpow1
    have h3 : 0 ≤ |C| * (n : ℝ) ^ β' := by positivity
    nlinarith [hf n]

/-- **`ψ(n) − n = Ω₋(n^β)` for every `β < 1/2`** (unconditional): `ψ(n) < n − C n^β` for
infinitely many `n`, for every real `C`. -/
theorem frequently_psi_lt {β : ℝ} (hβ : β < 1 / 2) (C : ℝ) :
    ∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, Λ k < (n : ℝ) - C * (n : ℝ) ^ β := by
  refine frequently_lt_of_forall_not_ge
    (fun n => Finset.sum_nonneg fun k _ => vonMangoldt_nonneg) ?_ hβ C
  intro β' C' h1 h2 hC hbound
  have hz := riemannZeta_ne_zero_of_psi_ge (by linarith) (by linarith) hC hbound
  obtain ⟨γ, -, -, h0⟩ := exists_riemannZeta_first_zero'
  exact hz _ (by simp; linarith) h0

end RiemannLab
