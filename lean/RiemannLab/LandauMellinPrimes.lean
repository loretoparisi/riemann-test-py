import RiemannLab.LandauMellin
import RiemannLab.ZetaRealNeg
import RiemannLab.Chi4RealPos

/-!
# One-sided prime-sum bounds and zero-free half-planes (candidate A)

Applications of the one-sided Mellin form of Landau's theorem (`LandauMellin.lean`):

* `riemannZeta_ne_zero_of_psi_le`: if `ψ(n) = Σ_{k ≤ n} Λ(k) ≤ n + C n^β` for all `n ≥ 1`
  (`0 < β < 1`), then `ζ(s) ≠ 0` for `Re s > β`.
* `zeroFree_of_psi_twist_le`: for a Dirichlet character `χ ≠ 1` with `1 + χ(n) ≥ 0` (a real
  character) and `L(x, χ) ≠ 0` on `(β, 1)`: if `Σ_{k ≤ n} Λ(k) (1 + χ(k)) ≤ n + C n^β`, then
  `ζ · L(·, χ)` has no zeros on `Re s > β`.
* **Candidate A** (`zeroFree_chi4_of_psi_le`): for `χ₋₄` every hypothesis except the one-sided
  bound is discharged (`L(σ, χ₋₄) > 0`, `Chi4RealPos.lean`; `ζ(σ) < 0` on `(0, 1)`,
  `ZetaRealNeg.lean`): `ψ(n) + ψ(n, χ₋₄) ≤ n + C n^β` for all `n ≥ 1` implies
  `ZeroFreeRe χ₋₄ β` and `ζ(s) ≠ 0` on `Re s > β`; with `β ∈ [1/2, 1)`, Pick positivity of the
  counterterm on nodes in `((1+β)/2, 1) ∩ (3/4, 1)` (`counterterm_pick_psd_chi4_of_psi_le`).

**Honesty label.** These are *conditional bridges*. The one-sided bounds are inputs; they are
open for every `β < 1` (for `β > 1/2` they are implied by, and imply, the corresponding
zero-free half-plane, up to `ε` in the exponent). Nothing here proves RH, GRH for `χ₋₄`, or
`PickHypF`. The content is that only an *upper* bound on the prime sum is needed (Landau): the
nonnegativity of `Λ(n)(1 + χ(n))` replaces the lower bound.
-/

open Complex Set Filter Topology DirichletCharacter ArithmeticFunction
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open MellinKernels

/-- The entire function `Z(s) = (s - 1) ζ(s)` (value `1` at `s = 1`). -/
lemma exists_zetaMulSub :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ Z 1 = 1 ∧ (∀ s : ℂ, s ≠ 1 → Z s = (s - 1) * riemannZeta s) := by
  obtain ⟨Z₀, hZ₀d, hZ₀⟩ := exists_riemannZeta_sub_pole
  refine ⟨fun s => (s - 1) * Z₀ s + 1, ((differentiable_id.sub_const 1).mul hZ₀d).add_const 1,
    by simp, fun s hs => ?_⟩
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [hZ₀ s hs]; field_simp

lemma zetaMulSub_deriv {Z : ℂ → ℂ} (hZ : ∀ s : ℂ, s ≠ 1 → Z s = (s - 1) * riemannZeta s)
    {s : ℂ} (hs : s ≠ 1) : deriv Z s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
  have hev : Z =ᶠ[𝓝 s] fun t => (t - 1) * riemannZeta t := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using hZ t ht
  rw [hev.deriv_eq]
  have h : HasDerivAt (fun t => (t - 1) * riemannZeta t)
      (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
    ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs).hasDerivAt
  rw [h.deriv]; ring

lemma zetaMulSub_real_ne_zero {Z : ℂ → ℂ} (hZ1 : Z 1 = 1)
    (hZ : ∀ s : ℂ, s ≠ 1 → Z s = (s - 1) * riemannZeta s) {x : ℝ} (hx : 0 < x) :
    Z x ≠ 0 := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · have hx1 : (x : ℂ) ≠ 1 := by exact_mod_cast h.ne
    rw [hZ _ hx1]
    exact mul_ne_zero (sub_ne_zero.mpr hx1) (riemannZeta_real_ne_zero hx h)
  · simpa using hZ1.symm ▸ one_ne_zero
  · have hx1 : (x : ℂ) ≠ 1 := by exact_mod_cast h.ne'
    rw [hZ _ hx1]
    exact mul_ne_zero (sub_ne_zero.mpr hx1)
      (riemannZeta_ne_zero_of_one_le_re (by simpa using h.le))

lemma S_re_ofReal (f : ℕ → ℝ) (n : ℕ) :
    (S (fun k => (f k : ℂ)) n).re = ∑ k ∈ Finset.Icc 1 n, f k := by
  simp [S, Complex.re_sum]

/-- **One-sided Chebyshev bound ⇒ zero-free half-plane for `ζ`.** -/
theorem riemannZeta_ne_zero_of_psi_le {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, Λ k ≤ n + C * (n : ℝ) ^ β) :
    ∀ s : ℂ, β < s.re → riemannZeta s ≠ 0 := by
  obtain ⟨Z, hZd, hZ1, hZ⟩ := exists_zetaMulSub
  have ha : 0 ≤ (fun n => (Λ n : ℂ)) := fun n =>
    Complex.zero_le_real.mpr vonMangoldt_nonneg
  have hS : ∀ n : ℕ, 1 ≤ n → (S (fun k => (Λ k : ℂ)) n).re ≤ n + C * (n : ℝ) ^ β := by
    intro n hn; rw [S_re_ofReal]; exact hψ n hn
  have hlog : ∀ s : ℂ, 1 < s.re →
      Z s * LSeries (fun n => (Λ n : ℂ)) s = Z s / (s - 1) - deriv Z s := by
    intro s hs
    have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, zetaMulSub_deriv hZ hs1, hZ s hs1]
    field_simp
    ring
  have hE := ne_zero_of_partialSum_le ha hβ0 hβ1 hC hS hZd.differentiableOn
    (fun x hx => zetaMulSub_real_ne_zero hZ1 hZ (by linarith)) hlog
  intro s hs
  rcases eq_or_ne s 1 with rfl | hs1
  · exact riemannZeta_ne_zero_of_one_le_re (by simp)
  · intro h0
    exact hE s hs (by rw [hZ s hs1, h0, mul_zero])

variable {N : ℕ} [NeZero N]

/-- **One-sided twisted prime-sum bound ⇒ zero-free half-plane for `ζ · L(·, χ)`.** -/
theorem zeroFree_of_psi_twist_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (hχnn : ∀ n : ℕ, 0 ≤ 1 + χ n) {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hLreal : ∀ x : ℝ, β < x → x < 1 → LFunction χ x ≠ 0)
    (hψ : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + χ k)).re ≤ n + C * (n : ℝ) ^ β) :
    ZeroFreeRe χ β ∧ ∀ s : ℂ, β < s.re → riemannZeta s ≠ 0 := by
  obtain ⟨Z, hZd, hZ1, hZ⟩ := exists_zetaMulSub
  set a : ℕ → ℂ := fun n => (Λ n : ℂ) * (1 + χ n) with ha_def
  have ha : 0 ≤ a := fun n =>
    mul_nonneg (Complex.zero_le_real.mpr vonMangoldt_nonneg) (hχnn n)
  have hS : ∀ n : ℕ, 1 ≤ n → (S a n).re ≤ n + C * (n : ℝ) ^ β := hψ
  have hLd : Differentiable ℂ (LFunction χ) := differentiable_LFunction hχ
  set E : ℂ → ℂ := fun s => Z s * LFunction χ s with hE_def
  have hEd : Differentiable ℂ E := hZd.mul hLd
  have hlog : ∀ s : ℂ, 1 < s.re → E s * LSeries a s = E s / (s - 1) - deriv E s := by
    intro s hs
    have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
    have hL : LFunction χ s ≠ 0 := LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs.le
    have hev : (LSeries fun n : ℕ => χ n) =ᶠ[𝓝 s] LFunction χ := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show s ∈ {t : ℂ | 1 < t.re} from hs)] with t ht
      exact (LFunction_eq_LSeries χ ht).symm
    have hsplit : LSeries a s = LSeries (fun n => (Λ n : ℂ)) s +
        LSeries ((fun n : ℕ => χ n) * fun n : ℕ => (Λ n : ℂ)) s := by
      rw [← LSeries_add (LSeriesSummable_vonMangoldt hs)
        (χ.LSeriesSummable_twist_vonMangoldt hs)]
      congr 1; ext n; simp [ha_def]; ring
    have hdE : deriv E s = deriv Z s * LFunction χ s + Z s * deriv (LFunction χ) s := by
      have h : HasDerivAt (fun t => Z t * LFunction χ t)
          (deriv Z s * LFunction χ s + Z s * deriv (LFunction χ) s) s :=
        (hZd s).hasDerivAt.mul (hLd s).hasDerivAt
      rw [hE_def, h.deriv]
    rw [hsplit, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
      χ.LSeries_twist_vonMangoldt_eq hs, hev.deriv_eq, hev.eq_of_nhds, hdE]
    simp only [hE_def]
    rw [zetaMulSub_deriv hZ hs1, hZ s hs1]
    field_simp
    ring
  have hreal : ∀ x : ℝ, β < x → E x ≠ 0 := by
    intro x hx
    refine mul_ne_zero (zetaMulSub_real_ne_zero hZ1 hZ (by linarith)) ?_
    rcases lt_or_ge x 1 with h | h
    · exact hLreal x hx h
    · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by simpa using h)
  have hE0 := ne_zero_of_partialSum_le ha hβ0 hβ1 hC hS hEd.differentiableOn hreal hlog
  refine ⟨fun s hs hL => ?_, fun s hs h0 => ?_⟩
  · rcases le_or_gt 1 s.re with h1 | h1
    · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) h1 hL
    · exact hE0 s hs (by rw [hE_def]; simp [hL])
  · rcases eq_or_ne s 1 with rfl | hs1
    · exact riemannZeta_ne_zero_of_one_le_re (by simp) h0
    · exact hE0 s hs (by rw [hE_def]; simp [hZ s hs1, h0])

open RiemannLab.EM (chi4 chi4_ne_one)

lemma one_add_chi4_nonneg (n : ℕ) : 0 ≤ 1 + chi4 n := by
  have h : chi4 n = ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℂ) := by
    simp [RiemannLab.EM.chi4, MulChar.ringHomComp_apply]
  rcases ZMod.isQuadratic_χ₄ (n : ZMod 4) with h0 | h1 | h2
  · rw [h, h0]; simp
  · rw [h, h1]; norm_num
  · rw [h, h2]; simp

/-- **Candidate A.** If `ψ(n) + ψ(n, χ₋₄) ≤ n + C n^β` for all `n ≥ 1` (`0 < β < 1`, `C ≥ 0`),
then `L(s, χ₋₄)` and `ζ(s)` have no zeros on `Re s > β`. All other hypotheses are discharged. -/
theorem zeroFree_chi4_of_psi_le {β C : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re ≤ n + C * (n : ℝ) ^ β) :
    ZeroFreeRe chi4 β ∧ ∀ s : ℂ, β < s.re → riemannZeta s ≠ 0 :=
  zeroFree_of_psi_twist_le chi4 chi4_ne_one one_add_chi4_nonneg hβ0 hβ1 hC
    (fun x hx _ => LFunction_chi4_real_ne_zero (by linarith)) hψ

/-- Candidate A ⇒ Pick positivity of the counterterm of `χ₋₄` on `((1+β)/2, 1) ∩ (3/4, 1)`. -/
theorem counterterm_pick_psd_chi4_of_psi_le {β C : ℝ} (hβ : β ∈ Ico (1 / 2 : ℝ) 1) (hC : 0 ≤ C)
    (hψ : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re ≤ n + C * (n : ℝ) ^ β)
    {n : ℕ} (a ξ : Fin n → ℝ) (ha : ∀ j, a j ∈ Ioo ((1 + β) / 2) 1 ∩ Ioo (3 / 4 : ℝ) 1) :
    0 ≤ ∑ j, ∑ k, ξ j * ξ k * counterterm chi4 ((a j + a k) / 2) :=
  counterterm_pick_psd_of_zeroFree chi4 chi4_ne_one hβ
    (zeroFree_chi4_of_psi_le (by linarith [hβ.1]) hβ.2 hC hψ).1 a ξ ha

end RiemannLab
