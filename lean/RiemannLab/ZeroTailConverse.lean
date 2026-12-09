import RiemannLab.GRHOnlyTail
import RiemannLab.BlowupLower

/-!
# The converse at `X = 1`: the finite blow-up law forces `ZeroTailSmall`

`ZeroTailSmallOn χ K {1}` says that the zeros above height `T` carry at most `ε` of the rescaled
norm `(α - 3/4)^{2K-1} ∫₁^∞ |f_χ|² x^{1-2α} dx` as `α ↓ 3/4`. By `xcutoff_law_of_tailSmallOn` it
gives the blow-up law at `X = 1`. Here we prove the converse: if
`Σ_{mult ρ = K} |zeroCoef χ ρ (K-1)|² < ∞` and the rescaled norm tends to `blowupConst χ K`, then
`ZeroTailSmallOn χ K {1}` holds.

The key step is the cross term. For a zero `ρ`, `p = (1-ρ)/2`, the pairing of `f_χ` with
`x^{-conj p} (log x)^j` on `x > 1` is, by Fubini and the Mellin inversion formula for `f_χ`,
`(1/2π) ∫ H(s) j! / conj(p - s)^{j+1} dy` on the line `s = 1 - α + iy`. Near `p`,
`H(s) ≈ ψ(p) / (s - p)^{mult ρ}`, and the rescaled pairing tends to
`topConst K · zeroCoef χ ρ (K-1)` for the top coefficient and to `0` otherwise.
-/

open Complex Filter Topology MeasureTheory Set
open scoped Nat

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-! ### The Mellin form of the pairing -/

/-- The point `1 - α + iy` of the line `Re s = 1 - α`. -/
def sL (α y : ℝ) : ℂ := ((1 - α : ℝ) : ℂ) + y * I

/-- The Mellin transform of `x^{-conj p} (log x)^j 1_{x > 1}` against the weight, on the line. -/
def kerL (p : ℂ) (j : ℕ) (α y : ℝ) : ℂ := (j ! : ℂ) / (starRingEnd ℂ (p - sL α y)) ^ (j + 1)

/-- The pairing `∫₁^∞ f_χ(x) (log x)^j x^{-conj p} x^{1-2α} dx`. -/
def pairX (χ : DirichletCharacter ℂ N) (p : ℂ) (j : ℕ) (α : ℝ) : ℂ :=
  ∫ x in Ioi (1:ℝ), fM χ x *
    ((Real.log x : ℂ) ^ j * (x : ℂ) ^ (-(starRingEnd ℂ p) + ((1 - 2 * α : ℝ) : ℂ)))

lemma conj_sub_sL (p : ℂ) (α y : ℝ) :
    starRingEnd ℂ (p - sL α y) =
      -((-(starRingEnd ℂ p) + ((1 - 2 * α : ℝ) : ℂ)) - sL α y + 1) := by
  apply Complex.ext <;> simp [sL] <;> ring

/-- **The pairing on the Mellin side.** Under GRH, for `α ∈ (3/4, 1)` and `Re p = 1/4`,
`pairX χ p j α = (1/2π) ∫ H(1 - α + iy) j! / conj(p - (1 - α + iy))^{j+1} dy`. -/
theorem pairX_eq (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {p : ℂ}
    (hp : p.re = 1 / 4) (j : ℕ) {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) :
    pairX χ p j α = (1 / (2 * Real.pi)) • ∫ y : ℝ, H χ (sL α y) * kerL p j α y := by
  have hc0 : 0 < 1 - α := by linarith [hα.2]
  have hc1 : 1 - α < 1 / 4 := by linarith [hα.1]
  obtain ⟨hHi, -⟩ := H_line_mem χ hχ hGRH hc0 hc1
  have hHi' : Integrable fun y : ℝ => H χ (sL α y) := hHi
  set w0 : ℂ := -(starRingEnd ℂ p) + ((1 - 2 * α : ℝ) : ℂ) with hw0
  set F : ℝ → ℝ → ℂ := fun x y =>
    H χ (sL α y) * ((Real.log x : ℂ) ^ j * (x : ℂ) ^ (w0 - sL α y)) with hF
  -- the exponent
  have hre : ∀ y : ℝ, (w0 - sL α y).re = -1 / 4 - α := by
    intro y; simp [hw0, sL, hp]; ring
  have hre' : ∀ y : ℝ, (w0 - sL α y).re < -1 := fun y => by rw [hre]; linarith [hα.1]
  -- the integrand on `x > 1`
  have hpt : ∀ x : ℝ, 1 < x → fM χ x * ((Real.log x : ℂ) ^ j * (x : ℂ) ^ w0) =
      (1 / (2 * Real.pi)) • ∫ y : ℝ, F x y := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    rw [fM_eq_mellinInv χ hχ hGRH hc0 hc1 (by linarith : (0:ℝ) < x), smul_mul_assoc,
      ← integral_mul_const]
    refine congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℝ) • z) ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hF, smul_eq_mul, sL]
    rw [sub_eq_add_neg w0, cpow_add _ _ hx0]
    ring
  -- integrability on the product
  set a : ℝ → ℝ := fun x => ‖(Real.log x : ℂ) ^ j * (x : ℂ) ^ (w0 - ((1 - α : ℝ) : ℂ))‖ with ha
  have hai : IntegrableOn a (Ioi 1) := by
    have hw : (w0 - ((1 - α : ℝ) : ℂ)).re < -1 := by
      have := hre' 0; simpa [sL] using this
    exact (integrableOn_log_pow_cpow j hw).norm
  have hFi : Integrable (Function.uncurry F) ((volume.restrict (Ioi (1:ℝ))).prod volume) := by
    have hprod := hai.integrable.mul_prod hHi'.norm
    refine hprod.mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => H χ (sL α z.2))
          ((volume.restrict (Ioi (1:ℝ))).prod volume) :=
        hHi'.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have h2 : Measurable fun z : ℝ × ℝ =>
          (Real.log z.1 : ℂ) ^ j * (z.1 : ℂ) ^ (w0 - sL α z.2) := by
        unfold sL; fun_prop
      exact h1.mul h2.aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (1:ℝ))))] with z hz
      have hz0 : (0:ℝ) < z.1 := lt_trans one_pos hz
      simp only [Function.uncurry, hF, ha, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_norm]
      rw [norm_cpow_eq_rpow_re_of_pos hz0, norm_cpow_eq_rpow_re_of_pos hz0]
      have : (w0 - sL α z.2).re = (w0 - ((1 - α : ℝ) : ℂ)).re := by simp [sL]
      rw [this]
      exact le_of_eq (by ring)
  -- Fubini
  calc pairX χ p j α = ∫ x in Ioi (1:ℝ), (1 / (2 * Real.pi)) • ∫ y : ℝ, F x y :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx => hpt x hx
    _ = (1 / (2 * Real.pi)) • ∫ x in Ioi (1:ℝ), ∫ y : ℝ, F x y := integral_smul _ _
    _ = (1 / (2 * Real.pi)) • ∫ y : ℝ, ∫ x in Ioi (1:ℝ), F x y := by
        rw [integral_integral_swap hFi]
    _ = (1 / (2 * Real.pi)) • ∫ y : ℝ, H χ (sL α y) * kerL p j α y := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hF]
        rw [integral_const_mul, integral_log_pow_cpow j (hre' y), kerL, conj_sub_sL]

end RiemannLab
