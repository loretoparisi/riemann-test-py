import RiemannLab.Cert.M3

/-!
# `L(·, χ₋₄)` does not vanish at the height of the first zeta zero

Unconditional consequence of the Track 2 certificate `Cert/M3.lean` (`N(15) = 3` for `χ₋₄`).

* `LFunction_chi4_ne_zero_of_zeta_first_zero`: for `14.134 < γ < 14.135`,
  `L(1/2 + iγ, χ₋₄) ≠ 0`. The only zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 15` have heights in
  `(6.020, 6.021)`, `(10.243, 10.244)`, `(12.988, 12.989)` (`LFunction_chi4_zeros_im_le_15`).

**Proved here (no `sorry`).**
-/

open Complex DirichletCharacter

namespace RiemannLab

open RiemannLab.EM (chi4)

/-- `L(1/2 + iγ, χ₋₄) ≠ 0` for `γ ∈ (14.134, 14.135)` (the window of the first zeta zero). -/
theorem LFunction_chi4_ne_zero_of_zeta_first_zero :
    ∀ γ : ℝ, 14134 / 1000 < γ → γ < 14135 / 1000 → LFunction chi4 (1 / 2 + γ * I) ≠ 0 := by
  intro γ h0 h1 hz
  obtain ⟨γ₁, γ₂, γ₃, -, b1, -, b2, -, b3, hset, -⟩ := Cert.LFunction_chi4_zeros_im_le_15
  have hmem : (1 / 2 + γ * I : ℂ) ∈
      {s : ℂ | LFunction chi4 s = 0 ∧ 0 < s.im ∧ s.im ≤ 15} :=
    ⟨hz, by simp; linarith, by simp; linarith⟩
  rw [hset] at hmem
  rcases hmem with h | h | h <;>
  · have := congrArg Complex.im h
    simp at this
    linarith

end RiemannLab
