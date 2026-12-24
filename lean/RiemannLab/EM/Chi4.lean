import RiemannLab.EM.Hurwitz

/-!
# The character `χ₋₄` and its L-function via Hurwitz zeta (Step 4, Track 2, PR 2)

* `chi4 : DirichletCharacter ℂ 4`, built from Mathlib's `ZMod.χ₄ : MulChar (ZMod 4) ℤ`;
  `chi4_ne_one`, `chi4_isPrimitive`, values `chi4_one`, `chi4_three`, `chi4_zero`, `chi4_two`.
* Bridge (b): `LFunction_chi4_eq`: `L(s, χ₋₄) = 4^{-s} (ζ(s, 1/4) - ζ(s, 3/4))` for all `s`
  (it is the definition `ZMod.LFunction` unfolded; mpmath at `s = 1/2 + 14i`: both sides
  `1.5371154384… + 1.3434514268… i`), and `LFunction_chi4_eq_em` its Euler–Maclaurin form.

**Status.** Proved.
-/

namespace RiemannLab.EM

open Complex HurwitzZeta DirichletCharacter

/-- The non-principal character mod 4, with values in `ℂ`. -/
def chi4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem chi4_zero : chi4 0 = 0 := by
  simp [chi4, MulChar.ringHomComp_apply]

theorem chi4_one : chi4 1 = 1 := map_one _

theorem chi4_two : chi4 2 = 0 := by
  rw [chi4, MulChar.ringHomComp_apply, show ZMod.χ₄ 2 = 0 by decide, map_zero]

theorem chi4_three : chi4 3 = -1 := by
  rw [chi4, MulChar.ringHomComp_apply, show ZMod.χ₄ 3 = -1 by decide]
  simp

theorem chi4_ne_one : chi4 ≠ 1 := by
  intro h
  have h3 : IsUnit (3 : ZMod 4) := by decide
  have := chi4_three
  rw [h, MulChar.one_apply h3] at this
  norm_num at this

theorem chi4_isPrimitive : chi4.IsPrimitive := by
  rw [isPrimitive_def]
  have hd : conductor chi4 ∈ Nat.divisors 4 :=
    Nat.mem_divisors.2 ⟨conductor_dvd_level chi4, by norm_num⟩
  have h4 : Nat.divisors 4 = {1, 2, 4} := by decide
  rw [h4] at hd
  have hnot : ¬ conductor chi4 ∣ 2 := by
    intro h2
    obtain ⟨h, χ₀, hχ₀⟩ := FactorsThrough.mono chi4 (factorsThrough_conductor chi4) h2 (by norm_num)
    have e3 := changeLevel_eq_cast_of_dvd' χ₀ h (a := 3) (by norm_num)
    have e1 := changeLevel_eq_cast_of_dvd' χ₀ h (a := 1) (by norm_num)
    rw [← hχ₀] at e3 e1
    have h31 : ((3 : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by decide
    rw [h31, ← e1] at e3
    have := chi4_three
    rw [show ((3 : ℤ) : ZMod 4) = 3 by rfl] at e3
    rw [e3, show ((1 : ℤ) : ZMod 4) = 1 by rfl, chi4_one] at this
    norm_num at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with h | h | h
  · exact absurd (by rw [h]; exact one_dvd 2) hnot
  · exact absurd (by rw [h]) hnot
  · exact h

/-- Bridge (b): `L(s, χ₋₄) = 4^{-s} (ζ(s, 1/4) - ζ(s, 3/4))`, for every `s`. -/
theorem LFunction_chi4_eq (s : ℂ) :
    LFunction chi4 s =
      (4 : ℂ) ^ (-s) * (hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) s -
        hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) s) := by
  show ZMod.LFunction chi4 s = _
  rw [ZMod.LFunction]
  have key : ∀ f : ZMod 4 → ℂ, ∑ j, f j = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  rw [key]
  rw [chi4_zero, chi4_one, chi4_two, chi4_three]
  have h1 : ZMod.toAddCircle (1 : ZMod 4) = ((1 / 4 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply, show ZMod.val (1 : ZMod 4) = 1 from rfl]
    norm_num
  have h3 : ZMod.toAddCircle (3 : ZMod 4) = ((3 / 4 : ℝ) : UnitAddCircle) := by
    rw [ZMod.toAddCircle_apply, show ZMod.val (3 : ZMod 4) = 3 from rfl]
    norm_num
  rw [h1, h3, Nat.cast_ofNat]
  ring

theorem differentiable_LFunction_chi4 : Differentiable ℂ (LFunction chi4) :=
  differentiable_LFunction chi4_ne_one

/-- Euler–Maclaurin form of `L(s, χ₋₄)` on `Re s > 1 - 2K`, `s ≠ 1`. -/
theorem LFunction_chi4_eq_em {s : ℂ} (N : ℕ) {K : ℕ} (hK : 1 ≤ K) (hs1 : s ≠ 1)
    (hs : 1 - 2 * (K : ℝ) < s.re) :
    LFunction chi4 s =
      (4 : ℂ) ^ (-s) * ((emMain s (1 / 4) N K + emRem s (1 / 4) N K) -
        (emMain s (3 / 4) N K + emRem s (3 / 4) N K)) := by
  rw [LFunction_chi4_eq, hurwitzZeta_eq_em (by norm_num) (by norm_num) N hK hs1 hs,
    hurwitzZeta_eq_em (by norm_num) (by norm_num) N hK hs1 hs]

end RiemannLab.EM
