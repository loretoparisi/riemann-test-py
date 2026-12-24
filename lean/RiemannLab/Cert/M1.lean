import RiemannLab.Cert.ZetaCover
import RiemannLab.Cert.LChi4Cover

/-!
# Milestone M1: no zeros of `ζ` with `0 < Im s ≤ 14`, none of `L(·, χ₋₄)` with `0 < Im s ≤ 6`

(Step 4, Track 2, PR 3.) The strip `0 < Re s < 1` is covered by the kernel-checked certificates
`Cert/ZetaCover.lean`, `Cert/LChi4Cover.lean` (closed unit squares `[0, 1] × [k, k + 1]`, each a
binary tree of leaves on which a first-order Taylor model of the Euler–Maclaurin expansion is
bounded away from `0`); `Re s ≥ 1` and `Re s ≤ 0` come from Mathlib
(`riemannZeta_ne_zero_of_one_le_re`, `LFunction_ne_zero_of_one_le_re`,
`riemannZeta_eq_zero_iff_of_re_nonpos`, `LFunction_eq_zero_iff_of_re_nonpos` with
`chi4_isPrimitive`).

**Proved here (no `sorry`).** `riemannZeta_ne_zero_of_im_le_14`,
`LFunction_chi4_ne_zero_of_im_le_6`.
-/

namespace RiemannLab.Cert

open Complex DirichletCharacter RiemannLab.EM

theorem inRect_strip {k : ℕ} {s : ℂ} (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) (hk : (k : ℝ) ≤ s.im)
    (hk' : s.im ≤ k + 1) : inRect 0 ((k : ℤ) * D) D D s := by
  have hD := D_ne
  refine ⟨by simpa using h0, ?_, ?_, ?_⟩
  · have : ((((0 : ℤ) + ((D : ℕ) : ℤ) : ℤ)) : ℝ) / D = 1 := by push_cast; simp [hD]
    rw [this]; exact h1
  · have : ((((k : ℤ) * D : ℤ)) : ℝ) / D = k := by push_cast; field_simp
    rw [this]; exact hk
  · have : ((((k : ℤ) * D + ((D : ℕ) : ℤ) : ℤ)) : ℝ) / D = k + 1 := by push_cast; field_simp
    rw [this]; exact hk'

theorem strip_index {y : ℝ} {n : ℕ} (hy0 : 0 ≤ y) (hyn : y ≤ n) (hn : 0 < n) :
    ∃ k : ℕ, k < n ∧ (k : ℝ) ≤ y ∧ y ≤ k + 1 := by
  rcases lt_or_ge ⌊y⌋₊ n with h | h
  · exact ⟨⌊y⌋₊, h, Nat.floor_le hy0, (Nat.lt_floor_add_one y).le⟩
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · have h1 : ((n - 1 : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ ⌊y⌋₊)
      exact h1.trans (Nat.floor_le hy0)
    · have : ((n - 1 : ℕ) : ℝ) + 1 = n := by
        have : n - 1 + 1 = n := by omega
        exact_mod_cast this
      rw [this]; exact hyn

theorem zeta_ne_zero_rect (s : ℂ) (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) (hi0 : 0 ≤ s.im)
    (hi1 : s.im ≤ 14) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  obtain ⟨k, hk, hk1, hk2⟩ := strip_index (n := 14) hi0 (by exact_mod_cast hi1) (by norm_num)
  exact covOK_sound _ _ ZetaCover.leafF_sound (ZetaCover.treeOf k) 0 _ D D
    (ZetaCover.strips_ok k hk) s (inRect_strip h0 h1 hk1 hk2) hs1

theorem lchi4_ne_zero_rect (s : ℂ) (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) (hi0 : 0 ≤ s.im)
    (hi1 : s.im ≤ 6) (hs1 : s ≠ 1) : LFunction chi4 s ≠ 0 := by
  obtain ⟨k, hk, hk1, hk2⟩ := strip_index (n := 6) hi0 (by exact_mod_cast hi1) (by norm_num)
  exact covOK_sound _ _ LChi4Cover.leafF_sound (LChi4Cover.treeOf k) 0 _ D D
    (LChi4Cover.strips_ok k hk) s (inRect_strip h0 h1 hk1 hk2) hs1

/-- **M1 for `ζ`**: no zeros with `0 < Im s ≤ 14`. -/
theorem riemannZeta_ne_zero_of_im_le_14 :
    ∀ s : ℂ, 0 < s.im → s.im ≤ 14 → riemannZeta s ≠ 0 := by
  intro s h0 h14
  have hs1 : s ≠ 1 := by rintro rfl; simp at h0
  rcases le_or_gt 1 s.re with h | h
  · exact riemannZeta_ne_zero_of_one_le_re h
  rcases le_or_gt s.re 0 with h' | h'
  · intro hz
    obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos h').mp hz
    rw [hn] at h0
    simp at h0
  · exact zeta_ne_zero_rect s h'.le h.le h0.le h14 hs1

/-- **M1 for `χ₋₄`**: no zeros of `L(s, χ₋₄)` with `0 < Im s ≤ 6`. -/
theorem LFunction_chi4_ne_zero_of_im_le_6 :
    ∀ s : ℂ, 0 < s.im → s.im ≤ 6 → LFunction chi4 s ≠ 0 := by
  intro s h0 h6
  have hs1 : s ≠ 1 := by rintro rfl; simp at h0
  rcases le_or_gt 1 s.re with h | h
  · exact LFunction_ne_zero_of_one_le_re chi4 (.inl chi4_ne_one) h
  rcases le_or_gt s.re 0 with h' | h'
  · intro hz
    obtain ⟨hg, -⟩ := (LFunction_eq_zero_iff_of_re_nonpos chi4_isPrimitive h').mp hz
    unfold gammaFactor at hg
    split_ifs at hg
    · obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg
      rw [hn] at h0; simp at h0
    · obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg
      have : s = -(2 * n) - 1 := by rw [← hn]; ring
      rw [this] at h0; simp at h0
  · exact lchi4_ne_zero_rect s h'.le h.le h0.le h6 hs1

end RiemannLab.Cert
