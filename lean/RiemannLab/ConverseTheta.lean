import RiemannLab.ZeroFreeNorm
import RiemannLab.Converse

/-!
# `Θ_χ` and the weighted norms of `M_χ`

`Theta χ = sup Re ρ` over the nontrivial zeros (with `1/2` adjoined). We show that the weighted
norm `∫₀^∞ |M_χ|² x^{1-2α} dx` is finite for `Θ_χ < 2α - 1 < 1` and that finiteness forces every
zero to satisfy `Re ρ ≤ 2α - 1`. Consequently `(1 + Θ_χ)/2` is the infimum of the `α` with finite
norm (under quasi-GRH), the set is empty iff quasi-GRH fails, and GRH is recovered as `Θ_χ = 1/2`.
-/

open Complex MeasureTheory Set DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]


/-- `Θ_χ = sup Re ρ` over the nontrivial zeros, with `1/2` adjoined so the set is nonempty. -/
def Theta (χ : DirichletCharacter ℂ N) : ℝ := sSup (insert (1 / 2 : ℝ) (Complex.re '' zeros χ))

/-- Quasi-GRH: the zeros stay a fixed distance from `Re s = 1`. -/
def QuasiGRH (χ : DirichletCharacter ℂ N) : Prop := Theta χ < 1

lemma bddAbove_Theta_set (χ : DirichletCharacter ℂ N) :
    BddAbove (insert (1 / 2 : ℝ) (Complex.re '' zeros χ)) := by
  refine ⟨1, ?_⟩
  rintro x (rfl | ⟨ρ, hρ, rfl⟩)
  · norm_num
  · exact hρ.2.1.le

lemma re_le_Theta (χ : DirichletCharacter ℂ N) {ρ : ℂ} (hρ : ρ ∈ zeros χ) : ρ.re ≤ Theta χ :=
  le_csSup (bddAbove_Theta_set χ) (mem_insert_of_mem _ ⟨ρ, hρ, rfl⟩)

lemma half_le_Theta (χ : DirichletCharacter ℂ N) : 1 / 2 ≤ Theta χ :=
  le_csSup (bddAbove_Theta_set χ) (mem_insert _ _)

lemma Theta_le_of_forall (χ : DirichletCharacter ℂ N) {b : ℝ} (hb : 1 / 2 ≤ b)
    (h : ∀ ρ ∈ zeros χ, ρ.re ≤ b) : Theta χ ≤ b := by
  refine csSup_le (insert_nonempty _ _) ?_
  rintro x (rfl | ⟨ρ, hρ, rfl⟩)
  · exact hb
  · exact h ρ hρ

lemma Theta_le_one (χ : DirichletCharacter ℂ N) : Theta χ ≤ 1 :=
  Theta_le_of_forall χ (by norm_num) fun _ hρ => hρ.2.1.le

theorem zeroFreeRe_Theta (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : ZeroFreeRe χ (Theta χ) := by
  intro w hw hL
  have h12 := half_le_Theta χ
  rcases le_or_gt 1 w.re with h1 | h1
  · exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h1 hL
  · have hmem : w ∈ zeros χ := ⟨by linarith, h1, hL⟩
    linarith [re_le_Theta χ hmem]

theorem Theta_eq_half_iff (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    Theta χ = 1 / 2 ↔ GRH χ := by
  constructor
  · intro hT ρ h0 h1 hL
    have hρ : ρ ∈ zeros χ := ⟨h0, h1, hL⟩
    have ha := re_le_Theta χ hρ
    have hb := re_le_Theta χ (conj_one_sub_mem_zeros χ hprim hχ hρ)
    rw [conj_re, sub_re, one_re] at hb
    linarith
  · intro hG
    exact le_antisymm (Theta_le_of_forall χ le_rfl fun ρ hρ => (hG ρ hρ.1 hρ.2.1 hρ.2.2).le)
      (half_le_Theta χ)

theorem zeroFreeRe_half_iff (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    ZeroFreeRe χ (1 / 2) ↔ GRH χ := by
  constructor
  · intro hz
    rw [← Theta_eq_half_iff χ hprim hχ]
    refine le_antisymm (Theta_le_of_forall χ le_rfl fun ρ hρ => ?_) (half_le_Theta χ)
    by_contra h
    exact hz ρ (lt_of_not_ge h) hρ.2.2
  · exact zeroFreeRe_of_GRH χ hχ

/-- With at least one nontrivial zero, the reflected pair gives a zero with `Re ρ ≥ 1/2`, so `Θ`
is the true sup. -/
lemma exists_re_ge_half (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hne : (zeros χ).Nonempty) : ∃ ρ ∈ zeros χ, 1 / 2 ≤ ρ.re := by
  obtain ⟨ρ, hρ⟩ := hne
  rcases le_or_gt (1 / 2) ρ.re with h | h
  · exact ⟨ρ, hρ, h⟩
  · refine ⟨_, conj_one_sub_mem_zeros χ hprim hχ hρ, ?_⟩
    rw [conj_re, sub_re, one_re]
    linarith

/-- **The iff.** -/
theorem normFinite_iff (χ : DirichletCharacter ℂ N) (_hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {α : ℝ} :
    (Theta χ < 2 * α - 1 ∧ α < 1 → NormFinite χ α) ∧
    (NormFinite χ α → α < 1 ∧ ∀ ρ ∈ zeros χ, ρ.re ≤ 2 * α - 1) := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, re_le_of_normFinite χ hχ⟩
  have h12 := half_le_Theta χ
  exact integrableOn_M_of_zeroFree χ hχ (by linarith) (by linarith) (zeroFreeRe_Theta χ hχ)
    (by linarith) h2

/-- **Θ from the norm.** `(1 + Θ_χ)/2` is the infimum of the `α` with finite norm. The hypothesis
`(zeros χ).Nonempty` is true unconditionally (L(s, χ) has infinitely many nontrivial zeros) but is
not formalized in Mathlib; it makes `Θ_χ` the true supremum rather than the adjoined `1/2`. -/
theorem isGLB_normFinite (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hq : QuasiGRH χ) (hne : (zeros χ).Nonempty) :
    IsGLB {α | NormFinite χ α} ((1 + Theta χ) / 2) := by
  unfold QuasiGRH at hq
  refine ⟨fun α hα => ?_, fun b hb => ?_⟩
  · obtain ⟨_, hre⟩ := (normFinite_iff χ hprim hχ).2 hα
    obtain ⟨ρ, hρ, hρh⟩ := exists_re_ge_half χ hprim hχ hne
    have hb : 1 / 2 ≤ 2 * α - 1 := le_trans hρh (hre ρ hρ)
    have := Theta_le_of_forall χ hb hre
    linarith
  · by_contra hlt
    rw [not_le] at hlt
    set m := min b 1 with hm
    have hm1 : (1 + Theta χ) / 2 < m := lt_min hlt (by linarith)
    have hmb : m ≤ b := min_le_left _ _
    have hm1' : m ≤ 1 := min_le_right _ _
    set α := ((1 + Theta χ) / 2 + m) / 2 with hα
    have hαs : α ∈ {α | NormFinite χ α} :=
      (normFinite_iff χ hprim hχ).1 ⟨by linarith, by linarith⟩
    have := hb hαs
    linarith

theorem normFinite_eq_empty_iff (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) : {α | NormFinite χ α} = ∅ ↔ ¬ QuasiGRH χ := by
  unfold QuasiGRH
  constructor
  · intro hE hq
    have hmem : (3 + Theta χ) / 4 ∈ {α | NormFinite χ α} :=
      (normFinite_iff χ hprim hχ).1 ⟨by linarith, by linarith⟩
    rw [hE] at hmem
    exact hmem
  · intro hq
    rw [not_lt] at hq
    rw [eq_empty_iff_forall_notMem]
    intro α hα
    obtain ⟨hα1, hre⟩ := (normFinite_iff χ hprim hχ).2 hα
    have := Theta_le_of_forall χ (le_max_left (1 / 2) (2 * α - 1))
      fun ρ hρ => le_trans (hre ρ hρ) (le_max_right _ _)
    have hmax : max (1 / 2) (2 * α - 1) < 1 := max_lt (by norm_num) (by linarith)
    linarith

/-- Sanity check: re-derives `grh_iff_finite_norm` through `Θ`. -/
theorem grh_iff_normFinite (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    GRH χ ↔ ∀ α ∈ Ioo (3 / 4 : ℝ) 1, NormFinite χ α := by
  rw [← Theta_eq_half_iff χ hprim hχ]
  constructor
  · rintro hT α ⟨h1, h2⟩
    exact (normFinite_iff χ hprim hχ).1 ⟨by rw [hT]; linarith, h2⟩
  · intro h
    refine le_antisymm (Theta_le_of_forall χ le_rfl fun ρ hρ => ?_) (half_le_Theta χ)
    by_contra hgt
    rw [not_le] at hgt
    have hρ1 := hρ.2.1
    have hα : (1 + (1 / 2 + ρ.re) / 2) / 2 ∈ Ioo (3 / 4 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have := ((normFinite_iff χ hprim hχ).2 (h _ hα)).2 ρ hρ
    linarith

end RiemannLab
