import RiemannLab.ConverseTheta
import RiemannLab.ContourShift

/-!
# Unconditional statements around `Θ_χ`

What can be said about the zeros of `L(s, χ)` and the weighted norms of `M_χ` without any hypothesis.

* `normFinite_nonempty_iff`: a finite weighted norm at *some* `α` holds iff quasi-GRH (`Θ_χ < 1`).
  So no finite-norm statement is unconditional unless the zeros stay a fixed distance from `Re s = 1`.
* `exists_Theta_lowHeight_lt_one`: the zeros of bounded height `|Im ρ| ≤ T` stay left of a line
  `Re s = θ < 1` (ineffective: `θ` depends on `χ` and `T` through the finitely many zeros).
* `exists_max_real_zero_lt_one`: the real zeros in `(0, 1)` (the Siegel slot) stay below some `θ < 1`.
-/

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- **Finite norm somewhere ⇔ quasi-GRH.** No finite-norm statement at any `α` can hold
unconditionally unless the zeros stay a fixed distance from `Re s = 1`. -/
theorem normFinite_nonempty_iff (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    (∃ α, NormFinite χ α) ↔ QuasiGRH χ := by
  have h := normFinite_eq_empty_iff χ hχ
  rw [← not_iff_not, ← h, Set.eq_empty_iff_forall_notMem]
  simp

/-- **Zeros of bounded height stay left of `Re s = 1`** (ineffective): for every height `T` there is
`θ < 1` with `Re ρ ≤ θ` for all nontrivial zeros `ρ` with `|Im ρ| ≤ T`. -/
theorem exists_Theta_lowHeight_lt_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (T : ℝ) :
    ∃ θ < 1, ∀ ρ ∈ zeros χ, |ρ.im| ≤ T → ρ.re ≤ θ := by
  have hfin := finite_zeros_band χ hχ (-T) T
  let F : Finset ℝ := insert (1 / 2 : ℝ) (hfin.toFinset.image Complex.re)
  have hne : F.Nonempty := Finset.insert_nonempty _ _
  refine ⟨F.max' hne, ?_, ?_⟩
  · rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · norm_num
    · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hy
      exact ((hfin.mem_toFinset).1 hρ).1.2.1
  · intro ρ hρ hT
    apply F.le_max'
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image_of_mem
    rw [hfin.mem_toFinset]
    exact ⟨hρ, (abs_le.1 hT).1, (abs_le.1 hT).2⟩

/-- **The largest real zero** (Siegel slot): the real nontrivial zeros, which lie in `(0, 1)`,
stay below some `θ < 1`. -/
theorem exists_max_real_zero_lt_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ θ < 1, ∀ ρ ∈ zeros χ, ρ.im = 0 → ρ.re ≤ θ := by
  obtain ⟨θ, hθ, h⟩ := exists_Theta_lowHeight_lt_one χ hχ 0
  exact ⟨θ, hθ, fun ρ hρ him => h ρ hρ (by simp [him])⟩

end RiemannLab
