import RiemannLab.TailExponent
import RiemannLab.Endpoint

/-!
# Track 1 at the endpoint `α = 1` (unconditional)

At `α = 1` the tower is square-summable for every nontrivial `χ` (Parseval,
`tower_hasSum_counterterm_one'`), so `0` is always a tail rate (`tailRate_one_zero`). A rate `e > 0`
exists exactly under `QuasiGRH χ` (`exists_tailRate_one_pos_iff`). With rates capped at `1/2`, the
optimal capped exponent is `1 - Θ_χ` with no hypothesis on the zeros (`tail_exponent_eq_theta_one'`;
for `Θ_χ = 1` it is `0`).

Not proved: the uncapped statement at `α = 1`. The transfer error `n^{-(2α-1)/2} = n^{-1/2}` of
`integral_tail_le_tower_tail` hides rates beyond `1/2`, so under GRH a rate `e > 1/2` at `α = 1` is
neither excluded nor shown.

**Proved here (no `sorry`).** `tailRate_one_zero`, `exists_tailRate_one_pos_iff`,
`tail_exponent_eq_theta_one'`.
-/

open Set

namespace RiemannLab

variable {N : ℕ} [NeZero N]

theorem tailRate_one_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : TailRate χ 1 0 := by
  have hs := (tower_hasSum_counterterm_one' χ hχ).summable
  refine ⟨hs, ∑' m, ‖towerCoeff χ 1 m‖ ^ 2, fun n _ => ?_⟩
  rw [neg_zero, Real.rpow_zero, mul_one]
  have h := (hs.sum_add_tsum_nat_add n).symm
  have h0 : 0 ≤ ∑ i ∈ Finset.range n, ‖towerCoeff χ 1 i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem exists_tailRate_one_pos_iff (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    (∃ e, 0 < e ∧ TailRate χ 1 e) ↔ QuasiGRH χ := by
  constructor
  · rintro ⟨e, he, h⟩
    exact quasiGRH_of_tailRate χ hχ ⟨by norm_num, le_rfl⟩ he h
  · intro hq
    unfold QuasiGRH at hq
    refine ⟨(1 - Theta χ) / 2, by linarith, tailRate_of_lt_theta χ hχ ⟨by norm_num, le_rfl⟩
      (by linarith) (by linarith)⟩

/-- **Capped endpoint, unconditional.** -/
theorem tail_exponent_eq_theta_one' (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    IsLUB ((fun e => min e (1 / 2)) '' {e | TailRate χ 1 e}) (1 - Theta χ) := by
  by_cases hq : QuasiGRH χ
  · exact tail_exponent_eq_theta_one χ hχ hq
  · have hΘ : Theta χ = 1 := by
      unfold QuasiGRH at hq
      exact le_antisymm (Theta_le_one χ) (not_lt.mp hq)
    rw [hΘ, sub_self]
    refine ⟨?_, fun u hu => ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      by_contra hlt
      have he0 : 0 < e := lt_of_lt_of_le (not_le.mp hlt) (min_le_left _ _)
      exact hq ((exists_tailRate_one_pos_iff χ hχ).1 ⟨e, he0, he⟩)
    · have := hu ⟨0, tailRate_one_zero χ hχ, rfl⟩
      simpa using this

end RiemannLab
