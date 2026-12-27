import RiemannLab.TowerTheta
import RiemannLab.TowerRateZeros
import RiemannLab.ConverseEndpoint

/-!
# Step 4, Track 1: the tower tail exponent equals `2α - 1 - Θ_χ`

`TailRate χ α e`: the tower at `α` is square-summable and `Σ_{m≥n} |c_m(α)|² ≤ C n^{-e}` for `n ≥ 1`.

* Every `e < 2α - 1 - Θ_χ` is a tail rate (`tailRate_of_lt_theta`, unconditional, explicit constant
  via `tower_tail_theta_explicit`).
* Every tail rate `e > 0` gives `Re ρ ≤ 2α - 1 - min(e, α - 1/2)` for all zeros (`re_le_of_tailRate`):
  an unconditional improvement of the exponent is a zero-free region. Consequences: `quasiGRH_of_tailRate`,
  and `grh_of_tailRate`: the GRH rate `e = 2α - 3/2` at one `α ∈ (3/4, 1]` already implies GRH.
* For `3/4 < α < 1` (primitive `χ`, zeros nonempty, `Θ_χ < 2α - 1`): `tail_exponent_eq_theta`, the supremum of the
  tail rates is exactly `2α - 1 - Θ_χ`. At `α = 1` the same holds for rates capped at `1/2`
  (`tail_exponent_eq_theta_one`).

The hypothesis `(zeros χ).Nonempty` is as in `isGLB_normFinite`: true, but not in Mathlib.

**Proved here (no `sorry`).** All results below.
-/

open Set

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- The tower at `α` has tail rate `n^{-e}`. -/
def TailRate (χ : DirichletCharacter ℂ N) (α e : ℝ) : Prop :=
  Summable (fun m => ‖towerCoeff χ α m‖ ^ 2) ∧
    ∃ C, ∀ n : ℕ, 1 ≤ n → ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (-e)

theorem tailRate_of_lt_theta (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α e : ℝ}
    (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (he0 : 0 ≤ e) (he : e < 2 * α - 1 - Theta χ) :
    TailRate χ α e := by
  have h12 := half_le_Theta χ
  obtain ⟨hα1, hα2⟩ := hα
  set Θ := Theta χ with hΘdef
  set α' : ℝ := ((1 + Θ) / 2 + (α - e / 2)) / 2 with hα'def
  have hα'1 : 3 / 4 < α' := by rw [hα'def]; linarith
  have hα'2 : α' < α := by rw [hα'def]; linarith
  have hΘ' : Θ < 2 * α' - 1 := by rw [hα'def]; linarith
  have hexp : 2 * α' - 2 * α ≤ -e := by rw [hα'def]; linarith
  obtain ⟨hsum, C, hC⟩ := tower_tail_theta χ hχ ⟨hα1, hα2⟩ ⟨hα'1, hα'2⟩ hΘ'
  refine ⟨hsum, max C 0, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n : ℝ) ^ (2 * α' - 2 * α) ≤ (n : ℝ) ^ (-e) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hexp
  have hp0 : 0 ≤ (n : ℝ) ^ (2 * α' - 2 * α) := Real.rpow_nonneg (by linarith) _
  calc ∑' m, ‖towerCoeff χ α (m + n)‖ ^ 2 ≤ C * (n : ℝ) ^ (2 * α' - 2 * α) := hC n hn
    _ ≤ max C 0 * (n : ℝ) ^ (2 * α' - 2 * α) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
    _ ≤ max C 0 * (n : ℝ) ^ (-e) := mul_le_mul_of_nonneg_left hp (le_max_right _ _)

theorem re_le_of_tailRate (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α e : ℝ}
    (hα : α ∈ Ioc (1 / 2 : ℝ) 1) (he : 0 < e) (h : TailRate χ α e) :
    ∀ ρ ∈ zeros χ, ρ.re ≤ 2 * α - 1 - min e (α - 1 / 2) := by
  exact re_le_of_tower_rate χ hχ hα.1 hα.2 he h.1 h.2

theorem quasiGRH_of_tailRate (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α e : ℝ}
    (hα : α ∈ Ioc (1 / 2 : ℝ) 1) (he : 0 < e) (h : TailRate χ α e) : QuasiGRH χ := by
  unfold QuasiGRH
  have hm : 0 < min e (α - 1 / 2) := lt_min he (by linarith [hα.1])
  have hb : Theta χ ≤ max (2 * α - 1 - min e (α - 1 / 2)) (1 / 2) :=
    Theta_le_of_forall χ (le_max_right _ _) fun ρ hρ =>
      (re_le_of_tailRate χ hχ hα he h ρ hρ).trans (le_max_left _ _)
  have : max (2 * α - 1 - min e (α - 1 / 2)) (1 / 2) < 1 :=
    max_lt (by linarith [hα.2]) (by norm_num)
  linarith

/-- **The GRH rate at one exponent implies GRH.** -/
theorem grh_of_tailRate (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {α : ℝ} (hα : α ∈ Ioc (3 / 4 : ℝ) 1) (h : TailRate χ α (2 * α - 3 / 2)) : GRH χ := by
  have he : 0 < 2 * α - 3 / 2 := by linarith [hα.1]
  have hmin : min (2 * α - 3 / 2) (α - 1 / 2) = 2 * α - 3 / 2 := min_eq_left (by linarith [hα.2])
  have hre := re_le_of_tailRate χ hχ ⟨by linarith [hα.1], hα.2⟩ he h
  rw [hmin] at hre
  have hT : Theta χ ≤ 1 / 2 :=
    Theta_le_of_forall χ le_rfl fun ρ hρ => by linarith [hre ρ hρ]
  exact (Theta_eq_half_iff χ hprim hχ).mp (le_antisymm hT (half_le_Theta χ))

theorem le_of_tailRate (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hne : (zeros χ).Nonempty) {α e : ℝ} (hα : α ∈ Ioo (1 / 2 : ℝ) 1) (h : TailRate χ α e) :
    e ≤ 2 * α - 1 - Theta χ := by
  obtain ⟨ρ₀, hρ₀, hρ₀re⟩ := exists_re_ge_half χ hprim hχ hne
  rcases le_or_gt e 0 with he | he
  · have hlt : ∀ ρ ∈ zeros χ, ρ.re < 2 * α - 1 := by
      intro ρ hρ
      by_contra hc
      rw [not_lt] at hc
      have hdiv := tower_tendsto_atTop_of_zero χ hχ hρ (α := α) (by linarith [hα.1])
        (by linarith)
      obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp hdiv) ((∑' m, ‖towerCoeff χ α m‖ ^ 2) + 1)
        |>.exists
      have := h.1.sum_le_tsum (Finset.range n) (fun m _ => sq_nonneg _)
      linarith
    have h0 := hlt ρ₀ hρ₀
    have hT : Theta χ ≤ 2 * α - 1 :=
      Theta_le_of_forall χ (by linarith) fun ρ hρ => (hlt ρ hρ).le
    linarith
  · have hre := re_le_of_tailRate χ hχ ⟨hα.1, hα.2.le⟩ he h
    have h0 := hre ρ₀ hρ₀
    have hmin : min e (α - 1 / 2) = e := by
      rcases min_choice e (α - 1 / 2) with hm | hm
      · exact hm
      · rw [hm] at h0; linarith [hα.2]
    rw [hmin] at hre h0
    have hT : Theta χ ≤ 2 * α - 1 - e := Theta_le_of_forall χ (by linarith) hre
    linarith

/-- **`tail_exponent_eq_theta`.** For primitive `χ` with a nontrivial zero, `3/4 < α < 1` and
`Θ_χ < 2α - 1`, the optimal tail exponent of the tower is
`2α - 1 - Θ_χ`. -/
theorem tail_exponent_eq_theta (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hne : (zeros χ).Nonempty) {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) (hΘ : Theta χ < 2 * α - 1) :
    IsLUB {e | TailRate χ α e} (2 * α - 1 - Theta χ) := by
  refine ⟨fun e he => le_of_tailRate χ hprim hχ hne ⟨by linarith [hα.1], hα.2⟩ he, ?_⟩
  intro u hu
  by_contra hc
  rw [not_le] at hc
  set e : ℝ := (max u 0 + (2 * α - 1 - Theta χ)) / 2 with hedef
  have hu0 : u ≤ max u 0 := le_max_left _ _
  have h00 : (0 : ℝ) ≤ max u 0 := le_max_right _ _
  have hm : max u 0 < 2 * α - 1 - Theta χ := max_lt hc (by linarith)
  have he0 : 0 ≤ e := by rw [hedef]; linarith
  have he1 : e < 2 * α - 1 - Theta χ := by rw [hedef]; linarith
  have hmem : TailRate χ α e := tailRate_of_lt_theta χ hχ ⟨hα.1, hα.2.le⟩ he0 he1
  have := hu hmem
  have : u < e := by rw [hedef]; linarith
  linarith

/-- At `α = 1`, with rates capped at `1/2`: the optimal capped exponent is `1 - Θ_χ`. -/
theorem tail_exponent_eq_theta_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hΘ : QuasiGRH χ) :
    IsLUB ((fun e => min e (1 / 2)) '' {e | TailRate χ 1 e}) (1 - Theta χ) := by
  unfold QuasiGRH at hΘ
  have h12 := half_le_Theta χ
  refine ⟨?_, ?_⟩
  · rintro x ⟨e, he, rfl⟩
    rcases le_or_gt e 0 with he0 | he0
    · have : min e (1 / 2) ≤ 0 := (min_le_left _ _).trans he0
      linarith
    · have hre := re_le_of_tailRate χ hχ (α := 1) ⟨by norm_num, le_rfl⟩ he0 he
      have hb : ∀ ρ ∈ zeros χ, ρ.re ≤ 1 - min e (1 / 2) := by
        intro ρ hρ
        have := hre ρ hρ
        norm_num at this ⊢
        linarith
      have hT : Theta χ ≤ 1 - min e (1 / 2) :=
        Theta_le_of_forall χ (by linarith [min_le_right e (1 / 2)]) hb
      linarith
  · intro u hu
    by_contra hc
    rw [not_le] at hc
    set e : ℝ := (max u 0 + (1 - Theta χ)) / 2 with hedef
    have hu0 : u ≤ max u 0 := le_max_left _ _
    have h00 : (0 : ℝ) ≤ max u 0 := le_max_right _ _
    have hm : max u 0 < 1 - Theta χ := max_lt hc (by linarith)
    have he0 : 0 ≤ e := by rw [hedef]; linarith
    have he1 : e < 2 * 1 - 1 - Theta χ := by rw [hedef]; linarith
    have hmem : TailRate χ 1 e :=
      tailRate_of_lt_theta χ hχ ⟨by norm_num, le_rfl⟩ he0 he1
    have hmin : min e (1 / 2) = e := min_eq_left (by linarith)
    have := hu ⟨e, hmem, hmin⟩
    have : u < e := by rw [hedef]; linarith
    linarith

end RiemannLab
