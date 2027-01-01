import RiemannLab.Chi4BoxZeroFree
import RiemannLab.Chi4PickTruncAllHeights

/-!
# Truncated Pick positivity for `χ₋₄`: the full node window on the certified range

**Honesty label (CLASSICAL batch).** Unconditional, effective, finite-height statement. It is
**not** `PickHypF`, **not** `ZeroFreeRe`, and **not** GRH.

`countertermTrunc_pick_ge_chi4_all_heights` (`Chi4PickTruncAllHeights.lean`, PR #127) gives, at a
good height `Y` near every `Y₀ ≥ 1/4`, truncated Pick positivity up to `−K e^{−πY}` with explicit
`K`, but only for nodes with `2a_j − 1 > 1 − 1/(40000 log(2Y + 3))`, i.e. `a_j > 0.99998…`.
`countertermTrunc_pick_ge_chi4` (`Chi4BoxZeroFree.lean`) gives the full window `a_j ∈ (3/4, 1)`
for `2Y ≤ 91`, but keeps the edge bound `‖1/L‖ ≤ M` as a hypothesis.

Here the two are combined. At the same good height `Y` and with the same explicit `K`, the
admissible window becomes
`1/2 < lo` and (`2Y ≤ 91` or `1 − 1/(40000 log(2Y + 3)) < lo`),
which contains the window of PR #127 at every height and is strictly larger when `2Y ≤ 91`. On
`Y₀ ≤ 45` every node family in `(3/4, 1)` is admissible (`…_cert_full_window`), with no
hypothesis at all.
-/

open Complex Set DirichletCharacter

noncomputable section

namespace RiemannLab

open RiemannLab.EM (chi4 chi4_ne_one)

/-- `L(w, χ₋₄) ≠ 0` on `lo ≤ Re w`, `|Im w| ≤ T`, when `1/2 < lo` and either `T ≤ 91` (the
certificate) or `lo` lies right of the explicit zero-free region at height `T`. -/
theorem LFunction_chi4_ne_zero_box_cert_or_explicit {T lo : ℝ} (hlo2 : 1 / 2 < lo)
    (hwin : T ≤ 91 ∨ 1 - 1 / 40000 / Real.log (T + 3) < lo) :
    ∀ w : ℂ, lo ≤ w.re → |w.im| ≤ T → LFunction chi4 w ≠ 0 := by
  intro w hw hwT
  rcases hwin with h | h
  · exact LFunction_chi4_ne_zero_box_91 w (by linarith) (hwT.trans h)
  · exact LFunction_chi4_ne_zero_box_of_explicit h w hw hwT

/-- **Truncated Pick positivity for `χ₋₄` at every height, enlarged window (unconditional).**
For every `Y₀ ≥ 1/4` there is `Y ∈ [Y₀ − 1/4, Y₀ + 1/4]` such that for all node families
`a_j ∈ (3/4, 1)` with `lo ≤ 2a_j − 1`, where `1/2 < lo` and
(`2Y ≤ 91` or `1 − 1/(40000 log(2Y + 3)) < lo`), and all `0 < σ₀ ≤ 1 − a_j`,
`−K e^{−πY} Σ |ξ_j ξ_k| |a_j − a_k| ≤ Σ ξ_j ξ_k 𝓒_Y((a_j + a_k)/2)`,
`K = (1/π) Γ(σ₀)² (exp(goodExp χ₋₄ (2Y₀)) + |C_χ|)²`. Classical; not `PickHypF`, not GRH. -/
theorem countertermTrunc_pick_ge_chi4_cert_window {Y₀ : ℝ} (hY₀ : 1 / 4 ≤ Y₀) :
    ∃ Y ∈ Icc (Y₀ - 1 / 4) (Y₀ + 1 / 4), ∀ {n : ℕ} (a ξ : Fin n → ℝ),
      (∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) → ∀ {lo : ℝ}, 1 / 2 < lo →
      (2 * Y ≤ 91 ∨ 1 - 1 / 40000 / Real.log (2 * Y + 3) < lo) → (∀ j, lo ≤ 2 * a j - 1) →
      ∀ {σ₀ : ℝ}, 0 < σ₀ → (∀ j, σ₀ ≤ 1 - a j) →
      -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 *
            (Real.exp (goodExp chi4 (2 * Y₀)) + ‖Cχ chi4‖) ^ 2) *
          Real.exp (-(Real.pi * Y)) * ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| ≤
        ∑ j, ∑ k, ξ j * ξ k * countertermTrunc chi4 Y ((a j + a k) / 2) := by
  obtain ⟨τ, hτ, hgood⟩ := exists_good_height chi4 chi4_ne_one (2 * Y₀)
  have hτ0 : 0 ≤ τ := by linarith [hτ.1]
  refine ⟨τ / 2, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_⟩
  intro n a ξ ha lo hlo2 hwin hlo' σ₀ hσ₀ hσ₀a
  have h2Y : 2 * (τ / 2) = τ := by ring
  rw [h2Y] at hwin
  have hbox := LFunction_chi4_ne_zero_box_cert_or_explicit hlo2 hwin
  have hedge := chi4_edge_bound_of_good_height hτ0 (B := Real.exp (goodExp chi4 (2 * Y₀)))
    (fun σ hσ => (hgood σ hσ).2)
  refine countertermTrunc_pick_ge chi4 chi4_ne_one (by linarith) a ξ ha (lo := lo) (hi := 1)
    hlo' (fun j => by linarith [(ha j).2]) (fun w h1 _ h3 => hbox w h1 (by rw [h2Y] at h3; exact h3))
    (Real.exp_pos _).le (fun w h1 h2 h3 => hedge w (by linarith) (by linarith)
      (by rw [h3, h2Y])) hσ₀ hσ₀a

/-- The enlarged window contains the window of `countertermTrunc_pick_ge_chi4_all_heights`:
every `lo` admissible there is admissible here. -/
lemma chi4_cert_window_contains_explicit {Y lo : ℝ} (hY : 0 ≤ Y)
    (hlo : 1 - 1 / 40000 / Real.log (2 * Y + 3) < lo) :
    1 / 2 < lo ∧ (2 * Y ≤ 91 ∨ 1 - 1 / 40000 / Real.log (2 * Y + 3) < lo) := by
  have hℓ1 : 1 ≤ Real.log (2 * Y + 3) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have : 1 / 40000 / Real.log (2 * Y + 3) ≤ 1 / 40000 := div_le_self (by norm_num) hℓ1
  exact ⟨by linarith, .inr hlo⟩

/-- **Full window on the certified range, no hypotheses.** For `1/4 ≤ Y₀ ≤ 45` there is
`Y ∈ [Y₀ − 1/4, Y₀ + 1/4]` such that for **every** finite node family `a_j ∈ (3/4, 1)`, every
`ξ`, and every `0 < σ₀ ≤ 1 − a_j`, the truncated Pick form is at least
`−K e^{−πY} Σ |ξ_j ξ_k| |a_j − a_k|`, `K = (1/π) Γ(σ₀)² (exp(goodExp χ₋₄ (2Y₀)) + |C_χ|)²`.
Classical; not `PickHypF`, not GRH. -/
theorem countertermTrunc_pick_ge_chi4_cert_full_window {Y₀ : ℝ} (hY₀ : 1 / 4 ≤ Y₀)
    (hY₀' : Y₀ ≤ 45) :
    ∃ Y ∈ Icc (Y₀ - 1 / 4) (Y₀ + 1 / 4), ∀ {n : ℕ} (a ξ : Fin n → ℝ),
      (∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) →
      ∀ {σ₀ : ℝ}, 0 < σ₀ → (∀ j, σ₀ ≤ 1 - a j) →
      -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 *
            (Real.exp (goodExp chi4 (2 * Y₀)) + ‖Cχ chi4‖) ^ 2) *
          Real.exp (-(Real.pi * Y)) * ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| ≤
        ∑ j, ∑ k, ξ j * ξ k * countertermTrunc chi4 Y ((a j + a k) / 2) := by
  obtain ⟨Y, hY, hP⟩ := countertermTrunc_pick_ge_chi4_cert_window hY₀
  refine ⟨Y, hY, ?_⟩
  intro n a ξ ha σ₀ hσ₀ hσ₀a
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j => 2 * a j - 1)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact hP a ξ ha (lo := 2 * a j₀ - 1) (by linarith [(ha j₀).1])
      (.inl (by linarith [hY.2])) (fun j => hj₀ j (Finset.mem_univ _)) hσ₀ hσ₀a

end RiemannLab
