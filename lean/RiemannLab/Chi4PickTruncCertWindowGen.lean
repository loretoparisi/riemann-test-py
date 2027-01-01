import RiemannLab.Chi4BoxZeroFree
import RiemannLab.Chi4PickTruncAllHeights

/-!
# Truncated Pick positivity for `χ₋₄` on the full node window, for any certified box height

**Honesty label (CLASSICAL batch).** Unconditional, effective, finite-height statement. It is
**not** `PickHypF`, **not** `ZeroFreeRe`, and **not** GRH.

`Chi4PickTruncCertWindow.lean` uses the certified zero-free box of height `91`. Here the same
argument is stated for an arbitrary height `T₀` at which the box
`{1/2 < Re w, |Im w| ≤ T₀}` is known to be zero-free for `L(·, χ₋₄)`. Any certificate of that
kind (for instance `LFunction_chi4_ne_zero_box_153` in `Chi4BoxZeroFree153.lean`) can then be
plugged in with a one-line instantiation (`Chi4PickTruncCertWindow153.lean`).
-/

open Complex Set DirichletCharacter

noncomputable section

namespace RiemannLab

open RiemannLab.EM (chi4 chi4_ne_one)

/-- `L(w, χ₋₄) ≠ 0` on `lo ≤ Re w`, `|Im w| ≤ T`, when `1/2 < lo` and either `T ≤ T₀` (a
zero-free box certified to height `T₀`) or `lo` lies right of the explicit zero-free region. -/
theorem LFunction_chi4_ne_zero_box_gen_or_explicit {T₀ T lo : ℝ}
    (hcert : ∀ w : ℂ, 1 / 2 < w.re → |w.im| ≤ T₀ → LFunction chi4 w ≠ 0) (hlo2 : 1 / 2 < lo)
    (hwin : T ≤ T₀ ∨ 1 - 1 / 40000 / Real.log (T + 3) < lo) :
    ∀ w : ℂ, lo ≤ w.re → |w.im| ≤ T → LFunction chi4 w ≠ 0 := by
  intro w hw hwT
  rcases hwin with h | h
  · exact hcert w (by linarith) (hwT.trans h)
  · exact LFunction_chi4_ne_zero_box_of_explicit h w hw hwT

/-- **Truncated Pick positivity for `χ₋₄`, window from a certified box of height `T₀`.**
For every `Y₀ ≥ 1/4` there is `Y ∈ [Y₀ − 1/4, Y₀ + 1/4]` such that for all node families
`a_j ∈ (3/4, 1)` with `lo ≤ 2a_j − 1`, where `1/2 < lo` and
(`2Y ≤ T₀` or `1 − 1/(40000 log(2Y + 3)) < lo`), and all `0 < σ₀ ≤ 1 − a_j`,
`−K e^{−πY} Σ |ξ_j ξ_k| |a_j − a_k| ≤ Σ ξ_j ξ_k 𝓒_Y((a_j + a_k)/2)`,
`K = (1/π) Γ(σ₀)² (exp(goodExp χ₋₄ (2Y₀)) + |C_χ|)²`. Classical; not `PickHypF`, not GRH. -/
theorem countertermTrunc_pick_ge_chi4_gen_window {T₀ : ℝ}
    (hcert : ∀ w : ℂ, 1 / 2 < w.re → |w.im| ≤ T₀ → LFunction chi4 w ≠ 0)
    {Y₀ : ℝ} (hY₀ : 1 / 4 ≤ Y₀) :
    ∃ Y ∈ Icc (Y₀ - 1 / 4) (Y₀ + 1 / 4), ∀ {n : ℕ} (a ξ : Fin n → ℝ),
      (∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) → ∀ {lo : ℝ}, 1 / 2 < lo →
      (2 * Y ≤ T₀ ∨ 1 - 1 / 40000 / Real.log (2 * Y + 3) < lo) → (∀ j, lo ≤ 2 * a j - 1) →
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
  have hbox := LFunction_chi4_ne_zero_box_gen_or_explicit hcert hlo2 hwin
  have hedge := chi4_edge_bound_of_good_height hτ0 (B := Real.exp (goodExp chi4 (2 * Y₀)))
    (fun σ hσ => (hgood σ hσ).2)
  refine countertermTrunc_pick_ge chi4 chi4_ne_one (by linarith) a ξ ha (lo := lo) (hi := 1)
    hlo' (fun j => by linarith [(ha j).2]) (fun w h1 _ h3 => hbox w h1 (by rw [h2Y] at h3; exact h3))
    (Real.exp_pos _).le (fun w h1 h2 h3 => hedge w (by linarith) (by linarith)
      (by rw [h3, h2Y])) hσ₀ hσ₀a

/-- **Full window from a certified box of height `T₀`, no further hypotheses.** For
`1/4 ≤ Y₀ ≤ T₀/2 − 1/4` there is `Y ∈ [Y₀ − 1/4, Y₀ + 1/4]` such that for **every** finite node
family `a_j ∈ (3/4, 1)`, every `ξ`, and every `0 < σ₀ ≤ 1 − a_j`, the truncated Pick form is at
least `−K e^{−πY} Σ |ξ_j ξ_k| |a_j − a_k|`, with the explicit `K` above.
Classical; not `PickHypF`, not GRH. -/
theorem countertermTrunc_pick_ge_chi4_gen_full_window {T₀ : ℝ}
    (hcert : ∀ w : ℂ, 1 / 2 < w.re → |w.im| ≤ T₀ → LFunction chi4 w ≠ 0)
    {Y₀ : ℝ} (hY₀ : 1 / 4 ≤ Y₀) (hY₀' : Y₀ ≤ T₀ / 2 - 1 / 4) :
    ∃ Y ∈ Icc (Y₀ - 1 / 4) (Y₀ + 1 / 4), ∀ {n : ℕ} (a ξ : Fin n → ℝ),
      (∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) →
      ∀ {σ₀ : ℝ}, 0 < σ₀ → (∀ j, σ₀ ≤ 1 - a j) →
      -((1 / Real.pi) * Real.Gamma σ₀ ^ 2 *
            (Real.exp (goodExp chi4 (2 * Y₀)) + ‖Cχ chi4‖) ^ 2) *
          Real.exp (-(Real.pi * Y)) * ∑ j, ∑ k, |ξ j * ξ k| * |a j - a k| ≤
        ∑ j, ∑ k, ξ j * ξ k * countertermTrunc chi4 Y ((a j + a k) / 2) := by
  obtain ⟨Y, hY, hP⟩ := countertermTrunc_pick_ge_chi4_gen_window hcert hY₀
  refine ⟨Y, hY, ?_⟩
  intro n a ξ ha σ₀ hσ₀ hσ₀a
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j => 2 * a j - 1)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact hP a ξ ha (lo := 2 * a j₀ - 1) (by linarith [(ha j₀).1])
      (.inl (by linarith [hY.2])) (fun j => hj₀ j (Finset.mem_univ _)) hσ₀ hσ₀a

end RiemannLab
