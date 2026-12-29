import RiemannLab.FinAE.Interface
import RiemannLab.InvLBound

/-!
# J3: Borel–Carathéodory lower bound for a zero-free function (alternative proof)

Take a holomorphic logarithm `G` of `g` on `ball c R` (`RiemannLab.exists_log_on_ball`); then
`F u = G (c + u) - G c` satisfies `Re F ≤ M' = log K - log |g c|` and `F 0 = 0`, so
Borel–Carathéodory (`Complex.borelCaratheodory_zero`, applied with `M' + ε'` to cover `M' = 0`)
gives `-Re F(u) ≤ 2 M' |u| / (R - |u|) ≤ 2 M' r / (R - r)`, and exponentiating gives `J3`.
-/

open Complex Metric Set Filter

noncomputable section

namespace RiemannLab.FinAEI

theorem j3' : J3 := by
  intro g c r R K hr hrR hg hg0 hgK z hz
  have hR : 0 < R := hr.trans hrR
  have hcR : c ∈ closedBall c R := mem_closedBall_self hR.le
  set a : ℝ := ‖g c‖ with ha
  have hapos : 0 < a := norm_pos_iff.mpr (hg0 c hcR)
  have haK : a ≤ K := hgK c hcR
  have hKpos : 0 < K := hapos.trans_le haK
  obtain ⟨G, hGd, hGc, hGexp⟩ := RiemannLab.exists_log_on_ball hR hg.differentiableOn
    (fun w hw => hg0 w (ball_subset_closedBall hw))
  have hnormG : ∀ w ∈ ball c R, ‖g w‖ = Real.exp (G w).re := by
    intro w hw
    rw [← hGexp w hw, Complex.norm_exp]
  have hGcre : (G c).re = Real.log a := by rw [hGc, Complex.log_re]
  set M' : ℝ := Real.log K - Real.log a with hM'
  have hM'0 : 0 ≤ M' := by
    have := Real.log_le_log hapos haK
    linarith
  set F : ℂ → ℂ := fun u => G (c + u) - G c with hF
  have hmaps : MapsTo (fun u : ℂ => c + u) (ball 0 R) (ball c R) := by
    intro u hu
    rw [mem_ball, dist_eq_norm] at hu ⊢
    simpa using hu
  have hFd : DifferentiableOn ℂ F (ball 0 R) :=
    (hGd.comp ((differentiableOn_const _).add differentiableOn_id) hmaps).sub
      (differentiableOn_const _)
  have hFre : ∀ u ∈ ball (0:ℂ) R, (F u).re ≤ M' := by
    intro u hu
    have hw := hmaps hu
    have h1 : Real.exp (G (c + u)).re ≤ K := by
      rw [← hnormG _ hw]
      exact hgK _ (ball_subset_closedBall hw)
    have h2 : (G (c + u)).re ≤ Real.log K := by
      rw [← Real.exp_le_exp, Real.exp_log hKpos]
      exact h1
    simp only [hF, sub_re, hGcre]
    linarith
  have hF0 : F 0 = 0 := by simp [hF]
  set u : ℂ := z - c with hu
  have hun : ‖u‖ ≤ r := by
    rw [mem_closedBall, dist_eq_norm] at hz
    exact hz
  have huR : u ∈ ball (0:ℂ) R := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hzR : z ∈ ball c R := by
    have := hmaps huR
    simpa [hu] using this
  have hRu : 0 < R - ‖u‖ := by linarith
  have hRr : 0 < R - r := by linarith
  -- key bound: `-Re F u ≤ 2 M' r / (R - r)`
  have hkey : -(F u).re ≤ 2 * M' * r / (R - r) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ : ℝ := ε * (R - r) / (2 * R) with hδ
    have hδpos : 0 < δ := by positivity
    have hbc := Complex.borelCaratheodory_zero (M := M' + δ) (by linarith) hFd
      (fun w hw => by
        show (F w).re ≤ M' + δ
        linarith [hFre w hw]) hR huR hF0
    have h1 : -(F u).re ≤ ‖F u‖ := by
      have := abs_re_le_norm (F u)
      linarith [neg_abs_le (F u).re]
    have h2 : 2 * (M' + δ) * ‖u‖ / (R - ‖u‖) ≤ 2 * M' * r / (R - r) + ε := by
      have hu0 : 0 ≤ ‖u‖ := norm_nonneg _
      have e1 : 2 * M' * ‖u‖ / (R - ‖u‖) ≤ 2 * M' * r / (R - r) := by
        rw [div_le_div_iff₀ hRu hRr]
        have : 0 ≤ M' * (r - ‖u‖) := mul_nonneg hM'0 (by linarith)
        nlinarith
      have e2 : 2 * δ * ‖u‖ / (R - ‖u‖) ≤ ε := by
        rw [div_le_iff₀ hRu, hδ]
        have : ε * (R - r) / (2 * R) * 2 * ‖u‖ = ε * (R - r) * (‖u‖ / R) := by
          field_simp
        have h3 : ‖u‖ / R ≤ 1 := by rw [div_le_one hR]; linarith
        have h4 : ε * (R - r) * (‖u‖ / R) ≤ ε * (R - r) := by
          have : 0 ≤ ε * (R - r) := by positivity
          nlinarith
        nlinarith
      have : 2 * (M' + δ) * ‖u‖ / (R - ‖u‖) =
          2 * M' * ‖u‖ / (R - ‖u‖) + 2 * δ * ‖u‖ / (R - ‖u‖) := by ring
      linarith
    linarith
  -- exponentiate
  have hgz : ‖g z‖ = a * Real.exp (F u).re := by
    rw [hnormG z hzR]
    have : (F u).re = (G z).re - Real.log a := by simp [hF, hu, hGcre]
    rw [this, Real.exp_sub, Real.exp_log hapos]
    field_simp
  have hpow : (a / K) ^ (2 * r / (R - r)) = Real.exp (-(2 * M' * r / (R - r))) := by
    rw [Real.rpow_def_of_pos (div_pos hapos hKpos), Real.log_div hapos.ne' hKpos.ne', hM']
    congr 1
    ring
  rw [hgz, hpow]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hapos.le

end RiemannLab.FinAEI
