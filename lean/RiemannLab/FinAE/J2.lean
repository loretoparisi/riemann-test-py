import RiemannLab.FinAE.Interface

/-! # `J2`: Jensen's inequality in product form (Blaschke factors + maximum modulus) -/
open Complex Metric Set
namespace RiemannLab.FinAEI

private lemma differentiable_finsetProd_aux (s : Finset ℂ) (h : ℂ → ℂ → ℂ)
    (hh : ∀ ρ ∈ s, Differentiable ℂ (h ρ)) :
    Differentiable ℂ (fun z => ∏ ρ ∈ s, h ρ z) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiable_const _
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hh a (Finset.mem_insert_self _ _)).mul
      (ih (fun ρ hρ => hh ρ (Finset.mem_insert_of_mem hρ)))

theorem j2 : J2 := by
  intro f g c r R M Z D hr hrR hg hZ hf hM
  have hR : 0 < R := hr.trans hrR
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set F : ℂ → ℂ := fun z => g z *
    ∏ ρ ∈ Z, (((R : ℂ) ^ 2 - (starRingEnd ℂ) (ρ - c) * (z - c)) / R) ^ D ρ with hFdef
  have hFd : Differentiable ℂ F := by
    refine hg.mul ?_
    exact differentiable_finsetProd_aux Z _ (fun ρ _ => by fun_prop)
  -- factor norm on the sphere
  have hfac : ∀ z ∈ sphere c R, ∀ ρ : ℂ,
      ‖((R : ℂ) ^ 2 - (starRingEnd ℂ) (ρ - c) * (z - c)) / R‖ = ‖z - ρ‖ := by
    intro z hz ρ
    rw [mem_sphere_iff_norm] at hz
    have h1 : (R : ℂ) ^ 2 = (z - c) * (starRingEnd ℂ) (z - c) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; push_cast; ring
    have h2 : (R : ℂ) ^ 2 - (starRingEnd ℂ) (ρ - c) * (z - c)
        = (z - c) * (starRingEnd ℂ) (z - ρ) := by
      rw [h1, map_sub, map_sub, map_sub]; ring
    rw [h2, norm_div, norm_mul, Complex.norm_conj, hz, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    field_simp
  have hFs : ∀ z ∈ frontier (ball c R), ‖F z‖ ≤ M := by
    intro z hz
    rw [frontier_ball c hR.ne'] at hz
    have hzc : z ∈ closedBall c R := sphere_subset_closedBall hz
    have : ‖F z‖ = ‖f z‖ := by
      simp only [hFdef, hf z, norm_mul, norm_prod, norm_pow]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl (fun ρ _ => ?_)
      rw [hfac z hz ρ]
    rw [this]; exact hM z hzc
  have hFc : ‖F c‖ ≤ M :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hFd.diffContOnCl hFs
      (subset_closure (mem_ball_self hR))
  have hFc' : ‖F c‖ = ‖g c‖ * R ^ (∑ ρ ∈ Z, D ρ) := by
    simp only [hFdef, sub_self, mul_zero, sub_zero, norm_mul, norm_prod, norm_pow]
    rw [Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    field_simp
  have hfc : ‖f c‖ ≤ r ^ (∑ ρ ∈ Z, D ρ) * ‖g c‖ := by
    rw [hf c, norm_mul, norm_prod]
    gcongr
    calc ∏ ρ ∈ Z, ‖(c - ρ) ^ D ρ‖ ≤ ∏ ρ ∈ Z, r ^ D ρ := by
          gcongr with ρ hρ
          rw [norm_pow]
          gcongr
          have := hZ ρ hρ
          rw [mem_closedBall, dist_eq_norm] at this
          rwa [norm_sub_rev]
      _ = r ^ (∑ ρ ∈ Z, D ρ) := Finset.prod_pow_eq_pow_sum _ _ _
  have hRm : 0 < R ^ (∑ ρ ∈ Z, D ρ) := pow_pos hR _
  have hgc : ‖g c‖ ≤ M / R ^ (∑ ρ ∈ Z, D ρ) := by
    rw [le_div_iff₀ hRm, ← hFc']; exact hFc
  calc ‖f c‖ ≤ r ^ (∑ ρ ∈ Z, D ρ) * ‖g c‖ := hfc
    _ ≤ r ^ (∑ ρ ∈ Z, D ρ) * (M / R ^ (∑ ρ ∈ Z, D ρ)) := by gcongr
    _ = M * (r / R) ^ (∑ ρ ∈ Z, D ρ) := by rw [div_pow]; ring

end RiemannLab.FinAEI
