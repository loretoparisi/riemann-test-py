import RiemannLab.ZeroTailConverse
import RiemannLab.TowerBlowup

/-!
# The blow-up limit from an ℓ² condition on the zero coefficients

`blowup_limit_mult` assumes `Σ_ρ Σ_j |zeroCoef χ ρ j| < ∞`. Here it is replaced by the ℓ²
condition with logarithmic weights

  `ZeroL2Log χ K : Σ_ρ (Σ_{j < mult ρ} |zeroCoef χ ρ j|²) log(|Im ρ| + 8)^{2K+1} < ∞`.

The proof works on the Mellin side. The line `Re s = 1/4 - h` is cut into blocks between good
heights `t_n ∈ [n - 1/4, n + 1/4]`, which stay `≳ 1/log n` away from the zeros. On the
rectangle `[1/8, 3/8] × [t_n, t_{n+1}]`, `H` is the sum of the principal parts `ppH` of its
poles in the block plus a holomorphic remainder, which the maximum principle bounds by the
values on the boundary. This bounds `h^{2K-1} ∫_{block} |H|²` uniformly in `h`, with bounds whose
sum over the blocks is finite under `ZeroL2Log`. In each block the limit is the local mass of the
zeros of multiplicity `K`, and dominated convergence over the blocks gives the limit.
-/

open Complex Filter Topology MeasureTheory Set DirichletCharacter
open scoped Nat

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-! ### The hypothesis and the principal parts -/

/-- **`ZeroL2Log χ K`**: `Σ_ρ (Σ_{j < mult ρ} |zeroCoef χ ρ j|²) log(|Im ρ| + 8)^{2K+1} < ∞`. -/
def ZeroL2Log (χ : DirichletCharacter ℂ N) (K : ℕ) : Prop :=
  Summable fun ρ : zeros χ =>
    (∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ ^ 2) *
      Real.log (|(ρ : ℂ).im| + 8) ^ (2 * K + 1)

/-- The principal part of `H` at `p = (1-ρ)/2`: `Σ_{j < mult ρ} zeroCoef_j · j! / (p - s)^{j+1}`,
the Mellin transform of `zeroTerm χ ρ · 1_{x > 1}`. -/
def ppH (χ : DirichletCharacter ℂ N) (ρ s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (mult χ ρ), zeroCoef χ ρ j * ((j ! : ℂ) / ((1 - ρ) / 2 - s) ^ (j + 1))

/-- Taylor's theorem at `p` with an analytic remainder. -/
lemma exists_taylor_analytic {u : ℂ → ℂ} {p : ℂ} (hu : AnalyticAt ℂ u p) (n : ℕ) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F p ∧ ∀ s, u s =
      (∑ i ∈ Finset.range n, (s - p) ^ i / (i ! : ℂ) * iteratedDeriv i u p) +
        (s - p) ^ n * F s := by
  have h0 : AnalyticAt ℂ (fun t => u (t + p)) 0 := by
    have hu' : AnalyticAt ℂ u (0 + p) := by rwa [zero_add]
    have hl : AnalyticAt ℂ (fun t : ℂ => t + p) 0 := by fun_prop
    exact AnalyticAt.comp (g := u) (f := fun t : ℂ => t + p) hu' hl
  obtain ⟨F, hF, hFeq⟩ := h0.exists_eq_sum_add_pow_mul n
  refine ⟨fun s => F (s - p), ?_, fun s => ?_⟩
  · have hc : AnalyticAt ℂ F (p - p) := by rw [sub_self]; exact hF
    exact AnalyticAt.comp (g := F) (f := fun s => s - p) hc (analyticAt_id.sub analyticAt_const)
  · have h := hFeq (s - p)
    simp only [sub_add_cancel, smul_eq_mul] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_comp_add_const]
    simp

lemma pp_term (a D : ℂ) (i j : ℕ) (ha : a ≠ 0) :
    a ^ (i + (j + 1)) * (-((-1) ^ j / (j ! : ℂ)) * (D / (i ! : ℂ)) * ((j ! : ℂ) / (-a) ^ (j + 1))) =
      a ^ i / (i ! : ℂ) * D := by
  have hj : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hi : (i ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have h2 : ((-1 : ℂ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : a ^ (j + 1) ≠ 0 := pow_ne_zero _ ha
  have h4 : a ^ i ≠ 0 := pow_ne_zero _ ha
  have e : (-a) ^ (j + 1) = -((-1) ^ j * a ^ (j + 1)) := by ring
  rw [e, pow_add]
  field_simp

set_option maxHeartbeats 1000000 in
/-- `(s - p)^m ppH(s)` is the Taylor polynomial of `ψ` of degree `< m`. -/
lemma pow_mul_ppH (χ : DirichletCharacter ℂ N) (ρ s : ℂ) (hs : s ≠ (1 - ρ) / 2) :
    (s - (1 - ρ) / 2) ^ mult χ ρ * ppH χ ρ s =
      ∑ i ∈ Finset.range (mult χ ρ), (s - (1 - ρ) / 2) ^ i / (i ! : ℂ) *
        iteratedDeriv i (psiZ χ ρ) ((1 - ρ) / 2) := by
  have ha : s - (1 - ρ) / 2 ≠ 0 := sub_ne_zero.mpr hs
  rw [ppH, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm := Finset.mem_range.mp hj
  generalize hk : mult χ ρ - 1 - j = k
  have hm : mult χ ρ = j + (k + 1) := by omega
  rw [zeroCoef, show mult χ ρ - 1 - k = j by omega,
    show (1 - ρ) / 2 - s = -(s - (1 - ρ) / 2) by ring, hm]
  exact pp_term _ _ _ _ ha

set_option maxHeartbeats 1000000 in
/-- **Laurent expansion of `H` at a zero.** `H - ppH χ ρ` is analytic at `(1-ρ)/2`. -/
theorem H_sub_ppH (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ} (hρ : ρ ∈ zeros χ) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R ((1 - ρ) / 2) ∧
      ∀ᶠ s in 𝓝[≠] ((1 - ρ) / 2), H χ s = ppH χ ρ s + R s := by
  set p := (1 - ρ) / 2 with hp
  have hpre : 0 < p.re := re_half_pos hρ.2.1
  have hp0 : p ≠ 0 := fun h => by rw [h, zero_re] at hpre; exact lt_irrefl _ hpre
  obtain ⟨F, hF, hFeq⟩ := exists_taylor_analytic (analyticAt_psiZ χ hχ hρ.2.1) (mult χ ρ)
  refine ⟨fun s => F s - Gamma s * phi χ 0,
    hF.sub ((analyticAt_Gamma_of_re_pos hpre).mul analyticAt_const), ?_⟩
  have hLf : ∀ᶠ s in 𝓝 p, Lfac χ ρ (1 - 2 * s) ≠ 0 :=
    (analyticAt_Lfac_comp χ hχ ρ).continuousAt.eventually_ne (Lfac_comp_ne_zero χ hχ ρ)
  filter_upwards [nhdsWithin_le_nhds (eventually_L_eq χ hχ ρ),
    nhdsWithin_le_nhds (eventually_ne_nhds hp0), nhdsWithin_le_nhds hLf,
    self_mem_nhdsWithin] with s hL hs0 hLs hsp
  rw [← hp] at hL
  have hsp' : s - p ≠ 0 := sub_ne_zero.mpr hsp
  have hpow : (s - p) ^ mult χ ρ ≠ 0 := pow_ne_zero _ hsp'
  have hA : (s - p) ^ mult χ ρ * H χ s =
      psiZ χ ρ s - (s - p) ^ mult χ ρ * Gamma s * phi χ 0 := by
    rw [H, dslope_of_ne _ hs0, slope_def_field, Complex.Gamma_add_one s hs0,
      show phi χ s = (LFunction χ (1 - 2 * s))⁻¹ from rfl, hL, psiZ]
    have h2 : ((-2 : ℂ) ^ mult χ ρ) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
    ring
  have hC := pow_mul_ppH χ ρ s hsp
  rw [← hp] at hC
  have hB := hFeq s
  refine mul_left_cancel₀ hpow ?_
  rw [hA, mul_add, hC, hB]
  ring

set_option maxHeartbeats 1000000 in
/-- `ppH χ ρ` is differentiable away from its pole. -/
lemma differentiableAt_ppH (χ : DirichletCharacter ℂ N) (ρ : ℂ) {s : ℂ} (hs : s ≠ (1 - ρ) / 2) :
    DifferentiableAt ℂ (ppH χ ρ) s := by
  have hne : (1 - ρ) / 2 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have hb : ∀ j : ℕ, DifferentiableAt ℂ (fun z : ℂ => ((1 - ρ) / 2 - z) ^ (j + 1)) s := fun j =>
    ((differentiableAt_const _).sub differentiableAt_id).pow _
  have ht : ∀ j : ℕ, DifferentiableAt ℂ
      (fun z : ℂ => zeroCoef χ ρ j * ((j ! : ℂ) / ((1 - ρ) / 2 - z) ^ (j + 1))) s := fun j =>
    (differentiableAt_const _).mul ((differentiableAt_const _).div (hb j) (pow_ne_zero _ hne))
  show DifferentiableAt ℂ (fun z : ℂ => ∑ j ∈ Finset.range (mult χ ρ),
    zeroCoef χ ρ j * ((j ! : ℂ) / ((1 - ρ) / 2 - z) ^ (j + 1))) s
  exact DifferentiableAt.fun_sum fun j _ => ht j

/-! ### The maximum principle on a rectangle, and removable singularities -/

/-- **Maximum principle on a rectangle.** -/
theorem norm_le_of_rect {f : ℂ → ℂ} {a b c d M : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ∀ s ∈ Icc a b ×ℂ Icc c d, DifferentiableAt ℂ f s)
    (hM : ∀ s ∈ Icc a b ×ℂ Icc c d, (s.re = a ∨ s.re = b ∨ s.im = c ∨ s.im = d) → ‖f s‖ ≤ M) :
    ∀ s ∈ Icc a b ×ℂ Icc c d, ‖f s‖ ≤ M := by
  intro s hs
  rcases hab.lt_or_eq with hab' | hab'
  · rcases hcd.lt_or_eq with hcd' | hcd'
    · set U : Set ℂ := Ioo a b ×ℂ Ioo c d with hU
      have hcl : closure U = Icc a b ×ℂ Icc c d := by
        rw [hU, closure_reProdIm, closure_Ioo hab'.ne, closure_Ioo hcd'.ne]
      have hbdd : Bornology.IsBounded U :=
        (isCompact_Icc.reProdIm isCompact_Icc).isBounded.subset
          (reProdIm_subset_iff'.mpr (Or.inl ⟨Ioo_subset_Icc_self, Ioo_subset_Icc_self⟩))
      have hd : DiffContOnCl ℂ f U := by
        refine DifferentiableOn.diffContOnCl ?_
        rw [hcl]
        exact fun z hz => (hf z hz).differentiableWithinAt
      refine Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hd (fun z hz => ?_) (hcl ▸ hs)
      have hzc : z ∈ closure U := frontier_subset_closure hz
      rw [hcl] at hzc
      refine hM z hzc ?_
      rw [hU, frontier_reProdIm, frontier_Ioo hab', frontier_Ioo hcd'] at hz
      rcases hz with hz | hz
      · rcases (mem_reProdIm.mp hz).2 with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (mem_singleton_iff.mp h)))
      · rcases (mem_reProdIm.mp hz).1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (mem_singleton_iff.mp h))
    · exact hM s hs (Or.inr (Or.inr (Or.inl (by
        have := (mem_reProdIm.mp hs).2; rw [← hcd'] at this
        exact le_antisymm this.2 this.1))))
  · exact hM s hs (Or.inl (by
      have := (mem_reProdIm.mp hs).1; rw [← hab'] at this
      exact le_antisymm this.2 this.1))

/-- **Removing finitely many singularities.** If `f` is differentiable on `U` off a finite set
`S`, and near each `p ∈ S` agrees (off `p`) with a function differentiable at `p`, then some `g`
equal to `f` off `S` is differentiable on `U`. -/
theorem exists_fill (f : ℂ → ℂ) (U : Set ℂ) (S : Finset ℂ)
    (hd : ∀ s ∈ U, s ∉ S → DifferentiableAt ℂ f s)
    (hr : ∀ p ∈ S, ∃ R : ℂ → ℂ, DifferentiableAt ℂ R p ∧ ∀ᶠ s in 𝓝[≠] p, f s = R s) :
    ∃ g : ℂ → ℂ, (∀ s ∈ U, DifferentiableAt ℂ g s) ∧ ∀ s, s ∉ S → g s = f s := by
  classical
  choose! R hRd hRe using hr
  refine ⟨fun s => if s ∈ S then R s s else f s, fun s hs => ?_, fun s hs => by simp [hs]⟩
  have hfin : ∀ q, ∀ᶠ z in 𝓝[≠] q, z ∉ S := fun q => by
    have : ∀ᶠ z in 𝓝[≠] q, z ∉ ((S : Set ℂ) \ {q}) :=
      nhdsWithin_le_nhds ((S.finite_toSet.sdiff).isClosed.compl_mem_nhds (by simp))
    filter_upwards [this, self_mem_nhdsWithin] with z hz hzq
    intro hzS
    exact hz ⟨hzS, hzq⟩
  by_cases hsS : s ∈ S
  · refine (hRd s hsS).congr_of_eventuallyEq ?_
    have h1 := hRe s hsS
    have h2 := hfin s
    rw [eventuallyEq_iff_exists_mem]
    have hev : ∀ᶠ z in 𝓝 s, z ≠ s → (z ∉ S ∧ f z = R s z) := by
      have := (h2.and h1)
      rwa [eventually_nhdsWithin_iff] at this
    refine ⟨{z | z ≠ s → (z ∉ S ∧ f z = R s z)}, hev, fun z hz => ?_⟩
    by_cases hzs : z = s
    · subst hzs; simp [hsS]
    · obtain ⟨hzS, hfz⟩ := hz hzs
      simp [hzS, hfz]
  · refine (hd s hs hsS).congr_of_eventuallyEq ?_
    have h2 := hfin s
    have hev : ∀ᶠ z in 𝓝 s, z ∉ S := by
      rw [eventually_nhdsWithin_iff] at h2
      filter_upwards [h2] with z hz
      by_cases hzs : z = s
      · rw [hzs]; exact hsS
      · exact hz hzs
    filter_upwards [hev] with z hz
    simp [hz]

/-! ### Block heights -/

/-- **Block heights.** Heights `t n ∈ [n - 1/4, n + 1/4]` (`n ∈ ℤ`) where `|1/L(σ - 2 i t_n)|` is
`≤ exp (goodExp χ (-2n))` for `σ ∈ [1/4, 3]` and `-2 t_n` is `goodSep χ (-2n)` away from the
ordinates of the zeros on the critical line. -/
lemma exists_block_heights (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ t : ℤ → ℝ, (∀ n : ℤ, t n ∈ Icc ((n : ℝ) - 1 / 4) (n + 1 / 4)) ∧
      (∀ n : ℤ, ∀ σ ∈ Icc (1 / 4 : ℝ) 3, LFunction χ (σ + ((-2 * t n : ℝ) : ℂ) * I) ≠ 0 ∧
        ‖(LFunction χ (σ + ((-2 * t n : ℝ) : ℂ) * I))⁻¹‖ ≤ Real.exp (goodExp χ (-2 * n))) ∧
      (∀ n : ℤ, ∀ u : ℂ, LFunction χ u = 0 → u.re = 1 / 2 →
        goodSep χ (-2 * n) ≤ |-2 * t n - u.im|) := by
  choose τ hτI hτb hτs using fun n : ℤ => exists_good_height_sep χ hχ (-2 * (n : ℝ))
  refine ⟨fun n => -τ n / 2, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · have := hτI n
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · beta_reduce
    rw [show (-2 * (-τ n / 2) : ℝ) = τ n by ring]
    exact hτb n
  · beta_reduce
    rw [show (-2 * (-τ n / 2) : ℝ) = τ n by ring]
    exact hτs n

end RiemannLab
