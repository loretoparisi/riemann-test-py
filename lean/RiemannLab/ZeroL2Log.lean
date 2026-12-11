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


/-! ### Block coefficients and the Mellin side -/

/-- The zero coefficients of the zeros in a finite set `B`. -/
def zcB (χ : DirichletCharacter ℂ N) (K : ℕ) (B : Finset (zeros χ)) (a : zeros χ × Fin K) : ℂ :=
  if a.1 ∈ B then zcAll χ K a else 0

lemma zcB_eq_zero (χ : DirichletCharacter ℂ N) {K : ℕ} {B : Finset (zeros χ)}
    {a : zeros χ × Fin K} (ha : a ∉ B ×ˢ (Finset.univ : Finset (Fin K))) : zcB χ K B a = 0 := by
  have : a.1 ∉ B := fun h => ha (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
  simp [zcB, this]

lemma summable_zcB (χ : DirichletCharacter ℂ N) (K : ℕ) (B : Finset (zeros χ)) :
    Summable fun a => ‖zcB χ K B a‖ :=
  summable_of_ne_finset_zero (s := B ×ˢ (Finset.univ : Finset (Fin K))) fun a ha => by
    rw [zcB_eq_zero χ ha, norm_zero]

lemma PsumL_zcB (χ : DirichletCharacter ℂ N) (K : ℕ) (B : Finset (zeros χ)) (x : ℝ) :
    PsumL (zcB χ K B) (zs χ K) (zn χ K) x =
      ∑ a ∈ B ×ˢ (Finset.univ : Finset (Fin K)),
        zcB χ K B a * ((Real.log x : ℂ) ^ zn χ K a * (x : ℂ) ^ zs χ K a) := by
  rw [PsumL]
  exact tsum_eq_sum fun a ha => by rw [zcB_eq_zero χ ha, zero_mul]

/-- On `x > 1`, `x^{s-1} P_B(x)` as a finite sum of `(log x)^j x^w`. -/
lemma cpow_mul_PsumL_zcB (χ : DirichletCharacter ℂ N) (K : ℕ) (B : Finset (zeros χ)) (s : ℂ)
    {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (s - 1) * PsumL (zcB χ K B) (zs χ K) (zn χ K) x =
      ∑ a ∈ B ×ˢ (Finset.univ : Finset (Fin K)),
        zcB χ K B a * ((Real.log x : ℂ) ^ zn χ K a * (x : ℂ) ^ (s - 1 + zs χ K a)) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  rw [PsumL_zcB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cpow_add _ _ hx0]
  ring

lemma re_exp_lt (χ : DirichletCharacter ℂ N) (hGRH : GRH χ) (K : ℕ) {s : ℂ} (hs : s.re < 1 / 4)
    (a : zeros χ × Fin K) : (s - 1 + zs χ K a).re < -1 := by
  have := zs_re χ hGRH K a
  simp only [add_re, sub_re, one_re]
  linarith

/-- **The Mellin transform of a block of zero terms** is the sum of their principal parts. -/
theorem mellin_block (χ : DirichletCharacter ℂ N) (hGRH : GRH χ) {K : ℕ}
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) (B : Finset (zeros χ)) {s : ℂ} (hs : s.re < 1 / 4) :
    mellin ((Ioi (1:ℝ)).indicator (PsumL (zcB χ K B) (zs χ K) (zn χ K))) s =
      ∑ ρ ∈ B, ppH χ ρ s := by
  classical
  set u := B ×ˢ (Finset.univ : Finset (Fin K)) with hu
  have hw := re_exp_lt χ hGRH K hs
  rw [mellin]
  have hind : ∀ x ∈ Ioi (0:ℝ), (x : ℂ) ^ (s - 1) •
      (Ioi (1:ℝ)).indicator (PsumL (zcB χ K B) (zs χ K) (zn χ K)) x =
      (Ioi (1:ℝ)).indicator (fun x : ℝ => ∑ a ∈ u,
        zcB χ K B a * ((Real.log x : ℂ) ^ zn χ K a * (x : ℂ) ^ (s - 1 + zs χ K a))) x := by
    intro x hx
    by_cases hx1 : x ∈ Ioi (1:ℝ)
    · rw [indicator_of_mem hx1, indicator_of_mem hx1, smul_eq_mul,
        cpow_mul_PsumL_zcB χ K B s hx]
    · rw [indicator_of_notMem hx1, indicator_of_notMem hx1, smul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hind, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one),
    integral_finsetSum _ fun a _ => (integrableOn_log_pow_cpow _ (hw a)).const_mul _]
  have hterm : ∀ a ∈ u, ∫ x in Ioi (1:ℝ),
      zcB χ K B a * ((Real.log x : ℂ) ^ zn χ K a * (x : ℂ) ^ (s - 1 + zs χ K a)) =
      zcB χ K B a * (((zn χ K a) ! : ℂ) / ((1 - (a.1 : ℂ)) / 2 - s) ^ (zn χ K a + 1)) := by
    intro a _
    rw [integral_const_mul, integral_log_pow_cpow _ (hw a),
      show -(s - 1 + zs χ K a + 1) = (1 - (a.1 : ℂ)) / 2 - s by simp only [zs]; ring]
  rw [Finset.sum_congr rfl hterm, hu, Finset.sum_product]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [ppH, ← sum_fin_ite (hK _ ρ.2)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [zcB, hρ, ite_true, zcAll, zn]
  split_ifs <;> simp

/-- **Plancherel for a block of zero terms.** On `Re s = 1 - α`,
`∫₁^∞ |P_B|² x^{1-2α} dx = (1/2π) ∫ |Σ_{ρ ∈ B} ppH χ ρ (s)|² dy`, and the right side is
integrable. -/
theorem block_plancherel (χ : DirichletCharacter ℂ N) (hGRH : GRH χ) {K : ℕ}
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) (B : Finset (zeros χ)) {α : ℝ}
    (hα : α ∈ Ioo (3 / 4 : ℝ) 1) :
    (∫ x in Ioi (1:ℝ), ‖PsumL (zcB χ K B) (zs χ K) (zn χ K) x‖ ^ 2 * x ^ (1 - 2 * α) =
      (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖∑ ρ ∈ B, ppH χ ρ (sL α y)‖ ^ 2) ∧
    Integrable fun y : ℝ => ‖∑ ρ ∈ B, ppH χ ρ (sL α y)‖ ^ 2 := by
  classical
  set P := PsumL (zcB χ K B) (zs χ K) (zn χ K) with hP
  set f : ℝ → ℂ := (Ioi (1:ℝ)).indicator P with hf
  set u := B ×ˢ (Finset.univ : Finset (Fin K)) with hu
  have hc : ((1 - α : ℝ) : ℂ).re < 1 / 4 := by simp; linarith [hα.1]
  have hw := re_exp_lt χ hGRH K hc
  -- `f` is Mellin convergent on `Re s = 1 - α`
  have hf1 : MellinConvergent f ((1 - α : ℝ) : ℂ) := by
    have hg : IntegrableOn (fun x : ℝ => ∑ a ∈ u, zcB χ K B a *
        ((Real.log x : ℂ) ^ zn χ K a * (x : ℂ) ^ (((1 - α : ℝ) : ℂ) - 1 + zs χ K a))) (Ioi 1) :=
      integrable_finsetSum _ fun a _ => (integrableOn_log_pow_cpow _ (hw a)).const_mul _
    refine (hg.integrable_indicator measurableSet_Ioi).integrableOn.congr_fun (fun x hx => ?_)
      measurableSet_Ioi
    by_cases hx1 : x ∈ Ioi (1:ℝ)
    · rw [indicator_of_mem hx1, hf, indicator_of_mem hx1, smul_eq_mul,
        cpow_mul_PsumL_zcB χ K B _ hx]
    · rw [indicator_of_notMem hx1, hf, indicator_of_notMem hx1, smul_zero]
  -- and so is `|f|²` at `2(1 - α)`
  have hsq := integrableOn_PsumL_sq (summable_zcB χ K B) (zs_re χ hGRH K) (zn_lt χ K)
    (α := α) hα.1
  have hf2 : MellinConvergent (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) ((2 * (1 - α) : ℝ) : ℂ) := by
    refine ((hsq.integrable_indicator measurableSet_Ioi).ofReal.integrableOn).congr_fun
      (fun x hx => ?_) measurableSet_Ioi
    have hx0 : 0 < x := hx
    rw [show ((2 * (1 - α) : ℝ) : ℂ) - 1 = ((1 - 2 * α : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow hx0.le, smul_eq_mul, ← ofReal_mul]
    by_cases hx1 : x ∈ Ioi (1:ℝ)
    · simp only [hf, hP, indicator_of_mem hx1]; congr 1; exact mul_comm _ _
    · simp only [hf, indicator_of_notMem hx1]; simp
  have hmel : ∀ y : ℝ, mellin f (((1 - α : ℝ) : ℂ) + y * I) = ∑ ρ ∈ B, ppH χ ρ (sL α y) := by
    intro y
    show _ = ∑ ρ ∈ B, ppH χ ρ (((1 - α : ℝ) : ℂ) + y * I)
    rw [hf, mellin_block χ hGRH hK B (by simp; linarith [hα.1])]
  have hpl := mellin_plancherel hf1 hf2
  have hint := integrable_sq_mellin hf1 hf2
  simp only [hmel] at hpl hint
  refine ⟨?_, hint⟩
  rw [← hpl, show 2 * (1 - α) - 1 = 1 - 2 * α by ring]
  have hl : ∀ x ∈ Ioi (0:ℝ), ‖f x‖ ^ 2 * x ^ (1 - 2 * α) =
      (Ioi (1:ℝ)).indicator (fun x => ‖P x‖ ^ 2 * x ^ (1 - 2 * α)) x := by
    intro x _
    by_cases hx1 : x ∈ Ioi (1:ℝ)
    · rw [indicator_of_mem hx1, hf, indicator_of_mem hx1]
    · rw [indicator_of_notMem hx1, hf, indicator_of_notMem hx1]; simp
  rw [setIntegral_congr_fun measurableSet_Ioi hl, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]

/-! ### The `X = 1` tail on the Mellin side -/

set_option maxHeartbeats 1000000 in
lemma integrable_H_mul_kerL (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {p : ℂ}
    (hp : p.re = 1 / 4) (j : ℕ) {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) :
    Integrable fun y : ℝ => H χ (sL α y) * kerL p j α y := by
  have hc0 : 0 < 1 - α := by linarith [hα.2]
  have hc1 : 1 - α < 1 / 4 := by linarith [hα.1]
  obtain ⟨hHi, -⟩ := H_line_mem χ hχ hGRH hc0 hc1
  have hHi' : Integrable fun y : ℝ => H χ (sL α y) := hHi
  have hh0 : 0 < α - 3 / 4 := by linarith [hα.1]
  have hlow : ∀ y : ℝ, α - 3 / 4 ≤ ‖starRingEnd ℂ (p - sL α y)‖ := by
    intro y
    rw [Complex.norm_conj]
    have h1 := abs_re_le_norm (p - sL α y)
    have hre : (p - sL α y).re = α - 3 / 4 := by
      simp only [sL, sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, hp]
      ring
    rw [hre, abs_of_pos hh0] at h1
    exact h1
  have hne : ∀ y : ℝ, starRingEnd ℂ (p - sL α y) ≠ 0 := fun y h0 => by
    have := hlow y
    rw [h0, norm_zero] at this
    linarith
  have hcont : Continuous (kerL p j α) := by
    have h1 : Continuous fun y : ℝ => (starRingEnd ℂ (p - sL α y)) ^ (j + 1) :=
      (Complex.continuous_conj.comp (continuous_const.sub (continuous_sL α))).pow _
    show Continuous fun y : ℝ => (j ! : ℂ) / (starRingEnd ℂ (p - sL α y)) ^ (j + 1)
    exact Continuous.div (f := fun _ : ℝ => (j ! : ℂ)) continuous_const h1
      fun y => pow_ne_zero _ (hne y)
  have hb : ∀ᵐ y ∂(volume : Measure ℝ), ‖kerL p j α y‖ ≤ (j ! : ℝ) / (α - 3 / 4) ^ (j + 1) := by
    refine Eventually.of_forall fun y => ?_
    rw [kerL, norm_div, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hh0 _)
      (pow_le_pow_left₀ hh0.le (hlow y) _)
  exact Integrable.mul_bdd (f := fun y : ℝ => H χ (sL α y)) (g := kerL p j α) hHi'
    hcont.aestronglyMeasurable hb

/-- **The cross term for a block.** `∫₁^∞ f_χ conj(P_B) x^{1-2α} dx` is
`(1/2π) ∫ H conj(Σ_{ρ ∈ B} ppH χ ρ)` on `Re s = 1 - α`. -/
theorem cross_block (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {K : ℕ}
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) (B : Finset (zeros χ)) {α : ℝ}
    (hα : α ∈ Ioo (3 / 4 : ℝ) 1) :
    IntegrableOn (fun x : ℝ => fM χ x * starRingEnd ℂ (PsumL (zcB χ K B) (zs χ K) (zn χ K) x) *
      ((x ^ (1 - 2 * α) : ℝ) : ℂ)) (Ioi 1) ∧
    Integrable (fun y : ℝ => H χ (sL α y) * starRingEnd ℂ (∑ ρ ∈ B, ppH χ ρ (sL α y))) ∧
    ∫ x in Ioi (1:ℝ), fM χ x * starRingEnd ℂ (PsumL (zcB χ K B) (zs χ K) (zn χ K) x) *
      ((x ^ (1 - 2 * α) : ℝ) : ℂ) =
      (1 / (2 * Real.pi)) • ∫ y : ℝ, H χ (sL α y) * starRingEnd ℂ (∑ ρ ∈ B, ppH χ ρ (sL α y)) := by
  classical
  set u := B ×ˢ (Finset.univ : Finset (Fin K)) with hu
  set pa : zeros χ × Fin K → ℂ := fun a => (1 - (a.1 : ℂ)) / 2 with hpa
  have hpre : ∀ a, (pa a).re = 1 / 4 := by
    intro a
    have := hGRH a.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2
    simp only [hpa, div_re, sub_re, one_re, this]
    norm_num
  set g : zeros χ × Fin K → ℝ → ℂ := fun a x =>
    (Real.log x : ℂ) ^ (a.2 : ℕ) * (x : ℂ) ^ (-(starRingEnd ℂ (pa a)) + ((1 - 2 * α : ℝ) : ℂ))
    with hg
  have hpt : ∀ x : ℝ, 1 < x → fM χ x *
      starRingEnd ℂ (PsumL (zcB χ K B) (zs χ K) (zn χ K) x) * ((x ^ (1 - 2 * α) : ℝ) : ℂ) =
      ∑ a ∈ u, starRingEnd ℂ (zcB χ K B a) * (fM χ x * g a x) := by
    intro x hx
    have hx0 : (0:ℝ) < x := by linarith
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
    rw [PsumL_zcB, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [hg, hpa, zs, zn, map_mul, map_pow, map_neg, Complex.conj_ofReal,
      conj_ofReal_cpow hx0]
    rw [Complex.ofReal_cpow hx0.le, cpow_add _ _ hxc]
    ring
  have hpair := fun a : zeros χ × Fin K => pair_data χ hχ hGRH (hpre a) a.2 hα
  have hint : IntegrableOn
      (fun x => ∑ a ∈ u, starRingEnd ℂ (zcB χ K B a) * (fM χ x * g a x)) (Ioi 1) :=
    integrable_finsetSum _ fun a _ => (hpair a).1.const_mul _
  have hker : ∀ y : ℝ, starRingEnd ℂ (∑ ρ ∈ B, ppH χ ρ (sL α y)) =
      ∑ a ∈ u, starRingEnd ℂ (zcB χ K B a) * kerL (pa a) a.2 α y := by
    intro y
    rw [hu, Finset.sum_product, map_sum]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [ppH, map_sum, ← sum_fin_ite (hK _ ρ.2) (fun j => starRingEnd ℂ (zeroCoef χ ρ j *
      ((j ! : ℂ) / ((1 - (ρ : ℂ)) / 2 - sL α y) ^ (j + 1))))]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [zcB, hρ, ite_true, zcAll]
    split_ifs
    · simp [kerL, hpa]
    · simp
  have hIk : ∀ a, Integrable fun y : ℝ =>
      H χ (sL α y) * (starRingEnd ℂ (zcB χ K B a) * kerL (pa a) a.2 α y) := by
    intro a
    refine ((integrable_H_mul_kerL χ hχ hGRH (hpre a) a.2 hα).const_mul
      (starRingEnd ℂ (zcB χ K B a))).congr (Eventually.of_forall fun y => ?_)
    simp only
    ring
  have hHS : ∀ y : ℝ, H χ (sL α y) * starRingEnd ℂ (∑ ρ ∈ B, ppH χ ρ (sL α y)) =
      ∑ a ∈ u, H χ (sL α y) * (starRingEnd ℂ (zcB χ K B a) * kerL (pa a) a.2 α y) := by
    intro y
    rw [hker, Finset.mul_sum]
  refine ⟨hint.congr_fun (fun x hx => (hpt x hx).symm) measurableSet_Ioi,
    (integrable_finsetSum u fun a _ => hIk a).congr
      (Eventually.of_forall fun y => (hHS y).symm), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun x (hx : x ∈ Ioi (1:ℝ)) => hpt x hx,
    integral_finsetSum _ fun a _ => ((hpair a).1.const_mul _), funext hHS,
    integral_finsetSum _ fun a _ => hIk a, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul]
  change starRingEnd ℂ (zcB χ K B a) * pairX χ (pa a) a.2 α = _
  have e : ∫ y : ℝ, H χ (sL α y) * (starRingEnd ℂ (zcB χ K B a) * kerL (pa a) a.2 α y) =
      starRingEnd ℂ (zcB χ K B a) * ∫ y : ℝ, H χ (sL α y) * kerL (pa a) a.2 α y := by
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  rw [(hpair a).2, e, mul_smul_comm]

/-- **The `X = 1` tail of `f_χ - P_B` is bounded by the Mellin side.**
`∫₁^∞ |f_χ - P_B|² x^{1-2α} dx ≤ (1/2π) ∫ |H - Σ_{ρ ∈ B} ppH χ ρ|²` on `Re s = 1 - α`. -/
theorem tail_le_mellin (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {K : ℕ}
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) (B : Finset (zeros χ)) {α : ℝ}
    (hα : α ∈ Ioo (3 / 4 : ℝ) 1) :
    ∫ x in Ioi (1:ℝ), ‖fM χ x - PsumL (zcB χ K B) (zs χ K) (zn χ K) x‖ ^ 2 * x ^ (1 - 2 * α) ≤
      (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖H χ (sL α y) - ∑ ρ ∈ B, ppH χ ρ (sL α y)‖ ^ 2 := by
  set P := PsumL (zcB χ K B) (zs χ K) (zn χ K) with hP
  set S : ℝ → ℂ := fun y => ∑ ρ ∈ B, ppH χ ρ (sL α y) with hS
  obtain ⟨hci, hHSi, hcross⟩ := cross_block χ hχ hGRH hK B hα
  obtain ⟨hpl, hS2⟩ := block_plancherel χ hGRH hK B hα
  have hfi := integrableOn_fM_of_GRH χ hχ hGRH hα
  have h3 : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1) :=
    hfi.mono_set (Ioi_subset_Ioi zero_le_one)
  have h4 : IntegrableOn (fun x : ℝ => ‖P x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1) :=
    integrableOn_PsumL_sq (summable_zcB χ K B) (zs_re χ hGRH K) (zn_lt χ K) (α := α) hα.1
  have hc0 : 0 < 1 - α := by linarith [hα.2]
  have hc1 : 1 - α < 1 / 4 := by linarith [hα.1]
  obtain ⟨-, h2⟩ := H_line_mem χ hχ hGRH hc0 hc1
  have h2' : MemLp (fun y : ℝ => H χ (sL α y)) 2 := h2
  have hH2 : Integrable fun y : ℝ => ‖H χ (sL α y)‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm h2'.aestronglyMeasurable).mp h2'
  -- the `x`-side expansion
  have hx : ∫ x in Ioi (1:ℝ), ‖fM χ x - P x‖ ^ 2 * x ^ (1 - 2 * α) =
      (∫ x in Ioi (1:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) +
        (∫ x in Ioi (1:ℝ), ‖P x‖ ^ 2 * x ^ (1 - 2 * α)) -
        2 * (∫ x in Ioi (1:ℝ), fM χ x * starRingEnd ℂ (P x) * ((x ^ (1 - 2 * α) : ℝ) : ℂ)).re := by
    have hre' : (∫ x in Ioi (1:ℝ), fM χ x * starRingEnd ℂ (P x) *
        ((x ^ (1 - 2 * α) : ℝ) : ℂ)).re = ∫ x in Ioi (1:ℝ), (fM χ x * starRingEnd ℂ (P x) *
          ((x ^ (1 - 2 * α) : ℝ) : ℂ)).re := (integral_re hci).symm
    have hpt : ∀ x ∈ Ioi (1:ℝ), ‖fM χ x - P x‖ ^ 2 * x ^ (1 - 2 * α) =
        ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) + ‖P x‖ ^ 2 * x ^ (1 - 2 * α) -
          2 * (fM χ x * starRingEnd ℂ (P x) * ((x ^ (1 - 2 * α) : ℝ) : ℂ)).re := by
      intro x _
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_sub, Complex.re_mul_ofReal]
      ring
    rw [hre', setIntegral_congr_fun measurableSet_Ioi hpt,
      integral_sub (f := fun x => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) + ‖P x‖ ^ 2 * x ^ (1 - 2 * α))
        (g := fun x => 2 * (fM χ x * starRingEnd ℂ (P x) * ((x ^ (1 - 2 * α) : ℝ) : ℂ)).re)
        (μ := volume.restrict (Ioi 1)) (by exact h3.add h4) (by exact hci.re.const_mul 2),
      integral_add (f := fun x => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))
        (g := fun x => ‖P x‖ ^ 2 * x ^ (1 - 2 * α)) (μ := volume.restrict (Ioi 1))
        (by exact h3) (by exact h4), integral_const_mul]
  -- the Mellin-side expansion
  have hy : ∫ y : ℝ, ‖H χ (sL α y) - S y‖ ^ 2 =
      (∫ y : ℝ, ‖H χ (sL α y)‖ ^ 2) + (∫ y : ℝ, ‖S y‖ ^ 2) -
        2 * (∫ y : ℝ, H χ (sL α y) * starRingEnd ℂ (S y)).re := by
    have hre' : (∫ y : ℝ, H χ (sL α y) * starRingEnd ℂ (S y)).re =
        ∫ y : ℝ, (H χ (sL α y) * starRingEnd ℂ (S y)).re := (integral_re hHSi).symm
    have hpt : (fun y : ℝ => ‖H χ (sL α y) - S y‖ ^ 2) = fun y =>
        ‖H χ (sL α y)‖ ^ 2 + ‖S y‖ ^ 2 - 2 * (H χ (sL α y) * starRingEnd ℂ (S y)).re := by
      funext y
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_sub]
    rw [hre', hpt,
      integral_sub (f := fun y => ‖H χ (sL α y)‖ ^ 2 + ‖S y‖ ^ 2)
        (g := fun y => 2 * (H χ (sL α y) * starRingEnd ℂ (S y)).re) (μ := volume)
        (by exact hH2.add hS2) (by exact hHSi.re.const_mul 2),
      integral_add (f := fun y => ‖H χ (sL α y)‖ ^ 2) (g := fun y => ‖S y‖ ^ 2) (μ := volume)
        hH2 hS2, integral_const_mul]
  -- the pieces
  have hmono : ∫ x in Ioi (1:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) ≤
      ∫ x in Ioi (0:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) :=
    setIntegral_mono_set hfi ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun x hx => mul_nonneg (sq_nonneg _)
        (Real.rpow_nonneg (le_of_lt hx) _)))
      (Eventually.of_forall fun x (hx : x ∈ Ioi (1:ℝ)) => (Ioi_subset_Ioi zero_le_one hx : x ∈ Ioi (0:ℝ)))
  have hct : ∫ x in Ioi (0:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) =
      (1 / (2 * Real.pi)) * ∫ y : ℝ, ‖H χ (sL α y)‖ ^ 2 :=
    normF_eq_counterterm χ hχ hGRH hα
  have hcr : (∫ x in Ioi (1:ℝ), fM χ x * starRingEnd ℂ (P x) * ((x ^ (1 - 2 * α) : ℝ) : ℂ)).re =
      (1 / (2 * Real.pi)) * (∫ y : ℝ, H χ (sL α y) * starRingEnd ℂ (S y)).re := by
    rw [hcross, smul_re, smul_eq_mul]
  rw [hx, hy, hpl, hcr]
  have hpi : 0 < 1 / (2 * Real.pi) := by positivity
  nlinarith

/-! ### Elementary bounds -/

lemma sq_sum_le_card_mul {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using this

lemma summable_inv_one_add_sq_nat : Summable fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹ := by
  have h : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h.mul_left 2)
  have h1 : (0:ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have h2 : (0:ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
  rw [mul_one_div, le_div_iff₀ h1, inv_mul_eq_div, div_le_iff₀ h2]
  push_cast
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

lemma summable_inv_one_add_sq_int : Summable fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹ := by
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using summable_inv_one_add_sq_nat
  · simpa using summable_inv_one_add_sq_nat

lemma one_add_mul_exp_le {r : ℝ} (hr : 0 ≤ r) :
    (1 + r) * Real.exp (-(r / 2)) ≤ 48 * Real.exp 1 * (1 + r ^ 2)⁻¹ := by
  have h := Real.pow_div_factorial_le_exp (1 + r / 2) (by positivity) 3
  have hf : ((3 ! : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf, div_le_iff₀ (by norm_num), Real.exp_add] at h
  have hq : 0 < 1 + r ^ 2 := by positivity
  have he : Real.exp (r / 2) * Real.exp (-(r / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [le_mul_inv_iff₀ hq]
  have h3 : (1 + r) * (1 + r ^ 2) ≤ 8 * (1 + r / 2) ^ 3 := by
    nlinarith [sq_nonneg r, mul_nonneg hr (sq_nonneg r)]
  have hE := Real.exp_pos (-(r / 2))
  calc (1 + r) * Real.exp (-(r / 2)) * (1 + r ^ 2)
      = (1 + r) * (1 + r ^ 2) * Real.exp (-(r / 2)) := by ring
    _ ≤ 8 * (1 + r / 2) ^ 3 * Real.exp (-(r / 2)) := mul_le_mul_of_nonneg_right h3 hE.le
    _ ≤ 8 * (Real.exp 1 * Real.exp (r / 2) * 6) * Real.exp (-(r / 2)) := by gcongr
    _ = 48 * Real.exp 1 * (Real.exp (r / 2) * Real.exp (-(r / 2))) := by ring
    _ = 48 * Real.exp 1 := by rw [he, mul_one]

lemma inv_one_add_sq_le_six {y n : ℝ} (h1 : n - 1 / 4 ≤ y) (h2 : y ≤ n + 5 / 4) :
    (1 + y ^ 2)⁻¹ ≤ 6 * (1 + n ^ 2)⁻¹ := by
  have hle : (1 + n ^ 2) / 6 ≤ 1 + y ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2), sq_nonneg (n + y)]
  have := inv_anti₀ (by positivity : 0 < (1 + n ^ 2) / 6) hle
  rwa [inv_div, div_eq_mul_inv] at this

lemma inv_one_add_sq_succ_le (n : ℝ) : (1 + (n + 1) ^ 2)⁻¹ ≤ 3 * (1 + n ^ 2)⁻¹ := by
  have hle : (1 + n ^ 2) / 3 ≤ 1 + (n + 1) ^ 2 := by nlinarith [sq_nonneg (n + 2)]
  have := inv_anti₀ (by positivity : 0 < (1 + n ^ 2) / 3) hle
  rwa [inv_div, div_eq_mul_inv] at this

lemma goodSep_pos (χ : DirichletCharacter ℂ N) (τ : ℝ) : 0 < goodSep χ τ := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hZ : 1 ≤ Z (3 / 2) := Z_ge_one
  have hτ := abs_nonneg τ
  have h0 : 1 ≤ 10 * (N : ℝ) * (|τ| + 8) := by nlinarith
  have h1 : 1 ≤ 10 * (N : ℝ) * (|τ| + 8) * Z (3 / 2) := by nlinarith
  have hl : 0 ≤ Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / Real.log (78 / 77) :=
    div_nonneg (Real.log_nonneg h1) (Real.log_pos (by norm_num)).le
  rw [goodSep]
  exact one_div_pos.mpr (by linarith)

/-! ### Bounds for `H` on the boundary of a block rectangle -/

/-- `H` on a horizontal segment at a good height near `m`. -/
lemma norm_H_horizontal (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (T : ℝ), T ∈ Icc ((m : ℝ) - 1 / 4) (m + 1 / 4) →
      (∀ σ ∈ Icc (1 / 4 : ℝ) 3, ‖(LFunction χ (σ + ((-2 * T : ℝ) : ℂ) * I))⁻¹‖ ≤
        Real.exp (goodExp χ (-2 * m))) →
      ∀ σ ∈ Icc (1 / 8 : ℝ) (3 / 8), ‖H χ ((σ : ℂ) + T * I)‖ ≤ C * (1 + (m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨W, hW0, hW⟩ := norm_Fx_horizontal χ hχ
  obtain ⟨D, hD⟩ := goodExp_le χ
  set A := Real.exp (D + Real.pi / 2) + ‖phi χ 0‖ with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨W * (5 / 4) * A * Real.exp (Real.pi / 8) * (48 * Real.exp 1), by positivity, ?_⟩
  intro m T hT hL σ hσ
  have hF := hW 1 le_rfl T (-2 * T) _ rfl hL σ hσ
  have hFx : Fx χ 1 ((σ : ℂ) + T * I) = H χ ((σ : ℂ) + T * I) := by simp [Fx]
  rw [hFx] at hF
  set r := |(m : ℝ)| with hr
  have hr0 : 0 ≤ r := abs_nonneg _
  have hT1 : r - 1 / 4 ≤ |T| := by
    have h := abs_sub_abs_le_abs_sub (m : ℝ) T
    have h' : |(m : ℝ) - T| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hT.2], by linarith [hT.1]⟩
    linarith
  have hT2 : |T| ≤ r + 1 / 4 := by
    have h := abs_sub_abs_le_abs_sub T (m : ℝ)
    have h' : |T - (m : ℝ)| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [hT.1], by linarith [hT.2]⟩
    linarith
  have hg : goodExp χ (-2 * m) ≤ D + Real.pi / 2 + Real.pi / 8 * r := by
    have h := hD (-2 * m)
    rw [abs_mul, abs_neg, abs_two] at h
    linarith
  have hE1 : Real.exp (goodExp χ (-2 * m)) + ‖phi χ 0‖ ≤ A * Real.exp (Real.pi / 8 * r) := by
    have e1 := Real.exp_le_exp.mpr hg
    rw [Real.exp_add] at e1
    have e2 : 1 ≤ Real.exp (Real.pi / 8 * r) := Real.one_le_exp (by positivity)
    rw [hA]
    nlinarith [norm_nonneg (phi χ 0)]
  have hE2 : 1 + |T| ≤ 5 / 4 * (1 + r) := by linarith
  have hE3 : Real.exp (-(Real.pi * |T|) / 2) * Real.exp (Real.pi / 8 * r) ≤
      Real.exp (Real.pi / 8) * Real.exp (-(r / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hT1 Real.pi_pos.le
    have h2 := mul_nonneg (sub_nonneg.mpr Real.two_le_pi) hr0
    nlinarith
  have hdec := one_add_mul_exp_le hr0
  have hr2 : r ^ 2 = (m : ℝ) ^ 2 := sq_abs _
  have hexp0 := Real.exp_pos (-(Real.pi * |T|) / 2)
  have hexp1 := Real.exp_pos (Real.pi / 8)
  calc ‖H χ ((σ : ℂ) + T * I)‖
      ≤ W * ((1 + |T|) * Real.exp (-(Real.pi * |T|) / 2) *
          (Real.exp (goodExp χ (-2 * m)) + ‖phi χ 0‖)) := by
        rw [← mul_assoc, ← mul_assoc]; exact hF
    _ ≤ W * ((5 / 4 * (1 + r)) * Real.exp (-(Real.pi * |T|) / 2) *
          (A * Real.exp (Real.pi / 8 * r))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hE2 hexp0.le)
          hE1 (by positivity) (by positivity)) hW0
    _ = W * (5 / 4) * A * ((1 + r) *
          (Real.exp (-(Real.pi * |T|) / 2) * Real.exp (Real.pi / 8 * r))) := by ring
    _ ≤ W * (5 / 4) * A * ((1 + r) * (Real.exp (Real.pi / 8) * Real.exp (-(r / 2)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE3 (by positivity)) ?_
        positivity
    _ = W * (5 / 4) * A * Real.exp (Real.pi / 8) * ((1 + r) * Real.exp (-(r / 2))) := by ring
    _ ≤ W * (5 / 4) * A * Real.exp (Real.pi / 8) * (48 * Real.exp 1 * (1 + r ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = _ := by rw [hr2]; ring

/-- **`H` on the boundary of the block rectangle** `[1/8, 3/8] × [t_n, t_{n+1}]` is
`≤ V (1 + n²)⁻¹`. -/
theorem norm_H_rect_boundary (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ) (t : ℤ → ℝ) (ht1 : ∀ n : ℤ, t n ∈ Icc ((n : ℝ) - 1 / 4) (n + 1 / 4))
    (ht2 : ∀ n : ℤ, ∀ σ ∈ Icc (1 / 4 : ℝ) 3, LFunction χ (σ + ((-2 * t n : ℝ) : ℂ) * I) ≠ 0 ∧
        ‖(LFunction χ (σ + ((-2 * t n : ℝ) : ℂ) * I))⁻¹‖ ≤ Real.exp (goodExp χ (-2 * n))) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ n : ℤ, ∀ s ∈ Icc (1 / 8 : ℝ) (3 / 8) ×ℂ Icc (t n) (t (n + 1)),
      (s.re = 1 / 8 ∨ s.re = 3 / 8 ∨ s.im = t n ∨ s.im = t (n + 1)) →
        ‖H χ s‖ ≤ V * (1 + (n : ℝ) ^ 2)⁻¹ := by
  obtain ⟨E1, hE1⟩ := norm_H_le χ hχ hGRH (c' := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨E2, hE2⟩ := norm_H_three_eighths_le χ hprim hχ hGRH
  obtain ⟨C, hC0, hC⟩ := norm_H_horizontal χ hχ
  refine ⟨6 * |E1| + 6 * |E2| + 3 * C, by positivity, fun n s hs hb => ?_⟩
  obtain ⟨hsre, hsim⟩ := mem_reProdIm.mp hs
  have hn1 := ht1 n
  have hn2 := ht1 (n + 1)
  push_cast at hn2
  have hq : 0 ≤ (1 + (n : ℝ) ^ 2)⁻¹ := by positivity
  have hy6 : (1 + s.im ^ 2)⁻¹ ≤ 6 * (1 + (n : ℝ) ^ 2)⁻¹ :=
    inv_one_add_sq_le_six (by linarith [hsim.1, hn1.1]) (by linarith [hsim.2, hn2.2])
  have hyq : 0 ≤ (1 + s.im ^ 2)⁻¹ := by positivity
  have hfin : ∀ X : ℝ, ‖H χ s‖ ≤ X → X ≤ (6 * |E1| + 6 * |E2| + 3 * C) * (1 + (n : ℝ) ^ 2)⁻¹ →
      ‖H χ s‖ ≤ (6 * |E1| + 6 * |E2| + 3 * C) * (1 + (n : ℝ) ^ 2)⁻¹ := fun X h1 h2 => h1.trans h2
  rcases hb with hb | hb | hb | hb
  · refine hfin _ (hE1 s (by linarith) (le_of_eq hb)) ?_
    have h1 : E1 * (1 + s.im ^ 2)⁻¹ ≤ |E1| * (6 * (1 + (n : ℝ) ^ 2)⁻¹) :=
      (mul_le_mul_of_nonneg_right (le_abs_self E1) hyq).trans
        (mul_le_mul_of_nonneg_left hy6 (abs_nonneg _))
    nlinarith [abs_nonneg E2]
  · have hs' : s = ((3 / 8 : ℝ) : ℂ) + (s.im : ℂ) * I := by
      apply Complex.ext <;> simp [hb]
    have hE2s : ‖H χ s‖ ≤ E2 * (1 + s.im ^ 2)⁻¹ := by
      have := hE2 s.im
      rwa [← hs'] at this
    refine hfin _ hE2s ?_
    have h1 : E2 * (1 + s.im ^ 2)⁻¹ ≤ |E2| * (6 * (1 + (n : ℝ) ^ 2)⁻¹) :=
      (mul_le_mul_of_nonneg_right (le_abs_self E2) hyq).trans
        (mul_le_mul_of_nonneg_left hy6 (abs_nonneg _))
    nlinarith [abs_nonneg E1]
  · have hs' : s = ((s.re : ℝ) : ℂ) + ((t n : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hb]
    have h := hC n (t n) hn1 (fun σ hσ => (ht2 n σ hσ).2) s.re hsre
    rw [← hs'] at h
    refine hfin _ h ?_
    nlinarith [abs_nonneg E1, abs_nonneg E2]
  · have hs' : s = ((s.re : ℝ) : ℂ) + ((t (n + 1) : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hb]
    have h := hC (n + 1) (t (n + 1)) (ht1 (n + 1)) (fun σ hσ => (ht2 (n + 1) σ hσ).2) s.re hsre
    rw [← hs'] at h
    push_cast at h
    refine hfin _ h ?_
    have h3 := inv_one_add_sq_succ_le (n : ℝ)
    have h4 : C * (1 + ((n : ℝ) + 1) ^ 2)⁻¹ ≤ C * (3 * (1 + (n : ℝ) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left h3 hC0
    nlinarith [abs_nonneg E1, abs_nonneg E2]

/-! ### Bounds for the principal parts -/

lemma term_le {j K : ℕ} (hj : j < K) {D d : ℝ} (hD : 1 ≤ D) (hd : 0 < d) (hs : 1 ≤ D * d) :
    (j ! : ℝ) / d ^ (j + 1) * (D * d) ≤ K ! * D ^ K := by
  have h1d : 1 / d ≤ D := by rw [div_le_iff₀ hd]; linarith
  have e : (j ! : ℝ) / d ^ (j + 1) * (D * d) = j ! * D * (1 / d) ^ j := by
    rw [one_div_pow, pow_succ]
    field_simp
  rw [e]
  have hpow : (1 / d) ^ j ≤ D ^ j := pow_le_pow_left₀ (div_nonneg zero_le_one hd.le) h1d j
  have hD0 : 0 ≤ D := by linarith
  calc (j ! : ℝ) * D * (1 / d) ^ j ≤ j ! * D * D ^ j :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) hD0)
    _ = j ! * D ^ (j + 1) := by ring
    _ ≤ K ! * D ^ K := mul_le_mul (by exact_mod_cast Nat.factorial_le hj.le)
        (pow_le_pow_right₀ hD hj) (pow_nonneg hD0 _) (Nat.cast_nonneg _)

/-- `|ppH χ ρ s| · D |p - s| ≤ K! D^K Σ_j |zeroCoef χ ρ j|` when `D |p - s| ≥ 1 ≤ D`. -/
lemma norm_ppH_mul_le (χ : DirichletCharacter ℂ N) {ρ : ℂ} {K : ℕ} (hK : mult χ ρ ≤ K) {s : ℂ}
    {D : ℝ} (hD : 1 ≤ D) (hs : 1 ≤ D * ‖(1 - ρ) / 2 - s‖) :
    ‖ppH χ ρ s‖ * (D * ‖(1 - ρ) / 2 - s‖) ≤
      K ! * D ^ K * ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ := by
  have hd0 : 0 < ‖(1 - ρ) / 2 - s‖ := by
    by_contra h
    have h0 : ‖(1 - ρ) / 2 - s‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    rw [h0, mul_zero] at hs
    linarith
  have hDd : 0 ≤ D * ‖(1 - ρ) / 2 - s‖ := by linarith
  have hnorm : ‖ppH χ ρ s‖ ≤ ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ *
      ((j ! : ℝ) / ‖(1 - ρ) / 2 - s‖ ^ (j + 1)) := by
    rw [ppH]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  calc ‖ppH χ ρ s‖ * (D * ‖(1 - ρ) / 2 - s‖)
      ≤ (∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ *
          ((j ! : ℝ) / ‖(1 - ρ) / 2 - s‖ ^ (j + 1))) * (D * ‖(1 - ρ) / 2 - s‖) :=
        mul_le_mul_of_nonneg_right hnorm hDd
    _ = ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ *
          ((j ! : ℝ) / ‖(1 - ρ) / 2 - s‖ ^ (j + 1) * (D * ‖(1 - ρ) / 2 - s‖)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ * (K ! * D ^ K) :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          (term_le (by have := Finset.mem_range.mp hj; omega) hD hd0 hs) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

lemma norm_ppH_le (χ : DirichletCharacter ℂ N) {ρ : ℂ} {K : ℕ} (hK : mult χ ρ ≤ K) {s : ℂ}
    {D : ℝ} (hD : 1 ≤ D) (hs : 1 ≤ D * ‖(1 - ρ) / 2 - s‖) :
    ‖ppH χ ρ s‖ ≤ K ! * D ^ K * ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ :=
  (le_mul_of_one_le_right (norm_nonneg _) hs).trans (norm_ppH_mul_le χ hK hD hs)

/-- Off the pole, `|ppH χ ρ s|² (1 + (Im (p - s))²) ≤ 2 (K! D^K Σ_j |zeroCoef χ ρ j|)²`. -/
lemma sq_norm_ppH_le (χ : DirichletCharacter ℂ N) {ρ : ℂ} {K : ℕ} (hK : mult χ ρ ≤ K) {s : ℂ}
    {D : ℝ} (hD : 1 ≤ D) (hs : 1 ≤ D * ‖(1 - ρ) / 2 - s‖) :
    ‖ppH χ ρ s‖ ^ 2 * (1 + ((1 - ρ) / 2 - s).im ^ 2) ≤
      2 * (K ! * D ^ K * ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) ^ 2 := by
  set B := (K ! : ℝ) * D ^ K * ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ with hB
  set X := ‖ppH χ ρ s‖ with hX
  set d := ‖(1 - ρ) / 2 - s‖ with hd
  have h1 := norm_ppH_mul_le χ hK hD hs
  rw [← hB, ← hX, ← hd] at h1
  have hX0 : 0 ≤ X := norm_nonneg _
  have hd0 : 0 ≤ d := norm_nonneg _
  have hu := abs_im_le_norm ((1 - ρ) / 2 - s)
  rw [← hd] at hu
  set u := ((1 - ρ) / 2 - s).im with hu'
  have hXB : X ≤ B := (le_mul_of_one_le_right hX0 hs).trans h1
  have hXu : X * |u| ≤ B := by
    have : d ≤ D * d := le_mul_of_one_le_left hd0 hD
    calc X * |u| ≤ X * (D * d) := mul_le_mul_of_nonneg_left (hu.trans this) hX0
      _ ≤ B := h1
  have hXu' : X * |u| ≥ 0 := mul_nonneg hX0 (abs_nonneg _)
  have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  rw [hsq]
  nlinarith [mul_le_mul hXB hXB hX0 (hX0.trans hXB), mul_le_mul hXu hXu hXu' (hXu'.trans hXu)]

/-! ### Blocks of zeros -/

/-- The zeros with `-Im ρ / 2 ∈ (t n, t (n+1))`. -/
def blkSet (χ : DirichletCharacter ℂ N) (t : ℤ → ℝ) (n : ℤ) : Set (zeros χ) :=
  {ρ | t n < -(ρ : ℂ).im / 2 ∧ -(ρ : ℂ).im / 2 < t (n + 1)}

lemma finite_blkSet (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (t : ℤ → ℝ) (n : ℤ) :
    (blkSet χ t n).Finite := by
  refine ((finite_zeros_band χ hχ (-2 * t (n + 1)) (-2 * t n)).preimage
    Subtype.val_injective.injOn).subset fun ρ hρ => ?_
  obtain ⟨h1, h2⟩ := hρ
  exact ⟨ρ.2, by linarith, by linarith⟩

/-- The block `n` of zeros, as a finite set. -/
def blk (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (t : ℤ → ℝ) (n : ℤ) : Finset (zeros χ) :=
  (finite_blkSet χ hχ t n).toFinset

lemma mem_blk (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (t : ℤ → ℝ) (n : ℤ) (ρ : zeros χ) :
    ρ ∈ blk χ hχ t n ↔ t n < -(ρ : ℂ).im / 2 ∧ -(ρ : ℂ).im / 2 < t (n + 1) := by
  rw [blk, Set.Finite.mem_toFinset]
  rfl

/-- `Σ_{ρ ∈ block n} Σ_j |zeroCoef χ ρ j|`. -/
def Ablk (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (t : ℤ → ℝ) (n : ℤ) : ℝ :=
  ∑ ρ ∈ blk χ hχ t n, ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖

/-- The inverse distance scale of block `n`. -/
def dinv (χ : DirichletCharacter ℂ N) (n : ℤ) : ℝ :=
  8 + 2 / goodSep χ (-2 * n) + 2 / goodSep χ (-2 * ((n + 1 : ℤ) : ℝ))

lemma strictMono_of_heights {t : ℤ → ℝ} (ht1 : ∀ n : ℤ, t n ∈ Icc ((n : ℝ) - 1 / 4) (n + 1 / 4)) :
    StrictMono t := by
  refine strictMono_int_of_lt_succ fun n => ?_
  have h1 := ht1 n
  have h2 := ht1 (n + 1)
  push_cast at h2
  linarith [h1.2, h2.1]

lemma exists_Ioc_block {t : ℤ → ℝ} (ht1 : ∀ n : ℤ, t n ∈ Icc ((n : ℝ) - 1 / 4) (n + 1 / 4))
    (y : ℝ) : ∃ n : ℤ, y ∈ Ioc (t n) (t (n + 1)) := by
  set m := ⌊y⌋ with hm
  have hm1 : (m : ℝ) ≤ y := Int.floor_le y
  have hm2 : y < m + 1 := Int.lt_floor_add_one y
  have a1 := ht1 (m - 1)
  have a3 := ht1 (m + 1)
  have a4 := ht1 (m + 2)
  push_cast at a1 a3 a4
  by_cases h1 : y ≤ t m
  · refine ⟨m - 1, ?_, ?_⟩
    · linarith [a1.2]
    · rw [sub_add_cancel]; exact h1
  · push Not at h1
    by_cases h2 : y ≤ t (m + 1)
    · exact ⟨m, h1, h2⟩
    · push Not at h2
      refine ⟨m + 1, h2, ?_⟩
      rw [show m + 1 + 1 = m + 2 by ring]
      linarith [a4.1]

lemma disjoint_Ioc_block {t : ℤ → ℝ} (ht1 : ∀ n : ℤ, t n ∈ Icc ((n : ℝ) - 1 / 4) (n + 1 / 4)) :
    Pairwise (Function.onFun Disjoint fun n : ℤ => Ioc (t n) (t (n + 1))) := by
  have hmono := (strictMono_of_heights ht1).monotone
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · have : t (m + 1) ≤ t n := hmono (by omega)
    exact Set.disjoint_left.mpr fun y h1 h2 => by linarith [h1.2, h2.1]
  · have : t (n + 1) ≤ t m := hmono (by omega)
    exact Set.disjoint_left.mpr fun y h1 h2 => by linarith [h1.1, h2.2]

lemma blk_disjoint (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {t : ℤ → ℝ}
    (ht1 : ∀ n : ℤ, t n ∈ Icc ((n : ℝ) - 1 / 4) (n + 1 / 4)) {m n : ℤ} (hmn : m ≠ n) :
    Disjoint (blk χ hχ t m) (blk χ hχ t n) := by
  have hmono := (strictMono_of_heights ht1).monotone
  refine Finset.disjoint_left.mpr fun ρ h1 h2 => ?_
  rw [mem_blk] at h1 h2
  rcases lt_or_gt_of_ne hmn with h | h
  · have : t (m + 1) ≤ t n := hmono (by omega)
    linarith [h1.2, h2.1]
  · have : t (n + 1) ≤ t m := hmono (by omega)
    linarith [h1.1, h2.2]

/-- Every zero lies in a block. -/
lemma exists_blk (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {t : ℤ → ℝ}
    (ht1 : ∀ n : ℤ, t n ∈ Icc ((n : ℝ) - 1 / 4) (n + 1 / 4))
    (ht3 : ∀ n : ℤ, ∀ u : ℂ, LFunction χ u = 0 → u.re = 1 / 2 →
      goodSep χ (-2 * n) ≤ |-2 * t n - u.im|) (ρ : zeros χ) :
    ∃ n : ℤ, ρ ∈ blk χ hχ t n := by
  obtain ⟨n, hn⟩ := exists_Ioc_block ht1 (-(ρ : ℂ).im / 2)
  refine ⟨n, (mem_blk χ hχ t n ρ).mpr ⟨hn.1, lt_of_le_of_ne hn.2 fun h => ?_⟩⟩
  have hre := hGRH ρ ρ.2.1 ρ.2.2.1 ρ.2.2.2
  have hs := ht3 (n + 1) ρ ρ.2.2.2 hre
  rw [← h] at hs
  have : -2 * (-(ρ : ℂ).im / 2) - (ρ : ℂ).im = 0 := by ring
  rw [this, abs_zero] at hs
  linarith [goodSep_pos χ (-2 * ((n + 1 : ℤ) : ℝ))]

/-! ### The block remainder -/

lemma pole_re (χ : DirichletCharacter ℂ N) (hGRH : GRH χ) (ρ : zeros χ) :
    ((1 - (ρ : ℂ)) / 2).re = 1 / 4 := by
  rw [show ((1 - (ρ : ℂ)) / 2).re = (1 - (ρ : ℂ).re) / 2 by simp,
    hGRH ρ ρ.2.1 ρ.2.2.1 ρ.2.2.2]
  norm_num

lemma pole_im (ρ : ℂ) : ((1 - ρ) / 2).im = -ρ.im / 2 := by simp

lemma two_div_le_dinv0 (χ : DirichletCharacter ℂ N) (n : ℤ) :
    2 / goodSep χ (-2 * n) ≤ dinv χ n := by
  have := div_pos two_pos (goodSep_pos χ (-2 * ((n + 1 : ℤ) : ℝ)))
  rw [dinv]; linarith

lemma two_div_le_dinv1 (χ : DirichletCharacter ℂ N) (n : ℤ) :
    2 / goodSep χ (-2 * ((n + 1 : ℤ) : ℝ)) ≤ dinv χ n := by
  have := div_pos two_pos (goodSep_pos χ (-2 * n))
  rw [dinv]; linarith

lemma eight_le_dinv (χ : DirichletCharacter ℂ N) (n : ℤ) : 8 ≤ dinv χ n := by
  have := div_pos two_pos (goodSep_pos χ (-2 * n))
  have := div_pos two_pos (goodSep_pos χ (-2 * ((n + 1 : ℤ) : ℝ)))
  rw [dinv]; linarith

set_option maxHeartbeats 2000000 in
/-- **The block remainder.** On the block rectangle `[1/8, 3/8] × [t_n, t_{n+1}]`,
`H - Σ_{ρ ∈ block n} ppH χ ρ` extends holomorphically, and the maximum principle bounds it by
`V (1 + n²)⁻¹ + K! dinv_n^K A_n`. -/
theorem block_rem (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ) {K : ℕ} (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (t : ℤ → ℝ) (ht1 : ∀ n : ℤ, t n ∈ Icc ((n : ℝ) - 1 / 4) (n + 1 / 4))
    (ht2 : ∀ n : ℤ, ∀ σ ∈ Icc (1 / 4 : ℝ) 3, LFunction χ (σ + ((-2 * t n : ℝ) : ℂ) * I) ≠ 0 ∧
        ‖(LFunction χ (σ + ((-2 * t n : ℝ) : ℂ) * I))⁻¹‖ ≤ Real.exp (goodExp χ (-2 * n)))
    (ht3 : ∀ n : ℤ, ∀ u : ℂ, LFunction χ u = 0 → u.re = 1 / 2 →
      goodSep χ (-2 * n) ≤ |-2 * t n - u.im|) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ n : ℤ, ∃ g : ℂ → ℂ,
      (∀ s ∈ Icc (1 / 8 : ℝ) (3 / 8) ×ℂ Icc (t n) (t (n + 1)),
        ‖g s‖ ≤ V * (1 + (n : ℝ) ^ 2)⁻¹ + K ! * dinv χ n ^ K * Ablk χ hχ t n) ∧
      ∀ s ∈ Icc (1 / 8 : ℝ) (3 / 8) ×ℂ Icc (t n) (t (n + 1)), s.re ≠ 1 / 4 →
        g s = H χ s - ∑ ρ ∈ blk χ hχ t n, ppH χ ρ s := by
  classical
  obtain ⟨V, hV0, hV⟩ := norm_H_rect_boundary χ hprim hχ hGRH t ht1 ht2
  refine ⟨V, hV0, fun n => ?_⟩
  set Rn : Set ℂ := Icc (1 / 8 : ℝ) (3 / 8) ×ℂ Icc (t n) (t (n + 1)) with hRn
  set B := blk χ hχ t n with hB
  set S : Finset ℂ := B.image fun ρ : zeros χ => (1 - (ρ : ℂ)) / 2 with hS
  set f : ℂ → ℂ := fun s => H χ s - ∑ ρ ∈ B, ppH χ ρ s with hf
  have hzre : ∀ ρ : zeros χ, (ρ : ℂ).re = 1 / 2 := fun ρ => hGRH ρ ρ.2.1 ρ.2.2.1 ρ.2.2.2
  have htn : t n < t (n + 1) := strictMono_of_heights ht1 (lt_add_one n)
  have hgs0 := goodSep_pos χ (-2 * n)
  have hgs1 := goodSep_pos χ (-2 * ((n + 1 : ℤ) : ℝ))
  have hSmem : ∀ p ∈ S, p.re = 1 / 4 ∧ t n < p.im ∧ p.im < t (n + 1) := by
    intro p hp
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hp
    rw [hB, mem_blk] at hρ
    exact ⟨pole_re χ hGRH ρ, by rw [pole_im]; exact hρ.1, by rw [pole_im]; exact hρ.2⟩
  have hnotS : ∀ s : ℂ, s.re ≠ 1 / 4 → s ∉ S := fun s hs h => hs (hSmem s h).1
  have hnotS' : ∀ s : ℂ, (s.im = t n ∨ s.im = t (n + 1)) → s ∉ S := by
    intro s hs h
    have := hSmem s h
    rcases hs with hs | hs <;> rw [hs] at this <;> linarith [this.2.1, this.2.2]
  -- regularity off the poles
  have hd : ∀ s ∈ Rn, s ∉ S → DifferentiableAt ℂ f s := by
    intro s hs hsS
    obtain ⟨hsre, hsim⟩ := mem_reProdIm.mp hs
    have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hsre; linarith [hsre.1]
    have hL : LFunction χ (1 - 2 * s) ≠ 0 := by
      intro h0
      set u := 1 - 2 * s with hu
      have hure : u.re = 1 - 2 * s.re := by simp [hu]
      have huim : u.im = -2 * s.im := by simp [hu]
      have hu1 : 0 < u.re := by rw [hure]; linarith [hsre.2]
      have hu2 : u.re < 1 := by rw [hure]; linarith [hsre.1]
      have hu12 : u.re = 1 / 2 := hGRH u hu1 hu2 h0
      have hsep0 := ht3 n u h0 hu12
      have hsep1 := ht3 (n + 1) u h0 hu12
      rw [huim] at hsep0 hsep1
      have hne0 : s.im ≠ t n := fun h => by
        rw [h, show -2 * t n - -2 * t n = (0:ℝ) by ring, abs_zero] at hsep0
        linarith
      have hne1 : s.im ≠ t (n + 1) := fun h => by
        rw [h, show -2 * t (n + 1) - -2 * t (n + 1) = (0:ℝ) by ring, abs_zero] at hsep1
        linarith
      have hmem : (⟨u, hu1, hu2, h0⟩ : zeros χ) ∈ B := by
        rw [hB, mem_blk]
        show t n < -u.im / 2 ∧ -u.im / 2 < t (n + 1)
        rw [huim, show -(-2 * s.im) / 2 = s.im by ring]
        exact ⟨lt_of_le_of_ne hsim.1 (Ne.symm hne0), lt_of_le_of_ne hsim.2 hne1⟩
      apply hsS
      refine Finset.mem_image.mpr ⟨_, hmem, ?_⟩
      show (1 - u) / 2 = s
      rw [hu]
      ring
    have hH : DifferentiableAt ℂ (H χ) s :=
      differentiableAt_H_of_ne χ hχ hs0 hL (by linarith [hsre.1])
    have hP : DifferentiableAt ℂ (fun z => ∑ ρ ∈ B, ppH χ ρ z) s :=
      DifferentiableAt.fun_sum fun ρ hρ => differentiableAt_ppH χ ρ fun h =>
        hsS (Finset.mem_image.mpr ⟨ρ, hρ, h.symm⟩)
    exact hH.sub hP
  -- the poles are removable for `f`
  have hr : ∀ p ∈ S, ∃ R : ℂ → ℂ, DifferentiableAt ℂ R p ∧ ∀ᶠ s in 𝓝[≠] p, f s = R s := by
    intro p hp
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨R0, hR0, hev⟩ := H_sub_ppH χ hχ ρ.2
    refine ⟨fun s => R0 s - ∑ ρ' ∈ B.erase ρ, ppH χ ρ' s, ?_, ?_⟩
    · refine hR0.differentiableAt.sub (DifferentiableAt.fun_sum fun ρ' hρ' => ?_)
      refine differentiableAt_ppH χ ρ' fun h => Finset.ne_of_mem_erase hρ' ?_
      apply Subtype.ext
      linear_combination 2 * h
    · filter_upwards [hev] with s hs
      simp only [hf]
      rw [hs, ← Finset.add_sum_erase B (fun ρ' : zeros χ => ppH χ ρ' s) hρ]
      ring
  obtain ⟨g, hgd, hgf⟩ := exists_fill f Rn S hd hr
  refine ⟨g, ?_, fun s _ hs => hgf s (hnotS s hs)⟩
  refine norm_le_of_rect (by norm_num) htn.le (fun s hs => hgd s hs) ?_
  intro s hs hb
  have hsS : s ∉ S := by
    rcases hb with hb | hb | hb | hb
    · exact hnotS s (by rw [hb]; norm_num)
    · exact hnotS s (by rw [hb]; norm_num)
    · exact hnotS' s (Or.inl hb)
    · exact hnotS' s (Or.inr hb)
  rw [hgf s hsS]
  have hD1 : 1 ≤ dinv χ n := by linarith [eight_le_dinv χ n]
  have hpp : ∀ ρ ∈ B, ‖ppH χ ρ s‖ ≤
      K ! * dinv χ n ^ K * ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ := by
    intro ρ hρ
    refine norm_ppH_le χ (hK _ ρ.2) hD1 ?_
    have hre' := abs_re_le_norm ((1 - (ρ : ℂ)) / 2 - s)
    have him' := abs_im_le_norm ((1 - (ρ : ℂ)) / 2 - s)
    rw [sub_re, pole_re χ hGRH ρ] at hre'
    rw [sub_im, pole_im] at him'
    have hd8 := eight_le_dinv χ n
    have hnn := norm_nonneg ((1 - (ρ : ℂ)) / 2 - s)
    have hgs0' := hgs0.ne'
    have hgs1' := hgs1.ne'
    rcases hb with hb | hb | hb | hb
    · rw [hb] at hre'
      norm_num at hre'
      nlinarith
    · rw [hb] at hre'
      norm_num at hre'
      nlinarith
    · have hs3 := ht3 n ρ ρ.2.2.2 (hzre ρ)
      rw [hb, show -(ρ : ℂ).im / 2 - t n = (-2 * t n - (ρ : ℂ).im) / 2 by ring, abs_div,
        abs_two] at him'
      have h1 : goodSep χ (-2 * n) / 2 ≤ ‖(1 - (ρ : ℂ)) / 2 - s‖ := by linarith
      calc (1 : ℝ) = 2 / goodSep χ (-2 * n) * (goodSep χ (-2 * n) / 2) := by
            rw [div_mul_div_comm, mul_comm (2:ℝ), div_self (mul_ne_zero hgs0' two_ne_zero)]
        _ ≤ dinv χ n * ‖(1 - (ρ : ℂ)) / 2 - s‖ :=
          mul_le_mul (two_div_le_dinv0 χ n) h1 (div_pos hgs0 two_pos).le (by linarith)
    · have hs3 := ht3 (n + 1) ρ ρ.2.2.2 (hzre ρ)
      rw [hb, show -(ρ : ℂ).im / 2 - t (n + 1) = (-2 * t (n + 1) - (ρ : ℂ).im) / 2 by ring,
        abs_div, abs_two] at him'
      have h1 : goodSep χ (-2 * ((n + 1 : ℤ) : ℝ)) / 2 ≤ ‖(1 - (ρ : ℂ)) / 2 - s‖ := by linarith
      calc (1 : ℝ) = 2 / goodSep χ (-2 * ((n + 1 : ℤ) : ℝ)) *
            (goodSep χ (-2 * ((n + 1 : ℤ) : ℝ)) / 2) := by
            rw [div_mul_div_comm, mul_comm (2:ℝ), div_self (mul_ne_zero hgs1' two_ne_zero)]
        _ ≤ dinv χ n * ‖(1 - (ρ : ℂ)) / 2 - s‖ :=
          mul_le_mul (two_div_le_dinv1 χ n) h1 (div_pos hgs1 two_pos).le (by linarith)
  calc ‖H χ s - ∑ ρ ∈ B, ppH χ ρ s‖ ≤ ‖H χ s‖ + ∑ ρ ∈ B, ‖ppH χ ρ s‖ :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ V * (1 + (n : ℝ) ^ 2)⁻¹ + ∑ ρ ∈ B,
          K ! * dinv χ n ^ K * ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ :=
        add_le_add (hV n s hs hb) (Finset.sum_le_sum hpp)
    _ = _ := by rw [← Finset.mul_sum]; rfl

/-! ### Zero counts and logarithmic weights -/

lemma card_zeros_ball_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (τ : ℝ) (F : Finset ℂ)
    (hF : ∀ u ∈ F, u ∈ Metric.closedBall ((4 : ℂ) + τ * I) (77 / 20) ∧ LFunction χ u = 0) :
    (F.card : ℝ) ≤ Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / Real.log (78 / 77) := by
  have hJ := sum_divisor_LFunction_le χ hχ τ (r := 77 / 20) (by norm_num) le_rfl
  set D0 := MeromorphicOn.divisor (LFunction χ) (Metric.closedBall ((4 : ℂ) + τ * I) (77 / 20))
    with hD0
  have hT : (⇑D0).support.Finite := D0.finiteSupport (isCompact_closedBall _ _)
  rw [finsum_eq_sum_of_support_subset (s := hT.toFinset) _ (by rw [hT.coe_toFinset])] at hJ
  have hD0nn : ∀ u, 0 ≤ D0 u :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg (analyticOnNhd_LFunction χ hχ _)
  have hne : ∀ u ∈ F, D0 u ≠ 0 := fun u hu =>
    (divisor_LFunction_ne_zero_iff χ hχ (hF u hu).1).mpr (hF u hu).2
  have hsub : F ⊆ hT.toFinset := fun u hu => by
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    exact hne u hu
  have hcard : (F.card : ℤ) ≤ ∑ u ∈ hT.toFinset, D0 u := by
    calc (F.card : ℤ) = ∑ u ∈ F, (1 : ℤ) := by simp
      _ ≤ ∑ u ∈ F, D0 u := Finset.sum_le_sum fun u hu => by
          have h1 := hne u hu
          have h2 := hD0nn u
          omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hD0nn u
  have := (Int.cast_le (R := ℝ)).mpr hcard
  push_cast at this hJ
  linarith

/-- The number of zeros in block `n` is `≤ log (10 N (|2n + 1| + 8) Z) / log (78/77)`. -/
lemma card_blk_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {t : ℤ → ℝ}
    (ht1 : ∀ n : ℤ, t n ∈ Icc ((n : ℝ) - 1 / 4) (n + 1 / 4)) (n : ℤ) :
    ((blk χ hχ t n).card : ℝ) ≤
      Real.log (10 * N * (|-2 * (n : ℝ) - 1| + 8) * Z (3 / 2)) / Real.log (78 / 77) := by
  classical
  have hcard : ((blk χ hχ t n).image fun ρ : zeros χ => (ρ : ℂ)).card = (blk χ hχ t n).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  rw [← hcard]
  refine card_zeros_ball_le χ hχ (-2 * (n : ℝ) - 1) _ fun u hu => ?_
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hu
  refine ⟨?_, ρ.2.2.2⟩
  rw [mem_blk] at hρ
  have hre := hGRH ρ ρ.2.1 ρ.2.2.1 ρ.2.2.2
  have h1 := ht1 n
  have h2 := ht1 (n + 1)
  push_cast at h2
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  set γ := (ρ : ℂ).im with hγ
  have hr : ((ρ : ℂ) - (4 + ((-2 * (n : ℝ) - 1 : ℝ) : ℂ) * I)).re = -7 / 2 := by
    simp [hre]; norm_num
  have hi : ((ρ : ℂ) - (4 + ((-2 * (n : ℝ) - 1 : ℝ) : ℂ) * I)).im = γ + 2 * n + 1 := by
    simp [hγ]; ring
  rw [hr, hi]
  have ha : 0 < γ + 2 * n + 1 + 3 / 2 := by linarith [hρ.2, h2.2]
  have hb : 0 < 3 / 2 - (γ + 2 * n + 1) := by linarith [hρ.1, h1.1]
  nlinarith [mul_pos ha hb]

lemma Kc_nonneg (χ : DirichletCharacter ℂ N) (τ : ℝ) :
    0 ≤ Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / Real.log (78 / 77) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hZ : 1 ≤ Z (3 / 2) := Z_ge_one
  have hτ := abs_nonneg τ
  have h0 : 1 ≤ 10 * (N : ℝ) * (|τ| + 8) := by nlinarith
  have h1 : 1 ≤ 10 * (N : ℝ) * (|τ| + 8) * Z (3 / 2) := by nlinarith
  exact div_nonneg (Real.log_nonneg h1) (Real.log_pos (by norm_num)).le

lemma Kc_le (χ : DirichletCharacter ℂ N) : ∃ c : ℝ, 0 < c ∧ ∀ τ γ : ℝ, |τ| ≤ |γ| + 3 →
    Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / Real.log (78 / 77) + 1 ≤
      c * Real.log (|γ| + 8) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hZ : 1 ≤ Z (3 / 2) := Z_ge_one
  have hNZ : 0 < (N : ℝ) * Z (3 / 2) := mul_pos (by linarith) (by linarith)
  set A0 := Real.log (20 * N * Z (3 / 2)) with hA0
  have h20 : 0 < 20 * (N : ℝ) * Z (3 / 2) := by nlinarith
  have hA00 : 0 ≤ A0 := Real.log_nonneg (by nlinarith)
  set l8 := Real.log 8 with hl8
  have hl80 : 0 < l8 := Real.log_pos (by norm_num)
  set lam := Real.log (78 / 77) with hlam
  have hlam0 : 0 < lam := Real.log_pos (by norm_num)
  refine ⟨(A0 / l8 + 1) / lam + 1 / l8, by positivity, fun τ γ hτ => ?_⟩
  have hγ0 := abs_nonneg γ
  have hτ0 := abs_nonneg τ
  set ℓ := Real.log (|γ| + 8) with hℓ
  have hℓ8 : l8 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
  have hγ8 : 0 < |γ| + 8 := by linarith
  have h1 : Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) ≤ A0 + ℓ := by
    rw [hA0, hℓ, ← Real.log_mul h20.ne' hγ8.ne']
    have hpos : 0 < 10 * (N : ℝ) * (|τ| + 8) * Z (3 / 2) := by
      have : 0 < 10 * (N : ℝ) * (|τ| + 8) := by nlinarith
      exact mul_pos this (by linarith)
    refine Real.log_le_log hpos ?_
    have := mul_le_mul_of_nonneg_left (show |τ| + 8 ≤ 2 * (|γ| + 8) by linarith) hNZ.le
    nlinarith
  have h2 : A0 ≤ A0 / l8 * ℓ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl80]
    exact mul_le_mul_of_nonneg_left hℓ8 hA00
  have h3 : 1 ≤ 1 / l8 * ℓ := by
    rw [one_div_mul_eq_div, le_div_iff₀ hl80]
    linarith
  have h4 : Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / lam ≤ (A0 / l8 + 1) / lam * ℓ := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlam0]
    nlinarith
  nlinarith

/-- In block `n`, `dinv_n` and the zero count are `≤ c log(|Im ρ| + 8)` for every zero `ρ`
of the block. -/
lemma blk_log_bounds (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {t : ℤ → ℝ}
    (ht1 : ∀ n : ℤ, t n ∈ Icc ((n : ℝ) - 1 / 4) (n + 1 / 4)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℤ, ∀ ρ ∈ blk χ hχ t n,
      dinv χ n ≤ c * Real.log (|(ρ : ℂ).im| + 8) ∧
        ((blk χ hχ t n).card : ℝ) ≤ c * Real.log (|(ρ : ℂ).im| + 8) := by
  obtain ⟨c0, hc0, hc⟩ := Kc_le χ
  refine ⟨16 * c0, by positivity, fun n ρ hρ => ?_⟩
  have hρ' := (mem_blk χ hχ t n ρ).mp hρ
  have h1 := ht1 n
  have h2 := ht1 (n + 1)
  push_cast at h2
  set γ := (ρ : ℂ).im with hγ
  have hlo : -2 * (n : ℝ) - 5 / 2 < γ := by linarith [hρ'.2, h2.2]
  have hhi : γ < -2 * (n : ℝ) + 1 / 2 := by linarith [hρ'.1, h1.1]
  have hclose : ∀ τ : ℝ, |τ - γ| ≤ 3 → |τ| ≤ |γ| + 3 := fun τ h => by
    have := abs_sub_abs_le_abs_sub τ γ
    linarith
  have hτ0 : |(-2 * (n : ℝ)) - γ| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hτ1 : |(-2 * ((n + 1 : ℤ) : ℝ)) - γ| ≤ 3 := by
    push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hτm : |(-2 * (n : ℝ) - 1) - γ| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hk0 := hc _ γ (hclose _ hτ0)
  have hk1 := hc _ γ (hclose _ hτ1)
  have hkm := hc _ γ (hclose _ hτm)
  have hK0 := Kc_nonneg χ (-2 * (n : ℝ))
  have h2gs : ∀ τ : ℝ, 2 / goodSep χ τ =
      4 * (Real.log (10 * N * (|τ| + 8) * Z (3 / 2)) / Real.log (78 / 77) + 1) := by
    intro τ
    rw [goodSep, div_div_eq_mul_div, div_one]
    ring
  have hcard := card_blk_le χ hχ hGRH ht1 n
  have hKm := Kc_nonneg χ (-2 * (n : ℝ) - 1)
  refine ⟨?_, ?_⟩
  · rw [dinv, h2gs, h2gs]
    nlinarith
  · nlinarith

lemma sq_Ablk_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {K : ℕ}
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) (t : ℤ → ℝ) (n : ℤ) :
    Ablk χ hχ t n ^ 2 ≤ (blk χ hχ t n).card * ∑ ρ ∈ blk χ hχ t n,
      K * ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ ^ 2 := by
  rw [Ablk]
  refine (sq_sum_le_card_mul _ _).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun ρ _ => ?_) (Nat.cast_nonneg _))
  refine (sq_sum_le_card_mul _ _).trans ?_
  rw [Finset.card_range]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK _ ρ.2)
    (Finset.sum_nonneg fun j _ => sq_nonneg _)

/-- `dinv_n^{2K} A_n² ≤ C Σ_{ρ ∈ block n} (Σ_j |zeroCoef χ ρ j|²) log(|Im ρ| + 8)^{2K+1}`. -/
lemma blk_F_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {t : ℤ → ℝ}
    (ht1 : ∀ n : ℤ, t n ∈ Icc ((n : ℝ) - 1 / 4) (n + 1 / 4)) {K : ℕ}
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, dinv χ n ^ (2 * K) * Ablk χ hχ t n ^ 2 ≤
      C * ∑ ρ ∈ blk χ hχ t n, (∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ ^ 2) *
        Real.log (|(ρ : ℂ).im| + 8) ^ (2 * K + 1) := by
  obtain ⟨c, hc0, hc⟩ := blk_log_bounds χ hχ hGRH ht1
  refine ⟨K * c ^ (2 * K + 1), by positivity, fun n => ?_⟩
  set B := blk χ hχ t n with hB
  have hd0 : 0 ≤ dinv χ n := by linarith [eight_le_dinv χ n]
  have hA := sq_Ablk_le χ hχ hK t n
  rw [← hB] at hA
  calc dinv χ n ^ (2 * K) * Ablk χ hχ t n ^ 2
      ≤ dinv χ n ^ (2 * K) * (B.card * ∑ ρ ∈ B,
          K * ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hA (pow_nonneg hd0 _)
    _ = ∑ ρ ∈ B, K * (dinv χ n ^ (2 * K) * B.card) *
          ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ρ _ => by ring
    _ ≤ ∑ ρ ∈ B, K * ((c * Real.log (|(ρ : ℂ).im| + 8)) ^ (2 * K) *
          (c * Real.log (|(ρ : ℂ).im| + 8))) *
          ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ ^ 2 := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        obtain ⟨h1, h2⟩ := hc n ρ hρ
        have e1 : dinv χ n ^ (2 * K) ≤ (c * Real.log (|(ρ : ℂ).im| + 8)) ^ (2 * K) :=
          pow_le_pow_left₀ hd0 h1 _
        have e2 := mul_le_mul e1 h2 (Nat.cast_nonneg _) (pow_nonneg (hd0.trans h1) _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun j _ => sq_nonneg _)
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ρ _ => by ring

/-- Sums over the blocks of a nonnegative summable function of the zeros. -/
lemma summable_blk_sum (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {t : ℤ → ℝ}
    (ht1 : ∀ n : ℤ, t n ∈ Icc ((n : ℝ) - 1 / 4) (n + 1 / 4)) {f : zeros χ → ℝ}
    (hf0 : ∀ ρ, 0 ≤ f ρ) (hf : Summable f) :
    Summable (fun n : ℤ => ∑ ρ ∈ blk χ hχ t n, f ρ) ∧
      ∑' n : ℤ, ∑ ρ ∈ blk χ hχ t n, f ρ ≤ ∑' ρ, f ρ := by
  classical
  have hsum : ∀ u : Finset ℤ, ∑ n ∈ u, ∑ ρ ∈ blk χ hχ t n, f ρ ≤ ∑' ρ, f ρ := by
    intro u
    rw [← Finset.sum_biUnion (fun m _ n _ hmn => blk_disjoint χ hχ ht1 hmn)]
    exact Summable.sum_le_tsum _ (fun ρ _ => hf0 ρ) hf
  have h0 : 0 ≤ fun n : ℤ => ∑ ρ ∈ blk χ hχ t n, f ρ := fun n =>
    Finset.sum_nonneg fun ρ _ => hf0 ρ
  exact ⟨summable_of_sum_le h0 hsum, Real.tsum_le_of_sum_le h0 hsum⟩

/-- The tail of a summable function of the zeros above height `T` is small for large `T`. -/
lemma tail_small (χ : DirichletCharacter ℂ N) {f : zeros χ → ℝ} (hf0 : ∀ ρ, 0 ≤ f ρ)
    (hf : Summable f) : ∀ η > 0, ∃ T₁ : ℝ, ∀ T ≥ T₁,
      ∑' ρ : zeros χ, (if T < |(ρ : ℂ).im| then f ρ else 0) ≤ η := by
  classical
  intro η hη
  obtain ⟨u, hu⟩ := (hf.hasSum.eventually (Metric.ball_mem_nhds _ hη)).exists
  refine ⟨∑ ρ ∈ u, |(ρ : ℂ).im|, fun T hT => ?_⟩
  have hfi : Summable fun ρ : zeros χ => if T < |(ρ : ℂ).im| then f ρ else 0 :=
    hf.of_nonneg_of_le (fun ρ => by split_ifs <;> simp [hf0 ρ])
      (fun ρ => by split_ifs <;> simp [hf0 ρ])
  have hfe : Summable fun ρ : zeros χ => if T < |(ρ : ℂ).im| then 0 else f ρ :=
    hf.of_nonneg_of_le (fun ρ => by split_ifs <;> simp [hf0 ρ])
      (fun ρ => by split_ifs <;> simp [hf0 ρ])
  have hsplit : ∑' ρ, f ρ = (∑' ρ : zeros χ, if T < |(ρ : ℂ).im| then f ρ else 0) +
      ∑' ρ : zeros χ, if T < |(ρ : ℂ).im| then 0 else f ρ := by
    rw [← hfi.tsum_add hfe]
    exact tsum_congr fun ρ => by split_ifs <;> simp
  have hu2 : ∑ ρ ∈ u, f ρ ≤ ∑' ρ : zeros χ, if T < |(ρ : ℂ).im| then 0 else f ρ := by
    calc ∑ ρ ∈ u, f ρ = ∑ ρ ∈ u, (if T < |(ρ : ℂ).im| then 0 else f ρ) :=
          Finset.sum_congr rfl fun ρ hρ => by
            have : |(ρ : ℂ).im| ≤ T :=
              (Finset.single_le_sum (f := fun b : zeros χ => |(b : ℂ).im|)
                (fun b _ => abs_nonneg _) hρ).trans hT
            simp [not_lt.mpr this]
      _ ≤ _ := Summable.sum_le_tsum _ (fun ρ _ => by split_ifs <;> simp [hf0 ρ]) hfe
  rw [Real.dist_eq, abs_lt] at hu
  linarith [hu.1]

lemma tsum_norm_zcB (χ : DirichletCharacter ℂ N) {K : ℕ} (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (B : Finset (zeros χ)) :
    ∑' a, ‖zcB χ K B a‖ = ∑ ρ ∈ B, ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ := by
  classical
  rw [tsum_eq_sum (s := B ×ˢ (Finset.univ : Finset (Fin K)))
    (fun a ha => by rw [zcB_eq_zero χ ha, norm_zero]), Finset.sum_product]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [← sum_fin_ite (hK _ ρ.2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [zcB, hρ, ite_true, zcAll]
  split_ifs <;> simp

lemma continuous_ppH_line (χ : DirichletCharacter ℂ N) (hGRH : GRH χ) (ρ : zeros χ) {α : ℝ}
    (hα : α ≠ 3 / 4) : Continuous fun y : ℝ => ppH χ ρ (sL α y) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hne : sL α y ≠ (1 - (ρ : ℂ)) / 2 := fun h => by
    have := congrArg Complex.re h
    rw [pole_re χ hGRH ρ] at this
    simp only [sL, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im] at this
    exact hα (by linarith)
  exact (differentiableAt_ppH χ ρ hne).continuousAt.comp (continuous_sL α).continuousAt


/-! ### The Mellin-side tail estimate -/

set_option maxHeartbeats 8000000 in
/-- **Mellin-side tail estimate.** Under `ZeroL2Log` (and GRH, multiplicities `≤ K`, `χ`
primitive), for every `ε > 0` there is `T₀` such that for `T ≥ T₀`, eventually as `α ↓ 3/4`,
`(α - 3/4)^{2K-1} ∫ |H - Σ_{|Im ρ| ≤ T} ppH χ ρ|² ≤ ε` on the line `Re s = 1 - α`. -/
theorem mellin_tail_small (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (hL2 : ZeroL2Log χ K) :
    ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ),
      (α - 3 / 4) ^ (2 * K - 1) * ∫ y : ℝ, ‖H χ (sL α y) -
        ∑ ρ ∈ (finite_zerosLE χ hχ T).toFinset, ppH χ ρ (sL α y)‖ ^ 2 ≤ ε := by
  classical
  intro ε hε
  have : Countable (zeros χ) := (countable_zeros χ hχ).to_subtype
  obtain ⟨t, ht1, ht2, ht3⟩ := exists_block_heights χ hχ
  obtain ⟨V, hV0, hrem⟩ := block_rem χ hprim hχ hGRH hK t ht1 ht2 ht3
  choose g hg1 hg2 using hrem
  set I : ℤ → Set ℝ := fun n => Ioc (t n) (t (n + 1)) with hI
  have hImeas : ∀ n, MeasurableSet (I n) := fun n => measurableSet_Ioc
  have hIdisj : Pairwise (Function.onFun Disjoint I) := disjoint_Ioc_block ht1
  have hIunion : (⋃ n, I n) = univ :=
    eq_univ_of_forall fun y => mem_iUnion.mpr (exists_Ioc_block ht1 y)
  have hIlen : ∀ n, t (n + 1) - t n ≤ 3 / 2 := fun n => by
    have h1 := ht1 n
    have h2 := ht1 (n + 1)
    push_cast at h2
    linarith [h1.1, h2.2]
  have htn : ∀ n, t n < t (n + 1) := fun n => strictMono_of_heights ht1 (lt_add_one n)
  -- the weights of `ZeroL2Log`
  set W : zeros χ → ℝ := fun ρ => (∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ ^ 2) *
    Real.log (|(ρ : ℂ).im| + 8) ^ (2 * K + 1) with hW
  have hW0 : ∀ ρ, 0 ≤ W ρ := fun ρ => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (pow_nonneg (Real.log_nonneg (by linarith [abs_nonneg ((ρ : ℂ).im)])) _)
  have hWs : Summable W := hL2
  obtain ⟨CF, hCF0, hCF⟩ := blk_F_le χ hχ hGRH ht1 hK
  set F : ℤ → ℝ := fun n => dinv χ n ^ (2 * K) * Ablk χ hχ t n ^ 2 with hF
  have hF0 : ∀ n, 0 ≤ F n := fun n =>
    mul_nonneg (pow_nonneg (by linarith [eight_le_dinv χ n]) _) (sq_nonneg _)
  have hFs : Summable F :=
    ((summable_blk_sum χ hχ ht1 hW0 hWs).1.mul_left CF).of_nonneg_of_le hF0 hCF
  have hAF : ∀ n, Ablk χ hχ t n ^ 2 ≤ F n := fun n => by
    have h1 : 1 ≤ dinv χ n ^ (2 * K) := one_le_pow₀ (by linarith [eight_le_dinv χ n])
    calc Ablk χ hχ t n ^ 2 = 1 * Ablk χ hχ t n ^ 2 := (one_mul _).symm
      _ ≤ F n := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  set CK : ℝ := topConst K + ((2 * K) ! : ℝ) with hCK
  have hCK0 : 0 ≤ CK := by rw [hCK, topConst]; positivity
  have hP0 : 0 ≤ 2 * Real.pi * 3 * CK * CF :=
    mul_nonneg (mul_nonneg (by positivity) hCK0) hCF0
  set η : ℝ := ε / (2 * (2 * Real.pi * 3 * CK * CF + 1)) with hη
  have hη0 : 0 < η := div_pos hε (by linarith)
  have hηe : η * (2 * Real.pi * 3 * CK * CF + 1) = ε / 2 := by
    rw [hη]
    field_simp
  obtain ⟨T₁, hT₁⟩ := tail_small χ hW0 hWs η hη0
  refine ⟨T₁ + 3, fun T hT => ?_⟩
  set BT := (finite_zerosLE χ hχ T).toFinset with hBT
  have hBTmem : ∀ ρ : zeros χ, ρ ∈ BT ↔ |(ρ : ℂ).im| ≤ T := fun ρ => by
    rw [hBT, Set.Finite.mem_toFinset]
    rfl
  -- far from their own block, the principal parts decay
  choose nb hnb using exists_blk χ hχ hGRH ht1 ht3
  set δ : zeros χ → ℝ := fun ρ => min (goodSep χ (-2 * (nb ρ : ℝ)))
    (goodSep χ (-2 * ((nb ρ + 1 : ℤ) : ℝ))) / 2 with hδ
  have hδ0 : ∀ ρ, 0 < δ ρ := fun ρ =>
    div_pos (lt_min (goodSep_pos χ _) (goodSep_pos χ _)) two_pos
  set Dρ : zeros χ → ℝ := fun ρ => 1 / δ ρ + 1 with hDρ
  set Cρ : zeros χ → ℝ := fun ρ => 2 * ((K ! : ℝ) * Dρ ρ ^ K *
    ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) ^ 2 with hCρ
  have hCρ0 : ∀ ρ, 0 ≤ Cρ ρ := fun ρ => by simp only [hCρ]; positivity
  have hfar : ∀ ρ : zeros χ, ∀ α y : ℝ, y ∉ I (nb ρ) →
      ‖ppH χ ρ (sL α y)‖ ^ 2 ≤ Cρ ρ * (1 + (y - (-(ρ : ℂ).im / 2)) ^ 2)⁻¹ := by
    intro ρ α y hy
    have hmem := (mem_blk χ hχ t (nb ρ) ρ).mp (hnb ρ)
    have hre := hGRH ρ ρ.2.1 ρ.2.2.1 ρ.2.2.2
    have hs0 := ht3 (nb ρ) ρ ρ.2.2.2 hre
    have hs1 := ht3 (nb ρ + 1) ρ ρ.2.2.2 hre
    have e0 : |-2 * t (nb ρ) - (ρ : ℂ).im| = 2 * (-(ρ : ℂ).im / 2 - t (nb ρ)) := by
      rw [show -2 * t (nb ρ) - (ρ : ℂ).im = 2 * (-(ρ : ℂ).im / 2 - t (nb ρ)) by ring]
      exact abs_of_pos (by linarith [hmem.1])
    have e1 : |-2 * t (nb ρ + 1) - (ρ : ℂ).im| = 2 * (t (nb ρ + 1) - -(ρ : ℂ).im / 2) := by
      rw [show -2 * t (nb ρ + 1) - (ρ : ℂ).im = -(2 * (t (nb ρ + 1) - -(ρ : ℂ).im / 2)) by ring,
        abs_neg]
      exact abs_of_pos (by linarith [hmem.2])
    rw [e0] at hs0
    rw [e1] at hs1
    have hm0 := min_le_left (goodSep χ (-2 * (nb ρ : ℝ))) (goodSep χ (-2 * ((nb ρ + 1 : ℤ) : ℝ)))
    have hm1 := min_le_right (goodSep χ (-2 * (nb ρ : ℝ))) (goodSep χ (-2 * ((nb ρ + 1 : ℤ) : ℝ)))
    have hdist : δ ρ ≤ |-(ρ : ℂ).im / 2 - y| := by
      simp only [hI, mem_Ioc, not_and_or, not_lt, not_le] at hy
      simp only [hδ]
      rcases hy with hy | hy
      · rw [abs_of_pos (by linarith [hmem.1])]
        linarith
      · rw [abs_of_neg (by linarith [hmem.2])]
        linarith
    have hD1 : 1 ≤ Dρ ρ := by
      simp only [hDρ]
      have := (one_div_pos.mpr (hδ0 ρ)).le
      linarith
    have him : ((1 - (ρ : ℂ)) / 2 - sL α y).im = -(ρ : ℂ).im / 2 - y := by
      rw [sub_im, pole_im]
      simp [sL]
    have hnorm : δ ρ ≤ ‖(1 - (ρ : ℂ)) / 2 - sL α y‖ := by
      have := abs_im_le_norm ((1 - (ρ : ℂ)) / 2 - sL α y)
      rw [him] at this
      linarith
    have hDs : 1 ≤ Dρ ρ * ‖(1 - (ρ : ℂ)) / 2 - sL α y‖ := by
      have hδne := (hδ0 ρ).ne'
      have h1 : (1 : ℝ) = 1 / δ ρ * δ ρ := by field_simp
      have h2 : 1 / δ ρ * δ ρ ≤ Dρ ρ * ‖(1 - (ρ : ℂ)) / 2 - sL α y‖ :=
        mul_le_mul (by simp only [hDρ]; linarith) hnorm (hδ0 ρ).le (by linarith)
      linarith
    have hsq := sq_norm_ppH_le χ (hK _ ρ.2) hD1 hDs
    rw [him, show (-(ρ : ℂ).im / 2 - y) ^ 2 = (y - -(ρ : ℂ).im / 2) ^ 2 by ring] at hsq
    have hq : 0 < 1 + (y - -(ρ : ℂ).im / 2) ^ 2 := by positivity
    rw [le_mul_inv_iff₀ hq]
    exact hsq
  set G : ℝ → ℝ := fun y => (BT.card : ℝ) *
    ∑ ρ ∈ BT, Cρ ρ * (1 + (y - (-(ρ : ℂ).im / 2)) ^ 2)⁻¹ with hG
  have hGi : Integrable G := by
    refine Integrable.const_mul ?_ _
    exact integrable_finsetSum _ fun ρ _ =>
      (integrable_inv_one_add_sq.comp_sub_right _).const_mul _
  have hP2 : ∀ n : ℤ, ∀ y ∈ I n, ∀ α : ℝ,
      ‖∑ ρ ∈ BT \ blk χ hχ t n, ppH χ ρ (sL α y)‖ ^ 2 ≤ G y := by
    intro n y hy α
    have h1 : ‖∑ ρ ∈ BT \ blk χ hχ t n, ppH χ ρ (sL α y)‖ ≤
        ∑ ρ ∈ BT \ blk χ hχ t n, ‖ppH χ ρ (sL α y)‖ := norm_sum_le _ _
    have h2 := sq_sum_le_card_mul (BT \ blk χ hχ t n) fun ρ => ‖ppH χ ρ (sL α y)‖
    have hcard : ((BT \ blk χ hχ t n).card : ℝ) ≤ BT.card := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have h3 : ∑ ρ ∈ BT \ blk χ hχ t n, ‖ppH χ ρ (sL α y)‖ ^ 2 ≤
        ∑ ρ ∈ BT, Cρ ρ * (1 + (y - (-(ρ : ℂ).im / 2)) ^ 2)⁻¹ := by
      refine (Finset.sum_le_sum fun ρ hρ => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun ρ _ _ => ?_)
      · have hρn : ρ ∉ blk χ hχ t n := (Finset.mem_sdiff.mp hρ).2
        refine hfar ρ α y fun hy' => hρn ?_
        have hnb' : nb ρ = n := by
          by_contra hne
          exact Set.disjoint_left.mp (hIdisj hne) hy' hy
        rw [← hnb']
        exact hnb ρ
      · exact mul_nonneg (hCρ0 ρ) (by positivity)
    calc ‖∑ ρ ∈ BT \ blk χ hχ t n, ppH χ ρ (sL α y)‖ ^ 2
        ≤ (∑ ρ ∈ BT \ blk χ hχ t n, ‖ppH χ ρ (sL α y)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ ((BT \ blk χ hχ t n).card : ℝ) * ∑ ρ ∈ BT \ blk χ hχ t n, ‖ppH χ ρ (sL α y)‖ ^ 2 := h2
      _ ≤ G y := mul_le_mul hcard h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  -- the blocks that reach above height `T`
  set L : ℤ → ℝ := fun n => if blk χ hχ t n ⊆ BT then 0 else F n with hL
  have hL0 : ∀ n, 0 ≤ L n := fun n => by
    simp only [hL]
    split_ifs
    exacts [le_rfl, hF0 n]
  have hLs : Summable L := hFs.of_nonneg_of_le hL0 fun n => by
    simp only [hL]
    split_ifs
    exacts [hF0 n, le_rfl]
  have hLtail : ∑' n, L n ≤ CF * η := by
    set W' : zeros χ → ℝ := fun ρ => if T - 3 < |(ρ : ℂ).im| then W ρ else 0 with hW'
    have hW'0 : ∀ ρ, 0 ≤ W' ρ := fun ρ => by
      simp only [hW']
      split_ifs
      exacts [hW0 ρ, le_rfl]
    have hW's : Summable W' := hWs.of_nonneg_of_le hW'0 fun ρ => by
      simp only [hW']
      split_ifs
      exacts [le_rfl, hW0 ρ]
    obtain ⟨hs1, hs2⟩ := summable_blk_sum χ hχ ht1 hW'0 hW's
    have hLle : ∀ n, L n ≤ CF * ∑ ρ ∈ blk χ hχ t n, W' ρ := by
      intro n
      simp only [hL]
      split_ifs with hsub
      · exact mul_nonneg hCF0 (Finset.sum_nonneg fun ρ _ => hW'0 ρ)
      · obtain ⟨ρ', hρ'b, hρ'T⟩ := Finset.not_subset.mp hsub
        rw [hBTmem, not_le] at hρ'T
        refine (hCF n).trans (mul_le_mul_of_nonneg_left
          (le_of_eq (Finset.sum_congr rfl fun ρ hρ => ?_)) hCF0)
        have h1 := (mem_blk χ hχ t n ρ).mp hρ
        have h2 := (mem_blk χ hχ t n ρ').mp hρ'b
        have h3 := hIlen n
        have hfar' : T - 3 < |(ρ : ℂ).im| := by
          have h4 := abs_sub_abs_le_abs_sub (ρ' : ℂ).im (ρ : ℂ).im
          have h5 : |(ρ' : ℂ).im - (ρ : ℂ).im| < 3 :=
            abs_lt.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
          linarith
        simp only [hW', hfar', ite_true]
        rfl
    calc ∑' n, L n ≤ ∑' n, CF * ∑ ρ ∈ blk χ hχ t n, W' ρ :=
          hLs.tsum_le_tsum hLle (hs1.mul_left CF)
      _ = CF * ∑' n, ∑ ρ ∈ blk χ hχ t n, W' ρ := tsum_mul_left
      _ ≤ CF * η := mul_le_mul_of_nonneg_left (hs2.trans (hT₁ (T - 3) (by linarith))) hCF0
  -- the constant part
  set S0 := ∑' n : ℤ, (1 + (n : ℝ) ^ 2)⁻¹ with hS0
  set SF := ∑' n : ℤ, F n with hSF
  set X : ℝ := 9 * V ^ 2 * S0 + 9 * (K ! : ℝ) ^ 2 * SF + 3 * ∫ y, G y with hX
  have hev : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), α ∈ Ioo (3 / 4 : ℝ) (7 / 8) :=
    Ioo_mem_nhdsGT (by norm_num)
  have hlim : Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1) * X) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have h1 : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝[>] (3 / 4)) (𝓝 0) :=
      tendsto_sub_threeQuarters.mono_right nhdsWithin_le_nhds
    have h2 := (h1.pow (2 * K - 1)).mul_const X
    rwa [zero_pow (by omega), zero_mul] at h2
  filter_upwards [hev, hlim.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε / 2))]
    with α hα hαX
  have hh0 : 0 < α - 3 / 4 := by linarith [hα.1]
  have hα1 : α ∈ Ioo (3 / 4 : ℝ) 1 := ⟨hα.1, by linarith [hα.2]⟩
  have he0 : 0 < (α - 3 / 4) ^ (2 * K - 1) := pow_pos hh0 _
  have hsLre : ∀ y, (sL α y).re = 1 - α := fun y => by simp [sL]
  have hsLim : ∀ y, (sL α y).im = y := fun y => by simp [sL]
  have hmemI : ∀ n, ∀ y ∈ I n, sL α y ∈ Icc (1 / 8 : ℝ) (3 / 8) ×ℂ Icc (t n) (t (n + 1)) :=
    fun n y hy => mem_reProdIm.mpr ⟨by rw [hsLre]; constructor <;> linarith [hα.1, hα.2],
      by rw [hsLim]; exact ⟨hy.1.le, hy.2⟩⟩
  have hreI : ∀ y, (sL α y).re ≠ 1 / 4 := fun y h => by
    rw [hsLre] at h
    linarith [hα.1]
  set Q : ℝ → ℂ := fun y => H χ (sL α y) - ∑ ρ ∈ BT, ppH χ ρ (sL α y) with hQ
  -- integrability of `|Q|²`
  have hc0 : 0 < 1 - α := by linarith [hα.2]
  have hc1 : 1 - α < 1 / 4 := by linarith [hα.1]
  obtain ⟨hHi, hH2m⟩ := H_line_mem χ hχ hGRH hc0 hc1
  have hHi' : Integrable fun y : ℝ => H χ (sL α y) := hHi
  have hH2m' : MemLp (fun y : ℝ => H χ (sL α y)) 2 := hH2m
  have hH2 : Integrable fun y : ℝ => ‖H χ (sL α y)‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hH2m'.aestronglyMeasurable).mp hH2m'
  have hScont : ∀ B : Finset (zeros χ), Continuous fun y : ℝ => ∑ ρ ∈ B, ppH χ ρ (sL α y) :=
    fun B => continuous_finsetSum _ fun ρ _ => continuous_ppH_line χ hGRH ρ hα.1.ne'
  have hQ2 : Integrable fun y => ‖Q y‖ ^ 2 := by
    have hS2 := (block_plancherel χ hGRH hK BT hα1).2
    have hbd : Integrable fun y : ℝ =>
        2 * ‖H χ (sL α y)‖ ^ 2 + 2 * ‖∑ ρ ∈ BT, ppH χ ρ (sL α y)‖ ^ 2 :=
      (hH2.const_mul 2).add (hS2.const_mul 2)
    refine hbd.mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (continuous_pow 2).comp_aestronglyMeasurable
        (hHi'.aestronglyMeasurable.sub (hScont BT).aestronglyMeasurable).norm
    · show ‖‖H χ (sL α y) - ∑ ρ ∈ BT, ppH χ ρ (sL α y)‖ ^ 2‖ ≤
        2 * ‖H χ (sL α y)‖ ^ 2 + 2 * ‖∑ ρ ∈ BT, ppH χ ρ (sL α y)‖ ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := norm_sub_le (H χ (sL α y)) (∑ ρ ∈ BT, ppH χ ρ (sL α y))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖H χ (sL α y)‖ - ‖∑ ρ ∈ BT, ppH χ ρ (sL α y)‖)]
  -- the decomposition on a block
  have hsplitQ : ∀ n : ℤ, ∀ y ∈ I n, Q y = g n (sL α y) +
      ∑ ρ ∈ blk χ hχ t n \ BT, ppH χ ρ (sL α y) -
        ∑ ρ ∈ BT \ blk χ hχ t n, ppH χ ρ (sL α y) := by
    intro n y hy
    rw [hg2 n _ (hmemI n y hy) (hreI y)]
    have e1 : ∑ ρ ∈ blk χ hχ t n ∩ BT, ppH χ ρ (sL α y) +
        ∑ ρ ∈ blk χ hχ t n \ BT, ppH χ ρ (sL α y) = ∑ ρ ∈ blk χ hχ t n, ppH χ ρ (sL α y) :=
      Finset.sum_inter_add_sum_sdiff _ _ _
    have e2 : ∑ ρ ∈ BT ∩ blk χ hχ t n, ppH χ ρ (sL α y) +
        ∑ ρ ∈ BT \ blk χ hχ t n, ppH χ ρ (sL α y) = ∑ ρ ∈ BT, ppH χ ρ (sL α y) :=
      Finset.sum_inter_add_sum_sdiff _ _ _
    rw [Finset.inter_comm] at e2
    simp only [hQ]
    rw [← e1, ← e2]
    ring
  set Mq : ℤ → ℝ := fun n => 2 * V ^ 2 * (1 + (n : ℝ) ^ 2)⁻¹ + 2 * (K ! : ℝ) ^ 2 * F n with hMq
  have hMq0 : ∀ n, 0 ≤ Mq n := fun n => by
    simp only [hMq]
    have := hF0 n
    positivity
  have hMbq : ∀ n : ℤ, (V * (1 + (n : ℝ) ^ 2)⁻¹ + K ! * dinv χ n ^ K * Ablk χ hχ t n) ^ 2 ≤
      Mq n := by
    intro n
    have hq0 : 0 ≤ (1 + (n : ℝ) ^ 2)⁻¹ := by positivity
    have hq1 : (1 + (n : ℝ) ^ 2)⁻¹ ≤ 1 := by
      have := inv_anti₀ one_pos (show (1:ℝ) ≤ 1 + (n : ℝ) ^ 2 by nlinarith [sq_nonneg (n : ℝ)])
      rwa [inv_one] at this
    have hsq : ((K ! : ℝ) * dinv χ n ^ K * Ablk χ hχ t n) ^ 2 = (K ! : ℝ) ^ 2 * F n := by
      simp only [hF]
      ring
    have h1 : (V * (1 + (n : ℝ) ^ 2)⁻¹) ^ 2 ≤ V ^ 2 * (1 + (n : ℝ) ^ 2)⁻¹ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg V)
    simp only [hMq]
    nlinarith [sq_nonneg (V * (1 + (n : ℝ) ^ 2)⁻¹ - (K ! : ℝ) * dinv χ n ^ K * Ablk χ hχ t n)]
  have hpt : ∀ n : ℤ, ∀ y ∈ I n, ‖Q y‖ ^ 2 ≤ 3 * Mq n +
      3 * ‖∑ ρ ∈ blk χ hχ t n \ BT, ppH χ ρ (sL α y)‖ ^ 2 + 3 * G y := by
    intro n y hy
    rw [hsplitQ n y hy]
    have ha := hg1 n _ (hmemI n y hy)
    have hc := hP2 n y hy α
    set a := g n (sL α y)
    set b := ∑ ρ ∈ blk χ hχ t n \ BT, ppH χ ρ (sL α y)
    set c := ∑ ρ ∈ BT \ blk χ hχ t n, ppH χ ρ (sL α y)
    have h1 : ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
      (norm_sub_le _ _).trans (by linarith [norm_add_le a b])
    have h2 : ‖a + b - c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖a‖ - ‖c‖)]
    have h3 : ‖a‖ ^ 2 ≤ Mq n := (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans (hMbq n)
    linarith
  -- integration over a block
  set P1 : ℤ → ℝ → ℝ := fun n y => ‖∑ ρ ∈ blk χ hχ t n \ BT, ppH χ ρ (sL α y)‖ ^ 2 with hP1
  set Dn : ℤ → ℝ := fun n => ∫ y, P1 n y with hDn
  have hP1i : ∀ n, Integrable (P1 n) := fun n =>
    (block_plancherel χ hGRH hK (blk χ hχ t n \ BT) hα1).2
  have hDn0 : ∀ n, 0 ≤ Dn n := fun n => integral_nonneg fun y => sq_nonneg _
  have hblock : ∀ n, ∫ y in I n, ‖Q y‖ ^ 2 ≤ 9 / 2 * Mq n + 3 * Dn n + 3 * ∫ y in I n, G y := by
    intro n
    have hc1 : IntegrableOn (fun _ : ℝ => 3 * Mq n) (I n) :=
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => 3 * Mq n) volume
        (t n) (t (n + 1))).1
    have hc2 : IntegrableOn (fun y => 3 * P1 n y) (I n) := ((hP1i n).const_mul 3).integrableOn
    have hc3 : IntegrableOn (fun y => 3 * G y) (I n) := (hGi.const_mul 3).integrableOn
    have hle := setIntegral_mono_on (f := fun y => ‖Q y‖ ^ 2)
      (g := fun y => 3 * Mq n + 3 * P1 n y + 3 * G y) hQ2.integrableOn
      (by exact (hc1.add hc2).add hc3) (hImeas n) (hpt n)
    rw [integral_add (f := fun y => 3 * Mq n + 3 * P1 n y) (g := fun y => 3 * G y)
        (μ := volume.restrict (I n)) (by exact hc1.add hc2) (by exact hc3),
      integral_add (f := fun _ => 3 * Mq n) (g := fun y => 3 * P1 n y)
        (μ := volume.restrict (I n)) (by exact hc1) (by exact hc2)] at hle
    have i1 : ∫ _ in I n, 3 * Mq n = (t (n + 1) - t n) * (3 * Mq n) := by
      simp only [hI]
      rw [← intervalIntegral.integral_of_le (htn n).le, intervalIntegral.integral_const,
        smul_eq_mul]
    have i2 : ∫ y in I n, 3 * P1 n y = 3 * ∫ y in I n, P1 n y := integral_const_mul _ _
    have i3 : ∫ y in I n, 3 * G y = 3 * ∫ y in I n, G y := integral_const_mul _ _
    rw [i1, i2, i3] at hle
    have hP1le : ∫ y in I n, P1 n y ≤ Dn n :=
      setIntegral_le_integral (hP1i n) (Eventually.of_forall fun y => sq_nonneg _)
    have hlen := hIlen n
    have hM := hMq0 n
    nlinarith
  have hIQ : HasSum (fun n => ∫ y in I n, ‖Q y‖ ^ 2) (∫ y, ‖Q y‖ ^ 2) := by
    have := hasSum_integral_iUnion hImeas hIdisj hQ2.integrableOn
    rwa [hIunion, Measure.restrict_univ] at this
  have hIG : HasSum (fun n => ∫ y in I n, G y) (∫ y, G y) := by
    have := hasSum_integral_iUnion hImeas hIdisj hGi.integrableOn
    rwa [hIunion, Measure.restrict_univ] at this
  -- the zero terms above height `T`
  have hDbound : ∀ n, (α - 3 / 4) ^ (2 * K - 1) * Dn n ≤ 2 * Real.pi * CK * L n := by
    intro n
    obtain ⟨hpl, -⟩ := block_plancherel χ hGRH hK (blk χ hχ t n \ BT) hα1
    have hnt := normTail_PsumL_le (c := zcB χ K (blk χ hχ t n \ BT)) hK1
      (summable_zcB χ K _) (zs_re χ hGRH K) (zn_lt χ K) hα1.1 (by linarith [hα1.2]) le_rfl
    rw [normTail_one, hpl, tsum_norm_zcB χ hK] at hnt
    have hsub : (∑ ρ ∈ blk χ hχ t n \ BT, ∑ j ∈ Finset.range (mult χ ρ),
        ‖zeroCoef χ ρ j‖) ^ 2 ≤ L n := by
      simp only [hL]
      split_ifs with hs
      · rw [Finset.sdiff_eq_empty_iff_subset.mpr hs]
        simp
      · refine le_trans ?_ (hAF n)
        have h0 : 0 ≤ ∑ ρ ∈ blk χ hχ t n \ BT, ∑ j ∈ Finset.range (mult χ ρ),
            ‖zeroCoef χ ρ j‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
        refine pow_le_pow_left₀ h0 ?_ 2
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hpi := Real.pi_pos
    have e : (α - 3 / 4) ^ (2 * K - 1) * Dn n = 2 * Real.pi *
        ((α - 3 / 4) ^ (2 * K - 1) * (1 / (2 * Real.pi) * Dn n)) := by
      field_simp
    rw [e]
    calc 2 * Real.pi * ((α - 3 / 4) ^ (2 * K - 1) * (1 / (2 * Real.pi) * Dn n))
        ≤ 2 * Real.pi * (CK * (∑ ρ ∈ blk χ hχ t n \ BT, ∑ j ∈ Finset.range (mult χ ρ),
            ‖zeroCoef χ ρ j‖) ^ 2) := mul_le_mul_of_nonneg_left hnt (by positivity)
      _ ≤ 2 * Real.pi * (CK * L n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub hCK0) (by positivity)
      _ = 2 * Real.pi * CK * L n := by ring
  have hDs : Summable Dn := by
    refine (hLs.mul_left (2 * Real.pi * CK / (α - 3 / 4) ^ (2 * K - 1))).of_nonneg_of_le hDn0
      fun n => ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ he0]
    linarith [hDbound n]
  have hMqs : Summable Mq :=
    (summable_inv_one_add_sq_int.mul_left (2 * V ^ 2)).add (hFs.mul_left (2 * (K ! : ℝ) ^ 2))
  have s1 : Summable fun n => 9 / 2 * Mq n := hMqs.mul_left _
  have s2 : Summable fun n => 3 * Dn n := hDs.mul_left _
  have s3 : Summable fun n => 3 * ∫ y in I n, G y := hIG.summable.mul_left _
  have s12 : Summable fun n => 9 / 2 * Mq n + 3 * Dn n := s1.add s2
  have hQle : ∫ y, ‖Q y‖ ^ 2 ≤ 9 / 2 * ∑' n, Mq n + 3 * ∑' n, Dn n + 3 * ∫ y, G y := by
    rw [← hIQ.tsum_eq]
    calc ∑' n, ∫ y in I n, ‖Q y‖ ^ 2 ≤ ∑' n, (9 / 2 * Mq n + 3 * Dn n + 3 * ∫ y in I n, G y) :=
          hIQ.summable.tsum_le_tsum hblock (s12.add s3)
      _ = _ := by
          rw [s12.tsum_add s3, s1.tsum_add s2, tsum_mul_left, tsum_mul_left, tsum_mul_left,
            hIG.tsum_eq]
  have hMqsum : ∑' n, Mq n = 2 * V ^ 2 * S0 + 2 * (K ! : ℝ) ^ 2 * SF := by
    have u1 : Summable fun n : ℤ => 2 * V ^ 2 * (1 + (n : ℝ) ^ 2)⁻¹ :=
      summable_inv_one_add_sq_int.mul_left _
    have u2 : Summable fun n : ℤ => 2 * (K ! : ℝ) ^ 2 * F n := hFs.mul_left _
    show ∑' n : ℤ, (2 * V ^ 2 * (1 + (n : ℝ) ^ 2)⁻¹ + 2 * (K ! : ℝ) ^ 2 * F n) = _
    rw [u1.tsum_add u2, tsum_mul_left, tsum_mul_left]
  have hDL : ∑' n, (α - 3 / 4) ^ (2 * K - 1) * Dn n ≤ 2 * Real.pi * CK * (CF * η) := by
    calc ∑' n, (α - 3 / 4) ^ (2 * K - 1) * Dn n ≤ ∑' n, 2 * Real.pi * CK * L n :=
          (hDs.mul_left _).tsum_le_tsum hDbound (hLs.mul_left _)
      _ = 2 * Real.pi * CK * ∑' n, L n := tsum_mul_left
      _ ≤ _ := mul_le_mul_of_nonneg_left hLtail (mul_nonneg (by positivity) hCK0)
  calc (α - 3 / 4) ^ (2 * K - 1) * ∫ y : ℝ, ‖H χ (sL α y) - ∑ ρ ∈ BT, ppH χ ρ (sL α y)‖ ^ 2
      ≤ (α - 3 / 4) ^ (2 * K - 1) * (9 / 2 * ∑' n, Mq n + 3 * ∑' n, Dn n + 3 * ∫ y, G y) :=
        mul_le_mul_of_nonneg_left hQle he0.le
    _ = (α - 3 / 4) ^ (2 * K - 1) * X + 3 * ∑' n, (α - 3 / 4) ^ (2 * K - 1) * Dn n := by
        rw [tsum_mul_left, hMqsum, hX]
        ring
    _ ≤ ε / 2 + 3 * (2 * Real.pi * CK * (CF * η)) :=
        add_le_add hαX.le (mul_le_mul_of_nonneg_left hDL (by norm_num))
    _ ≤ ε := by nlinarith [hηe, hη0]

/-! ### `ZeroL2Log` implies `ZeroTailSmallOn χ K {1}` -/

/-- **`ZeroL2Log` gives the Mellin-side tail condition.** Under GRH, primitive `χ ≠ 1`,
multiplicities `≤ K` and `ZeroL2Log χ K`: `ZeroTailSmallOn χ K {1}`. -/
theorem zeroTailSmallOne_of_L2Log (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (hL2 : ZeroL2Log χ K) : ZeroTailSmallOn χ K {1} := by
  classical
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := mellin_tail_small χ hprim hχ hGRH hK1 hK hL2 ε hε
  refine ⟨T₀, fun T hT => ?_⟩
  filter_upwards [hT₀ T hT, Ioo_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 1)] with α hα hα1 X hX
  rw [mem_singleton_iff] at hX
  subst hX
  set BT := (finite_zerosLE χ hχ T).toFinset with hBT
  have hcoef : zcT χ K T = zcB χ K BT := by
    funext a
    simp only [zcT, zcB, hBT, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rw [normTail_congr le_rfl (f := fun x => fM χ x - zeroSumT χ T x)
    (g := fun x => fM χ x - PsumL (zcB χ K BT) (zs χ K) (zn χ K) x) fun x hx => by
      rw [zeroSumT_eq_PsumL χ hχ hGRH hK T hx, hcoef], normTail_one]
  have htl := tail_le_mellin χ hχ hGRH hK BT hα1
  have hpe : 0 ≤ (α - 3 / 4) ^ (2 * K - 1) := pow_nonneg (by linarith [hα1.1]) _
  have hpi := Real.pi_pos
  have hpi1 : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Real.two_le_pi]
  calc (α - 3 / 4) ^ (2 * K - 1) * ∫ x in Ioi (1:ℝ),
        ‖fM χ x - PsumL (zcB χ K BT) (zs χ K) (zn χ K) x‖ ^ 2 * x ^ (1 - 2 * α)
      ≤ (α - 3 / 4) ^ (2 * K - 1) * ((1 / (2 * Real.pi)) *
          ∫ y : ℝ, ‖H χ (sL α y) - ∑ ρ ∈ BT, ppH χ ρ (sL α y)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left htl hpe
    _ = (1 / (2 * Real.pi)) * ((α - 3 / 4) ^ (2 * K - 1) *
          ∫ y : ℝ, ‖H χ (sL α y) - ∑ ρ ∈ BT, ppH χ ρ (sL α y)‖ ^ 2) := by ring
    _ ≤ (1 / (2 * Real.pi)) * ε := mul_le_mul_of_nonneg_left hα (by positivity)
    _ ≤ ε := by nlinarith

/-! ### From the `X = 1` tail to `‖M_χ‖²_α` -/

lemma integral_Ioc_fM_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {α : ℝ}
    (hα : α ∈ Ioo (3 / 4 : ℝ) (7 / 8)) :
    0 ≤ ∫ x in Ioc (0:ℝ) 1, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) ∧
    ∫ x in Ioc (0:ℝ) 1, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) ≤
      4 * (Z 1 * 1 + ‖1 / DirichletCharacter.LFunction χ 1‖ + ‖Cχ χ‖) ^ 2 := by
  set C0 := Z 1 * 1 + ‖1 / DirichletCharacter.LFunction χ 1‖ + ‖Cχ χ‖ with hC0
  have hα1 : α ∈ Ioo (3 / 4 : ℝ) 1 := ⟨hα.1, by linarith [hα.2]⟩
  have hfi := integrableOn_fM_of_GRH χ hχ hGRH hα1
  have hr0 : IntegrableOn (fun x : ℝ => x ^ (-(3 / 4) : ℝ)) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4))).1
  have hrp : IntegrableOn (fun x : ℝ => C0 ^ 2 * x ^ (-(3 / 4) : ℝ)) (Ioc 0 1) :=
    Integrable.const_mul hr0 _
  refine ⟨setIntegral_nonneg measurableSet_Ioc fun x hx =>
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx.1.le _), ?_⟩
  have hle := setIntegral_mono_on (hfi.mono_set Ioc_subset_Ioi_self) hrp measurableSet_Ioc
    (fun x hx => by
      have hb := norm_fM_le_on_Ioc χ hx
      have hx0 : 0 < x := hx.1
      have hw : x ^ (1 - 2 * α) ≤ x ^ (-(3 / 4) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hx0 hx.2 (by linarith [hα.2])
      have hf2 : ‖fM χ x‖ ^ 2 ≤ C0 ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (by rw [hC0]; exact hb) 2
      exact mul_le_mul hf2 hw (Real.rpow_nonneg hx0.le _) (sq_nonneg _))
  have hval : ∫ x in Ioc (0:ℝ) 1, C0 ^ 2 * x ^ (-(3 / 4) : ℝ) = 4 * C0 ^ 2 := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4)))]
    norm_num
    ring
  linarith

/-- **From the `X = 1` tail to the weighted norm.** Under GRH, if
`normTail K f_χ α 1 → B` then `(α - 3/4)^{2K-1} ‖M_χ‖²_α → B`. -/
theorem normSq_blowup_of_normTail (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {K : ℕ} (hK1 : 1 ≤ K) {B : ℝ}
    (hlim : Tendsto (fun α => normTail K (fM χ) α 1) (𝓝[>] (3 / 4)) (𝓝 B)) :
    Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1) * normSq χ α) (𝓝[>] (3 / 4)) (𝓝 B) := by
  set C0 := Z 1 * 1 + ‖1 / DirichletCharacter.LFunction χ 1‖ + ‖Cχ χ‖ with hC0
  have hε : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝[>] (3 / 4)) (𝓝 0) :=
    tendsto_sub_threeQuarters.mono_right nhdsWithin_le_nhds
  have hεe : Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1)) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := hε.pow (2 * K - 1)
    rwa [zero_pow (by omega)] at this
  have hev : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), α ∈ Ioo (3 / 4 : ℝ) (7 / 8) :=
    Ioo_mem_nhdsGT (by norm_num)
  -- the counterterm
  have hct : Tendsto (fun α => (α - 3 / 4) ^ (2 * K - 1) * counterterm χ α)
      (𝓝[>] (3 / 4)) (𝓝 B) := by
    have h0 : Tendsto (fun α => (α - 3 / 4) ^ (2 * K - 1) *
        ∫ x in Ioc (0:ℝ) 1, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (𝓝[>] (3 / 4)) (𝓝 0) := by
      have hb : Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1) * (4 * C0 ^ 2))
          (𝓝[>] (3 / 4)) (𝓝 0) := by
        simpa using hεe.mul_const (4 * C0 ^ 2)
      refine squeeze_zero' ?_ ?_ hb
      · filter_upwards [hev] with α hα
        exact mul_nonneg (pow_nonneg (by linarith [hα.1]) _) (integral_Ioc_fM_le χ hχ hGRH hα).1
      · filter_upwards [hev] with α hα
        exact mul_le_mul_of_nonneg_left (integral_Ioc_fM_le χ hχ hGRH hα).2
          (pow_nonneg (by linarith [hα.1]) _)
    have h := h0.add hlim
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hev] with α hα
    have hα1 : α ∈ Ioo (3 / 4 : ℝ) 1 := ⟨hα.1, by linarith [hα.2]⟩
    have hfi := integrableOn_fM_of_GRH χ hχ hGRH hα1
    have hsplit : ∫ x in Ioi (0:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) =
        (∫ x in Ioc (0:ℝ) 1, ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) +
          ∫ x in Ioi (1:ℝ), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hfi.mono_set Ioc_subset_Ioi_self)
        (hfi.mono_set (Ioi_subset_Ioi zero_le_one))]
    rw [normTail_one, ← mul_add, ← hsplit, normF_eq_counterterm χ hχ hGRH hα1]
  -- from the counterterm to `normSq`
  set Kf : ℝ → ℝ := fun α => ‖Cχ χ‖ ^ 2 * Real.Gamma (2 - 2 * α) with hKf
  have hKt : Tendsto Kf (𝓝[>] (3 / 4)) (𝓝 (‖Cχ χ‖ ^ 2 * Real.Gamma (1 / 2))) :=
    tendsto_Gamma_two_sub.const_mul _
  have hs : Tendsto (fun α : ℝ => Real.sqrt (α - 3 / 4)) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hε
    rwa [Real.sqrt_zero] at this
  have hεe1 : Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1 - 1)) (𝓝[>] (3 / 4))
      (𝓝 ((0:ℝ) ^ (2 * K - 1 - 1))) := hε.pow _
  have hr0 : Tendsto (fun α : ℝ => ((α - 3 / 4) ^ (2 * K - 1) +
      (α - 3 / 4) ^ (2 * K - 1 - 1) * Real.sqrt (α - 3 / 4)) * Kf α) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have := (hεe.add (hεe1.mul hs)).mul hKt
    simpa using this
  have hlow : Tendsto (fun α : ℝ => ((α - 3 / 4) ^ (2 * K - 1) * counterterm χ α -
      ((α - 3 / 4) ^ (2 * K - 1) + (α - 3 / 4) ^ (2 * K - 1 - 1) * Real.sqrt (α - 3 / 4)) *
        Kf α) / (1 + Real.sqrt (α - 3 / 4))) (𝓝[>] (3 / 4)) (𝓝 B) := by
    have := (hct.sub hr0).div
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] (3 / 4)) (𝓝 1)).add hs)
      (by norm_num)
    rw [sub_zero, add_zero, div_one] at this
    exact this
  have hup : Tendsto (fun α : ℝ => ((α - 3 / 4) ^ (2 * K - 1) * counterterm χ α +
      ((α - 3 / 4) ^ (2 * K - 1) + (α - 3 / 4) ^ (2 * K - 1 - 1) * Real.sqrt (α - 3 / 4)) *
        Kf α) / (1 - Real.sqrt (α - 3 / 4))) (𝓝[>] (3 / 4)) (𝓝 B) := by
    have := (hct.add hr0).div
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] (3 / 4)) (𝓝 1)).sub hs)
      (by norm_num)
    rw [add_zero, sub_zero, div_one] at this
    exact this
  have hkey : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), Real.sqrt (α - 3 / 4) < 1 ∧
      |(α - 3 / 4) ^ (2 * K - 1) * counterterm χ α - (α - 3 / 4) ^ (2 * K - 1) * normSq χ α| ≤
        Real.sqrt (α - 3 / 4) * ((α - 3 / 4) ^ (2 * K - 1) * normSq χ α) +
          ((α - 3 / 4) ^ (2 * K - 1) + (α - 3 / 4) ^ (2 * K - 1 - 1) *
            Real.sqrt (α - 3 / 4)) * Kf α := by
    filter_upwards [hev, hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with α hα hs1
    refine ⟨hs1, ?_⟩
    have hh0 : 0 < α - 3 / 4 := by linarith [hα.1]
    have hα1 : α ∈ Ioo (3 / 4 : ℝ) 1 := ⟨hα.1, by linarith [hα.2]⟩
    have hsq0 : 0 < Real.sqrt (α - 3 / 4) := Real.sqrt_pos.mpr hh0
    have hb := abs_counterterm_sub_normSq_le χ hχ hGRH hα1 hsq0
    have hpe : 0 < (α - 3 / 4) ^ (2 * K - 1) := pow_pos hh0 _
    have hss : Real.sqrt (α - 3 / 4) * Real.sqrt (α - 3 / 4) = α - 3 / 4 :=
      Real.mul_self_sqrt hh0.le
    rw [← mul_sub, abs_mul, abs_of_pos hpe]
    calc (α - 3 / 4) ^ (2 * K - 1) * |counterterm χ α - normSq χ α|
        ≤ (α - 3 / 4) ^ (2 * K - 1) * (Real.sqrt (α - 3 / 4) * normSq χ α
            + (1 + 1 / Real.sqrt (α - 3 / 4)) * Kf α) :=
          mul_le_mul_of_nonneg_left hb hpe.le
      _ = Real.sqrt (α - 3 / 4) * ((α - 3 / 4) ^ (2 * K - 1) * normSq χ α)
            + ((α - 3 / 4) ^ (2 * K - 1) + (α - 3 / 4) ^ (2 * K - 1 - 1) *
              Real.sqrt (α - 3 / 4)) * Kf α := by
          have hinv : (α - 3 / 4) * (1 / Real.sqrt (α - 3 / 4)) = Real.sqrt (α - 3 / 4) := by
            have hsne := hsq0.ne'
            have h : Real.sqrt (α - 3 / 4) * Real.sqrt (α - 3 / 4) *
                (1 / Real.sqrt (α - 3 / 4)) = Real.sqrt (α - 3 / 4) := by field_simp
            rwa [hss] at h
          have hpe' : (α - 3 / 4) ^ (2 * K - 1) = (α - 3 / 4) ^ (2 * K - 1 - 1) * (α - 3 / 4) := by
            rw [← pow_succ]
            congr 1
            omega
          rw [hpe']
          linear_combination (α - 3 / 4) ^ (2 * K - 1 - 1) * Kf α * hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hkey] with α hα
    obtain ⟨hs1, hk⟩ := hα
    have hsq0 := Real.sqrt_nonneg (α - 3 / 4)
    rw [div_le_iff₀ (by linarith)]
    have := (abs_le.mp hk).2
    nlinarith
  · filter_upwards [hkey] with α hα
    obtain ⟨hs1, hk⟩ := hα
    rw [le_div_iff₀ (by linarith)]
    have := (abs_le.mp hk).1
    nlinarith

/-! ### The blow-up limit under `ZeroL2Log` -/

/-- **Blow-up limit under `ZeroL2Log`.** For a primitive `χ ≠ 1` under GRH with all zero
multiplicities `≤ K`, if `Σ_ρ (Σ_j |zeroCoef χ ρ j|²) log(|Im ρ| + 8)^{2K+1} < ∞` then
`(α - 3/4)^{2K-1} ‖M_χ‖²_α → blowupConst χ K` as `α ↓ 3/4`. -/
theorem blowup_limit_of_L2Log (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (hL2 : ZeroL2Log χ K) :
    Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1) * normSq χ α) (𝓝[>] (3 / 4))
      (𝓝 (blowupConst χ K)) :=
  normSq_blowup_of_normTail χ hχ hGRH hK1
    ((tendsto_iff_zeroTailSmallOne χ hχ hGRH hK1 hK).mpr
      (zeroTailSmallOne_of_L2Log χ hprim hχ hGRH hK1 hK hL2))

end RiemannLab
