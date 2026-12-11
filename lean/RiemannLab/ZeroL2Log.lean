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
    · simp only [hf, hP, indicator_of_mem hx1]; push_cast; ring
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
    exact continuous_const.div h1 fun y => pow_ne_zero _ (hne y)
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

end RiemannLab
