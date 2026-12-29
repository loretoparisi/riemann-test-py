import RiemannLab.CountertermPick
import RiemannLab.Converse

/-!
# The converse of the counterterm Pick criterion

`counterterm χ α` (`Counterterm.lean`) is a real number, so where `L(·, χ)` has a zero on the line
`Re w = 2α − 1` it takes a junk value (Lean's `1/0 = 0`, and the Bochner integral of a
non-integrable function is `0`). Here we use the `[0, ∞]`-valued version

  `𝓒ᴱ(α) = (1/2π) ∫⁻ |H(1-α+iy)|² dy ∈ [0, ∞]`   (`countertermE`),

with the same `1/(2π)` normalisation, which has no junk values: it equals `ENNReal.ofReal 𝓒(α)`
whenever `|H|²` is integrable on the line (`countertermE_eq_ofReal`).

**Proved here (no `sorry`).**

* `countertermE_eq_top_of_zero` (unconditional, the pole): if `L(ρ, χ) = 0` with
  `Re ρ = 2α − 1` and `α < 1`, then `𝓒ᴱ(α) = ∞`. Near `y₀ = −Im ρ / 2`,
  `|H(1-α+iy)| ≥ c / |y − y₀|`, and `1/|y − y₀|` is not integrable at `y₀`.
* `LFunction_ne_zero_of_countertermE_lt_top`: a finite `𝓒ᴱ(α)` excludes zeros on `Re w = 2α − 1`.
* `grh_of_countertermE_lt_top`, `grh_iff_countertermE_lt_top`: for primitive nontrivial `χ`,
  GRH ⇔ `𝓒ᴱ(α) < ∞` for every `α ∈ (3/4, 1)`.
* `grh_of_finPropHypE_finAE`: the two-node Pick inequality guarded only at the endpoints
  (`FinPropHypE`) together with finiteness of `𝓒ᴱ` for almost every `α ∈ (3/4, 1)` (`FinAE`)
  implies GRH.
* `grh_iff_finPropHypE_finAE`: for primitive nontrivial `χ`, GRH ⇔ `FinPropHypE χ ∧ FinAE χ`.

**`FinPropHypE` is the finiteness-propagation variant, not the named gap.** Because its guard
covers only `a` and `b`, the inequality `𝓒ᴱ(m)² ≤ 𝓒ᴱ(a) 𝓒ᴱ(b) < ∞` forces `𝓒ᴱ(m) < ∞` at the
midpoint; with `FinAE` this gives finiteness on every line, i.e. `grh_iff_countertermE_lt_top`.
The proof never uses the size of the Pick inequality. The named gap is the midpoint-guarded
`PickHypF` (`CountertermPickF.lean`, `grh_iff_pickHypF_finAE`). Neither `FinPropHypE` nor `PickHypF` is proved
(`FinAE` is: `finAE_of_ne_one`); these are
reductions, not proofs of GRH.
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped ENNReal

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- **The `[0, ∞]`-valued counterterm** `𝓒ᴱ(α) = (1/2π) ∫⁻ |H(1-α+iy)|² dy`. -/
def countertermE (χ : DirichletCharacter ℂ N) (α : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (2 * Real.pi)) * ∫⁻ y : ℝ, ‖H χ ((1 - α : ℝ) + y * I)‖ₑ ^ 2

/-- Where `|H|²` is integrable on the line, `𝓒ᴱ(α) = 𝓒(α)`. -/
lemma countertermE_eq_ofReal (χ : DirichletCharacter ℂ N) (α : ℝ)
    (hint : Integrable (fun y : ℝ => ‖H χ ((1 - α : ℝ) + y * I)‖ ^ 2)) :
    countertermE χ α = ENNReal.ofReal (counterterm χ α) := by
  rw [countertermE, counterterm, ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => by positivity)]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma counterterm_nonneg (χ : DirichletCharacter ℂ N) (α : ℝ) : 0 ≤ counterterm χ α :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

/-! ### The pole of the counterterm at an off-line zero -/

/-- Near a zero `ρ` of `L(·, χ)` (`χ ≠ 1`): `L` has no other zeros and `|L(w)| ≤ K |w − ρ|`. -/
lemma LFunction_local_of_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ρ : ℂ}
    (hρ : LFunction χ ρ = 0) :
    ∃ K > 0, ∃ r > 0, ∀ w : ℂ, w ≠ ρ → dist w ρ < r →
      LFunction χ w ≠ 0 ∧ ‖LFunction χ w‖ ≤ K * ‖w - ρ‖ := by
  have hd : Differentiable ℂ (LFunction χ) := differentiable_LFunction hχ
  obtain ⟨c, hc⟩ := ((hd ρ).hasDerivAt.isBigO_sub).bound
  have hne : ∀ᶠ w in 𝓝[≠] ρ, LFunction χ w ≠ 0 := by
    rcases (hd.analyticAt ρ).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have hfreq : ∃ᶠ w in 𝓝[≠] ρ, LFunction χ w = 0 :=
        (eventually_nhdsWithin_of_eventually_nhds h).frequently
      have h2 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (fun z _ => hd.analyticAt z) isPreconnected_univ (mem_univ ρ) hfreq (mem_univ 2)
      exact LFunction_ne_zero_of_one_le_re χ (s := 2) (Or.inl hχ) (by norm_num) (by simpa using h2)
    · exact h
  have hall : ∀ᶠ w in 𝓝[≠] ρ, LFunction χ w ≠ 0 ∧ ‖LFunction χ w‖ ≤ max c 1 * ‖w - ρ‖ := by
    filter_upwards [hne, eventually_nhdsWithin_of_eventually_nhds hc] with w h1 h2
    refine ⟨h1, ?_⟩
    rw [hρ, sub_zero] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) (norm_nonneg _))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hall
  obtain ⟨r, hr, hall⟩ := hall
  exact ⟨max c 1, lt_of_lt_of_le one_pos (le_max_right _ _), r, hr, fun w hw hwr => hall hwr hw⟩

/-- `Γ` is bounded below near a point of the right half-plane. -/
lemma Gamma_local_lower {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    ∃ m > 0, ∃ r > 0, ∀ s : ℂ, dist s s₀ < r → m ≤ ‖Gamma s‖ := by
  have hcont : ContinuousAt Gamma s₀ := by
    refine (differentiableAt_Gamma s₀ fun k hk => ?_).continuousAt
    have h := congrArg Complex.re hk
    simp only [neg_re, natCast_re] at h
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hpos : 0 < ‖Gamma s₀‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hs₀)
  have hev := hcont.norm.eventually (lt_mem_nhds (half_lt_self hpos))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, h⟩ := hev
  exact ⟨‖Gamma s₀‖ / 2, half_pos hpos, r, hr, fun s hs => (h hs).le⟩

/-- **The pole (unconditional).** A zero `ρ` of `L(·, χ)` on the line `Re w = 2α − 1`, `α < 1`,
makes the counterterm infinite: `𝓒ᴱ(α) = ∞`. -/
theorem countertermE_eq_top_of_zero (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {α : ℝ}
    (hα1 : α < 1) {ρ : ℂ} (hρ : LFunction χ ρ = 0) (hre : ρ.re = 2 * α - 1) :
    countertermE χ α = ⊤ := by
  set y₀ : ℝ := -ρ.im / 2 with hy₀
  set s₀ : ℂ := ((1 - α : ℝ) : ℂ) + y₀ * I with hs₀
  have hs₀re : 0 < s₀.re := by simp [hs₀]; linarith
  obtain ⟨K, hK, r, hr, hL⟩ := LFunction_local_of_zero χ hχ hρ
  obtain ⟨m, hm, r', hr', hG⟩ := Gamma_local_lower hs₀re
  set C : ℝ := ‖Cχ χ‖ with hC
  have hC0 : 0 ≤ C := norm_nonneg _
  set δ : ℝ := min (min 1 (r / 2)) (min r' (1 / (4 * K * (C + 1)))) with hδ
  have hδ0 : 0 < δ := by
    refine lt_min (lt_min one_pos (half_pos hr)) (lt_min hr' ?_)
    positivity
  set c : ℝ := m ^ 2 / (16 * K ^ 2) with hc
  have hc0 : 0 < c := by positivity
  -- the pointwise lower bound `c / (y - y₀) ≤ |H|²` on `(y₀, y₀ + δ)`
  have key : ∀ y ∈ Ioo y₀ (y₀ + δ),
      (y - y₀)⁻¹ ≤ c⁻¹ * ‖H χ ((1 - α : ℝ) + y * I)‖ ^ 2 := by
    intro y hy
    set d : ℝ := y - y₀ with hd
    have hd0 : 0 < d := by simp only [hd]; linarith [hy.1]
    have hdδ : d < δ := by simp only [hd]; linarith [hy.2]
    have hd1 : d ≤ 1 := (hdδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
    have hdr : d < r / 2 := hdδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hdr' : d < r' := hdδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hdC : d < 1 / (4 * K * (C + 1)) :=
      hdδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    set s : ℂ := ((1 - α : ℝ) : ℂ) + y * I with hs
    set w : ℂ := 1 - 2 * s with hw
    have hwρ : w - ρ = ((-2 * d : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hw, hs, hd, hy₀] <;> linarith
    have hnw : ‖w - ρ‖ = 2 * d := by
      rw [hwρ, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_neg (by linarith)]
      ring
    have hwne : w ≠ ρ := fun h => by
      have : ‖w - ρ‖ = 0 := by rw [h, sub_self, norm_zero]
      linarith
    have hwr : dist w ρ < r := by rw [dist_eq_norm, hnw]; linarith
    obtain ⟨hLne, hLle⟩ := hL w hwne hwr
    rw [hnw] at hLle
    have hss₀ : s - s₀ = (d : ℂ) * I := by
      simp only [hs, hs₀, hd]; push_cast; ring
    have hsr : dist s s₀ < r' := by
      rw [dist_eq_norm, hss₀, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos hd0]
      exact hdr'
    have hGm := hG s hsr
    have hs0 : s ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp [hs] at this
      linarith
    have hHe : H χ s = Gamma s * (phi χ s - Cχ χ) := H_eq χ hs0
    set A : ℝ := ‖LFunction χ w‖ with hA
    have hA0 : 0 < A := norm_pos_iff.mpr hLne
    have hphi : ‖phi χ s‖ = A⁻¹ := by rw [phi, norm_inv]
    have h4K : 0 < 4 * K * d := by positivity
    have hinvA : 2 * (4 * K * d)⁻¹ ≤ A⁻¹ := by
      have := inv_anti₀ hA0 (by linarith : A ≤ 2 * K * d)
      calc 2 * (4 * K * d)⁻¹ = (2 * K * d)⁻¹ := by field_simp; ring
        _ ≤ A⁻¹ := this
    have hCle : C ≤ (4 * K * d)⁻¹ := by
      have h1 : d * (4 * K * (C + 1)) < 1 := by
        rw [lt_div_iff₀ (by positivity)] at hdC; linarith
      rw [← one_div, le_div_iff₀ h4K]
      nlinarith
    have hdiff : (4 * K * d)⁻¹ ≤ ‖phi χ s - Cχ χ‖ := by
      have := norm_sub_norm_le (phi χ s) (Cχ χ)
      rw [hphi] at this
      linarith
    have hHlow : m * (4 * K * d)⁻¹ ≤ ‖H χ s‖ := by
      rw [hHe, norm_mul]
      exact mul_le_mul hGm hdiff (by positivity) (norm_nonneg _)
    have hsq : (m * (4 * K * d)⁻¹) ^ 2 ≤ ‖H χ s‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hHlow 2
    have hd1' : 1 ≤ d⁻¹ := one_le_inv₀ hd0 |>.mpr hd1
    have hexp : (m * (4 * K * d)⁻¹) ^ 2 = c * d⁻¹ * d⁻¹ := by
      rw [hc]; field_simp; ring
    rw [hexp] at hsq
    have : c * d⁻¹ ≤ ‖H χ s‖ ^ 2 := by
      have h0 : 0 ≤ c * d⁻¹ := by positivity
      nlinarith
    calc d⁻¹ = c⁻¹ * (c * d⁻¹) := by field_simp
      _ ≤ c⁻¹ * ‖H χ s‖ ^ 2 := by gcongr
  -- integrate the bound
  by_contra htop
  have hI : ∫⁻ y : ℝ, ‖H χ ((1 - α : ℝ) + y * I)‖ₑ ^ 2 < ⊤ :=
    ENNReal.lt_top_of_mul_ne_top_right htop (by simp [Real.pi_pos])
  have hint : IntegrableOn (fun y : ℝ => (y - y₀)⁻¹) (Ioo y₀ (y₀ + δ)) := by
    refine ⟨((measurable_id.sub_const y₀).inv).aestronglyMeasurable, ?_⟩
    show ∫⁻ y in Ioo y₀ (y₀ + δ), ‖(y - y₀)⁻¹‖ₑ < ⊤
    calc ∫⁻ y in Ioo y₀ (y₀ + δ), ‖(y - y₀)⁻¹‖ₑ
        ≤ ∫⁻ y in Ioo y₀ (y₀ + δ), ENNReal.ofReal c⁻¹ * ‖H χ ((1 - α : ℝ) + y * I)‖ₑ ^ 2 := by
          refine setLIntegral_mono' measurableSet_Ioo fun y hy => ?_
          have hy0 : 0 < y - y₀ := by linarith [hy.1]
          rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hy0), ← ofReal_norm,
            ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (key y hy)
      _ = ENNReal.ofReal c⁻¹ * ∫⁻ y in Ioo y₀ (y₀ + δ), ‖H χ ((1 - α : ℝ) + y * I)‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal c⁻¹ * ∫⁻ y : ℝ, ‖H χ ((1 - α : ℝ) + y * I)‖ₑ ^ 2 := by
          gcongr
          exact Measure.restrict_le_self
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI
  have hii : IntervalIntegrable (fun y : ℝ => (y - y₀)⁻¹) volume y₀ (y₀ + δ) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr hint
  rw [intervalIntegrable_sub_inv_iff] at hii
  rcases hii with h | h
  · linarith
  · exact h (left_mem_uIcc)

/-- A finite counterterm at `α < 1` excludes zeros of `L(·, χ)` on the line `Re w = 2α − 1`. -/
theorem LFunction_ne_zero_of_countertermE_lt_top (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {α : ℝ} (hα1 : α < 1) (hfin : countertermE χ α < ⊤) {ρ : ℂ} (hre : ρ.re = 2 * α - 1) :
    LFunction χ ρ ≠ 0 := fun hρ =>
  (countertermE_eq_top_of_zero χ hχ hα1 hρ hre ▸ hfin).ne rfl

/-! ### From finiteness to GRH -/

/-- An off-line nontrivial zero of a primitive `χ` gives one with `1/2 < Re ρ < 1`. -/
lemma exists_zero_right_of_not_grh (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (h : ¬ GRH χ) : ∃ ρ : ℂ, LFunction χ ρ = 0 ∧ 1 / 2 < ρ.re ∧ ρ.re < 1 := by
  unfold GRH at h
  push Not at h
  obtain ⟨ρ, h0, h1, hz, hne⟩ := h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm := conj_one_sub_mem_zeros χ hprim hχ ⟨h0, h1, hz⟩
    refine ⟨_, hm.2.2, ?_, hm.2.1⟩
    rw [conj_re, sub_re, one_re]
    linarith
  · exact ⟨ρ, hz, hgt, h1⟩

/-- **Finiteness of the counterterm on `(3/4, 1)` gives GRH** (primitive nontrivial `χ`). -/
theorem grh_of_countertermE_lt_top (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hfin : ∀ α ∈ Ioo (3 / 4 : ℝ) 1, countertermE χ α < ⊤) : GRH χ := by
  by_contra hG
  obtain ⟨ρ, hz, h1, h2⟩ := exists_zero_right_of_not_grh χ hprim hχ hG
  have hα : (1 + ρ.re) / 2 ∈ Ioo (3 / 4 : ℝ) 1 := ⟨by linarith, by linarith⟩
  exact LFunction_ne_zero_of_countertermE_lt_top χ hχ hα.2 (hfin _ hα) (by ring) hz

/-- Under GRH the counterterm is finite on `(3/4, 1)` and equals `ENNReal.ofReal 𝓒(α)`. -/
lemma countertermE_eq_ofReal_of_grh (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) :
    countertermE χ α = ENNReal.ofReal (counterterm χ α) := by
  have h2 := (H_line_mem χ hχ hGRH (c' := 1 - α) (by linarith [hα.2]) (by linarith [hα.1])).2
  exact countertermE_eq_ofReal χ α
    ((memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2)

lemma countertermE_lt_top_of_grh (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) : countertermE χ α < ⊤ := by
  rw [countertermE_eq_ofReal_of_grh χ hχ hGRH hα]
  exact ENNReal.ofReal_lt_top

/-- **GRH ⇔ the `[0, ∞]`-valued counterterm is finite on `(3/4, 1)`** (primitive nontrivial `χ`). -/
theorem grh_iff_countertermE_lt_top (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) : GRH χ ↔ ∀ α ∈ Ioo (3 / 4 : ℝ) 1, countertermE χ α < ⊤ :=
  ⟨fun hG _ hα => countertermE_lt_top_of_grh χ hχ hG hα, grh_of_countertermE_lt_top χ hprim hχ⟩

/-! ### The Pick hypothesis and the reduction -/

/-- The two-node Pick inequality for `𝓒ᴱ`, guarded only at the endpoints `a, b`. This is the
**finiteness-propagation variant**: it forces `𝓒ᴱ((a+b)/2) < ∞`, so with `FinAE` it amounts to
`grh_iff_countertermE_lt_top`. The named gap is `PickHypF` (`CountertermPickF.lean`). -/
def FinPropHypE (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ a b : ℝ, a ∈ Ioo (3 / 4 : ℝ) 1 → b ∈ Ioo (3 / 4 : ℝ) 1 →
    countertermE χ a < ⊤ → countertermE χ b < ⊤ →
      countertermE χ ((a + b) / 2) ^ 2 ≤ countertermE χ a * countertermE χ b

/-- Finiteness of `𝓒ᴱ` for almost every `α ∈ (3/4, 1)`. -/
def FinAE (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ᵐ α ∂(volume.restrict (Ioo (3 / 4 : ℝ) 1)), countertermE χ α < ⊤

/-- **The reduction**: `FinPropHypE χ` and `FinAE χ` imply GRH for a primitive nontrivial `χ`.

An off-line zero gives `α* ∈ (3/4, 1)` with `𝓒ᴱ(α*) = ∞`. By `FinAE` and the invariance of Lebesgue
measure under `a ↦ 2α* − a`, some `a` near `α*` has `𝓒ᴱ(a) < ∞` and `𝓒ᴱ(2α* − a) < ∞`; then
`FinPropHypE` gives `∞ = 𝓒ᴱ(α*)² ≤ 𝓒ᴱ(a) 𝓒ᴱ(2α* − a) < ∞`. -/
theorem grh_of_finPropHypE_finAE (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hP : FinPropHypE χ) (hF : FinAE χ) : GRH χ := by
  by_contra hG
  obtain ⟨ρ, hz, h1, h2⟩ := exists_zero_right_of_not_grh χ hprim hχ hG
  set a₀ : ℝ := (1 + ρ.re) / 2 with ha₀
  have htop : countertermE χ a₀ = ⊤ :=
    countertermE_eq_top_of_zero χ hχ (by linarith) hz (by rw [ha₀]; ring)
  set ε : ℝ := min (a₀ - 3 / 4) (1 - a₀) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have hJ : ∀ a ∈ Ioo (a₀ - ε) (a₀ + ε), a ∈ Ioo (3 / 4 : ℝ) 1 := fun a ha =>
    ⟨by linarith [ha.1, min_le_left (a₀ - 3 / 4) (1 - a₀)],
      by linarith [ha.2, min_le_right (a₀ - 3 / 4) (1 - a₀)]⟩
  have hF' : ∀ᵐ a ∂(volume : Measure ℝ), a ∈ Ioo (3 / 4 : ℝ) 1 → countertermE χ a < ⊤ :=
    (ae_restrict_iff' measurableSet_Ioo).mp hF
  have hF'' : ∀ᵐ a ∂(volume : Measure ℝ),
      2 * a₀ - a ∈ Ioo (3 / 4 : ℝ) 1 → countertermE χ (2 * a₀ - a) < ⊤ :=
    (Measure.measurePreserving_sub_left volume (2 * a₀)).quasiMeasurePreserving.ae hF'
  have hex : ∃ a ∈ Ioo (a₀ - ε) (a₀ + ε),
      (a ∈ Ioo (3 / 4 : ℝ) 1 → countertermE χ a < ⊤) ∧
      (2 * a₀ - a ∈ Ioo (3 / 4 : ℝ) 1 → countertermE χ (2 * a₀ - a) < ⊤) := by
    by_contra hno
    have h0 : volume (Ioo (a₀ - ε) (a₀ + ε)) = 0 := by
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [hF', hF''] with a ha hb haJ
      exact hno ⟨a, haJ, ha, hb⟩
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  obtain ⟨a, haJ, ha, hb⟩ := hex
  have hbJ : 2 * a₀ - a ∈ Ioo (a₀ - ε) (a₀ + ε) := ⟨by linarith [haJ.2], by linarith [haJ.1]⟩
  have hA := hJ a haJ
  have hB := hJ _ hbJ
  have hpick := hP a (2 * a₀ - a) hA hB (ha hA) (hb hB)
  rw [show (a + (2 * a₀ - a)) / 2 = a₀ by ring, htop, ENNReal.top_pow two_ne_zero] at hpick
  exact (not_le.mpr (ENNReal.mul_lt_top (ha hA) (hb hB))) hpick

/-- Under GRH, `FinPropHypE` holds (from `counterterm_midpoint_sq_le_of_grh`). -/
theorem finPropHypE_of_grh (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) :
    FinPropHypE χ := by
  intro a b ha hb _ _
  have hm : (a + b) / 2 ∈ Ioo (3 / 4 : ℝ) 1 := ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  rw [countertermE_eq_ofReal_of_grh χ hχ hGRH ha, countertermE_eq_ofReal_of_grh χ hχ hGRH hb,
    countertermE_eq_ofReal_of_grh χ hχ hGRH hm, ← ENNReal.ofReal_pow (counterterm_nonneg χ _),
    ← ENNReal.ofReal_mul (counterterm_nonneg χ _)]
  exact ENNReal.ofReal_le_ofReal (counterterm_midpoint_sq_le_of_grh χ hχ hGRH ha hb)

/-- Under GRH, `FinAE` holds (in fact `𝓒ᴱ < ∞` everywhere on `(3/4, 1)`). -/
theorem finAE_of_grh (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) : FinAE χ :=
  (ae_restrict_iff' measurableSet_Ioo).mpr
    (ae_of_all _ fun _ hα => countertermE_lt_top_of_grh χ hχ hGRH hα)

/-- GRH ⇔ `FinPropHypE` + almost-everywhere finiteness (primitive nontrivial `χ`); the
finiteness-propagation variant of `grh_iff_pickHypF_finAE`. -/
theorem grh_iff_finPropHypE_finAE (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) : GRH χ ↔ FinPropHypE χ ∧ FinAE χ :=
  ⟨fun hG => ⟨finPropHypE_of_grh χ hχ hG, finAE_of_grh χ hχ hG⟩,
    fun h => grh_of_finPropHypE_finAE χ hprim hχ h.1 h.2⟩

end RiemannLab
