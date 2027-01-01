import RiemannLab.PickMultiNode
import RiemannLab.MidpointConvex

/-!
# Regularity of the counterterm under `PickHypF` (target (1), second half)

For primitive `χ ≠ 1`, assume `PickHypF χ`. Then on `(3/4, 1)`:

* `countertermE_lt_top_of_pickHypF`: `𝓒ᴱ` is finite (through GRH, `grh_iff_pickHypF`);
* `convexOn_countertermE_of_pickHypF`, `continuousOn_countertermE_of_pickHypF`: `𝓒ᴱ` is convex and
  continuous. The two-node inequality gives `𝓒ᴱ((a+b)/2) ≤ √(𝓒ᴱ(a)𝓒ᴱ(b)) ≤ (𝓒ᴱ(a)+𝓒ᴱ(b))/2`, and
  `𝓒ᴱ` is measurable (`measurable_countertermE`), so Sierpiński's theorem
  (`convexOn_Ioo_of_midpoint`, `MidpointConvex.lean`) applies;
* `countertermE_zero_or_logConvex_of_pickHypF`: either `𝓒ᴱ` vanishes identically on `(3/4, 1)`, or
  it is positive there and `log 𝓒ᴱ` is convex (Sierpiński again, applied to `log 𝓒ᴱ`). The zero
  alternative propagates: a zero at `α₀` forces zeros at all midpoints `(a + α₀)/2`, hence on the
  whole interval.

The only inputs are `PickHypF` itself, finiteness (from `grh_iff_pickHypF`) and the measurability
already in `CountertermMeasurable.lean`; no extra finiteness or measurability is assumed.

**Honesty.** Since `PickHypF χ ⇔ GRH χ`, these are regularity statements under a GRH-equivalent
hypothesis. They are not progress toward a proof of `PickHypF` or GRH.
-/

open Complex MeasureTheory Set Filter DirichletCharacter
open scoped ENNReal

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- Under `PickHypF`, `𝓒ᴱ` is finite on `(3/4, 1)` (primitive `χ ≠ 1`). -/
theorem countertermE_lt_top_of_pickHypF (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hP : PickHypF χ) {α : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) :
    countertermE χ α < ⊤ :=
  countertermE_lt_top_of_grh χ hχ ((grh_iff_pickHypF χ hprim hχ).2 hP) hα

lemma pickRegularity_midpoint_mem {a b : ℝ} (ha : a ∈ Ioo (3 / 4 : ℝ) 1)
    (hb : b ∈ Ioo (3 / 4 : ℝ) 1) : (a + b) / 2 ∈ Ioo (3 / 4 : ℝ) 1 :=
  ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

/-- The two-node inequality in real form, at every pair of nodes of `(3/4, 1)`. -/
lemma pickRegularity_sq_le (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (hP : PickHypF χ) {a b : ℝ} (ha : a ∈ Ioo (3 / 4 : ℝ) 1) (hb : b ∈ Ioo (3 / 4 : ℝ) 1) :
    (countertermE χ ((a + b) / 2)).toReal ^ 2 ≤
      (countertermE χ a).toReal * (countertermE χ b).toReal := by
  have hfa := countertermE_lt_top_of_pickHypF χ hprim hχ hP ha
  have hfb := countertermE_lt_top_of_pickHypF χ hprim hχ hP hb
  have hfm := countertermE_lt_top_of_pickHypF χ hprim hχ hP (pickRegularity_midpoint_mem ha hb)
  have h := hP a b ha hb hfa hfb hfm
  have hl : countertermE χ ((a + b) / 2) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hfm.ne
  have hr : countertermE χ a * countertermE χ b ≠ ⊤ := ENNReal.mul_ne_top hfa.ne hfb.ne
  have h' := (ENNReal.toReal_le_toReal hl hr).2 h
  rwa [ENNReal.toReal_pow, ENNReal.toReal_mul] at h'

lemma pickRegularity_measurable (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Measurable (fun α : ℝ => (countertermE χ α).toReal) :=
  ENNReal.measurable_toReal.comp (measurable_countertermE χ hχ)

/-- **Convexity of `𝓒ᴱ` under `PickHypF`** (primitive `χ ≠ 1`). -/
theorem convexOn_countertermE_of_pickHypF (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hP : PickHypF χ) :
    ConvexOn ℝ (Ioo (3 / 4 : ℝ) 1) (fun α => (countertermE χ α).toReal) := by
  refine convexOn_Ioo_of_midpoint (pickRegularity_measurable χ hχ) ?_
  intro x hx y hy
  have h := pickRegularity_sq_le χ hprim hχ hP hx hy
  have hA : 0 ≤ (countertermE χ x).toReal := ENNReal.toReal_nonneg
  have hB : 0 ≤ (countertermE χ y).toReal := ENNReal.toReal_nonneg
  have hm : 0 ≤ (countertermE χ ((x + y) / 2)).toReal := ENNReal.toReal_nonneg
  by_contra hc
  have hc' := lt_of_not_ge hc
  nlinarith [sq_nonneg ((countertermE χ x).toReal - (countertermE χ y).toReal)]

/-- **Continuity of `𝓒ᴱ` under `PickHypF`** (primitive `χ ≠ 1`). -/
theorem continuousOn_countertermE_of_pickHypF (χ : DirichletCharacter ℂ N)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (hP : PickHypF χ) :
    ContinuousOn (fun α => (countertermE χ α).toReal) (Ioo (3 / 4 : ℝ) 1) :=
  (convexOn_countertermE_of_pickHypF χ hprim hχ hP).continuousOn isOpen_Ioo

/-- A zero of `𝓒ᴱ` propagates to every midpoint with a node of `(3/4, 1)`. -/
lemma pickRegularity_zero_midpoint (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hP : PickHypF χ) {a z : ℝ} (ha : a ∈ Ioo (3 / 4 : ℝ) 1)
    (hz : z ∈ Ioo (3 / 4 : ℝ) 1) (h0 : (countertermE χ z).toReal = 0) :
    (countertermE χ ((a + z) / 2)).toReal = 0 := by
  have h := pickRegularity_sq_le χ hprim hχ hP ha hz
  rw [h0, mul_zero] at h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm h (sq_nonneg _))

/-- **Dichotomy and log-convexity under `PickHypF`** (primitive `χ ≠ 1`): either `𝓒ᴱ ≡ 0` on
`(3/4, 1)`, or `𝓒ᴱ > 0` there and `log 𝓒ᴱ` is convex on `(3/4, 1)`. -/
theorem countertermE_zero_or_logConvex_of_pickHypF (χ : DirichletCharacter ℂ N)
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (hP : PickHypF χ) :
    (∀ α ∈ Ioo (3 / 4 : ℝ) 1, (countertermE χ α).toReal = 0) ∨
      ((∀ α ∈ Ioo (3 / 4 : ℝ) 1, 0 < (countertermE χ α).toReal) ∧
        ConvexOn ℝ (Ioo (3 / 4 : ℝ) 1) (fun α => Real.log (countertermE χ α).toReal)) := by
  set f : ℝ → ℝ := fun α => (countertermE χ α).toReal with hfdef
  have hf0 : ∀ α, 0 ≤ f α := fun α => ENNReal.toReal_nonneg
  by_cases hz : ∃ α₀ ∈ Ioo (3 / 4 : ℝ) 1, f α₀ = 0
  · left
    obtain ⟨α₀, hα₀, h0⟩ := hz
    have hconv := convexOn_countertermE_of_pickHypF χ hprim hχ hP
    -- upper sequence `1 - (1 - α₀)(3/4)^n` and lower sequence `3/4 + (α₀ - 3/4)(3/4)^n`
    have hup : ∀ n : ℕ, (1 - (1 - α₀) * (3 / 4 : ℝ) ^ n) ∈ Ioo (3 / 4 : ℝ) 1 ∧
        f (1 - (1 - α₀) * (3 / 4 : ℝ) ^ n) = 0 := by
      intro n
      induction n with
      | zero => simpa using ⟨hα₀, h0⟩
      | succ n ih =>
        obtain ⟨hzI, hz0⟩ := ih
        set z := 1 - (1 - α₀) * (3 / 4 : ℝ) ^ n with hzdef
        have haI : (1 + z) / 2 ∈ Ioo (3 / 4 : ℝ) 1 :=
          ⟨by linarith [hzI.1, hzI.2], by linarith [hzI.2]⟩
        have hval : 1 - (1 - α₀) * (3 / 4 : ℝ) ^ (n + 1) = ((1 + z) / 2 + z) / 2 := by
          rw [hzdef, pow_succ]; ring
        rw [hval]
        exact ⟨pickRegularity_midpoint_mem haI hzI,
          pickRegularity_zero_midpoint χ hprim hχ hP haI hzI hz0⟩
    have hlow : ∀ n : ℕ, (3 / 4 + (α₀ - 3 / 4) * (3 / 4 : ℝ) ^ n) ∈ Ioo (3 / 4 : ℝ) 1 ∧
        f (3 / 4 + (α₀ - 3 / 4) * (3 / 4 : ℝ) ^ n) = 0 := by
      intro n
      induction n with
      | zero => simpa using ⟨hα₀, h0⟩
      | succ n ih =>
        obtain ⟨hwI, hw0⟩ := ih
        set w := 3 / 4 + (α₀ - 3 / 4) * (3 / 4 : ℝ) ^ n with hwdef
        have haI : (3 / 4 + w) / 2 ∈ Ioo (3 / 4 : ℝ) 1 :=
          ⟨by linarith [hwI.1], by linarith [hwI.1, hwI.2]⟩
        have hval : 3 / 4 + (α₀ - 3 / 4) * (3 / 4 : ℝ) ^ (n + 1) = ((3 / 4 + w) / 2 + w) / 2 := by
          rw [hwdef, pow_succ]; ring
        rw [hval]
        exact ⟨pickRegularity_midpoint_mem haI hwI,
          pickRegularity_zero_midpoint χ hprim hχ hP haI hwI hw0⟩
    intro x hx
    have hu : 0 < 1 - α₀ := by linarith [hα₀.2]
    have hl : 0 < α₀ - 3 / 4 := by linarith [hα₀.1]
    have hε : 0 < min ((1 - x) / (1 - α₀)) ((x - 3 / 4) / (α₀ - 3 / 4)) :=
      lt_min (div_pos (by linarith [hx.2]) hu) (div_pos (by linarith [hx.1]) hl)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 / 4 : ℝ) < 1)
    have hn1 : (1 - α₀) * (3 / 4 : ℝ) ^ n < 1 - x := by
      have := lt_of_lt_of_le hn (min_le_left _ _)
      rw [lt_div_iff₀ hu] at this; linarith
    have hn2 : (α₀ - 3 / 4) * (3 / 4 : ℝ) ^ n < x - 3 / 4 := by
      have := lt_of_lt_of_le hn (min_le_right _ _)
      rw [lt_div_iff₀ hl] at this; linarith
    obtain ⟨hzI, hz0⟩ := hup n
    obtain ⟨hwI, hw0⟩ := hlow n
    have hseg : x ∈ segment ℝ (3 / 4 + (α₀ - 3 / 4) * (3 / 4 : ℝ) ^ n)
        (1 - (1 - α₀) * (3 / 4 : ℝ) ^ n) := by
      rw [segment_eq_Icc (by linarith)]
      exact ⟨by linarith, by linarith⟩
    have hle := hconv.le_on_segment hwI hzI hseg
    have hle' : f x ≤ 0 := by
      simp only [hfdef] at hle hw0 hz0 ⊢
      rw [hw0, hz0, max_self] at hle
      exact hle
    exact le_antisymm hle' (hf0 x)
  · right
    push Not at hz
    have hpos : ∀ α ∈ Ioo (3 / 4 : ℝ) 1, 0 < f α := fun α hα =>
      lt_of_le_of_ne (hf0 α) (Ne.symm (hz α hα))
    refine ⟨hpos, ?_⟩
    refine convexOn_Ioo_of_midpoint
      (Real.measurable_log.comp (pickRegularity_measurable χ hχ)) ?_
    intro x hx y hy
    have h := pickRegularity_sq_le χ hprim hχ hP hx hy
    have hm := hpos _ (pickRegularity_midpoint_mem hx hy)
    have hA := hpos x hx
    have hB := hpos y hy
    have hlog : Real.log (f ((x + y) / 2) ^ 2) ≤ Real.log (f x * f y) :=
      Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_mul hA.ne' hB.ne'] at hlog
    show Real.log (f ((x + y) / 2)) ≤ (Real.log (f x) + Real.log (f y)) / 2
    push_cast at hlog
    linarith

end RiemannLab
