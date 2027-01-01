import Mathlib

/-!
# Sierpiński's theorem on the real line

A measurable midpoint-convex function `f : ℝ → ℝ` on an open interval `(a, b)` is convex
(and hence continuous).

Proof outline.
1. *Local upper bound (Steinhaus).* At `x₀ ∈ (a, b)`, for some `M : ℕ` the set
   `E = {x ∈ (x₀ − r, x₀) : f x ≤ M, f (2x₀ − x) ≤ M}` has positive measure, so `E − E` contains
   a ball `(−η, η)`. Writing `2h = x₁ − x₂` with `xᵢ ∈ E`, the midpoint of `x₁` and `2x₀ − x₂`
   is `x₀ + h`, whence `f (x₀ + h) ≤ M` for `|h| < η / 2`.
2. *Bernstein–Doetsch.* Dyadic halving gives
   `f (x₀ + h / 2ⁿ) − f x₀ ≤ (f (x₀ + h) − f x₀) / 2ⁿ`, and the reflection
   `f x₀ ≤ (f (x₀ + k) + f (x₀ − k)) / 2` gives the matching lower bound; so `f` is continuous.
3. *Continuous + midpoint convex ⇒ convex.* The defect
   `φ t = f (x + t (y − x)) − (f x + t (f y − f x))` is continuous and midpoint convex on
   `[0, 1]` with `φ 0 = φ 1 = 0`; at the least maximiser of a positive maximum the midpoint
   inequality fails.
-/

open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace RiemannLab

/-- Step 1: a measurable midpoint-convex function is bounded above near every point. -/
private lemma midpointConvex_locBound {f : ℝ → ℝ} {a b x₀ : ℝ} (hf : Measurable f)
    (hmid : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, f ((x + y) / 2) ≤ (f x + f y) / 2)
    (hx₀ : x₀ ∈ Set.Ioo a b) :
    ∃ δ > 0, ∃ M : ℝ, ∀ h : ℝ, |h| < δ → x₀ + h ∈ Set.Ioo a b ∧ f (x₀ + h) ≤ M := by
  obtain ⟨ha, hb⟩ := hx₀
  set r : ℝ := min (x₀ - a) (b - x₀) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by linarith)
  have hra : r ≤ x₀ - a := min_le_left _ _
  have hrb : r ≤ b - x₀ := min_le_right _ _
  set L : Set ℝ := Ioo (x₀ - r) x₀ with hL
  set E : ℕ → Set ℝ := fun M => L ∩ {x | f x ≤ M ∧ f (2 * x₀ - x) ≤ M} with hE
  have hEm : ∀ M, MeasurableSet (E M) := fun M =>
    measurableSet_Ioo.inter ((measurableSet_le hf measurable_const).inter
      (measurableSet_le (hf.comp (measurable_const.sub measurable_id)) measurable_const))
  have hpos : ∃ M : ℕ, 0 < volume (E M) := by
    by_contra hno
    simp only [not_exists, not_lt, nonpos_iff_eq_zero] at hno
    have hsub : L ⊆ ⋃ M, E M := by
      intro x hx
      refine mem_iUnion.mpr ⟨⌈f x⌉₊ + ⌈f (2 * x₀ - x)⌉₊, hx, ?_, ?_⟩
      · push_cast
        linarith [Nat.le_ceil (f x), (Nat.cast_nonneg ⌈f (2 * x₀ - x)⌉₊ : (0 : ℝ) ≤ _)]
      · push_cast
        linarith [Nat.le_ceil (f (2 * x₀ - x)), (Nat.cast_nonneg ⌈f x⌉₊ : (0 : ℝ) ≤ _)]
    have h0 : volume L = 0 := measure_mono_null hsub (measure_iUnion_null hno)
    rw [hL, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  obtain ⟨M, hM⟩ := hpos
  have hS : E M - E M ∈ 𝓝 (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos volume (E M) (hEm M) hM
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨min (η / 2) r, lt_min (by linarith) hr0, M, fun h hh => ?_⟩
  have hh1 : |h| < η / 2 := lt_of_lt_of_le hh (min_le_left _ _)
  have hh2 : |h| < r := lt_of_lt_of_le hh (min_le_right _ _)
  have habs := abs_lt.mp hh2
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have h2 : 2 * h ∈ Metric.ball (0 : ℝ) η := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_two]; linarith
  obtain ⟨x₁, hx₁, x₂, hx₂, hdiff⟩ := Set.mem_sub.mp (hball h2)
  obtain ⟨⟨h11, h12⟩, hf1, -⟩ := hx₁
  obtain ⟨⟨h21, h22⟩, -, hf2⟩ := hx₂
  have hm : (x₁ + (2 * x₀ - x₂)) / 2 = x₀ + h := by linarith
  have key := hmid x₁ ⟨by linarith, by linarith⟩ (2 * x₀ - x₂) ⟨by linarith, by linarith⟩
  rw [hm] at key
  linarith

/-- Step 2 (Bernstein–Doetsch): midpoint convex and bounded above near `x₀` implies
continuity at `x₀`. -/
private lemma midpointConvex_continuousAt {f : ℝ → ℝ} {a b x₀ δ M : ℝ}
    (hmid : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, f ((x + y) / 2) ≤ (f x + f y) / 2)
    (hδ : 0 < δ) (hb : ∀ h : ℝ, |h| < δ → x₀ + h ∈ Set.Ioo a b ∧ f (x₀ + h) ≤ M) :
    ContinuousAt f x₀ := by
  have hb0 := hb 0 (by simpa using hδ)
  rw [add_zero] at hb0
  have hx₀ : x₀ ∈ Ioo a b := hb0.1
  have hdy : ∀ n : ℕ, ∀ h : ℝ, |h| < δ →
      f (x₀ + h / 2 ^ n) - f x₀ ≤ (f (x₀ + h) - f x₀) / 2 ^ n := by
    intro n h hh
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      have hle : |h / 2 ^ n| < δ := by
        rw [abs_div, abs_of_pos h2]
        exact lt_of_le_of_lt (div_le_self (abs_nonneg h) (one_le_pow₀ one_le_two)) hh
      have hm := hmid x₀ hx₀ (x₀ + h / 2 ^ n) (hb _ hle).1
      have he : (x₀ + (x₀ + h / 2 ^ n)) / 2 = x₀ + h / 2 ^ (n + 1) := by
        rw [pow_succ]; field_simp; ring
      rw [he] at hm
      have e2 : (f (x₀ + h) - f x₀) / 2 ^ (n + 1) = ((f (x₀ + h) - f x₀) / 2 ^ n) / 2 := by
        rw [pow_succ, div_div]
      rw [e2]
      linarith
  set C : ℝ := M - f x₀ with hC
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ε) (one_lt_two : (1 : ℝ) < 2)
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hCn : C / 2 ^ n < ε := by
    rw [div_lt_iff₀ h2n]; rw [div_lt_iff₀ hε] at hn; linarith
  refine ⟨δ / 2 ^ n, div_pos hδ h2n, fun {y} hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hδn : δ / 2 ^ n ≤ δ := div_le_self hδ.le (one_le_pow₀ one_le_two)
  have hh : |(y - x₀) * 2 ^ n| < δ := by
    rw [abs_mul, abs_of_pos h2n]; rwa [lt_div_iff₀ h2n] at hy
  have hh' : |-((y - x₀) * 2 ^ n)| < δ := by rwa [abs_neg]
  have up := hdy n _ hh
  have up' := hdy n _ hh'
  rw [mul_div_cancel_right₀ _ h2n.ne'] at up
  rw [neg_div, mul_div_cancel_right₀ _ h2n.ne'] at up'
  have b1 := (hb _ hh).2
  have b2 := (hb _ hh').2
  have q1 : (f (x₀ + (y - x₀) * 2 ^ n) - f x₀) / 2 ^ n ≤ C / 2 ^ n := by
    gcongr; linarith
  have q2 : (f (x₀ + -((y - x₀) * 2 ^ n)) - f x₀) / 2 ^ n ≤ C / 2 ^ n := by
    gcongr; linarith
  have hy1 : |y - x₀| < δ := lt_of_lt_of_le hy hδn
  have hy2 : |-(y - x₀)| < δ := by rwa [abs_neg]
  have m1 := (hb _ hy1).1
  have m2 := (hb _ hy2).1
  have hlow := hmid _ m1 _ m2
  have e1 : x₀ + (y - x₀) = y := by ring
  have e3 : (x₀ + (y - x₀) + (x₀ + -(y - x₀))) / 2 = x₀ := by ring
  rw [e3] at hlow
  rw [e1] at up hlow
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- The defect of a continuous midpoint-convex function on `[0, 1]` vanishing at both ends is
nonpositive. -/
private lemma midpointConvex_nonpos_of_continuousOn {φ : ℝ → ℝ}
    (hc : ContinuousOn φ (Icc 0 1)) (h0 : φ 0 = 0) (h1 : φ 1 = 0)
    (hmid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, φ ((s + t) / 2) ≤ (φ s + φ t) / 2) :
    ∀ t ∈ Icc (0 : ℝ) 1, φ t ≤ 0 := by
  intro t ht
  by_contra hpos'
  have hpos : 0 < φ t := lt_of_not_ge hpos'
  obtain ⟨c, hc01, hcmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  have hmax : ∀ s ∈ Icc (0 : ℝ) 1, φ s ≤ φ c := isMaxOn_iff.mp hcmax
  have hm : 0 < φ c := lt_of_lt_of_le hpos (hmax t ht)
  have hK : IsClosed (Icc (0 : ℝ) 1 ∩ φ ⁻¹' {φ c}) :=
    hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hKc : IsCompact (Icc (0 : ℝ) 1 ∩ φ ⁻¹' {φ c}) :=
    isCompact_Icc.of_isClosed_subset hK inter_subset_left
  obtain ⟨t₁, ⟨ht₁, ht₁m⟩, hleast⟩ := hKc.exists_isLeast ⟨c, hc01, rfl⟩
  have hφt₁ : φ t₁ = φ c := ht₁m
  obtain ⟨ht₁0, ht₁1⟩ := ht₁
  have hne0 : t₁ ≠ 0 := by rintro rfl; rw [h0] at hφt₁; linarith
  have hne1 : t₁ ≠ 1 := by rintro rfl; rw [h1] at hφt₁; linarith
  have hlt0 : 0 < t₁ := lt_of_le_of_ne ht₁0 (Ne.symm hne0)
  have hlt1 : t₁ < 1 := lt_of_le_of_ne ht₁1 hne1
  set h : ℝ := min t₁ (1 - t₁) with hhdef
  have hh : 0 < h := lt_min hlt0 (by linarith)
  have hh1 : h ≤ t₁ := min_le_left _ _
  have hh2 : h ≤ 1 - t₁ := min_le_right _ _
  have hs : t₁ - h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht' : t₁ + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmd := hmid _ hs _ ht'
  have e : (t₁ - h + (t₁ + h)) / 2 = t₁ := by ring
  rw [e] at hmd
  have hsm : φ (t₁ - h) < φ c := by
    rcases lt_or_eq_of_le (hmax _ hs) with hlt | heq
    · exact hlt
    · exfalso
      have := hleast ⟨hs, heq⟩
      linarith
  have htm : φ (t₁ + h) ≤ φ c := hmax _ ht'
  linarith

/-- Step 3: continuous + midpoint convex on an open interval implies convex. -/
private lemma midpointConvex_convexOn_of_continuousOn {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Ioo a b))
    (hmid : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ConvexOn ℝ (Set.Ioo a b) f := by
  refine ⟨convex_Ioo a b, fun x hx y hy α β hα hβ hαβ => ?_⟩
  have hmemt : ∀ t ∈ Icc (0 : ℝ) 1, x + t * (y - x) ∈ Ioo a b := fun t ht => by
    simpa [smul_eq_mul] using (convex_Ioo a b).add_smul_sub_mem hx hy ht
  have hg : ContinuousOn (fun t : ℝ => x + t * (y - x)) (Icc 0 1) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have hfg : ContinuousOn (fun t : ℝ => f (x + t * (y - x))) (Icc 0 1) :=
    ContinuousOn.comp (g := f) (f := fun t : ℝ => x + t * (y - x)) hc hg
      (fun t ht => hmemt t ht)
  have hlin : ContinuousOn (fun t : ℝ => f x + t * (f y - f x)) (Icc 0 1) :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have h0 : (fun t : ℝ => f (x + t * (y - x)) - (f x + t * (f y - f x))) 0 = 0 := by
    simp only [zero_mul, add_zero, sub_self]
  have h1 : (fun t : ℝ => f (x + t * (y - x)) - (f x + t * (f y - f x))) 1 = 0 := by
    simp only [one_mul, add_sub_cancel, sub_self]
  have key := midpointConvex_nonpos_of_continuousOn
    (φ := fun t => f (x + t * (y - x)) - (f x + t * (f y - f x)))
    (hfg.sub hlin) h0 h1
    (by
      intro s hs t ht
      have e : x + (s + t) / 2 * (y - x) = ((x + s * (y - x)) + (x + t * (y - x))) / 2 := by
        ring
      rw [e]
      have := hmid _ (hmemt s hs) _ (hmemt t ht)
      linarith)
    β ⟨hβ, by linarith⟩
  beta_reduce at key
  have hα' : α = 1 - β := by linarith
  subst hα'
  simp only [smul_eq_mul]
  have e : (1 - β) * x + β * y = x + β * (y - x) := by ring
  rw [e]
  linarith

/-- **Sierpiński's theorem** (real line): a measurable midpoint-convex function on an open
interval is convex. -/
theorem convexOn_Ioo_of_midpoint {f : ℝ → ℝ} {a b : ℝ} (hf : Measurable f)
    (hmid : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ConvexOn ℝ (Set.Ioo a b) f := by
  refine midpointConvex_convexOn_of_continuousOn (fun x hx => ?_) hmid
  obtain ⟨δ, hδ, M, hb⟩ := midpointConvex_locBound hf hmid hx
  exact (midpointConvex_continuousAt hmid hδ hb).continuousWithinAt

/-- A measurable midpoint-convex function on an open interval is continuous there. -/
theorem continuousOn_Ioo_of_midpoint {f : ℝ → ℝ} {a b : ℝ} (hf : Measurable f)
    (hmid : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, f ((x + y) / 2) ≤ (f x + f y) / 2) :
    ContinuousOn f (Set.Ioo a b) :=
  (convexOn_Ioo_of_midpoint hf hmid).continuousOn isOpen_Ioo

end RiemannLab
