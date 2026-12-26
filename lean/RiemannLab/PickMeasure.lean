import Mathlib

/-!
# A measure-theoretic lemma for the guarded Pick reduction

A measurable `f : ℝ → [0, ∞]`, finite almost everywhere near `a₀` and blowing up at least like
`c / |a − a₀|` at `a₀`, violates the guarded midpoint inequality `f((a+b)/2)² ≤ f(a) f(b)` at some
pair of nodes where `f(a)`, `f(b)` and `f((a+b)/2)` are all finite.

Proof idea (Steinhaus): pick `M` with `E = {a ∈ (a₀ − ε', a₀) : f a ≤ M, f (2a₀ − a) ≤ M}` of positive
measure; `E − E` contains `(−η, η)`; for small `t > 0` with `f (a₀ + t/2) < ∞`, write `t = a₁ − a₂`
with `aᵢ ∈ E`, and take `a = a₁`, `b = 2a₀ − a₂`, so `(a+b)/2 = a₀ + t/2` and
`f((a+b)/2) ≥ 2c/t > M ≥ √(f a · f b)`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace RiemannLab

theorem exists_pick_violation {f : ℝ → ℝ≥0∞} (hf : Measurable f) {a₀ ε c δ : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hδ : 0 < δ)
    (hfin : ∀ᵐ a ∂(volume.restrict (Ioo (a₀ - ε) (a₀ + ε))), f a < ⊤)
    (hblow : ∀ a : ℝ, 0 < |a - a₀| → |a - a₀| < δ → ENNReal.ofReal (c / |a - a₀|) ≤ f a) :
    ∃ a b : ℝ, a ∈ Ioo (a₀ - ε) (a₀ + ε) ∧ b ∈ Ioo (a₀ - ε) (a₀ + ε) ∧
      f a < ⊤ ∧ f b < ⊤ ∧ f ((a + b) / 2) < ⊤ ∧ f a * f b < f ((a + b) / 2) ^ 2 := by
  set r : ℝ := min ε δ / 2 with hr
  have hr0 : 0 < r := by rw [hr]; exact half_pos (lt_min hε hδ)
  have hrε : r < ε := by rw [hr]; linarith [min_le_left ε δ]
  have hrδ : r < δ := by rw [hr]; linarith [min_le_right ε δ]
  set L : Set ℝ := Ioo (a₀ - r) a₀ with hL
  have hfin' : ∀ᵐ a ∂(volume : Measure ℝ), a ∈ Ioo (a₀ - ε) (a₀ + ε) → f a < ⊤ :=
    (ae_restrict_iff' measurableSet_Ioo).mp hfin
  have hfin'' : ∀ᵐ a ∂(volume : Measure ℝ),
      2 * a₀ - a ∈ Ioo (a₀ - ε) (a₀ + ε) → f (2 * a₀ - a) < ⊤ :=
    (Measure.measurePreserving_sub_left volume (2 * a₀)).quasiMeasurePreserving.ae hfin'
  set E : ℕ → Set ℝ := fun M => L ∩ {a | f a ≤ M ∧ f (2 * a₀ - a) ≤ M} with hE
  have hEm : ∀ M, MeasurableSet (E M) := fun M =>
    measurableSet_Ioo.inter ((measurableSet_le hf measurable_const).inter
      (measurableSet_le (hf.comp (measurable_const.sub measurable_id)) measurable_const))
  have hpos : ∃ M : ℕ, 0 < volume (E M) := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have hall : ∀ᵐ a ∂(volume : Measure ℝ), ∀ M : ℕ, a ∉ E M :=
      ae_all_iff.mpr fun M => measure_eq_zero_iff_ae_notMem.mp (le_antisymm (hno M) bot_le)
    have h0 : volume L = 0 := by
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [hfin', hfin'', hall] with a h1 h2 h3 haL
      have haL' : a₀ - r < a ∧ a < a₀ := haL
      have ha1 : a ∈ Ioo (a₀ - ε) (a₀ + ε) := ⟨by linarith, by linarith⟩
      have ha2 : 2 * a₀ - a ∈ Ioo (a₀ - ε) (a₀ + ε) := ⟨by linarith, by linarith⟩
      obtain ⟨n1, hn1⟩ := ENNReal.exists_nat_gt (h1 ha1).ne
      obtain ⟨n2, hn2⟩ := ENNReal.exists_nat_gt (h2 ha2).ne
      refine h3 (n1 + n2) ⟨haL, ?_, ?_⟩
      · push_cast; exact hn1.le.trans le_self_add
      · push_cast; exact hn2.le.trans le_add_self
    rw [hL, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  obtain ⟨M, hM⟩ := hpos
  have hS : E M - E M ∈ 𝓝 (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos volume (E M) (hEm M) hM
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hS
  set K : ℝ := (M : ℝ) + 1 with hKdef
  have hK : 0 < K := by rw [hKdef]; positivity
  set ρ : ℝ := min (min (η / 2) (c / K)) r with hρdef
  have hρ : 0 < ρ := lt_min (lt_min (by linarith) (div_pos hc hK)) hr0
  have hρ1 : ρ ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ c / K := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3 : ρ ≤ r := min_le_right _ _
  obtain ⟨s, hs1, hs2⟩ : ∃ s, f s < ⊤ ∧ s ∈ Ioo a₀ (a₀ + ρ) := by
    have hsub : Ioo a₀ (a₀ + ρ) ⊆ Ioo (a₀ - ε) (a₀ + ε) :=
      Ioo_subset_Ioo (by linarith) (by linarith)
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hfin
    have : (ae (volume.restrict (Ioo a₀ (a₀ + ρ)))).NeBot := by
      refine ae_restrict_neBot.mpr ?_
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    exact (h1.and (ae_restrict_mem measurableSet_Ioo)).exists
  obtain ⟨hs2a, hs2b⟩ := hs2
  set u : ℝ := s - a₀ with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have hut : 2 * u ∈ Metric.ball (0 : ℝ) η := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  obtain ⟨a₁, ha₁, a₂, ha₂, hdiff⟩ := Set.mem_sub.mp (hball hut)
  obtain ⟨⟨ha₁1, ha₁2⟩, hfa₁, -⟩ := ha₁
  obtain ⟨⟨ha₂1, ha₂2⟩, -, hfa₂⟩ := ha₂
  have hmid : (a₁ + (2 * a₀ - a₂)) / 2 = s := by linarith
  refine ⟨a₁, 2 * a₀ - a₂, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    hfa₁.trans_lt (ENNReal.natCast_lt_top M), hfa₂.trans_lt (ENNReal.natCast_lt_top M), ?_, ?_⟩
  · rw [hmid]; exact hs1
  · rw [hmid]
    have habs : |s - a₀| = u := by rw [hu]; exact abs_of_pos hu0
    have hbl := hblow s (by rw [habs]; exact hu0) (by rw [habs]; linarith)
    rw [habs] at hbl
    have hMu : (M : ℝ) < c / u := by
      rw [lt_div_iff₀ hu0]
      have h2 : u < c / K := by linarith
      rw [lt_div_iff₀ hK] at h2
      nlinarith
    have hMs : (M : ℝ≥0∞) < f s := by
      refine lt_of_lt_of_le ?_ hbl
      rw [← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Nat.cast_nonneg M) hMu)).mpr hMu
    calc f a₁ * f (2 * a₀ - a₂) ≤ (M : ℝ≥0∞) * M := mul_le_mul' hfa₁ hfa₂
      _ < f s * f s := ENNReal.mul_lt_mul hMs hMs
      _ = f s ^ 2 := (sq _).symm

end RiemannLab
