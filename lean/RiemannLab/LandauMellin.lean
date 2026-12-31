import RiemannLab.LandauZeroFree
import RiemannLab.LogDerivZeroFree
import RiemannLab.MellinKernels

/-!
# Landau's theorem, one-sided partial-sum (Mellin) form

Let `a ≥ 0` with partial sums `S(n) = Σ_{1 ≤ k ≤ n} a k` satisfying the **one-sided** bound
`S(n) ≤ n + C n^β` for all `n ≥ 1` (`0 < β < 1`, `C ≥ 0`), and suppose
`LSeries a = 1/(s-1) - E'/E` on `Re s > 1`, for some `E` holomorphic on `Re s > β` and nonzero on
the real ray `(β, ∞)`. Then `E` has no zeros on `Re s > β` (`ne_zero_of_partialSum_le`).

**Proof.** The defect `T(n) = n + C n^β - S(n)` is `≥ 0`. The Dirichlet series
`D(s) = Σ T(n) n^{-1-s}` has nonnegative coefficients, and on `Re s > 1`
`D(s) = ζ(s) + C ζ(s+1-β) - LSeries a s / s - R(s)` with `R(s) = Σ S(n) g_n(s)` holomorphic on
`Re s > 0` (`MellinKernels.lean`). Hence `E · D` continues to `Re s > β`, and `D = (E·D)/E` is
holomorphic near the real ray `(β, ∞)`, so by Landau's theorem (`LandauNonneg.lean`) `D` converges
absolutely on `Re s > β`. Partial summation then gives
`LSeries a s = 1/(s-1) + G(s)` with `G = (ζ - 1/(s-1)) + C Σ n^β w_n - Σ T(n) w_n` holomorphic on
`Re s > β`, so `E' + G E = 0` there (identity theorem), and `E` is zero-free
(`LogDerivZeroFree.lean`).

**Honesty label.** Classical (Landau 1905; cf. Ingham, Montgomery–Vaughan Lemma 15.1), newly
formalised here, discrete Abel-summation version (no Laplace integrals). It is a *conditional
bridge*: the one-sided bound is an input, not proved. See `LandauMellinPrimes.lean` for the
applications to `ζ` and to `ζ · L(·, χ₋₄)` (candidate A).
-/

open Complex Set Filter Topology
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open MellinKernels

/-- `ζ(s) - 1/(s-1)` extends to an entire function. -/
lemma exists_riemannZeta_sub_pole :
    ∃ Z₀ : ℂ → ℂ, Differentiable ℂ Z₀ ∧ ∀ s : ℂ, s ≠ 1 → riemannZeta s = Z₀ s + 1 / (s - 1) := by
  classical
  set Z : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1 with hZ
  have hZd : DifferentiableOn ℂ Z univ := by
    refine (differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) univ_mem).mp ⟨?_, ?_⟩
    · intro z hz
      have hz1 : z ≠ 1 := hz.2
      refine DifferentiableAt.differentiableWithinAt ?_
      have : Z =ᶠ[𝓝 z] fun s => (s - 1) * riemannZeta s := by
        filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
        simp [hZ, Function.update_of_ne hw]
      exact (((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hz1))).congr_of_eventuallyEq this
    · rw [hZ, continuousAt_update_same]; exact riemannZeta_residue_one
  refine ⟨dslope Z 1, fun z => ?_, fun s hs => ?_⟩
  · exact (((differentiableOn_dslope (c := 1) univ_mem).mpr hZd) z (mem_univ _)).differentiableAt
      univ_mem
  · have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [dslope_of_ne _ hs, slope_def_field]
    simp only [hZ, Function.update_of_ne hs, Function.update_self]
    field_simp
    ring

/-- Nonnegative coefficients with partial sums `O(n)` give absolute convergence on `Re s > 1`. -/
lemma LSeriesSummable_of_nonneg_of_S_le {a : ℕ → ℂ} (ha : 0 ≤ a) {K : ℝ}
    (hK : ∀ n, ‖S a n‖ ≤ K * n) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable a s := by
  refine LSeriesSummable_of_sum_norm_bigO (r := 1) ?_ zero_le_one (by simpa using hs)
  have heq : ∀ n, ∑ k ∈ Finset.Icc 1 n, ‖a k‖ = ‖S a n‖ := by
    intro n
    have hnn : ∀ k, ‖a k‖ = (a k).re := fun k => by
      have h := Complex.nonneg_iff.mp (ha k)
      rw [← Complex.re_eq_norm.mpr (ha k)]
    have hS : 0 ≤ S a n := Finset.sum_nonneg fun k _ => ha k
    rw [← Complex.re_eq_norm.mpr hS]
    simp only [hnn, S, Complex.re_sum]
  refine Asymptotics.IsBigO.of_bound K (Filter.Eventually.of_forall fun n => ?_)
  rw [heq, Real.rpow_one, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hK n

/-- Identity-theorem step for `E · LSeries d = Q`. -/
lemma mul_LSeries_eq_of_rel {β : ℝ} {d : ℕ → ℂ} (hfin : LSeries.abscissaOfAbsConv d ≤ 1)
    {E Q : ℂ → ℂ} (hE : DifferentiableOn ℂ E {s | β < s.re})
    (hQ : DifferentiableOn ℂ Q {s | β < s.re})
    (hrel : ∀ s : ℂ, 1 < s.re → E s * LSeries d s = Q s) :
    ∀ s : ℂ, β < s.re → LSeries.abscissaOfAbsConv d < (s.re : EReal) →
      E s * LSeries d s = Q s := by
  set W : Set ℂ := {s | β < s.re} ∩ {s | LSeries.abscissaOfAbsConv d < (s.re : EReal)} with hW
  have hfin' : LSeries.abscissaOfAbsConv d < ⊤ := lt_of_le_of_lt hfin (EReal.coe_lt_top _)
  have hWo : IsOpen W := (isOpen_lt continuous_const continuous_re).inter (isOpen_ereal_lt_re _)
  have hWc : Convex ℝ W := (convex_halfSpace_re_gt β).inter (convex_ereal_lt_re hfin')
  have h1 : AnalyticOnNhd ℂ (fun s => E s * LSeries d s) W :=
    ((hE.mono fun s (hs : s ∈ W) => hs.1).mul
      ((LSeries_differentiableOn d).mono fun s (hs : s ∈ W) => hs.2)).analyticOnNhd hWo
  have h2 : AnalyticOnNhd ℂ Q W := (hQ.mono fun s (hs : s ∈ W) => hs.1).analyticOnNhd hWo
  set z₀ : ℂ := ((max 1 β + 1 : ℝ) : ℂ)
  have hz₀re : z₀.re = max 1 β + 1 := by simp [z₀]
  have hz₀ : z₀ ∈ W := by
    refine ⟨show β < z₀.re by rw [hz₀re]; linarith [le_max_right 1 β], ?_⟩
    show LSeries.abscissaOfAbsConv d < (z₀.re : EReal)
    refine lt_of_le_of_lt hfin ?_
    rw [hz₀re]; exact_mod_cast (by linarith [le_max_left 1 β] : (1 : ℝ) < max 1 β + 1)
  have hev : (fun s => E s * LSeries d s) =ᶠ[𝓝 z₀] Q := by
    have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
    refine Filter.eventually_of_mem (ho.mem_nhds ?_) fun s hs => hrel s hs
    show 1 < z₀.re
    rw [hz₀re]; linarith [le_max_left 1 β]
  intro s hs hsc
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hWc.isPreconnected hz₀ hev ⟨hs, hsc⟩

/-- **Landau's theorem, one-sided partial-sum (Mellin) form, logarithmic-derivative version.**
Let `a ≥ 0` with partial sums `S(n) = Σ_{k ≤ n} a k ≤ n + C n^β` for all `n ≥ 1`
(`0 < β < 1`, `C ≥ 0`). Let `E` be holomorphic on `Re s > β`, nonzero on the real ray
`(β, ∞)`, with `E(s) · LSeries a s = E(s)/(s-1) - E'(s)` on `Re s > 1`
(i.e. `LSeries a = 1/(s-1) - E'/E`). Then `E` has no zeros on `Re s > β`. -/
theorem ne_zero_of_partialSum_le {a : ℕ → ℂ} (ha : 0 ≤ a) {β C : ℝ} (hβ0 : 0 < β)
    (hβ1 : β < 1) (hC : 0 ≤ C) (hS : ∀ n : ℕ, 1 ≤ n → (S a n).re ≤ n + C * (n : ℝ) ^ β)
    {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E {s | β < s.re})
    (hreal : ∀ x : ℝ, β < x → E x ≠ 0)
    (hlog : ∀ s : ℂ, 1 < s.re → E s * LSeries a s = E s / (s - 1) - deriv E s) :
    ∀ s : ℂ, β < s.re → E s ≠ 0 := by
  have hΩo : IsOpen {s : ℂ | β < s.re} := isOpen_lt continuous_const continuous_re
  -- partial sums are real and nonnegative
  have hSnn : ∀ n, 0 ≤ S a n := fun n => Finset.sum_nonneg fun k _ => ha k
  have hSre : ∀ n, S a n = ((S a n).re : ℂ) := fun n =>
    (Complex.ext rfl (by simp [(Complex.nonneg_iff.mp (hSnn n)).2.symm]))
  have hSre0 : ∀ n, 0 ≤ (S a n).re := fun n => (Complex.nonneg_iff.mp (hSnn n)).1
  have hS0 : S a 0 = 0 := by simp [S]
  have hpow : ∀ n : ℕ, (n : ℝ) ^ β ≤ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hβ0.ne']
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      simpa using Real.rpow_le_rpow_of_exponent_le h1 hβ1.le
  have hSle : ∀ n : ℕ, (S a n).re ≤ (1 + C) * n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hS0]
    · nlinarith [hS n hn, hpow n]
  have hSnorm : ∀ n : ℕ, ‖S a n‖ ≤ (1 + C) * n := by
    intro n
    rw [hSre n, Complex.norm_real, Real.norm_of_nonneg (hSre0 n)]
    exact hSle n
  -- the nonnegative defect `T(n) = n + C n^β - S(n)`
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, ∀ n, T n = n + C * (n : ℝ) ^ β - (S a n).re := ⟨_, fun _ => rfl⟩
  have hT0 : T 0 = 0 := by simp [hT, hS0, Real.zero_rpow hβ0.ne']
  have hTnn : ∀ n, 0 ≤ T n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hT0]
    · rw [hT]; linarith [hS n hn]
  have hTle : ∀ n : ℕ, T n ≤ (1 + C) * n := by
    intro n; rw [hT]; nlinarith [hSre0 n, hpow n]
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℂ, ∀ n, d n = ((T n / n : ℝ) : ℂ) := ⟨_, fun _ => rfl⟩
  have hdnn : 0 ≤ d := fun n => by
    rw [hd, Pi.zero_apply]
    exact Complex.zero_le_real.mpr (div_nonneg (hTnn n) (Nat.cast_nonneg n))
  have hdfin : LSeries.abscissaOfAbsConv d ≤ 1 := by
    have := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow (f := d) (x := 0)
      ⟨1 + C, fun n hn => by
        have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        rw [hd, Complex.norm_real, Real.rpow_zero, mul_one]
        rw [Real.norm_of_nonneg (div_nonneg (hTnn n) hn'.le), div_le_iff₀ hn']
        exact hTle n⟩
    simpa using this
  -- the remainder `R(s) = Σ S(n) g_n(s)`
  obtain ⟨R, hR⟩ : ∃ R : ℂ → ℂ, R = fun s => ∑' n, S a n * MellinKernels.g n s := ⟨_, rfl⟩
  have hRd : DifferentiableOn ℂ R {s | 0 < s.re} := hR ▸ differentiableOn_tsum_g hS0 hSnorm
  obtain ⟨Z₀, hZ₀d, hZ₀⟩ := exists_riemannZeta_sub_pole
  have hζshift : DifferentiableOn ℂ (fun s => riemannZeta (s + 1 - β)) {s : ℂ | β < s.re} := by
    intro s hs
    have hs' : s + 1 - β ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      have hsβ : β < s.re := hs
      linarith
    exact ((differentiableAt_riemannZeta hs').comp s
      (((differentiableAt_id.add_const 1).sub_const (β : ℂ)))).differentiableWithinAt
  have hs0 : ∀ s ∈ {s : ℂ | β < s.re}, s ≠ 0 := by
    intro s hs h
    have hsβ : β < s.re := hs
    rw [h, zero_re] at hsβ; linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, Q = fun s =>
      E s * (Z₀ s + 1 / s + C * riemannZeta (s + 1 - β) - R s) + deriv E s / s := ⟨_, rfl⟩
  have hQd : DifferentiableOn ℂ Q {s | β < s.re} := by
    rw [hQ]
    have hinv : DifferentiableOn ℂ (fun s : ℂ => 1 / s) {s : ℂ | β < s.re} :=
      (differentiableOn_const 1).div differentiableOn_id hs0
    refine (hE.mul ((((hZ₀d.differentiableOn).add hinv).add
      ((differentiableOn_const _).mul hζshift)).sub (hRd.mono ?_))).add
      ((hE.deriv hΩo).div differentiableOn_id hs0)
    intro s (hs : β < s.re); show 0 < s.re; linarith
  -- the identity `E · LSeries d = Q` on `Re s > 1`
  have hrel : ∀ s : ℂ, 1 < s.re → E s * LSeries d s = Q s := by
    intro s hs
    have hsβ : β < s.re := by linarith
    have hsne : s ≠ 0 := hs0 s hsβ
    have hs1 : s - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hsb : 1 < (s + 1 - β).re := by simp; linarith
    have hsbne : s + 1 - (β : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    -- termwise identity
    have hterm : ∀ n : ℕ, LSeries.term d s n = 1 / (n : ℂ) ^ s +
        C * (1 / (n : ℂ) ^ (s + 1 - β)) - S a n * (n : ℂ) ^ (-(s + 1)) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [LSeries.term_def, hS0, zero_cpow hsne, zero_cpow hsbne]
      · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [LSeries.term_def, if_neg hn.ne', hd, hT]
        have hcast : (((n : ℝ) + C * (n : ℝ) ^ β - (S a n).re) / n : ℝ) =
            ((n : ℂ) + C * (n : ℂ) ^ (β : ℂ) - S a n) / n := by
          push_cast
          rw [← hSre n, Complex.ofReal_cpow (Nat.cast_nonneg n)]
          push_cast; ring
        rw [hcast, cpow_neg, cpow_add _ _ hn0, cpow_sub _ _ hn0, cpow_add _ _ hn0, cpow_one]
        have h1 : (n : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn0)
        have h2 : (n : ℂ) ^ (β : ℂ) ≠ 0 := by
          exact cpow_ne_zero_iff.mpr (Or.inl hn0)
        field_simp
    have hA : Summable fun n : ℕ => 1 / (n : ℂ) ^ s := summable_one_div_nat_cpow.mpr hs
    have hB : Summable fun n : ℕ => 1 / (n : ℂ) ^ (s + 1 - β) :=
      summable_one_div_nat_cpow.mpr hsb
    have hD : Summable fun n : ℕ => S a n * (n : ℂ) ^ (-(s + 1)) := by
      refine Summable.of_norm_bounded
        ((Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).mul_left (1 + C)) ?_
      intro n
      rw [norm_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hS0]
        exact mul_nonneg (by linarith) (Real.rpow_nonneg le_rfl _)
      · rw [Complex.norm_natCast_cpow_of_pos hn]
        have hnr : (0 : ℝ) < n := by exact_mod_cast hn
        calc ‖S a n‖ * (n : ℝ) ^ (-(s + 1)).re ≤ (1 + C) * n * (n : ℝ) ^ (-(s + 1)).re :=
              mul_le_mul_of_nonneg_right (hSnorm n) (Real.rpow_nonneg hnr.le _)
          _ = (1 + C) * (n : ℝ) ^ (-s.re) := by
              rw [mul_assoc]; congr 1
              rw [show (-(s + 1)).re = -s.re - 1 by simp; ring, Real.rpow_sub hnr, Real.rpow_one]
              field_simp
    have hLd : LSeries d s = riemannZeta s + C * riemannZeta (s + 1 - β) -
        (LSeries a s / s + R s) := by
      rw [LSeries, tsum_congr hterm, Summable.tsum_sub (hA.add (hB.mul_left (C : ℂ))) hD, Summable.tsum_add hA
        (hB.mul_left (C : ℂ)), tsum_mul_left, ← zeta_eq_tsum_one_div_nat_cpow hs,
        ← zeta_eq_tsum_one_div_nat_cpow hsb, tsum_S_mul_cpow_eq hSnorm hs (LSeriesSummable_of_nonneg_of_S_le ha hSnorm hs), hR]
    have hζ := hZ₀ s (fun h => hs1 (by rw [h, sub_self]))
    have key : 1 / (s - 1) - 1 / (s - 1) / s - 1 / s = 0 := by
      field_simp; ring
    rw [hLd, hζ, hQ]
    linear_combination (-(1 : ℂ) / s) * hlog s hs + E s * key
  have hrelW := mul_LSeries_eq_of_rel hdfin hE hQd hrel
  -- Landau
  have hUo : IsOpen ({s : ℂ | β < s.re} ∩ E ⁻¹' {0}ᶜ) := hE.continuousOn.isOpen_inter_preimage hΩo isOpen_compl_singleton
  have hray : ∀ x : ℝ, β < x → (x : ℂ) ∈ {s : ℂ | β < s.re} ∩ E ⁻¹' {0}ᶜ := fun x hx =>
    ⟨show β < (x : ℂ).re by simpa using hx, hreal x hx⟩
  have hdβ : LSeries.abscissaOfAbsConv d ≤ β := by
    refine LSeries.abscissaOfAbsConv_le_of_real_ray hdnn hUo hray
      (f := fun s => Q s / E s) ((hQd.mono inter_subset_left).div
        (hE.mono inter_subset_left) fun s hs => hs.2) ?_ (lt_of_le_of_lt hdfin (EReal.coe_lt_top _))
    intro s hs hsc
    show Q s / E s = _
    rw [← hrelW s hs.1 hsc, mul_div_cancel_left₀ _ hs.2]
  -- summability of the defect series on `Re s > β`
  have hsumT : ∀ σ : ℝ, β < σ → Summable fun n : ℕ => ‖((T n : ℝ) : ℂ)‖ * (n : ℝ) ^ (-σ - 1) := by
    intro σ hσ
    have hL : LSeriesSummable d σ :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (lt_of_le_of_lt hdβ (by simpa using hσ))
    refine (summable_norm_iff.mpr hL).congr fun n => ?_
    rw [LSeries.norm_term_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hT0]
    · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      rw [if_neg hn.ne', hd, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (hTnn n) hnr.le), Real.norm_of_nonneg (hTnn n),
        ofReal_re, Real.rpow_sub hnr, Real.rpow_one, Real.rpow_neg hnr.le]
      field_simp
  have hsumH : ∀ σ : ℝ, β < σ →
      Summable fun n : ℕ => ‖(((n : ℝ) ^ β : ℝ) : ℂ)‖ * (n : ℝ) ^ (-σ - 1) := by
    intro σ hσ
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_nat_rpow.mpr (by linarith : β - σ - 1 < -1))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow hβ0.ne']
      exact Real.rpow_nonneg le_rfl _
    · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnr.le _), ← Real.rpow_add hnr]
      apply le_of_eq; congr 1; ring
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ, Φ = fun s => ∑' n : ℕ, ((T n : ℝ) : ℂ) * MellinKernels.w n s :=
    ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, H = fun s => ∑' n : ℕ, (((n : ℝ) ^ β : ℝ) : ℂ) * MellinKernels.w n s :=
    ⟨_, rfl⟩
  have hΦd : DifferentiableOn ℂ Φ {s | β < s.re} :=
    hΦ ▸ differentiableOn_tsum_w (by simp [hT0]) hβ0.le hsumT
  have hHd : DifferentiableOn ℂ H {s | β < s.re} :=
    hH ▸ differentiableOn_tsum_w (by simp [Real.zero_rpow hβ0.ne']) hβ0.le hsumH
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = fun s => Z₀ s + C * H s - Φ s := ⟨_, rfl⟩
  have hGd : DifferentiableOn ℂ G {s | β < s.re} := by
    rw [hG]; exact (hZ₀d.differentiableOn.add ((differentiableOn_const _).mul hHd)).sub hΦd
  -- `LSeries a = 1/(s-1) + G` on `Re s > 1` (partial summation)
  have hS1 : ∀ n, S (1 : ℕ → ℂ) n = n := by intro n; simp [S]
  have hLa : ∀ s : ℂ, 1 < s.re → LSeries a s = 1 / (s - 1) + G s := by
    intro s hs
    have hs0' : 0 < s.re := by linarith
    have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
    have hwb : ∀ (c : ℕ → ℂ), c 0 = 0 → Summable (fun n : ℕ => ‖c n‖ * (n : ℝ) ^ (-s.re - 1)) →
        Summable fun n => c n * MellinKernels.w n s := by
      intro c hc0 hc
      refine Summable.of_norm_bounded (hc.mul_left ‖s‖) fun n => ?_
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hc0]
      · rw [norm_mul]
        calc ‖c n‖ * ‖MellinKernels.w n s‖ ≤ ‖c n‖ * (‖s‖ * (n : ℝ) ^ (-s.re - 1)) :=
              mul_le_mul_of_nonneg_left (norm_w_le hn hs0') (norm_nonneg _)
          _ = ‖s‖ * (‖c n‖ * (n : ℝ) ^ (-s.re - 1)) := by ring
    have h1 : Summable fun n : ℕ => (n : ℂ) * MellinKernels.w n s := by
      simpa [hS1] using summable_S_mul_w (b := 1) (K := 1) (fun n => by simp [hS1]) hs
    have h2 := hwb _ (by simp [Real.zero_rpow hβ0.ne']) (hsumH s.re (by linarith))
    have h3 := hwb _ (by simp [hT0]) (hsumT s.re (by linarith))
    have hsplit : ∀ n, S a n * MellinKernels.w n s = (n : ℂ) * MellinKernels.w n s +
        C * ((((n : ℝ) ^ β : ℝ) : ℂ) * MellinKernels.w n s) -
        ((T n : ℝ) : ℂ) * MellinKernels.w n s := by
      intro n
      rw [hSre n, hT]; push_cast; ring
    have hzeta : riemannZeta s = ∑' n : ℕ, (n : ℂ) * MellinKernels.w n s := by
      rw [← LSeries_one_eq_riemannZeta hs,
        LSeries_eq_tsum_S_mul_w (b := 1) (K := 1) (fun n => by simp [hS1]) hs
        (LSeriesSummable_of_nonneg_of_S_le (fun n => by simp) (K := 1) (fun n => by simp [hS1]) hs)]
      simp [hS1]
    rw [LSeries_eq_tsum_S_mul_w hSnorm hs (LSeriesSummable_of_nonneg_of_S_le ha hSnorm hs), tsum_congr hsplit, Summable.tsum_sub (h1.add (h2.mul_left (C : ℂ))) h3,
      Summable.tsum_add h1 (h2.mul_left (C : ℂ)), tsum_mul_left, ← hzeta, hZ₀ s hs1, hG, hH, hΦ]
    ring
  -- `E' + G E = 0` on `Re s > β`
  have hF : DifferentiableOn ℂ (fun s => deriv E s + G s * E s) {s | β < s.re} :=
    (hE.deriv hΩo).add (hGd.mul hE)
  have hF0 : Set.EqOn (fun s => deriv E s + G s * E s) 0 {s | β < s.re} := by
    refine (hF.analyticOnNhd hΩo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_re_gt β).isPreconnected (z₀ := 2) (by show β < (2 : ℂ).re; simp; linarith) ?_
    have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show 1 < (2 : ℂ).re by simp)] with s hs
    have h := hlog s hs
    rw [hLa s hs] at h
    show deriv E s + G s * E s = 0
    linear_combination h
  have hE2 : E 2 ≠ 0 := by
    have := hreal 2 (by linarith)
    simpa using this
  exact ne_zero_of_deriv_add_mul_eq_zero_halfPlane hE hGd (fun s hs => hF0 hs)
    (z₀ := 2) (by simp; linarith) hE2

end RiemannLab
