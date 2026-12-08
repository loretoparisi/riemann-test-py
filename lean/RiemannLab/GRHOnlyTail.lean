import RiemannLab.CutoffLawMult

/-!
# The cutoff laws under a tail hypothesis on the zeros

`xcutoff_law_mult` assumes `Σ_ρ Σ_j |zeroCoef χ ρ j| < ∞`. Here that hypothesis is replaced by the
named hypothesis `ZeroTailSmall χ K`: the zeros above height `T` carry at most `ε` of the
normalised weighted tail of `f_χ`, uniformly in `X ≥ 1`, for all large `T`. It involves only
finite zero sums (`zeroSumT`).

* `xcutoff_law_of_tailSmall`: `ZeroTailSmall χ K` (with GRH and multiplicities `≤ K`) gives the
  summability of `Σ_{mult ρ = K} |zeroCoef χ ρ (K-1)|²` and the x-side cutoff law, uniformly in
  `X ≥ 1`.
* `zeroTailSmall_of_summable`: the old hypothesis implies `ZeroTailSmall χ K`.

GRH alone does not give `ZeroTailSmall`: it needs `blowupConst χ K < ∞`, which is open (lower
bounds for `|L^{(K)}(ρ)|`); see `BlowupLower.lean` for what GRH alone gives.
-/

open Complex Filter Topology MeasureTheory Set
open scoped Nat

noncomputable section

namespace RiemannLab

/-! ### Normalised tails -/

/-- `h^{2K-1} X^{2h} ∫_{x > X} |f|² x^{1-2α} dx / e_{2K-2}(2h log X)`, `h = α - 3/4`. -/
def normTail (K : ℕ) (f : ℝ → ℂ) (α X : ℝ) : ℝ :=
  (α - 3 / 4) ^ (2 * K - 1) * X ^ (2 * (α - 3 / 4)) /
    expTrunc (2 * K - 2) (2 * (α - 3 / 4) * Real.log X) *
    ∫ x in Ioi X, ‖f x‖ ^ 2 * x ^ (1 - 2 * α)

lemma normTail_coef_nonneg (K : ℕ) {α X : ℝ} (hα : 3 / 4 < α) (hX : 1 ≤ X) :
    0 ≤ (α - 3 / 4) ^ (2 * K - 1) * X ^ (2 * (α - 3 / 4)) /
      expTrunc (2 * K - 2) (2 * (α - 3 / 4) * Real.log X) := by
  have hh : 0 < α - 3 / 4 := by linarith
  have hl : 0 ≤ 2 * (α - 3 / 4) * Real.log X := by
    have := Real.log_nonneg hX; positivity
  exact div_nonneg (mul_nonneg (pow_nonneg hh.le _) (Real.rpow_nonneg (by linarith) _))
    (expTrunc_pos _ hl).le

lemma normTail_nonneg (K : ℕ) (f : ℝ → ℂ) {α X : ℝ} (hα : 3 / 4 < α) (hX : 1 ≤ X) :
    0 ≤ normTail K f α X :=
  mul_nonneg (normTail_coef_nonneg K hα hX) (setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _))

lemma normTail_congr {K : ℕ} {f g : ℝ → ℂ} {α X : ℝ} (hX : 1 ≤ X)
    (h : ∀ x, 1 < x → ‖f x‖ = ‖g x‖) : normTail K f α X = normTail K g α X := by
  unfold normTail
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  show ‖f x‖ ^ 2 * x ^ (1 - 2 * α) = ‖g x‖ ^ 2 * x ^ (1 - 2 * α)
  rw [h x (lt_of_le_of_lt hX hx)]

lemma sq_norm_add_sub_le (a b : ℂ) {t : ℝ} (ht : 0 < t) :
    |‖a + b‖ ^ 2 - ‖a‖ ^ 2| ≤ t * ‖a‖ ^ 2 + (1 + 1 / t) * ‖b‖ ^ 2 := by
  set u := ‖a‖
  set v := ‖b‖
  set s := ‖a + b‖
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  have hs : 0 ≤ s := norm_nonneg _
  have h1 : s ≤ u + v := norm_add_le a b
  have h2 : u ≤ s + v := by
    have := norm_sub_le (a + b) b
    rwa [add_sub_cancel_right] at this
  have ht0 : t ≠ 0 := ht.ne'
  have hkey : 2 * u * v ≤ t * u ^ 2 + v ^ 2 / t := by
    have h0 : 0 ≤ (t * u - v) ^ 2 / t := by positivity
    have he : (t * u - v) ^ 2 / t = t * u ^ 2 + v ^ 2 / t - 2 * u * v := by
      field_simp
      ring
    linarith
  have hup : s ^ 2 - u ^ 2 ≤ 2 * u * v + v ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ u + v - s) (by linarith : 0 ≤ u + v + s)]
  have hlow : u ^ 2 - s ^ 2 ≤ 2 * u * v + v ^ 2 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ v - (u - s)) (by linarith : 0 ≤ u + s),
      mul_nonneg hv (by linarith : 0 ≤ 2 * u + v - (u + s))]
  have hvt : v ^ 2 / t = (1 / t) * v ^ 2 := by ring
  rw [abs_le]
  constructor <;> nlinarith

/-- `|‖f + g‖² - ‖f‖²| ≤ t ‖f‖² + (1 + 1/t) ‖g‖²`, integrated against `x^{1-2α}` on `x > X`. -/
lemma abs_integral_sq_add_sub_le {f g : ℝ → ℂ} {X α t : ℝ} (hX : 0 < X) (ht : 0 < t)
    (hfc : ContinuousOn f (Ioi X)) (hgc : ContinuousOn g (Ioi X))
    (hf : IntegrableOn (fun x => ‖f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X))
    (hg : IntegrableOn (fun x => ‖g x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X)) :
    IntegrableOn (fun x => ‖f x + g x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X) ∧
    |(∫ x in Ioi X, ‖f x + g x‖ ^ 2 * x ^ (1 - 2 * α)) - ∫ x in Ioi X, ‖f x‖ ^ 2 * x ^ (1 - 2 * α)|
      ≤ t * (∫ x in Ioi X, ‖f x‖ ^ 2 * x ^ (1 - 2 * α)) +
        (1 + 1 / t) * ∫ x in Ioi X, ‖g x‖ ^ 2 * x ^ (1 - 2 * α) := by
  have hw : ∀ x ∈ Ioi X, 0 ≤ x ^ (1 - 2 * α) := fun x hx =>
    Real.rpow_nonneg (le_of_lt (lt_trans hX hx)) _
  have hwc : ContinuousOn (fun x : ℝ => x ^ (1 - 2 * α)) (Ioi X) := fun x hx =>
    (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (lt_trans hX hx)))).continuousWithinAt
  have hfg : IntegrableOn (fun x => ‖f x + g x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X) := by
    refine ((hf.const_mul 2).add (hg.const_mul 2)).mono' ?_
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
    · exact ((((hfc.add hgc).norm).pow 2).mul hwc).aestronglyMeasurable measurableSet_Ioi
    · show ‖‖f x + g x‖ ^ 2 * x ^ (1 - 2 * α)‖ ≤
        2 * (‖f x‖ ^ 2 * x ^ (1 - 2 * α)) + 2 * (‖g x‖ ^ 2 * x ^ (1 - 2 * α))
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw x hx))]
      have h1 : ‖f x + g x‖ ^ 2 ≤ 2 * ‖f x‖ ^ 2 + 2 * ‖g x‖ ^ 2 := by
        nlinarith [norm_add_le (f x) (g x), norm_nonneg (f x + g x), norm_nonneg (f x),
          norm_nonneg (g x), sq_nonneg (‖f x‖ - ‖g x‖)]
      have := mul_le_mul_of_nonneg_right h1 (hw x hx)
      linarith
  refine ⟨hfg, ?_⟩
  rw [← integral_sub hfg hf]
  have hR : IntegrableOn (fun x => t * (‖f x‖ ^ 2 * x ^ (1 - 2 * α)) +
      (1 + 1 / t) * (‖g x‖ ^ 2 * x ^ (1 - 2 * α))) (Ioi X) :=
    (hf.const_mul t).add (hg.const_mul _)
  calc |∫ x in Ioi X, (‖f x + g x‖ ^ 2 * x ^ (1 - 2 * α) - ‖f x‖ ^ 2 * x ^ (1 - 2 * α))|
      ≤ ∫ x in Ioi X, |‖f x + g x‖ ^ 2 * x ^ (1 - 2 * α) - ‖f x‖ ^ 2 * x ^ (1 - 2 * α)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioi X, (t * (‖f x‖ ^ 2 * x ^ (1 - 2 * α)) +
          (1 + 1 / t) * (‖g x‖ ^ 2 * x ^ (1 - 2 * α))) := by
        refine setIntegral_mono_on (hfg.sub hf).abs hR measurableSet_Ioi fun x hx => ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg (hw x hx)]
        have := mul_le_mul_of_nonneg_right (sq_norm_add_sub_le (f x) (g x) ht) (hw x hx)
        linarith
    _ = _ := by
        rw [integral_add (hf.const_mul t) (hg.const_mul _), integral_const_mul,
          integral_const_mul]

/-- The perturbation bound for `normTail`. -/
lemma abs_normTail_add_sub_le {K : ℕ} {f g : ℝ → ℂ} {α X t : ℝ} (hα : 3 / 4 < α) (hX : 1 ≤ X)
    (ht : 0 < t) (hfc : ContinuousOn f (Ioi X)) (hgc : ContinuousOn g (Ioi X))
    (hf : IntegrableOn (fun x => ‖f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X))
    (hg : IntegrableOn (fun x => ‖g x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X)) :
    |normTail K (fun x => f x + g x) α X - normTail K f α X| ≤
      t * normTail K f α X + (1 + 1 / t) * normTail K g α X := by
  obtain ⟨-, hb⟩ := abs_integral_sq_add_sub_le (lt_of_lt_of_le one_pos hX) ht hfc hgc hf hg
  have hA := normTail_coef_nonneg K hα hX
  unfold normTail
  rw [← mul_sub, abs_mul, abs_of_nonneg hA]
  calc _ ≤ _ := mul_le_mul_of_nonneg_left hb hA
    _ = _ := by ring

/-! ### Truncated zero sums -/

variable {N : ℕ} [NeZero N]

/-- The zero sum truncated at height `T`: `Σ_{|Im ρ| ≤ T} zeroTerm χ ρ x` (a finite sum). -/
def zeroSumT (χ : DirichletCharacter ℂ N) (T x : ℝ) : ℂ :=
  ∑' ρ : zeros χ, if |(ρ : ℂ).im| ≤ T then zeroTerm χ ρ x else 0

/-- **Named hypothesis.** The zeros above height `T` carry at most `ε` of the normalised weighted
tail of `f_χ`, uniformly in `X ≥ 1`, for all large `T`. -/
def ZeroTailSmall (χ : DirichletCharacter ℂ N) (K : ℕ) : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), ∀ X : ℝ, 1 ≤ X →
    normTail K (fun x => fM χ x - zeroSumT χ T x) α X ≤ ε

/-- All zero coefficients, indexed by `(ρ, j)`, `j < K`. -/
def zcAll (χ : DirichletCharacter ℂ N) (K : ℕ) (a : zeros χ × Fin K) : ℂ :=
  if (a.2 : ℕ) < mult χ a.1 then zeroCoef χ a.1 a.2 else 0

/-- The zero coefficients with `|Im ρ| ≤ T`. -/
def zcT (χ : DirichletCharacter ℂ N) (K : ℕ) (T : ℝ) (a : zeros χ × Fin K) : ℂ :=
  if |((a.1 : ℂ)).im| ≤ T then zcAll χ K a else 0

/-- The zero coefficients with `|Im ρ| > T`. -/
def zcR (χ : DirichletCharacter ℂ N) (K : ℕ) (T : ℝ) (a : zeros χ × Fin K) : ℂ :=
  if |((a.1 : ℂ)).im| ≤ T then 0 else zcAll χ K a

/-- The exponents `-(1-ρ)/2`. -/
def zs (χ : DirichletCharacter ℂ N) (K : ℕ) (a : zeros χ × Fin K) : ℂ := -((1 - (a.1 : ℂ)) / 2)

/-- The powers of `log x`. -/
def zn (χ : DirichletCharacter ℂ N) (K : ℕ) (a : zeros χ × Fin K) : ℕ := a.2

lemma zs_re (χ : DirichletCharacter ℂ N) (hGRH : GRH χ) (K : ℕ) (a : zeros χ × Fin K) :
    (zs χ K a).re = -1 / 4 := by
  have h := hGRH (a.1 : ℂ) a.1.2.1 a.1.2.2.1 a.1.2.2.2
  simp [zs, h]
  norm_num

lemma zn_lt (χ : DirichletCharacter ℂ N) (K : ℕ) (a : zeros χ × Fin K) : zn χ K a < K :=
  a.2.isLt

lemma zs_zn_injective (χ : DirichletCharacter ℂ N) (K : ℕ) :
    Function.Injective fun a : zeros χ × Fin K => (zs χ K a, zn χ K a) := by
  intro a b h
  simp only [zs, zn, Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext (by linear_combination 2 * h.1)) (Fin.ext h.2)

lemma zcAll_eq_add (χ : DirichletCharacter ℂ N) (K : ℕ) (T : ℝ) (a : zeros χ × Fin K) :
    zcAll χ K a = zcT χ K T a + zcR χ K T a := by
  unfold zcT zcR
  split_ifs <;> simp

lemma norm_zcT_le (χ : DirichletCharacter ℂ N) (K : ℕ) (T : ℝ) (a : zeros χ × Fin K) :
    ‖zcT χ K T a‖ ≤ ‖zcAll χ K a‖ := by
  unfold zcT; split_ifs <;> simp

lemma norm_zcR_le (χ : DirichletCharacter ℂ N) (K : ℕ) (T : ℝ) (a : zeros χ × Fin K) :
    ‖zcR χ K T a‖ ≤ ‖zcAll χ K a‖ := by
  unfold zcR; split_ifs <;> simp

lemma norm_zcT_add_norm_zcR (χ : DirichletCharacter ℂ N) (K : ℕ) (T : ℝ) (a : zeros χ × Fin K) :
    ‖zcT χ K T a‖ + ‖zcR χ K T a‖ = ‖zcAll χ K a‖ := by
  unfold zcT zcR; split_ifs <;> simp

/-- The zeros with `|Im ρ| ≤ T` form a finite set. -/
lemma finite_zerosLE (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (T : ℝ) :
    {ρ : zeros χ | |(ρ : ℂ).im| ≤ T}.Finite := by
  refine ((finite_zeros_band χ hχ (-T) T).preimage Subtype.val_injective.injOn).subset ?_
  intro ρ hρ
  exact ⟨ρ.2, (abs_le.mp hρ).1, (abs_le.mp hρ).2⟩

lemma zcT_eq_zero_of_not_mem (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (K : ℕ) (T : ℝ)
    (a : zeros χ × Fin K) (ha : a ∉ (finite_zerosLE χ hχ T).toFinset ×ˢ Finset.univ) :
    zcT χ K T a = 0 := by
  have hT : ¬ |((a.1 : ℂ)).im| ≤ T := by
    intro h
    apply ha
    rw [Finset.mem_product, Set.Finite.mem_toFinset]
    exact ⟨h, Finset.mem_univ _⟩
  simp [zcT, hT]

lemma summable_zcT (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (K : ℕ) (T : ℝ) :
    Summable fun a => ‖zcT χ K T a‖ :=
  summable_of_ne_finset_zero (s := (finite_zerosLE χ hχ T).toFinset ×ˢ Finset.univ)
    fun a ha => by rw [zcT_eq_zero_of_not_mem χ hχ K T a ha, norm_zero]

/-- On `x > 1`, the truncated zero sum is the `PsumL` of the truncated coefficients. -/
lemma zeroSumT_eq_PsumL (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {K : ℕ}
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) (T : ℝ) {x : ℝ} (hx : 1 < x) :
    zeroSumT χ T x = PsumL (zcT χ K T) (zs χ K) (zn χ K) x := by
  have hc := summable_zcT χ hχ K T
  have hsum := (summable_PsumL_norm hc (zs_re χ hGRH K) (zn_lt χ K) hx).of_norm
  rw [PsumL, hsum.tsum_prod, zeroSumT]
  refine tsum_congr fun ρ => ?_
  rw [tsum_fintype]
  by_cases hT : |(ρ : ℂ).im| ≤ T
  · rw [if_pos hT, zeroTerm, Finset.sum_mul,
      ← sum_fin_ite (hK _ ρ.2) (fun j => zeroCoef χ ρ j * (Real.log x : ℂ) ^ j *
        (x : ℂ) ^ (-((1 - (ρ : ℂ)) / 2)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [zcT, zcAll, zs, zn, hT, ite_true]
    split_ifs <;> ring
  · rw [if_neg hT]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [zcT, hT]

/-- The `(ρ, K-1)` square weights. -/
def zsq (χ : DirichletCharacter ℂ N) (K : ℕ) (c : zeros χ × Fin K → ℂ) (a : zeros χ × Fin K) : ℝ :=
  if zn χ K a = K - 1 then ‖c a‖ ^ 2 else 0

lemma zsq_nonneg (χ : DirichletCharacter ℂ N) (K : ℕ) (c : zeros χ × Fin K → ℂ)
    (a : zeros χ × Fin K) : 0 ≤ zsq χ K c a := by
  unfold zsq; split_ifs <;> positivity

lemma zsq_zcT (χ : DirichletCharacter ℂ N) (K : ℕ) (T : ℝ) (a : zeros χ × Fin K) :
    zsq χ K (zcT χ K T) a = if |((a.1 : ℂ)).im| ≤ T then zsq χ K (zcAll χ K) a else 0 := by
  unfold zsq zcT
  split_ifs <;> simp

/-- The fibre of `zsq (zcAll)` over `ρ` is the summand of `blowupConst`. -/
lemma tsum_zsq_fiber (χ : DirichletCharacter ℂ N) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) (ρ : zeros χ) :
    ∑' y : Fin K, zsq χ K (zcAll χ K) (ρ, y) =
      if mult χ ρ = K then ‖zeroCoef χ ρ (K - 1)‖ ^ 2 else 0 := by
  rw [tsum_fintype, Fintype.sum_eq_single (⟨K - 1, by omega⟩ : Fin K)]
  · simp only [zsq, zn, zcAll, ite_true]
    have hiff : K - 1 < mult χ ρ ↔ mult χ ρ = K := by
      have := hK _ ρ.2; omega
    by_cases hm : mult χ ρ = K
    · simp only [eq_true (hiff.mpr hm), eq_true hm, ite_true]
    · simp only [eq_false fun h => hm (hiff.mp h), eq_false hm, ite_false, norm_zero]
      norm_num
  · intro y hy
    have : (y : ℕ) ≠ K - 1 := fun h => hy (Fin.ext h)
    simp only [zsq, zn, this, ite_false]

lemma blowupConst_eq_zsq (χ : DirichletCharacter ℂ N) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) (hsum : Summable (zsq χ K (zcAll χ K))) :
    blowupConst χ K = topConst K * ∑' a, zsq χ K (zcAll χ K) a := by
  rw [blowupConst, hsum.tsum_prod]
  congr 1
  exact tsum_congr fun ρ => (tsum_zsq_fiber χ hK1 hK ρ).symm

lemma summable_blowup_of_zsq (χ : DirichletCharacter ℂ N) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) (hsum : Summable (zsq χ K (zcAll χ K))) :
    Summable fun ρ : zeros χ => if mult χ ρ = K then ‖zeroCoef χ ρ (K - 1)‖ ^ 2 else 0 :=
  hsum.prod.congr fun ρ => tsum_zsq_fiber χ hK1 hK ρ

end RiemannLab
