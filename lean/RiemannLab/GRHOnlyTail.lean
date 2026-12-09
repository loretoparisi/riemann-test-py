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

/-- `ZeroTailSmall` with `X` restricted to a set `S` (`S = Ici 1` is `ZeroTailSmall`,
`S = {1}` is the Mellin-side version). -/
def ZeroTailSmallOn (χ : DirichletCharacter ℂ N) (K : ℕ) (S : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), ∀ X ∈ S,
    normTail K (fun x => fM χ x - zeroSumT χ T x) α X ≤ ε

lemma ZeroTailSmall.on (χ : DirichletCharacter ℂ N) {K : ℕ} (h : ZeroTailSmall χ K) :
    ZeroTailSmallOn χ K (Ici 1) := fun ε hε =>
  (h ε hε).imp fun _ hT T hT' => (hT T hT').mono fun _ hα X hX => hα X hX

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
  · simp only [hT, ite_true]
    rw [zeroTerm, Finset.sum_mul,
      ← sum_fin_ite (hK _ ρ.2) (fun j => zeroCoef χ ρ j * (Real.log x : ℂ) ^ j *
        (x : ℂ) ^ (-((1 - (ρ : ℂ)) / 2)))]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [zcT, zcAll, zs, zn, hT, ite_true]
    split_ifs <;> ring
  · simp only [hT, ite_false]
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

lemma summable_zsq_zcT (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (K : ℕ) (T : ℝ) :
    Summable (zsq χ K (zcT χ K T)) :=
  summable_of_ne_finset_zero (s := (finite_zerosLE χ hχ T).toFinset ×ˢ Finset.univ)
    fun a ha => by simp [zsq, zcT_eq_zero_of_not_mem χ hχ K T a ha]

lemma normTail_add_le_two {K : ℕ} {f g : ℝ → ℂ} {α X : ℝ} (hα : 3 / 4 < α) (hX : 1 ≤ X)
    (hfc : ContinuousOn f (Ioi X)) (hgc : ContinuousOn g (Ioi X))
    (hf : IntegrableOn (fun x => ‖f x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X))
    (hg : IntegrableOn (fun x => ‖g x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X)) :
    normTail K (fun x => f x + g x) α X ≤ 2 * normTail K f α X + 2 * normTail K g α X := by
  have h := abs_normTail_add_sub_le (K := K) hα hX one_pos hfc hgc hf hg
  linarith [(abs_le.mp h).2]

/-- The data on `x > X` used by the laws: continuity and integrability of `f_χ`, `P_T` and
`f_χ - P_T`, for `α ∈ (3/4, 1)`. -/
lemma tail_data (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) (K : ℕ) (T : ℝ)
    {α X : ℝ} (hα : α ∈ Ioo (3 / 4 : ℝ) 1) (hX : 1 ≤ X) :
    ContinuousOn (fM χ) (Ioi X) ∧
    ContinuousOn (PsumL (zcT χ K T) (zs χ K) (zn χ K)) (Ioi X) ∧
    IntegrableOn (fun x => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X) ∧
    IntegrableOn (fun x => ‖PsumL (zcT χ K T) (zs χ K) (zn χ K) x‖ ^ 2 * x ^ (1 - 2 * α))
      (Ioi X) ∧
    IntegrableOn (fun x => ‖fM χ x - PsumL (zcT χ K T) (zs χ K) (zn χ K) x‖ ^ 2 *
      x ^ (1 - 2 * α)) (Ioi X) := by
  have hc := summable_zcT χ hχ K T
  have h1 : ContinuousOn (fM χ) (Ioi X) :=
    (continuousOn_fM χ).mono (Ioi_subset_Ioi (by linarith))
  have h2 : ContinuousOn (PsumL (zcT χ K T) (zs χ K) (zn χ K)) (Ioi X) :=
    (continuousOn_PsumL hc (zs_re χ hGRH K) (zn_lt χ K)).mono (Ioi_subset_Ioi hX)
  have h3 : IntegrableOn (fun x => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X) :=
    (integrableOn_fM_of_GRH χ hχ hGRH hα).mono_set (Ioi_subset_Ioi (by linarith))
  have h4 : IntegrableOn (fun x => ‖PsumL (zcT χ K T) (zs χ K) (zn χ K) x‖ ^ 2 *
      x ^ (1 - 2 * α)) (Ioi X) :=
    (integrableOn_PsumL_sq hc (zs_re χ hGRH K) (zn_lt χ K) hα.1).mono_set (Ioi_subset_Ioi hX)
  have h4' : IntegrableOn (fun x => ‖-PsumL (zcT χ K T) (zs χ K) (zn χ K) x‖ ^ 2 *
      x ^ (1 - 2 * α)) (Ioi X) := by
    simpa only [norm_neg] using h4
  have h5 := (abs_integral_sq_add_sub_le (lt_of_lt_of_le one_pos hX) one_pos h1 h2.neg h3 h4').1
  refine ⟨h1, h2, h3, h4, ?_⟩
  simpa only [Pi.neg_apply, ← sub_eq_add_neg] using h5

/-- **The x-side cutoff law under `ZeroTailSmallOn S`.** Under GRH, multiplicities `≤ K` and
`ZeroTailSmallOn χ K S` for a set `S ⊆ [1, ∞)` containing `1`:
`Σ_{mult ρ = K} |zeroCoef χ ρ (K-1)|²` converges, and `normTail K f_χ α X → blowupConst χ K` as
`α ↓ 3/4`, uniformly in `X ∈ S`. -/
theorem xcutoff_law_of_tailSmallOn (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) {S : Set ℝ} (hS1 : (1 : ℝ) ∈ S)
    (hS : S ⊆ Ici 1) (htail : ZeroTailSmallOn χ K S) :
    (Summable fun ρ : zeros χ => if mult χ ρ = K then ‖zeroCoef χ ρ (K - 1)‖ ^ 2 else 0) ∧
    TendstoUniformlyOn (fun α X : ℝ => normTail K (fM χ) α X) (fun _ => blowupConst χ K)
      (𝓝[>] (3 / 4)) S := by
  classical
  have : Countable (zeros χ) := (countable_zeros χ hχ).to_subtype
  have hs := zs_re χ hGRH K
  have hn := zn_lt χ K
  have hinj := zs_zn_injective χ K
  set P : ℝ → ℝ → ℂ := fun T => PsumL (zcT χ K T) (zs χ K) (zn χ K) with hP
  set BT : ℝ → ℝ := fun T => topConst K * ∑' a, zsq χ K (zcT χ K T) a with hBT
  set E : ℝ → ℝ → ℝ := fun T => meanErrL K (zcT χ K T) (zs χ K) (zn χ K) with hE
  have htop : 0 < topConst K := by rw [topConst]; positivity
  have hBT0 : ∀ T, 0 ≤ BT T := fun T =>
    mul_nonneg htop.le (tsum_nonneg fun a => zsq_nonneg χ K _ a)
  -- mean value for each truncation
  have hA : ∀ T α, 3 / 4 < α → α ≤ 5 / 4 → ∀ X, 1 ≤ X → |normTail K (P T) α X - BT T| ≤ E T α :=
    fun T α hα hα1 X hX => abs_tailL_sub_le hK1 (summable_zcT χ hχ K T) hs hn hα hα1 hX
  have hEt : ∀ T, Tendsto (E T) (𝓝[>] (3 / 4)) (𝓝 0) := fun T =>
    tendsto_meanErrL hK1 (summable_zcT χ hχ K T) hs hn hinj
  -- the hypothesis in terms of `P T`
  have htail' : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), ∀ X ∈ S,
      normTail K (fun x => fM χ x - P T x) α X ≤ ε := by
    intro ε hε
    obtain ⟨T₀, hT₀⟩ := htail ε hε
    refine ⟨T₀, fun T hT => ?_⟩
    filter_upwards [hT₀ T hT] with α hα X hX
    rw [normTail_congr (hS hX) (f := fun x => fM χ x - P T x) (g := fun x => fM χ x - zeroSumT χ T x)
      fun x hx => by rw [zeroSumT_eq_PsumL χ hχ hGRH hK T hx]]
    exact hα X hX
  have hIoo : ∀ᶠ α in 𝓝[>] (3 / 4 : ℝ), α ∈ Ioo (3 / 4 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  -- the comparisons
  have hcmp1 : ∀ T α, α ∈ Ioo (3 / 4 : ℝ) 1 → ∀ X, 1 ≤ X →
      normTail K (P T) α X ≤ 2 * normTail K (fM χ) α X +
        2 * normTail K (fun x => fM χ x - P T x) α X := by
    intro T α hα X hX
    obtain ⟨h1, h2, h3, h4, h5⟩ := tail_data χ hχ hGRH K T hα hX
    have h5' : IntegrableOn (fun x => ‖-(fM χ x - P T x)‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi X) := by
      simpa only [norm_neg] using h5
    have hb := normTail_add_le_two (K := K) (f := fM χ) (g := fun x => -(fM χ x - P T x))
      hα.1 hX h1 (h1.sub h2).neg h3 h5'
    have he1 : normTail K (fun x => fM χ x + -(fM χ x - P T x)) α X = normTail K (P T) α X :=
      normTail_congr hX fun x _ => by congr 1; ring
    have he2 : normTail K (fun x => -(fM χ x - P T x)) α X =
        normTail K (fun x => fM χ x - P T x) α X :=
      normTail_congr hX fun x _ => norm_neg _
    rw [he1, he2] at hb
    exact hb
  have hcmp2 : ∀ T α, α ∈ Ioo (3 / 4 : ℝ) 1 → ∀ X, 1 ≤ X → ∀ t, 0 < t →
      |normTail K (fM χ) α X - normTail K (P T) α X| ≤
        t * normTail K (P T) α X + (1 + 1 / t) * normTail K (fun x => fM χ x - P T x) α X := by
    intro T α hα X hX t ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := tail_data χ hχ hGRH K T hα hX
    have hb := abs_normTail_add_sub_le (K := K) (f := P T) (g := fun x => fM χ x - P T x)
      hα.1 hX ht h2 (h1.sub h2) h4 h5
    have he : normTail K (fun x => P T x + (fM χ x - P T x)) α X = normTail K (fM χ) α X :=
      normTail_congr hX fun x _ => by congr 1; ring
    rwa [he] at hb
  -- limits of the truncations at `X = 1`
  have hlimT : ∀ T, Tendsto (fun α => normTail K (P T) α 1) (𝓝[>] (3 / 4)) (𝓝 (BT T)) := by
    intro T
    have h0 : Tendsto (fun α => normTail K (P T) α 1 - BT T) (𝓝[>] (3 / 4)) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (hEt T)
      filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 5 / 4)]
        with α hα hα1
      rw [Real.norm_eq_abs]
      exact hA T α hα hα1.2 1 le_rfl
    simpa using h0.add_const (BT T)
  -- Step 1: the truncated constants are bounded
  obtain ⟨T₀, hT₀⟩ := htail' 1 one_pos
  set Mb := 4 * BT T₀ + 6 with hMb
  have hbound : ∀ T ≥ T₀, BT T ≤ Mb := by
    intro T hT
    refine le_of_tendsto_of_tendsto (hlimT T) (((hlimT T₀).const_mul 4).add_const 6) ?_
    filter_upwards [hIoo, hT₀ T hT, hT₀ T₀ le_rfl] with α hα hd hd0
    have e1 := hcmp1 T α hα 1 le_rfl
    have e2 := hcmp2 T₀ α hα 1 le_rfl 1 one_pos
    have d1 := hd 1 hS1
    have d0 := hd0 1 hS1
    have p0 := normTail_nonneg K (P T₀) hα.1 le_rfl
    have := (abs_le.mp e2).2
    norm_num at this
    linarith
  -- Step 2: summability
  have hfin : ∀ (u : Finset (zeros χ × Fin K)) (T : ℝ), (∀ a ∈ u, |((a.1 : ℂ)).im| ≤ T) →
      ∑ a ∈ u, zsq χ K (zcAll χ K) a ≤ ∑' a, zsq χ K (zcT χ K T) a := by
    intro u T hu
    calc ∑ a ∈ u, zsq χ K (zcAll χ K) a = ∑ a ∈ u, zsq χ K (zcT χ K T) a :=
          Finset.sum_congr rfl fun a ha => by rw [zsq_zcT]; simp only [eq_true (hu a ha), ite_true]
      _ ≤ ∑' a, zsq χ K (zcT χ K T) a :=
          Summable.sum_le_tsum u (fun a _ => zsq_nonneg χ K _ a) (summable_zsq_zcT χ hχ K T)
  have hcover : ∀ u : Finset (zeros χ × Fin K), ∀ a ∈ u,
      |((a.1 : ℂ)).im| ≤ ∑ b ∈ u, |((b.1 : ℂ)).im| := fun u a ha =>
    Finset.single_le_sum (f := fun b : zeros χ × Fin K => |((b.1 : ℂ)).im|)
      (fun b _ => abs_nonneg _) ha
  have hsum : Summable (zsq χ K (zcAll χ K)) := by
    refine summable_of_sum_le (c := Mb / topConst K) (fun a => zsq_nonneg χ K _ a) fun u => ?_
    set T := max T₀ (∑ b ∈ u, |((b.1 : ℂ)).im|)
    have h1 := hfin u T fun a ha => (hcover u a ha).trans (le_max_right _ _)
    have h2 := hbound T (le_max_left _ _)
    rw [le_div_iff₀ htop]
    have : (∑' a, zsq χ K (zcT χ K T) a) * topConst K ≤ Mb := by
      have := h2; simp only [hBT] at this; linarith
    nlinarith
  refine ⟨summable_blowup_of_zsq χ hK1 hK hsum, ?_⟩
  -- Step 3: the truncated constants approach `blowupConst`
  set B := blowupConst χ K with hB
  have hBeq : B = topConst K * ∑' a, zsq χ K (zcAll χ K) a := blowupConst_eq_zsq χ hK1 hK hsum
  have hBTle : ∀ T, BT T ≤ B := by
    intro T
    rw [hBeq]
    refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun a => ?_)
      (summable_zsq_zcT χ hχ K T) hsum) htop.le
    rw [zsq_zcT]
    split_ifs
    · exact le_rfl
    · exact zsq_nonneg χ K _ a
  have hBTclose : ∀ η > 0, ∃ T₁ : ℝ, ∀ T ≥ T₁, B - BT T ≤ η := by
    intro η hη
    have hlim := hsum.hasSum
    have hev := hlim.eventually (Metric.ball_mem_nhds _ (div_pos hη htop))
    obtain ⟨u, hu⟩ := hev.exists
    refine ⟨∑ b ∈ u, |((b.1 : ℂ)).im|, fun T hT => ?_⟩
    have h1 := hfin u T fun a ha => (hcover u a ha).trans hT
    rw [Real.dist_eq, abs_lt] at hu
    rw [hBeq]
    simp only [hBT]
    have : (∑' a, zsq χ K (zcAll χ K) a) - ∑' a, zsq χ K (zcT χ K T) a ≤ η / topConst K := by
      linarith [hu.1]
    have h3 := mul_le_mul_of_nonneg_left this htop.le
    rw [mul_div_cancel₀ η htop.ne'] at h3
    linarith
  -- Step 4: the uniform estimate
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set t := ε / (4 * (Mb + 2)) with ht
  have hMb : 0 < Mb + 2 := by have := hBT0 T₀; linarith
  have ht0 : 0 < t := by positivity
  set η := min 1 (min (ε / 8) (ε / (4 * (1 + 1 / t)))) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ ε / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ ε / (4 * (1 + 1 / t)) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨T₂, hT₂⟩ := htail' η hη0
  obtain ⟨T₁, hT₁⟩ := hBTclose η hη0
  set T := max (max T₀ T₁) T₂
  have hTM : BT T ≤ Mb := hbound T ((le_max_left _ _).trans (le_max_left _ _))
  have hTB : B - BT T ≤ η := hT₁ T ((le_max_right _ _).trans (le_max_left _ _))
  have hTB' : BT T ≤ B := hBTle T
  filter_upwards [hIoo, hT₂ T (le_max_right _ _),
    (hEt T).eventually (gt_mem_nhds hη0)] with α hα hd hEα X hX
  have hX1 : (1 : ℝ) ≤ X := hS hX
  have hm := hA T α hα.1 (by linarith [hα.2]) X hX1
  have hc := hcmp2 T α hα X hX1 t ht0
  have hdX := hd X hX
  have hp : normTail K (P T) α X ≤ Mb + 1 := by linarith [(abs_le.mp hm).2]
  have hp0 := normTail_nonneg K (P T) hα.1 hX1
  have hc1 : t * normTail K (P T) α X ≤ ε / 4 := by
    calc t * normTail K (P T) α X ≤ t * (Mb + 2) := by
          exact mul_le_mul_of_nonneg_left (by linarith) ht0.le
      _ = ε / 4 := by rw [ht]; field_simp
  have hc2 : (1 + 1 / t) * normTail K (fun x => fM χ x - P T x) α X ≤ ε / 4 := by
    have h1t : 0 < 1 + 1 / t := by positivity
    calc (1 + 1 / t) * normTail K (fun x => fM χ x - P T x) α X ≤ (1 + 1 / t) * η :=
          mul_le_mul_of_nonneg_left hdX h1t.le
      _ ≤ (1 + 1 / t) * (ε / (4 * (1 + 1 / t))) := mul_le_mul_of_nonneg_left hη3 h1t.le
      _ = ε / 4 := by field_simp
  rw [Real.dist_eq, abs_sub_comm]
  calc |normTail K (fM χ) α X - B|
      ≤ |normTail K (fM χ) α X - normTail K (P T) α X| + |normTail K (P T) α X - BT T| +
          |BT T - B| := by
        have := abs_sub_le (normTail K (fM χ) α X) (normTail K (P T) α X) B
        have := abs_sub_le (normTail K (P T) α X) (BT T) B
        linarith
    _ < ε := by
        rw [abs_of_nonpos (by linarith : BT T - B ≤ 0)]
        linarith

/-- **The x-side cutoff law under `ZeroTailSmall`.** Under GRH, multiplicities `≤ K` and
`ZeroTailSmall χ K`: `Σ_{mult ρ = K} |zeroCoef χ ρ (K-1)|²` converges, and
`(α − 3/4)^{2K-1} X^{2h} ∫_{x > X} |f_χ|² x^{1-2α} dx / e_{2K-2}(2h log X) → blowupConst χ K`
as `α ↓ 3/4`, uniformly in `X ≥ 1`. -/
theorem xcutoff_law_of_tailSmall (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ)
    {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) (htail : ZeroTailSmall χ K) :
    (Summable fun ρ : zeros χ => if mult χ ρ = K then ‖zeroCoef χ ρ (K - 1)‖ ^ 2 else 0) ∧
    TendstoUniformlyOn (fun α X : ℝ => normTail K (fM χ) α X) (fun _ => blowupConst χ K)
      (𝓝[>] (3 / 4)) (Ici 1) :=
  xcutoff_law_of_tailSmallOn χ hχ hGRH hK1 hK (mem_Ici.mpr le_rfl) subset_rfl (htail.on χ)

/-! ### `ZeroTailSmall` from absolute summability of the coefficients -/

lemma meanErrL_le_sq {κ : Type*} [Countable κ] {c s : κ → ℂ} {n : κ → ℕ} {K : ℕ}
    (hc : Summable fun a => ‖c a‖) (hs : ∀ a, (s a).re = -1 / 4) (hn : ∀ a, n a < K)
    {α : ℝ} (hα : 3 / 4 < α) (hα1 : α ≤ 5 / 4) :
    meanErrL K c s n α ≤ ((2 * K) ! : ℝ) * (∑' a, ‖c a‖) ^ 2 := by
  have hc' : Summable fun a => ‖‖c a‖‖ := by simpa only [norm_norm] using hc
  have hcc : Summable fun p : κ × κ => ‖c p.1‖ * ‖c p.2‖ :=
    summable_mul_of_summable_norm (f := fun a => ‖c a‖) (g := fun a => ‖c a‖) hc' hc'
  have hE0 : ∀ p, 0 ≤ EbdT K s n α p := fun p => EbdT_nonneg hs hα p
  have hle : ∀ p : κ × κ, ‖c p.1‖ * ‖c p.2‖ * EbdT K s n α p ≤
      ((2 * K) ! : ℝ) * (‖c p.1‖ * ‖c p.2‖) := fun p => by
    rw [mul_comm ((2 * K) ! : ℝ)]
    exact mul_le_mul_of_nonneg_left (EbdT_le hs hn hα hα1 p)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsumE : Summable fun p : κ × κ => ‖c p.1‖ * ‖c p.2‖ * EbdT K s n α p :=
    Summable.of_nonneg_of_le
      (fun p => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hE0 p)) hle
      (hcc.mul_left _)
  have hprod : (∑' a, ‖c a‖) * (∑' a, ‖c a‖) = ∑' p : κ × κ, ‖c p.1‖ * ‖c p.2‖ :=
    tsum_mul_tsum_of_summable_norm hc' hc'
  rw [meanErrL, sq, hprod, ← tsum_mul_left]
  exact hsumE.tsum_le_tsum hle (hcc.mul_left _)

lemma tsum_sqTop_le {κ : Type*} {c : κ → ℂ} {n : κ → ℕ} {K : ℕ}
    (hc : Summable fun a => ‖c a‖) :
    (∑' a, if n a = K - 1 then ‖c a‖ ^ 2 else 0) ≤ (∑' a, ‖c a‖) ^ 2 := by
  have hle : ∀ a, (if n a = K - 1 then ‖c a‖ ^ 2 else 0) ≤ (∑' b, ‖c b‖) * ‖c a‖ := by
    intro a
    split_ifs
    · rw [sq]
      exact mul_le_mul_of_nonneg_right (hc.le_tsum a (fun _ _ => norm_nonneg _)) (norm_nonneg _)
    · exact mul_nonneg (tsum_nonneg fun _ => norm_nonneg _) (norm_nonneg _)
  have hsq : Summable fun a => if n a = K - 1 then ‖c a‖ ^ 2 else 0 :=
    Summable.of_nonneg_of_le (fun a => by split_ifs <;> positivity) hle (hc.mul_left _)
  calc _ ≤ ∑' a, (∑' b, ‖c b‖) * ‖c a‖ := hsq.tsum_le_tsum hle (hc.mul_left _)
    _ = _ := by rw [tsum_mul_left, sq]

/-- A crude uniform bound on the normalised tail of a log-weighted almost periodic sum:
`normTail ≤ (topConst K + (2K)!) (Σ |c_a|)²` for `α ∈ (3/4, 5/4]`, `X ≥ 1`. -/
lemma normTail_PsumL_le {κ : Type*} [Countable κ] {c s : κ → ℂ} {n : κ → ℕ} {K : ℕ}
    (hK : 1 ≤ K) (hc : Summable fun a => ‖c a‖) (hs : ∀ a, (s a).re = -1 / 4)
    (hn : ∀ a, n a < K) {α : ℝ} (hα : 3 / 4 < α) (hα1 : α ≤ 5 / 4) {X : ℝ} (hX : 1 ≤ X) :
    normTail K (PsumL c s n) α X ≤ (topConst K + ((2 * K) ! : ℝ)) * (∑' a, ‖c a‖) ^ 2 := by
  have h := (abs_le.mp (abs_tailL_sub_le hK hc hs hn hα hα1 hX)).2
  have h1 := tsum_sqTop_le (n := n) (K := K) hc
  have h2 := meanErrL_le_sq hc hs hn hα hα1
  have htop : 0 ≤ topConst K := by rw [topConst]; positivity
  have h3 := mul_le_mul_of_nonneg_left h1 htop
  rw [add_mul]
  unfold normTail
  linarith

lemma summable_zcAll (χ : DirichletCharacter ℂ N) {K : ℕ} (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (habsM : Summable fun ρ : zeros χ => ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) :
    Summable fun a => ‖zcAll χ K a‖ := by
  classical
  have hnorm : ∀ ρ : zeros χ, ∑' y : Fin K, ‖zcAll χ K (ρ, y)‖ =
      ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖ := by
    intro ρ
    rw [tsum_fintype, ← sum_fin_ite (hK _ ρ.2) (fun j => ‖zeroCoef χ ρ j‖)]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [zcAll]
    split_ifs <;> simp
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    ⟨fun ρ => Summable.of_finite, ?_⟩
  simp_rw [hnorm]
  exact habsM

lemma tendsto_tsum_norm_zcR (χ : DirichletCharacter ℂ N) (K : ℕ)
    (hc : Summable fun a => ‖zcAll χ K a‖) :
    Tendsto (fun T : ℝ => ∑' a, ‖zcR χ K T a‖) atTop (𝓝 0) := by
  have hpt : ∀ a, Tendsto (fun T : ℝ => ‖zcR χ K T a‖) atTop (𝓝 0) := by
    intro a
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |((a.1 : ℂ)).im|] with T hT
    simp [zcR, hT]
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℝ))
    (bound := fun a => ‖zcAll χ K a‖) (f := fun T a => ‖zcR χ K T a‖) (g := fun _ => (0:ℝ))
    hc hpt (Eventually.of_forall fun T a => by rw [norm_norm]; exact norm_zcR_le χ K T a)
  simpa only [tsum_zero] using h

lemma PsumL_zcAll_eq (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hGRH : GRH χ) {K : ℕ}
    (hc : Summable fun a => ‖zcAll χ K a‖) (T : ℝ) {x : ℝ} (hx : 1 < x) :
    PsumL (zcAll χ K) (zs χ K) (zn χ K) x =
      PsumL (zcT χ K T) (zs χ K) (zn χ K) x + PsumL (zcR χ K T) (zs χ K) (zn χ K) x := by
  have hR : Summable fun a => ‖zcR χ K T a‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_zcR_le χ K T) hc
  have h1 := (summable_PsumL_norm (summable_zcT χ hχ K T) (zs_re χ hGRH K) (zn_lt χ K) hx).of_norm
  have h2 := (summable_PsumL_norm hR (zs_re χ hGRH K) (zn_lt χ K) hx).of_norm
  rw [PsumL, PsumL, PsumL, ← h1.tsum_add h2]
  refine tsum_congr fun a => ?_
  rw [zcAll_eq_add χ K T a, add_mul]

lemma zeroSum_eq_PsumL_zcAll (χ : DirichletCharacter ℂ N) (hGRH : GRH χ) {K : ℕ}
    (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K) (hc : Summable fun a => ‖zcAll χ K a‖) {x : ℝ}
    (hx : 1 < x) :
    (∑' ρ : zeros χ, zeroTerm χ ρ x) = PsumL (zcAll χ K) (zs χ K) (zn χ K) x := by
  have hsum := (summable_PsumL_norm hc (zs_re χ hGRH K) (zn_lt χ K) hx).of_norm
  rw [PsumL, hsum.tsum_prod]
  refine tsum_congr fun ρ => ?_
  rw [tsum_fintype, zeroTerm, Finset.sum_mul,
    ← sum_fin_ite (hK _ ρ.2) (fun j => zeroCoef χ ρ j * (Real.log x : ℂ) ^ j *
      (x : ℂ) ^ (-((1 - (ρ : ℂ)) / 2)))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [zcAll, zs, zn]
  split_ifs <;> ring

/-- **`ZeroTailSmall` follows from absolute summability.** For a primitive `χ ≠ 1` with GRH,
multiplicities `≤ K` and `Σ_ρ Σ_{j<mult ρ} |zeroCoef χ ρ j| < ∞`, the hypothesis
`ZeroTailSmall χ K` holds. So `xcutoff_law_of_tailSmall` contains `xcutoff_law_mult`. -/
theorem zeroTailSmall_of_summable (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hGRH : GRH χ) {K : ℕ} (hK1 : 1 ≤ K) (hK : ∀ ρ ∈ zeros χ, mult χ ρ ≤ K)
    (habsM : Summable fun ρ : zeros χ => ∑ j ∈ Finset.range (mult χ ρ), ‖zeroCoef χ ρ j‖) :
    ZeroTailSmall χ K := by
  have : Countable (zeros χ) := (countable_zeros χ hχ).to_subtype
  have hs := zs_re χ hGRH K
  have hn := zn_lt χ K
  have hc := summable_zcAll χ hK habsM
  obtain ⟨r, hr, hM⟩ := zeroExpansionMult_of_GRH χ hprim hχ hGRH hK habsM
  set Q : ℝ → ℝ → ℂ := fun T => PsumL (zcR χ K T) (zs χ K) (zn χ K) with hQ
  set r' : ℝ → ℝ → ℂ := fun T x =>
    fM χ x - zeroSumT χ T x - Q T x with hr'
  -- the remainder is `r - Cχ e^{-x}`, independent of `T`
  have hrr : ∀ T x, 1 < x → r' T x = r x - Cχ χ * (Real.exp (-x) : ℂ) := by
    intro T x hx
    simp only [hr', hQ]
    rw [fM_eq_M_sub, hM x hx, zeroSum_eq_PsumL_zcAll χ hGRH hK hc hx,
      zeroSumT_eq_PsumL χ hχ hGRH hK T hx, PsumL_zcAll_eq χ hχ hGRH hc T hx]
    ring
  have hR : ∀ T, Summable fun a => ‖zcR χ K T a‖ := fun T =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_zcR_le χ K T) hc
  have hQc : ∀ T, ContinuousOn (Q T) (Ioi 1) := fun T => continuousOn_PsumL (hR T) hs hn
  have hr'c : ∀ T, ContinuousOn (r' T) (Ioi 1) := by
    intro T
    have hPc : ContinuousOn (PsumL (zcT χ K T) (zs χ K) (zn χ K)) (Ioi 1) :=
      continuousOn_PsumL (summable_zcT χ hχ K T) hs hn
    have hfc : ContinuousOn (fM χ) (Ioi 1) := (continuousOn_fM χ).mono (Ioi_subset_Ioi zero_le_one)
    refine ((hfc.sub hPc).sub (hQc T)).congr fun x hx => ?_
    simp only [hr', Pi.sub_apply, zeroSumT_eq_PsumL χ hχ hGRH hK T hx]
  -- the remainder is square integrable against `x^{-1/2}`
  have hr'i : ∀ T, IntegrableOn (fun x : ℝ => ‖r' T x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) (Ioi 1) := by
    intro T
    have he : IntegrableOn (fun x : ℝ => Real.exp (-1 * x)) (Ioi 1) :=
      exp_neg_integrableOn_Ioi 1 one_pos
    refine ((hr.const_mul 2).add (he.const_mul (2 * ‖Cχ χ‖ ^ 2))).mono' ?_
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact ((hr'c T).norm.pow 2).mul fun x hx =>
        (Real.continuousAt_rpow_const _ _ (Or.inl (lt_trans one_pos hx).ne')).continuousWithinAt
    · have hx1 : (1:ℝ) < x := hx
      have hx0 : (0:ℝ) < x := lt_trans one_pos hx1
      have hw0 : 0 ≤ x ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hx0.le _
      have hw1 : x ^ (-(1 / 2) : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by norm_num)
      rw [Real.norm_of_nonneg (by positivity), hrr T x hx1]
      have hE0 : 0 < Real.exp (-x) := Real.exp_pos _
      have hsq : ‖r x - Cχ χ * (Real.exp (-x) : ℂ)‖ ^ 2
          ≤ 2 * ‖r x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 := by
        have hn' : ‖r x - Cχ χ * (Real.exp (-x) : ℂ)‖ ≤ ‖r x‖ + ‖Cχ χ‖ * Real.exp (-x) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hE0.le]
        have h0 := norm_nonneg (r x - Cχ χ * (Real.exp (-x) : ℂ))
        nlinarith [sq_nonneg (‖r x‖ - ‖Cχ χ‖ * Real.exp (-x)), norm_nonneg (r x),
          norm_nonneg (Cχ χ)]
      have hee : Real.exp (-x) ^ 2 ≤ Real.exp (-1 * x) := by
        rw [neg_one_mul]
        have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith
      have hC0 : 0 ≤ ‖Cχ χ‖ ^ 2 := by positivity
      calc ‖r x - Cχ χ * (Real.exp (-x) : ℂ)‖ ^ 2 * x ^ (-(1 / 2) : ℝ)
          ≤ (2 * ‖r x‖ ^ 2 + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2) * x ^ (-(1 / 2) : ℝ) :=
            mul_le_mul_of_nonneg_right hsq hw0
        _ ≤ 2 * (‖r x‖ ^ 2 * x ^ (-(1 / 2) : ℝ)) + 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-1 * x) := by
            have : 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 * x ^ (-(1 / 2) : ℝ)
                ≤ 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-1 * x) := by
              calc 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 * x ^ (-(1 / 2) : ℝ)
                  ≤ 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-x) ^ 2 * 1 := by gcongr
                _ ≤ 2 * ‖Cχ χ‖ ^ 2 * Real.exp (-1 * x) := by rw [mul_one]; gcongr
            nlinarith
  -- the remainder integral does not depend on `T`
  set R := ∫ x in Ioi (1:ℝ), ‖r x - Cχ χ * (Real.exp (-x) : ℂ)‖ ^ 2 * x ^ (-(1 / 2) : ℝ)
    with hRdef
  have hRT : ∀ T, ∫ x in Ioi (1:ℝ), ‖r' T x‖ ^ 2 * x ^ (-(1 / 2) : ℝ) = R := fun T =>
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by
      simp only [hrr T x hx]
  have hR0 : 0 ≤ R := by
    rw [← hRT 0]
    exact setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt (lt_trans one_pos hx)) _)
  -- the bound on each tail
  set Cst : ℝ := topConst K + ((2 * K) ! : ℝ) with hCst
  have hCst0 : 0 ≤ Cst := by rw [hCst, topConst]; positivity
  have hbound : ∀ T α, 3 / 4 < α → α ≤ 5 / 4 → ∀ X, 1 ≤ X →
      normTail K (fun x => fM χ x - zeroSumT χ T x) α X ≤
        2 * (Cst * (∑' a, ‖zcR χ K T a‖) ^ 2) + 2 * ((α - 3 / 4) ^ (2 * K - 1) * R) := by
    intro T α hα hα1 X hX
    have hX0 : (0:ℝ) < X := lt_of_lt_of_le one_pos hX
    have hh : 0 < α - 3 / 4 := by linarith
    have hl : 0 ≤ 2 * (α - 3 / 4) * Real.log X := by
      have := Real.log_nonneg hX; positivity
    have he1 := one_le_expTrunc (2 * K - 2) hl
    have hQi := integrableOn_PsumL_sq (hR T) hs hn hα
    have hab := (abs_le.mp (abs_tail_add_sub_le (P := Q T) (r := r' T) hX hα one_pos (hQc T)
      (hr'c T) hQi (hr'i T))).2
    rw [hRT T] at hab
    have hQb := normTail_PsumL_le hK1 (hR T) hs hn hα hα1 hX
    have heq : normTail K (fun x => fM χ x - zeroSumT χ T x) α X =
        normTail K (fun x => Q T x + r' T x) α X :=
      normTail_congr hX fun x _ => by simp only [hr']; congr 1; ring
    rw [heq]
    set I1 := ∫ x in Ioi X, ‖Q T x + r' T x‖ ^ 2 * x ^ (1 - 2 * α) with hI1
    set I0 := ∫ x in Ioi X, ‖Q T x‖ ^ 2 * x ^ (1 - 2 * α) with hI0
    set E := expTrunc (2 * K - 2) (2 * (α - 3 / 4) * Real.log X) with hE
    set Y := X ^ (2 * (α - 3 / 4)) with hY
    set H := (α - 3 / 4) ^ (2 * K - 1) with hH
    have hY0 : 0 ≤ Y := Real.rpow_nonneg hX0.le _
    have hH0 : 0 ≤ H := pow_nonneg hh.le _
    have hE0 : 0 < E := lt_of_lt_of_le one_pos he1
    have hI0n : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt (lt_trans hX0 hx)) _)
    have hQb' : H * Y / E * I0 ≤ Cst * (∑' a, ‖zcR χ K T a‖) ^ 2 := hQb
    show H * Y / E * I1 ≤ _
    have hYI : Y * I1 ≤ 2 * (Y * I0) + 2 * R := by
      have := hab; linarith
    have hHE : H / E ≤ H := div_le_self hH0 he1
    have hYI0 : 0 ≤ Y * I0 := mul_nonneg hY0 hI0n
    calc H * Y / E * I1 = H / E * (Y * I1) := by ring
      _ ≤ H / E * (2 * (Y * I0) + 2 * R) :=
          mul_le_mul_of_nonneg_left hYI (div_nonneg hH0 hE0.le)
      _ = 2 * (H * Y / E * I0) + 2 * (H / E * R) := by ring
      _ ≤ 2 * (Cst * (∑' a, ‖zcR χ K T a‖) ^ 2) + 2 * (H * R) := by
          have := mul_le_mul_of_nonneg_right hHE hR0
          linarith
  -- choose `T₀` and then `α`
  intro ε hε
  have hS := tendsto_tsum_norm_zcR χ K hc
  have hS2 : Tendsto (fun T : ℝ => Cst * (∑' a, ‖zcR χ K T a‖) ^ 2) atTop (𝓝 0) := by
    simpa using (hS.pow 2).const_mul Cst
  obtain ⟨T₀, hT₀⟩ := (hS2.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε / 4))).exists_forall_of_atTop
  refine ⟨T₀, fun T hT => ?_⟩
  have hH : Tendsto (fun α : ℝ => (α - 3 / 4) ^ (2 * K - 1) * R) (𝓝[>] (3 / 4)) (𝓝 0) := by
    have h0 : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝[>] (3 / 4)) (𝓝 0) := by
      have h : Tendsto (fun α : ℝ => α - 3 / 4) (𝓝 (3 / 4)) (𝓝 (3 / 4 - 3 / 4)) :=
        tendsto_id.sub_const _
      rw [sub_self] at h
      exact tendsto_nhdsWithin_of_tendsto_nhds h
    have hp : 2 * K - 1 ≠ 0 := by omega
    have h1 := (h0.pow (2 * K - 1)).mul_const R
    rwa [zero_pow hp, zero_mul] at h1
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (by norm_num : (3 / 4 : ℝ) < 5 / 4),
    hH.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε / 4))] with α hα hα1 hαR X hX
  have := hbound T α hα hα1.2 X hX
  have := hT₀ T hT
  linarith

end RiemannLab
