import RiemannLab.LBounds
import RiemannLab.ZetaBasics
import RiemannLab.LGrowth

/-!
# Dirichlet-series inputs for the zero-free region

* `exists_vonMangoldt_sum_le`: `Σ Λ(n) n^{-σ} ≤ 1/(σ-1) + C` for `1 < σ ≤ 3`.
* `norm_logDeriv_LFunction_le`: `‖L'/L(s, ψ)‖ ≤ Σ Λ(n) n^{-Re s}` for `Re s > 1`.
* `logDeriv_341`: the 3-4-1 inequality for logarithmic derivatives.
* `norm_inv_LFunction_le_of_one_lt`: `‖1/L(s, ψ)‖ ≤ 1 + 1/(Re s - 1)` for `Re s > 1`.
* `exists_norm_LFunction_strip_le`: `‖L(s, ψ)‖ ≤ C (|Im s| + 3)` for `1/4 ≤ Re s ≤ 4`,
  `|Im s| ≥ 1/4` (any `ψ`, including the trivial character).
-/

open Complex Set Filter Topology DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

open scoped LSeries.notation

/-! ### Helpers -/

private lemma zfrD_sum_range_rpow_le {σ : ℝ} (hσ : 1 < σ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  have hpos : 0 < 1 / (σ - 1) := by apply div_pos one_pos; linarith
  have hpos' : 0 < (σ - 1)⁻¹ := by rw [← one_div]; exact hpos
  rcases n with _ | m
  · simp; linarith
  rw [Finset.sum_range_succ', Nat.cast_zero, Real.zero_rpow (by linarith), add_zero]
  rcases m with _ | a
  · simp
    linarith
  rw [Finset.sum_range_succ']
  simp only [zero_add, Nat.cast_one, Real.one_rpow]
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Icc (1:ℝ) (1 + a)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have h := hanti.sum_le_integral
  rw [integral_rpow (Or.inr ⟨by linarith, fun h0 => ?_⟩)] at h
  · have hX : 0 ≤ (1 + (a : ℝ)) ^ (-(σ - 1)) := Real.rpow_nonneg (by positivity) _
    have hval : ((1 + (a : ℝ)) ^ (-σ + 1) - (1 : ℝ) ^ (-σ + 1)) / (-σ + 1) ≤ 1 / (σ - 1) := by
      rw [Real.one_rpow, show -σ + 1 = -(σ - 1) by ring, div_neg, ← neg_div]
      apply div_le_div_of_nonneg_right _ (by linarith)
      linarith
    have : ∑ i ∈ Finset.range a, (((i + 1 : ℕ) : ℝ) + 1) ^ (-σ) ≤ 1 / (σ - 1) := by
      refine le_trans (le_of_eq ?_) (h.trans hval)
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast; ring_nf
    push_cast at this ⊢
    linarith
  · rw [Set.mem_uIcc] at h0
    rcases h0 with h0 | h0 <;> linarith [h0.1, h0.2, (Nat.cast_nonneg a : (0:ℝ) ≤ a)]

private lemma zfrD_tsum_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (n : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) :=
  Real.tsum_le_of_sum_range_le (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (zfrD_sum_range_rpow_le hσ)

private lemma zfrD_norm_LSeries_le {f : ℕ → ℂ} {s : ℂ} {g : ℕ → ℝ} (hg : Summable g)
    (hf : ∀ n, ‖LSeries.term f s n‖ ≤ g n) : ‖LSeries f s‖ ≤ ∑' n, g n := by
  have hs : Summable fun n => ‖LSeries.term f s n‖ :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) hf
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hf hg)

private lemma zfrD_norm_term_vonMangoldt (s : ℂ) (n : ℕ) :
    ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ =
      ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re) := by
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; simp
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

private lemma zfrD_summable_vonMangoldt {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) := by
  have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ : ℂ)) (by simpa using hσ)).norm
  simpa [zfrD_norm_term_vonMangoldt] using h

private lemma zfrD_logDeriv_eq (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    deriv (LFunction ψ) s / LFunction ψ s = -LSeries (↗ψ * ↗ArithmeticFunction.vonMangoldt) s := by
  rw [deriv_LFunction_eq_deriv_LSeries _ hs, LFunction_eq_LSeries _ hs,
    LSeries_twist_vonMangoldt_eq _ hs, neg_div, neg_neg]

private lemma zfrD_alg (x y v : ℂ) {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hv : ‖v‖ = 1)
    (h : (x = 1 ∧ ‖y‖ = 1) ∨ (x = 0 ∧ y = 0)) :
    0 ≤ (3 * (x * a / p) + 4 * (y * a / (p * v)) + y ^ 2 * a / (p * v ^ 2)).re := by
  rcases h with ⟨rfl, hy⟩ | ⟨rfl, rfl⟩
  · have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hv; exact zero_ne_one hv
    have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
    set z := y / v with hz
    have hzn : z.re ^ 2 + z.im ^ 2 = 1 := by
      have : ‖z‖ = 1 := by rw [hz, norm_div, hy, hv, div_one]
      have h2 := Complex.sq_norm z
      rw [this, Complex.normSq_apply] at h2
      nlinarith
    have e : 3 * (1 * a / p) + 4 * (y * a / (p * v)) + y ^ 2 * a / (p * v ^ 2) =
        ((a / p : ℝ) : ℂ) * (3 + 4 * z + z ^ 2) := by
      rw [hz]; push_cast; field_simp
    rw [e, re_ofReal_mul]
    refine mul_nonneg (div_nonneg ha hp.le) ?_
    have : (3 + 4 * z + z ^ 2).re = 3 + 4 * z.re + z.re ^ 2 - z.im ^ 2 := by
      simp [sq]; ring
    rw [this]
    nlinarith [sq_nonneg (1 + z.re)]
  · simp

private lemma zfrD_term_341 (χ : DirichletCharacter ℂ N) (σ t : ℝ) (n : ℕ) :
    0 ≤ (3 * LSeries.term (↗(1 : DirichletCharacter ℂ N) * ↗ArithmeticFunction.vonMangoldt)
            (σ : ℂ) n +
          4 * LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) ((σ : ℂ) + t * I) n +
          LSeries.term (↗(χ ^ 2) * ↗ArithmeticFunction.vonMangoldt) ((σ : ℂ) + 2 * t * I) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  set v := (n : ℂ) ^ ((t : ℂ) * I) with hv
  have hp : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]
  have e2 : (n : ℂ) ^ ((σ : ℂ) + t * I) = (n : ℂ) ^ (σ : ℂ) * v := by
    rw [hv, cpow_add _ _ hn0]
  have e3 : (n : ℂ) ^ ((σ : ℂ) + 2 * t * I) = (n : ℂ) ^ (σ : ℂ) * v ^ 2 := by
    rw [hv, show (σ : ℂ) + 2 * t * I = σ + (t * I + t * I) by ring, cpow_add _ _ hn0,
      cpow_add _ _ hn0, sq]
  have hvn : ‖v‖ = 1 := by
    rw [hv, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp
  have hχ2 : (χ ^ 2) (n : ZMod N) = χ n ^ 2 := by simp [MulChar.pow_apply']
  rw [e2, e3, hp, hχ2]
  refine zfrD_alg _ _ _ (Real.rpow_pos_of_pos hnpos σ) ArithmeticFunction.vonMangoldt_nonneg hvn ?_
  by_cases hu : IsUnit (n : ZMod N)
  · left
    refine ⟨MulChar.one_apply hu, ?_⟩
    obtain ⟨u, hu'⟩ := hu
    rw [← hu']
    exact χ.unit_norm_eq_one u
  · right
    exact ⟨MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu⟩

theorem exists_vonMangoldt_sum_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 3 →
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) ≤ 1 / (σ - 1) + C := by
  set F := LFunctionTrivChar₁ 1 with hF
  set G : ℂ → ℂ := fun s => -deriv F s / F s with hG
  have hcont : ContinuousOn (fun x : ℝ => (G x).re) (Icc 1 3) := by
    refine continuous_re.continuousOn.comp (t := Set.univ)
      ((continuousOn_neg_logDeriv_LFunctionTrivChar₁ 1).comp continuous_ofReal.continuousOn
        fun x hx => ?_) (fun _ _ => trivial)
    rcases eq_or_ne (x : ℂ) 1 with h | h
    · exact Or.inl h
    · exact Or.inr (LFunction_ne_zero_of_one_le_re 1 (.inr h) (by simpa using hx.1))
  obtain ⟨C₀, hC₀⟩ := bddAbove_def.mp (isCompact_Icc.bddAbove_image hcont)
  refine ⟨max C₀ 0, le_max_right _ _, fun σ hσ hσ3 => ?_⟩
  have hb : (G σ).re ≤ C₀ := hC₀ _ ⟨σ, ⟨hσ.le, hσ3⟩, rfl⟩
  have hre : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : (σ : ℂ) ≠ 1 := fun h => by rw [h, one_re] at hre; exact lt_irrefl _ hre
  have hsub : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hL : LFunctionTrivChar 1 (σ : ℂ) ≠ 0 := LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hre.le
  -- the sum as an L-series
  have hsum : ((∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ) : ℝ) : ℂ) =
      LSeries (↗(1 : DirichletCharacter ℂ 1) * ↗ArithmeticFunction.vonMangoldt) σ := by
    rw [ofReal_tsum, LSeries]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, Pi.mul_apply,
        show ((1 : DirichletCharacter ℂ 1) n : ℂ) = 1 by simp [Subsingleton.eq_one (α := ZMod 1)],
        one_mul, ofReal_mul, ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast, ofReal_neg,
        cpow_neg, div_eq_mul_inv]
  have hlog := zfrD_logDeriv_eq (1 : DirichletCharacter ℂ 1) hre
  -- relate to `F`
  have hFs : F σ = ((σ : ℂ) - 1) * LFunctionTrivChar 1 σ := by
    rw [hF, LFunctionTrivChar₁, Function.update_of_ne hs1]
  have hdF : deriv F σ = ((σ : ℂ) - 1) * deriv (LFunctionTrivChar 1) σ + LFunctionTrivChar 1 σ :=
    deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs1
  have hkey : LSeries (↗(1 : DirichletCharacter ℂ 1) * ↗ArithmeticFunction.vonMangoldt) σ =
      G σ + 1 / ((σ : ℂ) - 1) := by
    have h' : LSeries (↗(1 : DirichletCharacter ℂ 1) * ↗ArithmeticFunction.vonMangoldt) σ =
        -(deriv (LFunctionTrivChar 1) σ / LFunctionTrivChar 1 σ) := by
      rw [hlog, neg_neg]
    rw [h', hG]
    simp only
    rw [hFs, hdF]
    field_simp
    ring
  have hre' : (∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ)) =
      (G σ).re + 1 / (σ - 1) := by
    have := congrArg Complex.re (hsum.trans hkey)
    rw [ofReal_re] at this
    rw [this, add_re]
    congr 1
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_div, ofReal_re]
  rw [hre']
  have := le_max_left C₀ 0
  linarith

theorem norm_logDeriv_LFunction_le (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    ‖deriv (LFunction ψ) s / LFunction ψ s‖ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-s.re) := by
  rw [zfrD_logDeriv_eq ψ hs, norm_neg]
  refine zfrD_norm_LSeries_le (zfrD_summable_vonMangoldt hs) fun n => ?_
  rw [← zfrD_norm_term_vonMangoldt]
  refine LSeries.norm_term_le s ?_
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one n)

theorem logDeriv_341 (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ -(3 * (deriv (LFunction (1 : DirichletCharacter ℂ N)) (σ : ℂ) /
            LFunction (1 : DirichletCharacter ℂ N) (σ : ℂ)) +
          4 * (deriv (LFunction χ) ((σ : ℂ) + t * I) / LFunction χ ((σ : ℂ) + t * I)) +
          deriv (LFunction (χ ^ 2)) ((σ : ℂ) + 2 * t * I) /
            LFunction (χ ^ 2) ((σ : ℂ) + 2 * t * I)).re := by
  have h1 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have h2 : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have h3 : 1 < ((σ : ℂ) + 2 * t * I).re := by simpa using hσ
  rw [zfrD_logDeriv_eq _ h1, zfrD_logDeriv_eq _ h2, zfrD_logDeriv_eq _ h3]
  have S1 := (LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ N) h1).mul_left 3
  have S2 := (LSeriesSummable_twist_vonMangoldt χ h2).mul_left 4
  have S3 := LSeriesSummable_twist_vonMangoldt (χ ^ 2) h3
  simp only [mul_neg, ← neg_add]
  rw [LSeries, LSeries, LSeries, ← tsum_mul_left, ← tsum_mul_left, ← S1.tsum_add S2,
    ← (S1.add S2).tsum_add S3, neg_re, neg_neg, re_tsum ((S1.add S2).add S3)]
  exact tsum_nonneg fun n => zfrD_term_341 χ σ t n

theorem norm_inv_LFunction_le_of_one_lt (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LFunction ψ s ≠ 0 ∧ ‖(LFunction ψ s)⁻¹‖ ≤ 1 + 1 / (s.re - 1) := by
  have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hs; exact lt_irrefl _ hs
  refine ⟨LFunction_ne_zero_of_one_le_re ψ (.inr hs1) hs.le, ?_⟩
  rw [LFunction_eq_LSeries _ hs, inv_eq_of_mul_eq_one_right (LSeries.mul_mu_eq_one ψ hs)]
  refine (zfrD_norm_LSeries_le (Real.summable_nat_rpow.mpr (by linarith)) fun n => ?_).trans
    (zfrD_tsum_rpow_le hs)
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · subst hn; rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
  · rw [Pi.mul_apply, norm_mul, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    have h1 := ψ.norm_le_one n
    have h2 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have h3 : 0 ≤ ((n : ℝ) ^ s.re)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    calc ‖(ψ n : ℂ)‖ * ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ * ((n : ℝ) ^ s.re)⁻¹
        ≤ 1 * 1 * ((n : ℝ) ^ s.re)⁻¹ := by gcongr
      _ = ((n : ℝ) ^ s.re)⁻¹ := by ring

theorem exists_norm_LFunction_strip_le (ψ : DirichletCharacter ℂ N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 1 / 4 ≤ |s.im| →
      ‖LFunction ψ s‖ ≤ C * (|s.im| + 3) := by
  have hnorm : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 4 → ‖s‖ ≤ 4 + |s.im| := fun s h0 h4 => by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    have : |s.re| ≤ 4 := by rw [abs_of_nonneg h0]; exact h4
    linarith
  by_cases hψ : ψ = 1
  · subst hψ
    refine ⟨2 ^ N.primeFactors.card * 11, by
      have : (1:ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ (by norm_num)
      linarith, fun s h1 h4 ht => ?_⟩
    have hre : 0 < s.re := by linarith
    have hs1 : s ≠ 1 := fun h => by rw [h, one_im, abs_zero] at ht; linarith
    have hs1' : 1 / 4 ≤ ‖s - 1‖ := le_trans (by rw [sub_im, one_im, sub_zero]; exact ht)
      (Complex.abs_im_le_norm (s - 1))
    have hns := hnorm s hre.le h4
    have hz := norm_riemannZeta_le_of_re_pos hre hs1
    have hA : ‖s‖ / ‖s - 1‖ ≤ 4 * ‖s‖ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg s]
    have hB : ‖s‖ / s.re ≤ 4 * ‖s‖ := by
      rw [div_le_iff₀ hre]; nlinarith [norm_nonneg s]
    have hz' : ‖riemannZeta s‖ ≤ 11 * (|s.im| + 3) := by
      nlinarith [abs_nonneg s.im]
    show ‖LFunctionTrivChar N s‖ ≤ _
    rw [LFunctionTrivChar_eq_mul_riemannZeta hs1, norm_mul, mul_assoc]
    exact mul_le_mul (norm_eulerFactor_prod_le hre) hz' (norm_nonneg _) (by positivity)
  · refine ⟨6 * N + 1, by
      have : (0:ℝ) ≤ N := Nat.cast_nonneg N
      linarith, fun s h1 h4 ht => ?_⟩
    have hre : 0 < s.re := by linarith
    have hns := hnorm s hre.le h4
    have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
    refine (norm_LFunction_le ψ hψ hre).trans ?_
    rw [div_le_iff₀ hre]
    have hs4 : (N : ℝ) * ‖s‖ ≤ N * (4 + |s.im|) := mul_le_mul_of_nonneg_left hns hN
    nlinarith [abs_nonneg s.im, mul_nonneg hN (abs_nonneg s.im)]

end RiemannLab
