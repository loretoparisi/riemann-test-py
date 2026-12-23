import RiemannLab.TowerG

/-!
# Sampled values of `f_χ` against the weighted tail integral

Let `a = 2α - 1 ∈ (0, 1]`. The samples `f_χ(2m + 2)` of the shifted Mellin-side function are
controlled, in weighted `ℓ²`, by the weighted `L²` tail of `f_χ`:

  `Σ_{n ≤ m < M} (m + 1)^{-a} |f_χ(2m + 2)|² ≤ C ∫_{2n}^∞ |f_χ(x)|² x^{1-2α} dx + C n^{-a}`,

with `C` depending on `χ` and `α` only (not on `n` or `M`).

**Proved here (no `sorry`).**

* `sum_fM_sq_le_integral`: the bound above, unconditional, assuming only that the weighted square
  `|f_χ|² x^{1-2α}` is integrable on `(1, ∞)`.

The proof is a sample-to-average comparison. On `[2m + 2, 2m + 3]` the Lipschitz-type bound
`norm_fM_sub_le` gives `|f_χ(2m + 2)|² ≤ 2 |f_χ(x)|² + C² / (m + 1)`, and the weight satisfies
`(m + 1)^{-a} ≤ 3 x^{-a}`. Integrating over the unit interval (`sample_le_setIntegral`) and summing
over the disjoint intervals `(2m + 2, 2m + 3] ⊆ (2n, ∞)` (`sum_setIntegral_le`) gives the main term.
The error terms sum to `C² Σ_{m ≥ n} (m + 1)^{-a-1} ≤ C² ∫_n^∞ x^{-a-1} dx = C² n^{-a} / a`
(`rpow_le_setIntegral_Ioc`).
-/

open MeasureTheory Set Finset

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- A finite sum of integrals of a nonnegative function over pairwise disjoint measurable subsets
of `T` is at most the integral over `T`. -/
lemma sum_setIntegral_le {g : ℝ → ℝ} {T : Set ℝ} (hT : MeasurableSet T) (hg : IntegrableOn g T)
    (hnn : ∀ x ∈ T, 0 ≤ g x) (t : Finset ℕ) {s : ℕ → Set ℝ} (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hd : Set.Pairwise (↑t) (Function.onFun Disjoint s)) (hsub : ∀ i ∈ t, s i ⊆ T) :
    ∑ i ∈ t, ∫ x in s i, g x ≤ ∫ x in T, g x := by
  rw [← integral_biUnion_finset t hs hd (fun i hi => hg.mono_set (hsub i hi))]
  apply setIntegral_mono_set hg
  · exact (ae_restrict_iff' hT).mpr (Filter.Eventually.of_forall hnn)
  · exact ae_of_all _ (fun x hx => Set.iUnion₂_subset hsub hx)

/-- Unit intervals `(f i, f i + 1]` with `f i + 1 ≤ f j` for `i < j` are pairwise disjoint. -/
lemma pairwise_disjoint_Ioc_unit {f : ℕ → ℝ} (hf : ∀ i j, i < j → f i + 1 ≤ f j) (t : Finset ℕ) :
    Set.Pairwise (↑t) (Function.onFun Disjoint fun i => Ioc (f i) (f i + 1)) := by
  intro i _ j _ hij
  simp only [Function.onFun]
  rw [Set.disjoint_left]
  rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · linarith [hf i j h]
  · linarith [hf j i h]

/-- Pointwise sample bound on `(2m + 2, 2m + 3]`:
`(m+1)^{-a} |f(2m+2)|² ≤ 6 |f(x)|² x^{1-2α} + K² (m+1)^{-a-1}`. -/
lemma sample_le_pointwise (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖fM χ x - fM χ y‖ ≤ K * (y - x) * x ^ (-1 / 2 : ℝ))
    (m : ℕ) {x : ℝ} (hx : x ∈ Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1)) :
    ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2
      ≤ 6 * (‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 1) := by
  obtain ⟨hx1, hx2⟩ := hx
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hx0 : 0 < x := by linarith
  have hd := hK (2 * m + 2) x (by linarith) hx1.le (by linarith)
  have he0 : 0 < (2 * (m : ℝ) + 2) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have he2 : ((2 * (m : ℝ) + 2) ^ (-1 / 2 : ℝ)) ^ 2 = 1 / (2 * m + 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num [Real.rpow_neg_one]
  set e := (2 * (m : ℝ) + 2) ^ (-1 / 2 : ℝ) with he
  set A := ‖fM χ x‖
  set D := ‖fM χ (2 * m + 2) - fM χ x‖
  have hD : D ≤ K * e := by nlinarith [mul_nonneg hK0 he0.le]
  have htri : ‖fM χ (2 * m + 2)‖ ≤ A + D := by
    have := norm_sub_norm_le (fM χ (2 * m + 2)) (fM χ x)
    linarith
  have hsq : ‖fM χ (2 * m + 2)‖ ^ 2 ≤ 2 * A ^ 2 + K ^ 2 / ((m : ℝ) + 1) := by
    have h1 : ‖fM χ (2 * m + 2)‖ ≤ A + K * e := by linarith
    have h2 : ‖fM χ (2 * m + 2)‖ ^ 2 ≤ (A + K * e) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : (A + K * e) ^ 2 ≤ 2 * A ^ 2 + 2 * K ^ 2 * e ^ 2 := by
      nlinarith [sq_nonneg (A - K * e)]
    have h4 : 2 * K ^ 2 * e ^ 2 = K ^ 2 / ((m : ℝ) + 1) := by
      rw [he2]
      field_simp
    linarith
  have hu : 0 ≤ ((m : ℝ) + 1) ^ (-(2 * α - 1)) := by positivity
  have hw : ((m : ℝ) + 1) ^ (-(2 * α - 1)) ≤ 3 * x ^ (1 - 2 * α) := by
    rw [show 1 - 2 * α = -(2 * α - 1) by ring]
    have h5 : (3 * ((m : ℝ) + 1)) ^ (-(2 * α - 1)) ≤ x ^ (-(2 * α - 1)) :=
      Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h5
    have h6 : (3 : ℝ) ^ (-1 : ℝ) ≤ 3 ^ (-(2 * α - 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_neg_one] at h6
    nlinarith [mul_le_mul_of_nonneg_right h6 hu]
  have herr : ((m : ℝ) + 1) ^ (-(2 * α - 1) - 1) = ((m : ℝ) + 1) ^ (-(2 * α - 1)) / ((m : ℝ) + 1) :=
    Real.rpow_sub_one (by positivity) _
  calc ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2
      ≤ ((m : ℝ) + 1) ^ (-(2 * α - 1)) * (2 * A ^ 2 + K ^ 2 / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hsq hu
    _ = 2 * A ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1))
          + K ^ 2 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) / ((m : ℝ) + 1)) := by ring
    _ ≤ 2 * A ^ 2 * (3 * x ^ (1 - 2 * α))
          + K ^ 2 * (((m : ℝ) + 1) ^ (-(2 * α - 1)) / ((m : ℝ) + 1)) := by gcongr
    _ = 6 * (A ^ 2 * x ^ (1 - 2 * α)) + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 1) := by
        rw [herr]; ring

/-- Integrated sample bound: `(m+1)^{-a} |f(2m+2)|² ≤ 6 ∫_{2m+2}^{2m+3} |f|² x^{1-2α} + K² (m+1)^{-a-1}`. -/
lemma sample_le_setIntegral (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    (hint : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1))
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖fM χ x - fM χ y‖ ≤ K * (y - x) * x ^ (-1 / 2 : ℝ))
    (m : ℕ) :
    ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2
      ≤ 6 * (∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))
        + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 1) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hI : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))
      (Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1)) :=
    hint.mono_set (fun x hx => show (1 : ℝ) < x by linarith [hx.1])
  have hvol : volume.real (Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1)) = 1 := by
    rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have hfin : volume (Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1)) ≠ ⊤ := measure_Ioc_lt_top.ne
  calc ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2
      = ∫ _ in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1),
          ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2 := by
        rw [setIntegral_const, hvol, one_smul]
    _ ≤ ∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1),
          (6 * (‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 1)) :=
        setIntegral_mono_on (integrableOn_const hfin)
          (by exact (hI.const_mul 6).add (integrableOn_const hfin)) measurableSet_Ioc (fun x hx => sample_le_pointwise χ hα hα1 hK0 hK m hx)
    _ = 6 * (∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))
          + K ^ 2 * ((m : ℝ) + 1) ^ (-(2 * α - 1) - 1) := by
        rw [integral_add (hI.const_mul 6) (integrableOn_const hfin), integral_const_mul,
          setIntegral_const, hvol, one_smul]

/-- For `s ≤ 0` and `m ≥ 1`, `(m+1)^s ≤ ∫_m^{m+1} x^s dx`. -/
lemma rpow_le_setIntegral_Ioc {s : ℝ} (hs : s < -1) {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) + 1) ^ s ≤ ∫ x in Ioc (m : ℝ) ((m : ℝ) + 1), x ^ s := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hvol : volume.real (Ioc (m : ℝ) ((m : ℝ) + 1)) = 1 := by
    rw [Real.volume_real_Ioc_of_le (by linarith)]; ring
  have hfin : volume (Ioc (m : ℝ) ((m : ℝ) + 1)) ≠ ⊤ := measure_Ioc_lt_top.ne
  have hI : IntegrableOn (fun x : ℝ => x ^ s) (Ioc (m : ℝ) ((m : ℝ) + 1)) :=
    (integrableOn_Ioi_rpow_of_lt hs (by linarith : (0 : ℝ) < m)).mono_set Ioc_subset_Ioi_self
  calc ((m : ℝ) + 1) ^ s = ∫ _ in Ioc (m : ℝ) ((m : ℝ) + 1), ((m : ℝ) + 1) ^ s := by
        rw [setIntegral_const, hvol, one_smul]
    _ ≤ ∫ x in Ioc (m : ℝ) ((m : ℝ) + 1), x ^ s :=
        setIntegral_mono_on (integrableOn_const hfin) hI measurableSet_Ioc
          (fun x hx => Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith))

/-- **Sum to integral.** Unconditional, given integrability of the weighted square on `(1, ∞)`.
The integral is parenthesized: without the parentheses the binder would absorb `+ C * n^{-a}` into
the integrand, which is then not integrable on `(2n, ∞)`, so the integral would be `0`. -/
theorem sum_fM_sq_le_integral_of (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    (hint : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1)) {C0 : ℝ}
    (hC0 : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖fM χ x - fM χ y‖ ≤ C0 * (y - x) * x ^ (-1 / 2 : ℝ)) :
    ∀ n M : ℕ, 1 ≤ n →
      ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2
        ≤ (6 + |C0| ^ 2 / (2 * α - 1)) * (∫ x in Ioi (2 * (n : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))
          + (6 + |C0| ^ 2 / (2 * α - 1)) * (n : ℝ) ^ (-(2 * α - 1)) := by
  set K := |C0| with hKdef
  have hK0 : 0 ≤ K := abs_nonneg C0
  have hK : ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖fM χ x - fM χ y‖ ≤ K * (y - x) * x ^ (-1 / 2 : ℝ) := by
    intro x y hx hxy hy
    have h := hC0 x y hx hxy hy
    have h1 := le_abs_self C0
    have h2 : 0 ≤ (y - x) * x ^ (-1 / 2 : ℝ) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)
    nlinarith
  have ha : 0 < 2 * α - 1 := by linarith
  intro n M hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set F : ℝ → ℝ := fun x => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α) with hF
  have hFnn : ∀ x ∈ Ioi (2 * (n : ℝ)), 0 ≤ F x := fun x hx =>
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _)
  have hFint : IntegrableOn F (Ioi (2 * (n : ℝ))) := hint.mono_set (Ioi_subset_Ioi (by linarith))
  -- main term
  have hsumF : ∑ m ∈ Ico n M, ∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), F x
      ≤ ∫ x in Ioi (2 * (n : ℝ)), F x := by
    refine sum_setIntegral_le measurableSet_Ioi hFint hFnn (Ico n M)
      (fun _ _ => measurableSet_Ioc)
      (pairwise_disjoint_Ioc_unit (f := fun i : ℕ => 2 * (i : ℝ) + 2) ?_ _) ?_
    · intro i j hij
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
      show 2 * (i : ℝ) + 2 + 1 ≤ 2 * (j : ℝ) + 2
      linarith
    · intro i hi x hx
      have : (n : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
      exact mem_Ioi.mpr (by linarith [hx.1])
  -- error term
  have hs : -(2 * α - 1) - 1 < -1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hsumE : ∑ m ∈ Ico n M, ∫ x in Ioc (m : ℝ) ((m : ℝ) + 1), x ^ (-(2 * α - 1) - 1)
      ≤ ∫ x in Ioi (n : ℝ), x ^ (-(2 * α - 1) - 1) := by
    refine sum_setIntegral_le measurableSet_Ioi (integrableOn_Ioi_rpow_of_lt hs hn0)
      (fun x hx => Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _) (Ico n M)
      (fun _ _ => measurableSet_Ioc)
      (pairwise_disjoint_Ioc_unit (f := fun i : ℕ => (i : ℝ)) ?_ _) ?_
    · intro i j hij
      show (i : ℝ) + 1 ≤ j
      exact_mod_cast hij
    · intro i hi x hx
      have : (n : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
      exact mem_Ioi.mpr (by linarith [hx.1])
  have hIoi : ∫ x in Ioi (n : ℝ), x ^ (-(2 * α - 1) - 1) = (n : ℝ) ^ (-(2 * α - 1)) / (2 * α - 1) := by
    rw [integral_Ioi_rpow_of_lt hs hn0, show -(2 * α - 1) - 1 + 1 = -(2 * α - 1) by ring,
      neg_div_neg_eq]
  have hterm : ∀ m ∈ Finset.Ico n M, ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2
      ≤ 6 * (∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), F x)
        + K ^ 2 * ∫ x in Ioc (m : ℝ) ((m : ℝ) + 1), x ^ (-(2 * α - 1) - 1) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans hn (Finset.mem_Ico.mp hm).1
    have h1 := sample_le_setIntegral χ hα hα1 hint hK0 hK m
    have h2 := rpow_le_setIntegral_Ioc hs hm1
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg K)
    exact le_trans h1 (by simp only [hF]; linarith)
  have hFpos : 0 ≤ ∫ x in Ioi (2 * (n : ℝ)), F x := setIntegral_nonneg measurableSet_Ioi hFnn
  have hnpos : 0 ≤ (n : ℝ) ^ (-(2 * α - 1)) := by positivity
  have hKa : 0 ≤ K ^ 2 / (2 * α - 1) := by positivity
  calc ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2
      ≤ ∑ m ∈ Ico n M, (6 * (∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), F x)
        + K ^ 2 * ∫ x in Ioc (m : ℝ) ((m : ℝ) + 1), x ^ (-(2 * α - 1) - 1)) :=
        Finset.sum_le_sum hterm
    _ = 6 * (∑ m ∈ Ico n M, ∫ x in Ioc (2 * (m : ℝ) + 2) (2 * (m : ℝ) + 2 + 1), F x)
        + K ^ 2 * ∑ m ∈ Ico n M, ∫ x in Ioc (m : ℝ) ((m : ℝ) + 1), x ^ (-(2 * α - 1) - 1) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 6 * (∫ x in Ioi (2 * (n : ℝ)), F x)
        + K ^ 2 * ((n : ℝ) ^ (-(2 * α - 1)) / (2 * α - 1)) := by
        rw [← hIoi]; gcongr
    _ ≤ (6 + K ^ 2 / (2 * α - 1)) * (∫ x in Ioi (2 * (n : ℝ)), F x)
        + (6 + K ^ 2 / (2 * α - 1)) * (n : ℝ) ^ (-(2 * α - 1)) := by
        have : K ^ 2 * ((n : ℝ) ^ (-(2 * α - 1)) / (2 * α - 1))
            = K ^ 2 / (2 * α - 1) * (n : ℝ) ^ (-(2 * α - 1)) := by ring
        rw [this]
        nlinarith [mul_nonneg hKa hFpos]

/-- **Sum to integral** (existential form of `sum_fM_sq_le_integral_of`). -/
theorem sum_fM_sq_le_integral (χ : DirichletCharacter ℂ N) {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≤ 1)
    (hint : IntegrableOn (fun x : ℝ => ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α)) (Ioi 1)) :
    ∃ C, ∀ n M : ℕ, 1 ≤ n →
      ∑ m ∈ Ico n M, ((m : ℝ) + 1) ^ (-(2 * α - 1)) * ‖fM χ (2 * m + 2)‖ ^ 2
        ≤ C * (∫ x in Ioi (2 * (n : ℝ)), ‖fM χ x‖ ^ 2 * x ^ (1 - 2 * α))
          + C * (n : ℝ) ^ (-(2 * α - 1)) := by
  obtain ⟨C0, hC0⟩ := norm_fM_sub_le χ
  exact ⟨_, sum_fM_sq_le_integral_of χ hα hα1 hint hC0⟩

end RiemannLab
