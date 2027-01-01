import RiemannLab.Counterterm
import RiemannLab.GammaBounds

/-!
# Truncated Gram matrices of the counterterm and removal of the cutoff

Write `μ` for the Möbius function and, for a cutoff `M`,

* `truncGramH χ M s = Γ(s) (Σ_{1 ≤ n ≤ M} μ(n) χ(n) n^{-(1-2s)} − C_χ)`, the Dirichlet-polynomial
  truncation of `H(s) = Γ(s) (1/L(1-2s, χ) − 1/L(1, χ))` (`H_eq`, `C_χ = 1/L(1, χ)`);
* `truncGram χ M a b = (1/2π) ∫ truncGramH χ M (1-a+iy) · conj (truncGramH χ M (1-b+iy)) dy`.

**Proved here (no `sorry`, no hypothesis on the zeros of `L`).**

* `gramCutoffPSD_of_tendsto`: an entrywise limit of positive semidefinite matrices is positive
  semidefinite; `gramCutoff_two_of_tendsto` is the 2×2 Cauchy–Schwarz form
  `|X_M|² ≤ A_M B_M ⇒ |X|² ≤ A B`.
* `gramCutoffGram_quadForm`, `gramCutoffGram_psd`: the Gram matrix `∫ f_j conj f_k` of `L²`
  functions on `ℝ` is positive semidefinite (`Σ conj z_j G_jk z_k = ∫ |Σ conj z_j f_j|²`);
  `gramCutoff_norm_sq_integral_mul_conj_le` is the 2×2 Cauchy–Schwarz inequality.
* `truncGramH_line_memLp`, `truncGram_integrable`: unconditionally, `truncGramH χ M` is `L²` on
  every line `Re s = σ ∈ (0, 1/2]` (vertical decay of `Γ`, `norm_Gamma_le_exp`; a Dirichlet
  polynomial is bounded on vertical lines), so the Gram integrand is integrable for
  `a, b ∈ (3/4, 1)`.
* `truncGram_psd`, `truncGram_norm_sq_le`: every truncated Gram matrix is positive semidefinite,
  in particular `|truncGram a b|² ≤ truncGram a a · truncGram b b`.
* `truncGram_cutoff_removal`: if `truncGram χ M a a → 𝓒(a)`, `truncGram χ M b b → 𝓒(b)` and
  `truncGram χ M a b → 𝓒((a+b)/2)` as `M → ∞`, then `𝓒((a+b)/2)² ≤ 𝓒(a) 𝓒(b)`.
  `truncGram_pick_of_tendsto` and `counterterm_gram_psd_of_tendsto` are the all-pairs and
  all-finite-families forms.

**Not proved.** The convergence hypotheses of the cutoff-removal theorem (they need the
convergence of `Σ μ(n) χ(n) n^{-w}` to `1/L(w, χ)` in `L²` of the line `Re w = 2α − 1 < 1/2`,
which is where the zeros of `L` enter).
-/

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped ComplexConjugate

noncomputable section

namespace RiemannLab

/-! ### (1) Positive semidefiniteness is closed under entrywise limits -/

/-- A complex matrix `G` is positive semidefinite: `0 ≤ Re Σ_{j,k} conj z_j G_jk z_k` for all `z`. -/
def gramCutoffPSD {n : ℕ} (G : Fin n → Fin n → ℂ) : Prop :=
  ∀ z : Fin n → ℂ, 0 ≤ (∑ j, ∑ k, conj (z j) * G j k * z k).re

/-- An entrywise limit of positive semidefinite matrices is positive semidefinite. -/
theorem gramCutoffPSD_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {n : ℕ}
    {G : ι → Fin n → Fin n → ℂ} {P : Fin n → Fin n → ℂ} (hG : ∀ i, gramCutoffPSD (G i))
    (hlim : ∀ j k, Tendsto (fun i => G i j k) l (𝓝 (P j k))) : gramCutoffPSD P := by
  intro z
  have h : Tendsto (fun i => (∑ j, ∑ k, conj (z j) * G i j k * z k).re) l
      (𝓝 (∑ j, ∑ k, conj (z j) * P j k * z k).re) := by
    refine (Complex.continuous_re.tendsto _).comp ?_
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_
    exact ((hlim j k).const_mul _).mul_const _
  exact ge_of_tendsto' h fun i => hG i z

/-- The 2×2 form: limits of `|X_i|² ≤ A_i B_i` satisfy the same inequality. -/
theorem gramCutoff_two_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {A B : ι → ℝ} {X : ι → ℂ} {A₀ B₀ : ℝ} {X₀ : ℂ}
    (hA : Tendsto A l (𝓝 A₀)) (hB : Tendsto B l (𝓝 B₀)) (hX : Tendsto X l (𝓝 X₀))
    (h : ∀ i, ‖X i‖ ^ 2 ≤ A i * B i) : ‖X₀‖ ^ 2 ≤ A₀ * B₀ :=
  le_of_tendsto_of_tendsto' (hX.norm.pow 2) (hA.mul hB) h

/-! ### (2) Gram matrices of `L²` functions -/

/-- The Gram matrix `G_jk = ∫ f_j conj f_k` of a finite family of functions on `ℝ`. -/
def gramCutoffGram {n : ℕ} (f : Fin n → ℝ → ℂ) (j k : Fin n) : ℂ :=
  ∫ y : ℝ, f j y * conj (f k y)

lemma gramCutoff_integrable_mul_conj {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun y => f y * conj (g y)) :=
  hf.integrable_mul hg.star

/-- `Σ_{j,k} conj z_j G_jk z_k = ∫ |Σ_j conj z_j f_j|²`. -/
theorem gramCutoffGram_quadForm {n : ℕ} {f : Fin n → ℝ → ℂ} (hf : ∀ j, MemLp (f j) 2)
    (z : Fin n → ℂ) :
    ∑ j, ∑ k, conj (z j) * gramCutoffGram f j k * z k
      = ∫ y : ℝ, ((‖∑ j, conj (z j) * f j y‖ ^ 2 : ℝ) : ℂ) := by
  have hint : ∀ j k, Integrable (fun y => conj (z j) * (f j y * conj (f k y)) * z k) :=
    fun j k => ((gramCutoff_integrable_mul_conj (hf j) (hf k)).const_mul _).mul_const _
  calc ∑ j, ∑ k, conj (z j) * gramCutoffGram f j k * z k
      = ∑ j, ∑ k, ∫ y, conj (z j) * (f j y * conj (f k y)) * z k := by
        simp only [gramCutoffGram, integral_const_mul, integral_mul_const]
    _ = ∫ y, ∑ j, ∑ k, conj (z j) * (f j y * conj (f k y)) * z k := by
        rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum _ fun k _ => hint j k]
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [map_mul, Complex.conj_conj]
        ring

/-- The Gram matrix of `L²` functions is positive semidefinite. -/
theorem gramCutoffGram_psd {n : ℕ} {f : Fin n → ℝ → ℂ} (hf : ∀ j, MemLp (f j) 2) :
    gramCutoffPSD (gramCutoffGram f) := by
  intro z
  rw [gramCutoffGram_quadForm hf z, integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun y => sq_nonneg _

/-- Cauchy–Schwarz: `|∫ f conj g|² ≤ ∫ |f|² ∫ |g|²` for `f, g ∈ L²(ℝ)`. -/
theorem gramCutoff_norm_sq_integral_mul_conj_le {f g : ℝ → ℂ} (hf : MemLp f 2)
    (hg : MemLp g 2) :
    ‖∫ y : ℝ, f y * conj (g y)‖ ^ 2 ≤ (∫ y : ℝ, ‖f y‖ ^ 2) * ∫ y : ℝ, ‖g y‖ ^ 2 := by
  set F := hf.toLp f
  set G := hg.toLp g
  have hin : inner ℂ G F = ∫ y : ℝ, f y * conj (g y) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with y h1 h2
    rw [h1, h2, RCLike.inner_apply']
    ring
  have hn : ∀ {u : ℝ → ℂ} (hu : MemLp u 2), ‖hu.toLp u‖ ^ 2 = ∫ y : ℝ, ‖u y‖ ^ 2 := by
    intro u hu
    rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def]
    have : ∫ y : ℝ, inner ℂ ((hu.toLp u) y) ((hu.toLp u) y) = ((∫ y : ℝ, ‖u y‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp] with y h1
      rw [h1, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [this]
    rfl
  calc ‖∫ y : ℝ, f y * conj (g y)‖ ^ 2 = ‖inner ℂ G F‖ ^ 2 := by rw [hin]
    _ ≤ (‖G‖ * ‖F‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm G F) 2
    _ = _ := by rw [mul_pow, hn hf, hn hg]; ring

/-! ### (3) The truncated Gram matrix of the counterterm -/

variable {N : ℕ} [NeZero N]

/-- The Dirichlet-polynomial truncation of `H(s) = Γ(s) (1/L(1-2s, χ) − C_χ)` at cutoff `M`. -/
def truncGramH (χ : DirichletCharacter ℂ N) (M : ℕ) (s : ℂ) : ℂ :=
  Gamma s * ((∑ n ∈ Finset.Icc 1 M,
    ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n * (n : ℂ) ^ (-(1 - 2 * s))) - Cχ χ)

/-- The truncated Gram entry `(1/2π) ∫ H_M(1-a+iy) conj H_M(1-b+iy) dy`. -/
def truncGram (χ : DirichletCharacter ℂ N) (M : ℕ) (a b : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ,
    truncGramH χ M ((1 - a : ℝ) + y * I) * conj (truncGramH χ M ((1 - b : ℝ) + y * I))

lemma truncGramH_line_continuous (χ : DirichletCharacter ℂ N) (M : ℕ) {σ : ℝ} (h0 : 0 < σ) :
    Continuous fun y : ℝ => truncGramH χ M (σ + y * I) := by
  have hl : Continuous fun y : ℝ => (σ : ℂ) + y * I := by fun_prop
  have hG : Continuous fun y : ℝ => Gamma ((σ : ℂ) + y * I) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    refine (Complex.differentiableAt_Gamma _ fun m hm => ?_).continuousAt.comp hl.continuousAt
    have := congrArg Complex.re hm
    simp at this
    linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  refine hG.mul ((continuous_finsetSum _ fun n hn => ?_).sub continuous_const)
  refine continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl ?_))
  have : 1 ≤ n := (Finset.mem_Icc.1 hn).1
  exact_mod_cast (by omega : n ≠ 0)

/-- On a line `Re s = σ ∈ (0, 1/2]`, `|H_M(σ+iy)| ≤ K e^{-π|y|/2}`. -/
lemma truncGramH_line_norm_le (χ : DirichletCharacter ℂ N) (M : ℕ) {σ : ℝ} (h0 : 0 < σ)
    (h1 : σ ≤ 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : ℝ,
      ‖truncGramH χ M (σ + y * I)‖ ≤ K * Real.exp (-(Real.pi * |y|) / 2) := by
  set D : ℝ := (∑ n ∈ Finset.Icc 1 M,
    ‖((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖ * (n : ℝ) ^ (2 * σ - 1)) + ‖Cχ χ‖ with hD
  have hD0 : 0 ≤ D := by
    refine add_nonneg (Finset.sum_nonneg fun n _ => ?_) (norm_nonneg _)
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hΓ0 : 0 ≤ Real.Gamma σ := (Real.Gamma_pos_of_pos h0).le
  refine ⟨Real.Gamma σ * Real.sqrt 2 * D, by positivity, fun y => ?_⟩
  have hsum : ‖(∑ n ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n *
      (n : ℂ) ^ (-(1 - 2 * ((σ : ℂ) + y * I)))) - Cχ χ‖ ≤ D := by
    have hs : ‖∑ n ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n *
        (n : ℂ) ^ (-(1 - 2 * ((σ : ℂ) + y * I)))‖ ≤ ∑ n ∈ Finset.Icc 1 M,
        ‖((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n‖ * (n : ℝ) ^ (2 * σ - 1) := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun n hn => ?_))
      have hn : 0 < n := (Finset.mem_Icc.1 hn).1
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn]
      congr 2
      simp
    linarith [hD, norm_sub_le (∑ n ∈ Finset.Icc 1 M, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * χ n *
        (n : ℂ) ^ (-(1 - 2 * ((σ : ℂ) + y * I)))) (Cχ χ)]
  rw [truncGramH, norm_mul]
  calc ‖Gamma ((σ : ℂ) + y * I)‖ * ‖_‖
      ≤ (Real.Gamma σ * Real.sqrt 2 * Real.exp (-(Real.pi * |y|) / 2)) * D :=
        mul_le_mul (norm_Gamma_le_exp y h0 h1) hsum (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- `e^{-π|y|} ≤ (1 + y²)⁻¹`. -/
lemma truncGram_exp_sq_le (y : ℝ) :
    Real.exp (-(Real.pi * |y|) / 2) ^ 2 ≤ (1 + y ^ 2)⁻¹ := by
  have he : Real.exp (-(Real.pi * |y|) / 2) ^ 2 = (Real.exp (Real.pi * |y|))⁻¹ := by
    rw [sq, ← Real.exp_add, ← Real.exp_neg]
    ring_nf
  rw [he]
  have hx : 0 ≤ Real.pi * |y| := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have h2 : (Real.pi * |y|) ^ 2 = Real.pi ^ 2 * y ^ 2 := by rw [mul_pow, sq_abs]
  have h3 : 2 * y ^ 2 ≤ Real.pi ^ 2 * y ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [Real.two_le_pi]) (sq_nonneg y)
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- **Unconditional `L²` bound**: `y ↦ H_M(σ + iy)` is in `L²(ℝ)` for `σ ∈ (0, 1/2]`. -/
theorem truncGramH_line_memLp (χ : DirichletCharacter ℂ N) (M : ℕ) {σ : ℝ} (h0 : 0 < σ)
    (h1 : σ ≤ 1 / 2) : MemLp (fun y : ℝ => truncGramH χ M (σ + y * I)) 2 := by
  obtain ⟨K, hK, hb⟩ := truncGramH_line_norm_le χ M h0 h1
  have hc := truncGramH_line_continuous χ M h0
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine (integrable_inv_one_add_sq.const_mul (K ^ 2)).mono' (hc.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖truncGramH χ M (σ + y * I)‖ ^ 2 ≤ (K * Real.exp (-(Real.pi * |y|) / 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hb y) 2
    _ = K ^ 2 * Real.exp (-(Real.pi * |y|) / 2) ^ 2 := by ring
    _ ≤ K ^ 2 * (1 + y ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (truncGram_exp_sq_le y) (sq_nonneg K)

lemma truncGram_node_memLp (χ : DirichletCharacter ℂ N) (M : ℕ) {a : ℝ}
    (ha : a ∈ Ioo (3 / 4 : ℝ) 1) :
    MemLp (fun y : ℝ => truncGramH χ M ((1 - a : ℝ) + y * I)) 2 :=
  truncGramH_line_memLp χ M (by linarith [ha.2]) (by linarith [ha.1])

/-- **Unconditional integrability** of the truncated Gram integrand, `a, b ∈ (3/4, 1)`. -/
theorem truncGram_integrable (χ : DirichletCharacter ℂ N) (M : ℕ) {a b : ℝ}
    (ha : a ∈ Ioo (3 / 4 : ℝ) 1) (hb : b ∈ Ioo (3 / 4 : ℝ) 1) :
    Integrable (fun y : ℝ =>
      truncGramH χ M ((1 - a : ℝ) + y * I) * conj (truncGramH χ M ((1 - b : ℝ) + y * I))) :=
  gramCutoff_integrable_mul_conj (truncGram_node_memLp χ M ha) (truncGram_node_memLp χ M hb)

/-- The diagonal entries are real: `truncGram χ M a a = (1/2π) ∫ |H_M(1-a+iy)|²`. -/
lemma truncGram_self (χ : DirichletCharacter ℂ N) (M : ℕ) (a : ℝ) :
    truncGram χ M a a =
      (((1 / (2 * Real.pi)) * ∫ y : ℝ, ‖truncGramH χ M ((1 - a : ℝ) + y * I)‖ ^ 2 : ℝ) : ℂ) := by
  rw [truncGram]
  simp_rw [Complex.mul_conj']
  rw [show (fun y : ℝ => ((‖truncGramH χ M ((1 - a : ℝ) + y * I)‖ : ℂ) ^ 2)) =
      fun y : ℝ => ((‖truncGramH χ M ((1 - a : ℝ) + y * I)‖ ^ 2 : ℝ) : ℂ) by
    funext y; push_cast; ring, integral_complex_ofReal]
  push_cast
  ring

/-- **Every truncated Gram matrix is positive semidefinite** (nodes in `(3/4, 1)`, no hypothesis
on the zeros of `L`). -/
theorem truncGram_psd (χ : DirichletCharacter ℂ N) (M : ℕ) {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1) :
    gramCutoffPSD (fun j k => truncGram χ M (a j) (a k)) := by
  intro z
  set f : Fin n → ℝ → ℂ := fun j y => truncGramH χ M ((1 - a j : ℝ) + y * I) with hf
  have hG := gramCutoffGram_psd (f := f) (fun j => truncGram_node_memLp χ M (ha j)) z
  have : ∑ j, ∑ k, conj (z j) * truncGram χ M (a j) (a k) * z k =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑ j, ∑ k, conj (z j) * gramCutoffGram f j k * z k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [truncGram, gramCutoffGram, hf]
    push_cast
    ring
  rw [this, Complex.re_ofReal_mul]
  exact mul_nonneg (by positivity) hG

/-- The 2×2 form: `|truncGram a b|² ≤ truncGram a a · truncGram b b`. -/
theorem truncGram_norm_sq_le (χ : DirichletCharacter ℂ N) (M : ℕ) {a b : ℝ}
    (ha : a ∈ Ioo (3 / 4 : ℝ) 1) (hb : b ∈ Ioo (3 / 4 : ℝ) 1) :
    ‖truncGram χ M a b‖ ^ 2 ≤ (truncGram χ M a a).re * (truncGram χ M b b).re := by
  rw [truncGram_self, truncGram_self, Complex.ofReal_re, Complex.ofReal_re, truncGram, norm_mul,
    mul_pow]
  have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hc]
  have hcs := gramCutoff_norm_sq_integral_mul_conj_le (truncGram_node_memLp χ M ha)
    (truncGram_node_memLp χ M hb)
  have hpos : 0 ≤ (1 / (2 * Real.pi)) ^ 2 := sq_nonneg _
  calc (1 / (2 * Real.pi)) ^ 2 * ‖∫ y : ℝ, truncGramH χ M ((1 - a : ℝ) + y * I) *
        conj (truncGramH χ M ((1 - b : ℝ) + y * I))‖ ^ 2
      ≤ (1 / (2 * Real.pi)) ^ 2 * ((∫ y : ℝ, ‖truncGramH χ M ((1 - a : ℝ) + y * I)‖ ^ 2) *
          ∫ y : ℝ, ‖truncGramH χ M ((1 - b : ℝ) + y * I)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hpos
    _ = _ := by ring

/-! ### (4) Removing the cutoff -/

/-- **Cutoff removal.** If the truncated Gram entries converge to the counterterm values
(`truncGram a a → 𝓒(a)`, `truncGram b b → 𝓒(b)`, `truncGram a b → 𝓒((a+b)/2)`), then the two-node
Pick inequality `𝓒((a+b)/2)² ≤ 𝓒(a) 𝓒(b)` holds. -/
theorem truncGram_cutoff_removal (χ : DirichletCharacter ℂ N) {a b : ℝ}
    (ha : a ∈ Ioo (3 / 4 : ℝ) 1) (hb : b ∈ Ioo (3 / 4 : ℝ) 1)
    (hA : Tendsto (fun M => truncGram χ M a a) atTop (𝓝 (counterterm χ a : ℂ)))
    (hB : Tendsto (fun M => truncGram χ M b b) atTop (𝓝 (counterterm χ b : ℂ)))
    (hX : Tendsto (fun M => truncGram χ M a b) atTop (𝓝 (counterterm χ ((a + b) / 2) : ℂ))) :
    counterterm χ ((a + b) / 2) ^ 2 ≤ counterterm χ a * counterterm χ b := by
  have h := gramCutoff_two_of_tendsto ((Complex.continuous_re.tendsto _).comp hA)
    ((Complex.continuous_re.tendsto _).comp hB) hX fun M => truncGram_norm_sq_le χ M ha hb
  simpa [Complex.norm_real, sq_abs] using h

/-- The all-pairs form: if every truncated Gram entry converges to the counterterm at the
midpoint, the two-node Pick inequality holds on all of `(3/4, 1)`. -/
theorem truncGram_pick_of_tendsto (χ : DirichletCharacter ℂ N)
    (hlim : ∀ a b : ℝ, a ∈ Ioo (3 / 4 : ℝ) 1 → b ∈ Ioo (3 / 4 : ℝ) 1 →
      Tendsto (fun M => truncGram χ M a b) atTop (𝓝 (counterterm χ ((a + b) / 2) : ℂ))) :
    ∀ a b : ℝ, a ∈ Ioo (3 / 4 : ℝ) 1 → b ∈ Ioo (3 / 4 : ℝ) 1 →
      counterterm χ ((a + b) / 2) ^ 2 ≤ counterterm χ a * counterterm χ b := by
  intro a b ha hb
  have hA := hlim a a ha ha
  have hB := hlim b b hb hb
  rw [add_self_div_two] at hA hB
  exact truncGram_cutoff_removal χ ha hb hA hB (hlim a b ha hb)

/-- The finite-family form: under the same convergence, the matrix `𝓒((a_j + a_k)/2)` is
positive semidefinite for every finite family of nodes in `(3/4, 1)`. -/
theorem counterterm_gram_psd_of_tendsto (χ : DirichletCharacter ℂ N) {n : ℕ} (a : Fin n → ℝ)
    (ha : ∀ j, a j ∈ Ioo (3 / 4 : ℝ) 1)
    (hlim : ∀ j k, Tendsto (fun M => truncGram χ M (a j) (a k)) atTop
      (𝓝 (counterterm χ ((a j + a k) / 2) : ℂ))) :
    gramCutoffPSD (fun j k => (counterterm χ ((a j + a k) / 2) : ℂ)) :=
  gramCutoffPSD_of_tendsto (fun M => truncGram_psd χ M a ha) hlim

end RiemannLab
