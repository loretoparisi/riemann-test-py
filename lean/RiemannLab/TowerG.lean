import RiemannLab.GRHToNorm
import RiemannLab.MtBounds

/-!
# The discrete twin `G(k)` of `f_χ(2k)` (lemma L5 of the step-3 tower route)

For `β ≥ 0` put `q(β) = (1 - β)/(1 + β)` (`qOf`) and `q_n = q(1/n²)`, so `0 ≤ q_n < 1` for
`n ≥ 2` and `q_1 = q(1) = 0`. The exact coefficient formula of the tower route expresses the
Laguerre coefficients of `f_χ = M̃_χ - C_χ g` through

  `G(k) = Σ_n μ(n)χ(n)/n · (q_n^k - 1) - C_χ (q(1)^k - 1)`   (`Gt`),

a discrete twin of `f_χ(2k)`, since `q_n^k ≈ e^{-2k/n²}`.

**Proved here (no `sorry`, unconditional, any Dirichlet character `χ`).**

* `Gt_summable`: the series defining `G(k)` converges absolutely (`|q_n^k - 1| ≤ 2k/n²`).
* `norm_Gt_succ_sub_le`: `‖G(k+1) - G(k)‖ ≤ C k^{-1/2}` for `k ≥ 1`
  (termwise `q^k (1 - q) ≤ e^{-kβ} · 2β`, using `q(β) ≤ 1 - β ≤ e^{-β}`).
* `norm_Gt_sub_fM_le`: `‖G(k) - f_χ(2k)‖ ≤ C k^{-1/2}` for `k ≥ 1`
  (`|q(β) - e^{-2β}| ≤ β³` for `β ≤ 1/4`, from `Real.exp_bound`, then the mean value bound
  `abs_pow_sub_pow_le`; the term `n = 1`, where `q = 0`, is `e^{-2k}`).
* `norm_fM_sub_le`: `‖f_χ(x) - f_χ(y)‖ ≤ C (y - x) x^{-1/2}` for `1 ≤ x ≤ y ≤ x + 2`
  (`|e^{-βx} - e^{-βy}| ≤ β (y - x) e^{-βx}`).

The `k^{-1/2}` and `x^{-1/2}` rates come from the kernel bounds `s e^{-s²} ≤ 1` and
`s³ e^{-s²} ≤ 1` at `s = √k / n`, which turn each term into `O(k^{-1/2} n^{-2})`. The true rate is
`O(1/k)`; the weaker exponent `1/2` is all the tower argument needs.
-/

open Complex Set Filter

noncomputable section

namespace RiemannLab

variable {N : ℕ}

/-! ### Real inequalities -/

/-- The Cayley parameter `q(β) = (1 - β) / (1 + β)`. -/
def qOf (β : ℝ) : ℝ := (1 - β) / (1 + β)

lemma qOf_one : qOf 1 = 0 := by norm_num [qOf]

lemma qOf_nonneg {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) : 0 ≤ qOf β :=
  div_nonneg (by linarith) (by linarith)

lemma qOf_le_exp {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) : qOf β ≤ Real.exp (-β) := by
  have h : qOf β ≤ 1 - β := by
    rw [qOf, div_le_iff₀ (by linarith)]; nlinarith
  linarith [Real.add_one_le_exp (-β)]

lemma qOf_le_one {β : ℝ} (h0 : 0 ≤ β) : qOf β ≤ 1 := by
  rw [qOf, div_le_one (by linarith)]; linarith

lemma one_sub_qOf_le {β : ℝ} (h0 : 0 ≤ β) : 1 - qOf β ≤ 2 * β := by
  rw [qOf, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by linarith)]; nlinarith

lemma abs_qOf_sub_exp_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1 / 4) :
    |qOf β - Real.exp (-(2 * β))| ≤ β ^ 3 := by
  have hx : |(-2 * β)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hb := Real.exp_bound hx (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num [Nat.factorial] at hb
  rw [abs_of_nonneg h0] at hb
  set E := Real.exp (-(2 * β))
  have hb' := abs_le.mp hb
  have hpos : (0:ℝ) < 1 + β := by linarith
  have key : |(1 - β) - E * (1 + β)| ≤ β ^ 3 * (1 + β) := by
    rw [abs_le]; constructor <;> nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5]
  have : qOf β - E = ((1 - β) - E * (1 + β)) / (1 + β) := by
    rw [qOf]; field_simp
  rw [this, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  exact key

lemma mul_exp_neg_sq_le {s : ℝ} (_hs : 0 ≤ s) : s * Real.exp (-(s ^ 2)) ≤ 1 := by
  have h := Real.add_one_le_exp (s ^ 2)
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  nlinarith [sq_nonneg (s - 1)]

lemma pow_three_mul_exp_neg_sq_le {s : ℝ} (_hs : 0 ≤ s) : s ^ 3 * Real.exp (-(s ^ 2)) ≤ 1 := by
  have h := Real.quadratic_le_exp_of_nonneg (sq_nonneg s)
  rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  nlinarith [sq_nonneg (s - 1), sq_nonneg s]

/-- `|e^{-βx} - e^{-βy}| ≤ β (y - x) e^{-βx}` for `β ≥ 0`, `x ≤ y`. -/
lemma abs_exp_sub_exp_le {β x y : ℝ} (hβ : 0 ≤ β) (hxy : x ≤ y) :
    |Real.exp (-(β * x)) - Real.exp (-(β * y))| ≤ β * (y - x) * Real.exp (-(β * x)) := by
  have hy : Real.exp (-(β * y)) = Real.exp (-(β * x)) * Real.exp (-(β * (y - x))) := by
    rw [← Real.exp_add]; ring_nf
  have h1 := Real.add_one_le_exp (-(β * (y - x)))
  have h2 : Real.exp (-(β * (y - x))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he := Real.exp_pos (-(β * x))
  rw [hy, abs_of_nonneg (by nlinarith)]
  nlinarith

/-! ### Facts about `b n = 1/n²` -/

lemma b_le_one_of_pos {n : ℕ} (hn : 1 ≤ n) : b n ≤ 1 := by
  unfold b; apply inv_le_one_of_one_le₀; have : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

lemma b_le_quarter {n : ℕ} (hn : 2 ≤ n) : b n ≤ 1 / 4 := by
  unfold b; rw [inv_le_comm₀ (by positivity) (by norm_num)]
  have : (2:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

lemma b_one : b 1 = 1 := by simp [b]

lemma b_eq_inv_sq (n : ℕ) : b n = ((n : ℝ)⁻¹) ^ 2 := by simp [b, inv_pow]

/-- Kernel bound: `β e^{-r²β} ≤ r⁻¹ n⁻¹` for `β = 1/n²`, `r > 0`. -/
lemma b_mul_exp_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    b n * Real.exp (-(r ^ 2 * b n)) ≤ r⁻¹ * (n : ℝ)⁻¹ := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set s := r / n with hs
  have hs0 : 0 ≤ s := by positivity
  have hsq : r ^ 2 * b n = s ^ 2 := by rw [b, hs]; field_simp
  have : b n * Real.exp (-(r ^ 2 * b n)) = r⁻¹ * (n : ℝ)⁻¹ * (s * Real.exp (-(s ^ 2))) := by
    rw [hsq, b, hs]; field_simp
  rw [this]
  have := mul_exp_neg_sq_le hs0
  have : 0 ≤ r⁻¹ * (n : ℝ)⁻¹ := by positivity
  nlinarith

/-- Kernel bound: `r² β³ e^{-r²β} ≤ r⁻¹ n⁻³` for `β = 1/n²`, `r > 0`. -/
lemma sq_mul_b_cube_mul_exp_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * b n ^ 3 * Real.exp (-(r ^ 2 * b n)) ≤ r⁻¹ * ((n : ℝ)⁻¹) ^ 3 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set s := r / n with hs
  have hs0 : 0 ≤ s := by positivity
  have hsq : r ^ 2 * b n = s ^ 2 := by rw [b, hs]; field_simp
  have : r ^ 2 * b n ^ 3 * Real.exp (-(r ^ 2 * b n))
      = r⁻¹ * ((n : ℝ)⁻¹) ^ 3 * (s ^ 3 * Real.exp (-(s ^ 2))) := by
    rw [hsq, b, hs]; field_simp
  rw [this]
  have := pow_three_mul_exp_neg_sq_le hs0
  have : 0 ≤ r⁻¹ * ((n : ℝ)⁻¹) ^ 3 := by positivity
  nlinarith

lemma rpow_neg_half_eq {x : ℝ} (hx : 0 ≤ x) : x ^ (-1 / 2 : ℝ) = (Real.sqrt x)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx]; norm_num

/-! ### Generic tools -/

lemma summable_b : Summable b := by
  show Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹)
  exact Real.summable_nat_pow_inv.mpr (by norm_num)

lemma tsum_b_nonneg : 0 ≤ ∑' n, b n := tsum_nonneg fun n => by unfold b; positivity

lemma coef_zero (χ : DirichletCharacter ℂ N) : coef χ 0 = 0 := by simp [coef]

lemma norm_coef_mul_ofReal_le (χ : DirichletCharacter ℂ N) (n : ℕ) {x B : ℝ} (h : |x| ≤ B) :
    ‖coef χ n * (x : ℂ)‖ ≤ (n : ℝ)⁻¹ * B := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (norm_coef_le χ n) h (abs_nonneg _) (by positivity)

lemma norm_tsum_le_mul {f : ℕ → ℂ} {w : ℕ → ℝ} {A : ℝ} (hw : Summable w)
    (h : ∀ n, ‖f n‖ ≤ A * w n) : ‖∑' n, f n‖ ≤ A * ∑' n, w n := by
  have hs : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h (hw.mul_left A)
  calc ‖∑' n, f n‖ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n, A * w n := Summable.tsum_le_tsum h hs (hw.mul_left A)
    _ = A * ∑' n, w n := tsum_mul_left

lemma summable_Mt_terms (χ : DirichletCharacter ℂ N) {x : ℝ} (hx : 0 < x) :
    Summable fun n => coef χ n * g (b n * x) :=
  (summable_term χ hx (θ := 1 / 2) (by norm_num) (by norm_num)).of_norm

/-! ### The discrete twin `G` -/

variable [NeZero N]

/-- `G(k) = Σ_n coef_n (q_n^k - 1) - C_χ (q(1)^k - 1)`, with `q_n = q(1/n²)`; note `q(1) = 0`. -/
def Gt (χ : DirichletCharacter ℂ N) (k : ℕ) : ℂ :=
  ∑' n, coef χ n * ((qOf (b n) : ℂ) ^ k - 1) - Cχ χ * ((qOf 1 : ℂ) ^ k - 1)

omit [NeZero N] in
lemma norm_Gt_term_le (χ : DirichletCharacter ℂ N) (k n : ℕ) :
    ‖coef χ n * ((qOf (b n) : ℂ) ^ k - 1)‖ ≤ 2 * k * b n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coef_zero, b]
  have hb0 : 0 ≤ b n := (b_pos hn.ne').le
  have hb1 := b_le_one_of_pos hn
  have hq0 := qOf_nonneg hb0 hb1
  have hq1 := qOf_le_one hb0
  have hc : ((qOf (b n) : ℂ) ^ k - 1) = ((qOf (b n) ^ k - 1 ^ k : ℝ) : ℂ) := by push_cast; ring
  rw [hc]
  have habs : |qOf (b n) ^ k - 1 ^ k| ≤ 2 * k * b n := by
    refine (abs_pow_sub_pow_le _ _ k).trans ?_
    rw [abs_of_nonneg hq0, abs_one, max_eq_right hq1, one_pow, mul_one,
      abs_of_nonpos (by linarith)]
    have := one_sub_qOf_le hb0
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  refine (norm_coef_mul_ofReal_le χ n habs).trans ?_
  have : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have : 0 ≤ 2 * (k : ℝ) * b n := by positivity
  nlinarith

omit [NeZero N] in
/-- **(i)** The series defining `G(k)` converges absolutely. -/
theorem Gt_summable (χ : DirichletCharacter ℂ N) (k : ℕ) :
    Summable fun n => ‖coef χ n * ((qOf (b n) : ℂ) ^ k - 1)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_Gt_term_le χ k)
    (summable_b.mul_left _)

/-! ### (ii) Increments of `G` -/

omit [NeZero N] in
lemma norm_Gt_incr_term_le (χ : DirichletCharacter ℂ N) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ‖coef χ n * (qOf (b n) : ℂ) ^ (k + 1) - coef χ n * (qOf (b n) : ℂ) ^ k‖
      ≤ 2 * (Real.sqrt k)⁻¹ * b n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coef_zero, b]
  have hb0 : 0 ≤ b n := (b_pos hn.ne').le
  have hb1 := b_le_one_of_pos hn
  have hq0 := qOf_nonneg hb0 hb1
  have hqe := qOf_le_exp hb0 hb1
  have hq1 := qOf_le_one hb0
  have hr : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hr2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have hc : coef χ n * (qOf (b n) : ℂ) ^ (k + 1) - coef χ n * (qOf (b n) : ℂ) ^ k
      = coef χ n * ((qOf (b n) ^ k * (qOf (b n) - 1) : ℝ) : ℂ) := by push_cast; ring
  rw [hc]
  have hqk : qOf (b n) ^ k ≤ Real.exp (-(Real.sqrt k ^ 2 * b n)) := by
    rw [hr2, show -((k : ℝ) * b n) = k * (-b n) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hq0 hqe k
  have hker := b_mul_exp_le hn hr
  have habs : |qOf (b n) ^ k * (qOf (b n) - 1)| ≤ 2 * ((Real.sqrt k)⁻¹ * (n : ℝ)⁻¹) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 k), abs_of_nonpos (by linarith)]
    have h1 := one_sub_qOf_le hb0
    have h2 : 0 ≤ qOf (b n) ^ k := pow_nonneg hq0 k
    have h3 : 0 ≤ 1 - qOf (b n) := by linarith
    calc qOf (b n) ^ k * -(qOf (b n) - 1) ≤ Real.exp (-(Real.sqrt k ^ 2 * b n)) * (2 * b n) := by
          rw [neg_sub]; exact mul_le_mul hqk h1 h3 (Real.exp_pos _).le
      _ = 2 * (b n * Real.exp (-(Real.sqrt k ^ 2 * b n))) := by ring
      _ ≤ 2 * ((Real.sqrt k)⁻¹ * (n : ℝ)⁻¹) := by linarith
  refine (norm_coef_mul_ofReal_le χ n habs).trans (le_of_eq ?_)
  rw [b_eq_inv_sq]; ring

/-- **(ii)** `‖G(k+1) - G(k)‖ ≤ C k^{-1/2}` for `k ≥ 1`. -/
theorem norm_Gt_succ_sub_le_explicit (χ : DirichletCharacter ℂ N) :
    ∀ k : ℕ, 1 ≤ k → ‖Gt χ (k + 1) - Gt χ k‖ ≤ (2 * ∑' n, b n) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  intro k hk
  have hk0 : k ≠ 0 := by omega
  have hsum : ∀ j, Summable fun n => coef χ n * ((qOf (b n) : ℂ) ^ j - 1) :=
    fun j => (Gt_summable χ j).of_norm
  have heq : Gt χ (k + 1) - Gt χ k
      = ∑' n, (coef χ n * (qOf (b n) : ℂ) ^ (k + 1) - coef χ n * (qOf (b n) : ℂ) ^ k) := by
    unfold Gt
    rw [qOf_one, Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero k), zero_pow hk0]
    rw [show ∀ x y : ℂ, x - Cχ χ * (0 - 1) - (y - Cχ χ * (0 - 1)) = x - y by intros; ring,
      ← (hsum (k + 1)).tsum_sub (hsum k)]
    congr 1; ext n; ring
  rw [heq, rpow_neg_half_eq (Nat.cast_nonneg k)]
  calc _ ≤ (2 * (Real.sqrt k)⁻¹) * ∑' n, b n :=
        norm_tsum_le_mul summable_b (norm_Gt_incr_term_le χ hk)
    _ = _ := by ring

/-- Existential form of `norm_Gt_succ_sub_le_explicit`. -/
theorem norm_Gt_succ_sub_le (χ : DirichletCharacter ℂ N) :
    ∃ C, ∀ k : ℕ, 1 ≤ k → ‖Gt χ (k + 1) - Gt χ k‖ ≤ C * (k : ℝ) ^ (-1 / 2 : ℝ) :=
  ⟨_, norm_Gt_succ_sub_le_explicit χ⟩

/-! ### (iii) `G(k)` against `f_χ(2k)` -/

/-- `|q(β)^k - e^{-2kβ}| ≤ 3 r⁻¹ n⁻³` for `β = 1/n²`, `n ≥ 2`, `k = r²`. -/
lemma abs_qOf_pow_sub_exp_le {n : ℕ} (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) :
    |qOf (b n) ^ k - Real.exp (-(b n * (2 * k)))| ≤ 3 * ((Real.sqrt k)⁻¹ * ((n : ℝ)⁻¹) ^ 3) := by
  have hn1 : 1 ≤ n := by omega
  have hb0 : 0 ≤ b n := (b_pos (by omega)).le
  have hb1 := b_le_one_of_pos hn1
  have hb4 := b_le_quarter hn
  have hq0 := qOf_nonneg hb0 hb1
  have hqe := qOf_le_exp hb0 hb1
  have hr : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hr2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  set β := b n
  set E := Real.exp (-(2 * β))
  have hE : Real.exp (-(β * (2 * k))) = E ^ k := by
    rw [show -(β * (2 * k)) = k * (-(2 * β)) by ring, Real.exp_nat_mul]
  have hEe : E ≤ Real.exp (-β) := Real.exp_le_exp.mpr (by linarith)
  have hmax : max |qOf β| |E| ≤ Real.exp (-β) := by
    rw [abs_of_nonneg hq0, abs_of_pos (Real.exp_pos _)]; exact max_le hqe hEe
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hpow : max |qOf β| |E| ^ j ≤ 3 * Real.exp (-(Real.sqrt ((j + 1 : ℕ) : ℝ) ^ 2 * β)) := by
    refine (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax j).trans ?_
    rw [← Real.exp_nat_mul, hr2]
    have : Real.exp (j * -β) = Real.exp (-(((j + 1 : ℕ) : ℝ) * β)) * Real.exp β := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [this]
    have : Real.exp β ≤ 3 := by
      have := Real.exp_one_lt_d9
      have := Real.exp_le_exp.mpr hb1
      linarith
    nlinarith [Real.exp_pos (-(((j + 1 : ℕ) : ℝ) * β))]
  rw [hE]
  have hd := abs_qOf_sub_exp_le hb0 hb4
  have hker := sq_mul_b_cube_mul_exp_le hn1 hr
  rw [hr2] at hker
  have hk0 : (0:ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc |qOf β ^ (j + 1) - E ^ (j + 1)|
      ≤ |qOf β - E| * ((j + 1 : ℕ) : ℝ) * max |qOf β| |E| ^ (j + 1 - 1) := abs_pow_sub_pow_le _ _ _
    _ ≤ β ^ 3 * ((j + 1 : ℕ) : ℝ) * (3 * Real.exp (-(Real.sqrt ((j + 1 : ℕ) : ℝ) ^ 2 * β))) := by
        rw [Nat.add_sub_cancel]
        gcongr
    _ = 3 * (((j + 1 : ℕ) : ℝ) * β ^ 3 * Real.exp (-(((j + 1 : ℕ) : ℝ) * β))) := by rw [hr2]; ring
    _ ≤ _ := by linarith

omit [NeZero N] in
lemma norm_Gt_fM_term_le (χ : DirichletCharacter ℂ N) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ‖coef χ n * ((qOf (b n) : ℂ) ^ k - 1) - coef χ n * g (b n * (2 * k))‖
      ≤ 3 * (Real.sqrt k)⁻¹ * b n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coef_zero, b]
  have hr : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have hc : coef χ n * ((qOf (b n) : ℂ) ^ k - 1) - coef χ n * g (b n * (2 * k))
      = coef χ n * ((qOf (b n) ^ k - Real.exp (-(b n * (2 * k))) : ℝ) : ℂ) := by
    simp only [g]; push_cast; ring
  rw [hc]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hinv0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hinv1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn'
  have hri : 0 < (Real.sqrt k)⁻¹ := inv_pos.mpr hr
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · -- `q(1) = 0`
    have hker := b_mul_exp_le le_rfl hr
    rw [Real.sq_sqrt (Nat.cast_nonneg k), b_one] at hker
    have habs : |qOf (b 1) ^ k - Real.exp (-(b 1 * (2 * k)))| ≤ (Real.sqrt k)⁻¹ := by
      rw [b_one, qOf_one, zero_pow (by omega), zero_sub, abs_neg,
        abs_of_pos (Real.exp_pos _)]
      have : Real.exp (-(1 * (2 * (k : ℝ)))) ≤ Real.exp (-(k * 1)) :=
        Real.exp_le_exp.mpr (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
      simp only [Nat.cast_one, inv_one, mul_one, one_mul] at hker this ⊢
      linarith
    refine (norm_coef_mul_ofReal_le χ 1 habs).trans ?_
    rw [b_one]; simp only [Nat.cast_one, inv_one]; linarith
  · have habs := abs_qOf_pow_sub_exp_le h2 hk
    refine (norm_coef_mul_ofReal_le χ n habs).trans ?_
    rw [b_eq_inv_sq]
    have : (n : ℝ)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hinv0 hinv1
    have e : (n : ℝ)⁻¹ * (3 * ((Real.sqrt k)⁻¹ * (n : ℝ)⁻¹ ^ 3))
        = 3 * (Real.sqrt k)⁻¹ * (n : ℝ)⁻¹ ^ 2 * (n : ℝ)⁻¹ ^ 2 := by ring
    rw [e]
    have : 0 ≤ 3 * (Real.sqrt k)⁻¹ * (n : ℝ)⁻¹ ^ 2 := by positivity
    nlinarith

/-- **(iii)** `‖G(k) - f_χ(2k)‖ ≤ C k^{-1/2}` for `k ≥ 1`. -/
theorem norm_Gt_sub_fM_le_explicit (χ : DirichletCharacter ℂ N) :
    ∀ k : ℕ, 1 ≤ k → ‖Gt χ k - fM χ (2 * k)‖ ≤ (3 * ∑' n, b n + ‖Cχ χ‖) * (k : ℝ) ^ (-1 / 2 : ℝ) := by
  intro k hk
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0:ℝ) < 2 * k := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hr : 0 < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  have heq : Gt χ k - fM χ (2 * k)
      = ∑' n, (coef χ n * ((qOf (b n) : ℂ) ^ k - 1) - coef χ n * g (b n * (2 * k)))
        - Cχ χ * (-((Real.exp (-(2 * k)) : ℝ) : ℂ)) := by
    unfold Gt fM Mt
    rw [(Gt_summable χ k).of_norm.tsum_sub (summable_Mt_terms χ hkpos), qOf_one,
      Complex.ofReal_zero, zero_pow hk0]
    simp only [g]; push_cast; ring
  rw [heq, rpow_neg_half_eq (Nat.cast_nonneg k)]
  have h1 := norm_tsum_le_mul summable_b (norm_Gt_fM_term_le χ hk)
  have h2 : ‖Cχ χ * (-((Real.exp (-(2 * k)) : ℝ) : ℂ))‖ ≤ ‖Cχ χ‖ * (Real.sqrt k)⁻¹ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    gcongr
    have hker := b_mul_exp_le le_rfl hr
    rw [Real.sq_sqrt (Nat.cast_nonneg k), b_one] at hker
    simp only [Nat.cast_one, inv_one, mul_one, one_mul] at hker
    have : Real.exp (-(2 * (k : ℝ))) ≤ Real.exp (-k) :=
      Real.exp_le_exp.mpr (by have : (0:ℝ) ≤ k := Nat.cast_nonneg k; linarith)
    linarith
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ 3 * (Real.sqrt k)⁻¹ * ∑' n, b n + ‖Cχ χ‖ * (Real.sqrt k)⁻¹ := add_le_add h1 h2
    _ = _ := by ring

/-- Existential form of `norm_Gt_sub_fM_le_explicit`. -/
theorem norm_Gt_sub_fM_le (χ : DirichletCharacter ℂ N) :
    ∃ C, ∀ k : ℕ, 1 ≤ k → ‖Gt χ k - fM χ (2 * k)‖ ≤ C * (k : ℝ) ^ (-1 / 2 : ℝ) :=
  ⟨_, norm_Gt_sub_fM_le_explicit χ⟩

/-! ### (iv) Lipschitz bound for `f_χ` -/

omit [NeZero N] in
lemma norm_fM_lip_term_le (χ : DirichletCharacter ℂ N) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (n : ℕ) : ‖coef χ n * g (b n * x) - coef χ n * g (b n * y)‖
      ≤ (y - x) * (Real.sqrt x)⁻¹ * b n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coef_zero, b]
  have hb0 : 0 ≤ b n := (b_pos hn.ne').le
  have hr : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hc : coef χ n * g (b n * x) - coef χ n * g (b n * y)
      = coef χ n * ((Real.exp (-(b n * x)) - Real.exp (-(b n * y)) : ℝ) : ℂ) := by
    simp only [g]; push_cast; ring
  rw [hc]
  have hker := b_mul_exp_le hn hr
  rw [Real.sq_sqrt hx.le, mul_comm x] at hker
  have habs : |Real.exp (-(b n * x)) - Real.exp (-(b n * y))|
      ≤ (y - x) * ((Real.sqrt x)⁻¹ * (n : ℝ)⁻¹) := by
    refine (abs_exp_sub_exp_le hb0 hxy).trans ?_
    have : 0 ≤ y - x := by linarith
    calc b n * (y - x) * Real.exp (-(b n * x)) = (y - x) * (b n * Real.exp (-(b n * x))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hker this
  refine (norm_coef_mul_ofReal_le χ n habs).trans (le_of_eq ?_)
  rw [b_eq_inv_sq]; ring

/-- **(iv)** `‖f_χ(x) - f_χ(y)‖ ≤ C (y - x) x^{-1/2}` for `1 ≤ x ≤ y ≤ x + 2`. -/
theorem norm_fM_sub_le_explicit (χ : DirichletCharacter ℂ N) :
    ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖fM χ x - fM χ y‖ ≤ (∑' n, b n + ‖Cχ χ‖) * (y - x) * x ^ (-1 / 2 : ℝ) := by
  intro x y hx hxy _
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hr : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have heq : fM χ x - fM χ y
      = ∑' n, (coef χ n * g (b n * x) - coef χ n * g (b n * y))
        - Cχ χ * ((Real.exp (-(1 * x)) - Real.exp (-(1 * y)) : ℝ) : ℂ) := by
    unfold fM Mt
    rw [(summable_Mt_terms χ hx0).tsum_sub (summable_Mt_terms χ hy0)]
    have : g x - g y = ((Real.exp (-(1 * x)) - Real.exp (-(1 * y)) : ℝ) : ℂ) := by
      simp only [g, one_mul]; push_cast; ring
    linear_combination (-Cχ χ) * this
  rw [heq, rpow_neg_half_eq hx0.le]
  have h1 := norm_tsum_le_mul summable_b (norm_fM_lip_term_le χ hx0 hxy)
  have h2 : ‖Cχ χ * ((Real.exp (-(1 * x)) - Real.exp (-(1 * y)) : ℝ) : ℂ)‖
      ≤ ‖Cχ χ‖ * ((y - x) * (Real.sqrt x)⁻¹) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    refine (abs_exp_sub_exp_le zero_le_one hxy).trans ?_
    have hker := b_mul_exp_le le_rfl hr
    rw [Real.sq_sqrt hx0.le, b_one] at hker
    simp only [Nat.cast_one, inv_one, mul_one, one_mul] at hker ⊢
    have : 0 ≤ y - x := by linarith
    nlinarith
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ (y - x) * (Real.sqrt x)⁻¹ * ∑' n, b n + ‖Cχ χ‖ * ((y - x) * (Real.sqrt x)⁻¹) :=
        add_le_add h1 h2
    _ = _ := by ring

/-- Existential form of `norm_fM_sub_le_explicit`. -/
theorem norm_fM_sub_le (χ : DirichletCharacter ℂ N) :
    ∃ C, ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x + 2 →
      ‖fM χ x - fM χ y‖ ≤ C * (y - x) * x ^ (-1 / 2 : ℝ) :=
  ⟨_, norm_fM_sub_le_explicit χ⟩

end RiemannLab
