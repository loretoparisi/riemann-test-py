import RiemannLab.CosPolySharpAll

/-!
# Sharpness of the Fejér–Egerváry–Szász bound in every degree (classical)

CLASSICAL batch; unconditional; not progress on PickHypF or GRH.
(A formalisation of a known result, Step 5 batch, 1 Jan 2027.)

`CosPolySharpAll.lean` proves `|a₁| ≤ 2 cos(π/(n+2)) a₀` for every nonnegative cosine polynomial
of degree `n ≥ 1`; `CosPolySharp.lean` proves that the constant is attained only for `n ≤ 4`.
Here we prove that it is attained in every degree `n ≥ 1` (`cosPolySharpAll_sharp`), so the constant
`2 cos(π/(n+2))` is optimal for every `n`.

The extremal polynomial is the squared modulus
`P(θ) = |∑_{k=0}^{n} sin((k+1)h) e^{ikθ}|²`, `h = π/(n+2)`:

* `cosPolySharpAll_sq_add_sq`: for any real sequence `c` and `N`,
  `(∑_{k<N} c_k cos kθ)² + (∑_{k<N} c_k sin kθ)² = ∑_{m<N} w_m D_m cos mθ`, with
  `D_m = ∑_{k<N-m} c_k c_{k+m}`, `w₀ = 1`, `w_m = 2` (`m ≥ 1`); so `P` is a cosine polynomial of
  degree `n` and `P ≥ 0`;
* `cosPolySharpAll_eigen_sum`: since `t_k = sin(kh)` satisfies `t_k + t_{k+2} = 2 cos h · t_{k+1}`
  and `t_0 = t_{n+2} = 0` (the Dirichlet eigenvector of the path), `D₁ = cos h · D₀`,
  i.e. `a₁ = 2 cos h · a₀`.

Real analysis only; nothing about zeros of `ζ` or `L(s, χ)`.
-/

namespace RiemannLab

open Real Finset

/-- `D_N(c, m) = ∑_{k<N-m} c_k c_{k+m}`. -/
noncomputable def cosPolySharpAll_autocorr (c : ℕ → ℝ) (N m : ℕ) : ℝ :=
  ∑ k ∈ range (N - m), c k * c (k + m)

/-- Coefficients of `|∑_{k<N} c_k e^{ikθ}|²` as a cosine polynomial. -/
noncomputable def cosPolySharpAll_sqCoeff (c : ℕ → ℝ) (N m : ℕ) : ℝ :=
  (if m = 0 then 1 else 2) * cosPolySharpAll_autocorr c N m

lemma cosPolySharpAll_autocorr_succ (c : ℕ → ℝ) (N m : ℕ) (hm : m ≤ N) :
    cosPolySharpAll_autocorr c (N + 1) m =
      cosPolySharpAll_autocorr c N m + c (N - m) * c N := by
  unfold cosPolySharpAll_autocorr
  rw [show N + 1 - m = (N - m) + 1 by omega, sum_range_succ, show N - m + m = N by omega]

lemma cosPolySharpAll_autocorr_self (c : ℕ → ℝ) (N : ℕ) :
    cosPolySharpAll_autocorr c N N = 0 := by
  simp [cosPolySharpAll_autocorr]

/-- `∑_{m<N+1} w_m c_{N-m} c_N cos(mθ) = c_N² + 2 c_N ∑_{k<N} c_k cos((N-k)θ)`. -/
lemma cosPolySharpAll_new_terms (c : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
    ∑ m ∈ range (N + 1), (if m = 0 then (1 : ℝ) else 2) * (c (N - m) * c N) * cos (m * θ) =
      c N ^ 2 + 2 * c N * ∑ k ∈ range N, c k * cos (((N : ℝ) - k) * θ) := by
  rw [sum_range_succ']
  simp only [Nat.succ_ne_zero, ite_false, Nat.sub_zero, ite_true, Nat.cast_zero, zero_mul, cos_zero]
  have hr := sum_range_reflect (fun k => c k * cos (((N : ℝ) - k) * θ)) N
  rw [← hr, mul_sum]
  have : ∑ i ∈ range N, 2 * (c (N - (i + 1)) * c N) * cos (((i + 1 : ℕ) : ℝ) * θ) =
      ∑ j ∈ range N, 2 * c N * (c (N - 1 - j) * cos (((N : ℝ) - ((N - 1 - j : ℕ) : ℝ)) * θ)) := by
    refine sum_congr rfl (fun i hi => ?_)
    have hi' := mem_range.mp hi
    have e1 : N - (i + 1) = N - 1 - i := by omega
    have e2 : ((N : ℝ) - ((N - 1 - i : ℕ) : ℝ)) = ((i + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e1, e2]
    ring
  rw [this]
  ring

/-- **Squared modulus as a cosine polynomial.** -/
theorem cosPolySharpAll_sq_add_sq (c : ℕ → ℝ) (N : ℕ) (θ : ℝ) :
    (∑ k ∈ range N, c k * cos (k * θ)) ^ 2 + (∑ k ∈ range N, c k * sin (k * θ)) ^ 2 =
      ∑ m ∈ range N, cosPolySharpAll_sqCoeff c N m * cos (m * θ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep : ∑ m ∈ range (N + 1), cosPolySharpAll_sqCoeff c (N + 1) m * cos (m * θ) =
        ∑ m ∈ range N, cosPolySharpAll_sqCoeff c N m * cos (m * θ) +
          ∑ m ∈ range (N + 1), (if m = 0 then (1 : ℝ) else 2) * (c (N - m) * c N) *
            cos (m * θ) := by
      have hsplit : ∑ m ∈ range (N + 1), cosPolySharpAll_sqCoeff c N m * cos (m * θ) =
          ∑ m ∈ range N, cosPolySharpAll_sqCoeff c N m * cos (m * θ) := by
        rw [sum_range_succ]
        simp [cosPolySharpAll_sqCoeff, cosPolySharpAll_autocorr_self]
      rw [← hsplit, ← sum_add_distrib]
      refine sum_congr rfl (fun m hm => ?_)
      have hm' : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
      unfold cosPolySharpAll_sqCoeff
      rw [cosPolySharpAll_autocorr_succ c N m hm']
      ring
    rw [hstep, cosPolySharpAll_new_terms, ← ih, sum_range_succ, sum_range_succ]
    have hcross : ∑ k ∈ range N, c k * cos (((N : ℝ) - k) * θ) =
        (∑ k ∈ range N, c k * cos (k * θ)) * cos (N * θ) +
          (∑ k ∈ range N, c k * sin (k * θ)) * sin (N * θ) := by
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl (fun k _ => ?_)
      rw [sub_mul, cos_sub]
      ring
    rw [hcross]
    nlinarith [sin_sq_add_cos_sq ((N : ℝ) * θ)]

/-- `t_k = sin(k π/(n+2))`. -/
noncomputable def cosPolySharpAll_t (n k : ℕ) : ℝ := sin (k * (π / ((n : ℝ) + 2)))

lemma cosPolySharpAll_t_rec (n k : ℕ) :
    cosPolySharpAll_t n k + cosPolySharpAll_t n (k + 2) =
      2 * cos (π / ((n : ℝ) + 2)) * cosPolySharpAll_t n (k + 1) := by
  unfold cosPolySharpAll_t
  set h := π / ((n : ℝ) + 2)
  have e0 : ((k : ℕ) : ℝ) * h = ((k + 1 : ℕ) : ℝ) * h - h := by push_cast; ring
  have e2 : ((k + 2 : ℕ) : ℝ) * h = ((k + 1 : ℕ) : ℝ) * h + h := by push_cast; ring
  rw [e0, e2, sin_sub, sin_add]
  ring

lemma cosPolySharpAll_t_zero (n : ℕ) : cosPolySharpAll_t n 0 = 0 := by
  simp [cosPolySharpAll_t]

lemma cosPolySharpAll_t_top (n : ℕ) : cosPolySharpAll_t n (n + 2) = 0 := by
  unfold cosPolySharpAll_t
  have hN : ((n : ℝ) + 2) ≠ 0 := by positivity
  have : ((n + 2 : ℕ) : ℝ) * (π / ((n : ℝ) + 2)) = π := by
    push_cast
    field_simp
  rw [this, sin_pi]

/-- The extremal sequence `c_k = sin((k+1)π/(n+2))`. -/
noncomputable def cosPolySharpAll_c (n : ℕ) (k : ℕ) : ℝ := cosPolySharpAll_t n (k + 1)

/-- **Eigenvector identity.** `∑_{k<n} c_k c_{k+1} = cos(π/(n+2)) ∑_{k<n+1} c_k²`. -/
theorem cosPolySharpAll_eigen_sum (n : ℕ) :
    ∑ k ∈ range n, cosPolySharpAll_c n k * cosPolySharpAll_c n (k + 1) =
      cos (π / ((n : ℝ) + 2)) * ∑ k ∈ range (n + 1), cosPolySharpAll_c n k ^ 2 := by
  unfold cosPolySharpAll_c
  set t := cosPolySharpAll_t n
  set C := cos (π / ((n : ℝ) + 2))
  -- ∑_{k≤n} t_{k+1} (t_k + t_{k+2}) = 2C ∑ t_{k+1}²
  have hmain : ∑ k ∈ range (n + 1), t (k + 1) * (t k + t (k + 2)) =
      2 * C * ∑ k ∈ range (n + 1), t (k + 1) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl (fun k _ => ?_)
    rw [cosPolySharpAll_t_rec]
    ring
  have hA : ∑ k ∈ range (n + 1), t (k + 1) * t k = ∑ k ∈ range n, t (k + 1) * t (k + 1 + 1) := by
    rw [sum_range_succ']
    simp [t, cosPolySharpAll_t_zero]
    exact sum_congr rfl (fun k _ => by ring)
  have hB : ∑ k ∈ range (n + 1), t (k + 1) * t (k + 2) =
      ∑ k ∈ range n, t (k + 1) * t (k + 1 + 1) := by
    rw [sum_range_succ]
    have : t (n + 2) = 0 := cosPolySharpAll_t_top n
    rw [this, mul_zero, add_zero]
  have hsplit : ∑ k ∈ range (n + 1), t (k + 1) * (t k + t (k + 2)) =
      ∑ k ∈ range (n + 1), t (k + 1) * t k + ∑ k ∈ range (n + 1), t (k + 1) * t (k + 2) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun k _ => by ring)
  rw [hsplit, hA, hB] at hmain
  linarith

/-- The extremal coefficients `a_m = w_m ∑_{k≤n-m} c_k c_{k+m}`. -/
noncomputable def cosPolySharpAll_wit (n : ℕ) : ℕ → ℝ :=
  cosPolySharpAll_sqCoeff (cosPolySharpAll_c n) (n + 1)

theorem cosPolySharpAll_wit_eq (n : ℕ) (θ : ℝ) :
    cosPoly (cosPolySharpAll_wit n) n θ =
      (∑ k ∈ range (n + 1), cosPolySharpAll_c n k * cos (k * θ)) ^ 2 +
        (∑ k ∈ range (n + 1), cosPolySharpAll_c n k * sin (k * θ)) ^ 2 := by
  rw [cosPolySharpAll_sq_add_sq]
  rfl

theorem cosPolySharpAll_wit_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ cosPoly (cosPolySharpAll_wit n) n θ := by
  rw [cosPolySharpAll_wit_eq]
  positivity

theorem cosPolySharpAll_wit_zero_pos (n : ℕ) : 0 < cosPolySharpAll_wit n 0 := by
  unfold cosPolySharpAll_wit cosPolySharpAll_sqCoeff cosPolySharpAll_autocorr
  simp only [ite_true, one_mul, Nat.sub_zero, add_zero]
  rw [sum_range_succ']
  have h0 : 0 < cosPolySharpAll_c n 0 := by
    unfold cosPolySharpAll_c cosPolySharpAll_t
    have hN : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : ((0 + 1 : ℕ) : ℝ) * (π / ((n : ℝ) + 2)) = π / ((n : ℝ) + 2) := by push_cast; ring
    rw [h1]
    apply sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ hN]
    nlinarith [pi_pos, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hs : 0 ≤ ∑ i ∈ range n, cosPolySharpAll_c n (i + 1) * cosPolySharpAll_c n (i + 1) :=
    sum_nonneg (fun i _ => mul_self_nonneg _)
  nlinarith

theorem cosPolySharpAll_wit_one (n : ℕ) (hn : 1 ≤ n) :
    cosPolySharpAll_wit n 1 = 2 * cos (π / ((n : ℝ) + 2)) * cosPolySharpAll_wit n 0 := by
  unfold cosPolySharpAll_wit cosPolySharpAll_sqCoeff cosPolySharpAll_autocorr
  simp only [one_ne_zero, ite_false, ite_true, one_mul, Nat.sub_zero, add_zero,
    show n + 1 - 1 = n by omega]
  rw [cosPolySharpAll_eigen_sum]
  simp only [sq]
  ring

/-- **Sharpness in every degree.** For every `n ≥ 1` there is a nonnegative cosine polynomial of
degree `n` with `a₀ > 0` and `a₁ = 2 cos(π/(n+2)) a₀`; hence the constant of
`cosPolySharpAll_abs_coeff_one_le` is optimal in every degree. -/
theorem cosPolySharpAll_sharp (n : ℕ) (hn : 1 ≤ n) :
    ∃ a : ℕ → ℝ, (∀ θ, 0 ≤ cosPoly a n θ) ∧ 0 < a 0 ∧
      a 1 = 2 * cos (π / ((n : ℝ) + 2)) * a 0 :=
  ⟨cosPolySharpAll_wit n, cosPolySharpAll_wit_nonneg n, cosPolySharpAll_wit_zero_pos n,
    cosPolySharpAll_wit_one n hn⟩

/-- **Optimal constant.** For `n ≥ 1`, `2 cos(π/(n+2))` is the least `ρ` such that
`a₁ ≤ ρ a₀` for every nonnegative cosine polynomial of degree `n`. -/
theorem cosPolySharpAll_isLeast (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {ρ : ℝ | ∀ a : ℕ → ℝ, (∀ θ, 0 ≤ cosPoly a n θ) → a 1 ≤ ρ * a 0}
      (2 * cos (π / ((n : ℝ) + 2))) := by
  refine ⟨fun a hP => cosPolySharpAll_coeff_one_le a n hn hP, fun ρ hρ => ?_⟩
  have h := hρ (cosPolySharpAll_wit n) (cosPolySharpAll_wit_nonneg n)
  rw [cosPolySharpAll_wit_one n hn] at h
  exact le_of_mul_le_mul_right h (cosPolySharpAll_wit_zero_pos n)

end RiemannLab
