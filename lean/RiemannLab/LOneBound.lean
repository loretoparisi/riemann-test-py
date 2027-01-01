import RiemannLab.PolyaVinogradov

/-!
# The classical bound `|L(1, χ)| ≤ 2 + log N` for every nontrivial Dirichlet character

**Honesty label (CLASSICAL batch).** Unconditional, elementary, for every modulus. It is
**not** `PickHypF`, **not** `ZeroFreeRe`, and **not** GRH.

For `σ > 1` the partial sums of `∑ χ(n) n^{-σ}` over `n < NK` are split into the first block
`n < N` (bounded by `H_N`) and the blocks `kN ≤ n < (k+1)N`, `k ≥ 1`. Since `∑_{r<N} χ(kN+r) = 0`,
each block equals `∑_r χ(r) ((kN+r)^{-σ} − (kN)^{-σ})`, of norm at most
`N((kN)^{-σ} − ((k+1)N)^{-σ})`; these telescope to at most `N · N^{-σ} ≤ 1`. Hence
`|L(σ, χ)| ≤ H_N + 1` for every `σ > 1`, and by continuity of the entire function `L(·, χ)`
the same bound holds at `s = 1`.

Main results:
* `norm_LFunction_real_le_harmonic_add_one`: `‖L(σ, χ)‖ ≤ H_N + 1` for real `σ > 1`;
* `norm_LFunction_one_le_harmonic_add_one`: `‖L(1, χ)‖ ≤ H_N + 1`;
* `norm_LFunction_one_le_two_add_log`: `‖L(1, χ)‖ ≤ 2 + log N`.
-/

open Complex Finset Filter Topology

noncomputable section

namespace RiemannLab.LOneBound

open RiemannLab.PolyaVinogradov (pv_sum_inv_le_harmonic)

/-- `n^{-σ} ≤ 1/n` for `σ ≥ 1` (with `1/0 = 0`). -/
theorem rpow_neg_le_inv {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) : (n : ℝ) ^ (-σ) ≤ 1 / (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
      _ = 1 / (n : ℝ) := by rw [Real.rpow_neg_one, one_div]

/-- The `n`-th term of the real-parameter Dirichlet series: `χ(n) n^{-σ}`. -/
def lterm {N : ℕ} (χ : DirichletCharacter ℂ N) (σ : ℝ) (n : ℕ) : ℂ :=
  χ n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)

theorem term_eq_lterm {N : ℕ} (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 0 < σ) :
    LSeries.term (fun n => χ n) (σ : ℂ) = lterm χ σ := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lterm, Real.zero_rpow (by linarith : -σ ≠ 0)]
  · rw [LSeries.term_of_ne_zero hn.ne', lterm, Real.rpow_neg (Nat.cast_nonneg n),
      Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast,
      div_eq_mul_inv]

/-- `∑_{r<N} χ(kN + r) = 0` for a nontrivial character. -/
theorem sum_block_char_eq_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (k : ℕ) : ∑ r ∈ range N, χ ((k * N + r : ℕ) : ZMod N) = 0 := by
  have hred : ∀ r : ℕ, ((k * N + r : ℕ) : ZMod N) = (r : ZMod N) := by
    intro r; simp [Nat.cast_add, Nat.cast_mul]
  simp_rw [hred]
  have : ∑ r ∈ range N, χ (r : ZMod N) = ∑ a : ZMod N, χ a := by
    refine sum_nbij' (fun k => (k : ZMod N)) (fun a => a.val) ?_ ?_ ?_ ?_ ?_
    · intro k _; simp
    · intro a _; simpa using ZMod.val_lt a
    · intro k hk; exact ZMod.val_cast_of_lt (mem_range.mp hk)
    · intro a _; simp
    · intro k _; rfl
  rw [this]
  exact MulChar.sum_eq_zero_of_ne_one hχ

/-- **Block bound.** For `k ≥ 1`, `‖∑_{r<N} χ(kN+r)(kN+r)^{-σ}‖ ≤ N((kN)^{-σ} − ((k+1)N)^{-σ})`. -/
theorem norm_block_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {σ : ℝ}
    (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k) :
    ‖∑ r ∈ range N, lterm χ σ (k * N + r)‖ ≤
      (N : ℝ) * (((k * N : ℕ) : ℝ) ^ (-σ) - (((k + 1) * N : ℕ) : ℝ) ^ (-σ)) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set w : ℕ → ℝ := fun n => (n : ℝ) ^ (-σ) with hw
  have hkN : (0 : ℝ) < ((k * N : ℕ) : ℝ) := by
    have : 0 < k * N := Nat.mul_pos (by omega) hN
    exact_mod_cast this
  have hanti : ∀ {m n : ℕ}, 0 < m → m ≤ n → w n ≤ w m := by
    intro m n hm hmn
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hm) (by exact_mod_cast hmn)
      (by linarith)
  have hsplit : ∑ r ∈ range N, lterm χ σ (k * N + r) =
      ∑ r ∈ range N, χ ((k * N + r : ℕ) : ZMod N) * ((w (k * N + r) - w (k * N) : ℝ) : ℂ) := by
    have h0 := sum_block_char_eq_zero hχ k
    have : ∑ r ∈ range N, χ ((k * N + r : ℕ) : ZMod N) * ((w (k * N) : ℝ) : ℂ) = 0 := by
      rw [← sum_mul, h0, zero_mul]
    rw [← sub_zero (∑ r ∈ range N, lterm χ σ (k * N + r)), ← this, ← sum_sub_distrib]
    refine sum_congr rfl fun r _ => ?_
    simp only [lterm, hw, Complex.ofReal_sub]
    ring
  rw [hsplit]
  calc ‖∑ r ∈ range N, χ ((k * N + r : ℕ) : ZMod N) * ((w (k * N + r) - w (k * N) : ℝ) : ℂ)‖
      ≤ ∑ r ∈ range N, (w (k * N) - w ((k + 1) * N)) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun r hr => ?_)
        have hr' : r < N := mem_range.mp hr
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hpos : 0 < k * N := Nat.mul_pos (by omega) hN
        have h1 : w (k * N + r) ≤ w (k * N) := hanti hpos (by omega)
        have h2 : w ((k + 1) * N) ≤ w (k * N + r) :=
          hanti (by omega) (by rw [add_mul, one_mul]; omega)
        rw [abs_of_nonpos (by linarith)]
        calc ‖χ ((k * N + r : ℕ) : ZMod N)‖ * -(w (k * N + r) - w (k * N))
            ≤ 1 * -(w (k * N + r) - w (k * N)) := by
              gcongr
              · linarith
              · exact DirichletCharacter.norm_le_one _ _
          _ ≤ w (k * N) - w ((k + 1) * N) := by linarith
    _ = (N : ℝ) * (w (k * N) - w ((k + 1) * N)) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- **Partial sums.** For `σ ≥ 1` and every `K`, `‖∑_{n < N(K+1)} χ(n) n^{-σ}‖ ≤
H_N + N(N^{-σ} − ((K+1)N)^{-σ})`. -/
theorem norm_partial_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {σ : ℝ}
    (hσ : 1 ≤ σ) (K : ℕ) :
    ‖∑ n ∈ range (N * (K + 1)), lterm χ σ n‖ ≤
      (harmonic N : ℝ) + (N : ℝ) * (((N : ℕ) : ℝ) ^ (-σ) - (((K + 1) * N : ℕ) : ℝ) ^ (-σ)) := by
  induction K with
  | zero =>
    have hfirst : ‖∑ n ∈ range N, lterm χ σ n‖ ≤ (harmonic N : ℝ) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => ?_).trans (pv_sum_inv_le_harmonic N))
      rw [lterm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      calc ‖χ (n : ZMod N)‖ * (n : ℝ) ^ (-σ) ≤ 1 * (n : ℝ) ^ (-σ) := by
            gcongr; exact DirichletCharacter.norm_le_one _ _
        _ ≤ 1 / (n : ℝ) := by rw [one_mul]; exact rpow_neg_le_inv hσ n
    simpa using hfirst
  | succ K ih =>
    have hrange : N * (K + 1 + 1) = N * (K + 1) + N := by ring
    rw [hrange, sum_range_add]
    have hb := norm_block_le hχ (by linarith : (0 : ℝ) < σ) (k := K + 1) (by omega)
    have hre : ∀ r, N * (K + 1) + r = (K + 1) * N + r := fun r => by ring_nf
    simp_rw [hre]
    calc ‖∑ n ∈ range (N * (K + 1)), lterm χ σ n + ∑ r ∈ range N, lterm χ σ ((K + 1) * N + r)‖
        ≤ ‖∑ n ∈ range (N * (K + 1)), lterm χ σ n‖ +
            ‖∑ r ∈ range N, lterm χ σ ((K + 1) * N + r)‖ := norm_add_le _ _
      _ ≤ _ := by
        refine (add_le_add ih hb).trans (le_of_eq ?_)
        ring

/-- **`|L(σ, χ)| ≤ H_N + 1` for real `σ > 1`**, every nontrivial `χ` mod `N`. -/
theorem norm_LFunction_real_le_harmonic_add_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {σ : ℝ} (hσ : 1 < σ) :
    ‖DirichletCharacter.LFunction χ σ‖ ≤ (harmonic N : ℝ) + 1 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hre : 1 < (σ : ℂ).re := by simpa using hσ
  rw [DirichletCharacter.LFunction_eq_LSeries χ hre]
  have hsum := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hre
  have hhas : HasSum (lterm χ σ) (LSeries (fun n => χ n) σ) := by
    rw [← term_eq_lterm χ (by linarith)]
    exact hsum.hasSum
  have htend : Tendsto (fun K : ℕ => ∑ n ∈ range (N * (K + 1)), lterm χ σ n) atTop
      (𝓝 (LSeries (fun n => χ n) σ)) := by
    refine hhas.tendsto_sum_nat.comp (tendsto_atTop_mono (fun K => ?_) tendsto_id)
    simp only [id]
    nlinarith
  refine le_of_tendsto' htend.norm fun K => (norm_partial_le hχ hσ.le K).trans ?_
  have hNw : (N : ℝ) * (((N : ℕ) : ℝ) ^ (-σ)) ≤ 1 := by
    have := rpow_neg_le_inv hσ.le N
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    calc (N : ℝ) * (((N : ℕ) : ℝ) ^ (-σ)) ≤ (N : ℝ) * (1 / (N : ℝ)) := by gcongr
      _ = 1 := by field_simp
  have hnn : 0 ≤ (N : ℝ) * (((K + 1) * N : ℕ) : ℝ) ^ (-σ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  nlinarith

/-- **`|L(1, χ)| ≤ H_N + 1`** for every nontrivial Dirichlet character `χ` mod `N`. -/
theorem norm_LFunction_one_le_harmonic_add_one {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ (harmonic N : ℝ) + 1 := by
  have hcont : Continuous (DirichletCharacter.LFunction χ) :=
    (DirichletCharacter.differentiable_LFunction hχ).continuous
  have htend : Tendsto (fun σ : ℝ => DirichletCharacter.LFunction χ σ) (𝓝[>] 1)
      (𝓝 (DirichletCharacter.LFunction χ 1)) := by
    have h := (hcont.comp Complex.continuous_ofReal).tendsto 1
    simp only [Function.comp_def, Complex.ofReal_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto htend.norm (eventually_nhdsWithin_of_forall fun σ hσ =>
    norm_LFunction_real_le_harmonic_add_one hχ hσ)

/-- **`|L(1, χ)| ≤ 2 + log N`** for every nontrivial Dirichlet character `χ` mod `N`.
Classical; not `PickHypF`, not GRH. -/
theorem norm_LFunction_one_le_two_add_log {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ 2 + Real.log N := by
  have h1 := norm_LFunction_one_le_harmonic_add_one hχ
  have h2 := harmonic_le_one_add_log N
  linarith

end RiemannLab.LOneBound
