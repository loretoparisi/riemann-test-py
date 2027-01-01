import RiemannLab.ZeroSumSummable

/-!
# The positive zero sum `∑_ρ m(ρ) Re 1/(s − ρ)` and the Hadamard sum `∑_ρ m(ρ) (1/(s − ρ) + 1/ρ)`

CLASSICAL (the zero sums of the de la Vallée Poussin argument and of the Hadamard product of
`ζ` and of `L(s, χ)` converge; a formalisation of a known result, Step 5 batch, 1 Jan 2027).

From the Hadamard sum `∑_ρ m(ρ)/|ρ|² < ∞` of `ZeroSumSummable.lean` we derive, over the strip
`1/4 ≤ Re u ≤ 1` (and `9 ≤ |Im u|` for `ζ`), with `m(u) = analyticOrderNatAt f u` (`0` off the
zeros):

* `re_inv_sub_eq`, `re_inv_sub_nonneg`, `re_inv_sub_le`: `Re 1/(s − u) = (σ − Re u)/|s − u|²`
  is `≥ 0` and `≤ (σ − 1/4) (1 + |s|/(σ − 1))² / |u|²` for `σ = Re s > 1`, `Re u ∈ [1/4, 1]`.
* `norm_inv_sub_add_inv_le`: `|1/(s − u) + 1/u| = |s|/(|s − u| |u|) ≤ |s| (1 + |s|/δ)/|u|²`
  when `|s − u| ≥ δ > 0`.
* `LFunction_summable_order_re_inv_sub`, `LFunction_order_re_inv_sub_le_tsum`: for `χ ≠ 1` mod
  `N` and `Re s > 1`, `u ↦ m(u) Re 1/(s − u)` is summable, every term is `≥ 0`, and the sum is at
  least every single term `m(ρ) (σ − β)/|s − ρ|²` (the positive zero sum of the de la Vallée
  Poussin method).
* `LFunction_summable_norm_order_inv_sub_add_inv`, `LFunction_summable_order_inv_sub_add_inv`:
  for `Re s > 1` or `Re s < 1/4`, the Hadamard sum `∑_ρ m(ρ) (1/(s − ρ) + 1/ρ)` converges
  absolutely in `ℂ`.
* `riemannZeta_…`: the same four statements for `ζ` over `1/4 ≤ Re u ≤ 1`, `9 ≤ |Im u|`.

No hypothesis on the zeros; a convergence statement, nothing about their location (not RH/GRH,
not `PickHypF`).
-/

open Complex Set Filter Topology DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- `|u| ≤ (1 + |s|/δ) |s − u|` when `|s − u| ≥ δ > 0`. -/
lemma norm_le_mul_norm_sub_of_le {s u : ℂ} {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ ‖s - u‖) :
    ‖u‖ ≤ (1 + ‖s‖ / δ) * ‖s - u‖ := by
  have h1 : ‖u‖ ≤ ‖s‖ + ‖s - u‖ := by
    have := norm_sub_le s (s - u)
    rwa [sub_sub_cancel] at this
  have h2 : ‖s‖ ≤ ‖s‖ / δ * ‖s - u‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  nlinarith

/-- Points of the strip `1/4 ≤ Re u ≤ 1` stay at distance `≥ Re s − 1` from `s`. -/
lemma sub_one_le_norm_sub {s u : ℂ} (hu : u.re ≤ 1) : s.re - 1 ≤ ‖s - u‖ := by
  have := Complex.re_le_norm (s - u)
  rw [Complex.sub_re] at this
  linarith

/-- Points of the strip `1/4 ≤ Re u ≤ 1` stay at distance `≥ 1/4 − Re s` from `s`. -/
lemma quarter_sub_le_norm_sub {s u : ℂ} (hu : 1 / 4 ≤ u.re) : 1 / 4 - s.re ≤ ‖s - u‖ := by
  have := Complex.re_le_norm (u - s)
  rw [Complex.sub_re, norm_sub_rev] at this
  linarith

/-- A point with `Re s > 1` or `Re s < 1/4` is at positive distance from the strip. -/
lemma exists_dist_strip {s : ℂ} (hs : 1 < s.re ∨ s.re < 1 / 4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℂ, 1 / 4 ≤ u.re → u.re ≤ 1 → δ ≤ ‖s - u‖ := by
  rcases hs with hs | hs
  · exact ⟨s.re - 1, by linarith, fun u _ hu => sub_one_le_norm_sub hu⟩
  · exact ⟨1 / 4 - s.re, by linarith, fun u hu _ => quarter_sub_le_norm_sub hu⟩

/-- `Re 1/(s − u) = (Re s − Re u)/|s − u|²`. -/
lemma re_inv_sub_eq (s u : ℂ) : ((s - u)⁻¹).re = (s.re - u.re) / ‖s - u‖ ^ 2 := by
  rw [Complex.inv_re, Complex.normSq_eq_norm_sq, Complex.sub_re]

/-- `Re 1/(s − u) ≥ 0` when `Re u ≤ Re s`. -/
theorem re_inv_sub_nonneg {s u : ℂ} (h : u.re ≤ s.re) : 0 ≤ ((s - u)⁻¹).re := by
  rw [re_inv_sub_eq]
  exact div_nonneg (by linarith) (by positivity)

/-- **`Re 1/(s − u) ≤ C_s/|u|²`** for `Re s > 1` and `1/4 ≤ Re u ≤ 1`, with
`C_s = (Re s − 1/4) (1 + |s|/(Re s − 1))²`. -/
theorem re_inv_sub_le {s u : ℂ} (hs : 1 < s.re) (hu1 : 1 / 4 ≤ u.re) (hu2 : u.re ≤ 1) :
    ((s - u)⁻¹).re ≤ (s.re - 1 / 4) * (1 + ‖s‖ / (s.re - 1)) ^ 2 / ‖u‖ ^ 2 := by
  have hδ : 0 < s.re - 1 := by linarith
  have hsu := sub_one_le_norm_sub (s := s) hu2
  have hsu0 : 0 < ‖s - u‖ := lt_of_lt_of_le hδ hsu
  have hK := norm_le_mul_norm_sub_of_le hδ hsu
  have hu0 : 0 < ‖u‖ := by
    have := Complex.re_le_norm u
    linarith
  rw [re_inv_sub_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hK2 : ‖u‖ ^ 2 ≤ ((1 + ‖s‖ / (s.re - 1)) * ‖s - u‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hK 2
  have ha : 0 ≤ s.re - u.re := by linarith
  have hb : 0 ≤ s.re - 1 / 4 := by linarith
  calc (s.re - u.re) * ‖u‖ ^ 2 ≤ (s.re - 1 / 4) * ‖u‖ ^ 2 := by gcongr
    _ ≤ (s.re - 1 / 4) * ((1 + ‖s‖ / (s.re - 1)) * ‖s - u‖) ^ 2 := by gcongr
    _ = _ := by ring

/-- **`|1/(s − u) + 1/u| ≤ |s| (1 + |s|/δ)/|u|²`** when `|s − u| ≥ δ > 0` and `u ≠ 0` (indeed
`1/(s − u) + 1/u = s/((s − u) u)`). -/
theorem norm_inv_sub_add_inv_le {s u : ℂ} {δ : ℝ} (hδ : 0 < δ) (h : δ ≤ ‖s - u‖) (hu : u ≠ 0) :
    ‖(s - u)⁻¹ + u⁻¹‖ ≤ ‖s‖ * (1 + ‖s‖ / δ) / ‖u‖ ^ 2 := by
  have hsu0 : 0 < ‖s - u‖ := lt_of_lt_of_le hδ h
  have hsu : s - u ≠ 0 := norm_pos_iff.mp hsu0
  have hK := norm_le_mul_norm_sub_of_le hδ h
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [inv_add_inv hsu hu, sub_add_cancel, norm_div, norm_mul,
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc ‖s‖ * ‖u‖ ^ 2 = ‖s‖ * ‖u‖ * ‖u‖ := by ring
    _ ≤ ‖s‖ * ‖u‖ * ((1 + ‖s‖ / δ) * ‖s - u‖) := by gcongr
    _ = _ := by ring

section General

variable {P : ℂ → Prop} {m : ℂ → ℕ}

/-- **Positive zero sum, general form.** If `P` lies in `1/4 ≤ Re u ≤ 1` and
`∑_{P} m(u)/|u|² < ∞`, then for `Re s > 1` the weight `u ↦ m(u) Re 1/(s − u)` is summable on
`{u // P u}`. -/
theorem summable_order_re_inv_sub_of (hP : ∀ u, P u → 1 / 4 ≤ u.re ∧ u.re ≤ 1)
    (hsum : Summable fun u : {u : ℂ // P u} => (m u : ℝ) / ‖(u : ℂ)‖ ^ 2) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun u : {u : ℂ // P u} => (m u : ℝ) * ((s - u)⁻¹).re := by
  refine Summable.of_nonneg_of_le
    (fun u => mul_nonneg (Nat.cast_nonneg _) (re_inv_sub_nonneg (by linarith [(hP u u.2).2])))
    (fun u => ?_) (hsum.mul_right ((s.re - 1 / 4) * (1 + ‖s‖ / (s.re - 1)) ^ 2))
  have h := re_inv_sub_le hs (hP u u.2).1 (hP u u.2).2
  calc (m u : ℝ) * ((s - u)⁻¹).re
      ≤ (m u : ℝ) * ((s.re - 1 / 4) * (1 + ‖s‖ / (s.re - 1)) ^ 2 / ‖(u : ℂ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by ring

/-- **Every term of the positive zero sum is below the sum**, general form: for `Re s > 1` and
`ρ` in `{u // P u}`, `m(ρ) (σ − β)/|s − ρ|² ≤ ∑_u m(u) Re 1/(s − u)`, and the sum is `≥ 0`. -/
theorem order_re_inv_sub_le_tsum_of (hP : ∀ u, P u → 1 / 4 ≤ u.re ∧ u.re ≤ 1)
    (hsum : Summable fun u : {u : ℂ // P u} => (m u : ℝ) / ‖(u : ℂ)‖ ^ 2) {s : ℂ}
    (hs : 1 < s.re) (ρ : {u : ℂ // P u}) :
    0 ≤ ∑' u : {u : ℂ // P u}, (m u : ℝ) * ((s - u)⁻¹).re ∧
      (m ρ : ℝ) * ((s.re - (ρ : ℂ).re) / ‖s - ρ‖ ^ 2) ≤
        ∑' u : {u : ℂ // P u}, (m u : ℝ) * ((s - u)⁻¹).re := by
  have hnn : ∀ u : {u : ℂ // P u}, 0 ≤ (m u : ℝ) * ((s - u)⁻¹).re := fun u =>
    mul_nonneg (Nat.cast_nonneg _) (re_inv_sub_nonneg (by linarith [(hP u u.2).2]))
  refine ⟨tsum_nonneg hnn, ?_⟩
  rw [← re_inv_sub_eq]
  exact (summable_order_re_inv_sub_of hP hsum hs).le_tsum ρ fun j _ => hnn j

/-- **Hadamard sum, general form (absolute convergence).** If `P` lies in `1/4 ≤ Re u ≤ 1`,
`∑_{P} m(u)/|u|² < ∞`, and `|s − u| ≥ δ > 0` on `P`, then `u ↦ m(u) |1/(s − u) + 1/u|` is
summable on `{u // P u}`. -/
theorem summable_norm_order_inv_sub_add_inv_of (hP : ∀ u, P u → 1 / 4 ≤ u.re ∧ u.re ≤ 1)
    (hsum : Summable fun u : {u : ℂ // P u} => (m u : ℝ) / ‖(u : ℂ)‖ ^ 2) {s : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hs : ∀ u, P u → δ ≤ ‖s - u‖) :
    Summable fun u : {u : ℂ // P u} => ‖(m u : ℂ) * ((s - u)⁻¹ + (u : ℂ)⁻¹)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_)
    (hsum.mul_right (‖s‖ * (1 + ‖s‖ / δ)))
  have hu : (u : ℂ) ≠ 0 := by
    intro h
    have := (hP u u.2).1
    rw [h, Complex.zero_re] at this
    norm_num at this
  rw [norm_mul, Complex.norm_natCast]
  calc (m u : ℝ) * ‖(s - u)⁻¹ + (u : ℂ)⁻¹‖
      ≤ (m u : ℝ) * (‖s‖ * (1 + ‖s‖ / δ) / ‖(u : ℂ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_inv_sub_add_inv_le hδ (hs u u.2) hu) (Nat.cast_nonneg _)
    _ = _ := by ring

end General

/-- **Positive zero sum for `L(s, χ)`, `χ ≠ 1`:** for `Re s > 1`,
`u ↦ m(u) Re 1/(s − u)` is summable over `1/4 ≤ Re u ≤ 1`. -/
theorem LFunction_summable_order_re_inv_sub (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) :
    Summable fun u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1} =>
      (analyticOrderNatAt (LFunction χ) (u : ℂ) : ℝ) * ((s - u)⁻¹).re :=
  summable_order_re_inv_sub_of (m := analyticOrderNatAt (LFunction χ)) (fun _ h => h)
    (LFunction_summable_order_div_norm_sq χ hχ) hs

/-- **The positive zero sum of `L(s, χ)`, `χ ≠ 1`, dominates each term:** for `Re s > 1` and every
`ρ` with `1/4 ≤ Re ρ ≤ 1`, `0 ≤ ∑_u m(u) Re 1/(s − u)` and
`m(ρ) (σ − β)/|s − ρ|² ≤ ∑_u m(u) Re 1/(s − u)`. -/
theorem LFunction_order_re_inv_sub_le_tsum (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) (ρ : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1}) :
    0 ≤ ∑' u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1},
        (analyticOrderNatAt (LFunction χ) (u : ℂ) : ℝ) * ((s - u)⁻¹).re ∧
      (analyticOrderNatAt (LFunction χ) (ρ : ℂ) : ℝ) * ((s.re - (ρ : ℂ).re) / ‖s - ρ‖ ^ 2) ≤
        ∑' u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1},
          (analyticOrderNatAt (LFunction χ) (u : ℂ) : ℝ) * ((s - u)⁻¹).re :=
  order_re_inv_sub_le_tsum_of (m := analyticOrderNatAt (LFunction χ)) (fun _ h => h)
    (LFunction_summable_order_div_norm_sq χ hχ) hs ρ

/-- **Hadamard sum for `L(s, χ)`, `χ ≠ 1`, absolutely:** for `Re s > 1` or `Re s < 1/4`,
`∑_ρ m(ρ) |1/(s − ρ) + 1/ρ| < ∞` over `1/4 ≤ Re ρ ≤ 1`. -/
theorem LFunction_summable_norm_order_inv_sub_add_inv (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re ∨ s.re < 1 / 4) :
    Summable fun u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1} =>
      ‖(analyticOrderNatAt (LFunction χ) (u : ℂ) : ℂ) * ((s - u)⁻¹ + (u : ℂ)⁻¹)‖ := by
  obtain ⟨δ, hδ, hd⟩ := exists_dist_strip hs
  exact summable_norm_order_inv_sub_add_inv_of (m := analyticOrderNatAt (LFunction χ))
    (fun _ h => h) (LFunction_summable_order_div_norm_sq χ hχ) hδ fun u h => hd u h.1 h.2

/-- **Hadamard sum for `L(s, χ)`, `χ ≠ 1`:** for `Re s > 1` or `Re s < 1/4`,
`u ↦ m(u) (1/(s − u) + 1/u)` is summable in `ℂ` over `1/4 ≤ Re u ≤ 1`. -/
theorem LFunction_summable_order_inv_sub_add_inv (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1 < s.re ∨ s.re < 1 / 4) :
    Summable fun u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1} =>
      (analyticOrderNatAt (LFunction χ) (u : ℂ) : ℂ) * ((s - u)⁻¹ + (u : ℂ)⁻¹) :=
  (LFunction_summable_norm_order_inv_sub_add_inv χ hχ hs).of_norm

/-- **Positive zero sum for `ζ`:** for `Re s > 1`, `u ↦ m(u) Re 1/(s − u)` is summable over
`1/4 ≤ Re u ≤ 1`, `9 ≤ |Im u|`. -/
theorem riemannZeta_summable_order_re_inv_sub {s : ℂ} (hs : 1 < s.re) :
    Summable fun u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ 9 ≤ |u.im|} =>
      (analyticOrderNatAt riemannZeta (u : ℂ) : ℝ) * ((s - u)⁻¹).re :=
  summable_order_re_inv_sub_of (m := analyticOrderNatAt riemannZeta)
    (fun _ h => ⟨h.1, h.2.1⟩) riemannZeta_summable_order_div_norm_sq hs

/-- **The positive zero sum of `ζ` dominates each term:** for `Re s > 1` and every `ρ` with
`1/4 ≤ Re ρ ≤ 1`, `9 ≤ |Im ρ|`, the sum is `≥ 0` and `≥ m(ρ) (σ − β)/|s − ρ|²`. -/
theorem riemannZeta_order_re_inv_sub_le_tsum {s : ℂ} (hs : 1 < s.re)
    (ρ : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ 9 ≤ |u.im|}) :
    0 ≤ ∑' u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ 9 ≤ |u.im|},
        (analyticOrderNatAt riemannZeta (u : ℂ) : ℝ) * ((s - u)⁻¹).re ∧
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ((s.re - (ρ : ℂ).re) / ‖s - ρ‖ ^ 2) ≤
        ∑' u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ 9 ≤ |u.im|},
          (analyticOrderNatAt riemannZeta (u : ℂ) : ℝ) * ((s - u)⁻¹).re :=
  order_re_inv_sub_le_tsum_of (m := analyticOrderNatAt riemannZeta)
    (fun _ h => ⟨h.1, h.2.1⟩) riemannZeta_summable_order_div_norm_sq hs ρ

/-- **Hadamard sum for `ζ`, absolutely:** for `Re s > 1` or `Re s < 1/4`,
`∑_ρ m(ρ) |1/(s − ρ) + 1/ρ| < ∞` over `1/4 ≤ Re ρ ≤ 1`, `9 ≤ |Im ρ|`. -/
theorem riemannZeta_summable_norm_order_inv_sub_add_inv {s : ℂ} (hs : 1 < s.re ∨ s.re < 1 / 4) :
    Summable fun u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ 9 ≤ |u.im|} =>
      ‖(analyticOrderNatAt riemannZeta (u : ℂ) : ℂ) * ((s - u)⁻¹ + (u : ℂ)⁻¹)‖ := by
  obtain ⟨δ, hδ, hd⟩ := exists_dist_strip hs
  exact summable_norm_order_inv_sub_add_inv_of (m := analyticOrderNatAt riemannZeta)
    (fun _ h => ⟨h.1, h.2.1⟩) riemannZeta_summable_order_div_norm_sq hδ
    fun u h => hd u h.1 h.2.1

/-- **Hadamard sum for `ζ`:** for `Re s > 1` or `Re s < 1/4`, `u ↦ m(u) (1/(s − u) + 1/u)` is
summable in `ℂ` over `1/4 ≤ Re u ≤ 1`, `9 ≤ |Im u|`. -/
theorem riemannZeta_summable_order_inv_sub_add_inv {s : ℂ} (hs : 1 < s.re ∨ s.re < 1 / 4) :
    Summable fun u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ 9 ≤ |u.im|} =>
      (analyticOrderNatAt riemannZeta (u : ℂ) : ℂ) * ((s - u)⁻¹ + (u : ℂ)⁻¹) :=
  (riemannZeta_summable_norm_order_inv_sub_add_inv hs).of_norm

end RiemannLab
