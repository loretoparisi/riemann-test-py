import RiemannLab.ZeroCountRect

/-!
# Convergence of `∑ m(ρ) / |ρ|^{1+ε}` for every `ε > 0`

CLASSICAL (the convergence exponent of the zeros of `ζ` and of `L(s, χ)` is at most `1`; a
formalisation of a known result, Step 5 batch, 1 Jan 2027).

From the unit-window Jensen counts of `ZeroCountRect.lean` (`N(T + 1) − N(T) = O(log T)`) and
`log x ≤ x^δ / δ`:

* `sum_order_mul_weight_le_tsum`: grouping by unit windows for a general weight.
* `LFunction_sum_order_rpow_bdd`: for `χ ≠ 1` mod `N` and every `ε > 0` there is `C` with
  `∑_{u ∈ s} m(u) (1 + |Im u|)^{-(1+ε)} ≤ C` for every finite set `s` in `1/4 ≤ Re u ≤ 1`.
* `LFunction_sum_order_norm_rpow_bdd`: the same with weight `|u|^{-(1+ε)}`
  (`∑_ρ m(ρ)/|ρ|^{1+ε} < ∞`).
* `riemannZeta_sum_order_rpow_bdd`, `riemannZeta_sum_order_norm_rpow_bdd`: the same for `ζ`
  (zeros with `1/4 ≤ Re u ≤ 1`, `9 ≤ |Im u|`).

This sharpens `LFunction_sum_order_weight_bdd` (weight `1/(1 + γ²)`). No hypothesis on the zeros;
nothing about their location (not RH/GRH).
-/

open Complex Set Filter Topology DirichletCharacter Metric

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- **Grouping by unit windows, general weight.** If `w t ≤ W k` for `t ∈ [k, k + 1]`, and on
each window the multiplicities of every subset of `s` sum to at most `B k`, then
`∑_{u ∈ s} m(u) w(Im u) ≤ ∑'_k W(k) B(k)`. -/
theorem sum_order_mul_weight_le_tsum (f : ℂ → ℂ) (w : ℝ → ℝ) (W B : ℤ → ℝ)
    (hW0 : ∀ k, 0 ≤ W k) (hB0 : ∀ k, 0 ≤ B k) (hBs : Summable fun k : ℤ => W k * B k)
    (hw : ∀ k : ℤ, ∀ t : ℝ, (k : ℝ) ≤ t → t ≤ k + 1 → w t ≤ W k) (s : Finset ℂ)
    (hrect : ∀ k : ℤ, ∀ t ⊆ s, (∀ u ∈ t, (k : ℝ) ≤ u.im ∧ u.im ≤ k + 1) →
      (∑ u ∈ t, (analyticOrderNatAt f u : ℝ)) ≤ B k) :
    (∑ u ∈ s, (analyticOrderNatAt f u : ℝ) * w u.im) ≤ ∑' k : ℤ, W k * B k := by
  set K : Finset ℤ := s.image fun u => ⌊u.im⌋ with hK
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun u : ℂ => ⌊u.im⌋) (t := K)
    (fun u hu => Finset.mem_image_of_mem _ hu)]
  refine le_trans (Finset.sum_le_sum fun k _ => ?_)
    (hBs.sum_le_tsum K fun k _ => mul_nonneg (hW0 k) (hB0 k))
  set t := s.filter fun u => ⌊u.im⌋ = k with ht
  have hwin : ∀ u ∈ t, (k : ℝ) ≤ u.im ∧ u.im ≤ k + 1 := by
    intro u hu
    have hk := (Finset.mem_filter.mp hu).2
    refine ⟨by rw [← hk]; exact Int.floor_le _, ?_⟩
    have := Int.lt_floor_add_one u.im
    rw [hk] at this
    linarith
  calc (∑ u ∈ t, (analyticOrderNatAt f u : ℝ) * w u.im)
      ≤ ∑ u ∈ t, (analyticOrderNatAt f u : ℝ) * W k := by
        refine Finset.sum_le_sum fun u hu => ?_
        exact mul_le_mul_of_nonneg_left (hw k u.im (hwin u hu).1 (hwin u hu).2)
          (Nat.cast_nonneg _)
    _ = (∑ u ∈ t, (analyticOrderNatAt f u : ℝ)) * W k := (Finset.sum_mul _ _ _).symm
    _ ≤ B k * W k :=
        mul_le_mul_of_nonneg_right (hrect k t (Finset.filter_subset _ _) hwin) (hW0 k)
    _ = W k * B k := mul_comm _ _

/-- For `t ∈ [k, k + 1]` and `p ≥ 0`: `(1 + |t|)^{-p} ≤ 2^p (1 + |k|)^{-p}`. -/
lemma one_add_abs_rpow_neg_le {k : ℤ} {t p : ℝ} (hp : 0 ≤ p) (h1 : (k : ℝ) ≤ t)
    (h2 : t ≤ k + 1) :
    (1 + |t|) ^ (-p) ≤ 2 ^ p * (1 + |(k : ℝ)|) ^ (-p) := by
  have hk2 : (1 + |(k : ℝ)|) / 2 ≤ 1 + |t| := by
    rcases le_or_gt 0 k with hk | hk
    · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
      rw [abs_of_nonneg hk', abs_of_nonneg (by linarith)]
      linarith
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      rw [abs_of_neg (by linarith : (k : ℝ) < 0)]
      have := neg_abs_le t
      have := le_abs_self t
      linarith [abs_nonneg t, neg_le_abs t]
  have hpos : 0 < (1 + |(k : ℝ)|) / 2 := by positivity
  refine (Real.rpow_le_rpow_of_nonpos hpos hk2 (by linarith)).trans (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

/-- `∑_{k ∈ ℤ} (1 + |k|)^{-q}` converges for `q > 1`. -/
lemma summable_one_add_abs_int_rpow {q : ℝ} (hq : 1 < q) :
    Summable fun k : ℤ => (1 + |(k : ℝ)|) ^ (-q) := by
  refine Summable.of_norm_bounded_eventually (Real.summable_abs_int_rpow hq) ?_
  have hfin : {k : ℤ | k = 0}.Finite := Set.finite_singleton 0
  filter_upwards [hfin.compl_mem_cofinite] with k hk
  have hk0 : k ≠ 0 := hk
  have hka : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk0
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

/-- The (nonnegative) window bound grows at most like `(1 + |k|)^δ`. -/
lemma window_bound_le_rpow {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) (k : ℤ) :
    max (Real.log (A * (|(k : ℝ) + 1 / 2| + 8)) / Real.log (78 / 77)) 0 ≤
      ((9 * A) ^ δ / (δ * Real.log (78 / 77))) * (1 + |(k : ℝ)|) ^ δ := by
  have hlog0 : 0 < Real.log ((78 : ℝ) / 77) := Real.log_pos (by norm_num)
  have hτ : A * (|(k : ℝ) + 1 / 2| + 8) ≤ 9 * A * (1 + |(k : ℝ)|) := by
    have := abs_add_le (k : ℝ) (1 / 2)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    nlinarith [abs_nonneg (k : ℝ)]
  have hx : 0 ≤ A * (|(k : ℝ) + 1 / 2| + 8) := by
    have := abs_nonneg ((k : ℝ) + 1 / 2)
    positivity
  refine max_le ?_ (by positivity)
  have h1 := Real.log_le_rpow_div hx hδ
  have h2 : (A * (|(k : ℝ) + 1 / 2| + 8)) ^ δ ≤ (9 * A) ^ δ * (1 + |(k : ℝ)|) ^ δ := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow hx hτ hδ.le
  rw [div_le_iff₀ hlog0]
  calc Real.log (A * (|(k : ℝ) + 1 / 2| + 8))
      ≤ (A * (|(k : ℝ) + 1 / 2| + 8)) ^ δ / δ := h1
    _ ≤ (9 * A) ^ δ * (1 + |(k : ℝ)|) ^ δ / δ := div_le_div_of_nonneg_right h2 hδ.le
    _ = (9 * A) ^ δ / (δ * Real.log (78 / 77)) * (1 + |(k : ℝ)|) ^ δ * Real.log (78 / 77) := by
        field_simp

/-- Summability of `W(k) B(k)` for the window bound `B` and the weight `2^p (1 + |k|)^{-p}`,
`p = 1 + ε`. -/
lemma summable_window_rpow {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    Summable fun k : ℤ => (2 ^ (1 + ε) * (1 + |(k : ℝ)|) ^ (-(1 + ε))) *
      max (Real.log (A * (|(k : ℝ) + 1 / 2| + 8)) / Real.log (78 / 77)) 0 := by
  have hlog0 : 0 < Real.log ((78 : ℝ) / 77) := Real.log_pos (by norm_num)
  set D : ℝ := (9 * A) ^ (ε / 2) / (ε / 2 * Real.log (78 / 77)) with hD
  have hD0 : 0 ≤ D := by positivity
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (by positivity) (le_max_right _ _))
    (fun k => ?_)
    ((summable_one_add_abs_int_rpow (q := 1 + ε / 2) (by linarith)).mul_left
      (2 ^ (1 + ε) * D))
  have hb := window_bound_le_rpow hA (by linarith : 0 < ε / 2) k
  have hpos : 0 < 1 + |(k : ℝ)| := by positivity
  have hsplit : (1 + |(k : ℝ)|) ^ (-(1 + ε / 2)) =
      (1 + |(k : ℝ)|) ^ (-(1 + ε)) * (1 + |(k : ℝ)|) ^ (ε / 2) := by
    rw [← Real.rpow_add hpos]
    ring_nf
  rw [hsplit]
  calc 2 ^ (1 + ε) * (1 + |(k : ℝ)|) ^ (-(1 + ε)) *
        max (Real.log (A * (|(k : ℝ) + 1 / 2| + 8)) / Real.log (78 / 77)) 0
      ≤ 2 ^ (1 + ε) * (1 + |(k : ℝ)|) ^ (-(1 + ε)) * (D * (1 + |(k : ℝ)|) ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2 ^ (1 + ε) * D * ((1 + |(k : ℝ)|) ^ (-(1 + ε)) * (1 + |(k : ℝ)|) ^ (ε / 2)) := by
        ring

/-- `‖u‖^{-p} ≤ 5^p (1 + |Im u|)^{-p}` when `Re u ≥ 1/4`, `p ≥ 0`. -/
lemma norm_rpow_neg_le_of_re {u : ℂ} {p : ℝ} (hp : 0 ≤ p) (hu : 1 / 4 ≤ u.re) :
    ‖u‖ ^ (-p) ≤ 5 ^ p * (1 + |u.im|) ^ (-p) := by
  have hre := re_le_norm u
  have him := abs_im_le_norm u
  have hn : (1 + |u.im|) / 5 ≤ ‖u‖ := by linarith
  have hpos : 0 < (1 + |u.im|) / 5 := by positivity
  refine (Real.rpow_le_rpow_of_nonpos hpos hn (by linarith)).trans (le_of_eq ?_)
  rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5)]
  field_simp

/-- **`∑ m(ρ) (1 + |γ|)^{-(1+ε)}` converges for `L(s, χ)`, `χ ≠ 1`, every `ε > 0`** (zeros with
`1/4 ≤ Re ρ ≤ 1`; `m(u)` is the order of the zero of `L(·, χ)` at `u`, `0` if `L(u, χ) ≠ 0`). -/
theorem LFunction_sum_order_rpow_bdd (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s : Finset ℂ, (∀ u ∈ s, 1 / 4 ≤ u.re ∧ u.re ≤ 1) →
      (∑ u ∈ s, (analyticOrderNatAt (LFunction χ) u : ℝ) * (1 + |u.im|) ^ (-(1 + ε))) ≤ C := by
  have hc : (4 : ℂ).re = 4 := by simp
  have hlow := one_le_norm_LFunction_mul_Z χ hc
  have hZ : 0 < Z (3 / 2) := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (LFunction χ 4)]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set A : ℝ := 10 * N * Z (3 / 2) with hA
  have hA0 : 0 < A := by positivity
  set B : ℤ → ℝ := fun k =>
    max (Real.log (A * (|(k : ℝ) + 1 / 2| + 8)) / Real.log (78 / 77)) 0 with hB
  set W : ℤ → ℝ := fun k => 2 ^ (1 + ε) * (1 + |(k : ℝ)|) ^ (-(1 + ε)) with hW
  have hBs : Summable fun k : ℤ => W k * B k := summable_window_rpow hA0 hε
  refine ⟨∑' k : ℤ, W k * B k, fun s hs => ?_⟩
  refine sum_order_mul_weight_le_tsum _ (fun t => (1 + |t|) ^ (-(1 + ε))) W B
    (fun k => by positivity) (fun k => le_max_right _ _) hBs
    (fun k t h1 h2 => one_add_abs_rpow_neg_le (by linarith) h1 h2) s fun k t hts hwin => ?_
  refine (LFunction_rect_sum_order_le χ hχ k t fun u hu =>
    ⟨(hs u (hts hu)).1, (hs u (hts hu)).2, (hwin u hu).1, (hwin u hu).2⟩).trans ?_
  refine le_trans (le_of_eq ?_) (le_max_left _ _)
  congr 2
  rw [hA]
  ring

/-- **`∑_ρ m(ρ) / |ρ|^{1+ε}` converges for `L(s, χ)`, `χ ≠ 1`, every `ε > 0`** (zeros with
`1/4 ≤ Re ρ ≤ 1`). -/
theorem LFunction_sum_order_norm_rpow_bdd (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s : Finset ℂ, (∀ u ∈ s, 1 / 4 ≤ u.re ∧ u.re ≤ 1) →
      (∑ u ∈ s, (analyticOrderNatAt (LFunction χ) u : ℝ) * ‖u‖ ^ (-(1 + ε))) ≤ C := by
  obtain ⟨C, hC⟩ := LFunction_sum_order_rpow_bdd χ hχ hε
  refine ⟨5 ^ (1 + ε) * C, fun s hs => ?_⟩
  calc (∑ u ∈ s, (analyticOrderNatAt (LFunction χ) u : ℝ) * ‖u‖ ^ (-(1 + ε)))
      ≤ ∑ u ∈ s, (analyticOrderNatAt (LFunction χ) u : ℝ) *
          (5 ^ (1 + ε) * (1 + |u.im|) ^ (-(1 + ε))) :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
          (norm_rpow_neg_le_of_re (by linarith) (hs u hu).1) (Nat.cast_nonneg _)
    _ = 5 ^ (1 + ε) * ∑ u ∈ s, (analyticOrderNatAt (LFunction χ) u : ℝ) *
          (1 + |u.im|) ^ (-(1 + ε)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ 5 ^ (1 + ε) * C := mul_le_mul_of_nonneg_left (hC s hs) (by positivity)

/-- **`∑ m(ρ) (1 + |γ|)^{-(1+ε)}` converges for `ζ`, every `ε > 0`** (zeros with
`1/4 ≤ Re ρ ≤ 1` and `|Im ρ| ≥ 9`). -/
theorem riemannZeta_sum_order_rpow_bdd {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s : Finset ℂ, (∀ u ∈ s, 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ 9 ≤ |u.im|) →
      (∑ u ∈ s, (analyticOrderNatAt riemannZeta u : ℝ) * (1 + |u.im|) ^ (-(1 + ε))) ≤ C := by
  have hc : ((4 : ℂ) + ((0 : ℝ) : ℂ) * I).re = 4 := by simp
  have hlow := one_le_norm_riemannZeta_mul_Z hc
  have hZ : 0 < Z (3 / 2) := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (riemannZeta ((4 : ℂ) + ((0 : ℝ) : ℂ) * I))]
  set A : ℝ := 11 * Z (3 / 2) with hA
  have hA0 : 0 < A := by positivity
  set B : ℤ → ℝ := fun k =>
    max (Real.log (A * (|(k : ℝ) + 1 / 2| + 8)) / Real.log (78 / 77)) 0 with hB
  set W : ℤ → ℝ := fun k => 2 ^ (1 + ε) * (1 + |(k : ℝ)|) ^ (-(1 + ε)) with hW
  have hBs : Summable fun k : ℤ => W k * B k := summable_window_rpow hA0 hε
  refine ⟨∑' k : ℤ, W k * B k, fun s hs => ?_⟩
  refine sum_order_mul_weight_le_tsum _ (fun t => (1 + |t|) ^ (-(1 + ε))) W B
    (fun k => by positivity) (fun k => le_max_right _ _) hBs
    (fun k t h1 h2 => one_add_abs_rpow_neg_le (by linarith) h1 h2) s fun k t hts hwin => ?_
  rcases t.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp only [Finset.sum_empty]
    exact le_max_right _ _
  have hT : 8 ≤ |(k : ℝ) + 1 / 2| := by
    obtain ⟨-, -, h9⟩ := hs u₀ (hts hu₀)
    obtain ⟨h1, h2⟩ := hwin u₀ hu₀
    rcases le_or_gt 0 u₀.im with h0 | h0
    · rw [abs_of_nonneg h0] at h9
      rw [abs_of_pos (by linarith)]
      linarith
    · rw [abs_of_neg h0] at h9
      rw [abs_of_neg (by linarith)]
      linarith
  refine (riemannZeta_rect_sum_order_le hT t fun u hu =>
    ⟨(hs u (hts hu)).1, (hs u (hts hu)).2.1, (hwin u hu).1, (hwin u hu).2⟩).trans ?_
  refine le_trans (le_of_eq ?_) (le_max_left _ _)
  congr 2
  rw [hA]
  ring

/-- **`∑_ρ m(ρ) / |ρ|^{1+ε}` converges for `ζ`, every `ε > 0`** (zeros with `1/4 ≤ Re ρ ≤ 1`
and `|Im ρ| ≥ 9`). -/
theorem riemannZeta_sum_order_norm_rpow_bdd {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s : Finset ℂ, (∀ u ∈ s, 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ 9 ≤ |u.im|) →
      (∑ u ∈ s, (analyticOrderNatAt riemannZeta u : ℝ) * ‖u‖ ^ (-(1 + ε))) ≤ C := by
  obtain ⟨C, hC⟩ := riemannZeta_sum_order_rpow_bdd hε
  refine ⟨5 ^ (1 + ε) * C, fun s hs => ?_⟩
  calc (∑ u ∈ s, (analyticOrderNatAt riemannZeta u : ℝ) * ‖u‖ ^ (-(1 + ε)))
      ≤ ∑ u ∈ s, (analyticOrderNatAt riemannZeta u : ℝ) *
          (5 ^ (1 + ε) * (1 + |u.im|) ^ (-(1 + ε))) :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
          (norm_rpow_neg_le_of_re (by linarith) (hs u hu).1) (Nat.cast_nonneg _)
    _ = 5 ^ (1 + ε) * ∑ u ∈ s, (analyticOrderNatAt riemannZeta u : ℝ) *
          (1 + |u.im|) ^ (-(1 + ε)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ 5 ^ (1 + ε) * C := mul_le_mul_of_nonneg_left (hC s hs) (by positivity)

end RiemannLab
