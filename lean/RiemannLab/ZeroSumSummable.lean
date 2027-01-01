import RiemannLab.ZeroSumRpow
import RiemannLab.ZeroMult

/-!
# `∑_ρ m(ρ)/|ρ|^{1+ε}` and the Hadamard sum `∑_ρ m(ρ)/|ρ|²` as genuine `Summable` statements

CLASSICAL (the convergence exponent of the zeros of `ζ` and of `L(s, χ)` is at most `1`, and the
Hadamard sum `∑_ρ 1/|ρ|²` converges; a formalisation of a known result, Step 5 batch,
1 Jan 2027).

`ZeroSumRpow.lean` bounds the sums `∑_{u ∈ s} m(u) w(u)` uniformly over *finite* sets `s` in the
strip. Here we turn these bounds into `Summable` statements over the (uncountable) strip type, where
`m(u) = analyticOrderNatAt f u` vanishes off the zeros, and over the set of distinct zeros:

* `summable_subtype_of_finset_bdd`: a uniform bound on finite sums of a nonnegative weight over
  points satisfying `P` gives summability over the subtype `{u // P u}`.
* `LFunction_summable_order_rpow`, `LFunction_summable_order_norm_rpow`: for `χ ≠ 1` mod `N` and
  every `ε > 0`, `u ↦ m(u) (1 + |Im u|)^{-(1+ε)}` and `u ↦ m(u) |u|^{-(1+ε)}` are summable over
  `1/4 ≤ Re u ≤ 1`.
* `LFunction_summable_order_div_norm_sq`: the Hadamard sum `∑ m(ρ)/|ρ|²` converges.
* `LFunction_summable_zeros_norm_rpow`, `LFunction_summable_zeros_div_norm_sq`: the same without
  multiplicity, over the distinct zeros of `L(·, χ)` in `1/4 ≤ Re u ≤ 1` (uses `m(ρ) ≥ 1`).
* `riemannZeta_summable_order_rpow`, `riemannZeta_summable_order_norm_rpow`,
  `riemannZeta_summable_order_div_norm_sq`: the same for `ζ` over `1/4 ≤ Re u ≤ 1`, `9 ≤ |Im u|`.

No hypothesis on the zeros; a density statement, nothing about their location (not RH/GRH, not
`PickHypF`).
-/

open Complex Set Filter Topology DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- **Finite bounds give summability over a subtype.** If `g ≥ 0` on `P` and the sums of `g` over
every finite set of points satisfying `P` are at most `C`, then `g` is summable on `{u // P u}`. -/
theorem summable_subtype_of_finset_bdd {P : ℂ → Prop} {g : ℂ → ℝ} (hg : ∀ u, P u → 0 ≤ g u)
    {C : ℝ} (hC : ∀ s : Finset ℂ, (∀ u ∈ s, P u) → (∑ u ∈ s, g u) ≤ C) :
    Summable fun u : {u : ℂ // P u} => g u := by
  refine summable_of_sum_le (c := C) (fun u => hg u u.2) fun s => ?_
  have hP : ∀ u ∈ s.map (Function.Embedding.subtype P), P u := by
    intro u hu
    obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hu
    exact v.2
  have h := hC _ hP
  rwa [Finset.sum_map] at h

/-- `x^{-(1+1)} = (x²)⁻¹` for `x ≥ 0`. -/
lemma rpow_neg_two_eq_inv_sq {x : ℝ} (hx : 0 ≤ x) : x ^ (-(1 + 1 : ℝ)) = (x ^ 2)⁻¹ := by
  rw [Real.rpow_neg hx, show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- **`u ↦ m(u) (1 + |Im u|)^{-(1+ε)}` is summable on `1/4 ≤ Re u ≤ 1`** for `L(s, χ)`, `χ ≠ 1`,
every `ε > 0` (`m(u)` is the order of the zero of `L(·, χ)` at `u`, `0` if `L(u, χ) ≠ 0`). -/
theorem LFunction_summable_order_rpow (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ε : ℝ}
    (hε : 0 < ε) :
    Summable fun u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1} =>
      (analyticOrderNatAt (LFunction χ) (u : ℂ) : ℝ) * (1 + |(u : ℂ).im|) ^ (-(1 + ε)) := by
  obtain ⟨C, hC⟩ := LFunction_sum_order_rpow_bdd χ hχ hε
  exact summable_subtype_of_finset_bdd
    (g := fun u => (analyticOrderNatAt (LFunction χ) u : ℝ) * (1 + |u.im|) ^ (-(1 + ε)))
    (fun u _ => by positivity) hC

/-- **`∑_ρ m(ρ)/|ρ|^{1+ε}` converges for `L(s, χ)`, `χ ≠ 1`, every `ε > 0`** (summability over
`1/4 ≤ Re u ≤ 1`). -/
theorem LFunction_summable_order_norm_rpow (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ε : ℝ}
    (hε : 0 < ε) :
    Summable fun u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1} =>
      (analyticOrderNatAt (LFunction χ) (u : ℂ) : ℝ) * ‖(u : ℂ)‖ ^ (-(1 + ε)) := by
  obtain ⟨C, hC⟩ := LFunction_sum_order_norm_rpow_bdd χ hχ hε
  exact summable_subtype_of_finset_bdd
    (g := fun u => (analyticOrderNatAt (LFunction χ) u : ℝ) * ‖u‖ ^ (-(1 + ε)))
    (fun u _ => by positivity) hC

/-- **Hadamard sum for `L(s, χ)`, `χ ≠ 1`: `∑_ρ m(ρ)/|ρ|²` converges** (over `1/4 ≤ Re u ≤ 1`). -/
theorem LFunction_summable_order_div_norm_sq (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Summable fun u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1} =>
      (analyticOrderNatAt (LFunction χ) (u : ℂ) : ℝ) / ‖(u : ℂ)‖ ^ 2 := by
  refine (LFunction_summable_order_norm_rpow χ hχ one_pos).congr fun u => ?_
  rw [rpow_neg_two_eq_inv_sq (norm_nonneg _)]
  exact (div_eq_mul_inv _ _).symm

/-- **Distinct zeros of `L(s, χ)`, `χ ≠ 1`: `∑_ρ |ρ|^{-(1+ε)}` converges** for every `ε > 0`, over
the zeros with `1/4 ≤ Re ρ ≤ 1` (each counted once). -/
theorem LFunction_summable_zeros_norm_rpow (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {ε : ℝ}
    (hε : 0 < ε) :
    Summable fun ρ : {u : ℂ // LFunction χ u = 0 ∧ 1 / 4 ≤ u.re ∧ u.re ≤ 1} =>
      ‖(ρ : ℂ)‖ ^ (-(1 + ε)) := by
  obtain ⟨C, hC⟩ := LFunction_sum_order_norm_rpow_bdd χ hχ hε
  refine summable_subtype_of_finset_bdd (g := fun u => ‖u‖ ^ (-(1 + ε))) (C := C)
    (fun u _ => by positivity) fun s hs => ?_
  refine le_trans (Finset.sum_le_sum fun u hu => ?_) (hC s fun u hu => (hs u hu).2)
  have h1 : (1 : ℝ) ≤ (analyticOrderNatAt (LFunction χ) u : ℝ) := by
    exact_mod_cast one_le_mult χ hχ (hs u hu).1
  have h0 : 0 ≤ ‖u‖ ^ (-(1 + ε)) := by positivity
  nlinarith

/-- **Distinct zeros of `L(s, χ)`, `χ ≠ 1`: the Hadamard sum `∑_ρ 1/|ρ|²` converges** (zeros with
`1/4 ≤ Re ρ ≤ 1`, each counted once). -/
theorem LFunction_summable_zeros_div_norm_sq (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Summable fun ρ : {u : ℂ // LFunction χ u = 0 ∧ 1 / 4 ≤ u.re ∧ u.re ≤ 1} =>
      (‖(ρ : ℂ)‖ ^ 2)⁻¹ := by
  refine (LFunction_summable_zeros_norm_rpow χ hχ one_pos).congr fun u => ?_
  rw [rpow_neg_two_eq_inv_sq (norm_nonneg _)]

/-- **`u ↦ m(u) (1 + |Im u|)^{-(1+ε)}` is summable for `ζ`**, every `ε > 0`, over
`1/4 ≤ Re u ≤ 1`, `9 ≤ |Im u|`. -/
theorem riemannZeta_summable_order_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable fun u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ 9 ≤ |u.im|} =>
      (analyticOrderNatAt riemannZeta (u : ℂ) : ℝ) * (1 + |(u : ℂ).im|) ^ (-(1 + ε)) := by
  obtain ⟨C, hC⟩ := riemannZeta_sum_order_rpow_bdd hε
  exact summable_subtype_of_finset_bdd
    (g := fun u => (analyticOrderNatAt riemannZeta u : ℝ) * (1 + |u.im|) ^ (-(1 + ε)))
    (fun u _ => by positivity) hC

/-- **`∑_ρ m(ρ)/|ρ|^{1+ε}` converges for `ζ`**, every `ε > 0`, over `1/4 ≤ Re u ≤ 1`,
`9 ≤ |Im u|`. -/
theorem riemannZeta_summable_order_norm_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable fun u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ 9 ≤ |u.im|} =>
      (analyticOrderNatAt riemannZeta (u : ℂ) : ℝ) * ‖(u : ℂ)‖ ^ (-(1 + ε)) := by
  obtain ⟨C, hC⟩ := riemannZeta_sum_order_norm_rpow_bdd hε
  exact summable_subtype_of_finset_bdd
    (g := fun u => (analyticOrderNatAt riemannZeta u : ℝ) * ‖u‖ ^ (-(1 + ε)))
    (fun u _ => by positivity) hC

/-- **Hadamard sum for `ζ`: `∑_ρ m(ρ)/|ρ|²` converges** (over `1/4 ≤ Re u ≤ 1`, `9 ≤ |Im u|`). -/
theorem riemannZeta_summable_order_div_norm_sq :
    Summable fun u : {u : ℂ // 1 / 4 ≤ u.re ∧ u.re ≤ 1 ∧ 9 ≤ |u.im|} =>
      (analyticOrderNatAt riemannZeta (u : ℂ) : ℝ) / ‖(u : ℂ)‖ ^ 2 := by
  refine (riemannZeta_summable_order_norm_rpow one_pos).congr fun u => ?_
  rw [rpow_neg_two_eq_inv_sq (norm_nonneg _)]
  exact (div_eq_mul_inv _ _).symm

end RiemannLab
