import RiemannLab.OmegaPsiZero

/-!
# Landau–Ingham oscillation with the multiplicity of the zero

`OmegaPsiZero.lean` proves that a zero `ρ` of `ζ` with `Re ρ > 0` forces
`ψ(n) − n = Ω±(n^{Re ρ})` with every constant `C < 1/|ρ|`, and the closed-line bridge: an eventual
one-sided bound `ψ(n) ≤ n + C n^β + K` puts every zero with `Re ρ ≥ β` on the line `Re ρ = β`
with `|ρ| ≥ 1/C`. The boundary Landau theorem now records the order of the zero
(`order_div_norm_le_of_partialSum_defect`: `m/‖ρ‖ ≤ C`, `m = analyticOrderNatAt E ρ`). This file
transfers that to `ζ` and to the Dedekind zeta `ζ(s) L(s, χ₋₄)` of `ℚ(i)`.

Main results:

* `frequently_psi_rpow_of_zero_order` (unconditional): if `ζ(ρ) = 0`, `Re ρ > 0`, `m` is the
  order of the zero and `C < m/‖ρ‖`, then `ψ(n) > n + C n^{Re ρ}` and `ψ(n) < n − C n^{Re ρ}`
  each hold for infinitely many `n`. A multiple zero forces a proportionally larger oscillation.
* `re_eq_and_order_le_of_psi_le` / `…_of_psi_ge` (**closed-line bridge with multiplicity**,
  conditional on the one-sided bound): if `ψ(n) ≤ n + C n^β + K` (resp. `≥ n − C n^β − K`) for all
  large `n`, `0 < β`, then every zero `ρ` with `Re ρ ≥ β` has `Re ρ = β` and order
  `m(ρ) ≤ C ‖ρ‖`.
* `analyticOrderNatAt_riemannZeta_eq_one_of_psi_le`: under the same bound, every zero with
  `Re ρ ≥ β` and `‖ρ‖ < 2/C` is **simple**.
* `frequently_split_chi4_rpow_of_zero_order`, `re_eq_and_order_le_of_split_chi4_le` / `_ge`: the
  same for the split-prime sum `Σ_{k ≤ n} Λ(k)(1 + χ₋₄(k))`, with the order
  `m_ζ(ρ) + m_L(ρ)` of `ζ · L(·, χ₋₄)` at `ρ`.
* `not_common_zero_of_split_chi4_le`: under the split-prime one-sided bound, `ζ` and `L(·, χ₋₄)`
  have no common zero with `Re ρ ≥ β` and `C ‖ρ‖ < 2`.

**Honesty label.** Classical in substance (Landau 1905; Ingham, *The distribution of prime
numbers*, Thm. 33 and Ch. V give the constant `1/|ρ|`; the multiplicity form `m/|ρ|` is the same
argument), newly formalised. The `Ω±` statements are conditional on the *existence* of a zero; the
bridges are conditional on the one-sided bound, which is open for every `β < 1`. Nothing here
proves a zero-free half-plane, `PickHypF`, `ZeroFreeRe`, RH or GRH.
-/

open Complex Set Filter Topology DirichletCharacter ArithmeticFunction
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open MellinKernels
open RiemannLab.EM (chi4 chi4_ne_one)

/-! ### The general statements -/

/-- An entire function that is nonzero at some point is not eventually zero near any point. -/
lemma not_eventually_zero_of_entire {E : ℂ → ℂ} (hE : Differentiable ℂ E) {w : ℂ} (hw : E w ≠ 0)
    (ρ : ℂ) : ¬ ∀ᶠ z in 𝓝 ρ, E z = 0 := by
  intro h
  have hA : AnalyticOnNhd ℂ E univ := hE.differentiableOn.analyticOnNhd isOpen_univ
  exact hw (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ ρ) h (mem_univ w))

/-- **`Ω±(n^β)` with the multiplicity** (general form). As `frequently_partialSum_rpow_of_zero`,
with every constant `C < m/‖ρ‖`, `m = analyticOrderNatAt E ρ`. -/
theorem frequently_partialSum_rpow_of_zero_order {a : ℕ → ℂ} (ha : 0 ≤ a) {K₁ : ℝ}
    (hSK : ∀ n : ℕ, (S a n).re ≤ K₁ * n) {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hreal : ∀ x : ℝ, β ≤ x → E x ≠ 0)
    (hlog : ∀ s : ℂ, 1 < s.re → E s * LSeries a s = E s / (s - 1) - deriv E s)
    {ρ : ℂ} (hρ : ρ.re = β) (hρ0 : E ρ = 0) {C : ℝ}
    (hC : C < (analyticOrderNatAt E ρ : ℝ) / ‖ρ‖) :
    (∃ᶠ n : ℕ in atTop, (n : ℝ) + C * (n : ℝ) ^ β < (S a n).re) ∧
      ∃ᶠ n : ℕ in atTop, (S a n).re < (n : ℝ) - C * (n : ℝ) ^ β := by
  constructor
  · by_contra h
    rw [not_frequently] at h
    obtain ⟨K, hK, hKb⟩ := exists_bound_of_eventually_nonpos
      (f := fun n => (S a n).re - n - C * (n : ℝ) ^ β)
      (h.mono fun n hn => by push Not at hn; linarith)
    have := order_div_norm_le_of_partialSum_defect ha (C := C) (ε := 1) (.inl rfl) hβ0 hβ1 hK
      hSK (fun n _ => by have := hKb n; linarith) hE hreal hlog hρ hρ0
    linarith
  · by_contra h
    rw [not_frequently] at h
    obtain ⟨K, hK, hKb⟩ := exists_bound_of_eventually_nonpos
      (f := fun n => (n : ℝ) - C * (n : ℝ) ^ β - (S a n).re)
      (h.mono fun n hn => by push Not at hn; linarith)
    have := order_div_norm_le_of_partialSum_defect ha (C := C) (ε := -1) (.inr rfl) hβ0 hβ1 hK
      hSK (fun n _ => by have := hKb n; linarith) hE hreal hlog hρ hρ0
    linarith

/-- Core of the closed-line bridge, with an arbitrary level `L > 0`: if `f n > c n^{Re ρ}`
infinitely often for every `c ∈ (0, L)`, and `f n ≤ C n^β + K` eventually, with `Re ρ ≥ β > 0`,
then `Re ρ = β` and `L ≤ C`. -/
lemma re_eq_and_le_of_frequently {f : ℕ → ℝ} {β C K L : ℝ} (hβ : 0 < β) {ρ : ℂ}
    (hρ : β ≤ ρ.re) (hL : 0 < L)
    (hfreq : ∀ c : ℝ, 0 < c → c < L → ∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ ρ.re < f n)
    (hbound : ∀ᶠ n : ℕ in atTop, f n ≤ C * (n : ℝ) ^ β + K) :
    ρ.re = β ∧ L ≤ C := by
  have hhalf : L / 2 < L := by linarith
  have key : ∀ c : ℝ, 0 < c → c < L → (C < c ∨ β < ρ.re) → False := by
    intro c hc0 hc1 hcase
    obtain ⟨n, h1, h2, h3⟩ := ((hfreq c hc0 hc1).and_eventually
      ((eventually_rpow_dominate (K := K) hβ hρ hc0 hcase).and hbound)).exists
    linarith
  rcases lt_or_eq_of_le hρ with hlt | heq
  · exact (key _ (by positivity) hhalf (.inr hlt)).elim
  · refine ⟨heq.symm, ?_⟩
    by_contra hC
    push Not at hC
    exact key (max (L / 2) ((C + L) / 2)) (lt_max_of_lt_left (by positivity))
      (max_lt hhalf (by linarith)) (.inl (lt_max_of_lt_right (by linarith)))

/-! ### `ζ` -/

/-- The analytic order is unchanged by an analytic factor that does not vanish at the point. -/
lemma analyticOrderNatAt_eq_of_eventuallyEq_mul {E F u : ℂ → ℂ} {ρ : ℂ}
    (hF : AnalyticAt ℂ F ρ) (hu : AnalyticAt ℂ u ρ) (hu0 : u ρ ≠ 0)
    (hEq : E =ᶠ[𝓝 ρ] fun s => u s * F s) :
    analyticOrderNatAt E ρ = analyticOrderNatAt F ρ := by
  have h1 : analyticOrderAt E ρ = analyticOrderAt F ρ := by
    rw [analyticOrderAt_congr hEq, analyticOrderAt_fun_mul hu hF,
      hu.analyticOrderAt_eq_zero.mpr hu0, zero_add]
  simp [analyticOrderNatAt, h1]

/-- `ζ` is analytic away from `s = 1`. -/
lemma analyticAt_riemannZeta {ρ : ℂ} (hρ1 : ρ ≠ 1) : AnalyticAt ℂ riemannZeta ρ :=
  DifferentiableOn.analyticAt (s := {s : ℂ | s ≠ 1})
    (fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt)
    (isOpen_ne.mem_nhds hρ1)

/-- If `Z(s) = (s - 1) ζ(s)` for `s ≠ 1`, then `Z` and `ζ` have the same order at every `ρ ≠ 1`. -/
lemma analyticOrderNatAt_zetaMulSub {Z : ℂ → ℂ}
    (hZ : ∀ s : ℂ, s ≠ 1 → Z s = (s - 1) * riemannZeta s) {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    analyticOrderNatAt Z ρ = analyticOrderNatAt riemannZeta ρ := by
  refine analyticOrderNatAt_eq_of_eventuallyEq_mul (u := fun s => s - 1)
    (analyticAt_riemannZeta hρ1) (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hρ1) ?_
  filter_upwards [isOpen_ne.mem_nhds hρ1] with s hs using hZ s hs

/-- **Landau–Ingham with multiplicity: `ψ(n) − n = Ω±(m n^{Re ρ}/|ρ|)`** (unconditional). If
`ζ(ρ) = 0`, `Re ρ > 0`, `m = analyticOrderNatAt ζ ρ` and `C < m/‖ρ‖`, then `ψ(n) > n + C n^{Re ρ}`
and `ψ(n) < n − C n^{Re ρ}` each hold for infinitely many `n`. -/
theorem frequently_psi_rpow_of_zero_order {ρ : ℂ} (hρ0 : riemannZeta ρ = 0) (hρpos : 0 < ρ.re)
    {C : ℝ} (hC : C < (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖) :
    (∃ᶠ n : ℕ in atTop, (n : ℝ) + C * (n : ℝ) ^ ρ.re < ∑ k ∈ Finset.Icc 1 n, Λ k) ∧
      ∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, Λ k < (n : ℝ) - C * (n : ℝ) ^ ρ.re := by
  obtain ⟨Z, hZd, hZ1, hZ⟩ := exists_zetaMulSub
  have ha : 0 ≤ (fun n => (Λ n : ℂ)) := fun n => Complex.zero_le_real.mpr vonMangoldt_nonneg
  have hρ1' := re_lt_one_of_riemannZeta_eq_zero hρ0
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at hρ1'; norm_num at hρ1'
  rw [← analyticOrderNatAt_zetaMulSub hZ hρ1] at hC
  have h := frequently_partialSum_rpow_of_zero_order ha (K₁ := Real.log 4 + 4)
    (fun n => by rw [S_re_ofReal]; exact sum_Icc_vonMangoldt_le n) hZd hρpos hρ1'
    (fun x hx => zetaMulSub_real_ne_zero hZ1 hZ (by linarith)) (zetaMulSub_hlog hZ) rfl
    (by rw [hZ ρ hρ1, hρ0, mul_zero]) hC
  simp only [S_re_ofReal] at h
  exact h

/-- A zero of `ζ` (away from `s = 1`) has order at least `1`. -/
lemma one_le_analyticOrderNatAt_riemannZeta {ρ : ℂ} (hρ0 : riemannZeta ρ = 0) (hρ1 : ρ ≠ 1) :
    1 ≤ analyticOrderNatAt riemannZeta ρ := by
  obtain ⟨Z, hZd, hZ1, hZ⟩ := exists_zetaMulSub
  rw [← analyticOrderNatAt_zetaMulSub hZ hρ1]
  exact (tendsto_sub_mul_logDeriv_analyticOrderNatAt (hZd.analyticAt ρ)
    (by rw [hZ ρ hρ1, hρ0, mul_zero])
    (not_eventually_zero_of_entire hZd (w := 1) (by rw [hZ1]; exact one_ne_zero) ρ)).1

/-- **Closed-line bridge with multiplicity, upper side.** If `ψ(n) ≤ n + C n^β + K` for all large
`n` (`0 < β`), every zero `ρ` of `ζ` with `Re ρ ≥ β` has `Re ρ = β` and order `m(ρ) ≤ C ‖ρ‖`. -/
theorem re_eq_and_order_le_of_psi_le {β C K : ℝ} (hβ : 0 < β)
    (hψ : ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, Λ k ≤ n + C * (n : ℝ) ^ β + K)
    {ρ : ℂ} (hρ0 : riemannZeta ρ = 0) (hρ : β ≤ ρ.re) :
    ρ.re = β ∧ (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ C * ‖ρ‖ := by
  have hρpos : 0 < ρ.re := by linarith
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.mpr fun h => by rw [h] at hρpos; simp at hρpos
  have hρ1 : ρ ≠ 1 := by
    intro h; have := re_lt_one_of_riemannZeta_eq_zero hρ0; rw [h] at this; norm_num at this
  have hm : (1 : ℝ) ≤ analyticOrderNatAt riemannZeta ρ := by
    exact_mod_cast one_le_analyticOrderNatAt_riemannZeta hρ0 hρ1
  have h := re_eq_and_le_of_frequently (f := fun n => ∑ k ∈ Finset.Icc 1 n, Λ k - n)
    (C := C) (K := K)
    (L := (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖) hβ hρ (div_pos (by linarith) hρn)
    (fun c _ hc => (frequently_psi_rpow_of_zero_order hρ0 hρpos hc).1.mono fun n hn => by
      linarith)
    (hψ.mono fun n hn => by linarith)
  exact ⟨h.1, (div_le_iff₀ hρn).mp h.2⟩

/-- **Closed-line bridge with multiplicity, lower side.** If `ψ(n) ≥ n − C n^β − K` for all large
`n` (`0 < β`), every zero `ρ` of `ζ` with `Re ρ ≥ β` has `Re ρ = β` and order `m(ρ) ≤ C ‖ρ‖`. -/
theorem re_eq_and_order_le_of_psi_ge {β C K : ℝ} (hβ : 0 < β)
    (hψ : ∀ᶠ n : ℕ in atTop, (n : ℝ) - C * (n : ℝ) ^ β - K ≤ ∑ k ∈ Finset.Icc 1 n, Λ k)
    {ρ : ℂ} (hρ0 : riemannZeta ρ = 0) (hρ : β ≤ ρ.re) :
    ρ.re = β ∧ (analyticOrderNatAt riemannZeta ρ : ℝ) ≤ C * ‖ρ‖ := by
  have hρpos : 0 < ρ.re := by linarith
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.mpr fun h => by rw [h] at hρpos; simp at hρpos
  have hρ1 : ρ ≠ 1 := by
    intro h; have := re_lt_one_of_riemannZeta_eq_zero hρ0; rw [h] at this; norm_num at this
  have hm : (1 : ℝ) ≤ analyticOrderNatAt riemannZeta ρ := by
    exact_mod_cast one_le_analyticOrderNatAt_riemannZeta hρ0 hρ1
  have h := re_eq_and_le_of_frequently (f := fun n => n - ∑ k ∈ Finset.Icc 1 n, Λ k)
    (C := C) (K := K)
    (L := (analyticOrderNatAt riemannZeta ρ : ℝ) / ‖ρ‖) hβ hρ (div_pos (by linarith) hρn)
    (fun c _ hc => (frequently_psi_rpow_of_zero_order hρ0 hρpos hc).2.mono fun n hn => by
      linarith)
    (hψ.mono fun n hn => by linarith)
  exact ⟨h.1, (div_le_iff₀ hρn).mp h.2⟩

/-- **Simplicity under the one-sided bound.** If `ψ(n) ≤ n + C n^β + K` for all large `n`
(`0 < β`), every zero `ρ` of `ζ` with `Re ρ ≥ β` and `C ‖ρ‖ < 2` is simple. -/
theorem analyticOrderNatAt_riemannZeta_eq_one_of_psi_le {β C K : ℝ} (hβ : 0 < β)
    (hψ : ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, Λ k ≤ n + C * (n : ℝ) ^ β + K)
    {ρ : ℂ} (hρ0 : riemannZeta ρ = 0) (hρ : β ≤ ρ.re) (hCρ : C * ‖ρ‖ < 2) :
    analyticOrderNatAt riemannZeta ρ = 1 := by
  have hρ1 : ρ ≠ 1 := by
    intro h; have := re_lt_one_of_riemannZeta_eq_zero hρ0; rw [h] at this; norm_num at this
  have h1 := one_le_analyticOrderNatAt_riemannZeta hρ0 hρ1
  have h2 := (re_eq_and_order_le_of_psi_le hβ hψ hρ0 hρ).2
  have h3 : (analyticOrderNatAt riemannZeta ρ : ℝ) < 2 := h2.trans_lt hCρ
  have h4 : analyticOrderNatAt riemannZeta ρ < 2 := by exact_mod_cast h3
  omega

/-! ### The split-prime sum of `ℚ(i)` -/

/-- The order of `E = (s − 1) ζ(s) L(s, χ₋₄)` at a point `ρ ≠ 1` is the sum of the orders of `ζ`
and `L(·, χ₋₄)`, provided `E` is not identically zero near `ρ`. -/
lemma analyticOrderNatAt_split_chi4 {E : ℂ → ℂ}
    (hEeq : ∀ s : ℂ, s ≠ 1 → E s = (s - 1) * riemannZeta s * LFunction chi4 s)
    {ρ : ℂ} (hρ1 : ρ ≠ 1) (hnz : ¬ ∀ᶠ z in 𝓝 ρ, E z = 0) :
    analyticOrderNatAt E ρ =
      analyticOrderNatAt riemannZeta ρ + analyticOrderNatAt (LFunction chi4) ρ := by
  have hζa := analyticAt_riemannZeta hρ1
  have hLa : AnalyticAt ℂ (LFunction chi4) ρ :=
    (differentiable_LFunction chi4_ne_one).analyticAt ρ
  have hua : AnalyticAt ℂ (fun s : ℂ => s - 1) ρ := analyticAt_id.sub analyticAt_const
  have hEq : E =ᶠ[𝓝 ρ] fun s => (s - 1) * (riemannZeta s * LFunction chi4 s) := by
    filter_upwards [isOpen_ne.mem_nhds hρ1] with s hs
    rw [hEeq s hs, mul_assoc]
  have hord : analyticOrderAt E ρ =
      analyticOrderAt riemannZeta ρ + analyticOrderAt (LFunction chi4) ρ := by
    rw [analyticOrderAt_congr hEq, analyticOrderAt_fun_mul hua
      (show AnalyticAt ℂ (fun s => riemannZeta s * LFunction chi4 s) ρ from hζa.mul hLa),
      hua.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hρ1), zero_add,
      analyticOrderAt_fun_mul hζa hLa]
  have hne : analyticOrderAt E ρ ≠ ⊤ := fun h => hnz (analyticOrderAt_eq_top.mp h)
  rw [hord] at hne
  have hζne : analyticOrderAt riemannZeta ρ ≠ ⊤ := fun h => hne (by rw [h, top_add])
  have hLne : analyticOrderAt (LFunction chi4) ρ ≠ ⊤ := fun h => hne (by rw [h, add_top])
  simp only [analyticOrderNatAt, hord]
  exact ENat.toNat_add hζne hLne

/-- **`Ω±` for the split-prime sum, with multiplicity** (unconditional): if `ρ` is a zero of `ζ` or
of `L(·, χ₋₄)` with `Re ρ > 0`, `m = m_ζ(ρ) + m_L(ρ)` and `C < m/‖ρ‖`, then
`Σ_{k ≤ n} Λ(k)(1 + χ₋₄(k)) > n + C n^{Re ρ}` and `< n − C n^{Re ρ}` each hold infinitely often. -/
theorem frequently_split_chi4_rpow_of_zero_order {ρ : ℂ}
    (hρ0 : riemannZeta ρ = 0 ∨ LFunction chi4 ρ = 0) (hρpos : 0 < ρ.re) {C : ℝ}
    (hC : C < ((analyticOrderNatAt riemannZeta ρ + analyticOrderNatAt (LFunction chi4) ρ : ℕ) :
      ℝ) / ‖ρ‖) :
    (∃ᶠ n : ℕ in atTop, (n : ℝ) + C * (n : ℝ) ^ ρ.re <
        (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re) ∧
      ∃ᶠ n : ℕ in atTop, (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re <
        (n : ℝ) - C * (n : ℝ) ^ ρ.re := by
  obtain ⟨E, hEd, hreal, hlog, hEeq⟩ := exists_split_chi4_setup
  have ha : 0 ≤ (fun n => (Λ n : ℂ) * (1 + chi4 n)) := fun n =>
    mul_nonneg (Complex.zero_le_real.mpr vonMangoldt_nonneg) (one_add_chi4_nonneg n)
  have hρ1' : ρ.re < 1 := by
    by_contra h
    rcases hρ0 with h0 | h0
    · exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) h0
    · exact LFunction_ne_zero_of_one_le_re chi4 (.inl chi4_ne_one) (not_lt.mp h) h0
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at hρ1'; norm_num at hρ1'
  have hEρ : E ρ = 0 := by
    rw [hEeq ρ hρ1]
    rcases hρ0 with h0 | h0 <;> simp [h0]
  have hnz := not_eventually_zero_of_entire hEd (w := 1) (hreal 1 one_pos) ρ
  rw [← analyticOrderNatAt_split_chi4 hEeq hρ1 hnz] at hC
  exact frequently_partialSum_rpow_of_zero_order ha split_chi4_partialSum_le hEd hρpos hρ1'
    (fun x hx => hreal x (by linarith)) hlog rfl hEρ hC

/-- At a zero of `ζ · L(·, χ₋₄)` (away from `1`) the total order `m_ζ + m_L` is at least `1`. -/
lemma one_le_order_split_chi4 {ρ : ℂ} (hρ0 : riemannZeta ρ = 0 ∨ LFunction chi4 ρ = 0)
    (hρ1 : ρ ≠ 1) :
    1 ≤ analyticOrderNatAt riemannZeta ρ + analyticOrderNatAt (LFunction chi4) ρ := by
  obtain ⟨E, hEd, hreal, hlog, hEeq⟩ := exists_split_chi4_setup
  have hnz := not_eventually_zero_of_entire hEd (w := 1) (hreal 1 one_pos) ρ
  rw [← analyticOrderNatAt_split_chi4 hEeq hρ1 hnz]
  refine (tendsto_sub_mul_logDeriv_analyticOrderNatAt (hEd.analyticAt ρ) ?_ hnz).1
  rw [hEeq ρ hρ1]
  rcases hρ0 with h0 | h0 <;> simp [h0]

/-- Shared core of the two split-prime bridges. -/
lemma re_eq_and_order_le_split_chi4_aux {f : ℕ → ℝ} {β C K : ℝ} (hβ : 0 < β) {ρ : ℂ}
    (hρ0 : riemannZeta ρ = 0 ∨ LFunction chi4 ρ = 0) (hρ : β ≤ ρ.re)
    (hfreq : ∀ c : ℝ, c < ((analyticOrderNatAt riemannZeta ρ +
        analyticOrderNatAt (LFunction chi4) ρ : ℕ) : ℝ) / ‖ρ‖ →
      ∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ ρ.re < f n)
    (hbound : ∀ᶠ n : ℕ in atTop, f n ≤ C * (n : ℝ) ^ β + K) :
    ρ.re = β ∧ ((analyticOrderNatAt riemannZeta ρ +
      analyticOrderNatAt (LFunction chi4) ρ : ℕ) : ℝ) ≤ C * ‖ρ‖ := by
  have hρpos : 0 < ρ.re := by linarith
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.mpr fun h => by rw [h] at hρpos; simp at hρpos
  have hρ1 : ρ ≠ 1 := by
    intro h
    rw [h] at hρ0
    rcases hρ0 with h0 | h0
    · exact riemannZeta_ne_zero_of_one_le_re (by simp) h0
    · exact LFunction_ne_zero_of_one_le_re chi4 (.inl chi4_ne_one) (by simp) h0
  have hm : (1 : ℝ) ≤ ((analyticOrderNatAt riemannZeta ρ +
      analyticOrderNatAt (LFunction chi4) ρ : ℕ) : ℝ) := by
    exact_mod_cast one_le_order_split_chi4 hρ0 hρ1
  have h := re_eq_and_le_of_frequently (f := f) (C := C) (K := K) hβ hρ
    (div_pos (by linarith) hρn)
    (fun c _ hc => hfreq c hc) hbound
  exact ⟨h.1, (div_le_iff₀ hρn).mp h.2⟩

/-- **Closed-line bridge with multiplicity for the split-prime sum, upper side.** If
`Σ_{k ≤ n} Λ(k)(1 + χ₋₄(k)) ≤ n + C n^β + K` for all large `n` (`0 < β`), then every zero `ρ` of
`ζ` or `L(·, χ₋₄)` with `Re ρ ≥ β` has `Re ρ = β` and `m_ζ(ρ) + m_L(ρ) ≤ C ‖ρ‖`. -/
theorem re_eq_and_order_le_of_split_chi4_le {β C K : ℝ} (hβ : 0 < β)
    (hψ : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re ≤ n + C * (n : ℝ) ^ β + K)
    {ρ : ℂ} (hρ0 : riemannZeta ρ = 0 ∨ LFunction chi4 ρ = 0) (hρ : β ≤ ρ.re) :
    ρ.re = β ∧ ((analyticOrderNatAt riemannZeta ρ +
      analyticOrderNatAt (LFunction chi4) ρ : ℕ) : ℝ) ≤ C * ‖ρ‖ :=
  re_eq_and_order_le_split_chi4_aux
    (f := fun n => (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re - n) hβ hρ0 hρ
    (fun c hc => (frequently_split_chi4_rpow_of_zero_order hρ0 (by linarith) hc).1.mono
      fun n hn => by linarith)
    (hψ.mono fun n hn => by linarith)

/-- The lower-side version of `re_eq_and_order_le_of_split_chi4_le`. -/
theorem re_eq_and_order_le_of_split_chi4_ge {β C K : ℝ} (hβ : 0 < β)
    (hψ : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) - C * (n : ℝ) ^ β - K ≤ (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re)
    {ρ : ℂ} (hρ0 : riemannZeta ρ = 0 ∨ LFunction chi4 ρ = 0) (hρ : β ≤ ρ.re) :
    ρ.re = β ∧ ((analyticOrderNatAt riemannZeta ρ +
      analyticOrderNatAt (LFunction chi4) ρ : ℕ) : ℝ) ≤ C * ‖ρ‖ :=
  re_eq_and_order_le_split_chi4_aux
    (f := fun n => n - (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re) hβ hρ0 hρ
    (fun c hc => (frequently_split_chi4_rpow_of_zero_order hρ0 (by linarith) hc).2.mono
      fun n hn => by linarith)
    (hψ.mono fun n hn => by linarith)

/-- **No common zero of `ζ` and `L(·, χ₋₄)` under the split-prime bound.** If
`Σ_{k ≤ n} Λ(k)(1 + χ₋₄(k)) ≤ n + C n^β + K` for all large `n` (`0 < β`), then `ζ` and
`L(·, χ₋₄)` have no common zero `ρ` with `Re ρ ≥ β` and `C ‖ρ‖ < 2`. -/
theorem not_common_zero_of_split_chi4_le {β C K : ℝ} (hβ : 0 < β)
    (hψ : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re ≤ n + C * (n : ℝ) ^ β + K)
    {ρ : ℂ} (hρ : β ≤ ρ.re) (hCρ : C * ‖ρ‖ < 2) :
    ¬ (riemannZeta ρ = 0 ∧ LFunction chi4 ρ = 0) := by
  rintro ⟨hζ, hL⟩
  have hρpos : 0 < ρ.re := by linarith
  have hρ1 : ρ ≠ 1 := by
    intro h; rw [h] at hζ; exact riemannZeta_ne_zero_of_one_le_re (by simp) hζ
  have h1 := one_le_analyticOrderNatAt_riemannZeta hζ hρ1
  have h2 : 1 ≤ analyticOrderNatAt (LFunction chi4) ρ := by
    have hLa : AnalyticAt ℂ (LFunction chi4) ρ :=
      (differentiable_LFunction chi4_ne_one).analyticAt ρ
    have hnz : ¬ ∀ᶠ z in 𝓝 ρ, LFunction chi4 z = 0 :=
      not_eventually_zero_of_entire (differentiable_LFunction chi4_ne_one) (w := 2)
        (LFunction_ne_zero_of_one_le_re chi4 (.inl chi4_ne_one) (by norm_num)) ρ
    exact (tendsto_sub_mul_logDeriv_analyticOrderNatAt hLa hL hnz).1
  have h3 := (re_eq_and_order_le_of_split_chi4_le hβ hψ (.inl hζ) hρ).2
  have h4 : ((analyticOrderNatAt riemannZeta ρ +
      analyticOrderNatAt (LFunction chi4) ρ : ℕ) : ℝ) < 2 := h3.trans_lt hCρ
  have h5 : analyticOrderNatAt riemannZeta ρ + analyticOrderNatAt (LFunction chi4) ρ < 2 := by
    exact_mod_cast h4
  omega

end RiemannLab
