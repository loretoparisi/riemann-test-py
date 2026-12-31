import RiemannLab.OmegaPsiHalf

/-!
# Landau–Ingham oscillation at the real part of *every* zero, and the closed-line bridge

`OmegaPsiHalf.lean` closes the endpoint `β = 1/2`: a zero of `ζ` on the critical line forces
`ψ(n) − n = Ω±(√n)` with constant `1/|ρ|`. The boundary form of Landau's theorem
(`inv_norm_le_of_partialSum_defect`) only needs `E ≠ 0` on the real ray `[β, ∞)`, *not* a zero-free
half-plane, so the same argument works at the real part of an arbitrary zero. For `ζ` the real-ray
input is `ζ(σ) < 0` on `(0, 1)` (`ZetaRealNeg.lean`); for the Dedekind zeta of `ℚ(i)` it is in
addition `L(σ, χ₋₄) > 0` (`Chi4RealPos.lean`). This is the part of the Landau route that speaks
about the gap `β ∈ (1/2, 1)`.

Main results (all unconditional):

* `frequently_psi_rpow_of_zero`: if `ζ(ρ) = 0`, `Re ρ > 0` and `C < 1/‖ρ‖`, then
  `ψ(n) > n + C n^{Re ρ}` and `ψ(n) < n − C n^{Re ρ}` each hold for infinitely many `n`.
  In particular an off-line zero `ρ` with `Re ρ = β' ∈ (1/2, 1)` would force two-sided
  oscillation of size `n^{β'}/|ρ|`.
* `not_isLittleO_psi_sub_rpow_of_zero`: `ψ(n) − n ≠ o(n^{Re ρ})` for every nontrivial zero `ρ`.
* `zeroFree_or_omega_pm`: for every `β`, either `ζ(s) ≠ 0` on `Re s > β`, or there is `β' > β`
  with `ψ(n) − n = Ω±(n^{β'})` (explicit constant).
* `re_eq_and_inv_norm_le_of_psi_le` / `…_of_psi_ge` (**closed-line bridge**): if
  `ψ(n) ≤ n + C n^β + K` (resp. `ψ(n) ≥ n − C n^β − K`) for all large `n`, with `0 < β`, then every
  zero `ρ` of `ζ` with `Re ρ ≥ β` lies on the line `Re ρ = β` *and* has `‖ρ‖ ≥ 1/C`. This
  strengthens candidate A (`riemannZeta_ne_zero_of_psi_le`, open half-plane `Re s > β`, no `K`,
  bound for every `n`) to the closed half-plane minus the disc `‖s‖ < 1/C`.
* The same four statements for the split-prime sum `Σ_{k ≤ n} Λ(k)(1 + χ₋₄(k))` and the zeros of
  `ζ(s) L(s, χ₋₄)` (`frequently_split_chi4_rpow_of_zero`, `re_eq_and_inv_norm_le_of_split_chi4_le`).

**Honesty label.** Classical in substance (Landau 1905; Ingham, *The distribution of prime
numbers*, Thm. 33 and Ch. V), newly formalised, with the explicit constant `1/|ρ|`. These theorems
are conditional on the *existence* of a zero (Ω side) or on the one-sided bound (bridge side);
the one-sided bound is open for every `β < 1`. They do not prove a zero-free half-plane, `PickHypF`,
`ZeroFreeRe`, RH or GRH.
-/

open Complex Set Filter Topology DirichletCharacter ArithmeticFunction
open scoped ComplexOrder

noncomputable section

namespace RiemannLab

open MellinKernels
open RiemannLab.EM (chi4 chi4_ne_one)

/-- **`Ω±(n^β)` from a zero on the line `Re s = β`** (general form, any `β ∈ (0, 1)`). Let `a ≥ 0`
with `S(n) ≤ K₁ n`, `E` entire with `LSeries a = 1/(s-1) - E'/E` on `Re s > 1`, nonzero on the
real ray `[β, ∞)`, and `E(ρ) = 0` with `Re ρ = β`. Then for every `C < 1/‖ρ‖`, `S(n) > n + C n^β`
and `S(n) < n − C n^β` each hold for infinitely many `n`. -/
theorem frequently_partialSum_rpow_of_zero {a : ℕ → ℂ} (ha : 0 ≤ a) {K₁ : ℝ}
    (hSK : ∀ n : ℕ, (S a n).re ≤ K₁ * n) {E : ℂ → ℂ} (hE : Differentiable ℂ E)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hreal : ∀ x : ℝ, β ≤ x → E x ≠ 0)
    (hlog : ∀ s : ℂ, 1 < s.re → E s * LSeries a s = E s / (s - 1) - deriv E s)
    {ρ : ℂ} (hρ : ρ.re = β) (hρ0 : E ρ = 0) {C : ℝ} (hC : C < 1 / ‖ρ‖) :
    (∃ᶠ n : ℕ in atTop, (n : ℝ) + C * (n : ℝ) ^ β < (S a n).re) ∧
      ∃ᶠ n : ℕ in atTop, (S a n).re < (n : ℝ) - C * (n : ℝ) ^ β := by
  constructor
  · by_contra h
    rw [not_frequently] at h
    obtain ⟨K, hK, hKb⟩ := exists_bound_of_eventually_nonpos
      (f := fun n => (S a n).re - n - C * (n : ℝ) ^ β)
      (h.mono fun n hn => by push Not at hn; linarith)
    have := inv_norm_le_of_partialSum_defect ha (C := C) (ε := 1) (.inl rfl) hβ0 hβ1 hK hSK
      (fun n _ => by have := hKb n; linarith) hE hreal hlog hρ hρ0
    linarith
  · by_contra h
    rw [not_frequently] at h
    obtain ⟨K, hK, hKb⟩ := exists_bound_of_eventually_nonpos
      (f := fun n => (n : ℝ) - C * (n : ℝ) ^ β - (S a n).re)
      (h.mono fun n hn => by push Not at hn; linarith)
    have := inv_norm_le_of_partialSum_defect ha (C := C) (ε := -1) (.inr rfl) hβ0 hβ1 hK hSK
      (fun n _ => by have := hKb n; linarith) hE hreal hlog hρ hρ0
    linarith

/-- A nontrivial zero of `ζ` with positive real part has real part `< 1`. -/
lemma re_lt_one_of_riemannZeta_eq_zero {ρ : ℂ} (hρ0 : riemannZeta ρ = 0) : ρ.re < 1 := by
  by_contra h
  exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hρ0

/-- **Landau–Ingham: `ψ(n) − n = Ω±(n^{Re ρ})` for every zero `ρ` of `ζ` with `Re ρ > 0`**
(unconditional), with every constant `C < 1/‖ρ‖`. -/
theorem frequently_psi_rpow_of_zero {ρ : ℂ} (hρ0 : riemannZeta ρ = 0) (hρpos : 0 < ρ.re)
    {C : ℝ} (hC : C < 1 / ‖ρ‖) :
    (∃ᶠ n : ℕ in atTop, (n : ℝ) + C * (n : ℝ) ^ ρ.re < ∑ k ∈ Finset.Icc 1 n, Λ k) ∧
      ∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, Λ k < (n : ℝ) - C * (n : ℝ) ^ ρ.re := by
  obtain ⟨Z, hZd, hZ1, hZ⟩ := exists_zetaMulSub
  have ha : 0 ≤ (fun n => (Λ n : ℂ)) := fun n => Complex.zero_le_real.mpr vonMangoldt_nonneg
  have hρ1' := re_lt_one_of_riemannZeta_eq_zero hρ0
  have hρ1 : ρ ≠ 1 := by intro h; rw [h] at hρ1'; norm_num at hρ1'
  have h := frequently_partialSum_rpow_of_zero ha (K₁ := Real.log 4 + 4)
    (fun n => by rw [S_re_ofReal]; exact sum_Icc_vonMangoldt_le n) hZd hρpos hρ1'
    (fun x hx => zetaMulSub_real_ne_zero hZ1 hZ (by linarith)) (zetaMulSub_hlog hZ) rfl
    (by rw [hZ ρ hρ1, hρ0, mul_zero]) hC
  simp only [S_re_ofReal] at h
  exact h

/-- **`ψ(n) − n ≠ o(n^{Re ρ})`** for every zero `ρ` of `ζ` with `Re ρ > 0` (unconditional). -/
theorem not_isLittleO_psi_sub_rpow_of_zero {ρ : ℂ} (hρ0 : riemannZeta ρ = 0) (hρpos : 0 < ρ.re) :
    ¬ (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, Λ k - (n : ℝ)) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ ρ.re := by
  intro hO
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.mpr fun h => by rw [h] at hρpos; simp at hρpos
  have hc0 : (0 : ℝ) < 1 / (2 * ‖ρ‖) := by positivity
  have hc1 : 1 / (2 * ‖ρ‖) < 1 / ‖ρ‖ := one_div_lt_one_div_of_lt hρn (by linarith)
  have hc := hO.bound hc0
  obtain ⟨n, hgt, hle⟩ := ((frequently_psi_rpow_of_zero hρ0 hρpos hc1).1.and_eventually hc).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hle
  linarith [le_abs_self (∑ k ∈ Finset.Icc 1 n, Λ k - (n : ℝ))]

/-- **Dichotomy on the gap.** For every real `β`, either `ζ` has no zero with `Re s > β`, or some
`β' > β` (the real part of a zero `ρ`) has `ψ(n) − n = Ω±(n^{β'})` with constant `1/(2‖ρ‖)`. -/
theorem zeroFree_or_omega_pm (β : ℝ) (hβ : 0 ≤ β) :
    (∀ s : ℂ, β < s.re → riemannZeta s ≠ 0) ∨
      ∃ β' : ℝ, β < β' ∧ β' < 1 ∧ ∃ c : ℝ, 0 < c ∧
        (∃ᶠ n : ℕ in atTop, (n : ℝ) + c * (n : ℝ) ^ β' < ∑ k ∈ Finset.Icc 1 n, Λ k) ∧
        ∃ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, Λ k < (n : ℝ) - c * (n : ℝ) ^ β' := by
  by_cases h : ∀ s : ℂ, β < s.re → riemannZeta s ≠ 0
  · exact .inl h
  push Not at h
  obtain ⟨ρ, hρ, hρ0⟩ := h
  have hρpos : 0 < ρ.re := by linarith
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.mpr fun h => by rw [h] at hρpos; simp at hρpos
  refine .inr ⟨ρ.re, hρ, re_lt_one_of_riemannZeta_eq_zero hρ0, 1 / (2 * ‖ρ‖), by positivity, ?_⟩
  exact frequently_psi_rpow_of_zero hρ0 hρpos (one_div_lt_one_div_of_lt hρn (by linarith))

/-- Eventual domination: if `0 < β ≤ r`, `0 < C'` and either `C < C'` or `β < r`, then
`C n^β + K < C' n^r` for all large `n`. -/
lemma eventually_rpow_dominate {β r C C' K : ℝ} (hβ : 0 < β) (hr : β ≤ r) (hC' : 0 < C')
    (h : C < C' ∨ β < r) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ β + K < C' * (n : ℝ) ^ r := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hβt : Tendsto (fun n : ℕ => (n : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ).comp hnat
  have hge1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ n := hnat.eventually_ge_atTop 1
  rcases h with hC | hlt
  · -- (C' - C) n^β → ∞ beats K, and n^β ≤ n^r
    have ht : Tendsto (fun n : ℕ => (C' - C) * (n : ℝ) ^ β) atTop atTop :=
      hβt.const_mul_atTop (by linarith)
    filter_upwards [ht.eventually_gt_atTop K, hge1] with n hn h1
    have hpow : (n : ℝ) ^ β ≤ (n : ℝ) ^ r := Real.rpow_le_rpow_of_exponent_le h1 hr
    nlinarith
  · -- n^β (C' n^{r-β} - |C|) → ∞
    have hγ : 0 < r - β := by linarith
    have hγt : Tendsto (fun n : ℕ => (n : ℝ) ^ (r - β)) atTop atTop :=
      (tendsto_rpow_atTop hγ).comp hnat
    have h2 : Tendsto (fun n : ℕ => C' * (n : ℝ) ^ (r - β) - |C|) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (hγt.const_mul_atTop hC')
    have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ β * (C' * (n : ℝ) ^ (r - β) - |C|)) atTop atTop :=
      hβt.atTop_mul_atTop₀ h2
    filter_upwards [h3.eventually_gt_atTop |K|, hge1] with n hn h1
    have hn0 : (0 : ℝ) < n := by linarith
    have hsplit : (n : ℝ) ^ r = (n : ℝ) ^ β * (n : ℝ) ^ (r - β) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    have hpb : 0 ≤ (n : ℝ) ^ β := Real.rpow_nonneg hn0.le _
    have hCabs : C * (n : ℝ) ^ β ≤ |C| * (n : ℝ) ^ β :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hpb
    rw [hsplit]
    nlinarith [le_abs_self K]

/-- Core of the closed-line bridge: from the two `Ω±` statements at a zero `ρ` with `Re ρ ≥ β`,
an eventual one-sided bound `± (S(n) − n) ≤ C n^β + K` forces `Re ρ = β` and `1/‖ρ‖ ≤ C`. -/
lemma re_eq_and_inv_norm_le_of_frequently {f : ℕ → ℝ} {β C K : ℝ} (hβ : 0 < β) {ρ : ℂ}
    (hρ : β ≤ ρ.re)
    (hfreq : ∀ c : ℝ, 0 < c → c < 1 / ‖ρ‖ → ∃ᶠ n : ℕ in atTop, c * (n : ℝ) ^ ρ.re < f n)
    (hbound : ∀ᶠ n : ℕ in atTop, f n ≤ C * (n : ℝ) ^ β + K) (hρn : 0 < ‖ρ‖) :
    ρ.re = β ∧ 1 / ‖ρ‖ ≤ C := by
  have hhalf : 1 / (2 * ‖ρ‖) < 1 / ‖ρ‖ := one_div_lt_one_div_of_lt hρn (by linarith)
  have key : ∀ c : ℝ, 0 < c → c < 1 / ‖ρ‖ → (C < c ∨ β < ρ.re) → False := by
    intro c hc0 hc1 hcase
    obtain ⟨n, h1, h2, h3⟩ := ((hfreq c hc0 hc1).and_eventually
      ((eventually_rpow_dominate (K := K) hβ hρ hc0 hcase).and hbound)).exists
    linarith
  rcases lt_or_eq_of_le hρ with hlt | heq
  · exact (key _ (by positivity) hhalf (.inr hlt)).elim
  · refine ⟨heq.symm, ?_⟩
    by_contra hC
    push Not at hC
    exact key (max (1 / (2 * ‖ρ‖)) ((C + 1 / ‖ρ‖) / 2)) (lt_max_of_lt_left (by positivity))
      (max_lt hhalf (by linarith)) (.inl (lt_max_of_lt_right (by linarith)))

/-- **Closed-line bridge for `ψ`, upper side.** If `ψ(n) ≤ n + C n^β + K` for all large `n`
(`0 < β`), then every zero `ρ` of `ζ` with `Re ρ ≥ β` has `Re ρ = β` and `1/‖ρ‖ ≤ C`. -/
theorem re_eq_and_inv_norm_le_of_psi_le {β C K : ℝ} (hβ : 0 < β)
    (hψ : ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, Λ k ≤ n + C * (n : ℝ) ^ β + K)
    {ρ : ℂ} (hρ0 : riemannZeta ρ = 0) (hρ : β ≤ ρ.re) : ρ.re = β ∧ 1 / ‖ρ‖ ≤ C := by
  have hρpos : 0 < ρ.re := by linarith
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.mpr fun h => by rw [h] at hρpos; simp at hρpos
  exact re_eq_and_inv_norm_le_of_frequently (f := fun n => ∑ k ∈ Finset.Icc 1 n, Λ k - n) hβ hρ
    (fun c _ hc => (frequently_psi_rpow_of_zero hρ0 hρpos hc).1.mono fun n hn => by linarith)
    (hψ.mono fun n hn => by linarith) hρn

/-- **Closed-line bridge for `ψ`, lower side.** If `ψ(n) ≥ n − C n^β − K` for all large `n`
(`0 < β`), then every zero `ρ` of `ζ` with `Re ρ ≥ β` has `Re ρ = β` and `1/‖ρ‖ ≤ C`. -/
theorem re_eq_and_inv_norm_le_of_psi_ge {β C K : ℝ} (hβ : 0 < β)
    (hψ : ∀ᶠ n : ℕ in atTop, (n : ℝ) - C * (n : ℝ) ^ β - K ≤ ∑ k ∈ Finset.Icc 1 n, Λ k)
    {ρ : ℂ} (hρ0 : riemannZeta ρ = 0) (hρ : β ≤ ρ.re) : ρ.re = β ∧ 1 / ‖ρ‖ ≤ C := by
  have hρpos : 0 < ρ.re := by linarith
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.mpr fun h => by rw [h] at hρpos; simp at hρpos
  exact re_eq_and_inv_norm_le_of_frequently (f := fun n => n - ∑ k ∈ Finset.Icc 1 n, Λ k) hβ hρ
    (fun c _ hc => (frequently_psi_rpow_of_zero hρ0 hρpos hc).2.mono fun n hn => by linarith)
    (hψ.mono fun n hn => by linarith) hρn

/-- Candidate A on the closed half-plane: under `ψ(n) ≤ n + C n^β + K` for all large `n`, `ζ` has
no zero `s` with `Re s ≥ β` and `‖s‖ < 1/C` (no zero at all with `Re s ≥ β` if `C ≤ 0`). -/
theorem riemannZeta_ne_zero_closed_of_psi_le {β C K : ℝ} (hβ : 0 < β)
    (hψ : ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.Icc 1 n, Λ k ≤ n + C * (n : ℝ) ^ β + K)
    {s : ℂ} (hs : β ≤ s.re) (hsC : C * ‖s‖ < 1) : riemannZeta s ≠ 0 := by
  intro h0
  have hspos : 0 < s.re := by linarith
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr fun h => by rw [h] at hspos; simp at hspos
  have h := (re_eq_and_inv_norm_le_of_psi_le hβ hψ h0 hs).2
  rw [div_le_iff₀ hsn] at h
  linarith

/-! ### The split-prime sum of `ℚ(i)` -/

/-- The entire function `E(s) = (s − 1) ζ(s) L(s, χ₋₄)` and its log-derivative identity for the
split-prime weights `Λ(n)(1 + χ₋₄(n))`. -/
lemma exists_split_chi4_setup :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ x : ℝ, 0 < x → E x ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → E s * LSeries (fun n => (Λ n : ℂ) * (1 + chi4 n)) s =
        E s / (s - 1) - deriv E s) ∧
      (∀ s : ℂ, s ≠ 1 → E s = (s - 1) * riemannZeta s * LFunction chi4 s) := by
  obtain ⟨Z, hZd, hZ1, hZ⟩ := exists_zetaMulSub
  set a : ℕ → ℂ := fun n => (Λ n : ℂ) * (1 + chi4 n) with ha_def
  have hLd : Differentiable ℂ (LFunction chi4) := differentiable_LFunction chi4_ne_one
  set E : ℂ → ℂ := fun s => Z s * LFunction chi4 s with hE_def
  have hEd : Differentiable ℂ E := hZd.mul hLd
  refine ⟨E, hEd, fun x hx => mul_ne_zero (zetaMulSub_real_ne_zero hZ1 hZ hx)
    (LFunction_chi4_real_ne_zero hx), ?_, fun s hs => by simp only [hE_def]; rw [hZ s hs]⟩
  intro s hs
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hL : LFunction chi4 s ≠ 0 := LFunction_ne_zero_of_one_le_re chi4 (.inl chi4_ne_one) hs.le
  have hev : (LSeries fun n : ℕ => chi4 n) =ᶠ[𝓝 s] LFunction chi4 := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show s ∈ {t : ℂ | 1 < t.re} from hs)] with t ht
    exact (LFunction_eq_LSeries chi4 ht).symm
  have hsplit : LSeries a s = LSeries (fun n => (Λ n : ℂ)) s +
      LSeries ((fun n : ℕ => chi4 n) * fun n : ℕ => (Λ n : ℂ)) s := by
    rw [← LSeries_add (LSeriesSummable_vonMangoldt hs)
      (chi4.LSeriesSummable_twist_vonMangoldt hs)]
    congr 1; ext n; simp [ha_def]; ring
  have hdE : deriv E s = deriv Z s * LFunction chi4 s + Z s * deriv (LFunction chi4) s := by
    have h : HasDerivAt (fun t => Z t * LFunction chi4 t)
        (deriv Z s * LFunction chi4 s + Z s * deriv (LFunction chi4) s) s :=
      (hZd s).hasDerivAt.mul (hLd s).hasDerivAt
    rw [hE_def, h.deriv]
  rw [hsplit, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    chi4.LSeries_twist_vonMangoldt_eq hs, hev.deriv_eq, hev.eq_of_nhds, hdE]
  simp only [hE_def]
  rw [zetaMulSub_deriv hZ hs1, hZ s hs1]
  field_simp
  ring

/-- `S(n) ≤ 2 (log 4 + 4) n` for the split-prime weights. -/
lemma split_chi4_partialSum_le (n : ℕ) :
    (S (fun n => (Λ n : ℂ) * (1 + chi4 n)) n).re ≤ (2 * (Real.log 4 + 4)) * n := by
  have hre : ∀ k, ((Λ k : ℂ) * (1 + chi4 k)).re ≤ 2 * Λ k := by
    intro k
    have hχ : (1 + chi4 k).re ≤ 2 := by
      have h1 : (chi4 k).re ≤ 1 := (Complex.re_le_norm _).trans (chi4.norm_le_one k)
      simp only [add_re, one_re]; linarith
    have hΛ := (vonMangoldt_nonneg : 0 ≤ Λ k)
    simp only [Complex.re_ofReal_mul]
    nlinarith
  calc (S (fun n => (Λ n : ℂ) * (1 + chi4 n)) n).re
      = ∑ k ∈ Finset.Icc 1 n, ((Λ k : ℂ) * (1 + chi4 k)).re := by simp [S, Complex.re_sum]
    _ ≤ ∑ k ∈ Finset.Icc 1 n, 2 * Λ k := Finset.sum_le_sum fun k _ => hre k
    _ = 2 * ∑ k ∈ Finset.Icc 1 n, Λ k := by rw [Finset.mul_sum]
    _ ≤ 2 * ((Real.log 4 + 4) * n) := by linarith [sum_Icc_vonMangoldt_le n]
    _ = _ := by ring

/-- **`Ω±(n^{Re ρ})` for the split-prime sum of `ℚ(i)`** (unconditional): if `ρ` is a zero of `ζ`
or of `L(·, χ₋₄)` with `Re ρ > 0`, and `C < 1/‖ρ‖`, then
`Σ_{k ≤ n} Λ(k)(1 + χ₋₄(k)) > n + C n^{Re ρ}` and `< n − C n^{Re ρ}` each hold infinitely often. -/
theorem frequently_split_chi4_rpow_of_zero {ρ : ℂ}
    (hρ0 : riemannZeta ρ = 0 ∨ LFunction chi4 ρ = 0) (hρpos : 0 < ρ.re)
    {C : ℝ} (hC : C < 1 / ‖ρ‖) :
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
  exact frequently_partialSum_rpow_of_zero ha split_chi4_partialSum_le hEd hρpos hρ1'
    (fun x hx => hreal x (by linarith)) hlog rfl hEρ hC

/-- **Closed-line bridge for the split-prime sum (candidate A, closed form).** If
`Σ_{k ≤ n} Λ(k)(1 + χ₋₄(k)) ≤ n + C n^β + K` for all large `n` (`0 < β`), then every zero `ρ` of
`ζ` or of `L(·, χ₋₄)` with `Re ρ ≥ β` has `Re ρ = β` and `1/‖ρ‖ ≤ C`. -/
theorem re_eq_and_inv_norm_le_of_split_chi4_le {β C K : ℝ} (hβ : 0 < β)
    (hψ : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re ≤ n + C * (n : ℝ) ^ β + K)
    {ρ : ℂ} (hρ0 : riemannZeta ρ = 0 ∨ LFunction chi4 ρ = 0) (hρ : β ≤ ρ.re) :
    ρ.re = β ∧ 1 / ‖ρ‖ ≤ C := by
  have hρpos : 0 < ρ.re := by linarith
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.mpr fun h => by rw [h] at hρpos; simp at hρpos
  exact re_eq_and_inv_norm_le_of_frequently
    (f := fun n => (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re - n) hβ hρ
    (fun c _ hc => (frequently_split_chi4_rpow_of_zero hρ0 hρpos hc).1.mono fun n hn => by
      linarith)
    (hψ.mono fun n hn => by linarith) hρn

/-- The lower-side version of `re_eq_and_inv_norm_le_of_split_chi4_le`. -/
theorem re_eq_and_inv_norm_le_of_split_chi4_ge {β C K : ℝ} (hβ : 0 < β)
    (hψ : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) - C * (n : ℝ) ^ β - K ≤ (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re)
    {ρ : ℂ} (hρ0 : riemannZeta ρ = 0 ∨ LFunction chi4 ρ = 0) (hρ : β ≤ ρ.re) :
    ρ.re = β ∧ 1 / ‖ρ‖ ≤ C := by
  have hρpos : 0 < ρ.re := by linarith
  have hρn : 0 < ‖ρ‖ := norm_pos_iff.mpr fun h => by rw [h] at hρpos; simp at hρpos
  exact re_eq_and_inv_norm_le_of_frequently
    (f := fun n => n - (∑ k ∈ Finset.Icc 1 n, (Λ k : ℂ) * (1 + chi4 k)).re) hβ hρ
    (fun c _ hc => (frequently_split_chi4_rpow_of_zero hρ0 hρpos hc).2.mono fun n hn => by
      linarith)
    (hψ.mono fun n hn => by linarith) hρn

end RiemannLab
