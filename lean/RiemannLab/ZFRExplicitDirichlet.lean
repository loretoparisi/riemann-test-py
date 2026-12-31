import RiemannLab.ZetaZFRExplicit
import RiemannLab.LGrowth

/-!
# An effective de la Vallée Poussin region for every Dirichlet `L`-function, uniform in `N`

For every Dirichlet character `χ` mod `N` (trivial or not), every zero `ρ` of `L(s, χ)` with
`|Im ρ| ≥ 1/2` satisfies

`Re ρ ≤ 1 - 13 / (87 · D_N · log(|Im ρ| + 3))`,  `D_N = 400 · (log(11 N + 1) + 10)`

(`LFunction_zeroFree_explicit`). The constant is explicit and depends on the modulus only through
`log N`.

**Proof.** The 3-4-1 argument of `ZetaZFRExplicit.lean` (Landau's lemma with constant `48` at
the centres `1 + d + iγ`, `1 + d + 2iγ`, radius `1/4`, `d = 1 / (D_N log(|γ| + 3))`), with two
explicit inputs that hold for every modulus:

* `norm_LFunction_strip_le_explicit`: `‖L(s, ψ)‖ ≤ (11 N + 1)(|Im s| + 3)` on
  `1/4 ≤ Re s ≤ 4`, `|Im s| ≥ 1/4`, for every `ψ` mod `N`. For `ψ ≠ 1` this is
  `‖L(s, ψ)‖ ≤ N ‖s‖ / Re s` (`norm_LFunction_le`); for `ψ = 1` it is the Euler factor bound
  `2^{ω(N)} ≤ N` times `‖ζ(s)‖ ≤ 11 (|Im s| + 3)`.
* `Σ Λ(n) n^{-σ} ≤ 1/(σ - 1) + 1` (`vonMangoldt_sum_le_explicit`), for the term `-L'/L(σ, 1)`.

**`χ₋₄`.** `D_4 ≤ 5600`, so every zero with `|Im ρ| ≥ 1/2` has
`Re ρ ≤ 1 - 1 / (40000 · log(|Im ρ| + 3))` (`LFunction_chi4_zeroFree_explicit`). Together with the
certified zero-free box `Re s > 1/2`, `|Im s| ≤ 91` (`LFunction_chi4_ne_zero_box_91`), this gives
the full region `L(s, χ₋₄) ≠ 0` whenever `Re s > 1 - 1 / (40000 · log(|Im s| + 3))`, at every
height (`LFunction_chi4_ne_zero_of_explicit_region`).

**Honesty label.** The de la Vallée Poussin region is classical (1899; for `L(s, χ)` Landau,
Gronwall, Titchmarsh). The explicit, modulus-uniform constant is new in formalisation in this
repo (the earlier `exists_zeroFree_LFunction` is ineffective; the earlier explicit region
`riemannZeta_zeroFree_explicit` is for `ζ` only). The constant is far from the best known
(McCurley, Kadiri: `≈ 1/9.6`). This is **not** progress toward `PickHypF`, `ZeroFreeRe` or GRH:
no half-plane `Re s > θ` with `θ < 1` is zero-free from this region.
-/

open Complex Set Filter Topology DirichletCharacter

noncomputable section

namespace RiemannLab

variable {N : ℕ} [NeZero N]

/-- The explicit width parameter `D_N = 400 (log(11 N + 1) + 10)`. -/
def dvpD (N : ℕ) : ℝ := 400 * (Real.log (11 * N + 1) + 10)

omit [NeZero N] in
/-- `2^{ω(N)} ≤ N` for `N ≥ 1`. -/
theorem two_pow_card_primeFactors_le (hN : N ≠ 0) : 2 ^ N.primeFactors.card ≤ N := by
  calc 2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := (Finset.prod_const 2).symm
    _ ≤ ∏ p ∈ N.primeFactors, p :=
        Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd N)

/-- **Explicit strip bound, every character mod `N`.**
`‖L(s, ψ)‖ ≤ (11 N + 1)(|Im s| + 3)` for `1/4 ≤ Re s ≤ 4`, `|Im s| ≥ 1/4`. -/
theorem norm_LFunction_strip_le_explicit (ψ : DirichletCharacter ℂ N) :
    ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 4 → 1 / 4 ≤ |s.im| →
      ‖LFunction ψ s‖ ≤ (11 * N + 1) * (|s.im| + 3) := by
  intro s h1 h4 ht
  have hre : 0 < s.re := by linarith
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hns : ‖s‖ ≤ 4 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    have : |s.re| ≤ 4 := by rw [abs_of_pos hre]; exact h4
    linarith
  by_cases hψ : ψ = 1
  · subst hψ
    have hs1 : s ≠ 1 := fun h => by rw [h, one_im, abs_zero] at ht; linarith
    have hz : ‖riemannZeta s‖ ≤ 11 * (|s.im| + 3) :=
      norm_riemannZeta_strip_le_explicit s h1 h4 ht
    have hω : (2 : ℝ) ^ N.primeFactors.card ≤ N := by
      exact_mod_cast two_pow_card_primeFactors_le (NeZero.ne N)
    show ‖LFunctionTrivChar N s‖ ≤ _
    rw [LFunctionTrivChar_eq_mul_riemannZeta hs1, norm_mul]
    calc ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ * ‖riemannZeta s‖
        ≤ (N : ℝ) * (11 * (|s.im| + 3)) :=
          mul_le_mul ((norm_eulerFactor_prod_le hre).trans hω) hz (norm_nonneg _) hN
      _ ≤ (11 * N + 1) * (|s.im| + 3) := by nlinarith [abs_nonneg s.im]
  · refine (norm_LFunction_le ψ hψ hre).trans ?_
    rw [div_le_iff₀ hre]
    have hs4 : (N : ℝ) * ‖s‖ ≤ N * (4 + |s.im|) := mul_le_mul_of_nonneg_left hns hN
    nlinarith [abs_nonneg s.im, mul_nonneg hN (abs_nonneg s.im)]

omit [NeZero N] in
/-- `log(1 + D_N) ≤ 10 + log(11 N + 1) / 10`. -/
private lemma zfrxd_log_one_add_D_le :
    Real.log (1 + dvpD N) ≤ 10 + Real.log (11 * N + 1) / 10 := by
  set L := Real.log (11 * N + 1) with hL
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have he1 := Real.exp_one_gt_d9
  have h401 : Real.log 401 ≤ 7 := by
    have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.log_le_iff_le_exp (by norm_num), h7]
    have : (2.7182818283 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) he1.le 7
    norm_num at this ⊢; linarith
  have h10 : Real.log 10 ≤ 3 := by
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [Real.log_le_iff_le_exp (by norm_num), h3]
    have : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he1.le 3
    norm_num at this ⊢; linarith
  have hLy : Real.log ((L + 10) / 10) ≤ (L + 10) / 10 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hLy
  have hD : 1 + dvpD N ≤ 401 * (L + 10) := by
    unfold dvpD; rw [← hL]; nlinarith
  calc Real.log (1 + dvpD N) ≤ Real.log (401 * (L + 10)) :=
        Real.log_le_log (by unfold dvpD; rw [← hL]; positivity) hD
    _ = Real.log 401 + Real.log (L + 10) := Real.log_mul (by norm_num) (by positivity)
    _ ≤ 10 + L / 10 := by linarith

/-- **Effective de la Vallée Poussin region, uniform in the modulus.** For every Dirichlet
character `χ` mod `N`, every zero `ρ` of `L(s, χ)` with `|Im ρ| ≥ 1/2` has
`Re ρ ≤ 1 - 13 / (87 D_N) / log(|Im ρ| + 3)`, `D_N = 400 (log(11 N + 1) + 10)`. -/
theorem LFunction_zeroFree_explicit (χ : DirichletCharacter ℂ N) :
    ∀ ρ : ℂ, LFunction χ ρ = 0 → 1 / 2 ≤ |ρ.im| →
      ρ.re ≤ 1 - 13 / (87 * dvpD N) / Real.log (|ρ.im| + 3) := by
  set D := dvpD N with hDv
  set Cm : ℝ := 11 * N + 1 with hCm
  have hN0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hLm0 : 0 ≤ Real.log Cm := Real.log_nonneg (by linarith)
  have hD1 : 1 ≤ D := by rw [hDv]; unfold dvpD; rw [← hCm]; linarith
  have hlD := zfrxd_log_one_add_D_le (N := N)
  rw [← hDv, ← hCm] at hlD
  intro ρ hρ hγ
  obtain ⟨g, hg⟩ : ∃ g, g = |ρ.im| := ⟨_, rfl⟩
  rw [← hg] at hγ ⊢
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Real.log (g + 3) := ⟨_, rfl⟩
  rw [← hℓ]
  have hg0 : 0 ≤ g := hg ▸ abs_nonneg _
  have hexpℓ : Real.exp ℓ = g + 3 := by rw [hℓ, Real.exp_log (by linarith)]
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨d, hd⟩ : ∃ d, d = 1 / (D * ℓ) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; positivity
  have hD4000 : 4000 ≤ D := by rw [hDv]; unfold dvpD; rw [← hCm]; linarith
  have hd9 : d ≤ 1 / 9 := by
    rw [hd, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]
    nlinarith
  have hd10 : d ≤ 1 / 10 := by
    rw [hd, div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]
    nlinarith
  have hcd : 13 / (87 * D) / ℓ = 13 * d / 87 := by rw [hd]; field_simp
  rw [hcd]
  by_contra hcon
  push Not at hcon
  have hβ1 : ρ.re < 1 := by
    by_contra h
    refine LFunction_ne_zero_of_one_le_re χ (Or.inr ?_) (not_lt.mp h) hρ
    rintro rfl
    simp only [one_im, abs_zero] at hg
    linarith
  have hDℓ1 : 1 ≤ 1 + D * ℓ := by nlinarith
  have hM : 0 ≤ Real.log Cm + Real.log 2 + ℓ + Real.log (1 + D * ℓ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have := Real.log_nonneg hDℓ1
    linarith
  have hC1 : (1:ℝ) ≤ Cm := by rw [hCm]; linarith
  -- the two centres
  have hz1re : ((((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I).re = 1 + d := by simp
  have hz1im : ((((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I).im = ρ.im := by simp
  have hz2re : ((((1 + d : ℝ)) : ℂ) + 2 * (ρ.im : ℂ) * I).re = 1 + d := by simp
  have hz2im : ((((1 + d : ℝ)) : ℂ) + 2 * (ρ.im : ℂ) * I).im = 2 * ρ.im := by simp
  have hab2 : |2 * ρ.im| = 2 * g := by rw [abs_mul, abs_two, hg]
  have hb1 := zzfrx_ball_bound χ hC1 le_rfl (norm_LFunction_strip_le_explicit χ) hD1 hℓ1 hexpℓ
    hg0 hd hd9 hz1re (by rw [hz1im, ← hg]; exact hγ) (by rw [hz1im, ← hg]; linarith)
  have hb2 := zzfrx_ball_bound (χ ^ 2) hC1 le_rfl (norm_LFunction_strip_le_explicit (χ ^ 2)) hD1
    hℓ1 hexpℓ hg0 hd hd9 hz2re (by rw [hz2im, hab2]; linarith) (by rw [hz2im, hab2])
  obtain ⟨-, hA⟩ := zzfrx_landau χ _ _ hM (by rw [hz1re]; linarith)
    (by rw [hz1im, ← hg]; exact hγ) hb1
  obtain ⟨hB, -⟩ := zzfrx_landau (χ ^ 2) _ _ hM (by rw [hz2re]; linarith)
    (by rw [hz2im, hab2]; linarith) hb2
  -- the zero ρ
  have hzr : (((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I - ρ = ((1 + d - ρ.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have hdist : ‖ρ - ((((1 + d : ℝ)) : ℂ) + (ρ.im : ℂ) * I)‖ ≤ 1 / 8 := by
    rw [← norm_neg, neg_sub, hzr, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    linarith
  have hA' := hA ρ hρ hdist
  rw [hzr, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re] at hA'
  -- the trivial character at σ = 1 + d
  have hZ : -(deriv (LFunction (1 : DirichletCharacter ℂ N)) ((1 + d : ℝ) : ℂ) /
      LFunction (1 : DirichletCharacter ℂ N) ((1 + d : ℝ) : ℂ)).re ≤ 1 / d + 1 := by
    have h1 := norm_logDeriv_LFunction_le (1 : DirichletCharacter ℂ N)
      (s := ((1 + d : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith)
    rw [Complex.ofReal_re] at h1
    have h2 := vonMangoldt_sum_le_explicit (1 + d) (by linarith) (by linarith)
    rw [add_sub_cancel_left] at h2
    have h3 := neg_abs_le (deriv (LFunction (1 : DirichletCharacter ℂ N)) ((1 + d : ℝ) : ℂ) /
      LFunction (1 : DirichletCharacter ℂ N) ((1 + d : ℝ) : ℂ)).re
    have h4 := Complex.abs_re_le_norm (deriv (LFunction (1 : DirichletCharacter ℂ N))
      ((1 + d : ℝ) : ℂ) / LFunction (1 : DirichletCharacter ℂ N) ((1 + d : ℝ) : ℂ))
    linarith
  have h341 := logDeriv_341 χ (σ := 1 + d) (by linarith) ρ.im
  have hre3 : ∀ a b c : ℂ, (3 * a + 4 * b + c).re = 3 * a.re + 4 * b.re + c.re := by
    intro a b c; simp
  rw [hre3] at h341
  -- arithmetic
  obtain ⟨e, he⟩ : ∃ e, e = 1 + d - ρ.re := ⟨_, rfl⟩
  rw [← he] at hA'
  have he0 : 0 < e := by linarith
  have hinvd : 1 / d = D * ℓ := by rw [hd, one_div_one_div]
  have hW : 3 * 1 + 5 * (128 / 7) * (Real.log Cm + Real.log 2 + ℓ + Real.log (1 + D * ℓ) + 1) ≤
      D * ℓ * (12 / 25) := by
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hlℓ : Real.log ℓ ≤ ℓ - 1 := Real.log_le_sub_one_of_pos hℓ0
    have hsplit : Real.log (1 + D * ℓ) ≤ Real.log (1 + D) + Real.log ℓ := by
      rw [← Real.log_mul (by linarith) hℓ0.ne']
      exact Real.log_le_log (by linarith) (by nlinarith)
    have hDℓ : D * ℓ * (12 / 25) = 192 * (Real.log Cm + 10) * ℓ := by
      rw [hDv]; unfold dvpD; rw [← hCm]; ring
    rw [hDℓ]
    have hLℓ : Real.log Cm ≤ Real.log Cm * ℓ := le_mul_of_one_le_right hLm0 hℓ1
    nlinarith
  have hfin : 4 / e ≤ 87 / 25 * (1 / d) := by
    rw [hinvd] at hZ ⊢
    have : 4 / e = 4 * (1 / e) := by ring
    linarith
  have hed : 100 * d ≤ 87 * e := by
    rw [div_le_iff₀ he0] at hfin
    have : 87 / 25 * (1 / d) * e = 87 * e / (25 * d) := by field_simp
    rw [this, le_div_iff₀ (by positivity)] at hfin
    linarith
  linarith

end RiemannLab
