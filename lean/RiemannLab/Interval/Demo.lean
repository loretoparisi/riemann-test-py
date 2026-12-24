import RiemannLab.Interval.Cpow

/-!
# Demo theorems for the certified interval arithmetic (Step 4, Track 2)

Certified enclosures obtained by running the computable interval code of `Basic`, `Exp`, `Cpow`
inside the kernel (`decide +kernel`, no `native_decide`) and applying the soundness lemmas:

* `log_two_mem`, `log_three_mem`: `log 2`, `log 3` in rational intervals of width `≤ 10^{-30}`
  (via `log_mem_of_logCheck`, parameters `p = 130`, `m = 13`, `k = 8`);
* `exp_one_demo`: `e = exp 1` in a rational interval of width `≤ 10^{-30}` (via `mem_expQI`,
  same parameters);
* `cpow_two_demo`: `2^{-(1/2 + 14 i)}` within `10^{-25}` of an explicit `a + b i` (via
  `mem_cpowNegBox` with the `log 2` interval above, `p = 130`, `m = 13`, `k = 12`, then
  `CB.norm_sub_le_of_within`).

The rational guesses were produced by `mpmath` (untrusted); only the kernel check is trusted.

**Proved here (no `sorry`).** `log_two_mem`, `log_three_mem`, `exp_one_demo`, `cpow_two_demo`.
-/

namespace RiemannLab.Interval

open CB

/-- `log 2 ∈ [lo, hi]` with `hi - lo = 41 · 10^{-32}`. -/
theorem log_two_mem :
    (69314718055994530941723212145797 / 10 ^ 32 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (69314718055994530941723212145838 / 10 ^ 32 : ℝ) := by
  have h := log_mem_of_logCheck (p := 130) (m := 13) (k := 8) (q := 2)
    (lo := 69314718055994530941723212145797 / 10 ^ 32)
    (hi := 69314718055994530941723212145838 / 10 ^ 32) (by decide +kernel)
  simpa [QI.mem] using h

/-- `log 3 ∈ [lo, hi]` with `hi - lo = 41 · 10^{-32}`. -/
theorem log_three_mem :
    (109861228866810969139524523692232 / 10 ^ 32 : ℝ) ≤ Real.log 3 ∧
      Real.log 3 ≤ (109861228866810969139524523692273 / 10 ^ 32 : ℝ) := by
  have h := log_mem_of_logCheck (p := 130) (m := 13) (k := 8) (q := 3)
    (lo := 109861228866810969139524523692232 / 10 ^ 32)
    (hi := 109861228866810969139524523692273 / 10 ^ 32) (by decide +kernel)
  simpa [QI.mem] using h

/-- `e = exp 1 ∈ [lo, hi]` with `hi - lo = 41 · 10^{-32}`. -/
theorem exp_one_demo :
    (271828182845904523536028747135246 / 10 ^ 32 : ℝ) ≤ Real.exp 1 ∧
      Real.exp 1 ≤ (271828182845904523536028747135287 / 10 ^ 32 : ℝ) := by
  have h := mem_expQI 130 13 8 1 (by decide +kernel)
  have hc : (expQI 130 13 8 1).lo ≥ 271828182845904523536028747135246 / 10 ^ 32 ∧
      (expQI 130 13 8 1).hi ≤ 271828182845904523536028747135287 / 10 ^ 32 := by
    decide +kernel
  obtain ⟨h1, h2⟩ := h
  obtain ⟨c1, c2⟩ := hc
  have c1' : ((271828182845904523536028747135246 / 10 ^ 32 : ℚ) : ℝ) ≤ ((expQI 130 13 8 1).lo : ℝ) :=
    by exact_mod_cast c1
  have c2' : ((expQI 130 13 8 1).hi : ℝ) ≤ ((271828182845904523536028747135287 / 10 ^ 32 : ℚ) : ℝ) :=
    by exact_mod_cast c2
  push_cast at h1 h2 c1' c2'
  exact ⟨c1'.trans h1, h2.trans c2'⟩

/-- `2^{-(1/2 + 14 i)}` to 25 digits. -/
theorem cpow_two_demo :
    ‖(2 : ℂ) ^ (-(1 / 2 + 14 * Complex.I)) -
        ((-679708838310844918824755331729 / 10 ^ 30 : ℂ) +
          (194925357822223014018045911112 / 10 ^ 30 : ℂ) * Complex.I)‖ ≤ 1 / 10 ^ 25 := by
  have hL := log_mem_of_logCheck (p := 130) (m := 13) (k := 8) (q := 2)
    (lo := 69314718055994530941723212145797 / 10 ^ 32)
    (hi := 69314718055994530941723212145838 / 10 ^ 32) (by decide +kernel)
  have hL' : QI.mem (Real.log ((2 : ℕ) : ℝ))
      ⟨69314718055994530941723212145797 / 10 ^ 32, 69314718055994530941723212145838 / 10 ^ 32⟩ := by
    simpa using hL
  have hs : mem (1 / 2 + 14 * Complex.I) (ofRat (1 / 2) 14) := by
    have := CB.mem_ofRat (1 / 2) 14
    push_cast at this
    exact this
  have hz := mem_cpowNegBox 130 13 12 (n := 2) (by norm_num) hL' hs (by decide +kernel)
  have hw := CB.norm_sub_le_of_within (a := -679708838310844918824755331729 / 10 ^ 30)
    (b := 194925357822223014018045911112 / 10 ^ 30) (e := 1 / (2 * 10 ^ 25)) hz
    (by decide +kernel)
  push_cast at hw
  convert hw using 1
  norm_num

end RiemannLab.Interval
