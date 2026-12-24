import Mathlib

/-!
# Direction labels and the winding of `f` along a closed polygon (Step 4, Track 2, PR 4; §2.4)

**Directions.** `dir j` (`j : ℕ`, period 8) is the unnormalised Gaussian integer
`1, 1+i, i, -1+i, -1, -1-i, -i, 1-i` of argument `j·π/4`. The label `j` of a value `w` means
"`w` lies in the open half-plane centred on `dir j`":
`InHalfPlane j w :↔ 0 < Re(conj(dir j) · w) = dirRe j · w.re + dirIm j · w.im` (an integer
linear form in `(w.re, w.im)`, directly checkable on a ball enclosure of `w`). Equivalently
`arg w ∈ (jπ/4 − π/2, jπ/4 + π/2)` mod `2π`: the label tracks `arg f`, so it *increases* by
`+8` over one counterclockwise turn around a simple zero.

**Pieces.** A piece is a segment `seg a b t = a + t(b − a)`, `t ∈ [0, 1]`, carrying a label `j`,
with hypothesis `PieceOK f a b j`: `f` analytic and `InHalfPlane j (f ·)` along the segment.
Then `log (conj (dir j) * f)` is a primitive of `f'/f` along the piece (`conj (dir j) * f`
stays in the right half-plane ⊆ `slitPlane`), so
`segInt (f'/f) a b = log (conj (dir j) f b) − log (conj (dir j) f a)` (`segInt_logDeriv_eq`).

**Combinatorics.** For a closed polygon `p 0, …, p n = p 0` with labels `lab 0, …, lab n = lab 0`,
regroup the telescoping sum by vertices: at the vertex `p (k+1)`, shared by pieces `k` and
`k+1`, the value `w = f (p (k+1))` lies in both half-planes, so the two directions differ by
less than `π` and `log (conj (dir j) w) − log (conj (dir k) w)
= (log ‖dir j‖ − log ‖dir k‖) + i · labelStep j k · π/4` with
`labelStep j k ∈ {−3, …, 3}` the representative of `k − j` mod 8 (`log_sub_log_of_inHalfPlane`;
the representative `−4` cannot occur). The real parts telescope to `0`, hence
`Σ_k segInt (f'/f) (p k) (p (k+1)) = (π/4) i · Σ_k labelStep (lab k) (lab (k+1))`
(`sum_segInt_logDeriv_eq`), and the winding number is `(Σ_k labelStep) / 8`.

`cyclicStepSum : List ℕ → ℤ` computes `Σ_k labelStep (L[k]) (L[k+1 mod n])` by structural
recursion, so `cyclicStepSum L = 8 * N` is decided by `decide`/`decide +kernel`.

**Numerics (mpmath, untrusted sanity check of the formula).** Adaptive split of
`∂([−1/4, 5/4] × [1, 20])` for `ζ` (labels = nearest direction to `arg ζ`, piece accepted when
`InHalfPlane` holds at 65 samples with margin `0.05 |ζ|`): 11 pieces, `cyclicStepSum = 8`,
winding `1`, and `Σ_k [log(conj(dir ℓ_k) f(p_{k+1})) − log(conj(dir ℓ_k) f(p_k))] = 2πi · 1.0`
(real part `1e-21`). Also `ζ₁` on `[−1/4,5/4]×[0,20]`: sum `8`; on `[−1/4,5/4]×[0,30]`:
sum `24`; `L(·,χ₋₄)` on `[−1/4,5/4]×[0,8]`: `8`; `ζ` on `[−1/4,5/4]×[1,14]`: `0`;
`(s−½−3i)²(s−0.2−i)(s−5)` on `[0,1]×[0,4]`: `24`; `1/((s−½−2i)(s−0.7−2.5i))`: `−16`.

**Status.** All theorems proved.
-/

namespace RiemannLab.Arg

open Complex Set
open scoped Real

/-! ### Directions and labels (computable) -/

/-- Real part of the direction `j` (period 8): `1, 1, 0, -1, -1, -1, 0, 1`. -/
def dirRe (j : ℕ) : ℤ :=
  match j % 8 with
  | 0 => 1 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -1 | 5 => -1 | 6 => 0 | _ => 1

/-- Imaginary part of the direction `j` (period 8): `0, 1, 1, 1, 0, -1, -1, -1`. -/
def dirIm (j : ℕ) : ℤ :=
  match j % 8 with
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => -1 | 6 => -1 | _ => -1

/-- The direction `dir j = dirRe j + i dirIm j`, of argument `j π / 4` (not normalised). -/
noncomputable def dir (j : ℕ) : ℂ := ⟨dirRe j, dirIm j⟩

/-- `w` lies in the open half-plane centred on `dir j`, i.e. `0 < Re (conj (dir j) * w)`. -/
def InHalfPlane (j : ℕ) (w : ℂ) : Prop :=
  0 < (dirRe j : ℝ) * w.re + (dirIm j : ℝ) * w.im

/-- Representative of `d mod 8` in `{-4, …, 3}`. -/
def stepRep (d : ℤ) : ℤ := if d % 8 < 4 then d % 8 else d % 8 - 8

/-- Signed step from label `j` to label `k`, in eighths of a turn. -/
def labelStep (j k : ℕ) : ℤ := stepRep ((k : ℤ) - j)

/-- `cyclicStepSum.go first L`: `Σ labelStep` along `L`, closing the cycle back to `first`. -/
def cyclicStepSum.go (first : ℕ) : List ℕ → ℤ
  | [] => 0
  | [x] => labelStep x first
  | x :: y :: t => labelStep x y + cyclicStepSum.go first (y :: t)

/-- Sum of the cyclic label steps `Σ_k labelStep L[k] L[(k+1) % n]`; the winding number of
the certificate is `cyclicStepSum L / 8`. -/
def cyclicStepSum : List ℕ → ℤ
  | [] => 0
  | a :: t => cyclicStepSum.go a (a :: t)

example : cyclicStepSum [0, 1, 2, 3, 4, 5, 6, 7] = 8 := by decide
example : cyclicStepSum [0, 2, 5, 0] = 8 := by decide
example : cyclicStepSum [3, 1, 3] = 0 := by decide

/-! ### Segments and pieces -/

/-- The segment from `a` to `b`, parametrised by `t ∈ [0, 1]`. -/
noncomputable def seg (a b : ℂ) (t : ℝ) : ℂ := a + (t : ℂ) * (b - a)

/-- The integral of `g` along the oriented segment from `a` to `b`. -/
noncomputable def segInt (g : ℂ → ℂ) (a b : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, g (seg a b t) * (b - a)

/-- Analytic hypothesis on one piece (discharged later by the Cert/TM evaluators on a box cover
of the segment): `f` is analytic at, and `f` has label `j` on, every point of the segment. -/
def PieceOK (f : ℂ → ℂ) (a b : ℂ) (j : ℕ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ f (seg a b t) ∧ InHalfPlane j (f (seg a b t))

/-! ### Elementary facts -/

theorem seg_zero (a b : ℂ) : seg a b 0 = a := by simp [seg]

theorem seg_one (a b : ℂ) : seg a b 1 = b := by simp [seg]

theorem dirRe_mod (j : ℕ) : dirRe (j % 8) = dirRe j := by simp [dirRe]

theorem dirIm_mod (j : ℕ) : dirIm (j % 8) = dirIm j := by simp [dirIm]

theorem inHalfPlane_iff (j : ℕ) (w : ℂ) :
    InHalfPlane j w ↔ 0 < ((starRingEnd ℂ) (dir j) * w).re := by
  simp [InHalfPlane, dir, mul_re, conj_re, conj_im]

theorem ne_zero_of_inHalfPlane {j : ℕ} {w : ℂ} (h : InHalfPlane j w) : w ≠ 0 := by
  rintro rfl; simp [InHalfPlane] at h

theorem dir_ne_zero (j : ℕ) : dir j ≠ 0 := by
  have h8 : j % 8 < 8 := Nat.mod_lt _ (by norm_num)
  intro h
  rw [Complex.ext_iff] at h
  simp only [dir, dirRe, dirIm, zero_re, zero_im] at h
  interval_cases (j % 8) <;> norm_num at h

/-- `conj (dir j) * w` lies in the right half-plane, in particular in `slitPlane`. -/
theorem mem_slitPlane_of_inHalfPlane {j : ℕ} {w : ℂ} (h : InHalfPlane j w) :
    (starRingEnd ℂ) (dir j) * w ∈ slitPlane := by
  exact mem_slitPlane_iff.2 (.inl ((inHalfPlane_iff j w).1 h))

/-- Opposite directions: `dir (j + 4) = - dir j`, so `w` cannot have both labels `j`, `j + 4`. -/
theorem not_inHalfPlane_add_four {j : ℕ} {w : ℂ} (h : InHalfPlane j w) :
    ¬ InHalfPlane (j + 4) w := by
  have hr : dirRe (j + 4) = - dirRe j ∧ dirIm (j + 4) = - dirIm j := by
    have h8 : j % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have : (j + 4) % 8 = (j % 8 + 4) % 8 := by omega
    simp only [dirRe, dirIm, this]
    interval_cases (j % 8) <;> decide
  unfold InHalfPlane at *
  rw [hr.1, hr.2]; push_cast; linarith

private lemma winding_arg_eq_of {z : ℂ} {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Ioc (-π) π)
    (hre : z.re = ρ * Real.cos θ) (him : z.im = ρ * Real.sin θ) : z.arg = θ := by
  have : z = (ρ : ℂ) * (Complex.cos θ + Complex.sin θ * I) := by
    apply Complex.ext <;> simp [hre, him, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [this, arg_mul_cos_add_sin_mul_I hρ hθ]

private lemma winding_arg_dir (j : ℕ) : ∃ e : ℤ, (dir j).arg = ((j % 8 : ℕ) : ℝ) * (π / 4) - 2 * π * e := by
  have h8 : j % 8 < 8 := Nat.mod_lt _ (by norm_num)
  have hpi := Real.pi_pos
  have hs : (0:ℝ) < √2 := by positivity
  have hss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have c4 := Real.cos_pi_div_four
  have s4 := Real.sin_pi_div_four
  have c34 : Real.cos (3 * π / 4) = - (√2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, c4]
  have s34 : Real.sin (3 * π / 4) = √2 / 2 := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub, s4]
  have hre : (dir j).re = (dirRe j : ℝ) := rfl
  have him : (dir j).im = (dirIm j : ℝ) := rfl
  simp only [dirRe, dirIm] at hre him
  interval_cases hr : (j % 8)
  · refine ⟨0, ?_⟩
    rw [winding_arg_eq_of (ρ := 1) (θ := 0) one_pos ⟨by linarith, by linarith⟩ (by simp [hre]) (by simp [him])]
    simp
  · refine ⟨0, ?_⟩
    rw [winding_arg_eq_of (ρ := √2) (θ := π / 4) hs ⟨by linarith, by linarith⟩
      (by rw [hre, c4]; push_cast; linarith) (by rw [him, s4]; push_cast; linarith)]
    simp
  · refine ⟨0, ?_⟩
    rw [winding_arg_eq_of (ρ := 1) (θ := π / 2) one_pos ⟨by linarith, by linarith⟩ (by simp [hre]) (by simp [him])]
    push_cast; ring
  · refine ⟨0, ?_⟩
    rw [winding_arg_eq_of (ρ := √2) (θ := 3 * π / 4) hs ⟨by linarith, by linarith⟩
      (by rw [hre, c34]; push_cast; linarith) (by rw [him, s34]; push_cast; linarith)]
    push_cast; ring
  · refine ⟨0, ?_⟩
    rw [winding_arg_eq_of (ρ := 1) (θ := π) one_pos ⟨by linarith, by linarith⟩ (by simp [hre]) (by simp [him])]
    push_cast; ring
  · refine ⟨1, ?_⟩
    rw [winding_arg_eq_of (ρ := √2) (θ := -(3 * π / 4)) hs ⟨by linarith, by linarith⟩
      (by rw [hre, Real.cos_neg, c34]; push_cast; linarith)
      (by rw [him, Real.sin_neg, s34]; push_cast; linarith)]
    push_cast; ring
  · refine ⟨1, ?_⟩
    rw [winding_arg_eq_of (ρ := 1) (θ := -(π / 2)) one_pos ⟨by linarith, by linarith⟩ (by simp [hre]) (by simp [him])]
    push_cast; ring
  · refine ⟨1, ?_⟩
    rw [winding_arg_eq_of (ρ := √2) (θ := -(π / 4)) hs ⟨by linarith, by linarith⟩
      (by rw [hre, Real.cos_neg, c4]; push_cast; linarith)
      (by rw [him, Real.sin_neg, s4]; push_cast; linarith)]
    push_cast; ring

/-- The argument of `dir j`, as a `Real.Angle`, is `j π / 4`. -/
theorem arg_dir_coe (j : ℕ) : ((dir j).arg : Real.Angle) = ((j : ℝ) * (π / 4) : ℝ) := by
  obtain ⟨e, he⟩ := winding_arg_dir j
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub, he]
  have hj : (j : ℝ) = 8 * ((j / 8 : ℕ) : ℝ) + ((j % 8 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod j 8).symm
  generalize j / 8 = q at hj
  refine ⟨-(e + q), ?_⟩
  rw [hj]; push_cast; ring

/-- **Vertex lemma.** If `w` has both labels `j` and `k`, the two logarithms differ by the real
constant `log ‖dir j‖ − log ‖dir k‖` plus `i · labelStep j k · π/4`; also `labelStep j k ≠ −4`. -/
theorem log_sub_log_of_inHalfPlane {j k : ℕ} {w : ℂ} (hj : InHalfPlane j w)
    (hk : InHalfPlane k w) :
    log ((starRingEnd ℂ) (dir j) * w) - log ((starRingEnd ℂ) (dir k) * w) =
      ((Real.log ‖dir j‖ - Real.log ‖dir k‖ : ℝ) : ℂ) + ((labelStep j k : ℝ) * (π / 4) : ℝ) * I := by
  have hw := ne_zero_of_inHalfPlane hj
  have hcj : (starRingEnd ℂ) (dir j) ≠ 0 := (map_ne_zero _).2 (dir_ne_zero j)
  have hck : (starRingEnd ℂ) (dir k) ≠ 0 := (map_ne_zero _).2 (dir_ne_zero k)
  apply Complex.ext
  · simp only [sub_re, add_re, log_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, norm_mul,
      norm_conj]
    rw [Real.log_mul (norm_ne_zero_iff.2 (dir_ne_zero j)) (norm_ne_zero_iff.2 hw),
      Real.log_mul (norm_ne_zero_iff.2 (dir_ne_zero k)) (norm_ne_zero_iff.2 hw)]
    ring
  · simp only [sub_im, add_im, log_im, ofReal_im, mul_im, I_re, I_im, ofReal_re]
    have hA := (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl ((inHalfPlane_iff j w).1 hj))))
    have hB := (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl ((inHalfPlane_iff k w).1 hk))))
    set A := ((starRingEnd ℂ) (dir j) * w).arg with hAdef
    set B := ((starRingEnd ℂ) (dir k) * w).arg with hBdef
    have hAa : (A : Real.Angle) = -(((j : ℝ) * (π / 4) : ℝ) : Real.Angle) + (w.arg : Real.Angle) := by
      rw [hAdef, arg_mul_coe_angle hcj hw, arg_conj_coe_angle, arg_dir_coe]
    have hBa : (B : Real.Angle) = -(((k : ℝ) * (π / 4) : ℝ) : Real.Angle) + (w.arg : Real.Angle) := by
      rw [hBdef, arg_mul_coe_angle hck hw, arg_conj_coe_angle, arg_dir_coe]
    have hAB : ((A - B : ℝ) : Real.Angle) = (((((k : ℤ) - j : ℤ) : ℝ) * (π / 4) : ℝ) : Real.Angle) := by
      rw [show ((((k : ℤ) - j : ℤ) : ℝ) * (π / 4)) = (k : ℝ) * (π / 4) - (j : ℝ) * (π / 4) by
        push_cast; ring, Real.Angle.coe_sub, Real.Angle.coe_sub, hAa, hBa]
      abel
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hAB
    have hL : ∃ e : ℤ, labelStep j k = ((k : ℤ) - j) - 8 * e ∧
        -4 ≤ labelStep j k ∧ labelStep j k ≤ 3 := by
      unfold labelStep stepRep
      split_ifs with hc
      · exact ⟨((k : ℤ) - j) / 8, by omega, by omega, by omega⟩
      · exact ⟨((k : ℤ) - j) / 8 + 1, by omega, by omega, by omega⟩
    obtain ⟨e, he, hl1, hl2⟩ := hL
    have he' : (labelStep j k : ℝ) = (((k : ℤ) - j : ℤ) : ℝ) - 8 * e := by
      rw [he]; push_cast; ring
    have hl1' : (-4 : ℝ) ≤ labelStep j k := by exact_mod_cast hl1
    have hl2' : (labelStep j k : ℝ) ≤ 3 := by exact_mod_cast hl2
    have hpi := Real.pi_pos
    have key : A - B - (labelStep j k : ℝ) * (π / 4) = 2 * π * ((m + e : ℤ) : ℝ) := by
      rw [he']; push_cast at hm ⊢; linear_combination hm
    have hm1 : ((m + e : ℤ) : ℝ) < 1 := by
      by_contra hc; push Not at hc; nlinarith [mul_le_mul_of_nonneg_left hc hpi.le]
    have hm2 : (-1 : ℝ) < ((m + e : ℤ) : ℝ) := by
      by_contra hc; push Not at hc; nlinarith [mul_le_mul_of_nonneg_left hc hpi.le]
    have hm0 : m + e = 0 := by
      have h1 : m + e < 1 := by exact_mod_cast hm1
      have h2 : -1 < m + e := by exact_mod_cast hm2
      omega
    rw [hm0] at key
    push_cast at key
    linarith

/-! ### One piece: fundamental theorem of calculus -/

/-- On a piece with label `j`, `log (conj (dir j) * f)` is a primitive of `f'/f`. -/
theorem segInt_logDeriv_eq {f : ℂ → ℂ} {a b : ℂ} {j : ℕ} (h : PieceOK f a b j) :
    segInt (fun s => deriv f s / f s) a b =
      log ((starRingEnd ℂ) (dir j) * f b) - log ((starRingEnd ℂ) (dir j) * f a) := by
  have hseg : ∀ t : ℝ, HasDerivAt (seg a b) (b - a) t := by
    intro t
    have := (((hasDerivAt_id t).ofReal_comp).mul_const (b - a)).const_add a
    simp only [id, ofReal_one, one_mul] at this
    exact this
  have hcont : ∀ t : ℝ, ContinuousAt (seg a b) t := fun t => (hseg t).continuousAt
  have hc0 : (starRingEnd ℂ) (dir j) ≠ 0 := (map_ne_zero _).2 (dir_ne_zero j)
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  unfold segInt
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => log ((starRingEnd ℂ) (dir j) * f (seg a b t)))
    (f' := fun t => (fun s => deriv f s / f s) (seg a b t) * (b - a)) (a := 0) (b := 1) ?_ ?_
  · simpa only [seg_zero, seg_one] using key
  · intro t ht
    rw [hI] at ht
    obtain ⟨han, hhp⟩ := h t ht
    have h1 : HasDerivAt (fun t => f (seg a b t)) (deriv f (seg a b t) * (b - a)) t :=
      han.differentiableAt.hasDerivAt.comp t (hseg t)
    have h2 := (h1.const_mul ((starRingEnd ℂ) (dir j))).clog_real
      (mem_slitPlane_of_inHalfPlane hhp)
    convert h2 using 1
    have hf := ne_zero_of_inHalfPlane hhp
    field_simp
  · apply ContinuousOn.intervalIntegrable
    rw [hI]
    intro t ht
    obtain ⟨han, hhp⟩ := h t ht
    have hf := ne_zero_of_inHalfPlane hhp
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul _ continuousAt_const
    exact ContinuousAt.div (han.deriv.continuousAt.comp (hcont t))
      (han.continuousAt.comp (hcont t)) hf

/-! ### Closed polygon -/

/-- **Winding by direction labels**, closed polygon form. Vertices `p 0, …, p n = p 0`,
labels `lab 0, …, lab n = lab 0`, piece `k` is the segment `p k → p (k+1)` with label `lab k`. -/
theorem sum_segInt_logDeriv_eq {f : ℂ → ℂ} {p : ℕ → ℂ} {lab : ℕ → ℕ} {n : ℕ}
    (hp : p n = p 0) (hlab : lab n = lab 0)
    (h : ∀ k < n, PieceOK f (p k) (p (k + 1)) (lab k)) :
    ∑ k ∈ Finset.range n, segInt (fun s => deriv f s / f s) (p k) (p (k + 1)) =
      ((π : ℂ) / 4 * I) * ∑ k ∈ Finset.range n, (labelStep (lab k) (lab (k + 1)) : ℂ) := by
  set Lg : ℕ → ℂ := fun k => log ((starRingEnd ℂ) (dir (lab k)) * f (p k)) with hLg
  set R : ℕ → ℂ := fun k => ((Real.log ‖dir (lab k)‖ : ℝ) : ℂ) with hR
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hterm : ∀ k ∈ Finset.range n, segInt (fun s => deriv f s / f s) (p k) (p (k + 1)) =
      (Lg (k + 1) - Lg k) + (R k - R (k + 1)) +
        ((π : ℂ) / 4 * I) * (labelStep (lab k) (lab (k + 1)) : ℂ) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hk1 : InHalfPlane (lab k) (f (p (k + 1))) := by
      have := (h k hk 1 h11).2; rwa [seg_one] at this
    have hk2 : InHalfPlane (lab (k + 1)) (f (p (k + 1))) := by
      rcases Nat.lt_or_ge (k + 1) n with hlt | hge
      · have := (h (k + 1) hlt 0 h01).2; rwa [seg_zero] at this
      · have hkn : k + 1 = n := by omega
        have := (h 0 (by omega) 0 h01).2
        rw [seg_zero, ← hp, ← hlab] at this
        rwa [hkn]
    have hv := log_sub_log_of_inHalfPlane hk1 hk2
    rw [segInt_logDeriv_eq (h k hk)]
    simp only [hLg, hR]
    push_cast at hv ⊢
    linear_combination hv
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub (f := Lg), Finset.sum_range_sub' (f := R), Finset.mul_sum]
  have h1 : Lg n = Lg 0 := by simp only [hLg, hp, hlab]
  have h2 : R n = R 0 := by simp only [hR, hlab]
  rw [h1, h2]
  ring

private theorem winding_go_eq_sum (first : ℕ) : ∀ M : List ℕ,
    cyclicStepSum.go first M = ∑ k ∈ Finset.range M.length,
      labelStep (M.getD k 0) ((M ++ [first]).getD (k + 1) 0)
  | [] => by simp [cyclicStepSum.go]
  | [x] => by simp [cyclicStepSum.go]
  | x :: y :: t => by
    rw [cyclicStepSum.go, winding_go_eq_sum first (y :: t)]
    conv_rhs => rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.cons_append]
    ring

/-- The list sum `cyclicStepSum` as a `Finset.range` sum with cyclic indices. -/
theorem cyclicStepSum_eq_sum (L : List ℕ) :
    cyclicStepSum L = ∑ k ∈ Finset.range L.length,
      labelStep (L.getD k 0) (L.getD ((k + 1) % L.length) 0) := by
  cases L with
  | nil => simp [cyclicStepSum]
  | cons a t =>
    rw [cyclicStepSum, winding_go_eq_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    congr 1
    rcases Nat.lt_or_ge (k + 1) (a :: t).length with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, List.getD_append _ _ _ _ hlt]
    · have hkn : k + 1 = (a :: t).length := by omega
      rw [hkn, Nat.mod_self, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      simp

/-- Winding number of a closed labelled polygon: `(2πi)⁻¹ ∮ f'/f = (Σ labelStep) / 8`. -/
theorem winding_sum_segInt_eq {f : ℂ → ℂ} {p : ℕ → ℂ} {lab : ℕ → ℕ} {n : ℕ}
    (hp : p n = p 0) (hlab : lab n = lab 0)
    (h : ∀ k < n, PieceOK f (p k) (p (k + 1)) (lab k)) :
    (2 * π * I)⁻¹ * ∑ k ∈ Finset.range n, segInt (fun s => deriv f s / f s) (p k) (p (k + 1)) =
      (∑ k ∈ Finset.range n, (labelStep (lab k) (lab (k + 1)) : ℂ)) / 8 := by
  rw [sum_segInt_logDeriv_eq hp hlab h]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring

end RiemannLab.Arg
