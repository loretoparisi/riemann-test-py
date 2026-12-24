import RiemannLab.Cert.EM
import RiemannLab.Arg.Count

/-!
# Segment covers: discharging `PieceOK` by Taylor models (Step 4, Track 2, PR 5; milestone M2)

* `TM.hp R j T`: a decidable half-plane test on a Taylor model, `L > 0` and
  `(dirRe j² + dirIm j²) M² < L²` with `L = dirRe j · a.re + dirIm j · a.im` and `M` the bound of
  `TM.nz` on `‖z - a‖`; `TM.inHalfPlane_of_hp` (Cauchy–Schwarz on the linear form).
* `zetaHP`, `lchi4HP`: label leaf tests for `riemannZeta₁ = (s - 1) ζ(s)` and for
  `L(s, χ₋₄) = 4^{-s} (ζ(s, 1/4) - ζ(s, 3/4))` (the `Cert/EM` models; the second multiplied by
  the model of `4^{-s}`), on leaves with `y > 0` (so `s ≠ 1`): `zetaHP_sound`, `lchi4HP_sound`.
* `ICert`: a labelled rectangle certificate with corners and breakpoints in `D`-units (integers)
  and one cover tree (`Cov`) per piece; `ICert.toRect : RectCert`. Every piece of the tour is
  axis-parallel, so its points lie in a degenerate leaf rectangle (`pieceBox`); the decidable
  `pieceChk F c k` runs `covOK (F label)` on it. `ICert.pieceOK_of_chk`: `PieceOK` on every
  piece of `c.toRect`, the hypothesis of `rectZeroCount_eq_of_cert` and
  `riemannZeta_unique_zero_of_cert`.

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg RiemannLab.EM DirichletCharacter HurwitzZeta

/-! ### The half-plane test -/

namespace TM

/-- Half-plane test (label `j`) on the disc `‖δ‖ ≤ R / D`. -/
def hp (R : ℕ) (j : ℕ) (T : TM) : Bool :=
  T.ok && decide (0 < dirRe j * T.a.re + dirIm j * T.a.im) &&
    decide ((dirRe j ^ 2 + dirIm j ^ 2) * ((T.b.nrm * R / D + 1 + T.e : ℕ) : ℤ) ^ 2 <
      (dirRe j * T.a.re + dirIm j * T.a.im) ^ 2)

theorem norm_sub_a_le {δ : ℂ} {R : ℕ} (hδ : ‖δ‖ ≤ (R : ℝ) / D) {z : ℂ} {T : TM}
    (hz : mem δ z T) (hok : T.ok = true) :
    ‖z - T.a.val‖ ≤ ((T.b.nrm * R / D + 1 + T.e : ℕ) : ℝ) / D := by
  have h1 := hz hok
  have nb := GI.norm_val_le T.b
  have hD := D_pos
  have f := nd (T.b.nrm * R) 1
  rw [pow_one] at f
  have hb : ‖T.b.val * δ‖ ≤ ((T.b.nrm * R : ℕ) : ℝ) / (D : ℝ) ^ 2 := by
    rw [norm_mul]
    calc _ ≤ (T.b.nrm : ℝ) / D * ((R : ℝ) / D) := mul_le_mul nb hδ (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; field_simp
  have e : z - T.a.val = (z - T.a.val - T.b.val * δ) + T.b.val * δ := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  push_cast
  have : (((T.b.nrm * R / D : ℕ) : ℝ) + 1 + T.e) / D =
      (((T.b.nrm * R / D : ℕ) : ℝ) + 1) / D + (T.e : ℝ) / D := by ring
  rw [this]
  push_cast at f hb
  linarith

theorem inHalfPlane_of_hp {δ : ℂ} {R : ℕ} (hδ : ‖δ‖ ≤ (R : ℝ) / D) {z : ℂ} {T : TM}
    (hz : mem δ z T) {j : ℕ} (h : hp R j T = true) : InHalfPlane j z := by
  simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hok, hL⟩, hsq⟩ := h
  have hu := norm_sub_a_le hδ hz hok
  set M : ℕ := T.b.nrm * R / D + 1 + T.e
  set u := z - T.a.val with hudef
  set dr : ℝ := (dirRe j : ℝ)
  set di : ℝ := (dirIm j : ℝ)
  set Lz : ℤ := dirRe j * T.a.re + dirIm j * T.a.im with hLz
  have hD := D_pos
  have hcs : (dr * u.re + di * u.im) ^ 2 ≤ (dr ^ 2 + di ^ 2) * ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (dr * u.im - di * u.re)]
  have hLr : (0 : ℝ) < (Lz : ℝ) := by exact_mod_cast hL
  have hsq' : (dr ^ 2 + di ^ 2) * (M : ℝ) ^ 2 < (Lz : ℝ) ^ 2 := by
    have := (Int.cast_lt (R := ℝ)).2 hsq
    push_cast at this
    exact this
  have hq0 : 0 ≤ dr ^ 2 + di ^ 2 := by positivity
  have hv : (dr * u.re + di * u.im) ^ 2 < ((Lz : ℝ) / D) ^ 2 := by
    calc _ ≤ (dr ^ 2 + di ^ 2) * ‖u‖ ^ 2 := hcs
      _ ≤ (dr ^ 2 + di ^ 2) * ((M : ℝ) / D) ^ 2 := by
          gcongr
      _ < ((Lz : ℝ) / D) ^ 2 := by
          rw [div_pow, div_pow, ← mul_div_assoc]
          exact div_lt_div_of_pos_right hsq' (by positivity)
  have hab := abs_lt_of_sq_lt_sq' hv (by positivity)
  have hz' : dr * z.re + di * z.im = (Lz : ℝ) / D + (dr * u.re + di * u.im) := by
    have e1 : z.re = (T.a.re : ℝ) / D + u.re := by
      simp [hudef, GI.val_re]
    have e2 : z.im = (T.a.im : ℝ) / D + u.im := by
      simp [hudef, GI.val_im]
    rw [e1, e2, hLz]
    push_cast
    ring
  unfold InHalfPlane
  rw [hz']
  linarith [hab.1]

end TM

/-! ### Label leaf tests -/

theorem pos_im_of_inRect {x y : ℤ} {w h : ℕ} {s : ℂ} (hs : inRect x y w h s) (hy : 0 < y) :
    0 < s.im := by
  have h1 : (0 : ℝ) < (y : ℝ) / D := div_pos (by exact_mod_cast hy) D_pos
  exact lt_of_lt_of_le h1 hs.2.2.1

theorem ne_one_of_pos_im {s : ℂ} (h : 0 < s.im) : s ≠ 1 := by
  rintro rfl; simp at h

/-- Label test for `riemannZeta₁` on a leaf above the real axis. -/
def zetaHP (m k K : ℕ) (logs : List Bl) (logN : Bl) (j : ℕ) (x y : ℤ) (w h : ℕ) : Bool :=
  decide (0 < y) && TM.hp (rectR w h) j (zetaT m k K logs logN (rectR w h) (rectC x y w h))

theorem zetaHP_sound {m k K : ℕ} {logs : List Bl} {logN : Bl}
    (hc : zcertOK m k logs logN = true) (j : ℕ) (x y : ℤ) (w h : ℕ)
    (hl : zetaHP m k K logs logN j x y w h = true) (s : ℂ) (hs : inRect x y w h s) :
    AnalyticAt ℂ riemannZeta₁ s ∧ InHalfPlane j (riemannZeta₁ s) := by
  simp only [zetaHP, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨hy, hl⟩ := hl
  refine ⟨differentiable_riemannZeta₁.analyticAt s, ?_⟩
  have hs1 := ne_one_of_pos_im (pos_im_of_inRect hs hy)
  have hδ := norm_sub_rectC_le hs
  have e : (rectC x y w h).val + (s - (rectC x y w h).val) = s := by ring
  have hm := mem_zetaT (K := K) hc hδ (by rw [e]; exact hs1)
  rw [e] at hm
  have hh := TM.inHalfPlane_of_hp hδ hm hl
  have e1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1),
      one_mul]
  rwa [e1]

/-- The model of `L(s, χ₋₄) = 4^{-s} (ζ(s, 1/4) - ζ(s, 3/4))`, given `L4 ∋ log 4`. -/
def lchi4T (m k K mφ : ℕ) (logs1 : List Bl) (logN1 : Bl) (logs3 : List Bl) (logN3 : Bl)
    (L4 : Bl) (R : ℕ) (c : GI) : TM :=
  TM.mul R (TM.cpow R L4 (Bl.bcpow m k L4 c)) (chi4T m k K mφ logs1 logN1 logs3 logN3 R c)

/-- Label test for `L(·, χ₋₄)` on a leaf above the real axis. -/
def lchi4HP (m k K mφ : ℕ) (logs1 : List Bl) (logN1 : Bl) (logs3 : List Bl) (logN3 : Bl)
    (L4 : Bl) (j : ℕ) (x y : ℤ) (w h : ℕ) : Bool :=
  decide (0 < y) && TM.hp (rectR w h) j
    (lchi4T m k K mφ logs1 logN1 logs3 logN3 L4 (rectR w h) (rectC x y w h))

theorem lchi4HP_sound {m k K mφ : ℕ} {logs1 logs3 : List Bl} {logN1 logN3 L4 : Bl}
    (hc : ccertOK m k logs1 logN1 logs3 logN3 = true) (h4 : Bl.logOK m k 4 1 L4 = true)
    (j : ℕ) (x y : ℤ) (w h : ℕ)
    (hl : lchi4HP m k K mφ logs1 logN1 logs3 logN3 L4 j x y w h = true) (s : ℂ)
    (hs : inRect x y w h s) :
    AnalyticAt ℂ (LFunction chi4) s ∧ InHalfPlane j (LFunction chi4 s) := by
  simp only [lchi4HP, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨hy, hl⟩ := hl
  refine ⟨differentiable_LFunction_chi4.analyticAt s, ?_⟩
  have hs1 := ne_one_of_pos_im (pos_im_of_inRect hs hy)
  have hδ := norm_sub_rectC_le hs
  set c := rectC x y w h
  have e : c.val + (s - c.val) = s := by ring
  have hm := mem_chi4T (K := K) (mφ := mφ) hc hδ (by rw [e]; exact hs1)
  have hL4 : Bl.mem ((Real.log (4 : ℝ) : ℝ) : ℂ) L4 := by
    have := Bl.mem_log_of_logOK h4
    have e4 : ((4 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 4 := by norm_num
    rwa [e4] at this
  have hq : (0 : ℝ) < 4 := by norm_num
  have hW := TM.mem_cpow hδ hq hL4 (Bl.mem_bcpow m k hq hL4 c)
  have hM := TM.mem_mul hδ hW hm
  rw [e] at hM
  have hh := TM.inHalfPlane_of_hp hδ hM hl
  rw [LFunction_chi4_eq]
  have e4 : ((4 : ℝ) : ℂ) = (4 : ℂ) := by norm_num
  rwa [e4] at hh

/-! ### Integer rectangle certificates -/

/-- A labelled rectangle certificate in `D`-units, with one cover tree per piece. -/
structure ICert where
  X₀ : ℤ
  X₁ : ℤ
  Y₀ : ℤ
  Y₁ : ℤ
  bot : List ℤ
  right : List ℤ
  top : List ℤ
  left : List ℤ
  labels : List ℕ
  trees : List Cov

namespace ICert

/-- `x ↦ x / D`. -/
def q (x : ℤ) : ℚ := (x : ℚ) / (D : ℚ)

variable (c : ICert)

/-- The rational certificate. -/
def toRect : RectCert :=
  ⟨q c.X₀, q c.X₁, q c.Y₀, q c.Y₁, c.bot.map q, c.right.map q, c.top.map q, c.left.map q,
    c.labels⟩

/-- The tour in `D`-units. -/
def itour : List (ℤ × ℤ) :=
  ((c.X₀, c.Y₀) :: c.bot.map (fun x => (x, c.Y₀))) ++
    ((c.X₁, c.Y₀) :: c.right.map (fun y => (c.X₁, y))) ++
    ((c.X₁, c.Y₁) :: c.top.map (fun x => (x, c.Y₁))) ++
    ((c.X₀, c.Y₁) :: c.left.map (fun y => (c.X₀, y)))

theorem tour_eq : c.toRect.tour = c.itour.map (fun p => (q p.1, q p.2)) := by
  simp [RectCert.tour, itour, toRect, List.map_append, Function.comp_def]

theorem n_eq : c.toRect.n = c.itour.length := by
  simp [RectCert.n, tour_eq]

/-- A point in `D`-units as a complex number. -/
noncomputable def P (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ) / D, (p.2 : ℝ) / D⟩

theorem vtx_eq (i : ℕ) : c.toRect.vtx i = P (c.itour.getD (i % c.itour.length) (0, 0)) := by
  unfold RectCert.vtx
  rw [n_eq, tour_eq]
  have h0 : ((0 : ℚ), (0 : ℚ)) = (fun p : ℤ × ℤ => (q p.1, q p.2)) (0, 0) := by simp [q]
  rw [h0, List.getD_map]
  simp [RectCert.toC, P, q]

theorem toRect_z : c.toRect.z = ⟨(c.X₀ : ℝ) / D, (c.Y₀ : ℝ) / D⟩ := by
  simp [RectCert.z, toRect, q]

theorem toRect_w : c.toRect.w = ⟨(c.X₁ : ℝ) / D, (c.Y₁ : ℝ) / D⟩ := by
  simp [RectCert.w, toRect, q]

theorem mem_openRect {s : ℂ} : s ∈ openRect c.toRect.z c.toRect.w ↔
    (c.X₀ : ℝ) / D < s.re ∧ s.re < (c.X₁ : ℝ) / D ∧ (c.Y₀ : ℝ) / D < s.im ∧
      s.im < (c.Y₁ : ℝ) / D := by
  rw [toRect_z, toRect_w]
  simp [openRect, Complex.mem_reProdIm, and_assoc]

end ICert

/-- The degenerate leaf rectangle containing an axis-parallel piece. -/
def pieceBox (p p' : ℤ × ℤ) : Option (ℤ × ℤ × ℕ × ℕ) :=
  if p.2 = p'.2 then some (min p.1 p'.1, p.2, (p.1 - p'.1).natAbs, 0)
  else if p.1 = p'.1 then some (p.1, min p.2 p'.2, 0, (p.2 - p'.2).natAbs)
  else none

private theorem convex_mem {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    min a b ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ max a b := by
  obtain ⟨h0, h1⟩ := ht
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]; constructor <;> nlinarith
  · rw [min_eq_right hab, max_eq_left hab]; constructor <;> nlinarith

private theorem coord_mem {t : ℝ} {u v : ℤ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((min u v : ℤ) : ℝ) / D ≤ (u : ℝ) / D + t * ((v : ℝ) / D - (u : ℝ) / D) ∧
      (u : ℝ) / D + t * ((v : ℝ) / D - (u : ℝ) / D) ≤
        ((min u v + ((u - v).natAbs : ℕ) : ℤ) : ℝ) / D := by
  have hmax : min u v + (((u - v).natAbs : ℕ) : ℤ) = max u v := by omega
  rw [hmax, Int.cast_min, Int.cast_max]
  have hD := D_pos
  have e : (u : ℝ) / D + t * ((v : ℝ) / D - (u : ℝ) / D) = ((u : ℝ) + t * ((v : ℝ) - u)) / D := by
    field_simp
  rw [e]
  obtain ⟨h1, h2⟩ := convex_mem (a := (u : ℝ)) (b := (v : ℝ)) ht
  exact ⟨div_le_div_of_nonneg_right h1 hD.le, div_le_div_of_nonneg_right h2 hD.le⟩

theorem seg_mem_pieceBox {p p' : ℤ × ℤ} {x y : ℤ} {w h : ℕ}
    (hb : pieceBox p p' = some (x, y, w, h)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    inRect x y w h (seg (ICert.P p) (ICert.P p') t) := by
  have hre : (seg (ICert.P p) (ICert.P p') t).re =
      (p.1 : ℝ) / D + t * ((p'.1 : ℝ) / D - (p.1 : ℝ) / D) := by
    simp [seg, ICert.P]
  have him : (seg (ICert.P p) (ICert.P p') t).im =
      (p.2 : ℝ) / D + t * ((p'.2 : ℝ) / D - (p.2 : ℝ) / D) := by
    simp [seg, ICert.P]
  unfold pieceBox at hb
  split_ifs at hb with h1 h2
  · simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
    obtain ⟨a1, a2⟩ := coord_mem (u := p.1) (v := p'.1) ht
    refine ⟨by rw [hre]; exact a1, by rw [hre]; exact a2, ?_, ?_⟩
    · rw [him, h1]; simp
    · rw [him, h1]; simp
  · simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
    obtain ⟨a1, a2⟩ := coord_mem (u := p.2) (v := p'.2) ht
    refine ⟨?_, ?_, by rw [him]; exact a1, by rw [him]; exact a2⟩
    · rw [hre, h2]; simp
    · rw [hre, h2]; simp

/-- The check of piece `k`: axis-parallel, and its cover tree passes the label test. -/
def pieceChk (F : ℕ → ℤ → ℤ → ℕ → ℕ → Bool) (c : ICert) (k : ℕ) : Bool :=
  match pieceBox (c.itour.getD k (0, 0)) (c.itour.getD ((k + 1) % c.itour.length) (0, 0)) with
  | some (x, y, w, h) => covOK (F (c.labels.getD k 0)) (c.trees.getD k .leaf) x y w h
  | none => false

/-- The pieces `a, …, a + n - 1` (one `decide` per chunk). -/
def chunkOK (F : ℕ → ℤ → ℤ → ℕ → ℕ → Bool) (c : ICert) (a n : ℕ) : Bool :=
  (List.range' a n).all (pieceChk F c)

theorem chunkOK_sound {F : ℕ → ℤ → ℤ → ℕ → ℕ → Bool} {c : ICert} {a n : ℕ}
    (h : chunkOK F c a n = true) : ∀ k, a ≤ k → k < a + n → pieceChk F c k = true := by
  intro k h1 h2
  unfold chunkOK at h
  rw [List.all_eq_true] at h
  exact h k (List.mem_range'_1.2 ⟨h1, h2⟩)

/-- **`PieceOK` from the piece checks.** -/
theorem ICert.pieceOK_of_chk {f : ℂ → ℂ} {F : ℕ → ℤ → ℤ → ℕ → ℕ → Bool}
    (hF : ∀ j x y w h, F j x y w h = true → ∀ s, inRect x y w h s →
      AnalyticAt ℂ f s ∧ InHalfPlane j (f s))
    (c : ICert) (hlen : c.labels.length = c.itour.length)
    (h : ∀ k < c.itour.length, pieceChk F c k = true) :
    ∀ k < c.toRect.n, PieceOK f (c.toRect.vtx k) (c.toRect.vtx (k + 1)) (c.toRect.lab k) := by
  intro k hk
  rw [c.n_eq] at hk
  have hl : c.toRect.lab k = c.labels.getD k 0 := by
    simp only [RectCert.lab, ICert.toRect]
    rw [hlen, Nat.mod_eq_of_lt hk]
  rw [c.vtx_eq, c.vtx_eq, hl, Nat.mod_eq_of_lt hk]
  have hc := h k hk
  unfold pieceChk at hc
  intro t ht
  rcases hb : pieceBox (c.itour.getD k (0, 0)) (c.itour.getD ((k + 1) % c.itour.length) (0, 0))
    with _ | ⟨x, y, w, hh⟩
  · rw [hb] at hc; exact absurd hc (by simp)
  · rw [hb] at hc
    exact covOK_sound _ _ (hF (c.labels.getD k 0)) _ x y w hh hc _ (seg_mem_pieceBox hb ht)

end RiemannLab.Cert
