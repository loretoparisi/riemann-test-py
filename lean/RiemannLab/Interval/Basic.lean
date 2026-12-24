import Mathlib

/-!
# Verified rational interval arithmetic (Step 4, Track 2)

Closed rational intervals `QI` and complex boxes `CB` with computable operations (evaluated by the
kernel with `decide +kernel`, no `native_decide`) and soundness lemmas: if the inputs lie in the
boxes, the exact result lies in the output box. `round p` rounds outward to denominator `2^p` to keep
the rationals small.

**Proved here (no `sorry`).** The `mem_*` lemmas.
-/

namespace RiemannLab.Interval

/-- A closed rational interval `[lo, hi]`. -/
structure QI where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace QI

/-- `x ∈ [lo, hi]`. -/
def mem (x : ℝ) (I : QI) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def ofRat (q : ℚ) : QI := ⟨q, q⟩
def add (I J : QI) : QI := ⟨I.lo + J.lo, I.hi + J.hi⟩
def neg (I : QI) : QI := ⟨-I.hi, -I.lo⟩
def sub (I J : QI) : QI := I.add J.neg
def mul (I J : QI) : QI :=
  let a := I.lo * J.lo
  let b := I.lo * J.hi
  let c := I.hi * J.lo
  let d := I.hi * J.hi
  ⟨min (min a b) (min c d), max (max a b) (max c d)⟩
/-- Multiplication by a rational constant. -/
def smul (q : ℚ) (I : QI) : QI := if 0 ≤ q then ⟨q * I.lo, q * I.hi⟩ else ⟨q * I.hi, q * I.lo⟩
def widen (e : ℚ) (I : QI) : QI := ⟨I.lo - e, I.hi + e⟩
/-- Outward rounding to denominator `2^p`. -/
def round (p : ℕ) (I : QI) : QI :=
  ⟨((I.lo * 2 ^ p).floor : ℚ) / 2 ^ p, ((I.hi * 2 ^ p).ceil : ℚ) / 2 ^ p⟩
/-- An upper bound for `|x|` on the interval. -/
def absBound (I : QI) : ℚ := max |I.lo| |I.hi|

private theorem basicAux_mul_between {a b x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right h1 hy),
      le_trans (mul_le_mul_of_nonneg_right h2 hy) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right h2 hy),
      le_trans (mul_le_mul_of_nonpos_right h1 hy) (le_max_left _ _)⟩

private theorem basicAux_mul_between' {c d x y : ℝ} (h1 : c ≤ y) (h2 : y ≤ d) :
    min (x * c) (x * d) ≤ x * y ∧ x * y ≤ max (x * c) (x * d) := by
  have := basicAux_mul_between (y := x) h1 h2
  simp only [mul_comm _ x] at this
  exact this

theorem mem_ofRat (q : ℚ) : mem (q : ℝ) (ofRat q) := by
  exact ⟨le_rfl, le_rfl⟩
theorem mem_add {x y : ℝ} {I J : QI} (hx : mem x I) (hy : mem y J) : mem (x + y) (add I J) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  simp only [mem, add]; push_cast; constructor <;> linarith
theorem mem_neg {x : ℝ} {I : QI} (hx : mem x I) : mem (-x) (neg I) := by
  obtain ⟨h1, h2⟩ := hx
  simp only [mem, neg]; push_cast; constructor <;> linarith
theorem mem_sub {x y : ℝ} {I J : QI} (hx : mem x I) (hy : mem y J) : mem (x - y) (sub I J) := by
  rw [sub_eq_add_neg]; exact mem_add hx (mem_neg hy)
theorem mem_mul {x y : ℝ} {I J : QI} (hx : mem x I) (hy : mem y J) : mem (x * y) (mul I J) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  simp only [mem, mul]; push_cast
  obtain ⟨l1, u1⟩ := basicAux_mul_between (y := y) h1 h2
  obtain ⟨l2, u2⟩ := basicAux_mul_between' (x := (I.lo : ℝ)) h3 h4
  obtain ⟨l3, u3⟩ := basicAux_mul_between' (x := (I.hi : ℝ)) h3 h4
  constructor
  · rcases min_le_iff.mp l1 with h | h
    · exact le_trans (min_le_left _ _) (le_trans l2 h)
    · exact le_trans (min_le_right _ _) (le_trans l3 h)
  · rcases le_max_iff.mp u1 with h | h
    · exact le_trans (le_trans h u2) (le_max_left _ _)
    · exact le_trans (le_trans h u3) (le_max_right _ _)
theorem mem_smul (q : ℚ) {x : ℝ} {I : QI} (hx : mem x I) : mem ((q : ℝ) * x) (smul q I) := by
  obtain ⟨h1, h2⟩ := hx
  unfold smul
  split_ifs with hq
  · have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
    simp only [mem]; push_cast
    exact ⟨mul_le_mul_of_nonneg_left h1 hq', mul_le_mul_of_nonneg_left h2 hq'⟩
  · have hq' : (q : ℝ) ≤ 0 := by exact_mod_cast (le_of_lt (not_le.mp hq))
    simp only [mem]; push_cast
    exact ⟨mul_le_mul_of_nonpos_left h2 hq', mul_le_mul_of_nonpos_left h1 hq'⟩
theorem mem_widen {x y : ℝ} {e : ℚ} {I : QI} (hy : mem y I) (h : |x - y| ≤ (e : ℝ)) :
    mem x (widen e I) := by
  obtain ⟨h1, h2⟩ := hy
  have := abs_le.mp h
  simp only [mem, widen]; push_cast; constructor <;> linarith [this.1, this.2]
theorem mem_round (p : ℕ) {x : ℝ} {I : QI} (hx : mem x I) : mem x (round p I) := by
  obtain ⟨h1, h2⟩ := hx
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  simp only [mem, round]; push_cast
  constructor
  · rw [div_le_iff₀ hp]
    have h := Rat.floor_le (I.lo * 2 ^ p)
    have h' : (((I.lo * 2 ^ p).floor : ℚ) : ℝ) ≤ ((I.lo * 2 ^ p : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    nlinarith
  · rw [le_div_iff₀ hp]
    have h := Rat.le_ceil (x := I.hi * 2 ^ p)
    have h' : ((I.hi * 2 ^ p : ℚ) : ℝ) ≤ (((I.hi * 2 ^ p).ceil : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    nlinarith
theorem abs_le_absBound {x : ℝ} {I : QI} (hx : mem x I) : |x| ≤ (absBound I : ℝ) := by
  obtain ⟨h1, h2⟩ := hx
  simp only [absBound]; push_cast
  rw [abs_le]
  constructor
  · have := neg_abs_le (I.lo : ℝ)
    have := le_max_left |(I.lo : ℝ)| |(I.hi : ℝ)|
    linarith
  · have := le_abs_self (I.hi : ℝ)
    have := le_max_right |(I.lo : ℝ)| |(I.hi : ℝ)|
    linarith

end QI

/-- A complex box: real and imaginary parts in rational intervals. -/
structure CB where
  re : QI
  im : QI
  deriving DecidableEq, Repr

namespace CB

def mem (z : ℂ) (B : CB) : Prop := B.re.mem z.re ∧ B.im.mem z.im

def ofRat (a b : ℚ) : CB := ⟨QI.ofRat a, QI.ofRat b⟩
def one : CB := ofRat 1 0
def ofReal (I : QI) : CB := ⟨I, QI.ofRat 0⟩
def add (A B : CB) : CB := ⟨A.re.add B.re, A.im.add B.im⟩
def neg (A : CB) : CB := ⟨A.re.neg, A.im.neg⟩
def sub (A B : CB) : CB := ⟨A.re.sub B.re, A.im.sub B.im⟩
def mul (A B : CB) : CB := ⟨(A.re.mul B.re).sub (A.im.mul B.im), (A.re.mul B.im).add (A.im.mul B.re)⟩
def smul (q : ℚ) (A : CB) : CB := ⟨A.re.smul q, A.im.smul q⟩
def widen (e : ℚ) (A : CB) : CB := ⟨A.re.widen e, A.im.widen e⟩
def round (p : ℕ) (A : CB) : CB := ⟨A.re.round p, A.im.round p⟩
/-- An upper bound for `‖z‖` on the box (`‖z‖ ≤ |re z| + |im z|`). -/
def normBound (A : CB) : ℚ := A.re.absBound + A.im.absBound
/-- The box lies within `e` of `w` in each coordinate. -/
def within (A : CB) (w : CB) (e : ℚ) : Bool :=
  decide (w.re.lo - e ≤ A.re.lo ∧ A.re.hi ≤ w.re.hi + e ∧ w.im.lo - e ≤ A.im.lo ∧ A.im.hi ≤ w.im.hi + e)

theorem mem_ofRat (a b : ℚ) : mem ((a : ℂ) + (b : ℂ) * Complex.I) (ofRat a b) := by
  simp only [mem, ofRat]
  refine ⟨?_, ?_⟩ <;> simp [QI.mem, QI.ofRat]
theorem mem_one : mem 1 one := by
  have := mem_ofRat 1 0
  simpa [one] using this
theorem mem_ofReal {x : ℝ} {I : QI} (hx : I.mem x) : mem (x : ℂ) (ofReal I) := by
  refine ⟨by simpa [ofReal] using hx, ?_⟩
  simpa [ofReal] using QI.mem_ofRat 0
theorem mem_add {z w : ℂ} {A B : CB} (hz : mem z A) (hw : mem w B) : mem (z + w) (add A B) := by
  exact ⟨QI.mem_add hz.1 hw.1, QI.mem_add hz.2 hw.2⟩
theorem mem_neg {z : ℂ} {A : CB} (hz : mem z A) : mem (-z) (neg A) := by
  exact ⟨QI.mem_neg hz.1, QI.mem_neg hz.2⟩
theorem mem_sub {z w : ℂ} {A B : CB} (hz : mem z A) (hw : mem w B) : mem (z - w) (sub A B) := by
  exact ⟨QI.mem_sub hz.1 hw.1, QI.mem_sub hz.2 hw.2⟩
theorem mem_mul {z w : ℂ} {A B : CB} (hz : mem z A) (hw : mem w B) : mem (z * w) (mul A B) := by
  refine ⟨?_, ?_⟩
  · rw [Complex.mul_re]
    exact QI.mem_sub (QI.mem_mul hz.1 hw.1) (QI.mem_mul hz.2 hw.2)
  · rw [Complex.mul_im]
    exact QI.mem_add (QI.mem_mul hz.1 hw.2) (QI.mem_mul hz.2 hw.1)
theorem mem_smul (q : ℚ) {z : ℂ} {A : CB} (hz : mem z A) : mem ((q : ℂ) * z) (smul q A) := by
  refine ⟨?_, ?_⟩
  · have h : ((q : ℂ) * z).re = (q : ℝ) * z.re := by simp
    rw [h]; exact QI.mem_smul q hz.1
  · have h : ((q : ℂ) * z).im = (q : ℝ) * z.im := by simp
    rw [h]; exact QI.mem_smul q hz.2
theorem mem_widen {z w : ℂ} {e : ℚ} {A : CB} (hw : mem w A) (h : ‖z - w‖ ≤ (e : ℝ)) :
    mem z (widen e A) := by
  refine ⟨QI.mem_widen hw.1 ?_, QI.mem_widen hw.2 ?_⟩
  · rw [← Complex.sub_re]; exact le_trans (Complex.abs_re_le_norm _) h
  · rw [← Complex.sub_im]; exact le_trans (Complex.abs_im_le_norm _) h
theorem mem_round (p : ℕ) {z : ℂ} {A : CB} (hz : mem z A) : mem z (round p A) := by
  exact ⟨QI.mem_round p hz.1, QI.mem_round p hz.2⟩
theorem norm_le_normBound {z : ℂ} {A : CB} (hz : mem z A) : ‖z‖ ≤ (normBound A : ℝ) := by
  simp only [normBound]; push_cast
  exact le_trans (Complex.norm_le_abs_re_add_abs_im z)
    (add_le_add (QI.abs_le_absBound hz.1) (QI.abs_le_absBound hz.2))
/-- If `z ∈ A` and `A` is within `e` of the point box `w = ofRat a b`, then `‖z - (a + b i)‖ ≤ 2e`. -/
theorem norm_sub_le_of_within {z : ℂ} {A : CB} {a b e : ℚ} (hz : mem z A)
    (h : within A (ofRat a b) e = true) :
    ‖z - ((a : ℂ) + (b : ℂ) * Complex.I)‖ ≤ 2 * (e : ℝ) := by
  have h := of_decide_eq_true h
  simp only [ofRat, QI.ofRat] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨⟨r1, r2⟩, ⟨i1, i2⟩⟩ := hz
  have e1 : ((A.re.lo : ℚ) : ℝ) ≥ (a : ℝ) - e := by exact_mod_cast h1
  have e2 : ((A.re.hi : ℚ) : ℝ) ≤ (a : ℝ) + e := by exact_mod_cast h2
  have e3 : ((A.im.lo : ℚ) : ℝ) ≥ (b : ℝ) - e := by exact_mod_cast h3
  have e4 : ((A.im.hi : ℚ) : ℝ) ≤ (b : ℝ) + e := by exact_mod_cast h4
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  have hre : (z - ((a : ℂ) + (b : ℂ) * Complex.I)).re = z.re - a := by simp
  have him : (z - ((a : ℂ) + (b : ℂ) * Complex.I)).im = z.im - b := by simp
  rw [hre, him]
  have k1 : |z.re - a| ≤ e := abs_le.mpr ⟨by linarith, by linarith⟩
  have k2 : |z.im - b| ≤ e := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

end CB

end RiemannLab.Interval
