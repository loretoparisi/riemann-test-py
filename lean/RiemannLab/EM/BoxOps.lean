import RiemannLab.Interval.Cpow

/-!
# Extra box operations for the Euler–Maclaurin evaluator (Step 4, Track 2, PR 2)

* `QI.sq` (tight square, lower end `≥ 0`), `QI.invPos` (reciprocal of a positive interval),
  `CB.normSqQI` (encloses `Complex.normSq`), `CB.inv` with the decidable side condition
  `CB.invOK` (`0 < (normSqQI A).lo`, hence `z ≠ 0`).
* `mem_cpowNegBox_real`: the existing `cpowNegBox` is sound for any positive **real** base
  `x` with `log x ∈ L` (`mem_cpowNegBox` is the case `x = n : ℕ`); used for the bases
  `n + a`, `a ∈ {1, 1/4, 3/4}`, with `log` intervals certified by `logCheck` on rationals.

**Status.** Proved (no `sorry`).
-/

namespace RiemannLab.Interval

namespace QI

/-- Square with the sign-aware lower bound. -/
def sq (I : QI) : QI :=
  if 0 ≤ I.lo then ⟨I.lo * I.lo, I.hi * I.hi⟩
  else if I.hi ≤ 0 then ⟨I.hi * I.hi, I.lo * I.lo⟩
  else ⟨0, max (I.lo * I.lo) (I.hi * I.hi)⟩

/-- `[1/hi, 1/lo]`; meaningful when `0 < lo`. -/
def invPos (I : QI) : QI := ⟨1 / I.hi, 1 / I.lo⟩

theorem mem_sq {x : ℝ} {I : QI} (hx : mem x I) : mem (x ^ 2) (sq I) := by
  obtain ⟨h1, h2⟩ := hx
  unfold sq
  split_ifs with ha hb
  · have ha' : (0 : ℝ) ≤ I.lo := by exact_mod_cast ha
    simp only [mem]; push_cast
    constructor <;> nlinarith
  · have hb' : (I.hi : ℝ) ≤ 0 := by exact_mod_cast hb
    simp only [mem]; push_cast
    constructor <;> nlinarith
  · have ha' : (I.lo : ℝ) < 0 := by exact_mod_cast (not_le.mp ha)
    have hb' : (0 : ℝ) < I.hi := by exact_mod_cast (not_le.mp hb)
    simp only [mem]; push_cast
    refine ⟨by positivity, ?_⟩
    rcases le_total 0 x with h | h
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)

theorem mem_invPos {x : ℝ} {I : QI} (hx : mem x I) (hpos : 0 < I.lo) : mem x⁻¹ (invPos I) := by
  obtain ⟨h1, h2⟩ := hx
  have hp : (0 : ℝ) < I.lo := by exact_mod_cast hpos
  have hx0 : 0 < x := lt_of_lt_of_le hp h1
  simp only [mem, invPos]; push_cast
  rw [← one_div]
  exact ⟨one_div_le_one_div_of_le hx0 h2, one_div_le_one_div_of_le hp h1⟩

end QI

namespace CB

/-- Encloses `Complex.normSq z = re² + im²`. -/
def normSqQI (A : CB) : QI := A.re.sq.add A.im.sq

/-- `z⁻¹ = conj z / normSq z`. -/
def inv (A : CB) : CB :=
  let R := A.normSqQI.invPos
  ⟨A.re.mul R, A.im.neg.mul R⟩

/-- Side condition for `mem_inv`: `normSq` bounded away from `0` on the box. -/
def invOK (A : CB) : Bool := decide (0 < A.normSqQI.lo)

theorem mem_normSqQI {z : ℂ} {A : CB} (hz : mem z A) : QI.mem (Complex.normSq z) A.normSqQI := by
  rw [Complex.normSq_apply, ← sq, ← sq]
  exact QI.mem_add (QI.mem_sq hz.1) (QI.mem_sq hz.2)

theorem mem_inv {z : ℂ} {A : CB} (hz : mem z A) (hok : invOK A = true) : mem z⁻¹ (inv A) := by
  have hpos : 0 < A.normSqQI.lo := of_decide_eq_true hok
  have hR := QI.mem_invPos (mem_normSqQI hz) hpos
  refine ⟨?_, ?_⟩
  · rw [Complex.inv_re, div_eq_mul_inv]
    exact QI.mem_mul hz.1 hR
  · rw [Complex.inv_im, div_eq_mul_inv]
    exact QI.mem_mul (QI.mem_neg hz.2) hR

theorem ne_zero_of_invOK {z : ℂ} {A : CB} (hz : mem z A) (hok : invOK A = true) : z ≠ 0 := by
  have hpos : 0 < A.normSqQI.lo := of_decide_eq_true hok
  have hp : (0 : ℝ) < A.normSqQI.lo := by exact_mod_cast hpos
  have h := (mem_normSqQI hz).1
  exact Complex.normSq_pos.mp (lt_of_lt_of_le hp h)

end CB

open CB

/-- `x^{-s} = exp(-(log x) s)` for a positive real base. -/
theorem mem_cpowNegBox_real (p m k : ℕ) {x : ℝ} (hx : 0 < x) {s : ℂ} {L : QI} {S : CB}
    (hL : L.mem (Real.log x)) (hs : mem s S) (hok : cpowOK k L S = true) :
    mem ((x : ℂ) ^ (-s)) (cpowNegBox p m k L S) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have heq : (x : ℂ) ^ (-s) = Complex.exp (-(((Real.log x : ℝ) : ℂ) * s)) := by
    rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le]
    ring_nf
  rw [heq]
  exact mem_cexpBox p m k (mem_neg (mem_mul (mem_ofReal hL) hs)) hok

end RiemannLab.Interval
