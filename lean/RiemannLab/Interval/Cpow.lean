import RiemannLab.Interval.Exp

/-!
# Certified logarithms of rationals and `n^{-s}`

`logCheck p m k q lo hi`: `exp lo ≤ q ≤ exp hi` checked with `expQI`, so `log q ∈ [lo, hi]`
(the rational guesses `lo, hi` are untrusted). `cpowNegBox`: `n^{-s} = exp(-(log n) s)` on a box.

**Proved here (no `sorry`).** `log_mem_of_logCheck`, `mem_cpowNegBox`.
-/

namespace RiemannLab.Interval

open CB

def logCheck (p m k : ℕ) (q lo hi : ℚ) : Bool :=
  cexpOK k (ofRat lo 0) && cexpOK k (ofRat hi 0) && decide (0 < q) &&
    decide ((expQI p m k lo).hi ≤ q) && decide (q ≤ (expQI p m k hi).lo)

theorem log_mem_of_logCheck {p m k : ℕ} {q lo hi : ℚ} (h : logCheck p m k q lo hi = true) :
    QI.mem (Real.log q) ⟨lo, hi⟩ := by
  simp only [logCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, hq⟩, hlo⟩, hhi⟩ := h
  have e1 := (mem_expQI p m k lo h1).2
  have e2 := (mem_expQI p m k hi h2).1
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hlo' : ((expQI p m k lo).hi : ℝ) ≤ q := by exact_mod_cast hlo
  have hhi' : (q : ℝ) ≤ (expQI p m k hi).lo := by exact_mod_cast hhi
  constructor
  · show (lo : ℝ) ≤ Real.log q
    rw [← Real.log_exp (lo : ℝ)]
    exact Real.log_le_log (Real.exp_pos _) (e1.trans hlo')
  · show Real.log q ≤ (hi : ℝ)
    rw [← Real.log_exp (hi : ℝ)]
    exact Real.log_le_log hq' (hhi'.trans e2)

/-- `exp(-(L · S))` for `L ∋ log n`, `S ∋ s`. -/
def cpowNegBox (p m k : ℕ) (L : QI) (S : CB) : CB := cexpBox p m k ((ofReal L).mul S).neg

def cpowOK (k : ℕ) (L : QI) (S : CB) : Bool := cexpOK k ((ofReal L).mul S).neg

theorem mem_cpowNegBox (p m k : ℕ) {n : ℕ} (hn : 0 < n) {s : ℂ} {L : QI} {S : CB}
    (hL : L.mem (Real.log n)) (hs : mem s S) (hok : cpowOK k L S = true) :
    mem ((n : ℂ) ^ (-s)) (cpowNegBox p m k L S) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
  have heq : (n : ℂ) ^ (-s) = Complex.exp (-(((Real.log n : ℝ) : ℂ) * s)) := by
    rw [Complex.cpow_def_of_ne_zero hn0, hlog]
    ring_nf
  rw [heq]
  exact mem_cexpBox p m k (mem_neg (mem_mul (mem_ofReal hL) hs)) hok

end RiemannLab.Interval
