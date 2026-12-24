import RiemannLab.Interval.Basic

/-!
# Certified complex exponential on a box

`cexpBox p m k B`: scale by `2^{-k}`, Taylor polynomial `Σ_{i≤m} x^i/i!` in box arithmetic (Horner,
outward rounding to `2^{-p}`), widen by the remainder bound of `Complex.exp_bound`
(`‖x‖^{m+1} (m+2)/((m+1)! (m+1))` for `‖x‖ ≤ 1`), then square `k` times. Since
`exp z = (exp (z/2^k))^{2^k}`, no argument reduction (and no `π`) is needed.

**Proved here (no `sorry`).** `mem_taylorBox`, `mem_cexpBox`, `mem_expQI`.
-/

namespace RiemannLab.Interval

open CB

/-- Horner steps: `acc ↦ 1 + x · acc / (j+1)` for `j = n-1, …, 0`. -/
def taylorAux (p : ℕ) (x : CB) : ℕ → CB → CB
  | 0, acc => acc
  | j + 1, acc => taylorAux p x j ((one.add ((x.mul acc).smul (1 / ((j : ℚ) + 1)))).round p)

/-- Encloses `Σ_{i≤m} x^i / i!`. -/
def taylorBox (p m : ℕ) (x : CB) : CB := taylorAux p x m one

/-- `r^{n} (n+1) / (n! n)`, the `Complex.exp_bound` remainder with `n = m + 1` terms. -/
def expRem (n : ℕ) (r : ℚ) : ℚ := r ^ n * ((n : ℚ) + 1) / ((n.factorial : ℚ) * n)

def squareN (p : ℕ) : ℕ → CB → CB
  | 0, T => T
  | k + 1, T => squareN p k ((T.mul T).round p)

/-- The certified exponential box. -/
def cexpBox (p m k : ℕ) (B : CB) : CB :=
  let x := B.smul (1 / 2 ^ k)
  squareN p k ((taylorBox p m x).widen (expRem (m + 1) x.normBound))

/-- Side condition of `mem_cexpBox`, decidable. -/
def cexpOK (k : ℕ) (B : CB) : Bool := decide ((B.smul (1 / 2 ^ k)).normBound ≤ 1)

/-- Exact (unrounded) Horner recursion mirroring `taylorAux`. -/
private noncomputable def expHornerC (x : ℂ) : ℕ → ℂ → ℂ
  | 0, a => a
  | j + 1, a => expHornerC x j (1 + (((1 / ((j : ℚ) + 1) : ℚ) : ℂ) * (x * a)))

private theorem exp_mem_taylorAux (p : ℕ) {x : ℂ} {X : CB} (hx : mem x X) :
    ∀ (j : ℕ) {a : ℂ} {A : CB}, mem a A → mem (expHornerC x j a) (taylorAux p X j A) := by
  intro j
  induction j with
  | zero => intro a A ha; exact ha
  | succ j ih =>
    intro a A ha
    exact ih (mem_round p (mem_add mem_one (mem_smul _ (mem_mul hx ha))))

/-- Exact Horner tail `Σ_{i ≤ n} x^i j! / (i+j)!`. -/
private noncomputable def expHornerH (x : ℂ) (j n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n + 1), x ^ i * (j.factorial : ℂ) / ((i + j).factorial : ℂ)

private theorem exp_hornerH_step (x : ℂ) (j n : ℕ) :
    1 + (((1 / ((j : ℚ) + 1) : ℚ) : ℂ) * (x * expHornerH x (j + 1) n)) =
      expHornerH x j (n + 1) := by
  unfold expHornerH
  rw [Finset.sum_range_succ' _ (n + 1), Finset.mul_sum, Finset.mul_sum]
  simp only [pow_zero, one_mul, zero_add]
  rw [div_self (by exact_mod_cast (Nat.factorial_ne_zero j)), add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : i + (j + 1) = i + 1 + j := by omega
  rw [h1, Nat.factorial_succ j]
  have h2 : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
  have h3 : ((i + 1 + j).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  push_cast
  field_simp
  ring

private theorem exp_hornerC_H (x : ℂ) :
    ∀ j n : ℕ, expHornerC x j (expHornerH x j n) = expHornerH x 0 (n + j) := by
  intro j
  induction j with
  | zero => intro n; rfl
  | succ j ih =>
    intro n
    show expHornerC x j _ = _
    rw [exp_hornerH_step, ih]
    congr 1
    omega

theorem mem_taylorBox (p m : ℕ) {x : ℂ} {X : CB} (hx : mem x X) :
    mem (∑ i ∈ Finset.range (m + 1), x ^ i / (i.factorial : ℂ)) (taylorBox p m X) := by
  have h1 : expHornerH x m 0 = 1 := by
    simp [expHornerH, Nat.factorial_ne_zero]
  have h2 := exp_mem_taylorAux p hx m (a := expHornerH x m 0) (A := one) (by rw [h1]; exact mem_one)
  rw [exp_hornerC_H, zero_add] at h2
  have h3 : expHornerH x 0 m = ∑ i ∈ Finset.range (m + 1), x ^ i / (i.factorial : ℂ) := by
    simp [expHornerH]
  rw [h3] at h2
  exact h2

private theorem exp_mem_squareN (p : ℕ) :
    ∀ (k : ℕ) {w : ℂ} {T : CB}, mem w T → mem (w ^ (2 ^ k)) (squareN p k T) := by
  intro k
  induction k with
  | zero => intro w T hw; simpa [squareN] using hw
  | succ k ih =>
    intro w T hw
    have := ih (mem_round p (mem_mul hw hw))
    rw [pow_succ', pow_mul, sq]
    exact this

theorem mem_cexpBox (p m k : ℕ) {z : ℂ} {B : CB} (hz : mem z B) (hok : cexpOK k B = true) :
    mem (Complex.exp z) (cexpBox p m k B) := by
  set X := B.smul (1 / 2 ^ k) with hX
  set x : ℂ := (((1 / 2 ^ k : ℚ) : ℚ) : ℂ) * z with hxdef
  have hxX : mem x X := mem_smul _ hz
  have hN : (X.normBound : ℝ) ≤ 1 := by
    have : X.normBound ≤ 1 := by simpa [cexpOK, X] using hok
    exact_mod_cast this
  have hxn : ‖x‖ ≤ (X.normBound : ℝ) := norm_le_normBound hxX
  have hx1 : ‖x‖ ≤ 1 := hxn.trans hN
  have hb := Complex.exp_bound hx1 (n := m + 1) (Nat.succ_pos m)
  have hrem : ‖Complex.exp x - ∑ i ∈ Finset.range (m + 1), x ^ i / (i.factorial : ℂ)‖ ≤
      ((expRem (m + 1) X.normBound : ℚ) : ℝ) := by
    refine hb.trans ?_
    have hpos : (0 : ℝ) ≤ (((m + 1).succ : ℕ) : ℝ) * (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹ := by
      positivity
    have hpow : ‖x‖ ^ (m + 1) ≤ (X.normBound : ℝ) ^ (m + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hxn _
    calc ‖x‖ ^ (m + 1) * ((((m + 1).succ : ℕ) : ℝ) * (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹)
        ≤ (X.normBound : ℝ) ^ (m + 1) *
            ((((m + 1).succ : ℕ) : ℝ) * (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_right hpow hpos
      _ = ((expRem (m + 1) X.normBound : ℚ) : ℝ) := by
          simp only [expRem]
          push_cast
          ring
  have hW : mem (Complex.exp x) ((taylorBox p m X).widen (expRem (m + 1) X.normBound)) :=
    mem_widen (mem_taylorBox p m hxX) hrem
  have hS := exp_mem_squareN p k hW
  have hz' : Complex.exp z = Complex.exp x ^ (2 ^ k) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [hxdef]
    push_cast
    field_simp
  rw [hz']
  exact hS

/-- Real exponential of a rational. -/
def expQI (p m k : ℕ) (q : ℚ) : QI := (cexpBox p m k (ofRat q 0)).re

theorem mem_expQI (p m k : ℕ) (q : ℚ) (hok : cexpOK k (ofRat q 0) = true) :
    QI.mem (Real.exp q) (expQI p m k q) := by
  have h := mem_cexpBox p m k (mem_ofRat q 0) hok
  have h1 := h.1
  simp only [Rat.cast_zero, zero_mul, add_zero] at h1
  rw [← Complex.ofReal_ratCast, ← Complex.ofReal_exp, Complex.ofReal_re] at h1
  exact h1

end RiemannLab.Interval
