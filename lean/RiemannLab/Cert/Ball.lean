import Mathlib

/-!
# Fixed-point complex balls for kernel computation (Step 4, Track 2, PR 3)

The rational boxes of `Interval/Basic.lean` are slow under `decide +kernel` (every `ℚ` operation
normalises by a `gcd`, and one Euler–Maclaurin point evaluation took minutes). Here numbers are
Gaussian integers `GI` read at the fixed scale `D = 2^64` (`GI.val z = (re + im i) / D`), and
the only kernel operations are `Int`/`Nat` additions, multiplications and floor divisions
(GMP-accelerated). Rounding is floor division by `D`, with its error (`≤ 1/D` per coordinate)
added to the radius.

* `Bl`: a ball `{z : ‖z - c‖ ≤ r / D}` together with a validity flag `ok`; `Bl.mem z B` is
  `B.ok = true → ‖z - B.c.val‖ ≤ B.r / D`. Every operation is sound unconditionally; a side
  condition that fails only sets `ok := false`, and the final checks require `ok = true`.
* `bexp`: complex exponential (Taylor polynomial of order `m` at `z / 2^k` with the
  `Complex.exp_bound` remainder, then `k` squarings), `logOK`: certified `log` of a positive
  rational, `bcpow`: `q^{-c}` for a real `q > 0`.

**Proved here (no `sorry`).** All `mem_*` lemmas, `mem_log_of_logOK`, `mem_bcpow`.
-/

namespace RiemannLab.Cert

open Complex

/-- The fixed-point scale. -/
def D : ℕ := 2 ^ 64

theorem D_pos : (0 : ℝ) < D := by unfold D; positivity

theorem D_ne : (D : ℝ) ≠ 0 := D_pos.ne'

theorem D_natpos : 0 < D := by unfold D; positivity

/-! ### Elementary rounding facts -/

theorem natdiv_le (x d : ℕ) (hd : 0 < d) : (x : ℝ) / d ≤ ((x / d : ℕ) : ℝ) + 1 := by
  have h1 := Nat.div_add_mod x d
  have h2 := Nat.mod_lt x hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  have h3 : (x : ℝ) = d * ((x / d : ℕ) : ℝ) + ((x % d : ℕ) : ℝ) := by exact_mod_cast h1.symm
  have h4 : ((x % d : ℕ) : ℝ) < d := by exact_mod_cast h2
  nlinarith

/-- `x / D^{k+1} ≤ (⌊x / D^k⌋ + 1) / D`. -/
theorem nd (x k : ℕ) : (x : ℝ) / (D : ℝ) ^ (k + 1) ≤ (((x / D ^ k : ℕ) : ℝ) + 1) / D := by
  have hk : 0 < D ^ k := pow_pos D_natpos k
  have h := natdiv_le x (D ^ k) hk
  push_cast at h
  rw [pow_succ, ← div_div]
  exact div_le_div_of_nonneg_right h D_pos.le

theorem nd0 (x : ℕ) : (x : ℝ) / D ≤ (((x / D : ℕ) : ℝ) + 1) := by
  have := natdiv_le x D D_natpos
  exact this

theorem round_err (x : ℤ) (d : ℕ) : |(x : ℝ) / d - ((x / (d : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have h1 := Int.mul_ediv_add_emod x d
  have h2 := Int.emod_nonneg x hdz.ne'
  have h3 := Int.emod_lt_of_pos x hdz
  have e1 : (x : ℝ) = ((x % (d : ℤ) : ℤ) : ℝ) + d * ((x / (d : ℤ) : ℤ) : ℝ) := by
    have h1' : ((d * (x / (d : ℤ)) + x % (d : ℤ) : ℤ) : ℝ) = (x : ℝ) := by exact_mod_cast h1
    push_cast at h1'; linarith
  have e2 : (0 : ℝ) ≤ ((x % (d : ℤ) : ℤ) : ℝ) := by exact_mod_cast h2
  have e3 : ((x % (d : ℤ) : ℤ) : ℝ) < d := by exact_mod_cast h3
  have e4 : (x : ℝ) / d - ((x / (d : ℤ) : ℤ) : ℝ) = ((x % (d : ℤ) : ℤ) : ℝ) / d := by
    rw [e1]; field_simp; ring
  rw [e4, abs_of_nonneg (div_nonneg e2 hd'.le), div_le_one hd']
  exact e3.le

/-- Rounding error of `⌊x / d⌋ / D` against `x / (d D)`. -/
theorem round_err' (x : ℤ) (d : ℕ) :
    |(x : ℝ) / (d * D) - ((x / (d : ℤ) : ℤ) : ℝ) / D| ≤ 1 / D := by
  have h := round_err x d
  have e : (x : ℝ) / (d * D) - ((x / (d : ℤ) : ℤ) : ℝ) / D =
      ((x : ℝ) / d - ((x / (d : ℤ) : ℤ) : ℝ)) / D := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp [D_ne]
  rw [e, abs_div, abs_of_pos D_pos]
  exact div_le_div_of_nonneg_right h D_pos.le

/-! ### Gaussian integers at scale `D` -/

structure GI where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr

namespace GI

/-- The complex number `(re + im i) / D`. -/
noncomputable def val (z : GI) : ℂ := ⟨(z.re : ℝ) / D, (z.im : ℝ) / D⟩

/-- `D · ‖val z‖ ≤ nrm z`. -/
def nrm (z : GI) : ℕ := z.re.natAbs + z.im.natAbs
def add (z w : GI) : GI := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : GI) : GI := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : GI) : GI := ⟨-z.re, -z.im⟩
def zero : GI := ⟨0, 0⟩
def one : GI := ⟨D, 0⟩
def ofNat (n : ℕ) : GI := ⟨n * D, 0⟩
/-- Rounded product. -/
def mul (z w : GI) : GI :=
  ⟨(z.re * w.re - z.im * w.im) / (D : ℤ), (z.re * w.im + z.im * w.re) / (D : ℤ)⟩
/-- Rounded scaling by `n / d`. -/
def sc (n : ℤ) (d : ℕ) (z : GI) : GI := ⟨n * z.re / (d : ℤ), n * z.im / (d : ℤ)⟩

@[simp] theorem val_re (z : GI) : z.val.re = (z.re : ℝ) / D := rfl
@[simp] theorem val_im (z : GI) : z.val.im = (z.im : ℝ) / D := rfl

theorem val_add (z w : GI) : (z.add w).val = z.val + w.val := by
  apply Complex.ext <;> simp [add, add_div]
theorem val_sub (z w : GI) : (z.sub w).val = z.val - w.val := by
  apply Complex.ext <;> simp [sub, sub_div]
theorem val_neg (z : GI) : z.neg.val = -z.val := by
  apply Complex.ext <;> simp [neg, neg_div]
theorem val_zero : zero.val = 0 := by
  apply Complex.ext <;> simp [zero]
theorem val_one : one.val = 1 := by
  apply Complex.ext <;> simp [one, D_natpos.ne']
theorem val_ofNat (n : ℕ) : (ofNat n).val = n := by
  apply Complex.ext <;> simp [ofNat, mul_div_assoc, div_self D_ne]

theorem norm_val_le (z : GI) : ‖z.val‖ ≤ (z.nrm : ℝ) / D := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_eq ?_)
  simp only [val_re, val_im, nrm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs, abs_div,
    abs_of_pos D_pos, add_div]

theorem norm_mul_sub (z w : GI) : ‖z.val * w.val - (z.mul w).val‖ ≤ 2 / D := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := round_err' (z.re * w.re - z.im * w.im) D
  have h2 := round_err' (z.re * w.im + z.im * w.re) D
  have e1 : (z.val * w.val - (z.mul w).val).re =
      ((z.re * w.re - z.im * w.im : ℤ) : ℝ) / (D * D) -
        (((z.re * w.re - z.im * w.im) / (D : ℤ) : ℤ) : ℝ) / D := by
    simp only [Complex.sub_re, Complex.mul_re, val_re, val_im, mul]
    push_cast; field_simp
  have e2 : (z.val * w.val - (z.mul w).val).im =
      ((z.re * w.im + z.im * w.re : ℤ) : ℝ) / (D * D) -
        (((z.re * w.im + z.im * w.re) / (D : ℤ) : ℤ) : ℝ) / D := by
    simp only [Complex.sub_im, Complex.mul_im, val_re, val_im, mul]
    push_cast; field_simp
  rw [e1, e2]
  have : (2 : ℝ) / D = 1 / D + 1 / D := by ring
  linarith

theorem norm_sc_sub (n : ℤ) (d : ℕ) (z : GI) :
    ‖((((n : ℝ) / d : ℝ)) : ℂ) * z.val - (z.sc n d).val‖ ≤ 2 / D := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := round_err' (n * z.re) d
  have h2 := round_err' (n * z.im) d
  have e1 : (((((n : ℝ) / d : ℝ)) : ℂ) * z.val - (z.sc n d).val).re =
      ((n * z.re : ℤ) : ℝ) / (d * D) - (((n * z.re) / (d : ℤ) : ℤ) : ℝ) / D := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, val_re,
      val_im, sc, zero_mul, sub_zero]
    push_cast; ring
  have e2 : (((((n : ℝ) / d : ℝ)) : ℂ) * z.val - (z.sc n d).val).im =
      ((n * z.im : ℤ) : ℝ) / (d * D) - (((n * z.im) / (d : ℤ) : ℤ) : ℝ) / D := by
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, val_re,
      val_im, sc, zero_mul, add_zero]
    push_cast; ring
  rw [e1, e2]
  have : (2 : ℝ) / D = 1 / D + 1 / D := by ring
  linarith

end GI

/-! ### Balls -/

/-- A ball `‖z - c‖ ≤ r / D`, valid when `ok`. -/
structure Bl where
  c : GI
  r : ℕ
  ok : Bool
  deriving DecidableEq, Repr

namespace Bl

def mem (z : ℂ) (B : Bl) : Prop := B.ok = true → ‖z - B.c.val‖ ≤ (B.r : ℝ) / D

def pt (z : GI) : Bl := ⟨z, 0, true⟩
def one : Bl := pt GI.one
def add (A B : Bl) : Bl := ⟨A.c.add B.c, A.r + B.r, A.ok && B.ok⟩
def sub (A B : Bl) : Bl := ⟨A.c.sub B.c, A.r + B.r, A.ok && B.ok⟩
def neg (A : Bl) : Bl := ⟨A.c.neg, A.r, A.ok⟩
def mul (A B : Bl) : Bl :=
  ⟨A.c.mul B.c, (A.c.nrm * B.r + B.c.nrm * A.r + A.r * B.r) / D + 3, A.ok && B.ok⟩
/-- Multiplication by `n / d`. -/
def sc (n : ℤ) (d : ℕ) (A : Bl) : Bl := ⟨A.c.sc n d, n.natAbs * A.r / d + 3, A.ok⟩
def widen (A : Bl) (e : ℕ) : Bl := ⟨A.c, A.r + e, A.ok⟩
def andOk (A : Bl) (b : Bool) : Bl := ⟨A.c, A.r, A.ok && b⟩

theorem mem_pt (z : GI) : mem z.val (pt z) := by
  intro _; simp [pt]
theorem mem_one : mem 1 one := by
  have := mem_pt GI.one; rwa [GI.val_one] at this

theorem mem_add {z w : ℂ} {A B : Bl} (hz : mem z A) (hw : mem w B) : mem (z + w) (A.add B) := by
  intro hok
  simp only [add, Bool.and_eq_true] at hok
  have h1 := hz hok.1; have h2 := hw hok.2
  simp only [add, GI.val_add, Nat.cast_add, add_div]
  calc ‖z + w - (A.c.val + B.c.val)‖ = ‖(z - A.c.val) + (w - B.c.val)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)

theorem mem_sub {z w : ℂ} {A B : Bl} (hz : mem z A) (hw : mem w B) : mem (z - w) (A.sub B) := by
  intro hok
  simp only [sub, Bool.and_eq_true] at hok
  have h1 := hz hok.1; have h2 := hw hok.2
  simp only [sub, GI.val_sub, Nat.cast_add, add_div]
  calc ‖z - w - (A.c.val - B.c.val)‖ = ‖(z - A.c.val) - (w - B.c.val)‖ := by ring_nf
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 h2)

theorem mem_neg {z : ℂ} {A : Bl} (hz : mem z A) : mem (-z) A.neg := by
  intro hok
  have h1 := hz hok
  simp only [neg, GI.val_neg]
  rw [show -z - -A.c.val = -(z - A.c.val) by ring, norm_neg]
  exact h1

theorem mem_widen {z y : ℂ} {A : Bl} (hy : mem y A) {e : ℕ} (h : ‖z - y‖ ≤ (e : ℝ) / D) :
    mem z (A.widen e) := by
  intro hok
  have h1 := hy hok
  simp only [widen, Nat.cast_add, add_div]
  calc ‖z - A.c.val‖ = ‖(z - y) + (y - A.c.val)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

theorem mem_andOk {z : ℂ} {A : Bl} {b : Bool} (h : b = true → mem z A) : mem z (A.andOk b) := by
  intro hok
  simp only [andOk, Bool.and_eq_true] at hok
  exact h hok.2 hok.1

theorem norm_le_of_mem {z : ℂ} {A : Bl} (hz : mem z A) (hok : A.ok = true) :
    ‖z‖ ≤ ((A.c.nrm + A.r : ℕ) : ℝ) / D := by
  have h1 := hz hok
  have h2 := GI.norm_val_le A.c
  push_cast; rw [add_div]
  calc ‖z‖ = ‖(z - A.c.val) + A.c.val‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

theorem mem_mul {z w : ℂ} {A B : Bl} (hz : mem z A) (hw : mem w B) : mem (z * w) (A.mul B) := by
  intro hok
  simp only [mul, Bool.and_eq_true] at hok
  have h1 := hz hok.1; have h2 := hw hok.2
  have nA := GI.norm_val_le A.c; have nB := GI.norm_val_le B.c
  have hr := GI.norm_mul_sub A.c B.c
  simp only [mul]
  have key : z * w - (A.c.mul B.c).val = A.c.val * (w - B.c.val) + B.c.val * (z - A.c.val) +
      (z - A.c.val) * (w - B.c.val) + (A.c.val * B.c.val - (A.c.mul B.c).val) := by ring
  rw [key]
  have t1 : ‖A.c.val * (w - B.c.val)‖ ≤ (A.c.nrm : ℝ) / D * ((B.r : ℝ) / D) := by
    rw [norm_mul]; exact mul_le_mul nA h2 (norm_nonneg _) (by positivity)
  have t2 : ‖B.c.val * (z - A.c.val)‖ ≤ (B.c.nrm : ℝ) / D * ((A.r : ℝ) / D) := by
    rw [norm_mul]; exact mul_le_mul nB h1 (norm_nonneg _) (by positivity)
  have t3 : ‖(z - A.c.val) * (w - B.c.val)‖ ≤ (A.r : ℝ) / D * ((B.r : ℝ) / D) := by
    rw [norm_mul]; exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hfl := nd (A.c.nrm * B.r + B.c.nrm * A.r + A.r * B.r) 1
  rw [pow_one] at hfl
  push_cast at hfl ⊢
  have e : ((A.c.nrm : ℝ) * B.r + B.c.nrm * A.r + A.r * B.r) / (D : ℝ) ^ 2 =
      (A.c.nrm : ℝ) / D * ((B.r : ℝ) / D) + (B.c.nrm : ℝ) / D * ((A.r : ℝ) / D) +
        (A.r : ℝ) / D * ((B.r : ℝ) / D) := by field_simp
  have n4 : ‖A.c.val * (w - B.c.val) + B.c.val * (z - A.c.val) +
      (z - A.c.val) * (w - B.c.val) + (A.c.val * B.c.val - (A.c.mul B.c).val)‖ ≤
      ‖A.c.val * (w - B.c.val)‖ + ‖B.c.val * (z - A.c.val)‖ +
      ‖(z - A.c.val) * (w - B.c.val)‖ + ‖A.c.val * B.c.val - (A.c.mul B.c).val‖ := norm_add₄_le
  have : ((((A.c.nrm * B.r + B.c.nrm * A.r + A.r * B.r) / D : ℕ) : ℝ) + 3) / D =
      ((((A.c.nrm * B.r + B.c.nrm * A.r + A.r * B.r) / D : ℕ) : ℝ) + 1) / D + 2 / D := by ring
  rw [this]
  linarith

theorem mem_sc (n : ℤ) (d : ℕ) {z : ℂ} {A : Bl} (hz : mem z A) :
    mem ((((n : ℝ) / d : ℝ) : ℂ) * z) (A.sc n d) := by
  intro hok
  have h1 := hz hok
  have hr := GI.norm_sc_sub n d A.c
  simp only [sc]
  have key : (((n : ℝ) / d : ℝ) : ℂ) * z - (A.c.sc n d).val =
      (((n : ℝ) / d : ℝ) : ℂ) * (z - A.c.val) + ((((n : ℝ) / d : ℝ) : ℂ) * A.c.val -
        (A.c.sc n d).val) := by ring
  rw [key]
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖(((n : ℝ) / d : ℝ) : ℂ) * (z - A.c.val)‖ ≤
      (((n.natAbs * A.r / d : ℕ) : ℝ) + 1) / D := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; simp
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hfl := natdiv_le (n.natAbs * A.r) d hd
    rw [abs_div, Nat.abs_cast]
    have hn : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hn]
    calc (n.natAbs : ℝ) / d * ‖z - A.c.val‖ ≤ (n.natAbs : ℝ) / d * ((A.r : ℝ) / D) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((n.natAbs * A.r : ℕ) : ℝ) / d / D := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right hfl D_pos.le
  have : ((((n.natAbs * A.r / d : ℕ) : ℝ) + 3) / D) =
      (((n.natAbs * A.r / d : ℕ) : ℝ) + 1) / D + 2 / D := by ring
  simp only [Nat.cast_add, Nat.cast_ofNat]
  rw [this]
  linarith

/-! ### Exponential -/

/-- Horner steps `acc ↦ 1 + x · acc / (j + 1)`. -/
def taylor (x : Bl) : ℕ → Bl → Bl
  | 0, acc => acc
  | j + 1, acc => taylor x j (one.add ((x.mul acc).sc 1 (j + 1)))

/-- `D ·` the `Complex.exp_bound` remainder `X^{m+1} (m+2) / ((m+1)! (m+1))` at `‖x‖ ≤ X / D`. -/
def expRemN (m X : ℕ) : ℕ := X ^ (m + 1) * (m + 2) / (D ^ m * ((m + 1).factorial * (m + 1))) + 1

def sqr : ℕ → Bl → Bl
  | 0, T => T
  | k + 1, T => sqr k (T.mul T)

/-- Certified `exp` on a ball. -/
def bexp (m k : ℕ) (A : Bl) : Bl :=
  sqr k (((taylor (A.sc 1 (2 ^ k)) m one).widen
    (expRemN m ((A.sc 1 (2 ^ k)).c.nrm + (A.sc 1 (2 ^ k)).r))).andOk
      ((A.sc 1 (2 ^ k)).ok && decide ((A.sc 1 (2 ^ k)).c.nrm + (A.sc 1 (2 ^ k)).r ≤ D)))

private noncomputable def hornerC (x : ℂ) : ℕ → ℂ → ℂ
  | 0, a => a
  | j + 1, a => hornerC x j (1 + ((((1 : ℤ) : ℝ) / ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (x * a))

private theorem mem_taylor {x : ℂ} {X : Bl} (hx : mem x X) :
    ∀ (j : ℕ) {a : ℂ} {A : Bl}, mem a A → mem (hornerC x j a) (taylor X j A) := by
  intro j
  induction j with
  | zero => intro a A ha; exact ha
  | succ j ih =>
    intro a A ha
    exact ih (mem_add mem_one (mem_sc 1 (j + 1) (mem_mul hx ha)))

private noncomputable def hornerH (x : ℂ) (j n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n + 1), x ^ i * (j.factorial : ℂ) / ((i + j).factorial : ℂ)

private theorem hornerH_step (x : ℂ) (j n : ℕ) :
    1 + ((((1 : ℤ) : ℝ) / ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * (x * hornerH x (j + 1) n) =
      hornerH x j (n + 1) := by
  unfold hornerH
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

private theorem hornerC_H (x : ℂ) :
    ∀ j n : ℕ, hornerC x j (hornerH x j n) = hornerH x 0 (n + j) := by
  intro j
  induction j with
  | zero => intro n; rfl
  | succ j ih =>
    intro n
    show hornerC x j _ = _
    rw [hornerH_step, ih]
    congr 1
    omega

theorem mem_taylorPoly (m : ℕ) {x : ℂ} {X : Bl} (hx : mem x X) :
    mem (∑ i ∈ Finset.range (m + 1), x ^ i / (i.factorial : ℂ)) (taylor X m one) := by
  have h1 : hornerH x m 0 = 1 := by
    simp [hornerH, Nat.factorial_ne_zero]
  have h2 := mem_taylor hx m (a := hornerH x m 0) (A := one) (by rw [h1]; exact mem_one)
  rw [hornerC_H, zero_add] at h2
  have h3 : hornerH x 0 m = ∑ i ∈ Finset.range (m + 1), x ^ i / (i.factorial : ℂ) := by
    simp [hornerH]
  rw [h3] at h2
  exact h2

private theorem mem_sqr : ∀ (k : ℕ) {w : ℂ} {T : Bl}, mem w T → mem (w ^ (2 ^ k)) (sqr k T) := by
  intro k
  induction k with
  | zero => intro w T hw; simpa [sqr] using hw
  | succ k ih =>
    intro w T hw
    have := ih (mem_mul hw hw)
    rw [pow_succ', pow_mul, sq]
    exact this

theorem expRem_le (m X : ℕ) {x : ℂ} (hx : ‖x‖ ≤ (X : ℝ) / D) :
    ‖x‖ ^ (m + 1) * (((m + 1).succ : ℕ) * (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹) ≤
      (expRemN m X : ℝ) / D := by
  have hF : 0 < D ^ m * ((m + 1).factorial * (m + 1)) :=
    Nat.mul_pos (pow_pos D_natpos m) (Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos m))
  have hfl := natdiv_le (X ^ (m + 1) * (m + 2)) (D ^ m * ((m + 1).factorial * (m + 1))) hF
  have hpow : ‖x‖ ^ (m + 1) ≤ ((X : ℝ) / D) ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg _) hx _
  have hpos : (0 : ℝ) ≤ (((m + 1).succ : ℕ) : ℝ) * (((m + 1).factorial : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹ := by
    positivity
  refine (mul_le_mul_of_nonneg_right hpow hpos).trans ?_
  unfold expRemN
  push_cast at hfl ⊢
  have hf0 : (0 : ℝ) < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have e : ((X : ℝ) / D) ^ (m + 1) * (((m : ℝ) + 1 + 1) * (((m + 1).factorial : ℝ) * ((m : ℝ) + 1))⁻¹) =
      (X : ℝ) ^ (m + 1) * ((m : ℝ) + 2) / ((D : ℝ) ^ m * (((m + 1).factorial : ℝ) * ((m : ℝ) + 1))) / D := by
    field_simp [D_ne]
    ring
  rw [e]
  exact div_le_div_of_nonneg_right hfl D_pos.le

theorem mem_bexp (m k : ℕ) {z : ℂ} {A : Bl} (hz : mem z A) : mem (Complex.exp z) (bexp m k A) := by
  set X := A.sc 1 (2 ^ k) with hX
  set x : ℂ := ((((1 : ℤ) : ℝ) / ((2 ^ k : ℕ) : ℝ) : ℝ) : ℂ) * z with hxdef
  have hxX : mem x X := mem_sc 1 (2 ^ k) hz
  have hW : mem (Complex.exp x) (((taylor X m one).widen (expRemN m (X.c.nrm + X.r))).andOk
      (X.ok && decide (X.c.nrm + X.r ≤ D))) := by
    refine mem_andOk fun hb => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hokX, hb'⟩ := hb
    have hxn : ‖x‖ ≤ ((X.c.nrm + X.r : ℕ) : ℝ) / D := norm_le_of_mem hxX hokX
    have hx1 : ‖x‖ ≤ 1 := by
      refine hxn.trans ?_
      rw [div_le_one D_pos]; exact_mod_cast hb'
    have hb2 := Complex.exp_bound hx1 (n := m + 1) (Nat.succ_pos m)
    exact mem_widen (mem_taylorPoly m hxX) (hb2.trans (expRem_le m _ hxn))
  have hS := mem_sqr k hW
  have hz' : Complex.exp z = Complex.exp x ^ (2 ^ k) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    rw [hxdef]
    push_cast
    field_simp
  rw [hz']
  exact hS


/-! ### Logarithms of positive rationals and real powers -/

/-- `L` (real centre, radius `L.r`) contains `log (num / den)`: checked by
`exp ((c - r)/D) ≤ num/den ≤ exp ((c + r)/D)` with `bexp`. -/
def logOK (m k : ℕ) (num den : ℕ) (L : Bl) : Bool :=
  L.ok && decide (L.c.im = 0) && decide (0 < num) && decide (0 < den) &&
    (bexp m k (pt ⟨L.c.re - L.r, 0⟩)).ok && (bexp m k (pt ⟨L.c.re + L.r, 0⟩)).ok &&
    decide (((bexp m k (pt ⟨L.c.re - L.r, 0⟩)).c.re + (bexp m k (pt ⟨L.c.re - L.r, 0⟩)).r) * den
      ≤ (num : ℤ) * D) &&
    decide ((num : ℤ) * D ≤
      ((bexp m k (pt ⟨L.c.re + L.r, 0⟩)).c.re - (bexp m k (pt ⟨L.c.re + L.r, 0⟩)).r) * den)

private theorem re_bounds_of_mem {x : ℝ} {B : Bl} (h : mem (Complex.exp (x : ℂ)) B)
    (hok : B.ok = true) :
    (B.c.re : ℝ) / D - (B.r : ℝ) / D ≤ Real.exp x ∧ Real.exp x ≤ (B.c.re : ℝ) / D + (B.r : ℝ) / D := by
  have h1 := h hok
  have h2 := (Complex.abs_re_le_norm _).trans h1
  rw [Complex.sub_re, ← Complex.ofReal_exp, Complex.ofReal_re, GI.val_re] at h2
  constructor <;> linarith [(abs_le.mp h2).1, (abs_le.mp h2).2]

private theorem val_real (x : ℤ) : (GI.val ⟨x, 0⟩) = (((x : ℝ) / D : ℝ) : ℂ) := by
  apply Complex.ext <;> simp

theorem mem_log_of_logOK {m k num den : ℕ} {L : Bl} (h : logOK m k num den L = true) :
    mem ((Real.log ((num : ℝ) / den) : ℝ) : ℂ) L := by
  simp only [logOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hok, him⟩, hnum⟩, hden⟩, hok1⟩, hok2⟩, hlo⟩, hhi⟩ := h
  intro _
  set lo : ℝ := ((L.c.re - L.r : ℤ) : ℝ) / D
  set hi : ℝ := ((L.c.re + L.r : ℤ) : ℝ) / D
  have m1 := mem_bexp m k (mem_pt (⟨L.c.re - L.r, 0⟩ : GI))
  have m2 := mem_bexp m k (mem_pt (⟨L.c.re + L.r, 0⟩ : GI))
  rw [val_real] at m1 m2
  have b1 := re_bounds_of_mem m1 hok1
  have b2 := re_bounds_of_mem m2 hok2
  have hden' : (0 : ℝ) < den := by exact_mod_cast hden
  have hnum' : (0 : ℝ) < num := by exact_mod_cast hnum
  have hq : (0 : ℝ) < (num : ℝ) / den := div_pos hnum' hden'
  have hlo' : (((bexp m k (pt ⟨L.c.re - L.r, 0⟩)).c.re + (bexp m k (pt ⟨L.c.re - L.r, 0⟩)).r : ℤ)
      : ℝ) * den ≤ (num : ℝ) * D := by exact_mod_cast hlo
  have hhi' : (num : ℝ) * D ≤ (((bexp m k (pt ⟨L.c.re + L.r, 0⟩)).c.re -
      (bexp m k (pt ⟨L.c.re + L.r, 0⟩)).r : ℤ) : ℝ) * den := by exact_mod_cast hhi
  push_cast at hlo' hhi'
  have e1 : Real.exp lo ≤ (num : ℝ) / den := by
    rw [le_div_iff₀ hden']
    have := b1.2
    have h3 : ((((bexp m k (pt ⟨L.c.re - L.r, 0⟩)).c.re : ℝ) / D +
        ((bexp m k (pt ⟨L.c.re - L.r, 0⟩)).r : ℝ) / D)) * den ≤ num := by
      rw [← add_div, div_mul_eq_mul_div, div_le_iff₀ D_pos]; linarith
    nlinarith
  have e2 : (num : ℝ) / den ≤ Real.exp hi := by
    rw [div_le_iff₀ hden']
    have := b2.1
    have h3 : (num : ℝ) ≤ ((((bexp m k (pt ⟨L.c.re + L.r, 0⟩)).c.re : ℝ) / D -
        ((bexp m k (pt ⟨L.c.re + L.r, 0⟩)).r : ℝ) / D)) * den := by
      rw [← sub_div, div_mul_eq_mul_div, le_div_iff₀ D_pos]; linarith
    nlinarith
  have l1 : lo ≤ Real.log ((num : ℝ) / den) := by
    rw [← Real.log_exp lo]; exact Real.log_le_log (Real.exp_pos _) e1
  have l2 : Real.log ((num : ℝ) / den) ≤ hi := by
    rw [← Real.log_exp hi]; exact Real.log_le_log hq e2
  have hc : L.c.val = (((L.c.re : ℝ) / D : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  simp only [lo, hi] at l1 l2
  push_cast at l1 l2
  constructor
  · have : ((L.c.re : ℝ) - L.r) / D = (L.c.re : ℝ) / D - (L.r : ℝ) / D := sub_div _ _ _
    linarith
  · have : ((L.c.re : ℝ) + L.r) / D = (L.c.re : ℝ) / D + (L.r : ℝ) / D := add_div _ _ _
    linarith

/-- `q^{-c} = exp (-(log q) c)`, given `L ∋ log q`. -/
def bcpow (m k : ℕ) (L : Bl) (c : GI) : Bl := bexp m k (L.mul (pt c)).neg

theorem cpow_neg_eq {q : ℝ} (hq : 0 < q) (s : ℂ) :
    (q : ℂ) ^ (-s) = Complex.exp (-(((Real.log q : ℝ) : ℂ) * s)) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq0, ← Complex.ofReal_log hq.le]
  ring_nf

theorem mem_bcpow (m k : ℕ) {q : ℝ} (hq : 0 < q) {L : Bl} (hL : mem ((Real.log q : ℝ) : ℂ) L)
    (c : GI) : mem ((q : ℂ) ^ (-c.val)) (bcpow m k L c) := by
  rw [cpow_neg_eq hq]
  exact mem_bexp m k (mem_neg (mem_mul hL (mem_pt c)))

end Bl

end RiemannLab.Cert
