import RiemannLab.Cert.Ball

/-!
# First-order Taylor models on a disc, rectangles and cover trees (Step 4, Track 2, PR 3)

A Taylor model `T = (a, b, e, ok)` describes a value `z` at the offset `δ = s - c` (with
`‖δ‖ ≤ R / D`, `R` fixed for one leaf) by `‖z - a - b δ‖ ≤ e / D`. Arithmetic on models keeps the
linear part exact (up to rounding) and puts all second-order terms into `e`, so the enclosure of
an analytic function over a disc of radius `ρ` has width `≈ |f'| ρ + O(ρ²)` instead of the
`Σ |terms'| ρ` (times a wrapping factor) of naive box arithmetic. A model is non-vanishing on the
disc when `‖a‖ > ‖b‖ ρ + e` (`ne_zero_of_nz`).

* `TM.cpow R L W`: the model of `q^{-s} = q^{-c} exp(-(log q) δ)` from `W ∋ q^{-c}`, `L ∋ log q`
  (`Complex.norm_exp_sub_one_sub_id_le`).
* `rectC`, `rectR`: centre and radius of a rectangle `[x, x+w] × [y, y+h]` (D-units),
  `norm_sub_rectC_le`.
* `Cov`, `covOK`: binary subdivision trees with a leaf test; `covOK_sound` (the leaves cover the
  root rectangle by construction, so no separate completeness check is needed).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex

structure TM where
  a : GI
  b : GI
  e : ℕ
  ok : Bool
  deriving Repr

namespace TM

/-- `z = a + b δ + E` with `‖E‖ ≤ e / D` (when `ok`). -/
def mem (δ z : ℂ) (T : TM) : Prop :=
  T.ok = true → ‖z - T.a.val - T.b.val * δ‖ ≤ (T.e : ℝ) / D

def zero : TM := ⟨GI.zero, GI.zero, 0, true⟩
def const (B : Bl) : TM := ⟨B.c, GI.zero, B.r, B.ok⟩
/-- The variable `s = c + δ`. -/
def var (c : GI) : TM := ⟨c, GI.one, 0, true⟩
def add (S T : TM) : TM := ⟨S.a.add T.a, S.b.add T.b, S.e + T.e, S.ok && T.ok⟩
def sub (S T : TM) : TM := ⟨S.a.sub T.a, S.b.sub T.b, S.e + T.e, S.ok && T.ok⟩
def neg (T : TM) : TM := ⟨T.a.neg, T.b.neg, T.e, T.ok⟩
def mul (R : ℕ) (S T : TM) : TM :=
  ⟨S.a.mul T.a, (S.a.mul T.b).add (T.a.mul S.b),
    4 * R / D + S.b.nrm * T.b.nrm * R * R / D ^ 3 + (S.a.nrm * D + S.b.nrm * R) * T.e / D ^ 2 +
      (T.a.nrm * D + T.b.nrm * R) * S.e / D ^ 2 + S.e * T.e / D + 7, S.ok && T.ok⟩
/-- Multiplication by `n / d`. -/
def sc (R : ℕ) (n : ℤ) (d : ℕ) (T : TM) : TM :=
  ⟨T.a.sc n d, T.b.sc n d, n.natAbs * T.e / d + 2 * R / D + 4, T.ok⟩
def widen (T : TM) (e : ℕ) : TM := ⟨T.a, T.b, T.e + e, T.ok⟩
def andOk (T : TM) (b : Bool) : TM := ⟨T.a, T.b, T.e, T.ok && b⟩
/-- `D ·` an upper bound for `‖z‖`. -/
def nrm (R : ℕ) (T : TM) : ℕ := T.a.nrm + T.b.nrm * R / D + 1 + T.e
/-- The model of `exp (-(ℓ δ))` for `ℓ ∈ L`. -/
def expLin (R : ℕ) (L : Bl) : TM :=
  ⟨GI.one, L.c.neg, L.r * R / D + 1 + ((L.c.nrm + L.r) * R) ^ 2 / D ^ 3 + 1,
    L.ok && decide ((L.c.nrm + L.r) * R ≤ D * D)⟩
/-- The model of `q^{-s}` from `L ∋ log q` and `W ∋ q^{-c}`. -/
def cpow (R : ℕ) (L W : Bl) : TM := mul R (const W) (expLin R L)
/-- Non-vanishing test: `(‖b‖ R / D + 1 + e)² < ‖a‖²` (all in D-units). -/
def nz (R : ℕ) (T : TM) : Bool :=
  T.ok && decide ((T.b.nrm * R / D + 1 + T.e) ^ 2 < T.a.re.natAbs ^ 2 + T.a.im.natAbs ^ 2)

variable {δ : ℂ} {R : ℕ}

theorem mem_congr {z z' : ℂ} {T : TM} (h : z = z') (hz : mem δ z' T) : mem δ z T := by
  rw [h]; exact hz

theorem mem_zero : mem δ 0 zero := by
  intro _; simp [zero, GI.val_zero]

theorem mem_const {z : ℂ} {B : Bl} (h : B.mem z) : mem δ z (const B) := by
  intro hok
  have := h hok
  simpa [const, GI.val_zero] using this

theorem mem_var (c : GI) : mem δ (c.val + δ) (var c) := by
  intro _; simp [var, GI.val_one]

theorem mem_add {z w : ℂ} {S T : TM} (hz : mem δ z S) (hw : mem δ w T) :
    mem δ (z + w) (add S T) := by
  intro hok
  simp only [add, Bool.and_eq_true] at hok
  have h1 := hz hok.1; have h2 := hw hok.2
  simp only [add, GI.val_add, Nat.cast_add, add_div]
  calc ‖z + w - (S.a.val + T.a.val) - (S.b.val + T.b.val) * δ‖ =
      ‖(z - S.a.val - S.b.val * δ) + (w - T.a.val - T.b.val * δ)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)

theorem mem_sub {z w : ℂ} {S T : TM} (hz : mem δ z S) (hw : mem δ w T) :
    mem δ (z - w) (sub S T) := by
  intro hok
  simp only [sub, Bool.and_eq_true] at hok
  have h1 := hz hok.1; have h2 := hw hok.2
  simp only [sub, GI.val_sub, Nat.cast_add, add_div]
  calc ‖z - w - (S.a.val - T.a.val) - (S.b.val - T.b.val) * δ‖ =
      ‖(z - S.a.val - S.b.val * δ) - (w - T.a.val - T.b.val * δ)‖ := by ring_nf
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add h1 h2)

theorem mem_neg {z : ℂ} {T : TM} (hz : mem δ z T) : mem δ (-z) (neg T) := by
  intro hok
  have h1 := hz hok
  simp only [neg, GI.val_neg]
  rw [show -z - -T.a.val - -T.b.val * δ = -(z - T.a.val - T.b.val * δ) by ring, norm_neg]
  exact h1

theorem mem_widen {z y : ℂ} {T : TM} (hy : mem δ y T) {e : ℕ} (h : ‖z - y‖ ≤ (e : ℝ) / D) :
    mem δ z (T.widen e) := by
  intro hok
  have h1 := hy hok
  simp only [widen, Nat.cast_add, add_div]
  calc ‖z - T.a.val - T.b.val * δ‖ = ‖(z - y) + (y - T.a.val - T.b.val * δ)‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- `mem_widen` with the extra error bound needed only when the model is valid. -/
theorem mem_widen' {z y : ℂ} {T : TM} (hy : mem δ y T) {e : ℕ}
    (h : T.ok = true → ‖z - y‖ ≤ (e : ℝ) / D) : mem δ z (T.widen e) := by
  intro hok
  exact mem_widen hy (h hok) hok

theorem mem_andOk {z : ℂ} {T : TM} {b : Bool} (h : b = true → mem δ z T) :
    mem δ z (T.andOk b) := by
  intro hok
  simp only [andOk, Bool.and_eq_true] at hok
  exact h hok.2 hok.1

private theorem norm_add6 (x1 x2 x3 x4 x5 x6 : ℂ) :
    ‖x1 + x2 + x3 + x4 + x5 + x6‖ ≤ ‖x1‖ + ‖x2‖ + ‖x3‖ + ‖x4‖ + ‖x5‖ + ‖x6‖ := by
  have := norm_add_le (x1 + x2 + x3 + x4 + x5) x6
  have := norm_add_le (x1 + x2 + x3 + x4) x5
  have := norm_add_le (x1 + x2 + x3) x4
  have := norm_add_le (x1 + x2) x3
  have := norm_add_le x1 x2
  linarith

theorem mem_mul (hδ : ‖δ‖ ≤ (R : ℝ) / D) {z w : ℂ} {S T : TM} (hz : mem δ z S)
    (hw : mem δ w T) : mem δ (z * w) (mul R S T) := by
  intro hok
  simp only [mul, Bool.and_eq_true] at hok
  have h1 := hz hok.1; have h2 := hw hok.2
  set A1 := S.a.val; set B1 := S.b.val; set A2 := T.a.val; set B2 := T.b.val
  set E1 := z - A1 - B1 * δ with hE1
  set E2 := w - A2 - B2 * δ with hE2
  have nA1 := GI.norm_val_le S.a; have nB1 := GI.norm_val_le S.b
  have nA2 := GI.norm_val_le T.a; have nB2 := GI.norm_val_le T.b
  have r1 := GI.norm_mul_sub S.a T.a
  have r2 := GI.norm_mul_sub S.a T.b
  have r3 := GI.norm_mul_sub T.a S.b
  simp only [mul]
  have key : z * w - (S.a.mul T.a).val - ((S.a.mul T.b).add (T.a.mul S.b)).val * δ =
      (A1 * A2 - (S.a.mul T.a).val) +
        ((A1 * B2 - (S.a.mul T.b).val) + (A2 * B1 - (T.a.mul S.b).val)) * δ +
        B1 * B2 * δ ^ 2 + (A1 + B1 * δ) * E2 + (A2 + B2 * δ) * E1 + E1 * E2 := by
    rw [GI.val_add, hE1, hE2]; ring
  rw [key]
  refine (norm_add6 _ _ _ _ _ _).trans ?_
  have hD := D_pos
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hδ0 := norm_nonneg δ
  -- term 2
  have t2 : ‖((A1 * B2 - (S.a.mul T.b).val) + (A2 * B1 - (T.a.mul S.b).val)) * δ‖ ≤
      (((4 * R / D : ℕ) : ℝ) + 1) / D := by
    have f := nd (4 * R) 1
    rw [pow_one] at f
    refine le_trans ?_ f
    rw [norm_mul]
    have hs := norm_add_le (A1 * B2 - (S.a.mul T.b).val) (A2 * B1 - (T.a.mul S.b).val)
    have r3' : ‖A2 * B1 - (T.a.mul S.b).val‖ ≤ 2 / D := r3
    calc _ ≤ (2 / D + 2 / D) * ((R : ℝ) / D) :=
          mul_le_mul (hs.trans (add_le_add r2 r3')) hδ (norm_nonneg _) (by positivity)
      _ = ((4 * R : ℕ) : ℝ) / (D : ℝ) ^ 2 := by push_cast; field_simp; ring
  -- term 3
  have t3 : ‖B1 * B2 * δ ^ 2‖ ≤ (((S.b.nrm * T.b.nrm * R * R / D ^ 3 : ℕ) : ℝ) + 1) / D := by
    refine le_trans ?_ (nd _ 3)
    rw [norm_mul, norm_mul, norm_pow]
    calc ‖B1‖ * ‖B2‖ * ‖δ‖ ^ 2 ≤ (S.b.nrm : ℝ) / D * ((T.b.nrm : ℝ) / D) * ((R : ℝ) / D) ^ 2 := by
          gcongr
      _ = _ := by push_cast; field_simp
  -- term 4, 5
  have t4 : ‖(A1 + B1 * δ) * E2‖ ≤ ((((S.a.nrm * D + S.b.nrm * R) * T.e / D ^ 2 : ℕ) : ℝ) + 1) / D := by
    refine le_trans ?_ (nd _ 2)
    rw [norm_mul]
    have ha : ‖A1 + B1 * δ‖ ≤ (S.a.nrm : ℝ) / D + (S.b.nrm : ℝ) / D * ((R : ℝ) / D) := by
      refine (norm_add_le _ _).trans (add_le_add nA1 ?_)
      rw [norm_mul]; gcongr
    calc ‖A1 + B1 * δ‖ * ‖E2‖ ≤ ((S.a.nrm : ℝ) / D + (S.b.nrm : ℝ) / D * ((R : ℝ) / D)) *
          ((T.e : ℝ) / D) := mul_le_mul ha h2 (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; field_simp
  have t5 : ‖(A2 + B2 * δ) * E1‖ ≤ ((((T.a.nrm * D + T.b.nrm * R) * S.e / D ^ 2 : ℕ) : ℝ) + 1) / D := by
    refine le_trans ?_ (nd _ 2)
    rw [norm_mul]
    have ha : ‖A2 + B2 * δ‖ ≤ (T.a.nrm : ℝ) / D + (T.b.nrm : ℝ) / D * ((R : ℝ) / D) := by
      refine (norm_add_le _ _).trans (add_le_add nA2 ?_)
      rw [norm_mul]; gcongr
    calc ‖A2 + B2 * δ‖ * ‖E1‖ ≤ ((T.a.nrm : ℝ) / D + (T.b.nrm : ℝ) / D * ((R : ℝ) / D)) *
          ((S.e : ℝ) / D) := mul_le_mul ha h1 (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; field_simp
  have t6 : ‖E1 * E2‖ ≤ (((S.e * T.e / D : ℕ) : ℝ) + 1) / D := by
    have f := nd (S.e * T.e) 1
    rw [pow_one] at f
    refine le_trans ?_ f
    rw [norm_mul]
    calc ‖E1‖ * ‖E2‖ ≤ (S.e : ℝ) / D * ((T.e : ℝ) / D) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; field_simp
  push_cast
  have : ((((4 * R / D : ℕ) : ℝ) + ((S.b.nrm * T.b.nrm * R * R / D ^ 3 : ℕ) : ℝ) +
      (((S.a.nrm * D + S.b.nrm * R) * T.e / D ^ 2 : ℕ) : ℝ) +
      (((T.a.nrm * D + T.b.nrm * R) * S.e / D ^ 2 : ℕ) : ℝ) + ((S.e * T.e / D : ℕ) : ℝ) + 7) / D) =
      2 / D + (((4 * R / D : ℕ) : ℝ) + 1) / D + (((S.b.nrm * T.b.nrm * R * R / D ^ 3 : ℕ) : ℝ) + 1) / D +
      ((((S.a.nrm * D + S.b.nrm * R) * T.e / D ^ 2 : ℕ) : ℝ) + 1) / D +
      ((((T.a.nrm * D + T.b.nrm * R) * S.e / D ^ 2 : ℕ) : ℝ) + 1) / D +
      (((S.e * T.e / D : ℕ) : ℝ) + 1) / D := by ring
  rw [this]
  linarith

theorem mem_sc (hδ : ‖δ‖ ≤ (R : ℝ) / D) (n : ℤ) (d : ℕ) {z : ℂ} {T : TM} (hz : mem δ z T) :
    mem δ ((((n : ℝ) / d : ℝ) : ℂ) * z) (sc R n d T) := by
  intro hok
  have h1 := hz hok
  set q : ℂ := (((n : ℝ) / d : ℝ) : ℂ)
  have ra := GI.norm_sc_sub n d T.a
  have rb := GI.norm_sc_sub n d T.b
  simp only [sc]
  have key : q * z - (T.a.sc n d).val - (T.b.sc n d).val * δ =
      (q * T.a.val - (T.a.sc n d).val) + (q * T.b.val - (T.b.sc n d).val) * δ +
        q * (z - T.a.val - T.b.val * δ) := by ring
  rw [key]
  have n3 := norm_add₃_le (a := q * T.a.val - (T.a.sc n d).val)
    (b := (q * T.b.val - (T.b.sc n d).val) * δ) (c := q * (z - T.a.val - T.b.val * δ))
  refine n3.trans ?_
  have hD := D_pos
  have t2 : ‖(q * T.b.val - (T.b.sc n d).val) * δ‖ ≤ (((2 * R / D : ℕ) : ℝ) + 1) / D := by
    have f := nd (2 * R) 1
    rw [pow_one] at f
    refine le_trans ?_ f
    rw [norm_mul]
    calc _ ≤ 2 / D * ((R : ℝ) / D) := mul_le_mul rb hδ (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; field_simp
  have t3 : ‖q * (z - T.a.val - T.b.val * δ)‖ ≤ (((n.natAbs * T.e / d : ℕ) : ℝ) + 1) / D := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; simp
    have hfl := natdiv_le (n.natAbs * T.e) d hd
    rw [abs_div, Nat.abs_cast]
    have hn : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [hn]
    calc (n.natAbs : ℝ) / d * ‖z - T.a.val - T.b.val * δ‖ ≤ (n.natAbs : ℝ) / d * ((T.e : ℝ) / D) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((n.natAbs * T.e : ℕ) : ℝ) / d / D := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right hfl D_pos.le
  simp only [Nat.cast_add, Nat.cast_ofNat]
  have : ((((n.natAbs * T.e / d : ℕ) : ℝ) + ((2 * R / D : ℕ) : ℝ) + 4) / D) =
      2 / D + (((2 * R / D : ℕ) : ℝ) + 1) / D + (((n.natAbs * T.e / d : ℕ) : ℝ) + 1) / D := by ring
  rw [this]
  linarith

theorem norm_le_nrm (hδ : ‖δ‖ ≤ (R : ℝ) / D) {z : ℂ} {T : TM} (hz : mem δ z T) (hok : T.ok = true) :
    ‖z‖ ≤ (nrm R T : ℝ) / D := by
  have h1 := hz hok
  have na := GI.norm_val_le T.a; have nb := GI.norm_val_le T.b
  have f := nd (T.b.nrm * R) 1
  rw [pow_one] at f
  have hD := D_pos
  have hb : ‖T.b.val * δ‖ ≤ ((T.b.nrm * R : ℕ) : ℝ) / (D : ℝ) ^ 2 := by
    rw [norm_mul]
    calc _ ≤ (T.b.nrm : ℝ) / D * ((R : ℝ) / D) := mul_le_mul nb hδ (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; field_simp
  have : z = (z - T.a.val - T.b.val * δ) + T.a.val + T.b.val * δ := by ring
  rw [this]
  have n3 := norm_add₃_le (a := z - T.a.val - T.b.val * δ) (b := T.a.val) (c := T.b.val * δ)
  refine n3.trans ?_
  unfold nrm
  push_cast
  have : ((T.a.nrm : ℝ) + ((T.b.nrm * R / D : ℕ) : ℝ) + 1 + T.e) / D =
      (T.e : ℝ) / D + (T.a.nrm : ℝ) / D + (((T.b.nrm * R / D : ℕ) : ℝ) + 1) / D := by ring
  rw [this]
  linarith

theorem mem_expLin (hδ : ‖δ‖ ≤ (R : ℝ) / D) {ℓ : ℂ} {L : Bl} (hL : L.mem ℓ) :
    mem δ (Complex.exp (-(ℓ * δ))) (expLin R L) := by
  intro hok
  simp only [expLin, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hokL, hc⟩ := hok
  have h1 := hL hokL
  have nl := Bl.norm_le_of_mem hL hokL
  have hD := D_pos
  have hw : ‖-(ℓ * δ)‖ ≤ (((L.c.nrm + L.r) * R : ℕ) : ℝ) / (D : ℝ) ^ 2 := by
    rw [norm_neg, norm_mul]
    calc _ ≤ ((L.c.nrm + L.r : ℕ) : ℝ) / D * ((R : ℝ) / D) :=
          mul_le_mul nl hδ (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; field_simp
  have hw1 : ‖-(ℓ * δ)‖ ≤ 1 := by
    refine hw.trans ?_
    rw [div_le_one (by positivity)]
    have : (((L.c.nrm + L.r) * R : ℕ) : ℝ) ≤ ((D * D : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at this ⊢; nlinarith
  have hE := Complex.norm_exp_sub_one_sub_id_le hw1
  simp only [expLin, GI.val_one, GI.val_neg]
  have key : Complex.exp (-(ℓ * δ)) - 1 - -L.c.val * δ =
      (Complex.exp (-(ℓ * δ)) - 1 - -(ℓ * δ)) + (-(ℓ - L.c.val) * δ) := by ring
  rw [key]
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖Complex.exp (-(ℓ * δ)) - 1 - -(ℓ * δ)‖ ≤
      (((((L.c.nrm + L.r) * R) ^ 2 / D ^ 3 : ℕ) : ℝ) + 1) / D := by
    refine hE.trans (le_trans ?_ (nd _ 3))
    calc ‖-(ℓ * δ)‖ ^ 2 ≤ ((((L.c.nrm + L.r) * R : ℕ) : ℝ) / (D : ℝ) ^ 2) ^ 2 := by gcongr
      _ = _ := by push_cast; field_simp
  have t2 : ‖-(ℓ - L.c.val) * δ‖ ≤ (((L.r * R / D : ℕ) : ℝ) + 1) / D := by
    have f := nd (L.r * R) 1
    rw [pow_one] at f
    refine le_trans ?_ f
    rw [norm_mul, norm_neg]
    calc _ ≤ (L.r : ℝ) / D * ((R : ℝ) / D) := mul_le_mul h1 hδ (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; field_simp
  push_cast
  have : (((L.r * R / D : ℕ) : ℝ) + 1 + ((((L.c.nrm + L.r) * R) ^ 2 / D ^ 3 : ℕ) : ℝ) + 1) / D =
      (((((L.c.nrm + L.r) * R) ^ 2 / D ^ 3 : ℕ) : ℝ) + 1) / D + (((L.r * R / D : ℕ) : ℝ) + 1) / D := by
    ring
  rw [this]
  linarith

theorem mem_cpow (hδ : ‖δ‖ ≤ (R : ℝ) / D) {q : ℝ} (hq : 0 < q) {c : GI} {L W : Bl}
    (hL : L.mem ((Real.log q : ℝ) : ℂ)) (hW : W.mem ((q : ℂ) ^ (-c.val))) :
    mem δ ((q : ℂ) ^ (-(c.val + δ))) (cpow R L W) := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  have e : (q : ℂ) ^ (-(c.val + δ)) = (q : ℂ) ^ (-c.val) * Complex.exp (-(((Real.log q : ℝ) : ℂ) * δ)) := by
    rw [neg_add, Complex.cpow_add _ _ hq0, Bl.cpow_neg_eq hq δ]
  rw [e]
  exact mem_mul hδ (mem_const hW) (mem_expLin hδ hL)

theorem ne_zero_of_nz (hδ : ‖δ‖ ≤ (R : ℝ) / D) {z : ℂ} {T : TM} (hz : mem δ z T)
    (h : nz R T = true) : z ≠ 0 := by
  simp only [nz, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hok, hlt⟩ := h
  have h1 := hz hok
  have nb := GI.norm_val_le T.b
  have hD := D_pos
  set M : ℕ := T.b.nrm * R / D + 1 + T.e with hM
  have f := nd (T.b.nrm * R) 1
  rw [pow_one] at f
  have hb : ‖T.b.val * δ‖ ≤ ((T.b.nrm * R : ℕ) : ℝ) / (D : ℝ) ^ 2 := by
    rw [norm_mul]
    calc _ ≤ (T.b.nrm : ℝ) / D * ((R : ℝ) / D) := mul_le_mul nb hδ (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; field_simp
  have hsmall : ‖T.b.val * δ‖ + ‖z - T.a.val - T.b.val * δ‖ ≤ (M : ℝ) / D := by
    rw [hM]; push_cast
    have : (((T.b.nrm * R / D : ℕ) : ℝ) + 1 + T.e) / D =
        (((T.b.nrm * R / D : ℕ) : ℝ) + 1) / D + (T.e : ℝ) / D := by ring
    rw [this]; linarith
  have ha2 : ‖T.a.val‖ ^ 2 = ((T.a.re.natAbs ^ 2 + T.a.im.natAbs ^ 2 : ℕ) : ℝ) / (D : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    push_cast
    rw [Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs, sq_abs, sq_abs,
      GI.val_re, GI.val_im]
    field_simp
  have hlt' : ((M ^ 2 : ℕ) : ℝ) < ((T.a.re.natAbs ^ 2 + T.a.im.natAbs ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hlt
  have hMa : (M : ℝ) / D < ‖T.a.val‖ := by
    have hsq : ((M : ℝ) / D) ^ 2 < ‖T.a.val‖ ^ 2 := by
      rw [ha2, div_pow]
      exact div_lt_div_of_pos_right (by exact_mod_cast hlt') (by positivity)
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  intro hz0
  rw [hz0] at h1 hsmall
  have h3 : ‖T.a.val‖ ≤ ‖0 - T.a.val - T.b.val * δ‖ + ‖T.b.val * δ‖ := by
    calc ‖T.a.val‖ = ‖-(0 - T.a.val - T.b.val * δ) - T.b.val * δ‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (by rw [norm_neg])
  linarith

end TM

/-! ### Rectangles -/

/-- Centre of `[x, x + w] × [y, y + h]` (D-units). -/
def rectC (x y : ℤ) (w h : ℕ) : GI := ⟨x + ((w / 2 : ℕ) : ℤ), y + ((h / 2 : ℕ) : ℤ)⟩

/-- `D ·` a radius of the disc around `rectC` containing the rectangle:
`√(a² + b²) ≤ M + m² / (2M)` with `M = max a b`, `m = min a b`. -/
def rectR (w h : ℕ) : ℕ :=
  max (w - w / 2) (h - h / 2) + min (w - w / 2) (h - h / 2) ^ 2 / (2 * max (w - w / 2) (h - h / 2)) + 1

def inRect (x y : ℤ) (w h : ℕ) (s : ℂ) : Prop :=
  (x : ℝ) / D ≤ s.re ∧ s.re ≤ ((x + w : ℤ) : ℝ) / D ∧ (y : ℝ) / D ≤ s.im ∧
    s.im ≤ ((y + h : ℤ) : ℝ) / D

private theorem rectR_sq (w h : ℕ) :
    (w - w / 2) ^ 2 + (h - h / 2) ^ 2 ≤ rectR w h ^ 2 := by
  unfold rectR
  set a := w - w / 2; set b := h - h / 2
  set M := max a b; set m := min a b
  have hsum : a ^ 2 + b ^ 2 = M ^ 2 + m ^ 2 := by
    rcases le_total a b with hab | hab
    · simp [M, m, max_eq_right hab, min_eq_left hab]; ring
    · simp [M, m, max_eq_left hab, min_eq_right hab]
  rw [hsum]
  rcases Nat.eq_zero_or_pos M with hM | hM
  · have : m = 0 := by
      have : m ≤ M := min_le_max
      omega
    rw [hM, this]; simp
  have h1 := Nat.div_add_mod (m ^ 2) (2 * M)
  have h2 := Nat.mod_lt (m ^ 2) (show 0 < 2 * M by omega)
  have h3 : m ^ 2 < 2 * M * (m ^ 2 / (2 * M) + 1) := by
    have : 2 * M * (m ^ 2 / (2 * M) + 1) = 2 * M * (m ^ 2 / (2 * M)) + 2 * M := by ring
    rw [this]; omega
  nlinarith

private theorem div_two_le (w : ℕ) : w / 2 ≤ w - w / 2 := by omega

private theorem coord_le {u x p q d : ℝ} (hd : 0 < d) (hp : 0 ≤ p) (hpq : p ≤ q)
    (h1 : x / d ≤ u) (h2 : u ≤ (x + p + q) / d) : |u - (x + p) / d| ≤ q / d := by
  have e1 : (x + p) / d = x / d + p / d := add_div _ _ _
  have e2 : (x + p + q) / d = x / d + p / d + q / d := by rw [add_div, add_div]
  have e3 : p / d ≤ q / d := div_le_div_of_nonneg_right hpq hd.le
  have e4 : 0 ≤ p / d := div_nonneg hp hd.le
  rw [abs_le]; constructor <;> linarith

theorem norm_sub_rectC_le {x y : ℤ} {w h : ℕ} {s : ℂ} (hs : inRect x y w h s) :
    ‖s - (rectC x y w h).val‖ ≤ (rectR w h : ℝ) / D := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hD := D_pos
  have ew : ((x + w : ℤ) : ℝ) = (x : ℝ) + ((w / 2 : ℕ) : ℝ) + ((w - w / 2 : ℕ) : ℝ) := by
    have : x + (w : ℤ) = x + ((w / 2 : ℕ) : ℤ) + ((w - w / 2 : ℕ) : ℤ) := by omega
    rw [this, Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_natCast]
  have eh : ((y + h : ℤ) : ℝ) = (y : ℝ) + ((h / 2 : ℕ) : ℝ) + ((h - h / 2 : ℕ) : ℝ) := by
    have : y + (h : ℤ) = y + ((h / 2 : ℕ) : ℤ) + ((h - h / 2 : ℕ) : ℤ) := by omega
    rw [this, Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_natCast]
  have cre : (rectC x y w h).val.re = ((x : ℝ) + ((w / 2 : ℕ) : ℝ)) / D := by
    simp only [rectC, GI.val_re]; rw [Int.cast_add, Int.cast_natCast]
  have cim : (rectC x y w h).val.im = ((y : ℝ) + ((h / 2 : ℕ) : ℝ)) / D := by
    simp only [rectC, GI.val_im]; rw [Int.cast_add, Int.cast_natCast]
  have dw : ((w / 2 : ℕ) : ℝ) ≤ ((w - w / 2 : ℕ) : ℝ) := by exact_mod_cast div_two_le w
  have dh : ((h / 2 : ℕ) : ℝ) ≤ ((h - h / 2 : ℕ) : ℝ) := by exact_mod_cast div_two_le h
  have hre : |(s - (rectC x y w h).val).re| ≤ ((w - w / 2 : ℕ) : ℝ) / D := by
    rw [Complex.sub_re, cre]
    exact coord_le hD (Nat.cast_nonneg _) dw h1 (by rw [← ew]; exact h2)
  have him : |(s - (rectC x y w h).val).im| ≤ ((h - h / 2 : ℕ) : ℝ) / D := by
    rw [Complex.sub_im, cim]
    exact coord_le hD (Nat.cast_nonneg _) dh h3 (by rw [← eh]; exact h4)
  have hsq := rectR_sq w h
  have hsq' : (((w - w / 2 : ℕ) : ℝ)) ^ 2 + (((h - h / 2 : ℕ) : ℝ)) ^ 2 ≤ ((rectR w h : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hsq
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, Complex.sq_norm,
    Complex.normSq_apply]
  have e1 := sq_abs (s - (rectC x y w h).val).re
  have e2 := sq_abs (s - (rectC x y w h).val).im
  have k1 : |(s - (rectC x y w h).val).re| ^ 2 ≤ (((w - w / 2 : ℕ) : ℝ) / D) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hre 2
  have k2 : |(s - (rectC x y w h).val).im| ^ 2 ≤ (((h - h / 2 : ℕ) : ℝ) / D) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) him 2
  have k3 : (((w - w / 2 : ℕ) : ℝ) / D) ^ 2 + (((h - h / 2 : ℕ) : ℝ) / D) ^ 2 ≤
      ((rectR w h : ℝ) / D) ^ 2 := by
    rw [div_pow, div_pow, div_pow, ← add_div]
    exact div_le_div_of_nonneg_right hsq' (by positivity)
  nlinarith

/-! ### Cover trees -/

/-- A binary subdivision tree: split in `x` (`sx`) or in `y` (`sy`) at the (floor) midpoint. -/
inductive Cov
  | leaf
  | sx (l r : Cov)
  | sy (l r : Cov)
  deriving Repr

/-- Every leaf rectangle of the tree passes the test `f`. -/
def covOK (f : ℤ → ℤ → ℕ → ℕ → Bool) : Cov → ℤ → ℤ → ℕ → ℕ → Bool
  | .leaf, x, y, w, h => f x y w h
  | .sx l r, x, y, w, h =>
    covOK f l x y (w / 2) h && covOK f r (x + ((w / 2 : ℕ) : ℤ)) y (w - w / 2) h
  | .sy l r, x, y, w, h =>
    covOK f l x y w (h / 2) && covOK f r x (y + ((h / 2 : ℕ) : ℤ)) w (h - h / 2)

theorem covOK_sound (f : ℤ → ℤ → ℕ → ℕ → Bool) (P : ℂ → Prop)
    (hf : ∀ x y w h, f x y w h = true → ∀ s, inRect x y w h s → P s) :
    ∀ (t : Cov) (x y : ℤ) (w h : ℕ), covOK f t x y w h = true → ∀ s, inRect x y w h s → P s := by
  intro t
  induction t with
  | leaf => intro x y w h hc s hs; exact hf x y w h hc s hs
  | sx l r ihl ihr =>
    intro x y w h hc s hs
    simp only [covOK, Bool.and_eq_true] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hs
    have ew : (((x + ((w / 2 : ℕ) : ℤ)) + ((w - w / 2 : ℕ) : ℤ) : ℤ) : ℝ) = ((x + w : ℤ) : ℝ) := by
      have : (x + ((w / 2 : ℕ) : ℤ)) + ((w - w / 2 : ℕ) : ℤ) = x + w := by omega
      rw [this]
    rcases le_total s.re (((x + ((w / 2 : ℕ) : ℤ) : ℤ) : ℝ) / D) with hm | hm
    · exact ihl x y (w / 2) h hc.1 s ⟨h1, hm, h3, h4⟩
    · exact ihr _ y _ h hc.2 s ⟨hm, by rw [ew]; exact h2, h3, h4⟩
  | sy l r ihl ihr =>
    intro x y w h hc s hs
    simp only [covOK, Bool.and_eq_true] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hs
    have eh : (((y + ((h / 2 : ℕ) : ℤ)) + ((h - h / 2 : ℕ) : ℤ) : ℤ) : ℝ) = ((y + h : ℤ) : ℝ) := by
      have : (y + ((h / 2 : ℕ) : ℤ)) + ((h - h / 2 : ℕ) : ℤ) = y + h := by omega
      rw [this]
    rcases le_total s.im (((y + ((h / 2 : ℕ) : ℤ) : ℤ) : ℝ) / D) with hm | hm
    · exact ihl x y w (h / 2) hc.1 s ⟨h1, h2, h3, hm⟩
    · exact ihr x _ w _ hc.2 s ⟨h1, h2, hm, by rw [eh]; exact h4⟩

end RiemannLab.Cert
