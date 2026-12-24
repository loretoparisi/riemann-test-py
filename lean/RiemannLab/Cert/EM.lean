import RiemannLab.Cert.TM
import RiemannLab.EM.Bound
import RiemannLab.EM.Chi4

/-!
# Taylor-model Euler–Maclaurin evaluators for `(s - 1) ζ(s)` and `4^s L(s, χ₋₄)` (Step 4, Track 2, PR 3)

For a leaf disc `s = c + δ`, `‖δ‖ ≤ R / D`:

* `hzT`: the model of `ζ(s, a) - (N + a)^{1-s}/(s - 1)` (Euler–Maclaurin with `N = logs.length`
  terms and `K` Bernoulli corrections, the remainder from `norm_emRem_le`), given the model `W`
  of `(N + a)^{-s}`;
* `zetaT`: `(s - 1) ζ(s) = (s - 1) · hzT + (N + 1) · W` (no pole: works at `s = 1` as well);
* `chi4T`: `ζ(s, 1/4) - ζ(s, 3/4) = hzT₁ - hzT₃ - q₃ W₃ φ(1 - s)` with
  `φ(w) = (exp (w ℓ) - 1) / w`, `ℓ = log q₁ - log q₃` (`phiT`: a polynomial in `x = w ℓ` plus the
  `Complex.exp_bound` remainder), entire, so boxes may contain `s = 1`;
* `zetaLeaf`, `chi4Leaf`: the leaf tests on a rectangle, with soundness
  `zetaLeaf_sound`, `chi4Leaf_sound` (`ζ(s) ≠ 0`, resp. `L(s, χ₋₄) ≠ 0`, for `s ≠ 1` in the leaf).

The untrusted log intervals are checked once per certificate (`zcertOK`, `ccertOK`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex RiemannLab.EM DirichletCharacter HurwitzZeta

/-! ### Log certificates -/

/-- `Ls[i] ∋ log (n + i + an / ad)`. -/
def logsOK (m k an ad : ℕ) : ℕ → List Bl → Bool
  | _, [] => true
  | n, L :: Ls => Bl.logOK m k (n * ad + an) ad L && logsOK m k an ad (n + 1) Ls

theorem logOK_pos {m k num den : ℕ} {L : Bl} (h : Bl.logOK m k num den L = true) :
    0 < num ∧ 0 < den := by
  simp only [Bl.logOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2⟩

theorem mem_log_q {m k n an ad : ℕ} {L : Bl} (h : Bl.logOK m k (n * ad + an) ad L = true) :
    0 < (n : ℝ) + (an : ℝ) / ad ∧ L.mem ((Real.log ((n : ℝ) + (an : ℝ) / ad) : ℝ) : ℂ) := by
  obtain ⟨hnum, hden⟩ := logOK_pos h
  have hL := Bl.mem_log_of_logOK h
  have hd : (0 : ℝ) < ad := by exact_mod_cast hden
  have e : ((n * ad + an : ℕ) : ℝ) / ad = (n : ℝ) + (an : ℝ) / ad := by
    push_cast; field_simp
  rw [e] at hL
  refine ⟨?_, hL⟩
  rw [← e]; exact div_pos (by exact_mod_cast hnum) hd

/-! ### Partial sums -/

def sumT (m k R : ℕ) (c : GI) : List Bl → TM
  | [] => TM.zero
  | L :: Ls => (TM.cpow R L (Bl.bcpow m k L c)).add (sumT m k R c Ls)

theorem mem_sumT {m k an ad R : ℕ} {c : GI} {δ : ℂ} (hδ : ‖δ‖ ≤ (R : ℝ) / D) :
    ∀ (n : ℕ) (Ls : List Bl), logsOK m k an ad n Ls = true →
      TM.mem δ (∑ i ∈ Finset.range Ls.length,
        ((((n + i : ℕ) : ℝ) + (an : ℝ) / ad : ℝ) : ℂ) ^ (-(c.val + δ))) (sumT m k R c Ls) := by
  intro n Ls
  induction Ls generalizing n with
  | nil => intro _; simpa [sumT] using (TM.mem_zero (δ := δ))
  | cons L Ls ih =>
    intro h
    simp only [logsOK, Bool.and_eq_true] at h
    obtain ⟨hlog, hrest⟩ := h
    obtain ⟨hq, hL⟩ := mem_log_q hlog
    have h0 := TM.mem_cpow hδ hq hL (Bl.mem_bcpow m k hq hL c)
    have h1 := ih (n + 1) hrest
    have e : ∀ i : ℕ, n + (i + 1) = n + 1 + i := fun i => by omega
    simp only [List.length_cons, sumT]
    rw [Finset.sum_range_succ', add_comm]
    rw [Finset.sum_congr rfl (fun i _ => by rw [e i])]
    simp only [add_zero] at h0 ⊢
    exact TM.mem_add h0 h1

/-! ### Bernoulli corrections -/

def coef (q : ℚ) (j : ℕ) : ℚ := bernTab (2 * j + 2) / (((2 * j + 2).factorial : ℚ) * q ^ (2 * j + 1))

/-- `P ∋ poch s (2j+1)`, `acc ∋` the first `j` correction terms; adds `n` more. -/
def corrAux (R : ℕ) (c : GI) (W : TM) (q : ℚ) : ℕ → TM → TM → ℕ → TM
  | _, _, acc, 0 => acc
  | j, P, acc, n + 1 => corrAux R c W q (j + 1)
      (TM.mul R (TM.mul R P ((TM.var c).add (TM.const (Bl.pt (GI.ofNat (2 * j + 1))))))
        ((TM.var c).add (TM.const (Bl.pt (GI.ofNat (2 * j + 2))))))
      (acc.add (TM.sc R (coef q j).num (coef q j).den (TM.mul R P W))) n

/-- The `j`-th Euler–Maclaurin correction term with base `Q`. -/
noncomputable def corrTerm (s : ℂ) (Q : ℝ) (j : ℕ) : ℂ :=
  (bernoulli (2 * j + 2) : ℂ) / ((2 * j + 2).factorial : ℂ) * poch s (2 * j + 1) *
    ((Q : ℂ)) ^ (-s - ((2 * j + 1 : ℕ) : ℂ))

theorem mem_varAdd {δ : ℂ} (c : GI) (i : ℕ) :
    TM.mem δ (c.val + δ + (i : ℂ)) ((TM.var c).add (TM.const (Bl.pt (GI.ofNat i)))) := by
  have h := TM.mem_add (TM.mem_var (δ := δ) c) (TM.mem_const (δ := δ) (Bl.mem_pt (GI.ofNat i)))
  rwa [GI.val_ofNat] at h

theorem mem_corrAux {R : ℕ} {c : GI} {δ : ℂ} (hδ : ‖δ‖ ≤ (R : ℝ) / D) {W : TM} {Q : ℝ}
    (hQ : 0 < Q) {q : ℚ} (hq : (q : ℝ) = Q) (hW : TM.mem δ ((Q : ℂ) ^ (-(c.val + δ))) W) :
    ∀ (n j : ℕ) (P acc : TM), j + n ≤ 8 → TM.mem δ (poch (c.val + δ) (2 * j + 1)) P →
      TM.mem δ (∑ i ∈ Finset.range j, corrTerm (c.val + δ) Q i) acc →
      TM.mem δ (∑ i ∈ Finset.range (j + n), corrTerm (c.val + δ) Q i)
        (corrAux R c W q j P acc n) := by
  intro n
  induction n with
  | zero => intro j P acc _ _ hacc; simpa [corrAux] using hacc
  | succ n ih =>
    intro j P acc hjn hP hacc
    simp only [corrAux]
    rw [show j + (n + 1) = (j + 1) + n by omega]
    refine ih (j + 1) _ _ (by omega) ?_ ?_
    · have h := TM.mem_mul hδ (TM.mem_mul hδ hP (mem_varAdd c (2 * j + 1))) (mem_varAdd c (2 * j + 2))
      have e : poch (c.val + δ) (2 * (j + 1) + 1) =
          poch (c.val + δ) (2 * j + 1) * (c.val + δ + ((2 * j + 1 : ℕ) : ℂ)) *
            (c.val + δ + ((2 * j + 2 : ℕ) : ℂ)) := by
        rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring]
        simp only [poch, Finset.prod_range_succ]
      rw [e]; exact h
    · rw [Finset.sum_range_succ]
      refine TM.mem_add hacc ?_
      have h := TM.mem_sc hδ (coef q j).num (coef q j).den (TM.mem_mul hδ hP hW)
      convert h using 1
      have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
      have hcd : (((coef q j).num : ℝ) / ((coef q j).den : ℝ)) = ((coef q j : ℚ) : ℝ) := by
        rw [Rat.cast_def]
      rw [hcd]
      unfold corrTerm coef
      rw [Complex.cpow_sub _ _ hQ0, Complex.cpow_natCast, bernTab_eq (by omega)]
      have hf : ((2 * j + 2).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
      have hp : (Q : ℂ) ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hQ0
      have hqC : ((q : ℚ) : ℂ) = ((Q : ℝ) : ℂ) := by rw [← hq, Complex.ofReal_ratCast]
      push_cast
      rw [hqC]
      field_simp

/-! ### Remainder -/

/-- `D ·` an upper bound for `‖poch s n‖` on the disc. -/
def pochN (c : GI) (R : ℕ) : ℕ → ℕ
  | 0 => D
  | n + 1 => pochN c R n * ((c.add (GI.ofNat n)).nrm + R) / D + 1

theorem norm_poch_le {R : ℕ} {c : GI} {δ : ℂ} (hδ : ‖δ‖ ≤ (R : ℝ) / D) :
    ∀ n, ‖poch (c.val + δ) n‖ ≤ (pochN c R n : ℝ) / D := by
  intro n
  induction n with
  | zero => simp [poch, pochN, div_self D_ne]
  | succ n ih =>
    simp only [poch, Finset.prod_range_succ] at ih ⊢
    have hD := D_pos
    have hn : ‖c.val + δ + (n : ℂ)‖ ≤ (((c.add (GI.ofNat n)).nrm + R : ℕ) : ℝ) / D := by
      have e : c.val + δ + (n : ℂ) = (c.add (GI.ofNat n)).val + δ := by
        rw [GI.val_add, GI.val_ofNat]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have := GI.norm_val_le (c.add (GI.ofNat n))
      push_cast; rw [add_div]; linarith
    rw [norm_mul]
    have f := nd (pochN c R n * ((c.add (GI.ofNat n)).nrm + R)) 1
    rw [pow_one] at f
    calc _ ≤ (pochN c R n : ℝ) / D * ((((c.add (GI.ofNat n)).nrm + R : ℕ) : ℝ) / D) :=
          mul_le_mul ih hn (norm_nonneg _) (by positivity)
      _ = ((pochN c R n * ((c.add (GI.ofNat n)).nrm + R) : ℕ) : ℝ) / (D : ℝ) ^ (1 + 1) := by
          push_cast; field_simp
      _ ≤ _ := by
          rw [show pochN c R (n + 1) = pochN c R n * ((c.add (GI.ofNat n)).nrm + R) / D + 1 from rfl]
          push_cast at f ⊢; exact f

def remQ (K : ℕ) (q : ℚ) (c : GI) (R PN WN : ℕ) : ℚ :=
  |bernTab (2 * K)| / ((2 * K).factorial : ℚ) * PN * WN /
    (D * (q ^ (2 * K - 1) * (((c.re - R : ℤ) : ℚ) / D + 2 * K - 1)))

def remN (K : ℕ) (q : ℚ) (c : GI) (R PN WN : ℕ) : ℕ := ⌈remQ K q c R PN WN⌉.toNat

theorem remQ_le_remN (K : ℕ) (q : ℚ) (c : GI) (R PN WN : ℕ) :
    ((remQ K q c R PN WN : ℚ) : ℝ) ≤ (remN K q c R PN WN : ℝ) := by
  unfold remN
  have h1 := Int.le_ceil (remQ K q c R PN WN)
  have h2 := Int.self_le_toNat ⌈remQ K q c R PN WN⌉
  have h3 : (remQ K q c R PN WN) ≤ ((⌈remQ K q c R PN WN⌉.toNat : ℕ) : ℚ) := by
    refine h1.trans ?_
    exact_mod_cast h2
  exact_mod_cast h3

/-! ### `ζ(s, a)` without its pole term -/

def hzT (m k K : ℕ) (q : ℚ) (logs : List Bl) (R : ℕ) (c : GI) (W : TM) : TM :=
  ((((sumT m k R c logs).add (W.sc R 1 2)).add (corrAux R c W q 0 (TM.var c) TM.zero K)).widen
    (remN K q c R (pochN c R (2 * K)) (W.nrm R))).andOk
    (decide (0 < c.re - R + (2 * (K : ℤ) - 1) * D ∧ 1 ≤ K ∧ K ≤ 8))

theorem hzT_ok {m k K : ℕ} {q : ℚ} {logs : List Bl} {R : ℕ} {c : GI} {W : TM}
    (h : (hzT m k K q logs R c W).ok = true) :
    W.ok = true ∧ (0 < c.re - R + (2 * (K : ℤ) - 1) * D ∧ 1 ≤ K ∧ K ≤ 8) := by
  simp only [hzT, TM.andOk, TM.widen, TM.add, TM.sc, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.2⟩

theorem re_lower {R : ℕ} {c : GI} {δ : ℂ} (hδ : ‖δ‖ ≤ (R : ℝ) / D) :
    ((c.re - R : ℤ) : ℝ) / D ≤ (c.val + δ).re := by
  have h := (Complex.abs_re_le_norm δ).trans hδ
  rw [Complex.add_re, GI.val_re]
  push_cast
  rw [sub_div]
  linarith [(abs_le.mp h).1]

theorem low_pos {R K : ℕ} {c : GI} (hpos : 0 < c.re - R + (2 * (K : ℤ) - 1) * D) :
    (0 : ℝ) < ((c.re - R : ℤ) : ℝ) / D + 2 * K - 1 := by
  have h : ((0 : ℤ) : ℝ) < ((c.re - R + (2 * (K : ℤ) - 1) * D : ℤ) : ℝ) := by exact_mod_cast hpos
  have e : ((c.re - R + (2 * (K : ℤ) - 1) * D : ℤ) : ℝ) / D = ((c.re - R : ℤ) : ℝ) / D + 2 * K - 1 := by
    push_cast
    rw [add_div, mul_div_assoc, div_self D_ne]
    ring
  rw [← e]
  exact div_pos (by simpa using h) D_pos

theorem re_gt {R K : ℕ} {c : GI} {δ : ℂ} (hδ : ‖δ‖ ≤ (R : ℝ) / D)
    (hpos : 0 < c.re - R + (2 * (K : ℤ) - 1) * D) : 1 - 2 * (K : ℝ) < (c.val + δ).re := by
  have h1 := re_lower (c := c) hδ
  have h2 := low_pos (K := K) hpos
  linarith

theorem mem_hzT {m k K an ad : ℕ} {logs : List Bl} {R : ℕ} {c : GI} {δ : ℂ}
    (hδ : ‖δ‖ ≤ (R : ℝ) / D) (hl : logsOK m k an ad 0 logs = true) (han : 0 < an)
    (had : 0 < ad) {q : ℚ} (hq : (q : ℝ) = (logs.length : ℝ) + (an : ℝ) / ad) {W : TM}
    (hW : TM.mem δ ((((logs.length : ℝ) + (an : ℝ) / ad : ℝ) : ℂ) ^ (-(c.val + δ))) W) :
    TM.mem δ (emMain (c.val + δ) ((an : ℝ) / ad) logs.length K +
        emRem (c.val + δ) ((an : ℝ) / ad) logs.length K -
        ((((logs.length : ℝ) + (an : ℝ) / ad : ℝ) : ℂ)) ^ (1 - (c.val + δ)) / (c.val + δ - 1))
      (hzT m k K q logs R c W) := by
  have ha0 : 0 < (an : ℝ) / ad := div_pos (by exact_mod_cast han) (by exact_mod_cast had)
  have hQ : 0 < (logs.length : ℝ) + (an : ℝ) / ad := by positivity
  intro hok
  obtain ⟨hWok, hpos, hK1, hK8⟩ := hzT_ok hok
  revert hok
  refine TM.mem_andOk fun _ => ?_
  have hS := mem_sumT (an := an) (ad := ad) (c := c) hδ 0 logs hl
  simp only [zero_add] at hS
  have hC := mem_corrAux hδ hQ hq hW K 0 (TM.var c) TM.zero (by omega)
    (by simpa [poch] using TM.mem_var (δ := δ) c) (by simpa using TM.mem_zero (δ := δ))
  simp only [zero_add] at hC
  have hX := TM.mem_add (TM.mem_add hS (TM.mem_sc hδ 1 2 hW)) hC
  refine TM.mem_widen' hX fun _ => ?_
  have h2 : ((((1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  suffices H : ‖emRem (c.val + δ) ((an : ℝ) / ad) logs.length K‖ ≤
      (remN K q c R (pochN c R (2 * K)) (W.nrm R) : ℝ) / D by
    convert H using 2
    unfold emMain corrTerm
    rw [h2]
    ring
  have hKr := re_gt (K := K) hδ hpos
  refine (norm_emRem_le ha0 logs.length hK1 hKr).trans ?_
  have hP := norm_poch_le (c := c) hδ (2 * K)
  have hWn := TM.norm_le_nrm hδ hW hWok
  have hB : bernTab (2 * K) = bernoulli (2 * K) := bernTab_eq (by omega)
  refine le_trans ?_ (div_le_div_of_nonneg_right (remQ_le_remN K q c R _ _) D_pos.le)
  have hD := D_pos
  have hlow := low_pos (K := K) hpos
  have hre := re_lower (c := c) hδ
  have hsre : ((c.re - R : ℤ) : ℝ) / D + 2 * K - 1 ≤ (c.val + δ).re + 2 * K - 1 := by linarith
  have e : ((remQ K q c R (pochN c R (2 * K)) (W.nrm R) : ℚ) : ℝ) / D =
      |(bernoulli (2 * K) : ℝ)| / ((2 * K).factorial : ℝ) * ((pochN c R (2 * K) : ℝ) / D) *
        ((W.nrm R : ℝ) / D) / (((logs.length : ℝ) + (an : ℝ) / ad) ^ (2 * K - 1) *
          (((c.re - R : ℤ) : ℝ) / D + 2 * K - 1)) := by
    unfold remQ
    rw [hB]
    push_cast
    rw [hq]
    field_simp
  rw [e]
  have hP0 : 0 ≤ ‖poch (c.val + δ) (2 * K)‖ := norm_nonneg _
  gcongr

/-! ### `(s - 1) ζ(s)` -/

def zetaW (m k R : ℕ) (logN : Bl) (c : GI) : TM := TM.cpow R logN (Bl.bcpow m k logN c)

def zetaT (m k K : ℕ) (logs : List Bl) (logN : Bl) (R : ℕ) (c : GI) : TM :=
  (TM.mul R ((TM.var c).sub (TM.const Bl.one))
      (hzT m k K ((logs.length + 1 : ℕ) : ℚ) logs R c (zetaW m k R logN c))).add
    (TM.sc R ((logs.length + 1 : ℕ) : ℤ) 1 (zetaW m k R logN c))

def zcertOK (m k : ℕ) (logs : List Bl) (logN : Bl) : Bool :=
  logsOK m k 1 1 0 logs && Bl.logOK m k (logs.length * 1 + 1) 1 logN

theorem zetaT_ok {m k K : ℕ} {logs : List Bl} {logN : Bl} {R : ℕ} {c : GI}
    (h : (zetaT m k K logs logN R c).ok = true) :
    (hzT m k K ((logs.length + 1 : ℕ) : ℚ) logs R c (zetaW m k R logN c)).ok = true := by
  simp only [zetaT, TM.add, TM.mul, Bool.and_eq_true] at h
  exact h.1.2

theorem mem_zetaT {m k K : ℕ} {logs : List Bl} {logN : Bl} (hc : zcertOK m k logs logN = true)
    {R : ℕ} {c : GI} {δ : ℂ} (hδ : ‖δ‖ ≤ (R : ℝ) / D) (hs1 : c.val + δ ≠ 1) :
    TM.mem δ ((c.val + δ - 1) * riemannZeta (c.val + δ)) (zetaT m k K logs logN R c) := by
  simp only [zcertOK, Bool.and_eq_true] at hc
  obtain ⟨hl, hN⟩ := hc
  obtain ⟨hQ, hL⟩ := mem_log_q hN
  have hW : TM.mem δ ((((logs.length : ℝ) + ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) : ℝ) : ℂ) ^
      (-(c.val + δ))) (zetaW m k R logN c) := TM.mem_cpow hδ hQ hL (Bl.mem_bcpow m k hQ hL c)
  have hq : (((logs.length + 1 : ℕ) : ℚ) : ℝ) = (logs.length : ℝ) + ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
    push_cast; ring
  have hH := mem_hzT (K := K) hδ hl one_pos one_pos hq hW
  have hM : TM.mem δ _ (zetaT m k K logs logN R c) :=
    TM.mem_add (TM.mem_mul hδ (TM.mem_sub (TM.mem_var (δ := δ) c)
      (TM.mem_const (δ := δ) Bl.mem_one)) hH) (TM.mem_sc hδ ((logs.length + 1 : ℕ) : ℤ) 1 hW)
  intro hok
  obtain ⟨-, hpos, hK1, -⟩ := hzT_ok (zetaT_ok hok)
  have hKr := re_gt (K := K) hδ hpos
  have hzeta := riemannZeta_eq_em logs.length hK1 hs1 hKr
  refine TM.mem_congr ?_ hM hok
  have e1 : ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
  rw [e1, hzeta]
  have hQ' : (0 : ℝ) < (logs.length : ℝ) + 1 := by positivity
  have hq0 : (((logs.length : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hQ'.ne'
  have hs1' : c.val + δ - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hc1 : ((((logs.length : ℝ) + 1 : ℝ) : ℂ)) ^ (1 - (c.val + δ)) =
      (((logs.length : ℝ) + 1 : ℝ) : ℂ) * ((((logs.length : ℝ) + 1 : ℝ) : ℂ)) ^ (-(c.val + δ)) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hq0, Complex.cpow_one]
  rw [hc1]
  push_cast
  field_simp
  ring

/-! ### `ζ(s, 1/4) - ζ(s, 3/4)` -/

/-- `Σ_{i < kk + n} x^i / (i+1)!` given `pw ∋ x^kk` and `acc ∋ Σ_{i < kk}`. -/
def powSumAux (R : ℕ) (x : TM) : ℕ → TM → TM → ℕ → TM
  | _, _, acc, 0 => acc
  | kk, pw, acc, n + 1 =>
    powSumAux R x (kk + 1) (TM.mul R pw x) (acc.add (TM.sc R 1 (kk + 1).factorial pw)) n

theorem mem_powSumAux {R : ℕ} {δ : ℂ} (hδ : ‖δ‖ ≤ (R : ℝ) / D) {x0 : ℂ} {X : TM}
    (hx : TM.mem δ x0 X) : ∀ (n kk : ℕ) (pw acc : TM), TM.mem δ (x0 ^ kk) pw →
      TM.mem δ (∑ i ∈ Finset.range kk, x0 ^ i / ((i + 1).factorial : ℂ)) acc →
      TM.mem δ (∑ i ∈ Finset.range (kk + n), x0 ^ i / ((i + 1).factorial : ℂ))
        (powSumAux R X kk pw acc n) := by
  intro n
  induction n with
  | zero => intro kk pw acc _ hacc; simpa [powSumAux] using hacc
  | succ n ih =>
    intro kk pw acc hpw hacc
    simp only [powSumAux]
    rw [show kk + (n + 1) = (kk + 1) + n by omega]
    refine ih (kk + 1) _ _ (by rw [pow_succ]; exact TM.mem_mul hδ hpw hx) ?_
    rw [Finset.sum_range_succ]
    refine TM.mem_add hacc ?_
    have h := TM.mem_sc hδ 1 (kk + 1).factorial hpw
    convert h using 1
    push_cast
    ring

/-- `D ·` the bound `|ℓ|^{m+1} |w|^m (m+2) / ((m+1)! (m+1))` of `(e^x - Σ_{i≤m} x^i/i!)/w`. -/
def phiRem (mφ nl nw : ℕ) : ℕ :=
  nl ^ (mφ + 1) * nw ^ mφ * (mφ + 2) / (D ^ (2 * mφ) * ((mφ + 1).factorial * (mφ + 1))) + 1

/-- The model of `φ(1 - s) = (exp ((1 - s) ℓ) - 1) / (1 - s)` for `ℓ ∈ ell`. -/
def phiT (R : ℕ) (c : GI) (ell : Bl) (mφ : ℕ) : TM :=
  ((TM.mul R (TM.const ell) (powSumAux R (TM.mul R (TM.const ell)
      ((TM.const Bl.one).sub (TM.var c))) 0 (TM.const Bl.one) TM.zero mφ)).widen
    (phiRem mφ (ell.c.nrm + ell.r) ((GI.one.sub c).nrm + R))).andOk
    (decide ((ell.c.nrm + ell.r) * ((GI.one.sub c).nrm + R) ≤ D * D))

theorem exp_sub_one_eq (x : ℂ) (m : ℕ) :
    Complex.exp x - 1 = x * ∑ i ∈ Finset.range m, x ^ i / ((i + 1).factorial : ℂ) +
      (Complex.exp x - ∑ i ∈ Finset.range (m + 1), x ^ i / (i.factorial : ℂ)) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  have : ∀ i ∈ Finset.range m, x * (x ^ i / ((i + 1).factorial : ℂ)) =
      x ^ (i + 1) / ((i + 1).factorial : ℂ) := fun i _ => by ring
  rw [Finset.sum_congr rfl this]
  ring

theorem mem_phiT {R : ℕ} {c : GI} {δ : ℂ} (hδ : ‖δ‖ ≤ (R : ℝ) / D) {ℓ : ℂ} {ell : Bl}
    (hℓ : ell.mem ℓ) (mφ : ℕ) (hw : 1 - (c.val + δ) ≠ 0) :
    TM.mem δ ((Complex.exp ((1 - (c.val + δ)) * ℓ) - 1) / (1 - (c.val + δ))) (phiT R c ell mφ) := by
  set w := 1 - (c.val + δ) with hwdef
  have hwT : TM.mem δ w ((TM.const Bl.one).sub (TM.var c)) :=
    TM.mem_sub (TM.mem_const (δ := δ) Bl.mem_one) (TM.mem_var c)
  have hx := TM.mem_mul hδ (TM.mem_const (δ := δ) hℓ) hwT
  have hp := mem_powSumAux hδ hx mφ 0 (TM.const Bl.one) TM.zero
    (by simpa using TM.mem_const (δ := δ) Bl.mem_one) (by simpa using TM.mem_zero (δ := δ))
  simp only [zero_add] at hp
  have hlp := TM.mem_mul hδ (TM.mem_const (δ := δ) hℓ) hp
  refine TM.mem_andOk fun hb => ?_
  have hb' := of_decide_eq_true hb
  refine TM.mem_widen' hlp fun hok => ?_
  have hokl : ell.ok = true := by
    simp only [TM.mul, TM.const, Bool.and_eq_true] at hok; exact hok.1
  have hD := D_pos
  have nl := Bl.norm_le_of_mem hℓ hokl
  have nw : ‖w‖ ≤ (((GI.one.sub c).nrm + R : ℕ) : ℝ) / D := by
    have e : w = (GI.one.sub c).val - δ := by rw [hwdef, GI.val_sub, GI.val_one]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := GI.norm_val_le (GI.one.sub c)
    push_cast; rw [add_div]; linarith
  set nL := ell.c.nrm + ell.r
  set nW := (GI.one.sub c).nrm + R
  have hxn : ‖w * ℓ‖ ≤ (nL : ℝ) / D * ((nW : ℝ) / D) := by
    rw [norm_mul, mul_comm]; exact mul_le_mul nl nw (norm_nonneg _) (by positivity)
  have hx1 : ‖w * ℓ‖ ≤ 1 := by
    refine hxn.trans ?_
    have : ((nL * nW : ℕ) : ℝ) ≤ ((D * D : ℕ) : ℝ) := by exact_mod_cast hb'
    push_cast at this
    rw [div_mul_div_comm, div_le_one (by positivity)]; exact this
  have hb2 := Complex.exp_bound hx1 (n := mφ + 1) (Nat.succ_pos mφ)
  have key : (Complex.exp (w * ℓ) - 1) / w -
      ℓ * ∑ i ∈ Finset.range mφ, (ℓ * w) ^ i / ((i + 1).factorial : ℂ) =
      (Complex.exp (w * ℓ) - ∑ i ∈ Finset.range (mφ + 1), (w * ℓ) ^ i / (i.factorial : ℂ)) / w := by
    rw [exp_sub_one_eq (w * ℓ) mφ]
    field_simp
    ring_nf
  rw [key, norm_div]
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [div_le_iff₀ hw0]
  refine hb2.trans ?_
  -- `‖w ℓ‖^{mφ+1} C ≤ (phiRem / D) ‖w‖`
  have hC : (0 : ℝ) ≤ (((mφ + 1).succ : ℕ) : ℝ) * (((mφ + 1).factorial : ℝ) * ((mφ + 1 : ℕ) : ℝ))⁻¹ := by
    positivity
  have e1 : ‖w * ℓ‖ ^ (mφ + 1) = ‖w‖ * (‖w‖ ^ mφ * ‖ℓ‖ ^ (mφ + 1)) := by
    rw [norm_mul]; ring
  rw [e1]
  have hwp : ‖w‖ ^ mφ ≤ ((nW : ℝ) / D) ^ mφ := pow_le_pow_left₀ (norm_nonneg _) nw _
  have hlp' : ‖ℓ‖ ^ (mφ + 1) ≤ ((nL : ℝ) / D) ^ (mφ + 1) := pow_le_pow_left₀ (norm_nonneg _) nl _
  have hF : 0 < D ^ (2 * mφ) * ((mφ + 1).factorial * (mφ + 1)) :=
    Nat.mul_pos (pow_pos D_natpos _) (Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos mφ))
  have hfl := natdiv_le (nL ^ (mφ + 1) * nW ^ mφ * (mφ + 2)) _ hF
  have hbound : ‖w‖ ^ mφ * ‖ℓ‖ ^ (mφ + 1) *
      ((((mφ + 1).succ : ℕ) : ℝ) * (((mφ + 1).factorial : ℝ) * ((mφ + 1 : ℕ) : ℝ))⁻¹) ≤
      (phiRem mφ nL nW : ℝ) / D := by
    calc _ ≤ ((nW : ℝ) / D) ^ mφ * ((nL : ℝ) / D) ^ (mφ + 1) *
          ((((mφ + 1).succ : ℕ) : ℝ) * (((mφ + 1).factorial : ℝ) * ((mφ + 1 : ℕ) : ℝ))⁻¹) := by
          gcongr
      _ = ((nL ^ (mφ + 1) * nW ^ mφ * (mφ + 2) : ℕ) : ℝ) /
            ((D ^ (2 * mφ) * ((mφ + 1).factorial * (mφ + 1)) : ℕ) : ℝ) / D := by
          have hD0 := D_ne
          push_cast
          rw [div_pow, div_pow]
          field_simp
          ring
      _ ≤ _ := by
          unfold phiRem
          push_cast at hfl ⊢
          exact div_le_div_of_nonneg_right hfl hD.le
  calc ‖w‖ * (‖w‖ ^ mφ * ‖ℓ‖ ^ (mφ + 1)) *
        ((((mφ + 1).succ : ℕ) : ℝ) * (((mφ + 1).factorial : ℝ) * ((mφ + 1 : ℕ) : ℝ))⁻¹) =
      ‖w‖ * (‖w‖ ^ mφ * ‖ℓ‖ ^ (mφ + 1) *
        ((((mφ + 1).succ : ℕ) : ℝ) * (((mφ + 1).factorial : ℝ) * ((mφ + 1 : ℕ) : ℝ))⁻¹)) := by ring
    _ ≤ ‖w‖ * ((phiRem mφ nL nW : ℝ) / D) := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = _ := by ring

def chi4T (m k K mφ : ℕ) (logs1 : List Bl) (logN1 : Bl) (logs3 : List Bl) (logN3 : Bl)
    (R : ℕ) (c : GI) : TM :=
  ((hzT m k K ((logs1.length * 4 + 1 : ℕ) / 4 : ℚ) logs1 R c (zetaW m k R logN1 c)).sub
    (hzT m k K ((logs1.length * 4 + 3 : ℕ) / 4 : ℚ) logs3 R c (zetaW m k R logN3 c))).add
    (TM.mul R (TM.sc R ((logs1.length * 4 + 3 : ℕ) : ℤ) 4 (zetaW m k R logN3 c))
      (phiT R c (logN1.sub logN3) mφ)).neg

def ccertOK (m k : ℕ) (logs1 : List Bl) (logN1 : Bl) (logs3 : List Bl) (logN3 : Bl) : Bool :=
  logsOK m k 1 4 0 logs1 && Bl.logOK m k (logs1.length * 4 + 1) 4 logN1 &&
    logsOK m k 3 4 0 logs3 && Bl.logOK m k (logs1.length * 4 + 3) 4 logN3 &&
    decide (logs3.length = logs1.length)

theorem chi4T_ok {m k K mφ : ℕ} {logs1 logs3 : List Bl} {logN1 logN3 : Bl} {R : ℕ} {c : GI}
    (h : (chi4T m k K mφ logs1 logN1 logs3 logN3 R c).ok = true) :
    (hzT m k K ((logs1.length * 4 + 1 : ℕ) / 4 : ℚ) logs1 R c (zetaW m k R logN1 c)).ok = true := by
  simp only [chi4T, TM.add, TM.sub, TM.neg, Bool.and_eq_true] at h
  exact h.1.1

theorem pole_diff {N : ℕ} {s : ℂ} (hs1 : s ≠ 1) :
    ((((N : ℝ) + 1 / 4 : ℝ) : ℂ)) ^ (1 - s) / (s - 1) -
      ((((N : ℝ) + 3 / 4 : ℝ) : ℂ)) ^ (1 - s) / (s - 1) =
    -((((N : ℝ) + 3 / 4 : ℝ) : ℂ) * ((((N : ℝ) + 3 / 4 : ℝ) : ℂ)) ^ (-s) *
      ((Complex.exp ((1 - s) * (((Real.log ((N : ℝ) + 1 / 4) : ℝ) : ℂ) -
        ((Real.log ((N : ℝ) + 3 / 4) : ℝ) : ℂ))) - 1) / (1 - s))) := by
  have hq1p : (0 : ℝ) < (N : ℝ) + 1 / 4 := by positivity
  have hq3p : (0 : ℝ) < (N : ℝ) + 3 / 4 := by positivity
  have hq10 : ((((N : ℝ) + 1 / 4 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hq1p.ne'
  have hq30 : ((((N : ℝ) + 3 / 4 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hq3p.ne'
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hw : (1 : ℂ) - s ≠ 0 := fun h => hs1 (by linear_combination -h)
  have c1 : ((((N : ℝ) + 1 / 4 : ℝ) : ℂ)) ^ (1 - s) =
      Complex.exp ((1 - s) * ((Real.log ((N : ℝ) + 1 / 4) : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hq10, ← Complex.ofReal_log hq1p.le]; ring_nf
  have c3 : ((((N : ℝ) + 3 / 4 : ℝ) : ℂ)) ^ (1 - s) =
      Complex.exp ((1 - s) * ((Real.log ((N : ℝ) + 3 / 4) : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hq30, ← Complex.ofReal_log hq3p.le]; ring_nf
  have c3' : ((((N : ℝ) + 3 / 4 : ℝ) : ℂ)) ^ (-s) =
      Complex.exp (-s * ((Real.log ((N : ℝ) + 3 / 4) : ℝ) : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hq30, ← Complex.ofReal_log hq3p.le]; ring_nf
  have eexp : Complex.exp ((1 - s) * ((Real.log ((N : ℝ) + 1 / 4) : ℝ) : ℂ)) =
      Complex.exp ((1 - s) * ((Real.log ((N : ℝ) + 3 / 4) : ℝ) : ℂ)) *
        Complex.exp ((1 - s) * (((Real.log ((N : ℝ) + 1 / 4) : ℝ) : ℂ) -
          ((Real.log ((N : ℝ) + 3 / 4) : ℝ) : ℂ))) := by
    rw [← Complex.exp_add]; ring_nf
  have eq3 : Complex.exp ((1 - s) * ((Real.log ((N : ℝ) + 3 / 4) : ℝ) : ℂ)) =
      ((((N : ℝ) + 3 / 4 : ℝ)) : ℂ) * Complex.exp (-s * ((Real.log ((N : ℝ) + 3 / 4) : ℝ) : ℂ)) := by
    have hl : Complex.exp (((Real.log ((N : ℝ) + 3 / 4) : ℝ) : ℂ)) = ((((N : ℝ) + 3 / 4 : ℝ)) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log hq3p]
    rw [← hl, ← Complex.exp_add]
    ring_nf
  rw [c1, c3, c3', eexp, eq3]
  field_simp
  ring

theorem mem_chi4T {m k K mφ : ℕ} {logs1 logs3 : List Bl} {logN1 logN3 : Bl}
    (hc : ccertOK m k logs1 logN1 logs3 logN3 = true) {R : ℕ} {c : GI} {δ : ℂ}
    (hδ : ‖δ‖ ≤ (R : ℝ) / D) (hs1 : c.val + δ ≠ 1) :
    TM.mem δ (hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) (c.val + δ) -
      hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) (c.val + δ))
      (chi4T m k K mφ logs1 logN1 logs3 logN3 R c) := by
  simp only [ccertOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hl1, hN1⟩, hl3⟩, hN3⟩, hlen⟩ := hc
  obtain ⟨hQ1, hL1⟩ := mem_log_q hN1
  obtain ⟨hQ3, hL3⟩ := mem_log_q hN3
  have hW1 : TM.mem δ ((((logs1.length : ℝ) + ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : ℂ) ^
      (-(c.val + δ))) (zetaW m k R logN1 c) := TM.mem_cpow hδ hQ1 hL1 (Bl.mem_bcpow m k hQ1 hL1 c)
  have hW3 : TM.mem δ ((((logs1.length : ℝ) + ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : ℂ) ^
      (-(c.val + δ))) (zetaW m k R logN3 c) := TM.mem_cpow hδ hQ3 hL3 (Bl.mem_bcpow m k hQ3 hL3 c)
  have hW3' : TM.mem δ ((((logs3.length : ℝ) + ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) : ℂ) ^
      (-(c.val + δ))) (zetaW m k R logN3 c) := by rw [hlen]; exact hW3
  have hq1 : (((logs1.length * 4 + 1 : ℕ) / 4 : ℚ) : ℝ) =
      (logs1.length : ℝ) + ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) := by push_cast; ring
  have hq3 : (((logs1.length * 4 + 3 : ℕ) / 4 : ℚ) : ℝ) =
      (logs3.length : ℝ) + ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) := by rw [hlen]; push_cast; ring
  have hH1 := mem_hzT (K := K) hδ hl1 one_pos (by norm_num) hq1 hW1
  have hH3 := mem_hzT (K := K) hδ hl3 (by norm_num) (by norm_num) hq3 hW3'
  have hℓ := Bl.mem_sub hL1 hL3
  have hw : 1 - (c.val + δ) ≠ 0 := fun h => hs1 (by linear_combination -h)
  have hφ := mem_phiT hδ hℓ mφ hw
  have hM : TM.mem δ _ (chi4T m k K mφ logs1 logN1 logs3 logN3 R c) :=
    TM.mem_add (TM.mem_sub hH1 hH3)
      (TM.mem_neg (TM.mem_mul hδ (TM.mem_sc hδ ((logs1.length * 4 + 3 : ℕ) : ℤ) 4 hW3) hφ))
  intro hok
  obtain ⟨-, hpos, hK1, -⟩ := hzT_ok (chi4T_ok hok)
  have hKr := re_gt (K := K) hδ hpos
  refine TM.mem_congr ?_ hM hok
  have e14 : ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4 := by norm_num
  have e34 : ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = 3 / 4 := by norm_num
  have e43 : ((((logs1.length * 4 + 3 : ℕ) : ℤ) : ℝ) / ((4 : ℕ) : ℝ) : ℝ) =
      (logs1.length : ℝ) + 3 / 4 := by push_cast; ring
  rw [e14, e34, e43, hlen,
    hurwitzZeta_eq_em (by norm_num) (by norm_num) logs1.length hK1 hs1 hKr,
    hurwitzZeta_eq_em (by norm_num) (by norm_num) logs1.length hK1 hs1 hKr]
  have hp := pole_diff (N := logs1.length) hs1
  linear_combination hp

/-! ### Leaf tests -/

def zetaLeaf (m k K : ℕ) (logs : List Bl) (logN : Bl) (x y : ℤ) (w h : ℕ) : Bool :=
  TM.nz (rectR w h) (zetaT m k K logs logN (rectR w h) (rectC x y w h))

theorem zetaLeaf_sound {m k K : ℕ} {logs : List Bl} {logN : Bl}
    (hc : zcertOK m k logs logN = true) (x y : ℤ) (w h : ℕ)
    (hl : zetaLeaf m k K logs logN x y w h = true) (s : ℂ) (hs : inRect x y w h s) :
    s ≠ 1 → riemannZeta s ≠ 0 := by
  intro hs1
  have hδ := norm_sub_rectC_le hs
  have e : (rectC x y w h).val + (s - (rectC x y w h).val) = s := by ring
  have hm := mem_zetaT (K := K) hc hδ (by rw [e]; exact hs1)
  rw [e] at hm
  have hne := TM.ne_zero_of_nz hδ hm hl
  exact fun h0 => hne (by rw [h0, mul_zero])

def chi4Leaf (m k K mφ : ℕ) (logs1 : List Bl) (logN1 : Bl) (logs3 : List Bl) (logN3 : Bl)
    (x y : ℤ) (w h : ℕ) : Bool :=
  TM.nz (rectR w h) (chi4T m k K mφ logs1 logN1 logs3 logN3 (rectR w h) (rectC x y w h))

theorem chi4Leaf_sound {m k K mφ : ℕ} {logs1 logs3 : List Bl} {logN1 logN3 : Bl}
    (hc : ccertOK m k logs1 logN1 logs3 logN3 = true) (x y : ℤ) (w h : ℕ)
    (hl : chi4Leaf m k K mφ logs1 logN1 logs3 logN3 x y w h = true) (s : ℂ)
    (hs : inRect x y w h s) : s ≠ 1 → LFunction chi4 s ≠ 0 := by
  intro hs1
  have hδ := norm_sub_rectC_le hs
  have e : (rectC x y w h).val + (s - (rectC x y w h).val) = s := by ring
  have hm := mem_chi4T (K := K) (mφ := mφ) hc hδ (by rw [e]; exact hs1)
  rw [e] at hm
  have hne := TM.ne_zero_of_nz hδ hm hl
  rw [LFunction_chi4_eq]
  have h4 : (4 : ℂ) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact Complex.exp_ne_zero _
  exact mul_ne_zero h4 hne

end RiemannLab.Cert
