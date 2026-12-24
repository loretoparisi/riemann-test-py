import RiemannLab.EM.Bound
import RiemannLab.EM.Chi4
import RiemannLab.EM.BoxOps

/-!
# Box evaluator for `ζ(s, a)`, `ζ(s)`, `L(s, χ₋₄)` by Euler–Maclaurin (Step 4, Track 2, PR 2)

`hurwitzEMBox pr K a c S` encloses `hurwitzZeta a s` for every `s ∈ S`, with
`N = c.logs.length` terms and `K` corrections (`1 ≤ K ≤ 8`, Bernoulli numbers from `bernTab`):

* `(n + a)^{-s}` for `n < N` by `cpowNegBox` with the untrusted log intervals `c.logs`,
  checked by `logCheck` (`sumPowBox`, `sumPowOK`);
* `W ∋ (N + a)^{-s}` (log interval `c.logN`), `(N+a)^{1-s}/(s-1) = q W (s-1)⁻¹` with `CB.inv`,
  `(N+a)^{-s-2j-1} = W / q^{2j+1}` (`corrBox`), `q = N + a ∈ ℚ`;
* the remainder: `widen` by `remBound = |B_{2K}|/(2K)! · Π_{i<2K} ‖S + i‖ · ‖W‖ /
  (q^{2K-1} (S.re.lo + 2K - 1))` (`norm_emRem_le`).

All side conditions are in the `Bool` `hurwitzEMOK` (discharged by `decide +kernel`).
`zetaEMBox` (`a = 1`) and `lchi4EMBox` (`4^{-s}(ζ(s,1/4) - ζ(s,3/4))`) are the bridges (c).

**Status.** Definitions are complete and computable; theorems are proved (no `sorry`).
-/

namespace RiemannLab.EM

open RiemannLab.Interval CB Complex HurwitzZeta DirichletCharacter

/-- Precision parameters of `cexpBox`: rounding `2^{-p}`, Taylor order `m`, scaling `2^{-k}`. -/
structure Prec where
  p : ℕ
  m : ℕ
  k : ℕ
  deriving Repr

/-- Untrusted certificate for one Hurwitz parameter `a`: `logs[n] ∋ log (n + a)` for `n < N`
(so `N = logs.length`) and `logN ∋ log (N + a)`. -/
structure HzCert where
  logs : List QI
  logN : QI
  deriving Repr

def zeroB : CB := ofRat 0 0

/-- Encloses `Σ_{i < |Ls|} (n + i + a)^{-s}` when `sumPowOK pr a S n Ls`. -/
def sumPowBox (pr : Prec) (S : CB) : List QI → CB
  | [] => zeroB
  | L :: Ls => ((cpowNegBox pr.p pr.m pr.k L S).add (sumPowBox pr S Ls)).round pr.p

def sumPowOK (pr : Prec) (a : ℚ) (S : CB) : ℕ → List QI → Bool
  | _, [] => true
  | n, L :: Ls => logCheck pr.p pr.m pr.k ((n : ℚ) + a) L.lo L.hi && cpowOK pr.k L S &&
      sumPowOK pr a S (n + 1) Ls

/-- Encloses `poch s n = s (s+1) ⋯ (s+n-1)`. -/
def pochBox (pr : Prec) (S : CB) : ℕ → CB
  | 0 => one
  | n + 1 => ((pochBox pr S n).mul (S.add (ofRat n 0))).round pr.p

/-- Upper bound for `‖poch s n‖` on `S`. -/
def pochNorm (S : CB) : ℕ → ℚ
  | 0 => 1
  | n + 1 => pochNorm S n * (S.add (ofRat n 0)).normBound

/-- Encloses `Σ_{j<K} B_{2j+2}/(2j+2)! (s)_{2j+1} q^{-s-2j-1}` given `W ∋ q^{-s}`. -/
def corrBox (pr : Prec) (S W : CB) (q : ℚ) : ℕ → CB
  | 0 => zeroB
  | j + 1 => ((corrBox pr S W q j).add (((pochBox pr S (2 * j + 1)).mul W).smul
      (bernTab (2 * j + 2) / (((2 * j + 2).factorial : ℚ) * q ^ (2 * j + 1))))).round pr.p

/-- Encloses `emMain s a N K`, `N = c.logs.length`. -/
def emMainBox (pr : Prec) (K : ℕ) (a : ℚ) (c : HzCert) (S : CB) : CB :=
  let q : ℚ := (c.logs.length : ℚ) + a
  let W := cpowNegBox pr.p pr.m pr.k c.logN S
  ((((sumPowBox pr S c.logs).add (((W.smul q).mul (inv (S.sub one))).round pr.p)).add
    (W.smul (1 / 2))).add (corrBox pr S W q K)).round pr.p

/-- Upper bound for `‖emRem s a N K‖` on `S` (`norm_emRem_le`). -/
def remBound (pr : Prec) (K : ℕ) (a : ℚ) (c : HzCert) (S : CB) : ℚ :=
  let q : ℚ := (c.logs.length : ℚ) + a
  let W := cpowNegBox pr.p pr.m pr.k c.logN S
  |bernTab (2 * K)| / ((2 * K).factorial : ℚ) * pochNorm S (2 * K) * W.normBound /
    (q ^ (2 * K - 1) * (S.re.lo + 2 * K - 1))

def hurwitzEMBox (pr : Prec) (K : ℕ) (a : ℚ) (c : HzCert) (S : CB) : CB :=
  (emMainBox pr K a c S).widen (remBound pr K a c S)

/-- All side conditions of `mem_hurwitzEMBox`. -/
def hurwitzEMOK (pr : Prec) (K : ℕ) (a : ℚ) (c : HzCert) (S : CB) : Bool :=
  decide (0 < a ∧ a ≤ 1 ∧ 1 ≤ K ∧ K ≤ 8 ∧ 0 < S.re.lo + 2 * K - 1) &&
    sumPowOK pr a S 0 c.logs &&
    logCheck pr.p pr.m pr.k ((c.logs.length : ℚ) + a) c.logN.lo c.logN.hi &&
    cpowOK pr.k c.logN S && invOK (S.sub one)

/-! ### Soundness -/

theorem mem_sumPowBox (pr : Prec) {a : ℚ} (ha : 0 < a) {s : ℂ} {S : CB} (hs : mem s S) :
    ∀ (n : ℕ) (Ls : List QI), sumPowOK pr a S n Ls = true →
      mem (∑ i ∈ Finset.range Ls.length, ((((n + i : ℕ) : ℝ) + (a : ℝ) : ℝ) : ℂ) ^ (-s))
        (sumPowBox pr S Ls) := by
  intro n Ls
  induction Ls generalizing n with
  | nil =>
    intro _
    simpa [sumPowBox, zeroB] using CB.mem_ofRat 0 0
  | cons L Ls ih =>
    intro h
    simp only [sumPowOK, Bool.and_eq_true] at h
    obtain ⟨⟨hlog, hcp⟩, hrest⟩ := h
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hL : L.mem (Real.log (((n + 0 : ℕ) : ℝ) + (a : ℝ))) := by
      have := log_mem_of_logCheck hlog
      push_cast at this ⊢
      simpa using this
    have hpos : (0 : ℝ) < ((n + 0 : ℕ) : ℝ) + (a : ℝ) := by positivity
    have h0 := mem_cpowNegBox_real pr.p pr.m pr.k hpos hL hs hcp
    have h1 := ih (n + 1) hrest
    have e : ∀ i : ℕ, n + (i + 1) = n + 1 + i := fun i => by omega
    simp only [List.length_cons, sumPowBox]
    rw [Finset.sum_range_succ', add_comm]
    rw [Finset.sum_congr rfl (fun i _ => by rw [e i])]
    exact mem_round _ (mem_add h0 h1)

theorem mem_pochBox (pr : Prec) {s : ℂ} {S : CB} (hs : mem s S) (n : ℕ) :
    mem (poch s n) (pochBox pr S n) := by
  induction n with
  | zero => simpa [poch, pochBox] using mem_one
  | succ n ih =>
    simp only [poch, pochBox, Finset.prod_range_succ]
    refine mem_round _ (mem_mul ih ?_)
    have := mem_add hs (CB.mem_ofRat n 0)
    simpa using this

theorem norm_poch_le_pochNorm {s : ℂ} {S : CB} (hs : mem s S) (n : ℕ) :
    ‖poch s n‖ ≤ (pochNorm S n : ℝ) := by
  induction n with
  | zero => simp [poch, pochNorm]
  | succ n ih =>
    simp only [poch, pochNorm, Finset.prod_range_succ] at ih ⊢
    have hb := norm_le_normBound (mem_add hs (CB.mem_ofRat n 0))
    simp only [Rat.cast_natCast, Rat.cast_zero, zero_mul, add_zero] at hb
    rw [norm_mul]; push_cast
    exact mul_le_mul ih hb (norm_nonneg _) ((norm_nonneg _).trans ih)

theorem mem_corrBox (pr : Prec) {s : ℂ} {S W : CB} {q : ℚ} (hq : 0 < q) (hs : mem s S)
    (hW : mem (((q : ℝ) : ℂ) ^ (-s)) W) {K : ℕ} (hK : K ≤ 8) :
    mem (∑ j ∈ Finset.range K, (bernoulli (2 * j + 2) : ℂ) / ((2 * j + 2).factorial : ℂ) *
        poch s (2 * j + 1) * (((q : ℝ) : ℂ)) ^ (-s - ((2 * j + 1 : ℕ) : ℂ)))
      (corrBox pr S W q K) := by
  induction K with
  | zero => simpa [corrBox, zeroB] using CB.mem_ofRat 0 0
  | succ j ih =>
    rw [Finset.sum_range_succ]
    simp only [corrBox]
    refine mem_round _ (mem_add (ih (by omega)) ?_)
    have hm := mem_smul (bernTab (2 * j + 2) / (((2 * j + 2).factorial : ℚ) * q ^ (2 * j + 1)))
      (mem_mul (mem_pochBox pr hs (2 * j + 1)) hW)
    convert hm using 1
    have hq0 : (((q : ℝ) : ℂ)) ≠ 0 := by
      have : (0 : ℝ) < q := by exact_mod_cast hq
      exact_mod_cast this.ne'
    rw [Complex.cpow_sub _ _ hq0, Complex.cpow_natCast, bernTab_eq (by omega)]
    have hf : ((2 * j + 2).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    have hp : (((q : ℝ) : ℂ)) ^ (2 * j + 1) ≠ 0 := pow_ne_zero _ hq0
    push_cast
    push_cast at hp
    field_simp

theorem mem_emMainBox (pr : Prec) {K : ℕ} {a : ℚ} {c : HzCert} {s : ℂ} {S : CB} (hs : mem s S)
    (hok : hurwitzEMOK pr K a c S = true) :
    mem (emMain s (a : ℝ) c.logs.length K) (emMainBox pr K a c S) := by
  simp only [hurwitzEMOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨ha, ha1, hK1, hK8, hre⟩, hsp⟩, hlc⟩, hcp⟩, hinv⟩ := hok
  set q : ℚ := (c.logs.length : ℚ) + a with hqdef
  have hq : 0 < q := by positivity
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hx : ((c.logs.length : ℝ) + (a : ℝ)) = (q : ℝ) := by rw [hqdef]; push_cast; ring
  have hL : c.logN.mem (Real.log (q : ℝ)) := log_mem_of_logCheck hlc
  have hW := mem_cpowNegBox_real pr.p pr.m pr.k hqR hL hs hcp
  have hq0 : (((q : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hqR.ne'
  have hsum := mem_sumPowBox pr ha hs 0 c.logs hsp
  simp only [zero_add] at hsum
  have hmid : mem ((((q : ℝ) : ℂ)) ^ (1 - s) / (s - 1))
      ((((cpowNegBox pr.p pr.m pr.k c.logN S).smul q).mul (inv (S.sub one))).round pr.p) := by
    refine mem_round _ ?_
    have h := mem_mul (mem_smul q hW) (mem_inv (mem_sub hs mem_one) hinv)
    convert h using 1
    rw [sub_eq_add_neg (1 : ℂ) s, Complex.cpow_add _ _ hq0, Complex.cpow_one, div_eq_mul_inv]
    push_cast; ring
  have hhalf := mem_smul (1 / 2) hW
  have hcorr := mem_corrBox pr hq hs hW hK8 (K := K)
  unfold emMain emMainBox
  rw [hx]
  refine mem_round _ (mem_add (mem_add (mem_add hsum hmid) ?_) hcorr)
  convert hhalf using 1
  push_cast; ring

theorem norm_emRem_le_remBound (pr : Prec) {K : ℕ} {a : ℚ} {c : HzCert} {s : ℂ} {S : CB}
    (hs : mem s S) (hok : hurwitzEMOK pr K a c S = true) :
    ‖emRem s (a : ℝ) c.logs.length K‖ ≤ (remBound pr K a c S : ℝ) := by
  simp only [hurwitzEMOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨ha, ha1, hK1, hK8, hre⟩, hsp⟩, hlc⟩, hcp⟩, hinv⟩ := hok
  set q : ℚ := (c.logs.length : ℚ) + a with hqdef
  have hq : 0 < q := by positivity
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hx : ((c.logs.length : ℝ) + (a : ℝ)) = (q : ℝ) := by rw [hqdef]; push_cast; ring
  have hL : c.logN.mem (Real.log (q : ℝ)) := log_mem_of_logCheck hlc
  have hW := norm_le_normBound (mem_cpowNegBox_real pr.p pr.m pr.k hqR hL hs hcp)
  have hre' : (0 : ℝ) < (S.re.lo : ℝ) + 2 * K - 1 := by exact_mod_cast hre
  have hlo : (S.re.lo : ℝ) ≤ s.re := hs.1.1
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hsre : 1 - 2 * (K : ℝ) < s.re := by linarith
  have hP := norm_poch_le_pochNorm hs (2 * K)
  have hB : bernTab (2 * K) = bernoulli (2 * K) := bernTab_eq (by omega)
  refine (norm_emRem_le ha' c.logs.length hK1 hsre).trans ?_
  rw [hx]
  unfold remBound
  rw [← hqdef, hB]
  push_cast
  have hX : (0 : ℝ) < (q : ℝ) ^ (2 * K - 1) := by positivity
  have hP0 : (0 : ℝ) ≤ (pochNorm S (2 * K) : ℝ) := (norm_nonneg _).trans hP
  push_cast at hW
  have hN0 : (0 : ℝ) ≤ ((cpowNegBox pr.p pr.m pr.k c.logN S).normBound : ℝ) :=
    (norm_nonneg _).trans hW
  gcongr

theorem mem_hurwitzEMBox (pr : Prec) {K : ℕ} {a : ℚ} {c : HzCert} {s : ℂ} {S : CB}
    (hs : mem s S) (hok : hurwitzEMOK pr K a c S = true) :
    mem (hurwitzZeta ((a : ℝ) : UnitAddCircle) s) (hurwitzEMBox pr K a c S) := by
  have hok' := hok
  simp only [hurwitzEMOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
  obtain ⟨⟨⟨⟨⟨ha, ha1, hK1, hK8, hre⟩, hsp⟩, hlc⟩, hcp⟩, hinv⟩ := hok'
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1' : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hre' : (0 : ℝ) < (S.re.lo : ℝ) + 2 * K - 1 := by exact_mod_cast hre
  have hlo : (S.re.lo : ℝ) ≤ s.re := hs.1.1
  have hsre : 1 - 2 * (K : ℝ) < s.re := by linarith
  have hs1 : s ≠ 1 := sub_ne_zero.mp (ne_zero_of_invOK (mem_sub hs mem_one) hinv)
  rw [hurwitzZeta_eq_em ha' ha1' c.logs.length hK1 hs1 hsre]
  refine mem_widen (mem_emMainBox pr hs hok) ?_
  rw [add_sub_cancel_left]
  exact norm_emRem_le_remBound pr hs hok

/-! ### Bridges (c): `ζ(s)` and `L(s, χ₋₄)` -/

def zetaEMBox (pr : Prec) (K : ℕ) (c : HzCert) (S : CB) : CB := hurwitzEMBox pr K 1 c S

def zetaEMOK (pr : Prec) (K : ℕ) (c : HzCert) (S : CB) : Bool := hurwitzEMOK pr K 1 c S

theorem mem_zetaEMBox (pr : Prec) {K : ℕ} {c : HzCert} {s : ℂ} {S : CB} (hs : mem s S)
    (hok : zetaEMOK pr K c S = true) : mem (riemannZeta s) (zetaEMBox pr K c S) := by
  have h := mem_hurwitzEMBox pr (K := K) (a := 1) (c := c) hs hok
  rw [Rat.cast_one, AddCircle.coe_period, hurwitzZeta_zero] at h
  unfold zetaEMBox
  exact h

/-- Encloses `L(s, χ₋₄) = 4^{-s}(ζ(s,1/4) - ζ(s,3/4))`; `log4 ∋ log 4`. -/
def lchi4EMBox (pr : Prec) (K : ℕ) (c1 c3 : HzCert) (log4 : QI) (S : CB) : CB :=
  ((cpowNegBox pr.p pr.m pr.k log4 S).mul
    ((hurwitzEMBox pr K (1 / 4) c1 S).sub (hurwitzEMBox pr K (3 / 4) c3 S))).round pr.p

def lchi4EMOK (pr : Prec) (K : ℕ) (c1 c3 : HzCert) (log4 : QI) (S : CB) : Bool :=
  hurwitzEMOK pr K (1 / 4) c1 S && hurwitzEMOK pr K (3 / 4) c3 S &&
    logCheck pr.p pr.m pr.k 4 log4.lo log4.hi && cpowOK pr.k log4 S

theorem mem_lchi4EMBox (pr : Prec) {K : ℕ} {c1 c3 : HzCert} {log4 : QI} {s : ℂ} {S : CB}
    (hs : mem s S) (hok : lchi4EMOK pr K c1 c3 log4 S = true) :
    mem (LFunction chi4 s) (lchi4EMBox pr K c1 c3 log4 S) := by
  simp only [lchi4EMOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨h1, h3⟩, hlc⟩, hcp⟩ := hok
  have hL : log4.mem (Real.log ((4 : ℕ) : ℝ)) := by
    have := log_mem_of_logCheck hlc
    norm_num at this ⊢
    exact this
  have h4 := mem_cpowNegBox pr.p pr.m pr.k (n := 4) (by norm_num) hL hs hcp
  have hz1 := mem_hurwitzEMBox pr hs h1
  have hz3 := mem_hurwitzEMBox pr hs h3
  have e1 : (((1 / 4 : ℚ) : ℝ)) = 1 / 4 := by norm_num
  have e3 : (((3 / 4 : ℚ) : ℝ)) = 3 / 4 := by norm_num
  rw [e1] at hz1
  rw [e3] at hz3
  have e4 : ((4 : ℕ) : ℂ) = 4 := by norm_num
  rw [e4] at h4
  rw [LFunction_chi4_eq]
  exact mem_round pr.p (mem_mul h4 (mem_sub hz1 hz3))

end RiemannLab.EM
