import RiemannLab.EM.Eval

/-!
# Demo: certified values of `ζ` and `L(·, χ₋₄)` on the critical line (Step 4, Track 2, PR 2)

Kernel-checked (`decide +kernel`, no `native_decide`) runs of the Euler–Maclaurin box evaluator
of `Eval.lean`, with `N = 10` terms, `K = 6` corrections (mpmath remainder bound `≈ 1e-8`), precision
`p = 80`, Taylor order `12`, scaling `2^{-8}`; the log intervals (width `≈ 3·10^{-18}`) were produced
by mpmath (untrusted; `scripts`: see the PR description) and are checked by `logCheck`.

* `zeta_half_14`: `‖ζ(1/2 + 14i) - (0.022241143 - 0.103258123 i)‖ ≤ 10^{-6}`
  (mpmath: `ζ(1/2+14i) = 0.0222411426… - 0.1032581232… i`).
* `zeta_near_first_zero`: `‖ζ(1/2 + 14.134725 i)‖ < 10^{-5}` (mpmath: `1.12·10^{-7}`).
* `lchi4_near_first_zero`: `‖L(1/2 + 6.020949 i, χ₋₄)‖ < 10^{-5}` (mpmath: `1.25·10^{-7}`).

**Status.** Proved (no `sorry`; the soundness lemmas `mem_zetaEMBox`, `mem_lchi4EMBox` and their
dependencies are fully proved). Each theorem needs `maxHeartbeats 0` and minutes of kernel time:
in `ℚ` box arithmetic one 12-step Taylor block alone takes ~0.3 s in the kernel, against < 10 ms
for the same block in fixed-point `Int`. The evaluators of `Cert/Ball.lean`, `Cert/TM.lean`,
`Cert/EM.lean` use fixed point and need ~0.15 s per Euler–Maclaurin evaluation of `ζ`.
-/

namespace RiemannLab.EM

open RiemannLab.Interval CB Complex DirichletCharacter

def demoPrec : Prec := ⟨80, 12, 8⟩

def certZeta : HzCert where
  logs := [⟨-1 / 10 ^ 18, 1 / 10 ^ 18⟩,
    ⟨693147180559945308 / 10 ^ 18, 693147180559945311 / 10 ^ 18⟩,
    ⟨1098612288668109690 / 10 ^ 18, 1098612288668109693 / 10 ^ 18⟩,
    ⟨1386294361119890617 / 10 ^ 18, 1386294361119890620 / 10 ^ 18⟩,
    ⟨1609437912434100373 / 10 ^ 18, 1609437912434100376 / 10 ^ 18⟩,
    ⟨1791759469228054999 / 10 ^ 18, 1791759469228055002 / 10 ^ 18⟩,
    ⟨1945910149055313304 / 10 ^ 18, 1945910149055313307 / 10 ^ 18⟩,
    ⟨2079441541679835927 / 10 ^ 18, 2079441541679835930 / 10 ^ 18⟩,
    ⟨2197224577336219381 / 10 ^ 18, 2197224577336219384 / 10 ^ 18⟩,
    ⟨2302585092994045683 / 10 ^ 18, 2302585092994045686 / 10 ^ 18⟩]
  logN := ⟨2397895272798370543 / 10 ^ 18, 2397895272798370546 / 10 ^ 18⟩

def certQ1 : HzCert where
  logs := [⟨-1386294361119890620 / 10 ^ 18, -1386294361119890617 / 10 ^ 18⟩,
    ⟨223143551314209754 / 10 ^ 18, 223143551314209757 / 10 ^ 18⟩,
    ⟨810930216216328762 / 10 ^ 18, 810930216216328765 / 10 ^ 18⟩,
    ⟨1178654996341646116 / 10 ^ 18, 1178654996341646119 / 10 ^ 18⟩,
    ⟨1446918982936325460 / 10 ^ 18, 1446918982936325463 / 10 ^ 18⟩,
    ⟨1658228076603532376 / 10 ^ 18, 1658228076603532379 / 10 ^ 18⟩,
    ⟨1832581463748310129 / 10 ^ 18, 1832581463748310132 / 10 ^ 18⟩,
    ⟨1981001468866583407 / 10 ^ 18, 1981001468866583410 / 10 ^ 18⟩,
    ⟨2110213200346589615 / 10 ^ 18, 2110213200346589618 / 10 ^ 18⟩,
    ⟨2224623551524333824 / 10 ^ 18, 2224623551524333827 / 10 ^ 18⟩]
  logN := ⟨2327277705584417184 / 10 ^ 18, 2327277705584417187 / 10 ^ 18⟩

def certQ3 : HzCert where
  logs := [⟨-287682072451780929 / 10 ^ 18, -287682072451780926 / 10 ^ 18⟩,
    ⟨559615787935422685 / 10 ^ 18, 559615787935422688 / 10 ^ 18⟩,
    ⟨1011600911678479924 / 10 ^ 18, 1011600911678479927 / 10 ^ 18⟩,
    ⟨1321755839982319446 / 10 ^ 18, 1321755839982319449 / 10 ^ 18⟩,
    ⟨1558144618046549840 / 10 ^ 18, 1558144618046549843 / 10 ^ 18⟩,
    ⟨1749199854809259070 / 10 ^ 18, 1749199854809259073 / 10 ^ 18⟩,
    ⟨1909542504884438454 / 10 ^ 18, 1909542504884438457 / 10 ^ 18⟩,
    ⟨2047692843365255626 / 10 ^ 18, 2047692843365255629 / 10 ^ 18⟩,
    ⟨2169053700369523059 / 10 ^ 18, 2169053700369523062 / 10 ^ 18⟩,
    ⟨2277267285009755807 / 10 ^ 18, 2277267285009755810 / 10 ^ 18⟩]
  logN := ⟨2374905754573671803 / 10 ^ 18, 2374905754573671806 / 10 ^ 18⟩

def log4QI : QI := ⟨1386294361119890617 / 10 ^ 18, 1386294361119890620 / 10 ^ 18⟩

set_option maxHeartbeats 0 in
theorem zeta_half_14 :
    ‖riemannZeta (1 / 2 + 14 * I) -
        ((22241143 / 10 ^ 9 : ℂ) + (-103258123 / 10 ^ 9 : ℂ) * I)‖ ≤ 1 / 10 ^ 6 := by
  have hs : mem (1 / 2 + 14 * I) (ofRat (1 / 2) 14) := by
    have := CB.mem_ofRat (1 / 2) 14
    push_cast at this
    exact this
  have hz := mem_zetaEMBox demoPrec (K := 6) (c := certZeta) hs (by decide +kernel)
  have hw := CB.norm_sub_le_of_within (a := 22241143 / 10 ^ 9) (b := -103258123 / 10 ^ 9)
    (e := 1 / (2 * 10 ^ 6)) hz (by decide +kernel)
  push_cast at hw
  convert hw using 1
  norm_num

set_option maxHeartbeats 0 in
theorem zeta_near_first_zero :
    ‖riemannZeta (1 / 2 + (14134725 / 10 ^ 6 : ℂ) * I)‖ < 1 / 10 ^ 5 := by
  have hs : mem (1 / 2 + (14134725 / 10 ^ 6 : ℂ) * I) (ofRat (1 / 2) (14134725 / 10 ^ 6)) := by
    have := CB.mem_ofRat (1 / 2) (14134725 / 10 ^ 6)
    push_cast at this
    exact this
  have hz := mem_zetaEMBox demoPrec (K := 6) (c := certZeta) hs (by decide +kernel)
  have hn := CB.norm_le_normBound hz
  have hb : (zetaEMBox demoPrec 6 certZeta (ofRat (1 / 2) (14134725 / 10 ^ 6))).normBound <
      1 / 10 ^ 5 := by decide +kernel
  have hb' := (Rat.cast_lt (K := ℝ)).mpr hb
  have h5 : ((1 / 10 ^ 5 : ℚ) : ℝ) = 1 / 10 ^ 5 := by norm_num
  rw [h5] at hb'
  exact lt_of_le_of_lt hn hb'

set_option maxHeartbeats 0 in
theorem lchi4_near_first_zero :
    ‖LFunction chi4 (1 / 2 + (6020949 / 10 ^ 6 : ℂ) * I)‖ < 1 / 10 ^ 5 := by
  have hs : mem (1 / 2 + (6020949 / 10 ^ 6 : ℂ) * I) (ofRat (1 / 2) (6020949 / 10 ^ 6)) := by
    have := CB.mem_ofRat (1 / 2) (6020949 / 10 ^ 6)
    push_cast at this
    exact this
  have hz := mem_lchi4EMBox demoPrec (K := 6) (c1 := certQ1) (c3 := certQ3) (log4 := log4QI) hs
    (by decide +kernel)
  have hn := CB.norm_le_normBound hz
  have hb : (lchi4EMBox demoPrec 6 certQ1 certQ3 log4QI (ofRat (1 / 2) (6020949 / 10 ^ 6))).normBound <
      1 / 10 ^ 5 := by decide +kernel
  have hb' := (Rat.cast_lt (K := ℝ)).mpr hb
  have h5 : ((1 / 10 ^ 5 : ℚ) : ℝ) = 1 / 10 ^ 5 := by norm_num
  rw [h5] at hb'
  exact lt_of_le_of_lt hn hb'

end RiemannLab.EM
