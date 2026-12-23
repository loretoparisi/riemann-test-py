"""S3.4 wave 5, target T3a: the explicit constant `towerConst` of `tower_tail_grh_explicit` against the data
(numerical evidence, not proof).

For a Dirichlet character chi != 1, 3/4 < alpha' < alpha <= 1 and n >= 1 the Lean target is

  sum_(m >= n) |c_m(alpha)|^2 <= towerConst(chi, alpha, I(alpha')) n^(2alpha' - 2alpha),
  towerConst(chi, alpha, I) = 2 Cp^2 ((6 + S^2/(2alpha - 1)) (I + 1) + 81/(2alpha - 5/4)),
  Cp = 3 + 21 zeta(2) + 3 |C_chi|,   S = zeta(2) + |C_chi|,   C_chi = 1/L(1, chi),

with I(alpha') = int_0^oo |f_chi|^2 x^(1-2alpha') dx = C(alpha') = T_0(alpha') under GRH. I(alpha') is read off the
data: T_0 at alpha' when alpha' is a grid alpha (wave 1 or wave 4 cell), else the counterterm fit of
`s34_constants.counterterm_fit`. The empirical constant is C_emp_raw(alpha, alpha') = max_(1 <= n <= nmax) T_n
n^(2alpha - 2alpha') (`constants_<label>.json:C_emp`, column C_raw). zeta is n/a (the target is for chi != 1).

Run: python -m riemann_lab.s34_explicit      -> results/s34/wave5/explicit_constant.json
"""
from __future__ import annotations

import json
import math
from pathlib import Path

from . import s34_constants as K

ZETA2 = math.pi ** 2 / 6
WAVE5 = K.OUT / K.WAVE
LABELS = ("chi4", "chi3_1", "chi5_2", "chi5_1", "chi7_2", "chi7_3", "chi8a", "chi8b", "chi11_5", "chi13_1", "chi13_6")
WAVE1_ALPHAS = ("0.80", "0.85", "0.90", "0.95", "1.00")


def Cp_of(inv_L1_abs: float) -> float:
    """Cp = 3/2 (2 + 4 (2 zeta(2)) + 2 (3 zeta(2) + |C_chi|)) = 3 + 21 zeta(2) + 3 |C_chi|."""
    return 3 + 21 * ZETA2 + 3 * inv_L1_abs


def S_of(inv_L1_abs: float) -> float:
    """Half-moment S = zeta(2) + |C_chi|."""
    return ZETA2 + inv_L1_abs


def tower_const(alpha: float, I: float, inv_L1_abs: float) -> float:
    """towerConst(chi, alpha, I) of `tower_tail_grh_explicit` (lean_targets.md, T3a)."""
    Cp, S = Cp_of(inv_L1_abs), S_of(inv_L1_abs)
    return 2 * Cp ** 2 * ((6 + S ** 2 / (2 * alpha - 1)) * (I + 1) + 81 / (2 * alpha - 1.25))


def load(label: str) -> dict:
    return json.loads((WAVE5 / f"constants_{label}.json").read_text())


def I_lookup(rec: dict):
    """I(alpha'): measured T_0 at alpha' if a cell has alpha == alpha' (to 1e-9), else the counterterm fit."""
    grid = {}
    for c in rec["cells"].values():
        grid.setdefault(round(c["alpha"], 9), c["T_0"])     # first occurrence (wave 1 before wave 4 alpha = 1)
    fit = rec["counterterm_fit"]

    def I_of(ap: float) -> tuple[float, str]:
        key = round(ap, 9)
        if key in grid:
            return grid[key], "T_0"
        return K.counterterm_at(fit, ap), "fit"
    return I_of


def label_rows(label: str, rec: dict | None = None) -> dict:
    """towerConst against C_emp_raw for every wave 1 cell (alpha, alpha') of `label`."""
    rec = load(label) if rec is None else rec
    inv = rec["inv_L1_abs"]
    I_of = I_lookup(rec)
    cells = []
    for ak in WAVE1_ALPHAS:
        a = float(ak)
        for apk, row in rec["C_emp"][ak].items():
            ap = float(apk)
            I, src = I_of(ap)
            tc = tower_const(a, I, inv)
            craw = row[0]
            cells.append({"alpha": a, "alpha_p": ap, "I": I, "I_source": src, "towerConst": tc,
                          "C_emp_raw": craw, "argmax_n_raw": row[1], "log10_ratio": math.log10(tc / craw)})
    lr = [c["log10_ratio"] for c in cells]
    return {"label": label, "inv_L1_abs": inv, "Cp": Cp_of(inv), "S": S_of(inv),
            "counterterm_fit": rec["counterterm_fit"], "cells": cells,
            "log10_ratio_min": min(lr), "log10_ratio_max": max(lr),
            "bound_holds_all": all(c["towerConst"] >= c["C_emp_raw"] for c in cells)}


def run(labels=LABELS) -> dict:
    per = {lab: label_rows(lab) for lab in labels}
    allr = [c["log10_ratio"] for r in per.values() for c in r["cells"]]
    return {"target": "T3a tower_tail_grh_explicit",
            "formula": "towerConst = 2 Cp^2 ((6 + S^2/(2a-1)) (I+1) + 81/(2a-5/4)), Cp = 3 + 21 zeta(2) + 3|C_chi|, "
                       "S = zeta(2) + |C_chi|, I = T_0(alpha') (grid) or counterterm fit",
            "zeta": "n/a (target is for chi != 1)",
            "labels": per, "log10_ratio_min": min(allr), "log10_ratio_max": max(allr),
            "bound_holds_all": all(r["bound_holds_all"] for r in per.values()),
            "note": "numerical evidence, not proof"}


def main() -> Path:
    out = run()
    p = WAVE5 / "explicit_constant.json"
    p.write_text(json.dumps(K.plain(out), indent=1) + "\n")
    print(f"{'label':8s} {'|C_chi|':>8s} {'Cp':>7s} {'min log10':>9s} {'max log10':>9s} holds")
    for lab, r in out["labels"].items():
        print(f"{lab:8s} {r['inv_L1_abs']:8.4f} {r['Cp']:7.2f} {r['log10_ratio_min']:9.2f} {r['log10_ratio_max']:9.2f} "
              f"{r['bound_holds_all']}")
    print(f"all: log10 ratio {out['log10_ratio_min']:.2f} .. {out['log10_ratio_max']:.2f}, holds {out['bound_holds_all']}")
    print(p)
    return p


if __name__ == "__main__":
    main()
