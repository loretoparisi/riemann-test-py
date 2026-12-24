"""Untrusted generator of the Lean box-cover certificates of Step 4, Track 2, PR 3 (milestone M1).

The Lean side (lean/RiemannLab/Cert/*.lean) proves, with `decide +kernel`, that
`(s - 1) ζ(s)` (written by Euler–Maclaurin) and `ζ(s, 1/4) - ζ(s, 3/4)` (= 4^s L(s, χ₋₄)) do not
vanish on every leaf of a binary subdivision tree of the strips `[0, 1] × [k, k + 1]`.

This module is an exact transcription of the Lean evaluators in Python integers (fixed point at
scale D = 2^64, `//` is Lean's `Int.ediv` / `Nat.div` for positive divisors), so the generator
knows in advance that every leaf check passes in the kernel. Nothing here is trusted: a wrong
certificate makes `decide +kernel` fail, it cannot make Lean accept a false statement.

Contents:
* fixed-point Gaussian integers, balls (`Bl`) and first-order Taylor models (`TM`), mirroring
  `Cert/Ball.lean` and `Cert/TM.lean`;
* certified exp / log checks (`bexp`, `log_ok`);
* the two leaf evaluators (`zeta_leaf`, `chi4_leaf`) and the tree builder (`build_tree`);
* `emit_*`: Lean source of the certificate files; `main()` writes them.

Run: `python -m riemann_lab.lean_cert` (writes lean/RiemannLab/Cert/Zeta*.lean, LChi4*.lean).
"""
from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path

import mpmath as mp

D = 2 ** 64
ONE = (D, 0)
ZERO = (0, 0)

# ---------------------------------------------------------------- Gaussian fixed point (GI)


def nrm(z):
    return abs(z[0]) + abs(z[1])


def gadd(z, w):
    return (z[0] + w[0], z[1] + w[1])


def gsub(z, w):
    return (z[0] - w[0], z[1] - w[1])


def gneg(z):
    return (-z[0], -z[1])


def gmul(z, w):
    return ((z[0] * w[0] - z[1] * w[1]) // D, (z[0] * w[1] + z[1] * w[0]) // D)


def gsc(n, d, z):
    if d == 0:
        return (0, 0)
    return ((n * z[0]) // d, (n * z[1]) // d)


def gval(z):
    return mp.mpc(mp.mpf(z[0]) / D, mp.mpf(z[1]) / D)


# ---------------------------------------------------------------- balls: (centre, radius, ok)


def bpt(z):
    return (z, 0, True)


BONE = bpt(ONE)


def badd(A, B):
    return (gadd(A[0], B[0]), A[1] + B[1], A[2] and B[2])


def bsub(A, B):
    return (gsub(A[0], B[0]), A[1] + B[1], A[2] and B[2])


def bneg(A):
    return (gneg(A[0]), A[1], A[2])


def bmul(A, B):
    r = (nrm(A[0]) * B[1] + nrm(B[0]) * A[1] + A[1] * B[1]) // D + 3
    return (gmul(A[0], B[0]), r, A[2] and B[2])


def bsc(n, d, A):
    r = (abs(n) * A[1]) // d + 3 if d > 0 else 3
    return (gsc(n, d, A[0]), r, A[2])


def bwiden(A, e):
    return (A[0], A[1] + e, A[2])


def taylor(x, m, acc):
    for d in range(m, 0, -1):
        acc = badd(BONE, bsc(1, d, bmul(x, acc)))
    return acc


def exp_rem(m, X):
    return X ** (m + 1) * (m + 2) // (D ** m * (math.factorial(m + 1) * (m + 1))) + 1


def bexp(m, k, A):
    x = bsc(1, 2 ** k, A)
    X = nrm(x[0]) + x[1]
    T = bwiden(taylor(x, m, BONE), exp_rem(m, X))
    T = (T[0], T[1], T[2] and X <= D)
    for _ in range(k):
        T = bmul(T, T)
    return T


def log_ok(m, k, num, den, L):
    if not (L[2] and L[0][1] == 0 and num > 0 and den > 0):
        return False
    E1 = bexp(m, k, bpt((L[0][0] - L[1], 0)))
    E2 = bexp(m, k, bpt((L[0][0] + L[1], 0)))
    return (E1[2] and E2[2] and (E1[0][0] + E1[1]) * den <= num * D
            and num * D <= (E2[0][0] - E2[1]) * den)


def bcpow(m, k, L, c):
    return bexp(m, k, bneg(bmul(L, bpt(c))))


# ---------------------------------------------------------------- Taylor models (a, b, e, ok)

TZERO = (ZERO, ZERO, 0, True)


def tconst(B):
    return (B[0], ZERO, B[1], B[2])


def tvar(c):
    return (c, ONE, 0, True)


def tadd(S, T):
    return (gadd(S[0], T[0]), gadd(S[1], T[1]), S[2] + T[2], S[3] and T[3])


def tsub(S, T):
    return (gsub(S[0], T[0]), gsub(S[1], T[1]), S[2] + T[2], S[3] and T[3])


def tneg(T):
    return (gneg(T[0]), gneg(T[1]), T[2], T[3])


def tmul(R, S, T):
    a1, b1, e1 = S[0], S[1], S[2]
    a2, b2, e2 = T[0], T[1], T[2]
    e = (4 * R // D + nrm(b1) * nrm(b2) * R * R // D ** 3
         + (nrm(a1) * D + nrm(b1) * R) * e2 // D ** 2
         + (nrm(a2) * D + nrm(b2) * R) * e1 // D ** 2 + e1 * e2 // D + 7)
    return (gmul(a1, a2), gadd(gmul(a1, b2), gmul(a2, b1)), e, S[3] and T[3])


def tsc(R, n, d, T):
    e = (abs(n) * T[2]) // d + 2 * R // D + 4 if d > 0 else 2 * R // D + 4
    return (gsc(n, d, T[0]), gsc(n, d, T[1]), e, T[3])


def twiden(T, e):
    return (T[0], T[1], T[2] + e, T[3])


def tand(T, b):
    return (T[0], T[1], T[2], T[3] and b)


def tnorm(R, T):
    return nrm(T[0]) + nrm(T[1]) * R // D + 1 + T[2]


def texplin(R, L):
    nL = nrm(L[0]) + L[1]
    e = L[1] * R // D + 1 + (nL * R) ** 2 // D ** 3 + 1
    return (ONE, gneg(L[0]), e, L[2] and nL * R <= D * D)


def tcpow(R, L, W):
    return tmul(R, tconst(W), texplin(R, L))


def tnz(R, T):
    M = nrm(T[1]) * R // D + 1 + T[2]
    return T[3] and M * M < T[0][0] ** 2 + T[0][1] ** 2


# ---------------------------------------------------------------- Euler–Maclaurin pieces

BERN = {0: Fraction(1), 2: Fraction(1, 6), 4: Fraction(-1, 30), 6: Fraction(1, 42),
        8: Fraction(-1, 30), 10: Fraction(5, 66), 12: Fraction(-691, 2730), 14: Fraction(7, 6),
        16: Fraction(-3617, 510)}


def gnat(i):
    return (i * D, 0)


def sum_t(m, k, R, c, logs):
    acc = TZERO
    for L in reversed(logs):
        acc = tadd(tcpow(R, L, bcpow(m, k, L, c)), acc)
    return acc


def corr_coef(j, q):
    return BERN[2 * j + 2] / (math.factorial(2 * j + 2) * q ** (2 * j + 1))


def corr_t(R, c, W, q, K):
    j, P, acc = 0, tvar(c), TZERO
    for _ in range(K):
        cf = corr_coef(j, q)
        term = tsc(R, cf.numerator, cf.denominator, tmul(R, P, W))
        P = tmul(R, tmul(R, P, tadd(tvar(c), tconst(bpt(gnat(2 * j + 1))))),
                 tadd(tvar(c), tconst(bpt(gnat(2 * j + 2)))))
        acc = tadd(acc, term)
        j += 1
    return acc


def poch_norm(c, R, n):
    P = D
    for i in range(n):
        P = P * (nrm(gadd(c, gnat(i))) + R) // D + 1
    return P


def ceil_nat(x: Fraction) -> int:
    v = math.ceil(x)
    return v if v > 0 else 0


def hz_t(m, k, K, q, logs, logN, R, c):
    """TM of emMain - (pole term) + emRem for ζ(s, a), q = N + a."""
    S = sum_t(m, k, R, c, logs)
    W = tcpow(R, logN, bcpow(m, k, logN, c))
    C = corr_t(R, c, W, q, K)
    ok = c[0] - R + (2 * K - 1) * D > 0
    rem = 0
    if ok:
        PN = poch_norm(c, R, 2 * K)
        WN = tnorm(R, W)
        remq = (abs(BERN[2 * K]) / math.factorial(2 * K) * PN * WN
                / (D * (q ** (2 * K - 1) * (Fraction(c[0] - R, D) + 2 * K - 1))))
        rem = ceil_nat(remq)
    H = tand(twiden(tadd(tadd(S, tsc(R, 1, 2, W)), C), rem), ok)
    return H, W


def zeta_t(cfg, cert, R, c):
    m, k, K = cfg["m"], cfg["k"], cfg["K"]
    logs, logN = cert
    N = len(logs)
    H, W = hz_t(m, k, K, Fraction(N + 1), logs, logN, R, c)
    return tadd(tmul(R, tsub(tvar(c), tconst(BONE)), H), tsc(R, N + 1, 1, W))


def phi_t(R, c, ell, mphi):
    """TM of φ(w) = (exp(w ℓ) - 1)/w, w = 1 - s."""
    w = tsub(tconst(BONE), tvar(c))
    x = tmul(R, tconst(ell), w)
    kk, pw, acc = 0, tconst(BONE), TZERO
    for _ in range(mphi):
        acc = tadd(acc, tsc(R, 1, math.factorial(kk + 1), pw))
        pw = tmul(R, pw, x)
        kk += 1
    nl = nrm(ell[0]) + ell[1]
    nw = nrm(gsub(ONE, c)) + R
    rem = (nl ** (mphi + 1) * nw ** mphi * (mphi + 2)
           // (D ** (2 * mphi) * (math.factorial(mphi + 1) * (mphi + 1))) + 1)
    return tand(twiden(tmul(R, tconst(ell), acc), rem), nl * nw <= D * D)


def chi4_t(cfg, cert, R, c):
    m, k, K, mphi = cfg["m"], cfg["k"], cfg["K"], cfg["mphi"]
    (logs1, logN1), (logs3, logN3) = cert
    N = len(logs1)
    q1, q3 = Fraction(4 * N + 1, 4), Fraction(4 * N + 3, 4)
    H1, W1 = hz_t(m, k, K, q1, logs1, logN1, R, c)
    H3, W3 = hz_t(m, k, K, q3, logs3, logN3, R, c)
    ell = bsub(logN1, logN3)
    P = tneg(tmul(R, tsc(R, 4 * N + 3, 4, W3), phi_t(R, c, ell, mphi)))
    return tadd(tsub(H1, H3), P)


# ---------------------------------------------------------------- geometry and trees


def leaf_geom(x, y, w, h):
    c = (x + w // 2, y + h // 2)
    a, b = w - w // 2, h - h // 2
    M, mn = max(a, b), min(a, b)
    R = M + (mn * mn) // (2 * M) + 1 if M > 0 else 1
    return c, R


def zeta_leaf(cfg, cert, x, y, w, h):
    c, R = leaf_geom(x, y, w, h)
    return tnz(R, zeta_t(cfg, cert, R, c))


def chi4_leaf(cfg, cert, x, y, w, h):
    c, R = leaf_geom(x, y, w, h)
    return tnz(R, chi4_t(cfg, cert, R, c))


def build_tree(leaf, x, y, w, h, depth=0, max_depth=40):
    """Binary subdivision: 'L' (leaf), ('X', left, right), ('Y', bottom, top)."""
    if leaf(x, y, w, h):
        return "L"
    if depth >= max_depth:
        raise RuntimeError(f"cover failed at {x / D}, {y / D}, {w / D}, {h / D}")
    if w >= h:
        w1 = w // 2
        return ("X", build_tree(leaf, x, y, w1, h, depth + 1, max_depth),
                build_tree(leaf, x + w1, y, w - w1, h, depth + 1, max_depth))
    h1 = h // 2
    return ("Y", build_tree(leaf, x, y, w, h1, depth + 1, max_depth),
            build_tree(leaf, x, y + h1, w, h - h1, depth + 1, max_depth))


def tree_leaves(t):
    return 1 if t == "L" else tree_leaves(t[1]) + tree_leaves(t[2])


def tree_rects(t, x, y, w, h):
    if t == "L":
        return [(x, y, w, h)]
    if t[0] == "X":
        w1 = w // 2
        return tree_rects(t[1], x, y, w1, h) + tree_rects(t[2], x + w1, y, w - w1, h)
    h1 = h // 2
    return tree_rects(t[1], x, y, w, h1) + tree_rects(t[2], x, y + h1, w, h - h1)


# ---------------------------------------------------------------- log certificates


def log_ball(num, den, m, k):
    mp.mp.prec = 200
    v = mp.log(mp.mpf(num) / den) * D
    cen = int(mp.nint(v))
    for r in (2 ** j for j in range(1, 30)):
        L = ((cen, 0), r, True)
        if log_ok(m, k, num, den, L):
            return L
    raise RuntimeError(f"log certificate failed for {num}/{den}")


def zeta_cert(N, m, k):
    return ([log_ball(n + 1, 1, m, k) for n in range(N)], log_ball(N + 1, 1, m, k))


def hz_cert(N, a_num, m, k):
    """logs of n + a_num/4 for n < N, and of N + a_num/4."""
    return ([log_ball(4 * n + a_num, 4, m, k) for n in range(N)],
            log_ball(4 * N + a_num, 4, m, k))


# ---------------------------------------------------------------- floating-point cross-checks


def zeta_tm_value(cfg, cert, s: complex):
    """Centre of the ζ TM at the point s (R = 1 ulp): ≈ (s - 1) ζ(s)."""
    c = (int(round(s.real * D)), int(round(s.imag * D)))
    T = zeta_t(cfg, cert, 1, c)
    return gval(T[0]), mp.mpf(T[2]) / D, T[3]


def chi4_tm_value(cfg, cert, s: complex):
    """Centre of the χ₋₄ TM at s: ≈ 4^s L(s, χ₋₄)."""
    c = (int(round(s.real * D)), int(round(s.imag * D)))
    T = chi4_t(cfg, cert, 1, c)
    return gval(T[0]), mp.mpf(T[2]) / D, T[3]


def chi4_mp(s):
    s = mp.mpc(s)
    return mp.power(4, -s) * (mp.zeta(s, mp.mpf(1) / 4) - mp.zeta(s, mp.mpf(3) / 4))


# ---------------------------------------------------------------- Lean emission

LEAN_DIR = Path(__file__).resolve().parent.parent / "lean" / "RiemannLab" / "Cert"

ZETA_CFG = dict(N=3, K=6, m=12, k=8, T=14)
CHI4_CFG = dict(N=3, K=6, m=12, k=8, mphi=10, T=6)


def lean_bl(L):
    return f"⟨⟨{L[0][0]}, {L[0][1]}⟩, {L[1]}, true⟩"


def lean_list(Ls):
    return "[" + ",\n    ".join(lean_bl(L) for L in Ls) + "]"


def lean_tree(t):
    if t == "L":
        return ".leaf"
    return f"(.{'sx' if t[0] == 'X' else 'sy'} {lean_tree(t[1])} {lean_tree(t[2])})"


def strip_trees(leaf, T):
    return [build_tree(leaf, 0, k * D, D, D) for k in range(T)]


def _strips_block(trees, leaf_name):
    out = []
    out.append("/-- The cover tree of the strip `[0, 1] × [k, k + 1]`. -/")
    out.append("def treeOf : ℕ → Cov")
    for k, t in enumerate(trees):
        out.append(f"  | {k} => {lean_tree(t)}")
    out.append("  | _ => .leaf")
    out.append("")
    for k, t in enumerate(trees):
        out.append(f"/-- {tree_leaves(t)} leaves. -/")
        out.append(f"theorem strip{k} : covOK {leaf_name} (treeOf {k}) 0 (((({k} : ℕ) : ℤ)) * D) D D = true := by")
        out.append("  decide +kernel")
        out.append("")
    T = len(trees)
    out.append(f"theorem strips_ok : ∀ k : ℕ, k < {T} → covOK {leaf_name} (treeOf k) 0 ((k : ℤ) * D) D D = true := by")
    out.append("  intro k hk")
    out.append("  interval_cases k")
    out += [f"  · exact strip{k}" for k in range(T)]
    return "\n".join(out)


def emit_zeta(cfg=ZETA_CFG):
    N, K, m, k, T = cfg["N"], cfg["K"], cfg["m"], cfg["k"], cfg["T"]
    logs, logN = zeta_cert(N, m, k)
    ecfg = dict(m=m, k=k, K=K)
    trees = strip_trees(lambda *a: zeta_leaf(ecfg, (logs, logN), *a), T)
    nleaves = sum(tree_leaves(t) for t in trees)
    return f"""import RiemannLab.Cert.EM

/-!
# Certificate: `(s - 1) ζ(s) ≠ 0` on `[0, 1] × [0, {T}]` (generated, Step 4 Track 2 PR 3)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.** Euler–Maclaurin with `N = {N}`,
`K = {K}`; `exp` with Taylor order {m} and `2^-{k}` scaling. {nleaves} leaves in {T} strips
`[0, 1] × [k, k + 1]`; each strip is one `decide +kernel` (`covOK`), the log intervals are checked
once (`cert_ok`). All numbers are untrusted (mpmath); the kernel re-checks every leaf.
-/

namespace RiemannLab.Cert.ZetaCover

open RiemannLab.Cert

/-- `logs[n] ∋ log (n + 1)`, `n < {N}` (centre, radius at scale `2^-64`). -/
def logs : List Bl := {lean_list(logs)}

/-- `∋ log {N + 1}`. -/
def logN : Bl := {lean_bl(logN)}

theorem cert_ok : zcertOK {m} {k} logs logN = true := by decide +kernel

/-- The leaf test. -/
def leafF : ℤ → ℤ → ℕ → ℕ → Bool := zetaLeaf {m} {k} {K} logs logN

theorem leafF_sound (x y : ℤ) (w h : ℕ) (hl : leafF x y w h = true) (s : ℂ)
    (hs : inRect x y w h s) : s ≠ 1 → riemannZeta s ≠ 0 :=
  zetaLeaf_sound cert_ok x y w h hl s hs

{_strips_block(trees, "leafF")}

end RiemannLab.Cert.ZetaCover
""", nleaves, trees


def emit_chi4(cfg=CHI4_CFG):
    N, K, m, k, mphi, T = cfg["N"], cfg["K"], cfg["m"], cfg["k"], cfg["mphi"], cfg["T"]
    c1, c3 = hz_cert(N, 1, m, k), hz_cert(N, 3, m, k)
    ecfg = dict(m=m, k=k, K=K, mphi=mphi)
    trees = strip_trees(lambda *a: chi4_leaf(ecfg, (c1, c3), *a), T)
    nleaves = sum(tree_leaves(t) for t in trees)
    return f"""import RiemannLab.Cert.EM

/-!
# Certificate: `L(s, χ₋₄) ≠ 0` on `[0, 1] × [0, {T}]`, `s ≠ 1` (generated, Step 4 Track 2 PR 3)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.** `ζ(s, 1/4) - ζ(s, 3/4)` by
Euler–Maclaurin with `N = {N}`, `K = {K}`, the pole terms combined into `φ` (order {mphi}); `exp`
with Taylor order {m} and `2^-{k}` scaling. {nleaves} leaves in {T} strips `[0, 1] × [k, k + 1]`.
All numbers are untrusted (mpmath); the kernel re-checks every leaf.
-/

namespace RiemannLab.Cert.LChi4Cover

open RiemannLab.Cert DirichletCharacter RiemannLab.EM

/-- `logs1[n] ∋ log (n + 1/4)`, `n < {N}`. -/
def logs1 : List Bl := {lean_list(c1[0])}

/-- `∋ log ({N} + 1/4)`. -/
def logN1 : Bl := {lean_bl(c1[1])}

/-- `logs3[n] ∋ log (n + 3/4)`, `n < {N}`. -/
def logs3 : List Bl := {lean_list(c3[0])}

/-- `∋ log ({N} + 3/4)`. -/
def logN3 : Bl := {lean_bl(c3[1])}

theorem cert_ok : ccertOK {m} {k} logs1 logN1 logs3 logN3 = true := by decide +kernel

/-- The leaf test. -/
def leafF : ℤ → ℤ → ℕ → ℕ → Bool := chi4Leaf {m} {k} {K} {mphi} logs1 logN1 logs3 logN3

theorem leafF_sound (x y : ℤ) (w h : ℕ) (hl : leafF x y w h = true) (s : ℂ)
    (hs : inRect x y w h s) : s ≠ 1 → LFunction chi4 s ≠ 0 :=
  chi4Leaf_sound cert_ok x y w h hl s hs

{_strips_block(trees, "leafF")}

end RiemannLab.Cert.LChi4Cover
"""  , nleaves, trees


def main():
    for name, fn in (("ZetaCover", emit_zeta), ("LChi4Cover", emit_chi4)):
        src, n, _ = fn()
        (LEAN_DIR / f"{name}.lean").write_text(src)
        print(f"wrote {name}.lean: {n} leaves")


if __name__ == "__main__":
    main()
