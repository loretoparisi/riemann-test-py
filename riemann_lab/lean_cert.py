"""Untrusted generator of the Lean certificates of Step 4, Track 2 (M1, M2, N(30)/N(15)), Track 2 bis, Track 2 ter,
Track 2 quater and Track 2 quinquies.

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

M2 (Step 4, Track 2, PR 5; mirrors `Cert/Seg.lean`): the half-plane test `tm_hp`, the label leaf
tests `zeta_hp` (`(s - 1) ζ(s)`) and `lchi4_hp` (`L(s, χ₋₄)`), the builder `rect_cert` of labelled
boundary certificates (one direction label and one cover tree per axis-parallel piece), and
`emit_m2_*` for `Cert/M2{Zeta,Chi4}{Data,Thin,Big}.lean`.

Run: `python -m riemann_lab.lean_cert` (writes lean/RiemannLab/Cert/Zeta*.lean, LChi4*.lean,
M2*.lean, M3*.lean, M4*.lean, M5*.lean, M6*.lean, M7*.lean).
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




# ================================================================ M2: segment covers (PR 5)
#
# Mirrors `Cert/Seg.lean`: a half-plane test `tm_hp` on a Taylor model, the label leaf tests
# `zeta_hp` (for `riemannZeta₁ = (s - 1) ζ(s)`) and `lchi4_hp` (for `L(s, χ₋₄)`, the χ₋₄ model
# multiplied by the model of `4^{-s}`), and the builder of labelled rectangle certificates
# (`ICert` in Lean: integer corners and breakpoints in D-units, one label and one cover tree per
# piece).

TREE_DEPTH = 3
DIR_RE = (1, 1, 0, -1, -1, -1, 0, 1)
DIR_IM = (0, 1, 1, 1, 0, -1, -1, -1)


def tm_hp(R, j, T):
    """`TM.hp`: `0 < L` and `(dr² + di²) M² < L²`, `L = dr a.re + di a.im`, `M` as in `tnz`."""
    dr, di = DIR_RE[j % 8], DIR_IM[j % 8]
    M = nrm(T[1]) * R // D + 1 + T[2]
    L = dr * T[0][0] + di * T[0][1]
    return T[3] and 0 < L and (dr * dr + di * di) * M * M < L * L


def zeta_hp(cfg, cert, j, x, y, w, h):
    c, R = leaf_geom(x, y, w, h)
    return y > 0 and tm_hp(R, j, zeta_t(cfg, cert, R, c))


def lchi4_t(cfg, cert, L4, R, c):
    """TM of `L(s, χ₋₄) = 4^{-s} (ζ(s, 1/4) - ζ(s, 3/4))`."""
    return tmul(R, tcpow(R, L4, bcpow(cfg["m"], cfg["k"], L4, c)), chi4_t(cfg, cert, R, c))


def lchi4_hp(cfg, cert, L4, j, x, y, w, h):
    c, R = leaf_geom(x, y, w, h)
    return y > 0 and tm_hp(R, j, lchi4_t(cfg, cert, L4, R, c))


def step_rep(d):
    d %= 8
    return d if d < 4 else d - 8


def cyclic_step_sum(labels):
    n = len(labels)
    return sum(step_rep(labels[(i + 1) % n] - labels[i]) for i in range(n))


def zeta1_mp(s):
    s = mp.mpc(s)
    return (s - 1) * mp.zeta(s)


def lchi4_mp(s):
    return chi4_mp(s)


def _best_label(f, pts):
    vals = [complex(f(p)) for p in pts]
    def margin(j):
        dr, di = DIR_RE[j], DIR_IM[j]
        return min((dr * v.real + di * v.imag) / math.hypot(dr, di) for v in vals)
    return max(range(8), key=margin)


def edge_pieces(hp, f, horiz, fixed, a, b, tree_depth=None, min_len=2 ** 20):
    """Pieces `[(start, label, tree)]` of the edge from `a` to `b` (D-units; the other coordinate is
    `fixed`): try one label (best at 9 sample points) with a cover tree of depth `≤ tree_depth`,
    otherwise halve the piece."""
    tree_depth = TREE_DEPTH if tree_depth is None else tree_depth
    mp.mp.prec = 60
    lo, ln = min(a, b), abs(b - a)
    box = (lo, fixed, ln, 0) if horiz else (fixed, lo, 0, ln)
    def pt(u):
        return complex(u / D, fixed / D) if horiz else complex(fixed / D, u / D)
    j = _best_label(f, [pt(a + (b - a) * i / 8) for i in range(9)])
    try:
        return [(a, j, build_tree(lambda *r: hp(j, *r), *box, max_depth=tree_depth))]
    except RuntimeError:
        if ln < min_len:
            raise
    m = (a + b) // 2
    return (edge_pieces(hp, f, horiz, fixed, a, m, tree_depth, min_len)
            + edge_pieces(hp, f, horiz, fixed, m, b, tree_depth, min_len))


def rect_cert(hp, f, X0, X1, Y0, Y1):
    """Labelled certificate of `∂([X0, X1] × [Y0, Y1])` (D-units), counterclockwise from the lower
    left corner, in the vertex order of `RectCert.tour`."""
    edges = [edge_pieces(hp, f, True, Y0, X0, X1), edge_pieces(hp, f, False, X1, Y0, Y1),
             edge_pieces(hp, f, True, Y1, X1, X0), edge_pieces(hp, f, False, X0, Y1, Y0)]
    pieces = [p for e in edges for p in e]
    return dict(X0=X0, X1=X1, Y0=Y0, Y1=Y1,
                bot=[p[0] for p in edges[0][1:]], right=[p[0] for p in edges[1][1:]],
                top=[p[0] for p in edges[2][1:]], left=[p[0] for p in edges[3][1:]],
                labels=[p[1] for p in pieces], trees=[p[2] for p in pieces])


def itour(rc):
    X0, X1, Y0, Y1 = rc["X0"], rc["X1"], rc["Y0"], rc["Y1"]
    return ([(X0, Y0)] + [(x, Y0) for x in rc["bot"]] + [(X1, Y0)] + [(X1, y) for y in rc["right"]]
            + [(X1, Y1)] + [(x, Y1) for x in rc["top"]] + [(X0, Y1)] + [(X0, y) for y in rc["left"]])


def piece_box(p, q):
    """`pieceBox`: the degenerate leaf rectangle of an axis-parallel piece."""
    if p[1] == q[1]:
        return (min(p[0], q[0]), p[1], abs(p[0] - q[0]), 0)
    if p[0] == q[0]:
        return (p[0], min(p[1], q[1]), 0, abs(p[1] - q[1]))
    return None


def piece_chk(hp, rc, k):
    t = itour(rc)
    box = piece_box(t[k], t[(k + 1) % len(t)])
    if box is None:
        return False
    return all(hp(rc["labels"][k], *r) for r in tree_rects(rc["trees"][k], *box))


# ---------------------------------------------------------------- M2 emission

S20 = 2 ** 44  # D / 2^20: the thin rectangles have edges on the grid 2^-20

ZETA_M2_CFG = dict(N=5, K=8, m=12, k=8, thin=(14821047 * S20, 14821621 * S20),
                   big=(14 * D, 41 * D // 2), T=20)
CHI4_M2_CFG = dict(N=5, K=8, m=12, k=8, mphi=10, thin=(6313370 * S20, 6313476 * S20),
                   big=(6 * D, 17 * D // 2), T=8)
CHUNK_LEAVES = 16


def zeta_m2_hp(cfg=ZETA_M2_CFG):
    cert = zeta_cert(cfg["N"], cfg["m"], cfg["k"])
    ecfg = dict(m=cfg["m"], k=cfg["k"], K=cfg["K"])
    return cert, (lambda j, *r: zeta_hp(ecfg, cert, j, *r))


def chi4_m2_hp(cfg=CHI4_M2_CFG):
    m, k = cfg["m"], cfg["k"]
    cert = (hz_cert(cfg["N"], 1, m, k), hz_cert(cfg["N"], 3, m, k))
    L4 = log_ball(4, 1, m, k)
    ecfg = dict(m=m, k=k, K=cfg["K"], mphi=cfg["mphi"])
    return (cert, L4), (lambda j, *r: lchi4_hp(ecfg, cert, L4, j, *r))


def m2_rect(kind, which, cfg=None):
    """The certificate `which` (a key of `cfg`: 'thin', 'big', ...) for `kind ∈ {'zeta', 'chi4'}`."""
    if cfg is None:
        cfg = ZETA_M2_CFG if kind == "zeta" else CHI4_M2_CFG
    _, hp = zeta_m2_hp(cfg) if kind == "zeta" else chi4_m2_hp(cfg)
    f = zeta1_mp if kind == "zeta" else lchi4_mp
    Y0, Y1 = cfg[which]
    return rect_cert(hp, f, 0, D, Y0, Y1)


def _chunks(rc):
    out, a, acc = [], 0, 0
    for k, t in enumerate(rc["trees"]):
        acc += tree_leaves(t)
        if acc >= CHUNK_LEAVES or k == len(rc["trees"]) - 1:
            out.append((a, k + 1 - a, acc))
            a, acc = k + 1, 0
    return out


def _lean_ilist(xs):
    return "[" + ", ".join(str(x) for x in xs) + "]"


def emit_m2_data(kind, cfg=None, tag="M2", pr="PR 5"):
    if kind == "zeta":
        cfg = cfg or ZETA_M2_CFG
        N, K, m, k = cfg["N"], cfg["K"], cfg["m"], cfg["k"]
        logs, logN = zeta_cert(N, m, k)
        return f"""import RiemannLab.Cert.Seg

/-!
# {tag} data for `ζ`: log intervals and the label leaf test (generated, Step 4 Track 2 {pr})

**Generated by `python -m riemann_lab.lean_cert`; do not edit.** Euler–Maclaurin with `N = {N}`,
`K = {K}`; `exp` with Taylor order {m} and `2^-{k}` scaling. All numbers are untrusted (mpmath).
-/

namespace RiemannLab.Cert.{tag}Zeta

open RiemannLab.Cert RiemannLab.Arg

/-- `logs[n] ∋ log (n + 1)`, `n < {N}`. -/
def logs : List Bl := {lean_list(logs)}

/-- `∋ log {N + 1}`. -/
def logN : Bl := {lean_bl(logN)}

theorem cert_ok : zcertOK {m} {k} logs logN = true := by decide +kernel

/-- The label leaf test for `riemannZeta₁`. -/
def hpF : ℕ → ℤ → ℤ → ℕ → ℕ → Bool := zetaHP {m} {k} {K} logs logN

theorem hpF_sound : ∀ j x y w h, hpF j x y w h = true → ∀ s, inRect x y w h s →
    AnalyticAt ℂ riemannZeta₁ s ∧ InHalfPlane j (riemannZeta₁ s) :=
  fun j x y w h hl s hs => zetaHP_sound cert_ok j x y w h hl s hs

end RiemannLab.Cert.{tag}Zeta
"""
    cfg = cfg or CHI4_M2_CFG
    N, K, m, k, mphi = cfg["N"], cfg["K"], cfg["m"], cfg["k"], cfg["mphi"]
    c1, c3 = hz_cert(N, 1, m, k), hz_cert(N, 3, m, k)
    L4 = log_ball(4, 1, m, k)
    return f"""import RiemannLab.Cert.Seg

/-!
# {tag} data for `L(·, χ₋₄)`: log intervals and the label leaf test (generated, Step 4 Track 2 {pr})

**Generated by `python -m riemann_lab.lean_cert`; do not edit.** `4^{{-s}} (ζ(s, 1/4) - ζ(s, 3/4))`
by Euler–Maclaurin with `N = {N}`, `K = {K}`, `φ` of order {mphi}; `exp` with Taylor order {m}
and `2^-{k}` scaling. All numbers are untrusted (mpmath).
-/

namespace RiemannLab.Cert.{tag}Chi4

open RiemannLab.Cert RiemannLab.Arg DirichletCharacter RiemannLab.EM

/-- `logs1[n] ∋ log (n + 1/4)`, `n < {N}`. -/
def logs1 : List Bl := {lean_list(c1[0])}

/-- `∋ log ({N} + 1/4)`. -/
def logN1 : Bl := {lean_bl(c1[1])}

/-- `logs3[n] ∋ log (n + 3/4)`, `n < {N}`. -/
def logs3 : List Bl := {lean_list(c3[0])}

/-- `∋ log ({N} + 3/4)`. -/
def logN3 : Bl := {lean_bl(c3[1])}

/-- `∋ log 4`. -/
def log4 : Bl := {lean_bl(L4)}

theorem cert_ok : ccertOK {m} {k} logs1 logN1 logs3 logN3 = true := by decide +kernel

theorem log4_ok : Bl.logOK {m} {k} 4 1 log4 = true := by decide +kernel

/-- The label leaf test for `L(·, χ₋₄)`. -/
def hpF : ℕ → ℤ → ℤ → ℕ → ℕ → Bool := lchi4HP {m} {k} {K} {mphi} logs1 logN1 logs3 logN3 log4

theorem hpF_sound : ∀ j x y w h, hpF j x y w h = true → ∀ s, inRect x y w h s →
    AnalyticAt ℂ (LFunction chi4) s ∧ InHalfPlane j (LFunction chi4 s) :=
  fun j x y w h hl s hs => lchi4HP_sound cert_ok log4_ok j x y w h hl s hs

end RiemannLab.Cert.{tag}Chi4
"""


def _chunks_max(rc, cap):
    """Chunks of consecutive pieces with at most `cap` leaves each (a piece with more leaves than
    `cap` is a chunk of its own): one `decide +kernel` per chunk, so the kernel's peak memory
    stays bounded by the leaves of one chunk."""
    out, a, acc = [], 0, 0
    for k, t in enumerate(rc["trees"]):
        lv = tree_leaves(t)
        if k > a and acc + lv > cap:
            out.append((a, k - a, acc))
            a, acc = k, 0
        acc += lv
    out.append((a, len(rc["trees"]) - a, acc))
    return out


def emit_m2_rect(kind, which, cfg=None, tag="M2", pr="PR 5", sub=None, chunk_cap=None):
    rc = m2_rect(kind, which, cfg)
    ns = tag + ("Zeta" if kind == "zeta" else "Chi4")
    sub = sub or ("Thin" if which == "thin" else "Big")
    fn = "riemannZeta₁" if kind == "zeta" else "(LFunction chi4)"
    fname = "(s - 1) ζ(s)" if kind == "zeta" else "L(s, χ₋₄)"
    lab_sum = cyclic_step_sum(rc["labels"])
    assert lab_sum == 8, lab_sum
    n = len(rc["labels"])
    nleaves = sum(tree_leaves(t) for t in rc["trees"])
    chunks = _chunks(rc) if chunk_cap is None else _chunks_max(rc, chunk_cap)
    trees = ",\n    ".join(lean_tree(t) for t in rc["trees"])
    out = [f"""import RiemannLab.Cert.{ns}Data

/-!
# {tag} certificate: `∂([{rc['X0'] / D:g}, {rc['X1'] / D:g}] × [{rc['Y0'] / D:.7f}…, {rc['Y1'] / D:.7f}…])` for `{fname}` (generated)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.** (Step 4 Track 2 {pr}.)
Corners and breakpoints in `D`-units (`D = 2^64`); {n} pieces, {nleaves} leaves, label sum
`{lab_sum}` (winding number `1`). The kernel re-checks every leaf (`chunk*`).
-/

namespace RiemannLab.Cert.{ns}.{sub}

open RiemannLab.Cert RiemannLab.Arg DirichletCharacter RiemannLab.EM

/-- The certificate. -/
def cert : ICert where
  X₀ := {rc['X0']}
  X₁ := {rc['X1']}
  Y₀ := {rc['Y0']}
  Y₁ := {rc['Y1']}
  bot := {_lean_ilist(rc['bot'])}
  right := {_lean_ilist(rc['right'])}
  top := {_lean_ilist(rc['top'])}
  left := {_lean_ilist(rc['left'])}
  labels := {_lean_ilist(rc['labels'])}
  trees := [{trees}]

theorem corners : cert.X₀ = {rc['X0']} ∧ cert.X₁ = {rc['X1']} ∧ cert.Y₀ = {rc['Y0']} ∧
    cert.Y₁ = {rc['Y1']} := ⟨rfl, rfl, rfl, rfl⟩

theorem hlen : cert.labels.length = cert.itour.length := by decide +kernel

theorem wf : cert.toRect.wf = true := by decide +kernel

theorem sym : cert.toRect.x₀ + cert.toRect.x₁ = 1 := by decide +kernel

theorem y0_nonneg : 0 ≤ cert.toRect.y₀ := by decide +kernel

theorem label_sum : cyclicStepSum cert.toRect.labels = 8 := by decide +kernel
"""]
    for i, (a, ln, lv) in enumerate(chunks):
        out.append(f"/-- Pieces `{a}`–`{a + ln - 1}`: {lv} leaves. -/")
        out.append(f"theorem chunk{i} : chunkOK hpF cert {a} {ln} = true := by decide +kernel\n")
    out.append("theorem chk : ∀ k < cert.itour.length, pieceChk hpF cert k = true := by")
    out.append(f"  have hn : cert.itour.length = {n} := by decide +kernel")
    out.append("  intro k hk")
    out.append("  rw [hn] at hk")
    for i, (a, ln, _) in enumerate(chunks[:-1]):
        out.append(f"  by_cases h{i} : k < {a + ln}")
        out.append(f"  · exact chunkOK_sound chunk{i} k (by omega) (by omega)")
    out.append(f"  exact chunkOK_sound chunk{len(chunks) - 1} k (by omega) (by omega)")
    out.append(f"""
theorem pieces : ∀ k < cert.toRect.n,
    PieceOK {fn} (cert.toRect.vtx k) (cert.toRect.vtx (k + 1)) (cert.toRect.lab k) :=
  ICert.pieceOK_of_chk hpF_sound cert hlen chk

end RiemannLab.Cert.{ns}.{sub}
""")
    return "\n".join(out), nleaves, rc


M2_FILES = [("M2ZetaData", lambda: (emit_m2_data("zeta"), 0, None)),
            ("M2ZetaThin", lambda: emit_m2_rect("zeta", "thin")),
            ("M2ZetaBig", lambda: emit_m2_rect("zeta", "big")),
            ("M2Chi4Data", lambda: (emit_m2_data("chi4"), 0, None)),
            ("M2Chi4Thin", lambda: emit_m2_rect("chi4", "thin")),
            ("M2Chi4Big", lambda: emit_m2_rect("chi4", "big"))]


# ---------------------------------------------------------------- M3 = N(30), N(15) (PR 6)
#
# Euler–Maclaurin with N = 12 (the N = 5 models are too coarse at height 30, and for χ₋₄ the
# φ-series needs |log((N + 1/4)/(N + 3/4))| |1 - s| ≤ 1 up to height 15.5). Two more zeros per
# function, each in a big rectangle (label sum 8) with a thin one inside it (grid 2^-20, inside a
# window of width 10^-3). Big rectangles overlap: [19, 23.5], [23, 30.2] for ζ (γ₄ ≈ 30.42), and
# [7.5, 11.5], [11, 15.5] for χ₋₄ (γ₄ ≈ 16.34).

ZETA_M3_CFG = dict(N=12, K=8, m=12, k=8,
                   big2=(19 * D, 47 * D // 2), thin2=(22043166 * S20, 22043467 * S20),
                   big3=(23 * D, 151 * D // 5), thin3=(26225524 * S20, 26225933 * S20))
CHI4_M3_CFG = dict(N=12, K=8, m=12, k=8, mphi=10,
                   big2=(15 * D // 2, 23 * D // 2), thin2=(10741111 * S20, 10741611 * S20),
                   big3=(11 * D, 31 * D // 2), thin3=(13618907 * S20, 13619269 * S20))
M3_WINDOWS = dict(zeta=dict(thin2=(21.022, 21.023), thin3=(25.010, 25.011)),
                  chi4=dict(thin2=(10.243, 10.244), thin3=(12.988, 12.989)))


def _m3(kind, which):
    cfg = ZETA_M3_CFG if kind == "zeta" else CHI4_M3_CFG
    return lambda: emit_m2_rect(kind, which, cfg, "M3", "PR 6", which[0].upper() + which[1:])


M3_FILES = ([("M3ZetaData", lambda: (emit_m2_data("zeta", ZETA_M3_CFG, "M3", "PR 6"), 0, None))]
            + [(f"M3Zeta{w[0].upper() + w[1:]}", _m3("zeta", w))
               for w in ("big2", "thin2", "big3", "thin3")]
            + [("M3Chi4Data", lambda: (emit_m2_data("chi4", CHI4_M3_CFG, "M3", "PR 6"), 0, None))]
            + [(f"M3Chi4{w[0].upper() + w[1:]}", _m3("chi4", w))
               for w in ("big2", "thin2", "big3", "thin3")])


# ---------------------------------------------------------------- M4 = Track 2 bis (higher T)
#
# One big rectangle (label sum 8) per further zero, with a thin one inside a window of width
# 10^-3; consecutive big rectangles overlap and the zero set is extended one zero at a time
# (`extend_zero_set` in Cert/M4.lean). Euler–Maclaurin with N = 20 for ζ (heights ≤ 51) and
# N = 16 for χ₋₄ (heights ≤ 25.4; the φ-series needs |log((N + 1/4)/(N + 3/4))| |1 - s| ≤ 1).


def _thin(g, lo, margin=2.5e-4):
    """Thin rectangle on the grid 2^-20 around γ = g, inside the window [lo, lo + 10^-3]."""
    hi = lo + Fraction(1, 1000)
    y0 = math.ceil(max(Fraction(lo), Fraction(g) - Fraction(margin)) * 2 ** 20) + 1
    y1 = math.floor(min(hi, Fraction(g) + Fraction(margin)) * 2 ** 20) - 1
    return (y0 * S20, y1 * S20)


def _dm(x):
    """Decimal string -> D-units (exact)."""
    return int(Fraction(x) * D)


# (window lower end in 10^-3, big rectangle [y0, y1], chain height T_k), from mpmath zeros.
ZETA_M4_ZEROS = [(30424, "29.9", "31.8", "31.7"), (32935, "31.6", "35.3", "35.2"),
                 (37586, "35.1", "39.3", "39.2"), (40918, "39.1", "42.2", "42.1"),
                 (43327, "42.0", "45.8", "45.7"), (48005, "45.6", "49.0", "48.9"),
                 (49773, "48.8", "51.0", "50")]
CHI4_M4_ZEROS = [(16342, "14.8", "17.3", "17.2"), (18291, "17.1", "19.9", "19.8"),
                 (21450, "19.7", "22.4", "22.3"), (23278, "22.2", "25.4", "25")]
M4_GAMMAS = dict(zeta=[30.424876125859512, 32.93506158773919, 37.586178158825675,
                       40.9187190121475, 43.327073280915, 48.00515088116716, 49.7738324776723],
                 chi4=[16.342607104587223, 18.291993196123535, 21.45061134398346,
                       23.27837652045953])


def _chain_cfg(base, zs, gammas, first, margins=None):
    """Config of a chain of big/thin rectangles: `big{j}`, `thin{j}` for `j = first, first + 1, ...`.
    `margins` (optional, `{j: margin}`) widens the thin rectangle `thin{j}` beyond the default
    margin `2.5·10^-4` around its zero (still inside the window)."""
    margins = margins or {}
    for i, ((lo, b0, b1, _), g) in enumerate(zip(zs, gammas)):
        j = first + i
        base[f"big{j}"] = (_dm(b0), _dm(b1))
        base[f"thin{j}"] = _thin(g, Fraction(lo, 1000), *([margins[j]] if j in margins else []))
    return base


def _m4_cfg(kind):
    base = (dict(N=20, K=8, m=12, k=8) if kind == "zeta"
            else dict(N=16, K=8, m=12, k=8, mphi=10))
    zs = ZETA_M4_ZEROS if kind == "zeta" else CHI4_M4_ZEROS
    return _chain_cfg(base, zs, M4_GAMMAS[kind], 4)


ZETA_M4_CFG = _m4_cfg("zeta")
CHI4_M4_CFG = _m4_cfg("chi4")


def _m4(kind, which):
    cfg = ZETA_M4_CFG if kind == "zeta" else CHI4_M4_CFG
    return lambda: emit_m2_rect(kind, which, cfg, "M4", "Track 2 bis", which[0].upper() + which[1:])


def _m4_files():
    out = []
    for kind, ns, zs in (("zeta", "Zeta", ZETA_M4_ZEROS), ("chi4", "Chi4", CHI4_M4_ZEROS)):
        cfg = ZETA_M4_CFG if kind == "zeta" else CHI4_M4_CFG
        out.append((f"M4{ns}Data", (lambda k=kind, c=cfg: (emit_m2_data(k, c, "M4", "Track 2 bis"), 0, None))))
        for i in range(len(zs)):
            for w in (f"big{4 + i}", f"thin{4 + i}"):
                out.append((f"M4{ns}{w[0].upper() + w[1:]}", _m4(kind, w)))
    return out


def _frac(x):
    f = Fraction(x)
    return f"{f.numerator}" if f.denominator == 1 else f"{f.numerator} / {f.denominator}"


M4_HEAD = """import RiemannLab.Cert.M3
{imports}

/-!
# Track 2 bis: `N(50) = 10` for `ζ` and `N(25) = 7` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_50`: the zeros of `ζ` with `0 < Im s ≤ 50` are exactly ten points
  `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)` (`zetaWin50`), all
  simple; `riemannZeta_zeros_im_le_50_ncard`: `N(50) = 10`.
* `LFunction_chi4_zeros_im_le_25`: the same for `L(·, χ₋₄)` with `0 < Im s ≤ 25` and seven zeros
  (`chi4Win25`); `LFunction_chi4_zeros_im_le_25_ncard`: `N(25) = 7`.

**Route.** Up to height `30` (resp. `15`) this is `riemannZeta_zeros_im_le_30`
(`LFunction_chi4_zeros_im_le_15`). Above it, one big rectangle `[0, 1] × [y₀, y₁]` per further
zero (label sum `8`), each with a thin rectangle in the window, consecutive big rectangles
overlapping; `big_thin_zero` locates each zero, `extend_zero_set` extends the zero set by one
point per rectangle. Certificates in `Cert/M4*.lean` (Euler–Maclaurin `N = 20` for `ζ`, `N = 16`
for `χ₋₄`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM

/-- **Extending the zero set by one zero.** If the zero set up to height `T₀` is `S` and a big
rectangle (containing `[0, 1]` in the real direction, from height `≤ T₀` to above `T`) has the
zero set `{1/2 + iγ}` with `T₀ < γ ≤ T`, then the zero set up to height `T` is
`insert (1/2 + iγ) S`. -/
theorem extend_zero_set {Z : ℂ → Prop} {S : Set ℂ} {T₀ T γ : ℝ} (c : ICert)
    (hS : {s | Z s ∧ 0 < s.im ∧ s.im ≤ T₀} = S)
    (hB : {s | s ∈ openRect c.toRect.z c.toRect.w ∧ Z s} = {1 / 2 + γ * I})
    (hstrip : ∀ s, Z s → 0 < s.im → 0 < s.re ∧ s.re < 1)
    (hX₀ : (c.X₀ : ℝ) / D ≤ 0) (hX₁ : 1 ≤ (c.X₁ : ℝ) / D) (hY₀ : (c.Y₀ : ℝ) / D ≤ T₀)
    (hY₁ : T < (c.Y₁ : ℝ) / D) (hT₀ : 0 ≤ T₀) (hγ : T₀ < γ) (hγT : γ ≤ T) :
    {s | Z s ∧ 0 < s.im ∧ s.im ≤ T} = insert (1 / 2 + γ * I) S := by
  have m : 1 / 2 + (γ : ℂ) * I ∈ {s | s ∈ openRect c.toRect.z c.toRect.w ∧ Z s} := by
    rw [hB]; rfl
  have im : (1 / 2 + (γ : ℂ) * I).im = γ := by simp
  ext s
  simp only [mem_ofPred_eq, mem_insert_iff]
  constructor
  · rintro ⟨hz, h0, hTs⟩
    rcases le_or_gt s.im T₀ with hl | hl
    · right
      rw [← hS]
      exact ⟨hz, h0, hl⟩
    · left
      obtain ⟨r0, r1⟩ := hstrip s hz h0
      have hs : s ∈ {s | s ∈ openRect c.toRect.z c.toRect.w ∧ Z s} := by
        refine ⟨?_, hz⟩
        rw [ICert.mem_openRect]
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      rw [hB] at hs
      exact hs
  · rintro (rfl | hs)
    · exact ⟨m.2, by rw [im]; linarith, by rw [im]; exact hγT⟩
    · rw [← hS] at hs
      exact ⟨hs.1, hs.2.1, by linarith [hs.2.2]⟩

/-- Distinct points `1/2 + iγⱼ` for strictly increasing `γ`. -/
theorem ncard_range_half_line {n : ℕ} {γ : Fin n → ℝ} (h : StrictMono γ) :
    (Set.range (fun j => (1 / 2 : ℂ) + (γ j : ℂ) * I)).ncard = n := by
  rw [Set.ncard_range_of_injective]
  · simp
  · intro i j hij
    exact h.injective (by simpa using congrArg Complex.im hij)
"""


def _win(lo):
    """Lean numeral of a window end `lo · 10^-3` (`lo` an integer, or a `Fraction` for a window
    shifted off the grid 10^-3)."""
    if isinstance(lo, int):
        return f"{lo} / 1000"
    return _frac(Fraction(lo) / 1000)


def _chain_theorem(kind, ns, prev, prev_lows, zs, T0, first, win, name, prev_win=None, only=False,
                   rec_depth=None):
    """Lean source of a chained zero-set theorem: from `prev` (the zeros up to height `T0`, with
    window lower ends `prev_lows`) one big/thin rectangle pair per zero in `zs` (`{ns}.Big{k}`,
    `{ns}.Thin{k}`, `k = first, first + 1, ...`), each step by `extend_zero_set`.

    `prev_win = None`: `prev` is a three-zero theorem of `Cert/M3` (named zeros `g1, g2, g3`);
    otherwise `prev` is a chained theorem of the same shape (`∃ γ : Fin n → ℝ, ...`) whose windows
    are `prev_win`, and its zeros enter as `γ 0, …, γ (n - 1)`.

    `only = True`: every `linarith` gets just the two window bounds it needs (`linarith only`),
    one case at a time; with all the window bounds in the context the final `linarith` calls run
    out of heartbeats from about 58 zeros on.

    `rec_depth`: if set, a `set_option maxRecDepth` line before the theorem (from about 74 zeros on
    the elaboration of `![…]` and the membership terms exceeds the default recursion depth)."""
    Z = "riemannZeta" if kind == "zeta" else "LFunction chi4"
    Zp = "riemannZeta" if kind == "zeta" else "(LFunction chi4)"
    uniq = "riemannZeta_unique_zero_of_cert" if kind == "zeta" else "LFunction_chi4_unique_zero_of_cert"
    strip = ("riemannZeta_zero_re_mem" if kind == "zeta" else "LFunction_chi4_zero_re_mem")
    m = len(prev_lows)
    assert first == m + 1
    lows = list(prev_lows) + [z[0] for z in zs]
    n = len(lows)
    T = _frac(zs[-1][3])
    what = "ζ" if kind == "zeta" else "L(·, χ₋₄)"
    L = []
    L.append(f"/-- Windows (lower ends) of the first {n} zeros of `{what}`. -/")
    L.append(f"noncomputable def {win} : Fin {n} → ℝ := ![" + ", ".join(_win(w) for w in lows) + "]")
    L.append("")
    if rec_depth is not None:
        L.append(f"set_option maxRecDepth {rec_depth} in")
    L.append("set_option maxHeartbeats 2000000 in")
    L.append(f"/-- **The zeros of `{what}` with `0 < Im s ≤ {T}`**: exactly {n} simple zeros on the")
    L.append("critical line, strictly increasing in height, each in its window of width `10^-3`. -/")
    L.append(f"theorem {name} :")
    L.append(f"    ∃ γ : Fin {n} → ℝ, StrictMono γ ∧ (∀ j, {win} j < γ j ∧ γ j < {win} j + 1 / 1000) ∧")
    L.append(f"      {{s : ℂ | {Z} s = 0 ∧ 0 < s.im ∧ s.im ≤ {T}}} =")
    L.append("        Set.range (fun j => (1 / 2 : ℂ) + (γ j : ℂ) * I) ∧")
    L.append(f"      ∀ j, analyticOrderAt {Zp} (1 / 2 + (γ j : ℂ) * I) = 1 := by")
    if prev_win is None:
        L.append(f"  obtain ⟨g1, g2, g3, a1, b1, a2, b2, a3, b3, h3, o1, o2, o3⟩ := {prev}")
        old = [f"g{j}" for j in range(1, m + 1)]
    else:
        L.append(f"  obtain ⟨γ, -, hw, h{m}, ho⟩ := {prev}")
        for j in range(m):
            L.append(f"  obtain ⟨a{j + 1}, b{j + 1}⟩ := hw {j}")
        ab = " ".join(f"a{j + 1} b{j + 1}" for j in range(m))
        L.append(f"  norm_num [{prev_win}] at {ab}")
        for j in range(m):
            L.append(f"  have o{j + 1} := ho {j}")
        old = [f"γ {j}" for j in range(m)]
    L.append(f"  have hstrip : ∀ s, {Z} s = 0 → 0 < s.im → 0 < s.re ∧ s.re < 1 :=")
    L.append(f"    fun s hz h0 => {strip} hz (ne_of_gt h0)")
    prevT = T0
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = first + i
        B, Th = f"{ns}.Big{k}", f"{ns}.Thin{k}"
        L.append(f"  obtain ⟨ρ{k}, hB{k}, hre{k}, ho{k}⟩ := {uniq} _ {B}.wf {B}.sym")
        L.append(f"    {B}.y0_nonneg {B}.pieces {B}.label_sum")
        L.append(f"  obtain ⟨ρ{k}', hT{k}, -, -⟩ := {uniq} _ {Th}.wf {Th}.sym")
        L.append(f"    {Th}.y0_nonneg {Th}.pieces {Th}.label_sum")
        L.append(f"  obtain ⟨p{k}0, p{k}1, p{k}2, p{k}3⟩ := {B}.corners")
        L.append(f"  obtain ⟨q{k}0, q{k}1, q{k}2, q{k}3⟩ := {Th}.corners")
        L.append(f"  obtain ⟨g{k}, a{k}, b{k}, hz{k}, e{k}⟩ := big_thin_zero (Z := fun s => {Z} s = 0)")
        L.append(f"    (a := {_win(lo)}) (b := {_win(lo + 1)}) {B}.cert {Th}.cert hB{k} hT{k} hre{k}")
        L.append(f"    (by rw [p{k}0, q{k}0]) (by rw [p{k}1, q{k}1]) (by rw [p{k}2, q{k}2]; norm_num [D])")
        L.append(f"    (by rw [p{k}3, q{k}3]; norm_num [D]) (by rw [q{k}2]; norm_num [D]) (by rw [q{k}3]; norm_num [D])")
        L.append(f"  have o{k} : analyticOrderAt {Zp} (1 / 2 + (g{k} : ℂ) * I) = 1 := e{k} ▸ ho{k}")
        L.append(f"  have h{k} := extend_zero_set (Z := fun s => {Z} s = 0) (T₀ := {_frac(prevT)})")
        L.append(f"    (T := {_frac(Tk)}) {B}.cert h{k - 1} hz{k} hstrip (by rw [p{k}0]; norm_num [D])")
        L.append(f"    (by rw [p{k}1]; norm_num [D]) (by rw [p{k}2]; norm_num [D]) (by rw [p{k}3]; norm_num [D])")
        if only:
            L.append(f"    (by norm_num) (by linarith only [a{k}]) (by linarith only [b{k}])")
        else:
            L.append(f"    (by norm_num) (by linarith) (by linarith)")
        prevT = Tk
    gs = ", ".join(old + [f"g{j}" for j in range(m + 1, n + 1)])
    L.append(f"  refine ⟨![{gs}], ?_, ?_, ?_, ?_⟩")
    L.append("  · rw [Fin.strictMono_iff_lt_succ]")
    L.append("    intro i")
    if only:
        L.append("    fin_cases i")
        for j in range(1, n):
            L.append(f"    · simp; linarith only [b{j}, a{j + 1}]")
        L.append("  · intro j")
        L.append("    fin_cases j")
        for j in range(1, n + 1):
            L.append(f"    · simp [{win}]; constructor <;> linarith only [a{j}, b{j}]")
    else:
        L.append("    fin_cases i <;> simp <;> linarith")
        L.append("  · intro j")
        L.append(f"    fin_cases j <;> simp [{win}] <;> constructor <;> linarith")
    L.append(f"  · rw [h{n}]")
    L.append("    ext s")
    if prev_win is None:
        L.append("    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,")
        L.append("      IsEmpty.exists_iff, or_false, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,")
        L.append("      Fin.succ_zero_eq_one]")
        L.append("    simp only [eq_comm (a := s)]")
        pat = " | ".join(["h"] * n)
        L.append("    constructor")
        L.append(f"    · rintro ({pat}) <;> simp only [h, true_or, or_true]")
        L.append(f"    · rintro ({pat}) <;> simp only [h, true_or, or_true]")
    else:
        # `insert p_n (… (insert p_{m+1} (range (γ ·)))) = range (![γ 0, …, g_n] ·)`
        new = n - m
        L.append("    constructor")
        L.append("    · rintro (" + " | ".join(["rfl"] * new) + " | ⟨j, rfl⟩)")
        for k in range(n, m, -1):
            L.append(f"      · exact ⟨{k - 1}, rfl⟩")
        L.append("      · fin_cases j")
        L.append("        exacts [" + ", ".join(f"⟨{j}, rfl⟩" for j in range(m)) + "]")
        L.append("    · rintro ⟨j, rfl⟩")
        L.append("      fin_cases j")
        terms = []
        for j in range(n):
            if j < m:
                t = f"⟨{j}, rfl⟩"
                depth = new
            else:
                t = "Set.mem_insert _ _"
                depth = n - 1 - j
            for _ in range(depth):
                t = f"Set.mem_insert_of_mem _ ({t})"
            terms.append(t)
        L.append("      exacts [" + terms[0] + ",")
        for t in terms[1:-1]:
            L.append("        " + t + ",")
        L.append("        " + terms[-1] + "]")
    L.append("  · intro j")
    L.append("    fin_cases j")
    L.append("    exacts [" + ", ".join(f"o{j}" for j in range(1, n + 1)) + "]")
    L.append("")
    L.append(f"/-- `N({T}) = {n}` for `{what}`. -/")
    L.append(f"theorem {name}_ncard :")
    L.append(f"    Set.ncard {{s : ℂ | {Z} s = 0 ∧ 0 < s.im ∧ s.im ≤ {T}}} = {n} := by")
    L.append(f"  obtain ⟨γ, hγ, -, h, -⟩ := {name}")
    L.append("  rw [h]")
    L.append("  exact ncard_range_half_line hγ")
    return "\n".join(L)



def _chain_windows_parts(m, n, ks, zs, gvars, vec, win, prev_win, aux, opts, cuts):
    """The windows lemma `{aux}_windows` of `_chain_theorem_split`, split at the indices `cuts`."""
    L = []
    bounds = [0] + list(cuts) + [n]
    assert all(a < b for a, b in zip(bounds, bounds[1:]))
    lows = {k: z[0] for k, z in zip(ks, zs)}
    concl = (f"    ∀ j : Fin {n}, {{lo}} ≤ j.val → j.val < {{hi}} → {win} j < {vec} j ∧\n"
             f"      {vec} j < {win} j + 1 / 1000 := by")

    def hyps(a, b):
        out = []
        if a < m:
            out.append(f"(hw : ∀ j, {prev_win} j < γ j ∧ γ j < {prev_win} j + 1 / 1000)")
        for k in ks:
            if a < k <= b:
                out.append(f"(a{k} : {_win(lows[k])} < g{k}) (b{k} : g{k} < {_win(lows[k] + 1)})")
        return out

    for p, (a, b) in enumerate(zip(bounds, bounds[1:]), 1):
        L += opts
        L.append(f"/-- The points of `{aux}_windows` with index in `[{a}, {b})` lie in their windows. -/")
        L.append(f"theorem {aux}_windows{p} {{γ : Fin {m} → ℝ}} {{{gvars} : ℝ}}")
        for h in hyps(a, b):
            L.append(f"    {h}")
        L.append(concl.format(lo=a, hi=b).replace("    ∀", "    : ∀", 1))
        old = list(range(a, min(b, m)))
        for j in old:
            L.append(f"  obtain ⟨a{j + 1}, b{j + 1}⟩ := hw {j}")
        if old:
            L.append(f"  norm_num [{prev_win}] at " + " ".join(f"a{j + 1} b{j + 1}" for j in old))
        L.append("  intro j hj0 hj1")
        L.append("  fin_cases j")
        for j in range(n):
            if j < a:
                L.append("  · simp at hj0")
            elif j >= b:
                L.append("  · simp at hj1")
            else:
                L.append(f"  · simp [{win}]; constructor <;> linarith only [a{j + 1}, b{j + 1}]")
        L.append("")
    L += opts
    L.append(f"/-- The first {m} points in the windows `{prev_win}` and {n - m} more points in their windows")
    L.append(f"lie in the windows `{win}`. -/")
    L.append(f"theorem {aux}_windows {{γ : Fin {m} → ℝ}} {{{gvars} : ℝ}}")
    L.append(f"    (hw : ∀ j, {prev_win} j < γ j ∧ γ j < {prev_win} j + 1 / 1000)")
    for k in ks:
        L.append(f"    (a{k} : {_win(lows[k])} < g{k}) (b{k} : g{k} < {_win(lows[k] + 1)})")
    L.append(f"    : ∀ j, {win} j < {vec} j ∧")
    L.append(f"      {vec} j < {win} j + 1 / 1000 := by")
    L.append("  intro j")
    for p, (a, b) in enumerate(zip(bounds, bounds[1:]), 1):
        args = (["hw"] if a < m else []) + [f"a{k} b{k}" for k in ks if a < k <= b]
        lo = "(Nat.zero_le _)" if a == 0 else "(by omega)"
        call = f"{aux}_windows{p} {' '.join(args)} j {lo}"
        if b < n:
            L.append(f"  by_cases h{p} : j.val < {b}")
            L.append(f"  · exact {call} h{p}")
        else:
            L.append(f"  exact {call} j.isLt")
    L.append("")
    return L



def _chain_gap_parts(n, win, aux, opts, cuts):
    """The gap lemma `{aux}_gap` of `_chain_theorem_split`, split at the indices `cuts`
    (`0 < c₁ < … < n - 1`) into one lemma `{aux}_gap{p}` per range `[cₚ₋₁, cₚ)` of indices: the cost
    of each case grows with the index, so one lemma for all cases exceeds the heartbeat limit past
    about 165 zeros."""
    bounds = [0] + list(cuts) + [n - 1]
    assert all(a < b for a, b in zip(bounds, bounds[1:]))
    L = []
    for p, (a, b) in enumerate(zip(bounds, bounds[1:]), 1):
        L += opts
        L.append(f"/-- Consecutive windows `{win}` with index in `[{a}, {b})` are disjoint and increasing. -/")
        L.append(f"theorem {aux}_gap{p} (i : ℕ) (h1 : {a} ≤ i) (h2 : i < {b}) :")
        L.append(f"    {win} ⟨i, by omega⟩ + 1 / 1000 ≤ {win} ⟨i + 1, by omega⟩ := by")
        L.append("  interval_cases i <;> norm_num [" + win + "]")
        L.append("")
    L += opts
    L.append(f"/-- Consecutive windows `{win}` are disjoint and increasing. -/")
    L.append(f"theorem {aux}_gap : ∀ i : Fin {n - 1}, {win} i.castSucc + 1 / 1000 ≤ {win} i.succ := by")
    L.append("  rintro ⟨i, hi⟩")
    for p, (a, b) in enumerate(zip(bounds, bounds[1:]), 1):
        if p < len(bounds) - 1:
            L.append(f"  by_cases h{p} : i < {b}")
            L.append(f"  · exact {aux}_gap{p} i (by omega) h{p}")
        else:
            L.append(f"  exact {aux}_gap{p} i (by omega) (by omega)")
    L.append("")
    return L

def _chain_theorem_split(kind, ns, prev, prev_lows, zs, T0, first, win, name, prev_win, aux,
                         rec_depth=2048, win_cuts=None, gap_cuts=None):
    """`_chain_theorem(..., only=True, rec_depth=...)` with the parts whose size grows with the
    number `n` of zeros moved out of the chain theorem into lemmas of their own (`{aux}_gap`,
    `{aux}_strictMono`, `{aux}_windows`, `{aux}_range`, `{aux}_order`), stated for arbitrary
    points; the chain theorem keeps only the rectangle steps and applies them. Lean's peak memory
    grows within one declaration (in `Cert/M27` about 2 GB for each of the strict monotonicity,
    the windows and the set equality), so one declaration per part keeps the module light.
    `prev` is a chained theorem with windows `prev_win`. With `win_cuts` (increasing indices
    `0 < c₁ < … < n`) the windows lemma is split further into one lemma `{aux}_windows{p}` per range
    `[cₚ₋₁, cₚ)` of indices, each with the hypotheses of its range only; the per-case cost grows
    with the index, so one lemma for all cases exceeds the heartbeat limit past about 140 zeros."""
    Z = "riemannZeta" if kind == "zeta" else "LFunction chi4"
    Zp = "riemannZeta" if kind == "zeta" else "(LFunction chi4)"
    uniq = "riemannZeta_unique_zero_of_cert" if kind == "zeta" else "LFunction_chi4_unique_zero_of_cert"
    strip = ("riemannZeta_zero_re_mem" if kind == "zeta" else "LFunction_chi4_zero_re_mem")
    m = len(prev_lows)
    assert first == m + 1
    lows = list(prev_lows) + [z[0] for z in zs]
    n = len(lows)
    new = n - m
    T = _frac(zs[-1][3])
    what = "ζ" if kind == "zeta" else "L(·, χ₋₄)"
    ks = list(range(m + 1, n + 1))
    gs = ", ".join([f"γ {j}" for j in range(m)] + [f"g{k}" for k in ks])
    vec = f"(![{gs}] : Fin {n} → ℝ)"
    gvars = " ".join(f"g{k}" for k in ks)
    opts = [f"set_option maxRecDepth {rec_depth} in", "set_option maxHeartbeats 2000000 in"]
    L = []
    L.append(f"/-- Windows (lower ends) of the first {n} zeros of `{what}`. -/")
    L.append(f"noncomputable def {win} : Fin {n} → ℝ := ![" + ", ".join(_win(w) for w in lows) + "]")
    L.append("")
    # consecutive windows are disjoint and increasing
    if gap_cuts is None:
        L += opts
        L.append(f"/-- Consecutive windows `{win}` are disjoint and increasing. -/")
        L.append(f"theorem {aux}_gap : ∀ i : Fin {n - 1}, {win} i.castSucc + 1 / 1000 ≤ {win} i.succ := by")
        L.append("  intro i")
        L.append("  fin_cases i")
        for j in range(n - 1):
            L.append(f"  · norm_num [{win}]")
        L.append("")
    else:
        L += _chain_gap_parts(n, win, aux, opts, gap_cuts)
    L += opts
    L.append(f"/-- Points in the windows `{win}` are strictly increasing. -/")
    L.append(f"theorem {aux}_strictMono {{x : Fin {n} → ℝ}}")
    L.append(f"    (h : ∀ j, {win} j < x j ∧ x j < {win} j + 1 / 1000) : StrictMono x := by")
    L.append("  rw [Fin.strictMono_iff_lt_succ]")
    L.append("  intro i")
    L.append(f"  linarith only [(h i.castSucc).2, (h i.succ).1, {aux}_gap i]")
    L.append("")
    # the windows of the extended family
    if win_cuts is None:
        L += opts
        L.append(f"/-- The first {m} points in the windows `{prev_win}` and {new} more points in their windows")
        L.append(f"lie in the windows `{win}`. -/")
        L.append(f"theorem {aux}_windows {{γ : Fin {m} → ℝ}} {{{gvars} : ℝ}}")
        L.append(f"    (hw : ∀ j, {prev_win} j < γ j ∧ γ j < {prev_win} j + 1 / 1000)")
        for k, z in zip(ks, zs):
            L.append(f"    (a{k} : {_win(z[0])} < g{k}) (b{k} : g{k} < {_win(z[0] + 1)})")
        L.append(f"    : ∀ j, {win} j < {vec} j ∧")
        L.append(f"      {vec} j < {win} j + 1 / 1000 := by")
        for j in range(m):
            L.append(f"  obtain ⟨a{j + 1}, b{j + 1}⟩ := hw {j}")
        ab = " ".join(f"a{j + 1} b{j + 1}" for j in range(m))
        L.append(f"  norm_num [{prev_win}] at {ab}")
        L.append("  intro j")
        L.append("  fin_cases j")
        for j in range(1, n + 1):
            L.append(f"  · simp [{win}]; constructor <;> linarith only [a{j}, b{j}]")
        L.append("")
    else:
        L += _chain_windows_parts(m, n, ks, zs, gvars, vec, win, prev_win, aux, opts, win_cuts)
    # the zero set
    ins = "Set.range (fun j => (1 / 2 : ℂ) + (γ j : ℂ) * I)"
    for k in ks:
        ins = f"insert (1 / 2 + (g{k} : ℂ) * I) ({ins})" if k > m + 1 else f"insert (1 / 2 + (g{k} : ℂ) * I) ({ins})"
    L += opts
    L.append(f"/-- {new} points inserted into the range of `γ : Fin {m} → ℝ` form the range of one family. -/")
    L.append(f"theorem {aux}_range {{S : Set ℂ}} {{γ : Fin {m} → ℝ}} {{{gvars} : ℝ}}")
    L.append(f"    (h : S = {ins}) :")
    L.append(f"    S = Set.range (fun j => (1 / 2 : ℂ) + ({vec} j : ℂ) * I) := by")
    L.append("  rw [h]")
    L.append("  ext s")
    L.append("  constructor")
    L.append("  · rintro (" + " | ".join(["rfl"] * new) + " | ⟨j, rfl⟩)")
    for k in range(n, m, -1):
        L.append(f"    · exact ⟨{k - 1}, rfl⟩")
    L.append("    · fin_cases j")
    L.append("      exacts [" + ", ".join(f"⟨{j}, rfl⟩" for j in range(m)) + "]")
    L.append("  · rintro ⟨j, rfl⟩")
    L.append("    fin_cases j")
    terms = []
    for j in range(n):
        if j < m:
            t = f"⟨{j}, rfl⟩"
            depth = new
        else:
            t = "Set.mem_insert _ _"
            depth = n - 1 - j
        for _ in range(depth):
            t = f"Set.mem_insert_of_mem _ ({t})"
        terms.append(t)
    L.append("    exacts [" + terms[0] + ",")
    for t in terms[1:-1]:
        L.append("      " + t + ",")
    L.append("      " + terms[-1] + "]")
    L.append("")
    L += opts
    L.append(f"/-- Simple zeros of `{what}` at the points of the extended family. -/")
    L.append(f"theorem {aux}_order {{γ : Fin {m} → ℝ}} {{{gvars} : ℝ}}")
    L.append(f"    (ho : ∀ j, analyticOrderAt {Zp} (1 / 2 + (γ j : ℂ) * I) = 1)")
    for k in ks:
        L.append(f"    (o{k} : analyticOrderAt {Zp} (1 / 2 + (g{k} : ℂ) * I) = 1)")
    L.append(f"    : ∀ j, analyticOrderAt {Zp} (1 / 2 + ({vec} j : ℂ) * I) = 1 := by")
    L.append("  intro j")
    L.append("  fin_cases j")
    L.append("  exacts [" + ", ".join([f"ho {j}" for j in range(m)] + [f"o{k}" for k in ks]) + "]")
    L.append("")
    # the chain theorem
    L += opts
    L.append(f"/-- **The zeros of `{what}` with `0 < Im s ≤ {T}`**: exactly {n} simple zeros on the")
    L.append("critical line, strictly increasing in height, each in its window of width `10^-3`. -/")
    L.append(f"theorem {name} :")
    L.append(f"    ∃ γ : Fin {n} → ℝ, StrictMono γ ∧ (∀ j, {win} j < γ j ∧ γ j < {win} j + 1 / 1000) ∧")
    L.append(f"      {{s : ℂ | {Z} s = 0 ∧ 0 < s.im ∧ s.im ≤ {T}}} =")
    L.append("        Set.range (fun j => (1 / 2 : ℂ) + (γ j : ℂ) * I) ∧")
    L.append(f"      ∀ j, analyticOrderAt {Zp} (1 / 2 + (γ j : ℂ) * I) = 1 := by")
    L.append(f"  obtain ⟨γ, -, hw, h{m}, ho⟩ := {prev}")
    L.append(f"  have hstrip : ∀ s, {Z} s = 0 → 0 < s.im → 0 < s.re ∧ s.re < 1 :=")
    L.append(f"    fun s hz h0 => {strip} hz (ne_of_gt h0)")
    prevT = T0
    for i, (lo, b0, b1, Tk) in enumerate(zs):
        k = first + i
        B, Th = f"{ns}.Big{k}", f"{ns}.Thin{k}"
        L.append(f"  obtain ⟨ρ{k}, hB{k}, hre{k}, ho{k}⟩ := {uniq} _ {B}.wf {B}.sym")
        L.append(f"    {B}.y0_nonneg {B}.pieces {B}.label_sum")
        L.append(f"  obtain ⟨ρ{k}', hT{k}, -, -⟩ := {uniq} _ {Th}.wf {Th}.sym")
        L.append(f"    {Th}.y0_nonneg {Th}.pieces {Th}.label_sum")
        L.append(f"  obtain ⟨p{k}0, p{k}1, p{k}2, p{k}3⟩ := {B}.corners")
        L.append(f"  obtain ⟨q{k}0, q{k}1, q{k}2, q{k}3⟩ := {Th}.corners")
        L.append(f"  obtain ⟨g{k}, a{k}, b{k}, hz{k}, e{k}⟩ := big_thin_zero (Z := fun s => {Z} s = 0)")
        L.append(f"    (a := {_win(lo)}) (b := {_win(lo + 1)}) {B}.cert {Th}.cert hB{k} hT{k} hre{k}")
        L.append(f"    (by rw [p{k}0, q{k}0]) (by rw [p{k}1, q{k}1]) (by rw [p{k}2, q{k}2]; norm_num [D])")
        L.append(f"    (by rw [p{k}3, q{k}3]; norm_num [D]) (by rw [q{k}2]; norm_num [D]) (by rw [q{k}3]; norm_num [D])")
        L.append(f"  have o{k} : analyticOrderAt {Zp} (1 / 2 + (g{k} : ℂ) * I) = 1 := e{k} ▸ ho{k}")
        L.append(f"  have h{k} := extend_zero_set (Z := fun s => {Z} s = 0) (T₀ := {_frac(prevT)})")
        L.append(f"    (T := {_frac(Tk)}) {B}.cert h{k - 1} hz{k} hstrip (by rw [p{k}0]; norm_num [D])")
        L.append(f"    (by rw [p{k}1]; norm_num [D]) (by rw [p{k}2]; norm_num [D]) (by rw [p{k}3]; norm_num [D])")
        L.append(f"    (by norm_num) (by linarith only [a{k}]) (by linarith only [b{k}])")
        prevT = Tk
    abn = " ".join(f"a{k} b{k}" for k in ks)
    on = " ".join(f"o{k}" for k in ks)
    L.append(f"  have hwin := {aux}_windows hw {abn}")
    L.append(f"  exact ⟨_, {aux}_strictMono hwin, hwin, {aux}_range h{n}, {aux}_order ho {on}⟩")
    L.append("")
    L.append(f"/-- `N({T}) = {n}` for `{what}`. -/")
    L.append(f"theorem {name}_ncard :")
    L.append(f"    Set.ncard {{s : ℂ | {Z} s = 0 ∧ 0 < s.im ∧ s.im ≤ {T}}} = {n} := by")
    L.append(f"  obtain ⟨γ, hγ, -, h, -⟩ := {name}")
    L.append("  rw [h]")
    L.append("  exact ncard_range_half_line hγ")
    return "\n".join(L)


def _m4_theorem(kind):
    if kind == "zeta":
        return _chain_theorem("zeta", "M4Zeta", "riemannZeta_zeros_im_le_30", [14134, 21022, 25010],
                              ZETA_M4_ZEROS, "30", 4, "zetaWin50", "riemannZeta_zeros_im_le_50")
    return _chain_theorem("chi4", "M4Chi4", "LFunction_chi4_zeros_im_le_15", [6020, 10243, 12988],
                          CHI4_M4_ZEROS, "15", 4, "chi4Win25", "LFunction_chi4_zeros_im_le_25")


def emit_m4_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M4_FILES if "Data" not in name and name != "M4"]
    src = M4_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m4_theorem("zeta") + "\n\n" + _m4_theorem("chi4") + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M4_FILES = _m4_files()
M4_FILES.append(("M4", emit_m4_main))


# ---------------------------------------------------------------- M5 = Track 2 ter (N(75), N(35))
#
# The chain of M4 continued from the M4 theorems (`extend_zero_set`, one big rectangle per zero,
# consecutive big rectangles overlapping by 0.1). ζ from height 50 to 75 (eight more zeros, the
# first big rectangle starts at 50 inside the gap 49.77 < y < 52.97; γ₁₉ ≈ 75.70 lies above 75.2);
# χ₋₄ from 25 to 35 (five more zeros, γ₁₃ ≈ 36.14 lies above 35.5). Euler–Maclaurin with N = 20
# for ζ (the smallest N for which every thin rectangle certifies: the big ones pass from N = 12 on,
# the thin ones, with an edge within 2.5·10^-4 of the zero, need N = 20) and N = 18 for χ₋₄ (the
# φ-series needs |log((N + 1/4)/(N + 3/4))| |1 - s| ≤ 1 up to height 35.5, so N ≥ 18).

ZETA_M5_ZEROS = [(52970, "50", "54.75", "54.7"), (56446, "54.65", "57.95", "57.9"),
                 (59347, "57.85", "60.15", "60.1"), (60831, "60.05", "63.05", "63"),
                 (65112, "62.95", "66.15", "66.1"), (67079, "66.05", "68.35", "68.3"),
                 (69546, "68.25", "70.85", "70.8"), (72067, "70.75", "75.2", "75")]
CHI4_M5_ZEROS = [(25728, "24.9", "27.45", "27.4"), (28359, "27.35", "29.05", "29"),
                 (29656, "28.95", "31.2", "31.1"), (32592, "31", "33.45", "33.4"),
                 (34199, "33.35", "35.5", "35")]
M5_GAMMAS = dict(zeta=[52.970321477714464, 56.44624769706339, 59.34704400260235, 60.83177852460981,
                       65.1125440480816, 67.07981052949417, 69.54640171117398, 72.0671576744819],
                 chi4=[25.72875642508873, 28.359634343025327, 29.656384014593154, 32.59218652711716,
                       34.19995750921315])
M5_FIRST = dict(zeta=11, chi4=8)
ZETA_M5_CFG = _chain_cfg(dict(N=20, K=8, m=12, k=8), ZETA_M5_ZEROS, M5_GAMMAS["zeta"], 11)
CHI4_M5_CFG = _chain_cfg(dict(N=18, K=8, m=12, k=8, mphi=10), CHI4_M5_ZEROS, M5_GAMMAS["chi4"], 8)


def _m5(kind, which):
    cfg = ZETA_M5_CFG if kind == "zeta" else CHI4_M5_CFG
    return lambda: emit_m2_rect(kind, which, cfg, "M5", "ter", which[0].upper() + which[1:])


def _m5_files():
    out = []
    for kind, ns, zs in (("zeta", "Zeta", ZETA_M5_ZEROS), ("chi4", "Chi4", CHI4_M5_ZEROS)):
        cfg = ZETA_M5_CFG if kind == "zeta" else CHI4_M5_CFG
        out.append((f"M5{ns}Data", (lambda k=kind, c=cfg: (emit_m2_data(k, c, "M5", "ter"), 0, None))))
        for i in range(len(zs)):
            j = M5_FIRST[kind] + i
            for w in (f"big{j}", f"thin{j}"):
                out.append((f"M5{ns}{w[0].upper() + w[1:]}", _m5(kind, w)))
    return out


M5_HEAD = """import RiemannLab.Cert.M4
{imports}

/-!
# Track 2 ter: `N(75) = 18` for `ζ` and `N(35) = 12` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_75`: the zeros of `ζ` with `0 < Im s ≤ 75` are exactly eighteen points
  `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)` (`zetaWin75`), all
  simple; `riemannZeta_zeros_im_le_75_ncard`: `N(75) = 18`.
* `LFunction_chi4_zeros_im_le_35`: the same for `L(·, χ₋₄)` with `0 < Im s ≤ 35` and twelve zeros
  (`chi4Win35`); `LFunction_chi4_zeros_im_le_35_ncard`: `N(35) = 12`.

These are certified finite zero counts; they say nothing about zeros above these heights.

**Route.** Up to height `50` (resp. `25`) this is `riemannZeta_zeros_im_le_50`
(`LFunction_chi4_zeros_im_le_25`). Above it the chain of `Cert/M4` continues: one big rectangle
`[0, 1] × [y₀, y₁]` per further zero (label sum `8`), each with a thin rectangle in the window,
consecutive big rectangles overlapping; `big_thin_zero` locates each zero, `extend_zero_set`
extends the zero set by one point per rectangle. Certificates in `Cert/M5*.lean`
(Euler–Maclaurin `N = 20` for `ζ`, `N = 18` for `χ₋₄`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m5_theorem(kind):
    if kind == "zeta":
        prev_lows = [14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
        return _chain_theorem("zeta", "M5Zeta", "riemannZeta_zeros_im_le_50", prev_lows,
                              ZETA_M5_ZEROS, "50", 11, "zetaWin75", "riemannZeta_zeros_im_le_75",
                              prev_win="zetaWin50")
    prev_lows = [6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
    return _chain_theorem("chi4", "M5Chi4", "LFunction_chi4_zeros_im_le_25", prev_lows,
                          CHI4_M5_ZEROS, "25", 8, "chi4Win35", "LFunction_chi4_zeros_im_le_35",
                          prev_win="chi4Win25")


def emit_m5_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M5_FILES if "Data" not in name and name != "M5"]
    src = M5_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m5_theorem("zeta") + "\n\n" + _m5_theorem("chi4") + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M5_FILES = _m5_files()
M5_FILES.append(("M5", emit_m5_main))


# ---------------------------------------------------------------- M6 = Track 2 quater (N(100))
#
# The ζ chain of M5 continued from `riemannZeta_zeros_im_le_75` (eleven more zeros, heights 75 to
# 100; the first big rectangle starts at 75 inside the gap 72.07 < y < 75.70, inside the last M5
# rectangle [70.75, 75.2]; γ₃₀ ≈ 101.32 lies above 100.2). Consecutive big rectangles overlap by
# 0.1, each chain height lies strictly between two consecutive zeros (the close pairs
# 87.43/88.81 and 94.65/95.87 sit in separate big rectangles). Euler–Maclaurin with N = 26 and
# `exp` scaling 2^-9 (k = 9): at height 100, k = 8 fails the `exp` range check |x| ≤ 1 for
# x = -s log n / 2^k, and with k = 9 every rectangle certifies from N = 26 on (N = 25 leaves the
# Euler–Maclaurin remainder, ~ |B₁₆| |s|^16 / (16! N^15) with K = 8, too large for four of the
# rectangles; with k = 9 the covers fail for every N from 20 to 25).

ZETA_M6_ZEROS = [(75704, "75", "76.45", "76.4"), (77144, "76.35", "78.25", "78.2"),
                 (79337, "78.15", "81.15", "81.1"), (82910, "81.05", "83.85", "83.8"),
                 (84735, "83.75", "86.1", "86.05"), (87425, "86", "88.15", "88.1"),
                 (88809, "88.05", "90.7", "90.65"), (92491, "90.6", "93.6", "93.55"),
                 (94651, "93.5", "95.3", "95.25"), (95870, "95.2", "97.4", "97.35"),
                 (98831, "97.3", "100.2", "100")]
M6_GAMMAS = dict(zeta=[75.70469069908393, 77.1448400688748, 79.33737502024937, 82.91038085408603,
                       84.73549298051705, 87.42527461312523, 88.80911120763446, 92.49189927055849,
                       94.65134404051989, 95.87063422824531, 98.83119421819369])
M6_FIRST = dict(zeta=19)
ZETA_M6_CFG = _chain_cfg(dict(N=26, K=8, m=12, k=9), ZETA_M6_ZEROS, M6_GAMMAS["zeta"], 19)


def _m6(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M6_CFG, "M6", "quater", which[0].upper() + which[1:])


def _m6_files():
    out = [("M6ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M6_CFG, "M6", "quater"), 0, None)))]
    for i in range(len(ZETA_M6_ZEROS)):
        j = M6_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M6Zeta{w[0].upper() + w[1:]}", _m6("zeta", w)))
    return out


M6_HEAD = """import RiemannLab.Cert.M5
{imports}

/-!
# Track 2 quater: `N(100) = 29` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_100`: the zeros of `ζ` with `0 < Im s ≤ 100` are exactly twenty-nine
  points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)` (`zetaWin100`),
  all simple; `riemannZeta_zeros_im_le_100_ncard`: `N(100) = 29`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `75` this is `riemannZeta_zeros_im_le_75`. Above it the chain of
`Cert/M5` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle.
Certificates in `Cert/M6*.lean` (Euler–Maclaurin `N = 26`, `exp` scaling `2^-9`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m6_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS])
    return _chain_theorem("zeta", "M6Zeta", "riemannZeta_zeros_im_le_75", prev_lows,
                          ZETA_M6_ZEROS, "75", 19, "zetaWin100", "riemannZeta_zeros_im_le_100",
                          prev_win="zetaWin75")


def emit_m6_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M6_FILES if "Data" not in name and name != "M6"]
    src = M6_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m6_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M6_FILES = _m6_files()
M6_FILES.append(("M6", emit_m6_main))


# ---------------------------------------------------------------- M7 = Track 2 quinquies (N(45) for χ₋₄)
#
# The χ₋₄ chain of M5 continued from `LFunction_chi4_zeros_im_le_35` (five more zeros, heights
# 35 to 45; the first big rectangle starts at 35 inside the gap 34.20 < y < 36.14, inside the last
# M5 rectangle [33.35, 35.5]; γ₁₈ ≈ 45.60 lies above 45.15). Consecutive big rectangles overlap by
# 0.1, each chain height lies strictly between two consecutive zeros. Euler–Maclaurin with N = 23:
# the φ-series check |ℓ| (|1 - Re s| + |Im s|) ≤ 1 (ℓ = log((N + 1/4)/(N + 3/4)), the kernel uses
# the 1-norm) up to height 45.15 fails for N = 22; `exp` scaling 2^-8 (k = 8) suffices at this
# height. Height 50 (eight zeros, up to [48.65, 50.2]) certifies with N = 26, but costs about
# 55 min of kernel time, so the chain stops at 45.

CHI4_M7_ZEROS = [(36142, "35", "37.35", "37.3"), (38511, "37.25", "39.45", "39.4"),
                 (40322, "39.35", "41.1", "41.05"), (41807, "41", "43.25", "43.2"),
                 (44617, "43.15", "45.15", "45")]
M7_GAMMAS = dict(chi4=[36.14288045830314, 38.51192314171869, 40.322674066690546, 41.80708462000456,
                       44.6178910586623])
M7_FIRST = dict(chi4=13)
CHI4_M7_CFG = _chain_cfg(dict(N=23, K=8, m=12, k=8, mphi=10), CHI4_M7_ZEROS, M7_GAMMAS["chi4"], 13)


def _m7(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M7_CFG, "M7", "quinquies", which[0].upper() + which[1:])


def _m7_files():
    out = [("M7Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M7_CFG, "M7", "quinquies"), 0, None)))]
    for i in range(len(CHI4_M7_ZEROS)):
        j = M7_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M7Chi4{w[0].upper() + w[1:]}", _m7("chi4", w)))
    return out


M7_HEAD = """import RiemannLab.Cert.M5
{imports}

/-!
# Track 2 quinquies: `N(45) = 17` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_45`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 45` are exactly
  seventeen points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win45`), all simple; `LFunction_chi4_zeros_im_le_45_ncard`: `N(45) = 17`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `35` this is `LFunction_chi4_zeros_im_le_35`. Above it the chain of
`Cert/M5` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle.
Certificates in `Cert/M7*.lean` (Euler–Maclaurin `N = 23`, `exp` scaling `2^-8`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m7_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS])
    return _chain_theorem("chi4", "M7Chi4", "LFunction_chi4_zeros_im_le_35", prev_lows,
                          CHI4_M7_ZEROS, "35", 13, "chi4Win45", "LFunction_chi4_zeros_im_le_45",
                          prev_win="chi4Win35")


def emit_m7_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M7_FILES if "Data" not in name and name != "M7"]
    src = M7_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m7_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M7_FILES = _m7_files()
M7_FILES.append(("M7", emit_m7_main))


# ---------------------------------------------------------------- M8 = Track 2 sexies (N(120) for ζ)
#
# The ζ chain of M6 continued from `riemannZeta_zeros_im_le_100` (nine more zeros, heights 100 to
# 120; the first big rectangle starts at 100 inside the gap 98.83 < y < 101.32, inside the last M6
# rectangle [97.3, 100.2]; γ₃₉ ≈ 121.37 lies above 120.2). Consecutive big rectangles overlap by
# 0.1, each chain height lies strictly between two consecutive zeros (the close pair
# 111.03/111.87 sits in separate big rectangles, [109, 111.45] and [111.35, 113.1]).
# Euler–Maclaurin with N = 31 and `exp` scaling 2^-9 (k = 9): k = 8 fails the `exp` range check
# above height 100, and with k = 9 the big rectangles certify from N = 26 on but the thin ones
# need N = 31 (N = 30 fails the covers of the thin rectangles around γ₃₅ and γ₃₈).

ZETA_M8_ZEROS = [(101317, "100", "102.6", "102.55"), (103725, "102.5", "104.6", "104.55"),
                 (105446, "104.5", "106.3", "106.25"), (107168, "106.2", "109.1", "109.05"),
                 (111029, "109", "111.45", "111.4"), (111874, "111.35", "113.1", "113.05"),
                 (114320, "113", "115.3", "115.25"), (116226, "115.2", "117.5", "117.45"),
                 (118790, "117.4", "120.2", "120")]
M8_GAMMAS = dict(zeta=[101.31785100573139, 103.72553804047834, 105.44662305232609, 107.1686111842764,
                       111.02953554316967, 111.87465917699264, 114.32022091545271, 116.22668032085755,
                       118.79078286597622])
M8_FIRST = dict(zeta=30)
ZETA_M8_CFG = _chain_cfg(dict(N=31, K=8, m=12, k=9), ZETA_M8_ZEROS, M8_GAMMAS["zeta"], 30)


def _m8(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M8_CFG, "M8", "sexies", which[0].upper() + which[1:])


def _m8_files():
    out = [("M8ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M8_CFG, "M8", "sexies"), 0, None)))]
    for i in range(len(ZETA_M8_ZEROS)):
        j = M8_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M8Zeta{w[0].upper() + w[1:]}", _m8("zeta", w)))
    return out


M8_HEAD = """import RiemannLab.Cert.M6
{imports}

/-!
# Track 2 sexies: `N(120) = 38` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_120`: the zeros of `ζ` with `0 < Im s ≤ 120` are exactly
  thirty-eight points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`zetaWin120`), all simple; `riemannZeta_zeros_im_le_120_ncard`: `N(120) = 38`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `100` this is `riemannZeta_zeros_im_le_100`. Above it the chain of
`Cert/M6` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle.
Certificates in `Cert/M8*.lean` (Euler–Maclaurin `N = 31`, `exp` scaling `2^-9`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m8_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS])
    return _chain_theorem("zeta", "M8Zeta", "riemannZeta_zeros_im_le_100", prev_lows,
                          ZETA_M8_ZEROS, "100", 30, "zetaWin120", "riemannZeta_zeros_im_le_120",
                          prev_win="zetaWin100")


def emit_m8_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M8_FILES if "Data" not in name and name != "M8"]
    src = M8_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m8_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M8_FILES = _m8_files()
M8_FILES.append(("M8", emit_m8_main))


# ---------------------------------------------------------------- M9 = Track 2 septies (N(135) for ζ)
#
# The ζ chain of M8 continued from `riemannZeta_zeros_im_le_120` (eight more zeros, heights 120 to
# 135; the first big rectangle starts at 119.9 inside the gap 118.79 < y < 121.37, inside the last
# M8 rectangle [117.4, 120.2]; γ₄₇ ≈ 138.12 lies above 135.4). Consecutive big rectangles overlap
# by 0.1, each chain height lies strictly between two consecutive zeros.
# Euler–Maclaurin with N = 36, `exp` scaling 2^-9 (k = 9) and `exp` Taylor degree m = 11: N = 35
# fails the covers of the thin rectangles around γ₄₅ and γ₄₆ (N = 34 also around γ₄₃, γ₄₄); m = 11
# certifies with the same leaves as m = 12 and is cheaper in the kernel. Height 140 (ten more
# zeros) also certifies, with N = 41, k = 10 (k = 9 fails the `exp` range check there, and the
# thin rectangle around γ₄₇ ≈ 138.116, 4·10^-5 above its window end, needs N = 41), but took about
# 47 min of kernel time, over the budget of this stage.

ZETA_M9_ZEROS = [(121370, "119.9", "122.2", "122.1"), (122946, "122", "123.7", "123.6"),
                 (124256, "123.5", "126", "125.9"), (127516, "125.8", "128.6", "128.5"),
                 (129578, "128.4", "130.4", "130.3"), (131087, "130.2", "132.4", "132.3"),
                 (133497, "132.2", "134.2", "134.1"), (134756, "134", "135.4", "135")]
M9_GAMMAS = dict(zeta=[121.37012500242065, 122.94682929355258, 124.25681855434577, 127.5166838795965,
                       129.57870419995606, 131.08768853093267, 133.4977372029976, 134.75650975337388])
M9_FIRST = dict(zeta=39)
ZETA_M9_CFG = _chain_cfg(dict(N=36, K=8, m=11, k=9), ZETA_M9_ZEROS, M9_GAMMAS["zeta"], 39)


def _m9(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M9_CFG, "M9", "septies", which[0].upper() + which[1:])


def _m9_files():
    out = [("M9ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M9_CFG, "M9", "septies"), 0, None)))]
    for i in range(len(ZETA_M9_ZEROS)):
        j = M9_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M9Zeta{w[0].upper() + w[1:]}", _m9("zeta", w)))
    return out


M9_HEAD = """import RiemannLab.Cert.M8
{imports}

/-!
# Track 2 septies: `N(135) = 46` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_135`: the zeros of `ζ` with `0 < Im s ≤ 135` are exactly
  forty-six points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`zetaWin135`), all simple; `riemannZeta_zeros_im_le_135_ncard`: `N(135) = 46`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `120` this is `riemannZeta_zeros_im_le_120`. Above it the chain of
`Cert/M8` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle.
Certificates in `Cert/M9*.lean` (Euler–Maclaurin `N = 36`, `exp` scaling `2^-9`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m9_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS])
    return _chain_theorem("zeta", "M9Zeta", "riemannZeta_zeros_im_le_120", prev_lows,
                          ZETA_M9_ZEROS, "120", 39, "zetaWin135", "riemannZeta_zeros_im_le_135",
                          prev_win="zetaWin120")


def emit_m9_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M9_FILES if "Data" not in name and name != "M9"]
    src = M9_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m9_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M9_FILES = _m9_files()
M9_FILES.append(("M9", emit_m9_main))


# ---------------------------------------------------------------- M10 = Track 2 octies (N(145) for ζ)
#
# The ζ chain of M9 continued from `riemannZeta_zeros_im_le_135` (four more zeros, heights 135 to
# 145; the first big rectangle starts at 135 inside the gap 134.76 < y < 138.12, inside the last
# M9 rectangle [134, 135.4]; γ₅₁ ≈ 146.00 lies above 145.2). Consecutive big rectangles overlap
# by 0.1, each chain height lies strictly between two consecutive zeros.
# γ₄₇ ≈ 138.116042 lies only 4.2·10^-5 above 138.116, so its window of width 10^-3 is shifted to
# [138.1155, 138.1165] (lower end 276231/2000, γ₄₇ near the centre) instead of the grid window
# [138.116, 138.117]; the thin rectangle then keeps the full margin 2.5·10^-4 (with the grid window
# it needs N = 41). Euler–Maclaurin with N = 38, `exp` scaling 2^-10 (k = 10) and `exp` Taylor
# degree m = 9: k = 9 fails the `exp` range check for N ≥ 36 at this height, N = 37 fails the
# covers of the thin rectangles around γ₄₈, γ₄₉ and γ₅₀, m = 8 fails the thin covers.

ZETA_M10_ZEROS = [(Fraction(276231, 2), "135", "138.9", "138.8"), (139736, "138.8", "140.4", "140.3"),
                  (141123, "140.3", "142.2", "142.1"), (143111, "142.1", "145.2", "145")]
M10_GAMMAS = dict(zeta=[138.11604205453344, 139.7362089521214, 141.1237074040211, 143.11184580762063])
M10_FIRST = dict(zeta=47)
ZETA_M10_CFG = _chain_cfg(dict(N=38, K=8, m=9, k=10), ZETA_M10_ZEROS, M10_GAMMAS["zeta"], 47)


def _m10(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M10_CFG, "M10", "octies", which[0].upper() + which[1:])


def _m10_files():
    out = [("M10ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M10_CFG, "M10", "octies"), 0, None)))]
    for i in range(len(ZETA_M10_ZEROS)):
        j = M10_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M10Zeta{w[0].upper() + w[1:]}", _m10("zeta", w)))
    return out


M10_HEAD = """import RiemannLab.Cert.M9
{imports}

/-!
# Track 2 octies: `N(145) = 50` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_145`: the zeros of `ζ` with `0 < Im s ≤ 145` are exactly
  fifty points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`zetaWin145`), all simple; `riemannZeta_zeros_im_le_145_ncard`: `N(145) = 50`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `135` this is `riemannZeta_zeros_im_le_135`. Above it the chain of
`Cert/M9` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. The window
of `γ₄₇ ≈ 138.116` is `(138.1155, 138.1165)`, off the grid `10^-3`, so that `γ₄₇` sits near its
centre. Certificates in `Cert/M10*.lean` (Euler–Maclaurin `N = 38`, `exp` scaling `2^-10`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m10_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS])
    return _chain_theorem("zeta", "M10Zeta", "riemannZeta_zeros_im_le_135", prev_lows,
                          ZETA_M10_ZEROS, "135", 47, "zetaWin145", "riemannZeta_zeros_im_le_145",
                          prev_win="zetaWin135")


def emit_m10_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M10_FILES if "Data" not in name and name != "M10"]
    src = M10_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m10_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M10_FILES = _m10_files()
M10_FILES.append(("M10", emit_m10_main))


# ---------------------------------------------------------------- M11 = Track 2 nonies (N(50) for χ₋₄)
#
# The χ₋₄ chain of M7 continued from `LFunction_chi4_zeros_im_le_45` (three more zeros, heights
# 45 to 50; the first big rectangle starts at 44.9 inside the gap 44.62 < y < 45.60, inside the last
# M7 rectangle [43.15, 45.15]; γ₂₁ ≈ 51.69 lies above 50.2). Consecutive big rectangles overlap by
# 0.1, each chain height lies strictly between two consecutive zeros. Euler–Maclaurin with N = 26
# (the φ-series check at the top corner 50.2 fails for N = 25), `exp` scaling 2^-8 (k = 7 fails the
# `exp` range check), `exp` Taylor degree m = 8 (m = 7 fails the covers) and φ order mphi = 5
# (mphi = 4 fails the covers); these are the smallest values the generator accepts.

CHI4_M11_ZEROS = [(45599, "44.9", "46.6", "46.5"), (47741, "46.5", "48.6", "48.5"),
                  (49723, "48.5", "50.2", "50")]
M11_GAMMAS = dict(chi4=[45.599584396791567, 47.741562280939141, 49.723129323782586])
M11_FIRST = dict(chi4=18)
CHI4_M11_CFG = _chain_cfg(dict(N=26, K=8, m=8, k=8, mphi=5), CHI4_M11_ZEROS, M11_GAMMAS["chi4"], 18)


def _m11(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M11_CFG, "M11", "nonies", which[0].upper() + which[1:])


def _m11_files():
    out = [("M11Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M11_CFG, "M11", "nonies"), 0, None)))]
    for i in range(len(CHI4_M11_ZEROS)):
        j = M11_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M11Chi4{w[0].upper() + w[1:]}", _m11("chi4", w)))
    return out


M11_HEAD = """import RiemannLab.Cert.M7
{imports}

/-!
# Track 2 nonies: `N(50) = 20` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_50`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 50` are exactly
  twenty points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win50`), all simple; `LFunction_chi4_zeros_im_le_50_ncard`: `N(50) = 20`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `45` this is `LFunction_chi4_zeros_im_le_45`. Above it the chain of
`Cert/M7` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle.
Certificates in `Cert/M11*.lean` (Euler–Maclaurin `N = 26`, `exp` scaling `2^-8`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m11_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS])
    return _chain_theorem("chi4", "M11Chi4", "LFunction_chi4_zeros_im_le_45", prev_lows,
                          CHI4_M11_ZEROS, "45", 18, "chi4Win50", "LFunction_chi4_zeros_im_le_50",
                          prev_win="chi4Win45")


def emit_m11_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M11_FILES if "Data" not in name and name != "M11"]
    src = M11_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m11_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M11_FILES = _m11_files()
M11_FILES.append(("M11", emit_m11_main))


# ---------------------------------------------------------------- M12 = Track 2 decies (N(160) for ζ)
#
# The ζ chain of M10 continued from `riemannZeta_zeros_im_le_145` (eight more zeros, heights 145 to
# 160; the first big rectangle starts at 145 inside the gap 143.11 < y < 146.00, inside the last
# M10 rectangle [142.1, 145.2]; γ₅₉ ≈ 161.19 lies above 160.2). Consecutive big rectangles overlap
# by 0.1, each chain height lies strictly between two consecutive zeros.
# γ₅₁ ≈ 146.000982, γ₅₆ ≈ 156.112909 and γ₅₈ ≈ 158.849988 lie within 10^-4 of a point of the grid
# 10^-3, so their windows of width 10^-3 are shifted by 5·10^-4 to (146.0005, 146.0015),
# (156.1125, 156.1135) and (158.8495, 158.8505) (the zero near the centre). Euler–Maclaurin with
# N = 43, `exp` scaling 2^-10 (k = 10) and `exp` Taylor degree m = 9: N = 42 fails the covers of the
# thin rectangles around γ₅₇ and γ₅₈, k = 9 fails the `exp` range check, m = 8 fails the thin covers.

ZETA_M12_ZEROS = [(Fraction(292001, 2), "145", "146.7", "146.6"), (147422, "146.6", "149.1", "149"),
                  (150053, "149", "150.6", "150.5"), (150925, "150.5", "152.1", "152"),
                  (153024, "152", "155.1", "155"), (Fraction(312225, 2), "155", "156.9", "156.8"),
                  (157597, "156.8", "158.3", "158.2"), (Fraction(317699, 2), "158.2", "160.2", "160")]
M12_GAMMAS = dict(zeta=[146.00098248676552, 147.4227653425596, 150.05352042078488, 150.92525761224147,
                        153.0246938111989, 156.11290929423787, 157.59759181759406, 158.8499881714205])
M12_FIRST = dict(zeta=51)
ZETA_M12_CFG = _chain_cfg(dict(N=43, K=8, m=9, k=10), ZETA_M12_ZEROS, M12_GAMMAS["zeta"], 51)


def _m12(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M12_CFG, "M12", "decies", which[0].upper() + which[1:])


def _m12_files():
    out = [("M12ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M12_CFG, "M12", "decies"), 0, None)))]
    for i in range(len(ZETA_M12_ZEROS)):
        j = M12_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M12Zeta{w[0].upper() + w[1:]}", _m12("zeta", w)))
    return out


M12_HEAD = """import RiemannLab.Cert.M10
{imports}

/-!
# Track 2 decies: `N(160) = 58` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_160`: the zeros of `ζ` with `0 < Im s ≤ 160` are exactly
  fifty-eight points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`zetaWin160`), all simple; `riemannZeta_zeros_im_le_160_ncard`: `N(160) = 58`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `145` this is `riemannZeta_zeros_im_le_145`. Above it the chain of
`Cert/M10` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. The windows
of `γ₅₁ ≈ 146.001`, `γ₅₆ ≈ 156.113` and `γ₅₈ ≈ 158.850` are `(146.0005, 146.0015)`,
`(156.1125, 156.1135)` and `(158.8495, 158.8505)`, off the grid `10^-3`, so that each zero sits
near the centre of its window. Certificates in `Cert/M12*.lean` (Euler–Maclaurin `N = 43`, `exp`
scaling `2^-10`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m12_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS])
    return _chain_theorem("zeta", "M12Zeta", "riemannZeta_zeros_im_le_145", prev_lows,
                          ZETA_M12_ZEROS, "145", 51, "zetaWin160", "riemannZeta_zeros_im_le_160",
                          prev_win="zetaWin145", only=True)


def emit_m12_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M12_FILES if "Data" not in name and name != "M12"]
    src = M12_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m12_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M12_FILES = _m12_files()
M12_FILES.append(("M12", emit_m12_main))


# ---------------------------------------------------------------- M13 = Track 2 undecies (N(T) for ζ above 160)
#
# The ζ chain of M12 continued from `riemannZeta_zeros_im_le_160` (heights 160 to 175; the first
# big rectangle starts at 160 inside the gap 158.85 < y < 161.19, inside the last M12 rectangle
# [158.2, 160.2]; γ₆₇ ≈ 176.44 lies above 175.2). Consecutive big rectangles overlap by 0.1, each
# chain height lies strictly between two consecutive zeros.
# γ₅₉ ≈ 161.188964, γ₆₁ ≈ 165.537069 and γ₆₄ ≈ 169.911976 lie within 10^-4 of a point of the grid
# 10^-3, so their windows of width 10^-3 are shifted by 5·10^-4 to (161.1885, 161.1895),
# (165.5365, 165.5375) and (169.9115, 169.9125) (the zero near the centre). Euler–Maclaurin with
# N = 47, `exp` scaling 2^-10 (k = 10) and `exp` Taylor degree m = 10: N = 46 fails the cover of
# the thin rectangle around γ₆₆ (also with m up to 12 and k up to 12), k = 9 fails the `exp` range
# check, m = 9 fails the thin cover around γ₆₆.

ZETA_M13_ZEROS = [(Fraction(322377, 2), "160", "162.2", "162.1"), (163030, "162.1", "164.4", "164.3"),
                  (Fraction(331073, 2), "164.3", "166.5", "166.4"), (167184, "166.4", "168.2", "168.1"),
                  (169094, "168.1", "169.6", "169.5"), (Fraction(339823, 2), "169.5", "171.1", "171"),
                  (173411, "171", "174.2", "174.1"), (174754, "174.1", "175.2", "175")]
M13_GAMMAS = dict(zeta=[161.18896413759603, 163.030709687182, 165.5370691879004, 167.1844399781745,
                        169.09451541556882, 169.9119764794117, 173.41153651959155, 174.75419152336573])
M13_FIRST = dict(zeta=59)
ZETA_M13_CFG = _chain_cfg(dict(N=47, K=8, m=10, k=10), ZETA_M13_ZEROS, M13_GAMMAS["zeta"], 59)



def _m13(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M13_CFG, "M13", "undecies", which[0].upper() + which[1:])


def _m13_files():
    out = [("M13ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M13_CFG, "M13", "undecies"), 0, None)))]
    for i in range(len(ZETA_M13_ZEROS)):
        j = M13_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M13Zeta{w[0].upper() + w[1:]}", _m13("zeta", w)))
    return out


M13_HEAD = """import RiemannLab.Cert.M12
{imports}

/-!
# Track 2 undecies: `N(175) = 66` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_175`: the zeros of `ζ` with `0 < Im s ≤ 175` are exactly
  sixty-six points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`zetaWin175`), all simple; `riemannZeta_zeros_im_le_175_ncard`: `N(175) = 66`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `160` this is `riemannZeta_zeros_im_le_160`. Above it the chain of
`Cert/M12` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. The windows
of `γ₅₉ ≈ 161.189`, `γ₆₁ ≈ 165.537` and `γ₆₄ ≈ 169.912` are `(161.1885, 161.1895)`,
`(165.5365, 165.5375)` and `(169.9115, 169.9125)`, off the grid `10^-3`, so that each zero sits
near the centre of its window. Certificates in `Cert/M13*.lean` (Euler–Maclaurin `N = 47`, `exp`
scaling `2^-10`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m13_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS] + [z[0] for z in ZETA_M12_ZEROS])
    return _chain_theorem("zeta", "M13Zeta", "riemannZeta_zeros_im_le_160", prev_lows,
                          ZETA_M13_ZEROS, "160", 59, "zetaWin175", "riemannZeta_zeros_im_le_175",
                          prev_win="zetaWin160", only=True)


def emit_m13_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M13_FILES if "Data" not in name and name != "M13"]
    src = M13_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m13_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M13_FILES = _m13_files()
M13_FILES.append(("M13", emit_m13_main))


# ---------------------------------------------------------------- M14 = Track 2 duodecies (N(T) for χ₋₄ above 50)
#
# The χ₋₄ chain of M11 continued from `LFunction_chi4_zeros_im_le_50` (five more zeros, heights 50
# to 60; the first big rectangle starts at 50 inside the gap 49.72 < y < 51.69, inside the last M11
# rectangle [48.5, 50.2]; γ₂₆ ≈ 60.42 lies above 60.2). Consecutive big rectangles overlap by 0.1,
# each chain height lies strictly between two consecutive zeros.
# γ₂₁ ≈ 51.686093 lies within 10^-4 of a point of the grid 10^-3, so its window of width 10^-3 is
# shifted by 5·10^-4 to (51.6855, 51.6865) (the zero near the centre). Euler–Maclaurin with N = 31
# (the φ-series check at the top corner 60.2 fails for N = 30), `exp` scaling 2^-8 (k = 7 fails the
# `exp` range check), `exp` Taylor degree m = 9 (m = 8 fails the thin covers) and φ order mphi = 5
# (mphi = 4 fails the thin covers); these are the smallest values the generator accepts.

CHI4_M14_ZEROS = [(Fraction(103371, 2), "50", "52.2", "52.1"), (52768, "52.1", "54.1", "54"),
                  (55267, "54", "56.2", "56.1"), (56934, "56.1", "57.6", "57.5"),
                  (58116, "57.5", "60.2", "60")]
M14_GAMMAS = dict(chi4=[51.68609345287053, 52.768820767804726, 55.267543584699226, 56.9343740552023,
                        58.11670711067392])
M14_FIRST = dict(chi4=21)
CHI4_M14_CFG = _chain_cfg(dict(N=31, K=8, m=9, k=8, mphi=5), CHI4_M14_ZEROS, M14_GAMMAS["chi4"], 21)


def _m14(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M14_CFG, "M14", "duodecies", which[0].upper() + which[1:])


def _m14_files():
    out = [("M14Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M14_CFG, "M14", "duodecies"), 0, None)))]
    for i in range(len(CHI4_M14_ZEROS)):
        j = M14_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M14Chi4{w[0].upper() + w[1:]}", _m14("chi4", w)))
    return out


M14_HEAD = """import RiemannLab.Cert.M11
{imports}

/-!
# Track 2 duodecies: `N(60) = 25` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_60`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 60` are exactly
  twenty-five points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win60`), all simple; `LFunction_chi4_zeros_im_le_60_ncard`: `N(60) = 25`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `50` this is `LFunction_chi4_zeros_im_le_50`. Above it the chain of
`Cert/M11` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. The window
of `γ₂₁ ≈ 51.686` is `(51.6855, 51.6865)`, off the grid `10^-3`, so that the zero sits near the
centre of its window. Certificates in `Cert/M14*.lean` (Euler–Maclaurin `N = 31`, `exp` scaling
`2^-8`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m14_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS])
    return _chain_theorem("chi4", "M14Chi4", "LFunction_chi4_zeros_im_le_50", prev_lows,
                          CHI4_M14_ZEROS, "50", 21, "chi4Win60", "LFunction_chi4_zeros_im_le_60",
                          prev_win="chi4Win50", only=True)


def emit_m14_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M14_FILES if "Data" not in name and name != "M14"]
    src = M14_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m14_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M14_FILES = _m14_files()
M14_FILES.append(("M14", emit_m14_main))


# ---------------------------------------------------------------- M15 = Track 2 terdecies (N(T) for ζ above 175)
#
# The ζ chain of M13 continued from `riemannZeta_zeros_im_le_175` (heights 175 to 190; the first
# big rectangle starts at 175 inside the gap 174.75 < y < 176.44, inside the last M13 rectangle
# [174.1, 175.2]; γ₇₅ ≈ 192.03 lies above 190.2). Consecutive big rectangles overlap by 0.1, each
# chain height lies strictly between two consecutive zeros.
# γ₇₀ ≈ 182.207078 and γ₇₃ ≈ 187.228923 lie within 10^-4 of a point of the grid 10^-3, so their
# windows of width 10^-3 are shifted by 5·10^-4 to (182.2065, 182.2075) and (187.2285, 187.2295)
# (the zero near the centre). Euler–Maclaurin with N = 52, `exp` scaling 2^-10 (k = 10) and `exp`
# Taylor degree m = 10: N = 51 fails the cover of the thin rectangle around γ₇₂ (also with m up to
# 12 and k up to 12), k = 9 fails the `exp` range check, m = 9 fails the thin covers around γ₇₁
# and γ₇₂.

ZETA_M15_ZEROS = [(176441, "175", "177.5", "177.4"), (178377, "177.4", "179.2", "179.1"),
                  (179916, "179.1", "181.1", "181"), (Fraction(364413, 2), "181", "183.6", "183.5"),
                  (184874, "183.5", "185.3", "185.2"), (185598, "185.2", "186.5", "186.4"),
                  (Fraction(374457, 2), "186.4", "188.4", "188.3"), (189416, "188.3", "190.2", "190")]
M15_GAMMAS = dict(zeta=[176.44143429771042, 178.37740777609998, 179.916484020257, 182.20707848436646,
                        184.87446784838751, 185.59878367770747, 187.22892258350185, 189.41615865601694])
M15_FIRST = dict(zeta=67)
ZETA_M15_CFG = _chain_cfg(dict(N=52, K=8, m=10, k=10), ZETA_M15_ZEROS, M15_GAMMAS["zeta"], 67)


def _m15(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M15_CFG, "M15", "terdecies", which[0].upper() + which[1:])


def _m15_files():
    out = [("M15ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M15_CFG, "M15", "terdecies"), 0, None)))]
    for i in range(len(ZETA_M15_ZEROS)):
        j = M15_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M15Zeta{w[0].upper() + w[1:]}", _m15("zeta", w)))
    return out


M15_HEAD = """import RiemannLab.Cert.M13
{imports}

/-!
# Track 2 terdecies: `N(190) = 74` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_190`: the zeros of `ζ` with `0 < Im s ≤ 190` are exactly
  seventy-four points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`zetaWin190`), all simple; `riemannZeta_zeros_im_le_190_ncard`: `N(190) = 74`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `175` this is `riemannZeta_zeros_im_le_175`. Above it the chain of
`Cert/M13` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. The windows
of `γ₇₀ ≈ 182.207` and `γ₇₃ ≈ 187.229` are `(182.2065, 182.2075)` and `(187.2285, 187.2295)`,
off the grid `10^-3`, so that each zero sits near the centre of its window. Certificates in
`Cert/M15*.lean` (Euler–Maclaurin `N = 52`, `exp` scaling `2^-10`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m15_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS] + [z[0] for z in ZETA_M12_ZEROS]
                 + [z[0] for z in ZETA_M13_ZEROS])
    return _chain_theorem("zeta", "M15Zeta", "riemannZeta_zeros_im_le_175", prev_lows,
                          ZETA_M15_ZEROS, "175", 67, "zetaWin190", "riemannZeta_zeros_im_le_190",
                          prev_win="zetaWin175", only=True, rec_depth=2048)


def emit_m15_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M15_FILES if "Data" not in name and name != "M15"]
    src = M15_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m15_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M15_FILES = _m15_files()
M15_FILES.append(("M15", emit_m15_main))


# ---------------------------------------------------------------- M16 = Track 2 quattuordecies (N(T) for χ₋₄ above 60)
#
# The χ₋₄ chain of M14 continued from `LFunction_chi4_zeros_im_le_60` (five more zeros, heights 60
# to 68; the first big rectangle starts at 60 inside the gap 58.12 < y < 60.42, inside the last M14
# rectangle [57.5, 60.2]; γ₃₁ ≈ 68.366 lies above 68.1). Consecutive big rectangles overlap by 0.1,
# each chain height lies strictly between two consecutive zeros.
# γ₃₀ ≈ 67.636921 lies within 10^-4 of a point of the grid 10^-3, so its window of width 10^-3 is
# shifted by 5·10^-4 to (67.6365, 67.6375) (the zero near the centre). Euler–Maclaurin with N = 35
# (the φ-series check at the top corner 68.1 fails for N = 34), `exp` scaling 2^-8 (k = 7 fails the
# `exp` range check), `exp` Taylor degree m = 10 (m = 9 fails the thin covers around γ₂₉ and γ₃₀)
# and φ order mphi = 5 (mphi = 4 fails the thin covers around γ₂₉ and γ₃₀); these are the smallest
# values the generator accepts. Height 70 (one more rectangle [68, 70.1] around γ₃₁ ≈ 68.366, below
# γ₃₂ ≈ 70.186; N = 36 for the top corner 70.1) passes the generator (668 leaves) but takes about
# 55-65 min of kernel time summed, above the budget of this stage.

CHI4_M16_ZEROS = [(60421, "60", "61.3", "61.2"), (62008, "61.2", "62.9", "62.8"),
                  (63714, "62.8", "64.4", "64.3"), (64976, "64.3", "66.4", "66.3"),
                  (Fraction(135273, 2), "66.3", "68.1", "68")]
M16_GAMMAS = dict(chi4=[60.42171394900783, 62.00863228576777, 63.71464111878543, 64.976170573096,
                        67.63692086354607])
M16_FIRST = dict(chi4=26)
CHI4_M16_CFG = _chain_cfg(dict(N=35, K=8, m=10, k=8, mphi=5), CHI4_M16_ZEROS, M16_GAMMAS["chi4"], 26)


def _m16(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M16_CFG, "M16", "quattuordecies", which[0].upper() + which[1:])


def _m16_files():
    out = [("M16Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M16_CFG, "M16", "quattuordecies"), 0, None)))]
    for i in range(len(CHI4_M16_ZEROS)):
        j = M16_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M16Chi4{w[0].upper() + w[1:]}", _m16("chi4", w)))
    return out


M16_HEAD = """import RiemannLab.Cert.M14
{imports}

/-!
# Track 2 quattuordecies: `N(68) = 30` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_68`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 68` are exactly
  thirty points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win68`), all simple; `LFunction_chi4_zeros_im_le_68_ncard`: `N(68) = 30`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `60` this is `LFunction_chi4_zeros_im_le_60`. Above it the chain of
`Cert/M14` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. The window
of `γ₃₀ ≈ 67.637` is `(67.6365, 67.6375)`, off the grid `10^-3`, so that the zero sits near the
centre of its window. Certificates in `Cert/M16*.lean` (Euler–Maclaurin `N = 35`, `exp` scaling
`2^-8`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m16_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS])
    return _chain_theorem("chi4", "M16Chi4", "LFunction_chi4_zeros_im_le_60", prev_lows,
                          CHI4_M16_ZEROS, "60", 26, "chi4Win68", "LFunction_chi4_zeros_im_le_68",
                          prev_win="chi4Win60", only=True)


def emit_m16_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M16_FILES if "Data" not in name and name != "M16"]
    src = M16_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m16_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M16_FILES = _m16_files()
M16_FILES.append(("M16", emit_m16_main))



# ---------------------------------------------------------------- M17 = Track 2 quindecies (N(T) for ζ above 190)
#
# The ζ chain of M15 continued from `riemannZeta_zeros_im_le_190` (heights 190 to 203; the first
# big rectangle starts at 190 inside the gap 189.42 < y < 192.03, inside the last M15 rectangle
# [188.3, 190.2]; γ₈₂ ≈ 204.190 lies above 203.1). Consecutive big rectangles overlap by 0.1, each
# chain height lies strictly between two consecutive zeros. No zero lies within 10^-4 of a point
# of the grid 10^-3, so all windows are on the grid. Euler–Maclaurin with N = 54, `exp` scaling
# 2^-10 (k = 10) and `exp` Taylor degree m = 11: N = 53 fails the cover of the thin rectangle
# around γ₈₁ (also with m up to 12 and k up to 12; N = 53, k = 10, m = 10 suffices up to height
# 202), k = 9 fails the `exp` range check, m = 10 fails the thin cover around γ₈₁ and m = 9 the
# thin covers around γ₇₅, …, γ₈₁. Height 205 (an eighth rectangle [203, 205.1] around
# γ₈₂ ≈ 204.190, below γ₈₃ ≈ 205.395) passes the generator with N = 54 too, but would take about
# 55 min of kernel time summed, at the limit of the budget of this stage.

ZETA_M17_ZEROS = [(192026, "190", "192.6", "192.5"), (193079, "192.5", "194.6", "194.5"),
                  (195265, "194.5", "196.1", "196"), (196876, "196", "197.5", "197.4"),
                  (198015, "197.4", "200.1", "200"), (201264, "200", "202.1", "202"),
                  (202493, "202", "203.1", "203")]
M17_GAMMAS = dict(zeta=[192.0266563607138, 193.0797266038457, 195.26539667952923, 196.87648184095832,
                        198.01530967625192, 201.2647519437038, 202.49359451414054])
M17_FIRST = dict(zeta=75)
ZETA_M17_CFG = _chain_cfg(dict(N=54, K=8, m=11, k=10), ZETA_M17_ZEROS, M17_GAMMAS["zeta"], 75)


def _m17(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M17_CFG, "M17", "quindecies", which[0].upper() + which[1:])


def _m17_files():
    out = [("M17ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M17_CFG, "M17", "quindecies"), 0, None)))]
    for i in range(len(ZETA_M17_ZEROS)):
        j = M17_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M17Zeta{w[0].upper() + w[1:]}", _m17("zeta", w)))
    return out


M17_HEAD = """import RiemannLab.Cert.M15
{imports}

/-!
# Track 2 quindecies: `N(203) = 81` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_203`: the zeros of `ζ` with `0 < Im s ≤ 203` are exactly
  eighty-one points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`zetaWin203`), all simple; `riemannZeta_zeros_im_le_203_ncard`: `N(203) = 81`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `190` this is `riemannZeta_zeros_im_le_190`. Above it the chain of
`Cert/M15` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M17*.lean` (Euler–Maclaurin `N = 54`, `exp` scaling `2^-10`, `exp` degree `11`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m17_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS] + [z[0] for z in ZETA_M12_ZEROS]
                 + [z[0] for z in ZETA_M13_ZEROS] + [z[0] for z in ZETA_M15_ZEROS])
    return _chain_theorem("zeta", "M17Zeta", "riemannZeta_zeros_im_le_190", prev_lows,
                          ZETA_M17_ZEROS, "190", 75, "zetaWin203", "riemannZeta_zeros_im_le_203",
                          prev_win="zetaWin190", only=True, rec_depth=2048)


def emit_m17_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M17_FILES if "Data" not in name and name != "M17"]
    src = M17_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m17_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M17_FILES = _m17_files()
M17_FILES.append(("M17", emit_m17_main))


# ---------------------------------------------------------------- M18 = Track 2 sexdecies (N(T) for χ₋₄ above 68)
#
# The χ₋₄ chain of M16 continued from `LFunction_chi4_zeros_im_le_68` (five more zeros, heights 68
# to 76; the first big rectangle starts at 68 inside the gap 67.64 < y < 68.37, inside the last M16
# rectangle [66.3, 68.1]; γ₃₆ ≈ 76.696 lies above 76.1). Consecutive big rectangles overlap by 0.1,
# each chain height lies strictly between two consecutive zeros. No zero lies within 10^-4 of a
# point of the grid 10^-3, so all windows are on the grid. Euler–Maclaurin with N = 39 (the
# φ-series check at the top corner 76.1 fails for N = 38), `exp` scaling 2^-9 (k = 8 fails the
# `exp` range check), `exp` Taylor degree m = 8 (m = 7 fails the thin covers around γ₃₁, …, γ₃₅)
# and φ order mphi = 5 (mphi = 4 fails the thin covers around γ₃₁, γ₃₂, γ₃₅); these are the
# smallest values the generator accepts. 544 leaves, about 56 min of kernel time summed. Height 78 (a
# sixth rectangle around γ₃₆ ≈ 76.696, below γ₃₇ ≈ 78.810) would need N = 40 (φ-series check at 78.1)
# and about 67 min of kernel time summed, above the budget of this stage.

CHI4_M18_ZEROS = [(68365, "68", "69.3", "69.2"), (70185, "69.2", "71.2", "71.1"),
                  (72155, "71.1", "73", "72.9"), (73767, "72.9", "74.5", "74.4"),
                  (75143, "74.4", "76.1", "76")]
M18_GAMMAS = dict(chi4=[68.36588450383442, 70.18587990880211, 72.15548497438188, 73.7676355214859,
                        75.1431216474331])
M18_FIRST = dict(chi4=31)
CHI4_M18_CFG = _chain_cfg(dict(N=39, K=8, m=8, k=9, mphi=5), CHI4_M18_ZEROS, M18_GAMMAS["chi4"], 31)


def _m18(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M18_CFG, "M18", "sexdecies", which[0].upper() + which[1:])


def _m18_files():
    out = [("M18Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M18_CFG, "M18", "sexdecies"), 0, None)))]
    for i in range(len(CHI4_M18_ZEROS)):
        j = M18_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M18Chi4{w[0].upper() + w[1:]}", _m18("chi4", w)))
    return out


M18_HEAD = """import RiemannLab.Cert.M16
{imports}

/-!
# Track 2 sexdecies: `N(76) = 35` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_76`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 76` are exactly
  thirty-five points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win76`), all simple; `LFunction_chi4_zeros_im_le_76_ncard`: `N(76) = 35`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `68` this is `LFunction_chi4_zeros_im_le_68`. Above it the chain of
`Cert/M16` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M18*.lean` (Euler–Maclaurin `N = 39`, `exp` scaling `2^-9`, `exp` degree `8`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m18_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS]
                 + [z[0] for z in CHI4_M16_ZEROS])
    return _chain_theorem("chi4", "M18Chi4", "LFunction_chi4_zeros_im_le_68", prev_lows,
                          CHI4_M18_ZEROS, "68", 31, "chi4Win76", "LFunction_chi4_zeros_im_le_76",
                          prev_win="chi4Win68", only=True)


def emit_m18_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M18_FILES if "Data" not in name and name != "M18"]
    src = M18_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m18_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M18_FILES = _m18_files()
M18_FILES.append(("M18", emit_m18_main))


# ---------------------------------------------------------------- M19 = Track 2 septendecies (N(T) for ζ above 203)
#
# The ζ chain of M17 continued from `riemannZeta_zeros_im_le_203` (six more zeros, heights 203 to
# 214; the first big rectangle starts at 203 inside the gap 202.49 < y < 204.19, inside the last
# M17 rectangle [202, 203.1]; γ₈₈ ≈ 214.547 lies above 214.1). Consecutive big rectangles overlap
# by 0.1, each chain height lies strictly between two consecutive zeros. No zero lies within 10^-4
# of a point of the grid 10^-3, so all windows are on the grid. Euler–Maclaurin with N = 62, `exp`
# scaling 2^-10 (k = 10) and `exp` Taylor degree m = 11: N = 61 fails the thin cover around γ₈₇
# (with m = 11, 12, and with m = 13, k = 11), m = 10 fails the thin cover around γ₈₇, k = 9
# fails the `exp` range check; these are the smallest values the generator accepts. Height 215 (a seventh
# rectangle [213.9, 215.1] around γ₈₈, below γ₈₉ ≈ 216.170) needs N = 63 and m = 12 (N = 62 fails
# the thin cover around γ₈₈); its 15 files were built: 821 leaves, about 61.5 min of kernel time
# summed, above the budget of this stage.

ZETA_M19_ZEROS = [(204189, "203", "204.9", "204.8"), (205394, "204.8", "206.7", "206.6"),
                  (207906, "206.6", "208.8", "208.7"), (209576, "208.7", "210.7", "210.6"),
                  (211690, "210.6", "212.6", "212.5"), (213347, "212.5", "214.1", "214")]
M19_GAMMAS = dict(zeta=[204.18967180310455, 205.3946972021633, 207.90625888780622, 209.57650971685626,
                        211.6908625953653, 213.34791935971268])
M19_FIRST = dict(zeta=82)
ZETA_M19_CFG = _chain_cfg(dict(N=62, K=8, m=11, k=10), ZETA_M19_ZEROS, M19_GAMMAS["zeta"], 82)


def _m19(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M19_CFG, "M19", "septendecies", which[0].upper() + which[1:])


def _m19_files():
    out = [("M19ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M19_CFG, "M19", "septendecies"), 0, None)))]
    for i in range(len(ZETA_M19_ZEROS)):
        j = M19_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M19Zeta{w[0].upper() + w[1:]}", _m19("zeta", w)))
    return out


M19_HEAD = """import RiemannLab.Cert.M17
{imports}

/-!
# Track 2 septendecies: `N(214) = 87` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_214`: the zeros of `ζ` with `0 < Im s ≤ 214` are exactly
  eighty-seven points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`zetaWin214`), all simple; `riemannZeta_zeros_im_le_214_ncard`: `N(214) = 87`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `203` this is `riemannZeta_zeros_im_le_203`. Above it the chain of
`Cert/M17` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M19*.lean` (Euler–Maclaurin `N = 62`, `exp` scaling `2^-10`, `exp` degree `11`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m19_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS] + [z[0] for z in ZETA_M12_ZEROS]
                 + [z[0] for z in ZETA_M13_ZEROS] + [z[0] for z in ZETA_M15_ZEROS]
                 + [z[0] for z in ZETA_M17_ZEROS])
    return _chain_theorem("zeta", "M19Zeta", "riemannZeta_zeros_im_le_203", prev_lows,
                          ZETA_M19_ZEROS, "203", 82, "zetaWin214", "riemannZeta_zeros_im_le_214",
                          prev_win="zetaWin203", only=True, rec_depth=2048)


def emit_m19_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M19_FILES if "Data" not in name and name != "M19"]
    src = M19_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m19_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M19_FILES = _m19_files()
M19_FILES.append(("M19", emit_m19_main))


# ---------------------------------------------------------------- M20 = Track 2 octodecies (N(T) for χ₋₄ above 76)
#
# The χ₋₄ chain of M18 continued from `LFunction_chi4_zeros_im_le_76` (five more zeros, heights 76
# to 84; the first big rectangle starts at 76 inside the gap 75.15 < y < 76.69, inside the last M18
# rectangle [74.4, 76.1]; γ₄₁ ≈ 84.732 lies above 84.1). Consecutive big rectangles overlap by 0.1,
# each chain height lies strictly between two consecutive zeros. γ₃₇ ≈ 78.809998, γ₃₈ ≈ 80.210131
# and γ₃₉ ≈ 81.213952 lie within 1.4·10^-4 of a point of the grid 10^-3 (the thin covers on the grid
# fail there), so their windows of width 10^-3 are shifted by 5·10^-4 to (78.8095, 78.8105),
# (80.2095, 80.2105), (81.2135, 81.2145). Euler–Maclaurin with N = 43 (the φ-series check at the
# top corner 84.1 fails for N = 42), `exp` scaling 2^-9 (k = 8 fails the `exp` range check), `exp`
# Taylor degree m = 8 (m = 7 fails the thin covers) and φ order mphi = 5 (mphi = 4 fails the thin
# covers); these are the smallest values the generator accepts. 593 leaves, about 72 min of kernel
# time summed. Height 85 (a sixth rectangle [84, 85.1] around γ₄₁ ≈ 84.732, below γ₄₂ ≈ 86.578)
# keeps N = 43, but its thin cover fails with m = 8, mphi = 5 (it passes with mphi = 6, 78 leaves,
# or m = 9); about 118 more leaves, estimated at about 85 min of kernel time summed, above the
# budget of this stage.

CHI4_M20_ZEROS = [(76696, "76", "78.1", "78"), (Fraction(157619, 2), "78", "79.6", "79.5"),
                  (Fraction(160419, 2), "79.5", "80.8", "80.7"), (Fraction(162427, 2), "80.7", "82.5", "82.4"),
                  (83666, "82.4", "84.1", "84")]
M20_GAMMAS = dict(chi4=[76.6963032034302, 78.80999831432091, 80.21013123836664, 81.21395162688315,
                        83.66665601447057])
M20_FIRST = dict(chi4=36)
CHI4_M20_CFG = _chain_cfg(dict(N=43, K=8, m=8, k=9, mphi=5), CHI4_M20_ZEROS, M20_GAMMAS["chi4"], 36)


def _m20(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M20_CFG, "M20", "octodecies", which[0].upper() + which[1:])


def _m20_files():
    out = [("M20Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M20_CFG, "M20", "octodecies"), 0, None)))]
    for i in range(len(CHI4_M20_ZEROS)):
        j = M20_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M20Chi4{w[0].upper() + w[1:]}", _m20("chi4", w)))
    return out


M20_HEAD = """import RiemannLab.Cert.M18
{imports}

/-!
# Track 2 octodecies: `N(84) = 40` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_84`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 84` are exactly
  forty points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win84`), all simple; `LFunction_chi4_zeros_im_le_84_ncard`: `N(84) = 40`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `76` this is `LFunction_chi4_zeros_im_le_76`. Above it the chain of
`Cert/M18` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M20*.lean` (Euler–Maclaurin `N = 43`, `exp` scaling `2^-9`, `exp` degree `8`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m20_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS]
                 + [z[0] for z in CHI4_M16_ZEROS] + [z[0] for z in CHI4_M18_ZEROS])
    return _chain_theorem("chi4", "M20Chi4", "LFunction_chi4_zeros_im_le_76", prev_lows,
                          CHI4_M20_ZEROS, "76", 36, "chi4Win84", "LFunction_chi4_zeros_im_le_84",
                          prev_win="chi4Win76", only=True)


def emit_m20_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M20_FILES if "Data" not in name and name != "M20"]
    src = M20_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m20_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M20_FILES = _m20_files()
M20_FILES.append(("M20", emit_m20_main))



# ---------------------------------------------------------------- M21 = Track 2 novodecies (N(T) for ζ above 214)
#
# The ζ chain of M19 continued from `riemannZeta_zeros_im_le_214` (seven more zeros, heights 214 to
# 225; the first big rectangle starts at 214 inside the gap 213.35 < y < 214.55, inside the last
# M19 rectangle [212.5, 214.1]; γ₉₅ ≈ 227.421 lies above 225.1). Consecutive big rectangles overlap
# by 0.1, each chain height lies strictly between two consecutive zeros. γ₈₈ ≈ 214.547045,
# γ₉₁ ≈ 220.714919 and γ₉₃ ≈ 224.007000 lie within 2.6·10^-4 of a point of the grid 10^-3 (the thin
# covers on the grid fail there), so their windows of width 10^-3 are shifted by 5·10^-4 to
# (214.5465, 214.5475), (220.7145, 220.7155), (224.0065, 224.0075). Euler–Maclaurin with N = 61,
# `exp` scaling 2^-10 (k = 10) and `exp` Taylor degree m = 11: N = 60 fails the thin covers around
# γ₉₁ and γ₉₂ (with m = 11, 12, and with m = 13, k = 11), m = 10 fails the thin covers around γ₉₁
# and γ₉₂, k = 9 fails the `exp` range check; these are the smallest values the generator accepts.
# 832 leaves, about 50.5 min of kernel time summed. (M19's N = 63 for height 215 came from the
# unshifted window of γ₈₈.) Height 228 (an eighth rectangle around γ₉₅ ≈ 227.421) is above the
# budget of this stage.

ZETA_M21_ZEROS = [(Fraction(429093, 2), "214", "215.6", "215.5"), (216169, "215.5", "217.6", "217.5"),
                  (219067, "217.5", "220", "219.9"), (Fraction(441429, 2), "219.9", "221.1", "221"),
                  (221430, "221", "222.1", "222"), (Fraction(448013, 2), "222", "224.6", "224.5"),
                  (224983, "224.5", "225.1", "225")]
M21_GAMMAS = dict(zeta=[214.54704478349142, 216.1695385082637, 219.06759634902138, 220.714918839314,
                        221.43070555469334, 224.00700025460434, 224.98332466958229])
M21_FIRST = dict(zeta=88)
ZETA_M21_CFG = _chain_cfg(dict(N=61, K=8, m=11, k=10), ZETA_M21_ZEROS, M21_GAMMAS["zeta"], 88)


def _m21(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M21_CFG, "M21", "novodecies", which[0].upper() + which[1:])


def _m21_files():
    out = [("M21ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M21_CFG, "M21", "novodecies"), 0, None)))]
    for i in range(len(ZETA_M21_ZEROS)):
        j = M21_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M21Zeta{w[0].upper() + w[1:]}", _m21("zeta", w)))
    return out


M21_HEAD = """import RiemannLab.Cert.M19
{imports}

/-!
# Track 2 novodecies: `N(225) = 94` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_225`: the zeros of `ζ` with `0 < Im s ≤ 225` are exactly
  ninety-four points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`zetaWin225`), all simple; `riemannZeta_zeros_im_le_225_ncard`: `N(225) = 94`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `214` this is `riemannZeta_zeros_im_le_214`. Above it the chain of
`Cert/M19` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M21*.lean` (Euler–Maclaurin `N = 61`, `exp` scaling `2^-10`, `exp` degree `11`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m21_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS] + [z[0] for z in ZETA_M12_ZEROS]
                 + [z[0] for z in ZETA_M13_ZEROS] + [z[0] for z in ZETA_M15_ZEROS]
                 + [z[0] for z in ZETA_M17_ZEROS] + [z[0] for z in ZETA_M19_ZEROS])
    return _chain_theorem("zeta", "M21Zeta", "riemannZeta_zeros_im_le_214", prev_lows,
                          ZETA_M21_ZEROS, "214", 88, "zetaWin225", "riemannZeta_zeros_im_le_225",
                          prev_win="zetaWin214", only=True, rec_depth=2048)


def emit_m21_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M21_FILES if "Data" not in name and name != "M21"]
    src = M21_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m21_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M21_FILES = _m21_files()
M21_FILES.append(("M21", emit_m21_main))


# ---------------------------------------------------------------- M22 = Track 2 vicies (N(T) for χ₋₄ above 84)
#
# The χ₋₄ chain of M20 continued from `LFunction_chi4_zeros_im_le_84` (four more zeros, heights 84
# to 91; the first big rectangle starts at 84 inside the gap 83.67 < y < 84.73, inside the last M20
# rectangle [82.4, 84.1]; γ₄₅ ≈ 91.350 lies above 91.1). Consecutive big rectangles overlap by 0.1,
# each chain height lies strictly between two consecutive zeros. No zero lies within 1.3·10^-4 of a
# point of the grid 10^-3, so every window is on the grid. Euler–Maclaurin with N = 46 (the φ-series
# check at the top corner 91.1 fails for N = 45), `exp` scaling 2^-9 (k = 8 fails the `exp` range
# check), `exp` Taylor degree m = 9 (m = 8 fails the thin covers with mphi = 5, 6, 8) and φ order
# mphi = 4 (mphi = 3 fails the thin covers); these are the smallest values the generator accepts.
# 505 leaves, about 70 min of kernel time summed. Height 92 (a fifth rectangle around
# γ₄₅ ≈ 91.350, below γ₄₆ ≈ 92.237) needs N = 47 and about 120 more leaves, above the budget of
# this stage (height 90 is not used: γ₄₄ ≈ 89.801 lies within 0.2 of it).

CHI4_M22_ZEROS = [(84731, "84", "85.6", "85.5"), (86577, "85.5", "87.1", "87"),
                  (87629, "87", "88.8", "88.7"), (89801, "88.7", "91.1", "91")]
M22_GAMMAS = dict(chi4=[84.73174036378163, 86.57766016839026, 87.6297181195879, 89.80113161669581])
M22_FIRST = dict(chi4=41)
CHI4_M22_CFG = _chain_cfg(dict(N=46, K=8, m=9, k=9, mphi=4), CHI4_M22_ZEROS, M22_GAMMAS["chi4"], 41)


def _m22(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M22_CFG, "M22", "vicies", which[0].upper() + which[1:])


def _m22_files():
    out = [("M22Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M22_CFG, "M22", "vicies"), 0, None)))]
    for i in range(len(CHI4_M22_ZEROS)):
        j = M22_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M22Chi4{w[0].upper() + w[1:]}", _m22("chi4", w)))
    return out


M22_HEAD = """import RiemannLab.Cert.M20
{imports}

/-!
# Track 2 vicies: `N(91) = 44` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_91`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 91` are exactly
  forty-four points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win91`), all simple; `LFunction_chi4_zeros_im_le_91_ncard`: `N(91) = 44`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `84` this is `LFunction_chi4_zeros_im_le_84`. Above it the chain of
`Cert/M20` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M22*.lean` (Euler–Maclaurin `N = 46`, `exp` scaling `2^-9`, `exp` degree `9`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m22_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS]
                 + [z[0] for z in CHI4_M16_ZEROS] + [z[0] for z in CHI4_M18_ZEROS]
                 + [z[0] for z in CHI4_M20_ZEROS])
    return _chain_theorem("chi4", "M22Chi4", "LFunction_chi4_zeros_im_le_84", prev_lows,
                          CHI4_M22_ZEROS, "84", 41, "chi4Win91", "LFunction_chi4_zeros_im_le_91",
                          prev_win="chi4Win84", only=True)


def emit_m22_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M22_FILES if "Data" not in name and name != "M22"]
    src = M22_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m22_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M22_FILES = _m22_files()
M22_FILES.append(("M22", emit_m22_main))


# ---------------------------------------------------------------- M23 = Track 2 unvicies (N(T) for ζ above 225)
#
# The ζ chain of M21 continued from `riemannZeta_zeros_im_le_225` (five more zeros, heights 225 to
# 235; the first big rectangle starts at 225 inside the gap 224.98 < y < 227.42, inside the last
# M21 rectangle [224.5, 225.1]; γ₁₀₀ ≈ 236.524 lies above 235.1). Consecutive big rectangles overlap
# by 0.1, each chain height lies strictly between two consecutive zeros. γ₉₇ ≈ 231.250189 and
# γ₉₈ ≈ 231.987235 lie within 2.4·10^-4 of a point of the grid 10^-3, so their windows of width
# 10^-3 are shifted by 5·10^-4 to (231.2495, 231.2505), (231.9865, 231.9875) (on the grid, N = 61
# fails their thin covers as well). Euler–Maclaurin with N = 64, `exp` scaling 2^-10 (k = 10) and
# `exp` Taylor degree m = 11: N = 63 fails the thin covers around γ₉₈ (with m = 11, 12) and γ₉₇
# (with m = 11), N ≤ 62 fails both (with m = 11, 12; N = 61 also with m = 13, k = 11 and m = 14,
# k = 12), m = 10 fails the thin covers around γ₉₇ and γ₉₈, k = 9 fails the `exp` range check;
# these are the smallest values the generator accepts. 651 leaves, about 61 min of kernel time
# summed. Height 237 (a sixth rectangle [235, 237.2] around γ₁₀₀ ≈ 236.524, window shifted to
# (236.5235, 236.5245)) passes the generator with the same parameters (114 more leaves) but takes
# about 8.5 more minutes of kernel time, above the budget of this stage.

ZETA_M23_ZEROS = [(227421, "225", "228.5", "228.4"), (229337, "228.4", "230.4", "230.3"),
                  (Fraction(462499, 2), "230.3", "231.7", "231.6"),
                  (Fraction(463973, 2), "231.6", "232.9", "232.8"),
                  (233693, "232.8", "235.1", "235")]
M23_GAMMAS = dict(zeta=[227.4214442796793, 229.33741330552536, 231.25018870049917, 231.98723525318024,
                        233.6934041789083])
M23_FIRST = dict(zeta=95)
ZETA_M23_CFG = _chain_cfg(dict(N=64, K=8, m=11, k=10), ZETA_M23_ZEROS, M23_GAMMAS["zeta"], 95)


def _m23(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M23_CFG, "M23", "unvicies", which[0].upper() + which[1:])


def _m23_files():
    out = [("M23ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M23_CFG, "M23", "unvicies"), 0, None)))]
    for i in range(len(ZETA_M23_ZEROS)):
        j = M23_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M23Zeta{w[0].upper() + w[1:]}", _m23("zeta", w)))
    return out


M23_HEAD = """import RiemannLab.Cert.M21
{imports}

/-!
# Track 2 unvicies: `N(235) = 99` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_235`: the zeros of `ζ` with `0 < Im s ≤ 235` are exactly
  ninety-nine points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`zetaWin235`), all simple; `riemannZeta_zeros_im_le_235_ncard`: `N(235) = 99`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `225` this is `riemannZeta_zeros_im_le_225`. Above it the chain of
`Cert/M21` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M23*.lean` (Euler–Maclaurin `N = 64`, `exp` scaling `2^-10`, `exp` degree `11`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m23_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS] + [z[0] for z in ZETA_M12_ZEROS]
                 + [z[0] for z in ZETA_M13_ZEROS] + [z[0] for z in ZETA_M15_ZEROS]
                 + [z[0] for z in ZETA_M17_ZEROS] + [z[0] for z in ZETA_M19_ZEROS]
                 + [z[0] for z in ZETA_M21_ZEROS])
    return _chain_theorem("zeta", "M23Zeta", "riemannZeta_zeros_im_le_225", prev_lows,
                          ZETA_M23_ZEROS, "225", 95, "zetaWin235", "riemannZeta_zeros_im_le_235",
                          prev_win="zetaWin225", only=True, rec_depth=2048)


def emit_m23_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M23_FILES if "Data" not in name and name != "M23"]
    src = M23_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m23_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M23_FILES = _m23_files()
M23_FILES.append(("M23", emit_m23_main))


# ---------------------------------------------------------------- M24 = Track 2 duovicies (N(T) for χ₋₄ above 91)
#
# The χ₋₄ chain of M22 continued from `LFunction_chi4_zeros_im_le_91` (three more zeros, heights 91
# to 95; the first big rectangle starts at 91 inside the gap 89.80 < y < 91.35, inside the last M22
# rectangle [88.7, 91.1]; γ₄₈ ≈ 96.136 lies above 95.1). Consecutive big rectangles overlap by 0.1,
# each chain height lies strictly between two consecutive zeros. No zero lies within 2.9·10^-4 of a
# point of the grid 10^-3, so every window is on the grid. Euler–Maclaurin with N = 48 (the φ-series
# check at the top corner 95.1 fails for N = 47), `exp` scaling 2^-9 (k = 8 fails the `exp` range
# check), `exp` Taylor degree m = 9 (m = 8 fails the thin covers with mphi = 5, 6, 8) and φ order
# mphi = 5 (mphi = 4 fails the thin covers around γ₄₅ and γ₄₆ with N = 48, 49, 50; it passes with
# m = 10, 160 thin leaves instead of 140); these are the smallest values the generator accepts.
# 343 leaves, about 47 min of kernel time summed. Height 98 (two more rectangles around
# γ₄₈ ≈ 96.136, window shifted to (96.1355, 96.1365), and γ₄₉ ≈ 96.962, below γ₅₀ ≈ 98.755; no
# integer lies between γ₄₈ and γ₄₉, and 96 is within 0.2 of γ₄₈) passes the generator with N = 50
# (597 leaves), estimated at about 85 min of kernel time, above the budget of this stage.

CHI4_M24_ZEROS = [(91349, "91", "91.8", "91.7"), (92237, "91.7", "93.2", "93.1"),
                  (94166, "93.1", "95.1", "95")]
M24_GAMMAS = dict(chi4=[91.34970381469758, 92.23749991045426, 94.16661958596002])
M24_FIRST = dict(chi4=45)
CHI4_M24_CFG = _chain_cfg(dict(N=48, K=8, m=9, k=9, mphi=5), CHI4_M24_ZEROS, M24_GAMMAS["chi4"], 45)


def _m24(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M24_CFG, "M24", "duovicies", which[0].upper() + which[1:])


def _m24_files():
    out = [("M24Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M24_CFG, "M24", "duovicies"), 0, None)))]
    for i in range(len(CHI4_M24_ZEROS)):
        j = M24_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M24Chi4{w[0].upper() + w[1:]}", _m24("chi4", w)))
    return out


M24_HEAD = """import RiemannLab.Cert.M22
{imports}

/-!
# Track 2 duovicies: `N(95) = 47` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_95`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 95` are exactly
  forty-seven points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win95`), all simple; `LFunction_chi4_zeros_im_le_95_ncard`: `N(95) = 47`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `91` this is `LFunction_chi4_zeros_im_le_91`. Above it the chain of
`Cert/M22` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M24*.lean` (Euler–Maclaurin `N = 48`, `exp` scaling `2^-9`, `exp` degree `9`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m24_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS]
                 + [z[0] for z in CHI4_M16_ZEROS] + [z[0] for z in CHI4_M18_ZEROS]
                 + [z[0] for z in CHI4_M20_ZEROS] + [z[0] for z in CHI4_M22_ZEROS])
    return _chain_theorem("chi4", "M24Chi4", "LFunction_chi4_zeros_im_le_91", prev_lows,
                          CHI4_M24_ZEROS, "91", 45, "chi4Win95", "LFunction_chi4_zeros_im_le_95",
                          prev_win="chi4Win91", only=True)


def emit_m24_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M24_FILES if "Data" not in name and name != "M24"]
    src = M24_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m24_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M24_FILES = _m24_files()
M24_FILES.append(("M24", emit_m24_main))


# ---------------------------------------------------------------- M25 = Track 2 tervicies (N(T) for ζ above 235)
#
# The ζ chain of M23 continued from `riemannZeta_zeros_im_le_235` (eight more zeros, heights 235 to
# 249; the first big rectangle starts at 235 inside the gap 233.69 < y < 236.52, inside the last
# M23 rectangle [232.8, 235.1]; γ₁₀₈ ≈ 249.574 lies above 249.1). Consecutive big rectangles overlap
# by 0.1, each chain height lies strictly between two consecutive zeros. γ₁₀₀ ≈ 236.524230,
# γ₁₀₁ ≈ 237.769820, γ₁₀₃ ≈ 241.049158, γ₁₀₅ ≈ 244.070898, γ₁₀₆ ≈ 247.136990 and
# γ₁₀₇ ≈ 248.101990 lie within 2.3·10^-4 of a point of the grid 10^-3, so their windows of width
# 10^-3 are shifted by 5·10^-4 (to 236.5235, 237.7695, 241.0485, 244.0705, 247.1365, 248.1015).
# Euler–Maclaurin with N = 66, `exp` scaling 2^-11 (k = 11) and `exp` Taylor degree m = 10: k = 10
# fails the cover of the big rectangle around γ₁₀₅ (near x = 1, y = 244.3 to 245.3, with N = 63,
# 64), N = 65 fails the thin cover around γ₁₀₇ (with m = 10, 11, 12), m = 9 fails the thin cover
# around γ₁₀₇; these are the smallest values the generator accepts. Height 243 alone (five
# rectangles) passes with N = 63, k = 10, m = 11 (624 leaves). 977 leaves, about 64 min of
# kernel time summed. Height 250 (a ninth rectangle [249, 250.1] around γ₁₀₈) and 252 (a tenth
# [250, 252.1] around γ₁₀₉ ≈ 251.015) pass the generator with the same parameters (121 and 260
# more leaves) but exceed the budget of this stage.

ZETA_M25_ZEROS = [(Fraction(473047, 2), "235", "237.2", "237.1"),
                  (Fraction(475539, 2), "237.1", "238.5", "238.4"),
                  (239555, "238.4", "240.4", "240.3"),
                  (Fraction(482097, 2), "240.3", "241.9", "241.8"),
                  (242823, "241.8", "243.1", "243"),
                  (Fraction(488141, 2), "243", "245.6", "245.5"),
                  (Fraction(494273, 2), "245.5", "247.7", "247.6"),
                  (Fraction(496203, 2), "247.6", "249.1", "249")]
M25_GAMMAS = dict(zeta=[236.5242296658162, 237.7698204809252, 239.55547757332764, 241.04915779621658,
                        242.8232719342226, 244.07089849707816, 247.1369900748975, 248.10199006014847])
M25_FIRST = dict(zeta=100)
ZETA_M25_CFG = _chain_cfg(dict(N=66, K=8, m=10, k=11), ZETA_M25_ZEROS, M25_GAMMAS["zeta"], 100)


def _m25(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M25_CFG, "M25", "tervicies", which[0].upper() + which[1:])


def _m25_files():
    out = [("M25ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M25_CFG, "M25", "tervicies"), 0, None)))]
    for i in range(len(ZETA_M25_ZEROS)):
        j = M25_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M25Zeta{w[0].upper() + w[1:]}", _m25("zeta", w)))
    return out


M25_HEAD = """import RiemannLab.Cert.M23
{imports}

/-!
# Track 2 tervicies: `N(249) = 107` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_249`: the zeros of `ζ` with `0 < Im s ≤ 249` are exactly
  one hundred and seven points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window
  `(w, w + 10^-3)` (`zetaWin249`), all simple; `riemannZeta_zeros_im_le_249_ncard`: `N(249) = 107`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `235` this is `riemannZeta_zeros_im_le_235`. Above it the chain of
`Cert/M23` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M25*.lean` (Euler–Maclaurin `N = 66`, `exp` scaling `2^-11`, `exp` degree `10`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m25_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS] + [z[0] for z in ZETA_M12_ZEROS]
                 + [z[0] for z in ZETA_M13_ZEROS] + [z[0] for z in ZETA_M15_ZEROS]
                 + [z[0] for z in ZETA_M17_ZEROS] + [z[0] for z in ZETA_M19_ZEROS]
                 + [z[0] for z in ZETA_M21_ZEROS] + [z[0] for z in ZETA_M23_ZEROS])
    return _chain_theorem("zeta", "M25Zeta", "riemannZeta_zeros_im_le_235", prev_lows,
                          ZETA_M25_ZEROS, "235", 100, "zetaWin249", "riemannZeta_zeros_im_le_249",
                          prev_win="zetaWin235", only=True, rec_depth=2048)


def emit_m25_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M25_FILES if "Data" not in name and name != "M25"]
    src = M25_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m25_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M25_FILES = _m25_files()
M25_FILES.append(("M25", emit_m25_main))


# ---------------------------------------------------------------- M26 = Track 2 quattuorvicies (N(T) for χ₋₄ above 95)
#
# The χ₋₄ chain of M24 continued from `LFunction_chi4_zeros_im_le_95` (four more zeros, heights 95
# to 101; the first big rectangle starts at 95 inside the gap 94.17 < y < 96.14, inside the last M24
# rectangle [93.1, 95.1]; γ₅₂ ≈ 102.141 lies above 101.1). Consecutive big rectangles overlap by
# 0.1, each chain height lies strictly between two consecutive zeros; 101 is at least 0.2 from
# γ₅₁ ≈ 100.135 and γ₅₂ (100 is within 0.2 of γ₅₁, 102 within 0.2 of γ₅₂). γ₄₈ ≈ 96.136011 lies
# within 1.2·10^-5 of a point of the grid 10^-3, so its window is shifted by 5·10^-4 (to 96.1355);
# the other windows are on the grid. Euler–Maclaurin with N = 51 (the φ-series check at the top
# corner 101.1 fails for N = 50), `exp` scaling 2^-9 (k = 8 fails the `exp` range check), `exp`
# Taylor degree m = 9 (m = 8 fails the thin covers) and φ order mphi = 5 (mphi = 4 fails the thin
# covers around γ₄₈, γ₄₉ and γ₅₁); these are the smallest values the generator accepts. 484 leaves,
# about 92 min of kernel time summed. Height 103 (two more rectangles around γ₅₂ and
# γ₅₃ ≈ 103.288, the latter within 7.6·10^-5 of the grid; 102 is within 0.2 of γ₅₂) passes the
# generator with N = 52 (748 leaves), estimated at about 110 min of kernel time, above the budget
# of this stage.

CHI4_M26_ZEROS = [(Fraction(192271, 2), "95", "96.6", "96.5"), (96961, "96.5", "97.9", "97.8"),
                  (98755, "97.8", "99.5", "99.4"), (100134, "99.4", "101.1", "101")]
M26_GAMMAS = dict(chi4=[96.13601116178056, 96.96174157941748, 98.75530041575453, 100.13488670306769])
M26_FIRST = dict(chi4=48)
CHI4_M26_CFG = _chain_cfg(dict(N=51, K=8, m=9, k=9, mphi=5), CHI4_M26_ZEROS, M26_GAMMAS["chi4"], 48)


def _m26(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M26_CFG, "M26", "quattuorvicies", which[0].upper() + which[1:])


def _m26_files():
    out = [("M26Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M26_CFG, "M26", "quattuorvicies"), 0, None)))]
    for i in range(len(CHI4_M26_ZEROS)):
        j = M26_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M26Chi4{w[0].upper() + w[1:]}", _m26("chi4", w)))
    return out


M26_HEAD = """import RiemannLab.Cert.M24
{imports}

/-!
# Track 2 quattuorvicies: `N(101) = 51` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_101`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 101` are exactly
  fifty-one points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win101`), all simple; `LFunction_chi4_zeros_im_le_101_ncard`: `N(101) = 51`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `95` this is `LFunction_chi4_zeros_im_le_95`. Above it the chain of
`Cert/M24` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M26*.lean` (Euler–Maclaurin `N = 51`, `exp` scaling `2^-9`, `exp` degree `9`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m26_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS]
                 + [z[0] for z in CHI4_M16_ZEROS] + [z[0] for z in CHI4_M18_ZEROS]
                 + [z[0] for z in CHI4_M20_ZEROS] + [z[0] for z in CHI4_M22_ZEROS]
                 + [z[0] for z in CHI4_M24_ZEROS])
    return _chain_theorem("chi4", "M26Chi4", "LFunction_chi4_zeros_im_le_95", prev_lows,
                          CHI4_M26_ZEROS, "95", 48, "chi4Win101", "LFunction_chi4_zeros_im_le_101",
                          prev_win="chi4Win95", only=True)


def emit_m26_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M26_FILES if "Data" not in name and name != "M26"]
    src = M26_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m26_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M26_FILES = _m26_files()
M26_FILES.append(("M26", emit_m26_main))



# ---------------------------------------------------------------- M27 = Track 2 quinvicies (N(T) for ζ above 249)
#
# The ζ chain of M25 continued from `riemannZeta_zeros_im_le_249` (ten more zeros, heights 249 to
# 266; the first big rectangle starts at 249 inside the gap 248.10 < y < 249.57, inside the last
# M25 rectangle [247.6, 249.1]; γ₁₁₈ ≈ 266.615 lies above 266.1). Consecutive big rectangles overlap
# by 0.1, each chain height lies strictly between two consecutive zeros; 266 is at least 0.2 from
# γ₁₁₇ ≈ 265.558 and γ₁₁₈. γ₁₀₉ ≈ 251.014948, γ₁₁₀ ≈ 253.069987, γ₁₁₅ ≈ 260.805085,
# γ₁₁₆ ≈ 263.573894 and γ₁₁₇ ≈ 265.557852 lie within 2.5·10^-4 of a point of the grid 10^-3, so
# their windows of width 10^-3 are shifted by 5·10^-4 (to 251.0145, 253.0695, 260.8045, 263.5735,
# 265.5575). Euler–Maclaurin with N = 71, `exp` scaling 2^-11 (k = 11) and `exp` Taylor degree
# m = 10: k = 10 fails the `exp` range check, N = 70 fails the thin cover around γ₁₁₇ (with m = 10,
# 11, 12), m = 9 fails the thin cover around γ₁₁₄; these are the smallest values the generator
# accepts. The leaf checks are grouped in chunks of at most M27_CHUNK_CAP = 8 leaves (one
# `decide +kernel` each): the kernel's peak memory grows with the leaves of one chunk (a 20-leaf
# chunk takes about 3.4 GB above the imports, an 8-leaf one about 1.4 GB, and per leaf the small
# chunks are about twice as fast), so every certificate builds within about 8.3 GB. The chain theorem
# is `_chain_theorem_split`: in one declaration its parts that grow with the number of zeros took
# `Cert/M27` to 13.0 GB, as lemmas of their own 8.3 GB. 1190 leaves in 20 certificates, about 63 min
# of kernel time summed. Heights 267 (an eleventh rectangle [266.1, 267.1] around γ₁₁₈, 149 more leaves) and
# 271 (thirteen rectangles, 1597 leaves) pass the generator with the same parameters but exceed the
# budget of this stage.

ZETA_M27_ZEROS = [(249573, "249", "250.4", "250.3"),
                  (Fraction(502029, 2), "250.3", "252.1", "252"),
                  (Fraction(506139, 2), "252", "254.3", "254.2"),
                  (255306, "254.2", "255.9", "255.8"),
                  (256380, "255.8", "257.6", "257.5"),
                  (258610, "257.5", "259.3", "259.2"),
                  (259874, "259.2", "260.4", "260.3"),
                  (Fraction(521609, 2), "260.3", "262.3", "262.2"),
                  (Fraction(527147, 2), "262.2", "264.7", "264.6"),
                  (Fraction(531115, 2), "264.6", "266.1", "266")]
M27_GAMMAS = dict(zeta=[249.5736896447072, 251.014947795016, 253.06998674799948, 255.30625645491403,
                        256.38071369443446, 258.6104394915314, 259.874406989678, 260.8050845045969,
                        263.57389390487013, 265.5578518388763])
M27_FIRST = dict(zeta=108)
M27_CHUNK_CAP = 8
ZETA_M27_CFG = _chain_cfg(dict(N=71, K=8, m=10, k=11), ZETA_M27_ZEROS, M27_GAMMAS["zeta"], 108)


def _m27(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M27_CFG, "M27", "quinvicies", which[0].upper() + which[1:],
                                chunk_cap=M27_CHUNK_CAP)


def _m27_files():
    out = [("M27ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M27_CFG, "M27", "quinvicies"), 0, None)))]
    for i in range(len(ZETA_M27_ZEROS)):
        j = M27_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M27Zeta{w[0].upper() + w[1:]}", _m27("zeta", w)))
    return out


M27_HEAD = """import RiemannLab.Cert.M25
{imports}

/-!
# Track 2 quinvicies: `N(266) = 117` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_266`: the zeros of `ζ` with `0 < Im s ≤ 266` are exactly
  one hundred and seventeen points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window
  `(w, w + 10^-3)` (`zetaWin266`), all simple; `riemannZeta_zeros_im_le_266_ncard`: `N(266) = 117`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `249` this is `riemannZeta_zeros_im_le_249`. Above it the chain of
`Cert/M25` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M27*.lean` (Euler–Maclaurin `N = 71`, `exp` scaling `2^-11`, `exp` degree `10`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m27_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS] + [z[0] for z in ZETA_M12_ZEROS]
                 + [z[0] for z in ZETA_M13_ZEROS] + [z[0] for z in ZETA_M15_ZEROS]
                 + [z[0] for z in ZETA_M17_ZEROS] + [z[0] for z in ZETA_M19_ZEROS]
                 + [z[0] for z in ZETA_M21_ZEROS] + [z[0] for z in ZETA_M23_ZEROS]
                 + [z[0] for z in ZETA_M25_ZEROS])
    return _chain_theorem_split("zeta", "M27Zeta", "riemannZeta_zeros_im_le_249", prev_lows,
                                ZETA_M27_ZEROS, "249", 108, "zetaWin266", "riemannZeta_zeros_im_le_266",
                                "zetaWin249", "zetaChain266", rec_depth=2048)


def emit_m27_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M27_FILES if "Data" not in name and name != "M27"]
    src = M27_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m27_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M27_FILES = _m27_files()
M27_FILES.append(("M27", emit_m27_main))


# ---------------------------------------------------------------- M28 = Track 2 sexvicies (N(T) for χ₋₄ above 101)
#
# The χ₋₄ chain of M26 continued from `LFunction_chi4_zeros_im_le_101` (seven more zeros, heights
# 101 to 112; the first big rectangle starts at 101 inside the gap 100.13 < y < 102.14, inside the
# last M26 rectangle [99.4, 101.1]; γ₅₉ ≈ 112.368 lies above 112.1). Consecutive big rectangles
# overlap by 0.1, each chain height lies strictly between two consecutive zeros; 112 is at least 0.2
# from γ₅₈ ≈ 110.500 and γ₅₉. γ₅₃ ≈ 103.288075, γ₅₆ ≈ 107.690207 and γ₅₇ ≈ 109.259943 lie within
# 2.5·10^-4 of a point of the grid 10^-3, so their windows are shifted by 5·10^-4 (to 103.2875,
# 107.6895, 109.2595); the other windows are on the grid. Euler–Maclaurin with N = 57 (the φ-series
# check at the top corner 112.1 fails for N = 56), `exp` scaling 2^-9 (k = 8 fails the `exp` range
# check), `exp` Taylor degree m = 10 (m = 9 fails the thin covers around γ₅₃, γ₅₅, …, γ₅₈) and
# φ order mphi = 4 (mphi = 3 fails the thin covers); these are the smallest values the generator
# accepts. As in M27 the chain theorem is `_chain_theorem_split`; the leaf checks are grouped in
# chunks of at most M28_CHUNK_CAP = 6 leaves (about 15% faster per leaf than 8-leaf chunks here; a
# single piece of 8 leaves stays one chunk). 887 leaves in 14 certificates, about 80 min of kernel
# time summed (79.1 min certificates, 0.5 min data, 0.4 min `Cert/M28`), built one file at a time;
# peak resident size at most 9.11 GB per module (about 7.0 GB of it the imports). Height 113 (an
# eighth rectangle around γ₅₉, about 130 more leaves) is estimated above the budget of this stage.

CHI4_M28_ZEROS = [(102141, "101", "102.8", "102.7"), (Fraction(206575, 2), "102.7", "103.9", "103.8"),
                  (104333, "103.8", "105.6", "105.5"), (106694, "105.5", "107.3", "107.2"),
                  (Fraction(215379, 2), "107.2", "108.6", "108.5"),
                  (Fraction(218519, 2), "108.5", "110", "109.9"),
                  (110499, "109.9", "112.1", "112")]
M28_GAMMAS = dict(chi4=[102.14138082688962, 103.28807538167901, 104.33326984426745, 106.69445890889584,
                        107.6902069751467, 109.25994297392819,
                        110.49960817642909])
M28_FIRST = dict(chi4=52)
M28_CHUNK_CAP = 6
CHI4_M28_CFG = _chain_cfg(dict(N=57, K=8, m=10, k=9, mphi=4), CHI4_M28_ZEROS, M28_GAMMAS["chi4"], 52)


def _m28(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M28_CFG, "M28", "sexvicies", which[0].upper() + which[1:],
                                chunk_cap=M28_CHUNK_CAP)


def _m28_files():
    out = [("M28Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M28_CFG, "M28", "sexvicies"), 0, None)))]
    for i in range(len(CHI4_M28_ZEROS)):
        j = M28_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M28Chi4{w[0].upper() + w[1:]}", _m28("chi4", w)))
    return out


M28_HEAD = """import RiemannLab.Cert.M26
{imports}

/-!
# Track 2 sexvicies: `N(112) = 58` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_112`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 112` are exactly
  fifty-eight points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win112`), all simple; `LFunction_chi4_zeros_im_le_112_ncard`: `N(112) = 58`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `101` this is `LFunction_chi4_zeros_im_le_101`. Above it the chain of
`Cert/M26` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M28*.lean` (Euler–Maclaurin `N = 57`, `exp` scaling `2^-9`, `exp` degree `10`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m28_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS]
                 + [z[0] for z in CHI4_M16_ZEROS] + [z[0] for z in CHI4_M18_ZEROS]
                 + [z[0] for z in CHI4_M20_ZEROS] + [z[0] for z in CHI4_M22_ZEROS]
                 + [z[0] for z in CHI4_M24_ZEROS] + [z[0] for z in CHI4_M26_ZEROS])
    return _chain_theorem_split("chi4", "M28Chi4", "LFunction_chi4_zeros_im_le_101", prev_lows,
                                CHI4_M28_ZEROS, "101", 52, "chi4Win112", "LFunction_chi4_zeros_im_le_112",
                                "chi4Win101", "chi4Chain112", rec_depth=2048)


def emit_m28_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M28_FILES if "Data" not in name and name != "M28"]
    src = M28_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m28_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M28_FILES = _m28_files()
M28_FILES.append(("M28", emit_m28_main))


# ---------------------------------------------------------------- M29 = Track 2 septemvicies (N(T) for ζ above 266)
#
# The ζ chain of M27 continued from `riemannZeta_zeros_im_le_266` (sixteen more zeros, heights 266
# to 293; the first big rectangle starts at 266 inside the gap 265.56 < y < 266.61, inside the last
# M27 rectangle [264.6, 266.1]; γ₁₃₄ ≈ 293.558 lies above 293.1). Consecutive big rectangles overlap
# by 0.1, each chain height lies strictly between two consecutive zeros; 293 is at least 0.2 from
# γ₁₃₃ ≈ 291.846 and γ₁₃₄. γ₁₁₈, γ₁₁₉, γ₁₂₁, γ₁₂₄, γ₁₂₇, γ₁₂₈, γ₁₂₉, γ₁₃₁ and γ₁₃₂ lie within
# 2.5·10^-4 of a point of the grid 10^-3, so their windows are shifted by 5·10^-4 (to 266.6145,
# 267.9215, 271.4935, 276.4515, 282.4645, 283.2105, 284.8355, 287.9115, 289.5795); the other
# windows are on the grid. Euler–Maclaurin with N = 76, `exp` scaling 2^-11 (k = 11) and `exp`
# Taylor degree m = 10: k = 10 fails the `exp` range check, N = 75 fails the thin cover around
# γ₁₂₈ (N = 71 already fails around γ₁₂₃, N = 74 around γ₁₂₇), m = 9 fails the thin covers around
# γ₁₂₄ and γ₁₂₈; these are the smallest values the generator accepts. As in M27 the chain theorem
# is `_chain_theorem_split`; the leaf checks are grouped in chunks of at most M29_CHUNK_CAP = 6
# leaves. 1951 leaves in 32 certificates, about 74 min of kernel time summed (72.3 min
# certificates, 0.4 min data, 1.8 min `Cert/M29`), built one file at a time, about 78 min wall
# time; peak resident size at most 8.75 GB per module (`Cert/M29`; at most 8.36 GB for a
# certificate, about 6.9 GB of it the imports). Height 294 (a seventeenth rectangle around
# γ₁₃₄) fails the thin cover with N = 76 and needs N = 77, so every certificate would change, at
# an estimated 78 min or more of kernel time, above the budget of this stage.

ZETA_M29_ZEROS = [(Fraction(533229, 2), "266", "267.3", "267.2"),
                  (Fraction(535843, 2), "267.2", "269", "268.9"),
                  (269970, "268.9", "270.8", "270.7"),
                  (Fraction(542987, 2), "270.7", "272.5", "272.4"),
                  (273459, "272.4", "274.6", "274.5"),
                  (275587, "274.5", "276.1", "276"),
                  (Fraction(552903, 2), "276", "277.4", "277.3"),
                  (278250, "277.3", "278.8", "278.7"),
                  (279229, "278.7", "280.9", "280.8"),
                  (Fraction(564929, 2), "280.8", "282.9", "282.8"),
                  (Fraction(566421, 2), "282.8", "284.1", "284"),
                  (Fraction(569671, 2), "284", "285.8", "285.7"),
                  (286667, "285.7", "287.3", "287.2"),
                  (Fraction(575823, 2), "287.2", "288.8", "288.7"),
                  (Fraction(579159, 2), "288.7", "290.8", "290.7"),
                  (291846, "290.7", "293.1", "293")]
M29_GAMMAS = dict(zeta=[266.61497378150107, 267.92191508282406, 269.9704490239976, 271.494055641645,
                        273.4596091884033, 275.58749264934384, 276.45204950313294, 278.25074352984195,
                        279.2292509277452, 282.4651147650521, 283.21118573323387, 284.8359639809047,
                        286.6674453630029, 287.9119205014222, 289.57985492921883, 291.8462913290674])
M29_FIRST = dict(zeta=118)
M29_CHUNK_CAP = 6
ZETA_M29_CFG = _chain_cfg(dict(N=76, K=8, m=10, k=11), ZETA_M29_ZEROS, M29_GAMMAS["zeta"], 118)


def _m29(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M29_CFG, "M29", "septemvicies", which[0].upper() + which[1:],
                                chunk_cap=M29_CHUNK_CAP)


def _m29_files():
    out = [("M29ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M29_CFG, "M29", "septemvicies"), 0, None)))]
    for i in range(len(ZETA_M29_ZEROS)):
        j = M29_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M29Zeta{w[0].upper() + w[1:]}", _m29("zeta", w)))
    return out


M29_HEAD = """import RiemannLab.Cert.M27
{imports}

/-!
# Track 2 septemvicies: `N(293) = 133` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_293`: the zeros of `ζ` with `0 < Im s ≤ 293` are exactly
  one hundred and thirty-three points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window
  `(w, w + 10^-3)` (`zetaWin293`), all simple; `riemannZeta_zeros_im_le_293_ncard`: `N(293) = 133`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `266` this is `riemannZeta_zeros_im_le_266`. Above it the chain of
`Cert/M27` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M29*.lean` (Euler–Maclaurin `N = 76`, `exp` scaling `2^-11`, `exp` degree `10`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m29_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS] + [z[0] for z in ZETA_M12_ZEROS]
                 + [z[0] for z in ZETA_M13_ZEROS] + [z[0] for z in ZETA_M15_ZEROS]
                 + [z[0] for z in ZETA_M17_ZEROS] + [z[0] for z in ZETA_M19_ZEROS]
                 + [z[0] for z in ZETA_M21_ZEROS] + [z[0] for z in ZETA_M23_ZEROS]
                 + [z[0] for z in ZETA_M25_ZEROS] + [z[0] for z in ZETA_M27_ZEROS])
    return _chain_theorem_split("zeta", "M29Zeta", "riemannZeta_zeros_im_le_266", prev_lows,
                                ZETA_M29_ZEROS, "266", 118, "zetaWin293", "riemannZeta_zeros_im_le_293",
                                "zetaWin266", "zetaChain293", rec_depth=2048)


def emit_m29_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M29_FILES if "Data" not in name and name != "M29"]
    src = M29_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m29_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M29_FILES = _m29_files()
M29_FILES.append(("M29", emit_m29_main))


# ---------------------------------------------------------------- M30 = Track 2 octovicies (N(T) for χ₋₄ above 112)
#
# The χ₋₄ chain of M28 continued from `LFunction_chi4_zeros_im_le_112` (seven more zeros, heights
# 112 to 122; the first big rectangle starts at 112 inside the gap 110.50 < y < 112.37, inside the
# last M28 rectangle [109.9, 112.1]; γ₆₆ ≈ 122.447 lies above 122.1). Consecutive big rectangles
# overlap by 0.1, each chain height lies strictly between two consecutive zeros; 122 is at least 0.2
# from γ₆₅ ≈ 120.731 and γ₆₆. γ₅₉ ≈ 112.367817, γ₆₀ ≈ 113.814796, γ₆₂ ≈ 116.193205 and
# γ₆₄ ≈ 119.452990 lie within 2.5·10^-4 of a point of the grid 10^-3, so their windows are shifted
# by 5·10^-4 (to 112.3675, 113.8145, 116.1925, 119.4525); the other windows are on the grid.
# Euler–Maclaurin with N = 62 (the φ-series check at the top corner 122.1 fails for N = 61),
# `exp` scaling 2^-10 with `exp` Taylor degree m = 8 (m = 7 fails every thin cover; with scaling
# 2^-9 the degree must be 10, m = 9 fails every thin cover, and that pair costs more in the kernel)
# and φ order mphi = 5 (mphi = 4 fails the thin covers around γ₆₁, γ₆₄ and γ₆₅); with k = 10 these
# are the smallest values the generator accepts. As in M28 the chain theorem is
# `_chain_theorem_split` and the leaf checks are grouped in chunks of at most M30_CHUNK_CAP = 6
# leaves. 848 leaves in 14 certificates, about 78 min of kernel time summed (77.8 min
# certificates, 0.1 min data, 0.5 min `Cert/M30`), built one file at a time, about 81 min wall
# time; peak resident size at most 9.05 GB per module (about 7.1 GB of it the imports). Height
# 123 (an eighth rectangle around γ₆₆) certifies with the same parameters (949 leaves, built and
# checked) but took about 89 min of kernel time, above the budget of this stage; heights 124 and
# 125 need γ₆₇ ≈ 123.795 and N = 63 (φ-series check), so every certificate would change.

CHI4_M30_ZEROS = [(Fraction(224735, 2), "112", "113.2", "113.1"),
                  (Fraction(227629, 2), "113.1", "114.6", "114.5"),
                  (115142, "114.5", "115.8", "115.7"), (Fraction(232385, 2), "115.7", "117.5", "117.4"),
                  (118537, "117.4", "119.1", "119"), (Fraction(238905, 2), "119", "120.2", "120.1"),
                  (120731, "120.1", "122.1", "122")]
M30_GAMMAS = dict(chi4=[112.36781674401218, 113.81479554899267, 115.14236964764933, 116.19320465846122,
                        118.53755437884686, 119.45298987620909, 120.73129361866038])
M30_FIRST = dict(chi4=59)
M30_CHUNK_CAP = 6
CHI4_M30_CFG = _chain_cfg(dict(N=62, K=8, m=8, k=10, mphi=5), CHI4_M30_ZEROS, M30_GAMMAS["chi4"], 59)


def _m30(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M30_CFG, "M30", "octovicies", which[0].upper() + which[1:],
                                chunk_cap=M30_CHUNK_CAP)


def _m30_files():
    out = [("M30Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M30_CFG, "M30", "octovicies"), 0, None)))]
    for i in range(len(CHI4_M30_ZEROS)):
        j = M30_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M30Chi4{w[0].upper() + w[1:]}", _m30("chi4", w)))
    return out


M30_HEAD = """import RiemannLab.Cert.M28
{imports}

/-!
# Track 2 octovicies: `N(122) = 65` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_122`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 122` are exactly
  sixty-five points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win122`), all simple; `LFunction_chi4_zeros_im_le_122_ncard`: `N(122) = 65`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `112` this is `LFunction_chi4_zeros_im_le_112`. Above it the chain of
`Cert/M28` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M30*.lean` (Euler–Maclaurin `N = 62`, `exp` scaling `2^-10`, `exp` degree `8`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m30_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS]
                 + [z[0] for z in CHI4_M16_ZEROS] + [z[0] for z in CHI4_M18_ZEROS]
                 + [z[0] for z in CHI4_M20_ZEROS] + [z[0] for z in CHI4_M22_ZEROS]
                 + [z[0] for z in CHI4_M24_ZEROS] + [z[0] for z in CHI4_M26_ZEROS]
                 + [z[0] for z in CHI4_M28_ZEROS])
    return _chain_theorem_split("chi4", "M30Chi4", "LFunction_chi4_zeros_im_le_112", prev_lows,
                                CHI4_M30_ZEROS, "112", 59, "chi4Win122", "LFunction_chi4_zeros_im_le_122",
                                "chi4Win112", "chi4Chain122", rec_depth=2048)


def emit_m30_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M30_FILES if "Data" not in name and name != "M30"]
    src = M30_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m30_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M30_FILES = _m30_files()
M30_FILES.append(("M30", emit_m30_main))


# ---------------------------------------------------------------- M31 = Track 2 novovicies (N(T) for ζ above 293)
#
# The ζ chain of M29 continued from `riemannZeta_zeros_im_le_293` (thirteen more zeros, heights 293
# to 313; the first big rectangle starts at 293 inside the gap 291.85 < y < 293.56, inside the last
# M29 rectangle [290.7, 293.1]; γ₁₄₇ ≈ 313.985 lies above 313.05). Consecutive big rectangles overlap
# by 0.05, each chain height lies strictly between two consecutive zeros; 313 is at least 0.2 from
# γ₁₄₆ ≈ 312.428 and γ₁₄₇. The rectangle ends are the ones with the fewest leaves on the grid 0.05
# (bottoms on the grid 0.1, tops 0.05 above the next bottom). γ₁₄₂, γ₁₄₅ and γ₁₄₆ lie within
# 2.5·10^-4 of a point of the grid 10^-3, so their windows are shifted by 5·10^-4 (to 305.7285,
# 311.1645, 312.4275); the other windows are on the grid. Euler–Maclaurin with N = 84, `exp`
# scaling 2^-11 (k = 11) and `exp` Taylor degree m = 10: k = 10 fails the `exp` range check, N = 83
# fails the thin cover around γ₁₄₅ (N = 77 already fails around γ₁₃₅, N = 82 around γ₁₄₅ and γ₁₄₆),
# m = 9 fails the thin covers around γ₁₃₅, γ₁₃₆ and γ₁₃₉ to γ₁₄₆ except γ₁₄₃; these are the
# smallest values the generator accepts. As in M29 the chain theorem is `_chain_theorem_split`
# and the leaf checks are grouped in chunks of at most M31_CHUNK_CAP = 6 leaves; the windows lemma
# is split at the indices M31_WIN_CUTS (one lemma for all 146 cases exceeds the heartbeat limit).
# 1621 leaves in 26 certificates, about 75 min of kernel time summed (72.5 min certificates,
# 0.4 min data, 1.9 min `Cert/M31`), built one file at a time, about 78 min wall time; peak
# resident size at most 9.09 GB per module (`Cert/M31`; at most 8.53 GB for a certificate, about
# 6.9 GB of it the imports). Height 315 (a fourteenth rectangle around γ₁₄₇, 1752 leaves) is
# estimated at about 80 min of kernel time, above the budget of this stage.

ZETA_M31_ZEROS = [(293558, "293", "294.35", "294.3"),
                  (294965, "294.3", "295.25", "295.2"),
                  (295573, "295.2", "297.15", "297.1"),
                  (297979, "297.1", "298.85", "298.8"),
                  (299840, "298.8", "300.75", "300.7"),
                  (301649, "300.7", "302.15", "302.1"),
                  (302696, "302.1", "304.05", "304"),
                  (304864, "304", "305.25", "305.2"),
                  (Fraction(611457, 2), "305.2", "306.75", "306.7"),
                  (307219, "306.7", "307.95", "307.9"),
                  (310109, "307.9", "310.7", "310.6"),
                  (Fraction(622329, 2), "310.6", "311.85", "311.8"),
                  (Fraction(624855, 2), "311.8", "313.05", "313")]
M31_GAMMAS = dict(zeta=[293.5584341393563, 294.9653696192655, 295.57325487895827, 297.97927706194344,
                        299.8403260537213, 301.64932546219416, 302.6967495896069, 304.8643713408573,
                        305.7289126020368, 307.2194961281701, 310.1094631467019, 311.165141530356,
                        312.4278011806009])
M31_FIRST = dict(zeta=134)
M31_CHUNK_CAP = 6
M31_WIN_CUTS = (70, 100, 125)
ZETA_M31_CFG = _chain_cfg(dict(N=84, K=8, m=10, k=11), ZETA_M31_ZEROS, M31_GAMMAS["zeta"], 134)


def _m31(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M31_CFG, "M31", "novovicies", which[0].upper() + which[1:],
                                chunk_cap=M31_CHUNK_CAP)


def _m31_files():
    out = [("M31ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M31_CFG, "M31", "novovicies"), 0, None)))]
    for i in range(len(ZETA_M31_ZEROS)):
        j = M31_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M31Zeta{w[0].upper() + w[1:]}", _m31("zeta", w)))
    return out


M31_HEAD = """import RiemannLab.Cert.M29
{imports}

/-!
# Track 2 novovicies: `N(313) = 146` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_313`: the zeros of `ζ` with `0 < Im s ≤ 313` are exactly
  one hundred and forty-six points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window
  `(w, w + 10^-3)` (`zetaWin313`), all simple; `riemannZeta_zeros_im_le_313_ncard`: `N(313) = 146`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `293` this is `riemannZeta_zeros_im_le_293`. Above it the chain of
`Cert/M29` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M31*.lean` (Euler–Maclaurin `N = 84`, `exp` scaling `2^-11`, `exp` degree `10`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m31_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS] + [z[0] for z in ZETA_M12_ZEROS]
                 + [z[0] for z in ZETA_M13_ZEROS] + [z[0] for z in ZETA_M15_ZEROS]
                 + [z[0] for z in ZETA_M17_ZEROS] + [z[0] for z in ZETA_M19_ZEROS]
                 + [z[0] for z in ZETA_M21_ZEROS] + [z[0] for z in ZETA_M23_ZEROS]
                 + [z[0] for z in ZETA_M25_ZEROS] + [z[0] for z in ZETA_M27_ZEROS]
                 + [z[0] for z in ZETA_M29_ZEROS])
    return _chain_theorem_split("zeta", "M31Zeta", "riemannZeta_zeros_im_le_293", prev_lows,
                                ZETA_M31_ZEROS, "293", 134, "zetaWin313", "riemannZeta_zeros_im_le_313",
                                "zetaWin293", "zetaChain313", rec_depth=2048, win_cuts=M31_WIN_CUTS)


def emit_m31_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M31_FILES if "Data" not in name and name != "M31"]
    src = M31_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m31_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M31_FILES = _m31_files()
M31_FILES.append(("M31", emit_m31_main))


# ---------------------------------------------------------------- M32 = Track 2 tricies (N(T) for χ₋₄ above 122)
#
# The χ₋₄ chain of M30 continued from `LFunction_chi4_zeros_im_le_122` (five more zeros, heights
# 122 to 129; the first big rectangle starts at 121.95 inside the gap 120.73 < y < 122.45, inside
# the last M30 rectangle [120.1, 122.1]; γ₇₁ ≈ 129.886 lies above 129.05). Consecutive big
# rectangles overlap by 0.05, each chain height lies strictly between two consecutive zeros; 129 is
# at least 0.2 from γ₇₀ ≈ 127.959 and γ₇₁. The rectangle ends are the ones with the fewest leaves
# on the grid 0.05 (tops 0.05 above the next bottom). Each thin rectangle spans its whole window
# (M32_MARGINS: the margin 10^-3, clipped to the window), which needs fewer leaves than the margin
# 2.5·10^-4. γ₆₉ ≈ 126.298776 lies within 2.5·10^-4 of the grid point 126.299, so its window is
# (126.2983, 126.2993), with γ₆₉ near the centre (in the window shifted by 5·10^-4 its thin cover
# fails); the other windows are on the grid. Euler–Maclaurin with N = 65 (N = 64 fails the cover of
# the last big rectangle: its φ-series bound holds only up to height 127.99), `exp` scaling 2^-10
# with `exp` Taylor degree m = 8 (m = 7 fails every thin cover, and so does k = 9 with m = 8) and
# φ order mphi = 5 (mphi = 4 fails the thin cover around γ₆₉); these are the smallest values the
# generator accepts. As in M30 the chain theorem is `_chain_theorem_split` and the leaf checks are
# grouped in chunks of at most M32_CHUNK_CAP = 6 leaves. 563 leaves in 10 certificates, about 64 min
# of kernel time summed (62.9 min certificates, 0.1 min data, 0.7 min `Cert/M32`), built one file at
# a time, about 65 min wall time; peak resident size at most 9.18 GB per module (about 7.1 GB of it
# the imports). No height from 130 to 132 is 0.2 away from the zeros γ₇₁, γ₇₂ ≈ 131.094 and
# γ₇₃ ≈ 132.144; height 133 (three more rectangles, N = 67, 921 leaves in 16 certificates)
# certifies, built and checked, but took about 85 min of kernel time, above the budget of this stage.

CHI4_M32_ZEROS = [(122447, "121.95", "123.15", "123.1"),
                  (123794, "123.1", "124.5", "124.45"),
                  (125768, "124.45", "126", "125.95"),
                  (Fraction(1262983, 10), "125.95", "127.5", "127.45"),
                  (127959, "127.45", "129.05", "129")]
M32_GAMMAS = dict(chi4=[122.44746137906871, 123.79454876031951, 125.76851955991559, 126.29877602494141,
                        127.9594076830633])
M32_FIRST = dict(chi4=66)
M32_CHUNK_CAP = 6
M32_MARGINS = {j: Fraction(1, 1000) for j in range(66, 71)}
CHI4_M32_CFG = _chain_cfg(dict(N=65, K=8, m=8, k=10, mphi=5), CHI4_M32_ZEROS, M32_GAMMAS["chi4"], 66,
                          margins=M32_MARGINS)


def _m32(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M32_CFG, "M32", "tricies", which[0].upper() + which[1:],
                                chunk_cap=M32_CHUNK_CAP)


def _m32_files():
    out = [("M32Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M32_CFG, "M32", "tricies"), 0, None)))]
    for i in range(len(CHI4_M32_ZEROS)):
        j = M32_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M32Chi4{w[0].upper() + w[1:]}", _m32("chi4", w)))
    return out


M32_HEAD = """import RiemannLab.Cert.M30
{imports}

/-!
# Track 2 tricies: `N(129) = 70` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_129`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 129` are exactly
  seventy points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win129`), all simple; `LFunction_chi4_zeros_im_le_129_ncard`: `N(129) = 70`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `122` this is `LFunction_chi4_zeros_im_le_122`. Above it the chain of
`Cert/M30` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M32*.lean` (Euler–Maclaurin `N = 65`, `exp` scaling `2^-10`, `exp` degree `8`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m32_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS]
                 + [z[0] for z in CHI4_M16_ZEROS] + [z[0] for z in CHI4_M18_ZEROS]
                 + [z[0] for z in CHI4_M20_ZEROS] + [z[0] for z in CHI4_M22_ZEROS]
                 + [z[0] for z in CHI4_M24_ZEROS] + [z[0] for z in CHI4_M26_ZEROS]
                 + [z[0] for z in CHI4_M28_ZEROS] + [z[0] for z in CHI4_M30_ZEROS])
    return _chain_theorem_split("chi4", "M32Chi4", "LFunction_chi4_zeros_im_le_122", prev_lows,
                                CHI4_M32_ZEROS, "122", 66, "chi4Win129", "LFunction_chi4_zeros_im_le_129",
                                "chi4Win122", "chi4Chain129", rec_depth=2048)


def emit_m32_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M32_FILES if "Data" not in name and name != "M32"]
    src = M32_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m32_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M32_FILES = _m32_files()
M32_FILES.append(("M32", emit_m32_main))


# ---------------------------------------------------------------- M33 = Track 2 untricies (N(T) for ζ above 313)
#
# The ζ chain of M31 continued from `riemannZeta_zeros_im_le_313` (thirteen more zeros, heights 313
# to 334; the first big rectangle starts at 313 inside the gap 312.43 < y < 313.99, inside the last
# M31 rectangle [311.8, 313.05]; γ₁₆₀ ≈ 334.211 lies above 334.05). Consecutive big rectangles
# overlap by 0.05, each chain height lies strictly between two consecutive zeros; 334 is at least
# 0.2 from γ₁₅₉ ≈ 333.645 and γ₁₆₀. The rectangle ends are the ones with the fewest leaves on the
# grid 0.05 (tops 0.05 above the next bottom). As in M32 each thin rectangle spans its whole window
# (M33_MARGINS), and each window is the one with the fewest leaves among the windows of width 10^-3
# with lower end on the grid 10^-4 and the zero at least 2.5·10^-4 from either end. Euler–Maclaurin
# with N = 87 (N = 86 fails the thin cover around γ₁₅₉ in every such window), `exp` scaling 2^-11
# (k = 10 fails the `exp` range check) and `exp` Taylor degree m = 10 (m = 9 fails the thin cover
# around γ₁₅₉ in every such window, also with N = 92); these are the smallest values the generator
# accepts. As in M31 the chain theorem is `_chain_theorem_split`, the leaf checks are grouped in
# chunks of at most M33_CHUNK_CAP = 6 leaves, and the windows lemma is split at M33_WIN_CUTS.
# 1521 leaves in 26 certificates, about 77 min of kernel time summed (74.2 min certificates,
# 0.4 min data, 2.3 min `Cert/M33`), built one file at a time, about 80 min wall time; peak
# resident size at most 9.50 GB per module (`Cert/M33`; at most 8.56 GB for a certificate, about
# 6.9 GB of it the imports). The kernel time per leaf grows with the height (about 2.6 s near 315,
# about 3.2 s near 330). Height 335 (a fourteenth rectangle around γ₁₆₀, other rectangle ends,
# about 1634 leaves) is estimated at about 82 min of kernel time, above the budget of this stage.

ZETA_M33_ZEROS = [(Fraction(3139848, 10), "313", "314.95", "314.9"),
                  (315475, "314.9", "316.55", "316.5"),
                  (Fraction(3177342, 10), "316.5", "318.2", "318.15"),
                  (Fraction(3188525, 10), "318.15", "319.75", "319.7"),
                  (Fraction(3211596, 10), "319.7", "321.5", "321.45"),
                  (322144, "321.45", "323.15", "323.1"),
                  (Fraction(3234664, 10), "323.1", "324.45", "324.4"),
                  (Fraction(3248625, 10), "324.4", "326.15", "326.1"),
                  (Fraction(3274435, 10), "326.1", "327.9", "327.85"),
                  (Fraction(3290326, 10), "327.85", "329.4", "329.35"),
                  (Fraction(3299527, 10), "329.35", "330.9", "330.85"),
                  (331474, "330.85", "332.35", "332.3"),
                  (Fraction(3336449, 10), "332.3", "334.05", "334")]
M33_GAMMAS = dict(zeta=[313.9852857311589, 315.47561608947575, 317.7348059423702, 318.8531042563166,
                        321.1601343091136, 322.14455867248296, 323.4669695575121, 324.8628660517396,
                        327.44390126190547, 329.03307168048093, 329.9532397282339, 331.4744675826634,
                        333.64537852486984])
M33_FIRST = dict(zeta=147)
M33_CHUNK_CAP = 6
M33_WIN_CUTS = (70, 100, 125, 145)
M33_MARGINS = {j: Fraction(1, 1000) for j in range(147, 160)}
ZETA_M33_CFG = _chain_cfg(dict(N=87, K=8, m=10, k=11), ZETA_M33_ZEROS, M33_GAMMAS["zeta"], 147,
                          margins=M33_MARGINS)


def _m33(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M33_CFG, "M33", "untricies", which[0].upper() + which[1:],
                                chunk_cap=M33_CHUNK_CAP)


def _m33_files():
    out = [("M33ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M33_CFG, "M33", "untricies"), 0, None)))]
    for i in range(len(ZETA_M33_ZEROS)):
        j = M33_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M33Zeta{w[0].upper() + w[1:]}", _m33("zeta", w)))
    return out


M33_HEAD = """import RiemannLab.Cert.M31
{imports}

/-!
# Track 2 untricies: `N(334) = 159` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_334`: the zeros of `ζ` with `0 < Im s ≤ 334` are exactly
  one hundred and fifty-nine points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window
  `(w, w + 10^-3)` (`zetaWin334`), all simple; `riemannZeta_zeros_im_le_334_ncard`: `N(334) = 159`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `313` this is `riemannZeta_zeros_im_le_313`. Above it the chain of
`Cert/M31` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M33*.lean` (Euler–Maclaurin `N = 87`, `exp` scaling `2^-11`, `exp` degree `10`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m33_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS] + [z[0] for z in ZETA_M12_ZEROS]
                 + [z[0] for z in ZETA_M13_ZEROS] + [z[0] for z in ZETA_M15_ZEROS]
                 + [z[0] for z in ZETA_M17_ZEROS] + [z[0] for z in ZETA_M19_ZEROS]
                 + [z[0] for z in ZETA_M21_ZEROS] + [z[0] for z in ZETA_M23_ZEROS]
                 + [z[0] for z in ZETA_M25_ZEROS] + [z[0] for z in ZETA_M27_ZEROS]
                 + [z[0] for z in ZETA_M29_ZEROS] + [z[0] for z in ZETA_M31_ZEROS])
    return _chain_theorem_split("zeta", "M33Zeta", "riemannZeta_zeros_im_le_313", prev_lows,
                                ZETA_M33_ZEROS, "313", 147, "zetaWin334", "riemannZeta_zeros_im_le_334",
                                "zetaWin313", "zetaChain334", rec_depth=2048, win_cuts=M33_WIN_CUTS)


def emit_m33_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M33_FILES if "Data" not in name and name != "M33"]
    src = M33_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m33_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M33_FILES = _m33_files()
M33_FILES.append(("M33", emit_m33_main))


# ---------------------------------------------------------------- M34 = Track 2 duotricies (N(T) for χ₋₄ above 129)
#
# The χ₋₄ chain of M32 continued from `LFunction_chi4_zeros_im_le_129` (six more zeros, heights
# 129 to 138; the first big rectangle starts at 129 inside the gap 127.96 < y < 129.89, inside the
# last M32 rectangle [127.45, 129.05]; γ₇₇ ≈ 138.457 lies above 138.05). Consecutive big rectangles
# overlap by 0.05, each chain height lies strictly between two consecutive zeros; 138 is at least
# 0.2 from γ₇₆ ≈ 136.547 and γ₇₇ (as is 137; no integer from 133 to 137 gives more zeros). The
# rectangle ends are the ones with the fewest leaves on the grid 0.05 (tops 0.05 above the next
# bottom). As in M32 each thin rectangle spans its whole window (M34_MARGINS), and as in M33 each
# window is the one with the fewest leaves among the windows of width 10^-3 with lower end on the
# grid 10^-4 and the zero at least 2.5·10^-4 from either end (ties: the zero nearest the centre).
# Euler–Maclaurin with N = 70 (N = 69 fails the cover of the last big rectangle: its φ-series bound
# holds only up to height 137.99), `exp` scaling 2^-10 (2^-9 fails the `exp` range check) with `exp`
# Taylor degree m = 8 (m = 7 fails the thin cover around γ₇₆ in every such window) and φ order
# mphi = 5 (mphi = 4 fails the thin cover around γ₇₆ in every such window); these are the smallest
# values the generator accepts. The chain theorem is `_chain_theorem_split`; the leaf checks are
# grouped in chunks of M34_CHUNK_CAP = 1 leaf, that is one piece per chunk (measured on the same
# thin certificate: about 350-400 s with one piece per chunk, about 450 s with chunks of at most 3
# leaves, about 540 s with chunks of at most 6 leaves). 706 leaves in 12 certificates, about 66 min
# of kernel time summed (64.5 min certificates, 0.1 min data, 1.2 min `Cert/M34`), built one file at
# a time, about 67 min wall time; peak resident size at most 9.32 GB per module (about 7.1 GB of it
# the imports). Heights 139 to 141 need the zeros γ₇₇ and γ₇₈ ≈ 138.750 as well, whose thin covers
# fail with m = 8 in every window (m = 9 covers them with about 85 leaves each); with two more
# rectangles, about 1000 leaves at the higher degree, they are estimated above the budget.

CHI4_M34_ZEROS = [(Fraction(1298851, 10), "129", "130.35", "130.3"),
                  (Fraction(1310931, 10), "130.3", "131.45", "131.4"),
                  (Fraction(1321431, 10), "131.4", "132.55", "132.5"),
                  (Fraction(1337437, 10), "132.5", "134.85", "134.8"),
                  (Fraction(1354903, 10), "134.8", "136", "135.95"),
                  (Fraction(1365468, 10), "135.95", "138.05", "138")]
M34_GAMMAS = dict(chi4=[129.88562335864547, 131.093578754084, 132.14357660098783, 133.74418146397481,
                        135.490837252557, 136.54731226728256])
M34_FIRST = dict(chi4=71)
M34_CHUNK_CAP = 1
M34_MARGINS = {j: Fraction(1, 1000) for j in range(71, 77)}
CHI4_M34_CFG = _chain_cfg(dict(N=70, K=8, m=8, k=10, mphi=5), CHI4_M34_ZEROS, M34_GAMMAS["chi4"], 71,
                          margins=M34_MARGINS)


def _m34(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M34_CFG, "M34", "duotricies", which[0].upper() + which[1:],
                                chunk_cap=M34_CHUNK_CAP)


def _m34_files():
    out = [("M34Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M34_CFG, "M34", "duotricies"), 0, None)))]
    for i in range(len(CHI4_M34_ZEROS)):
        j = M34_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M34Chi4{w[0].upper() + w[1:]}", _m34("chi4", w)))
    return out


M34_HEAD = """import RiemannLab.Cert.M32
{imports}

/-!
# Track 2 duotricies: `N(138) = 76` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_138`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 138` are exactly
  seventy-six points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win138`), all simple; `LFunction_chi4_zeros_im_le_138_ncard`: `N(138) = 76`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `129` this is `LFunction_chi4_zeros_im_le_129`. Above it the chain of
`Cert/M32` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M34*.lean` (Euler–Maclaurin `N = 70`, `exp` scaling `2^-10`, `exp` degree `8`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m34_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS]
                 + [z[0] for z in CHI4_M16_ZEROS] + [z[0] for z in CHI4_M18_ZEROS]
                 + [z[0] for z in CHI4_M20_ZEROS] + [z[0] for z in CHI4_M22_ZEROS]
                 + [z[0] for z in CHI4_M24_ZEROS] + [z[0] for z in CHI4_M26_ZEROS]
                 + [z[0] for z in CHI4_M28_ZEROS] + [z[0] for z in CHI4_M30_ZEROS]
                 + [z[0] for z in CHI4_M32_ZEROS])
    return _chain_theorem_split("chi4", "M34Chi4", "LFunction_chi4_zeros_im_le_129", prev_lows,
                                CHI4_M34_ZEROS, "129", 71, "chi4Win138", "LFunction_chi4_zeros_im_le_138",
                                "chi4Win129", "chi4Chain138", rec_depth=2048)


def emit_m34_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M34_FILES if "Data" not in name and name != "M34"]
    src = M34_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m34_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M34_FILES = _m34_files()
M34_FILES.append(("M34", emit_m34_main))


# ---------------------------------------------------------------- M35 = Track 2 tertricies (N(T) for ζ above 334)
#
# The ζ chain of M33 continued from `riemannZeta_zeros_im_le_334` (twelve more zeros, heights 334
# to 353; the first big rectangle starts at 334 inside the gap 333.65 < y < 334.21, inside the last
# M33 rectangle [332.3, 334.05]; γ₁₇₂ ≈ 353.489 lies above 353.05). Consecutive big rectangles
# overlap by 0.05, each chain height lies strictly between two consecutive zeros; 353 is at least
# 0.2 from γ₁₇₁ ≈ 351.879 and γ₁₇₂. The rectangle ends are the ones with the fewest leaves (summed
# over the chain, by dynamic programming) among at most eight ends on the grid 0.05 per gap, each
# end at least 0.1 above the zero below it and its top at least 0.1 below the zero above it (tops
# 0.05 above the next bottom). As in M33 each thin rectangle spans its whole window (M35_MARGINS),
# and each window is the one with the fewest leaves among the windows of width 10^-3 with lower end
# on the grid 10^-4 and the zero at least 2.5·10^-4 from either end (ties: the zero nearest the
# centre). Euler–Maclaurin with N = 90 (N = 89 fails the thin cover around γ₁₇₀ in every such
# window), `exp` scaling 2^-11 (k = 10 fails the thin cover around γ₁₆₆ in every such window) and
# `exp` Taylor degree m = 10 (m = 9 fails the thin cover around γ₁₆₄ and γ₁₆₇ in every such window);
# these are the smallest values the generator accepts. As in M33 the chain theorem is
# `_chain_theorem_split` with the windows lemma split at M35_WIN_CUTS; as in M34 the leaf checks are
# grouped in chunks of M35_CHUNK_CAP = 1 leaf, that is one piece per chunk.
# 1437 leaves in 24 certificates, about 63 min of build time summed (59.6 min certificates, 0.6 min
# data, 2.6 min `Cert/M35`; almost all of it kernel time, loading the imports takes about 3 s per
# module), built one file at a time, about 63 min wall time; peak resident size at most 9.85 GB per
# module (`Cert/M35`; at most 8.60 GB for a certificate, about 6.7 GB of it the imports). The time
# per leaf is about 2.0-2.6 s. Height 354 or 355 (a thirteenth rectangle around γ₁₇₂ ≈ 353.489,
# about 120 more leaves) is estimated at about 68 min of build time, above the budget of this stage.

ZETA_M35_ZEROS = [(Fraction(3342109, 10), "334", "335.7", "335.65"),
                  (Fraction(3368412, 10), "335.65", "337.7", "337.65"),
                  (Fraction(3383395, 10), "337.65", "339.05", "339"),
                  (Fraction(3398577, 10), "339", "340.3", "340.25"),
                  (Fraction(3410418, 10), "340.25", "341.4", "341.35"),
                  (Fraction(3420545, 10), "341.35", "343.55", "343.5"),
                  (Fraction(3446612, 10), "343.5", "345.45", "345.4"),
                  (Fraction(3463474, 10), "345.4", "346.7", "346.65"),
                  (Fraction(3472722, 10), "346.65", "348.45", "348.4"),
                  (Fraction(3493158, 10), "348.4", "349.85", "349.8"),
                  (Fraction(3504079, 10), "349.8", "351.05", "351"),
                  (Fraction(3518781, 10), "351", "353.05", "353")]
M35_GAMMAS = dict(zeta=[334.2113548332444, 336.84185042839067, 338.3399928508066, 339.85821672536355,
                        341.04226111104657, 342.0548775103636, 344.6617029402523, 346.34787056600993,
                        347.2726775844205, 349.31626087069617, 350.4084193491921, 351.87864902535927])
M35_FIRST = dict(zeta=160)
M35_CHUNK_CAP = 1
M35_WIN_CUTS = (70, 100, 125, 145, 160)
M35_MARGINS = {j: Fraction(1, 1000) for j in range(160, 172)}
ZETA_M35_CFG = _chain_cfg(dict(N=90, K=8, m=10, k=11), ZETA_M35_ZEROS, M35_GAMMAS["zeta"], 160,
                          margins=M35_MARGINS)


def _m35(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M35_CFG, "M35", "tertricies", which[0].upper() + which[1:],
                                chunk_cap=M35_CHUNK_CAP)


def _m35_files():
    out = [("M35ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M35_CFG, "M35", "tertricies"), 0, None)))]
    for i in range(len(ZETA_M35_ZEROS)):
        j = M35_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M35Zeta{w[0].upper() + w[1:]}", _m35("zeta", w)))
    return out


M35_HEAD = """import RiemannLab.Cert.M33
{imports}

/-!
# Track 2 tertricies: `N(353) = 171` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_353`: the zeros of `ζ` with `0 < Im s ≤ 353` are exactly
  one hundred and seventy-one points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window
  `(w, w + 10^-3)` (`zetaWin353`), all simple; `riemannZeta_zeros_im_le_353_ncard`: `N(353) = 171`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `334` this is `riemannZeta_zeros_im_le_334`. Above it the chain of
`Cert/M33` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M35*.lean` (Euler–Maclaurin `N = 90`, `exp` scaling `2^-11`, `exp` degree `10`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m35_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS] + [z[0] for z in ZETA_M12_ZEROS]
                 + [z[0] for z in ZETA_M13_ZEROS] + [z[0] for z in ZETA_M15_ZEROS]
                 + [z[0] for z in ZETA_M17_ZEROS] + [z[0] for z in ZETA_M19_ZEROS]
                 + [z[0] for z in ZETA_M21_ZEROS] + [z[0] for z in ZETA_M23_ZEROS]
                 + [z[0] for z in ZETA_M25_ZEROS] + [z[0] for z in ZETA_M27_ZEROS]
                 + [z[0] for z in ZETA_M29_ZEROS] + [z[0] for z in ZETA_M31_ZEROS]
                 + [z[0] for z in ZETA_M33_ZEROS])
    return _chain_theorem_split("zeta", "M35Zeta", "riemannZeta_zeros_im_le_334", prev_lows,
                                ZETA_M35_ZEROS, "334", 160, "zetaWin353", "riemannZeta_zeros_im_le_353",
                                "zetaWin334", "zetaChain353", rec_depth=2048, win_cuts=M35_WIN_CUTS)


def emit_m35_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M35_FILES if "Data" not in name and name != "M35"]
    src = M35_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m35_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M35_FILES = _m35_files()
M35_FILES.append(("M35", emit_m35_main))


# ---------------------------------------------------------------- M36 = Track 2 quattuortricies (N(T) for χ₋₄ above 138)
#
# The χ₋₄ chain of M34 continued from `LFunction_chi4_zeros_im_le_138` (four more zeros, heights
# 138 to 143; the first big rectangle starts at 138 inside the gap 136.55 < y < 138.46, inside the
# last M34 rectangle [135.95, 138.05]; γ₈₁ ≈ 143.329 lies above 143.05). Consecutive big rectangles
# overlap by 0.05, each chain height lies strictly between two consecutive zeros; 143 is at least
# 0.2 from γ₈₀ ≈ 142.394 and γ₈₁ (144 gives one zero more but needs N = 73, 145 is within 0.2 of
# γ₈₂ ≈ 144.978). The rectangle ends are the ones with the fewest leaves on the grid 0.05 (tops
# 0.05 above the next bottom; the ends of one rectangle chosen at a time, from the bottom up, with
# the next rectangle's leaves included). As in M34 each thin rectangle spans its whole window
# (M36_MARGINS), and each window is the one with the fewest leaves among the windows of width 10^-3
# with lower end on the grid 10^-4 and the zero at least 2.5·10^-4 from either end (ties: the zero
# nearest the centre); for γ₇₈ only one such window passes. Euler–Maclaurin with N = 72 (with
# N = 71 the φ-series bound holds only up to height 142, below the top 143.05 of the last big
# rectangle), `exp` scaling 2^-10 (2^-9 fails the cover of the first big rectangle) with `exp`
# Taylor degree m = 9 (m = 8 fails the thin covers around γ₇₇ and γ₇₈ in every such window) and
# φ order mphi = 4 (mphi = 3 fails the thin covers around γ₇₇ to γ₇₉ in every such window); these
# are the smallest values the generator accepts. The chain theorem is `_chain_theorem_split`; the
# leaf checks are grouped in chunks of M36_CHUNK_CAP = 1 leaf, as in M34. 574 leaves in 8
# certificates, about 53 min of kernel time summed (52.1 min certificates, 0.1 min data, 0.7 min
# `Cert/M36`), built one file at a time, about 54 min wall time; peak resident size at most 9.72 GB
# per module (`M36Chi4Thin78`, 108 leaves; about 7.1 GB of it the imports). The time per leaf is
# about 3.6-7.2 s. Height 144 needs γ₈₁ as well and N = 73 (another rectangle pair, about 120
# leaves, about 12 min more), estimated above the time budget of this stage.

CHI4_M36_ZEROS = [(Fraction(1384569, 10), "138", "138.65", "138.6"),
                  (Fraction(1387497, 10), "138.6", "141.1", "141.05"),
                  (141253, "141.05", "142.05", "142"),
                  (Fraction(1423939, 10), "142", "143.05", "143")]
M36_GAMMAS = dict(chi4=[138.45729450969626, 138.75017770461144, 141.25363250975178, 142.39441752219778])
M36_FIRST = dict(chi4=77)
M36_CHUNK_CAP = 1
M36_MARGINS = {j: Fraction(1, 1000) for j in range(77, 81)}
CHI4_M36_CFG = _chain_cfg(dict(N=72, K=8, m=9, k=10, mphi=4), CHI4_M36_ZEROS, M36_GAMMAS["chi4"], 77,
                          margins=M36_MARGINS)


def _m36(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M36_CFG, "M36", "quattuortricies",
                                which[0].upper() + which[1:], chunk_cap=M36_CHUNK_CAP)


def _m36_files():
    out = [("M36Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M36_CFG, "M36", "quattuortricies"), 0, None)))]
    for i in range(len(CHI4_M36_ZEROS)):
        j = M36_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M36Chi4{w[0].upper() + w[1:]}", _m36("chi4", w)))
    return out


M36_HEAD = """import RiemannLab.Cert.M34
{imports}

/-!
# Track 2 quattuortricies: `N(143) = 80` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_143`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 143` are exactly
  eighty points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win143`), all simple; `LFunction_chi4_zeros_im_le_143_ncard`: `N(143) = 80`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `138` this is `LFunction_chi4_zeros_im_le_138`. Above it the chain of
`Cert/M34` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M36*.lean` (Euler–Maclaurin `N = 72`, `exp` scaling `2^-10`, `exp` degree `9`, `φ` order `4`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m36_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS]
                 + [z[0] for z in CHI4_M16_ZEROS] + [z[0] for z in CHI4_M18_ZEROS]
                 + [z[0] for z in CHI4_M20_ZEROS] + [z[0] for z in CHI4_M22_ZEROS]
                 + [z[0] for z in CHI4_M24_ZEROS] + [z[0] for z in CHI4_M26_ZEROS]
                 + [z[0] for z in CHI4_M28_ZEROS] + [z[0] for z in CHI4_M30_ZEROS]
                 + [z[0] for z in CHI4_M32_ZEROS] + [z[0] for z in CHI4_M34_ZEROS])
    return _chain_theorem_split("chi4", "M36Chi4", "LFunction_chi4_zeros_im_le_138", prev_lows,
                                CHI4_M36_ZEROS, "138", 77, "chi4Win143", "LFunction_chi4_zeros_im_le_143",
                                "chi4Win138", "chi4Chain143", rec_depth=2048)


def emit_m36_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M36_FILES if "Data" not in name and name != "M36"]
    src = M36_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m36_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M36_FILES = _m36_files()
M36_FILES.append(("M36", emit_m36_main))


# ---------------------------------------------------------------- M37 = Track 2 quintricies (N(T) for ζ above 353)
#
# The ζ chain of M35 continued from `riemannZeta_zeros_im_le_353` (nine more zeros, heights 353 to
# 367; the first big rectangle starts at 352.85 inside the gap 351.88 < y < 353.49, inside the last
# M35 rectangle [351, 353.05]; γ₁₈₁ ≈ 367.994 lies above 367.05). Consecutive big rectangles
# overlap by 0.05, each chain height lies strictly between two consecutive zeros; 367 is at least
# 0.2 from γ₁₈₀ ≈ 366.213 and γ₁₈₁ (368 is within 0.2 of γ₁₈₁, 369 and 370 within 0.2 of γ₁₈₂ and
# γ₁₈₃, so the next admissible height is 371 with three more zeros). The rectangle ends are the
# ones with the fewest leaves (summed over the chain, by dynamic programming) among at most eight
# ends on the grid 0.05 per gap, each end at least 0.1 above the zero below it and its top at least
# 0.1 below the zero above it (tops 0.05 above the next bottom), as in M35. Each thin rectangle
# spans its whole window (M37_MARGINS), and each window is the one with the fewest leaves among the
# windows of width 10^-3 with lower end on the grid 10^-4 and the zero at least 2.5·10^-4 from
# either end (ties: the zero nearest the centre); for γ₁₇₄ only one such window passes.
# Euler–Maclaurin with N = 95 (N = 94 fails the thin cover around γ₁₇₄ in every such window),
# `exp` scaling 2^-11 (k = 10 fails the thin covers around γ₁₇₄ and γ₁₇₅ in every such window) and
# `exp` Taylor degree m = 10 (m = 9 fails them as well); these are the smallest values the
# generator accepts (K = 8 is the largest Bernoulli order the generator has). As in M35 the chain
# theorem is `_chain_theorem_split` with the windows lemma split at M37_WIN_CUTS (one cut more than
# M35, to keep the peak memory of `Cert/M37` down); the leaf checks are grouped in chunks of
# M37_CHUNK_CAP = 1 leaf, that is one piece per chunk.
# The gap lemma is split at the same indices (`gap_cuts`, `_chain_gap_parts`): with 180 zeros one gap lemma
# exceeds the heartbeat limit. 1065 leaves in 18 certificates, about 68 min of build time summed (63.5 min
# certificates, 0.7 min data, 3.5 min `Cert/M37`; almost all of it kernel time), built one file at a time;
# peak resident size at most 8.77 GB for a certificate and 10.33 GB for `Cert/M37` (finer windows cuts do not
# lower it). The time per leaf is about 2.8-4.3 s. Height 371 or 372 (three more rectangles around γ₁₈₁ to
# γ₁₈₃, about 350 more leaves) is estimated at about 90 min of build time, above the budget of this stage.

ZETA_M37_ZEROS = [(Fraction(3534884, 10), "352.85", "354.6", "354.55"),
                  (356017, "354.55", "356.7", "356.65"),
                  (Fraction(3571508, 10), "356.65", "357.65", "357.6"),
                  (Fraction(3579522, 10), "357.6", "359", "358.95"),
                  (Fraction(3597433, 10), "358.95", "360.45", "360.4"),
                  (Fraction(3612888, 10), "360.4", "361.95", "361.9"),
                  (Fraction(3633308, 10), "361.9", "363.95", "363.9"),
                  (Fraction(3647355, 10), "363.9", "365.4", "365.35"),
                  (Fraction(3662122, 10), "365.35", "367.05", "367")]
M37_GAMMAS = dict(zeta=[353.4889004887188, 356.0175749772649, 357.1513022520396, 357.95268510163226,
                        359.74375495311443, 361.28936169580464, 363.33133057897385, 364.736024114089,
                        366.2127102883313])
M37_FIRST = dict(zeta=172)
M37_CHUNK_CAP = 1
M37_WIN_CUTS = (70, 100, 125, 145, 160, 170)
M37_MARGINS = {j: Fraction(1, 1000) for j in range(172, 181)}
ZETA_M37_CFG = _chain_cfg(dict(N=95, K=8, m=10, k=11), ZETA_M37_ZEROS, M37_GAMMAS["zeta"], 172,
                          margins=M37_MARGINS)


def _m37(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M37_CFG, "M37", "quintricies", which[0].upper() + which[1:],
                                chunk_cap=M37_CHUNK_CAP)


def _m37_files():
    out = [("M37ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M37_CFG, "M37", "quintricies"), 0, None)))]
    for i in range(len(ZETA_M37_ZEROS)):
        j = M37_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M37Zeta{w[0].upper() + w[1:]}", _m37("zeta", w)))
    return out


M37_HEAD = """import RiemannLab.Cert.M35
{imports}

/-!
# Track 2 quintricies: `N(367) = 180` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_367`: the zeros of `ζ` with `0 < Im s ≤ 367` are exactly
  one hundred and eighty points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window
  `(w, w + 10^-3)` (`zetaWin367`), all simple; `riemannZeta_zeros_im_le_367_ncard`: `N(367) = 180`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `353` this is `riemannZeta_zeros_im_le_353`. Above it the chain of
`Cert/M35` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M37*.lean` (Euler–Maclaurin `N = 95`, `exp` scaling `2^-11`, `exp` degree `10`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m37_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS] + [z[0] for z in ZETA_M12_ZEROS]
                 + [z[0] for z in ZETA_M13_ZEROS] + [z[0] for z in ZETA_M15_ZEROS]
                 + [z[0] for z in ZETA_M17_ZEROS] + [z[0] for z in ZETA_M19_ZEROS]
                 + [z[0] for z in ZETA_M21_ZEROS] + [z[0] for z in ZETA_M23_ZEROS]
                 + [z[0] for z in ZETA_M25_ZEROS] + [z[0] for z in ZETA_M27_ZEROS]
                 + [z[0] for z in ZETA_M29_ZEROS] + [z[0] for z in ZETA_M31_ZEROS]
                 + [z[0] for z in ZETA_M33_ZEROS] + [z[0] for z in ZETA_M35_ZEROS])
    return _chain_theorem_split("zeta", "M37Zeta", "riemannZeta_zeros_im_le_353", prev_lows,
                                ZETA_M37_ZEROS, "353", 172, "zetaWin367", "riemannZeta_zeros_im_le_367",
                                "zetaWin353", "zetaChain367", rec_depth=2048, win_cuts=M37_WIN_CUTS,
                                gap_cuts=M37_WIN_CUTS)


def emit_m37_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M37_FILES if "Data" not in name and name != "M37"]
    src = M37_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m37_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M37_FILES = _m37_files()
M37_FILES.append(("M37", emit_m37_main))


# ---------------------------------------------------------------- M38 = Track 2 sextricies (N(T) for χ₋₄ above 143)
#
# The χ₋₄ chain of M36 continued from `LFunction_chi4_zeros_im_le_143` (three more zeros, heights
# 143 to 147; the first big rectangle starts at 143 inside the gap 142.39 < y < 143.33, inside the
# last M36 rectangle [142, 143.05]; γ₈₄ ≈ 147.935 lies above 147.05). Consecutive big rectangles
# overlap by 0.05, each chain height lies strictly between two consecutive zeros; 147 is at least
# 0.2 from γ₈₃ ≈ 146.522 and γ₈₄ (148 and 149 are within 0.2 of γ₈₄ and γ₈₅ ≈ 149.189). Zeros from
# mpmath `findroot`. The rectangle ends are the ones with the fewest leaves (all three rectangles
# together) on the grid 0.1, refined on the grid 0.05 around the best ends (ties: the lower ends).
# As in M36 each thin rectangle spans its whole window (M38_MARGINS), and each window is the one
# with the fewest leaves among the windows of width 10^-3 with lower end on the grid 10^-4 and the
# zero at least 2.5·10^-4 from either end. Euler–Maclaurin with N = 74 (with N = 73 the φ-series
# bound fails at the top 147.05 of the last big rectangle), `exp` scaling 2^-10 (2^-9 fails the
# covers of all three big rectangles) with `exp` Taylor degree m = 9 (m = 8 fails the thin covers
# around γ₈₁ and γ₈₃ in every such window) and φ order mphi = 4 (mphi = 3 fails the same thin
# covers in every such window); these are the smallest values the generator accepts. The chain
# theorem is `_chain_theorem_split`; the leaf checks are grouped in chunks of M38_CHUNK_CAP = 1
# leaf, as in M36. 329 leaves in 6 certificates, about 46 min of kernel time summed (44.5 min
# certificates, 0.5 min data, 1.5 min `Cert/M38`), built one file at a time, about 47 min wall time;
# peak resident size at most 9.63 GB per module (`M38Chi4Big82`, 58 leaves; about 7.1 GB of it the
# imports). The time per leaf is about 6.4-10.5 s. The next admissible heights, 150 (two more zeros,
# γ₈₄ and γ₈₅, N = 76) and 151 (three more), are estimated at about 75 and 90 min, above the budget.

CHI4_M38_ZEROS = [(Fraction(1433285, 10), "143", "143.95", "143.9"),
                  (Fraction(1449777, 10), "143.9", "145.95", "145.9"),
                  (Fraction(1465215, 10), "145.9", "147.05", "147")]
M38_GAMMAS = dict(chi4=[143.32906274161772, 144.97816627771135, 146.52200528490835])
M38_FIRST = dict(chi4=81)
M38_CHUNK_CAP = 1
M38_MARGINS = {j: Fraction(1, 1000) for j in range(81, 84)}
CHI4_M38_CFG = _chain_cfg(dict(N=74, K=8, m=9, k=10, mphi=4), CHI4_M38_ZEROS, M38_GAMMAS["chi4"], 81,
                          margins=M38_MARGINS)


def _m38(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M38_CFG, "M38", "sextricies",
                                which[0].upper() + which[1:], chunk_cap=M38_CHUNK_CAP)


def _m38_files():
    out = [("M38Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M38_CFG, "M38", "sextricies"), 0, None)))]
    for i in range(len(CHI4_M38_ZEROS)):
        j = M38_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M38Chi4{w[0].upper() + w[1:]}", _m38("chi4", w)))
    return out


M38_HEAD = """import RiemannLab.Cert.M36
{imports}

/-!
# Track 2 sextricies: `N(147) = 83` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_147`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 147` are exactly
  eighty-three points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win147`), all simple; `LFunction_chi4_zeros_im_le_147_ncard`: `N(147) = 83`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `143` this is `LFunction_chi4_zeros_im_le_143`. Above it the chain of
`Cert/M36` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M38*.lean` (Euler–Maclaurin `N = 74`, `exp` scaling `2^-10`, `exp` degree `9`, `φ` order `4`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m38_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS]
                 + [z[0] for z in CHI4_M16_ZEROS] + [z[0] for z in CHI4_M18_ZEROS]
                 + [z[0] for z in CHI4_M20_ZEROS] + [z[0] for z in CHI4_M22_ZEROS]
                 + [z[0] for z in CHI4_M24_ZEROS] + [z[0] for z in CHI4_M26_ZEROS]
                 + [z[0] for z in CHI4_M28_ZEROS] + [z[0] for z in CHI4_M30_ZEROS]
                 + [z[0] for z in CHI4_M32_ZEROS] + [z[0] for z in CHI4_M34_ZEROS]
                 + [z[0] for z in CHI4_M36_ZEROS])
    return _chain_theorem_split("chi4", "M38Chi4", "LFunction_chi4_zeros_im_le_143", prev_lows,
                                CHI4_M38_ZEROS, "143", 81, "chi4Win147", "LFunction_chi4_zeros_im_le_147",
                                "chi4Win143", "chi4Chain147", rec_depth=2048)


def emit_m38_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M38_FILES if "Data" not in name and name != "M38"]
    src = M38_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m38_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M38_FILES = _m38_files()
M38_FILES.append(("M38", emit_m38_main))


# ---------------------------------------------------------------- M39 = Track 2 septentricies (N(T) for ζ above 367)
#
# The ζ chain of M37 continued from `riemannZeta_zeros_im_le_367` (five more zeros, heights 367 to
# 375; the first big rectangle starts at 367 inside the gap 366.21 < y < 367.99, inside the last M37
# rectangle [365.35, 367.05]; γ₁₈₆ ≈ 375.826 lies above 375.05). Consecutive big rectangles overlap
# by 0.05, each chain height lies strictly between two consecutive zeros; 375 is at least 0.2 from
# γ₁₈₅ ≈ 373.865 and γ₁₈₆ (368 to 370 are within 0.2 of γ₁₈₁ to γ₁₈₃, 373 and 374 within 0.2 of
# γ₁₈₄ and γ₁₈₅; 371 and 372 are admissible with three more zeros). The rectangle ends are the ones
# with the fewest leaves (summed over the chain, by dynamic programming) among at most eight ends on
# the grid 0.05 per gap, each end at least 0.1 above the zero below it and its top at least 0.1
# below the zero above it (tops 0.05 above the next bottom), as in M37. Each thin rectangle spans
# its whole window (M39_MARGINS), and each window is the one with the fewest leaves among the
# windows of width 10^-3 with lower end on the grid 10^-4 and the zero at least 2.5·10^-4 from
# either end (ties: the zero nearest the centre). Euler–Maclaurin with N = 97 (N = 96 fails the thin
# cover around γ₁₈₂ in every such window), `exp` scaling 2^-11 and `exp` Taylor degree m = 10
# (k = 10 and m = 9 fail the thin covers around γ₁₈₃ to γ₁₈₅ in every such window); these are the
# smallest values the generator accepts. The chain theorem is `_chain_theorem_split` with the
# windows lemma and the gap lemma split at M39_WIN_CUTS (the cuts of M37: one cut more, at 180,
# raises the peak memory of `Cert/M39` from 10.53 to 10.61 GB, since each windows part does a case
# split over all 185 indices); the leaf checks are grouped in chunks of M39_CHUNK_CAP = 1 leaf, as in
# M37. 655 leaves in 10 certificates, about 41 min of build time summed (37.7 min certificates,
# 0.6 min data, 3 min `Cert/M39`; almost all of it kernel time), built one file at a time; peak
# resident size at most 8.88 GB for a certificate and 10.53 GB for `Cert/M39` (6.8 GB of it the
# imports). The time per leaf is about 2.9-4.5 s. The thin covers around γ₁₈₆ ≈ 375.826 and
# γ₁₈₇ ≈ 376.324 fail in every such window with N = 95, 97 and 100 (k = 11, m = 10), so the next
# admissible heights 377 to 379 need other parameters (not searched in this stage).

ZETA_M39_ZEROS = [(Fraction(3679931, 10), "367", "368.45", "368.4"),
                  (Fraction(3689679, 10), "368.4", "369.5", "369.45"),
                  (Fraction(3700503, 10), "369.45", "372.2", "372.15"),
                  (Fraction(3730614, 10), "372.15", "373.4", "373.35"),
                  (Fraction(3738644, 10), "373.35", "375.05", "375")]
M39_GAMMAS = dict(zeta=[367.9935754817403, 368.96843809573437, 370.050919212106, 373.06192837211285,
                        373.86487391090856])
M39_FIRST = dict(zeta=181)
M39_CHUNK_CAP = 1
M39_WIN_CUTS = (70, 100, 125, 145, 160, 170)
M39_MARGINS = {j: Fraction(1, 1000) for j in range(181, 186)}
ZETA_M39_CFG = _chain_cfg(dict(N=97, K=8, m=10, k=11), ZETA_M39_ZEROS, M39_GAMMAS["zeta"], 181,
                          margins=M39_MARGINS)


def _m39(kind, which):
    return lambda: emit_m2_rect(kind, which, ZETA_M39_CFG, "M39", "septentricies",
                                which[0].upper() + which[1:], chunk_cap=M39_CHUNK_CAP)


def _m39_files():
    out = [("M39ZetaData", (lambda: (emit_m2_data("zeta", ZETA_M39_CFG, "M39", "septentricies"), 0, None)))]
    for i in range(len(ZETA_M39_ZEROS)):
        j = M39_FIRST["zeta"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M39Zeta{w[0].upper() + w[1:]}", _m39("zeta", w)))
    return out


M39_HEAD = """import RiemannLab.Cert.M37
{imports}

/-!
# Track 2 septentricies: `N(375) = 185` for `ζ` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `riemannZeta_zeros_im_le_375`: the zeros of `ζ` with `0 < Im s ≤ 375` are exactly
  one hundred and eighty-five points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window
  `(w, w + 10^-3)` (`zetaWin375`), all simple; `riemannZeta_zeros_im_le_375_ncard`: `N(375) = 185`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `367` this is `riemannZeta_zeros_im_le_367`. Above it the chain of
`Cert/M37` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M39*.lean` (Euler–Maclaurin `N = 97`, `exp` scaling `2^-11`, `exp` degree `10`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m39_theorem():
    prev_lows = ([14134, 21022, 25010] + [z[0] for z in ZETA_M4_ZEROS]
                 + [z[0] for z in ZETA_M5_ZEROS] + [z[0] for z in ZETA_M6_ZEROS]
                 + [z[0] for z in ZETA_M8_ZEROS] + [z[0] for z in ZETA_M9_ZEROS]
                 + [z[0] for z in ZETA_M10_ZEROS] + [z[0] for z in ZETA_M12_ZEROS]
                 + [z[0] for z in ZETA_M13_ZEROS] + [z[0] for z in ZETA_M15_ZEROS]
                 + [z[0] for z in ZETA_M17_ZEROS] + [z[0] for z in ZETA_M19_ZEROS]
                 + [z[0] for z in ZETA_M21_ZEROS] + [z[0] for z in ZETA_M23_ZEROS]
                 + [z[0] for z in ZETA_M25_ZEROS] + [z[0] for z in ZETA_M27_ZEROS]
                 + [z[0] for z in ZETA_M29_ZEROS] + [z[0] for z in ZETA_M31_ZEROS]
                 + [z[0] for z in ZETA_M33_ZEROS] + [z[0] for z in ZETA_M35_ZEROS]
                 + [z[0] for z in ZETA_M37_ZEROS])
    return _chain_theorem_split("zeta", "M39Zeta", "riemannZeta_zeros_im_le_367", prev_lows,
                                ZETA_M39_ZEROS, "367", 181, "zetaWin375", "riemannZeta_zeros_im_le_375",
                                "zetaWin367", "zetaChain375", rec_depth=2048, win_cuts=M39_WIN_CUTS,
                                gap_cuts=M39_WIN_CUTS)


def emit_m39_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M39_FILES if "Data" not in name and name != "M39"]
    src = M39_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m39_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M39_FILES = _m39_files()
M39_FILES.append(("M39", emit_m39_main))


# ---------------------------------------------------------------- M40 = Track 2 octotricies (N(T) for χ₋₄ above 147)
#
# The χ₋₄ chain of M38 continued from `LFunction_chi4_zeros_im_le_147` (two more zeros, heights
# 147 to 150; the first big rectangle starts at 147 inside the gap 146.52 < y < 147.93, inside the
# last M38 rectangle [145.9, 147.05]; γ₈₆ ≈ 150.296 lies above 150.05). Consecutive big rectangles
# overlap by 0.05, each chain height lies strictly between two consecutive zeros; 150 is at least
# 0.2 from γ₈₅ ≈ 149.188 and γ₈₆ (zeros in (147, 155]: 147.935, 149.188, 150.296, 151.962,
# 153.700, 154.576). Zeros from mpmath `findroot` on `L(1/2 + it, χ₋₄)`. The rectangle ends are the
# ones with the fewest leaves (both rectangles together) on the grid 0.05 (ties: the lower ends).
# As in M38 each thin rectangle spans its whole window (M40_MARGINS), and each window is the one
# with the fewest leaves among the windows of width 10^-3 with lower end on the grid 10^-4 and the
# zero at least 2.5·10^-4 from either end. Euler–Maclaurin with N = 76 (with N = 75 the φ-series
# bound fails at the top 150.05 of the last big rectangle), `exp` scaling 2^-10 (2^-9 fails the
# covers of both big rectangles) with `exp` Taylor degree m = 9 (m = 8 fails the thin covers
# around γ₈₄ and γ₈₅ in every such window) and φ order mphi = 4 (mphi = 3 fails the same thin
# covers in every such window); these are the smallest values the generator accepts. The chain theorem is
# `_chain_theorem_split`; the leaf checks are grouped in chunks of M40_CHUNK_CAP = 1 leaf, as in
# M38. 254 leaves in 4 certificates, about 32 min of kernel time summed (30.8 min certificates,
# 0.4 min data, 1.1 min `Cert/M40`), built one file at a time, about 34 min wall time; peak resident
# size at most 9.70 GB per module (`M40Chi4Thin85`, 76 leaves). The time per leaf is about 4.6-9.0 s.

CHI4_M40_ZEROS = [(Fraction(1479339, 10), "147", "148.2", "148.15"),
                  (Fraction(1491878, 10), "148.15", "150.05", "150")]
M40_GAMMAS = dict(chi4=[147.93453081218092, 149.18845771730253])
M40_FIRST = dict(chi4=84)
M40_CHUNK_CAP = 1
M40_MARGINS = {j: Fraction(1, 1000) for j in range(84, 86)}
CHI4_M40_CFG = _chain_cfg(dict(N=76, K=8, m=9, k=10, mphi=4), CHI4_M40_ZEROS, M40_GAMMAS["chi4"], 84,
                          margins=M40_MARGINS)


def _m40(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M40_CFG, "M40", "octotricies",
                                which[0].upper() + which[1:], chunk_cap=M40_CHUNK_CAP)


def _m40_files():
    out = [("M40Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M40_CFG, "M40", "octotricies"), 0, None)))]
    for i in range(len(CHI4_M40_ZEROS)):
        j = M40_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M40Chi4{w[0].upper() + w[1:]}", _m40("chi4", w)))
    return out


M40_HEAD = """import RiemannLab.Cert.M38
{imports}

/-!
# Track 2 octotricies: `N(150) = 85` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_150`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 150` are exactly
  eighty-five points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win150`), all simple; `LFunction_chi4_zeros_im_le_150_ncard`: `N(150) = 85`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `147` this is `LFunction_chi4_zeros_im_le_147`. Above it the chain of
`Cert/M38` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M40*.lean` (Euler–Maclaurin `N = 76`, `exp` scaling `2^-10`, `exp` degree `9`, `φ` order `4`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m40_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS]
                 + [z[0] for z in CHI4_M16_ZEROS] + [z[0] for z in CHI4_M18_ZEROS]
                 + [z[0] for z in CHI4_M20_ZEROS] + [z[0] for z in CHI4_M22_ZEROS]
                 + [z[0] for z in CHI4_M24_ZEROS] + [z[0] for z in CHI4_M26_ZEROS]
                 + [z[0] for z in CHI4_M28_ZEROS] + [z[0] for z in CHI4_M30_ZEROS]
                 + [z[0] for z in CHI4_M32_ZEROS] + [z[0] for z in CHI4_M34_ZEROS]
                 + [z[0] for z in CHI4_M36_ZEROS] + [z[0] for z in CHI4_M38_ZEROS])
    return _chain_theorem_split("chi4", "M40Chi4", "LFunction_chi4_zeros_im_le_147", prev_lows,
                                CHI4_M40_ZEROS, "147", 84, "chi4Win150", "LFunction_chi4_zeros_im_le_150",
                                "chi4Win147", "chi4Chain150", rec_depth=2048)


def emit_m40_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M40_FILES if "Data" not in name and name != "M40"]
    src = M40_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m40_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M40_FILES = _m40_files()
M40_FILES.append(("M40", emit_m40_main))


# ---------------------------------------------------------------- M41 = Track 2 novotricies (N(T) for χ₋₄ above 150)
#
# The χ₋₄ chain of M40 continued from `LFunction_chi4_zeros_im_le_150` (two more zeros, heights
# 150 to 153; the first big rectangle starts at 150 inside the gap 149.19 < y < 150.30, inside the
# last M40 rectangle [148.15, 150.05]; γ₈₈ ≈ 153.700 lies above 153.05). Consecutive big rectangles
# overlap by 0.05, each chain height lies strictly between two consecutive zeros; 153 is at least
# 0.6 from γ₈₇ ≈ 151.962 and γ₈₈ (zeros in (150, 154]: 150.296, 151.962, 153.700). Zeros from
# mpmath `findroot` on `L(1/2 + it, χ₋₄)`. The rectangle ends are the
# ones with the fewest leaves (both rectangles together) on the grid 0.05 (ties: the lower ends).
# As in M38 each thin rectangle spans its whole window (M41_MARGINS), and each window is the one
# with the fewest leaves among the windows of width 10^-3 with lower end on the grid 10^-4 and the
# zero at least 2.5·10^-4 from either end (ties: the lower ends). Euler–Maclaurin with N = 77 (with
# N = 76 the φ-series bound fails at the top 153.05 of the last big rectangle), `exp` scaling 2^-10
# (2^-9 fails the covers of both big rectangles) with `exp` Taylor degree m = 9 (m = 8 fails the
# thin covers around γ₈₆ and γ₈₇ in every such window) and φ order mphi = 4 (mphi = 3 fails the
# thin cover around γ₈₆ in every such window); these are the smallest values the generator accepts.
# The chain theorem is `_chain_theorem_split`; the leaf checks are grouped in chunks of
# M41_CHUNK_CAP = 1 leaf, as in M38. 223 leaves in 4 certificates, about 27 min of kernel time summed
# (25.2 min certificates, 0.4 min data, 1.5 min `Cert/M41`), built one file at a time, about 28 min wall
# time; peak resident size at most 9.69 GB per module (`M41Chi4Big86`, 42 leaves). The time per leaf is
# about 5.7-7.9 s.

CHI4_M41_ZEROS = [(Fraction(1502958, 10), "150", "150.9", "150.85"),
                  (Fraction(1519615, 10), "150.85", "153.05", "153")]
M41_GAMMAS = dict(chi4=[150.29635900154312, 151.9619876704837])
M41_FIRST = dict(chi4=86)
M41_CHUNK_CAP = 1
M41_MARGINS = {j: Fraction(1, 1000) for j in range(86, 88)}
CHI4_M41_CFG = _chain_cfg(dict(N=77, K=8, m=9, k=10, mphi=4), CHI4_M41_ZEROS, M41_GAMMAS["chi4"], 86,
                          margins=M41_MARGINS)


def _m41(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M41_CFG, "M41", "novotricies",
                                which[0].upper() + which[1:], chunk_cap=M41_CHUNK_CAP)


def _m41_files():
    out = [("M41Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M41_CFG, "M41", "novotricies"), 0, None)))]
    for i in range(len(CHI4_M41_ZEROS)):
        j = M41_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M41Chi4{w[0].upper() + w[1:]}", _m41("chi4", w)))
    return out


M41_HEAD = """import RiemannLab.Cert.M40
{imports}

/-!
# Track 2 novotricies: `N(153) = 87` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_153`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 153` are exactly
  eighty-seven points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win153`), all simple; `LFunction_chi4_zeros_im_le_153_ncard`: `N(153) = 87`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `150` this is `LFunction_chi4_zeros_im_le_150`. Above it the chain of
`Cert/M40` continues: one big rectangle `[0, 1] × [y₀, y₁]` per further zero (label sum `8`),
each with a thin rectangle in the window, consecutive big rectangles overlapping; `big_thin_zero`
locates each zero, `extend_zero_set` extends the zero set by one point per rectangle. Certificates
in `Cert/M41*.lean` (Euler–Maclaurin `N = 77`, `exp` scaling `2^-10`, `exp` degree `9`, `φ` order `4`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m41_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS]
                 + [z[0] for z in CHI4_M16_ZEROS] + [z[0] for z in CHI4_M18_ZEROS]
                 + [z[0] for z in CHI4_M20_ZEROS] + [z[0] for z in CHI4_M22_ZEROS]
                 + [z[0] for z in CHI4_M24_ZEROS] + [z[0] for z in CHI4_M26_ZEROS]
                 + [z[0] for z in CHI4_M28_ZEROS] + [z[0] for z in CHI4_M30_ZEROS]
                 + [z[0] for z in CHI4_M32_ZEROS] + [z[0] for z in CHI4_M34_ZEROS]
                 + [z[0] for z in CHI4_M36_ZEROS] + [z[0] for z in CHI4_M38_ZEROS]
                 + [z[0] for z in CHI4_M40_ZEROS])
    return _chain_theorem_split("chi4", "M41Chi4", "LFunction_chi4_zeros_im_le_150", prev_lows,
                                CHI4_M41_ZEROS, "150", 86, "chi4Win153", "LFunction_chi4_zeros_im_le_153",
                                "chi4Win150", "chi4Chain153", rec_depth=2048)


def emit_m41_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M41_FILES if "Data" not in name and name != "M41"]
    src = M41_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m41_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M41_FILES = _m41_files()
M41_FILES.append(("M41", emit_m41_main))


# ---------------------------------------------------------------- M42 = Track 2 quadragies (N(T) for χ₋₄ above 153)
#
# The χ₋₄ chain of M41 continued from `LFunction_chi4_zeros_im_le_153` (one more zero, heights
# 153 to 154; the big rectangle starts at 152.95 inside the gap 151.97 < y < 153.69, inside the
# last M41 rectangle [150.85, 153.05]; γ₈₉ ≈ 154.575 lies above 154.05). The chain height 154 lies
# strictly between two consecutive zeros, at least 0.3 from γ₈₈ ≈ 153.700 and 0.5 from γ₈₉ (zeros in
# (153, 156]: 153.700, 154.575, 155.650). Zeros from mpmath `findroot` on `L(1/2 + it, χ₋₄)`. The
# rectangle ends are the ones with the fewest leaves on the grid 0.05 (lower end in [152, 153],
# upper end in [154.05, 154.5]; ties: the lower ends). As in M38 the thin rectangle spans its whole
# window (M42_MARGINS), and the window is the one with the fewest leaves among the windows of width
# 10^-3 with lower end on the grid 10^-4 and the zero at least 2.5·10^-4 from either end (ties: the
# lower ends). Euler–Maclaurin with N = 78 (with N = 77 the φ-series bound fails at the top 154.05
# of the big rectangle), `exp` scaling 2^-10 (2^-9 fails the cover of the big rectangle) with `exp`
# Taylor degree m = 9 (m = 8 fails the thin cover around γ₈₈ in every such window) and φ order
# mphi = 4 (mphi = 3 fails the thin cover around γ₈₈ in every such window); these are the smallest
# values the generator accepts. The chain theorem is `_chain_theorem_split`; the leaf checks are
# grouped in chunks of M42_CHUNK_CAP = 1 leaf, as in M38. 120 leaves in 2 certificates, about
# 16 min of kernel time summed (14.1 min certificates, 0.4 min data, 1.2 min `Cert/M42`), built one file at
# a time, about 16 min wall time; peak resident size at most 9.74 GB per module (`M42Chi4Big88`, 45 leaves).
# The time per leaf is about 6.0-8.7 s. Height 155 (γ₈₉ ≈ 154.575, a second rectangle) was not attempted.

CHI4_M42_ZEROS = [(153699, "152.95", "154.05", "154")]
M42_GAMMAS = dict(chi4=[153.69961262351526])
M42_FIRST = dict(chi4=88)
M42_CHUNK_CAP = 1
M42_MARGINS = {88: Fraction(1, 1000)}
CHI4_M42_CFG = _chain_cfg(dict(N=78, K=8, m=9, k=10, mphi=4), CHI4_M42_ZEROS, M42_GAMMAS["chi4"], 88,
                          margins=M42_MARGINS)


def _m42(kind, which):
    return lambda: emit_m2_rect(kind, which, CHI4_M42_CFG, "M42", "quadragies",
                                which[0].upper() + which[1:], chunk_cap=M42_CHUNK_CAP)


def _m42_files():
    out = [("M42Chi4Data", (lambda: (emit_m2_data("chi4", CHI4_M42_CFG, "M42", "quadragies"), 0, None)))]
    for i in range(len(CHI4_M42_ZEROS)):
        j = M42_FIRST["chi4"] + i
        for w in (f"big{j}", f"thin{j}"):
            out.append((f"M42Chi4{w[0].upper() + w[1:]}", _m42("chi4", w)))
    return out


M42_HEAD = """import RiemannLab.Cert.M41
{imports}

/-!
# Track 2 quadragies: `N(154) = 88` for `L(·, χ₋₄)` (Step 4)

**Generated by `python -m riemann_lab.lean_cert`; do not edit.**

* `LFunction_chi4_zeros_im_le_154`: the zeros of `L(·, χ₋₄)` with `0 < Im s ≤ 154` are exactly
  eighty-eight points `1/2 + iγⱼ`, `γ` strictly increasing, each in its window `(w, w + 10^-3)`
  (`chi4Win154`), all simple; `LFunction_chi4_zeros_im_le_154_ncard`: `N(154) = 88`.

These are certified finite zero counts; they say nothing about zeros above this height.

**Route.** Up to height `153` this is `LFunction_chi4_zeros_im_le_153`. Above it the chain of
`Cert/M41` continues: one big rectangle `[0, 1] × [y₀, y₁]` for the further zero (label sum `8`),
with a thin rectangle in the window, the big rectangle overlapping the last one of `Cert/M41`;
`big_thin_zero` locates the zero, `extend_zero_set` extends the zero set by one point. Certificates
in `Cert/M42*.lean` (Euler–Maclaurin `N = 78`, `exp` scaling `2^-10`, `exp` degree `9`, `φ` order `4`).

**Proved here (no `sorry`).**
-/

namespace RiemannLab.Cert

open Complex Set RiemannLab.Arg DirichletCharacter RiemannLab.EM
"""


def _m42_theorem():
    prev_lows = ([6020, 10243, 12988] + [z[0] for z in CHI4_M4_ZEROS]
                 + [z[0] for z in CHI4_M5_ZEROS] + [z[0] for z in CHI4_M7_ZEROS]
                 + [z[0] for z in CHI4_M11_ZEROS] + [z[0] for z in CHI4_M14_ZEROS]
                 + [z[0] for z in CHI4_M16_ZEROS] + [z[0] for z in CHI4_M18_ZEROS]
                 + [z[0] for z in CHI4_M20_ZEROS] + [z[0] for z in CHI4_M22_ZEROS]
                 + [z[0] for z in CHI4_M24_ZEROS] + [z[0] for z in CHI4_M26_ZEROS]
                 + [z[0] for z in CHI4_M28_ZEROS] + [z[0] for z in CHI4_M30_ZEROS]
                 + [z[0] for z in CHI4_M32_ZEROS] + [z[0] for z in CHI4_M34_ZEROS]
                 + [z[0] for z in CHI4_M36_ZEROS] + [z[0] for z in CHI4_M38_ZEROS]
                 + [z[0] for z in CHI4_M40_ZEROS] + [z[0] for z in CHI4_M41_ZEROS])
    return _chain_theorem_split("chi4", "M42Chi4", "LFunction_chi4_zeros_im_le_153", prev_lows,
                                CHI4_M42_ZEROS, "153", 88, "chi4Win154", "LFunction_chi4_zeros_im_le_154",
                                "chi4Win153", "chi4Chain154", rec_depth=2048)


def emit_m42_main():
    imps = [f"import RiemannLab.Cert.{name}" for name, _ in M42_FILES if "Data" not in name and name != "M42"]
    src = M42_HEAD.replace("{imports}", "\n".join(imps))
    src += "\n" + _m42_theorem() + "\n\nend RiemannLab.Cert\n"
    return src, 0, None


M42_FILES = _m42_files()
M42_FILES.append(("M42", emit_m42_main))


def main():
    files = ((("ZetaCover", emit_zeta), ("LChi4Cover", emit_chi4)) + tuple(M2_FILES) + tuple(M3_FILES)
             + tuple(M4_FILES) + tuple(M5_FILES) + tuple(M6_FILES) + tuple(M7_FILES)
             + tuple(M8_FILES) + tuple(M9_FILES) + tuple(M10_FILES) + tuple(M11_FILES)
             + tuple(M12_FILES) + tuple(M13_FILES) + tuple(M14_FILES) + tuple(M15_FILES)
             + tuple(M16_FILES) + tuple(M17_FILES) + tuple(M18_FILES) + tuple(M19_FILES)
             + tuple(M20_FILES) + tuple(M21_FILES) + tuple(M22_FILES) + tuple(M23_FILES)
             + tuple(M24_FILES) + tuple(M25_FILES) + tuple(M26_FILES) + tuple(M27_FILES)
             + tuple(M28_FILES) + tuple(M29_FILES) + tuple(M30_FILES) + tuple(M31_FILES)
             + tuple(M32_FILES) + tuple(M33_FILES) + tuple(M34_FILES) + tuple(M35_FILES) + tuple(M36_FILES)
             + tuple(M37_FILES) + tuple(M38_FILES) + tuple(M39_FILES) + tuple(M40_FILES)
             + tuple(M41_FILES) + tuple(M42_FILES))
    for name, fn in files:
        src, n, _ = fn()
        (LEAN_DIR / f"{name}.lean").write_text(src)
        print(f"wrote {name}.lean: {n} leaves")


if __name__ == "__main__":
    main()
