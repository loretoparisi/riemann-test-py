"""Step 5, candidate S2: family positivity for L(s, chi_{-4}).  Numerical evidence and exact scaling only.

Two families containing L(s, chi_{-4}) (up to harmless factors):

* Hecke angular characters of Q(i): lambda_k((alpha)) = (alpha/|alpha|)^{4k}, k = 0..K.
  L(s, lambda_0) = zeta_{Q(i)}(s) = zeta(s) L(s, chi_{-4}); L(s, lambda_{-k}) = L(s, lambda_k).
  Family size |F| ~ K, analytic conductor c ~ K^2, so |F| ~ c^{1/2} (kappa = 1/2).
* Dirichlet twists chi_{-4} psi, psi mod a prime q.  psi = psi_0 gives L(s, chi_{-4}) times an Euler factor
  at q (same zeros in 0 < Re s < 1).  |F| = q - 1, conductor 4q, so |F| ~ c (kappa = 1).

Prime side, for each member f and length X:
    P_f(X) = sum_{N <= X} a_f(N) N^{-1/2} log(X/N) / log X,
a_f(N) = sum over prime-ideal powers of norm N of lambda(p^m) log Np (or Lambda(n) chi(n)).  The explicit formula
for this Riesz weight gives, per zero rho of L_f, a term of size X^{beta-1/2} / (|rho - 1/2|^2 log X).

Exact facts checked here:
1. Orthogonality: the family average of a_f(N) is supported on N = 1 mod q (twists), or on the Dirichlet kernel of
   the Gaussian-prime angles (Hecke).  The family average is a LINEAR COMBINATION of the individual explicit
   formulas, so it carries no information about one member beyond that member's own explicit formula.
2. Large sieve: sum_f |P_f|^2 <= (|F| + X) sum_N |a(N)|^2 N^{-1}, hence for ONE member |P_{f0}| <= sqrt(X + |F|) log X.
   A planted zero at beta0 contributes ~ X^{beta0 - 1/2} < X^{1/2}: never visible for beta0 < 1.
3. One-level density scaling: with test phi of Fourier support [-nu, nu] (X = c^nu), a planted zero in one member
   shifts the family average by ~ c^{nu (beta0 - 1/2)} / |F|, against an unconditional error ~ c^{nu/2} / |F|
   (the pole / diagonal of the k = 0 or psi_0 member, and the trivial off-diagonal range).  Detection needs
   nu > nu_det = kappa / (beta0 - 1/2); unconditional evaluation needs nu < nu_unc = 2 kappa.  nu_det > nu_unc iff
   beta0 < 1.
"""

from __future__ import annotations

import math

import numpy as np

CHI4 = {0: 0, 1: 1, 2: 0, 3: -1}


# ---------------------------------------------------------------- primes and characters
def primes_upto(n: int) -> np.ndarray:
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for p in range(2, int(n**0.5) + 1):
        if s[p]:
            s[p * p :: p] = False
    return np.nonzero(s)[0]


def von_mangoldt_table(X: int) -> np.ndarray:
    lam = np.zeros(X + 1)
    for p in primes_upto(X):
        pk = p
        lp = math.log(p)
        while pk <= X:
            lam[pk] = lp
            pk *= p
    return lam


def primitive_root(q: int) -> int:
    fac = [int(p) for p in primes_upto(q) if (q - 1) % p == 0]
    for g in range(2, q):
        if all(pow(g, (q - 1) // p, q) != 1 for p in fac):
            return g
    raise ValueError(q)


def characters_mod_prime(q: int) -> np.ndarray:
    """Table chars[j, n mod q] for all q-1 characters mod prime q; j = 0 is principal."""
    g = primitive_root(q)
    dlog = np.zeros(q, dtype=int)
    x = 1
    for e in range(q - 1):
        dlog[x] = e
        x = x * g % q
    tab = np.zeros((q - 1, q), dtype=complex)
    for j in range(q - 1):
        tab[j, 1:] = np.exp(2j * np.pi * j * dlog[1:] / (q - 1))
    return tab


# ---------------------------------------------------------------- twist family chi_{-4} psi, psi mod q
def riesz_weights(X: int) -> np.ndarray:
    n = np.arange(X + 1, dtype=float)
    w = np.zeros(X + 1)
    w[1:] = np.log(X / n[1:]) / math.log(X) / np.sqrt(n[1:])
    return w


def twist_family_prime_sums(q: int, X: int) -> dict:
    """P_psi(X) for every psi mod q (member chi_{-4} psi), plus large-sieve data."""
    lam = von_mangoldt_table(X)
    n = np.arange(X + 1)
    chi = np.array([CHI4[k % 4] for k in range(X + 1)], dtype=float)
    a = lam * chi * riesz_weights(X)  # a(n) n^{-1/2} weight, real
    tab = characters_mod_prime(q)
    P = tab[:, n % q] @ a  # shape (q-1,)
    avg_coeff = tab[:, n % q].mean(axis=0)  # exact orthogonality: 1 on n = 1 mod q, 0 else
    diag = float(a[n % q == 1].sum())
    l2_coeff = float(np.sum(a**2))
    return {
        "P": P,
        "avg": complex(P.mean()),
        "diag": diag,
        "orth_err": float(np.max(np.abs(avg_coeff - (n % q == 1)))),
        "sum_sq": float(np.sum(np.abs(P) ** 2)),
        "ls_bound": (q - 1 + X) * l2_coeff,  # large sieve (Montgomery-Vaughan constant N + Q^2 form, here X + q)
        "single_bound": math.sqrt((q - 1 + X) * l2_coeff),
        "trivial": float(np.sum(np.abs(a))),
    }


# ---------------------------------------------------------------- Hecke family lambda_k of Q(i)
def gaussian_prime_ideals(X: int) -> list[tuple[int, float]]:
    """(norm, angle) for the degree-one / ramified prime ideals of Z[i] with norm <= X, and (p^2, 0) for inert p.

    The angle theta is taken so that lambda_k(p) = exp(4 i k theta) (well defined, since units i^j give i^{4kj} = 1).
    """
    out: list[tuple[int, float]] = []
    for p in primes_upto(X):
        p = int(p)
        if p == 2:
            out.append((2, math.pi / 4))
        elif p % 4 == 1:
            a = next(a for a in range(1, int(p**0.5) + 1) if int(round(math.sqrt(p - a * a))) ** 2 == p - a * a)
            b = int(round(math.sqrt(p - a * a)))
            t = math.atan2(b, a)
            out.append((p, t))
            out.append((p, -t))
        elif p * p <= X:
            out.append((p * p, 0.0))
    return out


def hecke_family_prime_sums(K: int, X: int) -> dict:
    """P_k(X), k = 0..K, for L(s, lambda_k), including prime-ideal powers."""
    norms, angles, logs = [], [], []
    for N, t in gaussian_prime_ideals(X):
        lp = math.log(N)
        Nm, m = N, 1
        while Nm <= X:
            norms.append(Nm)
            angles.append(m * t)
            logs.append(lp)
            Nm *= N
            m += 1
    norms = np.array(norms, dtype=float)
    angles = np.array(angles)
    w = np.array(logs) * np.log(X / norms) / math.log(X) / np.sqrt(norms)
    ks = np.arange(K + 1)
    C = np.cos(4 * np.outer(ks, angles))  # real: the two conjugate ideals pair up
    P = C @ w
    # group coefficients sitting at the same point 4 m theta mod 2 pi (inert primes and powers of 1+i coincide)
    keys = np.round(np.mod(4 * angles, 2 * math.pi) * 1e9).astype(np.int64)
    keys[keys == round(2 * math.pi * 1e9)] = 0
    _, inv = np.unique(keys, return_inverse=True)
    grouped = np.bincount(inv, weights=w)
    l2 = float(np.sum(grouped**2))
    return {
        "P": P,
        "P0": float(P[0]),
        "avg_nontriv": float(P[1:].mean()),
        "sum_sq": float(np.sum(P**2)),
        # distinct points 4 m theta are >= 4/X apart mod 2 pi (|Im(alpha conj(beta))| >= 1), so delta^{-1} <= pi X / 2;
        # Montgomery-Vaughan with |Re S| <= |S| gives the (K + 1 + pi X) form below (safe)
        "ls_bound": (K + 1 + math.pi * X) * l2,
        "single_bound": math.sqrt((K + 1 + math.pi * X) * l2),
    }


# ---------------------------------------------------------------- planted zero
def planted_amplitude(X: float, beta0: float, gamma0: float) -> float:
    """Riesz-weight explicit-formula size of one off-line zero quartet term: |X^{rho0-1/2}/(rho0-1/2)^2| / log X."""
    z = complex(beta0 - 0.5, gamma0)
    return X ** (beta0 - 0.5) / abs(z) ** 2 / math.log(X)


def fejer_phi(z: complex, nu: float) -> complex:
    """phi(z) = (sin(pi nu z)/(pi nu z))^2; phi_hat = (1/nu)(1 - |u|/nu)_+ supported in [-nu, nu]."""
    if z == 0:
        return 1.0 + 0j
    w = math.pi * nu * z
    s = np.sin(w) / w
    return complex(s * s)


def one_level_shift(beta0: float, gamma0: float, logc: float, nu: float) -> float:
    """Change of D(f0, phi) = sum_rho phi(gamma log c / 2 pi) when the on-line pair 1/2 +- i gamma0 (doubled)
    is replaced by the quartet beta0 +- i gamma0, 1 - beta0 +- i gamma0.  gamma_rho = gamma0 - i (beta0 - 1/2)."""
    x0 = gamma0 * logc / (2 * math.pi)
    y0 = (beta0 - 0.5) * logc / (2 * math.pi)
    return 4 * fejer_phi(complex(x0, -y0), nu).real - 4 * fejer_phi(complex(x0, 0), nu).real


def nu_thresholds(beta0: float, kappa: float) -> tuple[float, float]:
    """(nu_det, nu_unc) for a family with |F| ~ c^kappa."""
    return kappa / (beta0 - 0.5), 2 * kappa


def detection_ratio(beta0: float, gamma0: float, c: float, F: float, nu: float) -> float:
    """|one-level shift| / |F|, divided by the unconditional error scale c^{nu/2} / |F| (log factors dropped)."""
    shift = abs(one_level_shift(beta0, gamma0, math.log(c), nu))
    return (shift / F) / (c ** (nu / 2) / F)


def montgomery_density_floor(sigma: float, qT: float, c: float = 3.0) -> float:
    """Shape of a density bound (qT)^{c(1-sigma)/(2-sigma)} log(qT): >= 1 for every sigma < 1, qT >= e."""
    return qT ** (c * (1 - sigma) / (2 - sigma)) * math.log(qT)
