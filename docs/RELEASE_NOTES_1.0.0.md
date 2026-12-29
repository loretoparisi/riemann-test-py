# Release notes: 1.0.0

First numbered release of the Python package `riemann_lab` together with the Lean 4 project in [`lean/`](../lean/).

**Nothing in this repository proves RH or GRH.** The equivalences below restate GRH; they do not decide it.
The zero counts are finite: they say nothing above the stated heights.

## Proved in Lean

With no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. Below, χ is a primitive
Dirichlet character with χ ≠ 1, unless stated otherwise.

- **Norm identity**, for every χ and 1 < α < 2: `combined_norm_identity_unconditional`.
- **Finite norms:** GRH(χ) ⟺ the norms of M_χ are finite for every α ∈ (3/4, 1) (`grh_iff_finite_norm`). The same
  statement for ζ and RH: `riemannHypothesis_iff_finite_norm_zeta`.
- **Tower tail:** GRH(χ) ⟺ the tail of the Majorana tower has the stated rate at one α ∈ (3/4, 1]
  (`grh_iff_tower_tail`). `tail_exponent_eq_theta` gives the exact exponent when L(s, χ) has a zero in the
  critical strip, 3/4 < α < 1 and Θ_χ < 2α − 1.
- **Pick positivity:** GRH(χ) ⟺ `PickHypF` ∧ `FinAE` (`grh_iff_pickHypF_finAE`). `FinAE` is a hypothesis here, not a
  theorem.
- **Zero-free regions:** the classical region for every χ ≠ 1 (`zeroFreeRegion_holds`), and one with explicit
  constants for ζ (`riemannZeta_zeroFree_explicit`).
- **Certified zero counts:** ζ has exactly 185 zeros with 0 < Im s ≤ 375 (`riemannZeta_zeros_im_le_375`), and
  L(s, χ₋₄) has exactly 87 with 0 < Im s ≤ 153 (`LFunction_chi4_zeros_im_le_153`). All are simple and on Re s = 1/2.

The complete list is in [`lean/Audit.lean`](../lean/Audit.lean).

## Numerical results

Floating-point experiments and finite interval-arithmetic checks are described in [`TESTS.md`](TESTS.md), with raw
output in [`../results/`](../results/). They are evidence, not proofs.

## Reproducing

```bash
pip install -r requirements-tested.txt
pip install --no-deps -e .
pytest -q
python -m riemann_lab lean    # Lean build, axiom audit and numerical cross-checks; needs elan
```

- `requirements-tested.txt` records the exact Python packages the tests were run with, on Python 3.13.
  `pyproject.toml` keeps open version ranges.
- Lean and Mathlib are pinned to v4.36.0 by `lean/lean-toolchain` and `lean/lakefile.toml`.
- Each certificate module can need about 10 GB of memory. On a 16 GB machine, build them one at a time, as
  [`lean.yml`](../.github/workflows/lean.yml) does.

## Citing

See [`CITATION.cff`](../CITATION.cff). The accompanying paper is
[`paper/combined_norm.pdf`](paper/combined_norm.pdf).
