# Step 5, spectral round (1 Jan 2027): three candidate families, all negative

Bounded search for an unconditional positivity input for `PickHypF` / one-sided Landau for L(s, χ₋₄),
outside the families already closed (Landau one-sided A/B/E, determinant, counterterm energy A1–A5,
Euler-product E1–E3, FDG, Gram cutoff, Euler-product sign). Each candidate was tested on χ₋₄, on a
planted off-line zero and on the Davenport–Heilbronn (DH) control. Numbers are uncertified floats.

| Candidate | Note | Verdict |
|---|---|---|
| S1 Maass–Selberg / Eisenstein spectral positivity (PSL2(Z[i])) | `maass_selberg.md` | BLIND in 1/2 < Re s < 1; as a whole equivalent to the zero-free half-plane Re s ≥ 1 (Sarnak) |
| S2 family positivity (Hecke Grössencharacters of Q(i), twists mod q) | `family.md` | density-only; BLIND for one member; support gap meets only at β0 = 1 (O6) |
| S3 lattice moduli (Epstein zeta / E(τ, s) near τ = i) | `epstein.md` | BLIND (C1–C3); C4 numerically indicated FALSE |

Common mechanism: every positivity controls only Re s ≥ 1 (spectral unitarity) or an average over a
family, and DH or a planted family satisfies it. This is obstruction O6 again. Not progress on
`PickHypF`, `ZeroFreeRe` or GRH. No PR.

Tests: `tests/test_step5_spectral_{maass_selberg,family,epstein}.py` (16 + 15 + 11 passed; logs
`/workspace/claude-loop/logs/spectral-s{1,2,3}-pytest.log`).
