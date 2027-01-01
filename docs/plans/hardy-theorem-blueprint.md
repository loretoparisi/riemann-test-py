# Blueprint: Hardy's theorem in Lean (infinitely many zeros of ζ on Re s = 1/2)

**Status (2027-01-01 11:35 Rome): complete, 0 sorry; `RiemannLab.hardy_theorem` depends only on propext, Classical.choice, Quot.sound.**

Branch `box/hardy-theorem`. Shared definitions: `lean/RiemannLab/Hardy/Defs.lean` (do not edit).

Numerical check (mpmath, 30 digits): (1/2π)∫Λ(1/2+it)e^{φt}dt = e^{iφ/2}θ(e^{2iφ}) − 2cos(φ/2)
at φ = 0, 0.3, 0.6 (values −0.913565…, −0.996659…, −1.504813…), where θ(x) = Σ_{n∈ℤ} e^{−πn²x}.

| File | Agent | Statement (inputs passed as hypotheses, so the pieces are independent) |
|---|---|---|
| `Hardy/Decay.lean` | A | `hardyDecay : HardyDecay` |
| `Hardy/ImagAxis.lean` | B | `hardyPhi_zero_imag (hdec : HardyDecay) (u : ℝ) : hardyPhi 0 (I * u) = hardyG (I * u)` |
| `Hardy/Strip.lean` | C | `hasDerivAt_hardyPhi`, `iteratedDeriv_hardyPhi`, `hardyPhi_eq_hardyG` (identity theorem) |
| `Hardy/ThetaCusp.lean` | D | `differentiableOn_hardyGTheta`, `differentiableOn_hardyG`, `tendsto_iteratedDeriv_hardyGTheta_cusp` |
| `Hardy/Main.lean` | F | `hardy_of_inputs` (moment / one-sided sign argument) |
| `Hardy.lean` | assembly | `hardy_theorem : ∀ T, ∃ t > T, ζ(1/2+it) = 0` |

Proof outline: see the module docstring of `Defs.lean`.
