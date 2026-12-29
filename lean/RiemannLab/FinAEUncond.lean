import RiemannLab.FinAE.J1
import RiemannLab.FinAE.J2
import RiemannLab.FinAE.J3Alt
import RiemannLab.FinAE.LocalInv
import RiemannLab.FinAE.LWindow
import RiemannLab.FinAE.HBound
import RiemannLab.FinAE.SumLemma
import RiemannLab.FinAE.Assembly
import RiemannLab.CountertermPickF

/-!
# `FinAE` holds unconditionally; GRH ⇔ `PickHypF`

`finAE_of_ne_one`: for every Dirichlet character `χ ≠ 1` (primitive or not), `𝓒ᴱ(α) < ∞` for
almost every `α ∈ (3/4, 1)`. The proof (`docs/track3/finae_proof_plan.md`) uses only polynomial
growth of `L` on `Re s > 0`, a local Jensen / Borel–Carathéodory lower bound for `|L|` on unit
windows (`RiemannLab/FinAE/`), the `Γ` decay, and Borel–Cantelli. It does not use GRH, the
functional equation, Hadamard products or `N(T)`.

Consequently the second hypothesis of `grh_iff_pickHypF_finAE` is removed:
`grh_iff_pickHypF : GRH χ ↔ PickHypF χ` (and `grh_iff_finPropHypE`) for primitive `χ ≠ 1`.
This is a **reformulation** of GRH with a single named hypothesis, not a proof of GRH:
`PickHypF` is not proved.
-/

namespace RiemannLab

open FinAEI

variable {N : ℕ} [NeZero N]

/-- **`FinAE` is unconditional**: for `χ ≠ 1`, `𝓒ᴱ(α) < ∞` for almost every `α ∈ (3/4, 1)`. -/
theorem finAE_of_ne_one (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) : FinAE χ :=
  finAE_of χ (hBound χ) sumLemma (lBoundAt_of (localInvBound_of j1 j2 j3') χ hχ)

/-- **GRH ⇔ the midpoint-guarded Pick hypothesis** (primitive nontrivial `χ`). A reformulation of
GRH with one named hypothesis; `PickHypF` itself is not proved. -/
theorem grh_iff_pickHypF (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    GRH χ ↔ PickHypF χ := by
  rw [grh_iff_pickHypF_finAE χ hprim hχ]
  exact ⟨fun h => h.1, fun h => ⟨h, finAE_of_ne_one χ hχ⟩⟩

/-- **GRH ⇔ `FinPropHypE`** (primitive nontrivial `χ`): the endpoint-guarded variant, also a
reformulation (it reduces to `grh_iff_countertermE_lt_top`). -/
theorem grh_iff_finPropHypE (χ : DirichletCharacter ℂ N) (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) :
    GRH χ ↔ FinPropHypE χ := by
  rw [grh_iff_finPropHypE_finAE χ hprim hχ]
  exact ⟨fun h => h.1, fun h => ⟨h, finAE_of_ne_one χ hχ⟩⟩

end RiemannLab
