import RiemannLab.Arg.Basic
import RiemannLab.Arg.Winding

/-!
# Labelled boundary certificates for rectangles (Step 4, Track 2, PR 4; §2.4)

A `RectCert` is the data of a rectangle `[x₀, x₁] × [y₀, y₁]` (rational corners), breakpoints
on each of the four edges, and one direction label per piece. The vertex list (`tour`) walks
`∂R` counterclockwise, starting at the lower left corner:

`(x₀,y₀), bot…, (x₁,y₀), right…, (x₁,y₁), top…, (x₀,y₁), left…` (then back to `(x₀,y₀)`),

where `bot` are x-coordinates on the bottom edge (intended `x₀ → x₁`), `right` y-coordinates on
the right edge (`y₀ → y₁`), `top` x-coordinates on the top edge (`x₁ → x₀`), `left`
y-coordinates on the left edge (`y₁ → y₀`). Piece `k` is the segment `vtx k → vtx (k+1)`
(indices mod `n = tour.length`) with label `lab k = labels[k]`.

No ordering or range condition on the breakpoints is needed for soundness: interval integrals
are oriented (so the edge integrals split as `Σ ∫_{a_k}^{a_{k+1}}` for any chain from the start to
the end corner), and every boundary point lies on some piece by a discrete intermediate value
argument (`exists_piece_of_mem_rectBoundary`). The generator should still emit monotone
breakpoints inside the edges, since the analytic hypotheses are checked on the segments.

Main result: `rectBdryInt_logDeriv_of_cert`:
`∮_{∂R} f'/f = (π/4) i · cyclicStepSum labels`, from `PieceOK` on every piece.

**Status.** All proved.
-/

namespace RiemannLab.Arg

open Complex Set
open scoped Interval Real

/-- A labelled boundary certificate for the rectangle `[x₀, x₁] × [y₀, y₁]`. -/
structure RectCert where
  x₀ : ℚ
  x₁ : ℚ
  y₀ : ℚ
  y₁ : ℚ
  /-- interior breakpoints (x-coordinates) of the bottom edge, from `x₀` to `x₁` -/
  bot : List ℚ
  /-- interior breakpoints (y-coordinates) of the right edge, from `y₀` to `y₁` -/
  right : List ℚ
  /-- interior breakpoints (x-coordinates) of the top edge, from `x₁` to `x₀` -/
  top : List ℚ
  /-- interior breakpoints (y-coordinates) of the left edge, from `y₁` to `y₀` -/
  left : List ℚ
  /-- one direction label per piece, `labels.length = tour.length` -/
  labels : List ℕ
  deriving Repr

namespace RectCert

variable (c : RectCert)

/-- The cyclic vertex list, counterclockwise from the lower left corner. -/
def tour : List (ℚ × ℚ) :=
  ((c.x₀, c.y₀) :: c.bot.map (fun x => (x, c.y₀))) ++
    ((c.x₁, c.y₀) :: c.right.map (fun y => (c.x₁, y))) ++
    ((c.x₁, c.y₁) :: c.top.map (fun x => (x, c.y₁))) ++
    ((c.x₀, c.y₁) :: c.left.map (fun y => (c.x₀, y)))

/-- Number of pieces (= number of vertices). -/
def n : ℕ := c.tour.length

/-- Well-formedness, a `Bool` for `decide`: corners in order, one label per piece. -/
def wf : Bool :=
  decide (c.x₀ ≤ c.x₁) && decide (c.y₀ ≤ c.y₁) && (c.labels.length == c.tour.length)

/-- A rational point as a complex number. -/
noncomputable def toC (q : ℚ × ℚ) : ℂ := ⟨(q.1 : ℝ), (q.2 : ℝ)⟩

/-- Vertex `k` (cyclic). -/
noncomputable def vtx (k : ℕ) : ℂ := toC (c.tour.getD (k % c.n) (0, 0))

/-- Label of piece `k` (cyclic). -/
def lab (k : ℕ) : ℕ := c.labels.getD (k % c.labels.length) 0

/-- Lower left corner. -/
noncomputable def z : ℂ := ⟨(c.x₀ : ℝ), (c.y₀ : ℝ)⟩

/-- Upper right corner. -/
noncomputable def w : ℂ := ⟨(c.x₁ : ℝ), (c.y₁ : ℝ)⟩

theorem n_eq : c.n = c.bot.length + c.right.length + c.top.length + c.left.length + 4 := by
  -- Sketch: `simp [n, tour]; omega`.
  simp [n, tour]; omega

theorem n_pos : 0 < c.n := by
  -- Sketch: `n_eq`, `omega`.
  rw [n_eq]; omega

theorem wf_iff : c.wf = true ↔
    c.x₀ ≤ c.x₁ ∧ c.y₀ ≤ c.y₁ ∧ c.labels.length = c.n := by
  -- Sketch: `simp [wf, n, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]`.
  simp [wf, n, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

theorem vtx_n : c.vtx c.n = c.vtx 0 := by
  -- Sketch: `simp [vtx, Nat.mod_self]`.
  simp [vtx, Nat.mod_self]

theorem lab_n (h : c.labels.length = c.n) : c.lab c.n = c.lab 0 := by
  -- Sketch: `simp [lab, h, Nat.mod_self]`.
  simp [lab, h, Nat.mod_self]

end RectCert

/-! ### Segments along edges are edge integrals -/

/-- A horizontal segment integral is an interval integral in `x`. -/
theorem segInt_hor (g : ℂ → ℂ) (a b y : ℝ) :
    segInt g (a + y * I) (b + y * I) = ∫ x : ℝ in a..b, g (x + y * I) := by
  -- Sketch: `seg (a + yI) (b + yI) t = ((a + t (b - a) : ℝ) : ℂ) + y I`; then
  -- `intervalIntegral.integral_comp_mul_add` / `intervalIntegral.smul_integral_comp_mul_add`
  -- (`∫_0^1 g(a + t(b-a)) (b-a) dt = ∫_a^b g`); case `a = b` both sides `0`.
  unfold segInt
  have hseg : ∀ t : ℝ, seg (a + y * I) (b + y * I) t = ((a + (b - a) * t : ℝ) : ℂ) + y * I := by
    intro t; simp only [seg]; push_cast; ring
  have hd : (b + y * I) - (a + y * I) = ((b - a : ℝ) : ℂ) := by push_cast; ring
  simp_rw [hseg, hd]
  rw [intervalIntegral.integral_mul_const]
  have := intervalIntegral.smul_integral_comp_add_mul (fun x : ℝ => g (x + y * I)) (b - a) a
    (a := 0) (b := 1)
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at this
  rw [← this, Complex.real_smul, mul_comm]

/-- A vertical segment integral is `I •` an interval integral in `y`. -/
theorem segInt_ver (g : ℂ → ℂ) (x a b : ℝ) :
    segInt g (x + a * I) (x + b * I) = I • ∫ y : ℝ in a..b, g (x + y * I) := by
  -- Sketch: as `segInt_hor`, with `b - a` replaced by `(b - a) I` (`smul_eq_mul`, `mul_comm`).
  unfold segInt
  have hseg : ∀ t : ℝ, seg (x + a * I) (x + b * I) t = x + ((a + (b - a) * t : ℝ) : ℂ) * I := by
    intro t; simp only [seg]; push_cast; ring
  have hd : (x + b * I) - (x + a * I) = ((b - a : ℝ) : ℂ) * I := by push_cast; ring
  simp_rw [hseg, hd]
  rw [intervalIntegral.integral_mul_const]
  have := intervalIntegral.smul_integral_comp_add_mul (fun s : ℝ => g (x + s * I)) (b - a) a
    (a := 0) (b := 1)
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at this
  rw [← this, Complex.real_smul, smul_eq_mul]
  ring

/-- consecutive pairs of the chain `a, t…, e` -/
private def rpPairs {α : Type*} : α → List α → α → List (α × α)
  | a, [], e => [(a, e)]
  | a, b :: t, e => (a, b) :: rpPairs b t e

private theorem rpPairs_append {α : Type*} (L₁ L₂ : List α) (a b e : α) :
    rpPairs a (L₁ ++ b :: L₂) e = rpPairs a L₁ b ++ rpPairs b L₂ e := by
  induction L₁ generalizing a with
  | nil => simp [rpPairs]
  | cons x t ih => simp [rpPairs, ih]

private theorem rpPairs_map {α β : Type*} (f : α → β) (t : List α) (a e : α) :
    rpPairs (f a) (t.map f) (f e) = (rpPairs a t e).map (Prod.map f f) := by
  induction t generalizing a with
  | nil => simp [rpPairs]
  | cons x t ih => simp [rpPairs, ih]

private theorem rpPairs_sum_range {α M : Type*} [AddCommMonoid M] (F : α → α → M) (d : α)
    (t : List α) (a e : α) :
    ∑ k ∈ Finset.range (t.length + 1),
        F ((a :: t ++ [e]).getD k d) ((a :: t ++ [e]).getD (k + 1) d) =
      ((rpPairs a t e).map (fun p => F p.1 p.2)).sum := by
  induction t generalizing a with
  | nil => simp [rpPairs]
  | cons x t ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.cons_append, List.getD_cons_succ, List.getD_cons_zero] at ih ⊢
    rw [ih]
    simp [rpPairs, add_comm]

private theorem rpPairs_mem {α : Type*} (d : α) (t : List α) (a e : α) (p : α × α)
    (hp : p ∈ rpPairs a t e) :
    ∃ k < t.length + 1, p = ((a :: t ++ [e]).getD k d, (a :: t ++ [e]).getD (k + 1) d) := by
  induction t generalizing a with
  | nil => simp [rpPairs] at hp; exact ⟨0, by simp, by simp [hp]⟩
  | cons x t ih =>
    simp only [rpPairs, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨k, hk, rfl⟩ := ih x hp
      exact ⟨k + 1, by simp; omega, by simp⟩

/-- discrete intermediate value theorem along a chain -/
private theorem rpPairs_ivt (t : List ℚ) (a e : ℚ) (x : ℝ) (hx : x ∈ [[(a : ℝ), e]]) :
    ∃ p ∈ rpPairs a t e, x ∈ [[(p.1 : ℝ), p.2]] := by
  induction t generalizing a with
  | nil => exact ⟨(a, e), by simp [rpPairs], hx⟩
  | cons b t ih =>
    rcases Set.uIcc_subset_uIcc_union_uIcc (b := (b : ℝ)) hx with h | h
    · exact ⟨(a, b), by simp [rpPairs], h⟩
    · obtain ⟨p, hp, hx⟩ := ih b h
      exact ⟨p, by simp [rpPairs, hp], hx⟩

/-- adjacent interval integrals along a chain -/
private theorem rpPairs_integral (h : ℝ → ℂ) (t : List ℚ) (a e : ℚ)
    (hi : ∀ p ∈ rpPairs a t e, IntervalIntegrable h MeasureTheory.volume (p.1 : ℝ) p.2) :
    IntervalIntegrable h MeasureTheory.volume (a : ℝ) e ∧
      ((rpPairs a t e).map (fun p => ∫ x in (p.1 : ℝ)..p.2, h x)).sum = ∫ x in (a : ℝ)..e, h x := by
  induction t generalizing a with
  | nil =>
    have := hi (a, e) (by simp [rpPairs])
    simpa [rpPairs] using this
  | cons b t ih =>
    have h1 := hi (a, b) (by simp [rpPairs])
    obtain ⟨h2, h3⟩ := ih b (fun p hp => hi p (by simp [rpPairs, hp]))
    refine ⟨h1.trans h2, ?_⟩
    simp only [rpPairs, List.map_cons, List.sum_cons]
    rw [h3, intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- points of a real interval are on the parametrised segment -/
private theorem rp_mem_uIcc (a b x : ℝ) (hx : x ∈ [[a, b]]) :
    ∃ t ∈ Icc (0 : ℝ) 1, x = a + (b - a) * t := by
  rw [← segment_eq_uIcc, segment_eq_image'] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨t, ht, by simp [smul_eq_mul, mul_comm]⟩

/-- integrability along a line `s ↦ L s`, from continuity on the segment -/
private theorem rp_intble (g : ℂ → ℂ) (L : ℝ → ℂ) (hL : Continuous L) (a b : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt g (L (a + (b - a) * t))) :
    IntervalIntegrable (fun s => g (L s)) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  obtain ⟨t, ht, rfl⟩ := rp_mem_uIcc a b x hx
  exact ((h t ht).comp hL.continuousAt).continuousWithinAt


private theorem rp_toC (u v : ℚ) : RectCert.toC (u, v) = ((u : ℝ) : ℂ) + ((v : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [RectCert.toC]

private theorem rpPairs_hor (t : List ℚ) (a e y : ℚ) :
    rpPairs (a, y) (t.map (fun x => (x, y))) (e, y) =
      (rpPairs a t e).map (fun p => ((p.1, y), (p.2, y))) := by
  have := rpPairs_map (fun x => (x, y)) t a e
  simpa [Prod.map_def] using this

private theorem rpPairs_ver (t : List ℚ) (a e x : ℚ) :
    rpPairs (x, a) (t.map (fun y => (x, y))) (x, e) =
      (rpPairs a t e).map (fun p => ((x, p.1), (x, p.2))) := by
  have := rpPairs_map (fun y => (x, y)) t a e
  simpa [Prod.map_def] using this

private theorem rp_edge_hor (g : ℂ → ℂ) (t : List ℚ) (a e y : ℚ)
    (hQ : ∀ p ∈ rpPairs (a, y) (t.map (fun x => (x, y))) (e, y), ∀ s ∈ Icc (0 : ℝ) 1,
      ContinuousAt g (seg (RectCert.toC p.1) (RectCert.toC p.2) s)) :
    ((rpPairs (a, y) (t.map (fun x => (x, y))) (e, y)).map
        (fun p => segInt g (RectCert.toC p.1) (RectCert.toC p.2))).sum =
      ∫ x : ℝ in (a : ℝ)..e, g (x + ((y : ℝ) : ℂ) * I) := by
  rw [rpPairs_hor] at hQ ⊢
  rw [List.map_map]
  rw [List.map_congr_left (g := fun p : ℚ × ℚ => ∫ x : ℝ in (p.1 : ℝ)..p.2, g (x + ((y : ℝ) : ℂ) * I))
    (fun p _ => by simp only [Function.comp, rp_toC, segInt_hor])]
  refine (rpPairs_integral _ t a e ?_).2
  intro p hp
  apply rp_intble g (fun s : ℝ => (s : ℂ) + ((y : ℝ) : ℂ) * I) (by fun_prop)
  intro s hs
  have := hQ _ (List.mem_map.2 ⟨p, hp, rfl⟩) s hs
  convert this using 1
  simp only [rp_toC, seg]; push_cast; ring

private theorem rp_edge_ver (g : ℂ → ℂ) (t : List ℚ) (a e x : ℚ)
    (hQ : ∀ p ∈ rpPairs (x, a) (t.map (fun y => (x, y))) (x, e), ∀ s ∈ Icc (0 : ℝ) 1,
      ContinuousAt g (seg (RectCert.toC p.1) (RectCert.toC p.2) s)) :
    ((rpPairs (x, a) (t.map (fun y => (x, y))) (x, e)).map
        (fun p => segInt g (RectCert.toC p.1) (RectCert.toC p.2))).sum =
      I • ∫ y : ℝ in (a : ℝ)..e, g (((x : ℝ) : ℂ) + y * I) := by
  rw [rpPairs_ver] at hQ ⊢
  rw [List.map_map]
  rw [List.map_congr_left
    (g := fun p : ℚ × ℚ => I * ∫ y : ℝ in (p.1 : ℝ)..p.2, g (((x : ℝ) : ℂ) + y * I))
    (fun p _ => by simp only [Function.comp, rp_toC, segInt_ver, smul_eq_mul])]
  rw [List.sum_map_mul_left, smul_eq_mul]
  congr 1
  refine (rpPairs_integral _ t a e ?_).2
  intro p hp
  apply rp_intble g (fun s : ℝ => ((x : ℝ) : ℂ) + (s : ℂ) * I) (by fun_prop)
  intro s hs
  have := hQ _ (List.mem_map.2 ⟨p, hp, rfl⟩) s hs
  convert this using 1
  simp only [rp_toC, seg]; push_cast; ring

/-- the tail of the tour after the lower left corner -/
private def rpT (c : RectCert) : List (ℚ × ℚ) :=
  c.bot.map (fun x => (x, c.y₀)) ++ (c.x₁, c.y₀) :: (c.right.map (fun y => (c.x₁, y)) ++
    (c.x₁, c.y₁) :: (c.top.map (fun x => (x, c.y₁)) ++ (c.x₀, c.y₁) :: c.left.map (fun y => (c.x₀, y))))

private theorem rp_tour (c : RectCert) : c.tour = (c.x₀, c.y₀) :: rpT c := by
  simp [RectCert.tour, rpT]

private theorem rp_n (c : RectCert) : c.n = (rpT c).length + 1 := by
  simp [RectCert.n, rp_tour]

private theorem rp_vtx (c : RectCert) {k : ℕ} (hk : k < c.n) :
    c.vtx k = RectCert.toC (((c.x₀, c.y₀) :: rpT c ++ [(c.x₀, c.y₀)]).getD k (0, 0)) ∧
    c.vtx (k + 1) = RectCert.toC (((c.x₀, c.y₀) :: rpT c ++ [(c.x₀, c.y₀)]).getD (k + 1) (0, 0)) := by
  have hW : ((c.x₀, c.y₀) :: rpT c ++ [(c.x₀, c.y₀)]) = c.tour ++ [(c.x₀, c.y₀)] := by
    rw [rp_tour]
  have hlen : c.tour.length = c.n := rfl
  rw [hW]
  have key : ∀ j < c.n, c.vtx j = RectCert.toC ((c.tour ++ [(c.x₀, c.y₀)]).getD j (0, 0)) := by
    intro j hj
    rw [RectCert.vtx, Nat.mod_eq_of_lt hj, List.getD_append _ _ _ _ (by omega)]
  refine ⟨key k hk, ?_⟩
  rcases Nat.lt_or_ge (k + 1) c.n with h | h
  · exact key _ h
  · have : k + 1 = c.n := by omega
    rw [this, RectCert.vtx_n, key 0 c.n_pos, rp_n c, rp_tour]
    simp

private theorem rp_pairs_split (c : RectCert) :
    rpPairs (c.x₀, c.y₀) (rpT c) (c.x₀, c.y₀) =
      rpPairs (c.x₀, c.y₀) (c.bot.map (fun x => (x, c.y₀))) (c.x₁, c.y₀) ++
      (rpPairs (c.x₁, c.y₀) (c.right.map (fun y => (c.x₁, y))) (c.x₁, c.y₁) ++
      (rpPairs (c.x₁, c.y₁) (c.top.map (fun x => (x, c.y₁))) (c.x₀, c.y₁) ++
      rpPairs (c.x₀, c.y₁) (c.left.map (fun y => (c.x₀, y))) (c.x₀, c.y₀))) := by
  simp only [rpT, rpPairs_append]

/-- the hypothesis on pieces, transported to the chain of pairs -/
private theorem rp_pairs_of_pieces (c : RectCert) {P : ℂ → ℂ → Prop}
    (h : ∀ k < c.n, P (c.vtx k) (c.vtx (k + 1))) :
    ∀ p ∈ rpPairs (c.x₀, c.y₀) (rpT c) (c.x₀, c.y₀), P (RectCert.toC p.1) (RectCert.toC p.2) := by
  intro p hp
  obtain ⟨k, hk, rfl⟩ := rpPairs_mem (0, 0) _ _ _ p hp
  rw [← rp_n] at hk
  obtain ⟨h1, h2⟩ := rp_vtx c hk
  rw [← h1, ← h2]
  exact h k hk

/-- **Boundary integral = sum over the pieces**, for `g` continuous along every piece. -/
theorem rectBdryInt_eq_sum_segInt (c : RectCert) {g : ℂ → ℂ}
    (hg : ∀ k < c.n, ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt g (seg (c.vtx k) (c.vtx (k + 1)) t)) :
    rectBdryInt g c.z c.w =
      ∑ k ∈ Finset.range c.n, segInt g (c.vtx k) (c.vtx (k + 1)) := by
  -- Sketch: split `Finset.range c.n` into the four edge blocks of lengths `bot.length + 1`,
  -- `right.length + 1`, `top.length + 1`, `left.length + 1` (`Finset.sum_range_add`,
  -- `RectCert.n_eq`; `vtx` on each block by `List.getD_append`, `List.getD_map`,
  -- `Nat.mod_eq_of_lt`; the last block ends at `vtx c.n = vtx 0` (`RectCert.vtx_n`)).
  -- On the bottom block, with `a 0 = x₀, a 1..m = bot, a (m+1) = x₁`, each piece is
  -- `segInt_hor`, and `intervalIntegral.sum_integral_adjacent_intervals` (integrability of each
  -- piece from `hg`: `ContinuousOn.intervalIntegrable` after `segInt_hor`'s substitution)
  -- gives `∫_{x₀}^{x₁} g(x + y₀ I)`. Right: `I • ∫_{y₀}^{y₁}` (`segInt_ver`, `smul_sum`).
  -- Top: `∫_{x₁}^{x₀} = -∫_{x₀}^{x₁}` (`intervalIntegral.integral_symm`). Left: `-(I • ∫_{y₀}^{y₁})`.
  -- Compare with `rectBdryInt_def` (`c.z.re = x₀` etc. by `rfl`/`simp [RectCert.z]`).
  have hQ := rp_pairs_of_pieces c (P := fun a b => ∀ t ∈ Icc (0 : ℝ) 1, ContinuousAt g (seg a b t))
    hg
  rw [rp_pairs_split] at hQ
  have hsum : ∑ k ∈ Finset.range c.n, segInt g (c.vtx k) (c.vtx (k + 1)) =
      ∑ k ∈ Finset.range ((rpT c).length + 1),
        (fun p q => segInt g (RectCert.toC p) (RectCert.toC q))
          (((c.x₀, c.y₀) :: rpT c ++ [(c.x₀, c.y₀)]).getD k (0, 0))
          (((c.x₀, c.y₀) :: rpT c ++ [(c.x₀, c.y₀)]).getD (k + 1) (0, 0)) := by
    rw [← rp_n]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h1, h2⟩ := rp_vtx c (Finset.mem_range.1 hk)
    rw [h1, h2]
  rw [hsum, rpPairs_sum_range (fun p q => segInt g (RectCert.toC p) (RectCert.toC q)),
    rp_pairs_split]
  simp only [List.map_append, List.sum_append]
  rw [rp_edge_hor g _ _ _ _ (fun p hp => hQ p (by simp [hp])),
    rp_edge_ver g _ _ _ _ (fun p hp => hQ p (by simp [hp])),
    rp_edge_hor g _ _ _ _ (fun p hp => hQ p (by simp [hp])),
    rp_edge_ver g _ _ _ _ (fun p hp => hQ p (by simp [hp])),
    intervalIntegral.integral_symm (c.x₀ : ℝ), intervalIntegral.integral_symm (c.y₀ : ℝ),
    rectBdryInt_def]
  simp only [RectCert.z, RectCert.w, smul_neg]
  abel

private theorem rp_endpoint (a b x : ℝ) (h1 : x ∈ [[a, b]]) (h2 : x ∉ Ioo (min a b) (max a b)) :
    x = a ∨ x = b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at h1
    rw [min_eq_left h, max_eq_right h] at h2
    simp only [mem_Icc, mem_Ioo, not_and_or, not_lt] at h1 h2
    rcases h2 with h2 | h2
    · left; linarith
    · right; linarith
  · rw [uIcc_of_ge h] at h1
    rw [min_eq_right h, max_eq_left h] at h2
    simp only [mem_Icc, mem_Ioo, not_and_or, not_lt] at h1 h2
    rcases h2 with h2 | h2
    · right; linarith
    · left; linarith

private theorem rp_piece_hor (t : List ℚ) (a e y : ℚ) {s : ℂ} (hre : s.re ∈ [[(a : ℝ), e]])
    (him : s.im = y) :
    ∃ p ∈ rpPairs (a, y) (t.map (fun x => (x, y))) (e, y), ∃ u ∈ Icc (0 : ℝ) 1,
      s = seg (RectCert.toC p.1) (RectCert.toC p.2) u := by
  obtain ⟨q, hq, hx⟩ := rpPairs_ivt t a e s.re hre
  obtain ⟨u, hu, hxu⟩ := rp_mem_uIcc _ _ _ hx
  refine ⟨((q.1, y), (q.2, y)), ?_, u, hu, ?_⟩
  · rw [rpPairs_hor]; exact List.mem_map.2 ⟨q, hq, rfl⟩
  · apply Complex.ext
    · simp [seg, RectCert.toC, hxu]; ring
    · simp [seg, RectCert.toC, him]

private theorem rp_piece_ver (t : List ℚ) (a e x : ℚ) {s : ℂ} (him : s.im ∈ [[(a : ℝ), e]])
    (hre : s.re = x) :
    ∃ p ∈ rpPairs (x, a) (t.map (fun y => (x, y))) (x, e), ∃ u ∈ Icc (0 : ℝ) 1,
      s = seg (RectCert.toC p.1) (RectCert.toC p.2) u := by
  obtain ⟨q, hq, hx⟩ := rpPairs_ivt t a e s.im him
  obtain ⟨u, hu, hxu⟩ := rp_mem_uIcc _ _ _ hx
  refine ⟨((x, q.1), (x, q.2)), ?_, u, hu, ?_⟩
  · rw [rpPairs_ver]; exact List.mem_map.2 ⟨q, hq, rfl⟩
  · apply Complex.ext
    · simp [seg, RectCert.toC, hre]
    · simp [seg, RectCert.toC, hxu]; ring

/-- Every boundary point lies on some piece. -/
theorem exists_piece_of_mem_rectBoundary (c : RectCert) {s : ℂ}
    (hs : s ∈ rectBoundary c.z c.w) :
    ∃ k < c.n, ∃ t ∈ Icc (0 : ℝ) 1, s = seg (c.vtx k) (c.vtx (k + 1)) t := by
  -- Sketch: `s.re ∈ [[x₀, x₁]]`, `s.im ∈ [[y₀, y₁]]`, and (not in the open box) `s.re ∈ {x₀, x₁}`
  -- or `s.im ∈ {y₀, y₁}` (`uIcc` minus `Ioo (min) (max)` is `{min, max}`). In each case pick the
  -- edge; discrete IVT on its chain `a 0, …, a m`: `x ∈ [[a 0, a m]] ⇒ ∃ i < m, x ∈ [[a i, a (i+1)]]`
  -- (induction on `m` with `Set.uIcc_subset_uIcc_union_uIcc`); then `t = (x - a i)/(a (i+1) - a i)`
  -- (any `t`, e.g. `0`, if `a i = a (i+1)`), and the block index as in `rectBdryInt_eq_sum_segInt`.
  have hp : ∃ p ∈ rpPairs (c.x₀, c.y₀) (rpT c) (c.x₀, c.y₀), ∃ u ∈ Icc (0 : ℝ) 1,
      s = seg (RectCert.toC p.1) (RectCert.toC p.2) u := by
    obtain ⟨h1, h2⟩ := hs
    rw [mem_reProdIm] at h1 h2
    simp only [RectCert.z, RectCert.w] at h1 h2
    rw [rp_pairs_split]
    by_cases hre : s.re ∈ Ioo (min (c.x₀ : ℝ) c.x₁) (max (c.x₀ : ℝ) c.x₁)
    · have him : s.im ∉ Ioo (min (c.y₀ : ℝ) c.y₁) (max (c.y₀ : ℝ) c.y₁) := fun h => h2 ⟨hre, h⟩
      rcases rp_endpoint _ _ _ h1.2 him with h | h
      · obtain ⟨p, hp, hu⟩ := rp_piece_hor c.bot c.x₀ c.x₁ c.y₀ h1.1 h
        exact ⟨p, by simp [hp], hu⟩
      · obtain ⟨p, hp, hu⟩ := rp_piece_hor c.top c.x₁ c.x₀ c.y₁ (by rw [uIcc_comm]; exact h1.1) h
        exact ⟨p, by simp [hp], hu⟩
    · rcases rp_endpoint _ _ _ h1.1 hre with h | h
      · obtain ⟨p, hp, hu⟩ := rp_piece_ver c.left c.y₁ c.y₀ c.x₀ (by rw [uIcc_comm]; exact h1.2) h
        exact ⟨p, by simp [hp], hu⟩
      · obtain ⟨p, hp, hu⟩ := rp_piece_ver c.right c.y₀ c.y₁ c.x₁ h1.2 h
        exact ⟨p, by simp [hp], hu⟩
  obtain ⟨p, hp, u, hu, rfl⟩ := hp
  obtain ⟨k, hk, rfl⟩ := rpPairs_mem (0, 0) _ _ _ p hp
  rw [← rp_n] at hk
  obtain ⟨h1, h2⟩ := rp_vtx c hk
  exact ⟨k, hk, u, hu, by rw [h1, h2]⟩

/-- If every piece is OK, `f` has no zero on `∂R`. -/
theorem ne_zero_on_rectBoundary_of_pieceOK (c : RectCert) {f : ℂ → ℂ}
    (hp : ∀ k < c.n, PieceOK f (c.vtx k) (c.vtx (k + 1)) (c.lab k)) :
    ∀ s ∈ rectBoundary c.z c.w, f s ≠ 0 := by
  -- Sketch: `exists_piece_of_mem_rectBoundary`, then `ne_zero_of_inHalfPlane (hp k hk t ht).2`.
  intro s hs
  obtain ⟨k, hk, t, ht, rfl⟩ := exists_piece_of_mem_rectBoundary c hs
  exact ne_zero_of_inHalfPlane (hp k hk t ht).2

/-- **Winding by direction labels for a rectangle certificate.** -/
theorem rectBdryInt_logDeriv_of_cert (c : RectCert) {f : ℂ → ℂ}
    (hlen : c.labels.length = c.n)
    (hp : ∀ k < c.n, PieceOK f (c.vtx k) (c.vtx (k + 1)) (c.lab k)) :
    rectBdryInt (fun s => deriv f s / f s) c.z c.w =
      ((π : ℂ) / 4 * I) * (cyclicStepSum c.labels : ℂ) := by
  -- Sketch: `rectBdryInt_eq_sum_segInt` (continuity of `f'/f` along pieces: `AnalyticAt.deriv`,
  -- `ne_zero_of_inHalfPlane`, `ContinuousAt.div`), then `sum_segInt_logDeriv_eq` with
  -- `p = c.vtx`, `lab = c.lab` (`RectCert.vtx_n`, `RectCert.lab_n hlen`), and
  -- `cyclicStepSum_eq_sum` (`c.lab k = labels.getD k 0` for `k < n` by `Nat.mod_eq_of_lt`,
  -- `c.lab (k+1) = labels.getD ((k+1) % n) 0`); `push_cast`.
  rw [rectBdryInt_eq_sum_segInt c (fun k hk t ht => by
      obtain ⟨ha, hh⟩ := hp k hk t ht
      exact ha.deriv.continuousAt.div ha.continuousAt (ne_zero_of_inHalfPlane hh)),
    sum_segInt_logDeriv_eq (p := c.vtx) (lab := c.lab) c.vtx_n (c.lab_n hlen) hp,
    cyclicStepSum_eq_sum, hlen]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [RectCert.lab, hlen, Nat.mod_eq_of_lt hk]

end RiemannLab.Arg

namespace RiemannLab.Arg

/-- Kernel-checkability smoke test (labels of an arbitrary toy certificate). -/
example : (RectCert.mk (-1/4) (5/4) 0 20 [1/2] [10] [] [] [0, 1, 2, 4, 6, 7]).wf = true := by
  decide +kernel
example : cyclicStepSum (RectCert.mk (-1/4) (5/4) 0 20 [1/2] [10] [] []
    [0, 1, 2, 4, 6, 7]).labels = 8 * 1 := by decide

end RiemannLab.Arg
