import RiemannLab.FinAE.Interface

/-!
# J1: zero extraction on a closed disc

An entire function `f` with `f c ≠ 0` has finitely many zeros in `closedBall c R`, and factors as
`f = (∏_{ρ ∈ Z} (z − ρ)^{D ρ}) · g` with `g` entire and zero-free on `closedBall c R`.
-/

open Complex Metric Set Filter

namespace RiemannLab.FinAEI

/-- Stripping a zero of finite order `n` at `a`, globally, by iterating `dslope`. -/
theorem j1_strip (a : ℂ) :
    ∀ (n : ℕ) (f : ℂ → ℂ), Differentiable ℂ f → analyticOrderAt f a = n →
      ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ h a ≠ 0 ∧ ∀ z, f z = (z - a) ^ n * h z := by
  intro n
  induction n with
  | zero =>
    intro f hf hord
    refine ⟨f, hf, ?_, fun z => by simp⟩
    have := analyticOrderAt_eq_zero.mp (by exact_mod_cast hord)
    rcases this with h | h
    · exact absurd (hf.analyticAt a) h
    · exact h
  | succ n ih =>
    intro f hf hord
    have hfa : f a = 0 := by
      by_contra hne
      have : analyticOrderAt f a = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hne)
      rw [this] at hord
      exact absurd hord (by exact_mod_cast (Nat.succ_ne_zero n).symm)
    set f₁ := dslope f a with hf₁def
    have hf₁ : Differentiable ℂ f₁ := by
      have := (differentiableOn_dslope (f := f) (s := univ) (c := a) univ_mem).mpr
        hf.differentiableOn
      exact fun z => (this z (mem_univ z)).differentiableAt univ_mem
    have hfeq : ∀ z, f z = (z - a) * f₁ z := by
      intro z
      have := sub_smul_dslope f a z
      rw [smul_eq_mul, hfa, sub_zero] at this
      exact this.symm
    have hfun : f = (· - a) * f₁ := funext fun z => by simp [hfeq z]
    have hadd : analyticOrderAt f a = 1 + analyticOrderAt f₁ a := by
      rw [hfun, analyticOrderAt_mul (by fun_prop) (hf₁.analyticAt a),
        analyticOrderAt_id_sub_const_self]
    have hord₁ : analyticOrderAt f₁ a = n := by
      rw [hord] at hadd
      cases h : analyticOrderAt f₁ a with
      | top => rw [h] at hadd; simp at hadd
      | coe m =>
        rw [h] at hadd
        have : (n + 1 : ℕ) = 1 + m := by exact_mod_cast hadd
        congr 1; omega
    obtain ⟨h, hh, hha, hfh⟩ := ih f₁ hf₁ hord₁
    refine ⟨h, hh, hha, fun z => ?_⟩
    rw [hfeq z, hfh z, pow_succ]; ring

/-- Induction over a finite set containing the zeros in the ball. -/
theorem j1_aux (c : ℂ) (R : ℝ) :
    ∀ (S : Finset ℂ) (f : ℂ → ℂ), Differentiable ℂ f → f c ≠ 0 →
      (∀ ρ ∈ closedBall c R, f ρ = 0 → ρ ∈ S) →
    ∃ (Z : Finset ℂ) (D : ℂ → ℕ) (g : ℂ → ℂ),
      (∀ ρ, ρ ∈ Z ↔ (ρ ∈ closedBall c R ∧ f ρ = 0)) ∧ (∀ ρ ∈ Z, 1 ≤ D ρ) ∧
      Differentiable ℂ g ∧ (∀ z ∈ closedBall c R, g z ≠ 0) ∧
      ∀ z, f z = (∏ ρ ∈ Z, (z - ρ) ^ D ρ) * g z := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro f hf hc hS
    refine ⟨∅, fun _ => 0, f, fun ρ => ?_, by simp, hf, fun z hz hfz => ?_, fun z => by simp⟩
    · simp only [Finset.notMem_empty, false_iff, not_and]
      exact fun hρ hfρ => by simpa using hS ρ hρ hfρ
    · simpa using hS z hz hfz
  | insert a S haS ih =>
    intro f hf hc hS
    by_cases hcase : a ∈ closedBall c R ∧ f a = 0
    · obtain ⟨haB, hfa⟩ := hcase
      -- the order at `a` is finite and positive
      have hntop : analyticOrderAt f a ≠ ⊤ := by
        intro htop
        have := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero a (fun z => hf.analyticAt z)).mp htop
        exact hc (by simp [this])
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hntop
      obtain ⟨h, hh, hha, hfh⟩ := j1_strip a n f hf hn.symm
      have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0
          exact absurd (by simpa using (hfh a).symm.trans hfa) hha
        · exact h0
      have hzero : ∀ z, f z = 0 ↔ z = a ∨ h z = 0 := by
        intro z
        rw [hfh z, mul_eq_zero, pow_eq_zero_iff (by omega), sub_eq_zero]
      have hhc : h c ≠ 0 := fun h0 => hc ((hzero c).mpr (Or.inr h0))
      have hhS : ∀ ρ ∈ closedBall c R, h ρ = 0 → ρ ∈ S := by
        intro ρ hρ h0
        have hmem := hS ρ hρ ((hzero ρ).mpr (Or.inr h0))
        rcases Finset.mem_insert.mp hmem with rfl | hm
        · exact absurd h0 hha
        · exact hm
      obtain ⟨Z, D, g, hZ, hD, hg, hgne, hfac⟩ := ih h hh hhc hhS
      have haZ : a ∉ Z := fun ha => hha ((hZ a).mp ha).2
      refine ⟨insert a Z, fun ρ => if ρ = a then n else D ρ, g, fun ρ => ?_, ?_, hg, hgne,
        fun z => ?_⟩
      · rw [Finset.mem_insert, hZ ρ, hzero ρ]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨haB, Or.inl rfl⟩
          · exact ⟨h1, Or.inr h2⟩
        · rintro ⟨h1, rfl | h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2⟩
      · intro ρ hρ
        rcases Finset.mem_insert.mp hρ with rfl | hm
        · simpa using hn1
        · have : ρ ≠ a := fun e => haZ (e ▸ hm)
          simpa [this] using hD ρ hm
      · rw [Finset.prod_insert haZ]
        beta_reduce
        rw [show (if a = a then n else D a) = n by simp, hfh z, hfac z]
        have : ∏ x ∈ Z, (z - x) ^ (if x = a then n else D x) = ∏ x ∈ Z, (z - x) ^ D x :=
          Finset.prod_congr rfl fun x hx => by
            have : x ≠ a := fun e => haZ (e ▸ hx)
            simp [this]
        rw [this]; ring
    · refine ih f hf hc fun ρ hρ hfρ => ?_
      rcases Finset.mem_insert.mp (hS ρ hρ hfρ) with rfl | hm
      · exact absurd ⟨hρ, hfρ⟩ hcase
      · exact hm

theorem j1 : J1 := by
  intro f c R hf hc _hR
  -- the zeros in the compact ball form a finite set
  have hcod : f ⁻¹' {0}ᶜ ∈ codiscreteWithin (closedBall c R) := by
    have h1 : f ⁻¹' {0}ᶜ ∈ codiscrete ℂ :=
      AnalyticOnNhd.preimage_zero_mem_codiscrete (fun z _ => hf.analyticAt z) hc
    exact codiscreteWithin_mono (subset_univ _) h1
  have hfin : (closedBall c R \ f ⁻¹' {0}ᶜ).Finite :=
    (isCompact_closedBall c R).finite_sdiff_of_mem_codiscreteWithin hcod
  refine j1_aux c R hfin.toFinset f hf hc fun ρ hρ hfρ => ?_
  rw [Set.Finite.mem_toFinset]
  exact ⟨hρ, by simpa using hfρ⟩

end RiemannLab.FinAEI
