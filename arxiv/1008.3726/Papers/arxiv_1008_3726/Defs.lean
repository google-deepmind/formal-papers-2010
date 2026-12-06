module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Hyers–Ulam stability of
second-order linear dynamic equations on time scales", arXiv:1008.3726 (v1),
https://arxiv.org/abs/1008.3726 (Communications in Applied Analysis, Vol. 16, 2012, pp. 281–292).
Original paper copyright (c) 2010 Douglas R. Anderson, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5–6, see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md.
-/

public import PaperLib.Analysis.DifferenceEquation.TimeScale.RdContinuous

/-!
# Hyers–Ulam Stability Definitions for Linear Dynamic Equations on Time Scales

This module formalizes the Hyers–Ulam stability predicates on compact time-scale subintervals
`[a, b]_𝕋 = T.subinterval a b ha hb hab` and the characteristic-root condition studied by
Douglas R. Anderson for first- and second-order linear dynamic equations on time scales.

On a compact subinterval time scale `S = T.subinterval a b ha hb hab`, first-order dynamic
equations are evaluated on the first derived set `S.kappa = ([a, b]_𝕋)^κ` for functions in
`C_rd^Δ[a, b]_𝕋` (`S.IsCrdDelta`), second-order dynamic equations are evaluated on the second
derived set `S.kappa2 = ([a, b]_𝕋)^{κ²}` for functions in `C_rd^{Δ²}[a, b]_𝕋` (`S.IsCrdDelta2`),
and uniform approximation bounds `|y(t) - u(t)| ≤ K * ε` hold across all `t ∈ T.icc a b = [a, b]_𝕋`.

## Main declarations

* `Papers.arxiv_1008_3726.HasHyersUlamStabilityConst2`: Hyers–Ulam stability of the homogeneous
  second-order constant-coefficient dynamic equation `x^{ΔΔ}(t) + α * x^Δ(t) + β * x(t) = 0` on
  `[a, b]_𝕋`, with `hasHyersUlamStabilityConst2_iff_nonneg` and
  `hasHyersUlamStabilityConst2_of_kappa2_eq_empty`.
* `Papers.arxiv_1008_3726.HasHyersUlamStabilityConstInhom2`: Hyers–Ulam stability of the
  inhomogeneous second-order constant-coefficient dynamic equation
  `x^{ΔΔ}(t) + α * x^Δ(t) + β * x(t) = f(t)` on `[a, b]_𝕋`, with
  `hasHyersUlamStabilityConstInhom2_zero_iff`, `hasHyersUlamStabilityConstInhom2_iff_nonneg`, and
  `hasHyersUlamStabilityConstInhom2_congr`.
* `Papers.arxiv_1008_3726.HasHyersUlamStabilityVar1`: Hyers–Ulam stability of the first-order
  variable-coefficient dynamic equation `x^Δ(t) - d(t) * x(t) - f(t) = 0` on `[a, b]_𝕋`, with
  `hasHyersUlamStabilityVar1_iff_nonneg`, `hasHyersUlamStabilityVar1_congr`, and
  `hasHyersUlamStabilityVar1_of_kappa_eq_empty`.
* `Papers.arxiv_1008_3726.HasHyersUlamStabilityVar2`: Hyers–Ulam stability of the inhomogeneous
  second-order variable-coefficient dynamic equation
  `x^{ΔΔ}(t) + p(t) * x^Δ(t) + q(t) * x(t) = f(t)` on `[a, b]_𝕋`, with
  `hasHyersUlamStabilityVar2_iff_nonneg`, `hasHyersUlamStabilityVar2_const_iff`,
  `hasHyersUlamStabilityVar2_congr`, and `hasHyersUlamStabilityVar2_of_kappa2_eq_empty`.
* `Papers.arxiv_1008_3726.HasTwoDistinctPosRoots`, `vieta_of_two_roots`,
  `hasTwoDistinctPosRoots_iff_vieta`, `HasTwoDistinctPosRoots.exists_lt`,
  `hasTwoDistinctPosRoots_iff_discriminant`, `hasTwoDistinctPosRoots_neg_three_two`,
  `not_hasTwoDistinctPosRoots_neg_two_one`, `not_hasTwoDistinctPosRoots_three_two`, and
  `not_hasTwoDistinctPosRoots_neg_one_neg_two`: existence of two distinct positive real roots of the
  characteristic quadratic `λ^2 + α * λ + β = 0`, Vieta extraction, discriminant characterization
  `α < 0 ∧ 0 < β ∧ 0 < α ^ 2 - 4 * β`, and concrete positive and negative sharpness witnesses.

## Source correspondence

* `arXiv:1008.3726v1`, Section 1:
  - Definition 1.1 (`main.tex:78-86`, Eq. (1.1) at `main.tex:80-82`):
    `HasHyersUlamStabilityConst2`.
  - Eq. (1.2) (`main.tex:130-132`) and Theorem 1.3 (`main.tex:136-142`):
    `HasHyersUlamStabilityConstInhom2`.
  - Lemma 1.4 (`main.tex:152-162`) and Eq. (1.5) (`main.tex:156-158`):
    `HasHyersUlamStabilityVar1`.
  - Eq. (1.4) (`main.tex:145-147`) and Theorem 1.5 (`main.tex:187-199`):
    `HasHyersUlamStabilityVar2`.
  - Characteristic equation `λ^2 + α λ + β = 0` in Theorems 1.2 (`main.tex:90-92`) and 1.3
    (`main.tex:136-142`): `HasTwoDistinctPosRoots`, `vieta_of_two_roots`,
    `hasTwoDistinctPosRoots_iff_discriminant`.
-/

public section

namespace Papers.arxiv_1008_3726

open PaperLib.Analysis
open PaperLib.Analysis.TimeScale

/-! ### 1. Second-order constant-coefficient Hyers–Ulam stability -/

/-- **Definition 1.1** (`main.tex:78-86`, Eq. (1.1) at `main.tex:80-82`): Hyers–Ulam stability of
the homogeneous second-order constant-coefficient linear dynamic equation
`x^{ΔΔ}(t) + α * x^Δ(t) + β * x(t) = 0` on the compact time-scale subinterval
`S = T.subinterval a b ha hb hab`: there exists `K > 0` such that for every `ε > 0` and every
`y ∈ C_rd^{Δ²}[a, b]_𝕋` satisfying `|y^{ΔΔ}(t) + α * y^Δ(t) + β * y(t)| ≤ ε` for all
`t ∈ S.kappa2`, there exists `u ∈ C_rd^{Δ²}[a, b]_𝕋` satisfying
`u^{ΔΔ}(t) + α * u^Δ(t) + β * u(t) = 0` on `S.kappa2` and `|y(t) - u(t)| ≤ K * ε` on `T.icc a b`. -/
@[expose, nolint defsWithUnderscore]
def HasHyersUlamStabilityConst2 (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (α β : ℝ) : Prop :=
  let S := T.subinterval a b ha hb hab
  ∃ K > 0, ∀ ε > 0, ∀ y : ℝ → ℝ, S.IsCrdDelta2 y →
    (∀ t ∈ S.kappa2, |S.deltaDeriv2 y t + α * S.deltaDeriv y t + β * y t| ≤ ε) →
    ∃ u : ℝ → ℝ, S.IsCrdDelta2 u ∧
      (∀ t ∈ S.kappa2, S.deltaDeriv2 u t + α * S.deltaDeriv u t + β * u t = 0) ∧
      ∀ t ∈ T.icc a b, |y t - u t| ≤ K * ε

/-- Explicit unfolding of `HasHyersUlamStabilityConst2`. -/
theorem hasHyersUlamStabilityConst2_def (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (α β : ℝ) :
    HasHyersUlamStabilityConst2 T ha hb hab α β =
      (let S := T.subinterval a b ha hb hab
      ∃ K > 0, ∀ ε > 0, ∀ y : ℝ → ℝ, S.IsCrdDelta2 y →
        (∀ t ∈ S.kappa2, |S.deltaDeriv2 y t + α * S.deltaDeriv y t + β * y t| ≤ ε) →
        ∃ u : ℝ → ℝ, S.IsCrdDelta2 u ∧
          (∀ t ∈ S.kappa2, S.deltaDeriv2 u t + α * S.deltaDeriv u t + β * u t = 0) ∧
          ∀ t ∈ T.icc a b, |y t - u t| ≤ K * ε) := rfl

/-- Equivalence unfolding of `HasHyersUlamStabilityConst2`. -/
@[grind =] theorem hasHyersUlamStabilityConst2_iff {T : TimeScale} {a b : ℝ}
    {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} {α β : ℝ} :
    HasHyersUlamStabilityConst2 T ha hb hab α β ↔
      let S := T.subinterval a b ha hb hab
      ∃ K > 0, ∀ ε > 0, ∀ y : ℝ → ℝ, S.IsCrdDelta2 y →
        (∀ t ∈ S.kappa2, |S.deltaDeriv2 y t + α * S.deltaDeriv y t + β * y t| ≤ ε) →
        ∃ u : ℝ → ℝ, S.IsCrdDelta2 u ∧
          (∀ t ∈ S.kappa2, S.deltaDeriv2 u t + α * S.deltaDeriv u t + β * u t = 0) ∧
          ∀ t ∈ T.icc a b, |y t - u t| ≤ K * ε := Iff.rfl

/-- Hyers–Ulam stability of the inhomogeneous second-order constant-coefficient linear dynamic
equation `x^{ΔΔ}(t) + α * x^Δ(t) + β * x(t) = f(t)` (Eq. (1.2) at `main.tex:130-132`, Theorem 1.3
at `main.tex:136-142`) on the compact time-scale subinterval `S = T.subinterval a b ha hb hab`:
there exists `K > 0` such that for every `ε > 0` and every `y ∈ C_rd^{Δ²}[a, b]_𝕋` satisfying
`|y^{ΔΔ}(t) + α * y^Δ(t) + β * y(t) - f(t)| ≤ ε` for all `t ∈ S.kappa2`, there exists
`u ∈ C_rd^{Δ²}[a, b]_𝕋` satisfying `u^{ΔΔ}(t) + α * u^Δ(t) + β * u(t) = f(t)` on `S.kappa2` and
`|y(t) - u(t)| ≤ K * ε` on `T.icc a b`. -/
@[expose, nolint defsWithUnderscore]
def HasHyersUlamStabilityConstInhom2 (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (α β : ℝ) (f : ℝ → ℝ) : Prop :=
  let S := T.subinterval a b ha hb hab
  ∃ K > 0, ∀ ε > 0, ∀ y : ℝ → ℝ, S.IsCrdDelta2 y →
    (∀ t ∈ S.kappa2, |S.deltaDeriv2 y t + α * S.deltaDeriv y t + β * y t - f t| ≤ ε) →
    ∃ u : ℝ → ℝ, S.IsCrdDelta2 u ∧
      (∀ t ∈ S.kappa2, S.deltaDeriv2 u t + α * S.deltaDeriv u t + β * u t = f t) ∧
      ∀ t ∈ T.icc a b, |y t - u t| ≤ K * ε

/-- Explicit unfolding of `HasHyersUlamStabilityConstInhom2`. -/
theorem hasHyersUlamStabilityConstInhom2_def (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (α β : ℝ) (f : ℝ → ℝ) :
    HasHyersUlamStabilityConstInhom2 T ha hb hab α β f =
      (let S := T.subinterval a b ha hb hab
      ∃ K > 0, ∀ ε > 0, ∀ y : ℝ → ℝ, S.IsCrdDelta2 y →
        (∀ t ∈ S.kappa2, |S.deltaDeriv2 y t + α * S.deltaDeriv y t + β * y t - f t| ≤ ε) →
        ∃ u : ℝ → ℝ, S.IsCrdDelta2 u ∧
          (∀ t ∈ S.kappa2, S.deltaDeriv2 u t + α * S.deltaDeriv u t + β * u t = f t) ∧
          ∀ t ∈ T.icc a b, |y t - u t| ≤ K * ε) := rfl

/-- Equivalence unfolding of `HasHyersUlamStabilityConstInhom2`. -/
@[grind =] theorem hasHyersUlamStabilityConstInhom2_iff {T : TimeScale}
    {a b : ℝ} {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} {α β : ℝ} {f : ℝ → ℝ} :
    HasHyersUlamStabilityConstInhom2 T ha hb hab α β f ↔
      let S := T.subinterval a b ha hb hab
      ∃ K > 0, ∀ ε > 0, ∀ y : ℝ → ℝ, S.IsCrdDelta2 y →
        (∀ t ∈ S.kappa2, |S.deltaDeriv2 y t + α * S.deltaDeriv y t + β * y t - f t| ≤ ε) →
        ∃ u : ℝ → ℝ, S.IsCrdDelta2 u ∧
          (∀ t ∈ S.kappa2, S.deltaDeriv2 u t + α * S.deltaDeriv u t + β * u t = f t) ∧
          ∀ t ∈ T.icc a b, |y t - u t| ≤ K * ε := Iff.rfl

/-! ### 2. First- and second-order variable-coefficient Hyers–Ulam stability -/

/-- Hyers–Ulam stability of the first-order variable-coefficient linear dynamic equation
`x^Δ(t) - d(t) * x(t) - f(t) = 0` (Lemma 1.4 at `main.tex:152-162`, Eq. (1.5) at
`main.tex:156-158`) on the compact time-scale subinterval `S = T.subinterval a b ha hb hab`:
there exists `L > 0` such that for every `ε > 0` and every `g ∈ C_rd^Δ[a, b]_𝕋` satisfying
`|g^Δ(t) - d(t) * g(t) - f(t)| ≤ ε` for all `t ∈ S.kappa`, there exists `w ∈ C_rd^Δ[a, b]_𝕋`
satisfying `w^Δ(t) - d(t) * w(t) - f(t) = 0` on `S.kappa` and `|g(t) - w(t)| ≤ L * ε` on
`T.icc a b`. -/
@[expose, nolint defsWithUnderscore]
def HasHyersUlamStabilityVar1 (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (d f : ℝ → ℝ) : Prop :=
  let S := T.subinterval a b ha hb hab
  ∃ L > 0, ∀ ε > 0, ∀ g : ℝ → ℝ, S.IsCrdDelta g →
    (∀ t ∈ S.kappa, |S.deltaDeriv g t - d t * g t - f t| ≤ ε) →
    ∃ w : ℝ → ℝ, S.IsCrdDelta w ∧
      (∀ t ∈ S.kappa, S.deltaDeriv w t - d t * w t - f t = 0) ∧
      ∀ t ∈ T.icc a b, |g t - w t| ≤ L * ε

/-- Explicit unfolding of `HasHyersUlamStabilityVar1`. -/
theorem hasHyersUlamStabilityVar1_def (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (d f : ℝ → ℝ) :
    HasHyersUlamStabilityVar1 T ha hb hab d f =
      (let S := T.subinterval a b ha hb hab
      ∃ L > 0, ∀ ε > 0, ∀ g : ℝ → ℝ, S.IsCrdDelta g →
        (∀ t ∈ S.kappa, |S.deltaDeriv g t - d t * g t - f t| ≤ ε) →
        ∃ w : ℝ → ℝ, S.IsCrdDelta w ∧
          (∀ t ∈ S.kappa, S.deltaDeriv w t - d t * w t - f t = 0) ∧
          ∀ t ∈ T.icc a b, |g t - w t| ≤ L * ε) := rfl

@[grind =] theorem hasHyersUlamStabilityVar1_iff {T : TimeScale} {a b : ℝ}
    {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} {d f : ℝ → ℝ} :
    HasHyersUlamStabilityVar1 T ha hb hab d f ↔
      let S := T.subinterval a b ha hb hab
      ∃ L > 0, ∀ ε > 0, ∀ g : ℝ → ℝ, S.IsCrdDelta g →
        (∀ t ∈ S.kappa, |S.deltaDeriv g t - d t * g t - f t| ≤ ε) →
        ∃ w : ℝ → ℝ, S.IsCrdDelta w ∧
          (∀ t ∈ S.kappa, S.deltaDeriv w t - d t * w t - f t = 0) ∧
          ∀ t ∈ T.icc a b, |g t - w t| ≤ L * ε := Iff.rfl

/-- Quantifying over `ε > 0` in `HasHyersUlamStabilityVar1` is equivalent to quantifying
over all `ε ≥ 0`, since at `ε = 0` any approximate solution `g` already satisfies the exact
first-order equation on `S.kappa` with zero error `w = g`. -/
theorem hasHyersUlamStabilityVar1_iff_nonneg {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (d f : ℝ → ℝ) :
    HasHyersUlamStabilityVar1 T ha hb hab d f ↔
      let S := T.subinterval a b ha hb hab
      ∃ L > 0, ∀ ε ≥ 0, ∀ g : ℝ → ℝ, S.IsCrdDelta g →
        (∀ t ∈ S.kappa, |S.deltaDeriv g t - d t * g t - f t| ≤ ε) →
        ∃ w : ℝ → ℝ, S.IsCrdDelta w ∧
          (∀ t ∈ S.kappa, S.deltaDeriv w t - d t * w t - f t = 0) ∧
          ∀ t ∈ T.icc a b, |g t - w t| ≤ L * ε := by
  rw [hasHyersUlamStabilityVar1_iff]
  constructor
  · rintro ⟨L, hL, hstab⟩
    refine ⟨L, hL, fun ε hε g hg happrox ↦ ?_⟩
    rcases eq_or_lt_of_le hε with rfl | hpos
    · exact ⟨g, hg, fun t ht ↦ abs_nonpos_iff.mp (happrox t ht), fun t _ ↦ by simp⟩
    · exact hstab ε hpos g hg happrox
  · rintro ⟨L, hL, hstab⟩
    exact ⟨L, hL, fun ε hε ↦ hstab ε hε.le⟩

/-- `HasHyersUlamStabilityVar1` depends only on the values of `d` and `f` on the first
derived set `(T.subinterval a b ha hb hab).kappa`. -/
theorem hasHyersUlamStabilityVar1_congr {T : TimeScale} {a b : ℝ}
    {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} {d₁ d₂ f₁ f₂ : ℝ → ℝ}
    (hd : Set.EqOn d₁ d₂ (T.subinterval a b ha hb hab).kappa)
    (hf : Set.EqOn f₁ f₂ (T.subinterval a b ha hb hab).kappa) :
    HasHyersUlamStabilityVar1 T ha hb hab d₁ f₁ ↔
      HasHyersUlamStabilityVar1 T ha hb hab d₂ f₂ := by
  let S := T.subinterval a b ha hb hab
  have hterm : ∀ y : ℝ → ℝ, ∀ t ∈ S.kappa,
      S.deltaDeriv y t - d₁ t * y t - f₁ t = S.deltaDeriv y t - d₂ t * y t - f₂ t :=
    fun y t ht ↦ by rw [hd ht, hf ht]
  rw [hasHyersUlamStabilityVar1_iff, hasHyersUlamStabilityVar1_iff]
  refine exists_congr fun L ↦ and_congr_right fun _ ↦
    forall₂_congr fun ε _ ↦ forall₂_congr fun g _ ↦ imp_congr ?_ ?_
  · exact forall₂_congr fun t ht ↦ by rw [hterm g t ht]
  · exact exists_congr fun w ↦ and_congr_right fun _ ↦
      and_congr_left fun _ ↦ forall₂_congr fun t ht ↦ by rw [hterm w t ht]

/-- `HasHyersUlamStabilityVar1` is invariant under replacing `d` and `f` by functions
that agree with them on `T.icc a b`. -/
theorem hasHyersUlamStabilityVar1_congr_icc {T : TimeScale} {a b : ℝ}
    {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} {d₁ d₂ f₁ f₂ : ℝ → ℝ}
    (hd : Set.EqOn d₁ d₂ (T.icc a b)) (hf : Set.EqOn f₁ f₂ (T.icc a b)) :
    HasHyersUlamStabilityVar1 T ha hb hab d₁ f₁ ↔
      HasHyersUlamStabilityVar1 T ha hb hab d₂ f₂ := by
  have hsub : (T.subinterval a b ha hb hab).kappa ⊆ T.icc a b :=
    coe_subinterval T a b ha hb hab ▸ (T.subinterval a b ha hb hab).kappa_subset
  exact hasHyersUlamStabilityVar1_congr (hd.mono hsub) (hf.mono hsub)

/-- Hyers–Ulam stability of the inhomogeneous second-order variable-coefficient linear dynamic
equation `x^{ΔΔ}(t) + p(t) * x^Δ(t) + q(t) * x(t) = f(t)` (Eq. (1.4) at `main.tex:145-147`,
Theorem 1.5 at `main.tex:187-199`) on the compact time-scale subinterval
`S = T.subinterval a b ha hb hab`: there exists `K > 0` such that for every `ε > 0` and every
`y ∈ C_rd^{Δ²}[a, b]_𝕋` satisfying `|y^{ΔΔ}(t) + p(t) * y^Δ(t) + q(t) * y(t) - f(t)| ≤ ε` for all
`t ∈ S.kappa2`, there exists `u ∈ C_rd^{Δ²}[a, b]_𝕋` satisfying
`u^{ΔΔ}(t) + p(t) * u^Δ(t) + q(t) * u(t) = f(t)` on `S.kappa2` and `|y(t) - u(t)| ≤ K * ε` on
`T.icc a b`. -/
@[expose, nolint defsWithUnderscore]
def HasHyersUlamStabilityVar2 (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (p q f : ℝ → ℝ) : Prop :=
  let S := T.subinterval a b ha hb hab
  ∃ K > 0, ∀ ε > 0, ∀ y : ℝ → ℝ, S.IsCrdDelta2 y →
    (∀ t ∈ S.kappa2, |S.deltaDeriv2 y t + p t * S.deltaDeriv y t + q t * y t - f t| ≤ ε) →
    ∃ u : ℝ → ℝ, S.IsCrdDelta2 u ∧
      (∀ t ∈ S.kappa2, S.deltaDeriv2 u t + p t * S.deltaDeriv u t + q t * u t = f t) ∧
      ∀ t ∈ T.icc a b, |y t - u t| ≤ K * ε

/-- Explicit unfolding of `HasHyersUlamStabilityVar2`. -/
theorem hasHyersUlamStabilityVar2_def (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) (p q f : ℝ → ℝ) :
    HasHyersUlamStabilityVar2 T ha hb hab p q f =
      (let S := T.subinterval a b ha hb hab
      ∃ K > 0, ∀ ε > 0, ∀ y : ℝ → ℝ, S.IsCrdDelta2 y →
        (∀ t ∈ S.kappa2, |S.deltaDeriv2 y t + p t * S.deltaDeriv y t + q t * y t - f t| ≤ ε) →
        ∃ u : ℝ → ℝ, S.IsCrdDelta2 u ∧
          (∀ t ∈ S.kappa2, S.deltaDeriv2 u t + p t * S.deltaDeriv u t + q t * u t = f t) ∧
          ∀ t ∈ T.icc a b, |y t - u t| ≤ K * ε) := rfl

/-- Equivalence unfolding of `HasHyersUlamStabilityVar2`. -/
@[grind =] theorem hasHyersUlamStabilityVar2_iff {T : TimeScale} {a b : ℝ}
    {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} {p q f : ℝ → ℝ} :
    HasHyersUlamStabilityVar2 T ha hb hab p q f ↔
      let S := T.subinterval a b ha hb hab
      ∃ K > 0, ∀ ε > 0, ∀ y : ℝ → ℝ, S.IsCrdDelta2 y →
        (∀ t ∈ S.kappa2, |S.deltaDeriv2 y t + p t * S.deltaDeriv y t + q t * y t - f t| ≤ ε) →
        ∃ u : ℝ → ℝ, S.IsCrdDelta2 u ∧
          (∀ t ∈ S.kappa2, S.deltaDeriv2 u t + p t * S.deltaDeriv u t + q t * u t = f t) ∧
          ∀ t ∈ T.icc a b, |y t - u t| ≤ K * ε := Iff.rfl

/-- Quantifying over `ε > 0` in `HasHyersUlamStabilityVar2` is equivalent to quantifying
over all `ε ≥ 0`, since at `ε = 0` any approximate solution `y` already satisfies the exact
second-order equation on `S.kappa2` with zero error `u = y`. -/
theorem hasHyersUlamStabilityVar2_iff_nonneg {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (p q f : ℝ → ℝ) :
    HasHyersUlamStabilityVar2 T ha hb hab p q f ↔
      let S := T.subinterval a b ha hb hab
      ∃ K > 0, ∀ ε ≥ 0, ∀ y : ℝ → ℝ, S.IsCrdDelta2 y →
        (∀ t ∈ S.kappa2, |S.deltaDeriv2 y t + p t * S.deltaDeriv y t + q t * y t - f t| ≤ ε) →
        ∃ u : ℝ → ℝ, S.IsCrdDelta2 u ∧
          (∀ t ∈ S.kappa2, S.deltaDeriv2 u t + p t * S.deltaDeriv u t + q t * u t = f t) ∧
          ∀ t ∈ T.icc a b, |y t - u t| ≤ K * ε := by
  rw [hasHyersUlamStabilityVar2_iff]
  constructor
  · rintro ⟨K, hK, hstab⟩
    refine ⟨K, hK, fun ε hε y hy happrox ↦ ?_⟩
    rcases eq_or_lt_of_le hε with rfl | hpos
    · exact ⟨y, hy, fun t ht ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (happrox t ht)),
        fun t _ ↦ by simp⟩
    · exact hstab ε hpos y hy happrox
  · rintro ⟨K, hK, hstab⟩
    exact ⟨K, hK, fun ε hε ↦ hstab ε hε.le⟩

/-- Specializing `HasHyersUlamStabilityVar2` to constant coefficient functions
`p = fun _ ↦ α` and `q = fun _ ↦ β` recovers `HasHyersUlamStabilityConstInhom2`. -/
@[simp] theorem hasHyersUlamStabilityVar2_const_iff {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (α β : ℝ) (f : ℝ → ℝ) :
    HasHyersUlamStabilityVar2 T ha hb hab (fun _ ↦ α) (fun _ ↦ β) f ↔
      HasHyersUlamStabilityConstInhom2 T ha hb hab α β f := Iff.rfl

/-- `HasHyersUlamStabilityVar2` depends only on the values of `p`, `q`, and `f` on the
second derived set `(T.subinterval a b ha hb hab).kappa2`. -/
theorem hasHyersUlamStabilityVar2_congr {T : TimeScale} {a b : ℝ}
    {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} {p₁ p₂ q₁ q₂ f₁ f₂ : ℝ → ℝ}
    (hp : Set.EqOn p₁ p₂ (T.subinterval a b ha hb hab).kappa2)
    (hq : Set.EqOn q₁ q₂ (T.subinterval a b ha hb hab).kappa2)
    (hf : Set.EqOn f₁ f₂ (T.subinterval a b ha hb hab).kappa2) :
    HasHyersUlamStabilityVar2 T ha hb hab p₁ q₁ f₁ ↔
      HasHyersUlamStabilityVar2 T ha hb hab p₂ q₂ f₂ := by
  let S := T.subinterval a b ha hb hab
  have hlhs : ∀ y : ℝ → ℝ, ∀ t ∈ S.kappa2,
      S.deltaDeriv2 y t + p₁ t * S.deltaDeriv y t + q₁ t * y t =
        S.deltaDeriv2 y t + p₂ t * S.deltaDeriv y t + q₂ t * y t :=
    fun y t ht ↦ by rw [hp ht, hq ht]
  rw [hasHyersUlamStabilityVar2_iff, hasHyersUlamStabilityVar2_iff]
  refine exists_congr fun K ↦ and_congr_right fun _ ↦
    forall₂_congr fun ε _ ↦ forall₂_congr fun y _ ↦ imp_congr ?_ ?_
  · exact forall₂_congr fun t ht ↦ by rw [hlhs y t ht, hf ht]
  · exact exists_congr fun u ↦ and_congr_right fun _ ↦
      and_congr_left fun _ ↦ forall₂_congr fun t ht ↦ by rw [hlhs u t ht, hf ht]

/-- `HasHyersUlamStabilityVar2` is invariant under replacing `p`, `q`, and `f` by
functions that agree with them on `T.icc a b`. -/
theorem hasHyersUlamStabilityVar2_congr_icc {T : TimeScale} {a b : ℝ}
    {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} {p₁ p₂ q₁ q₂ f₁ f₂ : ℝ → ℝ}
    (hp : Set.EqOn p₁ p₂ (T.icc a b))
    (hq : Set.EqOn q₁ q₂ (T.icc a b))
    (hf : Set.EqOn f₁ f₂ (T.icc a b)) :
    HasHyersUlamStabilityVar2 T ha hb hab p₁ q₁ f₁ ↔
      HasHyersUlamStabilityVar2 T ha hb hab p₂ q₂ f₂ := by
  have hsub : (T.subinterval a b ha hb hab).kappa2 ⊆ T.icc a b :=
    coe_subinterval T a b ha hb hab ▸ (T.subinterval a b ha hb hab).kappa2_subset
  exact hasHyersUlamStabilityVar2_congr (hp.mono hsub) (hq.mono hsub) (hf.mono hsub)

/-- Specializing `HasHyersUlamStabilityConstInhom2` to zero forcing `f = fun _ ↦ 0`
recovers `HasHyersUlamStabilityConst2`. -/
@[simp] theorem hasHyersUlamStabilityConstInhom2_zero_iff {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (α β : ℝ) :
    HasHyersUlamStabilityConstInhom2 T ha hb hab α β (fun _ ↦ 0) ↔
      HasHyersUlamStabilityConst2 T ha hb hab α β := by
  simp only [hasHyersUlamStabilityConstInhom2_iff, hasHyersUlamStabilityConst2_iff, sub_zero]

/-- Quantifying over `ε > 0` in `HasHyersUlamStabilityConstInhom2` is equivalent to
quantifying over all `ε ≥ 0`. -/
theorem hasHyersUlamStabilityConstInhom2_iff_nonneg {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (α β : ℝ) (f : ℝ → ℝ) :
    HasHyersUlamStabilityConstInhom2 T ha hb hab α β f ↔
      let S := T.subinterval a b ha hb hab
      ∃ K > 0, ∀ ε ≥ 0, ∀ y : ℝ → ℝ, S.IsCrdDelta2 y →
        (∀ t ∈ S.kappa2, |S.deltaDeriv2 y t + α * S.deltaDeriv y t + β * y t - f t| ≤ ε) →
        ∃ u : ℝ → ℝ, S.IsCrdDelta2 u ∧
          (∀ t ∈ S.kappa2, S.deltaDeriv2 u t + α * S.deltaDeriv u t + β * u t = f t) ∧
          ∀ t ∈ T.icc a b, |y t - u t| ≤ K * ε :=
  hasHyersUlamStabilityVar2_iff_nonneg ha hb hab (fun _ ↦ α) (fun _ ↦ β) f

/-- Quantifying over `ε > 0` in `HasHyersUlamStabilityConst2` is equivalent to
quantifying over all `ε ≥ 0`, since at `ε = 0` taking `u = y` solves the homogeneous equation with
zero error. -/
theorem hasHyersUlamStabilityConst2_iff_nonneg {T : TimeScale} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (α β : ℝ) :
    HasHyersUlamStabilityConst2 T ha hb hab α β ↔
      let S := T.subinterval a b ha hb hab
      ∃ K > 0, ∀ ε ≥ 0, ∀ y : ℝ → ℝ, S.IsCrdDelta2 y →
        (∀ t ∈ S.kappa2, |S.deltaDeriv2 y t + α * S.deltaDeriv y t + β * y t| ≤ ε) →
        ∃ u : ℝ → ℝ, S.IsCrdDelta2 u ∧
          (∀ t ∈ S.kappa2, S.deltaDeriv2 u t + α * S.deltaDeriv u t + β * u t = 0) ∧
          ∀ t ∈ T.icc a b, |y t - u t| ≤ K * ε := by
  rw [← hasHyersUlamStabilityConstInhom2_zero_iff, hasHyersUlamStabilityConstInhom2_iff_nonneg]
  simp only [sub_zero]

/-- `HasHyersUlamStabilityConstInhom2` depends only on the values of `f` on
`(T.subinterval a b ha hb hab).kappa2`. -/
theorem hasHyersUlamStabilityConstInhom2_congr {T : TimeScale} {a b : ℝ}
    {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} {α β : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf : Set.EqOn f₁ f₂ (T.subinterval a b ha hb hab).kappa2) :
    HasHyersUlamStabilityConstInhom2 T ha hb hab α β f₁ ↔
      HasHyersUlamStabilityConstInhom2 T ha hb hab α β f₂ :=
  hasHyersUlamStabilityVar2_congr (Set.eqOn_refl _ _) (Set.eqOn_refl _ _) hf

/-- `HasHyersUlamStabilityConstInhom2` is invariant under replacing `f` by a function
that agrees with `f` on `T.icc a b`. -/
theorem hasHyersUlamStabilityConstInhom2_congr_icc {T : TimeScale} {a b : ℝ}
    {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} {α β : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf : Set.EqOn f₁ f₂ (T.icc a b)) :
    HasHyersUlamStabilityConstInhom2 T ha hb hab α β f₁ ↔
      HasHyersUlamStabilityConstInhom2 T ha hb hab α β f₂ :=
  hasHyersUlamStabilityVar2_congr_icc (Set.eqOn_refl _ _) (Set.eqOn_refl _ _) hf

/-! ### 3. Degenerate derived-domain base cases -/

/-- When the first derived set `(T.subinterval a b ha hb hab).kappa` is empty (for instance on a
singleton subinterval `a = b`), first-order Hyers–Ulam stability holds vacuously with constant
`L = 1` and exact witness `w = g`. -/
theorem hasHyersUlamStabilityVar1_of_kappa_eq_empty {T : TimeScale} {a b : ℝ}
    {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} (d f : ℝ → ℝ)
    (hemp : (T.subinterval a b ha hb hab).kappa = ∅) :
    HasHyersUlamStabilityVar1 T ha hb hab d f := by
  rw [hasHyersUlamStabilityVar1_iff]
  refine ⟨1, zero_lt_one, fun ε hε g hg _happrox ↦ ⟨g, hg, ?_, fun t _ht ↦ ?_⟩⟩
  · simp [hemp]
  · simp [hε.le]

/-- When the second derived set `(T.subinterval a b ha hb hab).kappa2` is empty (for instance when
`a = b` or when `[a, b]_𝕋` consists of at most two discrete points), second-order Hyers–Ulam
stability holds vacuously with constant `K = 1` and exact witness `u = y`. -/
theorem hasHyersUlamStabilityVar2_of_kappa2_eq_empty {T : TimeScale} {a b : ℝ}
    {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} (p q f : ℝ → ℝ)
    (hemp : (T.subinterval a b ha hb hab).kappa2 = ∅) :
    HasHyersUlamStabilityVar2 T ha hb hab p q f := by
  rw [hasHyersUlamStabilityVar2_iff]
  refine ⟨1, zero_lt_one, fun ε hε y hy _happrox ↦ ⟨y, hy, ?_, fun t _ht ↦ ?_⟩⟩
  · simp [hemp]
  · simp [hε.le]

/-- Inhomogeneous constant-coefficient second-order Hyers–Ulam stability holds whenever
`(T.subinterval a b ha hb hab).kappa2 = ∅`. -/
theorem hasHyersUlamStabilityConstInhom2_of_kappa2_eq_empty {T : TimeScale} {a b : ℝ}
    {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} (α β : ℝ) (f : ℝ → ℝ)
    (hemp : (T.subinterval a b ha hb hab).kappa2 = ∅) :
    HasHyersUlamStabilityConstInhom2 T ha hb hab α β f :=
  hasHyersUlamStabilityVar2_of_kappa2_eq_empty (fun _ ↦ α) (fun _ ↦ β) f hemp

/-- Homogeneous constant-coefficient second-order Hyers–Ulam stability holds whenever
`(T.subinterval a b ha hb hab).kappa2 = ∅`. -/
theorem hasHyersUlamStabilityConst2_of_kappa2_eq_empty {T : TimeScale} {a b : ℝ}
    {ha : a ∈ T} {hb : b ∈ T} {hab : a ≤ b} (α β : ℝ)
    (hemp : (T.subinterval a b ha hb hab).kappa2 = ∅) :
    HasHyersUlamStabilityConst2 T ha hb hab α β :=
  (hasHyersUlamStabilityConstInhom2_zero_iff ha hb hab α β).mp
    (hasHyersUlamStabilityConstInhom2_of_kappa2_eq_empty α β (fun _ ↦ 0) hemp)

/-- The first derived set of a singleton subinterval `[a, a]_𝕋` is empty. -/
@[simp] theorem kappa_subinterval_self {T : TimeScale} {a : ℝ} (ha : a ∈ T) :
    (T.subinterval a a ha ha le_rfl).kappa = ∅ := by
  ext t
  simp only [mem_kappa_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ht, ⟨s, hs, hts⟩ | hld⟩
  · obtain ⟨-, hat, hta⟩ := mem_subinterval_iff.mp ht
    obtain ⟨-, has, hsa⟩ := mem_subinterval_iff.mp hs
    linarith [Set.mem_Ioi.mp hts]
  · obtain ⟨-, hat, hta⟩ := mem_subinterval_iff.mp ht
    rcases (isLeftDense_iff.mp hld).2.1 with ⟨s, hs, hst⟩
    obtain ⟨-, has, hsa⟩ := mem_subinterval_iff.mp hs
    linarith [Set.mem_Iio.mp hst]

/-- The second derived set of a singleton subinterval `[a, a]_𝕋` is empty. -/
@[simp] theorem kappa2_subinterval_self {T : TimeScale} {a : ℝ} (ha : a ∈ T) :
    (T.subinterval a a ha ha le_rfl).kappa2 = ∅ :=
  Set.eq_empty_of_subset (T.subinterval a a ha ha le_rfl).kappa2_subset_kappa
    (kappa_subinterval_self ha)

/-- Every first-order linear dynamic equation is Hyers–Ulam stable on a singleton subinterval
`[a, a]_𝕋`. -/
theorem hasHyersUlamStabilityVar1_self {T : TimeScale} {a : ℝ} (ha : a ∈ T) (d f : ℝ → ℝ) :
    HasHyersUlamStabilityVar1 T ha ha le_rfl d f :=
  hasHyersUlamStabilityVar1_of_kappa_eq_empty d f (kappa_subinterval_self ha)

/-- Every second-order linear dynamic equation is Hyers–Ulam stable on a singleton subinterval
`[a, a]_𝕋`. -/
theorem hasHyersUlamStabilityVar2_self {T : TimeScale} {a : ℝ} (ha : a ∈ T) (p q f : ℝ → ℝ) :
    HasHyersUlamStabilityVar2 T ha ha le_rfl p q f :=
  hasHyersUlamStabilityVar2_of_kappa2_eq_empty p q f (kappa2_subinterval_self ha)

/-! ### 4. Characteristic quadratic equation with two distinct positive roots -/

/-- The characteristic quadratic equation `λ ^ 2 + α * λ + β = 0` admits two distinct strictly
positive real roots `r₁ > 0` and `r₂ > 0` (`r₁ ≠ r₂`). -/
@[expose, nolint defsWithUnderscore]
def HasTwoDistinctPosRoots (α β : ℝ) : Prop :=
  ∃ r₁ > 0, ∃ r₂ > 0, r₁ ≠ r₂ ∧ r₁ ^ 2 + α * r₁ + β = 0 ∧ r₂ ^ 2 + α * r₂ + β = 0

/-- Explicit unfolding of `HasTwoDistinctPosRoots`. -/
theorem hasTwoDistinctPosRoots_def (α β : ℝ) :
    HasTwoDistinctPosRoots α β =
      (∃ r₁ > 0, ∃ r₂ > 0, r₁ ≠ r₂ ∧ r₁ ^ 2 + α * r₁ + β = 0 ∧ r₂ ^ 2 + α * r₂ + β = 0) := rfl

@[grind =] theorem hasTwoDistinctPosRoots_iff {α β : ℝ} :
    HasTwoDistinctPosRoots α β ↔
      ∃ r₁ > 0, ∃ r₂ > 0, r₁ ≠ r₂ ∧ r₁ ^ 2 + α * r₁ + β = 0 ∧ r₂ ^ 2 + α * r₂ + β = 0 := Iff.rfl

/-- Vieta's formulas for a monic quadratic equation `r ^ 2 + α * r + β = 0` with two distinct real
roots `r₁ ≠ r₂`: their sum equals `-α` and their product equals `β`. -/
theorem vieta_of_two_roots {α β r₁ r₂ : ℝ} (hne : r₁ ≠ r₂)
    (hr₁ : r₁ ^ 2 + α * r₁ + β = 0) (hr₂ : r₂ ^ 2 + α * r₂ + β = 0) :
    r₁ + r₂ = -α ∧ r₁ * r₂ = β := by
  have hfac : (r₁ - r₂) * (r₁ + r₂ + α) = 0 := by
    linear_combination hr₁ - hr₂
  have hsum_zero : r₁ + r₂ + α = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hsum : r₁ + r₂ = -α := by linarith
  have hprod : r₁ * r₂ = β := by
    linear_combination r₁ * hsum_zero - hr₁
  exact ⟨hsum, hprod⟩

/-- `HasTwoDistinctPosRoots α β` is equivalent to the existence of two distinct positive
real numbers `r₁, r₂ > 0` with Vieta relations `r₁ + r₂ = -α` and `r₁ * r₂ = β`. -/
theorem hasTwoDistinctPosRoots_iff_vieta {α β : ℝ} :
    HasTwoDistinctPosRoots α β ↔
      ∃ r₁ > 0, ∃ r₂ > 0, r₁ ≠ r₂ ∧ r₁ + r₂ = -α ∧ r₁ * r₂ = β := by
  rw [hasTwoDistinctPosRoots_iff]
  constructor
  · rintro ⟨r₁, hr₁_pos, r₂, hr₂_pos, hne, hr₁, hr₂⟩
    obtain ⟨hsum, hprod⟩ := vieta_of_two_roots hne hr₁ hr₂
    exact ⟨r₁, hr₁_pos, r₂, hr₂_pos, hne, hsum, hprod⟩
  · rintro ⟨r₁, hr₁_pos, r₂, hr₂_pos, hne, hsum, hprod⟩
    refine ⟨r₁, hr₁_pos, r₂, hr₂_pos, hne, ?_, ?_⟩
    · linear_combination r₁ * hsum - hprod
    · linear_combination r₂ * hsum - hprod

/-- Any pair `(α, β)` satisfying `HasTwoDistinctPosRoots α β` admits strictly ordered
positive roots `0 < r₁ < r₂` together with both quadratic root equations and Vieta relations. -/
theorem HasTwoDistinctPosRoots.exists_lt {α β : ℝ} (h : HasTwoDistinctPosRoots α β) :
    ∃ r₁ > 0, ∃ r₂ > 0, r₁ < r₂ ∧
      r₁ ^ 2 + α * r₁ + β = 0 ∧ r₂ ^ 2 + α * r₂ + β = 0 ∧
      r₁ + r₂ = -α ∧ r₁ * r₂ = β := by
  rcases hasTwoDistinctPosRoots_iff.mp h with ⟨r₁, hr₁_pos, r₂, hr₂_pos, hne, hr₁, hr₂⟩
  obtain ⟨hsum, hprod⟩ := vieta_of_two_roots hne hr₁ hr₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨r₁, hr₁_pos, r₂, hr₂_pos, hlt, hr₁, hr₂, hsum, hprod⟩
  · exact ⟨r₂, hr₂_pos, r₁, hr₁_pos, hgt, hr₂, hr₁, by linarith, by linarith⟩

/-- Discriminant and sign characterization of `HasTwoDistinctPosRoots`: the quadratic
`λ ^ 2 + α * λ + β = 0` has two distinct positive real roots if and only if `α < 0`, `0 < β`, and
`0 < α ^ 2 - 4 * β`. -/
theorem hasTwoDistinctPosRoots_iff_discriminant {α β : ℝ} :
    HasTwoDistinctPosRoots α β ↔ α < 0 ∧ 0 < β ∧ 0 < α ^ 2 - 4 * β := by
  constructor
  · intro h
    rcases hasTwoDistinctPosRoots_iff_vieta.mp h with ⟨r₁, hr₁, r₂, hr₂, hne, hsum, hprod⟩
    have hα : α < 0 := by linarith
    have hβ : 0 < β := hprod ▸ mul_pos hr₁ hr₂
    have hdisc_eq : α ^ 2 - 4 * β = (r₁ - r₂) ^ 2 := by
      have hα_eq : α = -(r₁ + r₂) := by linarith
      rw [hα_eq, ← hprod]
      ring
    exact ⟨hα, hβ, hdisc_eq ▸ sq_pos_of_ne_zero (sub_ne_zero.mpr hne)⟩
  · rintro ⟨hα, hβ, hdisc⟩
    rw [hasTwoDistinctPosRoots_iff]
    let s := Real.sqrt (α ^ 2 - 4 * β)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
    have hs_sq : s ^ 2 = α ^ 2 - 4 * β := Real.sq_sqrt hdisc.le
    have hs_lt : s < -α := by nlinarith
    refine ⟨(-α - s) / 2, by linarith, (-α + s) / 2, by linarith, by linarith, ?_, ?_⟩
    · linear_combination hs_sq / 4
    · linear_combination hs_sq / 4

/-- Positive benchmark: `λ ^ 2 - 3 * λ + 2 = 0` has two distinct positive roots (`1` and `2`). -/
theorem hasTwoDistinctPosRoots_neg_three_two : HasTwoDistinctPosRoots (-3) 2 := by
  rw [hasTwoDistinctPosRoots_iff_discriminant]
  norm_num

/-- Sharpness of `0 < α ^ 2 - 4 * β`: `λ ^ 2 - 2 * λ + 1 = 0` has `α < 0` and `0 < β`, but only a
repeated positive root `1` (`α ^ 2 - 4 * β = 0`). -/
theorem not_hasTwoDistinctPosRoots_neg_two_one : ¬ HasTwoDistinctPosRoots (-2) 1 := by
  rw [hasTwoDistinctPosRoots_iff_discriminant]
  norm_num

/-- Sharpness of `α < 0`: `λ ^ 2 + 3 * λ + 2 = 0` has `0 < β` and `0 < α ^ 2 - 4 * β`, but its
distinct roots `-1` and `-2` are negative (`α > 0`). -/
theorem not_hasTwoDistinctPosRoots_three_two : ¬ HasTwoDistinctPosRoots 3 2 := by
  rw [hasTwoDistinctPosRoots_iff_discriminant]
  norm_num

/-- Sharpness of `0 < β`: `λ ^ 2 - λ - 2 = 0` has `α < 0` and `0 < α ^ 2 - 4 * β`, but roots `2`
and `-1` of opposite sign (`β < 0`). -/
theorem not_hasTwoDistinctPosRoots_neg_one_neg_two : ¬ HasTwoDistinctPosRoots (-1) (-2) := by
  rw [hasTwoDistinctPosRoots_iff_discriminant]
  norm_num

end Papers.arxiv_1008_3726
