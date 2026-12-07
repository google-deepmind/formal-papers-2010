module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hichem Hajaiej, "On the necessity of the
   assumptions used to prove Hardy-Littlewood and Riesz Rearrangement Inequalities",
   arXiv:1003.3166 (v1), https://arxiv.org/abs/1003.3166. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Supermodularity on the Nonnegative Orthant and Schwarz Symmetrization

This module establishes the foundational definitions and preliminaries for Hichem Hajaiej's
paper on the necessity of supermodularity and kernel monotonicity for the generalized
Hardy--Littlewood and Riesz rearrangement inequalities (`arXiv:1003.3166v1`), formalized under
standard Lean axioms.

## Main declarations

* `nonnegOrthant`: the closed nonnegative orthant in `Fin m → ℝ`.
* `IsSupermodularOrthant`, `IsStrictlySupermodularOrthant`: discrete second-difference
  supermodularity and strict supermodularity on the nonnegative orthant.
* `VanishesOnHyperplanes`: vanishing on coordinate hyperplanes in the nonnegative orthant.
* `IsSupermodularBivariate`, `VanishesOnAxes`: two-variable formulations and equivalence with
  the `Fin 2` orthant predicates.
* `c2_isSupermodularOrthant_iff_mixedPartial_nonneg`: characterization of supermodularity for
  `C²` functions in terms of nonnegativity of mixed partial derivatives.
* `VanishesAtInfinity`: nonnegative measurable functions on `EuclideanSpace ℝ (Fin n)` whose
  strict superlevel sets at positive height have finite Lebesgue measure.
* `schwarzRearrReal`: real-valued Schwarz symmetric decreasing rearrangement, with equimeasurability
  and explicit formulas on indicator, two-step, two-ball, and annular-ball test functions.
* `exists_disjoint_balls_equal_pos_volume`: existence of disjoint measurable sets of equal finite
  positive measure in positive dimension.
* Benchmark verifications for multiplication and negated multiplication.

## Source correspondence

* Equation (1.1) (`main.tex:96-106`): `IsSupermodularOrthant`.
* Equation (1.2) (`main.tex:111-115`): `c2_isSupermodularOrthant_iff_mixedPartial_nonneg`.
* Section 2 (`main.tex:218-255`): `VanishesAtInfinity`, `schwarzRearrReal`, and step-function
  rearrangement formulas.
* Equations (3.3) and (3.5) (`main.tex:336-358`): `VanishesOnAxes`, `IsSupermodularBivariate`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace Papers.arxiv_1003_3166

/-! ### Orthant, Supermodularity, and Hyperplane Vanishing -/

/-- The nonnegative orthant `{y : Fin m → ℝ | ∀ k, 0 ≤ y k}`. -/
@[expose]
def nonnegOrthant (m : ℕ) : Set (Fin m → ℝ) := {y | ∀ k, 0 ≤ y k}

/-- Definitional equation for `nonnegOrthant`. -/
theorem nonnegOrthant_def (m : ℕ) : nonnegOrthant m = {y | ∀ k, 0 ≤ y k} := rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {m : ℕ} {y : Fin m → ℝ} :
    y ∈ nonnegOrthant m ↔ ∀ k, 0 ≤ y k :=
  Iff.rfl

/-- A real-valued function on `Fin m → ℝ` is supermodular on the nonnegative orthant
(Equation (1.1), `main.tex:96-106`) if every mixed forward second difference in distinct coordinate
directions is nonnegative. -/
@[expose]
def IsSupermodularOrthant {m : ℕ} (F : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃y : Fin m → ℝ⦄, y ∈ nonnegOrthant m →
    ∀ ⦃h k : ℝ⦄, 0 < h → 0 < k →
      F (y + h • Pi.single i 1) + F (y + k • Pi.single j 1) ≤
        F (y + h • Pi.single i 1 + k • Pi.single j 1) + F y

/-- Definitional equation for `IsSupermodularOrthant`. -/
theorem isSupermodularOrthant_def {m : ℕ} (F : (Fin m → ℝ) → ℝ) :
    IsSupermodularOrthant F =
      (∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃y : Fin m → ℝ⦄, y ∈ nonnegOrthant m →
        ∀ ⦃h k : ℝ⦄, 0 < h → 0 < k →
          F (y + h • Pi.single i 1) + F (y + k • Pi.single j 1) ≤
            F (y + h • Pi.single i 1 + k • Pi.single j 1) + F y) :=
  rfl

/-- Characterization of `IsSupermodularOrthant`. -/
@[simp, grind =]
theorem isSupermodularOrthant_iff {m : ℕ} (F : (Fin m → ℝ) → ℝ) :
    IsSupermodularOrthant F ↔
      ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃y : Fin m → ℝ⦄, (∀ k, 0 ≤ y k) →
        ∀ ⦃h k : ℝ⦄, 0 < h → 0 < k →
          F (y + h • Pi.single i 1) + F (y + k • Pi.single j 1) ≤
            F (y + h • Pi.single i 1 + k • Pi.single j 1) + F y :=
  Iff.rfl

/-- A real-valued function on `Fin m → ℝ` is strictly supermodular on the nonnegative orthant
(`main.tex:212-214, 318-323`) if every mixed forward second difference in distinct coordinate
directions is strictly positive. -/
@[expose]
def IsStrictlySupermodularOrthant {m : ℕ} (F : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃y : Fin m → ℝ⦄, y ∈ nonnegOrthant m →
    ∀ ⦃h k : ℝ⦄, 0 < h → 0 < k →
      F (y + h • Pi.single i 1) + F (y + k • Pi.single j 1) <
        F (y + h • Pi.single i 1 + k • Pi.single j 1) + F y

/-- Definitional equation for `IsStrictlySupermodularOrthant`. -/
theorem isStrictlySupermodularOrthant_def {m : ℕ} (F : (Fin m → ℝ) → ℝ) :
    IsStrictlySupermodularOrthant F =
      (∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃y : Fin m → ℝ⦄, y ∈ nonnegOrthant m →
        ∀ ⦃h k : ℝ⦄, 0 < h → 0 < k →
          F (y + h • Pi.single i 1) + F (y + k • Pi.single j 1) <
            F (y + h • Pi.single i 1 + k • Pi.single j 1) + F y) :=
  rfl

/-- Characterization of `IsStrictlySupermodularOrthant`. -/
@[simp, grind =]
theorem isStrictlySupermodularOrthant_iff {m : ℕ} (F : (Fin m → ℝ) → ℝ) :
    IsStrictlySupermodularOrthant F ↔
      ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃y : Fin m → ℝ⦄, (∀ k, 0 ≤ y k) →
        ∀ ⦃h k : ℝ⦄, 0 < h → 0 < k →
          F (y + h • Pi.single i 1) + F (y + k • Pi.single j 1) <
            F (y + h • Pi.single i 1 + k • Pi.single j 1) + F y :=
  Iff.rfl

/-- Strict supermodularity implies supermodularity on the nonnegative orthant. -/
theorem IsStrictlySupermodularOrthant.isSupermodularOrthant {m : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF : IsStrictlySupermodularOrthant F) : IsSupermodularOrthant F :=
  fun _ _ hij _ hy _ _ hh hk ↦ (hF hij hy hh hk).le

/-- A function vanishes on hyperplanes (`main.tex:264-265`) if it vanishes at every point of the
nonnegative orthant having at least one zero coordinate. -/
@[expose]
def VanishesOnHyperplanes {m : ℕ} (F : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ y : Fin m → ℝ, y ∈ nonnegOrthant m → (∃ k : Fin m, y k = 0) → F y = 0

/-- Definitional equation for `VanishesOnHyperplanes`. -/
theorem vanishesOnHyperplanes_def {m : ℕ} (F : (Fin m → ℝ) → ℝ) :
    VanishesOnHyperplanes F =
      (∀ y : Fin m → ℝ, y ∈ nonnegOrthant m → (∃ k : Fin m, y k = 0) → F y = 0) :=
  rfl

/-- Characterization of `VanishesOnHyperplanes`. -/
@[simp, grind =]
theorem vanishesOnHyperplanes_iff {m : ℕ} (F : (Fin m → ℝ) → ℝ) :
    VanishesOnHyperplanes F ↔
      ∀ y : Fin m → ℝ, (∀ k, 0 ≤ y k) → (∃ k : Fin m, y k = 0) → F y = 0 :=
  Iff.rfl

/-- A two-variable function `Ψ : ℝ → ℝ → ℝ` is supermodular on the nonnegative quadrant
(Equation (3.5), `main.tex:353-358`) if every mixed difference on nonnegative increments is
nonnegative. -/
@[expose]
def IsSupermodularBivariate (Ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃a a' b b' : ℝ⦄, 0 ≤ a → 0 ≤ a' → 0 ≤ b → 0 ≤ b' →
    0 ≤ Ψ (a + a') (b + b') - Ψ (a + a') b - Ψ a (b + b') + Ψ a b

/-- Definitional equation for `IsSupermodularBivariate`. -/
theorem isSupermodularBivariate_def (Ψ : ℝ → ℝ → ℝ) :
    IsSupermodularBivariate Ψ =
      (∀ ⦃a a' b b' : ℝ⦄, 0 ≤ a → 0 ≤ a' → 0 ≤ b → 0 ≤ b' →
        0 ≤ Ψ (a + a') (b + b') - Ψ (a + a') b - Ψ a (b + b') + Ψ a b) :=
  rfl

/-- Characterization of `IsSupermodularBivariate`. -/
@[simp, grind =]
theorem isSupermodularBivariate_iff (Ψ : ℝ → ℝ → ℝ) :
    IsSupermodularBivariate Ψ ↔
      ∀ ⦃a a' b b' : ℝ⦄, 0 ≤ a → 0 ≤ a' → 0 ≤ b → 0 ≤ b' →
        0 ≤ Ψ (a + a') (b + b') - Ψ (a + a') b - Ψ a (b + b') + Ψ a b :=
  Iff.rfl

/-- Rearranged inequality form of `IsSupermodularBivariate`. -/
theorem isSupermodularBivariate_iff_le {Ψ : ℝ → ℝ → ℝ} :
    IsSupermodularBivariate Ψ ↔
      ∀ ⦃a a' b b' : ℝ⦄, 0 ≤ a → 0 ≤ a' → 0 ≤ b → 0 ≤ b' →
        Ψ (a + a') b + Ψ a (b + b') ≤ Ψ (a + a') (b + b') + Ψ a b := by
  simp only [isSupermodularBivariate_def]
  constructor <;> intro h a a' b b' ha ha' hb hb' <;> linarith [h ha ha' hb hb']

/-- Ordered-pair inequality form of `IsSupermodularBivariate`. -/
theorem isSupermodularBivariate_iff_le_of_le {Ψ : ℝ → ℝ → ℝ} :
    IsSupermodularBivariate Ψ ↔
      ∀ ⦃a₁ a₂ b₁ b₂ : ℝ⦄, 0 ≤ a₁ → a₁ ≤ a₂ → 0 ≤ b₁ → b₁ ≤ b₂ →
        Ψ a₂ b₁ + Ψ a₁ b₂ ≤ Ψ a₂ b₂ + Ψ a₁ b₁ := by
  rw [isSupermodularBivariate_iff_le]
  constructor
  · intro h a₁ a₂ b₁ b₂ ha₁ ha₁₂ hb₁ hb₁₂
    have h' := h ha₁ (sub_nonneg.2 ha₁₂) hb₁ (sub_nonneg.2 hb₁₂)
    have ha : a₁ + (a₂ - a₁) = a₂ := by ring
    have hb : b₁ + (b₂ - b₁) = b₂ := by ring
    rwa [ha, hb] at h'
  · intro h a a' b b' ha ha' hb hb'
    exact h ha (le_add_of_nonneg_right ha') hb (le_add_of_nonneg_right hb')

/-- Bivariate supermodularity on the nonnegative quadrant is equivalent to orthant supermodularity
of the induced function on `Fin 2 → ℝ`. -/
theorem isSupermodularBivariate_iff_isSupermodularOrthant (Ψ : ℝ → ℝ → ℝ) :
    IsSupermodularBivariate Ψ ↔
      IsSupermodularOrthant (fun y : Fin 2 → ℝ ↦ Ψ (y 0) (y 1)) := by
  rw [isSupermodularBivariate_iff_le]
  constructor
  · intro h i j hij y hy a' b' ha' hb'
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa [Fin.isValue] using h (hy 0) ha'.le (hy 1) hb'.le
    · simpa [Fin.isValue, add_comm] using h (hy 0) hb'.le (hy 1) ha'.le
    · exact absurd rfl hij
  · intro h a a' b b' ha ha' hb hb'
    rcases eq_or_lt_of_le ha' with rfl | ha'_pos
    · simp [add_comm]
    rcases eq_or_lt_of_le hb' with rfl | hb'_pos
    · simp [add_comm]
    let y : Fin 2 → ℝ := fun k ↦ if k = 0 then a else b
    have hy : y ∈ nonnegOrthant 2 := by
      intro k
      fin_cases k <;> simp [y, ha, hb]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hres := h h01 hy ha'_pos hb'_pos
    simpa [y] using hres

/-- A two-variable function vanishes on the nonnegative coordinate axes (Equation (3.3),
`main.tex:336-339`) if `Ψ u 0 = 0` and `Ψ 0 v = 0` for all nonnegative `u` and `v`. -/
@[expose]
def VanishesOnAxes (Ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ u : ℝ, 0 ≤ u → Ψ u 0 = 0) ∧ (∀ v : ℝ, 0 ≤ v → Ψ 0 v = 0)

/-- Definitional equation for `VanishesOnAxes`. -/
theorem vanishesOnAxes_def (Ψ : ℝ → ℝ → ℝ) :
    VanishesOnAxes Ψ = ((∀ u : ℝ, 0 ≤ u → Ψ u 0 = 0) ∧ (∀ v : ℝ, 0 ≤ v → Ψ 0 v = 0)) :=
  rfl

/-- Characterization of `VanishesOnAxes`. -/
@[grind =]
theorem vanishesOnAxes_iff (Ψ : ℝ → ℝ → ℝ) :
    VanishesOnAxes Ψ ↔ (∀ u : ℝ, 0 ≤ u → Ψ u 0 = 0) ∧ (∀ v : ℝ, 0 ≤ v → Ψ 0 v = 0) :=
  Iff.rfl

/-- Vanishing on the nonnegative axes is equivalent to `VanishesOnHyperplanes` for the induced
function on `Fin 2 → ℝ`. -/
theorem vanishesOnAxes_iff_vanishesOnHyperplanes (Ψ : ℝ → ℝ → ℝ) :
    VanishesOnAxes Ψ ↔ VanishesOnHyperplanes (fun y : Fin 2 → ℝ ↦ Ψ (y 0) (y 1)) := by
  constructor
  · rintro ⟨hu, hv⟩ y hy ⟨k, hk⟩
    fin_cases k
    · dsimp at hk
      simpa [hk] using hv (y 1) (hy 1)
    · dsimp at hk
      simpa [hk] using hu (y 0) (hy 0)
  · intro h
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · refine h ![u, 0] (fun k ↦ ?_) ⟨1, rfl⟩
      fin_cases k <;> simp [hu]
    · refine h ![0, v] (fun k ↦ ?_) ⟨0, rfl⟩
      fin_cases k <;> simp [hv]

/-! ### Second-Derivative Characterization of Supermodularity -/

private lemma add_smul_add_smul_mem_nonnegOrthant {m : ℕ} {y : Fin m → ℝ}
    (hy : y ∈ nonnegOrthant m) {i j : Fin m} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    y + s • Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ) ∈ nonnegOrthant m := by
  intro l
  have hsingle : ∀ p : Fin m, 0 ≤ (Pi.single p (1 : ℝ) : Fin m → ℝ) l := fun p ↦ by
    by_cases hl : l = p <;> simp [hl]
  have hy_l : 0 ≤ y l := hy l
  have h1 : 0 ≤ s * (Pi.single i (1 : ℝ) : Fin m → ℝ) l := mul_nonneg hs (hsingle i)
  have h2 : 0 ≤ t * (Pi.single j (1 : ℝ) : Fin m → ℝ) l := mul_nonneg ht (hsingle j)
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using add_nonneg (add_nonneg hy_l h1) h2

private lemma hasDerivAt_comp_add_smul {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    {z v : Fin m → ℝ} {t₀ : ℝ} (hg : DifferentiableAt ℝ g (z + t₀ • v)) :
    HasDerivAt (fun t : ℝ ↦ g (z + t • v)) (fderiv ℝ g (z + t₀ • v) v) t₀ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ z + t • v) v t₀ := by
    simpa using ((hasDerivAt_id t₀).smul_const v).const_add z
  simpa [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt t₀ hlin

private lemma hasDerivAt_comp_add_smul_zero {m : ℕ} {g : (Fin m → ℝ) → ℝ}
    {z v : Fin m → ℝ} (hg : DifferentiableAt ℝ g z) :
    HasDerivAt (fun t : ℝ ↦ g (z + t • v)) (fderiv ℝ g z v) 0 := by
  simpa using hasDerivAt_comp_add_smul (v := v) (z := z) (t₀ := 0) (by simpa using hg)

/-- A `C²` function on an open neighborhood of the nonnegative orthant is supermodular on the
orthant if and only if all its off-diagonal mixed second partial derivatives are nonnegative on
the nonnegative orthant (Equation (1.2), `main.tex:111-115`). -/
theorem c2_isSupermodularOrthant_iff_mixedPartial_nonneg
    {m : ℕ} {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hsub : nonnegOrthant m ⊆ U)
    {F : (Fin m → ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F U) :
    IsSupermodularOrthant F ↔
      ∀ y ∈ nonnegOrthant m, ∀ i j : Fin m, i ≠ j →
        0 ≤ fderiv ℝ (fun z ↦ fderiv ℝ F z (Pi.single i 1)) y (Pi.single j 1) := by
  have hF_diff : DifferentiableOn ℝ F U := hF.differentiableOn (by norm_num)
  have hF_c1 : ContDiffOn ℝ 1 (fderiv ℝ F) U := hF.fderiv_of_isOpen hU (by norm_num)
  have hG_diff : ∀ v : Fin m → ℝ, DifferentiableOn ℝ (fun z ↦ fderiv ℝ F z v) U := fun v ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn hF_c1).differentiableOn
      (by norm_num)
  constructor
  · intro hsm y hy i j hij
    let ei : Fin m → ℝ := Pi.single i 1
    let ej : Fin m → ℝ := Pi.single j 1
    let G : (Fin m → ℝ) → ℝ := fun z ↦ fderiv ℝ F z ei
    have hdiff_F : ∀ z ∈ U, DifferentiableAt ℝ F z := fun z hz ↦
      (hF_diff z hz).differentiableAt (hU.mem_nhds hz)
    have hstep1 : ∀ k : ℝ, 0 < k → 0 ≤ G (y + k • ej) - G y := by
      intro k hk
      have hyk_mem : y + k • ej ∈ nonnegOrthant m := by
        simpa using add_smul_add_smul_mem_nonnegOrthant hy (i := i) (j := j) (s := 0) (t := k)
          le_rfl hk.le
      have ht_yk : Tendsto (fun h : ℝ ↦ h⁻¹ • (F ((y + k • ej) + h • ei) - F (y + k • ej)))
          (𝓝[>] (0 : ℝ)) (𝓝 (G (y + k • ej))) := by
        simpa [G] using (hasDerivAt_comp_add_smul_zero (v := ei)
          (hdiff_F _ (hsub hyk_mem))).tendsto_slope_zero_right
      have ht_y : Tendsto (fun h : ℝ ↦ h⁻¹ • (F (y + h • ei) - F y))
          (𝓝[>] (0 : ℝ)) (𝓝 (G y)) := by
        simpa [G] using (hasDerivAt_comp_add_smul_zero (v := ei)
          (hdiff_F _ (hsub hy))).tendsto_slope_zero_right
      refine ge_of_tendsto (ht_yk.sub ht_y) ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh_pos : 0 < h := hh
      have hineq := hsm hij hy hh_pos hk
      have hcomm : (y + k • ej) + h • ei = y + h • ei + k • ej := by
        rw [add_assoc, add_comm (k • ej), ← add_assoc]
      rw [hcomm, smul_eq_mul, smul_eq_mul, ← mul_sub]
      exact mul_nonneg (inv_nonneg.2 hh_pos.le) (by linarith)
    have hdiff_Gy : DifferentiableAt ℝ G y :=
      (hG_diff ei y (hsub hy)).differentiableAt (hU.mem_nhds (hsub hy))
    have ht_G : Tendsto (fun k : ℝ ↦ k⁻¹ • (G (y + k • ej) - G y))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ G y ej)) := by
      simpa using (hasDerivAt_comp_add_smul_zero (v := ej) hdiff_Gy).tendsto_slope_zero_right
    refine ge_of_tendsto ht_G ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hk.le) (hstep1 k hk)
  · intro hmix i j hij y hy h k hh hk
    let ei : Fin m → ℝ := Pi.single i 1
    let ej : Fin m → ℝ := Pi.single j 1
    let G : (Fin m → ℝ) → ℝ := fun z ↦ fderiv ℝ F z ei
    have hmem : ∀ s ∈ Icc (0 : ℝ) h, ∀ t ∈ Icc (0 : ℝ) k,
        y + s • ei + t • ej ∈ nonnegOrthant m := fun s hs t ht ↦
      add_smul_add_smul_mem_nonnegOrthant hy hs.1 ht.1
    have hslope_G : ∀ s ∈ Ioo (0 : ℝ) h, G (y + s • ei) ≤ G (y + s • ei + k • ej) := by
      intro s hs
      let ψ : ℝ → ℝ := fun t ↦ G (y + s • ei + t • ej)
      have hψ_cont : ContinuousOn ψ (Icc 0 k) := by
        refine (hG_diff ei).continuousOn.comp ?_
          (fun t ht ↦ hsub (hmem s (Ioo_subset_Icc_self hs) t ht))
        exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      have hψ_deriv : ∀ t ∈ Ioo (0 : ℝ) k,
          HasDerivAt ψ (fderiv ℝ G (y + s • ei + t • ej) ej) t := by
        intro t ht
        have hzU : y + s • ei + t • ej ∈ U :=
          hsub (hmem s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht))
        exact hasDerivAt_comp_add_smul
          ((hG_diff ei _ hzU).differentiableAt (hU.mem_nhds hzU))
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope ψ _ hk hψ_cont hψ_deriv
      have hc_nonneg : 0 ≤ fderiv ℝ G (y + s • ei + c • ej) ej :=
        hmix _ (hmem s (Ioo_subset_Icc_self hs) c (Ioo_subset_Icc_self hc)) i j hij
      have hk_mul := mul_nonneg (hceq ▸ hc_nonneg : 0 ≤ (ψ k - ψ 0) / (k - 0)) hk.le
      rw [sub_zero, div_mul_cancel₀ _ hk.ne'] at hk_mul
      simpa [ψ] using hk_mul
    let Δ : ℝ → ℝ := fun s ↦ F (y + s • ei + k • ej) - F (y + s • ei)
    have hΔ_cont : ContinuousOn Δ (Icc 0 h) := by
      refine ContinuousOn.sub ?_ ?_
      · refine hF_diff.continuousOn.comp ?_ (fun s hs ↦ hsub (hmem s hs k ⟨hk.le, le_rfl⟩))
        exact ((continuous_const.add (continuous_id.smul continuous_const)).add
          continuous_const).continuousOn
      · refine hF_diff.continuousOn.comp ?_ (fun s hs ↦ ?_)
        · exact (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        · simpa using hsub (hmem s hs 0 ⟨le_rfl, hk.le⟩)
    have hΔ_deriv : ∀ s ∈ Ioo (0 : ℝ) h,
        HasDerivAt Δ (G (y + s • ei + k • ej) - G (y + s • ei)) s := by
      intro s hs
      have hz₁ : (y + k • ej) + s • ei ∈ U := by
        rw [add_right_comm]
        exact hsub (hmem s (Ioo_subset_Icc_self hs) k ⟨hk.le, le_rfl⟩)
      have hz₀ : y + s • ei ∈ U := by
        simpa using hsub (hmem s (Ioo_subset_Icc_self hs) 0 ⟨le_rfl, hk.le⟩)
      have hd₁ : HasDerivAt (fun s' : ℝ ↦ F (y + s' • ei + k • ej))
          (G (y + s • ei + k • ej)) s := by
        simpa only [G, add_right_comm] using
          hasDerivAt_comp_add_smul (z := y + k • ej) (v := ei) (t₀ := s)
            ((hF_diff _ hz₁).differentiableAt (hU.mem_nhds hz₁))
      have hd₀ : HasDerivAt (fun s' : ℝ ↦ F (y + s' • ei)) (G (y + s • ei)) s :=
        hasDerivAt_comp_add_smul ((hF_diff _ hz₀).differentiableAt (hU.mem_nhds hz₀))
      exact hd₁.sub hd₀
    obtain ⟨d, hd, hdeq⟩ := exists_hasDerivAt_eq_slope Δ _ hh hΔ_cont hΔ_deriv
    have hh_mul := mul_nonneg (hdeq ▸ sub_nonneg.2 (hslope_G d hd) :
      0 ≤ (Δ h - Δ 0) / (h - 0)) hh.le
    rw [sub_zero, div_mul_cancel₀ _ hh.ne'] at hh_mul
    dsimp [Δ] at hh_mul
    simp only [zero_smul, add_zero] at hh_mul
    linarith

/-! ### Function Class `VanishesAtInfinity` and Schwarz Symmetrization -/

/-- A function `u : EuclideanSpace ℝ (Fin n) → ℝ` vanishes at infinity (belongs to the class of
admissible nonnegative functions in Section 2, `main.tex:123-124, 243-254`) if it is measurable,
nonnegative everywhere, and all its strict superlevel sets at positive levels have finite Lebesgue
measure. -/
@[expose]
def VanishesAtInfinity {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Measurable u ∧ (∀ x, 0 ≤ u x) ∧ ∀ t : ℝ, 0 < t → volume {x | t < u x} ≠ ⊤

/-- Definitional equation for `VanishesAtInfinity`. -/
theorem vanishesAtInfinity_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    VanishesAtInfinity u =
      (Measurable u ∧ (∀ x, 0 ≤ u x) ∧ ∀ t : ℝ, 0 < t → volume {x | t < u x} ≠ ⊤) :=
  rfl

/-- Characterization of `VanishesAtInfinity`. -/
@[grind =]
theorem vanishesAtInfinity_iff {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    VanishesAtInfinity u ↔
      Measurable u ∧ (∀ x, 0 ≤ u x) ∧ ∀ t : ℝ, 0 < t → volume {x | t < u x} ≠ ⊤ :=
  Iff.rfl

/-- A nonnegative constant multiple of the indicator of a measurable set of finite measure vanishes
at infinity. -/
theorem VanishesAtInfinity.indicator_of_measure_ne_top {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))} (hM : MeasurableSet M) (hfin : volume M ≠ ⊤)
    {c : ℝ} (hc : 0 ≤ c) :
    VanishesAtInfinity (M.indicator fun _ ↦ c) := by
  refine ⟨measurable_const.indicator hM, fun x ↦ indicator_nonneg (fun _ _ ↦ hc) x, ?_⟩
  intro t ht
  have hsub : {x | t < M.indicator (fun _ ↦ c) x} ⊆ M := by
    intro x hx
    by_contra hxM
    simp only [mem_ofPred_eq, indicator_of_notMem hxM] at hx
    exact ht.not_ge hx.le
  exact (measure_mono hsub).trans_lt (lt_top_iff_ne_top.2 hfin) |>.ne

/-- A nonnegative measurable function with compact support vanishes at infinity. -/
theorem VanishesAtInfinity.of_hasCompactSupport {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_meas : Measurable u) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_supp : HasCompactSupport u) :
    VanishesAtInfinity u := by
  refine ⟨hu_meas, hu_nonneg, fun t ht ↦ ?_⟩
  have hsub : {x | t < u x} ⊆ tsupport u := by
    intro x hx
    have hne : u x ≠ 0 := (ht.trans hx).ne'
    exact subset_tsupport u (Function.mem_support.2 hne)
  exact ((measure_mono hsub).trans_lt hu_supp.isCompact.measure_lt_top).ne

/-- Real-valued Schwarz symmetric decreasing rearrangement on `EuclideanSpace ℝ (Fin n)`
(Section 2, `main.tex:243-254`). -/
@[expose]
def schwarzRearrReal {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x).toReal

/-- Definitional equation for `schwarzRearrReal`. -/
theorem schwarzRearrReal_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    schwarzRearrReal u x =
      (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x).toReal :=
  rfl

/-- The real-valued Schwarz rearrangement is everywhere nonnegative. -/
theorem schwarzRearrReal_nonneg {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ schwarzRearrReal u x :=
  ENNReal.toReal_nonneg

/-- Lifting `schwarzRearrReal` back to `ℝ≥0∞` recovers the extended Schwarz rearrangement wherever
the latter is finite. -/
theorem ofReal_schwarzRearrReal_of_ne_top {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x ≠ ⊤) :
    ENNReal.ofReal (schwarzRearrReal u x) =
      TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x := by
  rw [schwarzRearrReal_def, ENNReal.ofReal_toReal hx]

/-- The real-valued Schwarz rearrangement is measurable. -/
@[fun_prop]
theorem measurable_schwarzRearrReal {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measurable (schwarzRearrReal u) :=
  (TauCeti.measurable_schwarzRearrangement volume _).ennreal_toReal

/-- The real-valued Schwarz rearrangement is radial: it depends only on `‖x‖`. -/
theorem schwarzRearrReal_eq_of_norm_eq {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (h : ‖x‖ = ‖y‖) :
    schwarzRearrReal u x = schwarzRearrReal u y := by
  simp only [schwarzRearrReal_def,
    TauCeti.schwarzRearrangement_eq_of_norm_eq volume _ h]

/-- The real-valued Schwarz rearrangement is radially nonincreasing wherever the extended
rearrangement is finite at the inner point. -/
theorem schwarzRearrReal_le_of_norm_le {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (h : ‖x‖ ≤ ‖y‖)
    (hx : TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (u z)) x ≠ ⊤) :
    schwarzRearrReal u y ≤ schwarzRearrReal u x :=
  ENNReal.toReal_mono hx (TauCeti.schwarzRearrangement_le_of_norm_le volume _ h)

/-- If `u` is bounded above, its extended Schwarz rearrangement is everywhere finite. -/
theorem schwarzRearrangement_ne_top_of_bddAbove {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : ℝ} (hC : ∀ y, u y ≤ C) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x ≠ ⊤ := by
  have hle : TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x ≤
      ENNReal.ofReal C := by
    refine (TauCeti.schwarzRearrangement_le_essSup volume _ x).trans ?_
    exact essSup_le_of_ae_le _ (.of_forall fun y ↦ ENNReal.ofReal_le_ofReal (hC y))
  exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

/-- Lifting `schwarzRearrReal` for a bounded-above function recovers the extended Schwarz
rearrangement everywhere. -/
theorem ofReal_schwarzRearrReal_of_bddAbove {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : ℝ} (hC : ∀ y, u y ≤ C) (x : EuclideanSpace ℝ (Fin n)) :
    ENNReal.ofReal (schwarzRearrReal u x) =
      TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x :=
  ofReal_schwarzRearrReal_of_ne_top (schwarzRearrangement_ne_top_of_bddAbove hC x)

/-- Symmetric definitional equation equating `(·).toReal` of the extended Schwarz
rearrangement with `schwarzRearrReal`. -/
theorem schwarzRearrReal_eq_toReal_schwarzRearrangement {n : ℕ}
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x).toReal =
      schwarzRearrReal u x :=
  rfl

/-- If `u` vanishes almost everywhere, then `schwarzRearrReal u` is identically zero. -/
theorem schwarzRearrReal_eq_zero_of_ae_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u =ᵐ[volume] 0) :
    schwarzRearrReal u = fun _ ↦ 0 := by
  ext x
  have hof : (fun y ↦ ENNReal.ofReal (u y)) =ᵐ[volume] fun _ ↦ (0 : ℝ≥0∞) :=
    hu.mono fun y hy ↦ by simp [hy]
  have hrearr : TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x = 0 := by
    rw [TauCeti.schwarzRearrangement_congr_ae volume hof]
    refine le_antisymm ?_ bot_le
    refine (TauCeti.schwarzRearrangement_le_essSup volume _ x).trans ?_
    exact essSup_le_of_ae_le _ (.of_forall fun _ ↦ le_rfl)
  simp [schwarzRearrReal_def, hrearr]

/-- For a bounded-above function, `schwarzRearrReal` is globally radially nonincreasing. -/
theorem schwarzRearrReal_le_of_norm_le_of_bddAbove {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {C : ℝ} (hC : ∀ z, u z ≤ C) {x y : EuclideanSpace ℝ (Fin n)} (h : ‖x‖ ≤ ‖y‖) :
    schwarzRearrReal u y ≤ schwarzRearrReal u x :=
  schwarzRearrReal_le_of_norm_le u h (schwarzRearrangement_ne_top_of_bddAbove hC x)

private lemma nontrivial_euclideanSpace_of_pos {n : ℕ} (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h
    simp at h0⟩⟩

/-- In positive dimension, if `u` vanishes at infinity, then its extended Schwarz rearrangement is
finite at every nonzero point. -/
theorem VanishesAtInfinity.schwarzRearrangement_ne_top_of_ne_zero {n : ℕ} (hn : 0 < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : VanishesAtInfinity u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x ≠ ⊤ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  have hball_pos : 0 < volume (ball (0 : EuclideanSpace ℝ (Fin n)) ‖x‖) :=
    Metric.measure_ball_pos volume 0 (norm_pos_iff.2 hx)
  have hanti : Antitone fun k : ℕ ↦ {y : EuclideanSpace ℝ (Fin n) | (k : ℝ) < u y} := by
    intro a b hab y hy
    change (b : ℝ) < u y at hy
    exact (Nat.cast_le.2 hab).trans_lt hy
  have hinter : ⋂ k : ℕ, {y : EuclideanSpace ℝ (Fin n) | (k : ℝ) < u y} = ∅ := by
    ext y
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge (u y)
  have htend : Tendsto (fun k : ℕ ↦ volume {y : EuclideanSpace ℝ (Fin n) | (k : ℝ) < u y})
      atTop (𝓝 0) := by
    have hfin1 : volume {y : EuclideanSpace ℝ (Fin n) | ((1 : ℕ) : ℝ) < u y} ≠ ⊤ := by
      simpa using hu.2.2 1 zero_lt_one
    have h0 := MeasureTheory.tendsto_measure_iInter_atTop
      (fun k ↦ (hu.1 measurableSet_Ioi).nullMeasurableSet) hanti ⟨1, hfin1⟩
    simp only [Function.comp_def, show (⋂ k : ℕ, u ⁻¹' Ioi (k : ℝ)) = ∅ from hinter,
      measure_empty] at h0
    exact h0
  obtain ⟨k, hk⟩ := (htend.eventually (gt_mem_nhds hball_pos)).exists
  have hnot : ¬ ((k : ℝ≥0∞) <
      TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x) := by
    rw [TauCeti.lt_schwarzRearrangement_iff]
    have hset : {y : EuclideanSpace ℝ (Fin n) | (k : ℝ≥0∞) < ENNReal.ofReal (u y)} =
        {y : EuclideanSpace ℝ (Fin n) | (k : ℝ) < u y} := by
      ext y
      simp only [mem_ofPred_eq, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg k)
    rw [hset]
    exact not_lt.2 hk.le
  have hle : TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x ≤ k :=
    not_lt.1 hnot
  exact (hle.trans_lt (ENNReal.natCast_lt_top k)).ne

/-- In positive dimension, if `u` vanishes at infinity, then its extended Schwarz rearrangement is
finite almost everywhere. -/
theorem VanishesAtInfinity.ae_schwarzRearrangement_ne_top {n : ℕ} (hn : 0 < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : VanishesAtInfinity u) :
    ∀ᵐ x ∂volume, TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x ≠ ⊤ := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  have h0 : volume ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by simp
  refine ae_iff.2 ?_
  refine measure_mono_null (fun x hx ↦ ?_) h0
  by_contra hx0
  exact hx (hu.schwarzRearrangement_ne_top_of_ne_zero hn hx0)

/-- Equimeasurability of `schwarzRearrReal` at nonnegative heights when the extended Schwarz
rearrangement is almost everywhere finite. -/
theorem volume_setOf_lt_schwarzRearrReal {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hae : ∀ᵐ x ∂volume,
      TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x ≠ ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    volume {x | t < schwarzRearrReal u x} = volume {x | t < u x} := by
  have hae_set : {x | t < schwarzRearrReal u x} =ᵐ[volume]
      {x | ENNReal.ofReal t <
        TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x} := by
    filter_upwards [hae] with x hx
    simp only [schwarzRearrReal_def]
    exact (ENNReal.ofReal_lt_iff_lt_toReal ht hx).symm
  rw [measure_congr hae_set, TauCeti.addHaar_setOf_lt_schwarzRearrangement]
  congr 1
  ext y
  simp only [mem_ofPred_eq]
  exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht

/-- In positive dimension, equimeasurability of `schwarzRearrReal` holds for every function
vanishing at infinity at every nonnegative height. -/
theorem VanishesAtInfinity.volume_setOf_lt_schwarzRearrReal {n : ℕ} (hn : 0 < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : VanishesAtInfinity u) {t : ℝ} (ht : 0 ≤ t) :
    volume {x | t < schwarzRearrReal u x} = volume {x | t < u x} :=
  Papers.arxiv_1003_3166.volume_setOf_lt_schwarzRearrReal
    (hu.ae_schwarzRearrangement_ne_top hn) ht

/-- In positive dimension, the Schwarz rearrangement of a function vanishing at infinity also
vanishes at infinity. -/
theorem VanishesAtInfinity.schwarzRearrReal {n : ℕ} (hn : 0 < n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : VanishesAtInfinity u) :
    VanishesAtInfinity (schwarzRearrReal u) := by
  refine ⟨measurable_schwarzRearrReal u, schwarzRearrReal_nonneg u, fun t ht ↦ ?_⟩
  rw [hu.volume_setOf_lt_schwarzRearrReal hn ht.le]
  exact hu.2.2 t ht

/-! ### Explicit Schwarz Rearrangement Formulas for Step Functions -/

/-- The Schwarz rearrangement of a nonnegative multiple of the indicator of a finite-measure set
is the same multiple of the indicator of the centered open ball of equal measure. -/
theorem schwarzRearrReal_indicator_eq_ball {n : ℕ}
    {M : Set (EuclideanSpace ℝ (Fin n))}
    {c r : ℝ} (hc : 0 ≤ c)
    (hvol : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) = volume M) :
    schwarzRearrReal (M.indicator fun _ ↦ c) =
      (ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator fun _ ↦ c := by
  ext x
  have hind : (fun y ↦ ENNReal.ofReal (M.indicator (fun _ ↦ c) y)) =
      M.indicator fun _ ↦ ENNReal.ofReal c := by
    ext y
    by_cases hy : y ∈ M <;> simp [hy]
  rw [schwarzRearrReal_def, hind, TauCeti.schwarzRearrangement_indicator, ← hvol,
    MeasureTheory.Measure.setOf_addHaar_ball_norm_lt_addHaar_ball]
  by_cases hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r <;> simp [hx, ENNReal.toReal_ofReal hc]

/-- Explicit Schwarz rearrangement formula for a two-step function supported on two disjoint
measurable sets of equal finite measure. -/
theorem schwarzRearrReal_twoStep_eq {n : ℕ} (hn : 0 < n)
    {E₁ E₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hE₂ : MeasurableSet E₂) (hdisj : Disjoint E₁ E₂)
    (heq : volume E₁ = volume E₂) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {r r' : ℝ} (hr' : r ≤ r')
    (hvol₁ : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) = volume E₁)
    (hvol₂ : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r') = volume E₁ + volume E₂) :
    schwarzRearrReal (fun x ↦ E₁.indicator (fun _ ↦ a) x + E₂.indicator (fun _ ↦ b) x) =
      fun x ↦ (ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ b) x +
        (ball (0 : EuclideanSpace ℝ (Fin n)) r' \
          ball (0 : EuclideanSpace ℝ (Fin n)) r).indicator (fun _ ↦ a) x := by
  classical
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    E₁.indicator (fun _ ↦ a) y + E₂.indicator (fun _ ↦ b) y
  have hlevel : ∀ t : ℝ≥0∞, volume {y | t < ENNReal.ofReal (u y)} =
      if ENNReal.ofReal b ≤ t then 0
      else if ENNReal.ofReal a ≤ t then volume (ball (0 : EuclideanSpace ℝ (Fin n)) r)
      else volume (ball (0 : EuclideanSpace ℝ (Fin n)) r') := by
    intro t
    split_ifs with hbt hat
    · have hempty : {y | t < ENNReal.ofReal (u y)} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        have hu_le : u y ≤ b := by
          dsimp [u]
          by_cases hy₁ : y ∈ E₁
          · simp [hy₁, hdisj.notMem_of_mem_left hy₁, hab.le]
          · by_cases hy₂ : y ∈ E₂ <;> simp [hy₁, hy₂, ha.trans hab.le]
        exact (ENNReal.ofReal_le_ofReal hu_le).trans hbt
      rw [hempty, measure_empty]
    · have htb : t < ENNReal.ofReal b := lt_of_not_ge hbt
      have hset : {y | t < ENNReal.ofReal (u y)} = E₂ := by
        ext y
        simp only [mem_ofPred_eq]
        by_cases hy₂ : y ∈ E₂
        · simp [u, hdisj.notMem_of_mem_right hy₂, hy₂, htb]
        · by_cases hy₁ : y ∈ E₁
          · exact iff_of_false (not_lt.2 (by simpa [u, hy₁, hy₂] using hat)) (by simp [hy₂])
          · exact iff_of_false (not_lt.2 (by simp [u, hy₁, hy₂])) (by simp [hy₂])
      rw [hset, hvol₁, heq]
    · have htb : t < ENNReal.ofReal b := lt_of_not_ge hbt
      have hta : t < ENNReal.ofReal a := lt_of_not_ge hat
      have hset : {y | t < ENNReal.ofReal (u y)} = E₁ ∪ E₂ := by
        ext y
        simp only [mem_ofPred_eq, mem_union]
        by_cases hy₁ : y ∈ E₁
        · simp [u, hy₁, hdisj.notMem_of_mem_left hy₁, hta]
        · by_cases hy₂ : y ∈ E₂ <;> simp [u, hy₁, hy₂, htb]
      rw [hset, measure_union hdisj hE₂, hvol₂]
  ext x
  have hs : TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x =
      if x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r then ENNReal.ofReal b
      else if x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r' then ENNReal.ofReal a
      else 0 := by
    refine eq_of_forall_lt_iff fun t ↦ ?_
    rw [TauCeti.lt_schwarzRearrangement_iff, hlevel t]
    by_cases hxr : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r
    · have hv₁ := (MeasureTheory.Measure.addHaar_ball_lt_addHaar_ball_iff volume
        (0 : EuclideanSpace ℝ (Fin n)) (norm_nonneg x)).2 (mem_ball_zero_iff.1 hxr)
      have hv₂ := (MeasureTheory.Measure.addHaar_ball_lt_addHaar_ball_iff volume
        (0 : EuclideanSpace ℝ (Fin n)) (norm_nonneg x)).2
        (mem_ball_zero_iff.1 (ball_subset_ball hr' hxr))
      rw [ite_eq_left hxr]
      by_cases hbt : ENNReal.ofReal b ≤ t
      · simp [hbt, hbt.not_gt]
      · have htb : t < ENNReal.ofReal b := lt_of_not_ge hbt
        by_cases hat : ENNReal.ofReal a ≤ t <;> simp [hbt, hat, htb, hv₁, hv₂]
    · have hv_ge_r : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) ≤
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) ‖x‖) :=
        measure_mono (ball_subset_ball (not_lt.1 (by simpa [mem_ball_zero_iff] using hxr)))
      rw [ite_eq_right hxr]
      by_cases hxr' : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r'
      · have hv₂ := (MeasureTheory.Measure.addHaar_ball_lt_addHaar_ball_iff volume
          (0 : EuclideanSpace ℝ (Fin n)) (norm_nonneg x)).2 (mem_ball_zero_iff.1 hxr')
        rw [ite_eq_left hxr']
        by_cases hbt : ENNReal.ofReal b ≤ t
        · have hat : ENNReal.ofReal a ≤ t := (ENNReal.ofReal_le_ofReal hab.le).trans hbt
          simp [hbt, hat.not_gt]
        · by_cases hat : ENNReal.ofReal a ≤ t
          · simp [hbt, hat, hv_ge_r.not_gt, hat.not_gt]
          · have hta : t < ENNReal.ofReal a := lt_of_not_ge hat
            simp [hbt, hat, hv₂, hta]
      · have hv_ge_r' : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r') ≤
            volume (ball (0 : EuclideanSpace ℝ (Fin n)) ‖x‖) :=
          measure_mono (ball_subset_ball (not_lt.1 (by simpa [mem_ball_zero_iff] using hxr')))
        rw [ite_eq_right hxr']
        by_cases hbt : ENNReal.ofReal b ≤ t
        · simp [hbt]
        · by_cases hat : ENNReal.ofReal a ≤ t <;> simp [hbt, hat, hv_ge_r.not_gt, hv_ge_r'.not_gt]
  rw [schwarzRearrReal_def, hs]
  split_ifs with hxr hxr'
  · have hmem : x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) r' \
        ball (0 : EuclideanSpace ℝ (Fin n)) r := fun hx ↦ hx.2 hxr
    simp [hxr, hmem, ENNReal.toReal_ofReal (ha.trans hab.le)]
  · have hmem : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r' \
        ball (0 : EuclideanSpace ℝ (Fin n)) r := ⟨hxr', hxr⟩
    simp [hxr, hmem, ENNReal.toReal_ofReal ha]
  · have hmem : x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) r' \
        ball (0 : EuclideanSpace ℝ (Fin n)) r := fun hx ↦ hxr' hx.1
    simp [hxr, hmem]

/-- Explicit Schwarz rearrangement formula for the sum of a centered ball indicator and a small
off-center ball indicator contained strictly inside it. -/
theorem schwarzRearrReal_twoBall_eq {n : ℕ} {b b' ε ρ : ℝ}
    (hb : 0 ≤ b) (hb' : 0 ≤ b') {z : EuclideanSpace ℝ (Fin n)}
    (hz : ‖z‖ + ε < ρ) :
    schwarzRearrReal (fun y ↦
        (ball (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator (fun _ ↦ b) y +
          (ball z ε).indicator (fun _ ↦ b') y) =
      fun y ↦ (ball (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator (fun _ ↦ b) y +
        (ball (0 : EuclideanSpace ℝ (Fin n)) ε).indicator (fun _ ↦ b') y := by
  classical
  let u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (ball (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator (fun _ ↦ b) y +
      (ball z ε).indicator (fun _ ↦ b') y
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (ball (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator (fun _ ↦ b) y +
      (ball (0 : EuclideanSpace ℝ (Fin n)) ε).indicator (fun _ ↦ b') y
  have hsub_z : ball z ε ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) ρ := by
    intro y hy
    rw [mem_ball] at hy
    rw [mem_ball_zero_iff]
    calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
      _ ≤ dist y z + dist z 0 := dist_triangle y z 0
      _ < ε + ‖z‖ := by rw [dist_zero_right]; linarith
      _ < ρ := by linarith
  have hsub_0 : ball (0 : EuclideanSpace ℝ (Fin n)) ε ⊆
      ball (0 : EuclideanSpace ℝ (Fin n)) ρ :=
    ball_subset_ball (by linarith [norm_nonneg z])
  have hlevel : ∀ (w : EuclideanSpace ℝ (Fin n)) (hw : ball w ε ⊆ ball 0 ρ)
      (t : ℝ≥0∞),
      volume {y | t < ENNReal.ofReal ((ball (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator
          (fun _ ↦ b) y + (ball w ε).indicator (fun _ ↦ b') y)} =
        if ENNReal.ofReal (b + b') ≤ t then 0
        else if ENNReal.ofReal b ≤ t then volume (ball (0 : EuclideanSpace ℝ (Fin n)) ε)
        else volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) := by
    intro w hw t
    split_ifs with htop hmid
    · have hempty : {y | t < ENNReal.ofReal ((ball (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator
          (fun _ ↦ b) y + (ball w ε).indicator (fun _ ↦ b') y)} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        have h1 : (ball (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator (fun _ ↦ b) y ≤ b :=
          indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hb) y
        have h2 : (ball w ε).indicator (fun _ ↦ b') y ≤ b' :=
          indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hb') y
        exact (ENNReal.ofReal_le_ofReal (add_le_add h1 h2)).trans htop
      rw [hempty, measure_empty]
    · have hlt_top : t < ENNReal.ofReal (b + b') := lt_of_not_ge htop
      have hset : {y | t < ENNReal.ofReal ((ball (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator
          (fun _ ↦ b) y + (ball w ε).indicator (fun _ ↦ b') y)} = ball w ε := by
        ext y
        simp only [mem_ofPred_eq]
        by_cases hyw : y ∈ ball w ε
        · simp [hyw, hw hyw, hlt_top]
        · by_cases hyr : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ <;> simp [hyw, hyr, hmid.not_gt]
      rw [hset, volume.addHaar_ball_center]
    · have hlt_b : t < ENNReal.ofReal b := lt_of_not_ge hmid
      have hset : {y | t < ENNReal.ofReal ((ball (0 : EuclideanSpace ℝ (Fin n)) ρ).indicator
          (fun _ ↦ b) y + (ball w ε).indicator (fun _ ↦ b') y)} =
          ball (0 : EuclideanSpace ℝ (Fin n)) ρ := by
        ext y
        simp only [mem_ofPred_eq]
        by_cases hyr : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ
        · have hge : b ≤ b + (ball w ε).indicator (fun _ ↦ b') y :=
            le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ hb') y)
          simpa [hyr] using hlt_b.trans_le (ENNReal.ofReal_le_ofReal hge)
        · have hyw : y ∉ ball w ε := fun h ↦ hyr (hw h)
          simp [hyr, hyw]
      rw [hset]
  ext x
  have hs : TauCeti.schwarzRearrangement volume (fun y ↦ ENNReal.ofReal (u y)) x =
      ENNReal.ofReal (v x) := by
    refine eq_of_forall_lt_iff fun t ↦ ?_
    rw [TauCeti.lt_schwarzRearrangement_iff]
    dsimp [u]
    rw [hlevel z hsub_z t]
    split_ifs with htop hmid
    · have hv_le : v x ≤ b + b' := add_le_add
        (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hb) x)
        (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ hb') x)
      simp [((ENNReal.ofReal_le_ofReal hv_le).trans htop).not_gt]
    · have hlt_top : t < ENNReal.ofReal (b + b') := lt_of_not_ge htop
      have hball : volume (ball (0 : EuclideanSpace ℝ (Fin n)) ‖x‖) <
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) ε) ↔
          x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε := by
        simpa [mem_ofPred_eq] using Set.ext_iff.1
          (MeasureTheory.Measure.setOf_addHaar_ball_norm_lt_addHaar_ball
            (volume : Measure (EuclideanSpace ℝ (Fin n))) ε) x
      rw [hball]
      by_cases hx0 : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ε
      · simp [v, hx0, hsub_0 hx0, hlt_top]
      · by_cases hxρ : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ <;>
          simp [v, hx0, hxρ, hmid.not_gt]
    · have hlt_b : t < ENNReal.ofReal b := lt_of_not_ge hmid
      have hball : volume (ball (0 : EuclideanSpace ℝ (Fin n)) ‖x‖) <
          volume (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) ↔
          x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ := by
        simpa [mem_ofPred_eq] using Set.ext_iff.1
          (MeasureTheory.Measure.setOf_addHaar_ball_norm_lt_addHaar_ball
            (volume : Measure (EuclideanSpace ℝ (Fin n))) ρ) x
      rw [hball]
      by_cases hxρ : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ
      · have hge : b ≤ b + (ball (0 : EuclideanSpace ℝ (Fin n)) ε).indicator (fun _ ↦ b') x :=
          le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ hb') x)
        simpa [v, hxρ] using hlt_b.trans_le (ENNReal.ofReal_le_ofReal hge)
      · have hx0 : x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) ε := fun h ↦ hxρ (hsub_0 h)
        simp [v, hxρ, hx0]
  have hv_nonneg : 0 ≤ v x :=
    add_nonneg (indicator_nonneg (fun _ _ ↦ hb) x) (indicator_nonneg (fun _ _ ↦ hb') x)
  rw [schwarzRearrReal_def]
  dsimp [u] at hs
  rw [hs, ENNReal.toReal_ofReal hv_nonneg]

/-- Algebraic decomposition for the indicator of `(ball 0 R \ ball z₁ ε) ∪ ball z₂ ε`. -/
theorem annularBall_indicator_eq {n : ℕ} (a : ℝ) {z₁ z₂ : EuclideanSpace ℝ (Fin n)}
    {R ε : ℝ} (hz₁_sub : ball z₁ ε ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R)
    (hz₂_disj : Disjoint (ball (0 : EuclideanSpace ℝ (Fin n)) R) (ball z₂ ε))
    (x : EuclideanSpace ℝ (Fin n)) :
    ((ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball z₁ ε) ∪ ball z₂ ε).indicator
        (fun _ ↦ a) x =
      (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator (fun _ ↦ a) x +
        (ball z₂ ε).indicator (fun _ ↦ a) x -
          (ball z₁ ε).indicator (fun _ ↦ a) x := by
  by_cases h1 : x ∈ ball z₁ ε
  · have hR : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := hz₁_sub h1
    have h2 : x ∉ ball z₂ ε := hz₂_disj.notMem_of_mem_left hR
    have hM : x ∉ (ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball z₁ ε) ∪ ball z₂ ε := by
      simp [h1, h2]
    simp [hM, hR, h2, h1]
  · by_cases hR : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R
    · have h2 : x ∉ ball z₂ ε := hz₂_disj.notMem_of_mem_left hR
      have hM : x ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball z₁ ε) ∪ ball z₂ ε :=
        Or.inl ⟨hR, h1⟩
      simp [hM, hR, h2, h1]
    · by_cases h2 : x ∈ ball z₂ ε
      · have hM : x ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball z₁ ε) ∪ ball z₂ ε :=
          Or.inr h2
        simp [hM, hR, h2, h1]
      · have hM : x ∉ (ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball z₁ ε) ∪ ball z₂ ε := by
          simp [hR, h2]
        simp [hM, hR, h2, h1]

/-- Explicit Schwarz rearrangement formula for an annular-ball modification `(B_R(0) \ B_ε(z₁)) ∪
B_ε(z₂)` when `B_ε(z₁) ⊆ B_R(0)` and `B_ε(z₂)` is disjoint from `B_R(0)`. -/
theorem schwarzRearrReal_annularBall_eq {n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    {z₁ z₂ : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : ε < (‖z₂‖ - ‖z₁‖) / 2) :
    let R := (‖z₁‖ + ‖z₂‖) / 2
    let M := (ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball z₁ ε) ∪ ball z₂ ε
    schwarzRearrReal (M.indicator fun _ ↦ a) =
      (ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator fun _ ↦ a := by
  intro R M
  have hsub : ball z₁ ε ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    intro y hy
    rw [mem_ball] at hy
    rw [mem_ball_zero_iff]
    calc ‖y‖ = dist y 0 := (dist_zero_right y).symm
      _ ≤ dist y z₁ + dist z₁ 0 := dist_triangle y z₁ 0
      _ < ε + ‖z₁‖ := by rw [dist_zero_right]; linarith
      _ < R := by dsimp [R]; linarith
  have hdisj_R : Disjoint (ball (0 : EuclideanSpace ℝ (Fin n)) R) (ball z₂ ε) := by
    refine disjoint_left.2 fun y hyR hy₂ ↦ ?_
    rw [mem_ball_zero_iff] at hyR
    rw [mem_ball] at hy₂
    have htri : ‖z₂‖ ≤ ‖y‖ + dist y z₂ := by
      have hdt := dist_triangle z₂ y 0
      rw [dist_zero_right, dist_zero_right, dist_comm z₂ y] at hdt
      linarith
    have hlt : ‖z₂‖ < R + ε := by linarith
    dsimp [R] at hlt
    linarith
  have hdisj_M : Disjoint (ball (0 : EuclideanSpace ℝ (Fin n)) R \ ball z₁ ε) (ball z₂ ε) :=
    hdisj_R.mono_left sdiff_subset
  have hvol_eq : volume (ball (0 : EuclideanSpace ℝ (Fin n)) R) = volume M := by
    have hle : volume (ball z₁ ε) ≤ volume (ball (0 : EuclideanSpace ℝ (Fin n)) R) :=
      measure_mono hsub
    dsimp [M]
    rw [measure_union hdisj_M measurableSet_ball,
      measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      volume.addHaar_ball_center z₁ ε, volume.addHaar_ball_center z₂ ε,
      tsub_add_cancel_of_le (by simpa [← volume.addHaar_ball_center z₁ ε] using hle)]
  exact schwarzRearrReal_indicator_eq_ball ha hvol_eq

/-- In positive dimension, there exist two disjoint measurable sets in `EuclideanSpace ℝ (Fin n)`
of equal finite positive Lebesgue measure. -/
theorem exists_disjoint_balls_equal_pos_volume {n : ℕ} (hn : 0 < n) :
    ∃ E₁ E₂ : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet E₁ ∧ MeasurableSet E₂ ∧ Disjoint E₁ E₂ ∧
        volume E₁ = volume E₂ ∧ 0 < volume E₁ ∧ volume E₁ ≠ ⊤ := by
  let c : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (2 : ℝ)
  refine ⟨ball 0 1, ball c 1, measurableSet_ball, measurableSet_ball, ?_, ?_, ?_, ?_⟩
  · refine disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
    rw [mem_ball_zero_iff] at hx₁
    rw [mem_ball] at hx₂
    have hc_norm : ‖c‖ = 2 := by
      dsimp [c]
      rw [PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    have htri : dist (0 : EuclideanSpace ℝ (Fin n)) c ≤ dist 0 x + dist x c :=
      dist_triangle 0 x c
    rw [dist_zero_left, dist_zero_left] at htri
    linarith
  · exact volume.addHaar_ball_center 0 1 |>.trans (volume.addHaar_ball_center c 1).symm
  · exact Metric.measure_ball_pos volume 0 zero_lt_one
  · exact measure_ball_lt_top.ne

/-! ### Benchmarks -/

/-- The coordinate product `(y 0) * (y 1)` is strictly supermodular on `nonnegOrthant 2`. -/
theorem isStrictlySupermodularOrthant_mul_fin2 :
    IsStrictlySupermodularOrthant (fun y : Fin 2 → ℝ ↦ y 0 * y 1) := by
  intro i j hij y _hy h k hh hk
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp
    nlinarith
  · simp
    nlinarith
  · exact absurd rfl hij

/-- The bivariate product `fun a b ↦ a * b` is supermodular. -/
theorem isSupermodularBivariate_mul :
    IsSupermodularBivariate (fun a b : ℝ ↦ a * b) := by
  intro a a' b b' _ _ _ _
  have hid : (a + a') * (b + b') - (a + a') * b - a * (b + b') + a * b = a' * b' := by ring
  rw [hid]
  nlinarith

/-- The negated product `fun a b ↦ -(a * b)` is not bivariate supermodular. -/
theorem not_isSupermodularBivariate_neg_mul :
    ¬ IsSupermodularBivariate (fun a b : ℝ ↦ -(a * b)) := by
  intro h
  have h1 := h (a := 0) (a' := 1) (b := 0) (b' := 1) le_rfl zero_le_one le_rfl zero_le_one
  norm_num at h1

end Papers.arxiv_1003_3166

end
