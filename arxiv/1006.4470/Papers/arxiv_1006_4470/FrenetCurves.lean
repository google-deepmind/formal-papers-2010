module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soley Ersoy, Murat Tosun, Hiroo Matsuda,
   "Generalized Mannheim Curves in Minkowski space-time $E_1^4$", arXiv:1006.4470 (v1),
   https://arxiv.org/abs/1006.4470v1, DOI: https://doi.org/10.14492/hokmj/1351086223. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import PaperLib.Geometry.PseudoRiemannian.ParallelFrame
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Spacelike Frenet Curves, Arc-Length Reparametrization, and Normal Affine Subspaces in $E_1^4$

Foundational curve geometry in four-dimensional Minkowski space-time
$E_1^4 = (\mathbb{R}^4, \langle \cdot, \cdot \rangle)$ of signature $(-, +, +, +)$ from Section 2
of Ersoy, Tosun, and Matsuda (`arXiv:1006.4470v1`), proved under standard Lean axioms:

1. **Causal classification of vectors and curves**: `IsSpacelikeOrZero`, `IsLightlikeVec`, bridges
   to `TauCeti.Manifold` causal predicates (`IsSpacelikeVec`, `IsTimelikeVec`, `IsNullVec`),
   exhaustive and mutually exclusive causal trichotomy, and `IsRegularCurveOn`,
   `IsSpacelikeCurveOn`, `IsUnitSpeedSpacelikeOn`.
2. **Global smooth 1D arc-length reparametrization**: `arcLengthMap` and `unitSpeedReparam`,
   establishing positivity and $C^\infty$ smoothness (`ContDiffOn ℝ ∞`) of the Minkowski speed,
   strict monotonicity, open convex image, smooth inverse diffeomorphism properties of
   `Function.invFunOn (arcLengthMap c u₀) I`, chain-rule derivatives, and unit spacelike speed.
3. **Three causal cases and Sylvester classification**: `SpacelikeFrenetCase` (`.timelikeFourth`,
   `.timelikeThird`, `.timelikeSecond`), `frameSign`, `muSign`, universal sign relations, and
   `existsUnique_spacelikeFrenetCase_of_frame` ruling out signature $(+, -, -, -)$ in $E_1^4$.
4. **Special spacelike Frenet curves, uniqueness, and Step 1–4 builder**:
   `IsSpecialSpacelikeFrenetCurveOn`, derivative/extraction API, full uniqueness of
   `(sc, e, k₁, k₂, k₃)` on an open domain, and the intrinsic Step 1–4 construction (`frenetE1`,
   `frenetK1`, `frenetE2`, `frenetMu1`, `frenetRem2`, `frenetK2`, `frenetE3`, `frenetEps4`,
   `frenetE4`, `frenetFrame`, `frenetK3`) with `isSpecialSpacelikeFrenetCurveOn_frenetFrame`.
5. **Normal affine lines and planes**: `firstNormalLine`, `secondNormalLine`, `thirdNormalLine`,
   and `secondThirdNormalPlane` in `AffineSubspace ℝ (Fin 4 → ℝ)`, with membership, affine-span
   inclusion, and collinearity characterizations.

## Main declarations

- `Papers.arxiv_1006_4470.IsSpacelikeOrZero`, `Papers.arxiv_1006_4470.IsLightlikeVec`,
  `Papers.arxiv_1006_4470.causal_trichotomy_minkowski`
- `Papers.arxiv_1006_4470.IsRegularCurveOn`, `Papers.arxiv_1006_4470.IsSpacelikeCurveOn`,
  `Papers.arxiv_1006_4470.IsUnitSpeedSpacelikeOn`
- `Papers.arxiv_1006_4470.arcLengthMap`, `Papers.arxiv_1006_4470.unitSpeedReparam`,
  `Papers.arxiv_1006_4470.contDiffOn_invFunOn_arcLengthMap`,
  `Papers.arxiv_1006_4470.isUnitSpeedSpacelikeOn_unitSpeedReparam`
- `Papers.arxiv_1006_4470.SpacelikeFrenetCase`, `Papers.arxiv_1006_4470.frameSign`,
  `Papers.arxiv_1006_4470.muSign`,
  `Papers.arxiv_1006_4470.existsUnique_spacelikeFrenetCase_of_frame`
- `Papers.arxiv_1006_4470.IsSpecialSpacelikeFrenetCurveOn`,
  `Papers.arxiv_1006_4470.IsSpecialSpacelikeFrenetCurveOn.unique`,
  `Papers.arxiv_1006_4470.frenetFrame`,
  `Papers.arxiv_1006_4470.isSpecialSpacelikeFrenetCurveOn_frenetFrame`
- `Papers.arxiv_1006_4470.firstNormalLine`, `Papers.arxiv_1006_4470.secondNormalLine`,
  `Papers.arxiv_1006_4470.thirdNormalLine`, `Papers.arxiv_1006_4470.secondThirdNormalPlane`,
  `Papers.arxiv_1006_4470.firstNormalLine_le_secondThirdNormalPlane_iff_of_mem`,
  `Papers.arxiv_1006_4470.firstNormalLine_eq_thirdNormalLine_iff`

## Source correspondence

- `main.tex` (`arXiv:1006.4470v1`), Section 2 (Preliminaries,
  lines 102–265), 1D arc-length reparametrization (lines 297, 401, 556, 699, 965), and normal
  affine subspaces (lines 254–281).

## Formalization notes

In `main.tex` line 137, the unit-speed condition for a spacelike curve $C$ parameterized by
arc-length $s$ is printed as $\langle \mathbf{c}(s), \mathbf{c}(s) \rangle = 1$ (and $-1$ for
timelike curves), a typographical omission of primes for the tangent vector identity
$\langle \mathbf{c}'(s), \mathbf{c}'(s) \rangle = 1$ stated on lines 135–136;
`IsUnitSpeedSpacelikeOn` formalizes $\langle \mathbf{c}'(s), \mathbf{c}'(s) \rangle = 1$.
In `main.tex` line 246, the third curvature extraction formula is written
$k_3(s) = \langle \mathbf{e}'_3(s), \mathbf{e}_4(s) \rangle$, which holds when $\mathbf{e}_4$ is
spacelike ($\varepsilon_4 = 1$, Cases 2 and 3) whereas $\mathbf{e}'_3 = \mu_2 k_2 \mathbf{e}_2 +
k_3 \mathbf{e}_4$ (line 167) gives $\langle \mathbf{e}'_3, \mathbf{e}_4 \rangle = \varepsilon_4
k_3$, i.e. $k_3(s) = \varepsilon_4 \langle \mathbf{e}'_3(s), \mathbf{e}_4(s) \rangle$ across all
three cases (`IsSpecialSpacelikeFrenetCurveOn.k₃_eq_frameSign_mul_minkowskiInner`, `frenetK3`).
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology
open PseudoEuclidean TauCeti.Manifold

namespace Papers.arxiv_1006_4470

/-! ### 1. Causal Characters of Vectors and Curves in $E_1^4$ -/

section CausalCharacters

/-- A vector `v` in $E_1^4$ is spacelike (O'Neill convention) if `0 < minkowskiInner v v` or
`v = 0`. -/
def IsSpacelikeOrZero (v : Fin 4 → ℝ) : Prop := 0 < minkowskiInner v v ∨ v = 0
lemma isSpacelikeOrZero_def (v : Fin 4 → ℝ) :
    IsSpacelikeOrZero v = (0 < minkowskiInner v v ∨ v = 0) := rfl
@[simp, grind =] lemma isSpacelikeOrZero_iff {v : Fin 4 → ℝ} :
    IsSpacelikeOrZero v ↔ 0 < minkowskiInner v v ∨ v = 0 := Iff.rfl

/-- For `v ≠ 0`, `IsSpacelikeOrZero v` agrees with `IsSpacelikeVec minkowskiBilin v`. -/
theorem isSpacelikeOrZero_iff_isSpacelikeVec_of_ne_zero {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    IsSpacelikeOrZero v ↔ IsSpacelikeVec minkowskiBilin v := by
  rw [isSpacelikeOrZero_iff, isSpacelikeVec_minkowskiBilin_iff, or_iff_left hv]

/-- Every vector satisfying `IsSpacelikeVec minkowskiBilin` satisfies `IsSpacelikeOrZero`. -/
theorem IsSpacelikeVec.isSpacelikeOrZero {v : Fin 4 → ℝ}
    (hv : IsSpacelikeVec minkowskiBilin v) : IsSpacelikeOrZero v :=
  Or.inl ((isSpacelikeVec_minkowskiBilin_iff v).mp hv)

/-- A vector `v` in $E_1^4$ is lightlike (null) if `minkowskiInner v v = 0` and `v ≠ 0`. -/
def IsLightlikeVec (v : Fin 4 → ℝ) : Prop := minkowskiInner v v = 0 ∧ v ≠ 0
lemma isLightlikeVec_def (v : Fin 4 → ℝ) :
    IsLightlikeVec v = (minkowskiInner v v = 0 ∧ v ≠ 0) := rfl
@[simp, grind =] lemma isLightlikeVec_iff {v : Fin 4 → ℝ} :
    IsLightlikeVec v ↔ minkowskiInner v v = 0 ∧ v ≠ 0 := Iff.rfl

/-- Bridge between `IsLightlikeVec v` and `IsNullVec minkowskiBilin v ∧ v ≠ 0`. -/
theorem isLightlikeVec_iff_isNullVec_and_ne_zero {v : Fin 4 → ℝ} :
    IsLightlikeVec v ↔ IsNullVec minkowskiBilin v ∧ v ≠ 0 := by
  rw [isLightlikeVec_iff, isNullVec_minkowskiBilin_iff]

/-- Exhaustive causal trichotomy in $E_1^4$: every vector `v : Fin 4 → ℝ` is spacelike-or-zero,
timelike, or lightlike. -/
theorem causal_trichotomy_minkowski (v : Fin 4 → ℝ) :
    IsSpacelikeOrZero v ∨ IsTimelikeVec minkowskiBilin v ∨ IsLightlikeVec v := by
  rcases lt_trichotomy (minkowskiInner v v) 0 with hlt | heq | hgt
  · exact Or.inr (Or.inl ((isTimelikeVec_minkowskiBilin_iff v).mpr hlt))
  · rcases eq_or_ne v 0 with rfl | hne
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr ⟨heq, hne⟩)
  · exact Or.inl (Or.inl hgt)

/-- Spacelike-or-zero and timelike vectors in $E_1^4$ are mutually exclusive. -/
theorem not_isSpacelikeOrZero_and_isTimelikeVec (v : Fin 4 → ℝ) :
    ¬ (IsSpacelikeOrZero v ∧ IsTimelikeVec minkowskiBilin v) := by
  rintro ⟨hsp | rfl, htl⟩
  · exact lt_asymm hsp ((isTimelikeVec_minkowskiBilin_iff v).mp htl)
  · have h0 := (isTimelikeVec_minkowskiBilin_iff 0).mp htl; simp [minkowskiInner_apply] at h0

/-- Spacelike-or-zero and lightlike vectors in $E_1^4$ are mutually exclusive. -/
theorem not_isSpacelikeOrZero_and_isLightlikeVec (v : Fin 4 → ℝ) :
    ¬ (IsSpacelikeOrZero v ∧ IsLightlikeVec v) := by
  rintro ⟨hsp | rfl, hnull, hne⟩
  · exact hsp.ne' hnull
  · exact hne rfl

/-- Timelike and lightlike vectors in $E_1^4$ are mutually exclusive. -/
theorem not_isTimelikeVec_and_isLightlikeVec (v : Fin 4 → ℝ) :
    ¬ (IsTimelikeVec minkowskiBilin v ∧ IsLightlikeVec v) := by
  rintro ⟨htl, hnull, -⟩; exact ((isTimelikeVec_minkowskiBilin_iff v).mp htl).ne hnull

/-- A curve `c : ℝ → Fin 4 → ℝ` is regular on `L ⊆ ℝ` if `minkowskiNorm (deriv c s) ≠ 0` on `L`. -/
def IsRegularCurveOn (c : ℝ → Fin 4 → ℝ) (L : Set ℝ) : Prop :=
  ∀ s ∈ L, minkowskiNorm (deriv c s) ≠ 0
lemma isRegularCurveOn_def (c : ℝ → Fin 4 → ℝ) (L : Set ℝ) :
    IsRegularCurveOn c L = ∀ s ∈ L, minkowskiNorm (deriv c s) ≠ 0 := rfl
@[simp, grind =] lemma isRegularCurveOn_iff {c : ℝ → Fin 4 → ℝ} {L : Set ℝ} :
    IsRegularCurveOn c L ↔ ∀ s ∈ L, minkowskiNorm (deriv c s) ≠ 0 := Iff.rfl

/-- A curve `c` is a regular spacelike curve on `L` if `0 < minkowskiInner (deriv c s) (deriv c s)`
for every `s ∈ L`. -/
def IsSpacelikeCurveOn (c : ℝ → Fin 4 → ℝ) (L : Set ℝ) : Prop :=
  ∀ s ∈ L, 0 < minkowskiInner (deriv c s) (deriv c s)
lemma isSpacelikeCurveOn_def (c : ℝ → Fin 4 → ℝ) (L : Set ℝ) :
    IsSpacelikeCurveOn c L = ∀ s ∈ L, 0 < minkowskiInner (deriv c s) (deriv c s) := rfl
@[simp, grind =] lemma isSpacelikeCurveOn_iff {c : ℝ → Fin 4 → ℝ} {L : Set ℝ} :
    IsSpacelikeCurveOn c L ↔ ∀ s ∈ L, 0 < minkowskiInner (deriv c s) (deriv c s) := Iff.rfl

/-- A curve `c` is parameterized by spacelike arc-length (unit speed) on `L` if
`minkowskiInner (deriv c s) (deriv c s) = 1` for every `s ∈ L`. -/
def IsUnitSpeedSpacelikeOn (c : ℝ → Fin 4 → ℝ) (L : Set ℝ) : Prop :=
  ∀ s ∈ L, minkowskiInner (deriv c s) (deriv c s) = 1
lemma isUnitSpeedSpacelikeOn_def (c : ℝ → Fin 4 → ℝ) (L : Set ℝ) :
    IsUnitSpeedSpacelikeOn c L = ∀ s ∈ L, minkowskiInner (deriv c s) (deriv c s) = 1 := rfl
@[simp, grind =] lemma isUnitSpeedSpacelikeOn_iff {c : ℝ → Fin 4 → ℝ} {L : Set ℝ} :
    IsUnitSpeedSpacelikeOn c L ↔ ∀ s ∈ L, minkowskiInner (deriv c s) (deriv c s) = 1 := Iff.rfl

/-- Every unit-speed spacelike curve on `L` is a regular spacelike curve on `L`. -/
theorem IsUnitSpeedSpacelikeOn.isSpacelikeCurveOn {c : ℝ → Fin 4 → ℝ} {L : Set ℝ}
    (hc : IsUnitSpeedSpacelikeOn c L) : IsSpacelikeCurveOn c L :=
  fun s hs ↦ by rw [hc s hs]; exact zero_lt_one

/-- Every regular spacelike curve on `L` is regular on `L`. -/
theorem IsSpacelikeCurveOn.isRegularCurveOn {c : ℝ → Fin 4 → ℝ} {L : Set ℝ}
    (hc : IsSpacelikeCurveOn c L) : IsRegularCurveOn c L :=
  fun s hs ↦ ((signedNorm_pos_iff minkowski13Sign (deriv c s)).mpr (hc s hs).ne').ne'

end CausalCharacters

/-! ### 2. Smooth Global 1D Arc-Length Reparametrization Engine -/

section ArcLengthReparam

/-- Signed Minkowski arc-length function `u ↦ ∫ t in u₀..u, minkowskiNorm (deriv c t)`. -/
noncomputable def arcLengthMap (c : ℝ → Fin 4 → ℝ) (u₀ u : ℝ) : ℝ :=
  ∫ t in u₀..u, minkowskiNorm (deriv c t)
lemma arcLengthMap_def (c : ℝ → Fin 4 → ℝ) (u₀ u : ℝ) :
    arcLengthMap c u₀ u = ∫ t in u₀..u, minkowskiNorm (deriv c t) := rfl
@[simp, grind =] lemma arcLengthMap_self (c : ℝ → Fin 4 → ℝ) (u₀ : ℝ) :
    arcLengthMap c u₀ u₀ = 0 := intervalIntegral.integral_same

/-- Unit-speed reparametrization `s ↦ c (Function.invFunOn (arcLengthMap c u₀) I s)`. -/
noncomputable def unitSpeedReparam (c : ℝ → Fin 4 → ℝ) (I : Set ℝ) (u₀ s : ℝ) : Fin 4 → ℝ :=
  c (Function.invFunOn (arcLengthMap c u₀) I s)
lemma unitSpeedReparam_def (c : ℝ → Fin 4 → ℝ) (I : Set ℝ) (u₀ s : ℝ) :
    unitSpeedReparam c I u₀ s = c (Function.invFunOn (arcLengthMap c u₀) I s) := rfl

private lemma contDiffOn_minkowskiInner {n : WithTop ℕ∞} {v w : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hv : ContDiffOn ℝ n v I) (hw : ContDiffOn ℝ n w I) :
    ContDiffOn ℝ n (fun u ↦ minkowskiInner (v u) (w u)) I := by
  have hvi := contDiffOn_pi.mp hv; have hwi := contDiffOn_pi.mp hw
  exact (((((hvi 0).neg.mul (hwi 0)).add ((hvi 1).mul (hwi 1))).add
    ((hvi 2).mul (hwi 2))).add ((hvi 3).mul (hwi 3))).congr fun _ _ ↦ by
      simp [minkowskiInner_apply]

/-- Smoothness (`ContDiffOn ℝ n`) of `u ↦ minkowskiNorm (v u)` on an open set `I` along any
non-null vector field `v`. -/
theorem contDiffOn_minkowskiNorm_of_ne_zero {n : WithTop ℕ∞} {v : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hv : ContDiffOn ℝ n v I)
    (hne : ∀ u ∈ I, minkowskiInner (v u) (v u) ≠ 0) :
    ContDiffOn ℝ n (fun u ↦ minkowskiNorm (v u)) I := by
  intro u hu
  let q : ℝ → ℝ := fun t ↦ minkowskiInner (v t) (v t)
  have hq_cd : ContDiffAt ℝ n q u :=
    (contDiffOn_minkowskiInner hv hv).contDiffAt (hI_open.mem_nhds hu)
  rcases lt_or_gt_of_ne (hne u hu) with hlt | hgt
  · have hev : (fun t ↦ minkowskiNorm (v t)) =ᶠ[𝓝 u] fun t ↦ Real.sqrt (-q t) := by
      filter_upwards [hq_cd.continuousAt.eventually (gt_mem_nhds hlt)] with t ht
      rw [minkowskiNorm_def, signedNorm_def, ← minkowskiInner_def, abs_of_neg ht]
    exact (((hq_cd.neg).sqrt (neg_ne_zero.mpr hlt.ne)).congr_of_eventuallyEq hev).contDiffWithinAt
  · have hev : (fun t ↦ minkowskiNorm (v t)) =ᶠ[𝓝 u] fun t ↦ Real.sqrt (q t) := by
      filter_upwards [hq_cd.continuousAt.eventually (lt_mem_nhds hgt)] with t ht
      rw [minkowskiNorm_def, signedNorm_def, ← minkowskiInner_def, abs_of_pos ht]
    exact ((hq_cd.sqrt hgt.ne').congr_of_eventuallyEq hev).contDiffWithinAt

/-- Positivity `0 < minkowskiNorm (deriv c u)` along a regular spacelike curve on `I`. -/
theorem minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn {c : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hc_space : IsSpacelikeCurveOn c I) {u : ℝ} (hu : u ∈ I) :
    0 < minkowskiNorm (deriv c u) :=
  (signedNorm_pos_iff minkowski13Sign (deriv c u)).mpr (hc_space u hu).ne'

/-- Smoothness (`ContDiffOn ℝ ∞`) of `u ↦ minkowskiNorm (deriv c u)` on an open set `I`. -/
theorem contDiffOn_minkowskiNorm_deriv {c : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hc_smooth : ContDiffOn ℝ ∞ c I) (hc_space : IsSpacelikeCurveOn c I) :
    ContDiffOn ℝ ∞ (fun u ↦ minkowskiNorm (deriv c u)) I :=
  contDiffOn_minkowskiNorm_of_ne_zero hI_open (hc_smooth.deriv_of_isOpen hI_open (by simp))
    fun u hu ↦ (hc_space u hu).ne'

/-- Fundamental theorem of calculus for `arcLengthMap c u₀` on an open convex set `I`. -/
theorem hasDerivAt_arcLengthMap {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ u : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hu : u ∈ I) :
    HasDerivAt (arcLengthMap c u₀) (minkowskiNorm (deriv c u)) u := by
  let f : ℝ → ℝ := fun t ↦ minkowskiNorm (deriv c t)
  have hdc : ContinuousOn (deriv c) I := hc_smooth.continuousOn_deriv_of_isOpen hI_open (by simp)
  have hi (i : Fin 4) : ContinuousOn (fun t ↦ deriv c t i) I :=
    (continuous_apply i).comp_continuousOn hdc
  have hq : ContinuousOn (fun t ↦ minkowskiInner (deriv c t) (deriv c t)) I := by
    have hsum : ContinuousOn (fun t ↦ -(deriv c t 0 * deriv c t 0) +
        deriv c t 1 * deriv c t 1 + deriv c t 2 * deriv c t 2 +
        deriv c t 3 * deriv c t 3) I :=
      (((((hi 0).neg.mul (hi 0)).add ((hi 1).mul (hi 1))).add
        ((hi 2).mul (hi 2))).add ((hi 3).mul (hi 3))).congr fun _ _ ↦ by
          simp [Pi.neg_apply, Pi.mul_apply, Pi.add_apply]
    exact hsum.congr fun t _ ↦ by rw [minkowskiInner_apply]; ring
  have hf_cont : ContinuousOn f I :=
    Real.continuous_sqrt.comp_continuousOn (continuous_abs.comp_continuousOn hq)
  exact intervalIntegral.integral_hasDerivAt_right
    ((hf_cont.mono (hI_conv.ordConnected.uIcc_subset hu₀ hu)).intervalIntegrable)
    (hf_cont.stronglyMeasurableAtFilter hI_open u hu)
    (hf_cont.continuousAt (hI_open.mem_nhds hu))

/-- Pointwise derivative `deriv (arcLengthMap c u₀) u = minkowskiNorm (deriv c u)` on `I`. -/
theorem deriv_arcLengthMap {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ u : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hu : u ∈ I) :
    deriv (arcLengthMap c u₀) u = minkowskiNorm (deriv c u) :=
  (hasDerivAt_arcLengthMap hI_open hI_conv hu₀ hc_smooth hu).deriv

/-- Smoothness (`ContDiffOn ℝ ∞`) of `arcLengthMap c u₀` on an open convex set `I`. -/
theorem contDiffOn_arcLengthMap {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hc_space : IsSpacelikeCurveOn c I) :
    ContDiffOn ℝ ∞ (arcLengthMap c u₀) I := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen hI_open]
  exact ⟨fun u hu ↦
    (hasDerivAt_arcLengthMap hI_open hI_conv hu₀ hc_smooth hu).differentiableAt
      |>.differentiableWithinAt,
    (contDiffOn_minkowskiNorm_deriv hI_open hc_smooth hc_space).congr fun _ hu ↦
      deriv_arcLengthMap hI_open hI_conv hu₀ hc_smooth hu⟩

/-- Strict monotonicity of `arcLengthMap c u₀` on an open convex set `I`. -/
theorem strictMonoOn_arcLengthMap {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hc_space : IsSpacelikeCurveOn c I) :
    StrictMonoOn (arcLengthMap c u₀) I := by
  refine strictMonoOn_of_deriv_pos hI_conv (fun _ hu ↦
    (hasDerivAt_arcLengthMap hI_open hI_conv hu₀ hc_smooth hu).continuousAt.continuousWithinAt)
    fun _ hu ↦ ?_
  rw [deriv_arcLengthMap hI_open hI_conv hu₀ hc_smooth (interior_subset hu)]
  exact minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn hc_space (interior_subset hu)

/-- Bijectivity of `arcLengthMap c u₀` from `I` onto `arcLengthMap c u₀ '' I`. -/
theorem bijOn_arcLengthMap {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hc_space : IsSpacelikeCurveOn c I) :
    Set.BijOn (arcLengthMap c u₀) I (arcLengthMap c u₀ '' I) :=
  (strictMonoOn_arcLengthMap hI_open hI_conv hu₀ hc_smooth hc_space).injOn.bijOn_image

private lemma openPartialHomeomorph_arcLengthMap {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ u : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hc_space : IsSpacelikeCurveOn c I) (hu : u ∈ I) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ,
      (e : ℝ → ℝ) = arcLengthMap c u₀ ∧ u ∈ e.source ∧ arcLengthMap c u₀ u ∈ e.target := by
  have hcd : ContDiffAt ℝ ∞ (arcLengthMap c u₀) u :=
    (contDiffOn_arcLengthMap hI_open hI_conv hu₀ hc_smooth hc_space).contDiffAt
      (hI_open.mem_nhds hu)
  have hfderiv := (hasDerivAt_arcLengthMap hI_open hI_conv hu₀ hc_smooth hu).hasFDerivAt_equiv
    (minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn hc_space hu).ne'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨hcd.toOpenPartialHomeomorph (arcLengthMap c u₀) hfderiv hn,
    hcd.toOpenPartialHomeomorph_coe hfderiv hn,
    hcd.mem_toOpenPartialHomeomorph_source hfderiv hn,
    hcd.image_mem_toOpenPartialHomeomorph_target hfderiv hn⟩

/-- Openness of the arc-length parameter domain `arcLengthMap c u₀ '' I`. -/
theorem isOpen_image_arcLengthMap {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hc_space : IsSpacelikeCurveOn c I) :
    IsOpen (arcLengthMap c u₀ '' I) := by
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨u, hu, rfl⟩
  obtain ⟨e, he_coe, hu_src, _⟩ :=
    openPartialHomeomorph_arcLengthMap hI_open hI_conv hu₀ hc_smooth hc_space hu
  have hmem_sub : arcLengthMap c u₀ u ∈ e '' (e.source ∩ I) := by
    rw [← he_coe]; exact ⟨u, ⟨hu_src, hu⟩, rfl⟩
  exact Filter.mem_of_superset ((e.isOpen_image_source_inter hI_open).mem_nhds hmem_sub)
    (by rw [he_coe]; exact Set.image_mono Set.inter_subset_right)

/-- Preconnectedness of the arc-length parameter domain `arcLengthMap c u₀ '' I`. -/
theorem isPreconnected_image_arcLengthMap {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) : IsPreconnected (arcLengthMap c u₀ '' I) :=
  hI_conv.isPreconnected.image _ fun _ hu ↦
    (hasDerivAt_arcLengthMap hI_open hI_conv hu₀ hc_smooth hu).continuousAt.continuousWithinAt

/-- Convexity of the arc-length parameter domain `arcLengthMap c u₀ '' I` in `ℝ`. -/
theorem convex_image_arcLengthMap {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) : Convex ℝ (arcLengthMap c u₀ '' I) :=
  (isPreconnected_image_arcLengthMap hI_open hI_conv hu₀ hc_smooth).convex

/-- Bijectivity of `Function.invFunOn (arcLengthMap c u₀) I` from `arcLengthMap c u₀ '' I` onto
`I`. -/
theorem bijOn_invFunOn_arcLengthMap {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hc_space : IsSpacelikeCurveOn c I) :
    Set.BijOn (Function.invFunOn (arcLengthMap c u₀) I) (arcLengthMap c u₀ '' I) I := by
  have hbij := bijOn_arcLengthMap hI_open hI_conv hu₀ hc_smooth hc_space
  exact hbij.invOn_invFunOn.symm.bijOn hbij.surjOn.mapsTo_invFunOn hbij.mapsTo

/-- Left-inverse identity `Function.invFunOn (arcLengthMap c u₀) I (arcLengthMap c u₀ u) = u` on
`I`. -/
theorem invFunOn_arcLengthMap_apply {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ u : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hc_space : IsSpacelikeCurveOn c I) (hu : u ∈ I) :
    Function.invFunOn (arcLengthMap c u₀) I (arcLengthMap c u₀ u) = u :=
  (bijOn_arcLengthMap hI_open hI_conv hu₀ hc_smooth hc_space).injOn.leftInvOn_invFunOn hu

/-- Right-inverse identity `arcLengthMap c u₀ (Function.invFunOn (arcLengthMap c u₀) I s) = s` on
`arcLengthMap c u₀ '' I`. -/
theorem arcLengthMap_invFunOn_apply {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ s : ℝ}
    (hs : s ∈ arcLengthMap c u₀ '' I) :
    arcLengthMap c u₀ (Function.invFunOn (arcLengthMap c u₀) I s) = s := Function.invFunOn_eq hs

/-- Membership `Function.invFunOn (arcLengthMap c u₀) I s ∈ I` for `s ∈ arcLengthMap c u₀ '' I`. -/
theorem invFunOn_arcLengthMap_mem {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ s : ℝ}
    (hs : s ∈ arcLengthMap c u₀ '' I) :
    Function.invFunOn (arcLengthMap c u₀) I s ∈ I := Function.invFunOn_mem hs

/-- Smoothness (`ContDiffOn ℝ ∞`) of `Function.invFunOn (arcLengthMap c u₀) I` on
`arcLengthMap c u₀ '' I`. -/
theorem contDiffOn_invFunOn_arcLengthMap {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hc_space : IsSpacelikeCurveOn c I) :
    ContDiffOn ℝ ∞ (Function.invFunOn (arcLengthMap c u₀) I) (arcLengthMap c u₀ '' I) := by
  intro s hs
  let φ := Function.invFunOn (arcLengthMap c u₀) I
  have huI : φ s ∈ I := invFunOn_arcLengthMap_mem hs
  have hψφ : arcLengthMap c u₀ (φ s) = s := arcLengthMap_invFunOn_apply hs
  obtain ⟨e, he_coe, hu_src, hs_tgt'⟩ :=
    openPartialHomeomorph_arcLengthMap hI_open hI_conv hu₀ hc_smooth hc_space huI
  have hs_tgt : s ∈ e.target := hψφ ▸ hs_tgt'
  have hsymm_eq : e.symm s = φ s := by have h1 := e.left_inv hu_src; rwa [he_coe, hψφ] at h1
  have hcd_symm : ContDiffAt ℝ ∞ e.symm s := by
    refine e.contDiffAt_symm_deriv (minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn hc_space huI).ne'
      hs_tgt ?_ ?_
    · rw [hsymm_eq, he_coe]; exact hasDerivAt_arcLengthMap hI_open hI_conv hu₀ hc_smooth huI
    · rw [hsymm_eq, he_coe]
      exact (contDiffOn_arcLengthMap hI_open hI_conv hu₀ hc_smooth hc_space).contDiffAt
        (hI_open.mem_nhds huI)
  have hsW : s ∈ e '' (e.source ∩ I) := ⟨φ s, ⟨hu_src, huI⟩, by rw [he_coe, hψφ]⟩
  have hev : φ =ᶠ[𝓝 s] e.symm := by
    filter_upwards [(e.isOpen_image_source_inter hI_open).mem_nhds hsW] with t ht
    rcases ht with ⟨v, ⟨hvs, hvI⟩, rfl⟩
    change Function.invFunOn (arcLengthMap c u₀) I (e v) = e.symm (e v)
    rw [he_coe, invFunOn_arcLengthMap_apply hI_open hI_conv hu₀ hc_smooth hc_space hvI,
      ← he_coe, e.left_inv hvs]
  exact (hcd_symm.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Inverse derivative formula for `Function.invFunOn (arcLengthMap c u₀) I` at
`s ∈ arcLengthMap c u₀ '' I`. -/
theorem hasDerivAt_invFunOn_arcLengthMap {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ s : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hc_space : IsSpacelikeCurveOn c I)
    (hs : s ∈ arcLengthMap c u₀ '' I) :
    HasDerivAt (Function.invFunOn (arcLengthMap c u₀) I)
      (minkowskiNorm (deriv c (Function.invFunOn (arcLengthMap c u₀) I s)))⁻¹ s := by
  have hL_open := isOpen_image_arcLengthMap hI_open hI_conv hu₀ hc_smooth hc_space
  have huI := invFunOn_arcLengthMap_mem hs
  exact HasDerivAt.of_local_left_inverse
    (((contDiffOn_invFunOn_arcLengthMap hI_open hI_conv hu₀ hc_smooth hc_space).contDiffAt
      (hL_open.mem_nhds hs)).continuousAt)
    (hasDerivAt_arcLengthMap hI_open hI_conv hu₀ hc_smooth huI)
    (minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn hc_space huI).ne'
    (Filter.eventually_of_mem (hL_open.mem_nhds hs) fun _ ht ↦ arcLengthMap_invFunOn_apply ht)

/-- Smoothness (`ContDiffOn ℝ ∞`) of `unitSpeedReparam c I u₀` on `arcLengthMap c u₀ '' I`. -/
theorem contDiffOn_unitSpeedReparam {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hc_space : IsSpacelikeCurveOn c I) :
    ContDiffOn ℝ ∞ (unitSpeedReparam c I u₀) (arcLengthMap c u₀ '' I) :=
  hc_smooth.comp (contDiffOn_invFunOn_arcLengthMap hI_open hI_conv hu₀ hc_smooth hc_space)
    fun _ hs ↦ invFunOn_arcLengthMap_mem hs

/-- Chain-rule derivative of `unitSpeedReparam c I u₀` at `s ∈ arcLengthMap c u₀ '' I`. -/
theorem hasDerivAt_unitSpeedReparam {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ s : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hc_space : IsSpacelikeCurveOn c I)
    (hs : s ∈ arcLengthMap c u₀ '' I) :
    HasDerivAt (unitSpeedReparam c I u₀)
      ((minkowskiNorm (deriv c (Function.invFunOn (arcLengthMap c u₀) I s)))⁻¹ •
        deriv c (Function.invFunOn (arcLengthMap c u₀) I s)) s :=
  (((hc_smooth.contDiffAt (hI_open.mem_nhds (invFunOn_arcLengthMap_mem hs))).differentiableAt
    (by simp)).hasDerivAt).scomp s
      (hasDerivAt_invFunOn_arcLengthMap hI_open hI_conv hu₀ hc_smooth hc_space hs)

/-- Reparametrization identity `unitSpeedReparam c I u₀ (arcLengthMap c u₀ u) = c u` on `I`. -/
theorem unitSpeedReparam_arcLengthMap {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ u : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hc_space : IsSpacelikeCurveOn c I) (hu : u ∈ I) :
    unitSpeedReparam c I u₀ (arcLengthMap c u₀ u) = c u := by
  rw [unitSpeedReparam_def, invFunOn_arcLengthMap_apply hI_open hI_conv hu₀ hc_smooth hc_space hu]

/-- The reparametrized curve `unitSpeedReparam c I u₀` has unit spacelike speed on
`arcLengthMap c u₀ '' I`. -/
theorem isUnitSpeedSpacelikeOn_unitSpeedReparam {c : ℝ → Fin 4 → ℝ} {I : Set ℝ} {u₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hc_smooth : ContDiffOn ℝ ∞ c I) (hc_space : IsSpacelikeCurveOn c I) :
    IsUnitSpeedSpacelikeOn (unitSpeedReparam c I u₀) (arcLengthMap c u₀ '' I) := by
  intro s hs; have huI := invFunOn_arcLengthMap_mem hs
  rw [(hasDerivAt_unitSpeedReparam hI_open hI_conv hu₀ hc_smooth hc_space hs).deriv,
    minkowskiInner_def, signedInner_smul_left, signedInner_smul_right, ← minkowskiInner_def]
  set u := Function.invFunOn (arcLengthMap c u₀) I s
  have hnorm_pos := minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn hc_space huI
  have hsq : minkowskiNorm (deriv c u) ^ 2 = minkowskiInner (deriv c u) (deriv c u) := by
    rw [minkowskiNorm_def, sq_signedNorm, ← minkowskiInner_def, abs_of_pos (hc_space u huI)]
  rw [← hsq]; field_simp [hnorm_pos.ne']

end ArcLengthReparam

/-! ### 3. Three Causal Cases of Spacelike Frenet Frames & Sylvester Classification -/

section SpacelikeFrenetCases

/-- The three causal types of non-null Frenet frames along a spacelike curve in $E_1^4$:
- `.timelikeFourth` (Case 1): `e₄` (`e 3`) is timelike (`![1, 1, 1, -1]`)
- `.timelikeThird` (Case 2): `e₃` (`e 2`) is timelike (`![1, 1, -1, 1]`)
- `.timelikeSecond` (Case 3): `e₂` (`e 1`) is timelike (`![1, -1, 1, 1]`). -/
inductive SpacelikeFrenetCase : Type
  | timelikeFourth
  | timelikeThird
  | timelikeSecond
  deriving DecidableEq

/-- Causal sign vector `frameSign sc : Fin 4 → ℝ` (`⟨e_i, e_i⟩`) of a spacelike Frenet frame. -/
def frameSign : SpacelikeFrenetCase → Fin 4 → ℝ
  | .timelikeFourth => singleTimelikeSign 3
  | .timelikeThird => singleTimelikeSign 2
  | .timelikeSecond => singleTimelikeSign 1

lemma frameSign_def (sc : SpacelikeFrenetCase) :
    frameSign sc = match sc with
      | .timelikeFourth => singleTimelikeSign 3
      | .timelikeThird => singleTimelikeSign 2
      | .timelikeSecond => singleTimelikeSign 1 := rfl
@[simp, grind =] lemma frameSign_timelikeFourth :
    frameSign .timelikeFourth = singleTimelikeSign 3 := rfl
@[simp, grind =] lemma frameSign_timelikeThird :
    frameSign .timelikeThird = singleTimelikeSign 2 := rfl
@[simp, grind =] lemma frameSign_timelikeSecond :
    frameSign .timelikeSecond = singleTimelikeSign 1 := rfl
@[simp, grind =] lemma frameSign_zero (sc : SpacelikeFrenetCase) : frameSign sc 0 = 1 := by
  cases sc <;> simp

/-- Frenet ODE sign vector `muSign sc : Fin 3 → ℝ` (`![μ₁, μ₂, μ₃]`) for each causal case. -/
def muSign : SpacelikeFrenetCase → Fin 3 → ℝ
  | .timelikeFourth => ![-1, -1, 1]
  | .timelikeThird => ![-1, 1, 1]
  | .timelikeSecond => ![1, 1, -1]

lemma muSign_def (sc : SpacelikeFrenetCase) :
    muSign sc = match sc with
      | .timelikeFourth => ![-1, -1, 1]
      | .timelikeThird => ![-1, 1, 1]
      | .timelikeSecond => ![1, 1, -1] := rfl
@[simp, grind =] lemma muSign_timelikeFourth_zero : muSign .timelikeFourth 0 = -1 := rfl
@[simp, grind =] lemma muSign_timelikeFourth_one : muSign .timelikeFourth 1 = -1 := rfl
@[simp, grind =] lemma muSign_timelikeFourth_two : muSign .timelikeFourth 2 = 1 := rfl
@[simp, grind =] lemma muSign_timelikeThird_zero : muSign .timelikeThird 0 = -1 := rfl
@[simp, grind =] lemma muSign_timelikeThird_one : muSign .timelikeThird 1 = 1 := rfl
@[simp, grind =] lemma muSign_timelikeThird_two : muSign .timelikeThird 2 = 1 := rfl
@[simp, grind =] lemma muSign_timelikeSecond_zero : muSign .timelikeSecond 0 = 1 := rfl
@[simp, grind =] lemma muSign_timelikeSecond_one : muSign .timelikeSecond 1 = 1 := rfl
@[simp, grind =] lemma muSign_timelikeSecond_two : muSign .timelikeSecond 2 = -1 := rfl

/-- Every `frameSign sc` is a causal sign vector (`(frameSign sc i) ^ 2 = 1`). -/
theorem isCausalSignVec_frameSign (sc : SpacelikeFrenetCase) :
    IsCausalSignVec (frameSign sc) := by cases sc <;> exact isCausalSignVec_singleTimelikeSign _
/-- Every `muSign sc` is a causal sign vector (`(muSign sc i) ^ 2 = 1`). -/
theorem isCausalSignVec_muSign (sc : SpacelikeFrenetCase) : IsCausalSignVec (muSign sc) := by
  intro i; cases sc <;> fin_cases i <;> norm_num
/-- Product of the four causal signs in `frameSign sc` equals `-1`. -/
theorem prod_frameSign (sc : SpacelikeFrenetCase) : ∏ i : Fin 4, frameSign sc i = -1 := by
  cases sc <;> exact prod_singleTimelikeSign _
/-- Universal sign bridge `μ₁ = -ε₂` (`muSign sc 0 = -frameSign sc 1`). -/
theorem muSign_zero_eq (sc : SpacelikeFrenetCase) : muSign sc 0 = -frameSign sc 1 := by
  cases sc <;> norm_num
/-- Universal sign bridge `μ₂ = -ε₂ ε₃` (`muSign sc 1 = -frameSign sc 1 * frameSign sc 2`). -/
theorem muSign_one_eq (sc : SpacelikeFrenetCase) :
    muSign sc 1 = -frameSign sc 1 * frameSign sc 2 := by cases sc <;> norm_num
/-- Universal sign bridge `μ₃ = -ε₃ ε₄` (`muSign sc 2 = -frameSign sc 2 * frameSign sc 3`). -/
theorem muSign_two_eq (sc : SpacelikeFrenetCase) :
    muSign sc 2 = -frameSign sc 2 * frameSign sc 3 := by cases sc <;> norm_num
/-- Universal sign bridge `ε₃ = μ₁ μ₂` (`frameSign sc 2 = muSign sc 0 * muSign sc 1`). -/
theorem frameSign_two_eq_mul_muSign (sc : SpacelikeFrenetCase) :
    frameSign sc 2 = muSign sc 0 * muSign sc 1 := by cases sc <;> norm_num
/-- Universal sign bridge `ε₄ = -ε₂ ε₃` (`frameSign sc 3 = -frameSign sc 1 * frameSign sc 2`). -/
theorem frameSign_three_eq_neg_mul (sc : SpacelikeFrenetCase) :
    frameSign sc 3 = -frameSign sc 1 * frameSign sc 2 := by cases sc <;> norm_num

/-- Injectivity of `frameSign` across the three causal cases. -/
theorem frameSign_injective : Function.Injective frameSign := by
  intro sc₁ sc₂ h
  cases sc₁ <;> cases sc₂
  · rfl
  · have h3 := congr_fun h 3; norm_num at h3
  · have h3 := congr_fun h 3; norm_num at h3
  · have h3 := congr_fun h 3; norm_num at h3
  · rfl
  · have h2 := congr_fun h 2; norm_num at h2
  · have h3 := congr_fun h 3; norm_num at h3
  · have h2 := congr_fun h 2; norm_num at h2
  · rfl

/-- **Sylvester exhaustive classification of spacelike Frenet frames in $E_1^4$**: any
pseudo-orthonormal frame `B` in $E_1^4$ whose initial leg `B 0` is unit spacelike (`δ 0 = 1`) has
causal sign vector `δ = frameSign sc` for a unique `sc : SpacelikeFrenetCase` (ruling out
`![1, -1, -1, -1]`). -/
theorem existsUnique_spacelikeFrenetCase_of_frame {δ : Fin 4 → ℝ} {B : Fin 4 → Fin 4 → ℝ}
    (hB : IsPseudoOrthonormalFrame minkowski13Sign δ B) (hδ0 : δ 0 = 1) :
    ∃! sc : SpacelikeFrenetCase, δ = frameSign sc := by
  have hprod : ∏ i : Fin 4, δ i = -1 := by
    rw [← prod_eq_of_isPseudoOrthonormalFrame isCausalSignVec_minkowski13Sign hB,
      prod_minkowski13Sign]
  rw [Fin.prod_univ_four, hδ0, one_mul] at hprod
  have h1 := (isCausalSignVec_iff_eq_one_or_neg_one.mp hB.isCausalSignVec) 1
  have h2 := (isCausalSignVec_iff_eq_one_or_neg_one.mp hB.isCausalSignVec) 2
  have h3 := (isCausalSignVec_iff_eq_one_or_neg_one.mp hB.isCausalSignVec) 3
  have hex : ∃ sc : SpacelikeFrenetCase, δ = frameSign sc := by
    rcases h1 with hd1 | hd1 <;> rcases h2 with hd2 | hd2 <;> rcases h3 with hd3 | hd3
    · exfalso; rw [hd1, hd2, hd3] at hprod; norm_num at hprod
    · refine ⟨.timelikeFourth, ?_⟩; ext i; fin_cases i <;> simp [hδ0, hd1, hd2, hd3]
    · refine ⟨.timelikeThird, ?_⟩; ext i; fin_cases i <;> simp [hδ0, hd1, hd2, hd3]
    · exfalso; rw [hd1, hd2, hd3] at hprod; norm_num at hprod
    · refine ⟨.timelikeSecond, ?_⟩; ext i; fin_cases i <;> simp [hδ0, hd1, hd2, hd3]
    · exfalso; rw [hd1, hd2, hd3] at hprod; norm_num at hprod
    · exfalso; rw [hd1, hd2, hd3] at hprod; norm_num at hprod
    · exfalso
      let c₁ : ℝ := if B 1 0 = 0 then 1 else B 2 0
      let c₂ : ℝ := if B 1 0 = 0 then 0 else -B 1 0
      let v : Fin 4 → ℝ := c₁ • B 1 + c₂ • B 2
      have hv0 : v 0 = 0 := by
        change c₁ * B 1 0 + c₂ * B 2 0 = 0
        by_cases hb1 : B 1 0 = 0
        · simp [c₁, c₂, hb1]
        · simp only [c₁, c₂, hb1, ↓reduceIte]; ring
      have hc_not_zero : ¬ (c₁ = 0 ∧ c₂ = 0) := by
        by_cases hb1 : B 1 0 = 0 <;> simp [c₁, c₂, hb1]
      have hnonneg : 0 ≤ minkowskiInner v v := by
        rw [minkowskiInner_apply, hv0]
        nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
      have hneg : minkowskiInner v v = -(c₁ ^ 2 + c₂ ^ 2) := by
        dsimp only [v]
        rw [minkowskiInner_def, signedInner_add_left, signedInner_add_right, signedInner_add_right,
          signedInner_smul_left, signedInner_smul_right, signedInner_smul_left,
          signedInner_smul_right, signedInner_smul_left, signedInner_smul_right,
          signedInner_smul_left, signedInner_smul_right,
          hB.signedInner_self 1, hB.signedInner_self 2,
          hB.signedInner_of_ne (by decide : (1 : Fin 4) ≠ 2),
          hB.signedInner_of_ne (by decide : (2 : Fin 4) ≠ 1), hd1, hd2]; ring
      have hpos : 0 < c₁ ^ 2 + c₂ ^ 2 := by
        rcases eq_or_ne c₁ 0 with hc1 | hc1
        · nlinarith [sq_pos_of_ne_zero fun hc2 ↦ hc_not_zero ⟨hc1, hc2⟩]
        · nlinarith [sq_pos_of_ne_zero hc1, sq_nonneg c₂]
      linarith
  obtain ⟨sc, hsc⟩ := hex
  exact ⟨sc, hsc, fun sc' hsc' ↦ frameSign_injective (hsc'.symm.trans hsc)⟩

end SpacelikeFrenetCases

/-! ### 4. Special Spacelike Frenet Curves, Uniqueness & Step 1–4 Builder -/

section SpecialSpacelikeFrenetCurves

/-- A $C^\infty$ unit-speed spacelike curve `c : ℝ → Fin 4 → ℝ` on `L ⊆ ℝ` is a *special spacelike
Frenet curve* of causal case `sc` with positively oriented non-null frame `e` and curvatures
`k₁, k₂, k₃` if `k₁ > 0`, `k₂ > 0`, `k₃ ≠ 0`, and the Frenet ODE system holds on `L`. -/
def IsSpecialSpacelikeFrenetCurveOn (sc : SpacelikeFrenetCase)
    (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ)
    (k₁ k₂ k₃ : ℝ → ℝ) (L : Set ℝ) : Prop :=
  ContDiffOn ℝ ∞ c L ∧ (∀ i : Fin 4, ContDiffOn ℝ ∞ (fun s ↦ e s i) L) ∧
  ContDiffOn ℝ ∞ k₁ L ∧ ContDiffOn ℝ ∞ k₂ L ∧ ContDiffOn ℝ ∞ k₃ L ∧
  (∀ s ∈ L, IsPseudoOrthonormalFrame minkowski13Sign (frameSign sc) (e s)) ∧
  (∀ s ∈ L, (Matrix.of (e s)).det = 1) ∧ (∀ s ∈ L, 0 < k₁ s ∧ 0 < k₂ s ∧ k₃ s ≠ 0) ∧
  (∀ s ∈ L, HasDerivAt c (e s 0) s) ∧
  (∀ s ∈ L, HasDerivAt (fun t ↦ e t 0) (k₁ s • e s 1) s) ∧
  (∀ s ∈ L, HasDerivAt (fun t ↦ e t 1) ((muSign sc 0 * k₁ s) • e s 0 + k₂ s • e s 2) s) ∧
  (∀ s ∈ L, HasDerivAt (fun t ↦ e t 2) ((muSign sc 1 * k₂ s) • e s 1 + k₃ s • e s 3) s) ∧
  (∀ s ∈ L, HasDerivAt (fun t ↦ e t 3) ((muSign sc 2 * k₃ s) • e s 2) s)

lemma isSpecialSpacelikeFrenetCurveOn_def (sc : SpacelikeFrenetCase)
    (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (k₁ k₂ k₃ : ℝ → ℝ) (L : Set ℝ) :
    IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L = (
      ContDiffOn ℝ ∞ c L ∧ (∀ i : Fin 4, ContDiffOn ℝ ∞ (fun s ↦ e s i) L) ∧
      ContDiffOn ℝ ∞ k₁ L ∧ ContDiffOn ℝ ∞ k₂ L ∧ ContDiffOn ℝ ∞ k₃ L ∧
      (∀ s ∈ L, IsPseudoOrthonormalFrame minkowski13Sign (frameSign sc) (e s)) ∧
      (∀ s ∈ L, (Matrix.of (e s)).det = 1) ∧ (∀ s ∈ L, 0 < k₁ s ∧ 0 < k₂ s ∧ k₃ s ≠ 0) ∧
      (∀ s ∈ L, HasDerivAt c (e s 0) s) ∧
      (∀ s ∈ L, HasDerivAt (fun t ↦ e t 0) (k₁ s • e s 1) s) ∧
      (∀ s ∈ L, HasDerivAt (fun t ↦ e t 1) ((muSign sc 0 * k₁ s) • e s 0 + k₂ s • e s 2) s) ∧
      (∀ s ∈ L, HasDerivAt (fun t ↦ e t 2) ((muSign sc 1 * k₂ s) • e s 1 + k₃ s • e s 3) s) ∧
      (∀ s ∈ L, HasDerivAt (fun t ↦ e t 3) ((muSign sc 2 * k₃ s) • e s 2) s)) := rfl

@[simp, grind =] lemma isSpecialSpacelikeFrenetCurveOn_iff {sc : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ} :
    IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L ↔
      ContDiffOn ℝ ∞ c L ∧ (∀ i : Fin 4, ContDiffOn ℝ ∞ (fun s ↦ e s i) L) ∧
      ContDiffOn ℝ ∞ k₁ L ∧ ContDiffOn ℝ ∞ k₂ L ∧ ContDiffOn ℝ ∞ k₃ L ∧
      (∀ s ∈ L, IsPseudoOrthonormalFrame minkowski13Sign (frameSign sc) (e s)) ∧
      (∀ s ∈ L, (Matrix.of (e s)).det = 1) ∧ (∀ s ∈ L, 0 < k₁ s ∧ 0 < k₂ s ∧ k₃ s ≠ 0) ∧
      (∀ s ∈ L, HasDerivAt c (e s 0) s) ∧
      (∀ s ∈ L, HasDerivAt (fun t ↦ e t 0) (k₁ s • e s 1) s) ∧
      (∀ s ∈ L, HasDerivAt (fun t ↦ e t 1) ((muSign sc 0 * k₁ s) • e s 0 + k₂ s • e s 2) s) ∧
      (∀ s ∈ L, HasDerivAt (fun t ↦ e t 2) ((muSign sc 1 * k₂ s) • e s 1 + k₃ s • e s 3) s) ∧
      (∀ s ∈ L, HasDerivAt (fun t ↦ e t 3) ((muSign sc 2 * k₃ s) • e s 2) s) := Iff.rfl

private lemma det_row_cycle4 (v₀ v₁ v₂ v₃ : Fin 4 → ℝ) :
    Matrix.det ![v₃, v₀, v₁, v₂] = -Matrix.det ![v₀, v₁, v₂, v₃] := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 3
  have hσ_sign : Equiv.Perm.sign σ = -1 := by decide
  have hsub : Matrix.of ![v₃, v₀, v₁, v₂] =
      Matrix.submatrix (Matrix.of ![v₀, v₁, v₂, v₃]) σ id := by
    ext i j; fin_cases i
    · have h0 : σ 0 = 3 := by decide
      simp [h0]
    · have h1 : σ 1 = 0 := by decide
      simp [h1]
    · have h2 : σ 2 = 1 := by decide
      simp [h2]
    · have h3 : σ 3 = 2 := by decide
      simp [h3]
  change Matrix.det (Matrix.of ![v₃, v₀, v₁, v₂]) = -Matrix.det (Matrix.of ![v₀, v₁, v₂, v₃])
  rw [hsub, Matrix.det_permute, hσ_sign]; simp

private lemma abs_frameSign_eq_one (sc : SpacelikeFrenetCase) (i : Fin 4) :
    |frameSign sc i| = 1 := by
  rcases (isCausalSignVec_iff_eq_one_or_neg_one.mp (isCausalSignVec_frameSign sc)) i with h | h <;>
    simp [h]

private lemma eq_neg_det_mul_frameSign_lorentzCross4 {sc : SpacelikeFrenetCase}
    {B : Fin 4 → Fin 4 → ℝ} (hB : IsPseudoOrthonormalFrame minkowski13Sign (frameSign sc) B) :
    B 3 = (-(Matrix.of B).det * frameSign sc 3) • lorentzCross4 (B 0) (B 1) (B 2) := by
  have hε := isCausalSignVec_minkowski13Sign
  have hpair (j : Fin 4) :
      signedInner minkowski13Sign (lorentzCross4 (B 0) (B 1) (B 2)) (B j) =
        if j = 3 then -(Matrix.of B).det else 0 := by
    rcases eq_or_ne j 3 with rfl | hj3
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, lorentzCross4_def,
        signedInner_signedCross4 hε, det_row_cycle4]
      have hmat : Matrix.of ![B 0, B 1, B 2, B 3] = Matrix.of B := by
        ext i k; fin_cases i <;> rfl
      exact congr_arg Neg.neg (congr_arg Matrix.det hmat)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj3]
      fin_cases j
      · exact signedInner_signedCross4_left hε (B 0) (B 1) (B 2)
      · exact signedInner_signedCross4_mid hε (B 0) (B 1) (B 2)
      · exact signedInner_signedCross4_right hε (B 0) (B 1) (B 2)
      · exact absurd rfl hj3
  rw [eq_sum_dualOneForm_smul hε hB (lorentzCross4 (B 0) (B 1) (B 2)),
    Finset.sum_eq_single 3 (fun j _ hj3 ↦ by
      rw [dualOneForm_apply, hpair j, ite_eq_right_iff.mpr fun h ↦ absurd h hj3,
        mul_zero, zero_smul]) (fun h3 ↦ absurd (Finset.mem_univ 3) h3)]
  rw [dualOneForm_apply, hpair 3, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_smul]
  have hd : (Matrix.of B).det * (Matrix.of B).det = 1 := by
    simpa [sq] using det_matrix_of_isPseudoOrthonormalFrame_sq hε hB
  have hf : frameSign sc 3 * frameSign sc 3 = 1 := (isCausalSignVec_frameSign sc).mul_self 3
  have hmul : (-(Matrix.of B).det * frameSign sc 3) * (frameSign sc 3 * -(Matrix.of B).det) = 1 :=
    calc (-(Matrix.of B).det * frameSign sc 3) * (frameSign sc 3 * -(Matrix.of B).det)
        = ((Matrix.of B).det * (Matrix.of B).det) * (frameSign sc 3 * frameSign sc 3) := by ring
      _ = 1 := by rw [hd, hf, one_mul]
  rw [hmul, one_smul]

namespace IsSpecialSpacelikeFrenetCurveOn

variable {sc : SpacelikeFrenetCase} {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ}
  {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}

/-- Smoothness (`ContDiffOn ℝ ∞`) of `c` on `L`. -/
theorem contDiffOn_curve (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) :
    ContDiffOn ℝ ∞ c L := h.1
/-- Smoothness (`ContDiffOn ℝ ∞`) of `s ↦ e s i` on `L`. -/
theorem contDiffOn_frame (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun s ↦ e s i) L := h.2.1 i
/-- Smoothness (`ContDiffOn ℝ ∞`) of `k₁` on `L`. -/
theorem contDiffOn_k₁ (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) :
    ContDiffOn ℝ ∞ k₁ L := h.2.2.1
/-- Smoothness (`ContDiffOn ℝ ∞`) of `k₂` on `L`. -/
theorem contDiffOn_k₂ (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) :
    ContDiffOn ℝ ∞ k₂ L := h.2.2.2.1
/-- Smoothness (`ContDiffOn ℝ ∞`) of `k₃` on `L`. -/
theorem contDiffOn_k₃ (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) :
    ContDiffOn ℝ ∞ k₃ L := h.2.2.2.2.1
/-- Pseudo-orthonormality of `e s` with causal signs `frameSign sc` at `s ∈ L`. -/
theorem isPseudoOrthonormalFrame (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    {s : ℝ} (hs : s ∈ L) :
    IsPseudoOrthonormalFrame minkowski13Sign (frameSign sc) (e s) := h.2.2.2.2.2.1 s hs
/-- Positive orientation `(Matrix.of (e s)).det = 1` at `s ∈ L`. -/
theorem det_frame (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) {s : ℝ} (hs : s ∈ L) :
    (Matrix.of (e s)).det = 1 := h.2.2.2.2.2.2.1 s hs
/-- Positivity `0 < k₁ s` at `s ∈ L`. -/
theorem k₁_pos (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) {s : ℝ} (hs : s ∈ L) :
    0 < k₁ s := (h.2.2.2.2.2.2.2.1 s hs).1
/-- Positivity `0 < k₂ s` at `s ∈ L`. -/
theorem k₂_pos (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) {s : ℝ} (hs : s ∈ L) :
    0 < k₂ s := (h.2.2.2.2.2.2.2.1 s hs).2.1
/-- Nonvanishing `k₃ s ≠ 0` at `s ∈ L`. -/
theorem k₃_ne_zero (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) {s : ℝ} (hs : s ∈ L) :
    k₃ s ≠ 0 := (h.2.2.2.2.2.2.2.1 s hs).2.2
/-- Nonvanishing `k₁ s ≠ 0` at `s ∈ L`. -/
theorem k₁_ne_zero (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) {s : ℝ} (hs : s ∈ L) :
    k₁ s ≠ 0 := (h.k₁_pos hs).ne'
/-- Nonvanishing `k₂ s ≠ 0` at `s ∈ L`. -/
theorem k₂_ne_zero (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) {s : ℝ} (hs : s ∈ L) :
    k₂ s ≠ 0 := (h.k₂_pos hs).ne'
/-- `HasDerivAt c (e s 0) s` at `s ∈ L`. -/
theorem hasDerivAt_curve (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    {s : ℝ} (hs : s ∈ L) : HasDerivAt c (e s 0) s := h.2.2.2.2.2.2.2.2.1 s hs
/-- `HasDerivAt` of `e · 0` (`e₁`) at `s ∈ L`. -/
theorem hasDerivAt_e0 (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    {s : ℝ} (hs : s ∈ L) : HasDerivAt (fun t ↦ e t 0) (k₁ s • e s 1) s :=
  h.2.2.2.2.2.2.2.2.2.1 s hs
/-- `HasDerivAt` of `e · 1` (`e₂`) at `s ∈ L`. -/
theorem hasDerivAt_e1 (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    {s : ℝ} (hs : s ∈ L) :
    HasDerivAt (fun t ↦ e t 1) ((muSign sc 0 * k₁ s) • e s 0 + k₂ s • e s 2) s :=
  h.2.2.2.2.2.2.2.2.2.2.1 s hs
/-- `HasDerivAt` of `e · 2` (`e₃`) at `s ∈ L`. -/
theorem hasDerivAt_e2 (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    {s : ℝ} (hs : s ∈ L) :
    HasDerivAt (fun t ↦ e t 2) ((muSign sc 1 * k₂ s) • e s 1 + k₃ s • e s 3) s :=
  h.2.2.2.2.2.2.2.2.2.2.2.1 s hs
/-- `HasDerivAt` of `e · 3` (`e₄`) at `s ∈ L`. -/
theorem hasDerivAt_e3 (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    {s : ℝ} (hs : s ∈ L) :
    HasDerivAt (fun t ↦ e t 3) ((muSign sc 2 * k₃ s) • e s 2) s :=
  h.2.2.2.2.2.2.2.2.2.2.2.2 s hs
/-- Pointwise velocity `deriv c s = e s 0` at `s ∈ L`. -/
theorem deriv_curve (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    {s : ℝ} (hs : s ∈ L) : deriv c s = e s 0 := (h.hasDerivAt_curve hs).deriv
/-- Pointwise derivative `deriv (fun t ↦ e t 0) s = k₁ s • e s 1` at `s ∈ L`. -/
theorem deriv_e0 (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    {s : ℝ} (hs : s ∈ L) : deriv (fun t ↦ e t 0) s = k₁ s • e s 1 := (h.hasDerivAt_e0 hs).deriv
/-- Pointwise derivative `deriv (fun t ↦ e t 1) s` at `s ∈ L`. -/
theorem deriv_e1 (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    {s : ℝ} (hs : s ∈ L) :
    deriv (fun t ↦ e t 1) s = (muSign sc 0 * k₁ s) • e s 0 + k₂ s • e s 2 :=
  (h.hasDerivAt_e1 hs).deriv
/-- Pointwise derivative `deriv (fun t ↦ e t 2) s` at `s ∈ L`. -/
theorem deriv_e2 (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    {s : ℝ} (hs : s ∈ L) :
    deriv (fun t ↦ e t 2) s = (muSign sc 1 * k₂ s) • e s 1 + k₃ s • e s 3 :=
  (h.hasDerivAt_e2 hs).deriv
/-- Pointwise derivative `deriv (fun t ↦ e t 3) s` at `s ∈ L`. -/
theorem deriv_e3 (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    {s : ℝ} (hs : s ∈ L) :
    deriv (fun t ↦ e t 3) s = (muSign sc 2 * k₃ s) • e s 2 :=
  (h.hasDerivAt_e3 hs).deriv
/-- Every special spacelike Frenet curve on `L` has unit spacelike speed on `L`. -/
theorem isUnitSpeedSpacelikeOn (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) :
    IsUnitSpeedSpacelikeOn c L := fun s hs ↦ by
  rw [h.deriv_curve hs, minkowskiInner_def, (h.isPseudoOrthonormalFrame hs).signedInner_self 0,
    frameSign_zero]
/-- Monotonicity of `IsSpecialSpacelikeFrenetCurveOn` with respect to subset inclusion `J ⊆ L`. -/
theorem mono {J : Set ℝ} (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) (hJL : J ⊆ L) :
    IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ J :=
  ⟨h.contDiffOn_curve.mono hJL, fun i ↦ (h.contDiffOn_frame i).mono hJL,
    h.contDiffOn_k₁.mono hJL, h.contDiffOn_k₂.mono hJL, h.contDiffOn_k₃.mono hJL,
    fun _ hs ↦ h.isPseudoOrthonormalFrame (hJL hs), fun _ hs ↦ h.det_frame (hJL hs),
    fun _ hs ↦ ⟨h.k₁_pos (hJL hs), h.k₂_pos (hJL hs), h.k₃_ne_zero (hJL hs)⟩,
    fun _ hs ↦ h.hasDerivAt_curve (hJL hs), fun _ hs ↦ h.hasDerivAt_e0 (hJL hs),
    fun _ hs ↦ h.hasDerivAt_e1 (hJL hs), fun _ hs ↦ h.hasDerivAt_e2 (hJL hs),
    fun _ hs ↦ h.hasDerivAt_e3 (hJL hs)⟩
/-- Extraction of `k₁ s` as `minkowskiNorm (deriv (fun t ↦ e t 0) s)`. -/
theorem k₁_eq_minkowskiNorm (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    {s : ℝ} (hs : s ∈ L) : k₁ s = minkowskiNorm (deriv (fun t ↦ e t 0) s) := by
  rw [h.deriv_e0 hs, minkowskiNorm_def, signedNorm_smul, abs_of_pos (h.k₁_pos hs),
    signedNorm_def, (h.isPseudoOrthonormalFrame hs).signedInner_self 1,
    abs_frameSign_eq_one sc 1, Real.sqrt_one, mul_one]
/-- Extraction of `e s 1` as `(k₁ s)⁻¹ • deriv (fun t ↦ e t 0) s`. -/
theorem e₁_eq (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) {s : ℝ} (hs : s ∈ L) :
    e s 1 = (k₁ s)⁻¹ • deriv (fun t ↦ e t 0) s := by
  rw [h.deriv_e0 hs, inv_smul_smul₀ (h.k₁_ne_zero hs)]
/-- Extraction of `k₂ s` as the Minkowski norm of `e₁' - (μ₁ k₁) e₀`. -/
theorem k₂_eq_minkowskiNorm (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    {s : ℝ} (hs : s ∈ L) :
    k₂ s = minkowskiNorm (deriv (fun t ↦ e t 1) s - (muSign sc 0 * k₁ s) • e s 0) := by
  rw [h.deriv_e1 hs, add_sub_cancel_left, minkowskiNorm_def, signedNorm_smul,
    abs_of_pos (h.k₂_pos hs), signedNorm_def,
    (h.isPseudoOrthonormalFrame hs).signedInner_self 2,
    abs_frameSign_eq_one sc 2, Real.sqrt_one, mul_one]
/-- Extraction of `e s 2` as
`(k₂ s)⁻¹ • (deriv (fun t ↦ e t 1) s - (muSign sc 0 * k₁ s) • e s 0)`. -/
theorem e₂_eq (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) {s : ℝ} (hs : s ∈ L) :
    e s 2 = (k₂ s)⁻¹ • (deriv (fun t ↦ e t 1) s - (muSign sc 0 * k₁ s) • e s 0) := by
  rw [h.deriv_e1 hs, add_sub_cancel_left, inv_smul_smul₀ (h.k₂_ne_zero hs)]
/-- Explicit Lorentzian ternary cross-product formula for the fourth Frenet leg:
`e s 3 = (-frameSign sc 3) • lorentzCross4 (e s 0) (e s 1) (e s 2)`. -/
theorem e₃_eq_neg_frameSign_smul_lorentzCross4
    (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) {s : ℝ} (hs : s ∈ L) :
    e s 3 = (-frameSign sc 3) • lorentzCross4 (e s 0) (e s 1) (e s 2) := by
  have heq := eq_neg_det_mul_frameSign_lorentzCross4 (h.isPseudoOrthonormalFrame hs)
  rw [h.det_frame hs, neg_one_mul] at heq; exact heq
/-- Universal extraction formula for the third curvature across all three causal cases:
`k₃ s = frameSign sc 3 * minkowskiInner (deriv (fun t ↦ e t 2) s) (e s 3)`. -/
theorem k₃_eq_frameSign_mul_minkowskiInner
    (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) {s : ℝ} (hs : s ∈ L) :
    k₃ s = frameSign sc 3 * minkowskiInner (deriv (fun t ↦ e t 2) s) (e s 3) := by
  rw [h.deriv_e2 hs, minkowskiInner_def, signedInner_add_left, signedInner_smul_left,
    signedInner_smul_left,
    (h.isPseudoOrthonormalFrame hs).signedInner_of_ne (by decide : (1 : Fin 4) ≠ 3),
    (h.isPseudoOrthonormalFrame hs).signedInner_self 3]
  linear_combination -k₃ s * (isCausalSignVec_frameSign sc).mul_self 3
/-- **Uniqueness of the special spacelike Frenet apparatus**: if `L ∈ 𝓝 s`, any two special
spacelike Frenet frames along `c` on `L` have `sc = sc'` and agree in frame and curvatures at
`s`. -/
theorem unique_of_mem_nhds {sc' : SpacelikeFrenetCase} {e' : ℝ → Fin 4 → Fin 4 → ℝ}
    {k₁' k₂' k₃' : ℝ → ℝ}
    (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    (h' : IsSpecialSpacelikeFrenetCurveOn sc' c e' k₁' k₂' k₃' L)
    {s : ℝ} (hL : L ∈ 𝓝 s) :
    sc = sc' ∧ e s = e' s ∧ k₁ s = k₁' s ∧ k₂ s = k₂' s ∧ k₃ s = k₃' s := by
  have hs : s ∈ L := mem_of_mem_nhds hL
  obtain ⟨U, hUL, hU_open, hsU⟩ := mem_nhds_iff.mp hL
  have he0_U : ∀ t ∈ U, e t 0 = e' t 0 := fun t ht ↦ by
    rw [← h.deriv_curve (hUL ht), ← h'.deriv_curve (hUL ht)]
  have hde0_U : ∀ t ∈ U, deriv (fun r ↦ e r 0) t = deriv (fun r ↦ e' r 0) t := fun t ht ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hU_open.mem_nhds ht) he0_U)
  have hk1_U : ∀ t ∈ U, k₁ t = k₁' t := fun t ht ↦ by
    rw [h.k₁_eq_minkowskiNorm (hUL ht), h'.k₁_eq_minkowskiNorm (hUL ht), hde0_U t ht]
  have he1_U : ∀ t ∈ U, e t 1 = e' t 1 := fun t ht ↦ by
    rw [h.e₁_eq (hUL ht), h'.e₁_eq (hUL ht), hk1_U t ht, hde0_U t ht]
  have hfs1 : frameSign sc 1 = frameSign sc' 1 := by
    rw [← (h.isPseudoOrthonormalFrame hs).signedInner_self 1,
      ← (h'.isPseudoOrthonormalFrame hs).signedInner_self 1, he1_U s hsU]
  have hmu0 : muSign sc 0 = muSign sc' 0 := by rw [muSign_zero_eq, muSign_zero_eq, hfs1]
  have hde1_U : ∀ t ∈ U, deriv (fun r ↦ e r 1) t = deriv (fun r ↦ e' r 1) t := fun t ht ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hU_open.mem_nhds ht) he1_U)
  have hk2_U : ∀ t ∈ U, k₂ t = k₂' t := fun t ht ↦ by
    rw [h.k₂_eq_minkowskiNorm (hUL ht), h'.k₂_eq_minkowskiNorm (hUL ht),
      hde1_U t ht, hmu0, hk1_U t ht, he0_U t ht]
  have he2_U : ∀ t ∈ U, e t 2 = e' t 2 := fun t ht ↦ by
    rw [h.e₂_eq (hUL ht), h'.e₂_eq (hUL ht), hk2_U t ht, hde1_U t ht,
      hmu0, hk1_U t ht, he0_U t ht]
  have hfs2 : frameSign sc 2 = frameSign sc' 2 := by
    rw [← (h.isPseudoOrthonormalFrame hs).signedInner_self 2,
      ← (h'.isPseudoOrthonormalFrame hs).signedInner_self 2, he2_U s hsU]
  have hfs3 : frameSign sc 3 = frameSign sc' 3 := by
    rw [frameSign_three_eq_neg_mul, frameSign_three_eq_neg_mul, hfs1, hfs2]
  have hsc : sc = sc' := frameSign_injective (by
    ext i; fin_cases i
    · exact (frameSign_zero sc).trans (frameSign_zero sc').symm
    · exact hfs1
    · exact hfs2
    · exact hfs3)
  subst hsc
  have he3_s : e s 3 = e' s 3 := by
    rw [h.e₃_eq_neg_frameSign_smul_lorentzCross4 hs,
      h'.e₃_eq_neg_frameSign_smul_lorentzCross4 hs,
      he0_U s hsU, he1_U s hsU, he2_U s hsU]
  have hde2_s : deriv (fun r ↦ e r 2) s = deriv (fun r ↦ e' r 2) s :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hU_open.mem_nhds hsU) he2_U)
  have hk3_s : k₃ s = k₃' s := by
    rw [h.k₃_eq_frameSign_mul_minkowskiInner hs, h'.k₃_eq_frameSign_mul_minkowskiInner hs,
      hde2_s, he3_s]
  refine ⟨rfl, ?_, hk1_U s hsU, hk2_U s hsU, hk3_s⟩
  ext i j; fin_cases i
  exacts [congr_fun (he0_U s hsU) j, congr_fun (he1_U s hsU) j, congr_fun (he2_U s hsU) j,
    congr_fun he3_s j]
/-- **Uniqueness of the special spacelike Frenet apparatus on an open domain `L`**: any two
special spacelike Frenet frames along `c` on an open set `L` agree in causal case `sc = sc'`,
frame `e s = e' s`, and curvatures `k₁ s = k₁' s`, `k₂ s = k₂' s`, `k₃ s = k₃' s` on `L`. -/
theorem unique {sc' : SpacelikeFrenetCase} {e' : ℝ → Fin 4 → Fin 4 → ℝ}
    {k₁' k₂' k₃' : ℝ → ℝ}
    (h : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    (h' : IsSpecialSpacelikeFrenetCurveOn sc' c e' k₁' k₂' k₃' L)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    sc = sc' ∧ e s = e' s ∧ k₁ s = k₁' s ∧ k₂ s = k₂' s ∧ k₃ s = k₃' s :=
  h.unique_of_mem_nhds h' (hL_open.mem_nhds hs)

end IsSpecialSpacelikeFrenetCurveOn

/-! #### Step 1–4 Algorithmic Frenet Frame Construction -/

/-- Step 1 tangent vector field `frenetE1 c s = deriv c s` (`e₁(s)`). -/
noncomputable def frenetE1 (c : ℝ → Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ := deriv c s
lemma frenetE1_def (c : ℝ → Fin 4 → ℝ) (s : ℝ) : frenetE1 c s = deriv c s := rfl

/-- Step 2 first curvature `frenetK1 c s = minkowskiNorm (deriv (frenetE1 c) s)` (`k₁(s)`). -/
noncomputable def frenetK1 (c : ℝ → Fin 4 → ℝ) (s : ℝ) : ℝ :=
  minkowskiNorm (deriv (frenetE1 c) s)
lemma frenetK1_def (c : ℝ → Fin 4 → ℝ) (s : ℝ) :
    frenetK1 c s = minkowskiNorm (deriv (frenetE1 c) s) := rfl

/-- Step 2 first normal vector field `frenetE2 c s = (frenetK1 c s)⁻¹ • deriv (frenetE1 c) s`. -/
noncomputable def frenetE2 (c : ℝ → Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  (frenetK1 c s)⁻¹ • deriv (frenetE1 c) s
lemma frenetE2_def (c : ℝ → Fin 4 → ℝ) (s : ℝ) :
    frenetE2 c s = (frenetK1 c s)⁻¹ • deriv (frenetE1 c) s := rfl

/-- Intrinsic causal sign `frenetMu1 c s = -minkowskiInner (frenetE2 c s) (frenetE2 c s)`. -/
noncomputable def frenetMu1 (c : ℝ → Fin 4 → ℝ) (s : ℝ) : ℝ :=
  -minkowskiInner (frenetE2 c s) (frenetE2 c s)
lemma frenetMu1_def (c : ℝ → Fin 4 → ℝ) (s : ℝ) :
    frenetMu1 c s = -minkowskiInner (frenetE2 c s) (frenetE2 c s) := rfl

/-- Step 3 normal remainder `frenetRem2 c s = e₂'(s) - μ₁ k₁(s) e₁(s)`. -/
noncomputable def frenetRem2 (c : ℝ → Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  deriv (frenetE2 c) s - (frenetMu1 c s * frenetK1 c s) • frenetE1 c s
lemma frenetRem2_def (c : ℝ → Fin 4 → ℝ) (s : ℝ) :
    frenetRem2 c s = deriv (frenetE2 c) s - (frenetMu1 c s * frenetK1 c s) • frenetE1 c s := rfl

/-- Step 3 second curvature `frenetK2 c s = minkowskiNorm (frenetRem2 c s)` (`k₂(s)`). -/
noncomputable def frenetK2 (c : ℝ → Fin 4 → ℝ) (s : ℝ) : ℝ := minkowskiNorm (frenetRem2 c s)
lemma frenetK2_def (c : ℝ → Fin 4 → ℝ) (s : ℝ) :
    frenetK2 c s = minkowskiNorm (frenetRem2 c s) := rfl

/-- Step 3 second normal vector field `frenetE3 c s = (frenetK2 c s)⁻¹ • frenetRem2 c s`. -/
noncomputable def frenetE3 (c : ℝ → Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  (frenetK2 c s)⁻¹ • frenetRem2 c s
lemma frenetE3_def (c : ℝ → Fin 4 → ℝ) (s : ℝ) :
    frenetE3 c s = (frenetK2 c s)⁻¹ • frenetRem2 c s := rfl

/-- Intrinsic fourth causal sign `frenetEps4 c s = -⟨e₂, e₂⟩ ⟨e₃, e₃⟩` (`ε₄`). -/
noncomputable def frenetEps4 (c : ℝ → Fin 4 → ℝ) (s : ℝ) : ℝ :=
  -minkowskiInner (frenetE2 c s) (frenetE2 c s) * minkowskiInner (frenetE3 c s) (frenetE3 c s)
lemma frenetEps4_def (c : ℝ → Fin 4 → ℝ) (s : ℝ) :
    frenetEps4 c s = -minkowskiInner (frenetE2 c s) (frenetE2 c s) *
      minkowskiInner (frenetE3 c s) (frenetE3 c s) := rfl

/-- Step 4 positively oriented third normal vector field
`frenetE4 c s = (-frenetEps4 c s) • lorentzCross4 (frenetE1 c s) (frenetE2 c s) (frenetE3 c s)`. -/
noncomputable def frenetE4 (c : ℝ → Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  (-frenetEps4 c s) • lorentzCross4 (frenetE1 c s) (frenetE2 c s) (frenetE3 c s)
lemma frenetE4_def (c : ℝ → Fin 4 → ℝ) (s : ℝ) :
    frenetE4 c s =
      (-frenetEps4 c s) • lorentzCross4 (frenetE1 c s) (frenetE2 c s) (frenetE3 c s) := rfl

/-- Bundled Step 1–4 Frenet moving frame `![e₁(s), e₂(s), e₃(s), e₄(s)]`. -/
noncomputable def frenetFrame (c : ℝ → Fin 4 → ℝ) (s : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![frenetE1 c s, frenetE2 c s, frenetE3 c s, frenetE4 c s]
lemma frenetFrame_def (c : ℝ → Fin 4 → ℝ) (s : ℝ) :
    frenetFrame c s = ![frenetE1 c s, frenetE2 c s, frenetE3 c s, frenetE4 c s] := rfl
@[simp, grind =] lemma frenetFrame_zero (c : ℝ → Fin 4 → ℝ) (s : ℝ) :
    frenetFrame c s 0 = frenetE1 c s := rfl
@[simp, grind =] lemma frenetFrame_one (c : ℝ → Fin 4 → ℝ) (s : ℝ) :
    frenetFrame c s 1 = frenetE2 c s := rfl
@[simp, grind =] lemma frenetFrame_two (c : ℝ → Fin 4 → ℝ) (s : ℝ) :
    frenetFrame c s 2 = frenetE3 c s := rfl
@[simp, grind =] lemma frenetFrame_three (c : ℝ → Fin 4 → ℝ) (s : ℝ) :
    frenetFrame c s 3 = frenetE4 c s := rfl

/-- Intrinsic third curvature `frenetK3 c s = ε₄ ⟨e₃'(s), e₄(s)⟩` (`k₃(s)`). -/
noncomputable def frenetK3 (c : ℝ → Fin 4 → ℝ) (s : ℝ) : ℝ :=
  frenetEps4 c s * minkowskiInner (deriv (frenetE3 c) s) (frenetE4 c s)
lemma frenetK3_def (c : ℝ → Fin 4 → ℝ) (s : ℝ) :
    frenetK3 c s = frenetEps4 c s * minkowskiInner (deriv (frenetE3 c) s) (frenetE4 c s) := rfl

private lemma contDiffOn_smul_vec {f : ℝ → ℝ} {v : ℝ → Fin 4 → ℝ} {L : Set ℝ}
    (hf : ContDiffOn ℝ ∞ f L) (hv : ContDiffOn ℝ ∞ v L) :
    ContDiffOn ℝ ∞ (fun s ↦ f s • v s) L :=
  contDiffOn_pi.mpr fun i ↦ hf.mul (contDiffOn_pi.mp hv i)

private lemma contDiffOn_det3 {a b c : Fin 4 → ℝ → ℝ} {L : Set ℝ}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) L) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) L)
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) L) (i j k : Fin 4) :
    ContDiffOn ℝ ∞ (fun s ↦
      a i s * (b j s * c k s - b k s * c j s) -
      a j s * (b i s * c k s - b k s * c i s) +
      a k s * (b i s * c j s - b j s * c i s)) L :=
  ((((ha i).mul (((hb j).mul (hc k)).sub ((hb k).mul (hc j)))).sub
    ((ha j).mul (((hb i).mul (hc k)).sub ((hb k).mul (hc i))))).add
    ((ha k).mul (((hb i).mul (hc j)).sub ((hb j).mul (hc i)))))

private lemma contDiffOn_lorentzCross4 {x y z : ℝ → Fin 4 → ℝ} {L : Set ℝ}
    (hx : ContDiffOn ℝ ∞ x L) (hy : ContDiffOn ℝ ∞ y L) (hz : ContDiffOn ℝ ∞ z L) :
    ContDiffOn ℝ ∞ (fun s ↦ lorentzCross4 (x s) (y s) (z s)) L := by
  have hxi := fun i ↦ (contDiffOn_pi.mp hx i)
  have hyi := fun i ↦ (contDiffOn_pi.mp hy i)
  have hzi := fun i ↦ (contDiffOn_pi.mp hz i)
  refine contDiffOn_pi.mpr fun k ↦ ?_
  fin_cases k
  · exact (contDiffOn_det3 hxi hyi hzi 1 2 3).neg.congr fun _ _ ↦ by
      simp [lorentzCross4_def, signedCross4_apply_zero]; ring
  · exact (contDiffOn_det3 hxi hyi hzi 0 2 3).neg.congr fun _ _ ↦ by
      simp [lorentzCross4_def, signedCross4_apply_one]; ring
  · exact (contDiffOn_det3 hxi hyi hzi 0 1 3).congr fun _ _ ↦ by
      simp [lorentzCross4_def, signedCross4_apply_two]; ring
  · exact (contDiffOn_det3 hxi hyi hzi 0 1 2).neg.congr fun _ _ ↦ by
      simp [lorentzCross4_def, signedCross4_apply_three]; ring

private lemma deriv_minkowskiInner_self_eq_zero_of_const {v : ℝ → Fin 4 → ℝ} {L : Set ℝ} {c₀ : ℝ}
    (hL_open : IsOpen L) (hv : ContDiffOn ℝ ∞ v L)
    (hconst : ∀ s ∈ L, minkowskiInner (v s) (v s) = c₀) {s : ℝ} (hs : s ∈ L) :
    minkowskiInner (deriv v s) (v s) = 0 := by
  have hdiff : HasDerivAt v (deriv v s) s :=
    ((hv.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have heq := (hasDerivAt_minkowskiInner hdiff hdiff).unique
    ((hasDerivAt_const s c₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hL_open.mem_nhds hs) hconst))
  rw [minkowskiInner_comm (v s) (deriv v s)] at heq; linarith

private lemma deriv_minkowskiInner_add_eq_zero_of_const {v w : ℝ → Fin 4 → ℝ} {L : Set ℝ} {c₀ : ℝ}
    (hL_open : IsOpen L) (hv : ContDiffOn ℝ ∞ v L) (hw : ContDiffOn ℝ ∞ w L)
    (hconst : ∀ s ∈ L, minkowskiInner (v s) (w s) = c₀) {s : ℝ} (hs : s ∈ L) :
    minkowskiInner (deriv v s) (w s) + minkowskiInner (v s) (deriv w s) = 0 := by
  have hdv := ((hv.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hdw := ((hw.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  exact (hasDerivAt_minkowskiInner hdv hdw).unique
    ((hasDerivAt_const s c₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hL_open.mem_nhds hs) hconst))

private lemma unit_normalized_minkowskiInner {w : Fin 4 → ℝ} {δ : ℝ} (hδ : δ * δ = 1)
    (hpos : 0 < δ * minkowskiInner w w) :
    minkowskiInner ((minkowskiNorm w)⁻¹ • w) ((minkowskiNorm w)⁻¹ • w) = δ := by
  have hne : minkowskiInner w w ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have hnorm_ne : minkowskiNorm w ≠ 0 := ((signedNorm_pos_iff minkowski13Sign w).mpr hne).ne'
  have habs : |minkowskiInner w w| = δ * minkowskiInner w w := by
    rcases mul_self_eq_one_iff.mp hδ with rfl | rfl
    · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
    · rw [neg_one_mul] at hpos ⊢; exact abs_of_neg (neg_pos.mp hpos)
  have hsq : minkowskiNorm w ^ 2 = δ * minkowskiInner w w := by
    rw [minkowskiNorm_def, sq_signedNorm, ← minkowskiInner_def, habs]
  have hinner : minkowskiInner w w = δ * minkowskiNorm w ^ 2 := by
    calc minkowskiInner w w = (δ * δ) * minkowskiInner w w := by rw [hδ, one_mul]
      _ = δ * (δ * minkowskiInner w w) := by ring
      _ = δ * minkowskiNorm w ^ 2 := by rw [← hsq]
  rw [minkowskiInner_def, signedInner_smul_left, signedInner_smul_right, ← minkowskiInner_def,
    hinner]
  field_simp [hnorm_ne]

/-- **Step 1–4 Algorithmic Frenet Frame Construction Theorem**: if `c` is a $C^\infty$ unit-speed
spacelike curve on an open set `L ⊆ ℝ` whose first two Frenet normal remainders have causal signs
`frameSign sc 1` and `frameSign sc 2` (`0 < frameSign sc 1 * ⟨e₁', e₁'⟩` and
`0 < frameSign sc 2 * ⟨rem₂, rem₂⟩`) and whose third curvature `frenetK3 c s` never vanishes on
`L`, then `(frenetFrame c, frenetK1 c, frenetK2 c, frenetK3 c)` is the unique special spacelike
Frenet frame of `c` on `L`. -/
theorem isSpecialSpacelikeFrenetCurveOn_frenetFrame {sc : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {L : Set ℝ}
    (hL_open : IsOpen L) (hc_smooth : ContDiffOn ℝ ∞ c L)
    (hc_unit : IsUnitSpeedSpacelikeOn c L)
    (hstep2 : ∀ s ∈ L,
      0 < frameSign sc 1 * minkowskiInner (deriv (frenetE1 c) s) (deriv (frenetE1 c) s))
    (hstep3 : ∀ s ∈ L,
      0 < frameSign sc 2 * minkowskiInner (frenetRem2 c s) (frenetRem2 c s))
    (hstep4 : ∀ s ∈ L, frenetK3 c s ≠ 0) :
    IsSpecialSpacelikeFrenetCurveOn sc c (frenetFrame c) (frenetK1 c) (frenetK2 c)
      (frenetK3 c) L := by
  have hε := isCausalSignVec_minkowski13Sign
  have hδ := isCausalSignVec_frameSign sc
  have he1_cd : ContDiffOn ℝ ∞ (frenetE1 c) L := hc_smooth.deriv_of_isOpen hL_open (by simp)
  have hde1_cd : ContDiffOn ℝ ∞ (deriv (frenetE1 c)) L := he1_cd.deriv_of_isOpen hL_open (by simp)
  have hde1_ne : ∀ s ∈ L, minkowskiInner (deriv (frenetE1 c) s) (deriv (frenetE1 c) s) ≠ 0 :=
    fun s hs h0 ↦ by have hp := hstep2 s hs; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
  have hk1_cd : ContDiffOn ℝ ∞ (frenetK1 c) L :=
    contDiffOn_minkowskiNorm_of_ne_zero hL_open hde1_cd hde1_ne
  have hk1_pos : ∀ s ∈ L, 0 < frenetK1 c s := fun s hs ↦
    (signedNorm_pos_iff minkowski13Sign (deriv (frenetE1 c) s)).mpr (hde1_ne s hs)
  have he2_cd : ContDiffOn ℝ ∞ (frenetE2 c) L :=
    contDiffOn_smul_vec (hk1_cd.inv fun s hs ↦ (hk1_pos s hs).ne') hde1_cd
  have he2_self : ∀ s ∈ L, minkowskiInner (frenetE2 c s) (frenetE2 c s) = frameSign sc 1 :=
    fun s hs ↦ unit_normalized_minkowskiInner (hδ.mul_self 1) (hstep2 s hs)
  have hmu1_eq : ∀ s ∈ L, frenetMu1 c s = muSign sc 0 := fun s hs ↦ by
    rw [frenetMu1_def, he2_self s hs, muSign_zero_eq]
  have he12_orth : ∀ s ∈ L, minkowskiInner (frenetE1 c s) (frenetE2 c s) = 0 := fun s hs ↦ by
    have hd0 := deriv_minkowskiInner_self_eq_zero_of_const hL_open he1_cd hc_unit hs
    rw [frenetE2_def, minkowskiInner_def, signedInner_smul_right, ← minkowskiInner_def,
      minkowskiInner_comm, hd0, mul_zero]
  have hde2_cd : ContDiffOn ℝ ∞ (deriv (frenetE2 c)) L := he2_cd.deriv_of_isOpen hL_open (by simp)
  have hrem2_cd : ContDiffOn ℝ ∞ (frenetRem2 c) L :=
    hde2_cd.sub (contDiffOn_smul_vec (((contDiffOn_minkowskiInner he2_cd he2_cd).neg).mul hk1_cd)
      he1_cd)
  have hrem2_ne : ∀ s ∈ L, minkowskiInner (frenetRem2 c s) (frenetRem2 c s) ≠ 0 :=
    fun s hs h0 ↦ by have hp := hstep3 s hs; rw [h0, mul_zero] at hp; exact lt_irrefl 0 hp
  have hk2_cd : ContDiffOn ℝ ∞ (frenetK2 c) L :=
    contDiffOn_minkowskiNorm_of_ne_zero hL_open hrem2_cd hrem2_ne
  have hk2_pos : ∀ s ∈ L, 0 < frenetK2 c s := fun s hs ↦
    (signedNorm_pos_iff minkowski13Sign (frenetRem2 c s)).mpr (hrem2_ne s hs)
  have he3_cd : ContDiffOn ℝ ∞ (frenetE3 c) L :=
    contDiffOn_smul_vec (hk2_cd.inv fun s hs ↦ (hk2_pos s hs).ne') hrem2_cd
  have he3_self : ∀ s ∈ L, minkowskiInner (frenetE3 c s) (frenetE3 c s) = frameSign sc 2 :=
    fun s hs ↦ unit_normalized_minkowskiInner (hδ.mul_self 2) (hstep3 s hs)
  have he1_de1 : ∀ s ∈ L, deriv (frenetE1 c) s = frenetK1 c s • frenetE2 c s := fun s hs ↦ by
    rw [frenetE2_def, smul_inv_smul₀ (hk1_pos s hs).ne']
  have he1_self : ∀ s ∈ L, minkowskiInner (frenetE1 c s) (frenetE1 c s) = 1 := hc_unit
  have he13_orth : ∀ s ∈ L, minkowskiInner (frenetE1 c s) (frenetE3 c s) = 0 := fun s hs ↦ by
    have hd12 := deriv_minkowskiInner_add_eq_zero_of_const hL_open he1_cd he2_cd he12_orth hs
    rw [he1_de1 s hs, minkowskiInner_def, signedInner_smul_left, ← minkowskiInner_def,
      he2_self s hs] at hd12
    have hrem1 : minkowskiInner (frenetE1 c s) (frenetRem2 c s) = 0 := by
      rw [frenetRem2_def, hmu1_eq s hs, minkowskiInner_def, signedInner_sub_right,
        signedInner_smul_right, ← minkowskiInner_def, ← minkowskiInner_def,
        he1_self s hs, muSign_zero_eq]; linarith
    rw [frenetE3_def, minkowskiInner_def, signedInner_smul_right, ← minkowskiInner_def,
      hrem1, mul_zero]
  have he23_orth : ∀ s ∈ L, minkowskiInner (frenetE2 c s) (frenetE3 c s) = 0 := fun s hs ↦ by
    have hd22 := deriv_minkowskiInner_self_eq_zero_of_const hL_open he2_cd he2_self hs
    have hrem2 : minkowskiInner (frenetE2 c s) (frenetRem2 c s) = 0 := by
      rw [frenetRem2_def, minkowskiInner_def, signedInner_sub_right, signedInner_smul_right,
        ← minkowskiInner_def, ← minkowskiInner_def,
        minkowskiInner_comm (frenetE2 c s) (deriv (frenetE2 c) s), hd22,
        minkowskiInner_comm (frenetE2 c s) (frenetE1 c s), he12_orth s hs]; ring
    rw [frenetE3_def, minkowskiInner_def, signedInner_smul_right, ← minkowskiInner_def,
      hrem2, mul_zero]
  have heps4_eq : ∀ s ∈ L, frenetEps4 c s = frameSign sc 3 := fun s hs ↦ by
    rw [frenetEps4_def, he2_self s hs, he3_self s hs, frameSign_three_eq_neg_mul]
  have heps4_cd : ContDiffOn ℝ ∞ (frenetEps4 c) L :=
    ((contDiffOn_minkowskiInner he2_cd he2_cd).neg).mul (contDiffOn_minkowskiInner he3_cd he3_cd)
  have he4_cd : ContDiffOn ℝ ∞ (frenetE4 c) L :=
    contDiffOn_smul_vec heps4_cd.neg (contDiffOn_lorentzCross4 he1_cd he2_cd he3_cd)
  have hde3_cd : ContDiffOn ℝ ∞ (deriv (frenetE3 c)) L := he3_cd.deriv_of_isOpen hL_open (by simp)
  have hk3_cd : ContDiffOn ℝ ∞ (frenetK3 c) L :=
    heps4_cd.mul (contDiffOn_minkowskiInner hde3_cd he4_cd)
  have hcross_self : ∀ s ∈ L,
      minkowskiInner (lorentzCross4 (frenetE1 c s) (frenetE2 c s) (frenetE3 c s))
        (lorentzCross4 (frenetE1 c s) (frenetE2 c s) (frenetE3 c s)) = frameSign sc 3 := by
    intro s hs
    rw [minkowskiInner_def, lorentzCross4_def, signedInner_signedCross4_self hε,
      prod_minkowski13Sign]
    let A : Fin 3 → Fin 4 → ℝ := ![frenetE1 c s, frenetE2 c s, frenetE3 c s]
    have hgram : gramMatrix (signedBilinForm minkowski13Sign) A A =
        Matrix.diagonal ![1, frameSign sc 1, frameSign sc 2] := by
      ext i j; rw [gramMatrix_apply, ← signedInner_def, ← minkowskiInner_def]
      fin_cases i <;> fin_cases j
      · exact he1_self s hs
      · exact he12_orth s hs
      · exact he13_orth s hs
      · rw [minkowskiInner_comm]; exact he12_orth s hs
      · exact he2_self s hs
      · exact he23_orth s hs
      · rw [minkowskiInner_comm]; exact he13_orth s hs
      · rw [minkowskiInner_comm]; exact he23_orth s hs
      · exact he3_self s hs
    change (-1 : ℝ) * (gramMatrix (signedBilinForm minkowski13Sign) A A).det = frameSign sc 3
    rw [hgram, Matrix.det_diagonal, Fin.prod_univ_three, frameSign_three_eq_neg_mul]; simp
  have he4_self : ∀ s ∈ L, minkowskiInner (frenetE4 c s) (frenetE4 c s) = frameSign sc 3 := by
    intro s hs
    rw [frenetE4_def, heps4_eq s hs, minkowskiInner_def, signedInner_smul_left,
      signedInner_smul_right, ← minkowskiInner_def, hcross_self s hs]
    linear_combination frameSign sc 3 * hδ.mul_self 3
  have he14_orth : ∀ s ∈ L, minkowskiInner (frenetE1 c s) (frenetE4 c s) = 0 := fun s hs ↦ by
    rw [minkowskiInner_comm, frenetE4_def, minkowskiInner_def, signedInner_smul_left,
      lorentzCross4_def, signedInner_signedCross4_left hε, mul_zero]
  have he24_orth : ∀ s ∈ L, minkowskiInner (frenetE2 c s) (frenetE4 c s) = 0 := fun s hs ↦ by
    rw [minkowskiInner_comm, frenetE4_def, minkowskiInner_def, signedInner_smul_left,
      lorentzCross4_def, signedInner_signedCross4_mid hε, mul_zero]
  have he34_orth : ∀ s ∈ L, minkowskiInner (frenetE3 c s) (frenetE4 c s) = 0 := fun s hs ↦ by
    rw [minkowskiInner_comm, frenetE4_def, minkowskiInner_def, signedInner_smul_left,
      lorentzCross4_def, signedInner_signedCross4_right hε, mul_zero]
  have hframe : ∀ s ∈ L, IsPseudoOrthonormalFrame minkowski13Sign (frameSign sc)
      (frenetFrame c s) := by
    intro s hs; refine ⟨hδ, fun a b ↦ ?_⟩; rw [← minkowskiInner_def]
    fin_cases a <;> fin_cases b
    · simpa [frenetFrame_zero, frameSign_zero] using he1_self s hs
    · simpa [frenetFrame_zero, frenetFrame_one] using he12_orth s hs
    · simpa [frenetFrame_zero, frenetFrame_two] using he13_orth s hs
    · simpa [frenetFrame_zero, frenetFrame_three] using he14_orth s hs
    · simpa [frenetFrame_one, frenetFrame_zero] using
        (minkowskiInner_comm (frenetE2 c s) (frenetE1 c s)).trans (he12_orth s hs)
    · simpa [frenetFrame_one] using he2_self s hs
    · simpa [frenetFrame_one, frenetFrame_two] using he23_orth s hs
    · simpa [frenetFrame_one, frenetFrame_three] using he24_orth s hs
    · simpa [frenetFrame_two, frenetFrame_zero] using
        (minkowskiInner_comm (frenetE3 c s) (frenetE1 c s)).trans (he13_orth s hs)
    · simpa [frenetFrame_two, frenetFrame_one] using
        (minkowskiInner_comm (frenetE3 c s) (frenetE2 c s)).trans (he23_orth s hs)
    · simpa [frenetFrame_two] using he3_self s hs
    · simpa [frenetFrame_two, frenetFrame_three] using he34_orth s hs
    · simpa [frenetFrame_three, frenetFrame_zero] using
        (minkowskiInner_comm (frenetE4 c s) (frenetE1 c s)).trans (he14_orth s hs)
    · simpa [frenetFrame_three, frenetFrame_one] using
        (minkowskiInner_comm (frenetE4 c s) (frenetE2 c s)).trans (he24_orth s hs)
    · simpa [frenetFrame_three, frenetFrame_two] using
        (minkowskiInner_comm (frenetE4 c s) (frenetE3 c s)).trans (he34_orth s hs)
    · simpa [frenetFrame_three] using he4_self s hs
  have hdet : ∀ s ∈ L, (Matrix.of (frenetFrame c s)).det = 1 := by
    intro s hs
    have hp : signedInner minkowski13Sign
        (lorentzCross4 (frenetE1 c s) (frenetE2 c s) (frenetE3 c s)) (frenetE4 c s) =
        -(Matrix.of (frenetFrame c s)).det := by
      rw [lorentzCross4_def, signedInner_signedCross4 hε, det_row_cycle4]; rfl
    have hp2 : signedInner minkowski13Sign
        (lorentzCross4 (frenetE1 c s) (frenetE2 c s) (frenetE3 c s)) (frenetE4 c s) = -1 := by
      rw [frenetE4_def, heps4_eq s hs, signedInner_smul_right, ← minkowskiInner_def,
        hcross_self s hs]
      linear_combination -hδ.mul_self 3
    linarith
  have hde2_eq : ∀ s ∈ L, deriv (frenetE2 c) s =
      (muSign sc 0 * frenetK1 c s) • frenetE1 c s + frenetK2 c s • frenetE3 c s := fun s hs ↦ by
    have h1 : frenetK2 c s • frenetE3 c s = frenetRem2 c s := by
      rw [frenetE3_def, smul_inv_smul₀ (hk2_pos s hs).ne']
    rw [h1, frenetRem2_def, hmu1_eq s hs, add_sub_cancel]
  have hde3_eq : ∀ s ∈ L, deriv (frenetE3 c) s =
      (muSign sc 1 * frenetK2 c s) • frenetE2 c s + frenetK3 c s • frenetE4 c s := by
    intro s hs
    rw [eq_sum_dualOneForm_smul hε (hframe s hs) (deriv (frenetE3 c) s), Fin.sum_univ_four]
    have hc0 : dualOneForm minkowski13Sign (frameSign sc) (frenetFrame c s) 0
        (deriv (frenetE3 c) s) = 0 := by
      have hd13 := deriv_minkowskiInner_add_eq_zero_of_const hL_open he1_cd he3_cd he13_orth hs
      rw [he1_de1 s hs, minkowskiInner_def, signedInner_smul_left, ← minkowskiInner_def,
        he23_orth s hs, mul_zero, zero_add, minkowskiInner_comm] at hd13
      rw [dualOneForm_apply, frenetFrame_zero, ← minkowskiInner_def, hd13, mul_zero]
    have hc1 : dualOneForm minkowski13Sign (frameSign sc) (frenetFrame c s) 1
        (deriv (frenetE3 c) s) = muSign sc 1 * frenetK2 c s := by
      have hd23 := deriv_minkowskiInner_add_eq_zero_of_const hL_open he2_cd he3_cd he23_orth hs
      rw [hde2_eq s hs, minkowskiInner_def, signedInner_add_left, signedInner_smul_left,
        signedInner_smul_left, ← minkowskiInner_def, ← minkowskiInner_def,
        he13_orth s hs, he3_self s hs, mul_zero, zero_add,
        minkowskiInner_comm (frenetE2 c s)] at hd23
      rw [dualOneForm_apply, frenetFrame_one, ← minkowskiInner_def, muSign_one_eq]
      calc frameSign sc 1 * minkowskiInner (deriv (frenetE3 c) s) (frenetE2 c s)
          = frameSign sc 1 * (-(frenetK2 c s * frameSign sc 2)) := by
            rw [eq_neg_of_add_eq_zero_right hd23]
        _ = (-frameSign sc 1 * frameSign sc 2) * frenetK2 c s := by ring
    have hc2 : dualOneForm minkowski13Sign (frameSign sc) (frenetFrame c s) 2
        (deriv (frenetE3 c) s) = 0 := by
      have hd33 := deriv_minkowskiInner_self_eq_zero_of_const hL_open he3_cd he3_self hs
      rw [dualOneForm_apply, frenetFrame_two, ← minkowskiInner_def, hd33, mul_zero]
    have hc3 : dualOneForm minkowski13Sign (frameSign sc) (frenetFrame c s) 3
        (deriv (frenetE3 c) s) = frenetK3 c s := by
      rw [dualOneForm_apply, frenetFrame_three, ← minkowskiInner_def, frenetK3_def, heps4_eq s hs]
    rw [hc0, hc1, hc2, hc3, zero_smul, zero_add, zero_smul, add_zero]; rfl
  have hde4_eq : ∀ s ∈ L, deriv (frenetE4 c) s =
      (muSign sc 2 * frenetK3 c s) • frenetE3 c s := by
    intro s hs
    rw [eq_sum_dualOneForm_smul hε (hframe s hs) (deriv (frenetE4 c) s), Fin.sum_univ_four]
    have hc0 : dualOneForm minkowski13Sign (frameSign sc) (frenetFrame c s) 0
        (deriv (frenetE4 c) s) = 0 := by
      have hd14 := deriv_minkowskiInner_add_eq_zero_of_const hL_open he1_cd he4_cd he14_orth hs
      rw [he1_de1 s hs, minkowskiInner_def, signedInner_smul_left, ← minkowskiInner_def,
        he24_orth s hs, mul_zero, zero_add, minkowskiInner_comm] at hd14
      rw [dualOneForm_apply, frenetFrame_zero, ← minkowskiInner_def, hd14, mul_zero]
    have hc1 : dualOneForm minkowski13Sign (frameSign sc) (frenetFrame c s) 1
        (deriv (frenetE4 c) s) = 0 := by
      have hd24 := deriv_minkowskiInner_add_eq_zero_of_const hL_open he2_cd he4_cd he24_orth hs
      rw [hde2_eq s hs, minkowskiInner_def, signedInner_add_left, signedInner_smul_left,
        signedInner_smul_left, ← minkowskiInner_def, ← minkowskiInner_def,
        he14_orth s hs, he34_orth s hs, mul_zero, mul_zero, add_zero, zero_add,
        minkowskiInner_comm] at hd24
      rw [dualOneForm_apply, frenetFrame_one, ← minkowskiInner_def, hd24, mul_zero]
    have hc2 : dualOneForm minkowski13Sign (frameSign sc) (frenetFrame c s) 2
        (deriv (frenetE4 c) s) = muSign sc 2 * frenetK3 c s := by
      have hd34 := deriv_minkowskiInner_add_eq_zero_of_const hL_open he3_cd he4_cd he34_orth hs
      rw [hde3_eq s hs, minkowskiInner_def, signedInner_add_left, signedInner_smul_left,
        signedInner_smul_left, ← minkowskiInner_def, ← minkowskiInner_def,
        he24_orth s hs, he4_self s hs, mul_zero, zero_add,
        minkowskiInner_comm (frenetE3 c s)] at hd34
      rw [dualOneForm_apply, frenetFrame_two, ← minkowskiInner_def, muSign_two_eq]
      calc frameSign sc 2 * minkowskiInner (deriv (frenetE4 c) s) (frenetE3 c s)
          = frameSign sc 2 * (-(frenetK3 c s * frameSign sc 3)) := by
            rw [eq_neg_of_add_eq_zero_right hd34]
        _ = (-frameSign sc 2 * frameSign sc 3) * frenetK3 c s := by ring
    have hc3 : dualOneForm minkowski13Sign (frameSign sc) (frenetFrame c s) 3
        (deriv (frenetE4 c) s) = 0 := by
      have hd44 := deriv_minkowskiInner_self_eq_zero_of_const hL_open he4_cd he4_self hs
      rw [dualOneForm_apply, frenetFrame_three, ← minkowskiInner_def, hd44, mul_zero]
    rw [hc0, hc1, hc2, hc3, zero_smul, zero_add, zero_smul, zero_add, zero_smul, add_zero]; rfl
  have hd (v : ℝ → Fin 4 → ℝ) (hv : ContDiffOn ℝ ∞ v L) {s : ℝ} (hs : s ∈ L) :=
    ((hv.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  refine ⟨hc_smooth, fun i ↦ by fin_cases i; exacts [he1_cd, he2_cd, he3_cd, he4_cd],
    hk1_cd, hk2_cd, hk3_cd, hframe, hdet, fun s hs ↦ ⟨hk1_pos s hs, hk2_pos s hs, hstep4 s hs⟩,
    fun s hs ↦ hd c hc_smooth hs, fun s hs ↦ he1_de1 s hs ▸ hd _ he1_cd hs,
    fun s hs ↦ hde2_eq s hs ▸ hd _ he2_cd hs, fun s hs ↦ hde3_eq s hs ▸ hd _ he3_cd hs,
    fun s hs ↦ hde4_eq s hs ▸ hd _ he4_cd hs⟩

end SpecialSpacelikeFrenetCurves

/-! ### 5. Normal Affine Lines and Planes -/

section NormalAffineSubspaces

/-- The first normal line `ℓ₁(s) = c(s) + ℝ · e₂(s)` (`e s 1`) at parameter `s`. -/
def firstNormalLine (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    AffineSubspace ℝ (Fin 4 → ℝ) :=
  AffineSubspace.mk' (c s) (Submodule.span ℝ {e s 1})
lemma firstNormalLine_def (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    firstNormalLine c e s = AffineSubspace.mk' (c s) (Submodule.span ℝ {e s 1}) := rfl

/-- The second normal line `ℓ₂(s) = c(s) + ℝ · e₃(s)` (`e s 2`) at parameter `s`. -/
def secondNormalLine (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    AffineSubspace ℝ (Fin 4 → ℝ) :=
  AffineSubspace.mk' (c s) (Submodule.span ℝ {e s 2})
lemma secondNormalLine_def (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    secondNormalLine c e s = AffineSubspace.mk' (c s) (Submodule.span ℝ {e s 2}) := rfl

/-- The third normal line `ℓ₃(s) = c(s) + ℝ · e₄(s)` (`e s 3`) at parameter `s`. -/
def thirdNormalLine (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    AffineSubspace ℝ (Fin 4 → ℝ) :=
  AffineSubspace.mk' (c s) (Submodule.span ℝ {e s 3})
lemma thirdNormalLine_def (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    thirdNormalLine c e s = AffineSubspace.mk' (c s) (Submodule.span ℝ {e s 3}) := rfl

/-- The affine plane generated by the second normal line and third normal line at parameter `s`. -/
def secondThirdNormalPlane (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    AffineSubspace ℝ (Fin 4 → ℝ) :=
  secondNormalLine c e s ⊔ thirdNormalLine c e s
lemma secondThirdNormalPlane_def (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    secondThirdNormalPlane c e s = secondNormalLine c e s ⊔ thirdNormalLine c e s := rfl

private lemma mem_mk'_span_singleton_iff (q v p : Fin 4 → ℝ) :
    p ∈ AffineSubspace.mk' q (Submodule.span ℝ {v}) ↔ ∃ t : ℝ, p = q + t • v := by
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  refine exists_congr fun t ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_sub_cancel_left]⟩
  rw [← add_sub_cancel q p, ← h, add_comm]

/-- Parametric membership characterization of `firstNormalLine c e s`. -/
@[simp, grind =] theorem mem_firstNormalLine_iff {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ}
    {s : ℝ} {p : Fin 4 → ℝ} :
    p ∈ firstNormalLine c e s ↔ ∃ t : ℝ, p = c s + t • e s 1 :=
  mem_mk'_span_singleton_iff (c s) (e s 1) p
/-- Parametric membership characterization of `secondNormalLine c e s`. -/
@[simp, grind =] theorem mem_secondNormalLine_iff {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ}
    {s : ℝ} {p : Fin 4 → ℝ} :
    p ∈ secondNormalLine c e s ↔ ∃ t : ℝ, p = c s + t • e s 2 :=
  mem_mk'_span_singleton_iff (c s) (e s 2) p
/-- Parametric membership characterization of `thirdNormalLine c e s`. -/
@[simp, grind =] theorem mem_thirdNormalLine_iff {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ}
    {s : ℝ} {p : Fin 4 → ℝ} :
    p ∈ thirdNormalLine c e s ↔ ∃ t : ℝ, p = c s + t • e s 3 :=
  mem_mk'_span_singleton_iff (c s) (e s 3) p
/-- The curve point `c s` lies on `firstNormalLine c e s`. -/
theorem self_mem_firstNormalLine (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    c s ∈ firstNormalLine c e s := AffineSubspace.self_mem_mk' (c s) _
/-- The curve point `c s` lies on `secondNormalLine c e s`. -/
theorem self_mem_secondNormalLine (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    c s ∈ secondNormalLine c e s := AffineSubspace.self_mem_mk' (c s) _
/-- The curve point `c s` lies on `thirdNormalLine c e s`. -/
theorem self_mem_thirdNormalLine (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    c s ∈ thirdNormalLine c e s := AffineSubspace.self_mem_mk' (c s) _

/-- Identification of `secondThirdNormalPlane c e s` with
`AffineSubspace.mk' (c s) (Submodule.span ℝ {e s 2, e s 3})`. -/
theorem secondThirdNormalPlane_eq_mk' (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    secondThirdNormalPlane c e s =
      AffineSubspace.mk' (c s) (Submodule.span ℝ {e s 2, e s 3}) := by
  have hp : c s ∈ secondThirdNormalPlane c e s :=
    SetLike.mem_of_subset (le_sup_left : secondNormalLine c e s ≤ secondThirdNormalPlane c e s)
      (self_mem_secondNormalLine c e s)
  have hdir : (secondThirdNormalPlane c e s).direction = Submodule.span ℝ {e s 2, e s 3} := by
    rw [secondThirdNormalPlane_def,
      AffineSubspace.direction_sup_eq_sup_direction (self_mem_secondNormalLine c e s)
        (self_mem_thirdNormalLine c e s),
      secondNormalLine_def, thirdNormalLine_def,
      AffineSubspace.direction_mk', AffineSubspace.direction_mk',
      ← Submodule.span_union, Set.singleton_union]
  rw [← hdir, AffineSubspace.mk'_eq hp]

/-- Parametric membership characterization of `secondThirdNormalPlane c e s`. -/
@[simp, grind =] theorem mem_secondThirdNormalPlane_iff {c : ℝ → Fin 4 → ℝ}
    {e : ℝ → Fin 4 → Fin 4 → ℝ} {s : ℝ} {p : Fin 4 → ℝ} :
    p ∈ secondThirdNormalPlane c e s ↔ ∃ u v : ℝ, p = c s + u • e s 2 + v • e s 3 := by
  rw [secondThirdNormalPlane_eq_mk', AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_pair]
  constructor
  · rintro ⟨u, v, huv⟩; exact ⟨u, v, by rw [add_assoc, huv, add_sub_cancel]⟩
  · rintro ⟨u, v, rfl⟩; exact ⟨u, v, by rw [add_assoc, add_sub_cancel_left]⟩

/-- The curve point `c s` lies on `secondThirdNormalPlane c e s`. -/
theorem self_mem_secondThirdNormalPlane (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (s : ℝ) :
    c s ∈ secondThirdNormalPlane c e s := by
  rw [secondThirdNormalPlane_eq_mk']; exact AffineSubspace.self_mem_mk' (c s) _

/-- Inclusion characterization of `firstNormalLine c e s ≤ secondThirdNormalPlane cStar eStar sStar`
when `cStar sStar ∈ firstNormalLine c e s`: holds if and only if
`e s 1 ∈ Submodule.span ℝ {eStar sStar 2, eStar sStar 3}`. -/
theorem firstNormalLine_le_secondThirdNormalPlane_iff_of_mem
    {c cStar : ℝ → Fin 4 → ℝ} {e eStar : ℝ → Fin 4 → Fin 4 → ℝ} {s sStar : ℝ}
    (hmem : cStar sStar ∈ firstNormalLine c e s) :
    firstNormalLine c e s ≤ secondThirdNormalPlane cStar eStar sStar ↔
      e s 1 ∈ Submodule.span ℝ {eStar sStar 2, eStar sStar 3} := by
  have hrecenter : firstNormalLine c e s =
      AffineSubspace.mk' (cStar sStar) (Submodule.span ℝ {e s 1}) := by
    have hdir : (firstNormalLine c e s).direction = Submodule.span ℝ {e s 1} :=
      AffineSubspace.direction_mk' (c s) _
    rw [← hdir, AffineSubspace.mk'_eq hmem]
  rw [hrecenter, secondThirdNormalPlane_eq_mk', AffineSubspace.mk'_le_mk'_iff,
    Submodule.span_singleton_le_iff_mem]

/-- Collinearity characterization of `firstNormalLine c e s = thirdNormalLine cStar eStar sStar`
for unit non-null normal vectors (`|minkowskiInner (e s 1) (e s 1)| = 1` and
`|minkowskiInner (eStar sStar 3) (eStar sStar 3)| = 1`): the two normal lines coincide as affine
subspaces iff `cStar sStar ∈ firstNormalLine c e s` and
`eStar sStar 3 = e s 1 ∨ eStar sStar 3 = -e s 1`. -/
theorem firstNormalLine_eq_thirdNormalLine_iff
    {c cStar : ℝ → Fin 4 → ℝ} {e eStar : ℝ → Fin 4 → Fin 4 → ℝ} {s sStar : ℝ}
    (hu1 : |minkowskiInner (e s 1) (e s 1)| = 1)
    (hu3 : |minkowskiInner (eStar sStar 3) (eStar sStar 3)| = 1) :
    firstNormalLine c e s = thirdNormalLine cStar eStar sStar ↔
      cStar sStar ∈ firstNormalLine c e s ∧
        (eStar sStar 3 = e s 1 ∨ eStar sStar 3 = -e s 1) := by
  constructor
  · intro heq
    have hmem : cStar sStar ∈ firstNormalLine c e s := by
      rw [heq]; exact self_mem_thirdNormalLine cStar eStar sStar
    have hdir : Submodule.span ℝ {e s 1} = Submodule.span ℝ {eStar sStar 3} := by
      have hd := congr_arg AffineSubspace.direction heq
      rwa [firstNormalLine_def, thirdNormalLine_def,
        AffineSubspace.direction_mk', AffineSubspace.direction_mk'] at hd
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (by rw [hdir]; exact Submodule.mem_span_singleton_self _)
    have hnorm : |t| = 1 := by
      have h1 : |minkowskiInner (t • e s 1) (t • e s 1)| = 1 := by rwa [ht]
      rw [minkowskiInner_def, signedInner_smul_left, signedInner_smul_right,
        ← minkowskiInner_def, ← mul_assoc, ← sq, abs_mul, abs_sq, hu1, mul_one] at h1
      rcases sq_eq_one_iff.mp h1 with rfl | rfl <;> norm_num
    refine ⟨hmem, ?_⟩
    rcases (abs_eq (zero_le_one' ℝ)).mp hnorm with rfl | rfl
    · left; simpa using ht.symm
    · right; simpa using ht.symm
  · rintro ⟨hmem, hcol⟩
    have hspan_eq : Submodule.span ℝ {e s 1} = Submodule.span ℝ {eStar sStar 3} := by
      rcases hcol with h | h
      · rw [h]
      · rw [h]; refine le_antisymm ?_ ?_ <;> rw [Submodule.span_singleton_le_iff_mem]
        · exact Submodule.mem_span_singleton.mpr ⟨-1, by simp⟩
        · exact Submodule.mem_span_singleton.mpr ⟨-1, by simp⟩
    have hrecenter : firstNormalLine c e s =
        AffineSubspace.mk' (cStar sStar) (Submodule.span ℝ {e s 1}) := by
      have hdir : (firstNormalLine c e s).direction = Submodule.span ℝ {e s 1} :=
        AffineSubspace.direction_mk' (c s) _
      rw [← hdir, AffineSubspace.mk'_eq hmem]
    rw [hrecenter, hspan_eq, thirdNormalLine_def]
end NormalAffineSubspaces
end Papers.arxiv_1006_4470
