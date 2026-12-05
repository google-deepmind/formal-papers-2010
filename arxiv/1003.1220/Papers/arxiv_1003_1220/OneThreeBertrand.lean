module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soley Ersoy, Murat Tosun, "Timelike
   Bertrand Curves in Semi-Euclidean Space", arXiv:1003.1220 (v1),
   https://arxiv.org/abs/1003.1220 (Int. J. Math. Stat. 14 (2013), no. 2, 78-89). Original paper
   copyright (c) 2010 Soley Ersoy and Murat Tosun, licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (Sections 5-6 of
   CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_1003_1220.BertrandImpossibility
public import Papers.arxiv_1003_1220.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Timelike $(1,3)$-Bertrand Curves in $\mathbb{E}_2^4$ (`arXiv:1003.1220v1`, §4)

This module formalizes Section 4 of Soley Ersoy and Murat Tosun,
*Timelike Bertrand Curves in Semi-Euclidean Space* (`arXiv:1003.1220v1`):

1. **Affine $(1,3)$-normal planes and $(1,3)$-Bertrand mate predicates (Definition 4.1)**:
   `oneThreeNormalPlane`, `IsOneThreeBertrandMateWith`, `IsOneThreeBertrandCurve`,
   `IsNonParallelOneThreeBertrandMateWith`, `IsNonParallelOneThreeBertrandCurve`, and constancy of
   the offset coefficients $\alpha(s), \beta(s)$ in Equation (4.1)
   (`constant_offsets_of_isOneThreeBertrandMateWith`).
2. **Sharp non-parallel and complete two-branch characterizations (Theorem 4.1)**:
   - Under non-parallel tangents (`IsNonParallelOneThreeBertrandCurve`), $C$ is a timelike
     $(1,3)$-Bertrand curve iff there exist real constants $\alpha, \beta, \gamma, \delta$ with
     $1 < |\gamma|$, $1 < |\delta|$, and `i.)`--`iv.)` (`isNonParallelOneThreeBertrandCurve_iff`).
   - Without restricting tangent parallelism (`IsOneThreeBertrandCurve`), $C$ is a timelike
     $(1,3)$-Bertrand curve iff either the parallel-offset branch ($\alpha \ne 0$, $\beta \ne 0$,
     $\alpha k_2 - \beta k_3 = 0$, $1 + \alpha k_1 \ne 0$) or the non-parallel hyperbolic branch
     ($1 < |\gamma|$, $1 < |\delta|$, `i.)`--`iv.)`) holds on $L$ (`isOneThreeBertrandCurve_iff`).
3. **Intended-domain non-vacuity witnesses and sharpness counterexamples**:
   - Explicit helix `timelikeHelix42` (`isNonParallelOneThreeBertrandCurve_timelikeHelix42`,
     `timelikeHelix42_isOneThreeBertrand_and_not_bertrand`) and global non-constant-curvature
     witness (`exists_nonconstant_nonParallelOneThreeBertrandCurve`).
   - Necessity and sufficiency counterexamples (`counterexample_oneThreeBertrand_necessity`,
     `counterexample_oneThreeBertrand_sufficiency_gamma`,
     `counterexample_oneThreeBertrand_sufficiency_delta`).

## Main declarations

- `Papers.arxiv_1003_1220.oneThreeNormalPlane`,
  `Papers.arxiv_1003_1220.IsOneThreeBertrandMateWith`,
  `Papers.arxiv_1003_1220.IsOneThreeBertrandCurve`,
  `Papers.arxiv_1003_1220.IsNonParallelOneThreeBertrandMateWith`,
  `Papers.arxiv_1003_1220.IsNonParallelOneThreeBertrandCurve`,
  `Papers.arxiv_1003_1220.OneThreeCurvatureRelations`
- `Papers.arxiv_1003_1220.isNonParallelOneThreeBertrandCurve_iff`,
  `Papers.arxiv_1003_1220.isOneThreeBertrandCurve_iff`
- `Papers.arxiv_1003_1220.isNonParallelOneThreeBertrandCurve_timelikeHelix42`,
  `Papers.arxiv_1003_1220.timelikeHelix42_isOneThreeBertrand_and_not_bertrand`,
  `Papers.arxiv_1003_1220.exists_nonconstant_nonParallelOneThreeBertrandCurve`
- `Papers.arxiv_1003_1220.counterexample_oneThreeBertrand_necessity`,
  `Papers.arxiv_1003_1220.counterexample_oneThreeBertrand_sufficiency_gamma`,
  `Papers.arxiv_1003_1220.counterexample_oneThreeBertrand_sufficiency_delta`

## Source correspondence

- `main.tex` (`arXiv:1003.1220v1`, Section 4, lines 310--1010):
  - Definition 4.1, Equation (4.1) (lines 316--342):
    `Papers.arxiv_1003_1220.oneThreeNormalPlane`,
    `Papers.arxiv_1003_1220.IsOneThreeBertrandMateWith`,
    `Papers.arxiv_1003_1220.IsOneThreeBertrandCurve`,
    `Papers.arxiv_1003_1220.constant_offsets_of_isOneThreeBertrandMateWith`
  - Theorem 4.1 (lines 347--1010):
    `Papers.arxiv_1003_1220.isNonParallelOneThreeBertrandCurve_iff`,
    `Papers.arxiv_1003_1220.isOneThreeBertrandCurve_iff`,
    `Papers.arxiv_1003_1220.counterexample_oneThreeBertrand_necessity`,
    `Papers.arxiv_1003_1220.counterexample_oneThreeBertrand_sufficiency_gamma`,
    `Papers.arxiv_1003_1220.counterexample_oneThreeBertrand_sufficiency_delta`

## Formalization notes

- In `arXiv:1003.1220v1`, Theorem 4.1 (lines 347--362) states equivalence between
  `IsOneThreeBertrandCurve C` and existence of real constants $\alpha, \beta, \gamma, \delta$
  satisfying `i.)`--`iv.)` without bounds: (1) necessity (lines 495--506) rules out
  $\sinh \tau_0 = 0$ by citing Theorem 3.3, overlooking the parallel-offset branch when
  $\beta \ne 0$ (`counterexample_oneThreeBertrand_necessity`); (2) sufficiency (lines 738--739,
  793--794) sets $\gamma = \coth \tau_0$ and $\delta = \coth \eta_0$, requiring $|\gamma| > 1$ and
  $|\delta| > 1$ (`counterexample_oneThreeBertrand_sufficiency_gamma`,
  `counterexample_oneThreeBertrand_sufficiency_delta`). Both
  `isNonParallelOneThreeBertrandCurve_iff` and `isOneThreeBertrandCurve_iff` are proved below and
  documented in `Papers/arxiv_1003_1220/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Set
open scoped BigOperators Matrix Topology ContDiff

namespace Papers.arxiv_1003_1220

/-! ### 1. Affine $(1,3)$-Normal Planes and $(1,3)$-Bertrand Mate Predicates -/

section Definitions

/-- The affine Frenet $(1,3)$-normal plane of a `SpecialTimelikeFrenetCurve42` $C$ in
$\mathbb{E}_2^4$ at parameter $s$, passing through $\mathbf{c}(s)$ in the direction spanned by
$\mathbf{n}_1(s)$ (`C.frame s 1`) and $\mathbf{n}_3(s)$ (`C.frame s 3`). -/
def oneThreeNormalPlane (C : SpecialTimelikeFrenetCurve42) (s : ℝ) :
    AffineSubspace ℝ (Fin 4 → ℝ) :=
  AffineSubspace.mk' (C.curve s) (Submodule.span ℝ {C.frame s 1, C.frame s 3})

/-- Definitional unfolding of `Papers.arxiv_1003_1220.oneThreeNormalPlane`. -/
theorem oneThreeNormalPlane_def (C : SpecialTimelikeFrenetCurve42) (s : ℝ) :
    oneThreeNormalPlane C s =
      AffineSubspace.mk' (C.curve s) (Submodule.span ℝ {C.frame s 1, C.frame s 3}) := rfl

/-- Direction submodule of `oneThreeNormalPlane C s`. -/
@[simp]
theorem direction_oneThreeNormalPlane (C : SpecialTimelikeFrenetCurve42) (s : ℝ) :
    (oneThreeNormalPlane C s).direction = Submodule.span ℝ {C.frame s 1, C.frame s 3} :=
  AffineSubspace.direction_mk' _ _

/-- Basepoint membership $\mathbf{c}(s) \in \mathrm{oneThreeNormalPlane}(C, s)$. -/
@[simp]
theorem curve_mem_oneThreeNormalPlane (C : SpecialTimelikeFrenetCurve42) (s : ℝ) :
    C.curve s ∈ oneThreeNormalPlane C s :=
  AffineSubspace.self_mem_mk' _ _

/-- Pointwise coordinate characterization of membership in `oneThreeNormalPlane C s`. -/
theorem mem_oneThreeNormalPlane_iff (C : SpecialTimelikeFrenetCurve42) (s : ℝ)
    (p : Fin 4 → ℝ) :
    p ∈ oneThreeNormalPlane C s ↔
      ∃ α β : ℝ, p - C.curve s = α • C.frame s 1 + β • C.frame s 3 := by
  rw [oneThreeNormalPlane_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_pair]
  exact ⟨fun ⟨α, β, h⟩ ↦ ⟨α, β, h.symm⟩, fun ⟨α, β, h⟩ ↦ ⟨α, β, h.symm⟩⟩

/-- Two $C^\infty$-special timelike Frenet curves $C$ and $\bar C$ in $\mathbb{E}_2^4$ form a
*timelike $(1,3)$-Bertrand mate pair* via a regular $C^\infty$ map $\varphi : L \to \bar L$ if
$\bar C$ is distinct from $C$ under $\varphi$ at some point of $L$ and their affine Frenet
$(1,3)$-normal planes coincide at every corresponding pair of points $(s, \varphi(s))$. -/
def IsOneThreeBertrandMateWith (C Cbar : SpecialTimelikeFrenetCurve42) (φ : ℝ → ℝ) : Prop :=
  MapsTo φ C.domain Cbar.domain ∧ ContDiffOn ℝ ∞ φ C.domain ∧
    (∀ s ∈ C.domain, deriv φ s ≠ 0) ∧ (∃ s ∈ C.domain, Cbar.curve (φ s) ≠ C.curve s) ∧
    (∀ s ∈ C.domain, oneThreeNormalPlane C s = oneThreeNormalPlane Cbar (φ s))

@[simp, grind =]
theorem isOneThreeBertrandMateWith_iff {C Cbar : SpecialTimelikeFrenetCurve42} {φ : ℝ → ℝ} :
    IsOneThreeBertrandMateWith C Cbar φ ↔
      MapsTo φ C.domain Cbar.domain ∧ ContDiffOn ℝ ∞ φ C.domain ∧
        (∀ s ∈ C.domain, deriv φ s ≠ 0) ∧ (∃ s ∈ C.domain, Cbar.curve (φ s) ≠ C.curve s) ∧
        (∀ s ∈ C.domain, oneThreeNormalPlane C s = oneThreeNormalPlane Cbar (φ s)) := Iff.rfl

/-- A $C^\infty$-special timelike Frenet curve $C$ in $\mathbb{E}_2^4$ is a *timelike
$(1,3)$-Bertrand curve* if there exist a `SpecialTimelikeFrenetCurve42` $\bar C$ and a regular
$C^\infty$ map $\varphi$ such that `IsOneThreeBertrandMateWith C Cbar φ`. -/
def IsOneThreeBertrandCurve (C : SpecialTimelikeFrenetCurve42) : Prop :=
  ∃ (Cbar : SpecialTimelikeFrenetCurve42) (φ : ℝ → ℝ), IsOneThreeBertrandMateWith C Cbar φ

@[simp, grind =]
theorem isOneThreeBertrandCurve_iff_exists {C : SpecialTimelikeFrenetCurve42} :
    IsOneThreeBertrandCurve C ↔
      ∃ (Cbar : SpecialTimelikeFrenetCurve42) (φ : ℝ → ℝ),
        IsOneThreeBertrandMateWith C Cbar φ := Iff.rfl

/-- A timelike $(1,3)$-Bertrand mate pair `(C, Cbar, φ)` is *non-parallel* if the unit tangent
$\bar{\mathbf{t}}(\varphi(s))$ is not collinear with $\mathbf{t}(s)$ at any point of $L$
(corresponding to nonzero hyperbolic tangent angle $\sinh \tau_0 \ne 0$). -/
def IsNonParallelOneThreeBertrandMateWith (C Cbar : SpecialTimelikeFrenetCurve42)
    (φ : ℝ → ℝ) : Prop :=
  IsOneThreeBertrandMateWith C Cbar φ ∧
    ∀ s ∈ C.domain, Cbar.frame (φ s) 0 ∉ Submodule.span ℝ {C.frame s 0}

@[simp, grind =]
theorem isNonParallelOneThreeBertrandMateWith_iff {C Cbar : SpecialTimelikeFrenetCurve42}
    {φ : ℝ → ℝ} :
    IsNonParallelOneThreeBertrandMateWith C Cbar φ ↔
      IsOneThreeBertrandMateWith C Cbar φ ∧
        ∀ s ∈ C.domain, Cbar.frame (φ s) 0 ∉ Submodule.span ℝ {C.frame s 0} := Iff.rfl

/-- A `SpecialTimelikeFrenetCurve42` $C$ in $\mathbb{E}_2^4$ is a *non-parallel timelike
$(1,3)$-Bertrand curve* if it admits a $(1,3)$-Bertrand mate whose tangent field is nowhere
collinear with $\mathbf{t}$. -/
def IsNonParallelOneThreeBertrandCurve (C : SpecialTimelikeFrenetCurve42) : Prop :=
  ∃ (Cbar : SpecialTimelikeFrenetCurve42) (φ : ℝ → ℝ),
    IsNonParallelOneThreeBertrandMateWith C Cbar φ

@[simp, grind =]
theorem isNonParallelOneThreeBertrandCurve_iff_exists {C : SpecialTimelikeFrenetCurve42} :
    IsNonParallelOneThreeBertrandCurve C ↔
      ∃ (Cbar : SpecialTimelikeFrenetCurve42) (φ : ℝ → ℝ),
        IsNonParallelOneThreeBertrandMateWith C Cbar φ := Iff.rfl

/-- Every non-parallel timelike $(1,3)$-Bertrand curve is a timelike $(1,3)$-Bertrand curve. -/
theorem IsNonParallelOneThreeBertrandCurve.isOneThreeBertrandCurve
    {C : SpecialTimelikeFrenetCurve42} (h : IsNonParallelOneThreeBertrandCurve C) :
    IsOneThreeBertrandCurve C := by
  rcases h with ⟨Cbar, φ, hMate, _⟩; exact ⟨Cbar, φ, hMate⟩

/-- The four scalar curvature relations `i.)`--`iv.)` of Section 4 along the domain of a
`SpecialTimelikeFrenetCurve42` $C$ in $\mathbb{E}_2^4$ for real constants
$\alpha, \beta, \gamma, \delta$:
- `i.)` $\alpha k_2(s) - \beta k_3(s) \ne 0$,
- `ii.)` $\gamma (\alpha k_2(s) - \beta k_3(s)) - \alpha k_1(s) = 1$,
- `iii.)` $\delta k_3(s) = -\gamma k_1(s) + k_2(s)$,
- `iv.)` $(\gamma^2 + 1) k_1(s) k_2(s) - \gamma (k_1(s)^2 + k_2(s)^2 - k_3(s)^2) \ne 0$. -/
def OneThreeCurvatureRelations (C : SpecialTimelikeFrenetCurve42) (α β γ δ : ℝ) : Prop :=
  (∀ s ∈ C.domain, α * C.curv 1 s - β * C.curv 2 s ≠ 0) ∧
    (∀ s ∈ C.domain, γ * (α * C.curv 1 s - β * C.curv 2 s) - α * C.curv 0 s = 1) ∧
    (∀ s ∈ C.domain, δ * C.curv 2 s = -γ * C.curv 0 s + C.curv 1 s) ∧
    (∀ s ∈ C.domain,
      (γ ^ 2 + 1) * C.curv 0 s * C.curv 1 s -
        γ * (C.curv 0 s ^ 2 + C.curv 1 s ^ 2 - C.curv 2 s ^ 2) ≠ 0)

@[simp, grind =]
theorem oneThreeCurvatureRelations_iff {C : SpecialTimelikeFrenetCurve42} {α β γ δ : ℝ} :
    OneThreeCurvatureRelations C α β γ δ ↔
      (∀ s ∈ C.domain, α * C.curv 1 s - β * C.curv 2 s ≠ 0) ∧
        (∀ s ∈ C.domain, γ * (α * C.curv 1 s - β * C.curv 2 s) - α * C.curv 0 s = 1) ∧
        (∀ s ∈ C.domain, δ * C.curv 2 s = -γ * C.curv 0 s + C.curv 1 s) ∧
        (∀ s ∈ C.domain,
          (γ ^ 2 + 1) * C.curv 0 s * C.curv 1 s -
            γ * (C.curv 0 s ^ 2 + C.curv 1 s ^ 2 - C.curv 2 s ^ 2) ≠ 0) := Iff.rfl

end Definitions

/-! ### 2. Structural Consequences of Shared $(1,3)$-Normal Planes (Necessity) -/

section Necessity

private theorem frame42_ne_zero (C : SpecialTimelikeFrenetCurve42) {s : ℝ} (hs : s ∈ C.domain)
    (i : Fin 4) : C.frame s i ≠ 0 := by
  intro h0
  have hself : semiEuclideanInner 4 2 (C.frame s i) (C.frame s i) = C.frameSign i := by
    simpa using C.semiEuclideanInner_frame hs i i
  rw [h0, semiEuclideanInner_zero_left] at hself
  exact C.isCausalSignVec_frameSign.ne_zero i hself.symm

private theorem inner_zero_of_mem_span_one_three {C : SpecialTimelikeFrenetCurve42} {s : ℝ}
    {w v : Fin 4 → ℝ} (hw1 : semiEuclideanInner 4 2 w (C.frame s 1) = 0)
    (hw3 : semiEuclideanInner 4 2 w (C.frame s 3) = 0)
    (hv : v ∈ Submodule.span ℝ {C.frame s 1, C.frame s 3}) :
    semiEuclideanInner 4 2 w v = 0 := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
  rw [semiEuclideanInner_add_right, semiEuclideanInner_smul_right, semiEuclideanInner_smul_right,
    hw1, hw3]; ring

/-- If `IsOneThreeBertrandMateWith C Cbar φ`, then the $(1,3)$-normal offset coefficients
$\alpha(s), \beta(s)$ in $\bar{\mathbf{c}}(\varphi(s)) = \mathbf{c}(s) + \alpha \mathbf{n}_1(s) +
\beta \mathbf{n}_3(s)$ are constants on $L$ with $(\alpha, \beta) \ne (0, 0)$. -/
theorem constant_offsets_of_isOneThreeBertrandMateWith
    {C Cbar : SpecialTimelikeFrenetCurve42} {φ : ℝ → ℝ}
    (hMate : IsOneThreeBertrandMateWith C Cbar φ) :
    ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
      (∀ s ∈ C.domain, Cbar.curve (φ s) = C.curve s + α • C.frame s 1 + β • C.frame s 3) ∧
      (∀ s ∈ C.domain,
        Submodule.span ℝ {C.frame s 1, C.frame s 3} =
          Submodule.span ℝ {Cbar.frame (φ s) 1, Cbar.frame (φ s) 3}) := by
  rcases hMate with ⟨hMaps, hφ_cd, _, ⟨s_dist, hs_dist, h_dist⟩, hPlane⟩
  have hspan : ∀ s ∈ C.domain,
      Submodule.span ℝ {C.frame s 1, C.frame s 3} =
        Submodule.span ℝ {Cbar.frame (φ s) 1, Cbar.frame (φ s) 3} := fun s hs ↦ by
    simpa using congr_arg AffineSubspace.direction (hPlane s hs)
  let α_fn : ℝ → ℝ := fun s ↦ -semiEuclideanInner 4 2 (Cbar.curve (φ s) - C.curve s) (C.frame s 1)
  let β_fn : ℝ → ℝ := fun s ↦ semiEuclideanInner 4 2 (Cbar.curve (φ s) - C.curve s) (C.frame s 3)
  have hdiff_eq : ∀ s ∈ C.domain,
      Cbar.curve (φ s) - C.curve s = α_fn s • C.frame s 1 + β_fn s • C.frame s 3 := by
    intro s hs
    have hmem : Cbar.curve (φ s) ∈ oneThreeNormalPlane C s := by
      rw [hPlane s hs]; exact curve_mem_oneThreeNormalPlane Cbar (φ s)
    obtain ⟨a, b, hab⟩ := (mem_oneThreeNormalPlane_iff C s (Cbar.curve (φ s))).mp hmem
    have ha : α_fn s = a := by
      dsimp only [α_fn]; rw [hab]
      simp only [semiEuclideanInner_add_left, semiEuclideanInner_smul_left,
        C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
        semiEuclideanSign_4_2_one]; ring
    have hb : β_fn s = b := by
      dsimp only [β_fn]; rw [hab]
      simp only [semiEuclideanInner_add_left, semiEuclideanInner_smul_left,
        C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
        semiEuclideanSign_4_2_three]; ring
    rwa [ha, hb]
  have htbar_orth : ∀ s ∈ C.domain,
      semiEuclideanInner 4 2 (Cbar.frame (φ s) 0) (C.frame s 1) = 0 ∧
        semiEuclideanInner 4 2 (Cbar.frame (φ s) 0) (C.frame s 3) = 0 := by
    intro s hs
    have hb1 : semiEuclideanInner 4 2 (Cbar.frame (φ s) 0) (Cbar.frame (φ s) 1) = 0 := by
      simpa using Cbar.semiEuclideanInner_frame (hMaps hs) 0 1
    have hb3 : semiEuclideanInner 4 2 (Cbar.frame (φ s) 0) (Cbar.frame (φ s) 3) = 0 := by
      simpa using Cbar.semiEuclideanInner_frame (hMaps hs) 0 3
    have hm1 : C.frame s 1 ∈ Submodule.span ℝ {Cbar.frame (φ s) 1, Cbar.frame (φ s) 3} := by
      rw [← hspan s hs]; exact Submodule.subset_span (by simp)
    have hm3 : C.frame s 3 ∈ Submodule.span ℝ {Cbar.frame (φ s) 1, Cbar.frame (φ s) 3} := by
      rw [← hspan s hs]; exact Submodule.subset_span (by simp)
    exact ⟨inner_zero_of_mem_span_one_three hb1 hb3 hm1,
      inner_zero_of_mem_span_one_three hb1 hb3 hm3⟩
  have hαβ_deriv : ∀ s ∈ C.domain, HasDerivAt α_fn 0 s ∧ HasDerivAt β_fn 0 s := by
    intro s hs
    have hφ_d : HasDerivAt φ (deriv φ s) s :=
      ((hφ_cd.contDiffAt (C.isOpen_domain.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hsub_d : HasDerivAt (fun τ ↦ Cbar.curve (φ τ) - C.curve τ)
        (deriv φ s • Cbar.frame (φ s) 0 - C.frame s 0) s :=
      ((Cbar.hasDerivAt_curve (φ s) (hMaps hs)).scomp s hφ_d).sub (C.hasDerivAt_curve s hs)
    have hd1 := C.hasDerivAt_frame s hs 1; have hd3 := C.hasDerivAt_frame s hs 3
    rw [C.frameSign_eq, frenetDerivVec_e42_one] at hd1
    rw [C.frameSign_eq, frenetDerivVec_e42_three] at hd3
    refine ⟨(hasDerivAt_semiEuclideanInner 4 2 hsub_d hd1).neg.congr_deriv ?_,
      (hasDerivAt_semiEuclideanInner 4 2 hsub_d hd3).congr_deriv ?_⟩
    · rw [hdiff_eq s hs]
      simp only [semiEuclideanInner_sub_left, semiEuclideanInner_add_left,
        semiEuclideanInner_add_right, semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
        (htbar_orth s hs).1, C.semiEuclideanInner_frame hs, Fin.reduceEq, ↓reduceIte]; ring
    · rw [hdiff_eq s hs]
      simp only [semiEuclideanInner_sub_left, semiEuclideanInner_add_left,
        semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
        (htbar_orth s hs).2, C.semiEuclideanInner_frame hs, Fin.reduceEq, ↓reduceIte]; ring
  have hα_const : ∀ s ∈ C.domain, α_fn s = α_fn s_dist := fun s hs ↦
    eq_of_hasDerivAt_zero_on C.isOpen_domain C.isPreconnected_domain
      (fun r hr ↦ (hαβ_deriv r hr).1) hs hs_dist
  have hβ_const : ∀ s ∈ C.domain, β_fn s = β_fn s_dist := fun s hs ↦
    eq_of_hasDerivAt_zero_on C.isOpen_domain C.isPreconnected_domain
      (fun r hr ↦ (hαβ_deriv r hr).2) hs hs_dist
  have hne : α_fn s_dist ≠ 0 ∨ β_fn s_dist ≠ 0 := by
    by_contra hboth; push Not at hboth; apply h_dist
    have hd := hdiff_eq s_dist hs_dist
    rw [hboth.1, hboth.2, zero_smul, zero_smul, add_zero, sub_eq_zero] at hd; exact hd
  refine ⟨α_fn s_dist, β_fn s_dist, hne, fun s hs ↦ ?_, hspan⟩
  have hd := hdiff_eq s hs
  rw [hα_const s hs, hβ_const s hs, sub_eq_iff_eq_add] at hd; rw [hd]; abel

private theorem tangent_and_normal_boost_consts
    {C Cbar : SpecialTimelikeFrenetCurve42} {φ : ℝ → ℝ}
    (hMate : IsOneThreeBertrandMateWith C Cbar φ) :
    ∃ α β u₀ v₀ p₀ q₀ : ℝ,
      (α ≠ 0 ∨ β ≠ 0) ∧ u₀ ^ 2 - v₀ ^ 2 = 1 ∧ p₀ ^ 2 - q₀ ^ 2 = 1 ∧
        (∀ s ∈ C.domain, Cbar.frame (φ s) 0 = u₀ • C.frame s 0 + v₀ • C.frame s 2) ∧
        (∀ s ∈ C.domain, deriv φ s * u₀ = 1 + α * C.curv 0 s) ∧
        (∀ s ∈ C.domain, deriv φ s * v₀ = α * C.curv 1 s - β * C.curv 2 s) ∧
        (∀ s ∈ C.domain, Cbar.frame (φ s) 1 = p₀ • C.frame s 1 + q₀ • C.frame s 3) := by
  obtain ⟨α, β, hαβ_ne, hcurve_eq, hspan⟩ := constant_offsets_of_isOneThreeBertrandMateWith hMate
  rcases hMate with ⟨hMaps, hφ_cd, hφ_ne, _, _⟩
  let u_fn : ℝ → ℝ := fun s ↦ -semiEuclideanInner 4 2 (Cbar.frame (φ s) 0) (C.frame s 0)
  let v_fn : ℝ → ℝ := fun s ↦ semiEuclideanInner 4 2 (Cbar.frame (φ s) 0) (C.frame s 2)
  have htbar_decomp : ∀ s ∈ C.domain,
      Cbar.frame (φ s) 0 = u_fn s • C.frame s 0 + v_fn s • C.frame s 2 ∧
        deriv φ s * u_fn s = 1 + α * C.curv 0 s ∧
        deriv φ s * v_fn s = α * C.curv 1 s - β * C.curv 2 s := by
    intro s hs
    have hφ_d : HasDerivAt φ (deriv φ s) s :=
      ((hφ_cd.contDiffAt (C.isOpen_domain.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have h_lhs : HasDerivAt (fun τ ↦ Cbar.curve (φ τ)) (deriv φ s • Cbar.frame (φ s) 0) s :=
      (Cbar.hasDerivAt_curve (φ s) (hMaps hs)).scomp s hφ_d
    have hd1 := C.hasDerivAt_frame s hs 1; have hd3 := C.hasDerivAt_frame s hs 3
    rw [C.frameSign_eq, frenetDerivVec_e42_one] at hd1
    rw [C.frameSign_eq, frenetDerivVec_e42_three] at hd3
    have h_rhs : HasDerivAt (fun τ ↦ C.curve τ + α • C.frame τ 1 + β • C.frame τ 3)
        ((1 + α * C.curv 0 s) • C.frame s 0 +
          (α * C.curv 1 s - β * C.curv 2 s) • C.frame s 2) s := by
      refine (((C.hasDerivAt_curve s hs).add (hd1.const_smul α)).add
        (hd3.const_smul β)).congr_deriv (by ext m; simp; ring)
    have hev : (fun τ ↦ Cbar.curve (φ τ)) =ᶠ[𝓝 s]
        (fun τ ↦ C.curve τ + α • C.frame τ 1 + β • C.frame τ 3) := by
      filter_upwards [C.isOpen_domain.mem_nhds hs] with τ hτ using hcurve_eq τ hτ
    have hvel_eq := h_lhs.unique (h_rhs.congr_of_eventuallyEq hev)
    have hp0 : deriv φ s * u_fn s = 1 + α * C.curv 0 s := by
      have hp := congr_arg (fun w ↦ semiEuclideanInner 4 2 w (C.frame s 0)) hvel_eq
      simp only [semiEuclideanInner_smul_left, semiEuclideanInner_add_left,
        C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
        semiEuclideanSign_4_2_zero] at hp; dsimp only [u_fn]; linarith
    have hp2 : deriv φ s * v_fn s = α * C.curv 1 s - β * C.curv 2 s := by
      have hp := congr_arg (fun w ↦ semiEuclideanInner 4 2 w (C.frame s 2)) hvel_eq
      simp only [semiEuclideanInner_smul_left, semiEuclideanInner_add_left,
        C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
        semiEuclideanSign_4_2_two] at hp; dsimp only [v_fn]; linarith
    have htbar : Cbar.frame (φ s) 0 = u_fn s • C.frame s 0 + v_fn s • C.frame s 2 := by
      calc
        Cbar.frame (φ s) 0 = (deriv φ s)⁻¹ • (deriv φ s • Cbar.frame (φ s) 0) := by
          rw [smul_smul, inv_mul_cancel₀ (hφ_ne s hs), one_smul]
        _ = (deriv φ s)⁻¹ • ((1 + α * C.curv 0 s) • C.frame s 0 +
              (α * C.curv 1 s - β * C.curv 2 s) • C.frame s 2) := by rw [hvel_eq]
        _ = u_fn s • C.frame s 0 + v_fn s • C.frame s 2 := by
          rw [smul_add, smul_smul, smul_smul, ← hp0, ← hp2,
            inv_mul_cancel_left₀ (hφ_ne s hs), inv_mul_cancel_left₀ (hφ_ne s hs)]
    exact ⟨htbar, hp0, hp2⟩
  let p_fn : ℝ → ℝ := fun s ↦ -semiEuclideanInner 4 2 (Cbar.frame (φ s) 1) (C.frame s 1)
  let q_fn : ℝ → ℝ := fun s ↦ semiEuclideanInner 4 2 (Cbar.frame (φ s) 1) (C.frame s 3)
  have hn1bar_decomp : ∀ s ∈ C.domain,
      Cbar.frame (φ s) 1 = p_fn s • C.frame s 1 + q_fn s • C.frame s 3 := by
    intro s hs
    have hmem : Cbar.frame (φ s) 1 ∈ Submodule.span ℝ {C.frame s 1, C.frame s 3} := by
      rw [hspan s hs]; exact Submodule.subset_span (by simp)
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.mp hmem
    have hp : p_fn s = p := by
      dsimp only [p_fn]; rw [← hpq]
      simp only [semiEuclideanInner_add_left, semiEuclideanInner_smul_left,
        C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
        semiEuclideanSign_4_2_one]; ring
    have hq : q_fn s = q := by
      dsimp only [q_fn]; rw [← hpq]
      simp only [semiEuclideanInner_add_left, semiEuclideanInner_smul_left,
        C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
        semiEuclideanSign_4_2_three]; ring
    rw [hp, hq]; exact hpq.symm
  have huvpq_deriv : ∀ s ∈ C.domain,
      HasDerivAt u_fn 0 s ∧ HasDerivAt v_fn 0 s ∧
        HasDerivAt p_fn 0 s ∧ HasDerivAt q_fn 0 s := by
    intro s hs
    have hφ_d : HasDerivAt φ (deriv φ s) s :=
      ((hφ_cd.contDiffAt (C.isOpen_domain.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have htbar_d : HasDerivAt (fun τ ↦ Cbar.frame (φ τ) 0)
        ((-deriv φ s * Cbar.curv 0 (φ s)) • Cbar.frame (φ s) 1) s := by
      have hd0 := Cbar.hasDerivAt_frame (φ s) (hMaps hs) 0
      rw [Cbar.frameSign_eq, frenetDerivVec_e42_zero] at hd0
      exact (hd0.scomp s hφ_d).congr_deriv (by rw [smul_smul]; congr 1; ring)
    have hn1bar_d : HasDerivAt (fun τ ↦ Cbar.frame (φ τ) 1)
        (deriv φ s • (Cbar.curv 0 (φ s) • Cbar.frame (φ s) 0 +
          Cbar.curv 1 (φ s) • Cbar.frame (φ s) 2)) s := by
      have hd1 := Cbar.hasDerivAt_frame (φ s) (hMaps hs) 1
      rw [Cbar.frameSign_eq, frenetDerivVec_e42_one] at hd1; exact hd1.scomp s hφ_d
    have hd0 := C.hasDerivAt_frame s hs 0; have hd1 := C.hasDerivAt_frame s hs 1
    have hd2 := C.hasDerivAt_frame s hs 2; have hd3 := C.hasDerivAt_frame s hs 3
    rw [C.frameSign_eq, frenetDerivVec_e42_zero] at hd0
    rw [C.frameSign_eq, frenetDerivVec_e42_one] at hd1
    rw [C.frameSign_eq, frenetDerivVec_e42_two] at hd2
    rw [C.frameSign_eq, frenetDerivVec_e42_three] at hd3
    have hm1 : C.frame s 1 ∈ Submodule.span ℝ {Cbar.frame (φ s) 1, Cbar.frame (φ s) 3} := by
      rw [← hspan s hs]; exact Submodule.subset_span (by simp)
    have hm3 : C.frame s 3 ∈ Submodule.span ℝ {Cbar.frame (φ s) 1, Cbar.frame (φ s) 3} := by
      rw [← hspan s hs]; exact Submodule.subset_span (by simp)
    have horth0_1 : semiEuclideanInner 4 2 (Cbar.frame (φ s) 0) (C.frame s 1) = 0 :=
      inner_zero_of_mem_span_one_three
        (by simpa using Cbar.semiEuclideanInner_frame (hMaps hs) 0 1)
        (by simpa using Cbar.semiEuclideanInner_frame (hMaps hs) 0 3) hm1
    have horth0_3 : semiEuclideanInner 4 2 (Cbar.frame (φ s) 0) (C.frame s 3) = 0 :=
      inner_zero_of_mem_span_one_three
        (by simpa using Cbar.semiEuclideanInner_frame (hMaps hs) 0 1)
        (by simpa using Cbar.semiEuclideanInner_frame (hMaps hs) 0 3) hm3
    have horth2_1 : semiEuclideanInner 4 2 (Cbar.frame (φ s) 2) (C.frame s 1) = 0 :=
      inner_zero_of_mem_span_one_three
        (by simpa using Cbar.semiEuclideanInner_frame (hMaps hs) 2 1)
        (by simpa using Cbar.semiEuclideanInner_frame (hMaps hs) 2 3) hm1
    have horth2_3 : semiEuclideanInner 4 2 (Cbar.frame (φ s) 2) (C.frame s 3) = 0 :=
      inner_zero_of_mem_span_one_three
        (by simpa using Cbar.semiEuclideanInner_frame (hMaps hs) 2 1)
        (by simpa using Cbar.semiEuclideanInner_frame (hMaps hs) 2 3) hm3
    refine ⟨(hasDerivAt_semiEuclideanInner 4 2 htbar_d hd0).neg.congr_deriv ?_,
      (hasDerivAt_semiEuclideanInner 4 2 htbar_d hd2).congr_deriv ?_,
      (hasDerivAt_semiEuclideanInner 4 2 hn1bar_d hd1).neg.congr_deriv ?_,
      (hasDerivAt_semiEuclideanInner 4 2 hn1bar_d hd3).congr_deriv ?_⟩
    · rw [(htbar_decomp s hs).1, hn1bar_decomp s hs]
      simp only [semiEuclideanInner_add_left, semiEuclideanInner_smul_left,
        semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs, Fin.reduceEq, ↓reduceIte]
      ring
    · rw [(htbar_decomp s hs).1, hn1bar_decomp s hs]
      simp only [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
        semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
        C.semiEuclideanInner_frame hs, Fin.reduceEq, ↓reduceIte]; ring
    · rw [hn1bar_decomp s hs]
      simp only [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
        semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
        horth0_1, horth2_1, C.semiEuclideanInner_frame hs, Fin.reduceEq, ↓reduceIte]; ring
    · rw [hn1bar_decomp s hs]
      simp only [semiEuclideanInner_add_left, semiEuclideanInner_smul_left,
        semiEuclideanInner_smul_right, horth0_3, horth2_3,
        C.semiEuclideanInner_frame hs, Fin.reduceEq, ↓reduceIte]; ring
  obtain ⟨s₀, hs₀⟩ := C.nonempty_domain
  have hu_c : ∀ s ∈ C.domain, u_fn s = u_fn s₀ := fun s hs ↦
    eq_of_hasDerivAt_zero_on C.isOpen_domain C.isPreconnected_domain
      (fun r hr ↦ (huvpq_deriv r hr).1) hs hs₀
  have hv_c : ∀ s ∈ C.domain, v_fn s = v_fn s₀ := fun s hs ↦
    eq_of_hasDerivAt_zero_on C.isOpen_domain C.isPreconnected_domain
      (fun r hr ↦ (huvpq_deriv r hr).2.1) hs hs₀
  have hp_c : ∀ s ∈ C.domain, p_fn s = p_fn s₀ := fun s hs ↦
    eq_of_hasDerivAt_zero_on C.isOpen_domain C.isPreconnected_domain
      (fun r hr ↦ (huvpq_deriv r hr).2.2.1) hs hs₀
  have hq_c : ∀ s ∈ C.domain, q_fn s = q_fn s₀ := fun s hs ↦
    eq_of_hasDerivAt_zero_on C.isOpen_domain C.isPreconnected_domain
      (fun r hr ↦ (huvpq_deriv r hr).2.2.2) hs hs₀
  have hu_sq : u_fn s₀ ^ 2 - v_fn s₀ ^ 2 = 1 := by
    have hnorm : semiEuclideanInner 4 2 (Cbar.frame (φ s₀) 0) (Cbar.frame (φ s₀) 0) = -1 := by
      simpa [Cbar.frameSign_eq, semiEuclideanSign_4_2_zero] using
        Cbar.semiEuclideanInner_frame (hMaps hs₀) 0 0
    rw [(htbar_decomp s₀ hs₀).1] at hnorm
    simp only [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs₀,
      C.frameSign_eq, Fin.reduceEq, ↓reduceIte, semiEuclideanSign_4_2_zero,
      semiEuclideanSign_4_2_two] at hnorm; linarith
  have hp_sq : p_fn s₀ ^ 2 - q_fn s₀ ^ 2 = 1 := by
    have hnorm : semiEuclideanInner 4 2 (Cbar.frame (φ s₀) 1) (Cbar.frame (φ s₀) 1) = -1 := by
      simpa [Cbar.frameSign_eq, semiEuclideanSign_4_2_one] using
        Cbar.semiEuclideanInner_frame (hMaps hs₀) 1 1
    rw [hn1bar_decomp s₀ hs₀] at hnorm
    simp only [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs₀,
      C.frameSign_eq, Fin.reduceEq, ↓reduceIte, semiEuclideanSign_4_2_one,
      semiEuclideanSign_4_2_three] at hnorm; linarith
  refine ⟨α, β, u_fn s₀, v_fn s₀, p_fn s₀, q_fn s₀, hαβ_ne, hu_sq, hp_sq,
    fun s hs ↦ by rw [← hu_c s hs, ← hv_c s hs]; exact (htbar_decomp s hs).1,
    fun s hs ↦ by rw [← hu_c s hs]; exact (htbar_decomp s hs).2.1,
    fun s hs ↦ by rw [← hv_c s hs]; exact (htbar_decomp s hs).2.2,
    fun s hs ↦ by rw [← hp_c s hs, ← hq_c s hs]; exact hn1bar_decomp s hs⟩

/-- Necessity for non-parallel timelike $(1,3)$-Bertrand curves in $\mathbb{E}_2^4$: if
`IsNonParallelOneThreeBertrandMateWith C Cbar φ`, then there exist constants
$\alpha, \beta, \gamma, \delta \in \mathbb{R}$ with $1 < |\gamma|$, $1 < |\delta|$, and
`OneThreeCurvatureRelations C α β γ δ`. -/
theorem exists_relations_of_isNonParallelOneThreeBertrandMateWith
    {C Cbar : SpecialTimelikeFrenetCurve42} {φ : ℝ → ℝ}
    (hNP : IsNonParallelOneThreeBertrandMateWith C Cbar φ) :
    ∃ α β γ δ : ℝ, 1 < |γ| ∧ 1 < |δ| ∧ OneThreeCurvatureRelations C α β γ δ := by
  rcases hNP with ⟨hMate, hNotSpan⟩
  obtain ⟨α, β, u₀, v₀, p₀, q₀, _, hu_sq, hp_sq, htbar, hφu, hφv, hn1bar⟩ :=
    tangent_and_normal_boost_consts hMate
  rcases hMate with ⟨hMaps, hφ_cd, hφ_ne, _, _⟩
  obtain ⟨s₀, hs₀⟩ := C.nonempty_domain
  have hv₀_ne : v₀ ≠ 0 := fun hv0 ↦
    hNotSpan s₀ hs₀ (by
      rw [htbar s₀ hs₀, hv0, zero_smul, add_zero]; exact Submodule.mem_span_singleton.mpr ⟨u₀, rfl⟩)
  have htbar_deriv_rel : ∀ s ∈ C.domain,
      (-deriv φ s * Cbar.curv 0 (φ s)) * p₀ = -u₀ * C.curv 0 s + v₀ * C.curv 1 s ∧
        (-deriv φ s * Cbar.curv 0 (φ s)) * q₀ = v₀ * C.curv 2 s := by
    intro s hs
    have hφ_d : HasDerivAt φ (deriv φ s) s :=
      ((hφ_cd.contDiffAt (C.isOpen_domain.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have h_lhs : HasDerivAt (fun τ ↦ Cbar.frame (φ τ) 0)
        ((-deriv φ s * Cbar.curv 0 (φ s)) • Cbar.frame (φ s) 1) s := by
      have hd0 := Cbar.hasDerivAt_frame (φ s) (hMaps hs) 0
      rw [Cbar.frameSign_eq, frenetDerivVec_e42_zero] at hd0
      exact (hd0.scomp s hφ_d).congr_deriv (by rw [smul_smul]; congr 1; ring)
    have hd0 := C.hasDerivAt_frame s hs 0; have hd2 := C.hasDerivAt_frame s hs 2
    rw [C.frameSign_eq, frenetDerivVec_e42_zero] at hd0
    rw [C.frameSign_eq, frenetDerivVec_e42_two] at hd2
    have h_rhs : HasDerivAt (fun τ ↦ u₀ • C.frame τ 0 + v₀ • C.frame τ 2)
        ((-u₀ * C.curv 0 s + v₀ * C.curv 1 s) • C.frame s 1 + (v₀ * C.curv 2 s) • C.frame s 3) s :=
      ((hd0.const_smul u₀).add (hd2.const_smul v₀)).congr_deriv (by ext m; simp; ring)
    have hev : (fun τ ↦ Cbar.frame (φ τ) 0) =ᶠ[𝓝 s]
        (fun τ ↦ u₀ • C.frame τ 0 + v₀ • C.frame τ 2) := by
      filter_upwards [C.isOpen_domain.mem_nhds hs] with τ hτ using htbar τ hτ
    have hdeq := h_lhs.unique (h_rhs.congr_of_eventuallyEq hev)
    rw [hn1bar s hs] at hdeq
    have hp1 := congr_arg (fun w ↦ semiEuclideanInner 4 2 w (C.frame s 1)) hdeq
    have hp3 := congr_arg (fun w ↦ semiEuclideanInner 4 2 w (C.frame s 3)) hdeq
    simp only [semiEuclideanInner_add_left, semiEuclideanInner_smul_left,
      C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
      semiEuclideanSign_4_2_one, semiEuclideanSign_4_2_three] at hp1 hp3
    exact ⟨by linarith, by linarith⟩
  have hq₀_ne : q₀ ≠ 0 := fun hq0 ↦ by
    have h2 := (htbar_deriv_rel s₀ hs₀).2; rw [hq0, mul_zero] at h2
    exact mul_ne_zero hv₀_ne (C.curv_ne_zero s₀ hs₀ 2) h2.symm
  let γ : ℝ := u₀ / v₀; let δ : ℝ := p₀ / q₀
  have hγ_gt : 1 < |γ| := by
    have hsq : 1 ^ 2 < γ ^ 2 := by
      dsimp only [γ]; rw [div_pow, lt_div_iff₀ (sq_pos_of_ne_zero hv₀_ne)]; linarith [hu_sq]
    simpa using sq_lt_sq.mp hsq
  have hδ_gt : 1 < |δ| := by
    have hsq : 1 ^ 2 < δ ^ 2 := by
      dsimp only [δ]; rw [div_pow, lt_div_iff₀ (sq_pos_of_ne_zero hq₀_ne)]; linarith [hp_sq]
    simpa using sq_lt_sq.mp hsq
  have h_i : ∀ s ∈ C.domain, α * C.curv 1 s - β * C.curv 2 s ≠ 0 := fun s hs ↦ by
    rw [← hφv s hs]; exact mul_ne_zero (hφ_ne s hs) hv₀_ne
  have h_ii : ∀ s ∈ C.domain, γ * (α * C.curv 1 s - β * C.curv 2 s) - α * C.curv 0 s = 1 := by
    intro s hs; rw [← hφv s hs]; dsimp only [γ]; have hu_eq := hφu s hs
    field_simp [hv₀_ne]; linarith
  have h_iii : ∀ s ∈ C.domain, δ * C.curv 2 s = -γ * C.curv 0 s + C.curv 1 s := by
    intro s hs; obtain ⟨hr1, hr2⟩ := htbar_deriv_rel s hs; dsimp only [γ, δ]
    field_simp [hv₀_ne, hq₀_ne]; linear_combination q₀ * hr1 - p₀ * hr2
  have h_iv : ∀ s ∈ C.domain,
      (γ ^ 2 + 1) * C.curv 0 s * C.curv 1 s -
        γ * (C.curv 0 s ^ 2 + C.curv 1 s ^ 2 - C.curv 2 s ^ 2) ≠ 0 := by
    intro s hs
    have hφ_d : HasDerivAt φ (deriv φ s) s :=
      ((hφ_cd.contDiffAt (C.isOpen_domain.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have h_lhs : HasDerivAt (fun τ ↦ Cbar.frame (φ τ) 1)
        (deriv φ s • (Cbar.curv 0 (φ s) • Cbar.frame (φ s) 0 +
          Cbar.curv 1 (φ s) • Cbar.frame (φ s) 2)) s := by
      have hd1 := Cbar.hasDerivAt_frame (φ s) (hMaps hs) 1
      rw [Cbar.frameSign_eq, frenetDerivVec_e42_one] at hd1; exact hd1.scomp s hφ_d
    have hd1 := C.hasDerivAt_frame s hs 1; have hd3 := C.hasDerivAt_frame s hs 3
    rw [C.frameSign_eq, frenetDerivVec_e42_one] at hd1
    rw [C.frameSign_eq, frenetDerivVec_e42_three] at hd3
    have h_rhs : HasDerivAt (fun τ ↦ p₀ • C.frame τ 1 + q₀ • C.frame τ 3)
        ((p₀ * C.curv 0 s) • C.frame s 0 + (p₀ * C.curv 1 s - q₀ * C.curv 2 s) • C.frame s 2) s :=
      ((hd1.const_smul p₀).add (hd3.const_smul q₀)).congr_deriv (by ext m; simp; ring)
    have hev : (fun τ ↦ Cbar.frame (φ τ) 1) =ᶠ[𝓝 s]
        (fun τ ↦ p₀ • C.frame τ 1 + q₀ • C.frame τ 3) := by
      filter_upwards [C.isOpen_domain.mem_nhds hs] with τ hτ using hn1bar τ hτ
    have hdeq := h_lhs.unique (h_rhs.congr_of_eventuallyEq hev)
    intro hW0
    have hr2 := (htbar_deriv_rel s hs).2; have hiii_s := h_iii s hs
    have hu_rel : u₀ = γ * v₀ := by dsimp [γ]; field_simp [hv₀_ne]
    have hp_rel : p₀ = δ * q₀ := by dsimp [δ]; field_simp [hq₀_ne]
    have hu_γ : v₀ ^ 2 * (γ ^ 2 - 1) = 1 := by linear_combination hu_sq - (u₀ + γ * v₀) * hu_rel
    have hp_δ : q₀ ^ 2 * (δ ^ 2 - 1) = 1 := by linear_combination hp_sq - (p₀ + δ * q₀) * hp_rel
    have hγ2_ne : γ ^ 2 - 1 ≠ 0 := by
      have : (1 : ℝ) ^ 2 < γ ^ 2 := sq_lt_sq.mpr (by rwa [abs_one]); linarith
    have hk3_ne : C.curv 2 s ≠ 0 := C.curv_ne_zero s hs 2
    have hcoef0 : p₀ * C.curv 0 s - u₀ * (deriv φ s * Cbar.curv 0 (φ s)) = 0 := by
      have hmul0 :
          (q₀ * p₀ * C.curv 0 s - u₀ * (deriv φ s * Cbar.curv 0 (φ s) * q₀)) *
            (γ ^ 2 - 1) * C.curv 2 s = 0 := by
        have hsub : deriv φ s * Cbar.curv 0 (φ s) * q₀ = -(v₀ * C.curv 2 s) := by linarith [hr2]
        rw [hsub, hu_rel, hp_rel]
        linear_combination -q₀ ^ 2 * hW0 + γ * C.curv 2 s ^ 2 * hu_γ - γ * C.curv 2 s ^ 2 * hp_δ +
          q₀ ^ 2 * ((γ ^ 2 - 1) * C.curv 0 s +
            γ * (δ * C.curv 2 s - γ * C.curv 0 s + C.curv 1 s)) * hiii_s
      have hq_prod : q₀ * (p₀ * C.curv 0 s - u₀ * (deriv φ s * Cbar.curv 0 (φ s))) = 0 := by
        have : (q₀ * p₀ * C.curv 0 s - u₀ * (deriv φ s * Cbar.curv 0 (φ s) * q₀)) =
            q₀ * (p₀ * C.curv 0 s - u₀ * (deriv φ s * Cbar.curv 0 (φ s))) := by ring
        rw [this] at hmul0
        exact ((mul_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hk3_ne)).resolve_right hγ2_ne)
      exact (mul_eq_zero.mp hq_prod).resolve_left hq₀_ne
    have hcoef2 :
        p₀ * C.curv 1 s - q₀ * C.curv 2 s - v₀ * (deriv φ s * Cbar.curv 0 (φ s)) = 0 := by
      have hmul2 :
          (q₀ * (p₀ * C.curv 1 s - q₀ * C.curv 2 s) -
              v₀ * (deriv φ s * Cbar.curv 0 (φ s) * q₀)) *
            (γ ^ 2 - 1) * C.curv 2 s = 0 := by
        have hsub : deriv φ s * Cbar.curv 0 (φ s) * q₀ = -(v₀ * C.curv 2 s) := by linarith [hr2]
        rw [hsub, hp_rel]
        linear_combination -q₀ ^ 2 * γ * hW0 + C.curv 2 s ^ 2 * hu_γ - C.curv 2 s ^ 2 * hp_δ +
          q₀ ^ 2 * ((γ ^ 2 - 1) * C.curv 1 s +
            (δ * C.curv 2 s - γ * C.curv 0 s + C.curv 1 s)) * hiii_s
      have hq_prod :
          q₀ * (p₀ * C.curv 1 s - q₀ * C.curv 2 s - v₀ * (deriv φ s * Cbar.curv 0 (φ s))) = 0 := by
        have : q₀ * (p₀ * C.curv 1 s - q₀ * C.curv 2 s) -
            v₀ * (deriv φ s * Cbar.curv 0 (φ s) * q₀) =
          q₀ * (p₀ * C.curv 1 s - q₀ * C.curv 2 s -
            v₀ * (deriv φ s * Cbar.curv 0 (φ s))) := by ring
        rw [this] at hmul2
        exact ((mul_eq_zero.mp ((mul_eq_zero.mp hmul2).resolve_right hk3_ne)).resolve_right hγ2_ne)
      exact (mul_eq_zero.mp hq_prod).resolve_left hq₀_ne
    have hn2_zero : (deriv φ s * Cbar.curv 1 (φ s)) • Cbar.frame (φ s) 2 = 0 := by
      have hvec :
          (deriv φ s * Cbar.curv 1 (φ s)) • Cbar.frame (φ s) 2 =
            (p₀ * C.curv 0 s - u₀ * (deriv φ s * Cbar.curv 0 (φ s))) • C.frame s 0 +
              (p₀ * C.curv 1 s - q₀ * C.curv 2 s -
                v₀ * (deriv φ s * Cbar.curv 0 (φ s))) • C.frame s 2 := by
        ext m; have hm := congr_fun hdeq m; have ht_m := congr_fun (htbar s hs) m
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm ht_m ⊢
        linear_combination hm - deriv φ s * Cbar.curv 0 (φ s) * ht_m
      rw [hvec, hcoef0, hcoef2, zero_smul, zero_smul, add_zero]
    rcases smul_eq_zero.mp hn2_zero with hsc0 | hfr0
    · exact mul_ne_zero (hφ_ne s hs) (Cbar.curv_ne_zero (φ s) (hMaps hs) 1) hsc0
    · exact frame42_ne_zero Cbar (hMaps hs) 2 hfr0
  exact ⟨α, β, γ, δ, hγ_gt, hδ_gt, h_i, h_ii, h_iii, h_iv⟩

/-- Necessity for unrestricted timelike $(1,3)$-Bertrand curves in $\mathbb{E}_2^4$: every
timelike $(1,3)$-Bertrand curve satisfies either the parallel-offset curvature conditions or the
non-parallel hyperbolic curvature conditions. -/
theorem branches_of_isOneThreeBertrandCurve {C : SpecialTimelikeFrenetCurve42}
    (hB : IsOneThreeBertrandCurve C) :
    (∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧
      (∀ s ∈ C.domain, α * C.curv 1 s - β * C.curv 2 s = 0) ∧
      (∀ s ∈ C.domain, 1 + α * C.curv 0 s ≠ 0)) ∨
    (∃ α β γ δ : ℝ, 1 < |γ| ∧ 1 < |δ| ∧ OneThreeCurvatureRelations C α β γ δ) := by
  rcases hB with ⟨Cbar, φ, hMate⟩
  obtain ⟨α, β, u₀, v₀, _, _, hαβ_ne, hu_sq, _, htbar, hφu, hφv, _⟩ :=
    tangent_and_normal_boost_consts hMate
  by_cases hv0 : v₀ = 0
  · refine Or.inl ⟨α, β, ?_, ?_, ?_, ?_⟩
    · obtain ⟨s₀, hs₀⟩ := C.nonempty_domain; intro hα0
      have hv_eq : β * C.curv 2 s₀ = 0 := by have := hφv s₀ hs₀; rw [hv0, hα0] at this; linarith
      exact hαβ_ne.elim (fun hα ↦ hα hα0)
        fun hβ ↦ (mul_eq_zero.mp hv_eq).elim hβ (C.curv_ne_zero s₀ hs₀ 2)
    · obtain ⟨s₀, hs₀⟩ := C.nonempty_domain; intro hβ0
      have hv_eq : α * C.curv 1 s₀ = 0 := by have := hφv s₀ hs₀; rw [hv0, hβ0] at this; linarith
      exact hαβ_ne.elim (fun hα ↦ (mul_eq_zero.mp hv_eq).elim hα (C.curv_ne_zero s₀ hs₀ 1))
        fun hβ ↦ hβ hβ0
    · intro s hs; have hv_eq := hφv s hs; rw [hv0, mul_zero] at hv_eq; exact hv_eq.symm
    · intro s hs; rw [← hφu s hs]
      exact mul_ne_zero (hMate.2.2.1 s hs)
        (fun hu0 ↦ by rw [hu0, hv0] at hu_sq; norm_num at hu_sq)
  · refine Or.inr (exists_relations_of_isNonParallelOneThreeBertrandMateWith ⟨hMate, ?_⟩)
    intro s hs hmem; obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hmem
    have hp := congr_arg (fun w ↦ semiEuclideanInner 4 2 w (C.frame s 2)) hμ
    rw [htbar s hs] at hp
    simp only [semiEuclideanInner_add_left, semiEuclideanInner_smul_left,
      C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
      semiEuclideanSign_4_2_two] at hp
    exact hv0 (by linarith)

end Necessity

/-! ### 3. Sufficiency of Both Branches and Sharp Equivalences -/

section Sufficiency

/-- Sufficiency of the parallel-offset branch: if $\alpha \ne 0$,
$\alpha k_2(s) - \beta k_3(s) = 0$, and $1 + \alpha k_1(s) \ne 0$ on $L$, then $C$ is a timelike
$(1,3)$-Bertrand curve in $\mathbb{E}_2^4$. -/
theorem isOneThreeBertrandCurve_of_parallel_branch {C : SpecialTimelikeFrenetCurve42}
    {α β : ℝ} (hα : α ≠ 0)
    (hrel : ∀ s ∈ C.domain, α * C.curv 1 s - β * C.curv 2 s = 0)
    (h1α : ∀ s ∈ C.domain, 1 + α * C.curv 0 s ≠ 0) :
    IsOneThreeBertrandCurve C := by
  have h1α_cont : ContinuousOn (fun s ↦ 1 + α * C.curv 0 s) C.domain :=
    continuousOn_const.add (continuousOn_const.mul (C.contDiffOn_curv 0).continuousOn)
  obtain ⟨ε, hε_sq, hσ_pos⟩ :
      ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ s ∈ C.domain, 0 < ε * (1 + α * C.curv 0 s) := by
    rcases pos_or_neg_of_continuousOn_ne_zero C.isPreconnected_domain h1α_cont h1α with
        hpos | hneg
    · exact ⟨1, by norm_num, fun s hs ↦ by simpa using hpos s hs⟩
    · exact ⟨-1, by norm_num, fun s hs ↦ by linarith [hneg s hs]⟩
  have hε_ne : ε ≠ 0 := fun h0 ↦ by rw [h0] at hε_sq; norm_num at hε_sq
  let σ : ℝ → ℝ := fun s ↦ ε * (1 + α * C.curv 0 s)
  have hσ_cd : ContDiffOn ℝ ∞ σ C.domain :=
    contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul (C.contDiffOn_curv 0)))
  obtain ⟨s₀, hs₀⟩ := C.nonempty_domain
  let φ : ℝ → ℝ := arcLengthFrom s₀ σ
  obtain ⟨hφ_deriv, hφ_cd⟩ :=
    hasDerivAt_and_contDiffOn_arcLengthFrom C.isOpen_domain C.isPreconnected_domain hs₀ hσ_cd
  have hφ_deriv_pos : ∀ s ∈ C.domain, 0 < deriv φ s := fun s hs ↦ by
    rw [(hφ_deriv s hs).deriv]; exact hσ_pos s hs
  let ψ : ℝ → ℝ := Function.invFunOn φ C.domain
  obtain ⟨hLbar_open, hLbar_pre, hLbar_ne, _, hψ_cd, hleft_raw, hright, hψ_deriv⟩ :=
    smooth_reparam_inverse C.isOpen_domain C.isPreconnected_domain C.nonempty_domain hφ_cd
      hφ_deriv_pos
  have hleft : ∀ s ∈ C.domain, ψ (φ s) = s := hleft_raw
  let cbar_raw : ℝ → Fin 4 → ℝ := fun s ↦ C.curve s + α • C.frame s 1 + β • C.frame s 3
  have hcbar_cd : ContDiffOn ℝ ∞ cbar_raw C.domain :=
    (C.contDiffOn_curve.add ((contDiffOn_const (c := α)).smul (C.contDiffOn_frame 1))).add
      ((contDiffOn_const (c := β)).smul (C.contDiffOn_frame 3))
  let ebar_raw : ℝ → Fin 4 → Fin 4 → ℝ
    | s, 0 => ε • C.frame s 0
    | s, 1 => C.frame s 1
    | s, 2 => ε • C.frame s 2
    | s, 3 => C.frame s 3
  have hebar_cd : ∀ i : Fin 4, ContDiffOn ℝ ∞ (fun s ↦ ebar_raw s i) C.domain := by
    intro i; fin_cases i
    · exact (contDiffOn_const (c := ε)).smul (C.contDiffOn_frame 0)
    · exact C.contDiffOn_frame 1
    · exact (contDiffOn_const (c := ε)).smul (C.contDiffOn_frame 2)
    · exact C.contDiffOn_frame 3
  let kbar_raw : Fin 3 → ℝ → ℝ := fun j s ↦ C.curv j s / (1 + α * C.curv 0 s)
  have hkbar_cd : ∀ j : Fin 3, ContDiffOn ℝ ∞ (kbar_raw j) C.domain := fun j ↦
    (C.contDiffOn_curv j).div
      (contDiffOn_const.add (contDiffOn_const.mul (C.contDiffOn_curv 0))) h1α
  have hebar_ortho : ∀ s ∈ C.domain,
      PseudoEuclidean.IsPseudoOrthonormalFrame (semiEuclideanSign 4 2) (semiEuclideanSign 4 2)
        (ebar_raw s) := by
    intro s hs; refine ⟨isCausalSignVec_semiEuclideanSign 4 2, fun p q ↦ ?_⟩
    fin_cases p <;> fin_cases q <;>
      dsimp only [ebar_raw, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      rw [← semiEuclideanInner_def]
    · simp only [semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
        C.semiEuclideanInner_frame hs, C.frameSign_eq, ↓reduceIte, semiEuclideanSign_4_2_zero]
      linear_combination -hε_sq
    · simp [semiEuclideanInner_smul_left, C.semiEuclideanInner_frame hs]
    · simp [semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
        C.semiEuclideanInner_frame hs]
    · simp [semiEuclideanInner_smul_left, C.semiEuclideanInner_frame hs]
    · simp [semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs]
    · simp [C.semiEuclideanInner_frame hs, C.frameSign_eq]
    · simp [semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs]
    · simp [C.semiEuclideanInner_frame hs]
    · simp [semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
        C.semiEuclideanInner_frame hs]
    · simp [semiEuclideanInner_smul_left, C.semiEuclideanInner_frame hs]
    · simp only [semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
        C.semiEuclideanInner_frame hs, C.frameSign_eq, ↓reduceIte, semiEuclideanSign_4_2_two]
      linear_combination hε_sq
    · simp [semiEuclideanInner_smul_left, C.semiEuclideanInner_frame hs]
    · simp [semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs]
    · simp [C.semiEuclideanInner_frame hs]
    · simp [semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs]
    · simp [C.semiEuclideanInner_frame hs, C.frameSign_eq]
  let Cbar : SpecialTimelikeFrenetCurve42 :=
    { domain := φ '' C.domain, curve := cbar_raw ∘ ψ
      frame := fun u i ↦ (ebar_raw · i) (ψ u), frameSign := semiEuclideanSign 4 2
      curv := fun j u ↦ kbar_raw j (ψ u), frameSign_eq := rfl
      isOpen_domain := hLbar_open, isPreconnected_domain := hLbar_pre, nonempty_domain := hLbar_ne
      contDiffOn_curve := hcbar_cd.comp hψ_cd fun u hu ↦ (hright u hu).1
      contDiffOn_frame := fun i ↦ (hebar_cd i).comp hψ_cd fun u hu ↦ (hright u hu).1
      contDiffOn_curv := fun j ↦ (hkbar_cd j).comp hψ_cd fun u hu ↦ (hright u hu).1
      isPseudoOrthonormalFrame := fun u hu ↦ hebar_ortho (ψ u) (hright u hu).1
      hasDerivAt_curve := by
        rintro _ ⟨s, hs, rfl⟩
        have hψ_s : HasDerivAt ψ (σ s)⁻¹ (φ s) := by
          simpa [(hφ_deriv s hs).deriv] using hψ_deriv s hs
        have hd1 := C.hasDerivAt_frame s hs 1; have hd3 := C.hasDerivAt_frame s hs 3
        rw [C.frameSign_eq, frenetDerivVec_e42_one] at hd1
        rw [C.frameSign_eq, frenetDerivVec_e42_three] at hd3
        have hraw_d : HasDerivAt cbar_raw ((1 + α * C.curv 0 s) • C.frame s 0) s := by
          refine (((C.hasDerivAt_curve s hs).add (hd1.const_smul α)).add
            (hd3.const_smul β)).congr_deriv ?_
          have hrel_s := hrel s hs; ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination C.frame s 2 m * hrel_s
        have hraw_ψ : HasDerivAt cbar_raw ((1 + α * C.curv 0 s) • C.frame s 0) (ψ (φ s)) := by
          rwa [hleft s hs]
        refine (hraw_ψ.scomp (φ s) hψ_s).congr_deriv ?_
        change (σ s)⁻¹ • (1 + α * C.curv 0 s) • C.frame s 0 = ebar_raw (ψ (φ s)) 0
        rw [hleft s hs]; dsimp only [ebar_raw, σ]
        have h1α_s := h1α s hs; ext m; simp only [Pi.smul_apply, smul_eq_mul]
        have h1α_comm : 1 + C.curv 0 s * α ≠ 0 := by intro hc; exact h1α_s (by linarith)
        field_simp [hε_ne, h1α_s, h1α_comm]; linear_combination -C.frame s 0 m * hε_sq
      hasDerivAt_frame := by
        rintro _ ⟨s, hs, rfl⟩ i
        have hψ_s : HasDerivAt ψ (σ s)⁻¹ (φ s) := by
          simpa [(hφ_deriv s hs).deriv] using hψ_deriv s hs
        have hd0 := C.hasDerivAt_frame s hs 0; have hd1 := C.hasDerivAt_frame s hs 1
        have hd2 := C.hasDerivAt_frame s hs 2; have hd3 := C.hasDerivAt_frame s hs 3
        rw [C.frameSign_eq, frenetDerivVec_e42_zero] at hd0
        rw [C.frameSign_eq, frenetDerivVec_e42_one] at hd1
        rw [C.frameSign_eq, frenetDerivVec_e42_two] at hd2
        rw [C.frameSign_eq, frenetDerivVec_e42_three] at hd3
        have h1α_s := h1α s hs
        have h1α_comm : 1 + C.curv 0 s * α ≠ 0 := by intro hc; exact h1α_s (by linarith)
        have hf_s : HasDerivAt (fun τ ↦ ebar_raw τ i)
            (σ s • frenetDerivVec (semiEuclideanSign 4 2) (ebar_raw s) (fun j ↦ kbar_raw j s) i)
            s := by
          fin_cases i
          · dsimp only [Fin.zero_eta, ebar_raw]
            refine (hd0.const_smul ε).congr_deriv ?_
            rw [frenetDerivVec_e42_zero]; dsimp only [ebar_raw, kbar_raw, σ]
            ext m; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h1α_s, h1α_comm]
          · dsimp only [Fin.mk_one, ebar_raw]
            refine hd1.congr_deriv ?_
            rw [frenetDerivVec_e42_one]; dsimp only [ebar_raw, kbar_raw, σ]
            ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [h1α_s, h1α_comm]
            linear_combination -(C.curv 0 s * C.frame s 0 m + C.curv 1 s * C.frame s 2 m) * hε_sq
          · dsimp only [Fin.reduceFinMk, ebar_raw]
            refine (hd2.const_smul ε).congr_deriv ?_
            rw [frenetDerivVec_e42_two]; dsimp only [ebar_raw, kbar_raw, σ]
            ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [h1α_s, h1α_comm]
          · dsimp only [Fin.reduceFinMk, ebar_raw]
            refine hd3.congr_deriv ?_
            rw [frenetDerivVec_e42_three]; dsimp only [ebar_raw, kbar_raw, σ]
            ext m; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [h1α_s, h1α_comm]
            linear_combination C.curv 2 s * C.frame s 2 m * hε_sq
        have hf_ψ : HasDerivAt (fun τ ↦ ebar_raw τ i)
            (σ s • frenetDerivVec (semiEuclideanSign 4 2) (ebar_raw s) (fun j ↦ kbar_raw j s) i)
            (ψ (φ s)) := by rwa [hleft s hs]
        refine (hf_ψ.scomp (φ s) hψ_s).congr_deriv ?_
        change (σ s)⁻¹ • σ s •
            frenetDerivVec (semiEuclideanSign 4 2) (ebar_raw s) (fun j ↦ kbar_raw j s) i =
          frenetDerivVec (semiEuclideanSign 4 2) (ebar_raw (ψ (φ s)))
            (fun j ↦ kbar_raw j (ψ (φ s))) i
        rw [hleft s hs, smul_smul, inv_mul_cancel₀ (hσ_pos s hs).ne', one_smul]
      curv_ne_zero := by
        rintro _ ⟨s, hs, rfl⟩ j; rw [hleft s hs]
        exact div_ne_zero (C.curv_ne_zero s hs j) (h1α s hs) }
  refine ⟨Cbar, φ, mapsTo_image φ C.domain, hφ_cd, fun s hs ↦ (hφ_deriv_pos s hs).ne', ?_, ?_⟩
  · refine ⟨s₀, hs₀, ?_⟩
    have hc_eq : Cbar.curve (φ s₀) = C.curve s₀ + α • C.frame s₀ 1 + β • C.frame s₀ 3 := by
      change cbar_raw (ψ (φ s₀)) = _; rw [hleft s₀ hs₀]
    rw [hc_eq]; intro heq
    have hdiff0 : α • C.frame s₀ 1 + β • C.frame s₀ 3 = 0 := by
      have := congr_arg (fun v ↦ v - C.curve s₀) heq; simpa [add_assoc] using this
    have hp1 := congr_arg (fun w ↦ semiEuclideanInner 4 2 w (C.frame s₀ 1)) hdiff0
    simp only [semiEuclideanInner_add_left, semiEuclideanInner_smul_left,
      semiEuclideanInner_zero_left, C.semiEuclideanInner_frame hs₀, C.frameSign_eq,
      Fin.reduceEq, ↓reduceIte, semiEuclideanSign_4_2_one] at hp1
    exact hα (by linarith)
  · intro s hs; apply AffineSubspace.ext_of_direction_eq
    · rw [direction_oneThreeNormalPlane, direction_oneThreeNormalPlane]
      have hf1 : Cbar.frame (φ s) 1 = C.frame s 1 := by
        change ebar_raw (ψ (φ s)) 1 = C.frame s 1; rw [hleft s hs]
      have hf3 : Cbar.frame (φ s) 3 = C.frame s 3 := by
        change ebar_raw (ψ (φ s)) 3 = C.frame s 3; rw [hleft s hs]
      rw [hf1, hf3]
    · refine ⟨Cbar.curve (φ s), SetLike.mem_coe.mpr ?_,
        SetLike.mem_coe.mpr (curve_mem_oneThreeNormalPlane Cbar (φ s))⟩
      rw [mem_oneThreeNormalPlane_iff]; refine ⟨α, β, ?_⟩
      have hc_eq : Cbar.curve (φ s) = C.curve s + α • C.frame s 1 + β • C.frame s 3 := by
        change cbar_raw (ψ (φ s)) = _; rw [hleft s hs]
      rw [hc_eq]; abel

private noncomputable def nonParallelRawFrame (C : SpecialTimelikeFrenetCurve42)
    (ε Rγ Rδ γ δ s : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0 => (ε / Rγ) • (γ • C.frame s 0 + C.frame s 2)
  | 1 => (1 / Rδ) • (δ • C.frame s 1 + C.frame s 3)
  | 2 => (ε / Rγ) • (C.frame s 0 + γ • C.frame s 2)
  | 3 => (1 / Rδ) • (C.frame s 1 + δ • C.frame s 3)

private theorem isPseudoOrthonormal_nonParallelRawFrame (C : SpecialTimelikeFrenetCurve42)
    {ε Rγ Rδ γ δ s : ℝ} (hs : s ∈ C.domain) (hRγ_ne : Rγ ≠ 0) (hRδ_ne : Rδ ≠ 0)
    (hRγ_sq : Rγ ^ 2 = γ ^ 2 - 1) (hRδ_sq : Rδ ^ 2 = δ ^ 2 - 1) (hε_sq : ε ^ 2 = 1) :
    PseudoEuclidean.IsPseudoOrthonormalFrame (semiEuclideanSign 4 2) (semiEuclideanSign 4 2)
      (nonParallelRawFrame C ε Rγ Rδ γ δ s) := by
  refine ⟨isCausalSignVec_semiEuclideanSign 4 2, fun p q ↦ ?_⟩
  fin_cases p <;> fin_cases q <;>
    dsimp only [nonParallelRawFrame, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    rw [← semiEuclideanInner_def]
  · simp only [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
      C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
      semiEuclideanSign_4_2_zero, semiEuclideanSign_4_2_two]
    field_simp [hRγ_ne]; linear_combination hRγ_sq - (γ ^ 2 - 1) * hε_sq
  · simp [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs]
  · simp only [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
      C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
      semiEuclideanSign_4_2_zero, semiEuclideanSign_4_2_two]; ring
  · simp [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs]
  · simp [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs]
  · simp only [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
      C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
      semiEuclideanSign_4_2_one, semiEuclideanSign_4_2_three]
    field_simp [hRδ_ne]; linear_combination hRδ_sq
  · simp [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs]
  · simp only [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
      C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
      semiEuclideanSign_4_2_one, semiEuclideanSign_4_2_three]; ring
  · simp only [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
      C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
      semiEuclideanSign_4_2_zero, semiEuclideanSign_4_2_two]; ring
  · simp [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs]
  · simp only [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
      C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
      semiEuclideanSign_4_2_zero, semiEuclideanSign_4_2_two]
    field_simp [hRγ_ne]; linear_combination -hRγ_sq + (γ ^ 2 - 1) * hε_sq
  · simp [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs]
  · simp [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs]
  · simp only [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
      C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
      semiEuclideanSign_4_2_one, semiEuclideanSign_4_2_three]; ring
  · simp [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right, C.semiEuclideanInner_frame hs]
  · simp only [semiEuclideanInner_add_left, semiEuclideanInner_add_right,
      semiEuclideanInner_smul_left, semiEuclideanInner_smul_right,
      C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
      semiEuclideanSign_4_2_one, semiEuclideanSign_4_2_three]
    field_simp [hRδ_ne]; linear_combination -hRδ_sq

private noncomputable def nonParallelRawCurv (C : SpecialTimelikeFrenetCurve42)
    (α β γ Rγ Rδ : ℝ) : Fin 3 → ℝ → ℝ
  | 0, s => -(Rδ * C.curv 2 s) / (Rγ ^ 2 * (α * C.curv 1 s - β * C.curv 2 s))
  | 1, s =>
      -((γ ^ 2 + 1) * C.curv 0 s * C.curv 1 s -
          γ * (C.curv 0 s ^ 2 + C.curv 1 s ^ 2 - C.curv 2 s ^ 2)) /
        (Rγ ^ 2 * Rδ * C.curv 2 s * (α * C.curv 1 s - β * C.curv 2 s))
  | 2, s => -C.curv 0 s / (Rδ * (α * C.curv 1 s - β * C.curv 2 s))

private theorem hasDerivAt_nonParallelRawFrame (C : SpecialTimelikeFrenetCurve42)
    {α β γ δ ε Rγ Rδ s : ℝ} (hs : s ∈ C.domain)
    (hD_ne : α * C.curv 1 s - β * C.curv 2 s ≠ 0)
    (hiii : δ * C.curv 2 s = -γ * C.curv 0 s + C.curv 1 s)
    (hRγ_ne : Rγ ≠ 0) (hRδ_ne : Rδ ≠ 0)
    (hRγ_sq : Rγ ^ 2 = γ ^ 2 - 1) (hRδ_sq : Rδ ^ 2 = δ ^ 2 - 1) (hε_sq : ε ^ 2 = 1)
    (i : Fin 4) :
    HasDerivAt (fun τ ↦ nonParallelRawFrame C ε Rγ Rδ γ δ τ i)
      ((ε * Rγ * (α * C.curv 1 s - β * C.curv 2 s)) •
        frenetDerivVec (semiEuclideanSign 4 2) (nonParallelRawFrame C ε Rγ Rδ γ δ s)
          (fun j ↦ nonParallelRawCurv C α β γ Rγ Rδ j s) i) s := by
  have hd0 := C.hasDerivAt_frame s hs 0
  have hd1 := C.hasDerivAt_frame s hs 1
  have hd2 := C.hasDerivAt_frame s hs 2
  have hd3 := C.hasDerivAt_frame s hs 3
  rw [C.frameSign_eq, frenetDerivVec_e42_zero] at hd0
  rw [C.frameSign_eq, frenetDerivVec_e42_one] at hd1
  rw [C.frameSign_eq, frenetDerivVec_e42_two] at hd2
  rw [C.frameSign_eq, frenetDerivVec_e42_three] at hd3
  have hk3_ne : C.curv 2 s ≠ 0 := C.curv_ne_zero s hs 2
  have hD_comm : C.curv 1 s * α - C.curv 2 s * β ≠ 0 := by
    intro hc; exact hD_ne (by linarith)
  have hD_comm2 : -(C.curv 2 s * β) + C.curv 1 s * α ≠ 0 := by
    intro hc; exact hD_ne (by linarith)
  fin_cases i
  · dsimp only [Fin.zero_eta, nonParallelRawFrame]
    refine (((hd0.const_smul γ).add hd2).const_smul (ε / Rγ)).congr_deriv ?_
    rw [frenetDerivVec_e42_zero]; dsimp only [nonParallelRawFrame, nonParallelRawCurv]
    ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hRγ_ne, hRδ_ne, hD_ne, hD_comm, hD_comm2]
    linear_combination -ε * C.frame s 1 m * hiii
  · dsimp only [Fin.mk_one, nonParallelRawFrame]
    refine (((hd1.const_smul δ).add hd3).const_smul (1 / Rδ)).congr_deriv ?_
    rw [frenetDerivVec_e42_one]; dsimp only [nonParallelRawFrame, nonParallelRawCurv]
    ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hRγ_ne, hRδ_ne, hk3_ne, hD_ne, hD_comm, hD_comm2]
    linear_combination
      (δ * C.curv 0 s * C.frame s 0 m +
          (δ * C.curv 1 s - C.curv 2 s) * C.frame s 2 m) * C.curv 2 s * hRγ_sq +
        Rδ ^ 2 * C.curv 2 s ^ 2 * (γ * C.frame s 0 m + C.frame s 2 m) * hε_sq +
        ((γ ^ 2 + 1) * C.curv 0 s * C.curv 1 s -
            γ * (C.curv 0 s ^ 2 + C.curv 1 s ^ 2 - C.curv 2 s ^ 2)) *
          (C.frame s 0 m + γ * C.frame s 2 m) * hε_sq +
        C.curv 2 s ^ 2 * (γ * C.frame s 0 m + C.frame s 2 m) * hRδ_sq +
        ((γ ^ 2 - 1) * (C.curv 0 s * C.frame s 0 m + C.curv 1 s * C.frame s 2 m) +
          (γ * C.frame s 0 m + C.frame s 2 m) *
            (δ * C.curv 2 s - γ * C.curv 0 s + C.curv 1 s)) * hiii
  · dsimp only [Fin.reduceFinMk, nonParallelRawFrame]
    refine ((hd0.add (hd2.const_smul γ)).const_smul (ε / Rγ)).congr_deriv ?_
    rw [frenetDerivVec_e42_two]; dsimp only [nonParallelRawFrame, nonParallelRawCurv]
    ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hRγ_ne, hRδ_ne, hk3_ne, hD_ne, hD_comm, hD_comm2]
    linear_combination
      ε * ((-C.curv 0 s + γ * C.curv 1 s) * C.frame s 1 m +
          γ * C.curv 2 s * C.frame s 3 m) * C.curv 2 s * hRδ_sq +
        ε * C.curv 0 s * C.curv 2 s * (C.frame s 1 m + δ * C.frame s 3 m) * hRγ_sq +
        ε * ((δ * (γ * C.curv 1 s - C.curv 0 s) + γ * C.curv 2 s) * C.frame s 1 m +
          (γ * C.curv 1 s - C.curv 0 s + γ * δ * C.curv 2 s) * C.frame s 3 m) * hiii
  · dsimp only [Fin.reduceFinMk, nonParallelRawFrame]
    refine ((hd1.add (hd3.const_smul δ)).const_smul (1 / Rδ)).congr_deriv ?_
    rw [frenetDerivVec_e42_three]; dsimp only [nonParallelRawFrame, nonParallelRawCurv]
    ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hRγ_ne, hRδ_ne, hD_ne, hD_comm, hD_comm2]
    linear_combination -C.curv 0 s * (C.frame s 0 m + γ * C.frame s 2 m) * hε_sq -
      C.frame s 2 m * hiii

/-- Sufficiency of the non-parallel hyperbolic branch: if there exist constants
$\alpha, \beta, \gamma, \delta \in \mathbb{R}$ with $1 < |\gamma|$, $1 < |\delta|$, and
`OneThreeCurvatureRelations C α β γ δ`, then $C$ is a non-parallel timelike $(1,3)$-Bertrand curve
in $\mathbb{E}_2^4$. -/
theorem isNonParallelOneThreeBertrandCurve_of_relations
    {C : SpecialTimelikeFrenetCurve42} {α β γ δ : ℝ}
    (hγ : 1 < |γ|) (hδ : 1 < |δ|) (hRel : OneThreeCurvatureRelations C α β γ δ) :
    IsNonParallelOneThreeBertrandCurve C := by
  rcases hRel with ⟨h_i, h_ii, h_iii, h_iv⟩
  have hγ_pos : 0 < γ ^ 2 - 1 := by
    have : (1 : ℝ) ^ 2 < γ ^ 2 := sq_lt_sq.mpr (by rwa [abs_one])
    linarith
  have hδ_pos : 0 < δ ^ 2 - 1 := by
    have : (1 : ℝ) ^ 2 < δ ^ 2 := sq_lt_sq.mpr (by rwa [abs_one])
    linarith
  let Rγ : ℝ := Real.sqrt (γ ^ 2 - 1)
  let Rδ : ℝ := Real.sqrt (δ ^ 2 - 1)
  have hRγ_pos : 0 < Rγ := Real.sqrt_pos.mpr hγ_pos
  have hRδ_pos : 0 < Rδ := Real.sqrt_pos.mpr hδ_pos
  have hRγ_ne : Rγ ≠ 0 := hRγ_pos.ne'
  have hRδ_ne : Rδ ≠ 0 := hRδ_pos.ne'
  have hRγ_sq : Rγ ^ 2 = γ ^ 2 - 1 := Real.sq_sqrt hγ_pos.le
  have hRδ_sq : Rδ ^ 2 = δ ^ 2 - 1 := Real.sq_sqrt hδ_pos.le
  have hD_cont : ContinuousOn (fun s ↦ α * C.curv 1 s - β * C.curv 2 s) C.domain :=
    (continuousOn_const.mul (C.contDiffOn_curv 1).continuousOn).sub
      (continuousOn_const.mul (C.contDiffOn_curv 2).continuousOn)
  obtain ⟨ε, hε_sq, hεD_pos⟩ :
      ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∀ s ∈ C.domain, 0 < ε * (α * C.curv 1 s - β * C.curv 2 s) := by
    rcases pos_or_neg_of_continuousOn_ne_zero C.isPreconnected_domain hD_cont h_i with hpos | hneg
    · exact ⟨1, by norm_num, fun s hs ↦ by simpa using hpos s hs⟩
    · exact ⟨-1, by norm_num, fun s hs ↦ by linarith [hneg s hs]⟩
  have hε_ne : ε ≠ 0 := fun h0 ↦ by rw [h0] at hε_sq; norm_num at hε_sq
  let σ : ℝ → ℝ := fun s ↦ ε * Rγ * (α * C.curv 1 s - β * C.curv 2 s)
  have hσ_pos : ∀ s ∈ C.domain, 0 < σ s := fun s hs ↦ by
    have : σ s = Rγ * (ε * (α * C.curv 1 s - β * C.curv 2 s)) := by dsimp [σ]; ring
    rw [this]; exact mul_pos hRγ_pos (hεD_pos s hs)
  have hσ_cd : ContDiffOn ℝ ∞ σ C.domain :=
    contDiffOn_const.mul
      ((contDiffOn_const.mul (C.contDiffOn_curv 1)).sub
        (contDiffOn_const.mul (C.contDiffOn_curv 2)))
  obtain ⟨s₀, hs₀⟩ := C.nonempty_domain
  let φ : ℝ → ℝ := arcLengthFrom s₀ σ
  obtain ⟨hφ_deriv, hφ_cd⟩ :=
    hasDerivAt_and_contDiffOn_arcLengthFrom C.isOpen_domain C.isPreconnected_domain hs₀ hσ_cd
  have hφ_deriv_pos : ∀ s ∈ C.domain, 0 < deriv φ s := fun s hs ↦ by
    rw [(hφ_deriv s hs).deriv]; exact hσ_pos s hs
  let ψ : ℝ → ℝ := Function.invFunOn φ C.domain
  obtain ⟨hLbar_open, hLbar_pre, hLbar_ne, _, hψ_cd, hleft_raw, hright, hψ_deriv⟩ :=
    smooth_reparam_inverse C.isOpen_domain C.isPreconnected_domain C.nonempty_domain hφ_cd
      hφ_deriv_pos
  have hleft : ∀ s ∈ C.domain, ψ (φ s) = s := hleft_raw
  let cbar_raw : ℝ → Fin 4 → ℝ := fun s ↦ C.curve s + α • C.frame s 1 + β • C.frame s 3
  have hcbar_cd : ContDiffOn ℝ ∞ cbar_raw C.domain :=
    (C.contDiffOn_curve.add ((contDiffOn_const (c := α)).smul (C.contDiffOn_frame 1))).add
      ((contDiffOn_const (c := β)).smul (C.contDiffOn_frame 3))
  have hebar_cd : ∀ i : Fin 4,
      ContDiffOn ℝ ∞ (fun s ↦ nonParallelRawFrame C ε Rγ Rδ γ δ s i) C.domain := by
    intro i; fin_cases i
    · exact (contDiffOn_const (c := ε / Rγ)).smul
        (((contDiffOn_const (c := γ)).smul (C.contDiffOn_frame 0)).add (C.contDiffOn_frame 2))
    · exact (contDiffOn_const (c := 1 / Rδ)).smul
        (((contDiffOn_const (c := δ)).smul (C.contDiffOn_frame 1)).add (C.contDiffOn_frame 3))
    · exact (contDiffOn_const (c := ε / Rγ)).smul
        ((C.contDiffOn_frame 0).add ((contDiffOn_const (c := γ)).smul (C.contDiffOn_frame 2)))
    · exact (contDiffOn_const (c := 1 / Rδ)).smul
        ((C.contDiffOn_frame 1).add ((contDiffOn_const (c := δ)).smul (C.contDiffOn_frame 3)))
  have hD_cd : ContDiffOn ℝ ∞ (fun s ↦ α * C.curv 1 s - β * C.curv 2 s) C.domain :=
    (contDiffOn_const.mul (C.contDiffOn_curv 1)).sub (contDiffOn_const.mul (C.contDiffOn_curv 2))
  have hkbar_cd : ∀ j : Fin 3,
      ContDiffOn ℝ ∞ (nonParallelRawCurv C α β γ Rγ Rδ j) C.domain := by
    intro j; fin_cases j
    · exact (contDiffOn_const.mul (C.contDiffOn_curv 2)).neg.div
        (contDiffOn_const.mul hD_cd)
        fun s hs ↦ mul_ne_zero (pow_ne_zero 2 hRγ_ne) (h_i s hs)
    · have hnum_cd : ContDiffOn ℝ ∞
          (fun s ↦ -((γ ^ 2 + 1) * C.curv 0 s * C.curv 1 s -
            γ * (C.curv 0 s ^ 2 + C.curv 1 s ^ 2 - C.curv 2 s ^ 2))) C.domain :=
        (((contDiffOn_const.mul (C.contDiffOn_curv 0)).mul (C.contDiffOn_curv 1)).sub
          (contDiffOn_const.mul
            ((((C.contDiffOn_curv 0).pow 2).add ((C.contDiffOn_curv 1).pow 2)).sub
              ((C.contDiffOn_curv 2).pow 2)))).neg
      exact hnum_cd.div
        ((contDiffOn_const.mul (C.contDiffOn_curv 2)).mul hD_cd)
        fun s hs ↦ mul_ne_zero
          (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hRγ_ne) hRδ_ne) (C.curv_ne_zero s hs 2))
          (h_i s hs)
    · exact (C.contDiffOn_curv 0).neg.div
        (contDiffOn_const.mul hD_cd)
        fun s hs ↦ mul_ne_zero hRδ_ne (h_i s hs)
  let Cbar : SpecialTimelikeFrenetCurve42 :=
    { domain := φ '' C.domain
      curve := cbar_raw ∘ ψ
      frame := fun u i ↦ (nonParallelRawFrame C ε Rγ Rδ γ δ · i) (ψ u)
      frameSign := semiEuclideanSign 4 2
      curv := fun j u ↦ nonParallelRawCurv C α β γ Rγ Rδ j (ψ u)
      frameSign_eq := rfl
      isOpen_domain := hLbar_open
      isPreconnected_domain := hLbar_pre
      nonempty_domain := hLbar_ne
      contDiffOn_curve := hcbar_cd.comp hψ_cd fun u hu ↦ (hright u hu).1
      contDiffOn_frame := fun i ↦ (hebar_cd i).comp hψ_cd fun u hu ↦ (hright u hu).1
      contDiffOn_curv := fun j ↦ (hkbar_cd j).comp hψ_cd fun u hu ↦ (hright u hu).1
      isPseudoOrthonormalFrame := fun u hu ↦
        isPseudoOrthonormal_nonParallelRawFrame C (hright u hu).1 hRγ_ne hRδ_ne hRγ_sq hRδ_sq hε_sq
      hasDerivAt_curve := by
        rintro _ ⟨s, hs, rfl⟩
        have hψ_s : HasDerivAt ψ (σ s)⁻¹ (φ s) := by
          simpa [(hφ_deriv s hs).deriv] using hψ_deriv s hs
        have hd1 := C.hasDerivAt_frame s hs 1
        have hd3 := C.hasDerivAt_frame s hs 3
        rw [C.frameSign_eq, frenetDerivVec_e42_one] at hd1
        rw [C.frameSign_eq, frenetDerivVec_e42_three] at hd3
        have hraw_d : HasDerivAt cbar_raw
            ((α * C.curv 1 s - β * C.curv 2 s) • (γ • C.frame s 0 + C.frame s 2)) s := by
          refine (((C.hasDerivAt_curve s hs).add (hd1.const_smul α)).add
            (hd3.const_smul β)).congr_deriv ?_
          have hii_s := h_ii s hs
          ext m
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linear_combination -C.frame s 0 m * hii_s
        have hraw_ψ : HasDerivAt cbar_raw
            ((α * C.curv 1 s - β * C.curv 2 s) • (γ • C.frame s 0 + C.frame s 2)) (ψ (φ s)) := by
          rwa [hleft s hs]
        refine (hraw_ψ.scomp (φ s) hψ_s).congr_deriv ?_
        change (σ s)⁻¹ • (α * C.curv 1 s - β * C.curv 2 s) • (γ • C.frame s 0 + C.frame s 2) =
          nonParallelRawFrame C ε Rγ Rδ γ δ (ψ (φ s)) 0
        rw [hleft s hs]
        dsimp only [nonParallelRawFrame, σ]
        have hDs := h_i s hs
        ext m
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hε_ne, hRγ_ne, hDs]
        linear_combination -(C.frame s 0 m * γ + C.frame s 2 m) * hε_sq
      hasDerivAt_frame := by
        rintro _ ⟨s, hs, rfl⟩ i
        have hψ_s : HasDerivAt ψ (σ s)⁻¹ (φ s) := by
          simpa [(hφ_deriv s hs).deriv] using hψ_deriv s hs
        have hf_ψ : HasDerivAt (fun τ ↦ nonParallelRawFrame C ε Rγ Rδ γ δ τ i)
            (σ s • frenetDerivVec (semiEuclideanSign 4 2) (nonParallelRawFrame C ε Rγ Rδ γ δ s)
              (fun j ↦ nonParallelRawCurv C α β γ Rγ Rδ j s) i) (ψ (φ s)) := by
          rw [hleft s hs]
          exact hasDerivAt_nonParallelRawFrame C hs (h_i s hs) (h_iii s hs)
            hRγ_ne hRδ_ne hRγ_sq hRδ_sq hε_sq i
        refine (hf_ψ.scomp (φ s) hψ_s).congr_deriv ?_
        change (σ s)⁻¹ • σ s •
            frenetDerivVec (semiEuclideanSign 4 2) (nonParallelRawFrame C ε Rγ Rδ γ δ s)
              (fun j ↦ nonParallelRawCurv C α β γ Rγ Rδ j s) i =
          frenetDerivVec (semiEuclideanSign 4 2) (nonParallelRawFrame C ε Rγ Rδ γ δ (ψ (φ s)))
            (fun j ↦ nonParallelRawCurv C α β γ Rγ Rδ j (ψ (φ s))) i
        rw [hleft s hs, smul_smul, inv_mul_cancel₀ (hσ_pos s hs).ne', one_smul]
      curv_ne_zero := by
        rintro _ ⟨s, hs, rfl⟩ j
        rw [hleft s hs]
        have hDs := h_i s hs
        have hk3_ne := C.curv_ne_zero s hs 2
        fin_cases j
        · exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hRδ_ne hk3_ne))
            (mul_ne_zero (pow_ne_zero 2 hRγ_ne) hDs)
        · exact div_ne_zero (neg_ne_zero.mpr (h_iv s hs))
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hRγ_ne) hRδ_ne) hk3_ne) hDs)
        · exact div_ne_zero (neg_ne_zero.mpr (C.curv_ne_zero s hs 0))
            (mul_ne_zero hRδ_ne hDs) }
  refine ⟨Cbar, φ, ⟨mapsTo_image φ C.domain, hφ_cd, fun s hs ↦ (hφ_deriv_pos s hs).ne', ?_, ?_⟩,
    ?_⟩
  · refine ⟨s₀, hs₀, ?_⟩
    have hc_eq : Cbar.curve (φ s₀) = C.curve s₀ + α • C.frame s₀ 1 + β • C.frame s₀ 3 := by
      change cbar_raw (ψ (φ s₀)) = _; rw [hleft s₀ hs₀]
    rw [hc_eq]
    intro heq
    have hdiff0 : α • C.frame s₀ 1 + β • C.frame s₀ 3 = 0 := by
      have := congr_arg (fun v ↦ v - C.curve s₀) heq
      simpa [add_assoc] using this
    have hp1 := congr_arg (fun w ↦ semiEuclideanInner 4 2 w (C.frame s₀ 1)) hdiff0
    have hp3 := congr_arg (fun w ↦ semiEuclideanInner 4 2 w (C.frame s₀ 3)) hdiff0
    simp only [semiEuclideanInner_add_left, semiEuclideanInner_smul_left,
      semiEuclideanInner_zero_left, C.semiEuclideanInner_frame hs₀, C.frameSign_eq,
      Fin.reduceEq, ↓reduceIte, semiEuclideanSign_4_2_one, semiEuclideanSign_4_2_three] at hp1 hp3
    have hα0 : α = 0 := by linarith
    have hβ0 : β = 0 := by linarith
    exact h_i s₀ hs₀ (by rw [hα0, hβ0]; ring)
  · intro s hs
    apply AffineSubspace.ext_of_direction_eq
    · rw [direction_oneThreeNormalPlane, direction_oneThreeNormalPlane]
      have hf1 : Cbar.frame (φ s) 1 = (1 / Rδ) • (δ • C.frame s 1 + C.frame s 3) := by
        change nonParallelRawFrame C ε Rγ Rδ γ δ (ψ (φ s)) 1 = _
        rw [hleft s hs]; rfl
      have hf3 : Cbar.frame (φ s) 3 = (1 / Rδ) • (C.frame s 1 + δ • C.frame s 3) := by
        change nonParallelRawFrame C ε Rγ Rδ γ δ (ψ (φ s)) 3 = _
        rw [hleft s hs]; rfl
      rw [hf1, hf3]
      let w₁ := (1 / Rδ) • (δ • C.frame s 1 + C.frame s 3)
      let w₃ := (1 / Rδ) • (C.frame s 1 + δ • C.frame s 3)
      change Submodule.span ℝ {C.frame s 1, C.frame s 3} = Submodule.span ℝ {w₁, w₃}
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro v (rfl | rfl)
        · have hv : C.frame s 1 = (δ / Rδ) • w₁ + (-(1 / Rδ)) • w₃ := by
            dsimp only [w₁, w₃]
            ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [hRδ_ne]; linear_combination C.frame s 1 m * hRδ_sq
          rw [hv]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        · have hv : C.frame s 3 = (-(1 / Rδ)) • w₁ + (δ / Rδ) • w₃ := by
            dsimp only [w₁, w₃]
            ext m; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [hRδ_ne]; linear_combination C.frame s 3 m * hRδ_sq
          rw [hv]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
            (Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      · rw [Submodule.span_le]
        rintro v (rfl | rfl)
        · exact Submodule.smul_mem _ _
            (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
              (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
        · exact Submodule.smul_mem _ _
            (Submodule.add_mem _
              (Submodule.subset_span (Set.mem_insert _ _))
              (Submodule.smul_mem _ _
                (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    · refine ⟨Cbar.curve (φ s), SetLike.mem_coe.mpr ?_,
        SetLike.mem_coe.mpr (curve_mem_oneThreeNormalPlane Cbar (φ s))⟩
      rw [mem_oneThreeNormalPlane_iff]
      refine ⟨α, β, ?_⟩
      have hc_eq : Cbar.curve (φ s) = C.curve s + α • C.frame s 1 + β • C.frame s 3 := by
        change cbar_raw (ψ (φ s)) = _; rw [hleft s hs]
      rw [hc_eq]; abel
  · intro s hs hmem
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.mp hmem
    have hf0 : Cbar.frame (φ s) 0 = (ε / Rγ) • (γ • C.frame s 0 + C.frame s 2) := by
      change nonParallelRawFrame C ε Rγ Rδ γ δ (ψ (φ s)) 0 = _
      rw [hleft s hs]; rfl
    rw [hf0] at hμ
    have hp2 := congr_arg (fun w ↦ semiEuclideanInner 4 2 w (C.frame s 2)) hμ
    simp only [semiEuclideanInner_add_left, semiEuclideanInner_smul_left,
      C.semiEuclideanInner_frame hs, C.frameSign_eq, Fin.reduceEq, ↓reduceIte,
      semiEuclideanSign_4_2_two] at hp2
    exact div_ne_zero hε_ne hRγ_ne (by linarith)

/-- Sharp characterization of non-parallel timelike $(1,3)$-Bertrand curves in $\mathbb{E}_2^4$:
$C$ admits a timelike $(1,3)$-Bertrand mate with non-parallel tangents if and only if there exist
real constants $\alpha, \beta, \gamma, \delta$ with $1 < |\gamma|$, $1 < |\delta|$, and
`OneThreeCurvatureRelations C α β γ δ`. -/
theorem isNonParallelOneThreeBertrandCurve_iff (C : SpecialTimelikeFrenetCurve42) :
    IsNonParallelOneThreeBertrandCurve C ↔
      ∃ α β γ δ : ℝ, 1 < |γ| ∧ 1 < |δ| ∧ OneThreeCurvatureRelations C α β γ δ :=
  ⟨fun ⟨_, _, hNP⟩ ↦ exists_relations_of_isNonParallelOneThreeBertrandMateWith hNP,
    fun ⟨_, _, _, _, hγ, hδ, hRel⟩ ↦ isNonParallelOneThreeBertrandCurve_of_relations hγ hδ hRel⟩

/-- Complete two-branch characterization of timelike $(1,3)$-Bertrand curves in $\mathbb{E}_2^4$:
$C$ is a timelike $(1,3)$-Bertrand curve if and only if either the parallel-offset curvature
conditions or the non-parallel hyperbolic curvature conditions hold on $L$. -/
theorem isOneThreeBertrandCurve_iff (C : SpecialTimelikeFrenetCurve42) :
    IsOneThreeBertrandCurve C ↔
      (∃ α β : ℝ, α ≠ 0 ∧ β ≠ 0 ∧
        (∀ s ∈ C.domain, α * C.curv 1 s - β * C.curv 2 s = 0) ∧
        (∀ s ∈ C.domain, 1 + α * C.curv 0 s ≠ 0)) ∨
      (∃ α β γ δ : ℝ, 1 < |γ| ∧ 1 < |δ| ∧ OneThreeCurvatureRelations C α β γ δ) := by
  refine ⟨branches_of_isOneThreeBertrandCurve, ?_⟩
  rintro (⟨α, β, hα, _, hrel, h1α⟩ | ⟨α, β, γ, δ, hγ, hδ, hRel⟩)
  · exact isOneThreeBertrandCurve_of_parallel_branch hα hrel h1α
  · exact (isNonParallelOneThreeBertrandCurve_of_relations hγ hδ hRel).isOneThreeBertrandCurve

end Sufficiency

/-! ### 4. Intended-Domain Non-Vacuity Witnesses and Sharpness Counterexamples -/

section ExamplesAndCounterexamples

/-- The explicit closed-form trigonometric helix `timelikeHelix42` in $\mathbb{E}_2^4$
($k_1 = 4$, $k_2 = \frac{35}{16}$, $k_3 = \frac{27}{16}$) is a non-parallel timelike
$(1,3)$-Bertrand curve (realizing $\alpha = \frac{8}{3}$, $\beta = 0$, $\gamma = 2$,
$\delta = -\frac{31}{9}$). -/
theorem isNonParallelOneThreeBertrandCurve_timelikeHelix42 :
    IsNonParallelOneThreeBertrandCurve timelikeHelix42 := by
  rw [isNonParallelOneThreeBertrandCurve_iff]
  refine ⟨8 / 3, 0, 2, -(31 / 9 : ℝ), by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩ <;>
    · intro s _; simp only [timelikeHelix42_curv_zero, timelikeHelix42_curv_one,
        timelikeHelix42_curv_two]; norm_num

/-- `timelikeHelix42` in $\mathbb{E}_2^4$ is a genuine timelike $(1,3)$-Bertrand curve yet admits
no classical Bertrand mate, illustrating the obstruction of Section 3 alongside the $(1,3)$-normal
plane generalization of Section 4 on a single closed-form curve. -/
theorem timelikeHelix42_isOneThreeBertrand_and_not_bertrand :
    IsOneThreeBertrandCurve timelikeHelix42 ∧ ¬ IsTimelikeBertrandCurve42 timelikeHelix42 :=
  ⟨isNonParallelOneThreeBertrandCurve_timelikeHelix42.isOneThreeBertrandCurve,
    not_isTimelikeBertrandCurve42 timelikeHelix42⟩

private noncomputable def affineSinCurve42 (a₂ b₂ a₃ b₃ : ℝ)
    (h₂ : ∀ s : ℝ, a₂ + b₂ * (3 + Real.sin s) ≠ 0)
    (h₃ : ∀ s : ℝ, a₃ + b₃ * (3 + Real.sin s) ≠ 0) :
    SpecialTimelikeFrenetCurve42 :=
  specialTimelikeFrenetCurve42OfCurvatures
    (![fun s ↦ 3 + Real.sin s,
      fun s ↦ a₂ + b₂ * (3 + Real.sin s),
      fun s ↦ a₃ + b₃ * (3 + Real.sin s)])
    (by
      intro j; fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] <;>
        fun_prop)
    (by
      intro s j
      fin_cases j
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; linarith [Real.neg_one_le_sin s]
      · exact h₂ s
      · exact h₃ s)

@[simp]
private theorem affineSinCurve42_curv_zero (a₂ b₂ a₃ b₃ : ℝ)
    (h₂ : ∀ s : ℝ, a₂ + b₂ * (3 + Real.sin s) ≠ 0)
    (h₃ : ∀ s : ℝ, a₃ + b₃ * (3 + Real.sin s) ≠ 0) (s : ℝ) :
    (affineSinCurve42 a₂ b₂ a₃ b₃ h₂ h₃).curv 0 s = 3 + Real.sin s := rfl

@[simp]
private theorem affineSinCurve42_curv_one (a₂ b₂ a₃ b₃ : ℝ)
    (h₂ : ∀ s : ℝ, a₂ + b₂ * (3 + Real.sin s) ≠ 0)
    (h₃ : ∀ s : ℝ, a₃ + b₃ * (3 + Real.sin s) ≠ 0) (s : ℝ) :
    (affineSinCurve42 a₂ b₂ a₃ b₃ h₂ h₃).curv 1 s = a₂ + b₂ * (3 + Real.sin s) := rfl

@[simp]
private theorem affineSinCurve42_curv_two (a₂ b₂ a₃ b₃ : ℝ)
    (h₂ : ∀ s : ℝ, a₂ + b₂ * (3 + Real.sin s) ≠ 0)
    (h₃ : ∀ s : ℝ, a₃ + b₃ * (3 + Real.sin s) ≠ 0) (s : ℝ) :
    (affineSinCurve42 a₂ b₂ a₃ b₃ h₂ h₃).curv 2 s = a₃ + b₃ * (3 + Real.sin s) := rfl

private theorem eq_zero_of_affine_sin_eq_zero {c₀ c₁ : ℝ}
    (h : ∀ s : ℝ, c₀ + c₁ * (3 + Real.sin s) = 0) : c₀ = 0 ∧ c₁ = 0 := by
  have h0 := h 0; have hpi := h (Real.pi / 2)
  rw [Real.sin_zero] at h0; rw [Real.sin_pi_div_two] at hpi
  exact ⟨by linarith, by linarith⟩

private theorem oneThreeCurvatureRelations_affineSinCurve42
    {a₂ b₂ a₃ b₃ α β γ δ : ℝ}
    (h₂ : ∀ s : ℝ, a₂ + b₂ * (3 + Real.sin s) ≠ 0)
    (h₃ : ∀ s : ℝ, a₃ + b₃ * (3 + Real.sin s) ≠ 0)
    (hi : ∀ x : ℝ, 2 ≤ x → α * (a₂ + b₂ * x) - β * (a₃ + b₃ * x) ≠ 0)
    (hii : ∀ x : ℝ, γ * (α * (a₂ + b₂ * x) - β * (a₃ + b₃ * x)) - α * x = 1)
    (hiii : ∀ x : ℝ, δ * (a₃ + b₃ * x) = -γ * x + (a₂ + b₂ * x))
    (hiv : ∀ x : ℝ, 2 ≤ x →
      (γ ^ 2 + 1) * x * (a₂ + b₂ * x) - γ * (x ^ 2 + (a₂ + b₂ * x) ^ 2 - (a₃ + b₃ * x) ^ 2) ≠ 0) :
    OneThreeCurvatureRelations (affineSinCurve42 a₂ b₂ a₃ b₃ h₂ h₃) α β γ δ := by
  refine ⟨fun s _ ↦ ?_, fun s _ ↦ ?_, fun s _ ↦ ?_, fun s _ ↦ ?_⟩
  · simp only [affineSinCurve42_curv_one, affineSinCurve42_curv_two]
    exact hi _ (by linarith [Real.neg_one_le_sin s])
  · simp only [affineSinCurve42_curv_zero, affineSinCurve42_curv_one, affineSinCurve42_curv_two]
    exact hii _
  · simp only [affineSinCurve42_curv_zero, affineSinCurve42_curv_one, affineSinCurve42_curv_two]
    exact hiii _
  · simp only [affineSinCurve42_curv_zero, affineSinCurve42_curv_one, affineSinCurve42_curv_two]
    exact hiv _ (by linarith [Real.neg_one_le_sin s])

/-- Global non-constant-curvature witness on $\mathbb{R}$ for `IsNonParallelOneThreeBertrandCurve`
($k_1(s) = 3 + \sin s$, $k_2(s) = 2 + 8 k_1(s)$, $k_3(s) = 1 + 3 k_1(s)$, with $\alpha = -1$,
$\beta = -\frac{5}{2}$, $\gamma = 2$, $\delta = 2$). -/
theorem exists_nonconstant_nonParallelOneThreeBertrandCurve :
    ∃ C : SpecialTimelikeFrenetCurve42,
      C.domain = Set.univ ∧ (∃ s₁ s₂ : ℝ, C.curv 0 s₁ ≠ C.curv 0 s₂) ∧
        IsNonParallelOneThreeBertrandCurve C := by
  have h₂ : ∀ s : ℝ, 2 + 8 * (3 + Real.sin s) ≠ 0 := fun s ↦ by linarith [Real.neg_one_le_sin s]
  have h₃ : ∀ s : ℝ, 1 + 3 * (3 + Real.sin s) ≠ 0 := fun s ↦ by linarith [Real.neg_one_le_sin s]
  refine ⟨affineSinCurve42 2 8 1 3 h₂ h₃, rfl, ⟨0, Real.pi / 2, by simp⟩, ?_⟩
  rw [isNonParallelOneThreeBertrandCurve_iff]
  exact ⟨-1, -(5 / 2 : ℝ), 2, 2, by norm_num, by norm_num,
    oneThreeCurvatureRelations_affineSinCurve42 h₂ h₃
      (fun _ hx ↦ by linarith) (fun _ ↦ by ring) (fun _ ↦ by ring) (fun _ hx ↦ by nlinarith)⟩

/-- Necessity counterexample on `IsOneThreeBertrandCurve`: the global $C^\infty$ curve on
$\mathbb{R}$ with $k_1(s) = 3 + \sin s$, $k_2(s) = 2(3 + \sin s)$, $k_3(s) = 3(3 + \sin s)$ is a
genuine timelike $(1,3)$-Bertrand curve (via parallel offset $\alpha = 3, \beta = 2$), yet admits
no constants $\alpha, \beta, \gamma, \delta$ satisfying `OneThreeCurvatureRelations`. -/
theorem counterexample_oneThreeBertrand_necessity :
    ∃ C : SpecialTimelikeFrenetCurve42,
      IsOneThreeBertrandCurve C ∧
        ¬ ∃ α β γ δ : ℝ, OneThreeCurvatureRelations C α β γ δ := by
  have h₂ : ∀ s : ℝ, 0 + 2 * (3 + Real.sin s) ≠ 0 := fun s ↦ by linarith [Real.neg_one_le_sin s]
  have h₃ : ∀ s : ℝ, 0 + 3 * (3 + Real.sin s) ≠ 0 := fun s ↦ by linarith [Real.neg_one_le_sin s]
  refine ⟨affineSinCurve42 0 2 0 3 h₂ h₃, ?_, ?_⟩
  · rw [isOneThreeBertrandCurve_iff]
    refine Or.inl ⟨3, 2, by norm_num, by norm_num, fun s _ ↦ ?_, fun s _ ↦ ?_⟩
    · simp only [affineSinCurve42_curv_one, affineSinCurve42_curv_two]; ring
    · simp only [affineSinCurve42_curv_zero]; linarith [Real.neg_one_le_sin s]
  · rintro ⟨α, β, γ, _, _, h_ii, _, _⟩
    have h0 := h_ii 0 (Set.mem_univ 0)
    have hpi := h_ii (Real.pi / 2) (Set.mem_univ _)
    simp only [affineSinCurve42_curv_zero, affineSinCurve42_curv_one, affineSinCurve42_curv_two,
      Real.sin_zero, Real.sin_pi_div_two] at h0 hpi
    linarith

/-- Sufficiency counterexample for $1 < |\gamma|$: the global $C^\infty$ curve on $\mathbb{R}$ with
$k_1(s) = 3 + \sin s$, $k_2(s) = 2 + \frac{13}{2} k_1(s)$, $k_3(s) = 1 + 3 k_1(s)$ satisfies
`OneThreeCurvatureRelations C 4 6 (1 / 2) 2`, yet is not a timelike $(1,3)$-Bertrand curve because
$|\gamma| = \frac{1}{2} \le 1$. -/
theorem counterexample_oneThreeBertrand_sufficiency_gamma :
    ∃ C : SpecialTimelikeFrenetCurve42,
      (∃ α β γ δ : ℝ, 1 < |δ| ∧ OneThreeCurvatureRelations C α β γ δ) ∧
        ¬ IsOneThreeBertrandCurve C := by
  have h₂ : ∀ s : ℝ, 2 + (13 / 2 : ℝ) * (3 + Real.sin s) ≠ 0 := fun s ↦ by
    linarith [Real.neg_one_le_sin s]
  have h₃ : ∀ s : ℝ, 1 + 3 * (3 + Real.sin s) ≠ 0 := fun s ↦ by linarith [Real.neg_one_le_sin s]
  refine ⟨affineSinCurve42 2 (13 / 2) 1 3 h₂ h₃,
    ⟨4, 6, 1 / 2, 2, by norm_num,
      oneThreeCurvatureRelations_affineSinCurve42 h₂ h₃
        (fun _ hx ↦ by linarith) (fun _ ↦ by ring) (fun _ ↦ by ring) (fun _ hx ↦ by nlinarith)⟩,
    ?_⟩
  rw [isOneThreeBertrandCurve_iff]
  rintro (⟨α, β, hα, _, hrel, _⟩ | ⟨α, β, γ, δ, hγ, _, _, _, h_iii, _⟩)
  · have hlin : ∀ s : ℝ, (2 * α - β) + ((13 / 2 : ℝ) * α - 3 * β) * (3 + Real.sin s) = 0 := by
      intro s; have hs := hrel s (Set.mem_univ s)
      simp only [affineSinCurve42_curv_one, affineSinCurve42_curv_two] at hs; linarith
    obtain ⟨h1, h2⟩ := eq_zero_of_affine_sin_eq_zero hlin
    exact hα (by linarith)
  · have hlin : ∀ s : ℝ, (δ - 2) + (3 * δ + γ - 13 / 2) * (3 + Real.sin s) = 0 := by
      intro s; have hs := h_iii s (Set.mem_univ s)
      simp only [affineSinCurve42_curv_zero, affineSinCurve42_curv_one,
        affineSinCurve42_curv_two] at hs; linarith
    obtain ⟨h1, h2⟩ := eq_zero_of_affine_sin_eq_zero hlin
    have hγ_eq : γ = 1 / 2 := by linarith
    rw [hγ_eq] at hγ; norm_num at hγ

/-- Sufficiency counterexample for $1 < |\delta|$: the global $C^\infty$ curve on $\mathbb{R}$ with
$k_1(s) = 3 + \sin s$, $k_2(s) = \frac{1}{2} + \frac{7}{2} k_1(s)$, $k_3(s) = 1 + 3 k_1(s)$
satisfies `OneThreeCurvatureRelations C (-1) (-1) 2 (1 / 2)`, yet is not a timelike
$(1,3)$-Bertrand curve because $|\delta| = \frac{1}{2} \le 1$. -/
theorem counterexample_oneThreeBertrand_sufficiency_delta :
    ∃ C : SpecialTimelikeFrenetCurve42,
      (∃ α β γ δ : ℝ, 1 < |γ| ∧ OneThreeCurvatureRelations C α β γ δ) ∧
        ¬ IsOneThreeBertrandCurve C := by
  have h₂ : ∀ s : ℝ, (1 / 2 : ℝ) + (7 / 2 : ℝ) * (3 + Real.sin s) ≠ 0 := fun s ↦ by
    linarith [Real.neg_one_le_sin s]
  have h₃ : ∀ s : ℝ, 1 + 3 * (3 + Real.sin s) ≠ 0 := fun s ↦ by linarith [Real.neg_one_le_sin s]
  refine ⟨affineSinCurve42 (1 / 2) (7 / 2) 1 3 h₂ h₃,
    ⟨-1, -1, 2, 1 / 2, by norm_num,
      oneThreeCurvatureRelations_affineSinCurve42 h₂ h₃
        (fun _ hx ↦ by linarith) (fun _ ↦ by ring) (fun _ ↦ by ring) (fun _ hx ↦ by nlinarith)⟩,
    ?_⟩
  rw [isOneThreeBertrandCurve_iff]
  rintro (⟨α, β, hα, _, hrel, _⟩ | ⟨α, β, γ, δ, _, hδ, _, _, h_iii, _⟩)
  · have hlin : ∀ s : ℝ,
        ((1 / 2 : ℝ) * α - β) + ((7 / 2 : ℝ) * α - 3 * β) * (3 + Real.sin s) = 0 := by
      intro s; have hs := hrel s (Set.mem_univ s)
      simp only [affineSinCurve42_curv_one, affineSinCurve42_curv_two] at hs; linarith
    obtain ⟨h1, h2⟩ := eq_zero_of_affine_sin_eq_zero hlin
    exact hα (by linarith)
  · have hlin : ∀ s : ℝ, (δ - 1 / 2) + (3 * δ + γ - 7 / 2) * (3 + Real.sin s) = 0 := by
      intro s; have hs := h_iii s (Set.mem_univ s)
      simp only [affineSinCurve42_curv_zero, affineSinCurve42_curv_one,
        affineSinCurve42_curv_two] at hs; linarith
    obtain ⟨h1, _⟩ := eq_zero_of_affine_sin_eq_zero hlin
    have hδ_eq : δ = 1 / 2 := by linarith
    rw [hδ_eq] at hδ; norm_num at hδ

end ExamplesAndCounterexamples

end Papers.arxiv_1003_1220
