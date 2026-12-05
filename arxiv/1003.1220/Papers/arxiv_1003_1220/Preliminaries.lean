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

public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import PaperLib.Geometry.PseudoRiemannian.ParallelFrame
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semi-Euclidean Spaces, Causal Geometry, and Special Frenet Curves (`arXiv:1003.1220v1`, §2)

This module formalizes Section 2 of Soley Ersoy and Murat Tosun,
*Timelike Bertrand Curves in Semi-Euclidean Space* (`arXiv:1003.1220v1`), together with the
smooth arc-length reparametrization inverse-function toolkit and the global $C^\infty$
fundamental existence theorem for special Frenet curves in $\mathbb{E}_\nu^{n+1}$:

1. **Semi-Euclidean metric and causal character**: `semiEuclideanSign`, `semiEuclideanBilin`,
   `semiEuclideanInner` (specializing at `(4, 2)` to $-dx_1^2 - dx_2^2 + dx_3^2 + dx_4^2$),
   `semiEuclideanNorm`, causal vector and curve predicates (`IsSpacelikeVec`, `IsTimelikeVec`,
   `IsLightlikeVec`, `IsUnitVec`, `AreOrthogonal`, `IsArcLengthTimelikeOn`), and exhaustive
   causal trichotomy (`causal_trichotomy`).
2. **Unified tridiagonal Frenet calculus and special Frenet curves**: `frenetMatrix`,
   `frenetDerivVec`, metric skew-symmetry, exact entrywise verification of Equation (2.1)
   in $\mathbb{E}_2^4$, `SpecialFrenetCurve`, and the ambient-signature specializations
   `SpecialTimelikePlanarCurve` ($\mathbb{E}_1^2$), `SpecialTimelikeFrenetCurve31`
   ($\mathbb{E}_1^3$), and `SpecialTimelikeFrenetCurve42` ($\mathbb{E}_2^4$).
3. **Smooth positive-speed arc-length reparametrization**: `StrictMonoOn`, open preconnected
   image, and $C^\infty$ inverse diffeomorphism on open intervals via the Inverse Function
   Theorem (`ContDiffAt.to_localInverse`).
4. **Global $C^\infty$ fundamental existence theorem and explicit closed-form helices**:
   `specialFrenetCurveOfCurvatures` via `TauCeti.dysonSeries` and `TauCeti.dysonSeriesLeft`, plus
   the explicit trigonometric constant-curvature curve `timelikeHelix42` in $\mathbb{E}_2^4$.

## Main declarations

- `Papers.arxiv_1003_1220.semiEuclideanSign`,
  `Papers.arxiv_1003_1220.semiEuclideanBilin`,
  `Papers.arxiv_1003_1220.semiEuclideanInner`,
  `Papers.arxiv_1003_1220.semiEuclideanNorm`
- `Papers.arxiv_1003_1220.IsSpacelikeVec`, `Papers.arxiv_1003_1220.IsTimelikeVec`,
  `Papers.arxiv_1003_1220.IsLightlikeVec`, `Papers.arxiv_1003_1220.causal_trichotomy`,
  `Papers.arxiv_1003_1220.IsUnitVec`, `Papers.arxiv_1003_1220.AreOrthogonal`,
  `Papers.arxiv_1003_1220.IsArcLengthTimelikeOn`
- `Papers.arxiv_1003_1220.frenetMatrix`, `Papers.arxiv_1003_1220.frenetDerivVec`,
  `Papers.arxiv_1003_1220.frenetDerivVec_e42_zero`,
  `Papers.arxiv_1003_1220.frenetDerivVec_e42_one`,
  `Papers.arxiv_1003_1220.frenetDerivVec_e42_two`,
  `Papers.arxiv_1003_1220.frenetDerivVec_e42_three`
- `Papers.arxiv_1003_1220.SpecialFrenetCurve`,
  `Papers.arxiv_1003_1220.SpecialTimelikePlanarCurve`,
  `Papers.arxiv_1003_1220.SpecialTimelikeFrenetCurve31`,
  `Papers.arxiv_1003_1220.SpecialTimelikeFrenetCurve42`
- `Papers.arxiv_1003_1220.specialFrenetCurveOfCurvatures`,
  `Papers.arxiv_1003_1220.timelikeHelix42`

## Source correspondence

- `main.tex` (`arXiv:1003.1220v1`, Section 2, lines 86--162):
  - Lines 92--118: Semi-Euclidean metric $g = -dx_1^2 - dx_2^2 + dx_3^2 + dx_4^2$, causal
    characters, norm $\|v\| = \sqrt{|g(v, v)|}$, unit vectors, orthogonality, and arc-length
    timelike curves.
  - Lines 119--161, Equation (2.1): Moving Frenet frame $\{\mathbf{t}, \mathbf{n}_1, \mathbf{n}_2,
    \mathbf{n}_3\}$ and Frenet differential equations for a $C^\infty$-special timelike Frenet
    curve in $\mathbb{E}_2^4$ (and $\mathbb{E}_\nu^{n+1}$).
-/

@[expose] public section

open Set intervalIntegral
open scoped BigOperators Matrix Topology ContDiff

namespace Papers.arxiv_1003_1220

/-! ### 1. Semi-Euclidean Metric, Norm, and Causal Classification -/

section MetricAndCausal

/-- Causal sign vector of $\mathbb{E}_\nu^m$: the first `ν` coordinates carry weight `-1` and the
remaining `m - ν` coordinates carry weight `+1`. -/
def semiEuclideanSign (m ν : ℕ) (i : Fin m) : ℝ :=
  if (i : ℕ) < ν then -1 else 1

/-- Definitional unfolding of `Papers.arxiv_1003_1220.semiEuclideanSign`. -/
theorem semiEuclideanSign_def (m ν : ℕ) :
    semiEuclideanSign m ν = fun i : Fin m ↦ if (i : ℕ) < ν then -1 else 1 := rfl

@[simp, grind =]
theorem semiEuclideanSign_apply (m ν : ℕ) (i : Fin m) :
    semiEuclideanSign m ν i = if (i : ℕ) < ν then -1 else 1 := rfl

/-- Every `semiEuclideanSign m ν` is a causal sign vector (`(ε i)^2 = 1`). -/
theorem isCausalSignVec_semiEuclideanSign (m ν : ℕ) :
    PseudoEuclidean.IsCausalSignVec (semiEuclideanSign m ν) := fun i ↦ by
  rw [semiEuclideanSign_apply]; split_ifs <;> norm_num

theorem semiEuclideanSign_4_2_zero : semiEuclideanSign 4 2 0 = -1 := rfl
theorem semiEuclideanSign_4_2_one : semiEuclideanSign 4 2 1 = -1 := rfl
theorem semiEuclideanSign_4_2_two : semiEuclideanSign 4 2 2 = 1 := rfl
theorem semiEuclideanSign_4_2_three : semiEuclideanSign 4 2 3 = 1 := rfl

theorem semiEuclideanSign_3_1_zero : semiEuclideanSign 3 1 0 = -1 := rfl
theorem semiEuclideanSign_3_1_one : semiEuclideanSign 3 1 1 = 1 := rfl
theorem semiEuclideanSign_3_1_two : semiEuclideanSign 3 1 2 = 1 := rfl

theorem semiEuclideanSign_2_1_zero : semiEuclideanSign 2 1 0 = -1 := rfl
theorem semiEuclideanSign_2_1_one : semiEuclideanSign 2 1 1 = 1 := rfl

/-- Standard flat bilinear metric form $g$ on $\mathbb{E}_\nu^m = (\mathbb{R}^m, g)$. -/
def semiEuclideanBilin (m ν : ℕ) : LinearMap.BilinForm ℝ (Fin m → ℝ) :=
  PseudoEuclidean.signedBilinForm (semiEuclideanSign m ν)

/-- Definitional unfolding of `Papers.arxiv_1003_1220.semiEuclideanBilin`. -/
theorem semiEuclideanBilin_def (m ν : ℕ) :
    semiEuclideanBilin m ν = PseudoEuclidean.signedBilinForm (semiEuclideanSign m ν) := rfl

/-- Standard flat semi-Euclidean inner product $g(u, v)$ on $\mathbb{E}_\nu^m$. -/
def semiEuclideanInner (m ν : ℕ) (u v : Fin m → ℝ) : ℝ :=
  PseudoEuclidean.signedInner (semiEuclideanSign m ν) u v

/-- Definitional unfolding of `Papers.arxiv_1003_1220.semiEuclideanInner`. -/
theorem semiEuclideanInner_def (m ν : ℕ) (u v : Fin m → ℝ) :
    semiEuclideanInner m ν u v = PseudoEuclidean.signedInner (semiEuclideanSign m ν) u v := rfl

/-- Coordinate-sum evaluation formula for `Papers.arxiv_1003_1220.semiEuclideanInner`. -/
theorem semiEuclideanInner_apply (m ν : ℕ) (u v : Fin m → ℝ) :
    semiEuclideanInner m ν u v =
      ∑ i : Fin m, (if (i : ℕ) < ν then (-1 : ℝ) else 1) * u i * v i := by
  simp [semiEuclideanInner_def]

/-- Explicit rectangular-coordinate formula $g(u, v) = -u_1 v_1 - u_2 v_2 + u_3 v_3 + u_4 v_4$
in $\mathbb{E}_2^4$. -/
theorem semiEuclideanInner_4_2_apply (u v : Fin 4 → ℝ) :
    semiEuclideanInner 4 2 u v = -u 0 * v 0 - u 1 * v 1 + u 2 * v 2 + u 3 * v 3 := by
  rw [semiEuclideanInner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_four]
  simp only [semiEuclideanSign_4_2_zero, semiEuclideanSign_4_2_one,
    semiEuclideanSign_4_2_two, semiEuclideanSign_4_2_three]
  ring

/-- Explicit rectangular-coordinate formula $g(u, v) = -u_1 v_1 + u_2 v_2 + u_3 v_3$ in
$\mathbb{E}_1^3$. -/
theorem semiEuclideanInner_3_1_apply (u v : Fin 3 → ℝ) :
    semiEuclideanInner 3 1 u v = -u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [semiEuclideanInner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_three]
  simp only [semiEuclideanSign_3_1_zero, semiEuclideanSign_3_1_one, semiEuclideanSign_3_1_two]
  ring

/-- Explicit rectangular-coordinate formula $g(u, v) = -u_1 v_1 + u_2 v_2$ in $\mathbb{E}_1^2$. -/
theorem semiEuclideanInner_2_1_apply (u v : Fin 2 → ℝ) :
    semiEuclideanInner 2 1 u v = -u 0 * v 0 + u 1 * v 1 := by
  rw [semiEuclideanInner_def, PseudoEuclidean.signedInner_apply, Fin.sum_univ_two]
  simp only [semiEuclideanSign_2_1_zero, semiEuclideanSign_2_1_one]
  ring

theorem semiEuclideanInner_comm (m ν : ℕ) (u v : Fin m → ℝ) :
    semiEuclideanInner m ν u v = semiEuclideanInner m ν v u :=
  PseudoEuclidean.signedInner_comm (semiEuclideanSign m ν) u v

@[simp]
theorem semiEuclideanInner_zero_left (m ν : ℕ) (v : Fin m → ℝ) :
    semiEuclideanInner m ν 0 v = 0 :=
  PseudoEuclidean.signedInner_zero_left _ v

@[simp]
theorem semiEuclideanInner_zero_right (m ν : ℕ) (u : Fin m → ℝ) :
    semiEuclideanInner m ν u 0 = 0 :=
  PseudoEuclidean.signedInner_zero_right _ u

theorem semiEuclideanInner_add_left (m ν : ℕ) (u₁ u₂ v : Fin m → ℝ) :
    semiEuclideanInner m ν (u₁ + u₂) v =
      semiEuclideanInner m ν u₁ v + semiEuclideanInner m ν u₂ v :=
  PseudoEuclidean.signedInner_add_left _ u₁ u₂ v

theorem semiEuclideanInner_add_right (m ν : ℕ) (u v₁ v₂ : Fin m → ℝ) :
    semiEuclideanInner m ν u (v₁ + v₂) =
      semiEuclideanInner m ν u v₁ + semiEuclideanInner m ν u v₂ :=
  PseudoEuclidean.signedInner_add_right _ u v₁ v₂

theorem semiEuclideanInner_sub_left (m ν : ℕ) (u₁ u₂ v : Fin m → ℝ) :
    semiEuclideanInner m ν (u₁ - u₂) v =
      semiEuclideanInner m ν u₁ v - semiEuclideanInner m ν u₂ v :=
  PseudoEuclidean.signedInner_sub_left _ u₁ u₂ v

theorem semiEuclideanInner_sub_right (m ν : ℕ) (u v₁ v₂ : Fin m → ℝ) :
    semiEuclideanInner m ν u (v₁ - v₂) =
      semiEuclideanInner m ν u v₁ - semiEuclideanInner m ν u v₂ :=
  PseudoEuclidean.signedInner_sub_right _ u v₁ v₂

theorem semiEuclideanInner_neg_left (m ν : ℕ) (u v : Fin m → ℝ) :
    semiEuclideanInner m ν (-u) v = -semiEuclideanInner m ν u v :=
  PseudoEuclidean.signedInner_neg_left _ u v

theorem semiEuclideanInner_neg_right (m ν : ℕ) (u v : Fin m → ℝ) :
    semiEuclideanInner m ν u (-v) = -semiEuclideanInner m ν u v :=
  PseudoEuclidean.signedInner_neg_right _ u v

theorem semiEuclideanInner_smul_left (m ν : ℕ) (c : ℝ) (u v : Fin m → ℝ) :
    semiEuclideanInner m ν (c • u) v = c * semiEuclideanInner m ν u v :=
  PseudoEuclidean.signedInner_smul_left _ c u v

theorem semiEuclideanInner_smul_right (m ν : ℕ) (c : ℝ) (u v : Fin m → ℝ) :
    semiEuclideanInner m ν u (c • v) = c * semiEuclideanInner m ν u v :=
  PseudoEuclidean.signedInner_smul_right _ c u v

/-- Product rule for differentiating the semi-Euclidean inner product of two curves. -/
theorem hasDerivAt_semiEuclideanInner (m ν : ℕ) {u v : ℝ → Fin m → ℝ} {u' v' : Fin m → ℝ}
    {s : ℝ} (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun τ ↦ semiEuclideanInner m ν (u τ) (v τ))
      (semiEuclideanInner m ν u' (v s) + semiEuclideanInner m ν (u s) v') s :=
  PseudoEuclidean.hasDerivAt_signedInner (semiEuclideanSign m ν) hu hv

/-- Semi-Euclidean norm $\|v\| = \sqrt{|g(v, v)|}$ on $\mathbb{E}_\nu^m$. -/
noncomputable def semiEuclideanNorm (m ν : ℕ) (v : Fin m → ℝ) : ℝ :=
  PseudoEuclidean.signedNorm (semiEuclideanSign m ν) v

/-- Definitional unfolding of `Papers.arxiv_1003_1220.semiEuclideanNorm`. -/
theorem semiEuclideanNorm_def (m ν : ℕ) (v : Fin m → ℝ) :
    semiEuclideanNorm m ν v = PseudoEuclidean.signedNorm (semiEuclideanSign m ν) v := rfl

@[simp, grind =]
theorem semiEuclideanNorm_eq_sqrt_abs (m ν : ℕ) (v : Fin m → ℝ) :
    semiEuclideanNorm m ν v = Real.sqrt |semiEuclideanInner m ν v v| := rfl

theorem semiEuclideanNorm_nonneg (m ν : ℕ) (v : Fin m → ℝ) : 0 ≤ semiEuclideanNorm m ν v :=
  PseudoEuclidean.signedNorm_nonneg _ v

theorem sq_semiEuclideanNorm (m ν : ℕ) (v : Fin m → ℝ) :
    semiEuclideanNorm m ν v ^ 2 = |semiEuclideanInner m ν v v| :=
  PseudoEuclidean.sq_signedNorm _ v

theorem semiEuclideanNorm_smul (m ν : ℕ) (c : ℝ) (v : Fin m → ℝ) :
    semiEuclideanNorm m ν (c • v) = |c| * semiEuclideanNorm m ν v :=
  PseudoEuclidean.signedNorm_smul _ v c

/-- O'Neill's causal convention: `v` in $\mathbb{E}_\nu^m$ is *spacelike* if $g(v, v) > 0$ or
$v = 0$. -/
def IsSpacelikeVec (m ν : ℕ) (v : Fin m → ℝ) : Prop :=
  0 < semiEuclideanInner m ν v v ∨ v = 0

/-- `v` in $\mathbb{E}_\nu^m$ is *timelike* if $g(v, v) < 0$. -/
def IsTimelikeVec (m ν : ℕ) (v : Fin m → ℝ) : Prop :=
  semiEuclideanInner m ν v v < 0

/-- `v` in $\mathbb{E}_\nu^m$ is *null* (*lightlike*) if $g(v, v) = 0$ and $v \ne 0$. -/
def IsLightlikeVec (m ν : ℕ) (v : Fin m → ℝ) : Prop :=
  semiEuclideanInner m ν v v = 0 ∧ v ≠ 0

/-- `v` in $\mathbb{E}_\nu^m$ is a *unit vector* if $g(v, v) = 1$ or $g(v, v) = -1$. -/
def IsUnitVec (m ν : ℕ) (v : Fin m → ℝ) : Prop :=
  semiEuclideanInner m ν v v = 1 ∨ semiEuclideanInner m ν v v = -1

/-- Vectors `u` and `v` in $\mathbb{E}_\nu^m$ are *orthogonal* if $g(u, v) = 0$. -/
def AreOrthogonal (m ν : ℕ) (u v : Fin m → ℝ) : Prop :=
  semiEuclideanInner m ν u v = 0

@[simp, grind =]
theorem isSpacelikeVec_iff {m ν : ℕ} {v : Fin m → ℝ} :
    IsSpacelikeVec m ν v ↔ 0 < semiEuclideanInner m ν v v ∨ v = 0 := Iff.rfl

@[simp, grind =]
theorem isTimelikeVec_iff {m ν : ℕ} {v : Fin m → ℝ} :
    IsTimelikeVec m ν v ↔ semiEuclideanInner m ν v v < 0 := Iff.rfl

@[simp, grind =]
theorem isLightlikeVec_iff {m ν : ℕ} {v : Fin m → ℝ} :
    IsLightlikeVec m ν v ↔ semiEuclideanInner m ν v v = 0 ∧ v ≠ 0 := Iff.rfl

@[simp, grind =]
theorem isUnitVec_iff {m ν : ℕ} {v : Fin m → ℝ} :
    IsUnitVec m ν v ↔ semiEuclideanInner m ν v v = 1 ∨ semiEuclideanInner m ν v v = -1 := Iff.rfl

@[simp, grind =]
theorem areOrthogonal_iff {m ν : ℕ} {u v : Fin m → ℝ} :
    AreOrthogonal m ν u v ↔ semiEuclideanInner m ν u v = 0 := Iff.rfl

/-- Exhaustive causal trichotomy: every vector in $\mathbb{E}_\nu^m$ is spacelike, timelike, or
lightlike. -/
theorem causal_trichotomy (m ν : ℕ) (v : Fin m → ℝ) :
    IsSpacelikeVec m ν v ∨ IsTimelikeVec m ν v ∨ IsLightlikeVec m ν v := by
  rcases lt_trichotomy (semiEuclideanInner m ν v v) 0 with hneg | hzero | hpos
  · exact Or.inr (Or.inl hneg)
  · by_cases hv : v = 0
    · exact Or.inl (Or.inr hv)
    · exact Or.inr (Or.inr ⟨hzero, hv⟩)
  · exact Or.inl (Or.inl hpos)

/-- Characterization of unit vectors by semi-Euclidean norm $\|v\| = 1$. -/
theorem isUnitVec_iff_semiEuclideanNorm_eq_one (m ν : ℕ) (v : Fin m → ℝ) :
    IsUnitVec m ν v ↔ semiEuclideanNorm m ν v = 1 := by
  rw [isUnitVec_iff, semiEuclideanNorm_eq_sqrt_abs]
  constructor
  · rintro (h | h) <;> rw [h] <;> norm_num
  · intro h
    have hsq : |semiEuclideanInner m ν v v| = 1 := by
      have := congr_arg (· ^ 2) h
      simpa [Real.sq_sqrt (abs_nonneg _)] using this
    exact abs_eq (by norm_num) |>.mp hsq

/-- A curve `c : ℝ → E_ν^m` is *spacelike* on `L` if all of its velocity vectors on `L` are
spacelike. -/
def IsSpacelikeCurveOn (m ν : ℕ) (c : ℝ → Fin m → ℝ) (L : Set ℝ) : Prop :=
  ∀ s ∈ L, IsSpacelikeVec m ν (deriv c s)

/-- A curve `c : ℝ → E_ν^m` is *timelike* on `L` if all of its velocity vectors on `L` are
timelike. -/
def IsTimelikeCurveOn (m ν : ℕ) (c : ℝ → Fin m → ℝ) (L : Set ℝ) : Prop :=
  ∀ s ∈ L, IsTimelikeVec m ν (deriv c s)

/-- A curve `c : ℝ → E_ν^m` is *null* (*lightlike*) on `L` if all of its velocity vectors on `L`
are lightlike. -/
def IsLightlikeCurveOn (m ν : ℕ) (c : ℝ → Fin m → ℝ) (L : Set ℝ) : Prop :=
  ∀ s ∈ L, IsLightlikeVec m ν (deriv c s)

/-- A timelike curve `c : ℝ → E_ν^m` is *parametrized by arc-length* on `L` if
$g(c'(s), c'(s)) = -1$ for all $s \in L$. -/
def IsArcLengthTimelikeOn (m ν : ℕ) (c : ℝ → Fin m → ℝ) (L : Set ℝ) : Prop :=
  ∀ s ∈ L, semiEuclideanInner m ν (deriv c s) (deriv c s) = -1

@[simp, grind =]
theorem isArcLengthTimelikeOn_iff {m ν : ℕ} {c : ℝ → Fin m → ℝ} {L : Set ℝ} :
    IsArcLengthTimelikeOn m ν c L ↔
      ∀ s ∈ L, semiEuclideanInner m ν (deriv c s) (deriv c s) = -1 := Iff.rfl

/-- Every arc-length parametrized timelike curve on `L` is timelike on `L`. -/
theorem IsArcLengthTimelikeOn.isTimelikeCurveOn {m ν : ℕ} {c : ℝ → Fin m → ℝ} {L : Set ℝ}
    (hc : IsArcLengthTimelikeOn m ν c L) : IsTimelikeCurveOn m ν c L :=
  fun s hs ↦ by rw [isTimelikeVec_iff, hc s hs]; norm_num

end MetricAndCausal

/-! ### 2. Unified Tridiagonal Frenet Matrix and $C^\infty$-Special Frenet Curves -/

section FrenetCurves

/-- Tridiagonal Frenet coefficient matrix in $(n + 1)$-dimensional semi-Euclidean space for a
moving frame with causal signs `η : Fin (n + 1) → ℝ` and curvatures `k : Fin n → ℝ`.
Entry `(i, j)` equals `η j * k i` when `i + 1 = j`, `-η j * k j` when `j + 1 = i`, and `0`
otherwise. -/
def frenetMatrix {n : ℕ} (η : Fin (n + 1) → ℝ) (k : Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    if h1 : (i : ℕ) + 1 = (j : ℕ) then
      η j * k ⟨(i : ℕ), by omega⟩
    else if h2 : (j : ℕ) + 1 = (i : ℕ) then
      -η j * k ⟨(j : ℕ), by omega⟩
    else 0

@[simp, grind =]
theorem frenetMatrix_apply {n : ℕ} (η : Fin (n + 1) → ℝ) (k : Fin n → ℝ)
    (i j : Fin (n + 1)) :
    frenetMatrix η k i j =
      if h1 : (i : ℕ) + 1 = (j : ℕ) then
        η j * k ⟨(i : ℕ), by omega⟩
      else if h2 : (j : ℕ) + 1 = (i : ℕ) then
        -η j * k ⟨(j : ℕ), by omega⟩
      else 0 := rfl

/-- Metric skew-symmetry $\eta_j M_{ij} + \eta_i M_{ji} = 0$ of `frenetMatrix` for every causal
sign vector `η`. -/
theorem frenetMatrix_metric_skew {n : ℕ} {η : Fin (n + 1) → ℝ}
    (hη : PseudoEuclidean.IsCausalSignVec η) (k : Fin n → ℝ) (i j : Fin (n + 1)) :
    η j * frenetMatrix η k i j + η i * frenetMatrix η k j i = 0 := by
  simp only [frenetMatrix_apply]
  by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
  · have h2 : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
    simp only [h1, h2, ↓reduceDIte]
    have hsqi : η i * η i = 1 := hη.mul_self i
    have hsqj : η j * η j = 1 := hη.mul_self j
    calc
      η j * (η j * k ⟨(i : ℕ), _⟩) + η i * (-η i * k ⟨(i : ℕ), _⟩)
        = (η j * η j - η i * η i) * k ⟨(i : ℕ), _⟩ := by ring
      _ = 0 := by rw [hsqj, hsqi]; ring
  · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
    · simp only [h1, h2, ↓reduceDIte]
      have hsqi : η i * η i = 1 := hη.mul_self i
      have hsqj : η j * η j = 1 := hη.mul_self j
      calc
        η j * (-η j * k ⟨(j : ℕ), _⟩) + η i * (η i * k ⟨(j : ℕ), _⟩)
          = (- (η j * η j) + η i * η i) * k ⟨(j : ℕ), _⟩ := by ring
        _ = 0 := by rw [hsqj, hsqi]; ring
    · simp [h1, h2]

/-- Derivative vector $\sum_j M_{ij} e_j$ prescribed by the semi-Euclidean Frenet equations for the
`i`-th frame field. -/
def frenetDerivVec {n : ℕ} (η : Fin (n + 1) → ℝ) (e : Fin (n + 1) → Fin (n + 1) → ℝ)
    (k : Fin n → ℝ) (i : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  ∑ j : Fin (n + 1), frenetMatrix η k i j • e j

theorem frenetDerivVec_def {n : ℕ} (η : Fin (n + 1) → ℝ) (e : Fin (n + 1) → Fin (n + 1) → ℝ)
    (k : Fin n → ℝ) (i : Fin (n + 1)) :
    frenetDerivVec η e k i = ∑ j : Fin (n + 1), frenetMatrix η k i j • e j := rfl

/-- First Frenet equation $e_0' = \eta_1 k_1 e_1$ in dimension $n + 1 \ge 2$. -/
theorem frenetDerivVec_zero {n : ℕ} (hn : 1 ≤ n) (η : Fin (n + 1) → ℝ)
    (e : Fin (n + 1) → Fin (n + 1) → ℝ) (k : Fin n → ℝ) :
    frenetDerivVec η e k 0 = (η ⟨1, by omega⟩ * k ⟨0, hn⟩) • e ⟨1, by omega⟩ := by
  rw [frenetDerivVec_def, Finset.sum_eq_single (⟨1, by omega⟩ : Fin (n + 1))]
  · simp
  · intro j _ hj1
    have hj_val : (j : ℕ) ≠ 1 := fun h ↦ hj1 (Fin.ext h)
    have h1 : ¬ ((0 : ℕ) + 1 = (j : ℕ)) := by omega
    simp [frenetMatrix_apply, h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Interior Frenet equation $e_m' = -\eta_{m-1} k_m e_{m-1} + \eta_{m+1} k_{m+1} e_{m+1}$ for
$1 \le m < n$. -/
theorem frenetDerivVec_inner {n m : ℕ} (hm_pos : 1 ≤ m) (hmn : m < n)
    (η : Fin (n + 1) → ℝ) (e : Fin (n + 1) → Fin (n + 1) → ℝ) (k : Fin n → ℝ) :
    frenetDerivVec η e k ⟨m, by omega⟩ =
      (-η ⟨m - 1, by omega⟩ * k ⟨m - 1, by omega⟩) • e ⟨m - 1, by omega⟩ +
        (η ⟨m + 1, by omega⟩ * k ⟨m, hmn⟩) • e ⟨m + 1, by omega⟩ := by
  let j_prev : Fin (n + 1) := ⟨m - 1, by omega⟩
  let j_next : Fin (n + 1) := ⟨m + 1, by omega⟩
  have hne : j_prev ≠ j_next := fun h ↦ by
    have := congr_arg Fin.val h; dsimp [j_prev, j_next] at this; omega
  rw [frenetDerivVec_def, ← Finset.sum_subset (s₁ := {j_prev, j_next}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hne]
    have h_prev1 : ¬ (m + 1 = m - 1) := by omega
    have h_prev2 : (m - 1) + 1 = m := by omega
    simp [j_prev, j_next, frenetMatrix_apply, h_prev1, h_prev2]
  · intro j _ hj_not
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj_not
    have hj_prev : (j : ℕ) ≠ m - 1 := fun h ↦ hj_not.1 (Fin.ext h)
    have hj_next : (j : ℕ) ≠ m + 1 := fun h ↦ hj_not.2 (Fin.ext h)
    have h1 : ¬ (m + 1 = (j : ℕ)) := by omega
    have h2 : ¬ ((j : ℕ) + 1 = m) := by omega
    simp [frenetMatrix_apply, h1, h2]

/-- Final Frenet equation $e_n' = -\eta_{n-1} k_n e_{n-1}$ in dimension $n + 1 \ge 2$. -/
theorem frenetDerivVec_last {n : ℕ} (hn : 1 ≤ n) (η : Fin (n + 1) → ℝ)
    (e : Fin (n + 1) → Fin (n + 1) → ℝ) (k : Fin n → ℝ) :
    frenetDerivVec η e k ⟨n, Nat.lt_succ_self n⟩ =
      (-η ⟨n - 1, by omega⟩ * k ⟨n - 1, by omega⟩) • e ⟨n - 1, by omega⟩ := by
  rw [frenetDerivVec_def, Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin (n + 1))]
  · have h1 : ¬ (n + 1 = n - 1) := by omega
    have h2 : (n - 1) + 1 = n := by omega
    simp [frenetMatrix_apply, h1, h2]
  · intro j _ hj
    have hj_val : (j : ℕ) ≠ n - 1 := fun h ↦ hj (Fin.ext h)
    have hj_lt : (j : ℕ) < n + 1 := j.2
    have h1 : ¬ (n + 1 = (j : ℕ)) := by omega
    have h2 : ¬ ((j : ℕ) + 1 = n) := by omega
    simp [frenetMatrix_apply, h1, h2]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Equation (2.1) row 1 in $\mathbb{E}_2^4$: $\mathbf{t}' = -k_1 \mathbf{n}_1$. -/
@[simp]
theorem frenetDerivVec_e42_zero (e : Fin 4 → Fin 4 → ℝ) (k : Fin 3 → ℝ) :
    frenetDerivVec (semiEuclideanSign 4 2) e k 0 = (-k 0) • e 1 := by
  simpa using frenetDerivVec_zero (by decide : 1 ≤ 3) (semiEuclideanSign 4 2) e k

/-- Equation (2.1) row 2 in $\mathbb{E}_2^4$:
$\mathbf{n}_1' = k_1 \mathbf{t} + k_2 \mathbf{n}_2$. -/
@[simp]
theorem frenetDerivVec_e42_one (e : Fin 4 → Fin 4 → ℝ) (k : Fin 3 → ℝ) :
    frenetDerivVec (semiEuclideanSign 4 2) e k 1 = k 0 • e 0 + k 1 • e 2 := by
  simpa using frenetDerivVec_inner (m := 1) le_rfl (by decide : 1 < 3)
    (semiEuclideanSign 4 2) e k

/-- Equation (2.1) row 3 in $\mathbb{E}_2^4$:
$\mathbf{n}_2' = k_2 \mathbf{n}_1 + k_3 \mathbf{n}_3$. -/
@[simp]
theorem frenetDerivVec_e42_two (e : Fin 4 → Fin 4 → ℝ) (k : Fin 3 → ℝ) :
    frenetDerivVec (semiEuclideanSign 4 2) e k 2 = k 1 • e 1 + k 2 • e 3 := by
  simpa using frenetDerivVec_inner (m := 2) (by decide : 1 ≤ 2) (by decide : 2 < 3)
    (semiEuclideanSign 4 2) e k

/-- Equation (2.1) row 4 in $\mathbb{E}_2^4$: $\mathbf{n}_3' = -k_3 \mathbf{n}_2$. -/
@[simp]
theorem frenetDerivVec_e42_three (e : Fin 4 → Fin 4 → ℝ) (k : Fin 3 → ℝ) :
    frenetDerivVec (semiEuclideanSign 4 2) e k 3 = (-k 2) • e 2 := by
  simpa using frenetDerivVec_last (by decide : 1 ≤ 3) (semiEuclideanSign 4 2) e k

/-- Planar Frenet equation row 1 in $\mathbb{E}_1^2$: $\mathbf{t}' = k_1 \mathbf{n}_1$. -/
@[simp]
theorem frenetDerivVec_e21_zero (e : Fin 2 → Fin 2 → ℝ) (k : Fin 1 → ℝ) :
    frenetDerivVec (semiEuclideanSign 2 1) e k 0 = k 0 • e 1 := by
  simpa using frenetDerivVec_zero le_rfl (semiEuclideanSign 2 1) e k

/-- Planar Frenet equation row 2 in $\mathbb{E}_1^2$: $\mathbf{n}_1' = k_1 \mathbf{t}$. -/
@[simp]
theorem frenetDerivVec_e21_one (e : Fin 2 → Fin 2 → ℝ) (k : Fin 1 → ℝ) :
    frenetDerivVec (semiEuclideanSign 2 1) e k 1 = k 0 • e 0 := by
  simpa using frenetDerivVec_last le_rfl (semiEuclideanSign 2 1) e k

/-- Three-dimensional Lorentzian Frenet equation row 1 in $\mathbb{E}_1^3$:
$\mathbf{t}' = k_1 \mathbf{n}_1$. -/
@[simp]
theorem frenetDerivVec_e31_zero (e : Fin 3 → Fin 3 → ℝ) (k : Fin 2 → ℝ) :
    frenetDerivVec (semiEuclideanSign 3 1) e k 0 = k 0 • e 1 := by
  simpa using frenetDerivVec_zero (by decide : 1 ≤ 2) (semiEuclideanSign 3 1) e k

/-- Three-dimensional Lorentzian Frenet equation row 2 in $\mathbb{E}_1^3$:
$\mathbf{n}_1' = k_1 \mathbf{t} + k_2 \mathbf{n}_2$. -/
@[simp]
theorem frenetDerivVec_e31_one (e : Fin 3 → Fin 3 → ℝ) (k : Fin 2 → ℝ) :
    frenetDerivVec (semiEuclideanSign 3 1) e k 1 = k 0 • e 0 + k 1 • e 2 := by
  simpa using frenetDerivVec_inner (m := 1) le_rfl (by decide : 1 < 2)
    (semiEuclideanSign 3 1) e k

/-- Three-dimensional Lorentzian Frenet equation row 3 in $\mathbb{E}_1^3$:
$\mathbf{n}_2' = -k_2 \mathbf{n}_1$. -/
@[simp]
theorem frenetDerivVec_e31_two (e : Fin 3 → Fin 3 → ℝ) (k : Fin 2 → ℝ) :
    frenetDerivVec (semiEuclideanSign 3 1) e k 2 = (-k 1) • e 1 := by
  simpa using frenetDerivVec_last (by decide : 1 ≤ 2) (semiEuclideanSign 3 1) e k

/-- A $C^\infty$-special Frenet curve $C : L \to \mathbb{E}_\nu^{n+1}$ parametrized by arc-length
on a nonempty open connected interval $L \subseteq \mathbb{R}$, with moving pseudo-orthonormal
Frenet frame `frame`, causal frame signs `frameSign`, and non-zero $C^\infty$ curvatures `curv`. -/
structure SpecialFrenetCurve (n ν : ℕ) where
  /-- Nonempty open connected parameter interval $L \subseteq \mathbb{R}$. -/
  domain : Set ℝ
  /-- Unit-speed $C^\infty$ curve $\mathbf{c} : \mathbb{R} \to \mathbb{E}_\nu^{n+1}$. -/
  curve : ℝ → Fin (n + 1) → ℝ
  /-- Moving Frenet frame $\{\mathbf{e}_0, \dots, \mathbf{e}_n\}$ along `curve`. -/
  frame : ℝ → Fin (n + 1) → Fin (n + 1) → ℝ
  /-- Causal sign vector $\eta \in \{\pm 1\}^{n+1}$ of the moving Frenet frame. -/
  frameSign : Fin (n + 1) → ℝ
  /-- Scalar curvature functions $k_1, \dots, k_n : \mathbb{R} \to \mathbb{R}$. -/
  curv : Fin n → ℝ → ℝ
  /-- Openness of the parameter interval $L$. -/
  isOpen_domain : IsOpen domain
  /-- Connectedness of the parameter interval $L$. -/
  isPreconnected_domain : IsPreconnected domain
  /-- Nonemptiness of the parameter interval $L$. -/
  nonempty_domain : domain.Nonempty
  /-- $C^\infty$ regularity of `curve` on $L$. -/
  contDiffOn_curve : ContDiffOn ℝ ∞ curve domain
  /-- $C^\infty$ regularity of each Frenet frame field on $L$. -/
  contDiffOn_frame : ∀ i : Fin (n + 1), ContDiffOn ℝ ∞ (fun s ↦ frame s i) domain
  /-- $C^\infty$ regularity of each curvature function on $L$. -/
  contDiffOn_curv : ∀ j : Fin n, ContDiffOn ℝ ∞ (curv j) domain
  /-- Pointwise pseudo-orthonormality of the moving Frenet frame on $L$. -/
  isPseudoOrthonormalFrame : ∀ s ∈ domain,
    PseudoEuclidean.IsPseudoOrthonormalFrame (semiEuclideanSign (n + 1) ν) frameSign (frame s)
  /-- Unit-speed tangent relation $\mathbf{c}'(s) = \mathbf{e}_0(s)$ on $L$. -/
  hasDerivAt_curve : ∀ s ∈ domain, HasDerivAt curve (frame s 0) s
  /-- Semi-Euclidean Frenet differential equations on $L$. -/
  hasDerivAt_frame : ∀ s ∈ domain, ∀ i : Fin (n + 1),
    HasDerivAt (fun τ ↦ frame τ i) (frenetDerivVec frameSign (frame s) (fun j ↦ curv j s) i) s
  /-- Every scalar curvature $k_j(s)$ is non-zero on $L$. -/
  curv_ne_zero : ∀ s ∈ domain, ∀ j : Fin n, curv j s ≠ 0

/-- Every `SpecialFrenetCurve` has causal `frameSign`. -/
theorem SpecialFrenetCurve.isCausalSignVec_frameSign {n ν : ℕ} (C : SpecialFrenetCurve n ν) :
    PseudoEuclidean.IsCausalSignVec C.frameSign := by
  obtain ⟨s₀, hs₀⟩ := C.nonempty_domain
  exact (C.isPseudoOrthonormalFrame s₀ hs₀).isCausalSignVec

/-- Pairwise semi-Euclidean inner product of Frenet frame vectors along `C`. -/
theorem SpecialFrenetCurve.semiEuclideanInner_frame {n ν : ℕ} (C : SpecialFrenetCurve n ν)
    {s : ℝ} (hs : s ∈ C.domain) (i j : Fin (n + 1)) :
    semiEuclideanInner (n + 1) ν (C.frame s i) (C.frame s j) =
      if i = j then C.frameSign i else 0 :=
  (C.isPseudoOrthonormalFrame s hs).signedInner_eq i j

/-- Every `SpecialFrenetCurve` domain is convex in `ℝ`. -/
theorem SpecialFrenetCurve.convex_domain {n ν : ℕ} (C : SpecialFrenetCurve n ν) :
    Convex ℝ C.domain :=
  C.isPreconnected_domain.convex

/-- A $C^\infty$-special timelike planar Frenet curve in $\mathbb{E}_1^2$ (`t` timelike, `n_1`
spacelike). -/
structure SpecialTimelikePlanarCurve extends SpecialFrenetCurve 1 1 where
  /-- Causal signs `![-1, 1]` of a timelike planar Frenet frame in $\mathbb{E}_1^2$. -/
  frameSign_eq : frameSign = semiEuclideanSign 2 1

/-- A $C^\infty$-special timelike Frenet curve in $\mathbb{E}_1^3$ (`t` timelike, `n_1` and `n_2`
spacelike). -/
structure SpecialTimelikeFrenetCurve31 extends SpecialFrenetCurve 2 1 where
  /-- Causal signs `![-1, 1, 1]` of a timelike Frenet frame in $\mathbb{E}_1^3$. -/
  frameSign_eq : frameSign = semiEuclideanSign 3 1

/-- A $C^\infty$-special timelike Frenet curve in $\mathbb{E}_2^4$ with timelike principal normal
and spacelike first and second binormals (`frameSign = ![-1, -1, 1, 1]`), matching Section 2
Equation (2.1). -/
structure SpecialTimelikeFrenetCurve42 extends SpecialFrenetCurve 3 2 where
  /-- Causal signs `![-1, -1, 1, 1]` of $\mathbf{t}, \mathbf{n}_1, \mathbf{n}_2, \mathbf{n}_3$ in
  $\mathbb{E}_2^4$. -/
  frameSign_eq : frameSign = semiEuclideanSign 4 2

/-- Every `SpecialTimelikeFrenetCurve42` is arc-length timelike on its domain. -/
theorem SpecialTimelikeFrenetCurve42.isArcLengthTimelikeOn (C : SpecialTimelikeFrenetCurve42) :
    IsArcLengthTimelikeOn 4 2 C.curve C.domain := fun s hs ↦ by
  simp [(C.hasDerivAt_curve s hs).deriv, C.semiEuclideanInner_frame hs 0 0, C.frameSign_eq]

end FrenetCurves

/-! ### 3. Smooth Positive-Speed Reparametrization on Open Connected Intervals -/

section Reparametrization

/-- A scalar function on an open connected subset $L \subseteq \mathbb{R}$ with vanishing
derivative everywhere on $L$ is constant on $L$. -/
theorem eq_of_hasDerivAt_zero_on {L : Set ℝ} (hL_open : IsOpen L) (hL_pre : IsPreconnected L)
    {f : ℝ → ℝ} (hf : ∀ s ∈ L, HasDerivAt f 0 s) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ L) (hs₂ : s₂ ∈ L) :
    f s₁ = f s₂ := by
  have hconv : Convex ℝ L := hL_pre.convex
  exact hconv.is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [((hf s hs).hasFDerivAt.hasFDerivWithinAt).fderivWithin
        (hL_open.uniqueDiffWithinAt hs)]
      ext; simp)
    hs₁ hs₂

/-- A continuous nowhere-vanishing real function on a preconnected set has constant strict sign
(`> 0` everywhere or `< 0` everywhere). -/
theorem pos_or_neg_of_continuousOn_ne_zero {L : Set ℝ} (hL_pre : IsPreconnected L)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f L) (hf_ne : ∀ s ∈ L, f s ≠ 0) :
    (∀ s ∈ L, 0 < f s) ∨ (∀ s ∈ L, f s < 0) := by
  by_cases hL : L.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hL
    rcases lt_or_gt_of_ne (hf_ne s₀ hs₀) with hneg | hpos
    · refine Or.inr fun s hs ↦ ?_
      by_contra hge
      push Not at hge
      have hgt : 0 < f s := lt_of_le_of_ne hge (hf_ne s hs).symm
      have hmem : (0 : ℝ) ∈ f '' L :=
        (hL_pre.image f hf_cont).ordConnected.out ⟨s₀, hs₀, rfl⟩ ⟨s, hs, rfl⟩
          ⟨hneg.le, hgt.le⟩
      rcases hmem with ⟨t, ht, hft⟩
      exact hf_ne t ht hft
    · refine Or.inl fun s hs ↦ ?_
      by_contra hle
      push Not at hle
      have hlt : f s < 0 := lt_of_le_of_ne hle (hf_ne s hs)
      have hmem : (0 : ℝ) ∈ f '' L :=
        (hL_pre.image f hf_cont).ordConnected.out ⟨s, hs, rfl⟩ ⟨s₀, hs₀, rfl⟩
          ⟨hlt.le, hpos.le⟩
      rcases hmem with ⟨t, ht, hft⟩
      exact hf_ne t ht hft
  · rw [Set.not_nonempty_iff_eq_empty] at hL
    subst hL; simp

/-- Smooth inverse-function theorem for a $C^\infty$ positive-derivative reparametrization
$\varphi$ on an open connected interval $L \subseteq \mathbb{R}$: the image $\varphi '' L$ is open,
preconnected, and nonempty, and `Function.invFunOn φ L` is a $C^\infty$ inverse on $\varphi '' L$
with derivative $(\varphi'(s))^{-1}$ at $\varphi(s)$. -/
theorem smooth_reparam_inverse {L : Set ℝ} (hL_open : IsOpen L) (hL_pre : IsPreconnected L)
    (hL_ne : L.Nonempty) {φ : ℝ → ℝ} (hφ_smooth : ContDiffOn ℝ ∞ φ L)
    (hφ_pos : ∀ s ∈ L, 0 < deriv φ s) :
    IsOpen (φ '' L) ∧ IsPreconnected (φ '' L) ∧ (φ '' L).Nonempty ∧
      StrictMonoOn φ L ∧
      ContDiffOn ℝ ∞ (Function.invFunOn φ L) (φ '' L) ∧
      (∀ s ∈ L, Function.invFunOn φ L (φ s) = s) ∧
      (∀ u ∈ φ '' L, Function.invFunOn φ L u ∈ L ∧ φ (Function.invFunOn φ L u) = u) ∧
      (∀ s ∈ L, HasDerivAt (Function.invFunOn φ L) (deriv φ s)⁻¹ (φ s)) := by
  have hconv : Convex ℝ L := hL_pre.convex
  have hφ_diff : DifferentiableOn ℝ φ L :=
    (hφ_smooth.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).differentiableOn
      one_ne_zero
  have hmono : StrictMonoOn φ L :=
    strictMonoOn_of_deriv_pos hconv hφ_diff.continuousOn
      (fun s hs ↦ hφ_pos s (interior_subset hs))
  have hinj : InjOn φ L := hmono.injOn
  have hleft : ∀ s ∈ L, Function.invFunOn φ L (φ s) = s := fun s hs ↦
    hinj.leftInvOn_invFunOn hs
  have hright : ∀ u ∈ φ '' L, Function.invFunOn φ L u ∈ L ∧ φ (Function.invFunOn φ L u) = u := by
    rintro _ ⟨s, hs, rfl⟩
    rw [hleft s hs]
    exact ⟨hs, rfl⟩
  have hloc : ∀ s ∈ L, ∃ U ∈ 𝓝 (φ s), U ⊆ φ '' L ∧
      ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g (φ s) ∧ ∀ y ∈ U, Function.invFunOn φ L y = g y := by
    intro s hs
    have hcd : ContDiffAt ℝ ∞ φ s := hφ_smooth.contDiffAt (hL_open.mem_nhds hs)
    have hne : deriv φ s ≠ 0 := (hφ_pos s hs).ne'
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv φ s) hne)
    have hfderiv : HasFDerivAt φ (e : ℝ →L[ℝ] ℝ) s := by
      have hd : HasDerivAt φ (deriv φ s) s :=
        (hcd.differentiableAt (by simp)).hasDerivAt
      convert hd.hasFDerivAt using 1
      ext
      simp [e, ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm]
    let ψ₀ := hcd.toOpenPartialHomeomorph φ hfderiv (by simp)
    let ψ := ψ₀.restrOpen L hL_open
    have hs_src : s ∈ ψ.source :=
      ⟨hcd.mem_toOpenPartialHomeomorph_source hfderiv (by simp), hs⟩
    have hmem_t : φ s ∈ ψ.target := ψ.map_source hs_src
    refine ⟨ψ.target, ψ.open_target.mem_nhds hmem_t, ?_, ψ₀.symm,
      hcd.to_localInverse hfderiv (by simp), ?_⟩
    · intro y hy
      exact ⟨ψ.symm y, (ψ.map_target hy).2, ψ.right_inv hy⟩
    · intro y hy
      have hxL : ψ.symm y ∈ L := (ψ.map_target hy).2
      have hφx : φ (ψ.symm y) = y := ψ.right_inv hy
      calc
        Function.invFunOn φ L y = Function.invFunOn φ L (φ (ψ.symm y)) := by rw [hφx]
        _ = ψ.symm y := hleft (ψ.symm y) hxL
        _ = ψ₀.symm y := rfl
  have hopen_img : IsOpen (φ '' L) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨U, hU_nhds, hU_sub, _⟩ := hloc s hs
    exact Filter.mem_of_superset hU_nhds hU_sub
  have hcd_inv_at : ∀ s ∈ L, ContDiffAt ℝ ∞ (Function.invFunOn φ L) (φ s) := by
    intro s hs
    obtain ⟨U, hU_nhds, _, g, hg_cd, hg_eq⟩ := hloc s hs
    refine hg_cd.congr_of_eventuallyEq ?_
    filter_upwards [hU_nhds] with y hy
    exact hg_eq y hy
  have hcd_inv : ContDiffOn ℝ ∞ (Function.invFunOn φ L) (φ '' L) := by
    rintro _ ⟨s, hs, rfl⟩
    exact (hcd_inv_at s hs).contDiffWithinAt
  have hderiv_inv : ∀ s ∈ L, HasDerivAt (Function.invFunOn φ L) (deriv φ s)⁻¹ (φ s) := by
    intro s hs
    have hd_inv : DifferentiableAt ℝ (Function.invFunOn φ L) (φ s) :=
      (hcd_inv_at s hs).differentiableAt (by simp)
    have hd_φ : HasDerivAt φ (deriv φ s) s :=
      ((hφ_smooth.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hcomp : HasDerivAt (φ ∘ Function.invFunOn φ L)
        (deriv φ s * deriv (Function.invFunOn φ L) (φ s)) (φ s) := by
      have hd_φ' : HasDerivAt φ (deriv φ s) (Function.invFunOn φ L (φ s)) := by
        rwa [hleft s hs]
      exact hd_φ'.comp (φ s) hd_inv.hasDerivAt
    have hid_ev : (φ ∘ Function.invFunOn φ L) =ᶠ[𝓝 (φ s)] id := by
      filter_upwards [hopen_img.mem_nhds ⟨s, hs, rfl⟩] with y hy
      exact (hright y hy).2
    have hid : HasDerivAt (φ ∘ Function.invFunOn φ L) 1 (φ s) :=
      (hasDerivAt_id (φ s)).congr_of_eventuallyEq hid_ev
    have hmul : deriv φ s * deriv (Function.invFunOn φ L) (φ s) = 1 :=
      hcomp.unique hid
    have hval : deriv (Function.invFunOn φ L) (φ s) = (deriv φ s)⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul
    exact hval ▸ hd_inv.hasDerivAt
  exact ⟨hopen_img, hL_pre.image φ hφ_diff.continuousOn, hL_ne.image φ, hmono,
    hcd_inv, hleft, hright, hderiv_inv⟩

/-- Running integral $\varphi(s) = \int_{s_0}^s \sigma(\tau)\,d\tau$ producing an arc-length
parameter from a smooth speed function $\sigma$ on an open connected interval
$L \subseteq \mathbb{R}$. -/
noncomputable def arcLengthFrom (s₀ : ℝ) (σ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ τ in s₀..s, σ τ

/-- Derivative and $C^\infty$ smoothness of `arcLengthFrom s₀ σ` on an open connected interval
$L \subseteq \mathbb{R}$ containing $s_0$. -/
theorem hasDerivAt_and_contDiffOn_arcLengthFrom {L : Set ℝ} (hL_open : IsOpen L)
    (hL_pre : IsPreconnected L) {s₀ : ℝ} (hs₀ : s₀ ∈ L) {σ : ℝ → ℝ}
    (hσ : ContDiffOn ℝ ∞ σ L) :
    (∀ s ∈ L, HasDerivAt (arcLengthFrom s₀ σ) (σ s) s) ∧
      ContDiffOn ℝ ∞ (arcLengthFrom s₀ σ) L := by
  have hconv : Convex ℝ L := hL_pre.convex
  have hσ_cont : ContinuousOn σ L := hσ.continuousOn
  have hderiv : ∀ s ∈ L, HasDerivAt (arcLengthFrom s₀ σ) (σ s) s := by
    intro s hs
    have huIcc : Set.uIcc s₀ s ⊆ L := by
      intro t ht
      rcases le_total s₀ s with hle | hle
      · rw [Set.uIcc_of_le hle] at ht
        exact hconv.ordConnected.out hs₀ hs ht
      · rw [Set.uIcc_of_ge hle] at ht
        exact hconv.ordConnected.out hs hs₀ ht
    have hint : IntervalIntegrable σ MeasureTheory.volume s₀ s :=
      (hσ_cont.mono huIcc).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter σ (𝓝 s) MeasureTheory.volume :=
      hσ_cont.stronglyMeasurableAtFilter hL_open s hs
    have hcat : ContinuousAt σ s := (hσ.contDiffAt (hL_open.mem_nhds hs)).continuousAt
    exact (intervalIntegral.integral_hasStrictDerivAt_right hint hmeas hcat).hasDerivAt
  refine ⟨hderiv, ?_⟩
  rw [contDiffOn_infty_iff_deriv_of_isOpen hL_open]
  refine ⟨fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt, ?_⟩
  exact hσ.congr fun s hs ↦ (hderiv s hs).deriv

end Reparametrization

/-! ### 4. Global $C^\infty$ Fundamental Existence Theorem and Closed-Form Helices -/

section ExistenceAndModels

/-- Continuous linear Frenet generator on $\mathbb{R}^{n+1}$ sending the standard basis vector
`Pi.single a 1` to $\sum_j M_{aj}(s)\,\mathrm{single}_j(1)$. -/
noncomputable def frenetGenCLM {n : ℕ} (η : Fin (n + 1) → ℝ)
    (k : Fin n → ℝ → ℝ) (s : ℝ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    frenetMatrix η (fun l ↦ k l s) i j •
      ((ContinuousLinearMap.proj i : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).smulRight (Pi.single j (1 : ℝ)))

/-- Definitional unfolding of `Papers.arxiv_1003_1220.frenetGenCLM`. -/
theorem frenetGenCLM_def {n : ℕ} (η : Fin (n + 1) → ℝ)
    (k : Fin n → ℝ → ℝ) (s : ℝ) :
    frenetGenCLM η k s =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        frenetMatrix η (fun l ↦ k l s) i j •
          ((ContinuousLinearMap.proj i : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).smulRight
            (Pi.single j (1 : ℝ))) := rfl

@[simp]
theorem frenetGenCLM_apply_single {n : ℕ} (η : Fin (n + 1) → ℝ)
    (k : Fin n → ℝ → ℝ) (s : ℝ) (a : Fin (n + 1)) :
    frenetGenCLM η k s (Pi.single a 1) =
      ∑ j : Fin (n + 1), frenetMatrix η (fun l ↦ k l s) a j • Pi.single j 1 := by
  simp only [frenetGenCLM, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single a]
  · simp only [Pi.single_eq_same, one_smul]
  · intro i _ hia
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Pi.single_eq_of_ne hia, zero_smul, smul_zero]
  · intro h; exact absurd (Finset.mem_univ a) h

private theorem frenetGenCLM_coord {n : ℕ} (η : Fin (n + 1) → ℝ)
    (k : Fin n → ℝ → ℝ) (s : ℝ) (u : Fin (n + 1) → ℝ) (q : Fin (n + 1)) :
    frenetGenCLM η k s u q =
      ∑ i : Fin (n + 1), frenetMatrix η (fun l ↦ k l s) i q * u i := by
  rw [frenetGenCLM_def]
  set M := frenetMatrix η (fun l ↦ k l s)
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single q]
  · simp
  · intro j _ hjq
    simp [hjq]
  · intro h; exact absurd (Finset.mem_univ q) h

private theorem contDiff_frenetGenCLM {n : ℕ} (η : Fin (n + 1) → ℝ)
    {k : Fin n → ℝ → ℝ} (hk : ∀ l : Fin n, ContDiff ℝ ∞ (k l)) :
    ContDiff ℝ ∞ (frenetGenCLM η k) := by
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  have hcoef : ContDiff ℝ ∞ (fun s ↦ frenetMatrix η (fun l ↦ k l s) i j) := by
    dsimp [frenetMatrix]
    split_ifs with h1 h2
    · exact contDiff_const.mul (hk ⟨(i : ℕ), by omega⟩)
    · exact contDiff_const.mul (hk ⟨(j : ℕ), by omega⟩)
    · exact contDiff_const
  exact hcoef.smul contDiff_const

private theorem contDiff_dysonSeries_nat {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {p : ℝ → B} :
    ∀ m : ℕ, ContDiff ℝ m p → ContDiff ℝ (m + 1) (TauCeti.dysonSeries p)
  | 0, hp => by
    have hderiv : deriv (TauCeti.dysonSeries p) = fun t ↦ TauCeti.dysonSeries p t * p t :=
      funext fun t ↦ (TauCeti.hasDerivAt_dysonSeries hp.continuous t).deriv
    refine contDiff_succ_iff_deriv.2
      ⟨fun t ↦ (TauCeti.hasDerivAt_dysonSeries hp.continuous t).differentiableAt, by simp, ?_⟩
    rw [hderiv]
    exact contDiff_zero.2 ((TauCeti.continuous_dysonSeries hp.continuous).mul hp.continuous)
  | m + 1, hp => by
    have hderiv : deriv (TauCeti.dysonSeries p) = fun t ↦ TauCeti.dysonSeries p t * p t :=
      funext fun t ↦ (TauCeti.hasDerivAt_dysonSeries hp.continuous t).deriv
    have hU := contDiff_dysonSeries_nat m (hp.of_le (by exact_mod_cast Nat.le_succ m))
    refine contDiff_succ_iff_deriv.2
      ⟨fun t ↦ (TauCeti.hasDerivAt_dysonSeries hp.continuous t).differentiableAt, by simp, ?_⟩
    rw [hderiv]
    exact_mod_cast hU.mul hp

private theorem contDiff_infty_dysonSeries {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {p : ℝ → B} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (TauCeti.dysonSeries p) := by
  rw [contDiff_infty]
  intro m
  exact (contDiff_dysonSeries_nat m (hp.of_le (by exact_mod_cast le_top))).of_le
    (by exact_mod_cast Nat.le_succ m)

private noncomputable def signedBilinCLM {m : ℕ} (ε : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (PseudoEuclidean.signedBilinForm ε)
    (∑ i : Fin m, |ε i|) fun u v ↦ by
      rw [Real.norm_eq_abs, ← PseudoEuclidean.signedInner_def, PseudoEuclidean.signedInner_apply]
      calc
        |∑ i : Fin m, ε i * u i * v i|
          ≤ ∑ i : Fin m, |ε i * u i * v i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, |ε i| * ‖u‖ * ‖v‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_mul]
          have hu : |u i| ≤ ‖u‖ := norm_le_pi_norm u i
          have hv : |v i| ≤ ‖v‖ := norm_le_pi_norm v i
          exact mul_le_mul (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) hv (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) (norm_nonneg _))
        _ = (∑ i : Fin m, |ε i|) * ‖u‖ * ‖v‖ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]

private theorem signedBilinCLM_apply {m : ℕ} (ε u v : Fin m → ℝ) :
    signedBilinCLM ε u v = PseudoEuclidean.signedInner ε u v := rfl

private theorem frenetGenCLM_skew {n : ℕ} {η : Fin (n + 1) → ℝ}
    (hη : PseudoEuclidean.IsCausalSignVec η) (k : Fin n → ℝ → ℝ) (s : ℝ)
    (u w : Fin (n + 1) → ℝ) :
    signedBilinCLM η (-frenetGenCLM η k s u) w +
      signedBilinCLM η u (-frenetGenCLM η k s w) = 0 := by
  rw [signedBilinCLM_apply, signedBilinCLM_apply,
    PseudoEuclidean.signedInner_neg_left, PseudoEuclidean.signedInner_neg_right,
    ← neg_add, neg_eq_zero, PseudoEuclidean.signedInner_apply,
    PseudoEuclidean.signedInner_apply]
  simp only [frenetGenCLM_coord]
  set M := frenetMatrix η (fun l ↦ k l s)
  have h1 : (∑ j, η j * (∑ i, M i j * u i) * w j) =
      ∑ i, ∑ j, u i * w j * (η j * M i j) := by
    calc
      (∑ j, η j * (∑ i, M i j * u i) * w j)
        = ∑ j, ∑ i, u i * w j * (η j * M i j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, ∑ j, u i * w j * (η j * M i j) := Finset.sum_comm
  have h2 : (∑ i, η i * u i * ∑ j, M j i * w j) =
      ∑ i, ∑ j, u i * w j * (η i * M j i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  calc
    u i * w j * (η j * M i j) + u i * w j * (η i * M j i)
      = u i * w j * (η j * M i j + η i * M j i) := by ring
    _ = 0 := by rw [frenetMatrix_metric_skew hη _ i j, mul_zero]

private theorem hasDerivAt_dyson_curve (n ν : ℕ) (k : Fin n → ℝ → ℝ)
    (hk_smooth : ∀ j : Fin n, ContDiff ℝ ∞ (k j)) (s : ℝ) :
    HasDerivAt
      (fun r m ↦ ∫ τ in (0 : ℝ)..r,
        TauCeti.dysonSeries (frenetGenCLM (semiEuclideanSign (n + 1) ν) k) τ (Pi.single 0 1) m)
      (TauCeti.dysonSeries (frenetGenCLM (semiEuclideanSign (n + 1) ν) k) s (Pi.single 0 1)) s := by
  have hΓ_cd : ContDiff ℝ ∞
      (TauCeti.dysonSeries (frenetGenCLM (semiEuclideanSign (n + 1) ν) k)) :=
    contDiff_infty_dysonSeries (contDiff_frenetGenCLM _ hk_smooth)
  rw [hasDerivAt_pi]
  intro m
  have hm_cont : Continuous (fun τ ↦
      TauCeti.dysonSeries (frenetGenCLM (semiEuclideanSign (n + 1) ν) k) τ (Pi.single 0 1) m) :=
    (continuous_apply m).comp (hΓ_cd.clm_apply contDiff_const).continuous
  exact (hm_cont.integral_hasStrictDerivAt 0 s).hasDerivAt

private theorem isPseudoOrthonormalFrame_dyson (n ν : ℕ) (k : Fin n → ℝ → ℝ)
    (hk_smooth : ∀ j : Fin n, ContDiff ℝ ∞ (k j)) (s : ℝ) :
    PseudoEuclidean.IsPseudoOrthonormalFrame (semiEuclideanSign (n + 1) ν)
      (semiEuclideanSign (n + 1) ν)
      (fun i ↦ TauCeti.dysonSeries (frenetGenCLM (semiEuclideanSign (n + 1) ν) k) s
        (Pi.single i 1)) := by
  let η := semiEuclideanSign (n + 1) ν
  have hη : PseudoEuclidean.IsCausalSignVec η := isCausalSignVec_semiEuclideanSign (n + 1) ν
  let A := frenetGenCLM η k
  have hA_cont : Continuous A := (contDiff_frenetGenCLM η hk_smooth).continuous
  let Γ := TauCeti.dysonSeries A
  refine ⟨hη, fun a b ↦ ?_⟩
  have hiso := TauCeti.apply_dysonSeriesLeft_apply_dysonSeriesLeft
    (M := -A) hA_cont.neg (signedBilinCLM η)
    (fun r u w ↦ frenetGenCLM_skew hη k r u w) s (Γ s (Pi.single a 1)) (Γ s (Pi.single b 1))
  have hcancel : ∀ x : Fin (n + 1) → ℝ,
      TauCeti.dysonSeriesLeft (-A) s (Γ s x) = x := by
    intro x
    have hmul := TauCeti.dysonSeriesLeft_mul_dysonSeries_neg (p := -A) hA_cont.neg s
    rw [neg_neg] at hmul
    exact ContinuousLinearMap.ext_iff.mp hmul x
  rw [hcancel, hcancel, signedBilinCLM_apply, signedBilinCLM_apply] at hiso
  exact hiso.symm.trans (PseudoEuclidean.signedInner_pi_single η a b)

private theorem hasDerivAt_dyson_frame (n ν : ℕ) (k : Fin n → ℝ → ℝ)
    (hk_smooth : ∀ j : Fin n, ContDiff ℝ ∞ (k j)) (s : ℝ) (i : Fin (n + 1)) :
    HasDerivAt
      (fun τ ↦ TauCeti.dysonSeries (frenetGenCLM (semiEuclideanSign (n + 1) ν) k) τ
        (Pi.single i 1))
      (frenetDerivVec (semiEuclideanSign (n + 1) ν)
        (fun j ↦ TauCeti.dysonSeries (frenetGenCLM (semiEuclideanSign (n + 1) ν) k) s
          (Pi.single j 1))
        (fun j ↦ k j s) i) s := by
  let η := semiEuclideanSign (n + 1) ν
  let A := frenetGenCLM η k
  have hA_cont : Continuous A := (contDiff_frenetGenCLM η hk_smooth).continuous
  let Γ := TauCeti.dysonSeries A
  have hd : HasDerivAt (fun τ ↦ Γ τ (Pi.single i 1)) ((Γ s * A s) (Pi.single i 1)) s := by
    simpa using (TauCeti.hasDerivAt_dysonSeries hA_cont s).clm_apply
      (hasDerivAt_const s (Pi.single i 1))
  refine hd.congr_deriv ?_
  change Γ s (A s (Pi.single i 1)) = _
  rw [frenetGenCLM_apply_single, map_sum, frenetDerivVec_def]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul (Γ s) _ _

/-- **Global $C^\infty$ Fundamental Existence Theorem for Semi-Euclidean Special Frenet Curves**:
for any ambient dimension $n + 1$, any index $\nu$, and any smooth nowhere-vanishing curvature
functions $k_1, \dots, k_n : \mathbb{R} \to \mathbb{R}$, there exists a global $C^\infty$-special
Frenet curve $C : \mathbb{R} \to \mathbb{E}_\nu^{n+1}$ (`domain = Set.univ`, initial frame
$\mathbf{e}_i(0) = \delta_i$, initial point $\mathbf{c}(0) = 0$) realizing the curvatures `k`. -/
noncomputable def specialFrenetCurveOfCurvatures (n ν : ℕ) (k : Fin n → ℝ → ℝ)
    (hk_smooth : ∀ j : Fin n, ContDiff ℝ ∞ (k j))
    (hk_ne : ∀ (s : ℝ) (j : Fin n), k j s ≠ 0) :
    SpecialFrenetCurve n ν where
  domain := Set.univ
  curve s m := ∫ τ in (0 : ℝ)..s,
    TauCeti.dysonSeries (frenetGenCLM (semiEuclideanSign (n + 1) ν) k) τ (Pi.single 0 1) m
  frame s i :=
    TauCeti.dysonSeries (frenetGenCLM (semiEuclideanSign (n + 1) ν) k) s (Pi.single i 1)
  frameSign := semiEuclideanSign (n + 1) ν
  curv := k
  isOpen_domain := isOpen_univ
  isPreconnected_domain := isPreconnected_univ
  nonempty_domain := Set.univ_nonempty
  contDiffOn_curve := by
    have hΓ_cd : ContDiff ℝ ∞
        (TauCeti.dysonSeries (frenetGenCLM (semiEuclideanSign (n + 1) ν) k)) :=
      contDiff_infty_dysonSeries (contDiff_frenetGenCLM _ hk_smooth)
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_univ]
    refine ⟨fun s _ ↦
      (hasDerivAt_dyson_curve n ν k hk_smooth s).differentiableAt.differentiableWithinAt, ?_⟩
    exact (hΓ_cd.clm_apply contDiff_const).contDiffOn.congr fun s _ ↦
      (hasDerivAt_dyson_curve n ν k hk_smooth s).deriv
  contDiffOn_frame := by
    exact fun _ ↦
      ((contDiff_infty_dysonSeries (contDiff_frenetGenCLM _ hk_smooth)).clm_apply
        contDiff_const).contDiffOn
  contDiffOn_curv := by exact fun j ↦ (hk_smooth j).contDiffOn
  isPseudoOrthonormalFrame := by exact fun s _ ↦ isPseudoOrthonormalFrame_dyson n ν k hk_smooth s
  hasDerivAt_curve := by exact fun s _ ↦ hasDerivAt_dyson_curve n ν k hk_smooth s
  hasDerivAt_frame := by exact fun s _ i ↦ hasDerivAt_dyson_frame n ν k hk_smooth s i
  curv_ne_zero := by exact fun s _ j ↦ hk_ne s j

@[simp]
theorem specialFrenetCurveOfCurvatures_domain (n ν : ℕ) (k : Fin n → ℝ → ℝ)
    (hk_smooth : ∀ j : Fin n, ContDiff ℝ ∞ (k j))
    (hk_ne : ∀ (s : ℝ) (j : Fin n), k j s ≠ 0) :
    (specialFrenetCurveOfCurvatures n ν k hk_smooth hk_ne).domain = Set.univ := rfl

@[simp]
theorem specialFrenetCurveOfCurvatures_curv (n ν : ℕ) (k : Fin n → ℝ → ℝ)
    (hk_smooth : ∀ j : Fin n, ContDiff ℝ ∞ (k j))
    (hk_ne : ∀ (s : ℝ) (j : Fin n), k j s ≠ 0) :
    (specialFrenetCurveOfCurvatures n ν k hk_smooth hk_ne).curv = k := rfl

@[simp]
theorem specialFrenetCurveOfCurvatures_frameSign (n ν : ℕ) (k : Fin n → ℝ → ℝ)
    (hk_smooth : ∀ j : Fin n, ContDiff ℝ ∞ (k j))
    (hk_ne : ∀ (s : ℝ) (j : Fin n), k j s ≠ 0) :
    (specialFrenetCurveOfCurvatures n ν k hk_smooth hk_ne).frameSign =
      semiEuclideanSign (n + 1) ν := rfl

/-- Builder for a global `SpecialTimelikeFrenetCurve42` on `ℝ` realizing any smooth nowhere-zero
curvatures $k_1, k_2, k_3 : \mathbb{R} \to \mathbb{R}$. -/
noncomputable def specialTimelikeFrenetCurve42OfCurvatures (k : Fin 3 → ℝ → ℝ)
    (hk_smooth : ∀ j : Fin 3, ContDiff ℝ ∞ (k j))
    (hk_ne : ∀ (s : ℝ) (j : Fin 3), k j s ≠ 0) :
    SpecialTimelikeFrenetCurve42 :=
  { toSpecialFrenetCurve := specialFrenetCurveOfCurvatures 3 2 k hk_smooth hk_ne
    frameSign_eq := rfl }

@[simp]
theorem specialTimelikeFrenetCurve42OfCurvatures_domain (k : Fin 3 → ℝ → ℝ)
    (hk_smooth : ∀ j : Fin 3, ContDiff ℝ ∞ (k j))
    (hk_ne : ∀ (s : ℝ) (j : Fin 3), k j s ≠ 0) :
    (specialTimelikeFrenetCurve42OfCurvatures k hk_smooth hk_ne).domain = Set.univ := rfl

@[simp]
theorem specialTimelikeFrenetCurve42OfCurvatures_curv (k : Fin 3 → ℝ → ℝ)
    (hk_smooth : ∀ j : Fin 3, ContDiff ℝ ∞ (k j))
    (hk_ne : ∀ (s : ℝ) (j : Fin 3), k j s ≠ 0) :
    (specialTimelikeFrenetCurve42OfCurvatures k hk_smooth hk_ne).curv = k := rfl

/-- Builder for a global `SpecialTimelikeFrenetCurve31` on `ℝ` realizing any smooth nowhere-zero
curvatures $k_1, k_2 : \mathbb{R} \to \mathbb{R}$ in $\mathbb{E}_1^3$. -/
noncomputable def specialTimelikeFrenetCurve31OfCurvatures (k : Fin 2 → ℝ → ℝ)
    (hk_smooth : ∀ j : Fin 2, ContDiff ℝ ∞ (k j))
    (hk_ne : ∀ (s : ℝ) (j : Fin 2), k j s ≠ 0) :
    SpecialTimelikeFrenetCurve31 :=
  { toSpecialFrenetCurve := specialFrenetCurveOfCurvatures 2 1 k hk_smooth hk_ne
    frameSign_eq := rfl }

@[simp]
theorem specialTimelikeFrenetCurve31OfCurvatures_domain (k : Fin 2 → ℝ → ℝ)
    (hk_smooth : ∀ j : Fin 2, ContDiff ℝ ∞ (k j))
    (hk_ne : ∀ (s : ℝ) (j : Fin 2), k j s ≠ 0) :
    (specialTimelikeFrenetCurve31OfCurvatures k hk_smooth hk_ne).domain = Set.univ := rfl

@[simp]
theorem specialTimelikeFrenetCurve31OfCurvatures_curv (k : Fin 2 → ℝ → ℝ)
    (hk_smooth : ∀ j : Fin 2, ContDiff ℝ ∞ (k j))
    (hk_ne : ∀ (s : ℝ) (j : Fin 2), k j s ≠ 0) :
    (specialTimelikeFrenetCurve31OfCurvatures k hk_smooth hk_ne).curv = k := rfl

/-- Builder for a global `SpecialTimelikePlanarCurve` on `ℝ` realizing any smooth nowhere-zero
curvature $k_1 : \mathbb{R} \to \mathbb{R}$ in $\mathbb{E}_1^2$. -/
noncomputable def specialTimelikePlanarCurveOfCurvature (k₁ : ℝ → ℝ)
    (hk_smooth : ContDiff ℝ ∞ k₁) (hk_ne : ∀ s : ℝ, k₁ s ≠ 0) :
    SpecialTimelikePlanarCurve :=
  { toSpecialFrenetCurve := specialFrenetCurveOfCurvatures 1 1 (fun _ ↦ k₁)
      (fun _ ↦ hk_smooth) (fun s _ ↦ hk_ne s)
    frameSign_eq := rfl }

@[simp]
theorem specialTimelikePlanarCurveOfCurvature_domain (k₁ : ℝ → ℝ)
    (hk_smooth : ContDiff ℝ ∞ k₁) (hk_ne : ∀ s : ℝ, k₁ s ≠ 0) :
    (specialTimelikePlanarCurveOfCurvature k₁ hk_smooth hk_ne).domain = Set.univ := rfl

@[simp]
theorem specialTimelikePlanarCurveOfCurvature_curv (k₁ : ℝ → ℝ)
    (hk_smooth : ContDiff ℝ ∞ k₁) (hk_ne : ∀ s : ℝ, k₁ s ≠ 0) (j : Fin 1) :
    (specialTimelikePlanarCurveOfCurvature k₁ hk_smooth hk_ne).curv j = k₁ := rfl

/-- Explicit moving Frenet frame along `timelikeHelix42` in $\mathbb{E}_2^4$. -/
noncomputable def timelikeHelix42Frame (s : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0 => ![-(5 / 3 : ℝ) * Real.sin (3 * s), (5 / 3 : ℝ) * Real.cos (3 * s),
      (4 / 3 : ℝ) * Real.cos ((9 / 4 : ℝ) * s), -(4 / 3 : ℝ) * Real.sin ((9 / 4 : ℝ) * s)]
  | 1 => ![(5 / 4 : ℝ) * Real.cos (3 * s), (5 / 4 : ℝ) * Real.sin (3 * s),
      (3 / 4 : ℝ) * Real.sin ((9 / 4 : ℝ) * s), (3 / 4 : ℝ) * Real.cos ((9 / 4 : ℝ) * s)]
  | 2 => ![(4 / 3 : ℝ) * Real.sin (3 * s), -(4 / 3 : ℝ) * Real.cos (3 * s),
      -(5 / 3 : ℝ) * Real.cos ((9 / 4 : ℝ) * s), (5 / 3 : ℝ) * Real.sin ((9 / 4 : ℝ) * s)]
  | 3 => ![(3 / 4 : ℝ) * Real.cos (3 * s), (3 / 4 : ℝ) * Real.sin (3 * s),
      (5 / 4 : ℝ) * Real.sin ((9 / 4 : ℝ) * s), (5 / 4 : ℝ) * Real.cos ((9 / 4 : ℝ) * s)]

@[simp]
theorem timelikeHelix42Frame_zero (s : ℝ) :
    timelikeHelix42Frame s 0 =
      ![-(5 / 3 : ℝ) * Real.sin (3 * s), (5 / 3 : ℝ) * Real.cos (3 * s),
        (4 / 3 : ℝ) * Real.cos ((9 / 4 : ℝ) * s),
        -(4 / 3 : ℝ) * Real.sin ((9 / 4 : ℝ) * s)] := rfl

@[simp]
theorem timelikeHelix42Frame_one (s : ℝ) :
    timelikeHelix42Frame s 1 =
      ![(5 / 4 : ℝ) * Real.cos (3 * s), (5 / 4 : ℝ) * Real.sin (3 * s),
        (3 / 4 : ℝ) * Real.sin ((9 / 4 : ℝ) * s),
        (3 / 4 : ℝ) * Real.cos ((9 / 4 : ℝ) * s)] := rfl

@[simp]
theorem timelikeHelix42Frame_two (s : ℝ) :
    timelikeHelix42Frame s 2 =
      ![(4 / 3 : ℝ) * Real.sin (3 * s), -(4 / 3 : ℝ) * Real.cos (3 * s),
        -(5 / 3 : ℝ) * Real.cos ((9 / 4 : ℝ) * s),
        (5 / 3 : ℝ) * Real.sin ((9 / 4 : ℝ) * s)] := rfl

@[simp]
theorem timelikeHelix42Frame_three (s : ℝ) :
    timelikeHelix42Frame s 3 =
      ![(3 / 4 : ℝ) * Real.cos (3 * s), (3 / 4 : ℝ) * Real.sin (3 * s),
        (5 / 4 : ℝ) * Real.sin ((9 / 4 : ℝ) * s),
        (5 / 4 : ℝ) * Real.cos ((9 / 4 : ℝ) * s)] := rfl

/-- Explicit closed-form elementary trigonometric $C^\infty$-special timelike Frenet curve in
$\mathbb{E}_2^4$ on `ℝ`, given by
$\mathbf{c}(s) = (\frac{5}{9}\cos(3s), \frac{5}{9}\sin(3s),
  \frac{16}{27}\sin(\frac{9}{4}s), \frac{16}{27}\cos(\frac{9}{4}s))$,
with constant positive rational curvatures $k_1 = 4$, $k_2 = \frac{35}{16}$,
$k_3 = \frac{27}{16}$. -/
noncomputable def timelikeHelix42 : SpecialTimelikeFrenetCurve42 where
  domain := Set.univ
  curve s := ![(5 / 9 : ℝ) * Real.cos (3 * s), (5 / 9 : ℝ) * Real.sin (3 * s),
    (16 / 27 : ℝ) * Real.sin ((9 / 4 : ℝ) * s), (16 / 27 : ℝ) * Real.cos ((9 / 4 : ℝ) * s)]
  frame := timelikeHelix42Frame
  frameSign := semiEuclideanSign 4 2
  curv := ![fun _ ↦ 4, fun _ ↦ (35 / 16 : ℝ), fun _ ↦ (27 / 16 : ℝ)]
  frameSign_eq := rfl
  isOpen_domain := isOpen_univ
  isPreconnected_domain := isPreconnected_univ
  nonempty_domain := Set.univ_nonempty
  contDiffOn_curve := by
    rw [contDiffOn_pi]
    intro j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons] <;>
      fun_prop
  contDiffOn_frame := by
    intro i; rw [contDiffOn_pi]; intro j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        timelikeHelix42Frame_zero, timelikeHelix42Frame_one,
        timelikeHelix42Frame_two, timelikeHelix42Frame_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons] <;>
      fun_prop
  contDiffOn_curv := by
    intro j; fin_cases j <;> exact contDiffOn_const
  isPseudoOrthonormalFrame := by
    intro s _
    refine ⟨isCausalSignVec_semiEuclideanSign 4 2, fun a b ↦ ?_⟩
    have hc1 := Real.cos_sq_add_sin_sq (3 * s)
    have hc2 := Real.cos_sq_add_sin_sq ((9 / 4 : ℝ) * s)
    fin_cases a <;> fin_cases b <;>
      · rw [← semiEuclideanInner_def, semiEuclideanInner_4_2_apply]
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          timelikeHelix42Frame_zero, timelikeHelix42Frame_one,
          timelikeHelix42Frame_two, timelikeHelix42Frame_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons,
          ↓reduceIte, Fin.reduceEq, semiEuclideanSign_4_2_zero, semiEuclideanSign_4_2_one,
          semiEuclideanSign_4_2_two, semiEuclideanSign_4_2_three]
        nlinarith [hc1, hc2]
  hasDerivAt_curve := by
    intro s _
    have h3 : HasDerivAt (fun τ : ℝ ↦ 3 * τ) 3 s := by
      simpa using (hasDerivAt_id s).const_mul (3 : ℝ)
    have h94 : HasDerivAt (fun τ : ℝ ↦ (9 / 4 : ℝ) * τ) (9 / 4 : ℝ) s := by
      simpa using (hasDerivAt_id s).const_mul (9 / 4 : ℝ)
    rw [hasDerivAt_pi]
    intro j
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, timelikeHelix42Frame_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
    · exact (h3.cos.const_mul (5 / 9 : ℝ)).congr_deriv (by ring)
    · exact (h3.sin.const_mul (5 / 9 : ℝ)).congr_deriv (by ring)
    · exact (h94.sin.const_mul (16 / 27 : ℝ)).congr_deriv (by ring)
    · exact (h94.cos.const_mul (16 / 27 : ℝ)).congr_deriv (by ring)
  hasDerivAt_frame := by
    intro s _ i
    have h3 : HasDerivAt (fun τ : ℝ ↦ 3 * τ) 3 s := by
      simpa using (hasDerivAt_id s).const_mul (3 : ℝ)
    have h94 : HasDerivAt (fun τ : ℝ ↦ (9 / 4 : ℝ) * τ) (9 / 4 : ℝ) s := by
      simpa using (hasDerivAt_id s).const_mul (9 / 4 : ℝ)
    rw [hasDerivAt_pi]
    intro j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        timelikeHelix42Frame_zero, timelikeHelix42Frame_one,
        timelikeHelix42Frame_two, timelikeHelix42Frame_three,
        frenetDerivVec_e42_zero, frenetDerivVec_e42_one,
        frenetDerivVec_e42_two, frenetDerivVec_e42_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · exact (h3.sin.const_mul (-(5 / 3 : ℝ))).congr_deriv (by ring)
    · exact (h3.cos.const_mul (5 / 3 : ℝ)).congr_deriv (by ring)
    · exact (h94.cos.const_mul (4 / 3 : ℝ)).congr_deriv (by ring)
    · exact (h94.sin.const_mul (-(4 / 3 : ℝ))).congr_deriv (by ring)
    · exact (h3.cos.const_mul (5 / 4 : ℝ)).congr_deriv (by ring)
    · exact (h3.sin.const_mul (5 / 4 : ℝ)).congr_deriv (by ring)
    · exact (h94.sin.const_mul (3 / 4 : ℝ)).congr_deriv (by ring)
    · exact (h94.cos.const_mul (3 / 4 : ℝ)).congr_deriv (by ring)
    · exact (h3.sin.const_mul (4 / 3 : ℝ)).congr_deriv (by ring)
    · exact (h3.cos.const_mul (-(4 / 3 : ℝ))).congr_deriv (by ring)
    · exact (h94.cos.const_mul (-(5 / 3 : ℝ))).congr_deriv (by ring)
    · exact (h94.sin.const_mul (5 / 3 : ℝ)).congr_deriv (by ring)
    · exact (h3.cos.const_mul (3 / 4 : ℝ)).congr_deriv (by ring)
    · exact (h3.sin.const_mul (3 / 4 : ℝ)).congr_deriv (by ring)
    · exact (h94.sin.const_mul (5 / 4 : ℝ)).congr_deriv (by ring)
    · exact (h94.cos.const_mul (5 / 4 : ℝ)).congr_deriv (by ring)
  curv_ne_zero := by
    intro s _ j
    fin_cases j <;> norm_num

@[simp] theorem timelikeHelix42_domain : timelikeHelix42.domain = Set.univ := rfl
@[simp] theorem timelikeHelix42_curv_zero (s : ℝ) : timelikeHelix42.curv 0 s = 4 := rfl
@[simp] theorem timelikeHelix42_curv_one (s : ℝ) : timelikeHelix42.curv 1 s = 35 / 16 := rfl
@[simp] theorem timelikeHelix42_curv_two (s : ℝ) : timelikeHelix42.curv 2 s = 27 / 16 := rfl

end ExistenceAndModels

end Papers.arxiv_1003_1220

