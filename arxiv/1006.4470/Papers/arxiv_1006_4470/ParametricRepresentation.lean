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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_1006_4470.FrenetCurves

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Parametric Representation of Generalized Spacelike Mannheim Curves in $E_1^4$

Formalization of the parametric representation theorem (Theorem 3.4) from Section 3 of Ersoy,
Tosun, and Matsuda (`arXiv:1006.4470v1`), proved under standard Lean axioms:

1. **Parametric weight and curve definitions**: `mannheimQuadA`, `mannheimQuadQ`, `mannheimQuadN`,
   `mannheimWeight`, positivity characterization `mannheimWeight_pos_iff`, $C^\infty$ smoothness
   `contDiffOn_mannheimWeight`, `parametricMannheimVelocity`, and `parametricMannheimCurve`.
2. **Regularity, smoothness, and Minkowski speed**: derivatives, smoothness, spacelike regularity
   `isSpacelikeCurveOn_parametricMannheimCurve`, and speed
   `minkowskiNorm_deriv_parametricMannheimCurve`.
3. **Intrinsic Frenet step 1–3 formulas**: algebraic Gram-matrix reduction on the unit-speed
   reparametrization `cUnit := unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀`, giving
   explicit formulas for `frenetE1 cUnit`, `frenetK1 cUnit`, `frenetE2 cUnit`, `frenetRem2 cUnit`,
   and `frenetK2 cUnit`, together with causal sign characterizations for `mannheimQuadQ` and
   `mannheimQuadN`.
4. **Curvature relations (Theorem 3.4)**: the universal all-case and all-sign relation
   `curvature_abs_relation_parametricMannheimCurve`, Case 1/Case 3 and Case 2 `|α|` variants, and
   the repaired Case 1 statement `curvature_relation_parametricMannheimCurve_timelikeFourth`
   (`k₁ s = α * (k₁ s ^ 2 + k₂ s ^ 2)` for `0 < α` and `.timelikeFourth`).

## Main declarations

- `Papers.arxiv_1006_4470.mannheimQuadA`, `Papers.arxiv_1006_4470.mannheimQuadQ`,
  `Papers.arxiv_1006_4470.mannheimQuadN`, `Papers.arxiv_1006_4470.mannheimWeight`
- `Papers.arxiv_1006_4470.mannheimWeight_pos_iff`,
  `Papers.arxiv_1006_4470.contDiffOn_mannheimWeight`
- `Papers.arxiv_1006_4470.parametricMannheimVelocity`,
  `Papers.arxiv_1006_4470.parametricMannheimCurve`
- `Papers.arxiv_1006_4470.isSpacelikeCurveOn_parametricMannheimCurve`,
  `Papers.arxiv_1006_4470.minkowskiNorm_deriv_parametricMannheimCurve`
- `Papers.arxiv_1006_4470.frenetK1_unitSpeedReparam_parametricMannheimCurve`,
  `Papers.arxiv_1006_4470.frenetK2_unitSpeedReparam_parametricMannheimCurve`
- `Papers.arxiv_1006_4470.curvature_abs_relation_parametricMannheimCurve`,
  `Papers.arxiv_1006_4470.curvature_relation_parametricMannheimCurve_timelikeFourth`

## Source correspondence

- `main.tex` (`arXiv:1006.4470v1`), Section 3, Theorem 3.4 and its
  proof (lines 887–1276; equations `(3.16)`–`(3.26)`).

## Formalization notes

1. In `main.tex` lines 969–971, the speed of the parametric curve is written
   `\|\dot{\mathbf{c}}(u)\| = \alpha f(u)\sqrt{1 + g^2(u) + h^2(u)}` without absolute value on
   `α`, and likewise lines 1020 and 1233 drop `|α|` in `\varphi'` and `k_1`. Because
   `\|\dot{\mathbf{c}}(u)\| > 0` and `f(u) > 0`, the speed is
   `|α| f(u) \sqrt{1 + g^2(u) + h^2(u)}`, which yields `k_1 = |α|(k_1^2 + k_2^2)` in Case 1 when
   `α < 0`. Assuming `0 < α` restores `k_1 = α(k_1^2 + k_2^2)`
   (`curvature_relation_parametricMannheimCurve_timelikeFourth`), while
   `curvature_abs_relation_parametricMannheimCurve` holds for all `α ≠ 0` and all causal cases.
2. In `main.tex` lines 891–892 and 1272–1275, the surrounding prose specifies Case 1 (timelike
   second binormal `e_4`, i.e., `.timelikeFourth` with `μ_1 = μ_2 = -1`), whereas the formal
   statement of Theorem 3.4 in lines 894–934 omits this causal-case hypothesis (and line 1114
   claims `⟨e_2, e_2⟩ = 1` unconditionally without restricting to `Q > 0`). In Case 2
   (`.timelikeThird`, where `e_2` is spacelike and `e_3` is timelike), the same formula yields
   `k_1 = |α| |k_1^2 - k_2^2|` (`curvature_abs_relation_parametricMannheimCurve_timelikeThird`).
-/

@[expose] public section

open scoped BigOperators ContDiff Topology
open PseudoEuclidean

namespace Papers.arxiv_1006_4470

/-! ### 1. Auxiliary Quadratic Invariants and Parametric Weight -/

section WeightDefinitions

/-- Auxiliary positive quadratic expression `1 + g(u)^2 + h(u)^2`. -/
noncomputable def mannheimQuadA (g h : ℝ → ℝ) (u : ℝ) : ℝ := 1 + g u ^ 2 + h u ^ 2
lemma mannheimQuadA_def (g h : ℝ → ℝ) (u : ℝ) :
    mannheimQuadA g h u = 1 + g u ^ 2 + h u ^ 2 := rfl
@[simp, grind =] lemma mannheimQuadA_apply (g h : ℝ → ℝ) (u : ℝ) :
    mannheimQuadA g h u = 1 + g u ^ 2 + h u ^ 2 := rfl

/-- Auxiliary quadratic expression `Q(u) = -A + A C - B^2` controlling the norm of `e_1'(s)`. -/
noncomputable def mannheimQuadQ (g h : ℝ → ℝ) (u : ℝ) : ℝ :=
  -1 - g u ^ 2 - h u ^ 2 + deriv g u ^ 2 + deriv h u ^ 2 +
    (deriv g u * h u - g u * deriv h u) ^ 2
lemma mannheimQuadQ_def (g h : ℝ → ℝ) (u : ℝ) :
    mannheimQuadQ g h u = -1 - g u ^ 2 - h u ^ 2 + deriv g u ^ 2 + deriv h u ^ 2 +
      (deriv g u * h u - g u * deriv h u) ^ 2 := rfl
@[simp, grind =] lemma mannheimQuadQ_apply (g h : ℝ → ℝ) (u : ℝ) :
    mannheimQuadQ g h u = -1 - g u ^ 2 - h u ^ 2 + deriv g u ^ 2 + deriv h u ^ 2 +
      (deriv g u * h u - g u * deriv h u) ^ 2 := rfl

/-- Auxiliary second-order expression `N(u)` entering `k_2(s)^2`. -/
noncomputable def mannheimQuadN (g h : ℝ → ℝ) (u : ℝ) : ℝ :=
  (g u - deriv (deriv g) u) ^ 2 + (h u - deriv (deriv h) u) ^ 2 -
    ((g u * deriv h u - deriv g u * h u) +
      (deriv g u * deriv (deriv h) u - deriv (deriv g) u * deriv h u)) ^ 2 +
    (g u * deriv (deriv h) u - deriv (deriv g) u * h u) ^ 2
lemma mannheimQuadN_def (g h : ℝ → ℝ) (u : ℝ) :
    mannheimQuadN g h u = (g u - deriv (deriv g) u) ^ 2 + (h u - deriv (deriv h) u) ^ 2 -
      ((g u * deriv h u - deriv g u * h u) +
        (deriv g u * deriv (deriv h) u - deriv (deriv g) u * deriv h u)) ^ 2 +
      (g u * deriv (deriv h) u - deriv (deriv g) u * h u) ^ 2 := rfl
@[simp, grind =] lemma mannheimQuadN_apply (g h : ℝ → ℝ) (u : ℝ) :
    mannheimQuadN g h u = (g u - deriv (deriv g) u) ^ 2 + (h u - deriv (deriv h) u) ^ 2 -
      ((g u * deriv h u - deriv g u * h u) +
        (deriv g u * deriv (deriv h) u - deriv (deriv g) u * deriv h u)) ^ 2 +
      (g u * deriv (deriv h) u - deriv (deriv g) u * h u) ^ 2 := rfl

/-- Strict positivity `0 < mannheimQuadA g h u` everywhere. -/
theorem mannheimQuadA_pos (g h : ℝ → ℝ) (u : ℝ) : 0 < mannheimQuadA g h u := by
  rw [mannheimQuadA_apply]; positivity

/-- Parametric density weight `f(u)` of a generalized spacelike Mannheim curve in $E_1^4$. -/
noncomputable def mannheimWeight (g h : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 + g u ^ 2 + h u ^ 2) ^ (-(3 : ℝ) / 2) *
  |-1 - g u ^ 2 - h u ^ 2 + deriv g u ^ 2 + deriv h u ^ 2 +
    (deriv g u * h u - g u * deriv h u) ^ 2| ^ (-(5 : ℝ) / 2) *
  |(-1 - g u ^ 2 - h u ^ 2 + deriv g u ^ 2 + deriv h u ^ 2 +
      (deriv g u * h u - g u * deriv h u) ^ 2) ^ 3 -
    (1 + g u ^ 2 + h u ^ 2) ^ 3 *
      ((g u - deriv (deriv g) u) ^ 2 + (h u - deriv (deriv h) u) ^ 2 -
        ((g u * deriv h u - deriv g u * h u) +
          (deriv g u * deriv (deriv h) u - deriv (deriv g) u * deriv h u)) ^ 2 +
        (g u * deriv (deriv h) u - deriv (deriv g) u * h u) ^ 2)|

lemma mannheimWeight_def (g h : ℝ → ℝ) (u : ℝ) :
    mannheimWeight g h u =
      (1 + g u ^ 2 + h u ^ 2) ^ (-(3 : ℝ) / 2) *
      |-1 - g u ^ 2 - h u ^ 2 + deriv g u ^ 2 + deriv h u ^ 2 +
        (deriv g u * h u - g u * deriv h u) ^ 2| ^ (-(5 : ℝ) / 2) *
      |(-1 - g u ^ 2 - h u ^ 2 + deriv g u ^ 2 + deriv h u ^ 2 +
          (deriv g u * h u - g u * deriv h u) ^ 2) ^ 3 -
        (1 + g u ^ 2 + h u ^ 2) ^ 3 *
          ((g u - deriv (deriv g) u) ^ 2 + (h u - deriv (deriv h) u) ^ 2 -
            ((g u * deriv h u - deriv g u * h u) +
              (deriv g u * deriv (deriv h) u - deriv (deriv g) u * deriv h u)) ^ 2 +
            (g u * deriv (deriv h) u - deriv (deriv g) u * h u) ^ 2)| := rfl

/-- Compact representation of `mannheimWeight g h u` in terms of `mannheimQuadA`, `mannheimQuadQ`,
and `mannheimQuadN`. -/
theorem mannheimWeight_eq_quad (g h : ℝ → ℝ) (u : ℝ) :
    mannheimWeight g h u =
      mannheimQuadA g h u ^ (-(3 : ℝ) / 2) * |mannheimQuadQ g h u| ^ (-(5 : ℝ) / 2) *
        |mannheimQuadQ g h u ^ 3 - mannheimQuadA g h u ^ 3 * mannheimQuadN g h u| := rfl

/-- Positivity characterization of `mannheimWeight g h u` via nonvanishing of `mannheimQuadQ` and
`mannheimQuadQ g h u ^ 3 - mannheimQuadA g h u ^ 3 * mannheimQuadN g h u`. -/
theorem mannheimWeight_pos_iff (g h : ℝ → ℝ) (u : ℝ) :
    0 < mannheimWeight g h u ↔
      mannheimQuadQ g h u ≠ 0 ∧
        mannheimQuadQ g h u ^ 3 - mannheimQuadA g h u ^ 3 * mannheimQuadN g h u ≠ 0 := by
  rw [mannheimWeight_eq_quad]
  refine ⟨fun hpos ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩, fun ⟨hq_ne, hd_ne⟩ ↦
      mul_pos (mul_pos (Real.rpow_pos_of_pos (mannheimQuadA_pos g h u) _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hq_ne) _)) (abs_pos.mpr hd_ne)⟩
  · rw [h0, abs_zero, Real.zero_rpow (by norm_num), mul_zero, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  · rw [h0, abs_zero, mul_zero] at hpos; exact lt_irrefl 0 hpos

/-- Smoothness (`ContDiffOn ℝ ∞`) of `mannheimQuadA g h` on `I`. -/
theorem contDiffOn_mannheimQuadA {g h : ℝ → ℝ} {I : Set ℝ}
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I) :
    ContDiffOn ℝ ∞ (mannheimQuadA g h) I :=
  (((contDiffOn_const (c := (1 : ℝ))).add (hg.pow 2)).add (hh.pow 2)).congr fun u _ ↦ by
    rw [mannheimQuadA_apply]

/-- Smoothness (`ContDiffOn ℝ ∞`) of `mannheimQuadQ g h` on an open set `I`. -/
theorem contDiffOn_mannheimQuadQ {g h : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I) :
    ContDiffOn ℝ ∞ (mannheimQuadQ g h) I := by
  have hdg : ContDiffOn ℝ ∞ (deriv g) I := hg.deriv_of_isOpen hI_open (by simp)
  have hdh : ContDiffOn ℝ ∞ (deriv h) I := hh.deriv_of_isOpen hI_open (by simp)
  exact ((((((contDiffOn_const (c := (-1 : ℝ))).sub (hg.pow 2)).sub (hh.pow 2)).add
    (hdg.pow 2)).add (hdh.pow 2)).add (((hdg.mul hh).sub (hg.mul hdh)).pow 2)).congr
    fun u _ ↦ by rw [mannheimQuadQ_apply]

/-- Smoothness (`ContDiffOn ℝ ∞`) of `mannheimQuadN g h` on an open set `I`. -/
theorem contDiffOn_mannheimQuadN {g h : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I) :
    ContDiffOn ℝ ∞ (mannheimQuadN g h) I := by
  have hdg : ContDiffOn ℝ ∞ (deriv g) I := hg.deriv_of_isOpen hI_open (by simp)
  have hdh : ContDiffOn ℝ ∞ (deriv h) I := hh.deriv_of_isOpen hI_open (by simp)
  have hddg : ContDiffOn ℝ ∞ (deriv (deriv g)) I := hdg.deriv_of_isOpen hI_open (by simp)
  have hddh : ContDiffOn ℝ ∞ (deriv (deriv h)) I := hdh.deriv_of_isOpen hI_open (by simp)
  exact (((((hg.sub hddg).pow 2).add ((hh.sub hddh).pow 2)).sub
    ((((hg.mul hdh).sub (hdg.mul hh)).add ((hdg.mul hddh).sub (hddg.mul hdh))).pow 2)).add
    (((hg.mul hddh).sub (hddg.mul hh)).pow 2)).congr fun u _ ↦ by rw [mannheimQuadN_apply]

private lemma contDiffAt_abs_of_ne_zero {q : ℝ → ℝ} {u : ℝ}
    (hq : ContDiffAt ℝ ∞ q u) (hne : q u ≠ 0) :
    ContDiffAt ℝ ∞ (fun t ↦ |q t|) u := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hq.neg.congr_of_eventuallyEq ?_
    filter_upwards [hq.continuousAt.eventually (gt_mem_nhds hlt)] with t ht using abs_of_neg ht
  · refine hq.congr_of_eventuallyEq ?_
    filter_upwards [hq.continuousAt.eventually (lt_mem_nhds hgt)] with t ht using abs_of_pos ht

/-- Smoothness (`ContDiffOn ℝ ∞`) of `mannheimWeight g h` on an open set `I` where
`0 < mannheimWeight g h u`. -/
theorem contDiffOn_mannheimWeight {g h : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ u ∈ I, 0 < mannheimWeight g h u) :
    ContDiffOn ℝ ∞ (mannheimWeight g h) I := by
  have hA_cd := contDiffOn_mannheimQuadA hg hh
  have hQ_cd := contDiffOn_mannheimQuadQ hI_open hg hh
  have hN_cd := contDiffOn_mannheimQuadN hI_open hg hh
  have hD_cd := (hQ_cd.pow 3).sub ((hA_cd.pow 3).mul hN_cd)
  refine ContDiffOn.congr (fun u hu ↦ ?_) fun u _ ↦ mannheimWeight_eq_quad g h u
  obtain ⟨hq_ne, hd_ne⟩ := (mannheimWeight_pos_iff g h u).mp (hf_pos u hu)
  exact ((((hA_cd.contDiffAt (hI_open.mem_nhds hu)).rpow_const_of_ne
    (mannheimQuadA_pos g h u).ne' (p := -(3 : ℝ) / 2)).mul
    ((contDiffAt_abs_of_ne_zero (hQ_cd.contDiffAt (hI_open.mem_nhds hu))
      hq_ne).rpow_const_of_ne (abs_ne_zero.mpr hq_ne) (p := -(5 : ℝ) / 2))).mul
    (contDiffAt_abs_of_ne_zero (hD_cd.contDiffAt (hI_open.mem_nhds hu)) hd_ne)).contDiffWithinAt

/-- Velocity vector field `c'(u)` of the parametric generalized Mannheim curve in $E_1^4$. -/
noncomputable def parametricMannheimVelocity (α : ℝ) (g h : ℝ → ℝ) (u : ℝ) : Fin 4 → ℝ :=
  ![α * mannheimWeight g h u * Real.sinh u,
    α * mannheimWeight g h u * Real.cosh u,
    α * mannheimWeight g h u * g u,
    α * mannheimWeight g h u * h u]

lemma parametricMannheimVelocity_def (α : ℝ) (g h : ℝ → ℝ) (u : ℝ) :
    parametricMannheimVelocity α g h u =
      ![α * mannheimWeight g h u * Real.sinh u,
        α * mannheimWeight g h u * Real.cosh u,
        α * mannheimWeight g h u * g u,
        α * mannheimWeight g h u * h u] := rfl

@[simp, grind =] lemma parametricMannheimVelocity_zero (α : ℝ) (g h : ℝ → ℝ) (u : ℝ) :
    parametricMannheimVelocity α g h u 0 = α * mannheimWeight g h u * Real.sinh u := rfl
@[simp, grind =] lemma parametricMannheimVelocity_one (α : ℝ) (g h : ℝ → ℝ) (u : ℝ) :
    parametricMannheimVelocity α g h u 1 = α * mannheimWeight g h u * Real.cosh u := rfl
@[simp, grind =] lemma parametricMannheimVelocity_two (α : ℝ) (g h : ℝ → ℝ) (u : ℝ) :
    parametricMannheimVelocity α g h u 2 = α * mannheimWeight g h u * g u := rfl
@[simp, grind =] lemma parametricMannheimVelocity_three (α : ℝ) (g h : ℝ → ℝ) (u : ℝ) :
    parametricMannheimVelocity α g h u 3 = α * mannheimWeight g h u * h u := rfl

/-- Coordinatewise integral parametric curve
`u ↦ ∫ t in u₀..u, parametricMannheimVelocity α g h t i` in $E_1^4$. -/
noncomputable def parametricMannheimCurve (α : ℝ) (g h : ℝ → ℝ) (u₀ u : ℝ) : Fin 4 → ℝ :=
  fun i ↦ ∫ t in u₀..u, parametricMannheimVelocity α g h t i

lemma parametricMannheimCurve_def (α : ℝ) (g h : ℝ → ℝ) (u₀ u : ℝ) :
    parametricMannheimCurve α g h u₀ u =
      fun i ↦ ∫ t in u₀..u, parametricMannheimVelocity α g h t i := rfl

@[simp, grind =] lemma parametricMannheimCurve_apply (α : ℝ) (g h : ℝ → ℝ) (u₀ u : ℝ)
    (i : Fin 4) :
    parametricMannheimCurve α g h u₀ u i =
      ∫ t in u₀..u, parametricMannheimVelocity α g h t i := rfl

end WeightDefinitions

/-! ### 2. Regularity, Smoothness, and Minkowski Speed of the Parametric Curve -/

section RegularityAndSpeed

/-- Smoothness (`ContDiffOn ℝ ∞`) of `parametricMannheimVelocity α g h` on an open set `I`. -/
theorem contDiffOn_parametricMannheimVelocity (α : ℝ) {g h : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ u ∈ I, 0 < mannheimWeight g h u) :
    ContDiffOn ℝ ∞ (parametricMannheimVelocity α g h) I := by
  have hf_cd := (contDiffOn_const (c := α)).mul (contDiffOn_mannheimWeight hI_open hg hh hf_pos)
  refine contDiffOn_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact (hf_cd.mul Real.contDiff_sinh.contDiffOn).congr fun u _ ↦ by simp
  · exact (hf_cd.mul Real.contDiff_cosh.contDiffOn).congr fun u _ ↦ by simp
  · exact (hf_cd.mul hg).congr fun u _ ↦ by simp
  · exact (hf_cd.mul hh).congr fun u _ ↦ by simp

/-- Fundamental theorem of calculus for `parametricMannheimCurve α g h u₀` on an open convex
domain `I`. -/
theorem hasDerivAt_parametricMannheimCurve (α : ℝ) {g h : ℝ → ℝ} {I : Set ℝ} {u₀ u : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t) (hu : u ∈ I) :
    HasDerivAt (parametricMannheimCurve α g h u₀) (parametricMannheimVelocity α g h u) u := by
  have hv_cont := (contDiffOn_parametricMannheimVelocity α hI_open hg hh hf_pos).continuousOn
  rw [hasDerivAt_pi]
  intro i
  have hi_cont : ContinuousOn (fun t ↦ parametricMannheimVelocity α g h t i) I :=
    (continuous_apply i).comp_continuousOn hv_cont
  exact intervalIntegral.integral_hasDerivAt_right
    ((hi_cont.mono (hI_conv.ordConnected.uIcc_subset hu₀ hu)).intervalIntegrable)
    (hi_cont.stronglyMeasurableAtFilter hI_open u hu) (hi_cont.continuousAt (hI_open.mem_nhds hu))

/-- Pointwise derivative of `parametricMannheimCurve α g h u₀` on `I`. -/
theorem deriv_parametricMannheimCurve (α : ℝ) {g h : ℝ → ℝ} {I : Set ℝ} {u₀ u : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t) (hu : u ∈ I) :
    deriv (parametricMannheimCurve α g h u₀) u = parametricMannheimVelocity α g h u :=
  (hasDerivAt_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos hu).deriv

/-- Smoothness (`ContDiffOn ℝ ∞`) of `parametricMannheimCurve α g h u₀` on `I`. -/
theorem contDiffOn_parametricMannheimCurve (α : ℝ) {g h : ℝ → ℝ} {I : Set ℝ} {u₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t) :
    ContDiffOn ℝ ∞ (parametricMannheimCurve α g h u₀) I := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen hI_open]
  exact ⟨fun u hu ↦
      (hasDerivAt_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos hu).differentiableAt
        |>.differentiableWithinAt,
    (contDiffOn_parametricMannheimVelocity α hI_open hg hh hf_pos).congr fun u hu ↦
      deriv_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos hu⟩

/-- Minkowski inner product of `parametricMannheimVelocity α g h u` with itself. -/
theorem minkowskiInner_parametricMannheimVelocity_self (α : ℝ) (g h : ℝ → ℝ) (u : ℝ) :
    minkowskiInner (parametricMannheimVelocity α g h u) (parametricMannheimVelocity α g h u) =
      α ^ 2 * mannheimWeight g h u ^ 2 * mannheimQuadA g h u := by
  rw [minkowskiInner_apply, parametricMannheimVelocity_zero, parametricMannheimVelocity_one,
    parametricMannheimVelocity_two, parametricMannheimVelocity_three, mannheimQuadA_apply]
  linear_combination (α * mannheimWeight g h u) ^ 2 * Real.cosh_sq_sub_sinh_sq u

/-- Regularity as a spacelike curve on `I` when `α ≠ 0` and `0 < mannheimWeight g h u`. -/
theorem isSpacelikeCurveOn_parametricMannheimCurve {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ} {u₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ u ∈ I, 0 < mannheimWeight g h u) :
    IsSpacelikeCurveOn (parametricMannheimCurve α g h u₀) I := fun u hu ↦ by
  rw [deriv_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos hu,
    minkowskiInner_parametricMannheimVelocity_self]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hα) (sq_pos_of_ne_zero (hf_pos u hu).ne'))
    (mannheimQuadA_pos g h u)

/-- Exact Minkowski speed `‖c'(u)‖ = |α| * mannheimWeight g h u * √(mannheimQuadA g h u)` on `I`. -/
theorem minkowskiNorm_deriv_parametricMannheimCurve (α : ℝ) {g h : ℝ → ℝ} {I : Set ℝ} {u₀ u : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t) (hu : u ∈ I) :
    minkowskiNorm (deriv (parametricMannheimCurve α g h u₀) u) =
      |α| * mannheimWeight g h u * Real.sqrt (mannheimQuadA g h u) := by
  rw [deriv_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos hu, minkowskiNorm_def,
    signedNorm_def, ← minkowskiInner_def, minkowskiInner_parametricMannheimVelocity_self]
  have hnn1 : (0 : ℝ) ≤ α ^ 2 * mannheimWeight g h u ^ 2 := by positivity
  have hnn2 : (0 : ℝ) ≤ mannheimQuadA g h u := (mannheimQuadA_pos g h u).le
  rw [abs_of_nonneg (mul_nonneg hnn1 hnn2), Real.sqrt_mul hnn1, ← mul_pow,
    Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (hf_pos u hu)]

end RegularityAndSpeed

/-! ### 3. Algebraic Reduction and Intrinsic Step 1–3 Frenet Formulas -/

section FrenetComputation

private noncomputable def basisDir (g h : ℝ → ℝ) (u : ℝ) : Fin 4 → ℝ :=
  ![Real.sinh u, Real.cosh u, g u, h u]
private noncomputable def basisDir' (g h : ℝ → ℝ) (u : ℝ) : Fin 4 → ℝ :=
  ![Real.cosh u, Real.sinh u, deriv g u, deriv h u]
private noncomputable def basisDir'' (g h : ℝ → ℝ) (u : ℝ) : Fin 4 → ℝ :=
  ![Real.sinh u, Real.cosh u, deriv (deriv g) u, deriv (deriv h) u]
private noncomputable def quadB (g h : ℝ → ℝ) (u : ℝ) : ℝ := g u * deriv g u + h u * deriv h u
private noncomputable def quadC (g h : ℝ → ℝ) (u : ℝ) : ℝ := deriv g u ^ 2 + deriv h u ^ 2
private noncomputable def quadD (g h : ℝ → ℝ) (u : ℝ) : ℝ :=
  g u * deriv (deriv g) u + h u * deriv (deriv h) u
private noncomputable def quadE (g h : ℝ → ℝ) (u : ℝ) : ℝ :=
  deriv g u * deriv (deriv g) u + deriv h u * deriv (deriv h) u
private noncomputable def quadF (g h : ℝ → ℝ) (u : ℝ) : ℝ :=
  deriv (deriv g) u ^ 2 + deriv (deriv h) u ^ 2
private noncomputable def orthVecY (g h : ℝ → ℝ) (u : ℝ) : Fin 4 → ℝ :=
  mannheimQuadA g h u • basisDir' g h u - quadB g h u • basisDir g h u
private noncomputable def orthVecZ (g h : ℝ → ℝ) (u : ℝ) : Fin 4 → ℝ :=
  basisDir'' g h u - ((1 + quadD g h u) / mannheimQuadA g h u) • basisDir g h u -
    ((mannheimQuadA g h u * quadE g h u - quadB g h u * (1 + quadD g h u)) /
      (mannheimQuadA g h u * mannheimQuadQ g h u)) • orthVecY g h u

private lemma basisDir_contDiffOn {g h : ℝ → ℝ} {I : Set ℝ}
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I) : ContDiffOn ℝ ∞ (basisDir g h) I :=
  contDiffOn_pi.mpr fun i ↦ by
    fin_cases i; exacts [Real.contDiff_sinh.contDiffOn, Real.contDiff_cosh.contDiffOn, hg, hh]

private lemma hasDerivAt_basisDir {g h : ℝ → ℝ} {I : Set ℝ} {u : ℝ} (hI_open : IsOpen I)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I) (hu : u ∈ I) :
    HasDerivAt (basisDir g h) (basisDir' g h u) u :=
  hasDerivAt_pi.mpr fun i ↦ by
    fin_cases i; exacts [Real.hasDerivAt_sinh u, Real.hasDerivAt_cosh u,
      ((hg.contDiffAt (hI_open.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt,
      ((hh.contDiffAt (hI_open.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt]

private lemma hasDerivAt_basisDir' {g h : ℝ → ℝ} {I : Set ℝ} {u : ℝ} (hI_open : IsOpen I)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I) (hu : u ∈ I) :
    HasDerivAt (basisDir' g h) (basisDir'' g h u) u := by
  have hdg_cd : ContDiffOn ℝ ∞ (deriv g) I := hg.deriv_of_isOpen hI_open (by simp)
  have hdh_cd : ContDiffOn ℝ ∞ (deriv h) I := hh.deriv_of_isOpen hI_open (by simp)
  have hddg := ((hdg_cd.contDiffAt (hI_open.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
  have hddh := ((hdh_cd.contDiffAt (hI_open.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i; exacts [Real.hasDerivAt_cosh u, Real.hasDerivAt_sinh u, hddg, hddh]

private lemma gram_X_X (g h : ℝ → ℝ) (u : ℝ) :
    minkowskiInner (basisDir g h u) (basisDir g h u) = mannheimQuadA g h u := by
  rw [minkowskiInner_apply, mannheimQuadA_apply]
  change -(Real.sinh u) * Real.sinh u + Real.cosh u * Real.cosh u + g u * g u + h u * h u = _
  linear_combination Real.cosh_sq_sub_sinh_sq u

private lemma gram_X_X' (g h : ℝ → ℝ) (u : ℝ) :
    minkowskiInner (basisDir g h u) (basisDir' g h u) = quadB g h u := by
  rw [minkowskiInner_apply]
  change -(Real.sinh u) * Real.cosh u + Real.cosh u * Real.sinh u +
    g u * deriv g u + h u * deriv h u = g u * deriv g u + h u * deriv h u; ring

private lemma gram_X'_X' (g h : ℝ → ℝ) (u : ℝ) :
    minkowskiInner (basisDir' g h u) (basisDir' g h u) = -1 + quadC g h u := by
  rw [minkowskiInner_apply]
  change -(Real.cosh u) * Real.cosh u + Real.sinh u * Real.sinh u +
    deriv g u * deriv g u + deriv h u * deriv h u = -1 + (deriv g u ^ 2 + deriv h u ^ 2)
  linear_combination -(Real.cosh_sq_sub_sinh_sq u)

private lemma gram_X_X'' (g h : ℝ → ℝ) (u : ℝ) :
    minkowskiInner (basisDir g h u) (basisDir'' g h u) = 1 + quadD g h u := by
  rw [minkowskiInner_apply]
  change -(Real.sinh u) * Real.sinh u + Real.cosh u * Real.cosh u +
    g u * deriv (deriv g) u + h u * deriv (deriv h) u =
    1 + (g u * deriv (deriv g) u + h u * deriv (deriv h) u)
  linear_combination Real.cosh_sq_sub_sinh_sq u

private lemma gram_X'_X'' (g h : ℝ → ℝ) (u : ℝ) :
    minkowskiInner (basisDir' g h u) (basisDir'' g h u) = quadE g h u := by
  rw [minkowskiInner_apply]
  change -(Real.cosh u) * Real.sinh u + Real.sinh u * Real.cosh u +
    deriv g u * deriv (deriv g) u + deriv h u * deriv (deriv h) u =
    deriv g u * deriv (deriv g) u + deriv h u * deriv (deriv h) u; ring

private lemma gram_X''_X'' (g h : ℝ → ℝ) (u : ℝ) :
    minkowskiInner (basisDir'' g h u) (basisDir'' g h u) = 1 + quadF g h u := by
  rw [minkowskiInner_apply]
  change -(Real.sinh u) * Real.sinh u + Real.cosh u * Real.cosh u +
    deriv (deriv g) u * deriv (deriv g) u + deriv (deriv h) u * deriv (deriv h) u =
    1 + (deriv (deriv g) u ^ 2 + deriv (deriv h) u ^ 2)
  linear_combination Real.cosh_sq_sub_sinh_sq u

private lemma quadQ_poly (g h : ℝ → ℝ) (u : ℝ) :
    mannheimQuadQ g h u =
      -mannheimQuadA g h u + mannheimQuadA g h u * quadC g h u - quadB g h u ^ 2 := by
  rw [mannheimQuadQ_apply, mannheimQuadA_apply]; dsimp only [quadB, quadC]; ring

private lemma quadN_poly (g h : ℝ → ℝ) (u : ℝ) :
    mannheimQuadQ g h u * (1 + quadF g h u) + (1 - quadC g h u) * (1 + quadD g h u) ^ 2 +
      2 * quadB g h u * quadE g h u * (1 + quadD g h u) -
      mannheimQuadA g h u * quadE g h u ^ 2 = -mannheimQuadN g h u := by
  rw [mannheimQuadQ_apply, mannheimQuadN_apply, mannheimQuadA_apply]
  dsimp only [quadB, quadC, quadD, quadE, quadF]; ring

private lemma inner_X_Y (g h : ℝ → ℝ) (u : ℝ) :
    minkowskiInner (basisDir g h u) (orthVecY g h u) = 0 := by
  rw [orthVecY, minkowskiInner_def, signedInner_sub_right, signedInner_smul_right,
    signedInner_smul_right, ← minkowskiInner_def, ← minkowskiInner_def, gram_X_X', gram_X_X]; ring

private lemma inner_Y_Y (g h : ℝ → ℝ) (u : ℝ) :
    minkowskiInner (orthVecY g h u) (orthVecY g h u) =
      mannheimQuadA g h u * mannheimQuadQ g h u := by
  rw [orthVecY, minkowskiInner_def, signedInner_sub_left, signedInner_sub_right,
    signedInner_sub_right, signedInner_smul_left, signedInner_smul_left,
    signedInner_smul_left, signedInner_smul_left, signedInner_smul_right,
    signedInner_smul_right, signedInner_smul_right, signedInner_smul_right,
    ← minkowskiInner_def, ← minkowskiInner_def, ← minkowskiInner_def, ← minkowskiInner_def,
    minkowskiInner_comm (basisDir' g h u) (basisDir g h u),
    gram_X'_X', gram_X_X', gram_X_X, quadQ_poly]; ring

private lemma inner_Y_X'' (g h : ℝ → ℝ) (u : ℝ) :
    minkowskiInner (orthVecY g h u) (basisDir'' g h u) =
      mannheimQuadA g h u * quadE g h u - quadB g h u * (1 + quadD g h u) := by
  rw [orthVecY, minkowskiInner_def, signedInner_sub_left, signedInner_smul_left,
    signedInner_smul_left, ← minkowskiInner_def, ← minkowskiInner_def, gram_X'_X'', gram_X_X'']

private lemma inner_X_Z (g h : ℝ → ℝ) (u : ℝ) :
    minkowskiInner (basisDir g h u) (orthVecZ g h u) = 0 := by
  have hA : mannheimQuadA g h u ≠ 0 := (mannheimQuadA_pos g h u).ne'
  rw [orthVecZ, minkowskiInner_def, signedInner_sub_right, signedInner_sub_right,
    signedInner_smul_right, signedInner_smul_right, ← minkowskiInner_def, ← minkowskiInner_def,
    ← minkowskiInner_def, gram_X_X'', gram_X_X, inner_X_Y]
  field_simp [hA]; ring

private lemma inner_Y_Z {g h : ℝ → ℝ} {u : ℝ} (hQ : mannheimQuadQ g h u ≠ 0) :
    minkowskiInner (orthVecY g h u) (orthVecZ g h u) = 0 := by
  have hA : mannheimQuadA g h u ≠ 0 := (mannheimQuadA_pos g h u).ne'
  rw [orthVecZ, minkowskiInner_def, signedInner_sub_right, signedInner_sub_right,
    signedInner_smul_right, signedInner_smul_right, ← minkowskiInner_def, ← minkowskiInner_def,
    ← minkowskiInner_def, inner_Y_X'', minkowskiInner_comm (orthVecY g h u) (basisDir g h u),
    inner_X_Y, inner_Y_Y]
  field_simp [hA, hQ]; ring

private lemma inner_Z_Z {g h : ℝ → ℝ} {u : ℝ} (hQ : mannheimQuadQ g h u ≠ 0) :
    minkowskiInner (orthVecZ g h u) (orthVecZ g h u) =
      -mannheimQuadN g h u / mannheimQuadQ g h u := by
  have hA : mannheimQuadA g h u ≠ 0 := (mannheimQuadA_pos g h u).ne'
  let α₁ : ℝ := (1 + quadD g h u) / mannheimQuadA g h u
  let α₂ : ℝ := (mannheimQuadA g h u * quadE g h u - quadB g h u * (1 + quadD g h u)) /
    (mannheimQuadA g h u * mannheimQuadQ g h u)
  have hZ : orthVecZ g h u = basisDir'' g h u - α₁ • basisDir g h u - α₂ • orthVecY g h u := rfl
  have hZZ : minkowskiInner (orthVecZ g h u) (orthVecZ g h u) =
      minkowskiInner (basisDir'' g h u) (orthVecZ g h u) := by
    conv_lhs => arg 1; rw [hZ]
    rw [minkowskiInner_def, signedInner_sub_left, signedInner_sub_left,
      signedInner_smul_left, signedInner_smul_left, ← minkowskiInner_def, ← minkowskiInner_def,
      ← minkowskiInner_def, inner_X_Z, inner_Y_Z hQ]; ring
  rw [hZZ, hZ, minkowskiInner_def, signedInner_sub_right, signedInner_sub_right,
    signedInner_smul_right, signedInner_smul_right, ← minkowskiInner_def, ← minkowskiInner_def,
    ← minkowskiInner_def, gram_X''_X'', minkowskiInner_comm (basisDir'' g h u) (basisDir g h u),
    gram_X_X'', minkowskiInner_comm (basisDir'' g h u) (orthVecY g h u), inner_Y_X'']
  dsimp only [α₁, α₂]
  have hnum : (1 + quadF g h u) * (mannheimQuadA g h u * mannheimQuadQ g h u) -
      (1 + quadD g h u) * mannheimQuadQ g h u * (1 + quadD g h u) -
      (mannheimQuadA g h u * quadE g h u - quadB g h u * (1 + quadD g h u)) ^ 2 =
      -mannheimQuadA g h u * mannheimQuadN g h u := by
    linear_combination mannheimQuadA g h u * quadN_poly g h u -
      (1 + quadD g h u) ^ 2 * quadQ_poly g h u
  field_simp [hA, hQ]; linear_combination hnum

private lemma orthVecY_contDiffOn {g h : ℝ → ℝ} {I : Set ℝ} (hI_open : IsOpen I)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I) :
    ContDiffOn ℝ ∞ (orthVecY g h) I := by
  have hA_cd := contDiffOn_mannheimQuadA hg hh
  have hdg : ContDiffOn ℝ ∞ (deriv g) I := hg.deriv_of_isOpen hI_open (by simp)
  have hdh : ContDiffOn ℝ ∞ (deriv h) I := hh.deriv_of_isOpen hI_open (by simp)
  have hB_cd : ContDiffOn ℝ ∞ (quadB g h) I := (hg.mul hdg).add (hh.mul hdh)
  have hX_cd := basisDir_contDiffOn hg hh
  have hX'_cd : ContDiffOn ℝ ∞ (basisDir' g h) I := contDiffOn_pi.mpr fun i ↦ by
    fin_cases i; exacts [Real.contDiff_cosh.contDiffOn, Real.contDiff_sinh.contDiffOn, hdg, hdh]
  exact contDiffOn_pi.mpr fun i ↦
    (hA_cd.mul (contDiffOn_pi.mp hX'_cd i)).sub (hB_cd.mul (contDiffOn_pi.mp hX_cd i))

private lemma hasDerivAt_orthVecY {g h : ℝ → ℝ} {I : Set ℝ} {u : ℝ} (hI_open : IsOpen I)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I) (hu : u ∈ I) :
    ∃ a b : ℝ, HasDerivAt (orthVecY g h)
      (mannheimQuadA g h u • basisDir'' g h u + a • orthVecY g h u + b • basisDir g h u) u := by
  have hA_cd := contDiffOn_mannheimQuadA hg hh
  have hdg : ContDiffOn ℝ ∞ (deriv g) I := hg.deriv_of_isOpen hI_open (by simp)
  have hdh : ContDiffOn ℝ ∞ (deriv h) I := hh.deriv_of_isOpen hI_open (by simp)
  have hB_cd : ContDiffOn ℝ ∞ (quadB g h) I := (hg.mul hdg).add (hh.mul hdh)
  have hdA := ((hA_cd.contDiffAt (hI_open.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
  have hdB := ((hB_cd.contDiffAt (hI_open.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
  have hdY := (hdA.smul (hasDerivAt_basisDir' hI_open hg hh hu)).sub
    (hdB.smul (hasDerivAt_basisDir hI_open hg hh hu))
  have hA_ne : mannheimQuadA g h u ≠ 0 := (mannheimQuadA_pos g h u).ne'
  let a : ℝ := (deriv (mannheimQuadA g h) u - quadB g h u) / mannheimQuadA g h u
  refine ⟨a, a * quadB g h u - deriv (quadB g h) u, ?_⟩
  have hfun : orthVecY g h = mannheimQuadA g h • basisDir' g h - quadB g h • basisDir g h := rfl
  rw [hfun]
  convert hdY using 1; ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply', smul_eq_mul]
  have hc : deriv (mannheimQuadA g h) u - quadB g h u = a * mannheimQuadA g h u := by
    dsimp only [a]; field_simp [hA_ne]
  linear_combination -(basisDir' g h u i) * hc

/-- Intrinsic tangent vector formula `frenetE1 cUnit (arcLengthMap c u₀ u)` along the parametric
curve. -/
theorem frenetE1_unitSpeedReparam_parametricMannheimCurve {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ}
    {u₀ u : ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t) (hu : u ∈ I) :
    frenetE1 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
        (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u) =
      ((α / |α|) * (Real.sqrt (mannheimQuadA g h u))⁻¹) •
        ![Real.sinh u, Real.cosh u, g u, h u] := by
  let c := parametricMannheimCurve α g h u₀
  have hc_cd := contDiffOn_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos
  have hc_sp := isSpacelikeCurveOn_parametricMannheimCurve hI_open hI_conv hu₀ hα hg hh hf_pos
  rw [frenetE1_def,
    (hasDerivAt_unitSpeedReparam hI_open hI_conv hu₀ hc_cd hc_sp ⟨u, hu, rfl⟩).deriv,
    invFunOn_arcLengthMap_apply hI_open hI_conv hu₀ hc_cd hc_sp hu,
    minkowskiNorm_deriv_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos hu,
    deriv_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos hu]
  have hf_ne : mannheimWeight g h u ≠ 0 := (hf_pos u hu).ne'
  have hA_ne : Real.sqrt (mannheimQuadA g h u) ≠ 0 :=
    (Real.sqrt_pos.mpr (mannheimQuadA_pos g h u)).ne'
  have hα_abs : |α| ≠ 0 := abs_ne_zero.mpr hα
  ext i; fin_cases i <;> · simp; field_simp [hf_ne, hA_ne, hα_abs]

private lemma frenetE1_unitSpeedReparam_eq_at {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ} {u₀ s : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t)
    (hs : s ∈ arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I) :
    frenetE1 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀) s =
      ((α / |α|) * (Real.sqrt (mannheimQuadA g h
        (Function.invFunOn (arcLengthMap (parametricMannheimCurve α g h u₀) u₀) I s)))⁻¹) •
        basisDir g h
          (Function.invFunOn (arcLengthMap (parametricMannheimCurve α g h u₀) u₀) I s) := by
  have heq := frenetE1_unitSpeedReparam_parametricMannheimCurve hI_open hI_conv hu₀ hα hg hh hf_pos
    (invFunOn_arcLengthMap_mem hs)
  rwa [arcLengthMap_invFunOn_apply hs] at heq

private lemma hasDerivAt_inv_sqrt_mannheimQuadA {g h : ℝ → ℝ} {I : Set ℝ} {u : ℝ}
    (hI_open : IsOpen I) (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I) (hu : u ∈ I) :
    HasDerivAt (fun t ↦ (Real.sqrt (mannheimQuadA g h t))⁻¹)
      (-quadB g h u * (Real.sqrt (mannheimQuadA g h u))⁻¹ ^ 3) u := by
  have hdg := ((hg.contDiffAt (hI_open.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
  have hdh := ((hh.contDiffAt (hI_open.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
  have hdA : HasDerivAt (mannheimQuadA g h) (2 * quadB g h u) u := by
    rw [show mannheimQuadA g h = fun t ↦ 1 + g t * g t + h t * h t from
      funext fun t ↦ by rw [mannheimQuadA_apply]; ring]
    convert ((hasDerivAt_const u (1 : ℝ)).add (hdg.mul hdg)).add (hdh.mul hdh) using 1
    dsimp only [quadB]; ring
  have hA_pos := mannheimQuadA_pos g h u
  convert (hdA.sqrt hA_pos.ne').inv (Real.sqrt_pos.mpr hA_pos).ne' using 1
  field_simp [(Real.sqrt_pos.mpr hA_pos).ne']

private lemma deriv_frenetE1_unitSpeedReparam_eq {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ} {u₀ u : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t) (hu : u ∈ I) :
    deriv (frenetE1 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀))
        (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u) =
      ((α / |α|) * (|α| * mannheimWeight g h u * Real.sqrt (mannheimQuadA g h u))⁻¹ *
        (Real.sqrt (mannheimQuadA g h u))⁻¹ ^ 3) • orthVecY g h u := by
  let c := parametricMannheimCurve α g h u₀
  let φ := Function.invFunOn (arcLengthMap c u₀) I
  let s := arcLengthMap c u₀ u
  have hc_cd := contDiffOn_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos
  have hc_sp := isSpacelikeCurveOn_parametricMannheimCurve hI_open hI_conv hu₀ hα hg hh hf_pos
  have hL_open := isOpen_image_arcLengthMap hI_open hI_conv hu₀ hc_cd hc_sp
  have hs : s ∈ arcLengthMap c u₀ '' I := ⟨u, hu, rfl⟩
  have hφs : φ s = u := invFunOn_arcLengthMap_apply hI_open hI_conv hu₀ hc_cd hc_sp hu
  have hdφ : HasDerivAt φ
      (|α| * mannheimWeight g h u * Real.sqrt (mannheimQuadA g h u))⁻¹ s := by
    have hd0 : HasDerivAt φ (minkowskiNorm (deriv c (φ s)))⁻¹ s :=
      hasDerivAt_invFunOn_arcLengthMap hI_open hI_conv hu₀ hc_cd hc_sp hs
    rwa [hφs, minkowskiNorm_deriv_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos hu]
      at hd0
  let F : ℝ → Fin 4 → ℝ :=
    fun t ↦ ((α / |α|) * (Real.sqrt (mannheimQuadA g h t))⁻¹) • basisDir g h t
  have hF_deriv' : HasDerivAt F
      (((α / |α|) * (Real.sqrt (mannheimQuadA g h u))⁻¹ ^ 3) • orthVecY g h u) (φ s) := by
    rw [hφs]
    have hsmul := ((hasDerivAt_inv_sqrt_mannheimQuadA hI_open hg hh hu).const_mul
      (α / |α|)).smul (hasDerivAt_basisDir hI_open hg hh hu)
    rw [show F = (fun t ↦ (α / |α|) * (Real.sqrt (mannheimQuadA g h t))⁻¹) • basisDir g h from rfl]
    convert hsmul using 1
    have hA_sq := Real.sq_sqrt (mannheimQuadA_pos g h u).le
    have hsqrt_ne := (Real.sqrt_pos.mpr (mannheimQuadA_pos g h u)).ne'
    ext i; dsimp only [orthVecY]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hsqrt_ne]; rw [hA_sq]; ring
  have hev : frenetE1 (unitSpeedReparam c I u₀) =ᶠ[𝓝 s] F ∘ φ := by
    filter_upwards [hL_open.mem_nhds hs] with t ht
    exact frenetE1_unitSpeedReparam_eq_at hI_open hI_conv hu₀ hα hg hh hf_pos ht
  rw [hev.deriv_eq, (hF_deriv'.scomp s hdφ).deriv, smul_smul]; congr 1; ring

/-- Intrinsic formula for `⟨e₁'(s), e₁'(s)⟩` on `cUnit` at `s = arcLengthMap c u₀ u`. -/
theorem minkowskiInner_deriv_frenetE1_unitSpeedReparam {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ}
    {u₀ u : ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t) (hu : u ∈ I) :
    minkowskiInner
        (deriv (frenetE1 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀))
          (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u))
        (deriv (frenetE1 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀))
          (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u)) =
      (|α| * mannheimWeight g h u * Real.sqrt (mannheimQuadA g h u))⁻¹ ^ 2 *
        (mannheimQuadA g h u)⁻¹ ^ 2 * mannheimQuadQ g h u := by
  rw [deriv_frenetE1_unitSpeedReparam_eq hI_open hI_conv hu₀ hα hg hh hf_pos hu,
    minkowskiInner_def, signedInner_smul_left, signedInner_smul_right, ← minkowskiInner_def,
    inner_Y_Y]
  have hA_pos := mannheimQuadA_pos g h u
  have hA_sq := Real.sq_sqrt hA_pos.le
  have hsign : (α / |α|) ^ 2 = 1 := by rw [div_pow, sq_abs, div_self (sq_pos_of_ne_zero hα).ne']
  have hA_ne : mannheimQuadA g h u ≠ 0 := hA_pos.ne'
  calc _ = (α / |α|) ^ 2 *
        (|α| * mannheimWeight g h u * Real.sqrt (mannheimQuadA g h u))⁻¹ ^ 2 *
        ((Real.sqrt (mannheimQuadA g h u) ^ 2)⁻¹ ^ 3 *
          mannheimQuadA g h u * mannheimQuadQ g h u) := by ring
    _ = _ := by rw [hsign, one_mul, hA_sq]; field_simp [hA_ne]

/-- Intrinsic first curvature formula `frenetK1 cUnit s` in terms of `mannheimWeight`,
`mannheimQuadA`, and `mannheimQuadQ`. -/
theorem frenetK1_unitSpeedReparam_parametricMannheimCurve {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ}
    {u₀ u : ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t) (hu : u ∈ I) :
    frenetK1 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
        (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u) =
      (|α| * mannheimWeight g h u)⁻¹ * (mannheimQuadA g h u) ^ (-(3 : ℝ) / 2) *
        Real.sqrt |mannheimQuadQ g h u| := by
  rw [frenetK1_def, minkowskiNorm_def, signedNorm_def, ← minkowskiInner_def,
    minkowskiInner_deriv_frenetE1_unitSpeedReparam hI_open hI_conv hu₀ hα hg hh hf_pos hu]
  have hA_pos := mannheimQuadA_pos g h u
  have hφ_pos : 0 < (|α| * mannheimWeight g h u * Real.sqrt (mannheimQuadA g h u))⁻¹ :=
    inv_pos.mpr (mul_pos (mul_pos (abs_pos.mpr hα) (hf_pos u hu)) (Real.sqrt_pos.mpr hA_pos))
  rw [abs_mul, abs_mul, abs_sq, abs_sq,
    Real.sqrt_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hφ_pos.le, Real.sqrt_sq (inv_nonneg.mpr hA_pos.le), mul_inv]
  have hA_rpow : (Real.sqrt (mannheimQuadA g h u))⁻¹ * (mannheimQuadA g h u)⁻¹ =
      mannheimQuadA g h u ^ (-(3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hA_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add hA_pos]
    norm_num
  rw [← hA_rpow]; ring

private lemma frenetE2_unitSpeedReparam_eq {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ} {u₀ u : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t) (hu : u ∈ I) :
    frenetE2 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
        (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u) =
      ((α / |α|) * (Real.sqrt (mannheimQuadA g h u) *
        Real.sqrt |mannheimQuadQ g h u|)⁻¹) • orthVecY g h u := by
  rw [frenetE2_def, deriv_frenetE1_unitSpeedReparam_eq hI_open hI_conv hu₀ hα hg hh hf_pos hu,
    frenetK1_unitSpeedReparam_parametricMannheimCurve hI_open hI_conv hu₀ hα hg hh hf_pos hu,
    smul_smul]
  congr 1
  have hA_pos := mannheimQuadA_pos g h u
  have hQ_ne := ((mannheimWeight_pos_iff g h u).mp (hf_pos u hu)).1
  have hf_ne := (hf_pos u hu).ne'
  have hα_abs := abs_ne_zero.mpr hα
  have hsqrtA_ne := (Real.sqrt_pos.mpr hA_pos).ne'
  have hsqrtQ_ne := (Real.sqrt_pos.mpr (abs_pos.mpr hQ_ne)).ne'
  rw [show mannheimQuadA g h u ^ (-(3 : ℝ) / 2) = (Real.sqrt (mannheimQuadA g h u))⁻¹ ^ 3 by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hA_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hA_pos.le]; norm_num]
  field_simp [hf_ne, hα_abs, hsqrtA_ne, hsqrtQ_ne]

private lemma frenetE2_unitSpeedReparam_eq_at {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ} {u₀ s : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t)
    (hs : s ∈ arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I) :
    frenetE2 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀) s =
      ((α / |α|) * (Real.sqrt (mannheimQuadA g h
        (Function.invFunOn (arcLengthMap (parametricMannheimCurve α g h u₀) u₀) I s)) *
        Real.sqrt |mannheimQuadQ g h
        (Function.invFunOn (arcLengthMap (parametricMannheimCurve α g h u₀) u₀) I s)|)⁻¹) •
        orthVecY g h
          (Function.invFunOn (arcLengthMap (parametricMannheimCurve α g h u₀) u₀) I s) := by
  have heq := frenetE2_unitSpeedReparam_eq hI_open hI_conv hu₀ hα hg hh hf_pos
    (invFunOn_arcLengthMap_mem hs)
  rwa [arcLengthMap_invFunOn_apply hs] at heq

private lemma frenetRem2_unitSpeedReparam_eq {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ} {u₀ u : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t) (hu : u ∈ I) :
    frenetRem2 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
        (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u) =
      ((α / |α|) * (|α| * mannheimWeight g h u * Real.sqrt (mannheimQuadA g h u))⁻¹ *
        (Real.sqrt (mannheimQuadA g h u) * Real.sqrt |mannheimQuadQ g h u|)⁻¹ *
        mannheimQuadA g h u) • orthVecZ g h u := by
  let c := parametricMannheimCurve α g h u₀
  let cUnit := unitSpeedReparam c I u₀
  let φ := Function.invFunOn (arcLengthMap c u₀) I
  let s := arcLengthMap c u₀ u
  have hc_cd := contDiffOn_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos
  have hc_sp := isSpacelikeCurveOn_parametricMannheimCurve hI_open hI_conv hu₀ hα hg hh hf_pos
  have hL_open := isOpen_image_arcLengthMap hI_open hI_conv hu₀ hc_cd hc_sp
  have hL_unit := isUnitSpeedSpacelikeOn_unitSpeedReparam hI_open hI_conv hu₀ hc_cd hc_sp
  have hφ_cd := contDiffOn_invFunOn_arcLengthMap hI_open hI_conv hu₀ hc_cd hc_sp
  have hs : s ∈ arcLengthMap c u₀ '' I := ⟨u, hu, rfl⟩
  have hφs : φ s = u := invFunOn_arcLengthMap_apply hI_open hI_conv hu₀ hc_cd hc_sp hu
  have hA_cd := contDiffOn_mannheimQuadA hg hh
  have hQ_cd := contDiffOn_mannheimQuadQ hI_open hg hh
  have hY_cd := orthVecY_contDiffOn hI_open hg hh
  let lam : ℝ → ℝ := fun t ↦
    (α / |α|) * (Real.sqrt (mannheimQuadA g h t) * Real.sqrt |mannheimQuadQ g h t|)⁻¹
  have hlam_at : ∀ {w : ℝ}, w ∈ I → ContDiffAt ℝ ∞ lam w := fun {w} hw ↦ by
    have hQ_ne := ((mannheimWeight_pos_iff g h w).mp (hf_pos w hw)).1
    exact (contDiffAt_const (c := α / |α|)).mul (((hA_cd.contDiffAt (hI_open.mem_nhds hw)).sqrt
      (mannheimQuadA_pos g h w).ne').mul ((contDiffAt_abs_of_ne_zero
        (hQ_cd.contDiffAt (hI_open.mem_nhds hw)) hQ_ne).sqrt (abs_pos.mpr hQ_ne).ne') |>.inv
      (mul_ne_zero (Real.sqrt_pos.mpr (mannheimQuadA_pos g h w)).ne'
        (Real.sqrt_pos.mpr (abs_pos.mpr hQ_ne)).ne'))
  obtain ⟨a, b, hdY⟩ := hasDerivAt_orthVecY hI_open hg hh hu
  have hdφ : HasDerivAt φ
      (|α| * mannheimWeight g h u * Real.sqrt (mannheimQuadA g h u))⁻¹ s := by
    have hd0 : HasDerivAt φ (minkowskiNorm (deriv c (φ s)))⁻¹ s :=
      hasDerivAt_invFunOn_arcLengthMap hI_open hI_conv hu₀ hc_cd hc_sp hs
    rwa [hφs, minkowskiNorm_deriv_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos hu]
      at hd0
  have hdF' : HasDerivAt (lam • orthVecY g h)
      (lam u • (mannheimQuadA g h u • basisDir'' g h u + a • orthVecY g h u +
        b • basisDir g h u) + deriv lam u • orthVecY g h u) (φ s) := by
    rw [hφs]; exact ((hlam_at hu).differentiableAt (by simp)).hasDerivAt.smul hdY
  have hev : frenetE2 cUnit =ᶠ[𝓝 s] fun r ↦ lam (φ r) • orthVecY g h (φ r) := by
    filter_upwards [hL_open.mem_nhds hs] with r hr
    exact frenetE2_unitSpeedReparam_eq_at hI_open hI_conv hu₀ hα hg hh hf_pos hr
  have hde2 : deriv (frenetE2 cUnit) s =
      (|α| * mannheimWeight g h u * Real.sqrt (mannheimQuadA g h u))⁻¹ •
        (lam u • (mannheimQuadA g h u • basisDir'' g h u + a • orthVecY g h u +
          b • basisDir g h u) + deriv lam u • orthVecY g h u) := by
    rw [hev.deriv_eq]; exact (hdF'.scomp s hdφ).deriv
  let φ' : ℝ := (|α| * mannheimWeight g h u * Real.sqrt (mannheimQuadA g h u))⁻¹
  let κ : ℝ := φ' * lam u * mannheimQuadA g h u
  have he1_eq : frenetE1 cUnit s =
      ((α / |α|) * (Real.sqrt (mannheimQuadA g h u))⁻¹) • basisDir g h u :=
    frenetE1_unitSpeedReparam_parametricMannheimCurve hI_open hI_conv hu₀ hα hg hh hf_pos hu
  have hrem_comb : ∃ p q : ℝ, frenetRem2 cUnit s =
      κ • basisDir'' g h u + p • basisDir g h u + q • orthVecY g h u := by
    refine ⟨φ' * lam u * b - frenetMu1 cUnit s * frenetK1 cUnit s *
          ((α / |α|) * (Real.sqrt (mannheimQuadA g h u))⁻¹),
        φ' * (lam u * a + deriv lam u), ?_⟩
    rw [frenetRem2_def, hde2, he1_eq]; ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; dsimp only [κ, φ']; ring
  obtain ⟨p, q, hrem_comb⟩ := hrem_comb
  have he1_cd : ContDiffOn ℝ ∞ (frenetE1 cUnit) (arcLengthMap c u₀ '' I) :=
    (contDiffOn_unitSpeedReparam hI_open hI_conv hu₀ hc_cd hc_sp).deriv_of_isOpen hL_open (by simp)
  have he2_cd : ContDiffOn ℝ ∞ (frenetE2 cUnit) (arcLengthMap c u₀ '' I) :=
    ContDiffOn.congr (fun r hr ↦ (((hlam_at (invFunOn_arcLengthMap_mem hr)).comp r
      (hφ_cd.contDiffAt (hL_open.mem_nhds hr))).smul
      ((hY_cd.contDiffAt (hI_open.mem_nhds (invFunOn_arcLengthMap_mem hr))).comp r
        (hφ_cd.contDiffAt (hL_open.mem_nhds hr)))).contDiffWithinAt)
      fun r hr ↦ frenetE2_unitSpeedReparam_eq_at hI_open hI_conv hu₀ hα hg hh hf_pos hr
  have he2_inner_const : ∀ r ∈ arcLengthMap c u₀ '' I,
      minkowskiInner (frenetE2 cUnit r) (frenetE2 cUnit r) =
        if 0 < mannheimQuadQ g h (φ r) then 1 else -1 := fun r hr ↦ by
    have hQ_ne :=
      ((mannheimWeight_pos_iff g h (φ r)).mp (hf_pos (φ r) (invFunOn_arcLengthMap_mem hr))).1
    rw [frenetE2_unitSpeedReparam_eq_at hI_open hI_conv hu₀ hα hg hh hf_pos hr,
      minkowskiInner_def, signedInner_smul_left, signedInner_smul_right, ← minkowskiInner_def,
      inner_Y_Y]
    have hsign : (α / |α|) ^ 2 = 1 := by rw [div_pow, sq_abs, div_self (sq_pos_of_ne_zero hα).ne']
    have hA_pos := mannheimQuadA_pos g h (φ r)
    have hA_sq : Real.sqrt (mannheimQuadA g h (φ r)) ^ 2 = mannheimQuadA g h (φ r) :=
      Real.sq_sqrt hA_pos.le
    have hQ_sq : Real.sqrt |mannheimQuadQ g h (φ r)| ^ 2 = |mannheimQuadQ g h (φ r)| :=
      Real.sq_sqrt (abs_nonneg _)
    have hA_ne : mannheimQuadA g h (φ r) ≠ 0 := hA_pos.ne'
    have hQ_abs_ne : |mannheimQuadQ g h (φ r)| ≠ 0 := abs_ne_zero.mpr hQ_ne
    rw [show ((α / |α|) * (Real.sqrt (mannheimQuadA g h (φ r)) *
          Real.sqrt |mannheimQuadQ g h (φ r)|)⁻¹) * (((α / |α|) *
          (Real.sqrt (mannheimQuadA g h (φ r)) * Real.sqrt |mannheimQuadQ g h (φ r)|)⁻¹) *
          (mannheimQuadA g h (φ r) * mannheimQuadQ g h (φ r))) =
        mannheimQuadQ g h (φ r) / |mannheimQuadQ g h (φ r)| by
      calc _ = (α / |α|) ^ 2 * ((Real.sqrt (mannheimQuadA g h (φ r)) ^ 2 *
            Real.sqrt |mannheimQuadQ g h (φ r)| ^ 2)⁻¹ *
            (mannheimQuadA g h (φ r) * mannheimQuadQ g h (φ r))) := by ring
        _ = _ := by rw [hsign, one_mul, hA_sq, hQ_sq]; field_simp [hA_ne, hQ_abs_ne]]
    split_ifs with hq
    · rw [abs_of_pos hq, div_self hq.ne']
    · have hneg := lt_of_le_of_ne (not_lt.mp hq) hQ_ne
      rw [abs_of_neg hneg, div_neg, div_self hneg.ne]
  let sgns : ℝ := if 0 < mannheimQuadQ g h u then 1 else -1
  have hQ_u_ne := ((mannheimWeight_pos_iff g h u).mp (hf_pos u hu)).1
  have hQ_cont : ContinuousAt (fun r ↦ mannheimQuadQ g h (φ r)) s :=
    (hQ_cd.contDiffAt (hI_open.mem_nhds (hφs ▸ hu))).continuousAt.comp
      (hφ_cd.contDiffAt (hL_open.mem_nhds hs)).continuousAt
  have hev_const : ∀ᶠ r in 𝓝 s, minkowskiInner (frenetE2 cUnit r) (frenetE2 cUnit r) = sgns := by
    rcases lt_or_gt_of_ne hQ_u_ne with hlt | hgt
    · filter_upwards [hL_open.mem_nhds hs,
        hQ_cont.eventually (gt_mem_nhds (show mannheimQuadQ g h (φ s) < 0 by rwa [hφs]))] with
        r hr hqr
      rw [he2_inner_const r hr]; dsimp only [sgns]; split_ifs <;> linarith
    · filter_upwards [hL_open.mem_nhds hs,
        hQ_cont.eventually (lt_mem_nhds (show 0 < mannheimQuadQ g h (φ s) by rwa [hφs]))] with
        r hr hqr
      rw [he2_inner_const r hr]; dsimp only [sgns]; split_ifs <;> linarith
  have hd22 : minkowskiInner (deriv (frenetE2 cUnit) s) (frenetE2 cUnit s) = 0 := by
    have hd := ((he2_cd.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have heq := (hasDerivAt_minkowskiInner hd hd).unique
      ((hasDerivAt_const s sgns).congr_of_eventuallyEq hev_const)
    rw [minkowskiInner_comm (frenetE2 cUnit s) (deriv (frenetE2 cUnit) s)] at heq; linarith
  have he12_orth_all : ∀ r ∈ arcLengthMap c u₀ '' I,
      minkowskiInner (frenetE1 cUnit r) (frenetE2 cUnit r) = 0 := fun r hr ↦ by
    have hd := ((he1_cd.contDiffAt (hL_open.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    have heq := (hasDerivAt_minkowskiInner hd hd).unique
      ((hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hL_open.mem_nhds hr) hL_unit))
    have hd0 : minkowskiInner (deriv (frenetE1 cUnit) r) (frenetE1 cUnit r) = 0 := by
      rw [minkowskiInner_comm (frenetE1 cUnit r) (deriv (frenetE1 cUnit) r)] at heq; linarith
    rw [frenetE2_def, minkowskiInner_def, signedInner_smul_right, ← minkowskiInner_def,
      minkowskiInner_comm, hd0, mul_zero]
  have hd12 : minkowskiInner (deriv (frenetE1 cUnit) s) (frenetE2 cUnit s) +
      minkowskiInner (frenetE1 cUnit s) (deriv (frenetE2 cUnit) s) = 0 :=
    (hasDerivAt_minkowskiInner
      (((he1_cd.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt)
      (((he2_cd.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt)).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hL_open.mem_nhds hs) he12_orth_all))
  have hk1_pos : 0 < frenetK1 cUnit s := by
    change 0 < frenetK1 cUnit (arcLengthMap c u₀ u)
    rw [frenetK1_unitSpeedReparam_parametricMannheimCurve hI_open hI_conv hu₀ hα hg hh hf_pos hu]
    exact mul_pos (mul_pos (inv_pos.mpr (mul_pos (abs_pos.mpr hα) (hf_pos u hu)))
      (Real.rpow_pos_of_pos (mannheimQuadA_pos g h u) _))
      (Real.sqrt_pos.mpr (abs_pos.mpr hQ_u_ne))
  have hde1_eq : deriv (frenetE1 cUnit) s = frenetK1 cUnit s • frenetE2 cUnit s := by
    rw [frenetE2_def, smul_inv_smul₀ hk1_pos.ne']
  have hrem_X : minkowskiInner (basisDir g h u) (frenetRem2 cUnit s) = 0 := by
    have hrem_e1 : minkowskiInner (frenetE1 cUnit s) (frenetRem2 cUnit s) = 0 := by
      have he2_s : minkowskiInner (frenetE2 cUnit s) (frenetE2 cUnit s) = sgns := by
        rw [he2_inner_const s hs, hφs]
      have he1_s : minkowskiInner (frenetE1 cUnit s) (frenetE1 cUnit s) = 1 := hL_unit s hs
      rw [frenetRem2_def, frenetMu1_def, he2_s, minkowskiInner_def, signedInner_sub_right,
        signedInner_smul_right, ← minkowskiInner_def, ← minkowskiInner_def, he1_s]
      rw [hde1_eq, minkowskiInner_def, signedInner_smul_left, ← minkowskiInner_def, he2_s] at hd12
      linarith
    have hcoeff_ne : (α / |α|) * (Real.sqrt (mannheimQuadA g h u))⁻¹ ≠ 0 :=
      mul_ne_zero (div_ne_zero hα (abs_ne_zero.mpr hα))
        (inv_ne_zero (Real.sqrt_pos.mpr (mannheimQuadA_pos g h u)).ne')
    exact (mul_eq_zero.mp (show ((α / |α|) * (Real.sqrt (mannheimQuadA g h u))⁻¹) *
        minkowskiInner (basisDir g h u) (frenetRem2 cUnit s) = 0 by
      rw [minkowskiInner_def, ← signedInner_smul_left, ← minkowskiInner_def, ← he1_eq,
        hrem_e1])).resolve_left hcoeff_ne
  have hrem_Y : minkowskiInner (orthVecY g h u) (frenetRem2 cUnit s) = 0 := by
    have hrem_e2 : minkowskiInner (frenetE2 cUnit s) (frenetRem2 cUnit s) = 0 := by
      rw [frenetRem2_def, minkowskiInner_def, signedInner_sub_right, signedInner_smul_right,
        ← minkowskiInner_def, ← minkowskiInner_def,
        minkowskiInner_comm (frenetE2 cUnit s) (deriv (frenetE2 cUnit) s), hd22,
        minkowskiInner_comm (frenetE2 cUnit s) (frenetE1 cUnit s), he12_orth_all s hs]; ring
    have he2_eq := frenetE2_unitSpeedReparam_eq hI_open hI_conv hu₀ hα hg hh hf_pos hu
    have hcoeff_ne : lam u ≠ 0 :=
      mul_ne_zero (div_ne_zero hα (abs_ne_zero.mpr hα))
        (inv_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (mannheimQuadA_pos g h u)).ne'
          (Real.sqrt_pos.mpr (abs_pos.mpr hQ_u_ne)).ne'))
    exact (mul_eq_zero.mp (show lam u * minkowskiInner (orthVecY g h u) (frenetRem2 cUnit s) = 0 by
      rw [minkowskiInner_def, ← signedInner_smul_left, ← minkowskiInner_def, ← he2_eq,
        hrem_e2])).resolve_left hcoeff_ne
  have hA_ne : mannheimQuadA g h u ≠ 0 := (mannheimQuadA_pos g h u).ne'
  have hp_eq : p = -κ * ((1 + quadD g h u) / mannheimQuadA g h u) := by
    have hdot := hrem_X
    rw [hrem_comb, minkowskiInner_def, signedInner_add_right, signedInner_add_right,
      signedInner_smul_right, signedInner_smul_right, signedInner_smul_right,
      ← minkowskiInner_def, ← minkowskiInner_def, ← minkowskiInner_def,
      gram_X_X'', gram_X_X, inner_X_Y, mul_zero, add_zero] at hdot
    field_simp [hA_ne]; linarith
  have hq_eq : q = -κ * ((mannheimQuadA g h u * quadE g h u - quadB g h u * (1 + quadD g h u)) /
      (mannheimQuadA g h u * mannheimQuadQ g h u)) := by
    have hdot := hrem_Y
    rw [hrem_comb, minkowskiInner_def, signedInner_add_right, signedInner_add_right,
      signedInner_smul_right, signedInner_smul_right, signedInner_smul_right,
      ← minkowskiInner_def, ← minkowskiInner_def, ← minkowskiInner_def,
      inner_Y_X'', minkowskiInner_comm (orthVecY g h u) (basisDir g h u), inner_X_Y,
      inner_Y_Y, mul_zero, add_zero] at hdot
    field_simp [hA_ne, hQ_u_ne]; linarith
  rw [hrem_comb, hp_eq, hq_eq, orthVecZ]
  dsimp only [κ, φ', lam]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Intrinsic formula for `⟨frenetRem2 cUnit s, frenetRem2 cUnit s⟩` at
`s = arcLengthMap c u₀ u`. -/
theorem minkowskiInner_frenetRem2_unitSpeedReparam {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ} {u₀ u : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t) (hu : u ∈ I) :
    minkowskiInner
        (frenetRem2 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
          (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u))
        (frenetRem2 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
          (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u)) =
      -(|α| * mannheimWeight g h u)⁻¹ ^ 2 * |mannheimQuadQ g h u|⁻¹ * (mannheimQuadQ g h u)⁻¹ *
        mannheimQuadN g h u := by
  have hQ_ne := ((mannheimWeight_pos_iff g h u).mp (hf_pos u hu)).1
  rw [frenetRem2_unitSpeedReparam_eq hI_open hI_conv hu₀ hα hg hh hf_pos hu,
    minkowskiInner_def, signedInner_smul_left, signedInner_smul_right, ← minkowskiInner_def,
    inner_Z_Z hQ_ne]
  have hA_pos := mannheimQuadA_pos g h u
  have hA_ne : mannheimQuadA g h u ≠ 0 := hA_pos.ne'
  have hA_sq : Real.sqrt (mannheimQuadA g h u) ^ 2 = mannheimQuadA g h u := Real.sq_sqrt hA_pos.le
  have hQ_sq : Real.sqrt |mannheimQuadQ g h u| ^ 2 = |mannheimQuadQ g h u| :=
    Real.sq_sqrt (abs_nonneg _)
  have hsign : (α / |α|) ^ 2 = 1 := by rw [div_pow, sq_abs, div_self (sq_pos_of_ne_zero hα).ne']
  have hf_ne : mannheimWeight g h u ≠ 0 := (hf_pos u hu).ne'
  have hα_abs : |α| ≠ 0 := abs_ne_zero.mpr hα
  have hQ_abs_ne : |mannheimQuadQ g h u| ≠ 0 := abs_ne_zero.mpr hQ_ne
  rw [mul_inv (|α| * mannheimWeight g h u) (Real.sqrt (mannheimQuadA g h u)),
    mul_inv (Real.sqrt (mannheimQuadA g h u)) (Real.sqrt |mannheimQuadQ g h u|)]
  calc _ = (α / |α|) ^ 2 * (|α| * mannheimWeight g h u)⁻¹ ^ 2 *
        (Real.sqrt (mannheimQuadA g h u) ^ 2)⁻¹ ^ 2 *
        (Real.sqrt |mannheimQuadQ g h u| ^ 2)⁻¹ *
        mannheimQuadA g h u ^ 2 * (-mannheimQuadN g h u / mannheimQuadQ g h u) := by ring
    _ = _ := by rw [hsign, hA_sq, hQ_sq]; field_simp [hA_ne, hQ_ne, hQ_abs_ne, hf_ne, hα_abs]

/-- Intrinsic second curvature formula `frenetK2 cUnit s` in terms of `mannheimWeight`,
`mannheimQuadQ`, and `mannheimQuadN`. -/
theorem frenetK2_unitSpeedReparam_parametricMannheimCurve {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ}
    {u₀ u : ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t) (hu : u ∈ I) :
    frenetK2 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
        (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u) =
      (|α| * mannheimWeight g h u)⁻¹ * |mannheimQuadQ g h u|⁻¹ *
        Real.sqrt |mannheimQuadN g h u| := by
  rw [frenetK2_def, minkowskiNorm_def, signedNorm_def, ← minkowskiInner_def,
    minkowskiInner_frenetRem2_unitSpeedReparam hI_open hI_conv hu₀ hα hg hh hf_pos hu]
  have hQ_ne := ((mannheimWeight_pos_iff g h u).mp (hf_pos u hu)).1
  have hQ_abs_pos : 0 < |mannheimQuadQ g h u| := abs_pos.mpr hQ_ne
  have hφ_pos : 0 < (|α| * mannheimWeight g h u)⁻¹ :=
    inv_pos.mpr (mul_pos (abs_pos.mpr hα) (hf_pos u hu))
  have habs : |-(|α| * mannheimWeight g h u)⁻¹ ^ 2 * |mannheimQuadQ g h u|⁻¹ *
      (mannheimQuadQ g h u)⁻¹ * mannheimQuadN g h u| =
      (|α| * mannheimWeight g h u)⁻¹ ^ 2 * (|mannheimQuadQ g h u|⁻¹) ^ 2 *
        |mannheimQuadN g h u| := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_sq, abs_inv, abs_of_pos hQ_abs_pos, abs_inv, sq]
    ring
  rw [habs, Real.sqrt_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hφ_pos.le,
    Real.sqrt_sq (inv_nonneg.mpr hQ_abs_pos.le)]

end FrenetComputation

/-! ### 4. Theorem 3.4: Curvature Relations for the Parametric Representation -/

section Theorem34

private lemma uniqueness_on_parametric_reparam {sc : SpacelikeFrenetCase} {α : ℝ} {g h : ℝ → ℝ}
    {I : Set ℝ} {u₀ : ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t)
    (hFrenet : IsSpecialSpacelikeFrenetCurveOn sc
      (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
      e k₁ k₂ k₃ (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I))
    {s : ℝ} (hs : s ∈ arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I) :
    k₁ s = frenetK1 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀) s ∧
      k₂ s = frenetK2 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀) s ∧
      frameSign sc 1 =
        minkowskiInner (frenetE2 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀) s)
          (frenetE2 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀) s) ∧
      frameSign sc 2 =
        minkowskiInner (frenetE3 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀) s)
          (frenetE3 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀) s) := by
  let c := parametricMannheimCurve α g h u₀
  let cUnit := unitSpeedReparam c I u₀
  let L := arcLengthMap c u₀ '' I
  have hc_cd := contDiffOn_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos
  have hc_sp := isSpacelikeCurveOn_parametricMannheimCurve hI_open hI_conv hu₀ hα hg hh hf_pos
  have hL_open := isOpen_image_arcLengthMap hI_open hI_conv hu₀ hc_cd hc_sp
  have h_e0 : ∀ r ∈ L, frenetE1 cUnit r = e r 0 := fun r hr ↦ by
    rw [frenetE1_def, hFrenet.deriv_curve hr]
  have h_de0 : ∀ r ∈ L, deriv (frenetE1 cUnit) r = deriv (fun t ↦ e t 0) r := fun r hr ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hL_open.mem_nhds hr) h_e0)
  have hk1 : ∀ r ∈ L, k₁ r = frenetK1 cUnit r := fun r hr ↦ by
    rw [hFrenet.k₁_eq_minkowskiNorm hr, frenetK1_def, h_de0 r hr]
  have he2 : ∀ r ∈ L, frenetE2 cUnit r = e r 1 := fun r hr ↦ by
    rw [frenetE2_def, ← hk1 r hr, h_de0 r hr, hFrenet.e₁_eq hr]
  have h_mu1 : frenetMu1 cUnit s = muSign sc 0 := by
    rw [frenetMu1_def, he2 s hs, minkowskiInner_def,
      (hFrenet.isPseudoOrthonormalFrame hs).signedInner_self 1, muSign_zero_eq]
  have h_de2 : deriv (frenetE2 cUnit) s = deriv (fun t ↦ e t 1) s :=
    Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hL_open.mem_nhds hs) he2)
  have hrem2 : frenetRem2 cUnit s = deriv (fun t ↦ e t 1) s - (muSign sc 0 * k₁ s) • e s 0 := by
    rw [frenetRem2_def, h_de2, h_mu1, hk1 s hs, h_e0 s hs]
  have hk2 : k₂ s = frenetK2 cUnit s := by
    rw [hFrenet.k₂_eq_minkowskiNorm hs, frenetK2_def, hrem2]
  have he3 : frenetE3 cUnit s = e s 2 := by
    rw [frenetE3_def, ← hk2, hrem2, hFrenet.e₂_eq hs]
  refine ⟨hk1 s hs, hk2, ?_, ?_⟩
  · rw [he2 s hs, minkowskiInner_def, (hFrenet.isPseudoOrthonormalFrame hs).signedInner_self 1]
  · rw [he3, minkowskiInner_def, (hFrenet.isPseudoOrthonormalFrame hs).signedInner_self 2]

/-- **Causal sign characterizations of `mannheimQuadQ` and `mannheimQuadN`**: along any special
spacelike Frenet curve of causal case `sc` on `cUnit`, `0 < frameSign sc 1 * mannheimQuadQ g h u`
and `0 < frameSign sc 3 * mannheimQuadN g h u`. -/
theorem frameSign_mul_mannheimQuad_pos {sc : SpacelikeFrenetCase} {α : ℝ} {g h : ℝ → ℝ}
    {I : Set ℝ} {u₀ u : ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t)
    (hFrenet : IsSpecialSpacelikeFrenetCurveOn sc
      (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
      e k₁ k₂ k₃ (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I))
    (hu : u ∈ I) :
    0 < frameSign sc 1 * mannheimQuadQ g h u ∧
      0 < frameSign sc 3 * mannheimQuadN g h u := by
  let c := parametricMannheimCurve α g h u₀
  let cUnit := unitSpeedReparam c I u₀
  let s := arcLengthMap c u₀ u
  have hs : s ∈ arcLengthMap c u₀ '' I := ⟨u, hu, rfl⟩
  obtain ⟨hk1, hk2, hfs1, hfs2⟩ :=
    uniqueness_on_parametric_reparam hI_open hI_conv hu₀ hα hg hh hf_pos hFrenet hs
  have hk1_pos : 0 < frenetK1 cUnit s := hk1 ▸ hFrenet.k₁_pos hs
  have hk2_pos : 0 < frenetK2 cUnit s := hk2 ▸ hFrenet.k₂_pos hs
  have hQ_ne := ((mannheimWeight_pos_iff g h u).mp (hf_pos u hu)).1
  have hQ_pos_mul : 0 < frameSign sc 1 * mannheimQuadQ g h u := by
    have hA_pos := mannheimQuadA_pos g h u
    have h1 : frameSign sc 1 = (frenetK1 cUnit s)⁻¹ ^ 2 *
        ((|α| * mannheimWeight g h u * Real.sqrt (mannheimQuadA g h u))⁻¹ ^ 2 *
          (mannheimQuadA g h u)⁻¹ ^ 2 * mannheimQuadQ g h u) := by
      rw [hfs1, frenetE2_def, minkowskiInner_def, signedInner_smul_left, signedInner_smul_right,
        ← minkowskiInner_def,
        minkowskiInner_deriv_frenetE1_unitSpeedReparam hI_open hI_conv hu₀ hα hg hh hf_pos hu]
      ring
    have hcoeff : 0 < (frenetK1 cUnit s)⁻¹ ^ 2 *
        ((|α| * mannheimWeight g h u * Real.sqrt (mannheimQuadA g h u))⁻¹ ^ 2 *
          (mannheimQuadA g h u)⁻¹ ^ 2) :=
      mul_pos (sq_pos_of_ne_zero (inv_ne_zero hk1_pos.ne'))
        (mul_pos (sq_pos_of_ne_zero (inv_ne_zero (mul_ne_zero
          (mul_ne_zero (abs_ne_zero.mpr hα) (hf_pos u hu).ne') (Real.sqrt_pos.mpr hA_pos).ne')))
          (sq_pos_of_ne_zero (inv_ne_zero hA_pos.ne')))
    rw [show frameSign sc 1 * mannheimQuadQ g h u = (frenetK1 cUnit s)⁻¹ ^ 2 *
        ((|α| * mannheimWeight g h u * Real.sqrt (mannheimQuadA g h u))⁻¹ ^ 2 *
          (mannheimQuadA g h u)⁻¹ ^ 2) * mannheimQuadQ g h u ^ 2 by rw [h1]; ring]
    exact mul_pos hcoeff (sq_pos_of_ne_zero hQ_ne)
  have hfs2_eq : 0 < frameSign sc 2 *
      (-(|α| * mannheimWeight g h u)⁻¹ ^ 2 * |mannheimQuadQ g h u|⁻¹ * (mannheimQuadQ g h u)⁻¹ *
        mannheimQuadN g h u) := by
    have h2 : frameSign sc 2 = (frenetK2 cUnit s)⁻¹ ^ 2 *
        (-(|α| * mannheimWeight g h u)⁻¹ ^ 2 * |mannheimQuadQ g h u|⁻¹ * (mannheimQuadQ g h u)⁻¹ *
          mannheimQuadN g h u) := by
      rw [hfs2, frenetE3_def, minkowskiInner_def, signedInner_smul_left, signedInner_smul_right,
        ← minkowskiInner_def,
        minkowskiInner_frenetRem2_unitSpeedReparam hI_open hI_conv hu₀ hα hg hh hf_pos hu]; ring
    have hne : -(|α| * mannheimWeight g h u)⁻¹ ^ 2 * |mannheimQuadQ g h u|⁻¹ *
        (mannheimQuadQ g h u)⁻¹ * mannheimQuadN g h u ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at h2
      rcases (isCausalSignVec_iff_eq_one_or_neg_one.mp
        (isCausalSignVec_frameSign sc)) 2 with h | h <;> linarith
    rw [show frameSign sc 2 * (-(|α| * mannheimWeight g h u)⁻¹ ^ 2 * |mannheimQuadQ g h u|⁻¹ *
          (mannheimQuadQ g h u)⁻¹ * mannheimQuadN g h u) = (frenetK2 cUnit s)⁻¹ ^ 2 *
        (-(|α| * mannheimWeight g h u)⁻¹ ^ 2 * |mannheimQuadQ g h u|⁻¹ * (mannheimQuadQ g h u)⁻¹ *
          mannheimQuadN g h u) ^ 2 by rw [h2]; ring]
    exact mul_pos (sq_pos_of_ne_zero (inv_ne_zero hk2_pos.ne')) (sq_pos_of_ne_zero hne)
  have hQ_sign' : (mannheimQuadQ g h u)⁻¹ = frameSign sc 1 * |mannheimQuadQ g h u|⁻¹ := by
    rcases (isCausalSignVec_iff_eq_one_or_neg_one.mp (isCausalSignVec_frameSign sc)) 1 with h | h
    · rw [h, one_mul] at hQ_pos_mul ⊢; rw [abs_of_pos hQ_pos_mul]
    · rw [h, neg_one_mul] at hQ_pos_mul ⊢; rw [abs_of_neg (neg_pos.mp hQ_pos_mul), inv_neg]; ring
  rw [hQ_sign'] at hfs2_eq
  rw [show frameSign sc 2 * (-(|α| * mannheimWeight g h u)⁻¹ ^ 2 * |mannheimQuadQ g h u|⁻¹ *
        (frameSign sc 1 * |mannheimQuadQ g h u|⁻¹) * mannheimQuadN g h u) =
      ((|α| * mannheimWeight g h u)⁻¹ ^ 2 * |mannheimQuadQ g h u|⁻¹ ^ 2) *
        (frameSign sc 3 * mannheimQuadN g h u) by rw [frameSign_three_eq_neg_mul]; ring] at hfs2_eq
  have hc_pos : 0 < (|α| * mannheimWeight g h u)⁻¹ ^ 2 * |mannheimQuadQ g h u|⁻¹ ^ 2 :=
    mul_pos (sq_pos_of_ne_zero (inv_ne_zero (mul_ne_zero (abs_ne_zero.mpr hα) (hf_pos u hu).ne')))
      (sq_pos_of_ne_zero (inv_ne_zero (abs_ne_zero.mpr hQ_ne)))
  exact ⟨hQ_pos_mul, (mul_pos_iff_of_pos_left hc_pos).mp hfs2_eq⟩

private lemma mannheimWeight_mul_sqrt_cancel {g h : ℝ → ℝ} {u : ℝ}
    (hQ : mannheimQuadQ g h u ≠ 0) :
    mannheimWeight g h u * (mannheimQuadA g h u * Real.sqrt (mannheimQuadA g h u)) *
      (mannheimQuadQ g h u ^ 2 * Real.sqrt |mannheimQuadQ g h u|) =
      |mannheimQuadQ g h u ^ 3 - mannheimQuadA g h u ^ 3 * mannheimQuadN g h u| := by
  have hA_pos := mannheimQuadA_pos g h u
  have hQ_pos : 0 < |mannheimQuadQ g h u| := abs_pos.mpr hQ
  have hA_one : mannheimQuadA g h u ^ (-(3 : ℝ) / 2) *
      (mannheimQuadA g h u * Real.sqrt (mannheimQuadA g h u)) = 1 := by
    rw [Real.sqrt_eq_rpow]
    calc mannheimQuadA g h u ^ (-(3 : ℝ) / 2) *
          (mannheimQuadA g h u * mannheimQuadA g h u ^ ((1 : ℝ) / 2))
        = mannheimQuadA g h u ^ (-(3 : ℝ) / 2) *
            (mannheimQuadA g h u ^ (1 : ℝ) * mannheimQuadA g h u ^ ((1 : ℝ) / 2)) := by
          rw [Real.rpow_one]
      _ = mannheimQuadA g h u ^ (-(3 : ℝ) / 2 + (1 + (1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hA_pos, ← Real.rpow_add hA_pos]
      _ = 1 := by norm_num
  have hQ_one : |mannheimQuadQ g h u| ^ (-(5 : ℝ) / 2) *
      (mannheimQuadQ g h u ^ 2 * Real.sqrt |mannheimQuadQ g h u|) = 1 := by
    rw [← sq_abs, Real.sqrt_eq_rpow]
    calc |mannheimQuadQ g h u| ^ (-(5 : ℝ) / 2) *
          (|mannheimQuadQ g h u| ^ 2 * |mannheimQuadQ g h u| ^ ((1 : ℝ) / 2))
        = |mannheimQuadQ g h u| ^ (-(5 : ℝ) / 2) *
            (|mannheimQuadQ g h u| ^ (2 : ℝ) * |mannheimQuadQ g h u| ^ ((1 : ℝ) / 2)) := by
          rw [← Real.rpow_natCast |mannheimQuadQ g h u| 2]; norm_num
      _ = |mannheimQuadQ g h u| ^ (-(5 : ℝ) / 2 + (2 + (1 : ℝ) / 2)) := by
          rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
      _ = 1 := by norm_num
  rw [mannheimWeight_eq_quad]
  calc mannheimQuadA g h u ^ (-(3 : ℝ) / 2) * |mannheimQuadQ g h u| ^ (-(5 : ℝ) / 2) *
        |mannheimQuadQ g h u ^ 3 - mannheimQuadA g h u ^ 3 * mannheimQuadN g h u| *
        (mannheimQuadA g h u * Real.sqrt (mannheimQuadA g h u)) *
        (mannheimQuadQ g h u ^ 2 * Real.sqrt |mannheimQuadQ g h u|)
      = (mannheimQuadA g h u ^ (-(3 : ℝ) / 2) *
          (mannheimQuadA g h u * Real.sqrt (mannheimQuadA g h u))) *
        (|mannheimQuadQ g h u| ^ (-(5 : ℝ) / 2) *
          (mannheimQuadQ g h u ^ 2 * Real.sqrt |mannheimQuadQ g h u|)) *
        |mannheimQuadQ g h u ^ 3 - mannheimQuadA g h u ^ 3 * mannheimQuadN g h u| := by ring
    _ = _ := by rw [hA_one, hQ_one, one_mul, one_mul]

/-- **Universal all-case / all-sign parametric curvature identity**:
for any `α ≠ 0` and any special spacelike Frenet causal case `sc` on `cUnit`,
`k₁ s = |α| * |muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2|` for all
`s ∈ arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I`. -/
theorem curvature_abs_relation_parametricMannheimCurve {sc : SpacelikeFrenetCase} {α : ℝ}
    {g h : ℝ → ℝ} {I : Set ℝ} {u₀ : ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t)
    (hFrenet : IsSpecialSpacelikeFrenetCurveOn sc
      (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
      e k₁ k₂ k₃ (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I)) :
    ∀ s ∈ arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I,
      k₁ s = |α| * |muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2| := by
  intro s hs
  let c := parametricMannheimCurve α g h u₀
  let u := Function.invFunOn (arcLengthMap c u₀) I s
  have hu : u ∈ I := invFunOn_arcLengthMap_mem hs
  have hsu : arcLengthMap c u₀ u = s := arcLengthMap_invFunOn_apply hs
  obtain ⟨hk1, hk2, -, -⟩ :=
    uniqueness_on_parametric_reparam hI_open hI_conv hu₀ hα hg hh hf_pos hFrenet hs
  obtain ⟨hQ_sgn, hN_sgn⟩ :=
    frameSign_mul_mannheimQuad_pos hI_open hI_conv hu₀ hα hg hh hf_pos hFrenet hu
  have hA_pos := mannheimQuadA_pos g h u
  have hQ_ne := ((mannheimWeight_pos_iff g h u).mp (hf_pos u hu)).1
  have hA_ne : mannheimQuadA g h u ≠ 0 := hA_pos.ne'
  have hA_rpow : mannheimQuadA g h u ^ (-(3 : ℝ) / 2) =
      (mannheimQuadA g h u * Real.sqrt (mannheimQuadA g h u))⁻¹ := by
    rw [Real.sqrt_eq_rpow, mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg hA_pos.le,
      ← Real.rpow_add hA_pos]; norm_num
  have hk1_u : k₁ s = (|α| * mannheimWeight g h u)⁻¹ *
      (mannheimQuadA g h u * Real.sqrt (mannheimQuadA g h u))⁻¹ *
      Real.sqrt |mannheimQuadQ g h u| := by
    rw [hk1, ← hsu, frenetK1_unitSpeedReparam_parametricMannheimCurve
      hI_open hI_conv hu₀ hα hg hh hf_pos hu, hA_rpow]
  have hk2_u : k₂ s = (|α| * mannheimWeight g h u)⁻¹ * |mannheimQuadQ g h u|⁻¹ *
      Real.sqrt |mannheimQuadN g h u| := by
    rw [hk2, ← hsu]
    exact frenetK2_unitSpeedReparam_parametricMannheimCurve
      hI_open hI_conv hu₀ hα hg hh hf_pos hu
  have h_absQ : |mannheimQuadQ g h u| = frameSign sc 1 * mannheimQuadQ g h u := by
    rcases (isCausalSignVec_iff_eq_one_or_neg_one.mp (isCausalSignVec_frameSign sc)) 1 with h | h
    · rw [h, one_mul] at hQ_sgn ⊢; exact abs_of_pos hQ_sgn
    · rw [h, neg_one_mul] at hQ_sgn ⊢; exact abs_of_neg (neg_pos.mp hQ_sgn)
  have h_absN : |mannheimQuadN g h u| = frameSign sc 3 * mannheimQuadN g h u := by
    rcases (isCausalSignVec_iff_eq_one_or_neg_one.mp (isCausalSignVec_frameSign sc)) 3 with h | h
    · rw [h, one_mul] at hN_sgn ⊢; exact abs_of_pos hN_sgn
    · rw [h, neg_one_mul] at hN_sgn ⊢; exact abs_of_neg (neg_pos.mp hN_sgn)
  have h_mu0 : muSign sc 0 * frameSign sc 1 = -1 := by
    rw [muSign_zero_eq]; linear_combination -((isCausalSignVec_frameSign sc).mul_self 1)
  have h_mu1 : muSign sc 1 * frameSign sc 3 = 1 := by
    rw [muSign_one_eq, frameSign_three_eq_neg_mul]
    linear_combination (frameSign sc 2 ^ 2) * (isCausalSignVec_frameSign sc).mul_self 1 +
      (isCausalSignVec_frameSign sc).mul_self 2
  have hA_sq3 : (mannheimQuadA g h u * Real.sqrt (mannheimQuadA g h u))⁻¹ ^ 2 =
      (mannheimQuadA g h u ^ 3)⁻¹ := by
    rw [mul_inv, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hA_pos.le, ← mul_inv]; ring_nf
  have h_combo : (|α| * mannheimWeight g h u) ^ 2 * mannheimQuadA g h u ^ 3 *
      mannheimQuadQ g h u ^ 2 * (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2) =
      -(mannheimQuadQ g h u ^ 3 - mannheimQuadA g h u ^ 3 * mannheimQuadN g h u) := by
    rw [show k₁ s ^ 2 = ((|α| * mannheimWeight g h u) ^ 2)⁻¹ * (mannheimQuadA g h u ^ 3)⁻¹ *
        (frameSign sc 1 * mannheimQuadQ g h u) by
          rw [hk1_u, mul_pow, mul_pow, inv_pow, hA_sq3, Real.sq_sqrt (abs_nonneg _), h_absQ],
      show k₂ s ^ 2 = ((|α| * mannheimWeight g h u) ^ 2)⁻¹ * (mannheimQuadQ g h u ^ 2)⁻¹ *
        (frameSign sc 3 * mannheimQuadN g h u) by
          rw [hk2_u, mul_pow, mul_pow, inv_pow, inv_pow, sq_abs, Real.sq_sqrt (abs_nonneg _),
            h_absN]]
    have hα_abs : |α| ≠ 0 := abs_ne_zero.mpr hα
    have hf_ne : mannheimWeight g h u ≠ 0 := (hf_pos u hu).ne'
    calc _ = (muSign sc 0 * frameSign sc 1) * mannheimQuadQ g h u ^ 3 +
          (muSign sc 1 * frameSign sc 3) * (mannheimQuadA g h u ^ 3 * mannheimQuadN g h u) := by
          field_simp [hα_abs, hf_ne, hA_ne, hQ_ne]
      _ = _ := by rw [h_mu0, h_mu1]; ring
  have hpos_fac : (0 : ℝ) < (|α| * mannheimWeight g h u) ^ 2 * mannheimQuadA g h u ^ 3 *
      mannheimQuadQ g h u ^ 2 :=
    mul_pos (mul_pos (sq_pos_of_ne_zero (mul_ne_zero (abs_ne_zero.mpr hα) (hf_pos u hu).ne'))
      (pow_pos hA_pos 3)) (sq_pos_of_ne_zero hQ_ne)
  have h_abs_eq : ((|α| * mannheimWeight g h u) ^ 2 * mannheimQuadA g h u ^ 3 *
      mannheimQuadQ g h u ^ 2) * |muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2| =
      |mannheimQuadQ g h u ^ 3 - mannheimQuadA g h u ^ 3 * mannheimQuadN g h u| := by
    rw [← abs_of_pos hpos_fac, ← abs_mul, h_combo, abs_neg]
  have h_lhs_eq : ((|α| * mannheimWeight g h u) ^ 2 * mannheimQuadA g h u ^ 3 *
      mannheimQuadQ g h u ^ 2) * k₁ s =
      |α| * |mannheimQuadQ g h u ^ 3 - mannheimQuadA g h u ^ 3 * mannheimQuadN g h u| := by
    rw [← mannheimWeight_mul_sqrt_cancel hQ_ne, hk1_u]
    have hf_ne : mannheimWeight g h u ≠ 0 := (hf_pos u hu).ne'
    have hα_abs : |α| ≠ 0 := abs_ne_zero.mpr hα
    have hsqrtA_ne : Real.sqrt (mannheimQuadA g h u) ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
    rw [show mannheimQuadA g h u ^ 3 =
        (mannheimQuadA g h u * Real.sqrt (mannheimQuadA g h u)) ^ 2 by
      rw [mul_pow, Real.sq_sqrt hA_pos.le]; ring]
    field_simp [hα_abs, hf_ne, hA_ne, hsqrtA_ne]
  exact mul_left_cancel₀ hpos_fac.ne' (by rw [h_lhs_eq, ← h_abs_eq]; ring)

/-- **Case 1 & Case 3 `|α|` curvature relation**: when `sc = .timelikeFourth` or
`sc = .timelikeSecond` and `α ≠ 0`, `k₁ s = |α| * (k₁ s ^ 2 + k₂ s ^ 2)` on the curve. -/
theorem curvature_abs_relation_parametricMannheimCurve_timelikeFourth_or_Second
    {sc : SpacelikeFrenetCase} {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ} {u₀ : ℝ}
    {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ}
    (hsc : sc = .timelikeFourth ∨ sc = .timelikeSecond)
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t)
    (hFrenet : IsSpecialSpacelikeFrenetCurveOn sc
      (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
      e k₁ k₂ k₃ (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I)) :
    ∀ s ∈ arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I,
      k₁ s = |α| * (k₁ s ^ 2 + k₂ s ^ 2) := fun s hs ↦ by
  have hgen := curvature_abs_relation_parametricMannheimCurve
    hI_open hI_conv hu₀ hα hg hh hf_pos hFrenet s hs
  have hnn : (0 : ℝ) ≤ k₁ s ^ 2 + k₂ s ^ 2 := by positivity
  rcases hsc with rfl | rfl
  · simp only [muSign_timelikeFourth_zero, muSign_timelikeFourth_one, neg_one_mul, ← neg_add,
      abs_neg] at hgen
    rwa [abs_of_nonneg hnn] at hgen
  · simp only [muSign_timelikeSecond_zero, muSign_timelikeSecond_one, one_mul] at hgen
    rwa [abs_of_nonneg hnn] at hgen

/-- **Case 2 `|α|` curvature relation**: when `sc = .timelikeThird` and `α ≠ 0`,
`k₁ s = |α| * |k₁ s ^ 2 - k₂ s ^ 2|` on the curve. -/
theorem curvature_abs_relation_parametricMannheimCurve_timelikeThird {α : ℝ}
    {g h : ℝ → ℝ} {I : Set ℝ} {u₀ : ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t)
    (hFrenet : IsSpecialSpacelikeFrenetCurveOn .timelikeThird
      (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
      e k₁ k₂ k₃ (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I)) :
    ∀ s ∈ arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I,
      k₁ s = |α| * |k₁ s ^ 2 - k₂ s ^ 2| := fun s hs ↦ by
  have hgen := curvature_abs_relation_parametricMannheimCurve
    hI_open hI_conv hu₀ hα hg hh hf_pos hFrenet s hs
  simp only [muSign_timelikeThird_zero, muSign_timelikeThird_one, neg_one_mul, one_mul] at hgen
  rwa [show |-k₁ s ^ 2 + k₂ s ^ 2| = |k₁ s ^ 2 - k₂ s ^ 2| by
    rw [← abs_neg]; congr 1; ring] at hgen

/-- **Repaired Case 1 parametric curvature identity**: for `0 < α` and a Case 1
(`.timelikeFourth`) special spacelike Frenet frame on the unit-speed reparametrization of
`parametricMannheimCurve α g h u₀`, `k₁ s = α * (k₁ s ^ 2 + k₂ s ^ 2)` holds everywhere on `I`. -/
theorem curvature_relation_parametricMannheimCurve_timelikeFourth {α : ℝ} {g h : ℝ → ℝ}
    {I : Set ℝ} {u₀ : ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : 0 < α)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t)
    (hFrenet : IsSpecialSpacelikeFrenetCurveOn .timelikeFourth
      (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
      e k₁ k₂ k₃ (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I)) :
    (∀ s ∈ arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I,
      k₁ s = α * (k₁ s ^ 2 + k₂ s ^ 2)) ∧
    (∀ u ∈ I,
      k₁ (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u) =
        α * (k₁ (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u) ^ 2 +
          k₂ (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ u) ^ 2)) := by
  have hall : ∀ s ∈ arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I,
      k₁ s = α * (k₁ s ^ 2 + k₂ s ^ 2) := fun s hs ↦ by
    have h1 := curvature_abs_relation_parametricMannheimCurve_timelikeFourth_or_Second
      (Or.inl rfl) hI_open hI_conv hu₀ hα.ne' hg hh hf_pos hFrenet s hs
    rwa [abs_of_pos hα] at h1
  exact ⟨hall, fun u hu ↦ hall _ ⟨u, hu, rfl⟩⟩

/-- Existence of the Case 1 special spacelike Frenet frame along `cUnit := unitSpeedReparam
(parametricMannheimCurve α g h u₀) I u₀` whenever `0 < mannheimWeight g h t`,
`0 < mannheimQuadQ g h t`, `mannheimQuadN g h t < 0`, and `frenetK3 cUnit s ≠ 0` on the image. -/
theorem exist_isSpecialSpacelikeFrenetCurveOn_parametricMannheimCurve_timelikeFourth
    {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ} {u₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : α ≠ 0)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t)
    (hQ_pos : ∀ t ∈ I, 0 < mannheimQuadQ g h t)
    (hN_neg : ∀ t ∈ I, mannheimQuadN g h t < 0)
    (hk3_ne : ∀ s ∈ arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I,
      frenetK3 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀) s ≠ 0) :
    IsSpecialSpacelikeFrenetCurveOn .timelikeFourth
      (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
      (frenetFrame (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀))
      (frenetK1 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀))
      (frenetK2 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀))
      (frenetK3 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀))
      (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I) := by
  let c := parametricMannheimCurve α g h u₀
  let cUnit := unitSpeedReparam c I u₀
  let L := arcLengthMap c u₀ '' I
  let φ := Function.invFunOn (arcLengthMap c u₀) I
  have hc_cd := contDiffOn_parametricMannheimCurve α hI_open hI_conv hu₀ hg hh hf_pos
  have hc_sp := isSpacelikeCurveOn_parametricMannheimCurve hI_open hI_conv hu₀ hα hg hh hf_pos
  have hL_open := isOpen_image_arcLengthMap hI_open hI_conv hu₀ hc_cd hc_sp
  have hL_cd : ContDiffOn ℝ ∞ cUnit L :=
    contDiffOn_unitSpeedReparam hI_open hI_conv hu₀ hc_cd hc_sp
  have hL_unit := isUnitSpeedSpacelikeOn_unitSpeedReparam hI_open hI_conv hu₀ hc_cd hc_sp
  have hstep2 : ∀ s ∈ L,
      0 < frameSign .timelikeFourth 1 *
        minkowskiInner (deriv (frenetE1 cUnit) s) (deriv (frenetE1 cUnit) s) := fun s hs ↦ by
    have hu := invFunOn_arcLengthMap_mem hs
    rw [← arcLengthMap_invFunOn_apply hs,
      minkowskiInner_deriv_frenetE1_unitSpeedReparam hI_open hI_conv hu₀ hα hg hh hf_pos hu,
      frameSign_timelikeFourth, singleTimelikeSign_def]
    have hA_pos := mannheimQuadA_pos g h (φ s)
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul]
    exact mul_pos (mul_pos (sq_pos_of_ne_zero (inv_ne_zero (mul_ne_zero
      (mul_ne_zero (abs_ne_zero.mpr hα) (hf_pos _ hu).ne') (Real.sqrt_pos.mpr hA_pos).ne')))
      (sq_pos_of_ne_zero (inv_ne_zero hA_pos.ne'))) (hQ_pos _ hu)
  have hstep3 : ∀ s ∈ L,
      0 < frameSign .timelikeFourth 2 *
        minkowskiInner (frenetRem2 cUnit s) (frenetRem2 cUnit s) := fun s hs ↦ by
    have hu := invFunOn_arcLengthMap_mem hs
    rw [← arcLengthMap_invFunOn_apply hs,
      minkowskiInner_frenetRem2_unitSpeedReparam hI_open hI_conv hu₀ hα hg hh hf_pos hu,
      frameSign_timelikeFourth, singleTimelikeSign_def]
    have hQ_s := hQ_pos (φ s) hu
    have hN_s := hN_neg (φ s) hu
    rw [abs_of_pos hQ_s]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, one_mul]
    have hpos : 0 < (|α| * mannheimWeight g h (φ s))⁻¹ ^ 2 * (mannheimQuadQ g h (φ s))⁻¹ ^ 2 *
        (-mannheimQuadN g h (φ s)) :=
      mul_pos (mul_pos (sq_pos_of_ne_zero (inv_ne_zero (mul_ne_zero
        (abs_ne_zero.mpr hα) (hf_pos _ hu).ne')))
        (sq_pos_of_ne_zero (inv_ne_zero hQ_s.ne'))) (neg_pos.mpr hN_s)
    linarith
  exact isSpecialSpacelikeFrenetCurveOn_frenetFrame hL_open hL_cd hL_unit hstep2 hstep3 hk3_ne

/-- **Combined Frenet frame existence and curvature identity for `parametricMannheimCurve`**: given
`0 < α`, open convex `I`, `u₀ ∈ I`, smooth `g, h` on `I` with `0 < mannheimWeight g h t`,
`0 < mannheimQuadQ g h t`, `mannheimQuadN g h t < 0` on `I`, and nonvanishing `frenetK3 cUnit` on
the arc-length image, `cUnit := unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀` is a
`.timelikeFourth` special spacelike Frenet curve satisfying `k₁ s = α * (k₁ s ^ 2 + k₂ s ^ 2)`
at every point of the curve. -/
theorem isSpecialSpacelikeFrenetCurveOn_and_curvature_relation_parametricMannheimCurve
    {α : ℝ} {g h : ℝ → ℝ} {I : Set ℝ} {u₀ : ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (hu₀ : u₀ ∈ I) (hα : 0 < α)
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_pos : ∀ t ∈ I, 0 < mannheimWeight g h t)
    (hQ_pos : ∀ t ∈ I, 0 < mannheimQuadQ g h t)
    (hN_neg : ∀ t ∈ I, mannheimQuadN g h t < 0)
    (hk3_ne : ∀ s ∈ arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I,
      frenetK3 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀) s ≠ 0) :
    IsSpecialSpacelikeFrenetCurveOn .timelikeFourth
      (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀)
      (frenetFrame (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀))
      (frenetK1 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀))
      (frenetK2 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀))
      (frenetK3 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀))
      (arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I) ∧
    (∀ s ∈ arcLengthMap (parametricMannheimCurve α g h u₀) u₀ '' I,
      frenetK1 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀) s =
        α * (frenetK1 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀) s ^ 2 +
          frenetK2 (unitSpeedReparam (parametricMannheimCurve α g h u₀) I u₀) s ^ 2)) := by
  have hF := exist_isSpecialSpacelikeFrenetCurveOn_parametricMannheimCurve_timelikeFourth
    hI_open hI_conv hu₀ hα.ne' hg hh hf_pos hQ_pos hN_neg hk3_ne
  exact ⟨hF, (curvature_relation_parametricMannheimCurve_timelikeFourth
    hI_open hI_conv hu₀ hα hg hh hf_pos hF).1⟩

end Theorem34

/-! ### 5. Non-Vacuity Benchmark Witness -/

section BenchmarkWitness

/-- Concrete benchmark functions `g(u) = 2 * u`, `h(u) = 2` on `I = Metric.ball 0 (1 / 2)` with
`u₀ = 0`, `α = 1`: `mannheimQuadA = 5 + 4u^2 > 0`, `mannheimQuadQ = 15 - 4u^2 > 0`,
`mannheimQuadN = 4u^2 - 12 < 0`, and `0 < mannheimWeight g h t`, proving joint consistency of the
parametric-representation domain conditions. -/
theorem parametricMannheimCurve_benchmark_witness :
    ∃ (α : ℝ) (g h : ℝ → ℝ) (I : Set ℝ) (u₀ : ℝ),
      IsOpen I ∧ Convex ℝ I ∧ u₀ ∈ I ∧ 0 < α ∧
      ContDiffOn ℝ ∞ g I ∧ ContDiffOn ℝ ∞ h I ∧
      (∀ t ∈ I, 0 < mannheimWeight g h t) ∧
      (∀ t ∈ I, 0 < mannheimQuadQ g h t) ∧
      (∀ t ∈ I, mannheimQuadN g h t < 0) := by
  refine ⟨1, (fun u ↦ 2 * u), (fun _ ↦ 2), Metric.ball (0 : ℝ) (1 / 2), 0,
    Metric.isOpen_ball, convex_ball 0 (1 / 2), by simp [Metric.mem_ball], one_pos,
    (contDiff_const.mul contDiff_id).contDiffOn, contDiffOn_const, ?_⟩
  have hsetup : ∀ t ∈ Metric.ball (0 : ℝ) (1 / 2),
      0 < mannheimWeight (fun u ↦ 2 * u) (fun _ ↦ 2) t ∧
      0 < mannheimQuadQ (fun u ↦ 2 * u) (fun _ ↦ 2) t ∧
      mannheimQuadN (fun u ↦ 2 * u) (fun _ ↦ 2) t < 0 := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have htsq : t ^ 2 < 1 / 4 := by
      have h1 := sq_lt_sq' (by linarith [abs_nonneg t]) ht
      rw [sq_abs] at h1; linarith
    have htnn : 0 ≤ t ^ 2 := sq_nonneg t
    have hdg : deriv (fun u : ℝ ↦ 2 * u) t = 2 :=
      (by simpa using (hasDerivAt_id t).const_mul (2 : ℝ) :
        HasDerivAt (fun u : ℝ ↦ 2 * u) 2 t).deriv
    have hdh : deriv (fun _ : ℝ ↦ (2 : ℝ)) t = 0 := deriv_const t 2
    have hddg : deriv (deriv (fun u : ℝ ↦ 2 * u)) t = 0 := by
      rw [show deriv (fun u : ℝ ↦ 2 * u) = fun _ ↦ 2 from funext fun u ↦
        (by simpa using (hasDerivAt_id u).const_mul (2 : ℝ) :
          HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u).deriv, deriv_const]
    have hddh : deriv (deriv (fun _ : ℝ ↦ (2 : ℝ))) t = 0 := by
      rw [show deriv (fun _ : ℝ ↦ (2 : ℝ)) = fun _ ↦ 0 from funext fun u ↦ deriv_const u 2,
        deriv_const]
    have hq : mannheimQuadQ (fun u ↦ 2 * u) (fun _ ↦ 2) t = 15 - 4 * t ^ 2 := by
      rw [mannheimQuadQ_apply, hdg, hdh]; ring
    have hn : mannheimQuadN (fun u ↦ 2 * u) (fun _ ↦ 2) t = 4 * t ^ 2 - 12 := by
      rw [mannheimQuadN_apply, hdg, hdh, hddg, hddh]; ring
    have ha : mannheimQuadA (fun u ↦ 2 * u) (fun _ ↦ 2) t = 5 + 4 * t ^ 2 := by
      rw [mannheimQuadA_apply]; ring
    have hq_pos : 0 < 15 - 4 * t ^ 2 := by linarith
    have hn_neg : 4 * t ^ 2 - 12 < 0 := by linarith
    have hd_pos : 0 < (15 - 4 * t ^ 2) ^ 3 - (5 + 4 * t ^ 2) ^ 3 * (4 * t ^ 2 - 12) := by
      have hneg := mul_neg_of_pos_of_neg (pow_pos (by linarith : (0 : ℝ) < 5 + 4 * t ^ 2) 3) hn_neg
      linarith [pow_pos hq_pos 3]
    refine ⟨?_, by rw [hq]; exact hq_pos, by rw [hn]; exact hn_neg⟩
    rw [mannheimWeight_pos_iff, hq, hn, ha]; exact ⟨hq_pos.ne', hd_pos.ne'⟩
  exact ⟨fun t ht ↦ (hsetup t ht).1, fun t ht ↦ (hsetup t ht).2.1, fun t ht ↦ (hsetup t ht).2.2⟩

end BenchmarkWitness

end Papers.arxiv_1006_4470
