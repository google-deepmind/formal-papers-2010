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

public import Papers.arxiv_1006_4470.FrenetCurves

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Third-Normal Mate Curves and Constancy of Curvatures in $E_1^4$

Geometry of special spacelike Frenet curves in four-dimensional Minkowski space-time $E_1^4$ whose
first normal line coincides with the third normal line of a companion special spacelike Frenet
curve, from Section 3 (Theorem 3.3 and Equations (3.9)–(3.15)) of Ersoy, Tosun, and Matsuda
(`arXiv:1006.4470v1`), proved under standard Lean axioms:

1. **Third-normal mate predicate and affine/causal consequences**: `IsThirdNormalMateOn` defines
   smooth diffeomorphic correspondence `f : L → LStar` between two special spacelike Frenet curves
   `c` and `cStar` with `firstNormalLine c e s = thirdNormalLine cStar eStar (f s)` on `L`. From
   `firstNormalLine_eq_thirdNormalLine_iff`, we deduce `cStar (f s) ∈ firstNormalLine c e s`,
   inclusion `firstNormalLine c e s ≤ secondThirdNormalPlane cStar eStar (f s)`, collinearity
   `eStar (f s) 3 = ± e s 1`, and causal sign matching `frameSign scStar 3 = frameSign sc 1`.
2. **Offset scalar and differential equations (Equations (3.9)–(3.15))**: `thirdNormalOffsetFn`
   extracts the normal offset `α(s)` satisfying `cStar (f s) = c s + α(s) • e s 1` (Eq. (3.9)).
   Differentiating along an open set `L` yields Eq. (3.11), vanishing `deriv α s = 0` (hence
   constancy of `α` on preconnected open domains), Eq. (3.12), the Mannheim curvature relation
   `k₁ s + μ₁ α k₁(s)² + μ₂ α k₂(s)² = 0`, nonvanishing of `α` and `μ₁ k₁(s)² + μ₂ k₂(s)²`, the
   explicit rational formula Eq. (3.13), speed-squared identity `(deriv f s)² = 1 + μ₁ α k₁ s`,
   vanishing of `deriv k₁ s`, `deriv k₂ s`, and `deriv (deriv f) s`, and Equations (3.14)–(3.15).
3. **Constancy of the first and second curvatures (Theorem 3.3)**: on any nonempty preconnected
   open parameter domain `L`, the first and second curvatures `k₁` and `k₂` of a special spacelike
   Frenet curve admitting a third-normal mate are positive constants on `L`.
4. **Global intended-domain non-vacuity**: an explicit circular-hyperbolic helix pair on `Set.univ`
   demonstrating that `IsThirdNormalMateOn` and Theorem 3.3 are jointly inhabited in $E_1^4$.

## Main declarations

- `Papers.arxiv_1006_4470.IsThirdNormalMateOn`,
  `Papers.arxiv_1006_4470.IsThirdNormalMateOn.cStar_mem_firstNormalLine`,
  `Papers.arxiv_1006_4470.IsThirdNormalMateOn.firstNormalLine_le_secondThirdNormalPlane`,
  `Papers.arxiv_1006_4470.IsThirdNormalMateOn.eStar_three_eq_or_neg`,
  `Papers.arxiv_1006_4470.IsThirdNormalMateOn.frameSign_star_three_eq`
- `Papers.arxiv_1006_4470.thirdNormalOffsetFn`,
  `Papers.arxiv_1006_4470.IsThirdNormalMateOn.cStar_eq_add_smul`,
  `Papers.arxiv_1006_4470.IsThirdNormalMateOn.deriv_thirdNormalOffsetFn_eq_zero`,
  `Papers.arxiv_1006_4470.IsThirdNormalMateOn.thirdNormalOffsetFn_eq_of_isPreconnected`,
  `Papers.arxiv_1006_4470.IsThirdNormalMateOn.mannheim_relation`,
  `Papers.arxiv_1006_4470.IsThirdNormalMateOn.thirdNormalOffsetFn_eq_neg_div`,
  `Papers.arxiv_1006_4470.IsThirdNormalMateOn.sq_deriv_f_eq`
- `Papers.arxiv_1006_4470.deriv_curvatures_eq_zero_of_isThirdNormalMateOn`,
  `Papers.arxiv_1006_4470.curvatures_eq_of_isThirdNormalMateOn`,
  `Papers.arxiv_1006_4470.exists_pos_const_curvatures_of_isThirdNormalMateOn`,
  `Papers.arxiv_1006_4470.exists_pos_const_curvatures_of_exists_isThirdNormalMateOn`
- `Papers.arxiv_1006_4470.exists_isThirdNormalMateOn_univ`

## Source correspondence

- `main.tex` (`arXiv:1006.4470v1`), Section 3, Theorem 3.3 and
  Equations (3.9)–(3.15) (lines 666–885).

## Formalization notes

None in Theorem 3.3 or numbered Equations (3.9) and (3.11)–(3.15). In intermediate unnumbered
displays during the proof of Theorem 3.3, line 700 omits the square on `α'(s)` inside the
arc-length integrand of Eq. (3.10) (prior to showing `α'(s) = 0`), line 809 omits the derivative
prime on `(α k₂(s) / f'(s))` (restored on line 820), and lines 818 and 827 write `μ₁` for the
companion frame sign `μ₁*` on `e₁*(f(s))` (which is orthogonal to `e₄*(f(s))` and drops out).
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology
open PseudoEuclidean

namespace Papers.arxiv_1006_4470

/-! ### 1. Third-Normal Mate Predicate and Affine/Causal Consequences -/

section ThirdNormalMatePredicate

/-- Two special spacelike Frenet curves `(c, e, k₁, k₂, k₃)` on `L` and
`(cStar, eStar, k₁Star, k₂Star, k₃Star)` on `LStar` form a *third-normal mate pair* via `f : ℝ → ℝ`
if `f` is $C^\infty$ on `L`, maps `L` bijectively onto `LStar` with nonvanishing derivative, and
identifies the first normal line of `c` at `s` with the third normal line of `cStar` at `f s` for
every `s ∈ L`. -/
def IsThirdNormalMateOn (sc scStar : SpacelikeFrenetCase)
    (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (k₁ k₂ k₃ : ℝ → ℝ) (L : Set ℝ)
    (cStar : ℝ → Fin 4 → ℝ) (eStar : ℝ → Fin 4 → Fin 4 → ℝ)
    (k₁Star k₂Star k₃Star : ℝ → ℝ) (LStar : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L ∧
  IsSpecialSpacelikeFrenetCurveOn scStar cStar eStar k₁Star k₂Star k₃Star LStar ∧
  ContDiffOn ℝ ∞ f L ∧ Set.BijOn f L LStar ∧ (∀ s ∈ L, deriv f s ≠ 0) ∧
  (∀ s ∈ L, firstNormalLine c e s = thirdNormalLine cStar eStar (f s))

lemma isThirdNormalMateOn_def (sc scStar : SpacelikeFrenetCase)
    (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (k₁ k₂ k₃ : ℝ → ℝ) (L : Set ℝ)
    (cStar : ℝ → Fin 4 → ℝ) (eStar : ℝ → Fin 4 → Fin 4 → ℝ)
    (k₁Star k₂Star k₃Star : ℝ → ℝ) (LStar : Set ℝ) (f : ℝ → ℝ) :
    IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f = (
      IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L ∧
      IsSpecialSpacelikeFrenetCurveOn scStar cStar eStar k₁Star k₂Star k₃Star LStar ∧
      ContDiffOn ℝ ∞ f L ∧ Set.BijOn f L LStar ∧ (∀ s ∈ L, deriv f s ≠ 0) ∧
      (∀ s ∈ L, firstNormalLine c e s = thirdNormalLine cStar eStar (f s))) := rfl

@[simp, grind =] lemma isThirdNormalMateOn_iff
    {sc scStar : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {cStar : ℝ → Fin 4 → ℝ} {eStar : ℝ → Fin 4 → Fin 4 → ℝ}
    {k₁Star k₂Star k₃Star : ℝ → ℝ} {LStar : Set ℝ} {f : ℝ → ℝ} :
    IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f ↔
      IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L ∧
      IsSpecialSpacelikeFrenetCurveOn scStar cStar eStar k₁Star k₂Star k₃Star LStar ∧
      ContDiffOn ℝ ∞ f L ∧ Set.BijOn f L LStar ∧ (∀ s ∈ L, deriv f s ≠ 0) ∧
      (∀ s ∈ L, firstNormalLine c e s = thirdNormalLine cStar eStar (f s)) := Iff.rfl

private lemma abs_frameSign_eq (sc : SpacelikeFrenetCase) (i : Fin 4) :
    |frameSign sc i| = 1 := by
  rcases (isCausalSignVec_iff_eq_one_or_neg_one.mp (isCausalSignVec_frameSign sc)) i with h | h <;>
    simp [h]

private lemma frameSign_ne_zero (sc : SpacelikeFrenetCase) (i : Fin 4) :
    frameSign sc i ≠ 0 := by
  intro h; have habs := abs_frameSign_eq sc i; rw [h, abs_zero] at habs; norm_num at habs

private lemma muSign_ne_zero (sc : SpacelikeFrenetCase) (i : Fin 3) :
    muSign sc i ≠ 0 := by
  intro h
  have hmul := (isCausalSignVec_muSign sc).mul_self i
  rw [h, mul_zero] at hmul; norm_num at hmul

namespace IsThirdNormalMateOn

variable {sc scStar : SpacelikeFrenetCase}
  {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
  {cStar : ℝ → Fin 4 → ℝ} {eStar : ℝ → Fin 4 → Fin 4 → ℝ}
  {k₁Star k₂Star k₃Star : ℝ → ℝ} {LStar : Set ℝ} {f : ℝ → ℝ}

/-- Primary special spacelike Frenet curve datum `(c, e, k₁, k₂, k₃)` on `L`. -/
theorem frenetCurve
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f) :
    IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L := h.1

/-- Companion special spacelike Frenet curve datum `(cStar, eStar, k₁Star, k₂Star, k₃Star)` on
`LStar`. -/
theorem frenetCurve_star
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f) :
    IsSpecialSpacelikeFrenetCurveOn scStar cStar eStar k₁Star k₂Star k₃Star LStar := h.2.1

/-- Smoothness (`ContDiffOn ℝ ∞`) of the correspondence map `f` on `L`. -/
theorem contDiffOn_f
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f) :
    ContDiffOn ℝ ∞ f L := h.2.2.1

/-- Bijectivity of `f` from `L` onto `LStar`. -/
theorem bijOn_f
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f) :
    Set.BijOn f L LStar := h.2.2.2.1

/-- Membership `f s ∈ LStar` for `s ∈ L`. -/
theorem mapsTo_f
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    {s : ℝ} (hs : s ∈ L) : f s ∈ LStar := h.bijOn_f.mapsTo hs

/-- Nonvanishing `deriv f s ≠ 0` at `s ∈ L`. -/
theorem deriv_f_ne_zero
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    {s : ℝ} (hs : s ∈ L) : deriv f s ≠ 0 := h.2.2.2.2.1 s hs

/-- Coincidence of normal affine lines `firstNormalLine c e s = thirdNormalLine cStar eStar (f s)`
at `s ∈ L`. -/
theorem firstNormalLine_eq
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    {s : ℝ} (hs : s ∈ L) :
    firstNormalLine c e s = thirdNormalLine cStar eStar (f s) := h.2.2.2.2.2 s hs

/-- Restriction of `IsThirdNormalMateOn` to a subset `J ⊆ L` with image `f '' J`. -/
theorem mono {J : Set ℝ}
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hJL : J ⊆ L) :
    IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ J
      cStar eStar k₁Star k₂Star k₃Star (f '' J) f :=
  ⟨h.frenetCurve.mono hJL,
    h.frenetCurve_star.mono (Set.image_subset_iff.mpr fun _ hs ↦ h.mapsTo_f (hJL hs)),
    h.contDiffOn_f.mono hJL, (h.bijOn_f.injOn.mono hJL).bijOn_image,
    fun _ hs ↦ h.deriv_f_ne_zero (hJL hs), fun _ hs ↦ h.firstNormalLine_eq (hJL hs)⟩

private lemma cStar_mem_and_collinear
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    {s : ℝ} (hs : s ∈ L) :
    cStar (f s) ∈ firstNormalLine c e s ∧
      (eStar (f s) 3 = e s 1 ∨ eStar (f s) 3 = -e s 1) := by
  have hu1 : |minkowskiInner (e s 1) (e s 1)| = 1 := by
    rw [minkowskiInner_def, (h.frenetCurve.isPseudoOrthonormalFrame hs).signedInner_self 1,
      abs_frameSign_eq]
  have hu3 : |minkowskiInner (eStar (f s) 3) (eStar (f s) 3)| = 1 := by
    rw [minkowskiInner_def,
      (h.frenetCurve_star.isPseudoOrthonormalFrame (h.mapsTo_f hs)).signedInner_self 3,
      abs_frameSign_eq]
  exact (firstNormalLine_eq_thirdNormalLine_iff hu1 hu3).mp (h.firstNormalLine_eq hs)

/-- The companion curve point `cStar (f s)` lies on `firstNormalLine c e s` for every `s ∈ L`. -/
theorem cStar_mem_firstNormalLine
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    {s : ℝ} (hs : s ∈ L) :
    cStar (f s) ∈ firstNormalLine c e s :=
  (h.cStar_mem_and_collinear hs).1

/-- The primary curve point `c s` lies on `thirdNormalLine cStar eStar (f s)` for every `s ∈ L`. -/
theorem c_mem_thirdNormalLine_star
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    {s : ℝ} (hs : s ∈ L) :
    c s ∈ thirdNormalLine cStar eStar (f s) := by
  rw [← h.firstNormalLine_eq hs]
  exact self_mem_firstNormalLine c e s

/-- Every third-normal mate satisfies the generalized Mannheim inclusion
`firstNormalLine c e s ≤ secondThirdNormalPlane cStar eStar (f s)` on `L`. -/
theorem firstNormalLine_le_secondThirdNormalPlane
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    {s : ℝ} (hs : s ∈ L) :
    firstNormalLine c e s ≤ secondThirdNormalPlane cStar eStar (f s) := by
  rw [h.firstNormalLine_eq hs, secondThirdNormalPlane_def]
  exact le_sup_right

/-- Collinearity of the companion fourth Frenet leg and the primary second Frenet leg:
`eStar (f s) 3 = e s 1 ∨ eStar (f s) 3 = -e s 1` for every `s ∈ L`. -/
theorem eStar_three_eq_or_neg
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    {s : ℝ} (hs : s ∈ L) :
    eStar (f s) 3 = e s 1 ∨ eStar (f s) 3 = -e s 1 :=
  (h.cStar_mem_and_collinear hs).2

/-- Symmetric collinearity `e s 1 = eStar (f s) 3 ∨ e s 1 = -eStar (f s) 3` at `s ∈ L`. -/
theorem e_one_eq_or_neg
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    {s : ℝ} (hs : s ∈ L) :
    e s 1 = eStar (f s) 3 ∨ e s 1 = -eStar (f s) 3 := by
  rcases h.eStar_three_eq_or_neg hs with heq | heq
  · exact Or.inl heq.symm
  · exact Or.inr (by rw [heq, neg_neg])

/-- Causal sign matching `frameSign scStar 3 = frameSign sc 1` whenever `L` contains a point `s`. -/
theorem frameSign_star_three_eq
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    {s : ℝ} (hs : s ∈ L) :
    frameSign scStar 3 = frameSign sc 1 := by
  rw [← (h.frenetCurve_star.isPseudoOrthonormalFrame (h.mapsTo_f hs)).signedInner_self 3,
    ← (h.frenetCurve.isPseudoOrthonormalFrame hs).signedInner_self 1]
  rcases h.eStar_three_eq_or_neg hs with heq | heq
  · rw [heq]
  · rw [heq, signedInner_neg_left, signedInner_neg_right, neg_neg]

end IsThirdNormalMateOn

end ThirdNormalMatePredicate

/-! ### 2. Normal Offset Function and Differential Equations (3.9)–(3.15) -/

section OffsetAndDifferentialEquations

/-- Signed normal offset scalar `α(s) = ε₂ ⟨c*(f(s)) - c(s), e₂(s)⟩` along the first normal line. -/
def thirdNormalOffsetFn (sc : SpacelikeFrenetCase)
    (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ)
    (cStar : ℝ → Fin 4 → ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  frameSign sc 1 * minkowskiInner (cStar (f s) - c s) (e s 1)

lemma thirdNormalOffsetFn_def (sc : SpacelikeFrenetCase)
    (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ)
    (cStar : ℝ → Fin 4 → ℝ) (f : ℝ → ℝ) (s : ℝ) :
    thirdNormalOffsetFn sc c e cStar f s =
      frameSign sc 1 * minkowskiInner (cStar (f s) - c s) (e s 1) := rfl

@[simp, grind =] lemma thirdNormalOffsetFn_apply (sc : SpacelikeFrenetCase)
    (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ)
    (cStar : ℝ → Fin 4 → ℝ) (f : ℝ → ℝ) (s : ℝ) :
    thirdNormalOffsetFn sc c e cStar f s =
      frameSign sc 1 * minkowskiInner (cStar (f s) - c s) (e s 1) := rfl

private lemma contDiffOn_minkowskiInner_vec {v w : ℝ → Fin 4 → ℝ} {L : Set ℝ}
    (hv : ContDiffOn ℝ ∞ v L) (hw : ContDiffOn ℝ ∞ w L) :
    ContDiffOn ℝ ∞ (fun s ↦ minkowskiInner (v s) (w s)) L := by
  have hvi := contDiffOn_pi.mp hv; have hwi := contDiffOn_pi.mp hw
  exact (((((hvi 0).neg.mul (hwi 0)).add ((hvi 1).mul (hwi 1))).add
    ((hvi 2).mul (hwi 2))).add ((hvi 3).mul (hwi 3))).congr fun _ _ ↦ by
      simp [minkowskiInner_apply]

private lemma eq_of_deriv_eq_zero_on {g : ℝ → ℝ} {L : Set ℝ}
    (hL_conn : IsPreconnected L)
    (hg : ContDiffOn ℝ ∞ g L) (hd : ∀ s ∈ L, deriv g s = 0) :
    ∀ s₁ ∈ L, ∀ s₂ ∈ L, g s₁ = g s₂ := by
  have hconv : Convex ℝ L := hL_conn.convex
  have hcont : ContinuousOn g L := hg.continuousOn
  have hdiff : DifferentiableOn ℝ g (interior L) :=
    (hg.differentiableOn (by simp)).mono interior_subset
  have hmono : MonotoneOn g L := monotoneOn_of_deriv_nonneg hconv hcont hdiff fun s hs ↦ by
    rw [hd s (interior_subset hs)]
  have hanti : AntitoneOn g L := antitoneOn_of_deriv_nonpos hconv hcont hdiff fun s hs ↦ by
    rw [hd s (interior_subset hs)]
  intro s₁ hs₁ s₂ hs₂
  rcases le_total s₁ s₂ with hle | hle
  · exact le_antisymm (hmono hs₁ hs₂ hle) (hanti hs₁ hs₂ hle)
  · exact (le_antisymm (hmono hs₂ hs₁ hle) (hanti hs₂ hs₁ hle)).symm

private lemma eventuallyEq_const_of_deriv_eq_zero_on {g : ℝ → ℝ} {L : Set ℝ}
    (hL_open : IsOpen L) (hg : ContDiffOn ℝ ∞ g L) (hd : ∀ t ∈ L, deriv g t = 0)
    {s : ℝ} (hs : s ∈ L) :
    g =ᶠ[𝓝 s] fun _ ↦ g s := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hL_open s hs
  have hconst := eq_of_deriv_eq_zero_on (convex_ball s r).isPreconnected
    (hg.mono hball) (fun t ht ↦ hd t (hball ht))
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds s hr_pos) fun t ht ↦
    hconst t ht s (Metric.mem_ball_self hr_pos)

namespace IsThirdNormalMateOn

variable {sc scStar : SpacelikeFrenetCase}
  {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
  {cStar : ℝ → Fin 4 → ℝ} {eStar : ℝ → Fin 4 → Fin 4 → ℝ}
  {k₁Star k₂Star k₃Star : ℝ → ℝ} {LStar : Set ℝ} {f : ℝ → ℝ}

/-- Companion parametrization identity `cStar (f s) = c s + thirdNormalOffsetFn ... s • e s 1`
for every `s ∈ L`. -/
theorem cStar_eq_add_smul
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    {s : ℝ} (hs : s ∈ L) :
    cStar (f s) = c s + thirdNormalOffsetFn sc c e cStar f s • e s 1 := by
  obtain ⟨t, ht⟩ := mem_firstNormalLine_iff.mp (h.cStar_mem_firstNormalLine hs)
  have hsub : cStar (f s) - c s = t • e s 1 := by rw [ht, add_sub_cancel_left]
  have ht_eq : thirdNormalOffsetFn sc c e cStar f s = t := by
    rw [thirdNormalOffsetFn_def, hsub, minkowskiInner_def, signedInner_smul_left,
      (h.frenetCurve.isPseudoOrthonormalFrame hs).signedInner_self 1]
    linear_combination t * (isCausalSignVec_frameSign sc).mul_self 1
  rw [ht_eq, ht]

/-- Smoothness (`ContDiffOn ℝ ∞`) of `thirdNormalOffsetFn sc c e cStar f` on `L`. -/
theorem contDiffOn_thirdNormalOffsetFn
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f) :
    ContDiffOn ℝ ∞ (thirdNormalOffsetFn sc c e cStar f) L := by
  have hcStar_comp : ContDiffOn ℝ ∞ (fun s ↦ cStar (f s)) L :=
    h.frenetCurve_star.contDiffOn_curve.comp h.contDiffOn_f h.bijOn_f.mapsTo
  exact contDiffOn_const.mul (contDiffOn_minkowskiInner_vec
    (hcStar_comp.sub h.frenetCurve.contDiffOn_curve) (h.frenetCurve.contDiffOn_frame 1))

/-- First derivative expansion of `cStar (f s) = c s + α(s) e₂(s)` along an open domain `L`,
retaining the `deriv α s • e s 1` term prior to showing `deriv α s = 0`. -/
theorem deriv_f_smul_eStar_zero_eq_with_deriv_offset
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    deriv f s • eStar (f s) 0 =
      (1 + muSign sc 0 * thirdNormalOffsetFn sc c e cStar f s * k₁ s) • e s 0 +
      deriv (thirdNormalOffsetFn sc c e cStar f) s • e s 1 +
      (thirdNormalOffsetFn sc c e cStar f s * k₂ s) • e s 2 := by
  let α := thirdNormalOffsetFn sc c e cStar f
  have hdf : HasDerivAt f (deriv f s) s :=
    ((h.contDiffOn_f.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hdα : HasDerivAt α (deriv α s) s :=
    ((h.contDiffOn_thirdNormalOffsetFn.contDiffAt (hL_open.mem_nhds hs)).differentiableAt
      (by simp)).hasDerivAt
  have hlhs : HasDerivAt (fun t ↦ cStar (f t)) (deriv f s • eStar (f s) 0) s :=
    (h.frenetCurve_star.hasDerivAt_curve (h.mapsTo_f hs)).scomp s hdf
  have hrhs := (h.frenetCurve.hasDerivAt_curve hs).fun_add
    (hdα.fun_smul (h.frenetCurve.hasDerivAt_e1 hs))
  have hev : (fun t ↦ cStar (f t)) =ᶠ[𝓝 s] fun t ↦ c t + α t • e t 1 :=
    Filter.eventually_of_mem (hL_open.mem_nhds hs) fun _ ht ↦ h.cStar_eq_add_smul ht
  rw [hlhs.unique (hrhs.congr_of_eventuallyEq hev)]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, α]
  ring

/-- Vanishing `deriv (thirdNormalOffsetFn sc c e cStar f) s = 0` at every `s ∈ L` on an open set
`L`. -/
theorem deriv_thirdNormalOffsetFn_eq_zero
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    deriv (thirdNormalOffsetFn sc c e cStar f) s = 0 := by
  have heq := congr_arg (fun v ↦ minkowskiInner v (e s 1))
    (h.deriv_f_smul_eStar_zero_eq_with_deriv_offset hL_open hs)
  have hlhs : minkowskiInner (deriv f s • eStar (f s) 0) (e s 1) = 0 := by
    have horth : minkowskiInner (eStar (f s) 0) (eStar (f s) 3) = 0 := by
      rw [minkowskiInner_def]
      exact (h.frenetCurve_star.isPseudoOrthonormalFrame (h.mapsTo_f hs)).signedInner_of_ne
        (by decide)
    rcases h.e_one_eq_or_neg hs with he1 | he1
    · rw [he1, minkowskiInner_def, signedInner_smul_left, ← minkowskiInner_def, horth, mul_zero]
    · rw [he1, minkowskiInner_def, signedInner_smul_left, signedInner_neg_right,
        ← minkowskiInner_def, horth, neg_zero, mul_zero]
  have hfr := h.frenetCurve.isPseudoOrthonormalFrame hs
  rw [hlhs, minkowskiInner_def, signedInner_add_left, signedInner_add_left,
    signedInner_smul_left, signedInner_smul_left, signedInner_smul_left,
    hfr.signedInner_of_ne (by decide : (0 : Fin 4) ≠ 1),
    hfr.signedInner_self 1,
    hfr.signedInner_of_ne (by decide : (2 : Fin 4) ≠ 1),
    mul_zero, zero_add, mul_zero, add_zero] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_right (frameSign_ne_zero sc 1)

/-- Constancy of `thirdNormalOffsetFn sc c e cStar f` on any preconnected open set `L`. -/
theorem thirdNormalOffsetFn_eq_of_isPreconnected
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) (hL_conn : IsPreconnected L) :
    ∀ s₁ ∈ L, ∀ s₂ ∈ L,
      thirdNormalOffsetFn sc c e cStar f s₁ = thirdNormalOffsetFn sc c e cStar f s₂ :=
  eq_of_deriv_eq_zero_on hL_conn h.contDiffOn_thirdNormalOffsetFn
    fun _ hs ↦ h.deriv_thirdNormalOffsetFn_eq_zero hL_open hs

private lemma eventuallyEq_const_thirdNormalOffsetFn
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    thirdNormalOffsetFn sc c e cStar f =ᶠ[𝓝 s] fun _ ↦ thirdNormalOffsetFn sc c e cStar f s :=
  eventuallyEq_const_of_deriv_eq_zero_on hL_open h.contDiffOn_thirdNormalOffsetFn
    (fun _ ht ↦ h.deriv_thirdNormalOffsetFn_eq_zero hL_open ht) hs

/-- Simplified tangent relation `deriv f s • eStar (f s) 0 = (1 + μ₁ α k₁) e₀ + (α k₂) e₂` on an
open set `L`. -/
theorem deriv_f_smul_eStar_zero_eq
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    deriv f s • eStar (f s) 0 =
      (1 + muSign sc 0 * thirdNormalOffsetFn sc c e cStar f s * k₁ s) • e s 0 +
      (thirdNormalOffsetFn sc c e cStar f s * k₂ s) • e s 2 := by
  rw [h.deriv_f_smul_eStar_zero_eq_with_deriv_offset hL_open hs,
    h.deriv_thirdNormalOffsetFn_eq_zero hL_open hs, zero_smul, add_zero]

/-- Explicit decomposition of the companion unit tangent vector `eStar (f s) 0` in the span of
`e s 0` and `e s 2` on an open set `L`. -/
theorem eStar_zero_eq
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    eStar (f s) 0 =
      ((1 + muSign sc 0 * thirdNormalOffsetFn sc c e cStar f s * k₁ s) / deriv f s) • e s 0 +
      ((thirdNormalOffsetFn sc c e cStar f s * k₂ s) / deriv f s) • e s 2 := by
  have hdf_ne := h.deriv_f_ne_zero hs
  have h1 := congr_arg ((deriv f s)⁻¹ • ·) (h.deriv_f_smul_eStar_zero_eq hL_open hs)
  rw [inv_smul_smul₀ hdf_ne, smul_add, smul_smul, smul_smul, ← div_eq_inv_mul,
    ← div_eq_inv_mul] at h1
  exact h1

/-- Differentiation of `eStar (f s) 0` along an open set `L`, expressing
`(deriv f s * k₁Star (f s)) • eStar (f s) 1` in the primary Frenet frame `{e₀, e₁, e₂, e₃}`. -/
theorem deriv_f_mul_k₁Star_smul_eStar_one_eq
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    (deriv f s * k₁Star (f s)) • eStar (f s) 1 =
      deriv (fun t ↦ (1 + muSign sc 0 * thirdNormalOffsetFn sc c e cStar f s * k₁ t) /
        deriv f t) s • e s 0 +
      ((k₁ s + muSign sc 0 * thirdNormalOffsetFn sc c e cStar f s * k₁ s ^ 2 +
        muSign sc 1 * thirdNormalOffsetFn sc c e cStar f s * k₂ s ^ 2) / deriv f s) • e s 1 +
      deriv (fun t ↦ (thirdNormalOffsetFn sc c e cStar f s * k₂ t) / deriv f t) s • e s 2 +
      ((thirdNormalOffsetFn sc c e cStar f s * k₂ s * k₃ s) / deriv f s) • e s 3 := by
  let a := thirdNormalOffsetFn sc c e cStar f s
  let u₁ : ℝ → ℝ := fun t ↦ (1 + muSign sc 0 * a * k₁ t) / deriv f t
  let u₃ : ℝ → ℝ := fun t ↦ (a * k₂ t) / deriv f t
  have hdf_cd : ContDiffOn ℝ ∞ (deriv f) L := h.contDiffOn_f.deriv_of_isOpen hL_open (by simp)
  have hu₁_cd : ContDiffOn ℝ ∞ u₁ L :=
    (contDiffOn_const.add (contDiffOn_const.mul h.frenetCurve.contDiffOn_k₁)).div hdf_cd
      fun _ ht ↦ h.deriv_f_ne_zero ht
  have hu₃_cd : ContDiffOn ℝ ∞ u₃ L :=
    (contDiffOn_const.mul h.frenetCurve.contDiffOn_k₂).div hdf_cd fun _ ht ↦ h.deriv_f_ne_zero ht
  have hdf : HasDerivAt f (deriv f s) s :=
    ((h.contDiffOn_f.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hdu₁ : HasDerivAt u₁ (deriv u₁ s) s :=
    ((hu₁_cd.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hdu₃ : HasDerivAt u₃ (deriv u₃ s) s :=
    ((hu₃_cd.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hlhs : HasDerivAt (fun t ↦ eStar (f t) 0)
      (deriv f s • (k₁Star (f s) • eStar (f s) 1)) s :=
    (h.frenetCurve_star.hasDerivAt_e0 (h.mapsTo_f hs)).scomp s hdf
  have hrhs := (hdu₁.fun_smul (h.frenetCurve.hasDerivAt_e0 hs)).fun_add
    (hdu₃.fun_smul (h.frenetCurve.hasDerivAt_e2 hs))
  have hev : (fun t ↦ eStar (f t) 0) =ᶠ[𝓝 s] fun t ↦ u₁ t • e t 0 + u₃ t • e t 2 := by
    filter_upwards [hL_open.mem_nhds hs, h.eventuallyEq_const_thirdNormalOffsetFn hL_open hs]
      with t ht hαt
    have he0 := h.eStar_zero_eq hL_open ht
    have hα_eq : thirdNormalOffsetFn sc c e cStar f t = a := hαt
    rw [he0, hα_eq]
  have heq := hlhs.unique (hrhs.congr_of_eventuallyEq hev)
  rw [smul_smul] at heq
  rw [heq]
  have hdf_ne := h.deriv_f_ne_zero hs
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u₁, u₃, a]
  field_simp [hdf_ne]
  ring

/-- Mannheim curvature relation `k₁ s + μ₁ α k₁(s)² + μ₂ α k₂(s)² = 0` along an open set `L`. -/
theorem mannheim_relation
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    k₁ s + muSign sc 0 * thirdNormalOffsetFn sc c e cStar f s * k₁ s ^ 2 +
      muSign sc 1 * thirdNormalOffsetFn sc c e cStar f s * k₂ s ^ 2 = 0 := by
  have heq := congr_arg (fun v ↦ minkowskiInner v (e s 1))
    (h.deriv_f_mul_k₁Star_smul_eStar_one_eq hL_open hs)
  have hlhs : minkowskiInner ((deriv f s * k₁Star (f s)) • eStar (f s) 1) (e s 1) = 0 := by
    have horth : minkowskiInner (eStar (f s) 1) (eStar (f s) 3) = 0 := by
      rw [minkowskiInner_def]
      exact (h.frenetCurve_star.isPseudoOrthonormalFrame (h.mapsTo_f hs)).signedInner_of_ne
        (by decide)
    rcases h.e_one_eq_or_neg hs with he1 | he1
    · rw [he1, minkowskiInner_def, signedInner_smul_left, ← minkowskiInner_def, horth, mul_zero]
    · rw [he1, minkowskiInner_def, signedInner_smul_left, signedInner_neg_right,
        ← minkowskiInner_def, horth, neg_zero, mul_zero]
  have hfr := h.frenetCurve.isPseudoOrthonormalFrame hs
  rw [hlhs, minkowskiInner_def, signedInner_add_left, signedInner_add_left, signedInner_add_left,
    signedInner_smul_left, signedInner_smul_left, signedInner_smul_left, signedInner_smul_left,
    hfr.signedInner_of_ne (by decide : (0 : Fin 4) ≠ 1),
    hfr.signedInner_self 1,
    hfr.signedInner_of_ne (by decide : (2 : Fin 4) ≠ 1),
    hfr.signedInner_of_ne (by decide : (3 : Fin 4) ≠ 1),
    mul_zero, zero_add, mul_zero, add_zero, mul_zero, add_zero] at heq
  have hdiv : (k₁ s + muSign sc 0 * thirdNormalOffsetFn sc c e cStar f s * k₁ s ^ 2 +
      muSign sc 1 * thirdNormalOffsetFn sc c e cStar f s * k₂ s ^ 2) / deriv f s = 0 :=
    (mul_eq_zero.mp heq.symm).resolve_right (frameSign_ne_zero sc 1)
  exact (div_eq_zero_iff.mp hdiv).resolve_right (h.deriv_f_ne_zero hs)

/-- Nonvanishing `μ₁ k₁(s)² + μ₂ k₂(s)² ≠ 0` along an open set `L`. -/
theorem weighted_sq_curvatures_ne_zero
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2 ≠ 0 := by
  intro hzero
  have hm := h.mannheim_relation hL_open hs
  have hlin : k₁ s + thirdNormalOffsetFn sc c e cStar f s *
      (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2) = 0 := by linear_combination hm
  rw [hzero, mul_zero, add_zero] at hlin
  exact (h.frenetCurve.k₁_ne_zero hs) hlin

/-- Nonvanishing `thirdNormalOffsetFn sc c e cStar f s ≠ 0` along an open set `L`. -/
theorem thirdNormalOffsetFn_ne_zero
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    thirdNormalOffsetFn sc c e cStar f s ≠ 0 := by
  intro hzero
  have hm := h.mannheim_relation hL_open hs
  rw [hzero] at hm
  simp only [mul_zero, zero_mul, add_zero] at hm
  exact (h.frenetCurve.k₁_ne_zero hs) hm

/-- Rational expression `α = -k₁(s) / (μ₁ k₁(s)² + μ₂ k₂(s)²)` for the normal offset on an open
set `L`. -/
theorem thirdNormalOffsetFn_eq_neg_div
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    thirdNormalOffsetFn sc c e cStar f s =
      -k₁ s / (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2) := by
  have hden := h.weighted_sq_curvatures_ne_zero hL_open hs
  have hm := h.mannheim_relation hL_open hs
  rw [eq_div_iff hden]
  linear_combination hm

/-- Speed-squared identity `(deriv f s) ^ 2 = 1 + μ₁ α k₁(s)` on an open set `L`. -/
theorem sq_deriv_f_eq
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    (deriv f s) ^ 2 = 1 + muSign sc 0 * thirdNormalOffsetFn sc c e cStar f s * k₁ s := by
  let α := thirdNormalOffsetFn sc c e cStar f s
  have hv := h.deriv_f_smul_eStar_zero_eq hL_open hs
  have hinner := congr_arg (fun v ↦ minkowskiInner v v) hv
  have hfr := h.frenetCurve.isPseudoOrthonormalFrame hs
  have hfrStar := h.frenetCurve_star.isPseudoOrthonormalFrame (h.mapsTo_f hs)
  rw [minkowskiInner_def, minkowskiInner_def, signedInner_smul_left, signedInner_smul_right,
    hfrStar.signedInner_self 0, frameSign_zero, mul_one,
    signedInner_add_left, signedInner_add_right, signedInner_add_right,
    signedInner_smul_left, signedInner_smul_right,
    signedInner_smul_left, signedInner_smul_right,
    signedInner_smul_left, signedInner_smul_right,
    signedInner_smul_left, signedInner_smul_right,
    hfr.signedInner_self 0, frameSign_zero,
    hfr.signedInner_of_ne (by decide : (0 : Fin 4) ≠ 2),
    hfr.signedInner_of_ne (by decide : (2 : Fin 4) ≠ 0),
    hfr.signedInner_self 2, frameSign_two_eq_mul_muSign] at hinner
  have hm := h.mannheim_relation hL_open hs
  linear_combination hinner + muSign sc 0 * α * hm

/-- Strict positivity `0 < 1 + μ₁ α k₁(s)` on an open set `L`. -/
theorem one_add_muSign_mul_offset_mul_k₁_pos
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    0 < 1 + muSign sc 0 * thirdNormalOffsetFn sc c e cStar f s * k₁ s := by
  rw [← h.sq_deriv_f_eq hL_open hs]
  exact sq_pos_of_ne_zero (h.deriv_f_ne_zero hs)

private lemma exists_sign_eventuallyEq_eStar_three
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (fun t ↦ eStar (f t) 3) =ᶠ[𝓝 s] fun t ↦ σ • e t 1 := by
  let g : ℝ → ℝ := fun t ↦ frameSign sc 1 * minkowskiInner (eStar (f t) 3) (e t 1)
  have heStar3_cd : ContDiffOn ℝ ∞ (fun t ↦ eStar (f t) 3) L :=
    (h.frenetCurve_star.contDiffOn_frame 3).comp h.contDiffOn_f h.bijOn_f.mapsTo
  have hg_cd : ContDiffOn ℝ ∞ g L :=
    contDiffOn_const.mul (contDiffOn_minkowskiInner_vec heStar3_cd
      (h.frenetCurve.contDiffOn_frame 1))
  have hg_cont : ContinuousAt g s := (hg_cd.contDiffAt (hL_open.mem_nhds hs)).continuousAt
  have hg_one : ∀ {t : ℝ}, t ∈ L → eStar (f t) 3 = e t 1 → g t = 1 := fun {t} ht heq ↦ by
    dsimp only [g]
    rw [heq, minkowskiInner_def, (h.frenetCurve.isPseudoOrthonormalFrame ht).signedInner_self 1]
    exact (isCausalSignVec_frameSign sc).mul_self 1
  have hg_neg_one : ∀ {t : ℝ}, t ∈ L → eStar (f t) 3 = -e t 1 → g t = -1 := fun {t} ht heq ↦ by
    dsimp only [g]
    rw [heq, minkowskiInner_def, signedInner_neg_left,
      (h.frenetCurve.isPseudoOrthonormalFrame ht).signedInner_self 1]
    linear_combination -(isCausalSignVec_frameSign sc).mul_self 1
  rcases h.eStar_three_eq_or_neg hs with hpos | hneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    have hgs : 0 < g s := by rw [hg_one hs hpos]; norm_num
    filter_upwards [hL_open.mem_nhds hs, hg_cont.eventually (lt_mem_nhds hgs)] with t ht hgt
    rw [one_smul]
    rcases h.eStar_three_eq_or_neg ht with ht_pos | ht_neg
    · exact ht_pos
    · exfalso; rw [hg_neg_one ht ht_neg] at hgt; norm_num at hgt
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have hgs : g s < 0 := by rw [hg_neg_one hs hneg]; norm_num
    filter_upwards [hL_open.mem_nhds hs, hg_cont.eventually (gt_mem_nhds hgs)] with t ht hgt
    rw [neg_one_smul]
    rcases h.eStar_three_eq_or_neg ht with ht_pos | ht_neg
    · exfalso; rw [hg_one ht ht_pos] at hgt; norm_num at hgt
    · exact ht_neg

private lemma minkowskiInner_eStar_one_e_zero_and_two_eq_zero
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    minkowskiInner (eStar (f s) 1) (e s 0) = 0 ∧
      minkowskiInner (eStar (f s) 1) (e s 2) = 0 := by
  let α := thirdNormalOffsetFn sc c e cStar f s
  let x₀ := minkowskiInner (eStar (f s) 1) (e s 0)
  let x₂ := minkowskiInner (eStar (f s) 1) (e s 2)
  have hfrStar := h.frenetCurve_star.isPseudoOrthonormalFrame (h.mapsTo_f hs)
  have heq1 : (1 + muSign sc 0 * α * k₁ s) * x₀ + (α * k₂ s) * x₂ = 0 := by
    have h1 := congr_arg (fun v ↦ minkowskiInner (eStar (f s) 1) v)
      (h.deriv_f_smul_eStar_zero_eq hL_open hs)
    rw [minkowskiInner_def, minkowskiInner_def, signedInner_smul_right,
      hfrStar.signedInner_of_ne (by decide : (1 : Fin 4) ≠ 0), mul_zero,
      signedInner_add_right, signedInner_smul_right, signedInner_smul_right,
      ← minkowskiInner_def, ← minkowskiInner_def] at h1
    exact h1.symm
  obtain ⟨σ, hσ, hev⟩ := h.exists_sign_eventuallyEq_eStar_three hL_open hs
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hdf : HasDerivAt f (deriv f s) s :=
    ((h.contDiffOn_f.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hlhs : HasDerivAt (fun t ↦ eStar (f t) 3)
      (deriv f s • ((muSign scStar 2 * k₃Star (f s)) • eStar (f s) 2)) s :=
    (h.frenetCurve_star.hasDerivAt_e3 (h.mapsTo_f hs)).scomp s hdf
  have hrhs : HasDerivAt (fun t ↦ σ • e t 1)
      (σ • ((muSign sc 0 * k₁ s) • e s 0 + k₂ s • e s 2)) s :=
    (h.frenetCurve.hasDerivAt_e1 hs).const_smul σ
  have hde := hlhs.unique (hrhs.congr_of_eventuallyEq hev)
  have heq2 : (muSign sc 0 * k₁ s) * x₀ + k₂ s * x₂ = 0 := by
    have h2 := congr_arg (fun v ↦ minkowskiInner (eStar (f s) 1) v) hde
    rw [smul_smul, minkowskiInner_def, minkowskiInner_def, signedInner_smul_right,
      hfrStar.signedInner_of_ne (by decide : (1 : Fin 4) ≠ 2), mul_zero,
      signedInner_smul_right, signedInner_add_right, signedInner_smul_right,
      signedInner_smul_right, ← minkowskiInner_def, ← minkowskiInner_def] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left hσ_ne
  have hx0 : x₀ = 0 := by linear_combination heq1 - α * heq2
  have hx2 : x₂ = 0 := by
    have hk2x2 : k₂ s * x₂ = 0 := by rw [hx0, mul_zero, zero_add] at heq2; exact heq2
    exact (mul_eq_zero.mp hk2x2).resolve_left (h.frenetCurve.k₂_ne_zero hs)
  exact ⟨hx0, hx2⟩

private lemma deriv_u₁_and_u₃_eq_zero
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    deriv (fun t ↦ (1 + muSign sc 0 * thirdNormalOffsetFn sc c e cStar f s * k₁ t) /
        deriv f t) s = 0 ∧
      deriv (fun t ↦ (thirdNormalOffsetFn sc c e cStar f s * k₂ t) / deriv f t) s = 0 := by
  obtain ⟨hx0, hx2⟩ := h.minkowskiInner_eStar_one_e_zero_and_two_eq_zero hL_open hs
  have hfr := h.frenetCurve.isPseudoOrthonormalFrame hs
  have heq := h.deriv_f_mul_k₁Star_smul_eStar_one_eq hL_open hs
  have hd1 : deriv (fun t ↦ (1 + muSign sc 0 * thirdNormalOffsetFn sc c e cStar f s * k₁ t) /
      deriv f t) s = 0 := by
    have h0 := congr_arg (fun v ↦ minkowskiInner v (e s 0)) heq
    rw [minkowskiInner_def, signedInner_smul_left, ← minkowskiInner_def, hx0, mul_zero,
      minkowskiInner_def, signedInner_add_left, signedInner_add_left, signedInner_add_left,
      signedInner_smul_left, signedInner_smul_left, signedInner_smul_left, signedInner_smul_left,
      hfr.signedInner_self 0, frameSign_zero, mul_one,
      hfr.signedInner_of_ne (by decide : (1 : Fin 4) ≠ 0),
      hfr.signedInner_of_ne (by decide : (2 : Fin 4) ≠ 0),
      hfr.signedInner_of_ne (by decide : (3 : Fin 4) ≠ 0),
      mul_zero, add_zero, mul_zero, add_zero, mul_zero, add_zero] at h0
    exact h0.symm
  have hd3 : deriv (fun t ↦ (thirdNormalOffsetFn sc c e cStar f s * k₂ t) / deriv f t) s = 0 := by
    have h2 := congr_arg (fun v ↦ minkowskiInner v (e s 2)) heq
    rw [minkowskiInner_def, signedInner_smul_left, ← minkowskiInner_def, hx2, mul_zero,
      minkowskiInner_def, signedInner_add_left, signedInner_add_left, signedInner_add_left,
      signedInner_smul_left, signedInner_smul_left, signedInner_smul_left, signedInner_smul_left,
      hfr.signedInner_of_ne (by decide : (0 : Fin 4) ≠ 2),
      hfr.signedInner_of_ne (by decide : (1 : Fin 4) ≠ 2),
      hfr.signedInner_self 2,
      hfr.signedInner_of_ne (by decide : (3 : Fin 4) ≠ 2),
      mul_zero, zero_add, mul_zero, zero_add, mul_zero, add_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_right (frameSign_ne_zero sc 2)
  exact ⟨hd1, hd3⟩

/-- Vanishing `deriv k₁ s = 0` at every `s ∈ L` on an open set `L`. -/
theorem deriv_k₁_eq_zero
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    deriv k₁ s = 0 := by
  let a := thirdNormalOffsetFn sc c e cStar f s
  let u₁ : ℝ → ℝ := fun t ↦ (1 + muSign sc 0 * a * k₁ t) / deriv f t
  have hdf_cd : ContDiffOn ℝ ∞ (deriv f) L := h.contDiffOn_f.deriv_of_isOpen hL_open (by simp)
  have hu₁_cd : ContDiffOn ℝ ∞ u₁ L :=
    (contDiffOn_const.add (contDiffOn_const.mul h.frenetCurve.contDiffOn_k₁)).div hdf_cd
      fun _ ht ↦ h.deriv_f_ne_zero ht
  have hdu₁ : HasDerivAt u₁ 0 s := by
    have hd := ((hu₁_cd.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    rwa [(h.deriv_u₁_and_u₃_eq_zero hL_open hs).1] at hd
  have hdu₁_sq : HasDerivAt (fun t ↦ u₁ t * u₁ t) 0 s :=
    (hdu₁.fun_mul hdu₁).congr_deriv (by ring)
  have hdk₁ : HasDerivAt k₁ (deriv k₁ s) s :=
    ((h.frenetCurve.contDiffOn_k₁.contDiffAt (hL_open.mem_nhds hs)).differentiableAt
      (by simp)).hasDerivAt
  have hrhs : HasDerivAt (fun t ↦ 1 + muSign sc 0 * a * k₁ t)
      (muSign sc 0 * a * deriv k₁ s) s :=
    (hdk₁.const_mul (muSign sc 0 * a)).const_add 1
  have hev : (fun t ↦ u₁ t * u₁ t) =ᶠ[𝓝 s] fun t ↦ 1 + muSign sc 0 * a * k₁ t := by
    filter_upwards [hL_open.mem_nhds hs, h.eventuallyEq_const_thirdNormalOffsetFn hL_open hs]
      with t ht hαt
    have hsq := h.sq_deriv_f_eq hL_open ht
    have hα_eq : thirdNormalOffsetFn sc c e cStar f t = a := hαt
    rw [hα_eq] at hsq
    have hdf_ne := h.deriv_f_ne_zero ht
    dsimp only [u₁]
    calc ((1 + muSign sc 0 * a * k₁ t) / deriv f t) * ((1 + muSign sc 0 * a * k₁ t) / deriv f t)
        = (1 + muSign sc 0 * a * k₁ t) ^ 2 / (deriv f t) ^ 2 := by ring
      _ = ((deriv f t) ^ 2) ^ 2 / (deriv f t) ^ 2 := by rw [← hsq]
      _ = (deriv f t) ^ 2 := by field_simp [hdf_ne]
      _ = 1 + muSign sc 0 * a * k₁ t := hsq
  have heq := (hrhs.congr_of_eventuallyEq hev).unique hdu₁_sq
  have hmu_a_ne : muSign sc 0 * a ≠ 0 :=
    mul_ne_zero (muSign_ne_zero sc 0) (h.thirdNormalOffsetFn_ne_zero hL_open hs)
  exact (mul_eq_zero.mp heq).resolve_left hmu_a_ne

/-- Vanishing `deriv (deriv f) s = 0` at every `s ∈ L` on an open set `L`. -/
theorem deriv_deriv_f_eq_zero
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    deriv (deriv f) s = 0 := by
  let a := thirdNormalOffsetFn sc c e cStar f s
  have hdf_cd : ContDiffOn ℝ ∞ (deriv f) L := h.contDiffOn_f.deriv_of_isOpen hL_open (by simp)
  have hddf : HasDerivAt (deriv f) (deriv (deriv f) s) s :=
    ((hdf_cd.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hlhs : HasDerivAt (fun t ↦ deriv f t * deriv f t)
      (deriv (deriv f) s * deriv f s + deriv f s * deriv (deriv f) s) s := hddf.fun_mul hddf
  have hdk₁ : HasDerivAt k₁ 0 s := by
    have hd := ((h.frenetCurve.contDiffOn_k₁.contDiffAt (hL_open.mem_nhds hs)).differentiableAt
      (by simp)).hasDerivAt
    rwa [h.deriv_k₁_eq_zero hL_open hs] at hd
  have hrhs : HasDerivAt (fun t ↦ 1 + muSign sc 0 * a * k₁ t) 0 s :=
    ((hdk₁.const_mul (muSign sc 0 * a)).const_add 1).congr_deriv (by ring)
  have hev : (fun t ↦ deriv f t * deriv f t) =ᶠ[𝓝 s] fun t ↦ 1 + muSign sc 0 * a * k₁ t := by
    filter_upwards [hL_open.mem_nhds hs, h.eventuallyEq_const_thirdNormalOffsetFn hL_open hs]
      with t ht hαt
    have hsq := h.sq_deriv_f_eq hL_open ht
    have hα_eq : thirdNormalOffsetFn sc c e cStar f t = a := hαt
    rw [hα_eq] at hsq
    simpa [sq] using hsq
  have heq := hlhs.unique (hrhs.congr_of_eventuallyEq hev)
  have hprod : (2 * deriv f s) * deriv (deriv f) s = 0 := by linear_combination heq
  exact (mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero two_ne_zero (h.deriv_f_ne_zero hs))

/-- Vanishing `deriv k₂ s = 0` at every `s ∈ L` on an open set `L`. -/
theorem deriv_k₂_eq_zero
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    deriv k₂ s = 0 := by
  let a := thirdNormalOffsetFn sc c e cStar f s
  let u₃ : ℝ → ℝ := fun t ↦ (a * k₂ t) / deriv f t
  have hdf_cd : ContDiffOn ℝ ∞ (deriv f) L := h.contDiffOn_f.deriv_of_isOpen hL_open (by simp)
  have hu₃_cd : ContDiffOn ℝ ∞ u₃ L :=
    (contDiffOn_const.mul h.frenetCurve.contDiffOn_k₂).div hdf_cd fun _ ht ↦ h.deriv_f_ne_zero ht
  have hdu₃ : HasDerivAt u₃ 0 s := by
    have hd := ((hu₃_cd.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    rwa [(h.deriv_u₁_and_u₃_eq_zero hL_open hs).2] at hd
  have hddf : HasDerivAt (deriv f) 0 s := by
    have hd := ((hdf_cd.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    rwa [h.deriv_deriv_f_eq_zero hL_open hs] at hd
  have hrhs : HasDerivAt (fun t ↦ u₃ t * deriv f t) 0 s :=
    (hdu₃.fun_mul hddf).congr_deriv (by ring)
  have hdk₂ : HasDerivAt k₂ (deriv k₂ s) s :=
    ((h.frenetCurve.contDiffOn_k₂.contDiffAt (hL_open.mem_nhds hs)).differentiableAt
      (by simp)).hasDerivAt
  have hlhs : HasDerivAt (fun t ↦ a * k₂ t) (a * deriv k₂ s) s := hdk₂.const_mul a
  have hev : (fun t ↦ a * k₂ t) =ᶠ[𝓝 s] fun t ↦ u₃ t * deriv f t := by
    filter_upwards [hL_open.mem_nhds hs] with t ht
    exact (div_mul_cancel₀ (a * k₂ t) (h.deriv_f_ne_zero ht)).symm
  have heq := hlhs.unique (hrhs.congr_of_eventuallyEq hev)
  exact (mul_eq_zero.mp heq).resolve_left (h.thirdNormalOffsetFn_ne_zero hL_open hs)

/-- Second-order normal orthogonality identity coupling `deriv k₁`, `deriv k₂`, and
`deriv (deriv f)` on an open set `L`. -/
theorem weighted_deriv_curvatures_sub_second_deriv_f_eq_zero
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    thirdNormalOffsetFn sc c e cStar f s *
        (muSign sc 0 * k₁ s * deriv k₁ s + muSign sc 1 * k₂ s * deriv k₂ s) * deriv f s -
      (k₁ s + thirdNormalOffsetFn sc c e cStar f s *
        (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2)) * deriv (deriv f) s = 0 := by
  rw [h.deriv_k₁_eq_zero hL_open hs, h.deriv_k₂_eq_zero hL_open hs,
    h.deriv_deriv_f_eq_zero hL_open hs]
  ring

/-- Differentiated Mannheim curvature identity
`-deriv k₁ s / 2 = α (μ₁ k₁ s * deriv k₁ s + μ₂ k₂ s * deriv k₂ s)` on an open set `L`. -/
theorem neg_half_deriv_k₁_eq_weighted_deriv_curvatures
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    -deriv k₁ s / 2 =
      thirdNormalOffsetFn sc c e cStar f s *
        (muSign sc 0 * k₁ s * deriv k₁ s + muSign sc 1 * k₂ s * deriv k₂ s) := by
  rw [h.deriv_k₁_eq_zero hL_open hs, h.deriv_k₂_eq_zero hL_open hs]
  ring

/-- Constancy of `deriv f` on any preconnected open set `L`. -/
theorem deriv_f_eq_of_isPreconnected
    (h : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) (hL_conn : IsPreconnected L) :
    ∀ s₁ ∈ L, ∀ s₂ ∈ L, deriv f s₁ = deriv f s₂ :=
  eq_of_deriv_eq_zero_on hL_conn (h.contDiffOn_f.deriv_of_isOpen hL_open (by simp))
    fun _ hs ↦ h.deriv_deriv_f_eq_zero hL_open hs

end IsThirdNormalMateOn

end OffsetAndDifferentialEquations

/-! ### 3. Constancy of the First and Second Curvatures (Theorem 3.3) -/

section ConstancyOfCurvatures

/-- Pointwise vanishing `deriv k₁ s = 0 ∧ deriv k₂ s = 0` for any special spacelike Frenet curve
admitting a third-normal mate on an open set `L`. -/
theorem deriv_curvatures_eq_zero_of_isThirdNormalMateOn
    {sc scStar : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {cStar : ℝ → Fin 4 → ℝ} {eStar : ℝ → Fin 4 → Fin 4 → ℝ}
    {k₁Star k₂Star k₃Star : ℝ → ℝ} {LStar : Set ℝ} {f : ℝ → ℝ}
    (hL_open : IsOpen L)
    (hMate : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f)
    {s : ℝ} (hs : s ∈ L) :
    deriv k₁ s = 0 ∧ deriv k₂ s = 0 :=
  ⟨hMate.deriv_k₁_eq_zero hL_open hs, hMate.deriv_k₂_eq_zero hL_open hs⟩

/-- Constancy `k₁ s₁ = k₁ s₂ ∧ k₂ s₁ = k₂ s₂` on any preconnected open set `L` for a special
spacelike Frenet curve admitting a third-normal mate. -/
theorem curvatures_eq_of_isThirdNormalMateOn
    {sc scStar : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {cStar : ℝ → Fin 4 → ℝ} {eStar : ℝ → Fin 4 → Fin 4 → ℝ}
    {k₁Star k₂Star k₃Star : ℝ → ℝ} {LStar : Set ℝ} {f : ℝ → ℝ}
    (hL_open : IsOpen L) (hL_conn : IsPreconnected L)
    (hMate : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) :
    ∀ s₁ ∈ L, ∀ s₂ ∈ L, k₁ s₁ = k₁ s₂ ∧ k₂ s₁ = k₂ s₂ := by
  have hk₁ := eq_of_deriv_eq_zero_on hL_conn hMate.frenetCurve.contDiffOn_k₁
    fun _ hs ↦ hMate.deriv_k₁_eq_zero hL_open hs
  have hk₂ := eq_of_deriv_eq_zero_on hL_conn hMate.frenetCurve.contDiffOn_k₂
    fun _ hs ↦ hMate.deriv_k₂_eq_zero hL_open hs
  exact fun s₁ hs₁ s₂ hs₂ ↦ ⟨hk₁ s₁ hs₁ s₂ hs₂, hk₂ s₁ hs₁ s₂ hs₂⟩

/-- If a special spacelike Frenet curve on a nonempty preconnected open set `L` admits a given
third-normal mate `cStar`, then its first and second curvatures `k₁` and `k₂` are positive
constants on `L`. -/
theorem exists_pos_const_curvatures_of_isThirdNormalMateOn
    {sc scStar : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {cStar : ℝ → Fin 4 → ℝ} {eStar : ℝ → Fin 4 → Fin 4 → ℝ}
    {k₁Star k₂Star k₃Star : ℝ → ℝ} {LStar : Set ℝ} {f : ℝ → ℝ}
    (hL_open : IsOpen L) (hL_conn : IsPreconnected L) (hL_ne : L.Nonempty)
    (hMate : IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ s ∈ L, k₁ s = c₁ ∧ k₂ s = c₂ := by
  obtain ⟨s₀, hs₀⟩ := hL_ne
  refine ⟨k₁ s₀, hMate.frenetCurve.k₁_pos hs₀, k₂ s₀, hMate.frenetCurve.k₂_pos hs₀, ?_⟩
  intro s hs
  exact curvatures_eq_of_isThirdNormalMateOn hL_open hL_conn hMate s hs s₀ hs₀

/-- **Constancy of curvatures for curves admitting a third-normal mate**: if a special spacelike
Frenet curve `(c, e, k₁, k₂, k₃)` on a nonempty preconnected open set `L` in $E_1^4$ admits a
companion special spacelike Frenet curve whose third normal line coincides with the first normal
line of `c` at corresponding points under a smooth diffeomorphic bijection `f : L → LStar`, then
the curvatures `k₁` and `k₂` of `c` are positive constant functions on `L`. -/
theorem exists_pos_const_curvatures_of_exists_isThirdNormalMateOn
    {sc : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    (hL_open : IsOpen L) (hL_conn : IsPreconnected L) (hL_ne : L.Nonempty)
    (hEx : ∃ scStar LStar cStar eStar k₁Star k₂Star k₃Star f,
      IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ L
        cStar eStar k₁Star k₂Star k₃Star LStar f) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ s ∈ L, k₁ s = c₁ ∧ k₂ s = c₂ := by
  obtain ⟨scStar, LStar, cStar, eStar, k₁Star, k₂Star, k₃Star, f, hMate⟩ := hEx
  exact exists_pos_const_curvatures_of_isThirdNormalMateOn hL_open hL_conn hL_ne hMate

end ConstancyOfCurvatures

/-! ### 4. Global Non-Vacuity Witness in $E_1^4$ -/

section NonVacuity

private noncomputable def helixU1 (s : ℝ) : Fin 4 → ℝ :=
  ![Real.cosh (2 * s), Real.sinh (2 * s), 0, 0]

private noncomputable def helixU2 (s : ℝ) : Fin 4 → ℝ :=
  ![Real.sinh (2 * s), Real.cosh (2 * s), 0, 0]

private noncomputable def helixV1 (s : ℝ) : Fin 4 → ℝ :=
  ![0, 0, -Real.sin s, Real.cos s]

private noncomputable def helixV2 (s : ℝ) : Fin 4 → ℝ :=
  ![0, 0, Real.cos s, Real.sin s]

private lemma contDiff_helixBasis :
    ContDiff ℝ ∞ helixU1 ∧ ContDiff ℝ ∞ helixU2 ∧
      ContDiff ℝ ∞ helixV1 ∧ ContDiff ℝ ∞ helixV2 := by
  have h2s : ContDiff ℝ ∞ (fun s : ℝ ↦ 2 * s) := contDiff_const.mul contDiff_id
  refine ⟨contDiff_pi.mpr fun i ↦ ?_, contDiff_pi.mpr fun i ↦ ?_,
    contDiff_pi.mpr fun i ↦ ?_, contDiff_pi.mpr fun i ↦ ?_⟩
  · fin_cases i
    exacts [Real.contDiff_cosh.comp h2s, Real.contDiff_sinh.comp h2s,
      contDiff_const, contDiff_const]
  · fin_cases i
    exacts [Real.contDiff_sinh.comp h2s, Real.contDiff_cosh.comp h2s,
      contDiff_const, contDiff_const]
  · fin_cases i
    exacts [contDiff_const, contDiff_const, Real.contDiff_sin.neg, Real.contDiff_cos]
  · fin_cases i
    exacts [contDiff_const, contDiff_const, Real.contDiff_cos, Real.contDiff_sin]

private lemma hasDerivAt_helixU1 (s : ℝ) : HasDerivAt helixU1 ((2 : ℝ) • helixU2 s) s := by
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact ((Real.hasDerivAt_cosh (2 * s)).comp s hd2).congr_deriv (by simp [helixU2]; ring)
  · exact ((Real.hasDerivAt_sinh (2 * s)).comp s hd2).congr_deriv (by simp [helixU2]; ring)
  · exact (hasDerivAt_const s (0 : ℝ)).congr_deriv (by simp [helixU2])
  · exact (hasDerivAt_const s (0 : ℝ)).congr_deriv (by simp [helixU2])

private lemma hasDerivAt_helixU2 (s : ℝ) : HasDerivAt helixU2 ((2 : ℝ) • helixU1 s) s := by
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
    simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact ((Real.hasDerivAt_sinh (2 * s)).comp s hd2).congr_deriv (by simp [helixU1]; ring)
  · exact ((Real.hasDerivAt_cosh (2 * s)).comp s hd2).congr_deriv (by simp [helixU1]; ring)
  · exact (hasDerivAt_const s (0 : ℝ)).congr_deriv (by simp [helixU1])
  · exact (hasDerivAt_const s (0 : ℝ)).congr_deriv (by simp [helixU1])

private lemma hasDerivAt_helixV1 (s : ℝ) : HasDerivAt helixV1 ((-1 : ℝ) • helixV2 s) s := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact (hasDerivAt_const s (0 : ℝ)).congr_deriv (by simp [helixV2])
  · exact (hasDerivAt_const s (0 : ℝ)).congr_deriv (by simp [helixV2])
  · exact (Real.hasDerivAt_sin s).neg.congr_deriv (by simp [helixV2])
  · exact (Real.hasDerivAt_cos s).congr_deriv (by simp [helixV2])

private lemma hasDerivAt_helixV2 (s : ℝ) : HasDerivAt helixV2 (helixV1 s) s := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact (hasDerivAt_const s (0 : ℝ)).congr_deriv (by simp [helixV1])
  · exact (hasDerivAt_const s (0 : ℝ)).congr_deriv (by simp [helixV1])
  · exact (Real.hasDerivAt_cos s).congr_deriv (by simp [helixV1])
  · exact (Real.hasDerivAt_sin s).congr_deriv (by simp [helixV1])

private lemma inner_helix_odd (a b c d s : ℝ) :
    signedInner minkowski13Sign (a • helixU1 s + b • helixV1 s)
      (c • helixU1 s + d • helixV1 s) = -a * c + b * d := by
  rw [← minkowskiInner_def, minkowskiInner_apply]
  simp only [helixU1, helixV1, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change -(a * Real.cosh (2 * s) + b * 0) * (c * Real.cosh (2 * s) + d * 0) +
      (a * Real.sinh (2 * s) + b * 0) * (c * Real.sinh (2 * s) + d * 0) +
      (a * 0 + b * -Real.sin s) * (c * 0 + d * -Real.sin s) +
      (a * 0 + b * Real.cos s) * (c * 0 + d * Real.cos s) = -a * c + b * d
  linear_combination (-a * c) * Real.cosh_sq_sub_sinh_sq (2 * s) +
    (b * d) * Real.sin_sq_add_cos_sq s

private lemma inner_helix_even (a b c d s : ℝ) :
    signedInner minkowski13Sign (a • helixU2 s + b • helixV2 s)
      (c • helixU2 s + d • helixV2 s) = a * c + b * d := by
  rw [← minkowskiInner_def, minkowskiInner_apply]
  simp only [helixU2, helixV2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change -(a * Real.sinh (2 * s) + b * 0) * (c * Real.sinh (2 * s) + d * 0) +
      (a * Real.cosh (2 * s) + b * 0) * (c * Real.cosh (2 * s) + d * 0) +
      (a * 0 + b * Real.cos s) * (c * 0 + d * Real.cos s) +
      (a * 0 + b * Real.sin s) * (c * 0 + d * Real.sin s) = a * c + b * d
  linear_combination (a * c) * Real.cosh_sq_sub_sinh_sq (2 * s) +
    (b * d) * Real.cos_sq_add_sin_sq s

private lemma inner_helix_odd_even (a b c d s : ℝ) :
    signedInner minkowski13Sign (a • helixU1 s + b • helixV1 s)
      (c • helixU2 s + d • helixV2 s) = 0 := by
  rw [← minkowskiInner_def, minkowskiInner_apply]
  simp only [helixU1, helixU2, helixV1, helixV2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  change -(a * Real.cosh (2 * s) + b * 0) * (c * Real.sinh (2 * s) + d * 0) +
      (a * Real.sinh (2 * s) + b * 0) * (c * Real.cosh (2 * s) + d * 0) +
      (a * 0 + b * -Real.sin s) * (c * 0 + d * Real.cos s) +
      (a * 0 + b * Real.cos s) * (c * 0 + d * Real.sin s) = 0
  ring

private lemma det_helix_frame (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ s : ℝ) :
    (Matrix.of ![a₁ • helixU1 s + b₁ • helixV1 s, a₂ • helixU2 s + b₂ • helixV2 s,
      a₃ • helixU1 s + b₃ • helixV1 s, a₄ • helixU2 s + b₄ • helixV2 s]).det =
      -(a₁ * b₃ - b₁ * a₃) * (a₂ * b₄ - b₂ * a₄) := by
  let v₀ := a₁ • helixU1 s + b₁ • helixV1 s
  let v₁ := a₂ • helixU2 s + b₂ • helixV2 s
  let v₂ := a₃ • helixU1 s + b₃ • helixV1 s
  let v₃ := a₄ • helixU2 s + b₄ • helixV2 s
  change Matrix.det ![v₀, v₁, v₂, v₃] = _
  have hpoly : Matrix.det ![v₀, v₁, v₂, v₃] =
      -(a₁ * b₃ - b₁ * a₃) * (a₂ * b₄ - b₂ * a₄) *
        (Real.cosh (2 * s) ^ 2 - Real.sinh (2 * s) ^ 2) *
        (Real.cos s ^ 2 + Real.sin s ^ 2) := by
    rw [← signedInner_signedCross4 isCausalSignVec_minkowski13Sign, ← minkowskiInner_def,
      minkowskiInner_apply, signedCross4_apply_zero, signedCross4_apply_one,
      signedCross4_apply_two, signedCross4_apply_three,
      minkowski13Sign_zero, minkowski13Sign_one, minkowski13Sign_two, minkowski13Sign_three]
    dsimp [v₀, v₁, v₂, v₃, helixU1, helixU2, helixV1, helixV2]
    ring
  rw [hpoly, Real.cosh_sq_sub_sinh_sq, Real.cos_sq_add_sin_sq, mul_one, mul_one]

private noncomputable def helixSpeedRatio : ℝ := 10 * Real.sqrt 5 / Real.sqrt 59

private noncomputable def helixPrimaryCurve (s : ℝ) : Fin 4 → ℝ :=
  (1 : ℝ) • helixU2 s + Real.sqrt 5 • helixV2 s

private noncomputable def helixPrimaryFrame (s : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![(2 : ℝ) • helixU1 s + Real.sqrt 5 • helixV1 s,
    (4 / Real.sqrt 21) • helixU2 s + (-(Real.sqrt 5 / Real.sqrt 21)) • helixV2 s,
    Real.sqrt 5 • helixU1 s + (2 : ℝ) • helixV1 s,
    (Real.sqrt 5 / Real.sqrt 21) • helixU2 s + (4 / Real.sqrt 21) • helixV2 s]

private lemma helixPrimaryFrame_zero (s : ℝ) :
    helixPrimaryFrame s 0 = (2 : ℝ) • helixU1 s + Real.sqrt 5 • helixV1 s := rfl
private lemma helixPrimaryFrame_one (s : ℝ) :
    helixPrimaryFrame s 1 =
      (4 / Real.sqrt 21) • helixU2 s + (-(Real.sqrt 5 / Real.sqrt 21)) • helixV2 s := rfl
private lemma helixPrimaryFrame_two (s : ℝ) :
    helixPrimaryFrame s 2 = Real.sqrt 5 • helixU1 s + (2 : ℝ) • helixV1 s := rfl
private lemma helixPrimaryFrame_three (s : ℝ) :
    helixPrimaryFrame s 3 =
      (Real.sqrt 5 / Real.sqrt 21) • helixU2 s + (4 / Real.sqrt 21) • helixV2 s := rfl

private noncomputable def helixMateCurve (r : ℝ) : Fin 4 → ℝ :=
  let s := r / helixSpeedRatio
  (-(25 / 59 : ℝ)) • helixU2 s + (80 * Real.sqrt 5 / 59) • helixV2 s

private noncomputable def helixMateFrame (r : ℝ) : Fin 4 → Fin 4 → ℝ :=
  let s := r / helixSpeedRatio
  ![(-(Real.sqrt 5 / Real.sqrt 59)) • helixU1 s + (8 / Real.sqrt 59) • helixV1 s,
    (-(Real.sqrt 5 / Real.sqrt 21)) • helixU2 s + (-(4 / Real.sqrt 21)) • helixV2 s,
    (-(8 / Real.sqrt 59)) • helixU1 s + (Real.sqrt 5 / Real.sqrt 59) • helixV1 s,
    (-(4 / Real.sqrt 21)) • helixU2 s + (Real.sqrt 5 / Real.sqrt 21) • helixV2 s]

private lemma helixMateFrame_zero (r : ℝ) :
    helixMateFrame r 0 =
      (-(Real.sqrt 5 / Real.sqrt 59)) • helixU1 (r / helixSpeedRatio) +
        (8 / Real.sqrt 59) • helixV1 (r / helixSpeedRatio) := rfl
private lemma helixMateFrame_one (r : ℝ) :
    helixMateFrame r 1 =
      (-(Real.sqrt 5 / Real.sqrt 21)) • helixU2 (r / helixSpeedRatio) +
        (-(4 / Real.sqrt 21)) • helixV2 (r / helixSpeedRatio) := rfl
private lemma helixMateFrame_two (r : ℝ) :
    helixMateFrame r 2 =
      (-(8 / Real.sqrt 59)) • helixU1 (r / helixSpeedRatio) +
        (Real.sqrt 5 / Real.sqrt 59) • helixV1 (r / helixSpeedRatio) := rfl
private lemma helixMateFrame_three (r : ℝ) :
    helixMateFrame r 3 =
      (-(4 / Real.sqrt 21)) • helixU2 (r / helixSpeedRatio) +
        (Real.sqrt 5 / Real.sqrt 21) • helixV2 (r / helixSpeedRatio) := rfl

private lemma helix_sqrt_facts :
    Real.sqrt 5 ^ 2 = 5 ∧ Real.sqrt 21 ^ 2 = 21 ∧ Real.sqrt 59 ^ 2 = 59 ∧
      0 < Real.sqrt 5 ∧ 0 < Real.sqrt 21 ∧ 0 < Real.sqrt 59 :=
  ⟨Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
    Real.sqrt_pos.mpr (by norm_num), Real.sqrt_pos.mpr (by norm_num),
    Real.sqrt_pos.mpr (by norm_num)⟩

private lemma isPseudoOrthonormal_of_helix_coeffs {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ s : ℝ}
    (h00 : -a₁ * a₁ + b₁ * b₁ = 1) (h02 : -a₁ * a₃ + b₁ * b₃ = 0)
    (h22 : -a₃ * a₃ + b₃ * b₃ = -1) (h11 : a₂ * a₂ + b₂ * b₂ = 1)
    (h13 : a₂ * a₄ + b₂ * b₄ = 0) (h33 : a₄ * a₄ + b₄ * b₄ = 1) :
    IsPseudoOrthonormalFrame minkowski13Sign (frameSign .timelikeThird)
      ![a₁ • helixU1 s + b₁ • helixV1 s, a₂ • helixU2 s + b₂ • helixV2 s,
        a₃ • helixU1 s + b₃ • helixV1 s, a₄ • helixU2 s + b₄ • helixV2 s] := by
  refine ⟨isCausalSignVec_frameSign _, fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact (inner_helix_odd a₁ b₁ a₁ b₁ s).trans h00
  · exact inner_helix_odd_even a₁ b₁ a₂ b₂ s
  · exact (inner_helix_odd a₁ b₁ a₃ b₃ s).trans h02
  · exact inner_helix_odd_even a₁ b₁ a₄ b₄ s
  · exact (signedInner_comm _ _ _).trans (inner_helix_odd_even a₁ b₁ a₂ b₂ s)
  · exact (inner_helix_even a₂ b₂ a₂ b₂ s).trans h11
  · exact (signedInner_comm _ _ _).trans (inner_helix_odd_even a₃ b₃ a₂ b₂ s)
  · exact (inner_helix_even a₂ b₂ a₄ b₄ s).trans h13
  · exact (signedInner_comm _ _ _).trans ((inner_helix_odd a₁ b₁ a₃ b₃ s).trans h02)
  · exact inner_helix_odd_even a₃ b₃ a₂ b₂ s
  · exact (inner_helix_odd a₃ b₃ a₃ b₃ s).trans h22
  · exact inner_helix_odd_even a₃ b₃ a₄ b₄ s
  · exact (signedInner_comm _ _ _).trans (inner_helix_odd_even a₁ b₁ a₄ b₄ s)
  · exact (signedInner_comm _ _ _).trans ((inner_helix_even a₂ b₂ a₄ b₄ s).trans h13)
  · exact (signedInner_comm _ _ _).trans (inner_helix_odd_even a₃ b₃ a₄ b₄ s)
  · exact (inner_helix_even a₄ b₄ a₄ b₄ s).trans h33

private lemma hasDerivAt_odd_combo (a b : ℝ) {g : ℝ → ℝ} {g' r : ℝ}
    (hg : HasDerivAt g g' r) :
    HasDerivAt (fun t ↦ a • helixU1 (g t) + b • helixV1 (g t))
      ((2 * a * g') • helixU2 (g r) + (-b * g') • helixV2 (g r)) r := by
  have hu := ((hasDerivAt_helixU1 (g r)).scomp r hg).const_smul a
  have hv := ((hasDerivAt_helixV1 (g r)).scomp r hg).const_smul b
  refine (hu.fun_add hv).congr_deriv ?_
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma hasDerivAt_even_combo (a b : ℝ) {g : ℝ → ℝ} {g' r : ℝ}
    (hg : HasDerivAt g g' r) :
    HasDerivAt (fun t ↦ a • helixU2 (g t) + b • helixV2 (g t))
      ((2 * a * g') • helixU1 (g r) + (b * g') • helixV1 (g r)) r := by
  have hu := ((hasDerivAt_helixU2 (g r)).scomp r hg).const_smul a
  have hv := ((hasDerivAt_helixV2 (g r)).scomp r hg).const_smul b
  refine (hu.fun_add hv).congr_deriv ?_
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma contDiffOn_combo {u v : ℝ → Fin 4 → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a b : ℝ) :
    ContDiffOn ℝ ∞ (fun t ↦ a • u (g t) + b • v (g t)) Set.univ :=
  (((hu.comp hg).const_smul a).add ((hv.comp hg).const_smul b)).contDiffOn

private lemma eq_combo2 {a₁ b₁ a₂ b₂ : ℝ} {u v : Fin 4 → ℝ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    a₁ • u + b₁ • v = a₂ • u + b₂ • v := by rw [ha, hb]

private lemma eq_combo2_linear {a₁ b₁ c₁ d₁ c₂ d₂ k₁ k₂ : ℝ} {u v : Fin 4 → ℝ}
    (ha : a₁ = k₁ * c₁ + k₂ * c₂) (hb : b₁ = k₁ * d₁ + k₂ * d₂) :
    a₁ • u + b₁ • v = k₁ • (c₁ • u + d₁ • v) + k₂ • (c₂ • u + d₂ • v) := by
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [ha, hb]; ring

private lemma isSpecialSpacelikeFrenetCurveOn_helixPrimary :
    IsSpecialSpacelikeFrenetCurveOn .timelikeThird helixPrimaryCurve helixPrimaryFrame
      (fun _ ↦ Real.sqrt 21) (fun _ ↦ 10 * Real.sqrt 5 / Real.sqrt 21)
      (fun _ ↦ 2 / Real.sqrt 21) Set.univ := by
  obtain ⟨hs5, hs21, _, hp5, hp21, _⟩ := helix_sqrt_facts
  obtain ⟨hU1, hU2, hV1, hV2⟩ := contDiff_helixBasis
  have hs5_4 : Real.sqrt 5 ^ 4 = 25 := by linear_combination (Real.sqrt 5 ^ 2 + 5) * hs5
  have h21_ne : Real.sqrt 21 ≠ 0 := hp21.ne'
  refine ⟨contDiffOn_combo hU2 hV2 contDiff_id 1 (Real.sqrt 5), ?_,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact contDiffOn_combo hU1 hV1 contDiff_id 2 (Real.sqrt 5)
    · exact contDiffOn_combo hU2 hV2 contDiff_id (4 / Real.sqrt 21) (-(Real.sqrt 5 / Real.sqrt 21))
    · exact contDiffOn_combo hU1 hV1 contDiff_id (Real.sqrt 5) 2
    · exact contDiffOn_combo hU2 hV2 contDiff_id (Real.sqrt 5 / Real.sqrt 21) (4 / Real.sqrt 21)
  · intro s _
    exact isPseudoOrthonormal_of_helix_coeffs
      (by linear_combination hs5) (by ring) (by linear_combination -hs5)
      (by field_simp [h21_ne]; linear_combination hs5 - hs21)
      (by field_simp [h21_ne]; ring)
      (by field_simp [h21_ne]; linear_combination hs5 - hs21)
  · intro s _
    rw [helixPrimaryFrame, det_helix_frame]
    field_simp [h21_ne]
    linear_combination hs5_4 + 12 * hs5 - hs21
  · exact fun _ _ ↦ ⟨hp21, div_pos (mul_pos (by norm_num) hp5) hp21, div_ne_zero two_ne_zero h21_ne⟩
  · intro s _
    refine (hasDerivAt_even_combo 1 (Real.sqrt 5) (hasDerivAt_id s)).congr_deriv ?_
    rw [helixPrimaryFrame_zero]; exact eq_combo2 (by ring) (by ring)
  · intro s _
    refine (hasDerivAt_odd_combo 2 (Real.sqrt 5) (hasDerivAt_id s)).congr_deriv ?_
    rw [helixPrimaryFrame_one]
    ext i; simp only [id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [h21_ne]; ring
  · intro s _
    refine (hasDerivAt_even_combo (4 / Real.sqrt 21) (-(Real.sqrt 5 / Real.sqrt 21))
      (hasDerivAt_id s)).congr_deriv ?_
    rw [helixPrimaryFrame_zero, helixPrimaryFrame_two, muSign_timelikeThird_zero]
    exact eq_combo2_linear
      (by field_simp [h21_ne]; linear_combination 2 * hs21 - 10 * hs5)
      (by field_simp [h21_ne]; linear_combination hs21)
  · intro s _
    refine (hasDerivAt_odd_combo (Real.sqrt 5) 2 (hasDerivAt_id s)).congr_deriv ?_
    rw [helixPrimaryFrame_one, helixPrimaryFrame_three, muSign_timelikeThird_one]
    exact eq_combo2_linear
      (by field_simp [h21_ne]; linear_combination 2 * hs21)
      (by field_simp [h21_ne]; linear_combination 10 * hs5 - 2 * hs21)
  · intro s _
    refine (hasDerivAt_even_combo (Real.sqrt 5 / Real.sqrt 21) (4 / Real.sqrt 21)
      (hasDerivAt_id s)).congr_deriv ?_
    rw [helixPrimaryFrame_two, muSign_timelikeThird_two]
    ext i; simp only [id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma isSpecialSpacelikeFrenetCurveOn_helixMate :
    IsSpecialSpacelikeFrenetCurveOn .timelikeThird helixMateCurve helixMateFrame
      (fun _ ↦ Real.sqrt 21 / (5 * Real.sqrt 5)) (fun _ ↦ 2 / Real.sqrt 21)
      (fun _ ↦ 59 / (10 * Real.sqrt 5 * Real.sqrt 21)) Set.univ := by
  obtain ⟨hs5, hs21, hs59, hp5, hp21, hp59⟩ := helix_sqrt_facts
  obtain ⟨hU1, hU2, hV1, hV2⟩ := contDiff_helixBasis
  have hs5_4 : Real.sqrt 5 ^ 4 = 25 := by linear_combination (Real.sqrt 5 ^ 2 + 5) * hs5
  have hs21_59 : Real.sqrt 21 ^ 2 * Real.sqrt 59 ^ 2 = 1239 := by rw [hs21, hs59]; norm_num
  have h5_ne : Real.sqrt 5 ≠ 0 := hp5.ne'
  have h21_ne : Real.sqrt 21 ≠ 0 := hp21.ne'
  have h59_ne : Real.sqrt 59 ≠ 0 := hp59.ne'
  have hg_cd : ContDiff ℝ ∞ (fun r : ℝ ↦ r / helixSpeedRatio) :=
    contDiff_id.div_const helixSpeedRatio
  have hdg (r : ℝ) : HasDerivAt (fun t : ℝ ↦ t / helixSpeedRatio)
      (Real.sqrt 59 / (10 * Real.sqrt 5)) r := by
    refine ((hasDerivAt_id r).mul_const helixSpeedRatio⁻¹).congr_deriv ?_
    simp only [helixSpeedRatio]; field_simp [h5_ne, h59_ne]
  refine ⟨contDiffOn_combo hU2 hV2 hg_cd (-(25 / 59)) (80 * Real.sqrt 5 / 59), ?_,
    contDiffOn_const, contDiffOn_const, contDiffOn_const, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact contDiffOn_combo hU1 hV1 hg_cd (-(Real.sqrt 5 / Real.sqrt 59)) (8 / Real.sqrt 59)
    · exact contDiffOn_combo hU2 hV2 hg_cd (-(Real.sqrt 5 / Real.sqrt 21)) (-(4 / Real.sqrt 21))
    · exact contDiffOn_combo hU1 hV1 hg_cd (-(8 / Real.sqrt 59)) (Real.sqrt 5 / Real.sqrt 59)
    · exact contDiffOn_combo hU2 hV2 hg_cd (-(4 / Real.sqrt 21)) (Real.sqrt 5 / Real.sqrt 21)
  · intro r _
    exact isPseudoOrthonormal_of_helix_coeffs
      (by field_simp [h59_ne]; linear_combination -hs5 - hs59)
      (by field_simp [h59_ne]; ring)
      (by field_simp [h59_ne]; linear_combination hs5 + hs59)
      (by field_simp [h21_ne]; linear_combination hs5 - hs21)
      (by field_simp [h21_ne]; ring)
      (by field_simp [h21_ne]; linear_combination hs5 - hs21)
  · intro r _
    rw [helixMateFrame, det_helix_frame]
    field_simp [h21_ne, h59_ne]
    linear_combination -hs5_4 + 48 * hs5 - hs21_59
  · intro _ _
    refine ⟨div_pos hp21 (mul_pos (by norm_num) hp5), div_pos two_pos hp21, ?_⟩
    exact div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (by norm_num) h5_ne) h21_ne)
  · intro r _
    refine (hasDerivAt_even_combo (-(25 / 59)) (80 * Real.sqrt 5 / 59) (hdg r)).congr_deriv ?_
    rw [helixMateFrame_zero]
    exact eq_combo2
      (by field_simp [h5_ne, h59_ne]; linear_combination -50 * hs59 + 590 * hs5)
      (by field_simp [h5_ne, h59_ne]; linear_combination 80 * hs59)
  · intro r _
    refine (hasDerivAt_odd_combo (-(Real.sqrt 5 / Real.sqrt 59)) (8 / Real.sqrt 59)
      (hdg r)).congr_deriv ?_
    rw [helixMateFrame_one]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [h5_ne, h21_ne, h59_ne]; ring
  · intro r _
    refine (hasDerivAt_even_combo (-(Real.sqrt 5 / Real.sqrt 21)) (-(4 / Real.sqrt 21))
      (hdg r)).congr_deriv ?_
    rw [helixMateFrame_zero, helixMateFrame_two, muSign_timelikeThird_zero]
    exact eq_combo2_linear
      (by
        have h1 : 2 * -(Real.sqrt 5 / Real.sqrt 21) * (Real.sqrt 59 / (10 * Real.sqrt 5)) =
            -(Real.sqrt 59 / (5 * Real.sqrt 21)) := by field_simp [h5_ne, h21_ne]; ring
        have h2 : -1 * (Real.sqrt 21 / (5 * Real.sqrt 5)) * -(Real.sqrt 5 / Real.sqrt 59) =
            Real.sqrt 21 / (5 * Real.sqrt 59) := by field_simp [h5_ne, h59_ne]
        rw [h1, h2]; field_simp [h21_ne, h59_ne]; linear_combination -hs59 - hs21)
      (by field_simp [h5_ne, h21_ne, h59_ne]; linear_combination -20 * hs59 + 80 * hs21 - 100 * hs5)
  · intro r _
    refine (hasDerivAt_odd_combo (-(8 / Real.sqrt 59)) (Real.sqrt 5 / Real.sqrt 59)
      (hdg r)).congr_deriv ?_
    rw [helixMateFrame_one, helixMateFrame_three, muSign_timelikeThird_one]
    exact eq_combo2_linear
      (by field_simp [h5_ne, h21_ne, h59_ne]; linear_combination 20 * hs5 - 16 * hs21)
      (by
        have h1 : -(Real.sqrt 5 / Real.sqrt 59) * (Real.sqrt 59 / (10 * Real.sqrt 5)) =
            -(1 / 10 : ℝ) := by field_simp [h5_ne, h59_ne]
        have h2 : 59 / (10 * Real.sqrt 5 * Real.sqrt 21) * (Real.sqrt 5 / Real.sqrt 21) =
            59 / (10 * Real.sqrt 21 ^ 2) := by field_simp [h5_ne, h21_ne]
        rw [h1, h2, hs21]; field_simp [h21_ne]; linear_combination -80 * hs21)
  · intro r _
    refine (hasDerivAt_even_combo (-(4 / Real.sqrt 21)) (Real.sqrt 5 / Real.sqrt 21)
      (hdg r)).congr_deriv ?_
    rw [helixMateFrame_two, muSign_timelikeThird_two]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [h5_ne, h21_ne, h59_ne]
    linear_combination -8 * hs59 * helixU1 (r / helixSpeedRatio) i +
      Real.sqrt 5 * hs59 * helixV1 (r / helixSpeedRatio) i

/-- **Global non-vacuity of `IsThirdNormalMateOn`**: there exist two explicit special spacelike
Frenet helices on `Set.univ` in $E_1^4$ forming a third-normal mate pair under a smooth global
diffeomorphism `f : ℝ → ℝ`. -/
theorem exists_isThirdNormalMateOn_univ :
    ∃ sc scStar c e k₁ k₂ k₃ cStar eStar k₁Star k₂Star k₃Star f,
      IsThirdNormalMateOn sc scStar c e k₁ k₂ k₃ Set.univ
        cStar eStar k₁Star k₂Star k₃Star Set.univ f := by
  obtain ⟨_, _, _, hp5, hp21, hp59⟩ := helix_sqrt_facts
  have h21_ne : Real.sqrt 21 ≠ 0 := hp21.ne'
  have hlam_pos : 0 < helixSpeedRatio := div_pos (mul_pos (by norm_num) hp5) hp59
  have hlam_ne : helixSpeedRatio ≠ 0 := hlam_pos.ne'
  let f : ℝ → ℝ := fun s ↦ helixSpeedRatio * s
  refine ⟨.timelikeThird, .timelikeThird, helixPrimaryCurve, helixPrimaryFrame,
    fun _ ↦ Real.sqrt 21, fun _ ↦ 10 * Real.sqrt 5 / Real.sqrt 21, fun _ ↦ 2 / Real.sqrt 21,
    helixMateCurve, helixMateFrame,
    fun _ ↦ Real.sqrt 21 / (5 * Real.sqrt 5), fun _ ↦ 2 / Real.sqrt 21,
    fun _ ↦ 59 / (10 * Real.sqrt 5 * Real.sqrt 21), f,
    isSpecialSpacelikeFrenetCurveOn_helixPrimary, isSpecialSpacelikeFrenetCurveOn_helixMate,
    (contDiff_const.mul contDiff_id).contDiffOn, ?_, ?_, ?_⟩
  · refine ⟨Set.mapsTo_univ f _, fun s₁ _ s₂ _ heq ↦ mul_left_cancel₀ hlam_ne heq, ?_⟩
    intro r _
    exact ⟨r / helixSpeedRatio, trivial, mul_div_cancel₀ r hlam_ne⟩
  · intro s _
    have hd : HasDerivAt f helixSpeedRatio s := by
      simpa [f] using (hasDerivAt_id s).const_mul helixSpeedRatio
    rw [hd.deriv]
    exact hlam_ne
  · intro s _
    have hu1 : |minkowskiInner (helixPrimaryFrame s 1) (helixPrimaryFrame s 1)| = 1 := by
      rw [minkowskiInner_def,
        (isSpecialSpacelikeFrenetCurveOn_helixPrimary.isPseudoOrthonormalFrame
          (Set.mem_univ s)).signedInner_self 1,
        abs_frameSign_eq]
    have hu3 : |minkowskiInner (helixMateFrame (f s) 3) (helixMateFrame (f s) 3)| = 1 := by
      rw [minkowskiInner_def,
        (isSpecialSpacelikeFrenetCurveOn_helixMate.isPseudoOrthonormalFrame
          (Set.mem_univ (f s))).signedInner_self 3,
        abs_frameSign_eq]
    rw [firstNormalLine_eq_thirdNormalLine_iff hu1 hu3]
    have hdiv : f s / helixSpeedRatio = s := mul_div_cancel_left₀ s hlam_ne
    refine ⟨mem_firstNormalLine_iff.mpr ⟨-(21 / 59) * Real.sqrt 21, ?_⟩, Or.inr ?_⟩
    · ext i
      simp only [helixMateCurve, helixPrimaryCurve, helixPrimaryFrame_one, hdiv,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h21_ne]; ring
    · ext i
      simp only [helixMateFrame_three, helixPrimaryFrame_one, hdiv,
        Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring

end NonVacuity

end Papers.arxiv_1006_4470
