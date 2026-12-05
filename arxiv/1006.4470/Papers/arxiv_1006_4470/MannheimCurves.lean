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
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Generalized Spacelike Mannheim Curves in $E_1^4$

Complete formalization of generalized spacelike Mannheim curves and their mate curves in
four-dimensional Minkowski space-time $E_1^4 = (\mathbb{R}^4, \langle \cdot, \cdot \rangle)$ of
signature $(-, +, +, +)$ from Section 3 of Ersoy, Tosun, and Matsuda (`arXiv:1006.4470v1`), proved
under standard Lean axioms:

1. **Generalized spacelike Mannheim mate pairs and curves** (Definition 3.1):
   `IsGeneralizedMannheimMateOn` and `IsGeneralizedMannheimCurveOn`, formalizing the smooth
   arc-length parameter diffeomorphism $f : L \to L^*$ and the normal-subspace incidence conditions
   $\mathbf{c}^*(f(s)) \in \ell_1(s)$ and $\ell_1(s) \subseteq \mathrm{aff}(\ell_2^*(f(s)) \cup
   \ell_3^*(f(s)))$.
2. **Normal offset function, Frenet derivative equations, and constancy** (Eqs. (3.1), (3.3)–(3.6)):
   `mannheimOffsetFn`, establishing $C^\infty$ smoothness, uniqueness of $\alpha(s)$ in
   $\mathbf{c}^*(f(s)) = \mathbf{c}(s) + \alpha(s)\mathbf{e}_2(s)$, first-derivative expansion and
   speed formulas across all three causal cases, orthogonality of $\mathbf{e}_2(s)$ to
   $\mathbf{e}_1^*(f(s))$ and $\mathbf{e}_2^*(f(s))$, vanishing of $\alpha'(s)$, constancy of
   $\alpha$ on preconnected open domains, second-derivative expansion, and $\alpha \neq 0$.
3. **Curvature characterization** (Theorem 3.1 and Cases 1–3):
   `curvature_relation_of_isGeneralizedMannheimCurveOn`, proving
   $k_1(s) = -\alpha(\mu_1 k_1(s)^2 + \mu_2 k_2(s)^2)$ with constant $\alpha \neq 0$, together with
   explicit specializations for `.timelikeFourth`, `.timelikeThird`, and `.timelikeSecond`.
4. **Converse mate construction** (Theorem 3.2 and Eqs. (3.7)–(3.8)):
   `mannheimOffsetCurve`, proving the simplified speed identity
   $\|\frac{d\mathbf{c}^*}{ds}\| = \sqrt{|1 + \mu_1 \alpha k_1(s)|}$ across all three causal cases,
   automatic nonvanishing $\alpha \neq 0$, general diffeomorphism mate construction
   `isGeneralizedMannheimMateOn_of_offset_eq`, and canonical unit-speed reparametrization theorem
   `isGeneralizedMannheimMateOn_unitSpeedReparam_mannheimOffsetCurve`.
5. **Global intended-domain non-vacuity**: explicit smooth Lorentzian Mannheim helix mate pair on
   `Set.univ` jointly inhabiting `IsGeneralizedMannheimMateOn`, Theorem 3.1, and Theorem 3.2.

## Main declarations

- `Papers.arxiv_1006_4470.IsGeneralizedMannheimMateOn`,
  `Papers.arxiv_1006_4470.IsGeneralizedMannheimCurveOn`
- `Papers.arxiv_1006_4470.mannheimOffsetFn`,
  `Papers.arxiv_1006_4470.IsGeneralizedMannheimMateOn.cStar_f_eq`,
  `Papers.arxiv_1006_4470.IsGeneralizedMannheimMateOn.deriv_mannheimOffsetFn_eq_zero`,
  `Papers.arxiv_1006_4470.IsGeneralizedMannheimMateOn.mannheimOffsetFn_eq_of_isPreconnected`
- `Papers.arxiv_1006_4470.curvature_relation_of_isGeneralizedMannheimCurveOn`,
  `Papers.arxiv_1006_4470.exists_ne_zero_curvature_relation_of_isGeneralizedMannheimCurveOn`,
  `Papers.arxiv_1006_4470.curvature_relation_timelikeFourth`,
  `Papers.arxiv_1006_4470.curvature_relation_timelikeThird`,
  `Papers.arxiv_1006_4470.curvature_relation_timelikeSecond`
- `Papers.arxiv_1006_4470.mannheimOffsetCurve`,
  `Papers.arxiv_1006_4470.minkowskiInner_deriv_mannheimOffsetCurve`,
  `Papers.arxiv_1006_4470.minkowskiNorm_deriv_mannheimOffsetCurve`,
  `Papers.arxiv_1006_4470.isGeneralizedMannheimMateOn_of_offset_eq`,
  `Papers.arxiv_1006_4470.isGeneralizedMannheimMateOn_unitSpeedReparam_mannheimOffsetCurve`,
  `Papers.arxiv_1006_4470.isGeneralizedMannheimCurveOn_of_mannheimOffsetCurve`
- `Papers.arxiv_1006_4470.exists_isGeneralizedMannheimCurveOn_univ`

## Source correspondence

- `main.tex` (`arXiv:1006.4470v1`), Section 3: Definition 3.1
  (lines 272–281), Eqs. (3.1) & (3.3)–(3.4) and Case 1–3 speed formulas (lines 286–370, 408–422),
  Theorem 3.1, Eqs. (3.2), (3.5)–(3.6), and Cases 1–3 (lines 372–534), and Theorem 3.2 with
  Eqs. (3.7)–(3.8) (lines 537–665).

## Formalization notes

None in Definition 3.1 or Theorems 3.1–3.2. In Remark 3.1 (`main.tex` lines 658–659),
Eq. (3.2) is recalled with $\mu_2 \mu_3 k_2^2(s)$ in place of $\mu_2 k_2^2(s)$. In Theorem 3.2
(lines 538–542), the hypotheses that $k_1, k_2$ are non-constant and $\alpha \neq 0$ are not needed
by the proof (and $\alpha \neq 0$ follows automatically on any nonempty domain since $k_1 > 0$), so
Theorem 3.2 is formalized without those extra restrictions.
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology
open PseudoEuclidean

namespace Papers.arxiv_1006_4470

/-! ### 1. Generalized Spacelike Mannheim Mate Pairs and Curves -/

section Definitions

/-- Two special spacelike Frenet curves `c` (on `L`, causal case `sc`) and `cStar` (on `LStar`,
causal case `scStar`) in $E_1^4$ form a *generalized spacelike Mannheim mate pair* via parameter
diffeomorphism `f : ℝ → ℝ` if `f` is $C^\infty$ on `L`, maps `L` bijectively onto `LStar` with
nowhere-vanishing derivative, and for every `s ∈ L` the corresponding mate point `cStar (f s)` lies
on `firstNormalLine c e s` while `firstNormalLine c e s ≤ secondThirdNormalPlane cStar eStar (f s)`.
-/
def IsGeneralizedMannheimMateOn (sc scStar : SpacelikeFrenetCase)
    (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (k₁ k₂ k₃ : ℝ → ℝ) (L : Set ℝ)
    (cStar : ℝ → Fin 4 → ℝ) (eStar : ℝ → Fin 4 → Fin 4 → ℝ)
    (k₁Star k₂Star k₃Star : ℝ → ℝ) (LStar : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L ∧
  IsSpecialSpacelikeFrenetCurveOn scStar cStar eStar k₁Star k₂Star k₃Star LStar ∧
  ContDiffOn ℝ ∞ f L ∧ Set.BijOn f L LStar ∧ (∀ s ∈ L, deriv f s ≠ 0) ∧
  (∀ s ∈ L, cStar (f s) ∈ firstNormalLine c e s) ∧
  (∀ s ∈ L, firstNormalLine c e s ≤ secondThirdNormalPlane cStar eStar (f s))

/-- Definitional unfolding of `IsGeneralizedMannheimMateOn`. -/
lemma isGeneralizedMannheimMateOn_def (sc scStar : SpacelikeFrenetCase)
    (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (k₁ k₂ k₃ : ℝ → ℝ) (L : Set ℝ)
    (cStar : ℝ → Fin 4 → ℝ) (eStar : ℝ → Fin 4 → Fin 4 → ℝ)
    (k₁Star k₂Star k₃Star : ℝ → ℝ) (LStar : Set ℝ) (f : ℝ → ℝ) :
    IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f = (
      IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L ∧
      IsSpecialSpacelikeFrenetCurveOn scStar cStar eStar k₁Star k₂Star k₃Star LStar ∧
      ContDiffOn ℝ ∞ f L ∧ Set.BijOn f L LStar ∧ (∀ s ∈ L, deriv f s ≠ 0) ∧
      (∀ s ∈ L, cStar (f s) ∈ firstNormalLine c e s) ∧
      (∀ s ∈ L, firstNormalLine c e s ≤ secondThirdNormalPlane cStar eStar (f s))) := rfl

/-- Equivalence unfolding `IsGeneralizedMannheimMateOn`. -/
@[simp, grind =] lemma isGeneralizedMannheimMateOn_iff {sc scStar : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {cStar : ℝ → Fin 4 → ℝ} {eStar : ℝ → Fin 4 → Fin 4 → ℝ}
    {k₁Star k₂Star k₃Star : ℝ → ℝ} {LStar : Set ℝ} {f : ℝ → ℝ} :
    IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f ↔
      IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L ∧
      IsSpecialSpacelikeFrenetCurveOn scStar cStar eStar k₁Star k₂Star k₃Star LStar ∧
      ContDiffOn ℝ ∞ f L ∧ Set.BijOn f L LStar ∧ (∀ s ∈ L, deriv f s ≠ 0) ∧
      (∀ s ∈ L, cStar (f s) ∈ firstNormalLine c e s) ∧
      (∀ s ∈ L, firstNormalLine c e s ≤ secondThirdNormalPlane cStar eStar (f s)) := Iff.rfl

/-- A special spacelike Frenet curve `c` on `L` in $E_1^4$ is a *generalized spacelike Mannheim
curve* if it admits a generalized spacelike Mannheim mate curve `cStar` on some parameter domain
`LStar` via a smooth parameter diffeomorphism `f`. -/
def IsGeneralizedMannheimCurveOn (sc : SpacelikeFrenetCase)
    (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (k₁ k₂ k₃ : ℝ → ℝ) (L : Set ℝ) : Prop :=
  ∃ scStar LStar cStar eStar k₁Star k₂Star k₃Star f,
    IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f

/-- Definitional unfolding of `IsGeneralizedMannheimCurveOn`. -/
lemma isGeneralizedMannheimCurveOn_def (sc : SpacelikeFrenetCase)
    (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (k₁ k₂ k₃ : ℝ → ℝ) (L : Set ℝ) :
    IsGeneralizedMannheimCurveOn sc c e k₁ k₂ k₃ L =
      ∃ scStar LStar cStar eStar k₁Star k₂Star k₃Star f,
        IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
          cStar eStar k₁Star k₂Star k₃Star LStar f := rfl

/-- Equivalence unfolding `IsGeneralizedMannheimCurveOn`. -/
@[simp, grind =] lemma isGeneralizedMannheimCurveOn_iff {sc : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ} :
    IsGeneralizedMannheimCurveOn sc c e k₁ k₂ k₃ L ↔
      ∃ scStar LStar cStar eStar k₁Star k₂Star k₃Star f,
        IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
          cStar eStar k₁Star k₂Star k₃Star LStar f := Iff.rfl

namespace IsGeneralizedMannheimMateOn

variable {sc scStar : SpacelikeFrenetCase}
  {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
  {cStar : ℝ → Fin 4 → ℝ} {eStar : ℝ → Fin 4 → Fin 4 → ℝ}
  {k₁Star k₂Star k₃Star : ℝ → ℝ} {LStar : Set ℝ} {f : ℝ → ℝ}

/-- The base curve `c` is a special spacelike Frenet curve on `L`. -/
theorem isSpecialSpacelikeFrenetCurveOn
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) :
    IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L := h.1

/-- The mate curve `cStar` is a special spacelike Frenet curve on `LStar`. -/
theorem isSpecialSpacelikeFrenetCurveOn_star
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) :
    IsSpecialSpacelikeFrenetCurveOn scStar cStar eStar k₁Star k₂Star k₃Star LStar := h.2.1

/-- Smoothness (`ContDiffOn ℝ ∞`) of the parameter correspondence `f` on `L`. -/
theorem contDiffOn_f
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) :
    ContDiffOn ℝ ∞ f L := h.2.2.1

/-- Bijectivity of `f` from `L` onto `LStar`. -/
theorem bijOn_f
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) :
    Set.BijOn f L LStar := h.2.2.2.1

/-- `f` maps `L` into `LStar`. -/
theorem mapsTo_f
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) :
    Set.MapsTo f L LStar := h.bijOn_f.mapsTo

/-- Membership `f s ∈ LStar` for `s ∈ L`. -/
theorem f_mem
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) {s : ℝ} (hs : s ∈ L) :
    f s ∈ LStar := h.bijOn_f.mapsTo hs

/-- Nonvanishing `deriv f s ≠ 0` at `s ∈ L`. -/
theorem deriv_f_ne_zero
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) {s : ℝ} (hs : s ∈ L) :
    deriv f s ≠ 0 := h.2.2.2.2.1 s hs

/-- Incidence `cStar (f s) ∈ firstNormalLine c e s` at `s ∈ L`. -/
theorem cStar_mem_firstNormalLine
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) {s : ℝ} (hs : s ∈ L) :
    cStar (f s) ∈ firstNormalLine c e s := h.2.2.2.2.2.1 s hs

/-- Inclusion `firstNormalLine c e s ≤ secondThirdNormalPlane cStar eStar (f s)` at `s ∈ L`. -/
theorem firstNormalLine_le_secondThirdNormalPlane
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) {s : ℝ} (hs : s ∈ L) :
    firstNormalLine c e s ≤ secondThirdNormalPlane cStar eStar (f s) := h.2.2.2.2.2.2 s hs

/-- Any mate pair witnesses that `c` is a generalized spacelike Mannheim curve on `L`. -/
theorem isGeneralizedMannheimCurveOn
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) :
    IsGeneralizedMannheimCurveOn sc c e k₁ k₂ k₃ L :=
  ⟨scStar, LStar, cStar, eStar, k₁Star, k₂Star, k₃Star, f, h⟩

end IsGeneralizedMannheimMateOn

/-- Every generalized spacelike Mannheim curve on `L` is a special spacelike Frenet curve on `L`. -/
theorem IsGeneralizedMannheimCurveOn.isSpecialSpacelikeFrenetCurveOn {sc : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    (h : IsGeneralizedMannheimCurveOn sc c e k₁ k₂ k₃ L) :
    IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L := by
  rcases h with ⟨_, _, _, _, _, _, _, _, hMate⟩
  exact hMate.isSpecialSpacelikeFrenetCurveOn

end Definitions

/-! ### 2. Smooth Normal Offset Function, Derivative Equations, Speed Formulas, and Constancy -/

section OffsetCalculus

/-- Canonical normal offset function `α(s) = frameSign sc 1 * minkowskiInner (cStar (f s) - c s)
(e s 1)` extracting the signed displacement along `e s 1` from `c s` to `cStar (f s)`. -/
def mannheimOffsetFn (sc : SpacelikeFrenetCase)
    (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ)
    (cStar : ℝ → Fin 4 → ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  frameSign sc 1 * minkowskiInner (cStar (f s) - c s) (e s 1)

/-- Definitional unfolding of `mannheimOffsetFn`. -/
lemma mannheimOffsetFn_def (sc : SpacelikeFrenetCase)
    (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ)
    (cStar : ℝ → Fin 4 → ℝ) (f : ℝ → ℝ) (s : ℝ) :
    mannheimOffsetFn sc c e cStar f s =
      frameSign sc 1 * minkowskiInner (cStar (f s) - c s) (e s 1) := rfl

private lemma contDiffOn_minkowskiInner_vec {v w : ℝ → Fin 4 → ℝ} {I : Set ℝ}
    (hv : ContDiffOn ℝ ∞ v I) (hw : ContDiffOn ℝ ∞ w I) :
    ContDiffOn ℝ ∞ (fun u ↦ minkowskiInner (v u) (w u)) I := by
  have hvi := contDiffOn_pi.mp hv
  have hwi := contDiffOn_pi.mp hw
  exact (((((hvi 0).neg.mul (hwi 0)).add ((hvi 1).mul (hwi 1))).add
    ((hvi 2).mul (hwi 2))).add ((hvi 3).mul (hwi 3))).congr fun _ _ ↦ by
      simp [minkowskiInner_apply]

private lemma is_const_of_deriv_eq_zero_on_convex {D : Set ℝ} {g : ℝ → ℝ}
    (hD_conv : Convex ℝ D) (hg_diff : DifferentiableOn ℝ g D)
    (hg_zero : ∀ x ∈ D, deriv g x = 0) {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) : g x = g y := by
  have hg_cont : ContinuousOn g D := hg_diff.continuousOn
  have hg_int : DifferentiableOn ℝ g (interior D) := hg_diff.mono interior_subset
  have hmono : MonotoneOn g D :=
    monotoneOn_of_deriv_nonneg hD_conv hg_cont hg_int fun z hz ↦
      (hg_zero z (interior_subset hz)).ge
  have hanti : AntitoneOn g D :=
    antitoneOn_of_deriv_nonpos hD_conv hg_cont hg_int fun z hz ↦
      (hg_zero z (interior_subset hz)).le
  rcases le_total x y with hxy | hyx
  · exact le_antisymm (hmono hx hy hxy) (hanti hx hy hxy)
  · exact (le_antisymm (hmono hy hx hyx) (hanti hy hx hyx)).symm

private lemma minkowskiInner_combo3_self {sc : SpacelikeFrenetCase} {B : Fin 4 → Fin 4 → ℝ}
    (hB : IsPseudoOrthonormalFrame minkowski13Sign (frameSign sc) B) (a₀ a₁ a₂ : ℝ) :
    minkowskiInner (a₀ • B 0 + a₁ • B 1 + a₂ • B 2) (a₀ • B 0 + a₁ • B 1 + a₂ • B 2) =
      a₀ ^ 2 + frameSign sc 1 * a₁ ^ 2 + frameSign sc 2 * a₂ ^ 2 := by
  have h00 : signedInner minkowski13Sign (B 0) (B 0) = 1 := by
    rw [hB.signedInner_self 0, frameSign_zero]
  have h11 : signedInner minkowski13Sign (B 1) (B 1) = frameSign sc 1 := hB.signedInner_self 1
  have h22 : signedInner minkowski13Sign (B 2) (B 2) = frameSign sc 2 := hB.signedInner_self 2
  have h01 := hB.signedInner_of_ne (by decide : (0 : Fin 4) ≠ 1)
  have h02 := hB.signedInner_of_ne (by decide : (0 : Fin 4) ≠ 2)
  have h10 := hB.signedInner_of_ne (by decide : (1 : Fin 4) ≠ 0)
  have h12 := hB.signedInner_of_ne (by decide : (1 : Fin 4) ≠ 2)
  have h20 := hB.signedInner_of_ne (by decide : (2 : Fin 4) ≠ 0)
  have h21 := hB.signedInner_of_ne (by decide : (2 : Fin 4) ≠ 1)
  rw [minkowskiInner_def]
  simp only [signedInner_add_left, signedInner_add_right, signedInner_smul_left,
    signedInner_smul_right, h00, h11, h22, h01, h02, h10, h12, h20, h21]
  ring

namespace IsGeneralizedMannheimMateOn

variable {sc scStar : SpacelikeFrenetCase}
  {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
  {cStar : ℝ → Fin 4 → ℝ} {eStar : ℝ → Fin 4 → Fin 4 → ℝ}
  {k₁Star k₂Star k₃Star : ℝ → ℝ} {LStar : Set ℝ} {f : ℝ → ℝ}

/-- Smoothness (`ContDiffOn ℝ ∞`) of the reparametrized mate curve `s ↦ cStar (f s)` on `L`. -/
theorem contDiffOn_cStar_comp_f
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) :
    ContDiffOn ℝ ∞ (fun s ↦ cStar (f s)) L :=
  h.isSpecialSpacelikeFrenetCurveOn_star.contDiffOn_curve.comp h.contDiffOn_f h.mapsTo_f

/-- Smoothness (`ContDiffOn ℝ ∞`) of each pulled-back mate frame leg `s ↦ eStar (f s) i` on `L`. -/
theorem contDiffOn_frame_star_comp_f
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (i : Fin 4) :
    ContDiffOn ℝ ∞ (fun s ↦ eStar (f s) i) L :=
  (h.isSpecialSpacelikeFrenetCurveOn_star.contDiffOn_frame i).comp h.contDiffOn_f h.mapsTo_f

/-- Smoothness (`ContDiffOn ℝ ∞`) of `mannheimOffsetFn sc c e cStar f` on `L`. -/
theorem contDiffOn_mannheimOffsetFn
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) :
    ContDiffOn ℝ ∞ (mannheimOffsetFn sc c e cStar f) L :=
  contDiffOn_const.mul (contDiffOn_minkowskiInner_vec
    (h.contDiffOn_cStar_comp_f.sub h.isSpecialSpacelikeFrenetCurveOn.contDiffOn_curve)
    (h.isSpecialSpacelikeFrenetCurveOn.contDiffOn_frame 1))

/-- Normal offset representation `cStar (f s) = c s + mannheimOffsetFn sc c e cStar f s • e s 1`
along `L`. -/
theorem cStar_f_eq
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) {s : ℝ} (hs : s ∈ L) :
    cStar (f s) = c s + mannheimOffsetFn sc c e cStar f s • e s 1 := by
  obtain ⟨t, ht⟩ := mem_firstNormalLine_iff.mp (h.cStar_mem_firstNormalLine hs)
  have hsub : cStar (f s) - c s = t • e s 1 := by rw [ht, add_sub_cancel_left]
  have ht_eq : mannheimOffsetFn sc c e cStar f s = t := by
    rw [mannheimOffsetFn_def, hsub, minkowskiInner_def, signedInner_smul_left,
      (h.isSpecialSpacelikeFrenetCurveOn.isPseudoOrthonormalFrame hs).signedInner_self 1]
    linear_combination t * (isCausalSignVec_frameSign sc).mul_self 1
  rw [ht_eq, ht]

/-- Uniqueness characterization of the normal offset scalar `t` in `cStar (f s) = c s + t • e s 1`
at `s ∈ L`. -/
theorem cStar_f_eq_add_smul_iff
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) {s t : ℝ} (hs : s ∈ L) :
    cStar (f s) = c s + t • e s 1 ↔ t = mannheimOffsetFn sc c e cStar f s := by
  refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ h.cStar_f_eq hs⟩
  have hsub : cStar (f s) - c s = t • e s 1 := by rw [ht, add_sub_cancel_left]
  rw [mannheimOffsetFn_def, hsub, minkowskiInner_def, signedInner_smul_left,
    (h.isSpecialSpacelikeFrenetCurveOn.isPseudoOrthonormalFrame hs).signedInner_self 1]
  linear_combination -t * (isCausalSignVec_frameSign sc).mul_self 1

/-- Chain-rule derivative of `t ↦ cStar (f t)` at `s ∈ L` on an open domain `L`. -/
theorem hasDerivAt_cStar_comp_f
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    HasDerivAt (fun t ↦ cStar (f t)) (deriv f s • eStar (f s) 0) s := by
  have hdf : HasDerivAt f (deriv f s) s :=
    ((h.contDiffOn_f.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  exact (h.isSpecialSpacelikeFrenetCurveOn_star.hasDerivAt_curve (h.f_mem hs)).scomp s hdf

/-- First-derivative Frenet expansion of `t ↦ cStar (f t)` on an open domain `L`:
`deriv f s • eStar (f s) 0 = (1 + μ₁ α(s) k₁(s)) • e s 0 + α'(s) • e s 1 + (α(s) k₂(s)) • e s 2`.
-/
theorem deriv_f_smul_eStar_zero_eq_with_deriv_offset
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    deriv f s • eStar (f s) 0 =
      (1 + muSign sc 0 * mannheimOffsetFn sc c e cStar f s * k₁ s) • e s 0 +
        deriv (mannheimOffsetFn sc c e cStar f) s • e s 1 +
        (mannheimOffsetFn sc c e cStar f s * k₂ s) • e s 2 := by
  set α := mannheimOffsetFn sc c e cStar f
  have hdα : HasDerivAt α (deriv α s) s :=
    ((h.contDiffOn_mannheimOffsetFn.contDiffAt (hL_open.mem_nhds hs)).differentiableAt
      (by simp)).hasDerivAt
  have hrhs := (h.isSpecialSpacelikeFrenetCurveOn.hasDerivAt_curve hs).add
    (hdα.smul (h.isSpecialSpacelikeFrenetCurveOn.hasDerivAt_e1 hs))
  have hev : (fun t ↦ cStar (f t)) =ᶠ[𝓝 s] (c + α • fun t ↦ e t 1) :=
    Filter.eventually_of_mem (hL_open.mem_nhds hs) fun t ht ↦ h.cStar_f_eq ht
  have heq := (h.hasDerivAt_cStar_comp_f hL_open hs).unique (hrhs.congr_of_eventuallyEq hev)
  rw [heq]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Quadratic speed identity `deriv f s ^ 2 = (1 + μ₁ α(s) k₁(s)) ^ 2 + ε₂ α'(s) ^ 2 +
ε₃ (α(s) k₂(s)) ^ 2` on an open domain `L`. -/
theorem deriv_f_sq_eq_with_deriv_offset
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    deriv f s ^ 2 =
      (1 + muSign sc 0 * mannheimOffsetFn sc c e cStar f s * k₁ s) ^ 2 +
        frameSign sc 1 * deriv (mannheimOffsetFn sc c e cStar f) s ^ 2 +
        frameSign sc 2 * (mannheimOffsetFn sc c e cStar f s * k₂ s) ^ 2 := by
  have hBStar := h.isSpecialSpacelikeFrenetCurveOn_star.isPseudoOrthonormalFrame (h.f_mem hs)
  have hlhs : minkowskiInner (deriv f s • eStar (f s) 0) (deriv f s • eStar (f s) 0) =
      deriv f s ^ 2 := by
    rw [minkowskiInner_def, signedInner_smul_left, signedInner_smul_right,
      hBStar.signedInner_self 0, frameSign_zero]
    ring
  rw [← hlhs, h.deriv_f_smul_eStar_zero_eq_with_deriv_offset hL_open hs,
    minkowskiInner_combo3_self (h.isSpecialSpacelikeFrenetCurveOn.isPseudoOrthonormalFrame hs)]

/-- General arc-length speed formula for `|deriv f s|` in terms of `mannheimOffsetFn` and its
derivative on an open domain `L`. -/
theorem abs_deriv_f_eq_sqrt_with_deriv_offset
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    |deriv f s| = Real.sqrt
      |(1 + muSign sc 0 * mannheimOffsetFn sc c e cStar f s * k₁ s) ^ 2 +
        frameSign sc 1 * deriv (mannheimOffsetFn sc c e cStar f) s ^ 2 +
        frameSign sc 2 * (mannheimOffsetFn sc c e cStar f s * k₂ s) ^ 2| := by
  rw [← h.deriv_f_sq_eq_with_deriv_offset hL_open hs, abs_sq, Real.sqrt_sq_eq_abs]

/-- Positively oriented arc-length speed formula for `deriv f s` when `0 < deriv f s`. -/
theorem deriv_f_eq_sqrt_with_deriv_offset
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L)
    (hpos : 0 < deriv f s) :
    deriv f s = Real.sqrt
      |(1 + muSign sc 0 * mannheimOffsetFn sc c e cStar f s * k₁ s) ^ 2 +
        frameSign sc 1 * deriv (mannheimOffsetFn sc c e cStar f) s ^ 2 +
        frameSign sc 2 * (mannheimOffsetFn sc c e cStar f s * k₂ s) ^ 2| := by
  rw [← abs_of_pos hpos, h.abs_deriv_f_eq_sqrt_with_deriv_offset hL_open hs]

/-- Speed formula specialization for causal case `.timelikeFourth` (`e₄` timelike). -/
theorem abs_deriv_f_eq_timelikeFourth
    (h : IsGeneralizedMannheimMateOn .timelikeFourth scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    |deriv f s| = Real.sqrt
      |(1 - mannheimOffsetFn .timelikeFourth c e cStar f s * k₁ s) ^ 2 +
        deriv (mannheimOffsetFn .timelikeFourth c e cStar f) s ^ 2 +
        (mannheimOffsetFn .timelikeFourth c e cStar f s * k₂ s) ^ 2| := by
  rw [h.abs_deriv_f_eq_sqrt_with_deriv_offset hL_open hs]
  congr 1; congr 1
  simp only [muSign_timelikeFourth_zero, frameSign_timelikeFourth,
    singleTimelikeSign_of_ne (by decide : (1 : Fin 4) ≠ 3),
    singleTimelikeSign_of_ne (by decide : (2 : Fin 4) ≠ 3)]
  ring

/-- Positively oriented speed formula specialization for causal case `.timelikeFourth`. -/
theorem deriv_f_eq_timelikeFourth
    (h : IsGeneralizedMannheimMateOn .timelikeFourth scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L)
    (hpos : 0 < deriv f s) :
    deriv f s = Real.sqrt
      |(1 - mannheimOffsetFn .timelikeFourth c e cStar f s * k₁ s) ^ 2 +
        deriv (mannheimOffsetFn .timelikeFourth c e cStar f) s ^ 2 +
        (mannheimOffsetFn .timelikeFourth c e cStar f s * k₂ s) ^ 2| := by
  rw [← abs_of_pos hpos, h.abs_deriv_f_eq_timelikeFourth hL_open hs]

/-- Speed formula specialization for causal case `.timelikeThird` (`e₃` timelike). -/
theorem abs_deriv_f_eq_timelikeThird
    (h : IsGeneralizedMannheimMateOn .timelikeThird scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    |deriv f s| = Real.sqrt
      |(1 - mannheimOffsetFn .timelikeThird c e cStar f s * k₁ s) ^ 2 +
        deriv (mannheimOffsetFn .timelikeThird c e cStar f) s ^ 2 -
        (mannheimOffsetFn .timelikeThird c e cStar f s * k₂ s) ^ 2| := by
  rw [h.abs_deriv_f_eq_sqrt_with_deriv_offset hL_open hs]
  congr 1; congr 1
  simp only [muSign_timelikeThird_zero, frameSign_timelikeThird,
    singleTimelikeSign_of_ne (by decide : (1 : Fin 4) ≠ 2), singleTimelikeSign_self]
  ring

/-- Positively oriented speed formula specialization for causal case `.timelikeThird`. -/
theorem deriv_f_eq_timelikeThird
    (h : IsGeneralizedMannheimMateOn .timelikeThird scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L)
    (hpos : 0 < deriv f s) :
    deriv f s = Real.sqrt
      |(1 - mannheimOffsetFn .timelikeThird c e cStar f s * k₁ s) ^ 2 +
        deriv (mannheimOffsetFn .timelikeThird c e cStar f) s ^ 2 -
        (mannheimOffsetFn .timelikeThird c e cStar f s * k₂ s) ^ 2| := by
  rw [← abs_of_pos hpos, h.abs_deriv_f_eq_timelikeThird hL_open hs]

/-- Speed formula specialization for causal case `.timelikeSecond` (`e₂` timelike). -/
theorem abs_deriv_f_eq_timelikeSecond
    (h : IsGeneralizedMannheimMateOn .timelikeSecond scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    |deriv f s| = Real.sqrt
      |(1 + mannheimOffsetFn .timelikeSecond c e cStar f s * k₁ s) ^ 2 -
        deriv (mannheimOffsetFn .timelikeSecond c e cStar f) s ^ 2 +
        (mannheimOffsetFn .timelikeSecond c e cStar f s * k₂ s) ^ 2| := by
  rw [h.abs_deriv_f_eq_sqrt_with_deriv_offset hL_open hs]
  congr 1; congr 1
  simp only [muSign_timelikeSecond_zero, frameSign_timelikeSecond, singleTimelikeSign_self,
    singleTimelikeSign_of_ne (by decide : (2 : Fin 4) ≠ 1)]
  ring

/-- Positively oriented speed formula specialization for causal case `.timelikeSecond`. -/
theorem deriv_f_eq_timelikeSecond
    (h : IsGeneralizedMannheimMateOn .timelikeSecond scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L)
    (hpos : 0 < deriv f s) :
    deriv f s = Real.sqrt
      |(1 + mannheimOffsetFn .timelikeSecond c e cStar f s * k₁ s) ^ 2 -
        deriv (mannheimOffsetFn .timelikeSecond c e cStar f) s ^ 2 +
        (mannheimOffsetFn .timelikeSecond c e cStar f s * k₂ s) ^ 2| := by
  rw [← abs_of_pos hpos, h.abs_deriv_f_eq_timelikeSecond hL_open hs]

/-- Direction-subspace membership `e s 1 ∈ Submodule.span ℝ {eStar (f s) 2, eStar (f s) 3}` for any
Mannheim mate pair at `s ∈ L`. -/
theorem e_one_mem_span_eStar_two_three
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) {s : ℝ} (hs : s ∈ L) :
    e s 1 ∈ Submodule.span ℝ {eStar (f s) 2, eStar (f s) 3} :=
  (firstNormalLine_le_secondThirdNormalPlane_iff_of_mem (h.cStar_mem_firstNormalLine hs)).mp
    (h.firstNormalLine_le_secondThirdNormalPlane hs)

/-- Orthogonality `minkowskiInner (eStar (f s) 0) (e s 1) = 0` at `s ∈ L`. -/
theorem minkowskiInner_eStar_zero_e_one
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) {s : ℝ} (hs : s ∈ L) :
    minkowskiInner (eStar (f s) 0) (e s 1) = 0 := by
  obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp (h.e_one_mem_span_eStar_two_three hs)
  have hB := h.isSpecialSpacelikeFrenetCurveOn_star.isPseudoOrthonormalFrame (h.f_mem hs)
  rw [← huv, minkowskiInner_def, signedInner_add_right, signedInner_smul_right,
    signedInner_smul_right, hB.signedInner_of_ne (by decide : (0 : Fin 4) ≠ 2),
    hB.signedInner_of_ne (by decide : (0 : Fin 4) ≠ 3)]
  ring

/-- Orthogonality `minkowskiInner (eStar (f s) 1) (e s 1) = 0` at `s ∈ L`. -/
theorem minkowskiInner_eStar_one_e_one
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) {s : ℝ} (hs : s ∈ L) :
    minkowskiInner (eStar (f s) 1) (e s 1) = 0 := by
  obtain ⟨u, v, huv⟩ := Submodule.mem_span_pair.mp (h.e_one_mem_span_eStar_two_three hs)
  have hB := h.isSpecialSpacelikeFrenetCurveOn_star.isPseudoOrthonormalFrame (h.f_mem hs)
  rw [← huv, minkowskiInner_def, signedInner_add_right, signedInner_smul_right,
    signedInner_smul_right, hB.signedInner_of_ne (by decide : (1 : Fin 4) ≠ 2),
    hB.signedInner_of_ne (by decide : (1 : Fin 4) ≠ 3)]
  ring

/-- Smooth decomposition `e s 1 = g s • eStar (f s) 2 + r s • eStar (f s) 3` with $C^\infty$
coefficient functions `g, r` on `L`. -/
theorem exists_smooth_span_eStar_two_three
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) :
    ∃ g r : ℝ → ℝ, ContDiffOn ℝ ∞ g L ∧ ContDiffOn ℝ ∞ r L ∧
      ∀ s ∈ L, e s 1 = g s • eStar (f s) 2 + r s • eStar (f s) 3 := by
  refine ⟨fun s ↦ frameSign scStar 2 * minkowskiInner (e s 1) (eStar (f s) 2),
    fun s ↦ frameSign scStar 3 * minkowskiInner (e s 1) (eStar (f s) 3),
    contDiffOn_const.mul (contDiffOn_minkowskiInner_vec
      (h.isSpecialSpacelikeFrenetCurveOn.contDiffOn_frame 1) (h.contDiffOn_frame_star_comp_f 2)),
    contDiffOn_const.mul (contDiffOn_minkowskiInner_vec
      (h.isSpecialSpacelikeFrenetCurveOn.contDiffOn_frame 1) (h.contDiffOn_frame_star_comp_f 3)),
    fun s hs ↦ ?_⟩
  have hB := h.isSpecialSpacelikeFrenetCurveOn_star.isPseudoOrthonormalFrame (h.f_mem hs)
  have hexp := eq_sum_dualOneForm_smul isCausalSignVec_minkowski13Sign hB (e s 1)
  rw [Fin.sum_univ_four] at hexp
  have hc0 : dualOneForm minkowski13Sign (frameSign scStar) (eStar (f s)) 0 (e s 1) = 0 := by
    rw [dualOneForm_apply, ← minkowskiInner_def, minkowskiInner_comm,
      h.minkowskiInner_eStar_zero_e_one hs, mul_zero]
  have hc1 : dualOneForm minkowski13Sign (frameSign scStar) (eStar (f s)) 1 (e s 1) = 0 := by
    rw [dualOneForm_apply, ← minkowskiInner_def, minkowskiInner_comm,
      h.minkowskiInner_eStar_one_e_one hs, mul_zero]
  rw [hc0, hc1, zero_smul, zero_add, zero_smul, zero_add] at hexp
  simpa only [dualOneForm_apply, ← minkowskiInner_def] using hexp

/-- Vanishing of the offset derivative `deriv (mannheimOffsetFn sc c e cStar f) s = 0` on an open
domain `L`. -/
theorem deriv_mannheimOffsetFn_eq_zero
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    deriv (mannheimOffsetFn sc c e cStar f) s = 0 := by
  have heq := congr_arg (fun v ↦ minkowskiInner v (e s 1))
    (h.deriv_f_smul_eStar_zero_eq_with_deriv_offset hL_open hs)
  have hB := h.isSpecialSpacelikeFrenetCurveOn.isPseudoOrthonormalFrame hs
  have hlhs : minkowskiInner (deriv f s • eStar (f s) 0) (e s 1) = 0 := by
    rw [minkowskiInner_def, signedInner_smul_left, ← minkowskiInner_def,
      h.minkowskiInner_eStar_zero_e_one hs, mul_zero]
  have hrhs : minkowskiInner
      ((1 + muSign sc 0 * mannheimOffsetFn sc c e cStar f s * k₁ s) • e s 0 +
        deriv (mannheimOffsetFn sc c e cStar f) s • e s 1 +
        (mannheimOffsetFn sc c e cStar f s * k₂ s) • e s 2) (e s 1) =
      deriv (mannheimOffsetFn sc c e cStar f) s * frameSign sc 1 := by
    rw [minkowskiInner_def, signedInner_add_left, signedInner_add_left,
      signedInner_smul_left, signedInner_smul_left, signedInner_smul_left,
      hB.signedInner_of_ne (by decide : (0 : Fin 4) ≠ 1),
      hB.signedInner_self 1,
      hB.signedInner_of_ne (by decide : (2 : Fin 4) ≠ 1)]
    ring
  rw [hlhs, hrhs] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_right ((isCausalSignVec_frameSign sc).ne_zero 1)

/-- Constancy of `mannheimOffsetFn sc c e cStar f` on any preconnected open domain `L ⊆ ℝ`. -/
theorem mannheimOffsetFn_eq_of_isPreconnected
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f)
    (hL_open : IsOpen L) (hL_conn : IsPreconnected L)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ L) (hs₂ : s₂ ∈ L) :
    mannheimOffsetFn sc c e cStar f s₁ = mannheimOffsetFn sc c e cStar f s₂ :=
  is_const_of_deriv_eq_zero_on_convex hL_conn.convex
    (h.contDiffOn_mannheimOffsetFn.differentiableOn (by simp))
    (fun s hs ↦ h.deriv_mannheimOffsetFn_eq_zero hL_open hs) hs₁ hs₂

/-- Local constancy of `mannheimOffsetFn sc c e cStar f` in `𝓝 s` at any point `s` of an open
domain `L`. -/
theorem eventuallyEq_mannheimOffsetFn
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    mannheimOffsetFn sc c e cStar f =ᶠ[𝓝 s] fun _ ↦ mannheimOffsetFn sc c e cStar f s := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hL_open s hs
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds s hr_pos) fun t ht ↦ ?_
  exact is_const_of_deriv_eq_zero_on_convex (convex_ball s r)
    ((h.contDiffOn_mannheimOffsetFn.mono hr_sub).differentiableOn (by simp))
    (fun u hu ↦ h.deriv_mannheimOffsetFn_eq_zero hL_open (hr_sub hu))
    ht (Metric.mem_ball_self hr_pos)

/-- Simplified tangent expansion `deriv f s • eStar (f s) 0 = (1 + μ₁ α k₁(s)) • e s 0 +
(α k₂(s)) • e s 2` on an open domain `L`. -/
theorem deriv_f_smul_eStar_zero_eq
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    deriv f s • eStar (f s) 0 =
      (1 + muSign sc 0 * mannheimOffsetFn sc c e cStar f s * k₁ s) • e s 0 +
        (mannheimOffsetFn sc c e cStar f s * k₂ s) • e s 2 := by
  rw [h.deriv_f_smul_eStar_zero_eq_with_deriv_offset hL_open hs,
    h.deriv_mannheimOffsetFn_eq_zero hL_open hs, zero_smul, add_zero]

/-- Explicit expansion of the mate unit tangent `eStar (f s) 0` in `{e s 0, e s 2}` on an open
domain `L`. -/
theorem eStar_zero_eq
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    eStar (f s) 0 =
      ((1 + muSign sc 0 * mannheimOffsetFn sc c e cStar f s * k₁ s) / deriv f s) • e s 0 +
        ((mannheimOffsetFn sc c e cStar f s * k₂ s) / deriv f s) • e s 2 := by
  have hdf := h.deriv_f_ne_zero hs
  have heq := congr_arg ((deriv f s)⁻¹ • ·) (h.deriv_f_smul_eStar_zero_eq hL_open hs)
  rw [inv_smul_smul₀ hdf, smul_add, smul_smul, smul_smul] at heq
  simpa [div_eq_inv_mul, mul_comm] using heq

/-- Simplified arc-length speed formula `|deriv f s| = √|(1 + μ₁ α k₁(s)) ^ 2 + ε₃ (α k₂(s)) ^ 2|`
on an open domain `L`. -/
theorem abs_deriv_f_eq_sqrt
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    |deriv f s| = Real.sqrt
      |(1 + muSign sc 0 * mannheimOffsetFn sc c e cStar f s * k₁ s) ^ 2 +
        frameSign sc 2 * (mannheimOffsetFn sc c e cStar f s * k₂ s) ^ 2| := by
  rw [h.abs_deriv_f_eq_sqrt_with_deriv_offset hL_open hs,
    h.deriv_mannheimOffsetFn_eq_zero hL_open hs]
  congr 1; congr 1; ring

/-- Positively oriented simplified arc-length speed formula on an open domain `L`. -/
theorem deriv_f_eq_sqrt
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L)
    (hpos : 0 < deriv f s) :
    deriv f s = Real.sqrt
      |(1 + muSign sc 0 * mannheimOffsetFn sc c e cStar f s * k₁ s) ^ 2 +
        frameSign sc 2 * (mannheimOffsetFn sc c e cStar f s * k₂ s) ^ 2| := by
  rw [← abs_of_pos hpos, h.abs_deriv_f_eq_sqrt hL_open hs]

/-- Second-derivative Frenet expansion of `t ↦ eStar (f t) 0` on an open domain `L`:
`(deriv f s * k₁Star (f s)) • eStar (f s) 1` expanded in the basis `{e s 0, e s 1, e s 2, e s 3}`
with constant local offset `α := mannheimOffsetFn sc c e cStar f s`. -/
theorem deriv_eStar_zero_comp_f_eq
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    let α := mannheimOffsetFn sc c e cStar f s
    (deriv f s * k₁Star (f s)) • eStar (f s) 1 =
      deriv (fun t ↦ (1 + muSign sc 0 * α * k₁ t) / deriv f t) s • e s 0 +
      (((1 + muSign sc 0 * α * k₁ s) * k₁ s + muSign sc 1 * α * k₂ s ^ 2) / deriv f s) • e s 1 +
      deriv (fun t ↦ (α * k₂ t) / deriv f t) s • e s 2 +
      ((α * k₂ s * k₃ s) / deriv f s) • e s 3 := by
  intro α
  have hdf_cd : ContDiffOn ℝ ∞ (deriv f) L := h.contDiffOn_f.deriv_of_isOpen hL_open (by simp)
  have hdf_at : HasDerivAt f (deriv f s) s :=
    ((h.contDiffOn_f.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hlhs : HasDerivAt (fun t ↦ eStar (f t) 0)
      (deriv f s • (k₁Star (f s) • eStar (f s) 1)) s :=
    (h.isSpecialSpacelikeFrenetCurveOn_star.hasDerivAt_e0 (h.f_mem hs)).scomp s hdf_at
  let A : ℝ → ℝ := fun t ↦ (1 + muSign sc 0 * α * k₁ t) / deriv f t
  let B : ℝ → ℝ := fun t ↦ (α * k₂ t) / deriv f t
  have hA_cd : ContDiffOn ℝ ∞ A L :=
    (contDiffOn_const.add
      (contDiffOn_const.mul h.isSpecialSpacelikeFrenetCurveOn.contDiffOn_k₁)).div
      hdf_cd fun t ht ↦ h.deriv_f_ne_zero ht
  have hB_cd : ContDiffOn ℝ ∞ B L :=
    (contDiffOn_const.mul h.isSpecialSpacelikeFrenetCurveOn.contDiffOn_k₂).div
      hdf_cd fun t ht ↦ h.deriv_f_ne_zero ht
  have hdA : HasDerivAt A (deriv A s) s :=
    ((hA_cd.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hdB : HasDerivAt B (deriv B s) s :=
    ((hB_cd.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hrhs := (hdA.smul (h.isSpecialSpacelikeFrenetCurveOn.hasDerivAt_e0 hs)).add
    (hdB.smul (h.isSpecialSpacelikeFrenetCurveOn.hasDerivAt_e2 hs))
  have hev : (fun t ↦ eStar (f t) 0) =ᶠ[𝓝 s] ((A • fun t ↦ e t 0) + B • fun t ↦ e t 2) := by
    filter_upwards [hL_open.mem_nhds hs, h.eventuallyEq_mannheimOffsetFn hL_open hs] with t ht hαt
    have he0 := h.eStar_zero_eq hL_open ht
    rwa [hαt] at he0
  have heq := hlhs.unique (hrhs.congr_of_eventuallyEq hev)
  rw [smul_smul] at heq
  rw [heq]
  ext i
  simp only [A, B, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Pointwise curvature relation `k₁ s = -mannheimOffsetFn sc c e cStar f s * (μ₁ k₁ s ^ 2 +
μ₂ k₂ s ^ 2)` for any Mannheim mate pair on an open domain `L`. -/
theorem k₁_eq_neg_mannheimOffsetFn_mul
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    k₁ s = -mannheimOffsetFn sc c e cStar f s *
      (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2) := by
  set α := mannheimOffsetFn sc c e cStar f s
  have heq := congr_arg (fun v ↦ minkowskiInner v (e s 1)) (h.deriv_eStar_zero_comp_f_eq hL_open hs)
  have hB := h.isSpecialSpacelikeFrenetCurveOn.isPseudoOrthonormalFrame hs
  have hlhs : minkowskiInner ((deriv f s * k₁Star (f s)) • eStar (f s) 1) (e s 1) = 0 := by
    rw [minkowskiInner_def, signedInner_smul_left, ← minkowskiInner_def,
      h.minkowskiInner_eStar_one_e_one hs, mul_zero]
  have hrhs : minkowskiInner
      (deriv (fun t ↦ (1 + muSign sc 0 * α * k₁ t) / deriv f t) s • e s 0 +
        (((1 + muSign sc 0 * α * k₁ s) * k₁ s + muSign sc 1 * α * k₂ s ^ 2) / deriv f s) • e s 1 +
        deriv (fun t ↦ (α * k₂ t) / deriv f t) s • e s 2 +
        ((α * k₂ s * k₃ s) / deriv f s) • e s 3) (e s 1) =
      (((1 + muSign sc 0 * α * k₁ s) * k₁ s + muSign sc 1 * α * k₂ s ^ 2) / deriv f s) *
        frameSign sc 1 := by
    rw [minkowskiInner_def, signedInner_add_left, signedInner_add_left, signedInner_add_left,
      signedInner_smul_left, signedInner_smul_left, signedInner_smul_left, signedInner_smul_left,
      hB.signedInner_of_ne (by decide : (0 : Fin 4) ≠ 1),
      hB.signedInner_self 1,
      hB.signedInner_of_ne (by decide : (2 : Fin 4) ≠ 1),
      hB.signedInner_of_ne (by decide : (3 : Fin 4) ≠ 1)]
    ring
  rw [hlhs, hrhs] at heq
  have hdiv : ((1 + muSign sc 0 * α * k₁ s) * k₁ s + muSign sc 1 * α * k₂ s ^ 2) / deriv f s = 0 :=
    (mul_eq_zero.mp heq.symm).resolve_right ((isCausalSignVec_frameSign sc).ne_zero 1)
  have hnum : (1 + muSign sc 0 * α * k₁ s) * k₁ s + muSign sc 1 * α * k₂ s ^ 2 = 0 :=
    (div_eq_zero_iff.mp hdiv).resolve_right (h.deriv_f_ne_zero hs)
  linarith

/-- Nonvanishing `mannheimOffsetFn sc c e cStar f s ≠ 0` at every `s ∈ L` on an open domain `L`. -/
theorem mannheimOffsetFn_ne_zero
    (h : IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f) (hL_open : IsOpen L) {s : ℝ} (hs : s ∈ L) :
    mannheimOffsetFn sc c e cStar f s ≠ 0 := by
  intro h0
  have hk := h.k₁_eq_neg_mannheimOffsetFn_mul hL_open hs
  rw [h0, neg_zero, zero_mul] at hk
  exact h.isSpecialSpacelikeFrenetCurveOn.k₁_ne_zero hs hk

end IsGeneralizedMannheimMateOn

end OffsetCalculus

/-! ### 3. Curvature Relation of Generalized Spacelike Mannheim Curves and Causal Cases -/

section CurvatureRelation

/-- **Curvature relation with nonzero constant offset**: if a special spacelike Frenet curve `c` on
a preconnected open domain `L ⊆ ℝ` in $E_1^4$ is a generalized spacelike Mannheim curve, then there
exists a nonzero constant `α : ℝ` (`α ≠ 0`) such that
`k₁ s = -α * (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2)` for every `s ∈ L`. -/
theorem exists_ne_zero_curvature_relation_of_isGeneralizedMannheimCurveOn
    {sc : SpacelikeFrenetCase} {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ}
    {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    (hL_open : IsOpen L) (hL_conn : IsPreconnected L)
    (hM : IsGeneralizedMannheimCurveOn sc c e k₁ k₂ k₃ L) :
    ∃ α : ℝ, α ≠ 0 ∧ ∀ s ∈ L, k₁ s = -α * (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2) := by
  rcases hM with ⟨scStar, LStar, cStar, eStar, k₁Star, k₂Star, k₃Star, f, hMate⟩
  rcases L.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · exact ⟨1, one_ne_zero, fun _ hs ↦ False.elim hs⟩
  · refine ⟨mannheimOffsetFn sc c e cStar f s₀, hMate.mannheimOffsetFn_ne_zero hL_open hs₀,
      fun s hs ↦ ?_⟩
    rw [← hMate.mannheimOffsetFn_eq_of_isPreconnected hL_open hL_conn hs hs₀]
    exact hMate.k₁_eq_neg_mannheimOffsetFn_mul hL_open hs

/-- **Curvature characterization of generalized spacelike Mannheim curves**: if a special spacelike
Frenet curve `c` on a preconnected open domain `L ⊆ ℝ` in $E_1^4$ is a generalized spacelike
Mannheim curve, then there exists a constant `α : ℝ` such that
`k₁ s = -α * (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2)` for every `s ∈ L`. -/
theorem curvature_relation_of_isGeneralizedMannheimCurveOn
    {sc : SpacelikeFrenetCase} {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ}
    {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    (hL_open : IsOpen L) (hL_conn : IsPreconnected L)
    (hM : IsGeneralizedMannheimCurveOn sc c e k₁ k₂ k₃ L) :
    ∃ α : ℝ, ∀ s ∈ L, k₁ s = -α * (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2) := by
  obtain ⟨α, _, hα⟩ :=
    exists_ne_zero_curvature_relation_of_isGeneralizedMannheimCurveOn hL_open hL_conn hM
  exact ⟨α, hα⟩

/-- Curvature relation for generalized spacelike Mannheim curves in causal case `.timelikeFourth`
(`e₄` timelike, `μ₁ = μ₂ = -1`): `k₁ s = α * (k₁ s ^ 2 + k₂ s ^ 2)`. -/
theorem curvature_relation_timelikeFourth
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    (hL_open : IsOpen L) (hL_conn : IsPreconnected L)
    (hM : IsGeneralizedMannheimCurveOn .timelikeFourth c e k₁ k₂ k₃ L) :
    ∃ α : ℝ, ∀ s ∈ L, k₁ s = α * (k₁ s ^ 2 + k₂ s ^ 2) := by
  obtain ⟨α, hα⟩ := curvature_relation_of_isGeneralizedMannheimCurveOn hL_open hL_conn hM
  refine ⟨α, fun s hs ↦ ?_⟩
  have h := hα s hs
  simp only [muSign_timelikeFourth_zero, muSign_timelikeFourth_one] at h
  linarith

/-- Curvature relation for generalized spacelike Mannheim curves in causal case `.timelikeThird`
(`e₃` timelike, `μ₁ = -1`, `μ₂ = 1`): `k₁ s = α * (k₁ s ^ 2 - k₂ s ^ 2)`. -/
theorem curvature_relation_timelikeThird
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    (hL_open : IsOpen L) (hL_conn : IsPreconnected L)
    (hM : IsGeneralizedMannheimCurveOn .timelikeThird c e k₁ k₂ k₃ L) :
    ∃ α : ℝ, ∀ s ∈ L, k₁ s = α * (k₁ s ^ 2 - k₂ s ^ 2) := by
  obtain ⟨α, hα⟩ := curvature_relation_of_isGeneralizedMannheimCurveOn hL_open hL_conn hM
  refine ⟨α, fun s hs ↦ ?_⟩
  have h := hα s hs
  simp only [muSign_timelikeThird_zero, muSign_timelikeThird_one] at h
  linarith

/-- Curvature relation for generalized spacelike Mannheim curves in causal case `.timelikeSecond`
(`e₂` timelike, `μ₁ = μ₂ = 1`): `k₁ s = -α * (k₁ s ^ 2 + k₂ s ^ 2)`. -/
theorem curvature_relation_timelikeSecond
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    (hL_open : IsOpen L) (hL_conn : IsPreconnected L)
    (hM : IsGeneralizedMannheimCurveOn .timelikeSecond c e k₁ k₂ k₃ L) :
    ∃ α : ℝ, ∀ s ∈ L, k₁ s = -α * (k₁ s ^ 2 + k₂ s ^ 2) := by
  obtain ⟨α, hα⟩ := curvature_relation_of_isGeneralizedMannheimCurveOn hL_open hL_conn hM
  refine ⟨α, fun s hs ↦ ?_⟩
  have h := hα s hs
  simp only [muSign_timelikeSecond_zero, muSign_timelikeSecond_one] at h
  linarith

end CurvatureRelation

/-! ### 4. Normal Offset Curve Calculus and Converse Mannheim Mate Construction -/

section ConverseMate

/-- Constant-offset normal curve `s ↦ c s + α • e s 1` along the first normal vector field `e · 1`
at signed offset `α : ℝ`. -/
def mannheimOffsetCurve (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (α s : ℝ) : Fin 4 → ℝ :=
  c s + α • e s 1

/-- Definitional unfolding of `mannheimOffsetCurve`. -/
lemma mannheimOffsetCurve_def (c : ℝ → Fin 4 → ℝ) (e : ℝ → Fin 4 → Fin 4 → ℝ) (α : ℝ) :
    mannheimOffsetCurve c e α = fun s ↦ c s + α • e s 1 := rfl

/-- Pointwise evaluation formula `mannheimOffsetCurve c e α s = c s + α • e s 1`. -/
@[simp, grind =] lemma mannheimOffsetCurve_apply (c : ℝ → Fin 4 → ℝ)
    (e : ℝ → Fin 4 → Fin 4 → ℝ) (α s : ℝ) :
    mannheimOffsetCurve c e α s = c s + α • e s 1 := rfl

/-- Every point `mannheimOffsetCurve c e α s` lies on `firstNormalLine c e s`. -/
theorem mannheimOffsetCurve_mem_firstNormalLine (c : ℝ → Fin 4 → ℝ)
    (e : ℝ → Fin 4 → Fin 4 → ℝ) (α s : ℝ) :
    mannheimOffsetCurve c e α s ∈ firstNormalLine c e s :=
  mem_firstNormalLine_iff.mpr ⟨α, rfl⟩

/-- Smoothness (`ContDiffOn ℝ ∞`) of `mannheimOffsetCurve c e α` on `L` along a special spacelike
Frenet curve. -/
theorem contDiffOn_mannheimOffsetCurve {sc : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    (hC : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) (α : ℝ) :
    ContDiffOn ℝ ∞ (mannheimOffsetCurve c e α) L :=
  hC.contDiffOn_curve.add
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_const.mul
      (contDiffOn_pi.mp (hC.contDiffOn_frame 1) i))

/-- Derivative `HasDerivAt` of `mannheimOffsetCurve c e α` at `s ∈ L`:
`deriv (mannheimOffsetCurve c e α) s = (1 + μ₁ α k₁ s) • e s 0 + (α k₂ s) • e s 2`. -/
theorem hasDerivAt_mannheimOffsetCurve {sc : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    (hC : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) (α : ℝ) {s : ℝ} (hs : s ∈ L) :
    HasDerivAt (mannheimOffsetCurve c e α)
      ((1 + muSign sc 0 * α * k₁ s) • e s 0 + (α * k₂ s) • e s 2) s := by
  have heq : (1 + muSign sc 0 * α * k₁ s) • e s 0 + (α * k₂ s) • e s 2 =
      e s 0 + α • ((muSign sc 0 * k₁ s) • e s 0 + k₂ s • e s 2) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact (hC.hasDerivAt_curve hs).add ((hC.hasDerivAt_e1 hs).const_smul α)

/-- Pointwise velocity `deriv (mannheimOffsetCurve c e α) s` at `s ∈ L`. -/
theorem deriv_mannheimOffsetCurve {sc : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    (hC : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L) (α : ℝ) {s : ℝ} (hs : s ∈ L) :
    deriv (mannheimOffsetCurve c e α) s =
      (1 + muSign sc 0 * α * k₁ s) • e s 0 + (α * k₂ s) • e s 2 :=
  (hasDerivAt_mannheimOffsetCurve hC α hs).deriv

/-- Automatic nonvanishing `α ≠ 0` of any constant satisfying the Mannheim curvature relation on a
nonempty domain `s₀ ∈ L`. -/
theorem offset_ne_zero_of_curvature_relation {sc : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {α s₀ : ℝ} (hs₀ : s₀ ∈ L)
    (hC : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    (hk : ∀ s ∈ L, k₁ s = -α * (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2)) :
    α ≠ 0 := by
  intro hα
  have h0 := hk s₀ hs₀
  rw [hα, neg_zero, zero_mul] at h0
  exact hC.k₁_ne_zero hs₀ h0

/-- Exact quadratic speed simplification under the Mannheim curvature relation:
`minkowskiInner (deriv (mannheimOffsetCurve c e α) s) (deriv (mannheimOffsetCurve c e α) s) =
1 + muSign sc 0 * α * k₁ s`. -/
theorem minkowskiInner_deriv_mannheimOffsetCurve {sc : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {α : ℝ} (hC : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    (hk : ∀ s ∈ L, k₁ s = -α * (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2))
    {s : ℝ} (hs : s ∈ L) :
    minkowskiInner (deriv (mannheimOffsetCurve c e α) s)
      (deriv (mannheimOffsetCurve c e α) s) = 1 + muSign sc 0 * α * k₁ s := by
  have hB := hC.isPseudoOrthonormalFrame hs
  have hv : deriv (mannheimOffsetCurve c e α) s =
      (1 + muSign sc 0 * α * k₁ s) • e s 0 + (0 : ℝ) • e s 1 + (α * k₂ s) • e s 2 := by
    rw [deriv_mannheimOffsetCurve hC α hs, zero_smul, add_zero]
  rw [hv, minkowskiInner_combo3_self hB, frameSign_two_eq_mul_muSign]
  linear_combination (muSign sc 0 * α) * hk s hs

/-- Under the Mannheim curvature relation, `mannheimOffsetCurve c e α` is spacelike on `L` if and
only if `0 < 1 + muSign sc 0 * α * k₁ s` for all `s ∈ L`. -/
theorem isSpacelikeCurveOn_mannheimOffsetCurve_iff {sc : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {α : ℝ} (hC : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    (hk : ∀ s ∈ L, k₁ s = -α * (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2)) :
    IsSpacelikeCurveOn (mannheimOffsetCurve c e α) L ↔
      ∀ s ∈ L, 0 < 1 + muSign sc 0 * α * k₁ s :=
  forall₂_congr fun _ hs ↦ by rw [minkowskiInner_deriv_mannheimOffsetCurve hC hk hs]

/-- Minkowski speed identity `minkowskiNorm (deriv (mannheimOffsetCurve c e α) s) =
Real.sqrt |1 + muSign sc 0 * α * k₁ s|` under the Mannheim curvature relation. -/
theorem minkowskiNorm_deriv_mannheimOffsetCurve {sc : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {α : ℝ} (hC : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    (hk : ∀ s ∈ L, k₁ s = -α * (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2))
    {s : ℝ} (hs : s ∈ L) :
    minkowskiNorm (deriv (mannheimOffsetCurve c e α) s) =
      Real.sqrt |1 + muSign sc 0 * α * k₁ s| := by
  rw [minkowskiNorm_def, signedNorm_def, ← minkowskiInner_def,
    minkowskiInner_deriv_mannheimOffsetCurve hC hk hs]

/-- Minkowski speed of `mannheimOffsetCurve` in causal case `.timelikeFourth` (`e₄` timelike):
`Real.sqrt |1 - α * k₁ s|`. -/
theorem minkowskiNorm_deriv_mannheimOffsetCurve_timelikeFourth
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {α : ℝ} (hC : IsSpecialSpacelikeFrenetCurveOn .timelikeFourth c e k₁ k₂ k₃ L)
    (hk : ∀ s ∈ L,
      k₁ s = -α * (muSign .timelikeFourth 0 * k₁ s ^ 2 + muSign .timelikeFourth 1 * k₂ s ^ 2))
    {s : ℝ} (hs : s ∈ L) :
    minkowskiNorm (deriv (mannheimOffsetCurve c e α) s) = Real.sqrt |1 - α * k₁ s| := by
  rw [minkowskiNorm_deriv_mannheimOffsetCurve hC hk hs]
  congr 1; congr 1; simp [muSign_timelikeFourth_zero]; ring

/-- Minkowski speed of `mannheimOffsetCurve` in causal case `.timelikeThird` (`e₃` timelike):
`Real.sqrt |1 - α * k₁ s|`. -/
theorem minkowskiNorm_deriv_mannheimOffsetCurve_timelikeThird
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {α : ℝ} (hC : IsSpecialSpacelikeFrenetCurveOn .timelikeThird c e k₁ k₂ k₃ L)
    (hk : ∀ s ∈ L,
      k₁ s = -α * (muSign .timelikeThird 0 * k₁ s ^ 2 + muSign .timelikeThird 1 * k₂ s ^ 2))
    {s : ℝ} (hs : s ∈ L) :
    minkowskiNorm (deriv (mannheimOffsetCurve c e α) s) = Real.sqrt |1 - α * k₁ s| := by
  rw [minkowskiNorm_deriv_mannheimOffsetCurve hC hk hs]
  congr 1; congr 1; simp [muSign_timelikeThird_zero]; ring

/-- Minkowski speed of `mannheimOffsetCurve` in causal case `.timelikeSecond` (`e₂` timelike):
`Real.sqrt |1 + α * k₁ s|`. -/
theorem minkowskiNorm_deriv_mannheimOffsetCurve_timelikeSecond
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {α : ℝ} (hC : IsSpecialSpacelikeFrenetCurveOn .timelikeSecond c e k₁ k₂ k₃ L)
    (hk : ∀ s ∈ L,
      k₁ s = -α * (muSign .timelikeSecond 0 * k₁ s ^ 2 + muSign .timelikeSecond 1 * k₂ s ^ 2))
    {s : ℝ} (hs : s ∈ L) :
    minkowskiNorm (deriv (mannheimOffsetCurve c e α) s) = Real.sqrt |1 + α * k₁ s| := by
  rw [minkowskiNorm_deriv_mannheimOffsetCurve hC hk hs]
  congr 1; congr 1; simp [muSign_timelikeSecond_zero]

/-- **Converse generalized spacelike Mannheim mate construction (general reparametrization)**: if
`c` is a special spacelike Frenet curve on an open domain `L ⊆ ℝ` whose curvatures satisfy
`k₁ s = -α * (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2)` on `L`, and `cStar` is a special
spacelike Frenet curve on `LStar` related to the offset curve via `cStar (f s) = c s + α • e s 1`
for a $C^\infty$ bijection `f : L → LStar` with nowhere-vanishing derivative, then `c` and `cStar`
form a generalized spacelike Mannheim mate pair via `f`. -/
theorem isGeneralizedMannheimMateOn_of_offset_eq {sc scStar : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {cStar : ℝ → Fin 4 → ℝ} {eStar : ℝ → Fin 4 → Fin 4 → ℝ}
    {k₁Star k₂Star k₃Star : ℝ → ℝ} {LStar : Set ℝ} {f : ℝ → ℝ} {α : ℝ}
    (hL_open : IsOpen L)
    (hC : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    (hStar : IsSpecialSpacelikeFrenetCurveOn scStar cStar eStar k₁Star k₂Star k₃Star LStar)
    (hf_smooth : ContDiffOn ℝ ∞ f L)
    (hf_bij : Set.BijOn f L LStar)
    (hf_deriv : ∀ s ∈ L, deriv f s ≠ 0)
    (hoffset : ∀ s ∈ L, cStar (f s) = c s + α • e s 1)
    (hk : ∀ s ∈ L, k₁ s = -α * (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2)) :
    IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      cStar eStar k₁Star k₂Star k₃Star LStar f := by
  have hmem : ∀ s ∈ L, cStar (f s) ∈ firstNormalLine c e s :=
    fun s hs ↦ mem_firstNormalLine_iff.mpr ⟨α, hoffset s hs⟩
  refine ⟨hC, hStar, hf_smooth, hf_bij, hf_deriv, hmem, fun s hs ↦ ?_⟩
  rw [firstNormalLine_le_secondThirdNormalPlane_iff_of_mem (hmem s hs)]
  have hdf_cd : ContDiffOn ℝ ∞ (deriv f) L := hf_smooth.deriv_of_isOpen hL_open (by simp)
  have heStar0 : ∀ t ∈ L, eStar (f t) 0 =
      ((1 + muSign sc 0 * α * k₁ t) / deriv f t) • e t 0 +
        ((α * k₂ t) / deriv f t) • e t 2 := by
    intro t ht
    have hdf_t : HasDerivAt f (deriv f t) t :=
      ((hf_smooth.contDiffAt (hL_open.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have hlhs : HasDerivAt (fun r ↦ cStar (f r)) (deriv f t • eStar (f t) 0) t :=
      (hStar.hasDerivAt_curve (hf_bij.mapsTo ht)).scomp t hdf_t
    have hev : (fun r ↦ cStar (f r)) =ᶠ[𝓝 t] mannheimOffsetCurve c e α :=
      Filter.eventually_of_mem (hL_open.mem_nhds ht) fun r hr ↦ hoffset r hr
    have heq := hlhs.unique ((hasDerivAt_mannheimOffsetCurve hC α ht).congr_of_eventuallyEq hev)
    have hmul := congr_arg ((deriv f t)⁻¹ • ·) heq
    rw [inv_smul_smul₀ (hf_deriv t ht), smul_add, smul_smul, smul_smul] at hmul
    simpa [div_eq_inv_mul, mul_comm] using hmul
  have horth0 : minkowskiInner (eStar (f s) 0) (e s 1) = 0 := by
    have hB := hC.isPseudoOrthonormalFrame hs
    rw [heStar0 s hs, minkowskiInner_def, signedInner_add_left,
      signedInner_smul_left, signedInner_smul_left,
      hB.signedInner_of_ne (by decide : (0 : Fin 4) ≠ 1),
      hB.signedInner_of_ne (by decide : (2 : Fin 4) ≠ 1)]
    ring
  have horth1 : minkowskiInner (eStar (f s) 1) (e s 1) = 0 := by
    have hdf_s : HasDerivAt f (deriv f s) s :=
      ((hf_smooth.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hlhs : HasDerivAt (fun t ↦ eStar (f t) 0)
        (deriv f s • (k₁Star (f s) • eStar (f s) 1)) s :=
      (hStar.hasDerivAt_e0 (hf_bij.mapsTo hs)).scomp s hdf_s
    let A : ℝ → ℝ := fun t ↦ (1 + muSign sc 0 * α * k₁ t) / deriv f t
    let B : ℝ → ℝ := fun t ↦ (α * k₂ t) / deriv f t
    have hA_cd : ContDiffOn ℝ ∞ A L :=
      (contDiffOn_const.add (contDiffOn_const.mul hC.contDiffOn_k₁)).div hdf_cd hf_deriv
    have hB_cd : ContDiffOn ℝ ∞ B L := (contDiffOn_const.mul hC.contDiffOn_k₂).div hdf_cd hf_deriv
    have hdA : HasDerivAt A (deriv A s) s :=
      ((hA_cd.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hdB : HasDerivAt B (deriv B s) s :=
      ((hB_cd.contDiffAt (hL_open.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
    have hrhs := (hdA.smul (hC.hasDerivAt_e0 hs)).add (hdB.smul (hC.hasDerivAt_e2 hs))
    have hev : (fun t ↦ eStar (f t) 0) =ᶠ[𝓝 s] ((A • fun t ↦ e t 0) + B • fun t ↦ e t 2) :=
      Filter.eventually_of_mem (hL_open.mem_nhds hs) heStar0
    have hdeq := congr_arg (fun v ↦ minkowskiInner v (e s 1))
      (hlhs.unique (hrhs.congr_of_eventuallyEq hev))
    have hB := hC.isPseudoOrthonormalFrame hs
    rw [smul_smul, minkowskiInner_def, signedInner_smul_left, ← minkowskiInner_def] at hdeq
    have hrhs_in : minkowskiInner
        ((A s • k₁ s • e s 1 + deriv A s • e s 0) +
          (B s • ((muSign sc 1 * k₂ s) • e s 1 + k₃ s • e s 3) + deriv B s • e s 2)) (e s 1) =
        (((1 + muSign sc 0 * α * k₁ s) * k₁ s + muSign sc 1 * α * k₂ s ^ 2) / deriv f s) *
          frameSign sc 1 := by
      rw [minkowskiInner_def]
      simp only [A, B, signedInner_add_left, signedInner_smul_left,
        hB.signedInner_of_ne (by decide : (0 : Fin 4) ≠ 1),
        hB.signedInner_self 1,
        hB.signedInner_of_ne (by decide : (2 : Fin 4) ≠ 1),
        hB.signedInner_of_ne (by decide : (3 : Fin 4) ≠ 1)]
      ring
    have hnum_zero : (1 + muSign sc 0 * α * k₁ s) * k₁ s + muSign sc 1 * α * k₂ s ^ 2 = 0 := by
      have hk_s := hk s hs; linarith
    rw [hrhs_in, hnum_zero, zero_div, zero_mul] at hdeq
    exact (mul_eq_zero.mp hdeq).resolve_left
      (mul_ne_zero (hf_deriv s hs) (hStar.k₁_ne_zero (hf_bij.mapsTo hs)))
  have hBStar := hStar.isPseudoOrthonormalFrame (hf_bij.mapsTo hs)
  have hexp := eq_sum_dualOneForm_smul isCausalSignVec_minkowski13Sign hBStar (e s 1)
  rw [Fin.sum_univ_four] at hexp
  have hc0 : dualOneForm minkowski13Sign (frameSign scStar) (eStar (f s)) 0 (e s 1) = 0 := by
    rw [dualOneForm_apply, ← minkowskiInner_def, minkowskiInner_comm, horth0, mul_zero]
  have hc1 : dualOneForm minkowski13Sign (frameSign scStar) (eStar (f s)) 1 (e s 1) = 0 := by
    rw [dualOneForm_apply, ← minkowskiInner_def, minkowskiInner_comm, horth1, mul_zero]
  rw [hc0, hc1, zero_smul, zero_add, zero_smul, zero_add] at hexp
  exact Submodule.mem_span_pair.mpr ⟨_, _, hexp.symm⟩

/-- **Converse generalized spacelike Mannheim mate theorem (canonical arc-length
reparametrization)**: if `c` is a special spacelike Frenet curve on a nonempty open convex domain
`L ⊆ ℝ` (`s₀ ∈ L`) whose curvatures satisfy
`k₁ s = -α * (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2)` on `L`, and the spacelike offset
curve `mannheimOffsetCurve c e α` has unit-speed reparametrization
`unitSpeedReparam (mannheimOffsetCurve c e α) L s₀` admitting a special spacelike Frenet frame on
`arcLengthMap (mannheimOffsetCurve c e α) s₀ '' L`, then `unitSpeedReparam (mannheimOffsetCurve c e
α) L s₀` is a generalized spacelike Mannheim mate curve of `c` via
`arcLengthMap (mannheimOffsetCurve c e α) s₀`. -/
theorem isGeneralizedMannheimMateOn_unitSpeedReparam_mannheimOffsetCurve
    {sc scStar : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {eStar : ℝ → Fin 4 → Fin 4 → ℝ} {k₁Star k₂Star k₃Star : ℝ → ℝ}
    {α s₀ : ℝ}
    (hL_open : IsOpen L) (hL_conv : Convex ℝ L) (hs₀ : s₀ ∈ L)
    (hC : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    (hk : ∀ s ∈ L, k₁ s = -α * (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2))
    (hspace : IsSpacelikeCurveOn (mannheimOffsetCurve c e α) L)
    (hStar : IsSpecialSpacelikeFrenetCurveOn scStar
      (unitSpeedReparam (mannheimOffsetCurve c e α) L s₀) eStar k₁Star k₂Star k₃Star
      (arcLengthMap (mannheimOffsetCurve c e α) s₀ '' L)) :
    IsGeneralizedMannheimMateOn sc scStar c e k₁ k₂ k₃ L
      (unitSpeedReparam (mannheimOffsetCurve c e α) L s₀) eStar k₁Star k₂Star k₃Star
      (arcLengthMap (mannheimOffsetCurve c e α) s₀ '' L)
      (arcLengthMap (mannheimOffsetCurve c e α) s₀) := by
  have hγ_smooth := contDiffOn_mannheimOffsetCurve hC α
  refine isGeneralizedMannheimMateOn_of_offset_eq hL_open hC hStar
    (contDiffOn_arcLengthMap hL_open hL_conv hs₀ hγ_smooth hspace)
    (bijOn_arcLengthMap hL_open hL_conv hs₀ hγ_smooth hspace)
    (fun s hs ↦ ?_)
    (fun s hs ↦ unitSpeedReparam_arcLengthMap hL_open hL_conv hs₀ hγ_smooth hspace hs)
    hk
  rw [deriv_arcLengthMap hL_open hL_conv hs₀ hγ_smooth hs]
  exact (minkowskiNorm_deriv_pos_of_isSpacelikeCurveOn hspace hs).ne'

/-- Corollary: under the hypotheses of the canonical arc-length converse mate theorem, `c` is a
generalized spacelike Mannheim curve on `L`. -/
theorem isGeneralizedMannheimCurveOn_of_mannheimOffsetCurve
    {sc scStar : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {eStar : ℝ → Fin 4 → Fin 4 → ℝ} {k₁Star k₂Star k₃Star : ℝ → ℝ}
    {α s₀ : ℝ}
    (hL_open : IsOpen L) (hL_conv : Convex ℝ L) (hs₀ : s₀ ∈ L)
    (hC : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    (hk : ∀ s ∈ L, k₁ s = -α * (muSign sc 0 * k₁ s ^ 2 + muSign sc 1 * k₂ s ^ 2))
    (hspace : IsSpacelikeCurveOn (mannheimOffsetCurve c e α) L)
    (hStar : IsSpecialSpacelikeFrenetCurveOn scStar
      (unitSpeedReparam (mannheimOffsetCurve c e α) L s₀) eStar k₁Star k₂Star k₃Star
      (arcLengthMap (mannheimOffsetCurve c e α) s₀ '' L)) :
    IsGeneralizedMannheimCurveOn sc c e k₁ k₂ k₃ L :=
  (isGeneralizedMannheimMateOn_unitSpeedReparam_mannheimOffsetCurve hL_open hL_conv hs₀ hC hk
    hspace hStar).isGeneralizedMannheimCurveOn

/-- Explicit unit tangent formula along the canonical arc-length mate curve:
`eStar (arcLengthMap (mannheimOffsetCurve c e α) s₀ s) 0 =
((1 + μ₁ α k₁ s) / √|1 + μ₁ α k₁ s|) • e s 0 + ((α k₂ s) / √|1 + μ₁ α k₁ s|) • e s 2`. -/
theorem eStar_zero_arcLengthMap_mannheimOffsetCurve
    {sc scStar : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {eStar : ℝ → Fin 4 → Fin 4 → ℝ} {k₁Star k₂Star k₃Star : ℝ → ℝ}
    {α s₀ s : ℝ}
    (hL_open : IsOpen L) (hL_conv : Convex ℝ L) (hs₀ : s₀ ∈ L)
    (hC : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    (hk : ∀ t ∈ L, k₁ t = -α * (muSign sc 0 * k₁ t ^ 2 + muSign sc 1 * k₂ t ^ 2))
    (hspace : IsSpacelikeCurveOn (mannheimOffsetCurve c e α) L)
    (hStar : IsSpecialSpacelikeFrenetCurveOn scStar
      (unitSpeedReparam (mannheimOffsetCurve c e α) L s₀) eStar k₁Star k₂Star k₃Star
      (arcLengthMap (mannheimOffsetCurve c e α) s₀ '' L))
    (hs : s ∈ L) :
    eStar (arcLengthMap (mannheimOffsetCurve c e α) s₀ s) 0 =
      ((1 + muSign sc 0 * α * k₁ s) / Real.sqrt |1 + muSign sc 0 * α * k₁ s|) • e s 0 +
        ((α * k₂ s) / Real.sqrt |1 + muSign sc 0 * α * k₁ s|) • e s 2 := by
  have hMate := isGeneralizedMannheimMateOn_unitSpeedReparam_mannheimOffsetCurve hL_open hL_conv
    hs₀ hC hk hspace hStar
  have hγ_smooth := contDiffOn_mannheimOffsetCurve hC α
  have hα_eq : mannheimOffsetFn sc c e
      (unitSpeedReparam (mannheimOffsetCurve c e α) L s₀)
      (arcLengthMap (mannheimOffsetCurve c e α) s₀) s = α :=
    ((hMate.cStar_f_eq_add_smul_iff hs).mp
      (unitSpeedReparam_arcLengthMap hL_open hL_conv hs₀ hγ_smooth hspace hs)).symm
  have hdf_eq : deriv (arcLengthMap (mannheimOffsetCurve c e α) s₀) s =
      Real.sqrt |1 + muSign sc 0 * α * k₁ s| := by
    rw [deriv_arcLengthMap hL_open hL_conv hs₀ hγ_smooth hs,
      minkowskiNorm_deriv_mannheimOffsetCurve hC hk hs]
  have he0 := hMate.eStar_zero_eq hL_open hs
  rwa [hα_eq, hdf_eq] at he0

/-- Explicit second-derivative Frenet expansion along the canonical arc-length mate curve, with
first-leg coefficient `deriv (fun t ↦ √|1 + μ₁ α k₁ t|) s` (using `1 + μ₁ α k₁ t > 0` from
`hspace`). -/
theorem deriv_eStar_zero_arcLengthMap_mannheimOffsetCurve
    {sc scStar : SpacelikeFrenetCase}
    {c : ℝ → Fin 4 → ℝ} {e : ℝ → Fin 4 → Fin 4 → ℝ} {k₁ k₂ k₃ : ℝ → ℝ} {L : Set ℝ}
    {eStar : ℝ → Fin 4 → Fin 4 → ℝ} {k₁Star k₂Star k₃Star : ℝ → ℝ}
    {α s₀ s : ℝ}
    (hL_open : IsOpen L) (hL_conv : Convex ℝ L) (hs₀ : s₀ ∈ L)
    (hC : IsSpecialSpacelikeFrenetCurveOn sc c e k₁ k₂ k₃ L)
    (hk : ∀ t ∈ L, k₁ t = -α * (muSign sc 0 * k₁ t ^ 2 + muSign sc 1 * k₂ t ^ 2))
    (hspace : IsSpacelikeCurveOn (mannheimOffsetCurve c e α) L)
    (hStar : IsSpecialSpacelikeFrenetCurveOn scStar
      (unitSpeedReparam (mannheimOffsetCurve c e α) L s₀) eStar k₁Star k₂Star k₃Star
      (arcLengthMap (mannheimOffsetCurve c e α) s₀ '' L))
    (hs : s ∈ L) :
    let f := arcLengthMap (mannheimOffsetCurve c e α) s₀
    (deriv f s * k₁Star (f s)) • eStar (f s) 1 =
      deriv (fun t ↦ Real.sqrt |1 + muSign sc 0 * α * k₁ t|) s • e s 0 +
      (((1 + muSign sc 0 * α * k₁ s) * k₁ s + muSign sc 1 * α * k₂ s ^ 2) /
        Real.sqrt |1 + muSign sc 0 * α * k₁ s|) • e s 1 +
      deriv (fun t ↦ (α * k₂ t) / Real.sqrt |1 + muSign sc 0 * α * k₁ t|) s • e s 2 +
      ((α * k₂ s * k₃ s) / Real.sqrt |1 + muSign sc 0 * α * k₁ s|) • e s 3 := by
  intro f
  have hMate := isGeneralizedMannheimMateOn_unitSpeedReparam_mannheimOffsetCurve hL_open hL_conv
    hs₀ hC hk hspace hStar
  have hγ_smooth := contDiffOn_mannheimOffsetCurve hC α
  have hα_eq : mannheimOffsetFn sc c e
      (unitSpeedReparam (mannheimOffsetCurve c e α) L s₀) f s = α :=
    ((hMate.cStar_f_eq_add_smul_iff hs).mp
      (unitSpeedReparam_arcLengthMap hL_open hL_conv hs₀ hγ_smooth hspace hs)).symm
  have hdf_on : ∀ t ∈ L, deriv f t = Real.sqrt |1 + muSign sc 0 * α * k₁ t| := fun t ht ↦ by
    rw [deriv_arcLengthMap hL_open hL_conv hs₀ hγ_smooth ht,
      minkowskiNorm_deriv_mannheimOffsetCurve hC hk ht]
  have hpos_on : ∀ t ∈ L, 0 < 1 + muSign sc 0 * α * k₁ t :=
    (isSpacelikeCurveOn_mannheimOffsetCurve_iff hC hk).mp hspace
  have hd1 : deriv (fun t ↦ (1 + muSign sc 0 * α * k₁ t) / deriv f t) s =
      deriv (fun t ↦ Real.sqrt |1 + muSign sc 0 * α * k₁ t|) s := by
    refine Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (hL_open.mem_nhds hs) fun t ht ↦ ?_)
    dsimp only
    have hp := hpos_on t ht
    rw [hdf_on t ht, abs_of_pos hp, Real.div_sqrt]
  have hd2 : deriv (fun t ↦ (α * k₂ t) / deriv f t) s =
      deriv (fun t ↦ (α * k₂ t) / Real.sqrt |1 + muSign sc 0 * α * k₁ t|) s :=
    Filter.EventuallyEq.deriv_eq
      (Filter.eventually_of_mem (hL_open.mem_nhds hs) fun t ht ↦ by dsimp only; rw [hdf_on t ht])
  have heq := hMate.deriv_eStar_zero_comp_f_eq hL_open hs
  dsimp only at heq
  change (deriv f s * k₁Star (f s)) • eStar (f s) 1 = _ at heq
  rw [hα_eq, hd1, hd2] at heq
  rw [heq, hdf_on s hs]

end ConverseMate

/-! ### 5. Global Intended-Domain Non-Vacuity Witness on `Set.univ` -/

section NonVacuity

private noncomputable def lorentzHelix (a b w lam s : ℝ) : Fin 4 → ℝ
  | 0 => a * Real.cosh (w * s)
  | 1 => a * Real.sinh (w * s)
  | 2 => b * Real.cos (lam * s)
  | 3 => b * Real.sin (lam * s)

private noncomputable def lorentzHelixFrame
    (p₀ q₀ p₁ q₁ p₂ q₂ p₃ q₃ w lam s : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0, 0 => p₀ * Real.sinh (w * s)
  | 0, 1 => p₀ * Real.cosh (w * s)
  | 0, 2 => -q₀ * Real.sin (lam * s)
  | 0, 3 => q₀ * Real.cos (lam * s)
  | 1, 0 => p₁ * Real.cosh (w * s)
  | 1, 1 => p₁ * Real.sinh (w * s)
  | 1, 2 => -q₁ * Real.cos (lam * s)
  | 1, 3 => -q₁ * Real.sin (lam * s)
  | 2, 0 => p₂ * Real.sinh (w * s)
  | 2, 1 => p₂ * Real.cosh (w * s)
  | 2, 2 => q₂ * Real.sin (lam * s)
  | 2, 3 => -q₂ * Real.cos (lam * s)
  | 3, 0 => p₃ * Real.cosh (w * s)
  | 3, 1 => p₃ * Real.sinh (w * s)
  | 3, 2 => q₃ * Real.cos (lam * s)
  | 3, 3 => q₃ * Real.sin (lam * s)

private lemma hasDerivAt_cosh_lin (a b s : ℝ) :
    HasDerivAt (fun t ↦ a * Real.cosh (b * t)) (a * b * Real.sinh (b * s)) s := by
  convert (((hasDerivAt_id' s).const_mul b).cosh).const_mul a using 1; ring

private lemma hasDerivAt_sinh_lin (a b s : ℝ) :
    HasDerivAt (fun t ↦ a * Real.sinh (b * t)) (a * b * Real.cosh (b * s)) s := by
  convert (((hasDerivAt_id' s).const_mul b).sinh).const_mul a using 1; ring

private lemma hasDerivAt_cos_lin (a b s : ℝ) :
    HasDerivAt (fun t ↦ a * Real.cos (b * t)) (-(a * b) * Real.sin (b * s)) s := by
  convert (((hasDerivAt_id' s).const_mul b).cos).const_mul a using 1; ring

private lemma hasDerivAt_sin_lin (a b s : ℝ) :
    HasDerivAt (fun t ↦ a * Real.sin (b * t)) (a * b * Real.cos (b * s)) s := by
  convert (((hasDerivAt_id' s).const_mul b).sin).const_mul a using 1; ring

private lemma isSpecialSpacelikeFrenetCurveOn_lorentzHelix
    (sc : SpacelikeFrenetCase)
    (a b w lam p₀ q₀ p₁ q₁ p₂ q₂ p₃ q₃ κ₁ κ₂ κ₃ : ℝ)
    (hn0 : p₀ ^ 2 + q₀ ^ 2 = 1)
    (hn1 : -p₁ ^ 2 + q₁ ^ 2 = frameSign sc 1)
    (hn2 : p₂ ^ 2 + q₂ ^ 2 = frameSign sc 2)
    (hn3 : -p₃ ^ 2 + q₃ ^ 2 = frameSign sc 3)
    (ho02 : p₀ * p₂ - q₀ * q₂ = 0)
    (ho13 : -p₁ * p₃ - q₁ * q₃ = 0)
    (hdet : -(p₀ * q₂ + p₂ * q₀) * (p₁ * q₃ + p₃ * q₁) = 1)
    (hκ : 0 < κ₁ ∧ 0 < κ₂ ∧ κ₃ ≠ 0)
    (hc_d : a * w = p₀ ∧ b * lam = q₀)
    (he0_d : p₀ * w = κ₁ * p₁ ∧ q₀ * lam = κ₁ * q₁)
    (he1_d : p₁ * w = muSign sc 0 * κ₁ * p₀ + κ₂ * p₂ ∧
      q₁ * lam = -muSign sc 0 * κ₁ * q₀ + κ₂ * q₂)
    (he2_d : p₂ * w = muSign sc 1 * κ₂ * p₁ + κ₃ * p₃ ∧
      q₂ * lam = -muSign sc 1 * κ₂ * q₁ + κ₃ * q₃)
    (he3_d : p₃ * w = muSign sc 2 * κ₃ * p₂ ∧ -q₃ * lam = muSign sc 2 * κ₃ * q₂) :
    IsSpecialSpacelikeFrenetCurveOn sc (lorentzHelix a b w lam)
      (lorentzHelixFrame p₀ q₀ p₁ q₁ p₂ q₂ p₃ q₃ w lam)
      (fun _ ↦ κ₁) (fun _ ↦ κ₂) (fun _ ↦ κ₃) Set.univ := by
  refine ⟨contDiffOn_pi.mpr fun j ↦ by fin_cases j <;> dsimp only [lorentzHelix] <;> fun_prop,
    fun i ↦ contDiffOn_pi.mpr fun j ↦ by
      fin_cases i <;> fin_cases j <;> dsimp only [lorentzHelixFrame] <;> fun_prop,
    contDiffOn_const, contDiffOn_const, contDiffOn_const,
    fun s _ ↦ ⟨isCausalSignVec_frameSign sc, fun u v ↦ ?_⟩,
    fun s _ ↦ ?_, fun _ _ ↦ hκ,
    fun s _ ↦ ?_, fun s _ ↦ ?_, fun s _ ↦ ?_, fun s _ ↦ ?_, fun s _ ↦ ?_⟩
  · have hch := Real.cosh_sq_sub_sinh_sq (w * s)
    have hcs := Real.sin_sq_add_cos_sq (lam * s)
    have hf0 := frameSign_zero sc
    rw [← minkowskiInner_def, minkowskiInner_apply]
    fin_cases u <;> fin_cases v <;> dsimp only [lorentzHelixFrame] <;>
      try solve | (rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]; ring)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; change _ = frameSign sc 0
      linear_combination p₀ ^ 2 * hch + q₀ ^ 2 * hcs + hn0 - hf0
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
      linear_combination p₀ * p₂ * hch - q₀ * q₂ * hcs + ho02
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; change _ = frameSign sc 1
      linear_combination -p₁ ^ 2 * hch + q₁ ^ 2 * hcs + hn1
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
      linear_combination -p₁ * p₃ * hch - q₁ * q₃ * hcs + ho13
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
      linear_combination p₀ * p₂ * hch - q₀ * q₂ * hcs + ho02
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; change _ = frameSign sc 2
      linear_combination p₂ ^ 2 * hch + q₂ ^ 2 * hcs + hn2
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
      linear_combination -p₁ * p₃ * hch - q₁ * q₃ * hcs + ho13
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; change _ = frameSign sc 3
      linear_combination -p₃ ^ 2 * hch + q₃ ^ 2 * hcs + hn3
  · have hch := Real.cosh_sq_sub_sinh_sq (w * s)
    have hcs := Real.sin_sq_add_cos_sq (lam * s)
    let B := lorentzHelixFrame p₀ q₀ p₁ q₁ p₂ q₂ p₃ q₃ w lam s
    have hB_eq : Matrix.of B = Matrix.of ![B 0, B 1, B 2, B 3] := by
      ext i j; fin_cases i <;> rfl
    change (Matrix.of B).det = 1
    rw [hB_eq]
    change Matrix.det ![B 0, B 1, B 2, B 3] = 1
    rw [← signedInner_signedCross4 isCausalSignVec_minkowski13Sign (B 1) (B 2) (B 3) (B 0),
      ← minkowskiInner_def, minkowskiInner_apply]
    simp only [signedCross4_apply_zero, signedCross4_apply_one, signedCross4_apply_two,
      signedCross4_apply_three, minkowski13Sign_zero, minkowski13Sign_one, minkowski13Sign_two,
      minkowski13Sign_three]
    dsimp only [B, lorentzHelixFrame]
    linear_combination -(p₀ * q₂ + p₂ * q₀) * (p₁ * q₃ + p₃ * q₁) *
      (hch * (Real.sin (lam * s) ^ 2 + Real.cos (lam * s) ^ 2) + hcs) + hdet
  · refine hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases j <;> dsimp only [lorentzHelix, lorentzHelixFrame]
    · rw [← hc_d.1]; exact hasDerivAt_cosh_lin a w s
    · rw [← hc_d.1]; exact hasDerivAt_sinh_lin a w s
    · have h := hasDerivAt_cos_lin b lam s; rwa [hc_d.2] at h
    · rw [← hc_d.2]; exact hasDerivAt_sin_lin b lam s
  · refine hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases j <;> dsimp only [lorentzHelixFrame, Pi.smul_apply]
    · convert hasDerivAt_sinh_lin p₀ w s using 1
      simp only [smul_eq_mul]; linear_combination -Real.cosh (w * s) * he0_d.1
    · convert hasDerivAt_cosh_lin p₀ w s using 1
      simp only [smul_eq_mul]; linear_combination -Real.sinh (w * s) * he0_d.1
    · convert hasDerivAt_sin_lin (-q₀) lam s using 1
      simp only [smul_eq_mul]; linear_combination Real.cos (lam * s) * he0_d.2
    · convert hasDerivAt_cos_lin q₀ lam s using 1
      simp only [smul_eq_mul]; linear_combination Real.sin (lam * s) * he0_d.2
  · refine hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases j <;> dsimp only [lorentzHelixFrame, Pi.add_apply, Pi.smul_apply]
    · convert hasDerivAt_cosh_lin p₁ w s using 1
      simp only [smul_eq_mul]; linear_combination -Real.sinh (w * s) * he1_d.1
    · convert hasDerivAt_sinh_lin p₁ w s using 1
      simp only [smul_eq_mul]; linear_combination -Real.cosh (w * s) * he1_d.1
    · convert hasDerivAt_cos_lin (-q₁) lam s using 1
      simp only [smul_eq_mul]; linear_combination -Real.sin (lam * s) * he1_d.2
    · convert hasDerivAt_sin_lin (-q₁) lam s using 1
      simp only [smul_eq_mul]; linear_combination Real.cos (lam * s) * he1_d.2
  · refine hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases j <;> dsimp only [lorentzHelixFrame, Pi.add_apply, Pi.smul_apply]
    · convert hasDerivAt_sinh_lin p₂ w s using 1
      simp only [smul_eq_mul]; linear_combination -Real.cosh (w * s) * he2_d.1
    · convert hasDerivAt_cosh_lin p₂ w s using 1
      simp only [smul_eq_mul]; linear_combination -Real.sinh (w * s) * he2_d.1
    · convert hasDerivAt_sin_lin q₂ lam s using 1
      simp only [smul_eq_mul]; linear_combination -Real.cos (lam * s) * he2_d.2
    · convert hasDerivAt_cos_lin (-q₂) lam s using 1
      simp only [smul_eq_mul]; linear_combination -Real.sin (lam * s) * he2_d.2
  · refine hasDerivAt_pi.mpr fun j ↦ ?_
    fin_cases j <;> dsimp only [lorentzHelixFrame, Pi.smul_apply]
    · convert hasDerivAt_cosh_lin p₃ w s using 1
      simp only [smul_eq_mul]; linear_combination -Real.sinh (w * s) * he3_d.1
    · convert hasDerivAt_sinh_lin p₃ w s using 1
      simp only [smul_eq_mul]; linear_combination -Real.cosh (w * s) * he3_d.1
    · convert hasDerivAt_cos_lin q₃ lam s using 1
      simp only [smul_eq_mul]; linear_combination -Real.sin (lam * s) * he3_d.2
    · convert hasDerivAt_sin_lin q₃ lam s using 1
      simp only [smul_eq_mul]; linear_combination Real.cos (lam * s) * he3_d.2

private noncomputable def benchmarkSigma : ℝ := Real.sqrt 769
private noncomputable def benchmarkSpeed : ℝ := 123 / (5 * benchmarkSigma)

/-- Global intended-domain non-vacuity witness: there exists a genuine smooth generalized spacelike
Mannheim curve on `Set.univ : Set ℝ` in $E_1^4$ (specifically a Lorentzian helix of causal case
`.timelikeFourth` paired with a Mannheim mate helix of causal case `.timelikeSecond`). -/
theorem exists_isGeneralizedMannheimCurveOn_univ :
    ∃ c e k₁ k₂ k₃, IsGeneralizedMannheimCurveOn .timelikeFourth c e k₁ k₂ k₃ Set.univ := by
  have hσ_pos : 0 < benchmarkSigma := Real.sqrt_pos.mpr (by norm_num)
  have hσ_ne : benchmarkSigma ≠ 0 := hσ_pos.ne'
  have hσ_sq : benchmarkSigma ^ 2 = 769 := Real.sq_sqrt (by norm_num)
  have hv_pos : 0 < benchmarkSpeed := div_pos (by norm_num) (mul_pos (by norm_num) hσ_pos)
  have hv_ne : benchmarkSpeed ≠ 0 := hv_pos.ne'
  have hC : IsSpecialSpacelikeFrenetCurveOn .timelikeFourth
      (lorentzHelix (3 / 5) (16 / 25) 1 (5 / 4))
      (lorentzHelixFrame (3 / 5) (4 / 5) (3 / 4) (5 / 4) (4 / 5) (3 / 5) (-5 / 4) (3 / 4)
        1 (5 / 4))
      (fun _ ↦ 4 / 5) (fun _ ↦ 123 / 80) (fun _ ↦ -25 / 16) Set.univ := by
    refine isSpecialSpacelikeFrenetCurveOn_lorentzHelix .timelikeFourth
      (3 / 5) (16 / 25) 1 (5 / 4) (3 / 5) (4 / 5) (3 / 4) (5 / 4) (4 / 5) (3 / 5) (-5 / 4) (3 / 4)
      (4 / 5) (123 / 80) (-25 / 16)
      (by norm_num) ?_ ?_ ?_
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;>
      (simp [frameSign_timelikeFourth, muSign_timelikeFourth_zero,
        muSign_timelikeFourth_one, muSign_timelikeFourth_two]; norm_num)
  have hStar : IsSpecialSpacelikeFrenetCurveOn .timelikeSecond
      (lorentzHelix (615 / 769) (5904 / 19225) (1 / benchmarkSpeed) (5 / (4 * benchmarkSpeed)))
      (lorentzHelixFrame (25 / benchmarkSigma) (12 / benchmarkSigma) (5 / 4) (3 / 4)
        (12 / benchmarkSigma) (25 / benchmarkSigma) (3 / 4) (-5 / 4)
        (1 / benchmarkSpeed) (5 / (4 * benchmarkSpeed)))
      (fun _ ↦ 100 / 123) (fun _ ↦ 25 / 16) (fun _ ↦ -3845 / 1968) Set.univ := by
    refine isSpecialSpacelikeFrenetCurveOn_lorentzHelix .timelikeSecond
      (615 / 769) (5904 / 19225) (1 / benchmarkSpeed) (5 / (4 * benchmarkSpeed))
      (25 / benchmarkSigma) (12 / benchmarkSigma) (5 / 4) (3 / 4)
      (12 / benchmarkSigma) (25 / benchmarkSigma) (3 / 4) (-5 / 4)
      (100 / 123) (25 / 16) (-3845 / 1968)
      ?_ ?_ ?_ ?_ ?_ (by norm_num) ?_ (by norm_num)
      ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;>
      (try simp only [benchmarkSpeed, frameSign_timelikeSecond, singleTimelikeSign_apply,
        muSign_timelikeSecond_zero, muSign_timelikeSecond_one, muSign_timelikeSecond_two,
        ↓reduceIte, Fin.isValue, Fin.reduceEq]) <;>
      field_simp [hσ_ne] <;> nlinarith [hσ_sq]
  have hMate := isGeneralizedMannheimMateOn_of_offset_eq
    (f := fun s ↦ benchmarkSpeed * s) (α := 1024 / 3845) isOpen_univ hC hStar
    (contDiffOn_const.mul contDiffOn_id)
    ⟨Set.mapsTo_univ _ _, fun x _ y _ hxy ↦ mul_left_cancel₀ hv_ne hxy,
      fun y _ ↦ ⟨y / benchmarkSpeed, trivial, mul_div_cancel₀ y hv_ne⟩⟩
    (fun s _ ↦ by
      have hd : HasDerivAt (fun t ↦ benchmarkSpeed * t) benchmarkSpeed s := by
        simpa using (hasDerivAt_id s).const_mul benchmarkSpeed
      rw [hd.deriv]; exact hv_ne)
    (fun s _ ↦ by
      ext j
      have hu1 : (1 / benchmarkSpeed) * (benchmarkSpeed * s) = 1 * s := by field_simp [hv_ne]
      have hu2 : (5 / (4 * benchmarkSpeed)) * (benchmarkSpeed * s) = (5 / 4 : ℝ) * s := by
        field_simp [hv_ne]
      fin_cases j <;> dsimp only [lorentzHelix, lorentzHelixFrame, Pi.add_apply, Pi.smul_apply]
      · rw [smul_eq_mul, hu1]; ring
      · rw [smul_eq_mul, hu1]; ring
      · rw [smul_eq_mul, hu2]; ring
      · rw [smul_eq_mul, hu2]; ring)
    (fun _ _ ↦ by simp [muSign_timelikeFourth_zero, muSign_timelikeFourth_one]; norm_num)
  exact ⟨_, _, _, _, _, hMate.isGeneralizedMannheimCurveOn⟩

end NonVacuity

end Papers.arxiv_1006_4470
