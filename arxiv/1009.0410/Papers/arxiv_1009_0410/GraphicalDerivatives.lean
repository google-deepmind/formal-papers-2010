module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Hoheisel, C. Kanzow, B. S. Mordukhovich,
   H. Phan, "Generalized Newton's Method based on Graphical Derivatives", arXiv:1009.0410v1,
   https://arxiv.org/abs/1009.0410v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothCalculus
public import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity
public import PaperLib.Optimization.VariationalAnalysis.Coderivative
public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tools of Variational Analysis: Graphical Derivatives, Coderivatives, and Metric Regularity

This module formalizes the variational analysis preliminaries of Hoheisel, Kanzow, Mordukhovich,
and Phan (`arXiv:1009.0410v1`, Section 2) under standard Lean axioms:

1. **Painlevé–Kuratowski outer limit and normal/tangent cone representations**: sequential outer
   limit `painleveOuterLimit` and its connections to positive (Bouligand) tangent cones, limiting
   normal cones, and primal limiting coderivatives.
2. **Restrictive and contingent graphical derivatives**: the restrictive graphical derivative
   `restrGraphicalDeriv`, closedness and positive homogeneity, the Rockafellar–Wets difference
   quotient representation of `VariationalAnalysis.graphicalDeriv`, and the inclusion, inverse,
   local Lipschitz agreement, right directional derivative, Gâteaux derivative, and Fréchet
   derivative formulas.
3. **Restrictive graphical derivative inverse counterexamples and sharp bi-Lipschitz identity**:
   1D single-valued quadratic witness and 2D global homeomorphism witness on
   `EuclideanSpace ℝ (Fin 2)` showing that the restrictive graphical derivative does not commute
   with set-valued inversion without Lipschitz control on the inverse, together with the sharp
   local bi-Lipschitz repair `inv_restrGraphicalDeriv_eq_of_locallyBiLipschitz`.
4. **Coderivative convexification and scalarization**: Clarke generalized Jacobian adjoint formula
   for the convex hull of the primal limiting coderivative of a locally Lipschitz map and
   coordinatewise Euclidean subdifferential scalarization.
5. **Set-valued metric regularity and the Mordukhovich coderivative criterion**: neighborhood
   set-valued metric regularity `IsSetMetricallyRegularAround`, restricted target-distance
   equivalence, single-valued equivalence with `VariationalAnalysis.IsMetricallyRegularAt`, and
   the finite-dimensional Mordukhovich coderivative criterion characterizing metric regularity of
   closed-graph set-valued maps by triviality of the limiting coderivative kernel.

## Main declarations

- `Papers.arxiv_1009_0410.painleveOuterLimit`,
  `Papers.arxiv_1009_0410.posTangentConeAt_eq_painleveOuterLimit_pos`,
  `Papers.arxiv_1009_0410.innerLimitingNormalCone_eq_painleveOuterLimit`,
  `Papers.arxiv_1009_0410.innerLimitingCoderivative_eq_painleveOuterLimit`.
- `Papers.arxiv_1009_0410.restrGraphicalDeriv`,
  `Papers.arxiv_1009_0410.mem_restrGraphicalDeriv_iff_secant`,
  `Papers.arxiv_1009_0410.isClosed_restrGraphicalDeriv`,
  `Papers.arxiv_1009_0410.smul_mem_restrGraphicalDeriv`,
  `Papers.arxiv_1009_0410.mem_graphicalDeriv_iff_secant`.
- `Papers.arxiv_1009_0410.restrGraphicalDeriv_subset_graphicalDeriv`,
  `Papers.arxiv_1009_0410.inv_graphicalDeriv_eq`,
  `Papers.arxiv_1009_0410.inv_restrGraphicalDeriv_sq_ne`,
  `Papers.arxiv_1009_0410.shearHomeomorphCounterexampleMap`,
  `Papers.arxiv_1009_0410.shearHomeomorphCounterexample`,
  `Papers.arxiv_1009_0410.inv_restrGraphicalDeriv_shearHomeomorphCounterexample_ne`,
  `Papers.arxiv_1009_0410.inv_restrGraphicalDeriv_eq_of_locallyLipschitz_inv`,
  `Papers.arxiv_1009_0410.inv_restrGraphicalDeriv_eq_of_locallyBiLipschitz`,
  `Papers.arxiv_1009_0410.restrGraphicalDeriv_singleton_eq_graphicalDeriv_of_locallyLipschitzAt`,
  `Papers.arxiv_1009_0410.restrGraphicalDeriv_singleton_eq_of_hasRightDirDerivAt`,
  `Papers.arxiv_1009_0410.restrGraphicalDeriv_singleton_eq_of_gateaux`,
  `Papers.arxiv_1009_0410.graphicalDeriv_singleton_eq_of_hasFDerivAt`,
  `Papers.arxiv_1009_0410.restrGraphicalDeriv_singleton_eq_of_hasFDerivAt`.
- `Papers.arxiv_1009_0410.convexHull_innerLimitingCoderivative_singleton_eq`,
  `Papers.arxiv_1009_0410.innerLimitingCoderivative_euclidean_eq_innerLimitingSubdiff_sum`.
- `Papers.arxiv_1009_0410.IsSetMetricallyRegularAround`,
  `Papers.arxiv_1009_0410.isSetMetricallyRegularAround_iff_restricted`,
  `Papers.arxiv_1009_0410.isSetMetricallyRegularAround_singleton_iff_isMetricallyRegularAt`,
  `Papers.arxiv_1009_0410.isSetMetricallyRegularAround_iff_ker_coderivative_eq_zero`,
  `Papers.arxiv_1009_0410.isMetricallyRegularAt_iff_ker_coderivative_eq_zero`.

## Source correspondence

Anchored to `hkmp10.tex` (Section 2, lines 274–556):
- Equations (1.6), (2.1), (2.2), (2.3), (2.4), and (2.5):
  `painleveOuterLimit`, `posTangentConeAt_eq_painleveOuterLimit_pos`,
  `innerLimitingNormalCone_eq_painleveOuterLimit`,
  `innerLimitingCoderivative_eq_painleveOuterLimit`.
- `Definition 2.1` (equation (2.6)) and equation (2.7):
  `restrGraphicalDeriv`, `mem_restrGraphicalDeriv_iff_secant`, `isClosed_restrGraphicalDeriv`,
  `smul_mem_restrGraphicalDeriv`, `mem_graphicalDeriv_iff_secant`.
- `Proposition 2.2`:
  - `(a)`: `restrGraphicalDeriv_subset_graphicalDeriv`.
  - `(b)`: `inv_graphicalDeriv_eq`, counterexamples `inv_restrGraphicalDeriv_sq_ne` and
    `inv_restrGraphicalDeriv_shearHomeomorphCounterexample_ne`, and local bi-Lipschitz repair
    `inv_restrGraphicalDeriv_eq_of_locallyBiLipschitz`.
  - `(c)`: `restrGraphicalDeriv_singleton_eq_graphicalDeriv_of_locallyLipschitzAt`.
  - `(d)`: `restrGraphicalDeriv_singleton_eq_of_hasRightDirDerivAt`.
  - `(e)`: `restrGraphicalDeriv_singleton_eq_of_gateaux`.
  - `(f)`: `graphicalDeriv_singleton_eq_of_hasFDerivAt`,
    `restrGraphicalDeriv_singleton_eq_of_hasFDerivAt`.
- Equations (2.8) and (2.9):
  `convexHull_innerLimitingCoderivative_singleton_eq`,
  `innerLimitingCoderivative_euclidean_eq_innerLimitingSubdiff_sum`.
- Equations (2.11) and (2.12):
  `IsSetMetricallyRegularAround`, `isSetMetricallyRegularAround_iff_restricted`,
  `isSetMetricallyRegularAround_singleton_iff_isMetricallyRegularAt`,
  `isSetMetricallyRegularAround_iff_ker_coderivative_eq_zero`,
  `isMetricallyRegularAt_iff_ker_coderivative_eq_zero`.

## Formalization Notes

- **Proposition 2.2(b), second identity (`arXiv:1009.0410v1`, Section 2, lines 407–411)**: The
  statement claims the unrestricted inverse identity $\widetilde{D}F(\bar{x}, \bar{y})^{-1} =
  \widetilde{D}F^{-1}(\bar{y}, \bar{x})$ for an arbitrary set-valued mapping $F$ at
  $(\bar{x}, \bar{y}) \in \mathrm{gph}\,F$. Unlike the contingent graphical derivative $DF$,
  $\widetilde{D}F$ fixes the direction $z$ along the exact ray $\bar{x} + t z$ while allowing
  perturbation in the target component $\bar{y} + t w_k$, breaking symmetry between domain and
  codomain. Even for the smooth single-valued map $F(x) = \{x^2\}$ on $\mathbb{R}$ at $(0, 0)$
  (`inv_restrGraphicalDeriv_sq_ne`), and even for a continuous global homeomorphism
  $F : \mathbb{R}^2 \to \mathbb{R}^2$ at $(0, 0)$ (`shearHomeomorphCounterexample`,
  `inv_restrGraphicalDeriv_shearHomeomorphCounterexample_ne`), the two sets differ. When both $F$
  and $F^{-1}$ agree locally around $(\bar{x}, \bar{y})$ with locally Lipschitz single-valued maps,
  the identity holds (`inv_restrGraphicalDeriv_eq_of_locallyLipschitz_inv`,
  `inv_restrGraphicalDeriv_eq_of_locallyBiLipschitz`). Downstream arguments in the paper invoke
  the inverse identity only for the contingent graphical derivative $DF$, which holds universally
  (`inv_graphicalDeriv_eq`).
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise NNReal ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_1009_0410

/-! ### Part 1: Painlevé–Kuratowski Outer Limit and Cone Bridges -/

section PainleveOuterLimit

/-- Sequential Painlevé–Kuratowski outer limit of a set-valued map `F : X → Set Y` at `xBar : X`,
consisting of all limits `y` of sequences `ySeq k ∈ F (xSeq k)` along `xSeq k → xBar`. -/
def painleveOuterLimit {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Set Y) (xBar : X) : Set Y :=
  {y | ∃ (xSeq : ℕ → X) (ySeq : ℕ → Y),
    Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 y) ∧ ∀ k, ySeq k ∈ F (xSeq k)}

/-- Definitional unfolding of `painleveOuterLimit`. -/
theorem painleveOuterLimit_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Set Y) (xBar : X) :
    painleveOuterLimit F xBar = {y | ∃ (xSeq : ℕ → X) (ySeq : ℕ → Y),
      Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 y) ∧ ∀ k, ySeq k ∈ F (xSeq k)} := rfl

/-- Membership characterization for `painleveOuterLimit`. -/
@[simp, grind =]
theorem mem_painleveOuterLimit_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → Set Y} {xBar : X} {y : Y} :
    y ∈ painleveOuterLimit F xBar ↔
      ∃ (xSeq : ℕ → X) (ySeq : ℕ → Y),
        Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto ySeq atTop (𝓝 y) ∧ ∀ k, ySeq k ∈ F (xSeq k) :=
  Iff.rfl

/-- Constant-sequence inclusion `closure (F xBar) ⊆ painleveOuterLimit F xBar` in a first-countable
target space. -/
theorem closure_subset_painleveOuterLimit {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [FirstCountableTopology Y] (F : X → Set Y) (xBar : X) :
    closure (F xBar) ⊆ painleveOuterLimit F xBar := fun _ hy ↦ by
  obtain ⟨ySeq, hyMem, hyLim⟩ := mem_closure_iff_seq_limit.mp hy
  exact ⟨fun _ ↦ xBar, ySeq, tendsto_const_nhds, hyLim, hyMem⟩

/-- Monotonicity of `painleveOuterLimit` with respect to pointwise subset inclusion. -/
theorem painleveOuterLimit_mono {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F₁ F₂ : X → Set Y} (hsub : ∀ x, F₁ x ⊆ F₂ x) (xBar : X) :
    painleveOuterLimit F₁ xBar ⊆ painleveOuterLimit F₂ xBar :=
  fun _ ⟨xSeq, ySeq, hx, hy, hmem⟩ ↦ ⟨xSeq, ySeq, hx, hy, fun k ↦ hsub (xSeq k) (hmem k)⟩

/-- Difference-quotient Painlevé–Kuratowski representation of `posTangentConeAt S xBar` via the
strictly positive ray subtype `{t : ℝ // 0 < t}` equipped with the subspace topology near `0`. -/
theorem posTangentConeAt_eq_painleveOuterLimit_pos {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Set E) (xBar : E) :
    posTangentConeAt S xBar =
      {u | ∃ (tSeq : ℕ → ℝ) (sSeq : ℕ → E), (∀ k, 0 < tSeq k) ∧ Tendsto tSeq atTop (𝓝 0) ∧
        (∀ k, sSeq k ∈ S) ∧ Tendsto (fun k ↦ (tSeq k)⁻¹ • (sSeq k - xBar)) atTop (𝓝 u)} := by
  ext u
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
  constructor
  · rintro ⟨tSeq, wSeq, htPos, htLim, hwLim, hMem⟩
    refine ⟨tSeq, fun k ↦ xBar + tSeq k • wSeq k, htPos, htLim, hMem, hwLim.congr fun k ↦ ?_⟩
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (htPos k).ne', one_smul]
  · rintro ⟨tSeq, sSeq, htPos, htLim, hsMem, hSec⟩
    refine ⟨tSeq, fun k ↦ (tSeq k)⁻¹ • (sSeq k - xBar), htPos, htLim, hSec, fun k ↦ ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (htPos k).ne', one_smul, add_sub_cancel]
    exact hsMem k

/-- The primal limiting normal cone in a complete real inner product space equals the sequential
Painlevé–Kuratowski outer limit of the primal Fréchet normal cone. -/
theorem innerLimitingNormalCone_eq_painleveOuterLimit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (S : Set H) (xBar : H) :
    VariationalAnalysis.innerLimitingNormalCone S xBar =
      painleveOuterLimit (VariationalAnalysis.innerFrechetNormalCone S) xBar := by
  ext v
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq, mem_painleveOuterLimit_iff]
  exact ⟨fun ⟨u, w, _, hu, hw, hmem⟩ ↦ ⟨u, w, hu, hw, hmem⟩,
    fun ⟨u, w, hu, hw, hmem⟩ ↦ ⟨u, w, fun k ↦ (hmem k).1, hu, hw, hmem⟩⟩

/-- The primal limiting coderivative in complete real inner product spaces equals the sequential
Painlevé–Kuratowski outer limit of the primal regular coderivative over `H₁ × H₂ × H₂`. -/
theorem innerLimitingCoderivative_eq_painleveOuterLimit {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (F : H₁ → Set H₂) (xBar : H₁) (yBar d : H₂) :
    VariationalAnalysis.innerLimitingCoderivative F xBar yBar d =
      painleveOuterLimit
        (fun p : H₁ × H₂ × H₂ ↦ VariationalAnalysis.innerRegularCoderivative F p.1 p.2.1 p.2.2)
        (xBar, yBar, d) := by
  ext u
  rw [VariationalAnalysis.mem_innerLimitingCoderivative_iff_exists_seq, mem_painleveOuterLimit_iff]
  constructor
  · rintro ⟨xn, un, yn, dn, hmem, hx, hy, hd, hu⟩
    exact ⟨fun k ↦ (xn k, yn k, dn k), un, hx.prodMk_nhds (hy.prodMk_nhds hd), hu, hmem⟩
  · rintro ⟨pSeq, un, hp, hu, hmem⟩
    have hx := (continuous_fst.tendsto (xBar, yBar, d)).comp hp
    have hyz := (continuous_snd.tendsto (xBar, yBar, d)).comp hp
    exact ⟨fun k ↦ (pSeq k).1, un, fun k ↦ (pSeq k).2.1, fun k ↦ (pSeq k).2.2, hmem, hx,
      (continuous_fst.tendsto (yBar, d)).comp hyz, (continuous_snd.tendsto (yBar, d)).comp hyz, hu⟩

end PainleveOuterLimit

/-! ### Part 2: Restrictive Graphical Derivative and Difference-Quotient Representations -/

section RestrictiveGraphicalDeriv

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma add_smul_inv_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : ℝ} (ht : t ≠ 0) (y y' : E) : y + t • (t⁻¹ • (y' - y)) = y' := by
  rw [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]

private lemma inv_smul_add_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : ℝ} (ht : t ≠ 0) (y w : E) : t⁻¹ • (y + t • w - y) = w := by
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- The restrictive graphical derivative of a set-valued map `F : X → Set Y` at `(xBar, yBar)` in
direction `z : X`, consisting of all sequential limits `w` of `wSeq k` along `tSeq k > 0`,
`tSeq k → 0` with `yBar + tSeq k • wSeq k ∈ F (xBar + tSeq k • z)`. -/
def restrGraphicalDeriv (F : X → Set Y) (xBar : X) (yBar : Y) (z : X) : Set Y :=
  {w | ∃ (tSeq : ℕ → ℝ) (wSeq : ℕ → Y),
    (∀ k, 0 < tSeq k) ∧ Tendsto tSeq atTop (𝓝 0) ∧ Tendsto wSeq atTop (𝓝 w) ∧
      ∀ k, yBar + tSeq k • wSeq k ∈ F (xBar + tSeq k • z)}

/-- Definitional unfolding of `restrGraphicalDeriv`. -/
theorem restrGraphicalDeriv_def (F : X → Set Y) (xBar : X) (yBar : Y) (z : X) :
    restrGraphicalDeriv F xBar yBar z = {w | ∃ (tSeq : ℕ → ℝ) (wSeq : ℕ → Y),
      (∀ k, 0 < tSeq k) ∧ Tendsto tSeq atTop (𝓝 0) ∧ Tendsto wSeq atTop (𝓝 w) ∧
        ∀ k, yBar + tSeq k • wSeq k ∈ F (xBar + tSeq k • z)} := rfl

/-- Membership characterization for `restrGraphicalDeriv`. -/
@[simp, grind =]
theorem mem_restrGraphicalDeriv_iff {F : X → Set Y} {xBar z : X} {yBar w : Y} :
    w ∈ restrGraphicalDeriv F xBar yBar z ↔
      ∃ (tSeq : ℕ → ℝ) (wSeq : ℕ → Y),
        (∀ k, 0 < tSeq k) ∧ Tendsto tSeq atTop (𝓝 0) ∧ Tendsto wSeq atTop (𝓝 w) ∧
          ∀ k, yBar + tSeq k • wSeq k ∈ F (xBar + tSeq k • z) := Iff.rfl

/-- Difference-quotient characterization of `restrGraphicalDeriv`. -/
theorem mem_restrGraphicalDeriv_iff_secant {F : X → Set Y} {xBar z : X} {yBar w : Y} :
    w ∈ restrGraphicalDeriv F xBar yBar z ↔
      ∃ (tSeq : ℕ → ℝ) (ySeq : ℕ → Y),
        (∀ k, 0 < tSeq k) ∧ Tendsto tSeq atTop (𝓝 0) ∧
          (∀ k, ySeq k ∈ F (xBar + tSeq k • z)) ∧
          Tendsto (fun k ↦ (tSeq k)⁻¹ • (ySeq k - yBar)) atTop (𝓝 w) := by
  rw [mem_restrGraphicalDeriv_iff]
  constructor
  · rintro ⟨tSeq, wSeq, htPos, htLim, hwLim, hMem⟩
    exact ⟨tSeq, fun k ↦ yBar + tSeq k • wSeq k, htPos, htLim, hMem,
      hwLim.congr fun k ↦ (inv_smul_add_smul_sub (htPos k).ne' yBar (wSeq k)).symm⟩
  · rintro ⟨tSeq, ySeq, htPos, htLim, hyMem, hSec⟩
    refine ⟨tSeq, fun k ↦ (tSeq k)⁻¹ • (ySeq k - yBar), htPos, htLim, hSec, fun k ↦ ?_⟩
    rw [add_smul_inv_smul_sub (htPos k).ne']; exact hyMem k

/-- Eventual membership version of `mem_restrGraphicalDeriv_iff_secant`. -/
theorem mem_restrGraphicalDeriv_iff_secant_eventually {F : X → Set Y} {xBar z : X} {yBar w : Y} :
    w ∈ restrGraphicalDeriv F xBar yBar z ↔
      ∃ (tSeq : ℕ → ℝ) (ySeq : ℕ → Y),
        (∀ k, 0 < tSeq k) ∧ Tendsto tSeq atTop (𝓝 0) ∧
          (∀ᶠ k in atTop, ySeq k ∈ F (xBar + tSeq k • z)) ∧
          Tendsto (fun k ↦ (tSeq k)⁻¹ • (ySeq k - yBar)) atTop (𝓝 w) := by
  rw [mem_restrGraphicalDeriv_iff_secant]
  refine ⟨fun ⟨tS, yS, htP, htL, hyM, hS⟩ ↦ ⟨tS, yS, htP, htL, Eventually.of_forall hyM, hS⟩, ?_⟩
  rintro ⟨tSeq, ySeq, htPos, htLim, hyMem, hSec⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hyMem
  exact ⟨fun k ↦ tSeq (k + N), fun k ↦ ySeq (k + N), fun k ↦ htPos (k + N),
    htLim.comp (tendsto_add_atTop_nat N), fun k ↦ hN (k + N) (Nat.le_add_left N k),
    hSec.comp (tendsto_add_atTop_nat N)⟩

/-- At any graph point `(xBar, yBar)`, `0 ∈ restrGraphicalDeriv F xBar yBar 0`. -/
theorem zero_mem_restrGraphicalDeriv_zero_of_mem_graph {F : X → Set Y} {xBar : X} {yBar : Y}
    (hxy : yBar ∈ F xBar) : (0 : Y) ∈ restrGraphicalDeriv F xBar yBar 0 :=
  ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ 0, fun _ ↦ by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun _ ↦ by simpa using hxy⟩

/-- Positive homogeneity of `restrGraphicalDeriv`: if `w ∈ restrGraphicalDeriv F xBar yBar z` and
`c ≥ 0` (with `yBar ∈ F xBar` for the `c = 0` case), then
`c • w ∈ restrGraphicalDeriv F xBar yBar (c • z)`. -/
theorem smul_mem_restrGraphicalDeriv {F : X → Set Y} {xBar z : X} {yBar w : Y}
    (hxy : yBar ∈ F xBar) (hw : w ∈ restrGraphicalDeriv F xBar yBar z) {c : ℝ} (hc : 0 ≤ c) :
    c • w ∈ restrGraphicalDeriv F xBar yBar (c • z) := by
  rcases eq_or_lt_of_le hc with rfl | hcPos
  · simpa using zero_mem_restrGraphicalDeriv_zero_of_mem_graph hxy
  · rcases hw with ⟨tSeq, wSeq, htPos, htLim, hwLim, hMem⟩
    refine ⟨fun k ↦ c⁻¹ * tSeq k, fun k ↦ c • wSeq k,
      fun k ↦ mul_pos (inv_pos.mpr hcPos) (htPos k),
      by simpa [mul_zero] using htLim.const_mul c⁻¹, hwLim.const_smul c, fun k ↦ ?_⟩
    have h1 : (c⁻¹ * tSeq k) • (c • wSeq k) = tSeq k • wSeq k := by
      rw [smul_smul, mul_right_comm, inv_mul_cancel₀ hcPos.ne', one_mul]
    have h2 : (c⁻¹ * tSeq k) • (c • z) = tSeq k • z := by
      rw [smul_smul, mul_right_comm, inv_mul_cancel₀ hcPos.ne', one_mul]
    rw [h1, h2]; exact hMem k

/-- Every value `restrGraphicalDeriv F xBar yBar z` is a closed subset of `Y`. -/
theorem isClosed_restrGraphicalDeriv (F : X → Set Y) (xBar : X) (yBar : Y) (z : X) :
    IsClosed (restrGraphicalDeriv F xBar yBar z) := by
  rw [← isSeqClosed_iff_isClosed]
  intro wSeq w hwMem hwLim
  have hdiag : ∀ n : ℕ, ∃ t : ℝ, ∃ v : Y, 0 < t ∧ t < 1 / ((n : ℝ) + 1) ∧
      dist v (wSeq n) < 1 / ((n : ℝ) + 1) ∧ yBar + t • v ∈ F (xBar + t • z) := fun n ↦ by
    rcases hwMem n with ⟨tS, vS, htPos, htLim, hvLim, hMem⟩
    have hnPos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨k, hk1, hk2⟩ := ((htLim.eventually (Iio_mem_nhds hnPos)).and
      (hvLim.eventually (Metric.ball_mem_nhds (wSeq n) hnPos))).exists
    exact ⟨tS k, vS k, htPos k, hk1, Metric.mem_ball.mp hk2, hMem k⟩
  choose tS vS htPos htLt hvDist hMem using hdiag
  refine ⟨tS, vS, htPos, squeeze_zero (fun n ↦ (htPos n).le) (fun n ↦ (htLt n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_, hMem⟩
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ (dist_triangle (vS n) (wSeq n) w).trans (add_le_add (hvDist n).le le_rfl)) ?_)
  simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add
    (tendsto_iff_dist_tendsto_zero.mp hwLim)

/-- Rockafellar–Wets difference-quotient characterization of the contingent graphical derivative
`VariationalAnalysis.graphicalDeriv`. -/
theorem mem_graphicalDeriv_iff_secant {F : X → Set Y} {xBar z : X} {yBar w : Y} :
    w ∈ VariationalAnalysis.graphicalDeriv F xBar yBar z ↔
      ∃ (tSeq : ℕ → ℝ) (hSeq : ℕ → X) (ySeq : ℕ → Y),
        (∀ k, 0 < tSeq k) ∧ Tendsto tSeq atTop (𝓝 0) ∧ Tendsto hSeq atTop (𝓝 z) ∧
          (∀ k, ySeq k ∈ F (xBar + tSeq k • hSeq k)) ∧
          Tendsto (fun k ↦ (tSeq k)⁻¹ • (ySeq k - yBar)) atTop (𝓝 w) := by
  rw [VariationalAnalysis.mem_graphicalDeriv_iff,
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
  constructor
  · rintro ⟨tSeq, pSeq, htPos, htLim, hpLim, hMem⟩
    refine ⟨tSeq, fun k ↦ (pSeq k).1, fun k ↦ yBar + tSeq k • (pSeq k).2, htPos, htLim,
      (continuous_fst.tendsto (z, w)).comp hpLim, hMem,
      ((continuous_snd.tendsto (z, w)).comp hpLim).congr fun k ↦
        (inv_smul_add_smul_sub (htPos k).ne' yBar (pSeq k).2).symm⟩
  · rintro ⟨tSeq, hSeq, ySeq, htPos, htLim, hhLim, hyMem, hSec⟩
    refine ⟨tSeq, fun k ↦ (hSeq k, (tSeq k)⁻¹ • (ySeq k - yBar)), htPos, htLim,
      hhLim.prodMk_nhds hSec, fun k ↦ ?_⟩
    change yBar + tSeq k • ((tSeq k)⁻¹ • (ySeq k - yBar)) ∈ F (xBar + tSeq k • hSeq k)
    rw [add_smul_inv_smul_sub (htPos k).ne']; exact hyMem k

end RestrictiveGraphicalDeriv

/-! ### Part 3: Properties of Graphical Derivatives and Inverse Counterexamples -/

section GraphicalDerivProperties

section GeneralSeminormed

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every restrictive graphical derivative direction lies in the contingent graphical derivative:
`restrGraphicalDeriv F xBar yBar z ⊆ VariationalAnalysis.graphicalDeriv F xBar yBar z`. -/
theorem restrGraphicalDeriv_subset_graphicalDeriv (F : X → Set Y) (xBar : X) (yBar : Y) (z : X) :
    restrGraphicalDeriv F xBar yBar z ⊆ VariationalAnalysis.graphicalDeriv F xBar yBar z := by
  intro w hw
  rcases mem_restrGraphicalDeriv_iff_secant.mp hw with ⟨tSeq, ySeq, htPos, htLim, hyMem, hSec⟩
  exact mem_graphicalDeriv_iff_secant.mpr
    ⟨tSeq, fun _ ↦ z, ySeq, htPos, htLim, tendsto_const_nhds, hyMem, hSec⟩

/-- Universal inverse formula for the contingent graphical derivative:
`SetValuedMap.inv (graphicalDeriv F xBar yBar) = graphicalDeriv (SetValuedMap.inv F) yBar xBar`. -/
theorem inv_graphicalDeriv_eq (F : X → Set Y) (xBar : X) (yBar : Y) :
    SetValuedMap.inv (VariationalAnalysis.graphicalDeriv F xBar yBar) =
      VariationalAnalysis.graphicalDeriv (SetValuedMap.inv F) yBar xBar := by
  ext w z
  simp only [SetValuedMap.mem_inv_iff, VariationalAnalysis.mem_graphicalDeriv_iff]
  let e : (Y × X) ≃L[ℝ] (X × Y) := ContinuousLinearEquiv.prodComm ℝ Y X
  have hpre : e ⁻¹' SetValuedMap.graph F = SetValuedMap.graph (SetValuedMap.inv F) := by
    ext ⟨y, x⟩; rfl
  rw [← hpre, VariationalAnalysis.posTangentConeAt_preimage_continuousLinearEquiv e]
  rfl

/-- For a single-valued map `H : X → Y` that is locally Lipschitz around `xBar`, the restrictive
and contingent graphical derivatives coincide in every direction `z`. -/
theorem restrGraphicalDeriv_singleton_eq_graphicalDeriv_of_locallyLipschitzAt
    {H : X → Y} {xBar : X} (hLip : VariationalAnalysis.LocallyLipschitzAt H xBar) (z : X) :
    restrGraphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z =
      VariationalAnalysis.graphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z := by
  refine Subset.antisymm (restrGraphicalDeriv_subset_graphicalDeriv _ _ _ _) fun w hw ↦ ?_
  obtain ⟨K, U, hU, hLipOn⟩ := hLip
  rcases mem_graphicalDeriv_iff_secant.mp hw with ⟨tSeq, hSeq, ySeq, htPos, htLim, hhLim, hyEq, hW⟩
  have hyH : ∀ k, ySeq k = H (xBar + tSeq k • hSeq k) := fun k ↦ mem_singleton_iff.mp (hyEq k)
  have hx1 : Tendsto (fun k ↦ xBar + tSeq k • hSeq k) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (htLim.smul hhLim)
  have hx2 : Tendsto (fun k ↦ xBar + tSeq k • z) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (htLim.smul_const z)
  refine mem_restrGraphicalDeriv_iff_secant.mpr
    ⟨tSeq, fun k ↦ H (xBar + tSeq k • z), htPos, htLim, fun _ ↦ rfl, ?_⟩
  have hdiff : Tendsto
      (fun k ↦ (tSeq k)⁻¹ • (H (xBar + tSeq k • z) - H xBar) -
        (tSeq k)⁻¹ • (ySeq k - H xBar)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hZeroK : Tendsto (fun k ↦ (K : ℝ) * ‖hSeq k - z‖) atTop (𝓝 0) := by
      have hSub : Tendsto (fun k ↦ hSeq k - z) atTop (𝓝 0) := by simpa using hhLim.sub_const z
      simpa [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hSub).const_mul (K : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hZeroK
    filter_upwards [hx1.eventually hU, hx2.eventually hU] with k hk1 hk2
    rw [hyH k, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (htPos k).le)]
    have hdist := hLipOn.dist_le_mul _ hk2 _ hk1
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (htPos k).le, norm_sub_rev z (hSeq k)] at hdist
    exact (mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr (htPos k).le)).trans_eq
      (by field_simp [(htPos k).ne'])
  simpa using hdiff.add hW

private lemma restrGraphicalDeriv_congr_nhds
    {A B : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B] {M₁ M₂ : A → Set B} {a₀ : A} {b₀ : B}
    {W₁ : Set A} {W₂ : Set B} (hW₁ : W₁ ∈ 𝓝 a₀) (hW₂ : W₂ ∈ 𝓝 b₀)
    (hEq : ∀ a ∈ W₁, ∀ b ∈ W₂, b ∈ M₁ a ↔ b ∈ M₂ a) (d : A) :
    restrGraphicalDeriv M₁ a₀ b₀ d = restrGraphicalDeriv M₂ a₀ b₀ d := by
  suffices hsub : ∀ {P Q : A → Set B}, (∀ a ∈ W₁, ∀ b ∈ W₂, b ∈ P a ↔ b ∈ Q a) →
      restrGraphicalDeriv P a₀ b₀ d ⊆ restrGraphicalDeriv Q a₀ b₀ d from
    Subset.antisymm (hsub hEq) (hsub fun a ha b hb ↦ (hEq a ha b hb).symm)
  intro P Q hPQ w ⟨tSeq, wSeq, htPos, htLim, hwLim, hMem⟩
  have ha : Tendsto (fun k ↦ a₀ + tSeq k • d) atTop (𝓝 a₀) := by
    simpa using tendsto_const_nhds.add (htLim.smul_const d)
  have hb : Tendsto (fun k ↦ b₀ + tSeq k • wSeq k) atTop (𝓝 b₀) := by
    simpa using tendsto_const_nhds.add (htLim.smul hwLim)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((ha.eventually hW₁).and (hb.eventually hW₂))
  refine ⟨fun k ↦ tSeq (k + N), fun k ↦ wSeq (k + N), fun k ↦ htPos (k + N),
    htLim.comp (tendsto_add_atTop_nat N), hwLim.comp (tendsto_add_atTop_nat N), fun k ↦ ?_⟩
  obtain ⟨hkA, hkB⟩ := hN (k + N) (Nat.le_add_left N k)
  exact (hPQ _ hkA _ hkB).mp (hMem (k + N))

private lemma graphicalDeriv_congr_nhds
    {A B : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B] {M₁ M₂ : A → Set B} {a₀ : A} {b₀ : B}
    {W₁ : Set A} {W₂ : Set B} (hW₁ : W₁ ∈ 𝓝 a₀) (hW₂ : W₂ ∈ 𝓝 b₀)
    (hEq : ∀ a ∈ W₁, ∀ b ∈ W₂, b ∈ M₁ a ↔ b ∈ M₂ a) (d : A) :
    VariationalAnalysis.graphicalDeriv M₁ a₀ b₀ d =
      VariationalAnalysis.graphicalDeriv M₂ a₀ b₀ d := by
  suffices hsub : ∀ {P Q : A → Set B}, (∀ a ∈ W₁, ∀ b ∈ W₂, b ∈ P a ↔ b ∈ Q a) →
      VariationalAnalysis.graphicalDeriv P a₀ b₀ d ⊆
        VariationalAnalysis.graphicalDeriv Q a₀ b₀ d from
    Subset.antisymm (hsub hEq) (hsub fun a ha b hb ↦ (hEq a ha b hb).symm)
  intro P Q hPQ w hw
  rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hw with
    ⟨tSeq, pSeq, htPos, htLim, hpLim, hMem⟩
  have hp : Tendsto (fun k ↦ (a₀, b₀) + tSeq k • pSeq k) atTop (𝓝 (a₀, b₀)) := by
    simpa using tendsto_const_nhds.add (htLim.smul hpLim)
  have hprod : W₁ ×ˢ W₂ ∈ 𝓝 (a₀, b₀) := prod_mem_nhds hW₁ hW₂
  exact VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos_eventually.mpr
    ⟨tSeq, pSeq, htPos, htLim, hpLim, (hp.eventually hprod).mono fun k ⟨hkA, hkB⟩ ↦
      (hPQ _ hkA _ hkB).mp (hMem k)⟩

/-- Sharp local bi-Lipschitz repair for the restrictive graphical derivative inverse formula on
general set-valued maps: if `F` and `SetValuedMap.inv F` agree on a neighborhood of `(xBar, yBar)`
with locally Lipschitz single-valued maps `H` and `G`, then
`SetValuedMap.inv (restrGraphicalDeriv F xBar yBar) =
  restrGraphicalDeriv (SetValuedMap.inv F) yBar xBar`. -/
theorem inv_restrGraphicalDeriv_eq_of_locallyLipschitz_inv
    {F : X → Set Y} {xBar : X} {yBar : Y} {H : X → Y} {G : Y → X}
    (hxBar : H xBar = yBar) (hyBar : G yBar = xBar)
    (hLipH : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hLipG : VariationalAnalysis.LocallyLipschitzAt G yBar)
    (hF : ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar, ∀ x ∈ U, ∀ y ∈ V,
      (y ∈ F x ↔ y = H x) ∧ (y ∈ F x ↔ x = G y)) :
    SetValuedMap.inv (restrGraphicalDeriv F xBar yBar) =
      restrGraphicalDeriv (SetValuedMap.inv F) yBar xBar := by
  obtain ⟨U, hU, V, hV, hloc⟩ := hF
  have hFH : restrGraphicalDeriv F xBar yBar =
      VariationalAnalysis.graphicalDeriv F xBar yBar := by
    funext z
    rw [restrGraphicalDeriv_congr_nhds (M₂ := fun x ↦ {H x}) hU hV
        (fun x hx y hy ↦ (hloc x hx y hy).1) z, ← hxBar,
      restrGraphicalDeriv_singleton_eq_graphicalDeriv_of_locallyLipschitzAt hLipH z, hxBar,
      ← graphicalDeriv_congr_nhds (M₂ := fun x ↦ {H x}) hU hV
        (fun x hx y hy ↦ (hloc x hx y hy).1) z]
  have hFG : restrGraphicalDeriv (SetValuedMap.inv F) yBar xBar =
      VariationalAnalysis.graphicalDeriv (SetValuedMap.inv F) yBar xBar := by
    funext w
    rw [restrGraphicalDeriv_congr_nhds (M₁ := SetValuedMap.inv F) (M₂ := fun y ↦ {G y}) hV hU
        (fun y hy x hx ↦ (hloc x hx y hy).2) w, ← hyBar,
      restrGraphicalDeriv_singleton_eq_graphicalDeriv_of_locallyLipschitzAt hLipG w, hyBar,
      ← graphicalDeriv_congr_nhds (M₁ := SetValuedMap.inv F) (M₂ := fun y ↦ {G y}) hV hU
        (fun y hy x hx ↦ (hloc x hx y hy).2) w]
  rw [hFH, hFG, inv_graphicalDeriv_eq]

/-- Sharp single-valued local bi-Lipschitz repair for the restrictive graphical derivative inverse
formula: if `H : X → Y` is locally Lipschitz at `xBar` and admits a local inverse `G : Y → X` near
`(xBar, H xBar)` that is locally Lipschitz at `H xBar`, then
`SetValuedMap.inv (restrGraphicalDeriv (fun x ↦ {H x}) xBar (H xBar)) =
  restrGraphicalDeriv (SetValuedMap.inv (fun x ↦ {H x})) (H xBar) xBar`. -/
theorem inv_restrGraphicalDeriv_eq_of_locallyBiLipschitz
    {H : X → Y} {G : Y → X} {xBar : X}
    (hLipH : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hInv : ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 (H xBar),
      (∀ x ∈ U, ∀ y ∈ V, H x = y ↔ G y = x) ∧
        VariationalAnalysis.LocallyLipschitzAt G (H xBar)) :
    SetValuedMap.inv (restrGraphicalDeriv (fun x ↦ {H x}) xBar (H xBar)) =
      restrGraphicalDeriv (SetValuedMap.inv (fun x ↦ {H x})) (H xBar) xBar := by
  obtain ⟨U, hU, V, hV, hEq, hLipG⟩ := hInv
  have hyBar : G (H xBar) = xBar :=
    ((hEq xBar (mem_of_mem_nhds hU) (H xBar) (mem_of_mem_nhds hV)).mp rfl)
  refine inv_restrGraphicalDeriv_eq_of_locallyLipschitz_inv rfl hyBar hLipH hLipG
    ⟨U, hU, V, hV, fun x hx y hy ↦ ⟨Iff.rfl, ?_⟩⟩
  rw [mem_singleton_iff, eq_comm, hEq x hx y hy, eq_comm]

end GeneralSeminormed

section NormedSingleValued

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If `H : X → Y` is right directionally differentiable at `xBar` with directional derivative `D`,
then `restrGraphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z = {D z}` for all `z`. -/
theorem restrGraphicalDeriv_singleton_eq_of_hasRightDirDerivAt
    {H : X → Y} {D : X → Y} {xBar : X} (hD : Optimization.HasRightDirDerivAt H D xBar) (z : X) :
    restrGraphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z = {D z} := by
  ext w
  rw [mem_restrGraphicalDeriv_iff_secant, mem_singleton_iff]
  constructor
  · rintro ⟨tSeq, ySeq, htPos, htLim, hyEq, hSec⟩
    have htGT : Tendsto tSeq atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within tSeq htLim
        (Eventually.of_forall htPos)
    have hLimD : Tendsto (fun k ↦ (tSeq k)⁻¹ • (ySeq k - H xBar)) atTop (𝓝 (D z)) :=
      ((hD z).comp htGT).congr fun k ↦ by
        dsimp only [Function.comp_apply]
        rw [mem_singleton_iff.mp (hyEq k)]
    exact tendsto_nhds_unique hSec hLimD
  · rintro rfl
    have htPos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun _ ↦ by positivity
    have htGT : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall htPos)
    exact ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun k ↦ H (xBar + (1 / ((k : ℝ) + 1)) • z), htPos,
      tendsto_one_div_add_atTop_nhds_zero_nat, fun _ ↦ rfl, (hD z).comp htGT⟩

/-- If `H : X → Y` is Gâteaux differentiable at `xBar` with linear Gâteaux derivative
`L : X →ₗ[ℝ] Y` (i.e. `∀ z, HasLineDerivAt ℝ H (L z) xBar z`), then
`restrGraphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z = {L z}` for all `z`. -/
theorem restrGraphicalDeriv_singleton_eq_of_gateaux
    {H : X → Y} {L : X →ₗ[ℝ] Y} {xBar : X}
    (hG : ∀ z : X, HasLineDerivAt ℝ H (L z) xBar z) (z : X) :
    restrGraphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z = {L z} := by
  refine restrGraphicalDeriv_singleton_eq_of_hasRightDirDerivAt (fun v ↦ ?_) z
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hG v)).mono_left
    (nhdsWithin_mono 0 (s := Set.Ioi (0 : ℝ)) (t := ({0}ᶜ : Set ℝ)) fun t ht ↦ ne_of_gt ht)
  exact hslope.congr fun t ↦ by simp [slope_def_module]

/-- If `H : X → Y` is Fréchet differentiable at `xBar` with derivative `L : X →L[ℝ] Y` (without any
local Lipschitz assumption), then
`VariationalAnalysis.graphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z = {L z}` for all `z`. -/
theorem graphicalDeriv_singleton_eq_of_hasFDerivAt
    {H : X → Y} {L : X →L[ℝ] Y} {xBar : X} (hH : HasFDerivAt H L xBar) (z : X) :
    VariationalAnalysis.graphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z = {L z} := by
  have hRestr : restrGraphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z = {L z} :=
    restrGraphicalDeriv_singleton_eq_of_gateaux (L := L.toLinearMap)
      (fun v ↦ hH.hasLineDerivAt v) z
  refine Subset.antisymm (fun w hw ↦ ?_)
    (hRestr ▸ restrGraphicalDeriv_subset_graphicalDeriv _ _ _ _)
  rw [mem_singleton_iff]
  rcases mem_graphicalDeriv_iff_secant.mp hw with ⟨tSeq, hSeq, ySeq, htPos, htLim, hhLim, hyEq, hW⟩
  have hyH : ∀ k, ySeq k = H (xBar + tSeq k • hSeq k) := fun k ↦ mem_singleton_iff.mp (hyEq k)
  have hxLim : Tendsto (fun k ↦ xBar + tSeq k • hSeq k) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (htLim.smul hhLim)
  have herr : Tendsto
      (fun k ↦ (tSeq k)⁻¹ • (H (xBar + tSeq k • hSeq k) - H xBar - L (tSeq k • hSeq k)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / (‖z‖ + 2)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (((hxLim.eventually (hH.isLittleO.bound hδ))).and
        (hhLim.eventually (Metric.ball_mem_nhds z zero_lt_one)))
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨hlit, hhb⟩ := hN k hk
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htPos k).le)]
    rw [add_sub_cancel_left] at hlit
    have hhNorm : ‖hSeq k‖ < ‖z‖ + 1 := by
      have h1 := norm_le_insert' (hSeq k) z
      have h2 : ‖hSeq k - z‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hhb
      linarith
    calc (tSeq k)⁻¹ * ‖H (xBar + tSeq k • hSeq k) - H xBar - L (tSeq k • hSeq k)‖
        ≤ (tSeq k)⁻¹ * (δ * ‖tSeq k • hSeq k‖) :=
          mul_le_mul_of_nonneg_left hlit (inv_nonneg.mpr (htPos k).le)
      _ = δ * ‖hSeq k‖ := by
          rw [norm_smul, Real.norm_of_nonneg (htPos k).le]
          field_simp [(htPos k).ne']
      _ < δ * (‖z‖ + 2) := mul_lt_mul_of_pos_left (by linarith) hδ
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hLinLim : Tendsto (fun k ↦ L (hSeq k)) atTop (𝓝 (L z)) :=
    (L.continuous.tendsto z).comp hhLim
  have hSecLim : Tendsto (fun k ↦ (tSeq k)⁻¹ • (ySeq k - H xBar)) atTop (𝓝 (L z)) := by
    simpa using (herr.add hLinLim).congr fun k ↦ by
      rw [hyH k, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ (htPos k).ne', one_smul,
        sub_add_cancel]
  exact tendsto_nhds_unique hW hSecLim

/-- If `H : X → Y` is Fréchet differentiable at `xBar` with derivative `L : X →L[ℝ] Y`, then
`restrGraphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z = {L z}` for all `z`. -/
theorem restrGraphicalDeriv_singleton_eq_of_hasFDerivAt
    {H : X → Y} {L : X →L[ℝ] Y} {xBar : X} (hH : HasFDerivAt H L xBar) (z : X) :
    restrGraphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z = {L z} :=
  restrGraphicalDeriv_singleton_eq_of_gateaux (L := L.toLinearMap)
    (fun v ↦ hH.hasLineDerivAt v) z

end NormedSingleValued

section Counterexamples

/-- Clean 1D smooth single-valued counterexample to the unrestricted restrictive graphical
derivative inverse formula: for `F(x) = {x^2}` on `ℝ` at `(0, 0)`, `1` belongs to
`SetValuedMap.inv (restrGraphicalDeriv F 0 0) 0` whereas
`restrGraphicalDeriv (SetValuedMap.inv F) 0 0 0 = {0}`. -/
theorem inv_restrGraphicalDeriv_sq_ne :
    SetValuedMap.inv (restrGraphicalDeriv (fun x : ℝ ↦ {x ^ 2}) 0 0) 0 ≠
      restrGraphicalDeriv (SetValuedMap.inv (fun x : ℝ ↦ {x ^ 2})) 0 0 0 := by
  intro hEq
  have hLHS : (1 : ℝ) ∈ SetValuedMap.inv (restrGraphicalDeriv (fun x : ℝ ↦ {x ^ 2}) 0 0) 0 := by
    rw [SetValuedMap.mem_inv_iff, mem_restrGraphicalDeriv_iff]
    refine ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_one_div_add_atTop_nhds_zero_nat,
      fun k ↦ ?_⟩
    rw [mem_singleton_iff]
    simp [sq]
  rw [hEq, mem_restrGraphicalDeriv_iff] at hLHS
  rcases hLHS with ⟨tSeq, wSeq, htPos, -, hwLim, hMem⟩
  have hw0 : ∀ k, wSeq k = 0 := fun k ↦ by
    have hk := hMem k
    simp only [SetValuedMap.mem_inv_iff, mem_singleton_iff, smul_eq_mul, mul_zero, zero_add] at hk
    exact mul_eq_zero.mp (sq_eq_zero_iff.mp hk.symm) |>.resolve_left (htPos k).ne'
  have h01 : (0 : ℝ) = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hw0 k).symm) hwLim
  norm_num at h01

/-- Explicit continuous planar shear map on `EuclideanSpace ℝ (Fin 2)` witnessing failure of the
unrestricted restrictive graphical derivative inverse formula even for single-valued global
homeomorphisms: `F(x₀, x₁) = (x₀ + x₁^2, x₁ + √|x₀ + x₁^2|)`. -/
noncomputable def shearHomeomorphCounterexampleMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 + x 1 ^ 2, x 1 + Real.sqrt |x 0 + x 1 ^ 2|]

/-- Definitional unfolding of `shearHomeomorphCounterexampleMap`. -/
theorem shearHomeomorphCounterexampleMap_def (x : EuclideanSpace ℝ (Fin 2)) :
    shearHomeomorphCounterexampleMap x =
      WithLp.toLp 2 ![x 0 + x 1 ^ 2, x 1 + Real.sqrt |x 0 + x 1 ^ 2|] := rfl

/-- First coordinate of `shearHomeomorphCounterexampleMap`. -/
@[simp, grind =]
theorem shearHomeomorphCounterexampleMap_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    shearHomeomorphCounterexampleMap x 0 = x 0 + x 1 ^ 2 := rfl

/-- Second coordinate of `shearHomeomorphCounterexampleMap`. -/
@[simp, grind =]
theorem shearHomeomorphCounterexampleMap_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    shearHomeomorphCounterexampleMap x 1 = x 1 + Real.sqrt |x 0 + x 1 ^ 2| := rfl

/-- `shearHomeomorphCounterexampleMap` fixes the origin. -/
@[simp]
theorem shearHomeomorphCounterexampleMap_zero : shearHomeomorphCounterexampleMap 0 = 0 := by
  ext i; fin_cases i <;> simp [shearHomeomorphCounterexampleMap]

/-- Explicit inverse map `G(y₀, y₁) = (y₀ - (y₁ - √|y₀|)^2, y₁ - √|y₀|)` of
`shearHomeomorphCounterexampleMap` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def shearHomeomorphCounterexampleInv (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![y 0 - (y 1 - Real.sqrt |y 0|) ^ 2, y 1 - Real.sqrt |y 0|]

/-- Definitional unfolding of `shearHomeomorphCounterexampleInv`. -/
theorem shearHomeomorphCounterexampleInv_def (y : EuclideanSpace ℝ (Fin 2)) :
    shearHomeomorphCounterexampleInv y =
      WithLp.toLp 2 ![y 0 - (y 1 - Real.sqrt |y 0|) ^ 2, y 1 - Real.sqrt |y 0|] := rfl

/-- First coordinate of `shearHomeomorphCounterexampleInv`. -/
@[simp, grind =]
theorem shearHomeomorphCounterexampleInv_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    shearHomeomorphCounterexampleInv y 0 = y 0 - (y 1 - Real.sqrt |y 0|) ^ 2 := rfl

/-- Second coordinate of `shearHomeomorphCounterexampleInv`. -/
@[simp, grind =]
theorem shearHomeomorphCounterexampleInv_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    shearHomeomorphCounterexampleInv y 1 = y 1 - Real.sqrt |y 0| := rfl

/-- Bundled global homeomorphism `shearHomeomorphCounterexample` on `EuclideanSpace ℝ (Fin 2)`
whose forward map is `shearHomeomorphCounterexampleMap` and whose inverse is
`shearHomeomorphCounterexampleInv`. -/
noncomputable def shearHomeomorphCounterexample :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := shearHomeomorphCounterexampleMap
  invFun := shearHomeomorphCounterexampleInv
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).add ((PiLp.continuous_apply 2 _ 1).pow 2)
    · exact (PiLp.continuous_apply 2 _ 1).add
        (((PiLp.continuous_apply 2 _ 0).add ((PiLp.continuous_apply 2 _ 1).pow 2)).abs.sqrt)
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).sub
        (((PiLp.continuous_apply 2 _ 1).sub ((PiLp.continuous_apply 2 _ 0).abs.sqrt)).pow 2)
    · exact (PiLp.continuous_apply 2 _ 1).sub ((PiLp.continuous_apply 2 _ 0).abs.sqrt)

/-- Evaluation of `shearHomeomorphCounterexample`. -/
@[simp]
theorem shearHomeomorphCounterexample_apply (x : EuclideanSpace ℝ (Fin 2)) :
    shearHomeomorphCounterexample x = shearHomeomorphCounterexampleMap x := rfl

/-- Evaluation of `shearHomeomorphCounterexample.symm`. -/
@[simp]
theorem shearHomeomorphCounterexample_symm_apply (y : EuclideanSpace ℝ (Fin 2)) :
    shearHomeomorphCounterexample.symm y = shearHomeomorphCounterexampleInv y := rfl

/-- Global homeomorphism counterexample to the unrestricted restrictive graphical derivative
inverse formula on `EuclideanSpace ℝ (Fin 2)`: at `(0, 0)` in target direction `(0, 2)`,
`(0, 1)` belongs to `SetValuedMap.inv (restrGraphicalDeriv (fun x ↦ {F x}) 0 0) (0, 2)` while
`restrGraphicalDeriv (SetValuedMap.inv (fun x ↦ {F x})) 0 0 (0, 2) = {(0, 2)}`. -/
theorem inv_restrGraphicalDeriv_shearHomeomorphCounterexample_ne :
    let F := fun x : EuclideanSpace ℝ (Fin 2) ↦ ({shearHomeomorphCounterexample x} :
      Set (EuclideanSpace ℝ (Fin 2)))
    let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
    SetValuedMap.inv (restrGraphicalDeriv F 0 0) w₀ ≠
      restrGraphicalDeriv (SetValuedMap.inv F) 0 0 w₀ := by
  intro F w₀ hEq
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hzLHS : z₀ ∈ SetValuedMap.inv (restrGraphicalDeriv F 0 0) w₀ := by
    rw [SetValuedMap.mem_inv_iff, mem_restrGraphicalDeriv_iff_secant]
    let tSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have htPos : ∀ k, 0 < tSeq k := fun _ ↦ by positivity
    refine ⟨tSeq, fun k ↦ shearHomeomorphCounterexample (0 + tSeq k • z₀), htPos,
      tendsto_one_div_add_atTop_nhds_zero_nat, fun _ ↦ rfl, ?_⟩
    have hEqSec : (fun k ↦ (tSeq k)⁻¹ • (shearHomeomorphCounterexample (0 + tSeq k • z₀) - 0)) =
        fun k ↦ WithLp.toLp 2 ![tSeq k, 2] := by
      ext k i
      have htk : 0 < tSeq k := htPos k
      rw [sub_zero, zero_add, shearHomeomorphCounterexample_apply]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
          shearHomeomorphCounterexampleMap_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          z₀]
        field_simp [htk.ne']; ring
      · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
          shearHomeomorphCounterexampleMap_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, zero_add, mul_one, z₀]
        rw [abs_of_nonneg (sq_nonneg _), Real.sqrt_sq htk.le]
        field_simp [htk.ne']; norm_num
    rw [hEqSec]
    refine (PiLp.continuous_toLp 2 _).tendsto ![0, 2] |>.comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
    fin_cases i
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · exact tendsto_const_nhds
  rw [hEq, mem_restrGraphicalDeriv_iff_secant] at hzLHS
  rcases hzLHS with ⟨tSeq, xSeq, htPos, htLim, hxMem, hxSec⟩
  have hxEq : ∀ k, xSeq k = shearHomeomorphCounterexample.symm (tSeq k • w₀) := fun k ↦ by
    have hk : 0 + tSeq k • w₀ = shearHomeomorphCounterexample (xSeq k) :=
      mem_singleton_iff.mp (hxMem k)
    rw [zero_add] at hk
    exact (shearHomeomorphCounterexample.symm_apply_apply (xSeq k)).symm.trans
      (congrArg shearHomeomorphCounterexample.symm hk.symm)
  have hSecEq : (fun k ↦ (tSeq k)⁻¹ • (xSeq k - 0)) =
      fun k ↦ WithLp.toLp 2 ![-4 * tSeq k, 2] := by
    ext k i
    have htk : 0 < tSeq k := htPos k
    rw [hxEq k, sub_zero, shearHomeomorphCounterexample_symm_apply]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
        shearHomeomorphCounterexampleInv_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, abs_zero, Real.sqrt_zero, sub_zero, zero_sub, w₀]
      field_simp [htk.ne']; ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
        shearHomeomorphCounterexampleInv_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, abs_zero, Real.sqrt_zero, sub_zero, w₀]
      field_simp [htk.ne']
  rw [hSecEq] at hxSec
  have hwLim : Tendsto (fun k ↦ WithLp.toLp 2 ![-4 * tSeq k, (2 : ℝ)]) atTop (𝓝 w₀) := by
    refine (PiLp.continuous_toLp 2 _).tendsto ![0, 2] |>.comp (tendsto_pi_nhds.mpr fun i ↦ ?_)
    fin_cases i
    · simpa using htLim.const_mul (-4 : ℝ)
    · exact tendsto_const_nhds
  have hzEqw : z₀ = w₀ := tendsto_nhds_unique hxSec hwLim
  have h12 : (1 : ℝ) = 2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hzEqw
  norm_num at h12

end Counterexamples

end GraphicalDerivProperties

/-! ### Part 4: Coderivative Convexification and Coordinatewise Scalarization -/

section CoderivativeConvexification

/-- Convexification of the primal limiting coderivative of a locally Lipschitz map between
finite-dimensional real inner product spaces:
`convexHull ℝ (innerLimitingCoderivative (fun x ↦ {F x}) xBar (F xBar) z) =
  (fun A ↦ A.adjoint z) '' clarkeJacobian F xBar`. -/
theorem convexHull_innerLimitingCoderivative_singleton_eq
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]
    {F : H₁ → H₂} {xBar : H₁} (hF : VariationalAnalysis.LocallyLipschitzAt F xBar) (z : H₂) :
    convexHull ℝ (VariationalAnalysis.innerLimitingCoderivative (fun x ↦ {F x}) xBar (F xBar) z) =
      (fun A : H₁ →L[ℝ] H₂ ↦ ContinuousLinearMap.adjoint A z) ''
        VariationalAnalysis.clarkeJacobian F xBar := by
  obtain ⟨K, U, hU, hLip⟩ := hF
  have hScal : VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ ⟪z, F x⟫_ℝ) xBar := by
    rw [← VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt]
    exact ((innerSL ℝ z).lipschitzWith.locallyLipschitzAt (F xBar)).comp ⟨K, U, hU, hLip⟩
  have hGrad : gradient (innerSL ℝ z) (F xBar) = z :=
    ext_inner_right ℝ fun v ↦ by
      rw [gradient, (innerSL ℝ z).fderiv, InnerProductSpace.toDual_symm_apply]; rfl
  rw [VariationalAnalysis.innerLimitingCoderivative_singleton_eq_innerLimitingSubdiff_inner
    ⟨K, U, hU, hLip⟩ z,
    ← VariationalAnalysis.clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hScal,
    show (fun x ↦ ⟪z, F x⟫_ℝ) = (innerSL ℝ z) ∘ F from rfl,
    VariationalAnalysis.clarkeGradSubdiff_comp_eq_of_hasStrictFDerivAt hU hLip
      (innerSL ℝ z).hasStrictFDerivAt, hGrad]

/-- Coordinatewise Euclidean specialization of coderivative scalarization: for locally Lipschitz
`F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` at `xBar` and
`z : EuclideanSpace ℝ (Fin m)`,
`innerLimitingCoderivative (fun x ↦ {F x}) xBar (F xBar) z =
  innerLimitingSubdiff (fun x ↦ ((∑ i, z i * F x i : ℝ) : EReal)) xBar`. -/
theorem innerLimitingCoderivative_euclidean_eq_innerLimitingSubdiff_sum {n m : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {xBar : EuclideanSpace ℝ (Fin n)}
    (hF : VariationalAnalysis.LocallyLipschitzAt F xBar) (z : EuclideanSpace ℝ (Fin m)) :
    VariationalAnalysis.innerLimitingCoderivative (fun x ↦ {F x}) xBar (F xBar) z =
      VariationalAnalysis.innerLimitingSubdiff
        (fun x ↦ ((∑ i : Fin m, z i * F x i : ℝ) : EReal)) xBar := by
  rw [VariationalAnalysis.innerLimitingCoderivative_singleton_eq_innerLimitingSubdiff_inner hF z]
  congr 1; ext x; congr 1
  simp [PiLp.inner_apply, mul_comm]

end CoderivativeConvexification

/-! ### Part 5: Set-Valued Metric Regularity and Mordukhovich Coderivative Criterion -/

section MetricRegularityAndCoderivative

/-- Set-valued metric regularity of `F : X → Set Y` around `(xBar, yBar) ∈ SetValuedMap.graph F`:
there exist `μ > 0` and neighborhoods `U ∈ 𝓝 xBar`, `V ∈ 𝓝 yBar` such that
`Metric.infEDist x (SetValuedMap.inv F y) ≤ ENNReal.ofReal μ * Metric.infEDist y (F x)` for all
`x ∈ U` and `y ∈ V`. -/
def IsSetMetricallyRegularAround {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : X → Set Y) (xBar : X) (yBar : Y) : Prop :=
  yBar ∈ F xBar ∧ ∃ μ > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
    ∀ x ∈ U, ∀ y ∈ V,
      Metric.infEDist x (SetValuedMap.inv F y) ≤ ENNReal.ofReal μ * Metric.infEDist y (F x)

/-- Definitional unfolding of `IsSetMetricallyRegularAround`. -/
theorem isSetMetricallyRegularAround_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : X → Set Y) (xBar : X) (yBar : Y) :
    IsSetMetricallyRegularAround F xBar yBar =
      (yBar ∈ F xBar ∧ ∃ μ > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
        ∀ x ∈ U, ∀ y ∈ V,
          Metric.infEDist x (SetValuedMap.inv F y) ≤
            ENNReal.ofReal μ * Metric.infEDist y (F x)) := rfl

/-- Logical characterization of `IsSetMetricallyRegularAround`. -/
@[simp, grind =]
theorem isSetMetricallyRegularAround_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : X → Set Y} {xBar : X} {yBar : Y} :
    IsSetMetricallyRegularAround F xBar yBar ↔
      yBar ∈ F xBar ∧ ∃ μ > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
        ∀ x ∈ U, ∀ y ∈ V,
          Metric.infEDist x (SetValuedMap.inv F y) ≤
            ENNReal.ofReal μ * Metric.infEDist y (F x) := Iff.rfl

/-- Restricted target-distance characterization of `IsSetMetricallyRegularAround`: it suffices to
require the distance bound only for pairs `(x, y) ∈ U × V` with
`Metric.infEDist y (F x) ≤ ENNReal.ofReal γ` for some `γ > 0`. -/
theorem isSetMetricallyRegularAround_iff_restricted
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : X → Set Y} {xBar : X} {yBar : Y} :
    IsSetMetricallyRegularAround F xBar yBar ↔
      yBar ∈ F xBar ∧ ∃ μ > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ U ∈ 𝓝 xBar, ∃ V ∈ 𝓝 yBar,
        ∀ x ∈ U, ∀ y ∈ V, Metric.infEDist y (F x) ≤ ENNReal.ofReal γ →
          Metric.infEDist x (SetValuedMap.inv F y) ≤
            ENNReal.ofReal μ * Metric.infEDist y (F x) := by
  refine ⟨fun ⟨hy0, μ, hμ, U, hU, V, hV, H⟩ ↦
    ⟨hy0, μ, hμ, 1, zero_lt_one, U, hU, V, hV, fun x hx y hy _ ↦ H x hx y hy⟩, ?_⟩
  rintro ⟨hy0, μ, hμ, γ, hγ, U, hU, V, hV, H⟩
  obtain ⟨r₁, hr₁, hUsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨r₂, hr₂, hVsub⟩ := Metric.mem_nhds_iff.mp hV
  let r : ℝ := min (min r₁ r₂) (γ / 2)
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (half_pos hγ)
  have hxBarU : xBar ∈ U := hUsub (Metric.mem_ball_self hr₁)
  let μ' : ℝ := max μ ((2 * r) / γ)
  have hμ' : 0 < μ' := lt_of_lt_of_le hμ (le_max_left _ _)
  refine ⟨hy0, μ', hμ', Metric.ball xBar r, Metric.ball_mem_nhds xBar hr,
    Metric.ball yBar r, Metric.ball_mem_nhds yBar hr, fun x hx y hy ↦ ?_⟩
  have hxU : x ∈ U :=
    hUsub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx)
  have hyV : y ∈ V :=
    hVsub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hy)
  rcases le_or_gt (Metric.infEDist y (F x)) (ENNReal.ofReal γ) with hle | hgt
  · exact (H x hxU y hyV hle).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le)
  · have hyDist : Metric.infEDist y (F xBar) ≤ ENNReal.ofReal γ := by
      refine (Metric.infEDist_le_edist_of_mem hy0).trans ?_
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        ((Metric.mem_ball.mp hy).le.trans ((min_le_right _ _).trans (half_le_self hγ.le)))
    have hxBarDist : Metric.infEDist xBar (SetValuedMap.inv F y) ≤ ENNReal.ofReal (μ * r) := by
      calc Metric.infEDist xBar (SetValuedMap.inv F y)
          ≤ ENNReal.ofReal μ * Metric.infEDist y (F xBar) := H xBar hxBarU y hyV hyDist
        _ ≤ ENNReal.ofReal μ * edist y yBar :=
            mul_le_mul_of_nonneg_left (Metric.infEDist_le_edist_of_mem hy0) zero_le
        _ ≤ ENNReal.ofReal μ * ENNReal.ofReal r := by
            rw [edist_dist]
            exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hy).le)
              zero_le
        _ = ENNReal.ofReal (μ * r) := (ENNReal.ofReal_mul hμ.le).symm
    calc Metric.infEDist x (SetValuedMap.inv F y)
        ≤ edist x xBar + Metric.infEDist xBar (SetValuedMap.inv F y) :=
          Metric.infEDist_le_edist_add_infEDist
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal (μ * r) := by
          rw [edist_dist]
          exact add_le_add (ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hx).le) hxBarDist
      _ = ENNReal.ofReal ((1 + μ) * r) := by
          rw [← ENNReal.ofReal_add hr.le (mul_nonneg hμ.le hr.le)]; ring_nf
      _ ≤ ENNReal.ofReal (μ' * γ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 2 * r ≤ μ' * γ :=
            (div_le_iff₀ hγ).mp (le_max_right μ ((2 * r) / γ))
          have h2 : μ ≤ μ' := le_max_left _ _
          have h3 : 2 * r ≤ γ := by linarith [min_le_right (min r₁ r₂) (γ / 2)]
          have h4 : μ * r ≤ μ' * (γ / 2) :=
            (mul_le_mul_of_nonneg_right h2 hr.le).trans
              (mul_le_mul_of_nonneg_left (by linarith) hμ'.le)
          linarith
      _ = ENNReal.ofReal μ' * ENNReal.ofReal γ := ENNReal.ofReal_mul hμ'.le
      _ ≤ ENNReal.ofReal μ' * Metric.infEDist y (F x) :=
          mul_le_mul_of_nonneg_left hgt.le zero_le

/-- Single-valued equivalence on a proper domain under closed graph: for `H : X → Y` with
`IsClosed (SetValuedMap.graph (fun x ↦ {H x}))`, set-valued metric regularity of `x ↦ {H x}` around
`(xBar, H xBar)` is equivalent to `VariationalAnalysis.IsMetricallyRegularAt H xBar`. -/
theorem isSetMetricallyRegularAround_singleton_iff_isMetricallyRegularAt
    {X Y : Type*} [NormedAddCommGroup X] [ProperSpace X] [NormedAddCommGroup Y]
    {H : X → Y} (hGraph : IsClosed (SetValuedMap.graph (fun x ↦ ({H x} : Set Y)))) (xBar : X) :
    IsSetMetricallyRegularAround (fun x ↦ {H x}) xBar (H xBar) ↔
      VariationalAnalysis.IsMetricallyRegularAt H xBar := by
  constructor
  · rintro ⟨-, μ, hμ, U, hU, V, hV, Hreg⟩
    refine ⟨μ, hμ, U, hU, V, hV, fun x hx y hy ↦ ?_⟩
    have hBound := Hreg x hx y hy
    rw [Metric.infEDist_singleton, edist_dist, dist_eq_norm, ← ENNReal.ofReal_mul hμ.le] at hBound
    have hne : (SetValuedMap.inv (fun z ↦ ({H z} : Set Y)) y).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Metric.infEDist_empty, top_le_iff] at hBound
      exact ENNReal.ofReal_ne_top hBound
    have hClosedInv : IsClosed (SetValuedMap.inv (fun z ↦ ({H z} : Set Y)) y) :=
      hGraph.preimage (continuous_id.prodMk continuous_const)
    obtain ⟨z, hzMem, hzDist⟩ := hClosedInv.exists_infDist_eq_dist hne x
    refine ⟨z, (mem_singleton_iff.mp hzMem).symm, ?_⟩
    rw [← dist_eq_norm, dist_comm z x, ← hzDist, Metric.infDist]
    exact (ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hne) (by positivity)).mp hBound
  · rintro ⟨μ, hμ, U, hU, V, hV, Hreg⟩
    refine ⟨rfl, μ, hμ, U, hU, V, hV, fun x hx y hy ↦ ?_⟩
    obtain ⟨z, hzy, hzBound⟩ := Hreg x hx y hy
    have hzMem : z ∈ SetValuedMap.inv (fun w ↦ ({H w} : Set Y)) y := hzy.symm
    calc Metric.infEDist x (SetValuedMap.inv (fun w ↦ ({H w} : Set Y)) y)
        ≤ edist x z := Metric.infEDist_le_edist_of_mem hzMem
      _ = ENNReal.ofReal ‖z - x‖ := by rw [edist_dist, dist_comm, dist_eq_norm]
      _ ≤ ENNReal.ofReal (μ * ‖y - H x‖) := ENNReal.ofReal_le_ofReal hzBound
      _ = ENNReal.ofReal μ * Metric.infEDist y {H x} := by
          rw [ENNReal.ofReal_mul hμ.le, Metric.infEDist_singleton, edist_dist, dist_eq_norm]

/-- Single-valued equivalence for a continuous map `H : X → Y` on a proper domain. -/
theorem isSetMetricallyRegularAround_singleton_iff_of_continuous
    {X Y : Type*} [NormedAddCommGroup X] [ProperSpace X] [NormedAddCommGroup Y]
    {H : X → Y} (hCont : Continuous H) (xBar : X) :
    IsSetMetricallyRegularAround (fun x ↦ {H x}) xBar (H xBar) ↔
      VariationalAnalysis.IsMetricallyRegularAt H xBar := by
  have hGraph : IsClosed (SetValuedMap.graph (fun x ↦ ({H x} : Set Y))) := by
    have hEq : SetValuedMap.graph (fun x ↦ ({H x} : Set Y)) = {p : X × Y | p.2 = H p.1} := by
      ext ⟨x, y⟩; simp [SetValuedMap.mem_graph_iff]
    rw [hEq]
    exact isClosed_eq continuous_snd (hCont.comp continuous_fst)
  exact isSetMetricallyRegularAround_singleton_iff_isMetricallyRegularAt hGraph xBar

section MordukhovichCriterion

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

private lemma hasFDerivAt_shifted_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {y₀ y : H} (hy : y₀ ≠ y) :
    HasFDerivAt (fun z : H ↦ ‖z - y‖) (innerSL ℝ (‖y₀ - y‖⁻¹ • (y₀ - y))) y₀ := by
  have hpos : 0 < ‖y₀ - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
  have hsq : HasFDerivAt (fun z : H ↦ ‖z - y‖ ^ 2)
      ((2 • innerSL ℝ (y₀ - y)).comp (ContinuousLinearMap.id ℝ H)) y₀ :=
    HasFDerivAt.comp (g := fun w : H ↦ ‖w‖ ^ 2) (f := fun z : H ↦ z - y) y₀
      (hasStrictFDerivAt_norm_sq (y₀ - y)).hasFDerivAt ((hasFDerivAt_id y₀).sub_const y)
  have hcomp : HasFDerivAt (fun z : H ↦ Real.sqrt (‖z - y‖ ^ 2)) _ y₀ :=
    (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt y₀ hsq
  have hfun : (fun z : H ↦ Real.sqrt (‖z - y‖ ^ 2)) = fun z : H ↦ ‖z - y‖ := by
    ext z; exact Real.sqrt_sq (norm_nonneg _)
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
    innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, Real.sqrt_sq (norm_nonneg _)]
  ring

private lemma hasFDerivAt_prod_hyperboloid {x₀ x' : H₁} {y₀ y' : H₂} {β : ℝ} (hβ : 0 < β) :
    let D := Real.sqrt (‖x₀ - x'‖ ^ 2 + ‖y₀ - y'‖ ^ 2 + β ^ 2)
    HasFDerivAt (fun p : H₁ × H₂ ↦ Real.sqrt (‖p.1 - x'‖ ^ 2 + ‖p.2 - y'‖ ^ 2 + β ^ 2))
      ((innerSL ℝ (D⁻¹ • (x₀ - x'))).comp (.fst ℝ H₁ H₂) +
        (innerSL ℝ (D⁻¹ • (y₀ - y'))).comp (.snd ℝ H₁ H₂))
      (x₀, y₀) := by
  intro D
  have hden : 0 < ‖x₀ - x'‖ ^ 2 + ‖y₀ - y'‖ ^ 2 + β ^ 2 := by positivity
  have hd₁ : HasFDerivAt (fun p : H₁ × H₂ ↦ ‖p.1 - x'‖ ^ 2)
      ((2 • innerSL ℝ (x₀ - x')).comp (.fst ℝ H₁ H₂)) (x₀, y₀) :=
    HasFDerivAt.comp (g := fun w : H₁ ↦ ‖w‖ ^ 2) (f := fun p : H₁ × H₂ ↦ p.1 - x') (x₀, y₀)
      (hasStrictFDerivAt_norm_sq (x₀ - x')).hasFDerivAt
      (((ContinuousLinearMap.fst ℝ H₁ H₂).hasFDerivAt).sub_const x')
  have hd₂ : HasFDerivAt (fun p : H₁ × H₂ ↦ ‖p.2 - y'‖ ^ 2)
      ((2 • innerSL ℝ (y₀ - y')).comp (.snd ℝ H₁ H₂)) (x₀, y₀) :=
    HasFDerivAt.comp (g := fun w : H₂ ↦ ‖w‖ ^ 2) (f := fun p : H₁ × H₂ ↦ p.2 - y') (x₀, y₀)
      (hasStrictFDerivAt_norm_sq (y₀ - y')).hasFDerivAt
      (((ContinuousLinearMap.snd ℝ H₁ H₂).hasFDerivAt).sub_const y')
  refine ((Real.hasDerivAt_sqrt hden.ne').comp_hasFDerivAt (x₀, y₀)
    ((hd₁.add hd₂).add_const (β ^ 2))).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, D]
  ring

/-- Forward direction of the Mordukhovich coderivative criterion on proper real inner product
spaces: if `F : H₁ → Set H₂` has closed graph and is metrically regular around `(xBar, yBar)`,
then `0 ∈ VariationalAnalysis.innerLimitingCoderivative F xBar yBar z` implies `z = 0`. -/
private theorem ker_coderivative_eq_zero_of_isSetMetricallyRegularAround
    [ProperSpace H₁] [CompleteSpace H₂]
    {F : H₁ → Set H₂} (hGraph : IsClosed (SetValuedMap.graph F)) {xBar : H₁} {yBar : H₂}
    (hReg : IsSetMetricallyRegularAround F xBar yBar) {z : H₂}
    (hz : (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative F xBar yBar z) : z = 0 := by
  rcases hReg with ⟨-, μ, hμ, U, hU, V, hV, Hreg⟩
  obtain ⟨rU, hrU, hUsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨rV, hrV, hVsub⟩ := Metric.mem_nhds_iff.mp hV
  rcases VariationalAnalysis.mem_innerLimitingCoderivative_iff_exists_seq.mp hz with
    ⟨xn, un, yn, dn, hmem, hxn, hyn, hdn, hun⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hxn.eventually (Metric.ball_mem_nhds xBar hrU)).and
      (hyn.eventually (Metric.ball_mem_nhds yBar (half_pos hrV))))
  have hBound : ∀ m : ℕ, ‖dn (m + N)‖ ≤
      μ * ‖un (m + N)‖ + ((1 : ℝ) / ((m : ℝ) + 1)) * max μ 1 := fun m ↦ by
    let n := m + N
    rcases eq_or_ne (dn n) 0 with hdn0 | hdnNe
    · rw [hdn0, norm_zero]; positivity
    · have hdnPos : 0 < ‖dn n‖ := norm_pos_iff.mpr hdnNe
      obtain ⟨hxB, hyB⟩ := hN n (Nat.le_add_left N m)
      have hm := hmem n
      have hynMem : yn n ∈ F (xn n) := hm.1
      rw [VariationalAnalysis.mem_innerRegularCoderivative_iff,
        VariationalAnalysis.mem_regularCoderivative_iff,
        VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hm
      let εm : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
      have hεm : 0 < εm := by positivity
      obtain ⟨δ, hδ, hFre⟩ := hm.2 εm hεm
      let M : ℝ := max μ 1
      have hMPos : 0 < M := lt_of_lt_of_le hμ (le_max_left _ _)
      let t : ℝ := min (rV / (4 * ‖dn n‖)) (δ / (2 * M * ‖dn n‖))
      have htPos : 0 < t := lt_min (div_pos hrV (by positivity)) (div_pos hδ (by positivity))
      let yt : H₂ := yn n - t • dn n
      have hytDist : ‖yt - yn n‖ = t * ‖dn n‖ := by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg htPos.le]
      have hytV : yt ∈ V := hVsub <| Metric.mem_ball.mpr <| by
        have h1 : dist yt (yn n) < rV / 2 := by
          rw [dist_eq_norm, hytDist]
          calc t * ‖dn n‖ ≤ (rV / (4 * ‖dn n‖)) * ‖dn n‖ :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hdnPos.le
            _ = rV / 4 := by field_simp [hdnPos.ne']
            _ < rV / 2 := by linarith
        linarith [dist_triangle yt (yn n) yBar, Metric.mem_ball.mp hyB]
      have hInfBound : Metric.infEDist (xn n) (SetValuedMap.inv F yt) ≤
          ENNReal.ofReal (μ * (t * ‖dn n‖)) := by
        calc Metric.infEDist (xn n) (SetValuedMap.inv F yt)
            ≤ ENNReal.ofReal μ * Metric.infEDist yt (F (xn n)) := Hreg (xn n) (hUsub hxB) yt hytV
          _ ≤ ENNReal.ofReal μ * edist yt (yn n) :=
              mul_le_mul_of_nonneg_left (Metric.infEDist_le_edist_of_mem hynMem) zero_le
          _ = ENNReal.ofReal (μ * (t * ‖dn n‖)) := by
              rw [edist_dist, dist_eq_norm, hytDist, ENNReal.ofReal_mul hμ.le]
      have hneInv : (SetValuedMap.inv F yt).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty.mp hempty, Metric.infEDist_empty, top_le_iff] at hInfBound
        exact ENNReal.ofReal_ne_top hInfBound
      have hClosedInv : IsClosed (SetValuedMap.inv F yt) :=
        hGraph.preimage (continuous_id.prodMk continuous_const)
      obtain ⟨xt, hxtMem, hxtDist⟩ := hClosedInv.exists_infDist_eq_dist hneInv (xn n)
      have hxtNorm : ‖xt - xn n‖ ≤ μ * (t * ‖dn n‖) := by
        rw [← dist_eq_norm, dist_comm, ← hxtDist, Metric.infDist]
        exact (ENNReal.le_ofReal_iff_toReal_le (Metric.infEDist_ne_top hneInv)
          (by positivity)).mp hInfBound
      have hProdNorm : ‖(xt, yt) - (xn n, yn n)‖ ≤ M * (t * ‖dn n‖) := by
        rw [Prod.norm_def]
        refine max_le (hxtNorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
          ?_
        change ‖yt - yn n‖ ≤ M * (t * ‖dn n‖)
        rw [hytDist]
        exact le_mul_of_one_le_left (by positivity) (le_max_right _ _)
      have hProdLt : ‖(xt, yt) - (xn n, yn n)‖ < δ := hProdNorm.trans_lt <| by
        calc M * (t * ‖dn n‖) ≤ M * ((δ / (2 * M * ‖dn n‖)) * ‖dn n‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (min_le_right _ _) hdnPos.le) hMPos.le
          _ = δ / 2 := by field_simp [hMPos.ne', hdnPos.ne']
          _ < δ := half_lt_self hδ
      have hFreApp := hFre (xt, yt) hxtMem hProdLt
      change ⟪un n, xt - xn n⟫ - ⟪dn n, yt - yn n⟫ ≤ εm * ‖(xt, yt) - (xn n, yn n)‖ at hFreApp
      have hInnerY : -⟪dn n, yt - yn n⟫ = t * ‖dn n‖ ^ 2 := by
        rw [show yt - yn n = -(t • dn n) by simp [yt], inner_neg_right, neg_neg,
          inner_smul_right, real_inner_self_eq_norm_sq]
      have hInnerX : -⟪un n, xt - xn n⟫ ≤ ‖un n‖ * (μ * (t * ‖dn n‖)) := by
        calc -⟪un n, xt - xn n⟫ = ⟪un n, -(xt - xn n)⟫ := (inner_neg_right _ _).symm
          _ ≤ ‖un n‖ * ‖-(xt - xn n)‖ := real_inner_le_norm _ _
          _ = ‖un n‖ * ‖xt - xn n‖ := by rw [norm_neg]
          _ ≤ ‖un n‖ * (μ * (t * ‖dn n‖)) := mul_le_mul_of_nonneg_left hxtNorm (norm_nonneg _)
      have hErrBound : εm * ‖(xt, yt) - (xn n, yn n)‖ ≤ εm * (M * (t * ‖dn n‖)) :=
        mul_le_mul_of_nonneg_left hProdNorm hεm.le
      have hMul : (t * ‖dn n‖) * ‖dn n‖ ≤ (t * ‖dn n‖) * (μ * ‖un n‖ + εm * M) := by
        have h1 : t * ‖dn n‖ ^ 2 ≤ ‖un n‖ * (μ * (t * ‖dn n‖)) + εm * (M * (t * ‖dn n‖)) := by
          linarith
        calc (t * ‖dn n‖) * ‖dn n‖ = t * ‖dn n‖ ^ 2 := by ring
          _ ≤ ‖un n‖ * (μ * (t * ‖dn n‖)) + εm * (M * (t * ‖dn n‖)) := h1
          _ = (t * ‖dn n‖) * (μ * ‖un n‖ + εm * M) := by ring
      exact (mul_le_mul_iff_right₀ (mul_pos htPos hdnPos)).mp hMul
  have hLimRHS : Tendsto
      (fun m : ℕ ↦ μ * ‖un (m + N)‖ + ((1 : ℝ) / ((m : ℝ) + 1)) * max μ 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ μ * ‖un (m + N)‖) atTop (𝓝 0) := by
      simpa [mul_zero] using ((hun.comp (tendsto_add_atTop_nat N)).norm.const_mul μ)
    have h2 : Tendsto (fun m : ℕ ↦ ((1 : ℝ) / ((m : ℝ) + 1)) * max μ 1) atTop (𝓝 0) := by
      simpa [zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (max μ 1)
    simpa using h1.add h2
  have hLimLHS : Tendsto (fun m : ℕ ↦ ‖dn (m + N)‖) atTop (𝓝 ‖z‖) :=
    (hdn.comp (tendsto_add_atTop_nat N)).norm
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' hLimLHS hLimRHS hBound)

/-- Converse direction of the Mordukhovich coderivative criterion on finite-dimensional real inner
product spaces: if `F : H₁ → Set H₂` has closed graph, `yBar ∈ F xBar`, and
`∀ z, 0 ∈ innerLimitingCoderivative F xBar yBar z → z = 0`, then `F` is metrically regular around
`(xBar, yBar)`. -/
private theorem isSetMetricallyRegularAround_of_ker_coderivative_eq_zero
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    {F : H₁ → Set H₂} (hGraph : IsClosed (SetValuedMap.graph F)) {xBar : H₁} {yBar : H₂}
    (hyBar : yBar ∈ F xBar)
    (hKer : ∀ z : H₂, (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative F xBar yBar z →
      z = 0) :
    IsSetMetricallyRegularAround F xBar yBar := by
  by_contra hNotReg
  let μSeq : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
  have hμPos : ∀ k, 0 < μSeq k := fun _ ↦ by positivity
  have hμGe2 : ∀ k, 2 ≤ μSeq k := fun k ↦ by
    dsimp only [μSeq]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let δ : ℕ → ℝ := fun k ↦ 1 / (8 * (μSeq k) ^ 2)
  have hδPos : ∀ k, 0 < δ k := fun _ ↦ by positivity
  have hδLim : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hδPos k).le) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    dsimp only [δ, μSeq]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (k : ℝ) + 1 ≤ 8 * ((k : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact one_div_le_one_div_of_le hk1 hk2
  have hFail : ∀ k : ℕ, ∃ x₀ ∈ Metric.ball xBar (δ k), ∃ y₀ ∈ Metric.ball yBar (δ k),
      ENNReal.ofReal (μSeq k) * Metric.infEDist y₀ (F x₀) <
        Metric.infEDist x₀ (SetValuedMap.inv F y₀) := fun k ↦ by
    by_contra hall; push Not at hall
    exact hNotReg ⟨hyBar, μSeq k, hμPos k, Metric.ball xBar (δ k),
      Metric.ball_mem_nhds xBar (hδPos k), Metric.ball yBar (δ k),
      Metric.ball_mem_nhds yBar (hδPos k), hall⟩
  choose x₀ hx₀B yk hykB hViolate using hFail
  have hAnchor : ∀ k : ℕ, ∃ x' y', y' ∈ F x' ∧ ‖x' - xBar‖ < δ k ∧ ‖y' - yBar‖ < 2 * δ k ∧
      0 < ‖yk k - y'‖ ∧ ‖yk k - y'‖ < δ k ∧
      (∀ x ∈ SetValuedMap.inv F (yk k), (μSeq k / 2) * ‖yk k - y'‖ ≤ ‖x - x'‖) :=
    fun k ↦ by
      rcases lt_or_ge (ENNReal.ofReal (μSeq k / 2) * edist (yk k) yBar)
        (Metric.infEDist xBar (SetValuedMap.inv F (yk k))) with hBaseBad | hBaseGood
      · have hyNe : yk k ≠ yBar := by
          intro hEq
          have hxBarInv : xBar ∈ SetValuedMap.inv F yBar := hyBar
          rw [hEq, edist_self, mul_zero, Metric.infEDist_zero_of_mem hxBarInv] at hBaseBad
          exact lt_irrefl 0 hBaseBad
        refine ⟨xBar, yBar, hyBar, by simp [hδPos k], by simp [hδPos k],
          norm_pos_iff.mpr (sub_ne_zero.mpr hyNe),
          by simpa [dist_eq_norm] using Metric.mem_ball.mp (hykB k), fun x hx ↦ ?_⟩
        have hEdist : ENNReal.ofReal ((μSeq k / 2) * ‖yk k - yBar‖) < edist xBar x := by
          rw [ENNReal.ofReal_mul (by positivity), ← dist_eq_norm, ← edist_dist]
          exact hBaseBad.trans_le (Metric.infEDist_le_edist_of_mem hx)
        rw [edist_dist, dist_comm xBar x, dist_eq_norm] at hEdist
        exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hEdist).le
      · have hx₀Inf : Metric.infEDist (x₀ k) (SetValuedMap.inv F (yk k)) <
            ENNReal.ofReal (μSeq k * δ k) := by
          have hd1 : edist (x₀ k) xBar < ENNReal.ofReal (δ k) := by
            rw [edist_dist]
            exact (ENNReal.ofReal_lt_ofReal_iff (hδPos k)).mpr (Metric.mem_ball.mp (hx₀B k))
          have hd2 : ENNReal.ofReal (μSeq k / 2) * edist (yk k) yBar ≤
              ENNReal.ofReal ((μSeq k / 2) * δ k) := by
            rw [edist_dist, ENNReal.ofReal_mul (by positivity)]
            exact mul_le_mul_of_nonneg_left
              (ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp (hykB k)).le) zero_le
          have hbg : Metric.infEDist xBar (SetValuedMap.inv F (yk k)) ≤
              ENNReal.ofReal ((μSeq k / 2) * δ k) := hBaseGood.trans hd2
          have hneTop : Metric.infEDist xBar (SetValuedMap.inv F (yk k)) ≠ ⊤ :=
            ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbg
          calc Metric.infEDist (x₀ k) (SetValuedMap.inv F (yk k))
              ≤ edist (x₀ k) xBar + Metric.infEDist xBar (SetValuedMap.inv F (yk k)) :=
                Metric.infEDist_le_edist_add_infEDist
            _ < ENNReal.ofReal (δ k) + ENNReal.ofReal ((μSeq k / 2) * δ k) :=
                ENNReal.add_lt_add_of_lt_of_le hneTop hd1 hbg
            _ = ENNReal.ofReal ((1 + μSeq k / 2) * δ k) := by
                rw [← ENNReal.ofReal_add (hδPos k).le (by positivity)]; ring_nf
            _ ≤ ENNReal.ofReal (μSeq k * δ k) := by
                refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hδPos k).le)
                linarith [hμGe2 k]
        have hykInf : Metric.infEDist (yk k) (F (x₀ k)) < ENNReal.ofReal (δ k) := by
          have hlt := (hViolate k).trans hx₀Inf
          rw [ENNReal.ofReal_mul (hμPos k).le] at hlt
          exact lt_of_mul_lt_mul_left hlt zero_le
        have hFx₀Ne : (F (x₀ k)).Nonempty := by
          by_contra hempty
          rw [Set.not_nonempty_iff_eq_empty.mp hempty, Metric.infEDist_empty] at hykInf
          exact not_top_lt hykInf
        have hClosedFx₀ : IsClosed (F (x₀ k)) :=
          hGraph.preimage (continuous_const.prodMk continuous_id)
        obtain ⟨y', hy'Mem, hy'Dist⟩ := hClosedFx₀.exists_infDist_eq_dist hFx₀Ne (yk k)
        have hy'Lt : ‖yk k - y'‖ < δ k := by
          rw [← dist_eq_norm, ← hy'Dist, Metric.infDist]
          exact ENNReal.toReal_lt_of_lt_ofReal hykInf
        have hy'Pos : 0 < ‖yk k - y'‖ := by
          by_contra hle
          have hEq : yk k = y' := sub_eq_zero.mp (norm_le_zero_iff.mp (not_lt.mp hle))
          have h0 : Metric.infEDist (x₀ k) (SetValuedMap.inv F (yk k)) = 0 :=
            Metric.infEDist_zero_of_mem (hEq ▸ hy'Mem)
          have hviol := hViolate k
          rw [h0] at hviol
          exact not_lt_of_ge zero_le hviol
        have hy'Bar : ‖y' - yBar‖ < 2 * δ k := by
          have h1 : ‖yk k - yBar‖ < δ k := by
            simpa [dist_eq_norm] using Metric.mem_ball.mp (hykB k)
          have h2 : ‖y' - yBar‖ ≤ ‖y' - yk k‖ + ‖yk k - yBar‖ :=
            norm_sub_le_norm_sub_add_norm_sub y' (yk k) yBar
          rw [norm_sub_rev y' (yk k)] at h2
          linarith
        refine ⟨x₀ k, y', hy'Mem, by simpa [dist_eq_norm] using Metric.mem_ball.mp (hx₀B k),
          hy'Bar, hy'Pos, hy'Lt, fun x hx ↦ ?_⟩
        have hEdist : ENNReal.ofReal (μSeq k * ‖yk k - y'‖) < edist (x₀ k) x := by
          have hEqInf : Metric.infEDist (yk k) (F (x₀ k)) = ENNReal.ofReal ‖yk k - y'‖ := by
            rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hFx₀Ne), ← Metric.infDist,
              hy'Dist, dist_eq_norm]
          rw [ENNReal.ofReal_mul (hμPos k).le, ← hEqInf]
          exact (hViolate k).trans_le (Metric.infEDist_le_edist_of_mem hx)
        rw [edist_dist, dist_comm (x₀ k) x, dist_eq_norm] at hEdist
        have hReal := ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hEdist).le
        have hHalf : (μSeq k / 2) * ‖yk k - y'‖ ≤ μSeq k * ‖yk k - y'‖ :=
          mul_le_mul_of_nonneg_right (by linarith [hμPos k]) hy'Pos.le
        exact hHalf.trans hReal
  choose x' y' hy'Mem hx'Bar hy'Bar hσPos hσLt hSep using hAnchor
  let σ : ℕ → ℝ := fun k ↦ ‖yk k - y' k‖
  let Kset : Set (H₁ × H₂) :=
    SetValuedMap.graph F ∩ (Metric.closedBall xBar 1 ×ˢ Metric.closedBall yBar 1)
  have hKComp : IsCompact Kset :=
    ((isCompact_closedBall xBar 1).prod (isCompact_closedBall yBar 1)).inter_left hGraph
  have hStep : ∀ k : ℕ, ∃ (xh : H₁) (yh : H₂) (uk : H₁) (vk wk : H₂),
      uk ∈ VariationalAnalysis.innerRegularCoderivative F xh yh (vk + wk) ∧
      ‖xh - xBar‖ < 1 / 2 ∧ ‖xh - x' k‖ ≤ (μSeq k / 4) * σ k ∧
      ‖yh - y' k‖ ≤ (μSeq k / 4) * σ k ∧ ‖vk‖ = 1 ∧
      ‖uk‖ ≤ 8 / μSeq k ∧ ‖wk‖ ≤ 8 / μSeq k := fun k ↦ by
    have hμk : 2 ≤ μSeq k := hμGe2 k
    have hμδ : μSeq k * δ k ≤ 1 / 16 := by
      dsimp only [δ]
      have h1 : μSeq k / (8 * (μSeq k) ^ 2) = 1 / (8 * μSeq k) := by field_simp [(hμPos k).ne']
      rw [mul_one_div, h1]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hδQuarter : δ k < 1 / 4 := by
      linarith [mul_le_mul_of_nonneg_right hμk (hδPos k).le, hμδ]
    have hx'CB : x' k ∈ Metric.closedBall xBar 1 := Metric.mem_closedBall.mpr <| by
      rw [dist_eq_norm]; linarith [hx'Bar k]
    have hy'CB : y' k ∈ Metric.closedBall yBar 1 := Metric.mem_closedBall.mpr <| by
      rw [dist_eq_norm]; linarith [hy'Bar k]
    let β : ℝ := σ k / 8
    have hβPos : 0 < β := div_pos (hσPos k) (by norm_num)
    let Ψ : H₁ × H₂ → ℝ := fun p ↦ ‖p.2 - yk k‖ +
      (8 / μSeq k) * Real.sqrt (‖p.1 - x' k‖ ^ 2 + ‖p.2 - y' k‖ ^ 2 + β ^ 2)
    have hΨCont : Continuous Ψ :=
      ((continuous_snd.sub continuous_const).norm).add
        (continuous_const.mul ((((continuous_fst.sub continuous_const).norm.pow 2).add
          ((continuous_snd.sub continuous_const).norm.pow 2)).add continuous_const).sqrt)
    obtain ⟨pMin, hpMinMem, hpMin⟩ :=
      hKComp.exists_isMinOn ⟨(x' k, y' k), hy'Mem k, hx'CB, hy'CB⟩ hΨCont.continuousOn
    let xh : H₁ := pMin.1
    let yh : H₂ := pMin.2
    have hMinAnchor : Ψ (xh, yh) ≤ 2 * σ k := by
      have h0 : Ψ (xh, yh) ≤ Ψ (x' k, y' k) :=
        isMinOn_iff.mp hpMin (x' k, y' k) ⟨hy'Mem k, hx'CB, hy'CB⟩
      have hΨAnchor : Ψ (x' k, y' k) = σ k + (8 / μSeq k) * β := by
        dsimp only [Ψ]; rw [norm_sub_rev (y' k) (yk k)]; simp [σ, Real.sqrt_sq hβPos.le]
      have hβTerm : (8 / μSeq k) * β ≤ σ k := by
        dsimp only [β]
        rw [show (8 / μSeq k) * (σ k / 8) = σ k / μSeq k by ring]
        exact div_le_self (hσPos k).le (by linarith)
      linarith
    let D : ℝ := Real.sqrt (‖xh - x' k‖ ^ 2 + ‖yh - y' k‖ ^ 2 + β ^ 2)
    have hDPos : 0 < D := Real.sqrt_pos.mpr (by positivity)
    have hDBound : D ≤ (μSeq k / 4) * σ k := by
      have h1 : (8 / μSeq k) * D ≤ 2 * σ k := by
        dsimp only [Ψ] at hMinAnchor; linarith [norm_nonneg (yh - yk k)]
      have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (hμPos k).le (by norm_num : (0 : ℝ) ≤ 8))
      have hLHS : (μSeq k / 8) * ((8 / μSeq k) * D) = D := by field_simp [(hμPos k).ne']
      have hRHS : (μSeq k / 8) * (2 * σ k) = (μSeq k / 4) * σ k := by ring
      rwa [hLHS, hRHS] at h2
    have hxhDist : ‖xh - x' k‖ ≤ (μSeq k / 4) * σ k :=
      ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖yh - y' k‖, sq_nonneg β]))).trans hDBound
    have hyhDist : ‖yh - y' k‖ ≤ (μSeq k / 4) * σ k :=
      ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le
        (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖xh - x' k‖, sq_nonneg β]))).trans hDBound
    have hμσQuarter : (μSeq k / 4) * σ k < (μSeq k * δ k) / 4 := by
      have hlt := mul_lt_mul_of_pos_left (hσLt k) (div_pos (hμPos k) (by norm_num : (0 : ℝ) < 4))
      linarith [show (μSeq k / 4) * δ k = (μSeq k * δ k) / 4 by ring]
    have hxhBar : ‖xh - xBar‖ < 1 / 2 := by
      linarith [norm_sub_le_norm_sub_add_norm_sub xh (x' k) xBar, hx'Bar k, hxhDist, hμδ,
        hδQuarter, hμσQuarter]
    have hyhBar : ‖yh - yBar‖ < 1 / 2 := by
      have h2δ : 2 * δ k ≤ 1 / 16 := (mul_le_mul_of_nonneg_right hμk (hδPos k).le).trans hμδ
      linarith [norm_sub_le_norm_sub_add_norm_sub yh (y' k) yBar, hy'Bar k, hyhDist, hμδ, h2δ,
        hμσQuarter]
    have hyhNe : yh ≠ yk k := by
      intro hEq
      have hGe := hSep k xh (hEq ▸ hpMinMem.1)
      have hPosTerm : 0 < (μSeq k / 4) * σ k :=
        mul_pos (div_pos (hμPos k) (by norm_num : (0 : ℝ) < 4)) (hσPos k)
      linarith [hxhDist]
    have hLocMin : IsLocalMinOn Ψ (SetValuedMap.graph F) (xh, yh) := by
      have hOpenMem : Metric.ball xBar 1 ×ˢ Metric.ball yBar 1 ∈ 𝓝 (xh, yh) :=
        prod_mem_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)))
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)))
      filter_upwards [nhdsWithin_le_nhds hOpenMem, self_mem_nhdsWithin] with q hqBall hqGraph
      exact isMinOn_iff.mp hpMin q
        ⟨hqGraph, Metric.ball_subset_closedBall hqBall.1, Metric.ball_subset_closedBall hqBall.2⟩
    let vk : H₂ := ‖yh - yk k‖⁻¹ • (yh - yk k)
    let uk : H₁ := -((8 / μSeq k) • (D⁻¹ • (xh - x' k)))
    let wk : H₂ := (8 / μSeq k) • (D⁻¹ • (yh - y' k))
    have hdNorm : HasFDerivAt (fun p : H₁ × H₂ ↦ ‖p.2 - yk k‖)
        ((innerSL ℝ vk).comp (.snd ℝ H₁ H₂)) (xh, yh) :=
      HasFDerivAt.comp (g := fun z : H₂ ↦ ‖z - yk k‖) (f := ContinuousLinearMap.snd ℝ H₁ H₂)
        (xh, yh) (hasFDerivAt_shifted_norm hyhNe) (ContinuousLinearMap.snd ℝ H₁ H₂).hasFDerivAt
    have hdHyp := (hasFDerivAt_prod_hyperboloid (x₀ := xh) (x' := x' k) (y₀ := yh) (y' := y' k)
      hβPos).const_mul (8 / μSeq k)
    have hdΨ : HasFDerivAt Ψ
        (-((innerSL ℝ uk).comp (.fst ℝ H₁ H₂) - (innerSL ℝ (vk + wk)).comp (.snd ℝ H₁ H₂)))
        (xh, yh) := by
      refine (hdNorm.add hdHyp).congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
      simp only [add_apply, sub_apply, neg_apply,
        smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', innerSL_apply_apply, inner_neg_left, inner_add_left,
        real_inner_smul_left, smul_eq_mul, uk, wk, D]
      ring
    have hFreNormal := VariationalAnalysis.neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt
      hpMinMem.1 hLocMin hdΨ
    rw [neg_neg] at hFreNormal
    have hukMem : uk ∈ VariationalAnalysis.innerRegularCoderivative F xh yh (vk + wk) := hFreNormal
    have hvkNorm : ‖vk‖ = 1 := by
      have hpos : 0 < ‖yh - yk k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyhNe)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hukNorm : ‖uk‖ ≤ 8 / μSeq k := by
      rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (inv_nonneg.mpr hDPos.le)]
      have h1 : D⁻¹ * ‖xh - x' k‖ ≤ 1 := (inv_mul_le_iff₀ hDPos).mpr <| by
        rw [mul_one]
        exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖yh - y' k‖, sq_nonneg β]))
      exact mul_le_of_le_one_right (by positivity) h1
    have hwkNorm : ‖wk‖ ≤ 8 / μSeq k := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (inv_nonneg.mpr hDPos.le)]
      have h1 : D⁻¹ * ‖yh - y' k‖ ≤ 1 := (inv_mul_le_iff₀ hDPos).mpr <| by
        rw [mul_one]
        exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖xh - x' k‖, sq_nonneg β]))
      exact mul_le_of_le_one_right (by positivity) h1
    exact ⟨xh, yh, uk, vk, wk, hukMem, hxhBar, hxhDist, hyhDist, hvkNorm, hukNorm, hwkNorm⟩
  choose xh yh uk vk wk hukMem _ hxhDist hyhDist hvkNorm hukNorm hwkNorm using hStep
  have h8DivLim : Tendsto (fun k : ℕ ↦ 8 / μSeq k) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ 8 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (8 : ℝ)
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) hlim
    dsimp only [μSeq]; rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity) (by linarith)) (by norm_num)
  have hμσLim : Tendsto (fun k : ℕ ↦ (μSeq k / 4) * σ k) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) h8DivLim
    have h1 : (μSeq k / 4) * σ k ≤ (μSeq k / 4) * δ k :=
      mul_le_mul_of_nonneg_left (hσLt k).le (by positivity)
    have h2 : (μSeq k / 4) * δ k = (1 / 32) / μSeq k := by
      dsimp only [δ]; field_simp [(hμPos k).ne']; ring
    exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right (by norm_num) (hμPos k).le))
  have hxhLim : Tendsto xh atTop (𝓝 xBar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_sub_le_norm_sub_add_norm_sub (xh k) (x' k) xBar).trans
        (add_le_add (hxhDist k) (hx'Bar k).le)) (by simpa using hμσLim.add hδLim)
  have hyhLim : Tendsto yh atTop (𝓝 yBar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (norm_sub_le_norm_sub_add_norm_sub (yh k) (y' k) yBar).trans
        (add_le_add (hyhDist k) (hy'Bar k).le))
      (by simpa using hμσLim.add (by simpa [mul_zero] using hδLim.const_mul 2))
  have hukLim : Tendsto uk atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hukNorm h8DivLim)
  have hwkLim : Tendsto wk atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hwkNorm h8DivLim)
  obtain ⟨v₀, hv₀Sphere, φ, hφ, hv₀Lim⟩ := (isCompact_sphere (0 : H₂) 1).isSeqCompact fun k ↦ by
    simpa [Metric.mem_sphere, dist_zero_right] using hvkNorm k
  have hv₀Norm : ‖v₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv₀Sphere
  have hv₀Coderiv : (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative F xBar yBar v₀ :=
    VariationalAnalysis.mem_innerLimitingCoderivative_iff_exists_seq.mpr
      ⟨xh ∘ φ, uk ∘ φ, yh ∘ φ, fun j ↦ vk (φ j) + wk (φ j), fun j ↦ hukMem (φ j),
        hxhLim.comp hφ.tendsto_atTop, hyhLim.comp hφ.tendsto_atTop,
        by simpa using hv₀Lim.add (hwkLim.comp hφ.tendsto_atTop), hukLim.comp hφ.tendsto_atTop⟩
  rw [hKer v₀ hv₀Coderiv, norm_zero] at hv₀Norm
  norm_num at hv₀Norm

/-- **Mordukhovich Coderivative Criterion**: on finite-dimensional real inner product spaces
`H₁, H₂`, a set-valued map `F : H₁ → Set H₂` with closed graph is metrically regular around
`(xBar, yBar)` (with `yBar ∈ F xBar`) if and only if the primal limiting coderivative has trivial
kernel at `(xBar, yBar)`, i.e. `∀ z, 0 ∈ innerLimitingCoderivative F xBar yBar z → z = 0`. -/
theorem isSetMetricallyRegularAround_iff_ker_coderivative_eq_zero
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    {F : H₁ → Set H₂} (hGraph : IsClosed (SetValuedMap.graph F)) {xBar : H₁} {yBar : H₂}
    (hyBar : yBar ∈ F xBar) :
    IsSetMetricallyRegularAround F xBar yBar ↔
      ∀ z : H₂, (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative F xBar yBar z → z = 0 :=
  ⟨fun hReg _ hz ↦ ker_coderivative_eq_zero_of_isSetMetricallyRegularAround hGraph hReg hz,
    isSetMetricallyRegularAround_of_ker_coderivative_eq_zero hGraph hyBar⟩

/-- Single-valued Mordukhovich coderivative criterion for a map `H : H₁ → H₂` with closed graph
between finite-dimensional real inner product spaces. -/
theorem isMetricallyRegularAt_iff_ker_coderivative_eq_zero_of_closed_graph
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    {H : H₁ → H₂} (hGraph : IsClosed (SetValuedMap.graph (fun x ↦ ({H x} : Set H₂))))
    (xBar : H₁) :
    VariationalAnalysis.IsMetricallyRegularAt H xBar ↔
      ∀ z : H₂,
        (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative (fun x ↦ {H x}) xBar (H xBar) z →
          z = 0 := by
  rw [← isSetMetricallyRegularAround_singleton_iff_isMetricallyRegularAt hGraph xBar,
    isSetMetricallyRegularAround_iff_ker_coderivative_eq_zero hGraph rfl]

/-- Single-valued Mordukhovich coderivative criterion for a continuous map `H : H₁ → H₂` between
finite-dimensional real inner product spaces: `IsMetricallyRegularAt H xBar` holds if and only if
`∀ z, 0 ∈ innerLimitingCoderivative (fun x ↦ {H x}) xBar (H xBar) z → z = 0`. -/
theorem isMetricallyRegularAt_iff_ker_coderivative_eq_zero
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    {H : H₁ → H₂} (hCont : Continuous H) (xBar : H₁) :
    VariationalAnalysis.IsMetricallyRegularAt H xBar ↔
      ∀ z : H₂,
        (0 : H₁) ∈ VariationalAnalysis.innerLimitingCoderivative (fun x ↦ {H x}) xBar (H xBar) z →
          z = 0 := by
  have hGraph : IsClosed (SetValuedMap.graph (fun x ↦ ({H x} : Set H₂))) := by
    have hEq : SetValuedMap.graph (fun x ↦ ({H x} : Set H₂)) = {p : H₁ × H₂ | p.2 = H p.1} := by
      ext ⟨x, y⟩; simp [SetValuedMap.mem_graph_iff]
    exact hEq ▸ isClosed_eq continuous_snd (hCont.comp continuous_fst)
  exact isMetricallyRegularAt_iff_ker_coderivative_eq_zero_of_closed_graph hGraph xBar

end MordukhovichCriterion

end MetricRegularityAndCoderivative

end Papers.arxiv_1009_0410
