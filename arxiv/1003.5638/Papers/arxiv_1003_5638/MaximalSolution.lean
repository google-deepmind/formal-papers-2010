module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkat Anantharam, Takis Konstantopoulos,
   "Integral representation of Skorokhod reflection", arXiv:1003.5638 (v1),
   https://arxiv.org/abs/1003.5638. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Dynamics.FixedPoints.Basic
public import Papers.arxiv_1003_5638.DirectRepresentation

/-!
# Maximal Integral Solution and Regulating Function Approximation

This module formalizes Section 4 and the main characterization theorem of Venkat Anantharam and
Takis Konstantopoulos, *"Integral representation of Skorokhod reflection"* (`arXiv:1003.5638`,
`arXiv:1003.5638v1`, 29 March 2010), under standard Lean axioms.

Given two locally finite atomless nonnegative Borel measures `A` and `C` on `ℝ≥0 = [0, ∞)` with net
signed measure `X = A - C`, we construct the decreasing Picard iterates `Q_0 = ∞`,
`Q_{k+1} = Θ(Q_k)` converging pointwise to `Q_∞`, introduce the class `ℛ(X)` of continuous
nondecreasing regulating functions and the contraction-like operator `Φ(B) = B ∘ σ_B` with iterates
`B_1 = C`, `B_{k+1} = Φ(B_k)` converging pointwise to `B_∞`, identify `U = Q* - X(0, ·]` as the
maximal fixed point of `Φ` in `ℛ(X)`, establish the conservation law `Q_k + C = A + B_k`, and prove
that `Q*` is the unique maximal solution of the integral representation equation `Q = Θ(Q)`.

## Main declarations

* `Papers.«arxiv-1003.5638».thetaOpENNReal`, `Papers.«arxiv-1003.5638».thetaIterENNReal`,
  `Papers.«arxiv-1003.5638».thetaSeq`, `Papers.«arxiv-1003.5638».thetaLimit`: the `[0, ∞]`-valued
  extension of `Θ`, decreasing iterates from `Q_0 = ∞` and `Q_1 = A`, pointwise limit `Q_∞`,
  domination `Q ≤ Q_∞` of every fixed point, and post-fixed inequality `Θ(Q_∞) ≤ Q_∞`.
* `Papers.«arxiv-1003.5638».IsRegulatingFunction`,
  `Papers.«arxiv-1003.5638».LocallyFiniteSignedMeasure.IsRegulatingFunction`,
  `Papers.«arxiv-1003.5638».regThreshold`, `Papers.«arxiv-1003.5638».regOp`,
  `Papers.«arxiv-1003.5638».regSeq`, `Papers.«arxiv-1003.5638».regLimit`: regulating functions
  `ℛ(X)`, threshold `σ_B`, operator `Φ`, exact balance `A(σ_B(t)) + B(σ_B(t)) = C(t)`, iterates
  `B_k ↓ B_∞ ∈ ℛ(X)`, and fixed-point theorem `Φ(B_∞) = B_∞`.
* `Papers.«arxiv-1003.5638».skorokhodDeficit`: the Skorokhod deficit `U(t) = Q*(t) - X(0, t]`,
  `U ∈ ℛ(X)`, `Φ(U) = U`, and maximality `B ≤ U` among fixed points of `Φ` in `ℛ(X)`.
* `Papers.«arxiv-1003.5638».thetaSeq_add_cumul_eq_cumul_add_regSeq`,
  `Papers.«arxiv-1003.5638».thetaLimit_eq_skorokhodReflected`,
  `Papers.«arxiv-1003.5638».isGreatest_isIntegralSolution`,
  `Papers.«arxiv-1003.5638».existsUnique_maximal_isIntegralSolution`,
  `Papers.«arxiv-1003.5638».LocallyFiniteSignedMeasure.isGreatest_isIntegralSolution`,
  `LocallyFiniteSignedMeasure.isGreatest_isIntegralSolution_restrictToNNReal`:
  conservation law, `Q_∞ = Q*`, and the main maximal-solution characterization theorem.
* `Papers.«arxiv-1003.5638».atomless_sharpness_dirac_counterexample`,
  `Papers.«arxiv-1003.5638».benchmark_two_regime_maximal`: Dirac-measure sharpness counterexample
  when atomlessness is dropped and non-degenerate two-regime Stieltjes fluid-queue benchmark.

## Source correspondence

* Section 4, lines 422–477 and Lemma 4 (`\label{Qstarsmaller}`) ↔ `thetaOpENNReal`,
  `thetaIterENNReal`, `thetaSeq`, `thetaLimit`, `tendsto_thetaSeq`, `tendsto_thetaIterENNReal`,
  `le_thetaLimit_of_le_thetaOp`, `le_thetaLimit_of_fixedPoint`, `IsIntegralSolution.le_thetaLimit`,
  `skorokhodReflected_le_thetaLimit`, `thetaOp_thetaLimit_le`.
* Section 4, Definition 1, Lemma 5, eqs. (10)–(12) (`\label{Phi}`, `\label{sb}`, `\label{PhiProp}`,
  lines 478–546) ↔ `IsRegulatingFunction`, `LocallyFiniteSignedMeasure.IsRegulatingFunction`,
  `IsSignedDecomposition.isRegulatingFunction_iff`, `regThreshold`, `regOp`,
  `IsRegulatingFunction.cumul_add_regThreshold`,
  `IsRegulatingFunction.lt_cumul_add_iff_regThreshold_lt`,
  `IsRegulatingFunction.abs_regOp_sub_le`, `IsRegulatingFunction.regOp`,
  `IsRegulatingFunction.regOp_le`.
* Section 4, eqs. (13)–(15) (`\label{B1}`, `\label{Bk}`, `\label{Binfty}`) and Lemmas 6–7
  (`\label{Binfreg}`, `\label{Binftyisfixed}`, lines 548–640) ↔ `isRegulatingFunction_cumul_right`,
  `regSeq`, `regLimit`, `tendsto_regSeq`, `abs_regLimit_sub_le`, `isRegulatingFunction_regLimit`,
  `regOp_regLimit`.
* Section 4, eqs. (16)–(17) (`\label{Urep}`, `\label{BBB}`) and Lemmas 8–9 (`\label{BU}`,
  lines 642–746) ↔ `skorokhodDeficit`, `skorokhodDeficit_eq_sSup`,
  `skorokhodDeficit_eq_skorokhodRegulator`, `regThreshold_skorokhodDeficit`,
  `isRegulatingFunction_skorokhodDeficit`, `regOp_skorokhodDeficit`,
  `IsRegulatingFunction.le_skorokhodDeficit_of_regOp_eq`, `isGreatest_regulatingFixedPoint`.
* Section 2, Theorem 1 (`\label{mainthm}`, lines 234–242) and Section 4 proof (lines 748–813) ↔
  `thetaSeq_add_cumul_eq_cumul_add_regSeq`, `thetaLimit_add_cumul_eq_cumul_add_regLimit`,
  `thetaLimit_eq_skorokhodReflected`, `regLimit_eq_skorokhodDeficit`,
  `IsIntegralSolution.le_skorokhodReflected`, `le_skorokhodReflected_of_aemeasurable_setIntegral`,
  `isGreatest_isIntegralSolution`, `existsUnique_maximal_isIntegralSolution`,
  `isGreatest_fixedPoints_thetaOp`, `LocallyFiniteSignedMeasure.isGreatest_isIntegralSolution`,
  `LocallyFiniteSignedMeasure.isGreatest_isIntegralSolution_restrictToNNReal`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Function

namespace Papers.arxiv_1003_5638

/-! ### Extended `[0, ∞]`-valued operator `Θ`, decreasing iterates `Q_k`, and limit `Q_∞` -/

/-- Extended integral operator `Θ(Q)(t) := ∫_{(0, t]} 1_{Q(s) > C(s, t]} dA(s)` acting on
`[0, ∞]`-valued functions `Q : ℝ≥0 → ℝ≥0∞` so that the initial iterate `Q_0 = ∞` is represented
directly. -/
noncomputable def thetaOpENNReal (A C : Measure ℝ≥0) (Q : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 t,
    {s : ℝ≥0 | ENNReal.ofReal (intervalMass C s t) < Q s}.indicator (1 : ℝ≥0 → ℝ≥0∞) s ∂A

/-- Definitional unfolding of `thetaOpENNReal`. -/
theorem thetaOpENNReal_def (A C : Measure ℝ≥0) (Q : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) :
    thetaOpENNReal A C Q t = ∫⁻ s in Ioc 0 t,
      {s : ℝ≥0 | ENNReal.ofReal (intervalMass C s t) < Q s}.indicator (1 : ℝ≥0 → ℝ≥0∞) s ∂A := by
  rfl

/-- Initial value `Θ(Q)(0) = 0` on `ℝ≥0 → ℝ≥0∞`. -/
@[simp, grind =] theorem thetaOpENNReal_zero (A C : Measure ℝ≥0) (Q : ℝ≥0 → ℝ≥0∞) :
    thetaOpENNReal A C Q 0 = 0 := by simp [thetaOpENNReal]

/-- Upper bound `Θ(Q)(t) ≤ A(0, t]` in `ℝ≥0∞`. -/
theorem thetaOpENNReal_le_measure_Ioc (A C : Measure ℝ≥0) (Q : ℝ≥0 → ℝ≥0∞) (t : ℝ≥0) :
    thetaOpENNReal A C Q t ≤ A (Ioc 0 t) :=
  (lintegral_mono fun s ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) s).trans_eq (by simp)

/-- Pointwise monotonicity of the extended operator `Θ` on `ℝ≥0 → ℝ≥0∞`. -/
theorem thetaOpENNReal_mono (A C : Measure ℝ≥0) {Q₁ Q₂ : ℝ≥0 → ℝ≥0∞} (h : Q₁ ≤ Q₂) :
    thetaOpENNReal A C Q₁ ≤ thetaOpENNReal A C Q₂ := fun _ ↦
  lintegral_mono fun s ↦ Set.indicator_le_indicator_of_subset
    (fun u hu ↦ lt_of_lt_of_le hu (h u)) (fun _ ↦ zero_le) s

/-- Compatibility between `thetaOpENNReal` and the real-valued operator `thetaOp`: for any locally
finite measure `A` and any `Q : ℝ≥0 → ℝ`, lifting `Q` via `ENNReal.ofReal` intertwines the two
operators. -/
theorem thetaOpENNReal_ofReal (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    (Q : ℝ≥0 → ℝ) (t : ℝ≥0) :
    thetaOpENNReal A C (fun s ↦ ENNReal.ofReal (Q s)) t = ENNReal.ofReal (thetaOp A C Q t) := by
  have h_set : {s : ℝ≥0 | ENNReal.ofReal (intervalMass C s t) < ENNReal.ofReal (Q s)} =
      {s : ℝ≥0 | intervalMass C s t < Q s} := by
    ext s; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by contrapose! h; exact ENNReal.ofReal_le_ofReal h,
      fun h ↦ (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (intervalMass_nonneg C s t) h)).2 h⟩
  have h_le : ∫⁻ s in Ioc 0 t,
      {s : ℝ≥0 | intervalMass C s t < Q s}.indicator (1 : ℝ≥0 → ℝ≥0∞) s ∂A ≤ A (Ioc 0 t) :=
    (lintegral_mono fun s ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) s).trans_eq (by simp)
  have h_fin := (h_le.trans_lt measure_Ioc_lt_top).ne
  rw [thetaOpENNReal_def, h_set, thetaOp_def, ENNReal.ofReal_toReal h_fin]

/-- Decreasing `[0, ∞]`-valued Picard sequence starting from `Q_0 := ∞` with recursion
`Q_{k+1} := Θ(Q_k)` for all `k ≥ 0`. -/
noncomputable def thetaIterENNReal (A C : Measure ℝ≥0) : ℕ → ℝ≥0 → ℝ≥0∞
  | 0 => fun _ ↦ ∞
  | k + 1 => thetaOpENNReal A C (thetaIterENNReal A C k)

/-- Initial iterate `Q_0(t) = ∞`. -/
@[simp, grind =] theorem thetaIterENNReal_zero (A C : Measure ℝ≥0) (t : ℝ≥0) :
    thetaIterENNReal A C 0 t = ∞ := by rfl

/-- Recursive step `Q_{k+1} = Θ(Q_k)` for `thetaIterENNReal`. -/
@[simp, grind =] theorem thetaIterENNReal_succ (A C : Measure ℝ≥0) (k : ℕ) :
    thetaIterENNReal A C (k + 1) = thetaOpENNReal A C (thetaIterENNReal A C k) := by rfl

/-- First finite iterate `Q_1(t) = A(0, t]` in `ℝ≥0∞`. -/
theorem thetaIterENNReal_one (A C : Measure ℝ≥0) (t : ℝ≥0) :
    thetaIterENNReal A C 1 t = A (Ioc 0 t) := by
  simp [thetaIterENNReal, thetaOpENNReal]

/-- Pointwise antitonicity `Q_k ≥ Q_{k+1}` of `thetaIterENNReal` for all `k ≥ 0`. -/
theorem antitone_thetaIterENNReal (A C : Measure ℝ≥0) : Antitone (thetaIterENNReal A C) :=
  antitone_nat_of_succ_le fun k ↦ by
    induction k with
    | zero => intro _; exact le_top
    | succ k ih => exact thetaOpENNReal_mono A C ih

/-- Real-valued Picard iterates `thetaSeq A C k := Θ^[k](A)` indexing the finite terms
`Q_{k+1}` (`k ≥ 0`), so `thetaSeq A C 0 = cumul A` (`Q_1 = A`) and
`thetaSeq A C (k + 1) = Θ(thetaSeq A C k)`. -/
noncomputable def thetaSeq (A C : Measure ℝ≥0) (k : ℕ) : ℝ≥0 → ℝ :=
  (thetaOp A C)^[k] (cumul A)

/-- Definitional unfolding of `thetaSeq`. -/
theorem thetaSeq_def (A C : Measure ℝ≥0) (k : ℕ) :
    thetaSeq A C k = (thetaOp A C)^[k] (cumul A) := by rfl

/-- Initial real iterate `thetaSeq A C 0 = cumul A` (`Q_1 = A`). -/
@[simp, grind =] theorem thetaSeq_zero (A C : Measure ℝ≥0) : thetaSeq A C 0 = cumul A := by rfl

/-- Recursive step `thetaSeq A C (k + 1) = Θ(thetaSeq A C k)`. -/
@[simp, grind =] theorem thetaSeq_succ (A C : Measure ℝ≥0) (k : ℕ) :
    thetaSeq A C (k + 1) = thetaOp A C (thetaSeq A C k) :=
  Function.iterate_succ_apply' (thetaOp A C) k (cumul A)

/-- Vanishing of every real iterate `thetaSeq A C k` at `t = 0`. -/
theorem thetaSeq_at_zero (A C : Measure ℝ≥0) (k : ℕ) : thetaSeq A C k 0 = 0 := by
  cases k <;> simp

/-- Pointwise nonnegativity `0 ≤ thetaSeq A C k t` for all `k` and `t`. -/
theorem thetaSeq_nonneg (A C : Measure ℝ≥0) (k : ℕ) (t : ℝ≥0) : 0 ≤ thetaSeq A C k t := by
  cases k with
  | zero => exact cumul_nonneg A t
  | succ k => rw [thetaSeq_succ]; exact thetaOp_nonneg A C _ t

/-- Upper bound `thetaSeq A C k t ≤ A(0, t]` for a locally finite measure `A`. -/
theorem thetaSeq_le_cumul (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A] (k : ℕ) (t : ℝ≥0) :
    thetaSeq A C k t ≤ cumul A t := by
  cases k with
  | zero => exact le_rfl
  | succ k => rw [thetaSeq_succ]; exact thetaOp_le_cumul A C _ t

/-- Exact correspondence `Q_{k+1}(t) = ENNReal.ofReal (thetaSeq A C k t)` between the `[0, ∞]`
iterates starting at `Q_0 = ∞` and the real iterates starting at `Q_1 = A`. -/
theorem thetaIterENNReal_succ_eq_ofReal_thetaSeq (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    (k : ℕ) (t : ℝ≥0) :
    thetaIterENNReal A C (k + 1) t = ENNReal.ofReal (thetaSeq A C k t) := by
  induction k generalizing t with
  | zero =>
    rw [thetaIterENNReal_one, thetaSeq_zero, cumul_def, measureReal_def,
      ENNReal.ofReal_toReal measure_Ioc_lt_top.ne]
  | succ k ih =>
    rw [thetaIterENNReal_succ, show thetaIterENNReal A C (k + 1) =
      fun s ↦ ENNReal.ofReal (thetaSeq A C k s) from funext ih,
      thetaOpENNReal_ofReal, thetaSeq_succ]

/-- Pointwise antitonicity `thetaSeq A C (k + 1) ≤ thetaSeq A C k` of the real iterates. -/
theorem antitone_thetaSeq (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A] :
    Antitone (thetaSeq A C) :=
  antitone_nat_of_succ_le fun k ↦ by
    induction k with
    | zero => rw [thetaSeq_succ, thetaSeq_zero]; exact thetaOp_le_cumul A C (cumul A)
    | succ k ih =>
      calc thetaSeq A C (k + 2) = thetaOp A C (thetaSeq A C (k + 1)) := thetaSeq_succ A C (k + 1)
        _ ≤ thetaOp A C (thetaSeq A C k) := thetaOp_mono A C ih
        _ = thetaSeq A C (k + 1) := (thetaSeq_succ A C k).symm

/-- Borel measurability of each real iterate `thetaSeq A C k`. -/
theorem measurable_thetaSeq (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    [IsLocallyFiniteMeasure C] (k : ℕ) : Measurable (thetaSeq A C k) := by
  induction k with
  | zero => exact measurable_cumul A
  | succ k ih => rw [thetaSeq_succ]; exact measurable_thetaOp A C ih

private theorem bddBelow_range_thetaSeq (A C : Measure ℝ≥0) (t : ℝ≥0) :
    BddBelow (Set.range fun k : ℕ ↦ thetaSeq A C k t) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact thetaSeq_nonneg A C k t⟩

/-- Pointwise limit `Q_∞(t) := inf_{k ≥ 0} thetaSeq A C k t = lim_{k → ∞} Q_k(t)` of the
decreasing Picard iterates. -/
noncomputable def thetaLimit (A C : Measure ℝ≥0) (t : ℝ≥0) : ℝ :=
  sInf (Set.range fun k : ℕ ↦ thetaSeq A C k t)

/-- Definitional unfolding of `thetaLimit`. -/
theorem thetaLimit_def (A C : Measure ℝ≥0) (t : ℝ≥0) :
    thetaLimit A C t = sInf (Set.range fun k : ℕ ↦ thetaSeq A C k t) := by rfl

/-- Initial value `Q_∞(0) = 0`. -/
@[simp, grind =] theorem thetaLimit_zero (A C : Measure ℝ≥0) : thetaLimit A C 0 = 0 := by
  simp [thetaLimit, thetaSeq_at_zero]

/-- Pointwise nonnegativity `0 ≤ Q_∞(t)`. -/
theorem thetaLimit_nonneg (A C : Measure ℝ≥0) (t : ℝ≥0) : 0 ≤ thetaLimit A C t :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact thetaSeq_nonneg A C k t)

/-- Pointwise domination `Q_∞(t) ≤ thetaSeq A C k t` for all `k` and `t`. -/
theorem thetaLimit_le_thetaSeq (A C : Measure ℝ≥0) (k : ℕ) (t : ℝ≥0) :
    thetaLimit A C t ≤ thetaSeq A C k t :=
  csInf_le (bddBelow_range_thetaSeq A C t) ⟨k, rfl⟩

/-- Upper bound `Q_∞(t) ≤ A(0, t]`. -/
theorem thetaLimit_le_cumul (A C : Measure ℝ≥0) (t : ℝ≥0) : thetaLimit A C t ≤ cumul A t :=
  thetaLimit_le_thetaSeq A C 0 t

/-- Pointwise convergence `thetaSeq A C k t → Q_∞(t)` as `k → ∞`. -/
theorem tendsto_thetaSeq (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A] (t : ℝ≥0) :
    Tendsto (fun k : ℕ ↦ thetaSeq A C k t) atTop (𝓝 (thetaLimit A C t)) :=
  tendsto_atTop_ciInf (fun _ _ hmn ↦ antitone_thetaSeq A C hmn t) (bddBelow_range_thetaSeq A C t)

/-- Pointwise convergence `Q_k(t) → ENNReal.ofReal (Q_∞(t))` in `ℝ≥0∞` as `k → ∞` starting from
`Q_0 = ∞`. -/
theorem tendsto_thetaIterENNReal (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A] (t : ℝ≥0) :
    Tendsto (fun k : ℕ ↦ thetaIterENNReal A C k t) atTop (𝓝 (ENNReal.ofReal (thetaLimit A C t))) :=
  (tendsto_add_atTop_iff_nat 1).mp <| by
    simp_rw [thetaIterENNReal_succ_eq_ofReal_thetaSeq]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_thetaSeq A C t)

/-- Borel measurability of the limit function `Q_∞`. -/
theorem measurable_thetaLimit (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    [IsLocallyFiniteMeasure C] : Measurable (thetaLimit A C) :=
  measurable_of_tendsto_metrizable (measurable_thetaSeq A C)
    (tendsto_pi_nhds.2 (tendsto_thetaSeq A C))

/-- Every pre-fixed point `Q ≤ Θ(Q)` (without any measurability assumption on `Q`) is pointwise
dominated by `Q_∞`. -/
theorem le_thetaLimit_of_le_thetaOp (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    {Q : ℝ≥0 → ℝ} (hQ : Q ≤ thetaOp A C Q) : Q ≤ thetaLimit A C := by
  have h_iter : ∀ k : ℕ, Q ≤ thetaSeq A C k := fun k ↦ by
    induction k with
    | zero => exact fun t ↦ (hQ t).trans (thetaOp_le_cumul A C Q t)
    | succ k ih => rw [thetaSeq_succ]; exact hQ.trans (thetaOp_mono A C ih)
  exact fun t ↦ le_csInf (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact h_iter k t)

/-- Every fixed point `Θ(Q) = Q` is pointwise dominated by `Q_∞`. -/
theorem le_thetaLimit_of_fixedPoint (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    {Q : ℝ≥0 → ℝ} (hQ : thetaOp A C Q = Q) : Q ≤ thetaLimit A C :=
  le_thetaLimit_of_le_thetaOp A C hQ.ge

/-- Every solution of `IsIntegralSolution A C Q` is pointwise dominated by `Q_∞`. -/
theorem IsIntegralSolution.le_thetaLimit {A C : Measure ℝ≥0}
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C]
    {Q : ℝ≥0 → ℝ} (hQ : IsIntegralSolution A C Q) : Q ≤ thetaLimit A C :=
  le_thetaLimit_of_fixedPoint A C hQ.eq_thetaOp.symm

/-- Pointwise domination `Q* ≤ Q_∞` for locally finite atomless measures `A` and `C`. -/
theorem skorokhodReflected_le_thetaLimit (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    skorokhodReflected A C ≤ thetaLimit A C :=
  (isIntegralSolution_skorokhodReflected A C).le_thetaLimit

/-- Post-fixed inequality `Θ(Q_∞) ≤ Q_∞` obtained by passing `Θ(Q_∞) ≤ Θ(Q_k) = Q_{k+1}` to the
limit `k → ∞`. -/
theorem thetaOp_thetaLimit_le (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A] :
    thetaOp A C (thetaLimit A C) ≤ thetaLimit A C := fun t ↦ by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩; dsimp only
  cases k with
  | zero => rw [thetaSeq_zero]; exact thetaOp_le_cumul A C _ t
  | succ k =>
    rw [thetaSeq_succ]
    exact thetaOp_mono A C (fun s ↦ thetaLimit_le_thetaSeq A C k s) t

/-! ### Regulating functions `ℛ(X)`, threshold `σ_B`, and operator `Φ` -/

/-- A function `B : ℝ≥0 → ℝ` is a regulating function for `(A, C)` (`B ∈ ℛ(X)`) if `B` is
continuous, nondecreasing, vanishes at `0`, and satisfies `0 ≤ X(0, t] + B(t)` for all `t ≥ 0`. -/
structure IsRegulatingFunction (A C : Measure ℝ≥0) (B : ℝ≥0 → ℝ) : Prop where
  /-- Continuity of `B` on `ℝ≥0`. -/
  continuous : Continuous B
  /-- Monotonicity (nondecreasing property) of `B` on `ℝ≥0`. -/
  monotone : Monotone B
  /-- Initial value `B(0) = 0`. -/
  zero_apply : B 0 = 0
  /-- Pointwise regulation condition `0 ≤ X(0, t] + B(t)` for all `t ≥ 0`. -/
  regulates : ∀ t : ℝ≥0, 0 ≤ netCumul A C t + B t

/-- Unfolding characterization of `IsRegulatingFunction`. -/
theorem isRegulatingFunction_iff {A C : Measure ℝ≥0} {B : ℝ≥0 → ℝ} :
    IsRegulatingFunction A C B ↔
      Continuous B ∧ Monotone B ∧ B 0 = 0 ∧ ∀ t : ℝ≥0, 0 ≤ netCumul A C t + B t :=
  ⟨fun ⟨hc, hm, h0, hr⟩ ↦ ⟨hc, hm, h0, hr⟩, fun ⟨hc, hm, h0, hr⟩ ↦ ⟨hc, hm, h0, hr⟩⟩

/-- Pointwise nonnegativity `0 ≤ B(t)` of every regulating function. -/
theorem IsRegulatingFunction.nonneg {A C : Measure ℝ≥0} {B : ℝ≥0 → ℝ}
    (hB : IsRegulatingFunction A C B) (t : ℝ≥0) : 0 ≤ B t :=
  hB.zero_apply ▸ hB.monotone zero_le

/-- Equivalent cumulative form `C(t) ≤ A(t) + B(t)` of the regulation condition. -/
theorem IsRegulatingFunction.cumul_le_cumul_add {A C : Measure ℝ≥0} {B : ℝ≥0 → ℝ}
    (hB : IsRegulatingFunction A C B) (t : ℝ≥0) : cumul C t ≤ cumul A t + B t := by
  linarith [hB.regulates t, netCumul_eq_sub_cumul A C t]

/-- Intrinsic regulating-function predicate `B ∈ ℛ(X)` for a locally finite signed Borel measure
`X` on `ℝ≥0`. -/
structure LocallyFiniteSignedMeasure.IsRegulatingFunction
    (X : LocallyFiniteSignedMeasure ℝ≥0) (B : ℝ≥0 → ℝ) : Prop where
  /-- Continuity of `B` on `ℝ≥0`. -/
  continuous : Continuous B
  /-- Monotonicity of `B` on `ℝ≥0`. -/
  monotone : Monotone B
  /-- Initial value `B(0) = 0`. -/
  zero_apply : B 0 = 0
  /-- Pointwise regulation condition `0 ≤ X((0, t]) + B(t)` for all `t ≥ 0`. -/
  regulates : ∀ t : ℝ≥0, 0 ≤ X.eval (Ioc 0 t) + B t

/-- Unfolding characterization of `LocallyFiniteSignedMeasure.IsRegulatingFunction`. -/
theorem LocallyFiniteSignedMeasure.isRegulatingFunction_iff
    {X : LocallyFiniteSignedMeasure ℝ≥0} {B : ℝ≥0 → ℝ} :
    X.IsRegulatingFunction B ↔
      Continuous B ∧ Monotone B ∧ B 0 = 0 ∧ ∀ t : ℝ≥0, 0 ≤ X.eval (Ioc 0 t) + B t :=
  ⟨fun ⟨hc, hm, h0, hr⟩ ↦ ⟨hc, hm, h0, hr⟩, fun ⟨hc, hm, h0, hr⟩ ↦ ⟨hc, hm, h0, hr⟩⟩

/-- Decomposition invariance of `ℛ(X)`: for any signed decomposition `X = A - C`, regulating
`(A, C)` is equivalent to regulating `X`. -/
theorem IsSignedDecomposition.isRegulatingFunction_iff {X : LocallyFiniteSignedMeasure ℝ≥0}
    {A C : Measure ℝ≥0} (h : IsSignedDecomposition X A C) {B : ℝ≥0 → ℝ} :
    IsRegulatingFunction A C B ↔ X.IsRegulatingFunction B := by
  rw [Papers.arxiv_1003_5638.isRegulatingFunction_iff,
    LocallyFiniteSignedMeasure.isRegulatingFunction_iff]
  simp_rw [h.eval_Ioc_eq_netIncrement, netIncrement_zero_left]

/-- Regulating threshold `σ_B(t) := sup {0 ≤ s ≤ t : A(s) + B(s) - C(t) ≤ 0}`. -/
noncomputable def regThreshold (A C : Measure ℝ≥0) (B : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0 :=
  sSup {s : ℝ≥0 | s ≤ t ∧ cumul A s + B s - cumul C t ≤ 0}

/-- Regulating operator `Φ(B)(t) := B(σ_B(t))`. -/
noncomputable def regOp (A C : Measure ℝ≥0) (B : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  B (regThreshold A C B t)

/-- Definitional unfolding of `regThreshold`. -/
theorem regThreshold_def (A C : Measure ℝ≥0) (B : ℝ≥0 → ℝ) (t : ℝ≥0) :
    regThreshold A C B t = sSup {s : ℝ≥0 | s ≤ t ∧ cumul A s + B s - cumul C t ≤ 0} := by rfl

/-- Definitional unfolding of `regOp`. -/
theorem regOp_def (A C : Measure ℝ≥0) (B : ℝ≥0 → ℝ) (t : ℝ≥0) :
    regOp A C B t = B (regThreshold A C B t) := by rfl

private theorem zero_mem_regSet (A C : Measure ℝ≥0) {B : ℝ≥0 → ℝ} (hB0 : B 0 = 0) (t : ℝ≥0) :
    (0 : ℝ≥0) ∈ {s : ℝ≥0 | s ≤ t ∧ cumul A s + B s - cumul C t ≤ 0} :=
  ⟨zero_le, by simp [hB0, cumul_nonneg]⟩

private theorem bddAbove_regSet (A C : Measure ℝ≥0) (B : ℝ≥0 → ℝ) (t : ℝ≥0) :
    BddAbove {s : ℝ≥0 | s ≤ t ∧ cumul A s + B s - cumul C t ≤ 0} :=
  ⟨t, fun _ hs ↦ hs.1⟩

/-- Upper bound `σ_B(t) ≤ t` when `B 0 = 0`. -/
theorem regThreshold_le_self (A C : Measure ℝ≥0) {B : ℝ≥0 → ℝ} (hB0 : B 0 = 0) (t : ℝ≥0) :
    regThreshold A C B t ≤ t :=
  csSup_le ⟨0, zero_mem_regSet A C hB0 t⟩ fun _ hs ↦ hs.1

/-- Vanishing `σ_B(0) = 0` at `t = 0`. -/
@[simp, grind =] theorem regThreshold_zero (A C : Measure ℝ≥0) (B : ℝ≥0 → ℝ) :
    regThreshold A C B 0 = 0 := by
  let S : Set ℝ≥0 := {s : ℝ≥0 | s ≤ 0 ∧ cumul A s + B s - cumul C 0 ≤ 0}
  change sSup S = 0
  by_cases hne : S.Nonempty
  · exact nonpos_iff_eq_zero.mp (csSup_le hne fun _ hs ↦ hs.1)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty, bot_eq_zero]

/-- Value `Φ(B)(0) = B(0)` at `t = 0`. -/
@[simp, grind =] theorem regOp_zero (A C : Measure ℝ≥0) (B : ℝ≥0 → ℝ) :
    regOp A C B 0 = B 0 := by simp [regOp]

/-- Monotonicity of `t ↦ σ_B(t)` when `C` is locally finite and `B 0 = 0`. -/
theorem monotone_regThreshold (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure C]
    {B : ℝ≥0 → ℝ} (hB0 : B 0 = 0) : Monotone (regThreshold A C B) := fun t₁ t₂ ht ↦
  csSup_le_csSup (bddAbove_regSet A C B t₂) ⟨0, zero_mem_regSet A C hB0 t₁⟩
    fun s ⟨hst₁, hle⟩ ↦ ⟨hst₁.trans ht, by linarith [monotone_cumul C ht]⟩

/-- Order reversal of `B ↦ σ_B`: if `B₂ ≤ B₁` and `B₁ 0 = 0`, then `σ_{B₁} ≤ σ_{B₂}`. -/
theorem antitone_regThreshold_of_le (A C : Measure ℝ≥0) {B₁ B₂ : ℝ≥0 → ℝ}
    (hle : B₂ ≤ B₁) (hB₁0 : B₁ 0 = 0) :
    regThreshold A C B₁ ≤ regThreshold A C B₂ := fun t ↦
  csSup_le_csSup (bddAbove_regSet A C B₂ t) ⟨0, zero_mem_regSet A C hB₁0 t⟩
    fun s ⟨hst, hs⟩ ↦ ⟨hst, by linarith [hle s]⟩

/-- Pointwise contraction bound `Φ(B) ≤ B` for every `B ∈ ℛ(X)`. -/
theorem IsRegulatingFunction.regOp_le {A C : Measure ℝ≥0} {B : ℝ≥0 → ℝ}
    (hB : IsRegulatingFunction A C B) : regOp A C B ≤ B := fun t ↦
  hB.monotone (regThreshold_le_self A C hB.zero_apply t)

/-- Exact balance identity `A(σ_B(t)) + B(σ_B(t)) = C(t)` for any `B ∈ ℛ(X)` when `A` is locally
finite and atomless. -/
theorem IsRegulatingFunction.cumul_add_regThreshold {A C : Measure ℝ≥0}
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    {B : ℝ≥0 → ℝ} (hB : IsRegulatingFunction A C B) (t : ℝ≥0) :
    cumul A (regThreshold A C B t) + B (regThreshold A C B t) = cumul C t := by
  let S : Set ℝ≥0 := {s : ℝ≥0 | s ≤ t ∧ cumul A s + B s - cumul C t ≤ 0}
  have hAB_cont : Continuous (fun s : ℝ≥0 ↦ cumul A s + B s) :=
    (continuous_cumul A).add hB.continuous
  have hS_closed : IsClosed S := isClosed_Iic.inter
    (isClosed_le (hAB_cont.sub continuous_const) continuous_const)
  have hS_compact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hS_closed fun _ hs ↦ ⟨zero_le, hs.1⟩
  have hσ_mem : regThreshold A C B t ∈ S :=
    hS_compact.sSup_mem ⟨0, zero_mem_regSet A C hB.zero_apply t⟩
  refine le_antisymm (by linarith [hσ_mem.2]) ?_
  rcases eq_or_lt_of_le hσ_mem.1 with h_eq | h_lt
  · rw [h_eq]; exact hB.cumul_le_cumul_add t
  · obtain ⟨u, _, hu_mem, hu_tend⟩ := exists_seq_strictAnti_tendsto' h_lt
    have hu_gt : ∀ n : ℕ, cumul C t ≤ cumul A (u n) + B (u n) := fun n ↦ by
      by_contra! hlt
      exact not_le_of_gt (hu_mem n).1
        (le_csSup (bddAbove_regSet A C B t) ⟨(hu_mem n).2.le, by linarith⟩)
    exact ge_of_tendsto' (hAB_cont.continuousAt.tendsto.comp hu_tend) hu_gt

/-- Threshold characterization: for `B ∈ ℛ(X)` and `0 ≤ s ≤ t`, `C(t) < A(s) + B(s)` if and only if
`σ_B(t) < s`. -/
theorem IsRegulatingFunction.lt_cumul_add_iff_regThreshold_lt {A C : Measure ℝ≥0}
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    {B : ℝ≥0 → ℝ} (hB : IsRegulatingFunction A C B) {s t : ℝ≥0} (hst : s ≤ t) :
    cumul C t < cumul A s + B s ↔ regThreshold A C B t < s := by
  refine ⟨fun hlt ↦ ?_, fun hσ ↦ ?_⟩
  · by_contra! hle
    have hbal := hB.cumul_add_regThreshold t
    linarith [monotone_cumul A hle, hB.monotone hle]
  · by_contra! hle
    exact not_le_of_gt hσ (le_csSup (bddAbove_regSet A C B t) ⟨hst, by linarith⟩)

/-- Complementary threshold characterization: for `B ∈ ℛ(X)` and `0 ≤ s ≤ t`,
`A(s) + B(s) ≤ C(t)` if and only if `s ≤ σ_B(t)`. -/
theorem IsRegulatingFunction.cumul_add_le_iff_le_regThreshold {A C : Measure ℝ≥0}
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    {B : ℝ≥0 → ℝ} (hB : IsRegulatingFunction A C B) {s t : ℝ≥0} (hst : s ≤ t) :
    cumul A s + B s ≤ cumul C t ↔ s ≤ regThreshold A C B t := by
  rw [← not_lt, hB.lt_cumul_add_iff_regThreshold_lt hst, not_lt]

/-- Uniform modulus-of-continuity bound `|Φ(B)(t') - Φ(B)(t)| ≤ |C(t') - C(t)|` for every
`B ∈ ℛ(X)`. -/
theorem IsRegulatingFunction.abs_regOp_sub_le {A C : Measure ℝ≥0}
    [IsLocallyFiniteMeasure A] [NullSingletonClass A] [IsLocallyFiniteMeasure C]
    {B : ℝ≥0 → ℝ} (hB : IsRegulatingFunction A C B) (t t' : ℝ≥0) :
    |regOp A C B t' - regOp A C B t| ≤ |cumul C t' - cumul C t| := by
  have h_ord : ∀ u v : ℝ≥0, u ≤ v →
      |regOp A C B v - regOp A C B u| ≤ |cumul C v - cumul C u| := fun u v huv ↦ by
    have hσ : regThreshold A C B u ≤ regThreshold A C B v :=
      monotone_regThreshold A C hB.zero_apply huv
    rw [regOp_def, regOp_def, abs_of_nonneg (sub_nonneg.2 (hB.monotone hσ)),
      abs_of_nonneg (sub_nonneg.2 (monotone_cumul C huv))]
    linarith [monotone_cumul A hσ, hB.cumul_add_regThreshold u, hB.cumul_add_regThreshold v]
  rcases le_total t t' with hle | hge
  · exact h_ord t t' hle
  · rw [abs_sub_comm, abs_sub_comm (cumul C t')]; exact h_ord t' t hge

/-- Invariance of `ℛ(X)` under `Φ`: if `B ∈ ℛ(X)` and `A, C` are locally finite atomless measures,
then `Φ(B) ∈ ℛ(X)`. -/
theorem IsRegulatingFunction.regOp {A C : Measure ℝ≥0}
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C]
    {B : ℝ≥0 → ℝ} (hB : IsRegulatingFunction A C B) :
    IsRegulatingFunction A C (Papers.arxiv_1003_5638.regOp A C B) where
  continuous := by
    rw [Metric.continuous_iff]; intro t₀ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (continuous_cumul C).continuousAt ε hε
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    have hC := hδ ht; rw [Real.dist_eq] at hC ⊢
    exact (hB.abs_regOp_sub_le t₀ t).trans_lt hC
  monotone := hB.monotone.comp (monotone_regThreshold A C hB.zero_apply)
  zero_apply := by rw [regOp_zero, hB.zero_apply]
  regulates t := by
    have hbal := hB.cumul_add_regThreshold t
    have hσ_le := regThreshold_le_self A C hB.zero_apply t
    linarith [netCumul_eq_sub_cumul A C t, regOp_def A C B t, monotone_cumul A hσ_le]

/-- Continuity of the composite arrival path `t ↦ A(σ_B(t))` for `B ∈ ℛ(X)`. -/
theorem IsRegulatingFunction.continuous_cumul_comp_regThreshold {A C : Measure ℝ≥0}
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C]
    {B : ℝ≥0 → ℝ} (hB : IsRegulatingFunction A C B) :
    Continuous (fun t : ℝ≥0 ↦ cumul A (regThreshold A C B t)) := by
  have h_eq : (fun t : ℝ≥0 ↦ cumul A (regThreshold A C B t)) =
      fun t ↦ cumul C t - Papers.arxiv_1003_5638.regOp A C B t :=
    funext fun t ↦ eq_sub_of_add_eq (hB.cumul_add_regThreshold t)
  rw [h_eq]; exact (continuous_cumul C).sub hB.regOp.continuous

/-! ### Decreasing regulating iterates `B_k`, limit `B_∞ ∈ ℛ(X)`, and fixed point `Φ(B_∞) = B_∞` -/

/-- The cumulative service path `B_1(t) := C(0, t]` is a regulating function in `ℛ(X)`. -/
theorem isRegulatingFunction_cumul_right (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    IsRegulatingFunction A C (cumul C) where
  continuous := continuous_cumul C
  monotone := monotone_cumul C
  zero_apply := cumul_zero C
  regulates t := by linarith [netCumul_eq_sub_cumul A C t, cumul_nonneg A t]

/-- Regulating iterates `regSeq A C k := Φ^[k](C)`, so `regSeq A C 0 = cumul C` (`B_1 = C`) and
`regSeq A C (k + 1) = Φ(regSeq A C k)`. -/
noncomputable def regSeq (A C : Measure ℝ≥0) (k : ℕ) : ℝ≥0 → ℝ :=
  (regOp A C)^[k] (cumul C)

/-- Definitional unfolding of `regSeq`. -/
theorem regSeq_def (A C : Measure ℝ≥0) (k : ℕ) :
    regSeq A C k = (regOp A C)^[k] (cumul C) := by rfl

/-- Initial regulating iterate `regSeq A C 0 = cumul C` (`B_1 = C`). -/
@[simp, grind =] theorem regSeq_zero (A C : Measure ℝ≥0) : regSeq A C 0 = cumul C := by rfl

/-- Recursive step `regSeq A C (k + 1) = Φ(regSeq A C k)`. -/
@[simp, grind =] theorem regSeq_succ (A C : Measure ℝ≥0) (k : ℕ) :
    regSeq A C (k + 1) = regOp A C (regSeq A C k) :=
  Function.iterate_succ_apply' (regOp A C) k (cumul C)

/-- Vanishing of every regulating iterate `regSeq A C k` at `t = 0`. -/
theorem regSeq_at_zero (A C : Measure ℝ≥0) (k : ℕ) : regSeq A C k 0 = 0 := by
  induction k with
  | zero => exact cumul_zero C
  | succ k ih => rw [regSeq_succ, regOp_zero, ih]

/-- Pointwise nonnegativity `0 ≤ regSeq A C k t` of all regulating iterates. -/
theorem regSeq_nonneg (A C : Measure ℝ≥0) (k : ℕ) (t : ℝ≥0) : 0 ≤ regSeq A C k t := by
  induction k generalizing t with
  | zero => exact cumul_nonneg C t
  | succ k ih => rw [regSeq_succ, regOp_def]; exact ih _

/-- Every iterate `regSeq A C k` belongs to `ℛ(X)`. -/
theorem isRegulatingFunction_regSeq (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] (k : ℕ) :
    IsRegulatingFunction A C (regSeq A C k) := by
  induction k with
  | zero => exact isRegulatingFunction_cumul_right A C
  | succ k ih => rw [regSeq_succ]; exact ih.regOp

/-- Pointwise antitonicity `regSeq A C (k + 1) ≤ regSeq A C k` of the regulating iterates. -/
theorem antitone_regSeq (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    Antitone (regSeq A C) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [regSeq_succ]; exact (isRegulatingFunction_regSeq A C k).regOp_le

private theorem abs_regSeq_sub_le (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] (k : ℕ) (t t' : ℝ≥0) :
    |regSeq A C k t' - regSeq A C k t| ≤ |cumul C t' - cumul C t| := by
  cases k with
  | zero => exact le_rfl
  | succ k => rw [regSeq_succ]; exact (isRegulatingFunction_regSeq A C k).abs_regOp_sub_le t t'

private theorem bddBelow_range_regSeq (A C : Measure ℝ≥0) (t : ℝ≥0) :
    BddBelow (Set.range fun k : ℕ ↦ regSeq A C k t) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact regSeq_nonneg A C k t⟩

/-- Pointwise limit `B_∞(t) := inf_{k ≥ 0} regSeq A C k t = lim_{k → ∞} B_k(t)` of the decreasing
regulating iterates. -/
noncomputable def regLimit (A C : Measure ℝ≥0) (t : ℝ≥0) : ℝ :=
  sInf (Set.range fun k : ℕ ↦ regSeq A C k t)

/-- Definitional unfolding of `regLimit`. -/
theorem regLimit_def (A C : Measure ℝ≥0) (t : ℝ≥0) :
    regLimit A C t = sInf (Set.range fun k : ℕ ↦ regSeq A C k t) := by rfl

/-- Initial value `B_∞(0) = 0`. -/
@[simp, grind =] theorem regLimit_zero (A C : Measure ℝ≥0) : regLimit A C 0 = 0 := by
  simp [regLimit, regSeq_at_zero]

/-- Pointwise nonnegativity `0 ≤ B_∞(t)`. -/
theorem regLimit_nonneg (A C : Measure ℝ≥0) (t : ℝ≥0) : 0 ≤ regLimit A C t :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨k, rfl⟩; exact regSeq_nonneg A C k t)

/-- Pointwise domination `B_∞(t) ≤ regSeq A C k t` for all `k` and `t`. -/
theorem regLimit_le_regSeq (A C : Measure ℝ≥0) (k : ℕ) (t : ℝ≥0) :
    regLimit A C t ≤ regSeq A C k t :=
  csInf_le (bddBelow_range_regSeq A C t) ⟨k, rfl⟩

/-- Pointwise convergence `regSeq A C k t → B_∞(t)` as `k → ∞`. -/
theorem tendsto_regSeq (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] (t : ℝ≥0) :
    Tendsto (fun k : ℕ ↦ regSeq A C k t) atTop (𝓝 (regLimit A C t)) :=
  tendsto_atTop_ciInf (fun _ _ hmn ↦ antitone_regSeq A C hmn t) (bddBelow_range_regSeq A C t)

/-- Equicontinuity modulus bound `|B_∞(t') - B_∞(t)| ≤ |C(t') - C(t)|` inherited by the limit
`B_∞`. -/
theorem abs_regLimit_sub_le (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] (t t' : ℝ≥0) :
    |regLimit A C t' - regLimit A C t| ≤ |cumul C t' - cumul C t| :=
  le_of_tendsto' (((tendsto_regSeq A C t').sub (tendsto_regSeq A C t)).abs)
    fun k ↦ abs_regSeq_sub_le A C k t t'

/-- Membership `B_∞ ∈ ℛ(X)` of the limit regulating function. -/
theorem isRegulatingFunction_regLimit (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    IsRegulatingFunction A C (regLimit A C) where
  continuous := by
    rw [Metric.continuous_iff]; intro t₀ ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (continuous_cumul C).continuousAt ε hε
    refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
    have hC := hδ ht; rw [Real.dist_eq] at hC ⊢
    exact (abs_regLimit_sub_le A C t₀ t).trans_lt hC
  monotone t₁ t₂ ht := le_csInf (Set.range_nonempty _) <| by
    rintro _ ⟨k, rfl⟩
    exact (regLimit_le_regSeq A C k t₁).trans ((isRegulatingFunction_regSeq A C k).monotone ht)
  zero_apply := regLimit_zero A C
  regulates t := ge_of_tendsto' (tendsto_const_nhds.add (tendsto_regSeq A C t))
    fun k ↦ (isRegulatingFunction_regSeq A C k).regulates t

/-- Fixed-point identity `Φ(B_∞) = B_∞` for the limit regulating function. -/
theorem regOp_regLimit (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    regOp A C (regLimit A C) = regLimit A C := by
  ext t; have hB_inf := isRegulatingFunction_regLimit A C
  refine le_antisymm (hB_inf.regOp_le t) ?_
  let σ : ℕ → ℝ≥0 := fun k ↦ regThreshold A C (regSeq A C k) t
  have hσ_le_inf : ∀ k : ℕ, σ k ≤ regThreshold A C (regLimit A C) t := fun k ↦
    antitone_regThreshold_of_le A C (fun s ↦ regLimit_le_regSeq A C k s) (regSeq_at_zero A C k) t
  have hσ_bdd : BddAbove (Set.range σ) :=
    ⟨regThreshold A C (regLimit A C) t, by rintro _ ⟨k, rfl⟩; exact hσ_le_inf k⟩
  let σ_L : ℝ≥0 := ⨆ k : ℕ, σ k
  have hσ_le_L : ∀ k : ℕ, σ k ≤ σ_L := le_ciSup hσ_bdd
  have hσ_L_le : σ_L ≤ regThreshold A C (regLimit A C) t := ciSup_le hσ_le_inf
  have h_step : ∀ k : ℕ, regSeq A C (k + 1) t ≤ regSeq A C k σ_L := fun k ↦ by
    rw [regSeq_succ, regOp_def]; exact (isRegulatingFunction_regSeq A C k).monotone (hσ_le_L k)
  have h_lim_le : regLimit A C t ≤ regLimit A C σ_L :=
    le_of_tendsto_of_tendsto' ((tendsto_regSeq A C t).comp (tendsto_add_atTop_nat 1))
      (tendsto_regSeq A C σ_L) h_step
  exact h_lim_le.trans (hB_inf.monotone hσ_L_le)

/-! ### Skorokhod deficit `U(t) = Q*(t) - X(0, t]` and fixed-point maximality -/

/-- The Skorokhod deficit `U(t) := Q*(t) - X(0, t]`. -/
noncomputable def skorokhodDeficit (A C : Measure ℝ≥0) (t : ℝ≥0) : ℝ :=
  skorokhodReflected A C t - netCumul A C t

/-- Definitional unfolding of `skorokhodDeficit`. -/
theorem skorokhodDeficit_def (A C : Measure ℝ≥0) (t : ℝ≥0) :
    skorokhodDeficit A C t = skorokhodReflected A C t - netCumul A C t := by rfl

/-- Initial value `U(0) = 0`. -/
@[simp, grind =] theorem skorokhodDeficit_zero (A C : Measure ℝ≥0) :
    skorokhodDeficit A C 0 = 0 := by simp [skorokhodDeficit]

/-- Additive relation `Q*(t) = X(0, t] + U(t)`. -/
theorem skorokhodReflected_eq_netCumul_add_skorokhodDeficit (A C : Measure ℝ≥0) (t : ℝ≥0) :
    skorokhodReflected A C t = netCumul A C t + skorokhodDeficit A C t := by
  simp [skorokhodDeficit]

/-- Cumulative conservation identity `Q*(t) + C(t) = A(t) + U(t)` for `Q*` and `U`. -/
theorem skorokhodReflected_add_cumul_eq_cumul_add_skorokhodDeficit
    (A C : Measure ℝ≥0) (t : ℝ≥0) :
    skorokhodReflected A C t + cumul C t = cumul A t + skorokhodDeficit A C t := by
  linarith [skorokhodDeficit_def A C t, netCumul_eq_sub_cumul A C t]

/-- Running-supremum representation `U(t) = sup_{0 ≤ s ≤ t} (-A(s) + C(s))`. -/
theorem skorokhodDeficit_eq_sSup (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C] (t : ℝ≥0) :
    skorokhodDeficit A C t = sSup ((fun s : ℝ≥0 ↦ -cumul A s + cumul C s) '' Icc 0 t) :=
  skorokhodReflected_sub_netCumul_eq_sSup A C t

/-- Coincidence of `skorokhodDeficit A C` with `skorokhodRegulator (netCumul A C)`. -/
theorem skorokhodDeficit_eq_skorokhodRegulator (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C] :
    skorokhodDeficit A C = skorokhodRegulator (netCumul A C) := by
  ext t; rw [skorokhodDeficit_def, skorokhodReflected_eq_sub_sInf A C t, skorokhodRegulator_def]
  have hba_neg : BddBelow ((netCumul A C) '' Icc 0 t) :=
    ⟨-cumul C t, by rintro _ ⟨s, hs, rfl⟩; linarith [cumul_nonneg A s, monotone_cumul C hs.2,
      netCumul_eq_sub_cumul A C s]⟩
  have hba_min : BddBelow ((fun s : ℝ≥0 ↦ min (netCumul A C s) 0) '' Icc 0 t) := by
    refine ⟨-cumul C t, ?_⟩; rintro _ ⟨s, hs, rfl⟩; refine le_min ?_ ?_
    · linarith [cumul_nonneg A s, monotone_cumul C hs.2, netCumul_eq_sub_cumul A C s]
    · linarith [cumul_nonneg C t]
  have hm_nonpos : sInf ((netCumul A C) '' Icc 0 t) ≤ 0 := by
    simpa using csInf_le hba_neg ⟨0, left_mem_Icc.2 zero_le, rfl⟩
  have h_eq : sInf ((netCumul A C) '' Icc 0 t) =
      sInf ((fun s : ℝ≥0 ↦ min (netCumul A C s) 0) '' Icc 0 t) := by
    refine le_antisymm (le_csInf ((nonempty_Icc.2 zero_le).image _) ?_)
      (le_csInf ((nonempty_Icc.2 zero_le).image _) ?_)
    · rintro _ ⟨s, hs, rfl⟩; exact le_min (csInf_le hba_neg ⟨s, hs, rfl⟩) hm_nonpos
    · rintro _ ⟨s, hs, rfl⟩; exact (csInf_le hba_min ⟨s, hs, rfl⟩).trans (min_le_left _ _)
  linarith

/-- Identification `σ_U(t) = σ*(t)` between the regulating threshold of `U` and the last dominated
time of `Q*`. -/
theorem regThreshold_skorokhodDeficit (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure C] (t : ℝ≥0) :
    regThreshold A C (skorokhodDeficit A C) t = lastDominatedTime A C t := by
  rw [regThreshold_def, lastDominatedTime_def]; congr 1; ext s; simp only [Set.mem_ofPred_eq]
  refine and_congr_right fun hst ↦ ?_
  have hC := intervalMass_eq_sub_cumul C hst
  constructor <;> intro h <;>
    linarith [skorokhodDeficit_def A C s, netCumul_eq_sub_cumul A C s, hC]

/-- The Skorokhod deficit `U` belongs to the class `ℛ(X)` of regulating functions. -/
theorem isRegulatingFunction_skorokhodDeficit (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    IsRegulatingFunction A C (skorokhodDeficit A C) where
  continuous := by
    rw [skorokhodDeficit_eq_skorokhodRegulator]
    exact continuous_skorokhodRegulator (continuous_netCumul A C)
  monotone := by
    rw [skorokhodDeficit_eq_skorokhodRegulator]
    exact monotone_skorokhodRegulator (continuous_netCumul A C)
  zero_apply := skorokhodDeficit_zero A C
  regulates t := by
    rw [← skorokhodReflected_eq_netCumul_add_skorokhodDeficit]
    exact skorokhodReflected_nonneg A C t

/-- The Skorokhod deficit `U` is a fixed point `Φ(U) = U` of the regulating operator `Φ`. -/
theorem regOp_skorokhodDeficit (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    regOp A C (skorokhodDeficit A C) = skorokhodDeficit A C := by
  ext t; have hU := isRegulatingFunction_skorokhodDeficit A C
  refine le_antisymm (hU.regOp_le t) ?_
  let σ := regThreshold A C (skorokhodDeficit A C) t
  rw [regOp_def, skorokhodDeficit_eq_sSup A C t]
  refine csSup_le ((nonempty_Icc.2 zero_le).image _) ?_
  rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
  rcases le_or_gt s σ with hsσ | hσs
  · rw [skorokhodDeficit_eq_sSup A C σ]
    have hba : BddAbove ((fun u : ℝ≥0 ↦ -cumul A u + cumul C u) '' Icc 0 σ) :=
      ⟨cumul C σ, by rintro _ ⟨u, hu, rfl⟩; linarith [cumul_nonneg A u, monotone_cumul C hu.2]⟩
    exact le_csSup hba ⟨s, ⟨hs0, hsσ⟩, rfl⟩
  · have hbal : cumul A σ + skorokhodDeficit A C σ = cumul C t := hU.cumul_add_regThreshold t
    linarith [monotone_cumul A hσs.le, monotone_cumul C hst, hbal]

/-- Every regulating function `B ∈ ℛ(X)` dominates the Skorokhod deficit `U ≤ B`. -/
theorem IsRegulatingFunction.skorokhodDeficit_le {A C : Measure ℝ≥0}
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C]
    {B : ℝ≥0 → ℝ} (hB : IsRegulatingFunction A C B) :
    skorokhodDeficit A C ≤ B := fun t ↦ by
  rw [skorokhodDeficit_eq_sSup A C t]; refine csSup_le ((nonempty_Icc.2 zero_le).image _) ?_
  rintro _ ⟨s, hs, rfl⟩; linarith [hB.cumul_le_cumul_add s, hB.monotone hs.2]

/-- Every fixed point `B ∈ ℛ(X)` of `Φ` (`Φ(B) = B`) is pointwise dominated by the Skorokhod deficit
`B ≤ U`, proved via the decreasing threshold iterates `σ_B^[k](t) ↓ σ_B^{(∞)}(t)`. -/
theorem IsRegulatingFunction.le_skorokhodDeficit_of_regOp_eq {A C : Measure ℝ≥0}
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C]
    {B : ℝ≥0 → ℝ} (hB : IsRegulatingFunction A C B)
    (hfix : Papers.arxiv_1003_5638.regOp A C B = B) :
    B ≤ skorokhodDeficit A C := fun t ↦ by
  let u : ℕ → ℝ≥0 := fun k ↦ (regThreshold A C B)^[k] t
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun k ↦ by
    change (regThreshold A C B)^[k + 1] t ≤ (regThreshold A C B)^[k] t
    rw [Function.iterate_succ_apply']; exact regThreshold_le_self A C hB.zero_apply (u k)
  have hu_bdd : BddBelow (Set.range u) := ⟨0, fun _ _ ↦ zero_le⟩
  let u_inf : ℝ≥0 := ⨅ k : ℕ, u k
  have hu_tend : Tendsto u atTop (𝓝 u_inf) := tendsto_atTop_ciInf hu_anti hu_bdd
  have hu_inf_le : u_inf ≤ t := ciInf_le hu_bdd 0
  have hB_const : ∀ k : ℕ, B (u k) = B t := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      change B ((regThreshold A C B)^[k + 1] t) = B t; rw [Function.iterate_succ_apply']
      change Papers.arxiv_1003_5638.regOp A C B (u k) = B t; rw [congr_fun hfix (u k), ih]
  have hB_inf : B u_inf = B t := by
    have h_lim1 : Tendsto (fun k ↦ B (u k)) atTop (𝓝 (B u_inf)) :=
      hB.continuous.continuousAt.tendsto.comp hu_tend
    have h_lim2 : Tendsto (fun k ↦ B (u k)) atTop (𝓝 (B t)) := by
      simp_rw [hB_const]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h_lim1 h_lim2
  have h_bal_iter : ∀ k : ℕ, cumul A (u (k + 1)) + B (u (k + 1)) = cumul C (u k) := fun k ↦ by
    change cumul A ((regThreshold A C B)^[k + 1] t) +
      B ((regThreshold A C B)^[k + 1] t) = cumul C (u k)
    rw [Function.iterate_succ_apply']; exact hB.cumul_add_regThreshold (u k)
  have h_bal_inf : cumul A u_inf + B u_inf = cumul C u_inf := by
    have hu_succ : Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 u_inf) :=
      hu_tend.comp (tendsto_add_atTop_nat 1)
    have h_lhs : Tendsto (fun k ↦ cumul A (u (k + 1)) + B (u (k + 1))) atTop
        (𝓝 (cumul A u_inf + B u_inf)) :=
      ((continuous_cumul A).continuousAt.tendsto.comp hu_succ).add
        (hB.continuous.continuousAt.tendsto.comp hu_succ)
    have h_rhs : Tendsto (fun k ↦ cumul C (u k)) atTop (𝓝 (cumul C u_inf)) :=
      (continuous_cumul C).continuousAt.tendsto.comp hu_tend
    exact tendsto_nhds_unique h_lhs (by simp_rw [h_bal_iter]; exact h_rhs)
  have hU := isRegulatingFunction_skorokhodDeficit A C
  have hU_inf : B u_inf ≤ skorokhodDeficit A C u_inf := by
    linarith [h_bal_inf, hU.cumul_le_cumul_add u_inf]
  exact hB_inf ▸ hU_inf.trans (hU.monotone hu_inf_le)

/-- `skorokhodDeficit A C` is the greatest fixed point of `Φ` in `ℛ(X)`. -/
theorem isGreatest_regulatingFixedPoint (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    IsGreatest {B : ℝ≥0 → ℝ | IsRegulatingFunction A C B ∧ regOp A C B = B}
      (skorokhodDeficit A C) :=
  ⟨⟨isRegulatingFunction_skorokhodDeficit A C, regOp_skorokhodDeficit A C⟩,
    fun _ ⟨hB, hfix⟩ ↦ hB.le_skorokhodDeficit_of_regOp_eq hfix⟩

/-- Uniqueness of regulating fixed points: any `B ∈ ℛ(X)` satisfying `Φ(B) = B` equals
`skorokhodDeficit A C`. -/
theorem IsRegulatingFunction.eq_skorokhodDeficit_of_regOp_eq {A C : Measure ℝ≥0}
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C]
    {B : ℝ≥0 → ℝ} (hB : IsRegulatingFunction A C B)
    (hfix : Papers.arxiv_1003_5638.regOp A C B = B) :
    B = skorokhodDeficit A C :=
  le_antisymm (hB.le_skorokhodDeficit_of_regOp_eq hfix) hB.skorokhodDeficit_le

/-! ### Conservation law, `Q_∞ = Q*`, and maximal integral solution characterization -/

/-- One-step conservation law: if `B ∈ ℛ(X)` and `Q + C = A + B`, then `Θ(Q) + C = A + Φ(B)`. -/
theorem thetaOp_add_cumul_eq_cumul_add_regOp (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A] [IsLocallyFiniteMeasure C]
    {Q B : ℝ≥0 → ℝ} (hB : IsRegulatingFunction A C B)
    (hcons : ∀ t : ℝ≥0, Q t + cumul C t = cumul A t + B t) (t : ℝ≥0) :
    thetaOp A C Q t + cumul C t = cumul A t + regOp A C B t := by
  have h_iff : ∀ s ∈ Ioc 0 t, intervalMass C s t < Q s ↔ regThreshold A C B t < s := fun s hs ↦ by
    rw [intervalMass_eq_sub_cumul C hs.2, sub_lt_iff_lt_add, hcons s,
      hB.lt_cumul_add_iff_regThreshold_lt hs.2]
  have hθ : thetaOp A C Q t = cumul A t - cumul A (regThreshold A C B t) := by
    rw [thetaOp_eq_intervalMass_of_iff A C h_iff,
      intervalMass_eq_sub_cumul A (regThreshold_le_self A C hB.zero_apply t)]
  linarith [hθ, hB.cumul_add_regThreshold t, regOp_def A C B t]

/-- Conservation law `Q_{k+1}(t) + C(t) = A(t) + B_{k+1}(t)` across all finite iterates `k ≥ 0`. -/
theorem thetaSeq_add_cumul_eq_cumul_add_regSeq (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] (k : ℕ) (t : ℝ≥0) :
    thetaSeq A C k t + cumul C t = cumul A t + regSeq A C k t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [thetaSeq_succ, regSeq_succ]
    exact thetaOp_add_cumul_eq_cumul_add_regOp A C (isRegulatingFunction_regSeq A C k) ih t

/-- Limit conservation law `Q_∞(t) + C(t) = A(t) + B_∞(t)` for all `t ≥ 0`. -/
theorem thetaLimit_add_cumul_eq_cumul_add_regLimit (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] (t : ℝ≥0) :
    thetaLimit A C t + cumul C t = cumul A t + regLimit A C t := by
  have h_lhs : Tendsto (fun k ↦ thetaSeq A C k t + cumul C t) atTop
      (𝓝 (thetaLimit A C t + cumul C t)) :=
    (tendsto_thetaSeq A C t).add tendsto_const_nhds
  have h_rhs : Tendsto (fun k ↦ cumul A t + regSeq A C k t) atTop
      (𝓝 (cumul A t + regLimit A C t)) :=
    tendsto_const_nhds.add (tendsto_regSeq A C t)
  exact tendsto_nhds_unique h_lhs
    (by simp_rw [thetaSeq_add_cumul_eq_cumul_add_regSeq]; exact h_rhs)

/-- Exact limit identification `Q_∞ = Q*` for locally finite atomless measures `A` and `C`. -/
theorem thetaLimit_eq_skorokhodReflected (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    thetaLimit A C = skorokhodReflected A C := by
  have hB_le : regLimit A C ≤ skorokhodDeficit A C :=
    (isRegulatingFunction_regLimit A C).le_skorokhodDeficit_of_regOp_eq (regOp_regLimit A C)
  refine le_antisymm (fun t ↦ ?_) (skorokhodReflected_le_thetaLimit A C)
  linarith [thetaLimit_add_cumul_eq_cumul_add_regLimit A C t, hB_le t,
    skorokhodReflected_add_cumul_eq_cumul_add_skorokhodDeficit A C t]

/-- Exact limit identification `B_∞ = U` between the limit regulating iterate and the Skorokhod
deficit. -/
theorem regLimit_eq_skorokhodDeficit (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    regLimit A C = skorokhodDeficit A C := by
  ext t
  have hQ : thetaLimit A C t = skorokhodReflected A C t :=
    congr_fun (thetaLimit_eq_skorokhodReflected A C) t
  linarith [thetaLimit_add_cumul_eq_cumul_add_regLimit A C t, hQ,
    skorokhodReflected_add_cumul_eq_cumul_add_skorokhodDeficit A C t]

/-- Every pre-fixed point `Q ≤ Θ(Q)` is pointwise dominated by `Q*` when `A` and `C` are locally
finite atomless Borel measures on `ℝ≥0`. -/
theorem le_skorokhodReflected_of_le_thetaOp (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C]
    {Q : ℝ≥0 → ℝ} (hQ : Q ≤ thetaOp A C Q) : Q ≤ skorokhodReflected A C :=
  thetaLimit_eq_skorokhodReflected A C ▸ le_thetaLimit_of_le_thetaOp A C hQ

/-- Pointwise domination `Q ≤ Q*` for every Borel-measurable solution `Q` of the integral
representation equation on `ℝ≥0`. -/
theorem IsIntegralSolution.le_skorokhodReflected {A C : Measure ℝ≥0}
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C]
    {Q : ℝ≥0 → ℝ} (hQ : IsIntegralSolution A C Q) : Q ≤ skorokhodReflected A C :=
  thetaLimit_eq_skorokhodReflected A C ▸ hQ.le_thetaLimit

/-- Pointwise domination `Q ≤ Q*` for any `A`-almost everywhere measurable function `Q` satisfying
the Bochner integral equation on `(0, t]` for all `t ≥ 0`. -/
theorem le_skorokhodReflected_of_aemeasurable_setIntegral (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C]
    {Q : ℝ≥0 → ℝ} (hQm : AEMeasurable Q A)
    (hQ : ∀ t : ℝ≥0, Q t = ∫ s in Ioc 0 t,
      {s : ℝ≥0 | intervalMass C s t < Q s}.indicator (1 : ℝ≥0 → ℝ) s ∂A) :
    Q ≤ skorokhodReflected A C :=
  le_skorokhodReflected_of_le_thetaOp A C fun t ↦ by
    rw [thetaOp_eq_setIntegral_Ioc_of_aemeasurable A C hQm t, ← hQ t]

/-- Maximal-solution characterization (order-theoretic form): for locally finite atomless Borel
measures `A` and `C` on `ℝ≥0`, `skorokhodReflected A C` (`Q*`) is the greatest element of the set
of integral solutions. -/
theorem isGreatest_isIntegralSolution (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    IsGreatest {Q : ℝ≥0 → ℝ | IsIntegralSolution A C Q} (skorokhodReflected A C) :=
  ⟨isIntegralSolution_skorokhodReflected A C, fun _ hQ ↦ hQ.le_skorokhodReflected⟩

/-- Any maximal solution of `IsIntegralSolution A C` coincides with `skorokhodReflected A C`. -/
theorem eq_skorokhodReflected_of_maximal_isIntegralSolution (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C]
    {Q : ℝ≥0 → ℝ} (hQ : IsIntegralSolution A C Q)
    (hmax : ∀ Q' : ℝ≥0 → ℝ, IsIntegralSolution A C Q' → Q' ≤ Q) :
    Q = skorokhodReflected A C :=
  le_antisymm hQ.le_skorokhodReflected (hmax _ (isIntegralSolution_skorokhodReflected A C))

/-- Existence and uniqueness of a maximal integral solution: for locally finite atomless Borel
measures `A` and `C` on `ℝ≥0`, the integral representation equation admits a unique maximal
solution, namely `skorokhodReflected A C`. -/
theorem existsUnique_maximal_isIntegralSolution (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    ∃! Q : ℝ≥0 → ℝ, IsIntegralSolution A C Q ∧
      ∀ Q' : ℝ≥0 → ℝ, IsIntegralSolution A C Q' → Q' ≤ Q :=
  ⟨skorokhodReflected A C,
    ⟨isIntegralSolution_skorokhodReflected A C, fun _ hQ' ↦ hQ'.le_skorokhodReflected⟩,
    fun _ ⟨hQ, hmax⟩ ↦ eq_skorokhodReflected_of_maximal_isIntegralSolution A C hQ hmax⟩

/-- Operator fixed-point characterization: `skorokhodReflected A C` is the greatest fixed point of
`thetaOp A C` on `ℝ≥0 → ℝ` (even without restricting to measurable functions). -/
theorem isGreatest_fixedPoints_thetaOp (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    IsGreatest (Function.fixedPoints (thetaOp A C)) (skorokhodReflected A C) :=
  ⟨(skorokhodReflected_eq_thetaOp A C).symm,
    fun _ hQ ↦ thetaLimit_eq_skorokhodReflected A C ▸ le_thetaLimit_of_fixedPoint A C hQ⟩

/-- Intrinsic signed-measure maximal-solution characterization on `ℝ≥0`: for any locally finite
signed Borel measure `X` on `ℝ≥0` and any decomposition `X = A - C` into locally finite atomless
nonnegative Borel measures, `X.skorokhodReflected` is the greatest solution of
`IsIntegralSolution A C`. -/
theorem LocallyFiniteSignedMeasure.isGreatest_isIntegralSolution
    (X : LocallyFiniteSignedMeasure ℝ≥0) {A C : Measure ℝ≥0}
    [NullSingletonClass A] [NullSingletonClass C] (hdecomp : IsSignedDecomposition X A C) :
    IsGreatest {Q : ℝ≥0 → ℝ | IsIntegralSolution A C Q} X.skorokhodReflected := by
  let _ := hdecomp.isLocallyFinite_left; let _ := hdecomp.isLocallyFinite_right
  rw [← hdecomp.skorokhodReflected_eq]
  exact Papers.arxiv_1003_5638.isGreatest_isIntegralSolution A C

/-- Canonical Jordan-decomposition specialization on `ℝ≥0`: for any atomless locally finite signed
Borel measure `X` on `ℝ≥0`, `X.skorokhodReflected` is the greatest solution of
`IsIntegralSolution X.posPart X.negPart`. -/
theorem LocallyFiniteSignedMeasure.isGreatest_isIntegralSolution_posPart_negPart
    (X : LocallyFiniteSignedMeasure ℝ≥0) [IsAtomlessSignedMeasure X] :
    IsGreatest {Q : ℝ≥0 → ℝ | IsIntegralSolution X.posPart X.negPart Q} X.skorokhodReflected :=
  X.isGreatest_isIntegralSolution X.isSignedDecomposition_posPart_negPart

/-- Whole-line signed-measure maximal-solution characterization: for any locally finite signed Borel
measure `X` on `ℝ` and any decomposition `X = A - C` into locally finite atomless nonnegative Borel
measures on `ℝ`, `X.restrictToNNReal.skorokhodReflected` is the greatest solution of the integral
equation on `ℝ≥0`. -/
theorem LocallyFiniteSignedMeasure.isGreatest_isIntegralSolution_restrictToNNReal
    (X : LocallyFiniteSignedMeasure ℝ) {A C : Measure ℝ}
    [NullSingletonClass A] [NullSingletonClass C] (hdecomp : IsSignedDecomposition X A C) :
    IsGreatest {Q : ℝ≥0 → ℝ |
      IsIntegralSolution (Papers.arxiv_1003_5638.restrictToNNReal A)
        (Papers.arxiv_1003_5638.restrictToNNReal C) Q}
      X.restrictToNNReal.skorokhodReflected :=
  X.restrictToNNReal.isGreatest_isIntegralSolution hdecomp.restrictToNNReal

/-! ### Hypothesis sharpness and two-regime Stieltjes fluid-queue benchmark -/

/-- Sharpness of the atomlessness hypothesis: for `A = C = Measure.dirac 1` on `ℝ≥0` (which are
locally finite Borel measures sharing an atom at `1`), `skorokhodReflected A C = 0`, whereas the
indicator `Q = 1_{[1, ∞)}` solves `IsIntegralSolution A C Q` with `Q 1 = 1 > 0`, so `Q*` fails to
dominate all integral solutions. -/
theorem atomless_sharpness_dirac_counterexample :
    let A : Measure ℝ≥0 := Measure.dirac 1
    let C : Measure ℝ≥0 := Measure.dirac 1
    let Q : ℝ≥0 → ℝ := (Ici (1 : ℝ≥0)).indicator (1 : ℝ≥0 → ℝ)
    IsLocallyFiniteMeasure A ∧ IsLocallyFiniteMeasure C ∧
      skorokhodReflected A C = 0 ∧ IsIntegralSolution A C Q ∧
      skorokhodReflected A C 1 < Q 1 ∧
      ¬IsGreatest {Q' : ℝ≥0 → ℝ | IsIntegralSolution A C Q'} (skorokhodReflected A C) := by
  intro A C Q
  have hQ_meas : Measurable Q := measurable_const.indicator measurableSet_Ici
  have hQ_one : Q 1 = 1 := Set.indicator_of_mem (le_rfl : (1 : ℝ≥0) ∈ Ici 1) _
  have h_Qstar : skorokhodReflected A C = 0 := by
    ext t
    have h_zero : (fun u : ℝ≥0 ↦ netIncrement A C u t) '' Icc 0 t = {0} := by
      ext y; simp only [mem_image, mem_Icc, mem_singleton_iff]
      exact ⟨by rintro ⟨u, _, rfl⟩; simp [A, C, netIncrement_def],
        fun hy ↦ ⟨0, ⟨le_rfl, zero_le⟩, by simp [A, C, netIncrement_def, hy]⟩⟩
    rw [skorokhodReflected_def, h_zero, csSup_singleton]; rfl
  have hQ_sol : IsIntegralSolution A C Q := by
    rw [isIntegralSolution_iff_thetaOp A C]
    refine ⟨hQ_meas, funext fun t ↦ ?_⟩
    rw [thetaOp_eq_measureReal_of_measurable A C hQ_meas t]
    let S : Set ℝ≥0 := {s : ℝ≥0 | s ∈ Ioc 0 t ∧ intervalMass C s t < Q s}
    have hS_meas : MeasurableSet S :=
      measurableSet_Ioc.inter (measurableSet_lt (intervalMass_anti_left C t).measurable hQ_meas)
    change Q t = A.real S
    rw [measureReal_def, Measure.dirac_apply' 1 hS_meas]
    have hC1 : intervalMass C 1 t = 0 := by
      rw [intervalMass_def, measureReal_def, Measure.dirac_apply' 1 measurableSet_Ioc]
      simp
    by_cases ht1 : (1 : ℝ≥0) ≤ t
    · have h1S : (1 : ℝ≥0) ∈ S := ⟨⟨zero_lt_one, ht1⟩, by rw [hC1, hQ_one]; exact zero_lt_one⟩
      have ht_mem : t ∈ Ici (1 : ℝ≥0) := ht1
      simp [Q, Set.indicator_of_mem h1S, Set.indicator_of_mem ht_mem]
    · have h1nS : (1 : ℝ≥0) ∉ S := fun h ↦ ht1 h.1.2
      have ht_nmem : t ∉ Ici (1 : ℝ≥0) := ht1
      simp [Q, Set.indicator_of_notMem h1nS, Set.indicator_of_notMem ht_nmem]
  have h_lt : skorokhodReflected A C 1 < Q 1 := by
    rw [h_Qstar, Pi.zero_apply, hQ_one]; exact zero_lt_one
  have h_not_max : ¬IsGreatest {Q' : ℝ≥0 → ℝ | IsIntegralSolution A C Q'}
      (skorokhodReflected A C) :=
    fun hG ↦ not_le_of_gt h_lt (hG.2 hQ_sol 1)
  exact ⟨inferInstance, inferInstance, h_Qstar, hQ_sol, h_lt, h_not_max⟩

/-- Non-degenerate two-regime Stieltjes fluid-queue benchmark: with constant unit service
`C(0, t] = t` and piecewise-linear arrival `A(0, t] = 2 * max (t - 1, 0)` (zero arrivals on `[0, 1]`
followed by arrival rate `2` on `[1, ∞)`), both boundary reflection and positive queue buildup are
active at `t = 2`, with `U(2) = 1`, `Q*(2) = 1`, and strictly interior last dominated time
`σ*(2) = 3 / 2 ∈ (0, 2)`. -/
theorem benchmark_two_regime_maximal :
    ∃ A C : Measure ℝ≥0,
      IsLocallyFiniteMeasure A ∧ NullSingletonClass A ∧
        IsLocallyFiniteMeasure C ∧ NullSingletonClass C ∧
        (∀ t : ℝ≥0, cumul C t = t) ∧
        (∀ t : ℝ≥0, cumul A t = 2 * max ((t : ℝ) - 1) 0) ∧
        IsGreatest {Q : ℝ≥0 → ℝ | IsIntegralSolution A C Q} (skorokhodReflected A C) ∧
        skorokhodDeficit A C 2 = 1 ∧
        skorokhodReflected A C 2 = 1 ∧
        lastDominatedTime A C 2 = 3 / 2 ∧
        0 < lastDominatedTime A C 2 ∧ lastDominatedTime A C 2 < 2 := by
  have hYC_cont : Continuous (fun t : ℝ≥0 ↦ (t : ℝ)) := NNReal.continuous_coe
  have hYC_mono : Monotone (fun t : ℝ≥0 ↦ (t : ℝ)) := fun _ _ h ↦ NNReal.coe_le_coe.2 h
  let FC := stieltjesOfContinuousMonotone _ hYC_cont hYC_mono
  let C : Measure ℝ≥0 := FC.measure
  let YA : ℝ≥0 → ℝ := fun t ↦ 2 * max ((t : ℝ) - 1) 0
  have hYA_cont : Continuous YA := by dsimp only [YA]; fun_prop
  have hYA_mono : Monotone YA := fun t₁ t₂ h ↦ by
    dsimp only [YA]
    have hc : (t₁ : ℝ) ≤ t₂ := NNReal.coe_le_coe.2 h
    exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (by linarith)) zero_le_two
  let FA := stieltjesOfContinuousMonotone YA hYA_cont hYA_mono
  let A : Measure ℝ≥0 := FA.measure
  have hC_atom : NullSingletonClass C := instNullSingletonClassStieltjesOfContinuousMonotone _ _ _
  have hA_atom : NullSingletonClass A := instNullSingletonClassStieltjesOfContinuousMonotone _ _ _
  have h_cumul_C : ∀ t : ℝ≥0, cumul C t = t := fun t ↦ by
    rw [cumul_def, measureReal_def]; dsimp only [C, FC]
    rw [stieltjesOfContinuousMonotone_measure_Ioc]; simp
  have h_cumul_A : ∀ t : ℝ≥0, cumul A t = 2 * max ((t : ℝ) - 1) 0 := fun t ↦ by
    rw [cumul_def, measureReal_def]; dsimp only [A, FA]
    rw [stieltjesOfContinuousMonotone_measure_Ioc]
    have hYA0 : YA 0 = 0 := by
      dsimp only [YA]; rw [NNReal.coe_zero, max_eq_right (by norm_num), mul_zero]
    have hYAnn : 0 ≤ YA t := by dsimp only [YA]; positivity
    rw [hYA0, sub_zero, ENNReal.toReal_ofReal hYAnn]
  have hU2 : skorokhodDeficit A C 2 = 1 := by
    rw [skorokhodDeficit_eq_sSup A C 2]
    refine IsGreatest.csSup_eq ⟨⟨1, ⟨zero_le, by norm_num⟩, ?_⟩, ?_⟩
    · dsimp only; rw [h_cumul_A 1, h_cumul_C 1]; norm_num
    · rintro _ ⟨s, ⟨_, hs2⟩, rfl⟩
      dsimp only; rw [h_cumul_A s, h_cumul_C s]
      rcases le_total ((s : ℝ) - 1) 0 with hle | hge
      · rw [max_eq_right hle]; linarith
      · rw [max_eq_left hge]; linarith
  have hQ2 : skorokhodReflected A C 2 = 1 := by
    rw [skorokhodReflected_eq_netCumul_add_skorokhodDeficit, netCumul_eq_sub_cumul,
      h_cumul_A 2, h_cumul_C 2, hU2]
    norm_num
  have hσ2 : lastDominatedTime A C 2 = 3 / 2 := by
    let σ := lastDominatedTime A C 2
    have h_bal : skorokhodReflected A C 2 = cumul A 2 - cumul A σ := by
      rw [skorokhodReflected_eq_intervalMass_lastDominatedTime A C 2,
        intervalMass_eq_sub_cumul A (lastDominatedTime_le_self A C 2)]
    rw [hQ2, h_cumul_A 2, h_cumul_A σ] at h_bal
    have hA2 : (2 : ℝ) * max (((2 : ℝ≥0) : ℝ) - 1) 0 = 2 := by norm_num
    have hmax : max ((σ : ℝ) - 1) 0 = 1 / 2 := by linarith
    have hpos : 0 ≤ (σ : ℝ) - 1 := by
      by_contra! hneg; rw [max_eq_right hneg.le] at hmax; norm_num at hmax
    rw [max_eq_left hpos] at hmax
    ext; change (σ : ℝ) = ((3 / 2 : ℝ≥0) : ℝ)
    push_cast; linarith
  refine ⟨A, C, inferInstance, hA_atom, inferInstance, hC_atom, h_cumul_C, h_cumul_A,
    isGreatest_isIntegralSolution A C, hU2, hQ2, hσ2, ?_, ?_⟩ <;>
    (rw [hσ2]; norm_num)

end Papers.arxiv_1003_5638
