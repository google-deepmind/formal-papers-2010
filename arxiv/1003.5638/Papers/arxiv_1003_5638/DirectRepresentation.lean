module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkat Anantharam, Takis Konstantopoulos,
   "Integral representation of Skorokhod reflection", arXiv:1003.5638 (v1),
   https://arxiv.org/abs/1003.5638. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1003_5638.SignedMeasures

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Direct Integral Representation of One-Sided Skorokhod Reflection

This module formalizes the reflected process `Q*`, semigroup and last-dominated-time identities,
the monotone integral operator `Θ`, and the direct proof of the integral representation equation
(Sections 2–3 and early Section 4) of Venkat Anantharam and Takis Konstantopoulos, *"Integral
representation of Skorokhod reflection"* (`arXiv:1003.5638`, `arXiv:1003.5638v1`, 29 March 2010),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-1003.5638».skorokhodReflected`,
  `Papers.«arxiv-1003.5638».LocallyFiniteSignedMeasure.skorokhodReflected`: the reflected process
  `Q*(t) = sup_{0 ≤ s ≤ t} X(s, t]`, its decomposition invariance, running-infimum formula, and
  coincidence with `skorokhodMap (netCumul A C)`.
* `Papers.«arxiv-1003.5638».intervalMass_lt_skorokhodReflected_mono`,
  `Papers.«arxiv-1003.5638».skorokhodReflected_semigroup`,
  `Papers.«arxiv-1003.5638».skorokhodReflected_eq_add_netIncrement`,
  `Papers.«arxiv-1003.5638».lastDominatedTime`: monotonicity of non-emptying, semigroup evolution,
  and exact balance at the last dominated time `σ*(t)`.
* `Papers.«arxiv-1003.5638».thetaOp`, `Papers.«arxiv-1003.5638».IsIntegralSolution`,
  `Papers.«arxiv-1003.5638».skorokhodReflected_eq_thetaOp`,
  `Papers.«arxiv-1003.5638».isIntegralSolution_skorokhodReflected`,
  `Papers.«arxiv-1003.5638».LocallyFiniteSignedMeasure.isIntegralSolution_skorokhodReflected`,
  `Papers.«arxiv-1003.5638».LocallyFiniteSignedMeasure.isIntegralSolution_restrictToNNReal`: the
  monotone integral operator `Θ`, integral equation `Q = Θ(Q)`, and direct integral representation.
* `Papers.«arxiv-1003.5638».benchmark_linear_drift_nonunique`: explicit fluid-queue benchmark
  exhibiting solution multiplicity (`0` and `Q*(t) = t`).

## Source correspondence

* Section 2 (eqs. (2) and (4), lines 182–221) ↔ `skorokhodReflected`,
  `LocallyFiniteSignedMeasure.skorokhodReflected`, `skorokhodReflected_eq_sub_sInf`,
  `isSkorokhodReflection_skorokhodReflected`, `IsIntegralSolution`.
* Section 3, Lemmas 1–3 (`\label{itwontempty}`, `\label{semigroup}`, `\label{asinmypaper}`,
  lines 273–347) ↔ `intervalMass_lt_skorokhodReflected_mono`, `skorokhodReflected_semigroup`,
  `skorokhodReflected_semigroup_sup`, `skorokhodReflected_eq_add_netIncrement`.
* Section 3, eqs. (7a)–(7b) (`\label{before}`, `\label{after}`) and Proposition 1
  (`\label{direct}`, lines 349–390) ↔ `lastDominatedTime`,
  `skorokhodReflected_le_intervalMass_of_le_lastDominatedTime`,
  `intervalMass_lt_skorokhodReflected_of_lastDominatedTime_lt`,
  `skorokhodReflected_lastDominatedTime`, `skorokhodReflected_eq_intervalMass_lastDominatedTime`,
  `skorokhodReflected_eq_thetaOp`, `isIntegralSolution_skorokhodReflected`,
  `LocallyFiniteSignedMeasure.isIntegralSolution_skorokhodReflected`,
  `LocallyFiniteSignedMeasure.isIntegralSolution_restrictToNNReal`.
* Section 4, eqs. (8)–(9) (`\label{thetadef}`, `\label{IProp}`, lines 399–420) ↔ `thetaOp`,
  `thetaOp_mono`, `measurable_thetaOp`, `thetaOp_eq_setIntegral_Ioc`,
  `thetaOp_eq_setIntegral_Ioc_of_aemeasurable`, `isIntegralSolution_iff_thetaOp`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1003_5638

/-! ### Reflected process `Q*`, semigroup properties, and last dominated time `σ*` -/

/-- The reflected process `Q*(t) := sup_{0 ≤ s ≤ t} (A(s, t] - C(s, t])`. -/
noncomputable def skorokhodReflected (A C : Measure ℝ≥0) (t : ℝ≥0) : ℝ :=
  sSup ((fun u : ℝ≥0 ↦ netIncrement A C u t) '' Icc 0 t)

/-- The reflected process `Q*(t) := sup_{0 ≤ s ≤ t} X(s, t]` defined intrinsic to a locally finite
signed measure `X` on `ℝ≥0`. -/
noncomputable def LocallyFiniteSignedMeasure.skorokhodReflected
    (X : LocallyFiniteSignedMeasure ℝ≥0) (t : ℝ≥0) : ℝ :=
  sSup ((fun u : ℝ≥0 ↦ X.eval (Ioc u t)) '' Icc 0 t)

/-- Definitional unfolding of `skorokhodReflected`. -/
theorem skorokhodReflected_def (A C : Measure ℝ≥0) (t : ℝ≥0) :
    skorokhodReflected A C t = sSup ((fun u : ℝ≥0 ↦ netIncrement A C u t) '' Icc 0 t) := by rfl

/-- For `X` on `ℝ`, `X.restrictToNNReal.skorokhodReflected t` evaluates `sup_{0 ≤ s ≤ t} X((s, t])`
directly on real intervals `(s, t] ⊆ ℝ`. -/
theorem LocallyFiniteSignedMeasure.restrictToNNReal_skorokhodReflected
    (X : LocallyFiniteSignedMeasure ℝ) (t : ℝ≥0) :
    X.restrictToNNReal.skorokhodReflected t =
      sSup ((fun u : ℝ≥0 ↦ X.eval (Ioc (u : ℝ) (t : ℝ))) '' Icc 0 t) := by
  simp [LocallyFiniteSignedMeasure.skorokhodReflected]

/-- Decomposition invariance: `Q*` depends only on the signed measure `X = A - C`. -/
theorem IsSignedDecomposition.skorokhodReflected_eq {X : LocallyFiniteSignedMeasure ℝ≥0}
    {A C : Measure ℝ≥0} (h : IsSignedDecomposition X A C) :
    skorokhodReflected A C = X.skorokhodReflected := by
  ext t; simp_rw [LocallyFiniteSignedMeasure.skorokhodReflected, skorokhodReflected,
    h.eval_Ioc_eq_netIncrement]

/-- Intrinsic `X.skorokhodReflected` coincides with `skorokhodReflected X.posPart X.negPart`. -/
@[simp, grind =] theorem LocallyFiniteSignedMeasure.skorokhodReflected_eq_posPart_negPart
    (X : LocallyFiniteSignedMeasure ℝ≥0) :
    X.skorokhodReflected = Papers.arxiv_1003_5638.skorokhodReflected X.posPart X.negPart :=
  X.isSignedDecomposition_posPart_negPart.skorokhodReflected_eq.symm

/-- Initial value `Q*(0) = 0`. -/
@[simp, grind =] theorem skorokhodReflected_zero (A C : Measure ℝ≥0) :
    skorokhodReflected A C 0 = 0 := by simp [skorokhodReflected]

/-- Boundedness above of `{X(u, t] : u ∈ [a, b]}` by `A(0, t]`. -/
theorem bddAbove_netIncrement_Icc (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A] (a b t : ℝ≥0) :
    BddAbove ((fun u : ℝ≥0 ↦ netIncrement A C u t) '' Icc a b) :=
  ⟨cumul A t, by rintro _ ⟨s, _, rfl⟩; linarith [intervalMass_le_cumul A s t,
    intervalMass_nonneg C s t, netIncrement_def A C s t]⟩

/-- Lower bound `X(s, t] ≤ Q*(t)` for `0 ≤ s ≤ t`. -/
theorem le_skorokhodReflected (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    {s t : ℝ≥0} (hst : s ≤ t) : netIncrement A C s t ≤ skorokhodReflected A C t :=
  le_csSup (bddAbove_netIncrement_Icc A C 0 t t) ⟨s, ⟨zero_le, hst⟩, rfl⟩

/-- Nonnegativity `0 ≤ Q*(t)`. -/
theorem skorokhodReflected_nonneg (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A] (t : ℝ≥0) :
    0 ≤ skorokhodReflected A C t := by simpa using le_skorokhodReflected A C (le_rfl : t ≤ t)

/-- Upper bound `Q*(t) ≤ A(0, t]`. -/
theorem skorokhodReflected_le_cumul (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A] (t : ℝ≥0) :
    skorokhodReflected A C t ≤ cumul A t :=
  csSup_le ((nonempty_Icc.2 zero_le).image _) <| by
    rintro _ ⟨s, _, rfl⟩
    linarith [intervalMass_le_cumul A s t, intervalMass_nonneg C s t, netIncrement_def A C s t]

private theorem bddAbove_neg_netCumul_Icc (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure C]
    (t : ℝ≥0) : BddAbove ((fun s : ℝ≥0 ↦ -cumul A s + cumul C s) '' Icc 0 t) :=
  ⟨cumul C t, by rintro _ ⟨s, hs, rfl⟩; linarith [cumul_nonneg A s, monotone_cumul C hs.2]⟩

private theorem bddBelow_netCumul_Icc (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure C] (t : ℝ≥0) :
    BddBelow ((netCumul A C) '' Icc 0 t) :=
  ⟨-cumul C t, by rintro _ ⟨s, hs, rfl⟩; linarith [cumul_nonneg A s, monotone_cumul C hs.2,
    netCumul_eq_sub_cumul A C s]⟩

/-- Running-supremum representation `Q*(t) - X(0, t] = sup_{0 ≤ s ≤ t} (-A(s) + C(s))`. -/
theorem skorokhodReflected_sub_netCumul_eq_sSup (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C] (t : ℝ≥0) :
    skorokhodReflected A C t - netCumul A C t =
      sSup ((fun s : ℝ≥0 ↦ -cumul A s + cumul C s) '' Icc 0 t) := by
  have h_img : (fun u : ℝ≥0 ↦ netIncrement A C u t) '' Icc 0 t =
      (fun s : ℝ≥0 ↦ netCumul A C t + (-cumul A s + cumul C s)) '' Icc 0 t :=
    image_congr fun s hs ↦ by
      rw [netIncrement_eq_sub_netCumul A C hs.2, netCumul_eq_sub_cumul A C s]; ring
  rw [skorokhodReflected, h_img]
  refine le_antisymm (sub_le_iff_le_add'.2 ?_) (le_sub_iff_add_le'.2 ?_)
  · refine csSup_le ((nonempty_Icc.2 zero_le).image _) ?_
    rintro _ ⟨s, hs, rfl⟩; linarith [le_csSup (bddAbove_neg_netCumul_Icc A C t) ⟨s, hs, rfl⟩]
  · rw [← le_sub_iff_add_le']; refine csSup_le ((nonempty_Icc.2 zero_le).image _) ?_
    rintro _ ⟨s, hs, rfl⟩
    have hba : BddAbove
        ((fun u : ℝ≥0 ↦ netCumul A C t + (-cumul A u + cumul C u)) '' Icc 0 t) :=
      h_img ▸ bddAbove_netIncrement_Icc A C 0 t t
    linarith [le_csSup hba ⟨s, hs, rfl⟩]

/-- Running-infimum representation `Q*(t) = X(t) - inf_{0 ≤ s ≤ t} X(s)`. -/
theorem skorokhodReflected_eq_sub_sInf (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C] (t : ℝ≥0) :
    skorokhodReflected A C t = netCumul A C t - sInf ((netCumul A C) '' Icc 0 t) := by
  have h1 := skorokhodReflected_sub_netCumul_eq_sSup A C t
  suffices sSup ((fun s : ℝ≥0 ↦ -cumul A s + cumul C s) '' Icc 0 t) =
      -sInf ((netCumul A C) '' Icc 0 t) by linarith
  refine le_antisymm ?_ (neg_le.mp ?_)
  · refine csSup_le ((nonempty_Icc.2 zero_le).image _) ?_; rintro _ ⟨s, hs, rfl⟩
    linarith [csInf_le (bddBelow_netCumul_Icc A C t) ⟨s, hs, rfl⟩, netCumul_eq_sub_cumul A C s]
  · refine le_csInf ((nonempty_Icc.2 zero_le).image _) ?_; rintro _ ⟨s, hs, rfl⟩
    linarith [le_csSup (bddAbove_neg_netCumul_Icc A C t) ⟨s, hs, rfl⟩, netCumul_eq_sub_cumul A C s]

/-- Coincidence of `Q*` with the canonical one-sided Skorokhod reflection mapping applied to
`t ↦ X(0, t]`. -/
theorem skorokhodReflected_eq_skorokhodMap (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C] :
    skorokhodReflected A C = skorokhodMap (netCumul A C) := by
  ext t
  have h_img : (fun u : ℝ≥0 ↦ netIncrement A C u t) '' Icc 0 t =
      (fun s : ℝ≥0 ↦ netCumul A C t - netCumul A C s) '' Icc 0 t :=
    image_congr fun s hs ↦ netIncrement_eq_sub_netCumul A C hs.2
  rw [skorokhodReflected, h_img, skorokhodMap_def, eq_comm, max_eq_right]
  have hba : BddAbove ((fun s : ℝ≥0 ↦ netCumul A C t - netCumul A C s) '' Icc 0 t) :=
    h_img ▸ bddAbove_netIncrement_Icc A C 0 t t
  simpa using le_csSup hba ⟨0, left_mem_Icc.2 zero_le, rfl⟩

/-- For atomless locally finite measures `A` and `C`, `Q*` solves the standard continuous Skorokhod
reflection problem for `t ↦ X(0, t]`. -/
theorem isSkorokhodReflection_skorokhodReflected (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    IsSkorokhodReflection (netCumul A C) (skorokhodReflected A C)
      (skorokhodRegulator (netCumul A C)) := by
  rw [skorokhodReflected_eq_skorokhodMap A C]
  exact isSkorokhodReflection_skorokhodMap (continuous_netCumul A C) (by simp)

/-- Continuity of `Q*` on `ℝ≥0` for locally finite atomless measures `A, C`. -/
theorem continuous_skorokhodReflected (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    [NullSingletonClass A] [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    Continuous (skorokhodReflected A C) := by
  rw [skorokhodReflected_eq_skorokhodMap A C]
  exact continuous_skorokhodMap (continuous_netCumul A C)

/-- Borel measurability of `Q*` on `ℝ≥0` for locally finite atomless measures `A, C`. -/
theorem measurable_skorokhodReflected (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    [NullSingletonClass A] [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    Measurable (skorokhodReflected A C) := (continuous_skorokhodReflected A C).measurable

/-- Monotonicity of non-emptying: if `0 ≤ s ≤ s' ≤ t` and `Q*(s) > C(s, t]`, then
`Q*(s') > C(s', t]`. -/
theorem intervalMass_lt_skorokhodReflected_mono (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C]
    {s s' t : ℝ≥0} (hss' : s ≤ s') (hs't : s' ≤ t)
    (h : intervalMass C s t < skorokhodReflected A C s) :
    intervalMass C s' t < skorokhodReflected A C s' := by
  have h1 := skorokhodReflected_sub_netCumul_eq_sSup A C s
  have h2 := skorokhodReflected_sub_netCumul_eq_sSup A C s'
  have hCs := intervalMass_eq_sub_cumul C (hss'.trans hs't)
  have hCs' := intervalMass_eq_sub_cumul C hs't
  have hsup_le : sSup ((fun u : ℝ≥0 ↦ -cumul A u + cumul C u) '' Icc 0 s) ≤
      sSup ((fun u : ℝ≥0 ↦ -cumul A u + cumul C u) '' Icc 0 s') :=
    csSup_le_csSup (bddAbove_neg_netCumul_Icc A C s') ((nonempty_Icc.2 zero_le).image _)
      (image_mono (Icc_subset_Icc_right hss'))
  linarith [netCumul_eq_sub_cumul A C s, netCumul_eq_sub_cumul A C s', monotone_cumul A hss']

/-- Semigroup property of `Q*`: for `0 ≤ s ≤ t`,
`Q*(t) = (sup_{s ≤ u ≤ t} X(u, t]) ∨ (Q*(s) + X(s, t])`. -/
theorem skorokhodReflected_semigroup (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C] {s t : ℝ≥0} (hst : s ≤ t) :
    skorokhodReflected A C t =
      max (sSup ((fun u : ℝ≥0 ↦ netIncrement A C u t) '' Icc s t))
        (skorokhodReflected A C s + netIncrement A C s t) := by
  have hunion : Icc 0 t = Icc s t ∪ Icc 0 s := by
    rw [union_comm, Icc_union_Icc_eq_Icc zero_le hst]
  rw [skorokhodReflected, hunion, image_union,
    csSup_union (bddAbove_netIncrement_Icc A C s t t) ((nonempty_Icc.2 hst).image _)
      (bddAbove_netIncrement_Icc A C 0 s t) ((nonempty_Icc.2 zero_le).image _)]
  congr 1
  have h_shift : (fun u : ℝ≥0 ↦ netIncrement A C u t) '' Icc 0 s =
      (fun u : ℝ≥0 ↦ netIncrement A C u s + netIncrement A C s t) '' Icc 0 s :=
    image_congr fun u hu ↦ (netIncrement_add_netIncrement A C hu.2 hst).symm
  rw [h_shift]; refine le_antisymm ?_ (le_sub_iff_add_le.mp ?_)
  · refine csSup_le ((nonempty_Icc.2 zero_le).image _) ?_
    rintro _ ⟨u, hu, rfl⟩; linarith [le_skorokhodReflected A C hu.2]
  · rw [skorokhodReflected]; refine csSup_le ((nonempty_Icc.2 zero_le).image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hba : BddAbove
        ((fun v : ℝ≥0 ↦ netIncrement A C v s + netIncrement A C s t) '' Icc 0 s) :=
      h_shift ▸ bddAbove_netIncrement_Icc A C 0 s t
    linarith [le_csSup hba ⟨u, hu, rfl⟩]

/-- Pointwise-supremum form of the semigroup identity:
`Q*(t) = sup_{s ≤ u ≤ t} (X(u, t] ∨ (Q*(s) + X(s, t]))`. -/
theorem skorokhodReflected_semigroup_sup (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C] {s t : ℝ≥0} (hst : s ≤ t) :
    skorokhodReflected A C t =
      sSup ((fun u : ℝ≥0 ↦ max (netIncrement A C u t)
        (skorokhodReflected A C s + netIncrement A C s t)) '' Icc s t) := by
  rw [skorokhodReflected_semigroup A C hst]
  have hba : BddAbove ((fun u : ℝ≥0 ↦ max (netIncrement A C u t)
      (skorokhodReflected A C s + netIncrement A C s t)) '' Icc s t) := by
    refine ⟨max (cumul A t) (skorokhodReflected A C s + netIncrement A C s t), ?_⟩
    rintro _ ⟨u, _, rfl⟩; refine max_le_max ?_ le_rfl
    linarith [intervalMass_le_cumul A u t, intervalMass_nonneg C u t, netIncrement_def A C u t]
  refine le_antisymm (max_le ?_ ?_) ?_
  · refine csSup_le ((nonempty_Icc.2 hst).image _) ?_
    rintro _ ⟨u, hu, rfl⟩; exact (le_max_left _ _).trans (le_csSup hba ⟨u, hu, rfl⟩)
  · exact (le_max_right _ _).trans (le_csSup hba ⟨s, left_mem_Icc.2 hst, rfl⟩)
  · refine csSup_le ((nonempty_Icc.2 hst).image _) ?_; rintro _ ⟨u, hu, rfl⟩
    exact max_le_max (le_csSup (bddAbove_netIncrement_Icc A C s t t) ⟨u, hu, rfl⟩) le_rfl

/-- Additive evolution when not emptying: if `0 ≤ s ≤ t` and `Q*(s) ≥ C(s, t]`, then
`Q*(t) = Q*(s) + X(s, t]`. -/
theorem skorokhodReflected_eq_add_netIncrement (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [IsLocallyFiniteMeasure C]
    {s t : ℝ≥0} (hst : s ≤ t) (h : intervalMass C s t ≤ skorokhodReflected A C s) :
    skorokhodReflected A C t = skorokhodReflected A C s + netIncrement A C s t := by
  rw [skorokhodReflected_semigroup A C hst, max_eq_right]
  refine csSup_le ((nonempty_Icc.2 hst).image _) ?_; rintro _ ⟨u, ⟨hsu, hut⟩, rfl⟩
  have hCu : intervalMass C s u ≤ skorokhodReflected A C s :=
    (intervalMass_mono_right C s hut).trans h
  linarith [hCu, intervalMass_add_intervalMass C hsu hut, intervalMass_anti_left A t hsu,
    netIncrement_def A C u t, netIncrement_def A C s t]

/-- Last dominated time `σ*(t) := sup {0 ≤ s ≤ t : Q*(s) ≤ C(s, t]}`. -/
noncomputable def lastDominatedTime (A C : Measure ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  sSup {s : ℝ≥0 | s ≤ t ∧ skorokhodReflected A C s ≤ intervalMass C s t}

/-- Definitional unfolding of `lastDominatedTime`. -/
theorem lastDominatedTime_def (A C : Measure ℝ≥0) (t : ℝ≥0) :
    lastDominatedTime A C t =
      sSup {s : ℝ≥0 | s ≤ t ∧ skorokhodReflected A C s ≤ intervalMass C s t} := by rfl

private theorem zero_mem_dominatedSet (A C : Measure ℝ≥0) (t : ℝ≥0) :
    (0 : ℝ≥0) ∈ {s : ℝ≥0 | s ≤ t ∧ skorokhodReflected A C s ≤ intervalMass C s t} :=
  ⟨zero_le, by simp [cumul_nonneg]⟩

private theorem bddAbove_dominatedSet (A C : Measure ℝ≥0) (t : ℝ≥0) :
    BddAbove {s : ℝ≥0 | s ≤ t ∧ skorokhodReflected A C s ≤ intervalMass C s t} :=
  ⟨t, fun _ hs ↦ hs.1⟩

/-- Upper bound `σ*(t) ≤ t`. -/
theorem lastDominatedTime_le_self (A C : Measure ℝ≥0) (t : ℝ≥0) : lastDominatedTime A C t ≤ t :=
  csSup_le ⟨0, zero_mem_dominatedSet A C t⟩ fun _ hs ↦ hs.1

/-- Initial value `σ*(0) = 0`. -/
@[simp, grind =] theorem lastDominatedTime_zero (A C : Measure ℝ≥0) :
    lastDominatedTime A C 0 = 0 := nonpos_iff_eq_zero.mp (lastDominatedTime_le_self A C 0)

/-- Strict positivity strictly after `σ*(t)`: if `σ*(t) < s ≤ t`, then `C(s, t] < Q*(s)`. -/
theorem intervalMass_lt_skorokhodReflected_of_lastDominatedTime_lt (A C : Measure ℝ≥0)
    {s t : ℝ≥0} (hσ : lastDominatedTime A C t < s) (hst : s ≤ t) :
    intervalMass C s t < skorokhodReflected A C s := by
  by_contra! hle; exact not_le_of_gt hσ (le_csSup (bddAbove_dominatedSet A C t) ⟨hst, hle⟩)

/-- Domination up to `σ*(t)`: if `0 ≤ s ≤ σ*(t)`, then `Q*(s) ≤ C(s, t]`. -/
theorem skorokhodReflected_le_intervalMass_of_le_lastDominatedTime (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C]
    {s t : ℝ≥0} (hs : s ≤ lastDominatedTime A C t) :
    skorokhodReflected A C s ≤ intervalMass C s t := by
  let D : Set ℝ≥0 := {u : ℝ≥0 | u ≤ t ∧ skorokhodReflected A C u ≤ intervalMass C u t}
  have hD_closed : IsClosed D := isClosed_Iic.inter
    (isClosed_le (continuous_skorokhodReflected A C) (continuous_intervalMass_left C t))
  have hD_compact : IsCompact D :=
    isCompact_Icc.of_isClosed_subset hD_closed (fun _ hu ↦ ⟨zero_le, hu.1⟩)
  have hσ_mem : lastDominatedTime A C t ∈ D :=
    hD_compact.sSup_mem ⟨0, zero_mem_dominatedSet A C t⟩
  by_contra! hgt
  exact not_lt_of_ge hσ_mem.2 (intervalMass_lt_skorokhodReflected_mono A C hs hσ_mem.1 hgt)

/-- Exact balance at `σ*(t)`: `Q*(σ*(t)) = C(σ*(t), t]` for all `t ≥ 0`. -/
theorem skorokhodReflected_lastDominatedTime (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] (t : ℝ≥0) :
    skorokhodReflected A C (lastDominatedTime A C t) =
      intervalMass C (lastDominatedTime A C t) t := by
  refine le_antisymm (skorokhodReflected_le_intervalMass_of_le_lastDominatedTime A C le_rfl) ?_
  rcases eq_or_lt_of_le (lastDominatedTime_le_self A C t) with h_eq | h_lt
  · simp [h_eq, skorokhodReflected_nonneg]
  · obtain ⟨u, _, hu_mem, hu_tend⟩ := exists_seq_strictAnti_tendsto' h_lt
    exact le_of_tendsto_of_tendsto'
      ((continuous_intervalMass_left C t).continuousAt.tendsto.comp hu_tend)
      ((continuous_skorokhodReflected A C).continuousAt.tendsto.comp hu_tend) fun n ↦
        (intervalMass_lt_skorokhodReflected_of_lastDominatedTime_lt A C
          (hu_mem n).1 (hu_mem n).2.le).le

/-- Exact arrival-mass formula `Q*(t) = A(σ*(t), t]`. -/
theorem skorokhodReflected_eq_intervalMass_lastDominatedTime (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] (t : ℝ≥0) :
    skorokhodReflected A C t = intervalMass A (lastDominatedTime A C t) t := by
  have hbal := skorokhodReflected_lastDominatedTime A C t
  rw [skorokhodReflected_eq_add_netIncrement A C (lastDominatedTime_le_self A C t) hbal.ge,
    hbal, netIncrement_def]; ring

/-! ### Integral operator `Θ`, integral equation, and direct integral representation -/

/-- The monotone integral operator `Θ(Q)(t) := ∫_0^t 1_{Q(s) > C(s, t]} dA(s)`. -/
noncomputable def thetaOp (A C : Measure ℝ≥0) (Q : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (∫⁻ s in Ioc 0 t,
    {s : ℝ≥0 | intervalMass C s t < Q s}.indicator (1 : ℝ≥0 → ℝ≥0∞) s ∂A).toReal

/-- Definitional unfolding of `thetaOp`. -/
theorem thetaOp_def (A C : Measure ℝ≥0) (Q : ℝ≥0 → ℝ) (t : ℝ≥0) :
    thetaOp A C Q t = (∫⁻ s in Ioc 0 t,
      {s : ℝ≥0 | intervalMass C s t < Q s}.indicator (1 : ℝ≥0 → ℝ≥0∞) s ∂A).toReal := by rfl

/-- Initial value `Θ(Q)(0) = 0`. -/
@[simp, grind =] theorem thetaOp_zero (A C : Measure ℝ≥0) (Q : ℝ≥0 → ℝ) : thetaOp A C Q 0 = 0 := by
  simp [thetaOp]

/-- Pointwise nonnegativity `0 ≤ Θ(Q)(t)`. -/
theorem thetaOp_nonneg (A C : Measure ℝ≥0) (Q : ℝ≥0 → ℝ) (t : ℝ≥0) : 0 ≤ thetaOp A C Q t :=
  ENNReal.toReal_nonneg

private theorem setLIntegral_indicator_le (A C : Measure ℝ≥0) (Q : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫⁻ s in Ioc 0 t, {s : ℝ≥0 | intervalMass C s t < Q s}.indicator (1 : ℝ≥0 → ℝ≥0∞) s ∂A ≤
      A (Ioc 0 t) :=
  (lintegral_mono fun s ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le) s).trans_eq (by simp)

/-- Pointwise arrival-mass bound `Θ(Q)(t) ≤ A(0, t]`. -/
theorem thetaOp_le_cumul (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    (Q : ℝ≥0 → ℝ) (t : ℝ≥0) : thetaOp A C Q t ≤ cumul A t := by
  rw [cumul_def, measureReal_def]
  exact ENNReal.toReal_mono measure_Ioc_lt_top.ne (setLIntegral_indicator_le A C Q t)

/-- Pointwise monotonicity of `Θ`: `Q₁ ≤ Q₂ → Θ(Q₁) ≤ Θ(Q₂)`. -/
theorem thetaOp_mono (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    {Q₁ Q₂ : ℝ≥0 → ℝ} (h : Q₁ ≤ Q₂) : thetaOp A C Q₁ ≤ thetaOp A C Q₂ := fun t ↦ by
  refine ENNReal.toReal_mono
    ((setLIntegral_indicator_le A C Q₂ t).trans_lt measure_Ioc_lt_top).ne ?_
  refine lintegral_mono fun s ↦ Set.indicator_le_indicator_of_subset
    (s := {u : ℝ≥0 | intervalMass C u t < Q₁ u}) (t := {u : ℝ≥0 | intervalMass C u t < Q₂ u})
    (fun u hu ↦ lt_of_lt_of_le hu (h u)) (fun _ ↦ zero_le) s

/-- Evaluation of `Θ(Q)(t)` as the real `A`-measure of `{s ∈ (0, t] : C(s, t] < Q(s)}` when `Q` is
Borel measurable. -/
theorem thetaOp_eq_measureReal_of_measurable (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure C]
    {Q : ℝ≥0 → ℝ} (hQ : Measurable Q) (t : ℝ≥0) :
    thetaOp A C Q t = A.real {s : ℝ≥0 | s ∈ Ioc 0 t ∧ intervalMass C s t < Q s} := by
  have hS : MeasurableSet {s : ℝ≥0 | intervalMass C s t < Q s} :=
    measurableSet_lt (intervalMass_anti_left C t).measurable hQ
  rw [thetaOp, lintegral_indicator_one hS, Measure.restrict_apply hS, inter_comm, measureReal_def]
  rfl

/-- `Θ` maps Borel-measurable functions on `ℝ≥0` to Borel-measurable functions on `ℝ≥0`. -/
theorem measurable_thetaOp (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    [IsLocallyFiniteMeasure C] {Q : ℝ≥0 → ℝ} (hQ : Measurable Q) : Measurable (thetaOp A C Q) := by
  let S : Set (ℝ≥0 × ℝ≥0) :=
    {p : ℝ≥0 × ℝ≥0 | p.1 ∈ Ioc 0 p.2 ∧ intervalMass C p.1 p.2 < Q p.1}
  have hS : MeasurableSet S :=
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_snd)).inter
      (measurableSet_lt (measurable_intervalMass C) (hQ.comp measurable_fst))
  rw [show thetaOp A C Q = fun t ↦ (A ((fun s : ℝ≥0 ↦ (s, t)) ⁻¹' S)).toReal from
    funext fun t ↦ thetaOp_eq_measureReal_of_measurable A C hQ t]
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hS)

/-- For Borel-measurable `Q`, `Θ(Q)(t)` agrees with `∫ s in Ioc 0 t, 1_{Q(s) > C(s, t]}(s) dA(s)`.
-/
theorem thetaOp_eq_setIntegral_Ioc (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure C] {Q : ℝ≥0 → ℝ} (hQ : Measurable Q) (t : ℝ≥0) :
    thetaOp A C Q t =
      ∫ s in Ioc 0 t, {s : ℝ≥0 | intervalMass C s t < Q s}.indicator (1 : ℝ≥0 → ℝ) s ∂A := by
  have hS : MeasurableSet {s : ℝ≥0 | intervalMass C s t < Q s} :=
    measurableSet_lt (intervalMass_anti_left C t).measurable hQ
  rw [thetaOp_eq_measureReal_of_measurable A C hQ t, integral_indicator hS]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one,
    Measure.restrict_restrict hS, inter_comm]; rfl

/-- For any `A`-almost everywhere measurable `Q`, `Θ(Q)(t)` agrees with the Bochner integral
`∫ s in Ioc 0 t, 1_{Q(s) > C(s, t]}(s) dA(s)`. -/
theorem thetaOp_eq_setIntegral_Ioc_of_aemeasurable (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure C] {Q : ℝ≥0 → ℝ} (hQ : AEMeasurable Q A) (t : ℝ≥0) :
    thetaOp A C Q t =
      ∫ s in Ioc 0 t, {s : ℝ≥0 | intervalMass C s t < Q s}.indicator (1 : ℝ≥0 → ℝ) s ∂A := by
  have h_ae : ∀ᵐ s ∂(A.restrict (Ioc 0 t)), Q s = hQ.mk Q s := ae_restrict_of_ae hQ.ae_eq_mk
  have h_lhs : thetaOp A C Q t = thetaOp A C (hQ.mk Q) t := by
    rw [thetaOp_def, thetaOp_def]; congr 1; refine lintegral_congr_ae ?_
    filter_upwards [h_ae] with s hs
    by_cases hlt : intervalMass C s t < hQ.mk Q s
    · simp [Set.indicator_of_mem, hs, hlt]
    · simp [Set.indicator_of_notMem, hs, hlt]
  have h_rhs : (∫ s in Ioc 0 t,
        {s : ℝ≥0 | intervalMass C s t < hQ.mk Q s}.indicator (1 : ℝ≥0 → ℝ) s ∂A) =
      ∫ s in Ioc 0 t, {s : ℝ≥0 | intervalMass C s t < Q s}.indicator (1 : ℝ≥0 → ℝ) s ∂A := by
    refine integral_congr_ae ?_
    filter_upwards [h_ae] with s hs
    by_cases hlt : intervalMass C s t < hQ.mk Q s
    · simp [Set.indicator_of_mem, hs, hlt]
    · simp [Set.indicator_of_notMem, hs, hlt]
  rw [h_lhs, thetaOp_eq_setIntegral_Ioc A C hQ.measurable_mk t, h_rhs]

/-- Under `[NullSingletonClass A]`, the Bochner integral over `[0, t]` coincides with `Θ(Q)(t)`. -/
theorem thetaOp_eq_setIntegral_Icc (A C : Measure ℝ≥0)
    [NullSingletonClass A] [IsLocallyFiniteMeasure C] {Q : ℝ≥0 → ℝ} (hQ : Measurable Q) (t : ℝ≥0) :
    thetaOp A C Q t =
      ∫ s in Icc 0 t, {s : ℝ≥0 | intervalMass C s t < Q s}.indicator (1 : ℝ≥0 → ℝ) s ∂A := by
  rw [thetaOp_eq_setIntegral_Ioc A C hQ t]; exact setIntegral_congr_set Ioc_ae_eq_Icc

/-- Threshold evaluation of `Θ`: if on `(0, t]` the condition `C(s, t] < Q(s)` is equivalent to
`u < s`, then `Θ(Q)(t) = A(u, t]`. -/
theorem thetaOp_eq_intervalMass_of_iff (A C : Measure ℝ≥0)
    {Q : ℝ≥0 → ℝ} {u t : ℝ≥0} (h : ∀ s ∈ Ioc 0 t, intervalMass C s t < Q s ↔ u < s) :
    thetaOp A C Q t = intervalMass A u t := by
  have h_congr : ∀ᵐ s ∂(A.restrict (Ioc 0 t)),
      {s : ℝ≥0 | intervalMass C s t < Q s}.indicator (1 : ℝ≥0 → ℝ≥0∞) s =
        (Ioi u).indicator (1 : ℝ≥0 → ℝ≥0∞) s := by
    rw [ae_restrict_iff' measurableSet_Ioc]; refine Eventually.of_forall fun s hs ↦ ?_
    by_cases hu : u < s
    · simp [Set.indicator_of_mem, hu, (h s hs).2 hu]
    · simp [Set.indicator_of_notMem, hu, mt (h s hs).1 hu]
  rw [thetaOp, lintegral_congr_ae h_congr, lintegral_indicator_one measurableSet_Ioi,
    Measure.restrict_apply measurableSet_Ioi, intervalMass_def, measureReal_def]
  congr 2; ext s; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
  exact ⟨fun ⟨hus, _, hst⟩ ↦ ⟨hus, hst⟩, fun ⟨hus, hst⟩ ↦ ⟨hus, zero_le.trans_lt hus, hst⟩⟩

/-- When `C(s, t] < Q(s)` holds across all of `(0, t]`, `Θ(Q)(t) = A(0, t]`. -/
theorem thetaOp_eq_cumul_of_gt (A C : Measure ℝ≥0)
    {Q : ℝ≥0 → ℝ} {t : ℝ≥0} (h : ∀ s ∈ Ioc 0 t, intervalMass C s t < Q s) :
    thetaOp A C Q t = cumul A t := by
  rw [← intervalMass_zero_left]
  exact thetaOp_eq_intervalMass_of_iff A C fun s hs ↦ ⟨fun _ ↦ hs.1, fun _ ↦ h s hs⟩

/-- A Borel-measurable function `Q : ℝ≥0 → ℝ` solves the integral representation equation for
`(A, C)` if `Q(t) = ∫ s in Ioc 0 t, 1_{Q(s) > C(s, t]}(s) dA(s)` for all `t ≥ 0`. -/
structure IsIntegralSolution (A C : Measure ℝ≥0) (Q : ℝ≥0 → ℝ) : Prop where
  /-- Borel measurability of the candidate solution `Q`. -/
  measurable : Measurable Q
  /-- Pointwise integral identity `Q(t) = ∫_{(0, t]} 1_{Q(s) > C(s, t]} dA(s)`. -/
  eq_setIntegral : ∀ t : ℝ≥0,
    Q t = ∫ s in Ioc 0 t, {s : ℝ≥0 | intervalMass C s t < Q s}.indicator (1 : ℝ≥0 → ℝ) s ∂A

/-- Unfolding characterization of `IsIntegralSolution`. -/
theorem isIntegralSolution_iff {A C : Measure ℝ≥0} {Q : ℝ≥0 → ℝ} :
    IsIntegralSolution A C Q ↔ Measurable Q ∧ ∀ t : ℝ≥0,
      Q t = ∫ s in Ioc 0 t, {s : ℝ≥0 | intervalMass C s t < Q s}.indicator (1 : ℝ≥0 → ℝ) s ∂A :=
  ⟨fun ⟨hm, he⟩ ↦ ⟨hm, he⟩, fun ⟨hm, he⟩ ↦ ⟨hm, he⟩⟩

/-- Pointwise nonnegativity `0 ≤ Q(t)` of every integral solution. -/
theorem IsIntegralSolution.nonneg {A C : Measure ℝ≥0} {Q : ℝ≥0 → ℝ}
    (h : IsIntegralSolution A C Q) (t : ℝ≥0) : 0 ≤ Q t := by
  rw [h.eq_setIntegral t]
  exact integral_nonneg fun s ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s

/-- Initial value `Q(0) = 0` of every integral solution. -/
theorem IsIntegralSolution.zero_apply {A C : Measure ℝ≥0} {Q : ℝ≥0 → ℝ}
    (h : IsIntegralSolution A C Q) : Q 0 = 0 := by simp [h.eq_setIntegral 0]

/-- Equivalence between `IsIntegralSolution A C Q` and measurable fixed points `Q = Θ(Q)`. -/
theorem isIntegralSolution_iff_thetaOp (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure C] {Q : ℝ≥0 → ℝ} :
    IsIntegralSolution A C Q ↔ Measurable Q ∧ Q = thetaOp A C Q :=
  ⟨fun ⟨hm, heq⟩ ↦ ⟨hm, funext fun t ↦ by rw [heq t, thetaOp_eq_setIntegral_Ioc A C hm t]⟩,
    fun ⟨hm, heq⟩ ↦ ⟨hm, fun t ↦ by rw [congr_fun heq t, thetaOp_eq_setIntegral_Ioc A C hm t]⟩⟩

/-- Every solution of `IsIntegralSolution A C Q` is a fixed point `Q = Θ(Q)`. -/
theorem IsIntegralSolution.eq_thetaOp {A C : Measure ℝ≥0}
    [IsLocallyFiniteMeasure C] {Q : ℝ≥0 → ℝ}
    (h : IsIntegralSolution A C Q) : Q = thetaOp A C Q :=
  ((isIntegralSolution_iff_thetaOp A C).1 h).2

/-- Under `[NullSingletonClass A]`, solving the integral equation on `(0, t]` is equivalent to
solving it on `[0, t]`. -/
theorem isIntegralSolution_iff_setIntegral_Icc (A C : Measure ℝ≥0)
    [NullSingletonClass A] [IsLocallyFiniteMeasure C] {Q : ℝ≥0 → ℝ} :
    IsIntegralSolution A C Q ↔ Measurable Q ∧ ∀ t : ℝ≥0,
      Q t = ∫ s in Icc 0 t, {s : ℝ≥0 | intervalMass C s t < Q s}.indicator (1 : ℝ≥0 → ℝ) s ∂A := by
  rw [isIntegralSolution_iff_thetaOp]
  exact ⟨fun ⟨hm, heq⟩ ↦ ⟨hm, fun t ↦ by rw [congr_fun heq t, thetaOp_eq_setIntegral_Icc A C hm t]⟩,
    fun ⟨hm, heq⟩ ↦ ⟨hm, funext fun t ↦ by rw [heq t, thetaOp_eq_setIntegral_Icc A C hm t]⟩⟩

/-- The identically zero function is always a trivial solution of the integral equation. -/
theorem isIntegralSolution_zero (A C : Measure ℝ≥0) : IsIntegralSolution A C 0 where
  measurable := measurable_const
  eq_setIntegral t := by
    have h_empty : {s : ℝ≥0 | intervalMass C s t < 0} = ∅ := by
      ext s; simp [not_lt.2 (intervalMass_nonneg C s t)]
    simp [h_empty]

/-- Direct fixed-point identity `Q* = Θ(Q*)` for any locally finite atomless measures `A, C` on
`ℝ≥0`. -/
theorem skorokhodReflected_eq_thetaOp (A C : Measure ℝ≥0)
    [IsLocallyFiniteMeasure A] [NullSingletonClass A]
    [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    skorokhodReflected A C = thetaOp A C (skorokhodReflected A C) := by
  ext t; rw [skorokhodReflected_eq_intervalMass_lastDominatedTime A C t]
  exact (thetaOp_eq_intervalMass_of_iff A C fun s hs ↦
    ⟨fun hgt ↦ by
      by_contra! hle
      exact not_le_of_gt hgt (skorokhodReflected_le_intervalMass_of_le_lastDominatedTime A C hle),
      fun hlt ↦ intervalMass_lt_skorokhodReflected_of_lastDominatedTime_lt A C hlt hs.2⟩).symm

/-- Direct integral representation of `Q*` for any locally finite atomless Borel measures `A, C` on
`ℝ≥0`. -/
theorem isIntegralSolution_skorokhodReflected (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    [NullSingletonClass A] [IsLocallyFiniteMeasure C] [NullSingletonClass C] :
    IsIntegralSolution A C (skorokhodReflected A C) :=
  (isIntegralSolution_iff_thetaOp A C).2
    ⟨measurable_skorokhodReflected A C, skorokhodReflected_eq_thetaOp A C⟩

/-- Pointwise Bochner integral formula `Q*(t) = ∫_{(0, t]} 1_{Q*(s) > C(s, t]} dA(s)`. -/
theorem skorokhodReflected_eq_setIntegral (A C : Measure ℝ≥0) [IsLocallyFiniteMeasure A]
    [NullSingletonClass A] [IsLocallyFiniteMeasure C] [NullSingletonClass C] (t : ℝ≥0) :
    skorokhodReflected A C t = ∫ s in Ioc 0 t,
      {s : ℝ≥0 | intervalMass C s t < skorokhodReflected A C s}.indicator (1 : ℝ≥0 → ℝ) s ∂A :=
  (isIntegralSolution_skorokhodReflected A C).eq_setIntegral t

/-- Direct integral representation in terms of a locally finite signed Borel measure `X` on `ℝ≥0`
and any decomposition `X = A - C` into locally finite atomless nonnegative Borel measures. -/
theorem LocallyFiniteSignedMeasure.isIntegralSolution_skorokhodReflected
    (X : LocallyFiniteSignedMeasure ℝ≥0) {A C : Measure ℝ≥0}
    [NullSingletonClass A] [NullSingletonClass C] (hdecomp : IsSignedDecomposition X A C) :
    IsIntegralSolution A C X.skorokhodReflected := by
  let _ := hdecomp.isLocallyFinite_left; let _ := hdecomp.isLocallyFinite_right
  rw [← hdecomp.skorokhodReflected_eq]
  exact Papers.arxiv_1003_5638.isIntegralSolution_skorokhodReflected A C

/-- Special case of the direct integral representation for the canonical Jordan decomposition
`X = X⁺ - X⁻` on `ℝ≥0`. -/
theorem LocallyFiniteSignedMeasure.isIntegralSolution_posPart_negPart
    (X : LocallyFiniteSignedMeasure ℝ≥0) [IsAtomlessSignedMeasure X] :
    IsIntegralSolution X.posPart X.negPart X.skorokhodReflected :=
  X.isIntegralSolution_skorokhodReflected X.isSignedDecomposition_posPart_negPart

/-- Direct integral representation for a locally finite signed Borel measure `X` on `ℝ` and any
decomposition `X = A - C` into locally finite atomless nonnegative Borel measures on `ℝ`. -/
theorem LocallyFiniteSignedMeasure.isIntegralSolution_restrictToNNReal
    (X : LocallyFiniteSignedMeasure ℝ) {A C : Measure ℝ}
    [NullSingletonClass A] [NullSingletonClass C] (hdecomp : IsSignedDecomposition X A C) :
    IsIntegralSolution (Papers.arxiv_1003_5638.restrictToNNReal A)
      (Papers.arxiv_1003_5638.restrictToNNReal C) X.restrictToNNReal.skorokhodReflected :=
  X.restrictToNNReal.isIntegralSolution_skorokhodReflected hdecomp.restrictToNNReal

/-! ### Benchmark sanity check: Stieltjes-Lebesgue drift fluid queue -/

/-- Non-vacuity and non-uniqueness benchmark: for constant arrival rate `2` and service rate `1`
with respect to the linear Stieltjes-Lebesgue measure on `ℝ≥0`, both `0` and `Q*(t) = t` solve
`IsIntegralSolution`, witnessing genuine multiplicity of solutions. -/
theorem benchmark_linear_drift_nonunique :
    ∃ A C : Measure ℝ≥0,
      IsLocallyFiniteMeasure A ∧ NullSingletonClass A ∧
        IsLocallyFiniteMeasure C ∧ NullSingletonClass C ∧
        IsIntegralSolution A C 0 ∧ IsIntegralSolution A C (skorokhodReflected A C) ∧
        (∀ t : ℝ≥0, skorokhodReflected A C t = t) := by
  have h_mono : Monotone NNReal.toReal := fun _ _ h ↦ NNReal.coe_le_coe.2 h
  let F : StieltjesFunction ℝ≥0 :=
    stieltjesOfContinuousMonotone NNReal.toReal NNReal.continuous_coe h_mono
  let C : Measure ℝ≥0 := F.measure; let A : Measure ℝ≥0 := C + C
  have hC_atom : NullSingletonClass C := instNullSingletonClassStieltjesOfContinuousMonotone _ _ _
  have hA_atom : NullSingletonClass A := instNullSingletonClassAdd C C
  have h_cumul_C : ∀ t : ℝ≥0, cumul C t = t := fun t ↦ by
    rw [cumul_def, measureReal_def]; dsimp only [C, F]
    rw [stieltjesOfContinuousMonotone_measure_Ioc]; simp
  have h_cumul_A : ∀ t : ℝ≥0, cumul A t = 2 * (t : ℝ) := fun t ↦ by
    rw [cumul_def, measureReal_def]; dsimp only [A, C, F]
    rw [add_apply, stieltjesOfContinuousMonotone_measure_Ioc,
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    simp only [NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg t)]; ring
  have h_Qstar : ∀ t : ℝ≥0, skorokhodReflected A C t = t := fun t ↦ by
    have h_inc : ∀ s ∈ Icc 0 t, netIncrement A C s t = (t : ℝ) - s := fun s hs ↦ by
      rw [netIncrement_eq_sub_netCumul A C hs.2, netCumul_eq_sub_cumul, netCumul_eq_sub_cumul,
        h_cumul_A, h_cumul_C, h_cumul_A, h_cumul_C]; ring
    rw [skorokhodReflected]
    refine IsGreatest.csSup_eq ⟨⟨0, left_mem_Icc.2 zero_le, ?_⟩, ?_⟩
    · simpa using h_inc 0 ⟨le_rfl, zero_le⟩
    · rintro _ ⟨s, hs, rfl⟩; linarith [h_inc s hs, NNReal.coe_nonneg s]
  exact ⟨A, C, inferInstance, hA_atom, inferInstance, hC_atom,
    isIntegralSolution_zero A C, isIntegralSolution_skorokhodReflected A C, h_Qstar⟩

end Papers.arxiv_1003_5638
