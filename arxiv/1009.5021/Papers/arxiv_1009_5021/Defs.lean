module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Jean-Yves Le Boudec, "The Stationary Behaviour of Fluid
Limits of Reversible Processes is Concentrated on Stationary Points",
arXiv:1009.5021v4 (updated 2022-06-27; post-publication version of Networks and
Heterogeneous Media 8(2), 2014, pp. 529-540, http://dx.doi.org/10.3934/nhm.2013.8.529),
https://arxiv.org/abs/1009.5021. Original paper copyright (c) 2010 Jean-Yves Le Boudec,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.Semigroup.Reversible
public import PaperLib.Probability.MarkovChain.KernelConvergence
public import PaperLib.Probability.SkorokhodSpace.Eval
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Definitions and Hypotheses for Fluid Limits of Reversible Processes

Formalizes the setting, Feller property, invariance, reversibility, continuous semi-flow
reversibility, and convergence hypotheses of Jean-Yves Le Boudec's paper
*The Stationary Behaviour of Fluid Limits of Reversible Processes is Concentrated on
Stationary Points* (`arXiv:1009.5021v4`), using genuine Skorokhod sample-path processes
(`ProbabilityTheory.SkorokhodSpace E`), Feller Markov transition kernels
(`ProbabilityTheory.Kernel E E`, `ProbabilityTheory.IsFellerKernel`),
weak convergence in `MeasureTheory.ProbabilityMeasure E`, and continuous dynamical semigroups
(`Dynamics.Semigroup.IsContinuousSemigroup`, `Dynamics.Semigroup.IsReversibleSemigroup`).

## Main declarations

- **Invariant and reversible kernels**:
  `Papers.arxiv_1009_5021.IsInvariantMeasure`,
  `Papers.arxiv_1009_5021.IsInvariantMeasure.ae_mem`,
  `Papers.arxiv_1009_5021.IsInvariantMeasure.measure_eq_one`,
  `Papers.arxiv_1009_5021.IsReversibleMeasure`,
  `Papers.arxiv_1009_5021.IsReversibleMeasure.ae_mem`,
  `Papers.arxiv_1009_5021.IsReversibleMeasure.measure_eq_one`,
  `Papers.arxiv_1009_5021.IsReversibleMeasure.isInvariantMeasure`.
- **Skorokhod process conditioning and projection bridge**:
  `Papers.arxiv_1009_5021.IsCondTransitionKernel`,
  `Papers.arxiv_1009_5021.isInvariantMeasure_iff_integral_eval_eq`,
  `Papers.arxiv_1009_5021.isReversibleMeasure_iff_integral_pair_swap`,
  `Papers.arxiv_1009_5021.integral_pair_swap_comp_continuous`.
- **Fluid-limit convergence hypotheses**:
  `Papers.arxiv_1009_5021.kernelProbabilityMeasure`,
  `Papers.arxiv_1009_5021.HasFluidLimit` (literal full-sequence hypothesis),
  `Papers.arxiv_1009_5021.hasFluidLimit_iff_integral`,
  `Papers.arxiv_1009_5021.HasSubseqFluidLimit` (subsequential repair),
  `Papers.arxiv_1009_5021.hasSubseqFluidLimit_of_hasFluidLimit_of_denseSupport`.
- **Continuous Feller kernel extension from finite supports**:
  `Papers.arxiv_1009_5021.fellerKernelExtension`,
  `Papers.arxiv_1009_5021.isMarkovKernel_fellerKernelExtension`,
  `Papers.arxiv_1009_5021.fellerKernelExtension_apply_of_mem`,
  `Papers.arxiv_1009_5021.isFellerKernel_fellerKernelExtension`.

## Source correspondence

Corresponds to `assu.tex` (Section 2):
- Section 2.1 (Feller process, lines 26--29): `ProbabilityTheory.IsFellerKernel`,
  `IsCondTransitionKernel`.
- Definition 1 (lines 32--39): `IsInvariantMeasure`, `isInvariantMeasure_iff_integral_eval_eq`.
- Definition 2 and remarks (lines 43--52): `IsReversibleMeasure`,
  `IsReversibleMeasure.isInvariantMeasure`, `isReversibleMeasure_iff_integral_pair_swap`,
  `integral_pair_swap_comp_continuous`.
- Definitions 3 and 4, Eq. (1) (lines 73--84): `Dynamics.Semigroup.IsContinuousSemigroup`,
  `Dynamics.Semigroup.IsStationaryPoint`, `Dynamics.Semigroup.stationarySet`,
  `Dynamics.Semigroup.IsReversibleSemigroup`.
- Hypothesis 1, Eq. (2) (lines 99--107): `HasFluidLimit`, `hasFluidLimit_iff_integral`,
  `HasSubseqFluidLimit`, `hasSubseqFluidLimit_of_hasFluidLimit_of_denseSupport`.

## Formalization notes

See `Papers/arxiv_1009_5021/README.md` (`## Formalization Notes`) and
`Papers/arxiv_1009_5021/Errata.lean`: full-sequence convergence in Hypothesis 1 (`HasFluidLimit`)
does not imply subsequential convergence along indices where `supp N` fails to approximate limit
points; `HasSubseqFluidLimit` states the sharp subsequential version and agrees with
`HasFluidLimit` whenever `supp N` approximates every point of $E$.
-/

public section

namespace Papers.arxiv_1009_5021

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Invariant and reversible conditional transition kernels -/

section ProcessDefinitions

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]

/-- A probability measure `π : ProbabilityMeasure E` is invariant for the transition kernel
family `κ` carried by `supp : Set E` if `(π : Measure E) suppᶜ = 0` (equivalently `π supp = 1`
for measurable `supp`) and for every time `t : ℝ≥0` and bounded continuous observable `h : E →ᵇ ℝ`,
`∫ y, (∫ z, h z ∂(κ t y)) ∂π = ∫ y, h y ∂π`. -/
@[expose] def IsInvariantMeasure (supp : Set E) (κ : ℝ≥0 → Kernel E E)
    (π : ProbabilityMeasure E) : Prop :=
  (π : Measure E) suppᶜ = 0 ∧
    ∀ (t : ℝ≥0) (h : E →ᵇ ℝ),
      ∫ y, (∫ z, h z ∂(κ t y)) ∂(π : Measure E) = ∫ y, h y ∂(π : Measure E)

/-- Definitional unfolding of `IsInvariantMeasure`. -/
lemma isInvariantMeasure_def :
    @IsInvariantMeasure E _ _ =
      fun (supp : Set E) (κ : ℝ≥0 → Kernel E E) (π : ProbabilityMeasure E) ↦
        (π : Measure E) suppᶜ = 0 ∧
          ∀ (t : ℝ≥0) (h : E →ᵇ ℝ),
            ∫ y, (∫ z, h z ∂(κ t y)) ∂(π : Measure E) = ∫ y, h y ∂(π : Measure E) :=
  rfl

/-- Unfolding equivalence for `IsInvariantMeasure`. -/
@[simp, grind =]
lemma isInvariantMeasure_iff {supp : Set E} {κ : ℝ≥0 → Kernel E E}
    {π : ProbabilityMeasure E} :
    IsInvariantMeasure supp κ π ↔ (π : Measure E) suppᶜ = 0 ∧
      ∀ (t : ℝ≥0) (h : E →ᵇ ℝ),
        ∫ y, (∫ z, h z ∂(κ t y)) ∂(π : Measure E) = ∫ y, h y ∂(π : Measure E) :=
  Iff.rfl

/-- An invariant probability measure carried by `supp` is almost surely in `supp`. -/
theorem IsInvariantMeasure.ae_mem {supp : Set E} {κ : ℝ≥0 → Kernel E E}
    {π : ProbabilityMeasure E} (hinv : IsInvariantMeasure supp κ π) :
    ∀ᵐ y ∂(π : Measure E), y ∈ supp :=
  ae_iff.mpr hinv.1

/-- An invariant probability measure carried by `supp` gives `π supp = 1`. -/
theorem IsInvariantMeasure.measure_eq_one {supp : Set E} {κ : ℝ≥0 → Kernel E E}
    {π : ProbabilityMeasure E} (hinv : IsInvariantMeasure supp κ π) :
    (π : Measure E) supp = 1 := by
  refine le_antisymm prob_le_one ?_
  have hle := measure_union_le (μ := (π : Measure E)) supp suppᶜ
  rw [Set.union_compl_self, measure_univ, hinv.1, add_zero] at hle
  exact hle

/-- Construct `IsInvariantMeasure` from `(π : Measure E) supp = 1` when `supp` is measurable. -/
theorem isInvariantMeasure_of_measure_eq_one {supp : Set E} (hsupp : MeasurableSet supp)
    {κ : ℝ≥0 → Kernel E E} {π : ProbabilityMeasure E} (h1 : (π : Measure E) supp = 1)
    (hint : ∀ (t : ℝ≥0) (h : E →ᵇ ℝ),
      ∫ y, (∫ z, h z ∂(κ t y)) ∂(π : Measure E) = ∫ y, h y ∂(π : Measure E)) :
    IsInvariantMeasure supp κ π :=
  ⟨(prob_compl_eq_zero_iff hsupp).mpr h1, hint⟩

/-- A probability measure `π : ProbabilityMeasure E` makes the transition kernel family `κ`
carried by `supp : Set E` reversible if `(π : Measure E) suppᶜ = 0` (equivalently `π supp = 1`
for measurable `supp`) and for every time `t : ℝ≥0` and bounded continuous pair observable
`h : (E × E) →ᵇ ℝ`,
`∫ y, (∫ z, h (y, z) ∂(κ t y)) ∂π = ∫ y, (∫ z, h (z, y) ∂(κ t y)) ∂π`. -/
@[expose] def IsReversibleMeasure (supp : Set E) (κ : ℝ≥0 → Kernel E E)
    (π : ProbabilityMeasure E) : Prop :=
  (π : Measure E) suppᶜ = 0 ∧
    ∀ (t : ℝ≥0) (h : (E × E) →ᵇ ℝ),
      ∫ y, (∫ z, h (y, z) ∂(κ t y)) ∂(π : Measure E) =
        ∫ y, (∫ z, h (z, y) ∂(κ t y)) ∂(π : Measure E)

/-- Definitional unfolding of `IsReversibleMeasure`. -/
lemma isReversibleMeasure_def :
    @IsReversibleMeasure E _ _ =
      fun (supp : Set E) (κ : ℝ≥0 → Kernel E E) (π : ProbabilityMeasure E) ↦
        (π : Measure E) suppᶜ = 0 ∧
          ∀ (t : ℝ≥0) (h : (E × E) →ᵇ ℝ),
            ∫ y, (∫ z, h (y, z) ∂(κ t y)) ∂(π : Measure E) =
              ∫ y, (∫ z, h (z, y) ∂(κ t y)) ∂(π : Measure E) :=
  rfl

/-- Unfolding equivalence for `IsReversibleMeasure`. -/
@[simp, grind =]
lemma isReversibleMeasure_iff {supp : Set E} {κ : ℝ≥0 → Kernel E E}
    {π : ProbabilityMeasure E} :
    IsReversibleMeasure supp κ π ↔ (π : Measure E) suppᶜ = 0 ∧
      ∀ (t : ℝ≥0) (h : (E × E) →ᵇ ℝ),
        ∫ y, (∫ z, h (y, z) ∂(κ t y)) ∂(π : Measure E) =
          ∫ y, (∫ z, h (z, y) ∂(κ t y)) ∂(π : Measure E) :=
  Iff.rfl

/-- A reversible probability measure carried by `supp` is almost surely in `supp`. -/
theorem IsReversibleMeasure.ae_mem {supp : Set E} {κ : ℝ≥0 → Kernel E E}
    {π : ProbabilityMeasure E} (hrev : IsReversibleMeasure supp κ π) :
    ∀ᵐ y ∂(π : Measure E), y ∈ supp :=
  ae_iff.mpr hrev.1

/-- A reversible probability measure carried by `supp` gives `π supp = 1`. -/
theorem IsReversibleMeasure.measure_eq_one {supp : Set E} {κ : ℝ≥0 → Kernel E E}
    {π : ProbabilityMeasure E} (hrev : IsReversibleMeasure supp κ π) :
    (π : Measure E) supp = 1 := by
  refine le_antisymm prob_le_one ?_
  have hle := measure_union_le (μ := (π : Measure E)) supp suppᶜ
  rw [Set.union_compl_self, measure_univ, hrev.1, add_zero] at hle
  exact hle

/-- Construct `IsReversibleMeasure` from `(π : Measure E) supp = 1` when `supp` is measurable. -/
theorem isReversibleMeasure_of_measure_eq_one {supp : Set E} (hsupp : MeasurableSet supp)
    {κ : ℝ≥0 → Kernel E E} {π : ProbabilityMeasure E} (h1 : (π : Measure E) supp = 1)
    (hpair : ∀ (t : ℝ≥0) (h : (E × E) →ᵇ ℝ),
      ∫ y, (∫ z, h (y, z) ∂(κ t y)) ∂(π : Measure E) =
        ∫ y, (∫ z, h (z, y) ∂(κ t y)) ∂(π : Measure E)) :
    IsReversibleMeasure supp κ π :=
  ⟨(prob_compl_eq_zero_iff hsupp).mpr h1, hpair⟩

/-- Reversibility of a Markov transition kernel family `κ` under `π` implies invariance of `π`
for `κ`. -/
theorem IsReversibleMeasure.isInvariantMeasure {supp : Set E} {κ : ℝ≥0 → Kernel E E}
    [∀ t, IsMarkovKernel (κ t)] {π : ProbabilityMeasure E}
    (hrev : IsReversibleMeasure supp κ π) :
    IsInvariantMeasure supp κ π := by
  refine ⟨hrev.1, fun t g ↦ ?_⟩
  have hswap := hrev.2 t (g.compContinuous ContinuousMap.snd)
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.snd_apply] at hswap
  rw [hswap]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]

end ProcessDefinitions

/-! ### 2. Stochastic process conditioning bridge on Skorokhod sample paths -/

section SkorokhodProcessBridge

section BridgeDef

variable {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E]

/-- `κ : ℝ≥0 → Kernel E E` is a regular conditional transition kernel for a càdlàg process
`Y : Ω → SkorokhodSpace E` under probability measure `P : Measure Ω` if for every time `t : ℝ≥0`,
the joint law of `(Y ω 0, Y ω t)` equals `(P.map fun ω ↦ Y ω 0) ⊗ₘ κ t`. -/
@[expose] def IsCondTransitionKernel (Y : Ω → SkorokhodSpace E) (P : Measure Ω)
    (κ : ℝ≥0 → Kernel E E) : Prop :=
  ∀ t : ℝ≥0, P.map (fun ω ↦ (Y ω 0, Y ω t)) = (P.map fun ω ↦ Y ω 0) ⊗ₘ κ t

/-- Definitional unfolding of `IsCondTransitionKernel`. -/
lemma isCondTransitionKernel_def :
    @IsCondTransitionKernel Ω E _ _ _ =
      fun Y P κ ↦ ∀ t : ℝ≥0, P.map (fun ω ↦ (Y ω 0, Y ω t)) = (P.map fun ω ↦ Y ω 0) ⊗ₘ κ t :=
  rfl

/-- Unfolding equivalence for `IsCondTransitionKernel`. -/
@[simp, grind =]
lemma isCondTransitionKernel_iff {Y : Ω → SkorokhodSpace E} {P : Measure Ω}
    {κ : ℝ≥0 → Kernel E E} :
    IsCondTransitionKernel Y P κ ↔
      ∀ t : ℝ≥0, P.map (fun ω ↦ (Y ω 0, Y ω t)) = (P.map fun ω ↦ Y ω 0) ⊗ₘ κ t :=
  Iff.rfl

end BridgeDef

/-- Two-time path symmetry is preserved under any continuous state-space projection `p : E₀ → E`:
if `X : Ω → ℝ≥0 → E₀` satisfies `∫ ω, h (X ω 0, X ω t) ∂P = ∫ ω, h (X ω t, X ω 0) ∂P` for all
bounded continuous pair observables on `E₀ × E₀`, then the projected process `t ↦ p (X ω t)`
satisfies the same two-time symmetry on `E × E` (even when the projected process is not Markov). -/
theorem integral_pair_swap_comp_continuous {Ω E₀ E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E₀] [TopologicalSpace E] {P : Measure Ω}
    {X : Ω → ℝ≥0 → E₀} {p : E₀ → E} (hp : Continuous p)
    (hsymm : ∀ (t : ℝ≥0) (h : (E₀ × E₀) →ᵇ ℝ),
      ∫ ω, h (X ω 0, X ω t) ∂P = ∫ ω, h (X ω t, X ω 0) ∂P)
    (t : ℝ≥0) (g : (E × E) →ᵇ ℝ) :
    ∫ ω, g (p (X ω 0), p (X ω t)) ∂P = ∫ ω, g (p (X ω t), p (X ω 0)) ∂P :=
  hsymm t (g.compContinuous ⟨Prod.map p p, hp.prodMap hp⟩)

variable {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `Y : Ω → SkorokhodSpace E` has initial distribution `π` (`(π : Measure E) suppᶜ = 0`) and
conditional transition kernel `κ`, then `π` is invariant for `κ` if and only if for every bounded
continuous observable `h : E →ᵇ ℝ` and `t ≥ 0`, `∫ ω, h (Y ω t) ∂P = ∫ ω, h (Y ω 0) ∂P`. -/
theorem isInvariantMeasure_iff_integral_eval_eq {Y : Ω → SkorokhodSpace E}
    (hY : Measurable Y) {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ≥0 → Kernel E E} [∀ t, IsMarkovKernel (κ t)]
    (hcond : IsCondTransitionKernel Y P κ) {supp : Set E} {π : ProbabilityMeasure E}
    (hπ₀ : P.map (fun ω ↦ Y ω 0) = (π : Measure E)) (hsupp : (π : Measure E) suppᶜ = 0) :
    IsInvariantMeasure supp κ π ↔
      ∀ (t : ℝ≥0) (h : E →ᵇ ℝ), ∫ ω, h (Y ω t) ∂P = ∫ ω, h (Y ω 0) ∂P := by
  have heval_meas : ∀ t : ℝ≥0, Measurable (fun ω ↦ Y ω t) :=
    fun t ↦ SkorokhodSpace.measurable_comp_eval_of_secondCountable hY t
  rw [isInvariantMeasure_iff]
  refine ⟨fun ⟨_, hinv⟩ t h ↦ ?_, fun hstat ↦ ⟨hsupp, fun t h ↦ ?_⟩⟩
  · have hpair_meas : Measurable (fun ω ↦ (Y ω 0, Y ω t)) := (heval_meas 0).prodMk (heval_meas t)
    let g : (E × E) →ᵇ ℝ := h.compContinuous ContinuousMap.snd
    have hg_int : Integrable (fun p : E × E ↦ h p.2) ((π : Measure E) ⊗ₘ κ t) := by
      have : IsProbabilityMeasure ((π : Measure E) ⊗ₘ κ t) := by
        rw [← hπ₀, ← hcond t]
        exact ⟨by rw [Measure.map_apply hpair_meas MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
      exact g.integrable _
    have h1 : ∫ ω, h (Y ω t) ∂P = ∫ p : E × E, h p.2 ∂(P.map fun ω ↦ (Y ω 0, Y ω t)) :=
      (integral_map hpair_meas.aemeasurable
        (h.continuous.comp continuous_snd).aestronglyMeasurable).symm
    rw [hcond t, hπ₀, Measure.integral_compProd hg_int] at h1
    rw [h1, hinv t h, ← hπ₀,
      integral_map (heval_meas 0).aemeasurable h.continuous.aestronglyMeasurable]
  · have hpair_meas : Measurable (fun ω ↦ (Y ω 0, Y ω t)) := (heval_meas 0).prodMk (heval_meas t)
    let g : (E × E) →ᵇ ℝ := h.compContinuous ContinuousMap.snd
    have hg_int : Integrable (fun p : E × E ↦ h p.2) ((π : Measure E) ⊗ₘ κ t) := by
      have : IsProbabilityMeasure ((π : Measure E) ⊗ₘ κ t) := by
        rw [← hπ₀, ← hcond t]
        exact ⟨by rw [Measure.map_apply hpair_meas MeasurableSet.univ, Set.preimage_univ,
          measure_univ]⟩
      exact g.integrable _
    calc ∫ y, (∫ z, h z ∂κ t y) ∂(π : Measure E)
        = ∫ p : E × E, h p.2 ∂((π : Measure E) ⊗ₘ κ t) := (Measure.integral_compProd hg_int).symm
      _ = ∫ p : E × E, h p.2 ∂(P.map fun ω ↦ (Y ω 0, Y ω t)) := by rw [← hπ₀, ← hcond t]
      _ = ∫ ω, h (Y ω t) ∂P :=
            integral_map hpair_meas.aemeasurable
              (h.continuous.comp continuous_snd).aestronglyMeasurable
      _ = ∫ ω, h (Y ω 0) ∂P := hstat t h
      _ = ∫ y, h y ∂(π : Measure E) := by
            rw [← hπ₀, integral_map (heval_meas 0).aemeasurable h.continuous.aestronglyMeasurable]

/-- For a stationary process `Y : Ω → SkorokhodSpace E` with initial distribution `π`
(`(π : Measure E) suppᶜ = 0`) and conditional transition kernel `κ`, `κ` is reversible under `π`
if and only if the two-time path integrals satisfy
`∫ ω, h (Y ω 0, Y ω t) ∂P = ∫ ω, h (Y ω t, Y ω 0) ∂P` for all `t ≥ 0` and `h : (E × E) →ᵇ ℝ`. -/
theorem isReversibleMeasure_iff_integral_pair_swap {Y : Ω → SkorokhodSpace E}
    (hY : Measurable Y) {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℝ≥0 → Kernel E E} [∀ t, IsMarkovKernel (κ t)]
    (hcond : IsCondTransitionKernel Y P κ) {supp : Set E} {π : ProbabilityMeasure E}
    (hπ₀ : P.map (fun ω ↦ Y ω 0) = (π : Measure E)) (hsupp : (π : Measure E) suppᶜ = 0) :
    IsReversibleMeasure supp κ π ↔
      ∀ (t : ℝ≥0) (h : (E × E) →ᵇ ℝ),
        ∫ ω, h (Y ω 0, Y ω t) ∂P = ∫ ω, h (Y ω t, Y ω 0) ∂P := by
  have heval_meas : ∀ t : ℝ≥0, Measurable (fun ω ↦ Y ω t) :=
    fun t ↦ SkorokhodSpace.measurable_comp_eval_of_secondCountable hY t
  rw [isReversibleMeasure_iff]
  have hpair_eq (t : ℝ≥0) (h : (E × E) →ᵇ ℝ) :
      ∫ y, (∫ z, h (y, z) ∂κ t y) ∂(π : Measure E) = ∫ ω, h (Y ω 0, Y ω t) ∂P := by
    have hpair_meas : Measurable (fun ω ↦ (Y ω 0, Y ω t)) := (heval_meas 0).prodMk (heval_meas t)
    have hprob : IsProbabilityMeasure ((π : Measure E) ⊗ₘ κ t) := by
      rw [← hπ₀, ← hcond t]
      exact ⟨by rw [Measure.map_apply hpair_meas MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    calc ∫ y, (∫ z, h (y, z) ∂κ t y) ∂(π : Measure E)
        = ∫ p : E × E, h p ∂((π : Measure E) ⊗ₘ κ t) :=
            (Measure.integral_compProd (h.integrable _)).symm
      _ = ∫ p : E × E, h p ∂(P.map fun ω ↦ (Y ω 0, Y ω t)) := by rw [← hπ₀, ← hcond t]
      _ = ∫ ω, h (Y ω 0, Y ω t) ∂P :=
            integral_map hpair_meas.aemeasurable h.continuous.aestronglyMeasurable
  refine ⟨fun ⟨_, hrev⟩ t h ↦ ?_, fun hsymm ↦ ⟨hsupp, fun t h ↦ ?_⟩⟩
  · have hswap := hrev t h
    have h1 := hpair_eq t h
    have h2 := hpair_eq t (h.compContinuous ContinuousMap.prodSwap)
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.prodSwap_apply] at h2
    linarith
  · have h1 := hpair_eq t h
    have h2 := hpair_eq t (h.compContinuous ContinuousMap.prodSwap)
    simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.prodSwap_apply] at h2
    rw [h1, h2]
    exact hsymm t h

end SkorokhodProcessBridge

/-! ### 3. Fluid-limit convergence hypotheses -/

section FluidLimitHypotheses

section KernelProbMeasure

variable {E : Type*} [MeasurableSpace E]

/-- The probability measure `κ x : ProbabilityMeasure E` induced by a Markov kernel `κ : Kernel E E`
at `x : E`. -/
@[expose] noncomputable def kernelProbabilityMeasure (κ : Kernel E E) [IsMarkovKernel κ]
    (x : E) : ProbabilityMeasure E :=
  ⟨κ x, inferInstance⟩

/-- Underlying measure coercion of `kernelProbabilityMeasure`. -/
@[simp, grind =]
theorem kernelProbabilityMeasure_toMeasure (κ : Kernel E E) [IsMarkovKernel κ] (x : E) :
    ((kernelProbabilityMeasure κ x : ProbabilityMeasure E) : Measure E) = κ x :=
  rfl

end KernelProbMeasure

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Full-sequence fluid-limit convergence hypothesis: `φ` is a continuous dynamical semigroup on
`E`, and for every `y₀ : E` and every full sequence `y₀Seq : ℕ+ → E` with `y₀Seq N ∈ supp N`
converging to `y₀`, the conditional law `(κ N t) (y₀Seq N)` converges weakly to
`diracProba (φ (t : ℝ) y₀)` for every `t : ℝ≥0`. -/
@[expose] def HasFluidLimit (supp : ℕ+ → Set E) (κ : ℕ+ → ℝ≥0 → Kernel E E)
    [∀ N t, IsMarkovKernel (κ N t)] (φ : ℝ → E → E) : Prop :=
  Dynamics.Semigroup.IsContinuousSemigroup φ ∧
    ∀ (y₀ : E) (y₀Seq : ℕ+ → E), (∀ N : ℕ+, y₀Seq N ∈ supp N) →
      Tendsto y₀Seq atTop (𝓝 y₀) → ∀ t : ℝ≥0,
        Tendsto (fun N : ℕ+ ↦ kernelProbabilityMeasure (κ N t) (y₀Seq N))
          atTop (𝓝 (diracProba (φ (t : ℝ) y₀)))

/-- Definitional unfolding of `HasFluidLimit`. -/
lemma hasFluidLimit_def (supp : ℕ+ → Set E) (κ : ℕ+ → ℝ≥0 → Kernel E E)
    [∀ N t, IsMarkovKernel (κ N t)] (φ : ℝ → E → E) :
    HasFluidLimit supp κ φ ↔
      Dynamics.Semigroup.IsContinuousSemigroup φ ∧
        ∀ (y₀ : E) (y₀Seq : ℕ+ → E), (∀ N : ℕ+, y₀Seq N ∈ supp N) →
          Tendsto y₀Seq atTop (𝓝 y₀) → ∀ t : ℝ≥0,
            Tendsto (fun N : ℕ+ ↦ kernelProbabilityMeasure (κ N t) (y₀Seq N))
              atTop (𝓝 (diracProba (φ (t : ℝ) y₀))) :=
  Iff.rfl

/-- Bounded-continuous-observable integral characterization of `HasFluidLimit`:
`lim_{N → ∞} ∫ z, h z ∂(κ N t (y₀Seq N)) = h (φ (t : ℝ) y₀)` for all `h : E →ᵇ ℝ`. -/
theorem hasFluidLimit_iff_integral (supp : ℕ+ → Set E)
    (κ : ℕ+ → ℝ≥0 → Kernel E E) [∀ N t, IsMarkovKernel (κ N t)] (φ : ℝ → E → E) :
    HasFluidLimit supp κ φ ↔
      Dynamics.Semigroup.IsContinuousSemigroup φ ∧
        ∀ (y₀ : E) (y₀Seq : ℕ+ → E), (∀ N : ℕ+, y₀Seq N ∈ supp N) →
          Tendsto y₀Seq atTop (𝓝 y₀) → ∀ (t : ℝ≥0) (h : E →ᵇ ℝ),
            Tendsto (fun N : ℕ+ ↦ ∫ z, h z ∂(κ N t (y₀Seq N))) atTop (𝓝 (h (φ (t : ℝ) y₀))) := by
  refine and_congr_right fun _ ↦ ?_
  refine forall₄_congr fun y₀ y₀Seq _ _ ↦ ?_
  refine ⟨fun ht t h ↦ ?_, fun ht t ↦ ?_⟩
  · have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (ht t)) h
    have hdir : ∫ z : E, h z ∂((diracProba (φ (t : ℝ) y₀) : ProbabilityMeasure E) : Measure E) =
        h (φ (t : ℝ) y₀) := by
      change ∫ z : E, h z ∂Measure.dirac (φ (t : ℝ) y₀) = h (φ (t : ℝ) y₀)
      exact integral_dirac' _ _ h.continuous.stronglyMeasurable
    rwa [hdir] at hlim
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro h
    have hdir : ∫ z : E, h z ∂((diracProba (φ (t : ℝ) y₀) : ProbabilityMeasure E) : Measure E) =
        h (φ (t : ℝ) y₀) := by
      change ∫ z : E, h z ∂Measure.dirac (φ (t : ℝ) y₀) = h (φ (t : ℝ) y₀)
      exact integral_dirac' _ _ h.continuous.stronglyMeasurable
    rw [hdir]
    exact ht t h

/-- Subsequential fluid-limit convergence hypothesis: `φ` is a continuous dynamical semigroup on
`E`, and along every strictly increasing subsequence `Nsub : ℕ → ℕ+`, every sequence `ySeq : ℕ → E`
with `ySeq k ∈ supp (Nsub k)` converging to `y₀` satisfies weak convergence of
`(κ (Nsub k) t) (ySeq k)` to `diracProba (φ (t : ℝ) y₀)` for every `t : ℝ≥0`. -/
@[expose] def HasSubseqFluidLimit (supp : ℕ+ → Set E) (κ : ℕ+ → ℝ≥0 → Kernel E E)
    [∀ N t, IsMarkovKernel (κ N t)] (φ : ℝ → E → E) : Prop :=
  Dynamics.Semigroup.IsContinuousSemigroup φ ∧
    ∀ (y₀ : E) (Nsub : ℕ → ℕ+), StrictMono Nsub → ∀ (ySeq : ℕ → E),
      (∀ k : ℕ, ySeq k ∈ supp (Nsub k)) → Tendsto ySeq atTop (𝓝 y₀) → ∀ t : ℝ≥0,
        Tendsto (fun k : ℕ ↦ kernelProbabilityMeasure (κ (Nsub k) t) (ySeq k))
          atTop (𝓝 (diracProba (φ (t : ℝ) y₀)))

/-- Definitional unfolding of `HasSubseqFluidLimit`. -/
lemma hasSubseqFluidLimit_def (supp : ℕ+ → Set E) (κ : ℕ+ → ℝ≥0 → Kernel E E)
    [∀ N t, IsMarkovKernel (κ N t)] (φ : ℝ → E → E) :
    HasSubseqFluidLimit supp κ φ ↔
      Dynamics.Semigroup.IsContinuousSemigroup φ ∧
        ∀ (y₀ : E) (Nsub : ℕ → ℕ+), StrictMono Nsub → ∀ (ySeq : ℕ → E),
          (∀ k : ℕ, ySeq k ∈ supp (Nsub k)) → Tendsto ySeq atTop (𝓝 y₀) → ∀ t : ℝ≥0,
            Tendsto (fun k : ℕ ↦ kernelProbabilityMeasure (κ (Nsub k) t) (ySeq k))
              atTop (𝓝 (diracProba (φ (t : ℝ) y₀))) :=
  Iff.rfl

/-- Under asymptotic density of supports (`∀ y₀ : E, ∃ z, (∀ N, z N ∈ supp N) ∧ z → y₀`),
the full-sequence `HasFluidLimit` implies the subsequential `HasSubseqFluidLimit`. -/
theorem hasSubseqFluidLimit_of_hasFluidLimit_of_denseSupport
    {supp : ℕ+ → Set E} {κ : ℕ+ → ℝ≥0 → Kernel E E} [∀ N t, IsMarkovKernel (κ N t)]
    {φ : ℝ → E → E} (hlim : HasFluidLimit supp κ φ)
    (hdense : ∀ y₀ : E, ∃ z : ℕ+ → E, (∀ N : ℕ+, z N ∈ supp N) ∧ Tendsto z atTop (𝓝 y₀)) :
    HasSubseqFluidLimit supp κ φ := by
  classical
  refine ⟨hlim.1, fun y₀ Nsub hNsub ySeq hyMem hyTend t ↦ ?_⟩
  obtain ⟨z, hzMem, hzTend⟩ := hdense y₀
  let w : ℕ+ → E := fun N ↦ if h : ∃ k : ℕ, Nsub k = N then ySeq h.choose else z N
  have hwMem : ∀ N : ℕ+, w N ∈ supp N := by
    intro N
    dsimp only [w]
    split_ifs with h
    · simpa [h.choose_spec] using hyMem h.choose
    · exact hzMem N
  have hwTend : Tendsto w atTop (𝓝 y₀) := by
    rw [tendsto_iff_eventually]
    intro U hU
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hyTend.eventually hU)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hzTend.eventually hU)
    refine eventually_atTop.mpr ⟨max N₁ (Nsub K₁), fun N hN ↦ ?_⟩
    dsimp only [w]
    split_ifs with h
    · have hk : K₁ ≤ h.choose := by
        by_contra hlt
        push Not at hlt
        have hlt2 : Nsub h.choose < Nsub K₁ := hNsub hlt
        rw [h.choose_spec] at hlt2
        exact (not_lt_of_ge (le_trans (le_max_right _ _) hN)) hlt2
      exact hK₁ h.choose hk
    · exact hN₁ N ((le_max_left _ _).trans hN)
  have hfull := hlim.2 y₀ w hwMem hwTend t
  have hw_sub : ∀ k : ℕ, w (Nsub k) = ySeq k := by
    intro k
    have hex : ∃ j : ℕ, Nsub j = Nsub k := ⟨k, rfl⟩
    dsimp only [w]
    rw [dite_eq_left_of_eq_true (eq_true hex), hNsub.injective hex.choose_spec]
  have hNsub_tend : Tendsto Nsub atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨(M : ℕ), fun k hk ↦ ?_⟩
    have hle : ∀ n : ℕ, n + 1 ≤ (Nsub n : ℕ) := by
      intro n
      induction n with
      | zero => exact (Nsub 0).pos
      | succ n ih => exact lt_of_le_of_lt ih (hNsub (Nat.lt_succ_self n))
    change (M : ℕ) ≤ (Nsub k : ℕ)
    exact hk.trans ((Nat.le_succ k).trans (hle k))
  simpa only [Function.comp_def, hw_sub] using hfull.comp hNsub_tend

end FluidLimitHypotheses

/-! ### 4. Continuous Feller kernel extension from finite subsets -/

section FellerKernelExtension

private noncomputable def finsetBumpRadius {E : Type*} [PseudoMetricSpace E]
    (F : Finset E) : ℝ := by
  classical
  exact if h : ((F ×ˢ F).filter fun p ↦ p.1 ≠ p.2).Nonempty then
    (((F ×ˢ F).filter fun p ↦ p.1 ≠ p.2).inf' h fun p ↦ dist p.1 p.2) / 3
  else 1

private lemma finsetBumpRadius_pos {E : Type*} [MetricSpace E] (F : Finset E) :
    0 < finsetBumpRadius F := by
  classical
  dsimp only [finsetBumpRadius]
  split_ifs with h
  · refine div_pos ((Finset.lt_inf'_iff h).mpr fun p hp ↦ ?_) (by norm_num)
    exact dist_pos.mpr (Finset.mem_filter.mp hp).2
  · exact zero_lt_one

private noncomputable def finsetBumpWeight {E : Type*} [MetricSpace E]
    (F : Finset E) (x y : E) : ℝ :=
  max 0 (1 - dist y x / finsetBumpRadius F)

private lemma continuous_finsetBumpWeight {E : Type*} [MetricSpace E]
    (F : Finset E) (x : E) : Continuous (finsetBumpWeight F x) :=
  continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const _))

private lemma finsetBumpWeight_nonneg {E : Type*} [MetricSpace E]
    (F : Finset E) (x y : E) : 0 ≤ finsetBumpWeight F x y :=
  le_max_left _ _

private lemma finsetBumpWeight_le_one {E : Type*} [MetricSpace E]
    (F : Finset E) (x y : E) : finsetBumpWeight F x y ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (div_nonneg dist_nonneg (finsetBumpRadius_pos F).le))

private lemma finsetBumpWeight_self {E : Type*} [MetricSpace E]
    (F : Finset E) (x : E) : finsetBumpWeight F x x = 1 := by
  simp [finsetBumpWeight]

private lemma finsetBumpWeight_eq_zero_of_ne {E : Type*} [MetricSpace E]
    {F : Finset E} {x x₀ : E} (hx : x ∈ F) (hx₀ : x₀ ∈ F) (hne : x ≠ x₀) :
    finsetBumpWeight F x x₀ = 0 := by
  classical
  have hmem : (x, x₀) ∈ (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2 :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx₀⟩, hne⟩
  have hex : ((F ×ˢ F).filter fun p ↦ p.1 ≠ p.2).Nonempty := ⟨(x, x₀), hmem⟩
  have hinf : ((F ×ˢ F).filter fun p ↦ p.1 ≠ p.2).inf' hex (fun p ↦ dist p.1 p.2) ≤ dist x x₀ :=
    Finset.inf'_le (fun p : E × E ↦ dist p.1 p.2) hmem
  have hr : finsetBumpRadius F ≤ dist x₀ x / 3 := by
    dsimp only [finsetBumpRadius]
    rw [dite_eq_left_of_eq_true (eq_true hex), dist_comm x₀ x]
    exact div_le_div_of_nonneg_right hinf (by norm_num)
  have hdiv : 1 ≤ dist x₀ x / finsetBumpRadius F := by
    rw [one_le_div (finsetBumpRadius_pos F)]
    exact hr.trans (by linarith [dist_nonneg (x := x₀) (y := x)])
  exact max_eq_left (sub_nonpos.mpr hdiv)

private lemma sum_finsetBumpWeight_le_one {E : Type*} [MetricSpace E]
    (F : Finset E) (y : E) : ∑ x ∈ F, finsetBumpWeight F x y ≤ 1 := by
  classical
  by_cases hex : ∃ x ∈ F, 0 < finsetBumpWeight F x y
  · obtain ⟨x₁, hx₁, hx₁_pos⟩ := hex
    have hlt : dist y x₁ < finsetBumpRadius F := by
      have h1 : 0 < 1 - dist y x₁ / finsetBumpRadius F := by
        rcases lt_max_iff.mp hx₁_pos with h0 | h1
        · exact (lt_irrefl _ h0).elim
        · exact h1
      exact (div_lt_one (finsetBumpRadius_pos F)).mp (sub_pos.mp h1)
    have hother : ∀ x ∈ F, x ≠ x₁ → finsetBumpWeight F x y = 0 := by
      intro x hx hne
      have hmem : (x, x₁) ∈ (F ×ˢ F).filter fun p ↦ p.1 ≠ p.2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx₁⟩, hne⟩
      have hex2 : ((F ×ˢ F).filter fun p ↦ p.1 ≠ p.2).Nonempty := ⟨(x, x₁), hmem⟩
      have hinf : ((F ×ˢ F).filter fun p ↦ p.1 ≠ p.2).inf' hex2 (fun p ↦ dist p.1 p.2) ≤
          dist x x₁ := Finset.inf'_le (fun p : E × E ↦ dist p.1 p.2) hmem
      have h3r : 3 * finsetBumpRadius F ≤ dist x x₁ := by
        have hrad : finsetBumpRadius F =
            (((F ×ˢ F).filter fun p ↦ p.1 ≠ p.2).inf' hex2 fun p ↦ dist p.1 p.2) / 3 := by
          dsimp only [finsetBumpRadius]
          exact dite_eq_left_of_eq_true (eq_true hex2)
        linarith
      have htri : dist x x₁ ≤ dist x y + dist y x₁ := dist_triangle x y x₁
      have hxy : finsetBumpRadius F ≤ dist y x := by
        rw [dist_comm y x]
        linarith [finsetBumpRadius_pos F]
      have hdiv : 1 ≤ dist y x / finsetBumpRadius F :=
        (one_le_div (finsetBumpRadius_pos F)).mpr hxy
      exact max_eq_left (sub_nonpos.mpr hdiv)
    rw [Finset.sum_eq_single x₁ hother (fun h ↦ (h hx₁).elim)]
    exact finsetBumpWeight_le_one F x₁ y
  · push Not at hex
    exact (Finset.sum_nonpos fun x hx ↦ hex x hx).trans zero_le_one

private noncomputable def fellerKernelMeasure {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (F : Finset E) (μ : F → Measure E) (y : E) : Measure E :=
  ENNReal.ofReal (1 - ∑ x ∈ F, finsetBumpWeight F x y) • Measure.dirac y +
    ∑ x : F, ENNReal.ofReal (finsetBumpWeight F x.1 y) • μ x

/-- Continuous Feller extension of a Markov family `μ : F → Measure E` from a finite subset
`F : Finset E` of a metric space `E` to a Markov kernel `Kernel E E`. -/
noncomputable def fellerKernelExtension {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (F : Finset E) (μ : F → Measure E) : Kernel E E :=
  ⟨fellerKernelMeasure F μ, by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have happly : (fun y : E ↦ fellerKernelMeasure F μ y s) = fun y ↦
        ENNReal.ofReal (1 - ∑ x ∈ F, finsetBumpWeight F x y) * (s.indicator 1 y) +
          ∑ x : F, ENNReal.ofReal (finsetBumpWeight F x.1 y) * (μ x s) := by
      ext y
      simp only [fellerKernelMeasure, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' y hs]
      rw [← Measure.sum_fintype, Measure.sum_apply _ hs, tsum_fintype]
      simp [smul_apply, smul_eq_mul]
    rw [happly]
    have hrem : Measurable fun y : E ↦ ENNReal.ofReal (1 - ∑ x ∈ F, finsetBumpWeight F x y) :=
      ENNReal.measurable_ofReal.comp (measurable_const.sub
        (Finset.measurable_sum F fun x _ ↦ (continuous_finsetBumpWeight F x).measurable))
    have hdir : Measurable fun y : E ↦ s.indicator (1 : E → ℝ≥0∞) y :=
      measurable_const.indicator hs
    refine (hrem.mul hdir).add (Finset.measurable_sum Finset.univ fun x _ ↦ ?_)
    exact (ENNReal.measurable_ofReal.comp
      (continuous_finsetBumpWeight F x.1).measurable).mul_const _⟩

/-- Whenever each `μ x` is a probability measure on `E`, `fellerKernelExtension F μ` is a Markov
kernel. -/
theorem isMarkovKernel_fellerKernelExtension {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (F : Finset E) (μ : F → Measure E)
    [∀ x : F, IsProbabilityMeasure (μ x)] :
    IsMarkovKernel (fellerKernelExtension F μ) := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  change fellerKernelMeasure F μ y Set.univ = 1
  dsimp only [fellerKernelMeasure]
  rw [add_apply, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
    tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hsum_nn : ∀ x ∈ F, 0 ≤ finsetBumpWeight F x y := fun x _ ↦ finsetBumpWeight_nonneg F x y
  have hsum_le : ∑ x ∈ F, finsetBumpWeight F x y ≤ 1 := sum_finsetBumpWeight_le_one F y
  rw [Finset.sum_coe_sort F (fun x ↦ ENNReal.ofReal (finsetBumpWeight F x y)),
    ← ENNReal.ofReal_sum_of_nonneg hsum_nn,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hsum_le) (Finset.sum_nonneg hsum_nn),
    sub_add_cancel, ENNReal.ofReal_one]

/-- On points `x₀ ∈ F`, `fellerKernelExtension F μ` reproduces `μ ⟨x₀, hx₀⟩` exactly. -/
theorem fellerKernelExtension_apply_of_mem {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (F : Finset E) (μ : F → Measure E) {x₀ : E} (hx₀ : x₀ ∈ F) :
    fellerKernelExtension F μ x₀ = μ ⟨x₀, hx₀⟩ := by
  have hsum_one : ∑ x ∈ F, finsetBumpWeight F x x₀ = 1 := by
    rw [Finset.sum_eq_single x₀
      (fun x hx hne ↦ finsetBumpWeight_eq_zero_of_ne hx hx₀ hne)
      (fun h ↦ (h hx₀).elim), finsetBumpWeight_self]
  change fellerKernelMeasure F μ x₀ = μ ⟨x₀, hx₀⟩
  dsimp only [fellerKernelMeasure]
  rw [hsum_one, sub_self, ENNReal.ofReal_zero, zero_smul, zero_add]
  rw [Finset.sum_eq_single ⟨x₀, hx₀⟩
    (fun x _ hne ↦ by
      have hne' : x.1 ≠ x₀ := fun h ↦ hne (Subtype.ext h)
      rw [finsetBumpWeight_eq_zero_of_ne x.2 hx₀ hne', ENNReal.ofReal_zero, zero_smul])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp [finsetBumpWeight_self]

/-- The extended kernel `fellerKernelExtension F μ` is a Feller kernel on `E`. -/
theorem isFellerKernel_fellerKernelExtension {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (F : Finset E) (μ : F → Measure E)
    [∀ x : F, IsProbabilityMeasure (μ x)] :
    IsFellerKernel (fellerKernelExtension F μ) where
  continuous_integral h := by
    have hfin_dir (y₀ : E) : IsFiniteMeasure
        (ENNReal.ofReal (1 - ∑ x ∈ F, finsetBumpWeight F x y₀) • Measure.dirac y₀) :=
      ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
    have hfin_mu (y₀ : E) (x : F) :
        IsFiniteMeasure (ENNReal.ofReal (finsetBumpWeight F x.1 y₀) • μ x) :=
      ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
    have heq : (fun y₀ : E ↦ ∫ z, h z ∂(fellerKernelExtension F μ y₀)) = fun y₀ : E ↦
        (1 - ∑ x ∈ F, finsetBumpWeight F x y₀) * h y₀ +
          ∑ x : F, finsetBumpWeight F x.1 y₀ * ∫ z, h z ∂(μ x) := by
      ext y₀
      have := hfin_dir y₀
      have hdir_int : Integrable h (ENNReal.ofReal (1 - ∑ x ∈ F, finsetBumpWeight F x y₀) •
          Measure.dirac y₀) := h.integrable _
      have hsum_int : Integrable h
          (∑ x : F, ENNReal.ofReal (finsetBumpWeight F x.1 y₀) • μ x) := by
        refine integrable_finsetSum_measure.mpr fun x _ ↦ ?_
        have := hfin_mu y₀ x
        exact h.integrable _
      change ∫ z, h z ∂fellerKernelMeasure F μ y₀ = _
      dsimp only [fellerKernelMeasure]
      rw [integral_add_measure hdir_int hsum_int, integral_smul_measure,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (sum_finsetBumpWeight_le_one F y₀)), smul_eq_mul,
        integral_dirac' _ _ h.continuous.stronglyMeasurable,
        integral_finsetSum_measure (fun x _ ↦ by
          have := hfin_mu y₀ x
          exact h.integrable _)]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (finsetBumpWeight_nonneg F x.1 y₀),
        smul_eq_mul]
    rw [heq]
    have hsum_cont : Continuous (fun y₀ : E ↦ ∑ x ∈ F, finsetBumpWeight F x y₀) :=
      continuous_finsetSum F fun x _ ↦ continuous_finsetBumpWeight F x
    refine ((continuous_const.sub hsum_cont).mul h.continuous).add ?_
    exact continuous_finsetSum Finset.univ fun x _ ↦
      (continuous_finsetBumpWeight F x.1).mul continuous_const

end FellerKernelExtension

end Papers.arxiv_1009_5021
