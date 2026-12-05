module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pulkit Grover, Aaron B. Wagner, Anant
   Sahai, "Information embedding meets distributed control", arXiv:1003.0520 (v1),
   https://arxiv.org/abs/1003.0520, DOI: https://doi.org/10.1109/ITWKSPS.2010.5503206. Public
   domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Operational Model and Analytical Bounds for Gaussian Information Embedding

This module defines the operational block-coding model and analytical lower and upper bound
functions for Gaussian information embedding with modified-host reconstruction, together with its
zero-rate specialization to the vector Witsenhausen counterexample.

## Main declarations

- `Papers.«arxiv-1003.0520».messageCount`, `Papers.«arxiv-1003.0520».messageCountPNat`,
  `Papers.«arxiv-1003.0520».Encoder`, `Papers.«arxiv-1003.0520».Decoder`: blocklength-$m$ message
  alphabets, measurable encoders, and measurable decoders on `EuclideanSpace ℝ (Fin m)`.
- `Papers.«arxiv-1003.0520».iidGaussian`, `Papers.«arxiv-1003.0520».experimentMeasure`: i.i.d.
  white Gaussian vector laws and the joint probability space of `(M, S^m, Z^m)`.
- `Papers.«arxiv-1003.0520».msgRV`, `Papers.«arxiv-1003.0520».hostRV`,
  `Papers.«arxiv-1003.0520».noiseRV`, `Papers.«arxiv-1003.0520».modifiedHostRV`,
  `Papers.«arxiv-1003.0520».inputRV`, `Papers.«arxiv-1003.0520».channelOutputRV`,
  `Papers.«arxiv-1003.0520».decodedMsgRV`, `Papers.«arxiv-1003.0520».decodedHostRV`: random
  variables of the information-embedding channel.
- `Papers.«arxiv-1003.0520».msgAvgPower`, `Papers.«arxiv-1003.0520».msgAvgPowerENNReal`,
  `Papers.«arxiv-1003.0520».avgPower`, `Papers.«arxiv-1003.0520».avgPowerENNReal`,
  `Papers.«arxiv-1003.0520».errorProb`, `Papers.«arxiv-1003.0520».blockMSE`,
  `Papers.«arxiv-1003.0520».blockMSEENNReal`, `Papers.«arxiv-1003.0520».witsenhausenAvgCost`,
  `Papers.«arxiv-1003.0520».witsenhausenAvgCostENNReal`,
  `Papers.«arxiv-1003.0520».IsReliableSequence`,
  `Papers.«arxiv-1003.0520».mmseENNReal`, `Papers.«arxiv-1003.0520».mmse`: operational power,
  error probability, mean-square distortion, Witsenhausen weighted cost, and asymptotic $MMSE(P,R)$.
- `Papers.«arxiv-1003.0520».theorem1LowerBound`,
  `Papers.«arxiv-1003.0520».witsenhausenLowerBound`,
  `Papers.«arxiv-1003.0520».groverSahaiLowerBound`, `Papers.«arxiv-1003.0520».dpcRate`,
  `Papers.«arxiv-1003.0520».dpcDistortion`, `Papers.«arxiv-1003.0520».zeroDistortionCapacity`:
  converse lower bounds, prior Grover–Sahai lower bound, linear+DPC achievable rate and
  distortion, and zero-distortion capacity $C(P)$.

## Source correspondence

In `InfoEmbeddingITTransFeb25.tex` (`arXiv:1003.0520v1`):
- Section 2 (Eq. (1), lines 113–130): `messageCount`, `Encoder`, `Decoder`, `iidGaussian`,
  `experimentMeasure`, `msgAvgPower`, `msgAvgPowerENNReal`, `avgPower`, `avgPowerENNReal`,
  `errorProb`, `blockMSE`, `blockMSEENNReal`, `witsenhausenAvgCost`, `witsenhausenAvgCostENNReal`,
  `IsReliableSequence`, `mmseENNReal`, `mmse`.
- Theorem 1 (Eq. (2), lines 134–142): `lowerBoundTerm`, `lowerBoundAtCorr`, `corrLowerBound`,
  `corrUpperBound`, `theorem1LowerBound`.
- Corollary 1 (Eq. (3), lines 144–151) and Eq. (25) (line 342): `witsenhausenLowerBound`,
  `groverSahaiLowerBound`.
- Section 3.2 (Eq. (28), lines 356–367) & Corollary 2 (Eq. (29), lines 370–378): `scaledHostVar`,
  `dpcDenom`, `dpcRate`, `dpcDistortion`, `zeroDistortionRateAt`, `zeroDistortionCapacity`.

See `## Formalization Notes` in `Papers/arxiv-1003.0520/README.md` for boundary and sign notes on
the zero-distortion capacity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1003_0520

/-! ### Message alphabets, encoders, decoders, and Gaussian vector laws -/

section OperationalDefinitions

/-- Canonical integer message count `⌈2 ^ (m * R)⌉` at blocklength `m` and rate `R`. -/
noncomputable def messageCount (m : ℕ) (R : ℝ) : ℕ :=
  Nat.ceil ((2 : ℝ) ^ (m * R))

/-- Definitional unfolding of `messageCount`. -/
theorem messageCount_def (m : ℕ) (R : ℝ) :
    messageCount m R = Nat.ceil ((2 : ℝ) ^ (m * R)) := rfl

/-- `messageCount m R` is strictly positive for all `m` and `R`. -/
theorem messageCount_pos (m : ℕ) (R : ℝ) : 0 < messageCount m R :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos zero_lt_two _)

instance instNeZeroMessageCount (m : ℕ) (R : ℝ) : NeZero (messageCount m R) :=
  ⟨(messageCount_pos m R).ne'⟩

/-- Positive-integer wrapper for `messageCount m R`. -/
noncomputable def messageCountPNat (m : ℕ) (R : ℝ) : ℕ+ :=
  ⟨messageCount m R, messageCount_pos m R⟩

/-- Definitional unfolding of `messageCountPNat`. -/
theorem messageCountPNat_def (m : ℕ) (R : ℝ) :
    messageCountPNat m R = ⟨messageCount m R, messageCount_pos m R⟩ := rfl

@[simp, grind =]
theorem coe_messageCountPNat (m : ℕ) (R : ℝ) :
    (messageCountPNat m R : ℕ) = messageCount m R := rfl

@[simp, grind =]
theorem messageCount_zero (m : ℕ) : messageCount m 0 = 1 := by
  simp [messageCount_def]

@[simp, grind =]
theorem messageCountPNat_zero (m : ℕ) : messageCountPNat m 0 = 1 :=
  Subtype.ext (messageCount_zero m)

/-- Lower bound `2 ^ (m * R) ≤ messageCount m R`. -/
theorem rpow_le_messageCount (m : ℕ) (R : ℝ) :
    (2 : ℝ) ^ (m * R) ≤ (messageCount m R : ℝ) :=
  Nat.le_ceil _

/-- Upper bound `messageCount m R ≤ 2 ^ (m * R) + 1`. -/
theorem messageCount_le_rpow_add_one (m : ℕ) (R : ℝ) :
    (messageCount m R : ℝ) ≤ (2 : ℝ) ^ (m * R) + 1 :=
  (Nat.ceil_lt_add_one (Real.rpow_nonneg zero_le_two _)).le

/-- Blocklength-`m` information-embedding encoder mapping `(M, S^m)` to modified host `X^m`. -/
abbrev Encoder (m M : ℕ) : Type :=
  Fin M × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)

/-- Blocklength-`m` decoder mapping channel output `Y^m` to `(M_hat, X_hat^m)`. -/
abbrev Decoder (m M : ℕ) : Type :=
  EuclideanSpace ℝ (Fin m) → Fin M × EuclideanSpace ℝ (Fin m)

/-- Product i.i.d. centered Gaussian measure `N(0, v I_m)` on `EuclideanSpace ℝ (Fin m)`. -/
noncomputable def iidGaussian (m : ℕ) (v : ℝ≥0) : Measure (EuclideanSpace ℝ (Fin m)) :=
  (Measure.pi fun _ : Fin m ↦ gaussianReal 0 v).map (WithLp.toLp 2)

/-- Definitional unfolding of `iidGaussian`. -/
theorem iidGaussian_def (m : ℕ) (v : ℝ≥0) :
    iidGaussian m v = (Measure.pi fun _ : Fin m ↦ gaussianReal 0 v).map (WithLp.toLp 2) := rfl

instance instIsProbabilityMeasureIidGaussian (m : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (iidGaussian m v) :=
  ⟨by
    rw [iidGaussian_def, Measure.map_apply (WithLp.measurable_toLp 2 _) .univ,
      Set.preimage_univ, measure_univ]⟩

/-- Pushing `iidGaussian m v` back to `Fin m → ℝ` recovers the product measure `Measure.pi`. -/
theorem map_ofLp_iidGaussian (m : ℕ) (v : ℝ≥0) :
    (iidGaussian m v).map (WithLp.ofLp) = Measure.pi fun _ : Fin m ↦ gaussianReal 0 v := by
  rw [iidGaussian_def, Measure.map_map (WithLp.measurable_ofLp 2 _) (WithLp.measurable_toLp 2 _)]
  exact Measure.map_id

/-- Each coordinate of `iidGaussian m v` has marginal law `gaussianReal 0 v`. -/
theorem map_eval_iidGaussian (m : ℕ) (v : ℝ≥0) (i : Fin m) :
    (iidGaussian m v).map (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) = gaussianReal 0 v := by
  have hev : (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) =
      (Function.eval i) ∘ (WithLp.ofLp : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ)) := rfl
  rw [hev, ← Measure.map_map (measurable_pi_apply i) (WithLp.measurable_ofLp 2 _),
    map_ofLp_iidGaussian, (measurePreserving_eval _ i).map_eq]

/-- Expected squared Euclidean norm of `iidGaussian m v` equals `m * v`. -/
theorem integral_norm_sq_iidGaussian (m : ℕ) (v : ℝ≥0) :
    ∫ x : EuclideanSpace ℝ (Fin m), ‖x‖ ^ 2 ∂(iidGaussian m v) = m * (v : ℝ) := by
  rw [iidGaussian_def,
    integral_map (WithLp.measurable_toLp 2 _).aemeasurable
      (f := fun x : EuclideanSpace ℝ (Fin m) ↦ ‖x‖ ^ 2) (by fun_prop)]
  have hnorm : ∀ y : Fin m → ℝ, ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin m, y i ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  rw [integral_finsetSum (f := fun i (y : Fin m → ℝ) ↦ y i ^ 2) Finset.univ fun i _ ↦
    ((memLp_id_gaussianReal 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 v) i)).integrable_sq]
  have hcoord : ∀ i : Fin m,
      ∫ y : Fin m → ℝ, y i ^ 2 ∂(Measure.pi fun _ : Fin m ↦ gaussianReal 0 v) = (v : ℝ) := by
    intro i
    have hsq_ae : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := by fun_prop
    rw [integral_comp_eval (μ := fun _ : Fin m ↦ gaussianReal 0 v) (i := i) hsq_ae,
      TauCeti.Probability.integral_sq_gaussianReal]
    ring
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Joint probability measure of `(M, S^m, Z^m)` where `M ~ Unif(Fin M)`, `S^m ~ N(0, σ^2 I_m)`,
and `Z^m ~ N(0, I_m)` are mutually independent. -/
noncomputable def experimentMeasure (m M : ℕ) [NeZero M] (σ : ℝ) :
    Measure ((Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :=
  (((PMF.uniformFintype (Fin M)).toMeasure).prod
    (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩)).prod (iidGaussian m 1)

/-- Definitional unfolding of `experimentMeasure`. -/
theorem experimentMeasure_def (m M : ℕ) [NeZero M] (σ : ℝ) :
    experimentMeasure m M σ =
      (((PMF.uniformFintype (Fin M)).toMeasure).prod
        (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩)).prod (iidGaussian m 1) := rfl

instance instIsProbabilityMeasureExperimentMeasure (m M : ℕ) [NeZero M] (σ : ℝ) :
    IsProbabilityMeasure (experimentMeasure m M σ) :=
  @Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
    (@Measure.prod.instIsProbabilityMeasure _ _ _ _ _ _
      (PMF.toMeasure.isProbabilityMeasure _) (instIsProbabilityMeasureIidGaussian m _))
    (instIsProbabilityMeasureIidGaussian m 1)

/-! ### Channel random variables and operational metrics -/

section RandomVariables

variable {m M : ℕ}

/-- Message random variable `M`. -/
def msgRV (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) : Fin M :=
  ω.1.1

/-- Host signal random variable `S^m`. -/
def hostRV (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  ω.1.2

/-- Channel noise random variable `Z^m`. -/
def noiseRV (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  ω.2

/-- Modified host signal `X^m = E_m(M, S^m)`. -/
def modifiedHostRV (enc : Encoder m M)
    (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  enc ω.1

/-- Encoder additive distortion input `U^m = X^m - S^m`. -/
def inputRV (enc : Encoder m M)
    (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  enc ω.1 - ω.1.2

/-- Channel output `Y^m = X^m + Z^m`. -/
def channelOutputRV (enc : Encoder m M)
    (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  enc ω.1 + ω.2

/-- Decoded message estimate `M_hat = (D_m(Y^m)).1`. -/
def decodedMsgRV (enc : Encoder m M) (dec : Decoder m M)
    (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) : Fin M :=
  (dec (enc ω.1 + ω.2)).1

/-- Decoded modified-host estimate `X_hat^m = (D_m(Y^m)).2`. -/
def decodedHostRV (enc : Encoder m M) (dec : Decoder m M)
    (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (dec (enc ω.1 + ω.2)).2

@[simp, grind =]
theorem msgRV_apply (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    msgRV ω = ω.1.1 := rfl

@[simp, grind =]
theorem hostRV_apply (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    hostRV ω = ω.1.2 := rfl

@[simp, grind =]
theorem noiseRV_apply (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    noiseRV ω = ω.2 := rfl

@[simp, grind =]
theorem modifiedHostRV_apply (enc : Encoder m M)
    (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    modifiedHostRV enc ω = enc ω.1 := rfl

@[simp, grind =]
theorem inputRV_apply (enc : Encoder m M)
    (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    inputRV enc ω = enc ω.1 - ω.1.2 := rfl

@[simp, grind =]
theorem channelOutputRV_apply (enc : Encoder m M)
    (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    channelOutputRV enc ω = enc ω.1 + ω.2 := rfl

@[simp, grind =]
theorem decodedMsgRV_apply (enc : Encoder m M) (dec : Decoder m M)
    (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    decodedMsgRV enc dec ω = (dec (enc ω.1 + ω.2)).1 := rfl

@[simp, grind =]
theorem decodedHostRV_apply (enc : Encoder m M) (dec : Decoder m M)
    (ω : (Fin M × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m)) :
    decodedHostRV enc dec ω = (dec (enc ω.1 + ω.2)).2 := rfl

@[fun_prop]
theorem measurable_msgRV :
    Measurable (msgRV (m := m) (M := M)) :=
  measurable_fst.comp measurable_fst

@[fun_prop]
theorem measurable_hostRV :
    Measurable (hostRV (m := m) (M := M)) :=
  measurable_snd.comp measurable_fst

@[fun_prop]
theorem measurable_noiseRV :
    Measurable (noiseRV (m := m) (M := M)) :=
  measurable_snd

@[fun_prop]
theorem measurable_modifiedHostRV {enc : Encoder m M} (henc : Measurable enc) :
    Measurable (modifiedHostRV enc) :=
  henc.comp measurable_fst

@[fun_prop]
theorem measurable_inputRV {enc : Encoder m M} (henc : Measurable enc) :
    Measurable (inputRV enc) :=
  (henc.comp measurable_fst).sub measurable_hostRV

@[fun_prop]
theorem measurable_channelOutputRV {enc : Encoder m M} (henc : Measurable enc) :
    Measurable (channelOutputRV enc) :=
  (henc.comp measurable_fst).add measurable_noiseRV

@[fun_prop]
theorem measurable_decodedMsgRV {enc : Encoder m M} {dec : Decoder m M}
    (henc : Measurable enc) (hdec : Measurable dec) :
    Measurable (decodedMsgRV enc dec) :=
  measurable_fst.comp (hdec.comp (measurable_channelOutputRV henc))

@[fun_prop]
theorem measurable_decodedHostRV {enc : Encoder m M} {dec : Decoder m M}
    (henc : Measurable enc) (hdec : Measurable dec) :
    Measurable (decodedHostRV enc dec) :=
  measurable_snd.comp (hdec.comp (measurable_channelOutputRV henc))

end RandomVariables

/-- Per-message expected input power `𝔼[‖S^m - E_m(j, S^m)‖^2]` for message `j`. -/
noncomputable def msgAvgPower (m : ℕ) (σ : ℝ) {M : ℕ} (enc : Encoder m M) (j : Fin M) : ℝ :=
  ∫ s, ‖enc (j, s) - s‖ ^ 2 ∂(iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩)

/-- Definitional unfolding of `msgAvgPower`. -/
theorem msgAvgPower_def (m : ℕ) (σ : ℝ) {M : ℕ} (enc : Encoder m M) (j : Fin M) :
    msgAvgPower m σ enc j =
      ∫ s, ‖enc (j, s) - s‖ ^ 2 ∂(iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩) := rfl

/-- `msgAvgPower` is always nonnegative. -/
theorem msgAvgPower_nonneg (m : ℕ) (σ : ℝ) {M : ℕ} (enc : Encoder m M) (j : Fin M) :
    0 ≤ msgAvgPower m σ enc j :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Extended-nonnegative per-message expected input power `∫⁻ s, ‖S^m - E_m(j, S^m)‖^2` in
`ℝ≥0∞`, avoiding Bochner-integral totalization to `0` on non-integrable encoders. -/
noncomputable def msgAvgPowerENNReal (m : ℕ) (σ : ℝ) {M : ℕ} (enc : Encoder m M) (j : Fin M) :
    ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (‖enc (j, s) - s‖ ^ 2) ∂(iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩)

/-- Definitional unfolding of `msgAvgPowerENNReal`. -/
theorem msgAvgPowerENNReal_def (m : ℕ) (σ : ℝ) {M : ℕ} (enc : Encoder m M) (j : Fin M) :
    msgAvgPowerENNReal m σ enc j =
      ∫⁻ s, ENNReal.ofReal (‖enc (j, s) - s‖ ^ 2) ∂(iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩) := rfl

/-- For square-integrable encoders, `msgAvgPowerENNReal` equals `ENNReal.ofReal msgAvgPower`. -/
theorem msgAvgPowerENNReal_eq_ofReal {m : ℕ} {σ : ℝ} {M : ℕ} {enc : Encoder m M} {j : Fin M}
    (hint : Integrable (fun s ↦ ‖enc (j, s) - s‖ ^ 2) (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩)) :
    msgAvgPowerENNReal m σ enc j = ENNReal.ofReal (msgAvgPower m σ enc j) := by
  rw [msgAvgPowerENNReal_def, msgAvgPower_def,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]

/-- Finite `msgAvgPowerENNReal` for a measurable encoder implies square-integrability of
`s ↦ ‖enc (j, s) - s‖ ^ 2`. -/
theorem integrable_of_msgAvgPowerENNReal_ne_top {m : ℕ} {σ : ℝ} {M : ℕ} {enc : Encoder m M}
    (henc : Measurable enc) {j : Fin M} (hfin : msgAvgPowerENNReal m σ enc j ≠ ⊤) :
    Integrable (fun s ↦ ‖enc (j, s) - s‖ ^ 2) (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have hmeas : Measurable (fun s : EuclideanSpace ℝ (Fin m) ↦ ‖enc (j, s) - s‖ ^ 2) :=
    (continuous_norm.measurable.comp
      ((henc.comp (measurable_const.prodMk measurable_id)).sub measurable_id)).pow_const 2
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun s : EuclideanSpace ℝ (Fin m) ↦ (‖‖enc (j, s) - s‖ ^ 2‖ₑ : ℝ≥0∞)) =
      fun s ↦ ENNReal.ofReal (‖enc (j, s) - s‖ ^ 2) := by
    ext s
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  rw [heq]
  exact hfin.lt_top

/-- Bounding `msgAvgPowerENNReal` by `ENNReal.ofReal (m * P)` yields both integrability and
`msgAvgPower ≤ m * P`. -/
theorem msgAvgPower_le_of_msgAvgPowerENNReal_le {m : ℕ} {σ P : ℝ} (hP : 0 ≤ P) {M : ℕ}
    {enc : Encoder m M} (henc : Measurable enc) {j : Fin M}
    (hle : msgAvgPowerENNReal m σ enc j ≤ ENNReal.ofReal (m * P)) :
    msgAvgPower m σ enc j ≤ m * P := by
  have hint := integrable_of_msgAvgPowerENNReal_ne_top henc
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  rw [msgAvgPowerENNReal_eq_ofReal hint,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg m) hP)] at hle
  exact hle

/-- For square-integrable encoders, `msgAvgPower ≤ m * P` implies `msgAvgPowerENNReal` bound. -/
theorem msgAvgPowerENNReal_le_of_integrable {m : ℕ} {σ P : ℝ} {M : ℕ} {enc : Encoder m M}
    {j : Fin M}
    (hint : Integrable (fun s ↦ ‖enc (j, s) - s‖ ^ 2) (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩))
    (hpow : msgAvgPower m σ enc j ≤ m * P) :
    msgAvgPowerENNReal m σ enc j ≤ ENNReal.ofReal (m * P) := by
  rw [msgAvgPowerENNReal_eq_ofReal hint]
  exact ENNReal.ofReal_le_ofReal hpow

/-- Message-averaged expected input power `𝔼[‖U^m‖^2]`. -/
noncomputable def avgPower (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M) : ℝ :=
  ∫ ω, ‖inputRV enc ω‖ ^ 2 ∂(experimentMeasure m M σ)

/-- Definitional unfolding of `avgPower`. -/
theorem avgPower_def (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M) :
    avgPower m M σ enc = ∫ ω, ‖inputRV enc ω‖ ^ 2 ∂(experimentMeasure m M σ) := rfl

/-- `avgPower` is always nonnegative. -/
theorem avgPower_nonneg (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M) :
    0 ≤ avgPower m M σ enc :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Extended-nonnegative message-averaged expected input power `∫⁻ ω, ‖U^m‖^2` in `ℝ≥0∞`. -/
noncomputable def avgPowerENNReal (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (‖inputRV enc ω‖ ^ 2) ∂(experimentMeasure m M σ)

/-- Definitional unfolding of `avgPowerENNReal`. -/
theorem avgPowerENNReal_def (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M) :
    avgPowerENNReal m M σ enc =
      ∫⁻ ω, ENNReal.ofReal (‖inputRV enc ω‖ ^ 2) ∂(experimentMeasure m M σ) := rfl

/-- For square-integrable inputs, `avgPowerENNReal` equals `ENNReal.ofReal avgPower`. -/
theorem avgPowerENNReal_eq_ofReal {m M : ℕ} [NeZero M] {σ : ℝ} {enc : Encoder m M}
    (hint : Integrable (fun ω ↦ ‖inputRV enc ω‖ ^ 2) (experimentMeasure m M σ)) :
    avgPowerENNReal m M σ enc = ENNReal.ofReal (avgPower m M σ enc) := by
  rw [avgPowerENNReal_def, avgPower_def,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]

/-- Per-message power constraint `∀ j, msgAvgPower m σ enc j ≤ m * P` implies `avgPower ≤ m * P`. -/
theorem avgPower_le_of_msgAvgPower_le (m M : ℕ) [NeZero M] (σ P : ℝ) {enc : Encoder m M}
    (henc : Measurable enc)
    (hint : ∀ j : Fin M,
      Integrable (fun s ↦ ‖enc (j, s) - s‖ ^ 2) (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩))
    (hpow : ∀ j : Fin M, msgAvgPower m σ enc j ≤ m * P) :
    avgPower m M σ enc ≤ m * P := by
  let μM : Measure (Fin M) := (PMF.uniformFintype (Fin M)).toMeasure
  let μS : Measure (EuclideanSpace ℝ (Fin m)) := iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩
  let μZ : Measure (EuclideanSpace ℝ (Fin m)) := iidGaussian m 1
  have : IsProbabilityMeasure μM := PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure μS := instIsProbabilityMeasureIidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩
  have : IsProbabilityMeasure μZ := instIsProbabilityMeasureIidGaussian m 1
  have hmeas_sq : Measurable (fun p : Fin M × EuclideanSpace ℝ (Fin m) ↦ ‖enc p - p.2‖ ^ 2) :=
    (continuous_norm.measurable.comp (henc.sub measurable_snd)).pow_const 2
  have h_inner_int : Integrable (fun p : Fin M × EuclideanSpace ℝ (Fin m) ↦ ‖enc p - p.2‖ ^ 2)
      (μM.prod μS) := by
    rw [integrable_prod_iff hmeas_sq.aestronglyMeasurable]
    exact ⟨ae_of_all _ hint, Integrable.of_finite⟩
  have h_eq : avgPower m M σ enc =
      ∫ p : Fin M × EuclideanSpace ℝ (Fin m), ‖enc p - p.2‖ ^ 2 ∂(μM.prod μS) := by
    rw [avgPower_def, experimentMeasure_def]
    simp_rw [inputRV_apply]
    rw [integral_prod _ (h_inner_int.comp_fst μZ)]
    simp [integral_const, probReal_univ]
  rw [h_eq, integral_prod _ h_inner_int]
  have h_fintype :
      ∫ j : Fin M, ∫ s, ‖enc (j, s) - s‖ ^ 2 ∂μS ∂μM =
        ∑ j : Fin M, (μM.real {j}) * msgAvgPower m σ enc j := by
    rw [integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_eq_mul, Measure.real]
    rfl
  rw [h_fintype]
  have h_sum_real : ∑ j : Fin M, μM.real {j} = 1 := by
    have hsing : ∀ j : Fin M, μM.real {j} = (M : ℝ)⁻¹ := fun j ↦ by
      rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp_rw [hsing, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne M))
  calc ∑ j : Fin M, μM.real {j} * msgAvgPower m σ enc j
      ≤ ∑ j : Fin M, μM.real {j} * (m * P) := by
        gcongr with j _
        exact hpow j
    _ = (∑ j : Fin M, μM.real {j}) * (m * P) := (Finset.sum_mul _ _ _).symm
    _ = m * P := by rw [h_sum_real, one_mul]

/-- Extended-nonnegative per-message power bound implies `avgPowerENNReal ≤ ENNReal.ofReal (m * P)`
and square-integrability of `‖inputRV enc ω‖ ^ 2`. -/
theorem avgPowerENNReal_le_of_msgAvgPowerENNReal_le (m M : ℕ) [NeZero M] (σ P : ℝ) (hP : 0 ≤ P)
    {enc : Encoder m M} (henc : Measurable enc)
    (hpow : ∀ j : Fin M, msgAvgPowerENNReal m σ enc j ≤ ENNReal.ofReal (m * P)) :
    avgPowerENNReal m M σ enc ≤ ENNReal.ofReal (m * P) := by
  have hint_j : ∀ j : Fin M,
      Integrable (fun s ↦ ‖enc (j, s) - s‖ ^ 2) (iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩) :=
    fun j ↦ integrable_of_msgAvgPowerENNReal_ne_top henc
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hpow j))
  have hpow_j : ∀ j : Fin M, msgAvgPower m σ enc j ≤ m * P :=
    fun j ↦ msgAvgPower_le_of_msgAvgPowerENNReal_le hP henc (hpow j)
  let μM : Measure (Fin M) := (PMF.uniformFintype (Fin M)).toMeasure
  let μS : Measure (EuclideanSpace ℝ (Fin m)) := iidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩
  let μZ : Measure (EuclideanSpace ℝ (Fin m)) := iidGaussian m 1
  have : IsProbabilityMeasure μM := PMF.toMeasure.isProbabilityMeasure _
  have : IsProbabilityMeasure μS := instIsProbabilityMeasureIidGaussian m ⟨σ ^ 2, sq_nonneg σ⟩
  have : IsProbabilityMeasure μZ := instIsProbabilityMeasureIidGaussian m 1
  have hmeas_sq : Measurable (fun p : Fin M × EuclideanSpace ℝ (Fin m) ↦ ‖enc p - p.2‖ ^ 2) :=
    (continuous_norm.measurable.comp (henc.sub measurable_snd)).pow_const 2
  have h_inner_int : Integrable (fun p : Fin M × EuclideanSpace ℝ (Fin m) ↦ ‖enc p - p.2‖ ^ 2)
      (μM.prod μS) := by
    rw [integrable_prod_iff hmeas_sq.aestronglyMeasurable]
    exact ⟨ae_of_all _ hint_j, Integrable.of_finite⟩
  have hint_all : Integrable (fun ω ↦ ‖inputRV enc ω‖ ^ 2) (experimentMeasure m M σ) := by
    rw [experimentMeasure_def]
    exact h_inner_int.comp_fst μZ
  rw [avgPowerENNReal_eq_ofReal hint_all]
  exact ENNReal.ofReal_le_ofReal (avgPower_le_of_msgAvgPower_le m M σ P henc hint_j hpow_j)

/-- Message decoding error probability `ε_m(E_m, D_m) = Pr(M ≠ M_hat)`. -/
noncomputable def errorProb (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M)
    (dec : Decoder m M) : ℝ :=
  (experimentMeasure m M σ).real {ω | decodedMsgRV enc dec ω ≠ msgRV ω}

/-- Definitional unfolding of `errorProb`. -/
theorem errorProb_def (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M) (dec : Decoder m M) :
    errorProb m M σ enc dec =
      (experimentMeasure m M σ).real {ω | decodedMsgRV enc dec ω ≠ msgRV ω} := rfl

/-- `errorProb` is nonnegative. -/
theorem errorProb_nonneg (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M) (dec : Decoder m M) :
    0 ≤ errorProb m M σ enc dec :=
  measureReal_nonneg

/-- `errorProb` is at most `1`. -/
theorem errorProb_le_one (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M) (dec : Decoder m M) :
    errorProb m M σ enc dec ≤ 1 :=
  measureReal_le_one

/-- When `M = 1` (zero-rate / Witsenhausen case), `errorProb` is identically `0`. -/
@[simp, grind =]
theorem errorProb_one (m : ℕ) (σ : ℝ) (enc : Encoder m 1) (dec : Decoder m 1) :
    errorProb m 1 σ enc dec = 0 := by
  have hemp : {ω : (Fin 1 × EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) |
      decodedMsgRV enc dec ω ≠ msgRV ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact Subsingleton.elim _ _
  rw [errorProb_def, hemp, measureReal_empty]

/-- Per-letter expected distortion `m⁻¹ * 𝔼[‖X^m - X_hat^m‖^2]`. -/
noncomputable def blockMSE (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M)
    (dec : Decoder m M) : ℝ :=
  (m : ℝ)⁻¹ * ∫ ω, ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2 ∂(experimentMeasure m M σ)

/-- Definitional unfolding of `blockMSE`. -/
theorem blockMSE_def (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M) (dec : Decoder m M) :
    blockMSE m M σ enc dec =
      (m : ℝ)⁻¹ *
        ∫ ω, ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2 ∂(experimentMeasure m M σ) := rfl

/-- `blockMSE` is nonnegative. -/
theorem blockMSE_nonneg (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M) (dec : Decoder m M) :
    0 ≤ blockMSE m M σ enc dec :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Extended-nonnegative per-letter expected distortion `m⁻¹ * ∫⁻ ω, ‖X^m - X_hat^m‖^2` in `ℝ≥0∞`,
avoiding Bochner-integral totalization to `0` on non-integrable decoders. -/
noncomputable def blockMSEENNReal (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M)
    (dec : Decoder m M) : ℝ≥0∞ :=
  (ENNReal.ofReal m)⁻¹ *
    ∫⁻ ω, ENNReal.ofReal (‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2)
      ∂(experimentMeasure m M σ)

/-- Definitional unfolding of `blockMSEENNReal`. -/
theorem blockMSEENNReal_def (m M : ℕ) [NeZero M] (σ : ℝ) (enc : Encoder m M)
    (dec : Decoder m M) :
    blockMSEENNReal m M σ enc dec =
      (ENNReal.ofReal m)⁻¹ *
        ∫⁻ ω, ENNReal.ofReal (‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2)
          ∂(experimentMeasure m M σ) := rfl

/-- For square-integrable reconstruction error at `1 ≤ m`, `blockMSEENNReal` equals
`ENNReal.ofReal blockMSE`. -/
theorem blockMSEENNReal_eq_ofReal {m M : ℕ} [NeZero M] (hm : 1 ≤ m) {σ : ℝ}
    {enc : Encoder m M} {dec : Decoder m M}
    (hint : Integrable (fun ω ↦ ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2)
      (experimentMeasure m M σ)) :
    blockMSEENNReal m M σ enc dec = ENNReal.ofReal (blockMSE m M σ enc dec) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [blockMSEENNReal_def, blockMSE_def,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← ENNReal.ofReal_inv_of_pos hm_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)]

/-- Finite `blockMSEENNReal` for measurable `(enc, dec)` implies square-integrability of the
reconstruction error. -/
theorem integrable_of_blockMSEENNReal_ne_top {m M : ℕ} [NeZero M] {σ : ℝ}
    {enc : Encoder m M} {dec : Decoder m M} (henc : Measurable enc) (hdec : Measurable dec)
    (hfin : blockMSEENNReal m M σ enc dec ≠ ⊤) :
    Integrable (fun ω ↦ ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2)
      (experimentMeasure m M σ) := by
  have hmeas : Measurable
      (fun ω ↦ ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2) :=
    (continuous_norm.measurable.comp
      ((measurable_modifiedHostRV henc).sub (measurable_decodedHostRV henc hdec))).pow_const 2
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun ω ↦ (‖‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2‖ₑ : ℝ≥0∞)) =
      fun ω ↦ ENNReal.ofReal (‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2) := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  rw [heq]
  have hm_ne_zero : (ENNReal.ofReal m)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  rw [blockMSEENNReal_def] at hfin
  exact lt_top_iff_ne_top.mpr (mt (fun h ↦ ENNReal.mul_eq_top.mpr (Or.inl ⟨hm_ne_zero, h⟩)) hfin)

/-- Expected Witsenhausen weighted cost `𝔼[J] = m⁻¹ k^2 𝔼[‖U^m‖^2] + m⁻¹ 𝔼[‖X^m - X_hat^m‖^2]`. -/
noncomputable def witsenhausenAvgCost (m M : ℕ) [NeZero M] (σ k : ℝ) (enc : Encoder m M)
    (dec : Decoder m M) : ℝ :=
  (m : ℝ)⁻¹ * k ^ 2 * avgPower m M σ enc + blockMSE m M σ enc dec

/-- Definitional unfolding of `witsenhausenAvgCost`. -/
theorem witsenhausenAvgCost_def (m M : ℕ) [NeZero M] (σ k : ℝ) (enc : Encoder m M)
    (dec : Decoder m M) :
    witsenhausenAvgCost m M σ k enc dec =
      (m : ℝ)⁻¹ * k ^ 2 * avgPower m M σ enc + blockMSE m M σ enc dec := rfl

/-- Extended-nonnegative expected Witsenhausen weighted cost in `ℝ≥0∞`. -/
noncomputable def witsenhausenAvgCostENNReal (m M : ℕ) [NeZero M] (σ k : ℝ) (enc : Encoder m M)
    (dec : Decoder m M) : ℝ≥0∞ :=
  (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (k ^ 2) * avgPowerENNReal m M σ enc +
    blockMSEENNReal m M σ enc dec

/-- Definitional unfolding of `witsenhausenAvgCostENNReal`. -/
theorem witsenhausenAvgCostENNReal_def (m M : ℕ) [NeZero M] (σ k : ℝ) (enc : Encoder m M)
    (dec : Decoder m M) :
    witsenhausenAvgCostENNReal m M σ k enc dec =
      (ENNReal.ofReal m)⁻¹ * ENNReal.ofReal (k ^ 2) * avgPowerENNReal m M σ enc +
        blockMSEENNReal m M σ enc dec := rfl

/-- For square-integrable input and reconstruction error at `1 ≤ m`, `witsenhausenAvgCostENNReal`
equals `ENNReal.ofReal witsenhausenAvgCost`. -/
theorem witsenhausenAvgCostENNReal_eq_ofReal {m M : ℕ} [NeZero M] (hm : 1 ≤ m) {σ k : ℝ}
    {enc : Encoder m M} {dec : Decoder m M}
    (hintU : Integrable (fun ω ↦ ‖inputRV enc ω‖ ^ 2) (experimentMeasure m M σ))
    (hintX : Integrable (fun ω ↦ ‖modifiedHostRV enc ω - decodedHostRV enc dec ω‖ ^ 2)
      (experimentMeasure m M σ)) :
    witsenhausenAvgCostENNReal m M σ k enc dec =
      ENNReal.ofReal (witsenhausenAvgCost m M σ k enc dec) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hc1 : 0 ≤ (m : ℝ)⁻¹ * k ^ 2 := mul_nonneg (inv_nonneg.mpr hm_pos.le) (sq_nonneg k)
  rw [witsenhausenAvgCostENNReal_def, witsenhausenAvgCost_def,
    avgPowerENNReal_eq_ofReal hintU, blockMSEENNReal_eq_ofReal hm hintX,
    ENNReal.ofReal_add (mul_nonneg hc1 (avgPower_nonneg m M σ enc)) (blockMSE_nonneg m M σ enc dec),
    ENNReal.ofReal_mul hc1, ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le),
    ENNReal.ofReal_inv_of_pos hm_pos]

/-- An encoder-decoder sequence `{M_m, E_m, D_m}_{m=1}^∞` is reliable at power `P` and rate `R`
if `liminf_{m→∞} m⁻¹ log_2 M_m ≥ R`, each `E_m` and `D_m` is measurable, each message uses
average power at most `m * P` in `ℝ≥0∞`, and `ε_m(E_m, D_m) → 0`. -/
def IsReliableSequence (σ P R : ℝ) (M : ℕ → ℕ+)
    (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)) : Prop :=
  R ≤ Filter.liminf (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.logb 2 (M m)) Filter.atTop ∧
  (∀ m, 1 ≤ m → Measurable (enc m) ∧ Measurable (dec m)) ∧
  (∀ m, 1 ≤ m → ∀ j : Fin (M m),
    msgAvgPowerENNReal m σ (enc m) j ≤ ENNReal.ofReal (m * P)) ∧
  Filter.Tendsto (fun m : ℕ ↦ errorProb m (M m) σ (enc m) (dec m)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsReliableSequence`. -/
theorem isReliableSequence_def (σ P R : ℝ) (M : ℕ → ℕ+)
    (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)) :
    IsReliableSequence σ P R M enc dec ↔
      R ≤ Filter.liminf (fun m : ℕ ↦ (m : ℝ)⁻¹ * Real.logb 2 (M m)) Filter.atTop ∧
      (∀ m, 1 ≤ m → Measurable (enc m) ∧ Measurable (dec m)) ∧
      (∀ m, 1 ≤ m → ∀ j : Fin (M m),
        msgAvgPowerENNReal m σ (enc m) j ≤ ENNReal.ofReal (m * P)) ∧
      Filter.Tendsto (fun m : ℕ ↦ errorProb m (M m) σ (enc m) (dec m)) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Extended-nonnegative asymptotic limsup distortion `limsup_{m→∞} blockMSEENNReal_m` in `ℝ≥0∞`. -/
noncomputable def seqLimsupMSEENNReal (σ : ℝ) (M : ℕ → ℕ+)
    (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)) : ℝ≥0∞ :=
  Filter.limsup (fun m : ℕ ↦ blockMSEENNReal m (M m) σ (enc m) (dec m)) Filter.atTop

/-- Definitional unfolding of `seqLimsupMSEENNReal`. -/
theorem seqLimsupMSEENNReal_def (σ : ℝ) (M : ℕ → ℕ+)
    (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)) :
    seqLimsupMSEENNReal σ M enc dec =
      Filter.limsup (fun m : ℕ ↦ blockMSEENNReal m (M m) σ (enc m) (dec m)) Filter.atTop := rfl

/-- Extended-nonnegative minimum asymptotic distortion `MMSE(P, R)` in `ℝ≥0∞`. -/
noncomputable def mmseENNReal (σ P R : ℝ) : ℝ≥0∞ :=
  ⨅ (M : ℕ → ℕ+) (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m))
    (_ : IsReliableSequence σ P R M enc dec), seqLimsupMSEENNReal σ M enc dec

/-- Definitional unfolding of `mmseENNReal`. -/
theorem mmseENNReal_def (σ P R : ℝ) :
    mmseENNReal σ P R =
      ⨅ (M : ℕ → ℕ+) (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m))
        (_ : IsReliableSequence σ P R M enc dec), seqLimsupMSEENNReal σ M enc dec := rfl

/-- Real-valued minimum asymptotic distortion `MMSE(P, R)`. -/
noncomputable def mmse (σ P R : ℝ) : ℝ :=
  (mmseENNReal σ P R).toReal

/-- Definitional unfolding of `mmse`. -/
theorem mmse_def (σ P R : ℝ) : mmse σ P R = (mmseENNReal σ P R).toReal := rfl

/-- `mmse σ P R` is nonnegative. -/
theorem mmse_nonneg (σ P R : ℝ) : 0 ≤ mmse σ P R :=
  ENNReal.toReal_nonneg

/-- Upper bound on `mmseENNReal` from any reliable sequence. -/
theorem mmseENNReal_le_of_reliable {σ P R : ℝ} {M : ℕ → ℕ+}
    {enc : ∀ m, Encoder m (M m)} {dec : ∀ m, Decoder m (M m)}
    (hrel : IsReliableSequence σ P R M enc dec) :
    mmseENNReal σ P R ≤ seqLimsupMSEENNReal σ M enc dec :=
  iInf₂_le_of_le M enc (iInf₂_le dec hrel)

/-- Lower bound on `mmseENNReal` from a uniform lower bound over all reliable sequences. -/
theorem le_mmseENNReal_of_forall_reliable {σ P R : ℝ} {c : ℝ≥0∞}
    (hc : ∀ (M : ℕ → ℕ+) (enc : ∀ m, Encoder m (M m)) (dec : ∀ m, Decoder m (M m)),
      IsReliableSequence σ P R M enc dec → c ≤ seqLimsupMSEENNReal σ M enc dec) :
    c ≤ mmseENNReal σ P R :=
  le_iInf fun M ↦ le_iInf fun enc ↦ le_iInf fun dec ↦ le_iInf fun hrel ↦ hc M enc dec hrel

end OperationalDefinitions

/-! ### Analytical lower and upper bound expressions -/

section AnalyticalBounds

/-- Inner objective of Theorem 1 and Corollary 1 for fixed `(σ, P, R, σ_SU, γ)`. -/
noncomputable def lowerBoundTerm (σ P R σ_SU γ : ℝ) : ℝ :=
  (1 / γ ^ 2) *
    (max 0
      (Real.sqrt (σ ^ 2 * (2 : ℝ) ^ (2 * R) / (1 + σ ^ 2 + P + 2 * σ_SU)) -
        Real.sqrt ((1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P - 2 * γ * (1 - γ) * σ_SU))) ^ 2

/-- Definitional unfolding of `lowerBoundTerm`. -/
theorem lowerBoundTerm_def (σ P R σ_SU γ : ℝ) :
    lowerBoundTerm σ P R σ_SU γ =
      (1 / γ ^ 2) *
        (max 0
          (Real.sqrt (σ ^ 2 * (2 : ℝ) ^ (2 * R) / (1 + σ ^ 2 + P + 2 * σ_SU)) -
            Real.sqrt ((1 - γ) ^ 2 * σ ^ 2 + γ ^ 2 * P - 2 * γ * (1 - γ) * σ_SU))) ^ 2 := rfl

/-- `lowerBoundTerm` is always nonnegative. -/
theorem lowerBoundTerm_nonneg (σ P R σ_SU γ : ℝ) : 0 ≤ lowerBoundTerm σ P R σ_SU γ := by
  rw [lowerBoundTerm_def]
  positivity

/-- Supremum over `γ > 0` of `lowerBoundTerm σ P R σ_SU γ`. -/
noncomputable def lowerBoundAtCorr (σ P R σ_SU : ℝ) : ℝ :=
  sSup (lowerBoundTerm σ P R σ_SU '' Set.Ioi 0)

/-- Definitional unfolding of `lowerBoundAtCorr`. -/
theorem lowerBoundAtCorr_def (σ P R σ_SU : ℝ) :
    lowerBoundAtCorr σ P R σ_SU = sSup (lowerBoundTerm σ P R σ_SU '' Set.Ioi 0) := rfl

/-- Lower endpoint `max{-σ√P, (2^{2R} - 1 - P - σ^2)/2}` for `σ_SU` in Theorem 1. -/
noncomputable def corrLowerBound (σ P R : ℝ) : ℝ :=
  max (-σ * Real.sqrt P) (((2 : ℝ) ^ (2 * R) - 1 - P - σ ^ 2) / 2)

/-- Definitional unfolding of `corrLowerBound`. -/
theorem corrLowerBound_def (σ P R : ℝ) :
    corrLowerBound σ P R =
      max (-σ * Real.sqrt P) (((2 : ℝ) ^ (2 * R) - 1 - P - σ ^ 2) / 2) := rfl

/-- Upper endpoint `σ√P` for `σ_SU`. -/
noncomputable def corrUpperBound (σ P : ℝ) : ℝ :=
  σ * Real.sqrt P

/-- Definitional unfolding of `corrUpperBound`. -/
theorem corrUpperBound_def (σ P : ℝ) :
    corrUpperBound σ P = σ * Real.sqrt P := rfl

/-- Theorem 1 lower bound on `MMSE(P, R)` for `P ≥ 2^{2R} - 1`. -/
noncomputable def theorem1LowerBound (σ P R : ℝ) : ℝ :=
  sInf (lowerBoundAtCorr σ P R '' Set.Icc (corrLowerBound σ P R) (corrUpperBound σ P))

/-- Definitional unfolding of `theorem1LowerBound`. -/
theorem theorem1LowerBound_def (σ P R : ℝ) :
    theorem1LowerBound σ P R =
      sInf (lowerBoundAtCorr σ P R '' Set.Icc (corrLowerBound σ P R) (corrUpperBound σ P)) := rfl

/-- Corollary 1 lower bound on `MMSE(P, 0)` for the vector Witsenhausen problem. -/
noncomputable def witsenhausenLowerBound (σ P : ℝ) : ℝ :=
  sInf (lowerBoundAtCorr σ P 0 '' Set.Icc (-σ * Real.sqrt P) (σ * Real.sqrt P))

/-- Definitional unfolding of `witsenhausenLowerBound`. -/
theorem witsenhausenLowerBound_def (σ P : ℝ) :
    witsenhausenLowerBound σ P =
      sInf (lowerBoundAtCorr σ P 0 '' Set.Icc (-σ * Real.sqrt P) (σ * Real.sqrt P)) := rfl

/-- Prior Grover–Sahai (2010) lower bound on `MMSE(P, 0)`. -/
noncomputable def groverSahaiLowerBound (σ P : ℝ) : ℝ :=
  (max 0 (Real.sqrt (σ ^ 2 / (σ ^ 2 + P + 2 * σ * Real.sqrt P + 1)) - Real.sqrt P)) ^ 2

/-- Definitional unfolding of `groverSahaiLowerBound`. -/
theorem groverSahaiLowerBound_def (σ P : ℝ) :
    groverSahaiLowerBound σ P =
      (max 0 (Real.sqrt (σ ^ 2 / (σ ^ 2 + P + 2 * σ * Real.sqrt P + 1)) - Real.sqrt P)) ^ 2 := rfl

/-- `groverSahaiLowerBound` is always nonnegative. -/
theorem groverSahaiLowerBound_nonneg (σ P : ℝ) : 0 ≤ groverSahaiLowerBound σ P :=
  sq_nonneg _

/-- Variance `σ_tilde^2 = σ^2 (1 - √P_lin / σ)^2` of the linearly scaled host signal. -/
noncomputable def scaledHostVar (σ P_lin : ℝ) : ℝ :=
  σ ^ 2 * (1 - Real.sqrt P_lin / σ) ^ 2

/-- Definitional unfolding of `scaledHostVar`. -/
theorem scaledHostVar_def (σ P_lin : ℝ) :
    scaledHostVar σ P_lin = σ ^ 2 * (1 - Real.sqrt P_lin / σ) ^ 2 := rfl

/-- `scaledHostVar` is always nonnegative. -/
theorem scaledHostVar_nonneg (σ P_lin : ℝ) : 0 ≤ scaledHostVar σ P_lin := by
  rw [scaledHostVar_def]; positivity

/-- Common denominator `P_dpc σ_tilde^2 (1 - α)^2 + P_dpc + α^2 σ_tilde^2` in Linear+DPC. -/
noncomputable def dpcDenom (σ P_lin P_dpc α : ℝ) : ℝ :=
  P_dpc * scaledHostVar σ P_lin * (1 - α) ^ 2 + P_dpc + α ^ 2 * scaledHostVar σ P_lin

/-- Definitional unfolding of `dpcDenom`. -/
theorem dpcDenom_def (σ P_lin P_dpc α : ℝ) :
    dpcDenom σ P_lin P_dpc α =
      P_dpc * scaledHostVar σ P_lin * (1 - α) ^ 2 + P_dpc + α ^ 2 * scaledHostVar σ P_lin := rfl

/-- `dpcDenom` is strictly positive whenever `P_dpc > 0`. -/
theorem dpcDenom_pos {σ P_lin P_dpc : ℝ} (hPdpc : 0 < P_dpc) (α : ℝ) :
    0 < dpcDenom σ P_lin P_dpc α := by
  rw [dpcDenom_def]
  have h1 : 0 ≤ P_dpc * scaledHostVar σ P_lin * (1 - α) ^ 2 :=
    mul_nonneg (mul_nonneg hPdpc.le (scaledHostVar_nonneg σ P_lin)) (sq_nonneg _)
  have h2 : 0 ≤ α ^ 2 * scaledHostVar σ P_lin :=
    mul_nonneg (sq_nonneg α) (scaledHostVar_nonneg σ P_lin)
  linarith

/-- Achievable rate `R_DPC` of the Linear+DPC strategy. -/
noncomputable def dpcRate (σ P_lin P_dpc α : ℝ) : ℝ :=
  (1 / 2) * Real.logb 2
    (P_dpc * (P_dpc + scaledHostVar σ P_lin + 1) / dpcDenom σ P_lin P_dpc α)

/-- Definitional unfolding of `dpcRate`. -/
theorem dpcRate_def (σ P_lin P_dpc α : ℝ) :
    dpcRate σ P_lin P_dpc α =
      (1 / 2) * Real.logb 2
        (P_dpc * (P_dpc + scaledHostVar σ P_lin + 1) / dpcDenom σ P_lin P_dpc α) := rfl

/-- Achievable distortion `MMSE_DPC` of the Linear+DPC strategy. -/
noncomputable def dpcDistortion (σ P_lin P_dpc α : ℝ) : ℝ :=
  P_dpc * scaledHostVar σ P_lin * (1 - α) ^ 2 / dpcDenom σ P_lin P_dpc α

/-- Definitional unfolding of `dpcDistortion`. -/
theorem dpcDistortion_def (σ P_lin P_dpc α : ℝ) :
    dpcDistortion σ P_lin P_dpc α =
      P_dpc * scaledHostVar σ P_lin * (1 - α) ^ 2 / dpcDenom σ P_lin P_dpc α := rfl

/-- `dpcDistortion` is nonnegative whenever `P_dpc ≥ 0`. -/
theorem dpcDistortion_nonneg {σ P_lin P_dpc : ℝ} (hPdpc : 0 ≤ P_dpc) (α : ℝ) :
    0 ≤ dpcDistortion σ P_lin P_dpc α := by
  rw [dpcDistortion_def, dpcDenom_def]
  have h1 : 0 ≤ P_dpc * scaledHostVar σ P_lin * (1 - α) ^ 2 :=
    mul_nonneg (mul_nonneg hPdpc (scaledHostVar_nonneg σ P_lin)) (sq_nonneg _)
  have h2 : 0 ≤ α ^ 2 * scaledHostVar σ P_lin :=
    mul_nonneg (sq_nonneg α) (scaledHostVar_nonneg σ P_lin)
  exact div_nonneg h1 (by linarith)

/-- Objective inside the supremum for `C(P)` at correlation `s = σ_SU`. -/
noncomputable def zeroDistortionRateAt (σ P s : ℝ) : ℝ :=
  (1 / 2) * Real.logb 2
    ((P * σ ^ 2 - s ^ 2) * (1 + σ ^ 2 + P + 2 * s) / (σ ^ 2 * (σ ^ 2 + P + 2 * s)))

/-- Definitional unfolding of `zeroDistortionRateAt`. -/
theorem zeroDistortionRateAt_def (σ P s : ℝ) :
    zeroDistortionRateAt σ P s =
      (1 / 2) * Real.logb 2
        ((P * σ ^ 2 - s ^ 2) * (1 + σ ^ 2 + P + 2 * s) / (σ ^ 2 * (σ ^ 2 + P + 2 * s))) := rfl

/-- Zero-distortion capacity `C(P)` (Corollary 2) over the non-degenerate interval `(-σ√P, 0]`. -/
noncomputable def zeroDistortionCapacity (σ P : ℝ) : ℝ :=
  sSup (zeroDistortionRateAt σ P '' Set.Ioc (-σ * Real.sqrt P) 0)

/-- Definitional unfolding of `zeroDistortionCapacity`. -/
theorem zeroDistortionCapacity_def (σ P : ℝ) :
    zeroDistortionCapacity σ P =
      sSup (zeroDistortionRateAt σ P '' Set.Ioc (-σ * Real.sqrt P) 0) := rfl

end AnalyticalBounds

end Papers.arxiv_1003_0520
