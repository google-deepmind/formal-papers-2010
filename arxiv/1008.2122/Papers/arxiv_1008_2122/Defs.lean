module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunxuan Ye, Prakash Narayan, "Secret Key
   and Private Key Constructions for Simple Multiterminal Source Models", arXiv:1008.2122 (v1),
   https://arxiv.org/abs/1008.2122. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CoveringRate
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.SourceCoding

/-!
# Base-2 Information Measures and Secret/Private Key Definitions

Base-2 discrete Shannon entropy, conditional entropy, mutual information, conditional mutual
information, i.i.d. $n$-repetition discrete memoryless multiple source (DMMS) laws, and the
$\varepsilon$-secret key ($\varepsilon$-SK), $\varepsilon$-private key ($\varepsilon$-PK),
achievable rate, and strong capacity definitions of Ye and Narayan (2010).

## Main declarations

- `Papers.arxiv_1008_2122.bitBinaryEntropy`, `Papers.arxiv_1008_2122.pmfBitEntropy`,
  `Papers.arxiv_1008_2122.bitEntropyRV`, `Papers.arxiv_1008_2122.bitCondEntropyRV`,
  `Papers.arxiv_1008_2122.bitMutualInfoRV`, `Papers.arxiv_1008_2122.bitCondMutualInfoRV`,
  `Papers.arxiv_1008_2122.bitMutualInfoRV_prod_right_le_add`: base-2 information-theoretic
  functionals and chain-rule subadditivity identities.
- `Papers.arxiv_1008_2122.iidSourceLaw`, `Papers.arxiv_1008_2122.termObs`,
  `Papers.arxiv_1008_2122.discreteMeasurableSpace`: i.i.d. $n$-repetition source distributions,
  coordinate terminal observation maps, and discrete measurable-space helpers.
- `Papers.arxiv_1008_2122.IsEpsSecretKey`, `Papers.arxiv_1008_2122.IsEpsPrivateKey`,
  `Papers.arxiv_1008_2122.IsInteractiveTranscript`,
  `Papers.arxiv_1008_2122.IsRealizableEpsSK`, `Papers.arxiv_1008_2122.IsRealizableEpsPK`,
  `Papers.arxiv_1008_2122.IsAchievableSKRate`,
  `Papers.arxiv_1008_2122.IsStronglyAchievableSKRate`, `Papers.arxiv_1008_2122.skCapacity`,
  `Papers.arxiv_1008_2122.strongSKCapacity`, `Papers.arxiv_1008_2122.IsAchievablePKRate`,
  `Papers.arxiv_1008_2122.IsStronglyAchievablePKRate`, `Papers.arxiv_1008_2122.pkCapacity`,
  `Papers.arxiv_1008_2122.strongPKCapacity`: formalizations of $\varepsilon$-SK,
  $\varepsilon$-PK, interactive multi-round protocols, and Definition 1.

## Source correspondence

In `paper-final.tex` (`arXiv:1008.2122v1`):
- Section I & Section II.A (`paper-final.tex:290-355`): $\varepsilon$-secret key and
  $\varepsilon$-private key conditions (`IsEpsSecretKey`, `IsEpsPrivateKey`) and multi-round
  interactive public communication (`IsInteractiveTranscript`, `IsRealizableEpsSK`,
  `IsRealizableEpsPK`).
- Definition 1 (`paper-final.tex:356-367`): `IsAchievableSKRate`, `IsStronglyAchievableSKRate`,
  `skCapacity`, `strongSKCapacity`, `IsAchievablePKRate`, `IsStronglyAchievablePKRate`,
  `pkCapacity`, `strongPKCapacity`.
- Section IV (`paper-final.tex:1106-1108`, eq. `(37)`): `bitMutualInfoRV_prod_right_le_add`.
-/

public section

noncomputable section

namespace Papers.arxiv_1008_2122

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set InformationTheory

/-! ### Base-2 binary entropy and finite-alphabet PMF entropy -/

section BaseTwoEntropy

/-- Base-2 binary entropy function $h(p) = -p \log_2 p - (1 - p) \log_2 (1 - p)$. -/
def bitBinaryEntropy (p : ℝ) : ℝ :=
  Real.qaryEntropyBase 2 p

/-- Definitional unfolding of `bitBinaryEntropy`. -/
lemma bitBinaryEntropy_def (p : ℝ) : bitBinaryEntropy p = Real.qaryEntropyBase 2 p := by
  rw [bitBinaryEntropy]

/-- Base-2 binary entropy vanishes at `0`. -/
@[simp] theorem bitBinaryEntropy_zero : bitBinaryEntropy 0 = 0 := by
  simp [bitBinaryEntropy_def]

/-- Base-2 binary entropy vanishes at `1`. -/
@[simp] theorem bitBinaryEntropy_one : bitBinaryEntropy 1 = 0 := by
  rw [bitBinaryEntropy_def, Real.qaryEntropyBase_one]
  norm_num

/-- Base-2 binary entropy equals `1` at `1 / 2`. -/
theorem bitBinaryEntropy_half : bitBinaryEntropy (1 / 2) = 1 := by
  rw [bitBinaryEntropy_def, Real.qaryEntropyBase_two_half]

/-- Base-2 binary entropy equals `1` at `2⁻¹`. -/
@[simp] theorem bitBinaryEntropy_inv_two : bitBinaryEntropy (2⁻¹ : ℝ) = 1 := by
  simpa [one_div] using bitBinaryEntropy_half

/-- Logarithmic expansion $h(p) = -p \log_2 p - (1 - p) \log_2 (1 - p)$. -/
theorem bitBinaryEntropy_eq_logb (p : ℝ) :
    bitBinaryEntropy p = -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p) := by
  rw [bitBinaryEntropy_def, Real.qaryEntropyBase_eq_logb]
  norm_num

/-- Symmetry $h(1 - p) = h(p)$ of base-2 binary entropy. -/
theorem bitBinaryEntropy_symm (p : ℝ) : bitBinaryEntropy (1 - p) = bitBinaryEntropy p := by
  rw [bitBinaryEntropy_eq_logb, bitBinaryEntropy_eq_logb, sub_sub_cancel]
  ring

/-- Base-2 binary entropy is nonnegative on `[0, 1]`. -/
theorem bitBinaryEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ bitBinaryEntropy p := by
  rw [bitBinaryEntropy_def]
  exact Real.qaryEntropyBase_nonneg 2 hp0 hp1

/-- Base-2 binary entropy is strictly positive on `(0, 1)`. -/
theorem bitBinaryEntropy_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < bitBinaryEntropy p := by
  rw [bitBinaryEntropy_def]
  exact Real.qaryEntropyBase_pos (by decide) hp0 hp1

/-- Base-2 binary entropy is at most `1` on `[0, 1]`. -/
theorem bitBinaryEntropy_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bitBinaryEntropy p ≤ 1 := by
  rw [bitBinaryEntropy_def]
  exact Real.qaryEntropyBase_le_one (by decide) hp0 hp1

/-- Base-2 binary entropy is strictly less than `1` on `[0, 1] \ {1 / 2}`. -/
theorem bitBinaryEntropy_lt_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hne : p ≠ 1 / 2) :
    bitBinaryEntropy p < 1 := by
  have hne' : p ≠ 1 - 1 / (2 : ℝ) := fun h ↦ hne (by linarith)
  rw [bitBinaryEntropy_def]
  exact Real.qaryEntropyBase_lt_one (by decide) hp0 hp1 hne'

/-- Continuity of `bitBinaryEntropy`. -/
@[fun_prop] theorem bitBinaryEntropy_continuous : Continuous bitBinaryEntropy := by
  change Continuous (fun p ↦ bitBinaryEntropy p)
  simp_rw [bitBinaryEntropy_def]
  exact Real.qaryEntropyBase_continuous 2

/-- `bitBinaryEntropy` is strictly increasing on `[0, 1 / 2]`. -/
theorem bitBinaryEntropy_strictMonoOn : StrictMonoOn bitBinaryEntropy (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  rw [bitBinaryEntropy_def, bitBinaryEntropy_def]
  have hhalf : (1 : ℝ) / 2 = 1 - 1 / (2 : ℝ) := by norm_num
  rw [hhalf] at hx hy
  exact Real.qaryEntropyBase_strictMonoOn (q := 2) (by decide) hx hy hxy

/-- `bitBinaryEntropy` is strictly decreasing on `[1 / 2, 1]`. -/
theorem bitBinaryEntropy_strictAntiOn : StrictAntiOn bitBinaryEntropy (Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  rw [bitBinaryEntropy_def, bitBinaryEntropy_def]
  have hhalf : (1 : ℝ) / 2 = 1 - 1 / (2 : ℝ) := by norm_num
  rw [hhalf] at hx hy
  exact Real.qaryEntropyBase_strictAntiOn (q := 2) (by decide) hx hy hxy

/-- Base-2 discrete Shannon entropy $H_2(p) = \sum_{x \in X} -p(x) \log_2 p(x)$ of a `PMF`. -/
def pmfBitEntropy {X : Type*} [Fintype X] (p : PMF X) : ℝ :=
  pmfEntropyBase 2 p

/-- Definitional unfolding of `pmfBitEntropy`. -/
lemma pmfBitEntropy_def {X : Type*} [Fintype X] (p : PMF X) :
    pmfBitEntropy p = pmfEntropyBase 2 p := by
  rw [pmfBitEntropy]

/-- Relation between `pmfBitEntropy p` and natural-logarithm `pmfShannonEntropyReal p`. -/
theorem pmfBitEntropy_eq_div_log_two {X : Type*} [Fintype X] (p : PMF X) :
    pmfBitEntropy p = pmfShannonEntropyReal p / Real.log 2 := by
  rw [pmfBitEntropy_def, pmfEntropyBase_def, pmfShannonEntropyReal_def]
  rfl

/-- Base-2 entropy of a point mass `PMF.pure a` vanishes. -/
@[simp] theorem pmfBitEntropy_pure {X : Type*} [Fintype X] (a : X) :
    pmfBitEntropy (PMF.pure a) = 0 := by
  rw [pmfBitEntropy_def, pmfEntropyBase_pure]

/-- Base-2 entropy of a `PMF` on a finite type is nonnegative. -/
theorem pmfBitEntropy_nonneg {X : Type*} [Fintype X] (p : PMF X) :
    0 ≤ pmfBitEntropy p := by
  rw [pmfBitEntropy_def]
  exact pmfEntropyBase_nonneg 2 p

/-- Base-2 entropy of a `PMF` on a finite type `X` is at most $\log_2 |X|$. -/
theorem pmfBitEntropy_le_logb_card {X : Type*} [Fintype X] (p : PMF X) :
    pmfBitEntropy p ≤ Real.logb 2 (Fintype.card X) := by
  rw [pmfBitEntropy_eq_div_log_two, Real.logb]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_le_log_card p)
    (Real.log_nonneg (by norm_num))

/-- Base-2 entropy attains $\log_2 |X|$ if and only if $p$ is uniform on `X`. -/
theorem pmfBitEntropy_eq_logb_card_iff {X : Type*} [Fintype X] [Nonempty X] (p : PMF X) :
    pmfBitEntropy p = Real.logb 2 (Fintype.card X) ↔ p = PMF.uniformFintype X := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [pmfBitEntropy_eq_div_log_two, Real.logb, div_left_inj₀ hlog2,
    pmfShannonEntropyReal_eq_log_card_iff]

/-- Base-2 entropy of `PMF.uniformFintype X` equals $\log_2 |X|$. -/
@[simp] theorem pmfBitEntropy_uniformFintype (X : Type*) [Fintype X] [Nonempty X] :
    pmfBitEntropy (PMF.uniformFintype X) = Real.logb 2 (Fintype.card X) :=
  (pmfBitEntropy_eq_logb_card_iff _).mpr rfl

/-- Additivity of `pmfBitEntropy` over a finite independent product `PMF.pi p`. -/
theorem pmfBitEntropy_pi {ι : Type*} [DecidableEq ι] [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) :
    pmfBitEntropy (PMF.pi p) = ∑ i : ι, pmfBitEntropy (p i) := by
  simp_rw [pmfBitEntropy_def]
  exact pmfEntropyBase_pi 2 p

/-- Base-2 entropy of the $n$-fold i.i.d. product `PMF.pi (fun _ : Fin n ↦ p)` is $n H_2(p)$. -/
@[simp] theorem pmfBitEntropy_pi_const {X : Type*} [Fintype X] (n : ℕ) (p : PMF X) :
    pmfBitEntropy (PMF.pi fun _ : Fin n ↦ p) = n * pmfBitEntropy p := by
  rw [pmfBitEntropy_def, pmfBitEntropy_def, pmfEntropyBase_pi_const]

/-- Deterministic pushforward cannot increase `pmfBitEntropy`. -/
theorem pmfBitEntropy_map_le {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X) (f : X → Y) :
    pmfBitEntropy (p.map f) ≤ pmfBitEntropy p := by
  rw [pmfBitEntropy_eq_div_log_two, pmfBitEntropy_eq_div_log_two]
  exact div_le_div_of_nonneg_right (pmfShannonEntropyReal_map_le p f)
    (Real.log_nonneg (by norm_num))

/-- Injective pushforward preserves `pmfBitEntropy`. -/
theorem pmfBitEntropy_map_of_injective {X Y : Type*} [Fintype X] [Fintype Y] (p : PMF X)
    {f : X → Y} (hf : Function.Injective f) :
    pmfBitEntropy (p.map f) = pmfBitEntropy p := by
  rw [pmfBitEntropy_eq_div_log_two, pmfBitEntropy_eq_div_log_two,
    pmfShannonEntropyReal_map_of_injective p hf]

end BaseTwoEntropy

/-! ### Base-2 random-variable entropy, conditional entropy, and mutual information -/

section BaseTwoRV

variable {Ω X Y Z X' Y' : Type*} [MeasurableSpace Ω]

/-- Base-2 discrete Shannon entropy $H_2(U) = H_{P,\mathbb{R}}(U) / \log 2$ of a random variable
$U : \Omega \to X$ into a finite measurable space $X$. -/
def bitEntropyRV [Fintype X] [MeasurableSpace X] (U : Ω → X) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal U P / Real.log 2

/-- Definitional unfolding of `bitEntropyRV`. -/
lemma bitEntropyRV_def [Fintype X] [MeasurableSpace X] (U : Ω → X) (P : Measure Ω) :
    bitEntropyRV U P = shannonEntropyRVReal U P / Real.log 2 := by
  rw [bitEntropyRV]

/-- Base-2 Shannon entropy of a constant random variable under a probability measure vanishes. -/
@[simp] theorem bitEntropyRV_const [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (c : X) (P : Measure Ω) [IsProbabilityMeasure P] :
    bitEntropyRV (fun _ : Ω ↦ c) P = 0 := by
  simp [bitEntropyRV_def]

/-- Base-2 Shannon entropy of a random variable under a probability measure is nonnegative. -/
theorem bitEntropyRV_nonneg [Fintype X] [MeasurableSpace X] (U : Ω → X) (P : Measure Ω)
    [IsProbabilityMeasure P] : 0 ≤ bitEntropyRV U P := by
  rw [bitEntropyRV_def, shannonEntropyRVReal_def]
  by_cases hU : AEMeasurable U P
  · have _ : IsProbabilityMeasure (P.map U) :=
      (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
    exact div_nonneg (shannonEntropyReal_nonneg (P.map U)) (Real.log_nonneg (by norm_num))
  · rw [Measure.map_of_not_aemeasurable_of_ne_zero hU
        (IsProbabilityMeasure.ne_zero P), shannonEntropyReal_def]
    refine div_nonneg (Finset.sum_nonneg fun x _ ↦ ?_) (Real.log_nonneg (by norm_num))
    exact Real.negMulLog_nonneg measureReal_nonneg
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

/-- Under `p.toMeasure` on a finite discrete space,
`bitEntropyRV id p.toMeasure = pmfBitEntropy p`. -/
theorem bitEntropyRV_toMeasure_id [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) : bitEntropyRV id p.toMeasure = pmfBitEntropy p := by
  rw [bitEntropyRV_def, shannonEntropyRVReal_def, Measure.map_id, shannonEntropyReal_toMeasure,
    pmfBitEntropy_eq_div_log_two]

/-- Pushforward of `p.toMeasure` along a measurable map `f` has `bitEntropyRV` equal to
`pmfBitEntropy (p.map f)`. -/
theorem bitEntropyRV_pmf_map [Fintype Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF X) {f : X → Y} (hf : Measurable f) :
    bitEntropyRV f p.toMeasure = pmfBitEntropy (p.map f) := by
  rw [bitEntropyRV_def, shannonEntropyRVReal_def, PMF.toMeasure_map f p hf,
    shannonEntropyReal_toMeasure, pmfBitEntropy_eq_div_log_two]

/-- Base-2 Shannon entropy of a random variable into `X` is at most $\log_2 |X|$. -/
theorem bitEntropyRV_le_logb_card [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (U : Ω → X) (P : Measure Ω) [IsProbabilityMeasure P] :
    bitEntropyRV U P ≤ Real.logb 2 (Fintype.card X) := by
  rw [bitEntropyRV_def, shannonEntropyRVReal_def, Real.logb]
  by_cases hU : AEMeasurable U P
  · have _ : IsProbabilityMeasure (P.map U) :=
      (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
    exact div_le_div_of_nonneg_right (shannonEntropyReal_le_log_card (P.map U))
      (Real.log_nonneg (by norm_num))
  · rw [Measure.map_of_not_aemeasurable_of_ne_zero hU (IsProbabilityMeasure.ne_zero P)]
    exact div_le_div_of_nonneg_right (shannonEntropyReal_le_log_card _)
      (Real.log_nonneg (by norm_num))

/-- Base-2 Shannon entropy attains $\log_2 |X|$ iff the pushforward law is uniform on `X`. -/
theorem bitEntropyRV_eq_logb_card_iff [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {U : Ω → X} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    bitEntropyRV U P = Real.logb 2 (Fintype.card X) ↔
      ∀ x : X, (P.map U) {x} = (Fintype.card X : ℝ≥0∞)⁻¹ := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have _ : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  rw [bitEntropyRV_def, shannonEntropyRVReal_def, Real.logb, div_left_inj₀ hlog2,
    shannonEntropyReal_eq_log_card_iff]

/-- Base-2 random-variable entropy is invariant under measurable equivalences. -/
theorem bitEntropyRV_comp_equiv [Fintype X] [Fintype X'] [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSingletonClass X'] (e : X ≃ᵐ X') {U : Ω → X} {P : Measure Ω}
    (hU : AEMeasurable U P) :
    bitEntropyRV (e ∘ U) P = bitEntropyRV U P := by
  rw [bitEntropyRV_def, bitEntropyRV_def, shannonEntropyRVReal_comp_equiv e hU]

/-- Deterministic post-processing cannot increase `bitEntropyRV`. -/
theorem bitEntropyRV_comp_le [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → X} (hU : AEMeasurable U P)
    {f : X → Y} (hf : Measurable f) :
    bitEntropyRV (f ∘ U) P ≤ bitEntropyRV U P := by
  rw [bitEntropyRV_def, bitEntropyRV_def]
  exact div_le_div_of_nonneg_right (shannonEntropyRVReal_comp_le hU hf)
    (Real.log_nonneg (by norm_num))

/-- Subadditivity $H_2(U, V) \le H_2(U) + H_2(V)$ of base-2 joint entropy. -/
theorem bitEntropyRV_prod_le_add [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    bitEntropyRV (fun ω ↦ (U ω, V ω)) P ≤ bitEntropyRV U P + bitEntropyRV V P := by
  rw [bitEntropyRV_def, bitEntropyRV_def, bitEntropyRV_def, ← add_div]
  exact div_le_div_of_nonneg_right (shannonEntropyRVReal_prod_le_add hU hV)
    (Real.log_nonneg (by norm_num))

/-- Base-2 conditional Shannon entropy $H_2(U \mid V) = H_{P,\mathbb{R}}(U \mid V) / \log 2$. -/
def bitCondEntropyRV [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condEntropyRVReal U V P / Real.log 2

/-- Definitional unfolding of `bitCondEntropyRV`. -/
lemma bitCondEntropyRV_def [Fintype X] [Fintype Y] [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    bitCondEntropyRV U V P = condEntropyRVReal U V P / Real.log 2 := by
  rw [bitCondEntropyRV]

/-- Base-2 conditional Shannon entropy is nonnegative under a probability measure. -/
theorem bitCondEntropyRV_nonneg [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ bitCondEntropyRV U V P :=
  div_nonneg (condEntropyRVReal_nonneg U V P) (Real.log_nonneg (by norm_num))

/-- Base-2 conditional entropy of a deterministic function of `V` given `V` vanishes. -/
@[simp] theorem bitCondEntropyRV_comp_self [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {g : Y → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hg : Measurable g) (hV : AEMeasurable V P) :
    bitCondEntropyRV (g ∘ V) V P = 0 := by
  simp [bitCondEntropyRV_def, condEntropyRVReal_comp_self hg hV]

/-- Base-2 conditional entropy of a constant given `V` vanishes. -/
@[simp] theorem bitCondEntropyRV_const_left [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (c : X) {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] (hV : AEMeasurable V P) :
    bitCondEntropyRV (fun _ : Ω ↦ c) V P = 0 := by
  simp [bitCondEntropyRV_def, condEntropyRVReal_const_left c hV]

/-- Conditioning on a constant leaves `bitEntropyRV` unchanged. -/
@[simp] theorem bitCondEntropyRV_const_right [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} (c : Y) {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) :
    bitCondEntropyRV U (fun _ : Ω ↦ c) P = bitEntropyRV U P := by
  simp [bitCondEntropyRV_def, bitEntropyRV_def, condEntropyRVReal_const_right c hU]

/-- Binary chain rule $H_2(U, V) = H_2(V) + H_2(U \mid V)$. -/
theorem bitEntropyRV_prod_eq_right [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    bitEntropyRV (fun ω ↦ (U ω, V ω)) P = bitEntropyRV V P + bitCondEntropyRV U V P := by
  rw [bitEntropyRV_def, bitEntropyRV_def, bitCondEntropyRV_def, ← add_div,
    shannonEntropyRVReal_prod_eq_right hU hV]

/-- Binary chain rule $H_2(U, V) = H_2(U) + H_2(V \mid U)$. -/
theorem bitEntropyRV_prod_eq_left [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    bitEntropyRV (fun ω ↦ (U ω, V ω)) P = bitEntropyRV U P + bitCondEntropyRV V U P := by
  rw [bitEntropyRV_def, bitEntropyRV_def, bitCondEntropyRV_def, ← add_div,
    shannonEntropyRVReal_prod_eq_left hU hV]

/-- Conditioning reduces base-2 entropy: $H_2(U \mid V) \le H_2(U)$. -/
theorem bitCondEntropyRV_le_bitEntropyRV [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    bitCondEntropyRV U V P ≤ bitEntropyRV U P := by
  rw [bitCondEntropyRV_def, bitEntropyRV_def]
  exact div_le_div_of_nonneg_right (condEntropyRVReal_le_shannonEntropyRVReal hU hV)
    (Real.log_nonneg (by norm_num))

/-- Adding a conditioning variable reduces base-2 conditional entropy:
$H_2(U \mid (V, W)) \le H_2(U \mid W)$. -/
theorem bitCondEntropyRV_prod_right_le [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    bitCondEntropyRV U (fun ω ↦ (V ω, W ω)) P ≤ bitCondEntropyRV U W P := by
  rw [bitCondEntropyRV_def, bitCondEntropyRV_def]
  exact div_le_div_of_nonneg_right (condEntropyRVReal_prod_right_le hU hV hW)
    (Real.log_nonneg (by norm_num))

/-- Conditional data-processing inequality: $H_2(U \mid V) \le H_2(U \mid h \circ V)$. -/
theorem bitCondEntropyRV_le_comp_right [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {h : Y → Z} (hh : Measurable h) :
    bitCondEntropyRV U V P ≤ bitCondEntropyRV U (h ∘ V) P := by
  rw [bitCondEntropyRV_def, bitCondEntropyRV_def]
  exact div_le_div_of_nonneg_right (condEntropyRVReal_le_comp_right hU hV hh)
    (Real.log_nonneg (by norm_num))

/-- Base-2 mutual information $I_2(U \wedge V) = (I_P(U; V))_{\mathbb{R}} / \log 2$. -/
def bitMutualInfoRV [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  (mutualInfoRV U V P).toReal / Real.log 2

/-- Definitional unfolding of `bitMutualInfoRV`. -/
lemma bitMutualInfoRV_def [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    bitMutualInfoRV U V P = (mutualInfoRV U V P).toReal / Real.log 2 := by
  rw [bitMutualInfoRV]

/-- Base-2 mutual information is nonnegative. -/
theorem bitMutualInfoRV_nonneg [MeasurableSpace X] [MeasurableSpace Y]
    (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    0 ≤ bitMutualInfoRV U V P := by
  rw [bitMutualInfoRV_def]
  exact div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))

/-- Base-2 mutual information is symmetric in its two random-variable arguments. -/
theorem bitMutualInfoRV_comm [MeasurableSpace X] [MeasurableSpace Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    bitMutualInfoRV U V P = bitMutualInfoRV V U P := by
  rw [bitMutualInfoRV_def, bitMutualInfoRV_def, mutualInfoRV_comm hU hV]

/-- Base-2 mutual information of a constant random variable vanishes on any measurable space. -/
@[simp] theorem bitMutualInfoRV_const_left [MeasurableSpace X] [MeasurableSpace Y]
    (c : X) {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P] (hV : AEMeasurable V P) :
    bitMutualInfoRV (fun _ : Ω ↦ c) V P = 0 := by
  rw [bitMutualInfoRV_def, (mutualInfoRV_eq_zero_iff_indepFun measurable_const.aemeasurable
    hV).mpr (indepFun_const_left c V), ENNReal.toReal_zero, zero_div]

/-- Base-2 mutual information on finite discrete spaces vanishes iff `U` and `V` are independent. -/
theorem bitMutualInfoRV_eq_zero_iff_indepFun [Finite X] [Finite Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    bitMutualInfoRV U V P = 0 ↔ U ⟂ᵢ[P] V := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [bitMutualInfoRV_def, div_eq_zero_iff, or_iff_left hlog2, ENNReal.toReal_eq_zero_iff,
    or_iff_left (mutualInfoRV_ne_top_of_fintype U V P), mutualInfoRV_eq_zero_iff_indepFun hU hV]

/-- Two-sided data processing inequality for `bitMutualInfoRV` on finite discrete spaces. -/
theorem bitMutualInfoRV_comp_le [Finite X] [Finite Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace X'] [MeasurableSpace Y'] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {f : X → X'} {g : Y → Y'} (hf : Measurable f) (hg : Measurable g) :
    bitMutualInfoRV (f ∘ U) (g ∘ V) P ≤ bitMutualInfoRV U V P := by
  rw [bitMutualInfoRV_def, bitMutualInfoRV_def]
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (mutualInfoRV_ne_top_of_fintype U V P)
      (mutualInfoRV_comp_le hU hV hf hg))
    (Real.log_nonneg (by norm_num))

/-- Joint-entropy decomposition $I_2(U \wedge V) = H_2(U) + H_2(V) - H_2(U, V)$. -/
theorem bitMutualInfoRV_eq_add_sub_joint [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    bitMutualInfoRV U V P =
      bitEntropyRV U P + bitEntropyRV V P - bitEntropyRV (fun ω ↦ (U ω, V ω)) P := by
  rw [bitMutualInfoRV_def, bitEntropyRV_def, bitEntropyRV_def, bitEntropyRV_def, ← add_div,
    ← sub_div, toReal_mutualInfoRV_eq_add_sub_joint hU hV]

/-- Entropy-reduction identity $I_2(U \wedge V) = H_2(U) - H_2(U \mid V)$. -/
theorem bitMutualInfoRV_eq_sub_condEntropy [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    bitMutualInfoRV U V P = bitEntropyRV U P - bitCondEntropyRV U V P := by
  rw [bitMutualInfoRV_def, bitEntropyRV_def, bitCondEntropyRV_def, ← sub_div,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV]

/-- Base-2 conditional mutual information
$I_2(U \wedge V \mid W) = I_{P,\mathbb{R}}(U; V \mid W) / \log 2$. -/
def bitCondMutualInfoRV [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal U V W P / Real.log 2

/-- Definitional unfolding of `bitCondMutualInfoRV`. -/
lemma bitCondMutualInfoRV_def [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (U : Ω → X) (V : Ω → Y) (W : Ω → Z) (P : Measure Ω) :
    bitCondMutualInfoRV U V W P = condMutualInfoRVReal U V W P / Real.log 2 := by
  rw [bitCondMutualInfoRV]

/-- Base-2 conditional mutual information is nonnegative under a probability measure. -/
theorem bitCondMutualInfoRV_nonneg [Fintype X] [Fintype Y] [Fintype Z] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    0 ≤ bitCondMutualInfoRV U V W P := by
  rw [bitCondMutualInfoRV_def]
  exact div_nonneg (condMutualInfoRVReal_nonneg hU hV hW) (Real.log_nonneg (by norm_num))

/-- Chain-rule inequality $I_2(U \wedge (V, W)) \le I_2(U \wedge V) + I_2((U, V) \wedge W)$
used in the secrecy analysis of tree-structured source models. -/
theorem bitMutualInfoRV_prod_right_le_add [Finite X] [Finite Y] [Finite Z] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) :
    bitMutualInfoRV U (fun ω ↦ (V ω, W ω)) P ≤
      bitMutualInfoRV U V P + bitMutualInfoRV (fun ω ↦ (U ω, V ω)) W P := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  have _ : Fintype Y := Fintype.ofFinite Y
  have _ : Fintype Z := Fintype.ofFinite Z
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hswap : condEntropyRVReal U (fun ω ↦ (W ω, V ω)) P =
      condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P := by
    change condEntropyRVReal U (⇑MeasurableEquiv.prodComm ∘ fun ω ↦ (V ω, W ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hU (hV.prodMk hW)
  have h1 : bitMutualInfoRV U (fun ω ↦ (V ω, W ω)) P =
      bitMutualInfoRV U V P + bitCondMutualInfoRV U W V P := by
    rw [bitMutualInfoRV_eq_sub_condEntropy hU (hV.prodMk hW),
      bitMutualInfoRV_eq_sub_condEntropy hU hV, bitCondMutualInfoRV_def,
      condMutualInfoRVReal_eq_cond_sub hU hW hV, bitCondEntropyRV_def, bitCondEntropyRV_def,
      hswap]
    ring
  have h2 : bitCondMutualInfoRV U W V P ≤ bitMutualInfoRV (fun ω ↦ (U ω, V ω)) W P := by
    rw [bitCondMutualInfoRV_def, condMutualInfoRVReal_comm hU hW hV,
      condMutualInfoRVReal_eq_cond_sub hW hU hV,
      bitMutualInfoRV_comm (hU.prodMk hV) hW,
      bitMutualInfoRV_eq_sub_condEntropy hW (hU.prodMk hV),
      bitCondEntropyRV_def, bitEntropyRV_def, ← sub_div]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (condEntropyRVReal_le_shannonEntropyRVReal hW hV) _) hlog2
  exact h1.le.trans (add_le_add_right h2 _)

end BaseTwoRV

/-! ### i.i.d. $n$-repetition source carrier and discrete measurable-space helpers -/

section SourceCarrier

/-- The $n$-fold i.i.d. product probability mass function $P^n$ on `Fin n → ∀ i, X i`. -/
def iidSourceLaw {d : ℕ} {X : Fin d → Type*} (P : PMF (∀ i, X i)) (n : ℕ) :
    PMF (Fin n → ∀ i, X i) :=
  PMF.pi fun _ ↦ P

/-- Definitional unfolding of `iidSourceLaw`. -/
lemma iidSourceLaw_def {d : ℕ} {X : Fin d → Type*} (P : PMF (∀ i, X i)) (n : ℕ) :
    iidSourceLaw P n = PMF.pi fun _ ↦ P := by
  rw [iidSourceLaw]

/-- Pointwise evaluation of `iidSourceLaw P n` at a block trajectory `ω`. -/
@[simp] theorem iidSourceLaw_apply {d : ℕ} {X : Fin d → Type*} (P : PMF (∀ i, X i)) (n : ℕ)
    (ω : Fin n → ∀ i, X i) :
    iidSourceLaw P n ω = ∏ t : Fin n, P (ω t) := by
  rw [iidSourceLaw_def, PMF.pi_apply]

/-- Base-2 Shannon entropy of `iidSourceLaw P n` equals $n H_2(P)$. -/
@[simp] theorem pmfBitEntropy_iidSourceLaw {d : ℕ} {X : Fin d → Type*} [∀ i, Fintype (X i)]
    (P : PMF (∀ i, X i)) (n : ℕ) :
    pmfBitEntropy (iidSourceLaw P n) = n * pmfBitEntropy P := by
  rw [iidSourceLaw_def, pmfBitEntropy_pi_const]

/-- Single-time marginal `map (Function.eval t)` of `iidSourceLaw P n` equals `P`. -/
@[simp] theorem map_eval_iidSourceLaw {d : ℕ} {X : Fin d → Type*} (P : PMF (∀ i, X i))
    {n : ℕ} (t : Fin n) :
    (iidSourceLaw P n).map (Function.eval t) = P := by
  classical
  ext x
  rw [PMF.map_apply]
  let eqv : ((∀ i, X i) × ∀ s : {s : Fin n // s ≠ t}, ∀ i, X i) ≃ (Fin n → ∀ i, X i) :=
    (Equiv.piSplitAt t (fun _ : Fin n ↦ ∀ i, X i)).symm
  rw [← eqv.tsum_eq, tsum_prod']
  trans ∑' (y : ∀ i, X i) (g : ∀ s : {s : Fin n // s ≠ t}, ∀ i, X i),
      if x = y then P y * (PMF.pi fun _ : {s : Fin n // s ≠ t} ↦ P) g else 0
  · refine tsum_congr fun y ↦ tsum_congr fun g ↦ ?_
    have ht : Function.eval t (eqv (y, g)) = y := by simp [eqv]
    rw [ht]
    split_ifs with hxy
    · rw [iidSourceLaw_apply, PMF.pi_apply]
      have hsplit : (∏ s : Fin n, P (eqv (y, g) s)) =
          P (eqv (y, g) t) * ∏ s ∈ Finset.univ.erase t, P (eqv (y, g) s) :=
        (Finset.mul_prod_erase Finset.univ (fun s ↦ P (eqv (y, g) s)) (Finset.mem_univ t)).symm
      rw [hsplit, show eqv (y, g) t = y from ht]; congr 1
      rw [← Finset.prod_coe_sort (Finset.univ.erase t)]
      let esub : ↥(Finset.univ.erase t) ≃ {s : Fin n // s ≠ t} :=
        { toFun := fun s ↦ ⟨s.1, (Finset.mem_erase.mp s.2).1⟩
          invFun := fun s ↦ ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [← esub.symm.prod_comp]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      simp [eqv, esub, s.2]
    · rfl
  · rw [tsum_eq_single x (fun y hy ↦ by simp [Ne.symm hy])]
    rw [tsum_congr fun _ ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    rw [ENNReal.tsum_mul_left, (PMF.pi fun _ : {s : Fin n // s ≠ t} ↦ P).tsum_coe, mul_one]

/-- Terminal `i`'s length-`n` observation sequence $\mathbf{X}_i = (X_{i,1}, \dots, X_{i,n})$
extracted from a joint sample trajectory $\omega : \mathrm{Fin}\,n \to \forall j, X_j$. -/
def termObs {d n : ℕ} {X : Fin d → Type*} (i : Fin d) (ω : Fin n → ∀ j, X j) : Fin n → X i :=
  fun t ↦ ω t i

/-- Definitional unfolding of `termObs`. -/
lemma termObs_def {d n : ℕ} {X : Fin d → Type*} (i : Fin d) :
    termObs (n := n) (X := X) i = fun ω t ↦ ω t i := by
  ext ω t
  rw [termObs]

/-- Pointwise evaluation of `termObs`. -/
@[simp] theorem termObs_apply {d n : ℕ} {X : Fin d → Type*} (i : Fin d)
    (ω : Fin n → ∀ j, X j) (t : Fin n) :
    termObs i ω t = ω t i := by
  rw [termObs]

/-- Measurability of `termObs i` when each alphabet `X j` is a measurable space. -/
theorem measurable_termObs {d n : ℕ} {X : Fin d → Type*} [∀ j, MeasurableSpace (X j)]
    (i : Fin d) :
    Measurable (termObs (n := n) (X := X) i) :=
  Measurable.of_eval fun t ↦ (measurable_pi_apply i).comp (measurable_pi_apply t)

/-- Discrete (`⊤`) measurable space on an arbitrary type `α`, avoiding global instance pollution. -/
@[reducible] def discreteMeasurableSpace (α : Type*) : MeasurableSpace α := ⊤

/-- Definitional unfolding of `discreteMeasurableSpace`. -/
lemma discreteMeasurableSpace_def (α : Type*) :
    discreteMeasurableSpace α = (⊤ : MeasurableSpace α) := by
  rw [discreteMeasurableSpace]

/-- Every set is measurable under `discreteMeasurableSpace α`. -/
theorem discreteMeasurableSpace_discrete (α : Type*) :
    @DiscreteMeasurableSpace α (discreteMeasurableSpace α) :=
  @DiscreteMeasurableSpace.mk α (discreteMeasurableSpace α) fun _ ↦ trivial

/-- Every singleton is measurable under `discreteMeasurableSpace α`. -/
theorem discreteMeasurableSpace_singleton (α : Type*) :
    @MeasurableSingletonClass α (discreteMeasurableSpace α) :=
  @MeasurableSingletonClass.mk α (discreteMeasurableSpace α) fun _ ↦ trivial

end SourceCarrier

/-! ### Definition 1: $\varepsilon$-secret keys, $\varepsilon$-private keys, and capacities -/

section DefinitionOne

/-- The three conditions defining an $\varepsilon$-secret key ($\varepsilon$-SK)
$K_{\mathcal{S}}$ with local terminal keys $(K_i)_{i \in \mathrm{Fin}\,d}$ and public
communication $\mathbf{F}$:
1. Common randomness: $\Pr\{K_i = K_{\mathcal{S}},\, \forall i\} \ge 1 - \varepsilon$;
2. Secrecy: $\frac{1}{n} I_2(K_{\mathcal{S}} \wedge \mathbf{F}) \le \varepsilon$;
3. Uniformity:
   $\frac{1}{n} H_2(K_{\mathcal{S}}) \ge \frac{1}{n} \log_2 |\mathcal{K}| - \varepsilon$. -/
def IsEpsSecretKey {Ω φ κ : Type*} {d : ℕ} [MeasurableSpace Ω]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSpace φ]
    (P : Measure Ω) (n : ℕ) (K : ∀ _ : Fin d, Ω → κ) (KS : Ω → κ) (F : Ω → φ) (ε : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 1 ≤ n ∧
    Measurable KS ∧ Measurable F ∧ (∀ i : Fin d, Measurable (K i)) ∧
    1 - ε ≤ P.real {ω | ∀ i : Fin d, K i ω = KS ω} ∧
    (1 / (n : ℝ)) * bitMutualInfoRV KS F P ≤ ε ∧
    (1 / (n : ℝ)) * Real.logb 2 (Fintype.card κ) - ε ≤ (1 / (n : ℝ)) * bitEntropyRV KS P

/-- Definitional unfolding of `IsEpsSecretKey`. -/
lemma isEpsSecretKey_def {Ω φ κ : Type*} {d : ℕ} [MeasurableSpace Ω]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSpace φ]
    (P : Measure Ω) (n : ℕ) (K : ∀ _ : Fin d, Ω → κ) (KS : Ω → κ) (F : Ω → φ) (ε : ℝ) :
    IsEpsSecretKey P n K KS F ε =
      (IsProbabilityMeasure P ∧ 1 ≤ n ∧
        Measurable KS ∧ Measurable F ∧ (∀ i : Fin d, Measurable (K i)) ∧
        1 - ε ≤ P.real {ω | ∀ i : Fin d, K i ω = KS ω} ∧
        (1 / (n : ℝ)) * bitMutualInfoRV KS F P ≤ ε ∧
        (1 / (n : ℝ)) * Real.logb 2 (Fintype.card κ) - ε ≤
          (1 / (n : ℝ)) * bitEntropyRV KS P) := by
  rw [IsEpsSecretKey]

/-- Characterization of `IsEpsSecretKey`. -/
@[simp] theorem isEpsSecretKey_iff {Ω φ κ : Type*} {d : ℕ} [MeasurableSpace Ω]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSpace φ]
    (P : Measure Ω) (n : ℕ) (K : ∀ _ : Fin d, Ω → κ) (KS : Ω → κ) (F : Ω → φ) (ε : ℝ) :
    IsEpsSecretKey P n K KS F ε ↔
      IsProbabilityMeasure P ∧ 1 ≤ n ∧
        Measurable KS ∧ Measurable F ∧ (∀ i : Fin d, Measurable (K i)) ∧
        1 - ε ≤ P.real {ω | ∀ i : Fin d, K i ω = KS ω} ∧
        (1 / (n : ℝ)) * bitMutualInfoRV KS F P ≤ ε ∧
        (1 / (n : ℝ)) * Real.logb 2 (Fintype.card κ) - ε ≤
          (1 / (n : ℝ)) * bitEntropyRV KS P := by
  rw [isEpsSecretKey_def]

/-- The three conditions defining an $\varepsilon$-private key ($\varepsilon$-PK)
$K_{\mathcal{P}}(A)$ for terminal subset $A \subseteq \mathrm{Fin}\,d$, private from $A^c$ and
public communication $\mathbf{F}$:
1. Common randomness on $A$:
   $\Pr\{K_i = K_{\mathcal{P}}(A),\, \forall i \in A\} \ge 1 - \varepsilon$;
2. Secrecy from $(\mathbf{X}_{A^c}, \mathbf{F})$:
   $\frac{1}{n} I_2(K_{\mathcal{P}}(A) \wedge (\mathbf{X}_{A^c}, \mathbf{F})) \le \varepsilon$;
3. Uniformity:
   $\frac{1}{n} H_2(K_{\mathcal{P}}(A)) \ge \frac{1}{n} \log_2 |\mathcal{K}| - \varepsilon$. -/
def IsEpsPrivateKey {Ω φ κ : Type*} {d : ℕ} {χ : Fin d → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (χ i)]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSpace φ]
    (P : Measure Ω) (n : ℕ) (A : Set (Fin d))
    (X : ∀ i : Fin d, Ω → (Fin n → χ i))
    (K : ∀ _ : Fin d, Ω → κ) (KP : Ω → κ) (F : Ω → φ) (ε : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 1 ≤ n ∧
    Measurable KP ∧ Measurable F ∧ (∀ i : Fin d, Measurable (X i)) ∧
    (∀ i : Fin d, Measurable (K i)) ∧
    1 - ε ≤ P.real {ω | ∀ i ∈ A, K i ω = KP ω} ∧
    (1 / (n : ℝ)) *
      bitMutualInfoRV KP (fun ω ↦ (fun j : {j : Fin d // j ∉ A} ↦ X j.1 ω, F ω)) P ≤ ε ∧
    (1 / (n : ℝ)) * Real.logb 2 (Fintype.card κ) - ε ≤ (1 / (n : ℝ)) * bitEntropyRV KP P

/-- Definitional unfolding of `IsEpsPrivateKey`. -/
lemma isEpsPrivateKey_def {Ω φ κ : Type*} {d : ℕ} {χ : Fin d → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (χ i)]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSpace φ]
    (P : Measure Ω) (n : ℕ) (A : Set (Fin d))
    (X : ∀ i : Fin d, Ω → (Fin n → χ i))
    (K : ∀ _ : Fin d, Ω → κ) (KP : Ω → κ) (F : Ω → φ) (ε : ℝ) :
    IsEpsPrivateKey P n A X K KP F ε =
      (IsProbabilityMeasure P ∧ 1 ≤ n ∧
        Measurable KP ∧ Measurable F ∧ (∀ i : Fin d, Measurable (X i)) ∧
        (∀ i : Fin d, Measurable (K i)) ∧
        1 - ε ≤ P.real {ω | ∀ i ∈ A, K i ω = KP ω} ∧
        (1 / (n : ℝ)) *
          bitMutualInfoRV KP (fun ω ↦ (fun j : {j : Fin d // j ∉ A} ↦ X j.1 ω, F ω)) P ≤ ε ∧
        (1 / (n : ℝ)) * Real.logb 2 (Fintype.card κ) - ε ≤
          (1 / (n : ℝ)) * bitEntropyRV KP P) := by
  rw [IsEpsPrivateKey]

/-- Characterization of `IsEpsPrivateKey`. -/
@[simp] theorem isEpsPrivateKey_iff {Ω φ κ : Type*} {d : ℕ} {χ : Fin d → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (χ i)]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSpace φ]
    (P : Measure Ω) (n : ℕ) (A : Set (Fin d))
    (X : ∀ i : Fin d, Ω → (Fin n → χ i))
    (K : ∀ _ : Fin d, Ω → κ) (KP : Ω → κ) (F : Ω → φ) (ε : ℝ) :
    IsEpsPrivateKey P n A X K KP F ε ↔
      IsProbabilityMeasure P ∧ 1 ≤ n ∧
        Measurable KP ∧ Measurable F ∧ (∀ i : Fin d, Measurable (X i)) ∧
        (∀ i : Fin d, Measurable (K i)) ∧
        1 - ε ≤ P.real {ω | ∀ i ∈ A, K i ω = KP ω} ∧
        (1 / (n : ℝ)) *
          bitMutualInfoRV KP (fun ω ↦ (fun j : {j : Fin d // j ∉ A} ↦ X j.1 ω, F ω)) P ≤ ε ∧
        (1 / (n : ℝ)) * Real.logb 2 (Fintype.card κ) - ε ≤
          (1 / (n : ℝ)) * bitEntropyRV KP P := by
  rw [isEpsPrivateKey_def]

/-- An `r`-round interactive public communication transcript `F` generated by `d` terminals with
observations `X` and private local randomness `U`: at each round `t`, terminal `i`'s broadcast is
a function of `(X i ω, U i ω)` and all messages from earlier rounds `s < t`. -/
def IsInteractiveTranscript {Ω : Type*} {d n r : ℕ} {χ ρ : Fin d → Type*}
    {Φ : Fin r → Fin d → Type*}
    (X : ∀ i : Fin d, Ω → (Fin n → χ i)) (U : ∀ i : Fin d, Ω → ρ i)
    (F : Ω → ∀ (t : Fin r) (i : Fin d), Φ t i) : Prop :=
  ∃ enc : ∀ (t : Fin r) (i : Fin d),
    (Fin n → χ i) × ρ i × (∀ (s : Fin t.val) (j : Fin d), Φ ⟨s.val, s.isLt.trans t.isLt⟩ j) →
      Φ t i,
    ∀ (ω : Ω) (t : Fin r) (i : Fin d),
      F ω t i = enc t i (X i ω, U i ω, fun s j ↦ F ω ⟨s.val, s.isLt.trans t.isLt⟩ j)

/-- Definitional unfolding of `IsInteractiveTranscript`. -/
lemma isInteractiveTranscript_def {Ω : Type*} {d n r : ℕ} {χ ρ : Fin d → Type*}
    {Φ : Fin r → Fin d → Type*}
    (X : ∀ i : Fin d, Ω → (Fin n → χ i)) (U : ∀ i : Fin d, Ω → ρ i)
    (F : Ω → ∀ (t : Fin r) (i : Fin d), Φ t i) :
    IsInteractiveTranscript X U F =
      (∃ enc : ∀ (t : Fin r) (i : Fin d),
        (Fin n → χ i) × ρ i ×
          (∀ (s : Fin t.val) (j : Fin d), Φ ⟨s.val, s.isLt.trans t.isLt⟩ j) → Φ t i,
        ∀ (ω : Ω) (t : Fin r) (i : Fin d),
          F ω t i = enc t i (X i ω, U i ω, fun s j ↦ F ω ⟨s.val, s.isLt.trans t.isLt⟩ j)) := by
  rw [IsInteractiveTranscript]

/-- Characterization of `IsInteractiveTranscript`. -/
@[simp] theorem isInteractiveTranscript_iff {Ω : Type*} {d n r : ℕ} {χ ρ : Fin d → Type*}
    {Φ : Fin r → Fin d → Type*}
    (X : ∀ i : Fin d, Ω → (Fin n → χ i)) (U : ∀ i : Fin d, Ω → ρ i)
    (F : Ω → ∀ (t : Fin r) (i : Fin d), Φ t i) :
    IsInteractiveTranscript X U F ↔
      ∃ enc : ∀ (t : Fin r) (i : Fin d),
        (Fin n → χ i) × ρ i ×
          (∀ (s : Fin t.val) (j : Fin d), Φ ⟨s.val, s.isLt.trans t.isLt⟩ j) → Φ t i,
        ∀ (ω : Ω) (t : Fin r) (i : Fin d),
          F ω t i = enc t i (X i ω, U i ω, fun s j ↦ F ω ⟨s.val, s.isLt.trans t.isLt⟩ j) := by
  rw [isInteractiveTranscript_def]

universe u in
/-- Achievability of an $\varepsilon$-SK $K_{\mathcal{S}}$ at blocklength `n` from a DMMS with
single-letter law `P₀` via multi-round interactive public communication and independent local
private randomization at the terminals. -/
def IsRealizableEpsSK {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (n : ℕ) (ε : ℝ) {Ω κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [Fintype κ] [MeasurableSpace κ] (KS : Ω → κ) : Prop :=
  IsProbabilityMeasure P ∧ 1 ≤ n ∧
    ∃ (X : ∀ i : Fin d, Ω → (Fin n → χ i))
      (ρ : Fin d → Type u) (_ : ∀ i, Fintype (ρ i)) (_ : ∀ i, Nonempty (ρ i))
      (mρ : ∀ i, MeasurableSpace (ρ i)) (_ : ∀ i, @DiscreteMeasurableSpace (ρ i) (mρ i))
      (U : ∀ i : Fin d, Ω → ρ i)
      (r : ℕ) (Φ : Fin r → Fin d → Type u) (_ : ∀ t i, Fintype (Φ t i))
      (mΦ : ∀ t i, MeasurableSpace (Φ t i)) (_ : ∀ t i, @DiscreteMeasurableSpace (Φ t i) (mΦ t i))
      (F : Ω → ∀ (t : Fin r) (i : Fin d), Φ t i)
      (dec : ∀ i : Fin d, (Fin n → χ i) × ρ i × (∀ (t : Fin r) (j : Fin d), Φ t j) → κ),
      Measurable (fun ω t i ↦ X i ω t) ∧
        (∀ i : Fin d, @Measurable Ω (ρ i) _ (mρ i) (U i)) ∧
        Measurable F ∧
        P.map (fun ω t i ↦ X i ω t) = (iidSourceLaw P₀ n).toMeasure ∧
        @iIndepFun Ω (Option (Fin d)) _ (Option.rec (Fin n → ∀ i, χ i) ρ)
          (Option.rec (inferInstance : MeasurableSpace (Fin n → ∀ i, χ i)) mρ)
          (@Option.rec (Fin d) (fun k ↦ Ω → Option.rec (Fin n → ∀ i, χ i) ρ k)
            (fun ω t i ↦ X i ω t) U) P ∧
        IsInteractiveTranscript X U F ∧
        Measurable KS ∧
        IsEpsSecretKey P n (fun i ω ↦ dec i (X i ω, U i ω, F ω)) KS F ε

universe u in
/-- Definitional unfolding of `IsRealizableEpsSK`. -/
lemma isRealizableEpsSK_def {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (n : ℕ) (ε : ℝ) {Ω κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [Fintype κ] [MeasurableSpace κ] (KS : Ω → κ) :
    IsRealizableEpsSK P₀ n ε P KS =
      (IsProbabilityMeasure P ∧ 1 ≤ n ∧
        ∃ (X : ∀ i : Fin d, Ω → (Fin n → χ i))
          (ρ : Fin d → Type u) (_ : ∀ i, Fintype (ρ i)) (_ : ∀ i, Nonempty (ρ i))
          (mρ : ∀ i, MeasurableSpace (ρ i)) (_ : ∀ i, @DiscreteMeasurableSpace (ρ i) (mρ i))
          (U : ∀ i : Fin d, Ω → ρ i)
          (r : ℕ) (Φ : Fin r → Fin d → Type u) (_ : ∀ t i, Fintype (Φ t i))
          (mΦ : ∀ t i, MeasurableSpace (Φ t i))
          (_ : ∀ t i, @DiscreteMeasurableSpace (Φ t i) (mΦ t i))
          (F : Ω → ∀ (t : Fin r) (i : Fin d), Φ t i)
          (dec : ∀ i : Fin d, (Fin n → χ i) × ρ i × (∀ (t : Fin r) (j : Fin d), Φ t j) → κ),
          Measurable (fun ω t i ↦ X i ω t) ∧
            (∀ i : Fin d, @Measurable Ω (ρ i) _ (mρ i) (U i)) ∧
            Measurable F ∧
            P.map (fun ω t i ↦ X i ω t) = (iidSourceLaw P₀ n).toMeasure ∧
            @iIndepFun Ω (Option (Fin d)) _ (Option.rec (Fin n → ∀ i, χ i) ρ)
              (Option.rec (inferInstance : MeasurableSpace (Fin n → ∀ i, χ i)) mρ)
              (@Option.rec (Fin d) (fun k ↦ Ω → Option.rec (Fin n → ∀ i, χ i) ρ k)
                (fun ω t i ↦ X i ω t) U) P ∧
            IsInteractiveTranscript X U F ∧
            Measurable KS ∧
            IsEpsSecretKey P n (fun i ω ↦ dec i (X i ω, U i ω, F ω)) KS F ε) := by
  rw [IsRealizableEpsSK]

universe u in
/-- Achievability of an $\varepsilon$-PK $K_{\mathcal{P}}(A)$ for terminal subset `A` at
blocklength `n` from a DMMS with single-letter law `P₀`. -/
def IsRealizableEpsPK {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (n : ℕ) (A : Set (Fin d)) (ε : ℝ) {Ω κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [Fintype κ] [MeasurableSpace κ] (KP : Ω → κ) : Prop :=
  IsProbabilityMeasure P ∧ 1 ≤ n ∧
    ∃ (X : ∀ i : Fin d, Ω → (Fin n → χ i))
      (ρ : Fin d → Type u) (_ : ∀ i, Fintype (ρ i)) (_ : ∀ i, Nonempty (ρ i))
      (mρ : ∀ i, MeasurableSpace (ρ i)) (_ : ∀ i, @DiscreteMeasurableSpace (ρ i) (mρ i))
      (U : ∀ i : Fin d, Ω → ρ i)
      (r : ℕ) (Φ : Fin r → Fin d → Type u) (_ : ∀ t i, Fintype (Φ t i))
      (mΦ : ∀ t i, MeasurableSpace (Φ t i)) (_ : ∀ t i, @DiscreteMeasurableSpace (Φ t i) (mΦ t i))
      (F : Ω → ∀ (t : Fin r) (i : Fin d), Φ t i)
      (dec : ∀ i : Fin d, (Fin n → χ i) × ρ i × (∀ (t : Fin r) (j : Fin d), Φ t j) → κ),
      Measurable (fun ω t i ↦ X i ω t) ∧
        (∀ i : Fin d, @Measurable Ω (ρ i) _ (mρ i) (U i)) ∧
        Measurable F ∧
        P.map (fun ω t i ↦ X i ω t) = (iidSourceLaw P₀ n).toMeasure ∧
        @iIndepFun Ω (Option (Fin d)) _ (Option.rec (Fin n → ∀ i, χ i) ρ)
          (Option.rec (inferInstance : MeasurableSpace (Fin n → ∀ i, χ i)) mρ)
          (@Option.rec (Fin d) (fun k ↦ Ω → Option.rec (Fin n → ∀ i, χ i) ρ k)
            (fun ω t i ↦ X i ω t) U) P ∧
        IsInteractiveTranscript X U F ∧
        Measurable KP ∧
        IsEpsPrivateKey P n A X (fun i ω ↦ dec i (X i ω, U i ω, F ω)) KP F ε

universe u in
/-- Definitional unfolding of `IsRealizableEpsPK`. -/
lemma isRealizableEpsPK_def {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (n : ℕ) (A : Set (Fin d)) (ε : ℝ) {Ω κ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [Fintype κ] [MeasurableSpace κ] (KP : Ω → κ) :
    IsRealizableEpsPK P₀ n A ε P KP =
      (IsProbabilityMeasure P ∧ 1 ≤ n ∧
        ∃ (X : ∀ i : Fin d, Ω → (Fin n → χ i))
          (ρ : Fin d → Type u) (_ : ∀ i, Fintype (ρ i)) (_ : ∀ i, Nonempty (ρ i))
          (mρ : ∀ i, MeasurableSpace (ρ i)) (_ : ∀ i, @DiscreteMeasurableSpace (ρ i) (mρ i))
          (U : ∀ i : Fin d, Ω → ρ i)
          (r : ℕ) (Φ : Fin r → Fin d → Type u) (_ : ∀ t i, Fintype (Φ t i))
          (mΦ : ∀ t i, MeasurableSpace (Φ t i))
          (_ : ∀ t i, @DiscreteMeasurableSpace (Φ t i) (mΦ t i))
          (F : Ω → ∀ (t : Fin r) (i : Fin d), Φ t i)
          (dec : ∀ i : Fin d, (Fin n → χ i) × ρ i × (∀ (t : Fin r) (j : Fin d), Φ t j) → κ),
          Measurable (fun ω t i ↦ X i ω t) ∧
            (∀ i : Fin d, @Measurable Ω (ρ i) _ (mρ i) (U i)) ∧
            Measurable F ∧
            P.map (fun ω t i ↦ X i ω t) = (iidSourceLaw P₀ n).toMeasure ∧
            @iIndepFun Ω (Option (Fin d)) _ (Option.rec (Fin n → ∀ i, χ i) ρ)
              (Option.rec (inferInstance : MeasurableSpace (Fin n → ∀ i, χ i)) mρ)
              (@Option.rec (Fin d) (fun k ↦ Ω → Option.rec (Fin n → ∀ i, χ i) ρ k)
                (fun ω t i ↦ X i ω t) U) P ∧
            IsInteractiveTranscript X U F ∧
            Measurable KP ∧
            IsEpsPrivateKey P n A X (fun i ω ↦ dec i (X i ω, U i ω, F ω)) KP F ε) := by
  rw [IsRealizableEpsPK]

universe u in
/-- **Definition 1 (Achievable SK rate)**: a nonnegative real number $R$ is an achievable SK rate
for `P₀` if there exist $\varepsilon_n$-SKs $K_{\mathcal{S}}^{(n)}$ with $\varepsilon_n \to 0$
and $\frac{1}{n} H_2(K_{\mathcal{S}}^{(n)}) \to R$. -/
def IsAchievableSKRate {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (R : ℝ) : Prop :=
  0 ≤ R ∧
    ∃ (ε : ℕ → ℝ)
      (Ω : ℕ → Type u) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, @Measure (Ω n) (mΩ n)) (_ : ∀ n, @IsProbabilityMeasure (Ω n) (mΩ n) (P n))
      (κ : ℕ → Type u) (_ : ∀ n, Fintype (κ n)) (_ : ∀ n, Nonempty (κ n))
      (mκ : ∀ n, MeasurableSpace (κ n)) (_ : ∀ n, @DiscreteMeasurableSpace (κ n) (mκ n))
      (KS : ∀ n, Ω n → κ n),
      (∀ᶠ n in atTop, @IsRealizableEpsSK d χ _ P₀ n (ε n) (Ω n) (κ n)
        (mΩ n) (P n) _ (mκ n) (KS n)) ∧
      Tendsto ε atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ @bitEntropyRV (Ω n) (κ n) (mΩ n) _ (mκ n) (KS n) (P n) / (n : ℝ))
        atTop (nhds R)

universe u in
/-- Definitional unfolding of `IsAchievableSKRate`. -/
lemma isAchievableSKRate_def {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (R : ℝ) :
    IsAchievableSKRate P₀ R =
      (0 ≤ R ∧
        ∃ (ε : ℕ → ℝ)
          (Ω : ℕ → Type u) (mΩ : ∀ n, MeasurableSpace (Ω n))
          (P : ∀ n, @Measure (Ω n) (mΩ n)) (_ : ∀ n, @IsProbabilityMeasure (Ω n) (mΩ n) (P n))
          (κ : ℕ → Type u) (_ : ∀ n, Fintype (κ n)) (_ : ∀ n, Nonempty (κ n))
          (mκ : ∀ n, MeasurableSpace (κ n)) (_ : ∀ n, @DiscreteMeasurableSpace (κ n) (mκ n))
          (KS : ∀ n, Ω n → κ n),
          (∀ᶠ n in atTop, @IsRealizableEpsSK d χ _ P₀ n (ε n) (Ω n) (κ n)
            (mΩ n) (P n) _ (mκ n) (KS n)) ∧
          Tendsto ε atTop (nhds 0) ∧
          Tendsto (fun n : ℕ ↦ @bitEntropyRV (Ω n) (κ n) (mΩ n) _ (mκ n) (KS n) (P n) / (n : ℝ))
            atTop (nhds R)) := by
  rw [IsAchievableSKRate]

universe u in
/-- **Definition 1 (Strongly achievable SK rate)**: an achievable SK rate for which $\varepsilon_n$
vanishes exponentially in $n$ ($\varepsilon_n \le 2^{-n\eta}$ for some $\eta > 0$). -/
def IsStronglyAchievableSKRate {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (R : ℝ) : Prop :=
  0 ≤ R ∧
    ∃ (ε : ℕ → ℝ) (η : ℝ)
      (Ω : ℕ → Type u) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, @Measure (Ω n) (mΩ n)) (_ : ∀ n, @IsProbabilityMeasure (Ω n) (mΩ n) (P n))
      (κ : ℕ → Type u) (_ : ∀ n, Fintype (κ n)) (_ : ∀ n, Nonempty (κ n))
      (mκ : ∀ n, MeasurableSpace (κ n)) (_ : ∀ n, @DiscreteMeasurableSpace (κ n) (mκ n))
      (KS : ∀ n, Ω n → κ n),
      0 < η ∧
      (∀ᶠ n in atTop, @IsRealizableEpsSK d χ _ P₀ n (ε n) (Ω n) (κ n)
        (mΩ n) (P n) _ (mκ n) (KS n)) ∧
      (∀ᶠ n in atTop, ε n ≤ (2 : ℝ) ^ (-(n : ℝ) * η)) ∧
      Tendsto ε atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ @bitEntropyRV (Ω n) (κ n) (mΩ n) _ (mκ n) (KS n) (P n) / (n : ℝ))
        atTop (nhds R)

universe u in
/-- Definitional unfolding of `IsStronglyAchievableSKRate`. -/
lemma isStronglyAchievableSKRate_def {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (R : ℝ) :
    IsStronglyAchievableSKRate P₀ R =
      (0 ≤ R ∧
        ∃ (ε : ℕ → ℝ) (η : ℝ)
          (Ω : ℕ → Type u) (mΩ : ∀ n, MeasurableSpace (Ω n))
          (P : ∀ n, @Measure (Ω n) (mΩ n)) (_ : ∀ n, @IsProbabilityMeasure (Ω n) (mΩ n) (P n))
          (κ : ℕ → Type u) (_ : ∀ n, Fintype (κ n)) (_ : ∀ n, Nonempty (κ n))
          (mκ : ∀ n, MeasurableSpace (κ n)) (_ : ∀ n, @DiscreteMeasurableSpace (κ n) (mκ n))
          (KS : ∀ n, Ω n → κ n),
          0 < η ∧
          (∀ᶠ n in atTop, @IsRealizableEpsSK d χ _ P₀ n (ε n) (Ω n) (κ n)
            (mΩ n) (P n) _ (mκ n) (KS n)) ∧
          (∀ᶠ n in atTop, ε n ≤ (2 : ℝ) ^ (-(n : ℝ) * η)) ∧
          Tendsto ε atTop (nhds 0) ∧
          Tendsto (fun n : ℕ ↦ @bitEntropyRV (Ω n) (κ n) (mΩ n) _ (mκ n) (KS n) (P n) / (n : ℝ))
            atTop (nhds R)) := by
  rw [IsStronglyAchievableSKRate]

universe u in
/-- **Definition 1 (SK capacity)**:
$C_{\mathcal{S}} = \sup \{R \mid R \text{ achievable SK rate}\}$. -/
def skCapacity {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) : ℝ :=
  sSup {R : ℝ | IsAchievableSKRate P₀ R}

universe u in
/-- Definitional unfolding of `skCapacity`. -/
lemma skCapacity_def {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) :
    skCapacity P₀ = sSup {R : ℝ | IsAchievableSKRate P₀ R} := by
  rw [skCapacity]

universe u in
/-- **Definition 1 (Strong SK capacity)**: largest strongly achievable SK rate. -/
def strongSKCapacity {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) : ℝ :=
  sSup {R : ℝ | IsStronglyAchievableSKRate P₀ R}

universe u in
/-- Definitional unfolding of `strongSKCapacity`. -/
lemma strongSKCapacity_def {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) :
    strongSKCapacity P₀ = sSup {R : ℝ | IsStronglyAchievableSKRate P₀ R} := by
  rw [strongSKCapacity]

universe u in
/-- **Definition 1 (Achievable PK rate)**: a nonnegative real number $R$ is an achievable PK rate
for terminal subset `A` under `P₀` if there exist $\varepsilon_n$-PKs $K_{\mathcal{P}}^{(n)}(A)$
with $\varepsilon_n \to 0$ and $\frac{1}{n} H_2(K_{\mathcal{P}}^{(n)}(A)) \to R$. -/
def IsAchievablePKRate {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (A : Set (Fin d)) (R : ℝ) : Prop :=
  0 ≤ R ∧
    ∃ (ε : ℕ → ℝ)
      (Ω : ℕ → Type u) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, @Measure (Ω n) (mΩ n)) (_ : ∀ n, @IsProbabilityMeasure (Ω n) (mΩ n) (P n))
      (κ : ℕ → Type u) (_ : ∀ n, Fintype (κ n)) (_ : ∀ n, Nonempty (κ n))
      (mκ : ∀ n, MeasurableSpace (κ n)) (_ : ∀ n, @DiscreteMeasurableSpace (κ n) (mκ n))
      (KP : ∀ n, Ω n → κ n),
      (∀ᶠ n in atTop, @IsRealizableEpsPK d χ _ P₀ n A (ε n) (Ω n) (κ n)
        (mΩ n) (P n) _ (mκ n) (KP n)) ∧
      Tendsto ε atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ @bitEntropyRV (Ω n) (κ n) (mΩ n) _ (mκ n) (KP n) (P n) / (n : ℝ))
        atTop (nhds R)

universe u in
/-- Definitional unfolding of `IsAchievablePKRate`. -/
lemma isAchievablePKRate_def {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (A : Set (Fin d)) (R : ℝ) :
    IsAchievablePKRate P₀ A R =
      (0 ≤ R ∧
        ∃ (ε : ℕ → ℝ)
          (Ω : ℕ → Type u) (mΩ : ∀ n, MeasurableSpace (Ω n))
          (P : ∀ n, @Measure (Ω n) (mΩ n)) (_ : ∀ n, @IsProbabilityMeasure (Ω n) (mΩ n) (P n))
          (κ : ℕ → Type u) (_ : ∀ n, Fintype (κ n)) (_ : ∀ n, Nonempty (κ n))
          (mκ : ∀ n, MeasurableSpace (κ n)) (_ : ∀ n, @DiscreteMeasurableSpace (κ n) (mκ n))
          (KP : ∀ n, Ω n → κ n),
          (∀ᶠ n in atTop, @IsRealizableEpsPK d χ _ P₀ n A (ε n) (Ω n) (κ n)
            (mΩ n) (P n) _ (mκ n) (KP n)) ∧
          Tendsto ε atTop (nhds 0) ∧
          Tendsto (fun n : ℕ ↦ @bitEntropyRV (Ω n) (κ n) (mΩ n) _ (mκ n) (KP n) (P n) / (n : ℝ))
            atTop (nhds R)) := by
  rw [IsAchievablePKRate]

universe u in
/-- **Definition 1 (Strongly achievable PK rate)**: an achievable PK rate for which $\varepsilon_n$
vanishes exponentially in $n$. -/
def IsStronglyAchievablePKRate {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (A : Set (Fin d)) (R : ℝ) : Prop :=
  0 ≤ R ∧
    ∃ (ε : ℕ → ℝ) (η : ℝ)
      (Ω : ℕ → Type u) (mΩ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, @Measure (Ω n) (mΩ n)) (_ : ∀ n, @IsProbabilityMeasure (Ω n) (mΩ n) (P n))
      (κ : ℕ → Type u) (_ : ∀ n, Fintype (κ n)) (_ : ∀ n, Nonempty (κ n))
      (mκ : ∀ n, MeasurableSpace (κ n)) (_ : ∀ n, @DiscreteMeasurableSpace (κ n) (mκ n))
      (KP : ∀ n, Ω n → κ n),
      0 < η ∧
      (∀ᶠ n in atTop, @IsRealizableEpsPK d χ _ P₀ n A (ε n) (Ω n) (κ n)
        (mΩ n) (P n) _ (mκ n) (KP n)) ∧
      (∀ᶠ n in atTop, ε n ≤ (2 : ℝ) ^ (-(n : ℝ) * η)) ∧
      Tendsto ε atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ @bitEntropyRV (Ω n) (κ n) (mΩ n) _ (mκ n) (KP n) (P n) / (n : ℝ))
        atTop (nhds R)

universe u in
/-- Definitional unfolding of `IsStronglyAchievablePKRate`. -/
lemma isStronglyAchievablePKRate_def {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (A : Set (Fin d)) (R : ℝ) :
    IsStronglyAchievablePKRate P₀ A R =
      (0 ≤ R ∧
        ∃ (ε : ℕ → ℝ) (η : ℝ)
          (Ω : ℕ → Type u) (mΩ : ∀ n, MeasurableSpace (Ω n))
          (P : ∀ n, @Measure (Ω n) (mΩ n)) (_ : ∀ n, @IsProbabilityMeasure (Ω n) (mΩ n) (P n))
          (κ : ℕ → Type u) (_ : ∀ n, Fintype (κ n)) (_ : ∀ n, Nonempty (κ n))
          (mκ : ∀ n, MeasurableSpace (κ n)) (_ : ∀ n, @DiscreteMeasurableSpace (κ n) (mκ n))
          (KP : ∀ n, Ω n → κ n),
          0 < η ∧
          (∀ᶠ n in atTop, @IsRealizableEpsPK d χ _ P₀ n A (ε n) (Ω n) (κ n)
            (mΩ n) (P n) _ (mκ n) (KP n)) ∧
          (∀ᶠ n in atTop, ε n ≤ (2 : ℝ) ^ (-(n : ℝ) * η)) ∧
          Tendsto ε atTop (nhds 0) ∧
          Tendsto (fun n : ℕ ↦ @bitEntropyRV (Ω n) (κ n) (mΩ n) _ (mκ n) (KP n) (P n) / (n : ℝ))
            atTop (nhds R)) := by
  rw [IsStronglyAchievablePKRate]

universe u in
/-- **Definition 1 (PK capacity)**:
$C_{\mathcal{P}}(A) = \sup \{R \mid R \text{ achievable PK rate}\}$. -/
def pkCapacity {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (A : Set (Fin d)) : ℝ :=
  sSup {R : ℝ | IsAchievablePKRate P₀ A R}

universe u in
/-- Definitional unfolding of `pkCapacity`. -/
lemma pkCapacity_def {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (A : Set (Fin d)) :
    pkCapacity P₀ A = sSup {R : ℝ | IsAchievablePKRate P₀ A R} := by
  rw [pkCapacity]

universe u in
/-- **Definition 1 (Strong PK capacity)**: largest strongly achievable PK rate for `A`. -/
def strongPKCapacity {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (A : Set (Fin d)) : ℝ :=
  sSup {R : ℝ | IsStronglyAchievablePKRate P₀ A R}

universe u in
/-- Definitional unfolding of `strongPKCapacity`. -/
lemma strongPKCapacity_def {d : ℕ} {χ : Fin d → Type u} [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (A : Set (Fin d)) :
    strongPKCapacity P₀ A = sSup {R : ℝ | IsStronglyAchievablePKRate P₀ A R} := by
  rw [strongPKCapacity]

/-- Every strongly achievable SK rate is an achievable SK rate. -/
theorem IsStronglyAchievableSKRate.isAchievableSKRate {d : ℕ} {χ : Fin d → Type*}
    [∀ i, MeasurableSpace (χ i)]
    {P₀ : PMF (∀ i, χ i)} {R : ℝ} (hR : IsStronglyAchievableSKRate P₀ R) :
    IsAchievableSKRate P₀ R := by
  obtain ⟨hR0, ε, _, Ω, mΩ, P, hP, κ, hfin, hne, mκ, hdκ, KS, _, hreal, _, hε0, hrate⟩ := hR
  exact ⟨hR0, ε, Ω, mΩ, P, hP, κ, hfin, hne, mκ, hdκ, KS, hreal, hε0, hrate⟩

/-- Every strongly achievable PK rate is an achievable PK rate. -/
theorem IsStronglyAchievablePKRate.isAchievablePKRate {d : ℕ} {χ : Fin d → Type*}
    [∀ i, MeasurableSpace (χ i)]
    {P₀ : PMF (∀ i, χ i)} {A : Set (Fin d)} {R : ℝ} (hR : IsStronglyAchievablePKRate P₀ A R) :
    IsAchievablePKRate P₀ A R := by
  obtain ⟨hR0, ε, _, Ω, mΩ, P, hP, κ, hfin, hne, mκ, hdκ, KP, _, hreal, _, hε0, hrate⟩ := hR
  exact ⟨hR0, ε, Ω, mΩ, P, hP, κ, hfin, hne, mκ, hdκ, KP, hreal, hε0, hrate⟩

private lemma iIndepFun_obs_punit {d n : ℕ} {χ : Fin d → Type*}
    [∀ i, MeasurableSpace (χ i)] (P : Measure (Fin n → ∀ i, χ i)) [IsProbabilityMeasure P] :
    @iIndepFun (Fin n → ∀ i, χ i) (Option (Fin d)) _
      (Option.rec (Fin n → ∀ i, χ i) (fun _ : Fin d ↦ PUnit))
      (Option.rec inferInstance (fun _ : Fin d ↦ inferInstance))
      (@Option.rec (Fin d)
        (fun k ↦ (Fin n → ∀ i, χ i) → Option.rec (Fin n → ∀ i, χ i) (fun _ ↦ PUnit) k)
        (fun ω t i ↦ termObs i ω t) (fun _ _ ↦ PUnit.unit)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  have hpunit_sub : ∀ (i : Fin d), sets (some i) = ∅ ∨ sets (some i) = Set.univ := fun i ↦
    by_cases (fun h : PUnit.unit ∈ sets (some i) ↦ Or.inr (Set.eq_univ_iff_forall.mpr fun x ↦
      by cases x; exact h)) (fun h ↦ Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x ↦
      by cases x; exact h))
  by_cases hemp : ∃ i : Fin d, some i ∈ S ∧ sets (some i) = ∅
  · obtain ⟨i, hiS, hi0⟩ := hemp
    have hlhs : (⋂ k ∈ S, (@Option.rec (Fin d)
        (fun k ↦ (Fin n → ∀ i, χ i) → Option.rec (Fin n → ∀ i, χ i) (fun _ ↦ PUnit) k)
        (fun ω t j ↦ termObs j ω t) (fun _ _ ↦ PUnit.unit) k) ⁻¹' sets k) = ∅ := by
      refine Set.eq_empty_of_subset_empty fun ω hω ↦ ?_
      have hmem := Set.mem_iInter₂.mp hω (some i) hiS
      dsimp only at hmem
      rw [hi0, Set.preimage_empty] at hmem
      exact hmem
    have hpre_i : ((fun _ : Fin n → ∀ i, χ i ↦ PUnit.unit) ⁻¹' sets (some i)) = ∅ := by
      rw [hi0, Set.preimage_empty]
    rw [hlhs, measure_empty, Finset.prod_eq_zero hiS]
    dsimp only
    rw [hpre_i, measure_empty]
  · push Not at hemp
    have hall_univ : ∀ i : Fin d, some i ∈ S → sets (some i) = Set.univ := fun i hiS ↦
      (hpunit_sub i).resolve_left ((Set.nonempty_iff_ne_empty.mp (hemp i hiS)))
    have hprod_some_one : ∀ i : Fin d, some i ∈ S →
        P ((fun _ : Fin n → ∀ i, χ i ↦ PUnit.unit) ⁻¹' sets (some i)) = 1 := fun i hiS ↦ by
      rw [hall_univ i hiS, Set.preimage_univ, measure_univ]
    by_cases hnone : none ∈ S
    · have hpre_eq : (⋂ k ∈ S, (@Option.rec (Fin d)
          (fun k ↦ (Fin n → ∀ i, χ i) → Option.rec (Fin n → ∀ i, χ i) (fun _ ↦ PUnit) k)
          (fun ω t j ↦ termObs j ω t) (fun _ _ ↦ PUnit.unit) k) ⁻¹' sets k) = sets none := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage]
        refine ⟨fun h ↦ h none hnone, fun h k hk ↦ ?_⟩
        rcases k with _ | i
        · exact h
        · dsimp only
          rw [hall_univ i hk]
          trivial
      rw [hpre_eq, ← Finset.mul_prod_erase S _ hnone]
      have hprod1 : (∏ k ∈ S.erase none, P ((@Option.rec (Fin d)
          (fun k ↦ (Fin n → ∀ i, χ i) → Option.rec (Fin n → ∀ i, χ i) (fun _ ↦ PUnit) k)
          (fun ω t j ↦ termObs j ω t) (fun _ _ ↦ PUnit.unit) k) ⁻¹' sets k)) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          rcases k with _ | i
          · exact False.elim ((Finset.mem_erase.mp hk).1 rfl)
          · exact hprod_some_one i (Finset.mem_of_mem_erase hk)
      rw [hprod1, mul_one]
      rfl
    · have hpre_univ : (⋂ k ∈ S, (@Option.rec (Fin d)
          (fun k ↦ (Fin n → ∀ i, χ i) → Option.rec (Fin n → ∀ i, χ i) (fun _ ↦ PUnit) k)
          (fun ω t j ↦ termObs j ω t) (fun _ _ ↦ PUnit.unit) k) ⁻¹' sets k) = Set.univ := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
        intro k hk
        rcases k with _ | i
        · exact False.elim (hnone hk)
        · dsimp only
          rw [hall_univ i hk]
          trivial
      rw [hpre_univ, measure_univ, Finset.prod_eq_one]
      intro k hk
      rcases k with _ | i
      · exact False.elim (hnone hk)
      · exact hprod_some_one i hk

universe u in
private lemma isRealizableEpsSK_unit {d : ℕ} {χ : Fin d → Type u}
    [∀ i, MeasurableSpace (χ i)] (P₀ : PMF (∀ i, χ i)) (n : ℕ) (hn : 1 ≤ n) :
    IsRealizableEpsSK P₀ n 0 (iidSourceLaw P₀ n).toMeasure
      (fun _ ↦ (PUnit.unit : PUnit.{u + 1})) := by
  let F₀ : (Fin n → ∀ i, χ i) → ∀ (_ : Fin 0) (_ : Fin d), PUnit.{u + 1} :=
    fun _ _ _ ↦ PUnit.unit
  have hobs_id : (fun (ω : Fin n → ∀ i, χ i) (t : Fin n) (i : Fin d) ↦ termObs i ω t) = id :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl
  refine ⟨inferInstance, hn, fun i ↦ termObs i, fun _ ↦ PUnit.{u + 1}, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ _ ↦ PUnit.unit, 0,
    fun _ _ ↦ PUnit.{u + 1}, fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance,
    fun _ _ ↦ inferInstance, F₀, fun _ _ ↦ PUnit.unit,
    by rw [hobs_id]; exact measurable_id, fun _ ↦ measurable_const, measurable_const, ?_,
    iIndepFun_obs_punit _, ?_, measurable_const, ?_⟩
  · rw [hobs_id, Measure.map_id]
  · exact ⟨fun t ↦ Fin.elim0 t, fun _ t ↦ Fin.elim0 t⟩
  · rw [isEpsSecretKey_iff]
    refine ⟨inferInstance, hn, measurable_const, measurable_const, fun _ ↦ measurable_const,
      ?_, ?_, ?_⟩
    · simp
    · have hmi : bitMutualInfoRV (fun _ : Fin n → ∀ i, χ i ↦ (PUnit.unit : PUnit.{u + 1})) F₀
          (iidSourceLaw P₀ n).toMeasure = 0 :=
        bitMutualInfoRV_const_left PUnit.unit measurable_const.aemeasurable
      simp [hmi]
    · simp

universe u in
private lemma isRealizableEpsPK_unit {d : ℕ} {χ : Fin d → Type u}
    [∀ i, MeasurableSpace (χ i)] (P₀ : PMF (∀ i, χ i)) (n : ℕ) (hn : 1 ≤ n)
    (A : Set (Fin d)) :
    IsRealizableEpsPK P₀ n A 0 (iidSourceLaw P₀ n).toMeasure
      (fun _ ↦ (PUnit.unit : PUnit.{u + 1})) := by
  let F₀ : (Fin n → ∀ i, χ i) → ∀ (_ : Fin 0) (_ : Fin d), PUnit.{u + 1} :=
    fun _ _ _ ↦ PUnit.unit
  have hobs_id : (fun (ω : Fin n → ∀ i, χ i) (t : Fin n) (i : Fin d) ↦ termObs i ω t) = id :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ rfl
  refine ⟨inferInstance, hn, fun i ↦ termObs i, fun _ ↦ PUnit.{u + 1}, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ _ ↦ PUnit.unit, 0,
    fun _ _ ↦ PUnit.{u + 1}, fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance,
    fun _ _ ↦ inferInstance, F₀, fun _ _ ↦ PUnit.unit,
    by rw [hobs_id]; exact measurable_id, fun _ ↦ measurable_const, measurable_const, ?_,
    iIndepFun_obs_punit _, ?_, measurable_const, ?_⟩
  · rw [hobs_id, Measure.map_id]
  · exact ⟨fun t ↦ Fin.elim0 t, fun _ t ↦ Fin.elim0 t⟩
  · rw [isEpsPrivateKey_iff]
    refine ⟨inferInstance, hn, measurable_const, measurable_const, fun i ↦ measurable_termObs i,
      fun _ ↦ measurable_const, ?_, ?_, ?_⟩
    · simp
    · have hmi : bitMutualInfoRV (fun _ : Fin n → ∀ i, χ i ↦ (PUnit.unit : PUnit.{u + 1}))
          (fun ω ↦ (fun j : {j : Fin d // j ∉ A} ↦ termObs j.1 ω, F₀ ω))
          (iidSourceLaw P₀ n).toMeasure = 0 :=
        bitMutualInfoRV_const_left PUnit.unit
          ((Measurable.of_eval fun j : {j : Fin d // j ∉ A} ↦ measurable_termObs j.1).prodMk
            measurable_const).aemeasurable
      simp [hmi]
    · simp

universe u in
/-- Rate `0` is always strongly achievable for SK generation (by choosing the trivial 1-element
key alphabet `PUnit` with `0` rounds of communication). -/
theorem isStronglyAchievableSKRate_zero {d : ℕ} {χ : Fin d → Type u}
    [∀ i, MeasurableSpace (χ i)] (P₀ : PMF (∀ i, χ i)) :
    IsStronglyAchievableSKRate P₀ 0 := by
  refine ⟨le_rfl, fun _ ↦ 0, 1, fun n ↦ Fin n → ∀ i, χ i, fun _ ↦ inferInstance,
    fun n ↦ (iidSourceLaw P₀ n).toMeasure, fun _ ↦ inferInstance,
    fun _ ↦ PUnit.{u + 1}, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ _ ↦ PUnit.unit, one_pos,
    (Filter.eventually_ge_atTop 1).mono fun n hn ↦ isRealizableEpsSK_unit P₀ n hn,
    Filter.Eventually.of_forall fun _ ↦ by positivity, tendsto_const_nhds, ?_⟩
  simp

/-- Rate `0` is always achievable for SK generation. -/
theorem isAchievableSKRate_zero {d : ℕ} {χ : Fin d → Type*}
    [∀ i, MeasurableSpace (χ i)] (P₀ : PMF (∀ i, χ i)) :
    IsAchievableSKRate P₀ 0 :=
  (isStronglyAchievableSKRate_zero P₀).isAchievableSKRate

universe u in
/-- Rate `0` is always strongly achievable for PK generation for any subset `A`. -/
theorem isStronglyAchievablePKRate_zero {d : ℕ} {χ : Fin d → Type u}
    [∀ i, MeasurableSpace (χ i)] (P₀ : PMF (∀ i, χ i)) (A : Set (Fin d)) :
    IsStronglyAchievablePKRate P₀ A 0 := by
  refine ⟨le_rfl, fun _ ↦ 0, 1, fun n ↦ Fin n → ∀ i, χ i, fun _ ↦ inferInstance,
    fun n ↦ (iidSourceLaw P₀ n).toMeasure, fun _ ↦ inferInstance,
    fun _ ↦ PUnit.{u + 1}, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ _ ↦ PUnit.unit, one_pos,
    (Filter.eventually_ge_atTop 1).mono fun n hn ↦ isRealizableEpsPK_unit P₀ n hn A,
    Filter.Eventually.of_forall fun _ ↦ by positivity, tendsto_const_nhds, ?_⟩
  simp

/-- Rate `0` is always achievable for PK generation for any subset `A`. -/
theorem isAchievablePKRate_zero {d : ℕ} {χ : Fin d → Type*}
    [∀ i, MeasurableSpace (χ i)] (P₀ : PMF (∀ i, χ i)) (A : Set (Fin d)) :
    IsAchievablePKRate P₀ A 0 :=
  (isStronglyAchievablePKRate_zero P₀ A).isAchievablePKRate

/-- Strong SK capacity never exceeds SK capacity when the achievable rate set is bounded above. -/
theorem strongSKCapacity_le_skCapacity {d : ℕ} {χ : Fin d → Type*}
    [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (hbdd : BddAbove {R : ℝ | IsAchievableSKRate P₀ R}) :
    strongSKCapacity P₀ ≤ skCapacity P₀ :=
  csSup_le_csSup hbdd ⟨0, isStronglyAchievableSKRate_zero P₀⟩
    fun _ hR ↦ hR.isAchievableSKRate

/-- Strong PK capacity never exceeds PK capacity when the achievable rate set is bounded above. -/
theorem strongPKCapacity_le_pkCapacity {d : ℕ} {χ : Fin d → Type*}
    [∀ i, MeasurableSpace (χ i)]
    (P₀ : PMF (∀ i, χ i)) (A : Set (Fin d))
    (hbdd : BddAbove {R : ℝ | IsAchievablePKRate P₀ A R}) :
    strongPKCapacity P₀ A ≤ pkCapacity P₀ A :=
  csSup_le_csSup hbdd ⟨0, isStronglyAchievablePKRate_zero P₀ A⟩
    fun _ hR ↦ hR.isAchievablePKRate

end DefinitionOne

end Papers.arxiv_1008_2122

end
