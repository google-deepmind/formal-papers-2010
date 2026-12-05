module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. J. J. H. van Son, "Quantifying Shannon's
   Work Function for Cryptanalytic Attacks", arXiv:1003.2123, https://arxiv.org/abs/1003.2123.
   Original paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1003_2123.HardwareModels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pseudo-Random Number Generator Attacks: The Klimov–Shamir TF-1 Generator

Formalization of Section 3.3 (`main.tex:706-808`), Table 3 (`\label{TabTF-1}`, `main.tex:762-780`),
and the abstract / conclusion 90-bit headline bound (`main.tex:57-59, 847-850`) of
R. J. J. H. van Son, *Quantifying Shannon's Work Function for Cryptanalytic Attacks*
(`arXiv:1003.2123`).

## Main definitions

- `Papers.arxiv_1003_2123.tf1StateBits`, `tf1IntendedStrength`, `tf1EffectiveStrength`:
  internal state width (`4w`), intended security strength (`2w` bits), and Tsaban's reduced
  effective strength (`1.5w` bits) for word size `w` (`main.tex:718-724`).
- `Papers.arxiv_1003_2123.tf1AverageScanWords`, `tf1RecoveryCostBytes`:
  expected number of output words scanned for a special `0` word (`2^(w - 1)`) and DES-cracker
  model state-recovery cost (`C_DES(3w / 2)`, `main.tex:728-735, 783-788`).
- `Papers.arxiv_1003_2123.twoStageScanThenCommissionCost`:
  Equation (1) cost of scanning cheaply for a `0` word before commissioning the attack cluster
  (`main.tex:793-796`).

## Main results

- `Papers.arxiv_1003_2123.tf1_recovery_cost_vs_intended`:
  for even word size `w = 2m` (`m ≥ 1`), Tsaban's attack reduces recovery cost by a factor of
  `(4 / 3) * 2^m`.
- `Papers.arxiv_1003_2123.tf1_w32_table3_bounds`, `tf1_w48_table3_bounds`,
  `tf1_w56_table3_bounds`, `tf1_w60_abstract_lt_two_years`, `tf1_w64_table3_bounds`:
  all five rows of Table 3, scan waiting times for `w = 48, 56`, and the headline theorem that a
  90-bit effective strength (`w = 60`) TF-1 instance is broken on average in strictly less than
  2 years on a `2^16`-GPU cluster (`main.tex:57-59, 737-788`).
- `Papers.arxiv_1003_2123.twoStageScanThenCommissionCost_lt_alwaysOn`:
  strict cost dominance of commissioning attack hardware only after detecting a `0` output word
  (`main.tex:793-796`).
-/

public section

namespace Papers.arxiv_1003_2123

open scoped NNReal

/-! ### TF-1 Parameters and Strength Reduction (`main.tex:717-735`) -/

/-- Internal state size (in bits) of the Klimov–Shamir TF-1 generator for word size `w`: `4w`
(`main.tex:718-719`). -/
def tf1StateBits (w : ℕ) : ℕ :=
  4 * w

/-- Intended security strength (in bits) of TF-1 for word size `w`: `2w` (`2^(2w)` operations,
`main.tex:719-720`). -/
def tf1IntendedStrength (w : ℕ) : ℕ :=
  2 * w

/-- Effective security strength (in bits) under Tsaban's state-recovery attack: `1.5w = 3w / 2`
(`main.tex:720-722`). -/
def tf1EffectiveStrength (w : ℕ) : ℕ :=
  3 * w / 2

/-- Elementary operations in Tsaban's state-recovery search after observing a `0` output word:
`16 * 2^(1.5w)` (`main.tex:721-724`). -/
def tf1ElementaryOps (w : ℕ) : ℕ :=
  16 * 2 ^ (tf1EffectiveStrength w)

/-- Worst-case / window output-word scan length for a `0` word: `2^w` (`main.tex:722`). -/
def tf1FullScanWords (w : ℕ) : ℕ :=
  2 ^ w

/-- Average number of output words scanned to observe a special `0` word: `2^(w - 1)`
(`main.tex:770-776, 785-786`, Table 3 `#values`). -/
def tf1AverageScanWords (w : ℕ) : ℕ :=
  2 ^ (w - 1)

/-- Average computational cost (in bytes) to recover the TF-1 internal state under the DES-cracker
model (`120` bytes per effective strength bit, `main.tex:728-735`). -/
noncomputable def tf1RecoveryCostBytes (w : ℕ) : ℝ≥0 :=
  desCostBytes (tf1EffectiveStrength w)

/-- For even word width `w = 2m`, Tsaban's attack lowers the effective bit strength from `4m`
to `3m` (a reduction of `m = w / 2` bits). -/
theorem tf1_strength_reduction (m : ℕ) :
    tf1IntendedStrength (2 * m) = 4 * m ∧
    tf1EffectiveStrength (2 * m) = 3 * m ∧
    tf1IntendedStrength (2 * m) - tf1EffectiveStrength (2 * m) = m := by
  unfold tf1IntendedStrength tf1EffectiveStrength
  omega

/-- For even word width `w = 2m` with `m ≥ 1`, the intended-strength `DES*` cost exceeds the
Tsaban-attack recovery cost by an exact factor of `(4 / 3) * 2^m`. -/
theorem tf1_recovery_cost_vs_intended {m : ℕ} (hm : 1 ≤ m) :
    3 * desCostBytes (tf1IntendedStrength (2 * m)) =
      4 * (2 : ℝ≥0) ^ m * tf1RecoveryCostBytes (2 * m) := by
  unfold tf1RecoveryCostBytes
  obtain ⟨hInt, hEff, _⟩ := tf1_strength_reduction m
  rw [hInt, hEff, desCostBytes_eq, desCostBytes_eq]
  have hpow : (2 : ℝ≥0) ^ (4 * m - 1) = (2 : ℝ≥0) ^ m * (2 : ℝ≥0) ^ (3 * m - 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  push_cast
  ring

/-- Exact intended and effective bit strengths for the word widths in Table 3 and Section 3.3
(`main.tex:772-776, 789-791`). -/
theorem tf1_wordWidth_strengths :
    (tf1IntendedStrength 32 = 64 ∧ tf1EffectiveStrength 32 = 48) ∧
    (tf1IntendedStrength 48 = 96 ∧ tf1EffectiveStrength 48 = 72) ∧
    (tf1IntendedStrength 56 = 112 ∧ tf1EffectiveStrength 56 = 84) ∧
    (tf1IntendedStrength 60 = 120 ∧ tf1EffectiveStrength 60 = 90) ∧
    (tf1IntendedStrength 64 = 128 ∧ tf1EffectiveStrength 64 = 96) := by
  unfold tf1IntendedStrength tf1EffectiveStrength
  omega

/-! ### Table 3 and 90-Bit Headline Bound (`main.tex:57-59, 737-788`) -/

/-- Table 3, Row 1 (`w = 32`, `48`-bit strength, `1` ATI HD Radeon 5870, `main.tex:737-740, 772`):
average scan count `2^31 ∈ (2.1 × 10^9, 2.15 × 10^9)`, and expected state-recovery time is
strictly under half a second (`≈ 0.4436 s`). -/
theorem tf1_w32_table3_bounds :
    (21 * (10 : ℝ) ^ 8 < (tf1AverageScanWords 32 : ℝ) ∧
      (tf1AverageScanWords 32 : ℝ) < 215 * (10 : ℝ) ^ 7) ∧
    (expectedTimeSeconds (tf1RecoveryCostBytes 32) atiRadeon5870.resourceRate : ℝ) < 1 / 2 := by
  unfold tf1AverageScanWords tf1RecoveryCostBytes tf1EffectiveStrength
  rw [coe_expectedTimeSeconds, coe_desCostBytes, atiRadeon5870_resourceRate]
  push_cast
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Table 3, Row 2 (`w = 48`, `72`-bit strength, `1` ATI HD Radeon 5870,
`main.tex:740-742, 773, 785-787`):
- average scan count `2^47 ∈ (1.4 × 10^14, 1.41 × 10^14)`;
- expected recovery time lies in `(4.2, 4.3)` months (and strictly `< 5` months);
- scanning `2^47` output words at `10^9` words/s takes between `39` and `40` hours
  (paper: `~40 hours`). -/
theorem tf1_w48_table3_bounds :
    (14 * (10 : ℝ) ^ 13 < (tf1AverageScanWords 48 : ℝ) ∧
      (tf1AverageScanWords 48 : ℝ) < 141 * (10 : ℝ) ^ 12) ∧
    ((42 / 10 : ℝ) <
        (expectedTimeSeconds (tf1RecoveryCostBytes 48) atiRadeon5870.resourceRate /
          secondsPerMonth30_5 : ℝ) ∧
      (expectedTimeSeconds (tf1RecoveryCostBytes 48) atiRadeon5870.resourceRate /
          secondsPerMonth30_5 : ℝ) < 43 / 10) ∧
    (expectedTimeSeconds (tf1RecoveryCostBytes 48) atiRadeon5870.resourceRate /
        secondsPerMonth30_5 : ℝ) < 5 ∧
    ((39 : ℝ) < (tf1AverageScanWords 48 : ℝ) / ((10 : ℝ) ^ 9 * (secondsPerHour : ℝ)) ∧
      (tf1AverageScanWords 48 : ℝ) / ((10 : ℝ) ^ 9 * (secondsPerHour : ℝ)) < 40) := by
  unfold tf1AverageScanWords tf1RecoveryCostBytes tf1EffectiveStrength
  rw [coe_expectedTimeSeconds, coe_desCostBytes, atiRadeon5870_resourceRate,
    coe_secondsPerMonth30_5, coe_secondsPerHour]
  push_cast
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
    ⟨by norm_num, by norm_num⟩⟩

/-- Table 3, Row 3 (`w = 56`, `84`-bit strength, `65,536` GPUs,
`main.tex:743-744, 774, 788`):
- average scan count `2^55 ∈ (3.6 × 10^16, 3.61 × 10^16)`;
- expected recovery time lies in `(9.4, 9.5)` days (and strictly `< 10` days);
- scanning `2^55` output words at `10^9` words/s takes between `13.6` and `14` months
  (paper: `14 months`). -/
theorem tf1_w56_table3_bounds :
    (36 * (10 : ℝ) ^ 15 < (tf1AverageScanWords 56 : ℝ) ∧
      (tf1AverageScanWords 56 : ℝ) < 361 * (10 : ℝ) ^ 14) ∧
    ((94 / 10 : ℝ) <
        (expectedTimeSeconds (tf1RecoveryCostBytes 56) gpuCluster65kRate / secondsPerDay : ℝ) ∧
      (expectedTimeSeconds (tf1RecoveryCostBytes 56) gpuCluster65kRate / secondsPerDay : ℝ) <
        95 / 10) ∧
    (expectedTimeSeconds (tf1RecoveryCostBytes 56) gpuCluster65kRate / secondsPerDay : ℝ) < 10 ∧
    ((136 / 10 : ℝ) <
        (tf1AverageScanWords 56 : ℝ) / ((10 : ℝ) ^ 9 * (secondsPerMonth30_5 : ℝ)) ∧
      (tf1AverageScanWords 56 : ℝ) / ((10 : ℝ) ^ 9 * (secondsPerMonth30_5 : ℝ)) < 14) := by
  unfold tf1AverageScanWords tf1RecoveryCostBytes tf1EffectiveStrength
  rw [coe_expectedTimeSeconds, coe_desCostBytes, coe_gpuCluster65kRate, coe_secondsPerDay,
    coe_secondsPerMonth30_5]
  push_cast
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
    ⟨by norm_num, by norm_num⟩⟩

/-- Abstract and Table 3, Row 4 headline result (`w = 60`, `90`-bit strength, `65,536` GPUs,
`main.tex:57-59, 744-745, 775, 849-850`):
- average scan count `2^59 ∈ (5.76 × 10^17, 5.77 × 10^17)` (Table 3: `5.8 × 10^17`);
- expected state-recovery time lies in `(1.7, 1.8)` years, and is strictly less than `2` years. -/
theorem tf1_w60_abstract_lt_two_years :
    (576 * (10 : ℝ) ^ 15 < (tf1AverageScanWords 60 : ℝ) ∧
      (tf1AverageScanWords 60 : ℝ) < 577 * (10 : ℝ) ^ 15) ∧
    ((17 / 10 : ℝ) <
        (expectedTimeSeconds (tf1RecoveryCostBytes 60) gpuCluster65kRate / secondsPerYear : ℝ) ∧
      (expectedTimeSeconds (tf1RecoveryCostBytes 60) gpuCluster65kRate / secondsPerYear : ℝ) <
        18 / 10) ∧
    (expectedTimeSeconds (tf1RecoveryCostBytes 60) gpuCluster65kRate / secondsPerYear : ℝ) < 2 := by
  unfold tf1AverageScanWords tf1RecoveryCostBytes tf1EffectiveStrength
  rw [coe_expectedTimeSeconds, coe_desCostBytes, coe_gpuCluster65kRate, coe_secondsPerYear]
  push_cast
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Table 3, Row 5 (`w = 64`, `96`-bit strength, `65,536` GPUs, `main.tex:746-747, 776`):
- average scan count `2^63 ∈ (9.22 × 10^18, 9.23 × 10^18)` (Table 3: `9.2 × 10^18`);
- expected state-recovery time lies in `(120, 121)` years (Table 3: `120 years`). -/
theorem tf1_w64_table3_bounds :
    (922 * (10 : ℝ) ^ 16 < (tf1AverageScanWords 64 : ℝ) ∧
      (tf1AverageScanWords 64 : ℝ) < 923 * (10 : ℝ) ^ 16) ∧
    ((120 : ℝ) <
        (expectedTimeSeconds (tf1RecoveryCostBytes 64) gpuCluster65kRate / secondsPerYear : ℝ) ∧
      (expectedTimeSeconds (tf1RecoveryCostBytes 64) gpuCluster65kRate / secondsPerYear : ℝ) <
        121) := by
  unfold tf1AverageScanWords tf1RecoveryCostBytes tf1EffectiveStrength
  rw [coe_expectedTimeSeconds, coe_desCostBytes, coe_gpuCluster65kRate, coe_secondsPerYear]
  push_cast
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-! ### Two-Stage Scan-Then-Commission Cost Dominance (`main.tex:793-796`) -/

/-- Total Equation (1) cost of a two-stage attack that runs a lightweight scanner of size
`scanInfo` for `scanSteps` steps and commissions the heavy attack cluster of size `attackInfo`
for `attackSteps` steps only after observing a `0` output word (`main.tex:793-796`). -/
noncomputable def twoStageScanThenCommissionCost (scanInfo attackInfo : ℝ≥0)
    (scanSteps attackSteps : ℕ) : ℝ≥0 :=
  computationalCost (fun lam ↦ if lam ≤ scanSteps then scanInfo else attackInfo)
    (scanSteps + attackSteps)

/-- Closed form of the two-stage scan-then-commission cost via sequential additivity of
Equation (1). -/
theorem twoStageScanThenCommissionCost_eq (scanInfo attackInfo : ℝ≥0)
    (scanSteps attackSteps : ℕ) :
    twoStageScanThenCommissionCost scanInfo attackInfo scanSteps attackSteps =
      (scanSteps : ℝ≥0) * scanInfo + (attackSteps : ℝ≥0) * attackInfo := by
  unfold twoStageScanThenCommissionCost
  rw [computationalCost_add_steps]
  have h1 : computationalCost (fun lam ↦ if lam ≤ scanSteps then scanInfo else attackInfo)
      scanSteps = computationalCost (fun _ ↦ scanInfo) scanSteps := by
    apply le_antisymm <;> apply computationalCost_mono_info <;> intro lam hlam
    · have hle : lam ≤ scanSteps := (Finset.mem_Icc.mp hlam).2
      simp [hle]
    · have hle : lam ≤ scanSteps := (Finset.mem_Icc.mp hlam).2
      simp [hle]
  have h2 : computationalCost
      (fun lam ↦ if scanSteps + lam ≤ scanSteps then scanInfo else attackInfo) attackSteps =
      computationalCost (fun _ ↦ attackInfo) attackSteps := by
    apply le_antisymm <;> apply computationalCost_mono_info <;> intro lam hlam
    · have hpos : 1 ≤ lam := (Finset.mem_Icc.mp hlam).1
      have hgt : ¬ scanSteps + lam ≤ scanSteps := by omega
      simp [hgt]
    · have hpos : 1 ≤ lam := (Finset.mem_Icc.mp hlam).1
      have hgt : ¬ scanSteps + lam ≤ scanSteps := by omega
      simp [hgt]
  rw [h1, h2, computationalCost_const, computationalCost_const]

/-- Commissioning the heavy attack cluster only after finding a `0` word strictly reduces total
computational cost relative to keeping the cluster commissioned during the scan phase whenever
`0 < scanSteps` and `scanInfo < attackInfo` (`main.tex:793-796`). -/
theorem twoStageScanThenCommissionCost_lt_alwaysOn {scanInfo attackInfo : ℝ≥0}
    {scanSteps attackSteps : ℕ} (hsteps : 0 < scanSteps) (hinfo : scanInfo < attackInfo) :
    twoStageScanThenCommissionCost scanInfo attackInfo scanSteps attackSteps <
      computationalCost (fun _ ↦ attackInfo) (scanSteps + attackSteps) := by
  rw [twoStageScanThenCommissionCost_eq, computationalCost_const, Nat.cast_add, add_mul]
  have hpos : (0 : ℝ≥0) < (scanSteps : ℝ≥0) := by exact_mod_cast hsteps
  have hlt : (scanSteps : ℝ≥0) * scanInfo < (scanSteps : ℝ≥0) * attackInfo :=
    mul_lt_mul_of_pos_left hinfo hpos
  exact add_lt_add_left hlt _

end Papers.arxiv_1003_2123
