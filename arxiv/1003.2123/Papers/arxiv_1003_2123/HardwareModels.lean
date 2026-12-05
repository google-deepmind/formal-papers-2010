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

public import Papers.arxiv_1003_2123.CostModel
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardware Resource Model, DES Cost Scaling, GPU Clusters, and FPGA Comparisons

Formalization of Section 2.3, Table 1,
Equation 2, Sections 2.3.1–2.3.3, and Table 2 of R. J. J. H. van Son,
*Quantifying Shannon's Work Function for Cryptanalytic Attacks* (`arXiv:1003.2123`).

## Main definitions

- `Papers.arxiv_1003_2123.ProcessorSpec`: transistor count and clock speed of a silicon device
  under the naive 1-byte-per-transistor model (`main.tex:364-370`).
- `Papers.arxiv_1003_2123.atiRadeon5870`, `intelCoreDuo`, `virtex5FX70T_249`,
  `virtex5LX30_251`, `virtex5FX70T_277`: Table 1 processor specifications (`main.tex:302-326`).
- `Papers.arxiv_1003_2123.desCostBytes`, `tripleDesCostBytes`: Equation 2 (`C_DES(k) =
  120 * k * 2^(k - 1)` bytes) and Triple-DES scaling (`main.tex:399-403`).
- `Papers.arxiv_1003_2123.tianhe1Rate`: aggregate hardware rate of Tianhe-1 (`main.tex:441-450`).
- `Papers.arxiv_1003_2123.throughputBitsPerSec`, `bytesPerBit`: block-cipher throughput and
  per-bit resource consumption (`main.tex:481-553`).

## Main results

- Table 1 exact hardware resource rates (`atiRadeon5870_resourceRate`, `intelCoreDuo_resourceRate`,
  `virtex5FX70T_249_resourceRate`, `virtex5LX30_251_resourceRate`,
  `virtex5FX70T_277_resourceRate`).
- EFF DES cracker derivation (`effDesCheckCostBytes_eq`, `effDesCostPerKeyBit_bounds`) and
  monotonicity / speedup key-length gain (`desCostBytes_strictMono`,
  `desCostBytes_key_length_gain`).
- GPU and 65,536-cluster `DES*` attack times for `k ∈ {56, 64, 72, 84, 92, 96}`, the exact
  7-year threshold for a 60x speedup at `2.6 dB/year`, and Tianhe-1 84-bit bounds.
- Table 2 CPU vs. Xilinx Virtex-5 FPGA per-bit resource costs and efficiency ratios for MQQ,
  1024-bit RSA, and AES-128.
-/

public section

namespace Papers.arxiv_1003_2123

open scoped NNReal

/-! ### Naive Transistor Hardware Model and Time Units (`main.tex:302-370`) -/

/-- Specification of a processor chip in the naive hardware model: each transistor contributes
1 bit of state and 7 bits of topological connectivity (~100 wiring options), totaling 1 byte
(`main.tex:364-370`). -/
@[ext]
structure ProcessorSpec where
  /-- Number of transistors on the chip. -/
  transistors : ℝ≥0
  /-- Clock frequency in Hz (cycles per second). -/
  clockHz : ℝ≥0

/-- Device information content `I_Dev` in bytes under the 1-byte-per-transistor model
(`main.tex:368-369`). -/
noncomputable def ProcessorSpec.infoBytes (p : ProcessorSpec) : ℝ≥0 :=
  p.transistors

/-- Device information content `I_Dev` in bits (`8 * #Transistors`, `main.tex:389`). -/
noncomputable def ProcessorSpec.infoBits (p : ProcessorSpec) : ℝ≥0 :=
  bytesToBits p.infoBytes

/-- Maximum computational resource rate delivered by a processor in bytes per second:
`I_CPU * clockHz` (`main.tex:305-306`, Table 1). -/
noncomputable def ProcessorSpec.resourceRate (p : ProcessorSpec) : ℝ≥0 :=
  p.infoBytes * p.clockHz

/-- Aggregate computational resource rate of a homogeneous cluster of `n` identical processors. -/
noncomputable def ProcessorSpec.clusterRate (p : ProcessorSpec) (n : ℕ) : ℝ≥0 :=
  (n : ℝ≥0) * p.resourceRate

/-- Running a processor `p` for `steps` clock cycles incurs cumulative Equation (1) cost
`steps * p.infoBytes` bytes (`main.tex:342-345`). -/
theorem ProcessorSpec.cycleCostBytes (p : ProcessorSpec) (steps : ℕ) :
    computationalCost (fun _ ↦ p.infoBytes) steps = (steps : ℝ≥0) * p.infoBytes :=
  computationalCost_const p.infoBytes steps

/-- Running a processor `p` for `steps` clock cycles incurs `8 * steps * p.transistors` bits. -/
theorem ProcessorSpec.cycleCostBits (p : ProcessorSpec) (steps : ℕ) :
    computationalCost (fun _ ↦ p.infoBits) steps =
      bytesToBits (computationalCost (fun _ ↦ p.infoBytes) steps) := by
  unfold ProcessorSpec.infoBits
  exact (bytesToBits_computationalCost (fun _ ↦ p.infoBytes) steps).symm

/-- Expected execution time in seconds to supply `costBytes` at hardware rate `rateBytesPerSec`. -/
noncomputable def expectedTimeSeconds (costBytes rateBytesPerSec : ℝ≥0) : ℝ≥0 :=
  costBytes / rateBytesPerSec

/-- Real-valued quotient formula for `expectedTimeSeconds`. -/
theorem coe_expectedTimeSeconds (costBytes rateBytesPerSec : ℝ≥0) :
    (expectedTimeSeconds costBytes rateBytesPerSec : ℝ) =
      (costBytes : ℝ) / (rateBytesPerSec : ℝ) := by
  unfold expectedTimeSeconds
  push_cast
  rfl

/-- Number of seconds in one hour (`3,600`). -/
noncomputable def secondsPerHour : ℝ≥0 := 3600

/-- Number of seconds in one day (`86,400`). -/
noncomputable def secondsPerDay : ℝ≥0 := 86400

/-- Number of seconds in a 30-day month (`2,592,000`). -/
noncomputable def secondsPerMonth30 : ℝ≥0 := 30 * 86400

/-- Number of seconds in a 30.5-day average calendar month
(`2,635,200`, matching `main.tex:753`). -/
noncomputable def secondsPerMonth30_5 : ℝ≥0 := (61 / 2 : ℝ≥0) * 86400

/-- Number of seconds in a 365-day year (`31,536,000`, matching `main.tex:438, 757`). -/
noncomputable def secondsPerYear : ℝ≥0 := 365 * 86400

/-- Real value of `secondsPerHour`. -/
theorem coe_secondsPerHour : (secondsPerHour : ℝ) = 3600 := by
  unfold secondsPerHour; norm_num

/-- Real value of `secondsPerDay`. -/
theorem coe_secondsPerDay : (secondsPerDay : ℝ) = 86400 := by
  unfold secondsPerDay; norm_num

/-- Real value of `secondsPerMonth30`. -/
theorem coe_secondsPerMonth30 : (secondsPerMonth30 : ℝ) = 30 * 86400 := by
  unfold secondsPerMonth30; push_cast; rfl

/-- Real value of `secondsPerMonth30_5`. -/
theorem coe_secondsPerMonth30_5 : (secondsPerMonth30_5 : ℝ) = (61 / 2 : ℝ) * 86400 := by
  unfold secondsPerMonth30_5; push_cast; rfl

/-- Real value of `secondsPerYear`. -/
theorem coe_secondsPerYear : (secondsPerYear : ℝ) = 365 * 86400 := by
  unfold secondsPerYear; push_cast; rfl

/-- Scaling the hardware rate by a positive factor `s` divides the expected execution time
by `s`. -/
theorem expectedTimeSeconds_div_scale (costBytes rateBytesPerSec s : ℝ≥0) :
    expectedTimeSeconds costBytes (s * rateBytesPerSec) =
      expectedTimeSeconds costBytes rateBytesPerSec / s := by
  unfold expectedTimeSeconds
  rw [div_div, mul_comm]

/-! ### Table 1: Example Processor Characteristics (`main.tex:302-326`) -/

/-- ATI HD Radeon 5870 GPU: `2.15 × 10^9` transistors at `850 MHz` (`main.tex:312, 407-411`). -/
noncomputable def atiRadeon5870 : ProcessorSpec :=
  ⟨215 * 10 ^ 7, 850 * 10 ^ 6⟩

/-- Intel Core Duo CPU: `291 × 10^6` transistors at `2.6 GHz` (`main.tex:313, 485`). -/
noncomputable def intelCoreDuo : ProcessorSpec :=
  ⟨291 * 10 ^ 6, 26 * 10 ^ 8⟩

/-- Xilinx Virtex-5 XC5VFX70T-2 FPGA at `249.4 MHz` (`1.1 × 10^9` transistors;
`main.tex:315, 500`). -/
noncomputable def virtex5FX70T_249 : ProcessorSpec :=
  ⟨11 * 10 ^ 8, 2494 * 10 ^ 5⟩

/-- Xilinx Virtex-5 XC5VLX30-3 FPGA at `251 MHz` (`1.1 × 10^9` transistors;
`main.tex:316, 501`). -/
noncomputable def virtex5LX30_251 : ProcessorSpec :=
  ⟨11 * 10 ^ 8, 251 * 10 ^ 6⟩

/-- Xilinx Virtex-5 XC5VFX70T-2 FPGA at `276.7 MHz` (`1.1 × 10^9` transistors;
`main.tex:317, 499`). -/
noncomputable def virtex5FX70T_277 : ProcessorSpec :=
  ⟨11 * 10 ^ 8, 2767 * 10 ^ 5⟩

/-- Table 1, Row 1: ATI Radeon 5870 delivers `1.8275 × 10^18` bytes/s (reported as
`18.3 × 10^17` bytes/s in Table 1 and `1.83 × 10^18` bytes/s in Table 3). -/
theorem atiRadeon5870_resourceRate :
    (atiRadeon5870.resourceRate : ℝ) = 18275 * (10 : ℝ) ^ 14 := by
  unfold atiRadeon5870 ProcessorSpec.resourceRate ProcessorSpec.infoBytes
  push_cast
  norm_num

/-- Table 1, Row 2: Intel Core Duo delivers `7.566 × 10^17` bytes/s (reported as
`7.57 × 10^17` bytes/s). -/
theorem intelCoreDuo_resourceRate :
    (intelCoreDuo.resourceRate : ℝ) = 7566 * (10 : ℝ) ^ 14 := by
  unfold intelCoreDuo ProcessorSpec.resourceRate ProcessorSpec.infoBytes
  push_cast
  norm_num

/-- Table 1, Row 3: Xilinx Virtex-5 XC5VFX70T-2 at `249.4 MHz` delivers `2.7434 × 10^17` bytes/s
(reported as `2.74 × 10^17` bytes/s). -/
theorem virtex5FX70T_249_resourceRate :
    (virtex5FX70T_249.resourceRate : ℝ) = 27434 * (10 : ℝ) ^ 13 := by
  unfold virtex5FX70T_249 ProcessorSpec.resourceRate ProcessorSpec.infoBytes
  push_cast
  norm_num

/-- Table 1, Row 4: Xilinx Virtex-5 XC5VLX30-3 at `251 MHz` delivers `2.761 × 10^17` bytes/s
(reported as `2.76 × 10^17` bytes/s). -/
theorem virtex5LX30_251_resourceRate :
    (virtex5LX30_251.resourceRate : ℝ) = 2761 * (10 : ℝ) ^ 14 := by
  unfold virtex5LX30_251 ProcessorSpec.resourceRate ProcessorSpec.infoBytes
  push_cast
  norm_num

/-- Table 1, Row 5: Xilinx Virtex-5 XC5VFX70T-2 at `276.7 MHz` delivers `3.0437 × 10^17` bytes/s
(reported as `3.04 × 10^17` bytes/s). -/
theorem virtex5FX70T_277_resourceRate :
    (virtex5FX70T_277.resourceRate : ℝ) = 30437 * (10 : ℝ) ^ 13 := by
  unfold virtex5FX70T_277 ProcessorSpec.resourceRate ProcessorSpec.infoBytes
  push_cast
  norm_num

/-! ### Section 2.3.1: EFF DES Cracker and Equation (2) (`main.tex:376-404`) -/

/-- Estimated transistors per single 56-bit DES search unit on the 1998 EFF chip:
`10,000` transistors shared across `24` parallel units (`main.tex:384-388`). -/
noncomputable def effDesTransistorsPerUnit : ℝ≥0 :=
  10000 / 24

/-- Single 56-bit DES key-check cost in bits over 16 clock cycles under Equation (1):
`8 * 16 * 10^4 / 24` bits (`main.tex:389-392`). -/
noncomputable def effDesCheckCostBits : ℝ≥0 :=
  computationalCost (fun _ ↦ bytesToBits effDesTransistorsPerUnit) 16

/-- Single 56-bit DES key-check cost in bytes (`main.tex:390-392`). -/
noncomputable def effDesCheckCostBytes : ℝ≥0 :=
  bitsToBytes effDesCheckCostBits

/-- Per-key-bit checking cost in bytes for 56-bit DES (`main.tex:392-394`). -/
noncomputable def effDesCostPerKeyBit : ℝ≥0 :=
  effDesCheckCostBytes / 56

/-- Each EFF DES search unit uses `1250 / 3 ≈ 416.7` transistors (reported as `~420`,
`main.tex:388`). -/
theorem effDesTransistorsPerUnit_bounds :
    (416 : ℝ) < (effDesTransistorsPerUnit : ℝ) ∧ (effDesTransistorsPerUnit : ℝ) < 420 := by
  unfold effDesTransistorsPerUnit
  push_cast
  constructor <;> norm_num

/-- Checking a single 56-bit DES key costs `20,000 / 3 ≈ 6,666.7` bytes (reported as `~6,700` bytes,
`main.tex:390-392`). -/
theorem effDesCheckCostBytes_eq :
    (effDesCheckCostBytes : ℝ) = 20000 / 3 := by
  unfold effDesCheckCostBytes effDesCheckCostBits effDesTransistorsPerUnit
  rw [bitsToBytes_computationalCost]
  simp only [bitsToBytes_bytesToBits, computationalCost_const]
  push_cast
  norm_num

/-- Checking a single 56-bit DES key costs strictly between `6,666` and `6,700` bytes. -/
theorem effDesCheckCostBytes_bounds :
    (6666 : ℝ) < (effDesCheckCostBytes : ℝ) ∧ (effDesCheckCostBytes : ℝ) < 6700 := by
  rw [effDesCheckCostBytes_eq]
  constructor <;> norm_num

/-- Per key bit, checking a DES key costs `2500 / 21 ≈ 119.05` bytes/bit (rounded to `120` in
Equation 2, `main.tex:393-394`). -/
theorem effDesCostPerKeyBit_bounds :
    (119 : ℝ) < (effDesCostPerKeyBit : ℝ) ∧ (effDesCostPerKeyBit : ℝ) < 120 := by
  unfold effDesCostPerKeyBit
  rw [NNReal.coe_div, effDesCheckCostBytes_eq]
  push_cast
  constructor <;> norm_num

/-- Equation (2) (`\label{DEScosts}`, `main.tex:399-401`): average computational cost in bytes
to brute-force a `k`-bit `DES*` key, `C_DES(k) = 120 * k * 2^(k - 1)`. -/
noncomputable def desCostBytes (k : ℕ) : ℝ≥0 :=
  bruteForceAvgCostApprox (120 * (k : ℝ≥0)) k

/-- Closed form of Equation (2): `desCostBytes k = 120 * k * 2^(k - 1)`. -/
theorem desCostBytes_eq (k : ℕ) :
    desCostBytes k = 120 * (k : ℝ≥0) * (2 : ℝ≥0) ^ (k - 1) := by
  unfold desCostBytes
  exact bruteForceAvgCostApprox_eq (120 * (k : ℝ≥0)) k

/-- Real-valued form of Equation (2). -/
theorem coe_desCostBytes (k : ℕ) :
    (desCostBytes k : ℝ) = 120 * (k : ℝ) * (2 : ℝ) ^ (k - 1) := by
  rw [desCostBytes_eq]
  push_cast
  rfl

/-- `desCostBytes` is strictly increasing in key length `k`. -/
theorem desCostBytes_strictMono : StrictMono desCostBytes := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [← NNReal.coe_lt_coe, coe_desCostBytes, coe_desCostBytes]
  cases k with
  | zero => norm_num
  | succ m =>
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ, mul_comm]
    simp only [Nat.add_sub_cancel]
    rw [hpow]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    push_cast
    nlinarith

/-- For `k ≥ 1`, worst-case `DES*` brute-force cost is exactly twice the average cost
(`main.tex:428`: "120 years on average; 240 years worst case"). -/
theorem desCostBytes_worstCase {k : ℕ} (hk : 1 ≤ k) :
    bruteForceWorstCaseCost (120 * (k : ℝ≥0)) k = 2 * desCostBytes k :=
  bruteForceWorstCaseCost_eq_two_mul_approx (120 * (k : ℝ≥0)) hk

/-- Estimated Triple-DES cost scaling: `360 * k * 2^(k - 1)` bytes (`main.tex:402-403`). -/
noncomputable def tripleDesCostBytes (k : ℕ) : ℝ≥0 :=
  bruteForceAvgCostApprox (360 * (k : ℝ≥0)) k

/-- Triple-DES cost is three times single-DES cost at the same effective key length
(`main.tex:402-403`). -/
theorem tripleDesCostBytes_eq_three_mul (k : ℕ) :
    tripleDesCostBytes k = 3 * desCostBytes k := by
  unfold tripleDesCostBytes desCostBytes
  rw [bruteForceAvgCostApprox_eq, bruteForceAvgCostApprox_eq]
  ring

/-- Efficiency-speedup key-length trade-off for constant per-key cost: improving hardware
efficiency by a factor `ρ ≥ 2^d` permits breaking `d` additional key bits within the same budget
(`main.tex:517-518`). -/
theorem key_length_gain_of_speedup (keyCost : ℝ≥0) {ρ : ℝ≥0} (hρ : 0 < ρ)
    (k d : ℕ) (hgain : (2 : ℝ≥0) ^ d ≤ ρ) :
    bruteForceWorstCaseCost (keyCost / ρ) (k + d) ≤ bruteForceWorstCaseCost keyCost k := by
  rw [bruteForceWorstCaseCost_eq, bruteForceWorstCaseCost_eq, pow_add, div_mul_eq_mul_div,
    div_le_iff₀ hρ]
  calc keyCost * ((2 : ℝ≥0) ^ k * (2 : ℝ≥0) ^ d)
      = (keyCost * (2 : ℝ≥0) ^ k) * (2 : ℝ≥0) ^ d := by ring
    _ ≤ (keyCost * (2 : ℝ≥0) ^ k) * ρ := by gcongr

/-- Efficiency-speedup key-length trade-off for the linear-in-`k` `DES*` model: for `k ≥ 1`, an
efficiency gain `ρ ≥ ((k + d) / k) * 2^d` absorbs `d` extra bits of key length. -/
theorem desCostBytes_key_length_gain {k d : ℕ} (hk : 1 ≤ k) {ρ : ℝ≥0} (hρ : 0 < ρ)
    (hgain : (((k + d : ℕ) : ℝ≥0) / (k : ℝ≥0)) * (2 : ℝ≥0) ^ d ≤ ρ) :
    desCostBytes (k + d) / ρ ≤ desCostBytes k := by
  rw [div_le_iff₀ hρ, desCostBytes_eq, desCostBytes_eq]
  have hkpos : (0 : ℝ≥0) < (k : ℝ≥0) := by exact_mod_cast hk
  have hkd : k + d - 1 = k - 1 + d := Nat.sub_add_comm hk
  rw [hkd, pow_add]
  have hgain' : ((k + d : ℕ) : ℝ≥0) * (2 : ℝ≥0) ^ d ≤ (k : ℝ≥0) * ρ := by
    rwa [div_mul_eq_mul_div, div_le_iff₀ hkpos, mul_comm ρ] at hgain
  calc 120 * ((k + d : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ (k - 1) * (2 : ℝ≥0) ^ d)
      = 120 * (2 : ℝ≥0) ^ (k - 1) * (((k + d : ℕ) : ℝ≥0) * (2 : ℝ≥0) ^ d) := by ring
    _ ≤ 120 * (2 : ℝ≥0) ^ (k - 1) * ((k : ℝ≥0) * ρ) := by gcongr
    _ = 120 * (k : ℝ≥0) * (2 : ℝ≥0) ^ (k - 1) * ρ := by ring

/-! ### Section 2.3.2: GPU Chips, 65k Clusters, Speedup Projection, and Tianhe-1
(`main.tex:405-466`) -/

/-- Dedicated 65,536 (`2^16`) GPU cluster rate based on ATI HD Radeon 5870 chips
(`main.tex:426`). -/
noncomputable def gpuCluster65kRate : ℝ≥0 :=
  atiRadeon5870.clusterRate (2 ^ 16)

/-- Exact aggregate rate of the `2^16` ATI HD Radeon 5870 cluster in bytes/s. -/
theorem coe_gpuCluster65kRate :
    (gpuCluster65kRate : ℝ) = (2 : ℝ) ^ 16 * (18275 * (10 : ℝ) ^ 14) := by
  unfold gpuCluster65kRate ProcessorSpec.clusterRate
  rw [NNReal.coe_mul, atiRadeon5870_resourceRate]
  push_cast
  norm_num

/-- Single ATI HD Radeon 5870 average time to find a 56-bit DES key is between `132` and `133`
seconds (exact `≈ 132.48 s`; paper reports `133 s`, `main.tex:413-414`). -/
theorem gpu_des56_time_bounds :
    (132 : ℝ) < (expectedTimeSeconds (desCostBytes 56) atiRadeon5870.resourceRate : ℝ) ∧
    (expectedTimeSeconds (desCostBytes 56) atiRadeon5870.resourceRate : ℝ) < 133 := by
  rw [coe_expectedTimeSeconds, coe_desCostBytes, atiRadeon5870_resourceRate]
  constructor <;> norm_num

/-- Single ATI HD Radeon 5870 average time to find a 64-bit `DES*` key is between `10` and `11`
hours (exact `≈ 10.77 h`; paper reports "around 11 hours", `main.tex:424-425`). -/
theorem gpu_des64_hours_bounds :
    (10 : ℝ) <
      (expectedTimeSeconds (desCostBytes 64) atiRadeon5870.resourceRate / secondsPerHour : ℝ) ∧
    (expectedTimeSeconds (desCostBytes 64) atiRadeon5870.resourceRate /
      secondsPerHour : ℝ) < 11 := by
  rw [coe_expectedTimeSeconds, coe_desCostBytes, atiRadeon5870_resourceRate, coe_secondsPerHour]
  constructor <;> norm_num

/-- Single ATI HD Radeon 5870 average time to find a 72-bit `DES*` key is strictly less than
`5` months under both 30.5-day and 30-day months (exact `≈ 4.24` / `4.31` months,
`main.tex:425`). -/
theorem gpu_des72_months_lt_five :
    (expectedTimeSeconds (desCostBytes 72) atiRadeon5870.resourceRate /
        secondsPerMonth30_5 : ℝ) < 5 ∧
    (expectedTimeSeconds (desCostBytes 72) atiRadeon5870.resourceRate /
        secondsPerMonth30 : ℝ) < 5 := by
  rw [coe_expectedTimeSeconds, coe_desCostBytes, atiRadeon5870_resourceRate,
    coe_secondsPerMonth30_5, coe_secondsPerMonth30]
  constructor <;> norm_num

/-- A `2^16`-processor GPU cluster finds an 84-bit `DES*` key on average in between `9` and `10`
days (exact `≈ 9.42` days; paper reports "around 10 days", `main.tex:426-427`). -/
theorem cluster65k_des84_days_bounds :
    (9 : ℝ) < (expectedTimeSeconds (desCostBytes 84) gpuCluster65kRate / secondsPerDay : ℝ) ∧
    (expectedTimeSeconds (desCostBytes 84) gpuCluster65kRate / secondsPerDay : ℝ) < 10 := by
  rw [coe_expectedTimeSeconds, coe_desCostBytes, coe_gpuCluster65kRate, coe_secondsPerDay]
  constructor <;> norm_num

/-- A `2^16`-processor GPU cluster finds a 92-bit `DES*` key on average in between `7` and `8`
years (exact `≈ 7.24` years; paper reports "around 8 years", `main.tex:427`). -/
theorem cluster65k_des92_years_bounds :
    (7 : ℝ) < (expectedTimeSeconds (desCostBytes 92) gpuCluster65kRate / secondsPerYear : ℝ) ∧
    (expectedTimeSeconds (desCostBytes 92) gpuCluster65kRate / secondsPerYear : ℝ) < 8 := by
  rw [coe_expectedTimeSeconds, coe_desCostBytes, coe_gpuCluster65kRate, coe_secondsPerYear]
  constructor <;> norm_num

/-- A `2^16`-processor GPU cluster finds a 96-bit `DES*` key on average in between `120` and `121`
years, and in the worst case in between `240` and `242` years (`main.tex:427-428`). -/
theorem cluster65k_des96_years_bounds :
    ((120 : ℝ) < (expectedTimeSeconds (desCostBytes 96) gpuCluster65kRate / secondsPerYear : ℝ) ∧
      (expectedTimeSeconds (desCostBytes 96) gpuCluster65kRate / secondsPerYear : ℝ) < 121) ∧
    ((240 : ℝ) <
        (expectedTimeSeconds (bruteForceWorstCaseCost (120 * 96) 96) gpuCluster65kRate /
          secondsPerYear : ℝ) ∧
      (expectedTimeSeconds (bruteForceWorstCaseCost (120 * 96) 96) gpuCluster65kRate /
          secondsPerYear : ℝ) < 242) := by
  have havg :
      (120 : ℝ) < (expectedTimeSeconds (desCostBytes 96) gpuCluster65kRate / secondsPerYear : ℝ) ∧
      (expectedTimeSeconds (desCostBytes 96) gpuCluster65kRate / secondsPerYear : ℝ) < 121 := by
    rw [coe_expectedTimeSeconds, coe_desCostBytes, coe_gpuCluster65kRate, coe_secondsPerYear]
    constructor <;> norm_num
  have hwc :
      (expectedTimeSeconds (bruteForceWorstCaseCost (120 * 96) 96) gpuCluster65kRate /
          secondsPerYear : ℝ) =
        2 * (expectedTimeSeconds (desCostBytes 96) gpuCluster65kRate / secondsPerYear : ℝ) := by
    have h2 : bruteForceWorstCaseCost (120 * (96 : ℕ)) 96 = 2 * desCostBytes 96 :=
      desCostBytes_worstCase (by omega)
    unfold expectedTimeSeconds
    rw [show bruteForceWorstCaseCost (120 * (96 : ℝ≥0)) 96 = 2 * desCostBytes 96 from by
      simpa using h2]
    push_cast
    ring
  refine ⟨havg, ?_⟩
  rw [hwc]
  constructor <;> linarith [havg.1, havg.2]

/-- Annual hardware progress factor corresponding to `2.6 dB/year`: `10^(2.6 / 10) = 10^(13 / 50)`
(`main.tex:430-431`). -/
noncomputable def annualProgressFactor : ℝ :=
  (10 : ℝ) ^ (13 / 50 : ℝ)

/-- The `2.6 dB/year` hardware progress factor lies strictly between `1.81` and `1.83`
(reported as `≈ 1.82/year`, `main.tex:431`). -/
theorem annualProgressFactor_bounds :
    (181 / 100 : ℝ) < annualProgressFactor ∧ annualProgressFactor < 183 / 100 := by
  have hpow50 : annualProgressFactor ^ 50 = (10 : ℝ) ^ 13 := by
    unfold annualProgressFactor
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  have hpos : 0 ≤ annualProgressFactor := by
    unfold annualProgressFactor
    positivity
  constructor
  · by_contra hle
    push Not at hle
    have h50 : annualProgressFactor ^ 50 ≤ (181 / 100 : ℝ) ^ 50 :=
      pow_le_pow_left₀ hpos hle 50
    rw [hpow50] at h50
    norm_num at h50
  · by_contra hle
    push Not at hle
    have h50 : (183 / 100 : ℝ) ^ 50 ≤ annualProgressFactor ^ 50 :=
      pow_le_pow_left₀ (by norm_num) hle 50
    rw [hpow50] at h50
    norm_num at h50

/-- At `2.6 dB/year`, 7 years is the exact minimal integer number of years needed to exceed a
`60x` speedup: `annualProgressFactor ^ 6 < 60 < annualProgressFactor ^ 7`, bringing the 96-bit
`DES*` average attack time on a `2^16` cluster strictly below `2` years (`main.tex:428-432`). -/
theorem speedup_60x_takes_seven_years :
    annualProgressFactor ^ 6 < 60 ∧
    (60 : ℝ) < annualProgressFactor ^ 7 ∧
    (expectedTimeSeconds (desCostBytes 96) gpuCluster65kRate / secondsPerYear : ℝ) /
      annualProgressFactor ^ 7 < 2 := by
  have hpos : 0 ≤ annualProgressFactor := by
    unfold annualProgressFactor
    positivity
  have h6 : annualProgressFactor ^ 6 < 60 := by
    have hpow25 : (annualProgressFactor ^ 6) ^ 25 = (10 : ℝ) ^ 39 := by
      unfold annualProgressFactor
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    by_contra hle
    push Not at hle
    have h25 : (60 : ℝ) ^ 25 ≤ (annualProgressFactor ^ 6) ^ 25 :=
      pow_le_pow_left₀ (by norm_num) hle 25
    rw [hpow25] at h25
    norm_num at h25
  have h7_65 : (65 : ℝ) < annualProgressFactor ^ 7 := by
    have hpow50 : (annualProgressFactor ^ 7) ^ 50 = (10 : ℝ) ^ 91 := by
      unfold annualProgressFactor
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
      norm_num
    by_contra hle
    push Not at hle
    have h50 : (annualProgressFactor ^ 7) ^ 50 ≤ (65 : ℝ) ^ 50 :=
      pow_le_pow_left₀ (pow_nonneg hpos 7) hle 50
    rw [hpow50] at h50
    norm_num at h50
  have h7 : (60 : ℝ) < annualProgressFactor ^ 7 := lt_trans (by norm_num) h7_65
  refine ⟨h6, h7, ?_⟩
  have h96 : (expectedTimeSeconds (desCostBytes 96) gpuCluster65kRate / secondsPerYear : ℝ) < 121 :=
    cluster65k_des96_years_bounds.1.2
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Intel Xeon E5540 CPU in Tianhe-1: `7.3 × 10^8` transistors at `2.5 GHz` (`main.tex:443-444`). -/
noncomputable def xeonE5540 : ProcessorSpec :=
  ⟨73 * 10 ^ 7, 25 * 10 ^ 8⟩

/-- Intel Xeon E5450 CPU in Tianhe-1: `8.2 × 10^8` transistors at `3 GHz` (`main.tex:444`). -/
noncomputable def xeonE5450 : ProcessorSpec :=
  ⟨82 * 10 ^ 7, 3 * 10 ^ 9⟩

/-- ATI Radeon HD 4870 GPU in Tianhe-1: `9.6 × 10^8` transistors at `650 MHz` (`main.tex:445`). -/
noncomputable def atiRadeon4870 : ProcessorSpec :=
  ⟨96 * 10 ^ 7, 650 * 10 ^ 6⟩

/-- Aggregate computational resource rate of the Tianhe-1 supercomputer: `4096` Xeon E5540 CPUs,
`1024` Xeon E5450 CPUs, and `5120` ATI Radeon HD 4870 GPUs (`main.tex:443-447`). -/
noncomputable def tianhe1Rate : ℝ≥0 :=
  xeonE5540.clusterRate 4096 + xeonE5450.clusterRate 1024 + atiRadeon4870.clusterRate 5120

/-- Tianhe-1 delivers `1.318912 × 10^22` bytes/s (reported as `1.3 × 10^22` bytes/s,
`main.tex:447`). -/
theorem tianhe1Rate_eq :
    (tianhe1Rate : ℝ) = 1318912 * (10 : ℝ) ^ 16 := by
  unfold tianhe1Rate ProcessorSpec.clusterRate ProcessorSpec.resourceRate ProcessorSpec.infoBytes
    xeonE5540 xeonE5450 atiRadeon4870
  push_cast
  norm_num

/-- Using the paper's `1.3 × 10^22` bytes/s Tianhe-1 figure, an 84-bit `DES*` key is found on
average in between `86` and `87` days (reported as `87 days`, `main.tex:447-449`), and using the
exact sum `tianhe1Rate` in between `85` and `86` days. -/
theorem tianhe1_des84_days_bounds :
    ((86 : ℝ) <
        (expectedTimeSeconds (desCostBytes 84) (13 * 10 ^ 21) / secondsPerDay : ℝ) ∧
      (expectedTimeSeconds (desCostBytes 84) (13 * 10 ^ 21) / secondsPerDay : ℝ) < 87) ∧
    ((85 : ℝ) < (expectedTimeSeconds (desCostBytes 84) tianhe1Rate / secondsPerDay : ℝ) ∧
      (expectedTimeSeconds (desCostBytes 84) tianhe1Rate / secondsPerDay : ℝ) < 86) := by
  rw [coe_expectedTimeSeconds, coe_expectedTimeSeconds, coe_desCostBytes, tianhe1Rate_eq,
    coe_secondsPerDay]
  push_cast
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-! ### Section 2.3.3: FPGA vs. General-Purpose CPU (`main.tex:467-565`, Table 2) -/

/-- Cipher throughput in bits per second given `blockBits`, processor frequency `clockHz`, and
`cycles` per block (`main.tex:481-488`). -/
noncomputable def throughputBitsPerSec (blockBits clockHz cycles : ℝ≥0) : ℝ≥0 :=
  blockBits * clockHz / cycles

/-- Computational resources consumed per encrypted or decrypted bit (in bytes/bit):
hardware rate divided by throughput (`main.tex:502-504, 536-553`). -/
noncomputable def bytesPerBit (rateBytesPerSec throughputBps : ℝ≥0) : ℝ≥0 :=
  rateBytesPerSec / throughputBps

/-- Core Duo throughput for 160-bit MQQ encryption (`80,105` cycles at `2.6 GHz`) lies in
`(5.19, 5.20)` Mb/s, and decryption (`6,212` cycles) lies in `(66.9, 67.0)` Mb/s
(`main.tex:481-486`). -/
theorem coreDuo_mqq_throughput_bounds :
    ((519 * (10 : ℝ) ^ 4) < (throughputBitsPerSec 160 intelCoreDuo.clockHz 80105 : ℝ) ∧
      (throughputBitsPerSec 160 intelCoreDuo.clockHz 80105 : ℝ) < 520 * (10 : ℝ) ^ 4) ∧
    ((669 * (10 : ℝ) ^ 5) < (throughputBitsPerSec 160 intelCoreDuo.clockHz 6212 : ℝ) ∧
      (throughputBitsPerSec 160 intelCoreDuo.clockHz 6212 : ℝ) < 670 * (10 : ℝ) ^ 5) := by
  unfold throughputBitsPerSec intelCoreDuo
  push_cast
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Core Duo throughput for 64-bit block 1024-bit RSA encryption (`119,800` cycles at `2.6 GHz`)
lies in `(1.38, 1.39)` Mb/s, and decryption (`2,952,752` cycles) lies in `(56.3, 56.4)` Kb/s
(`main.tex:486-488`). -/
theorem coreDuo_rsa_throughput_bounds :
    ((138 * (10 : ℝ) ^ 4) < (throughputBitsPerSec 64 intelCoreDuo.clockHz 119800 : ℝ) ∧
      (throughputBitsPerSec 64 intelCoreDuo.clockHz 119800 : ℝ) < 139 * (10 : ℝ) ^ 4) ∧
    ((563 * (10 : ℝ) ^ 2) < (throughputBitsPerSec 64 intelCoreDuo.clockHz 2952752 : ℝ) ∧
      (throughputBitsPerSec 64 intelCoreDuo.clockHz 2952752 : ℝ) < 564 * (10 : ℝ) ^ 2) := by
  unfold throughputBitsPerSec intelCoreDuo
  push_cast
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Table 2, Virtex-5 MQQ encryption (`main.tex:498-499, 547, 561-562`): a pipelined 4-FPGA
implementation outputting one 160-bit block per clock cycle (`cycles = 1`) cancels clock frequency
exactly and consumes `27.5 MB` (`27.5 × 10^6` bytes) per bit. -/
theorem virtex5_mqq_enc_bytesPerBit_exact :
    (bytesPerBit (virtex5FX70T_277.clusterRate 4)
      (throughputBitsPerSec 160 virtex5FX70T_277.clockHz 1) : ℝ) = 275 * (10 : ℝ) ^ 5 := by
  unfold bytesPerBit throughputBitsPerSec ProcessorSpec.clusterRate ProcessorSpec.resourceRate
    ProcessorSpec.infoBytes virtex5FX70T_277
  push_cast
  norm_num

/-- Table 2, Core Duo MQQ encryption/decryption and per-core RSA/AES resource costs per bit
(`main.tex:546`): MQQ enc `∈ (145, 146)` GB, MQQ dec `∈ (11.2, 11.4)` GB, RSA enc `∈ (272, 273)` GB,
RSA dec `∈ (6.71, 6.72)` TB, AES-128 `∈ (378, 379)` MB. -/
theorem table2_coreDuo_bytesPerBit_bounds :
    ((145 * (10 : ℝ) ^ 9) <
        (bytesPerBit intelCoreDuo.resourceRate
          (throughputBitsPerSec 160 intelCoreDuo.clockHz 80105) : ℝ) ∧
      (bytesPerBit intelCoreDuo.resourceRate
          (throughputBitsPerSec 160 intelCoreDuo.clockHz 80105) : ℝ) < 146 * (10 : ℝ) ^ 9) ∧
    ((112 * (10 : ℝ) ^ 8) <
        (bytesPerBit intelCoreDuo.resourceRate
          (throughputBitsPerSec 160 intelCoreDuo.clockHz 6212) : ℝ) ∧
      (bytesPerBit intelCoreDuo.resourceRate
          (throughputBitsPerSec 160 intelCoreDuo.clockHz 6212) : ℝ) < 114 * (10 : ℝ) ^ 8) ∧
    ((272 * (10 : ℝ) ^ 9) <
        (bytesPerBit (intelCoreDuo.resourceRate / 2)
          (throughputBitsPerSec 64 intelCoreDuo.clockHz 119800) : ℝ) ∧
      (bytesPerBit (intelCoreDuo.resourceRate / 2)
          (throughputBitsPerSec 64 intelCoreDuo.clockHz 119800) : ℝ) < 273 * (10 : ℝ) ^ 9) ∧
    ((671 * (10 : ℝ) ^ 10) <
        (bytesPerBit (intelCoreDuo.resourceRate / 2)
          (throughputBitsPerSec 64 intelCoreDuo.clockHz 2952752) : ℝ) ∧
      (bytesPerBit (intelCoreDuo.resourceRate / 2)
          (throughputBitsPerSec 64 intelCoreDuo.clockHz 2952752) : ℝ) < 672 * (10 : ℝ) ^ 10) ∧
    ((378 * (10 : ℝ) ^ 6) <
        (bytesPerBit (intelCoreDuo.resourceRate / 2) (10 ^ 9) : ℝ) ∧
      (bytesPerBit (intelCoreDuo.resourceRate / 2) (10 ^ 9) : ℝ) < 379 * (10 : ℝ) ^ 6) := by
  unfold bytesPerBit throughputBitsPerSec ProcessorSpec.resourceRate ProcessorSpec.infoBytes
    intelCoreDuo
  push_cast
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Table 2, Virtex-5 MQQ decryption (`399 Mb/s`), 1024-bit RSA (`40 Kb/s`), and AES-128
(`4.1 Gb/s`) resource costs per bit (`main.tex:499-510, 547`): MQQ dec `∈ (687, 688)` MB,
RSA `∈ (6.90, 6.91)` TB, AES-128 `∈ (67.3, 67.4)` MB. -/
theorem table2_virtex5_bytesPerBit_bounds :
    ((687 * (10 : ℝ) ^ 6) <
        (bytesPerBit virtex5FX70T_249.resourceRate (399 * 10 ^ 6) : ℝ) ∧
      (bytesPerBit virtex5FX70T_249.resourceRate (399 * 10 ^ 6) : ℝ) < 688 * (10 : ℝ) ^ 6) ∧
    ((690 * (10 : ℝ) ^ 10) <
        (bytesPerBit virtex5LX30_251.resourceRate (40 * 10 ^ 3) : ℝ) ∧
      (bytesPerBit virtex5LX30_251.resourceRate (40 * 10 ^ 3) : ℝ) < 691 * (10 : ℝ) ^ 10) ∧
    ((673 * (10 : ℝ) ^ 5) <
        (bytesPerBit virtex5LX30_251.resourceRate (41 * 10 ^ 8) : ℝ) ∧
      (bytesPerBit virtex5LX30_251.resourceRate (41 * 10 ^ 8) : ℝ) < 674 * (10 : ℝ) ^ 5) := by
  unfold bytesPerBit ProcessorSpec.resourceRate ProcessorSpec.infoBytes
    virtex5FX70T_249 virtex5LX30_251
  push_cast
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- CPU-to-FPGA per-bit resource ratio for 160-bit MQQ encryption (`main.tex:514-518`). -/
noncomputable def mqqEncEfficiencyRatio : ℝ≥0 :=
  bytesPerBit intelCoreDuo.resourceRate (throughputBitsPerSec 160 intelCoreDuo.clockHz 80105) /
    bytesPerBit (virtex5FX70T_277.clusterRate 4)
      (throughputBitsPerSec 160 virtex5FX70T_277.clockHz 1)

/-- CPU-to-FPGA per-bit resource ratio for 160-bit MQQ decryption (`main.tex:518-519`). -/
noncomputable def mqqDecEfficiencyRatio : ℝ≥0 :=
  bytesPerBit intelCoreDuo.resourceRate (throughputBitsPerSec 160 intelCoreDuo.clockHz 6212) /
    bytesPerBit virtex5FX70T_249.resourceRate (399 * 10 ^ 6)

/-- Per-core CPU-to-FPGA per-bit resource ratio for AES-128 (`main.tex:556-557`). -/
noncomputable def aesEfficiencyRatio : ℝ≥0 :=
  bytesPerBit (intelCoreDuo.resourceRate / 2) (10 ^ 9) /
    bytesPerBit virtex5LX30_251.resourceRate (41 * 10 ^ 8)

/-- FPGA vs. CPU efficiency ratios (`main.tex:514-519, 556-557`):
- MQQ encryption is `~5300x` (`∈ (5290, 5310)`) more efficient on Virtex-5 than Core Duo,
  exceeding `2^12 = 4096` and yielding `12` additional bits of key length for fixed budget;
- MQQ decryption is `~16x` (`∈ (16, 17)`) more efficient;
- AES-128 is `~5x` (`∈ (5, 6)`) more efficient (per single CPU core). -/
theorem fpga_vs_cpu_efficiency_ratios :
    ((5290 : ℝ) < mqqEncEfficiencyRatio ∧ (mqqEncEfficiencyRatio : ℝ) < 5310 ∧
      (2 : ℝ) ^ 12 < mqqEncEfficiencyRatio) ∧
    ((16 : ℝ) < mqqDecEfficiencyRatio ∧ (mqqDecEfficiencyRatio : ℝ) < 17) ∧
    ((5 : ℝ) < aesEfficiencyRatio ∧ (aesEfficiencyRatio : ℝ) < 6) := by
  unfold mqqEncEfficiencyRatio mqqDecEfficiencyRatio aesEfficiencyRatio
    bytesPerBit throughputBitsPerSec ProcessorSpec.clusterRate ProcessorSpec.resourceRate
    ProcessorSpec.infoBytes intelCoreDuo virtex5FX70T_277 virtex5FX70T_249 virtex5LX30_251
  push_cast
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩⟩

end Papers.arxiv_1003_2123
