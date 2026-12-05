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
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dictionary Attacks and Time-Memory Trade-Offs

Formalization of Section 3.2 (`main.tex:653-705`) of R. J. J. H. van Son,
*Quantifying Shannon's Work Function for Cryptanalytic Attacks* (`arXiv:1003.2123`).

## Main definitions

- `Papers.arxiv_1003_2123.binarySearchIndex`: exact binary search over a sorted table of
  `2^d` entries performing `d` comparisons (`main.tex:670-676`).
- `Papers.arxiv_1003_2123.dictEntries`, `dictCoverage`, `dictSizeBits`, `dictSizeBytes`:
  dictionary size `L = 2^(k - ε)`, coverage `2^(-ε)`, and storage `D = 4kL` bits
  (`main.tex:666-675`).
- `Papers.arxiv_1003_2123.dictLookupSteps`, `dictLookupCostBytes`,
  `expectedKeyDiscoveryCostBytes`: lookup and amortized key-discovery costs under the leased
  storage model (`main.tex:678-685`).

## Main results

- `Papers.arxiv_1003_2123.binarySearchIndex_spec`,
  `Papers.arxiv_1003_2123.binarySearchIndex_eq_of_strictMono`:
  correctness of binary search in `d = k - ε` entry comparisons (`3k(k - ε)` bit comparisons).
- `Papers.arxiv_1003_2123.tsum_geometric_expectedLookups`:
  geometric expectation `∑' n, (n + 1) * (1 - p)^n * p = 1 / p` (`2^ε` lookups for `p = 2^(-ε)`).
- `Papers.arxiv_1003_2123.expectedKeyDiscoveryCostBytes_eq`,
  `Papers.arxiv_1003_2123.expectedKeyDiscoveryCostBytes_ratio_des`:
  exact cancellation of `2^ε` showing expected discovery cost scales as
  `stepsPerComp * (k - ε) * k * 2^(k - 1)`.
- `Papers.arxiv_1003_2123.dict56_eps6_bounds`, `botnet_storage_56_eps6_bounds`:
  concrete `k = 56, ε = 6` storage (`~31` PB), lookup cost (`~3.1 × 10^18` bytes), key discovery
  cost (`~2 × 10^20` bytes), and 3-million-node botnet sizing (`main.tex:672-696`).
-/

public section

namespace Papers.arxiv_1003_2123

open scoped NNReal

/-! ### Binary Search Over Ordered Dictionaries of Size `2^d` (`main.tex:666-676`) -/

/-- Binary search index in a sorted table `table : ℕ → α` over `[lo, lo + 2^d)`, performing
exactly `d` order comparisons (`main.tex:670-676`). -/
def binarySearchIndex {α : Type*} [LinearOrder α] (table : ℕ → α) (target : α) :
    ℕ → ℕ → ℕ
  | 0, lo => lo
  | d + 1, lo =>
    let mid := lo + 2 ^ d
    if target < table mid then
      binarySearchIndex table target d lo
    else
      binarySearchIndex table target d mid

/-- The index returned by `binarySearchIndex` always lies within `[lo, lo + 2^d)`. -/
theorem binarySearchIndex_mem_Ico {α : Type*} [LinearOrder α] (table : ℕ → α) (target : α)
    (d lo : ℕ) :
    binarySearchIndex table target d lo ∈ Set.Ico lo (lo + 2 ^ d) := by
  induction d generalizing lo with
  | zero =>
    unfold binarySearchIndex
    simp only [pow_zero, Set.mem_Ico]
    exact ⟨le_rfl, Nat.lt_succ_self lo⟩
  | succ d ih =>
    unfold binarySearchIndex
    dsimp only
    split_ifs
    · have h := ih lo
      exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (by rw [pow_succ]; omega)⟩
    · have h := ih (lo + 2 ^ d)
      exact ⟨le_trans (Nat.le_add_right lo (2 ^ d)) h.1, by have := h.2; rw [pow_succ]; omega⟩

/-- Correctness of binary search on any monotone sorted dictionary of size `2^d`: if `target`
occurs at some index `idx ∈ [lo, lo + 2^d)`, then `binarySearchIndex` returns an index in
`[lo, lo + 2^d)` whose entry equals `target` using `d` comparisons (`main.tex:670-672`). -/
theorem binarySearchIndex_spec {α : Type*} [LinearOrder α] {table : ℕ → α} {target : α}
    {d lo idx : ℕ}
    (hmono : MonotoneOn table (Set.Ico lo (lo + 2 ^ d)))
    (hidx : idx ∈ Set.Ico lo (lo + 2 ^ d))
    (htarget : table idx = target) :
    table (binarySearchIndex table target d lo) = target := by
  induction d generalizing lo idx with
  | zero =>
    unfold binarySearchIndex
    have hEq : idx = lo := by
      simp only [pow_zero, Set.mem_Ico] at hidx
      omega
    rwa [← hEq]
  | succ d ih =>
    unfold binarySearchIndex
    dsimp only
    have hmid_mem : lo + 2 ^ d ∈ Set.Ico lo (lo + 2 ^ (d + 1)) := by
      simp only [Set.mem_Ico, pow_succ]
      have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      omega
    split_ifs with hlt
    · have hidx_lt : idx < lo + 2 ^ d := by
        by_contra hge
        push Not at hge
        have hle := hmono hmid_mem hidx hge
        rw [htarget] at hle
        exact not_lt_of_ge hle hlt
      have hmono_left : MonotoneOn table (Set.Ico lo (lo + 2 ^ d)) :=
        hmono.mono (Set.Ico_subset_Ico_right (by rw [pow_succ]; omega))
      exact ih hmono_left ⟨hidx.1, hidx_lt⟩ htarget
    · have hmono_right : MonotoneOn table (Set.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)) :=
        hmono.mono (Set.Ico_subset_Ico (Nat.le_add_right lo _) (by rw [pow_succ]; omega))
      by_cases hge : lo + 2 ^ d ≤ idx
      · exact ih hmono_right ⟨hge, by have := hidx.2; rw [pow_succ] at this; omega⟩ htarget
      · push Not at hge
        have hle1 : table idx ≤ table (lo + 2 ^ d) := hmono hidx hmid_mem hge.le
        have hle2 : table (lo + 2 ^ d) ≤ target := le_of_not_gt hlt
        have hmid_eq : table (lo + 2 ^ d) = target := le_antisymm hle2 (htarget ▸ hle1)
        exact ih hmono_right ⟨le_rfl, by have := Nat.two_pow_pos d; omega⟩ hmid_eq

/-- On a strictly ordered dictionary (distinct ciphertexts), `binarySearchIndex` recovers the
exact index `idx` in `d` comparisons. -/
theorem binarySearchIndex_eq_of_strictMono {α : Type*} [LinearOrder α] {table : ℕ → α}
    {target : α} {d lo idx : ℕ}
    (hstrict : StrictMonoOn table (Set.Ico lo (lo + 2 ^ d)))
    (hidx : idx ∈ Set.Ico lo (lo + 2 ^ d))
    (htarget : table idx = target) :
    binarySearchIndex table target d lo = idx := by
  have hmem := binarySearchIndex_mem_Ico table target d lo
  have hval := binarySearchIndex_spec hstrict.monotoneOn hidx htarget
  exact hstrict.injOn hmem hidx (hval.trans htarget.symm)

/-! ### Dictionary Size, Coverage, Lookup Cost, and Time-Memory Trade-Off (`main.tex:666-685`) -/

/-- Number of `(Ciphertext, Key)` entries stored in the dictionary: `L = 2^(k - ε)`
(`main.tex:667`). -/
def dictEntries (k ε : ℕ) : ℕ :=
  2 ^ (k - ε)

/-- Fraction of the `2^k` key space covered by the dictionary: `2^(-ε)` (`main.tex:668-669`). -/
noncomputable def dictCoverage (ε : ℕ) : ℝ≥0 :=
  ((2 : ℝ≥0) ^ ε)⁻¹

/-- For `ε ≤ k`, the fraction of keys in the dictionary is `L / 2^k = 2^(-ε)`. -/
theorem dictEntries_div_keySpace {k ε : ℕ} (hε : ε ≤ k) :
    (dictEntries k ε : ℝ≥0) / (2 : ℝ≥0) ^ k = dictCoverage ε := by
  unfold dictEntries dictCoverage
  have hpow : (2 : ℝ≥0) ^ k = (2 : ℝ≥0) ^ (k - ε) * (2 : ℝ≥0) ^ ε := by
    rw [← pow_add, Nat.sub_add_cancel hε]
  push_cast
  rw [hpow, ← div_div, div_self (by positivity : (2 : ℝ≥0) ^ (k - ε) ≠ 0), one_div]

/-- Total dictionary size in bits: `D = 4 * k * L` for `3k`-bit ciphertexts and `k`-bit keys
(`main.tex:667-670`). -/
def dictSizeBits (k ε : ℕ) : ℕ :=
  4 * k * dictEntries k ε

/-- Total dictionary size in bytes: `D / 8` (`main.tex:673-675`). -/
noncomputable def dictSizeBytes (k ε : ℕ) : ℝ≥0 :=
  bitsToBytes (dictSizeBits k ε : ℝ≥0)

/-- Number of computational steps per binary-search lookup: `stepsPerComp * (k - ε)`
(`main.tex:678-679`). -/
def dictLookupSteps (k ε stepsPerComp : ℕ) : ℕ :=
  stepsPerComp * (k - ε)

/-- Maximum bit comparisons for `3k`-bit ciphertexts over `k - ε` binary-search probes
(`main.tex:670-671`). -/
def dictMaxBitComparisons (k ε : ℕ) : ℕ :=
  3 * k * (k - ε)

/-- Average computational cost (in bytes) of a single dictionary lookup under the leased-storage
model (Equation 1 with constant stored memory `D` over `stepsPerComp * (k - ε)` steps,
`main.tex:679-683`). -/
noncomputable def dictLookupCostBytes (k ε stepsPerComp : ℕ) : ℝ≥0 :=
  computationalCost (fun _ ↦ dictSizeBytes k ε) (dictLookupSteps k ε stepsPerComp)

/-- Expected computational cost (in bytes) per discovered key when each lookup succeeds
independently with probability `2^(-ε)` (requiring `2^ε` expected lookups, `main.tex:683-684`). -/
noncomputable def expectedKeyDiscoveryCostBytes (k ε stepsPerComp : ℕ) : ℝ≥0 :=
  (2 : ℝ≥0) ^ ε * dictLookupCostBytes k ε stepsPerComp

/-- Geometric expectation: if each independent dictionary lookup hits a stored key with
probability `p ∈ (0, 1]`, the expected number of lookups until the first hit is `1 / p`. -/
theorem tsum_geometric_expectedLookups {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (1 - p) ^ n * p) = 1 / p := by
  have hnorm : ‖(1 - p : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have h1 : HasSum (fun n : ℕ ↦ (1 - p) ^ n) (1 - (1 - p))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hnorm
  have h2 : HasSum (fun n : ℕ ↦ (n : ℝ) * (1 - p) ^ n) ((1 - p) / (1 - (1 - p)) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hadd : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (1 - p) ^ n)
      ((1 - p) / (1 - (1 - p)) ^ 2 + (1 - (1 - p))⁻¹) := by
    simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using h2.add h1
  have hmul : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (1 - p) ^ n * p)
      (((1 - p) / (1 - (1 - p)) ^ 2 + (1 - (1 - p))⁻¹) * p) :=
    hadd.mul_right p
  rw [hmul.tsum_eq]
  have hpne : p ≠ 0 := hp0.ne'
  have hsub : 1 - (1 - p) = p := by ring
  rw [hsub]
  field_simp [hpne]
  ring

/-- For coverage `p = 2^(-ε)`, the expected number of lookups until a key is found is `2^ε`. -/
theorem tsum_geometric_expectedLookups_pow_two (ε : ℕ) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * (1 - (dictCoverage ε : ℝ)) ^ n * (dictCoverage ε : ℝ)) =
      (2 : ℝ) ^ ε := by
  have hp0 : (0 : ℝ) < (dictCoverage ε : ℝ) := by
    unfold dictCoverage
    push_cast
    positivity
  have hp1 : (dictCoverage ε : ℝ) ≤ 1 := by
    unfold dictCoverage
    push_cast
    rw [inv_le_one₀ (by positivity)]
    exact one_le_pow₀ (by norm_num)
  rw [tsum_geometric_expectedLookups hp0 hp1]
  unfold dictCoverage
  push_cast
  rw [one_div, inv_inv]

/-- Closed form of `dictSizeBytes`: `k * 2^(k - ε) / 2` bytes. -/
theorem dictSizeBytes_eq (k ε : ℕ) :
    (dictSizeBytes k ε : ℝ) = (k : ℝ) * (2 : ℝ) ^ (k - ε) / 2 := by
  unfold dictSizeBytes dictSizeBits dictEntries
  rw [bitsToBytes_eq]
  push_cast
  ring

/-- Closed form of single-lookup cost: `stepsPerComp * (k - ε) * dictSizeBytes k ε`. -/
theorem dictLookupCostBytes_eq (k ε stepsPerComp : ℕ) :
    dictLookupCostBytes k ε stepsPerComp =
      ((stepsPerComp * (k - ε) : ℕ) : ℝ≥0) * dictSizeBytes k ε := by
  unfold dictLookupCostBytes dictLookupSteps
  exact computationalCost_const (dictSizeBytes k ε) (stepsPerComp * (k - ε))

/-- Time-memory trade-off cancellation identity: for `1 ≤ k` and `ε ≤ k`, the `2^ε` expected
lookups cancel the `2^(-ε)` dictionary shrinkage, giving expected key-discovery cost
`stepsPerComp * (k - ε) * k * 2^(k - 1)` bytes. -/
theorem expectedKeyDiscoveryCostBytes_eq {k ε : ℕ} (hk : 1 ≤ k) (hε : ε ≤ k)
    (stepsPerComp : ℕ) :
    expectedKeyDiscoveryCostBytes k ε stepsPerComp =
      ((stepsPerComp * (k - ε) : ℕ) : ℝ≥0) * (k : ℝ≥0) * (2 : ℝ≥0) ^ (k - 1) := by
  apply NNReal.coe_injective
  unfold expectedKeyDiscoveryCostBytes
  rw [dictLookupCostBytes_eq, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow,
    NNReal.coe_ofNat, NNReal.coe_natCast, dictSizeBytes_eq]
  rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat]
  have hpow : (2 : ℝ) ^ ε * (2 : ℝ) ^ (k - ε) = 2 * (2 : ℝ) ^ (k - 1) := by
    rw [← pow_add, Nat.add_sub_of_le hε]
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  calc (2 : ℝ) ^ ε * (((stepsPerComp * (k - ε) : ℕ) : ℝ) *
          ((k : ℝ) * (2 : ℝ) ^ (k - ε) / 2))
      = ((stepsPerComp * (k - ε) : ℕ) : ℝ) * (k : ℝ) *
          ((2 : ℝ) ^ ε * (2 : ℝ) ^ (k - ε)) / 2 := by ring
    _ = ((stepsPerComp * (k - ε) : ℕ) : ℝ) * (k : ℝ) *
          (2 * (2 : ℝ) ^ (k - 1)) / 2 := by rw [hpow]
    _ = ((stepsPerComp * (k - ε) : ℕ) : ℝ) * (k : ℝ) * (2 : ℝ) ^ (k - 1) := by ring

/-- Exact comparison with Equation (2) brute-force `DES*` cost:
`120 * expectedKeyDiscoveryCostBytes k ε stepsPerComp = stepsPerComp * (k - ε) * desCostBytes k`. -/
theorem expectedKeyDiscoveryCostBytes_ratio_des {k ε : ℕ} (hk : 1 ≤ k) (hε : ε ≤ k)
    (stepsPerComp : ℕ) :
    120 * expectedKeyDiscoveryCostBytes k ε stepsPerComp =
      ((stepsPerComp * (k - ε) : ℕ) : ℝ≥0) * desCostBytes k := by
  rw [expectedKeyDiscoveryCostBytes_eq hk hε stepsPerComp, desCostBytes_eq]
  ring

/-! ### Concrete `k = 56, ε = 6` Example and Botnet Storage Analysis (`main.tex:672-696`) -/

/-- Concrete `k = 56, ε = 6` dictionary parameters (`main.tex:672-685`):
- `100` steps per lookup at `2` steps per comparison (`50` comparisons);
- `D ∈ (2.5 × 10^17, 2.53 × 10^17)` bits and `∈ (3.1 × 10^16, 3.16 × 10^16)` bytes (`~31` PB);
- average lookup cost `∈ (3.1 × 10^18, 3.16 × 10^18)` bytes;
- average discovered-key cost `∈ (2.0 × 10^20, 2.02 × 10^20)` bytes. -/
theorem dict56_eps6_bounds :
    dictLookupSteps 56 6 2 = 100 ∧
    (25 * (10 : ℝ) ^ 16 < (dictSizeBits 56 6 : ℝ) ∧
      (dictSizeBits 56 6 : ℝ) < 253 * (10 : ℝ) ^ 15) ∧
    (31 * (10 : ℝ) ^ 15 < (dictSizeBytes 56 6 : ℝ) ∧
      (dictSizeBytes 56 6 : ℝ) < 316 * (10 : ℝ) ^ 14) ∧
    (31 * (10 : ℝ) ^ 17 < (dictLookupCostBytes 56 6 2 : ℝ) ∧
      (dictLookupCostBytes 56 6 2 : ℝ) < 316 * (10 : ℝ) ^ 16) ∧
    (20 * (10 : ℝ) ^ 19 < (expectedKeyDiscoveryCostBytes 56 6 2 : ℝ) ∧
      (expectedKeyDiscoveryCostBytes 56 6 2 : ℝ) < 202 * (10 : ℝ) ^ 18) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · unfold dictSizeBits dictEntries
    push_cast
    constructor <;> norm_num
  · rw [dictSizeBytes_eq]
    constructor <;> norm_num
  · rw [dictLookupCostBytes_eq, NNReal.coe_mul, dictSizeBytes_eq]
    push_cast
    constructor <;> norm_num
  · rw [expectedKeyDiscoveryCostBytes_eq (by omega) (by omega) 2]
    push_cast
    constructor <;> norm_num

/-- Botnet storage sizing for the `k = 56, ε = 6` dictionary (`main.tex:690-696`):
at `10 GB` (`10^10` bytes) per compromised computer, the dictionary requires between `3.1` and
`3.2` million nodes (paper: "some 3 million compromised computers"), and at `$15` per node,
`3` million nodes cost `$45` million. -/
theorem botnet_storage_56_eps6_bounds :
    (31 * (10 : ℝ) ^ 5 < (dictSizeBytes 56 6 : ℝ) / (10 : ℝ) ^ 10 ∧
      (dictSizeBytes 56 6 : ℝ) / (10 : ℝ) ^ 10 < 32 * (10 : ℝ) ^ 5) ∧
    3 * 10 ^ 6 * 15 = 45 * 10 ^ 6 := by
  rw [dictSizeBytes_eq]
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

end Papers.arxiv_1003_2123
