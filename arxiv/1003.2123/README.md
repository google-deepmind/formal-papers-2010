# Quantifying Shannon's Work Function for Cryptanalytic Attacks (`arXiv:1003.2123`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of R. J. J. H. van Son, *Quantifying Shannon's Work Function for Cryptanalytic Attacks* (`arXiv:1003.2123`, 2010), verified strictly under standard Lean axioms.

## Source & Attribution

- **Title**: *Quantifying Shannon's Work Function for Cryptanalytic Attacks*
- **Author(s)**: R. J. J. H. van Son
- **Copyright**: Copyright © 2010 R. J. J. H. van Son (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1003.2123 (`arXiv:1003.2123v1`)
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_1003_2123` and are re-exported by `Papers/arxiv_1003_2123.lean`:

| Module | Paper Section(s) | Core Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_1003_2123/CostModel.lean` | §§2.1–2.2, §3 (intro), Eq. (1) | Cumulative cost `C = ∑_{λ=1}^{Λ} I(λ)`, monotonicity, sequential and parallel additivity, `Cslib` `Turing.MultiTapeTM` instantiation, efficient emulation and composability, forward-only run-tape / wait-state play traces, step-by-step budget depletion equivalence, Shannon's work function in `ℝ≥0∞`, infinite-budget universality, and brute-force key-search cost formulas |
| `Papers/arxiv_1003_2123/HardwareModels.lean` | §2.3 (§§2.3.1–2.3.3), Eq. (2), Tables 1–2 | 1-byte-per-transistor hardware model, Table 1 processor rates, EFF DES cracker derivation (`120` B/bit) and `DES*` / Triple-DES scaling, speedup key-length gain, GPU / 65k-cluster / Tianhe-1 attack times, exact 7-year `2.6 dB/year` `60x` speedup threshold, and Table 2 FPGA vs. CPU per-bit resource costs and efficiency ratios |
| `Papers/arxiv_1003_2123/OneTimePad.lean` | §3.1 | Variable-length padded and fixed-length chosen-plaintext OTP challenge games built on `Cslib` perfect secrecy, statistical distance, PRGs, and `CslibFrontier.Crypto.Game`; ideal OTP unwinnability (`workFunction = ⊤`), Bayes-optimal `anomalyGuesser` attaining half statistical distance, uniform-key `iff` characterization, and expanding-PRG vulnerability |
| `Papers/arxiv_1003_2123/DictionaryAttack.lean` | §3.2 | Sorted-table binary search correctness in `k - ε` comparisons, geometric expectation `2^ε` for independent lookups with coverage `2^(-ε)`, exact time-memory cancellation identity for leased-storage key discovery cost, and `k = 56, ε = 6` / 3M-node botnet bounds |
| `Papers/arxiv_1003_2123/TF1Attack.lean` | §3.3, Table 3, Abstract, §4 | Klimov–Shamir TF-1 generator `2w → 1.5w` effective strength reduction, exact `(4/3) · 2^(w/2)` cost ratio, all five rows of Table 3, output-word scan waiting times, the headline `w = 60` (`90`-bit strength) `< 2` years bound, and two-stage scan-then-commission cost dominance |

## Upstream Libraries Reused

- **`Cslib.Computability.Machines.Turing.MultiTape.ConfigBound`**: `Turing.MultiTapeTM`, `Turing.MultiTapeNTM.RunPath.space`, `Turing.MultiTapeNTM.RunsInSpace`, and `Turing.MultiTapeTM.encard_storages_le_pow` instantiate Equation (1) on deterministic multi-tape Turing machine runs.
- **`Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad` & `Basic`**: `EncScheme`, `EncScheme.ofPure`, `otp`, `otp_perfectlySecret`, and `EncScheme.perfectlySecret_iff_ciphertextIndist` establish ideal One-Time Pad challenge unwinnability.
- **`Cslib.Probability.StatisticalDistance`**: scoped `MetricSpace (PMF α)` statistical distance (`dist`, `dist_eq`) characterizes the exact Bayes-optimal advantage of `anomalyGuesser`.
- **`Cslib.Crypto.Primitives.PRG.Basic`**: `PRG.Generator`, `IsExpanding`, `not_secure_zero_of_isExpanding`, and `secure_zero_iff_outputDist_eq_uniform` yield the expanding-PRG OTP vulnerability theorem.
- **`CslibFrontier.Crypto.Game`**: `Game`, `Game.succProbability`, and `Game.guessingAdvantage` model the two-message indistinguishability challenge games.

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1003_2123.*`) |
| :--- | :--- |
| §2.1 Attacker model, 4 move classes, forward-only run tape & wait-state (`L174-248`) | `AttackerMoveKind`, `AttackTrace`, `AttackTrace.runHead_injective_of_strict`, `costModel_nonvacuity_witness` |
| §2.2 Eq. (1) `\label{CostFunction}` & sanity conditions (`L262-291`) | `computationalCost`, `computationalCost_mono_steps`, `computationalCost_add_steps`, `computationalCost_sum_devices`, `computationalCost_const`, `tmComputationalCost_le_of_runsInSpace` |
| §2.2 Efficient emulation (`L264-268`) | `IsEfficientEmulation`, `isEfficientEmulation_refl`, `IsEfficientEmulation.trans`, `computationalCost_blockEmulation_le` |
| §2.2–2.3 Table 1 `\label{TabChipChars}` (`L302-326`) | `ProcessorSpec`, `atiRadeon5870_resourceRate`, `intelCoreDuo_resourceRate`, `virtex5FX70T_249_resourceRate`, `virtex5LX30_251_resourceRate`, `virtex5FX70T_277_resourceRate` |
| §2.3.1 EFF DES cracker & Eq. (2) `\label{DEScosts}` (`L376-404`) | `effDesTransistorsPerUnit_bounds`, `effDesCheckCostBytes_eq`, `effDesCostPerKeyBit_bounds`, `desCostBytes`, `desCostBytes_strictMono`, `desCostBytes_worstCase`, `tripleDesCostBytes_eq_three_mul` |
| §2.3.2 GPU / 65k-cluster `DES*` bounds, `2.6 dB/yr` speedup & Tianhe-1 (`L405-466`) | `gpu_des56_time_bounds`, `gpu_des64_hours_bounds`, `gpu_des72_months_lt_five`, `cluster65k_des84_days_bounds`, `cluster65k_des92_years_bounds`, `cluster65k_des96_years_bounds`, `annualProgressFactor_bounds`, `speedup_60x_takes_seven_years`, `tianhe1Rate_eq`, `tianhe1_des84_days_bounds` |
| §2.3.3 FPGA vs. CPU & Table 2 `\label{TabCompRes}` (`L467-565`) | `coreDuo_mqq_throughput_bounds`, `coreDuo_rsa_throughput_bounds`, `virtex5_mqq_enc_bytesPerBit_exact`, `table2_coreDuo_bytesPerBit_bounds`, `table2_virtex5_bytesPerBit_bounds`, `fpga_vs_cpu_efficiency_ratios`, `key_length_gain_of_speedup`, `desCostBytes_key_length_gain` |
| §3 Budget depletion, Shannon's work function & key-search budgets (`L582-599`) | `remainingBudget`, `remainingBudget_eq_some_iff`, `remainingBudget_isSome_iff`, `workFunction`, `exists_budget_winnable_iff_workFunction_lt_top`, `bruteForceAvgCostExact_eq_mean`, `bruteForceAvgCostExact_eq_approx_add` |
| §3.1 One-Time Pad challenge game & non-uniform / PRNG keys (`L605-652`) | `padToLength`, `otpWithKeyGen`, `encChallengeGame`, `paddedOtpChallengeGame`, `otp_challenge_guessingAdvantage_eq_zero`, `paddedOtp_uniform_guessingAdvantage_eq_zero`, `otp_workFunction_eq_top`, `encChallengeGame_guessingAdvantage_le_half_dist`, `anomalyGuesser_guessingAdvantage_eq_half_dist`, `otpWithKeyGen_unwinnable_iff_uniform`, `otp_expandingPRG_winnable`, `otp_expandingPRG_nonvacuity_witness` |
| §3.2 Dictionary attacks & time-memory trade-offs (`L653-705`) | `binarySearchIndex_spec`, `binarySearchIndex_eq_of_strictMono`, `dictEntries_div_keySpace`, `tsum_geometric_expectedLookups`, `expectedKeyDiscoveryCostBytes_eq`, `expectedKeyDiscoveryCostBytes_ratio_des`, `dict56_eps6_bounds`, `botnet_storage_56_eps6_bounds` |
| §3.3 TF-1 PRNG attack, Table 3 `\label{TabTF-1}` & Abstract 90-bit bound (`L57-59, 706-808, 847-850`) | `tf1_strength_reduction`, `tf1_recovery_cost_vs_intended`, `tf1_wordWidth_strengths`, `tf1_w32_table3_bounds`, `tf1_w48_table3_bounds`, `tf1_w56_table3_bounds`, `tf1_w60_abstract_lt_two_years`, `tf1_w64_table3_bounds`, `twoStageScanThenCommissionCost_lt_alwaysOn` |

## Modeling & Numerical Conventions

- **Exact unrounded inputs**: Where Table 1 displays rounded clock frequencies (`249 MHz`, `277 MHz`) while the body text (`main.tex:499-500`) provides four-digit values (`249.4 MHz`, `276.7 MHz`), the formalization uses the exact prose frequencies, yielding `2.7434 × 10^17` and `3.0437 × 10^17` bytes/s (matching Table 1's `2.74 × 10^17` and `3.04 × 10^17` bytes/s). For pipelined Virtex-5 MQQ encryption (`160` bits per clock cycle on four `1.1 × 10^9`-transistor FPGAs, `main.tex:561-562`), clock frequency cancels identically to give `27.5 MB/bit` exact.
- **Sharp rational/real brackets**: Approximate prose figures (such as `133 s` for 56-bit DES on one ATI HD Radeon 5870, exact `≈ 132.48 s`; `~8 years` for 92-bit `DES*` on a 65k cluster, exact `≈ 7.24 years`) are proved as exact strict inequalities bracketing the unrounded rational quantities.
- **Extended codomain for the work function**: `workFunction` takes values in `ℝ≥0∞` so that unwinnable challenges (such as the ideal One-Time Pad) have work function `⊤` rather than a totalized `0`.
