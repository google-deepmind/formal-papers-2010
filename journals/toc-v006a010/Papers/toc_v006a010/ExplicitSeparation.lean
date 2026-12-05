module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gavinsky Alexander A. Sherstov, "A
   Separation of NP and coNP in Multiparty Communication Complexity", toc-v006a010, DOI:
   https://doi.org/10.4086/toc.2010.v006a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.toc_v006a010.Defs
public import Papers.toc_v006a010.Discrepancy
public import Papers.toc_v006a010.DualAndPattern
public import Papers.toc_v006a010.ExplicitDiscrepancy
public import Papers.toc_v006a010.NonExplicitSeparation
public import Papers.toc_v006a010.SmallBiasGenerator
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Multiparty Separation of NP, coNP, and MA (Theorem 1.1)

This module combines the computable `r`-wise small-bias generator (`SmallBiasGenerator.lean`),
the derandomized discrepancy bound (`ExplicitDiscrepancy.lean`), the dual polynomial for `OR_m`
(`DualAndPattern.lean`), and the generalized discrepancy method for Merlin–Arthur protocols
(`Discrepancy.lean`) to prove Theorem 1.1 of Gavinsky and Sherstov (2010) (`paper.md:30-45`,
`paper.md:488-503`) completely under standard Lean axioms.

## Main results

* `Papers.«toc-v006a010».theorem_1_1`: for every `ε > 0`, explicit computable `k`-party functions
  (`2 ≤ k ≤ (1 - ε) log₂ n`) with `coNondetComplexity F ≤ Nat.clog 2 n + 2` and
  `maComplexityStd F ≥ c * n ^ δ`.
* `Papers.«toc-v006a010».theorem_1_1_classes`: explicit computable family witnessing
  `coNP_k^{cc} ⊈ MA_k^{cc}`, `NP_k^{cc} ≠ coNP_k^{cc}`, and `coNP_k^{cc} ⊈ BPP_k^{cc}`.
* `Papers.«toc-v006a010».witness_main_separation_nonvacuous`: unconditional non-degenerate joint
  non-vacuity witness for the main separation theorems.
-/

public section

namespace Papers.toc_v006a010

open Finset Function Cslib Cslib.BitString Cslib.Communication Cslib.Probability
open scoped BigOperators

/-! ### Theorem 1.1: Explicit Separation of NP, coNP, and MA -/

/-- Parameter choice lemma for Theorem 1.1: for every `ε > 0`, there exist `a ≥ 8` and `N₀` such
that for all `n ≥ N₀` and `k₀` with `k₀ + 2 ≤ (1 - ε) log₂ n`, the explicit parameters
`m = explicitM a n` and `ℓ = explicitEll a n` satisfy every numerical hypothesis of
`explicitSep_discrepancy_le`. -/
private theorem explicitSep_params_valid {ε : ℝ} (hε : 0 < ε) :
    ∃ (a N₀ : ℕ), 8 ≤ a ∧
      ∀ n ≥ N₀, ∀ k₀ : ℕ, ((k₀ + 2 : ℕ) : ℝ) ≤ (1 - ε) * Real.logb 2 n →
        let m := explicitM a n
        let ℓ := explicitEll a n
        let γ : ℝ := (1 : ℝ) / (a : ℝ)
        64 ≤ n ∧ (4000 : ℝ) ≤ (n : ℝ) ^ γ ∧ (n : ℝ) ^ γ / 4 ≤ (m : ℝ) ∧ 1000 ≤ m ∧
          m * 2 ^ ℓ ≤ n ∧ 16 * Real.exp 1 * (m : ℝ) * (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ ℓ ∧
          (m : ℝ) * (2 : ℝ) ^ (k₀ + 1) ≤ (n : ℝ) / 64 ∧
          (k₀ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (m * 2 ^ (k₀ + 1) - m) ≤
            (2 : ℝ) ^ (-(n : ℝ) / 4) ∧
          (2 : ℝ) ^ (m * 2 ^ (k₀ + 1)) * Real.sqrt ((2 : ℝ) ^ (2 ^ k₀ * (m * ℓ))) *
            ((2 ^ k₀ * (m * ℓ) * genFieldDeg k₀ m ℓ n : ℝ) / (2 : ℝ) ^ (n / 2)) ≤
            (2 : ℝ) ^ (-(n : ℝ) / 4) := by
  let a : ℕ := max 8 (Nat.ceil (8 / ε))
  have ha8 : 8 ≤ a := le_max_left 8 _
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have h1a_le_eps : (1 : ℝ) / (a : ℝ) ≤ ε / 8 := by
    have hceil : 8 / ε ≤ (a : ℝ) := (Nat.le_ceil (8 / ε)).trans (by exact_mod_cast le_max_right 8 _)
    rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 8)]
    have := (div_le_iff₀ hε).mp hceil
    linarith
  set γ : ℝ := (1 : ℝ) / (a : ℝ)
  have hγ_pos : 0 < γ := by positivity
  have hγ_le_8 : γ ≤ 1 / 8 := by
    rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 8)]
    have ha8R : (8 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha8
    linarith
  have hexp_gap : 0 < ε - 2 * γ := by linarith
  have hlim_gap : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (ε - 2 * γ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hexp_gap).comp tendsto_natCast_atTop_atTop
  have hlim_γ : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ γ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
  have hlim_log : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (ε - 2 * γ))
      Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hexp_gap).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlim_gap.eventually_ge_atTop (64 * Real.exp 1))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hlim_γ.eventually_ge_atTop 4000)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    (hlim_log.eventually (gt_mem_nhds (by have := Real.log_pos one_lt_two; positivity :
      (0 : ℝ) < Real.log 2 / 64)))
  let N₄ : ℕ := 16 * 128 ^ 4
  let N₀ := max (max N₁ N₂) (max N₃ (max N₄ 64))
  refine ⟨a, N₀, ha8, fun n hn k₀ hk_ub => ?_⟩
  dsimp only
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : N₄ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) hn)
  have hn64 : 64 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set m := explicitM a n
  set ℓ := explicitEll a n
  set K : ℕ := 2 ^ (k₀ + 1)
  set K₀ : ℕ := 2 ^ k₀
  have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    calc (Nat.log 2 n : ℝ) = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 n) := by
          rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le one_lt_two (by positivity) hpow
  have hlog_ge : Real.logb 2 n - 1 ≤ (Nat.log 2 n : ℝ) := by
    have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
    have hle := Real.logb_le_logb_of_le one_lt_two hn_pos hlt.le
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hle
    push_cast at hle; linarith
  have hm_le_nγ : (m : ℝ) ≤ (n : ℝ) ^ γ := by
    have hdiv : ((Nat.log 2 n / a : ℕ) : ℝ) ≤ γ * Real.logb 2 n := by
      have h1 : ((Nat.log 2 n / a : ℕ) : ℝ) * (a : ℝ) ≤ (Nat.log 2 n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (Nat.log 2 n) a
      rw [show γ * Real.logb 2 n = Real.logb 2 n / (a : ℝ) by simp [γ, div_eq_mul_inv, mul_comm]]
      rw [le_div_iff₀ ha_pos]; linarith
    calc (m : ℝ) = (2 : ℝ) ^ ((Nat.log 2 n / a : ℕ) : ℝ) := by
          simp only [m, explicitM_eq, Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ (γ * Real.logb 2 n) := Real.rpow_le_rpow_of_exponent_le one_le_two hdiv
      _ = ((2 : ℝ) ^ Real.logb 2 n) ^ γ := by rw [mul_comm, Real.rpow_mul zero_le_two]
      _ = (n : ℝ) ^ γ := by rw [Real.rpow_logb zero_lt_two (by norm_num) hn_pos]
  have hm_ge_quarter : (n : ℝ) ^ γ / 4 ≤ (m : ℝ) := by
    have hdiv : γ * Real.logb 2 n - 2 ≤ ((Nat.log 2 n / a : ℕ) : ℝ) := by
      have hrem : Nat.log 2 n < (Nat.log 2 n / a + 1) * a := by
        have := Nat.div_add_mod (Nat.log 2 n) a
        have := Nat.mod_lt (Nat.log 2 n) (by omega : 0 < a)
        nlinarith
      have hremR : (Nat.log 2 n : ℝ) ≤ ((Nat.log 2 n / a : ℕ) : ℝ) * (a : ℝ) + (a : ℝ) := by
        have : ((Nat.log 2 n : ℕ) : ℝ) ≤ (((Nat.log 2 n / a + 1) * a : ℕ) : ℝ) :=
          by exact_mod_cast hrem.le
        push_cast at this; linarith
      have : γ * Real.logb 2 n = Real.logb 2 n / (a : ℝ) := by simp [γ, div_eq_mul_inv, mul_comm]
      rw [this, sub_le_iff_le_add, div_le_iff₀ ha_pos]
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      nlinarith
    calc (n : ℝ) ^ γ / 4 = (2 : ℝ) ^ (γ * Real.logb 2 n - 2) := by
          rw [Real.rpow_sub zero_lt_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
            mul_comm γ, Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) hn_pos]
      _ ≤ (2 : ℝ) ^ ((Nat.log 2 n / a : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hdiv
      _ = (m : ℝ) := by simp only [m, explicitM_eq, Real.rpow_natCast]; push_cast; rfl
  have hm_ge1000 : 1000 ≤ m := by
    have : (1000 : ℝ) ≤ (m : ℝ) := by linarith [hN₂ n hn2]
    exact_mod_cast this
  have h2K_le : (K : ℝ) ≤ (n : ℝ) ^ (1 - ε) := by
    have hk1 : ((k₀ + 1 : ℕ) : ℝ) ≤ (1 - ε) * Real.logb 2 n := by
      have : ((k₀ + 1 : ℕ) : ℝ) ≤ ((k₀ + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    calc (K : ℝ) = (2 : ℝ) ^ ((k₀ + 1 : ℕ) : ℝ) := by
          simp only [K, Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ ((1 - ε) * Real.logb 2 n) := Real.rpow_le_rpow_of_exponent_le one_le_two hk1
      _ = ((2 : ℝ) ^ Real.logb 2 n) ^ (1 - ε) := by rw [mul_comm, Real.rpow_mul zero_le_two]
      _ = (n : ℝ) ^ (1 - ε) := by rw [Real.rpow_logb zero_lt_two (by norm_num) hn_pos]
  have hcond_n : 64 * Real.exp 1 * (m : ℝ) ^ 2 * (K : ℝ) ≤ (n : ℝ) := by
    have h1 : 64 * Real.exp 1 ≤ (n : ℝ) ^ (ε - 2 * γ) := hN₁ n hn1
    have h2 : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * γ) := by
      calc (m : ℝ) ^ 2 ≤ ((n : ℝ) ^ γ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le_nγ 2
        _ = (n : ℝ) ^ (2 * γ) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; ring_nf
    calc 64 * Real.exp 1 * (m : ℝ) ^ 2 * (K : ℝ)
        ≤ (n : ℝ) ^ (ε - 2 * γ) * (n : ℝ) ^ (2 * γ) * (n : ℝ) ^ (1 - ε) := by gcongr
      _ = (n : ℝ) ^ ((ε - 2 * γ) + 2 * γ + (1 - ε)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ = (n : ℝ) := by norm_num
  have hm_lt_n : m < n := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have h1 : 128 * (m : ℝ) ≤ 64 * Real.exp 1 * (m : ℝ) ^ 2 := by nlinarith only [he2, hm1]
    have h2 : 128 * (m : ℝ) ≤ 64 * Real.exp 1 * (m : ℝ) ^ 2 * (K : ℝ) := by
      nlinarith only [h1, hK1, hm1]
    exact_mod_cast (by linarith : (m : ℝ) < (n : ℝ))
  have hfit : m * 2 ^ ℓ ≤ n := by
    have h1 : 2 ^ ℓ ≤ n / m := Nat.pow_log_le_self 2 (Nat.div_pos hm_lt_n.le (by omega)).ne'
    exact (Nat.mul_le_mul_left m h1).trans (Nat.mul_div_le n m)
  have h2ell_ge : (n : ℝ) / (4 * (m : ℝ)) ≤ (2 : ℝ) ^ ℓ := by
    have hlt : n / m < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self one_lt_two (n / m)
    have hdiv_ge : n < m * (n / m + 1) := by
      have := Nat.div_add_mod n m
      have := Nat.mod_lt n (by omega : 0 < m)
      nlinarith
    have h2 : n < m * (2 * 2 ^ ℓ) := by
      have : n / m + 1 ≤ 2 ^ (ℓ + 1) := hlt
      rw [pow_succ'] at this
      exact lt_of_lt_of_le hdiv_ge (Nat.mul_le_mul_left m this)
    have h2R : (n : ℝ) ≤ (m : ℝ) * (2 * (2 : ℝ) ^ ℓ) := by exact_mod_cast h2.le
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hblk : 16 * Real.exp 1 * (m : ℝ) * (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ ℓ := by
    have h1 : 16 * Real.exp 1 * (m : ℝ) * (K : ℝ) ≤ (n : ℝ) / (4 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h1' : 16 * Real.exp 1 * (m : ℝ) * (2 : ℝ) ^ (k₀ + 1) ≤ (n : ℝ) / (4 * (m : ℝ)) := by
      simpa [K] using h1
    exact h1'.trans h2ell_ge
  have hmK_le : (m : ℝ) * (K : ℝ) ≤ (n : ℝ) / 64 := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
    have h1 : 128 * (m : ℝ) ≤ 64 * Real.exp 1 * (m : ℝ) ^ 2 := by nlinarith only [he2, hm1]
    have h2 := mul_le_mul_of_nonneg_right h1 hK0
    linarith
  have hbad_bound : (k₀ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (m * 2 ^ (k₀ + 1) - m) ≤
      (2 : ℝ) ^ (-(n : ℝ) / 4) := by
    have hk0_le_n : (k₀ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 16) := by
      have h1 : (k₀ : ℝ) ≤ (K : ℝ) := by
        have : k₀ ≤ 2 ^ k₀ := Nat.lt_two_pow_self.le
        have : 2 ^ k₀ ≤ K := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k₀)
        exact_mod_cast (this.trans' ‹k₀ ≤ 2 ^ k₀›)
      have h2 : (K : ℝ) ≤ (n : ℝ) / 64 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        nlinarith only [hm1, hmK_le, hn_pos]
      calc (k₀ : ℝ) ≤ (2 : ℝ) ^ k₀ := by exact_mod_cast Nat.lt_two_pow_self.le
        _ = (2 : ℝ) ^ (k₀ : ℝ) := (Real.rpow_natCast 2 k₀).symm
        _ ≤ (2 : ℝ) ^ ((n : ℝ) / 16) := Real.rpow_le_rpow_of_exponent_le one_le_two
            (by linarith only [h1, h2, hn_pos])
    have hmKm_le : ((m * 2 ^ (k₀ + 1) - m : ℕ) : ℝ) ≤ (n : ℝ) / 64 := by
      have : ((m * K - m : ℕ) : ℝ) ≤ (m : ℝ) * (K : ℝ) := by
        exact_mod_cast Nat.sub_le (m * K) m
      linarith only [this, hmK_le]
    calc (k₀ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (m * 2 ^ (k₀ + 1) - m)
        = (k₀ : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((m * 2 ^ (k₀ + 1) - m : ℕ) : ℝ) := by
          rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, Real.rpow_natCast, zpow_neg,
            zpow_natCast]
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 16) * (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) / 64) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hk0_le_n (by positivity))
            (Real.rpow_le_rpow_of_exponent_le one_le_two hmKm_le) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((n : ℝ) / 16 + -(n : ℝ) + (n : ℝ) / 64) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 4) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hn_pos])
  have hprg_bound :
      (2 : ℝ) ^ (m * 2 ^ (k₀ + 1)) * Real.sqrt ((2 : ℝ) ^ (2 ^ k₀ * (m * ℓ))) *
        ((2 ^ k₀ * (m * ℓ) * genFieldDeg k₀ m ℓ n : ℝ) / (2 : ℝ) ^ (n / 2)) ≤
      (2 : ℝ) ^ (-(n : ℝ) / 4) := by
    have hℓ_le_log : (ℓ : ℝ) ≤ Real.logb 2 n := by
      have h1 : ℓ ≤ Nat.log 2 n := Nat.log_mono_right (Nat.div_le_self n m)
      exact (by exact_mod_cast h1 : (ℓ : ℝ) ≤ (Nat.log 2 n : ℝ)).trans hlog_le
    have hr_le : ((2 ^ k₀ * (m * ℓ) : ℕ) : ℝ) ≤ (n : ℝ) / 64 := by
      have hlog_small : Real.logb 2 n ≤ (n : ℝ) ^ (ε - 2 * γ) / 64 := by
        have hlt := hN₃ n hn3
        have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have h1 : Real.log (n : ℝ) < Real.log 2 / 64 * (n : ℝ) ^ (ε - 2 * γ) :=
          (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hlt
        rw [Real.logb, div_le_iff₀ hl2]
        linarith only [h1]
      have hK0_le : ((2 ^ k₀ : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - ε) := by
        have : (2 ^ k₀ : ℕ) ≤ K := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k₀)
        exact (by exact_mod_cast this : ((2 ^ k₀ : ℕ) : ℝ) ≤ (K : ℝ)).trans h2K_le
      have hm_le2 : (m : ℝ) ≤ (n : ℝ) ^ (2 * γ) := by
        have h1 : (n : ℝ) ^ γ ≤ (n : ℝ) ^ (2 * γ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
        linarith only [hm_le_nγ, h1]
      calc ((2 ^ k₀ * (m * ℓ) : ℕ) : ℝ) = ((2 ^ k₀ : ℕ) : ℝ) * (m : ℝ) * (ℓ : ℝ) := by
            push_cast; ring
        _ ≤ (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ (2 * γ) * ((n : ℝ) ^ (ε - 2 * γ) / 64) := by
            gcongr; exact hℓ_le_log.trans hlog_small
        _ = (n : ℝ) ^ ((1 - ε) + 2 * γ + (ε - 2 * γ)) / 64 := by
            rw [← Real.rpow_add hn_pos, ← mul_div_assoc, ← Real.rpow_add hn_pos]
        _ = (n : ℝ) / 64 := by norm_num
    have hrq_le_n3 : (2 ^ k₀ * (m * ℓ) * genFieldDeg k₀ m ℓ n : ℝ) ≤ (n : ℝ) ^ 3 := by
      have hr_le_n : ((2 ^ k₀ * (m * ℓ) : ℕ) : ℝ) ≤ (n : ℝ) := by linarith only [hr_le, hn_pos]
      have hq_le_n2 : (genFieldDeg k₀ m ℓ n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hk0_le_n : k₀ ≤ n := by
          have : (k₀ : ℝ) ≤ (n : ℝ) := by
            have hkK : (k₀ : ℝ) ≤ (K : ℝ) := by
              have : k₀ ≤ 2 ^ k₀ := Nat.lt_two_pow_self.le
              have : 2 ^ k₀ ≤ K := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k₀)
              exact_mod_cast (this.trans' ‹k₀ ≤ 2 ^ k₀›)
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
            nlinarith only [hkK, hm1, hmK_le, hn_pos]
          exact_mod_cast this
        have hclog_le : Nat.clog 2 (m * ℓ + 1) ≤ n := by
          have hmℓ_le : m * ℓ ≤ n := by
            have : ((m * ℓ : ℕ) : ℝ) ≤ ((2 ^ k₀ * (m * ℓ) : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_mul_of_pos_left (m * ℓ) (Nat.two_pow_pos k₀)
            exact_mod_cast (this.trans hr_le_n)
          have h2n : m * ℓ + 1 ≤ 2 ^ n :=
            (Nat.add_le_add_right hmℓ_le 1).trans (by
              have := Nat.lt_two_pow_self (n := n); omega)
          exact (Nat.clog_le_iff_le_pow one_lt_two).mpr h2n
        have hq_nat : genFieldDeg k₀ m ℓ n ≤ n * n := by
          rw [genFieldDeg_eq]
          have hk0_lt : k₀ + 2 ≤ n := by
            have hlog_nn : 0 ≤ Real.logb 2 n :=
              Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
            have hk2_log : ((k₀ + 2 : ℕ) : ℝ) ≤ Real.logb 2 n := by
              nlinarith only [hk_ub, hε, hlog_nn]
            have hlog_lt : Real.logb 2 n ≤ (n : ℝ) := by
              have hlt2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by
                exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
              have hle := Real.logb_le_logb_of_le one_lt_two hn_pos hlt2n
              rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hle
              exact hle
            exact_mod_cast (hk2_log.trans hlog_lt)
          have h1 : k₀ * n + n + 1 ≤ (k₀ + 2) * n := by nlinarith only [hn64]
          have h2 : (k₀ + 2) * n ≤ n * n := Nat.mul_le_mul_right n hk0_lt
          omega
        simpa [sq] using (by exact_mod_cast hq_nat : (genFieldDeg k₀ m ℓ n : ℝ) ≤ ((n * n : ℕ) : ℝ))
      have hr_cast : (2 ^ k₀ * (m * ℓ) : ℝ) = ((2 ^ k₀ * (m * ℓ) : ℕ) : ℝ) := by push_cast; rfl
      rw [hr_cast]
      calc ((2 ^ k₀ * (m * ℓ) : ℕ) : ℝ) * (genFieldDeg k₀ m ℓ n : ℝ)
          ≤ (n : ℝ) * (n : ℝ) ^ 2 := mul_le_mul hr_le_n hq_le_n2 (Nat.cast_nonneg _) hn_pos.le
        _ = (n : ℝ) ^ 3 := by ring
    have hn3_le : (n : ℝ) ^ 3 ≤ (1 / 16 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 16) := by
      let t : ℕ := n / 64
      have ht_pos : 1 ≤ t := by omega
      have h4t_le : ((4 * t : ℕ) : ℝ) ≤ (n : ℝ) / 16 := by
        have : (64 * t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 64 * t ≤ n)
        push_cast; linarith only [this]
      have hn_le_128t : (n : ℝ) ≤ 128 * (t : ℝ) := by
        exact_mod_cast (by omega : n ≤ 128 * t)
      have ht4_le : (t : ℝ) ^ 4 ≤ (2 : ℝ) ^ ((n : ℝ) / 16) := by
        calc (t : ℝ) ^ 4 ≤ ((2 : ℝ) ^ t) ^ 4 :=
              pow_le_pow_left₀ (Nat.cast_nonneg t) (by exact_mod_cast Nat.lt_two_pow_self.le) 4
          _ = (2 : ℝ) ^ ((4 * t : ℕ) : ℝ) := by
              rw [← pow_mul, mul_comm t 4, Real.rpow_natCast]
          _ ≤ (2 : ℝ) ^ ((n : ℝ) / 16) := Real.rpow_le_rpow_of_exponent_le one_le_two h4t_le
      have hn4_le : (n : ℝ) ^ 4 ≤ (128 : ℝ) ^ 4 * (t : ℝ) ^ 4 := by
        calc (n : ℝ) ^ 4 ≤ (128 * (t : ℝ)) ^ 4 := pow_le_pow_left₀ hn_pos.le hn_le_128t 4
          _ = (128 : ℝ) ^ 4 * (t : ℝ) ^ 4 := mul_pow _ _ _
      have h16n3 : 16 * (128 : ℝ) ^ 4 * (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by
        have hn_big : 16 * (128 : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hn4
        have := mul_le_mul_of_nonneg_right hn_big (pow_nonneg hn_pos.le 3)
        linarith only [this]
      linarith only [ht4_le, hn4_le, h16n3]
    have hsqrt_r : Real.sqrt ((2 : ℝ) ^ (2 ^ k₀ * (m * ℓ))) ≤ (2 : ℝ) ^ ((n : ℝ) / 128) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast 2, ← Real.rpow_mul zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hr_le])
    have hpow_mK : (2 : ℝ) ^ (m * 2 ^ (k₀ + 1)) ≤ (2 : ℝ) ^ ((n : ℝ) / 64) := by
      rw [← Real.rpow_natCast 2]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      simpa [K] using hmK_le
    have h2div_ge : (2 : ℝ) ^ ((n : ℝ) / 2 - 1) ≤ (2 : ℝ) ^ (n / 2) := by
      rw [← Real.rpow_natCast 2]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hdivR : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
      linarith only [hdivR]
    calc (2 : ℝ) ^ (m * 2 ^ (k₀ + 1)) * Real.sqrt ((2 : ℝ) ^ (2 ^ k₀ * (m * ℓ))) *
            ((2 ^ k₀ * (m * ℓ) * genFieldDeg k₀ m ℓ n : ℝ) / (2 : ℝ) ^ (n / 2))
        ≤ (2 : ℝ) ^ ((n : ℝ) / 64) * (2 : ℝ) ^ ((n : ℝ) / 128) *
            (((1 / 16 : ℝ) * (2 : ℝ) ^ ((n : ℝ) / 16)) / (2 : ℝ) ^ ((n : ℝ) / 2 - 1)) :=
          mul_le_mul (mul_le_mul hpow_mK hsqrt_r (by positivity) (by positivity))
            (div_le_div₀ (by positivity) (hrq_le_n3.trans hn3_le) (by positivity) h2div_ge)
            (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ ((n : ℝ) / 64) * (2 : ℝ) ^ ((n : ℝ) / 128) *
            ((2 : ℝ) ^ ((n : ℝ) / 16) / (2 : ℝ) ^ ((n : ℝ) / 2 - 1)) := by
          gcongr; linarith [Real.rpow_pos_of_pos zero_lt_two ((n : ℝ) / 16)]
      _ = (2 : ℝ) ^ ((n : ℝ) / 64 + (n : ℝ) / 128 + (n : ℝ) / 16 - ((n : ℝ) / 2 - 1)) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_sub zero_lt_two, ← Real.rpow_add zero_lt_two]
          congr 1; ring
      _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 4) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          have h64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn64
          linarith only [h64]
  exact ⟨hn64, hN₂ n hn2, hm_ge_quarter, hm_ge1000, hfit, hblk, by simpa [K] using hmK_le,
    hbad_bound, hprg_bound⟩

/-- **Theorem 1.1** (`paper.md:30-45`, `paper.md:490-503`): for every constant `ε > 0`, there exist
an explicit integer parameter `a ≥ 8`, constants `c > 0`, `δ > 0`, and `N₀` such that for all
`n ≥ N₀` and all `k₀` with `k = k₀ + 2 ≤ (1 - ε) log₂ n`, the explicit computable `k`-party
function `F = explicitSepFn k₀ (explicitM a n) (explicitEll a n) n` satisfies:
1. `coNondetComplexity F ≤ Nat.clog 2 n + 2` (`N(-F) = O(log n)`);
2. `∀ cost, maComplexityStd F ≤ cost → c * n ^ δ ≤ cost` (`MA(F) = n ^ Ω(1)`). -/
theorem theorem_1_1 {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℕ) (c δ : ℝ) (N₀ : ℕ), 8 ≤ a ∧ 0 < c ∧ 0 < δ ∧
      ∀ n ≥ N₀, ∀ k₀ : ℕ, ((k₀ + 2 : ℕ) : ℝ) ≤ (1 - ε) * Real.logb 2 n →
        let F := explicitSepFn k₀ (explicitM a n) (explicitEll a n) n
        coNondetComplexity F ≤ Nat.clog 2 n + 2 ∧
        ∀ cost : ℕ, maComplexityStd F ≤ cost → c * (n : ℝ) ^ δ ≤ (cost : ℝ) := by
  classical
  obtain ⟨a, N₀, ha8, hparams⟩ := explicitSep_params_valid hε
  set γ : ℝ := (1 : ℝ) / (a : ℝ)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hγ_pos : 0 < γ := by positivity
  refine ⟨a, 1 / 600, γ / 4, N₀, ha8, by norm_num, by positivity, fun n hn k₀ hk_ub => ?_⟩
  dsimp only
  obtain ⟨hn64, hng_ge, hm_ge_quarter, hm_ge1000, hfit, hblk, hmK_le', hbad_bound, hprg_bound⟩ :=
    hparams n hn k₀ hk_ub
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set m := explicitM a n
  set ℓ := explicitEll a n
  set K : ℕ := 2 ^ (k₀ + 1)
  have hmK_le : (m : ℝ) * (K : ℝ) ≤ (n : ℝ) / 64 := by simpa [K] using hmK_le'
  -- Apply Theorem 5.1, `explicitSep_discrepancy_le`, and Corollary 4.2.
  obtain ⟨ψ, hψ_norm, hψ_four, _, hψ0⟩ := theorem_5_1 (m := m) (by omega)
  obtain ⟨h, μ, hdecomp, hμ_eq, hsign0⟩ := exists_sign_pmf_of_sum_abs_eq_one hψ_norm
  set d := approxDegreeSign (1 / 3) (fun z => signVal (orFun m z))
  have hns : m ≤ 6 * d ^ 2 := card_le_six_mul_approxDegreeSign_or_sq m
  have hd_ge12 : 12 ≤ d := by
    by_contra hlt
    have : d ≤ 11 := by omega
    have : 6 * d ^ 2 ≤ 6 * 11 ^ 2 := by nlinarith
    omega
  have hdisc_pow := explicitSep_discrepancy_le (by omega) (by omega : 1 ≤ d) hfit hblk
    hbad_bound hprg_bound ψ h μ hψ_norm hdecomp hψ_four
  have hd_le_m : d ≤ m := by
    refine approxDegreeSign_le_of_mem_lowDegree (p := fun z => signVal (orFun m z)) ?_
      (fun _ => by norm_num)
    simpa [Fintype.card_fin] using mem_lowDegree_self (fun z => signVal (orFun m z))
  have hdK_le : (d : ℝ) * (K : ℝ) ≤ (n : ℝ) / 4 := by
    have hdm : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hd_le_m
    have hK0 : (0 : ℝ) ≤ (K : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hdm hK0
    linarith
  have hdisc_pow2 :
      NOF.discrepancy (explicitSepDist k₀ hfit μ) (explicitSepH k₀ hfit h) ^ K ≤
        (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 2) := by
    have hcmp : 2 * (2 : ℝ) ^ (-(n : ℝ) / 4) ≤ (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1) := by
      have h2 : 2 * (2 : ℝ) ^ (-(n : ℝ) / 4) = (2 : ℝ) ^ (-(n : ℝ) / 4 + 1) := by
        rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
      have hcast : (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1) =
          (2 : ℝ) ^ (-(d : ℝ) * (K : ℝ) + 1) := by
        rw [← Real.rpow_intCast 2]; simp only [K]; push_cast; rfl
      rw [h2, hcast]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hadd : (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1) +
        (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1) =
        (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 2) := by
      calc (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1) +
            (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1)
          = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 1) := by ring
        _ = (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 2) := by
            rw [← zpow_add₀ two_ne_zero]; congr 1; ring
    linarith
  have hdisc_le : NOF.discrepancy (explicitSepDist k₀ hfit μ) (explicitSepH k₀ hfit h) ≤
      (2 : ℝ) ^ (-(d : ℤ) + 2) := by
    have hK_pos : 0 < K := Nat.two_pow_pos _
    have hrhs_pow : ((2 : ℝ) ^ (-(d : ℤ) + 2)) ^ K ≥
        (2 : ℝ) ^ (-(d : ℤ) * (2 : ℤ) ^ (k₀ + 1) + 2) := by
      rw [← zpow_natCast ((2 : ℝ) ^ (-(d : ℤ) + 2)), ← zpow_mul]
      refine zpow_le_zpow_right₀ one_le_two ?_
      have hK_ge1 : (1 : ℤ) ≤ (2 : ℤ) ^ (k₀ + 1) := by exact_mod_cast Nat.one_le_two_pow
      simp only [K]; push_cast; nlinarith only [hK_ge1]
    have hR0 : 0 ≤ (2 : ℝ) ^ (-(d : ℤ) + 2) := by positivity
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt hR0 hK_pos.ne'
    linarith
  set Fpos := explicitSepPos k₀ m ℓ n
  set H := explicitSepH k₀ hfit h
  set P := explicitSepDist k₀ hfit μ
  have hh0 : h 0 = false := hsign0 0 (by linarith)
  have hα_eq : jointProb P Fpos H false false = ψ 0 := by
    rw [jointProb_explicitSep]
    have hfilt : (univ.filter fun z : BitString m => orFun m z = false ∧ h z = false) = {0} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_singleton, orFun_eq_false_iff]
      exact ⟨And.left, fun hz => ⟨hz, hz ▸ hh0⟩⟩
    rw [hfilt, sum_singleton, hμ_eq, abs_of_pos (by linarith)]
  have hβ_eq : jointProb P Fpos H false true = 0 := by
    rw [jointProb_explicitSep]
    have hfilt : (univ.filter fun z : BitString m => orFun m z = false ∧ h z = true) = ∅ := by
      ext z
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, orFun_eq_false_iff]
      rintro ⟨rfl, ht⟩
      simp [hh0] at ht
    rw [hfilt, sum_empty]
  have hD_pos : 0 < NOF.discrepancy P H := by
    let φ : ∀ i : Fin (k₀ + 2), NOF.View (fun _ : Fin (k₀ + 2) => BitString n) i → Bool :=
      fun _ v => decide (∀ j, v j = 0)
    have hcyl : (univ.filter fun x : Fin (k₀ + 2) → BitString n =>
        x ∈ NOF.cylinderIntersection φ) = {fun _ => 0} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, NOF.mem_cylinderIntersection, mem_singleton,
        φ, decide_eq_true_eq]
      constructor
      · intro hx
        funext i
        have hex_ne : ∃ j : Fin (k₀ + 2), j ≠ i := by
          by_cases hi : i = 0
          · exact ⟨⟨1, by omega⟩, by subst hi; intro h; exact absurd (congrArg Fin.val h) (by simp)⟩
          · exact ⟨0, Ne.symm hi⟩
        obtain ⟨j, hji⟩ := hex_ne
        exact hx j ⟨i, hji.symm⟩
      · rintro rfl _ _; rfl
    have hle := NOF.abs_sum_le_discrepancy P H φ
    rw [hcyl, sum_singleton, abs_mul, abs_signVal, mul_one,
      abs_of_nonneg ENNReal.toReal_nonneg] at hle
    have hP0_pos : 0 < (P (fun _ => 0)).toReal := by
      rw [explicitSepDist_toReal]
      have h0 (bits : BitString (m * ℓ)) :
          (fun r : Fin m => (0 : BitString n) (blockCoordEmb hfit bits r)) = 0 := by
        funext r; rfl
      rw [h0, hμ_eq, abs_of_pos (by linarith)]
      positivity
    linarith
  refine ⟨coNondetComplexity_explicitSepFn_le k₀ m ℓ n, fun cost hcost => ?_⟩
  have hma := corollary_4_2_ma Fpos H P (by rw [hα_eq]; linarith)
    (by rw [hβ_eq, zero_add]; exact hD_pos) hcost
  set Q := Real.logb 2 (jointProb P Fpos H false false /
    (jointProb P Fpos H false true + NOF.discrepancy P H))
  have hQ_ge : (d : ℝ) - 5 ≤ Q := by
    have hratio : (2 : ℝ) ^ ((d : ℤ) - 5) ≤
        jointProb P Fpos H false false / (jointProb P Fpos H false true + NOF.discrepancy P H) := by
      rw [hα_eq, hβ_eq, zero_add, le_div_iff₀ hD_pos]
      calc (2 : ℝ) ^ ((d : ℤ) - 5) * NOF.discrepancy P H
          ≤ (2 : ℝ) ^ ((d : ℤ) - 5) * (2 : ℝ) ^ (-(d : ℤ) + 2) :=
            mul_le_mul_of_nonneg_left hdisc_le (by positivity)
        _ = (2 : ℝ) ^ (-3 : ℤ) := by rw [← zpow_add₀ two_ne_zero]; congr 1; ring
        _ = 1 / 8 := by norm_num
        _ ≤ ψ 0 := by linarith
    calc (d : ℝ) - 5 = ((d : ℤ) - 5 : ℤ) := by push_cast; ring
      _ = Real.logb 2 ((2 : ℝ) ^ ((d : ℤ) - 5)) := by
          rw [Real.logb, Real.log_zpow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
      _ ≤ Q := Real.logb_le_logb_of_le one_lt_two (by positivity) hratio
  have hL_le4 : Real.logb 2 (2 / jointProb P Fpos H false false) ≤ 4 := by
    have hle16 : 2 / jointProb P Fpos H false false ≤ (2 : ℝ) ^ 4 := by
      rw [hα_eq, div_le_iff₀ (by linarith)]; norm_num; linarith
    calc Real.logb 2 (2 / jointProb P Fpos H false false)
        ≤ Real.logb 2 ((2 : ℝ) ^ 4) :=
          Real.logb_le_logb_of_le one_lt_two (by rw [hα_eq]; positivity) hle16
      _ = 4 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
  have hd_ge_half : (d : ℝ) / 2 ≤ Q := by
    have : (12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge12
    linarith
  have hQ0 : 0 ≤ Q := by
    have : (12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge12
    linarith
  have hsqrtQ_ge : (1 / 600 : ℝ) * (n : ℝ) ^ (γ / 4) ≤ Real.sqrt Q / 7 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 7)]
    refine Real.le_sqrt_of_sq_le ?_
    have hpow4 : ((n : ℝ) ^ (γ / 4)) ^ 4 = (n : ℝ) ^ γ := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le]; ring_nf
    have hsq_ge : (m : ℝ) / 6 ≤ (d : ℝ) ^ 2 := by
      have hnsR : (m : ℝ) ≤ 6 * (d : ℝ) ^ 2 := by exact_mod_cast hns
      linarith
    have hQ_sq : (m : ℝ) / 24 ≤ Q ^ 2 := by
      have h1 : ((d : ℝ) / 2) ^ 2 ≤ Q ^ 2 :=
        pow_le_pow_left₀ (by positivity) hd_ge_half 2
      linarith only [hsq_ge, h1]
    have hng_pos : 0 < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
    have h4_le : ((1 / 600 * (n : ℝ) ^ (γ / 4) * 7) ^ 2) ^ 2 ≤ Q ^ 2 := by
      calc ((1 / 600 * (n : ℝ) ^ (γ / 4) * 7) ^ 2) ^ 2
          = (7 / 600 : ℝ) ^ 4 * ((n : ℝ) ^ (γ / 4)) ^ 4 := by ring
        _ = (7 / 600 : ℝ) ^ 4 * (n : ℝ) ^ γ := by rw [hpow4]
        _ ≤ (1 / 96 : ℝ) * (n : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_right (by norm_num) hng_pos.le
        _ = (n : ℝ) ^ γ / 96 := by ring
        _ ≤ (m : ℝ) / 24 := by linarith only [hm_ge_quarter]
        _ ≤ Q ^ 2 := hQ_sq
    by_contra hlt
    push Not at hlt
    have hlt2 := pow_lt_pow_left₀ hlt hQ0 (by norm_num : 2 ≠ 0)
    linarith only [hlt2, h4_le]
  have hlinQ_ge : (1 / 600 : ℝ) * (n : ℝ) ^ (γ / 4) ≤
      Q / (38 * Real.logb 2 (2 / jointProb P Fpos H false false)) := by
    have hL_pos : 0 < Real.logb 2 (2 / jointProb P Fpos H false false) := by
      have hα_le1 : jointProb P Fpos H false false ≤ 1 := jointProb_le_one P Fpos H false false
      have h2ge : (2 : ℝ) ≤ 2 / jointProb P Fpos H false false := by
        rw [le_div_iff₀ (by rw [hα_eq]; linarith only [hψ0])]; linarith only [hα_le1]
      calc (0 : ℝ) < 1 := zero_lt_one
        _ = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
        _ ≤ Real.logb 2 (2 / jointProb P Fpos H false false) :=
            Real.logb_le_logb_of_le one_lt_two (by norm_num) h2ge
    rw [le_div_iff₀ (by positivity)]
    have hQ_ge_half_sqrt : (1 / 600 : ℝ) * (n : ℝ) ^ (γ / 4) * (38 * 4) ≤ Q := by
      have hpow4 : ((n : ℝ) ^ (γ / 4)) ^ 4 = (n : ℝ) ^ γ := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le]; ring_nf
      have hng4_ge : (7 : ℝ) ≤ (n : ℝ) ^ (γ / 4) := by
        have h74 : (7 : ℝ) ^ 4 ≤ ((n : ℝ) ^ (γ / 4)) ^ 4 := by
          rw [hpow4]; linarith only [hng_ge]
        by_contra hlt
        push Not at hlt
        have hlt4 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hn_pos.le _) (by norm_num : 4 ≠ 0)
        linarith only [hlt4, h74]
      have hQ_sq : (n : ℝ) ^ γ / 96 ≤ Q ^ 2 := by
        have hsq_ge : (m : ℝ) / 6 ≤ (d : ℝ) ^ 2 := by
          have hnsR : (m : ℝ) ≤ 6 * (d : ℝ) ^ 2 := by exact_mod_cast hns
          linarith only [hnsR]
        have h1 : ((d : ℝ) / 2) ^ 2 ≤ Q ^ 2 :=
          pow_le_pow_left₀ (by positivity) hd_ge_half 2
        linarith only [hsq_ge, h1, hm_ge_quarter]
      have hsq_cmp : ((1 / 600 : ℝ) * (n : ℝ) ^ (γ / 4) * (38 * 4)) ^ 2 ≤ (n : ℝ) ^ γ / 96 := by
        have h49 : (49 : ℝ) ≤ ((n : ℝ) ^ (γ / 4)) ^ 2 := by
          have h72 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) hng4_ge 2
          linarith only [h72]
        have h1 : ((1 / 600 : ℝ) * (n : ℝ) ^ (γ / 4) * (38 * 4)) ^ 2 =
            (152 / 600 : ℝ) ^ 2 * ((n : ℝ) ^ (γ / 4)) ^ 2 := by ring
        have h2 : (n : ℝ) ^ γ / 96 = (((n : ℝ) ^ (γ / 4)) ^ 2 * ((n : ℝ) ^ (γ / 4)) ^ 2) / 96 := by
          rw [← pow_add, hpow4]
        rw [h1, h2]
        have h3 : (152 / 600 : ℝ) ^ 2 ≤ ((n : ℝ) ^ (γ / 4)) ^ 2 / 96 := by linarith only [h49]
        have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ((n : ℝ) ^ (γ / 4)))
        linarith only [h4]
      by_contra hlt
      push Not at hlt
      have hlt2 := pow_lt_pow_left₀ hlt hQ0 (by norm_num : 2 ≠ 0)
      linarith only [hlt2, hsq_cmp, hQ_sq]
    have hmul : (1 / 600 : ℝ) * (n : ℝ) ^ (γ / 4) *
        (38 * Real.logb 2 (2 / jointProb P Fpos H false false)) ≤
        (1 / 600 : ℝ) * (n : ℝ) ^ (γ / 4) * (38 * 4) := by gcongr
    exact hmul.trans hQ_ge_half_sqrt
  exact (le_min hsqrtQ_ge hlinQ_ge).trans hma

/-- **Theorem 1.1 (complexity class separation via explicit computable family)** (`paper.md:502`):
for every `ε > 0` and any player count function `k : ℕ → ℕ` with `2 ≤ k(n) ≤ (1 - ε) log₂ n` for
all sufficiently large `n`, there exists an explicit integer parameter `a` such that the
computable family `F = explicitSepFamily a k` satisfies `F ∈ coNP_k^{cc}`, `F ∉ MA_k^{cc}`,
`coNP_k^{cc} ⊈ MA_k^{cc}`, `NP_k^{cc} ≠ coNP_k^{cc}`, and `coNP_k^{cc} ⊈ BPP_k^{cc}`. -/
theorem theorem_1_1_classes {ε : ℝ} (hε : 0 < ε) (k : ℕ → ℕ)
    (hk_lo : ∃ N₁, ∀ n ≥ N₁, 2 ≤ k n)
    (hk_hi : ∃ N₂, ∀ n ≥ N₂, (k n : ℝ) ≤ (1 - ε) * Real.logb 2 n) :
    ∃ a : ℕ,
      let F : CommFamily k := explicitSepFamily a k
      F ∈ coNPcc k ∧ F ∉ MAcc k ∧
        ¬ (coNPcc k ⊆ MAcc k) ∧ NPcc k ≠ coNPcc k ∧ ¬ (coNPcc k ⊆ BPPcc k) := by
  obtain ⟨a, c, δ, N₀, _, hc_pos, hδ_pos, h11⟩ := theorem_1_1 hε
  obtain ⟨N₁, hN₁⟩ := hk_lo
  obtain ⟨N₂, hN₂⟩ := hk_hi
  let N := max (max N₀ N₁) N₂
  refine ⟨a, coNP_not_subset_MA_of_poly_lb (N := N) hc_pos hδ_pos (explicitSepFamily a k) ?_ ?_⟩
  · intro n hn
    have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have hk2 : 2 ≤ k n := hN₁ n hn1
    have hkeq : k n - 2 + 2 = k n := by omega
    have hkub : ((k n - 2 + 2 : ℕ) : ℝ) ≤ (1 - ε) * Real.logb 2 n := by
      simpa [hkeq] using hN₂ n hn2
    have hcoN := (h11 n hn0 (k n - 2) hkub).1
    let e : Fin (k n) ≃ Fin (k n - 2 + 2) := finCongr hkeq.symm
    have hfun : (fun x => !explicitSepFamily a k n x) =
        fun x => !explicitSepFn (k n - 2) (explicitM a n) (explicitEll a n) n
          (fun i => x (e.symm i)) := by
      funext x; rw [explicitSepFamily_apply_of_ge hk2]
      simp only [e, finCongr_symm, finCongr_apply]; rfl
    rw [coNondetComplexity_eq, hfun]
    exact (nondetComplexity_reindex_le e _).trans hcoN
  · intro n hn cost hcost
    have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
    have hk2 : 2 ≤ k n := hN₁ n hn1
    have hkeq : k n - 2 + 2 = k n := by omega
    have hkub : ((k n - 2 + 2 : ℕ) : ℝ) ≤ (1 - ε) * Real.logb 2 n := by
      simpa [hkeq] using hN₂ n hn2
    have hMA := (h11 n hn0 (k n - 2) hkub).2 cost
    let e : Fin (k n - 2 + 2) ≃ Fin (k n) := finCongr hkeq
    have hfun : explicitSepFn (k n - 2) (explicitM a n) (explicitEll a n) n =
        fun x => explicitSepFamily a k n (fun i => x (e.symm i)) := by
      funext x; rw [explicitSepFamily_apply_of_ge hk2]
      simp only [e, finCongr_symm, finCongr_apply]; congr 1
    refine hMA (le_trans ?_ hcost)
    rw [hfun]
    exact maComplexity_reindex_le (1 / 3) e _

/-! ### Unconditional non-degenerate joint non-vacuity witnesses -/

/-- Joint non-vacuity witness for the main separation theorems (`theorem_1_1_classes`,
`theorem_5_5_classes`): concrete non-degenerate player count function `k(n) = max 2 ⌊(1/2) log₂ n⌋`
with `ε = 1 / 2` satisfies all hypotheses unconditionally. -/
theorem witness_main_separation_nonvacuous :
    let k : ℕ → ℕ := fun n => max 2 (Nat.log 2 n / 2)
    (∃ N₁, ∀ n ≥ N₁, 2 ≤ k n) ∧
    (∃ N₂, ∀ n ≥ N₂, (k n : ℝ) ≤ (1 - (1 / 2 : ℝ)) * Real.logb 2 n) ∧
    (¬ (coNPcc k ⊆ MAcc k) ∧ NPcc k ≠ coNPcc k ∧ ¬ (coNPcc k ⊆ BPPcc k)) := by
  dsimp only
  let k : ℕ → ℕ := fun n => max 2 (Nat.log 2 n / 2)
  have hlo : ∃ N₁, ∀ n ≥ N₁, 2 ≤ k n := ⟨0, fun _ _ => le_max_left 2 _⟩
  have hhi : ∃ N₂, ∀ n ≥ N₂, (k n : ℝ) ≤ (1 - (1 / 2 : ℝ)) * Real.logb 2 n := by
    refine ⟨16, fun n hn => ?_⟩
    have hlog4 : (4 : ℝ) ≤ Real.logb 2 n := by
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ 4) := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num
        _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le one_lt_two (by norm_num)
            (by exact_mod_cast hn)
    have hnat : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
      have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      calc (Nat.log 2 n : ℝ) = Real.logb 2 ((2 : ℝ) ^ Nat.log 2 n) := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
        _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le one_lt_two (by positivity) hpow
    have hdiv : ((Nat.log 2 n / 2 : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) / 2 := by
      have : 2 * (Nat.log 2 n / 2) ≤ Nat.log 2 n := Nat.mul_div_le _ 2
      have : 2 * ((Nat.log 2 n / 2 : ℕ) : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast this
      linarith
    have hmax : (k n : ℝ) = max 2 ((Nat.log 2 n / 2 : ℕ) : ℝ) := by
      simp [k, Nat.cast_max]
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  obtain ⟨_, _, _, h1, h2, h3⟩ := theorem_1_1_classes (by norm_num : (0 : ℝ) < 1 / 2) k hlo hhi
  exact ⟨hlo, hhi, h1, h2, h3⟩

end Papers.toc_v006a010
