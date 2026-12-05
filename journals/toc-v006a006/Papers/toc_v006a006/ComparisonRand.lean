module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navin Goyal and Michael Saks, "Rounds vs.
   Queries Tradeoff in Noisy Computation", toc-v006a006, DOI:
   https://doi.org/10.4086/toc.2010.v006a006. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v006a006.Models
public import Papers.toc_v006a006.IteratedLog
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Log
import Cslib.Probability.PMF
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Event
import Papers.toc_v006a006.NoiseModels
import Papers.toc_v006a006.FastOr
import Papers.toc_v006a006.WhpReduction
import Papers.toc_v006a006.LowerBound
import Papers.toc_v006a006.ComparisonDet
import Papers.toc_v006a006.ComparisonRandLower
import Papers.toc_v006a006.Apxm
import Papers.toc_v006a006.PairwiseHash

/-!
# Randomized `MAX_n` Tradeoff (Theorem 1.3) and Deterministic Random-Noise `MAX_n` (Corollary 1.4)

This module completes the formalization of Section 5 of Goyal–Saks:

1. **Theorem 1.3 Upper Bound (`theorem_1_3_rand_max_upper_bound`)**: a noisy adaptation of
   Reischuk's algorithm using two independent 2-universal prime hashes (`hashSet`) decoded from
   `O(log n)` random bits (`decodeFourZMod`), two calls to `apxmTree` (`APXM`), and three calls to
   `trivMaxTree` (`TRIVMAX`). It computes `MAX_n` in `O(log_{1/ε}^*(n))` rounds and `O_ε(n)`
   comparisons with error at most `1 / 4` even against a clairvoyant adversary (hence also under
   static and random noise).
2. **Theorem 1.3 Full Tradeoff (`theorem_1_3_rand_max_tradeoff`)**: combines the upper bound above
   with `theorem_1_3_rand_max_lower_bound`, establishing the tight `Θ_ε(log_{1/ε}^*(n))` round
   complexity of linear-query randomized noisy `MAX_n` in all three noise models.
3. **Corollary 1.4 (`corollary_1_4_det_max_random_noise`)**: composes a single parallel round of
   von Neumann extraction (`vnExtractTree`, `2 * (n / 2)` comparisons of `(0, 1)`) with the
   `O(log n)`-bit derandomized `reischukCore` tree to obtain a **deterministic** PNCT computing
   `MAX_n` in `O(log_{1/ε}^*(n))` rounds and `O_ε(n)` comparisons under the random noise model,
   together with the matching `Ω(log_{1/ε}^*(n))` lower bound.
4. **Non-Vacuity Witnesses**: concrete non-degenerate witnesses on `n ≥ 2` confirming that every
   main theorem hypothesis is jointly satisfiable.
-/

public section

namespace Papers.toc_v006a006

open Cslib.Probability.PMF

/-! ### Elementary Growth and Ranking Helpers -/

private theorem sq_le_two_pow_of_four_le {k : ℕ} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hlin : 2 * m + 1 ≤ m * m := by nlinarith
    calc (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
      _ ≤ m * m + m * m := Nat.add_le_add_left hlin _
      _ = 2 * (m * m) := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]

private theorem exists_threshold_mul_clog_le (A B₀ : ℕ) :
    ∃ S₀ : ℕ, 4000 ≤ S₀ ∧ ∀ s : ℕ, S₀ ≤ s → A * (B₀ + 3 * Nat.clog 2 s) ≤ s := by
  let C : ℕ := A * (B₀ + 3) + 3 * A + 1
  refine ⟨max 4000 ((C + 1) * (C + 1) + 32), le_max_left _ _, fun s hs => ?_⟩
  have hs1 : (C + 1) * (C + 1) + 32 ≤ s := le_trans (le_max_right _ _) hs
  by_cases h4 : Nat.clog 2 s ≤ 4
  · calc A * (B₀ + 3 * Nat.clog 2 s) ≤ A * (B₀ + 12) := Nat.mul_le_mul_left A (by omega)
      _ ≤ 4 * C := by
          dsimp only [C]
          have : A * (B₀ + 12) = A * (B₀ + 3) + 9 * A := by ring
          omega
      _ ≤ (C + 1) * (C + 1) + 32 := by nlinarith
      _ ≤ s := hs1
  · push Not at h4
    let k : ℕ := Nat.clog 2 s - 1
    have hk4 : 4 ≤ k := by omega
    have hcl : Nat.clog 2 s = k + 1 := by omega
    have hpow_lt : 2 ^ k < s := by
      by_contra hle
      have hle' : s ≤ 2 ^ k := not_lt.mp hle
      have hc : Nat.clog 2 s ≤ k := Nat.clog_le_of_le_pow hle'
      omega
    have hk_sq : k * k < s := lt_of_le_of_lt (sq_le_two_pow_of_four_le hk4) hpow_lt
    have hlin : A * (B₀ + 3 * Nat.clog 2 s) ≤ C * k := by
      rw [hcl]
      have h1 : A * (B₀ + 3) ≤ A * (B₀ + 3) * k := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : A * (B₀ + 3 * (k + 1)) = A * (B₀ + 3) + 3 * A * k := by ring
      have h3 : C * k = (A * (B₀ + 3)) * k + 3 * A * k + k := by dsimp only [C]; ring
      omega
    by_cases hkC : k ≤ C
    · calc A * (B₀ + 3 * Nat.clog 2 s) ≤ C * k := hlin
        _ ≤ C * C := Nat.mul_le_mul_left C hkC
        _ ≤ (C + 1) * (C + 1) + 32 := by nlinarith
        _ ≤ s := hs1
    · push Not at hkC
      calc A * (B₀ + 3 * Nat.clog 2 s) ≤ C * k := hlin
        _ ≤ k * k := Nat.mul_le_mul_right k hkC.le
        _ ≤ s := hk_sq.le

private theorem exists_int_cbrt (n : ℕ) : ∃ s : ℕ, s ^ 3 ≤ n ∧ n < (s + 1) ^ 3 := by
  induction n with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ m ih =>
    rcases ih with ⟨s, hs1, hs2⟩
    by_cases h : (s + 1) ^ 3 ≤ m + 1
    · refine ⟨s + 1, h, ?_⟩
      have hlt : (s + 1) ^ 3 < (s + 1 + 1) ^ 3 := by nlinarith
      omega
    · exact ⟨s, by omega, by omega⟩

private theorem exists_topK_of_inj {n : ℕ} {U : Type*} [LinearOrder U] {y : Fin n → U}
    (_hy : Function.Injective y) (k : ℕ) (hk : k ≤ n) :
    ∃ T : Finset (Fin n), T.card = k ∧
      ∀ i ∈ T, (Finset.univ.filter fun j : Fin n => y i < y j).card ≤ k := by
  classical
  let rk : Fin n → ℕ := fun i => (Finset.univ.filter fun j : Fin n => y j < y i).card
  obtain ⟨T, _, hTc, hTtop⟩ := exists_top_subset (Finset.univ : Finset (Fin n)) rk k (by simpa)
  refine ⟨T, hTc, fun i hi => ?_⟩
  have hsub : (Finset.univ.filter fun j : Fin n => y i < y j) ⊆ T := by
    intro j hj
    have hlt : y i < y j := (Finset.mem_filter.mp hj).2
    by_contra hjT
    have hle := hTtop j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjT⟩) i hi
    have hstrict : rk i < rk j := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun a ha => Finset.mem_filter.mpr
        ⟨Finset.mem_univ a, lt_trans (Finset.mem_filter.mp ha).2 hlt⟩, ?_⟩
      intro heq
      have hi_mem : i ∈ Finset.univ.filter fun a : Fin n => y a < y j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
      rw [← heq] at hi_mem
      exact lt_irrefl (y i) (Finset.mem_filter.mp hi_mem).2
    omega
  calc (Finset.univ.filter fun j : Fin n => y i < y j).card ≤ T.card := Finset.card_le_card hsub
    _ = k := hTc

/-! ### Deterministic Reischuk Core `reischukCore` -/

/-- Five-stage deterministic noisy Reischuk core parameterized by two affine-hash seeds
`((a₁, b₁), (a₂, b₂)) ∈ (ZMod p)² × (ZMod p)²`. -/
private noncomputable def reischukCore (ε : ℝ) (C_or N₀ K₀ K_triv : ℕ) {n : ℕ}
    (fb : Fin n) (s p K₁ K₂ : ℕ)
    (seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p)) :
    ParallelDecisionTree (CompQuery n) (Fin n) :=
  let T₁ : Finset (Fin n) := hashSet n p K₁ seeds.1
  let H : Finset (Fin n) := hashSet n p K₂ seeds.2
  if T₁.card > 20 * s ∨ T₁ = ∅ then .leaf fb
  else
    ParallelDecisionTree.bindTree (trivMaxTree T₁ fb K_triv) fun m₁ =>
      ParallelDecisionTree.bindTree (apxmTree ε C_or N₀ K₀ (insert m₁ H) m₁) fun T₃ =>
        if T₃.card > 21000 * s then .leaf fb
        else
          ParallelDecisionTree.bindTree (trivMaxTree T₃ fb K_triv) fun m₂ =>
            ParallelDecisionTree.bindTree (apxmTree ε C_or N₀ K₀ Finset.univ m₂) fun T₄ =>
              if T₄.card > 2100 * s then .leaf fb
              else trivMaxTree T₄ fb K_triv

private theorem rounds_reischukCore_le {ε : ℝ} {C_or N₀ K₀ K_triv n : ℕ}
    (fb : Fin n) (s p K₁ K₂ : ℕ) (seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p))
    (hb : Real.exp (1 / Real.exp 1) < 1 / ε)
    (hapxmR : ∀ (S : Finset (Fin n)) (u : Fin n),
      (apxmTree ε C_or N₀ K₀ S u).rounds ≤ logStar (1 / ε) (S.card : ℝ) + 1) :
    (reischukCore ε C_or N₀ K₀ K_triv fb s p K₁ K₂ seeds).rounds ≤
      2 * logStar (1 / ε) (n : ℝ) + 5 := by
  unfold reischukCore
  dsimp only
  split_ifs with h1
  · simp
  · refine le_trans (ParallelDecisionTree.rounds_bindTree_le _ _
      (r := 2 * logStar (1 / ε) (n : ℝ) + 4) fun m₁ => ?_) ?_
    · refine le_trans (ParallelDecisionTree.rounds_bindTree_le _ _
        (r := logStar (1 / ε) (n : ℝ) + 3) fun T₃ => ?_) ?_
      · split_ifs with h3
        · simp
        · refine le_trans (ParallelDecisionTree.rounds_bindTree_le _ _
            (r := logStar (1 / ε) (n : ℝ) + 2) fun m₂ => ?_) ?_
          · refine le_trans (ParallelDecisionTree.rounds_bindTree_le _ _ (r := 1) fun T₄ => ?_) ?_
            · split_ifs
              · simp
              · rw [rounds_trivMaxTree]
            · have hR4 := hapxmR Finset.univ m₂
              rw [Finset.card_univ, Fintype.card_fin] at hR4
              omega
          · rw [rounds_trivMaxTree]; omega
      · have hR2 := hapxmR (insert m₁ (hashSet n p K₂ seeds.2)) m₁
        have hcard_le : (insert m₁ (hashSet n p K₂ seeds.2)).card ≤ n := by
          calc (insert m₁ (hashSet n p K₂ seeds.2)).card
              ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := Fintype.card_fin n
        have hmono : logStar (1 / ε) ((insert m₁ (hashSet n p K₂ seeds.2)).card : ℝ) ≤
            logStar (1 / ε) (n : ℝ) := logStar_mono hb (by exact_mod_cast hcard_le)
        omega
    · rw [rounds_trivMaxTree]; omega

private theorem queries_reischukCore_le {ε : ℝ} {C_or N₀ K₀ K_triv Q_apxm n : ℕ}
    (fb : Fin n) (s p K₁ K₂ : ℕ) (seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p))
    (hapxmQ : ∀ (S : Finset (Fin n)) (u : Fin n),
      (apxmTree ε C_or N₀ K₀ S u).queries ≤ Q_apxm * S.card) :
    (reischukCore ε C_or N₀ K₀ K_triv fb s p K₁ K₂ seeds).queries ≤
      2 * Q_apxm * n + 230000000 * s ^ 2 * K_triv := by
  unfold reischukCore
  dsimp only
  split_ifs with h1
  · simp
  · push Not at h1
    have hT1_le : (hashSet n p K₁ seeds.1).card ≤ 20 * s := h1.1
    have htriv1 : (trivMaxTree (hashSet n p K₁ seeds.1) fb K_triv).queries ≤
        200 * s ^ 2 * K_triv := by
      rw [queries_trivMaxTree]
      refine Nat.mul_le_mul_right K_triv ?_
      have hmul : (hashSet n p K₁ seeds.1).card * ((hashSet n p K₁ seeds.1).card - 1) ≤
          20 * s * (20 * s) := Nat.mul_le_mul hT1_le (by omega)
      calc (hashSet n p K₁ seeds.1).card * ((hashSet n p K₁ seeds.1).card - 1) / 2
          ≤ (20 * s * (20 * s)) / 2 := Nat.div_le_div_right hmul
        _ = 200 * s ^ 2 := by
            have : 20 * s * (20 * s) = 2 * (200 * s ^ 2) := by ring
            rw [this, Nat.mul_div_right _ two_pos]
    refine le_trans (ParallelDecisionTree.queries_bindTree_le _ _
      (q := 2 * Q_apxm * n + (220500000 + 2205000) * s ^ 2 * K_triv) fun m₁ => ?_) ?_
    · have hQ2 : (apxmTree ε C_or N₀ K₀ (insert m₁ (hashSet n p K₂ seeds.2)) m₁).queries ≤
          Q_apxm * n := by
        refine le_trans (hapxmQ _ _) (Nat.mul_le_mul_left Q_apxm ?_)
        calc (insert m₁ (hashSet n p K₂ seeds.2)).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ = n := Fintype.card_fin n
      refine le_trans (ParallelDecisionTree.queries_bindTree_le _ _
        (q := Q_apxm * n + (220500000 + 2205000) * s ^ 2 * K_triv) fun T₃ => ?_) ?_
      · split_ifs with h3
        · simp
        · push Not at h3
          have htriv3 : (trivMaxTree T₃ fb K_triv).queries ≤ 220500000 * s ^ 2 * K_triv := by
            rw [queries_trivMaxTree]
            refine Nat.mul_le_mul_right K_triv ?_
            have hmul : T₃.card * (T₃.card - 1) ≤ 21000 * s * (21000 * s) :=
              Nat.mul_le_mul h3 (by omega)
            calc T₃.card * (T₃.card - 1) / 2
                ≤ (21000 * s * (21000 * s)) / 2 := Nat.div_le_div_right hmul
              _ = 220500000 * s ^ 2 := by
                  have : 21000 * s * (21000 * s) = 2 * (220500000 * s ^ 2) := by ring
                  rw [this, Nat.mul_div_right _ two_pos]
          refine le_trans (ParallelDecisionTree.queries_bindTree_le _ _
            (q := Q_apxm * n + 2205000 * s ^ 2 * K_triv) fun m₂ => ?_) ?_
          · have hQ4 : (apxmTree ε C_or N₀ K₀ Finset.univ m₂).queries ≤ Q_apxm * n := by
              have := hapxmQ Finset.univ m₂
              rwa [Finset.card_univ, Fintype.card_fin] at this
            refine le_trans (ParallelDecisionTree.queries_bindTree_le _ _
              (q := 2205000 * s ^ 2 * K_triv) fun T₄ => ?_) ?_
            · split_ifs with h4
              · simp
              · push Not at h4
                rw [queries_trivMaxTree]
                refine Nat.mul_le_mul_right K_triv ?_
                have hmul : T₄.card * (T₄.card - 1) ≤ 2100 * s * (2100 * s) :=
                  Nat.mul_le_mul h4 (by omega)
                calc T₄.card * (T₄.card - 1) / 2
                    ≤ (2100 * s * (2100 * s)) / 2 := Nat.div_le_div_right hmul
                  _ = 2205000 * s ^ 2 := by
                      have : 2100 * s * (2100 * s) = 2 * (2205000 * s ^ 2) := by ring
                      rw [this, Nat.mul_div_right _ two_pos]
            · omega
          · have : (220500000 + 2205000) * s ^ 2 * K_triv =
                220500000 * s ^ 2 * K_triv + 2205000 * s ^ 2 * K_triv := by ring
            omega
      · have h2Q : 2 * Q_apxm * n = Q_apxm * n + Q_apxm * n := by ring
        omega
    · have hmul : 200 * s ^ 2 * K_triv + (220500000 + 2205000) * s ^ 2 * K_triv ≤
          230000000 * s ^ 2 * K_triv := by
        have h1' : 200 + (220500000 + 2205000) ≤ 230000000 := by norm_num
        calc 200 * s ^ 2 * K_triv + (220500000 + 2205000) * s ^ 2 * K_triv
            = (200 + (220500000 + 2205000)) * (s ^ 2 * K_triv) := by ring
          _ ≤ 230000000 * (s ^ 2 * K_triv) := Nat.mul_le_mul_right _ h1'
          _ = 230000000 * s ^ 2 * K_triv := by ring
      omega

/-- On a good seed pair `((a₁, b₁), (a₂, b₂))`, `reischukCore` errs with probability at most
`26 / 1000` against ANY clairvoyant adversary. -/
private theorem reischukCore_good_error_le {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16)
    {C_or N₀ K₀ K_triv n : ℕ} (hn : 0 < n) (fb : Fin n) (s p K₁ K₂ : ℕ) (hs : 1 ≤ s)
    (seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p))
    {U : Type*} [LinearOrder U] {y : Fin n → U} (hy : Function.Injective y)
    (hK_triv : (21000 * s : ℝ) * (2 * Real.sqrt (ε * (1 - ε))) ^ K_triv ≤ 1 / 1000)
    (hapxmErr : ∀ (S : Finset (Fin n)) (u : Fin n)
      (μ : PMF ((apxmTree ε C_or N₀ K₀ S u).Site → Bool)), IsClairvoyantDist ε μ →
        (∀ target ∈ S, y u ≤ y target →
          ((ParallelDecisionTree.evalDist (apxmTree ε C_or N₀ K₀ S u) (compOracle y) μ)
            |>.toOuterMeasure {R | target ∉ R}).toReal ≤ 1 / 40000) ∧
        ((ParallelDecisionTree.evalDist (apxmTree ε C_or N₀ K₀ S u) (compOracle y) μ)
          |>.toOuterMeasure {R | (101 / 100 : ℝ) *
            ((S.filter fun i => y u < y i).card : ℝ) + 1 < (R.card : ℝ)}).toReal ≤ 1 / 100)
    (hT1_card : (hashSet n p K₁ seeds.1).card ≤ 20 * s)
    (hT1_ne : (hashSet n p K₁ seeds.1).Nonempty)
    {m₁ : Fin n} (hm₁_mem : m₁ ∈ hashSet n p K₁ seeds.1)
    (hm₁_max : ∀ i ∈ hashSet n p K₁ seeds.1, y i ≤ y m₁)
    (hH_gt : ((hashSet n p K₂ seeds.2).filter fun i => y m₁ < y i).card ≤ 20000 * s)
    {iStar : Fin n} (hiStar_mem : iStar ∈ hashSet n p K₂ seeds.2)
    (hiStar_top : (Finset.univ.filter fun j : Fin n => y iStar < y j).card ≤ 2000 * s)
    {μ : PMF ((reischukCore ε C_or N₀ K₀ K_triv fb s p K₁ K₂ seeds).Site → Bool)}
    (hμ : IsClairvoyantDist ε μ) :
    ((ParallelDecisionTree.evalDist (reischukCore ε C_or N₀ K₀ K_triv fb s p K₁ K₂ seeds)
      (compOracle y) μ).toOuterMeasure {j | j ≠ maxIdx hn y}).toReal ≤ 26 / 1000 := by
  classical
  let T₁ := hashSet n p K₁ seeds.1
  let H := hashSet n p K₂ seeds.2
  have hnot_bad1 : ¬ (T₁.card > 20 * s ∨ T₁ = ∅) := by
    push Not
    exact ⟨hT1_card, hT1_ne⟩
  let f2 : Fin n → ParallelDecisionTree (CompQuery n) (Fin n) := fun u =>
    ParallelDecisionTree.bindTree (apxmTree ε C_or N₀ K₀ (insert u H) u) fun T₃ =>
      if T₃.card > 21000 * s then .leaf fb
      else
        ParallelDecisionTree.bindTree (trivMaxTree T₃ fb K_triv) fun m₂ =>
          ParallelDecisionTree.bindTree (apxmTree ε C_or N₀ K₀ Finset.univ m₂) fun T₄ =>
            if T₄.card > 2100 * s then .leaf fb
            else trivMaxTree T₄ fb K_triv
  have hcore_eq : reischukCore ε C_or N₀ K₀ K_triv fb s p K₁ K₂ seeds =
      ParallelDecisionTree.bindTree (trivMaxTree T₁ fb K_triv) f2 := by
    unfold reischukCore
    dsimp only [T₁, H, f2]
    exact ite_eq_right hnot_bad1
  -- Transport `μ` across `hcore_eq` cleanly via an explicit quantifier
  have hmain : ∀ (t : ParallelDecisionTree (CompQuery n) (Fin n)),
      t = ParallelDecisionTree.bindTree (trivMaxTree T₁ fb K_triv) f2 →
      ∀ (μ' : PMF (t.Site → Bool)), IsClairvoyantDist ε μ' →
        ((t.evalDist (compOracle y) μ').toOuterMeasure {j | j ≠ maxIdx hn y}).toReal ≤
          26 / 1000 := by
    intro t ht μ' hμ'
    subst ht
    -- Stage 1: `trivMaxTree T₁ fb K_triv` outputs `m₁`
    have htriv1 : ∀ μ₁, IsClairvoyantDist ε μ₁ →
        (((trivMaxTree T₁ fb K_triv).evalDist (compOracle y) μ₁).toOuterMeasure
          {u | u ≠ m₁}).toReal ≤ 1 / 1000 := fun μ₁ hμ₁ => by
      have h1 := trivMaxTree_error_le T₁ fb K_triv hε0.le (by linarith) hy hm₁_mem hm₁_max hμ₁
      have hT1_r : (T₁.card : ℝ) ≤ 21000 * (s : ℝ) := by
        have : T₁.card ≤ 21000 * s := by omega
        exact_mod_cast this
      exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hT1_r (by positivity)) hK_triv)
    -- Stage 2..5 conditioned on `u = m₁`
    have hf2_err : ∀ μ₂, IsClairvoyantDist ε μ₂ →
        (((f2 m₁).evalDist (compOracle y) μ₂).toOuterMeasure
          {j | j ≠ maxIdx hn y}).toReal ≤ 25 / 1000 := fun μ₂ hμ₂ => by
      let target₁ : Fin n := if y m₁ < y iStar then iStar else m₁
      have ht1_mem : target₁ ∈ insert m₁ H := by
        dsimp only [target₁]
        split_ifs
        · exact Finset.mem_insert_of_mem hiStar_mem
        · exact Finset.mem_insert_self m₁ H
      have ht1_ge_m1 : y m₁ ≤ y target₁ := by
        dsimp only [target₁]; split_ifs with h <;> [exact h.le; exact le_rfl]
      have ht1_ge_iStar : y iStar ≤ y target₁ := by
        dsimp only [target₁]; split_ifs with h <;> [exact le_rfl; exact not_lt.mp h]
      let f3 : Finset (Fin n) → ParallelDecisionTree (CompQuery n) (Fin n) := fun T₃ =>
        if T₃.card > 21000 * s then .leaf fb
        else
          ParallelDecisionTree.bindTree (trivMaxTree T₃ fb K_triv) fun m₂ =>
            ParallelDecisionTree.bindTree (apxmTree ε C_or N₀ K₀ Finset.univ m₂) fun T₄ =>
              if T₄.card > 2100 * s then .leaf fb
              else trivMaxTree T₄ fb K_triv
      let Bad₃ : Set (Finset (Fin n)) :=
        {R | target₁ ∉ R ∨
          (101 / 100 : ℝ) * (((insert m₁ H).filter fun i => y m₁ < y i).card : ℝ) + 1 <
            (R.card : ℝ)}
      have hstage2 : ∀ μa, IsClairvoyantDist ε μa →
          (((apxmTree ε C_or N₀ K₀ (insert m₁ H) m₁).evalDist (compOracle y) μa).toOuterMeasure
            Bad₃).toReal ≤ 1 / 90 := fun μa hμa => by
        obtain ⟨hret, hsize⟩ := hapxmErr (insert m₁ H) m₁ μa hμa
        exact apxmTree_bad_le (hret target₁ ht1_mem ht1_ge_m1) hsize
      -- Stage 3..5 conditioned on `T₃ ∉ Bad₃`
      have hf3_err : ∀ T₃, T₃ ∉ Bad₃ → ∀ μ₃, IsClairvoyantDist ε μ₃ →
          (((f3 T₃).evalDist (compOracle y) μ₃).toOuterMeasure
            {j | j ≠ maxIdx hn y}).toReal ≤ 1 / 1000 + 1 / 90 + 1 / 1000 := by
        intro T₃ hT₃_good μ₃ hμ₃
        simp only [Bad₃, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hT₃_good
        rcases hT₃_good with ⟨ht1_T₃, hcard_r⟩
        have hfilt_eq : ((insert m₁ H).filter fun i => y m₁ < y i) =
            H.filter fun i => y m₁ < y i := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hi, hlt⟩
            · exact absurd hlt (lt_irrefl _)
            · exact ⟨hi, hlt⟩
          · rintro ⟨hi, hlt⟩
            exact ⟨Or.inr hi, hlt⟩
        rw [hfilt_eq] at hcard_r
        have hT₃_card : T₃.card ≤ 21000 * s := by
          have h1 : ((H.filter fun i => y m₁ < y i).card : ℝ) ≤ 20000 * (s : ℝ) := by
            exact_mod_cast hH_gt
          have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
          have h2 : (T₃.card : ℝ) ≤ 21000 * (s : ℝ) := by linarith
          exact_mod_cast h2
        have hT₃_ne : T₃.Nonempty := ⟨target₁, ht1_T₃⟩
        obtain ⟨m₂_true, hm₂_mem, hm₂_max⟩ := Finset.exists_max_image T₃ y hT₃_ne
        have hnot_gt3 : ¬ (T₃.card > 21000 * s) := not_lt.mpr hT₃_card
        let f4 : Fin n → ParallelDecisionTree (CompQuery n) (Fin n) := fun m₂ =>
          ParallelDecisionTree.bindTree (apxmTree ε C_or N₀ K₀ Finset.univ m₂) fun T₄ =>
            if T₄.card > 2100 * s then .leaf fb
            else trivMaxTree T₄ fb K_triv
        have hf3_eq : f3 T₃ = ParallelDecisionTree.bindTree (trivMaxTree T₃ fb K_triv) f4 := by
          dsimp only [f3, f4]
          exact ite_eq_right hnot_gt3
        have hf3_aux : ∀ (t3 : ParallelDecisionTree (CompQuery n) (Fin n)),
            t3 = ParallelDecisionTree.bindTree (trivMaxTree T₃ fb K_triv) f4 →
            ∀ μ3', IsClairvoyantDist ε μ3' →
              ((t3.evalDist (compOracle y) μ3').toOuterMeasure {j | j ≠ maxIdx hn y}).toReal ≤
                1 / 1000 + (1 / 90 + 1 / 1000) := by
          intro t3 ht3 μ3' hμ3'
          subst ht3
          have htriv3 : ∀ μt, IsClairvoyantDist ε μt →
              (((trivMaxTree T₃ fb K_triv).evalDist (compOracle y) μt).toOuterMeasure
                {u | u ≠ m₂_true}).toReal ≤ 1 / 1000 := fun μt hμt => by
            have h1 := trivMaxTree_error_le T₃ fb K_triv hε0.le (by linarith) hy hm₂_mem hm₂_max hμt
            have hT₃_r : (T₃.card : ℝ) ≤ 21000 * (s : ℝ) := by exact_mod_cast hT₃_card
            exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hT₃_r (by positivity)) hK_triv)
          -- Stage 4..5 conditioned on `m₂ = m₂_true`
          have hf4_err : ∀ μ4, IsClairvoyantDist ε μ4 →
              (((f4 m₂_true).evalDist (compOracle y) μ4).toOuterMeasure
                {j | j ≠ maxIdx hn y}).toReal ≤ 1 / 90 + 1 / 1000 := fun μ4 hμ4 => by
            let f5 : Finset (Fin n) → ParallelDecisionTree (CompQuery n) (Fin n) := fun T₄ =>
              if T₄.card > 2100 * s then .leaf fb
              else trivMaxTree T₄ fb K_triv
            let Bad₄ : Set (Finset (Fin n)) :=
              {R | maxIdx hn y ∉ R ∨
                (101 / 100 : ℝ) * ((Finset.univ.filter fun i => y m₂_true < y i).card : ℝ) + 1 <
                  (R.card : ℝ)}
            have hstage4 : ∀ μa, IsClairvoyantDist ε μa →
                (((apxmTree ε C_or N₀ K₀ Finset.univ m₂_true).evalDist (compOracle y) μa)
                  |>.toOuterMeasure Bad₄).toReal ≤ 1 / 90 := fun μa hμa => by
              obtain ⟨hret, hsize⟩ := hapxmErr Finset.univ m₂_true μa hμa
              exact apxmTree_bad_le
                (hret (maxIdx hn y) (Finset.mem_univ _) (le_apply_maxIdx hn y m₂_true)) hsize
            have hf5_err : ∀ T₄, T₄ ∉ Bad₄ → ∀ μ5, IsClairvoyantDist ε μ5 →
                (((f5 T₄).evalDist (compOracle y) μ5).toOuterMeasure
                  {j | j ≠ maxIdx hn y}).toReal ≤ 1 / 1000 := by
              intro T₄ hT₄_good μ5 hμ5
              simp only [Bad₄, Set.mem_ofPred_eq, not_or, not_not, not_lt] at hT₄_good
              rcases hT₄_good with ⟨hmax_T₄, hcard4_r⟩
              have hm₂_ge_iStar : y iStar ≤ y m₂_true :=
                le_trans ht1_ge_iStar (hm₂_max target₁ ht1_T₃)
              have hsub_gt : (Finset.univ.filter fun j : Fin n => y m₂_true < y j) ⊆
                  Finset.univ.filter fun j : Fin n => y iStar < y j :=
                fun j hj => Finset.mem_filter.mpr
                  ⟨Finset.mem_univ j, lt_of_le_of_lt hm₂_ge_iStar (Finset.mem_filter.mp hj).2⟩
              have hgt2 : (Finset.univ.filter fun j : Fin n => y m₂_true < y j).card ≤ 2000 * s :=
                le_trans (Finset.card_le_card hsub_gt) hiStar_top
              have hT₄_card : T₄.card ≤ 2100 * s := by
                have h1 : ((Finset.univ.filter fun j : Fin n => y m₂_true < y j).card : ℝ) ≤
                    2000 * (s : ℝ) := by exact_mod_cast hgt2
                have hs_r : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
                have h2 : (T₄.card : ℝ) ≤ 2100 * (s : ℝ) := by linarith
                exact_mod_cast h2
              have hnot_gt4 : ¬ (T₄.card > 2100 * s) := not_lt.mpr hT₄_card
              have hf5_eq : f5 T₄ = trivMaxTree T₄ fb K_triv := ite_eq_right hnot_gt4
              have hf5_aux : ∀ (t5 : ParallelDecisionTree (CompQuery n) (Fin n)),
                  t5 = trivMaxTree T₄ fb K_triv → ∀ μ5', IsClairvoyantDist ε μ5' →
                    ((t5.evalDist (compOracle y) μ5').toOuterMeasure
                      {j | j ≠ maxIdx hn y}).toReal ≤ 1 / 1000 := by
                intro t5 ht5 μ5' hμ5'
                subst ht5
                have h1 := trivMaxTree_error_le T₄ fb K_triv hε0.le (by linarith) hy hmax_T₄
                  (fun i _ => le_apply_maxIdx hn y i) hμ5'
                have hT₄_r : (T₄.card : ℝ) ≤ 21000 * (s : ℝ) := by
                  have : T₄.card ≤ 21000 * s := by omega
                  exact_mod_cast this
                exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hT₄_r (by positivity))
                  hK_triv)
              exact hf5_aux (f5 T₄) hf5_eq μ5 hμ5
            obtain ⟨μa, hμa, hle⟩ := ParallelDecisionTree.clairvoyant_bindTree_le
              (by norm_num : (0 : ℝ) ≤ 1 / 1000)
              (apxmTree ε C_or N₀ K₀ Finset.univ m₂_true) f5 (compOracle y)
              (fun T₄ => T₄ ∉ Bad₄) (fun j => j ≠ maxIdx hn y) hμ4
              (fun T₄ hT₄ μ5 hμ5 => hf5_err T₄ hT₄ μ5 hμ5)
            have ha := hstage4 μa hμa
            have hset : {a : Finset (Fin n) | ¬ a ∉ Bad₄} = Bad₄ := by ext R; simp
            rw [hset] at hle
            linarith
          obtain ⟨μt, hμt, hle⟩ := ParallelDecisionTree.clairvoyant_bindTree_le
            (by norm_num : (0 : ℝ) ≤ 1 / 90 + 1 / 1000)
            (trivMaxTree T₃ fb K_triv) f4 (compOracle y)
            (fun u => u = m₂_true) (fun j => j ≠ maxIdx hn y) hμ3'
            (fun u hu μ4 hμ4 => by subst hu; exact hf4_err μ4 hμ4)
          have ht := htriv3 μt hμt
          linarith
        have hres := hf3_aux (f3 T₃) hf3_eq μ₃ hμ₃
        linarith
      obtain ⟨μa, hμa, hle⟩ := ParallelDecisionTree.clairvoyant_bindTree_le
        (by norm_num : (0 : ℝ) ≤ 1 / 1000 + 1 / 90 + 1 / 1000)
        (apxmTree ε C_or N₀ K₀ (insert m₁ H) m₁) f3 (compOracle y)
        (fun T₃ => T₃ ∉ Bad₃) (fun j => j ≠ maxIdx hn y) hμ₂
        (fun T₃ hT₃ μ₃ hμ₃ => hf3_err T₃ hT₃ μ₃ hμ₃)
      have ha := hstage2 μa hμa
      have hset : {a : Finset (Fin n) | ¬ a ∉ Bad₃} = Bad₃ := by ext R; simp
      rw [hset] at hle
      linarith
    obtain ⟨μ₁, hμ₁, hle⟩ := ParallelDecisionTree.clairvoyant_bindTree_le
      (by norm_num : (0 : ℝ) ≤ 25 / 1000)
      (trivMaxTree T₁ fb K_triv) f2 (compOracle y)
      (fun u => u = m₁) (fun j => j ≠ maxIdx hn y) hμ'
      (fun u hu μ₂ hμ₂ => by subst hu; exact hf2_err μ₂ hμ₂)
    have h1 := htriv1 μ₁ hμ₁
    linarith
  exact hmain (reischukCore ε C_or N₀ K₀ K_triv fb s p K₁ K₂ seeds) hcore_eq μ hμ

/-! ### Core Derandomized Family Using `O(log n)` Random Bits -/

/-- Large-regime clairvoyant error bound (`≤ 7 / 100`) for `reischukCore` averaged over `8 * B`
uniformly random bits via `decodeFourZMod`. -/
private theorem reischuk_large_clairvoyant_error_le {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16)
    {C_or N₀ K₀ K_triv n : ℕ} (hn : 0 < n) (fb : Fin n) (s p B K₁ K₂ : ℕ) [Fact p.Prime]
    (hs_le : s ^ 3 ≤ n) (hn_lt_2s3 : n ≤ 2 * s ^ 3) (hs4000 : 4000 ≤ s)
    (hnp : n < p) (hB_ge : Nat.clog 2 p + 4 ≤ B)
    (hK₁_pos : 0 < K₁) (hK₂_pos : 0 < K₂) (hK₁_le_p : K₁ ≤ p) (hK₂_le_p : K₂ ≤ p)
    (hK₁_lo : (p : ℝ) / (20 * (s : ℝ) ^ 2) ≤ (K₁ : ℝ))
    (hK₁_hi : (K₁ : ℝ) ≤ (p : ℝ) / (19 * (s : ℝ) ^ 2))
    (hK₂_lo : (p : ℝ) / (20 * (s : ℝ)) ≤ (K₂ : ℝ))
    (hK₂_hi : (K₂ : ℝ) ≤ (p : ℝ) / (19 * (s : ℝ)))
    (hK_triv_err : (21000 * (s : ℝ)) * (2 * Real.sqrt (ε * (1 - ε))) ^ K_triv ≤ 1 / 1000)
    (hapxmErr : ∀ {U : Type} [LinearOrder U] {y : Fin n → U}, Function.Injective y →
      ∀ (S : Finset (Fin n)) (u : Fin n)
        (μ : PMF ((apxmTree ε C_or N₀ K₀ S u).Site → Bool)), IsClairvoyantDist ε μ →
          (∀ target ∈ S, y u ≤ y target →
            ((ParallelDecisionTree.evalDist (apxmTree ε C_or N₀ K₀ S u) (compOracle y) μ)
              |>.toOuterMeasure {R | target ∉ R}).toReal ≤ 1 / 40000) ∧
          ((ParallelDecisionTree.evalDist (apxmTree ε C_or N₀ K₀ S u) (compOracle y) μ)
            |>.toOuterMeasure {R | (101 / 100 : ℝ) *
              ((S.filter fun i => y u < y i).card : ℝ) + 1 < (R.card : ℝ)}).toReal ≤ 1 / 100) :
    RandPNCTComputesMaxClairvoyant hn ε (7 / 100)
      ((uniformOfFintype (Fin (8 * B) → Bool)).map fun bits =>
        reischukCore ε C_or N₀ K₀ K_triv fb s p K₁ K₂ (decodeFourZMod p B bits)) := by
  classical
  have hs_pos : 0 < s := by omega
  have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let treeOf : (Fin (8 * B) → Bool) → ParallelDecisionTree (CompQuery n) (Fin n) :=
    fun bits => reischukCore ε C_or N₀ K₀ K_triv fb s p K₁ K₂ (decodeFourZMod p B bits)
  intro U _ y hy adv hadv
  have h2000s2_le : 2000 * s ^ 2 ≤ n := by
    have : 2000 * s ^ 2 ≤ s ^ 3 := by nlinarith
    omega
  have h2000s_le : 2000 * s ≤ n := by
    have : 2000 * s ≤ 2000 * s ^ 2 := by nlinarith
    omega
  obtain ⟨Top₁, hTop₁_card, hTop₁_gt⟩ := exists_topK_of_inj hy (2000 * s ^ 2) h2000s2_le
  obtain ⟨Top₂, hTop₂_card, hTop₂_gt⟩ := exists_topK_of_inj hy (2000 * s) h2000s_le
  have hTop₁_ne : Top₁.Nonempty := Finset.card_pos.mp (by rw [hTop₁_card]; positivity)
  have hTop₂_ne : Top₂.Nonempty := Finset.card_pos.mp (by rw [hTop₂_card]; positivity)
  let Bad1 : ZMod p × ZMod p → Prop := fun ab₁ => 20 * s < (hashSet n p K₁ ab₁).card
  let Bad2 : ZMod p × ZMod p → Prop := fun ab₁ => Top₁ ∩ hashSet n p K₁ ab₁ = ∅
  let Bad4 : ZMod p × ZMod p → Prop := fun ab₂ => Top₂ ∩ hashSet n p K₂ ab₂ = ∅
  let m1Of : ZMod p × ZMod p → Fin n := fun ab₁ =>
    if hne : (hashSet n p K₁ ab₁).Nonempty then
      Classical.choose (Finset.exists_max_image (hashSet n p K₁ ab₁) y hne)
    else fb
  let Bad3 : ZMod p × ZMod p → ZMod p × ZMod p → Prop := fun ab₁ ab₂ =>
    20000 * s < ((Finset.univ.filter fun i => y (m1Of ab₁) < y i) ∩ hashSet n p K₂ ab₂).card
  let Bad : (ZMod p × ZMod p) × (ZMod p × ZMod p) → Prop := fun seeds =>
    Bad1 seeds.1 ∨ Bad2 seeds.1 ∨ (¬ Bad2 seeds.1 ∧ Bad3 seeds.1 seeds.2) ∨ Bad4 seeds.2
  -- Bound the fraction of bad seeds over `((ZMod p)²)²` by `4 / 100`
  have hfrac1 : ((Finset.univ.filter fun ab₁ : ZMod p × ZMod p => Bad1 ab₁).card : ℝ) /
      (p : ℝ) ^ 2 ≤ 1 / 100 := by
    have hm := hashSet_card_gt_le n p K₁ hK₁_le_p Finset.univ
      (M := (20 * s : ℝ)) (by positivity)
    have hfilt_eq : (Finset.univ.filter fun ab₁ : ZMod p × ZMod p => Bad1 ab₁) =
        Finset.univ.filter fun ab₁ : ZMod p × ZMod p =>
          (20 * s : ℝ) < ((Finset.univ ∩ hashSet n p K₁ ab₁).card : ℝ) := by
      ext ab₁
      simp only [Bad1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.univ_inter]
      exact_mod_cast Iff.rfl
    rw [hfilt_eq]
    refine le_trans hm ?_
    rw [Finset.card_univ, Fintype.card_fin]
    have hn_r : (n : ℝ) ≤ 2 * (s : ℝ) ^ 3 := by exact_mod_cast hn_lt_2s3
    have hK1_div : (K₁ : ℝ) / (p : ℝ) ≤ 1 / (19 * (s : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ hp_pos (by positivity)]
      have := mul_le_mul_of_nonneg_right hK₁_hi (by positivity : (0 : ℝ) ≤ 19 * (s : ℝ) ^ 2)
      have heq : (p : ℝ) / (19 * (s : ℝ) ^ 2) * (19 * (s : ℝ) ^ 2) = (p : ℝ) :=
        div_mul_cancel₀ _ (by positivity)
      linarith
    calc ((n : ℝ) * (K₁ : ℝ) / (p : ℝ)) / (20 * (s : ℝ))
        = (n : ℝ) * ((K₁ : ℝ) / (p : ℝ)) / (20 * (s : ℝ)) := by ring
      _ ≤ (2 * (s : ℝ) ^ 3) * (1 / (19 * (s : ℝ) ^ 2)) / (20 * (s : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hn_r hK1_div (by positivity) (by positivity)
      _ = 1 / 190 := by field_simp [hs_r.ne']; ring
      _ ≤ 1 / 100 := by norm_num
  have hfrac2 : ((Finset.univ.filter fun ab₁ : ZMod p × ZMod p => Bad2 ab₁).card : ℝ) /
      (p : ℝ) ^ 2 ≤ 1 / 100 := by
    have hc := hashSet_disjoint_le n p K₁ hnp hK₁_le_p hK₁_pos hTop₁_ne
    refine le_trans hc ?_
    rw [hTop₁_card]
    have hdenom : 100 * (p : ℝ) ≤ ((2000 * s ^ 2 : ℕ) : ℝ) * (K₁ : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left hK₁_lo (by positivity : (0 : ℝ) ≤ 2000 * (s : ℝ) ^ 2)
      have heq : 2000 * (s : ℝ) ^ 2 * ((p : ℝ) / (20 * (s : ℝ) ^ 2)) = 100 * (p : ℝ) := by
        field_simp [hs_r.ne']; ring
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hfrac4 : ((Finset.univ.filter fun ab₂ : ZMod p × ZMod p => Bad4 ab₂).card : ℝ) /
      (p : ℝ) ^ 2 ≤ 1 / 100 := by
    have hc := hashSet_disjoint_le n p K₂ hnp hK₂_le_p hK₂_pos hTop₂_ne
    refine le_trans hc ?_
    rw [hTop₂_card]
    have hdenom : 100 * (p : ℝ) ≤ ((2000 * s : ℕ) : ℝ) * (K₂ : ℝ) := by
      push_cast
      have := mul_le_mul_of_nonneg_left hK₂_lo (by positivity : (0 : ℝ) ≤ 2000 * (s : ℝ))
      have heq : 2000 * (s : ℝ) * ((p : ℝ) / (20 * (s : ℝ))) = 100 * (p : ℝ) := by
        field_simp [hs_r.ne']; ring
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hfrac3 : ∀ ab₁ : ZMod p × ZMod p, ¬ Bad2 ab₁ →
      ((Finset.univ.filter fun ab₂ : ZMod p × ZMod p => Bad3 ab₁ ab₂).card : ℝ) /
        (p : ℝ) ^ 2 ≤ 1 / 100 := by
    intro ab₁ hnot2
    have hne_inter : (Top₁ ∩ hashSet n p K₁ ab₁).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hnot2
    obtain ⟨i₀, hi₀⟩ := hne_inter
    have hi₀_top : i₀ ∈ Top₁ := (Finset.mem_inter.mp hi₀).1
    have hi₀_T1 : i₀ ∈ hashSet n p K₁ ab₁ := (Finset.mem_inter.mp hi₀).2
    have hT1_ne : (hashSet n p K₁ ab₁).Nonempty := ⟨i₀, hi₀_T1⟩
    have hm1_max : ∀ i ∈ hashSet n p K₁ ab₁, y i ≤ y (m1Of ab₁) := by
      dsimp only [m1Of]
      rw [dite_eq_left hT1_ne]
      exact (Classical.choose_spec (Finset.exists_max_image (hashSet n p K₁ ab₁) y hT1_ne)).2
    have hy_ge : y i₀ ≤ y (m1Of ab₁) := hm1_max i₀ hi₀_T1
    let W₁ : Finset (Fin n) := Finset.univ.filter fun i => y (m1Of ab₁) < y i
    have hW₁_le : W₁.card ≤ 2000 * s ^ 2 := by
      have hsub : W₁ ⊆ Finset.univ.filter fun j => y i₀ < y j :=
        fun j hj => Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, lt_of_le_of_lt hy_ge (Finset.mem_filter.mp hj).2⟩
      exact le_trans (Finset.card_le_card hsub) (hTop₁_gt i₀ hi₀_top)
    have hm := hashSet_card_gt_le n p K₂ hK₂_le_p W₁ (M := (20000 * s : ℝ)) (by positivity)
    have hfilt_eq : (Finset.univ.filter fun ab₂ : ZMod p × ZMod p => Bad3 ab₁ ab₂) =
        Finset.univ.filter fun ab₂ : ZMod p × ZMod p =>
          (20000 * s : ℝ) < ((W₁ ∩ hashSet n p K₂ ab₂).card : ℝ) := by
      ext ab₂
      simp only [Bad3, W₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact_mod_cast Iff.rfl
    rw [hfilt_eq]
    refine le_trans hm ?_
    have hW1_r : (W₁.card : ℝ) ≤ 2000 * (s : ℝ) ^ 2 := by exact_mod_cast hW₁_le
    have hK2_div : (K₂ : ℝ) / (p : ℝ) ≤ 1 / (19 * (s : ℝ)) := by
      rw [div_le_div_iff₀ hp_pos (by positivity)]
      have := mul_le_mul_of_nonneg_right hK₂_hi (by positivity : (0 : ℝ) ≤ 19 * (s : ℝ))
      have heq : (p : ℝ) / (19 * (s : ℝ)) * (19 * (s : ℝ)) = (p : ℝ) :=
        div_mul_cancel₀ _ (by positivity)
      linarith
    calc ((W₁.card : ℝ) * (K₂ : ℝ) / (p : ℝ)) / (20000 * (s : ℝ))
        = (W₁.card : ℝ) * ((K₂ : ℝ) / (p : ℝ)) / (20000 * (s : ℝ)) := by ring
      _ ≤ (2000 * (s : ℝ) ^ 2) * (1 / (19 * (s : ℝ))) / (20000 * (s : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hW1_r hK2_div (by positivity) (by positivity)
      _ = 1 / 190 := by field_simp [hs_r.ne']; ring
      _ ≤ 1 / 100 := by norm_num
  have hBad_frac :
      (∑ seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p),
          if Bad seeds then (1 : ℝ) else 0) / (p : ℝ) ^ 4 ≤ 4 / 100 := by
    have hor4 : ∀ {p1 p2 p3 p4 : Prop}
        [Decidable (p1 ∨ p2 ∨ (¬ p2 ∧ p3) ∨ p4)]
        [Decidable p1] [Decidable p2] [Decidable (¬ p2 ∧ p3)] [Decidable p4],
        (if p1 ∨ p2 ∨ (¬ p2 ∧ p3) ∨ p4 then (1 : ℝ) else 0) ≤
          (if p1 then (1 : ℝ) else 0) + (if p2 then (1 : ℝ) else 0) +
          (if ¬ p2 ∧ p3 then (1 : ℝ) else 0) + (if p4 then (1 : ℝ) else 0) := by
      intro p1 p2 p3 p4 _ _ _ _ _
      by_cases h1 : p1 <;> by_cases h2 : p2 <;> by_cases h3 : p3 <;> by_cases h4 : p4 <;>
        simp [h1, h2, h3, h4]
    have hsum_le :
        (∑ seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p),
            if Bad seeds then (1 : ℝ) else 0) ≤
          (∑ seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p),
              if Bad1 seeds.1 then (1 : ℝ) else 0) +
          (∑ seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p),
              if Bad2 seeds.1 then (1 : ℝ) else 0) +
          (∑ seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p),
              if ¬ Bad2 seeds.1 ∧ Bad3 seeds.1 seeds.2 then (1 : ℝ) else 0) +
          (∑ seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p),
              if Bad4 seeds.2 then (1 : ℝ) else 0) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun seeds _ => ?_
      dsimp only [Bad]
      exact hor4
    have hcard_p2 : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) ^ 2 := by
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, sq]
    have hp4 : (p : ℝ) ^ 2 * (p : ℝ) ^ 2 = (p : ℝ) ^ 4 := by ring
    have hs1 : (∑ seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p),
        if Bad1 seeds.1 then (1 : ℝ) else 0) ≤ (1 / 100 : ℝ) * (p : ℝ) ^ 4 := by
      calc (∑ seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p),
              if Bad1 seeds.1 then (1 : ℝ) else 0)
          = ∑ ab₁ : ZMod p × ZMod p, ∑ _ab₂ : ZMod p × ZMod p,
              if Bad1 ab₁ then (1 : ℝ) else 0 := Fintype.sum_prod_type _
        _ = ∑ ab₁ : ZMod p × ZMod p, (p : ℝ) ^ 2 * (if Bad1 ab₁ then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p2]
        _ = (p : ℝ) ^ 2 *
              ((Finset.univ.filter fun ab₁ : ZMod p × ZMod p => Bad1 ab₁).card : ℝ) := by
              rw [← Finset.mul_sum, Finset.sum_boole]
        _ ≤ (1 / 100 : ℝ) * (p : ℝ) ^ 4 := by
              have h1 := (div_le_iff₀ (sq_pos_of_pos hp_pos)).mp hfrac1
              nlinarith [sq_nonneg (p : ℝ), hp4]
    have hs2 : (∑ seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p),
        if Bad2 seeds.1 then (1 : ℝ) else 0) ≤ (1 / 100 : ℝ) * (p : ℝ) ^ 4 := by
      calc (∑ seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p),
              if Bad2 seeds.1 then (1 : ℝ) else 0)
          = ∑ ab₁ : ZMod p × ZMod p, ∑ _ab₂ : ZMod p × ZMod p,
              if Bad2 ab₁ then (1 : ℝ) else 0 := Fintype.sum_prod_type _
        _ = ∑ ab₁ : ZMod p × ZMod p, (p : ℝ) ^ 2 * (if Bad2 ab₁ then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p2]
        _ = (p : ℝ) ^ 2 *
              ((Finset.univ.filter fun ab₁ : ZMod p × ZMod p => Bad2 ab₁).card : ℝ) := by
              rw [← Finset.mul_sum, Finset.sum_boole]
        _ ≤ (1 / 100 : ℝ) * (p : ℝ) ^ 4 := by
              have h2 := (div_le_iff₀ (sq_pos_of_pos hp_pos)).mp hfrac2
              nlinarith [sq_nonneg (p : ℝ), hp4]
    have hs4 : (∑ seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p),
        if Bad4 seeds.2 then (1 : ℝ) else 0) ≤ (1 / 100 : ℝ) * (p : ℝ) ^ 4 := by
      calc (∑ seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p),
              if Bad4 seeds.2 then (1 : ℝ) else 0)
          = ∑ ab₂ : ZMod p × ZMod p, ∑ _ab₁ : ZMod p × ZMod p,
              if Bad4 ab₂ then (1 : ℝ) else 0 := (Fintype.sum_prod_type _).trans Finset.sum_comm
        _ = ∑ ab₂ : ZMod p × ZMod p, (p : ℝ) ^ 2 * (if Bad4 ab₂ then (1 : ℝ) else 0) :=
              Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p2]
        _ = (p : ℝ) ^ 2 *
              ((Finset.univ.filter fun ab₂ : ZMod p × ZMod p => Bad4 ab₂).card : ℝ) := by
              rw [← Finset.mul_sum, Finset.sum_boole]
        _ ≤ (1 / 100 : ℝ) * (p : ℝ) ^ 4 := by
              have h4 := (div_le_iff₀ (sq_pos_of_pos hp_pos)).mp hfrac4
              nlinarith [sq_nonneg (p : ℝ), hp4]
    have hs3 : (∑ seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p),
        if ¬ Bad2 seeds.1 ∧ Bad3 seeds.1 seeds.2 then (1 : ℝ) else 0) ≤
        (1 / 100 : ℝ) * (p : ℝ) ^ 4 := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ ab₁ : ZMod p × ZMod p,
          (∑ ab₂ : ZMod p × ZMod p, if ¬ Bad2 ab₁ ∧ Bad3 ab₁ ab₂ then (1 : ℝ) else 0) ≤
            (1 / 100 : ℝ) * (p : ℝ) ^ 2 := fun ab₁ => by
        by_cases h2 : Bad2 ab₁
        · simp only [h2, not_true_eq_false, false_and, ite_false, Finset.sum_const_zero]
          positivity
        · simp only [h2, not_false_eq_true, true_and, Finset.sum_boole]
          exact (div_le_iff₀ (sq_pos_of_pos hp_pos)).mp (hfrac3 ab₁ h2)
      calc _ ≤ ∑ _ab₁ : ZMod p × ZMod p, (1 / 100 : ℝ) * (p : ℝ) ^ 2 :=
            Finset.sum_le_sum fun ab₁ _ => hinner ab₁
        _ = (p : ℝ) ^ 2 * ((1 / 100 : ℝ) * (p : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_p2]
        _ = (1 / 100 : ℝ) * (p : ℝ) ^ 4 := by ring
    rw [div_le_iff₀ (pow_pos hp_pos 4)]
    linarith
  -- Bound per-bitstring error by `(if Bad (decode bits) then 1 else 0) + 26 / 1000`
  have hper_bits : ∀ bits : Fin (8 * B) → Bool,
      (((treeOf bits).evalDist (compOracle y) (adv (treeOf bits))).toOuterMeasure
        {j | j ≠ maxIdx hn y}).toReal ≤
        (if Bad (decodeFourZMod p B bits) then (1 : ℝ) else 0) + 26 / 1000 := by
    intro bits
    by_cases hb : Bad (decodeFourZMod p B bits)
    · simp only [hb, ite_true]
      have hle1 := toOuterMeasure_le_one
        ((treeOf bits).evalDist (compOracle y) (adv (treeOf bits))) {j | j ≠ maxIdx hn y}
      have h1 : (((treeOf bits).evalDist (compOracle y) (adv (treeOf bits))).toOuterMeasure
          {j | j ≠ maxIdx hn y}).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
      linarith
    · simp only [hb, ite_false, zero_add]
      let seeds := decodeFourZMod p B bits
      have hnot1 : ¬ Bad1 seeds.1 := fun h => hb (Or.inl h)
      have hnot2 : ¬ Bad2 seeds.1 := fun h => hb (Or.inr (Or.inl h))
      have hnot3 : ¬ Bad3 seeds.1 seeds.2 := fun h => hb (Or.inr (Or.inr (Or.inl ⟨hnot2, h⟩)))
      have hnot4 : ¬ Bad4 seeds.2 := fun h => hb (Or.inr (Or.inr (Or.inr h)))
      have hT1_card : (hashSet n p K₁ seeds.1).card ≤ 20 * s := not_lt.mp hnot1
      have hT1_inter : (Top₁ ∩ hashSet n p K₁ seeds.1).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hnot2
      obtain ⟨i₀, hi₀⟩ := hT1_inter
      have hT1_ne : (hashSet n p K₁ seeds.1).Nonempty := ⟨i₀, (Finset.mem_inter.mp hi₀).2⟩
      have hm1_spec := Classical.choose_spec
        (Finset.exists_max_image (hashSet n p K₁ seeds.1) y hT1_ne)
      have hm1_mem : m1Of seeds.1 ∈ hashSet n p K₁ seeds.1 := by
        dsimp only [m1Of]; rw [dite_eq_left hT1_ne]; exact hm1_spec.1
      have hm1_max : ∀ i ∈ hashSet n p K₁ seeds.1, y i ≤ y (m1Of seeds.1) := by
        dsimp only [m1Of]; rw [dite_eq_left hT1_ne]; exact hm1_spec.2
      have hH_gt : ((hashSet n p K₂ seeds.2).filter fun i => y (m1Of seeds.1) < y i).card ≤
          20000 * s := by
        have heq : ((hashSet n p K₂ seeds.2).filter fun i => y (m1Of seeds.1) < y i) =
            (Finset.univ.filter fun i => y (m1Of seeds.1) < y i) ∩ hashSet n p K₂ seeds.2 := by
          ext i; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
        rw [heq]
        exact not_lt.mp hnot3
      have hTop2_inter : (Top₂ ∩ hashSet n p K₂ seeds.2).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hnot4
      obtain ⟨iStar, hiStar⟩ := hTop2_inter
      have hiStar_top : (Finset.univ.filter fun j : Fin n => y iStar < y j).card ≤ 2000 * s :=
        hTop₂_gt iStar (Finset.mem_inter.mp hiStar).1
      exact reischukCore_good_error_le hε0 hε16 hn fb s p K₁ K₂ hs_pos seeds hy
        hK_triv_err (hapxmErr hy) hT1_card hT1_ne hm1_mem hm1_max hH_gt
        (Finset.mem_inter.mp hiStar).2 hiStar_top (hadv (treeOf bits))
  -- Average over uniform `Fin (8 * B) → Bool`
  rw [PMF.bind_map, toOuterMeasure_bind_eq_tsum, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (toOuterMeasure_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul]
  have hts := (uniformOfFintype (Fin (8 * B) → Bool)).tsum_coe
  rw [tsum_fintype] at hts
  have hsum1 : ∑ bits : Fin (8 * B) → Bool,
      (uniformOfFintype (Fin (8 * B) → Bool) bits).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), hts, ENNReal.toReal_one]
  calc ∑ bits : Fin (8 * B) → Bool,
          (uniformOfFintype (Fin (8 * B) → Bool) bits).toReal *
            (((treeOf bits).evalDist (compOracle y) (adv (treeOf bits))).toOuterMeasure
              {j | j ≠ maxIdx hn y}).toReal
      ≤ ∑ bits : Fin (8 * B) → Bool,
          (uniformOfFintype (Fin (8 * B) → Bool) bits).toReal *
            ((if Bad (decodeFourZMod p B bits) then (1 : ℝ) else 0) + 26 / 1000) :=
        Finset.sum_le_sum fun bits _ =>
          mul_le_mul_of_nonneg_left (hper_bits bits) ENNReal.toReal_nonneg
    _ = (∑ bits : Fin (8 * B) → Bool,
          (uniformOfFintype (Fin (8 * B) → Bool) bits).toReal *
            if Bad (decodeFourZMod p B bits) then (1 : ℝ) else 0) + 26 / 1000 := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, one_mul]
    _ ≤ (102 / 100 : ℝ) *
          ((∑ seeds : (ZMod p × ZMod p) × (ZMod p × ZMod p),
            if Bad seeds then (1 : ℝ) else 0) / (p : ℝ) ^ 4) + 26 / 1000 := by
        have havg := avg_decodeFourZMod_le p B hB_ge
          (fun seeds => if Bad seeds then (1 : ℝ) else 0)
          (fun seeds => by split_ifs <;> norm_num)
        linarith
    _ ≤ (102 / 100 : ℝ) * (4 / 100 : ℝ) + 26 / 1000 := by linarith
    _ ≤ 7 / 100 := by norm_num

/-- Existence of a deterministic family `treeOf : (Fin (8 * B) → Bool) → PNCT` using
`8 * B = O(log n)` random bits, `≤ 7 * (logStar (1/ε) n + 1)` rounds, `≤ Q_max * n` comparisons,
and error `≤ 7 / 100` against ANY clairvoyant adversary when bits are chosen uniformly at random. -/
private theorem exists_derandomized_reischuk {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16) :
    ∃ Q_max : ℕ, 0 < Q_max ∧ ∀ (n : ℕ) (hn : 0 < n),
      let B : ℕ := Nat.clog 2 (2 * n) + 4
      ∃ treeOf : (Fin (8 * B) → Bool) → ParallelDecisionTree (CompQuery n) (Fin n),
        (∀ bits, (treeOf bits).rounds ≤ 7 * (logStar (1 / ε) (n : ℝ) + 1)) ∧
        (∀ bits, (treeOf bits).queries ≤ Q_max * n) ∧
        RandPNCTComputesMaxClairvoyant hn ε (7 / 100)
          ((uniformOfFintype (Fin (8 * B) → Bool)).map treeOf) := by
  classical
  obtain ⟨C_or, N₀, K₀, Q_apxm, hQ_apxm_pos, hapxm⟩ := exists_apxm_params hε0 hε16
  have hb_inv : 16 < 1 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hb_thr : Real.exp (1 / Real.exp 1) < 1 / ε := lt_trans exp_inv_exp_lt_two (by linarith)
  let c : ℝ := 2 * Real.sqrt (ε * (1 - ε))
  have hc_lt1 : c < 1 := two_mul_sqrt_mul_one_sub_lt_one hε0.le (by linarith)
  have hc_nn : 0 ≤ c := by positivity
  obtain ⟨W_triv, hW_triv⟩ : ∃ W : ℕ, c ^ W ≤ 1 / 2 := by
    obtain ⟨W, hW⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hc_lt1
    exact ⟨W, hW.le⟩
  let W₁ : ℕ := max W_triv 1
  have hW₁ : c ^ W₁ ≤ 1 / 2 := by
    calc c ^ W₁ ≤ c ^ W_triv := pow_le_pow_of_le_one hc_nn hc_lt1.le (le_max_left _ _)
      _ ≤ 1 / 2 := hW_triv
  obtain ⟨S₀, hS₀_ge, hS₀_bound⟩ := exists_threshold_mul_clog_le (230000000 * W₁) 30
  let K_small : ℕ := W₁ * (Nat.clog 2 (S₀ ^ 3 + 1) + 4)
  let Q_max : ℕ := max (2 * Q_apxm + 1) (S₀ ^ 3 * K_small) + 1
  refine ⟨Q_max, by positivity, fun n hn => ?_⟩
  let B : ℕ := Nat.clog 2 (2 * n) + 4
  let fb : Fin n := ⟨0, hn⟩
  obtain ⟨s, hs_le, hs_gt⟩ := exists_int_cbrt n
  by_cases hsmall : s < S₀
  · -- Small regime `n < S₀ ^ 3`: constant deterministic 1-round `trivMaxTree`
    let tSmall : ParallelDecisionTree (CompQuery n) (Fin n) := trivMaxTree Finset.univ fb K_small
    refine ⟨fun _ => tSmall, ?_, ?_, ?_⟩
    · intro _; rw [rounds_trivMaxTree]; omega
    · intro _
      rw [queries_trivMaxTree, Finset.card_univ, Fintype.card_fin]
      have hn_lt : n < S₀ ^ 3 := by
        calc n < (s + 1) ^ 3 := hs_gt
          _ ≤ S₀ ^ 3 := Nat.pow_le_pow_left hsmall 3
      have hdiv : n * (n - 1) / 2 ≤ S₀ ^ 3 * n := by
        calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ 2
          _ ≤ S₀ ^ 3 * n := by
              rw [mul_comm (S₀ ^ 3) n]
              exact Nat.mul_le_mul_left n (by omega)
      calc n * (n - 1) / 2 * K_small ≤ S₀ ^ 3 * n * K_small := Nat.mul_le_mul_right K_small hdiv
        _ = (S₀ ^ 3 * K_small) * n := by ring
        _ ≤ Q_max * n := Nat.mul_le_mul_right n (by omega)
    · intro U _ y hy adv hadv
      have hbind : ((uniformOfFintype (Fin (8 * B) → Bool)).map (fun _ => tSmall)).bind
          (fun t => t.evalDist (compOracle y) (adv t)) =
          tSmall.evalDist (compOracle y) (adv tSmall) := by
        rw [PMF.bind_map]
        have hconst : (uniformOfFintype (Fin (8 * B) → Bool)).bind
            (fun _ => tSmall.evalDist (compOracle y) (adv tSmall)) =
            tSmall.evalDist (compOracle y) (adv tSmall) := by
          ext a
          rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        exact hconst
      rw [hbind]
      have herr := trivMaxTree_error_le Finset.univ fb K_small hε0.le (by linarith) hy
        (Finset.mem_univ (maxIdx hn y)) (fun i _ => le_apply_maxIdx hn y i) (hadv tSmall)
      rw [Finset.card_univ, Fintype.card_fin] at herr
      have hn_lt : n < S₀ ^ 3 := by
        calc n < (s + 1) ^ 3 := hs_gt
          _ ≤ S₀ ^ 3 := Nat.pow_le_pow_left hsmall 3
      have hpow : c ^ K_small ≤ 1 / (16 * (S₀ ^ 3 + 1 : ℝ)) := by
        dsimp only [K_small]
        rw [pow_mul]
        have h1 : (c ^ W₁) ^ (Nat.clog 2 (S₀ ^ 3 + 1) + 4) ≤
            (1 / 2 : ℝ) ^ (Nat.clog 2 (S₀ ^ 3 + 1) + 4) :=
          pow_le_pow_left₀ (pow_nonneg hc_nn W₁) hW₁ _
        have h2 : (S₀ ^ 3 + 1 : ℕ) ≤ 2 ^ Nat.clog 2 (S₀ ^ 3 + 1) :=
          Nat.le_pow_clog (by norm_num) _
        have h2r : (S₀ ^ 3 + 1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (S₀ ^ 3 + 1) := by exact_mod_cast h2
        have h3 : (1 / 2 : ℝ) ^ (Nat.clog 2 (S₀ ^ 3 + 1) + 4) =
            1 / (16 * (2 : ℝ) ^ Nat.clog 2 (S₀ ^ 3 + 1)) := by
          rw [pow_add, one_div_pow, one_div_pow]; norm_num
        have h4 : 1 / (16 * (2 : ℝ) ^ Nat.clog 2 (S₀ ^ 3 + 1)) ≤ 1 / (16 * (S₀ ^ 3 + 1 : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      have hnr : (n : ℝ) ≤ (S₀ ^ 3 + 1 : ℝ) := by exact_mod_cast (by omega : n ≤ S₀ ^ 3 + 1)
      have hfin : (n : ℝ) * c ^ K_small ≤ 1 / 16 := by
        calc (n : ℝ) * c ^ K_small ≤ (S₀ ^ 3 + 1 : ℝ) * (1 / (16 * (S₀ ^ 3 + 1 : ℝ))) :=
              mul_le_mul hnr hpow (pow_nonneg hc_nn K_small) (by positivity)
          _ = 1 / 16 := by field_simp [(by positivity : (S₀ ^ 3 + 1 : ℝ) ≠ 0)]
      linarith
  · -- Large regime `S₀ ≤ s` (so `4000 ≤ s`, `s^3 ≤ n < (s + 1)^3`)
    push Not at hsmall
    have hs4000 : 4000 ≤ s := le_trans hS₀_ge hsmall
    have hs_pos : 0 < s := by omega
    have hs_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    obtain ⟨p, hp_prime, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hB_ge : Nat.clog 2 p + 4 ≤ B := by
      dsimp only [B]
      have := Nat.clog_mono_right 2 hp2n
      omega
    let K₁ : ℕ := Nat.ceil ((p : ℝ) / (20 * (s : ℝ) ^ 2))
    let K₂ : ℕ := Nat.ceil ((p : ℝ) / (20 * (s : ℝ)))
    have hn_lt_2s3 : n ≤ 2 * s ^ 3 := by
      have hcube : (s + 1) ^ 3 ≤ 2 * s ^ 3 := by nlinarith
      omega
    have hp_gt_s3 : (s : ℝ) ^ 3 < (p : ℝ) := by
      have : s ^ 3 < p := lt_of_le_of_lt hs_le hnp
      exact_mod_cast this
    have hp_le_4s3 : (p : ℝ) ≤ 4 * (s : ℝ) ^ 3 := by
      have : p ≤ 4 * s ^ 3 := by omega
      exact_mod_cast this
    have hK₁_pos : 0 < K₁ := Nat.ceil_pos.mpr (by positivity)
    have hK₂_pos : 0 < K₂ := Nat.ceil_pos.mpr (by positivity)
    have hK₁_hi : (K₁ : ℝ) ≤ (p : ℝ) / (19 * (s : ℝ) ^ 2) := by
      have hlt : (K₁ : ℝ) < (p : ℝ) / (20 * (s : ℝ) ^ 2) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ (p : ℝ) / (380 * (s : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hs4 : (4000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4000
        have h380 : 380 * (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 3 := by nlinarith
        linarith
      have heq : (p : ℝ) / (20 * (s : ℝ) ^ 2) + (p : ℝ) / (380 * (s : ℝ) ^ 2) =
          (p : ℝ) / (19 * (s : ℝ) ^ 2) := by field_simp [hs_r.ne']; ring
      linarith
    have hK₂_hi : (K₂ : ℝ) ≤ (p : ℝ) / (19 * (s : ℝ)) := by
      have hlt : (K₂ : ℝ) < (p : ℝ) / (20 * (s : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h1 : (1 : ℝ) ≤ (p : ℝ) / (380 * (s : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hs4 : (4000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4000
        have h380 : 380 * (s : ℝ) ≤ (s : ℝ) ^ 3 := by nlinarith
        linarith
      have heq : (p : ℝ) / (20 * (s : ℝ)) + (p : ℝ) / (380 * (s : ℝ)) =
          (p : ℝ) / (19 * (s : ℝ)) := by field_simp [hs_r.ne']; ring
      linarith
    have hK₁_le_p : K₁ ≤ p := by
      have h1 : (K₁ : ℝ) ≤ (p : ℝ) := by
        refine le_trans hK₁_hi ?_
        rw [div_le_iff₀ (by positivity)]
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
        have h19 : (1 : ℝ) ≤ 19 * (s : ℝ) ^ 2 := by nlinarith
        nlinarith
      exact_mod_cast h1
    have hK₂_le_p : K₂ ≤ p := by
      have h1 : (K₂ : ℝ) ≤ (p : ℝ) := by
        refine le_trans hK₂_hi ?_
        rw [div_le_iff₀ (by positivity)]
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
        have h19 : (1 : ℝ) ≤ 19 * (s : ℝ) := by linarith
        nlinarith
      exact_mod_cast h1
    let L : ℕ := Nat.clog 2 (21000 * s + 1) + 12
    let K_triv : ℕ := W₁ * L
    have hL_le : L ≤ 30 + 3 * Nat.clog 2 s := by
      have hbound : 21000 * s + 1 ≤ 2 ^ 15 * s := by omega
      have hclog_le : Nat.clog 2 (21000 * s + 1) ≤ 15 + Nat.clog 2 s := by
        refine Nat.clog_le_of_le_pow ?_
        rw [pow_add]
        exact le_trans hbound (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by norm_num) s))
      dsimp only [L]
      omega
    have htriv_q_le : 230000000 * s ^ 2 * K_triv ≤ n := by
      have hS := hS₀_bound s hsmall
      have h1 : 230000000 * K_triv ≤ s := by
        calc 230000000 * K_triv = (230000000 * W₁) * L := by dsimp only [K_triv]; ring
          _ ≤ (230000000 * W₁) * (30 + 3 * Nat.clog 2 s) := Nat.mul_le_mul_left _ hL_le
          _ ≤ s := hS
      calc 230000000 * s ^ 2 * K_triv = s ^ 2 * (230000000 * K_triv) := by ring
        _ ≤ s ^ 2 * s := Nat.mul_le_mul_left _ h1
        _ = s ^ 3 := by ring
        _ ≤ n := hs_le
    have hK_triv_err : (21000 * (s : ℝ)) * c ^ K_triv ≤ 1 / 1000 := by
      have hpow : c ^ K_triv ≤ 1 / (4096 * (21000 * (s : ℝ) + 1)) := by
        dsimp only [K_triv, L]
        rw [pow_mul]
        have h1 : (c ^ W₁) ^ (Nat.clog 2 (21000 * s + 1) + 12) ≤
            (1 / 2 : ℝ) ^ (Nat.clog 2 (21000 * s + 1) + 12) :=
          pow_le_pow_left₀ (pow_nonneg hc_nn W₁) hW₁ _
        have h2 : (21000 * s + 1 : ℕ) ≤ 2 ^ Nat.clog 2 (21000 * s + 1) :=
          Nat.le_pow_clog (by norm_num) _
        have h2r : (21000 * (s : ℝ) + 1) ≤ (2 : ℝ) ^ Nat.clog 2 (21000 * s + 1) := by
          exact_mod_cast h2
        have h3 : (1 / 2 : ℝ) ^ (Nat.clog 2 (21000 * s + 1) + 12) =
            1 / (4096 * (2 : ℝ) ^ Nat.clog 2 (21000 * s + 1)) := by
          rw [pow_add, one_div_pow, one_div_pow]; norm_num
        have h4 : 1 / (4096 * (2 : ℝ) ^ Nat.clog 2 (21000 * s + 1)) ≤
            1 / (4096 * (21000 * (s : ℝ) + 1)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      calc (21000 * (s : ℝ)) * c ^ K_triv
          ≤ (21000 * (s : ℝ) + 1) * (1 / (4096 * (21000 * (s : ℝ) + 1))) :=
            mul_le_mul (by linarith) hpow (pow_nonneg hc_nn K_triv) (by positivity)
        _ = 1 / 4096 := by field_simp [(by positivity : (21000 * (s : ℝ) + 1) ≠ 0)]
        _ ≤ 1 / 1000 := by norm_num
    let treeOf : (Fin (8 * B) → Bool) → ParallelDecisionTree (CompQuery n) (Fin n) :=
      fun bits => reischukCore ε C_or N₀ K₀ K_triv fb s p K₁ K₂ (decodeFourZMod p B bits)
    refine ⟨treeOf, ?_, ?_, ?_⟩
    · intro bits
      have hr := rounds_reischukCore_le (K_triv := K_triv) fb s p K₁ K₂
        (decodeFourZMod p B bits) hb_thr (fun S u => (hapxm n S u).1)
      dsimp only [treeOf]
      omega
    · intro bits
      have hq := queries_reischukCore_le (K_triv := K_triv) (Q_apxm := Q_apxm) fb s p K₁ K₂
        (decodeFourZMod p B bits) (fun S u => (hapxm n S u).2.1)
      calc (treeOf bits).queries ≤ 2 * Q_apxm * n + 230000000 * s ^ 2 * K_triv := hq
        _ ≤ 2 * Q_apxm * n + n := Nat.add_le_add_left htriv_q_le _
        _ = (2 * Q_apxm + 1) * n := by ring
        _ ≤ Q_max * n := Nat.mul_le_mul_right n (by omega)
    · -- Clairvoyant error bound ≤ 7 / 100 via `reischuk_large_clairvoyant_error_le`
      exact reischuk_large_clairvoyant_error_le hε0 hε16 hn fb s p B K₁ K₂ hs_le hn_lt_2s3 hs4000
        hnp hB_ge hK₁_pos hK₂_pos hK₁_le_p hK₂_le_p (Nat.le_ceil _) hK₁_hi (Nat.le_ceil _) hK₂_hi
        hK_triv_err (fun hy S u μ hμ => (hapxm n S u).2.2 hy μ hμ)

/-! ### Theorem 1.3: Randomized Noisy `MAX_n` Upper Bound and Full Tradeoff -/

/-- **Theorem 1.3 (Upper Bound)**: for every `ε ∈ (0, 1 / 16)`, there exists `Q_max = Q_max(ε)`
such that for every `n ≥ 1`, there is a randomized PNCT using at most
`7 * (log_{1/ε}^*(n) + 1)` rounds and `Q_max * n` comparisons that computes `MAX_n` with error
at most `1 / 4` in the clairvoyant, static, and random noise models. -/
theorem theorem_1_3_rand_max_upper_bound {ε : ℝ} (hε0 : 0 < ε) (hε16 : ε < 1 / 16) :
    ∃ Q_max : ℕ, 0 < Q_max ∧ ∀ (n : ℕ) (hn : 0 < n),
      ∃ T : RandomizedPDT (CompQuery n) (Fin n),
        T.RoundsLe (7 * (logStar (1 / ε) (n : ℝ) + 1)) ∧
        T.QueriesLe (Q_max * n) ∧
        RandPNCTComputesMaxClairvoyant hn ε (1 / 4) T ∧
        RandPNCTComputesMaxStatic hn ε (1 / 4) T ∧
        RandPNCTComputesMaxRandom hn ε (1 / 4) T := by
  obtain ⟨Q_max, hQpos, hderand⟩ := exists_derandomized_reischuk hε0 hε16
  refine ⟨Q_max, hQpos, fun n hn => ?_⟩
  obtain ⟨treeOf, hR, hQ, hclair7⟩ := hderand n hn
  let B : ℕ := Nat.clog 2 (2 * n) + 4
  let T : RandomizedPDT (CompQuery n) (Fin n) :=
    (uniformOfFintype (Fin (8 * B) → Bool)).map treeOf
  have hTR : T.RoundsLe (7 * (logStar (1 / ε) (n : ℝ) + 1)) := by
    intro t ht
    rcases (PMF.mem_support_map_iff _ _ _).mp ht with ⟨bits, _, rfl⟩
    exact hR bits
  have hTQ : T.QueriesLe (Q_max * n) := by
    intro t ht
    rcases (PMF.mem_support_map_iff _ _ _).mp ht with ⟨bits, _, rfl⟩
    exact hQ bits
  have hclair : RandPNCTComputesMaxClairvoyant hn ε (1 / 4) T :=
    fun y hy adv hadv => le_trans (hclair7 y hy adv hadv) (by norm_num)
  have hstat : RandPNCTComputesMaxStatic hn ε (1 / 4) T := hclair.toStatic (by linarith)
  have hrand : RandPNCTComputesMaxRandom hn ε (1 / 4) T := hstat.toRandom hε0.le
  exact ⟨T, hTR, hTQ, hclair, hstat, hrand⟩

/-- **Theorem 1.3 (Full Tradeoff)**: for every `ε ∈ (0, 1 / 32]`:
1. (**Upper bound**) there exists `Q_max = Q_max(ε)` such that for every `n ≥ 1`, a randomized
   PNCT computes `MAX_n` in at most `7 * (log_{1/ε}^*(n) + 1)` rounds and `Q_max * n` comparisons
   with error at most `1 / 4` against clairvoyant, static, and random noise; and
2. (**Lower bound**) for every query factor `K`, there exists `C = C(ε, K)` such that any
   randomized PNCT computing `MAX_n` with error at most `1 / 4` in `r ≥ 1` rounds and at most
   `K * n` comparisons (under random, static, or clairvoyant noise) requires
   `log_{1/ε}^*(n) ≤ r + C`. -/
theorem theorem_1_3_rand_max_tradeoff {ε : ℝ} (hε0 : 0 < ε) (hε32 : ε ≤ 1 / 32) :
    (∃ Q_max : ℕ, 0 < Q_max ∧ ∀ (n : ℕ) (hn : 0 < n),
      ∃ T : RandomizedPDT (CompQuery n) (Fin n),
        T.RoundsLe (7 * (logStar (1 / ε) (n : ℝ) + 1)) ∧
        T.QueriesLe (Q_max * n) ∧
        RandPNCTComputesMaxClairvoyant hn ε (1 / 4) T ∧
        RandPNCTComputesMaxStatic hn ε (1 / 4) T ∧
        RandPNCTComputesMaxRandom hn ε (1 / 4) T) ∧
    (∀ K : ℝ, ∃ C : ℕ, ∀ (n r Q : ℕ) (hn : 0 < n), 0 < r → (Q : ℝ) ≤ K * (n : ℝ) →
      ∀ (T : RandomizedPDT (CompQuery n) (Fin n)),
        T.RoundsLe r → T.QueriesLe Q → RandPNCTComputesMaxRandom hn ε (1 / 4) T →
        logStar (1 / ε) n ≤ r + C) :=
  ⟨theorem_1_3_rand_max_upper_bound hε0 (by linarith),
    fun K => theorem_1_3_rand_max_lower_bound (K := K) hε0 hε32⟩

/-! ### Corollary 1.4: Deterministic Noisy `MAX_n` Under Random Noise -/

/-- **Corollary 1.4** (Deterministic PNCT for `MAX_n` under random noise): for every
`ε ∈ (0, 1 / 32]`:
1. (**Upper bound**) there exists `Q_det = Q_det(ε)` such that for every `n ≥ 1`, there is a
   **deterministic** PNCT computing `MAX_n` with error at most `1 / 4` under the random noise
   model using at most `8 * (log_{1/ε}^*(n) + 1)` rounds and `Q_det * n` comparisons; and
2. (**Lower bound**) for every query factor `K`, there exists `C = C(ε, K)` such that any
   deterministic PNCT computing `MAX_n` with error at most `1 / 4` in `r ≥ 1` rounds and at most
   `K * n` comparisons under the random noise model requires `log_{1/ε}^*(n) ≤ r + C`. -/
theorem corollary_1_4_det_max_random_noise {ε : ℝ} (hε0 : 0 < ε) (hε32 : ε ≤ 1 / 32) :
    (∃ Q_det : ℕ, 0 < Q_det ∧ ∀ (n : ℕ) (hn : 0 < n),
      ∃ t : ParallelDecisionTree (CompQuery n) (Fin n),
        t.rounds ≤ 8 * (logStar (1 / ε) (n : ℝ) + 1) ∧
        t.queries ≤ Q_det * n ∧
        DetPNCTComputesMaxRandom hn ε (1 / 4) t) ∧
    (∀ K : ℝ, ∃ C : ℕ, ∀ (n r Q : ℕ) (hn : 0 < n), 0 < r → (Q : ℝ) ≤ K * (n : ℝ) →
      ∀ (t : ParallelDecisionTree (CompQuery n) (Fin n)),
        t.rounds ≤ r → t.queries ≤ Q → DetPNCTComputesMaxRandom hn ε (1 / 4) t →
        logStar (1 / ε) n ≤ r + C) := by
  constructor
  · -- Upper bound via 1-round parallel von Neumann extraction + derandomized `reischukCore`
    obtain ⟨Q_max, hQpos, hderand⟩ := exists_derandomized_reischuk hε0 (by linarith)
    let c : ℝ := 2 * Real.sqrt (ε * (1 - ε))
    have hc_lt1 : c < 1 := two_mul_sqrt_mul_one_sub_lt_one hε0.le (by linarith)
    have hc_nn : 0 ≤ c := by positivity
    obtain ⟨W_triv, hW_triv⟩ : ∃ W : ℕ, c ^ W ≤ 1 / 2 := by
      obtain ⟨W, hW⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hc_lt1
      exact ⟨W, hW.le⟩
    let W₁ : ℕ := max W_triv 1
    have hW₁ : c ^ W₁ ≤ 1 / 2 :=
      le_trans (pow_le_pow_of_le_one hc_nn hc_lt1.le (le_max_left _ _)) hW_triv
    -- Threshold `N_vn` above which von Neumann extraction yields `8 * B` bits (fail prob ≤ 1/100)
    have hε1m_pos : 0 < ε * (1 - ε) := by
      have : 0 < 1 - ε := by linarith
      positivity
    let A_vn : ℕ := Nat.ceil (200 / (ε * (1 - ε))) + 1
    obtain ⟨N_vn0, _, hN_vn_bound⟩ := exists_threshold_mul_clog_le (8 * A_vn) 40
    let N_vn : ℕ := max (2 * N_vn0 + 4) (2 * A_vn + 4)
    let K_small : ℕ := W₁ * (Nat.clog 2 (N_vn + 1) + 4)
    let Q_det : ℕ := max (Q_max + 1) (N_vn * K_small) + 1
    refine ⟨Q_det, by positivity, fun n hn => ?_⟩
    let fb : Fin n := ⟨0, hn⟩
    by_cases hsmall : n < N_vn
    · -- Small `n < N_vn`: 1-round `trivMaxTree Finset.univ fb K_small`
      let tSmall := trivMaxTree Finset.univ fb K_small
      refine ⟨tSmall, ?_, ?_, ?_⟩
      · rw [rounds_trivMaxTree]; omega
      · rw [queries_trivMaxTree, Finset.card_univ, Fintype.card_fin]
        have hdiv : n * (n - 1) / 2 ≤ N_vn * n := by
          calc n * (n - 1) / 2 ≤ n * (n - 1) := Nat.div_le_self _ 2
            _ ≤ N_vn * n := by rw [mul_comm N_vn n]; exact Nat.mul_le_mul_left n (by omega)
        calc n * (n - 1) / 2 * K_small ≤ N_vn * n * K_small := Nat.mul_le_mul_right K_small hdiv
          _ = (N_vn * K_small) * n := by ring
          _ ≤ Q_det * n := Nat.mul_le_mul_right n (by omega)
      · intro U _ y hy
        rw [← tSmall.evalDist_randomNoise ε (compOracle y)]
        have herr := trivMaxTree_error_le Finset.univ fb K_small hε0.le (by linarith) hy
          (Finset.mem_univ (maxIdx hn y)) (fun i _ => le_apply_maxIdx hn y i)
          ((isStaticDist_randomDist hε0.le).isClairvoyantDist (by linarith))
        rw [Finset.card_univ, Fintype.card_fin] at herr
        have hpow : c ^ K_small ≤ 1 / (16 * (N_vn + 1 : ℝ)) := by
          dsimp only [K_small]
          rw [pow_mul]
          have h1 : (c ^ W₁) ^ (Nat.clog 2 (N_vn + 1) + 4) ≤
              (1 / 2 : ℝ) ^ (Nat.clog 2 (N_vn + 1) + 4) :=
            pow_le_pow_left₀ (pow_nonneg hc_nn W₁) hW₁ _
          have h2r : (N_vn + 1 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (N_vn + 1) := by
            exact_mod_cast Nat.le_pow_clog (by norm_num) (N_vn + 1)
          have h3 : (1 / 2 : ℝ) ^ (Nat.clog 2 (N_vn + 1) + 4) =
              1 / (16 * (2 : ℝ) ^ Nat.clog 2 (N_vn + 1)) := by
            rw [pow_add, one_div_pow, one_div_pow]; norm_num
          have h4 : 1 / (16 * (2 : ℝ) ^ Nat.clog 2 (N_vn + 1)) ≤ 1 / (16 * (N_vn + 1 : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
        have hnr : (n : ℝ) ≤ (N_vn + 1 : ℝ) := by exact_mod_cast (by omega : n ≤ N_vn + 1)
        have hfin : (n : ℝ) * c ^ K_small ≤ 1 / 16 := by
          calc (n : ℝ) * c ^ K_small ≤ (N_vn + 1 : ℝ) * (1 / (16 * (N_vn + 1 : ℝ))) :=
                mul_le_mul hnr hpow (pow_nonneg hc_nn K_small) (by positivity)
            _ = 1 / 16 := by field_simp [(by positivity : (N_vn + 1 : ℝ) ≠ 0)]
        linarith
    · -- Large `N_vn ≤ n`: 1-round `vnExtractTree` composed with `treeOf`
      push Not at hsmall
      have h2n : 2 ≤ n := by omega
      let B : ℕ := Nat.clog 2 (2 * n) + 4
      let M : ℕ := 8 * B
      obtain ⟨treeOf, hR, hQ, hclair7⟩ := hderand n hn
      let cont : Option (Fin M → Bool) → ParallelDecisionTree (CompQuery n) (Fin n)
        | none => .leaf fb
        | some bits => treeOf bits
      let tDet : ParallelDecisionTree (CompQuery n) (Fin n) :=
        ParallelDecisionTree.bindTree (vnExtractTree h2n M) cont
      refine ⟨tDet, ?_, ?_, ?_⟩
      · refine le_trans (ParallelDecisionTree.rounds_bindTree_le _ _
          (r := 7 * (logStar (1 / ε) (n : ℝ) + 1)) fun o => ?_) ?_
        · cases o with
          | none => simp [cont]
          | some bits => exact hR bits
        · rw [rounds_vnExtractTree]; omega
      · refine le_trans
          (ParallelDecisionTree.queries_bindTree_le _ _ (q := Q_max * n) fun o => ?_) ?_
        · cases o with
          | none => simp [cont]
          | some bits => exact hQ bits
        · rw [queries_vnExtractTree]
          have h2le : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
          have hmul : (Q_max + 1) * n ≤ Q_det * n := Nat.mul_le_mul_right n (by omega)
          have hring : n + Q_max * n = (Q_max + 1) * n := by ring
          omega
      · -- Random-noise error bound: `Pr[none] + 7 / 100 ≤ 1 / 100 + 7 / 100 ≤ 1 / 4`
        intro U _ y hy
        have hm_ge : N_vn0 ≤ n / 2 := by dsimp only [N_vn] at hsmall; omega
        have hm_ge_A : A_vn ≤ n / 2 := by dsimp only [N_vn] at hsmall; omega
        have hclog_2n : Nat.clog 2 (2 * n) ≤ Nat.clog 2 (n / 2) + 3 := by
          refine Nat.clog_le_of_le_pow ?_
          rw [pow_add]
          have h1 : 2 * n ≤ (n / 2) * 2 ^ 3 := by omega
          exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) (n / 2)))
        have hAM_le : A_vn * M ≤ n / 2 := by
          have hB_le : B ≤ 40 + 3 * Nat.clog 2 (n / 2) := by dsimp only [B]; omega
          calc A_vn * M = (8 * A_vn) * B := by dsimp only [M]; ring
            _ ≤ (8 * A_vn) * (40 + 3 * Nat.clog 2 (n / 2)) := Nat.mul_le_mul_left _ hB_le
            _ ≤ n / 2 := hN_vn_bound (n / 2) hm_ge
        have hAvn_ge : 200 / (ε * (1 - ε)) ≤ (A_vn : ℝ) := by
          have h1 : 200 / (ε * (1 - ε)) ≤ (Nat.ceil (200 / (ε * (1 - ε))) : ℝ) := Nat.le_ceil _
          have h2 : (Nat.ceil (200 / (ε * (1 - ε))) : ℝ) ≤ (A_vn : ℝ) := by
            dsimp only [A_vn]; push_cast; linarith
          linarith
        have hM_le : (M : ℝ) ≤ ε * (1 - ε) * ((n / 2 : ℕ) : ℝ) := by
          have hAM_r : (A_vn : ℝ) * (M : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hAM_le
          have h1 : (200 / (ε * (1 - ε))) * (M : ℝ) ≤ ((n / 2 : ℕ) : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_right hAvn_ge (Nat.cast_nonneg M)) hAM_r
          have h2 := mul_le_mul_of_nonneg_left h1 hε1m_pos.le
          have hEq : ε * (1 - ε) * (200 / (ε * (1 - ε)) * (M : ℝ)) = 200 * (M : ℝ) := by
            rw [← mul_assoc, mul_div_cancel₀ _ hε1m_pos.ne']
          linarith [Nat.cast_nonneg (α := ℝ) M]
        have hnone_le : ((vnExtractTree h2n M).evalRandom ε (compOracle y) none).toReal ≤
            1 / 100 := by
          have hcheb := vnExtractTree_none_le h2n M hε0 (by linarith) (compOracle y) hM_le
          have h200 : 200 / (ε * (1 - ε)) ≤ ((n / 2 : ℕ) : ℝ) :=
            le_trans hAvn_ge (by exact_mod_cast hm_ge_A)
          have hm_r : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by
            have : 0 < n / 2 := Nat.div_pos h2n two_pos
            exact_mod_cast this
          have h2 : 2 / (ε * (1 - ε) * ((n / 2 : ℕ) : ℝ)) ≤ 1 / 100 := by
            rw [div_le_div_iff₀ (mul_pos hε1m_pos hm_r) (by norm_num)]
            have h3 := mul_le_mul_of_nonneg_left h200 hε1m_pos.le
            have hEq : ε * (1 - ε) * (200 / (ε * (1 - ε))) = 200 :=
              mul_div_cancel₀ _ hε1m_pos.ne'
            linarith
          exact le_trans hcheb h2
        -- Expand `tDet.evalRandom` over `o : Option (Fin M → Bool)`
        have hrand_treeOf :
            (∑ bits : Fin M → Bool,
                (1 / (2 : ℝ) ^ M) *
                  (((treeOf bits).evalRandom ε (compOracle y)).toOuterMeasure
                    {j | j ≠ maxIdx hn y}).toReal) ≤ 7 / 100 := by
          have hrand7 := RandPNCTComputesMaxStatic.toRandom hε0.le
            (hclair7.toStatic (by linarith)) y hy
          rw [RandomizedPDT.errorProbRandom_map_eq_sum] at hrand7
          have hunif : ∀ bits : Fin M → Bool,
              (uniformOfFintype (Fin M → Bool) bits).toReal = 1 / (2 : ℝ) ^ M := by
            intro bits
            rw [uniformOfFintype_apply, ENNReal.toReal_inv, one_div]
            congr 1
            rw [ENNReal.toReal_natCast, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              Nat.cast_pow, Nat.cast_ofNat]
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun bits _ => ?_)) hrand7
          congr 1
          exact (hunif bits).symm
        dsimp only [tDet]
        rw [ParallelDecisionTree.evalRandom_bindTree, toOuterMeasure_bind_eq_tsum, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (toOuterMeasure_ne_top _ _))]
        simp_rw [ENNReal.toReal_mul]
        rw [Fintype.sum_option]
        have hnone_term :
            ((vnExtractTree h2n M).evalRandom ε (compOracle y) none).toReal *
              (((cont none).evalRandom ε (compOracle y)).toOuterMeasure
                {j | j ≠ maxIdx hn y}).toReal ≤ 1 / 100 := by
          have hle1 : (((cont none).evalRandom ε (compOracle y)).toOuterMeasure
              {j | j ≠ maxIdx hn y}).toReal ≤ 1 := by
            have h1 := toOuterMeasure_le_one ((cont none).evalRandom ε (compOracle y))
              {j | j ≠ maxIdx hn y}
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
          have hnn : 0 ≤ ((vnExtractTree h2n M).evalRandom ε (compOracle y) none).toReal :=
            ENNReal.toReal_nonneg
          nlinarith
        have hsome_term :
            (∑ bits : Fin M → Bool,
                ((vnExtractTree h2n M).evalRandom ε (compOracle y) (some bits)).toReal *
                  (((cont (some bits)).evalRandom ε (compOracle y)).toOuterMeasure
                    {j | j ≠ maxIdx hn y}).toReal) ≤ 7 / 100 := by
          refine le_trans (Finset.sum_le_sum fun bits _ => ?_) hrand_treeOf
          exact mul_le_mul_of_nonneg_right
            (vnExtractTree_some_le h2n M ε (compOracle y) bits) ENNReal.toReal_nonneg
        linarith
  · -- Lower bound: direct specialization of Theorem 1.3 lower bound to `PMF.pure t`
    intro K
    obtain ⟨C, hC⟩ := theorem_1_3_rand_max_lower_bound (K := K) hε0 hε32
    refine ⟨C, fun n r Q hn hr hQK t hR hQ hcomp => ?_⟩
    let T : RandomizedPDT (CompQuery n) (Fin n) := PMF.pure t
    have hTR : T.RoundsLe r := fun t' ht' => by
      have heq : t' = t := by simpa [T] using ht'
      subst heq; exact hR
    have hTQ : T.QueriesLe Q := fun t' ht' => by
      have heq : t' = t := by simpa [T] using ht'
      subst heq; exact hQ
    have hTcomp : RandPNCTComputesMaxRandom hn ε (1 / 4) T := by
      intro U _ y hy
      rw [RandomizedPDT.errorProbRandom_pure]
      exact hcomp y hy
    exact hC n r Q hn hr hQK T hTR hTQ hTcomp

/-! ### Joint Non-Vacuity Witnesses -/

/-- Non-vacuity witness for the noisy `OR` and `MAX` hypotheses on non-degenerate `n = 2`,
`ε = 1 / 32`, verifying jointly that `1 / 32 ∈ (0, 1 / 32]`, `0 < 2`, and the upper bounds of
Theorems 1.2, 1.3, and Corollary 1.4 produce concrete trees meeting all round, query, and error
guarantees on a non-degenerate injective input `y : Fin 2 → ℕ`. -/
theorem nonvacuity_witness_max_and_or :
    ∃ (tDet tRandDet : ParallelDecisionTree (CompQuery 2) (Fin 2))
      (T : RandomizedPDT (CompQuery 2) (Fin 2)),
      DetPNCTComputesMaxClairvoyant (n := 2) (by omega) (1 / 32) (1 / 4) tDet ∧
      RandPNCTComputesMaxClairvoyant (n := 2) (by omega) (1 / 32) (1 / 4) T ∧
      DetPNCTComputesMaxRandom (n := 2) (by omega) (1 / 32) (1 / 4) tRandDet ∧
      (∀ (y : Fin 2 → ℕ), Function.Injective y →
        ((tDet.evalRandom (1 / 32) (compOracle y)).toOuterMeasure
          {j | j ≠ maxIdx (by omega) y}).toReal ≤ 1 / 4) := by
  obtain ⟨_, _, _, _, h12⟩ :=
    theorem_1_2_det_max_upper_bound (ε := 1 / 32) (by norm_num) (by norm_num)
  obtain ⟨tDet, _, _, hDetClair, _, hDetRand⟩ := h12 2 (by omega)
  obtain ⟨_, _, h13⟩ := theorem_1_3_rand_max_upper_bound (ε := 1 / 32) (by norm_num) (by norm_num)
  obtain ⟨T, _, _, hTClair, _, _⟩ := h13 2 (by omega)
  obtain ⟨⟨_, _, h14⟩, _⟩ := corollary_1_4_det_max_random_noise (ε := 1 / 32) (by norm_num)
    (by norm_num)
  obtain ⟨tRandDet, _, _, hRandDet⟩ := h14 2 (by omega)
  exact ⟨tDet, tRandDet, T, hDetClair, hTClair, hRandDet, fun y hy => hDetRand y hy⟩

end Papers.toc_v006a006
