module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelesh Khanna Surender Baswana,
   "Approximate Shortest Paths Avoiding a Failed Vertex: Optimal Size Data Structures for
   Unweighted Graph", arXiv:1001.0824, https://arxiv.org/abs/1001.0824. Original paper copyright
   (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0824.ProbabilisticHierarchy
public import Papers.arxiv_1001_0824.ThreeApproxTree
public import Papers.arxiv_1001_0824.OnePlusEps

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Part 2): Theorem 5.3 All-Pairs Oracle and Non-Vacuity Witnesses

This module completes the formalization of Khanna and Baswana (`arXiv:1001.0824`):

- **Theorem 5.3 (`\label{APASP-oracle-under-vertex-failure}`, `main.tex:868-876`)**: concrete
  data structure `AllPairsOracle` storing witness oracles $\mathbf{N}_i$ (`EpsWitnessOracle`)
  and cluster oracles on $\mathbf{G}_i(w, \epsilon_1)$ (`EpsDistOracle`), proved in
  `theorem_apasp_oracle` to answer $(2k-1)(1+\epsilon)$-approximate avoiding distance queries in
  `≤ k` ($O(k)$) steps and $O(k n^{1+1/k} \frac{\log^3 n}{\epsilon^4})$ words.
- **Concrete joint non-vacuity witnesses** on non-degenerate finite graphs (weighted $C_5$ with
  non-uniform edge weights for Theorems 3.4 and 3.6; unweighted $C_6$ for Theorems 4.5 and 5.3).
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_1001_0824

/-! ### Theorem 5.3 (`\label{APASP-oracle-under-vertex-failure}`, `main.tex:868-876`) -/

section AllPairsOracleSection

variable {V : Type*}

/-- Concrete data structure for **Theorem 5.3 (`\label{APASP-oracle-under-vertex-failure}`,
`main.tex:868-876`)**: stores the $k'$-level hierarchy $A_0 = V \supseteq \dots \supseteq
A_{k'} = \emptyset$ ($k' = \min(k, \lceil \ln n \rceil + 1)$), the $k'$ witness oracles
$\mathbf{N}_i$ (`EpsWitnessOracle G (A i) ε₂`), and for each level $i < k'$ and each vertex
$w \in A_i$ with nonempty cluster union, a compact single-source distance oracle
(`EpsDistOracle`) on $\mathbf{G}_i(w, \epsilon_1)$ with accuracy $\epsilon_3$. -/
structure AllPairsOracle [Fintype V] (G : SimpleGraph V) (k : ℕ) (ε : ℝ) where
  /-- Effective hierarchy depth $k' = \min(k, \lceil \ln n \rceil + 1) \le k$. -/
  k' : ℕ
  /-- `2 ≤ k' ≤ k`. -/
  k'_bounds : 2 ≤ k' ∧ k' ≤ k
  /-- Truncation parameter $\epsilon_1 = \min(\epsilon, 1) / (16 k')$. -/
  eps₁ : ℝ
  /-- Witness-oracle accuracy $\epsilon_2 = \min(\epsilon, 1) / (16 k')$. -/
  eps₂ : ℝ
  /-- Cluster-oracle accuracy $\epsilon_3 = \min(\epsilon, 1) / 4$. -/
  eps₃ : ℝ
  /-- Hierarchy levels $A_0 = V \supseteq A_1 \supseteq \dots \supseteq A_{k'} = \emptyset$. -/
  levels : ℕ → Set V
  /-- `levels 0 = Set.univ`. -/
  levels_zero : levels 0 = Set.univ
  /-- `levels k' = ∅`. -/
  levels_top : levels k' = ∅
  /-- Witness oracles $\mathbf{N}_i$ for each level `i : Fin k'`. -/
  witnessOracles : ∀ i : Fin k', EpsWitnessOracle G (levels i.1) eps₂
  /-- `Fintype` instances on each cluster union
  `unionTruncCluster G w (levels i) (levels (i+1)) eps₁`. -/
  clusterFintype : ∀ (i : Fin k') (w : V),
    Fintype (unionTruncCluster G w (levels i.1) (levels (i.1 + 1)) eps₁)
  /-- `Decidable` membership instances for whether `w` belongs to its own cluster union. -/
  clusterMemDec : ∀ (i : Fin k') (w : V),
    Decidable (w ∈ unionTruncCluster G w (levels i.1) (levels (i.1 + 1)) eps₁)
  /-- Single-source $(1+\epsilon_3)$-approximate distance oracle on $\mathbf{G}_i(w, \epsilon_1)$
  for each `i : Fin k'` and each `w` belonging to its own truncated cluster union. -/
  clusterOracles : ∀ (i : Fin k') (w : V)
    (hw : w ∈ unionTruncCluster G w (levels i.1) (levels (i.1 + 1)) eps₁),
    let _ := clusterFintype i w
    EpsDistOracle (clusterGraph G w (levels i.1) (levels (i.1 + 1)) eps₁) ⟨w, hw⟩ eps₃
  /-- Number of query loop iterations (`= k' ≤ k`). -/
  querySteps : ℕ := k'
  /-- Concrete query-steps witness. -/
  querySteps_eq : querySteps = k'
  /-- Total words stored across all witness oracles $\mathbf{N}_i$ and all cluster oracles
  $\mathbf{G}_i(w, \epsilon_1)$. -/
  spaceWords : ℕ :=
    (∑ i : Fin k', (witnessOracles i).spaceWords) +
    ∑ i : Fin k', ∑ w : V,
      let _ := clusterMemDec i w
      if hw : w ∈ unionTruncCluster G w (levels i.1) (levels (i.1 + 1)) eps₁ then
        let _ := clusterFintype i w
        (clusterOracles i w hw).spaceWords
      else 0
  /-- Concrete space-formula witness. -/
  spaceWords_eq : spaceWords =
    (∑ i : Fin k', (witnessOracles i).spaceWords) +
    ∑ i : Fin k', ∑ w : V,
      let _ := clusterMemDec i w
      if hw : w ∈ unionTruncCluster G w (levels i.1) (levels (i.1 + 1)) eps₁ then
        let _ := clusterFintype i w
        (clusterOracles i w hw).spaceWords
      else 0

/-- $O(k)$-time query answering for `AllPairsOracle`: alternates `(u_i, v_i)` across
`i = 0, ..., k' - 1`, queries $\mathbf{N}_i(u_i, x)$ for `(w_i, d_i)`, queries
$\mathbf{G}_i(w_i, \epsilon_1)$ for the avoiding distance from `w_i` to `v_i`, and returns the
minimum sum across all levels `i < k'`. -/
noncomputable def AllPairsOracle.queryDist [Fintype V] {G : SimpleGraph V} {k : ℕ} {ε : ℝ}
    (O : AllPairsOracle G k ε) (u v x : V) : ℕ∞ := by
  classical
  let step : Fin O.k' → ℕ∞ := fun i ↦
    let ui := if i.1 % 2 = 0 then u else v
    let vi := if i.1 % 2 = 0 then v else u
    match (O.witnessOracles i).queryWitness ui x with
    | none => ⊤
    | some w =>
      if hvU : vi ∈ unionTruncCluster G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁ then
        if hwU : w ∈ unionTruncCluster G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁ then
          let _ := O.clusterFintype i w
          let Ow := O.clusterOracles i w hwU
          let d2 : ℕ∞ :=
            if hxU : x ∈ unionTruncCluster G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁ then
              Ow.queryDist ⟨vi, hvU⟩ ⟨x, hxU⟩
            else
              if hreach : (clusterGraph G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁).Reachable
                  ⟨w, hwU⟩ ⟨vi, hvU⟩ then
                (Ow.compTree.dist ⟨⟨w, hwU⟩, SimpleGraph.Reachable.refl _⟩ ⟨⟨vi, hvU⟩, hreach⟩ : ℕ∞)
              else ⊤
          (O.witnessOracles i).queryDist ui x + d2
        else ⊤
      else ⊤
  exact Finset.univ.inf step

/-- Space bound for `AllPairsOracle` in Theorem 5.3. -/
private theorem apasp_space_bound [Fintype V] {G : SimpleGraph V} {k k' : ℕ}
    {δ ε₁ ε₂ ε₃ : ℝ} {A : ℕ → Set V}
    (hn : 2 ≤ Fintype.card V) (hk'2 : 2 ≤ k') (hk'_le_k : k' ≤ k)
    (hk'_le_log : k' ≤ Nat.ceil (Real.log (Fintype.card V : ℝ)) + 1)
    (hk'_eq : k' = min k (Nat.ceil (Real.log (Fintype.card V : ℝ)) + 1))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε₁ : ε₁ = δ / (16 * (k' : ℝ))) (hε₂ : ε₂ = δ / (16 * (k' : ℝ))) (hε₃ : ε₃ = δ / 4)
    (hAcard_top : ((A (k' - 1)).ncard : ℝ) ≤ 4 * (Fintype.card V : ℝ) ^ (1 / (k' : ℝ)))
    (hball_stat : ∀ i < k' - 1, ∀ v : V,
      (tzBall G v (A i) (A (i + 1))).ncard ≤
        Nat.ceil (5 * (Fintype.card V : ℝ) ^ (1 / (k' : ℝ)) *
          (Real.log (Fintype.card V : ℝ) + 1)))
    (hball_av : ∀ i < k' - 1, ∀ v x : V,
      (tzBallAvoid G x v (A i) (A (i + 1))).ncard ≤
        Nat.ceil (5 * (Fintype.card V : ℝ) ^ (1 / (k' : ℝ)) *
          (Real.log (Fintype.card V : ℝ) + 1)))
    (Ns : ∀ i : Fin k', EpsWitnessOracle G (A i.1) ε₂)
    (hNs_sp : ∀ i : Fin k',
      ((Ns i).spaceWords : ℝ) ≤
        (100 / min ε₂ 1) * (Fintype.card V : ℝ) + 100 / min ε₂ 1)
    (instCl : ∀ (i : Fin k') (w : V),
      Fintype (unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁))
    (instDec : ∀ (i : Fin k') (w : V),
      Decidable (w ∈ unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁))
    (Cls : ∀ (i : Fin k') (w : V)
      (hw : w ∈ unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁),
      let _ := instCl i w
      EpsDistOracle (clusterGraph G w (A i.1) (A (i.1 + 1)) ε₁) ⟨w, hw⟩ ε₃)
    (hCls_sp : ∀ (i : Fin k') (w : V)
      (hw : w ∈ unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁),
      ((let : Fintype _ := instCl i w; (Cls i w hw).spaceWords) : ℝ) ≤
        (12 / min ε₃ 1) * (@Fintype.card _ (instCl i w) : ℝ)) :
    (((∑ i : Fin k', (Ns i).spaceWords) +
      ∑ i : Fin k', ∑ w : V,
        let _ := instDec i w
        if hw : w ∈ unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁ then
          let _ := instCl i w
          (Cls i w hw).spaceWords
        else 0 : ℕ) : ℝ) ≤
      (10 ^ 6 : ℝ) * (k : ℝ) * (Fintype.card V : ℝ) ^ (1 + 1 / (k : ℝ)) *
        (Real.log (Fintype.card V : ℝ)) ^ 3 / δ ^ 4 := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log (n : ℝ) := by
    have h1 := half_le_log_one_add (ε := 1) (by norm_num) le_rfl
    have h2 : Real.log (1 + 1 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by linarith)
    exact h1.trans h2
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (by omega : 0 < k')
  have hk'_ge2 : (2 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'2
  have hk'_le_5log : (k' : ℝ) ≤ 5 * Real.log (n : ℝ) := by
    have h1 : (k' : ℝ) ≤ (Nat.ceil (Real.log (n : ℝ)) : ℝ) + 1 := by exact_mod_cast hk'_le_log
    have h2 : (Nat.ceil (Real.log (n : ℝ)) : ℝ) < Real.log (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one hlog_pos.le
    linarith
  have hrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / (k : ℝ)) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hn_rpow_le : (n : ℝ) ^ (1 / (k' : ℝ)) ≤ 4 * (n : ℝ) ^ (1 / (k : ℝ)) := by
    by_cases hkle : k ≤ Nat.ceil (Real.log (n : ℝ)) + 1
    · have heq : k' = k := hk'_eq.trans (min_eq_left hkle)
      rw [heq]; linarith
    · have heq : k' = Nat.ceil (Real.log (n : ℝ)) + 1 :=
        hk'_eq.trans (min_eq_right (le_of_not_ge hkle))
      have hge_log : Real.log (n : ℝ) ≤ (k' : ℝ) := by
        have hceil := Nat.le_ceil (Real.log (n : ℝ))
        have h1 : (Nat.ceil (Real.log (n : ℝ)) : ℝ) ≤ (k' : ℝ) := by
          rw [heq]; push_cast; linarith
        linarith
      have hdiv_le1 : Real.log (n : ℝ) / (k' : ℝ) ≤ 1 := (div_le_one hk'_pos).mpr hge_log
      have hle_e : (n : ℝ) ^ (1 / (k' : ℝ)) ≤ Real.exp 1 := by
        rw [Real.rpow_def_of_pos hn_pos, mul_one_div]
        exact Real.exp_le_exp.mpr hdiv_le1
      exact hle_e.trans (exp_one_le_four.trans (by linarith))
  have hε₁_pos : 0 < ε₁ := by rw [hε₁]; positivity
  have hε₁_le1 : ε₁ ≤ 1 := by
    rw [hε₁, div_le_one (by positivity)]; linarith
  have hε₂_le1 : ε₂ ≤ 1 := by rw [hε₂, ← hε₁]; exact hε₁_le1
  have hε₃_le1 : ε₃ ≤ 1 := by rw [hε₃]; linarith
  set B : ℝ := (k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) * (Real.log (n : ℝ)) ^ 3 / δ ^ 4
  have hB_eq : (n : ℝ) ^ (1 + 1 / (k : ℝ)) = (n : ℝ) * (n : ℝ) ^ (1 / (k : ℝ)) := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  have h1_le_2log : (1 : ℝ) ≤ 2 * Real.log (n : ℝ) := by linarith
  have h1_le_4log2 : (1 : ℝ) ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
    have := one_le_mul_of_one_le_of_one_le h1_le_2log h1_le_2log
    linarith
  have h1_le_8log3 : (1 : ℝ) ≤ 8 * (Real.log (n : ℝ)) ^ 3 := by
    have := one_le_mul_of_one_le_of_one_le h1_le_2log h1_le_4log2
    linarith
  have hδ_le_inv : ∀ m : ℕ, 1 ≤ m → m ≤ 4 → (1 : ℝ) / δ ^ m ≤ 1 / δ ^ 4 := by
    intro m _ hm4
    rw [div_le_div_iff₀ (pow_pos hδ0 m) (pow_pos hδ0 4)]
    have hpow : δ ^ 4 ≤ δ ^ m := pow_le_pow_of_le_one hδ0.le hδ1 hm4
    linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk'_le_k_r : (k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'_le_k
  -- (a) Bound total space of all witness oracles `Ns`: `≤ 64000 * B`.
  have hW_bound : ∑ i : Fin k', ((Ns i).spaceWords : ℝ) ≤ 64000 * B := by
    have heach : ∀ i : Fin k', ((Ns i).spaceWords : ℝ) ≤ 3200 * (k' : ℝ) * (n : ℝ) / δ := by
      intro i
      have h1 := hNs_sp i
      rw [min_eq_left hε₂_le1] at h1
      have heq : 100 / ε₂ = 1600 * (k' : ℝ) / δ := by rw [hε₂]; field_simp; ring
      rw [heq] at h1
      have hn1 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
      have h2 : (1600 * (k' : ℝ) / δ) * (n : ℝ) + 1600 * (k' : ℝ) / δ =
          (1600 * (k' : ℝ) / δ) * ((n : ℝ) + 1) := by ring
      have h3 : (1600 * (k' : ℝ) / δ) * ((n : ℝ) + 1) ≤
          (1600 * (k' : ℝ) / δ) * (2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hn1 (by positivity)
      have h4 : (1600 * (k' : ℝ) / δ) * (2 * (n : ℝ)) = 3200 * (k' : ℝ) * (n : ℝ) / δ := by ring
      linarith
    calc
      ∑ i : Fin k', ((Ns i).spaceWords : ℝ)
          ≤ ∑ _i : Fin k', (3200 * (k' : ℝ) * (n : ℝ) / δ) := Finset.sum_le_sum fun i _ ↦ heach i
      _ = 3200 * (k' : ℝ) * (k' : ℝ) * (n : ℝ) / δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 3200 * (k : ℝ) * (5 * Real.log (n : ℝ)) * (n : ℝ) / δ := by
            refine div_le_div_of_nonneg_right ?_ hδ0.le
            have h1 : (k' : ℝ) * (k' : ℝ) ≤ (k : ℝ) * (5 * Real.log (n : ℝ)) :=
              mul_le_mul hk'_le_k_r hk'_le_5log hk'_pos.le (by positivity)
            have h2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 3200)) hn_pos.le
            linarith
      _ ≤ 64000 * B := by
            dsimp only [B]
            rw [hB_eq]
            have hδ14 : 1 / δ ≤ 1 / δ ^ 4 := by simpa using hδ_le_inv 1 le_rfl (by omega)
            have h1 : 3200 * (k : ℝ) * (5 * Real.log (n : ℝ)) * (n : ℝ) / δ =
                16000 * ((k : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * (1 / δ) := by ring
            have h2 : 64000 * ((k : ℝ) * ((n : ℝ) * (n : ℝ) ^ (1 / (k : ℝ))) *
                (Real.log (n : ℝ)) ^ 3 / δ ^ 4) =
                16000 * ((k : ℝ) * (n : ℝ) * Real.log (n : ℝ)) *
                  ((n : ℝ) ^ (1 / (k : ℝ)) * (4 * (Real.log (n : ℝ)) ^ 2)) * (1 / δ ^ 4) := by
              ring
            rw [h1, h2]
            have hfac : 1 ≤ (n : ℝ) ^ (1 / (k : ℝ)) * (4 * (Real.log (n : ℝ)) ^ 2) :=
              one_le_mul_of_one_le_of_one_le hrpow_ge1 h1_le_4log2
            have hposA : 0 ≤ 16000 * ((k : ℝ) * (n : ℝ) * Real.log (n : ℝ)) := by positivity
            have hm1 : 16000 * ((k : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * (1 / δ) ≤
                16000 * ((k : ℝ) * (n : ℝ) * Real.log (n : ℝ)) * (1 / δ ^ 4) :=
              mul_le_mul_of_nonneg_left hδ14 hposA
            exact hm1.trans
              (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hposA hfac) (by positivity))
  -- (b) Bound total space of cluster oracles per level `i : Fin k'`.
  have hCl_level : ∀ i : Fin k',
      ∑ w : V, (let _ := instDec i w
        if hw : w ∈ unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁ then
          ((let : Fintype _ := instCl i w; (Cls i w hw).spaceWords) : ℝ)
        else 0) ≤
      (48 / δ) * ∑ w ∈ (Set.toFinite (A i.1)).toFinset,
        ((unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁).ncard : ℝ) := by
    intro i
    have hterm : ∀ w : V,
        (let _ := instDec i w
          if hw : w ∈ unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁ then
            ((let : Fintype _ := instCl i w; (Cls i w hw).spaceWords) : ℝ)
          else 0) ≤
        if w ∈ (Set.toFinite (A i.1)).toFinset then
          (48 / δ) * ((unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁).ncard : ℝ) else 0 := by
      intro w
      dsimp only
      split_ifs with hw hwA
      · have h1 := hCls_sp i w hw
        rw [min_eq_left hε₃_le1] at h1
        have h48 : 12 / ε₃ = 48 / δ := by rw [hε₃]; field_simp; ring
        rw [h48] at h1
        have hcard_eq : @Fintype.card _ (instCl i w) =
            (unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁).ncard := by
          let : Fintype (unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁) := instCl i w
          rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
        rw [hcard_eq] at h1
        exact h1
      · exfalso
        apply hwA
        rw [Set.Finite.mem_toFinset]
        exact unionTruncBall_subset (mem_unionTruncCluster_iff.mp hw)
      · positivity
      · exact le_rfl
    calc
      _ ≤ ∑ w : V, if w ∈ (Set.toFinite (A i.1)).toFinset then
            (48 / δ) * ((unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁).ncard : ℝ) else 0 :=
          Finset.sum_le_sum fun w _ ↦ hterm w
      _ = ∑ w ∈ (Set.toFinite (A i.1)).toFinset,
            (48 / δ) * ((unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁).ncard : ℝ) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = (48 / δ) * ∑ w ∈ (Set.toFinite (A i.1)).toFinset,
            ((unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁).ncard : ℝ) := by
          rw [Finset.mul_sum]
  set t : ℕ := Nat.ceil (5 * (n : ℝ) ^ (1 / (k' : ℝ)) * (Real.log (n : ℝ) + 1))
  have ht_bound : (t : ℝ) ≤ 62 * (n : ℝ) ^ (1 / (k : ℝ)) * Real.log (n : ℝ) := by
    have h1 : (t : ℝ) < 5 * (n : ℝ) ^ (1 / (k' : ℝ)) * (Real.log (n : ℝ) + 1) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.log (n : ℝ) + 1 ≤ 3 * Real.log (n : ℝ) := by linarith
    have h3 : 5 * (n : ℝ) ^ (1 / (k' : ℝ)) * (Real.log (n : ℝ) + 1) ≤
        60 * (n : ℝ) ^ (1 / (k : ℝ)) * Real.log (n : ℝ) := by
      have hm := mul_le_mul hn_rpow_le h2 (by positivity) (by positivity)
      linarith
    have h4 : (1 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / (k : ℝ)) * Real.log (n : ℝ) := by
      have := one_le_mul_of_one_le_of_one_le hrpow_ge1 h1_le_2log
      linarith
    linarith
  have hlog_eps1_bound :
      ((Nat.floor (Real.log (n : ℝ) / Real.log (1 + ε₁)) + 3 : ℕ) : ℝ) ≤
        38 * (k' : ℝ) * Real.log (n : ℝ) / δ := by
    have hhalf : ε₁ / 2 ≤ Real.log (1 + ε₁) := half_le_log_one_add hε₁_pos hε₁_le1
    have hlog1p_pos : 0 < Real.log (1 + ε₁) := by linarith
    have hfl : (Nat.floor (Real.log (n : ℝ) / Real.log (1 + ε₁)) : ℝ) ≤
        Real.log (n : ℝ) / Real.log (1 + ε₁) :=
      Nat.floor_le (div_nonneg hlog_pos.le hlog1p_pos.le)
    have hdiv : Real.log (n : ℝ) / Real.log (1 + ε₁) ≤ Real.log (n : ℝ) / (ε₁ / 2) :=
      div_le_div_of_nonneg_left hlog_pos.le (by linarith) hhalf
    have heq : Real.log (n : ℝ) / (ε₁ / 2) = 32 * (k' : ℝ) * Real.log (n : ℝ) / δ := by
      rw [hε₁]; field_simp; ring
    have h3le : (3 : ℝ) ≤ 6 * (k' : ℝ) * Real.log (n : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      have hk'1 : (1 : ℝ) ≤ (k' : ℝ) := by linarith
      have h1 : (3 : ℝ) * δ ≤ 3 := by linarith
      have h2 : (1 : ℝ) ≤ (k' : ℝ) * (2 * Real.log (n : ℝ)) :=
        one_le_mul_of_one_le_of_one_le hk'1 h1_le_2log
      linarith
    have hsum : 32 * (k' : ℝ) * Real.log (n : ℝ) / δ + 6 * (k' : ℝ) * Real.log (n : ℝ) / δ =
        38 * (k' : ℝ) * Real.log (n : ℝ) / δ := by ring
    push_cast
    linarith
  have hCl_bound :
      ∑ i : Fin k', ∑ w : V,
        (let _ := instDec i w
          if hw : w ∈ unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁ then
            ((let : Fintype _ := instCl i w; (Cls i w hw).spaceWords) : ℝ)
          else 0) ≤
        600000 * B := by
    have heach_i : ∀ i : Fin k',
        ∑ w : V, (let _ := instDec i w
          if hw : w ∈ unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁ then
            ((let : Fintype _ := instCl i w; (Cls i w hw).spaceWords) : ℝ)
          else 0) ≤
        (113088 * (k' : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) * (Real.log (n : ℝ)) ^ 2 / δ ^ 2) +
        (if i.1 = k' - 1 then 768 * (n : ℝ) ^ (1 + 1 / (k : ℝ)) / δ else 0) := by
      intro i
      refine (hCl_level i).trans ?_
      by_cases hitop : i.1 = k' - 1
      · simp only [hitop, ↓reduceIte]
        have hsum_le : ∑ w ∈ (Set.toFinite (A (k' - 1))).toFinset,
            ((unionTruncCluster G w (A (k' - 1)) (A (k' - 1 + 1)) ε₁).ncard : ℝ) ≤
            ((A (k' - 1)).ncard : ℝ) * (n : ℝ) := by
          have hle_n : ∀ w ∈ (Set.toFinite (A (k' - 1))).toFinset,
              ((unionTruncCluster G w (A (k' - 1)) (A (k' - 1 + 1)) ε₁).ncard : ℝ) ≤ (n : ℝ) :=
            fun w _ ↦ by
              exact_mod_cast (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans
                (by rw [Set.ncard_univ, Nat.card_eq_fintype_card])
          calc
            _ ≤ ∑ _w ∈ (Set.toFinite (A (k' - 1))).toFinset, (n : ℝ) := Finset.sum_le_sum hle_n
            _ = ((A (k' - 1)).ncard : ℝ) * (n : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul,
                    Set.ncard_eq_toFinset_card (A (k' - 1)) (Set.toFinite _)]
        have htop_r : ((A (k' - 1)).ncard : ℝ) * (n : ℝ) ≤ 16 * (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by
          rw [hB_eq]
          have h1 : ((A (k' - 1)).ncard : ℝ) ≤ 16 * (n : ℝ) ^ (1 / (k : ℝ)) :=
            hAcard_top.trans (by linarith)
          have h2 := mul_le_mul_of_nonneg_right h1 hn_pos.le
          linarith
        have h768 : (48 / δ) * (16 * (n : ℝ) ^ (1 + 1 / (k : ℝ))) =
            768 * (n : ℝ) ^ (1 + 1 / (k : ℝ)) / δ := by ring
        have hpos1 : (0 : ℝ) ≤ 113088 * (k' : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) *
            (Real.log (n : ℝ)) ^ 2 / δ ^ 2 := by positivity
        have hm := mul_le_mul_of_nonneg_left (hsum_le.trans htop_r) (by positivity : (0 : ℝ) ≤
          48 / δ)
        linarith
      · simp only [hitop, ↓reduceIte, add_zero]
        have hi_lt : i.1 < k' - 1 := by omega
        have hdc : ∑ w ∈ (Set.toFinite (A i.1)).toFinset,
            ((unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁).ncard : ℝ) =
            ∑ v : V, ((unionTruncBall G v (A i.1) (A (i.1 + 1)) ε₁).ncard : ℝ) := by
          exact_mod_cast sum_ncard_unionTruncCluster_eq G (A i.1) (A (i.1 + 1)) ε₁
        rw [hdc]
        have hball_v : ∀ v : V,
            ((unionTruncBall G v (A i.1) (A (i.1 + 1)) ε₁).ncard : ℝ) ≤
            (38 * (k' : ℝ) * Real.log (n : ℝ) / δ) *
              (62 * (n : ℝ) ^ (1 / (k : ℝ)) * Real.log (n : ℝ)) := by
          intro v
          have h1 : ((unionTruncBall G v (A i.1) (A (i.1 + 1)) ε₁).ncard : ℝ) ≤
              ((Nat.floor (Real.log (n : ℝ) / Real.log (1 + ε₁)) + 3 : ℕ) : ℝ) * (t : ℝ) := by
            exact_mod_cast ncard_unionTruncBall_le hε₁_pos (hball_stat i.1 hi_lt v)
              (hball_av i.1 hi_lt v)
          exact h1.trans (mul_le_mul hlog_eps1_bound ht_bound (Nat.cast_nonneg _) (by positivity))
        have hsum_v : ∑ v : V, ((unionTruncBall G v (A i.1) (A (i.1 + 1)) ε₁).ncard : ℝ) ≤
            (n : ℝ) * ((38 * (k' : ℝ) * Real.log (n : ℝ) / δ) *
              (62 * (n : ℝ) ^ (1 / (k : ℝ)) * Real.log (n : ℝ))) := by
          calc
            _ ≤ ∑ _v : V, ((38 * (k' : ℝ) * Real.log (n : ℝ) / δ) *
                  (62 * (n : ℝ) ^ (1 / (k : ℝ)) * Real.log (n : ℝ))) :=
                Finset.sum_le_sum fun v _ ↦ hball_v v
            _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hmul := mul_le_mul_of_nonneg_left hsum_v (by positivity : (0 : ℝ) ≤ 48 / δ)
        have heq : (48 / δ) * ((n : ℝ) * ((38 * (k' : ℝ) * Real.log (n : ℝ) / δ) *
            (62 * (n : ℝ) ^ (1 / (k : ℝ)) * Real.log (n : ℝ)))) =
            113088 * (k' : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) * (Real.log (n : ℝ)) ^ 2 / δ ^ 2 := by
          rw [hB_eq]; ring
        linarith
    calc
      _ ≤ ∑ i : Fin k',
            ((113088 * (k' : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) * (Real.log (n : ℝ)) ^ 2 / δ ^ 2) +
              if i.1 = k' - 1 then 768 * (n : ℝ) ^ (1 + 1 / (k : ℝ)) / δ else 0) :=
          Finset.sum_le_sum fun i _ ↦ heach_i i
      _ = 113088 * (k' : ℝ) * (k' : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) *
            (Real.log (n : ℝ)) ^ 2 / δ ^ 2 +
          768 * (n : ℝ) ^ (1 + 1 / (k : ℝ)) / δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          congr 1
          · ring
          · have huniq : ∑ i : Fin k',
                (if i.1 = k' - 1 then 768 * (n : ℝ) ^ (1 + 1 / (k : ℝ)) / δ else 0) =
                768 * (n : ℝ) ^ (1 + 1 / (k : ℝ)) / δ := by
              rw [Finset.sum_eq_single ⟨k' - 1, by omega⟩]
              · simp
              · intro j _ hj; simp [show j.1 ≠ k' - 1 from fun h ↦ hj (Fin.ext h)]
              · intro h; exact (h (Finset.mem_univ _)).elim
            exact huniq
      _ ≤ 565440 * B + 6144 * B := by
          have hterm1 : 113088 * (k' : ℝ) * (k' : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) *
              (Real.log (n : ℝ)) ^ 2 / δ ^ 2 ≤ 565440 * B := by
            dsimp only [B]
            have hk'2_le : (k' : ℝ) * (k' : ℝ) ≤ (k : ℝ) * (5 * Real.log (n : ℝ)) :=
              mul_le_mul hk'_le_k_r hk'_le_5log hk'_pos.le (by positivity)
            have hδ24 : 1 / δ ^ 2 ≤ 1 / δ ^ 4 := hδ_le_inv 2 (by omega) (by omega)
            have h1 : 113088 * (k' : ℝ) * (k' : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) *
                (Real.log (n : ℝ)) ^ 2 / δ ^ 2 ≤
                565440 * (k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) *
                  (Real.log (n : ℝ)) ^ 3 * (1 / δ ^ 2) := by
              have hr : 113088 * (k' : ℝ) * (k' : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) *
                  (Real.log (n : ℝ)) ^ 2 / δ ^ 2 =
                  113088 * ((k' : ℝ) * (k' : ℝ)) * ((n : ℝ) ^ (1 + 1 / (k : ℝ)) *
                    (Real.log (n : ℝ)) ^ 2 * (1 / δ ^ 2)) := by ring
              have hr2 : 565440 * (k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) *
                  (Real.log (n : ℝ)) ^ 3 * (1 / δ ^ 2) =
                  113088 * ((k : ℝ) * (5 * Real.log (n : ℝ))) * ((n : ℝ) ^ (1 + 1 / (k : ℝ)) *
                    (Real.log (n : ℝ)) ^ 2 * (1 / δ ^ 2)) := by ring
              rw [hr, hr2]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk'2_le (by positivity))
                (by positivity)
            have h2 : 565440 * (k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) *
                (Real.log (n : ℝ)) ^ 3 * (1 / δ ^ 2) ≤
                565440 * ((k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) *
                  (Real.log (n : ℝ)) ^ 3 / δ ^ 4) := by
              have : 565440 * ((k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) *
                  (Real.log (n : ℝ)) ^ 3 / δ ^ 4) =
                  565440 * (k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) *
                    (Real.log (n : ℝ)) ^ 3 * (1 / δ ^ 4) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_left hδ24 (by positivity)
            exact h1.trans h2
          have hterm2 : 768 * (n : ℝ) ^ (1 + 1 / (k : ℝ)) / δ ≤ 6144 * B := by
            dsimp only [B]
            have hδ14 : 1 / δ ≤ 1 / δ ^ 4 := by simpa using hδ_le_inv 1 le_rfl (by omega)
            have hfac : (1 : ℝ) ≤ (k : ℝ) * (8 * (Real.log (n : ℝ)) ^ 3) :=
              one_le_mul_of_one_le_of_one_le hk_ge1 h1_le_8log3
            have h1 : 768 * (n : ℝ) ^ (1 + 1 / (k : ℝ)) / δ =
                768 * (n : ℝ) ^ (1 + 1 / (k : ℝ)) * (1 / δ) := by ring
            have h2 : 6144 * ((k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) *
                (Real.log (n : ℝ)) ^ 3 / δ ^ 4) =
                768 * (n : ℝ) ^ (1 + 1 / (k : ℝ)) *
                  ((k : ℝ) * (8 * (Real.log (n : ℝ)) ^ 3)) * (1 / δ ^ 4) := by ring
            rw [h1, h2]
            have hpos768 : 0 ≤ 768 * (n : ℝ) ^ (1 + 1 / (k : ℝ)) := by positivity
            have hm1 := mul_le_mul_of_nonneg_left hδ14 hpos768
            exact hm1.trans
              (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hpos768 hfac) (by positivity))
          linarith
      _ ≤ 600000 * B := by
          have hB0 : 0 ≤ B := by dsimp only [B]; positivity
          linarith
  push_cast
  have hsplit : (∑ i : Fin k', ∑ w : V,
      (((let _ := instDec i w
        if hw : w ∈ unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁ then
          let : Fintype (unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁) := instCl i w
          (Cls i w hw).spaceWords else 0) : ℕ) : ℝ)) =
      ∑ i : Fin k', ∑ w : V,
        (let _ := instDec i w
          if hw : w ∈ unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁ then
            ((let : Fintype _ := instCl i w; (Cls i w hw).spaceWords) : ℝ)
          else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only
    split_ifs <;> simp
  rw [hsplit]
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have h1e6 : (10 ^ 6 : ℝ) * (k : ℝ) * (n : ℝ) ^ (1 + 1 / (k : ℝ)) *
      (Real.log (n : ℝ)) ^ 3 / δ ^ 4 = (10 ^ 6 : ℝ) * B := by dsimp only [B]; ring
  linarith

/-- Query correctness (lower bound, reachability iff, and `(2k-1)(1+ε)` stretch) for
`AllPairsOracle` in Theorem 5.3. -/
private theorem apasp_query_correct [Fintype V] {G : SimpleGraph V} {k : ℕ} {ε δ : ℝ}
    (O : AllPairsOracle G k ε)
    (hε : 0 < ε) (hδ_eq : δ = min ε 1)
    (hε₁ : O.eps₁ = δ / (16 * (O.k' : ℝ)))
    (hε₂ : O.eps₂ = δ / (16 * (O.k' : ℝ)))
    (hε₃ : O.eps₃ = δ / 4)
    (hAtop : ∀ i, O.k' ≤ i → O.levels i = ∅)
    (hNs_q : ∀ (i : Fin O.k') (v x : V),
      ((O.witnessOracles i).queryWitness v x = none ↔
        edistAvoidToSet G x v (O.levels i.1) = ⊤) ∧
      ((O.witnessOracles i).queryDist v x = ⊤ ↔
        edistAvoidToSet G x v (O.levels i.1) = ⊤) ∧
      (∀ w : V, (O.witnessOracles i).queryWitness v x = some w →
        w ∈ O.levels i.1 ∧ w ≠ x ∧
        edistAvoid G x v w ≤ (O.witnessOracles i).queryDist v x ∧
        (∀ d : ℕ, edistAvoidToSet G x v (O.levels i.1) = (d : ℕ∞) →
          ∃ q : ℕ, (O.witnessOracles i).queryDist v x = (q : ℕ∞) ∧
            (q : ℝ) ≤ (1 + O.eps₂) * (d : ℝ))))
    (hCls_q : ∀ (i : Fin O.k') (w : V)
      (hw : w ∈ unionTruncCluster G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁),
      let _ := O.clusterFintype i w
      ∀ v x : unionTruncCluster G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁,
        edistAvoid (clusterGraph G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁) x ⟨w, hw⟩ v ≤
          (O.clusterOracles i w hw).queryDist v x ∧
        ((O.clusterOracles i w hw).queryDist v x = ⊤ ↔
          edistAvoid (clusterGraph G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁) x ⟨w, hw⟩ v =
            ⊤) ∧
        (∀ d q : ℕ,
          edistAvoid (clusterGraph G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁) x ⟨w, hw⟩ v =
            (d : ℕ∞) →
          (O.clusterOracles i w hw).queryDist v x = (q : ℕ∞) →
          (q : ℝ) ≤ (1 + O.eps₃) * (d : ℝ)))
    (u v x : V) :
    edistAvoid G x u v ≤ O.queryDist u v x ∧
    (O.queryDist u v x = ⊤ ↔ edistAvoid G x u v = ⊤) ∧
    (∀ d q : ℕ, edistAvoid G x u v = (d : ℕ∞) → O.queryDist u v x = (q : ℕ∞) →
      (q : ℝ) ≤ (2 * (k : ℝ) - 1) * (1 + ε) * (d : ℝ)) := by
  classical
  have hk'2 : 2 ≤ O.k' := O.k'_bounds.1
  have hk'_le_k : O.k' ≤ k := O.k'_bounds.2
  have hk'_pos : (0 : ℝ) < (O.k' : ℝ) := by exact_mod_cast (by omega : 0 < O.k')
  have hδ0 : 0 < δ := by rw [hδ_eq]; exact lt_min hε zero_lt_one
  have hδ1 : δ ≤ 1 := by rw [hδ_eq]; exact min_le_right ε 1
  have hδε : δ ≤ ε := by rw [hδ_eq]; exact min_le_left ε 1
  have hε₁_pos : 0 < O.eps₁ := by rw [hε₁]; positivity
  have hε₁_le1 : O.eps₁ ≤ 1 := by
    rw [hε₁, div_le_one (by positivity)]
    have hk'r : (2 : ℝ) ≤ (O.k' : ℝ) := by exact_mod_cast hk'2
    linarith
  have hε₂_pos : 0 < O.eps₂ := by rw [hε₂]; positivity
  have hε₃_pos : 0 < O.eps₃ := by rw [hε₃]; positivity
  let ui : ℕ → V := fun i ↦ if i % 2 = 0 then u else v
  let vi : ℕ → V := fun i ↦ if i % 2 = 0 then v else u
  have huv_comm : ∀ i : ℕ, edistAvoid G x (ui i) (vi i) = edistAvoid G x u v := by
    intro i; dsimp only [ui, vi]; split_ifs
    · rfl
    · exact edistAvoid_comm G x v u
  have hswap : ∀ i : ℕ, ui (i + 1) = vi i ∧ vi (i + 1) = ui i := by
    intro i; dsimp only [ui, vi]
    by_cases he : i % 2 = 0
    · have hodd : (i + 1) % 2 ≠ 0 := by omega
      simp [he, hodd]
    · have heven : (i + 1) % 2 = 0 := by omega
      simp [he, heven]
  -- (a) Lower bound `edistAvoid G x u v ≤ O.queryDist u v x`.
  have hlo : edistAvoid G x u v ≤ O.queryDist u v x := by
    unfold AllPairsOracle.queryDist
    refine Finset.le_inf fun i _ ↦ ?_
    dsimp only
    rw [show (if i.1 % 2 = 0 then u else v) = ui i.1 from rfl,
      show (if i.1 % 2 = 0 then v else u) = vi i.1 from rfl]
    cases hwit : (O.witnessOracles i).queryWitness (ui i.1) x with
    | none => simp
    | some w =>
      dsimp only
      let := O.clusterFintype i w
      split_ifs with hvU hwU hxU hreach
      · have hN := (hNs_q i (ui i.1) x).2.2 w hwit
        have hC := (hCls_q i w hwU ⟨vi i.1, hvU⟩ ⟨x, hxU⟩).1
        have hC_G : edistAvoid G x w (vi i.1) ≤
            (O.clusterOracles i w hwU).queryDist ⟨vi i.1, hvU⟩ ⟨x, hxU⟩ :=
          edistAvoid_le_clusterGraph.trans hC
        calc
          edistAvoid G x u v = edistAvoid G x (ui i.1) (vi i.1) := (huv_comm i.1).symm
          _ ≤ edistAvoid G x (ui i.1) w + edistAvoid G x w (vi i.1) :=
              edistAvoid_triangle G x (ui i.1) w (vi i.1)
          _ ≤ (O.witnessOracles i).queryDist (ui i.1) x +
              (O.clusterOracles i w hwU).queryDist ⟨vi i.1, hvU⟩ ⟨x, hxU⟩ :=
              add_le_add hN.2.2.1 hC_G
      · have hN := (hNs_q i (ui i.1) x).2.2 w hwit
        let Gw := clusterGraph G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁
        let Ow := O.clusterOracles i w hwU
        have htr_ge : edistAvoid G x w (vi i.1) ≤
            (Ow.compTree.dist ⟨⟨w, hwU⟩, SimpleGraph.Reachable.refl _⟩
              ⟨⟨vi i.1, hvU⟩, hreach⟩ : ℕ∞) := by
          have h1 : Gw.edist ⟨w, hwU⟩ ⟨vi i.1, hvU⟩ ≤
              (Ow.compTree.dist ⟨⟨w, hwU⟩, SimpleGraph.Reachable.refl _⟩
                ⟨⟨vi i.1, hvU⟩, hreach⟩ : ℕ∞) := by
            let p := liftUWalk
              ((Ow.compBFS.isTree.uniquePath ⟨⟨w, hwU⟩, SimpleGraph.Reachable.refl _⟩
                ⟨⟨vi i.1, hvU⟩, hreach⟩).mapLe Ow.compBFS.le)
            have hlen : p.length =
                Ow.compTree.dist ⟨⟨w, hwU⟩, SimpleGraph.Reachable.refl _⟩
                  ⟨⟨vi i.1, hvU⟩, hreach⟩ := by
              rw [liftUWalk_length, SimpleGraph.Walk.length_mapLe,
                Ow.compBFS.isTree.uniquePath_length_eq_dist]
            rw [← hlen]; exact Gw.edist_le p
          exact (edistAvoid_le_edist_clusterGraph hxU).trans h1
        calc
          edistAvoid G x u v = edistAvoid G x (ui i.1) (vi i.1) := (huv_comm i.1).symm
          _ ≤ edistAvoid G x (ui i.1) w + edistAvoid G x w (vi i.1) :=
              edistAvoid_triangle G x (ui i.1) w (vi i.1)
          _ ≤ (O.witnessOracles i).queryDist (ui i.1) x +
              (Ow.compTree.dist ⟨⟨w, hwU⟩, SimpleGraph.Reachable.refl _⟩
                ⟨⟨vi i.1, hvU⟩, hreach⟩ : ℕ∞) := add_le_add hN.2.2.1 htr_ge
      · simp
      · simp
      · simp
  -- (b) When `edistAvoid G x u v = (d : ℕ∞)`, prove `O.queryDist u v x = (q : ℕ∞)` with
  -- `(q : ℝ) ≤ (2 * k - 1) * (1 + ε) * d`.
  have hupper : ∀ d : ℕ, edistAvoid G x u v = (d : ℕ∞) →
      ∃ q : ℕ, O.queryDist u v x = (q : ℕ∞) ∧
        (q : ℝ) ≤ (2 * (k : ℝ) - 1) * (1 + ε) * (d : ℝ) := by
    intro d hd
    have hux : u ≠ x := fun h ↦ by
      rw [h, edistAvoid_eq_top_left] at hd; exact ENat.natCast_ne_top d hd.symm
    set r : ℝ := (1 + O.eps₁) * (1 + O.eps₂)
    have hr1 : 1 ≤ r := by
      dsimp only [r]
      exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have hr_pow : r ^ (O.k' - 1) ≤ 1 + 3 * δ / 8 := by
      have hr_le : r ≤ 1 + 3 * δ / (16 * (O.k' : ℝ)) := by
        dsimp only [r]
        have hdiv : O.eps₁ * O.eps₁ ≤ O.eps₁ := mul_le_of_le_one_right hε₁_pos.le hε₁_le1
        have heq12 : O.eps₂ = O.eps₁ := hε₂.trans hε₁.symm
        rw [heq12]
        have hadd : (1 + O.eps₁) * (1 + O.eps₁) = 1 + 2 * O.eps₁ + O.eps₁ * O.eps₁ := by ring
        rw [hadd]
        have h3 : 3 * O.eps₁ = 3 * δ / (16 * (O.k' : ℝ)) := by rw [hε₁]; ring
        linarith
      have hrexp : r ≤ Real.exp (3 * δ / (16 * (O.k' : ℝ))) :=
        hr_le.trans (by linarith [Real.add_one_le_exp (3 * δ / (16 * (O.k' : ℝ)))])
      have hpow1 : r ^ (O.k' - 1) ≤ (Real.exp (3 * δ / (16 * (O.k' : ℝ)))) ^ (O.k' - 1) :=
        pow_le_pow_left₀ (by linarith) hrexp (O.k' - 1)
      rw [← Real.exp_nat_mul] at hpow1
      have harg_le : ((O.k' - 1 : ℕ) : ℝ) * (3 * δ / (16 * (O.k' : ℝ))) ≤ 3 * δ / 16 := by
        have hk'1 : ((O.k' - 1 : ℕ) : ℝ) ≤ (O.k' : ℝ) := by exact_mod_cast Nat.sub_le O.k' 1
        have heq : (O.k' : ℝ) * (3 * δ / (16 * (O.k' : ℝ))) = 3 * δ / 16 := by
          field_simp [hk'_pos.ne']
        exact (mul_le_mul_of_nonneg_right hk'1 (by positivity)).trans (le_of_eq heq)
      have hexp2 := exp_le_one_add_two_mul (y := 3 * δ / 16) (by positivity) (by linarith)
      exact hpow1.trans ((Real.exp_le_exp.mpr harg_le).trans (by linarith))
    have hex_hit : ∃ i : Fin O.k', ∃ (w : V) (qi : ℕ),
        (O.witnessOracles i).queryWitness (ui i.1) x = some w ∧
        (O.witnessOracles i).queryDist (ui i.1) x = (qi : ℕ∞) ∧
        (qi : ℝ) ≤ (i.1 : ℝ) * r ^ i.1 * (d : ℝ) ∧
        w ∈ truncBallAvoid G x (vi i.1) (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁ := by
      suffices hstep : ∀ (m : ℕ) (hm : m < O.k'),
          (∃ i : Fin O.k', ∃ (w : V) (qi : ℕ),
            (O.witnessOracles i).queryWitness (ui i.1) x = some w ∧
            (O.witnessOracles i).queryDist (ui i.1) x = (qi : ℕ∞) ∧
            (qi : ℝ) ≤ (i.1 : ℝ) * r ^ i.1 * (d : ℝ) ∧
            w ∈ truncBallAvoid G x (vi i.1) (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁) ∨
          (∃ (w : V) (qm : ℕ),
            (O.witnessOracles ⟨m, hm⟩).queryWitness (ui m) x = some w ∧
            (O.witnessOracles ⟨m, hm⟩).queryDist (ui m) x = (qm : ℕ∞) ∧
            (qm : ℝ) ≤ (m : ℝ) * r ^ m * (d : ℝ)) by
        rcases hstep (O.k' - 1) (by omega) with hhit | ⟨w, qm, hwit, hqm, hqm_le⟩
        · exact hhit
        · refine ⟨⟨O.k' - 1, by omega⟩, w, qm, hwit, hqm, hqm_le, ?_⟩
          have hN := (hNs_q ⟨O.k' - 1, by omega⟩ (ui (O.k' - 1)) x).2.2 w hwit
          have hfin_vw : edistAvoid G x (vi (O.k' - 1)) w ≠ ⊤ := by
            have htri := edistAvoid_triangle G x (vi (O.k' - 1)) (ui (O.k' - 1)) w
            rw [edistAvoid_comm G x (vi (O.k' - 1)) (ui (O.k' - 1)), huv_comm, hd] at htri
            have hle : edistAvoid G x (vi (O.k' - 1)) w ≤ ((d + qm : ℕ) : ℕ∞) :=
              htri.trans (by rw [Nat.cast_add]; exact add_le_add le_rfl (hqm ▸ hN.2.2.1))
            exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
          exact mem_truncBallAvoid_iff.mpr ⟨hN.1, hfin_vw, fun dB hdB _ _ ↦ by
            have htopB : O.levels (O.k' - 1 + 1) = ∅ := hAtop _ (by omega)
            rw [htopB, edistAvoidToSet_empty] at hdB
            exact (ENat.natCast_ne_top dB hdB.symm).elim⟩
      intro m
      induction m with
      | zero =>
        intro hm
        right
        have h0 : edistAvoidToSet G x (ui 0) (O.levels 0) = 0 := by
          rw [O.levels_zero]
          refine le_antisymm ((edistAvoidToSet_le_of_mem (Set.mem_univ (ui 0))).trans ?_) zero_le
          have hne : ui 0 ≠ x := by simp [ui, hux]
          rw [edistAvoid_self_of_ne G hne]
        have hsp0 := hNs_q ⟨0, hm⟩ (ui 0) x
        have hne_none : (O.witnessOracles ⟨0, hm⟩).queryWitness (ui 0) x ≠ none := by
          rw [ne_eq, hsp0.1, h0]; exact ENat.zero_ne_top
        obtain ⟨w0, hw0⟩ : ∃ w0, (O.witnessOracles ⟨0, hm⟩).queryWitness (ui 0) x = some w0 := by
          cases h : (O.witnessOracles ⟨0, hm⟩).queryWitness (ui 0) x with
          | none => exact (hne_none h).elim
          | some w0 => exact ⟨w0, rfl⟩
        obtain ⟨q0, hq0, hq0_le⟩ := (hsp0.2.2 w0 hw0).2.2.2 0 h0
        refine ⟨w0, q0, hw0, hq0, ?_⟩
        simpa using hq0_le
      | succ m ih =>
        intro hm
        rcases ih (by omega) with hhit | ⟨wm, qm, hwm, hqm, hqm_le⟩
        · exact Or.inl hhit
        · by_cases hmem : wm ∈ truncBallAvoid G x (vi m) (O.levels m) (O.levels (m + 1)) O.eps₁
          · exact Or.inl ⟨⟨m, by omega⟩, wm, qm, hwm, hqm, hqm_le, hmem⟩
          · right
            have hNm := (hNs_q ⟨m, by omega⟩ (ui m) x).2.2 wm hwm
            have hvw_le : edistAvoid G x (vi m) wm ≤ ((d + qm : ℕ) : ℕ∞) := by
              have htri := edistAvoid_triangle G x (vi m) (ui m) wm
              rw [edistAvoid_comm G x (vi m) (ui m), huv_comm, hd] at htri
              exact htri.trans (by rw [Nat.cast_add]; exact add_le_add le_rfl (hqm ▸ hNm.2.2.1))
            have hvw_fin : edistAvoid G x (vi m) wm ≠ ⊤ :=
              ne_top_of_le_ne_top (ENat.natCast_ne_top _) hvw_le
            obtain ⟨dw, hdw⟩ := ENat.ne_top_iff_exists.mp hvw_fin
            have hdw_le : dw ≤ d + qm := by rw [← hdw] at hvw_le; exact_mod_cast hvw_le
            rw [mem_truncBallAvoid_iff] at hmem
            push Not at hmem
            obtain ⟨dB, hdB, dw', hdw', hdB_le⟩ := hmem hNm.1 hvw_fin
            have hdw_eq : dw' = dw := ENat.natCast_inj.mp (hdw'.symm.trans hdw.symm)
            rw [hdw_eq] at hdB_le
            have hsp_next := hNs_q ⟨m + 1, hm⟩ (ui (m + 1)) x
            rw [(hswap m).1] at hsp_next ⊢
            have hne_none : (O.witnessOracles ⟨m + 1, hm⟩).queryWitness (vi m) x ≠ none := by
              rw [ne_eq, hsp_next.1, hdB]; exact ENat.natCast_ne_top dB
            obtain ⟨w_next, hw_next⟩ :
                ∃ w_next, (O.witnessOracles ⟨m + 1, hm⟩).queryWitness (vi m) x = some w_next := by
              cases h : (O.witnessOracles ⟨m + 1, hm⟩).queryWitness (vi m) x with
              | none => exact (hne_none h).elim
              | some w_next => exact ⟨w_next, rfl⟩
            obtain ⟨q_next, hq_next, hq_next_le⟩ := (hsp_next.2.2 w_next hw_next).2.2.2 dB hdB
            refine ⟨w_next, q_next, hw_next, hq_next, ?_⟩
            have hdw_r : (dw : ℝ) ≤ (d : ℝ) + (qm : ℝ) := by exact_mod_cast hdw_le
            have h1 : (q_next : ℝ) ≤ r * ((d : ℝ) + (qm : ℝ)) := by
              dsimp only [r]
              have h12 : (dB : ℝ) ≤ (1 + O.eps₁) * ((d : ℝ) + (qm : ℝ)) :=
                hdB_le.trans (mul_le_mul_of_nonneg_left hdw_r (by linarith))
              have := hq_next_le.trans (mul_le_mul_of_nonneg_left h12 (by linarith))
              linarith
            have h2 : (d : ℝ) + (qm : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * r ^ m * (d : ℝ) := by
              have hrm : (1 : ℝ) ≤ r ^ m := one_le_pow₀ hr1
              have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
              have hdm : (d : ℝ) ≤ r ^ m * (d : ℝ) := le_mul_of_one_le_left hd0 hrm
              push_cast
              linarith
            have h3 : r * (((m + 1 : ℕ) : ℝ) * r ^ m * (d : ℝ)) =
                ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) * (d : ℝ) := by
              rw [pow_succ]; ring
            exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by linarith)).trans (le_of_eq h3))
    obtain ⟨i, w, qi, hwit, hqi, hqi_le, hw_ball⟩ := hex_hit
    have hv_cl : vi i.1 ∈ truncClusterAvoid G x w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁ :=
      mem_truncClusterAvoid_iff.mpr hw_ball
    have hvU : vi i.1 ∈ unionTruncCluster G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁ :=
      mem_unionTruncCluster_of_mem hv_cl
    have hwU : w ∈ unionTruncCluster G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁ := by
      have hfin_wv : edistAvoid G x w (vi i.1) ≠ ⊤ := by
        rw [edistAvoid_comm]; exact (mem_truncBallAvoid_iff.mp hw_ball).2.1
      obtain ⟨p, hpx, hplen⟩ := exists_path_length_eq_edistAvoid hfin_wv
      exact mem_unionTruncCluster_of_mem
        (mem_truncClusterAvoid_of_mem_shortest_walk hε₁_pos.le hv_cl hpx hplen
          p.1.start_mem_support)
    have hN := (hNs_q i (ui i.1) x).2.2 w hwit
    have hwv_le : edistAvoid G x w (vi i.1) ≤ ((d + qi : ℕ) : ℕ∞) := by
      have htri := edistAvoid_triangle G x w (ui i.1) (vi i.1)
      rw [edistAvoid_comm G x w (ui i.1), huv_comm, hd] at htri
      exact htri.trans (by
        rw [Nat.cast_add, add_comm (d : ℕ∞) (qi : ℕ∞)]
        exact add_le_add (hqi ▸ hN.2.2.1) le_rfl)
    have hwv_fin : edistAvoid G x w (vi i.1) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hwv_le
    obtain ⟨dwv, hdwv⟩ := ENat.ne_top_iff_exists.mp hwv_fin
    have hdwv_le : dwv ≤ d + qi := by rw [← hdwv] at hwv_le; exact_mod_cast hwv_le
    have hcand_le : ∃ q2 : ℕ, O.queryDist u v x ≤ ((qi + q2 : ℕ) : ℕ∞) ∧
        (q2 : ℝ) ≤ (1 + O.eps₃) * (dwv : ℝ) := by
      let := O.clusterFintype i w
      let Gw := clusterGraph G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁
      let Ow := O.clusterOracles i w hwU
      have hinf_le : O.queryDist u v x ≤ (O.witnessOracles i).queryDist (ui i.1) x +
          (if hxU : x ∈ unionTruncCluster G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁ then
            Ow.queryDist ⟨vi i.1, hvU⟩ ⟨x, hxU⟩
          else if hreach : Gw.Reachable ⟨w, hwU⟩ ⟨vi i.1, hvU⟩ then
            (Ow.compTree.dist ⟨⟨w, hwU⟩, SimpleGraph.Reachable.refl _⟩
              ⟨⟨vi i.1, hvU⟩, hreach⟩ : ℕ∞)
          else ⊤) := by
        unfold AllPairsOracle.queryDist
        refine (Finset.inf_le (Finset.mem_univ i)).trans_eq ?_
        dsimp only
        rw [show (if i.1 % 2 = 0 then u else v) = ui i.1 from rfl,
          show (if i.1 % 2 = 0 then v else u) = vi i.1 from rfl, hwit]
        simp only [hvU, hwU, ↓reduceDIte]
        rfl
      by_cases hxU : x ∈ unionTruncCluster G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁
      · simp only [hxU, ↓reduceDIte] at hinf_le
        have hC_eq : edistAvoid Gw ⟨x, hxU⟩ ⟨w, hwU⟩ ⟨vi i.1, hvU⟩ = (dwv : ℕ∞) := by
          rw [edistAvoid_clusterGraph_eq hε₁_pos.le hv_cl hwU hvU hxU, ← hdwv]
        have hCsp := hCls_q i w hwU ⟨vi i.1, hvU⟩ ⟨x, hxU⟩
        have hCfin : Ow.queryDist ⟨vi i.1, hvU⟩ ⟨x, hxU⟩ ≠ ⊤ := by
          rw [ne_eq, hCsp.2.1, hC_eq]; exact ENat.natCast_ne_top dwv
        obtain ⟨q2, hq2⟩ := ENat.ne_top_iff_exists.mp hCfin
        have hq2_le := hCsp.2.2 dwv q2 hC_eq hq2.symm
        rw [hqi, ← hq2, ← Nat.cast_add] at hinf_le
        exact ⟨q2, hinf_le, hq2_le⟩
      · simp only [hxU, ↓reduceDIte] at hinf_le
        have hstat_eq : Gw.edist ⟨w, hwU⟩ ⟨vi i.1, hvU⟩ = (dwv : ℕ∞) := by
          rw [edist_clusterGraph_eq_of_not_mem hε₁_pos.le hv_cl hwU hvU hxU, ← hdwv]
        have hreach : Gw.Reachable ⟨w, hwU⟩ ⟨vi i.1, hvU⟩ := by
          rw [← SimpleGraph.edist_ne_top_iff_reachable, hstat_eq]
          exact ENat.natCast_ne_top dwv
        simp only [hreach, ↓reduceDIte] at hinf_le
        have htr_eq : Ow.compTree.dist ⟨⟨w, hwU⟩, SimpleGraph.Reachable.refl _⟩
            ⟨⟨vi i.1, hvU⟩, hreach⟩ = dwv := by
          have h1 : (Ow.compTree.dist ⟨⟨w, hwU⟩, SimpleGraph.Reachable.refl _⟩
              ⟨⟨vi i.1, hvU⟩, hreach⟩ : ℝ≥0∞) =
              wdist (Gw.induce {z | Gw.Reachable ⟨w, hwU⟩ z}) (fun _ _ ↦ 1)
                ⟨⟨w, hwU⟩, SimpleGraph.Reachable.refl _⟩ ⟨⟨vi i.1, hvU⟩, hreach⟩ := by
            rw [← Ow.compBFS.dist_eq ⟨⟨vi i.1, hvU⟩, hreach⟩, walkWeight_mapLe, walkWeight_one,
              Ow.compBFS.isTree.uniquePath_length_eq_dist]; simp
          have h2 : (Ow.compTree.dist ⟨⟨w, hwU⟩, SimpleGraph.Reachable.refl _⟩
              ⟨⟨vi i.1, hvU⟩, hreach⟩ : ℕ∞) = Gw.edist ⟨w, hwU⟩ ⟨vi i.1, hvU⟩ := by
            refine le_antisymm ?_ ?_
            · refine le_iInf fun p ↦ ?_
              have hq := wdist_le (fun _ _ ↦ (1 : NNReal))
                (projUWalk (SimpleGraph.Reachable.refl (G := Gw)
                  (⟨w, hwU⟩ : unionTruncCluster G w (O.levels i.1) (O.levels (i.1 + 1)) O.eps₁)) p)
              rw [← h1, walkWeight_one, projUWalk_length] at hq
              exact_mod_cast hq
            · let p := liftUWalk
                ((Ow.compBFS.isTree.uniquePath ⟨⟨w, hwU⟩, SimpleGraph.Reachable.refl _⟩
                  ⟨⟨vi i.1, hvU⟩, hreach⟩).mapLe Ow.compBFS.le)
              have hlen : p.length =
                  Ow.compTree.dist ⟨⟨w, hwU⟩, SimpleGraph.Reachable.refl _⟩
                    ⟨⟨vi i.1, hvU⟩, hreach⟩ := by
                rw [liftUWalk_length, SimpleGraph.Walk.length_mapLe,
                  Ow.compBFS.isTree.uniquePath_length_eq_dist]
              rw [← hlen]; exact Gw.edist_le p
          rw [hstat_eq] at h2
          exact ENat.natCast_inj.mp h2
        rw [hqi, htr_eq, ← Nat.cast_add] at hinf_le
        exact ⟨dwv, hinf_le, le_mul_of_one_le_left (Nat.cast_nonneg dwv) (by linarith)⟩
    obtain ⟨q2, hq_bound, hq2_le⟩ := hcand_le
    have hQ_fin : O.queryDist u v x ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hq_bound
    obtain ⟨q, hq⟩ := ENat.ne_top_iff_exists.mp hQ_fin
    refine ⟨q, hq.symm, ?_⟩
    have hq_nat : q ≤ qi + q2 := by rw [← hq] at hq_bound; exact_mod_cast hq_bound
    have hq_r : (q : ℝ) ≤ (qi : ℝ) + (q2 : ℝ) := by exact_mod_cast hq_nat
    have hdwv_r : (dwv : ℝ) ≤ (d : ℝ) + (qi : ℝ) := by exact_mod_cast hdwv_le
    have hqi_k' : (qi : ℝ) ≤ ((O.k' - 1 : ℕ) : ℝ) * r ^ (O.k' - 1) * (d : ℝ) := by
      have hi1 : (i.1 : ℝ) ≤ ((O.k' - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i.1 ≤ O.k' - 1)
      have hr_mono : r ^ i.1 ≤ r ^ (O.k' - 1) := pow_le_pow_right₀ hr1 (by omega)
      have hmul := mul_le_mul hi1 hr_mono (by positivity) (Nat.cast_nonneg _)
      exact hqi_le.trans (mul_le_mul_of_nonneg_right hmul (Nat.cast_nonneg d))
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hqi0 : (0 : ℝ) ≤ (qi : ℝ) := Nat.cast_nonneg qi
    have hrk'_ge1 : (1 : ℝ) ≤ r ^ (O.k' - 1) := one_le_pow₀ hr1
    have hq2_le' : (q2 : ℝ) ≤ (1 + O.eps₃) * ((d : ℝ) + (qi : ℝ)) :=
      hq2_le.trans (mul_le_mul_of_nonneg_left hdwv_r (by linarith))
    have hqi_le' : (qi : ℝ) ≤ (1 + O.eps₃) * (qi : ℝ) :=
      le_mul_of_one_le_left hqi0 (by linarith)
    have hstep1 : (q : ℝ) ≤ (1 + O.eps₃) * ((d : ℝ) + 2 * (qi : ℝ)) := by linarith
    have hstep2 : (d : ℝ) + 2 * (qi : ℝ) ≤ (2 * (O.k' : ℝ) - 1) * r ^ (O.k' - 1) * (d : ℝ) := by
      have hsub : ((O.k' - 1 : ℕ) : ℝ) = (O.k' : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ O.k'), Nat.cast_one]
      rw [hsub] at hqi_k'
      have hd_le : (d : ℝ) ≤ r ^ (O.k' - 1) * (d : ℝ) := le_mul_of_one_le_left hd0 hrk'_ge1
      linarith
    have hprod_eps : (1 + O.eps₃) * r ^ (O.k' - 1) ≤ 1 + ε := by
      have h1 : (1 + O.eps₃) * r ^ (O.k' - 1) ≤ (1 + δ / 4) * (1 + 3 * δ / 8) := by
        rw [hε₃]
        exact mul_le_mul_of_nonneg_left hr_pow (by linarith)
      have hδsq : δ * δ ≤ δ := mul_le_of_le_one_right hδ0.le hδ1
      have h2 : (1 + δ / 4) * (1 + 3 * δ / 8) ≤ 1 + δ := by linarith
      linarith
    have h2k'_le : 2 * (O.k' : ℝ) - 1 ≤ 2 * (k : ℝ) - 1 := by
      have : (O.k' : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'_le_k
      linarith
    have h2k'_pos : 0 ≤ 2 * (O.k' : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (O.k' : ℝ) := by exact_mod_cast hk'2
      linarith
    calc
      (q : ℝ) ≤ (1 + O.eps₃) * ((2 * (O.k' : ℝ) - 1) * r ^ (O.k' - 1) * (d : ℝ)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by linarith))
      _ = (2 * (O.k' : ℝ) - 1) * ((1 + O.eps₃) * r ^ (O.k' - 1)) * (d : ℝ) := by ring
      _ ≤ (2 * (k : ℝ) - 1) * (1 + ε) * (d : ℝ) := by
        have h1 := mul_le_mul h2k'_le hprod_eps (by positivity) (by linarith)
        exact mul_le_mul_of_nonneg_right h1 hd0
  -- (c) Assemble all three query properties.
  refine ⟨hlo, ?_, fun d q hd hq ↦ ?_⟩
  · constructor
    · intro htop
      by_contra hfin
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfin
      obtain ⟨q, hq, _⟩ := hupper d hd.symm
      rw [htop] at hq
      exact ENat.natCast_ne_top q hq.symm
    · intro htop
      rw [htop] at hlo
      exact top_unique hlo
  · obtain ⟨q', hq', hle⟩ := hupper d hd
    have hqq' : q = q' := ENat.natCast_inj.mp (hq.symm.trans hq')
    rwa [hqq']

/-- **Theorem 5.3 (`\label{APASP-oracle-under-vertex-failure}`, `main.tex:868-876`)**: Given any
finite unweighted graph $G = (V, E)$ on $n = |V| \ge 2$ vertices, any integer $k > 1$, and any
$\epsilon > 0$, there exists a concrete `AllPairsOracle G k ε` of size
$O\bigl(k n^{1+1/k} \frac{\log^3 n}{\min(\epsilon, 1)^4}\bigr)$ (specifically
$\le 10^6 k n^{1+1/k} (\ln n)^3 / \min(\epsilon, 1)^4$ words) answering
$(2k-1)(1+\epsilon)$-approximate avoiding shortest-path distance queries between any pair
$(u, v)$ avoiding any single failed vertex $x$ in at most $k$ ($O(k)$) iterations. -/
theorem theorem_apasp_oracle [Fintype V] (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V)
    {k : ℕ} (hk : 1 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ O : AllPairsOracle G k ε,
      O.querySteps ≤ k ∧
      (O.spaceWords : ℝ) ≤
        (10 ^ 6 : ℝ) * (k : ℝ) * (Fintype.card V : ℝ) ^ (1 + 1 / (k : ℝ)) *
          (Real.log (Fintype.card V : ℝ)) ^ 3 / (min ε 1) ^ 4 ∧
      ∀ u v x : V,
        edistAvoid G x u v ≤ O.queryDist u v x ∧
        (O.queryDist u v x = ⊤ ↔ edistAvoid G x u v = ⊤) ∧
        (∀ d q : ℕ, edistAvoid G x u v = (d : ℕ∞) → O.queryDist u v x = (q : ℕ∞) →
          (q : ℝ) ≤ (2 * (k : ℝ) - 1) * (1 + ε) * (d : ℝ)) := by
  classical
  set n : ℕ := Fintype.card V
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have h1 := half_le_log_one_add (ε := 1) (by norm_num) le_rfl
    have h2 : Real.log (1 + 1 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by linarith)
    linarith [h1.trans h2]
  set k' : ℕ := min k (Nat.ceil (Real.log (n : ℝ)) + 1)
  have hceil_pos : 1 ≤ Nat.ceil (Real.log (n : ℝ)) := Nat.one_le_iff_ne_zero.mpr (by
    intro h; have := Nat.le_ceil (Real.log (n : ℝ)); rw [h] at this; simp at this; linarith)
  have hk'2 : 2 ≤ k' := le_min (by omega) (by omega)
  have hk'_le_k : k' ≤ k := min_le_left _ _
  have hk'_le_log : k' ≤ Nat.ceil (Real.log (n : ℝ)) + 1 := min_le_right _ _
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := by exact_mod_cast (by omega : 0 < k')
  set δ : ℝ := min ε 1
  have hδ0 : 0 < δ := lt_min hε zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right ε 1
  set ε₁ : ℝ := δ / (16 * (k' : ℝ))
  set ε₂ : ℝ := δ / (16 * (k' : ℝ))
  set ε₃ : ℝ := δ / 4
  have hε₂_pos : 0 < ε₂ := by dsimp only [ε₂]; positivity
  have hε₃_pos : 0 < ε₃ := by dsimp only [ε₃]; positivity
  obtain ⟨A, hA0, hAtop, _, hAcard_top, hball_stat, hball_av⟩ :=
    exists_good_hierarchy G hn hk'2 hk'_le_log
  let N_ex := fun i : Fin k' ↦ theorem_sssp_eps_witness G (A i.1) hε₂_pos
  let Ns : ∀ i : Fin k', EpsWitnessOracle G (A i.1) ε₂ := fun i ↦ Classical.choose (N_ex i)
  have hNs_sp : ∀ i : Fin k', _ := fun i ↦ Classical.choose_spec (N_ex i)
  let instCl : ∀ (i : Fin k') (w : V),
      Fintype (unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁) :=
    fun _ _ ↦ Fintype.ofFinite _
  let instDec : ∀ (i : Fin k') (w : V),
      Decidable (w ∈ unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁) :=
    fun _ _ ↦ Classical.propDecidable _
  let Cl_ex := fun (i : Fin k') (w : V)
      (hw : w ∈ unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁) ↦
    let : Fintype (unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁) := instCl i w
    theorem_sssp_eps_dist (clusterGraph G w (A i.1) (A (i.1 + 1)) ε₁) ⟨w, hw⟩ hε₃_pos
  let Cls : ∀ (i : Fin k') (w : V)
      (hw : w ∈ unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁),
      let _ := instCl i w
      EpsDistOracle (clusterGraph G w (A i.1) (A (i.1 + 1)) ε₁) ⟨w, hw⟩ ε₃ :=
    fun i w hw ↦ Classical.choose (Cl_ex i w hw)
  have hCls_sp : ∀ (i : Fin k') (w : V)
      (hw : w ∈ unionTruncCluster G w (A i.1) (A (i.1 + 1)) ε₁), _ :=
    fun i w hw ↦ Classical.choose_spec (Cl_ex i w hw)
  let O : AllPairsOracle G k ε :=
    { k' := k'
      k'_bounds := ⟨hk'2, hk'_le_k⟩
      eps₁ := ε₁
      eps₂ := ε₂
      eps₃ := ε₃
      levels := A
      levels_zero := hA0
      levels_top := hAtop k' le_rfl
      witnessOracles := Ns
      clusterFintype := instCl
      clusterMemDec := instDec
      clusterOracles := Cls
      querySteps_eq := rfl
      spaceWords_eq := rfl }
  refine ⟨O, by rw [O.querySteps_eq]; exact hk'_le_k, ?_, ?_⟩
  · rw [O.spaceWords_eq]
    exact apasp_space_bound hn hk'2 hk'_le_k hk'_le_log rfl hδ0 hδ1 rfl rfl rfl
      hAcard_top hball_stat hball_av Ns (fun i ↦ (hNs_sp i).1) instCl instDec Cls
      (fun i w hw ↦ (hCls_sp i w hw).1)
  · exact apasp_query_correct O hε rfl rfl rfl rfl hAtop
      (fun i v x ↦ (hNs_sp i).2 v x) (fun i w hw v x ↦ (hCls_sp i w hw).2 v x)

end AllPairsOracleSection

/-! ### Concrete Joint Non-Vacuity Witnesses on Non-Degenerate Graphs -/

section NonVacuityWitnesses

/-- Unweighted cycle graph $C_n$ on `Fin n` (`n ≥ 3`). -/
def finCycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u.1 + 1) % n = v.1 ∨ (v.1 + 1) % n = u.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Non-degenerate positive non-uniform edge weights on `Fin 5`: edge weights `2` and `3`. -/
def nonUniformWeightC5 (u v : Fin 5) : NNReal :=
  if (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) then 3 else 2

/-- Joint non-vacuity witness for **Theorem 3.4** (`theorem_path`) and **Theorem 3.6**
(`theorem_tree`) on the non-degenerate 5-cycle `finCycleGraph 5` with non-uniform positive edge
weights (`nonUniformWeightC5`). -/
theorem witness_weighted_c5_tree_and_path :
    ∃ (G : SimpleGraph (Fin 5)) (w : Fin 5 → Fin 5 → NNReal) (hw : IsPosWeight G w)
      (T : SimpleGraph (Fin 5)) (hSPT : IsShortestPathTree G w 0 T),
      G.Connected ∧
      (∃ O_P : PathOracle G w 0 2 T hSPT,
        O_P.spaceWords ≤ 10 * Fintype.card (Fin 5) ∧
        ∀ (v : Fin 5) (i : Fin (O_P.pathLen + 1)),
          O_P.queryWalk v i = none ↔
            wdistAvoid G w (pathVert hSPT.isTree 0 2 i.1) 0 v = ⊤) ∧
      (∃ O_T : GeneralTreeOracle G w 0 hw,
        O_T.spaceWords ≤ 21 * Fintype.card (Fin 5) * (Nat.log 2 (Fintype.card (Fin 5)) + 1) ∧
        ∀ v x : Fin 5, O_T.queryWalk v x = none ↔ wdistAvoid G w x 0 v = ⊤) := by
  have hw : IsPosWeight (finCycleGraph 5) nonUniformWeightC5 := by
    refine ⟨fun {u v} _ ↦ ?_, fun u v ↦ ?_⟩
    · dsimp only [nonUniformWeightC5]; split_ifs <;> norm_num
    · dsimp only [nonUniformWeightC5]; split_ifs <;> first | rfl | omega
  have hstep : ∀ i : ℕ, (hi : i < 4) →
      (finCycleGraph 5).Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := fun i hi ↦
    ⟨fun h ↦ by injection h with h; omega, Or.inl (by change (i + 1) % 5 = i + 1; omega)⟩
  have hreach0 : ∀ v : Fin 5, (finCycleGraph 5).Reachable 0 v := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact SimpleGraph.Reachable.refl 0
    | succ k ih =>
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (hstep k (by omega)))
  have hconn : (finCycleGraph 5).Connected := ⟨fun a b ↦ (hreach0 a).symm.trans (hreach0 b)⟩
  obtain ⟨T, hSPT⟩ := exists_isShortestPathTree hconn hw 0
  obtain ⟨O_P, hspP, _, hqP⟩ := theorem_path hSPT hw (t := 2)
  obtain ⟨O_T, hspT, _, hqT⟩ := theorem_tree hw 0
  exact ⟨finCycleGraph 5, nonUniformWeightC5, hw, T, hSPT, hconn,
    ⟨O_P, hspP, fun v i ↦ (hqP v i).1⟩, ⟨O_T, hspT, fun v x ↦ (hqT v x).1⟩⟩

/-- Joint non-vacuity witness for **Theorem 4.5** (`theorem_main_one_plus_eps`) and **Theorem 5.3**
(`theorem_apasp_oracle`) on the non-degenerate 6-cycle `finCycleGraph 6` with $k = 2$ and
$\epsilon = 1/2$. -/
theorem witness_unweighted_c6_eps_and_apasp :
    ∃ (O₁ : EpsPathOracle (finCycleGraph 6) 0 (1 / 2))
      (O₂ : AllPairsOracle (finCycleGraph 6) 2 (1 / 2)),
      O₂.querySteps ≤ 2 ∧
      (∀ z x : Fin 6, O₁.queryWalk z x = none ↔ edistAvoid (finCycleGraph 6) x 0 z = ⊤) ∧
      (∀ u v x : Fin 6, edistAvoid (finCycleGraph 6) x u v ≤ O₂.queryDist u v x) := by
  obtain ⟨O₁, _, hq₁⟩ := theorem_main_one_plus_eps (finCycleGraph 6) 0 (ε := 1 / 2) (by norm_num)
  obtain ⟨O₂, hst, _, hq₂⟩ :=
    theorem_apasp_oracle (finCycleGraph 6) (by simp) (k := 2) (by norm_num) (ε := 1 / 2)
      (by norm_num)
  exact ⟨O₁, O₂, hst, fun z x ↦ (hq₁ z x).1, fun u v x ↦ (hq₂ u v x).1⟩

end NonVacuityWitnesses

end Papers.arxiv_1001_0824

end
