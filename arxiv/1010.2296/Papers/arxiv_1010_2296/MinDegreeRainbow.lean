module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Anita Das, Deepak
   Rajendraprasad, Nithin M. Varma, "Rainbow Connection Number and Connected Dominating Sets",
   arXiv:1010.2296 (v1), https://arxiv.org/abs/1010.2296, DOI: https://doi.org/10.1002/jgt.20643.
   Original paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1010_2296.MinDegreeTightFamily
public import Papers.arxiv_1010_2296.TwoWayTwoStep

import PaperLib.Combinatorics.EdgeColoring.RainbowMetric
import Mathlib.Tactic.Positivity
import Papers.arxiv_1010_2296.TwoStepDominationSize

/-!
# Connected Two-Way Two-Step Domination Size and Minimum-Degree Rainbow Connection Bounds

This module completes the connected two-way two-step dominating set size bound and establishes the
unconditional minimum-degree upper bound on the rainbow connection number from Sections 2 and 3.3
of Chandran, Das, Rajendraprasad, and Varma (`arXiv:1010.2296v1`):

1. **Connected two-way two-step dominating set size bound**: combines the two-stage greedy
   refinement of `Papers.arxiv_1010_2296.TwoStepDominationSize` with the minimum-degree promotion
   criterion of `Papers.arxiv_1010_2296.TwoWayTwoStep` when $\delta(G) \ge 2$, and handles
   $\delta(G) \le 1$ via $D' = V(G)$ when $|V(G)| \ge 4$, proving that every finite connected
   simple graph $G$ of order $n \ge 4$ and minimum degree $\delta$ admits a connected two-way
   two-step dominating finset $D'$ satisfying $(|D'| + 2)(\delta + 1) \le 3n$, i.e.,
   $|D'| \le \frac{3n}{\delta + 1} - 2$.
2. **Sharpness of $n \ge 4$ on $P_3$**: certifies on `pathGraph 3` ($n = 3$, $\delta = 1$) that no
   connected two-way two-step dominating set has size at most
   $\frac{3 \cdot 3}{1 + 1} - 2 = \frac{5}{2}$, since both pendant endpoints and the central cut
   vertex are forced into $D'$.
3. **Unconditional minimum-degree upper bound on $\mathrm{rc}(G)$**: proves that every finite
   connected simple graph $G$ (for all $n \ge 1$ and all $\delta \ge 0$) satisfies
   $\mathrm{rc}(G)(\delta + 1) \le 3n + 3(\delta + 1)$ and
   $\mathrm{rc}(G) \le \frac{3n}{\delta + 1} + 3$, combining the $+6$ extension theorem for
   connected two-way two-step dominating sets with spanning-tree bounds for $n \ge 4$ and direct
   spanning-tree bounds $\mathrm{rc}(G) \le n - 1 \le 2$ for $n \le 3$.
4. **Intended-domain joint verification**: simultaneously verifies connectivity, order $n = 8$,
   minimum degree $\delta = 2$, diameter $5$, existence of a connected two-way two-step dominating
   set of size at most $6$, and $5 \le \mathrm{rc}(G) \le \frac{3 \cdot 8}{2 + 1} + 3 = 11$ on the
   layered extremal graph `minDegreeTightGraph 2 2`.

## Main declarations

- **Connected two-way two-step dominating set size bounds and sharpness**:
  `Connected.exists_isConnectedTwoWayTwoStepDominatingSet_card_le_of_two_le_minDegree`,
  `Connected.exists_isConnectedTwoWayTwoStepDominatingSet_mul_le`,
  `Connected.exists_isConnectedTwoWayTwoStepDominatingSet_card_le`,
  `not_exists_isConnectedTwoWayTwoStepDominatingSet_card_le_pathGraph_three`.
- **Minimum-degree rainbow connection upper bounds**:
  `Connected.toNat_rainbowConnectionNumber_mul_le`,
  `Connected.rainbowConnectionNumber_mul_le`,
  `Connected.toNat_rainbowConnectionNumber_le_three_mul_card_div_minDegree_add_three`.
- **Intended-domain joint benchmark**:
  `minDegreeTightGraph_two_two_joint_bounds`.

## Source correspondence

Corresponds to Sections 2 and 3.3 of `raindom.tex`
(`arXiv:1010.2296v1`):
- Theorem 8(ii) and Section 3.3 (lines 246–250, 317–320, and 344):
  `Connected.exists_isConnectedTwoWayTwoStepDominatingSet_card_le_of_two_le_minDegree`,
  `Connected.exists_isConnectedTwoWayTwoStepDominatingSet_mul_le`,
  `Connected.exists_isConnectedTwoWayTwoStepDominatingSet_card_le`, together with hypothesis
  sharpness `not_exists_isConnectedTwoWayTwoStepDominatingSet_card_le_pathGraph_three` (and the
  infinite tight family in `Papers.arxiv_1010_2296.MinDegreeTightFamily`).
- Theorem 10 and its proof (Section 2, lines 262–270):
  `Connected.toNat_rainbowConnectionNumber_mul_le`,
  `Connected.rainbowConnectionNumber_mul_le`,
  `Connected.toNat_rainbowConnectionNumber_le_three_mul_card_div_minDegree_add_three` (paired with
  the infinite tight lower-bound family in `Papers.arxiv_1010_2296.MinDegreeTightFamily` and
  jointly instantiated in `minDegreeTightGraph_two_two_joint_bounds`).
-/

@[expose] public section

namespace Papers.arxiv_1010_2296

open SimpleGraph

/-! ### 1. Connected Two-Way Two-Step Dominating Set Size Bounds -/

section DominationSize

variable {V : Type*}

private lemma one_le_minDegree_of_connected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) : 1 ≤ G.minDegree := by
  have : Nonempty V := hG.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine G.le_minDegree_of_forall_le_degree 1 fun v ↦ ?_
  obtain ⟨w, hvw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact (hvw rfl).elim
  | @cons _ u _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree v]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

/-- Every finite connected simple graph `G` with `2 ≤ G.minDegree` admits a connected two-way
two-step dominating finset `D'` satisfying `(D'.card + 2) * (G.minDegree + 1) ≤ 3 * |V|` and
`(D'.card : ℝ) ≤ 3 * |V| / (G.minDegree + 1) - 2`. -/
theorem Connected.exists_isConnectedTwoWayTwoStepDominatingSet_card_le_of_two_le_minDegree
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hδ : 2 ≤ G.minDegree) :
    ∃ D' : Finset V, IsConnectedTwoWayTwoStepDominatingSet G (D' : Set V) ∧
      (D'.card + 2) * (G.minDegree + 1) ≤ 3 * Fintype.card V ∧
      (D'.card : ℝ) ≤ 3 * (Fintype.card V : ℝ) / ((G.minDegree : ℝ) + 1) - 2 := by
  classical
  obtain ⟨D', hD'_step, hdeg, hmul, hreal⟩ :=
    Connected.exists_isConnectedStepDominatingSet_two_degree_bound_card_le hG hδ
  exact ⟨D',
    IsConnectedStepDominatingSet.isConnectedTwoWayTwoStepDominatingSet_of_two_le_minDegree'
      hD'_step hδ hdeg,
    hmul, hreal⟩

/-- Multiplicative natural-number form of the connected two-way two-step dominating set size bound:
every finite connected simple graph `G` on `4 ≤ |V|` vertices admits a connected two-way two-step
dominating finset `D'` satisfying `(D'.card + 2) * (G.minDegree + 1) ≤ 3 * |V|`. -/
theorem Connected.exists_isConnectedTwoWayTwoStepDominatingSet_mul_le
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 4 ≤ Fintype.card V) :
    ∃ D' : Finset V, IsConnectedTwoWayTwoStepDominatingSet G (D' : Set V) ∧
      (D'.card + 2) * (G.minDegree + 1) ≤ 3 * Fintype.card V := by
  by_cases hδ : 2 ≤ G.minDegree
  · obtain ⟨D', hD', hmul, _⟩ :=
      Connected.exists_isConnectedTwoWayTwoStepDominatingSet_card_le_of_two_le_minDegree hG hδ
    exact ⟨D', hD', hmul⟩
  · have hδ1 : G.minDegree = 1 :=
      le_antisymm (by omega) (one_le_minDegree_of_connected hG (by omega))
    refine ⟨Finset.univ, ?_, ?_⟩
    · simpa using Connected.isConnectedTwoWayTwoStepDominatingSet_univ hG
    · rw [Finset.card_univ, hδ1]
      omega

/-- Real-valued connected two-way two-step dominating set size bound: every finite connected simple
graph `G` on `4 ≤ |V|` vertices admits a connected two-way two-step dominating finset `D'` of size
at most `3 * |V| / (G.minDegree + 1) - 2`. -/
theorem Connected.exists_isConnectedTwoWayTwoStepDominatingSet_card_le
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 4 ≤ Fintype.card V) :
    ∃ D' : Finset V, IsConnectedTwoWayTwoStepDominatingSet G (D' : Set V) ∧
      (D'.card : ℝ) ≤ 3 * (Fintype.card V : ℝ) / ((G.minDegree : ℝ) + 1) - 2 := by
  obtain ⟨D', hD', hmul⟩ := Connected.exists_isConnectedTwoWayTwoStepDominatingSet_mul_le hG hn
  have hpos : (0 : ℝ) < (G.minDegree : ℝ) + 1 := by positivity
  have hcast : ((D'.card : ℝ) + 2) * ((G.minDegree : ℝ) + 1) ≤ 3 * (Fintype.card V : ℝ) := by
    exact_mod_cast hmul
  have hdiv := (le_div_iff₀ hpos).mpr hcast
  exact ⟨D', hD', by linarith⟩

/-- Sharpness of the order hypothesis `4 ≤ Fintype.card V` in
`Connected.exists_isConnectedTwoWayTwoStepDominatingSet_card_le`: on the $3$-vertex
path `pathGraph 3` ($n = 3$, $\delta = 1$), no connected two-way two-step dominating finset `D'`
satisfies `(D'.card : ℝ) ≤ 3 * |V| / (minDegree + 1) - 2` (`= 5 / 2`), because pendant containment
forces `0, 2 ∈ D'` and induced connectivity forces `1 ∈ D'`, giving `D'.card = 3`. -/
theorem not_exists_isConnectedTwoWayTwoStepDominatingSet_card_le_pathGraph_three :
    ¬ ∃ D' : Finset (Fin 3),
      IsConnectedTwoWayTwoStepDominatingSet (pathGraph 3) (D' : Set (Fin 3)) ∧
        (D'.card : ℝ) ≤
          3 * (Fintype.card (Fin 3) : ℝ) / (((pathGraph 3).minDegree : ℝ) + 1) - 2 := by
  rintro ⟨D', hD', hle⟩
  have hpen := hD'.isTwoWayTwoStepDominatingSet.pendantSet_subset
  have h0 : (0 : Fin 3) ∈ (D' : Set (Fin 3)) :=
    hpen (mem_pendantSet.mpr (isPendantVertex_iff_degree_eq_one.mpr (by decide)))
  have h2 : (2 : Fin 3) ∈ (D' : Set (Fin 3)) :=
    hpen (mem_pendantSet.mpr (isPendantVertex_iff_degree_eq_one.mpr (by decide)))
  have hconn : ((pathGraph 3).induce (D' : Set (Fin 3))).Connected :=
    (isConnectedTwoWayTwoStepDominatingSet_iff.mp hD').1
  obtain ⟨w⟩ := hconn.preconnected ⟨0, h0⟩ ⟨2, h2⟩
  have h1 : (1 : Fin 3) ∈ (D' : Set (Fin 3)) := by
    cases w with
    | @cons _ y _ hadj _ =>
      have hy : y.1 = 1 := by
        have hadj' : (pathGraph 3).Adj 0 y.1 := hadj
        revert hadj'
        generalize y.1 = z
        intro hadj'
        fin_cases z <;> first | rfl | exact absurd hadj' (by decide)
      exact hy ▸ y.2
  have huniv : D' = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
    fin_cases x <;> exact Finset.mem_coe.mp ‹_›
  have hmin : (pathGraph 3).minDegree = 1 := by decide
  rw [huniv, Finset.card_univ, Fintype.card_fin, hmin] at hle
  norm_num at hle

end DominationSize

/-! ### 2. Unconditional Minimum-Degree Upper Bound on Rainbow Connection Number -/

section RainbowMinDegreeBound

variable {V : Type*}

/-- Multiplicative natural-number form of the minimum-degree rainbow connection upper bound: every
finite connected simple graph `G` satisfies
`G.rainbowConnectionNumber.toNat * (G.minDegree + 1) ≤ 3 * |V| + 3 * (G.minDegree + 1)`. -/
theorem Connected.toNat_rainbowConnectionNumber_mul_le
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.rainbowConnectionNumber.toNat * (G.minDegree + 1) ≤
      3 * Fintype.card V + 3 * (G.minDegree + 1) := by
  by_cases hn : 4 ≤ Fintype.card V
  · obtain ⟨D', hD', hmul⟩ := Connected.exists_isConnectedTwoWayTwoStepDominatingSet_mul_le hG hn
    have hpos : 1 ≤ D'.card := Finset.card_pos.mpr (Finset.coe_nonempty.mp hD'.nonempty)
    have hconnD' : (G.induce (D' : Set V)).Connected :=
      (isConnectedTwoWayTwoStepDominatingSet_iff.mp hD').1
    have hrcD' : (G.induce (D' : Set V)).rainbowConnectionNumber.toNat ≤ D'.card - 1 := by
      simpa [Fintype.card_coe] using hconnD'.toNat_rainbowConnectionNumber_le_card_sub_one
    have hrc : G.rainbowConnectionNumber.toNat ≤ (D'.card + 2) + 3 := by
      have hstep := hD'.toNat_rainbowConnectionNumber_le
      omega
    calc G.rainbowConnectionNumber.toNat * (G.minDegree + 1)
        ≤ ((D'.card + 2) + 3) * (G.minDegree + 1) :=
          Nat.mul_le_mul_right (G.minDegree + 1) hrc
      _ = (D'.card + 2) * (G.minDegree + 1) + 3 * (G.minDegree + 1) := by ring
      _ ≤ 3 * Fintype.card V + 3 * (G.minDegree + 1) := Nat.add_le_add_right hmul _
  · have hrc_tree : G.rainbowConnectionNumber.toNat ≤ Fintype.card V - 1 :=
      hG.toNat_rainbowConnectionNumber_le_card_sub_one
    calc G.rainbowConnectionNumber.toNat * (G.minDegree + 1)
        ≤ 3 * (G.minDegree + 1) := Nat.mul_le_mul_right (G.minDegree + 1) (by omega)
      _ ≤ 3 * Fintype.card V + 3 * (G.minDegree + 1) := Nat.le_add_left _ _

/-- Extended-natural-number form of
`Connected.toNat_rainbowConnectionNumber_mul_le`. -/
theorem Connected.rainbowConnectionNumber_mul_le
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.rainbowConnectionNumber * ((G.minDegree + 1 : ℕ) : ℕ∞) ≤
      ((3 * Fintype.card V + 3 * (G.minDegree + 1) : ℕ) : ℕ∞) := by
  have hne : G.rainbowConnectionNumber ≠ ⊤ :=
    rainbowConnectionNumber_ne_top_iff_preconnected.mpr hG.preconnected
  rw [← ENat.natCast_toNat hne, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (Connected.toNat_rainbowConnectionNumber_mul_le hG)

/-- Every finite connected simple graph `G` satisfies
`(G.rainbowConnectionNumber.toNat : ℝ) ≤ 3 * |V| / (G.minDegree + 1) + 3`. -/
theorem Connected.toNat_rainbowConnectionNumber_le_three_mul_card_div_minDegree_add_three
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.rainbowConnectionNumber.toNat : ℝ) ≤
      3 * (Fintype.card V : ℝ) / ((G.minDegree : ℝ) + 1) + 3 := by
  have hpos : (0 : ℝ) < (G.minDegree : ℝ) + 1 := by positivity
  have hcast : (G.rainbowConnectionNumber.toNat : ℝ) * ((G.minDegree : ℝ) + 1) ≤
      3 * (Fintype.card V : ℝ) + 3 * ((G.minDegree : ℝ) + 1) := by
    exact_mod_cast Connected.toNat_rainbowConnectionNumber_mul_le hG
  have hle : ((G.rainbowConnectionNumber.toNat : ℝ) - 3) * ((G.minDegree : ℝ) + 1) ≤
      3 * (Fintype.card V : ℝ) := by linarith
  have hdiv := (le_div_iff₀ hpos).mpr hle
  linarith

end RainbowMinDegreeBound

/-! ### 3. Intended-Domain Joint Benchmark on `minDegreeTightGraph 2 2` -/

section Benchmarks

/-- Concrete joint intended-domain verification on the layered extremal graph
`G = minDegreeTightGraph 2 2` ($n = 8$, $\delta = 2$, $\mathrm{diam}(G) = 5$): simultaneously
verifies connectivity, exact vertex count `8`, exact minimum degree `2`, exact diameter `5`,
existence of a connected two-way two-step dominating finset of size at most `6`, the tight lower
bound `5 ≤ G.rainbowConnectionNumber.toNat`, and the minimum-degree upper bound
`(G.rainbowConnectionNumber.toNat : ℝ) ≤ 3 * 8 / (2 + 1) + 3` (`= 11`). -/
theorem minDegreeTightGraph_two_two_joint_bounds :
    (minDegreeTightGraph 2 2).Connected ∧
      Fintype.card (MinDegreeTightVertex 2 2) = 8 ∧
      (minDegreeTightGraph 2 2).minDegree = 2 ∧
      (minDegreeTightGraph 2 2).diam = 5 ∧
      (∃ D' : Finset (MinDegreeTightVertex 2 2),
        IsConnectedTwoWayTwoStepDominatingSet (minDegreeTightGraph 2 2)
          (D' : Set (MinDegreeTightVertex 2 2)) ∧
        D'.card ≤ 6) ∧
      5 ≤ (minDegreeTightGraph 2 2).rainbowConnectionNumber.toNat ∧
      ((minDegreeTightGraph 2 2).rainbowConnectionNumber.toNat : ℝ) ≤ 3 * 8 / (2 + 1) + 3 := by
  have hconn := connected_minDegreeTightGraph (δ := 2) (k := 2) (by omega) (by omega)
  have hcard : Fintype.card (MinDegreeTightVertex 2 2) = 8 :=
    card_minDegreeTightVertex (by omega) (by omega)
  have hmin : (minDegreeTightGraph 2 2).minDegree = 2 :=
    minDegree_minDegreeTightGraph (by omega) (by omega)
  have hdiam : (minDegreeTightGraph 2 2).diam = 5 :=
    diam_minDegreeTightGraph (by omega) (by omega)
  obtain ⟨D', hD', hmul⟩ :=
    Connected.exists_isConnectedTwoWayTwoStepDominatingSet_mul_le hconn (by rw [hcard]; omega)
  have hD'_card : D'.card ≤ 6 := by
    rw [hmin, hcard] at hmul
    omega
  have hrc_low_real :=
    three_mul_card_sub_two_div_minDegree_sub_one_le_rainbowConnectionNumber
      (δ := 2) (k := 2) (by omega) (by omega)
  rw [hcard, hmin] at hrc_low_real
  norm_num at hrc_low_real
  have hrc_low : 5 ≤ (minDegreeTightGraph 2 2).rainbowConnectionNumber.toNat := by
    exact_mod_cast hrc_low_real
  have hrc_high :=
    Connected.toNat_rainbowConnectionNumber_le_three_mul_card_div_minDegree_add_three hconn
  rw [hcard, hmin] at hrc_high
  norm_num at hrc_high ⊢
  exact ⟨hconn, hcard, hmin, hdiam, ⟨D', hD', hD'_card⟩, hrc_low, hrc_high⟩

end Benchmarks

end Papers.arxiv_1010_2296
