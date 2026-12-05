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

public import PaperLib.Combinatorics.Domination.StepDomination

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Connected Two-Step Dominating Set Size, Greedy Refinement, and Radius Bounds

This module formalizes the two-stage greedy construction for connected $2$-step dominating sets,
upper bounds on the connected $2$-step domination number $\gamma_{\mathrm{c}}^2(G)$, and the
resulting minimum-degree upper bounds on graph radius and diameter from Sections 2 and 3.3 of
Chandran, Das, Rajendraprasad, and Varma (`arXiv:1010.2296v1`):

1. **Stage 1 greedy $3$-step absorption and $\gamma_{\mathrm{c}}^2(G)$ upper bound**: starting from
   any singleton $D_0 = \{u\}$ in a finite connected simple graph $G$ of order $n$ and minimum
   degree $\delta$, repeatedly absorbs shortest $3$-step chains $(v, x_2, x_1, x_0)$ from
   $v \in N^3(D)$ into $D$. Each iteration preserves connectivity of $G[D]$, adds $3$ vertices to
   $D$, and increases $|D \cup N^1(D)|$ by at least $|N[v]| \ge \delta + 1$, yielding a connected
   $2$-step dominating finset $D$ satisfying $(|D| + 2)(\delta + 1) \le 3 (n - |N^2(D)|)$,
   $|D| \le \frac{3(n - |N^2(D)|)}{\delta + 1} - 2$, and
   $\gamma_{\mathrm{c}}^2(G) \le \frac{3n}{\delta + 1} - 2$.
2. **Radius and diameter bounds in terms of minimum degree**: combines the connected $2$-step
   domination bound with $\mathrm{rad}(G) \le \lfloor |D| / 2 \rfloor + 2$ and
   $\mathrm{diam}(G) \le \gamma_{\mathrm{c}}^2(G) + 3$ to establish
   $\mathrm{rad}(G) \le \frac{3n}{2(\delta + 1)} + 1$ and
   $\mathrm{diam}(G) \le \frac{3n}{\delta + 1} + 1$ for every finite connected graph $G$.
3. **Stage 2 greedy refinement for $\delta(G) \ge 2$**: starting from any connected $2$-step
   dominating finset $D$ when $\delta(G) \ge 2$, repeatedly absorbs $2$-step chains $(v, x_1)$
   whenever some $v \in N^2(D')$ has at least $\delta - 1$ neighbors in $N^2(D')$, reducing
   $|N^2(D')|$ by at least $\delta$ per step while adding $2$ vertices to $D'$. Combining Stage 1
   and Stage 2 yields a connected $2$-step dominating finset $D'$ in which every vertex of
   $N^2(D')$ has at most $\delta - 2$ neighbors in $N^2(D')$ (and hence at least $2$ neighbors in
   $N^1(D')$) and $(|D'| + 2)(\delta + 1) \le 3n$, i.e., $|D'| \le \frac{3n}{\delta + 1} - 2$.

## Main declarations

- **Stage 1 greedy construction and connected $2$-step domination bounds**:
  `Connected.exists_stageOne_domination`,
  `Connected.exists_isConnectedStepDominatingSet_two_mul_le`,
  `Connected.exists_isConnectedStepDominatingSet_two_card_le`,
  `Connected.toNat_connectedStepDominationNumber_two_le`.
- **Minimum-degree radius and diameter bounds**:
  `Connected.toNat_radius_le_three_mul_card_div_two_minDegree_add_one`,
  `Connected.diam_le_three_mul_card_div_minDegree_add_one`.
- **Stage 2 greedy refinement and combined degree-bounded construction**:
  `Connected.exists_stageTwo_refinement`,
  `IsStepDominatingSet.card_inter_stepNeighborFinset_one_add_two`,
  `Connected.exists_isConnectedStepDominatingSet_two_degree_bound_card_le`,
  `Connected.exists_isConnectedStepDominatingSet_two_ncard_inter_ge_two_card_le`.
- **Intended-domain benchmarks**:
  `connected_cycleGraph_six`, `minDegree_cycleGraph_six`,
  `connectedStepDominationNumber_two_cycleGraph_six`,
  `toNat_radius_cycleGraph_six`,
  `cycleGraph_six_twoStepDomination_and_radius_bounds`,
  `minDegree_pathGraph_four`,
  `pathGraph_four_twoStepDomination_and_radius_bounds`.

## Source correspondence

Corresponds to Sections 2 and 3.3 of `raindom.tex`
(`arXiv:1010.2296v1`):
- Theorem 8(i) and Stage 1 of Section 3.3 (lines 246–248, 321–330, and 342):
  `Connected.exists_stageOne_domination`,
  `Connected.exists_isConnectedStepDominatingSet_two_mul_le`,
  `Connected.exists_isConnectedStepDominatingSet_two_card_le`,
  `Connected.toNat_connectedStepDominationNumber_two_le`.
- Corollary 9 and the diameter remark below it (Section 2, lines 252–260):
  `Connected.toNat_radius_le_three_mul_card_div_two_minDegree_add_one`,
  `Connected.diam_le_three_mul_card_div_minDegree_add_one`.
- Stage 2 of Section 3.3 (lines 331–345):
  `Connected.exists_stageTwo_refinement`,
  `IsStepDominatingSet.card_inter_stepNeighborFinset_one_add_two`,
  `Connected.exists_isConnectedStepDominatingSet_two_degree_bound_card_le`,
  `Connected.exists_isConnectedStepDominatingSet_two_ncard_inter_ge_two_card_le`.
-/

@[expose] public section

namespace Papers.arxiv_1010_2296

open SimpleGraph

/-! ### 1. Stage 1 Greedy Algorithm and Connected $2$-Step Domination Size -/

section StageOneGreedy

variable {V : Type*}

private lemma minDegree_add_one_le_card_closedNeighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (v : V) :
    G.minDegree + 1 ≤ (G.closedNeighborFinset v).card := by
  rw [G.closedNeighborFinset_def v, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree v]
  exact Nat.add_le_add_right (G.minDegree_le_degree v) 1

private lemma mem_union_stepNeighborFinset_one_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : Finset V} {x : V} :
    x ∈ D ∪ G.stepNeighborFinset 1 (D : Set V) ↔ G.edistToSet x (D : Set V) ≤ 1 := by
  rw [Finset.mem_union, mem_stepNeighborFinset]
  refine ⟨fun h ↦ h.elim (fun hx0 ↦ (edistToSet_eq_zero_iff.mpr hx0).trans_le zero_le) le_of_eq,
    fun hle ↦ ?_⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top ENat.one_ne_top hle)
  have hm1 : m ≤ 1 := Nat.cast_le.mp (hm.trans_le (by simpa using hle))
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
  · exact Or.inl (Finset.mem_coe.mp (edistToSet_eq_zero_iff.mp hm.symm))
  · exact Or.inr (by simpa using hm.symm)

private lemma union_stepNeighborFinset_one_mono [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D₁ D₂ : Finset V} (hsub : D₁ ⊆ D₂) :
    D₁ ∪ G.stepNeighborFinset 1 (D₁ : Set V) ⊆ D₂ ∪ G.stepNeighborFinset 1 (D₂ : Set V) :=
  fun _ hx ↦ mem_union_stepNeighborFinset_one_iff.mpr
    ((edistToSet_anti (Finset.coe_subset.mpr hsub)).trans
      (mem_union_stepNeighborFinset_one_iff.mp hx))

private lemma closedNeighborFinset_subset_union_stepNeighborFinset_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : Finset V} {v : V} (hv : v ∈ D) :
    G.closedNeighborFinset v ⊆ D ∪ G.stepNeighborFinset 1 (D : Set V) := by
  intro x hx
  rw [mem_union_stepNeighborFinset_one_iff]
  rcases (G.mem_closedNeighborFinset v x).mp hx with rfl | hadj
  · exact (edistToSet_eq_zero_iff.mpr hv).trans_le zero_le
  · exact (edistToSet_le_of_mem hv).trans_eq (edist_eq_one_iff_adj.mpr hadj.symm)

private lemma stageOne_step [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Finset V} {k₁ : ℕ} (hconn : (G.induce (D : Set V)).Connected)
    (hcard : D.card = 3 * k₁ + 1)
    (hcov : (k₁ + 1) * (G.minDegree + 1) ≤ (D ∪ G.stepNeighborFinset 1 (D : Set V)).card)
    {v : V} (hv : v ∈ G.stepNeighborSet 3 (D : Set V)) :
    ∃ D' : Finset V, D ⊆ D' ∧ (G.induce (D' : Set V)).Connected ∧ D'.card = 3 * (k₁ + 1) + 1 ∧
      (k₁ + 2) * (G.minDegree + 1) ≤ (D' ∪ G.stepNeighborFinset 1 (D' : Set V)).card := by
  obtain ⟨x₂, hx₂, hadj23⟩ := exists_adj_mem_stepNeighborSet hv
  obtain ⟨x₁, hx₁, hadj12⟩ := exists_adj_mem_stepNeighborSet hx₂
  obtain ⟨x₀, hx₀_zero, hadj01⟩ := exists_adj_mem_stepNeighborSet hx₁
  let D' : Finset V := insert v (insert x₂ (insert x₁ D))
  have hsub : D ⊆ D' :=
    (Finset.subset_insert x₁ D).trans
      ((Finset.subset_insert x₂ _).trans (Finset.subset_insert v _))
  have hconn1 := hconn.induce_insert_of_adj (by simpa using hx₀_zero) hadj01.symm
  have hconn2 := hconn1.induce_insert_of_adj (Set.mem_insert x₁ _) hadj12.symm
  have hconn3 : (G.induce (D' : Set V)).Connected := by
    have hcoe : (D' : Set V) = insert v (insert x₂ (insert x₁ (D : Set V))) := by simp [D']
    rw [hcoe]
    exact hconn2.induce_insert_of_adj (Set.mem_insert x₂ _) hadj23.symm
  have hed0 : ∀ y ∈ D, G.edistToSet y (D : Set V) = 0 := fun y hy ↦ edistToSet_eq_zero_iff.mpr hy
  have hed1 : G.edistToSet x₁ (D : Set V) = 1 := by simpa using mem_stepNeighborSet.mp hx₁
  have hed2 : G.edistToSet x₂ (D : Set V) = 2 := by simpa using mem_stepNeighborSet.mp hx₂
  have hed3 : G.edistToSet v (D : Set V) = 3 := by simpa using mem_stepNeighborSet.mp hv
  have hx₁_notMem : x₁ ∉ D := fun h ↦ absurd ((hed0 x₁ h).symm.trans hed1) (by decide)
  have hx₂_notMem : x₂ ∉ insert x₁ D := by
    rw [Finset.mem_insert, not_or]
    exact ⟨fun h ↦ absurd ((h ▸ hed2).symm.trans hed1) (by decide),
      fun h ↦ absurd ((hed0 x₂ h).symm.trans hed2) (by decide)⟩
  have hv_notMem : v ∉ insert x₂ (insert x₁ D) := by
    rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]
    exact ⟨fun h ↦ absurd ((h ▸ hed3).symm.trans hed2) (by decide),
      fun h ↦ absurd ((h ▸ hed3).symm.trans hed1) (by decide),
      fun h ↦ absurd ((hed0 v h).symm.trans hed3) (by decide)⟩
  have hcard' : D'.card = 3 * (k₁ + 1) + 1 := by
    dsimp only [D']
    rw [Finset.card_insert_of_notMem hv_notMem, Finset.card_insert_of_notMem hx₂_notMem,
      Finset.card_insert_of_notMem hx₁_notMem, hcard]
    omega
  have hdisj : Disjoint (G.closedNeighborFinset v) (D ∪ G.stepNeighborFinset 1 (D : Set V)) := by
    rw [← Finset.disjoint_coe, Finset.coe_union, coe_closedNeighborFinset, coe_stepNeighborFinset]
    exact disjoint_closedNeighborSet_of_mem_stepNeighborSet_three hv
  have hunion_sub : G.closedNeighborFinset v ∪ (D ∪ G.stepNeighborFinset 1 (D : Set V)) ⊆
      D' ∪ G.stepNeighborFinset 1 (D' : Set V) :=
    Finset.union_subset
      (closedNeighborFinset_subset_union_stepNeighborFinset_one (Finset.mem_insert_self v _))
      (union_stepNeighborFinset_one_mono hsub)
  have hcov' : (k₁ + 2) * (G.minDegree + 1) ≤
      (D' ∪ G.stepNeighborFinset 1 (D' : Set V)).card := by
    have hle := Finset.card_le_card hunion_sub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    calc (k₁ + 2) * (G.minDegree + 1)
        = (G.minDegree + 1) + (k₁ + 1) * (G.minDegree + 1) := by ring
      _ ≤ (G.closedNeighborFinset v).card +
            (D ∪ G.stepNeighborFinset 1 (D : Set V)).card :=
          Nat.add_le_add (minDegree_add_one_le_card_closedNeighborFinset v) hcov
      _ ≤ (D' ∪ G.stepNeighborFinset 1 (D' : Set V)).card := hle
  exact ⟨D', hsub, hconn3, hcard', hcov'⟩

private lemma stageOne_loop [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (rem : ℕ) :
    ∀ (D : Finset V) (k₁ : ℕ), Fintype.card V - D.card ≤ rem →
      (G.induce (D : Set V)).Connected → D.card = 3 * k₁ + 1 →
      (k₁ + 1) * (G.minDegree + 1) ≤ (D ∪ G.stepNeighborFinset 1 (D : Set V)).card →
      ∃ D_fin : Finset V, ∃ k₁' : ℕ, G.IsConnectedStepDominatingSet 2 (D_fin : Set V) ∧
        D_fin.card = 3 * k₁' + 1 ∧
        (k₁' + 1) * (G.minDegree + 1) ≤
          (D_fin ∪ G.stepNeighborFinset 1 (D_fin : Set V)).card := by
  induction rem with
  | zero =>
    intro D k₁ hrem hconn hcard hcov
    by_cases hemp : G.stepNeighborSet 3 (D : Set V) = ∅
    · have hne : (D : Set V).Nonempty := Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
      exact ⟨D, k₁, ⟨hconn,
        (hG.isStepDominatingSet_two_iff_stepNeighborSet_three_eq_empty hne).mpr hemp⟩, hcard, hcov⟩
    · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨D', _, _, hcard', _⟩ := stageOne_step hconn hcard hcov hv
      have := Finset.card_le_univ D'
      omega
  | succ rem ih =>
    intro D k₁ hrem hconn hcard hcov
    by_cases hemp : G.stepNeighborSet 3 (D : Set V) = ∅
    · have hne : (D : Set V).Nonempty := Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
      exact ⟨D, k₁, ⟨hconn,
        (hG.isStepDominatingSet_two_iff_stepNeighborSet_three_eq_empty hne).mpr hemp⟩, hcard, hcov⟩
    · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨D', _, hconn', hcard', hcov'⟩ := stageOne_step hconn hcard hcov hv
      have := Finset.card_le_univ D'
      exact ih D' (k₁ + 1) (by omega) hconn' hcard' hcov'

/-- **Stage 1 greedy $2$-step domination engine**: in any finite connected graph `G`, repeated
absorption of $3$-step chains starting from a singleton produces a connected $2$-step dominating
finset `D` and step count `k₁` such that `D.card = 3 * k₁ + 1` and
`(k₁ + 1) * (G.minDegree + 1) ≤ Fintype.card V - (G.stepNeighborFinset 2 (D : Set V)).card`. -/
theorem Connected.exists_stageOne_domination [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ D : Finset V, ∃ k₁ : ℕ, G.IsConnectedStepDominatingSet 2 (D : Set V) ∧
      D.card = 3 * k₁ + 1 ∧
      (k₁ + 1) * (G.minDegree + 1) ≤
        Fintype.card V - (G.stepNeighborFinset 2 (D : Set V)).card := by
  classical
  obtain ⟨u⟩ := hG.nonempty
  let D₀ : Finset V := {u}
  have hconn₀ : (G.induce (D₀ : Set V)).Connected :=
    Finset.coe_singleton u ▸ G.connected_induce_singleton u
  have hcov₀ : (0 + 1) * (G.minDegree + 1) ≤
      (D₀ ∪ G.stepNeighborFinset 1 (D₀ : Set V)).card := by
    have hsub : G.closedNeighborFinset u ⊆ D₀ ∪ G.stepNeighborFinset 1 (D₀ : Set V) :=
      closedNeighborFinset_subset_union_stepNeighborFinset_one (Finset.mem_singleton_self u)
    simpa using (minDegree_add_one_le_card_closedNeighborFinset (G := G) u).trans
      (Finset.card_le_card hsub)
  obtain ⟨D, k₁, hD, hcard, hcov⟩ :=
    stageOne_loop hG (Fintype.card V - D₀.card) D₀ 0 le_rfl hconn₀ (Finset.card_singleton u) hcov₀
  have hdisj01 : Disjoint D (G.stepNeighborFinset 1 (D : Set V)) := by
    rw [← Finset.disjoint_coe, coe_stepNeighborFinset]
    exact G.disjoint_self_stepNeighborSet_of_pos (by omega) (D : Set V)
  have hpart := hD.2.card_add_card_stepNeighborFinset_two
  rw [Finset.card_union_of_disjoint hdisj01] at hcov
  exact ⟨D, k₁, hD, hcard, hcov.trans_eq (by omega)⟩

/-- Integer form of the connected $2$-step dominating set size bound: every finite connected simple
graph `G` admits a connected $2$-step dominating finset `D` satisfying
`(D.card + 2) * (G.minDegree + 1) ≤ 3 * (Fintype.card V - |N^2(D)|)`. -/
theorem Connected.exists_isConnectedStepDominatingSet_two_mul_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ D : Finset V, G.IsConnectedStepDominatingSet 2 (D : Set V) ∧
      (D.card + 2) * (G.minDegree + 1) ≤
        3 * (Fintype.card V - (G.stepNeighborFinset 2 (D : Set V)).card) := by
  obtain ⟨D, k₁, hD, hcard, hle⟩ := Connected.exists_stageOne_domination hG
  refine ⟨D, hD, ?_⟩
  calc (D.card + 2) * (G.minDegree + 1)
      = 3 * ((k₁ + 1) * (G.minDegree + 1)) := by rw [hcard]; ring
    _ ≤ 3 * (Fintype.card V - (G.stepNeighborFinset 2 (D : Set V)).card) :=
        Nat.mul_le_mul_left 3 hle

/-- Real-valued connected $2$-step dominating set size bound: every finite connected simple graph
`G` admits a connected $2$-step dominating finset `D` of size at most
`3 * (|V| - |N^2(D)|) / (G.minDegree + 1) - 2`. -/
theorem Connected.exists_isConnectedStepDominatingSet_two_card_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ∃ D : Finset V, G.IsConnectedStepDominatingSet 2 (D : Set V) ∧
      (D.card : ℝ) ≤
        3 * ((Fintype.card V : ℝ) - ((G.stepNeighborFinset 2 (D : Set V)).card : ℝ)) /
          ((G.minDegree : ℝ) + 1) - 2 := by
  obtain ⟨D, hD, hmul⟩ := Connected.exists_isConnectedStepDominatingSet_two_mul_le hG
  refine ⟨D, hD, ?_⟩
  have hsub_le : (G.stepNeighborFinset 2 (D : Set V)).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  have hcast : ((D.card : ℝ) + 2) * ((G.minDegree : ℝ) + 1) ≤
      3 * ((Fintype.card V : ℝ) - ((G.stepNeighborFinset 2 (D : Set V)).card : ℝ)) := by
    have hreal : (((D.card + 2) * (G.minDegree + 1) : ℕ) : ℝ) ≤
        ((3 * (Fintype.card V - (G.stepNeighborFinset 2 (D : Set V)).card) : ℕ) : ℝ) := by
      exact_mod_cast hmul
    rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_sub hsub_le] at hreal
  have hpos : (0 : ℝ) < (G.minDegree : ℝ) + 1 := by positivity
  have hdiv := (le_div_iff₀ hpos).mpr hcast
  linarith

/-- Every finite connected simple graph `G` satisfies
`((G.connectedStepDominationNumber 2).toNat : ℝ) ≤ 3 * |V| / (G.minDegree + 1) - 2`. -/
theorem Connected.toNat_connectedStepDominationNumber_two_le [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    ((G.connectedStepDominationNumber 2).toNat : ℝ) ≤
      3 * (Fintype.card V : ℝ) / ((G.minDegree : ℝ) + 1) - 2 := by
  obtain ⟨D, hD, hcard⟩ := Connected.exists_isConnectedStepDominatingSet_two_card_le hG
  have hdom_le : ((G.connectedStepDominationNumber 2).toNat : ℝ) ≤ (D.card : ℝ) := by
    exact_mod_cast hD.toNat_connectedStepDominationNumber_le
  have hn2 : (0 : ℝ) ≤ ((G.stepNeighborFinset 2 (D : Set V)).card : ℝ) := Nat.cast_nonneg _
  have hfrac := div_le_div_of_nonneg_right (c := (G.minDegree : ℝ) + 1)
    (by linarith : 3 * ((Fintype.card V : ℝ) - ((G.stepNeighborFinset 2 (D : Set V)).card : ℝ)) ≤
      3 * (Fintype.card V : ℝ)) (by positivity)
  linarith

end StageOneGreedy

/-! ### 2. Minimum-Degree Upper Bounds on Graph Radius and Diameter -/

section RadiusAndDiameterBounds

variable {V : Type*}

/-- Every finite connected simple graph `G` satisfies
`(G.radius.toNat : ℝ) ≤ 3 * |V| / (2 * (G.minDegree + 1)) + 1`. -/
theorem Connected.toNat_radius_le_three_mul_card_div_two_minDegree_add_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.radius.toNat : ℝ) ≤
      3 * (Fintype.card V : ℝ) / (2 * ((G.minDegree : ℝ) + 1)) + 1 := by
  obtain ⟨D, hD, hcard⟩ := Connected.exists_isConnectedStepDominatingSet_two_card_le hG
  have hrad : (G.radius.toNat : ℝ) ≤ (D.card : ℝ) / 2 + 2 := by
    simpa using hD.cast_toNat_radius_le_card_div_two_add
  have hn2 : (0 : ℝ) ≤ ((G.stepNeighborFinset 2 (D : Set V)).card : ℝ) := Nat.cast_nonneg _
  have hfrac := div_le_div_of_nonneg_right (c := (G.minDegree : ℝ) + 1)
    (by linarith : 3 * ((Fintype.card V : ℝ) - ((G.stepNeighborFinset 2 (D : Set V)).card : ℝ)) ≤
      3 * (Fintype.card V : ℝ)) (by positivity)
  have hdiv2 : (3 * (Fintype.card V : ℝ) / ((G.minDegree : ℝ) + 1)) / 2 =
      3 * (Fintype.card V : ℝ) / (2 * ((G.minDegree : ℝ) + 1)) := by rw [div_div, mul_comm _ 2]
  linarith

/-- Every finite connected simple graph `G` satisfies
`(G.diam : ℝ) ≤ 3 * |V| / (G.minDegree + 1) + 1`. -/
theorem Connected.diam_le_three_mul_card_div_minDegree_add_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (G.diam : ℝ) ≤ 3 * (Fintype.card V : ℝ) / ((G.minDegree : ℝ) + 1) + 1 := by
  have hdiam : (G.diam : ℝ) ≤ ((G.connectedStepDominationNumber 2).toNat : ℝ) + 3 := by
    exact_mod_cast hG.diam_le_toNat_connectedStepDominationNumber_two_add_three
  have hdom := Connected.toNat_connectedStepDominationNumber_two_le hG
  linarith

end RadiusAndDiameterBounds

/-! ### 3. Stage 2 Greedy Refinement Engine ($\delta(G) \ge 2$) -/

section StageTwoRefinement

variable {V : Type*}

private lemma stageTwo_step [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D' : Finset V} (hD' : G.IsConnectedStepDominatingSet 2 (D' : Set V))
    {v : V} (hv_fin : v ∈ G.stepNeighborFinset 2 (D' : Set V))
    (hv_deg : G.minDegree ≤ (G.neighborFinset v ∩ G.stepNeighborFinset 2 (D' : Set V)).card + 1) :
    ∃ D'' : Finset V, D' ⊆ D'' ∧ G.IsConnectedStepDominatingSet 2 (D'' : Set V) ∧
      D''.card = D'.card + 2 ∧
      (G.stepNeighborFinset 2 (D'' : Set V)).card + G.minDegree ≤
        (G.stepNeighborFinset 2 (D' : Set V)).card := by
  have hv : v ∈ G.stepNeighborSet 2 (D' : Set V) := by
    simpa [mem_stepNeighborSet] using mem_stepNeighborFinset.mp hv_fin
  obtain ⟨x₁, hx₁, hadj12⟩ := exists_adj_mem_stepNeighborSet hv
  obtain ⟨x₀, hx₀_zero, hadj01⟩ := exists_adj_mem_stepNeighborSet hx₁
  let D'' : Finset V := insert v (insert x₁ D')
  have hsub : D' ⊆ D'' := (Finset.subset_insert x₁ D').trans (Finset.subset_insert v _)
  have hconn1 := hD'.1.induce_insert_of_adj (by simpa using hx₀_zero) hadj01.symm
  have hconn2 : (G.induce (D'' : Set V)).Connected := by
    have hcoe : (D'' : Set V) = insert v (insert x₁ (D' : Set V)) := by simp [D'']
    rw [hcoe]
    exact hconn1.induce_insert_of_adj (Set.mem_insert x₁ _) hadj12.symm
  have hed0 : ∀ y ∈ D', G.edistToSet y (D' : Set V) = 0 := fun y hy ↦ edistToSet_eq_zero_iff.mpr hy
  have hed1 : G.edistToSet x₁ (D' : Set V) = 1 := by simpa using mem_stepNeighborSet.mp hx₁
  have hed2 : G.edistToSet v (D' : Set V) = 2 := by simpa using mem_stepNeighborSet.mp hv
  have hx₁_notMem : x₁ ∉ D' := fun h ↦ absurd ((hed0 x₁ h).symm.trans hed1) (by decide)
  have hv_notMem : v ∉ insert x₁ D' := by
    rw [Finset.mem_insert, not_or]
    exact ⟨fun h ↦ absurd ((h ▸ hed2).symm.trans hed1) (by decide),
      fun h ↦ absurd ((hed0 v h).symm.trans hed2) (by decide)⟩
  have hcard : D''.card = D'.card + 2 := by
    dsimp only [D'']
    rw [Finset.card_insert_of_notMem hv_notMem, Finset.card_insert_of_notMem hx₁_notMem]
  let R : Finset V := insert v (G.neighborFinset v ∩ G.stepNeighborFinset 2 (D' : Set V))
  have hv_not_R : v ∉ G.neighborFinset v ∩ G.stepNeighborFinset 2 (D' : Set V) := fun h ↦
    G.notMem_neighborFinset_self v (Finset.mem_inter.mp h).1
  have hR_card : G.minDegree ≤ R.card := by
    dsimp only [R]; rw [Finset.card_insert_of_notMem hv_not_R]; exact hv_deg
  have hN2_sub : G.stepNeighborFinset 2 (D'' : Set V) ⊆ G.stepNeighborFinset 2 (D' : Set V) :=
    fun y hy ↦ mem_stepNeighborFinset.mpr <| le_antisymm (hD'.2 y) <|
      (mem_stepNeighborFinset.mp hy).symm.trans_le (edistToSet_anti (Finset.coe_subset.mpr hsub))
  have hdisj : Disjoint (G.stepNeighborFinset 2 (D'' : Set V)) R := by
    refine Finset.disjoint_right.mpr fun z hz hz2 ↦ ?_
    have hz_ed2 : G.edistToSet z (D'' : Set V) = 2 := by simpa using mem_stepNeighborFinset.mp hz2
    have hv_in : v ∈ (D'' : Set V) := Finset.mem_insert_self v _
    rcases Finset.mem_insert.mp hz with rfl | hz_inter
    · exact absurd ((edistToSet_eq_zero_iff.mpr hv_in).symm.trans hz_ed2) (by decide)
    · have hadj : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_inter.mp hz_inter).1
      have hle1 : G.edistToSet z (D'' : Set V) ≤ 1 :=
        (edistToSet_le_of_mem hv_in).trans_eq (edist_eq_one_iff_adj.mpr hadj.symm)
      exact absurd (hz_ed2 ▸ hle1) (by decide)
  have hR_sub : R ⊆ G.stepNeighborFinset 2 (D' : Set V) :=
    Finset.insert_subset hv_fin Finset.inter_subset_right
  have hdrop : (G.stepNeighborFinset 2 (D'' : Set V)).card + G.minDegree ≤
      (G.stepNeighborFinset 2 (D' : Set V)).card := by
    have hunion_le := Finset.card_le_card (Finset.union_subset hN2_sub hR_sub)
    rw [Finset.card_union_of_disjoint hdisj] at hunion_le
    exact (Nat.add_le_add_left hR_card _).trans hunion_le
  exact ⟨D'', hsub, ⟨hconn2, hD'.2.mono (Finset.coe_subset.mpr hsub)⟩, hcard, hdrop⟩

private lemma stageTwo_loop [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : Finset V} (hδ : 2 ≤ G.minDegree) (rem : ℕ) :
    ∀ (D' : Finset V) (k₂ : ℕ), (G.stepNeighborFinset 2 (D' : Set V)).card ≤ rem → D ⊆ D' →
      G.IsConnectedStepDominatingSet 2 (D' : Set V) → D'.card = D.card + 2 * k₂ →
      (G.stepNeighborFinset 2 (D' : Set V)).card + k₂ * G.minDegree ≤
        (G.stepNeighborFinset 2 (D : Set V)).card →
      ∃ D_fin : Finset V, ∃ k₂' : ℕ, D ⊆ D_fin ∧
        G.IsConnectedStepDominatingSet 2 (D_fin : Set V) ∧
        (∀ v ∈ G.stepNeighborFinset 2 (D_fin : Set V),
          (G.neighborFinset v ∩ G.stepNeighborFinset 2 (D_fin : Set V)).card + 2 ≤
            G.minDegree) ∧
        D_fin.card = D.card + 2 * k₂' ∧
        k₂' * G.minDegree ≤ (G.stepNeighborFinset 2 (D : Set V)).card := by
  induction rem with
  | zero =>
    intro D' k₂ hrem hsub hD' hcard hinv
    have hemp : G.stepNeighborFinset 2 (D' : Set V) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hrem)
    exact ⟨D', k₂, hsub, hD', fun v hv ↦ absurd (hemp ▸ hv) (Finset.notMem_empty v),
      hcard, by omega⟩
  | succ rem ih =>
    intro D' k₂ hrem hsub hD' hcard hinv
    by_cases hgood : ∀ v ∈ G.stepNeighborFinset 2 (D' : Set V),
        (G.neighborFinset v ∩ G.stepNeighborFinset 2 (D' : Set V)).card + 2 ≤ G.minDegree
    · exact ⟨D', k₂, hsub, hD', hgood, hcard, by omega⟩
    · push Not at hgood
      obtain ⟨v, hv_fin, hv_lt⟩ := hgood
      obtain ⟨D'', hsub'', hD'', hcard'', hdrop⟩ := stageTwo_step hD' hv_fin (by omega)
      have hinv'' : (G.stepNeighborFinset 2 (D'' : Set V)).card + (k₂ + 1) * G.minDegree ≤
          (G.stepNeighborFinset 2 (D : Set V)).card := by
        calc (G.stepNeighborFinset 2 (D'' : Set V)).card + (k₂ + 1) * G.minDegree
            = (G.stepNeighborFinset 2 (D'' : Set V)).card + G.minDegree + k₂ * G.minDegree := by
              ring
          _ ≤ (G.stepNeighborFinset 2 (D' : Set V)).card + k₂ * G.minDegree :=
              Nat.add_le_add_right hdrop _
          _ ≤ (G.stepNeighborFinset 2 (D : Set V)).card := hinv
      exact ih D'' (k₂ + 1) (by omega) (hsub.trans hsub'') hD'' (by omega) hinv''

/-- **Stage 2 greedy refinement**: given a connected $2$-step dominating finset `D` in a finite
simple graph `G` with `2 ≤ G.minDegree`, there exist a superset `D' ⊇ D` and step count `k₂` such
that `D'` is a connected $2$-step dominating finset, every vertex `v ∈ N^2(D')` has at most
`G.minDegree - 2` neighbors in `N^2(D')`, `D'.card = D.card + 2 * k₂`, and
`k₂ * G.minDegree ≤ |N^2(D)|`. -/
theorem Connected.exists_stageTwo_refinement [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V}
    (hD : G.IsConnectedStepDominatingSet 2 (D : Set V)) (hδ : 2 ≤ G.minDegree) :
    ∃ D' : Finset V, ∃ k₂ : ℕ, D ⊆ D' ∧ G.IsConnectedStepDominatingSet 2 (D' : Set V) ∧
      (∀ v ∈ G.stepNeighborFinset 2 (D' : Set V),
        (G.neighborFinset v ∩ G.stepNeighborFinset 2 (D' : Set V)).card + 2 ≤ G.minDegree) ∧
      D'.card = D.card + 2 * k₂ ∧
      k₂ * G.minDegree ≤ (G.stepNeighborFinset 2 (D : Set V)).card :=
  stageTwo_loop hδ (G.stepNeighborFinset 2 (D : Set V)).card D 0 le_rfl Finset.Subset.rfl hD
    (by simp) (by simp)

/-- For any $2$-step dominating finset `D` and vertex `v ∈ N^2(D)`, every neighbor of `v` lies
exclusively in `N^1(D)` or `N^2(D)`, partitioning `G.degree v`. -/
theorem IsStepDominatingSet.card_inter_stepNeighborFinset_one_add_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V}
    (hD : G.IsStepDominatingSet 2 (D : Set V)) {v : V}
    (hv : v ∈ G.stepNeighborFinset 2 (D : Set V)) :
    (G.neighborFinset v ∩ G.stepNeighborFinset 1 (D : Set V)).card +
      (G.neighborFinset v ∩ G.stepNeighborFinset 2 (D : Set V)).card = G.degree v := by
  have hv_set : v ∈ G.stepNeighborSet 2 (D : Set V) := by
    simpa [mem_stepNeighborSet] using mem_stepNeighborFinset.mp hv
  have hdisj : Disjoint
      (G.neighborFinset v ∩ G.stepNeighborFinset 1 (D : Set V))
      (G.neighborFinset v ∩ G.stepNeighborFinset 2 (D : Set V)) :=
    (G.disjoint_stepNeighborFinset (by omega : 1 ≠ 2) (D : Set V)).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hunion :
      (G.neighborFinset v ∩ G.stepNeighborFinset 1 (D : Set V)) ∪
        (G.neighborFinset v ∩ G.stepNeighborFinset 2 (D : Set V)) = G.neighborFinset v := by
    ext w
    simp only [Finset.mem_union, Finset.mem_inter, mem_neighborFinset]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hadj ↦ ?_⟩
    rcases adj_mem_stepNeighborSet_succ hv_set hadj with (hw1 | hw2) | hw3
    · exact Or.inl ⟨hadj, by simpa using mem_stepNeighborSet.mp hw1⟩
    · exact Or.inr ⟨hadj, by simpa using mem_stepNeighborSet.mp hw2⟩
    · exact absurd ((mem_stepNeighborSet.mp hw3) ▸ hD w) (by decide)
  rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree v]

/-- **Combined Stage 1 and Stage 2 connected $2$-step domination bound**: every finite connected
simple graph `G` with `2 ≤ G.minDegree` admits a connected $2$-step dominating finset `D'` such
that every `v ∈ N^2(D')` satisfies `|N(v) ∩ N^2(D')| + 2 ≤ G.minDegree`,
`(D'.card + 2) * (G.minDegree + 1) ≤ 3 * |V|`, and
`(D'.card : ℝ) ≤ 3 * |V| / (G.minDegree + 1) - 2`. -/
theorem Connected.exists_isConnectedStepDominatingSet_two_degree_bound_card_le
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hδ : 2 ≤ G.minDegree) :
    ∃ D' : Finset V, G.IsConnectedStepDominatingSet 2 (D' : Set V) ∧
      (∀ v ∈ G.stepNeighborFinset 2 (D' : Set V),
        (G.neighborFinset v ∩ G.stepNeighborFinset 2 (D' : Set V)).card + 2 ≤ G.minDegree) ∧
      (D'.card + 2) * (G.minDegree + 1) ≤ 3 * Fintype.card V ∧
      (D'.card : ℝ) ≤ 3 * (Fintype.card V : ℝ) / ((G.minDegree : ℝ) + 1) - 2 := by
  obtain ⟨D, hD, hmul1⟩ := Connected.exists_isConnectedStepDominatingSet_two_mul_le hG
  obtain ⟨D', k₂, _, hD', hdeg, hcard', hk₂⟩ := Connected.exists_stageTwo_refinement hD hδ
  have hm_le : (G.stepNeighborFinset 2 (D : Set V)).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  have h2k : 2 * k₂ * (G.minDegree + 1) ≤
      3 * (G.stepNeighborFinset 2 (D : Set V)).card := by
    calc 2 * k₂ * (G.minDegree + 1)
        = k₂ * (2 * G.minDegree + 2) := by ring
      _ ≤ k₂ * (3 * G.minDegree) := Nat.mul_le_mul_left k₂ (by omega)
      _ = 3 * (k₂ * G.minDegree) := by ring
      _ ≤ 3 * (G.stepNeighborFinset 2 (D : Set V)).card := Nat.mul_le_mul_left 3 hk₂
  have hmul : (D'.card + 2) * (G.minDegree + 1) ≤ 3 * Fintype.card V := by
    calc (D'.card + 2) * (G.minDegree + 1)
        = (D.card + 2) * (G.minDegree + 1) + 2 * k₂ * (G.minDegree + 1) := by
          rw [hcard']; ring
      _ ≤ 3 * (Fintype.card V - (G.stepNeighborFinset 2 (D : Set V)).card) +
            3 * (G.stepNeighborFinset 2 (D : Set V)).card := Nat.add_le_add hmul1 h2k
      _ = 3 * Fintype.card V := by omega
  have hpos : (0 : ℝ) < (G.minDegree : ℝ) + 1 := by positivity
  have hcast : ((D'.card : ℝ) + 2) * ((G.minDegree : ℝ) + 1) ≤ 3 * (Fintype.card V : ℝ) := by
    exact_mod_cast hmul
  have hdiv := (le_div_iff₀ hpos).mpr hcast
  exact ⟨D', hD', hdeg, hmul, by linarith⟩

/-- `[DecidableEq V]`-free corollary of
`Connected.exists_isConnectedStepDominatingSet_two_degree_bound_card_le`: every vertex in
`N^2(D')` has at least two neighbors in `N^1(D')`, alongside the integer and real size bounds. -/
theorem Connected.exists_isConnectedStepDominatingSet_two_ncard_inter_ge_two_card_le
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hδ : 2 ≤ G.minDegree) :
    ∃ D' : Finset V, G.IsConnectedStepDominatingSet 2 (D' : Set V) ∧
      (∀ v ∈ G.stepNeighborSet 2 (D' : Set V),
        2 ≤ (G.neighborSet v ∩ G.stepNeighborSet 1 (D' : Set V)).ncard) ∧
      (D'.card + 2) * (G.minDegree + 1) ≤ 3 * Fintype.card V ∧
      (D'.card : ℝ) ≤ 3 * (Fintype.card V : ℝ) / ((G.minDegree : ℝ) + 1) - 2 := by
  classical
  obtain ⟨D', hD', hdeg, hmul, hreal⟩ :=
    Connected.exists_isConnectedStepDominatingSet_two_degree_bound_card_le hG hδ
  refine ⟨D', hD', fun v hv ↦ ?_, hmul, hreal⟩
  have hv_fin : v ∈ G.stepNeighborFinset 2 (D' : Set V) := by
    simpa using mem_stepNeighborSet.mp hv
  have hpart := IsStepDominatingSet.card_inter_stepNeighborFinset_one_add_two hD'.2 hv_fin
  have hv2 := hdeg v hv_fin
  have hmindeg : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
  have heq : G.neighborSet v ∩ G.stepNeighborSet 1 (D' : Set V) =
      ((G.neighborFinset v ∩ G.stepNeighborFinset 1 (D' : Set V) : Finset V) : Set V) := by simp
  rw [heq, Set.ncard_coe_finset]
  omega

end StageTwoRefinement

/-! ### 4. Intended-Domain Benchmarks -/

section Benchmarks

/-- Connectivity of the $6$-cycle `cycleGraph 6`. -/
theorem connected_cycleGraph_six : (cycleGraph 6).Connected := by
  have h (v : Fin 6) : (cycleGraph 6).Adj v (v + 1) := TauCeti.cycleGraph_adj_add_one (by omega) v
  have hreach : ∀ u : Fin 6, (cycleGraph 6).Reachable 0 u := fun u ↦ by
    fin_cases u
    · exact Reachable.refl 0
    · exact (h 0).reachable
    · exact (h 0).reachable.trans (h 1).reachable
    · exact ((h 0).reachable.trans (h 1).reachable).trans (h 2).reachable
    · exact (h 5).symm.reachable.trans (h 4).symm.reachable
    · exact (h 5).symm.reachable
  exact (connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨0⟩⟩

/-- Intended-domain minimum-degree check: `(cycleGraph 6).minDegree = 2`. -/
theorem minDegree_cycleGraph_six : (cycleGraph 6).minDegree = 2 := by decide

private lemma three_le_edist_add_three_cycleGraph_six (u : Fin 6) :
    (3 : ℕ∞) ≤ (cycleGraph 6).edist u (u + 3) := by
  have hwalk : ∀ {a b : Fin 6} (p : (cycleGraph 6).Walk a b), p.length ≤ 2 → b ≠ a + 3 := by
    intro a b p hlen
    cases p with
    | nil => revert a; decide
    | @cons _ w _ hw q =>
      cases q with
      | nil => revert a b hw; decide
      | @cons _ x _ hx r =>
        cases r with
        | nil =>
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hw with rfl | h1
          · revert a b hx; decide
          · revert a b w h1 hx; decide
        | cons _ _ => simp [Walk.length_cons] at hlen
  have hnot2 : ¬ (cycleGraph 6).edist u (u + 3) ≤ 2 := fun hle2 ↦ by
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by decide) hle2)
    exact hwalk p (Nat.cast_le.mp (hp ▸ hle2)) rfl
  exact Order.add_one_le_of_lt (lt_of_not_ge hnot2)

/-- Exact connected $2$-step domination number of `cycleGraph 6`:
$\gamma_{\mathrm{c}}^2(C_6) = 2$. -/
theorem connectedStepDominationNumber_two_cycleGraph_six :
    (cycleGraph 6).connectedStepDominationNumber 2 = 2 := by
  refine le_antisymm ?_ ?_
  · let D : Finset (Fin 6) := {0, 1}
    have h01 : (cycleGraph 6).Adj (0 : Fin 6) 1 := TauCeti.cycleGraph_adj_add_one (by omega) 0
    have hconn : ((cycleGraph 6).induce (D : Set (Fin 6))).Connected := by
      have heq : (D : Set (Fin 6)) = insert (1 : Fin 6) ({0} : Set (Fin 6)) := by
        ext x; simp [D, or_comm]
      rw [heq]
      exact ((cycleGraph 6).connected_induce_singleton 0).induce_insert_of_adj
        (Set.mem_singleton 0) h01
    have h0 : (0 : Fin 6) ∈ (D : Set (Fin 6)) := by simp [D]
    have h1 : (1 : Fin 6) ∈ (D : Set (Fin 6)) := by simp [D]
    have h21 : (cycleGraph 6).Adj 2 1 := by decide
    have h50 : (cycleGraph 6).Adj 5 0 := by decide
    have hdom : (cycleGraph 6).IsStepDominatingSet 2 (D : Set (Fin 6)) := fun u ↦ by
      fin_cases u
      · exact (edistToSet_le_of_mem h0).trans (by simp)
      · exact (edistToSet_le_of_mem h1).trans (by simp)
      · exact (edistToSet_le_of_mem h1).trans ((edist_le h21.toWalk).trans (by simp))
      · exact (edistToSet_le_of_mem h1).trans
          ((edist_le (Walk.cons (by decide) h21.toWalk)).trans (by simp))
      · exact (edistToSet_le_of_mem h0).trans
          ((edist_le (Walk.cons (by decide) h50.toWalk)).trans (by simp))
      · exact (edistToSet_le_of_mem h0).trans ((edist_le h50.toWalk).trans (by simp))
    exact (IsConnectedStepDominatingSet.connectedStepDominationNumber_le_card ⟨hconn, hdom⟩)
      |>.trans_eq (by decide)
  · obtain ⟨D, hD, _, henat⟩ :=
      connected_cycleGraph_six.exists_isConnectedStepDominatingSet_card_eq 2
    rw [← henat]
    have hne1 : D.card ≠ 1 := fun hc1 ↦ by
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
      have hle2 : (cycleGraph 6).edist v (v + 3) ≤ 2 := by simpa [edist_comm] using hD.2 (v + 3)
      exact absurd ((three_le_edist_add_three_cycleGraph_six v).trans hle2) (by decide)
    have h1 : 1 ≤ D.card := hD.one_le_card
    exact_mod_cast (by omega : 2 ≤ D.card)

/-- Exact radius of `cycleGraph 6`: `((cycleGraph 6).radius).toNat = 3`. -/
theorem toNat_radius_cycleGraph_six : (cycleGraph 6).radius.toNat = 3 := by
  refine le_antisymm (by simpa using connected_cycleGraph_six.toNat_radius_le_card_div_two) ?_
  have h3le : (3 : ℕ∞) ≤ (cycleGraph 6).radius :=
    le_iInf fun u ↦ (three_le_edist_add_three_cycleGraph_six u).trans edist_le_eccent
  have hrad_ne_top : (cycleGraph 6).radius ≠ ⊤ :=
    (cycleGraph 6).radius_ne_top_iff.mpr connected_cycleGraph_six
  simpa using ENat.toNat_le_toNat h3le hrad_ne_top

/-- Concrete intended-domain verification on `cycleGraph 6` ($n = 6$, $\delta = 2$,
$\gamma_{\mathrm{c}}^2 = 2$, $\mathrm{rad} = 3$): instantiates both the $\gamma_{\mathrm{c}}^2$
and radius bounds together with the combined Stage 1 + Stage 2 refinement theorem. -/
theorem cycleGraph_six_twoStepDomination_and_radius_bounds :
    (((cycleGraph 6).connectedStepDominationNumber 2).toNat : ℝ) ≤
        3 * (Fintype.card (Fin 6) : ℝ) / (((cycleGraph 6).minDegree : ℝ) + 1) - 2 ∧
      ((cycleGraph 6).radius.toNat : ℝ) ≤
        3 * (Fintype.card (Fin 6) : ℝ) / (2 * (((cycleGraph 6).minDegree : ℝ) + 1)) + 1 ∧
      ((cycleGraph 6).diam : ℝ) ≤
        3 * (Fintype.card (Fin 6) : ℝ) / (((cycleGraph 6).minDegree : ℝ) + 1) + 1 ∧
      ∃ D' : Finset (Fin 6),
        (cycleGraph 6).IsConnectedStepDominatingSet 2 (D' : Set (Fin 6)) ∧
        (∀ v ∈ (cycleGraph 6).stepNeighborFinset 2 (D' : Set (Fin 6)),
          ((cycleGraph 6).neighborFinset v ∩
            (cycleGraph 6).stepNeighborFinset 2 (D' : Set (Fin 6))).card + 2 ≤
              (cycleGraph 6).minDegree) ∧
        (D'.card : ℝ) ≤ 4 := by
  have hδ : 2 ≤ (cycleGraph 6).minDegree := by rw [minDegree_cycleGraph_six]
  obtain ⟨D', hD', hdeg, _, hreal⟩ :=
    Connected.exists_isConnectedStepDominatingSet_two_degree_bound_card_le
      connected_cycleGraph_six hδ
  have hcard4 : (D'.card : ℝ) ≤ 4 := by
    rw [Fintype.card_fin, minDegree_cycleGraph_six] at hreal
    norm_num at hreal
    exact_mod_cast hreal
  exact ⟨Connected.toNat_connectedStepDominationNumber_two_le connected_cycleGraph_six,
    Connected.toNat_radius_le_three_mul_card_div_two_minDegree_add_one connected_cycleGraph_six,
    Connected.diam_le_three_mul_card_div_minDegree_add_one connected_cycleGraph_six,
    ⟨D', hD', hdeg, hcard4⟩⟩

/-- Minimum degree of `pathGraph 4`: `(pathGraph 4).minDegree = 1`. -/
theorem minDegree_pathGraph_four : (pathGraph 4).minDegree = 1 := by decide

/-- Concrete benchmark on `pathGraph 4` ($n = 4$, $\delta = 1$, $\gamma_{\mathrm{c}}^2 = 1$,
$\mathrm{rad} = 2$): verifies both `toNat_connectedStepDominationNumber_two_le` (`1 ≤ 4`) and
`toNat_radius_le_three_mul_card_div_two_minDegree_add_one` (`2 ≤ 4`). -/
theorem pathGraph_four_twoStepDomination_and_radius_bounds :
    ((pathGraph 4).connectedStepDominationNumber 2).toNat = 1 ∧
      (pathGraph 4).radius.toNat = 2 ∧
      (((pathGraph 4).connectedStepDominationNumber 2).toNat : ℝ) ≤
        3 * (Fintype.card (Fin 4) : ℝ) / (((pathGraph 4).minDegree : ℝ) + 1) - 2 ∧
      ((pathGraph 4).radius.toNat : ℝ) ≤
        3 * (Fintype.card (Fin 4) : ℝ) / (2 * (((pathGraph 4).minDegree : ℝ) + 1)) + 1 := by
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hdom : ((pathGraph 4).connectedStepDominationNumber 2).toNat = 1 := by
    rw [connectedStepDominationNumber_two_pathGraph_four]; rfl
  have hrad : (pathGraph 4).radius.toNat = 2 := by
    simpa using toNat_radius_pathGraph_four_eq_card_div_two
  exact ⟨hdom, hrad, Connected.toNat_connectedStepDominationNumber_two_le hconn,
    Connected.toNat_radius_le_three_mul_card_div_two_minDegree_add_one hconn⟩

end Benchmarks

end Papers.arxiv_1010_2296
