module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Wun-Tat Chan, Francis Y. L. Chin,
   Xin Han, Ka-Cheong Lam, Hing-Fung Ting, Yong Zhang, "Deterministic Online Call Control in
   Cellular Networks and Triangle-Free Cellular Networks", arXiv:1009.2322,
   https://arxiv.org/abs/1009.2322. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2322.CACOOptimality
public import Papers.arxiv_1009_2322.CACO2

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Section 3 (Part 2): 5/3 Lower Bound in Triangle-Free Cellular Networks and Non-Vacuity Witnesses

Formalization of Theorem 8 of *Deterministic Online Call Control in Cellular Networks and
Triangle-Free Cellular Networks* (`arXiv:1009.2322`, `main.tex:860-895`, Figure 4): every
deterministic online call control algorithm in triangle-free cellular networks has competitive
ratio at least `5/3`.

We prove both:
- the single-star lower bound on the 4-cell triangle-free configuration of Figure 4 (`starCells`),
  for every bandwidth `ω ≥ 1` and every deterministic online algorithm `A`; and
- the asymptotic competitive ratio lower bound `5 / 3 ≤ R_A^∞` on the infinite disjoint union of
  copies of that 4-cell star (`infStarCells`), which is an induced triangle-free subgraph of
  `triGrid`.

Finally, we provide concrete non-vacuity witnesses demonstrating that all headline results
(Theorems 6, 7, 8, Section 2 optimality, and the four `NeighborConfig` classes) are inhabited on
non-degenerate cellular networks and request sequences.

## Main definitions

- `starCells`, `infStarCells`: the single 4-cell star (Figure 4) and its infinite disjoint union
  inside `triGrid`.
- `starSeq1`, `starSeq2`, `infStarSeq1`, `infStarSeq2`: the two-phase adversarial request
  sequences (`main.tex:880-891`).

## Main results

- `starCells_cliqueFree_three`, `infStarCells_cliqueFree_three`: both induced cellular networks
  are triangle-free.
- `triangleFree_lower_bound_single`: single-star `5/3` lower bound (`main.tex:864-895`).
- `triangleFree_asymptoticCompetitiveRatio_ge`: asymptotic `5/3` lower bound (`main.tex:864-895`).
- `exists_triangleFree_cellular_asymptoticCompetitiveRatio_ge`: existential Theorem 8 statement
  matching `main.tex:864-866`.
- `caco_nonvacuity_witness`, `caco2_and_lowerBound_nonvacuity_witness`,
  `neighborConfig_nondegenerate_witness`: unconditional non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_1009_2322

open scoped BigOperators ENNReal

section TriangleFreeLowerBound

/-- Single 4-cell star configuration of Figure 4 (`main.tex:872-878`): one center cell `C`
(`gadgetCenter 0`) together with three pairwise non-adjacent neighbors `C₁, C₂, C₃`
(`gadgetLeaf 0 j`, `j : Fin 3`). -/
def starCells : Set (ℤ × ℤ) :=
  {v | v = gadgetCenter 0 ∨ ∃ j : Fin 3, v = gadgetLeaf 0 j}

/-- Center cell `C` of `starCells`. -/
def starCenter : starCells :=
  ⟨gadgetCenter 0, Or.inl rfl⟩

/-- Leaf cell `C_{j+1}` of `starCells`. -/
def starLeaf (j : Fin 3) : starCells :=
  ⟨gadgetLeaf 0 j, Or.inr ⟨j, rfl⟩⟩

/-- The induced cellular network on `starCells` is triangle-free. -/
theorem starCells_cliqueFree_three : (triGrid.induce starCells).CliqueFree 3 := by
  intro t ht
  rcases Finset.card_eq_three.mp ht.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hadj_ab : triGrid.Adj a.1 b.1 :=
    ht.isClique (by simp) (by simp) hab
  have hadj_ac : triGrid.Adj a.1 c.1 :=
    ht.isClique (by simp) (by simp) hac
  have hadj_bc : triGrid.Adj b.1 c.1 :=
    ht.isClique (by simp) (by simp) hbc
  rcases a.2 with ha | ⟨ja, ha⟩ <;> rcases b.2 with hb | ⟨jb, hb⟩ <;>
    rcases c.2 with hc | ⟨jc, hc⟩
  · rw [ha, hb] at hadj_ab; exact gadgetCenter_not_adj hadj_ab
  · rw [ha, hb] at hadj_ab; exact gadgetCenter_not_adj hadj_ab
  · rw [ha, hc] at hadj_ac; exact gadgetCenter_not_adj hadj_ac
  · rw [hb, hc] at hadj_bc; exact gadgetLeaf_not_adj 0 0 jb jc hadj_bc
  · rw [hb, hc] at hadj_bc; exact gadgetCenter_not_adj hadj_bc
  · rw [ha, hc] at hadj_ac; exact gadgetLeaf_not_adj 0 0 ja jc hadj_ac
  · rw [ha, hb] at hadj_ab; exact gadgetLeaf_not_adj 0 0 ja jb hadj_ab
  · rw [ha, hb] at hadj_ab; exact gadgetLeaf_not_adj 0 0 ja jb hadj_ab

/-- Infinite triangle-free cellular network formed by pairwise non-adjacent copies of the 4-cell
star configuration (`m : ℕ`). -/
def infStarCells : Set (ℤ × ℤ) :=
  {v | (∃ m : ℕ, v = gadgetCenter m) ∨ ∃ m : ℕ, ∃ j : Fin 3, v = gadgetLeaf m j}

/-- Center cell `C^{(m)}` of copy `m` inside `infStarCells`. -/
def infStarCenter (m : ℕ) : infStarCells :=
  ⟨gadgetCenter m, Or.inl ⟨m, rfl⟩⟩

/-- Leaf cell `C_{j+1}^{(m)}` of copy `m` inside `infStarCells`. -/
def infStarLeaf (m : ℕ) (j : Fin 3) : infStarCells :=
  ⟨gadgetLeaf m j, Or.inr ⟨m, j, rfl⟩⟩

/-- The induced cellular network on `infStarCells` is triangle-free (in fact bipartite). -/
theorem infStarCells_cliqueFree_three : (triGrid.induce infStarCells).CliqueFree 3 := by
  intro t ht
  rcases Finset.card_eq_three.mp ht.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hadj_ab : triGrid.Adj a.1 b.1 :=
    ht.isClique (by simp) (by simp) hab
  have hadj_ac : triGrid.Adj a.1 c.1 :=
    ht.isClique (by simp) (by simp) hac
  have hadj_bc : triGrid.Adj b.1 c.1 :=
    ht.isClique (by simp) (by simp) hbc
  rcases a.2 with ⟨ma, ha⟩ | ⟨ma, ja, ha⟩ <;>
    rcases b.2 with ⟨mb, hb⟩ | ⟨mb, jb, hb⟩ <;>
    rcases c.2 with ⟨mc, hc⟩ | ⟨mc, jc, hc⟩
  · rw [ha, hb] at hadj_ab; exact gadgetCenter_not_adj hadj_ab
  · rw [ha, hb] at hadj_ab; exact gadgetCenter_not_adj hadj_ab
  · rw [ha, hc] at hadj_ac; exact gadgetCenter_not_adj hadj_ac
  · rw [hb, hc] at hadj_bc; exact gadgetLeaf_not_adj mb mc jb jc hadj_bc
  · rw [hb, hc] at hadj_bc; exact gadgetCenter_not_adj hadj_bc
  · rw [ha, hc] at hadj_ac; exact gadgetLeaf_not_adj ma mc ja jc hadj_ac
  · rw [ha, hb] at hadj_ab; exact gadgetLeaf_not_adj ma mb ja jb hadj_ab
  · rw [ha, hb] at hadj_ab; exact gadgetLeaf_not_adj ma mb ja jb hadj_ab

/-- Phase-1 request sequence on `starCells`: `ω` requests at the center cell `C`
(`main.tex:880-881`). -/
def starSeq1 (ω : ℕ) : List starCells :=
  List.replicate ω starCenter

/-- Phase-2 suffix on `starCells`: `ω` requests at each of `C₁, C₂, C₃` (`main.tex:886-887`). -/
def starSeq2Suffix (ω : ℕ) : List starCells :=
  List.replicate ω (starLeaf 0) ++ List.replicate ω (starLeaf 1) ++ List.replicate ω (starLeaf 2)

/-- Combined Phase-1 + Phase-2 request sequence on `starCells`. -/
def starSeq2 (ω : ℕ) : List starCells :=
  starSeq1 ω ++ starSeq2Suffix ω

/-- Exact optimal offline count on `starSeq1 ω`: `optCount = ω`. -/
theorem optCount_starSeq1 (ω : ℕ) :
    optCount (triGrid.induce starCells) ω (starSeq1 ω) = ω := by
  have hle : optCount (triGrid.induce starCells) ω (starSeq1 ω) ≤ ω := by
    simpa [starSeq1] using optCount_le_length (triGrid.induce starCells) ω (starSeq1 ω)
  have hge : ω ≤ optCount (triGrid.induce starCells) ω (starSeq1 ω) := by
    let cells : List starCells := [starCenter]
    have hnd : cells.Nodup := List.nodup_singleton starCenter
    have hind : ∀ u ∈ cells, ∀ v ∈ cells, ¬ (triGrid.induce starCells).Adj u v := by
      intro u hu v hv
      simp only [cells, List.mem_singleton] at hu hv
      subst hu; subst hv
      exact (triGrid.induce starCells).loopless.irrefl starCenter
    rcases exists_valid_on_indep_cells (triGrid.induce starCells) ω cells hnd hind with
      ⟨f, hf, hacc⟩
    have hseq : cells.flatMap (fun v ↦ List.replicate ω v) = starSeq1 ω := by
      simp [cells, starSeq1]
    have hacc' : acceptedCount f = ω := by simpa [cells] using hacc
    have hle_opt := acceptedCount_le_optCount hf
    rw [hacc', hseq] at hle_opt
    exact hle_opt
  omega

/-- Lower bound on optimal offline count on `starSeq2 ω`: `3 * ω ≤ optCount`. -/
theorem le_optCount_starSeq2 (ω : ℕ) :
    3 * ω ≤ optCount (triGrid.induce starCells) ω (starSeq2 ω) := by
  let leaves : List starCells := [starLeaf 0, starLeaf 1, starLeaf 2]
  have hne01 : starLeaf 0 ≠ starLeaf 1 := fun h ↦
    gadgetLeaf_ne (Or.inr (by decide)) (congrArg Subtype.val h)
  have hne02 : starLeaf 0 ≠ starLeaf 2 := fun h ↦
    gadgetLeaf_ne (Or.inr (by decide)) (congrArg Subtype.val h)
  have hne12 : starLeaf 1 ≠ starLeaf 2 := fun h ↦
    gadgetLeaf_ne (Or.inr (by decide)) (congrArg Subtype.val h)
  have hnd : leaves.Nodup := by
    simp [leaves, hne01, hne02, hne12]
  have hind : ∀ u ∈ leaves, ∀ v ∈ leaves, ¬ (triGrid.induce starCells).Adj u v := by
    intro u hu v hv
    simp only [leaves, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      exact gadgetLeaf_not_adj 0 0 _ _
  rcases exists_valid_on_indep_cells (triGrid.induce starCells) ω leaves hnd hind with
    ⟨f, hf, hacc⟩
  have hseq : leaves.flatMap (fun v ↦ List.replicate ω v) = starSeq2Suffix ω := by
    simp [leaves, starSeq2Suffix, List.append_assoc]
  have hacc' : acceptedCount f = 3 * ω := by simpa [leaves] using hacc
  have hsuf : 3 * ω ≤ optCount (triGrid.induce starCells) ω (starSeq2Suffix ω) := by
    rw [← hacc', ← hseq]
    exact acceptedCount_le_optCount hf
  exact le_trans hsuf (optCount_le_optCount_append_left (triGrid.induce starCells) ω _ _)

/-- **Theorem 8 (single-star lower bound)** (`main.tex:864-895`, Figure 4):
For every bandwidth `ω ≥ 1` and every deterministic online algorithm `A` on the triangle-free
4-cell star `starCells`, there is a request sequence `σ` with `0 < O(σ)` and
`5 * A(σ) ≤ 3 * O(σ)` (i.e., `O(σ) / A(σ) ≥ 5 / 3`). -/
theorem triangleFree_lower_bound_single {ω : ℕ} (hω : 0 < ω)
    (A : OnlineAlg (triGrid.induce starCells) ω) :
    ∃ σ : List starCells,
      0 < optCount (triGrid.induce starCells) ω σ ∧
      5 * A.accepted σ ≤ 3 * optCount (triGrid.induce starCells) ω σ := by
  let x := A.cellAccepted (starSeq1 ω) starCenter
  have hA1 : A.accepted (starSeq1 ω) = x := by
    have hU : ∀ v ∈ starSeq1 ω, v ∈ ({starCenter} : Finset starCells) := by
      intro v hv
      simp [starSeq1] at hv
      simp [hv.2]
    rw [← A.sum_cellAccepted (starSeq1 ω) {starCenter} hU, Finset.sum_singleton]
  by_cases hx : 5 * x ≤ 3 * ω
  · refine ⟨starSeq1 ω, ?_, ?_⟩
    · rw [optCount_starSeq1]; exact hω
    · rw [optCount_starSeq1, hA1]; exact hx
  · refine ⟨starSeq2 ω, ?_, ?_⟩
    · have hopt := le_optCount_starSeq2 ω
      omega
    · have hopt := le_optCount_starSeq2 ω
      have hx_le : x ≤ A.cellAccepted (starSeq2 ω) starCenter :=
        A.cellAccepted_le_append (starSeq1 ω) (starSeq2Suffix ω) starCenter
      have hadj0 : (triGrid.induce starCells).Adj starCenter (starLeaf 0) :=
        gadgetCenter_adj_leaf 0 0
      have hadj1 : (triGrid.induce starCells).Adj starCenter (starLeaf 1) :=
        gadgetCenter_adj_leaf 0 1
      have hadj2 : (triGrid.induce starCells).Adj starCenter (starLeaf 2) :=
        gadgetCenter_adj_leaf 0 2
      have hb0 := A.cellAccepted_add_le_bandwidth_of_adj (starSeq2 ω) hadj0
      have hb1 := A.cellAccepted_add_le_bandwidth_of_adj (starSeq2 ω) hadj1
      have hb2 := A.cellAccepted_add_le_bandwidth_of_adj (starSeq2 ω) hadj2
      let U : Finset starCells := {starCenter, starLeaf 0, starLeaf 1, starLeaf 2}
      have hU : ∀ v ∈ starSeq2 ω, v ∈ U := by
        intro v hv
        simp only [starSeq2, starSeq1, starSeq2Suffix, List.mem_append, List.mem_replicate] at hv
        rcases hv with ⟨_, rfl⟩ | ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> simp [U]
      have hne_c0 : starCenter ≠ starLeaf 0 := fun h ↦
        gadgetCenter_ne_leaf 0 0 0 (congrArg Subtype.val h)
      have hne_c1 : starCenter ≠ starLeaf 1 := fun h ↦
        gadgetCenter_ne_leaf 0 0 1 (congrArg Subtype.val h)
      have hne_c2 : starCenter ≠ starLeaf 2 := fun h ↦
        gadgetCenter_ne_leaf 0 0 2 (congrArg Subtype.val h)
      have hne_01 : starLeaf 0 ≠ starLeaf 1 := fun h ↦
        gadgetLeaf_ne (Or.inr (by decide)) (congrArg Subtype.val h)
      have hne_02 : starLeaf 0 ≠ starLeaf 2 := fun h ↦
        gadgetLeaf_ne (Or.inr (by decide)) (congrArg Subtype.val h)
      have hne_12 : starLeaf 1 ≠ starLeaf 2 := fun h ↦
        gadgetLeaf_ne (Or.inr (by decide)) (congrArg Subtype.val h)
      have hA2 : A.accepted (starSeq2 ω) =
          A.cellAccepted (starSeq2 ω) starCenter +
          A.cellAccepted (starSeq2 ω) (starLeaf 0) +
          A.cellAccepted (starSeq2 ω) (starLeaf 1) +
          A.cellAccepted (starSeq2 ω) (starLeaf 2) := by
        rw [← A.sum_cellAccepted (starSeq2 ω) U hU]
        simp only [U, Finset.mem_insert, Finset.mem_singleton, hne_c0, hne_c1, hne_c2,
          hne_01, hne_02, hne_12, or_self, not_false_eq_true, Finset.sum_insert,
          Finset.sum_singleton]
        omega
      omega

/-- Phase-1 request sequence on `M` disjoint copies inside `infStarCells`. -/
def infStarSeq1 (ω M : ℕ) : List infStarCells :=
  (List.range M).flatMap fun m ↦ List.replicate ω (infStarCenter m)

/-- Phase-2 suffix on `M` disjoint copies inside `infStarCells`. -/
def infStarSeq2Suffix (ω M : ℕ) : List infStarCells :=
  (List.range M).flatMap fun m ↦
    List.replicate ω (infStarLeaf m 0) ++
    List.replicate ω (infStarLeaf m 1) ++
    List.replicate ω (infStarLeaf m 2)

/-- Combined Phase-1 + Phase-2 request sequence on `M` disjoint copies inside `infStarCells`. -/
def infStarSeq2 (ω M : ℕ) : List infStarCells :=
  infStarSeq1 ω M ++ infStarSeq2Suffix ω M

/-- Centers of distinct copies are distinct cells. -/
private theorem infStarCenter_inj {m₁ m₂ : ℕ} (h : infStarCenter m₁ = infStarCenter m₂) :
    m₁ = m₂ := by
  by_contra hne
  have hval : gadgetCenter m₁ = gadgetCenter m₂ := congrArg Subtype.val h
  have hadj : triGrid.Adj (gadgetCenter m₁) (gadgetLeaf m₂ 0) :=
    hval ▸ gadgetCenter_adj_leaf m₂ 0
  exact gadgetCenter_not_adj_leaf_of_ne hne 0 hadj

/-- Exact optimal offline count on `infStarSeq1 ω M`: `optCount = M * ω`. -/
theorem optCount_infStarSeq1 (ω M : ℕ) :
    optCount (triGrid.induce infStarCells) ω (infStarSeq1 ω M) = M * ω := by
  have hle : optCount (triGrid.induce infStarCells) ω (infStarSeq1 ω M) ≤ M * ω := by
    have hlen : (infStarSeq1 ω M).length = M * ω := by
      simp [infStarSeq1, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [← hlen]
    exact optCount_le_length (triGrid.induce infStarCells) ω (infStarSeq1 ω M)
  have hge : M * ω ≤ optCount (triGrid.induce infStarCells) ω (infStarSeq1 ω M) := by
    let cells := (List.range M).map infStarCenter
    have hnd : cells.Nodup :=
      List.Nodup.map (fun _ _ h ↦ infStarCenter_inj h) List.nodup_range
    have hind : ∀ u ∈ cells, ∀ v ∈ cells, ¬ (triGrid.induce infStarCells).Adj u v := by
      intro u hu v hv
      rcases List.mem_map.mp hu with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hv with ⟨b, _, rfl⟩
      exact gadgetCenter_not_adj
    have hseq : infStarSeq1 ω M = cells.flatMap fun v ↦ List.replicate ω v := by
      simp [infStarSeq1, cells, List.flatMap_map]
    rcases exists_valid_on_indep_cells (triGrid.induce infStarCells) ω cells hnd hind with
      ⟨f, hf, hacc⟩
    have hacc' : acceptedCount f = M * ω := by simpa [cells] using hacc
    rw [← hacc', hseq]
    exact acceptedCount_le_optCount hf
  omega

/-- Lower bound on optimal offline count on `infStarSeq2 ω M`: `3 * M * ω ≤ optCount`. -/
theorem le_optCount_infStarSeq2 (ω M : ℕ) :
    3 * M * ω ≤ optCount (triGrid.induce infStarCells) ω (infStarSeq2 ω M) := by
  let leafCells : List infStarCells :=
    (List.range M).flatMap fun m ↦ [infStarLeaf m 0, infStarLeaf m 1, infStarLeaf m 2]
  have hnd : leafCells.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro m _
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        not_or, not_false_eq_true, and_true]
      exact ⟨⟨fun h ↦ gadgetLeaf_ne (Or.inr (by decide)) (congrArg Subtype.val h),
        fun h ↦ gadgetLeaf_ne (Or.inr (by decide)) (congrArg Subtype.val h)⟩,
        fun h ↦ gadgetLeaf_ne (Or.inr (by decide)) (congrArg Subtype.val h)⟩
    · refine List.Pairwise.imp ?_ List.nodup_range
      intro m₁ m₂ hne x hx₁ hx₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with h | h | h <;>
        exact gadgetLeaf_ne (Or.inl hne) (congrArg Subtype.val h)
  have hind : ∀ u ∈ leafCells, ∀ v ∈ leafCells, ¬ (triGrid.induce infStarCells).Adj u v := by
    intro u hu v hv
    rcases List.mem_flatMap.mp hu with ⟨m₁, _, hu'⟩
    rcases List.mem_flatMap.mp hv with ⟨m₂, _, hv'⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu' hv'
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
      exact gadgetLeaf_not_adj _ _ _ _
  have hsuf : infStarSeq2Suffix ω M = leafCells.flatMap fun v ↦ List.replicate ω v := by
    have hflat : ∀ l : List ℕ,
        (l.flatMap fun m ↦
          List.replicate ω (infStarLeaf m 0) ++ List.replicate ω (infStarLeaf m 1) ++
            List.replicate ω (infStarLeaf m 2)) =
        (l.flatMap fun m ↦ [infStarLeaf m 0, infStarLeaf m 1, infStarLeaf m 2]).flatMap
          fun v ↦ List.replicate ω v := by
      intro l
      induction l with
      | nil => simp
      | cons a t iht =>
        rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, List.flatMap_cons,
          List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil, ← iht]
        simp only [List.append_assoc]
    exact hflat (List.range M)
  rcases exists_valid_on_indep_cells (triGrid.induce infStarCells) ω leafCells hnd hind with
    ⟨f, hf, hacc⟩
  have hllen : leafCells.length = 3 * M := by
    simp [leafCells, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul,
      Nat.mul_comm]
  have hsuf_opt : 3 * M * ω ≤ optCount (triGrid.induce infStarCells) ω (infStarSeq2Suffix ω M) := by
    rw [hsuf, ← hllen, ← hacc]
    exact acceptedCount_le_optCount hf
  exact le_trans hsuf_opt (optCount_le_optCount_append_left (triGrid.induce infStarCells) ω _ _)

/-- Two-phase adversarial lower bound on `M` disjoint copies of the 4-cell star: for every
`ω ≥ 1`, `M ≥ 1`, and deterministic online algorithm `A`, there is a sequence `σ` with
`M * ω ≤ O(σ)` and `5 * A(σ) ≤ 3 * O(σ)`. -/
theorem triangleFree_lower_bound_copies {ω M : ℕ} (hω : 0 < ω) (hM : 0 < M)
    (A : OnlineAlg (triGrid.induce infStarCells) ω) :
    ∃ σ : List infStarCells,
      M * ω ≤ optCount (triGrid.induce infStarCells) ω σ ∧
      0 < optCount (triGrid.induce infStarCells) ω σ ∧
      5 * A.accepted σ ≤ 3 * optCount (triGrid.induce infStarCells) ω σ := by
  let X := A.accepted (infStarSeq1 ω M)
  have hX_eq : X = ∑ m ∈ Finset.range M, A.cellAccepted (infStarSeq1 ω M) (infStarCenter m) := by
    let U₁ : Finset infStarCells := (Finset.range M).image infStarCenter
    have hU₁ : ∀ v ∈ infStarSeq1 ω M, v ∈ U₁ := by
      intro v hv
      rcases List.mem_flatMap.mp hv with ⟨m, hm, hrep⟩
      rw [List.eq_of_mem_replicate hrep]
      exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (List.mem_range.mp hm), rfl⟩
    have hinj : ∀ a ∈ Finset.range M, ∀ b ∈ Finset.range M,
        infStarCenter a = infStarCenter b → a = b :=
      fun _ _ _ _ hab ↦ infStarCenter_inj hab
    change A.accepted (infStarSeq1 ω M) = _
    rw [← A.sum_cellAccepted (infStarSeq1 ω M) U₁ hU₁, Finset.sum_image hinj]
  by_cases hX : 5 * X ≤ 3 * (M * ω)
  · refine ⟨infStarSeq1 ω M, ?_, ?_, ?_⟩
    · rw [optCount_infStarSeq1]
    · rw [optCount_infStarSeq1]; exact Nat.mul_pos hM hω
    · rw [optCount_infStarSeq1]; exact hX
  · have hopt := le_optCount_infStarSeq2 ω M
    have hassoc : 3 * M * ω = 3 * (M * ω) := Nat.mul_assoc 3 M ω
    refine ⟨infStarSeq2 ω M, ?_, ?_, ?_⟩
    · omega
    · have hpos : 0 < M * ω := Nat.mul_pos hM hω
      omega
    · let block (m : ℕ) : Finset infStarCells :=
        {infStarCenter m, infStarLeaf m 0, infStarLeaf m 1, infStarLeaf m 2}
      let U₂ : Finset infStarCells := (Finset.range M).biUnion block
      have hU₂ : ∀ v ∈ infStarSeq2 ω M, v ∈ U₂ := by
        intro v hv
        simp only [infStarSeq2, List.mem_append] at hv
        rcases hv with h1 | h2
        · rcases List.mem_flatMap.mp h1 with ⟨m, hm, hrep⟩
          rw [List.eq_of_mem_replicate hrep]
          exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (List.mem_range.mp hm), by
            simp [block]⟩
        · rcases List.mem_flatMap.mp h2 with ⟨m, hm, hmem⟩
          simp only [List.mem_append, List.mem_replicate] at hmem
          refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (List.mem_range.mp hm), ?_⟩
          rcases hmem with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp [block]
      have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) block := by
        intro m₁ _ m₂ _ hne
        change Disjoint (block m₁) (block m₂)
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        simp only [block, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
        rcases hv₁ with rfl | rfl | rfl | rfl <;> rcases hv₂ with h | h | h | h
        · exact hne (infStarCenter_inj h)
        · exact gadgetCenter_ne_leaf m₁ m₂ 0 (congrArg Subtype.val h)
        · exact gadgetCenter_ne_leaf m₁ m₂ 1 (congrArg Subtype.val h)
        · exact gadgetCenter_ne_leaf m₁ m₂ 2 (congrArg Subtype.val h)
        · exact gadgetCenter_ne_leaf m₂ m₁ 0 (congrArg Subtype.val h).symm
        · exact gadgetLeaf_ne (Or.inl hne) (congrArg Subtype.val h)
        · exact gadgetLeaf_ne (Or.inl hne) (congrArg Subtype.val h)
        · exact gadgetLeaf_ne (Or.inl hne) (congrArg Subtype.val h)
        · exact gadgetCenter_ne_leaf m₂ m₁ 1 (congrArg Subtype.val h).symm
        · exact gadgetLeaf_ne (Or.inl hne) (congrArg Subtype.val h)
        · exact gadgetLeaf_ne (Or.inl hne) (congrArg Subtype.val h)
        · exact gadgetLeaf_ne (Or.inl hne) (congrArg Subtype.val h)
        · exact gadgetCenter_ne_leaf m₂ m₁ 2 (congrArg Subtype.val h).symm
        · exact gadgetLeaf_ne (Or.inl hne) (congrArg Subtype.val h)
        · exact gadgetLeaf_ne (Or.inl hne) (congrArg Subtype.val h)
        · exact gadgetLeaf_ne (Or.inl hne) (congrArg Subtype.val h)
      have hA2_eq : A.accepted (infStarSeq2 ω M) =
          ∑ m ∈ Finset.range M,
            ∑ v ∈ block m, A.cellAccepted (infStarSeq2 ω M) v := by
        rw [← A.sum_cellAccepted (infStarSeq2 ω M) U₂ hU₂, Finset.sum_biUnion hdisj]
      have hblock_bound : ∀ m ∈ Finset.range M,
          (∑ v ∈ block m, A.cellAccepted (infStarSeq2 ω M) v) +
            2 * A.cellAccepted (infStarSeq1 ω M) (infStarCenter m) ≤ 3 * ω := by
        intro m _
        have hne_c0 : infStarCenter m ≠ infStarLeaf m 0 := fun h ↦
          gadgetCenter_ne_leaf m m 0 (congrArg Subtype.val h)
        have hne_c1 : infStarCenter m ≠ infStarLeaf m 1 := fun h ↦
          gadgetCenter_ne_leaf m m 1 (congrArg Subtype.val h)
        have hne_c2 : infStarCenter m ≠ infStarLeaf m 2 := fun h ↦
          gadgetCenter_ne_leaf m m 2 (congrArg Subtype.val h)
        have hne_01 : infStarLeaf m 0 ≠ infStarLeaf m 1 := fun h ↦
          gadgetLeaf_ne (Or.inr (by decide)) (congrArg Subtype.val h)
        have hne_02 : infStarLeaf m 0 ≠ infStarLeaf m 2 := fun h ↦
          gadgetLeaf_ne (Or.inr (by decide)) (congrArg Subtype.val h)
        have hne_12 : infStarLeaf m 1 ≠ infStarLeaf m 2 := fun h ↦
          gadgetLeaf_ne (Or.inr (by decide)) (congrArg Subtype.val h)
        have hsum_m : ∑ v ∈ block m, A.cellAccepted (infStarSeq2 ω M) v =
            A.cellAccepted (infStarSeq2 ω M) (infStarCenter m) +
            A.cellAccepted (infStarSeq2 ω M) (infStarLeaf m 0) +
            A.cellAccepted (infStarSeq2 ω M) (infStarLeaf m 1) +
            A.cellAccepted (infStarSeq2 ω M) (infStarLeaf m 2) := by
          simp only [block, Finset.mem_insert, Finset.mem_singleton, hne_c0, hne_c1, hne_c2,
            hne_01, hne_02, hne_12, or_self, not_false_eq_true, Finset.sum_insert,
            Finset.sum_singleton]
          omega
        have hle_c : A.cellAccepted (infStarSeq1 ω M) (infStarCenter m) ≤
            A.cellAccepted (infStarSeq2 ω M) (infStarCenter m) :=
          A.cellAccepted_le_append (infStarSeq1 ω M) (infStarSeq2Suffix ω M) (infStarCenter m)
        have hb0 := A.cellAccepted_add_le_bandwidth_of_adj (infStarSeq2 ω M)
          (show (triGrid.induce infStarCells).Adj (infStarCenter m) (infStarLeaf m 0) from
            gadgetCenter_adj_leaf m 0)
        have hb1 := A.cellAccepted_add_le_bandwidth_of_adj (infStarSeq2 ω M)
          (show (triGrid.induce infStarCells).Adj (infStarCenter m) (infStarLeaf m 1) from
            gadgetCenter_adj_leaf m 1)
        have hb2 := A.cellAccepted_add_le_bandwidth_of_adj (infStarSeq2 ω M)
          (show (triGrid.induce infStarCells).Adj (infStarCenter m) (infStarLeaf m 2) from
            gadgetCenter_adj_leaf m 2)
        omega
      have htot : A.accepted (infStarSeq2 ω M) + 2 * X ≤ 3 * (M * ω) := by
        rw [hA2_eq, hX_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
        calc
          ∑ m ∈ Finset.range M,
              ((∑ v ∈ block m, A.cellAccepted (infStarSeq2 ω M) v) +
                2 * A.cellAccepted (infStarSeq1 ω M) (infStarCenter m))
            ≤ ∑ _m ∈ Finset.range M, (3 * ω) := Finset.sum_le_sum hblock_bound
          _ = M * (3 * ω) := by simp [smul_eq_mul]
          _ = 3 * (M * ω) := Nat.mul_left_comm M 3 ω
      have hopt' : 3 * (M * ω) ≤ optCount (triGrid.induce infStarCells) ω (infStarSeq2 ω M) := by
        have hassoc : 3 * M * ω = 3 * (M * ω) := Nat.mul_assoc 3 M ω
        omega
      omega

/-- **Theorem 8 (asymptotic competitive ratio lower bound)** (`main.tex:864-895`):
For every bandwidth `ω ≥ 1` and every deterministic online algorithm `A` on the triangle-free
cellular network `infStarCells`, `5 / 3 ≤ R_A^∞`. -/
theorem triangleFree_asymptoticCompetitiveRatio_ge {ω : ℕ} (hω : 0 < ω)
    (A : OnlineAlg (triGrid.induce infStarCells) ω) :
    (5 : ℝ≥0∞) / 3 ≤ asymptoticCompetitiveRatio (triGrid.induce infStarCells) ω A := by
  refine le_asymptoticCompetitiveRatio_of_unbounded (p := 3) (q := 5) (by omega) ?_
  intro N
  rcases triangleFree_lower_bound_copies hω (M := N + 1) (by omega) A with
    ⟨σ, hge, hpos, hmul⟩
  have hN : N ≤ (N + 1) * ω := by
    have : N + 1 ≤ (N + 1) * ω := Nat.le_mul_of_pos_right (N + 1) hω
    omega
  exact ⟨σ, le_trans hN hge, hpos, hmul⟩

/-- **Theorem 8 (existential form)** (`main.tex:864-866`):
For every bandwidth `ω ≥ 1`, there exists a triangle-free cellular network (an induced
triangle-free subgraph of `triGrid`) on which every deterministic online call control algorithm
has asymptotic competitive ratio at least `5 / 3`. -/
theorem exists_triangleFree_cellular_asymptoticCompetitiveRatio_ge {ω : ℕ} (hω : 0 < ω) :
    ∃ S : Set (ℤ × ℤ),
      (triGrid.induce S).CliqueFree 3 ∧
      ∀ A : OnlineAlg (triGrid.induce S) ω,
        (5 : ℝ≥0∞) / 3 ≤ asymptoticCompetitiveRatio (triGrid.induce S) ω A :=
  ⟨infStarCells, infStarCells_cliqueFree_three,
    fun A ↦ triangleFree_asymptoticCompetitiveRatio_ge hω A⟩

/-- **Theorem 8 (finite single-star existential form)** (`main.tex:864-895`, Figure 4):
For every bandwidth `ω ≥ 1`, there exists a finite triangle-free cellular network on which every
deterministic online call control algorithm admits a request sequence with `0 < O(σ)` and
`5 * A(σ) ≤ 3 * O(σ)`. -/
theorem exists_triangleFree_cellular_lower_bound_single {ω : ℕ} (hω : 0 < ω) :
    ∃ S : Set (ℤ × ℤ),
      (triGrid.induce S).CliqueFree 3 ∧
      ∀ A : OnlineAlg (triGrid.induce S) ω,
        ∃ σ : List S,
          0 < optCount (triGrid.induce S) ω σ ∧
          5 * A.accepted σ ≤ 3 * optCount (triGrid.induce S) ω σ :=
  ⟨starCells, starCells_cliqueFree_three,
    fun A ↦ triangleFree_lower_bound_single hω A⟩

end TriangleFreeLowerBound

section NonVacuityWitnesses

/-- Unconditional non-vacuity witness for CACO (Theorem 6) and Section 2 optimality on `triGrid`
at bandwidth `ω = 7` and the nontrivial 4-cell star sequence `cacoOptSeq2 7 1` (length 28): both
`optCount` and `cacoCellularAlg` accept strictly positive calls, and the `7/3` asymptotic bound is
tight for CACO (`7 / 3 ≤ R_CACO^∞ ≤ 7 / 3`). -/
theorem caco_nonvacuity_witness :
    0 < optCount triGrid 7 (cacoOptSeq2 7 1) ∧
    0 < (cacoCellularAlg 7).accepted (cacoOptSeq2 7 1) ∧
    3 * optCount triGrid 7 (cacoOptSeq2 7 1) ≤
      7 * (cacoCellularAlg 7).accepted (cacoOptSeq2 7 1) ∧
    asymptoticCompetitiveRatio triGrid 7 (cacoCellularAlg 7) = (7 : ℝ≥0∞) / 3 := by
  have hopt : 21 ≤ optCount triGrid 7 (cacoOptSeq2 7 1) := by
    simpa using le_optCount_cacoOptSeq2 7 1
  have hmul : 3 * optCount triGrid 7 (cacoOptSeq2 7 1) ≤
      7 * (cacoCellularAlg 7).accepted (cacoOptSeq2 7 1) :=
    cacoCellular_competitive_mul_seven (k := 1) (by omega) (cacoOptSeq2 7 1)
  have hle : asymptoticCompetitiveRatio triGrid 7 (cacoCellularAlg 7) ≤ (7 : ℝ≥0∞) / 3 :=
    cacoCellular_asymptoticCompetitiveRatio_le (k := 1) (by omega)
  have hge : (7 : ℝ≥0∞) / 3 ≤ asymptoticCompetitiveRatio triGrid 7 (cacoCellularAlg 7) := by
    rw [cacoCellularAlg_eq_colorPoolAlg 7]
    exact colorPoolAlg_asymptoticCompetitiveRatio_ge (p := 2) (q := 1) (by omega)
  exact ⟨by omega, by omega, hmul, le_antisymm hle hge⟩

/-- Unconditional non-vacuity witness combining Theorem 7 (CACO2) and Theorem 8 (`5/3` lower bound)
on the infinite triangle-free cellular network `infStarCells` at bandwidth `ω = 3`: the network is
triangle-free, accepts strictly positive calls on `infStarSeq2 3 1` (length 12), and satisfies
`5 / 3 ≤ R_CACO2^∞ ≤ 9 / 4`. -/
theorem caco2_and_lowerBound_nonvacuity_witness :
    (triGrid.induce infStarCells).CliqueFree 3 ∧
    0 < optCount (triGrid.induce infStarCells) 3 (infStarSeq2 3 1) ∧
    0 < (caco2Alg infStarCells 3).accepted (infStarSeq2 3 1) ∧
    4 * optCount (triGrid.induce infStarCells) 3 (infStarSeq2 3 1) ≤
      9 * (caco2Alg infStarCells 3).accepted (infStarSeq2 3 1) ∧
    (5 : ℝ≥0∞) / 3 ≤ asymptoticCompetitiveRatio (triGrid.induce infStarCells) 3
      (caco2Alg infStarCells 3) ∧
    asymptoticCompetitiveRatio (triGrid.induce infStarCells) 3 (caco2Alg infStarCells 3) ≤
      (9 : ℝ≥0∞) / 4 := by
  have hopt : 9 ≤ optCount (triGrid.induce infStarCells) 3 (infStarSeq2 3 1) := by
    simpa using le_optCount_infStarSeq2 3 1
  have hmul : 4 * optCount (triGrid.induce infStarCells) 3 (infStarSeq2 3 1) ≤
      9 * (caco2Alg infStarCells 3).accepted (infStarSeq2 3 1) :=
    caco2_competitive_mul_three infStarCells_cliqueFree_three (k := 1) (by omega)
      (infStarSeq2 3 1)
  have hge := triangleFree_asymptoticCompetitiveRatio_ge (ω := 3) (by omega)
    (caco2Alg infStarCells 3)
  have hle := caco2_asymptoticCompetitiveRatio_le infStarCells_cliqueFree_three (k := 1) (by omega)
  exact ⟨infStarCells_cliqueFree_three, by omega, by omega, hmul, hge, hle⟩

/-- Concrete 4-cell triangle-free cellular network witnessing all four `NeighborConfig` classes
(`.isolated`, `.structureANext`, `.structureAPrev`, `.structureB`) simultaneously. -/
theorem neighborConfig_nondegenerate_witness :
    ∃ S : Set (ℤ × ℤ),
      (triGrid.induce S).CliqueFree 3 ∧
      (∃ u : S, neighborConfig S u = .isolated) ∧
      (∃ u : S, neighborConfig S u = .structureANext) ∧
      (∃ u : S, neighborConfig S u = .structureAPrev) ∧
      (∃ u : S, neighborConfig S u = .structureB) := by
  let S : Set (ℤ × ℤ) := {(-1, 0), (0, 0), (1, 0), (5, 0)}
  have hmem : ∀ x : ℤ × ℤ, x ∈ S ↔
      x = (-1, 0) ∨ x = (0, 0) ∨ x = (1, 0) ∨ x = (5, 0) := by
    intro x; simp [S]
  have hTF : (triGrid.induce S).CliqueFree 3 := by
    intro t ht
    rcases Finset.card_eq_three.mp ht.card_eq with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hadj_ab : triGrid.Adj a.1 b.1 := ht.isClique (by simp) (by simp) hab
    have hadj_ac : triGrid.Adj a.1 c.1 := ht.isClique (by simp) (by simp) hac
    have hadj_bc : triGrid.Adj b.1 c.1 := ht.isClique (by simp) (by simp) hbc
    rw [triGrid_adj_iff, triAdj_iff] at hadj_ab hadj_ac hadj_bc
    have ha := (hmem a.1).mp a.2
    have hb := (hmem b.1).mp b.2
    have hc := (hmem c.1).mp c.2
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
      rcases hc with hc | hc | hc | hc <;>
      simp [ha, hb, hc] at hadj_ab hadj_ac hadj_bc
  let uIso : S := ⟨(5, 0), by simp [S]⟩
  let uL : S := ⟨(-1, 0), by simp [S]⟩
  let uC : S := ⟨(0, 0), by simp [S]⟩
  let uR : S := ⟨(1, 0), by simp [S]⟩
  have hcn := triColor_neighbors (0, 0)
  have hcR : triColor (1, 0) = (triColor (0, 0)).next := by simpa using hcn.1
  have hcL : triColor (-1, 0) = (triColor (0, 0)).prev := by simpa using hcn.2.2.2.1
  have hcC_from_L : triColor (0, 0) = (triColor (-1, 0)).next := by
    rw [hcL, CellColor.next_prev]
  have hcC_from_R : triColor (0, 0) = (triColor (1, 0)).prev := by
    rw [hcR, CellColor.prev_next]
  have hadj_CL : (triGrid.induce S).Adj uC uL := by
    change triGrid.Adj (0, 0) (-1, 0)
    rw [triGrid_adj_iff, triAdj_iff]; omega
  have hadj_CR : (triGrid.induce S).Adj uC uR := by
    change triGrid.Adj (0, 0) (1, 0)
    rw [triGrid_adj_iff, triAdj_iff]; omega
  have hiso : neighborConfig S uIso = .isolated := by
    rw [neighborConfig_eq_isolated_iff, hasNextNeighbor_iff, hasPrevNeighbor_iff]
    have hno : ∀ v : S, ¬ (triGrid.induce S).Adj uIso v := by
      intro v hv
      change triGrid.Adj (5, 0) v.1 at hv
      rw [triGrid_adj_iff, triAdj_iff] at hv
      rcases (hmem v.1).mp v.2 with h | h | h | h <;> simp [h] at hv
    exact ⟨fun ⟨v, hv, _⟩ ↦ hno v hv, fun ⟨v, hv, _⟩ ↦ hno v hv⟩
  have hAN : neighborConfig S uL = .structureANext := by
    rw [neighborConfig_eq_structureANext_iff, hasNextNeighbor_iff, hasPrevNeighbor_iff]
    refine ⟨⟨uC, hadj_CL.symm, hcC_from_L⟩, ?_⟩
    rintro ⟨v, hv, hcv⟩
    change triGrid.Adj (-1, 0) v.1 at hv
    rw [triGrid_adj_iff, triAdj_iff] at hv
    rcases (hmem v.1).mp v.2 with h | h | h | h
    · simp [h] at hv
    · rw [h, hcC_from_L] at hcv
      exact CellColor.next_ne_prev _ hcv
    · simp [h] at hv
    · simp [h] at hv
  have hAP : neighborConfig S uR = .structureAPrev := by
    rw [neighborConfig_eq_structureAPrev_iff, hasNextNeighbor_iff, hasPrevNeighbor_iff]
    refine ⟨?_, ⟨uC, hadj_CR.symm, hcC_from_R⟩⟩
    rintro ⟨v, hv, hcv⟩
    change triGrid.Adj (1, 0) v.1 at hv
    rw [triGrid_adj_iff, triAdj_iff] at hv
    rcases (hmem v.1).mp v.2 with h | h | h | h
    · simp [h] at hv
    · rw [h, hcC_from_R] at hcv
      exact CellColor.next_ne_prev _ hcv.symm
    · simp [h] at hv
    · simp [h] at hv
  have hB : neighborConfig S uC = .structureB := by
    rw [neighborConfig_eq_structureB_iff, hasNextNeighbor_iff, hasPrevNeighbor_iff]
    exact ⟨⟨uR, hadj_CR, hcR⟩, ⟨uL, hadj_CL, hcL⟩⟩
  exact ⟨S, hTF, ⟨uIso, hiso⟩, ⟨uL, hAN⟩, ⟨uR, hAP⟩, ⟨uC, hB⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_1009_2322

end
