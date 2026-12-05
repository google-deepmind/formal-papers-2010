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

public import Papers.arxiv_1001_0824.AugGraph

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.1 (Part 1): Three-Part Partition Along a Shortest Path and Lemma 3.1

This module formalizes the vertex partition and downward-subtree analysis from Section 3.1
(`main.tex:258-360`) of Khanna and Baswana (`arXiv:1001.0824`), where the failed vertex lies on a
fixed root-to-$t$ shortest path $\mathbf{P}(r, t) = \langle r(=x_0), x_1, \dots, x_k(=t) \rangle$
in $T_r$:

- **Three-part partition** (`pathVert`, `partU`, `partD`, `partO`): partitions $V \setminus \{x_i\}$
  into $U_i$, $D_i$, $O_i$, with pairwise disjointness of $\{O_i\}$ (`pairwise_disjoint_partO`),
  $\sum_i |O_i| \le n$ (`sum_ncard_partO_le`), and $\sum_i |E(O_i)| \le 2m$
  (`sum_ncard_incidentEdges_partO_le`).
- **3-approximation on $D_i$** (`detour_via_child_le`, `three_approx_partD`):
  $\delta(r, x_{i+1}, x_i) + \delta(x_{i+1}, y) \le \delta(r, y, x_i) + 2\delta(x_{i+1}, y) \le
  3\delta(r, y, x_i)$.
- **Induced shortest-path distance** (`wdistInduced`) and **Lemma 3.1** (`lemma_obs_2`,
  `wdistAvoid_next_eq_iInf`, `main.tex:331-336`):
  $\mathbf{P}(r, x_{i+1}, x_i) = P_1 :: (y_i, z_i) :: P_2$ where $P_1$ is a shortest path in
  $G[U_i \cup O_i]$ and $P_2$ is the tree path in $D_i$.
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_1001_0824

/-! ### Three-Part Partition $U_i, D_i, O_i$ Along a Root-to-$t$ Shortest Path -/

section ThreePartPartition

variable {V : Type*}

/-- The `i`-th vertex $x_i$ along the unique tree path $\mathbf{P}(r, t)$ in `T`. -/
noncomputable def pathVert {T : SimpleGraph V} (hT : T.IsTree) (r t : V) (i : ℕ) : V :=
  (hT.uniquePath r t).getVert i

/-- The upper part $U_i = V \setminus T_r(x_i)$ (`main.tex:286`). -/
noncomputable def partU {T : SimpleGraph V} (hT : T.IsTree) (r t : V) (i : ℕ) : Set V :=
  (hT.sector r (pathVert hT r t i))ᶜ

/-- The downward subtree $D_i = T_r(x_{i+1})$ for $i < k$, and $\emptyset$ for $i \ge k$
(`main.tex:287`). -/
noncomputable def partD {T : SimpleGraph V} (hT : T.IsTree) (r t : V) (i : ℕ) : Set V :=
  if i < (hT.uniquePath r t).length then hT.sector r (pathVert hT r t (i + 1)) else ∅

/-- The off-path subtree portion $O_i = T_r(x_i) \setminus (\{x_i\} \cup D_i)$
(`main.tex:288-289`). -/
noncomputable def partO {T : SimpleGraph V} (hT : T.IsTree) (r t : V) (i : ℕ) : Set V :=
  hT.sector r (pathVert hT r t i) \ ({pathVert hT r t i} ∪ partD hT r t i)

theorem pathVert_zero {T : SimpleGraph V} (hT : T.IsTree) (r t : V) :
    pathVert hT r t 0 = r :=
  SimpleGraph.Walk.getVert_zero _

theorem pathVert_length {T : SimpleGraph V} (hT : T.IsTree) (r t : V) :
    pathVert hT r t (hT.uniquePath r t).length = t :=
  SimpleGraph.Walk.getVert_length _

theorem pathVert_isAncestor {T : SimpleGraph V} (hT : T.IsTree) (r t : V) (i : ℕ) :
    hT.IsAncestor r (pathVert hT r t i) t :=
  (hT.uniquePath r t).getVert_mem_support i

theorem dist_pathVert {T : SimpleGraph V} (hT : T.IsTree) (r t : V) {i : ℕ}
    (hi : i ≤ (hT.uniquePath r t).length) :
    T.dist r (pathVert hT r t i) = i := by
  have hanc := pathVert_isAncestor hT r t i
  have happ := hT.uniquePath_append_of_mem_support hanc
  have hlen_t : (hT.uniquePath r t).length = T.dist r t := hT.uniquePath_length_eq_dist r t
  have hlen_a : (hT.uniquePath r (pathVert hT r t i)).length = T.dist r (pathVert hT r t i) :=
    hT.uniquePath_length_eq_dist r _
  have hget_a : (hT.uniquePath r t).getVert (T.dist r (pathVert hT r t i)) =
      pathVert hT r t i := by
    rw [← happ, SimpleGraph.Walk.getVert_append]
    simp [hlen_a]
  have hnodup := (hT.uniquePath_isPath r t).support_nodup
  have hdist_le : T.dist r (pathVert hT r t i) ≤ T.dist r t :=
    hT.vertexLength_le_of_isAncestor hanc
  have hsupp_len : (hT.uniquePath r t).support.length = (hT.uniquePath r t).length + 1 :=
    SimpleGraph.Walk.length_support _
  have hi1 : T.dist r (pathVert hT r t i) < (hT.uniquePath r t).support.length := by omega
  have hi2 : i < (hT.uniquePath r t).support.length := by omega
  have hopt1 := (hT.uniquePath r t).getVert_eq_support_getElem? (by omega :
    T.dist r (pathVert hT r t i) ≤ (hT.uniquePath r t).length)
  have hopt2 := (hT.uniquePath r t).getVert_eq_support_getElem? hi
  rw [List.getElem?_eq_getElem hi1, hget_a] at hopt1
  rw [List.getElem?_eq_getElem hi2] at hopt2
  have heq : (hT.uniquePath r t).support[T.dist r (pathVert hT r t i)]'hi1 =
      (hT.uniquePath r t).support[i]'hi2 :=
    Option.some.inj (hopt1.symm.trans hopt2)
  exact (List.Nodup.getElem_inj_iff hnodup).mp heq

theorem pathVert_isChild_succ {T : SimpleGraph V} (hT : T.IsTree) (r t : V) {i : ℕ}
    (hi : i < (hT.uniquePath r t).length) :
    hT.IsChild r (pathVert hT r t i) (pathVert hT r t (i + 1)) := by
  have hadj : T.Adj (pathVert hT r t i) (pathVert hT r t (i + 1)) :=
    (hT.uniquePath r t).adj_getVert_succ hi
  have hd1 : T.dist r (pathVert hT r t i) = i := dist_pathVert hT r t (le_of_lt hi)
  have hd2 : T.dist r (pathVert hT r t (i + 1)) = i + 1 := dist_pathVert hT r t hi
  exact (hT.isChild_iff_adj_and_dist_eq).mpr ⟨hadj, by omega⟩

theorem pathVert_isAncestor_of_le {T : SimpleGraph V} (hT : T.IsTree) (r t : V) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ (hT.uniquePath r t).length) :
    hT.IsAncestor r (pathVert hT r t i) (pathVert hT r t j) := by
  refine isAncestor_of_isAncestor_of_dist_le hT (pathVert_isAncestor hT r t i)
    (pathVert_isAncestor hT r t j) ?_
  rw [dist_pathVert hT r t (hij.trans hj), dist_pathVert hT r t hj]
  exact hij

theorem pathVert_ne_root_of_pos {T : SimpleGraph V} (hT : T.IsTree) (r t : V) {i : ℕ}
    (hi0 : 0 < i) (hi : i ≤ (hT.uniquePath r t).length) :
    pathVert hT r t i ≠ r := by
  intro heq
  have hd := dist_pathVert hT r t hi
  rw [heq, SimpleGraph.dist_self] at hd
  omega

/-- Membership characterization of `partU`. -/
theorem mem_partU_iff {T : SimpleGraph V} (hT : T.IsTree) {r t : V} {i : ℕ} {v : V} :
    v ∈ partU hT r t i ↔ ¬ hT.IsAncestor r (pathVert hT r t i) v :=
  Iff.rfl

/-- Membership characterization of `partO`. -/
theorem mem_partO_iff {T : SimpleGraph V} (hT : T.IsTree) {r t : V} {i : ℕ} {v : V} :
    v ∈ partO hT r t i ↔
      hT.IsAncestor r (pathVert hT r t i) v ∧ v ≠ pathVert hT r t i ∧ v ∉ partD hT r t i := by
  unfold partO
  simp only [Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, not_or]
  rfl

/-- Membership in `partD` when `i < (hT.uniquePath r t).length`. -/
theorem mem_partD_iff {T : SimpleGraph V} (hT : T.IsTree) {r t : V} {i : ℕ}
    (hi : i < (hT.uniquePath r t).length) {v : V} :
    v ∈ partD hT r t i ↔ v ∈ hT.sector r (pathVert hT r t (i + 1)) := by
  unfold partD
  simp only [hi, ↓reduceIte]

/-- Any vertex in `partD hT r t i` witnesses `i < (hT.uniquePath r t).length`. -/
theorem lt_length_of_mem_partD {T : SimpleGraph V} (hT : T.IsTree) {r t : V} {i : ℕ}
    {v : V} (hv : v ∈ partD hT r t i) :
    i < (hT.uniquePath r t).length := by
  unfold partD at hv
  split_ifs at hv with hi
  · exact hi
  · exact hv.elim

theorem partD_subset_sector {T : SimpleGraph V} (hT : T.IsTree) (r t : V) (i : ℕ) :
    partD hT r t i ⊆ hT.sector r (pathVert hT r t i) := by
  intro v hv
  have hi := lt_length_of_mem_partD hT hv
  exact hT.isAncestor_trans (pathVert_isChild_succ hT r t hi).isAncestor
    ((mem_partD_iff hT hi).mp hv)

theorem pathVert_not_mem_partD {T : SimpleGraph V} (hT : T.IsTree) (r t : V) (i : ℕ) :
    pathVert hT r t i ∉ partD hT r t i := by
  intro hv
  have hi := lt_length_of_mem_partD hT hv
  exact hT.notMem_sector_of_isChild (pathVert_isChild_succ hT r t hi)
    ((mem_partD_iff hT hi).mp hv)

theorem ne_root_of_mem_partO {T : SimpleGraph V} (hT : T.IsTree) {r t : V} {i : ℕ}
    (hi : i ≤ (hT.uniquePath r t).length) {v : V} (hv : v ∈ partO hT r t i) : v ≠ r := by
  by_cases hi0 : i = 0
  · subst hi0
    intro h
    rw [h] at hv
    exact hv.2 (Or.inl (pathVert_zero hT r t).symm)
  · exact ne_root_of_mem_sector hT (pathVert_ne_root_of_pos hT r t (Nat.pos_of_ne_zero hi0) hi) hv.1

/-- $U_i, \{x_i\}, D_i, O_i$ cover every vertex `v : V`. -/
theorem mem_partU_or_eq_or_partD_or_partO {T : SimpleGraph V} (hT : T.IsTree) (r t : V)
    (i : ℕ) (v : V) :
    v ∈ partU hT r t i ∨ v = pathVert hT r t i ∨ v ∈ partD hT r t i ∨ v ∈ partO hT r t i := by
  by_cases hs : v ∈ hT.sector r (pathVert hT r t i)
  · by_cases heq : v = pathVert hT r t i
    · exact Or.inr (Or.inl heq)
    · by_cases hd : v ∈ partD hT r t i
      · exact Or.inr (Or.inr (Or.inl hd))
      · exact Or.inr (Or.inr (Or.inr ⟨hs, fun h ↦ by
          rcases h with h1 | h2
          · exact heq h1
          · exact hd h2⟩))
  · exact Or.inl hs

/-- Every vertex of $T_r$ is either on $\mathbf{P}(r, t)$ or belongs to `partO` for some
$i \le k$ (`main.tex:291-292`). -/
theorem mem_path_or_exists_partO {T : SimpleGraph V} (hT : T.IsTree) (r t v : V) :
    v ∈ (hT.uniquePath r t).support ∨
      ∃ i ≤ (hT.uniquePath r t).length, v ∈ partO hT r t i := by
  by_cases hv : v ∈ (hT.uniquePath r t).support
  · exact Or.inl hv
  · right
    set w := lca hT r v t
    set i := T.dist r w
    have hwt : hT.IsAncestor r w t := lca_isAncestor_right hT r v t
    have hwv : hT.IsAncestor r w v := lca_isAncestor_left hT r v t
    have hi_le : i ≤ (hT.uniquePath r t).length := by
      rw [hT.uniquePath_length_eq_dist r t]
      exact hT.vertexLength_le_of_isAncestor hwt
    have hxi : pathVert hT r t i = w := by
      have happ := hT.uniquePath_append_of_mem_support hwt
      rw [pathVert, ← happ, SimpleGraph.Walk.getVert_append]
      simp [i, hT.uniquePath_length_eq_dist r w]
    refine ⟨i, hi_le, ?_⟩
    refine ⟨by rwa [hxi], fun h ↦ ?_⟩
    rcases h with heq | hd
    · rw [Set.mem_singleton_iff, hxi] at heq
      exact hv (heq ▸ hwt)
    · have hlt := lt_length_of_mem_partD hT hd
      have hsec := (mem_partD_iff hT hlt).mp hd
      have hanc_next : hT.IsAncestor r (pathVert hT r t (i + 1)) w :=
        (isAncestor_lca_iff hT).mpr ⟨hsec, pathVert_isAncestor hT r t (i + 1)⟩
      have hle_dist := hT.vertexLength_le_of_isAncestor hanc_next
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def,
        dist_pathVert hT r t hlt] at hle_dist
      omega

/-- The off-path sets $O_i$ for distinct indices $i \le k$ are pairwise disjoint
(`main.tex:357`). -/
theorem pairwise_disjoint_partO {T : SimpleGraph V} (hT : T.IsTree) (r t : V) :
    Pairwise fun (i j : Fin ((hT.uniquePath r t).length + 1)) ↦
      Disjoint (partO hT r t i.1) (partO hT r t j.1) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro v hvi hvj
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this hij.symm hvj hvi (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij).symm)
  have hi_lt : i.1 < (hT.uniquePath r t).length := Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.2)
  have hanc_next : hT.IsAncestor r (pathVert hT r t (i.1 + 1)) (pathVert hT r t j.1) :=
    pathVert_isAncestor_of_le hT r t hlt (Nat.le_of_lt_succ j.2)
  have hv_in_D : v ∈ partD hT r t i.1 :=
    (mem_partD_iff hT hi_lt).mpr (hT.isAncestor_trans hanc_next hvj.1)
  exact hvi.2 (Or.inr hv_in_D)

/-- Sum of $|O_i|$ over all $i \le k$ is at most $n = |V|$ (`main.tex:357-359`). -/
theorem sum_ncard_partO_le [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r t : V) :
    ∑ i : Fin ((hT.uniquePath r t).length + 1), (partO hT r t i.1).ncard ≤ Fintype.card V := by
  classical
  have hfin : ∀ i : Fin ((hT.uniquePath r t).length + 1), (partO hT r t i.1).Finite :=
    fun _ ↦ Set.toFinite _
  simp_rw [fun i ↦ Set.ncard_eq_toFinset_card (partO hT r t i.1) (hfin i)]
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_univ _
  · intro i _ j _ hij
    change Disjoint ((hfin i).toFinset) ((hfin j).toFinset)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    exact Set.disjoint_left.mp (pairwise_disjoint_partO hT r t hij)
      ((hfin i).mem_toFinset.mp hvi) ((hfin j).mem_toFinset.mp hvj)

/-- Sum of $|E(O_i)|$ over all $i \le k$ is at most $2m = 2|E(G)|$ (each edge has at most two
endpoints, and the sets $O_i$ are pairwise disjoint). -/
theorem sum_ncard_incidentEdges_partO_le [Finite V] (G : SimpleGraph V)
    {T : SimpleGraph V} (hT : T.IsTree) (r t : V) :
    ∑ i : Fin ((hT.uniquePath r t).length + 1),
        (incidentEdges G (partO hT r t i.1)).ncard ≤ 2 * G.edgeSet.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let I := Fin ((hT.uniquePath r t).length + 1)
  have hfinE : G.edgeSet.Finite := Set.toFinite _
  have hfinEi : ∀ i : I, (incidentEdges G (partO hT r t i.1)).Finite := fun _ ↦ Set.toFinite _
  rw [Set.ncard_eq_toFinset_card G.edgeSet hfinE]
  simp_rw [fun i : I ↦ Set.ncard_eq_toFinset_card (incidentEdges G (partO hT r t i.1)) (hfinEi i)]
  have hcard : ∀ i : I, ((hfinEi i).toFinset).card =
      ∑ e ∈ hfinE.toFinset, if e ∈ incidentEdges G (partO hT r t i.1) then 1 else 0 := by
    intro i
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext e
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨(mem_incidentEdges_iff.mp h).1, h⟩, fun h ↦ h.2⟩
  simp_rw [hcard]
  rw [Finset.sum_comm]
  calc
    ∑ e ∈ hfinE.toFinset, ∑ i : I, (if e ∈ incidentEdges G (partO hT r t i.1) then 1 else 0)
        ≤ ∑ _e ∈ hfinE.toFinset, 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
          induction e using Sym2.ind with
          | _ a b =>
            have hsub :
                (Finset.univ.filter fun i : I ↦ s(a, b) ∈ incidentEdges G (partO hT r t i.1)) ⊆
                (Finset.univ.filter fun i : I ↦ a ∈ partO hT r t i.1) ∪
                (Finset.univ.filter fun i : I ↦ b ∈ partO hT r t i.1) := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_incidentEdges_iff,
                Finset.mem_union] at hi ⊢
              obtain ⟨_, u, hu_mem, hu_O⟩ := hi
              rcases Sym2.mem_iff.mp hu_mem with rfl | rfl
              · exact Or.inl hu_O
              · exact Or.inr hu_O
            have hcard_one : ∀ u : V,
                (Finset.univ.filter fun i : I ↦ u ∈ partO hT r t i.1).card ≤ 1 := by
              intro u
              rw [Finset.card_le_one]
              intro i hi j hj
              by_contra hij
              exact Set.disjoint_left.mp (pairwise_disjoint_partO hT r t hij)
                (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
            calc
              (Finset.univ.filter fun i : I ↦ s(a, b) ∈ incidentEdges G (partO hT r t i.1)).card
                  ≤ ((Finset.univ.filter fun i : I ↦ a ∈ partO hT r t i.1) ∪
                      (Finset.univ.filter fun i : I ↦ b ∈ partO hT r t i.1)).card :=
                    Finset.card_le_card hsub
              _ ≤ (Finset.univ.filter fun i : I ↦ a ∈ partO hT r t i.1).card +
                    (Finset.univ.filter fun i : I ↦ b ∈ partO hT r t i.1).card :=
                    Finset.card_union_le _ _
              _ ≤ 1 + 1 := add_le_add (hcard_one a) (hcard_one b)
              _ = 2 := by norm_num
    _ = 2 * hfinE.toFinset.card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]

end ThreePartPartition

/-! ### 3-Approximation Inequality on $D_i$ and Lemma 3.1 -/

section SubproblemD

variable {V : Type*}

/-- Reversing a mapped walk coincides with mapping the reversed walk. -/
private theorem walk_mapLe_reverse {G H : SimpleGraph V} (hle : G ≤ H) {u v : V}
    (p : G.Walk u v) : (p.mapLe hle).reverse = p.reverse.mapLe hle := by
  induction p with
  | nil => rfl
  | cons hab q ih =>
    simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, SimpleGraph.Walk.reverse_cons,
      SimpleGraph.Walk.map_append, SimpleGraph.Walk.map_nil] at ih ⊢
    rw [ih]

/-- Core additive detour bound on $D_i$ (`main.tex:316-319` and `486-487`): for any $y \in D_i$,
$\delta(r, x_{i+1}, x_i) + \delta(x_{i+1}, y) \le \delta(r, y, x_i) + 2\delta(x_{i+1}, y)$. -/
theorem detour_via_child_le {G T : SimpleGraph V} {w : V → V → NNReal}
    {r t : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w)
    {i : ℕ} (hi : i < (hSPT.isTree.uniquePath r t).length)
    {y : V} (hy : y ∈ partD hSPT.isTree r t i) :
    wdistAvoid G w (pathVert hSPT.isTree r t i) r (pathVert hSPT.isTree r t (i + 1)) +
        wdist G w (pathVert hSPT.isTree r t (i + 1)) y ≤
      wdistAvoid G w (pathVert hSPT.isTree r t i) r y +
        2 * wdist G w (pathVert hSPT.isTree r t (i + 1)) y := by
  have hy_sec : y ∈ hSPT.isTree.sector r (pathVert hSPT.isTree r t (i + 1)) :=
    (mem_partD_iff hSPT.isTree hi).mp hy
  have hxi_out : pathVert hSPT.isTree r t i ∉
      hSPT.isTree.sector r (pathVert hSPT.isTree r t (i + 1)) := fun h ↦
    pathVert_not_mem_partD hSPT.isTree r t i ((mem_partD_iff hSPT.isTree hi).mpr h)
  have havoid_xy : wdistAvoid G w (pathVert hSPT.isTree r t i) y
      (pathVert hSPT.isTree r t (i + 1)) = wdist G w (pathVert hSPT.isTree r t (i + 1)) y := by
    rw [wdistAvoid_comm hw.symm]
    exact hSPT.wdistAvoid_eq_of_isAncestor_not_mem_sector hy_sec hxi_out
  calc
    wdistAvoid G w (pathVert hSPT.isTree r t i) r (pathVert hSPT.isTree r t (i + 1)) +
        wdist G w (pathVert hSPT.isTree r t (i + 1)) y
        ≤ (wdistAvoid G w (pathVert hSPT.isTree r t i) r y +
            wdistAvoid G w (pathVert hSPT.isTree r t i) y (pathVert hSPT.isTree r t (i + 1))) +
            wdist G w (pathVert hSPT.isTree r t (i + 1)) y :=
          add_le_add (wdistAvoid_triangle G w _ _ _ _) le_rfl
    _ = wdistAvoid G w (pathVert hSPT.isTree r t i) r y +
          (wdist G w (pathVert hSPT.isTree r t (i + 1)) y +
            wdist G w (pathVert hSPT.isTree r t (i + 1)) y) := by
          rw [havoid_xy, add_assoc]
    _ = wdistAvoid G w (pathVert hSPT.isTree r t i) r y +
          2 * wdist G w (pathVert hSPT.isTree r t (i + 1)) y := by
          rw [two_mul]

/-- 3-approximation bound for vertices in $D_i$ (`main.tex:316-321`):
$\delta(r, x_{i+1}, x_i) + \delta(x_{i+1}, y) \le 3 \delta(r, y, x_i)$. -/
theorem three_approx_partD {G T : SimpleGraph V} {w : V → V → NNReal}
    {r t : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w)
    {i : ℕ} (hi : i < (hSPT.isTree.uniquePath r t).length)
    {y : V} (hy : y ∈ partD hSPT.isTree r t i) :
    wdistAvoid G w (pathVert hSPT.isTree r t i) r (pathVert hSPT.isTree r t (i + 1)) +
        wdist G w (pathVert hSPT.isTree r t (i + 1)) y ≤
      3 * wdistAvoid G w (pathVert hSPT.isTree r t i) r y := by
  have hy_sec : y ∈ hSPT.isTree.sector r (pathVert hSPT.isTree r t (i + 1)) :=
    (mem_partD_iff hSPT.isTree hi).mp hy
  have hle_ry : wdist G w (pathVert hSPT.isTree r t (i + 1)) y ≤ wdist G w r y := by
    rw [← (hSPT.dist_eq_of_isAncestor hy_sec).2]
    exact le_add_self
  have hle_avoid : wdist G w r y ≤ wdistAvoid G w (pathVert hSPT.isTree r t i) r y :=
    wdist_le_wdistAvoid G w _ r y
  calc
    wdistAvoid G w (pathVert hSPT.isTree r t i) r (pathVert hSPT.isTree r t (i + 1)) +
        wdist G w (pathVert hSPT.isTree r t (i + 1)) y
        ≤ wdistAvoid G w (pathVert hSPT.isTree r t i) r y +
            2 * wdist G w (pathVert hSPT.isTree r t (i + 1)) y :=
          detour_via_child_le hSPT hw hi hy
    _ ≤ wdistAvoid G w (pathVert hSPT.isTree r t i) r y +
          2 * wdistAvoid G w (pathVert hSPT.isTree r t i) r y :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hle_ry.trans hle_avoid) zero_le)
    _ = 3 * wdistAvoid G w (pathVert hSPT.isTree r t i) r y := by
          have h3 : (3 : ℝ≥0∞) = 1 + 2 := by norm_num
          rw [h3, add_mul, one_mul]

/-- Reachability equivalence on $D_i$: `y ∈ D_i` is reachable from `r` avoiding `x_i` iff
`x_{i+1}` is reachable from `r` avoiding `x_i`. -/
theorem wdistAvoid_partD_ne_top_iff {G T : SimpleGraph V} {w : V → V → NNReal}
    {r t : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w)
    {i : ℕ} (hi : i < (hSPT.isTree.uniquePath r t).length)
    {y : V} (hy : y ∈ partD hSPT.isTree r t i) :
    wdistAvoid G w (pathVert hSPT.isTree r t i) r y ≠ ⊤ ↔
      wdistAvoid G w (pathVert hSPT.isTree r t i) r (pathVert hSPT.isTree r t (i + 1)) ≠ ⊤ := by
  have hy_sec : y ∈ hSPT.isTree.sector r (pathVert hSPT.isTree r t (i + 1)) :=
    (mem_partD_iff hSPT.isTree hi).mp hy
  have hxi_out : pathVert hSPT.isTree r t i ∉
      hSPT.isTree.sector r (pathVert hSPT.isTree r t (i + 1)) := fun h ↦
    pathVert_not_mem_partD hSPT.isTree r t i ((mem_partD_iff hSPT.isTree hi).mpr h)
  have hfin_xy : wdist G w (pathVert hSPT.isTree r t (i + 1)) y ≠ ⊤ :=
    (wdist_ne_top_iff w).mpr ((hSPT.isTree.connected _ _).mono hSPT.le)
  have havoid_xy : wdistAvoid G w (pathVert hSPT.isTree r t i)
      (pathVert hSPT.isTree r t (i + 1)) y = wdist G w (pathVert hSPT.isTree r t (i + 1)) y :=
    hSPT.wdistAvoid_eq_of_isAncestor_not_mem_sector hy_sec hxi_out
  constructor
  · intro hy_fin
    have hle := three_approx_partD hSPT hw hi hy
    have h3_fin : 3 * wdistAvoid G w (pathVert hSPT.isTree r t i) r y ≠ ⊤ :=
      ENNReal.mul_ne_top (by simp) hy_fin
    exact ne_top_of_le_ne_top h3_fin (le_self_add.trans hle)
  · intro hx_fin
    have htri := wdistAvoid_triangle G w (pathVert hSPT.isTree r t i) r
      (pathVert hSPT.isTree r t (i + 1)) y
    rw [havoid_xy] at htri
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx_fin, hfin_xy⟩) htri

/-- Weighted shortest-path distance in the subgraph of `G` induced by a vertex subset `S`. -/
noncomputable def wdistInduced (G : SimpleGraph V) (w : V → V → NNReal) (S : Set V)
    (u v : V) : ℝ≥0∞ :=
  ⨅ (p : G.Walk u v) (_ : ∀ a ∈ p.support, a ∈ S), (walkWeight w p : ℝ≥0∞)

theorem wdistInduced_le {G : SimpleGraph V} (w : V → V → NNReal) {S : Set V} {u v : V}
    (p : G.Walk u v) (hp : ∀ a ∈ p.support, a ∈ S) :
    wdistInduced G w S u v ≤ (walkWeight w p : ℝ≥0∞) :=
  iInf₂_le p hp

theorem le_wdistInduced {G : SimpleGraph V} {w : V → V → NNReal} {S : Set V} {u v : V} {d : ℝ≥0∞}
    (h : ∀ p : G.Walk u v, (∀ a ∈ p.support, a ∈ S) → d ≤ (walkWeight w p : ℝ≥0∞)) :
    d ≤ wdistInduced G w S u v :=
  le_iInf fun p ↦ le_iInf fun hp ↦ h p hp

theorem wdistInduced_triangle (G : SimpleGraph V) (w : V → V → NNReal) (S : Set V)
    (u v z : V) :
    wdistInduced G w S u z ≤ wdistInduced G w S u v + wdistInduced G w S v z := by
  refine ENNReal.le_iInf_add_iInf fun p q ↦ ?_
  refine ENNReal.le_iInf_add_iInf fun hp hq ↦ ?_
  have hpq : ∀ a ∈ (p.append q).support, a ∈ S := fun a ha ↦ by
    rcases (SimpleGraph.Walk.mem_support_append_iff p q).mp ha with h1 | h2
    · exact hp a h1
    · exact hq a h2
  simpa [walkWeight_append] using wdistInduced_le w (p.append q) hpq

theorem wdistInduced_ne_top_iff {G : SimpleGraph V} (w : V → V → NNReal) {S : Set V} {u v : V} :
    wdistInduced G w S u v ≠ ⊤ ↔ ∃ p : G.Walk u v, ∀ a ∈ p.support, a ∈ S := by
  constructor
  · intro h
    by_contra hno
    apply h
    simp only [wdistInduced, iInf_eq_top]
    intro p hp
    exact (hno ⟨p, hp⟩).elim
  · rintro ⟨p, hp⟩
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (wdistInduced_le w p hp)

/-- Attainment of finite `wdistInduced` by a simple path staying inside `S`. -/
theorem exists_path_walkWeight_eq_wdistInduced [Finite V] {G : SimpleGraph V}
    (w : V → V → NNReal) {S : Set V} {u v : V} (hfin : wdistInduced G w S u v ≠ ⊤) :
    ∃ p : G.Path u v, (∀ a ∈ p.1.support, a ∈ S) ∧
      (walkWeight w p.1 : ℝ≥0∞) = wdistInduced G w S u v := by
  classical
  have : Finite (G.Path u v) := by
    have : Fintype V := Fintype.ofFinite V
    -- Encode simple paths injectively by bounded-length vertex lists.
    let enc : G.Path u v → {l : List V // l.length ≤ Fintype.card V} := fun p ↦
      ⟨p.1.support, p.2.support_nodup.length_le_card⟩
    have hinj : Function.Injective enc := fun p q hpq ↦
      Subtype.ext (SimpleGraph.Walk.ext_support (congrArg Subtype.val hpq))
    let toVec : {l : List V // l.length ≤ Fintype.card V} →
        (Σ k : Fin (Fintype.card V + 1), Fin k.1 → V) := fun l ↦
      ⟨⟨l.1.length, Nat.lt_succ_of_le l.2⟩, fun i ↦ l.1[i.1]'i.2⟩
    have hvec_inj : Function.Injective toVec := fun l₁ l₂ h ↦ by
      apply Subtype.ext
      have hlen : l₁.1.length = l₂.1.length := congrArg (fun x ↦ x.1.1) h
      refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
      have h2 := congrArg (fun x : Σ k : Fin (Fintype.card V + 1), Fin k.1 → V ↦
        if hi : i < x.1.1 then some (x.2 ⟨i, hi⟩) else none) h
      simp only [toVec, hi₁, hi₂, ↓reduceDIte, Option.some.injEq] at h2
      exact h2
    exact Finite.of_injective (toVec ∘ enc) (hvec_inj.comp hinj)
  obtain ⟨q0, hq0⟩ := (wdistInduced_ne_top_iff w).mp hfin
  let Pset : Set (G.Path u v) := {p | ∀ a ∈ p.1.support, a ∈ S}
  have hPfin : Pset.Finite := Set.toFinite Pset
  have hPne : Pset.Nonempty :=
    ⟨⟨q0.bypass, q0.bypass_isPath⟩, fun a ha ↦
      hq0 a (SimpleGraph.Walk.support_bypass_subset_support q0 ha)⟩
  let Pf : Finset (G.Path u v) := hPfin.toFinset
  have hPfne : Pf.Nonempty := by
    obtain ⟨p0, hp0⟩ := hPne
    exact ⟨p0, hPfin.mem_toFinset.mpr hp0⟩
  obtain ⟨p, hpPf, hpmin⟩ := Pf.exists_min_image (fun q : G.Path u v ↦ walkWeight w q.1) hPfne
  have hpS : ∀ a ∈ p.1.support, a ∈ S := hPfin.mem_toFinset.mp hpPf
  refine ⟨p, hpS, le_antisymm ?_ (wdistInduced_le w p.1 hpS)⟩
  refine le_wdistInduced fun q hq ↦ ?_
  have hqb : (⟨q.bypass, q.bypass_isPath⟩ : G.Path u v) ∈ Pf := by
    rw [Set.Finite.mem_toFinset]
    exact fun a ha ↦ hq a (SimpleGraph.Walk.support_bypass_subset_support q ha)
  exact ENNReal.coe_le_coe.mpr ((hpmin _ hqb).trans (walkWeight_bypass_le w q))

/-- **Lemma 3.1 (`\label{obs-2}`, `main.tex:331-336`)**: When $x_i$ ($1 \le i < k$) fails and
$x_{i+1}$ remains reachable from $r$, there exists a shortest avoiding path
$\mathbf{P}(r, x_{i+1}, x_i)$ of the form $P_1 :: (y, z) :: P_2$ where $P_1$ is a shortest path
from $r$ to $y$ in $G[U_i \cup O_i]$, $(y, z) \in E$ crosses from $U_i \cup O_i$ into $D_i$, and
$P_2$ is the tree path in $D_i$ from $z$ to $x_{i+1}$. -/
theorem lemma_obs_2 [Finite V] {G T : SimpleGraph V} {w : V → V → NNReal}
    {r t : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w)
    {i : ℕ} (hi0 : 0 < i) (hi : i < (hSPT.isTree.uniquePath r t).length)
    (hfin : wdistAvoid G w (pathVert hSPT.isTree r t i) r (pathVert hSPT.isTree r t (i + 1)) ≠ ⊤) :
    ∃ (y z : V) (_ : y ∈ partU hSPT.isTree r t i ∪ partO hSPT.isTree r t i)
      (_ : z ∈ partD hSPT.isTree r t i) (hyz : G.Adj y z)
      (P₁ : G.Walk r y),
      (∀ a ∈ P₁.support, a ∈ partU hSPT.isTree r t i ∪ partO hSPT.isTree r t i) ∧
      (walkWeight w P₁ : ℝ≥0∞) =
        wdistInduced G w (partU hSPT.isTree r t i ∪ partO hSPT.isTree r t i) r y ∧
      (let P₂ := ((hSPT.isTree.uniquePath z (pathVert hSPT.isTree r t (i + 1))).mapLe hSPT.le)
       (∀ a ∈ P₂.support, a ∈ partD hSPT.isTree r t i) ∧
       pathVert hSPT.isTree r t i ∉ (P₁.append (SimpleGraph.Walk.cons hyz P₂)).support ∧
       (walkWeight w (P₁.append (SimpleGraph.Walk.cons hyz P₂)) : ℝ≥0∞) =
         wdistAvoid G w (pathVert hSPT.isTree r t i) r (pathVert hSPT.isTree r t (i + 1))) := by
  classical
  let xi := pathVert hSPT.isTree r t i
  let xn := pathVert hSPT.isTree r t (i + 1)
  let UO := partU hSPT.isTree r t i ∪ partO hSPT.isTree r t i
  let Di := partD hSPT.isTree r t i
  have hxi_ne_r : xi ≠ r := pathVert_ne_root_of_pos hSPT.isTree r t hi0 (le_of_lt hi)
  have hxn_Di : xn ∈ Di := (mem_partD_iff hSPT.isTree hi).mpr (hSPT.isTree.self_mem_sector r xn)
  have hxi_not_UO : xi ∉ UO := by
    rintro (hu | ho)
    · exact hu (hSPT.isTree.self_mem_sector r xi)
    · exact ho.2 (Or.inl rfl)
  have hxi_not_Di : xi ∉ Di := pathVert_not_mem_partD hSPT.isTree r t i
  have hUO_compl : ∀ v : V, v ≠ xi → v ∉ Di → v ∈ UO := fun v hne hnd ↦ by
    rcases mem_partU_or_eq_or_partD_or_partO hSPT.isTree r t i v with h | h | h | h
    · exact Or.inl h
    · exact (hne h).elim
    · exact (hnd h).elim
    · exact Or.inr h
  obtain ⟨p, hpxi, hpwt⟩ := exists_path_walkWeight_eq_wdistAvoid w hfin
  -- Find the first step along a walk entering `Di` from outside `Di`.
  have hex_first : ∀ {u v : V} (q : G.Walk u v), v ∈ Di → u ∉ Di → xi ∉ q.support →
      ∃ (y z : V) (hy : y ∈ UO) (hz : z ∈ Di) (hyz : G.Adj y z) (q₁ : G.Walk u y)
        (q₂ : G.Walk z v),
        (∀ a ∈ q₁.support, a ∈ UO) ∧
        walkWeight w q₁ + w y z + walkWeight w q₂ = walkWeight w q := by
    intro u v q hv hu hqxi
    induction q with
    | nil => exact (hu hv).elim
    | @cons a b _ hab q' ih =>
      have ha_ne : a ≠ xi := fun h ↦ hqxi (by simp [h])
      have ha_UO : a ∈ UO := hUO_compl a ha_ne hu
      have hq'xi : xi ∉ q'.support := fun h ↦ hqxi (by simp [h])
      by_cases hb : b ∈ Di
      · exact ⟨a, b, ha_UO, hb, hab, SimpleGraph.Walk.nil, q', fun v hv ↦ by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
          exact hv ▸ ha_UO, by simp⟩
      · obtain ⟨y, z, hy, hz, hyz, q₁, q₂, hq₁, hwt⟩ := ih hv hb hq'xi
        refine ⟨y, z, hy, hz, hyz, SimpleGraph.Walk.cons hab q₁, q₂, ?_, ?_⟩
        · intro s hs
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hs
          rcases hs with rfl | hs'
          · exact ha_UO
          · exact hq₁ s hs'
        · rw [walkWeight_cons, walkWeight_cons, ← hwt]
          abel
  have hr_not_Di : r ∉ Di := fun hr ↦
    not_mem_sector_root hSPT.isTree hxi_ne_r (partD_subset_sector hSPT.isTree r t i hr)
  obtain ⟨y, z, hy, hz, hyz, q₁, q₂, hq₁_UO, hsplit⟩ := hex_first p.1 hxn_Di hr_not_Di hpxi
  have hfin_y : wdistInduced G w UO r y ≠ ⊤ :=
    (wdistInduced_ne_top_iff w).mpr ⟨q₁, hq₁_UO⟩
  obtain ⟨P₁, hP₁_UO, hP₁_wt⟩ := exists_path_walkWeight_eq_wdistInduced w hfin_y
  have hz_sec : z ∈ hSPT.isTree.sector r xn := (mem_partD_iff hSPT.isTree hi).mp hz
  let P₂ : G.Walk z xn := (hSPT.isTree.uniquePath z xn).mapLe hSPT.le
  have hP₂_Di : ∀ a ∈ P₂.support, a ∈ Di := by
    intro a ha
    rw [SimpleGraph.Walk.support_mapLe_eq_support] at ha
    rw [← hSPT.isTree.uniquePath_reverse xn z, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at ha
    exact (mem_partD_iff hSPT.isTree hi).mpr (mem_sector_of_mem_uniquePath hSPT.isTree hz_sec ha)
  have hP₂_wt : (walkWeight w P₂ : ℝ≥0∞) = wdist G w xn z := by
    have hrev : P₂.reverse = (hSPT.isTree.uniquePath xn z).mapLe hSPT.le := by
      dsimp only [P₂]
      rw [walk_mapLe_reverse, hSPT.isTree.uniquePath_reverse]
    rw [← walkWeight_reverse hw.symm P₂, hrev]
    exact (hSPT.dist_eq_of_isAncestor hz_sec).1
  have hcomb_avoid : xi ∉ (P₁.1.append (SimpleGraph.Walk.cons hyz P₂)).support := by
    intro hmem
    rcases (SimpleGraph.Walk.mem_support_append_iff P₁.1 _).mp hmem with h1 | h2
    · exact hxi_not_UO (hP₁_UO xi h1)
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at h2
      rcases h2 with h2a | h2b
      · exact hxi_not_UO (h2a ▸ hy)
      · exact hxi_not_Di (hP₂_Di xi h2b)
  have hcomb_wt : (walkWeight w (P₁.1.append (SimpleGraph.Walk.cons hyz P₂)) : ℝ≥0∞) =
      wdistAvoid G w xi r xn := by
    refine le_antisymm ?_ (wdistAvoid_le w _ hcomb_avoid)
    have h1 : (walkWeight w P₁.1 : ℝ≥0∞) ≤ (walkWeight w q₁ : ℝ≥0∞) := by
      rw [hP₁_wt]; exact wdistInduced_le w q₁ hq₁_UO
    have h2 : (walkWeight w P₂ : ℝ≥0∞) ≤ (walkWeight w q₂ : ℝ≥0∞) := by
      rw [hP₂_wt, wdist_comm hw.symm]
      exact wdist_le w q₂
    calc
      (walkWeight w (P₁.1.append (SimpleGraph.Walk.cons hyz P₂)) : ℝ≥0∞)
          = (walkWeight w P₁.1 : ℝ≥0∞) + (w y z : ℝ≥0∞) + (walkWeight w P₂ : ℝ≥0∞) := by
            simp [add_assoc]
      _ ≤ (walkWeight w q₁ : ℝ≥0∞) + (w y z : ℝ≥0∞) + (walkWeight w q₂ : ℝ≥0∞) :=
            add_le_add (add_le_add h1 le_rfl) h2
      _ = (walkWeight w p.1 : ℝ≥0∞) := by
            rw [← ENNReal.coe_add, ← ENNReal.coe_add, hsplit]
      _ = wdistAvoid G w xi r xn := hpwt
  exact ⟨y, z, hy, hz, hyz, P₁.1, hP₁_UO, hP₁_wt, hP₂_Di, hcomb_avoid, hcomb_wt⟩

/-- Exact minimization formula for $\delta(r, x_{i+1}, x_i)$ (`main.tex:349-353`). -/
theorem wdistAvoid_next_eq_iInf [Finite V] {G T : SimpleGraph V} {w : V → V → NNReal}
    {r t : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w)
    {i : ℕ} (hi0 : 0 < i) (hi : i < (hSPT.isTree.uniquePath r t).length) :
    wdistAvoid G w (pathVert hSPT.isTree r t i) r (pathVert hSPT.isTree r t (i + 1)) =
      ⨅ (y : V) (_ : y ∈ partU hSPT.isTree r t i ∪ partO hSPT.isTree r t i)
        (z : V) (_ : z ∈ partD hSPT.isTree r t i) (_ : G.Adj y z),
        (wdistInduced G w (partU hSPT.isTree r t i ∪ partO hSPT.isTree r t i) r y +
          (w y z : ℝ≥0∞) + wdist G w (pathVert hSPT.isTree r t (i + 1)) z) := by
  let xi := pathVert hSPT.isTree r t i
  let xn := pathVert hSPT.isTree r t (i + 1)
  let UO := partU hSPT.isTree r t i ∪ partO hSPT.isTree r t i
  let Di := partD hSPT.isTree r t i
  have hxi_not_UO : xi ∉ UO := by
    rintro (hu | ho)
    · exact hu (hSPT.isTree.self_mem_sector r xi)
    · exact ho.2 (Or.inl rfl)
  have hxi_not_Di : xi ∉ Di := pathVert_not_mem_partD hSPT.isTree r t i
  refine le_antisymm ?_ ?_
  · refine le_iInf fun y ↦ le_iInf fun hy ↦ le_iInf fun z ↦ le_iInf fun hz ↦ le_iInf fun hyz ↦ ?_
    have hz_sec : z ∈ hSPT.isTree.sector r xn := (mem_partD_iff hSPT.isTree hi).mp hz
    have h1 : wdistAvoid G w xi r y ≤ wdistInduced G w UO r y :=
      le_wdistInduced fun p hp ↦ wdistAvoid_le w p (fun hx ↦ hxi_not_UO (hp xi hx))
    have hy_ne : y ≠ xi := fun h ↦ hxi_not_UO (h ▸ hy)
    have hz_ne : z ≠ xi := fun h ↦ hxi_not_Di (h ▸ hz)
    have h2 : wdistAvoid G w xi y z ≤ (w y z : ℝ≥0∞) :=
      wdistAvoid_le_of_adj w hyz hy_ne hz_ne
    have h3 : wdistAvoid G w xi z xn = wdist G w xn z := by
      rw [wdistAvoid_comm hw.symm]
      exact hSPT.wdistAvoid_eq_of_isAncestor_not_mem_sector hz_sec
        (fun h ↦ hxi_not_Di ((mem_partD_iff hSPT.isTree hi).mpr h))
    calc
      wdistAvoid G w xi r xn ≤ wdistAvoid G w xi r z + wdistAvoid G w xi z xn :=
        wdistAvoid_triangle G w xi r z xn
      _ ≤ (wdistAvoid G w xi r y + wdistAvoid G w xi y z) + wdistAvoid G w xi z xn :=
        add_le_add (wdistAvoid_triangle G w xi r y z) le_rfl
      _ ≤ wdistInduced G w UO r y + (w y z : ℝ≥0∞) + wdist G w xn z := by
        rw [h3]
        exact add_le_add (add_le_add h1 h2) le_rfl
  · by_cases hfin : wdistAvoid G w xi r xn = ⊤
    · rw [hfin]; exact le_top
    · obtain ⟨y, z, hy, hz, hyz, P₁, _, hP₁_wt, _, _, hcomb_wt⟩ :=
        lemma_obs_2 hSPT hw hi0 hi hfin
      have hz_sec : z ∈ hSPT.isTree.sector r xn := (mem_partD_iff hSPT.isTree hi).mp hz
      have hP₂_wt : (walkWeight w ((hSPT.isTree.uniquePath z xn).mapLe hSPT.le) : ℝ≥0∞) =
          wdist G w xn z := by
        have hrev : ((hSPT.isTree.uniquePath z xn).mapLe hSPT.le).reverse =
            (hSPT.isTree.uniquePath xn z).mapLe hSPT.le := by
          rw [walk_mapLe_reverse, hSPT.isTree.uniquePath_reverse]
        rw [← walkWeight_reverse hw.symm, hrev]
        exact (hSPT.dist_eq_of_isAncestor hz_sec).1
      calc
        ⨅ (y : V) (_ : y ∈ UO) (z : V) (_ : z ∈ Di) (_ : G.Adj y z),
            (wdistInduced G w UO r y + (w y z : ℝ≥0∞) + wdist G w xn z)
            ≤ wdistInduced G w UO r y + (w y z : ℝ≥0∞) + wdist G w xn z :=
          iInf₂_le_of_le y hy (iInf₂_le_of_le z hz (iInf_le _ hyz))
        _ = (walkWeight w (P₁.append
              (SimpleGraph.Walk.cons hyz ((hSPT.isTree.uniquePath z xn).mapLe hSPT.le))) : ℝ≥0∞) :=
          by rw [← hP₁_wt, ← hP₂_wt]; simp [add_assoc]
        _ = wdistAvoid G w xi r xn := hcomb_wt

end SubproblemD

end Papers.arxiv_1001_0824

end
