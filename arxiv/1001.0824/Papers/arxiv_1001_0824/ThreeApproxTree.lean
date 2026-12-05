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

public import Papers.arxiv_1001_0824.ThreeApproxPath

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Single-Source 3-Approximate Shortest Paths Avoiding Any Failed Vertex

This module formalizes Section 3.2 (`main.tex:433-463`) of Khanna and Baswana (`arXiv:1001.0824`):

- **Lemma 3.5 (`lemma_tree_partition`, `main.tex:436-445`)**:
  heavy-path decomposition of a rooted spanning tree $T_r$ into a root-to-leaf path $P$ and
  pairwise disjoint off-path subtrees $T_r(v_1), \dots, T_r(v_j)$ satisfying $|T_r(v_i)| < n / 2$
  (strictly `2 * (hT.sector r v_i).ncard < Fintype.card V`), $P \cup \bigcup_i T_r(v_i) = V$, and
  $P \cap T_r(v_i) = \emptyset$.
- **Theorem 3.6 (`TreeOracle`, `TreeOracle.queryWalk`, `theorem_tree_of_spt`, `theorem_tree`,
  `main.tex:456-463`)**: concrete recursive divide-and-conquer data
  structure built over $G_r(v_i)$ and `PathOracle` of size $O(n \log n)$ and preprocessing work
  $O(m \log n + n \log^2 n)$, answering 3-approximate shortest-path queries from $r$ to any
  $v \in V$ avoiding any failed vertex $x \in V$ (for arbitrary finite positively-weighted graphs,
  without requiring global connectivity).
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_1001_0824

/-! ### Lemma 3.5: Heavy-Path Tree Partition -/

section TreePartition

variable {V : Type*}

/-- Predicate characterizing vertices reached by following heavy children (maximizing subtree
size at every step from `r`). -/
def IsHeavyPathVertex {T : SimpleGraph V} (hT : T.IsTree) (r u : V) : Prop :=
  ∀ a c : V, hT.IsAncestor r a u → a ≠ u → hT.IsChild r a c →
    (hT.sector r c).ncard ≤ (hT.sector r (childToward hT r a u)).ncard

/-- If `u` is a heavy-path vertex and `c` is a maximum-size child of `u`, then `c` is also a
heavy-path vertex. -/
private theorem isHeavyPathVertex_of_max_child {T : SimpleGraph V} (hT : T.IsTree) {r u c : V}
    (hu : IsHeavyPathVertex hT r u) (huc : hT.IsChild r u c)
    (hmax : ∀ c' : V, hT.IsChild r u c' → (hT.sector r c').ncard ≤ (hT.sector r c).ncard) :
    IsHeavyPathVertex hT r c := by
  intro a c' hac hne hac'
  have ha_le : T.dist r a ≤ T.dist r u := by
    have hlt : T.dist r a < T.dist r c := hT.vertexLength_lt_of_isAncestor_ne hac hne
    have hdist_c : T.dist r c = T.dist r u + 1 := (hT.isChild_iff_adj_and_dist_eq.mp huc).2
    omega
  have hau : hT.IsAncestor r a u :=
    isAncestor_of_isAncestor_of_dist_le hT hac huc.isAncestor ha_le
  by_cases heq : a = u
  · subst heq
    have hct : childToward hT r a c = c := by
      have hch := isChild_childToward hT huc.isAncestor huc.ne
      have hdist_ct : T.dist r (childToward hT r a c) = T.dist r c := by
        rw [(hT.isChild_iff_adj_and_dist_eq.mp hch).2, (hT.isChild_iff_adj_and_dist_eq.mp huc).2]
      exact hT.isAncestor_antisymm (childToward_isAncestor hT)
        (isAncestor_of_isAncestor_of_dist_le hT (hT.isAncestor_refl r c)
          (childToward_isAncestor hT) (by omega))
    rw [hct]
    exact hmax c' hac'
  · have hct_eq : childToward hT r a c = childToward hT r a u := by
      have h1 : hT.IsAncestor r (childToward hT r a u) c :=
        hT.isAncestor_trans (childToward_isAncestor hT) huc.isAncestor
      have h2 : hT.IsAncestor r (childToward hT r a c) c := childToward_isAncestor hT
      have hd1 : T.dist r (childToward hT r a u) = T.dist r a + 1 :=
        (hT.isChild_iff_adj_and_dist_eq.mp (isChild_childToward hT hau heq)).2
      have hd2 : T.dist r (childToward hT r a c) = T.dist r a + 1 :=
        (hT.isChild_iff_adj_and_dist_eq.mp (isChild_childToward hT hac hne)).2
      exact hT.isAncestor_antisymm
        (isAncestor_of_isAncestor_of_dist_le hT h2 h1 (by omega))
        (isAncestor_of_isAncestor_of_dist_le hT h1 h2 (by omega))
    rw [hct_eq]
    exact hu a c' hau heq hac'

/-- Distinct children of the same parent have disjoint sectors. -/
private theorem disjoint_sector_of_isChild_ne {T : SimpleGraph V} (hT : T.IsTree) {r p c₁ c₂ : V}
    (hc₁ : hT.IsChild r p c₁) (hc₂ : hT.IsChild r p c₂) (hne : c₁ ≠ c₂) :
    Disjoint (hT.sector r c₁) (hT.sector r c₂) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  have hd1 : T.dist r c₁ = T.dist r p + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hc₁).2
  have hd2 : T.dist r c₂ = T.dist r p + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hc₂).2
  exact hne (hT.isAncestor_antisymm
    (isAncestor_of_isAncestor_of_dist_le hT hw₁ hw₂ (by omega))
    (isAncestor_of_isAncestor_of_dist_le hT hw₂ hw₁ (by omega)))

/-- **Lemma 3.5 (`\label{tree-partition}`, `main.tex:436-445`)**: In any finite rooted tree
$(T, r)$, there exists a root-to-leaf path $P = \mathbf{P}(r, t)$ and a finite collection `roots`
of off-path children of vertices on $P$ whose subtrees $T_r(v)$ (`v ∈ roots`) are pairwise
disjoint, disjoint from $P$, cover $V \setminus P$, and satisfy $|T_r(v)| < n / 2$ (strictly
`2 * (hT.sector r v).ncard < Fintype.card V`) for every $v \in \mathrm{roots}$. -/
theorem lemma_tree_partition [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∃ (t : V) (roots : Finset V),
      (∀ v ∈ roots, v ≠ r) ∧
      (∀ v ∈ roots, 2 * (hT.sector r v).ncard < Fintype.card V) ∧
      (∀ v ∈ roots, Disjoint (hT.sector r v) {w | w ∈ (hT.uniquePath r t).support}) ∧
      (roots : Set V).Pairwise (fun u v ↦ Disjoint (hT.sector r u) (hT.sector r v)) ∧
      (∀ w : V, w ∈ (hT.uniquePath r t).support ∨ ∃ v ∈ roots, w ∈ hT.sector r v) := by
  classical
  let H : Finset V := Finset.univ.filter fun u ↦ IsHeavyPathVertex hT r u
  have hrH : r ∈ H := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ r, fun a _ har hne _ ↦ ?_⟩
    exact (hne (hT.isAncestor_antisymm har (hT.isAncestor_root r a))).elim
  obtain ⟨t, htH, htmax⟩ := H.exists_max_image (fun u ↦ T.dist r u) ⟨r, hrH⟩
  have htheavy : IsHeavyPathVertex hT r t := (Finset.mem_filter.mp htH).2
  -- Step 1: `t` is a leaf (has no children).
  have ht_leaf : ∀ c : V, ¬ hT.IsChild r t c := by
    intro c htc
    let ch := Finset.univ.filter fun c' ↦ hT.IsChild r t c'
    have hch_ne : ch.Nonempty := ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, htc⟩⟩
    obtain ⟨c0, hc0, hc0_max⟩ := ch.exists_max_image (fun c' ↦ (hT.sector r c').ncard) hch_ne
    have htc0 : hT.IsChild r t c0 := (Finset.mem_filter.mp hc0).2
    have hc0_heavy : IsHeavyPathVertex hT r c0 :=
      isHeavyPathVertex_of_max_child hT htheavy htc0 fun c' hc' ↦
        hc0_max c' (Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'⟩)
    have hc0_H : c0 ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ c0, hc0_heavy⟩
    have hle := htmax c0 hc0_H
    have hdist : T.dist r c0 = T.dist r t + 1 := (hT.isChild_iff_adj_and_dist_eq.mp htc0).2
    omega
  -- Step 2: Off-path children of vertices on `P = uniquePath r t`.
  let roots : Finset V := Finset.univ.filter fun v ↦
    v ∉ (hT.uniquePath r t).support ∧ ∃ p ∈ (hT.uniquePath r t).support, hT.IsChild r p v
  refine ⟨t, roots, ?_, ?_, ?_, ?_, ?_⟩
  · -- Every `v ∈ roots` differs from `r`.
    intro v hv
    obtain ⟨_, p, _, hpv⟩ := (Finset.mem_filter.mp hv).2
    intro hvr
    have hd := (hT.isChild_iff_adj_and_dist_eq.mp hpv).2
    rw [hvr, SimpleGraph.dist_self] at hd
    omega
  · -- Strictly half-size bound: `2 * |T_r(v)| < n`.
    intro v hv
    obtain ⟨hv_out, p, hpP, hpv⟩ := (Finset.mem_filter.mp hv).2
    have hpt : p ≠ t := fun h ↦ ht_leaf v (h ▸ hpv)
    let c := childToward hT r p t
    have hpc : hT.IsChild r p c := isChild_childToward hT hpP hpt
    have hcP : c ∈ (hT.uniquePath r t).support := childToward_isAncestor hT
    have hvc : v ≠ c := fun h ↦ hv_out (h ▸ hcP)
    have hle_sz : (hT.sector r v).ncard ≤ (hT.sector r c).ncard := htheavy p v hpP hpt hpv
    have hfin_v : (hT.sector r v).Finite := Set.toFinite _
    have hfin_c : (hT.sector r c).Finite := Set.toFinite _
    have hdisj_vc : Disjoint hfin_v.toFinset hfin_c.toFinset := by
      rw [Finset.disjoint_left]
      intro w hwv hwc
      exact Set.disjoint_left.mp (disjoint_sector_of_isChild_ne hT hpv hpc hvc)
        (hfin_v.mem_toFinset.mp hwv) (hfin_c.mem_toFinset.mp hwc)
    have hp_not_v : p ∉ hfin_v.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact hT.notMem_sector_of_isChild hpv
    have hp_not_c : p ∉ hfin_c.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact hT.notMem_sector_of_isChild hpc
    have hp_not_u : p ∉ hfin_v.toFinset ∪ hfin_c.toFinset := by
      rw [Finset.mem_union]
      rintro (h | h)
      · exact hp_not_v h
      · exact hp_not_c h
    have hcard_union : (insert p (hfin_v.toFinset ∪ hfin_c.toFinset)).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hp_not_u,
      Finset.card_union_of_disjoint hdisj_vc,
      ← Set.ncard_eq_toFinset_card _ hfin_v, ← Set.ncard_eq_toFinset_card _ hfin_c] at hcard_union
    omega
  · -- Each `T_r(v)` is disjoint from `P`.
    intro v hv
    obtain ⟨hv_out, _, _, _⟩ := (Finset.mem_filter.mp hv).2
    rw [Set.disjoint_left]
    intro w hwv hwP
    exact hv_out (hT.isAncestor_trans hwv hwP)
  · -- Subtrees `T_r(u)` and `T_r(v)` for distinct `u, v ∈ roots` are disjoint.
    intro u hu v hv huv
    obtain ⟨hu_out, pu, hpuP, hpuu⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hv_out, pv, hpvP, hpvv⟩ := (Finset.mem_filter.mp hv).2
    rw [Set.disjoint_left]
    intro w hwu hwv
    rcases le_total (T.dist r u) (T.dist r v) with hle | hle
    · have huv_anc : hT.IsAncestor r u v := isAncestor_of_isAncestor_of_dist_le hT hwu hwv hle
      have hlt : T.dist r u < T.dist r v := hT.vertexLength_lt_of_isAncestor_ne huv_anc huv
      have hdv : T.dist r v = T.dist r pv + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hpvv).2
      have hupv : hT.IsAncestor r u pv :=
        isAncestor_of_isAncestor_of_dist_le hT huv_anc hpvv.isAncestor (by omega)
      exact hu_out (hT.isAncestor_trans hupv hpvP)
    · have hvu_anc : hT.IsAncestor r v u := isAncestor_of_isAncestor_of_dist_le hT hwv hwu hle
      have hlt : T.dist r v < T.dist r u :=
        hT.vertexLength_lt_of_isAncestor_ne hvu_anc (Ne.symm huv)
      have hdu : T.dist r u = T.dist r pu + 1 := (hT.isChild_iff_adj_and_dist_eq.mp hpuu).2
      have hvpu : hT.IsAncestor r v pu :=
        isAncestor_of_isAncestor_of_dist_le hT hvu_anc hpuu.isAncestor (by omega)
      exact hv_out (hT.isAncestor_trans hvpu hpuP)
  · -- Covering: every vertex lies on `P` or in `T_r(v)` for some `v ∈ roots`.
    intro w
    by_cases hwP : w ∈ (hT.uniquePath r t).support
    · exact Or.inl hwP
    · right
      let p := lca hT r w t
      have hpw : hT.IsAncestor r p w := lca_isAncestor_left hT r w t
      have hpP : p ∈ (hT.uniquePath r t).support := lca_isAncestor_right hT r w t
      have hne : p ≠ w := fun h ↦ hwP (h ▸ hpP)
      let v := childToward hT r p w
      have hpv : hT.IsChild r p v := isChild_childToward hT hpw hne
      have hvw : hT.IsAncestor r v w := childToward_isAncestor hT
      have hv_out : v ∉ (hT.uniquePath r t).support := by
        intro hvP
        have hvp : hT.IsAncestor r v p := (isAncestor_lca_iff hT).mpr ⟨hvw, hvP⟩
        exact hpv.ne (hT.isAncestor_antisymm hpv.isAncestor hvp)
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_out, p, hpP, hpv⟩, hvw⟩

end TreePartition

/-! ### Edge Counting Across Recursive Subproblems -/

section InternalEdgeCounting

variable {V : Type*}

/-- Non-root edges of `G`: edges with neither endpoint equal to `r`. -/
def internalEdges (G : SimpleGraph V) (r : V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | r ∉ e}

/-- Total edges of `G` are at most internal (non-root) edges plus `|V| - 1` root edges. -/
private theorem ncard_edgeSet_le_internalEdges_add [Fintype V] (G : SimpleGraph V) (r : V) :
    G.edgeSet.ncard ≤ (internalEdges G r).ncard + (Fintype.card V - 1) := by
  classical
  let E_all : Finset (Sym2 V) := (Set.toFinite G.edgeSet).toFinset
  let E_int : Finset (Sym2 V) := (Set.toFinite (internalEdges G r)).toFinset
  let E_root : Finset (Sym2 V) := E_all.filter fun e ↦ r ∈ e
  have hsub : E_all ⊆ E_int ∪ E_root := by
    intro e he
    by_cases hr : r ∈ e
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hr⟩)
    · refine Finset.mem_union_left _ ?_
      rw [Set.Finite.mem_toFinset]
      exact ⟨(Set.toFinite G.edgeSet).mem_toFinset.mp he, hr⟩
  have hroot_le : E_root.card ≤ (Finset.univ.erase r).card := by
    let f : Sym2 V → V := fun e ↦
      if h : ∃ u : V, u ≠ r ∧ e = s(r, u) then Classical.choose h else r
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro e he
      have heG : e ∈ G.edgeSet :=
        (Set.toFinite G.edgeSet).mem_toFinset.mp (Finset.mem_filter.mp he).1
      have hre : r ∈ e := (Finset.mem_filter.mp he).2
      have hex : ∃ u : V, u ≠ r ∧ e = s(r, u) := by
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := heG
          rcases Sym2.mem_iff.mp hre with rfl | rfl
          · exact ⟨b, hab.ne.symm, rfl⟩
          · exact ⟨a, hab.ne, Sym2.eq_swap⟩
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, f, hex, ↓reduceDIte]
      exact (Classical.choose_spec hex).1
    · intro e₁ he₁ e₂ he₂ hfeq
      have hex : ∀ e ∈ E_root, ∃ u : V, u ≠ r ∧ e = s(r, u) := fun e he ↦ by
        have heG : e ∈ G.edgeSet :=
          (Set.toFinite G.edgeSet).mem_toFinset.mp (Finset.mem_filter.mp he).1
        have hre : r ∈ e := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := heG
          rcases Sym2.mem_iff.mp hre with rfl | rfl
          · exact ⟨b, hab.ne.symm, rfl⟩
          · exact ⟨a, hab.ne, Sym2.eq_swap⟩
      have h1 := hex e₁ he₁
      have h2 := hex e₂ he₂
      simp only [f, h1, h2, ↓reduceDIte] at hfeq
      rw [(Classical.choose_spec h1).2, (Classical.choose_spec h2).2, hfeq]
  have hcard_erase : (Finset.univ.erase r).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
  rw [Set.ncard_eq_toFinset_card G.edgeSet (Set.toFinite _),
    Set.ncard_eq_toFinset_card (internalEdges G r) (Set.toFinite _)]
  calc
    E_all.card ≤ (E_int ∪ E_root).card := Finset.card_le_card hsub
    _ ≤ E_int.card + E_root.card := Finset.card_union_le _ _
    _ ≤ E_int.card + (Fintype.card V - 1) := by omega

/-- Internal edges of `augGraph G hT r x` inject into edges of `G` with both endpoints in
`hT.sector r x`. -/
private theorem ncard_internalEdges_augGraph_le [Finite V] {G T : SimpleGraph V} (hT : T.IsTree)
    {r x : V} :
    (internalEdges (augGraph G hT r x) ⟨r, Or.inr rfl⟩).ncard ≤
      ({e ∈ G.edgeSet | ∀ u ∈ e, u ∈ hT.sector r x}).ncard := by
  classical
  have hfin1 : (internalEdges (augGraph G hT r x) ⟨r, Or.inr rfl⟩).Finite := Set.toFinite _
  have hfin2 : ({e ∈ G.edgeSet | ∀ u ∈ e, u ∈ hT.sector r x}).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin1, Set.ncard_eq_toFinset_card _ hfin2]
  refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val) ?_ ?_
  · intro e he
    obtain ⟨heG, hr_not⟩ := hfin1.mem_toFinset.mp he
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    induction e using Sym2.ind with
    | _ a b =>
      have hab : (augGraph G hT r x).Adj a b := heG
      rw [augGraph_adj_iff] at hab
      have ha_ne : a.1 ≠ r := fun h ↦ hr_not (by
        rw [Sym2.mem_iff]; exact Or.inl (Subtype.ext h.symm))
      have hb_ne : b.1 ≠ r := fun h ↦ hr_not (by
        rw [Sym2.mem_iff]; exact Or.inr (Subtype.ext h.symm))
      rcases hab with ⟨ha, hb, hG⟩ | ⟨har, _, _, _⟩ | ⟨hbr, _, _, _⟩
      · refine ⟨hG, fun u hu ↦ ?_⟩
        change u ∈ s(a.1, b.1) at hu
        rw [Sym2.mem_iff] at hu
        rcases hu with rfl | rfl
        · exact ha
        · exact hb
      · exact (ha_ne har).elim
      · exact (hb_ne hbr).elim
  · intro e₁ _ e₂ _ hmap
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        change s(a₁.1, b₁.1) = s(a₂.1, b₂.1) at hmap
        rw [Sym2.eq_iff] at hmap ⊢
        rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩

/-- Summing internal edges of `augGraph G hT r v` over pairwise disjoint off-path subtrees is at
most `(internalEdges G r).ncard`. -/
private theorem sum_ncard_internalEdges_augGraph_le [Finite V] {G T : SimpleGraph V}
    (hT : T.IsTree) {r : V} {roots : Finset V}
    (hroots_ne : ∀ v ∈ roots, v ≠ r)
    (hdisj : (roots : Set V).Pairwise (fun u v ↦ Disjoint (hT.sector r u) (hT.sector r v))) :
    ∑ v ∈ roots, (internalEdges (augGraph G hT r v) ⟨r, Or.inr rfl⟩).ncard ≤
      (internalEdges G r).ncard := by
  classical
  have hle_each : ∀ v ∈ roots,
      (internalEdges (augGraph G hT r v) ⟨r, Or.inr rfl⟩).ncard ≤
        ({e ∈ G.edgeSet | ∀ u ∈ e, u ∈ hT.sector r v}).ncard :=
    fun _ _ ↦ ncard_internalEdges_augGraph_le hT
  have hfin_int : (internalEdges G r).Finite := Set.toFinite _
  have hfin_s : ∀ v : V, ({e ∈ G.edgeSet | ∀ u ∈ e, u ∈ hT.sector r v}).Finite :=
    fun _ ↦ Set.toFinite _
  calc
    ∑ v ∈ roots, (internalEdges (augGraph G hT r v) ⟨r, Or.inr rfl⟩).ncard
        ≤ ∑ v ∈ roots, ({e ∈ G.edgeSet | ∀ u ∈ e, u ∈ hT.sector r v}).ncard :=
          Finset.sum_le_sum hle_each
    _ = ∑ v ∈ roots, (hfin_s v).toFinset.card := by
          refine Finset.sum_congr rfl fun v _ ↦ Set.ncard_eq_toFinset_card _ (hfin_s v)
    _ = (roots.biUnion fun v ↦ (hfin_s v).toFinset).card := by
          rw [Finset.card_biUnion]
          intro u hu v hv huv
          change Disjoint (hfin_s u).toFinset (hfin_s v).toFinset
          rw [Finset.disjoint_left]
          intro e heu hev
          have h1 := ((hfin_s u).mem_toFinset.mp heu).2
          have h2 := ((hfin_s v).mem_toFinset.mp hev).2
          induction e using Sym2.ind with
          | _ a _ =>
            exact Set.disjoint_left.mp (hdisj hu hv huv) (h1 a (by simp)) (h2 a (by simp))
    _ ≤ hfin_int.toFinset.card := by
          refine Finset.card_le_card fun e he ↦ ?_
          obtain ⟨v, hv, hev⟩ := Finset.mem_biUnion.mp he
          obtain ⟨heG, hall⟩ := (hfin_s v).mem_toFinset.mp hev
          rw [Set.Finite.mem_toFinset]
          exact ⟨heG, fun hr ↦ not_mem_sector_root hT (hroots_ne v hv) (hall r hr)⟩
    _ = (internalEdges G r).ncard := (Set.ncard_eq_toFinset_card _ hfin_int).symm

/-- Cardinality of `AugVert hT r x` when `x ≠ r` equals `|T_r(x)| + 1`. -/
private theorem card_augVert_eq [Finite V] {T : SimpleGraph V} (hT : T.IsTree) {r x : V}
    (hx : x ≠ r) (inst : Fintype (AugVert hT r x)) :
    @Fintype.card (AugVert hT r x) inst = (hT.sector r x).ncard + 1 := by
  classical
  have hfin : (hT.sector r x).Finite := Set.toFinite _
  have hfin_u : (hT.sector r x ∪ {r}).Finite := Set.toFinite _
  have hcard_eq : @Fintype.card (AugVert hT r x) inst = hfin_u.toFinset.card := by
    rw [Fintype.card_congr (Equiv.refl _)]
    have heq : (Finset.univ : Finset (AugVert hT r x)).map
        ⟨Subtype.val, Subtype.val_injective⟩ = hfin_u.toFinset := by
      ext v
      simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
        Set.Finite.mem_toFinset, Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hv ↦ ⟨⟨v, hv⟩, rfl⟩⟩
    rw [← heq, Finset.card_map, Finset.card_univ]
  rw [hcard_eq]
  have hto : hfin_u.toFinset = insert r hfin.toFinset := by
    ext v
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_singleton_iff, Finset.mem_insert]
    exact or_comm
  rw [hto, Finset.card_insert_of_notMem (by
    rw [Set.Finite.mem_toFinset]; exact not_mem_sector_root hT hx),
    ← Set.ncard_eq_toFinset_card _ hfin]

end InternalEdgeCounting

/-! ### Recursive `TreeOracle` and Theorem 3.6 -/

section TreeOracleSection

universe u

variable {V : Type u}

/-- Concrete recursive divide-and-conquer data structure for Theorem 3.6 (`\label{tree-theorem}`,
`main.tex:456-463`): stores a heavy path `P = P(r, t)` and its `PathOracle`, together with
recursive `TreeOracle` instances on each augmented off-path subgraph $G_r(v_i)$ (`v_i ∈ roots`). -/
inductive TreeOracle :
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → V → NNReal)
      (r : V) (T : SimpleGraph V), IsShortestPathTree G w r T → IsPosWeight G w → Type (u + 1) where
  | mk {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → V → NNReal}
      {r : V} {T : SimpleGraph V} {hSPT : IsShortestPathTree G w r T} {hw : IsPosWeight G w}
      (t : V)
      (pathOracle : PathOracle G w r t T hSPT)
      (roots : Finset V)
      (hroots_ne : ∀ v ∈ roots, v ≠ r)
      (hroots_disj : (roots : Set V).Pairwise
        (fun u v ↦ Disjoint (hSPT.isTree.sector r u) (hSPT.isTree.sector r v)))
      (hroots_cover : ∀ w : V, w ∈ (hSPT.isTree.uniquePath r t).support ∨
        ∃ v ∈ roots, w ∈ hSPT.isTree.sector r v)
      (instChild : ∀ v : V, Fintype (AugVert hSPT.isTree r v))
      (children : ∀ (v : V) (hv : v ∈ roots),
        @TreeOracle (AugVert hSPT.isTree r v) (instChild v)
          (augGraph G hSPT.isTree r v) (augWeight G w hSPT.isTree r v)
          ⟨r, Or.inr rfl⟩ (augTree hSPT.isTree r v)
          (isShortestPathTree_augTree hSPT hw (hroots_ne v hv))
          (isPosWeight_augWeight hSPT.isTree hw (hroots_ne v hv))) :
      TreeOracle G w r T hSPT hw

/-- Recursion depth of a `TreeOracle`. -/
noncomputable def TreeOracle.depth {V : Type u} [Fintype V] {G : SimpleGraph V}
    {w : V → V → NNReal} {r : V} {T : SimpleGraph V}
    {hSPT : IsShortestPathTree G w r T} {hw : IsPosWeight G w} :
    TreeOracle G w r T hSPT hw → ℕ
  | .mk _ _ roots _ _ _ _ children =>
    1 + roots.attach.sup (fun v ↦ (children v.1 v.2).depth)

/-- Total word count stored across a `TreeOracle` and all its recursive sub-oracles. -/
noncomputable def TreeOracle.spaceWords {V : Type u} [Fintype V] {G : SimpleGraph V}
    {w : V → V → NNReal} {r : V} {T : SimpleGraph V} {hSPT : IsShortestPathTree G w r T}
    {hw : IsPosWeight G w} : TreeOracle G w r T hSPT hw → ℕ
  | .mk _ pathOracle roots _ _ _ _ children =>
    pathOracle.spaceWords + ∑ v ∈ roots.attach, (children v.1 v.2).spaceWords

/-- Total preprocessing operation count across a `TreeOracle` (Lemma 3.5 partition, `PathOracle`
construction, building $G_r(v_i)$, and recursive calls). -/
noncomputable def TreeOracle.preprocessWork {V : Type u} [Fintype V] {G : SimpleGraph V}
    {w : V → V → NNReal} {r : V} {T : SimpleGraph V} {hSPT : IsShortestPathTree G w r T}
    {hw : IsPosWeight G w} : TreeOracle G w r T hSPT hw → ℕ
  | .mk _ pathOracle roots _ _ _ _ children =>
    pathOracle.preprocessWork + G.edgeSet.ncard + 2 * Fintype.card V +
      ∑ v ∈ roots.attach, (children v.1 v.2).preprocessWork

/-- Query answering algorithm for Theorem 3.6 (`main.tex:447-463`):
- If `x ∈ P`, delegate directly to `pathOracle.queryWalk`.
- Otherwise `x ∈ T_r(u)` for a unique `u ∈ roots`:
  - if `v ∉ T_r(u)`, return the exact shortest-path tree walk from `r` to `v`;
  - if `v ∈ T_r(u)`, query `children u hu` in $G_r(u)$ and expand the returned avoiding walk back
    to `G`. -/
noncomputable def TreeOracle.queryWalk {V : Type u} [Fintype V] {G : SimpleGraph V}
    {w : V → V → NNReal} {r : V} {T : SimpleGraph V} {hSPT : IsShortestPathTree G w r T}
    {hw : IsPosWeight G w} :
    TreeOracle G w r T hSPT hw → (v : V) → V → Option (G.Walk r v) := fun O v x ↦ by
  classical
  exact match O with
  | .mk t pathOracle roots hne _ hcover _ children =>
    if hxP : x ∈ (hSPT.isTree.uniquePath r t).support then
      let hlt : T.dist r x < pathOracle.pathLen + 1 := by
        rw [pathOracle.pathLen_eq, hSPT.isTree.uniquePath_length_eq_dist r t]
        exact Nat.lt_succ_of_le (hSPT.isTree.vertexLength_le_of_isAncestor hxP)
      pathOracle.queryWalk v ⟨T.dist r x, hlt⟩
    else
      let hex : ∃ u ∈ roots, x ∈ hSPT.isTree.sector r u := (hcover x).resolve_left hxP
      let u := Classical.choose hex
      let hu : u ∈ roots := (Classical.choose_spec hex).1
      let hxu : x ∈ hSPT.isTree.sector r u := (Classical.choose_spec hex).2
      if hvu : v ∈ hSPT.isTree.sector r u then
        match (children u hu).queryWalk ⟨v, Or.inl hvu⟩ ⟨x, Or.inl hxu⟩ with
        | none => none
        | some q =>
          if hqz : (⟨x, Or.inl hxu⟩ : AugVert hSPT.isTree r u) ∉ q.support then
            some (Classical.choose (exists_expandAugWalk hSPT hw (hne u hu) hvu hxu q hqz))
          else none
      else
        some ((hSPT.isTree.uniquePath r v).mapLe hSPT.le)

/-- Strong induction helper building `TreeOracle` for any connected graph of cardinality `≤ n`
with sharp recurrence bounds in terms of non-root vertex count `N = |V| - 1` and internal edges. -/
private theorem exists_treeOracle_aux : ∀ (n : ℕ) {V : Type u} [Fintype V]
    {G T : SimpleGraph V} {w : V → V → NNReal} {r : V}
    (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w),
    Fintype.card V ≤ n →
    ∃ O : TreeOracle G w r T hSPT hw,
      O.depth ≤ Nat.log 2 (Fintype.card V - 1) + 1 ∧
      O.spaceWords ≤
        (if Fintype.card V ≤ 1 then 10
         else 20 * (Fintype.card V - 1) * (Nat.log 2 (Fintype.card V - 1) + 1)) ∧
      O.preprocessWork ≤
        (if Fintype.card V ≤ 1 then 4
         else 4 * (internalEdges G r).ncard * (Nat.log 2 (Fintype.card V - 1) + 1) +
           20 * (Fintype.card V - 1) * (Nat.log 2 (Fintype.card V - 1) + 1) ^ 2) ∧
      ∀ v x : V,
        (O.queryWalk v x = none ↔ wdistAvoid G w x r v = ⊤) ∧
        (∀ p : G.Walk r v, O.queryWalk v x = some p →
          x ∉ p.support ∧ (walkWeight w p : ℝ≥0∞) ≤ 3 * wdistAvoid G w x r v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G T w r hSPT hw hcard_le
    classical
    obtain ⟨t, roots, hroots_ne, hroots_half, hroots_disjP, hroots_disj, hroots_cover⟩ :=
      lemma_tree_partition hSPT.isTree r
    obtain ⟨PO, hPO_sp, hPO_wk, hPO_q⟩ := theorem_path hSPT hw (t := t)
    let instChild : ∀ v : V, Fintype (AugVert hSPT.isTree r v) := fun _ ↦ Fintype.ofFinite _
    -- Build recursive sub-oracles for every `v ∈ roots`.
    have hchild_ex : ∀ (v : V) (hv : v ∈ roots),
        ∃ Oc : @TreeOracle (AugVert hSPT.isTree r v) (instChild v)
          (augGraph G hSPT.isTree r v) (augWeight G w hSPT.isTree r v)
          ⟨r, Or.inr rfl⟩ (augTree hSPT.isTree r v)
          (isShortestPathTree_augTree hSPT hw (hroots_ne v hv))
          (isPosWeight_augWeight hSPT.isTree hw (hroots_ne v hv)),
          Oc.depth ≤ Nat.log 2 ((hSPT.isTree.sector r v).ncard) + 1 ∧
          Oc.spaceWords ≤
            20 * (hSPT.isTree.sector r v).ncard *
              (Nat.log 2 ((hSPT.isTree.sector r v).ncard) + 1) ∧
          Oc.preprocessWork ≤
            4 * (internalEdges (augGraph G hSPT.isTree r v) ⟨r, Or.inr rfl⟩).ncard *
                (Nat.log 2 ((hSPT.isTree.sector r v).ncard) + 1) +
              20 * (hSPT.isTree.sector r v).ncard *
                (Nat.log 2 ((hSPT.isTree.sector r v).ncard) + 1) ^ 2 ∧
          ∀ a b : AugVert hSPT.isTree r v,
            (Oc.queryWalk a b = none ↔
              wdistAvoid (augGraph G hSPT.isTree r v) (augWeight G w hSPT.isTree r v)
                b ⟨r, Or.inr rfl⟩ a = ⊤) ∧
            (∀ q, Oc.queryWalk a b = some q →
              b ∉ q.support ∧
              (walkWeight (augWeight G w hSPT.isTree r v) q : ℝ≥0∞) ≤
                3 * wdistAvoid (augGraph G hSPT.isTree r v) (augWeight G w hSPT.isTree r v)
                  b ⟨r, Or.inr rfl⟩ a) := by
      intro v hv
      have hcard_c : @Fintype.card (AugVert hSPT.isTree r v) (instChild v) =
          (hSPT.isTree.sector r v).ncard + 1 :=
        card_augVert_eq hSPT.isTree (hroots_ne v hv) (instChild v)
      have hsec_pos : 1 ≤ (hSPT.isTree.sector r v).ncard := by
        have hmem : v ∈ hSPT.isTree.sector r v := hSPT.isTree.self_mem_sector r v
        exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v, hmem⟩
      have hhalf : 2 * (hSPT.isTree.sector r v).ncard < Fintype.card V := hroots_half v hv
      have hcard_lt : @Fintype.card (AugVert hSPT.isTree r v) (instChild v) < n := by omega
      obtain ⟨Oc, hdep, hsp, hwk, hq⟩ := @ih (@Fintype.card (AugVert hSPT.isTree r v) (instChild v))
        hcard_lt (AugVert hSPT.isTree r v) (instChild v)
        (augGraph G hSPT.isTree r v) (augTree hSPT.isTree r v)
        (augWeight G w hSPT.isTree r v) ⟨r, Or.inr rfl⟩
        (isShortestPathTree_augTree hSPT hw (hroots_ne v hv))
        (isPosWeight_augWeight hSPT.isTree hw (hroots_ne v hv)) le_rfl
      have hsub1 : @Fintype.card (AugVert hSPT.isTree r v) (instChild v) - 1 =
          (hSPT.isTree.sector r v).ncard := by omega
      have hgt1 : ¬ @Fintype.card (AugVert hSPT.isTree r v) (instChild v) ≤ 1 := by omega
      rw [hsub1] at hdep hsp hwk
      simp only [hgt1, ↓reduceIte] at hsp hwk
      exact ⟨Oc, hdep, hsp, hwk, hq⟩
    let children : ∀ (v : V) (hv : v ∈ roots),
        @TreeOracle (AugVert hSPT.isTree r v) (instChild v)
          (augGraph G hSPT.isTree r v) (augWeight G w hSPT.isTree r v)
          ⟨r, Or.inr rfl⟩ (augTree hSPT.isTree r v)
          (isShortestPathTree_augTree hSPT hw (hroots_ne v hv))
          (isPosWeight_augWeight hSPT.isTree hw (hroots_ne v hv)) :=
      fun v hv ↦ Classical.choose (hchild_ex v hv)
    have hch_spec : ∀ (v : V) (hv : v ∈ roots), _ :=
      fun v hv ↦ Classical.choose_spec (hchild_ex v hv)
    let O : TreeOracle G w r T hSPT hw :=
      TreeOracle.mk t PO roots hroots_ne hroots_disj hroots_cover instChild children
    -- Key cardinality and log facts for non-root vertices `N = |V| - 1`.
    have hlog_child : ∀ v ∈ roots,
        Nat.log 2 ((hSPT.isTree.sector r v).ncard) + 1 ≤ Nat.log 2 (Fintype.card V - 1) := by
      intro v hv
      have hhalf : 2 * (hSPT.isTree.sector r v).ncard < Fintype.card V := hroots_half v hv
      have hsec_pos : 1 ≤ (hSPT.isTree.sector r v).ncard :=
        Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v, hSPT.isTree.self_mem_sector r v⟩
      have hle_div : (hSPT.isTree.sector r v).ncard ≤ (Fintype.card V - 1) / 2 := by omega
      have hN2 : 2 ≤ Fintype.card V - 1 := by omega
      calc
        Nat.log 2 ((hSPT.isTree.sector r v).ncard) + 1
            ≤ Nat.log 2 ((Fintype.card V - 1) / 2) + 1 :=
              Nat.add_le_add_right (Nat.log_mono_right hle_div) 1
        _ = Nat.log 2 (Fintype.card V - 1) := by
              rw [Nat.log_of_one_lt_of_le (by norm_num) hN2]
    have hsum_sec : ∑ v ∈ roots, (hSPT.isTree.sector r v).ncard ≤ Fintype.card V - 1 := by
      have hfin_s : ∀ v : V, (hSPT.isTree.sector r v).Finite := fun _ ↦ Set.toFinite _
      calc
        ∑ v ∈ roots, (hSPT.isTree.sector r v).ncard
            = ∑ v ∈ roots, (hfin_s v).toFinset.card :=
              Finset.sum_congr rfl fun v _ ↦ Set.ncard_eq_toFinset_card _ (hfin_s v)
        _ = (roots.biUnion fun v ↦ (hfin_s v).toFinset).card := by
              rw [Finset.card_biUnion]
              intro u hu v hv huv
              change Disjoint (hfin_s u).toFinset (hfin_s v).toFinset
              rw [Finset.disjoint_left]
              intro w hwu hwv
              exact Set.disjoint_left.mp (hroots_disj hu hv huv)
                ((hfin_s u).mem_toFinset.mp hwu) ((hfin_s v).mem_toFinset.mp hwv)
        _ ≤ (Finset.univ.erase r).card := by
              refine Finset.card_le_card fun w hw ↦ ?_
              obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.mp hw
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
              intro hwr
              exact not_mem_sector_root hSPT.isTree (hroots_ne v hv)
                (hwr ▸ (hfin_s v).mem_toFinset.mp hwv)
        _ = Fintype.card V - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    have hroots_empty_of_le1 : Fintype.card V ≤ 1 → roots = ∅ := by
      intro hle1
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      have hsec_pos : 1 ≤ (hSPT.isTree.sector r v).ncard :=
        Set.ncard_pos (Set.toFinite _) |>.mpr ⟨v, hSPT.isTree.self_mem_sector r v⟩
      have hhalf := hroots_half v hv
      omega
    refine ⟨O, ?_, ?_, ?_, ?_⟩
    · -- Depth bound: `O.depth ≤ Nat.log 2 (|V| - 1) + 1`.
      change 1 + roots.attach.sup (fun v ↦ (children v.1 v.2).depth) ≤
        Nat.log 2 (Fintype.card V - 1) + 1
      have hsup : roots.attach.sup (fun v ↦ (children v.1 v.2).depth) ≤
          Nat.log 2 (Fintype.card V - 1) := by
        rw [Finset.sup_le_iff]
        intro v _
        exact (hch_spec v.1 v.2).1.trans (hlog_child v.1 v.2)
      omega
    · -- Space bound.
      change PO.spaceWords + ∑ v ∈ roots.attach, (children v.1 v.2).spaceWords ≤ _
      split_ifs with hle1
      · have hempty := hroots_empty_of_le1 hle1
        have hzero : ∑ v ∈ roots.attach, (children v.1 v.2).spaceWords = 0 := by
          simp [hempty]
        omega
      · have hN1 : 1 ≤ Fintype.card V - 1 := by omega
        have hPO_le : PO.spaceWords ≤ 20 * (Fintype.card V - 1) := by omega
        have hrec : ∑ v ∈ roots.attach, (children v.1 v.2).spaceWords ≤
            20 * (Fintype.card V - 1) * Nat.log 2 (Fintype.card V - 1) := by
          calc
            ∑ v ∈ roots.attach, (children v.1 v.2).spaceWords
                ≤ ∑ v ∈ roots.attach,
                    20 * (hSPT.isTree.sector r v.1).ncard * Nat.log 2 (Fintype.card V - 1) := by
                  refine Finset.sum_le_sum fun v _ ↦ ?_
                  exact (hch_spec v.1 v.2).2.1.trans
                    (Nat.mul_le_mul_left _ (hlog_child v.1 v.2))
            _ = 20 * (∑ v ∈ roots.attach, (hSPT.isTree.sector r v.1).ncard) *
                  Nat.log 2 (Fintype.card V - 1) := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ = 20 * (∑ v ∈ roots, (hSPT.isTree.sector r v).ncard) *
                  Nat.log 2 (Fintype.card V - 1) := by
                  rw [Finset.sum_attach roots (fun v ↦ (hSPT.isTree.sector r v).ncard)]
            _ ≤ 20 * (Fintype.card V - 1) * Nat.log 2 (Fintype.card V - 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum_sec)
        have hmul_eq : 20 * (Fintype.card V - 1) * (Nat.log 2 (Fintype.card V - 1) + 1) =
            20 * (Fintype.card V - 1) * Nat.log 2 (Fintype.card V - 1) +
              20 * (Fintype.card V - 1) := by ring
        omega
    · -- Preprocessing work bound.
      change PO.preprocessWork + G.edgeSet.ncard + 2 * Fintype.card V +
          ∑ v ∈ roots.attach, (children v.1 v.2).preprocessWork ≤ _
      split_ifs with hle1
      · have hempty := hroots_empty_of_le1 hle1
        have hzero : ∑ v ∈ roots.attach, (children v.1 v.2).preprocessWork = 0 := by
          simp [hempty]
        have hE0 : G.edgeSet.ncard = 0 := by
          have hEempty : G.edgeSet = ∅ := by
            ext e
            simp only [Set.mem_empty_iff_false, iff_false]
            induction e using Sym2.ind with
            | _ a b =>
              intro hab
              have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
              exact hab.ne (Subsingleton.elim a b)
          rw [hEempty, Set.ncard_empty]
        have hlog0 : Nat.log 2 (Fintype.card V) = 0 := by
          have hlt : Fintype.card V < 2 := by omega
          exact Nat.log_eq_zero_iff.mpr (Or.inl hlt)
        rw [hE0, hlog0] at hPO_wk
        omega
      · have hN1 : 1 ≤ Fintype.card V - 1 := by omega
        set N := Fintype.card V - 1
        set L := Nat.log 2 N
        have hcard_eq : Fintype.card V = N + 1 := by omega
        have hlog_card : Nat.log 2 (Fintype.card V) ≤ L + 1 := by
          rw [hcard_eq]
          have h2N : N + 1 ≤ 2 * N := by omega
          calc
            Nat.log 2 (N + 1) ≤ Nat.log 2 (2 * N) := Nat.log_mono_right h2N
            _ = L + 1 := by
              rw [Nat.log_of_one_lt_of_le (by norm_num) (by omega : 2 ≤ 2 * N)]
              have : 2 * N / 2 = N := by omega
              rw [this]
        have hE_le : G.edgeSet.ncard ≤ (internalEdges G r).ncard + N :=
          ncard_edgeSet_le_internalEdges_add G r
        have hlocal : PO.preprocessWork + G.edgeSet.ncard + 2 * Fintype.card V ≤
            4 * (internalEdges G r).ncard + 20 * N * (L + 1) := by
          have hcard2 : Fintype.card V ≤ 2 * N := by omega
          have hmul_log : 2 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) ≤
              4 * N * (L + 2) := by
            calc
              2 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1)
                  ≤ 2 * (2 * N) * (L + 2) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left 2 hcard2) (by omega)
              _ = 4 * N * (L + 2) := by ring
          have hpoly : 4 * N + 4 * N * (L + 2) + 4 * N ≤ 20 * N * (L + 1) := by
            have : 4 * N * (L + 2) + 8 * N ≤ 20 * N * (L + 1) := by nlinarith
            omega
          omega
        have hsum_int :=
          sum_ncard_internalEdges_augGraph_le (G := G) hSPT.isTree hroots_ne hroots_disj
        have hrec : ∑ v ∈ roots.attach, (children v.1 v.2).preprocessWork ≤
            4 * (internalEdges G r).ncard * L + 20 * N * L * (L + 1) := by
          calc
            ∑ v ∈ roots.attach, (children v.1 v.2).preprocessWork
                ≤ ∑ v ∈ roots.attach,
                    (4 * (internalEdges (augGraph G hSPT.isTree r v.1) ⟨r, Or.inr rfl⟩).ncard * L +
                      20 * (hSPT.isTree.sector r v.1).ncard * L * (L + 1)) := by
                  refine Finset.sum_le_sum fun v _ ↦ ?_
                  have hl := hlog_child v.1 v.2
                  have hsq :
                      (Nat.log 2 (hSPT.isTree.sector r v.1).ncard + 1) ^ 2 ≤ L * (L + 1) := by
                    rw [sq]
                    exact Nat.mul_le_mul hl (hl.trans (Nat.le_succ L))
                  refine (hch_spec v.1 v.2).2.2.1.trans (add_le_add ?_ ?_)
                  · exact Nat.mul_le_mul_left _ hl
                  · exact (Nat.mul_le_mul_left _ hsq).trans_eq (by ring)
            _ = (∑ v ∈ roots.attach,
                  4 * (internalEdges (augGraph G hSPT.isTree r v.1) ⟨r, Or.inr rfl⟩).ncard * L) +
                (∑ v ∈ roots.attach, 20 * (hSPT.isTree.sector r v.1).ncard * L * (L + 1)) :=
                  Finset.sum_add_distrib
            _ = 4 * (∑ v ∈ roots,
                  (internalEdges (augGraph G hSPT.isTree r v) ⟨r, Or.inr rfl⟩).ncard) * L +
                20 * (∑ v ∈ roots, (hSPT.isTree.sector r v).ncard) * L * (L + 1) := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul,
                    ← Finset.mul_sum,
                    Finset.sum_attach roots (fun v ↦
                      (internalEdges (augGraph G hSPT.isTree r v) ⟨r, Or.inr rfl⟩).ncard),
                    Finset.sum_attach roots (fun v ↦ (hSPT.isTree.sector r v).ncard)]
            _ ≤ 4 * (internalEdges G r).ncard * L + 20 * N * L * (L + 1) :=
                  add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsum_int))
                    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
                      (Nat.mul_le_mul_left _ hsum_sec)))
        have halg : 4 * (internalEdges G r).ncard * (L + 1) + 20 * N * (L + 1) ^ 2 =
            (4 * (internalEdges G r).ncard + 20 * N * (L + 1)) +
              (4 * (internalEdges G r).ncard * L + 20 * N * L * (L + 1)) := by ring
        omega
    · -- Query correctness for every `v, x : V`.
      intro v x
      unfold TreeOracle.queryWalk
      dsimp only [O]
      split_ifs with hxP hvu
      · -- Case 1: `x ∈ P`.
        have hlt : T.dist r x < PO.pathLen + 1 := by
          rw [PO.pathLen_eq, hSPT.isTree.uniquePath_length_eq_dist r t]
          exact Nat.lt_succ_of_le (hSPT.isTree.vertexLength_le_of_isAncestor hxP)
        have hpx : pathVert hSPT.isTree r t (T.dist r x) = x := by
          have hle : T.dist r x ≤ (hSPT.isTree.uniquePath r t).length := by
            rw [hSPT.isTree.uniquePath_length_eq_dist r t]
            exact hSPT.isTree.vertexLength_le_of_isAncestor hxP
          have hd := dist_pathVert hSPT.isTree r t hle
          exact hSPT.isTree.isAncestor_antisymm
            (isAncestor_of_isAncestor_of_dist_le hSPT.isTree
              (pathVert_isAncestor hSPT.isTree r t (T.dist r x)) hxP (by omega))
            (isAncestor_of_isAncestor_of_dist_le hSPT.isTree hxP
              (pathVert_isAncestor hSPT.isTree r t (T.dist r x)) (by omega))
        simpa [hpx] using hPO_q v ⟨T.dist r x, hlt⟩
      · -- Case 2: `x ∈ T_r(u)` and `v ∈ T_r(u)` for `u ∈ roots`.
        set hex : ∃ u ∈ roots, x ∈ hSPT.isTree.sector r u := (hroots_cover x).resolve_left hxP
        set u := Classical.choose hex
        have hu : u ∈ roots := (Classical.choose_spec hex).1
        have hxu : x ∈ hSPT.isTree.sector r u := (Classical.choose_spec hex).2
        have hq_child := (hch_spec u hu).2.2.2 ⟨v, Or.inl hvu⟩ ⟨x, Or.inl hxu⟩
        have hw_eq := wdistAvoid_augGraph_eq hSPT hw (hroots_ne u hu) hvu hxu
        cases hres : (children u hu).queryWalk ⟨v, Or.inl hvu⟩ ⟨x, Or.inl hxu⟩ with
        | none =>
          have htop : wdistAvoid G w x r v = ⊤ := by
            rw [← hw_eq]; exact hq_child.1.mp hres
          simp [htop]
        | some q =>
          have hqsp := hq_child.2 q hres
          have hqz : (⟨x, Or.inl hxu⟩ : AugVert hSPT.isTree r u) ∉ q.support := hqsp.1
          simp only [hqz]
          have hfin : wdistAvoid G w x r v ≠ ⊤ := by
            rw [← hw_eq, ne_eq, ← hq_child.1, hres]
            simp
          refine ⟨by simp [hfin], fun p hp ↦ ?_⟩
          obtain rfl := Option.some.inj hp
          have hexp := Classical.choose_spec
            (exists_expandAugWalk hSPT hw (hroots_ne u hu) hvu hxu q hqz)
          refine ⟨hexp.1, ?_⟩
          calc
            (walkWeight w _ : ℝ≥0∞)
                ≤ (walkWeight (augWeight G w hSPT.isTree r u) q : ℝ≥0∞) :=
                  ENNReal.coe_le_coe.mpr hexp.2
            _ ≤ 3 * wdistAvoid (augGraph G hSPT.isTree r u) (augWeight G w hSPT.isTree r u)
                  ⟨x, Or.inl hxu⟩ ⟨r, Or.inr rfl⟩ ⟨v, Or.inl hvu⟩ := hqsp.2
            _ = 3 * wdistAvoid G w x r v := by rw [hw_eq]
      · -- Case 3: `x ∈ T_r(u)` and `v ∉ T_r(u)`, so `x` is not an ancestor of `v`.
        set hex : ∃ u ∈ roots, x ∈ hSPT.isTree.sector r u := (hroots_cover x).resolve_left hxP
        set u := Classical.choose hex
        have hxu : x ∈ hSPT.isTree.sector r u := (Classical.choose_spec hex).2
        have hnot_anc : ¬ hSPT.isTree.IsAncestor r x v := fun hxv ↦
          hvu (hSPT.isTree.isAncestor_trans hxu hxv)
        have hfin : wdistAvoid G w x r v ≠ ⊤ := by
          rw [hSPT.wdistAvoid_eq_of_not_isAncestor hnot_anc]
          exact (wdist_ne_top_iff w).mpr ((hSPT.isTree.connected r v).mono hSPT.le)
        refine ⟨by simp [hfin], fun p hp ↦ ?_⟩
        obtain rfl := Option.some.inj hp
        refine ⟨by rw [SimpleGraph.Walk.support_mapLe_eq_support]; exact hnot_anc, ?_⟩
        rw [hSPT.dist_eq v, ← hSPT.wdistAvoid_eq_of_not_isAncestor hnot_anc]
        calc
          wdistAvoid G w x r v = 1 * wdistAvoid G w x r v := (one_mul _).symm
          _ ≤ 3 * wdistAvoid G w x r v := mul_le_mul_of_nonneg_right (by norm_num) zero_le

/-- **Theorem 3.6 (`\label{tree-theorem}`, `main.tex:456-463`)** on a connected positively-weighted
graph with shortest-path tree `T`: builds a `TreeOracle` of depth `≤ ⌊log₂ n⌋ + 1`, space
`O(n log n)`, and preprocessing work `O(m log n + n log² n)` reporting 3-approximate avoiding
shortest paths from `r` to any `v ∈ V` avoiding any `x ∈ V`. -/
theorem theorem_tree_of_spt [Fintype V] {G T : SimpleGraph V} {w : V → V → NNReal} {r : V}
    (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w) :
    ∃ O : TreeOracle G w r T hSPT hw,
      O.depth ≤ Nat.log 2 (Fintype.card V) + 1 ∧
      O.spaceWords ≤ 20 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) ∧
      O.preprocessWork ≤
        4 * G.edgeSet.ncard * (Nat.log 2 (Fintype.card V) + 1) +
          20 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) ^ 2 ∧
      ∀ v x : V,
        (O.queryWalk v x = none ↔ wdistAvoid G w x r v = ⊤) ∧
        (∀ p : G.Walk r v, O.queryWalk v x = some p →
          x ∉ p.support ∧ (walkWeight w p : ℝ≥0∞) ≤ 3 * wdistAvoid G w x r v) := by
  obtain ⟨O, hdep, hsp, hwk, hq⟩ := exists_treeOracle_aux (Fintype.card V) hSPT hw le_rfl
  have hlog : Nat.log 2 (Fintype.card V - 1) ≤ Nat.log 2 (Fintype.card V) :=
    Nat.log_mono_right (Nat.sub_le _ 1)
  have hint_le : (internalEdges G r).ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)
  have hcard1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  refine ⟨O, hdep.trans (by omega), ?_, ?_, hq⟩
  · split_ifs at hsp with hle1
    · have h1 : Fintype.card V = 1 := by omega
      rw [h1]; norm_num at hsp ⊢; omega
    · exact hsp.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 20 (Nat.sub_le _ 1)) (by omega))
  · split_ifs at hwk with hle1
    · have h1 : Fintype.card V = 1 := by omega
      rw [h1]; norm_num at hwk ⊢; omega
    · refine hwk.trans (add_le_add ?_ ?_)
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hint_le) (by omega)
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left 20 (Nat.sub_le _ 1))
          (Nat.pow_le_pow_left (by omega) 2)

/-- General concrete wrapper for **Theorem 3.6 (`\label{tree-theorem}`, `main.tex:456-463`)** on
an arbitrary (possibly disconnected) finite positively-weighted undirected graph `G`: restricts
to the connected component reachable from `r`, constructs a spanning shortest-path tree and
`TreeOracle` on that component, and returns `none` for vertices unreachable from `r`. -/
structure GeneralTreeOracle {V : Type u} [Fintype V] (G : SimpleGraph V) (w : V → V → NNReal)
    (r : V) (hw : IsPosWeight G w) where
  /-- Induced spanning tree on the connected component reachable from `r`. -/
  compTree : SimpleGraph ({v : V | G.Reachable r v} : Set V)
  /-- Proof that `compTree` is a shortest-path tree of `G.induce {v | G.Reachable r v}`. -/
  compSPT : IsShortestPathTree (G.induce {v : V | G.Reachable r v})
    (fun a b ↦ w a.1 b.1) ⟨r, SimpleGraph.Reachable.refl r⟩ compTree
  /-- Fintype instance on the reachable component. -/
  compFintype : Fintype ({v : V | G.Reachable r v} : Set V)
  /-- Positive symmetric edge weights on the induced reachable component. -/
  compPos : IsPosWeight (G.induce {v : V | G.Reachable r v}) (fun a b ↦ w a.1 b.1)
  /-- Underlying `TreeOracle` on the connected component of `r`. -/
  oracle : @TreeOracle ({v : V | G.Reachable r v} : Set V) compFintype
    (G.induce {v : V | G.Reachable r v}) (fun a b ↦ w a.1 b.1)
    ⟨r, SimpleGraph.Reachable.refl r⟩ compTree compSPT compPos

/-- Space (words) of a `GeneralTreeOracle`: component oracle space plus reachability flag array. -/
noncomputable def GeneralTreeOracle.spaceWords {V : Type u} [Fintype V] {G : SimpleGraph V}
    {w : V → V → NNReal} {r : V} {hw : IsPosWeight G w}
    (O : GeneralTreeOracle G w r hw) : ℕ :=
  @TreeOracle.spaceWords _ O.compFintype _ _ _ _ _ _ O.oracle + Fintype.card V

/-- Preprocessing work of a `GeneralTreeOracle`: initial component discovery / Dijkstra plus
the recursive component oracle construction. -/
noncomputable def GeneralTreeOracle.preprocessWork {V : Type u} [Fintype V] {G : SimpleGraph V}
    {w : V → V → NNReal} {r : V} {hw : IsPosWeight G w}
    (O : GeneralTreeOracle G w r hw) : ℕ :=
  @TreeOracle.preprocessWork _ O.compFintype _ _ _ _ _ _ O.oracle +
    G.edgeSet.ncard + Fintype.card V * (Nat.log 2 (Fintype.card V) + 1)

private theorem adj_of_induce {V : Type*} {G : SimpleGraph V} {S : Set V} {a b : S}
    (h : (G.induce S).Adj a b) : G.Adj a.1 b.1 :=
  h

private theorem induce_adj_of {V : Type*} {G : SimpleGraph V} {S : Set V} {a b : S}
    (h : G.Adj a.1 b.1) : (G.induce S).Adj a b :=
  h

/-- Lifting an induced-component walk back to `G`. -/
private def liftCompWalk {V : Type*} {G : SimpleGraph V} {r : V} :
    ∀ {a b : ({v : V | G.Reachable r v} : Set V)},
      (G.induce {v : V | G.Reachable r v}).Walk a b → G.Walk a.1 b.1
  | _, _, .nil => SimpleGraph.Walk.nil
  | _, _, .cons hab q => SimpleGraph.Walk.cons (adj_of_induce hab) (liftCompWalk q)

private theorem liftCompWalk_support {V : Type*} {G : SimpleGraph V} {r : V} :
    ∀ {a b : ({v : V | G.Reachable r v} : Set V)}
      (q : (G.induce {v : V | G.Reachable r v}).Walk a b),
      (liftCompWalk q).support = q.support.map Subtype.val
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
    dsimp only [liftCompWalk]
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons]
    congr 1
    exact liftCompWalk_support q

private theorem liftCompWalk_weight {V : Type*} {G : SimpleGraph V} {w : V → V → NNReal} {r : V} :
    ∀ {a b : ({v : V | G.Reachable r v} : Set V)}
      (q : (G.induce {v : V | G.Reachable r v}).Walk a b),
      walkWeight w (liftCompWalk q) = walkWeight (fun u v ↦ w u.1 v.1) q
  | _, _, .nil => by simp [liftCompWalk]
  | _, _, .cons _ q => by
    dsimp only [liftCompWalk]
    rw [walkWeight_cons, walkWeight_cons]
    congr 1
    exact liftCompWalk_weight q

/-- Projecting a walk starting in `r`'s connected component into the induced component subgraph. -/
private def projCompWalk {V : Type*} {G : SimpleGraph V} {r : V} :
    ∀ {a b : V} (ha : G.Reachable r a) (p : G.Walk a b),
      (G.induce {v : V | G.Reachable r v}).Walk
        (⟨a, ha⟩ : ({v : V | G.Reachable r v} : Set V))
        (⟨b, ha.trans p.reachable⟩ : ({v : V | G.Reachable r v} : Set V))
  | _, _, _, .nil => SimpleGraph.Walk.nil
  | a, _, ha, .cons (v := m) hab q =>
    SimpleGraph.Walk.cons
      (induce_adj_of (S := {v : V | G.Reachable r v})
        (a := ⟨a, ha⟩) (b := ⟨m, ha.trans (SimpleGraph.Adj.reachable hab)⟩) hab)
      (projCompWalk (ha.trans (SimpleGraph.Adj.reachable hab)) q)

private theorem projCompWalk_support {V : Type*} {G : SimpleGraph V} {r : V} :
    ∀ {a b : V} (ha : G.Reachable r a) (p : G.Walk a b),
      (projCompWalk ha p).support.map Subtype.val = p.support
  | _, _, _, .nil => rfl
  | _, _, ha, .cons hab q => by
    dsimp only [projCompWalk]
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons]
    congr 1
    exact projCompWalk_support (ha.trans (SimpleGraph.Adj.reachable hab)) q

private theorem projCompWalk_weight {V : Type*} {G : SimpleGraph V} {w : V → V → NNReal} {r : V} :
    ∀ {a b : V} (ha : G.Reachable r a) (p : G.Walk a b),
      walkWeight (fun u v ↦ w u.1 v.1) (projCompWalk ha p) = walkWeight w p
  | _, _, _, .nil => by simp [projCompWalk]
  | _, _, ha, .cons hab q => by
    dsimp only [projCompWalk]
    rw [walkWeight_cons, walkWeight_cons]
    congr 1
    exact projCompWalk_weight (ha.trans (SimpleGraph.Adj.reachable hab)) q

/-- Query answering on an arbitrary (possibly disconnected) finite positively-weighted graph. -/
noncomputable def GeneralTreeOracle.queryWalk {V : Type u} [Fintype V] {G : SimpleGraph V}
    {w : V → V → NNReal} {r : V} {hw : IsPosWeight G w}
    (O : GeneralTreeOracle G w r hw) (v x : V) : Option (G.Walk r v) := by
  classical
  exact if hv : G.Reachable r v then
    if hx : G.Reachable r x then
      (@TreeOracle.queryWalk _ O.compFintype _ _ _ _ _ _ O.oracle ⟨v, hv⟩ ⟨x, hx⟩).map liftCompWalk
    else
      some (liftCompWalk ((O.compSPT.isTree.uniquePath ⟨r, SimpleGraph.Reachable.refl r⟩
        ⟨v, hv⟩).mapLe O.compSPT.le))
  else none

/-- **Theorem 3.6 (`\label{tree-theorem}`, `main.tex:456-463`)** (full general statement):
Every finite undirected positively-weighted graph `G = (V, E)` and source `r ∈ V` (without
assuming connectivity) can be preprocessed in `O(m log n + n log² n)` work to build a concrete
`GeneralTreeOracle` of size `O(n log n)` that reports a 3-approximate shortest path from `r` to
any `v ∈ V` avoiding any single failed vertex `x ∈ V`. -/
theorem theorem_tree [Fintype V] {G : SimpleGraph V} {w : V → V → NNReal}
    (hw : IsPosWeight G w) (r : V) :
    ∃ O : GeneralTreeOracle G w r hw,
      O.spaceWords ≤ 21 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) ∧
      O.preprocessWork ≤
        5 * G.edgeSet.ncard * (Nat.log 2 (Fintype.card V) + 1) +
          21 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) ^ 2 ∧
      ∀ v x : V,
        (O.queryWalk v x = none ↔ wdistAvoid G w x r v = ⊤) ∧
        (∀ p : G.Walk r v, O.queryWalk v x = some p →
          x ∉ p.support ∧ (walkWeight w p : ℝ≥0∞) ≤ 3 * wdistAvoid G w x r v) := by
  classical
  let R := ({v : V | G.Reachable r v} : Set V)
  let GR := G.induce {v : V | G.Reachable r v}
  let wR : R → R → NNReal := fun a b ↦ w a.1 b.1
  let rR : R := ⟨r, SimpleGraph.Reachable.refl r⟩
  let instR : Fintype R := Fintype.ofFinite R
  have hwR : IsPosWeight GR wR := ⟨fun {_ _} h ↦ hw.pos h, fun a b ↦ hw.symm a.1 b.1⟩
  have hconnR : GR.Connected := by
    have : Nonempty R := ⟨rR⟩
    refine ⟨fun a b ↦ ?_⟩
    have hreach : ∀ u : R, GR.Reachable rR u := fun u ↦ by
      obtain ⟨p⟩ := u.2
      exact ⟨projCompWalk (SimpleGraph.Reachable.refl r) p⟩
    exact (hreach a).symm.trans (hreach b)
  obtain ⟨TR, hSPTR⟩ := exists_isShortestPathTree hconnR hwR rR
  obtain ⟨OR, _, hOR_sp, hOR_wk, hOR_q⟩ := @theorem_tree_of_spt R instR GR TR wR rR hSPTR hwR
  let O : GeneralTreeOracle G w r hw :=
    { compTree := TR
      compSPT := hSPTR
      compFintype := instR
      compPos := hwR
      oracle := OR }
  have hcardR : @Fintype.card R instR ≤ Fintype.card V :=
    @Fintype.card_le_of_injective R V instR _ Subtype.val Subtype.val_injective
  have hlogR : Nat.log 2 (@Fintype.card R instR) ≤ Nat.log 2 (Fintype.card V) :=
    Nat.log_mono_right hcardR
  have hER : GR.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hfin1 : GR.edgeSet.Finite := Set.toFinite _
    have hfin2 : G.edgeSet.Finite := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ hfin1, Set.ncard_eq_toFinset_card _ hfin2]
    refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val) ?_ ?_
    · intro e he
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      have heG := hfin1.mem_toFinset.mp he
      induction e using Sym2.ind with
      | _ a b => exact heG
    · intro e₁ _ e₂ _ hmap
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          change s(a₁.1, b₁.1) = s(a₂.1, b₂.1) at hmap
          rw [Sym2.eq_iff] at hmap ⊢
          rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
          · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
  refine ⟨O, ?_, ?_, ?_⟩
  · -- Space bound.
    unfold GeneralTreeOracle.spaceWords
    dsimp only [O]
    have h1 : @TreeOracle.spaceWords R instR _ _ _ _ _ _ OR ≤
        20 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) :=
      hOR_sp.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 20 hcardR) (by omega))
    have h2 : Fintype.card V ≤ Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    nlinarith
  · -- Preprocessing work bound.
    unfold GeneralTreeOracle.preprocessWork
    dsimp only [O]
    have h1 : @TreeOracle.preprocessWork R instR _ _ _ _ _ _ OR ≤
        4 * G.edgeSet.ncard * (Nat.log 2 (Fintype.card V) + 1) +
          20 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) ^ 2 := by
      refine hOR_wk.trans (add_le_add ?_ ?_)
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 hER) (by omega)
      · exact Nat.mul_le_mul (Nat.mul_le_mul_left 20 hcardR) (Nat.pow_le_pow_left (by omega) 2)
    have h2 : G.edgeSet.ncard ≤ G.edgeSet.ncard * (Nat.log 2 (Fintype.card V) + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) ≤
        Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    nlinarith
  · -- Query correctness for all `v, x : V`.
    intro v x
    unfold GeneralTreeOracle.queryWalk
    dsimp only [O]
    split_ifs with hv hx
    · -- Both `v` and `x` reachable from `r`: avoiding distance in `GR` equals that in `G`.
      have hw_eq : wdistAvoid GR wR ⟨x, hx⟩ rR ⟨v, hv⟩ = wdistAvoid G w x r v := by
        refine le_antisymm ?_ ?_
        · refine le_wdistAvoid fun p hpx ↦ ?_
          have hpxR : (⟨x, hx⟩ : R) ∉ (projCompWalk (SimpleGraph.Reachable.refl r) p).support := by
            intro hmem
            apply hpx
            rw [← projCompWalk_support (SimpleGraph.Reachable.refl r) p]
            exact List.mem_map.mpr ⟨⟨x, hx⟩, hmem, rfl⟩
          have hle := wdistAvoid_le wR (projCompWalk (SimpleGraph.Reachable.refl r) p) hpxR
          dsimp only [wR] at hle
          rwa [projCompWalk_weight] at hle
        · refine le_wdistAvoid fun q hqx ↦ ?_
          have hqxG : x ∉ (liftCompWalk q).support := by
            rw [liftCompWalk_support]
            intro hmem
            obtain ⟨y, hyq, hyx⟩ := List.mem_map.mp hmem
            exact hqx ((Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hyq)
          have hle := wdistAvoid_le w (liftCompWalk q) hqxG
          rwa [liftCompWalk_weight] at hle
      have hqR := hOR_q ⟨v, hv⟩ ⟨x, hx⟩
      cases hres : @TreeOracle.queryWalk R instR _ _ _ _ _ _ OR ⟨v, hv⟩ ⟨x, hx⟩ with
      | none =>
        have htop : wdistAvoid G w x r v = ⊤ := by rw [← hw_eq]; exact hqR.1.mp hres
        simp [htop]
      | some q =>
        have hqsp := hqR.2 q hres
        have hfin : wdistAvoid G w x r v ≠ ⊤ := by
          rw [← hw_eq, ne_eq, ← hqR.1, hres]; simp
        refine ⟨by simp [hfin], fun p hp ↦ ?_⟩
        obtain rfl := Option.some.inj hp
        refine ⟨?_, ?_⟩
        · rw [liftCompWalk_support]
          intro hmem
          obtain ⟨y, hyq, hyx⟩ := List.mem_map.mp hmem
          exact hqsp.1 ((Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hyq)
        · rw [liftCompWalk_weight, ← hw_eq]
          exact hqsp.2
    · -- `v` reachable from `r`, `x` unreachable: tree walk in `TR` avoids `x` and is exact.
      have hfin : wdistAvoid G w x r v ≠ ⊤ := by
        refine (wdistAvoid_ne_top_iff w).mpr ?_
        obtain ⟨p⟩ := hv
        refine ⟨p, fun hmem ↦ hx ?_⟩
        exact ⟨p.takeUntil x hmem⟩
      refine ⟨by simp [hfin], fun p hp ↦ ?_⟩
      obtain rfl := Option.some.inj hp
      refine ⟨?_, ?_⟩
      · rw [liftCompWalk_support]
        intro hmem
        obtain ⟨y, _, hyx⟩ := List.mem_map.mp hmem
        exact hx (hyx ▸ y.2)
      · rw [liftCompWalk_weight]
        have hdeq : (walkWeight wR
            ((hSPTR.isTree.uniquePath rR ⟨v, hv⟩).mapLe hSPTR.le) : ℝ≥0∞) =
            wdist GR wR rR ⟨v, hv⟩ := hSPTR.dist_eq ⟨v, hv⟩
        dsimp only [wR, rR] at hdeq
        rw [hdeq]
        have hw_le : wdist GR wR rR ⟨v, hv⟩ ≤ wdistAvoid G w x r v := by
          refine le_wdistAvoid fun p _ ↦ ?_
          have hle := wdist_le wR (projCompWalk (SimpleGraph.Reachable.refl r) p)
          dsimp only [wR] at hle
          rwa [projCompWalk_weight] at hle
        calc
          wdist GR wR rR ⟨v, hv⟩ = 1 * wdist GR wR rR ⟨v, hv⟩ := (one_mul _).symm
          _ ≤ 3 * wdistAvoid G w x r v := mul_le_mul' (by norm_num) hw_le
    · -- `v` NOT reachable from `r`: `wdistAvoid = ⊤`.
      have htop : wdistAvoid G w x r v = ⊤ := by
        by_contra hfin
        obtain ⟨p, _⟩ := (wdistAvoid_ne_top_iff w).mp hfin
        exact hv ⟨p⟩
      simp [htop]

end TreeOracleSection

end Papers.arxiv_1001_0824

end
