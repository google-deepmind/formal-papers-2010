module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manu Basavaraju, L. Sunil Chandran,
   Deepak Rajendraprasad, and Arunselvan Ramaswamy, "Rainbow Connection Number and Radius",
   arXiv:1011.0620, https://arxiv.org/abs/1011.0620. Original paper copyright (c) 2010
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1011_0620.Prelims
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Isometric Shortest Cycles and Vertex-Set Contraction

This module formalizes the first structural lemma of Section 2 and the vertex-set contraction
construction `G / D` from Basavaraju, Chandran, Rajendraprasad, and Ramaswamy, *Rainbow Connection
Number and Radius* (`arXiv:1011.0620`, inside `namespace Papers.arxiv_1011_0620`):

1. **Isometric shortest cycles (Lemma 1)**:
   - `isIsometric_of_shortest_cycle_mem_edges`: any shortest simple cycle containing a given
     edge `e` is isometric (`c.toSubgraph.IsIsometric`).
   - `exists_shortest_isCycle_of_mem_edges`: whenever an edge lies on at least one simple cycle,
     there exists a shortest cycle containing it, which is isometric.
   - `IsBridgeless.three_le_iso`: every finite nontrivial bridgeless graph satisfies `3 ≤ iso G`.
2. **Vertex-set contraction `G / D` (`contractSetProj`, `contractSet`)**:
   - Contracts a vertex subset `D ⊆ V` into a single vertex `none : Option {v : V // v ∉ D}`
     via `G.map (contractSetProj D)`, establishing adjacency characterization and exact distance
     preservation `edist_contractSet_none_eq_edistToSet`.

## Main declarations

- `isIsometric_of_shortest_cycle_mem_edges`, `exists_shortest_isCycle_of_mem_edges`,
  `IsBridgeless.three_le_iso`
- `contractSetProj`, `contractSetProj_def`, `contractSet`, `contractSet_def`, `contractSet_adj_iff`,
  `edist_contractSet_proj_none_eq_edistToSet`, `edist_contractSet_none_eq_edistToSet`

## Source correspondence

Corresponds to `main.tex` (Lemma 1 and the `G / D`
contraction in the proof of Lemma 2).
-/

@[expose] public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Shortest Cycles Containing an Edge are Isometric (Lemma 1) -/

section IsoCycle

variable {V : Type*} {G : SimpleGraph V}

private lemma support_tail_getElem {u v : V} (p : G.Walk u v) {k : ℕ}
    (hk : k < p.support.tail.length) : p.support.tail[k]'hk = p.getVert (k + 1) := by
  have hk' : k + 1 ≤ p.length := by
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel] at hk
    omega
  rw [List.getElem_tail, ← p.getVert_eq_support_getElem hk']

private lemma support_dropLast_getElem {u v : V} (p : G.Walk u v) {k : ℕ}
    (hk : k < p.support.dropLast.length) : p.support.dropLast[k]'hk = p.getVert k := by
  have hk' : k ≤ p.length := by
    rw [List.length_dropLast, Walk.length_support, Nat.add_sub_cancel] at hk
    omega
  rw [List.getElem_dropLast, ← p.getVert_eq_support_getElem hk']

private lemma length_mapToSubgraph {u v : V} (w : G.Walk u v) :
    w.mapToSubgraph.length = w.length :=
  (Walk.length_map _ _).symm.trans (congrArg Walk.length w.map_mapToSubgraph_hom)

private lemma getVert_one_eq_snd {u v : V} (p : G.Walk u v) : p.getVert 1 = p.snd := by
  cases p <;> rfl

private lemma exists_path_avoiding_cycle {u x y : V} {c : G.Walk u u}
    (hx : x ∈ c.support) (hy : y ∈ c.support)
    (hlt : G.edist x y < c.toSubgraph.coe.edist ⟨x, c.mem_verts_toSubgraph.mpr hx⟩
      ⟨y, c.mem_verts_toSubgraph.mpr hy⟩) :
    ∃ a b : c.toSubgraph.verts, ∃ p : G.Walk a.1 b.1,
      p.IsPath ∧ ¬ p.Nil ∧ (∀ z ∈ p.support, z ∈ c.support → z = a.1 ∨ z = b.1) ∧
      (p.length : ℕ∞) < c.toSubgraph.coe.edist a b := by
  classical
  let S : Set (c.toSubgraph.verts × c.toSubgraph.verts) :=
    {pq | G.edist pq.1.1 pq.2.1 < c.toSubgraph.coe.edist pq.1 pq.2}
  let a₀ : c.toSubgraph.verts := ⟨x, c.mem_verts_toSubgraph.mpr hx⟩
  let b₀ : c.toSubgraph.verts := ⟨y, c.mem_verts_toSubgraph.mpr hy⟩
  have hS_ne : (Set.image (fun pq : c.toSubgraph.verts × c.toSubgraph.verts ↦
      G.dist pq.1.1 pq.2.1) S).Nonempty :=
    ⟨G.dist x y, ⟨(a₀, b₀), hlt, rfl⟩⟩
  let d₀ := sInf (Set.image (fun pq : c.toSubgraph.verts × c.toSubgraph.verts ↦
    G.dist pq.1.1 pq.2.1) S)
  obtain ⟨⟨a, b⟩, hab_S, hdist_min⟩ := Nat.sInf_mem hS_ne
  have hreach_ab : G.Reachable a.1 b.1 :=
    reachable_of_edist_ne_top (hab_S.trans_le le_top).ne
  obtain ⟨p, hp_path, hp_len⟩ := hreach_ab.exists_path_of_dist
  have hne_ab : a ≠ b := by
    rintro rfl
    simp [S] at hab_S
  have hne_ab1 : a.1 ≠ b.1 := fun h ↦ hne_ab (Subtype.ext h)
  have hp_nil : ¬ p.Nil := Walk.not_nil_of_ne hne_ab1
  have hp_edist : (p.length : ℕ∞) < c.toSubgraph.coe.edist a b := by
    rw [hp_len, hreach_ab.coe_dist_eq_edist]
    exact hab_S
  refine ⟨a, b, p, hp_path, hp_nil, fun z hzp hzc ↦ ?_, hp_edist⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hza, hzb⟩
  let zc : c.toSubgraph.verts := ⟨z, c.mem_verts_toSubgraph.mpr hzc⟩
  let p₁ := p.takeUntil z hzp
  let p₂ := p.dropUntil z hzp
  have hsplit : p₁.length + p₂.length = p.length := by
    rw [← Walk.length_append, Walk.take_spec]
  have hp1_pos : 0 < p₁.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (Ne.symm hza))
  have hp2_pos : 0 < p₂.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hzb)
  have hp1_lt : p₁.length < p.length := by omega
  have hp2_lt : p₂.length < p.length := by omega
  have haz_not_lt : ¬ (a, zc) ∈ S := by
    intro hmem
    have hle : d₀ ≤ G.dist a.1 z := Nat.sInf_le ⟨(a, zc), hmem, rfl⟩
    have h1 : G.dist a.1 z ≤ p₁.length := dist_le p₁
    have hmin : G.dist a.1 b.1 = d₀ := hdist_min
    omega
  have hzb_not_lt : ¬ (zc, b) ∈ S := by
    intro hmem
    have hle : d₀ ≤ G.dist z b.1 := Nat.sInf_le ⟨(zc, b), hmem, rfl⟩
    have h2 : G.dist z b.1 ≤ p₂.length := dist_le p₂
    have hmin : G.dist a.1 b.1 = d₀ := hdist_min
    omega
  have hcontr : c.toSubgraph.coe.edist a b ≤ (p.length : ℕ∞) := by
    calc c.toSubgraph.coe.edist a b
        ≤ c.toSubgraph.coe.edist a zc + c.toSubgraph.coe.edist zc b := SimpleGraph.edist_triangle
      _ ≤ G.edist a.1 z + G.edist z b.1 :=
        add_le_add (le_of_not_gt haz_not_lt) (le_of_not_gt hzb_not_lt)
      _ ≤ (p₁.length : ℕ∞) + (p₂.length : ℕ∞) := add_le_add p₁.edist_le p₂.edist_le
      _ = (p.length : ℕ∞) := by rw [← Nat.cast_add, hsplit]
  exact not_lt_of_ge hcontr hp_edist

private lemma edist_toSubgraph_congr {H₁ H₂ : G.Subgraph} (heq : H₁ = H₂)
    {x₁ y₁ : H₁.verts} {x₂ y₂ : H₂.verts} (hx : x₁.1 = x₂.1) (hy : y₁.1 = y₂.1) :
    H₁.coe.edist x₁ y₁ = H₂.coe.edist x₂ y₂ := by
  subst heq
  cases x₁; cases x₂; cases y₁; cases y₂
  simp only at hx hy
  subst hx hy
  rfl

private lemma edist_toSubgraph_le_of_isSubwalk {u x y : V} {c : G.Walk u u}
    {s : G.Walk x y} (hsub : s.IsSubwalk c) :
    c.toSubgraph.coe.edist ⟨x, c.mem_verts_toSubgraph.mpr (hsub.support_subset s.start_mem_support)⟩
      ⟨y, c.mem_verts_toSubgraph.mpr (hsub.support_subset s.end_mem_support)⟩ ≤ s.length := by
  obtain ⟨r₁, r₂, rfl⟩ := hsub
  have hle : s.toSubgraph ≤ (r₁.append s |>.append r₂).toSubgraph := by
    rw [Walk.toSubgraph_append, Walk.toSubgraph_append]
    exact le_sup_left.trans' le_sup_right
  let s' := s.mapToSubgraph.map (Subgraph.inclusion hle)
  have hlen : s'.length = s.length := by
    simp only [s', Walk.length_map]
    exact length_mapToSubgraph s
  rw [← hlen]
  exact s'.edist_le

private lemma exists_cycle_segment_containing_edge {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {a b : V} (ha : a ∈ c.support) (hb : b ∈ c.support) (hab : a ≠ b)
    {e : Sym2 V} (he : e ∈ c.edges) :
    ∃ q : G.Walk b a, q.IsPath ∧ e ∈ q.edges ∧
      c.toSubgraph.coe.edist ⟨a, c.mem_verts_toSubgraph.mpr ha⟩
        ⟨b, c.mem_verts_toSubgraph.mpr hb⟩ ≤ (q.length : ℕ∞) ∧
      (∀ w ∈ q.support, w ∈ c.support) ∧
      ∃ r : G.Walk a b,
        c.toSubgraph.coe.edist ⟨a, c.mem_verts_toSubgraph.mpr ha⟩
          ⟨b, c.mem_verts_toSubgraph.mpr hb⟩ ≤ (r.length : ℕ∞) ∧
        r.length + q.length = c.length := by
  classical
  let c' : G.Walk a a := c.rotate a ha
  have hc' : c'.IsCycle := hc.rotate ha
  have hbc' : b ∈ c'.support := (Walk.mem_support_rotate_iff c a ha).mpr hb
  have hec' : e ∈ c'.edges := (c.rotate_edges a ha).mem_iff.mpr he
  let s₁ : G.Walk a b := c'.takeUntil b hbc'
  let s₂ : G.Walk b a := c'.dropUntil b hbc'
  have hs_spec : s₁.append s₂ = c' := Walk.take_spec c' hbc'
  have hs₁_path : s₁.IsPath := hc'.isPath_takeUntil hbc'
  have hs₂_path : s₂.IsPath := (hs_spec.symm ▸ hc').isPath_of_append_right (Walk.not_nil_of_ne hab)
  have hs_len : s₁.length + s₂.length = c'.length := by
    rw [← Walk.length_append, hs_spec]
  have hc'_len : c'.length = c.length := Walk.length_rotate c a ha
  have hs₁_sub : s₁.IsSubwalk c' := c'.isSubwalk_takeUntil hbc'
  have hs₂_sub : s₂.IsSubwalk c' := c'.isSubwalk_dropUntil hbc'
  have hed₁ : c.toSubgraph.coe.edist ⟨a, c.mem_verts_toSubgraph.mpr ha⟩
      ⟨b, c.mem_verts_toSubgraph.mpr hb⟩ ≤ s₁.length := by
    have h := edist_toSubgraph_le_of_isSubwalk hs₁_sub
    have hcoe := edist_toSubgraph_congr (Walk.toSubgraph_rotate c ha)
      (x₁ := ⟨a, c'.mem_verts_toSubgraph.mpr (hs₁_sub.support_subset s₁.start_mem_support)⟩)
      (y₁ := ⟨b, c'.mem_verts_toSubgraph.mpr (hs₁_sub.support_subset s₁.end_mem_support)⟩)
      (x₂ := ⟨a, c.mem_verts_toSubgraph.mpr ha⟩)
      (y₂ := ⟨b, c.mem_verts_toSubgraph.mpr hb⟩) rfl rfl
    exact hcoe ▸ h
  have hed₂ : c.toSubgraph.coe.edist ⟨a, c.mem_verts_toSubgraph.mpr ha⟩
      ⟨b, c.mem_verts_toSubgraph.mpr hb⟩ ≤ s₂.length := by
    have h := edist_toSubgraph_le_of_isSubwalk hs₂_sub
    rw [edist_comm]
    have hcoe := edist_toSubgraph_congr (Walk.toSubgraph_rotate c ha)
      (x₁ := ⟨b, c'.mem_verts_toSubgraph.mpr (hs₂_sub.support_subset s₂.start_mem_support)⟩)
      (y₁ := ⟨a, c'.mem_verts_toSubgraph.mpr (hs₂_sub.support_subset s₂.end_mem_support)⟩)
      (x₂ := ⟨b, c.mem_verts_toSubgraph.mpr hb⟩)
      (y₂ := ⟨a, c.mem_verts_toSubgraph.mpr ha⟩) rfl rfl
    exact hcoe ▸ h
  have hs_edges : e ∈ s₁.edges ∨ e ∈ s₂.edges := by
    rw [← hs_spec, Walk.edges_append, List.mem_append] at hec'
    exact hec'
  rcases hs_edges with he1 | he2
  · refine ⟨s₁.reverse, hs₁_path.reverse, ?_, ?_, ?_, s₂.reverse, ?_, ?_⟩
    · simpa using he1
    · simpa using hed₁
    · intro w hw
      rw [Walk.support_reverse, List.mem_reverse] at hw
      exact (Walk.mem_support_rotate_iff c a ha).mp (hs₁_sub.support_subset hw)
    · simpa using hed₂
    · simp only [Walk.length_reverse]
      omega
  · refine ⟨s₂, hs₂_path, he2, hed₂, ?_, s₁, hed₁, ?_⟩
    · intro w hw
      exact (Walk.mem_support_rotate_iff c a ha).mp (hs₂_sub.support_subset hw)
    · omega

/-- Every shortest simple cycle containing a given edge `e` is an isometric subgraph. -/
theorem isIsometric_of_shortest_cycle_mem_edges {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) {e : Sym2 V} (he : e ∈ c.edges)
    (hmin : ∀ ⦃v : V⦄ ⦃c' : G.Walk v v⦄, c'.IsCycle → e ∈ c'.edges → c.length ≤ c'.length) :
    c.toSubgraph.IsIsometric := by
  classical
  rw [Subgraph.isIsometric_iff]
  intro x y
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have hx : x.1 ∈ c.support := c.mem_verts_toSubgraph.mp x.2
    have hy : y.1 ∈ c.support := c.mem_verts_toSubgraph.mp y.2
    obtain ⟨a, b, p, hp_path, hp_nil, hp_avoid, hp_lt⟩ := exists_path_avoiding_cycle hx hy hlt
    have hab : a.1 ≠ b.1 := by
      rintro heq
      have ha_eq : a = b := Subtype.ext heq
      subst ha_eq
      simp at hp_lt
    have ha : a.1 ∈ c.support := c.mem_verts_toSubgraph.mp a.2
    have hb : b.1 ∈ c.support := c.mem_verts_toSubgraph.mp b.2
    obtain ⟨q, hq_path, hqe, hq_edist, hq_supp, r, hr_edist, hlen_eq⟩ :=
      exists_cycle_segment_containing_edge hc ha hb hab he
    have hp_lt_q : (p.length : ℕ∞) < (q.length : ℕ∞) := lt_of_lt_of_le hp_lt hq_edist
    have hp_lt_r : (p.length : ℕ∞) < (r.length : ℕ∞) := lt_of_lt_of_le hp_lt hr_edist
    rw [Nat.cast_lt] at hp_lt_q hp_lt_r
    have hp_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hp_nil
    have hq_gt_one : 1 < q.length := by omega
    have hdisj : p.support.tail.Disjoint q.support.tail := by
      intro z hzp hzq
      have hzp' : z ∈ p.support := List.mem_of_mem_tail hzp
      have hzq' : z ∈ q.support := List.mem_of_mem_tail hzq
      rcases hp_avoid z hzp' (hq_supp z hzq') with rfl | rfl
      · have hnd := hp_path.support_nodup
        rw [← Walk.cons_tail_support p, List.nodup_cons] at hnd
        exact hnd.1 hzp
      · have hnd := hq_path.support_nodup
        rw [← Walk.cons_tail_support q, List.nodup_cons] at hnd
        exact hnd.1 hzq
    have hcyc : (p.append q).IsCycle := hp_path.isCycle_append hq_path hdisj (.inr hq_gt_one)
    have he_pq : e ∈ (p.append q).edges := by
      rw [Walk.edges_append, List.mem_append]
      exact .inr hqe
    have hle := hmin hcyc he_pq
    rw [Walk.length_append] at hle
    omega
  · exact (c.toSubgraph.hom).edist_le x y

/-- Any edge lying on at least one simple cycle lies on a shortest simple cycle, which is
isometric. -/
theorem exists_shortest_isCycle_of_mem_edges {e : Sym2 V}
    (hex : ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges) :
    ∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧ e ∈ c.edges ∧ c.toSubgraph.IsIsometric ∧
        ∀ ⦃v : V⦄ ⦃c' : G.Walk v v⦄, c'.IsCycle → e ∈ c'.edges → c.length ≤ c'.length := by
  let S : Set ℕ := {k : ℕ | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges ∧ c.length = k}
  have hS : S.Nonempty := by
    obtain ⟨u, c, hc, he⟩ := hex
    exact ⟨c.length, u, c, hc, he, rfl⟩
  obtain ⟨u, c, hc, he, hlen⟩ := Nat.sInf_mem hS
  have hmin : ∀ ⦃v : V⦄ ⦃c' : G.Walk v v⦄, c'.IsCycle → e ∈ c'.edges → c.length ≤ c'.length := by
    intro v c' hc' he'
    rw [hlen]
    exact Nat.sInf_le ⟨v, c', hc', he', rfl⟩
  exact ⟨u, c, hc, he, isIsometric_of_shortest_cycle_mem_edges hc he hmin, hmin⟩

/-- Every finite nontrivial bridgeless graph has isometric cycle number at least `3`. -/
theorem IsBridgeless.three_le_iso [Finite V] [Nontrivial V] (h : IsBridgeless G) :
    3 ≤ iso G := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := h.connected u v
  have hnp : ¬ p.Nil := Walk.not_nil_of_ne huv
  have hadj : G.Adj u p.snd := p.adj_snd hnp
  obtain ⟨c₀, hc₀, he₀⟩ := h.exists_cycle_of_adj hadj
  obtain ⟨w, c, hc, _, hiso, _⟩ := exists_shortest_isCycle_of_mem_edges ⟨u, c₀, hc₀, he₀⟩
  exact hc.three_le_length.trans (cycle_length_le_iso hc hiso)

end IsoCycle

/-! ### 2. Vertex-Set Contraction `G / D` -/

section ContractSet

variable {V : Type*} {G : SimpleGraph V}

/-- Quotient projection contracting a vertex subset `D ⊆ V` to `none` and preserving vertices
outside `D` via `some`. -/
noncomputable def contractSetProj (D : Set V) (v : V) : Option {x : V // x ∉ D} := by
  classical exact if hv : v ∈ D then none else some ⟨v, hv⟩

/-- Definitional expansion of `contractSetProj`. -/
lemma contractSetProj_def (D : Set V) (v : V) :
    contractSetProj D v = @dite _ (v ∈ D) (Classical.propDecidable _)
      (fun _ ↦ none) (fun hv ↦ some ⟨v, hv⟩) := rfl

@[simp, grind =]
lemma contractSetProj_of_mem {D : Set V} {v : V} (hv : v ∈ D) :
    contractSetProj D v = none := by
  classical
  dsimp [contractSetProj]
  split_ifs
  rfl

@[simp, grind =]
lemma contractSetProj_of_notMem {D : Set V} {v : V} (hv : v ∉ D) :
    contractSetProj D v = some ⟨v, hv⟩ := by
  classical
  dsimp [contractSetProj]
  split_ifs
  rfl

lemma contractSetProj_eq_none_iff {D : Set V} {v : V} :
    contractSetProj D v = none ↔ v ∈ D := by
  by_cases hv : v ∈ D <;> simp [hv]

lemma contractSetProj_eq_some_iff {D : Set V} {v : V} {x : {y : V // y ∉ D}} :
    contractSetProj D v = some x ↔ v = x.1 := by
  by_cases hv : v ∈ D
  · simp only [contractSetProj_of_mem hv, reduceCtorEq, false_iff]
    rintro rfl
    exact x.2 hv
  · simp [contractSetProj_of_notMem hv, Subtype.ext_iff]

/-- The contracted simple graph `G / D` on `Option {x : V // x ∉ D}`, with `none` representing
the contracted set `D`. -/
noncomputable def contractSet (G : SimpleGraph V) (D : Set V) :
    SimpleGraph (Option {x : V // x ∉ D}) :=
  G.map (contractSetProj D)

/-- Definitional expansion of `contractSet`. -/
lemma contractSet_def (G : SimpleGraph V) (D : Set V) :
    contractSet G D = G.map (contractSetProj D) := rfl

/-- Characterization of adjacency in the contracted graph `contractSet G D`. -/
@[simp, grind =]
theorem contractSet_adj_iff (D : Set V) (a b : Option {x : V // x ∉ D}) :
    (contractSet G D).Adj a b ↔
      match a, b with
      | none, none => False
      | none, some y => ∃ u ∈ D, G.Adj u y.1
      | some x, none => ∃ u ∈ D, G.Adj x.1 u
      | some x, some y => G.Adj x.1 y.1 := by
  rw [contractSet_def, map_adj']
  cases a with
  | none =>
    cases b with
    | none => simp
    | some y =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, contractSetProj_eq_none_iff,
        contractSetProj_eq_some_iff, true_and]
      exact ⟨fun ⟨u, _, huv, hu, hvy⟩ ↦ ⟨u, hu, hvy ▸ huv⟩,
        fun ⟨u, hu, huy⟩ ↦ ⟨u, y.1, huy, hu, rfl⟩⟩
  | some x =>
    cases b with
    | none =>
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, contractSetProj_eq_some_iff,
        contractSetProj_eq_none_iff, true_and]
      exact ⟨fun ⟨_, v, huv, hux, hv⟩ ↦ ⟨v, hv, hux ▸ huv⟩,
        fun ⟨v, hv, hxv⟩ ↦ ⟨x.1, v, hxv, rfl, hv⟩⟩
    | some y =>
      simp only [ne_eq, Option.some.injEq, contractSetProj_eq_some_iff]
      exact ⟨fun ⟨_, _, _, huv, rfl, rfl⟩ ↦ huv,
        fun hxy ↦ ⟨Subtype.coe_ne_coe.mp hxy.ne, x.1, y.1, hxy, rfl, rfl⟩⟩

private lemma edist_contractSet_proj_none_le {D : Set V} {x y : V} (hy : y ∈ D)
    (p : G.Walk x y) : (contractSet G D).edist (contractSetProj D x) none ≤ p.length := by
  have hex : ∃ q : (contractSet G D).Walk (contractSetProj D x) none, q.length ≤ p.length := by
    induction p with
    | nil =>
      rw [contractSetProj_of_mem hy]
      exact ⟨Walk.nil, le_rfl⟩
    | @cons a b _ hab r ih =>
      obtain ⟨q, hq⟩ := ih hy
      by_cases heq : contractSetProj D a = contractSetProj D b
      · exact ⟨q.copy heq.symm rfl, by simpa using hq.trans (Nat.le_succ _)⟩
      · exact ⟨Walk.cons (map_adj_apply' hab heq) q, by
          simp only [Walk.length_cons]
          exact Nat.succ_le_succ hq⟩
  obtain ⟨q, hq⟩ := hex
  exact q.edist_le.trans (Nat.cast_le.mpr hq)

private lemma edistToSet_le_add_one_of_adj' {D : Set V} {x b : V} (hxb : G.Adj x b) :
    G.edistToSet x D ≤ G.edistToSet b D + 1 := by
  by_cases htop : G.edistToSet b D = ⊤
  · simp [htop]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    have hle' : ∃ y ∈ D, G.edist b y ≤ n := by
      by_contra! hgt
      have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ G.edistToSet b D := by
        rw [le_edistToSet_iff]
        intro y hy
        exact Order.add_one_le_of_lt (hgt y hy)
      rw [← hn] at h1
      exact not_lt_of_ge h1 (by exact_mod_cast Nat.lt_succ_self n)
    obtain ⟨y, hy, hle⟩ := hle'
    have hby : G.edist b y = n := le_antisymm hle (hn ▸ edistToSet_le_of_mem hy)
    calc G.edistToSet x D ≤ G.edist x y := edistToSet_le_of_mem hy
      _ ≤ G.edist x b + G.edist b y := G.edist_triangle
      _ = 1 + n := by rw [edist_eq_one_iff_adj.mpr hxb, hby]
      _ = G.edistToSet b D + 1 := by rw [← hn, add_comm]

private lemma edistToSet_le_walk_contractSet {D : Set V} :
    ∀ {u v : Option {x : V // x ∉ D}}, v = none →
      (q : (contractSet G D).Walk u v) →
      ∀ x : V, contractSetProj D x = u → G.edistToSet x D ≤ q.length
  | _, _, hv, Walk.nil, x, hx => by
    subst hv
    rw [contractSetProj_eq_none_iff] at hx
    exact (edistToSet_le_of_mem hx).trans (by simp)
  | u, _, hv, Walk.cons (v := w) huv r, x, hx => by
    by_cases hxD : x ∈ D
    · exact (edistToSet_le_of_mem hxD).trans (by simp)
    · rw [contractSetProj_of_notMem hxD] at hx
      subst hx
      rw [contractSet_def, map_adj'] at huv
      obtain ⟨_, a, b, hab, ha, hb⟩ := huv
      rw [contractSetProj_eq_some_iff] at ha
      dsimp only at ha
      have hih := edistToSet_le_walk_contractSet hv r b hb
      calc G.edistToSet x D ≤ G.edistToSet b D + 1 :=
            edistToSet_le_add_one_of_adj' (ha ▸ hab)
        _ ≤ (r.length : ℕ∞) + 1 := add_le_add_left hih 1
        _ = ((Walk.cons huv r).length : ℕ∞) := by simp [Walk.length_cons]

/-- Exact distance preservation under vertex-set contraction: for every vertex `x`, the distance
from `contractSetProj D x` to `none` in `contractSet G D` equals `G.edistToSet x D`. -/
theorem edist_contractSet_proj_none_eq_edistToSet (D : Set V) (x : V) :
    (contractSet G D).edist (contractSetProj D x) none = G.edistToSet x D := by
  refine le_antisymm ?_ ?_
  · rw [edistToSet_def]
    refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    by_cases htop : G.edist x y = ⊤
    · simp [htop]
    · obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top htop
      rw [← hp]
      exact edist_contractSet_proj_none_le hy p
  · rw [edist_eq_sInf, le_sInf_iff]
    rintro d ⟨q, rfl⟩
    exact edistToSet_le_walk_contractSet rfl q x rfl

/-- For every vertex `x ∉ D`, the distance in `contractSet G D` from `some ⟨x, hx⟩` to `none`
equals `G.edistToSet x D`. -/
theorem edist_contractSet_none_eq_edistToSet {D : Set V} {x : V} (hx : x ∉ D) :
    (contractSet G D).edist (some ⟨x, hx⟩) none = G.edistToSet x D := by
  rw [← contractSetProj_of_notMem hx]
  exact edist_contractSet_proj_none_eq_edistToSet D x

end ContractSet

end Papers.arxiv_1011_0620
