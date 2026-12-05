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

public import PaperLib.Combinatorics.Domination.StepDomination
public import PaperLib.Combinatorics.EdgeColoring.RainbowBounds
public import PaperLib.Combinatorics.SimpleGraph.PartialCube.Wiener
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Preliminaries for Rainbow Connection Number and Radius

This module formalizes the foundational graph-theoretic definitions and preliminary properties from
Basavaraju, Chandran, Rajendraprasad, and Ramaswamy, *Rainbow Connection Number and Radius*
(`arXiv:1011.0620`, inside `namespace Papers.arxiv_1011_0620`), built directly on canonical
`Mathlib` and `PaperLib` carriers (`G.radius.toNat`, `G.stepNeighborSet 1`,
`G.IsStepDominatingSet`, `G.IsConnectedStepDominatingSet`, `H.IsIsometric`, `G.IsChordal`):

1. **Bridgeless graphs (`IsBridgeless`)**: connected simple graphs having no bridge edge,
   equivalence with `IsEdgeConnected 2` on nonempty vertex types, cycle membership for adjacent
   vertices, isomorphism invariance, and finiteness of `rainbowConnectionNumber` on finite vertex
   types.
2. **Radius bound (`toNat_radius_le_diam`)**: comparison `G.radius.toNat ≤ G.diam` for finite
   connected graphs.
3. **$k$-step dominating sets (`G.IsStepDominatingSet`, `G.IsConnectedStepDominatingSet`)**:
   singleton eccentricity initialization (`isStepDominatingSet_singleton_of_eccent_le`,
   `isConnectedStepDominatingSet_singleton_of_eccent_le`) and step-down growth via
   `G.stepNeighborSet 1` (`isStepDominatingSet_step_down`).
4. **Isometric cycles, `iso`, and `chordality`**: chordlessness and induced cycle realization of
   isometric cycles (`isChordless_of_isIsometric`, `hasInducedCycle_of_isIsometric`), largest
   isometric cycle length `iso G`, largest induced cycle length `chordality G`,
   `iso G ≤ chordality G`, equivalence `G.IsChordal ↔ chordality G ≤ 3`, diameter bound
   `iso G ≤ 2 * G.diam + 1`, and isomorphism invariance.
5. **Concrete non-vacuity and separation witnesses**: exact evaluation on `cycleGraph 4`
   (`IsBridgeless`, `iso = 4`, `chordality = 4`) and bridge obstruction on `pathGraph 3`
   (`¬ IsBridgeless (pathGraph 3)`).

## Main declarations

- `IsBridgeless`, `isBridgeless_def`, `isBridgeless_iff`,
  `isBridgeless_iff_isEdgeConnected_two`, `IsBridgeless.connected`, `IsBridgeless.not_isBridge`,
  `IsBridgeless.exists_cycle_of_adj`, `isBridgeless_iff_of_iso`,
  `IsBridgeless.rainbowConnectionNumber_ne_top`
- `toNat_radius_le_diam`
- `isStepDominatingSet_singleton_of_eccent_le`,
  `isConnectedStepDominatingSet_singleton_of_eccent_le`, `isStepDominatingSet_step_down`
- `isChordless_of_isIsometric`, `hasInducedCycle_of_isIsometric`
- `iso`, `iso_def`, `chordality`, `chordality_def`, `cycle_length_le_iso`,
  `cycle_length_le_chordality`, `iso_le_chordality`, `isChordal_iff_chordality_le_three`,
  `iso_le_two_mul_diam_add_one_of_connected`, `IsBridgeless.iso_le_two_mul_diam_add_one`,
  `iso_eq_of_iso`, `chordality_eq_of_iso`
- `isBridgeless_cycleGraph_four`, `iso_cycleGraph_four`, `chordality_cycleGraph_four`,
  `not_isBridgeless_pathGraph_three`

## Source correspondence

Corresponds to `main.tex` (Section 1.1,
Definition 2):
- Section 1.1: `IsBridgeless`, `toNat_radius_le_diam`, `iso`, `chordality`,
  `iso_le_chordality`, `isChordal_iff_chordality_le_three`, and
  `IsBridgeless.iso_le_two_mul_diam_add_one` (using `G.radius.toNat`, `G.stepNeighborSet 1`,
  and `H.IsIsometric` from `PaperLib`).
- Definition 2: `G.IsStepDominatingSet` and `G.IsConnectedStepDominatingSet`
  (`PaperLib.Combinatorics.Domination.StepDomination`) together with
  `isConnectedStepDominatingSet_singleton_of_eccent_le` and `isStepDominatingSet_step_down`.
-/

@[expose] public section

namespace SimpleGraph.Subgraph
export PaperLib.SimpleGraph.Subgraph (IsIsometric isIsometric_def isIsometric_iff)
end SimpleGraph.Subgraph

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Bridgeless Graphs -/

section Bridgeless

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is *bridgeless* if it is connected and contains no bridge edge. -/
def IsBridgeless (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ e : Sym2 V, ¬ G.IsBridge e

/-- Definitional expansion of `IsBridgeless`. -/
lemma isBridgeless_def (G : SimpleGraph V) :
    IsBridgeless G = (G.Connected ∧ ∀ e : Sym2 V, ¬ G.IsBridge e) := rfl

/-- Logical characterization of `IsBridgeless`. -/
@[simp, grind =]
theorem isBridgeless_iff :
    IsBridgeless G ↔ G.Connected ∧ ∀ e : Sym2 V, ¬ G.IsBridge e := Iff.rfl

/-- On a nonempty vertex type, a simple graph is bridgeless if and only if it is
`2`-edge-connected. -/
theorem isBridgeless_iff_isEdgeConnected_two [Nonempty V] :
    IsBridgeless G ↔ G.IsEdgeConnected 2 := by
  rw [isBridgeless_iff, isEdgeConnected_two_iff_forall_not_isBridge]
  refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
  exact ((isEdgeConnected_two_iff_forall_not_isBridge.mpr h).connected (by decide))

/-- Every bridgeless graph is connected. -/
theorem IsBridgeless.connected (h : IsBridgeless G) : G.Connected := h.1

/-- No pair of vertices in a bridgeless graph forms a bridge. -/
theorem IsBridgeless.not_isBridge (h : IsBridgeless G) (e : Sym2 V) : ¬ G.IsBridge e := h.2 e

/-- Every edge `{u, v}` of a bridgeless graph lies on a simple cycle starting at `u`. -/
theorem IsBridgeless.exists_cycle_of_adj (h : IsBridgeless G) {u v : V} (hadj : G.Adj u v) :
    ∃ c : G.Walk u u, c.IsCycle ∧ s(u, v) ∈ c.edges := by
  have hreach : (G.deleteEdges {s(u, v)}).Reachable v u :=
    (not_not.mp (isBridge_iff.not.mp (h.not_isBridge s(u, v)))).symm
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  let q : G.Walk v u := p.map (Hom.ofLE (G.deleteEdges_le {s(u, v)}))
  have hqpath : q.IsPath := hp.map Function.injective_id
  have hnotmem : s(u, v) ∉ q.edges := by
    intro hmem
    rw [Walk.edges_map, List.mem_map] at hmem
    obtain ⟨e, he, heq⟩ := hmem
    have hsub := p.edges_subset_edgeSet he
    rw [edgeSet_deleteEdges] at hsub
    have hid : Sym2.map (Hom.ofLE (G.deleteEdges_le {s(u, v)})) e = e := by
      induction e using Sym2.ind
      rfl
    rw [hid] at heq
    exact hsub.2 (heq ▸ rfl)
  exact ⟨Walk.cons hadj q, (Walk.cons_isCycle_iff q hadj).mpr ⟨hqpath, hnotmem⟩, by simp⟩

private lemma isBridge_iff_of_iso (e : G ≃g H) (u v : V) :
    G.IsBridge s(u, v) ↔ H.IsBridge s(e u, e v) := by
  rw [isBridge_iff_forall_walk_mem_edges, isBridge_iff_forall_walk_mem_edges]
  constructor
  · intro h p
    have hp := h ((p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v))
    rw [Walk.edges_copy, Walk.edges_map, List.mem_map] at hp
    obtain ⟨f, hf, hfeq⟩ := hp
    have hmap := congrArg (Sym2.map e) hfeq
    have hf' : Sym2.map e (Sym2.map (e.symm.toHom) f) = f := by
      induction f using Sym2.ind with
      | _ a b => simp [RelIso.apply_symm_apply]
    rw [hf', Sym2.map_mk] at hmap
    exact hmap ▸ hf
  · intro h p
    have hp := h (p.map e.toHom)
    rw [Walk.edges_map, List.mem_map] at hp
    obtain ⟨f, hf, hfeq⟩ := hp
    have hinj : Function.Injective (Sym2.map e.toHom) := Sym2.map.injective e.injective
    have heq : f = s(u, v) := hinj (hfeq.trans (Sym2.map_mk e u v).symm)
    exact heq ▸ hf

/-- Graph isomorphisms preserve and reflect bridgelessness. -/
theorem isBridgeless_iff_of_iso (e : G ≃g H) : IsBridgeless G ↔ IsBridgeless H := by
  rw [isBridgeless_iff, isBridgeless_iff, e.connected_iff]
  refine and_congr_right fun _ ↦ ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · induction f using Sym2.ind with
    | _ x y =>
      have hxy : H.IsBridge s(x, y) ↔ G.IsBridge s(e.symm x, e.symm y) := by
        simpa [RelIso.apply_symm_apply] using (isBridge_iff_of_iso e (e.symm x) (e.symm y)).symm
      exact fun hb ↦ h s(e.symm x, e.symm y) (hxy.mp hb)
  · induction f using Sym2.ind with
    | _ u v => exact fun hb ↦ h s(e u, e v) ((isBridge_iff_of_iso e u v).mp hb)

/-- Every finite bridgeless graph has finite rainbow connection number (`≠ ⊤`). -/
theorem IsBridgeless.rainbowConnectionNumber_ne_top [Finite V] (h : IsBridgeless G) :
    G.rainbowConnectionNumber ≠ ⊤ :=
  rainbowConnectionNumber_ne_top_iff_preconnected.mpr h.connected.preconnected

end Bridgeless

/-! ### 2. Radius vs. Diameter -/

section Radius

variable {V : Type*} {G : SimpleGraph V}

/-- In a finite connected graph, `G.radius.toNat ≤ G.diam`. -/
theorem toNat_radius_le_diam [Finite V] (h : G.Connected) : G.radius.toNat ≤ G.diam := by
  have : Nonempty V := h.nonempty
  exact ENat.toNat_le_toNat G.radius_le_ediam (connected_iff_ediam_ne_top.mp h)

end Radius

/-! ### 3. Step Dominating Sets -/

section StepDominating

variable {V : Type*} {G : SimpleGraph V}

/-- Any vertex `u` with eccentricity at most `k` forms a `k`-step dominating singleton `{u}`. -/
theorem isStepDominatingSet_singleton_of_eccent_le {u : V} {k : ℕ} (hu : G.eccent u ≤ k) :
    G.IsStepDominatingSet k {u} := by
  rw [isStepDominatingSet_iff]
  intro v
  exact (edistToSet_le_of_mem (Set.mem_singleton u)).trans
    (by rw [edist_comm]; exact edist_le_eccent.trans hu)

/-- Any vertex `u` with eccentricity at most `k` forms a connected `k`-step dominating singleton
`{u}`. -/
theorem isConnectedStepDominatingSet_singleton_of_eccent_le {u : V} {k : ℕ}
    (hu : G.eccent u ≤ k) : G.IsConnectedStepDominatingSet k {u} :=
  ⟨G.connected_induce_singleton u, isStepDominatingSet_singleton_of_eccent_le hu⟩

private lemma step_down_succ {k : ℕ} {D D' : Set V}
    (hD : G.IsStepDominatingSet (k + 1) D) (hsub : D ⊆ D')
    (hN : G.stepNeighborSet 1 D ⊆ D') :
    G.IsStepDominatingSet k D' := by
  rw [isStepDominatingSet_iff] at hD ⊢
  intro v
  by_cases hv : v ∈ D
  · exact (edistToSet_le_of_mem (hsub hv)).trans (by simp)
  · have hne_v : G.edistToSet v D ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1)) (hD v)
    obtain ⟨y, hyD, hvy_eq⟩ := G.exists_mem_edist_eq_edistToSet hne_v
    have hvy : G.edist v y ≤ k + 1 := hvy_eq ▸ hD v
    have hne_top : G.edist v y ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top (k + 1)) hvy
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne_top
    have hne : v ≠ y := fun h ↦ hv (h ▸ hyD)
    have hnp : ¬ p.Nil := Walk.not_nil_of_ne hne
    have hlen : p.length ≤ k + 1 := Nat.cast_le.mp (hp.symm ▸ hvy)
    let z := p.penultimate
    have hadj : G.Adj z y := p.adj_penultimate hnp
    have hdz : G.edist v z ≤ k := by
      refine p.dropLast.edist_le.trans ?_
      rw [p.length_dropLast]
      exact Nat.cast_le.mpr (by omega)
    have hzD' : z ∈ D' := by
      by_cases hz : z ∈ D
      · exact hsub hz
      · refine hN ?_
        rw [stepNeighborSet_one, Set.mem_sdiff, mem_setNeighborSet]
        exact ⟨⟨y, hyD, hadj.symm⟩, hz⟩
    exact (edistToSet_le_of_mem hzD').trans hdz

/-- Adding the unit-distance neighborhood `G.stepNeighborSet 1 D` to a `k`-step dominating set `D`
(`1 ≤ k`) yields a `(k - 1)`-step dominating set `D'`. -/
theorem isStepDominatingSet_step_down {k : ℕ} {D D' : Set V}
    (hk : 1 ≤ k) (hD : G.IsStepDominatingSet k D) (hsub : D ⊆ D')
    (hN : G.stepNeighborSet 1 D ⊆ D') : G.IsStepDominatingSet (k - 1) D' := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simpa using step_down_succ hD hsub hN

end StepDominating

/-! ### 4. Isometric Cycles -/

section Isometric

variable {V : Type*} {G : SimpleGraph V}

/-- Every isometric cycle in `G` is chordless. -/
theorem isChordless_of_isIsometric {u : V} {c : G.Walk u u}
    (hiso : c.toSubgraph.IsIsometric) : c.IsChordless :=
  Walk.isInduced_toSubgraph.mp hiso.isInduced

private def embeddingCycleGraphOfIsChordless {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hcl : c.IsChordless) : cycleGraph c.length ↪g G where
  toFun i := c.getVert i.val
  inj' _ _ hij := Fin.ext <| hc.getVert_injOn' (by simp; omega) (by simp; omega) hij
  map_rel_iff' {i j} := by
    have h3 : 3 ≤ c.length := hc.three_le_length
    have key {a b : Fin c.length} (hab : (b - a).val = 1) : G.Adj (c.getVert a) (c.getVert b) := by
      rcases Nat.lt_or_ge b.val a.val with hlt | hge
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hab
        rw [show a.val = c.length - 1 by omega, show b.val = 0 by omega, Walk.getVert_zero]
        exact c.adj_penultimate hc.not_nil
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hab
        exact (show b.val = a.val + 1 by omega) ▸ c.adj_getVert_succ a.isLt
    refine ⟨fun hadj ↦ ?_, fun hcg ↦ (cycleGraph_adj'.mp hcg).elim (fun h ↦ (key h).symm) key⟩
    obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp
      (hcl.mem_edges (c.getVert_mem_support i.val) (c.getVert_mem_support j.val) hadj)
    have step {a b : Fin c.length} (ha : c.getVert k = c.getVert a.val)
        (hb : c.getVert (k + 1) = c.getVert b.val) : (b - a).val = 1 := by
      have hka : k = a.val := hc.getVert_injOn' (by simp; omega) (by simp; omega) ha
      rw [hka] at hb
      by_cases hlast : a.val + 1 = c.length
      · rw [hlast, c.getVert_length] at hb
        have hb0 : 0 = b.val := hc.getVert_injOn' (by simp) (by simp; omega)
          (c.getVert_zero.trans hb)
        rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
      · have hb1 : a.val + 1 = b.val := hc.getVert_injOn' (by simp; omega) (by simp; omega) hb
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
    exact cycleGraph_adj'.mpr ((Sym2.eq_iff.mp heq).elim
      (fun ⟨hi, hj⟩ ↦ .inr (step hi hj)) (fun ⟨hj, hi⟩ ↦ .inl (step hj hi)))

/-- Every isometric cycle `c` of length `c.length` yields an induced cycle embedding
`G.HasInducedCycle c.length`. -/
theorem hasInducedCycle_of_isIsometric {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hiso : c.toSubgraph.IsIsometric) : G.HasInducedCycle c.length :=
  (hasInducedCycle_iff G c.length).mpr
    ⟨embeddingCycleGraphOfIsChordless hc (isChordless_of_isIsometric hiso)⟩

end Isometric

/-! ### 5. Isometric Cycle Number and Chordality -/

section IsoAndChordality

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The *isometric cycle number* `iso G` of a simple graph `G`: the supremum of lengths of
isometric simple cycles in `G` (taking `0` if `G` has no isometric cycles). -/
noncomputable def iso (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.toSubgraph.IsIsometric ∧
    c.length = k}

/-- Definitional expansion of `iso`. -/
lemma iso_def (G : SimpleGraph V) :
    iso G = sSup {k : ℕ | ∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧ c.toSubgraph.IsIsometric ∧ c.length = k} := rfl

/-- The *chordality* of a simple graph `G`: the supremum of lengths of chordless (induced) simple
cycles in `G` (taking `0` if `G` is acyclic). -/
noncomputable def chordality (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.IsChordless ∧ c.length = k}

/-- Definitional expansion of `chordality`. -/
lemma chordality_def (G : SimpleGraph V) :
    chordality G = sSup {k : ℕ | ∃ (u : V) (c : G.Walk u u),
      c.IsCycle ∧ c.IsChordless ∧ c.length = k} := rfl

private lemma cycle_length_le_card [Fintype V] {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : c.length ≤ Fintype.card V := by
  have hlen := hc.support_nodup.length_le_card
  rw [List.length_tail, c.length_support, Nat.add_sub_cancel] at hlen
  exact hlen

/-- In a finite graph, the length of any isometric cycle is at most `iso G`. -/
theorem cycle_length_le_iso [Finite V] {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hiso : c.toSubgraph.IsIsometric) : c.length ≤ iso G := by
  have := Fintype.ofFinite V
  refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨u, c, hc, hiso, rfl⟩
  rintro k ⟨_, c', hc', _, rfl⟩
  exact cycle_length_le_card hc'

/-- In a finite graph, the length of any chordless cycle is at most `chordality G`. -/
theorem cycle_length_le_chordality [Finite V] {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hcl : c.IsChordless) : c.length ≤ chordality G := by
  have := Fintype.ofFinite V
  refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨u, c, hc, hcl, rfl⟩
  rintro k ⟨_, c', hc', _, rfl⟩
  exact cycle_length_le_card hc'

private lemma sSup_nat_le {S : Set ℕ} {m : ℕ} (h : ∀ k ∈ S, k ≤ m) : sSup S ≤ m := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact csSup_le hne h

/-- For every finite simple graph `G`, `iso G ≤ chordality G`. -/
theorem iso_le_chordality [Finite V] (G : SimpleGraph V) : iso G ≤ chordality G := by
  refine sSup_nat_le ?_
  rintro k ⟨u, c, hc, hiso, rfl⟩
  exact cycle_length_le_chordality hc (isChordless_of_isIsometric hiso)

/-- A finite simple graph `G` is chordal if and only if `chordality G ≤ 3`. -/
theorem isChordal_iff_chordality_le_three [Finite V] (G : SimpleGraph V) :
    G.IsChordal ↔ chordality G ≤ 3 := by
  constructor
  · intro hG
    refine sSup_nat_le ?_
    rintro k ⟨u, c, hc, hcl, rfl⟩
    rw [(isChordal_iff_forall_isChordless_length_eq_three.mp hG) hc hcl]
  · intro hle u c hc _ hcl
    have := (cycle_length_le_chordality hc hcl).trans hle
    omega

private noncomputable def cycleGraphIsoToSubgraph {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : cycleGraph c.length ≃g c.toSubgraph.coe := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  let f : Fin c.length → c.toSubgraph.verts :=
    fun i ↦ ⟨c.getVert i.val, c.mem_verts_toSubgraph.mpr (c.getVert_mem_support i.val)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (hc.getVert_injOn' (by simp; omega) (by simp; omega) (congrArg Subtype.val hij))
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [c.mem_verts_toSubgraph, Walk.mem_support_iff_exists_getVert] at hx
    obtain ⟨i, hget, hil⟩ := hx
    by_cases hlt : i < c.length
    · exact ⟨⟨i, hlt⟩, Subtype.ext hget⟩
    · have heq : i = c.length := by omega
      rw [heq, Walk.getVert_length] at hget
      refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
      simpa [f, Walk.getVert_zero] using hget
  let equiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
  refine { toEquiv := equiv, map_rel_iff' := ?_ }
  intro i j
  change c.toSubgraph.Adj (c.getVert i.val) (c.getVert j.val) ↔ (cycleGraph c.length).Adj i j
  rw [Walk.adj_toSubgraph_iff_mem_edges]
  have key {a b : Fin c.length} (hab : (b - a).val = 1) :
      s(c.getVert a, c.getVert b) ∈ c.edges := by
    rcases Nat.lt_or_ge b.val a.val with hlt | hge
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hab
      rw [show a.val = c.length - 1 by omega, show b.val = 0 by omega, Walk.getVert_zero]
      exact Sym2.eq_swap ▸ c.mk_penultimate_end_mem_edges hc.not_nil
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hab
      have hbi : b.val = a.val + 1 := by omega
      rw [hbi]
      exact c.mk_mem_edges_iff_exists.mpr ⟨a.val, a.isLt, rfl⟩
  refine ⟨fun hmem ↦ ?_, fun hcg ↦ (cycleGraph_adj'.mp hcg).elim
    (fun h ↦ by rw [Sym2.eq_swap]; exact key h) key⟩
  obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp hmem
  have step {a b : Fin c.length} (ha : c.getVert k = c.getVert a.val)
      (hb : c.getVert (k + 1) = c.getVert b.val) : (b - a).val = 1 := by
    have hka : k = a.val := hc.getVert_injOn' (by simp; omega) (by simp; omega) ha
    rw [hka] at hb
    by_cases hlast : a.val + 1 = c.length
    · rw [hlast, Walk.getVert_length] at hb
      have hb0 : 0 = b.val := hc.getVert_injOn' (by simp) (by simp; omega)
        (c.getVert_zero.trans hb)
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]; omega
    · have hb1 : a.val + 1 = b.val := hc.getVert_injOn' (by simp; omega) (by simp; omega) hb
      rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]; omega
  exact cycleGraph_adj'.mpr ((Sym2.eq_iff.mp heq).elim
    (fun ⟨hi, hj⟩ ↦ .inr (step hi hj)) (fun ⟨hj, hi⟩ ↦ .inl (step hj hi)))

private lemma cycleGraph_walk_half_length_le {n : ℕ} (hn : 3 ≤ n) {x y : Fin n}
    (p : (cycleGraph n).Walk x y) :
    min y.val (n - y.val) ≤ min x.val (n - x.val) + p.length := by
  have step : ∀ {a b : Fin n}, (cycleGraph n).Adj a b →
      min b.val (n - b.val) ≤ min a.val (n - a.val) + 1 := by
    intro a b hab
    have aux {u v : Fin n} (huv : (v - u).val = 1) :
        min v.val (n - v.val) ≤ min u.val (n - u.val) + 1 ∧
        min u.val (n - u.val) ≤ min v.val (n - v.val) + 1 := by
      rcases Nat.lt_or_ge v.val u.val with hlt | hge
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at huv
        have hu : u.val = n - 1 := by omega
        have hv : v.val = 0 := by omega
        omega
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at huv
        have hv : v.val = u.val + 1 := by omega
        omega
    rcases cycleGraph_adj'.mp hab with h | h
    · exact (aux h).2
    · exact (aux h).1
  induction p with
  | nil => exact Nat.le_add_right _ _
  | cons hadj q ih =>
    have hstep := step hadj
    rw [Walk.length_cons]
    omega

private lemma cycleGraph_half_le_ediam {n : ℕ} (hn : 3 ≤ n) :
    ((n / 2 : ℕ) : ℕ∞) ≤ (cycleGraph n).edist ⟨0, by omega⟩ ⟨n / 2, by omega⟩ := by
  rw [edist_eq_sInf, le_sInf_iff]
  rintro d ⟨p, rfl⟩
  exact Nat.cast_le.mpr <| by
    have h := cycleGraph_walk_half_length_le hn p
    simp only [Nat.sub_zero, Nat.zero_min, zero_add] at h
    exact (le_min le_rfl (by omega)).trans h

/-- In a finite connected graph `G`, every isometric cycle has length at most `2 * G.diam + 1`, so
`iso G ≤ 2 * G.diam + 1`. -/
theorem iso_le_two_mul_diam_add_one_of_connected [Finite V] (h : G.Connected) :
    iso G ≤ 2 * G.diam + 1 := by
  refine sSup_nat_le ?_
  rintro k ⟨u, c, hc, hiso, rfl⟩
  have h3 : 3 ≤ c.length := hc.three_le_length
  let e := cycleGraphIsoToSubgraph hc
  let a : c.toSubgraph.verts := e ⟨0, by omega⟩
  let b : c.toSubgraph.verts := e ⟨c.length / 2, by omega⟩
  have hhalf : ((c.length / 2 : ℕ) : ℕ∞) ≤ G.ediam := by
    calc ((c.length / 2 : ℕ) : ℕ∞)
        ≤ (cycleGraph c.length).edist ⟨0, by omega⟩ ⟨c.length / 2, by omega⟩ :=
          cycleGraph_half_le_ediam h3
      _ = c.toSubgraph.coe.edist a b := (e.edist_eq _ _).symm
      _ = G.edist a.1 b.1 := hiso.edist_eq a b
      _ ≤ G.ediam := edist_le_ediam
  have : Nonempty V := h.nonempty
  have hne_top : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp h
  rw [← natCast_diam_eq_ediam_iff.mpr hne_top, Nat.cast_le] at hhalf
  omega

/-- In a finite bridgeless graph `G`, `iso G ≤ 2 * G.diam + 1`. -/
theorem IsBridgeless.iso_le_two_mul_diam_add_one [Finite V] (h : IsBridgeless G) :
    iso G ≤ 2 * G.diam + 1 :=
  iso_le_two_mul_diam_add_one_of_connected h.connected

private lemma walk_isChordless_map_iff (e : G ≃g H) {u v : V} {p : G.Walk u v} :
    (p.map e.toHom).IsChordless ↔ p.IsChordless := by
  simp only [Walk.isChordless_iff_forall_mem_edges, Walk.support_map, Walk.edges_map, List.mem_map]
  constructor
  · intro h x y hx hy hadj
    obtain ⟨f, hf, hfeq⟩ := h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (e.map_adj_iff.2 hadj)
    have hinj : Function.Injective e.toHom := e.injective
    have heq : f = s(x, y) :=
      Sym2.map.injective hinj (hfeq.trans (Sym2.map_mk e.toHom x y).symm)
    exact heq ▸ hf
  · rintro h _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hadj
    exact ⟨s(x, y), h hx hy (e.map_adj_iff.1 hadj), rfl⟩

private def isoSubgraphMapOfIso (e : G ≃g H) (K : G.Subgraph) :
    K.coe ≃g (K.map e.toHom).coe where
  toFun x := ⟨e x.1, Set.mem_image_of_mem e x.2⟩
  invFun y := ⟨e.symm y.1, by
    obtain ⟨x, hx, hxy⟩ := y.2
    change x ∈ K.verts at hx
    change e x = y.1 at hxy
    rw [← hxy, e.symm_apply_apply]
    exact hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    change (K.map e.toHom).Adj (e x) (e y) ↔ K.Adj x y
    simp only [Subgraph.map_adj, Relation.Map]
    exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ (e.injective ha ▸ e.injective hb ▸ hab),
      fun h ↦ ⟨x, y, h, rfl, rfl⟩⟩

private lemma walk_isIsometric_map_iff (e : G ≃g H) {u v : V} {p : G.Walk u v} :
    (p.map e.toHom).toSubgraph.IsIsometric ↔ p.toSubgraph.IsIsometric := by
  rw [Walk.toSubgraph_map, Subgraph.isIsometric_iff, Subgraph.isIsometric_iff]
  let φ := isoSubgraphMapOfIso e p.toSubgraph
  constructor
  · intro h x y
    calc p.toSubgraph.coe.edist x y
        = (p.toSubgraph.map e.toHom).coe.edist (φ x) (φ y) := (φ.edist_eq x y).symm
      _ = H.edist (φ x).1 (φ y).1 := h (φ x) (φ y)
      _ = G.edist x.1 y.1 := e.edist_eq x.1 y.1
  · intro h x y
    calc (p.toSubgraph.map e.toHom).coe.edist x y
        = p.toSubgraph.coe.edist (φ.symm x) (φ.symm y) := by simp
      _ = G.edist (φ.symm x).1 (φ.symm y).1 := h (φ.symm x) (φ.symm y)
      _ = H.edist (e (φ.symm x).1) (e (φ.symm y).1) := (e.edist_eq _ _).symm
      _ = H.edist x.1 y.1 := by
          change H.edist (e (e.symm x.1)) (e (e.symm y.1)) = H.edist x.1 y.1
          simp [RelIso.apply_symm_apply]

/-- Graph isomorphisms preserve the isometric cycle number `iso`. -/
theorem iso_eq_of_iso (e : G ≃g H) : iso G = iso H := by
  have heq :
      {k : ℕ | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.toSubgraph.IsIsometric ∧
        c.length = k} =
      {k : ℕ | ∃ (w : W) (c' : H.Walk w w),
        c'.IsCycle ∧ c'.toSubgraph.IsIsometric ∧ c'.length = k} := by
    ext k
    constructor
    · rintro ⟨u, c, hc, hiso, hlen⟩
      exact ⟨e u, c.map e.toHom, hc.map e.injective,
        (walk_isIsometric_map_iff e).mpr hiso, by simpa using hlen⟩
    · rintro ⟨w, c', hc', hiso', hlen⟩
      exact ⟨e.symm w, c'.map e.symm.toHom, hc'.map e.symm.injective,
        (walk_isIsometric_map_iff e.symm).mpr hiso', by simpa using hlen⟩
  simp only [iso_def, heq]

/-- Graph isomorphisms preserve the chordality `chordality`. -/
theorem chordality_eq_of_iso (e : G ≃g H) : chordality G = chordality H := by
  have heq :
      {k : ℕ | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.IsChordless ∧ c.length = k} =
      {k : ℕ | ∃ (w : W) (c' : H.Walk w w), c'.IsCycle ∧ c'.IsChordless ∧ c'.length = k} := by
    ext k
    constructor
    · rintro ⟨u, c, hc, hcl, hlen⟩
      exact ⟨e u, c.map e.toHom, hc.map e.injective,
        (walk_isChordless_map_iff e).mpr hcl, by simpa using hlen⟩
    · rintro ⟨w, c', hc', hcl', hlen⟩
      exact ⟨e.symm w, c'.map e.symm.toHom, hc'.map e.symm.injective,
        (walk_isChordless_map_iff e.symm).mpr hcl', by simpa using hlen⟩
  simp only [chordality_def, heq]

end IsoAndChordality

/-! ### 7. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma cycleGraph_mem_edges_add_one (n : ℕ) (x : Fin (n + 3)) :
    s(x, x + 1) ∈ (cycleGraph.cycle n).edges := by
  rw [Walk.mk_mem_edges_iff_exists]
  have hget (k : ℕ) (hk : k ≤ n + 3) :
      ((cycleGraph.cycle n).getVert k).val = (n + 3 - k) % (n + 3) := by
    rw [cycleGraph.getVert_cycle hk]
  have h1 : (1 : Fin (n + 3)).val = 1 := by simp
  by_cases hxlast : x.val = n + 2
  · refine ⟨0, by simp, Sym2.eq_iff.2 (.inr ⟨?_, ?_⟩)⟩ <;> apply Fin.ext
    · rw [hget 0 (by omega), Fin.val_add, hxlast, h1, show n + 2 + 1 = n + 3 by omega]; rfl
    · rw [hget 1 (by omega), hxlast, show n + 3 - 1 = n + 2 by omega, Nat.mod_eq_of_lt (by omega)]
  · refine ⟨n + 2 - x.val, by simp; omega, Sym2.eq_iff.2 (.inr ⟨?_, ?_⟩)⟩ <;> apply Fin.ext
    · rw [hget _ (by omega), Fin.val_add, h1, show n + 3 - (n + 2 - x.val) = x.val + 1 by omega]
    · rw [hget _ (by omega), show n + 3 - (n + 2 - x.val + 1) = x.val by omega,
        Nat.mod_eq_of_lt x.isLt]

private lemma cycleGraph_mem_edges_of_adj (n : ℕ) {u v : Fin (n + 3)}
    (hadj : (cycleGraph (n + 3)).Adj u v) : s(u, v) ∈ (cycleGraph.cycle n).edges := by
  rw [cycleGraph_adj] at hadj
  rcases hadj with h | h
  · have hvu : u = v + 1 := (sub_eq_iff_eq_add.mp h).trans (add_comm 1 v)
    rw [hvu, Sym2.eq_swap]
    exact cycleGraph_mem_edges_add_one n v
  · have huv : v = u + 1 := (sub_eq_iff_eq_add.mp h).trans (add_comm 1 u)
    rw [huv]
    exact cycleGraph_mem_edges_add_one n u

private lemma cycleGraph_toSubgraph_eq_top (n : ℕ) : (cycleGraph.cycle n).toSubgraph = ⊤ := by
  ext a b
  · simp [cycleGraph.mem_support_cycle]
  · rw [Subgraph.top_adj, Walk.adj_toSubgraph_iff_mem_edges]
    exact ⟨fun h ↦ (cycleGraph.cycle n).adj_of_mem_edges h, cycleGraph_mem_edges_of_adj n⟩

/-- The `4`-cycle `cycleGraph 4` is bridgeless. -/
theorem isBridgeless_cycleGraph_four : IsBridgeless (cycleGraph 4) := by
  refine ⟨connected_cycleGraph_add_one, fun e hbr ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : (cycleGraph 4).Adj u v :=
      (hbr.reachable_iff_adj).mp ((connected_cycleGraph_add_one (n := 3)).preconnected u v)
    exact hbr.notMem_edges_of_isCycle (cycleGraph.isCycle_cycle (n := 1))
      (cycleGraph_mem_edges_of_adj 1 hadj)

/-- The `4`-cycle `cycleGraph 4` has isometric cycle number `4`. -/
theorem iso_cycleGraph_four : iso (cycleGraph 4) = 4 := by
  refine le_antisymm (sSup_nat_le ?_) ?_
  · rintro k ⟨u, c, hc, _, rfl⟩
    simpa using cycle_length_le_card hc
  · have hiso : (cycleGraph.cycle 1).toSubgraph.IsIsometric := by
      rw [cycleGraph_toSubgraph_eq_top 1, Subgraph.isIsometric_iff]
      intro a b
      exact (Subgraph.topIso.edist_eq a b).symm
    have hlen := cycle_length_le_iso (cycleGraph.isCycle_cycle (n := 1)) hiso
    simpa using hlen

/-- The `4`-cycle `cycleGraph 4` has chordality `4`. -/
theorem chordality_cycleGraph_four : chordality (cycleGraph 4) = 4 := by
  refine le_antisymm (sSup_nat_le ?_) ?_
  · rintro k ⟨u, c, hc, _, rfl⟩
    simpa using cycle_length_le_card hc
  · have hle := iso_le_chordality (cycleGraph 4)
    rw [iso_cycleGraph_four] at hle
    exact hle

/-- The `3`-vertex path `pathGraph 3` is connected yet fails to be bridgeless. -/
theorem not_isBridgeless_pathGraph_three : ¬ IsBridgeless (pathGraph 3) := by
  intro hbr
  have hadj : (pathGraph 3).Adj 0 1 := by decide
  have hbridge : (pathGraph 3).IsBridge s(0, 1) :=
    isAcyclic_iff_forall_adj_isBridge.mp (isAcyclic_pathGraph 3) hadj
  exact hbr.not_isBridge s(0, 1) hbridge

end Witnesses

end Papers.arxiv_1011_0620
