module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kowalczyk, Jin-Yi Cai, "Holant
   Problems for Regular Graphs with Complex Edge Functions", arXiv:1001.0464v2,
   https://arxiv.org/abs/1001.0464v2. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0464.PlanarFaces
public import Papers.arxiv_1001_0464.PlanarPartition

import Mathlib.Data.List.GetD

/-!
# Planar Edge-Subdivision with Pendant Pins (`subdivideEdgeTag`)

Defines the single-pass edge subdivision surgery `subdivideEdgeTag` / `subdivideEdgeTagPlane`,
which replaces every `targetTag` edge `(u, v)` of a labeled 3-regular grid by two half-edges
`(u, w)` (tag `outTag1`), `(w, v)` (tag `outTag2`), and a fresh unary pin `(w, pinTag)` at
midpoint `w = base + 2 * e`, and proves preservation of `IsValidLabeledReg3Grid` and
`IsPlaneLabeledReg3Grid`.

Exact Holant evaluation, polynomial-time compilation, and Gadgets 1–3 (`applyGadget1/2/3`)
live in `Papers/arxiv-1001.0464/GadgetsSubdivEval.lean`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate

/-! ### Edge-Subdivision Surgery (`subdivideEdgeTag` & `subdivideEdgeTagPlane`) -/

/-- Replace every edge of index `e` with label `targetTag` in `G` by `(u, w)` (label `outTag1`),
`(w, v)` (label `outTag2`), and a fresh unary pin `(w, pinTag)` at midpoint `w = base + 2 * e`. -/
@[expose] def subdivideEdgeTag (G : LabeledReg3Grid)
    (targetTag outTag1 outTag2 pinTag : ℕ) : LabeledReg3Grid :=
  let m := G.graph.edges.length
  let base := G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length
  let repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
  let newVerts := repEdges.map fun e => base + 2 * e
  let firstEdges := G.graph.edges.zipIdx.map fun q =>
    if G.edgeLabels.getD q.2 0 = targetTag then (q.1.1, base + 2 * q.2) else q.1
  let secondEdges := repEdges.map fun e => (base + 2 * e, (G.graph.edges.getD e (0, 0)).2)
  let firstLabels := G.edgeLabels.map fun t => if t = targetTag then outTag1 else t
  let secondLabels := List.replicate repEdges.length outTag2
  let newPins := repEdges.map fun e => (base + 2 * e, pinTag)
  { graph := ⟨G.graph.vertices ++ newVerts, firstEdges ++ secondEdges⟩
    edgeLabels := firstLabels ++ secondLabels
    unaryPins := G.unaryPins ++ newPins }

theorem subdivideEdgeTag_graph_vertices (G : LabeledReg3Grid)
    (targetTag outTag1 outTag2 pinTag : ℕ) :
    (subdivideEdgeTag G targetTag outTag1 outTag2 pinTag).graph.vertices =
      let m := G.graph.edges.length
      let base := G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length
      let repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
      G.graph.vertices ++ repEdges.map fun e => base + 2 * e := rfl

theorem subdivideEdgeTag_graph_edges (G : LabeledReg3Grid)
    (targetTag outTag1 outTag2 pinTag : ℕ) :
    (subdivideEdgeTag G targetTag outTag1 outTag2 pinTag).graph.edges =
      let m := G.graph.edges.length
      let base := G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length
      let repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
      (G.graph.edges.zipIdx.map fun q =>
        if G.edgeLabels.getD q.2 0 = targetTag then (q.1.1, base + 2 * q.2) else q.1) ++
      repEdges.map fun e => (base + 2 * e, (G.graph.edges.getD e (0, 0)).2) := rfl

theorem subdivideEdgeTag_edgeLabels (G : LabeledReg3Grid)
    (targetTag outTag1 outTag2 pinTag : ℕ) :
    (subdivideEdgeTag G targetTag outTag1 outTag2 pinTag).edgeLabels =
      let m := G.graph.edges.length
      let repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
      (G.edgeLabels.map fun t => if t = targetTag then outTag1 else t) ++
        List.replicate repEdges.length outTag2 := rfl

theorem subdivideEdgeTag_unaryPins (G : LabeledReg3Grid)
    (targetTag outTag1 outTag2 pinTag : ℕ) :
    (subdivideEdgeTag G targetTag outTag1 outTag2 pinTag).unaryPins =
      let m := G.graph.edges.length
      let base := G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length
      let repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
      G.unaryPins ++ repEdges.map fun e => (base + 2 * e, pinTag) := rfl

/-- Planar rotation-certificate transform for `subdivideEdgeTag`: folds
`subdivideEdgeWithPinCert` over every `targetTag` edge index, then stably partitions all
pendant pin edges (`L` original + `repEdges.length` new) to the end. -/
@[expose] def subdivideEdgeTagCert (G : LabeledReg3Grid) (c : RotationCertificate)
    (targetTag : ℕ) : RotationCertificate :=
  let m := G.graph.edges.length
  let L := G.unaryPins.length
  let repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
  let cFold := repEdges.foldl (fun cCur e => subdivideEdgeWithPinCert cCur e) c
  let flags : List Bool :=
    List.replicate m false ++ List.replicate L true ++
      repEdges.flatMap fun _ => [false, true]
  partitionEdgesCert cFold flags

/-- Combined planar edge-tag subdivision on `(LabeledReg3Grid × RotationCertificate)`. -/
@[expose] def subdivideEdgeTagPlane (p : LabeledReg3Grid × RotationCertificate)
    (targetTag outTag1 outTag2 pinTag : ℕ) : LabeledReg3Grid × RotationCertificate :=
  (subdivideEdgeTag p.1 targetTag outTag1 outTag2 pinTag,
    subdivideEdgeTagCert p.1 p.2 targetTag)

@[simp] theorem subdivideEdgeTagPlane_fst (p : LabeledReg3Grid × RotationCertificate)
    (targetTag outTag1 outTag2 pinTag : ℕ) :
    (subdivideEdgeTagPlane p targetTag outTag1 outTag2 pinTag).1 =
      subdivideEdgeTag p.1 targetTag outTag1 outTag2 pinTag := rfl

@[simp] theorem subdivideEdgeTagPlane_snd (p : LabeledReg3Grid × RotationCertificate)
    (targetTag outTag1 outTag2 pinTag : ℕ) :
    (subdivideEdgeTagPlane p targetTag outTag1 outTag2 pinTag).2 =
      subdivideEdgeTagCert p.1 p.2 targetTag := rfl

/-! ### 3-Regularity Preservation (`isValidLabeledReg3Grid_subdivideEdgeTag`) -/

theorem isValidLabeledReg3Grid_subdivideEdgeTag {G : LabeledReg3Grid}
    (targetTag outTag1 outTag2 pinTag : ℕ) (hG : IsValidLabeledReg3Grid G) :
    IsValidLabeledReg3Grid (subdivideEdgeTag G targetTag outTag1 outTag2 pinTag) := by
  obtain ⟨hGnod, hGelen, hGend, hGpin, hGdeg⟩ := hG
  let m := G.graph.edges.length
  let maxV := G.graph.vertices.foldl max 0
  let L := G.unaryPins.length
  let base := maxV + 1 + L
  let repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
  have hGvert_le : ∀ v ∈ G.graph.vertices, v ≤ maxV := (le_foldl_max G.graph.vertices 0).2
  have hrep_nodup : repEdges.Nodup := List.nodup_range.filter _
  have hrep_lt : ∀ e ∈ repEdges, e < m ∧ G.edgeLabels.getD e 0 = targetTag := by
    intro e he
    exact ⟨List.mem_range.mp (List.mem_filter.mp he).1,
      of_decide_eq_true (List.mem_filter.mp he).2⟩
  have hmem_rep : ∀ e, e ∈ repEdges ↔ e < m ∧ G.edgeLabels.getD e 0 = targetTag := fun e => by
    simp [repEdges, List.mem_filter, List.mem_range, decide_eq_true_eq]
  have hnodNew : (repEdges.map fun e => base + 2 * e).Nodup :=
    hrep_nodup.map fun a b h => by omega
  have hdisjGN : ∀ v ∈ G.graph.vertices, ∀ w ∈ repEdges.map (fun e => base + 2 * e), v ≠ w := by
    intro v hv w hw hvw
    subst hvw
    have hle := hGvert_le v hv
    obtain ⟨e, _, he⟩ := List.mem_map.mp hw
    omega
  refine ⟨List.nodup_append.mpr ⟨hGnod, hnodNew, hdisjGN⟩, ?_, ?_, ?_, ?_⟩
  · -- edgeLabels.length = edges.length
    simp [subdivideEdgeTag, hGelen]
  · -- edge endpoints declared
    intro ed hed
    simp only [subdivideEdgeTag] at hed ⊢
    rcases List.mem_append.mp hed with hed | hed
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hed
      obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hq
      have hi' : i < m := by simpa [m] using hi
      have hq1 : q.1 = G.graph.edges[i] := by
        have := congrArg Prod.fst hqi.symm; simpa using this
      have hq2 : q.2 = i := by
        have := congrArg Prod.snd hqi.symm; simpa using this
      have hend := hGend _ (hq1 ▸ List.getElem_mem hi')
      by_cases ht : G.edgeLabels.getD q.2 0 = targetTag
      · rw [ite_eq_left ht]
        exact ⟨List.mem_append_left _ hend.1,
          List.mem_append_right _
            (List.mem_map.mpr ⟨q.2, (hmem_rep q.2).mpr ⟨hq2 ▸ hi', ht⟩, rfl⟩)⟩
      · rw [ite_eq_right ht]
        exact ⟨List.mem_append_left _ hend.1, List.mem_append_left _ hend.2⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hed
      have hlt := (hrep_lt e he).1
      rw [List.getD_eq_getElem _ _ hlt]
      exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩),
        List.mem_append_left _ (hGend _ (List.getElem_mem hlt)).2⟩
  · -- unaryPins endpoints declared
    intro p hp
    simp only [subdivideEdgeTag] at hp ⊢
    rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_append_left _ (hGpin p hp)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  · -- degree + pinDeg = 3 for every declared vertex
    intro v hv
    have hsplitDeg : ∀ x,
        vertDeg (subdivideEdgeTag G targetTag outTag1 outTag2 pinTag).graph x =
          vertDeg ⟨[], G.graph.edges.zipIdx.map fun q =>
            if G.edgeLabels.getD q.2 0 = targetTag then (q.1.1, base + 2 * q.2) else q.1⟩ x +
          vertDeg ⟨[], repEdges.map fun e => (base + 2 * e, (G.graph.edges.getD e (0, 0)).2)⟩ x :=
      fun x => by
        dsimp only [subdivideEdgeTag]
        rw [vertDeg_append]
        congr 1
    rw [hsplitDeg v]
    rcases List.mem_append.mp hv with hvG | hvNew
    · -- Original vertex v ∈ G.graph.vertices
      have hvle := hGvert_le v hvG
      have hpinEq :
          pinDeg (subdivideEdgeTag G targetTag outTag1 outTag2 pinTag) v = pinDeg G v := by
        rw [pinDeg_eq_countP, pinDeg_eq_countP, subdivideEdgeTag_unaryPins, List.countP_append]
        have hz : (repEdges.map fun e => (base + 2 * e, pinTag)).countP
            (fun p => decide (p.1 = v)) = 0 := by
          rw [List.countP_eq_zero]
          intro p hp; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
          simp only [decide_eq_true_eq]; omega
        change G.unaryPins.countP (fun p => decide (p.1 = v)) +
          (repEdges.map fun e => (base + 2 * e, pinTag)).countP (fun p => decide (p.1 = v)) = _
        rw [hz, add_zero]
      have hdegEq :
          vertDeg ⟨[], G.graph.edges.zipIdx.map fun q =>
            if G.edgeLabels.getD q.2 0 = targetTag then (q.1.1, base + 2 * q.2) else q.1⟩ v +
          vertDeg ⟨[], repEdges.map fun e => (base + 2 * e, (G.graph.edges.getD e (0, 0)).2)⟩ v =
          vertDeg G.graph v := by
        rw [vertDeg_eq_sum_edges, vertDeg_eq_sum_edges, vertDeg_eq_sum_edges,
          List.map_map, List.map_map]
        have h1 : ∀ (l : List (ℕ × ℕ)) (off : ℕ),
            ((l.zipIdx off).map fun q =>
              (if (if G.edgeLabels.getD q.2 0 = targetTag then (q.1.1, base + 2 * q.2) else q.1).1
                  = v then 1 else 0) +
              (if (if G.edgeLabels.getD q.2 0 = targetTag then (q.1.1, base + 2 * q.2) else q.1).2
                  = v then 1 else 0)).sum +
            (((List.range l.length).map (· + off)).filter
              (fun e => decide (G.edgeLabels.getD e 0 = targetTag)) |>.map fun e =>
                (if base + 2 * e = v then 1 else 0) +
                (if (l.getD (e - off) (0, 0)).2 = v then 1 else 0)).sum =
            (l.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons e l ih =>
              intro off
              have hne : base + 2 * off ≠ v := by omega
              have hrng : ((List.range (l.length + 1)).map (· + off)) =
                  off :: (List.range l.length).map (· + (off + 1)) := by
                apply List.ext_getElem
                · simp
                · intro i hi _
                  cases i with
                  | zero => simp
                  | succ i => simp; omega
              rw [List.length_cons, hrng, List.zipIdx_cons, List.map_cons, List.sum_cons,
                List.filter_cons, List.map_cons, List.sum_cons]
              have htail :
                  (((List.range l.length).map (· + (off + 1))).filter
                    (fun k => decide (G.edgeLabels.getD k 0 = targetTag)) |>.map fun k =>
                      (if base + 2 * k = v then 1 else 0) +
                      (if ((e :: l).getD (k - off) (0, 0)).2 = v then 1 else 0)) =
                  (((List.range l.length).map (· + (off + 1))).filter
                    (fun k => decide (G.edgeLabels.getD k 0 = targetTag)) |>.map fun k =>
                      (if base + 2 * k = v then 1 else 0) +
                      (if (l.getD (k - (off + 1)) (0, 0)).2 = v then 1 else 0)) := by
                refine List.map_congr_left fun k hk => ?_
                obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hk).1
                have hsub : i + (off + 1) - off = (i + (off + 1) - (off + 1)) + 1 := by omega
                rw [hsub]; rfl
              have hih := ih (off + 1)
              by_cases ht : G.edgeLabels.getD off 0 = targetTag
              · simp only [ht, decide_true, ↓reduceIte, hne, Nat.sub_self, List.getD_cons_zero,
                  List.map_cons, List.sum_cons]
                rw [htail]
                omega
              · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte]
                rw [htail]
                omega
        have hbase := h1 G.graph.edges 0
        have hr0 : (List.range G.graph.edges.length).map (· + 0) =
            List.range G.graph.edges.length := by simp
        simp only [hr0, Nat.sub_zero] at hbase
        simpa [Function.comp_def, repEdges, m] using hbase
      rw [hdegEq, hpinEq]
      exact hGdeg v hvG
    · -- New midpoint vertex v = base + 2 * e (e ∈ repEdges)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hvNew
      have ⟨heLt, heTag⟩ := hrep_lt e he
      have hdeg1 : vertDeg ⟨[], G.graph.edges.zipIdx.map fun q =>
          if G.edgeLabels.getD q.2 0 = targetTag then (q.1.1, base + 2 * q.2) else q.1⟩
          (base + 2 * e) = 1 := by
        rw [vertDeg_eq_sum_edges, List.map_map]
        have h := sum_map_eq_single G.graph.edges.zipIdx
          (fun q =>
            (if (if G.edgeLabels.getD q.2 0 = targetTag then (q.1.1, base + 2 * q.2) else q.1).1 =
                base + 2 * e then 1 else 0) +
            (if (if G.edgeLabels.getD q.2 0 = targetTag then (q.1.1, base + 2 * q.2) else q.1).2 =
                base + 2 * e then 1 else 0)) e (by simpa [m] using heLt) fun j hj hne => by
          have hj' : j < m := by simpa [m] using hj
          simp only [List.getElem_zipIdx, Nat.zero_add]
          have h1 := hGvert_le _ (hGend _ (List.getElem_mem hj')).1
          have h2 := hGvert_le _ (hGend _ (List.getElem_mem hj')).2
          split_ifs <;> omega
        simp only [List.getElem_zipIdx, Nat.zero_add, heTag, ↓reduceIte] at h
        have h1 := hGvert_le _ (hGend _ (List.getElem_mem heLt)).1
        have hne1 : G.graph.edges[e].1 ≠ base + 2 * e := by omega
        simpa [Function.comp_def, hne1] using h
      have hdeg2 : vertDeg ⟨[], repEdges.map fun k =>
          (base + 2 * k, (G.graph.edges.getD k (0, 0)).2)⟩ (base + 2 * e) = 1 := by
        rw [vertDeg_eq_sum_edges, List.map_map]
        obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp he
        have h := sum_map_eq_single repEdges
          (fun k => (if base + 2 * k = base + 2 * e then 1 else 0) +
            (if (G.graph.edges.getD k (0, 0)).2 = base + 2 * e then 1 else 0)) j hj
          fun i hi hne => by
            have hkNe : repEdges[i] ≠ e := by
              intro hEq; apply hne
              exact (List.Nodup.getElem_inj_iff hrep_nodup).mp (hEq.trans hjEq.symm)
            have hiLt := (hrep_lt _ (List.getElem_mem hi)).1
            rw [List.getD_eq_getElem _ _ hiLt]
            have h2 := hGvert_le _ (hGend _ (List.getElem_mem hiLt)).2
            have hne2 : G.graph.edges[repEdges[i]].2 ≠ base + 2 * e := by omega
            simp [hkNe, hne2]
        rw [hjEq, List.getD_eq_getElem _ _ heLt] at h
        have h2 := hGvert_le _ (hGend _ (List.getElem_mem heLt)).2
        have hne2 : G.graph.edges[e].2 ≠ base + 2 * e := by omega
        simpa [Function.comp_def, hne2] using h
      have hpin1 : pinDeg (subdivideEdgeTag G targetTag outTag1 outTag2 pinTag)
          (base + 2 * e) = 1 := by
        rw [pinDeg_eq_countP, subdivideEdgeTag_unaryPins, List.countP_append]
        have hz : G.unaryPins.countP (fun p => decide (p.1 = base + 2 * e)) = 0 := by
          rw [List.countP_eq_zero]; intro p hp
          have := hGvert_le _ (hGpin p hp); simp only [decide_eq_true_eq]; omega
        have hc : (repEdges.map fun k => (base + 2 * k, pinTag)).countP
            (fun p => decide (p.1 = base + 2 * e)) = 1 := by
          rw [List.countP_map]
          have hcon :
              (fun k => decide (base + 2 * k = base + 2 * e)) = (fun k => decide (k = e)) :=
            funext fun k => by by_cases h : k = e <;> simp [h]
          change repEdges.countP (fun k => decide (base + 2 * k = base + 2 * e)) = 1
          rw [hcon, List.countP_eq_length_filter]
          have hfilt : repEdges.filter (fun k => decide (k = e)) = [e] := by
            have hgen :
                ∀ (l : List ℕ), l.Nodup → e ∈ l → l.filter (fun k => decide (k = e)) = [e] :=
              fun l hnod hmem => by
                induction l with
                | nil => simp at hmem
                | cons a l ih =>
                    rw [List.nodup_cons] at hnod
                    simp only [List.filter_cons]
                    rcases List.mem_cons.mp hmem with rfl | hmem
                    · simp only [decide_true, ↓reduceIte]
                      congr 1; rw [List.filter_eq_nil_iff]
                      intro x hx; simp only [decide_eq_true_eq]
                      exact fun hxe => hnod.1 (hxe ▸ hx)
                    · have hne : a ≠ e := fun hae => hnod.1 (hae ▸ hmem)
                      simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
                      exact ih hnod.2 hmem
            exact hgen repEdges hrep_nodup he
          rw [hfilt]; rfl
        change G.unaryPins.countP (fun p => decide (p.1 = base + 2 * e)) +
          (repEdges.map fun k => (base + 2 * k, pinTag)).countP
            (fun p => decide (p.1 = base + 2 * e)) = 1
        rw [hz, hc, zero_add]
      rw [hdeg1, hdeg2, hpin1]

/-! ### Genus-Zero Preservation (`isPlaneLabeledReg3Grid_subdivideEdgeTagPlane`) -/

theorem isPlaneLabeledReg3Grid_subdivideEdgeTagPlane {p : LabeledReg3Grid × RotationCertificate}
    (targetTag outTag1 outTag2 pinTag : ℕ) (hp : IsPlaneLabeledReg3Grid p) :
    IsPlaneLabeledReg3Grid (subdivideEdgeTagPlane p targetTag outTag1 outTag2 pinTag) := by
  obtain ⟨hG, hc⟩ := hp
  refine ⟨isValidLabeledReg3Grid_subdivideEdgeTag targetTag outTag1 outTag2 pinTag hG, ?_⟩
  have ⟨hGnod, hGelen, hGend, hGpin, _⟩ := hG
  let G := p.1
  let c := p.2
  let m := G.graph.edges.length
  let L := G.unaryPins.length
  let maxV := G.graph.vertices.foldl max 0
  let base := maxV + 1 + L
  let repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
  have hGvert_le : ∀ v ∈ G.graph.vertices, v ≤ maxV := (le_foldl_max G.graph.vertices 0).2
  have hrep_nodup : repEdges.Nodup := List.nodup_range.filter _
  have hrep_lt : ∀ e ∈ repEdges, e < m ∧ G.edgeLabels.getD e 0 = targetTag := fun e he =>
    ⟨List.mem_range.mp (List.mem_filter.mp he).1, of_decide_eq_true (List.mem_filter.mp he).2⟩
  have hrep_pw : repEdges.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  let stepG : Graph → ℕ → Graph := fun H e =>
    subdivideEdgeWithPinGraph H e (base + 2 * e) (base + 2 * e + 1)
  let stepC : RotationCertificate → ℕ → RotationCertificate := fun cCur e =>
    subdivideEdgeWithPinCert cCur e
  have hfoldInv : ∀ t ≤ repEdges.length,
      let Ht := (repEdges.take t).foldl stepG (pinGraph G)
      let ct := (repEdges.take t).foldl stepC c
      Ht.edges.length = m + L + 2 * t ∧
      Ht.vertices = (pinGraph G).vertices ++
        (repEdges.take t).flatMap (fun e => [base + 2 * e, base + 2 * e + 1]) ∧
      Ht.edges =
        (G.graph.edges.zipIdx.map fun q =>
          if q.2 ∈ repEdges.take t then (q.1.1, base + 2 * q.2) else q.1) ++
        (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)) ++
        (repEdges.take t).flatMap (fun e =>
          [(base + 2 * e, (G.graph.edges.getD e (0, 0)).2), (base + 2 * e, base + 2 * e + 1)]) ∧
      (∀ v ∈ Ht.incidenceVertices, v ∈ Ht.vertices) ∧
      verifyGenusZero Ht ct = true := by
    intro t
    induction t with
    | zero =>
        intro _
        have hdecl : ∀ v ∈ (pinGraph G).incidenceVertices, v ∈ (pinGraph G).vertices := by
          rw [endpointsDeclared_iff]; intro e he
          simp only [pinGraph_edges, pinGraph_vertices] at he ⊢
          rcases List.mem_append.mp he with he | he
          · exact ⟨List.mem_append_left _ (hGend e he).1, List.mem_append_left _ (hGend e he).2⟩
          · obtain ⟨pk, hpk, rfl⟩ := List.mem_map.mp he
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hpk
            simp only [List.length_zipIdx] at hidx
            simp only [List.getElem_zipIdx, Nat.zero_add]
            exact ⟨List.mem_append_left _ (hGpin _ (List.getElem_mem hidx)),
              List.mem_append_right _ (List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩)⟩
        refine ⟨by simp [m, L], by simp, ?_, by simpa using hdecl, by simpa using hc⟩
        simp only [List.take_zero, List.foldl_nil, List.not_mem_nil, ↓reduceIte,
          List.flatMap_nil, List.append_nil, pinGraph_edges]
        congr 1
        apply List.ext_getElem <;> simp
    | succ t ih =>
        intro ht
        obtain ⟨hElen, hVeq, hEeq, hdecl, hgen⟩ := ih (by omega)
        set Ht := (repEdges.take t).foldl stepG (pinGraph G)
        set ct := (repEdges.take t).foldl stepC c
        set e := repEdges[t]'(by omega)
        have heLt : e < m := (hrep_lt e (List.getElem_mem _)).1
        have htake : repEdges.take (t + 1) = repEdges.take t ++ [e] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
        have heNotIn : e ∉ repEdges.take t := by
          intro hmem
          obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hmem
          have hiT : i < t := by rw [List.length_take] at hi; omega
          rw [List.getElem_take] at hiEq
          have hlt := (List.pairwise_iff_getElem.mp hrep_pw) i t (by omega) (by omega) hiT
          omega
        have hfresh : ∀ d : ℕ, d < 2 → base + 2 * e + d ∉ Ht.vertices := by
          intro d hd hmem
          rw [hVeq] at hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · simp only [pinGraph_vertices] at hmem
            rcases List.mem_append.mp hmem with hmem | hmem
            · have := hGvert_le _ hmem; omega
            · obtain ⟨k, hk, hkEq⟩ := List.mem_map.mp hmem
              have := List.mem_range.mp hk; rw [pinVert_eq_add] at hkEq; omega
          · obtain ⟨e', he', heMem⟩ := List.mem_flatMap.mp hmem
            have hne : e' ≠ e := fun h => heNotIn (h ▸ he')
            simp only [List.mem_cons, List.not_mem_nil, or_false] at heMem
            rcases heMem with h1 | h1 <;> omega
        have hStepGen : verifyGenusZero (stepG Ht e) (stepC ct e) = true :=
          verifyGenusZero_subdivideEdgeWithPin (by rw [hElen]; omega)
            (hfresh 0 (by omega)) (hfresh 1 (by omega)) (by omega) hdecl hgen
        have hGetE : Ht.edges.getD e (0, 0) = G.graph.edges.getD e (0, 0) := by
          rw [List.getD_eq_getElem _ _ (by rw [hElen]; omega),
            List.getD_eq_getElem _ _ heLt]
          have hlt1 : e < (G.graph.edges.zipIdx.map fun q =>
              if q.2 ∈ repEdges.take t then (q.1.1, base + 2 * q.2) else q.1).length := by
            simp [m, heLt]
          have hlt2 : e < ((G.graph.edges.zipIdx.map fun q =>
              if q.2 ∈ repEdges.take t then (q.1.1, base + 2 * q.2) else q.1) ++
              (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2))).length := by
            simp only [List.length_append, List.length_map, List.length_zipIdx]; omega
          simp only [hEeq]
          rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1,
            List.getElem_map, List.getElem_zipIdx]
          simp [heNotIn]
        dsimp only
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hNewElen : (stepG Ht e).edges.length = m + L + 2 * (t + 1) := by
          simp only [stepG, subdivideEdgeWithPinGraph_edges, List.length_append, List.length_map,
            List.length_zipIdx, List.length_cons, List.length_nil, hElen]; omega
        have hNewVeq : (stepG Ht e).vertices = (pinGraph G).vertices ++
            (repEdges.take t ++ [e]).flatMap (fun k => [base + 2 * k, base + 2 * k + 1]) := by
          simp only [stepG, subdivideEdgeWithPinGraph_vertices, hVeq, List.flatMap_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
        have hNewEeq : (stepG Ht e).edges =
            (G.graph.edges.zipIdx.map fun q =>
              if q.2 ∈ repEdges.take t ++ [e] then (q.1.1, base + 2 * q.2) else q.1) ++
            (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)) ++
            (repEdges.take t ++ [e]).flatMap (fun k =>
              [(base + 2 * k, (G.graph.edges.getD k (0, 0)).2),
               (base + 2 * k, base + 2 * k + 1)]) := by
          simp only [stepG, subdivideEdgeWithPinGraph_edges, hGetE, List.flatMap_append,
            List.flatMap_cons, List.flatMap_nil, List.append_nil]
          rw [← List.append_assoc]
          congr 1
          apply List.ext_getElem
          · simp [hElen, m, L]; omega
          · intro i hi _
            have hi' : i < Ht.edges.length := by simpa using hi
            simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
            by_cases hiM : i < m
            · have hlt1 : i < (G.graph.edges.zipIdx.map fun q =>
                  if q.2 ∈ repEdges.take t then (q.1.1, base + 2 * q.2) else q.1).length := by
                simp [m, hiM]
              have hlt2 : i < ((G.graph.edges.zipIdx.map fun q =>
                  if q.2 ∈ repEdges.take t then (q.1.1, base + 2 * q.2) else q.1) ++
                  (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2))).length := by
                simp only [List.length_append, List.length_map, List.length_zipIdx]; omega
              have hlt1' : i < (G.graph.edges.zipIdx.map fun q =>
                  if q.2 ∈ repEdges.take t ++ [e] then (q.1.1, base + 2 * q.2) else q.1).length :=
                by simp [m, hiM]
              have hlt2' : i < ((G.graph.edges.zipIdx.map fun q =>
                  if q.2 ∈ repEdges.take t ++ [e] then (q.1.1, base + 2 * q.2) else q.1) ++
                  (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2))).length := by
                simp only [List.length_append, List.length_map, List.length_zipIdx]; omega
              rw [List.getElem_append_left hlt2', List.getElem_append_left hlt1',
                List.getElem_map, List.getElem_zipIdx]
              simp only [Nat.zero_add]
              by_cases hie : i = e
              · subst hie
                rw [ite_eq_left rfl, List.getD_eq_getElem _ _ heLt]
                simp
              · rw [ite_eq_right hie]
                have hget : Ht.edges[i] =
                    if i ∈ repEdges.take t then (G.graph.edges[i].1, base + 2 * i)
                    else G.graph.edges[i] := by
                  simp only [hEeq]
                  rw [List.getElem_append_left hlt2, List.getElem_append_left hlt1,
                    List.getElem_map, List.getElem_zipIdx]
                  simp
                rw [hget]
                simp [hie]
            · have hne : i ≠ e := by omega
              rw [ite_eq_right hne]
              by_cases hiML : i < m + L
              · have hge1 : (G.graph.edges.zipIdx.map fun q =>
                    if q.2 ∈ repEdges.take t ++ [e] then (q.1.1, base + 2 * q.2) else q.1).length
                    ≤ i := by simp only [List.length_map, List.length_zipIdx]; omega
                have hlt2' : i < ((G.graph.edges.zipIdx.map fun q =>
                    if q.2 ∈ repEdges.take t ++ [e] then (q.1.1, base + 2 * q.2) else q.1) ++
                    (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2))).length := by
                  simp only [List.length_append, List.length_map, List.length_zipIdx]; omega
                have hge1o : (G.graph.edges.zipIdx.map fun q =>
                    if q.2 ∈ repEdges.take t then (q.1.1, base + 2 * q.2) else q.1).length ≤ i :=
                  by simp only [List.length_map, List.length_zipIdx]; omega
                have hlt2o : i < ((G.graph.edges.zipIdx.map fun q =>
                    if q.2 ∈ repEdges.take t then (q.1.1, base + 2 * q.2) else q.1) ++
                    (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2))).length := by
                  simp only [List.length_append, List.length_map, List.length_zipIdx]; omega
                simp only [hEeq]
                rw [List.getElem_append_left hlt2o, List.getElem_append_right hge1o,
                  List.getElem_append_left hlt2', List.getElem_append_right hge1]
                simp only [List.length_map, List.length_zipIdx]
              · have hge2o : ((G.graph.edges.zipIdx.map fun q =>
                    if q.2 ∈ repEdges.take t then (q.1.1, base + 2 * q.2) else q.1) ++
                    (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2))).length ≤ i := by
                  simp only [List.length_append, List.length_map, List.length_zipIdx]; omega
                have hge2' : ((G.graph.edges.zipIdx.map fun q =>
                    if q.2 ∈ repEdges.take t ++ [e] then (q.1.1, base + 2 * q.2) else q.1) ++
                    (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2))).length ≤ i := by
                  simp only [List.length_append, List.length_map, List.length_zipIdx]; omega
                simp only [hEeq]
                rw [List.getElem_append_right hge2o, List.getElem_append_right hge2']
                simp only [List.length_append, List.length_map, List.length_zipIdx]
        have hNewDecl : ∀ v ∈ (stepG Ht e).incidenceVertices, v ∈ (stepG Ht e).vertices := by
          rw [endpointsDeclared_iff] at hdecl ⊢
          intro ed hed
          simp only [stepG, subdivideEdgeWithPinGraph_edges,
            subdivideEdgeWithPinGraph_vertices] at hed ⊢
          rcases List.mem_append.mp hed with hed | hed
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hed
            by_cases hqe : q.2 = e
            · rw [ite_eq_left hqe, List.getD_eq_getElem _ _ (by rw [hElen]; omega)]
              exact ⟨List.mem_append_left _ (hdecl _ (List.getElem_mem _)).1,
                List.mem_append_right _ (by simp)⟩
            · rw [ite_eq_right hqe]
              obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hq
              have hi' : i < Ht.edges.length := by simpa using hi
              have hq1 : q.1 = Ht.edges[i] := by
                have := congrArg Prod.fst hqi.symm; simpa using this
              have h := hdecl _ (hq1 ▸ List.getElem_mem hi')
              exact ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hed
            rcases hed with rfl | rfl
            · rw [List.getD_eq_getElem _ _ (by rw [hElen]; omega)]
              exact ⟨List.mem_append_right _ (by simp),
                List.mem_append_left _ (hdecl _ (List.getElem_mem _)).2⟩
            · exact ⟨List.mem_append_right _ (by simp), List.mem_append_right _ (by simp)⟩
        exact ⟨hNewElen, hNewVeq, hNewEeq, hNewDecl, hStepGen⟩
  obtain ⟨hElenF, hVeqF, hEeqF, hdeclF, hgenF⟩ := hfoldInv repEdges.length le_rfl
  rw [List.take_length] at hElenF hVeqF hEeqF hdeclF hgenF
  set Hfold := repEdges.foldl stepG (pinGraph G)
  set cFold := repEdges.foldl stepC c
  let flags : List Bool :=
    List.replicate m false ++ List.replicate L true ++ repEdges.flatMap fun _ => [false, true]
  have hflFlatLen : (repEdges.flatMap fun _ => [false, true]).length = 2 * repEdges.length := by
    induction repEdges with
    | nil => simp
    | cons _ l ih => simp [List.flatMap_cons, ih]; omega
  have hflLen : flags.length = Hfold.edges.length := by
    simp only [flags, List.length_append, List.length_replicate, hflFlatLen, hElenF]
  have hPartGen : verifyGenusZero (partitionEdgesGraph Hfold flags)
      (partitionEdgesCert cFold flags) = true :=
    verifyGenusZero_partitionEdges hflLen hdeclF hgenF
  have hPartDecl : ∀ v ∈ (partitionEdgesGraph Hfold flags).incidenceVertices,
      v ∈ (partitionEdgesGraph Hfold flags).vertices := by
    rw [endpointsDeclared_iff]; intro e he
    rw [partitionEdgesGraph_edges] at he
    rw [partitionEdgesGraph_vertices]
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have hgi : i < Hfold.edges.length := by
      rw [← hflLen]
      have hidx := List.idxOf_lt_length_iff.mpr hi
      simpa [List.getElem_idxOf] using partitionOldOrder_getElem_lt flags _ hidx
    rw [List.getD_eq_getElem _ _ hgi]
    exact (endpointsDeclared_iff Hfold).mp hdeclF _ (List.getElem_mem hgi)
  let G' := subdivideEdgeTag G targetTag outTag1 outTag2 pinTag
  have hG'valid := isValidLabeledReg3Grid_subdivideEdgeTag targetTag outTag1 outTag2 pinTag hG
  have hPartEdges : (partitionEdgesGraph Hfold flags).edges =
      G'.graph.edges ++
        ((G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)) ++
          repEdges.map fun e => (base + 2 * e, base + 2 * e + 1)) := by
    rw [partitionEdgesGraph_edges_eq hflLen, hEeqF]
    have hfirstEq : (G.graph.edges.zipIdx.map fun q =>
        if q.2 ∈ repEdges then (q.1.1, base + 2 * q.2) else q.1) =
        G.graph.edges.zipIdx.map fun q =>
          if G.edgeLabels.getD q.2 0 = targetTag then (q.1.1, base + 2 * q.2) else q.1 := by
      refine List.map_congr_left fun q hq => ?_
      obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hq
      have hi' : i < m := by simpa [m] using hi
      have hq2 : q.2 = i := by have := congrArg Prod.snd hqi.symm; simpa using this
      have hiff : q.2 ∈ repEdges ↔ G.edgeLabels.getD q.2 0 = targetTag := by
        simp [repEdges, List.mem_filter, List.mem_range, decide_eq_true_eq, hq2, hi']
      by_cases ht : G.edgeLabels.getD q.2 0 = targetTag
      · rw [ite_eq_left (hiff.mpr ht), ite_eq_left ht]
      · rw [ite_eq_right (mt hiff.mp ht), ite_eq_right ht]
    rw [hfirstEq]
    have hzip : ((G.graph.edges.zipIdx.map fun q =>
          if G.edgeLabels.getD q.2 0 = targetTag then (q.1.1, base + 2 * q.2) else q.1) ++
          (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)) ++
          repEdges.flatMap fun e =>
            [(base + 2 * e, (G.graph.edges.getD e (0, 0)).2), (base + 2 * e, base + 2 * e + 1)]).zip
          flags =
        (G.graph.edges.zipIdx.map fun q =>
          if G.edgeLabels.getD q.2 0 = targetTag then (q.1.1, base + 2 * q.2) else q.1).zip
          (List.replicate m false) ++
        (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)).zip (List.replicate L true) ++
        (repEdges.flatMap fun e =>
          [(base + 2 * e, (G.graph.edges.getD e (0, 0)).2), (base + 2 * e, base + 2 * e + 1)]).zip
          (repEdges.flatMap fun _ => [false, true]) := by
      dsimp only [flags]
      rw [List.zip_append (by simp [m, L]), List.zip_append (by simp [m])]
    have hfiltConst : ∀ (l : List (ℕ × ℕ)) (b : Bool),
        ((l.zip (List.replicate l.length b)).filter fun ef => !ef.2).map Prod.fst =
          (if b then [] else l) ∧
        ((l.zip (List.replicate l.length b)).filter fun ef => ef.2).map Prod.fst =
          (if b then l else []) := by
      intro l b
      induction l with
      | nil => cases b <;> simp
      | cons a l ih =>
          cases b <;> simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons,
            List.filter_cons, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
            List.map_cons, ih.1, ih.2, and_self]
    have hfiltPairs : ∀ (l : List ℕ),
        (((l.flatMap fun e =>
            [(base + 2 * e, (G.graph.edges.getD e (0, 0)).2),
             (base + 2 * e, base + 2 * e + 1)]).zip
            (l.flatMap fun _ => [false, true])).filter fun ef => !ef.2).map Prod.fst =
          l.map (fun e => (base + 2 * e, (G.graph.edges.getD e (0, 0)).2)) ∧
        (((l.flatMap fun e =>
            [(base + 2 * e, (G.graph.edges.getD e (0, 0)).2),
             (base + 2 * e, base + 2 * e + 1)]).zip
            (l.flatMap fun _ => [false, true])).filter fun ef => ef.2).map Prod.fst =
          l.map (fun e => (base + 2 * e, base + 2 * e + 1)) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.zip_cons_cons,
            List.filter_cons, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
            List.map_cons, ih.1, ih.2, and_self]
    rw [hzip, List.filter_append, List.filter_append, List.filter_append, List.filter_append,
      List.map_append, List.map_append, List.map_append, List.map_append]
    have hm1 : (G.graph.edges.zipIdx.map fun q =>
        if G.edgeLabels.getD q.2 0 = targetTag then (q.1.1, base + 2 * q.2) else q.1).length = m :=
      by simp [m]
    have hL1 : (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)).length = L := by
      simp [L]
    rw [← hm1, (hfiltConst _ false).1, (hfiltConst _ false).2,
      ← hL1, (hfiltConst _ true).1, (hfiltConst _ true).2,
      (hfiltPairs repEdges).1, (hfiltPairs repEdges).2]
    simp [G', subdivideEdgeTag, repEdges, base, maxV, L, m]
  let pinList : List ℕ := (List.range L).map (pinVert G) ++ repEdges.map fun e => base + 2 * e + 1
  have hpinList_nodup : pinList.Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_range.map (pinVert_injective G),
      hrep_nodup.map (fun a b h => by omega), fun x hx y hy hxy => ?_⟩
    subst hxy
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hkL := List.mem_range.mp hk
    obtain ⟨e, _, he⟩ := List.mem_map.mp hy
    rw [pinVert_eq_add] at he; omega
  let rel : ℕ → ℕ := fun v => if v ∈ pinList then pinVert G' (pinList.idxOf v) else v
  have hG'notPin : ∀ v ∈ G'.graph.vertices, v ∉ pinList := by
    intro v hv hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
      have hkL := List.mem_range.mp hk
      rcases List.mem_append.mp hv with hv | hv
      · have := hGvert_le _ hv; rw [pinVert_eq_add] at this; omega
      · obtain ⟨e, _, he⟩ := List.mem_map.mp hv; rw [pinVert_eq_add] at he; omega
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp hmem
      rcases List.mem_append.mp hv with hv | hv
      · have := hGvert_le _ hv; omega
      · obtain ⟨e', _, he⟩ := List.mem_map.mp hv; omega
  have hHfold_mem_G' : ∀ u ∈ Hfold.vertices, u ∉ pinList → u ∈ G'.graph.vertices := by
    intro u hu hnot
    rw [hVeqF] at hu
    rcases List.mem_append.mp hu with hu | hu
    · simp only [pinGraph_vertices] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact List.mem_append_left _ hu
      · exfalso; exact hnot (List.mem_append_left _ hu)
    · obtain ⟨e, he, heMem⟩ := List.mem_flatMap.mp hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heMem
      rcases heMem with rfl | rfl
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
      · exfalso; exact hnot (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hrel_gt : ∀ w ∈ pinList, ∀ u ∈ Hfold.vertices, u ∉ pinList → u < rel w := by
    intro w hw u hu hnot
    simp only [rel, hw, ↓reduceIte]
    rw [pinVert_eq_add]
    have := (le_foldl_max G'.graph.vertices 0).2 u (hHfold_mem_G' u hu hnot)
    omega
  have hrel_inj : Set.InjOn rel {v | v ∈ (partitionEdgesGraph Hfold flags).vertices} := by
    intro x hx y hy hxy
    change x ∈ Hfold.vertices at hx
    change y ∈ Hfold.vertices at hy
    by_cases hxp : x ∈ pinList <;> by_cases hyp : y ∈ pinList
    · simp only [rel, hxp, hyp, ↓reduceIte] at hxy
      have hidxEq : pinList.idxOf x = pinList.idxOf y := by
        change G'.graph.vertices.foldl max 0 + 1 + _ = G'.graph.vertices.foldl max 0 + 1 + _ at hxy
        omega
      have hxLt := List.idxOf_lt_length_iff.mpr hxp
      have hyLt := List.idxOf_lt_length_iff.mpr hyp
      rw [← List.getElem_idxOf hxLt, ← List.getElem_idxOf hyLt]
      simp only [hidxEq]
    · have hgt := hrel_gt x hxp y hy hyp
      have hrely : rel y = y := ite_eq_right hyp
      rw [hrely] at hxy; omega
    · have hgt := hrel_gt y hyp x hx hxp
      have hrelx : rel x = x := ite_eq_right hxp
      rw [hrelx] at hxy; omega
    · simpa only [rel, hxp, hyp, ↓reduceIte] using hxy
  have hRelGen := verifyGenusZero_relabel_of_injOn rel hPartDecl hrel_inj hPartGen
  have hRelDecl := endpoints_declared_relabel (partitionEdgesGraph Hfold flags) rel hPartDecl
  have hFinalEdges : ((partitionEdgesGraph Hfold flags).relabel rel).edges =
      (pinGraph G').edges := by
    change (partitionEdgesGraph Hfold flags).edges.map (fun e => (rel e.1, rel e.2)) = _
    rw [hPartEdges, List.map_append, pinGraph_edges]
    congr 1
    · conv_rhs => rw [← List.map_id G'.graph.edges]
      refine List.map_congr_left fun e he => ?_
      have h1 := hG'notPin e.1 (hG'valid.2.2.1 e he).1
      have h2 := hG'notPin e.2 (hG'valid.2.2.1 e he).2
      simp only [rel, h1, h2, ↓reduceIte, id_eq]
    · apply List.ext_getElem
      · simp [G', subdivideEdgeTag, repEdges, m]
      · intro i hi _
        have hiTot : i < L + repEdges.length := by simpa [L] using hi
        have hiPin : i < G'.unaryPins.length := by
          simpa [G', subdivideEdgeTag, L, repEdges, m] using hiTot
        have hiPL : i < pinList.length := by simp [pinList, hiTot]
        simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
        by_cases hiL : i < L
        · have hlt1 : i < (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)).length := by
            simp [L, hiL]
          rw [List.getElem_append_left hlt1, List.getElem_map, List.getElem_zipIdx]
          simp only [Nat.zero_add]
          have h1eq : G.unaryPins[i].1 = G'.unaryPins[i].1 := by
            simp only [G', subdivideEdgeTag]
            rw [List.getElem_append_left (by simpa [L] using hiL)]
          have h1not : G.unaryPins[i].1 ∉ pinList :=
            hG'notPin _ (List.mem_append_left _ (hGpin _ (List.getElem_mem hiL)))
          have h2get : pinList[i]'hiPL = pinVert G i := by
            simp only [pinList]
            rw [List.getElem_append_left (by simp [hiL]), List.getElem_map, List.getElem_range]
          have h2mem : pinVert G i ∈ pinList := h2get ▸ List.getElem_mem hiPL
          have hidx : pinList.idxOf (pinVert G i) = i := by
            rw [← h2get]; exact List.Nodup.idxOf_getElem hpinList_nodup i hiPL
          refine Prod.ext ?_ ?_
          · simp only [rel]; rw [ite_eq_right h1not, h1eq]
          · simp only [rel, h2mem, ↓reduceIte, hidx]
        · have hge1 : (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)).length ≤ i := by
            simp only [List.length_map, List.length_zipIdx]; omega
          rw [List.getElem_append_right hge1, List.getElem_map]
          have hsub : i - (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)).length =
              i - L := by simp [L]
          simp only [hsub]
          have h1eq : base + 2 * repEdges[i - L]'(by omega) = G'.unaryPins[i].1 := by
            simp only [G', subdivideEdgeTag]
            rw [List.getElem_append_right (by simpa [L] using Nat.le_of_not_lt hiL),
              List.getElem_map]
          have h1not : base + 2 * repEdges[i - L]'(by omega) ∉ pinList :=
            hG'notPin _ (List.mem_append_right _
              (List.mem_map.mpr ⟨repEdges[i - L]'(by omega), List.getElem_mem _, rfl⟩))
          have h2get : pinList[i]'hiPL = base + 2 * repEdges[i - L]'(by omega) + 1 := by
            simp only [pinList]
            rw [List.getElem_append_right (by simp; omega), List.getElem_map]
            simp
          have h2mem : base + 2 * repEdges[i - L]'(by omega) + 1 ∈ pinList :=
            h2get ▸ List.getElem_mem hiPL
          have hidx : pinList.idxOf (base + 2 * repEdges[i - L]'(by omega) + 1) = i := by
            rw [← h2get]; exact List.Nodup.idxOf_getElem hpinList_nodup i hiPL
          refine Prod.ext ?_ ?_
          · simp only [rel]; rw [ite_eq_right h1not, h1eq]
          · simp only [rel, h2mem, ↓reduceIte, hidx]
  have hPinG'Decl : ∀ v ∈ (pinGraph G').incidenceVertices, v ∈ (pinGraph G').vertices := by
    rw [endpointsDeclared_iff]; intro e he; simp only [pinGraph_edges, pinGraph_vertices] at he ⊢
    rcases List.mem_append.mp he with he | he
    · exact ⟨List.mem_append_left _ (hG'valid.2.2.1 e he).1,
        List.mem_append_left _ (hG'valid.2.2.1 e he).2⟩
    · obtain ⟨pk, hpk, rfl⟩ := List.mem_map.mp he
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hpk
      simp only [List.length_zipIdx] at hidx
      simp only [List.getElem_zipIdx, Nat.zero_add]
      exact ⟨List.mem_append_left _ (hG'valid.2.2.2.1 _ (List.getElem_mem hidx)),
        List.mem_append_right _ (List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩)⟩
  exact verifyGenusZero_of_edges_eq hFinalEdges hRelDecl hPinG'Decl hRelGen

end Papers.arxiv_1001_0464
