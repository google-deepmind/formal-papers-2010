module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kowalczyk, Jin-Yi Cai, "Holant
   Problems for Regular Graphs with Complex Edge Functions", arXiv:1001.0464v3,
   https://arxiv.org/abs/1001.0464v2. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0464.PlanarPartition

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Unary-Pin Gadget Substitution (`substUnaryTag` & `substUnaryTagPlane`)

Defines unary-tag gadget substitution on labeled 3-regular grids (`substUnaryTag`,
`substUnaryTagCert`, `substUnaryTagPlane`) and proves preservation of both 3-regularity
(`isValidLabeledReg3Grid_substUnaryTag`) and genus-zero rotation certificates
(`isPlaneLabeledReg3Grid_substUnaryTagPlane`). Exact Holant evaluation and polynomial-time
compilation live in `GadgetsSubstEval.lean`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate

/-! ### Unary-Tag Substitution (`substUnaryTag` & `substUnaryTagPlane`) -/

/-- Replace every unary pin of tag `targetTag` in `G` by a fresh copy of `U` attached via a
dangling tag-`0` edge. -/
@[expose] def substUnaryTag (G : LabeledReg3Grid) (targetTag : ℕ) (U : RawUnaryGadget) :
    LabeledReg3Grid :=
  let base := G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length
  let nU := U.graph.vertices.length
  let mU := U.graph.edges.length
  let repIdx := G.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)
  let keepPins := G.unaryPins.filter fun p => decide (p.2 ≠ targetTag)
  let remap (k j u : ℕ) : ℕ := if u = U.port then pinVert G k else base + j * nU + u
  let newVerts := repIdx.zipIdx.flatMap fun pkj =>
    pinVert G pkj.1.2 ::
      ((List.range nU).filter fun u => decide (u ≠ U.port)).map fun u => base + pkj.2 * nU + u
  let dangEdges := repIdx.map fun pk => (pk.1.1, pinVert G pk.2)
  let copyEdges := repIdx.zipIdx.flatMap fun pkj =>
    U.graph.edges.map fun e => (remap pkj.1.2 pkj.2 e.1, remap pkj.1.2 pkj.2 e.2)
  { graph := ⟨G.graph.vertices ++ newVerts, G.graph.edges ++ dangEdges ++ copyEdges⟩
    edgeLabels := G.edgeLabels ++ List.replicate (repIdx.length + repIdx.length * mU) 0
    unaryPins := keepPins }

@[simp] theorem substUnaryTag_unaryPins (G : LabeledReg3Grid) (targetTag : ℕ)
    (U : RawUnaryGadget) :
    (substUnaryTag G targetTag U).unaryPins =
      G.unaryPins.filter fun p => decide (p.2 ≠ targetTag) := rfl

theorem substUnaryTag_edgeLabels (G : LabeledReg3Grid) (targetTag : ℕ) (U : RawUnaryGadget) :
    (substUnaryTag G targetTag U).edgeLabels =
      let repIdx := G.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)
      G.edgeLabels ++ List.replicate (repIdx.length + repIdx.length * U.graph.edges.length) 0 := rfl

theorem substUnaryTag_graph_vertices (G : LabeledReg3Grid) (targetTag : ℕ) (U : RawUnaryGadget) :
    (substUnaryTag G targetTag U).graph.vertices =
      let base := G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length
      let nU := U.graph.vertices.length
      let repIdx := G.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)
      G.graph.vertices ++ repIdx.zipIdx.flatMap fun pkj =>
        pinVert G pkj.1.2 ::
          ((List.range nU).filter fun u => decide (u ≠ U.port)).map
            fun u => base + pkj.2 * nU + u := rfl

theorem substUnaryTag_graph_edges (G : LabeledReg3Grid) (targetTag : ℕ) (U : RawUnaryGadget) :
    (substUnaryTag G targetTag U).graph.edges =
      let base := G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length
      let nU := U.graph.vertices.length
      let repIdx := G.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)
      let remap (k j u : ℕ) : ℕ := if u = U.port then pinVert G k else base + j * nU + u
      G.graph.edges ++ (repIdx.map fun pk => (pk.1.1, pinVert G pk.2)) ++
        repIdx.zipIdx.flatMap fun pkj =>
          U.graph.edges.map fun e => (remap pkj.1.2 pkj.2 e.1, remap pkj.1.2 pkj.2 e.2) := rfl

/-- Planar rotation-certificate transform for `substUnaryTag`: merges each replaced pin's pendant
dart with a fresh copy of `U.cert`, then partitions the remaining `keepPins` to the end. -/
@[expose] def substUnaryTagCert (G : LabeledReg3Grid) (c : RotationCertificate) (targetTag : ℕ)
    (U : RawUnaryGadget) : RotationCertificate :=
  let m := G.graph.edges.length
  let L := G.unaryPins.length
  let mU := U.graph.edges.length
  let repIdx := G.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)
  let cFold := repIdx.zipIdx.foldl (fun cCur pkj =>
    let curM := m + L + pkj.2 * mU
    attachOneUnaryPinCert curM cCur (2 * (m + pkj.1.2) + 1) U) c
  let flags : List Bool :=
    List.replicate m false ++ (G.unaryPins.map fun p => decide (p.2 ≠ targetTag)) ++
      List.replicate (repIdx.length * mU) false
  partitionEdgesCert cFold flags

/-- Combined planar unary-tag substitution on `(LabeledReg3Grid × RotationCertificate)`. -/
@[expose] def substUnaryTagPlane (p : LabeledReg3Grid × RotationCertificate) (targetTag : ℕ)
    (U : RawUnaryGadget) : LabeledReg3Grid × RotationCertificate :=
  (substUnaryTag p.1 targetTag U, substUnaryTagCert p.1 p.2 targetTag U)

@[simp] theorem substUnaryTagPlane_fst (p : LabeledReg3Grid × RotationCertificate) (targetTag : ℕ)
    (U : RawUnaryGadget) :
    (substUnaryTagPlane p targetTag U).1 = substUnaryTag p.1 targetTag U := rfl

@[simp] theorem substUnaryTagPlane_snd (p : LabeledReg3Grid × RotationCertificate) (targetTag : ℕ)
    (U : RawUnaryGadget) :
    (substUnaryTagPlane p targetTag U).2 = substUnaryTagCert p.1 p.2 targetTag U := rfl

theorem isValidLabeledReg3Grid_substUnaryTag {G : LabeledReg3Grid} (targetTag : ℕ)
    {U : RawUnaryGadget} (hG : IsValidLabeledReg3Grid G) (hU : IsValidUnaryGadget U) :
    IsValidLabeledReg3Grid (substUnaryTag G targetTag U) := by
  obtain ⟨hGnod, hGelen, hGend, hGpin, hGdeg⟩ := hG
  obtain ⟨hUV, hUport, hUend, hUdegP, hUdegO, _, _, _⟩ := hU
  let maxV := G.graph.vertices.foldl max 0
  let L := G.unaryPins.length
  let base := maxV + 1 + L
  let nU := U.graph.vertices.length
  let mU := U.graph.edges.length
  let repIdx := G.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)
  let keepPins := G.unaryPins.filter fun p => decide (p.2 ≠ targetTag)
  let remap (k j u : ℕ) : ℕ := if u = U.port then pinVert G k else base + j * nU + u
  have hGvert_le : ∀ v ∈ G.graph.vertices, v ≤ maxV := (le_foldl_max G.graph.vertices 0).2
  have hrep_lt : ∀ pk ∈ repIdx, pk.2 < L ∧ pk.1 ∈ G.unaryPins := by
    intro pk hpk
    have hmem := (List.mem_filter.mp hpk).1
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
    simp only [List.length_zipIdx] at hidx
    simp only [List.getElem_zipIdx, Nat.zero_add]
    exact ⟨hidx, List.getElem_mem hidx⟩
  have hrep_pw : repIdx.Pairwise fun a b => a.2 < b.2 := (pairwise_zipIdx G.unaryPins).filter _
  have hrepZ_pw : repIdx.zipIdx.Pairwise fun a b =>
      a.1.2 < L ∧ b.1.2 < L ∧ a.1.2 < b.1.2 ∧ a.2 < b.2 := by
    rw [List.pairwise_iff_getElem] at hrep_pw ⊢
    intro i j hi hj hij
    have hi' : i < repIdx.length := by simpa using hi
    have hj' : j < repIdx.length := by simpa using hj
    simp only [List.getElem_zipIdx, Nat.zero_add]
    exact ⟨(hrep_lt _ (List.getElem_mem hi')).1, (hrep_lt _ (List.getElem_mem hj')).1,
      hrep_pw i j hi' hj' hij, hij⟩
  have hrepZ_mem : ∀ pkj ∈ repIdx.zipIdx, pkj.1 ∈ repIdx ∧ pkj.1.2 < L ∧ pkj.2 < repIdx.length := by
    intro pkj hpkj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpkj
    have hi' : i < repIdx.length := by simpa using hi
    simp only [List.getElem_zipIdx, Nat.zero_add]
    exact ⟨List.getElem_mem hi', (hrep_lt _ (List.getElem_mem hi')).1, hi'⟩
  let blockV := fun pkj : ((ℕ × ℕ) × ℕ) × ℕ =>
    pinVert G pkj.1.2 ::
      ((List.range nU).filter fun u => decide (u ≠ U.port)).map fun u => base + pkj.2 * nU + u
  have hnodNew : (repIdx.zipIdx.flatMap blockV).Nodup := by
    refine list_nodup_flatMap (fun pkj hpkj => ?_) ?_
    · have hlt := (hrepZ_mem pkj hpkj).2.1
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, (List.nodup_range.filter _).map (fun x y h => by omega)⟩
      obtain ⟨u, _, hu⟩ := List.mem_map.mp hm
      change base + pkj.2 * nU + u = maxV + 1 + pkj.1.2 at hu
      omega
    · refine hrepZ_pw.imp fun {a b} hab x hxa hxb => ?_
      obtain ⟨haL, hbL, habK, habJ⟩ := hab
      rcases List.mem_cons.mp hxa with rfl | hxa <;>
        rcases List.mem_cons.mp hxb with hxb | hxb
      · change maxV + 1 + a.1.2 = maxV + 1 + b.1.2 at hxb; omega
      · obtain ⟨u, _, hu⟩ := List.mem_map.mp hxb
        change base + b.2 * nU + u = maxV + 1 + a.1.2 at hu; omega
      · obtain ⟨u, _, hu⟩ := List.mem_map.mp hxa
        rw [hxb] at hu
        change base + a.2 * nU + u = maxV + 1 + b.1.2 at hu; omega
      · obtain ⟨u1, hu1, rfl⟩ := List.mem_map.mp hxa
        obtain ⟨u2, hu2, hu⟩ := List.mem_map.mp hxb
        have h1 := List.mem_range.mp (List.mem_filter.mp hu1).1
        have h2 := List.mem_range.mp (List.mem_filter.mp hu2).1
        have hstep : a.2 * nU + u1 < b.2 * nU + u2 := by
          have : (a.2 + 1) * nU ≤ b.2 * nU := Nat.mul_le_mul_right nU (by omega)
          have : (a.2 + 1) * nU = a.2 * nU + nU := by ring
          omega
        omega
  have hdisjGN : ∀ v ∈ G.graph.vertices, ∀ w ∈ repIdx.zipIdx.flatMap blockV, v ≠ w := by
    intro v hv w hw hvw
    subst hvw
    have hle := hGvert_le v hv
    obtain ⟨pkj, _, hxb⟩ := List.mem_flatMap.mp hw
    rcases List.mem_cons.mp hxb with hxb | hxb
    · rw [hxb, pinVert_eq_add] at hle; omega
    · obtain ⟨u, _, hu⟩ := List.mem_map.mp hxb; rw [← hu] at hle; omega
  have hpinVert_mem : ∀ pk ∈ repIdx, pinVert G pk.2 ∈ repIdx.zipIdx.flatMap blockV := by
    intro pk hpk
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpk
    refine List.mem_flatMap.mpr ⟨(repIdx[i], i), ?_, List.mem_cons_self ..⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi], by simp⟩
  have hremap_mem : ∀ pkj ∈ repIdx.zipIdx, ∀ u < nU,
      remap pkj.1.2 pkj.2 u ∈ repIdx.zipIdx.flatMap blockV := by
    intro pkj hpkj u hu
    refine List.mem_flatMap.mpr ⟨pkj, hpkj, ?_⟩
    by_cases h : u = U.port
    · simp only [remap, h, ↓reduceIte]; exact List.mem_cons_self ..
    · simp only [remap, h, ↓reduceIte]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨u, List.mem_filter.mpr ⟨List.mem_range.mpr hu, decide_eq_true h⟩, rfl⟩)
  refine ⟨List.nodup_append.mpr ⟨hGnod, hnodNew, hdisjGN⟩, ?_, ?_, ?_, ?_⟩
  · -- edgeLabels.length = edges.length
    simp [substUnaryTag, hGelen]
  · -- edge endpoints declared
    intro e he
    simp only [substUnaryTag] at he ⊢
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact ⟨List.mem_append_left _ (hGend e he).1, List.mem_append_left _ (hGend e he).2⟩
      · obtain ⟨pk, hpk, rfl⟩ := List.mem_map.mp he
        exact ⟨List.mem_append_left _ (hGpin pk.1 (hrep_lt pk hpk).2),
          List.mem_append_right _ (hpinVert_mem pk hpk)⟩
    · obtain ⟨pkj, hpkj, he'⟩ := List.mem_flatMap.mp he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he'
      exact ⟨List.mem_append_right _ (hremap_mem pkj hpkj e0.1 (hUend e0 he0).1),
        List.mem_append_right _ (hremap_mem pkj hpkj e0.2 (hUend e0 he0).2)⟩
  · -- unaryPins endpoints declared
    intro p hp
    exact List.mem_append_left _ (hGpin p (List.mem_filter.mp hp).1)
  · -- degree + pinDeg = 3 for every declared vertex
    intro v hv
    have hsplitDeg : ∀ x,
        vertDeg (substUnaryTag G targetTag U).graph x =
          vertDeg G.graph x +
          vertDeg ⟨[], repIdx.map fun pk => (pk.1.1, pinVert G pk.2)⟩ x +
          (repIdx.zipIdx.map fun pkj =>
            vertDeg ⟨[], U.graph.edges.map fun e =>
              (remap pkj.1.2 pkj.2 e.1, remap pkj.1.2 pkj.2 e.2)⟩ x).sum := by
      intro x
      change vertDeg ⟨_, (G.graph.edges ++ _) ++ _⟩ x = _
      have ha : ∀ es1 es2 : List (ℕ × ℕ), ∀ vs,
          vertDeg ⟨vs, es1 ++ es2⟩ x = vertDeg ⟨vs, es1⟩ x + vertDeg ⟨vs, es2⟩ x :=
        fun es1 es2 vs => vertDeg_append vs es1 es2 x
      rw [ha, ha, vertDeg_flatMap]
      rfl
    rw [hsplitDeg v]
    rcases List.mem_append.mp hv with hvG | hvNew
    · -- Original vertex v ∈ G.graph.vertices
      have hvle := hGvert_le v hvG
      have hcopy0 : (repIdx.zipIdx.map fun pkj =>
          vertDeg ⟨[], U.graph.edges.map fun e =>
            (remap pkj.1.2 pkj.2 e.1, remap pkj.1.2 pkj.2 e.2)⟩ v).sum = 0 := by
        apply List.sum_eq_zero; intro y hy
        obtain ⟨pkj, _, rfl⟩ := List.mem_map.mp hy
        refine vertDeg_edges_zero_of_ne _ _ v fun e he => ?_
        obtain ⟨e0, _, rfl⟩ := List.mem_map.mp he
        constructor <;> (dsimp only [remap]; split_ifs <;> [rw [pinVert_eq_add]; skip] <;> omega)
      have hdang : vertDeg ⟨[], repIdx.map fun pk => (pk.1.1, pinVert G pk.2)⟩ v =
          G.unaryPins.countP fun p => decide (p.1 = v) && decide (p.2 = targetTag) := by
        have h1 : vertDeg ⟨[], repIdx.map fun pk => (pk.1.1, pinVert G pk.2)⟩ v =
            repIdx.countP fun pk => decide (pk.1.1 = v) := by
          rw [vertDeg_eq_sum_edges, List.map_map]
          have hgen : ∀ l : List ((ℕ × ℕ) × ℕ),
              (l.map fun pk => (if pk.1.1 = v then 1 else 0) +
                (if pinVert G pk.2 = v then 1 else 0)).sum =
              l.countP fun pk => decide (pk.1.1 = v) := fun l => by
            induction l with
            | nil => simp
            | cons pk l ih =>
                have hne : pinVert G pk.2 ≠ v := by rw [pinVert_eq_add]; omega
                simp only [List.map_cons, List.sum_cons, List.countP_cons, hne, ↓reduceIte,
                  add_zero, ih]
                by_cases h : pk.1.1 = v <;> simp [h]; omega
          simpa [Function.comp_def] using hgen repIdx
        rw [h1]
        have hfilt : ∀ (l : List (ℕ × ℕ)) (off : ℕ),
            ((l.zipIdx off).filter fun pk => decide (pk.1.2 = targetTag)).countP
              (fun pk => decide (pk.1.1 = v)) =
            l.countP fun p => decide (p.1 = v) && decide (p.2 = targetTag) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons p l ih =>
              intro off
              simp only [List.zipIdx_cons, List.filter_cons, List.countP_cons]
              by_cases ht : p.2 = targetTag
              · simp only [ht, decide_true, ↓reduceIte, List.countP_cons, Bool.and_true, ih]
              · simp only [ht, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.and_false,
                  add_zero, ih]
        exact hfilt G.unaryPins 0
      have hpinKeep : pinDeg (substUnaryTag G targetTag U) v =
          G.unaryPins.countP fun p => decide (p.1 = v) && decide (p.2 ≠ targetTag) := by
        rw [pinDeg_eq_countP, substUnaryTag_unaryPins]
        induction G.unaryPins with
        | nil => simp
        | cons p l ih =>
            simp only [List.filter_cons, List.countP_cons]
            by_cases ht : p.2 = targetTag
            · have hdec : decide (p.2 ≠ targetTag) = false := decide_eq_false (not_not.mpr ht)
              simp only [hdec, Bool.false_eq_true, ↓reduceIte, Bool.and_false, add_zero, ih]
            · have hdec : decide (p.2 ≠ targetTag) = true := decide_eq_true ht
              simp only [hdec, ↓reduceIte, List.countP_cons, Bool.and_true, ih]
      have hcountSplit :
          (G.unaryPins.countP fun p => decide (p.1 = v) && decide (p.2 = targetTag)) +
          (G.unaryPins.countP fun p => decide (p.1 = v) && decide (p.2 ≠ targetTag)) =
          pinDeg G v := by
        rw [pinDeg_eq_countP]
        induction G.unaryPins with
        | nil => simp
        | cons p l ih =>
            simp only [List.countP_cons]
            by_cases h1 : p.1 = v <;> by_cases h2 : p.2 = targetTag
            · have hd1 : decide (p.1 = v) = true := decide_eq_true h1
              have hd2 : decide (p.2 = targetTag) = true := decide_eq_true h2
              have hd3 : decide (p.2 ≠ targetTag) = false := decide_eq_false (not_not.mpr h2)
              simp only [hd1, hd2, hd3, Bool.and_true, Bool.and_false, ↓reduceIte,
                Bool.false_eq_true, add_zero]; omega
            · have hd1 : decide (p.1 = v) = true := decide_eq_true h1
              have hd2 : decide (p.2 = targetTag) = false := decide_eq_false h2
              have hd3 : decide (p.2 ≠ targetTag) = true := decide_eq_true h2
              simp only [hd1, hd2, hd3, Bool.and_true, Bool.and_false, ↓reduceIte,
                Bool.false_eq_true, add_zero]; omega
            · have hd1 : decide (p.1 = v) = false := decide_eq_false h1
              simp only [hd1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]; omega
            · have hd1 : decide (p.1 = v) = false := decide_eq_false h1
              simp only [hd1, Bool.false_and, Bool.false_eq_true, ↓reduceIte, add_zero]; omega
      rw [hcopy0, add_zero, hdang, hpinKeep, add_assoc, hcountSplit]
      exact hGdeg v hvG
    · -- New vertex v ∈ newVerts
      obtain ⟨pkj, hpkj, hvBlock⟩ := List.mem_flatMap.mp hvNew
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpkj
      have hj' : j < repIdx.length := by simpa using hj
      have hjL : repIdx[j].2 < L := (hrep_lt _ (List.getElem_mem hj')).1
      have hpin0 : pinDeg (substUnaryTag G targetTag U) v = 0 := by
        rw [pinDeg_eq_countP, substUnaryTag_unaryPins, List.countP_eq_zero]
        intro p hp
        have hv1 := hGvert_le p.1 (hGpin p (List.mem_filter.mp hp).1)
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hvBlock with rfl | hvBlock
        · rw [pinVert_eq_add]; omega
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hvBlock; omega
      have hG0 : vertDeg G.graph v = 0 := by
        refine vertDeg_edges_zero_of_ne _ _ v fun e he => ?_
        have h1 := hGvert_le e.1 (hGend e he).1; have h2 := hGvert_le e.2 (hGend e he).2
        rcases List.mem_cons.mp hvBlock with rfl | hvBlock
        · rw [pinVert_eq_add]; omega
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hvBlock; omega
      rcases List.mem_cons.mp hvBlock with rfl | hvBlock
      · -- Case v = pinVert G repIdx[j].2 (degree 1 from dangEdges + 2 from copy j = 3)
        have hdang1 : vertDeg ⟨[], repIdx.map fun pk => (pk.1.1, pinVert G pk.2)⟩
            (pinVert G repIdx[j].2) = 1 := by
          rw [vertDeg_eq_sum_edges, List.map_map]
          have h := sum_map_eq_single repIdx
            (fun pk => (if pk.1.1 = pinVert G repIdx[j].2 then 1 else 0) +
              (if pinVert G pk.2 = pinVert G repIdx[j].2 then 1 else 0)) j hj' fun i hi hne => by
            have h1 := hGvert_le repIdx[i].1.1 (hGpin _ (hrep_lt _ (List.getElem_mem hi)).2)
            have hneK : repIdx[i].2 ≠ repIdx[j].2 := by
              rw [List.pairwise_iff_getElem] at hrep_pw
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Nat.ne_of_lt (hrep_pw i j hi hj' hlt)
              · exact Nat.ne_of_gt (hrep_pw j i hj' hi hgt)
            have hne1 : repIdx[i].1.1 ≠ pinVert G repIdx[j].2 := by rw [pinVert_eq_add]; omega
            have hne2 : pinVert G repIdx[i].2 ≠ pinVert G repIdx[j].2 :=
              fun h => hneK (pinVert_injective G h)
            simp [hne1, hne2]
          have hne1 : repIdx[j].1.1 ≠ pinVert G repIdx[j].2 := by
            have := hGvert_le repIdx[j].1.1 (hGpin _ (hrep_lt _ (List.getElem_mem hj')).2)
            rw [pinVert_eq_add]; omega
          simpa [Function.comp_def, hne1] using h
        have hcopy2 : (repIdx.zipIdx.map fun x =>
            vertDeg ⟨[], U.graph.edges.map fun e =>
              (remap x.1.2 x.2 e.1, remap x.1.2 x.2 e.2)⟩ (pinVert G repIdx[j].2)).sum = 2 := by
          rw [sum_map_eq_single repIdx.zipIdx _ j (by simpa using hj')]
          · simp only [List.getElem_zipIdx, Nat.zero_add]
            have hr : remap repIdx[j].2 j U.port = pinVert G repIdx[j].2 := by simp [remap]
            rw [← hr]
            rw [vertDeg_map_eq_of_inj U.graph.edges (remap repIdx[j].2 j) U.port (fun e he => by
              have h1 := (hUend e he).1; have h2 := (hUend e he).2
              constructor <;>
                exact ⟨fun h => by
                  dsimp only [remap] at h; simp only [pinVert_eq_add] at h
                  split_ifs at h <;> omega,
                  congrArg _⟩) [] U.graph.vertices, hUdegP]
          · intro i hi hne
            have hi' : i < repIdx.length := by simpa using hi
            have hiL : repIdx[i].2 < L := (hrep_lt _ (List.getElem_mem hi')).1
            have hneK : repIdx[i].2 ≠ repIdx[j].2 := by
              rw [List.pairwise_iff_getElem] at hrep_pw
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Nat.ne_of_lt (hrep_pw i j hi' hj' hlt)
              · exact Nat.ne_of_gt (hrep_pw j i hj' hi' hgt)
            simp only [List.getElem_zipIdx, Nat.zero_add]
            refine vertDeg_edges_zero_of_ne _ _ _ fun e he => ?_
            obtain ⟨e0, _, rfl⟩ := List.mem_map.mp he
            constructor <;>
              (dsimp only [remap]; split_ifs <;> simp only [pinVert_eq_add] <;> omega)
        simp only [List.getElem_zipIdx, Nat.zero_add] at hdang1 hcopy2 hG0 hpin0 ⊢
        rw [hG0, hdang1, hcopy2, hpin0]
      · -- Case v = base + j * nU + u (u < nU, u ≠ U.port; degree 3 from copy j)
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hvBlock
        have huLt := List.mem_range.mp (List.mem_filter.mp hu).1
        have huNe : u ≠ U.port := of_decide_eq_true (List.mem_filter.mp hu).2
        simp only [List.getElem_zipIdx, Nat.zero_add] at hG0 hpin0 ⊢
        have hdang0 : vertDeg ⟨[], repIdx.map fun pk => (pk.1.1, pinVert G pk.2)⟩
            (base + j * nU + u) = 0 := by
          refine vertDeg_edges_zero_of_ne _ _ _ fun e he => ?_
          obtain ⟨pk, hpk, rfl⟩ := List.mem_map.mp he
          have h1 := hGvert_le pk.1.1 (hGpin _ (hrep_lt pk hpk).2)
          have h2 := (hrep_lt pk hpk).1
          rw [pinVert_eq_add]; omega
        have hcopy3 : (repIdx.zipIdx.map fun x =>
            vertDeg ⟨[], U.graph.edges.map fun e =>
              (remap x.1.2 x.2 e.1, remap x.1.2 x.2 e.2)⟩ (base + j * nU + u)).sum = 3 := by
          rw [sum_map_eq_single repIdx.zipIdx _ j (by simpa using hj')]
          · simp only [List.getElem_zipIdx, Nat.zero_add]
            have hr : remap repIdx[j].2 j u = base + j * nU + u := by simp [remap, huNe]
            rw [← hr]
            rw [vertDeg_map_eq_of_inj U.graph.edges (remap repIdx[j].2 j) u (fun e he => by
              have h1 := (hUend e he).1; have h2 := (hUend e he).2
              constructor <;>
                exact ⟨fun h => by
                  dsimp only [remap] at h; split_ifs at h
                  · rw [pinVert_eq_add] at h; omega
                  · omega,
                  congrArg _⟩) [] U.graph.vertices, hUdegO u huLt huNe]
          · intro i hi hne
            have hi' : i < repIdx.length := by simpa using hi
            have hiL : repIdx[i].2 < L := (hrep_lt _ (List.getElem_mem hi')).1
            simp only [List.getElem_zipIdx, Nat.zero_add]
            refine vertDeg_edges_zero_of_ne _ _ _ fun e he => ?_
            obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
            have h1 := (hUend e0 he0).1; have h2 := (hUend e0 he0).2
            have hneq : ∀ w < nU, base + i * nU + w ≠ base + j * nU + u := fun w hw heq => by
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : (i + 1) * nU ≤ j * nU := Nat.mul_le_mul_right nU (by omega)
                have : (i + 1) * nU = i * nU + nU := by ring
                omega
              · have : (j + 1) * nU ≤ i * nU := Nat.mul_le_mul_right nU (by omega)
                have : (j + 1) * nU = j * nU + nU := by ring
                omega
            have hpt : ∀ w < nU, remap repIdx[i].2 i w ≠ base + j * nU + u := fun w hw => by
              dsimp only [remap]
              by_cases hc : w = U.port
              · rw [ite_eq_left hc, pinVert_eq_add]; omega
              · rw [ite_eq_right hc]; exact hneq w hw
            exact ⟨hpt e0.1 h1, hpt e0.2 h2⟩
        rw [hG0, hdang0, hcopy3, hpin0]

/-! ### Genus-Zero Preservation for `substUnaryTagPlane` -/

theorem isPlaneLabeledReg3Grid_substUnaryTagPlane {p : LabeledReg3Grid × RotationCertificate}
    (targetTag : ℕ) {U : RawUnaryGadget}
    (hp : IsPlaneLabeledReg3Grid p) (hU : IsValidUnaryGadget U) :
    IsPlaneLabeledReg3Grid (substUnaryTagPlane p targetTag U) := by
  obtain ⟨hG, hc⟩ := hp
  refine ⟨isValidLabeledReg3Grid_substUnaryTag targetTag hG hU, ?_⟩
  have ⟨hGnod, hGelen, hGend, hGpin, _⟩ := hG
  have ⟨hUV, hUport, hUend, _, _, _, _, _⟩ := hU
  let G := p.1
  let c := p.2
  let m := G.graph.edges.length
  let L := G.unaryPins.length
  let maxV := G.graph.vertices.foldl max 0
  let base := maxV + 1 + L
  let nU := U.graph.vertices.length
  let mU := U.graph.edges.length
  let repIdx := G.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 = targetTag)
  have hGvert_le : ∀ v ∈ G.graph.vertices, v ≤ maxV := (le_foldl_max G.graph.vertices 0).2
  have hrep_lt : ∀ pk ∈ repIdx, pk.2 < L ∧ pk.1 ∈ G.unaryPins := by
    intro pk hpk
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hpk).1
    simp only [List.length_zipIdx] at hidx
    simp only [List.getElem_zipIdx, Nat.zero_add]
    exact ⟨hidx, List.getElem_mem hidx⟩
  -- Fold graph in lockstep with substUnaryTagCert
  let stepG : Graph → (((ℕ × ℕ) × ℕ) × ℕ) → Graph := fun H pkj =>
    attachOneUnaryPinGraph H (pinVert G pkj.1.2) U (base + pkj.2 * nU)
  let stepC : RotationCertificate → (((ℕ × ℕ) × ℕ) × ℕ) → RotationCertificate := fun cCur pkj =>
    attachOneUnaryPinCert (m + L + pkj.2 * mU) cCur (2 * (m + pkj.1.2) + 1) U
  have hfoldInv : ∀ t ≤ repIdx.length,
      let Ht := (repIdx.zipIdx.take t).foldl stepG (pinGraph G)
      let ct := (repIdx.zipIdx.take t).foldl stepC c
      Ht.edges.length = m + L + t * mU ∧
      (∀ v ∈ Ht.incidenceVertices, v ∈ Ht.vertices) ∧
      (∀ v ∈ Ht.vertices, v < base + t * nU) ∧
      (∀ k < L, pinVert G k ∈ Ht.vertices ∧ dartIdxVertex Ht (2 * (m + k) + 1) = pinVert G k) ∧
      verifyGenusZero Ht ct = true := by
    intro t
    induction t with
    | zero =>
        intro _
        have hElen : (pinGraph G).edges.length = m + L := by simp [m, L]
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
        have hlt : ∀ v ∈ (pinGraph G).vertices, v < base + 0 * nU := by
          intro v hv; simp only [pinGraph_vertices] at hv
          rcases List.mem_append.mp hv with hv | hv
          · have := hGvert_le v hv; omega
          · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
            have := List.mem_range.mp hk; rw [pinVert_eq_add]; omega
        have hpins : ∀ k < L, pinVert G k ∈ (pinGraph G).vertices ∧
            dartIdxVertex (pinGraph G) (2 * (m + k) + 1) = pinVert G k := by
          intro k hk
          refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩), ?_⟩
          have hdiv : (2 * (m + k) + 1) / 2 = m + k := by omega
          have hmod : (2 * (m + k) + 1) % 2 ≠ 0 := by omega
          rw [dartIdxVertex_eq_snd hmod, hdiv, pinGraph_edges,
            List.getD_eq_getElem _ _ (by simp [m]; omega),
            List.getElem_append_right (by simp [m]), List.getElem_map, List.getElem_zipIdx]
          simp [m]
        exact ⟨by simpa using hElen, by simpa using hdecl, by simpa using hlt,
          by simpa using hpins, by simpa using hc⟩
    | succ t ih =>
        intro ht
        obtain ⟨hElen, hdecl, hlt, hpins, hgen⟩ := ih (by omega)
        set Ht := (repIdx.zipIdx.take t).foldl stepG (pinGraph G)
        set ct := (repIdx.zipIdx.take t).foldl stepC c
        have htake : repIdx.zipIdx.take (t + 1) =
            repIdx.zipIdx.take t ++ [(repIdx[t]'(by omega), t)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some]
          simp
        dsimp only
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hkL : (repIdx[t]'(by omega)).2 < L := (hrep_lt _ (List.getElem_mem _)).1
        obtain ⟨hpMem, hpDart⟩ := hpins _ hkL
        have hStepGen : verifyGenusZero (stepG Ht (repIdx[t]'(by omega), t))
            (stepC ct (repIdx[t]'(by omega), t)) = true := by
          dsimp only [stepG, stepC]
          rw [← hElen]
          exact verifyGenusZero_attachOneUnaryPin hdecl hpMem hlt
            (by rw [hElen]; omega) hpDart hgen hU
        have hNewElen : (stepG Ht (repIdx[t]'(by omega), t)).edges.length =
            m + L + (t + 1) * mU := by
          simp only [stepG, attachOneUnaryPinGraph_edges, List.length_append, List.length_map,
            hElen, mU]
          ring
        have hNewDecl : ∀ v ∈ (stepG Ht (repIdx[t]'(by omega), t)).incidenceVertices,
            v ∈ (stepG Ht (repIdx[t]'(by omega), t)).vertices := by
          rw [endpointsDeclared_iff]; intro e he
          simp only [stepG, attachOneUnaryPinGraph_edges, attachOneUnaryPinGraph_vertices] at he ⊢
          rcases List.mem_append.mp he with he | he
          · exact ⟨List.mem_append_left _ ((endpointsDeclared_iff Ht).mp hdecl e he).1,
              List.mem_append_left _ ((endpointsDeclared_iff Ht).mp hdecl e he).2⟩
          · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
            have hpt : ∀ u < nU,
                (if u = U.port then pinVert G (repIdx[t]'(by omega)).2
                  else base + t * nU + u) ∈ Ht.vertices ++
                  ((List.range nU).filter fun u => decide (u ≠ U.port)).map
                    fun u => base + t * nU + u := by
              intro u hu
              by_cases h : u = U.port
              · rw [ite_eq_left h]; exact List.mem_append_left _ hpMem
              · rw [ite_eq_right h]
                exact List.mem_append_right _ (List.mem_map.mpr
                  ⟨u, List.mem_filter.mpr ⟨List.mem_range.mpr hu, decide_eq_true h⟩, rfl⟩)
            exact ⟨hpt e0.1 (hUend e0 he0).1, hpt e0.2 (hUend e0 he0).2⟩
        have hNewLt : ∀ v ∈ (stepG Ht (repIdx[t]'(by omega), t)).vertices,
            v < base + (t + 1) * nU := by
          intro v hv; simp only [stepG, attachOneUnaryPinGraph_vertices] at hv
          rcases List.mem_append.mp hv with hv | hv
          · have := hlt v hv
            have : (t + 1) * nU = t * nU + nU := by ring
            omega
          · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
            have := List.mem_range.mp (List.mem_filter.mp hu).1
            have : (t + 1) * nU = t * nU + nU := by ring
            omega
        have hNewPins : ∀ k < L,
            pinVert G k ∈ (stepG Ht (repIdx[t]'(by omega), t)).vertices ∧
            dartIdxVertex (stepG Ht (repIdx[t]'(by omega), t)) (2 * (m + k) + 1) =
              pinVert G k := by
          intro k hk
          obtain ⟨hmK, hdK⟩ := hpins k hk
          refine ⟨List.mem_append_left _ hmK, ?_⟩
          have hdiv : (2 * (m + k) + 1) / 2 = m + k := by omega
          have hmod : (2 * (m + k) + 1) % 2 ≠ 0 := by omega
          rw [dartIdxVertex_eq_snd hmod, hdiv] at hdK ⊢
          have hltK : m + k < Ht.edges.length := by rw [hElen]; omega
          dsimp only [stepG]
          rw [attachOneUnaryPinGraph_edges,
            List.getD_eq_getElem _ _ (by simp [hElen]; omega),
            List.getElem_append_left hltK, ← List.getD_eq_getElem _ _ hltK]
          exact hdK
        exact ⟨hNewElen, hNewDecl, hNewLt, hNewPins, hStepGen⟩
  obtain ⟨hElenF, hdeclF, _, _, hgenF⟩ := hfoldInv repIdx.length le_rfl
  rw [show repIdx.zipIdx.take repIdx.length = repIdx.zipIdx from by simp] at hElenF hdeclF hgenF
  set Hfold := repIdx.zipIdx.foldl stepG (pinGraph G)
  set cFold := repIdx.zipIdx.foldl stepC c
  let flags : List Bool :=
    List.replicate m false ++ (G.unaryPins.map fun p => decide (p.2 ≠ targetTag)) ++
      List.replicate (repIdx.length * mU) false
  have hflLen : flags.length = Hfold.edges.length := by
    simp [flags, hElenF, L, m]; omega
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
  -- Express Hfold.edges explicitly
  have hHfold_edges : Hfold.edges =
      G.graph.edges ++ (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)) ++
        (repIdx.zipIdx.flatMap fun pkj =>
          U.graph.edges.map fun e =>
            ((if e.1 = U.port then pinVert G pkj.1.2 else base + pkj.2 * nU + e.1),
             (if e.2 = U.port then pinVert G pkj.1.2 else base + pkj.2 * nU + e.2))) := by
    have hgen : ∀ (l : List (((ℕ × ℕ) × ℕ) × ℕ)) (H0 : Graph),
        (l.foldl stepG H0).edges =
          H0.edges ++ l.flatMap fun pkj =>
            U.graph.edges.map fun e =>
              ((if e.1 = U.port then pinVert G pkj.1.2 else base + pkj.2 * nU + e.1),
               (if e.2 = U.port then pinVert G pkj.1.2 else base + pkj.2 * nU + e.2)) := by
      intro l
      induction l with
      | nil => intro H0; simp
      | cons a l ih =>
          intro H0
          rw [List.foldl_cons, ih]
          simp only [stepG, attachOneUnaryPinGraph_edges, List.flatMap_cons, List.append_assoc]
    exact hgen repIdx.zipIdx (pinGraph G)
  have hHfold_verts : Hfold.vertices =
      G.graph.vertices ++ (List.range L).map (pinVert G) ++
        repIdx.zipIdx.flatMap fun pkj =>
          ((List.range nU).filter fun u => decide (u ≠ U.port)).map fun u =>
            base + pkj.2 * nU + u := by
    have hgen : ∀ (l : List (((ℕ × ℕ) × ℕ) × ℕ)) (H0 : Graph),
        (l.foldl stepG H0).vertices =
          H0.vertices ++ l.flatMap fun pkj =>
            ((List.range nU).filter fun u => decide (u ≠ U.port)).map fun u =>
              base + pkj.2 * nU + u := by
      intro l
      induction l with
      | nil => intro H0; simp
      | cons a l ih =>
          intro H0
          rw [List.foldl_cons, ih]
          simp only [stepG, attachOneUnaryPinGraph_vertices, List.flatMap_cons, List.append_assoc]
          rfl
    exact hgen repIdx.zipIdx (pinGraph G)
  -- Express (partitionEdgesGraph Hfold flags).edges explicitly
  have hPartEdges : (partitionEdgesGraph Hfold flags).edges =
      (substUnaryTag G targetTag U).graph.edges ++
        ((G.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 ≠ targetTag)).map
          fun pk => (pk.1.1, pinVert G pk.2)) := by
    rw [partitionEdgesGraph_edges_eq hflLen, hHfold_edges]
    have hcopyLen : (repIdx.zipIdx.flatMap fun pkj =>
        U.graph.edges.map fun e =>
          ((if e.1 = U.port then pinVert G pkj.1.2 else base + pkj.2 * nU + e.1),
           (if e.2 = U.port then pinVert G pkj.1.2 else base + pkj.2 * nU + e.2))).length =
        repIdx.length * mU := by
      rw [List.length_flatMap]
      have hcon : (repIdx.zipIdx.map fun x =>
          (U.graph.edges.map fun e =>
            ((if e.1 = U.port then pinVert G x.1.2 else base + x.2 * nU + e.1),
             (if e.2 = U.port then pinVert G x.1.2 else base + x.2 * nU + e.2))).length) =
          List.replicate repIdx.length mU := by
        apply List.ext_getElem <;> simp [mU]
      simpa [Function.comp_def] using congrArg List.sum hcon
    have hzip : (G.graph.edges ++
          (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)) ++
          (repIdx.zipIdx.flatMap fun pkj =>
            U.graph.edges.map fun e =>
              ((if e.1 = U.port then pinVert G pkj.1.2 else base + pkj.2 * nU + e.1),
               (if e.2 = U.port then pinVert G pkj.1.2 else base + pkj.2 * nU + e.2)))).zip flags =
        G.graph.edges.zip (List.replicate m false) ++
          (G.unaryPins.zipIdx.map fun pk => (pk.1.1, pinVert G pk.2)).zip
            (G.unaryPins.map fun p => decide (p.2 ≠ targetTag)) ++
          (repIdx.zipIdx.flatMap fun pkj =>
            U.graph.edges.map fun e =>
              ((if e.1 = U.port then pinVert G pkj.1.2 else base + pkj.2 * nU + e.1),
               (if e.2 = U.port then pinVert G pkj.1.2 else base + pkj.2 * nU + e.2))).zip
            (List.replicate (repIdx.length * mU) false) := by
      dsimp only [flags]
      rw [List.zip_append (by simp [m]), List.zip_append (by simp [m])]
    have hfiltFalse : ∀ (l : List (ℕ × ℕ)),
        ((l.zip (List.replicate l.length false)).filter fun ef => !ef.2).map Prod.fst = l ∧
        ((l.zip (List.replicate l.length false)).filter fun ef => ef.2).map Prod.fst = [] := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
          simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.filter_cons,
            Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.map_cons, ih.1, ih.2, and_self]
    have hfiltPins : ∀ (l : List (ℕ × ℕ)) (off : ℕ),
        ((((l.zipIdx off).map fun pk => (pk.1.1, pinVert G pk.2)).zip
            (l.map fun p => decide (p.2 ≠ targetTag))).filter fun ef => !ef.2).map Prod.fst =
          ((l.zipIdx off).filter fun pk => decide (pk.1.2 = targetTag)).map
            (fun pk => (pk.1.1, pinVert G pk.2)) ∧
        ((((l.zipIdx off).map fun pk => (pk.1.1, pinVert G pk.2)).zip
            (l.map fun p => decide (p.2 ≠ targetTag))).filter fun ef => ef.2).map Prod.fst =
          ((l.zipIdx off).filter fun pk => decide (pk.1.2 ≠ targetTag)).map
            (fun pk => (pk.1.1, pinVert G pk.2)) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
          intro off
          simp only [List.zipIdx_cons, List.map_cons, List.zip_cons_cons, List.filter_cons]
          by_cases ht : a.2 = targetTag
          · have hde : decide (a.2 = targetTag) = true := decide_eq_true ht
            have hdn : decide (a.2 ≠ targetTag) = false := decide_eq_false (not_not.mpr ht)
            simp only [hde, hdn, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons,
              (ih (off + 1)).1, (ih (off + 1)).2, and_self]
          · have hde : decide (a.2 = targetTag) = false := decide_eq_false ht
            have hdn : decide (a.2 ≠ targetTag) = true := decide_eq_true ht
            simp only [hde, hdn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons,
              (ih (off + 1)).1, (ih (off + 1)).2, and_self]
    rw [hzip, List.filter_append, List.filter_append, List.filter_append, List.filter_append,
      List.map_append, List.map_append, List.map_append, List.map_append]
    rw [(hfiltFalse G.graph.edges).1, (hfiltFalse G.graph.edges).2,
      (hfiltPins G.unaryPins 0).1, (hfiltPins G.unaryPins 0).2,
      ← hcopyLen, (hfiltFalse _).1, (hfiltFalse _).2]
    simp [substUnaryTag, repIdx, base, maxV, L, nU]
  -- Relabel keepPin vertices pinVert G k ↦ pinVert G' j (fixing all other vertices)
  let G' := substUnaryTag G targetTag U
  let keepIdx := G.unaryPins.zipIdx.filter fun pk => decide (pk.1.2 ≠ targetTag)
  have hkeepLen : keepIdx.length = G'.unaryPins.length := by
    have hgen : ∀ (l : List (ℕ × ℕ)) (off : ℕ),
        ((l.zipIdx off).filter fun pk => decide (pk.1.2 ≠ targetTag)).length =
          (l.filter fun p => decide (p.2 ≠ targetTag)).length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a l ih =>
          intro off; simp only [List.zipIdx_cons, List.filter_cons]
          by_cases h : a.2 = targetTag
          · have hd : decide (a.2 ≠ targetTag) = false := decide_eq_false (not_not.mpr h)
            simp only [hd, Bool.false_eq_true, ↓reduceIte, ih]
          · have hd : decide (a.2 ≠ targetTag) = true := decide_eq_true h
            simp only [hd, ↓reduceIte, List.length_cons, ih]
    exact hgen G.unaryPins 0
  have hkeep_map : keepIdx.map Prod.fst = G'.unaryPins := by
    have hgen : ∀ (l : List (ℕ × ℕ)) (off : ℕ),
        ((l.zipIdx off).filter fun pk => decide (pk.1.2 ≠ targetTag)).map Prod.fst =
          l.filter fun p => decide (p.2 ≠ targetTag) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a l ih =>
          intro off; simp only [List.zipIdx_cons, List.filter_cons]
          by_cases h : a.2 = targetTag
          · have hd : decide (a.2 ≠ targetTag) = false := decide_eq_false (not_not.mpr h)
            simp only [hd, Bool.false_eq_true, ↓reduceIte, ih]
          · have hd : decide (a.2 ≠ targetTag) = true := decide_eq_true h
            simp only [hd, ↓reduceIte, List.map_cons, ih]
    exact hgen G.unaryPins 0
  let keepKs : List ℕ := keepIdx.map Prod.snd
  have hkeepKs_nodup : keepKs.Nodup := by
    have hpw := (pairwise_zipIdx G.unaryPins).filter (fun pk => decide (pk.1.2 ≠ targetTag))
    rw [List.nodup_iff_pairwise_ne]
    exact (List.pairwise_map.mpr (hpw.imp fun h => Nat.ne_of_lt h))
  let rel : ℕ → ℕ := fun v =>
    if v ∈ keepKs.map (pinVert G) then
      pinVert G' ((keepKs.map (pinVert G)).idxOf v)
    else v
  have hG'vert_in_Hfold : ∀ v ∈ G'.graph.vertices, v ∉ keepKs.map (pinVert G) := by
    intro v hv hmem
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨pk, hpk, rfl⟩ := List.mem_map.mp hk
    have hneT : pk.1.2 ≠ targetTag := of_decide_eq_true (List.mem_filter.mp hpk).2
    have hpkIdx : pk ∈ G.unaryPins.zipIdx := (List.mem_filter.mp hpk).1
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hpkIdx
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx, Nat.zero_add] at heq
    have hpk1 : pk.1 = G.unaryPins[i] := by rw [← heq]
    have hpk2 : pk.2 = i := by rw [← heq]
    rcases List.mem_append.mp hv with hv | hv
    · have := hGvert_le _ hv; rw [pinVert_eq_add] at this; omega
    · obtain ⟨pkj, hpkj, hvb⟩ := List.mem_flatMap.mp hv
      rcases List.mem_cons.mp hvb with hvb | hvb
      · have hpkj_mem : pkj.1 ∈ repIdx := by
          obtain ⟨r, hr, hrEq⟩ := List.mem_iff_getElem.mp hpkj
          simp only [List.length_zipIdx] at hr
          simp only [List.getElem_zipIdx, Nat.zero_add] at hrEq
          rw [← hrEq]; exact List.getElem_mem hr
        have hEqT : pkj.1.1.2 = targetTag := of_decide_eq_true (List.mem_filter.mp hpkj_mem).2
        obtain ⟨r, hr, hrEq⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp hpkj_mem).1
        simp only [List.length_zipIdx] at hr
        simp only [List.getElem_zipIdx, Nat.zero_add] at hrEq
        have hEqK : pkj.1.2 = pk.2 := pinVert_injective G hvb.symm
        have hr_eq_i : r = i := by rw [← hrEq] at hEqK; omega
        subst hr_eq_i
        rw [← hrEq] at hEqT
        rw [hpk1] at hneT
        exact hneT hEqT
      · obtain ⟨u, _, hu⟩ := List.mem_map.mp hvb
        change base + pkj.2 * nU + u = maxV + 1 + pk.2 at hu
        omega
  have hrel_gt : ∀ w ∈ keepKs.map (pinVert G),
      ∀ u ∈ Hfold.vertices, u ∉ keepKs.map (pinVert G) → u < rel w := by
    intro w hw u hu hnot
    have hG'v : u ∈ G'.graph.vertices := by
      rw [hHfold_verts] at hu
      rcases List.mem_append.mp hu with hu | hu
      · rcases List.mem_append.mp hu with hu | hu
        · exact List.mem_append_left _ hu
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hu
          have hkL := List.mem_range.mp hk
          by_cases ht : (G.unaryPins[k]'hkL).2 = targetTag
          · have hmemRep : (G.unaryPins[k]'hkL, k) ∈ repIdx :=
              List.mem_filter.mpr ⟨by
                rw [List.mem_iff_getElem]
                exact ⟨k, by simpa [L] using hkL, by simp⟩, decide_eq_true ht⟩
            obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hmemRep
            refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(repIdx[j], j), ?_, ?_⟩)
            · rw [List.mem_iff_getElem]; exact ⟨j, by simpa [repIdx] using hj, by simp [repIdx]⟩
            · rw [hjEq]; exact List.mem_cons_self ..
          · exfalso; apply hnot
            refine List.mem_map.mpr ⟨k, List.mem_map.mpr ⟨(G.unaryPins[k]'hkL, k), ?_, rfl⟩, rfl⟩
            exact List.mem_filter.mpr ⟨by
              rw [List.mem_iff_getElem]
              exact ⟨k, by simpa [L] using hkL, by simp⟩, decide_eq_true ht⟩
      · obtain ⟨pkj, hpkj, huB⟩ := List.mem_flatMap.mp hu
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨pkj, hpkj, List.mem_cons_of_mem _ huB⟩)
    simp only [rel, hw, ↓reduceIte]
    rw [pinVert_eq_add]
    have hle := (le_foldl_max G'.graph.vertices 0).2 u hG'v
    omega
  have hrel_inj : Set.InjOn rel {v | v ∈ (partitionEdgesGraph Hfold flags).vertices} := by
    intro x hx y hy hxy
    change x ∈ Hfold.vertices at hx
    change y ∈ Hfold.vertices at hy
    by_cases hxk : x ∈ keepKs.map (pinVert G) <;> by_cases hyk : y ∈ keepKs.map (pinVert G)
    · simp only [rel, hxk, hyk, ↓reduceIte] at hxy
      have hidxEq : (keepKs.map (pinVert G)).idxOf x = (keepKs.map (pinVert G)).idxOf y := by
        change G'.graph.vertices.foldl max 0 + 1 + _ = G'.graph.vertices.foldl max 0 + 1 + _ at hxy
        omega
      have hxLt := List.idxOf_lt_length_iff.mpr hxk
      have hyLt := List.idxOf_lt_length_iff.mpr hyk
      rw [← List.getElem_idxOf hxLt, ← List.getElem_idxOf hyLt]
      simp only [hidxEq]
    · have hgt := hrel_gt x hxk y hy hyk
      have hrely : rel y = y := ite_eq_right hyk
      rw [hrely] at hxy
      omega
    · have hgt := hrel_gt y hyk x hx hxk
      have hrelx : rel x = x := ite_eq_right hxk
      rw [hrelx] at hxy
      omega
    · simpa only [rel, hxk, hyk, ↓reduceIte] using hxy
  have hRelGen := verifyGenusZero_relabel_of_injOn rel hPartDecl hrel_inj hPartGen
  have hRelDecl := endpoints_declared_relabel (partitionEdgesGraph Hfold flags) rel hPartDecl
  have hG'valid := isValidLabeledReg3Grid_substUnaryTag targetTag hG hU
  have hFinalEdges : ((partitionEdgesGraph Hfold flags).relabel rel).edges =
      (pinGraph G').edges := by
    change (partitionEdgesGraph Hfold flags).edges.map (fun e => (rel e.1, rel e.2)) = _
    rw [hPartEdges, List.map_append, pinGraph_edges]
    congr 1
    · conv_rhs => rw [← List.map_id G'.graph.edges]
      refine List.map_congr_left fun e he => ?_
      have h1 := hG'vert_in_Hfold e.1 (hG'valid.2.2.1 e he).1
      have h2 := hG'vert_in_Hfold e.2 (hG'valid.2.2.1 e he).2
      simp only [rel, h1, h2, ↓reduceIte, id_eq]
    · rw [List.map_map]
      apply List.ext_getElem
      · simp only [List.length_map, List.length_zipIdx]
        exact hkeepLen
      · intro i hi _
        have hiK : i < keepIdx.length := by simpa only [List.length_map] using hi
        have hiG : i < G'.unaryPins.length := by rwa [← hkeepLen]
        simp only [List.getElem_map, Function.comp_apply, List.getElem_zipIdx, Nat.zero_add]
        have h1eq : keepIdx[i].1.1 = G'.unaryPins[i].1 := by
          have h1 : keepIdx[i].1 = G'.unaryPins[i] := by
            have := congrArg (fun l => l[i]?) hkeep_map
            simpa [hiK, hiG] using this
          exact congrArg Prod.fst h1
        have h1not : keepIdx[i].1.1 ∉ keepKs.map (pinVert G) :=
          hG'vert_in_Hfold _ (by rw [h1eq]; exact hG'valid.2.2.2.1 _ (List.getElem_mem hiG))
        have h2mem : pinVert G keepIdx[i].2 ∈ keepKs.map (pinVert G) :=
          List.mem_map.mpr ⟨keepIdx[i].2, List.mem_map.mpr ⟨keepIdx[i], List.getElem_mem hiK, rfl⟩,
            rfl⟩
        have hnodMap : (keepKs.map (pinVert G)).Nodup :=
          hkeepKs_nodup.map (pinVert_injective G)
        have hidx : (keepKs.map (pinVert G)).idxOf (pinVert G keepIdx[i].2) = i := by
          have hget : (keepKs.map (pinVert G))[i]'(by simp [keepKs, hiK]) =
              pinVert G keepIdx[i].2 := by simp [keepKs]
          rw [← hget]
          exact List.Nodup.idxOf_getElem hnodMap i (by simp [keepKs, hiK])
        refine Prod.ext ?_ ?_
        · change rel keepIdx[i].1.1 = G'.unaryPins[i].1
          simp only [rel]; rw [ite_eq_right h1not, h1eq]
        · change rel (pinVert G keepIdx[i].2) = pinVert G' i
          simp only [rel, h2mem, ↓reduceIte, hidx]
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
