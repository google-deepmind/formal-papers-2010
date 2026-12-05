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

public import Papers.arxiv_1001_0464.GadgetAlgebra
public import Papers.arxiv_1001_0464.GadgetsSubdiv

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Holant Evaluation, Polynomial-Time Compilation, and Gadgets 1–3

Proves exact Holant evaluation for `subdivideEdgeTag` under general directed binary weights
(`hol3LabeledRawGen_subdivideEdgeTag`), polynomial-time computability of `subdivideEdgeTag` and
`subdivideEdgeTagPlane`, and instantiates Gadgets 1, 2, and 3 (`applyGadget1`, `applyGadget2`,
`applyGadget3` and planar counterparts) matching `gadget1Sig`, `gadget2Sig`, and `gadget3Sig`
(`Kowalczyk.tex:638-692`, `Lemma mainLemma2`) as well as the planar `#VertexCover` reduction.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM
open scoped BigOperators Matrix

/-! ### Exact Holant Formula (General Directed Binary Weights + Symmetric Specialization) -/

/-- Directed binary-weight extension of `hol3LabeledRaw`, allowing asymmetric intermediate
tags during multi-step subdivision (such as Gadget 3). -/
@[expose] def hol3LabeledRawGen (binW : ℕ → Bool → Bool → ℂ) (unarySigs : ℕ → SymSig 1)
    (G : LabeledReg3Grid) : ℂ :=
  ∑ σ : Fin G.graph.vertices.length → Bool,
    (∏ e : Fin G.graph.edges.length,
      binW (G.edgeLabels.getD e.val 0)
        (assignAt G.graph σ G.graph.edges[e.val].1)
        (assignAt G.graph σ G.graph.edges[e.val].2)) *
    (∏ k : Fin G.unaryPins.length,
      let u := unarySigs G.unaryPins[k.val].2
      unaryWeight (u 0) (u 1) (assignAt G.graph σ G.unaryPins[k.val].1))

theorem hol3LabeledRaw_eq_gen (binSigs : ℕ → SymSig 2) (unarySigs : ℕ → SymSig 1)
    (G : LabeledReg3Grid) :
    hol3LabeledRaw binSigs unarySigs G =
      hol3LabeledRawGen (fun t x y => edgeWeight (binSigs t 0) (binSigs t 1) (binSigs t 2) x y)
        unarySigs G := rfl

/-- Matrix-to-binary-weight conversion `M x y`. -/
@[expose] def matWeight (M : Matrix (Fin 2) (Fin 2) ℂ) (x y : Bool) : ℂ :=
  M (if x then 1 else 0) (if y then 1 else 0)

@[simp] theorem matWeight_false_false (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matWeight M false false = M 0 0 := rfl

@[simp] theorem matWeight_false_true (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matWeight M false true = M 0 1 := rfl

@[simp] theorem matWeight_true_false (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matWeight M true false = M 1 0 := rfl

@[simp] theorem matWeight_true_true (M : Matrix (Fin 2) (Fin 2) ℂ) :
    matWeight M true true = M 1 1 := rfl

theorem edgeWeight_eq_matWeight_edgeMat (a b : ℂ) (x y : Bool) :
    edgeWeight a 1 b x y = matWeight (edgeMat a b) x y := by
  cases x <;> cases y <;> rfl

/-- Compose two directed binary weights `w1, w2` through a unary weight `u`:
`(x, y) ↦ w1 x false * u 0 * w2 false y + w1 x true * u 1 * w2 true y`. -/
@[expose] def subdivWeight (w1 w2 : Bool → Bool → ℂ) (u : SymSig 1) (x y : Bool) : ℂ :=
  w1 x false * u 0 * w2 false y + w1 x true * u 1 * w2 true y

theorem subdivWeight_matWeight (M1 M2 : Matrix (Fin 2) (Fin 2) ℂ) (θ₀ θ₁ : ℂ) (x y : Bool) :
    subdivWeight (matWeight M1) (matWeight M2) ![θ₀, θ₁] x y =
      matWeight (M1 * Matrix.diagonal ![θ₀, θ₁] * M2) x y := by
  cases x <;> cases y <;>
    simp [subdivWeight, matWeight, Matrix.mul_apply, Fin.sum_univ_two]

private theorem exists_subdivideEdgeTag_splitA {G : LabeledReg3Grid}
    (targetTag outTag1 outTag2 pinTag : ℕ) (hG : IsValidLabeledReg3Grid G) :
    let G' := subdivideEdgeTag G targetTag outTag1 outTag2 pinTag
    let m := G.graph.edges.length
    let base := G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length
    let repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
    ∃ splitA : (Fin G.graph.vertices.length → Bool) × (Fin repEdges.length → Bool) ≃
        (Fin G'.graph.vertices.length → Bool),
      (∀ σG σW v, v ∈ G.graph.vertices →
        assignAt G'.graph (splitA (σG, σW)) v = assignAt G.graph σG v) ∧
      (∀ σG σW (j : Fin repEdges.length),
        assignAt G'.graph (splitA (σG, σW)) (base + 2 * repEdges[j.val]) = σW j) := by
  have hG' := isValidLabeledReg3Grid_subdivideEdgeTag targetTag outTag1 outTag2 pinTag hG
  obtain ⟨hGnod, _, _, _, _⟩ := hG
  let G' := subdivideEdgeTag G targetTag outTag1 outTag2 pinTag
  let m := G.graph.edges.length
  let maxV := G.graph.vertices.foldl max 0
  let L := G.unaryPins.length
  let base := maxV + 1 + L
  let repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
  have hrep_nodup : repEdges.Nodup := List.nodup_range.filter _
  have hGvert_le : ∀ v ∈ G.graph.vertices, v ≤ maxV := (le_foldl_max G.graph.vertices 0).2
  let eVert : Fin G.graph.vertices.length ⊕ Fin repEdges.length ≃ Fin G'.graph.vertices.length := by
    let toV : Fin G.graph.vertices.length ⊕ Fin repEdges.length → ℕ
      | .inl i => G.graph.vertices[i.val]
      | .inr j => base + 2 * repEdges[j.val]
    have htoV_mem : ∀ x, toV x ∈ G'.graph.vertices := by
      intro x; cases x with
      | inl i => exact List.mem_append_left _ (List.getElem_mem i.isLt)
      | inr j => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.getElem_mem j.isLt, rfl⟩)
    have htoV_inj : Function.Injective toV := by
      intro x y hxy; cases x with
      | inl i1 =>
          cases y with
          | inl i2 => exact congrArg Sum.inl (Fin.ext ((List.Nodup.getElem_inj_iff hGnod).mp hxy))
          | inr j2 =>
              have := hGvert_le _ (List.getElem_mem i1.isLt); dsimp only [toV] at hxy; omega
      | inr j1 =>
          cases y with
          | inl i2 =>
              have := hGvert_le _ (List.getElem_mem i2.isLt); dsimp only [toV] at hxy; omega
          | inr j2 =>
              dsimp only [toV] at hxy
              have hEq : repEdges[j1.val] = repEdges[j2.val] := by omega
              exact congrArg Sum.inr (Fin.ext ((List.Nodup.getElem_inj_iff hrep_nodup).mp hEq))
    have htoV_surj : ∀ v ∈ G'.graph.vertices, ∃ x, toV x = v := by
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv; exact ⟨.inl ⟨i, hi⟩, rfl⟩
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
        exact ⟨.inr ⟨j, hj⟩, rfl⟩
    let toF : Fin G.graph.vertices.length ⊕ Fin repEdges.length → Fin G'.graph.vertices.length :=
      fun x => ⟨G'.graph.vertices.idxOf (toV x), List.idxOf_lt_length_iff.mpr (htoV_mem x)⟩
    have htoF_inj : Function.Injective toF := fun x y hxy => by
      have hval : G'.graph.vertices.idxOf (toV x) = G'.graph.vertices.idxOf (toV y) :=
        congrArg Fin.val hxy
      have h1 : G'.graph.vertices[G'.graph.vertices.idxOf (toV x)]'(List.idxOf_lt_length_iff.mpr
          (htoV_mem x)) =
          G'.graph.vertices[G'.graph.vertices.idxOf (toV y)]'(List.idxOf_lt_length_iff.mpr
            (htoV_mem y)) := by simp only [hval]
      rw [List.getElem_idxOf, List.getElem_idxOf] at h1
      exact htoV_inj h1
    have htoF_surj : Function.Surjective toF := fun idx => by
      obtain ⟨x, hx⟩ := htoV_surj G'.graph.vertices[idx.val] (List.getElem_mem idx.isLt)
      refine ⟨x, Fin.ext ?_⟩
      change G'.graph.vertices.idxOf (toV x) = idx.val
      rw [hx]; exact List.Nodup.idxOf_getElem hG'.1 idx.val idx.isLt
    exact Equiv.ofBijective toF ⟨htoF_inj, htoF_surj⟩
  let splitA : (Fin G.graph.vertices.length → Bool) × (Fin repEdges.length → Bool) ≃
      (Fin G'.graph.vertices.length → Bool) :=
    (Equiv.sumArrowEquivProdArrow _ _ Bool).symm.trans (Equiv.arrowCongr eVert (Equiv.refl Bool))
  refine ⟨splitA, fun σG σW v hv => ?_, fun σG σW j => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    change assignAt G'.graph (splitA (σG, σW)) G.graph.vertices[i] =
      assignAt G.graph σG G.graph.vertices[i]
    rw [assignAt_getElem G.graph hGnod σG ⟨i, hi⟩]
    have hget : G'.graph.vertices[(eVert (.inl ⟨i, hi⟩)).val] = G.graph.vertices[i] := by
      change G'.graph.vertices[G'.graph.vertices.idxOf G.graph.vertices[i]]'(by
        exact List.idxOf_lt_length_iff.mpr (List.mem_append_left _ (List.getElem_mem hi))) = _
      exact List.getElem_idxOf _
    rw [← hget, assignAt_getElem G'.graph hG'.1]; simp [splitA]
  · change assignAt G'.graph (splitA (σG, σW)) (base + 2 * repEdges[j.val]) = σW j
    have hget : G'.graph.vertices[(eVert (.inr j)).val] = base + 2 * repEdges[j.val] :=
      List.getElem_idxOf _
    rw [← hget, assignAt_getElem G'.graph hG'.1]; simp [splitA]

theorem hol3LabeledRawGen_subdivideEdgeTag (binW : ℕ → Bool → Bool → ℂ)
    (unarySigs : ℕ → SymSig 1) {G : LabeledReg3Grid}
    (targetTag outTag1 outTag2 pinTag : ℕ) (hG : IsValidLabeledReg3Grid G) :
    hol3LabeledRawGen binW unarySigs (subdivideEdgeTag G targetTag outTag1 outTag2 pinTag) =
      hol3LabeledRawGen
        (Function.update binW targetTag
          (subdivWeight (binW outTag1) (binW outTag2) (unarySigs pinTag)))
        unarySigs G := by
  have hG' := isValidLabeledReg3Grid_subdivideEdgeTag targetTag outTag1 outTag2 pinTag hG
  obtain ⟨splitA, hAssignG, hAssignW⟩ :=
    exists_subdivideEdgeTag_splitA targetTag outTag1 outTag2 pinTag hG
  obtain ⟨_, hGelen, hGend, hGpin, _⟩ := hG
  let G' := subdivideEdgeTag G targetTag outTag1 outTag2 pinTag
  let m := G.graph.edges.length
  let base := G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length
  let repEdges := (List.range m).filter fun e => decide (G.edgeLabels.getD e 0 = targetTag)
  have hrep_nodup : repEdges.Nodup := List.nodup_range.filter _
  have hrep_lt : ∀ e ∈ repEdges, e < m ∧ G.edgeLabels.getD e 0 = targetTag := fun e he =>
    ⟨List.mem_range.mp (List.mem_filter.mp he).1, of_decide_eq_true (List.mem_filter.mp he).2⟩
  have hmem_rep : ∀ e, e ∈ repEdges ↔ e < m ∧ G.edgeLabels.getD e 0 = targetTag := fun e => by
    simp [repEdges, List.mem_filter, List.mem_range, decide_eq_true_eq]
  unfold hol3LabeledRawGen
  rw [← Equiv.sum_comp splitA, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σG _ => ?_
  have hInnerTerm : ∀ σW : Fin repEdges.length → Bool,
      (∏ e : Fin G'.graph.edges.length,
        binW (G'.edgeLabels.getD e.val 0)
          (assignAt G'.graph (splitA (σG, σW)) G'.graph.edges[e.val].1)
          (assignAt G'.graph (splitA (σG, σW)) G'.graph.edges[e.val].2)) *
      (∏ k : Fin G'.unaryPins.length,
        let u := unarySigs G'.unaryPins[k.val].2
        unaryWeight (u 0) (u 1) (assignAt G'.graph (splitA (σG, σW)) G'.unaryPins[k.val].1)) =
      ((∏ i ∈ Finset.univ.filter (fun i : Fin m => G.edgeLabels.getD i.val 0 ≠ targetTag),
        binW (G.edgeLabels.getD i.val 0)
          (assignAt G.graph σG G.graph.edges[i.val].1)
          (assignAt G.graph σG G.graph.edges[i.val].2)) *
      (∏ k : Fin G.unaryPins.length,
        let u := unarySigs G.unaryPins[k.val].2
        unaryWeight (u 0) (u 1) (assignAt G.graph σG G.unaryPins[k.val].1))) *
      (∏ j : Fin repEdges.length,
        let e := repEdges[j.val]
        let heLt := (hrep_lt e (List.getElem_mem j.isLt)).1
        let u := unarySigs pinTag
        binW outTag1 (assignAt G.graph σG (G.graph.edges[e]'heLt).1) (σW j) *
          unaryWeight (u 0) (u 1) (σW j) *
          binW outTag2 (σW j) (assignAt G.graph σG (G.graph.edges[e]'heLt).2)) := by
    intro σW
    have hPinsSplit : (∏ k : Fin G'.unaryPins.length,
        let u := unarySigs G'.unaryPins[k.val].2
        unaryWeight (u 0) (u 1) (assignAt G'.graph (splitA (σG, σW)) G'.unaryPins[k.val].1)) =
        (∏ k : Fin G.unaryPins.length,
          let u := unarySigs G.unaryPins[k.val].2
          unaryWeight (u 0) (u 1) (assignAt G.graph σG G.unaryPins[k.val].1)) *
        (∏ j : Fin repEdges.length,
          let u := unarySigs pinTag
          unaryWeight (u 0) (u 1) (σW j)) := by
      have hpl : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℂ),
          (∏ k : Fin l.length, f l[k.val]) = (l.map f).prod := fun l f => by
        rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp
      rw [hpl G'.unaryPins (fun p =>
            let u := unarySigs p.2
            unaryWeight (u 0) (u 1) (assignAt G'.graph (splitA (σG, σW)) p.1)),
          show G'.unaryPins = G.unaryPins ++ repEdges.map (fun e => (base + 2 * e, pinTag))
            from rfl,
          List.map_append, List.prod_append]
      congr 1
      · rw [hpl G.unaryPins (fun p =>
          let u := unarySigs p.2; unaryWeight (u 0) (u 1) (assignAt G.graph σG p.1))]
        congr 1; refine List.map_congr_left fun p hp => ?_
        rw [hAssignG σG σW p.1 (hGpin p hp)]
      · rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem
        · simp
        · intro j hj _
          have hj' : j < repEdges.length := by simpa using hj
          simp only [List.getElem_map, List.getElem_ofFn]
          rw [hAssignW σG σW ⟨j, hj'⟩]
    have hEdgesSplit : (∏ e : Fin G'.graph.edges.length,
        binW (G'.edgeLabels.getD e.val 0)
          (assignAt G'.graph (splitA (σG, σW)) G'.graph.edges[e.val].1)
          (assignAt G'.graph (splitA (σG, σW)) G'.graph.edges[e.val].2)) =
        (∏ i : Fin m,
          if G.edgeLabels.getD i.val 0 = targetTag then
            binW outTag1 (assignAt G.graph σG G.graph.edges[i.val].1)
              (assignAt G'.graph (splitA (σG, σW)) (base + 2 * i.val))
          else
            binW (G.edgeLabels.getD i.val 0)
              (assignAt G.graph σG G.graph.edges[i.val].1)
              (assignAt G.graph σG G.graph.edges[i.val].2)) *
        (∏ j : Fin repEdges.length,
          let e := repEdges[j.val]
          let heLt := (hrep_lt e (List.getElem_mem j.isLt)).1
          binW outTag2 (σW j) (assignAt G.graph σG (G.graph.edges[e]'heLt).2)) := by
      have hG'elen : G'.edgeLabels.length = G'.graph.edges.length := hG'.2.1
      rw [← List.prod_ofFn]
      have hzip : List.ofFn (fun e : Fin G'.graph.edges.length =>
            binW (G'.edgeLabels.getD e.val 0)
              (assignAt G'.graph (splitA (σG, σW)) G'.graph.edges[e.val].1)
              (assignAt G'.graph (splitA (σG, σW)) G'.graph.edges[e.val].2)) =
          (G'.graph.edges.zip G'.edgeLabels).map fun el =>
            binW el.2 (assignAt G'.graph (splitA (σG, σW)) el.1.1)
              (assignAt G'.graph (splitA (σG, σW)) el.1.2) := by
        apply List.ext_getElem
        · simp [hG'elen]
        · intro i hi _
          have hi' : i < G'.graph.edges.length := by simpa using hi
          simp only [List.getElem_ofFn, List.getElem_map, List.getElem_zip,
            List.getD_eq_getElem _ _ (by rw [hG'elen]; exact hi')]
      rw [hzip]
      have hza : G'.graph.edges.zip G'.edgeLabels =
          (G.graph.edges.zipIdx.map fun q =>
            if G.edgeLabels.getD q.2 0 = targetTag then (q.1.1, base + 2 * q.2) else q.1).zip
            (G.edgeLabels.map fun t => if t = targetTag then outTag1 else t) ++
          (repEdges.map fun e => (base + 2 * e, (G.graph.edges.getD e (0, 0)).2)).zip
            (List.replicate repEdges.length outTag2) := by
        dsimp only [G']
        rw [subdivideEdgeTag_graph_edges, subdivideEdgeTag_edgeLabels]
        exact List.zip_append (by simp [hGelen])
      rw [hza, List.map_append, List.prod_append]
      congr 1
      · rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem
        · simp [hGelen, m]
        · intro i hi _
          have hi' : i < m := by simpa [hGelen, m] using hi
          have hiL : i < G.edgeLabels.length := by rw [hGelen]; exact hi'
          simp only [List.getElem_map, List.getElem_zip, List.getElem_zipIdx, Nat.zero_add,
            List.getElem_ofFn, List.getD_eq_getElem _ _ hiL]
          have hend := hGend _ (List.getElem_mem hi')
          by_cases ht : G.edgeLabels[i] = targetTag
          · simp only [ht, ↓reduceIte]
            rw [hAssignG σG σW _ hend.1]
          · simp only [ht, ↓reduceIte]
            rw [hAssignG σG σW _ hend.1, hAssignG σG σW _ hend.2]
      · rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem
        · simp
        · intro j hj _
          have hj' : j < repEdges.length := by simpa using hj
          have heLt := (hrep_lt _ (List.getElem_mem hj')).1
          simp only [List.getElem_map, List.getElem_zip, List.getElem_replicate, List.getElem_ofFn]
          rw [List.getD_eq_getElem _ _ heLt, hAssignW σG σW ⟨j, hj'⟩,
            hAssignG σG σW _ (hGend _ (List.getElem_mem heLt)).2]
    have hSplitM : (∏ i : Fin m,
        if G.edgeLabels.getD i.val 0 = targetTag then
          binW outTag1 (assignAt G.graph σG G.graph.edges[i.val].1)
            (assignAt G'.graph (splitA (σG, σW)) (base + 2 * i.val))
        else
          binW (G.edgeLabels.getD i.val 0)
            (assignAt G.graph σG G.graph.edges[i.val].1)
            (assignAt G.graph σG G.graph.edges[i.val].2)) =
        (∏ i ∈ Finset.univ.filter (fun i : Fin m => G.edgeLabels.getD i.val 0 ≠ targetTag),
          binW (G.edgeLabels.getD i.val 0)
            (assignAt G.graph σG G.graph.edges[i.val].1)
            (assignAt G.graph σG G.graph.edges[i.val].2)) *
        (∏ j : Fin repEdges.length,
          let e := repEdges[j.val]
          let heLt := (hrep_lt e (List.getElem_mem j.isLt)).1
          binW outTag1 (assignAt G.graph σG (G.graph.edges[e]'heLt).1) (σW j)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
        (p := fun i : Fin m => G.edgeLabels.getD i.val 0 ≠ targetTag)]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hne := (Finset.mem_filter.mp hi).2
        rw [ite_eq_right hne]
      · let emb : Fin repEdges.length → Fin m := fun j =>
          ⟨repEdges[j.val], (hrep_lt _ (List.getElem_mem j.isLt)).1⟩
        have hemb_inj : Function.Injective emb := fun j1 j2 h =>
          Fin.ext ((List.Nodup.getElem_inj_iff hrep_nodup).mp (congrArg Fin.val h))
        have himg : Finset.univ.image emb =
            Finset.univ.filter (fun i : Fin m => ¬ G.edgeLabels.getD i.val 0 ≠ targetTag) := by
          ext i
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, not_not]
          constructor
          · rintro ⟨j, rfl⟩; exact (hrep_lt _ (List.getElem_mem j.isLt)).2
          · intro ht
            have hmem : i.val ∈ repEdges := (hmem_rep i.val).mpr ⟨i.isLt, ht⟩
            obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hmem
            exact ⟨⟨j, hj⟩, Fin.ext hjEq⟩
        rw [← himg, Finset.prod_image (fun _ _ _ _ h => hemb_inj h)]
        refine Finset.prod_congr rfl fun j _ => ?_
        have ht := (hrep_lt _ (List.getElem_mem j.isLt)).2
        dsimp only [emb]
        rw [ite_eq_left ht, hAssignW σG σW j]
    rw [hPinsSplit, hEdgesSplit, hSplitM, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl fun σW _ => hInnerTerm σW, ← Finset.mul_sum]
  let wFac (j : Fin repEdges.length) (c : Bool) : ℂ :=
    let e := repEdges[j.val]
    let heLt := (hrep_lt e (List.getElem_mem j.isLt)).1
    let u := unarySigs pinTag
    binW outTag1 (assignAt G.graph σG (G.graph.edges[e]'heLt).1) c *
      unaryWeight (u 0) (u 1) c *
      binW outTag2 c (assignAt G.graph σG (G.graph.edges[e]'heLt).2)
  have hps : (∑ σW : Fin repEdges.length → Bool, ∏ j : Fin repEdges.length, wFac j (σW j)) =
      ∏ j : Fin repEdges.length, ∑ c : Bool, wFac j c :=
    (Fintype.prod_sum wFac).symm
  rw [show (∑ σW : Fin repEdges.length → Bool,
      ∏ j : Fin repEdges.length,
        let e := repEdges[j.val]
        let heLt := (hrep_lt e (List.getElem_mem j.isLt)).1
        let u := unarySigs pinTag
        binW outTag1 (assignAt G.graph σG (G.graph.edges[e]'heLt).1) (σW j) *
          unaryWeight (u 0) (u 1) (σW j) *
          binW outTag2 (σW j) (assignAt G.graph σG (G.graph.edges[e]'heLt).2)) =
      ∏ j : Fin repEdges.length, ∑ c : Bool, wFac j c from hps]
  have hfacEq : ∀ j : Fin repEdges.length,
      (∑ c : Bool, wFac j c) =
      subdivWeight (binW outTag1) (binW outTag2) (unarySigs pinTag)
        (assignAt G.graph σG
          (G.graph.edges[repEdges[j.val]]'(hrep_lt _ (List.getElem_mem j.isLt)).1).1)
        (assignAt G.graph σG
          (G.graph.edges[repEdges[j.val]]'(hrep_lt _ (List.getElem_mem j.isLt)).1).2) :=
    fun j => by
      rw [Fintype.sum_bool, add_comm]
      simp only [wFac, subdivWeight, unaryWeight_false, unaryWeight_true]
  simp_rw [hfacEq]
  have hRecomb :
      (∏ i ∈ Finset.univ.filter (fun i : Fin m => G.edgeLabels.getD i.val 0 ≠ targetTag),
        binW (G.edgeLabels.getD i.val 0)
          (assignAt G.graph σG G.graph.edges[i.val].1)
          (assignAt G.graph σG G.graph.edges[i.val].2)) *
      (∏ j : Fin repEdges.length,
        subdivWeight (binW outTag1) (binW outTag2) (unarySigs pinTag)
          (assignAt G.graph σG
            (G.graph.edges[repEdges[j.val]]'(hrep_lt _ (List.getElem_mem j.isLt)).1).1)
          (assignAt G.graph σG
            (G.graph.edges[repEdges[j.val]]'(hrep_lt _ (List.getElem_mem j.isLt)).1).2)) =
      ∏ i : Fin m,
        Function.update binW targetTag
          (subdivWeight (binW outTag1) (binW outTag2) (unarySigs pinTag))
          (G.edgeLabels.getD i.val 0)
          (assignAt G.graph σG G.graph.edges[i.val].1)
          (assignAt G.graph σG G.graph.edges[i.val].2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
      (p := fun i : Fin m => G.edgeLabels.getD i.val 0 ≠ targetTag)]
    congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hne := (Finset.mem_filter.mp hi).2
      rw [Function.update_of_ne hne]
    · let emb : Fin repEdges.length → Fin m := fun j =>
        ⟨repEdges[j.val], (hrep_lt _ (List.getElem_mem j.isLt)).1⟩
      have hemb_inj : Function.Injective emb := fun j1 j2 h =>
        Fin.ext ((List.Nodup.getElem_inj_iff hrep_nodup).mp (congrArg Fin.val h))
      have himg : Finset.univ.image emb =
          Finset.univ.filter (fun i : Fin m => ¬ G.edgeLabels.getD i.val 0 ≠ targetTag) := by
        ext i
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, not_not]
        constructor
        · rintro ⟨j, rfl⟩; exact (hrep_lt _ (List.getElem_mem j.isLt)).2
        · intro ht
          obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp ((hmem_rep i.val).mpr ⟨i.isLt, ht⟩)
          exact ⟨⟨j, hj⟩, Fin.ext hjEq⟩
      rw [← himg, Finset.prod_image (fun _ _ _ _ h => hemb_inj h)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have ht := (hrep_lt _ (List.getElem_mem j.isLt)).2
      dsimp only [emb]
      simp only [ht, Function.update_self]
  rw [mul_right_comm, hRecomb]

/-! ### Polynomial-Time Compilation of `subdivideEdgeTag` & `subdivideEdgeTagPlane` -/

private theorem repEdges_polyTime (targetTag : ℕ) :
    ComputableInPolyTime
      (fun G : LabeledReg3Grid =>
        (List.range G.graph.edges.length).filter fun e =>
          decide (G.edgeLabels.getD e 0 = targetTag))
      encLabeledReg3Grid (encList encUnary) := by
  have hGr : ComputableInPolyTime (fun G : LabeledReg3Grid => G.graph)
      encLabeledReg3Grid encGraph := by fun_prop
  have hEs := encGraph_edges_polyTime hGr
  have hEls : ComputableInPolyTime (fun G : LabeledReg3Grid => G.edgeLabels)
      encLabeledReg3Grid (encList encNat) := by fun_prop
  have hMu : ComputableInPolyTime (fun G : LabeledReg3Grid => G.graph.edges.length)
      encLabeledReg3Grid encUnary := (ComputableInPolyTime.length (encPair encNat encNat)).comp hEs
  exact ComputableInPolyTime.filterWithInput
    (test := fun G e => decide (G.edgeLabels.getD e 0 = targetTag))
    (ComputableInPolyTime.range.comp hMu)
    (ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.listGetDWithInput (hEls.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) 0)
      (ComputableInPolyTime.const targetTag))

theorem computableInPolyTime_subdivideEdgeTag (targetTag outTag1 outTag2 pinTag : ℕ) :
    ComputableInPolyTime (fun G : LabeledReg3Grid =>
        subdivideEdgeTag G targetTag outTag1 outTag2 pinTag)
      encLabeledReg3Grid encLabeledReg3Grid := by
  have hGr : ComputableInPolyTime (fun G : LabeledReg3Grid => G.graph)
      encLabeledReg3Grid encGraph := by fun_prop
  have hVs := encGraph_vertices_polyTime hGr
  have hEs := encGraph_edges_polyTime hGr
  have hEls : ComputableInPolyTime (fun G : LabeledReg3Grid => G.edgeLabels)
      encLabeledReg3Grid (encList encNat) := by fun_prop
  have hPins : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins)
      encLabeledReg3Grid (encList (encPair encNat encNat)) := by fun_prop
  have hMu : ComputableInPolyTime (fun G : LabeledReg3Grid => G.graph.edges.length)
      encLabeledReg3Grid encUnary := (ComputableInPolyTime.length (encPair encNat encNat)).comp hEs
  have hLu : ComputableInPolyTime (fun G : LabeledReg3Grid => G.unaryPins.length)
      encLabeledReg3Grid encUnary :=
    (ComputableInPolyTime.length (encPair encNat encNat)).comp hPins
  have hMaxV := computableInPolyTime_listMax.comp hVs
  have hBase := ComputableInPolyTime.binary_add.comp
    ((ComputableInPolyTime.binary_add.comp (hMaxV.prod (ComputableInPolyTime.const 1))).prod
      (ComputableInPolyTime.unary_to_binary.comp hLu))
  have hRepEdges := repEdges_polyTime targetTag
  have hNewVerts : ComputableInPolyTime
      (fun G : LabeledReg3Grid =>
        ((List.range G.graph.edges.length).filter fun e =>
          decide (G.edgeLabels.getD e 0 = targetTag)).map
          fun e => G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length + 2 * e)
      encLabeledReg3Grid (encList encNat) :=
    ComputableInPolyTime.mapWithInput
      (f := fun G e => G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length + 2 * e)
      hRepEdges (by
        have hE := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd encLabeledReg3Grid encUnary)
        exact ComputableInPolyTime.binary_add.comp
          ((hBase.comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hE))))
  have hFirstEdges : ComputableInPolyTime
      (fun G : LabeledReg3Grid =>
        G.graph.edges.zipIdx.map fun q =>
          if G.edgeLabels.getD q.2 0 = targetTag then
            (q.1.1, G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length + 2 * q.2)
          else q.1)
      encLabeledReg3Grid (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWithInput
      (f := fun G q =>
        if G.edgeLabels.getD q.2 0 = targetTag then
          (q.1.1, G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length + 2 * q.2)
        else q.1)
      ((ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hEs) (by
        let encQ := encPair encLabeledReg3Grid (encPair (encPair encNat encNat) encUnary)
        have hG1 : ComputableInPolyTime (fun x => x.1) encQ encLabeledReg3Grid :=
          ComputableInPolyTime.fst _ _
        have hEd : ComputableInPolyTime (fun x => x.2.1) encQ (encPair encNat encNat) := by fun_prop
        have hIdxU : ComputableInPolyTime (fun x => x.2.2) encQ encUnary :=
          (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
        have hIdxB := ComputableInPolyTime.unary_to_binary.comp hIdxU
        have hCond := ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.listGetDWithInput (hEls.comp hG1) hIdxU 0)
          (ComputableInPolyTime.const targetTag)
        have hW := ComputableInPolyTime.binary_add.comp
          ((hBase.comp hG1).prod
            (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hIdxB)))
        have hThen := ((ComputableInPolyTime.fst _ _).comp hEd).prod hW
        convert ComputableInPolyTime.ite' hCond hThen hEd using 1
        funext _; simp only [Function.comp_apply, decide_eq_true_eq])
  have hSecondEdges : ComputableInPolyTime
      (fun G : LabeledReg3Grid =>
        ((List.range G.graph.edges.length).filter fun e =>
          decide (G.edgeLabels.getD e 0 = targetTag)).map
          fun e => (G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length + 2 * e,
            (G.graph.edges.getD e (0, 0)).2))
      encLabeledReg3Grid (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWithInput
      (f := fun G e => (G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length + 2 * e,
        (G.graph.edges.getD e (0, 0)).2))
      hRepEdges (by
        let encQ := encPair encLabeledReg3Grid encUnary
        have hG1 : ComputableInPolyTime (fun x => x.1) encQ encLabeledReg3Grid :=
          ComputableInPolyTime.fst _ _
        have hEU : ComputableInPolyTime (fun x => x.2) encQ encUnary :=
          ComputableInPolyTime.snd _ _
        have hEB := ComputableInPolyTime.unary_to_binary.comp hEU
        have hW := ComputableInPolyTime.binary_add.comp
          ((hBase.comp hG1).prod
            (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hEB)))
        have hV2 := (ComputableInPolyTime.snd _ _).comp
          (ComputableInPolyTime.listGetDWithInput (hEs.comp hG1) hEU (0, 0))
        exact hW.prod hV2)
  have hFirstLabels : ComputableInPolyTime
      (fun G : LabeledReg3Grid => G.edgeLabels.map fun t => if t = targetTag then outTag1 else t)
      encLabeledReg3Grid (encList encNat) :=
    (ComputableInPolyTime.map (by
      have hCond := ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.id' (encIn := encNat)) (ComputableInPolyTime.const targetTag)
      convert ComputableInPolyTime.ite' hCond (ComputableInPolyTime.const outTag1)
        ComputableInPolyTime.id' using 1
      funext _; simp only [decide_eq_true_eq])).comp hEls
  have hRepLen := (ComputableInPolyTime.length encUnary).comp hRepEdges
  have hSecondLabels := ComputableInPolyTime.replicate (encA := encNat) hRepLen
    (ComputableInPolyTime.const (encOut := encNat) outTag2)
  have hNewPins : ComputableInPolyTime
      (fun G : LabeledReg3Grid =>
        ((List.range G.graph.edges.length).filter fun e =>
          decide (G.edgeLabels.getD e 0 = targetTag)).map
          fun e => (G.graph.vertices.foldl max 0 + 1 + G.unaryPins.length + 2 * e, pinTag))
      encLabeledReg3Grid (encList (encPair encNat encNat)) := by
    convert (ComputableInPolyTime.map (ComputableInPolyTime.id'.prod
      (ComputableInPolyTime.const (encOut := encNat) pinTag))).comp hNewVerts using 1
    funext G; simp [List.map_map]
  have hNewG := encGraph_mk_polyTime
    (ComputableInPolyTime.listAppend' hVs hNewVerts)
    (ComputableInPolyTime.listAppend' hFirstEdges hSecondEdges)
  convert encLabeledReg3Grid_mk_polyTime hNewG
    (ComputableInPolyTime.listAppend' hFirstLabels hSecondLabels)
    (ComputableInPolyTime.listAppend' hPins hNewPins) using 1
  funext G
  have hv := subdivideEdgeTag_graph_vertices G targetTag outTag1 outTag2 pinTag
  have he := subdivideEdgeTag_graph_edges G targetTag outTag1 outTag2 pinTag
  have hl := subdivideEdgeTag_edgeLabels G targetTag outTag1 outTag2 pinTag
  have hp := subdivideEdgeTag_unaryPins G targetTag outTag1 outTag2 pinTag
  cases h : subdivideEdgeTag G targetTag outTag1 outTag2 pinTag with
  | mk gr els pins =>
      cases hgr : gr with
      | mk vs es =>
          rw [h, hgr] at hv he hl hp
          dsimp only at hv he hl hp
          simp only [hv, he, hl, hp]; rfl

private theorem subdivideEdgeTagCert_fold_polyTime (targetTag : ℕ) :
    ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate =>
        ((List.range p.1.graph.edges.length).filter fun e =>
          decide (p.1.edgeLabels.getD e 0 = targetTag)).foldl
          (fun cCur e => subdivideEdgeWithPinCert cCur e) p.2)
      encPlaneLabeledReg3Grid encRotationCertificate := by
  have hC : ComputableInPolyTime (fun p : LabeledReg3Grid × RotationCertificate => p.2)
      encPlaneLabeledReg3Grid encRotationCertificate := by fun_prop
  have hEs : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate => p.1.graph.edges)
      encPlaneLabeledReg3Grid (encList (encPair encNat encNat)) := by fun_prop
  have hEls : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate => p.1.edgeLabels)
      encPlaneLabeledReg3Grid (encList encNat) := by fun_prop
  have hMu : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate => p.1.graph.edges.length)
      encPlaneLabeledReg3Grid encUnary :=
    (ComputableInPolyTime.length (encPair encNat encNat)).comp hEs
  have hRepEdges : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate =>
        (List.range p.1.graph.edges.length).filter fun e =>
          decide (p.1.edgeLabels.getD e 0 = targetTag))
      encPlaneLabeledReg3Grid (encList encUnary) :=
    (repEdges_polyTime targetTag).comp
      (ComputableInPolyTime.fst encLabeledReg3Grid encRotationCertificate)
  have hStep : ComputableInPolyTime
      (fun q : RotationCertificate × ℕ => subdivideEdgeWithPinCert q.1 q.2)
      (encPair encRotationCertificate encUnary) encRotationCertificate :=
    computableInPolyTime_subdivideEdgeWithPinCert.comp
      ((ComputableInPolyTime.fst _ _).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  let boundN (S : ℕ) : ℕ := (S + 4 * S) * (2 * (5 * S + 4) + 1) + 1
  have hBoundPoly : PolyBounded (fun p => (encPlaneLabeledReg3Grid p).length)
      (fun p => boundN (encPlaneLabeledReg3Grid p).length) := by
    have hpoly : PolynomiallyBounded boundN := by dsimp only [boundN]; fun_prop
    exact PolyBounded.of_polynomiallyBounded (fun p => (encPlaneLabeledReg3Grid p).length) hpoly
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encB := encRotationCertificate)
    (encP := encPlaneLabeledReg3Grid) ComputableInPolyTime.id' hRepEdges hC
    (hStep.comp (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))) hBoundPoly ?_
  intro p t ht
  set S := (encPlaneLabeledReg3Grid p).length
  have hcS : (encList encNat p.2.successor).length ≤ S := by
    rw [← encRotationCertificate_apply]
    simp only [S, length_encPair]; omega
  have hmS : p.1.graph.edges.length ≤ S := by
    have h1 : (encLabeledReg3Grid p.1).length ≤ S := by
      simp only [S, length_encPair]; omega
    have h2 : (encGraph p.1.graph).length ≤ (encLabeledReg3Grid p.1).length := by
      rw [encLabeledReg3Grid_apply]; simp only [encLabeledReg3GridFields, length_encPair]; omega
    have h3 : (encList (encPair encNat encNat) p.1.graph.edges).length ≤
        (encGraph p.1.graph).length := by
      rw [encGraph_apply]; simp only [encGraphFields, length_encPair]; omega
    exact (length_le_length_encList (encPair encNat encNat) p.1.graph.edges).trans (by omega)
  have hcLenS : p.2.successor.length ≤ S :=
    (length_le_length_encList encNat p.2.successor).trans hcS
  have hrepLe : ((List.range p.1.graph.edges.length).filter fun e =>
      decide (p.1.edgeLabels.getD e 0 = targetTag)).length ≤ S :=
    ((List.length_filter_le _ _).trans (by simp)).trans hmS
  have hSize : ∀ i ≤ ((List.range p.1.graph.edges.length).filter fun e =>
      decide (p.1.edgeLabels.getD e 0 = targetTag)).length,
      let ci := (((List.range p.1.graph.edges.length).filter fun e =>
        decide (p.1.edgeLabels.getD e 0 = targetTag)).take i).foldl subdivideEdgeWithPinCert p.2
      ci.successor.length = p.2.successor.length + 4 * i ∧
        ∀ x ∈ ci.successor, (encNat x).length ≤ 5 * S + 4 := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨by simp, fun x hx => ?_⟩
        exact (length_le_encList_of_mem encNat hx).trans (hcS.trans (by omega))
    | succ i ih =>
        intro hi
        obtain ⟨hLenI, hMemI⟩ := ih (by omega)
        set rep := (List.range p.1.graph.edges.length).filter fun e =>
          decide (p.1.edgeLabels.getD e 0 = targetTag)
        have htk : rep.take (i + 1) = rep.take i ++ [rep[i]'(by omega)] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
        dsimp only
        rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cPrev := (rep.take i).foldl subdivideEdgeWithPinCert p.2
        have hStepLen : (subdivideEdgeWithPinCert cPrev (rep[i]'(by omega))).successor.length =
            cPrev.successor.length + 4 := length_subdivideEdgeWithPinCert cPrev _
        refine ⟨by rw [hStepLen, hLenI]; omega, fun x hx => ?_⟩
        have hBoundNat : ∀ n ≤ 5 * S + 3, (encNat n).length ≤ 5 * S + 4 := fun n hn => by
          change n.bits.length ≤ 5 * S + 4; rw [Nat.size_eq_bits_len]
          exact (Nat.size_le_self n).trans (by omega)
        have hPrevLen : cPrev.successor.length ≤ 5 * S := by omega
        have heLt : rep[i]'(by omega) < p.1.graph.edges.length :=
          List.mem_range.mp (List.mem_filter.mp (List.getElem_mem _)).1
        rw [subdivideEdgeWithPinCert_successor] at hx
        simp only [List.mem_append, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with ⟨⟨v, idx⟩, hv, rfl⟩ | hx
        · split_ifs
          · exact hBoundNat _ (by omega)
          · exact hBoundNat _ (by omega)
          · obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hv
            simp only [List.length_zipIdx] at hk
            simp only [List.getElem_zipIdx, Nat.zero_add] at heq
            have hvEq : v = cPrev.successor[k] := (Prod.mk.inj heq).1.symm
            rw [hvEq]; exact hMemI _ (List.getElem_mem hk)
        · rcases hx with rfl | rfl | rfl | rfl
          · exact hBoundNat _ (by omega)
          · split_ifs
            · exact hBoundNat _ (by omega)
            · by_cases hlt : 2 * rep[i]'(by omega) + 1 < cPrev.successor.length
              · rw [List.getD_eq_getElem _ _ hlt]; exact hMemI _ (List.getElem_mem hlt)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
                change (0 : ℕ).bits.length ≤ _; simp
          · exact hBoundNat _ (by omega)
          · exact hBoundNat _ (by omega)
  obtain ⟨hLenT, hMemT⟩ := hSize t ht
  rw [encRotationCertificate_apply, length_encList]
  have h1 : ∀ y ∈ ((((List.range p.1.graph.edges.length).filter fun e =>
      decide (p.1.edgeLabels.getD e 0 = targetTag)).take t).foldl
      subdivideEdgeWithPinCert p.2).successor.map (fun x => 2 * (encNat x).length + 1),
      y ≤ 2 * (5 * S + 4) + 1 := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have := hMemT x hx; omega
  have h2 := List.sum_le_length_nsmul _ _ h1
  simp only [List.length_map, smul_eq_mul, hLenT] at h2
  have hmul : p.2.successor.length + 4 * t ≤ S + 4 * S := by omega
  exact h2.trans ((Nat.mul_le_mul_right _ hmul).trans (Nat.le_succ _))

theorem computableInPolyTime_subdivideEdgeTagCert (targetTag : ℕ) :
    ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate => subdivideEdgeTagCert p.1 p.2 targetTag)
      encPlaneLabeledReg3Grid encRotationCertificate := by
  have hEs : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate => p.1.graph.edges)
      encPlaneLabeledReg3Grid (encList (encPair encNat encNat)) := by fun_prop
  have hEls : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate => p.1.edgeLabels)
      encPlaneLabeledReg3Grid (encList encNat) := by fun_prop
  have hPins : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate => p.1.unaryPins)
      encPlaneLabeledReg3Grid (encList (encPair encNat encNat)) := by fun_prop
  have hMu : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate => p.1.graph.edges.length)
      encPlaneLabeledReg3Grid encUnary :=
    (ComputableInPolyTime.length (encPair encNat encNat)).comp hEs
  have hLu : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate => p.1.unaryPins.length)
      encPlaneLabeledReg3Grid encUnary :=
    (ComputableInPolyTime.length (encPair encNat encNat)).comp hPins
  have hRepEdges : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate =>
        (List.range p.1.graph.edges.length).filter fun e =>
          decide (p.1.edgeLabels.getD e 0 = targetTag))
      encPlaneLabeledReg3Grid (encList encUnary) :=
    (repEdges_polyTime targetTag).comp
      (ComputableInPolyTime.fst encLabeledReg3Grid encRotationCertificate)
  have hFlags : ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate =>
        List.replicate p.1.graph.edges.length false ++
          List.replicate p.1.unaryPins.length true ++
          ((List.range p.1.graph.edges.length).filter fun e =>
            decide (p.1.edgeLabels.getD e 0 = targetTag)).flatMap fun _ => [false, true])
      encPlaneLabeledReg3Grid (encList encBool) := by
    have hf1 := ComputableInPolyTime.replicate (encA := encBool) hMu
      (ComputableInPolyTime.const (encOut := encBool) false)
    have hf2 := ComputableInPolyTime.replicate (encA := encBool) hLu
      (ComputableInPolyTime.const (encOut := encBool) true)
    have hf3 := ComputableInPolyTime.flatMapWithInput
      (f := fun (_ : LabeledReg3Grid × RotationCertificate) (_ : ℕ) => [false, true])
      hRepEdges (ComputableInPolyTime.const (encOut := encList encBool) [false, true])
    exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hf1 hf2) hf3
  convert computableInPolyTime_partitionEdgesCert.comp
    ((subdivideEdgeTagCert_fold_polyTime targetTag).prod hFlags) using 1; rfl

theorem computableInPolyTime_subdivideEdgeTagPlane (targetTag outTag1 outTag2 pinTag : ℕ) :
    ComputableInPolyTime
      (fun p : LabeledReg3Grid × RotationCertificate =>
        subdivideEdgeTagPlane p targetTag outTag1 outTag2 pinTag)
      encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid :=
  ((computableInPolyTime_subdivideEdgeTag targetTag outTag1 outTag2 pinTag).comp
    (ComputableInPolyTime.fst _ _)).prod
    (computableInPolyTime_subdivideEdgeTagCert targetTag)

/-! ### Gadgets 1, 2, and 3 (`Lemma mainLemma2` & Planar `#VertexCover`) -/

/-- Replace every `targetTag` edge with Gadget 1 (`2` tag-`0` edges and `1` `θTag` pin). -/
@[expose] def applyGadget1 (G : LabeledReg3Grid) (targetTag θTag : ℕ) : LabeledReg3Grid :=
  subdivideEdgeTag G targetTag 0 0 θTag

/-- Planar version of `applyGadget1`. -/
@[expose] def applyGadget1Plane (p : LabeledReg3Grid × RotationCertificate)
    (targetTag θTag : ℕ) : LabeledReg3Grid × RotationCertificate :=
  subdivideEdgeTagPlane p targetTag 0 0 θTag

/-- Replace every `targetTag` edge with Gadget 2 (`4` tag-`0` edges, `1` `θTag` pin, `2` `γTag`
pins), using an unused intermediate edge tag `midTag`. -/
@[expose] def applyGadget2 (G : LabeledReg3Grid) (targetTag midTag θTag γTag : ℕ) :
    LabeledReg3Grid :=
  subdivideEdgeTag (subdivideEdgeTag G targetTag midTag midTag θTag) midTag 0 0 γTag

/-- Planar version of `applyGadget2`. -/
@[expose] def applyGadget2Plane (p : LabeledReg3Grid × RotationCertificate)
    (targetTag midTag θTag γTag : ℕ) : LabeledReg3Grid × RotationCertificate :=
  subdivideEdgeTagPlane (subdivideEdgeTagPlane p targetTag midTag midTag θTag) midTag 0 0 γTag

/-- Replace every `targetTag` edge with Gadget 3 (`6` tag-`0` edges, `1` `θTag` pin, `2` `γTag`
pins, `2` `ρTag` pins), using three unused intermediate edge tags `tagL, tagR, tagRho`. -/
@[expose] def applyGadget3 (G : LabeledReg3Grid)
    (targetTag tagL tagR tagRho θTag γTag ρTag : ℕ) : LabeledReg3Grid :=
  let G1 := subdivideEdgeTag G targetTag tagL tagR θTag
  let G2 := subdivideEdgeTag G1 tagL tagRho 0 γTag
  let G3 := subdivideEdgeTag G2 tagR 0 tagRho γTag
  subdivideEdgeTag G3 tagRho 0 0 ρTag

/-- Planar version of `applyGadget3`. -/
@[expose] def applyGadget3Plane (p : LabeledReg3Grid × RotationCertificate)
    (targetTag tagL tagR tagRho θTag γTag ρTag : ℕ) : LabeledReg3Grid × RotationCertificate :=
  let p1 := subdivideEdgeTagPlane p targetTag tagL tagR θTag
  let p2 := subdivideEdgeTagPlane p1 tagL tagRho 0 γTag
  let p3 := subdivideEdgeTagPlane p2 tagR 0 tagRho γTag
  subdivideEdgeTagPlane p3 tagRho 0 0 ρTag

/-- Extract symmetric `SymSig 2` from a `2 × 2` symmetric matrix `M` (`M 0 1 = M 1 0`). -/
@[expose] def symSigOfMat (M : Matrix (Fin 2) (Fin 2) ℂ) : SymSig 2 :=
  ![M 0 0, M 0 1, M 1 1]

@[simp] theorem symSigOfMat_zero (M : Matrix (Fin 2) (Fin 2) ℂ) :
    symSigOfMat M 0 = M 0 0 := rfl

@[simp] theorem symSigOfMat_one (M : Matrix (Fin 2) (Fin 2) ℂ) :
    symSigOfMat M 1 = M 0 1 := rfl

@[simp] theorem symSigOfMat_two (M : Matrix (Fin 2) (Fin 2) ℂ) :
    symSigOfMat M 2 = M 1 1 := rfl

theorem edgeWeight_symSigOfMat {M : Matrix (Fin 2) (Fin 2) ℂ} (hsym : M 1 0 = M 0 1)
    (x y : Bool) :
    edgeWeight (symSigOfMat M 0) (symSigOfMat M 1) (symSigOfMat M 2) x y = matWeight M x y := by
  cases x <;> cases y <;> simp [hsym]

private theorem edgeMat_transpose (a b : ℂ) : (edgeMat a b)ᵀ = edgeMat a b := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem gadget1Sig_symm (a b θ₀ θ₁ : ℂ) :
    gadget1Sig a b θ₀ θ₁ 1 0 = gadget1Sig a b θ₀ θ₁ 0 1 := by
  have hT : (gadget1Sig a b θ₀ θ₁)ᵀ = gadget1Sig a b θ₀ θ₁ := by
    simp [gadget1Sig_eq_mul, Matrix.transpose_mul, edgeMat_transpose, Matrix.mul_assoc]
  exact congr_fun (congr_fun hT 0) 1

theorem gadget2Sig_symm (a b γ₀ γ₁ θ₀ θ₁ : ℂ) :
    gadget2Sig a b γ₀ γ₁ θ₀ θ₁ 1 0 = gadget2Sig a b γ₀ γ₁ θ₀ θ₁ 0 1 := by
  have hT : (gadget2Sig a b γ₀ γ₁ θ₀ θ₁)ᵀ = gadget2Sig a b γ₀ γ₁ θ₀ θ₁ := by
    simp [gadget2Sig_eq_mul, Matrix.transpose_mul, edgeMat_transpose, Matrix.mul_assoc]
  exact congr_fun (congr_fun hT 0) 1

theorem gadget3Sig_symm (a b ρ₀ ρ₁ γ₀ γ₁ θ₀ θ₁ : ℂ) :
    gadget3Sig a b ρ₀ ρ₁ γ₀ γ₁ θ₀ θ₁ 1 0 = gadget3Sig a b ρ₀ ρ₁ γ₀ γ₁ θ₀ θ₁ 0 1 := by
  have hT : (gadget3Sig a b ρ₀ ρ₁ γ₀ γ₁ θ₀ θ₁)ᵀ = gadget3Sig a b ρ₀ ρ₁ γ₀ γ₁ θ₀ θ₁ := by
    simp [gadget3Sig_eq_mul, Matrix.transpose_mul, edgeMat_transpose, Matrix.mul_assoc]
  exact congr_fun (congr_fun hT 0) 1

theorem hol3LabeledRaw_applyGadget1 (a b θ₀ θ₁ : ℂ) (binSigs : ℕ → SymSig 2)
    (unarySigs : ℕ → SymSig 1) (θTag : ℕ) (h0 : binSigs 0 = edgeSig a b)
    (hθ : unarySigs θTag = ![θ₀, θ₁])
    {G : LabeledReg3Grid} (targetTag : ℕ) (hG : IsValidLabeledReg3Grid G) :
    hol3LabeledRaw binSigs unarySigs (applyGadget1 G targetTag θTag) =
      hol3LabeledRaw (Function.update binSigs targetTag (symSigOfMat (gadget1Sig a b θ₀ θ₁)))
        unarySigs G := by
  rw [hol3LabeledRaw_eq_gen, hol3LabeledRaw_eq_gen, applyGadget1,
    hol3LabeledRawGen_subdivideEdgeTag _ _ targetTag 0 0 θTag hG]
  unfold hol3LabeledRawGen
  refine Finset.sum_congr rfl fun σ _ => congrArg (· * _) (Finset.prod_congr rfl fun e _ => ?_)
  dsimp only
  by_cases ht : G.edgeLabels.getD e.val 0 = targetTag
  · rw [ht, Function.update_self, Function.update_self, hθ,
      edgeWeight_symSigOfMat (gadget1Sig_symm a b θ₀ θ₁)]
    have h0' : (fun x y => edgeWeight (binSigs 0 0) (binSigs 0 1) (binSigs 0 2) x y) =
        matWeight (edgeMat a b) := funext fun x => funext fun y => by
      rw [h0]; exact edgeWeight_eq_matWeight_edgeMat a b x y
    rw [h0', subdivWeight_matWeight]; rfl
  · rw [Function.update_of_ne ht, Function.update_of_ne ht]

theorem hol3LabeledRaw_applyGadget2 (a b γ₀ γ₁ θ₀ θ₁ : ℂ) (binSigs : ℕ → SymSig 2)
    (unarySigs : ℕ → SymSig 1) (θTag γTag : ℕ) (h0 : binSigs 0 = edgeSig a b)
    (hθ : unarySigs θTag = ![θ₀, θ₁]) (hγ : unarySigs γTag = ![γ₀, γ₁])
    {G : LabeledReg3Grid} (targetTag midTag : ℕ) (hG : IsValidLabeledReg3Grid G)
    (hFreshM : ∀ l ∈ G.edgeLabels, l ≠ midTag) :
    hol3LabeledRaw binSigs unarySigs (applyGadget2 G targetTag midTag θTag γTag) =
      hol3LabeledRaw
        (Function.update binSigs targetTag (symSigOfMat (gadget2Sig a b γ₀ γ₁ θ₀ θ₁)))
        unarySigs G := by
  have hG1 := isValidLabeledReg3Grid_subdivideEdgeTag targetTag midTag midTag θTag hG
  rw [hol3LabeledRaw_eq_gen, hol3LabeledRaw_eq_gen, applyGadget2,
    hol3LabeledRawGen_subdivideEdgeTag _ _ midTag 0 0 γTag hG1,
    hol3LabeledRawGen_subdivideEdgeTag _ _ targetTag midTag midTag θTag hG]
  have h0' : (fun x y => edgeWeight (binSigs 0 0) (binSigs 0 1) (binSigs 0 2) x y) =
      matWeight (edgeMat a b) := funext fun x => funext fun y => by
    rw [h0]; exact edgeWeight_eq_matWeight_edgeMat a b x y
  unfold hol3LabeledRawGen
  refine Finset.sum_congr rfl fun σ _ => congrArg (· * _) (Finset.prod_congr rfl fun e _ => ?_)
  have hlt : e.val < G.edgeLabels.length := by rw [hG.2.1]; exact e.isLt
  have hneM : G.edgeLabels.getD e.val 0 ≠ midTag := by
    rw [List.getD_eq_getElem _ _ hlt]; exact hFreshM _ (List.getElem_mem hlt)
  dsimp only
  by_cases ht : G.edgeLabels.getD e.val 0 = targetTag
  · simp only [ht, Function.update_self, hθ, hγ]
    rw [edgeWeight_symSigOfMat (gadget2Sig_symm a b γ₀ γ₁ θ₀ θ₁)]
    have hM1 : subdivWeight (fun x y => edgeWeight (binSigs 0 0) (binSigs 0 1) (binSigs 0 2) x y)
        (fun x y => edgeWeight (binSigs 0 0) (binSigs 0 1) (binSigs 0 2) x y) ![γ₀, γ₁] =
        matWeight (edgeMat a b * Matrix.diagonal ![γ₀, γ₁] * edgeMat a b) :=
      funext fun x => funext fun y => by rw [h0', subdivWeight_matWeight]
    rw [hM1, subdivWeight_matWeight]
    simp only [gadget2Sig_eq_mul, Matrix.mul_assoc]
  · rw [Function.update_of_ne ht, Function.update_of_ne hneM, Function.update_of_ne ht]

theorem hol3LabeledRaw_applyGadget3 (a b ρ₀ ρ₁ γ₀ γ₁ θ₀ θ₁ : ℂ) (binSigs : ℕ → SymSig 2)
    (unarySigs : ℕ → SymSig 1) (θTag γTag ρTag : ℕ) (h0 : binSigs 0 = edgeSig a b)
    (hθ : unarySigs θTag = ![θ₀, θ₁]) (hγ : unarySigs γTag = ![γ₀, γ₁])
    (hρ : unarySigs ρTag = ![ρ₀, ρ₁])
    {G : LabeledReg3Grid} (targetTag tagL tagR tagRho : ℕ) (hG : IsValidLabeledReg3Grid G)
    (hR0 : tagR ≠ 0) (hRho0 : tagRho ≠ 0) (hLR : tagL ≠ tagR) (hRRho : tagR ≠ tagRho)
    (hFreshL : ∀ l ∈ G.edgeLabels, l ≠ tagL) (hFreshR : ∀ l ∈ G.edgeLabels, l ≠ tagR)
    (hFreshRho : ∀ l ∈ G.edgeLabels, l ≠ tagRho) :
    hol3LabeledRaw binSigs unarySigs
        (applyGadget3 G targetTag tagL tagR tagRho θTag γTag ρTag) =
      hol3LabeledRaw
        (Function.update binSigs targetTag (symSigOfMat (gadget3Sig a b ρ₀ ρ₁ γ₀ γ₁ θ₀ θ₁)))
        unarySigs G := by
  have hG1 := isValidLabeledReg3Grid_subdivideEdgeTag targetTag tagL tagR θTag hG
  have hG2 := isValidLabeledReg3Grid_subdivideEdgeTag tagL tagRho 0 γTag hG1
  have hG3 := isValidLabeledReg3Grid_subdivideEdgeTag tagR 0 tagRho γTag hG2
  rw [hol3LabeledRaw_eq_gen, hol3LabeledRaw_eq_gen, applyGadget3]
  rw [hol3LabeledRawGen_subdivideEdgeTag _ _ tagRho 0 0 ρTag hG3,
    hol3LabeledRawGen_subdivideEdgeTag _ _ tagR 0 tagRho γTag hG2,
    hol3LabeledRawGen_subdivideEdgeTag _ _ tagL tagRho 0 γTag hG1,
    hol3LabeledRawGen_subdivideEdgeTag _ _ targetTag tagL tagR θTag hG]
  have h0' : (fun x y => edgeWeight (binSigs 0 0) (binSigs 0 1) (binSigs 0 2) x y) =
      matWeight (edgeMat a b) := funext fun x => funext fun y => by
    rw [h0]; exact edgeWeight_eq_matWeight_edgeMat a b x y
  unfold hol3LabeledRawGen
  refine Finset.sum_congr rfl fun σ _ => congrArg (· * _) (Finset.prod_congr rfl fun e _ => ?_)
  have hlt : e.val < G.edgeLabels.length := by rw [hG.2.1]; exact e.isLt
  have hneL : G.edgeLabels.getD e.val 0 ≠ tagL := by
    rw [List.getD_eq_getElem _ _ hlt]; exact hFreshL _ (List.getElem_mem hlt)
  have hneR : G.edgeLabels.getD e.val 0 ≠ tagR := by
    rw [List.getD_eq_getElem _ _ hlt]; exact hFreshR _ (List.getElem_mem hlt)
  have hneRho : G.edgeLabels.getD e.val 0 ≠ tagRho := by
    rw [List.getD_eq_getElem _ _ hlt]; exact hFreshRho _ (List.getElem_mem hlt)
  dsimp only
  by_cases ht : G.edgeLabels.getD e.val 0 = targetTag
  · simp only [ht, Function.update_self, hθ, hγ, hρ,
      Function.update_of_ne hLR.symm, Function.update_of_ne hRRho.symm,
      Function.update_of_ne hR0.symm, Function.update_of_ne hRho0.symm]
    rw [edgeWeight_symSigOfMat (gadget3Sig_symm a b ρ₀ ρ₁ γ₀ γ₁ θ₀ θ₁)]
    have hMrho : subdivWeight (fun x y => edgeWeight (binSigs 0 0) (binSigs 0 1) (binSigs 0 2) x y)
        (fun x y => edgeWeight (binSigs 0 0) (binSigs 0 1) (binSigs 0 2) x y) ![ρ₀, ρ₁] =
        matWeight (edgeMat a b * Matrix.diagonal ![ρ₀, ρ₁] * edgeMat a b) :=
      funext fun x => funext fun y => by rw [h0', subdivWeight_matWeight]
    rw [hMrho, h0']
    have hML : subdivWeight
        (matWeight (edgeMat a b * Matrix.diagonal ![ρ₀, ρ₁] * edgeMat a b))
        (matWeight (edgeMat a b)) ![γ₀, γ₁] =
        matWeight (edgeMat a b * Matrix.diagonal ![ρ₀, ρ₁] * edgeMat a b *
          Matrix.diagonal ![γ₀, γ₁] * edgeMat a b) :=
      funext fun x => funext fun y => by rw [subdivWeight_matWeight]
    have hMR : subdivWeight
        (matWeight (edgeMat a b))
        (matWeight (edgeMat a b * Matrix.diagonal ![ρ₀, ρ₁] * edgeMat a b)) ![γ₀, γ₁] =
        matWeight (edgeMat a b * Matrix.diagonal ![γ₀, γ₁] *
          (edgeMat a b * Matrix.diagonal ![ρ₀, ρ₁] * edgeMat a b)) :=
      funext fun x => funext fun y => by rw [subdivWeight_matWeight]
    rw [hML, hMR, subdivWeight_matWeight]
    simp only [gadget3Sig_eq_mul, Matrix.mul_assoc]
  · rw [Function.update_of_ne ht, Function.update_of_ne hneL, Function.update_of_ne hneR,
      Function.update_of_ne hneRho, Function.update_of_ne ht]

theorem isPlaneLabeledReg3Grid_applyGadget1Plane {p : LabeledReg3Grid × RotationCertificate}
    (targetTag θTag : ℕ) (hp : IsPlaneLabeledReg3Grid p) :
    IsPlaneLabeledReg3Grid (applyGadget1Plane p targetTag θTag) :=
  isPlaneLabeledReg3Grid_subdivideEdgeTagPlane targetTag 0 0 θTag hp

theorem isPlaneLabeledReg3Grid_applyGadget2Plane {p : LabeledReg3Grid × RotationCertificate}
    (targetTag midTag θTag γTag : ℕ) (hp : IsPlaneLabeledReg3Grid p) :
    IsPlaneLabeledReg3Grid (applyGadget2Plane p targetTag midTag θTag γTag) :=
  isPlaneLabeledReg3Grid_subdivideEdgeTagPlane midTag 0 0 γTag
    (isPlaneLabeledReg3Grid_subdivideEdgeTagPlane targetTag midTag midTag θTag hp)

theorem isPlaneLabeledReg3Grid_applyGadget3Plane {p : LabeledReg3Grid × RotationCertificate}
    (targetTag tagL tagR tagRho θTag γTag ρTag : ℕ) (hp : IsPlaneLabeledReg3Grid p) :
    IsPlaneLabeledReg3Grid (applyGadget3Plane p targetTag tagL tagR tagRho θTag γTag ρTag) :=
  isPlaneLabeledReg3Grid_subdivideEdgeTagPlane tagRho 0 0 ρTag
    (isPlaneLabeledReg3Grid_subdivideEdgeTagPlane tagR 0 tagRho γTag
      (isPlaneLabeledReg3Grid_subdivideEdgeTagPlane tagL tagRho 0 γTag
        (isPlaneLabeledReg3Grid_subdivideEdgeTagPlane targetTag tagL tagR θTag hp)))

theorem computableInPolyTime_applyGadget1 (targetTag θTag : ℕ) :
    ComputableInPolyTime (fun G => applyGadget1 G targetTag θTag)
      encLabeledReg3Grid encLabeledReg3Grid :=
  computableInPolyTime_subdivideEdgeTag targetTag 0 0 θTag

theorem computableInPolyTime_applyGadget1Plane (targetTag θTag : ℕ) :
    ComputableInPolyTime (fun p => applyGadget1Plane p targetTag θTag)
      encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid :=
  computableInPolyTime_subdivideEdgeTagPlane targetTag 0 0 θTag

theorem computableInPolyTime_applyGadget2 (targetTag midTag θTag γTag : ℕ) :
    ComputableInPolyTime (fun G => applyGadget2 G targetTag midTag θTag γTag)
      encLabeledReg3Grid encLabeledReg3Grid :=
  (computableInPolyTime_subdivideEdgeTag midTag 0 0 γTag).comp
    (computableInPolyTime_subdivideEdgeTag targetTag midTag midTag θTag)

theorem computableInPolyTime_applyGadget2Plane (targetTag midTag θTag γTag : ℕ) :
    ComputableInPolyTime (fun p => applyGadget2Plane p targetTag midTag θTag γTag)
      encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid :=
  (computableInPolyTime_subdivideEdgeTagPlane midTag 0 0 γTag).comp
    (computableInPolyTime_subdivideEdgeTagPlane targetTag midTag midTag θTag)

theorem computableInPolyTime_applyGadget3 (targetTag tagL tagR tagRho θTag γTag ρTag : ℕ) :
    ComputableInPolyTime (fun G => applyGadget3 G targetTag tagL tagR tagRho θTag γTag ρTag)
      encLabeledReg3Grid encLabeledReg3Grid :=
  (computableInPolyTime_subdivideEdgeTag tagRho 0 0 ρTag).comp
    ((computableInPolyTime_subdivideEdgeTag tagR 0 tagRho γTag).comp
      ((computableInPolyTime_subdivideEdgeTag tagL tagRho 0 γTag).comp
        (computableInPolyTime_subdivideEdgeTag targetTag tagL tagR θTag)))

theorem computableInPolyTime_applyGadget3Plane (targetTag tagL tagR tagRho θTag γTag ρTag : ℕ) :
    ComputableInPolyTime (fun p => applyGadget3Plane p targetTag tagL tagR tagRho θTag γTag ρTag)
      encPlaneLabeledReg3Grid encPlaneLabeledReg3Grid :=
  (computableInPolyTime_subdivideEdgeTagPlane tagRho 0 0 ρTag).comp
    ((computableInPolyTime_subdivideEdgeTagPlane tagR 0 tagRho γTag).comp
      ((computableInPolyTime_subdivideEdgeTagPlane tagL tagRho 0 γTag).comp
        (computableInPolyTime_subdivideEdgeTagPlane targetTag tagL tagR θTag)))

end Papers.arxiv_1001_0464
