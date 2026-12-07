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

public import Papers.arxiv_1001_0464.GadgetsUnary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Planar Binary Gadgets, Finisher Closing (`F`), and Binary Step Definitions

Formalizes the core definitions of the planar 3-regular binary gadget engine for `arXiv:1001.0464`:

* `RawBinaryGadget`, `IsValidBinaryGadget`, `binaryPairSig`, `binarySymVec`: genus-zero
  multigraphs with two distinct cofacial degree-1 top tips `tipL, tipR` and all other vertices of
  degree `3`.
* `closeWithF`: merges `tipL` and `tipR` via `verifyGenusZero_mergeVertices_of_sameFace`,
  converting any planar binary gadget into a valid planar `RawUnaryGadget` with dangling signature
  `finisherMat a b *ᵥ binarySymVec a b B`, proved polynomial-time computable.
* `RawBinaryStep`, `IsValidBinaryStep`, `binaryStepKernel`, `binaryStepMat`, `stackBinaryStep`,
  `iterBinaryStep`: definitions for the unified two-swap planar stacking engine (proved in
  `Papers/arxiv-1001.0464/GadgetsBinaryEngine.lean`).
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM
open scoped Matrix BigOperators

/-! ### Planar Open Binary Gadgets and Finisher Closing (`F`) -/

/-- A planar open binary gadget with two distinct cofacial degree-1 tips `tipL, tipR`. -/
@[ext]
structure RawBinaryGadget where
  /-- Underlying multigraph (`vertices = List.range n`). -/
  graph : Graph
  /-- Accepted genus-zero rotation certificate on `graph`. -/
  cert : RotationCertificate
  /-- Left degree-1 top tip vertex. -/
  tipL : ℕ
  /-- Right degree-1 top tip vertex. -/
  tipR : ℕ
  /-- Dart index incident to `tipL`. -/
  dartL : ℕ
  /-- Dart index incident to `tipR`. -/
  dartR : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `RawBinaryGadget`. -/
enc_structure encRawBinaryGadget : RawBinaryGadget where
  graph : encGraph,
  cert : encRotationCertificate,
  tipL : encNat,
  tipR : encNat,
  dartL : encNat,
  dartR : encNat

@[fun_prop]
theorem RawBinaryGadget.graph_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → RawBinaryGadget} (hf : ComputableInPolyTime f encA encRawBinaryGadget) :
    ComputableInPolyTime (fun x => (f x).graph) encA encGraph :=
  encRawBinaryGadget_graph_polyTime hf

@[fun_prop]
theorem RawBinaryGadget.cert_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → RawBinaryGadget} (hf : ComputableInPolyTime f encA encRawBinaryGadget) :
    ComputableInPolyTime (fun x => (f x).cert) encA encRotationCertificate :=
  encRawBinaryGadget_cert_polyTime hf

@[fun_prop]
theorem RawBinaryGadget.tipL_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → RawBinaryGadget} (hf : ComputableInPolyTime f encA encRawBinaryGadget) :
    ComputableInPolyTime (fun x => (f x).tipL) encA encNat :=
  encRawBinaryGadget_tipL_polyTime hf

@[fun_prop]
theorem RawBinaryGadget.tipR_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → RawBinaryGadget} (hf : ComputableInPolyTime f encA encRawBinaryGadget) :
    ComputableInPolyTime (fun x => (f x).tipR) encA encNat :=
  encRawBinaryGadget_tipR_polyTime hf

@[fun_prop]
theorem RawBinaryGadget.dartL_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → RawBinaryGadget} (hf : ComputableInPolyTime f encA encRawBinaryGadget) :
    ComputableInPolyTime (fun x => (f x).dartL) encA encNat :=
  encRawBinaryGadget_dartL_polyTime hf

@[fun_prop]
theorem RawBinaryGadget.dartR_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → RawBinaryGadget} (hf : ComputableInPolyTime f encA encRawBinaryGadget) :
    ComputableInPolyTime (fun x => (f x).dartR) encA encNat :=
  encRawBinaryGadget_dartR_polyTime hf

@[fun_prop]
theorem RawBinaryGadget.mk_polyTime {α : Type} {encA : α ↪ List Bool}
    {f₁ : α → Graph} {f₂ : α → RotationCertificate} {f₃ f₄ f₅ f₆ : α → ℕ}
    (h₁ : ComputableInPolyTime f₁ encA encGraph)
    (h₂ : ComputableInPolyTime f₂ encA encRotationCertificate)
    (h₃ : ComputableInPolyTime f₃ encA encNat)
    (h₄ : ComputableInPolyTime f₄ encA encNat)
    (h₅ : ComputableInPolyTime f₅ encA encNat)
    (h₆ : ComputableInPolyTime f₆ encA encNat) :
    ComputableInPolyTime
      (fun x => RawBinaryGadget.mk (f₁ x) (f₂ x) (f₃ x) (f₄ x) (f₅ x) (f₆ x)) encA
      encRawBinaryGadget :=
  encRawBinaryGadget_mk_polyTime h₁ h₂ h₃ h₄ h₅ h₆

/-- Cofaciality of two dart indices in a genus-zero embedded multigraph. -/
@[expose] def DartsCofacial (G : Graph) (c : RotationCertificate) (i j : ℕ) : Prop :=
  ∃ (hc : verifyGenusZero G c = true)
    (hi : i < 2 * G.edges.length) (hj : j < 2 * G.edges.length),
    (decode G c ((verifyGenusZero_eq_true_iff G c).mp hc).1).faceNext.SameCycle
      ((Dart.indexEquiv G).symm ⟨i, hi⟩) ((Dart.indexEquiv G).symm ⟨j, hj⟩)

/-- Validity of a planar open binary gadget: canonical vertices `0, …, n - 1`, two distinct
cofacial degree-1 tips `tipL, tipR`, degree `3` at all other vertices, and genus zero. -/
@[expose] def IsValidBinaryGadget (B : RawBinaryGadget) : Prop :=
  B.graph.vertices = List.range B.graph.vertices.length ∧
    B.tipL < B.graph.vertices.length ∧ B.tipR < B.graph.vertices.length ∧ B.tipL ≠ B.tipR ∧
    (∀ e ∈ B.graph.edges, e.1 < B.graph.vertices.length ∧ e.2 < B.graph.vertices.length) ∧
    vertDeg B.graph B.tipL = 1 ∧ vertDeg B.graph B.tipR = 1 ∧
    (∀ v < B.graph.vertices.length, v ≠ B.tipL → v ≠ B.tipR → vertDeg B.graph v = 3) ∧
    B.dartL < 2 * B.graph.edges.length ∧ B.dartR < 2 * B.graph.edges.length ∧
    dartIdxVertex B.graph B.dartL = B.tipL ∧ dartIdxVertex B.graph B.dartR = B.tipR ∧
    DartsCofacial B.graph B.cert B.dartL B.dartR

/-- Binary partition function of `B` conditioned on `(σ tipL, σ tipR) = (bL, bR)`. -/
@[expose] def binaryPairSig (a b : ℂ) (B : RawBinaryGadget) (bL bR : Bool) : ℂ :=
  ∑ σ : Fin B.graph.vertices.length → Bool,
    if (if h : B.tipL < B.graph.vertices.length then σ ⟨B.tipL, h⟩ else false) = bL ∧
       (if h : B.tipR < B.graph.vertices.length then σ ⟨B.tipR, h⟩ else false) = bR then
      ∏ e : Fin B.graph.edges.length,
        edgeWeight a 1 b (assignAt B.graph σ B.graph.edges[e.val].1)
          (assignAt B.graph σ B.graph.edges[e.val].2)
    else 0

theorem binaryPairSig_eq_sum (a b : ℂ) (B : RawBinaryGadget) (cL cR : Bool) :
    binaryPairSig a b B cL cR =
      ∑ σ : Fin B.graph.vertices.length → Bool,
        if (if h : B.tipL < B.graph.vertices.length then σ ⟨B.tipL, h⟩ else false) = cL ∧
           (if h : B.tipR < B.graph.vertices.length then σ ⟨B.tipR, h⟩ else false) = cR then
          ∏ e : Fin B.graph.edges.length,
            edgeWeight a 1 b (assignAt B.graph σ B.graph.edges[e.val].1)
              (assignAt B.graph σ B.graph.edges[e.val].2)
        else 0 := rfl

/-- Compressed `Fin 3` signature vector `![s₀₀, s₀₁, s₁₁]` of a binary gadget. -/
@[expose] def binarySymVec (a b : ℂ) (B : RawBinaryGadget) : Fin 3 → ℂ :=
  ![binaryPairSig a b B false false, binaryPairSig a b B false true,
    binaryPairSig a b B true true]

@[simp] theorem binarySymVec_zero (a b : ℂ) (B : RawBinaryGadget) :
    binarySymVec a b B 0 = binaryPairSig a b B false false := rfl

@[simp] theorem binarySymVec_one (a b : ℂ) (B : RawBinaryGadget) :
    binarySymVec a b B 1 = binaryPairSig a b B false true := rfl

@[simp] theorem binarySymVec_two (a b : ℂ) (B : RawBinaryGadget) :
    binarySymVec a b B 2 = binaryPairSig a b B true true := rfl

/-- Symmetry predicate `s₀₁ = s₁₀` for a binary gadget. -/
@[expose] def IsSymBinaryGadget (a b : ℂ) (B : RawBinaryGadget) : Prop :=
  binaryPairSig a b B false true = binaryPairSig a b B true false

theorem IsSymBinaryGadget.intro {a b : ℂ} {B : RawBinaryGadget}
    (h : binaryPairSig a b B false true = binaryPairSig a b B true false) :
    IsSymBinaryGadget a b B := h

theorem IsSymBinaryGadget.eq {a b : ℂ} {B : RawBinaryGadget} (h : IsSymBinaryGadget a b B) :
    binaryPairSig a b B false true = binaryPairSig a b B true false := h

/-- Injective vertex relabeling preserves vertex degrees. -/
theorem vertDeg_relabel_inj (es : List (ℕ × ℕ)) (f : ℕ → ℕ) (u : ℕ)
    (hinj : ∀ e ∈ es, (f e.1 = f u ↔ e.1 = u) ∧ (f e.2 = f u ↔ e.2 = u))
    (vs1 vs2 : List ℕ) :
    vertDeg ⟨vs1, es.map fun e => (f e.1, f e.2)⟩ (f u) = vertDeg ⟨vs2, es⟩ u := by
  induction es with
  | nil => simp
  | cons e es ih =>
      have he := hinj e (List.mem_cons_self ..)
      have htail := ih (fun e' he' => hinj e' (List.mem_cons_of_mem _ he'))
      rw [List.map_cons, vertDeg_cons, vertDeg_cons]
      simp only [he.1, he.2, htail]

/-- Close a planar open binary gadget by merging its two cofacial degree-1 tips `tipL` and `tipR`
into a single degree-2 port, implementing the finisher matrix `F = !![a, 0, 1; 1, 0, b]`. -/
@[expose] def closeWithF (B : RawBinaryGadget) : RawUnaryGadget :=
  let nB := B.graph.vertices.length
  let down : ℕ → ℕ := fun v => if B.tipR < v then v - 1 else v
  let remap : ℕ → ℕ := fun v => down (if v = B.tipR then B.tipL else v)
  { graph :=
      ⟨List.range (nB - 1), B.graph.edges.map fun e => (remap e.1, remap e.2)⟩
    cert := certSwap B.cert B.dartL B.dartR
    port := down B.tipL
    portDartIdx := B.dartL }

theorem isValidUnaryGadget_closeWithF {B : RawBinaryGadget} (hB : IsValidBinaryGadget B) :
    IsValidUnaryGadget (closeWithF B) := by
  obtain ⟨hBV, hL, hR, hLR, hBend, hdegL, hdegR, hdegO, hdL, hdR, hdLV, hdRV,
    hc, _, _, hface⟩ := hB
  set nB := B.graph.vertices.length
  let down : ℕ → ℕ := fun v => if B.tipR < v then v - 1 else v
  let remap : ℕ → ℕ := fun v => down (if v = B.tipR then B.tipL else v)
  have hremap_lt : ∀ v < nB, remap v < nB - 1 := fun v hv => by
    dsimp only [remap, down]; split_ifs <;> omega
  have hB_decl : ∀ v ∈ B.graph.incidenceVertices, v ∈ B.graph.vertices := by
    rw [endpointsDeclared_iff]; intro e he; rw [hBV]
    exact ⟨List.mem_range.mpr (hBend e he).1, List.mem_range.mpr (hBend e he).2⟩
  have hdeg_map : ∀ v < nB - 1,
      vertDeg (closeWithF B).graph v =
        if v = down B.tipL then vertDeg B.graph B.tipL + vertDeg B.graph B.tipR
        else vertDeg B.graph (if v < B.tipR then v else v + 1) := by
    intro v hv
    have hsum : ∀ es : List (ℕ × ℕ), (∀ e ∈ es, e.1 < nB ∧ e.2 < nB) →
        (es.map fun e =>
          (if remap e.1 = v then 1 else 0) + (if remap e.2 = v then 1 else 0)).sum =
        if v = down B.tipL then
          (es.map fun e => (if e.1 = B.tipL then 1 else 0) + (if e.2 = B.tipL then 1 else 0)).sum +
          (es.map fun e => (if e.1 = B.tipR then 1 else 0) + (if e.2 = B.tipR then 1 else 0)).sum
        else
          (es.map fun e =>
            (if e.1 = (if v < B.tipR then v else v + 1) then 1 else 0) +
            (if e.2 = (if v < B.tipR then v else v + 1) then 1 else 0)).sum := by
      intro es hes
      induction es with
      | nil => split_ifs <;> rfl
      | cons e es ih =>
          have he := hes e (List.mem_cons_self ..)
          have htl := ih (fun e' he' => hes e' (List.mem_cons_of_mem _ he'))
          have hpt : ∀ x < nB,
              (if remap x = v then 1 else 0) =
              if v = down B.tipL then
                (if x = B.tipL then 1 else 0) + (if x = B.tipR then 1 else 0)
              else if x = (if v < B.tipR then v else v + 1) then 1 else 0 := fun x hx => by
            by_cases hvL : v = down B.tipL
            · rw [ite_eq_left hvL]; subst hvL
              by_cases hxR : x = B.tipR
              · subst hxR; simp [remap, hLR.symm]
              · by_cases hxL : x = B.tipL
                · subst hxL; simp [remap, hLR]
                · have hne : remap x ≠ down B.tipL := by
                    dsimp only [remap, down]; rw [ite_eq_right hxR]; split_ifs <;> omega
                  simp [hxL, hxR, hne]
            · rw [ite_eq_right hvL]
              by_cases hxR : x = B.tipR
              · subst hxR
                have hne1 : remap B.tipR ≠ v := by simpa [remap] using Ne.symm hvL
                have hne2 : B.tipR ≠ if v < B.tipR then v else v + 1 := by split_ifs <;> omega
                simp [hne1, hne2]
              · have hiff : remap x = v ↔ x = if v < B.tipR then v else v + 1 := by
                  dsimp only [remap, down]; rw [ite_eq_right hxR]; split_ifs <;> omega
                by_cases h : x = if v < B.tipR then v else v + 1
                · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
                · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]
          simp only [List.map_cons, List.sum_cons, hpt e.1 he.1, hpt e.2 he.2, htl]
          split_ifs <;> omega
    change ((B.graph.edges.map fun e => (remap e.1, remap e.2)).map fun e =>
      (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum = _
    rw [List.map_map]
    exact hsum B.graph.edges hBend
  have hGlen : (closeWithF B).graph.vertices.length = nB - 1 := by simp [closeWithF, nB]
  refine ⟨by simp [closeWithF],
    by rw [hGlen]; dsimp only [closeWithF, down]; split_ifs <;> omega,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he; rw [hGlen]
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact ⟨hremap_lt _ (hBend e0 he0).1, hremap_lt _ (hBend e0 he0).2⟩
  · have hlt : down B.tipL < nB - 1 := by dsimp only [down]; split_ifs <;> omega
    change vertDeg (closeWithF B).graph (down B.tipL) = 2
    rw [hdeg_map _ hlt, ite_eq_left rfl, hdegL, hdegR]
  · intro v hv hne
    rw [hGlen] at hv
    change v ≠ down B.tipL at hne
    rw [hdeg_map v hv, ite_eq_right hne]
    refine hdegO (if v < B.tipR then v else v + 1) (by split_ifs <;> omega) ?_ ?_
    · intro h1; apply hne; dsimp only [down]; split_ifs at h1 ⊢ <;> omega
    · split_ifs <;> omega
  · simpa [closeWithF] using hdL
  · rw [dartIdxVertex_eq_ite]
    rw [dartIdxVertex_eq_ite] at hdLV
    dsimp only [closeWithF]
    have hlt : B.dartL / 2 < B.graph.edges.length := by omega
    rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map]
    rw [List.getD_eq_getElem _ _ hlt] at hdLV
    by_cases hpar : B.dartL % 2 = 0
    · simp only [hpar, ↓reduceIte] at hdLV ⊢
      rw [hdLV, ite_eq_right hLR]
    · simp only [hpar, ↓reduceIte] at hdLV ⊢
      rw [hdLV, ite_eq_right hLR]
  · let dL : Dart B.graph := (Dart.indexEquiv B.graph).symm ⟨B.dartL, hdL⟩
    let dR : Dart B.graph := (Dart.indexEquiv B.graph).symm ⟨B.dartR, hdR⟩
    have hdL_idx : dL.index = B.dartL :=
      congrArg Fin.val ((Dart.indexEquiv B.graph).apply_symm_apply _)
    have hdR_idx : dR.index = B.dartR :=
      congrArg Fin.val ((Dart.indexEquiv B.graph).apply_symm_apply _)
    have hdL_v : dL.vertex = B.tipL := by rw [← dartIdxVertex_eq_dart_vertex dL, hdL_idx, hdLV]
    have hdR_v : dR.vertex = B.tipR := by rw [← dartIdxVertex_eq_dart_vertex dR, hdR_idx, hdRV]
    have hne : dL.vertex ≠ dR.vertex := by rw [hdL_v, hdR_v]; exact hLR
    have hMerge := verifyGenusZero_mergeVertices_of_sameFace hB_decl hc dL dR hne hface
    rw [hdL_idx, hdR_idx] at hMerge
    have hM_decl : ∀ v ∈ (mergeGraph dL dR).incidenceVertices, v ∈ (mergeGraph dL dR).vertices :=
      endpoints_declared_relabel B.graph _ hB_decl
    let cleanV : List ℕ := (List.range nB).filter (fun v => decide (v ≠ B.tipR))
    let Hclean : Graph := ⟨cleanV, (mergeGraph dL dR).edges⟩
    have hClean_decl : ∀ v ∈ Hclean.incidenceVertices, v ∈ Hclean.vertices := by
      rw [endpointsDeclared_iff]; intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      have hupd : ∀ w < nB, Function.update id dR.vertex dL.vertex w ∈ cleanV := fun w hw => by
        rw [hdL_v, hdR_v]
        simp only [cleanV, List.mem_filter, List.mem_range, decide_eq_true_eq]
        by_cases h : w = B.tipR
        · subst h; simp [hL, hLR]
        · simp [hw, h]
      exact ⟨hupd e0.1 (hBend e0 he0).1, hupd e0.2 (hBend e0 he0).2⟩
    have hClean_gen := verifyGenusZero_of_edges_eq (G := mergeGraph dL dR) (H := Hclean)
      rfl hM_decl hClean_decl hMerge
    have hdown_inj : Set.InjOn down {v | v ∈ Hclean.vertices} := by
      intro x hx y hy hxy
      simp only [Set.mem_ofPred_eq, Hclean, cleanV, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hx hy
      dsimp only [down] at hxy
      split_ifs at hxy <;> omega
    have hRel := verifyGenusZero_relabel_of_injOn down hClean_decl hdown_inj hClean_gen
    have hRel_decl := endpoints_declared_relabel Hclean down hClean_decl
    have hEdgesEq : (Hclean.relabel down).edges = (closeWithF B).graph.edges := by
      change ((B.graph.edges.map fun e =>
          (Function.update id dR.vertex dL.vertex e.1,
           Function.update id dR.vertex dL.vertex e.2)).map fun e => (down e.1, down e.2)) = _
      simp only [List.map_map, Function.comp_def, closeWithF, hdL_v, hdR_v]
      refine List.map_congr_left fun e _ => ?_
      refine Prod.ext ?_ ?_
      · by_cases h : e.1 = B.tipR <;> simp [h, down]
      · by_cases h : e.2 = B.tipR <;> simp [h, down]
    have hFin_decl : ∀ v ∈ (closeWithF B).graph.incidenceVertices,
        v ∈ (closeWithF B).graph.vertices := by
      rw [endpointsDeclared_iff]; intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      simp only [closeWithF, List.mem_range]
      exact ⟨hremap_lt _ (hBend e0 he0).1, hremap_lt _ (hBend e0 he0).2⟩
    exact verifyGenusZero_of_edges_eq hEdgesEq hRel_decl hFin_decl hRel

theorem unaryDanglingSig_closeWithF (a b : ℂ) {B : RawBinaryGadget} (hB : IsValidBinaryGadget B) :
    unaryDanglingSig a b (closeWithF B) = finisherMat a b *ᵥ binarySymVec a b B := by
  have hU := isValidUnaryGadget_closeWithF hB
  obtain ⟨hBV, hL, hR, hLR, hBend, _, _, _, _, _, _, _, _, _, _, _⟩ := hB
  set nB := B.graph.vertices.length
  let down : ℕ → ℕ := fun v => if B.tipR < v then v - 1 else v
  let remap : ℕ → ℕ := fun v => down (if v = B.tipR then B.tipL else v)
  have hremap_lt : ∀ v < nB, remap v < nB - 1 := fun v hv => by
    dsimp only [remap, down]; split_ifs <;> omega
  have hInt : ∀ c : Bool,
      unaryInternalSig a b (closeWithF B) c = binaryPairSig a b B c c := by
    intro c
    rw [unaryInternalSig_eq_sum]
    unfold binaryPairSig
    let lift : (Fin (closeWithF B).graph.vertices.length → Bool) → (Fin nB → Bool) :=
      fun σ v => σ ⟨remap v.val, by
        change remap v.val < (List.range (nB - 1)).length
        rw [List.length_range]; exact hremap_lt v.val v.isLt⟩
    have hlift_inj : Function.Injective lift := by
      intro σ₁ σ₂ heq
      funext ⟨k, hk⟩
      have hk' : k < nB - 1 := by simpa [closeWithF, nB] using hk
      let u : ℕ := if k < B.tipR then k else k + 1
      have hu : u < nB := by dsimp only [u]; split_ifs <;> omega
      have hru : remap u = k := by dsimp only [u, remap, down]; split_ifs <;> omega
      have h := congrFun heq ⟨u, hu⟩
      simp only [lift, hru] at h
      exact h
    have hlift_range : ∀ τ : Fin nB → Bool,
        (∃ σ, lift σ = τ) ↔ τ ⟨B.tipL, hL⟩ = τ ⟨B.tipR, hR⟩ := by
      intro τ
      constructor
      · rintro ⟨σ, rfl⟩
        dsimp only [lift]
        congr 1; apply Fin.ext
        dsimp only [remap, down]; rw [ite_eq_right hLR, ite_eq_left rfl]
      · intro hEq
        refine ⟨fun k => τ ⟨if k.val < B.tipR then k.val else k.val + 1, by
            have hk' : k.val < nB - 1 := by simpa [closeWithF, nB] using k.isLt
            split_ifs <;> omega⟩, funext fun ⟨v, hv⟩ => ?_⟩
        dsimp only [lift]
        by_cases hvR : v = B.tipR
        · subst hvR
          have h1 : remap B.tipR = down B.tipL := by simp [remap]
          have h2 : (if down B.tipL < B.tipR then down B.tipL else down B.tipL + 1) = B.tipL := by
            dsimp only [down]; split_ifs <;> omega
          simpa only [h1, h2] using hEq
        · have h2 : (if remap v < B.tipR then remap v else remap v + 1) = v := by
            dsimp only [remap, down]; split_ifs <;> omega
          simp only [h2]
    have hterm : ∀ σ : Fin (closeWithF B).graph.vertices.length → Bool,
        (if (if h : (closeWithF B).port < (closeWithF B).graph.vertices.length then
            σ ⟨(closeWithF B).port, h⟩ else false) = c then
          ∏ e : Fin (closeWithF B).graph.edges.length,
            edgeWeight a 1 b (assignAt (closeWithF B).graph σ (closeWithF B).graph.edges[e.val].1)
              (assignAt (closeWithF B).graph σ (closeWithF B).graph.edges[e.val].2)
        else 0) =
        (if (if h : B.tipL < nB then lift σ ⟨B.tipL, h⟩ else false) = c ∧
            (if h : B.tipR < nB then lift σ ⟨B.tipR, h⟩ else false) = c then
          ∏ e : Fin B.graph.edges.length,
            edgeWeight a 1 b (assignAt B.graph (lift σ) B.graph.edges[e.val].1)
              (assignAt B.graph (lift σ) B.graph.edges[e.val].2)
        else 0) := by
      intro σ
      have hpL : lift σ ⟨B.tipL, hL⟩ = σ ⟨(closeWithF B).port, hU.2.1⟩ := by
        dsimp only [lift]; congr 1; apply Fin.ext
        change remap B.tipL = down B.tipL; simp [remap, hLR]
      have hpR : lift σ ⟨B.tipR, hR⟩ = σ ⟨(closeWithF B).port, hU.2.1⟩ := by
        dsimp only [lift]; congr 1; apply Fin.ext
        change remap B.tipR = down B.tipL; simp [remap]
      simp only [hU.2.1, hL, hR, ↓reduceDIte, hpL, hpR, and_self]
      split_ifs
      · have hprodList : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℂ),
            (∏ e : Fin l.length, f l[e.val]) = (l.map f).prod := fun l f => by
          rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp
        rw [hprodList (closeWithF B).graph.edges (fun e =>
              edgeWeight a 1 b (assignAt (closeWithF B).graph σ e.1)
                (assignAt (closeWithF B).graph σ e.2)),
            hprodList B.graph.edges (fun e =>
              edgeWeight a 1 b (assignAt B.graph (lift σ) e.1) (assignAt B.graph (lift σ) e.2))]
        change ((B.graph.edges.map fun e => (remap e.1, remap e.2)).map _).prod = _
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun e he => ?_
        have h1 := (hBend e he).1; have h2 := (hBend e he).2
        have h1' : remap e.1 < (closeWithF B).graph.vertices.length := by
          simpa [closeWithF, nB] using hremap_lt e.1 h1
        have h2' : remap e.2 < (closeWithF B).graph.vertices.length := by
          simpa [closeWithF, nB] using hremap_lt e.2 h2
        simp only [Function.comp_apply]
        rw [assignAt_range (closeWithF B).graph hU.1 σ h1',
          assignAt_range (closeWithF B).graph hU.1 σ h2',
          assignAt_range B.graph hBV (lift σ) h1,
          assignAt_range B.graph hBV (lift σ) h2]
      · rfl
    simp_rw [hterm]
    rw [← Finset.sum_image (f := fun τ : Fin nB → Bool =>
        if (if h : B.tipL < nB then τ ⟨B.tipL, h⟩ else false) = c ∧
           (if h : B.tipR < nB then τ ⟨B.tipR, h⟩ else false) = c then
          ∏ e : Fin B.graph.edges.length,
            edgeWeight a 1 b (assignAt B.graph τ B.graph.edges[e.val].1)
              (assignAt B.graph τ B.graph.edges[e.val].2)
        else 0) (g := lift) (fun _ _ _ _ h => hlift_inj h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hnot => ?_
    have hne : τ ⟨B.tipL, hL⟩ ≠ τ ⟨B.tipR, hR⟩ := fun h =>
      hnot (Finset.mem_image.mpr (let ⟨σ, hσ⟩ := (hlift_range τ).mpr h; ⟨σ, Finset.mem_univ _, hσ⟩))
    simp only [hL, hR, ↓reduceDIte]
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    exact hne (h1.trans h2.symm)
  ext i
  fin_cases i <;>
    simp [unaryDanglingSig_eq_mulVec, finisherMat_row_zero, finisherMat_row_one,
      edgeMat_row_zero, edgeMat_row_one, hInt false, hInt true,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]

theorem computableInPolyTime_closeWithF :
    ComputableInPolyTime closeWithF encRawBinaryGadget encRawUnaryGadget := by
  have hG : ComputableInPolyTime (fun B : RawBinaryGadget => B.graph)
      encRawBinaryGadget encGraph := by fun_prop
  have hC : ComputableInPolyTime (fun B : RawBinaryGadget => B.cert)
      encRawBinaryGadget encRotationCertificate := by fun_prop
  have hL : ComputableInPolyTime (fun B : RawBinaryGadget => B.tipL)
      encRawBinaryGadget encNat := by fun_prop
  have hR : ComputableInPolyTime (fun B : RawBinaryGadget => B.tipR)
      encRawBinaryGadget encNat := by fun_prop
  have hDL : ComputableInPolyTime (fun B : RawBinaryGadget => B.dartL)
      encRawBinaryGadget encNat := by fun_prop
  have hDR : ComputableInPolyTime (fun B : RawBinaryGadget => B.dartR)
      encRawBinaryGadget encNat := by fun_prop
  have hVs := encGraph_vertices_polyTime hG
  have hEs := encGraph_edges_polyTime hG
  have hNu : ComputableInPolyTime (fun B : RawBinaryGadget => B.graph.vertices.length - 1)
      encRawBinaryGadget encUnary :=
    ComputableInPolyTime.unary_sub.comp
      (((ComputableInPolyTime.length encNat).comp hVs).prod (ComputableInPolyTime.const 1))
  have hNewV : ComputableInPolyTime
      (fun B : RawBinaryGadget => List.range (B.graph.vertices.length - 1))
      encRawBinaryGadget (encList encNat) := by
    convert (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hNu) using 1
    funext _; simp
  have hDown : ComputableInPolyTime
      (fun p : ℕ × ℕ => if p.1 < p.2 then p.2 - 1 else p.2)
      (encPair encNat encNat) encNat := by
    have hp1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encNat encNat) encNat := by
      fun_prop
    have hp2 : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encNat encNat) encNat := by
      fun_prop
    have hsub := ComputableInPolyTime.binary_sub.comp (hp2.prod (ComputableInPolyTime.const 1))
    convert ComputableInPolyTime.ite' (ComputableInPolyTime.binary_lt' hp1 hp2) hsub hp2 using 1
    funext ⟨_, _⟩; simp only [Function.comp_apply, decide_eq_true_eq]
  have hRemapPt : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ =>
        let w := if q.2 = q.1.2 then q.1.1 else q.2
        if q.1.2 < w then w - 1 else w)
      (encPair (encPair encNat encNat) encNat) encNat := by
    let encQ := encPair (encPair encNat encNat) encNat
    have hq11 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.1) encQ encNat := by fun_prop
    have hq12 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.1.2) encQ encNat := by fun_prop
    have hq2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => q.2) encQ encNat := by fun_prop
    have hw : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => if q.2 = q.1.2 then q.1.1 else q.2)
        encQ encNat := by
      convert ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hq2 hq12) hq11 hq2 using 1
      funext ⟨⟨_, _⟩, _⟩; simp only [decide_eq_true_eq]
    exact hDown.comp (hq12.prod hw)
  have hRemapEdge : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) =>
        (let w1 := if q.2.1 = q.1.2 then q.1.1 else q.2.1
         if q.1.2 < w1 then w1 - 1 else w1,
         let w2 := if q.2.2 = q.1.2 then q.1.1 else q.2.2
         if q.1.2 < w2 then w2 - 1 else w2))
      (encPair (encPair encNat encNat) (encPair encNat encNat)) (encPair encNat encNat) :=
    (hRemapPt.comp ((ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))).prod
    (hRemapPt.comp ((ComputableInPolyTime.fst _ _).prod
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))
  have hNewE := ComputableInPolyTime.mapWith hRemapEdge (hL.prod hR) hEs
  have hNewG := encGraph_mk_polyTime hNewV hNewE
  have hNewC := computableInPolyTime_certSwap.comp (hC.prod (hDL.prod hDR))
  have hNewP := hDown.comp (hR.prod hL)
  exact encRawUnaryGadget_mk_polyTime hNewG hNewC hNewP hDL

/-! ### Unified Two-Swap Planar Binary Step Definitions (`M₄`, `M₇`, `M₈`, `M₉`) -/

/-- A fixed connected planar binary step with `inL = 0`, `inR = 1` (degree `2`), `outL = 2`,
`outR = 3` (degree `1`), and all other vertices `4, …, n - 1` of degree `3`. -/
@[ext]
structure RawBinaryStep where
  /-- Underlying multigraph (`vertices = List.range n`, `4 ≤ n`). -/
  graph : Graph
  /-- Accepted genus-zero rotation certificate on `graph`. -/
  cert : RotationCertificate
  /-- Dart index at `inL = 0`. -/
  dInL : ℕ
  /-- Dart index at `inR = 1`. -/
  dInR : ℕ
  /-- Dart index at `outL = 2`. -/
  dOutL : ℕ
  /-- Dart index at `outR = 3`. -/
  dOutR : ℕ
  deriving DecidableEq, Repr

/-- Validity of a connected planar binary step, including the face-avoidance condition preserving
cofaciality of `(outL, outR)` across both vertex merges. -/
@[expose] def IsValidBinaryStep (S : RawBinaryStep) : Prop :=
  S.graph.vertices = List.range S.graph.vertices.length ∧
    4 ≤ S.graph.vertices.length ∧
    (∀ e ∈ S.graph.edges, e.1 < S.graph.vertices.length ∧ e.2 < S.graph.vertices.length) ∧
    vertDeg S.graph 0 = 2 ∧ vertDeg S.graph 1 = 2 ∧
    vertDeg S.graph 2 = 1 ∧ vertDeg S.graph 3 = 1 ∧
    (∀ v < S.graph.vertices.length, 4 ≤ v → vertDeg S.graph v = 3) ∧
    S.dInL < 2 * S.graph.edges.length ∧ S.dInR < 2 * S.graph.edges.length ∧
    S.dOutL < 2 * S.graph.edges.length ∧ S.dOutR < 2 * S.graph.edges.length ∧
    dartIdxVertex S.graph S.dInL = 0 ∧ dartIdxVertex S.graph S.dInR = 1 ∧
    dartIdxVertex S.graph S.dOutL = 2 ∧ dartIdxVertex S.graph S.dOutR = 3 ∧
    ∃ (hc : verifyGenusZero S.graph S.cert = true)
      (hiL : S.dInL < 2 * S.graph.edges.length) (hiR : S.dInR < 2 * S.graph.edges.length)
      (hoL : S.dOutL < 2 * S.graph.edges.length) (hoR : S.dOutR < 2 * S.graph.edges.length),
      let r := decode S.graph S.cert ((verifyGenusZero_eq_true_iff _ _).mp hc).1
      let eD := Dart.indexEquiv S.graph
      let xInL := eD.symm ⟨S.dInL, hiL⟩
      let xInR := eD.symm ⟨S.dInR, hiR⟩
      let xOutL := eD.symm ⟨S.dOutL, hoL⟩
      let xOutR := eD.symm ⟨S.dOutR, hoR⟩
      r.faceNext.SameCycle xInL xInR ∧
      ∃ n : ℕ,
        (r.faceNext^[n] xOutL = xOutR ∧
          ∀ j < n, r.faceNext^[j + 1] xOutL ≠ xInL ∧ r.faceNext^[j + 1] xOutL ≠ xInR) ∨
        (r.faceNext^[n] xOutR = xOutL ∧
          ∀ j < n, r.faceNext^[j + 1] xOutR ≠ xInL ∧ r.faceNext^[j + 1] xOutR ≠ xInR)

/-- Kernel of `S` mapping `(iL, iR, oL, oR)` to the sum over internal vertices `4, …, n - 1`. -/
@[expose] def binaryStepKernel (a b : ℂ) (S : RawBinaryStep) (iL iR oL oR : Bool) : ℂ :=
  let n := S.graph.vertices.length
  let val (σ : Fin (n - 4) → Bool) (v : ℕ) : Bool :=
    if v = 0 then iL else if v = 1 then iR else if v = 2 then oL else if v = 3 then oR
    else if h : v - 4 < n - 4 then σ ⟨v - 4, h⟩ else false
  ∑ σ : Fin (n - 4) → Bool,
    ∏ e : Fin S.graph.edges.length,
      edgeWeight a 1 b (val σ S.graph.edges[e.val].1) (val σ S.graph.edges[e.val].2)

theorem binaryStepKernel_eq_sum (a b : ℂ) (S : RawBinaryStep) (iL iR oL oR : Bool) :
    binaryStepKernel a b S iL iR oL oR =
      let n := S.graph.vertices.length
      let val (σ : Fin (n - 4) → Bool) (v : ℕ) : Bool :=
        if v = 0 then iL else if v = 1 then iR else if v = 2 then oL else if v = 3 then oR
        else if h : v - 4 < n - 4 then σ ⟨v - 4, h⟩ else false
      ∑ σ : Fin (n - 4) → Bool,
        ∏ e : Fin S.graph.edges.length,
          edgeWeight a 1 b (val σ S.graph.edges[e.val].1) (val σ S.graph.edges[e.val].2) := rfl

/-- `3 × 3` transfer matrix of a symmetric binary step `S` on compressed symmetric vectors
`![s₀₀, s₀₁, s₁₁]`. -/
@[expose] def binaryStepMat (a b : ℂ) (S : RawBinaryStep) : Matrix (Fin 3) (Fin 3) ℂ :=
  let K := binaryStepKernel a b S
  !![K false false false false, K false true false false + K true false false false,
       K true true false false;
     K false false false true, K false true false true + K true false false true,
       K true true false true;
     K false false true true, K false true true true + K true false true true,
       K true true true true]

theorem binaryStepMat_row_zero (a b : ℂ) (S : RawBinaryStep) :
    binaryStepMat a b S 0 =
      ![binaryStepKernel a b S false false false false,
        binaryStepKernel a b S false true false false +
          binaryStepKernel a b S true false false false,
        binaryStepKernel a b S true true false false] := rfl

theorem binaryStepMat_row_one (a b : ℂ) (S : RawBinaryStep) :
    binaryStepMat a b S 1 =
      ![binaryStepKernel a b S false false false true,
        binaryStepKernel a b S false true false true +
          binaryStepKernel a b S true false false true,
        binaryStepKernel a b S true true false true] := rfl

theorem binaryStepMat_row_two (a b : ℂ) (S : RawBinaryStep) :
    binaryStepMat a b S 2 =
      ![binaryStepKernel a b S false false true true,
        binaryStepKernel a b S false true true true +
          binaryStepKernel a b S true false true true,
        binaryStepKernel a b S true true true true] := rfl

/-- Symmetry condition guaranteeing `binaryStepKernel` preserves `s₀₁ = s₁₀`. -/
@[expose] def IsSymBinaryStep (a b : ℂ) (S : RawBinaryStep) : Prop :=
  binaryStepKernel a b S false false false true = binaryStepKernel a b S false false true false ∧
    binaryStepKernel a b S false true false true + binaryStepKernel a b S true false false true =
      binaryStepKernel a b S false true true false + binaryStepKernel a b S true false true false ∧
    binaryStepKernel a b S true true false true = binaryStepKernel a b S true true true false

/-- Stack one copy of binary step `S` onto open binary gadget `B`, merging `0 ↦ tipL` and
`1 ↦ tipR` via two certificate swaps while placing the new tips at `nB` (`outL`) and `nB + 1`
(`outR`). -/
@[expose] def stackBinaryStep (S : RawBinaryStep) (B : RawBinaryGadget) : RawBinaryGadget :=
  let nB := B.graph.vertices.length
  let nS := S.graph.vertices.length
  let mB := B.graph.edges.length
  let remap : ℕ → ℕ := fun v => if v = 0 then B.tipL else if v = 1 then B.tipR else nB + (v - 2)
  { graph :=
      ⟨List.range (nB + (nS - 2)),
       B.graph.edges ++ S.graph.edges.map fun e => (remap e.1, remap e.2)⟩
    cert := certSwap
      (certSwap (appendDisjointCert mB B.cert S.cert) B.dartL (2 * mB + S.dInL))
      B.dartR (2 * mB + S.dInR)
    tipL := nB
    tipR := nB + 1
    dartL := 2 * mB + S.dOutL
    dartR := 2 * mB + S.dOutR }

@[simp] theorem stackBinaryStep_graph_vertices (S : RawBinaryStep) (B : RawBinaryGadget) :
    (stackBinaryStep S B).graph.vertices =
      List.range (B.graph.vertices.length + (S.graph.vertices.length - 2)) := rfl

theorem stackBinaryStep_graph_edges (S : RawBinaryStep) (B : RawBinaryGadget) :
    (stackBinaryStep S B).graph.edges =
      B.graph.edges ++ S.graph.edges.map fun e =>
        ((if e.1 = 0 then B.tipL else if e.1 = 1 then B.tipR
            else B.graph.vertices.length + (e.1 - 2)),
         (if e.2 = 0 then B.tipL else if e.2 = 1 then B.tipR
            else B.graph.vertices.length + (e.2 - 2))) := rfl

theorem stackBinaryStep_cert (S : RawBinaryStep) (B : RawBinaryGadget) :
    (stackBinaryStep S B).cert =
      certSwap
        (certSwap (appendDisjointCert B.graph.edges.length B.cert S.cert)
          B.dartL (2 * B.graph.edges.length + S.dInL))
        B.dartR (2 * B.graph.edges.length + S.dInR) := rfl

@[simp] theorem stackBinaryStep_tipL (S : RawBinaryStep) (B : RawBinaryGadget) :
    (stackBinaryStep S B).tipL = B.graph.vertices.length := rfl

@[simp] theorem stackBinaryStep_tipR (S : RawBinaryStep) (B : RawBinaryGadget) :
    (stackBinaryStep S B).tipR = B.graph.vertices.length + 1 := rfl

@[simp] theorem stackBinaryStep_dartL (S : RawBinaryStep) (B : RawBinaryGadget) :
    (stackBinaryStep S B).dartL = 2 * B.graph.edges.length + S.dOutL := rfl

@[simp] theorem stackBinaryStep_dartR (S : RawBinaryStep) (B : RawBinaryGadget) :
    (stackBinaryStep S B).dartR = 2 * B.graph.edges.length + S.dOutR := rfl

/-- Iterate `stackBinaryStep S` `k` times starting from `B`. -/
@[expose] def iterBinaryStep (S : RawBinaryStep) (B : RawBinaryGadget) (k : ℕ) : RawBinaryGadget :=
  (stackBinaryStep S)^[k] B

@[simp] theorem iterBinaryStep_zero (S : RawBinaryStep) (B : RawBinaryGadget) :
    iterBinaryStep S B 0 = B := rfl

theorem iterBinaryStep_succ (S : RawBinaryStep) (B : RawBinaryGadget) (k : ℕ) :
    iterBinaryStep S B (k + 1) = stackBinaryStep S (iterBinaryStep S B k) :=
  Function.iterate_succ_apply' (stackBinaryStep S) k B

end Papers.arxiv_1001_0464
