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

public import Papers.arxiv_1001_0464.GadgetAlgebra
public import Papers.arxiv_1001_0464.PlanarFaces

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar Unary Gadget Engine and Concrete Unary Gadgets 10–16

Formalizes the planar 3-regular unary gadget construction for `arXiv:1001.0464`:

* `RawUnaryGadget`, `IsValidUnaryGadget`, `unaryInternalSig`, `unaryDanglingSig`: genus-zero
  multigraphs with vertices `0, …, n - 1`, one degree-2 top port `port`, and all other vertices
  of degree 3.
* `RawUnaryStep`, `IsValidUnaryStep`, `unaryStepMat`, `stackUnaryStep`, `iterUnaryStep`:
  polynomial-time planar stacking of a fixed unary recurrence step onto a unary gadget, multiplying
  `unaryDanglingSig` on the left by `unaryStepMat`.
* Concrete planar unary starters (`starterFs`, `starterFM4s`, `starterFM6s`) realizing `F s`,
  `F M₄ s`, and `F M₆ s`, and concrete planar unary steps (`stepU10`–`stepU16`) matching
  `M10`–`M16` in `GadgetAlgebra`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM
open scoped Matrix BigOperators

/-! ### Unary Gadgets and Dangling Signatures -/

/-- A planar unary gadget with a designated degree-2 top port vertex and an incident dart index. -/
@[ext]
structure RawUnaryGadget where
  /-- Underlying multigraph (`vertices = List.range n`). -/
  graph : Graph
  /-- Accepted genus-zero rotation certificate on `graph`. -/
  cert : RotationCertificate
  /-- Top port vertex (degree `2`; all other vertices have degree `3`). -/
  port : ℕ
  /-- Dart index in `0, …, 2 * |E| - 1` incident to `port`. -/
  portDartIdx : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `RawUnaryGadget`. -/
enc_structure encRawUnaryGadget : RawUnaryGadget where
  graph : encGraph,
  cert : encRotationCertificate,
  port : encNat,
  portDartIdx : encNat

@[fun_prop]
theorem RawUnaryGadget.graph_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → RawUnaryGadget} (hf : ComputableInPolyTime f encA encRawUnaryGadget) :
    ComputableInPolyTime (fun x => (f x).graph) encA encGraph :=
  encRawUnaryGadget_graph_polyTime hf

@[fun_prop]
theorem RawUnaryGadget.cert_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → RawUnaryGadget} (hf : ComputableInPolyTime f encA encRawUnaryGadget) :
    ComputableInPolyTime (fun x => (f x).cert) encA encRotationCertificate :=
  encRawUnaryGadget_cert_polyTime hf

@[fun_prop]
theorem RawUnaryGadget.port_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → RawUnaryGadget} (hf : ComputableInPolyTime f encA encRawUnaryGadget) :
    ComputableInPolyTime (fun x => (f x).port) encA encNat :=
  encRawUnaryGadget_port_polyTime hf

@[fun_prop]
theorem RawUnaryGadget.portDartIdx_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : α → RawUnaryGadget} (hf : ComputableInPolyTime f encA encRawUnaryGadget) :
    ComputableInPolyTime (fun x => (f x).portDartIdx) encA encNat :=
  encRawUnaryGadget_portDartIdx_polyTime hf

@[fun_prop]
theorem RawUnaryGadget.mk_polyTime {α : Type} {encA : α ↪ List Bool}
    {f₁ : α → Graph} {f₂ : α → RotationCertificate} {f₃ f₄ : α → ℕ}
    (h₁ : ComputableInPolyTime f₁ encA encGraph)
    (h₂ : ComputableInPolyTime f₂ encA encRotationCertificate)
    (h₃ : ComputableInPolyTime f₃ encA encNat)
    (h₄ : ComputableInPolyTime f₄ encA encNat) :
    ComputableInPolyTime (fun x => RawUnaryGadget.mk (f₁ x) (f₂ x) (f₃ x) (f₄ x)) encA
      encRawUnaryGadget :=
  encRawUnaryGadget_mk_polyTime h₁ h₂ h₃ h₄

/-- Endpoint of dart index `idx` in multigraph `G`. -/
@[expose] def dartIdxVertex (G : Graph) (idx : ℕ) : ℕ :=
  let e := G.edges.getD (idx / 2) (0, 0)
  if idx % 2 = 0 then e.1 else e.2

theorem dartIdxVertex_eq_fst {G : Graph} {idx : ℕ} (h : idx % 2 = 0) :
    dartIdxVertex G idx = (G.edges.getD (idx / 2) (0, 0)).1 := by
  simp [dartIdxVertex, h]

theorem dartIdxVertex_eq_snd {G : Graph} {idx : ℕ} (h : idx % 2 ≠ 0) :
    dartIdxVertex G idx = (G.edges.getD (idx / 2) (0, 0)).2 := by
  simp [dartIdxVertex, h]

theorem dartIdxVertex_eq_ite (G : Graph) (idx : ℕ) :
    dartIdxVertex G idx =
      if idx % 2 = 0 then (G.edges.getD (idx / 2) (0, 0)).1
      else (G.edges.getD (idx / 2) (0, 0)).2 := rfl

theorem dartIdxVertex_eq_dart_vertex {G : Graph} (d : Dart G) :
    dartIdxVertex G d.index = d.vertex := by
  rcases d with ⟨⟨i, hi⟩, b⟩
  cases b
  · simp [dartIdxVertex, Dart.index, Dart.vertex, Graph.edgeEndpoint]
  · have hdiv : (2 * i + 1) / 2 = i := by omega
    simp [dartIdxVertex, Dart.index, Dart.vertex, Graph.edgeEndpoint, hdiv]

/-- Validity of a planar unary gadget: canonical vertex list `0, …, n - 1`, degree `2` at `port`,
degree `3` elsewhere, valid incident dart at `port`, and accepted genus-zero certificate. -/
@[expose] def IsValidUnaryGadget (U : RawUnaryGadget) : Prop :=
  U.graph.vertices = List.range U.graph.vertices.length ∧
    U.port < U.graph.vertices.length ∧
    (∀ e ∈ U.graph.edges, e.1 < U.graph.vertices.length ∧ e.2 < U.graph.vertices.length) ∧
    vertDeg U.graph U.port = 2 ∧
    (∀ v < U.graph.vertices.length, v ≠ U.port → vertDeg U.graph v = 3) ∧
    U.portDartIdx < 2 * U.graph.edges.length ∧
    dartIdxVertex U.graph U.portDartIdx = U.port ∧
    verifyGenusZero U.graph U.cert = true

theorem assignAt_range (G : Graph) (hV : G.vertices = List.range G.vertices.length)
    (σ : Fin G.vertices.length → Bool) {v : ℕ} (hv : v < G.vertices.length) :
    assignAt G σ v = σ ⟨v, hv⟩ := by
  have hget : G.vertices[v] = v := by
    have h1 := List.getElem_range (n := G.vertices.length) (j := v) (by simp [hv])
    have h2 : (List.range G.vertices.length)[v]'(by simp [hv]) = G.vertices[v] := by
      congr 1
      exact hV.symm
    exact h2.symm.trans h1
  have hnod : G.vertices.Nodup := by rw [hV]; exact List.nodup_range
  simpa [hget] using assignAt_getElem G hnod σ ⟨v, hv⟩

/-- Internal unary signature of `U` (before attaching the dangling `[a, 1, b]` edge to `port`),
evaluated at port value `c : Bool`. -/
@[expose] def unaryInternalSig (a b : ℂ) (U : RawUnaryGadget) (c : Bool) : ℂ :=
  ∑ σ : Fin U.graph.vertices.length → Bool,
    if (if h : U.port < U.graph.vertices.length then σ ⟨U.port, h⟩ else false) = c then
      ∏ e : Fin U.graph.edges.length,
        edgeWeight a 1 b (assignAt U.graph σ U.graph.edges[e.val].1)
          (assignAt U.graph σ U.graph.edges[e.val].2)
    else 0

theorem unaryInternalSig_eq_sum (a b : ℂ) (U : RawUnaryGadget) (c : Bool) :
    unaryInternalSig a b U c =
      ∑ σ : Fin U.graph.vertices.length → Bool,
        if (if h : U.port < U.graph.vertices.length then σ ⟨U.port, h⟩ else false) = c then
          ∏ e : Fin U.graph.edges.length,
            edgeWeight a 1 b (assignAt U.graph σ U.graph.edges[e.val].1)
              (assignAt U.graph σ U.graph.edges[e.val].2)
        else 0 := rfl

/-- Dangling unary signature `edgeMat a b *ᵥ ![internal false, internal true]` obtained when a
dangling `[a, 1, b]` edge connects an external vertex to `U.port`. -/
@[expose] def unaryDanglingSig (a b : ℂ) (U : RawUnaryGadget) : Fin 2 → ℂ :=
  edgeMat a b *ᵥ ![unaryInternalSig a b U false, unaryInternalSig a b U true]

theorem unaryDanglingSig_eq_mulVec (a b : ℂ) (U : RawUnaryGadget) :
    unaryDanglingSig a b U =
      edgeMat a b *ᵥ ![unaryInternalSig a b U false, unaryInternalSig a b U true] := rfl

theorem unaryDanglingSig_apply (a b : ℂ) (U : RawUnaryGadget) (hU : IsValidUnaryGadget U)
    (c : Bool) :
    unaryDanglingSig a b U (if c then 1 else 0) =
      ∑ σ : Fin U.graph.vertices.length → Bool,
        edgeWeight a 1 b c (σ ⟨U.port, hU.2.1⟩) *
          ∏ e : Fin U.graph.edges.length,
            edgeWeight a 1 b (assignAt U.graph σ U.graph.edges[e.val].1)
              (assignAt U.graph σ U.graph.edges[e.val].2) := by
  have hsplit : ∀ (w0 w1 : ℂ),
      w0 * unaryInternalSig a b U false + w1 * unaryInternalSig a b U true =
        ∑ σ : Fin U.graph.vertices.length → Bool,
          (if σ ⟨U.port, hU.2.1⟩ then w1 else w0) *
            ∏ e : Fin U.graph.edges.length,
              edgeWeight a 1 b (assignAt U.graph σ U.graph.edges[e.val].1)
                (assignAt U.graph σ U.graph.edges[e.val].2) := by
    intro w0 w1
    unfold unaryInternalSig
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [hU.2.1, ↓reduceDIte]
    cases σ ⟨U.port, hU.2.1⟩ <;> simp
  cases c
  · have h := hsplit a 1
    simp only [unaryDanglingSig, edgeMat_row_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte]
    rw [h]
    refine Finset.sum_congr rfl fun σ _ => by cases σ ⟨U.port, hU.2.1⟩ <;> simp
  · have h := hsplit 1 b
    simp only [unaryDanglingSig, edgeMat_row_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte]
    rw [h]
    refine Finset.sum_congr rfl fun σ _ => by cases σ ⟨U.port, hU.2.1⟩ <;> simp

/-! ### Unary Recurrence Steps and Planar Stacking -/

/-- A fixed planar unary recurrence step with degree-1 bottom stub `0` (edge `0` is `(0, 1)`),
degree-2 top port `outV ≥ 1`, and degree `3` at all other vertices. -/
@[ext]
structure RawUnaryStep where
  /-- Underlying multigraph (`vertices = List.range n`). -/
  graph : Graph
  /-- Accepted genus-zero rotation certificate on `graph`. -/
  cert : RotationCertificate
  /-- Top port vertex (`1 ≤ outV < n`, degree `2`). -/
  outV : ℕ
  /-- Dart index in `0, …, 2 * |E| - 1` incident to `outV`. -/
  outDartIdx : ℕ
  deriving DecidableEq, Repr

/-- Validity of a planar unary recurrence step. -/
@[expose] def IsValidUnaryStep (S : RawUnaryStep) : Prop :=
  S.graph.vertices = List.range S.graph.vertices.length ∧
    2 ≤ S.graph.vertices.length ∧
    1 ≤ S.outV ∧ S.outV < S.graph.vertices.length ∧
    (∀ e ∈ S.graph.edges, e.1 < S.graph.vertices.length ∧ e.2 < S.graph.vertices.length) ∧
    S.graph.edges.head? = some (0, 1) ∧
    (∀ e ∈ S.graph.edges.tail, 0 < e.1 ∧ 0 < e.2) ∧
    vertDeg S.graph 0 = 1 ∧
    vertDeg S.graph S.outV = 2 ∧
    (∀ v < S.graph.vertices.length, v ≠ 0 → v ≠ S.outV → vertDeg S.graph v = 3) ∧
    S.outDartIdx < 2 * S.graph.edges.length ∧
    dartIdxVertex S.graph S.outDartIdx = S.outV ∧
    verifyGenusZero S.graph S.cert = true

/-- `2 × 2` transfer matrix of a unary recurrence step `S` on dangling signatures. -/
@[expose] def unaryStepMat (a b : ℂ) (S : RawUnaryStep) : Matrix (Fin 2) (Fin 2) ℂ :=
  let n := S.graph.vertices.length
  let tail := S.graph.edges.tail
  Matrix.of fun r c =>
    let uTop : Bool := r == 1
    let xIn : Bool := c == 1
    ∑ σ : Fin (n - 1) → Bool,
      if (if h : 0 < n - 1 then σ ⟨0, h⟩ else false) = xIn then
        edgeWeight a 1 b uTop (if h : S.outV - 1 < n - 1 then σ ⟨S.outV - 1, h⟩ else false) *
          ∏ e : Fin tail.length,
            let e1 := tail[e.val].1 - 1
            let e2 := tail[e.val].2 - 1
            edgeWeight a 1 b
              (if h : e1 < n - 1 then σ ⟨e1, h⟩ else false)
              (if h : e2 < n - 1 then σ ⟨e2, h⟩ else false)
      else 0

/-- Stack one copy of unary step `S` onto unary gadget `U`, merging `S`'s stub `0` with `U.port`. -/
@[expose] def stackUnaryStep (S : RawUnaryStep) (U : RawUnaryGadget) : RawUnaryGadget :=
  let nU := U.graph.vertices.length
  let nS := S.graph.vertices.length
  let mU := U.graph.edges.length
  let remap : ℕ → ℕ := fun v => if v = 0 then U.port else nU + (v - 1)
  { graph :=
      ⟨List.range (nU + (nS - 1)),
       U.graph.edges ++ S.graph.edges.map fun e => (remap e.1, remap e.2)⟩
    cert := certSwap (appendDisjointCert mU U.cert S.cert) U.portDartIdx (2 * mU)
    port := nU + (S.outV - 1)
    portDartIdx := 2 * mU + S.outDartIdx }

/-- Iterate `stackUnaryStep S` `k` times starting from `U`. -/
@[expose] def iterUnaryStep (S : RawUnaryStep) (U : RawUnaryGadget) (k : ℕ) : RawUnaryGadget :=
  (stackUnaryStep S)^[k] U

private theorem vertDeg_append_congr (vs1 vs2 : List ℕ) (es1 es2 : List (ℕ × ℕ)) (v : ℕ) :
    vertDeg ⟨vs1, es1 ++ es2⟩ v = vertDeg ⟨vs2, es1⟩ v + vertDeg ⟨vs2, es2⟩ v := by
  rw [vertDeg_append, vertDeg_congr_edges (G₁ := ⟨vs1, es1⟩) (G₂ := ⟨vs2, es1⟩) rfl,
    vertDeg_congr_edges (G₁ := ⟨vs1, es2⟩) (G₂ := ⟨vs2, es2⟩) rfl]

private theorem vertDeg_map_inj (es : List (ℕ × ℕ)) (f : ℕ → ℕ)
    (hinj : ∀ e ∈ es, ∀ u, (f e.1 = f u ↔ e.1 = u) ∧ (f e.2 = f u ↔ e.2 = u))
    (vs1 vs2 : List ℕ) (u : ℕ) :
    vertDeg ⟨vs1, es.map fun e => (f e.1, f e.2)⟩ (f u) = vertDeg ⟨vs2, es⟩ u := by
  induction es with
  | nil => simp
  | cons e es ih =>
      have he := hinj e (List.mem_cons_self ..) u
      have htail := ih (fun e' he' => hinj e' (List.mem_cons_of_mem _ he'))
      rw [List.map_cons, vertDeg_cons, vertDeg_cons]
      simp only [he.1, he.2, htail]

private theorem vertDeg_map_not_mem (es : List (ℕ × ℕ)) (f : ℕ → ℕ) (v : ℕ)
    (hmiss : ∀ e ∈ es, f e.1 ≠ v ∧ f e.2 ≠ v) (vs : List ℕ) :
    vertDeg ⟨vs, es.map fun e => (f e.1, f e.2)⟩ v = 0 := by
  apply vertDeg_eq_zero_of_forall
  intro p hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact hmiss e he

theorem isValidUnaryGadget_stackUnaryStep {S : RawUnaryStep} {U : RawUnaryGadget}
    (hS : IsValidUnaryStep S) (hU : IsValidUnaryGadget U) :
    IsValidUnaryGadget (stackUnaryStep S U) := by
  obtain ⟨hUV, hUport, hUend, hUdegP, hUdegO, hUdart, hUdartV, hUgen⟩ := hU
  obtain ⟨hSV, hSn, hSout1, hSoutLt, hSend, hShead, _, hSdeg0, hSdegO, hSdegRest, hSdart,
    hSdartV, hSgen⟩ := hS
  set nU := U.graph.vertices.length
  set nS := S.graph.vertices.length
  set mU := U.graph.edges.length
  let remap : ℕ → ℕ := fun v => if v = 0 then U.port else nU + (v - 1)
  have hremap_lt : ∀ v < nS, remap v < nU + (nS - 1) := fun v hv => by
    dsimp only [remap]; split_ifs <;> omega
  have hremap_inj : ∀ u < nS, ∀ v < nS, remap u = remap v → u = v := fun u hu v hv heq => by
    dsimp only [remap] at heq
    split_ifs at heq <;> omega
  have hU_decl : ∀ v ∈ U.graph.incidenceVertices, v ∈ U.graph.vertices := by
    rw [endpointsDeclared_iff]
    intro e he
    rw [hUV]
    exact ⟨List.mem_range.mpr (hUend e he).1, List.mem_range.mpr (hUend e he).2⟩
  have hS_decl : ∀ v ∈ S.graph.incidenceVertices, v ∈ S.graph.vertices := by
    rw [endpointsDeclared_iff]
    intro e he
    rw [hSV]
    exact ⟨List.mem_range.mpr (hSend e he).1, List.mem_range.mpr (hSend e he).2⟩
  have hGlen : (stackUnaryStep S U).graph.vertices.length = nU + (nS - 1) := by
    simp [stackUnaryStep, nU, nS]
  have hSedges_ne : S.graph.edges ≠ [] := by
    intro h; rw [h] at hShead; simp at hShead
  have hSe0 : S.graph.edges.getD 0 (0, 0) = (0, 1) := by
    cases h : S.graph.edges with
    | nil => exact (hSedges_ne h).elim
    | cons e es =>
        rw [h] at hShead
        simp only [List.head?_cons, Option.some.injEq] at hShead
        subst hShead; rfl
  refine ⟨by simp [stackUnaryStep],
    by change nU + (S.outV - 1) < (stackUnaryStep S U).graph.vertices.length; rw [hGlen]; omega,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- endpoints < nU + (nS - 1)
    intro e he
    rw [hGlen]
    rcases List.mem_append.mp he with he | he
    · exact ⟨by have := (hUend e he).1; omega, by have := (hUend e he).2; omega⟩
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      exact ⟨hremap_lt _ (hSend e0 he0).1, hremap_lt _ (hSend e0 he0).2⟩
  · -- vertDeg at new port = 2
    change vertDeg ⟨List.range (nU + (nS - 1)), U.graph.edges ++ S.graph.edges.map _⟩
      (nU + (S.outV - 1)) = 2
    rw [vertDeg_append_congr _ U.graph.vertices]
    have hU0 : vertDeg U.graph (nU + (S.outV - 1)) = 0 :=
      vertDeg_eq_zero_of_forall fun e he =>
        ⟨by have := (hUend e he).1; omega, by have := (hUend e he).2; omega⟩
    have hSr : remap S.outV = nU + (S.outV - 1) := by
      dsimp only [remap]; rw [ite_eq_right (by omega)]
    rw [hU0, zero_add]
    change vertDeg ⟨U.graph.vertices, S.graph.edges.map fun e => (remap e.1, remap e.2)⟩
      (nU + (S.outV - 1)) = 2
    rw [← hSr]
    have hdegS := vertDeg_map_inj S.graph.edges remap
      (fun e he u => ⟨⟨fun h => by
          have he1 := (hSend e he).1
          by_cases hu : u < nS
          · exact hremap_inj _ he1 u hu h
          · exfalso; dsimp only [remap] at h; split_ifs at h <;> omega,
        congrArg remap⟩,
        ⟨fun h => by
          have he2 := (hSend e he).2
          by_cases hu : u < nS
          · exact hremap_inj _ he2 u hu h
          · exfalso; dsimp only [remap] at h; split_ifs at h <;> omega,
        congrArg remap⟩⟩)
      U.graph.vertices S.graph.vertices S.outV
    rw [hdegS, hSdegO]
  · -- vertDeg at all other vertices = 3
    intro v hv hne
    rw [hGlen] at hv
    change vertDeg ⟨List.range (nU + (nS - 1)), U.graph.edges ++ S.graph.edges.map _⟩ v = 3
    rw [vertDeg_append_congr _ U.graph.vertices]
    by_cases hvU : v < nU
    · by_cases hvP : v = U.port
      · subst hvP
        have hdegS : vertDeg ⟨U.graph.vertices, S.graph.edges.map fun e => (remap e.1, remap e.2)⟩
            (remap 0) = vertDeg S.graph 0 :=
          vertDeg_map_inj S.graph.edges remap
            (fun e he u => ⟨⟨fun h => by
                dsimp only [remap] at h; split_ifs at h <;> omega,
              congrArg remap⟩,
              ⟨fun h => by
                dsimp only [remap] at h; split_ifs at h <;> omega,
              congrArg remap⟩⟩)
            U.graph.vertices S.graph.vertices 0
        change vertDeg U.graph U.port +
          vertDeg ⟨U.graph.vertices, S.graph.edges.map fun e => (remap e.1, remap e.2)⟩
            (remap 0) = 3
        rw [hUdegP, hdegS, hSdeg0]
      · have hS0 : vertDeg ⟨U.graph.vertices, S.graph.edges.map fun e => (remap e.1, remap e.2)⟩ v =
            0 :=
          vertDeg_map_not_mem S.graph.edges remap v (fun e he => by
            dsimp only [remap]; constructor <;> (split_ifs <;> omega)) _
        rw [hUdegO v hvU hvP, hS0]
    · have hU0 : vertDeg U.graph v = 0 :=
        vertDeg_eq_zero_of_forall fun e he =>
          ⟨by have := (hUend e he).1; omega, by have := (hUend e he).2; omega⟩
      let u : ℕ := v - nU + 1
      have huLt : u < nS := by omega
      have hu0 : u ≠ 0 := by omega
      have huOut : u ≠ S.outV := by
        intro heq; apply hne; change v = nU + (S.outV - 1); omega
      have hru : remap u = v := by dsimp only [remap]; rw [ite_eq_right hu0]; omega
      rw [hU0, zero_add]
      change vertDeg ⟨U.graph.vertices, S.graph.edges.map fun e => (remap e.1, remap e.2)⟩ v = 3
      rw [← hru]
      have hdegS := vertDeg_map_inj S.graph.edges remap
        (fun e he w => ⟨⟨fun h => by
            dsimp only [remap] at h; split_ifs at h <;> omega,
          congrArg remap⟩,
          ⟨fun h => by
            dsimp only [remap] at h; split_ifs at h <;> omega,
          congrArg remap⟩⟩)
        U.graph.vertices S.graph.vertices u
      rw [hdegS, hSdegRest u huLt hu0 huOut]
  · -- portDartIdx < 2 * |E|
    simp [stackUnaryStep]; omega
  · -- dartIdxVertex at new portDartIdx = new port
    unfold dartIdxVertex stackUnaryStep
    dsimp only
    have hdiv : (2 * mU + S.outDartIdx) / 2 = mU + S.outDartIdx / 2 := by omega
    have hmod : (2 * mU + S.outDartIdx) % 2 = S.outDartIdx % 2 := by omega
    have hltS : S.outDartIdx / 2 < S.graph.edges.length := by omega
    rw [hdiv, hmod, List.getD_eq_getElem _ _ (by simp [mU]; omega),
      List.getElem_append_right (by simp [mU]), List.getElem_map]
    have hsub : mU + S.outDartIdx / 2 - U.graph.edges.length = S.outDartIdx / 2 := by omega
    simp only [hsub]
    unfold dartIdxVertex at hSdartV
    rw [List.getD_eq_getElem _ _ hltS] at hSdartV
    by_cases hpar : S.outDartIdx % 2 = 0
    · simp only [hpar, ↓reduceIte] at hSdartV ⊢
      rw [hSdartV, ite_eq_right (by omega)]
    · simp only [hpar, ↓reduceIte] at hSdartV ⊢
      rw [hSdartV, ite_eq_right (by omega)]
  · -- verifyGenusZero
    let Sshift := shiftGraph nU S.graph
    have hSshift_decl : ∀ v ∈ Sshift.incidenceVertices, v ∈ Sshift.vertices :=
      endpoints_declared_relabel S.graph (fun v => nU + v) hS_decl
    have hSshift_gen : verifyGenusZero Sshift S.cert = true :=
      verifyGenusZero_shiftGraph nU hS_decl hSgen
    have hdisj : ∀ v ∈ U.graph.vertices, ∀ w ∈ Sshift.vertices, v ≠ w := by
      intro v hv w hw
      rw [hUV] at hv
      have hv' := List.mem_range.mp hv
      obtain ⟨w0, _, rfl⟩ := List.mem_map.mp hw
      change v ≠ nU + w0
      omega
    let H1 := appendDisjointGraph U.graph Sshift
    let c1 := appendDisjointCert mU U.cert S.cert
    have hH1_decl : ∀ v ∈ H1.incidenceVertices, v ∈ H1.vertices :=
      endpointsDeclared_appendDisjointGraph hU_decl hSshift_decl
    have hH1_gen : verifyGenusZero H1 c1 = true :=
      verifyGenusZero_appendDisjoint hU_decl hSshift_decl hdisj hUgen hSshift_gen
    have hmH1 : H1.edges.length = mU + S.graph.edges.length := by
      simp [H1, Sshift, shiftGraph_edges, mU]
    let dU : Dart H1 := (Dart.indexEquiv H1).symm ⟨U.portDartIdx, by rw [hmH1]; omega⟩
    let dS : Dart H1 := (Dart.indexEquiv H1).symm ⟨2 * mU, by
      have hpos : 0 < S.graph.edges.length := List.length_pos_of_ne_nil hSedges_ne
      rw [hmH1]; omega⟩
    have hdU_idx : dU.index = U.portDartIdx :=
      congrArg Fin.val ((Dart.indexEquiv H1).apply_symm_apply _)
    have hdS_idx : dS.index = 2 * mU :=
      congrArg Fin.val ((Dart.indexEquiv H1).apply_symm_apply _)
    have hdU_v : dU.vertex = U.port := by
      rw [← dartIdxVertex_eq_dart_vertex dU, hdU_idx]
      unfold dartIdxVertex at hUdartV ⊢
      have hlt : U.portDartIdx / 2 < U.graph.edges.length := by omega
      have hge : H1.edges[U.portDartIdx / 2]'(by rw [hmH1]; omega) =
          U.graph.edges[U.portDartIdx / 2] :=
        List.getElem_append_left hlt
      rw [List.getD_eq_getElem _ _ (by rw [hmH1]; omega), hge, ← List.getD_eq_getElem _ _ hlt]
      exact hUdartV
    have hdS_v : dS.vertex = nU := by
      rw [← dartIdxVertex_eq_dart_vertex dS, hdS_idx]
      unfold dartIdxVertex
      have hpos : 0 < S.graph.edges.length := List.length_pos_of_ne_nil hSedges_ne
      have hdiv : 2 * mU / 2 = mU := by omega
      have hmod : 2 * mU % 2 = 0 := by omega
      have hSshPos : 0 < Sshift.edges.length := by simpa [Sshift, shiftGraph_edges] using hpos
      have hmH1' : (U.graph.edges ++ Sshift.edges).length = mU + S.graph.edges.length := hmH1
      have hge : H1.edges[mU]'(by rw [hmH1]; omega) = Sshift.edges[0]'hSshPos := by
        change (U.graph.edges ++ Sshift.edges)[mU]'(by rw [hmH1']; omega) = _
        rw [List.getElem_append_right (le_of_eq rfl)]
        simp
      rw [hdiv, hmod, ite_eq_left rfl, List.getD_eq_getElem _ _ (by rw [hmH1]; omega), hge]
      simp only [Sshift, shiftGraph_edges, List.getElem_map]
      have h0 : S.graph.edges[0] = (0, 1) := by
        rw [← List.getD_eq_getElem _ (0, 0) hpos]; exact hSe0
      simp [h0]
    have hne : dU.vertex ≠ dS.vertex := by rw [hdU_v, hdS_v]; omega
    have hnc : ¬ SameComponent H1 dU.vertex dS.vertex := by
      rw [hdU_v, hdS_v]
      refine not_sameComponent_appendDisjoint hU_decl hSshift_decl hdisj
        (by rw [hUV]; exact List.mem_range.mpr hUport) ?_
      simp only [Sshift, shiftGraph_vertices, List.mem_map]
      refine ⟨0, ?_, by omega⟩
      rw [hSV]; exact List.mem_range.mpr (by omega)
    have hMerge_gen : verifyGenusZero (mergeGraph dU dS) (certSwap c1 U.portDartIdx (2 * mU)) =
        true := by
      rw [← hdU_idx, ← hdS_idx]
      exact verifyGenusZero_mergeVertices hH1_decl hH1_gen dU dS hne hnc
    have hMerge_decl : ∀ v ∈ (mergeGraph dU dS).incidenceVertices,
        v ∈ (mergeGraph dU dS).vertices :=
      endpoints_declared_relabel H1 _ hH1_decl
    let cleanVerts : List ℕ := List.range nU ++ (List.range (nS - 1)).map fun i => nU + 1 + i
    let Hclean : Graph := ⟨cleanVerts, (mergeGraph dU dS).edges⟩
    have hHclean_decl : ∀ v ∈ Hclean.incidenceVertices, v ∈ Hclean.vertices := by
      rw [endpointsDeclared_iff]
      intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      have hupd : ∀ w, w ∈ H1.vertices →
          Function.update id dS.vertex dU.vertex w ∈ cleanVerts := by
        intro w hw
        rw [hdU_v, hdS_v]
        rcases List.mem_append.mp hw with hw | hw
        · rw [hUV] at hw; have hw' := List.mem_range.mp hw
          rw [Function.update_of_ne (by omega)]
          exact List.mem_append_left _ (List.mem_range.mpr hw')
        · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
          rw [hSV] at hw0; have hw0' := List.mem_range.mp hw0
          by_cases hwz : w0 = 0
          · subst hwz; simp only [Nat.add_zero, Function.update_self]
            exact List.mem_append_left _ (List.mem_range.mpr hUport)
          · rw [Function.update_of_ne (by omega)]
            refine List.mem_append_right _ (List.mem_map.mpr ⟨w0 - 1, List.mem_range.mpr (by omega),
              by simp only [id_eq]; omega⟩)
      have he0' := (endpointsDeclared_iff H1).mp hH1_decl e0 he0
      exact ⟨hupd e0.1 he0'.1, hupd e0.2 he0'.2⟩
    have hHclean_gen : verifyGenusZero Hclean (certSwap c1 U.portDartIdx (2 * mU)) = true :=
      verifyGenusZero_of_edges_eq (G := mergeGraph dU dS) (H := Hclean) rfl
        hMerge_decl hHclean_decl hMerge_gen
    let down : ℕ → ℕ := fun v => if nU < v then v - 1 else v
    have hdown_inj : Set.InjOn down {v | v ∈ Hclean.vertices} := by
      intro x hx y hy hxy
      simp only [Set.mem_ofPred_eq, Hclean, cleanVerts, List.mem_append, List.mem_range,
        List.mem_map] at hx hy
      dsimp only [down] at hxy
      rcases hx with hx | ⟨i, _, rfl⟩ <;> rcases hy with hy | ⟨j, _, rfl⟩ <;>
        split_ifs at hxy <;> omega
    have hRel_gen := verifyGenusZero_relabel_of_injOn down hHclean_decl hdown_inj hHclean_gen
    have hRel_decl := endpoints_declared_relabel Hclean down hHclean_decl
    have hEdgesEq : (Hclean.relabel down).edges = (stackUnaryStep S U).graph.edges := by
      change ((H1.edges.map fun e => (Function.update id dS.vertex dU.vertex e.1,
          Function.update id dS.vertex dU.vertex e.2)).map fun e => (down e.1, down e.2)) = _
      rw [hdS_v, hdU_v]
      simp only [H1, appendDisjointGraph_edges, Sshift, shiftGraph_edges, List.map_append,
        List.map_map, Function.comp_def, stackUnaryStep]
      congr 1
      · conv_rhs => rw [← List.map_id U.graph.edges]
        refine List.map_congr_left fun e he => ?_
        have h1 := (hUend e he).1; have h2 := (hUend e he).2
        refine Prod.ext ?_ ?_ <;> dsimp only [down] <;>
          rw [Function.update_of_ne (by omega)] <;>
          simp [show ¬ nU < e.1 by omega, show ¬ nU < e.2 by omega]
      · refine List.map_congr_left fun e _ => ?_
        refine Prod.ext ?_ ?_
        · dsimp only [down]
          by_cases h0 : e.1 = 0
          · rw [h0]; simp [show ¬ nU < U.port by omega]
          · rw [Function.update_of_ne (by omega)]
            simp only [id_eq, show nU < nU + e.1 by omega, ↓reduceIte, h0]
            omega
        · dsimp only [down]
          by_cases h0 : e.2 = 0
          · rw [h0]; simp [show ¬ nU < U.port by omega]
          · rw [Function.update_of_ne (by omega)]
            simp only [id_eq, show nU < nU + e.2 by omega, ↓reduceIte, h0]
            omega
    have hFin_decl : ∀ v ∈ (stackUnaryStep S U).graph.incidenceVertices,
        v ∈ (stackUnaryStep S U).graph.vertices := by
      rw [endpointsDeclared_iff]
      intro e he
      simp only [stackUnaryStep, List.mem_range]
      rcases List.mem_append.mp he with he | he
      · exact ⟨by have := (hUend e he).1; omega, by have := (hUend e he).2; omega⟩
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        exact ⟨hremap_lt _ (hSend e0 he0).1, hremap_lt _ (hSend e0 he0).2⟩
    exact verifyGenusZero_of_edges_eq hEdgesEq hRel_decl hFin_decl hRel_gen

theorem isValidUnaryGadget_iterUnaryStep {S : RawUnaryStep} {U : RawUnaryGadget}
    (hS : IsValidUnaryStep S) (hU : IsValidUnaryGadget U) (k : ℕ) :
    IsValidUnaryGadget (iterUnaryStep S U k) := by
  induction k with
  | zero => exact hU
  | succ k ih =>
      rw [iterUnaryStep, Function.iterate_succ_apply']
      exact isValidUnaryGadget_stackUnaryStep hS ih

/-! ### Exact Matrix Multiplication Law for `stackUnaryStep` -/

theorem unaryDanglingSig_stackUnaryStep (a b : ℂ) {S : RawUnaryStep} {U : RawUnaryGadget}
    (hS : IsValidUnaryStep S) (hU : IsValidUnaryGadget U) :
    unaryDanglingSig a b (stackUnaryStep S U) = unaryStepMat a b S *ᵥ unaryDanglingSig a b U := by
  have hSU := isValidUnaryGadget_stackUnaryStep hS hU
  obtain ⟨hUV, hUport, hUend, _, _, _, _, _⟩ := hU
  obtain ⟨hSV, hSn, hSout1, hSoutLt, hSend, hShead, hStail, _, _, _, _, _, _⟩ := hS
  set nU := U.graph.vertices.length
  set nS := S.graph.vertices.length
  set G' := (stackUnaryStep S U).graph
  have hG'V : G'.vertices = List.range (nU + (nS - 1)) := rfl
  have hG'len : G'.vertices.length = nU + (nS - 1) := by simp [G', stackUnaryStep, nU, nS]
  let splitV : (Fin nU → Bool) × (Fin (nS - 1) → Bool) ≃ (Fin G'.vertices.length → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin nU) (Fin (nS - 1)) Bool).symm.trans
      (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr hG'len.symm)) (Equiv.refl Bool))
  have hsplit_left : ∀ (σU : Fin nU → Bool) (σS : Fin (nS - 1) → Bool) (i : ℕ) (hi : i < nU),
      assignAt G' (splitV (σU, σS)) i = σU ⟨i, hi⟩ := by
    intro σU σS i hi
    have hi' : i < G'.vertices.length := by rw [hG'len]; omega
    rw [assignAt_range G' hSU.1 _ hi']
    simp [splitV, finSumFinEquiv, Fin.addCases, hi]
  have hsplit_right : ∀ (σU : Fin nU → Bool) (σS : Fin (nS - 1) → Bool) (j : ℕ) (hj : j < nS - 1),
      assignAt G' (splitV (σU, σS)) (nU + j) = σS ⟨j, hj⟩ := by
    intro σU σS j hj
    have hj' : nU + j < G'.vertices.length := by rw [hG'len]; omega
    rw [assignAt_range G' hSU.1 _ hj']
    change (Sum.elim σU σS) (finSumFinEquiv.symm ⟨nU + j, by omega⟩) = σS ⟨j, hj⟩
    have hnat : (⟨nU + j, by omega⟩ : Fin (nU + (nS - 1))) = Fin.natAdd nU ⟨j, hj⟩ :=
      Fin.ext rfl
    rw [hnat, finSumFinEquiv_symm_apply_natAdd]
    rfl
  have hSedges : S.graph.edges = (0, 1) :: S.graph.edges.tail := by
    cases h : S.graph.edges with
    | nil => rw [h] at hShead; simp at hShead
    | cons e es =>
        rw [h] at hShead
        simp only [List.head?_cons, Option.some.injEq] at hShead
        subst hShead; rfl
  let tail := S.graph.edges.tail
  have htail_eq : S.graph.edges.tail = tail := rfl
  let remap : ℕ → ℕ := fun v => if v = 0 then U.port else nU + (v - 1)
  have hG'edges : G'.edges =
      U.graph.edges ++ (U.port, nU) :: (tail.map fun e => (remap e.1, remap e.2)) := by
    change U.graph.edges ++ S.graph.edges.map (fun e => (remap e.1, remap e.2)) = _
    conv_lhs => rw [hSedges]
    rw [List.map_cons]
    simp [remap, tail]
  have hprod_split : ∀ (σU : Fin nU → Bool) (σS : Fin (nS - 1) → Bool),
      (∏ e : Fin G'.edges.length,
        edgeWeight a 1 b (assignAt G' (splitV (σU, σS)) G'.edges[e.val].1)
          (assignAt G' (splitV (σU, σS)) G'.edges[e.val].2)) =
      (edgeWeight a 1 b (σS ⟨0, by omega⟩) (σU ⟨U.port, hUport⟩) *
        ∏ e : Fin U.graph.edges.length,
          edgeWeight a 1 b (assignAt U.graph σU U.graph.edges[e.val].1)
            (assignAt U.graph σU U.graph.edges[e.val].2)) *
      (∏ e : Fin tail.length,
        edgeWeight a 1 b
          (if h : tail[e.val].1 - 1 < nS - 1 then σS ⟨tail[e.val].1 - 1, h⟩ else false)
          (if h : tail[e.val].2 - 1 < nS - 1 then σS ⟨tail[e.val].2 - 1, h⟩ else false)) := by
    intro σU σS
    have hprodList : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℂ),
        (∏ e : Fin l.length, f l[e.val]) = (l.map f).prod := fun l f => by
      rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp
    rw [hprodList G'.edges (fun e => edgeWeight a 1 b (assignAt G' (splitV (σU, σS)) e.1)
          (assignAt G' (splitV (σU, σS)) e.2)),
      hprodList U.graph.edges (fun e => edgeWeight a 1 b (assignAt U.graph σU e.1)
          (assignAt U.graph σU e.2)),
      hprodList tail (fun e => edgeWeight a 1 b
          (if h : e.1 - 1 < nS - 1 then σS ⟨e.1 - 1, h⟩ else false)
          (if h : e.2 - 1 < nS - 1 then σS ⟨e.2 - 1, h⟩ else false)),
      hG'edges, List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.map_map]
    have hUeq : (U.graph.edges.map fun e =>
        edgeWeight a 1 b (assignAt G' (splitV (σU, σS)) e.1)
          (assignAt G' (splitV (σU, σS)) e.2)) =
        U.graph.edges.map fun e =>
          edgeWeight a 1 b (assignAt U.graph σU e.1) (assignAt U.graph σU e.2) := by
      refine List.map_congr_left fun e he => ?_
      have h1 := (hUend e he).1; have h2 := (hUend e he).2
      rw [hsplit_left σU σS e.1 h1, hsplit_left σU σS e.2 h2,
        assignAt_range U.graph hUV σU h1, assignAt_range U.graph hUV σU h2]
    have hMid : edgeWeight a 1 b (assignAt G' (splitV (σU, σS)) U.port)
        (assignAt G' (splitV (σU, σS)) nU) =
        edgeWeight a 1 b (σS ⟨0, by omega⟩) (σU ⟨U.port, hUport⟩) := by
      rw [hsplit_left σU σS U.port hUport,
        show assignAt G' (splitV (σU, σS)) nU = σS ⟨0, by omega⟩ from by
          simpa using hsplit_right σU σS 0 (by omega),
        edgeWeight_comm]
    have hTeq : (tail.map ((fun x : ℕ × ℕ => edgeWeight a 1 b (assignAt G' (splitV (σU, σS)) x.1)
          (assignAt G' (splitV (σU, σS)) x.2)) ∘ fun e : ℕ × ℕ => (remap e.1, remap e.2))) =
        tail.map fun e =>
          edgeWeight a 1 b
            (if h : e.1 - 1 < nS - 1 then σS ⟨e.1 - 1, h⟩ else false)
            (if h : e.2 - 1 < nS - 1 then σS ⟨e.2 - 1, h⟩ else false) := by
      refine List.map_congr_left fun e he => ?_
      have hmem : e ∈ S.graph.edges := by rw [hSedges]; exact List.mem_cons_of_mem _ he
      have hpos : 0 < e.1 ∧ 0 < e.2 := hStail e (by rw [htail_eq]; exact he)
      have hlt := hSend e hmem
      have h1 : e.1 - 1 < nS - 1 := by omega
      have h2 : e.2 - 1 < nS - 1 := by omega
      simp only [Function.comp_apply, remap, show e.1 ≠ 0 by omega, show e.2 ≠ 0 by omega,
        ↓reduceIte, h1, h2, ↓reduceDIte]
      rw [hsplit_right σU σS (e.1 - 1) h1, hsplit_right σU σS (e.2 - 1) h2]
    rw [hUeq, hMid, hTeq]
    ring
  ext r
  have hr : r = if (r == 1) then 1 else 0 := by fin_cases r <;> decide
  rw [hr, unaryDanglingSig_apply a b (stackUnaryStep S U) hSU (r == 1)]
  rw [← Equiv.sum_comp splitV, Fintype.sum_prod_type_right]
  have hport_val : ∀ σU σS,
      splitV (σU, σS) ⟨(stackUnaryStep S U).port, hSU.2.1⟩ = σS ⟨S.outV - 1, by omega⟩ := by
    intro σU σS
    have h1 := hsplit_right σU σS (S.outV - 1) (by omega)
    rw [assignAt_range G' hSU.1 _ (by rw [hG'len]; omega)] at h1
    exact h1
  change (∑ σS : Fin (nS - 1) → Bool, ∑ σU : Fin nU → Bool,
    edgeWeight a 1 b (r == 1) (splitV (σU, σS) ⟨(stackUnaryStep S U).port, hSU.2.1⟩) *
      ∏ e : Fin G'.edges.length,
        edgeWeight a 1 b (assignAt G' (splitV (σU, σS)) G'.edges[e.val].1)
          (assignAt G' (splitV (σU, σS)) G'.edges[e.val].2)) = _
  simp_rw [hport_val, hprod_split]
  have hsum_inner : ∀ σS : Fin (nS - 1) → Bool,
      (∑ σU : Fin nU → Bool,
        edgeWeight a 1 b (r == 1) (σS ⟨S.outV - 1, by omega⟩) *
          ((edgeWeight a 1 b (σS ⟨0, by omega⟩) (σU ⟨U.port, hUport⟩) *
            ∏ e : Fin U.graph.edges.length,
              edgeWeight a 1 b (assignAt U.graph σU U.graph.edges[e.val].1)
                (assignAt U.graph σU U.graph.edges[e.val].2)) *
          ∏ e : Fin tail.length,
            edgeWeight a 1 b
              (if h : tail[e.val].1 - 1 < nS - 1 then σS ⟨tail[e.val].1 - 1, h⟩ else false)
              (if h : tail[e.val].2 - 1 < nS - 1 then σS ⟨tail[e.val].2 - 1, h⟩ else false))) =
      edgeWeight a 1 b (r == 1) (σS ⟨S.outV - 1, by omega⟩) *
        (∏ e : Fin tail.length,
          edgeWeight a 1 b
            (if h : tail[e.val].1 - 1 < nS - 1 then σS ⟨tail[e.val].1 - 1, h⟩ else false)
            (if h : tail[e.val].2 - 1 < nS - 1 then σS ⟨tail[e.val].2 - 1, h⟩ else false)) *
        unaryDanglingSig a b U (if σS ⟨0, by omega⟩ then 1 else 0) := by
    intro σS
    rw [unaryDanglingSig_apply a b U ⟨hUV, hUport, hUend, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›⟩
      (σS ⟨0, by omega⟩), Finset.mul_sum]
    refine Finset.sum_congr rfl fun σU _ => by ring
  simp_rw [hsum_inner]
  rw [← hr]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, unaryStepMat, Matrix.of_apply,
    htail_eq, show ((0 : Fin 2) == 1) = false by decide,
    show ((1 : Fin 2) == 1) = true by decide]
  simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σS _ => ?_
  have h0lt : 0 < nS - 1 := by omega
  have houtlt : S.outV - 1 < nS - 1 := by omega
  simp only [nS, h0lt, houtlt, ↓reduceDIte]
  cases σS ⟨0, h0lt⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]; rfl
  · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, zero_add]; rfl

theorem unaryDanglingSig_iterUnaryStep (a b : ℂ) {S : RawUnaryStep} {U : RawUnaryGadget}
    (hS : IsValidUnaryStep S) (hU : IsValidUnaryGadget U) (k : ℕ) :
    unaryDanglingSig a b (iterUnaryStep S U k) =
      (unaryStepMat a b S) ^ k *ᵥ unaryDanglingSig a b U := by
  induction k with
  | zero => simp [iterUnaryStep]
  | succ k ih =>
      rw [iterUnaryStep, Function.iterate_succ_apply']
      change unaryDanglingSig a b (stackUnaryStep S (iterUnaryStep S U k)) = _
      rw [unaryDanglingSig_stackUnaryStep a b hS (isValidUnaryGadget_iterUnaryStep hS hU k),
        ih, pow_succ', Matrix.mulVec_mulVec]

/-! ### Polynomial-Time Compilation of `iterUnaryStep` -/

theorem computableInPolyTime_stackUnaryStep (S : RawUnaryStep) :
    ComputableInPolyTime (stackUnaryStep S) encRawUnaryGadget encRawUnaryGadget := by
  have hG : ComputableInPolyTime (fun U : RawUnaryGadget => U.graph) encRawUnaryGadget encGraph :=
    by fun_prop
  have hC : ComputableInPolyTime (fun U : RawUnaryGadget => U.cert)
      encRawUnaryGadget encRotationCertificate := by fun_prop
  have hP : ComputableInPolyTime (fun U : RawUnaryGadget => U.port) encRawUnaryGadget encNat := by
    fun_prop
  have hD : ComputableInPolyTime (fun U : RawUnaryGadget => U.portDartIdx)
      encRawUnaryGadget encNat := by fun_prop
  have hVs := encGraph_vertices_polyTime hG
  have hEs := encGraph_edges_polyTime hG
  have hNUu : ComputableInPolyTime (fun U : RawUnaryGadget => U.graph.vertices.length)
      encRawUnaryGadget encUnary := (ComputableInPolyTime.length encNat).comp hVs
  have hNUb : ComputableInPolyTime (fun U : RawUnaryGadget => U.graph.vertices.length)
      encRawUnaryGadget encNat := ComputableInPolyTime.unary_to_binary.comp hNUu
  have hMUb : ComputableInPolyTime (fun U : RawUnaryGadget => U.graph.edges.length)
      encRawUnaryGadget encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (encPair encNat encNat)).comp hEs)
  have hNewVs : ComputableInPolyTime
      (fun U : RawUnaryGadget =>
        List.range (U.graph.vertices.length + (S.graph.vertices.length - 1)))
      encRawUnaryGadget (encList encNat) := by
    have h1 := (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add.comp
          (hNUu.prod (ComputableInPolyTime.const (S.graph.vertices.length - 1)))))
    convert h1 using 1
    funext U
    simp
  have hRemapVert : ∀ v : ℕ, ComputableInPolyTime
      (fun U : RawUnaryGadget => if v = 0 then U.port else U.graph.vertices.length + (v - 1))
      encRawUnaryGadget encNat := fun v => by
    by_cases hv : v = 0
    · simpa [hv] using hP
    · convert ComputableInPolyTime.binary_add.comp
        (hNUb.prod (ComputableInPolyTime.const (v - 1))) using 1
      funext U; simp [hv]
  have hSEdges : ComputableInPolyTime
      (fun U : RawUnaryGadget => S.graph.edges.map fun e =>
        ((if e.1 = 0 then U.port else U.graph.vertices.length + (e.1 - 1)),
         (if e.2 = 0 then U.port else U.graph.vertices.length + (e.2 - 1))))
      encRawUnaryGadget (encList (encPair encNat encNat)) := by
    induction S.graph.edges with
    | nil => exact ComputableInPolyTime.const []
    | cons e es ih =>
        exact ComputableInPolyTime.cons' ((hRemapVert e.1).prod (hRemapVert e.2)) ih
  have hNewG := encGraph_mk_polyTime hNewVs (ComputableInPolyTime.listAppend' hEs hSEdges)
  have hAppC : ComputableInPolyTime
      (fun U : RawUnaryGadget => appendDisjointCert U.graph.edges.length U.cert S.cert)
      encRawUnaryGadget encRotationCertificate :=
    computableInPolyTime_appendDisjointCert.comp
      (hMUb.prod (hC.prod (ComputableInPolyTime.const S.cert)))
  have h2mU : ComputableInPolyTime (fun U : RawUnaryGadget => 2 * U.graph.edges.length)
      encRawUnaryGadget encNat :=
    ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hMUb)
  have hNewC := computableInPolyTime_certSwap.comp (hAppC.prod (hD.prod h2mU))
  have hNewP := ComputableInPolyTime.binary_add.comp
    (hNUb.prod (ComputableInPolyTime.const (S.outV - 1)))
  have hNewD := ComputableInPolyTime.binary_add.comp
    (h2mU.prod (ComputableInPolyTime.const S.outDartIdx))
  exact encRawUnaryGadget_mk_polyTime hNewG hNewC hNewP hNewD

private theorem length_encNat_le_add_two' (n : ℕ) : (encNat n).length ≤ n + 2 := by
  change n.bits.length ≤ n + 2
  rw [Nat.size_eq_bits_len]
  exact (Nat.size_le_self n).trans (by omega)

private theorem length_encList_nat_bound (l : List ℕ) (M : ℕ) (hM : ∀ x ∈ l, x ≤ M) :
    (encList encNat l).length ≤ l.length * (2 * (M + 2) + 1) + 1 := by
  rw [length_encList]
  have h1 : ∀ y ∈ l.map (fun x => 2 * (encNat x).length + 1), y ≤ 2 * (M + 2) + 1 := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have := length_encNat_le_add_two' x; have := hM x hx; omega
  have h2 := List.sum_le_length_nsmul _ _ h1
  simp only [List.length_map, smul_eq_mul] at h2
  omega

private theorem length_encList_edge_bound (l : List (ℕ × ℕ)) (M : ℕ)
    (hM : ∀ e ∈ l, e.1 ≤ M ∧ e.2 ≤ M) :
    (encList (encPair encNat encNat) l).length ≤ l.length * (6 * (M + 2) + 5) + 1 := by
  rw [length_encList]
  have h1 : ∀ y ∈ l.map (fun e => 2 * (encPair encNat encNat e).length + 1),
      y ≤ 6 * (M + 2) + 5 := by
    intro y hy; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    have h1 := length_encNat_le_add_two' e.1
    have h2 := length_encNat_le_add_two' e.2
    have hm := hM e he
    simp only [length_encPair]; omega
  have h2 := List.sum_le_length_nsmul _ _ h1
  simp only [List.length_map, smul_eq_mul] at h2
  omega

theorem computableInPolyTime_iterUnaryStep {S : RawUnaryStep} {U : RawUnaryGadget}
    (hS : IsValidUnaryStep S) (hU : IsValidUnaryGadget U) :
    ComputableInPolyTime (iterUnaryStep S U) encUnary encRawUnaryGadget := by
  let n0 := U.graph.vertices.length
  let m0 := U.graph.edges.length
  let nS := S.graph.vertices.length
  let mS := S.graph.edges.length
  have hstep_sizes : ∀ i,
      let Ui := iterUnaryStep S U i
      Ui.graph.vertices.length = n0 + i * (nS - 1) ∧
        Ui.graph.edges.length = m0 + i * mS ∧
        Ui.cert.successor.length = 2 * (m0 + i * mS) ∧
        (∀ x ∈ Ui.cert.successor, x < 2 * (m0 + i * mS)) := by
    intro i
    induction i with
    | zero =>
        obtain ⟨hrot, _⟩ := (verifyGenusZero_eq_true_iff _ _).mp hU.2.2.2.2.2.2.2
        have hlen := length_of_verifyRotation hrot
        refine ⟨by simp [iterUnaryStep, n0], by simp [iterUnaryStep, m0],
          by simp [iterUnaryStep, m0, hlen], fun x hx => ?_⟩
        change x ∈ U.cert.successor at hx
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
        have hidx' : idx < 2 * U.graph.edges.length := by rw [← hlen]; exact hidx
        let d := (Dart.indexEquiv U.graph).symm ⟨idx, hidx'⟩
        have hd : d.index = idx := congrArg Fin.val ((Dart.indexEquiv U.graph).apply_symm_apply _)
        have hget : U.cert.successor[idx] = ((decode U.graph U.cert hrot).rotate d).index := by
          rw [← List.getD_eq_getElem _ 0 hidx, ← hd, ← index_decode_rotate hrot]
        rw [hget]
        simpa [m0] using dart_index_lt ((decode U.graph U.cert hrot).rotate d)
    | succ i ih =>
        have hval := isValidUnaryGadget_iterUnaryStep hS hU (i + 1)
        obtain ⟨hrot, _⟩ := (verifyGenusZero_eq_true_iff _ _).mp hval.2.2.2.2.2.2.2
        have hlen := length_of_verifyRotation hrot
        have hVlen : (iterUnaryStep S U (i + 1)).graph.vertices.length =
            n0 + (i + 1) * (nS - 1) := by
          rw [iterUnaryStep, Function.iterate_succ_apply']
          change (List.range ((iterUnaryStep S U i).graph.vertices.length + (nS - 1))).length = _
          rw [List.length_range, ih.1]; ring
        have hElen : (iterUnaryStep S U (i + 1)).graph.edges.length = m0 + (i + 1) * mS := by
          rw [iterUnaryStep, Function.iterate_succ_apply']
          change ((iterUnaryStep S U i).graph.edges ++ S.graph.edges.map _).length = _
          rw [List.length_append, List.length_map, ih.2.1]; ring
        refine ⟨hVlen, hElen, by rw [hlen, hElen], fun x hx => ?_⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
        have hidx' : idx < 2 * (iterUnaryStep S U (i + 1)).graph.edges.length := by
          rw [← hlen]; exact hidx
        let d := (Dart.indexEquiv _).symm ⟨idx, hidx'⟩
        have hd : d.index = idx := congrArg Fin.val ((Dart.indexEquiv _).apply_symm_apply _)
        have hget : (iterUnaryStep S U (i + 1)).cert.successor[idx] =
            ((decode _ _ hrot).rotate d).index := by
          rw [← List.getD_eq_getElem _ 0 hidx, ← hd, ← index_decode_rotate hrot]
        rw [hget, ← hElen]
        exact dart_index_lt ((decode _ _ hrot).rotate d)
  let B : ℕ → ℕ := fun k =>
    let Vm := n0 + k * nS + 2
    let Em := 2 * (m0 + k * mS) + 2
    400 + 200 * Vm * Vm + 200 * Em * Em
  have hBpoly : PolyBounded (fun k => (encUnary k).length) B := by
    have hpoly : PolynomiallyBounded B := by
      dsimp only [B]
      fun_prop
    have h := PolyBounded.of_polynomiallyBounded (fun k : ℕ => (encUnary k).length) hpoly
    simpa only [encUnary_apply, List.length_replicate] using h
  refine ComputableInPolyTime.iterate ComputableInPolyTime.id'
    (ComputableInPolyTime.const U) (computableInPolyTime_stackUnaryStep S) hBpoly ?_
  intro k i hi
  have hval := isValidUnaryGadget_iterUnaryStep hS hU i
  obtain ⟨hVlen, hElen, hClen, hCmem⟩ := hstep_sizes i
  set Ui := iterUnaryStep S U i
  let Vm := n0 + k * nS + 2
  let Em := 2 * (m0 + k * mS) + 2
  have hVle : Ui.graph.vertices.length ≤ n0 + k * nS := by
    have : i * (nS - 1) ≤ k * nS := Nat.mul_le_mul hi (Nat.sub_le _ _)
    omega
  have hEle : Ui.graph.edges.length ≤ m0 + k * mS := by
    have : i * mS ≤ k * mS := Nat.mul_le_mul_right mS hi
    omega
  have h1 : (encList encNat Ui.graph.vertices).length ≤ Vm * (2 * Vm + 1) + 1 := by
    have h := length_encList_nat_bound Ui.graph.vertices (n0 + k * nS) (fun v hv => by
      rw [hval.1] at hv; have := List.mem_range.mp hv; omega)
    have hmul := Nat.mul_le_mul (show Ui.graph.vertices.length ≤ Vm by omega)
      (show 2 * (n0 + k * nS + 2) + 1 ≤ 2 * Vm + 1 by omega)
    exact h.trans (Nat.add_le_add_right hmul 1)
  have h2 : (encList (encPair encNat encNat) Ui.graph.edges).length ≤ Em * (6 * Vm + 5) + 1 := by
    have h := length_encList_edge_bound Ui.graph.edges (n0 + k * nS) (fun e he => by
      have := hval.2.2.1 e he; omega)
    have hmul := Nat.mul_le_mul (show Ui.graph.edges.length ≤ Em by omega)
      (show 6 * (n0 + k * nS + 2) + 5 ≤ 6 * Vm + 5 by omega)
    exact h.trans (Nat.add_le_add_right hmul 1)
  have h3 : (encList encNat Ui.cert.successor).length ≤ Em * (2 * Em + 1) + 1 := by
    have h := length_encList_nat_bound Ui.cert.successor (2 * (m0 + k * mS)) (fun x hx => by
      have := hCmem x hx; omega)
    have hmul := Nat.mul_le_mul (show Ui.cert.successor.length ≤ Em by omega)
      (show 2 * (2 * (m0 + k * mS) + 2) + 1 ≤ 2 * Em + 1 by omega)
    exact h.trans (Nat.add_le_add_right hmul 1)
  have h4 : (encNat Ui.port).length ≤ Vm :=
    (length_encNat_le_add_two' Ui.port).trans (by have := hval.2.1; omega)
  have h5 : (encNat Ui.portDartIdx).length ≤ Em :=
    (length_encNat_le_add_two' Ui.portDartIdx).trans (by have := hval.2.2.2.2.2.1; omega)
  have hG : (encGraph Ui.graph).length ≤
      2 * (Vm * (2 * Vm + 1) + 1) + (Em * (6 * Vm + 5) + 1) + 2 := by
    rw [encGraph_apply]
    simp only [encGraphFields, length_encPair]
    omega
  have hC : (encRotationCertificate Ui.cert).length ≤ Em * (2 * Em + 1) + 1 := by
    rw [encRotationCertificate_apply]
    exact h3
  have hTot : (encRawUnaryGadget Ui).length ≤
      8 * (encGraph Ui.graph).length + 4 * (encRotationCertificate Ui.cert).length +
        2 * (encNat Ui.port).length + (encNat Ui.portDartIdx).length + 10 := by
    rw [encRawUnaryGadget_apply]
    simp only [encRawUnaryGadgetFields, length_encPair]
    omega
  have hcross : Em * Vm ≤ Vm * Vm + Em * Em := by
    rcases le_total Vm Em with h | h
    · exact (Nat.mul_le_mul_left Em h).trans (Nat.le_add_left _ _)
    · exact (Nat.mul_le_mul_right Vm h).trans (Nat.le_add_right _ _)
  have hVm1 : Vm ≤ Vm * Vm := Nat.le_mul_self Vm
  have hEm1 : Em ≤ Em * Em := Nat.le_mul_self Em
  change (encRawUnaryGadget Ui).length ≤ 400 + 200 * Vm * Vm + 200 * Em * Em
  nlinarith

/-! ### Concrete Planar Unary Starters (`F s`, `F M₄ s`, `F M₆ s`) -/

/-- Planar unary starter realizing `F s = [a² + b, a + b²]`. -/
@[expose] def starterFs : RawUnaryGadget :=
  { graph := ⟨[0], [(0, 0)]⟩, cert := ⟨[1, 0]⟩, port := 0, portDartIdx := 0 }

/-- Planar unary starter realizing `F M₄ s`. -/
@[expose] def starterFM4s : RawUnaryGadget :=
  { graph := ⟨[0, 1, 2], [(0, 1), (0, 1), (0, 2), (1, 2)]⟩
    cert := ⟨[2, 6, 4, 1, 0, 7, 3, 5]⟩, port := 2, portDartIdx := 5 }

/-- Planar unary starter realizing `F M₆ s`. -/
@[expose] def starterFM6s : RawUnaryGadget :=
  { graph := ⟨[0, 1, 2], [(0, 0), (0, 1), (1, 2), (1, 2)]⟩
    cert := ⟨[1, 2, 0, 4, 6, 7, 3, 5]⟩, port := 2, portDartIdx := 5 }

theorem isValidUnaryGadget_starterFs : IsValidUnaryGadget starterFs := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem isValidUnaryGadget_starterFM4s : IsValidUnaryGadget starterFM4s := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem isValidUnaryGadget_starterFM6s : IsValidUnaryGadget starterFM6s := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem sum_bool_fin1 (f : (Fin 1 → Bool) → ℂ) :
    (∑ σ : Fin 1 → Bool, f σ) = f ![false] + f ![true] := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b => ![b], invFun := fun σ => σ 0,
      left_inv := fun _ => rfl, right_inv := fun σ => by ext i; fin_cases i; rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_bool, add_comm]
  rfl

private theorem sum_bool_fin3 (f : (Fin 3 → Bool) → ℂ) :
    (∑ σ : Fin 3 → Bool, f σ) =
      f ![false, false, false] + f ![false, false, true] +
      f ![false, true, false] + f ![false, true, true] +
      f ![true, false, false] + f ![true, false, true] +
      f ![true, true, false] + f ![true, true, true] := by
  let e : Bool × Bool × Bool ≃ (Fin 3 → Bool) :=
    { toFun := fun t => ![t.1, t.2.1, t.2.2],
      invFun := fun σ => (σ 0, σ 1, σ 2),
      left_inv := fun _ => rfl,
      right_inv := fun σ => by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change (f ![true, true, true] + f ![true, true, false] +
    (f ![true, false, true] + f ![true, false, false])) +
    (f ![false, true, true] + f ![false, true, false] +
    (f ![false, false, true] + f ![false, false, false])) = _
  ring

private theorem unaryInternalSig_eq_list (a b : ℂ) (U : RawUnaryGadget) (c : Bool) :
    unaryInternalSig a b U c =
      ∑ σ : Fin U.graph.vertices.length → Bool,
        if (if h : U.port < U.graph.vertices.length then σ ⟨U.port, h⟩ else false) = c then
          (U.graph.edges.map fun e =>
            edgeWeight a 1 b (assignAt U.graph σ e.1) (assignAt U.graph σ e.2)).prod
        else 0 := by
  unfold unaryInternalSig
  refine Finset.sum_congr rfl fun σ _ => if_congr Iff.rfl ?_ rfl
  rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp

theorem unaryDanglingSig_starterFs (a b : ℂ) :
    unaryDanglingSig a b starterFs = finisherMat a b *ᵥ starterVec a b := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, unaryDanglingSig, unaryInternalSig_eq_list, starterFs,
      finisherMat_row_zero, starterVec_zero, starterVec_one, starterVec_two, edgeMat_row_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change _ * (∑ σ : Fin 1 → Bool, _) + _ * (∑ σ : Fin 1 → Bool, _) = _
    rw [sum_bool_fin1, sum_bool_fin1]; simp [assignAt_eq_of_lt]
  · simp only [Fin.mk_one, unaryDanglingSig, unaryInternalSig_eq_list, starterFs,
      finisherMat_row_one, starterVec_zero, starterVec_one, starterVec_two, edgeMat_row_one,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change _ * (∑ σ : Fin 1 → Bool, _) + _ * (∑ σ : Fin 1 → Bool, _) = _
    rw [sum_bool_fin1, sum_bool_fin1]; simp [assignAt_eq_of_lt]

theorem unaryDanglingSig_starterFM4s (a b : ℂ) :
    unaryDanglingSig a b starterFM4s = finisherMat a b *ᵥ (M4 a b *ᵥ starterVec a b) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, unaryDanglingSig, unaryInternalSig_eq_list, starterFM4s,
      finisherMat_row_zero, M4_row_zero, M4_row_one, M4_row_two, starterVec_zero, starterVec_one,
      starterVec_two, edgeMat_row_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change _ * (∑ σ : Fin 3 → Bool, _) + _ * (∑ σ : Fin 3 → Bool, _) = _
    rw [sum_bool_fin3, sum_bool_fin3]; simp [assignAt_eq_of_lt]; ring
  · simp only [Fin.mk_one, unaryDanglingSig, unaryInternalSig_eq_list, starterFM4s,
      finisherMat_row_one, M4_row_zero, M4_row_one, M4_row_two, starterVec_zero, starterVec_one,
      starterVec_two, edgeMat_row_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change _ * (∑ σ : Fin 3 → Bool, _) + _ * (∑ σ : Fin 3 → Bool, _) = _
    rw [sum_bool_fin3, sum_bool_fin3]; simp [assignAt_eq_of_lt]; ring

theorem unaryDanglingSig_starterFM6s (a b : ℂ) :
    unaryDanglingSig a b starterFM6s = finisherMat a b *ᵥ (M6 a b *ᵥ starterVec a b) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, unaryDanglingSig, unaryInternalSig_eq_list, starterFM6s,
      finisherMat_row_zero, M6_row_zero, M6_row_one, M6_row_two, starterVec_zero, starterVec_one,
      starterVec_two, edgeMat_row_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change _ * (∑ σ : Fin 3 → Bool, _) + _ * (∑ σ : Fin 3 → Bool, _) = _
    rw [sum_bool_fin3, sum_bool_fin3]; simp [assignAt_eq_of_lt]; ring
  · simp only [Fin.mk_one, unaryDanglingSig, unaryInternalSig_eq_list, starterFM6s,
      finisherMat_row_one, M6_row_zero, M6_row_one, M6_row_two, starterVec_zero, starterVec_one,
      starterVec_two, edgeMat_row_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change _ * (∑ σ : Fin 3 → Bool, _) + _ * (∑ σ : Fin 3 → Bool, _) = _
    rw [sum_bool_fin3, sum_bool_fin3]; simp [assignAt_eq_of_lt]; ring

/-! ### Concrete Planar Unary Steps (`M₁₀`–`M₁₆`) -/

/-- Planar unary step for Gadget 10 (`M10`). -/
@[expose] def stepU10 : RawUnaryStep :=
  { graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (1, 2)]⟩
    cert := ⟨[0, 2, 4, 5, 1, 3]⟩, outV := 2, outDartIdx := 3 }

/-- Planar unary step for Gadget 11 (`M11`). -/
@[expose] def stepU11 : RawUnaryStep :=
  { graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (2, 2)]⟩
    cert := ⟨[0, 2, 1, 4, 5, 3]⟩, outV := 1, outDartIdx := 1 }

/-- Planar unary step for Gadget 12 (`M12`). -/
@[expose] def stepU12 : RawUnaryStep :=
  { graph := ⟨[0, 1, 2, 3, 4], [(0, 1), (1, 2), (2, 3), (3, 3), (2, 4), (4, 4)]⟩
    cert := ⟨[0, 2, 1, 4, 8, 6, 7, 5, 3, 10, 11, 9]⟩, outV := 1, outDartIdx := 1 }

/-- Planar unary step for Gadget 13 (`M13`). -/
@[expose] def stepU13 : RawUnaryStep :=
  { graph := ⟨[0, 1, 2, 3, 4], [(0, 1), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]⟩
    cert := ⟨[0, 2, 4, 8, 1, 7, 3, 10, 6, 11, 5, 9]⟩, outV := 4, outDartIdx := 9 }

/-- Planar unary step for Gadget 14 (`M14`). -/
@[expose] def stepU14 : RawUnaryStep :=
  { graph := ⟨[0, 1, 2, 3, 4], [(0, 1), (1, 4), (1, 2), (2, 3), (2, 3), (3, 4)]⟩
    cert := ⟨[0, 2, 4, 11, 1, 6, 8, 10, 5, 7, 9, 3]⟩, outV := 4, outDartIdx := 3 }

/-- Planar unary step for Gadget 15 (`M15`). -/
@[expose] def stepU15 : RawUnaryStep :=
  { graph := ⟨[0, 1, 2, 3, 4], [(0, 1), (1, 4), (1, 2), (4, 2), (2, 3), (3, 3)]⟩
    cert := ⟨[0, 2, 4, 6, 1, 7, 3, 8, 5, 10, 11, 9]⟩, outV := 4, outDartIdx := 3 }

/-- Planar unary step for Gadget 16 (`M16 = M11 * M10`), obtained by composing `U10` and `U11`. -/
@[expose] def stepU16 : RawUnaryStep :=
  { graph := ⟨[0, 1, 2, 3, 4], [(0, 1), (1, 2), (1, 2), (2, 3), (3, 4), (4, 4)]⟩
    cert := ⟨[0, 2, 4, 6, 1, 3, 5, 8, 7, 10, 11, 9]⟩, outV := 3, outDartIdx := 7 }

theorem isValidUnaryStep_stepU10 : IsValidUnaryStep stepU10 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem isValidUnaryStep_stepU11 : IsValidUnaryStep stepU11 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem isValidUnaryStep_stepU12 : IsValidUnaryStep stepU12 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem isValidUnaryStep_stepU13 : IsValidUnaryStep stepU13 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem isValidUnaryStep_stepU14 : IsValidUnaryStep stepU14 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem isValidUnaryStep_stepU15 : IsValidUnaryStep stepU15 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem isValidUnaryStep_stepU16 : IsValidUnaryStep stepU16 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem sum_bool_fin2 (f : (Fin 2 → Bool) → ℂ) :
    (∑ σ : Fin 2 → Bool, f σ) =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun t => ![t.1, t.2], invFun := fun σ => (σ 0, σ 1),
      left_inv := fun _ => rfl, right_inv := fun σ => by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change (f ![true, true] + f ![true, false]) + (f ![false, true] + f ![false, false]) = _
  ring

private theorem sum_bool_fin4 (f : (Fin 4 → Bool) → ℂ) :
    (∑ σ : Fin 4 → Bool, f σ) =
      (f ![false, false, false, false] + f ![false, false, false, true] +
       f ![false, false, true, false] + f ![false, false, true, true]) +
      (f ![false, true, false, false] + f ![false, true, false, true] +
       f ![false, true, true, false] + f ![false, true, true, true]) +
      (f ![true, false, false, false] + f ![true, false, false, true] +
       f ![true, false, true, false] + f ![true, false, true, true]) +
      (f ![true, true, false, false] + f ![true, true, false, true] +
       f ![true, true, true, false] + f ![true, true, true, true]) := by
  let e : (Bool × Bool) × (Bool × Bool) ≃ (Fin 4 → Bool) :=
    { toFun := fun t => ![t.1.1, t.1.2, t.2.1, t.2.2],
      invFun := fun σ => ((σ 0, σ 1), (σ 2, σ 3)),
      left_inv := fun _ => rfl,
      right_inv := fun σ => by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change ((f ![true, true, true, true] + f ![true, true, true, false]) +
      (f ![true, true, false, true] + f ![true, true, false, false])) +
    ((f ![true, false, true, true] + f ![true, false, true, false]) +
      (f ![true, false, false, true] + f ![true, false, false, false])) +
    (((f ![false, true, true, true] + f ![false, true, true, false]) +
      (f ![false, true, false, true] + f ![false, true, false, false])) +
    ((f ![false, false, true, true] + f ![false, false, true, false]) +
      (f ![false, false, false, true] + f ![false, false, false, false]))) = _
  ring

private theorem unaryStepMat_eq_list (a b : ℂ) (S : RawUnaryStep) (r c : Fin 2) :
    unaryStepMat a b S r c =
      let n := S.graph.vertices.length
      ∑ σ : Fin (n - 1) → Bool,
        if (if h : 0 < n - 1 then σ ⟨0, h⟩ else false) = (c == 1) then
          edgeWeight a 1 b (r == 1)
              (if h : S.outV - 1 < n - 1 then σ ⟨S.outV - 1, h⟩ else false) *
            (S.graph.edges.tail.map fun e =>
              edgeWeight a 1 b
                (if h : e.1 - 1 < n - 1 then σ ⟨e.1 - 1, h⟩ else false)
                (if h : e.2 - 1 < n - 1 then σ ⟨e.2 - 1, h⟩ else false)).prod
        else 0 := by
  unfold unaryStepMat
  simp only [Matrix.of_apply]
  refine Finset.sum_congr rfl fun σ _ => if_congr Iff.rfl ?_ rfl
  congr 1; rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp

theorem unaryStepMat_stepU10 (a b : ℂ) : unaryStepMat a b stepU10 = M10 a b := by
  ext r c; fin_cases r
  · rw [Fin.zero_eta, M10_row_zero]; fin_cases c <;>
      (rw [unaryStepMat_eq_list]; dsimp only [stepU10]; change (∑ σ : Fin 2 → Bool, _) = _;
       rw [sum_bool_fin2]; simp; ring)
  · rw [Fin.mk_one, M10_row_one]; fin_cases c <;>
      (rw [unaryStepMat_eq_list]; dsimp only [stepU10]; change (∑ σ : Fin 2 → Bool, _) = _;
       rw [sum_bool_fin2]; simp; ring)

theorem unaryStepMat_stepU11 (a b : ℂ) : unaryStepMat a b stepU11 = M11 a b := by
  ext r c; fin_cases r
  · rw [Fin.zero_eta, M11_row_zero]; fin_cases c <;>
      (rw [unaryStepMat_eq_list]; dsimp only [stepU11]; change (∑ σ : Fin 2 → Bool, _) = _;
       rw [sum_bool_fin2]; simp; ring)
  · rw [Fin.mk_one, M11_row_one]; fin_cases c <;>
      (rw [unaryStepMat_eq_list]; dsimp only [stepU11]; change (∑ σ : Fin 2 → Bool, _) = _;
       rw [sum_bool_fin2]; simp; ring)

theorem unaryStepMat_stepU12 (a b : ℂ) : unaryStepMat a b stepU12 = M12 a b := by
  ext r c; fin_cases r
  · rw [Fin.zero_eta, M12_row_zero]; fin_cases c <;>
      (rw [unaryStepMat_eq_list]; dsimp only [stepU12]; change (∑ σ : Fin 4 → Bool, _) = _;
       rw [sum_bool_fin4]; simp; ring)
  · rw [Fin.mk_one, M12_row_one]; fin_cases c <;>
      (rw [unaryStepMat_eq_list]; dsimp only [stepU12]; change (∑ σ : Fin 4 → Bool, _) = _;
       rw [sum_bool_fin4]; simp; ring)

theorem unaryStepMat_stepU13 (a b : ℂ) : unaryStepMat a b stepU13 = M13 a b := by
  ext r c; fin_cases r
  · rw [Fin.zero_eta, M13_row_zero]; fin_cases c <;>
      (rw [unaryStepMat_eq_list]; dsimp only [stepU13]; change (∑ σ : Fin 4 → Bool, _) = _;
       rw [sum_bool_fin4]; simp; ring)
  · rw [Fin.mk_one, M13_row_one]; fin_cases c <;>
      (rw [unaryStepMat_eq_list]; dsimp only [stepU13]; change (∑ σ : Fin 4 → Bool, _) = _;
       rw [sum_bool_fin4]; simp; ring)

theorem unaryStepMat_stepU14 (a b : ℂ) : unaryStepMat a b stepU14 = M14 a b := by
  ext r c; fin_cases r
  · rw [Fin.zero_eta, M14_row_zero]; fin_cases c <;>
      (rw [unaryStepMat_eq_list]; dsimp only [stepU14]; change (∑ σ : Fin 4 → Bool, _) = _;
       rw [sum_bool_fin4]; simp; ring)
  · rw [Fin.mk_one, M14_row_one]; fin_cases c <;>
      (rw [unaryStepMat_eq_list]; dsimp only [stepU14]; change (∑ σ : Fin 4 → Bool, _) = _;
       rw [sum_bool_fin4]; simp; ring)

theorem unaryStepMat_stepU15 (a b : ℂ) : unaryStepMat a b stepU15 = M15 a b := by
  ext r c; fin_cases r
  · rw [Fin.zero_eta, M15_row_zero]; fin_cases c <;>
      (rw [unaryStepMat_eq_list]; dsimp only [stepU15]; change (∑ σ : Fin 4 → Bool, _) = _;
       rw [sum_bool_fin4]; simp; ring)
  · rw [Fin.mk_one, M15_row_one]; fin_cases c <;>
      (rw [unaryStepMat_eq_list]; dsimp only [stepU15]; change (∑ σ : Fin 4 → Bool, _) = _;
       rw [sum_bool_fin4]; simp; ring)

theorem unaryStepMat_stepU16 (a b : ℂ) : unaryStepMat a b stepU16 = M16 a b := by
  ext r c; fin_cases r
  · rw [Fin.zero_eta, M16_row_zero]; fin_cases c <;>
      (rw [unaryStepMat_eq_list]; dsimp only [stepU16]; change (∑ σ : Fin 4 → Bool, _) = _;
       rw [sum_bool_fin4]; simp; ring)
  · rw [Fin.mk_one, M16_row_one]; fin_cases c <;>
      (rw [unaryStepMat_eq_list]; dsimp only [stepU16]; change (∑ σ : Fin 4 → Bool, _) = _;
       rw [sum_bool_fin4]; simp; ring)

end Papers.arxiv_1001_0464
