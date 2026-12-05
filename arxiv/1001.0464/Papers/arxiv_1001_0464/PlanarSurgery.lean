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

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerGenus
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DisjointGenus
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Lifting
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexJoinGenus
public import Papers.arxiv_1001_0464.HolantDefs

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateLookup
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateTransport
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.GroupTheory.Perm.SumCycles
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Genus-Zero Planar Graph Surgeries

Provides executable, polynomial-time rotation-certificate transformations and soundness proofs
preserving `RotationCertificate.verifyGenusZero`:

* **Endpoint / relabeling invariance**: `verifyGenusZero_of_edges_eq`,
  `verifyGenusZero_relabel_of_injOn`, `shiftGraph` (`v ↦ off + v`).
* **Linear-label disjoint union**: `appendDisjointGraph` and `appendDisjointCert` avoid the
  exponential vertex-label doubling of iterated `Graph.disjointUnion`.
* **Two-dart vertex merge (`certSwap`)**: implements `RotationSystem.mergeVertices` at the
  certificate level, powering planar unary-gadget stacking and unary-pin substitution.
* **Cofacial edge insertion (`insertEdgeCert`)**: implements `RotationSystem.insertEdge` at the
  certificate level, powering the planar `k`-iteration stack of Gadget 8.
* **Planar edge subdivision with pendant pin (`subdivideEdgeWithPinGraph` /
  `subdivideEdgeWithPinCert`)**: proved genus-zero via
  `Lifting.numericalGenusZero_of_faceEven_lifts`, powering planar Gadgets 1–3 and the planar
  `#VertexCover` reduction.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM

/-! ### Basic Endpoint and Invariance Lemmas -/

theorem endpointsDeclared_iff (G : Graph) :
    (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ↔
      (∀ e ∈ G.edges, e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices) := by
  constructor
  · intro h e he
    exact ⟨h e.1 (List.mem_flatMap.mpr ⟨e, he, by simp⟩),
      h e.2 (List.mem_flatMap.mpr ⟨e, he, by simp⟩)⟩
  · intro h v hv
    obtain ⟨e, he, hve⟩ := List.mem_flatMap.mp hv
    rcases List.mem_cons.mp hve with rfl | hve
    · exact (h e he).1
    · obtain rfl : v = e.2 := by simpa using hve
      exact (h e he).2

theorem dart_index_lt {G : Graph} (d : Dart G) : d.index < 2 * G.edges.length := by
  rcases d with ⟨⟨i, hi⟩, b⟩
  cases b <;> simp [Dart.index] <;> omega

/-- `verifyGenusZero` holds on `G` with certificate `ofRotation r` whenever `r.NumericalGenusZero`
and all edge endpoints are declared in `G.vertices`. -/
theorem verifyGenusZero_ofRotation {G : Graph} (r : RotationSystem G)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) (hr : r.NumericalGenusZero) :
    verifyGenusZero G (ofRotation r) = true := by
  rw [verifyGenusZero_eq_true_iff]
  refine ⟨verifyRotation_ofRotation r hG, ?_⟩
  rw [decode_ofRotation r hG]
  exact hr

/-- Replacing `G.vertices` without changing `G.edges` preserves `verifyGenusZero` as long as all
edge endpoints remain declared. -/
theorem verifyGenusZero_of_edges_eq {G H : Graph} {c : RotationCertificate}
    (hEdges : G.edges = H.edges)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hH : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (hc : verifyGenusZero G c = true) :
    verifyGenusZero H c = true := by
  obtain ⟨hrot, hgen⟩ := (verifyGenusZero_eq_true_iff G c).mp hc
  let r := decode G c hrot
  let e : Dart G ≃ Dart H :=
    (finCongr (by rw [hEdges])).prodCongr (Equiv.refl Bool)
  have hv : ∀ d : Dart G, (e d).vertex = d.vertex := by
    rintro ⟨⟨i, hi⟩, b⟩
    simp only [e, Dart.vertex, Graph.edgeEndpoint, Equiv.prodCongr_apply, finCongr_apply,
      Equiv.refl_apply, Prod.map_apply, Fin.cast_mk, hEdges]
  have hvv : ∀ a b : Dart G, (e a).vertex = (e b).vertex ↔ a.vertex = b.vertex := fun a b => by
    rw [hv a, hv b]
  have hrev : ∀ a : Dart G, e a.reverse = (e a).reverse := by
    rintro ⟨⟨i, hi⟩, b⟩; rfl
  have hidx : ∀ a : Dart G, (e a).index = a.index := by
    rintro ⟨⟨i, hi⟩, b⟩; simp [e, Dart.index]
  have hgenH : (r.transport e hvv).NumericalGenusZero :=
    numericalGenusZero_transport r e hvv hrev hG hH hgen
  have hcert : ofRotation (r.transport e hvv) = c := by
    rw [ofRotation_transport r e hvv hidx, ofRotation_decode hrot]
  rw [← hcert]
  exact verifyGenusZero_ofRotation (r.transport e hvv) hH hgenH

/-- Any vertex relabeling `f` injective on `G.vertices` preserves `verifyGenusZero` with the exact
same rotation certificate `c`. -/
theorem verifyGenusZero_relabel_of_injOn {G : Graph} {c : RotationCertificate} (f : ℕ → ℕ)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hinj : Set.InjOn f {v | v ∈ G.vertices})
    (hc : verifyGenusZero G c = true) :
    verifyGenusZero (G.relabel f) c = true := by
  obtain ⟨hrot, hgen⟩ := (verifyGenusZero_eq_true_iff G c).mp hc
  let r := decode G c hrot
  let e : Dart G ≃ Dart (G.relabel f) := Dart.relabelEquiv G f
  have hvv : ∀ a b : Dart G, (e a).vertex = (e b).vertex ↔ a.vertex = b.vertex := by
    intro a b
    simp only [e, Dart.vertex_relabelEquiv]
    exact ⟨fun h => hinj (RotationSystem.vertex_mem hG a) (RotationSystem.vertex_mem hG b) h,
      congrArg f⟩
  have hrev : ∀ a : Dart G, e a.reverse = (e a).reverse := Dart.reverse_relabelEquiv G f
  have hidx : ∀ a : Dart G, (e a).index = a.index := by
    rintro ⟨⟨i, hi⟩, b⟩; rfl
  have hH : ∀ v ∈ (G.relabel f).incidenceVertices, v ∈ (G.relabel f).vertices :=
    endpoints_declared_relabel G f hG
  have hgenH : (r.transport e hvv).NumericalGenusZero :=
    numericalGenusZero_transport r e hvv hrev hG hH hgen
  have hcert : ofRotation (r.transport e hvv) = c := by
    rw [ofRotation_transport r e hvv hidx, ofRotation_decode hrot]
  rw [← hcert]
  exact verifyGenusZero_ofRotation (r.transport e hvv) hH hgenH

/-- Shift all vertex identifiers of `G` by `off`. -/
@[expose] def shiftGraph (off : ℕ) (G : Graph) : Graph :=
  G.relabel (fun v => off + v)

theorem shiftGraph_vertices (off : ℕ) (G : Graph) :
    (shiftGraph off G).vertices = G.vertices.map (fun v => off + v) := rfl

theorem shiftGraph_edges (off : ℕ) (G : Graph) :
    (shiftGraph off G).edges = G.edges.map (fun e => (off + e.1, off + e.2)) := rfl

theorem verifyGenusZero_shiftGraph {G : Graph} {c : RotationCertificate} (off : ℕ)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hc : verifyGenusZero G c = true) :
    verifyGenusZero (shiftGraph off G) c = true :=
  verifyGenusZero_relabel_of_injOn (fun v => off + v) hG
    (fun _ _ _ _ h => Nat.add_left_cancel h) hc

theorem computableInPolyTime_shiftGraph :
    ComputableInPolyTime (fun p : ℕ × Graph => shiftGraph p.1 p.2)
      (encPair encNat encGraph) encGraph := by
  have hOff : ComputableInPolyTime (fun p : ℕ × Graph => p.1) (encPair encNat encGraph) encNat := by
    fun_prop
  have hV : ComputableInPolyTime (fun p : ℕ × Graph => p.2.vertices)
      (encPair encNat encGraph) (encList encNat) := by fun_prop
  have hE : ComputableInPolyTime (fun p : ℕ × Graph => p.2.edges)
      (encPair encNat encGraph) (encList (encPair encNat encNat)) := by fun_prop
  have hV' : ComputableInPolyTime (fun p : ℕ × Graph => p.2.vertices.map (fun v => p.1 + v))
      (encPair encNat encGraph) (encList encNat) :=
    ComputableInPolyTime.mapWith ComputableInPolyTime.binary_add hOff hV
  have hStep : ComputableInPolyTime
      (fun q : ℕ × (ℕ × ℕ) => (q.1 + q.2.1, q.1 + q.2.2))
      (encPair encNat (encPair encNat encNat)) (encPair encNat encNat) := by
    have h1 : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => q.1 + q.2.1)
        (encPair encNat (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.binary_add.comp
        ((ComputableInPolyTime.fst _ _).prod
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
    have h2 : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) => q.1 + q.2.2)
        (encPair encNat (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.binary_add.comp
        ((ComputableInPolyTime.fst _ _).prod
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
    exact h1.prod h2
  have hE' : ComputableInPolyTime
      (fun p : ℕ × Graph => p.2.edges.map (fun e => (p.1 + e.1, p.1 + e.2)))
      (encPair encNat encGraph) (encList (encPair encNat encNat)) :=
    ComputableInPolyTime.mapWith hStep hOff hE
  exact encGraph_mk_polyTime hV' hE'

/-! ### Linear-Label Disjoint Union of Planar Graphs -/

/-- Concatenate two vertex-disjoint multigraphs without doubling vertex identifiers. -/
@[expose] def appendDisjointGraph (G H : Graph) : Graph :=
  ⟨G.vertices ++ H.vertices, G.edges ++ H.edges⟩

@[simp] theorem appendDisjointGraph_vertices (G H : Graph) :
    (appendDisjointGraph G H).vertices = G.vertices ++ H.vertices := rfl

@[simp] theorem appendDisjointGraph_edges (G H : Graph) :
    (appendDisjointGraph G H).edges = G.edges ++ H.edges := rfl

/-- Concatenate two rotation certificates, shifting `cH` dart indices by `2 * mG`. -/
@[expose] def appendDisjointCert (mG : ℕ) (cG cH : RotationCertificate) : RotationCertificate :=
  ⟨cG.successor ++ cH.successor.map (fun x => x + 2 * mG)⟩

@[simp] theorem appendDisjointCert_successor (mG : ℕ) (cG cH : RotationCertificate) :
    (appendDisjointCert mG cG cH).successor =
      cG.successor ++ cH.successor.map (fun x => x + 2 * mG) := rfl

theorem endpointsDeclared_appendDisjointGraph {G H : Graph}
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hH : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices) :
    ∀ v ∈ (appendDisjointGraph G H).incidenceVertices, v ∈ (appendDisjointGraph G H).vertices := by
  rw [endpointsDeclared_iff] at hG hH ⊢
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact ⟨List.mem_append_left _ (hG e he).1, List.mem_append_left _ (hG e he).2⟩
  · exact ⟨List.mem_append_right _ (hH e he).1, List.mem_append_right _ (hH e he).2⟩

private theorem ofRotation_disjointUnion {G H : Graph}
    (rG : RotationSystem G) (rH : RotationSystem H) :
    ofRotation (rG.disjointUnion rH) =
      appendDisjointCert G.edges.length (ofRotation rG) (ofRotation rH) := by
  rw [ofRotation_eq_iff]
  refine ⟨?_, ?_⟩
  · simp [appendDisjointCert, Graph.disjointUnion, length_ofRotation]; omega
  · intro d
    obtain ⟨a, rfl⟩ := (disjointDartEquiv G H).surjective d
    rw [rotate_disjointUnion]
    cases a with
    | inl g =>
        have hidx : (disjointDartEquiv G H (Sum.inl g)).index = g.index := by
          simp [disjointDartEquiv_inl, Dart.index]
        have hidx' : (disjointDartEquiv G H (Sum.inl (rG.rotate g))).index = (rG.rotate g).index :=
          by simp [disjointDartEquiv_inl, Dart.index]
        have hltG : g.index < 2 * G.edges.length := dart_index_lt g
        have hlt : g.index < (ofRotation rG).successor.length := by
          rw [length_ofRotation]; exact hltG
        simp only [Sum.map_inl, hidx, hidx', appendDisjointCert]
        rw [List.getD_eq_getElem _ _ (by simp [length_ofRotation]; omega),
          List.getElem_append_left hlt, ← List.getD_eq_getElem _ 0 hlt, getD_ofRotation]
    | inr h =>
        have hidx : (disjointDartEquiv G H (Sum.inr h)).index = 2 * G.edges.length + h.index := by
          rcases h with ⟨⟨i, hi⟩, b⟩; simp [disjointDartEquiv_inr, Dart.index]; omega
        have hidx' : (disjointDartEquiv G H (Sum.inr (rH.rotate h))).index =
            (rH.rotate h).index + 2 * G.edges.length := by
          rcases rH.rotate h with ⟨⟨i, hi⟩, b⟩; simp [disjointDartEquiv_inr, Dart.index]; omega
        have hltH : h.index < 2 * H.edges.length := dart_index_lt h
        have hlt : h.index < (ofRotation rH).successor.length := by
          rw [length_ofRotation]; exact hltH
        simp only [Sum.map_inr, hidx, hidx', appendDisjointCert]
        rw [List.getD_eq_getElem _ _ (by simp [length_ofRotation]; omega),
          List.getElem_append_right (by rw [length_ofRotation]; omega),
          List.getElem_map]
        have hsub : 2 * G.edges.length + h.index - (ofRotation rG).successor.length = h.index := by
          rw [length_ofRotation]; omega
        simp only [hsub, ← List.getD_eq_getElem _ 0 hlt, getD_ofRotation]

/-- Concatenating two vertex-disjoint planar graphs preserves `verifyGenusZero` with
`appendDisjointCert`. -/
theorem verifyGenusZero_appendDisjoint {G H : Graph} {cG cH : RotationCertificate}
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hH : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (hdisj : ∀ v ∈ G.vertices, ∀ w ∈ H.vertices, v ≠ w)
    (hcG : verifyGenusZero G cG = true)
    (hcH : verifyGenusZero H cH = true) :
    verifyGenusZero (appendDisjointGraph G H) (appendDisjointCert G.edges.length cG cH) = true := by
  obtain ⟨hrG, hgG⟩ := (verifyGenusZero_eq_true_iff G cG).mp hcG
  obtain ⟨hrH, hgH⟩ := (verifyGenusZero_eq_true_iff H cH).mp hcH
  let rG := decode G cG hrG
  let rH := decode H cH hrH
  have hDU : verifyGenusZero (G.disjointUnion H)
      (appendDisjointCert G.edges.length cG cH) = true := by
    have hcert : ofRotation (rG.disjointUnion rH) = appendDisjointCert G.edges.length cG cH := by
      rw [ofRotation_disjointUnion, ofRotation_decode hrG, ofRotation_decode hrH]
    rw [← hcert]
    exact verifyGenusZero_ofRotation (rG.disjointUnion rH)
      (endpoints_declared_disjointUnion G H hG hH)
      (numericalGenusZero_disjointUnion rG rH hG hH hgG hgH)
  have heq : (G.disjointUnion H).relabel (· / 2) = appendDisjointGraph G H := by
    change Graph.mk _ _ = Graph.mk _ _
    congr 1
    · simp only [Graph.disjointUnion, List.map_append, List.map_map, Function.comp_def]
      congr 1
      · exact List.map_id'' (fun v => by omega) _
      · exact List.map_id'' (fun v => by omega) _
    · simp only [Graph.disjointUnion, List.map_append, List.map_map, Function.comp_def]
      congr 1
      · exact List.map_id'' (fun e => by refine Prod.ext ?_ ?_ <;> dsimp <;> omega) _
      · exact List.map_id'' (fun e => by refine Prod.ext ?_ ?_ <;> dsimp <;> omega) _
  rw [← heq]
  refine verifyGenusZero_relabel_of_injOn (· / 2)
    (endpoints_declared_disjointUnion G H hG hH) ?_ hDU
  intro x hx y hy hdiv
  simp only [Set.mem_ofPred_eq, Graph.disjointUnion, List.mem_append, List.mem_map] at hx hy
  rcases hx with ⟨v₁, hv₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩ <;>
    rcases hy with ⟨v₂, hv₂, rfl⟩ | ⟨w₂, hw₂, rfl⟩ <;>
    dsimp only at hdiv
  · omega
  · exfalso; exact hdisj v₁ hv₁ w₂ hw₂ (by omega)
  · exfalso; exact hdisj v₂ hv₂ w₁ hw₁ (by omega)
  · omega

theorem not_sameComponent_appendDisjoint {G H : Graph}
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hH : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices)
    (hdisj : ∀ v ∈ G.vertices, ∀ w ∈ H.vertices, v ≠ w)
    {u w : ℕ} (hu : u ∈ G.vertices) (hw : w ∈ H.vertices) :
    ¬ SameComponent (appendDisjointGraph G H) u w := by
  rintro ⟨hu', hw', hreach⟩
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {a b : {v // v ∈ (appendDisjointGraph G H).vertices}},
      (appendDisjointGraph G H).induced.Walk a b → a.val ∈ G.vertices → b.val ∈ G.vertices := by
    intro a b walk
    induction walk with
    | nil => exact id
    | @cons a c b hadj _ ih =>
        intro ha
        apply ih
        have hmem : (a.val, c.val) ∈ (appendDisjointGraph G H).edges ∨
            (c.val, a.val) ∈ (appendDisjointGraph G H).edges := hadj.2
        rcases hmem with h | h <;> rcases List.mem_append.mp h with h | h
        · exact ((endpointsDeclared_iff G).mp hG _ h).2
        · exfalso; exact hdisj a.val ha a.val ((endpointsDeclared_iff H).mp hH _ h).1 rfl
        · exact ((endpointsDeclared_iff G).mp hG _ h).1
        · exfalso; exact hdisj a.val ha a.val ((endpointsDeclared_iff H).mp hH _ h).2 rfl
  exact hdisj w (hwalk p hu) w hw rfl

theorem computableInPolyTime_appendDisjointGraph :
    ComputableInPolyTime (fun p : Graph × Graph => appendDisjointGraph p.1 p.2)
      (encPair encGraph encGraph) encGraph := by
  have hV := ComputableInPolyTime.listAppend'
    (encGraph_vertices_polyTime (ComputableInPolyTime.fst _ _))
    (encGraph_vertices_polyTime (ComputableInPolyTime.snd _ _))
  have hE := ComputableInPolyTime.listAppend'
    (encGraph_edges_polyTime (ComputableInPolyTime.fst _ _))
    (encGraph_edges_polyTime (ComputableInPolyTime.snd _ _))
  exact encGraph_mk_polyTime hV hE

theorem computableInPolyTime_appendDisjointCert :
    ComputableInPolyTime
      (fun p : ℕ × (RotationCertificate × RotationCertificate) =>
        appendDisjointCert p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encRotationCertificate encRotationCertificate))
      encRotationCertificate := by
  have h2m : ComputableInPolyTime
      (fun p : ℕ × (RotationCertificate × RotationCertificate) => 2 * p.1)
      (encPair encNat (encPair encRotationCertificate encRotationCertificate)) encNat :=
    ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.fst _ _))
  have h1 : ComputableInPolyTime
      (fun p : ℕ × (RotationCertificate × RotationCertificate) => p.2.1.successor)
      (encPair encNat (encPair encRotationCertificate encRotationCertificate)) (encList encNat) :=
    computableInPolyTime_successor.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have h2 : ComputableInPolyTime
      (fun p : ℕ × (RotationCertificate × RotationCertificate) => p.2.2.successor)
      (encPair encNat (encPair encRotationCertificate encRotationCertificate)) (encList encNat) :=
    computableInPolyTime_successor.comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hAddSwap : ComputableInPolyTime (fun q : ℕ × ℕ => q.2 + q.1)
      (encPair encNat encNat) encNat :=
    ComputableInPolyTime.binary_add.comp
      ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.fst _ _))
  have h2map : ComputableInPolyTime
      (fun p : ℕ × (RotationCertificate × RotationCertificate) =>
        p.2.2.successor.map (fun x => x + 2 * p.1))
      (encPair encNat (encPair encRotationCertificate encRotationCertificate)) (encList encNat) :=
    ComputableInPolyTime.mapWith hAddSwap h2m h2
  exact encRotationCertificate_mk_polyTime (ComputableInPolyTime.listAppend' h1 h2map)

/-! ### Certificate Swap and Merging Two Vertices in Distinct Components -/

/-- Swap entries `i` and `j` of a rotation certificate's successor table. -/
@[expose] def certSwap (c : RotationCertificate) (i j : ℕ) : RotationCertificate :=
  let vi := c.successor.getD i 0
  let vj := c.successor.getD j 0
  ⟨c.successor.zipIdx.map fun p =>
    if p.2 = i then vj else if p.2 = j then vi else p.1⟩

theorem certSwap_successor (c : RotationCertificate) (i j : ℕ) :
    (certSwap c i j).successor =
      c.successor.zipIdx.map fun p =>
        if p.2 = i then c.successor.getD j 0
        else if p.2 = j then c.successor.getD i 0 else p.1 := rfl

theorem length_certSwap (c : RotationCertificate) (i j : ℕ) :
    (certSwap c i j).successor.length = c.successor.length := by
  simp [certSwap]

theorem getD_certSwap (c : RotationCertificate) (i j k : ℕ) (hk : k < c.successor.length) :
    (certSwap c i j).successor.getD k 0 =
      if k = i then c.successor.getD j 0
      else if k = j then c.successor.getD i 0
      else c.successor.getD k 0 := by
  have hk' : k < (certSwap c i j).successor.length := by rw [length_certSwap]; exact hk
  rw [List.getD_eq_getElem _ _ hk']
  simp only [certSwap, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  split_ifs with h1 h2
  · rfl
  · rfl
  · rw [List.getD_eq_getElem _ _ hk]

/-- The canonical certificate of `r.mergeVertices h k hk` equals `certSwap c h.index k.index`. -/
theorem ofRotation_mergeVertices {G : Graph} {c : RotationCertificate}
    (hrot : verifyRotation G c = true) (h k : Dart G) (hk : h.vertex ≠ k.vertex) :
    ofRotation ((decode G c hrot).mergeVertices h k hk) = certSwap c h.index k.index := by
  let r := decode G c hrot
  rw [ofRotation_eq_iff]
  refine ⟨by
      rw [length_certSwap, length_of_verifyRotation hrot]
      simp [mergeGraph, Graph.relabel],
    fun d => ?_⟩
  obtain ⟨a, rfl⟩ := (mergeDartEquiv h k).surjective d
  have haIdx : (mergeDartEquiv h k a).index = a.index := by
    rcases a with ⟨⟨i, hi⟩, b⟩; rfl
  have haLt : a.index < c.successor.length := by
    rw [length_of_verifyRotation hrot]; exact dart_index_lt a
  rw [haIdx, getD_certSwap c h.index k.index a.index haLt]
  by_cases hah : a = h
  · subst a
    simp only [↓reduceIte, rotate_mergeVertices_left]
    rw [show (mergeDartEquiv h k (r.rotate k)).index = (r.rotate k).index from by
      rcases r.rotate k with ⟨⟨i, hi⟩, b⟩; rfl]
    exact (index_decode_rotate hrot k).symm
  · by_cases hak : a = k
    · subst a
      have hne : k.index ≠ h.index := fun he =>
        hah ((Dart.indexEquiv G).injective (Fin.ext he))
      simp only [hne, ↓reduceIte, rotate_mergeVertices_right]
      rw [show (mergeDartEquiv h k (r.rotate h)).index = (r.rotate h).index from by
        rcases r.rotate h with ⟨⟨i, hi⟩, b⟩; rfl]
      exact (index_decode_rotate hrot h).symm
    · have hne1 : a.index ≠ h.index := fun he =>
        hah ((Dart.indexEquiv G).injective (Fin.ext he))
      have hne2 : a.index ≠ k.index := fun he =>
        hak ((Dart.indexEquiv G).injective (Fin.ext he))
      simp only [hne1, hne2, ↓reduceIte,
        rotate_mergeVertices_other (decode G c hrot) h k a hk hah hak]
      rw [show (mergeDartEquiv h k (r.rotate a)).index = (r.rotate a).index from by
        rcases r.rotate a with ⟨⟨i, hi⟩, b⟩; rfl]
      exact (index_decode_rotate hrot a).symm

/-- Merging two darts `h, k` in distinct connected components preserves `verifyGenusZero` with
`certSwap c h.index k.index`. -/
theorem verifyGenusZero_mergeVertices {G : Graph} {c : RotationCertificate}
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hc : verifyGenusZero G c = true)
    (h k : Dart G) (hk : h.vertex ≠ k.vertex) (hnc : ¬ SameComponent G h.vertex k.vertex) :
    verifyGenusZero (mergeGraph h k) (certSwap c h.index k.index) = true := by
  obtain ⟨hrot, hgen⟩ := (verifyGenusZero_eq_true_iff G c).mp hc
  rw [← ofRotation_mergeVertices hrot h k hk]
  exact verifyGenusZero_ofRotation _ (endpoints_declared_relabel G _ hG)
    (numericalGenusZero_mergeVertices_of_not_sameComponent _ hG hgen h k hk hnc)

/-- Merging two distinct-vertex cofacial darts `h, k` preserves `verifyGenusZero` with
`certSwap c h.index k.index`. -/
theorem verifyGenusZero_mergeVertices_of_sameFace {G : Graph} {c : RotationCertificate}
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hc : verifyGenusZero G c = true)
    (h k : Dart G) (hk : h.vertex ≠ k.vertex)
    (hface : (decode G c (verifyGenusZero_eq_true_iff G c |>.mp hc).1).faceNext.SameCycle h k) :
    verifyGenusZero (mergeGraph h k) (certSwap c h.index k.index) = true := by
  obtain ⟨hrot, hgen⟩ := (verifyGenusZero_eq_true_iff G c).mp hc
  rw [← ofRotation_mergeVertices hrot h k hk]
  exact verifyGenusZero_ofRotation _ (endpoints_declared_relabel G _ hG)
    (numericalGenusZero_mergeVertices _ hG hgen h k hk hface)

/-- Exact `faceNext` formula for the rotation system decoded from `certSwap c h.index k.index`. -/
theorem decode_certSwap_faceNext {G : Graph} {c : RotationCertificate}
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hrot : verifyRotation G c = true) (h k : Dart G) (hk : h.vertex ≠ k.vertex)
    (hrot' : verifyRotation (mergeGraph h k) (certSwap c h.index k.index) = true) (d : Dart G) :
    (decode (mergeGraph h k) (certSwap c h.index k.index) hrot').faceNext (mergeDartEquiv h k d) =
      mergeDartEquiv h k ((Equiv.swap h k * (decode G c hrot).faceNext) d) := by
  have hcert := ofRotation_mergeVertices hrot h k hk
  have hMdecl : ∀ v ∈ (mergeGraph h k).incidenceVertices, v ∈ (mergeGraph h k).vertices :=
    endpoints_declared_relabel G (Function.update id k.vertex h.vertex) hG
  revert hrot'; rw [← hcert]; intro hrot'
  rw [decode_ofRotation _ hMdecl]
  exact (decode G c hrot).faceNext_mergeVertices h k hk d

theorem computableInPolyTime_certSwap :
    ComputableInPolyTime (fun p : RotationCertificate × (ℕ × ℕ) => certSwap p.1 p.2.1 p.2.2)
      (encPair encRotationCertificate (encPair encNat encNat)) encRotationCertificate := by
  have hS : ComputableInPolyTime
      (fun p : RotationCertificate × (ℕ × ℕ) => p.1.successor)
      (encPair encRotationCertificate (encPair encNat encNat)) (encList encNat) :=
    computableInPolyTime_successor.comp (ComputableInPolyTime.fst _ _)
  have hI : ComputableInPolyTime (fun p : RotationCertificate × (ℕ × ℕ) => p.2.1)
      (encPair encRotationCertificate (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hJ : ComputableInPolyTime (fun p : RotationCertificate × (ℕ × ℕ) => p.2.2)
      (encPair encRotationCertificate (encPair encNat encNat)) encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hVi : ComputableInPolyTime
      (fun p : RotationCertificate × (ℕ × ℕ) => p.1.successor.getD p.2.1 0)
      (encPair encRotationCertificate (encPair encNat encNat)) encNat :=
    listGetD_binary_encList 0 hS hI
  have hVj : ComputableInPolyTime
      (fun p : RotationCertificate × (ℕ × ℕ) => p.1.successor.getD p.2.2 0)
      (encPair encRotationCertificate (encPair encNat encNat)) encNat :=
    listGetD_binary_encList 0 hS hJ
  have hPar := (hI.prod hJ).prod (hVi.prod hVj)
  have hZip := (ComputableInPolyTime.zipIdx encNat).comp hS
  have hBody : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        if x.2.2 = x.1.1.1 then x.1.2.2 else if x.2.2 = x.1.1.2 then x.1.2.1 else x.2.1)
      (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
        (encPair encNat encUnary)) encNat := by
    have hq2 : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => x.2.2)
        (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
          (encPair encNat encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hq1 : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => x.2.1)
        (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
          (encPair encNat encUnary)) encNat :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hi : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => x.1.1.1)
        (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
          (encPair encNat encUnary)) encNat := by fun_prop
    have hj : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => x.1.1.2)
        (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
          (encPair encNat encUnary)) encNat := by fun_prop
    have hvi : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => x.1.2.1)
        (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
          (encPair encNat encUnary)) encNat := by fun_prop
    have hvj : ComputableInPolyTime
        (fun x : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => x.1.2.2)
        (encPair (encPair (encPair encNat encNat) (encPair encNat encNat))
          (encPair encNat encUnary)) encNat := by fun_prop
    have hInner := ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hq2 hj) hvi hq1
    have hOuter := ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hq2 hi) hvj hInner
    convert hOuter using 1
    funext ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩
    simp only [decide_eq_true_eq]
  have hMap : ComputableInPolyTime
      (fun p : RotationCertificate × (ℕ × ℕ) => (certSwap p.1 p.2.1 p.2.2).successor)
      (encPair encRotationCertificate (encPair encNat encNat)) (encList encNat) := by
    convert ComputableInPolyTime.mapWith hBody hPar hZip using 1
    funext p
    rfl
  exact encRotationCertificate_mk_polyTime hMap

/-! ### Cofacial Edge Insertion at the Certificate Level -/

/-- Certificate update implementing `RotationSystem.insertEdge r h k` when `h ≠ k` (inserting
new dart `2m` right after `h.index` and `2m + 1` right after `k.index`). -/
@[expose] def insertEdgeCert (c : RotationCertificate) (ih ik : ℕ) : RotationCertificate :=
  let m2 := c.successor.length
  let sh := c.successor.getD ih 0
  let sk := c.successor.getD ik 0
  let pref := c.successor.zipIdx.map fun q =>
    if q.2 = ih then m2
    else if q.2 = ik then m2 + 1
    else q.1
  ⟨pref ++ [sh, sk]⟩

/-- Soundness of cofacial edge insertion at two distinct darts `h ≠ k` lying on the same face. -/
theorem verifyGenusZero_insertEdge {G : Graph} {c : RotationCertificate}
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hc : verifyGenusZero G c = true)
    (h k : Dart G) (hneq : h ≠ k)
    (hface : (decode G c (verifyGenusZero_eq_true_iff G c |>.mp hc).1).faceNext.SameCycle h k) :
    verifyGenusZero (cornerGraph h k) (insertEdgeCert c h.index k.index) = true := by
  obtain ⟨hrot, hgen⟩ := (verifyGenusZero_eq_true_iff G c).mp hc
  let r := decode G c hrot
  have hclen : c.successor.length = 2 * G.edges.length := length_of_verifyRotation hrot
  have hgenI : (r.insertEdge h k).NumericalGenusZero :=
    numericalGenusZero_insertEdge r hG hgen h k hface
  have hdeclI : ∀ v ∈ (cornerGraph h k).incidenceVertices, v ∈ (cornerGraph h k).vertices :=
    cornerGraph_endpoints_declared h k hG
  have hcert : ofRotation (r.insertEdge h k) = insertEdgeCert c h.index k.index := by
    rw [ofRotation_eq_iff]
    refine ⟨by simp [insertEdgeCert, cornerGraph, hclen]; omega, fun d => ?_⟩
    obtain ⟨x, rfl⟩ := (cornerDartEquiv h k).symm.surjective d
    rcases x with _ | _ | g
    · -- newCornerDart h k true (index 2m + 1)
      have hidx : ((cornerDartEquiv h k).symm none).index = 2 * G.edges.length + 1 := by
        simp [cornerDartEquiv, appendedDartEquiv, Dart.index]
      rw [hidx, List.getD_eq_getElem _ _ (by simp [insertEdgeCert, hclen])]
      simp only [insertEdgeCert]
      rw [List.getElem_append_right (by simp [hclen])]
      have h1 : 2 * G.edges.length + 1 - 2 * G.edges.length = 1 := by omega
      simp only [List.length_map, List.length_zipIdx, hclen, h1, List.getElem_cons_succ,
        List.getElem_cons_zero]
      have hrt : (r.insertEdge h k).rotate (newCornerDart h k true) =
          oldCornerDart h k (r.rotate k) := by
        apply (cornerDartEquiv h k).injective
        rw [rotate_insertEdge_new_true r h k, Equiv.Perm.Insertion.insertAfter_other r.rotate h k
          hneq.symm]
        simp [oldCornerDart]
      change c.successor.getD k.index 0 =
        ((r.insertEdge h k).rotate (newCornerDart h k true)).index
      rw [hrt, ← index_decode_rotate hrot k]
      simp [r, oldCornerDart, cornerDartEquiv, appendedDartEquiv, Dart.index]
    · -- newCornerDart h k false (index 2m)
      have hidx : ((cornerDartEquiv h k).symm (some none)).index = 2 * G.edges.length := by
        simp [cornerDartEquiv, appendedDartEquiv, Dart.index]
      rw [hidx, List.getD_eq_getElem _ _ (by simp [insertEdgeCert, hclen])]
      simp only [insertEdgeCert]
      rw [List.getElem_append_right (by simp [hclen])]
      simp only [List.length_map, List.length_zipIdx, hclen, Nat.sub_self, List.getElem_cons_zero]
      have hrt : (r.insertEdge h k).rotate (newCornerDart h k false) =
          oldCornerDart h k (r.rotate h) := by
        apply (cornerDartEquiv h k).injective
        have hne_none : (none : Option (Dart G)) ≠ some k := by simp
        simp [insertEdge, newCornerDart, oldCornerDart,
          Equiv.Perm.Insertion.insertAfter_other _ _ _ hne_none]
      change c.successor.getD h.index 0 =
        ((r.insertEdge h k).rotate (newCornerDart h k false)).index
      rw [hrt, ← index_decode_rotate hrot h]
      simp [r, oldCornerDart, cornerDartEquiv, appendedDartEquiv, Dart.index]
    · -- oldCornerDart h k g (index g.index)
      have hidx : ((cornerDartEquiv h k).symm (some (some g))).index = g.index := by
        simp [cornerDartEquiv, appendedDartEquiv, Dart.index]
      have hlt : g.index < 2 * G.edges.length := dart_index_lt g
      rw [hidx, List.getD_eq_getElem _ _ (by simp [insertEdgeCert, hclen]; omega)]
      simp only [insertEdgeCert]
      rw [List.getElem_append_left (by simp [hclen]; omega), List.getElem_map, List.getElem_zipIdx]
      simp only [Nat.zero_add, hclen]
      by_cases hgh : g = h
      · subst g
        rw [ite_eq_left rfl]
        change 2 * G.edges.length = ((r.insertEdge h k).rotate (oldCornerDart h k h)).index
        rw [rotate_insertEdge_at_left r h k hneq]
        simp [newCornerDart, cornerDartEquiv, appendedDartEquiv, Dart.index]
      · have hne1 : g.index ≠ h.index := fun hi =>
          hgh ((Dart.indexEquiv G).injective (Fin.ext hi))
        rw [ite_eq_right hne1]
        by_cases hgk : g = k
        · subst g
          rw [ite_eq_left rfl]
          change 2 * G.edges.length + 1 = ((r.insertEdge h k).rotate (oldCornerDart h k k)).index
          rw [rotate_insertEdge_at_right r h k]
          simp [newCornerDart, cornerDartEquiv, appendedDartEquiv, Dart.index]
        · have hne2 : g.index ≠ k.index := fun hi =>
            hgk ((Dart.indexEquiv G).injective (Fin.ext hi))
          rw [ite_eq_right hne2, ← List.getD_eq_getElem _ 0 (by rw [hclen]; exact hlt),
            ← index_decode_rotate hrot g]
          have hrt : (r.insertEdge h k).rotate (oldCornerDart h k g) =
              oldCornerDart h k (r.rotate g) := by
            apply (cornerDartEquiv h k).injective
            have h1 : (some g : Option (Dart G)) ≠ some k := fun e => hgk (Option.some.inj e)
            simp only [insertEdge, oldCornerDart, Equiv.permCongr_apply, Equiv.symm_symm,
              Equiv.apply_symm_apply]
            rw [Equiv.Perm.Insertion.insertAfter_other _ _ _ h1,
              Equiv.Perm.Insertion.insertAfter_other r.rotate h g hgh]
          change ((decode G c hrot).rotate g).index =
            ((r.insertEdge h k).rotate (oldCornerDart h k g)).index
          rw [hrt]
          simp [r, oldCornerDart, cornerDartEquiv, appendedDartEquiv, Dart.index]
  rw [← hcert]
  exact verifyGenusZero_ofRotation (r.insertEdge h k) hdeclI hgenI

/-! ### Planar Edge Subdivision with a Pendant Pin -/

/-- Subdivide edge `e` (`(u, v)`) of `G` into `(u, w)` (at index `e`) and `(w, v)` (appended),
and attach a pendant pin edge `(w, p)` (appended). -/
@[expose] def subdivideEdgeWithPinGraph (G : Graph) (e w p : ℕ) : Graph :=
  let uv := G.edges.getD e (0, 0)
  let es' := G.edges.zipIdx.map fun q => if q.2 = e then (uv.1, w) else q.1
  ⟨G.vertices ++ [w, p], es' ++ [(w, uv.2), (w, p)]⟩

@[simp] theorem subdivideEdgeWithPinGraph_vertices (G : Graph) (e w p : ℕ) :
    (subdivideEdgeWithPinGraph G e w p).vertices = G.vertices ++ [w, p] := rfl

theorem subdivideEdgeWithPinGraph_edges (G : Graph) (e w p : ℕ) :
    (subdivideEdgeWithPinGraph G e w p).edges =
      (G.edges.zipIdx.map fun q => if q.2 = e then ((G.edges.getD e (0, 0)).1, w) else q.1) ++
        [(w, (G.edges.getD e (0, 0)).2), (w, p)] := rfl

/-- Rotation certificate update for `subdivideEdgeWithPinGraph G e w p`. -/
@[expose] def subdivideEdgeWithPinCert (c : RotationCertificate) (e : ℕ) : RotationCertificate :=
  let m2 := c.successor.length
  let dv := 2 * e + 1
  let nextv := c.successor.getD dv 0
  let pref := c.successor.zipIdx.map fun q =>
    if q.2 = dv then m2
    else if q.1 = dv then m2 + 1
    else q.1
  ⟨pref ++ [m2 + 2, if nextv = dv then m2 + 1 else nextv, dv, m2 + 3]⟩

theorem subdivideEdgeWithPinCert_successor (c : RotationCertificate) (e : ℕ) :
    (subdivideEdgeWithPinCert c e).successor =
      (c.successor.zipIdx.map fun q =>
        if q.2 = 2 * e + 1 then c.successor.length
        else if q.1 = 2 * e + 1 then c.successor.length + 1
        else q.1) ++
        [c.successor.length + 2,
          if c.successor.getD (2 * e + 1) 0 = 2 * e + 1 then c.successor.length + 1
          else c.successor.getD (2 * e + 1) 0,
          2 * e + 1, c.successor.length + 3] := rfl

theorem length_subdivideEdgeWithPinCert (c : RotationCertificate) (e : ℕ) :
    (subdivideEdgeWithPinCert c e).successor.length = c.successor.length + 4 := by
  simp [subdivideEdgeWithPinCert]

/-- Soundness of planar edge subdivision with a pendant pin, proved directly via
`Lifting.numericalGenusZero_of_faceEven_lifts` (valid even for self-loops and parallel edges). -/
theorem verifyGenusZero_subdivideEdgeWithPin {G : Graph} {c : RotationCertificate}
    {e w p : ℕ} (he : e < G.edges.length)
    (hw : w ∉ G.vertices) (hp : p ∉ G.vertices) (hwp : w ≠ p)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (hc : verifyGenusZero G c = true) :
    verifyGenusZero (subdivideEdgeWithPinGraph G e w p) (subdivideEdgeWithPinCert c e) = true := by
  obtain ⟨hrot, hgen⟩ := (verifyGenusZero_eq_true_iff G c).mp hc
  let r := decode G c hrot
  let G' := subdivideEdgeWithPinGraph G e w p
  let m := G.edges.length
  have hm' : G'.edges.length = m + 2 := by simp [G', subdivideEdgeWithPinGraph, m]
  have hG'decl : ∀ v ∈ G'.incidenceVertices, v ∈ G'.vertices := by
    rw [endpointsDeclared_iff] at hG ⊢
    intro ed hed
    simp only [G', subdivideEdgeWithPinGraph, List.mem_append, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hed ⊢
    rcases hed with ⟨q, hq, rfl⟩ | (rfl | rfl)
    · split_ifs
      · have huv := hG (G.edges[e]) (List.getElem_mem he)
        rw [List.getD_eq_getElem _ _ he]
        exact ⟨Or.inl huv.1, Or.inr (Or.inl rfl)⟩
      · have hqm : q.1 ∈ G.edges := by
          obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.mp hq
          have hi' : i < G.edges.length := by simpa using hi
          have h1 : q.1 = G.edges[i] := by
            have := congrArg Prod.fst hqi.symm; simpa using this
          rw [h1]; exact List.getElem_mem hi'
        exact ⟨Or.inl (hG q.1 hqm).1, Or.inl (hG q.1 hqm).2⟩
    · have huv := hG (G.edges[e]) (List.getElem_mem he)
      rw [List.getD_eq_getElem _ _ he]
      exact ⟨Or.inr (Or.inl rfl), Or.inl huv.2⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  let dOld (d : Dart G) : Dart G' := (⟨d.1.val, by rw [hm']; omega⟩, d.2)
  let d1F : Dart G' := (⟨m, by rw [hm']; omega⟩, false)
  let d1T : Dart G' := (⟨m, by rw [hm']; omega⟩, true)
  let d2F : Dart G' := (⟨m + 1, by rw [hm']; omega⟩, false)
  let d2T : Dart G' := (⟨m + 1, by rw [hm']; omega⟩, true)
  let dvG : Dart G := (⟨e, he⟩, true)
  let duG : Dart G := (⟨e, he⟩, false)
  have hv_dOld : ∀ d : Dart G, (dOld d).vertex = if d = dvG then w else d.vertex := by
    rintro ⟨⟨i, hi⟩, b⟩
    change (if b then (G'.edges.getD i (0, 0)).2 else (G'.edges.getD i (0, 0)).1) = _
    have hi' : i < G'.edges.length := by rw [hm']; omega
    rw [List.getD_eq_getElem _ _ hi']
    simp only [G', subdivideEdgeWithPinGraph]
    rw [List.getElem_append_left (by simp only [List.length_map, List.length_zipIdx]; exact hi),
      List.getElem_map, List.getElem_zipIdx]
    simp only [Nat.zero_add]
    by_cases hie : i = e
    · subst hie
      rw [ite_eq_left rfl, List.getD_eq_getElem _ _ he]
      cases b
      · have hne : (⟨i, hi⟩, false) ≠ dvG := by simp [dvG]
        rw [ite_eq_right hne]
        change G.edges[i].1 = (G.edges.getD i (0, 0)).1
        rw [List.getD_eq_getElem _ _ hi]
      · simp [dvG]
    · rw [ite_eq_right hie]
      have hne : (⟨i, hi⟩, b) ≠ dvG := by
        intro h; exact hie (congrArg (fun x : Dart G => x.1.val) h)
      rw [ite_eq_right hne]
      change (if b then G.edges[i].2 else G.edges[i].1) =
        (if b then (G.edges.getD i (0, 0)).2 else (G.edges.getD i (0, 0)).1)
      rw [List.getD_eq_getElem _ _ hi]
  have hv_d1F : d1F.vertex = w := by
    change (G'.edges.getD m (0, 0)).1 = w
    rw [List.getD_eq_getElem _ _ (by rw [hm']; omega)]
    simp [G', subdivideEdgeWithPinGraph, m]
  have hv_d1T : d1T.vertex = dvG.vertex := by
    change (G'.edges.getD m (0, 0)).2 = (G.edges.getD e (0, 0)).2
    rw [List.getD_eq_getElem _ _ (by rw [hm']; omega)]
    simp [G', subdivideEdgeWithPinGraph, m]
  have hv_d2F : d2F.vertex = w := by
    change (G'.edges.getD (m + 1) (0, 0)).1 = w
    rw [List.getD_eq_getElem _ _ (by rw [hm']; omega)]
    simp [G', subdivideEdgeWithPinGraph, m]
  have hv_d2T : d2T.vertex = p := by
    change (G'.edges.getD (m + 1) (0, 0)).2 = p
    rw [List.getD_eq_getElem _ _ (by rw [hm']; omega)]
    simp [G', subdivideEdgeWithPinGraph, m]
  let mapG (d : Dart G) : Dart G' := if d = dvG then d1T else dOld d
  have hmapG_vert : ∀ d : Dart G, (mapG d).vertex = d.vertex := by
    intro d; simp only [mapG]; split_ifs with h
    · subst h; exact hv_d1T
    · rw [hv_dOld, ite_eq_right h]
  let splitEquiv : Dart G ⊕ Fin 4 ≃ Dart G' :=
    { toFun := fun x => match x with
        | .inl d => mapG d
        | .inr 0 => dOld dvG
        | .inr 1 => d1F
        | .inr 2 => d2F
        | .inr 3 => d2T
      invFun := fun d =>
        if h : d.1.val < m then
          if (⟨d.1.val, h⟩, d.2) = dvG then .inr 0 else .inl (⟨d.1.val, h⟩, d.2)
        else if d.1.val = m then
          if d.2 then .inl dvG else .inr 1
        else
          if d.2 then .inr 3 else .inr 2
      left_inv := fun x => by
        rcases x with d | i
        · by_cases h : d = dvG
          · subst h; simp [mapG, d1T, m]
          · simp [mapG, h, dOld, d.1.isLt, m]
        · fin_cases i <;> dsimp only
          · simp [dOld, dvG, he, m]
          · simp [d1F, m]
          · simp [d2F, m]
          · simp [d2T, m]
      right_inv := fun d => by
        rcases d with ⟨⟨i, hi⟩, b⟩
        by_cases hlt : i < m
        · simp only [hlt, ↓reduceDIte]
          by_cases hdv : (⟨i, hlt⟩, b) = dvG
          · simp only [hdv, ↓reduceIte]
            have hi_e : i = e := congrArg (fun x : Dart G => x.1.val) hdv
            have hb_t : b = true := congrArg Prod.snd hdv
            subst hi_e; subst hb_t; rfl
          · simp [hdv, mapG, dOld]
        · have hlt2 : i < m + 2 := by rw [← hm']; exact hi
          by_cases hm_eq : i = m
          · subst hm_eq
            cases b <;> simp [mapG, d1T, d1F]
          · have hm1 : i = m + 1 := by omega
            subst hm1
            cases b <;> simp [hlt, d2F, d2T] }
  let rotFin : Equiv.Perm (Fin 4) :=
    Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2
  let rotSum : Equiv.Perm (Dart G ⊕ Fin 4) :=
    Equiv.sumCongr r.rotate rotFin
  have hrotSum_fin : ∀ i : Fin 4,
      rotFin i = match i with | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3 := by
    intro i; fin_cases i <;> decide
  have hrotFin_sc : ∀ i j : Fin 4, rotFin.SameCycle i j ↔ (i = 3 ↔ j = 3) := by
    intro i j
    constructor
    · rintro ⟨k, hk⟩
      have h3 : ∀ z : ℤ, (rotFin ^ z) 3 = 3 := fun z => by
        induction z using Int.induction_on with
        | zero => rfl
        | succ n ih =>
            rw [zpow_add, Equiv.Perm.mul_apply, zpow_one, hrotSum_fin 3, ih]
        | pred n ih =>
            rw [zpow_sub, Equiv.Perm.mul_apply, zpow_one,
              show rotFin⁻¹ 3 = 3 from (Equiv.symm_apply_eq _).mpr (hrotSum_fin 3).symm, ih]
      constructor
      · rintro rfl; exact ((h3 k).symm.trans hk).symm
      · intro hj; subst hj
        have : (rotFin ^ (-k)) 3 = i := by
          rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
        exact ((h3 (-k)).symm.trans this).symm
    · intro h
      fin_cases i <;> fin_cases j <;> dsimp only at h ⊢
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exfalso; exact absurd (h.mpr rfl) (by decide)
      · exact ⟨2, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨1, by decide⟩
      · exfalso; exact absurd (h.mpr rfl) (by decide)
      · exact ⟨1, by decide⟩
      · exact ⟨2, by decide⟩
      · exact ⟨0, by decide⟩
      · exfalso; exact absurd (h.mpr rfl) (by decide)
      · exfalso; exact absurd (h.mp rfl) (by decide)
      · exfalso; exact absurd (h.mp rfl) (by decide)
      · exfalso; exact absurd (h.mp rfl) (by decide)
      · exact ⟨0, by decide⟩
  let r' : RotationSystem G' :=
    { rotate := splitEquiv.permCongr rotSum
      sameCycle_iff := by
        intro a b
        obtain ⟨x, rfl⟩ := splitEquiv.surjective a
        obtain ⟨y, rfl⟩ := splitEquiv.surjective b
        rw [Equiv.Perm.sameCycle_equiv_iff splitEquiv rotSum (splitEquiv.permCongr rotSum)
          (fun z => by simp)]
        have hvert_w : ∀ z : Dart G, (mapG z).vertex ≠ w := fun z h => by
          rw [hmapG_vert] at h; exact hw (h ▸ RotationSystem.vertex_mem hG z)
        have hvert_p : ∀ z : Dart G, (mapG z).vertex ≠ p := fun z h => by
          rw [hmapG_vert] at h; exact hp (h ▸ RotationSystem.vertex_mem hG z)
        cases x with
        | inl gx =>
            cases y with
            | inl gy =>
                simp only [rotSum, Equiv.Perm.sameCycle_sumCongr_iff, r.sameCycle_iff,
                  splitEquiv, Equiv.coe_fn_mk, hmapG_vert]
            | inr jy =>
                simp only [rotSum, Equiv.Perm.sameCycle_sumCongr_iff, false_iff]
                fin_cases jy <;> dsimp only
                · exact fun h => hvert_w gx (by simpa [splitEquiv, hv_dOld] using h)
                · exact fun h => hvert_w gx (by simpa [splitEquiv, hv_d1F] using h)
                · exact fun h => hvert_w gx (by simpa [splitEquiv, hv_d2F] using h)
                · exact fun h => hvert_p gx (by simpa [splitEquiv, hv_d2T] using h)
        | inr jx =>
            cases y with
            | inl gy =>
                simp only [rotSum, Equiv.Perm.sameCycle_sumCongr_iff, false_iff]
                fin_cases jx <;> dsimp only
                · exact fun h => hvert_w gy (by simpa [splitEquiv, hv_dOld] using h.symm)
                · exact fun h => hvert_w gy (by simpa [splitEquiv, hv_d1F] using h.symm)
                · exact fun h => hvert_w gy (by simpa [splitEquiv, hv_d2F] using h.symm)
                · exact fun h => hvert_p gy (by simpa [splitEquiv, hv_d2T] using h.symm)
            | inr jy =>
                simp only [rotSum, Equiv.Perm.sameCycle_sumCongr_iff, hrotFin_sc]
                fin_cases jx <;> fin_cases jy <;> dsimp only <;>
                  simp [splitEquiv, hv_dOld, hv_d1F, hv_d2F, hv_d2T, hwp, hwp.symm] }
  -- Verify ofRotation r' = subdivideEdgeWithPinCert c e
  have hcert : ofRotation r' = subdivideEdgeWithPinCert c e := by
    have hclen : c.successor.length = 2 * m := length_of_verifyRotation hrot
    rw [ofRotation_eq_iff]
    refine ⟨by simp [subdivideEdgeWithPinCert, hclen, hm']; omega, fun d => ?_⟩
    obtain ⟨x, rfl⟩ := splitEquiv.surjective d
    have hrot_apply : r'.rotate (splitEquiv x) = splitEquiv (rotSum x) := by simp [r']
    rw [hrot_apply]
    cases x with
    | inl g =>
        by_cases hgd : g = dvG
        · subst g
          have hidx : (splitEquiv (.inl dvG)).index = 2 * m + 1 := by
            simp [splitEquiv, mapG, d1T, Dart.index]
          have hrot_g := index_decode_rotate hrot dvG
          have hget : (subdivideEdgeWithPinCert c e).successor.getD (2 * m + 1) 0 =
              if c.successor.getD (2 * e + 1) 0 = 2 * e + 1 then 2 * m + 1
              else c.successor.getD (2 * e + 1) 0 := by
            unfold subdivideEdgeWithPinCert
            dsimp only
            rw [List.getD_eq_getElem _ _ (by simp [hclen]),
              List.getElem_append_right (by simp [hclen])]
            have h1 : 2 * m + 1 - 2 * m = 1 := by omega
            simp [hclen, h1]
          rw [hidx, hget]
          simp only [rotSum, Equiv.sumCongr_apply, Sum.map_inl, splitEquiv, Equiv.coe_fn_mk]
          have hdvIdx : dvG.index = 2 * e + 1 := by simp [dvG, Dart.index]
          rw [← hdvIdx, ← hrot_g]
          change (if (r.rotate dvG).index = dvG.index then 2 * m + 1 else (r.rotate dvG).index) = _
          by_cases hfix : r.rotate dvG = dvG
          · rw [hfix, ite_eq_left rfl]; simp [mapG, d1T, Dart.index]
          · have hne : (r.rotate dvG).index ≠ dvG.index := fun hi =>
              hfix ((Dart.indexEquiv G).injective (Fin.ext hi))
            rw [ite_eq_right hne]; simp [mapG, hfix, dOld, Dart.index]
        · have hidx : (splitEquiv (.inl g)).index = g.index := by
            simp [splitEquiv, mapG, hgd, dOld, Dart.index]
          have hlt : g.index < 2 * m := dart_index_lt g
          have hne_dv : g.index ≠ 2 * e + 1 := fun hi =>
            hgd ((Dart.indexEquiv G).injective (Fin.ext (by
              change g.index = dvG.index; simpa [dvG, Dart.index] using hi)))
          have hget : (subdivideEdgeWithPinCert c e).successor.getD g.index 0 =
              if c.successor.getD g.index 0 = 2 * e + 1 then 2 * m + 1
              else c.successor.getD g.index 0 := by
            rw [List.getD_eq_getElem _ _ (by simp [subdivideEdgeWithPinCert, hclen]; omega)]
            simp only [subdivideEdgeWithPinCert]
            rw [List.getElem_append_left (by simp [hclen]; omega), List.getElem_map,
              List.getElem_zipIdx]
            simp only [Nat.zero_add, hne_dv, ↓reduceIte, hclen]
            rw [← List.getD_eq_getElem _ 0 (by rw [hclen]; exact hlt)]
          rw [hidx, hget, ← index_decode_rotate hrot g]
          change (if (r.rotate g).index = 2 * e + 1 then 2 * m + 1 else (r.rotate g).index) = _
          simp only [rotSum, Equiv.sumCongr_apply, Sum.map_inl, splitEquiv, Equiv.coe_fn_mk]
          by_cases hrg : r.rotate g = dvG
          · rw [hrg]; simp [dvG, mapG, d1T, Dart.index]
          · have hne : (r.rotate g).index ≠ 2 * e + 1 := fun hi =>
              hrg ((Dart.indexEquiv G).injective (Fin.ext (by
                change (r.rotate g).index = dvG.index; simpa [dvG, Dart.index] using hi)))
            rw [ite_eq_right hne]; simp [mapG, hrg, dOld, Dart.index]
    | inr j =>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · have hidx : (splitEquiv (.inr 0)).index = 2 * e + 1 := by
            simp [splitEquiv, dOld, dvG, Dart.index]
          rw [hidx]; unfold subdivideEdgeWithPinCert; dsimp only
          rw [List.getD_eq_getElem _ _ (by simp [hclen]; omega),
            List.getElem_append_left (by simp [hclen]; omega), List.getElem_map,
            List.getElem_zipIdx]
          simp [hclen, rotSum, hrotSum_fin, splitEquiv, d1F, Dart.index]
        · have hidx : (splitEquiv (.inr 1)).index = 2 * m := by
            simp [splitEquiv, d1F, Dart.index]
          rw [hidx]; unfold subdivideEdgeWithPinCert; dsimp only
          rw [List.getD_eq_getElem _ _ (by simp [hclen]),
            List.getElem_append_right (by simp [hclen])]
          simp [hclen, rotSum, hrotSum_fin, splitEquiv, d2F, Dart.index]; omega
        · have hidx : (splitEquiv (.inr 2)).index = 2 * m + 2 := by
            simp [splitEquiv, d2F, Dart.index]; omega
          rw [hidx]; unfold subdivideEdgeWithPinCert; dsimp only
          rw [List.getD_eq_getElem _ _ (by simp [hclen]),
            List.getElem_append_right (by simp [hclen])]
          have h2 : 2 * m + 2 - 2 * m = 2 := by omega
          simp [hclen, h2, rotSum, hrotSum_fin, splitEquiv, dOld, dvG, Dart.index]
        · have hidx : (splitEquiv (.inr 3)).index = 2 * m + 3 := by
            simp [splitEquiv, d2T, Dart.index]; omega
          rw [hidx]; unfold subdivideEdgeWithPinCert; dsimp only
          rw [List.getD_eq_getElem _ _ (by simp [hclen]),
            List.getElem_append_right (by simp [hclen])]
          have h3 : 2 * m + 3 - 2 * m = 3 := by omega
          simp [hclen, h3, rotSum, hrotSum_fin, splitEquiv, d2T, Dart.index]; omega
  -- Prove r'.NumericalGenusZero via Lifting.numericalGenusZero_of_faceEven_lifts
  rw [← hcert]
  refine verifyGenusZero_ofRotation r' hG'decl ?_
  refine numericalGenusZero_of_faceEven_lifts r' hG'decl ?_
  intro x hx
  let ie : Fin G'.edges.length := ⟨e, by rw [hm']; omega⟩
  let i1 : Fin G'.edges.length := ⟨m, by rw [hm']; omega⟩
  let i2 : Fin G'.edges.length := ⟨m + 1, by rw [hm']; omega⟩
  let x0 : Fin G.edges.length → Bool := fun i =>
    if i.val = e then x ie ^^ x i1 else x ⟨i.val, by rw [hm']; omega⟩
  have hrot_inv_inl : ∀ g : Dart G,
      r'.rotate.symm (splitEquiv (.inl g)) = splitEquiv (.inl (r.rotate.symm g)) := by
    intro g
    apply r'.rotate.injective
    rw [Equiv.apply_symm_apply]
    symm
    simp [r', rotSum]
  have hfn_old : ∀ d : Dart G, d ≠ duG → d ≠ dvG →
      r'.faceNext (mapG d) = mapG (r.faceNext d) := by
    intro d hdu hdv
    have hrev : (mapG d).reverse = mapG d.reverse := by
      have hdr : d.reverse ≠ dvG := fun h =>
        hdu (by have := congrArg Dart.reverse h; simpa [duG, dvG, Dart.reverse] using this)
      simp only [mapG, ite_eq_right hdv, ite_eq_right hdr]
      rfl
    change r'.rotate.symm (mapG d).reverse = _
    rw [hrev]
    exact hrot_inv_inl d.reverse
  have hfn_du1 : r'.faceNext (mapG duG) = d2F := by
    have hrev : (mapG duG).reverse = dOld dvG := by
      have hne : duG ≠ dvG := by simp [duG, dvG]
      simp [mapG, hne, dOld, duG, dvG, Dart.reverse]
    change r'.rotate.symm (mapG duG).reverse = d2F
    rw [hrev]
    apply r'.rotate.injective; rw [Equiv.apply_symm_apply]; symm
    change r'.rotate (splitEquiv (.inr 2)) = splitEquiv (.inr 0)
    simp [r', rotSum, hrotSum_fin]
  have hfn_d2F : r'.faceNext d2F = d2T := by
    change r'.rotate.symm d2F.reverse = d2T
    have hrev : d2F.reverse = d2T := rfl
    rw [hrev]
    apply r'.rotate.injective; rw [Equiv.apply_symm_apply]; symm
    change r'.rotate (splitEquiv (.inr 3)) = splitEquiv (.inr 3)
    simp [r', rotSum, hrotSum_fin]
  have hfn_d2T : r'.faceNext d2T = d1F := by
    change r'.rotate.symm d2T.reverse = d1F
    have hrev : d2T.reverse = d2F := rfl
    rw [hrev]
    apply r'.rotate.injective; rw [Equiv.apply_symm_apply]; symm
    change r'.rotate (splitEquiv (.inr 1)) = splitEquiv (.inr 2)
    simp [r', rotSum, hrotSum_fin]
  have hfn_d1F : r'.faceNext d1F = mapG (r.faceNext duG) := by
    change r'.rotate.symm d1F.reverse = mapG (r.rotate.symm dvG)
    have hrev : d1F.reverse = splitEquiv (.inl dvG) := by
      simp [splitEquiv, mapG, d1F, d1T, Dart.reverse]
    rw [hrev]
    exact hrot_inv_inl dvG
  have hfn_dv1 : r'.faceNext (mapG dvG) = dOld dvG := by
    have hrev : (mapG dvG).reverse = d1F := by simp [mapG, d1T, d1F, Dart.reverse]
    change r'.rotate.symm (mapG dvG).reverse = dOld dvG
    rw [hrev]
    apply r'.rotate.injective; rw [Equiv.apply_symm_apply]; symm
    change r'.rotate (splitEquiv (.inr 0)) = splitEquiv (.inr 1)
    simp [r', rotSum, hrotSum_fin]
  have hfn_dOldv : r'.faceNext (dOld dvG) = mapG (r.faceNext dvG) := by
    have hrev : (dOld dvG).reverse = splitEquiv (.inl duG) := by
      have hne : duG ≠ dvG := by simp [duG, dvG]
      simp [splitEquiv, mapG, hne, dOld, duG, dvG, Dart.reverse]
    change r'.rotate.symm (dOld dvG).reverse = mapG (r.rotate.symm duG)
    rw [hrev]
    exact hrot_inv_inl duG
  have hsc_fwd : ∀ a b : Dart G, r.faceNext.SameCycle a b →
      r'.faceNext.SameCycle (mapG a) (mapG b) := by
    intro a b hab
    obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
    clear hab
    rw [← Equiv.Perm.iterate_eq_pow]
    induction n with
    | zero => exact .rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ih.trans ?_
        set d := r.faceNext^[n] a
        by_cases hdu : d = duG
        · rw [hdu]
          exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
            rw [hfn_du1]
            exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
              rw [hfn_d2F]
              exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
                rw [hfn_d2T]
                exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
                  rw [hfn_d1F]
        · by_cases hdv : d = dvG
          · rw [hdv]
            exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
              rw [hfn_dv1]
              exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
                rw [hfn_dOldv]
          · rw [← hfn_old d hdu hdv]
            exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
  let backG : Dart G' → Dart G := fun d =>
    match splitEquiv.symm d with
    | .inl g => g
    | .inr 0 => dvG
    | .inr _ => duG
  have hback_sc : ∀ d : Dart G', r'.faceNext.SameCycle (mapG (backG d)) d := by
    intro d
    obtain ⟨x, rfl⟩ := splitEquiv.surjective d
    simp only [backG, Equiv.symm_apply_apply]
    cases x with
    | inl g => exact .rfl
    | inr j =>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · change r'.faceNext.SameCycle (mapG dvG) (dOld dvG)
          rw [← hfn_dv1]; exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
        · change r'.faceNext.SameCycle (mapG duG) d1F
          exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
            rw [hfn_du1]
            exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
              rw [hfn_d2F]
              exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
                rw [hfn_d2T]
        · change r'.faceNext.SameCycle (mapG duG) d2F
          rw [← hfn_du1]; exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
        · change r'.faceNext.SameCycle (mapG duG) d2T
          exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
            rw [hfn_du1]
            exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
              rw [hfn_d2F]
  have hback_step : ∀ d : Dart G', r.faceNext.SameCycle (backG d) (backG (r'.faceNext d)) := by
    intro d
    obtain ⟨x, rfl⟩ := splitEquiv.surjective d
    cases x with
    | inl g =>
        have hb : backG (splitEquiv (.inl g)) = g := by simp [backG]
        rw [hb]
        by_cases hdu : g = duG
        · subst g; change r.faceNext.SameCycle duG (backG (r'.faceNext (mapG duG)))
          rw [hfn_du1]
          simp only [backG, show d2F = splitEquiv (.inr 2) from rfl, Equiv.symm_apply_apply]
          exact .rfl
        · by_cases hdv : g = dvG
          · subst g; change r.faceNext.SameCycle dvG (backG (r'.faceNext (mapG dvG)))
            rw [hfn_dv1]
            simp only [backG, show dOld dvG = splitEquiv (.inr 0) from rfl, Equiv.symm_apply_apply]
            exact .rfl
          · change r.faceNext.SameCycle g (backG (r'.faceNext (mapG g)))
            rw [hfn_old g hdu hdv]
            simp only [backG, show mapG (r.faceNext g) = splitEquiv (.inl (r.faceNext g)) from rfl,
              Equiv.symm_apply_apply]
            exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
    | inr j =>
        rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
        · simp only [backG, Equiv.symm_apply_apply]
          change r.faceNext.SameCycle dvG (backG (r'.faceNext (dOld dvG)))
          rw [hfn_dOldv]
          simp only [backG,
            show mapG (r.faceNext dvG) = splitEquiv (.inl (r.faceNext dvG)) from rfl,
            Equiv.symm_apply_apply]
          exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
        · simp only [backG, Equiv.symm_apply_apply]
          change r.faceNext.SameCycle duG (backG (r'.faceNext d1F))
          rw [hfn_d1F]
          simp only [backG,
            show mapG (r.faceNext duG) = splitEquiv (.inl (r.faceNext duG)) from rfl,
            Equiv.symm_apply_apply]
          exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
        · simp only [backG, Equiv.symm_apply_apply]
          change r.faceNext.SameCycle duG (backG (r'.faceNext d2F))
          rw [hfn_d2F]
          simp only [backG, show d2T = splitEquiv (.inr 3) from rfl, Equiv.symm_apply_apply]
          exact .rfl
        · simp only [backG, Equiv.symm_apply_apply]
          change r.faceNext.SameCycle duG (backG (r'.faceNext d2T))
          rw [hfn_d2T]
          simp only [backG, show d1F = splitEquiv (.inr 1) from rfl, Equiv.symm_apply_apply]
          exact .rfl
  have hsc_iff : ∀ a : Dart G, ∀ d : Dart G',
      r'.faceNext.SameCycle (mapG a) d ↔ r.faceNext.SameCycle a (backG d) := by
    intro a d
    constructor
    · intro h
      have hback_all : ∀ n, r.faceNext.SameCycle (backG (mapG a))
          (backG (r'.faceNext^[n] (mapG a))) := by
        intro n
        induction n with
        | zero => exact .rfl
        | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hback_step _)
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      clear h
      rw [← Equiv.Perm.iterate_eq_pow]
      simpa [backG, show mapG a = splitEquiv (.inl a) from rfl] using hback_all n
    · intro h
      exact (hsc_fwd a (backG d) h).trans (hback_sc d)
  have hx0_even : r.FaceEven x0 := by
    rw [faceEven_iff_dart]
    intro d
    have hfp := hx (Quotient.mk _ (mapG d))
    rw [faceParity_mk, parityOn_eq_sum, Finset.sum_filter] at hfp ⊢
    rw [← hfp, ← Equiv.sum_comp splitEquiv, Fintype.sum_sum_type]
    have hLeft : (∑ g : Dart G,
          if r'.faceNext.SameCycle (mapG d) (splitEquiv (.inl g)) then x (splitEquiv (.inl g)).1
          else (0 : Bool)) =
        ∑ g : Dart G,
          if r.faceNext.SameCycle d g then x (mapG g).1 else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      have hsc : r'.faceNext.SameCycle (mapG d) (mapG g) ↔ r.faceNext.SameCycle d g := by
        rw [hsc_iff d (mapG g)]; simp [backG, show mapG g = splitEquiv (.inl g) from rfl]
      change (if r'.faceNext.SameCycle (mapG d) (mapG g) then x (mapG g).1 else 0) = _
      simp only [hsc]
    have hRight : (∑ j : Fin 4,
          if r'.faceNext.SameCycle (mapG d) (splitEquiv (.inr j)) then x (splitEquiv (.inr j)).1
          else (0 : Bool)) =
        (if r.faceNext.SameCycle d dvG then x ie else 0) +
          (if r.faceNext.SameCycle d duG then x i1 else 0) := by
      simp only [Fin.sum_univ_four, hsc_iff, backG, Equiv.symm_apply_apply]
      have h0 : (splitEquiv (.inr 0)).1 = ie := rfl
      have h1 : (splitEquiv (.inr 1)).1 = i1 := rfl
      have h2 : (splitEquiv (.inr 2)).1 = i2 := rfl
      have h3 : (splitEquiv (.inr 3)).1 = i2 := rfl
      rw [h0, h1, h2, h3]
      have hadd : ∀ a b c : Bool, a + b + c + c = a + b := fun a b c => by
        cases a <;> cases b <;> cases c <;> rfl
      exact hadd _ _ _
    rw [hLeft, hRight]
    have hdiff : ∀ g : Dart G,
        (if r.faceNext.SameCycle d g then x0 g.1 else (0 : Bool)) =
        (if r.faceNext.SameCycle d g then x (mapG g).1 else 0) +
          (if g = dvG then (if r.faceNext.SameCycle d dvG then x ie else 0) else 0) +
          (if g = duG then (if r.faceNext.SameCycle d duG then x i1 else 0) else 0) := by
      intro g
      by_cases hdv : g = dvG
      · subst g
        have hne : dvG ≠ duG := by simp [dvG, duG]
        have hx0v : x0 dvG.1 = (x ie ^^ x i1) := by simp [x0, dvG]
        have hmv : (mapG dvG).1 = i1 := by simp [mapG, d1T, i1]
        rw [ite_eq_left rfl, ite_eq_right hne, hx0v, hmv, add_zero]
        by_cases hsc : r.faceNext.SameCycle d dvG
        · simp [hsc, Bool.add_eq_xor, Bool.xor_comm]
        · simp [hsc]
      · by_cases hdu : g = duG
        · subst g
          have hx0u : x0 duG.1 = (x ie ^^ x i1) := by simp [x0, duG]
          have hmu : (mapG duG).1 = ie := by simp [mapG, hdv, dOld, duG, ie]
          rw [ite_eq_right hdv, ite_eq_left rfl, hx0u, hmu, add_zero]
          by_cases hsc : r.faceNext.SameCycle d duG
          · simp [hsc, Bool.add_eq_xor]
          · simp [hsc]
        · have hne_e : g.1.val ≠ e := by
            intro heq
            rcases g with ⟨⟨ig, hig⟩, bg⟩
            simp only at heq; subst heq
            cases bg
            · exact hdu rfl
            · exact hdv rfl
          have hx0g : x0 g.1 = x (mapG g).1 := by simp [x0, hne_e, mapG, hdv, dOld]
          rw [ite_eq_right hdv, ite_eq_right hdu, hx0g, add_zero, add_zero]
    simp only [hdiff, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [add_assoc]
  obtain ⟨spin, hspin⟩ := exists_vertexSpins_of_faceEven r hG hgen x0 hx0_even
  let sw : Bool := spin duG.vertex ^^ x ie
  let sp : Bool := sw ^^ x i2
  let spin' : ℕ → Bool := fun v => if v = w then sw else if v = p then sp else spin v
  refine ⟨spin', funext fun i => ?_⟩
  have hspin_old : ∀ v ∈ G.vertices, spin' v = spin v := fun v hv => by
    have hvw : v ≠ w := fun h => hw (h ▸ hv)
    have hvp : v ≠ p := fun h => hp (h ▸ hv)
    simp [spin', hvw, hvp]
  have hspin_w : spin' w = sw := by simp [spin']
  have hspin_p : spin' p = sp := by simp [spin', hwp.symm]
  have hu_mem : duG.vertex ∈ G.vertices := RotationSystem.vertex_mem hG duG
  have hv_mem : dvG.vertex ∈ G.vertices := RotationSystem.vertex_mem hG dvG
  have hgrad_e : (spin duG.vertex ^^ spin dvG.vertex) = (x ie ^^ x i1) := by
    have h := congrFun hspin ⟨e, he⟩
    simpa [edgeGradient, x0, duG, dvG] using h
  by_cases hlt : i.val < m
  · by_cases hie : i.val = e
    · have hi_eq : i = ie := Fin.ext hie
      subst hi_eq
      change (spin' (dOld duG).vertex ^^ spin' (dOld dvG).vertex) = x ie
      have hne : duG ≠ dvG := by simp [duG, dvG]
      rw [hv_dOld duG, ite_eq_right hne, hv_dOld dvG, ite_eq_left rfl, hspin_old _ hu_mem, hspin_w]
      dsimp only [sw]
      cases spin duG.vertex <;> cases x ie <;> rfl
    · have hne_f : (⟨i.val, hlt⟩, false) ≠ dvG := fun h =>
        hie (congrArg (fun d : Dart G => d.1.val) h)
      have hne_t : (⟨i.val, hlt⟩, true) ≠ dvG := fun h =>
        hie (congrArg (fun d : Dart G => d.1.val) h)
      change (spin' (dOld (⟨i.val, hlt⟩, false)).vertex ^^
        spin' (dOld (⟨i.val, hlt⟩, true)).vertex) = x i
      rw [hv_dOld _, ite_eq_right hne_f, hv_dOld _, ite_eq_right hne_t,
        hspin_old _ (RotationSystem.vertex_mem hG _),
        hspin_old _ (RotationSystem.vertex_mem hG _)]
      have h := congrFun hspin ⟨i.val, hlt⟩
      simpa [edgeGradient, x0, hie] using h
  · have hlt2 : i.val < m + 2 := by rw [← hm']; exact i.isLt
    by_cases him : i.val = m
    · have hi_eq : i = i1 := Fin.ext him
      subst hi_eq
      change (spin' d1F.vertex ^^ spin' d1T.vertex) = x i1
      rw [hv_d1F, hv_d1T, hspin_w, hspin_old _ hv_mem]
      dsimp only [sw]
      have hg := hgrad_e
      cases h1 : spin duG.vertex <;> cases h2 : spin dvG.vertex <;>
        cases h3 : x ie <;> cases h4 : x i1 <;>
        simp only [h1, h2, h3, h4] at hg ⊢ <;>
        first | rfl | exact absurd hg (by decide)
    · have him1 : i = i2 := Fin.ext (by change i.val = m + 1; omega)
      subst him1
      change (spin' d2F.vertex ^^ spin' d2T.vertex) = x i2
      rw [hv_d2F, hv_d2T, hspin_w, hspin_p]
      dsimp only [sp]
      cases sw <;> cases x i2 <;> rfl

end Papers.arxiv_1001_0464
