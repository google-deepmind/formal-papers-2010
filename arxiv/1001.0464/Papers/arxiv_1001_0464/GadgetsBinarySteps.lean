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

public import Papers.arxiv_1001_0464.GadgetsBinaryEngine

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concrete Planar Binary Gadgets (`starterOpen`, `M₄`, `M₅`, `M₇`, `M₈`, `M₉`)

Implements the two-rail Gadget 5 step (`stackM5`) and verifies validity, genus-zero cofaciality,
and exact transfer matrices for `starterOpen` and binary steps `stepM4`, `stepM7`, `stepM8`, and
`stepM9`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM
open scoped Matrix BigOperators

/-! ### Two-Rail Planar Gadget 5 Step (`M₅`) -/

private theorem decode_faceNext_index_of_table {G : Graph} {c : RotationCertificate}
    (hrot : verifyRotation G c = true) (f : ℕ → ℕ)
    (hf : ∀ i < 2 * G.edges.length, c.successor.getD (f i) 0 = (if i % 2 = 0 then i + 1 else i - 1))
    (hf_lt : ∀ i < 2 * G.edges.length, f i < 2 * G.edges.length) (d : Dart G) :
    ((decode G c hrot).faceNext d).index = f d.index := by
  have hdLt : d.index < 2 * G.edges.length := dart_index_lt d
  let d' : Dart G := (Dart.indexEquiv G).symm ⟨f d.index, hf_lt d.index hdLt⟩
  have hd'_idx : d'.index = f d.index := congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply _)
  have hrot_d' : (decode G c hrot).rotate d' = d.reverse := by
    apply (Dart.indexEquiv G).injective; apply Fin.ext
    change ((decode G c hrot).rotate d').index = d.reverse.index
    rw [index_decode_rotate hrot, hd'_idx, hf d.index hdLt]
    rcases d with ⟨⟨i, hi⟩, b⟩; cases b <;> simp [Dart.index, Dart.reverse]
  have heq : (decode G c hrot).faceNext d = d' := by
    apply (decode G c hrot).rotate.injective
    change (decode G c hrot).rotate ((decode G c hrot).rotate.symm d.reverse) = _
    rw [Equiv.apply_symm_apply, hrot_d']
  rw [heq, hd'_idx]

/-- Single 3-vertex Gadget-10 rail (`stub = 0` of degree 2, `tip = 2` of degree 1), used twice for
`stackM5`. -/
private def m5RailGraph : Graph := ⟨[0, 1, 2], [(0, 1), (0, 1), (1, 2)]⟩
/-- Planar rotation certificate for `m5RailGraph` (outer face `(0 4 5 3)`, digon `(1 2)`). -/
@[expose] def m5RailCert : RotationCertificate := ⟨[2, 3, 0, 4, 1, 5]⟩

/-- Attach two Gadget-10 rails to `(tipL, tipR)`, realizing binary Gadget 5 (`M5`). -/
@[expose] def stackM5 (B : RawBinaryGadget) : RawBinaryGadget :=
  let nB := B.graph.vertices.length
  let mB := B.graph.edges.length
  let railL : List (ℕ × ℕ) := [(B.tipL, nB), (B.tipL, nB), (nB, nB + 1)]
  let railR : List (ℕ × ℕ) := [(B.tipR, nB + 2), (B.tipR, nB + 2), (nB + 2, nB + 3)]
  let c1 := certSwap (appendDisjointCert mB B.cert m5RailCert) B.dartL (2 * mB)
  let c2 := certSwap (appendDisjointCert (mB + 3) c1 m5RailCert) B.dartR (2 * (mB + 3))
  { graph := ⟨List.range (nB + 4), B.graph.edges ++ railL ++ railR⟩
    cert := c2
    tipL := nB + 1
    tipR := nB + 3
    dartL := 2 * mB + 5
    dartR := 2 * (mB + 3) + 5 }

/-- Attach a single Gadget-10 rail to a designated degree-1 tip `(tip, dart)` while keeping another
cofacial dart `otherDart` cofacial with the new tip. -/
private theorem attachOneM5Rail {G : Graph} {c : RotationCertificate} {tip otherTip dTip dOther : ℕ}
    (hV : G.vertices = List.range G.vertices.length)
    (htip : tip < G.vertices.length) (_hother : otherTip < G.vertices.length)
    (_hne : tip ≠ otherTip)
    (hend : ∀ e ∈ G.edges, e.1 < G.vertices.length ∧ e.2 < G.vertices.length)
    (hdT : dTip < 2 * G.edges.length) (hdO : dOther < 2 * G.edges.length)
    (hdTV : dartIdxVertex G dTip = tip) (_hdOV : dartIdxVertex G dOther = otherTip)
    (hcof : DartsCofacial G c dTip dOther) :
    let nG := G.vertices.length
    let mG := G.edges.length
    let G' : Graph := ⟨List.range (nG + 2),
      G.edges ++ [(tip, nG), (tip, nG), (nG, nG + 1)]⟩
    let c' := certSwap (appendDisjointCert mG c m5RailCert) dTip (2 * mG)
    DartsCofacial G' c' (2 * mG + 5) dOther := by
  intro nG mG G' c'
  obtain ⟨hc, _, _, hface⟩ := hcof
  have hG_decl : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices := by
    rw [endpointsDeclared_iff]; intro e he; rw [hV]
    exact ⟨List.mem_range.mpr (hend e he).1, List.mem_range.mpr (hend e he).2⟩
  have hR_gen : verifyGenusZero m5RailGraph m5RailCert = true := by decide
  have hR_decl : ∀ v ∈ m5RailGraph.incidenceVertices, v ∈ m5RailGraph.vertices := by
    rw [endpointsDeclared_iff]; intro e he
    simp only [m5RailGraph, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  have hR_rot := (verifyGenusZero_eq_true_iff _ _).mp hR_gen |>.1
  have hR_face : (decode m5RailGraph m5RailCert hR_rot).faceNext.SameCycle
      ((Dart.indexEquiv m5RailGraph).symm ⟨0, by decide⟩)
      ((Dart.indexEquiv m5RailGraph).symm ⟨5, by decide⟩) := by
    refine ⟨((2 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    have hstep := decode_faceNext_index_of_table hR_rot
      (fun i => [4, 2, 1, 0, 5, 3].getD i 0) (by decide) (by decide)
    apply (Dart.indexEquiv m5RailGraph).injective; apply Fin.ext
    change (((decode m5RailGraph m5RailCert hR_rot).faceNext^[2] _)).index =
      ((Dart.indexEquiv m5RailGraph).symm ⟨5, by decide⟩).index
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, hstep]
    have h0 : ((Dart.indexEquiv m5RailGraph).symm ⟨0, by decide⟩).index = 0 :=
      congrArg Fin.val ((Dart.indexEquiv m5RailGraph).apply_symm_apply _)
    have h5 : ((Dart.indexEquiv m5RailGraph).symm ⟨5, by decide⟩).index = 5 :=
      congrArg Fin.val ((Dart.indexEquiv m5RailGraph).apply_symm_apply _)
    rw [h0, h5]; decide
  let Rsh := shiftGraph nG m5RailGraph
  have hRsh_decl := endpoints_declared_relabel m5RailGraph (fun v => nG + v) hR_decl
  have hRsh_gen := verifyGenusZero_shiftGraph nG hR_decl hR_gen
  have hdisj : ∀ v ∈ G.vertices, ∀ w ∈ Rsh.vertices, v ≠ w := by
    intro v hv w hw; rw [hV] at hv; have := List.mem_range.mp hv
    obtain ⟨w0, _, rfl⟩ := List.mem_map.mp hw; omega
  let H1 := appendDisjointGraph G Rsh
  let c1 := appendDisjointCert mG c m5RailCert
  have hH1_decl := endpointsDeclared_appendDisjointGraph hG_decl hRsh_decl
  have hH1_gen := verifyGenusZero_appendDisjoint hG_decl hRsh_decl hdisj hc hRsh_gen
  have hH1_rot := (verifyGenusZero_eq_true_iff _ _).mp hH1_gen |>.1
  have hG_rot := (verifyGenusZero_eq_true_iff _ _).mp hc |>.1
  have hRsh_rot := (verifyGenusZero_eq_true_iff _ _).mp hRsh_gen |>.1
  let dT1 : Dart H1 :=
    appendDisjointDartL (G := G) (H := Rsh) ((Dart.indexEquiv G).symm ⟨dTip, hdT⟩)
  let dO1 : Dart H1 :=
    appendDisjointDartL (G := G) (H := Rsh) ((Dart.indexEquiv G).symm ⟨dOther, hdO⟩)
  let dS0 : Dart H1 := appendDisjointDartR (G := G) (H := Rsh)
    (Dart.relabelEquiv m5RailGraph (fun v => nG + v)
      ((Dart.indexEquiv m5RailGraph).symm ⟨0, by decide⟩))
  let dS5 : Dart H1 := appendDisjointDartR (G := G) (H := Rsh)
    (Dart.relabelEquiv m5RailGraph (fun v => nG + v)
      ((Dart.indexEquiv m5RailGraph).symm ⟨5, by decide⟩))
  have hiT1 : dT1.index = dTip := by
    have h : ((Dart.indexEquiv G).symm ⟨dTip, hdT⟩).index = dTip :=
      congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply ⟨dTip, hdT⟩)
    simpa [dT1] using h
  have hiO1 : dO1.index = dOther := by
    have h : ((Dart.indexEquiv G).symm ⟨dOther, hdO⟩).index = dOther :=
      congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply ⟨dOther, hdO⟩)
    simpa [dO1] using h
  have hiR : ∀ d : Dart m5RailGraph,
      (appendDisjointDartR (G := G) (H := Rsh)
        (Dart.relabelEquiv m5RailGraph (fun v => nG + v) d)).index = 2 * mG + d.index := fun d => by
    let d' : Dart Rsh := Dart.relabelEquiv m5RailGraph (fun v => nG + v) d
    refine (appendDisjointDartR_index (G := G) (H := Rsh) d').trans ?_
    rcases d with ⟨⟨_, _⟩, _⟩; rfl
  have hiS0 : dS0.index = 2 * mG := by
    have h : ((Dart.indexEquiv m5RailGraph).symm ⟨0, by decide⟩).index = 0 :=
      congrArg Fin.val ((Dart.indexEquiv m5RailGraph).apply_symm_apply ⟨0, by decide⟩)
    rw [hiR, h]; omega
  have hiS5 : dS5.index = 2 * mG + 5 := by
    have h : ((Dart.indexEquiv m5RailGraph).symm ⟨5, by decide⟩).index = 5 :=
      congrArg Fin.val ((Dart.indexEquiv m5RailGraph).apply_symm_apply ⟨5, by decide⟩)
    rw [hiR, h]
  have hvL : ∀ d : Dart G, (appendDisjointDartL (G := G) (H := Rsh) d).vertex = d.vertex :=
    fun d => appendDisjointDartL_vertex d
  have hvT1 : dT1.vertex = tip := by
    have h : ((Dart.indexEquiv G).symm ⟨dTip, hdT⟩).index = dTip :=
      congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply ⟨dTip, hdT⟩)
    rw [hvL, ← dartIdxVertex_eq_dart_vertex, h, hdTV]
  have hvR : ∀ d : Dart m5RailGraph,
      (appendDisjointDartR (G := G) (H := Rsh)
        (Dart.relabelEquiv m5RailGraph (fun v => nG + v) d)).vertex = nG + d.vertex := by
    rintro ⟨⟨i, hi⟩, b⟩
    let d' : Dart Rsh := Dart.relabelEquiv m5RailGraph (fun v => nG + v) (⟨i, hi⟩, b)
    refine (appendDisjointDartR_vertex (G := G) (H := Rsh) d').trans ?_
    have hr : d' = (⟨i, by simp [Rsh, shiftGraph_edges, hi]⟩, b) := rfl
    rw [hr]
    cases b <;> simp [Dart.vertex, Graph.edgeEndpoint, Rsh, shiftGraph_edges, hi]
  have hvS0 : dS0.vertex = nG := by
    have hidx : ((Dart.indexEquiv m5RailGraph).symm ⟨0, by decide⟩).index = 0 :=
      congrArg Fin.val ((Dart.indexEquiv m5RailGraph).apply_symm_apply ⟨0, by decide⟩)
    have h0 : ((Dart.indexEquiv m5RailGraph).symm ⟨0, by decide⟩).vertex = 0 := by
      rw [← dartIdxVertex_eq_dart_vertex, hidx]; rfl
    rw [hvR, h0]; omega
  have hne1 : dT1.vertex ≠ dS0.vertex := by rw [hvT1, hvS0]; omega
  have hnc1 : ¬ SameComponent H1 dT1.vertex dS0.vertex := by
    rw [hvT1, hvS0]
    refine not_sameComponent_appendDisjoint hG_decl hRsh_decl hdisj
      (by rw [hV]; exact List.mem_range.mpr htip) ?_
    refine List.mem_map.mpr ⟨0, ?_, by omega⟩
    simp [m5RailGraph]
  have hM_gen : verifyGenusZero (mergeGraph dT1 dS0) c' = true := by
    have h := verifyGenusZero_mergeVertices hH1_decl hH1_gen dT1 dS0 hne1 hnc1
    change verifyGenusZero (mergeGraph dT1 dS0) (certSwap c1 dT1.index dS0.index) = true at h
    rwa [hiT1, hiS0] at h
  have hM_rot := (verifyGenusZero_eq_true_iff _ _).mp hM_gen |>.1
  have hM_decl := endpoints_declared_relabel H1 (Function.update id dS0.vertex dT1.vertex) hH1_decl
  obtain ⟨hfn1L, hfn1R, hfn1Disj⟩ := decode_appendDisjoint_faceNext hG_rot hRsh_rot hH1_rot
  have hsc1L : (decode H1 c1 hH1_rot).faceNext.SameCycle dT1 dO1 := by
    obtain ⟨k, hk⟩ := hface.exists_nat_pow_eq; rw [← Equiv.Perm.iterate_eq_pow] at hk
    have hi : ∀ j, (decode H1 c1 hH1_rot).faceNext^[j] dT1 =
        appendDisjointDartL (G := G) (H := Rsh)
          ((decode G c hG_rot).faceNext^[j] ((Dart.indexEquiv G).symm ⟨dTip, hdT⟩)) := fun j => by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hfn1L]
    exact ⟨k, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, hi k, hk]⟩
  have hsc1R : (decode H1 c1 hH1_rot).faceNext.SameCycle dS0 dS5 := by
    obtain ⟨k, hk⟩ := hR_face.exists_nat_pow_eq; rw [← Equiv.Perm.iterate_eq_pow] at hk
    have hi : ∀ j, (decode H1 c1 hH1_rot).faceNext^[j] dS0 =
        appendDisjointDartR (G := G) (H := Rsh) (Dart.relabelEquiv m5RailGraph (fun v => nG + v)
          ((decode m5RailGraph m5RailCert hR_rot).faceNext^[j]
            ((Dart.indexEquiv m5RailGraph).symm ⟨0, by decide⟩))) := fun j => by
      induction j with
      | zero => rfl
      | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          exact (hfn1R (Dart.relabelEquiv m5RailGraph (fun v => nG + v) _)).trans
            (congrArg (appendDisjointDartR (G := G) (H := Rsh))
              (decode_relabel_faceNext (fun v => nG + v) hR_rot hRsh_rot _))
    exact ⟨k, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow, hi k, hk]⟩
  have hscM : (decode (mergeGraph dT1 dS0) c' hM_rot).faceNext.SameCycle
      (mergeDartEquiv dT1 dS0 dS5) (mergeDartEquiv dT1 dS0 dO1) := by
    have hsw := (perm_sameCycle_swap_mul_of_not_sameCycle (decode H1 c1 hH1_rot).faceNext
      dT1 dS0 dO1 dS5 (hfn1Disj _ _) hsc1L hsc1R).symm
    have hcEq : certSwap c1 dT1.index dS0.index = c' := by
      dsimp only [c', c1, mG]; rw [hiT1, hiS0]
    have hrotM' : verifyRotation (mergeGraph dT1 dS0)
        (certSwap (appendDisjointCert G.edges.length c m5RailCert) dT1.index dS0.index) = true := by
      change verifyRotation (mergeGraph dT1 dS0) (certSwap c1 dT1.index dS0.index) = true
      rwa [hcEq]
    have hsc' := (Equiv.Perm.sameCycle_equiv_iff (mergeDartEquiv dT1 dS0) _ _
      (fun d => (decode_certSwap_faceNext hH1_decl hH1_rot dT1 dS0 hne1 hrotM' d).symm)
      dS5 dO1).mpr hsw
    revert hrotM' hsc'
    change ∀ hrotM' : verifyRotation (mergeGraph dT1 dS0) (certSwap c1 dT1.index dS0.index) = true,
      (decode (mergeGraph dT1 dS0) (certSwap c1 dT1.index dS0.index) hrotM').faceNext.SameCycle
        _ _ → _
    rw [hcEq]; intro _ hsc'; exact hsc'
  -- Clean vertex list + downward shift
  let cleanV := List.range nG ++ [nG + 1, nG + 2]
  let Hclean : Graph := ⟨cleanV, (mergeGraph dT1 dS0).edges⟩
  have hClean_decl : ∀ v ∈ Hclean.incidenceVertices, v ∈ Hclean.vertices := by
    rw [endpointsDeclared_iff]; intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    have h0 := (endpointsDeclared_iff H1).mp hH1_decl e0 he0
    have hm : ∀ w ∈ H1.vertices,
        Function.update id dS0.vertex dT1.vertex w ∈ cleanV := fun w hw => by
      rw [hvT1, hvS0]
      rcases List.mem_append.mp hw with hw | hw
      · rw [hV] at hw; have := List.mem_range.mp hw
        rw [Function.update_of_ne (by omega)]
        exact List.mem_append_left _ (List.mem_range.mpr this)
      · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
        simp only [m5RailGraph, List.mem_cons, List.not_mem_nil, or_false] at hw0
        rcases hw0 with rfl | rfl | rfl
        · simp only [Nat.add_zero, Function.update_self]
          exact List.mem_append_left _ (List.mem_range.mpr htip)
        · rw [Function.update_of_ne (by omega)]; simp [cleanV]
        · rw [Function.update_of_ne (by omega)]; simp [cleanV]
    exact ⟨hm e0.1 h0.1, hm e0.2 h0.2⟩
  have hClean_gen := verifyGenusZero_of_edges_eq (G := mergeGraph dT1 dS0) (H := Hclean)
    rfl hM_decl hClean_decl hM_gen
  have hClean_rot := (verifyGenusZero_eq_true_iff _ _).mp hClean_gen |>.1
  let down : ℕ → ℕ := fun v => if nG < v then v - 1 else v
  have hdown_inj : Set.InjOn down {v | v ∈ Hclean.vertices} := by
    intro x hx y hy hxy
    simp only [Set.mem_ofPred_eq, Hclean, cleanV, List.mem_append, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hx hy
    dsimp only [down] at hxy
    rcases hx with hx | rfl | rfl <;> rcases hy with hy | rfl | rfl <;>
      split_ifs at hxy <;> omega
  have hRel_gen := verifyGenusZero_relabel_of_injOn down hClean_decl hdown_inj hClean_gen
  have hRel_rot := (verifyGenusZero_eq_true_iff _ _).mp hRel_gen |>.1
  have hRel_decl := endpoints_declared_relabel Hclean down hClean_decl
  have hEdgesEq : (Hclean.relabel down).edges = G'.edges := by
    change ((H1.edges.map fun e => (Function.update id dS0.vertex dT1.vertex e.1,
        Function.update id dS0.vertex dT1.vertex e.2)).map fun e => (down e.1, down e.2)) = _
    rw [hvT1, hvS0]
    simp only [List.map_map, Function.comp_def, H1, appendDisjointGraph_edges, Rsh,
      shiftGraph_edges, m5RailGraph, List.map_append, G']
    congr 1
    · conv_rhs => rw [← List.map_id G.edges]
      refine List.map_congr_left fun e he => ?_
      have h1 := (hend e he).1; have h2 := (hend e he).2
      refine Prod.ext ?_ ?_
      · dsimp only [down, id_eq]; rw [Function.update_of_ne (by omega)]
        simp only [id_eq, show ¬ nG < e.1 by omega, ↓reduceIte]
      · dsimp only [down, id_eq]; rw [Function.update_of_ne (by omega)]
        simp only [id_eq, show ¬ nG < e.2 by omega, ↓reduceIte]
    · simp only [List.map_cons, List.map_nil, Nat.add_zero, Function.update_self,
        Function.update_of_ne (show nG + 1 ≠ nG by omega),
        Function.update_of_ne (show nG + 2 ≠ nG by omega), id_eq, down,
        show ¬ nG < tip by omega, show nG < nG + 1 by omega, show nG < nG + 2 by omega,
        ↓reduceIte]
      simp
  have hFin_decl : ∀ v ∈ G'.incidenceVertices, v ∈ G'.vertices := by
    rw [endpointsDeclared_iff]; intro e he; simp only [G', List.mem_range]
    rcases List.mem_append.mp he with he | he
    · exact ⟨by have := (hend e he).1; omega, by have := (hend e he).2; omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> omega
  have hFin_gen := verifyGenusZero_of_edges_eq hEdgesEq hRel_decl hFin_decl hRel_gen
  have hFin_rot := (verifyGenusZero_eq_true_iff _ _).mp hFin_gen |>.1
  have hElen' : G'.edges.length = mG + 3 := by simp [G', mG]
  refine ⟨hFin_gen, by rw [hElen']; omega, by rw [hElen']; omega, ?_⟩
  let eC : Dart (mergeGraph dT1 dS0) ≃ Dart Hclean := (finCongr rfl).prodCongr (Equiv.refl Bool)
  let eR : Dart Hclean ≃ Dart (Hclean.relabel down) := Dart.relabelEquiv Hclean down
  let eF : Dart (Hclean.relabel down) ≃ Dart G' :=
    (finCongr (by rw [hEdgesEq])).prodCongr (Equiv.refl Bool)
  have hsc_clean := (Equiv.Perm.sameCycle_equiv_iff eC _ _
    (fun d => (decode_of_edges_eq_faceNext (G := mergeGraph dT1 dS0) (H := Hclean) rfl
      hM_rot hClean_rot d).symm) _ _).mpr hscM
  have hsc_rel := (Equiv.Perm.sameCycle_equiv_iff eR _ _
    (fun d => (decode_relabel_faceNext down hClean_rot hRel_rot d).symm) _ _).mpr hsc_clean
  have hsc_fin := (Equiv.Perm.sameCycle_equiv_iff eF _ _
    (fun d => (decode_of_edges_eq_faceNext hEdgesEq hRel_rot hFin_rot d).symm) _ _).mpr hsc_rel
  have hEq1 : eF (eR (eC (mergeDartEquiv dT1 dS0 dS5))) =
      (Dart.indexEquiv G').symm ⟨2 * mG + 5, by rw [hElen']; omega⟩ := by
    apply (Dart.indexEquiv G').injective; apply Fin.ext
    have hidx : Dart.index (eF (eR (eC (mergeDartEquiv dT1 dS0 dS5)))) = dS5.index := by
      rcases dS5 with ⟨⟨_, _⟩, _⟩; rfl
    change Dart.index (eF (eR (eC (mergeDartEquiv dT1 dS0 dS5)))) = _
    rw [hidx, hiS5, Equiv.apply_symm_apply]
  have hEq2 : eF (eR (eC (mergeDartEquiv dT1 dS0 dO1))) =
      (Dart.indexEquiv G').symm ⟨dOther, by rw [hElen']; omega⟩ := by
    apply (Dart.indexEquiv G').injective; apply Fin.ext
    have hidx : Dart.index (eF (eR (eC (mergeDartEquiv dT1 dS0 dO1)))) = dO1.index := by
      rcases dO1 with ⟨⟨_, _⟩, _⟩; rfl
    change Dart.index (eF (eR (eC (mergeDartEquiv dT1 dS0 dO1)))) = _
    rw [hidx, hiO1, Equiv.apply_symm_apply]
  rwa [hEq1, hEq2] at hsc_fin

theorem isValidBinaryGadget_stackM5 {B : RawBinaryGadget} (hB : IsValidBinaryGadget B) :
    IsValidBinaryGadget (stackM5 B) := by
  obtain ⟨hBV, hBL, hBR, hBLR, hBend, hBdegL, hBdegR, hBdegO, hBdL, hBdR, hBdLV, hBdRV, hcof⟩ := hB
  set nB := B.graph.vertices.length
  set mB := B.graph.edges.length
  let G1 : Graph := ⟨List.range (nB + 2),
    B.graph.edges ++ [(B.tipL, nB), (B.tipL, nB), (nB, nB + 1)]⟩
  let c1 := certSwap (appendDisjointCert mB B.cert m5RailCert) B.dartL (2 * mB)
  have hcof1 : DartsCofacial G1 c1 (2 * mB + 5) B.dartR :=
    attachOneM5Rail hBV hBL hBR hBLR hBend hBdL hBdR hBdLV hBdRV hcof
  have hG1V : G1.vertices = List.range G1.vertices.length := by simp [G1]
  have hG1len : G1.vertices.length = nB + 2 := by simp [G1]
  have hG1elen : G1.edges.length = mB + 3 := by simp [G1, mB]
  have hG1end : ∀ e ∈ G1.edges, e.1 < G1.vertices.length ∧ e.2 < G1.vertices.length := by
    intro e he; rw [hG1len]
    rcases List.mem_append.mp he with he | he
    · exact ⟨by have := (hBend e he).1; omega, by have := (hBend e he).2; omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> omega
  have hG1dR : dartIdxVertex G1 B.dartR = B.tipR := by
    rw [dartIdxVertex_eq_ite] at hBdRV ⊢
    have hlt : B.dartR / 2 < B.graph.edges.length := by omega
    rw [List.getD_eq_getElem _ _ (by rw [hG1elen]; omega),
      List.getElem_append_left hlt, ← List.getD_eq_getElem _ _ hlt]
    exact hBdRV
  have hG1dL' : dartIdxVertex G1 (2 * mB + 5) = nB + 1 := by
    have hdiv : (2 * mB + 5) / 2 = mB + 2 := by omega
    rw [dartIdxVertex_eq_snd (by omega), hdiv, List.getD_eq_getElem _ _ (by rw [hG1elen]; omega),
      List.getElem_append_right (by simp [mB])]
    simp [mB]
  have hcof1' : DartsCofacial G1 c1 B.dartR (2 * mB + 5) := by
    obtain ⟨h1, h2, h3, h4⟩ := hcof1; exact ⟨h1, h3, h2, h4.symm⟩
  have hcof2 : DartsCofacial (stackM5 B).graph (stackM5 B).cert
      (2 * (mB + 3) + 5) (2 * mB + 5) := by
    have h := attachOneM5Rail hG1V (by rw [hG1len]; omega) (by rw [hG1len]; omega)
      (by omega) hG1end (by rw [hG1elen]; omega) (by rw [hG1elen]; omega) hG1dR hG1dL' hcof1'
    dsimp only at h
    have hG2 : (⟨List.range (G1.vertices.length + 2),
        G1.edges ++ [(B.tipR, G1.vertices.length), (B.tipR, G1.vertices.length),
          (G1.vertices.length, G1.vertices.length + 1)]⟩ : Graph) = (stackM5 B).graph := by
      simp [stackM5, G1, hG1len, Nat.add_assoc, nB]
    have hc2 : certSwap (appendDisjointCert G1.edges.length c1 m5RailCert) B.dartR
        (2 * G1.edges.length) = (stackM5 B).cert := by
      simp [stackM5, c1, hG1elen, mB]
    rw [hG2, hc2, hG1elen] at h
    exact h
  have hcof2' : DartsCofacial (stackM5 B).graph (stackM5 B).cert
      (stackM5 B).dartL (stackM5 B).dartR := by
    obtain ⟨h1, h2, h3, h4⟩ := hcof2; exact ⟨h1, h3, h2, h4.symm⟩
  have hGlen : (stackM5 B).graph.vertices.length = nB + 4 := by simp [stackM5, nB]
  have hdeg_split : ∀ v < nB + 4,
      vertDeg (stackM5 B).graph v =
        (if v < nB then vertDeg B.graph v else 0) +
        (if v = B.tipL then 2 else 0) + (if v = B.tipR then 2 else 0) +
        (if v = nB then 3 else if v = nB + 1 then 1
         else if v = nB + 2 then 3 else if v = nB + 3 then 1 else 0) := by
    intro v hv
    have hB0 : ¬ v < nB → vertDeg B.graph v = 0 := fun hge =>
      vertDeg_eq_zero_of_forall fun e he => by have := hBend e he; exact ⟨by omega, by omega⟩
    have hE : (stackM5 B).graph.edges =
        B.graph.edges ++ [(B.tipL, nB), (B.tipL, nB), (nB, nB + 1)] ++
          [(B.tipR, nB + 2), (B.tipR, nB + 2), (nB + 2, nB + 3)] := rfl
    rw [vertDeg_eq_sum_edges, hE]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    have hBsum : (B.graph.edges.map fun e => (if e.1 = v then 1 else 0) +
        (if e.2 = v then 1 else 0)).sum = vertDeg B.graph v := rfl
    rw [hBsum]
    have htipL_eq : (if B.tipL = v then 1 else 0) = if v = B.tipL then 1 else 0 := by
      simp [eq_comm]
    have htipR_eq : (if B.tipR = v then 1 else 0) = if v = B.tipR then 1 else 0 := by
      simp [eq_comm]
    rw [htipL_eq, htipR_eq]
    by_cases hlt : v < nB
    · have h0 : nB ≠ v := by omega
      have h1 : nB + 1 ≠ v := by omega
      have h2 : nB + 2 ≠ v := by omega
      have h3 : nB + 3 ≠ v := by omega
      have h0' : v ≠ nB := h0.symm
      have h1' : v ≠ nB + 1 := h1.symm
      have h2' : v ≠ nB + 2 := h2.symm
      have h3' : v ≠ nB + 3 := h3.symm
      simp only [hlt, h0, h1, h2, h3, h0', h1', h2', h3', ↓reduceIte]
      split_ifs <;> omega
    · rw [hB0 hlt]
      have hL : v ≠ B.tipL := by omega
      have hR : v ≠ B.tipR := by omega
      simp only [hlt, hL, hR, ↓reduceIte]
      have hk : v = nB ∨ v = nB + 1 ∨ v = nB + 2 ∨ v = nB + 3 := by omega
      rcases hk with rfl | rfl | rfl | rfl <;> simp
  refine ⟨by simp [stackM5], by simp [stackM5], by simp [stackM5],
    by simp [stackM5], ?_, ?_, ?_, ?_, by simp [stackM5]; omega, by simp [stackM5]; omega,
    ?_, ?_, hcof2'⟩
  · intro e he; rw [hGlen]
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact ⟨by have := (hBend e he).1; omega, by have := (hBend e he).2; omega⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> omega
  · change vertDeg (stackM5 B).graph (nB + 1) = 1
    rw [hdeg_split (nB + 1) (by omega)]
    simp [show ¬ nB + 1 < nB by omega, show nB + 1 ≠ B.tipL by omega,
      show nB + 1 ≠ B.tipR by omega]
  · change vertDeg (stackM5 B).graph (nB + 3) = 1
    rw [hdeg_split (nB + 3) (by omega)]
    simp [show ¬ nB + 3 < nB by omega, show nB + 3 ≠ B.tipL by omega,
      show nB + 3 ≠ B.tipR by omega]
  · intro v hv hneL hneR; rw [hGlen] at hv; rw [hdeg_split v hv]
    by_cases hlt : v < nB
    · have h0 : v ≠ nB := by omega
      have h1 : v ≠ nB + 1 := by omega
      have h2 : v ≠ nB + 2 := by omega
      have h3 : v ≠ nB + 3 := by omega
      simp only [hlt, h0, h1, h2, h3, ↓reduceIte, add_zero]
      by_cases hL : v = B.tipL
      · subst hL; simp [hBLR, hBdegL]
      · by_cases hR : v = B.tipR
        · subst hR; simp [hL, hBdegR]
        · simp [hL, hR, hBdegO v hlt hL hR]
    · have hk : v = nB ∨ v = nB + 2 := by
        change v ≠ nB + 1 at hneL; change v ≠ nB + 3 at hneR; omega
      rcases hk with rfl | rfl
      · simp [show nB ≠ B.tipL by omega, show nB ≠ B.tipR by omega]
      · simp [show ¬ nB + 2 < nB by omega, show nB + 2 ≠ B.tipL by omega,
          show nB + 2 ≠ B.tipR by omega]
  · dsimp only [stackM5]
    have hdiv : (2 * mB + 5) / 2 = mB + 2 := by omega
    rw [dartIdxVertex_eq_snd (by omega), hdiv, List.getD_eq_getElem _ _ (by simp [mB]),
      List.getElem_append_left (by simp [mB]), List.getElem_append_right (by simp [mB])]
    simp [mB]
  · dsimp only [stackM5]
    have hdiv : (2 * (mB + 3) + 5) / 2 = mB + 5 := by omega
    rw [dartIdxVertex_eq_snd (by omega), hdiv, List.getD_eq_getElem _ _ (by simp [mB]),
      List.getElem_append_right (by simp [mB])]
    have hsub : mB + 5 - (B.graph.edges.length + 3) = 2 := by omega
    simp [hsub]

theorem binarySymVec_stackM5 (a b : ℂ) {B : RawBinaryGadget}
    (hB : IsValidBinaryGadget B) (hSymB : IsSymBinaryGadget a b B) :
    IsSymBinaryGadget a b (stackM5 B) ∧
      binarySymVec a b (stackM5 B) = M5 a b *ᵥ binarySymVec a b B := by
  have h5 := isValidBinaryGadget_stackM5 hB
  obtain ⟨hBV, hBL, hBR, hBLR, hBend, _, _, _, _, _, _, _, _⟩ := hB
  set nB := B.graph.vertices.length
  set G' := (stackM5 B).graph
  have hG'len : G'.vertices.length = nB + 4 := by simp [G', stackM5, nB]
  let railSum (x o : Bool) : ℂ :=
    ∑ p : Bool, edgeWeight a 1 b x p * edgeWeight a 1 b x p * edgeWeight a 1 b p o
  have hrail_eq : ∀ x o : Bool,
      railSum x o = M10 a b (if o then 1 else 0) (if x then 1 else 0) := by
    intro x o
    unfold railSum
    cases o
    · cases x <;> simp [M10_row_zero] <;> ring
    · cases x <;> simp [M10_row_one] <;> ring
  have hpair : ∀ oL oR : Bool,
      binaryPairSig a b (stackM5 B) oL oR =
        ∑ iL : Bool, ∑ iR : Bool, railSum iL oL * railSum iR oR * binaryPairSig a b B iL iR := by
    intro oL oR
    let e4 : (Bool × Bool) × (Bool × Bool) ≃ (Fin 4 → Bool) :=
      { toFun := fun t => ![t.1.1, t.1.2, t.2.1, t.2.2],
        invFun := fun f => ((f 0, f 1), (f 2, f 3)),
        left_inv := fun _ => rfl,
        right_inv := fun f => by ext i; fin_cases i <;> rfl }
    let splitV : (Fin nB → Bool) × ((Bool × Bool) × (Bool × Bool)) ≃
        (Fin G'.vertices.length → Bool) :=
      ((Equiv.refl _).prodCongr e4).trans <|
        (Equiv.sumArrowEquivProdArrow (Fin nB) (Fin 4) Bool).symm.trans
          (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr hG'len.symm)) (Equiv.refl Bool))
    have hB_at : ∀ σB t i (hi : i < nB), assignAt G' (splitV (σB, t)) i = σB ⟨i, hi⟩ := by
      intro σB t i hi; rw [assignAt_range G' h5.1 _ (by rw [hG'len]; omega)]
      simp only [splitV, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
        Equiv.arrowCongr_apply, Equiv.symm_trans_apply, Equiv.sumArrowEquivProdArrow,
        Equiv.coe_fn_symm_mk, Function.comp_apply]
      have h1 : (finCongr hG'len.symm).symm ⟨i, by rw [hG'len]; omega⟩ = Fin.castAdd 4 ⟨i, hi⟩ :=
        Fin.ext rfl
      rw [h1, finSumFinEquiv_symm_apply_castAdd]; rfl
    have hR_at : ∀ σB t (j : Fin 4), assignAt G' (splitV (σB, t)) (nB + j.val) = e4 t j := by
      intro σB t j; rw [assignAt_range G' h5.1 _ (by rw [hG'len]; omega)]
      simp only [splitV, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
        Equiv.arrowCongr_apply, Equiv.symm_trans_apply, Equiv.sumArrowEquivProdArrow,
        Equiv.coe_fn_symm_mk, Function.comp_apply]
      have h1 : (finCongr hG'len.symm).symm ⟨nB + j.val, by rw [hG'len]; omega⟩ = Fin.natAdd nB j :=
        Fin.ext rfl
      rw [h1, finSumFinEquiv_symm_apply_natAdd]; rfl
    rw [binaryPairSig_eq_sum]
    rw [← Equiv.sum_comp splitV, Fintype.sum_prod_type]
    have hprodList : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℂ),
        (∏ e : Fin l.length, f l[e.val]) = (l.map f).prod := fun l f => by
      rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp
    have hinner : ∀ σB : Fin nB → Bool,
        (∑ t : (Bool × Bool) × (Bool × Bool),
          if (if h : nB + 1 < G'.vertices.length then splitV (σB, t) ⟨nB + 1, h⟩ else false) = oL ∧
             (if h : nB + 3 < G'.vertices.length then splitV (σB, t) ⟨nB + 3, h⟩ else false) = oR
          then ∏ e : Fin G'.edges.length,
            edgeWeight a 1 b (assignAt G' (splitV (σB, t)) G'.edges[e.val].1)
              (assignAt G' (splitV (σB, t)) G'.edges[e.val].2)
          else 0) =
        railSum (σB ⟨B.tipL, hBL⟩) oL * railSum (σB ⟨B.tipR, hBR⟩) oR *
          ∏ e : Fin B.graph.edges.length,
            edgeWeight a 1 b (assignAt B.graph σB B.graph.edges[e.val].1)
              (assignAt B.graph σB B.graph.edges[e.val].2) := by
      intro σB
      rw [Fintype.sum_prod_type]
      conv_lhs => arg 2; ext tL; rw [Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ (pL bL pR bR : Bool),
          let t := ((pL, bL), (pR, bR))
          (if (if h : nB + 1 < G'.vertices.length then splitV (σB, t) ⟨nB + 1, h⟩ else false) = oL ∧
              (if h : nB + 3 < G'.vertices.length then splitV (σB, t) ⟨nB + 3, h⟩ else false) = oR
           then ∏ e : Fin G'.edges.length,
             edgeWeight a 1 b (assignAt G' (splitV (σB, t)) G'.edges[e.val].1)
               (assignAt G' (splitV (σB, t)) G'.edges[e.val].2)
           else 0) =
          (if bL = oL ∧ bR = oR then
            (edgeWeight a 1 b (σB ⟨B.tipL, hBL⟩) pL * edgeWeight a 1 b (σB ⟨B.tipL, hBL⟩) pL *
              edgeWeight a 1 b pL oL) *
            (edgeWeight a 1 b (σB ⟨B.tipR, hBR⟩) pR * edgeWeight a 1 b (σB ⟨B.tipR, hBR⟩) pR *
              edgeWeight a 1 b pR oR) *
            (∏ e : Fin B.graph.edges.length,
              edgeWeight a 1 b (assignAt B.graph σB B.graph.edges[e.val].1)
                (assignAt B.graph σB B.graph.edges[e.val].2))
          else 0) := by
        intro pL bL pR bR t
        have hl : splitV (σB, t) ⟨nB + 1, by rw [hG'len]; omega⟩ = bL := by
          have h := hR_at σB t 1; rwa [assignAt_range G' h5.1 _ (by rw [hG'len]; omega)] at h
        have hr : splitV (σB, t) ⟨nB + 3, by rw [hG'len]; omega⟩ = bR := by
          have h := hR_at σB t 3; rwa [assignAt_range G' h5.1 _ (by rw [hG'len]; omega)] at h
        simp only [show nB + 1 < G'.vertices.length by rw [hG'len]; omega,
          show nB + 3 < G'.vertices.length by rw [hG'len]; omega, ↓reduceDIte, hl, hr]
        by_cases hcond : bL = oL ∧ bR = oR
        · rw [ite_eq_left hcond, ite_eq_left hcond]; obtain ⟨rfl, rfl⟩ := hcond
          rw [hprodList G'.edges (fun e =>
                edgeWeight a 1 b (assignAt G' (splitV (σB, t)) e.1)
                  (assignAt G' (splitV (σB, t)) e.2)),
              hprodList B.graph.edges (fun e =>
                edgeWeight a 1 b (assignAt B.graph σB e.1) (assignAt B.graph σB e.2))]
          change ((B.graph.edges ++ [(B.tipL, nB), (B.tipL, nB), (nB, nB + 1)] ++
            [(B.tipR, nB + 2), (B.tipR, nB + 2), (nB + 2, nB + 3)]).map _).prod = _
          rw [List.map_append, List.map_append, List.prod_append, List.prod_append]
          have hBprod : (B.graph.edges.map fun e =>
              edgeWeight a 1 b (assignAt G' (splitV (σB, t)) e.1)
                (assignAt G' (splitV (σB, t)) e.2)) =
              B.graph.edges.map fun e =>
                edgeWeight a 1 b (assignAt B.graph σB e.1) (assignAt B.graph σB e.2) := by
            refine List.map_congr_left fun e he => ?_
            have h1 := (hBend e he).1; have h2 := (hBend e he).2
            rw [hB_at σB t e.1 h1, hB_at σB t e.2 h2,
              assignAt_range B.graph hBV σB h1, assignAt_range B.graph hBV σB h2]
          rw [hBprod]
          have h0 : assignAt G' (splitV (σB, t)) nB = pL := (hR_at σB t 0).trans rfl
          have h1 : assignAt G' (splitV (σB, t)) (nB + 1) = bL := (hR_at σB t 1).trans rfl
          have h2 : assignAt G' (splitV (σB, t)) (nB + 2) = pR := (hR_at σB t 2).trans rfl
          have h3 : assignAt G' (splitV (σB, t)) (nB + 3) = bR := (hR_at σB t 3).trans rfl
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            hB_at σB t B.tipL hBL, hB_at σB t B.tipR hBR, h0, h1, h2, h3]
          ring
        · rw [ite_eq_right hcond, ite_eq_right hcond]
      have htermSum : (∑ pL : Bool, ∑ bL : Bool, ∑ pR : Bool, ∑ bR : Bool,
          let t := ((pL, bL), (pR, bR))
          if (if h : nB + 1 < G'.vertices.length then splitV (σB, t) ⟨nB + 1, h⟩ else false) = oL ∧
             (if h : nB + 3 < G'.vertices.length then splitV (σB, t) ⟨nB + 3, h⟩ else false) = oR
          then ∏ e : Fin G'.edges.length,
            edgeWeight a 1 b (assignAt G' (splitV (σB, t)) G'.edges[e.val].1)
              (assignAt G' (splitV (σB, t)) G'.edges[e.val].2)
          else 0) =
          ∑ pL : Bool, ∑ bL : Bool, ∑ pR : Bool, ∑ bR : Bool,
            if bL = oL ∧ bR = oR then
              (edgeWeight a 1 b (σB ⟨B.tipL, hBL⟩) pL * edgeWeight a 1 b (σB ⟨B.tipL, hBL⟩) pL *
                edgeWeight a 1 b pL oL) *
              (edgeWeight a 1 b (σB ⟨B.tipR, hBR⟩) pR * edgeWeight a 1 b (σB ⟨B.tipR, hBR⟩) pR *
                edgeWeight a 1 b pR oR) *
              (∏ e : Fin B.graph.edges.length,
                edgeWeight a 1 b (assignAt B.graph σB B.graph.edges[e.val].1)
                  (assignAt B.graph σB B.graph.edges[e.val].2))
            else 0 :=
        Finset.sum_congr rfl fun pL _ => Finset.sum_congr rfl fun bL _ =>
          Finset.sum_congr rfl fun pR _ => Finset.sum_congr rfl fun bR _ => hterm pL bL pR bR
      rw [htermSum]
      have hfactor : ∀ (pL : Bool),
          (∑ bL : Bool, ∑ pR : Bool, ∑ bR : Bool,
            if bL = oL ∧ bR = oR then
              (edgeWeight a 1 b (σB ⟨B.tipL, hBL⟩) pL * edgeWeight a 1 b (σB ⟨B.tipL, hBL⟩) pL *
                edgeWeight a 1 b pL oL) *
              (edgeWeight a 1 b (σB ⟨B.tipR, hBR⟩) pR * edgeWeight a 1 b (σB ⟨B.tipR, hBR⟩) pR *
                edgeWeight a 1 b pR oR) *
              (∏ e : Fin B.graph.edges.length,
                edgeWeight a 1 b (assignAt B.graph σB B.graph.edges[e.val].1)
                  (assignAt B.graph σB B.graph.edges[e.val].2))
            else 0) =
          (edgeWeight a 1 b (σB ⟨B.tipL, hBL⟩) pL * edgeWeight a 1 b (σB ⟨B.tipL, hBL⟩) pL *
            edgeWeight a 1 b pL oL) *
          railSum (σB ⟨B.tipR, hBR⟩) oR *
          (∏ e : Fin B.graph.edges.length,
            edgeWeight a 1 b (assignAt B.graph σB B.graph.edges[e.val].1)
              (assignAt B.graph σB B.graph.edges[e.val].2)) := by
        intro pL
        rw [Finset.sum_eq_single oL _ (fun h => (h (Finset.mem_univ _)).elim)]
        · simp only [true_and]
          have hR : ∀ pR : Bool,
              (∑ bR : Bool, if bR = oR then
                (edgeWeight a 1 b (σB ⟨B.tipL, hBL⟩) pL * edgeWeight a 1 b (σB ⟨B.tipL, hBL⟩) pL *
                  edgeWeight a 1 b pL oL) *
                (edgeWeight a 1 b (σB ⟨B.tipR, hBR⟩) pR * edgeWeight a 1 b (σB ⟨B.tipR, hBR⟩) pR *
                  edgeWeight a 1 b pR oR) *
                (∏ e : Fin B.graph.edges.length,
                  edgeWeight a 1 b (assignAt B.graph σB B.graph.edges[e.val].1)
                    (assignAt B.graph σB B.graph.edges[e.val].2))
              else (0 : ℂ)) =
              (edgeWeight a 1 b (σB ⟨B.tipL, hBL⟩) pL * edgeWeight a 1 b (σB ⟨B.tipL, hBL⟩) pL *
                edgeWeight a 1 b pL oL) *
              (edgeWeight a 1 b (σB ⟨B.tipR, hBR⟩) pR * edgeWeight a 1 b (σB ⟨B.tipR, hBR⟩) pR *
                edgeWeight a 1 b pR oR) *
              (∏ e : Fin B.graph.edges.length,
                edgeWeight a 1 b (assignAt B.graph σB B.graph.edges[e.val].1)
                  (assignAt B.graph σB B.graph.edges[e.val].2)) := fun pR => by
            simp
          simp_rw [hR, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
        · intro bL _ hne; simp [hne]
      simp_rw [hfactor, ← Finset.sum_mul]
      rfl
    have hinnerAll : (∑ σB : Fin nB → Bool,
        ∑ t : (Bool × Bool) × (Bool × Bool),
          if (if h : (stackM5 B).tipL < G'.vertices.length then
                splitV (σB, t) ⟨(stackM5 B).tipL, h⟩ else false) = oL ∧
             (if h : (stackM5 B).tipR < G'.vertices.length then
                splitV (σB, t) ⟨(stackM5 B).tipR, h⟩ else false) = oR
          then ∏ e : Fin G'.edges.length,
            edgeWeight a 1 b (assignAt G' (splitV (σB, t)) G'.edges[e.val].1)
              (assignAt G' (splitV (σB, t)) G'.edges[e.val].2)
          else 0) =
        ∑ σB : Fin nB → Bool,
          railSum (σB ⟨B.tipL, hBL⟩) oL * railSum (σB ⟨B.tipR, hBR⟩) oR *
            ∏ e : Fin B.graph.edges.length,
              edgeWeight a 1 b (assignAt B.graph σB B.graph.edges[e.val].1)
                (assignAt B.graph σB B.graph.edges[e.val].2) :=
      Finset.sum_congr rfl fun σB _ => hinner σB
    rw [hinnerAll]
    simp only [Fintype.sum_bool, binaryPairSig_eq_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σB _ => ?_
    simp only [show B.tipL < B.graph.vertices.length from hBL,
      show B.tipR < B.graph.vertices.length from hBR, ↓reduceDIte]
    cases σB ⟨B.tipL, hBL⟩ <;> cases σB ⟨B.tipR, hBR⟩ <;> simp
  have h10 : binaryPairSig a b B true false = binaryPairSig a b B false true := hSymB.symm
  constructor
  · apply IsSymBinaryGadget.intro
    rw [hpair false true, hpair true false]
    simp only [Fintype.sum_bool, hrail_eq, h10]; ring
  · ext i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [binarySymVec_zero, binarySymVec_one, binarySymVec_two, M5_row_zero,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hpair,
        Fintype.sum_bool, hrail_eq, M10_row_zero, h10, Bool.false_eq_true, ↓reduceIte]; ring
    · simp only [binarySymVec_zero, binarySymVec_one, binarySymVec_two, M5_row_one,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hpair,
        Fintype.sum_bool, hrail_eq, M10_row_zero, M10_row_one, h10, Bool.false_eq_true,
        ↓reduceIte]; ring
    · simp only [binarySymVec_zero, binarySymVec_one, binarySymVec_two, M5_row_two,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hpair,
        Fintype.sum_bool, hrail_eq, M10_row_one, h10, Bool.false_eq_true, ↓reduceIte]; ring

theorem computableInPolyTime_stackM5 :
    ComputableInPolyTime stackM5 encRawBinaryGadget encRawBinaryGadget := by
  have hG : ComputableInPolyTime (fun B : RawBinaryGadget => B.graph)
      encRawBinaryGadget encGraph := by fun_prop
  have hC : ComputableInPolyTime (fun B : RawBinaryGadget => B.cert)
      encRawBinaryGadget encRotationCertificate := by fun_prop
  have hTL : ComputableInPolyTime (fun B : RawBinaryGadget => B.tipL)
      encRawBinaryGadget encNat := by fun_prop
  have hTR : ComputableInPolyTime (fun B : RawBinaryGadget => B.tipR)
      encRawBinaryGadget encNat := by fun_prop
  have hDL : ComputableInPolyTime (fun B : RawBinaryGadget => B.dartL)
      encRawBinaryGadget encNat := by fun_prop
  have hDR : ComputableInPolyTime (fun B : RawBinaryGadget => B.dartR)
      encRawBinaryGadget encNat := by fun_prop
  have hVs := encGraph_vertices_polyTime hG
  have hEs := encGraph_edges_polyTime hG
  have hNBu : ComputableInPolyTime (fun B : RawBinaryGadget => B.graph.vertices.length)
      encRawBinaryGadget encUnary := (ComputableInPolyTime.length encNat).comp hVs
  have hNBb : ComputableInPolyTime (fun B : RawBinaryGadget => B.graph.vertices.length)
      encRawBinaryGadget encNat := ComputableInPolyTime.unary_to_binary.comp hNBu
  have hMBb : ComputableInPolyTime (fun B : RawBinaryGadget => B.graph.edges.length)
      encRawBinaryGadget encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length (encPair encNat encNat)).comp hEs)
  have hAdd (k : ℕ) : ComputableInPolyTime
      (fun B : RawBinaryGadget => B.graph.vertices.length + k) encRawBinaryGadget encNat :=
    ComputableInPolyTime.binary_add.comp (hNBb.prod (ComputableInPolyTime.const k))
  have hNewV : ComputableInPolyTime
      (fun B : RawBinaryGadget => List.range (B.graph.vertices.length + 4))
      encRawBinaryGadget (encList encNat) := by
    convert (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add.comp (hNBu.prod (ComputableInPolyTime.const 4)))) using 1
    funext _; simp
  have hRailL := ComputableInPolyTime.cons' (hTL.prod hNBb)
    (ComputableInPolyTime.cons' (hTL.prod hNBb)
      (ComputableInPolyTime.cons' (hNBb.prod (hAdd 1)) (ComputableInPolyTime.const [])))
  have hRailR := ComputableInPolyTime.cons' (hTR.prod (hAdd 2))
    (ComputableInPolyTime.cons' (hTR.prod (hAdd 2))
      (ComputableInPolyTime.cons' ((hAdd 2).prod (hAdd 3)) (ComputableInPolyTime.const [])))
  have hNewG := encGraph_mk_polyTime hNewV
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hEs hRailL) hRailR)
  have h2mB : ComputableInPolyTime (fun B : RawBinaryGadget => 2 * B.graph.edges.length)
      encRawBinaryGadget encNat :=
    ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hMBb)
  have hmBp3 := ComputableInPolyTime.binary_add.comp (hMBb.prod (ComputableInPolyTime.const 3))
  have h2mBp3 : ComputableInPolyTime (fun B : RawBinaryGadget => 2 * (B.graph.edges.length + 3))
      encRawBinaryGadget encNat :=
    ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hmBp3)
  have hC1 := computableInPolyTime_certSwap.comp
    ((computableInPolyTime_appendDisjointCert.comp
      (hMBb.prod (hC.prod (ComputableInPolyTime.const m5RailCert)))).prod (hDL.prod h2mB))
  have hC2 := computableInPolyTime_certSwap.comp
    ((computableInPolyTime_appendDisjointCert.comp
      (hmBp3.prod (hC1.prod (ComputableInPolyTime.const m5RailCert)))).prod (hDR.prod h2mBp3))
  have hNewDL := ComputableInPolyTime.binary_add.comp (h2mB.prod (ComputableInPolyTime.const 5))
  have hNewDR := ComputableInPolyTime.binary_add.comp (h2mBp3.prod (ComputableInPolyTime.const 5))
  exact encRawBinaryGadget_mk_polyTime hNewG hC2 (hAdd 1) (hAdd 3) hNewDL hNewDR

/-! ### Concrete Planar Binary Starter and Steps (`M₄`, `M₇`, `M₈`, `M₉`) -/

/-- Single-edge planar open binary starter realizing `starterVec a b = ![a, 1, b]`. -/
@[expose] def starterOpen : RawBinaryGadget :=
  { graph := ⟨[0, 1], [(0, 1)]⟩, cert := ⟨[0, 1]⟩, tipL := 0, tipR := 1, dartL := 0, dartR := 1 }

/-- Planar binary step for Gadget 4 (`M4`). -/
@[expose] def stepM4 : RawBinaryStep :=
  { graph := ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (1, 3)]⟩
    cert := ⟨[2, 4, 0, 3, 1, 5]⟩, dInL := 0, dInR := 4, dOutL := 3, dOutR := 5 }

/-- Planar binary step for Gadget 7 (`M7`). -/
@[expose] def stepM7 : RawBinaryStep :=
  { graph := ⟨[0, 1, 2, 3, 4, 5], [(0, 4), (4, 1), (4, 5), (5, 5), (0, 2), (1, 3)]⟩
    cert := ⟨[8, 4, 1, 10, 2, 6, 7, 5, 0, 9, 3, 11]⟩
    dInL := 0, dInR := 10, dOutL := 9, dOutR := 11 }

/-- Planar binary step for Gadget 8 (`M8`, with `outL = 2`, `outR = 3`, internal `4, 5`). -/
@[expose] def stepM8 : RawBinaryStep :=
  { graph := ⟨[0, 1, 2, 3, 4, 5], [(0, 4), (1, 4), (0, 5), (1, 5), (4, 2), (5, 3)]⟩
    cert := ⟨[4, 8, 6, 1, 0, 7, 2, 10, 3, 9, 5, 11]⟩
    dInL := 0, dInR := 6, dOutL := 9, dOutR := 11 }

/-- Planar binary step for Gadget 9 (`M9`). -/
@[expose] def stepM9 : RawBinaryStep :=
  { graph := ⟨[0, 1, 2, 3, 4, 5], [(0, 4), (4, 5), (4, 5), (5, 1), (0, 2), (1, 3)]⟩
    cert := ⟨[8, 2, 4, 6, 1, 3, 5, 10, 0, 9, 7, 11]⟩
    dInL := 0, dInR := 10, dOutL := 9, dOutR := 11 }

theorem isValidBinaryGadget_starterOpen : IsValidBinaryGadget starterOpen := by
  have hc : verifyGenusZero starterOpen.graph starterOpen.cert = true := by decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, hc, by decide, by decide, ?_⟩
  have hrot := (verifyGenusZero_eq_true_iff _ _).mp hc |>.1
  refine ⟨((1 : ℕ) : ℤ), ?_⟩; rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
  apply (Dart.indexEquiv starterOpen.graph).injective; apply Fin.ext
  change ((decode starterOpen.graph starterOpen.cert hrot).faceNext
      ((Dart.indexEquiv starterOpen.graph).symm ⟨0, by decide⟩)).index =
    ((Dart.indexEquiv starterOpen.graph).symm ⟨1, by decide⟩).index
  rw [decode_faceNext_index_of_table hrot (fun i => if i = 0 then 1 else 0)
    (by decide) (by decide)]
  have h0 : ((Dart.indexEquiv starterOpen.graph).symm ⟨0, by decide⟩).index = 0 :=
    congrArg Fin.val ((Dart.indexEquiv _).apply_symm_apply _)
  have h1 : ((Dart.indexEquiv starterOpen.graph).symm ⟨1, by decide⟩).index = 1 :=
    congrArg Fin.val ((Dart.indexEquiv _).apply_symm_apply _)
  rw [h0, h1]; rfl

private theorem isValidBinaryStep_of_faceTable (S : RawBinaryStep) (fn : ℕ → ℕ)
    (hV : S.graph.vertices = List.range S.graph.vertices.length)
    (h4 : 4 ≤ S.graph.vertices.length)
    (hend : ∀ e ∈ S.graph.edges, e.1 < S.graph.vertices.length ∧ e.2 < S.graph.vertices.length)
    (hd0 : vertDeg S.graph 0 = 2) (hd1 : vertDeg S.graph 1 = 2)
    (hd2 : vertDeg S.graph 2 = 1) (hd3 : vertDeg S.graph 3 = 1)
    (hrest : ∀ v < S.graph.vertices.length, 4 ≤ v → vertDeg S.graph v = 3)
    (hiL : S.dInL < 2 * S.graph.edges.length) (hiR : S.dInR < 2 * S.graph.edges.length)
    (hoL : S.dOutL < 2 * S.graph.edges.length) (hoR : S.dOutR < 2 * S.graph.edges.length)
    (hvIL : dartIdxVertex S.graph S.dInL = 0) (hvIR : dartIdxVertex S.graph S.dInR = 1)
    (hvOL : dartIdxVertex S.graph S.dOutL = 2) (hvOR : dartIdxVertex S.graph S.dOutR = 3)
    (hc : verifyGenusZero S.graph S.cert = true)
    (hfn : ∀ i < 2 * S.graph.edges.length,
      S.cert.successor.getD (fn i) 0 = (if i % 2 = 0 then i + 1 else i - 1))
    (hfn_lt : ∀ i < 2 * S.graph.edges.length, fn i < 2 * S.graph.edges.length)
    (kIn : ℕ) (hkIn : fn^[kIn] S.dInL = S.dInR)
    (nP : ℕ)
    (hP : (fn^[nP] S.dOutL = S.dOutR ∧
        ∀ j < nP, fn^[j + 1] S.dOutL ≠ S.dInL ∧ fn^[j + 1] S.dOutL ≠ S.dInR) ∨
      (fn^[nP] S.dOutR = S.dOutL ∧
        ∀ j < nP, fn^[j + 1] S.dOutR ≠ S.dInL ∧ fn^[j + 1] S.dOutR ≠ S.dInR)) :
    IsValidBinaryStep S := by
  refine ⟨hV, h4, hend, hd0, hd1, hd2, hd3, hrest, hiL, hiR, hoL, hoR, hvIL, hvIR, hvOL, hvOR,
    hc, hiL, hiR, hoL, hoR, ?_, nP, ?_⟩
  · have hrot := (verifyGenusZero_eq_true_iff _ _).mp hc |>.1
    have hiter : ∀ k (d : Dart S.graph),
        ((decode S.graph S.cert hrot).faceNext^[k] d).index = fn^[k] d.index := fun k d => by
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            decode_faceNext_index_of_table hrot fn hfn hfn_lt, ih]
    refine ⟨kIn, ?_⟩; rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
    apply (Dart.indexEquiv S.graph).injective; apply Fin.ext
    change (((decode S.graph S.cert hrot).faceNext^[kIn] _)).index =
      ((Dart.indexEquiv S.graph).symm ⟨S.dInR, hiR⟩).index
    rw [hiter]
    have h1 : ((Dart.indexEquiv S.graph).symm ⟨S.dInL, hiL⟩).index = S.dInL :=
      congrArg Fin.val ((Dart.indexEquiv _).apply_symm_apply _)
    have h2 : ((Dart.indexEquiv S.graph).symm ⟨S.dInR, hiR⟩).index = S.dInR :=
      congrArg Fin.val ((Dart.indexEquiv _).apply_symm_apply _)
    rw [h1, h2, hkIn]
  · have hrot := (verifyGenusZero_eq_true_iff _ _).mp hc |>.1
    have hiter : ∀ k (d : Dart S.graph),
        ((decode S.graph S.cert hrot).faceNext^[k] d).index = fn^[k] d.index := fun k d => by
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            decode_faceNext_index_of_table hrot fn hfn hfn_lt, ih]
    have hiL' : ((Dart.indexEquiv S.graph).symm ⟨S.dInL, hiL⟩).index = S.dInL :=
      congrArg Fin.val ((Dart.indexEquiv _).apply_symm_apply _)
    have hiR' : ((Dart.indexEquiv S.graph).symm ⟨S.dInR, hiR⟩).index = S.dInR :=
      congrArg Fin.val ((Dart.indexEquiv _).apply_symm_apply _)
    have hoL' : ((Dart.indexEquiv S.graph).symm ⟨S.dOutL, hoL⟩).index = S.dOutL :=
      congrArg Fin.val ((Dart.indexEquiv _).apply_symm_apply _)
    have hoR' : ((Dart.indexEquiv S.graph).symm ⟨S.dOutR, hoR⟩).index = S.dOutR :=
      congrArg Fin.val ((Dart.indexEquiv _).apply_symm_apply _)
    rcases hP with ⟨hr, ha⟩ | ⟨hr, ha⟩
    · left
      refine ⟨by
          apply (Dart.indexEquiv S.graph).injective; apply Fin.ext
          change (((decode S.graph S.cert hrot).faceNext^[nP] _)).index =
            ((Dart.indexEquiv S.graph).symm ⟨S.dOutR, hoR⟩).index
          rw [hiter, hoL', hoR', hr],
        fun j hj => ⟨fun h => (ha j hj).1 (by
            have := congrArg Dart.index h; rwa [hiter, hoL', hiL'] at this),
          fun h => (ha j hj).2 (by
            have := congrArg Dart.index h; rwa [hiter, hoL', hiR'] at this)⟩⟩
    · right
      refine ⟨by
          apply (Dart.indexEquiv S.graph).injective; apply Fin.ext
          change (((decode S.graph S.cert hrot).faceNext^[nP] _)).index =
            ((Dart.indexEquiv S.graph).symm ⟨S.dOutL, hoL⟩).index
          rw [hiter, hoR', hoL', hr],
        fun j hj => ⟨fun h => (ha j hj).1 (by
            have := congrArg Dart.index h; rwa [hiter, hoR', hiL'] at this),
          fun h => (ha j hj).2 (by
            have := congrArg Dart.index h; rwa [hiter, hoR', hiR'] at this)⟩⟩

theorem isValidBinaryStep_stepM4 : IsValidBinaryStep stepM4 := by
  let fn : ℕ → ℕ := fun i => [4, 2, 3, 0, 5, 1].getD i 0
  exact isValidBinaryStep_of_faceTable stepM4 fn (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    1 (by decide) 3 (Or.inr ⟨by decide, by decide⟩)

theorem isValidBinaryStep_stepM7 : IsValidBinaryStep stepM7 := by
  let fn : ℕ → ℕ := fun i => [2, 8, 10, 4, 7, 1, 6, 5, 9, 0, 11, 3].getD i 0
  exact isValidBinaryStep_of_faceTable stepM7 fn (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    2 (by decide) 7 (Or.inr ⟨by decide, by decide⟩)

theorem isValidBinaryStep_stepM8 : IsValidBinaryStep stepM8 := by
  let fn : ℕ → ℕ := fun i => [3, 4, 8, 6, 10, 0, 5, 2, 9, 1, 11, 7].getD i 0
  exact isValidBinaryStep_of_faceTable stepM8 fn (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    2 (by decide) 4 (Or.inl ⟨by decide, by decide⟩)

theorem isValidBinaryStep_stepM9 : IsValidBinaryStep stepM9 := by
  let fn : ℕ → ℕ := fun i => [4, 8, 5, 1, 6, 2, 10, 3, 9, 0, 11, 7].getD i 0
  exact isValidBinaryStep_of_faceTable stepM9 fn (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    3 (by decide) 5 (Or.inr ⟨by decide, by decide⟩)

private theorem sum_bool_fin0 (f : (Fin 0 → Bool) → ℂ) :
    (∑ σ : Fin 0 → Bool, f σ) = f Fin.elim0 := by
  rw [Finset.sum_eq_single Fin.elim0]
  · intro b _ hne; exact (hne (Subsingleton.elim _ _)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem sum_bool_fin2' (f : (Fin 2 → Bool) → ℂ) :
    (∑ σ : Fin 2 → Bool, f σ) =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    { toFun := fun t => ![t.1, t.2], invFun := fun σ => (σ 0, σ 1),
      left_inv := fun _ => rfl, right_inv := fun σ => by ext i; fin_cases i <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change (f ![true, true] + f ![true, false]) + (f ![false, true] + f ![false, false]) = _
  ring

private theorem binaryPairSig_eq_list (a b : ℂ) (B : RawBinaryGadget) (bL bR : Bool) :
    binaryPairSig a b B bL bR =
      ∑ σ : Fin B.graph.vertices.length → Bool,
        if (if h : B.tipL < B.graph.vertices.length then σ ⟨B.tipL, h⟩ else false) = bL ∧
           (if h : B.tipR < B.graph.vertices.length then σ ⟨B.tipR, h⟩ else false) = bR then
          (B.graph.edges.map fun e =>
            edgeWeight a 1 b (assignAt B.graph σ e.1) (assignAt B.graph σ e.2)).prod
        else 0 := by
  rw [binaryPairSig_eq_sum]
  refine Finset.sum_congr rfl fun σ _ => if_congr Iff.rfl ?_ rfl
  rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp

theorem starterOpen_sig (a b : ℂ) :
    IsSymBinaryGadget a b starterOpen ∧ binarySymVec a b starterOpen = starterVec a b := by
  constructor
  · apply IsSymBinaryGadget.intro
    rw [binaryPairSig_eq_list, binaryPairSig_eq_list]
    dsimp only [starterOpen]
    change (∑ σ : Fin 2 → Bool, _) = ∑ σ : Fin 2 → Bool, _
    rw [sum_bool_fin2', sum_bool_fin2']
    simp [assignAt_eq_of_lt]
  · ext i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [binarySymVec_zero, starterVec_zero, binaryPairSig_eq_list, starterOpen]
      change (∑ σ : Fin 2 → Bool, _) = _; rw [sum_bool_fin2']; simp [assignAt_eq_of_lt]
    · simp only [binarySymVec_one, starterVec_one, binaryPairSig_eq_list, starterOpen]
      change (∑ σ : Fin 2 → Bool, _) = _; rw [sum_bool_fin2']; simp [assignAt_eq_of_lt]
    · simp only [binarySymVec_two, starterVec_two, binaryPairSig_eq_list, starterOpen]
      change (∑ σ : Fin 2 → Bool, _) = _; rw [sum_bool_fin2']; simp [assignAt_eq_of_lt]

private theorem eval_binStep0 (a b : ℂ) (S : RawBinaryStep) (h : S.graph.vertices.length - 4 = 0)
    (iL iR oL oR : Bool) :
    binaryStepKernel a b S iL iR oL oR =
      (S.graph.edges.map fun e =>
        let val (v : ℕ) : Bool :=
          if v = 0 then iL else if v = 1 then iR else if v = 2 then oL else if v = 3 then oR
          else false
        edgeWeight a 1 b (val e.1) (val e.2)).prod := by
  rw [binaryStepKernel_eq_sum]
  rw [← Equiv.sum_comp (Equiv.arrowCongr (finCongr h.symm) (Equiv.refl Bool)), sum_bool_fin0]
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_ofFn, List.getElem_map]
    have hne : ∀ v : ℕ, ¬ v - 4 < S.graph.vertices.length - 4 := fun v => by omega
    simp [hne]

private theorem eval_binStep2 (a b : ℂ) (S : RawBinaryStep) (h : S.graph.vertices.length - 4 = 2)
    (iL iR oL oR : Bool) :
    binaryStepKernel a b S iL iR oL oR =
      ∑ p : Bool × Bool, (S.graph.edges.map fun e =>
        let val (v : ℕ) : Bool :=
          if v = 0 then iL else if v = 1 then iR else if v = 2 then oL else if v = 3 then oR
          else if v = 4 then p.1 else if v = 5 then p.2 else false
        edgeWeight a 1 b (val e.1) (val e.2)).prod := by
  rw [binaryStepKernel_eq_sum]
  let e : (Bool × Bool) ≃ (Fin (S.graph.vertices.length - 4) → Bool) :=
    { toFun := fun p k => if k.val = 0 then p.1 else p.2
      invFun := fun σ => (σ ⟨0, by omega⟩, σ ⟨1, by omega⟩)
      left_inv := fun _ => rfl
      right_inv := fun σ => by
        funext ⟨k, hk⟩
        have hk2 : k = 0 ∨ k = 1 := by omega
        rcases hk2 with rfl | rfl <;> rfl }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← List.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_ofFn, List.getElem_map]
    have hval : ∀ v : ℕ,
        (if v = 0 then iL else if v = 1 then iR else if v = 2 then oL else if v = 3 then oR
         else if hv : v - 4 < S.graph.vertices.length - 4 then e p ⟨v - 4, hv⟩ else false) =
        (if v = 0 then iL else if v = 1 then iR else if v = 2 then oL else if v = 3 then oR
         else if v = 4 then p.1 else if v = 5 then p.2 else false) := fun v => by
      by_cases h0 : v = 0; · simp [h0]
      by_cases h1 : v = 1; · simp [h1]
      by_cases h2 : v = 2; · simp [h2]
      by_cases h3 : v = 3; · simp [h3]
      by_cases h4 : v = 4
      · subst h4
        simp only [show ¬ (4 : ℕ) = 0 by decide, show ¬ (4 : ℕ) = 1 by decide,
          show ¬ (4 : ℕ) = 2 by decide, show ¬ (4 : ℕ) = 3 by decide, ↓reduceIte,
          show 4 - 4 < S.graph.vertices.length - 4 by omega, ↓reduceDIte]
        rfl
      by_cases h5 : v = 5
      · subst h5
        simp only [show ¬ (5 : ℕ) = 0 by decide, show ¬ (5 : ℕ) = 1 by decide,
          show ¬ (5 : ℕ) = 2 by decide, show ¬ (5 : ℕ) = 3 by decide,
          show ¬ (5 : ℕ) = 4 by decide, ↓reduceIte,
          show 5 - 4 < S.graph.vertices.length - 4 by omega, ↓reduceDIte]
        rfl
      have hgt : ¬ v - 4 < S.graph.vertices.length - 4 := by omega
      simp [h0, h1, h2, h3, h4, h5, hgt]
    have hi' : i < S.graph.edges.length := by simpa using hi
    rw [hval (S.graph.edges[i]'hi').1, hval (S.graph.edges[i]'hi').2]

theorem stepM4_sig (a b : ℂ) :
    IsSymBinaryStep a b stepM4 ∧ binaryStepMat a b stepM4 = M4 a b := by
  have h0 : stepM4.graph.vertices.length - 4 = 0 := rfl
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · simp only [eval_binStep0 a b stepM4 h0]; simp [stepM4]
    · simp only [eval_binStep0 a b stepM4 h0]; simp [stepM4]; ring
    · simp only [eval_binStep0 a b stepM4 h0]; simp [stepM4]
  · ext i j
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [binaryStepMat_row_zero, M4_row_zero]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
           Matrix.head_cons, Matrix.tail_cons, eval_binStep0 a b stepM4 h0]; simp [stepM4])
      all_goals ring
    · rw [binaryStepMat_row_one, M4_row_one]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
           Matrix.head_cons, Matrix.tail_cons, eval_binStep0 a b stepM4 h0]; simp [stepM4])
      all_goals ring
    · rw [binaryStepMat_row_two, M4_row_two]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
           Matrix.head_cons, Matrix.tail_cons, eval_binStep0 a b stepM4 h0]; simp [stepM4])
      all_goals ring

theorem stepM7_sig (a b : ℂ) :
    IsSymBinaryStep a b stepM7 ∧ binaryStepMat a b stepM7 = M7 a b := by
  have h2 : stepM7.graph.vertices.length - 4 = 2 := rfl
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · simp only [eval_binStep2 a b stepM7 h2]; simp [stepM7, Fintype.sum_prod_type]
    · simp only [eval_binStep2 a b stepM7 h2]; simp [stepM7, Fintype.sum_prod_type]; ring
    · simp only [eval_binStep2 a b stepM7 h2]; simp [stepM7, Fintype.sum_prod_type]
  · ext i j
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [binaryStepMat_row_zero, M7_row_zero]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
           Matrix.head_cons, Matrix.tail_cons, eval_binStep2 a b stepM7 h2]
         simp [stepM7, Fintype.sum_prod_type]; ring)
    · rw [binaryStepMat_row_one, M7_row_one]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
           Matrix.head_cons, Matrix.tail_cons, eval_binStep2 a b stepM7 h2]
         simp [stepM7, Fintype.sum_prod_type]; ring)
    · rw [binaryStepMat_row_two, M7_row_two]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
           Matrix.head_cons, Matrix.tail_cons, eval_binStep2 a b stepM7 h2]
         simp [stepM7, Fintype.sum_prod_type]; ring)

theorem stepM8_sig (a b : ℂ) :
    IsSymBinaryStep a b stepM8 ∧ binaryStepMat a b stepM8 = M8 a b := by
  have h2 : stepM8.graph.vertices.length - 4 = 2 := rfl
  constructor
  · refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [eval_binStep2 a b stepM8 h2]; simp [stepM8, Fintype.sum_prod_type]; ring)
  · ext i j
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [binaryStepMat_row_zero, M8_row_zero]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
           Matrix.head_cons, Matrix.tail_cons, eval_binStep2 a b stepM8 h2]
         simp [stepM8, Fintype.sum_prod_type]; ring)
    · rw [binaryStepMat_row_one, M8_row_one]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
           Matrix.head_cons, Matrix.tail_cons, eval_binStep2 a b stepM8 h2]
         simp [stepM8, Fintype.sum_prod_type]; ring)
    · rw [binaryStepMat_row_two, M8_row_two]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
           Matrix.head_cons, Matrix.tail_cons, eval_binStep2 a b stepM8 h2]
         simp [stepM8, Fintype.sum_prod_type]; ring)

theorem stepM9_sig (a b : ℂ) :
    IsSymBinaryStep a b stepM9 ∧ binaryStepMat a b stepM9 = M9 a b := by
  have h2 : stepM9.graph.vertices.length - 4 = 2 := rfl
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · simp only [eval_binStep2 a b stepM9 h2]; simp [stepM9, Fintype.sum_prod_type]
    · simp only [eval_binStep2 a b stepM9 h2]; simp [stepM9, Fintype.sum_prod_type]; ring
    · simp only [eval_binStep2 a b stepM9 h2]; simp [stepM9, Fintype.sum_prod_type]
  · ext i j
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [binaryStepMat_row_zero, M9_row_zero]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
           Matrix.head_cons, Matrix.tail_cons, eval_binStep2 a b stepM9 h2]
         simp [stepM9, Fintype.sum_prod_type]; ring)
    · rw [binaryStepMat_row_one, M9_row_one]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
           Matrix.head_cons, Matrix.tail_cons, eval_binStep2 a b stepM9 h2]
         simp [stepM9, Fintype.sum_prod_type]; ring)
    · rw [binaryStepMat_row_two, M9_row_two]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
           Matrix.head_cons, Matrix.tail_cons, eval_binStep2 a b stepM9 h2]
         simp [stepM9, Fintype.sum_prod_type]; ring)

/-! ### Finisher-Indexed Planar Binary Interpolation Gadgets (`F`, `F M₄`, `F M₄²` / `F M₅`) -/

/-- Planar unary gadget obtained by iterating binary step `S` `k` times from `starterOpen`,
applying the `r`-th finisher prefix (`r = 0`: `I`, `r = 1`: `M₄`, `r = 2`: `M₅` if `useM5` else
`M₄²`), and closing with `closeWithF`. -/
@[expose] def binFinisherGadget (S : RawBinaryStep) (useM5 : Bool) (r : Fin 3) (k : ℕ) :
    RawUnaryGadget :=
  let B := iterBinaryStep S starterOpen k
  match r.val with
  | 0 => closeWithF B
  | 1 => closeWithF (stackBinaryStep stepM4 B)
  | _ => closeWithF
      (if useM5 then stackM5 B else stackBinaryStep stepM4 (stackBinaryStep stepM4 B))

theorem isValidUnaryGadget_binFinisherGadget {S : RawBinaryStep} (hS : IsValidBinaryStep S)
    (useM5 : Bool) (r : Fin 3) (k : ℕ) :
    IsValidUnaryGadget (binFinisherGadget S useM5 r k) := by
  have hB := isValidBinaryGadget_iterBinaryStep hS isValidBinaryGadget_starterOpen k
  fin_cases r
  · exact isValidUnaryGadget_closeWithF hB
  · exact isValidUnaryGadget_closeWithF
      (isValidBinaryGadget_stackBinaryStep isValidBinaryStep_stepM4 hB)
  · dsimp only [binFinisherGadget]
    cases useM5
    · exact isValidUnaryGadget_closeWithF
        (isValidBinaryGadget_stackBinaryStep isValidBinaryStep_stepM4
          (isValidBinaryGadget_stackBinaryStep isValidBinaryStep_stepM4 hB))
    · exact isValidUnaryGadget_closeWithF (isValidBinaryGadget_stackM5 hB)

theorem unaryDanglingSig_binFinisherGadget (a b : ℂ) {S : RawBinaryStep}
    (hS : IsValidBinaryStep S) (hSym : IsSymBinaryStep a b S) (useM5 : Bool) (r : Fin 3) (k : ℕ) :
    unaryDanglingSig a b (binFinisherGadget S useM5 r k) =
      (match r.val with
        | 0 => finisherMat a b
        | 1 => finisherMat a b * M4 a b
        | _ => finisherMat a b * (if useM5 then M5 a b else M4 a b * M4 a b)) *ᵥ
        ((binaryStepMat a b S) ^ k *ᵥ starterVec a b) := by
  have hB := isValidBinaryGadget_iterBinaryStep hS isValidBinaryGadget_starterOpen k
  obtain ⟨hSymSt, hVecSt⟩ := starterOpen_sig a b
  obtain ⟨hSymB, hVecB⟩ := binarySymVec_iterBinaryStep a b hS hSym
    isValidBinaryGadget_starterOpen hSymSt k
  rw [hVecSt] at hVecB
  obtain ⟨hSym4, hMat4⟩ := stepM4_sig a b
  rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
  · change unaryDanglingSig a b (closeWithF (iterBinaryStep S starterOpen k)) =
      finisherMat a b *ᵥ ((binaryStepMat a b S) ^ k *ᵥ starterVec a b)
    rw [unaryDanglingSig_closeWithF a b hB, hVecB]
  · change unaryDanglingSig a b
        (closeWithF (stackBinaryStep stepM4 (iterBinaryStep S starterOpen k))) =
      (finisherMat a b * M4 a b) *ᵥ ((binaryStepMat a b S) ^ k *ᵥ starterVec a b)
    have hB1 := isValidBinaryGadget_stackBinaryStep isValidBinaryStep_stepM4 hB
    obtain ⟨_, hVec1⟩ := binarySymVec_stackBinaryStep a b isValidBinaryStep_stepM4 hSym4 hB hSymB
    rw [unaryDanglingSig_closeWithF a b hB1, hVec1, hMat4, hVecB, Matrix.mulVec_mulVec]
  · cases useM5
    · change unaryDanglingSig a b (closeWithF (stackBinaryStep stepM4
          (stackBinaryStep stepM4 (iterBinaryStep S starterOpen k)))) =
        (finisherMat a b * (M4 a b * M4 a b)) *ᵥ ((binaryStepMat a b S) ^ k *ᵥ starterVec a b)
      have hB1 := isValidBinaryGadget_stackBinaryStep isValidBinaryStep_stepM4 hB
      have hB2 := isValidBinaryGadget_stackBinaryStep isValidBinaryStep_stepM4 hB1
      obtain ⟨hSym1, hVec1⟩ :=
        binarySymVec_stackBinaryStep a b isValidBinaryStep_stepM4 hSym4 hB hSymB
      obtain ⟨_, hVec2⟩ :=
        binarySymVec_stackBinaryStep a b isValidBinaryStep_stepM4 hSym4 hB1 hSym1
      rw [unaryDanglingSig_closeWithF a b hB2, hVec2, hVec1, hMat4, hVecB]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · change unaryDanglingSig a b (closeWithF (stackM5 (iterBinaryStep S starterOpen k))) =
        (finisherMat a b * M5 a b) *ᵥ ((binaryStepMat a b S) ^ k *ᵥ starterVec a b)
      have hB5 := isValidBinaryGadget_stackM5 hB
      obtain ⟨_, hVec5⟩ := binarySymVec_stackM5 a b hB hSymB
      rw [unaryDanglingSig_closeWithF a b hB5, hVec5, hVecB, Matrix.mulVec_mulVec]

theorem computableInPolyTime_binFinisherGadget {S : RawBinaryStep} (hS : IsValidBinaryStep S)
    (useM5 : Bool) (r : Fin 3) :
    ComputableInPolyTime (binFinisherGadget S useM5 r) encUnary encRawUnaryGadget := by
  have hIter := computableInPolyTime_iterBinaryStep hS isValidBinaryGadget_starterOpen
  have hM4 := computableInPolyTime_stackBinaryStep stepM4
  fin_cases r
  · exact computableInPolyTime_closeWithF.comp hIter
  · exact computableInPolyTime_closeWithF.comp (hM4.comp hIter)
  · cases useM5
    · exact computableInPolyTime_closeWithF.comp (hM4.comp (hM4.comp hIter))
    · exact computableInPolyTime_closeWithF.comp (computableInPolyTime_stackM5.comp hIter)

end Papers.arxiv_1001_0464
