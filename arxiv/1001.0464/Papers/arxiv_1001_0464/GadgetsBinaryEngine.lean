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

public import Papers.arxiv_1001_0464.GadgetsBinary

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
# Planar Binary Stacking Engine Verification (`stackBinaryStep` & `iterBinaryStep`)

Proves genus-zero cofaciality preservation (`isValidBinaryGadget_stackBinaryStep`,
`isValidBinaryGadget_iterBinaryStep`), exact `3 × 3` symmetric transfer-matrix multiplication
(`binarySymVec_stackBinaryStep`, `binarySymVec_iterBinaryStep`), and polynomial-time compilation
(`computableInPolyTime_stackBinaryStep`, `computableInPolyTime_iterBinaryStep`) for the unified
two-swap binary gadget stacking engine.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM
open scoped Matrix BigOperators

private theorem dart_index_finCongr {G H : Graph} (h : G.edges.length = H.edges.length)
    (d : Dart G) :
    Dart.index (G := H) (((finCongr h).prodCongr (Equiv.refl Bool)) d) = d.index := by
  rcases d with ⟨⟨_, _⟩, _⟩; rfl

private theorem dart_index_relabelEquiv (G : Graph) (f : ℕ → ℕ) (d : Dart G) :
    (Dart.relabelEquiv G f d).index = d.index := by
  rcases d with ⟨⟨_, _⟩, _⟩; rfl

private theorem dart_index_mergeDartEquiv {G : Graph} (d1 d2 d : Dart G) :
    (mergeDartEquiv d1 d2 d).index = d.index := by
  rcases d with ⟨⟨_, _⟩, _⟩; rfl

theorem isValidBinaryGadget_stackBinaryStep {S : RawBinaryStep} {B : RawBinaryGadget}
    (hS : IsValidBinaryStep S) (hB : IsValidBinaryGadget B) :
    IsValidBinaryGadget (stackBinaryStep S B) := by
  obtain ⟨hBV, hBL, hBR, hBLR, hBend, hBdegL, hBdegR, hBdegO, hBdL, hBdR, hBdLV, hBdRV,
    hBgen, _, _, hBface⟩ := hB
  obtain ⟨hSV, hSn, hSend, hS0, hS1, hS2, hS3, hSrest, hSinL, hSinR, hSoutL, hSoutR,
    hSinLV, hSinRV, hSoutLV, hSoutRV, hSgen, _, _, _, _, hSfaceIn, nPath, hPath⟩ := hS
  set nB := B.graph.vertices.length
  set nS := S.graph.vertices.length
  set mB := B.graph.edges.length
  let remap : ℕ → ℕ := fun v => if v = 0 then B.tipL else if v = 1 then B.tipR else nB + (v - 2)
  have hremap_lt : ∀ v < nS, remap v < nB + (nS - 2) := fun v hv => by
    dsimp only [remap]; split_ifs <;> omega
  have hremap_inj : Function.Injective remap := fun x y hxy => by
    dsimp only [remap] at hxy
    have hBL' : B.tipL < nB := hBL
    have hBR' : B.tipR < nB := hBR
    split_ifs at hxy <;> omega
  have hB_decl : ∀ v ∈ B.graph.incidenceVertices, v ∈ B.graph.vertices := by
    rw [endpointsDeclared_iff]; intro e he; rw [hBV]
    exact ⟨List.mem_range.mpr (hBend e he).1, List.mem_range.mpr (hBend e he).2⟩
  have hS_decl : ∀ v ∈ S.graph.incidenceVertices, v ∈ S.graph.vertices := by
    rw [endpointsDeclared_iff]; intro e he; rw [hSV]
    exact ⟨List.mem_range.mpr (hSend e he).1, List.mem_range.mpr (hSend e he).2⟩
  have hGlen : (stackBinaryStep S B).graph.vertices.length = nB + (nS - 2) := by
    simp [nB, nS]
  have hElen : (stackBinaryStep S B).graph.edges.length = mB + S.graph.edges.length := by
    rw [stackBinaryStep_graph_edges]; simp [mB]
  have hdeg_split : ∀ v < nB + (nS - 2),
      vertDeg (stackBinaryStep S B).graph v =
        (if v < nB then vertDeg B.graph v else 0) +
        (if v = B.tipL then vertDeg S.graph 0
         else if v = B.tipR then vertDeg S.graph 1
         else if nB ≤ v then vertDeg S.graph (v - nB + 2) else 0) := by
    intro v hv
    have happ : vertDeg (stackBinaryStep S B).graph v =
        vertDeg B.graph v +
          vertDeg ⟨B.graph.vertices, S.graph.edges.map fun e => (remap e.1, remap e.2)⟩ v := by
      rw [vertDeg_congr_edges (G₂ := ⟨B.graph.vertices,
            B.graph.edges ++ S.graph.edges.map fun e => (remap e.1, remap e.2)⟩)
            (stackBinaryStep_graph_edges S B),
          vertDeg_append]
    rw [happ]
    congr 1
    · by_cases hlt : v < nB
      · rw [ite_eq_left hlt]
      · rw [ite_eq_right hlt]
        exact vertDeg_eq_zero_of_forall fun e he => by
          have := hBend e he; exact ⟨by omega, by omega⟩
    · by_cases h1 : v = B.tipL
      · subst h1; rw [ite_eq_left rfl]
        have hr : remap 0 = B.tipL := rfl
        rw [← hr]
        exact vertDeg_relabel_inj S.graph.edges remap 0 (fun _ _ =>
          ⟨⟨fun h => hremap_inj h, congrArg remap⟩, ⟨fun h => hremap_inj h, congrArg remap⟩⟩)
          B.graph.vertices S.graph.vertices
      · rw [ite_eq_right h1]
        by_cases h2 : v = B.tipR
        · subst h2; rw [ite_eq_left rfl]
          have hr : remap 1 = B.tipR := rfl
          rw [← hr]
          exact vertDeg_relabel_inj S.graph.edges remap 1 (fun _ _ =>
            ⟨⟨fun h => hremap_inj h, congrArg remap⟩, ⟨fun h => hremap_inj h, congrArg remap⟩⟩)
            B.graph.vertices S.graph.vertices
        · rw [ite_eq_right h2]
          by_cases h3 : nB ≤ v
          · rw [ite_eq_left h3]
            have hr : remap (v - nB + 2) = v := by
              simp only [remap, show v - nB + 2 ≠ 0 by omega, show v - nB + 2 ≠ 1 by omega,
                ↓reduceIte]
              omega
            conv_lhs => rw [← hr]
            exact vertDeg_relabel_inj S.graph.edges remap (v - nB + 2) (fun _ _ =>
              ⟨⟨fun h => hremap_inj h, congrArg remap⟩, ⟨fun h => hremap_inj h, congrArg remap⟩⟩)
              B.graph.vertices S.graph.vertices
          · rw [ite_eq_right h3]
            exact vertDeg_eq_zero_of_forall fun p hp => by
              obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
              constructor <;> (dsimp only [remap]; split_ifs <;> omega)
  have hdartV : ∀ idx < 2 * S.graph.edges.length, ∀ out : ℕ, 2 ≤ out →
      dartIdxVertex S.graph idx = out →
      dartIdxVertex (stackBinaryStep S B).graph (2 * mB + idx) = nB + (out - 2) := by
    intro idx hidx out hout hdv
    rw [dartIdxVertex_eq_ite, stackBinaryStep_graph_edges]
    have hdiv : (2 * mB + idx) / 2 = mB + idx / 2 := by omega
    have hmod : (2 * mB + idx) % 2 = idx % 2 := by omega
    have hltS : idx / 2 < S.graph.edges.length := by omega
    rw [hdiv, hmod, List.getD_eq_getElem _ _ (by simp [mB]; omega),
      List.getElem_append_right (by simp [mB]), List.getElem_map]
    have hsub : mB + idx / 2 - B.graph.edges.length = idx / 2 := by omega
    simp only [hsub]
    rw [dartIdxVertex_eq_ite, List.getD_eq_getElem _ _ hltS] at hdv
    by_cases hpar : idx % 2 = 0
    · simp only [hpar, ↓reduceIte] at hdv ⊢
      rw [hdv]; dsimp only [nB]; split_ifs <;> omega
    · simp only [hpar, ↓reduceIte] at hdv ⊢
      rw [hdv]; dsimp only [nB]; split_ifs <;> omega
  refine ⟨by simp, by simp; omega, by simp; omega, by simp, ?_, ?_, ?_, ?_,
    by simp [hElen]; omega, by simp [hElen]; omega,
    by simpa [nB, mB] using hdartV S.dOutL hSoutL 2 le_rfl hSoutLV,
    by simpa [nB, mB] using hdartV S.dOutR hSoutR 3 (by omega) hSoutRV, ?_⟩
  · intro e he; rw [hGlen]
    rcases List.mem_append.mp he with he | he
    · exact ⟨by have := (hBend e he).1; omega, by have := (hBend e he).2; omega⟩
    · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
      exact ⟨hremap_lt _ (hSend e0 he0).1, hremap_lt _ (hSend e0 he0).2⟩
  · change vertDeg (stackBinaryStep S B).graph nB = 1
    rw [hdeg_split nB (by omega)]
    simp [hS2, show nB ≠ B.tipL by omega, show nB ≠ B.tipR by omega]
  · change vertDeg (stackBinaryStep S B).graph (nB + 1) = 1
    rw [hdeg_split (nB + 1) (by omega)]
    simp [hS3, show ¬ nB + 1 < nB by omega, show nB + 1 ≠ B.tipL by omega,
      show nB + 1 ≠ B.tipR by omega]
  · intro v hv hneL hneR
    rw [hGlen] at hv
    change v ≠ nB at hneL
    change v ≠ nB + 1 at hneR
    rw [hdeg_split v hv]
    by_cases hlt : v < nB
    · by_cases h1 : v = B.tipL
      · subst h1; simp [hlt, hBdegL, hS0]
      · by_cases h2 : v = B.tipR
        · subst h2; simp [hlt, h1, hBdegR, hS1]
        · simp [hlt, h1, h2, show ¬ nB ≤ v by omega, hBdegO v hlt h1 h2]
    · have hge : nB ≤ v := by omega
      have hne1 : v ≠ B.tipL := by omega
      have hne2 : v ≠ B.tipR := by omega
      simp only [hlt, hne1, hne2, hge, ↓reduceIte, zero_add]
      exact hSrest (v - nB + 2) (by omega) (by omega)
  · -- Genus zero + cofaciality via appendDisjoint → Swap 1 → Swap 2 → cleanup → relabel
    let Ssh := shiftGraph nB S.graph
    have hSsh_decl : ∀ v ∈ Ssh.incidenceVertices, v ∈ Ssh.vertices :=
      endpoints_declared_relabel S.graph (fun v => nB + v) hS_decl
    have hSsh_gen : verifyGenusZero Ssh S.cert = true :=
      verifyGenusZero_shiftGraph nB hS_decl hSgen
    have hdisj : ∀ v ∈ B.graph.vertices, ∀ w ∈ Ssh.vertices, v ≠ w := by
      intro v hv w hw; rw [hBV] at hv; have hv' := List.mem_range.mp hv
      obtain ⟨w0, _, rfl⟩ := List.mem_map.mp hw; omega
    let H1 := appendDisjointGraph B.graph Ssh
    let c1 := appendDisjointCert mB B.cert S.cert
    have hH1_decl : ∀ v ∈ H1.incidenceVertices, v ∈ H1.vertices :=
      endpointsDeclared_appendDisjointGraph hB_decl hSsh_decl
    have hH1_gen : verifyGenusZero H1 c1 = true :=
      verifyGenusZero_appendDisjoint hB_decl hSsh_decl hdisj hBgen hSsh_gen
    have hH1_rot : verifyRotation H1 c1 = true := (verifyGenusZero_eq_true_iff _ _).mp hH1_gen |>.1
    have hB_rot : verifyRotation B.graph B.cert = true :=
      (verifyGenusZero_eq_true_iff _ _).mp hBgen |>.1
    have hS_rot : verifyRotation S.graph S.cert = true :=
      (verifyGenusZero_eq_true_iff _ _).mp hSgen |>.1
    have hSsh_rot : verifyRotation Ssh S.cert = true :=
      (verifyGenusZero_eq_true_iff _ _).mp hSsh_gen |>.1
    let eB := Dart.indexEquiv B.graph
    let eS := Dart.indexEquiv S.graph
    let xBL := eB.symm ⟨B.dartL, hBdL⟩
    let xBR := eB.symm ⟨B.dartR, hBdR⟩
    let xSInL := eS.symm ⟨S.dInL, hSinL⟩
    let xSInR := eS.symm ⟨S.dInR, hSinR⟩
    let xSOutL := eS.symm ⟨S.dOutL, hSoutL⟩
    let xSOutR := eS.symm ⟨S.dOutR, hSoutR⟩
    let dL1 : Dart H1 := appendDisjointDartL (G := B.graph) (H := Ssh) xBL
    let dR1 : Dart H1 := appendDisjointDartL (G := B.graph) (H := Ssh) xBR
    let dInL1 : Dart H1 :=
      appendDisjointDartR (G := B.graph) (H := Ssh)
        (Dart.relabelEquiv S.graph (fun v => nB + v) xSInL)
    let dInR1 : Dart H1 :=
      appendDisjointDartR (G := B.graph) (H := Ssh)
        (Dart.relabelEquiv S.graph (fun v => nB + v) xSInR)
    let dOutL1 : Dart H1 :=
      appendDisjointDartR (G := B.graph) (H := Ssh)
        (Dart.relabelEquiv S.graph (fun v => nB + v) xSOutL)
    let dOutR1 : Dart H1 :=
      appendDisjointDartR (G := B.graph) (H := Ssh)
        (Dart.relabelEquiv S.graph (fun v => nB + v) xSOutR)
    have hIdxL1 : dL1.index = B.dartL := by
      have : xBL.index = B.dartL := congrArg Fin.val (eB.apply_symm_apply _)
      simpa [dL1] using this
    have hIdxR1 : dR1.index = B.dartR := by
      have : xBR.index = B.dartR := congrArg Fin.val (eB.apply_symm_apply _)
      simpa [dR1] using this
    have hIdxR : ∀ d : Dart S.graph,
        (appendDisjointDartR (G := B.graph) (H := Ssh)
          (Dart.relabelEquiv S.graph (fun v => nB + v) d)).index = 2 * mB + d.index := fun d => by
      let d' : Dart Ssh := Dart.relabelEquiv S.graph (fun v => nB + v) d
      refine (appendDisjointDartR_index (G := B.graph) (H := Ssh) d').trans ?_
      change 2 * mB + (Dart.relabelEquiv S.graph (fun v => nB + v) d).index = 2 * mB + d.index
      rw [dart_index_relabelEquiv]
    have hIdxInL1 : dInL1.index = 2 * mB + S.dInL := by
      rw [hIdxR]; exact congrArg (2 * mB + ·) (congrArg Fin.val (eS.apply_symm_apply _))
    have hIdxInR1 : dInR1.index = 2 * mB + S.dInR := by
      rw [hIdxR]; exact congrArg (2 * mB + ·) (congrArg Fin.val (eS.apply_symm_apply _))
    have hIdxOutL1 : dOutL1.index = 2 * mB + S.dOutL := by
      rw [hIdxR]; exact congrArg (2 * mB + ·) (congrArg Fin.val (eS.apply_symm_apply _))
    have hIdxOutR1 : dOutR1.index = 2 * mB + S.dOutR := by
      rw [hIdxR]; exact congrArg (2 * mB + ·) (congrArg Fin.val (eS.apply_symm_apply _))
    have hvL : ∀ d : Dart B.graph,
        (appendDisjointDartL (G := B.graph) (H := Ssh) d).vertex = d.vertex :=
      fun d => appendDisjointDartL_vertex d
    have hvL1 : dL1.vertex = B.tipL := by
      rw [hvL, ← dartIdxVertex_eq_dart_vertex xBL,
        show xBL.index = B.dartL from congrArg Fin.val (eB.apply_symm_apply _), hBdLV]
    have hvR1 : dR1.vertex = B.tipR := by
      rw [hvL, ← dartIdxVertex_eq_dart_vertex xBR,
        show xBR.index = B.dartR from congrArg Fin.val (eB.apply_symm_apply _), hBdRV]
    have hvS1 : ∀ d : Dart S.graph,
        (appendDisjointDartR (G := B.graph) (H := Ssh)
          (Dart.relabelEquiv S.graph (fun v => nB + v) d)).vertex = nB + d.vertex := fun d => by
      let d' : Dart Ssh := Dart.relabelEquiv S.graph (fun v => nB + v) d
      refine (appendDisjointDartR_vertex (G := B.graph) (H := Ssh) d').trans ?_
      rcases d with ⟨⟨i, hi⟩, b⟩
      have hr : d' = (⟨i, by simp [Ssh, shiftGraph_edges, hi]⟩, b) := rfl
      rw [hr]
      cases b <;> simp [Dart.vertex, Graph.edgeEndpoint, Ssh, shiftGraph_edges, hi]
    have hvInL1 : dInL1.vertex = nB := by
      rw [hvS1, ← dartIdxVertex_eq_dart_vertex xSInL,
        show xSInL.index = S.dInL from congrArg Fin.val (eS.apply_symm_apply _), hSinLV]; omega
    have hvInR1 : dInR1.vertex = nB + 1 := by
      rw [hvS1, ← dartIdxVertex_eq_dart_vertex xSInR,
        show xSInR.index = S.dInR from congrArg Fin.val (eS.apply_symm_apply _), hSinRV]
    have hne1 : dL1.vertex ≠ dInL1.vertex := by rw [hvL1, hvInL1]; omega
    have hnc1 : ¬ SameComponent H1 dL1.vertex dInL1.vertex := by
      rw [hvL1, hvInL1]
      refine not_sameComponent_appendDisjoint hB_decl hSsh_decl hdisj
        (by rw [hBV]; exact List.mem_range.mpr hBL) ?_
      simp only [Ssh, shiftGraph_vertices, hSV, List.mem_map, List.mem_range]
      exact ⟨0, by omega, by omega⟩
    let H2 := mergeGraph dL1 dInL1
    let c2 := certSwap c1 dL1.index dInL1.index
    have hH2_gen : verifyGenusZero H2 c2 = true :=
      verifyGenusZero_mergeVertices hH1_decl hH1_gen dL1 dInL1 hne1 hnc1
    have hH2_rot : verifyRotation H2 c2 = true := (verifyGenusZero_eq_true_iff _ _).mp hH2_gen |>.1
    have hH2_decl : ∀ v ∈ H2.incidenceVertices, v ∈ H2.vertices :=
      endpoints_declared_relabel H1 _ hH1_decl
    obtain ⟨hfn1L, hfn1R, hfn1Disj⟩ := decode_appendDisjoint_faceNext hB_rot hSsh_rot hH1_rot
    have hfn1_iterL : ∀ k (g : Dart B.graph),
        (decode H1 c1 hH1_rot).faceNext^[k] (appendDisjointDartL g) =
          appendDisjointDartL ((decode B.graph B.cert hB_rot).faceNext^[k] g) := fun k g => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hfn1L]
    have hfn1_iterR : ∀ k (s : Dart S.graph),
        (decode H1 c1 hH1_rot).faceNext^[k]
            (appendDisjointDartR (G := B.graph) (H := Ssh)
              (Dart.relabelEquiv S.graph (fun v => nB + v) s)) =
          appendDisjointDartR (G := B.graph) (H := Ssh)
            (Dart.relabelEquiv S.graph (fun v => nB + v)
              ((decode S.graph S.cert hS_rot).faceNext^[k] s)) := fun k s => by
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          exact (hfn1R (Dart.relabelEquiv S.graph (fun v => nB + v) _)).trans
            (congrArg (appendDisjointDartR (G := B.graph) (H := Ssh))
              (decode_relabel_faceNext (fun v => nB + v) hS_rot hSsh_rot _))
    have hsc1L : (decode H1 c1 hH1_rot).faceNext.SameCycle dL1 dR1 := by
      obtain ⟨k, hk⟩ := hBface.exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow] at hk
      refine ⟨k, ?_⟩
      rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
      have h := hfn1_iterL k xBL
      rw [hk] at h
      exact h
    have hsc1R : (decode H1 c1 hH1_rot).faceNext.SameCycle dInL1 dInR1 := by
      obtain ⟨k, hk⟩ := hSfaceIn.exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow] at hk
      refine ⟨k, ?_⟩
      rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
      have h := hfn1_iterR k xSInL
      rw [hk] at h
      exact h
    have hsc2_inR : (decode H2 c2 hH2_rot).faceNext.SameCycle
        (mergeDartEquiv dL1 dInL1 dR1) (mergeDartEquiv dL1 dInL1 dInR1) := by
      have hscSw := perm_sameCycle_swap_mul_of_not_sameCycle (decode H1 c1 hH1_rot).faceNext
        dL1 dInL1 dR1 dInR1 (hfn1Disj xBL _) hsc1L hsc1R
      exact (Equiv.Perm.sameCycle_equiv_iff (mergeDartEquiv dL1 dInL1) _ _
        (fun d => (decode_certSwap_faceNext hH1_decl hH1_rot dL1 dInL1 hne1 hH2_rot d).symm)
        dR1 dInR1).mpr hscSw
    let dR2 : Dart H2 := mergeDartEquiv dL1 dInL1 dR1
    let dInR2 : Dart H2 := mergeDartEquiv dL1 dInL1 dInR1
    let dOutL2 : Dart H2 := mergeDartEquiv dL1 dInL1 dOutL1
    let dOutR2 : Dart H2 := mergeDartEquiv dL1 dInL1 dOutR1
    have hne2 : dR2.vertex ≠ dInR2.vertex := by
      rw [vertex_mergeDartEquiv, vertex_mergeDartEquiv, hvL1, hvR1, hvInL1, hvInR1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      simp; omega
    let H3 := mergeGraph dR2 dInR2
    let c3 := certSwap c2 dR2.index dInR2.index
    have hH3_gen : verifyGenusZero H3 c3 = true :=
      verifyGenusZero_mergeVertices_of_sameFace hH2_decl hH2_gen dR2 dInR2 hne2 hsc2_inR
    have hH3_rot : verifyRotation H3 c3 = true := (verifyGenusZero_eq_true_iff _ _).mp hH3_gen |>.1
    have hH3_decl : ∀ v ∈ H3.incidenceVertices, v ∈ H3.vertices :=
      endpoints_declared_relabel H2 _ hH2_decl
    have hc3_eq : c3 = (stackBinaryStep S B).cert := by
      have h1 : dR2.index = B.dartR := by rw [dart_index_mergeDartEquiv, hIdxR1]
      have h2 : dInR2.index = 2 * mB + S.dInR := by rw [dart_index_mergeDartEquiv, hIdxInR1]
      rw [stackBinaryStep_cert]; simp [c3, c2, c1, h1, h2, hIdxL1, hIdxInL1, mB]
    have hsc3_out : (decode H3 c3 hH3_rot).faceNext.SameCycle
        (mergeDartEquiv dR2 dInR2 dOutL2) (mergeDartEquiv dR2 dInR2 dOutR2) := by
      have hSurvive : ∀ a b : Dart S.graph,
          ((decode S.graph S.cert hS_rot).faceNext^[nPath] a = b ∧
            ∀ j < nPath, (decode S.graph S.cert hS_rot).faceNext^[j + 1] a ≠ xSInL ∧
              (decode S.graph S.cert hS_rot).faceNext^[j + 1] a ≠ xSInR) →
          (decode H3 c3 hH3_rot).faceNext.SameCycle
            (mergeDartEquiv dR2 dInR2 (mergeDartEquiv dL1 dInL1
              (appendDisjointDartR (G := B.graph) (H := Ssh)
                (Dart.relabelEquiv S.graph (fun v => nB + v) a))))
            (mergeDartEquiv dR2 dInR2 (mergeDartEquiv dL1 dInL1
              (appendDisjointDartR (G := B.graph) (H := Ssh)
                (Dart.relabelEquiv S.graph (fun v => nB + v) b)))) := by
        rintro a b ⟨hreach, havoid⟩
        let lift1 (s : Dart S.graph) : Dart H1 :=
          appendDisjointDartR (G := B.graph) (H := Ssh)
            (Dart.relabelEquiv S.graph (fun v => nB + v) s)
        have hlift1_inj : Function.Injective lift1 := fun s1 s2 he => by
          have hidx : s1.index = s2.index := by
            have := congrArg Dart.index he; rw [hIdxR, hIdxR] at this; omega
          exact (Dart.indexEquiv S.graph).injective (Fin.ext hidx)
        have hlift1_neL : ∀ s : Dart S.graph, ∀ g : Dart B.graph,
            lift1 s ≠ appendDisjointDartL g := fun s g he =>
          appendDisjointDartL_ne_appendDisjointDartR g _ he.symm
        have hiter2 : ∀ j ≤ nPath, (decode H2 c2 hH2_rot).faceNext^[j]
            (mergeDartEquiv dL1 dInL1 (lift1 a)) =
            mergeDartEquiv dL1 dInL1
              (lift1 ((decode S.graph S.cert hS_rot).faceNext^[j] a)) := by
          intro j hj
          induction j with
          | zero => rfl
          | succ j ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
                decode_certSwap_faceNext hH1_decl hH1_rot dL1 dInL1 hne1 hH2_rot]
              congr 1
              change Equiv.swap dL1 dInL1 ((decode H1 c1 hH1_rot).faceNext (lift1 _)) = _
              have hstep : (decode H1 c1 hH1_rot).faceNext
                  (lift1 ((decode S.graph S.cert hS_rot).faceNext^[j] a)) =
                  lift1 ((decode S.graph S.cert hS_rot).faceNext
                    ((decode S.graph S.cert hS_rot).faceNext^[j] a)) :=
                (hfn1R (Dart.relabelEquiv S.graph (fun v => nB + v) _)).trans
                  (congrArg (appendDisjointDartR (G := B.graph) (H := Ssh))
                    (decode_relabel_faceNext (fun v => nB + v) hS_rot hSsh_rot _))
              rw [hstep]
              have hav := havoid j (by omega)
              rw [Function.iterate_succ_apply'] at hav
              exact Equiv.swap_apply_of_ne_of_ne (hlift1_neL _ xBL)
                (fun he => hav.1 (hlift1_inj he))
        have hsc2_eq := perm_sameCycle_swap_mul_of_avoid (decode H2 c2 hH2_rot).faceNext
          dR2 dInR2 (mergeDartEquiv dL1 dInL1 (lift1 a)) (mergeDartEquiv dL1 dInL1 (lift1 b))
          nPath (by rw [hiter2 nPath le_rfl, hreach]) (fun j hj => by
            rw [hiter2 (j + 1) (by omega)]
            have hav := havoid j hj
            refine ⟨fun he => hlift1_neL _ xBR ((mergeDartEquiv dL1 dInL1).injective he),
              fun he => hav.2 (hlift1_inj ((mergeDartEquiv dL1 dInL1).injective he))⟩)
        exact (Equiv.Perm.sameCycle_equiv_iff (mergeDartEquiv dR2 dInR2) _ _
          (fun d => (decode_certSwap_faceNext hH2_decl hH2_rot dR2 dInR2 hne2 hH3_rot d).symm)
          _ _).mpr hsc2_eq
      rcases hPath with hL | hR
      · exact hSurvive xSOutL xSOutR hL
      · exact (hSurvive xSOutR xSOutL hR).symm
    let cleanV : List ℕ := List.range nB ++ (List.range (nS - 2)).map fun i => nB + 2 + i
    let Hclean : Graph := ⟨cleanV, H3.edges⟩
    have hvR2' : dR2.vertex = B.tipR := by
      rw [vertex_mergeDartEquiv, hvL1, hvR1, hvInL1, Function.update_of_ne (by omega)]; rfl
    have hvInR2' : dInR2.vertex = nB + 1 := by
      rw [vertex_mergeDartEquiv, hvL1, hvInL1, hvInR1, Function.update_of_ne (by omega)]; rfl
    have hH3_upd : ∀ w : ℕ,
        Function.update id (nB + 1) B.tipR (Function.update id nB B.tipL w) =
          if w < nB then w
          else if w = nB then B.tipL
          else if w = nB + 1 then B.tipR
          else w := by
      intro w
      by_cases hlt : w < nB
      · have hinner : Function.update id nB B.tipL w = w :=
          Function.update_of_ne (by omega) B.tipL id
        rw [ite_eq_left hlt, hinner, Function.update_of_ne (by omega)]; rfl
      · rw [ite_eq_right hlt]
        by_cases h0 : w = nB
        · subst h0; simp [show B.tipL ≠ nB + 1 by omega]
        · rw [ite_eq_right h0, Function.update_of_ne h0]; dsimp only [id]
          by_cases h1 : w = nB + 1
          · subst h1; simp
          · rw [ite_eq_right h1, Function.update_of_ne h1]; rfl
    have hClean_decl : ∀ v ∈ Hclean.incidenceVertices, v ∈ Hclean.vertices := by
      rw [endpointsDeclared_iff]; intro e he
      obtain ⟨e1, he1, rfl⟩ := List.mem_map.mp he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he1
      have h0 := (endpointsDeclared_iff H1).mp hH1_decl e0 he0
      have hmem : ∀ w ∈ H1.vertices,
          Function.update id dInR2.vertex dR2.vertex
            (Function.update id dInL1.vertex dL1.vertex w) ∈ cleanV := fun w hw => by
        rw [hvL1, hvInL1, hvR2', hvInR2', hH3_upd w]
        rcases List.mem_append.mp hw with hw | hw
        · rw [hBV] at hw; have hw' := List.mem_range.mp hw
          rw [ite_eq_left hw']; exact List.mem_append_left _ (List.mem_range.mpr hw')
        · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
          rw [hSV] at hw0; have hw0' := List.mem_range.mp hw0
          rw [ite_eq_right (by omega)]
          by_cases hz : w0 = 0
          · subst hz; simp [cleanV, hBL]
          · by_cases ho : w0 = 1
            · subst ho; simp [cleanV, hBR]
            · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              refine List.mem_append_right _ (List.mem_map.mpr
                ⟨w0 - 2, List.mem_range.mpr (by omega), by omega⟩)
      exact ⟨hmem e0.1 h0.1, hmem e0.2 h0.2⟩
    have hClean_gen := verifyGenusZero_of_edges_eq (G := H3) (H := Hclean)
      rfl hH3_decl hClean_decl hH3_gen
    have hClean_rot := (verifyGenusZero_eq_true_iff _ _).mp hClean_gen |>.1
    let down : ℕ → ℕ := fun v => if nB + 1 < v then v - 2 else v
    have hdown_inj : Set.InjOn down {v | v ∈ Hclean.vertices} := by
      intro x hx y hy hxy
      simp only [Set.mem_ofPred_eq, Hclean, cleanV, List.mem_append, List.mem_range,
        List.mem_map] at hx hy
      dsimp only [down] at hxy
      rcases hx with hx | ⟨i, _, rfl⟩ <;> rcases hy with hy | ⟨j, _, rfl⟩ <;>
        split_ifs at hxy <;> omega
    have hRel_gen := verifyGenusZero_relabel_of_injOn down hClean_decl hdown_inj hClean_gen
    have hRel_rot := (verifyGenusZero_eq_true_iff _ _).mp hRel_gen |>.1
    have hRel_decl := endpoints_declared_relabel Hclean down hClean_decl
    have hEdgesEq : (Hclean.relabel down).edges = (stackBinaryStep S B).graph.edges := by
      change (((H1.edges.map fun e => (Function.update id dInL1.vertex dL1.vertex e.1,
          Function.update id dInL1.vertex dL1.vertex e.2)).map fun e =>
          (Function.update id dInR2.vertex dR2.vertex e.1,
           Function.update id dInR2.vertex dR2.vertex e.2)).map fun e =>
          (down e.1, down e.2)) = _
      rw [hvL1, hvInL1, hvR2', hvInR2', stackBinaryStep_graph_edges]
      simp only [List.map_map, Function.comp_def, H1, appendDisjointGraph_edges, Ssh,
        shiftGraph_edges, List.map_append]
      congr 1
      · conv_rhs => rw [← List.map_id B.graph.edges]
        refine List.map_congr_left fun e he => ?_
        have he1 := (hBend e he).1; have he2 := (hBend e he).2
        refine Prod.ext ?_ ?_
        · rw [hH3_upd e.1]; simp [down, he1, show ¬ nB + 1 < e.1 by omega]
        · rw [hH3_upd e.2]; simp [down, he2, show ¬ nB + 1 < e.2 by omega]
      · refine List.map_congr_left fun e _ => ?_
        have hpt : ∀ u : ℕ,
            down (Function.update id (nB + 1) B.tipR (Function.update id nB B.tipL (nB + u))) =
              remap u := fun u => by
          rw [hH3_upd]
          by_cases h0 : u = 0
          · subst h0; simp [down, remap, show ¬ nB + 1 < B.tipL by omega]
          · by_cases h1 : u = 1
            · subst h1; simp [down, remap, show ¬ nB + 1 < B.tipR by omega]
            · have hlt : ¬ nB + u < nB := by omega
              have hne0 : nB + u ≠ nB := by omega
              have hne1 : nB + u ≠ nB + 1 := by omega
              have hgt : nB + 1 < nB + u := by omega
              simp only [hlt, hne0, hne1, ↓reduceIte, down, hgt, remap, h0, h1]
              omega
        exact Prod.ext (hpt e.1) (hpt e.2)
    have hFin_decl : ∀ v ∈ (stackBinaryStep S B).graph.incidenceVertices,
        v ∈ (stackBinaryStep S B).graph.vertices := by
      rw [endpointsDeclared_iff]; intro e he
      rw [stackBinaryStep_graph_edges] at he
      simp only [stackBinaryStep_graph_vertices, List.mem_range]
      rcases List.mem_append.mp he with he | he
      · exact ⟨by have := (hBend e he).1; omega, by have := (hBend e he).2; omega⟩
      · obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
        exact ⟨hremap_lt _ (hSend e0 he0).1, hremap_lt _ (hSend e0 he0).2⟩
    have hFin_gen : verifyGenusZero (stackBinaryStep S B).graph (stackBinaryStep S B).cert = true :=
      hc3_eq ▸ verifyGenusZero_of_edges_eq hEdgesEq hRel_decl hFin_decl hRel_gen
    refine ⟨hFin_gen, by simp [hElen]; omega, by simp [hElen]; omega, ?_⟩
    let hFin_rot := (verifyGenusZero_eq_true_iff _ _).mp hFin_gen |>.1
    let eC : Dart H3 ≃ Dart Hclean := (finCongr rfl).prodCongr (Equiv.refl Bool)
    let eR : Dart Hclean ≃ Dart (Hclean.relabel down) := Dart.relabelEquiv Hclean down
    let eF : Dart (Hclean.relabel down) ≃ Dart (stackBinaryStep S B).graph :=
      (finCongr (by rw [hEdgesEq])).prodCongr (Equiv.refl Bool)
    have hsc_clean : (decode Hclean c3 hClean_rot).faceNext.SameCycle
        (eC (mergeDartEquiv dR2 dInR2 dOutL2))
        (eC (mergeDartEquiv dR2 dInR2 dOutR2)) :=
      (Equiv.Perm.sameCycle_equiv_iff eC _ _
        (fun d => (decode_of_edges_eq_faceNext (G := H3) (H := Hclean) rfl
          hH3_rot hClean_rot d).symm) _ _).mpr hsc3_out
    have hsc_rel : (decode (Hclean.relabel down) c3 hRel_rot).faceNext.SameCycle
        (eR (eC (mergeDartEquiv dR2 dInR2 dOutL2)))
        (eR (eC (mergeDartEquiv dR2 dInR2 dOutR2))) :=
      (Equiv.Perm.sameCycle_equiv_iff eR _ _
        (fun d => (decode_relabel_faceNext down hClean_rot hRel_rot d).symm) _ _).mpr hsc_clean
    have hFin_rot' : verifyRotation (stackBinaryStep S B).graph c3 = true := by
      rw [hc3_eq]; exact hFin_rot
    have hsc_fin : (decode (stackBinaryStep S B).graph c3 hFin_rot').faceNext.SameCycle
        (eF (eR (eC (mergeDartEquiv dR2 dInR2 dOutL2))))
        (eF (eR (eC (mergeDartEquiv dR2 dInR2 dOutR2)))) :=
      (Equiv.Perm.sameCycle_equiv_iff eF _ _
        (fun d => (decode_of_edges_eq_faceNext hEdgesEq hRel_rot hFin_rot' d).symm) _ _).mpr hsc_rel
    have hEqL : eF (eR (eC (mergeDartEquiv dR2 dInR2 dOutL2))) =
        (Dart.indexEquiv (stackBinaryStep S B).graph).symm
          ⟨(stackBinaryStep S B).dartL, by simp [hElen]; omega⟩ := by
      apply (Dart.indexEquiv _).injective; apply Fin.ext
      change Dart.index (eF (eR (eC (mergeDartEquiv dR2 dInR2 dOutL2)))) = _
      dsimp only [eF, eR, eC, dOutL2]
      rw [dart_index_finCongr, dart_index_relabelEquiv, dart_index_finCongr,
        dart_index_mergeDartEquiv, dart_index_mergeDartEquiv, hIdxOutL1, Equiv.apply_symm_apply]
      rfl
    have hEqR : eF (eR (eC (mergeDartEquiv dR2 dInR2 dOutR2))) =
        (Dart.indexEquiv (stackBinaryStep S B).graph).symm
          ⟨(stackBinaryStep S B).dartR, by simp [hElen]; omega⟩ := by
      apply (Dart.indexEquiv _).injective; apply Fin.ext
      change Dart.index (eF (eR (eC (mergeDartEquiv dR2 dInR2 dOutR2)))) = _
      dsimp only [eF, eR, eC, dOutR2]
      rw [dart_index_finCongr, dart_index_relabelEquiv, dart_index_finCongr,
        dart_index_mergeDartEquiv, dart_index_mergeDartEquiv, hIdxOutR1, Equiv.apply_symm_apply]
      rfl
    rw [hEqL, hEqR] at hsc_fin
    revert hFin_rot' hsc_fin; rw [hc3_eq]; intro hFin_rot' hsc_fin; exact hsc_fin

theorem isValidBinaryGadget_iterBinaryStep {S : RawBinaryStep} {B : RawBinaryGadget}
    (hS : IsValidBinaryStep S) (hB : IsValidBinaryGadget B) (k : ℕ) :
    IsValidBinaryGadget (iterBinaryStep S B k) := by
  induction k with
  | zero => exact hB
  | succ k ih =>
      rw [iterBinaryStep_succ]
      exact isValidBinaryGadget_stackBinaryStep hS ih

/-! ### Exact `3 × 3` Matrix Multiplication Law for `stackBinaryStep` -/

private theorem exists_stackBinaryStep_splitV {S : RawBinaryStep} {B : RawBinaryGadget}
    (hS : IsValidBinaryStep S) (hB : IsValidBinaryGadget B) :
    ∃ splitV : (Fin B.graph.vertices.length → Bool) ×
        ((Bool × Bool) × (Fin (S.graph.vertices.length - 4) → Bool)) ≃
        (Fin (stackBinaryStep S B).graph.vertices.length → Bool),
      (∀ σB p σS i (hi : i < B.graph.vertices.length),
        assignAt (stackBinaryStep S B).graph (splitV (σB, (p, σS))) i = σB ⟨i, hi⟩) ∧
      (∀ σB p σS,
        assignAt (stackBinaryStep S B).graph (splitV (σB, (p, σS))) B.graph.vertices.length =
          p.1) ∧
      (∀ σB p σS,
        assignAt (stackBinaryStep S B).graph (splitV (σB, (p, σS)))
          (B.graph.vertices.length + 1) = p.2) ∧
      (∀ σB p σS j (hj : j < S.graph.vertices.length - 4),
        assignAt (stackBinaryStep S B).graph (splitV (σB, (p, σS)))
          (B.graph.vertices.length + (j + 2)) = σS ⟨j, hj⟩) := by
  have hSB := isValidBinaryGadget_stackBinaryStep hS hB
  set nB := B.graph.vertices.length
  set nS := S.graph.vertices.length
  set G' := (stackBinaryStep S B).graph
  have hSn : 4 ≤ nS := hS.2.1
  have hG'len : G'.vertices.length = nB + (nS - 2) := by simp [G', nB, nS]
  have hG'len2 : G'.vertices.length = nB + (2 + (nS - 4)) := by omega
  let e2 : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p => ![p.1, p.2], invFun := fun f => (f 0, f 1),
      left_inv := fun _ => rfl, right_inv := fun f => by ext i; fin_cases i <;> rfl }
  let eR : ((Bool × Bool) × (Fin (nS - 4) → Bool)) ≃ (Fin (2 + (nS - 4)) → Bool) :=
    (e2.prodCongr (Equiv.refl _)).trans <|
      (Equiv.sumArrowEquivProdArrow (Fin 2) (Fin (nS - 4)) Bool).symm.trans
        (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Bool))
  let splitV : (Fin nB → Bool) × ((Bool × Bool) × (Fin (nS - 4) → Bool)) ≃
      (Fin G'.vertices.length → Bool) :=
    ((Equiv.refl _).prodCongr eR).trans <|
      (Equiv.sumArrowEquivProdArrow (Fin nB) (Fin (2 + (nS - 4))) Bool).symm.trans
        (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr hG'len2.symm)) (Equiv.refl Bool))
  refine ⟨splitV, ?_, ?_, ?_, ?_⟩
  · intro σB p σS i hi
    have hi' : i < G'.vertices.length := by rw [hG'len]; omega
    rw [assignAt_range G' hSB.1 _ hi']
    simp only [splitV, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.arrowCongr_apply, Equiv.symm_trans_apply, Equiv.sumArrowEquivProdArrow,
      Equiv.coe_fn_symm_mk, Function.comp_apply]
    have h1 : (finCongr hG'len2.symm).symm ⟨i, hi'⟩ = Fin.castAdd (2 + (nS - 4)) ⟨i, hi⟩ :=
      Fin.ext rfl
    rw [h1, finSumFinEquiv_symm_apply_castAdd]; rfl
  · intro σB p σS
    have hlt : nB < G'.vertices.length := by rw [hG'len]; omega
    rw [assignAt_range G' hSB.1 _ hlt]
    simp only [splitV, eR, e2, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.arrowCongr_apply, Equiv.symm_trans_apply, Equiv.sumArrowEquivProdArrow,
      Equiv.coe_fn_symm_mk, Function.comp_apply]
    have h1 : (finCongr hG'len2.symm).symm ⟨nB, hlt⟩ = Fin.natAdd nB ⟨0, by omega⟩ :=
      Fin.ext (by simp)
    rw [h1, finSumFinEquiv_symm_apply_natAdd]
    simp only [Sum.elim_inr, Prod.map_apply, Equiv.refl_apply, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.arrowCongr_apply, Equiv.coe_fn_symm_mk, Function.comp_apply]
    have h2 : (⟨0, by omega⟩ : Fin (2 + (nS - 4))) = Fin.castAdd (nS - 4) ⟨0, by decide⟩ :=
      Fin.ext rfl
    rw [h2, finSumFinEquiv_symm_apply_castAdd]; rfl
  · intro σB p σS
    have hlt : nB + 1 < G'.vertices.length := by rw [hG'len]; omega
    rw [assignAt_range G' hSB.1 _ hlt]
    simp only [splitV, eR, e2, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.arrowCongr_apply, Equiv.symm_trans_apply, Equiv.sumArrowEquivProdArrow,
      Equiv.coe_fn_symm_mk, Function.comp_apply]
    have h1 : (finCongr hG'len2.symm).symm ⟨nB + 1, hlt⟩ = Fin.natAdd nB ⟨1, by omega⟩ :=
      Fin.ext (by simp)
    rw [h1, finSumFinEquiv_symm_apply_natAdd]
    simp only [Sum.elim_inr, Prod.map_apply, Equiv.refl_apply, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.arrowCongr_apply, Equiv.coe_fn_symm_mk, Function.comp_apply]
    have h2 : (⟨1, by omega⟩ : Fin (2 + (nS - 4))) = Fin.castAdd (nS - 4) ⟨1, by decide⟩ :=
      Fin.ext rfl
    rw [h2, finSumFinEquiv_symm_apply_castAdd]; rfl
  · intro σB p σS j hj
    have hlt : nB + (j + 2) < G'.vertices.length := by rw [hG'len]; omega
    rw [assignAt_range G' hSB.1 _ hlt]
    simp only [splitV, eR, e2, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.arrowCongr_apply, Equiv.symm_trans_apply, Equiv.sumArrowEquivProdArrow,
      Equiv.coe_fn_symm_mk, Function.comp_apply]
    have h1 : (finCongr hG'len2.symm).symm ⟨nB + (j + 2), hlt⟩ =
        Fin.natAdd nB ⟨2 + j, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1, finSumFinEquiv_symm_apply_natAdd]
    simp only [Sum.elim_inr, Prod.map_apply, Equiv.refl_apply, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.arrowCongr_apply, Equiv.coe_fn_symm_mk, Function.comp_apply]
    have h2 : (⟨2 + j, by omega⟩ : Fin (2 + (nS - 4))) = Fin.natAdd 2 ⟨j, hj⟩ := Fin.ext rfl
    rw [h2, finSumFinEquiv_symm_apply_natAdd]; rfl

theorem binaryPairSig_stackBinaryStep (a b : ℂ) {S : RawBinaryStep} {B : RawBinaryGadget}
    (hS : IsValidBinaryStep S) (hB : IsValidBinaryGadget B) (oL oR : Bool) :
    binaryPairSig a b (stackBinaryStep S B) oL oR =
      binaryStepKernel a b S false false oL oR * binaryPairSig a b B false false +
      binaryStepKernel a b S false true oL oR * binaryPairSig a b B false true +
      binaryStepKernel a b S true false oL oR * binaryPairSig a b B true false +
      binaryStepKernel a b S true true oL oR * binaryPairSig a b B true true := by
  have hSB := isValidBinaryGadget_stackBinaryStep hS hB
  set nB := B.graph.vertices.length
  set nS := S.graph.vertices.length
  set G' := (stackBinaryStep S B).graph
  obtain ⟨splitV, hsplit_B, hsplit_oL, hsplit_oR, hsplit_int⟩ :=
    exists_stackBinaryStep_splitV hS hB
  obtain ⟨hBV, hBL, hBR, hBLR, hBend, _, _, _, _, _, _, _, _, _, _, _⟩ := hB
  obtain ⟨hSV, hSn, hSend, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hS
  have hG'len : G'.vertices.length = nB + (nS - 2) := by simp [G', nB, nS]
  let remap : ℕ → ℕ := fun v => if v = 0 then B.tipL else if v = 1 then B.tipR else nB + (v - 2)
  have hval_remap : ∀ σB p σS v (hv : v < nS),
      assignAt G' (splitV (σB, (p, σS))) (remap v) =
        if v = 0 then σB ⟨B.tipL, hBL⟩
        else if v = 1 then σB ⟨B.tipR, hBR⟩
        else if v = 2 then p.1
        else if v = 3 then p.2
        else if h : v - 4 < nS - 4 then σS ⟨v - 4, h⟩ else false := by
    intro σB p σS v hv
    by_cases h0 : v = 0
    · subst h0; simp only [remap, ↓reduceIte]; exact hsplit_B σB p σS B.tipL hBL
    · by_cases h1 : v = 1
      · subst h1; simp only [remap, h0, ↓reduceIte]; exact hsplit_B σB p σS B.tipR hBR
      · by_cases h2 : v = 2
        · subst h2; simp only [remap, h0, h1, ↓reduceIte, Nat.sub_self, Nat.add_zero]
          exact hsplit_oL σB p σS
        · by_cases h3 : v = 3
          · subst h3; simp only [remap, h0, h1, h2, ↓reduceIte]
            exact hsplit_oR σB p σS
          · have hlt4 : v - 4 < nS - 4 := by omega
            have heq : nB + (v - 2) = nB + ((v - 4) + 2) := by omega
            simp only [remap, h0, h1, h2, h3, hlt4, ↓reduceIte, ↓reduceDIte, heq]
            exact hsplit_int σB p σS (v - 4) hlt4
  rw [binaryPairSig_eq_sum, binaryPairSig_eq_sum, binaryPairSig_eq_sum,
    binaryPairSig_eq_sum, binaryPairSig_eq_sum]
  rw [← Equiv.sum_comp splitV, Fintype.sum_prod_type]
  conv_lhs => arg 2; ext σB; rw [Fintype.sum_prod_type]
  have hterm : ∀ σB p σS,
      (if (if h : (stackBinaryStep S B).tipL < G'.vertices.length then
            splitV (σB, (p, σS)) ⟨(stackBinaryStep S B).tipL, h⟩ else false) = oL ∧
          (if h : (stackBinaryStep S B).tipR < G'.vertices.length then
            splitV (σB, (p, σS)) ⟨(stackBinaryStep S B).tipR, h⟩ else false) = oR then
        ∏ e : Fin G'.edges.length,
          edgeWeight a 1 b (assignAt G' (splitV (σB, (p, σS))) G'.edges[e.val].1)
            (assignAt G' (splitV (σB, (p, σS))) G'.edges[e.val].2)
      else 0) =
      (if p = (oL, oR) then
        (∏ e : Fin B.graph.edges.length,
          edgeWeight a 1 b (assignAt B.graph σB B.graph.edges[e.val].1)
            (assignAt B.graph σB B.graph.edges[e.val].2)) *
        (∏ e : Fin S.graph.edges.length,
          let val := fun v =>
            if v = 0 then σB ⟨B.tipL, hBL⟩ else if v = 1 then σB ⟨B.tipR, hBR⟩
            else if v = 2 then oL else if v = 3 then oR
            else if h : v - 4 < nS - 4 then σS ⟨v - 4, h⟩ else false
          edgeWeight a 1 b (val S.graph.edges[e.val].1) (val S.graph.edges[e.val].2))
      else 0) := by
    intro σB p σS
    have hl : splitV (σB, (p, σS)) ⟨nB, by rw [hG'len]; omega⟩ = p.1 := by
      have h := hsplit_oL σB p σS; rwa [assignAt_range G' hSB.1 _ (by rw [hG'len]; omega)] at h
    have hr : splitV (σB, (p, σS)) ⟨nB + 1, by rw [hG'len]; omega⟩ = p.2 := by
      have h := hsplit_oR σB p σS; rwa [assignAt_range G' hSB.1 _ (by rw [hG'len]; omega)] at h
    have hcond : ((if h : (stackBinaryStep S B).tipL < G'.vertices.length then
        splitV (σB, (p, σS)) ⟨(stackBinaryStep S B).tipL, h⟩ else false) = oL ∧
        (if h : (stackBinaryStep S B).tipR < G'.vertices.length then
          splitV (σB, (p, σS)) ⟨(stackBinaryStep S B).tipR, h⟩ else false) = oR) ↔
        p = (oL, oR) := by
      change ((if h : nB < G'.vertices.length then
          splitV (σB, (p, σS)) ⟨nB, h⟩ else false) = oL ∧
        (if h : nB + 1 < G'.vertices.length then
          splitV (σB, (p, σS)) ⟨nB + 1, h⟩ else false) = oR)
        ↔ p = (oL, oR)
      simp only [show nB < G'.vertices.length by rw [hG'len]; omega,
        show nB + 1 < G'.vertices.length by rw [hG'len]; omega, ↓reduceDIte, hl, hr, Prod.ext_iff]
    by_cases hp : p = (oL, oR)
    · rw [ite_eq_left (hcond.mpr hp), ite_eq_left hp]; subst hp
      have hprodList : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℂ),
          (∏ e : Fin l.length, f l[e.val]) = (l.map f).prod := fun l f => by
        rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem <;> simp
      rw [hprodList G'.edges (fun e =>
            edgeWeight a 1 b (assignAt G' (splitV (σB, ((oL, oR), σS))) e.1)
              (assignAt G' (splitV (σB, ((oL, oR), σS))) e.2)),
          hprodList B.graph.edges (fun e =>
            edgeWeight a 1 b (assignAt B.graph σB e.1) (assignAt B.graph σB e.2)),
          hprodList S.graph.edges (fun e =>
            let val := fun v =>
              if v = 0 then σB ⟨B.tipL, hBL⟩ else if v = 1 then σB ⟨B.tipR, hBR⟩
              else if v = 2 then oL else if v = 3 then oR
              else if h : v - 4 < nS - 4 then σS ⟨v - 4, h⟩ else false
            edgeWeight a 1 b (val e.1) (val e.2))]
      change ((B.graph.edges ++ S.graph.edges.map fun e => (remap e.1, remap e.2)).map _).prod = _
      rw [List.map_append, List.prod_append, List.map_map]
      congr 1
      · congr 1; refine List.map_congr_left fun e he => ?_
        have h1 := (hBend e he).1; have h2 := (hBend e he).2
        rw [hsplit_B σB (oL, oR) σS e.1 h1, hsplit_B σB (oL, oR) σS e.2 h2,
          assignAt_range B.graph hBV σB h1, assignAt_range B.graph hBV σB h2]
      · congr 1; refine List.map_congr_left fun e he => ?_
        have h1 := (hSend e he).1; have h2 := (hSend e he).2
        simp only [Function.comp_apply]
        rw [hval_remap σB (oL, oR) σS e.1 h1, hval_remap σB (oL, oR) σS e.2 h2]
    · rw [ite_eq_right (fun h => hp (hcond.mp h)), ite_eq_right hp]
  have hsumEq : (∑ σB : Fin nB → Bool, ∑ p : Bool × Bool, ∑ σS : Fin (nS - 4) → Bool,
      if (if h : (stackBinaryStep S B).tipL < G'.vertices.length then
            splitV (σB, (p, σS)) ⟨(stackBinaryStep S B).tipL, h⟩ else false) = oL ∧
          (if h : (stackBinaryStep S B).tipR < G'.vertices.length then
            splitV (σB, (p, σS)) ⟨(stackBinaryStep S B).tipR, h⟩ else false) = oR then
        ∏ e : Fin G'.edges.length,
          edgeWeight a 1 b (assignAt G' (splitV (σB, (p, σS))) G'.edges[e.val].1)
            (assignAt G' (splitV (σB, (p, σS))) G'.edges[e.val].2)
      else 0) =
      ∑ σB : Fin nB → Bool, ∑ p : Bool × Bool, ∑ σS : Fin (nS - 4) → Bool,
        if p = (oL, oR) then
          (∏ e : Fin B.graph.edges.length,
            edgeWeight a 1 b (assignAt B.graph σB B.graph.edges[e.val].1)
              (assignAt B.graph σB B.graph.edges[e.val].2)) *
          (∏ e : Fin S.graph.edges.length,
            let val := fun v =>
              if v = 0 then σB ⟨B.tipL, hBL⟩ else if v = 1 then σB ⟨B.tipR, hBR⟩
              else if v = 2 then oL else if v = 3 then oR
              else if h : v - 4 < nS - 4 then σS ⟨v - 4, h⟩ else false
            edgeWeight a 1 b (val S.graph.edges[e.val].1) (val S.graph.edges[e.val].2))
        else 0 :=
    Finset.sum_congr rfl fun σB _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun σS _ => hterm σB p σS
  rw [hsumEq]
  have hsumP : ∀ σB : Fin nB → Bool,
      (∑ p : Bool × Bool, ∑ σS : Fin (nS - 4) → Bool,
        if p = (oL, oR) then
          (∏ e : Fin B.graph.edges.length,
            edgeWeight a 1 b (assignAt B.graph σB B.graph.edges[e.val].1)
              (assignAt B.graph σB B.graph.edges[e.val].2)) *
          (∏ e : Fin S.graph.edges.length,
            let val := fun v =>
              if v = 0 then σB ⟨B.tipL, hBL⟩ else if v = 1 then σB ⟨B.tipR, hBR⟩
              else if v = 2 then oL else if v = 3 then oR
              else if h : v - 4 < nS - 4 then σS ⟨v - 4, h⟩ else false
            edgeWeight a 1 b (val S.graph.edges[e.val].1) (val S.graph.edges[e.val].2))
        else 0) =
      binaryStepKernel a b S (σB ⟨B.tipL, hBL⟩) (σB ⟨B.tipR, hBR⟩) oL oR *
        (∏ e : Fin B.graph.edges.length,
          edgeWeight a 1 b (assignAt B.graph σB B.graph.edges[e.val].1)
            (assignAt B.graph σB B.graph.edges[e.val].2)) := by
    intro σB
    rw [Finset.sum_eq_single (oL, oR)]
    · simp only [↓reduceIte]; rw [← Finset.mul_sum, mul_comm]; rfl
    · intro p _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hsumP]
  simp only [hBL, hBR, ↓reduceDIte, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σB _ => ?_
  cases σB ⟨B.tipL, hBL⟩ <;> cases σB ⟨B.tipR, hBR⟩ <;> simp

theorem binarySymVec_stackBinaryStep (a b : ℂ) {S : RawBinaryStep} {B : RawBinaryGadget}
    (hS : IsValidBinaryStep S) (hSymS : IsSymBinaryStep a b S)
    (hB : IsValidBinaryGadget B) (hSymB : IsSymBinaryGadget a b B) :
    IsSymBinaryGadget a b (stackBinaryStep S B) ∧
      binarySymVec a b (stackBinaryStep S B) = binaryStepMat a b S *ᵥ binarySymVec a b B := by
  have h10 : binaryPairSig a b B true false = binaryPairSig a b B false true := hSymB.symm
  constructor
  · apply IsSymBinaryGadget.intro
    rw [binaryPairSig_stackBinaryStep a b hS hB false true,
      binaryPairSig_stackBinaryStep a b hS hB true false, h10]
    obtain ⟨h0, h1, h2⟩ := hSymS
    linear_combination binaryPairSig a b B false false * h0 +
      binaryPairSig a b B false true * h1 + binaryPairSig a b B true true * h2
  · ext i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [binarySymVec_zero, binarySymVec_one, binarySymVec_two, binaryStepMat_row_zero,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        binaryPairSig_stackBinaryStep a b hS hB, h10]; ring
    · simp only [binarySymVec_zero, binarySymVec_one, binarySymVec_two, binaryStepMat_row_one,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        binaryPairSig_stackBinaryStep a b hS hB, h10]; ring
    · simp only [binarySymVec_zero, binarySymVec_one, binarySymVec_two, binaryStepMat_row_two,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        binaryPairSig_stackBinaryStep a b hS hB, h10]; ring

theorem binarySymVec_iterBinaryStep (a b : ℂ) {S : RawBinaryStep} {B : RawBinaryGadget}
    (hS : IsValidBinaryStep S) (hSymS : IsSymBinaryStep a b S)
    (hB : IsValidBinaryGadget B) (hSymB : IsSymBinaryGadget a b B) (k : ℕ) :
    IsSymBinaryGadget a b (iterBinaryStep S B k) ∧
      binarySymVec a b (iterBinaryStep S B k) =
        (binaryStepMat a b S) ^ k *ᵥ binarySymVec a b B := by
  induction k with
  | zero => exact ⟨hSymB, by simp⟩
  | succ k ih =>
      rw [iterBinaryStep_succ]
      obtain ⟨hSym', hVec'⟩ := binarySymVec_stackBinaryStep a b hS hSymS
        (isValidBinaryGadget_iterBinaryStep hS hB k) ih.1
      exact ⟨hSym', by rw [hVec', ih.2, pow_succ', Matrix.mulVec_mulVec]⟩

/-! ### Polynomial-Time Compilation of `iterBinaryStep` -/

theorem computableInPolyTime_stackBinaryStep (S : RawBinaryStep) :
    ComputableInPolyTime (stackBinaryStep S) encRawBinaryGadget encRawBinaryGadget := by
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
  have hNewV : ComputableInPolyTime
      (fun B : RawBinaryGadget =>
        List.range (B.graph.vertices.length + (S.graph.vertices.length - 2)))
      encRawBinaryGadget (encList encNat) := by
    convert (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add.comp
          (hNBu.prod (ComputableInPolyTime.const (S.graph.vertices.length - 2))))) using 1
    funext _; simp
  have hRemapVert : ∀ v : ℕ, ComputableInPolyTime
      (fun B : RawBinaryGadget =>
        if v = 0 then B.tipL else if v = 1 then B.tipR else B.graph.vertices.length + (v - 2))
      encRawBinaryGadget encNat := fun v => by
    by_cases h0 : v = 0
    · simpa [h0] using hTL
    · by_cases h1 : v = 1
      · simpa [h0, h1] using hTR
      · convert ComputableInPolyTime.binary_add.comp
          (hNBb.prod (ComputableInPolyTime.const (v - 2))) using 1
        funext _; simp [h0, h1]
  have hSEdges : ComputableInPolyTime
      (fun B : RawBinaryGadget => S.graph.edges.map fun e =>
        ((if e.1 = 0 then B.tipL else if e.1 = 1 then B.tipR
            else B.graph.vertices.length + (e.1 - 2)),
         (if e.2 = 0 then B.tipL else if e.2 = 1 then B.tipR
            else B.graph.vertices.length + (e.2 - 2))))
      encRawBinaryGadget (encList (encPair encNat encNat)) := by
    induction S.graph.edges with
    | nil => exact ComputableInPolyTime.const []
    | cons e es ih => exact ComputableInPolyTime.cons' ((hRemapVert e.1).prod (hRemapVert e.2)) ih
  have hNewG := encGraph_mk_polyTime hNewV (ComputableInPolyTime.listAppend' hEs hSEdges)
  have hAppC := computableInPolyTime_appendDisjointCert.comp
    (hMBb.prod (hC.prod (ComputableInPolyTime.const S.cert)))
  have h2mB : ComputableInPolyTime (fun B : RawBinaryGadget => 2 * B.graph.edges.length)
      encRawBinaryGadget encNat :=
    ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hMBb)
  have hSw1 := computableInPolyTime_certSwap.comp
    (hAppC.prod (hDL.prod (ComputableInPolyTime.binary_add.comp
      (h2mB.prod (ComputableInPolyTime.const S.dInL)))))
  have hNewC := computableInPolyTime_certSwap.comp
    (hSw1.prod (hDR.prod (ComputableInPolyTime.binary_add.comp
      (h2mB.prod (ComputableInPolyTime.const S.dInR)))))
  have hNewTR := ComputableInPolyTime.binary_add.comp (hNBb.prod (ComputableInPolyTime.const 1))
  have hNewDL := ComputableInPolyTime.binary_add.comp
    (h2mB.prod (ComputableInPolyTime.const S.dOutL))
  have hNewDR := ComputableInPolyTime.binary_add.comp
    (h2mB.prod (ComputableInPolyTime.const S.dOutR))
  exact encRawBinaryGadget_mk_polyTime hNewG hNewC hNBb hNewTR hNewDL hNewDR

theorem computableInPolyTime_iterBinaryStep {S : RawBinaryStep} {B : RawBinaryGadget}
    (hS : IsValidBinaryStep S) (hB : IsValidBinaryGadget B) :
    ComputableInPolyTime (iterBinaryStep S B) encUnary encRawBinaryGadget := by
  let n0 := B.graph.vertices.length
  let m0 := B.graph.edges.length
  let nS := S.graph.vertices.length
  let mS := S.graph.edges.length
  have hsizes : ∀ i,
      let Bi := iterBinaryStep S B i
      Bi.graph.vertices.length = n0 + i * (nS - 2) ∧
        Bi.graph.edges.length = m0 + i * mS ∧
        Bi.cert.successor.length = 2 * (m0 + i * mS) ∧
        (∀ x ∈ Bi.cert.successor, x < 2 * (m0 + i * mS)) := by
    intro i
    have hV : (iterBinaryStep S B i).graph.vertices.length = n0 + i * (nS - 2) := by
      induction i with
      | zero => simp [n0]
      | succ i ih =>
          rw [iterBinaryStep_succ, stackBinaryStep_graph_vertices, List.length_range, ih]; ring
    have hE : (iterBinaryStep S B i).graph.edges.length = m0 + i * mS := by
      clear hV
      induction i with
      | zero => simp [m0]
      | succ i ih =>
          rw [iterBinaryStep_succ, stackBinaryStep_graph_edges, List.length_append,
            List.length_map, ih]; ring
    have hval := isValidBinaryGadget_iterBinaryStep hS hB i
    obtain ⟨hc, _, _, _⟩ := hval.2.2.2.2.2.2.2.2.2.2.2.2
    obtain ⟨hrot, _⟩ := (verifyGenusZero_eq_true_iff _ _).mp hc
    have hlen := length_of_verifyRotation hrot
    refine ⟨hV, hE, by rw [hlen, hE], fun x hx => ?_⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
    have hidx' : idx < 2 * (iterBinaryStep S B i).graph.edges.length := by rw [← hlen]; exact hidx
    let d := (Dart.indexEquiv _).symm ⟨idx, hidx'⟩
    have hd : d.index = idx := congrArg Fin.val ((Dart.indexEquiv _).apply_symm_apply _)
    have hget : (iterBinaryStep S B i).cert.successor[idx] =
        ((decode _ _ hrot).rotate d).index := by
      rw [← List.getD_eq_getElem _ 0 hidx, ← hd, ← index_decode_rotate hrot]
    rw [hget, ← hE]
    exact dart_index_lt ((decode _ _ hrot).rotate d)
  let Bound : ℕ → ℕ := fun k =>
    let Vm := n0 + k * nS + 2
    let Em := 2 * (m0 + k * mS) + 2
    600 + 800 * Vm * Vm + 800 * Em * Em
  have hBpoly : PolyBounded (fun k => (encUnary k).length) Bound := by
    have hpoly : PolynomiallyBounded Bound := by dsimp only [Bound]; fun_prop
    have h := PolyBounded.of_polynomiallyBounded (fun k : ℕ => (encUnary k).length) hpoly
    simpa only [encUnary_apply, List.length_replicate] using h
  refine ComputableInPolyTime.iterate ComputableInPolyTime.id'
    (ComputableInPolyTime.const B) (computableInPolyTime_stackBinaryStep S) hBpoly ?_
  intro k i hi
  have hval := isValidBinaryGadget_iterBinaryStep hS hB i
  obtain ⟨hVlen, hElen, hClen, hCmem⟩ := hsizes i
  set Bi := iterBinaryStep S B i
  let Vm := n0 + k * nS + 2
  let Em := 2 * (m0 + k * mS) + 2
  have hNatLen : ∀ n, (encNat n).length ≤ n + 2 := fun n => by
    change n.bits.length ≤ n + 2; rw [Nat.size_eq_bits_len]
    exact (Nat.size_le_self n).trans (by omega)
  have hListNat : ∀ (l : List ℕ) (M : ℕ), (∀ x ∈ l, x ≤ M) →
      (encList encNat l).length ≤ l.length * (2 * (M + 2) + 1) + 1 := fun l M hM => by
    rw [length_encList]
    have h1 : ∀ y ∈ l.map (fun x => 2 * (encNat x).length + 1), y ≤ 2 * (M + 2) + 1 := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have := hNatLen x; have := hM x hx; omega
    have h2 := List.sum_le_length_nsmul _ _ h1
    simp only [List.length_map, smul_eq_mul] at h2; omega
  have hListEdge : ∀ (l : List (ℕ × ℕ)) (M : ℕ), (∀ e ∈ l, e.1 ≤ M ∧ e.2 ≤ M) →
      (encList (encPair encNat encNat) l).length ≤ l.length * (6 * (M + 2) + 5) + 1 := by
    intro l M hM; rw [length_encList]
    have h1 : ∀ y ∈ l.map (fun e => 2 * (encPair encNat encNat e).length + 1),
        y ≤ 6 * (M + 2) + 5 := by
      intro y hy; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      have := hNatLen e.1; have := hNatLen e.2; have := hM e he
      simp only [length_encPair]; omega
    have h2 := List.sum_le_length_nsmul _ _ h1
    simp only [List.length_map, smul_eq_mul] at h2; omega
  have hVle : Bi.graph.vertices.length ≤ n0 + k * nS := by
    have : i * (nS - 2) ≤ k * nS := Nat.mul_le_mul hi (Nat.sub_le _ _)
    omega
  have hEle : Bi.graph.edges.length ≤ m0 + k * mS := by
    have : i * mS ≤ k * mS := Nat.mul_le_mul_right mS hi; omega
  have h1 : (encList encNat Bi.graph.vertices).length ≤ Vm * (2 * Vm + 1) + 1 := by
    have h := hListNat Bi.graph.vertices (n0 + k * nS) (fun v hv => by
      rw [hval.1] at hv; have := List.mem_range.mp hv; omega)
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1)
  have h2 : (encList (encPair encNat encNat) Bi.graph.edges).length ≤ Em * (6 * Vm + 5) + 1 := by
    have h := hListEdge Bi.graph.edges (n0 + k * nS) (fun e he => by
      have := hval.2.2.2.2.1 e he; omega)
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1)
  have h3 : (encList encNat Bi.cert.successor).length ≤ Em * (2 * Em + 1) + 1 := by
    have h := hListNat Bi.cert.successor (2 * (m0 + k * mS)) (fun x hx => by
      have := hCmem x hx; omega)
    exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1)
  have hG : (encGraph Bi.graph).length ≤
      2 * (Vm * (2 * Vm + 1) + 1) + (Em * (6 * Vm + 5) + 1) + 2 := by
    rw [encGraph_apply]; simp only [encGraphFields, length_encPair]; omega
  have hC : (encRotationCertificate Bi.cert).length ≤ Em * (2 * Em + 1) + 1 := by
    rw [encRotationCertificate_apply]; exact h3
  have htL : (encNat Bi.tipL).length ≤ Vm := (hNatLen _).trans (by have := hval.2.1; omega)
  have htR : (encNat Bi.tipR).length ≤ Vm := (hNatLen _).trans (by have := hval.2.2.1; omega)
  have hdL : (encNat Bi.dartL).length ≤ Em :=
    (hNatLen _).trans (by have := hval.2.2.2.2.2.2.2.2.1; omega)
  have hdR : (encNat Bi.dartR).length ≤ Em :=
    (hNatLen _).trans (by have := hval.2.2.2.2.2.2.2.2.2.1; omega)
  have hTot : (encRawBinaryGadget Bi).length ≤
      32 * (encGraph Bi.graph).length + 16 * (encRotationCertificate Bi.cert).length +
        8 * (encNat Bi.tipL).length + 4 * (encNat Bi.tipR).length +
        2 * (encNat Bi.dartL).length + (encNat Bi.dartR).length + 40 := by
    rw [encRawBinaryGadget_apply]; simp only [encRawBinaryGadgetFields, length_encPair]; omega
  have hcross : Em * Vm ≤ Vm * Vm + Em * Em := by
    rcases le_total Vm Em with h | h
    · exact (Nat.mul_le_mul_left Em h).trans (Nat.le_add_left _ _)
    · exact (Nat.mul_le_mul_right Vm h).trans (Nat.le_add_right _ _)
  have hVm1 : Vm ≤ Vm * Vm := Nat.le_mul_self Vm
  have hEm1 : Em ≤ Em * Em := Nat.le_mul_self Em
  have hG' : (encGraph Bi.graph).length ≤ 4 * (Vm * Vm) + 6 * (Em * Vm) + 2 * Vm + 5 * Em + 5 := by
    have : 2 * (Vm * (2 * Vm + 1) + 1) + (Em * (6 * Vm + 5) + 1) + 2 =
        4 * (Vm * Vm) + 6 * (Em * Vm) + 2 * Vm + 5 * Em + 5 := by ring
    omega
  have hC' : (encRotationCertificate Bi.cert).length ≤ 2 * (Em * Em) + Em + 1 := by
    have : Em * (2 * Em + 1) + 1 = 2 * (Em * Em) + Em + 1 := by ring
    omega
  change (encRawBinaryGadget Bi).length ≤ 600 + 800 * Vm * Vm + 800 * Em * Em
  have hBnd : 600 + 800 * Vm * Vm + 800 * Em * Em =
      600 + 800 * (Vm * Vm) + 800 * (Em * Em) := by ring
  rw [hBnd]
  omega

end Papers.arxiv_1001_0464
