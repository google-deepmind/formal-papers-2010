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

public import Papers.arxiv_1001_0464.HolantDefs
public import Papers.arxiv_1001_0464.PlanarSurgery
public import CslibFrontier.Computability.Complexity.Problems.SAT.Incidence

import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Papers.arxiv_1001_0464.PlanarTriangle

/-!
# Planar 3-Regular Grid Construction for `#VertexCover` (`Hol(0, 1)`)

Constructs the closed-form planar 3-regular labeled grid `(vcBaseGrid ψ c₀, vcBaseCert ψ c₀)`
from any 3-uniform CNF `ψ : CNF ℕ` with variable occurrences `≤ 3` and a genus-0 rotation
certificate `c₀` of `SAT.incidenceGraph ψ`, proving validity and genus-zero planarity via
`PlanarTriangle.verifyGenusZero_expandDeg3ToTriangle` and pendant-edge surgery.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Cslib.Logic.PL

/-! ### Auxiliary Rotation, Dart-Index, and Max-Bound Lemmas -/

private theorem dart_vertex_false' {G : Graph} (e : Fin G.edges.length) :
    Dart.vertex (G := G) (e, false) = G.edges[e.val].1 := by
  simp [Dart.vertex, Graph.edgeEndpoint]

private theorem dart_vertex_true' {G : Graph} (e : Fin G.edges.length) :
    Dart.vertex (G := G) (e, true) = G.edges[e.val].2 := by
  simp [Dart.vertex, Graph.edgeEndpoint]

private def dartIdxVertex (G : Graph) (d : ℕ) : ℕ :=
  let e := G.edges.getD (d / 2) (0, 0)
  if d % 2 = 0 then e.1 else e.2

private theorem dartIdxVertex_eq_dart_vertex {G : Graph} (d : Dart G) :
    dartIdxVertex G d.index = d.vertex := by
  rcases d with ⟨⟨i, hi⟩, b⟩
  cases b
  · rw [dart_vertex_false']
    simp only [dartIdxVertex, Dart.index, Bool.toNat_false, add_zero,
      Nat.mul_div_cancel_left i (by decide : 0 < 2), Nat.mul_mod_right, ↓reduceIte,
      List.getD_eq_getElem _ _ hi]
  · rw [dart_vertex_true']
    have hdiv : (2 * i + 1) / 2 = i := by omega
    have hmod : (2 * i + 1) % 2 = 1 := by omega
    simp only [dartIdxVertex, Dart.index, Bool.toNat_true, hdiv, hmod,
      show ¬ (1 : ℕ) = 0 by decide, ↓reduceIte, List.getD_eq_getElem _ _ hi]

private theorem endpointsDeclared_of_verifyRotation {G : Graph} {c : RotationCertificate}
    (hrot : verifyRotation G c = true) :
    ∀ u ∈ G.incidenceVertices, u ∈ G.vertices := by
  intro u hu
  have h1 := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp
    ((Bool.and_eq_true ..).mp hrot).1).1).1
  have h2 := (List.all_eq_true.mp h1) u hu
  obtain ⟨v, hv, hveq⟩ := List.any_eq_true.mp h2
  rwa [← of_decide_eq_true hveq]

private theorem foldl_max_ge_init (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih => exact (le_max_left init a).trans (ih (max init a))

private theorem mem_le_foldl_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) (init : ℕ) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => nomatch hx
  | cons a t ih =>
      rcases List.mem_cons.mp hx with rfl | ht
      · exact (le_max_right init x).trans (foldl_max_ge_init t (max init x))
      · exact ih ht (max init a)

private theorem getD_appendDisjointCert_pendant {m : ℕ} {c : RotationCertificate}
    (hclen : c.successor.length = 2 * m) {j : ℕ} (hj : j < 2 * m + 2) :
    (appendDisjointCert m c ⟨[0, 1]⟩).successor.getD j 0 =
      if j < 2 * m then c.successor.getD j 0 else j := by
  rw [appendDisjointCert_successor]
  rw [List.getD_eq_getElem _ _ (by simp [hclen]; omega)]
  by_cases hlt : j < 2 * m
  · rw [ite_eq_left hlt, List.getElem_append_left (by omega),
      ← List.getD_eq_getElem _ 0 (by omega)]
  · rw [ite_eq_right hlt, List.getElem_append_right (by omega)]
    have hcase : j = 2 * m ∨ j = 2 * m + 1 := by omega
    rcases hcase with rfl | rfl
    · simp [hclen]
    · have hsub : 2 * m + 1 - c.successor.length = 1 := by omega
      simp [hsub]; omega

/-! ### Genus-0 Pendant-Edge Attachment -/

/-- Attaching a single pendant edge `(v, w)` (`w ∉ H.vertices`) at an existing dart `d` incident to
`v` preserves `verifyGenusZero = true`. -/
private theorem verifyGenusZero_attachOnePendant {H : Graph} {c : RotationCertificate} {v w d : ℕ}
    (hdecl : ∀ u ∈ H.incidenceVertices, u ∈ H.vertices)
    (hc : verifyGenusZero H c = true)
    (hv : v ∈ H.vertices) (hw : w ∉ H.vertices)
    (hd : d < 2 * H.edges.length) (hdv : dartIdxVertex H d = v) :
    verifyGenusZero ⟨H.vertices ++ [w], H.edges ++ [(v, w)]⟩
      (certSwap (appendDisjointCert H.edges.length c ⟨[0, 1]⟩) d (2 * H.edges.length)) = true := by
  let u : ℕ := max (H.vertices.foldl max 0 + 1) (w + 1)
  have hu_not : u ∉ H.vertices := fun h => by
    have := mem_le_foldl_max h 0; dsimp only [u] at this; omega
  have huw : u ≠ w := by dsimp only [u]; omega
  let P0 : Graph := ⟨[0, 1], [(0, 1)]⟩; let cP : RotationCertificate := ⟨[0, 1]⟩
  have hP0_gen : verifyGenusZero P0 cP = true := by decide
  have hP0_decl : ∀ x ∈ P0.incidenceVertices, x ∈ P0.vertices := by
    rw [endpointsDeclared_iff]; intro e he
    simp only [P0, List.mem_singleton] at he; subst he; decide
  let relP : ℕ → ℕ := fun k => if k = 0 then u else w
  have hrelP_inj : Set.InjOn relP {x | x ∈ P0.vertices} := by
    intro a ha b hb hab
    simp only [Set.mem_ofPred_eq, P0, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact absurd (show u = w by simpa [relP] using hab) huw
    · exact absurd (show w = u by simpa [relP] using hab).symm huw
    · rfl
  let P : Graph := P0.relabel relP
  have hP_eq : P = ⟨[u, w], [(u, w)]⟩ := by simp [P, P0, Graph.relabel, relP]
  have hP_elen : P.edges.length = 1 := by rw [hP_eq]; rfl
  have hP_decl := endpoints_declared_relabel P0 relP hP0_decl
  have hP_gen := verifyGenusZero_relabel_of_injOn relP hP0_decl hrelP_inj hP0_gen
  have hdisj : ∀ a ∈ H.vertices, ∀ b ∈ P.vertices, a ≠ b := fun a ha b hb hab => by
    subst hab; rw [hP_eq] at hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> [exact hu_not ha; exact hw ha]
  let H1 := appendDisjointGraph H P; let c1 := appendDisjointCert H.edges.length c cP
  have hH1_decl := endpointsDeclared_appendDisjointGraph hdecl hP_decl
  have hH1_gen := verifyGenusZero_appendDisjoint hdecl hP_decl hdisj hc hP_gen
  let dH0 : Dart H := (Dart.indexEquiv H).symm ⟨d, hd⟩
  have hH1_elen : H1.edges.length = H.edges.length + 1 := by simp [H1, hP_elen]
  let dH : Dart H1 := (⟨dH0.1.val, by rw [hH1_elen]; omega⟩, dH0.2)
  let dP : Dart H1 := (⟨H.edges.length, by rw [hH1_elen]; omega⟩, false)
  have hiH0 : dH0.index = d := congrArg Fin.val ((Dart.indexEquiv H).apply_symm_apply ⟨d, hd⟩)
  have hiH : dH.index = d := by
    rcases hh : dH0 with ⟨⟨i, hi⟩, b⟩
    have hi' : 2 * i + b.toNat = d := by simpa [hh, Dart.index] using hiH0
    simpa [dH, hh, Dart.index] using hi'
  have hiP : dP.index = 2 * H.edges.length := by simp [dP, Dart.index]
  have hvH : dH.vertex = v := by
    have hdv' : dH0.vertex = v := by rw [← dartIdxVertex_eq_dart_vertex, hiH0, hdv]
    rcases hh : dH0 with ⟨⟨i, hi⟩, b⟩
    rw [hh] at hdv'
    cases b
    · have h1 : dH.vertex = (H1.edges[i]'(by rw [hH1_elen]; omega)).1 := by
        simpa [dH, hh] using dart_vertex_false' (G := H1) ⟨i, by rw [hH1_elen]; omega⟩
      have h0 : Dart.vertex (G := H) (⟨i, hi⟩, false) = H.edges[i].1 :=
        dart_vertex_false' (G := H) ⟨i, hi⟩
      rw [h1, ← hdv', h0]; simp [H1, List.getElem_append_left hi]
    · have h1 : dH.vertex = (H1.edges[i]'(by rw [hH1_elen]; omega)).2 := by
        simpa [dH, hh] using dart_vertex_true' (G := H1) ⟨i, by rw [hH1_elen]; omega⟩
      have h0 : Dart.vertex (G := H) (⟨i, hi⟩, true) = H.edges[i].2 :=
        dart_vertex_true' (G := H) ⟨i, hi⟩
      rw [h1, ← hdv', h0]; simp [H1, List.getElem_append_left hi]
  have hvP : dP.vertex = u := by
    have h1 : dP.vertex = (H1.edges[H.edges.length]'(by rw [hH1_elen]; omega)).1 :=
      dart_vertex_false' (G := H1) ⟨H.edges.length, by rw [hH1_elen]; omega⟩
    rw [h1]; simp [H1, hP_eq]
  have hne : dH.vertex ≠ dP.vertex := by
    rw [hvH, hvP]; exact fun h => hu_not (h ▸ hv)
  have hnc : ¬ SameComponent H1 dH.vertex dP.vertex := by
    rw [hvH, hvP]
    exact not_sameComponent_appendDisjoint hdecl hP_decl hdisj hv
      (show u ∈ P.vertices by rw [hP_eq]; simp)
  have hM_gen := verifyGenusZero_mergeVertices hH1_decl hH1_gen dH dP hne hnc
  have hM_decl := endpoints_declared_relabel H1 (Function.update id dP.vertex dH.vertex) hH1_decl
  have hEdgesEq : (mergeGraph dH dP).edges =
      (⟨H.vertices ++ [w], H.edges ++ [(v, w)]⟩ : Graph).edges := by
    change (H1.edges.map fun e => (Function.update id dP.vertex dH.vertex e.1,
        Function.update id dP.vertex dH.vertex e.2)) = H.edges ++ [(v, w)]
    rw [hvH, hvP]
    simp only [H1, appendDisjointGraph_edges, hP_eq, List.map_append, List.map_cons, List.map_nil]
    congr 1
    · conv_rhs => rw [← List.map_id H.edges]
      refine List.map_congr_left fun e he => ?_
      have hhe := (endpointsDeclared_iff H).mp hdecl e he
      have h1 : e.1 ≠ u := fun h => hu_not (h ▸ hhe.1)
      have h2 : e.2 ≠ u := fun h => hu_not (h ▸ hhe.2)
      simp [Function.update_of_ne h1, Function.update_of_ne h2]
    · simp [Function.update_self, Function.update_of_ne huw.symm]
  have hFin_decl : ∀ x ∈ (⟨H.vertices ++ [w], H.edges ++ [(v, w)]⟩ : Graph).incidenceVertices,
      x ∈ (⟨H.vertices ++ [w], H.edges ++ [(v, w)]⟩ : Graph).vertices := by
    rw [endpointsDeclared_iff]; intro e he
    rcases List.mem_append.mp he with he | he
    · have hhe := (endpointsDeclared_iff H).mp hdecl e he
      exact ⟨List.mem_append_left _ hhe.1, List.mem_append_left _ hhe.2⟩
    · simp only [List.mem_singleton] at he; subst he
      exact ⟨List.mem_append_left _ hv, List.mem_append_right _ (List.mem_singleton_self w)⟩
  have hFin := verifyGenusZero_of_edges_eq hEdgesEq hM_decl hFin_decl hM_gen
  have hcEq : certSwap c1 dH.index dP.index =
      certSwap (appendDisjointCert H.edges.length c ⟨[0, 1]⟩) d (2 * H.edges.length) := by
    dsimp only [c1, cP]; rw [hiH, hiP]
  rwa [hcEq] at hFin

/-! ### Incidence Graph Structure of a 3-Uniform Formula -/

private theorem occurrences_offset_len3 (ψ : CNF ℕ) (h3 : ∀ c ∈ ψ, c.length = 3) (s : ℕ) :
    let occ := (ψ.zipIdx s).flatMap fun c =>
      c.1.zipIdx.map fun l => (⟨c.2, l.2, l.1⟩ : Occurrence ℕ)
    occ.length = 3 * ψ.length ∧
      ∀ (j : ℕ) (hj : j < ψ.length) (r : ℕ) (hr : r < 3),
        occ.getD (3 * j + r) ⟨0, 0, (0, false)⟩ =
          ⟨s + j, r, ψ[j][r]'(by rw [h3 _ (List.getElem_mem hj)]; exact hr)⟩ := by
  induction ψ generalizing s with
  | nil => simp
  | cons c ψ ih =>
      have hc3 : c.length = 3 := h3 c (List.mem_cons_self ..)
      have hψ3 : ∀ d ∈ ψ, d.length = 3 := fun d hd => h3 d (List.mem_cons_of_mem _ hd)
      obtain ⟨hlen, hget⟩ := ih hψ3 (s + 1)
      simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_map,
        List.length_zipIdx, hc3, List.length_cons]
      refine ⟨by omega, fun j hj r hr => ?_⟩
      cases j with
      | zero =>
          have hlt : r < (c.zipIdx.map fun l => (⟨s, l.2, l.1⟩ : Occurrence ℕ)).length := by
            simp [hc3, hr]
          rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero,
            List.getD_eq_getElem _ _ (by simp [hc3, hlen]; omega),
            List.getElem_append_left hlt]
          simp [List.getElem_zipIdx]
      | succ j =>
          have hj' : j < ψ.length := Nat.lt_of_succ_lt_succ hj
          have hpre : (c.zipIdx.map fun l => (⟨s, l.2, l.1⟩ : Occurrence ℕ)).length = 3 := by
            simp [hc3]
          have hge : 3 ≤ 3 * (j + 1) + r := by omega
          have hlt : 3 * (j + 1) + r <
              3 + ((ψ.zipIdx (s + 1)).flatMap fun c =>
                c.1.zipIdx.map fun l => (⟨c.2, l.2, l.1⟩ : Occurrence ℕ)).length := by
            rw [hlen]; omega
          rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hpre]; exact hlt),
            List.getElem_append_right (by rw [hpre]; exact hge)]
          have hsub : 3 * (j + 1) + r -
              (c.zipIdx.map fun l => (⟨s, l.2, l.1⟩ : Occurrence ℕ)).length = 3 * j + r := by
            rw [hpre]; omega
          simp only [hsub]
          rw [← List.getD_eq_getElem _ ⟨0, 0, (0, false)⟩ (by rw [hlen]; omega), hget j hj' r hr]
          congr 1; omega

theorem incidenceGraph_edges_len3 {ψ : CNF ℕ} (h3 : ∀ c ∈ ψ, c.length = 3) :
    (SAT.incidenceGraph ψ).edges.length = 3 * ψ.length ∧
      ∀ (j : ℕ) (hj : j < ψ.length) (r : ℕ) (hr : r < 3),
        (SAT.incidenceGraph ψ).edges.getD (3 * j + r) (0, 0) =
          (ψ.distinctVars.idxOf (ψ[j][r]'(by rw [h3 _ (List.getElem_mem hj)]; exact hr)).1,
            ψ.distinctVars.length + j) := by
  obtain ⟨hlen, hget⟩ := occurrences_offset_len3 ψ h3 0
  refine ⟨by simp [SAT.incidenceGraph, occurrences, hlen], fun j hj r hr => ?_⟩
  have hlt : 3 * j + r < (occurrences ψ).length := by rw [occurrences, hlen]; omega
  simp only [SAT.incidenceGraph]
  rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map,
    ← List.getD_eq_getElem _ ⟨0, 0, (0, false)⟩ hlt]
  have hg := hget j hj r hr
  simp only [Nat.zero_add] at hg
  change (fun o : Occurrence ℕ =>
    (ψ.distinctVars.idxOf o.lit.1, ψ.distinctVars.length + o.clause))
    ((occurrences ψ).getD (3 * j + r) ⟨0, 0, (0, false)⟩) = _
  rw [occurrences, hg]

theorem vertDeg_incidenceGraph_var {ψ : CNF ℕ} {v : ℕ} (hv : v < ψ.distinctVars.length) :
    vertDeg (SAT.incidenceGraph ψ) v = ψ.vars.count ψ.distinctVars[v] := by
  rw [vertDeg_eq_sum_edges]
  dsimp only [SAT.incidenceGraph]
  have hmap : (((occurrences ψ).map fun o =>
      (ψ.distinctVars.idxOf o.lit.1, ψ.distinctVars.length + o.clause)).map
        fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) =
      (occurrences ψ).map fun o => if o.lit.1 = ψ.distinctVars[v] then 1 else 0 := by
    rw [List.map_map]
    refine List.map_congr_left fun o ho => ?_
    dsimp only [Function.comp_def]
    have hne : ψ.distinctVars.length + o.clause ≠ v := by omega
    simp only [hne, ↓reduceIte, add_zero]
    have hmem : o.lit.1 ∈ ψ.distinctVars :=
      CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences ho)
    have hiff : ψ.distinctVars.idxOf o.lit.1 = v ↔ o.lit.1 = ψ.distinctVars[v] := by
      constructor
      · intro h
        have hlt := List.idxOf_lt_length_of_mem hmem
        have hge := List.getElem_idxOf hlt
        calc o.lit.1 = ψ.distinctVars[ψ.distinctVars.idxOf o.lit.1]'hlt := hge.symm
          _ = ψ.distinctVars[v]'hv := by simp [h]
      · intro h; rw [h, List.Nodup.idxOf_getElem (CNF.nodup_distinctVars ψ) v hv]
    by_cases h : o.lit.1 = ψ.distinctVars[v]
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  rw [hmap]
  have hsum : ∀ (l : List ℕ) (x : ℕ), (l.map fun y => if y = x then 1 else 0).sum = l.count x := by
    intro l x; induction l with
    | nil => simp
    | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.count_cons, ih]
        by_cases h : a = x
        · subst h; simp; omega
        · simp [h]
  rw [← hsum ψ.vars ψ.distinctVars[v], ← map_occurrences ψ, List.map_map]; rfl

theorem incidenceGraph_var_deg_bounds {ψ : CNF ℕ} (hcnt : ∀ x, ψ.vars.count x ≤ 3)
    {v : ℕ} (hv : v < ψ.distinctVars.length) :
    1 ≤ vertDeg (SAT.incidenceGraph ψ) v ∧ vertDeg (SAT.incidenceGraph ψ) v ≤ 3 := by
  rw [vertDeg_incidenceGraph_var hv]
  have hmem : ψ.distinctVars[v] ∈ ψ.vars := CNF.mem_distinctVars.mp (List.getElem_mem hv)
  exact ⟨Nat.succ_le_of_lt (List.count_pos_iff.mpr hmem), hcnt _⟩

theorem incidenceGraph_clause_cycle {ψ : CNF ℕ} {c₀ : RotationCertificate}
    (h3 : ∀ c ∈ ψ, c.length = 3)
    (hrot : verifyRotation (SAT.incidenceGraph ψ) c₀ = true) {j : ℕ} (hj : j < ψ.length) :
    let i0 := 6 * j + 1
    let i1 := c₀.successor.getD i0 0
    let i2 := c₀.successor.getD i1 0
    i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
      (i1 = 6 * j + 3 ∨ i1 = 6 * j + 5) ∧ (i2 = 6 * j + 3 ∨ i2 = 6 * j + 5) ∧
      c₀.successor.getD i2 0 = i0 := by
  intro i0 i1 i2
  let G := SAT.incidenceGraph ψ
  obtain ⟨hElen, hEget⟩ := incidenceGraph_edges_len3 h3
  let r := decode G c₀ hrot
  let da : Dart G := (Dart.indexEquiv G).symm ⟨6 * j + 1, by rw [hElen]; omega⟩
  let db : Dart G := (Dart.indexEquiv G).symm ⟨6 * j + 3, by rw [hElen]; omega⟩
  let dc : Dart G := (Dart.indexEquiv G).symm ⟨6 * j + 5, by rw [hElen]; omega⟩
  have hia : da.index = 6 * j + 1 := congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply _)
  have hib : db.index = 6 * j + 3 := congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply _)
  have hic : dc.index = 6 * j + 5 := congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply _)
  have hvert : ∀ d : Dart G, d.vertex = ψ.distinctVars.length + j ↔ d = da ∨ d = db ∨ d = dc := by
    intro d
    rcases d with ⟨⟨e, he⟩, b⟩
    have hlt : e < 3 * ψ.length := hElen ▸ he
    have heq := hEget (e / 3) (by omega) (e % 3) (Nat.mod_lt e (by decide))
    rw [Nat.div_add_mod e 3, List.getD_eq_getElem _ _ he] at heq
    have hv1 : G.edges[e].1 < ψ.distinctVars.length :=
      (SAT.incidenceGraph_bipartite (List.getElem_mem he)).1
    cases b
    · have hv : Dart.vertex (G := G) (⟨e, he⟩, false) = G.edges[e].1 :=
        dart_vertex_false' (G := G) ⟨e, he⟩
      refine ⟨fun h => by rw [hv] at h; omega, ?_⟩
      rintro (h | h | h)
      · have := congrArg Dart.index h; rw [hia] at this; simp [Dart.index] at this; omega
      · have := congrArg Dart.index h; rw [hib] at this; simp [Dart.index] at this; omega
      · have := congrArg Dart.index h; rw [hic] at this; simp [Dart.index] at this; omega
    · have hv : Dart.vertex (G := G) (⟨e, he⟩, true) = ψ.distinctVars.length + e / 3 := by
        rw [dart_vertex_true' (G := G) ⟨e, he⟩]; exact congrArg Prod.snd heq
      rw [hv]
      refine ⟨fun h => ?_, ?_⟩
      · have hdiv : e / 3 = j := by omega
        rcases (by omega : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2) with hm | hm | hm
        · left; apply (Dart.indexEquiv G).injective; apply Fin.ext
          change 2 * e + 1 = da.index; rw [hia]; omega
        · right; left; apply (Dart.indexEquiv G).injective; apply Fin.ext
          change 2 * e + 1 = db.index; rw [hib]; omega
        · right; right; apply (Dart.indexEquiv G).injective; apply Fin.ext
          change 2 * e + 1 = dc.index; rw [hic]; omega
      · rintro (h | h | h)
        · have := congrArg Dart.index h; rw [hia] at this; simp [Dart.index] at this; omega
        · have := congrArg Dart.index h; rw [hib] at this; simp [Dart.index] at this; omega
        · have := congrArg Dart.index h; rw [hic] at this; simp [Dart.index] at this; omega
  have hva : da.vertex = ψ.distinctVars.length + j := (hvert da).mpr (Or.inl rfl)
  have hvb : db.vertex = ψ.distinctVars.length + j := (hvert db).mpr (Or.inr (Or.inl rfl))
  have hvc : dc.vertex = ψ.distinctVars.length + j := (hvert dc).mpr (Or.inr (Or.inr rfl))
  have hab : da ≠ db := fun h => by have := congrArg Dart.index h; rw [hia, hib] at this; omega
  have hac : da ≠ dc := fun h => by have := congrArg Dart.index h; rw [hia, hic] at this; omega
  have hbc : db ≠ dc := fun h => by have := congrArg Dart.index h; rw [hib, hic] at this; omega
  let d1 := r.rotate da; let d2 := r.rotate d1
  have hd1_ne_a : d1 ≠ da := fun h => by
    obtain ⟨k, hk⟩ := ((r.sameCycle_iff da db).mpr (hva.trans hvb.symm)).exists_nat_pow_eq
    have hfix : ∀ m : ℕ, (r.rotate ^ m) da = da := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; exact h
    exact hab ((hfix k).symm.trans hk)
  have hd1_bc : d1 = db ∨ d1 = dc :=
    ((hvert d1).mp ((r.vertex_rotate da).trans hva)).resolve_left hd1_ne_a
  have hd2_ne_d1 : d2 ≠ d1 := fun h => hd1_ne_a (r.rotate.injective h)
  have hd2_ne_a : d2 ≠ da := fun h => by
    have hmem2 : ∀ m : ℕ, (r.rotate ^ m) da = da ∨ (r.rotate ^ m) da = d1 := fun m => by
      induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with hm | hm <;> [exact Or.inr (by rw [hm]); exact Or.inl (by rw [hm]; exact h)]
    rcases hd1_bc with h1 | h1
    · obtain ⟨k, hk⟩ := ((r.sameCycle_iff da dc).mpr (hva.trans hvc.symm)).exists_nat_pow_eq
      rcases hmem2 k with hm | hm <;>
        [exact hac (hm.symm.trans hk); exact hbc (h1.symm.trans (hm.symm.trans hk))]
    · obtain ⟨k, hk⟩ := ((r.sameCycle_iff da db).mpr (hva.trans hvb.symm)).exists_nat_pow_eq
      rcases hmem2 k with hm | hm <;>
        [exact hab (hm.symm.trans hk); exact hbc.symm (h1.symm.trans (hm.symm.trans hk))]
  have hd2_bc : d2 = db ∨ d2 = dc :=
    ((hvert d2).mp ((r.vertex_rotate d1).trans ((r.vertex_rotate da).trans hva))).resolve_left
      hd2_ne_a
  have hd3_eq : r.rotate d2 = da := by
    have hm : r.rotate d2 = da ∨ r.rotate d2 = db ∨ r.rotate d2 = dc :=
      (hvert (r.rotate d2)).mp ((r.vertex_rotate d2).trans
        ((r.vertex_rotate d1).trans ((r.vertex_rotate da).trans hva)))
    rcases hm with h | h | h
    · exact h
    · rcases hd1_bc with h1 | h1
      · exact absurd (r.rotate.injective (h.trans h1.symm)) hd2_ne_a
      · rcases hd2_bc with h2 | h2
        · exact absurd (r.rotate.injective (h.trans h2.symm)) hd2_ne_d1
        · exact absurd (h1.trans h2.symm) (Ne.symm hd2_ne_d1)
    · rcases hd1_bc with h1 | h1
      · rcases hd2_bc with h2 | h2
        · exact absurd (h1.trans h2.symm) (Ne.symm hd2_ne_d1)
        · exact absurd (r.rotate.injective (h.trans h2.symm)) hd2_ne_d1
      · exact absurd (r.rotate.injective (h.trans h1.symm)) hd2_ne_a
  have hi1 : d1.index = i1 := by have := index_decode_rotate hrot da; rwa [hia] at this
  have hi2 : d2.index = i2 := by have := index_decode_rotate hrot d1; rwa [hi1] at this
  have hi3 : c₀.successor.getD i2 0 = i0 := by
    have := index_decode_rotate hrot d2; rw [hd3_eq, hia, hi2] at this; exact this.symm
  refine ⟨fun h => hd1_ne_a ((Dart.indexEquiv G).injective
      (Fin.ext (hi1.trans (h.symm.trans hia.symm)))),
    fun h => hd2_ne_a ((Dart.indexEquiv G).injective
      (Fin.ext (hi2.trans (h.symm.trans hia.symm)))),
    fun h => hd2_ne_d1 ((Dart.indexEquiv G).injective
      (Fin.ext (hi2.trans (h.symm.trans hi1.symm)))),
    ?_, ?_, hi3⟩
  · rcases hd1_bc with h | h
    · exact Or.inl (hi1.symm.trans (congrArg Dart.index h |>.trans hib))
    · exact Or.inr (hi1.symm.trans (congrArg Dart.index h |>.trans hic))
  · rcases hd2_bc with h | h
    · exact Or.inl (hi2.symm.trans (congrArg Dart.index h |>.trans hib))
    · exact Or.inr (hi2.symm.trans (congrArg Dart.index h |>.trans hic))

/-! ### Closed-Form Clause-to-Triangle Expansion (`vcTriGraphPrefix`, `vcTriCertPrefix`) -/

/-- Three spoke edges associated with clause `j` in the closed-form triangle expansion. -/
@[expose] def vcSpokeBlock (G₀ : Graph) (c₀ : RotationCertificate) (nV nC j : ℕ) :
    List (ℕ × ℕ) :=
  let i0 := 6 * j + 1
  let i1 := c₀.successor.getD i0 0
  let v0 := nV + nC + 3 * j
  let v1 := nV + nC + 3 * j + 1
  let v2 := nV + nC + 3 * j + 2
  [0, 1, 2].map fun r =>
    let e := G₀.edges.getD (3 * j + r) (0, 0)
    let d := 6 * j + 2 * r + 1
    (e.1, if d = i0 then v0 else if d = i1 then v1 else v2)

theorem vcSpokeBlock_length (G₀ : Graph) (c₀ : RotationCertificate) (nV nC j : ℕ) :
    (vcSpokeBlock G₀ c₀ nV nC j).length = 3 := rfl

theorem vcSpokeBlock_eq_cons (G₀ : Graph) (c₀ : RotationCertificate) (nV nC j : ℕ) :
    vcSpokeBlock G₀ c₀ nV nC j =
      [((G₀.edges.getD (3 * j) (0, 0)).1, nV + nC + 3 * j),
       ((G₀.edges.getD (3 * j + 1) (0, 0)).1,
         if 6 * j + 3 = c₀.successor.getD (6 * j + 1) 0 then nV + nC + 3 * j + 1
         else nV + nC + 3 * j + 2),
       ((G₀.edges.getD (3 * j + 2) (0, 0)).1,
         if 6 * j + 5 = c₀.successor.getD (6 * j + 1) 0 then nV + nC + 3 * j + 1
         else nV + nC + 3 * j + 2)] := by
  unfold vcSpokeBlock
  simp only [List.map_cons, List.map_nil, Nat.add_zero, Nat.mul_zero, Nat.mul_one,
    show 2 * 2 = 4 by decide, show 6 * j + 2 + 1 = 6 * j + 3 by omega,
    show 6 * j + 4 + 1 = 6 * j + 5 by omega,
    show 6 * j + 3 ≠ 6 * j + 1 by omega, show 6 * j + 5 ≠ 6 * j + 1 by omega, ↓reduceIte]

/-- Total length of the first `m` clause-spoke blocks is `3 * m`. -/
theorem vcSpokeList_length (G₀ : Graph) (c₀ : RotationCertificate) (nV nC m : ℕ) :
    ((List.range m).flatMap (vcSpokeBlock G₀ c₀ nV nC)).length = 3 * m := by
  simp [List.length_flatMap, vcSpokeBlock_length, List.sum_replicate, smul_eq_mul, mul_comm]

/-- The first endpoint of spoke edge `idx` matches the variable endpoint of edge `idx` in `G₀`. -/
theorem vcSpokeList_getElem_fst (G₀ : Graph) (c₀ : RotationCertificate) (nV nC m idx : ℕ)
    (hidx : idx < 3 * m) :
    (((List.range m).flatMap (vcSpokeBlock G₀ c₀ nV nC))[idx]'(by
      rw [vcSpokeList_length]; exact hidx)).1 = (G₀.edges.getD idx (0, 0)).1 := by
  induction m with
  | zero => omega
  | succ m ih =>
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hl := vcSpokeList_length G₀ c₀ nV nC m
      by_cases h' : idx < 3 * m
      · rw [List.getElem_append_left (by rw [hl]; exact h')]; exact ih h'
      · rw [List.getElem_append_right (by rw [hl]; omega)]
        have hc : idx = 3 * m ∨ idx = 3 * m + 1 ∨ idx = 3 * m + 2 := by omega
        rcases hc with rfl | rfl | rfl
        · have hs : 3 * m - ((List.range m).flatMap (vcSpokeBlock G₀ c₀ nV nC)).length = 0 := by
            rw [hl]; omega
          simp only [hs]; rfl
        · have hs : 3 * m + 1 - ((List.range m).flatMap (vcSpokeBlock G₀ c₀ nV nC)).length = 1 :=
            by rw [hl]; omega
          simp only [hs]; rfl
        · have hs : 3 * m + 2 - ((List.range m).flatMap (vcSpokeBlock G₀ c₀ nV nC)).length = 2 :=
            by rw [hl]; omega
          simp only [hs]; rfl

/-- Closed-form graph obtained from `(G₀, c₀)` by expanding clauses `0, …, k - 1` into triangles. -/
@[expose] def vcTriGraphPrefix (G₀ : Graph) (c₀ : RotationCertificate) (nV nC k : ℕ) : Graph :=
  let expEdges := (List.range k).flatMap fun j =>
    let i0 := 6 * j + 1
    let i1 := c₀.successor.getD i0 0
    let v0 := nV + nC + 3 * j
    let v1 := nV + nC + 3 * j + 1
    let v2 := nV + nC + 3 * j + 2
    [0, 1, 2].map fun r =>
      let e := G₀.edges.getD (3 * j + r) (0, 0)
      let d := 6 * j + 2 * r + 1
      (e.1, if d = i0 then v0 else if d = i1 then v1 else v2)
  let triEdges := (List.range k).flatMap fun j =>
    let v0 := nV + nC + 3 * j
    let v1 := nV + nC + 3 * j + 1
    let v2 := nV + nC + 3 * j + 2
    [(v0, v1), (v1, v2), (v2, v0)]
  ⟨List.range nV ++ (List.range (nC - k)).map (fun t => nV + k + t) ++
      (List.range (3 * k)).map (fun t => nV + nC + t),
    expEdges ++ G₀.edges.drop (3 * k) ++ triEdges⟩

@[simp] theorem vcTriGraphPrefix_vertices (G₀ : Graph) (c₀ : RotationCertificate) (nV nC k : ℕ) :
    (vcTriGraphPrefix G₀ c₀ nV nC k).vertices =
      List.range nV ++ (List.range (nC - k)).map (fun t => nV + k + t) ++
        (List.range (3 * k)).map (fun t => nV + nC + t) := rfl

theorem vcTriGraphPrefix_edges (G₀ : Graph) (c₀ : RotationCertificate) (nV nC k : ℕ) :
    (vcTriGraphPrefix G₀ c₀ nV nC k).edges =
      (List.range k).flatMap (vcSpokeBlock G₀ c₀ nV nC) ++ G₀.edges.drop (3 * k) ++
        (List.range k).flatMap fun j =>
          [(nV + nC + 3 * j, nV + nC + 3 * j + 1),
           (nV + nC + 3 * j + 1, nV + nC + 3 * j + 2),
           (nV + nC + 3 * j + 2, nV + nC + 3 * j)] := rfl

/-- Closed-form rotation certificate matching `vcTriGraphPrefix G₀ c₀ nV nC k`. -/
@[expose] def vcTriCertPrefix (c₀ : RotationCertificate) (nC k : ℕ) : RotationCertificate :=
  let expSucc := (List.range k).flatMap fun j =>
    let i0 := 6 * j + 1
    let i1 := c₀.successor.getD i0 0
    let m2 := 6 * nC + 6 * j
    [0, 1, 2].flatMap fun r =>
      let d0 := 6 * j + 2 * r
      let d1 := d0 + 1
      [c₀.successor.getD d0 0, if d1 = i0 then m2 else if d1 = i1 then m2 + 2 else m2 + 4]
  let triSucc := (List.range k).flatMap fun j =>
    let i0 := 6 * j + 1
    let i1 := c₀.successor.getD i0 0
    let i2 := c₀.successor.getD i1 0
    let m2 := 6 * nC + 6 * j
    [m2 + 5, i1, m2 + 1, i2, m2 + 3, i0]
  ⟨expSucc ++ c₀.successor.drop (6 * k) ++ triSucc⟩

private theorem vcTriGraphPrefix_zero (G₀ : Graph) (c₀ : RotationCertificate) (nV nC : ℕ)
    (hV : G₀.vertices = List.range (nV + nC)) :
    vcTriGraphPrefix G₀ c₀ nV nC 0 = G₀ := by
  cases G₀ with
  | mk vs es =>
      have hvs : vs = List.range (nV + nC) := hV
      simp only [vcTriGraphPrefix, Nat.sub_zero, Nat.mul_zero, Nat.add_zero, List.range_zero,
        List.flatMap_nil, List.map_nil, List.nil_append, List.append_nil, List.drop_zero]
      congr 1; rw [hvs, List.range_add]

private theorem vcTriCertPrefix_zero (c₀ : RotationCertificate) (nC : ℕ) :
    vcTriCertPrefix c₀ nC 0 = c₀ := by
  cases c₀ with | mk s => simp [vcTriCertPrefix]

private theorem vcTriGraphPrefix_step {ψ : CNF ℕ} {c₀ : RotationCertificate}
    (h3 : ∀ c ∈ ψ, c.length = 3) (hrot : verifyRotation (SAT.incidenceGraph ψ) c₀ = true)
    {k : ℕ} (hk : k < ψ.length) :
    let G₀ := SAT.incidenceGraph ψ
    let nV := ψ.distinctVars.length
    let nC := ψ.length
    let i0 := 6 * k + 1
    let i1 := c₀.successor.getD i0 0
    let i2 := c₀.successor.getD i1 0
    vcTriGraphPrefix G₀ c₀ nV nC (k + 1) =
      expandDeg3ToTriangleGraph (vcTriGraphPrefix G₀ c₀ nV nC k)
        (nV + k) i0 i1 i2 (nV + nC + 3 * k) (nV + nC + 3 * k + 1) (nV + nC + 3 * k + 2) := by
  intro G₀ nV nC i0 i1 i2
  obtain ⟨hElen, _⟩ := incidenceGraph_edges_len3 h3
  obtain ⟨h01, h02, h12, hi1_bc, hi2_bc, _⟩ := incidenceGraph_clause_cycle h3 hrot hk
  have hG₀_len : G₀.edges.length = 3 * nC := hElen
  have hi1_eq : i1 = 6 * k + 3 ∨ i1 = 6 * k + 5 := hi1_bc
  have hi2_eq : i2 = 6 * k + 3 ∨ i2 = 6 * k + 5 := hi2_bc
  have hvEq : (vcTriGraphPrefix G₀ c₀ nV nC (k + 1)).vertices =
      (expandDeg3ToTriangleGraph (vcTriGraphPrefix G₀ c₀ nV nC k)
        (nV + k) i0 i1 i2 (nV + nC + 3 * k) (nV + nC + 3 * k + 1)
        (nV + nC + 3 * k + 2)).vertices := by
    rw [expandDeg3ToTriangleGraph_vertices]
    simp only [vcTriGraphPrefix]
    have hfilt1 : (List.range nV).filter (fun u => decide (u ≠ nV + k)) = List.range nV :=
      List.filter_eq_self.mpr fun u hu => by have := List.mem_range.mp hu; simp; omega
    have hsub : nC - k = (nC - (k + 1)) + 1 := by omega
    have hfilt2 : ((List.range (nC - k)).map (fun t => nV + k + t)).filter
        (fun u => decide (u ≠ nV + k)) =
        (List.range (nC - (k + 1))).map (fun t => nV + (k + 1) + t) := by
      rw [hsub, List.range_succ_eq_map, List.map_cons, List.filter_cons]
      simp only [Nat.add_zero, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.map_map]
      rw [List.filter_eq_self.mpr]
      · refine List.map_congr_left fun t _ => by dsimp only [Function.comp_def]; omega
      · intro u hu
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
        simp
    have hfilt3 : ((List.range (3 * k)).map (fun t => nV + nC + t)).filter
        (fun u => decide (u ≠ nV + k)) = (List.range (3 * k)).map (fun t => nV + nC + t) :=
      List.filter_eq_self.mpr fun u hu => by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu; simp; omega
    rw [List.filter_append, List.filter_append, hfilt1, hfilt2, hfilt3]
    simp only [List.append_assoc]
    congr 1; congr 1
    have h3s : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [h3s, List.range_add, List.map_append]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, Nat.add_zero, List.cons_append, Nat.add_assoc]
  have heEq : (vcTriGraphPrefix G₀ c₀ nV nC (k + 1)).edges =
      (expandDeg3ToTriangleGraph (vcTriGraphPrefix G₀ c₀ nV nC k)
        (nV + k) i0 i1 i2 (nV + nC + 3 * k) (nV + nC + 3 * k + 1)
        (nV + nC + 3 * k + 2)).edges := by
    rw [expandDeg3ToTriangleGraph_edges]
    simp only [vcTriGraphPrefix]
    set expK := (List.range k).flatMap (vcSpokeBlock G₀ c₀ nV nC)
    set triK := (List.range k).flatMap fun j =>
      [(nV + nC + 3 * j, nV + nC + 3 * j + 1),
       (nV + nC + 3 * j + 1, nV + nC + 3 * j + 2),
       (nV + nC + 3 * j + 2, nV + nC + 3 * j)]
    have hexpK_len : expK.length = 3 * k := vcSpokeList_length G₀ c₀ nV nC k
    have hdrop_split : G₀.edges.drop (3 * k) =
        [G₀.edges.getD (3 * k) (0, 0), G₀.edges.getD (3 * k + 1) (0, 0),
         G₀.edges.getD (3 * k + 2) (0, 0)] ++ G₀.edges.drop (3 * (k + 1)) := by
      apply List.ext_getElem (by simp [hG₀_len]; omega) fun m hm _ => ?_
      have hm' : m < 3 * nC - 3 * k := by simpa [hG₀_len] using hm
      have hgetD : ∀ (t : ℕ) (ht : t < 3), G₀.edges[3 * k + t]'(by rw [hG₀_len]; omega) =
          G₀.edges.getD (3 * k + t) (0, 0) :=
        fun t ht => (List.getD_eq_getElem _ _ (by rw [hG₀_len]; omega)).symm
      rcases m with _ | _ | _ | m
      · rw [List.getElem_drop]; simpa using hgetD 0 (by decide)
      · rw [List.getElem_drop]; simpa using hgetD 1 (by decide)
      · rw [List.getElem_drop]; simpa using hgetD 2 (by decide)
      · rw [List.getElem_drop, List.getElem_append_right (by simp), List.getElem_drop]
        congr 1; simp; omega
    have hrep_other : ∀ (l : List (ℕ × ℕ)) (off : ℕ),
        (∀ idx < l.length, 2 * (off + idx) + 1 < 6 * k + 1 ∨ 6 * k + 5 < 2 * (off + idx)) →
        ((l.zipIdx off).map fun q =>
          ((if 2 * q.2 = i0 then nV + nC + 3 * k
            else if 2 * q.2 = i1 then nV + nC + 3 * k + 1
            else if 2 * q.2 = i2 then nV + nC + 3 * k + 2 else q.1.1),
           (if 2 * q.2 + 1 = i0 then nV + nC + 3 * k
            else if 2 * q.2 + 1 = i1 then nV + nC + 3 * k + 1
            else if 2 * q.2 + 1 = i2 then nV + nC + 3 * k + 2 else q.1.2))) = l := by
      intro l off hoff
      apply List.ext_getElem (by simp) fun idx hidx _ => ?_
      have hidx' : idx < l.length := by simpa using hidx
      simp only [List.getElem_map, List.getElem_zipIdx]
      have hbd := hoff idx hidx'
      have hne_e0 : 2 * (off + idx) ≠ i0 := by dsimp [i0]; omega
      have hne_e1 : 2 * (off + idx) ≠ i1 := by rcases hi1_eq with h | h <;> omega
      have hne_e2 : 2 * (off + idx) ≠ i2 := by rcases hi2_eq with h | h <;> omega
      have hne_o0 : 2 * (off + idx) + 1 ≠ i0 := by dsimp [i0]; omega
      have hne_o1 : 2 * (off + idx) + 1 ≠ i1 := by rcases hi1_eq with h | h <;> omega
      have hne_o2 : 2 * (off + idx) + 1 ≠ i2 := by rcases hi2_eq with h | h <;> omega
      simp [hne_e0, hne_e1, hne_e2, hne_o0, hne_o1, hne_o2]
    change (List.range (k + 1)).flatMap (vcSpokeBlock G₀ c₀ nV nC) ++
      G₀.edges.drop (3 * (k + 1)) ++ _ = _
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    change expK ++ vcSpokeBlock G₀ c₀ nV nC k ++ G₀.edges.drop (3 * (k + 1)) ++ (triK ++ _) =
      ((expK ++ G₀.edges.drop (3 * k) ++ triK).zipIdx.map _) ++ _
    rw [hdrop_split]
    simp only [List.append_assoc, List.zipIdx_append, List.map_append, hexpK_len, List.length_cons,
      List.length_nil, List.length_drop, hG₀_len, Nat.zero_add, Nat.reduceAdd]
    have h1 := hrep_other expK 0 (fun idx hidx => Or.inl (by rw [hexpK_len] at hidx; omega))
    have h3' := hrep_other (G₀.edges.drop (3 * (k + 1))) (3 * k + 3)
      (fun idx _ => Or.inr (by omega))
    have h4 := hrep_other triK (3 * k + 3 + (3 * nC - 3 * (k + 1)))
      (fun idx _ => Or.inr (by omega))
    rw [h1, h3', h4]
    congr 1; congr 1
    simp only [vcSpokeBlock, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil]
    have hne_even : ∀ r : ℕ, 2 * (3 * k + r) ≠ i0 ∧ 2 * (3 * k + r) ≠ i1 ∧ 2 * (3 * k + r) ≠ i2 :=
      fun r => ⟨by dsimp [i0]; omega, by rcases hi1_eq with h | h <;> omega,
        by rcases hi2_eq with h | h <;> omega⟩
    have hne0 := hne_even 0; have hne1 := hne_even 1; have hne2 := hne_even 2
    have hmatch : ∀ d : ℕ, (d = 6 * k + 1 ∨ d = 6 * k + 3 ∨ d = 6 * k + 5) →
        ∀ fallback : ℕ,
        (if d = i0 then nV + nC + 3 * k
         else if d = i1 then nV + nC + 3 * k + 1
         else if d = i2 then nV + nC + 3 * k + 2 else fallback) =
        (if d = i0 then nV + nC + 3 * k
         else if d = i1 then nV + nC + 3 * k + 1 else nV + nC + 3 * k + 2) := fun d hd fb => by
      by_cases ha : d = i0; · simp [ha]
      by_cases hb : d = i1; · simp [hb]
      have hc : d = i2 := by
        have hi12 : i1 ≠ i2 := h12
        dsimp [i0] at ha h01 h02; rcases hd with rfl | rfl | rfl <;>
          rcases hi1_eq with h1 | h1 <;> rcases hi2_eq with h2 | h2 <;> omega
      simp [hc]
    have he1 : 3 * k + 1 + 1 = 3 * k + 2 := by omega
    rw [he1]
    simp only [Nat.add_zero] at hne0
    simp only [Nat.add_zero, hne0.1, hne0.2.1, hne0.2.2, hne1.1, hne1.2.1, hne1.2.2,
      hne2.1, hne2.2.1, hne2.2.2, ↓reduceIte]
    have ha0 : 2 * (3 * k) + 1 = 6 * k + 1 := by omega
    have ha1 : 2 * (3 * k + 1) + 1 = 6 * k + 3 := by omega
    have ha2 : 2 * (3 * k + 2) + 1 = 6 * k + 5 := by omega
    rw [ha0, ha1, ha2, hmatch (6 * k + 1) (Or.inl rfl), hmatch (6 * k + 3) (Or.inr (Or.inl rfl)),
      hmatch (6 * k + 5) (Or.inr (Or.inr rfl))]
    simp [i0, i1, Nat.add_assoc]
  cases hL : vcTriGraphPrefix G₀ c₀ nV nC (k + 1)
  cases hR : expandDeg3ToTriangleGraph (vcTriGraphPrefix G₀ c₀ nV nC k)
    (nV + k) i0 i1 i2 (nV + nC + 3 * k) (nV + nC + 3 * k + 1) (nV + nC + 3 * k + 2)
  rw [hL, hR] at hvEq heEq
  congr

private theorem vcTriCertPrefix_step {ψ : CNF ℕ} {c₀ : RotationCertificate}
    (h3 : ∀ c ∈ ψ, c.length = 3) (hrot : verifyRotation (SAT.incidenceGraph ψ) c₀ = true)
    {k : ℕ} (hk : k < ψ.length) :
    let nC := ψ.length
    let i0 := 6 * k + 1
    let i1 := c₀.successor.getD i0 0
    let i2 := c₀.successor.getD i1 0
    vcTriCertPrefix c₀ nC (k + 1) =
      expandDeg3ToTriangleCert (vcTriCertPrefix c₀ nC k) i0 i1 i2 := by
  intro nC i0 i1 i2
  obtain ⟨hElen, _⟩ := incidenceGraph_edges_len3 h3
  obtain ⟨h01, h02, h12, hi1_bc, hi2_bc, _⟩ := incidenceGraph_clause_cycle h3 hrot hk
  have hc₀_len : c₀.successor.length = 6 * nC := by
    have h := length_of_verifyRotation hrot; rw [hElen] at h; omega
  have hi1_eq : i1 = 6 * k + 3 ∨ i1 = 6 * k + 5 := hi1_bc
  have hi2_eq : i2 = 6 * k + 3 ∨ i2 = 6 * k + 5 := hi2_bc
  have hsEq : (vcTriCertPrefix c₀ nC (k + 1)).successor =
      (expandDeg3ToTriangleCert (vcTriCertPrefix c₀ nC k) i0 i1 i2).successor := by
    rw [expandDeg3ToTriangleCert_successor]
    simp only [vcTriCertPrefix]
    set expK := (List.range k).flatMap fun j =>
      let j0 := 6 * j + 1; let j1 := c₀.successor.getD j0 0; let m2 := 6 * nC + 6 * j
      [0, 1, 2].flatMap fun r =>
        [c₀.successor.getD (6 * j + 2 * r) 0,
         if 6 * j + 2 * r + 1 = j0 then m2 else if 6 * j + 2 * r + 1 = j1 then m2 + 2 else m2 + 4]
    set triK := (List.range k).flatMap fun j =>
      let j0 := 6 * j + 1; let j1 := c₀.successor.getD j0 0; let j2 := c₀.successor.getD j1 0
      let m2 := 6 * nC + 6 * j
      [m2 + 5, j1, m2 + 1, j2, m2 + 3, j0]
    have hexpK_len : expK.length = 6 * k := by
      simp [expK, List.length_flatMap, List.sum_replicate, smul_eq_mul, mul_comm]
    have htriK_len : triK.length = 6 * k := by
      simp [triK, List.length_flatMap, List.sum_replicate, smul_eq_mul, mul_comm]
    have htot_len : (expK ++ c₀.successor.drop (6 * k) ++ triK).length = 6 * nC + 6 * k := by
      simp [hexpK_len, htriK_len, hc₀_len]; omega
    rw [htot_len]
    have hdrop_split : c₀.successor.drop (6 * k) =
        [c₀.successor.getD (6 * k) 0, c₀.successor.getD (6 * k + 1) 0,
         c₀.successor.getD (6 * k + 2) 0, c₀.successor.getD (6 * k + 3) 0,
         c₀.successor.getD (6 * k + 4) 0, c₀.successor.getD (6 * k + 5) 0] ++
        c₀.successor.drop (6 * (k + 1)) := by
      apply List.ext_getElem
      · simp [hc₀_len]; omega
      · intro m hm _
        have hm' : m < 6 * nC - 6 * k := by simpa [hc₀_len] using hm
        have hg : ∀ (t : ℕ) (ht : t < 6), c₀.successor[6 * k + t]'(by rw [hc₀_len]; omega) =
            c₀.successor.getD (6 * k + t) 0 :=
          fun t ht => (List.getD_eq_getElem _ _ (by rw [hc₀_len]; omega)).symm
        rcases m with _ | _ | _ | _ | _ | _ | m
        · rw [List.getElem_drop]; simpa using hg 0 (by decide)
        · rw [List.getElem_drop]; simpa using hg 1 (by decide)
        · rw [List.getElem_drop]; simpa using hg 2 (by decide)
        · rw [List.getElem_drop]; simpa using hg 3 (by decide)
        · rw [List.getElem_drop]; simpa using hg 4 (by decide)
        · rw [List.getElem_drop]; simpa using hg 5 (by decide)
        · rw [List.getElem_drop, List.getElem_append_right (by simp), List.getElem_drop]
          congr 1; simp; omega
    have hrep_other : ∀ (l : List ℕ) (off : ℕ),
        (∀ idx < l.length, off + idx < 6 * k + 1 ∨ 6 * k + 5 < off + idx) →
        ((l.zipIdx off).map fun q =>
          if q.2 = i0 then 6 * nC + 6 * k
          else if q.2 = i1 then 6 * nC + 6 * k + 2
          else if q.2 = i2 then 6 * nC + 6 * k + 4 else q.1) = l := by
      intro l off hoff
      apply List.ext_getElem (by simp) fun idx hidx _ => ?_
      have hidx' : idx < l.length := by simpa using hidx
      simp only [List.getElem_map, List.getElem_zipIdx]
      have hbd := hoff idx hidx'
      have hne0 : off + idx ≠ i0 := by dsimp [i0]; omega
      have hne1 : off + idx ≠ i1 := by rcases hi1_eq with h | h <;> omega
      have hne2 : off + idx ≠ i2 := by rcases hi2_eq with h | h <;> omega
      simp [hne0, hne1, hne2]
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hdrop_split]
    simp only [List.append_assoc, List.zipIdx_append, List.map_append, hexpK_len, List.length_cons,
      List.length_nil, List.length_drop, hc₀_len, Nat.zero_add, Nat.reduceAdd]
    have h1 := hrep_other expK 0 (fun idx hidx => Or.inl (by rw [hexpK_len] at hidx; omega))
    have h3' := hrep_other (c₀.successor.drop (6 * (k + 1))) (6 * k + 6)
      (fun idx _ => Or.inr (by omega))
    have h4 := hrep_other triK (6 * k + 6 + (6 * nC - 6 * (k + 1)))
      (fun idx _ => Or.inr (by omega))
    rw [h1, h3', h4]
    congr 1; congr 1
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append]
    have hne_even : ∀ t : ℕ, 6 * k + 2 * t ≠ i0 ∧ 6 * k + 2 * t ≠ i1 ∧ 6 * k + 2 * t ≠ i2 :=
      fun t => ⟨by dsimp [i0]; omega, by rcases hi1_eq with h | h <;> omega,
        by rcases hi2_eq with h | h <;> omega⟩
    have hmatch : ∀ d : ℕ, (d = 6 * k + 1 ∨ d = 6 * k + 3 ∨ d = 6 * k + 5) →
        (if d = i0 then 6 * nC + 6 * k
         else if d = i1 then 6 * nC + 6 * k + 2
         else if d = i2 then 6 * nC + 6 * k + 4 else c₀.successor.getD d 0) =
        (if d = i0 then 6 * nC + 6 * k
         else if d = i1 then 6 * nC + 6 * k + 2 else 6 * nC + 6 * k + 4) := fun d hd => by
      by_cases ha : d = i0; · simp [ha]
      by_cases hb : d = i1; · simp [hb]
      have hc : d = i2 := by
        have hi12 : i1 ≠ i2 := h12
        dsimp [i0] at ha h01 h02; rcases hd with rfl | rfl | rfl <;>
          rcases hi1_eq with h1 | h1 <;> rcases hi2_eq with h2 | h2 <;> omega
      simp [hc]
    have he0 := hne_even 0; have he1 := hne_even 1; have he2 := hne_even 2
    simp only [Nat.mul_zero, Nat.add_zero] at he0
    simp only [Nat.mul_one] at he1
    simp only [show 2 * 2 = 4 by decide] at he2
    simp only [Nat.add_assoc] at hmatch
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, show 2 * 2 = 4 by decide,
      Nat.add_assoc, Nat.reduceAdd, List.nil_append]
    simp only [he0.1, he0.2.1, he0.2.2, he1.1, he1.2.1, he1.2.2, he2.1, he2.2.1, he2.2.2,
      ↓reduceIte, hmatch (6 * k + 1) (Or.inl rfl), hmatch (6 * k + 3) (Or.inr (Or.inl rfl)),
      hmatch (6 * k + 5) (Or.inr (Or.inr rfl))]
    simp [i0, i1]
  cases hL : vcTriCertPrefix c₀ nC (k + 1)
  cases hR : expandDeg3ToTriangleCert (vcTriCertPrefix c₀ nC k) i0 i1 i2
  rw [hL, hR] at hsEq
  congr

theorem verifyGenusZero_vcTriPrefix {ψ : CNF ℕ} {c₀ : RotationCertificate}
    (h3 : ∀ c ∈ ψ, c.length = 3)
    (hc₀ : verifyGenusZero (SAT.incidenceGraph ψ) c₀ = true) :
    ∀ k ≤ ψ.length,
      verifyGenusZero (vcTriGraphPrefix (SAT.incidenceGraph ψ) c₀ ψ.distinctVars.length ψ.length k)
        (vcTriCertPrefix c₀ ψ.length k) = true := by
  let G₀ := SAT.incidenceGraph ψ
  let nV := ψ.distinctVars.length
  let nC := ψ.length
  have hrot₀ : verifyRotation G₀ c₀ = true := (verifyGenusZero_eq_true_iff G₀ c₀).mp hc₀ |>.1
  obtain ⟨hElen, hEget⟩ := incidenceGraph_edges_len3 h3
  have hG₀_elen : G₀.edges.length = 3 * nC := hElen
  have hc₀_len : c₀.successor.length = 6 * nC := by
    have h := length_of_verifyRotation hrot₀; rw [hG₀_elen] at h; omega
  intro k hk
  induction k with
  | zero =>
      rw [vcTriGraphPrefix_zero G₀ c₀ nV nC rfl, vcTriCertPrefix_zero c₀ nC]; exact hc₀
  | succ k ih =>
      have hkLt : k < nC := Nat.lt_of_succ_le hk
      have hgenK := ih hkLt.le
      rw [vcTriGraphPrefix_step h3 hrot₀ hkLt, vcTriCertPrefix_step h3 hrot₀ hkLt]
      set Gk := vcTriGraphPrefix G₀ c₀ nV nC k
      set ck := vcTriCertPrefix c₀ nC k
      obtain ⟨h01, h02, h12, hi1_bc, hi2_bc, h20⟩ := incidenceGraph_clause_cycle h3 hrot₀ hkLt
      have hGk_elen : Gk.edges.length = 3 * nC + 3 * k := by
        simp only [Gk, vcTriGraphPrefix, List.length_append, List.length_flatMap, List.length_map,
          List.length_cons, List.length_nil, List.length_drop, List.length_range, List.map_const',
          List.sum_replicate, smul_eq_mul, hG₀_elen]
        omega
      have hGk_decl : ∀ u ∈ Gk.incidenceVertices, u ∈ Gk.vertices :=
        endpointsDeclared_of_verifyRotation ((verifyGenusZero_eq_true_iff Gk ck).mp hgenK).1
      have hnotV : ∀ t : ℕ, nV + nC + 3 * k + t ∉ Gk.vertices := fun t ht => by
        simp only [Gk, vcTriGraphPrefix, List.mem_append, List.mem_range, List.mem_map] at ht
        rcases ht with (h | ⟨s, hs, h⟩) | ⟨s, hs, h⟩ <;> omega
      let d0 : Dart Gk := (Dart.indexEquiv Gk).symm ⟨6 * k + 1, by rw [hGk_elen]; omega⟩
      let d1 : Dart Gk := (Dart.indexEquiv Gk).symm
        ⟨c₀.successor.getD (6 * k + 1) 0, by rw [hGk_elen]; rcases hi1_bc with h | h <;> omega⟩
      let d2 : Dart Gk := (Dart.indexEquiv Gk).symm
        ⟨c₀.successor.getD (c₀.successor.getD (6 * k + 1) 0) 0,
          by rw [hGk_elen]; rcases hi2_bc with h | h <;> omega⟩
      have hi0_eq : d0.index = 6 * k + 1 :=
        congrArg Fin.val ((Dart.indexEquiv Gk).apply_symm_apply _)
      have hi1_eq : d1.index = c₀.successor.getD (6 * k + 1) 0 :=
        congrArg Fin.val ((Dart.indexEquiv Gk).apply_symm_apply _)
      have hi2_eq : d2.index = c₀.successor.getD (c₀.successor.getD (6 * k + 1) 0) 0 :=
        congrArg Fin.val ((Dart.indexEquiv Gk).apply_symm_apply _)
      have hGk_edge : ∀ r < 3, Gk.edges.getD (3 * k + r) (0, 0) =
          G₀.edges.getD (3 * k + r) (0, 0) := fun r hr => by
        have hexpL := vcSpokeList_length G₀ c₀ nV nC k
        have hGk_e : Gk.edges = (List.range k).flatMap (vcSpokeBlock G₀ c₀ nV nC) ++
            (G₀.edges.drop (3 * k) ++ (List.range k).flatMap fun j =>
              [(nV + nC + 3 * j, nV + nC + 3 * j + 1),
               (nV + nC + 3 * j + 1, nV + nC + 3 * j + 2),
               (nV + nC + 3 * j + 2, nV + nC + 3 * j)]) := by
          dsimp only [Gk, vcTriGraphPrefix, vcSpokeBlock]; exact List.append_assoc _ _ _
        rw [List.getD_eq_getElem _ _ (by rw [hGk_elen]; omega),
          List.getD_eq_getElem _ _ (by rw [hG₀_elen]; omega)]
        simp only [hGk_e]
        rw [List.getElem_append_right (by rw [hexpL]; omega),
          List.getElem_append_left (by rw [List.length_drop, hG₀_elen, hexpL]; omega),
          List.getElem_drop]
        congr 1; rw [hexpL]; omega
      have hGk_vert : ∀ d : Dart Gk,
          (d.index = 6 * k + 1 ∨ d.index = 6 * k + 3 ∨ d.index = 6 * k + 5) →
          d.vertex = nV + k := fun d hd => by
        rw [← dartIdxVertex_eq_dart_vertex]; unfold dartIdxVertex
        rcases hd with h | h | h
        · rw [h, show (6 * k + 1) / 2 = 3 * k + 0 by omega, show (6 * k + 1) % 2 = 1 by omega,
            ite_eq_right (by decide), hGk_edge 0 (by decide), hEget k hkLt 0 (by decide)]
        · rw [h, show (6 * k + 3) / 2 = 3 * k + 1 by omega, show (6 * k + 3) % 2 = 1 by omega,
            ite_eq_right (by decide), hGk_edge 1 (by decide), hEget k hkLt 1 (by decide)]
        · rw [h, show (6 * k + 5) / 2 = 3 * k + 2 by omega, show (6 * k + 5) % 2 = 1 by omega,
            ite_eq_right (by decide), hGk_edge 2 (by decide), hEget k hkLt 2 (by decide)]
      have hck_get : ∀ idx, 6 * k ≤ idx → idx < 6 * nC →
          ck.successor.getD idx 0 = c₀.successor.getD idx 0 := fun idx hge hlt => by
        have hexpL : ((List.range k).flatMap fun j =>
            let j0 := 6 * j + 1; let j1 := c₀.successor.getD j0 0; let m2 := 6 * nC + 6 * j
            [0, 1, 2].flatMap fun r' =>
              [c₀.successor.getD (6 * j + 2 * r') 0,
               if 6 * j + 2 * r' + 1 = j0 then m2
               else if 6 * j + 2 * r' + 1 = j1 then m2 + 2 else m2 + 4]).length = 6 * k := by
          simp [List.length_flatMap, List.sum_replicate, smul_eq_mul, mul_comm]
        have hlt_ck : idx < ck.successor.length := by
          simp only [ck, vcTriCertPrefix, List.length_append, List.length_flatMap, List.length_cons,
            List.length_nil, List.length_drop, List.length_range, List.map_const',
            List.sum_replicate, smul_eq_mul, hc₀_len]
          omega
        rw [List.getD_eq_getElem _ _ hlt_ck, List.getD_eq_getElem _ _ (by rw [hc₀_len]; exact hlt)]
        simp only [ck, vcTriCertPrefix, List.append_assoc]
        rw [List.getElem_append_right (by rw [hexpL]; exact hge),
          List.getElem_append_left (by rw [List.length_drop, hc₀_len, hexpL]; omega),
          List.getElem_drop]
        congr 1; rw [hexpL]; omega
      have hres := verifyGenusZero_expandDeg3ToTriangle (G := Gk) (c := ck) (v := nV + k)
        (v0 := nV + nC + 3 * k) (v1 := nV + nC + 3 * k + 1) (v2 := nV + nC + 3 * k + 2)
        (hnotV 0) (hnotV 1) (hnotV 2) (by omega) (by omega) (by omega)
        hGk_decl hgenK d0 d1 d2
        (hGk_vert d0 (Or.inl hi0_eq))
        (hGk_vert d1 (Or.inr (hi1_eq ▸ hi1_bc)))
        (hGk_vert d2 (Or.inr (hi2_eq ▸ hi2_bc)))
        (fun h => h01 (hi0_eq.symm.trans (congrArg Dart.index h |>.trans hi1_eq)))
        (fun h => h02 (hi0_eq.symm.trans (congrArg Dart.index h |>.trans hi2_eq)))
        (fun h => h12 (hi1_eq.symm.trans (congrArg Dart.index h |>.trans hi2_eq)))
        (by rw [hi0_eq, hi1_eq, hck_get (6 * k + 1) (by omega) (by omega)])
        (by rw [hi1_eq, hi2_eq, hck_get _ (by rcases hi1_bc with h | h <;> omega)
              (by rcases hi1_bc with h | h <;> omega)])
        (by rw [hi2_eq, hi0_eq, hck_get _ (by rcases hi2_bc with h | h <;> omega)
              (by rcases hi2_bc with h | h <;> omega), h20])
      rwa [hi0_eq, hi1_eq, hi2_eq] at hres

/-! ### Closed-Form Dummy Pin Attachment (`vcPinsPrefix`, `vcPinCertPrefix`) -/

/-- Dummy tag-`1` unary pins attached to variable vertices `0, …, k - 1` so every variable vertex
reaches total degree `3`. -/
@[expose] def vcPinsPrefix (G₀ : Graph) (k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun u => List.replicate (3 - vertDeg G₀ u) (u, 1)

@[simp] theorem vcPinsPrefix_zero (G₀ : Graph) : vcPinsPrefix G₀ 0 = [] := rfl

theorem vcPinsPrefix_succ (G₀ : Graph) (k : ℕ) :
    vcPinsPrefix G₀ (k + 1) = vcPinsPrefix G₀ k ++ List.replicate (3 - vertDeg G₀ k) (k, 1) := by
  simp [vcPinsPrefix, List.range_succ, List.flatMap_append]

theorem mem_vcPinsPrefix {G₀ : Graph} {k : ℕ} {p : ℕ × ℕ} :
    p ∈ vcPinsPrefix G₀ k ↔ ∃ u < k, 3 - vertDeg G₀ u ≠ 0 ∧ p = (u, 1) := by
  simp [vcPinsPrefix, List.mem_flatMap, List.mem_range, List.mem_replicate]

theorem countP_vcPinsPrefix (G₀ : Graph) (k v : ℕ) :
    (vcPinsPrefix G₀ k).countP (fun p => decide (p.1 = v)) =
      if v < k then 3 - vertDeg G₀ v else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [vcPinsPrefix_succ, List.countP_append, ih, List.countP_replicate]
      by_cases hv : v = k
      · subst hv; simp
      · have hiff : v < k + 1 ↔ v < k := by omega
        simp [Ne.symm hv, hiff]

private def vcPinStep (G₀ : Graph) (cTri : RotationCertificate) (nC u : ℕ) : List ℕ :=
  let old := cTri.successor.getD (2 * (G₀.edges.findIdx fun e => decide (e.1 = u))) 0
  let p0 := 2 * (6 * nC + (vcPinsPrefix G₀ u).length)
  match 3 - vertDeg G₀ u with
  | 0 => []
  | 1 => [old, p0 + 1]
  | _ => [old, p0 + 1, p0, p0 + 3]

/-- Closed-form rotation certificate attaching dummy pins for variable vertices `0, …, k - 1`. -/
@[expose] def vcPinCertPrefix (G₀ : Graph) (cTri : RotationCertificate) (nC k : ℕ) :
    RotationCertificate :=
  let m := 6 * nC
  let baseEdge (u : ℕ) : ℕ := G₀.edges.findIdx fun e => decide (e.1 = u)
  let need (u : ℕ) : ℕ := 3 - vertDeg G₀ u
  let start (u : ℕ) : ℕ := (vcPinsPrefix G₀ u).length
  let pref := (List.range (3 * nC)).flatMap fun eIdx =>
    let u := (G₀.edges.getD eIdx (0, 0)).1
    let d := 2 * eIdx
    let newEven :=
      if u < k ∧ eIdx = baseEdge u ∧ 0 < need u then
        2 * (m + start u + (need u - 1))
      else cTri.successor.getD d 0
    [newEven, cTri.successor.getD (d + 1) 0]
  let pinSucc := (List.range k).flatMap fun u =>
    let old := cTri.successor.getD (2 * baseEdge u) 0
    let p0 := 2 * (m + start u)
    match need u with
    | 0 => []
    | 1 => [old, p0 + 1]
    | _ => [old, p0 + 1, p0, p0 + 3]
  ⟨pref ++ cTri.successor.drop (6 * nC) ++ pinSucc⟩

private theorem flatMap_pair_getElem (f g : ℕ → ℕ) (m : ℕ) :
    ((List.range m).flatMap fun i => [f i, g i]).length = 2 * m ∧
      ∀ (j : ℕ) (hj : j < 2 * m),
        ((List.range m).flatMap fun i => [f i, g i])[j]'(by
          simp [List.length_flatMap, List.sum_replicate, smul_eq_mul]; omega) =
        if j % 2 = 0 then f (j / 2) else g (j / 2) := by
  refine ⟨by simp [List.length_flatMap, List.sum_replicate, smul_eq_mul]; omega, ?_⟩
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
      intro j hj
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hl : ((List.range m).flatMap fun i => [f i, g i]).length = 2 * m := by
        simp [List.length_flatMap, List.sum_replicate, smul_eq_mul]; omega
      by_cases hj' : j < 2 * m
      · rw [List.getElem_append_left (by omega)]; exact ih j hj'
      · rw [List.getElem_append_right (by omega)]
        have hcase : j = 2 * m ∨ j = 2 * m + 1 := by omega
        rcases hcase with rfl | rfl
        · simp [hl]
        · simp [hl, show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]

private theorem vcPinCertPrefix_zero (G₀ : Graph) (cTri : RotationCertificate) (nC : ℕ)
    (hlen : 6 * nC ≤ cTri.successor.length) :
    vcPinCertPrefix G₀ cTri nC 0 = cTri := by
  cases cTri with
  | mk s =>
      have hs : 6 * nC ≤ s.length := hlen
      simp only [vcPinCertPrefix, Nat.not_lt_zero, false_and, ↓reduceIte, List.range_zero,
        List.flatMap_nil, List.append_nil]
      congr 1
      have hpair := flatMap_pair_getElem (fun i => s.getD (2 * i) 0)
        (fun i => s.getD (2 * i + 1) 0) (3 * nC)
      apply List.ext_getElem
      · simp only [List.length_append, List.length_drop, hpair.1]; omega
      · intro i hi _
        by_cases hlt : i < 6 * nC
        · rw [List.getElem_append_left (by rw [hpair.1]; omega), hpair.2 i (by omega)]
          by_cases hev : i % 2 = 0
          · simp only [hev, ↓reduceIte, show 2 * (i / 2) = i by omega]
            exact List.getD_eq_getElem s 0 (by omega)
          · simp only [hev, ↓reduceIte, show 2 * (i / 2) + 1 = i by omega]
            exact List.getD_eq_getElem s 0 (by omega)
        · rw [List.getElem_append_right (by rw [hpair.1]; omega), List.getElem_drop]
          congr 1; omega

private theorem findIdx_edge_var {ψ : CNF ℕ} {u : ℕ} (hcnt : ∀ x, ψ.vars.count x ≤ 3)
    (hu : u < ψ.distinctVars.length) :
    let G₀ := SAT.incidenceGraph ψ
    let idx := G₀.edges.findIdx fun e => decide (e.1 = u)
    idx < G₀.edges.length ∧ (G₀.edges.getD idx (0, 0)).1 = u := by
  intro G₀ idx
  have hpos : 1 ≤ vertDeg G₀ u := (incidenceGraph_var_deg_bounds hcnt hu).1
  have hex : ∃ e ∈ G₀.edges, decide (e.1 = u) = true := by
    by_contra hnone; push Not at hnone
    have h0 : vertDeg G₀ u = 0 :=
      vertDeg_eq_zero_of_forall fun e he =>
        ⟨fun h => hnone e he (decide_eq_true h),
         by have := (SAT.incidenceGraph_bipartite he).2.1; omega⟩
    omega
  have hlt : idx < G₀.edges.length := List.findIdx_lt_length.mpr hex
  have hsat : decide (G₀.edges[idx].1 = u) = true := List.findIdx_getElem (w := hlt)
  rw [List.getD_eq_getElem _ _ hlt]
  exact ⟨hlt, of_decide_eq_true hsat⟩

/-- Attaching the first `k` variables' padding pins preserves `verifyGenusZero`. -/
theorem verifyGenusZero_vcPinPrefix {ψ : CNF ℕ} {c₀ : RotationCertificate}
    (h3 : ∀ c ∈ ψ, c.length = 3) (hcnt : ∀ x, ψ.vars.count x ≤ 3)
    (hc₀ : verifyGenusZero (SAT.incidenceGraph ψ) c₀ = true) :
    let G₀ := SAT.incidenceGraph ψ
    let nV := ψ.distinctVars.length
    let nC := ψ.length
    let GTri := vcTriGraphPrefix G₀ c₀ nV nC nC
    let cTri := vcTriCertPrefix c₀ nC nC
    let base := GTri.vertices.foldl max 0 + 1
    ∀ k ≤ nV,
      let pins := vcPinsPrefix G₀ k
      let Hk : Graph := ⟨GTri.vertices ++ (List.range pins.length).map (fun t => base + t),
        GTri.edges ++ (pins.zipIdx.map fun pk => (pk.1.1, base + pk.2))⟩
      verifyGenusZero Hk (vcPinCertPrefix G₀ cTri nC k) = true := by
  intro G₀ nV nC GTri cTri base
  have hTri_gen : verifyGenusZero GTri cTri = true := verifyGenusZero_vcTriPrefix h3 hc₀ nC le_rfl
  have hTri_rot : verifyRotation GTri cTri = true :=
    ((verifyGenusZero_eq_true_iff _ _).mp hTri_gen).1
  obtain ⟨hElen, _⟩ := incidenceGraph_edges_len3 h3
  have hG₀_elen : G₀.edges.length = 3 * nC := hElen
  have hTri_elen : GTri.edges.length = 6 * nC := by
    simp only [GTri, vcTriGraphPrefix, List.length_append, List.length_flatMap, List.length_map,
      List.length_cons, List.length_nil, List.length_drop, List.length_range, List.map_const',
      List.sum_replicate, smul_eq_mul, hG₀_elen]
    omega
  have hcTri_len : cTri.successor.length = 12 * nC := by
    have h := length_of_verifyRotation hTri_rot; rw [hTri_elen] at h; omega
  have hTri_spoke : ∀ eIdx < 3 * nC,
      (GTri.edges.getD eIdx (0, 0)).1 = (G₀.edges.getD eIdx (0, 0)).1 := fun eIdx he => by
    have hlt : eIdx < GTri.edges.length := by rw [hTri_elen]; omega
    have hGTri_e : GTri.edges = (List.range nC).flatMap (vcSpokeBlock G₀ c₀ nV nC) ++
        (G₀.edges.drop (3 * nC) ++ (List.range nC).flatMap fun j =>
          [(nV + nC + 3 * j, nV + nC + 3 * j + 1),
           (nV + nC + 3 * j + 1, nV + nC + 3 * j + 2),
           (nV + nC + 3 * j + 2, nV + nC + 3 * j)]) := by
      dsimp only [GTri, vcTriGraphPrefix, vcSpokeBlock]; exact List.append_assoc _ _ _
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [hGTri_e]
    have hexpL := vcSpokeList_length G₀ c₀ nV nC nC
    rw [List.getElem_append_left (by rw [hexpL]; exact he)]
    exact vcSpokeList_getElem_fst G₀ c₀ nV nC nC eIdx he
  have hpreL : ∀ k, ((List.range (3 * nC)).flatMap fun eIdx =>
      let u := (G₀.edges.getD eIdx (0, 0)).1; let d := 2 * eIdx
      [if u < k ∧ eIdx = (G₀.edges.findIdx fun e => decide (e.1 = u)) ∧ 0 < 3 - vertDeg G₀ u then
        2 * (6 * nC + (vcPinsPrefix G₀ u).length + (3 - vertDeg G₀ u - 1))
       else cTri.successor.getD d 0, cTri.successor.getD (d + 1) 0]).length = 6 * nC :=
    fun _ => by simp [List.length_flatMap, List.sum_replicate, smul_eq_mul]; omega
  have hmidL : (cTri.successor.drop (6 * nC)).length = 6 * nC := by simp [hcTri_len]; omega
  have hpinL : ∀ m ≤ nV, ((List.range m).flatMap (vcPinStep G₀ cTri nC)).length =
      2 * (vcPinsPrefix G₀ m).length := fun m hm => by
    induction m with
    | zero => simp [vcPinsPrefix]
    | succ m ihm =>
        have hmLt : m < nV := Nat.lt_of_succ_le hm
        simp only [vcPinsPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.length_append, List.length_replicate] at ihm ⊢
        have hb : 1 ≤ vertDeg G₀ m ∧ vertDeg G₀ m ≤ 3 := incidenceGraph_var_deg_bounds hcnt hmLt
        have hn : 3 - vertDeg G₀ m = 0 ∨ 3 - vertDeg G₀ m = 1 ∨ 3 - vertDeg G₀ m = 2 := by omega
        rcases hn with h | h | h <;> simp [vcPinStep, h, ihm hmLt.le] <;> omega
  have hcert_len : ∀ k ≤ nV, (vcPinCertPrefix G₀ cTri nC k).successor.length =
      2 * (6 * nC + (vcPinsPrefix G₀ k).length) := fun k hk => by
    change (_ ++ _ ++ (List.range k).flatMap (vcPinStep G₀ cTri nC)).length = _
    simp only [List.length_append, hpreL k, hmidL, hpinL k hk]; omega
  have hcert_get_pref : ∀ k ≤ nV, ∀ i < 6 * nC,
      (vcPinCertPrefix G₀ cTri nC k).successor.getD i 0 =
        if i % 2 = 0 ∧ (G₀.edges.getD (i / 2) (0, 0)).1 < k ∧
            i / 2 = (G₀.edges.findIdx fun e => decide (e.1 = (G₀.edges.getD (i / 2) (0, 0)).1)) ∧
            0 < 3 - vertDeg G₀ (G₀.edges.getD (i / 2) (0, 0)).1 then
          2 * (6 * nC + (vcPinsPrefix G₀ (G₀.edges.getD (i / 2) (0, 0)).1).length +
            (3 - vertDeg G₀ (G₀.edges.getD (i / 2) (0, 0)).1 - 1))
        else cTri.successor.getD i 0 := fun k hk i hi => by
    rw [List.getD_eq_getElem _ _ (by rw [hcert_len k hk]; omega)]
    simp only [vcPinCertPrefix, List.append_assoc]
    rw [List.getElem_append_left (by rw [hpreL k]; exact hi)]
    have hp := (flatMap_pair_getElem
      (fun eIdx => let u := (G₀.edges.getD eIdx (0, 0)).1
        if u < k ∧ eIdx = (G₀.edges.findIdx fun e => decide (e.1 = u)) ∧ 0 < 3 - vertDeg G₀ u then
          2 * (6 * nC + (vcPinsPrefix G₀ u).length + (3 - vertDeg G₀ u - 1))
        else cTri.successor.getD (2 * eIdx) 0)
      (fun eIdx => cTri.successor.getD (2 * eIdx + 1) 0) (3 * nC)).2 i (by omega)
    rw [hp]
    by_cases hev : i % 2 = 0
    · simp [hev, show 2 * (i / 2) = i by omega]
    · simp [hev, show 2 * (i / 2) + 1 = i by omega]
  have hcert_get_mid : ∀ k ≤ nV, ∀ i, 6 * nC ≤ i → i < 12 * nC →
      (vcPinCertPrefix G₀ cTri nC k).successor.getD i 0 = cTri.successor.getD i 0 :=
    fun k hk i hge hlt => by
      rw [List.getD_eq_getElem _ _ (by rw [hcert_len k hk]; omega),
        List.getD_eq_getElem _ _ (by rw [hcTri_len]; exact hlt)]
      simp only [vcPinCertPrefix, List.append_assoc]
      rw [List.getElem_append_right (by rw [hpreL k]; exact hge),
        List.getElem_append_left (by rw [hmidL, hpreL k]; omega), List.getElem_drop]
      congr 1; rw [hpreL k]; omega
  have hcert_succ_eq : ∀ m, (vcPinCertPrefix G₀ cTri nC m).successor =
      ((List.range (3 * nC)).flatMap fun eIdx =>
        let u := (G₀.edges.getD eIdx (0, 0)).1; let d := 2 * eIdx
        [if u < m ∧ eIdx = (G₀.edges.findIdx fun e => decide (e.1 = u)) ∧ 0 < 3 - vertDeg G₀ u then
          2 * (6 * nC + (vcPinsPrefix G₀ u).length + (3 - vertDeg G₀ u - 1))
         else cTri.successor.getD d 0, cTri.successor.getD (d + 1) 0]) ++
      (cTri.successor.drop (6 * nC) ++ (List.range m).flatMap (vcPinStep G₀ cTri nC)) :=
    fun m => by dsimp only [vcPinCertPrefix, vcPinStep]; exact List.append_assoc _ _ _
  have hcert_get_pin_old : ∀ k (hk : k < nV), ∀ i, 12 * nC ≤ i →
      i < 2 * (6 * nC + (vcPinsPrefix G₀ k).length) →
      (vcPinCertPrefix G₀ cTri nC (k + 1)).successor.getD i 0 =
        (vcPinCertPrefix G₀ cTri nC k).successor.getD i 0 := fun k hk i hge hlt => by
    have hlt1 : i < (vcPinCertPrefix G₀ cTri nC (k + 1)).successor.length := by
      rw [hcert_len (k + 1) hk]
      have : (vcPinsPrefix G₀ k).length ≤ (vcPinsPrefix G₀ (k + 1)).length := by
        simp [vcPinsPrefix, List.range_succ, List.flatMap_append]
      omega
    rw [List.getD_eq_getElem _ _ hlt1,
      List.getD_eq_getElem _ _ (by rw [hcert_len k hk.le]; exact hlt)]
    simp only [hcert_succ_eq]
    rw [List.getElem_append_right (by rw [hpreL]; omega),
      List.getElem_append_right (by rw [hmidL, hpreL]; omega),
      List.getElem_append_right (by rw [hpreL]; omega),
      List.getElem_append_right (by rw [hmidL, hpreL]; omega)]
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [List.getElem_append_left (by rw [hpreL, hmidL, hpinL k hk.le]; omega)]
    congr 1; simp only [hpreL, hmidL]
  have hcert_get_pin_new : ∀ k (hk : k < nV) (t : ℕ)
      (ht : t < (vcPinStep G₀ cTri nC k).length),
      (vcPinCertPrefix G₀ cTri nC (k + 1)).successor.getD
        (2 * (6 * nC + (vcPinsPrefix G₀ k).length) + t) 0 =
      (vcPinStep G₀ cTri nC k)[t]'ht := fun k hk t ht => by
    have hlt1 : 2 * (6 * nC + (vcPinsPrefix G₀ k).length) + t <
        (vcPinCertPrefix G₀ cTri nC (k + 1)).successor.length := by
      rw [hcert_len (k + 1) hk]
      have hb : 1 ≤ vertDeg G₀ k ∧ vertDeg G₀ k ≤ 3 := incidenceGraph_var_deg_bounds hcnt hk
      have hn : 3 - vertDeg G₀ k = 0 ∨ 3 - vertDeg G₀ k = 1 ∨ 3 - vertDeg G₀ k = 2 := by omega
      simp only [vcPinsPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.length_append, List.length_replicate] at ht ⊢
      rcases hn with h | h | h <;> simp [vcPinStep, h] at ht ⊢ <;> omega
    rw [List.getD_eq_getElem _ _ hlt1]
    simp only [hcert_succ_eq]
    rw [List.getElem_append_right (by rw [hpreL]; omega),
      List.getElem_append_right (by rw [hmidL, hpreL]; omega)]
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [List.getElem_append_right (by rw [hpreL, hmidL, hpinL k hk.le]; omega)]
    congr 1; rw [hpreL, hmidL, hpinL k hk.le]; omega
  intro k hk
  induction k with
  | zero =>
      simp only [vcPinsPrefix, List.range_zero, List.flatMap_nil, List.length_nil, List.map_nil,
        List.zipIdx_nil, List.append_nil]
      rw [vcPinCertPrefix_zero G₀ cTri nC (by omega)]; exact hTri_gen
  | succ k ih =>
      have hkLt : k < nV := Nat.lt_of_succ_le hk
      have hgenK := ih hkLt.le
      set pinsK := vcPinsPrefix G₀ k
      set Hk : Graph := ⟨GTri.vertices ++ (List.range pinsK.length).map (fun t => base + t),
        GTri.edges ++ (pinsK.zipIdx.map fun pk => (pk.1.1, base + pk.2))⟩
      set ck := vcPinCertPrefix G₀ cTri nC k
      have hHk_decl : ∀ u ∈ Hk.incidenceVertices, u ∈ Hk.vertices :=
        endpointsDeclared_of_verifyRotation ((verifyGenusZero_eq_true_iff Hk ck).mp hgenK).1
      have hHk_elen : Hk.edges.length = 6 * nC + pinsK.length := by simp [Hk, hTri_elen]
      have hck_len : ck.successor.length = 2 * Hk.edges.length := by
        rw [hHk_elen]; exact hcert_len k hkLt.le
      have hk_mem : k ∈ Hk.vertices := by
        refine List.mem_append_left _ ?_
        simp only [GTri, vcTriGraphPrefix, List.mem_append, List.mem_range]
        exact Or.inl (Or.inl hkLt)
      have hnot_base : ∀ t, pinsK.length ≤ t → base + t ∉ Hk.vertices := fun t ht hm => by
        rcases List.mem_append.mp hm with hm | hm
        · have := mem_le_foldl_max hm 0; dsimp only [base] at this; omega
        · obtain ⟨s, hs, heq⟩ := List.mem_map.mp hm; have := List.mem_range.mp hs; omega
      obtain ⟨hbe_lt, hbe_eq0⟩ := findIdx_edge_var hcnt hkLt
      set be := G₀.edges.findIdx fun e => decide (e.1 = k)
      have hbe_eq : (G₀.edges.getD be (0, 0)).1 = k := hbe_eq0
      have hbe_lt3 : be < 3 * nC := hG₀_elen ▸ hbe_lt
      have hd_lt : 2 * be < 2 * Hk.edges.length := by rw [hHk_elen]; omega
      have hd_vert : dartIdxVertex Hk (2 * be) = k := by
        unfold dartIdxVertex
        have hlt : be < GTri.edges.length := by rw [hTri_elen]; omega
        rw [Nat.mul_div_cancel_left be (by decide : 0 < 2), Nat.mul_mod_right, ite_eq_left rfl,
          List.getD_eq_getElem _ _ (by simp [Hk]; omega),
          List.getElem_append_left hlt, ← List.getD_eq_getElem _ (0, 0) hlt,
          hTri_spoke be hbe_lt3, hbe_eq]
      have hck_be : ck.successor.getD (2 * be) 0 = cTri.successor.getD (2 * be) 0 := by
        rw [hcert_get_pref k hkLt.le (2 * be) (by omega),
          Nat.mul_div_cancel_left be (by decide : 0 < 2), hbe_eq]
        simp
      have hpins_succ : vcPinsPrefix G₀ (k + 1) =
          pinsK ++ List.replicate (3 - vertDeg G₀ k) (k, 1) := by
        simp [vcPinsPrefix, pinsK, List.range_succ, List.flatMap_append]
      have hcert_ext : ∀ c' : RotationCertificate,
          c'.successor.length = (vcPinCertPrefix G₀ cTri nC (k + 1)).successor.length →
          (∀ i < c'.successor.length,
            c'.successor.getD i 0 = (vcPinCertPrefix G₀ cTri nC (k + 1)).successor.getD i 0) →
          vcPinCertPrefix G₀ cTri nC (k + 1) = c' := fun c' hlen hget => by
        cases hc1 : vcPinCertPrefix G₀ cTri nC (k + 1) with | mk s1 =>
        cases c' with | mk s2 =>
        rw [hc1] at hlen hget; congr 1
        refine List.ext_getElem hlen.symm fun i hi _ => ?_
        have h := hget i (by omega)
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi] at h; exact h.symm
      have hOld : ∀ i < 2 * Hk.edges.length, i ≠ 2 * be →
          ck.successor.getD i 0 = (vcPinCertPrefix G₀ cTri nC (k + 1)).successor.getD i 0 := by
        intro i hilt hne
        by_cases hlt6 : i < 6 * nC
        · rw [hcert_get_pref k hkLt.le i hlt6, hcert_get_pref (k + 1) hk i hlt6]
          by_cases hev : i % 2 = 0
          · by_cases hu : (G₀.edges.getD (i / 2) (0, 0)).1 = k
            · have hne_f : i / 2 ≠ G₀.edges.findIdx fun e => decide (e.1 = k) :=
                fun heq => hne (by omega)
              rw [hu]; simp only [hev, hne_f, lt_irrefl, false_and, and_false, ↓reduceIte]
            · have hiff : (G₀.edges.getD (i / 2) (0, 0)).1 < k + 1 ↔
                  (G₀.edges.getD (i / 2) (0, 0)).1 < k := by omega
              simp only [hev, hiff]
          · simp [hev]
        · by_cases hlt12 : i < 12 * nC
          · rw [hcert_get_mid k hkLt.le i (by omega) hlt12,
              hcert_get_mid (k + 1) hk i (by omega) hlt12]
          · exact (hcert_get_pin_old k hkLt i (by omega) (by rw [← hHk_elen]; exact hilt)).symm
      have hneed_cases : 3 - vertDeg G₀ k = 0 ∨ 3 - vertDeg G₀ k = 1 ∨ 3 - vertDeg G₀ k = 2 := by
        have : 1 ≤ vertDeg G₀ k ∧ vertDeg G₀ k ≤ 3 := incidenceGraph_var_deg_bounds hcnt hkLt; omega
      rcases hneed_cases with h0 | h1 | h2
      · have hGeq : (⟨GTri.vertices ++ (List.range (vcPinsPrefix G₀ (k + 1)).length).map (base + ·),
            GTri.edges ++ ((vcPinsPrefix G₀ (k + 1)).zipIdx.map fun pk => (pk.1.1, base + pk.2))⟩ :
            Graph) = Hk := by simp [hpins_succ, h0, Hk]
        have hceq : vcPinCertPrefix G₀ cTri nC (k + 1) = ck := by
          refine hcert_ext ck
            (by rw [hck_len, hcert_len (k + 1) hk, hpins_succ, h0, hHk_elen]; simp)
            fun i hi => ?_
          by_cases hbe' : i = 2 * be
          · subst hbe'; rw [hck_be, hcert_get_pref (k + 1) hk (2 * be) (by omega),
              Nat.mul_div_cancel_left be (by decide : 0 < 2), hbe_eq, h0]
            simp
          · exact hOld i (by rw [← hck_len]; exact hi) hbe'
        dsimp only; rw [hGeq, hceq]; exact hgenK
      · let H1 : Graph :=
          ⟨Hk.vertices ++ [base + pinsK.length], Hk.edges ++ [(k, base + pinsK.length)]⟩
        let c1 := certSwap (appendDisjointCert Hk.edges.length ck ⟨[0, 1]⟩) (2 * be)
          (2 * Hk.edges.length)
        have hGeq : (⟨GTri.vertices ++ (List.range (vcPinsPrefix G₀ (k + 1)).length).map (base + ·),
            GTri.edges ++ ((vcPinsPrefix G₀ (k + 1)).zipIdx.map fun pk => (pk.1.1, base + pk.2))⟩ :
            Graph) = H1 := by
          simp [hpins_succ, h1, H1, Hk, List.range_succ, List.zipIdx_append, List.append_assoc]
        have hgen1 := verifyGenusZero_attachOnePendant hHk_decl hgenK hk_mem
          (hnot_base pinsK.length le_rfl) hd_lt hd_vert
        have hc1_len : c1.successor.length = 2 * Hk.edges.length + 2 := by
          simp [c1, length_certSwap, hck_len]
        have hceq : vcPinCertPrefix G₀ cTri nC (k + 1) = c1 := by
          refine hcert_ext c1
            (by rw [hc1_len, hcert_len (k + 1) hk, hpins_succ, h1, hHk_elen]; simp; omega)
            fun i hi => ?_
          rw [getD_certSwap _ _ _ _
            (by simp [hck_len]; rw [hc1_len] at hi; omega)]
          have h0n := hcert_get_pin_new k hkLt 0 (by simp [vcPinStep, h1])
          have h1n := hcert_get_pin_new k hkLt 1 (by simp [vcPinStep, h1])
          simp only [vcPinStep, h1, Nat.add_zero, List.getElem_cons_zero,
            List.getElem_cons_succ] at h0n h1n
          by_cases hi1 : i = 2 * be
          · subst hi1; rw [ite_eq_left rfl, getD_appendDisjointCert_pendant hck_len (by omega),
              ite_eq_right (by omega), hcert_get_pref (k + 1) hk (2 * be) (by omega),
              Nat.mul_div_cancel_left be (by decide : 0 < 2), hbe_eq, h1]
            simp [hHk_elen, be, pinsK]
          · by_cases hi2 : i = 2 * Hk.edges.length
            · subst hi2; rw [ite_eq_right hi1, ite_eq_left rfl,
                getD_appendDisjointCert_pendant hck_len (by omega), ite_eq_left (by omega),
                hck_be, hHk_elen]; exact h0n.symm
            · rw [ite_eq_right hi1, ite_eq_right hi2,
                getD_appendDisjointCert_pendant hck_len (by rw [← hc1_len]; exact hi)]
              by_cases hilt : i < 2 * Hk.edges.length
              · rw [ite_eq_left hilt]; exact hOld i hilt hi1
              · have hi3 : i = 2 * Hk.edges.length + 1 := by rw [hc1_len] at hi; omega
                subst hi3; rw [ite_eq_right hilt, hHk_elen]; exact h1n.symm
        dsimp only; rw [hGeq, hceq]; exact hgen1
      · let H1 : Graph :=
          ⟨Hk.vertices ++ [base + pinsK.length], Hk.edges ++ [(k, base + pinsK.length)]⟩
        let H2 : Graph :=
          ⟨H1.vertices ++ [base + (pinsK.length + 1)], H1.edges ++ [(k, base + (pinsK.length + 1))]⟩
        let c1 := certSwap (appendDisjointCert Hk.edges.length ck ⟨[0, 1]⟩) (2 * be)
          (2 * Hk.edges.length)
        have hgen1 := verifyGenusZero_attachOnePendant hHk_decl hgenK hk_mem
          (hnot_base pinsK.length le_rfl) hd_lt hd_vert
        have hH1_decl :=
          endpointsDeclared_of_verifyRotation ((verifyGenusZero_eq_true_iff H1 c1).mp hgen1).1
        have hH1_elen : H1.edges.length = Hk.edges.length + 1 := by simp [H1]
        have hc1_len : c1.successor.length = 2 * Hk.edges.length + 2 := by
          simp [c1, length_certSwap, hck_len]
        have hc1_len' : c1.successor.length = 2 * H1.edges.length := by
          rw [hc1_len, hH1_elen]; omega
        have hnot2 : base + (pinsK.length + 1) ∉ H1.vertices := fun hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact hnot_base (pinsK.length + 1) (by omega) hm
          · simp only [List.mem_singleton] at hm; omega
        have hd_vert1 : dartIdxVertex H1 (2 * be) = k := by
          unfold dartIdxVertex at hd_vert ⊢
          rw [Nat.mul_div_cancel_left be (by decide : 0 < 2), Nat.mul_mod_right, ite_eq_left rfl]
            at hd_vert ⊢
          have hlt : be < Hk.edges.length := by rw [hHk_elen]; omega
          rw [List.getD_eq_getElem _ _ (by simp [H1]; omega), List.getElem_append_left hlt,
            ← List.getD_eq_getElem _ (0, 0) hlt]; exact hd_vert
        let c2 := certSwap (appendDisjointCert H1.edges.length c1 ⟨[0, 1]⟩) (2 * be)
          (2 * H1.edges.length)
        have hgen2 := verifyGenusZero_attachOnePendant hH1_decl hgen1
          (List.mem_append_left _ hk_mem)
          hnot2 (by rw [hH1_elen]; omega) hd_vert1
        have hGeq : (⟨GTri.vertices ++ (List.range (vcPinsPrefix G₀ (k + 1)).length).map (base + ·),
            GTri.edges ++ ((vcPinsPrefix G₀ (k + 1)).zipIdx.map fun pk => (pk.1.1, base + pk.2))⟩ :
            Graph) = H2 := by
          simp only [hpins_succ, h2, H2, H1, Hk, List.replicate_succ, List.replicate_zero,
            List.length_append, List.length_cons, List.length_nil, List.range_succ,
            List.map_append, List.zipIdx_append, List.zipIdx_cons,
            List.zipIdx_nil, List.map_cons, List.map_nil, List.append_assoc, Nat.add_assoc]
          simp
        have hc2_len : c2.successor.length = 2 * Hk.edges.length + 4 := by
          simp [c2, length_certSwap, hc1_len]
        have hApp1 : ∀ j < 2 * Hk.edges.length + 2,
            c1.successor.getD j 0 =
              if j = 2 * be then 2 * Hk.edges.length
              else if j = 2 * Hk.edges.length then cTri.successor.getD (2 * be) 0
              else if j = 2 * Hk.edges.length + 1 then 2 * Hk.edges.length + 1
              else ck.successor.getD j 0 := fun j hj => by
          rw [getD_certSwap _ _ _ _ (by simp [hck_len]; omega)]
          by_cases h1' : j = 2 * be
          · subst h1'; rw [ite_eq_left rfl, ite_eq_left rfl,
              getD_appendDisjointCert_pendant hck_len (by omega), ite_eq_right (by omega)]
          by_cases h2' : j = 2 * Hk.edges.length
          · subst h2'; rw [ite_eq_right h1', ite_eq_left rfl, ite_eq_right h1', ite_eq_left rfl,
              getD_appendDisjointCert_pendant hck_len (by omega), ite_eq_left (by omega), hck_be]
          by_cases h3' : j = 2 * Hk.edges.length + 1
          · subst h3'; rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h1', ite_eq_right h2',
              ite_eq_left rfl, getD_appendDisjointCert_pendant hck_len (by omega),
              ite_eq_right (by omega)]
          · rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h1', ite_eq_right h2',
              ite_eq_right h3', getD_appendDisjointCert_pendant hck_len hj, ite_eq_left (by omega)]
        have hceq : vcPinCertPrefix G₀ cTri nC (k + 1) = c2 := by
          refine hcert_ext c2
            (by rw [hc2_len, hcert_len (k + 1) hk, hpins_succ, h2, hHk_elen]; simp; omega)
            fun i hi => ?_
          rw [getD_certSwap _ _ _ _
            (by simp [hc1_len]; rw [hc2_len] at hi; omega)]
          have h0n := hcert_get_pin_new k hkLt 0 (by simp [vcPinStep, h2])
          have h1n := hcert_get_pin_new k hkLt 1 (by simp [vcPinStep, h2])
          have h2n := hcert_get_pin_new k hkLt 2 (by simp [vcPinStep, h2])
          have h3n := hcert_get_pin_new k hkLt 3 (by simp [vcPinStep, h2])
          simp only [vcPinStep, h2, Nat.add_zero, List.getElem_cons_zero,
            List.getElem_cons_succ] at h0n h1n h2n h3n
          by_cases hi1 : i = 2 * be
          · subst hi1; rw [ite_eq_left rfl, getD_appendDisjointCert_pendant hc1_len' (by omega),
              ite_eq_right (by omega), hH1_elen, hcert_get_pref (k + 1) hk (2 * be) (by omega),
              Nat.mul_div_cancel_left be (by decide : 0 < 2), hbe_eq, h2]
            simp [hHk_elen, be, pinsK]
          by_cases hi4 : i = 2 * Hk.edges.length + 2
          · subst hi4
            have heq4 : 2 * Hk.edges.length + 2 = 2 * H1.edges.length := by rw [hH1_elen]; omega
            rw [ite_eq_right hi1, ite_eq_left heq4,
              getD_appendDisjointCert_pendant hc1_len' (by rw [hH1_elen]; omega),
              ite_eq_left (by rw [hH1_elen]; omega), hApp1 _ (by omega), ite_eq_left rfl, hHk_elen]
            exact h2n.symm
          · have hne4 : i ≠ 2 * H1.edges.length := by rw [hH1_elen]; omega
            rw [ite_eq_right hi1, ite_eq_right hne4,
              getD_appendDisjointCert_pendant hc1_len'
                (by rw [hH1_elen]; rw [hc2_len] at hi; omega)]
            by_cases hi5 : i = 2 * Hk.edges.length + 3
            · subst hi5; rw [ite_eq_right (by rw [hH1_elen]; omega), hHk_elen]; exact h3n.symm
            · have hiLt2 : i < 2 * Hk.edges.length + 2 := by rw [hc2_len] at hi; omega
              rw [ite_eq_left (by rw [hH1_elen]; omega), hApp1 i hiLt2, ite_eq_right hi1]
              by_cases hi2 : i = 2 * Hk.edges.length
              · subst hi2; rw [ite_eq_left rfl, hHk_elen]; exact h0n.symm
              by_cases hi3 : i = 2 * Hk.edges.length + 1
              · subst hi3; rw [ite_eq_right hi2, ite_eq_left rfl, hHk_elen]; exact h1n.symm
              · rw [ite_eq_right hi2, ite_eq_right hi3]; exact hOld i (by omega) hi1
        dsimp only; rw [hGeq, hceq]; exact hgen2

end Papers.arxiv_1001_0464
