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

public import Papers.arxiv_1001_0464.PlanarSurgery

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateLookup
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

/-!
# Planar Degree-3 Vertex-to-Triangle Expansion

Proves soundness of `expandDeg3ToTriangleGraph` / `expandDeg3ToTriangleCert` under
`RotationCertificate.verifyGenusZero` via `Lifting.numericalGenusZero_of_faceEven_lifts`, valid
even on planar multigraphs with self-loops and parallel edges.

Used both for the planar `#VertexCover` clause-triangle reduction (`Interpolation.lean`) and for
Fisher's planar triangle reduction in the FKT polynomial-time algorithm (`FKT.lean`).
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM

/-! ### Planar Degree-3 Vertex-to-Triangle Expansion -/

/-- Replace vertex `v` at its 3 incident darts `(d0, d1, d2)` (given by their dart indices
`i0, i1, i2`, where edge index is `idx / 2` and side is `idx % 2 = 1`) by fresh vertices
`v0, v1, v2`, and append the triangle edges `(v0, v1), (v1, v2), (v2, v0)`. -/
@[expose] def expandDeg3ToTriangleGraph (G : Graph) (v i0 i1 i2 v0 v1 v2 : ℕ) : Graph :=
  let repEnd (idx old : ℕ) : ℕ :=
    if idx = i0 then v0 else if idx = i1 then v1 else if idx = i2 then v2 else old
  let es' := G.edges.zipIdx.map fun q =>
    (repEnd (2 * q.2) q.1.1, repEnd (2 * q.2 + 1) q.1.2)
  ⟨G.vertices.filter (fun u => decide (u ≠ v)) ++ [v0, v1, v2],
    es' ++ [(v0, v1), (v1, v2), (v2, v0)]⟩

@[simp] theorem expandDeg3ToTriangleGraph_vertices (G : Graph) (v i0 i1 i2 v0 v1 v2 : ℕ) :
    (expandDeg3ToTriangleGraph G v i0 i1 i2 v0 v1 v2).vertices =
      G.vertices.filter (fun u => decide (u ≠ v)) ++ [v0, v1, v2] := rfl

theorem expandDeg3ToTriangleGraph_edges (G : Graph) (v i0 i1 i2 v0 v1 v2 : ℕ) :
    (expandDeg3ToTriangleGraph G v i0 i1 i2 v0 v1 v2).edges =
      (G.edges.zipIdx.map fun q =>
        ((if 2 * q.2 = i0 then v0 else if 2 * q.2 = i1 then v1
          else if 2 * q.2 = i2 then v2 else q.1.1),
         (if 2 * q.2 + 1 = i0 then v0 else if 2 * q.2 + 1 = i1 then v1
          else if 2 * q.2 + 1 = i2 then v2 else q.1.2))) ++
        [(v0, v1), (v1, v2), (v2, v0)] := rfl

/-- Rotation certificate update for `expandDeg3ToTriangleGraph` when `i0 → i1 → i2 → i0` is the
cyclic rotation order at vertex `v`. The expanded vertex rotations are:
- `v0`: `i0 → 2m → (2m + 5) → i0`
- `v1`: `i1 → (2m + 2) → (2m + 1) → i1`
- `v2`: `i2 → (2m + 4) → (2m + 3) → i2`,
creating the inner triangle face `(2m) → (2m + 2) → (2m + 4) → (2m)` while splicing the reverse
triangle edges cleanly into the three original corners at `v`. -/
@[expose] def expandDeg3ToTriangleCert (c : RotationCertificate) (i0 i1 i2 : ℕ) :
    RotationCertificate :=
  let m2 := c.successor.length
  let pref := c.successor.zipIdx.map fun q =>
    if q.2 = i0 then m2
    else if q.2 = i1 then m2 + 2
    else if q.2 = i2 then m2 + 4
    else q.1
  ⟨pref ++ [m2 + 5, i1, m2 + 1, i2, m2 + 3, i0]⟩

theorem expandDeg3ToTriangleCert_successor (c : RotationCertificate) (i0 i1 i2 : ℕ) :
    (expandDeg3ToTriangleCert c i0 i1 i2).successor =
      (c.successor.zipIdx.map fun q =>
        if q.2 = i0 then c.successor.length
        else if q.2 = i1 then c.successor.length + 2
        else if q.2 = i2 then c.successor.length + 4
        else q.1) ++
        [c.successor.length + 5, i1, c.successor.length + 1, i2, c.successor.length + 3, i0] := rfl

private theorem ite_add_zero_bool (p : Prop) [Decidable p] (a b : Bool) :
    (if p then a + b else (0 : Bool)) = (if p then a else 0) + (if p then b else 0) := by
  split_ifs <;> rfl

private abbrev triCyc3 : Equiv.Perm (Fin 3) :=
  Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2

private theorem triCyc3_apply (j : Fin 3) :
    triCyc3 j = match j with | 0 => 1 | 1 => 2 | 2 => 0 := by
  fin_cases j <;> decide

private abbrev triRot : Equiv.Perm (Fin 3 × Fin 3) :=
  (Equiv.refl (Fin 3)).prodCongr triCyc3

private theorem triRot_sameCycle_iff (x y : Fin 3 × Fin 3) :
    triRot.SameCycle x y ↔ x.1 = y.1 := by
  rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
  dsimp only
  constructor
  · rintro ⟨k, hk⟩
    have hfst : ∀ (z : ℤ) (p : Fin 3 × Fin 3), ((triRot ^ z) p).1 = p.1 := fun z => by
      induction z using Int.induction_on with
      | zero => intro p; rfl
      | succ n ih =>
          intro p
          rw [zpow_add, Equiv.Perm.mul_apply, zpow_one, ih]
          rfl
      | pred n ih =>
          intro p
          rw [zpow_sub, Equiv.Perm.mul_apply, zpow_one, ih]
          rfl
    exact (hfst k (a1, b1)).symm.trans (congrArg Prod.fst hk)
  · rintro rfl
    have hstep : ∀ x : Fin 3, triRot (a1, x) = (a1, triCyc3 x) := fun _ => rfl
    have hstep2 : ∀ x : Fin 3, (triRot ^ (2 : ℤ)) (a1, x) = (a1, triCyc3 (triCyc3 x)) := fun x => by
      change (triRot * triRot) (a1, x) = _
      rfl
    rcases (by fin_cases b1 <;> simp : b1 = 0 ∨ b1 = 1 ∨ b1 = 2) with rfl | rfl | rfl <;>
      rcases (by fin_cases b2 <;> simp : b2 = 0 ∨ b2 = 1 ∨ b2 = 2) with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by rw [zpow_one, hstep, triCyc3_apply]⟩
    · exact ⟨2, by rw [hstep2, triCyc3_apply, triCyc3_apply]⟩
    · exact ⟨2, by rw [hstep2, triCyc3_apply, triCyc3_apply]⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, by rw [zpow_one, hstep, triCyc3_apply]⟩
    · exact ⟨1, by rw [zpow_one, hstep, triCyc3_apply]⟩
    · exact ⟨2, by rw [hstep2, triCyc3_apply, triCyc3_apply]⟩
    · exact ⟨0, rfl⟩

/-! ### Factored Helpers for `verifyGenusZero_expandDeg3ToTriangle` -/

private structure ExpandDeg3Ctx (G : Graph) (r : RotationSystem G) (v v0 v1 v2 : ℕ)
    (d0 d1 d2 : Dart G) where
  hv0 : v0 ∉ G.vertices
  hv1 : v1 ∉ G.vertices
  hv2 : v2 ∉ G.vertices
  h01 : v0 ≠ v1
  h02 : v0 ≠ v2
  h12 : v1 ≠ v2
  hG : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices
  hd0 : d0.vertex = v
  hd1 : d1.vertex = v
  hd2 : d2.vertex = v
  hd01 : d0 ≠ d1
  hd02 : d0 ≠ d2
  hd12 : d1 ≠ d2
  hr0 : r.rotate d0 = d1
  hr1 : r.rotate d1 = d2
  hr2 : r.rotate d2 = d0

private theorem ExpandDeg3Ctx.hv_darts {G : Graph} {r : RotationSystem G} {v v0 v1 v2 : ℕ}
    {d0 d1 d2 : Dart G} (ctx : ExpandDeg3Ctx G r v v0 v1 v2 d0 d1 d2)
    (d : Dart G) (hd : d.vertex = v) : d = d0 ∨ d = d1 ∨ d = d2 := by
  have hsc : r.rotate.SameCycle d0 d := (r.sameCycle_iff d0 d).mpr (ctx.hd0.trans hd.symm)
  obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow]
  have hmod : ∀ k, r.rotate^[k] d0 = d0 ∨ r.rotate^[k] d0 = d1 ∨ r.rotate^[k] d0 = d2 := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h | h <;> rw [h]
        · exact Or.inr (Or.inl ctx.hr0)
        · exact Or.inr (Or.inr ctx.hr1)
        · exact Or.inl ctx.hr2
  exact hmod n

private abbrev triG' (G : Graph) (v v0 v1 v2 : ℕ) (d0 d1 d2 : Dart G) : Graph :=
  expandDeg3ToTriangleGraph G v d0.index d1.index d2.index v0 v1 v2

private theorem triG'_edges_len (G : Graph) (v v0 v1 v2 : ℕ) (d0 d1 d2 : Dart G) :
    (triG' G v v0 v1 v2 d0 d1 d2).edges.length = G.edges.length + 3 := by
  simp [triG', expandDeg3ToTriangleGraph]

private abbrev triDOld {G : Graph} {v v0 v1 v2 : ℕ} {d0 d1 d2 : Dart G} (d : Dart G) :
    Dart (triG' G v v0 v1 v2 d0 d1 d2) :=
  (⟨d.1.val, by rw [triG'_edges_len]; omega⟩, d.2)

private abbrev triDart {G : Graph} {v v0 v1 v2 : ℕ} {d0 d1 d2 : Dart G} (k : ℕ) (hk : k < 3)
    (b : Bool) : Dart (triG' G v v0 v1 v2 d0 d1 d2) :=
  (⟨G.edges.length + k, by rw [triG'_edges_len]; omega⟩, b)

private theorem triDOld_vertex {G : Graph} {v v0 v1 v2 : ℕ} {d0 d1 d2 : Dart G} (d : Dart G) :
    (triDOld (v := v) (v0 := v0) (v1 := v1) (v2 := v2) (d0 := d0) (d1 := d1) (d2 := d2) d).vertex =
      if d = d0 then v0 else if d = d1 then v1 else if d = d2 then v2 else d.vertex := by
  rcases d with ⟨⟨i, hi⟩, b⟩
  change (if b then ((triG' G v v0 v1 v2 d0 d1 d2).edges.getD i (0, 0)).2
    else ((triG' G v v0 v1 v2 d0 d1 d2).edges.getD i (0, 0)).1) = _
  rw [List.getD_eq_getElem _ _ (by rw [triG'_edges_len]; omega)]
  simp only [triG', expandDeg3ToTriangleGraph]
  rw [List.getElem_append_left (by simp only [List.length_map, List.length_zipIdx]; exact hi),
    List.getElem_map, List.getElem_zipIdx]
  simp only [Nat.zero_add]
  have hIdxEq : ∀ d' : Dart G, (Dart.index (G := G) (⟨i, hi⟩, b) = d'.index) ↔
      ((⟨i, hi⟩, b) : Dart G) = d' := fun d' =>
    ⟨fun h => (Dart.indexEquiv G).injective (Fin.ext h), congrArg Dart.index⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hidx : 2 * i = Dart.index (G := G) (⟨i, hi⟩, false) := by simp [Dart.index]
    rw [hidx]
    simp only [hIdxEq d0, hIdxEq d1, hIdxEq d2]
    split_ifs <;> try rfl
    change G.edges[i].1 = (G.edges.getD i (0, 0)).1
    rw [List.getD_eq_getElem _ _ hi]
  · simp only [↓reduceIte]
    have hidx : 2 * i + 1 = Dart.index (G := G) (⟨i, hi⟩, true) := by simp [Dart.index]
    rw [hidx]
    simp only [hIdxEq d0, hIdxEq d1, hIdxEq d2]
    split_ifs <;> try rfl
    change G.edges[i].2 = (G.edges.getD i (0, 0)).2
    rw [List.getD_eq_getElem _ _ hi]

private theorem triDart_vertex {G : Graph} {v v0 v1 v2 : ℕ} {d0 d1 d2 : Dart G} :
    (triDart (G := G) (v := v) (v0 := v0) (v1 := v1) (v2 := v2) (d0 := d0) (d1 := d1) (d2 := d2)
      0 (by decide) false).vertex = v0 ∧
    (triDart (G := G) (v := v) (v0 := v0) (v1 := v1) (v2 := v2) (d0 := d0) (d1 := d1) (d2 := d2)
      0 (by decide) true).vertex = v1 ∧
    (triDart (G := G) (v := v) (v0 := v0) (v1 := v1) (v2 := v2) (d0 := d0) (d1 := d1) (d2 := d2)
      1 (by decide) false).vertex = v1 ∧
    (triDart (G := G) (v := v) (v0 := v0) (v1 := v1) (v2 := v2) (d0 := d0) (d1 := d1) (d2 := d2)
      1 (by decide) true).vertex = v2 ∧
    (triDart (G := G) (v := v) (v0 := v0) (v1 := v1) (v2 := v2) (d0 := d0) (d1 := d1) (d2 := d2)
      2 (by decide) false).vertex = v2 ∧
    (triDart (G := G) (v := v) (v0 := v0) (v1 := v1) (v2 := v2) (d0 := d0) (d1 := d1) (d2 := d2)
      2 (by decide) true).vertex = v0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((triG' G v v0 v1 v2 d0 d1 d2).edges.getD G.edges.length (0, 0)).1 = v0
    rw [List.getD_eq_getElem _ _ (by rw [triG'_edges_len]; omega)]
    simp [triG', expandDeg3ToTriangleGraph]
  · change ((triG' G v v0 v1 v2 d0 d1 d2).edges.getD G.edges.length (0, 0)).2 = v1
    rw [List.getD_eq_getElem _ _ (by rw [triG'_edges_len]; omega)]
    simp [triG', expandDeg3ToTriangleGraph]
  · change ((triG' G v v0 v1 v2 d0 d1 d2).edges.getD (G.edges.length + 1) (0, 0)).1 = v1
    rw [List.getD_eq_getElem _ _ (by rw [triG'_edges_len]; omega)]
    simp [triG', expandDeg3ToTriangleGraph]
  · change ((triG' G v v0 v1 v2 d0 d1 d2).edges.getD (G.edges.length + 1) (0, 0)).2 = v2
    rw [List.getD_eq_getElem _ _ (by rw [triG'_edges_len]; omega)]
    simp [triG', expandDeg3ToTriangleGraph]
  · change ((triG' G v v0 v1 v2 d0 d1 d2).edges.getD (G.edges.length + 2) (0, 0)).1 = v2
    rw [List.getD_eq_getElem _ _ (by rw [triG'_edges_len]; omega)]
    simp [triG', expandDeg3ToTriangleGraph]
  · change ((triG' G v v0 v1 v2 d0 d1 d2).edges.getD (G.edges.length + 2) (0, 0)).2 = v0
    rw [List.getD_eq_getElem _ _ (by rw [triG'_edges_len]; omega)]
    simp [triG', expandDeg3ToTriangleGraph]

private theorem triG'_decl {G : Graph} {r : RotationSystem G} {v v0 v1 v2 : ℕ} {d0 d1 d2 : Dart G}
    (ctx : ExpandDeg3Ctx G r v v0 v1 v2 d0 d1 d2) :
    ∀ u ∈ (triG' G v v0 v1 v2 d0 d1 d2).incidenceVertices,
      u ∈ (triG' G v v0 v1 v2 d0 d1 d2).vertices := by
  let G' := triG' G v v0 v1 v2 d0 d1 d2
  have hm' := triG'_edges_len G v v0 v1 v2 d0 d1 d2
  obtain ⟨hv0F, hv0T, hv1F, hv1T, hv2F, hv2T⟩ :=
    triDart_vertex (G := G) (v := v) (v0 := v0) (v1 := v1) (v2 := v2)
      (d0 := d0) (d1 := d1) (d2 := d2)
  intro u hu
  obtain ⟨ed, hed, hue⟩ := List.mem_flatMap.mp hu
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hed
  have hb : ∃ b : Bool, Dart.vertex (G := G') (⟨idx, hidx⟩, b) = u := by
    rcases List.mem_cons.mp hue with rfl | hue
    · refine ⟨false, ?_⟩
      change (G'.edges.getD idx (0, 0)).1 = G'.edges[idx].1
      rw [List.getD_eq_getElem _ _ hidx]
    · obtain rfl : u = G'.edges[idx].2 := by simpa using hue
      refine ⟨true, ?_⟩
      change (G'.edges.getD idx (0, 0)).2 = G'.edges[idx].2
      rw [List.getD_eq_getElem _ _ hidx]
  obtain ⟨b, rfl⟩ := hb
  by_cases hlt : idx < G.edges.length
  · have h := triDOld_vertex (v := v) (v0 := v0) (v1 := v1) (v2 := v2) (d0 := d0) (d1 := d1)
      (d2 := d2) (⟨idx, hlt⟩, b)
    change (triDOld (v := v) (v0 := v0) (v1 := v1) (v2 := v2) (d0 := d0) (d1 := d1) (d2 := d2)
      (⟨idx, hlt⟩, b)).vertex ∈ G'.vertices
    rw [h]
    simp only [G', expandDeg3ToTriangleGraph, List.mem_append, List.mem_filter,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    split_ifs with h0 h1 h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · refine Or.inl ⟨RotationSystem.vertex_mem ctx.hG _, ?_⟩
      intro hv_eq
      rcases ctx.hv_darts _ hv_eq with h' | h' | h'
      · exact h0 h'
      · exact h1 h'
      · exact h2 h'
  · have hlt3 : idx < G.edges.length + 3 := by rw [← hm']; exact hidx
    simp only [G', expandDeg3ToTriangleGraph, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    by_cases h0 : idx = G.edges.length
    · subst h0; cases b
      · exact Or.inr (Or.inl hv0F)
      · exact Or.inr (Or.inr (Or.inl hv0T))
    · by_cases h1 : idx = G.edges.length + 1
      · subst h1; cases b
        · exact Or.inr (Or.inr (Or.inl hv1F))
        · exact Or.inr (Or.inr (Or.inr hv1T))
      · have h2 : idx = G.edges.length + 2 := by omega
        subst h2; cases b
        · exact Or.inr (Or.inr (Or.inr hv2F))
        · exact Or.inr (Or.inl hv2T)

private def triSplitEquiv {G : Graph} {r : RotationSystem G} {v v0 v1 v2 : ℕ} {d0 d1 d2 : Dart G}
    (ctx : ExpandDeg3Ctx G r v v0 v1 v2 d0 d1 d2) :
    {d : Dart G // d.vertex ≠ v} ⊕ (Fin 3 × Fin 3) ≃ Dart (triG' G v v0 v1 v2 d0 d1 d2) :=
  let m := G.edges.length
  { toFun := fun x => match x with
      | .inl d => triDOld d.1
      | .inr (0, 0) => triDOld d0
      | .inr (0, 1) => triDart 0 (by decide) false
      | .inr (0, 2) => triDart 2 (by decide) true
      | .inr (1, 0) => triDOld d1
      | .inr (1, 1) => triDart 1 (by decide) false
      | .inr (1, 2) => triDart 0 (by decide) true
      | .inr (2, 0) => triDOld d2
      | .inr (2, 1) => triDart 2 (by decide) false
      | .inr (2, 2) => triDart 1 (by decide) true
    invFun := fun d =>
      if h : d.1.val < m then
        let g : Dart G := (⟨d.1.val, h⟩, d.2)
        if h0 : g = d0 then .inr (0, 0)
        else if h1 : g = d1 then .inr (1, 0)
        else if h2 : g = d2 then .inr (2, 0)
        else .inl ⟨g, fun hv => by
          rcases ctx.hv_darts g hv with h' | h' | h'
          · exact h0 h'
          · exact h1 h'
          · exact h2 h'⟩
      else if d.1.val = m then
        if d.2 then .inr (1, 2) else .inr (0, 1)
      else if d.1.val = m + 1 then
        if d.2 then .inr (2, 2) else .inr (1, 1)
      else
        if d.2 then .inr (0, 2) else .inr (2, 1)
    left_inv := fun x => by
      rcases x with ⟨g, hgv⟩ | ⟨a, b⟩
      · have h0 : g ≠ d0 := fun h => hgv (h ▸ ctx.hd0)
        have h1 : g ≠ d1 := fun h => hgv (h ▸ ctx.hd1)
        have h2 : g ≠ d2 := fun h => hgv (h ▸ ctx.hd2)
        simp [g.1.isLt, h0, h1, h2, m]
      · rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
          rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
          simp [d0.1.isLt, d1.1.isLt, d2.1.isLt,
            ctx.hd01.symm, ctx.hd02.symm, ctx.hd12.symm, m]
    right_inv := fun d => by
      rcases d with ⟨⟨i, hi⟩, b⟩
      by_cases hlt : i < m
      · simp only [hlt, ↓reduceDIte]
        by_cases h0 : ((⟨i, hlt⟩, b) : Dart G) = d0
        · simp only [h0, ↓reduceDIte]
          have hi' : i = d0.1.val := congrArg (fun x : Dart G => x.1.val) h0
          have hb' : b = d0.2 := congrArg Prod.snd h0
          subst hi'; subst hb'; rfl
        · simp only [h0, ↓reduceDIte]
          by_cases h1 : ((⟨i, hlt⟩, b) : Dart G) = d1
          · simp only [h1, ↓reduceDIte]
            have hi' : i = d1.1.val := congrArg (fun x : Dart G => x.1.val) h1
            have hb' : b = d1.2 := congrArg Prod.snd h1
            subst hi'; subst hb'; rfl
          · simp only [h1, ↓reduceDIte]
            by_cases h2 : ((⟨i, hlt⟩, b) : Dart G) = d2
            · simp only [h2, ↓reduceDIte]
              have hi' : i = d2.1.val := congrArg (fun x : Dart G => x.1.val) h2
              have hb' : b = d2.2 := congrArg Prod.snd h2
              subst hi'; subst hb'; rfl
            · simp only [h2, ↓reduceDIte]
      · have hlt3 : i < m + 3 := by rw [← triG'_edges_len G v v0 v1 v2 d0 d1 d2]; exact hi
        by_cases h0 : i = m
        · subst h0; cases b <;> simp [m]
        · by_cases h1 : i = m + 1
          · subst h1; cases b <;> simp [m]
          · have h2 : i = m + 2 := by omega
            subst h2; cases b <;> simp [m] }

private def triRotSystem {G : Graph} {r : RotationSystem G} {v v0 v1 v2 : ℕ} {d0 d1 d2 : Dart G}
    (ctx : ExpandDeg3Ctx G r v v0 v1 v2 d0 d1 d2) :
    RotationSystem (triG' G v v0 v1 v2 d0 d1 d2) :=
  let splitE := triSplitEquiv ctx
  let rotRest : Equiv.Perm {d : Dart G // d.vertex ≠ v} :=
    Equiv.Perm.subtypePerm r.rotate (fun d => by rw [r.vertex_rotate])
  let rotSum : Equiv.Perm ({d : Dart G // d.vertex ≠ v} ⊕ (Fin 3 × Fin 3)) :=
    Equiv.sumCongr rotRest triRot
  { rotate := splitE.permCongr rotSum
    sameCycle_iff := by
      obtain ⟨hv0F, hv0T, hv1F, hv1T, hv2F, hv2T⟩ :=
        triDart_vertex (G := G) (v := v) (v0 := v0) (v1 := v1) (v2 := v2) (d0 := d0) (d1 := d1)
          (d2 := d2)
      have hsplit_vert_inl : ∀ g : {d : Dart G // d.vertex ≠ v},
          (splitE (.inl g)).vertex = g.1.vertex := fun ⟨g, hgv⟩ => by
        change (triDOld g).vertex = g.vertex
        rw [triDOld_vertex]
        have h0 : g ≠ d0 := fun h => hgv (h ▸ ctx.hd0)
        have h1 : g ≠ d1 := fun h => hgv (h ▸ ctx.hd1)
        have h2 : g ≠ d2 := fun h => hgv (h ▸ ctx.hd2)
        simp [h0, h1, h2]
      have hsplit_vert_inr : ∀ ab : Fin 3 × Fin 3,
          (splitE (.inr ab)).vertex = match ab.1 with | 0 => v0 | 1 => v1 | 2 => v2 := by
        rintro ⟨a, b⟩
        rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
          rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
          simp [splitE, triSplitEquiv, triDOld_vertex, hv0F, hv0T, hv1F, hv1T, hv2F, hv2T,
            ctx.hd01.symm, ctx.hd02.symm, ctx.hd12.symm]
      intro x y
      obtain ⟨a, rfl⟩ := splitE.surjective x
      obtain ⟨b, rfl⟩ := splitE.surjective y
      rw [Equiv.Perm.sameCycle_equiv_iff splitE rotSum (splitE.permCongr rotSum)
        (fun _ => by simp)]
      cases a with
      | inl ga =>
          cases b with
          | inl gb =>
              simp only [rotSum, Equiv.Perm.sameCycle_sumCongr_iff, hsplit_vert_inl]
              constructor
              · rintro ⟨k, hk⟩
                have hk' : (r.rotate ^ k) ga.1 = gb.1 := by
                  have h1 := congrArg Subtype.val hk
                  simpa [rotRest] using h1
                exact (r.sameCycle_iff ga.1 gb.1).mp ⟨k, hk'⟩
              · intro hveq
                obtain ⟨k, hk⟩ := (r.sameCycle_iff ga.1 gb.1).mpr hveq
                refine ⟨k, Subtype.ext ?_⟩
                simpa [rotRest] using hk
          | inr jb =>
              simp only [rotSum, Equiv.Perm.sameCycle_sumCongr_iff, hsplit_vert_inl,
                hsplit_vert_inr, false_iff]
              rcases jb with ⟨a, _⟩
              rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
              · exact fun h =>
                  ctx.hv0 (by dsimp only at h; exact h ▸ RotationSystem.vertex_mem ctx.hG ga.1)
              · exact fun h =>
                  ctx.hv1 (by dsimp only at h; exact h ▸ RotationSystem.vertex_mem ctx.hG ga.1)
              · exact fun h =>
                  ctx.hv2 (by dsimp only at h; exact h ▸ RotationSystem.vertex_mem ctx.hG ga.1)
      | inr ja =>
          cases b with
          | inl gb =>
              simp only [rotSum, Equiv.Perm.sameCycle_sumCongr_iff, hsplit_vert_inl,
                hsplit_vert_inr, false_iff]
              rcases ja with ⟨a, _⟩
              rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
              · exact fun h =>
                  ctx.hv0 (by dsimp only at h; exact h.symm ▸ RotationSystem.vertex_mem ctx.hG gb.1)
              · exact fun h =>
                  ctx.hv1 (by dsimp only at h; exact h.symm ▸ RotationSystem.vertex_mem ctx.hG gb.1)
              · exact fun h =>
                  ctx.hv2 (by dsimp only at h; exact h.symm ▸ RotationSystem.vertex_mem ctx.hG gb.1)
          | inr jb =>
              simp only [rotSum, Equiv.Perm.sameCycle_sumCongr_iff, triRot_sameCycle_iff,
                hsplit_vert_inr]
              rcases ja with ⟨a1, _⟩; rcases jb with ⟨a2, _⟩
              rcases (by fin_cases a1 <;> simp : a1 = 0 ∨ a1 = 1 ∨ a1 = 2) with rfl | rfl | rfl <;>
                rcases (by fin_cases a2 <;> simp : a2 = 0 ∨ a2 = 1 ∨ a2 = 2) with
                  rfl | rfl | rfl <;>
                simp [ctx.h01, ctx.h01.symm, ctx.h02, ctx.h02.symm, ctx.h12, ctx.h12.symm] }

private theorem triRotSystem_rotate_inl {G : Graph} {r : RotationSystem G} {v v0 v1 v2 : ℕ}
    {d0 d1 d2 : Dart G} (ctx : ExpandDeg3Ctx G r v v0 v1 v2 d0 d1 d2)
    (g : {d : Dart G // d.vertex ≠ v}) :
    (triRotSystem ctx).rotate (triSplitEquiv ctx (.inl g)) =
      triSplitEquiv ctx (.inl ⟨r.rotate g.1, by rw [r.vertex_rotate]; exact g.2⟩) := by
  change (triSplitEquiv ctx).permCongr _ (triSplitEquiv ctx (.inl g)) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem triRotSystem_rotate_inr {G : Graph} {r : RotationSystem G} {v v0 v1 v2 : ℕ}
    {d0 d1 d2 : Dart G} (ctx : ExpandDeg3Ctx G r v v0 v1 v2 d0 d1 d2) (a b : Fin 3) :
    (triRotSystem ctx).rotate (triSplitEquiv ctx (.inr (a, b))) =
      triSplitEquiv ctx (.inr (a, triCyc3 b)) := by
  change (triSplitEquiv ctx).permCongr _ (triSplitEquiv ctx (.inr (a, b))) = _
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem triRotSystem_ofRotation {G : Graph} {c : RotationCertificate}
    (hrot : verifyRotation G c = true) {v v0 v1 v2 : ℕ} {d0 d1 d2 : Dart G}
    (ctx : ExpandDeg3Ctx G (decode G c hrot) v v0 v1 v2 d0 d1 d2) :
    ofRotation (triRotSystem ctx) = expandDeg3ToTriangleCert c d0.index d1.index d2.index := by
  let r := decode G c hrot
  let r' := triRotSystem ctx
  let splitE := triSplitEquiv ctx
  let m := G.edges.length
  have hclen : c.successor.length = 2 * m := length_of_verifyRotation hrot
  have hm' := triG'_edges_len G v v0 v1 v2 d0 d1 d2
  have hi01 : d0.index ≠ d1.index := fun h => ctx.hd01 ((Dart.indexEquiv G).injective (Fin.ext h))
  have hi02 : d0.index ≠ d2.index := fun h => ctx.hd02 ((Dart.indexEquiv G).injective (Fin.ext h))
  have hi12 : d1.index ≠ d2.index := fun h => ctx.hd12 ((Dart.indexEquiv G).injective (Fin.ext h))
  rw [ofRotation_eq_iff]
  refine ⟨by simp [expandDeg3ToTriangleCert, hclen, hm']; omega, fun d => ?_⟩
  obtain ⟨x, rfl⟩ := splitE.surjective d
  cases x with
  | inl g =>
      have hidx : (splitE (.inl g)).index = g.1.index := by simp [splitE, triSplitEquiv, Dart.index]
      have hlt : g.1.index < 2 * m := dart_index_lt g.1
      have hne0 : g.1.index ≠ d0.index := fun hi =>
        g.2 (((Dart.indexEquiv G).injective (Fin.ext hi)) ▸ ctx.hd0)
      have hne1 : g.1.index ≠ d1.index := fun hi =>
        g.2 (((Dart.indexEquiv G).injective (Fin.ext hi)) ▸ ctx.hd1)
      have hne2 : g.1.index ≠ d2.index := fun hi =>
        g.2 (((Dart.indexEquiv G).injective (Fin.ext hi)) ▸ ctx.hd2)
      rw [hidx, triRotSystem_rotate_inl ctx g]
      unfold expandDeg3ToTriangleCert; dsimp only
      rw [List.getD_eq_getElem _ _ (by simp [hclen]; omega),
        List.getElem_append_left (by simp [hclen]; omega), List.getElem_map, List.getElem_zipIdx]
      simp only [Nat.zero_add, hne0, hne1, hne2, ↓reduceIte]
      rw [← List.getD_eq_getElem _ 0 (by rw [hclen]; exact hlt), ← index_decode_rotate hrot g.1]
      rfl
  | inr ab =>
      rcases ab with ⟨a, b⟩
      rcases (by fin_cases a <;> simp : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
        rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
      · have hidx : (splitE (.inr (0, 0))).index = d0.index := by
          simp [splitE, triSplitEquiv, Dart.index]
        have hlt : d0.index < 2 * m := dart_index_lt d0
        rw [hidx, triRotSystem_rotate_inr ctx 0 0, triCyc3_apply]
        unfold expandDeg3ToTriangleCert; dsimp only
        rw [List.getD_eq_getElem _ _ (by simp [hclen]; omega),
          List.getElem_append_left (by simp [hclen]; omega), List.getElem_map, List.getElem_zipIdx]
        simp only [hclen, triSplitEquiv, triDart, Dart.index, m, Equiv.coe_fn_mk,
          Nat.zero_add, ↓reduceIte, Bool.toNat_false, Nat.add_zero]
      · have hidx : (splitE (.inr (0, 1))).index = 2 * m := by
          simp [splitE, triSplitEquiv, Dart.index, m]
        rw [hidx, triRotSystem_rotate_inr ctx 0 1, triCyc3_apply]
        unfold expandDeg3ToTriangleCert; dsimp only
        rw [List.getD_eq_getElem _ _ (by simp [hclen]),
          List.getElem_append_right (by simp [hclen])]
        simp only [List.length_map, List.length_zipIdx, hclen, Nat.sub_self, List.getElem_cons_zero]
        simp only [triSplitEquiv, triDart, Dart.index, m, Equiv.coe_fn_mk, Bool.toNat_true]
        omega
      · have hidx : (splitE (.inr (0, 2))).index = 2 * m + 5 := by
          simp [splitE, triSplitEquiv, Dart.index, m]; omega
        rw [hidx, triRotSystem_rotate_inr ctx 0 2, triCyc3_apply]
        unfold expandDeg3ToTriangleCert; dsimp only
        rw [List.getD_eq_getElem _ _ (by simp [hclen]),
          List.getElem_append_right (by simp [hclen])]
        simp only [List.length_map, List.length_zipIdx, hclen, show 2 * m + 5 - 2 * m = 5 by omega,
          List.getElem_cons_succ, List.getElem_cons_zero]
        rfl
      · have hidx : (splitE (.inr (1, 0))).index = d1.index := by
          simp [splitE, triSplitEquiv, Dart.index]
        have hlt : d1.index < 2 * m := dart_index_lt d1
        rw [hidx, triRotSystem_rotate_inr ctx 1 0, triCyc3_apply]
        unfold expandDeg3ToTriangleCert; dsimp only
        rw [List.getD_eq_getElem _ _ (by simp [hclen]; omega),
          List.getElem_append_left (by simp [hclen]; omega), List.getElem_map, List.getElem_zipIdx]
        simp only [Nat.zero_add, hi01.symm, ↓reduceIte, hclen]
        simp only [triSplitEquiv, triDart, Dart.index, m, Equiv.coe_fn_mk, Bool.toNat_false]
        omega
      · have hidx : (splitE (.inr (1, 1))).index = 2 * m + 2 := by
          simp [splitE, triSplitEquiv, Dart.index, m]; omega
        rw [hidx, triRotSystem_rotate_inr ctx 1 1, triCyc3_apply]
        unfold expandDeg3ToTriangleCert; dsimp only
        rw [List.getD_eq_getElem _ _ (by simp [hclen]),
          List.getElem_append_right (by simp [hclen])]
        simp only [List.length_map, List.length_zipIdx, hclen, show 2 * m + 2 - 2 * m = 2 by omega,
          List.getElem_cons_succ, List.getElem_cons_zero]
        simp only [triSplitEquiv, triDart, Dart.index, m, Equiv.coe_fn_mk, Bool.toNat_true]
        omega
      · have hidx : (splitE (.inr (1, 2))).index = 2 * m + 1 := by
          simp [splitE, triSplitEquiv, Dart.index, m]
        rw [hidx, triRotSystem_rotate_inr ctx 1 2, triCyc3_apply]
        unfold expandDeg3ToTriangleCert; dsimp only
        rw [List.getD_eq_getElem _ _ (by simp [hclen]),
          List.getElem_append_right (by simp [hclen])]
        simp only [List.length_map, List.length_zipIdx, hclen, show 2 * m + 1 - 2 * m = 1 by omega,
          List.getElem_cons_succ, List.getElem_cons_zero]
        rfl
      · have hidx : (splitE (.inr (2, 0))).index = d2.index := by
          simp [splitE, triSplitEquiv, Dart.index]
        have hlt : d2.index < 2 * m := dart_index_lt d2
        rw [hidx, triRotSystem_rotate_inr ctx 2 0, triCyc3_apply]
        unfold expandDeg3ToTriangleCert; dsimp only
        rw [List.getD_eq_getElem _ _ (by simp [hclen]; omega),
          List.getElem_append_left (by simp [hclen]; omega), List.getElem_map, List.getElem_zipIdx]
        simp only [Nat.zero_add, hi02.symm, hi12.symm, ↓reduceIte, hclen]
        simp only [triSplitEquiv, triDart, Dart.index, m, Equiv.coe_fn_mk, Bool.toNat_false]
        omega
      · have hidx : (splitE (.inr (2, 1))).index = 2 * m + 4 := by
          simp [splitE, triSplitEquiv, Dart.index, m]; omega
        rw [hidx, triRotSystem_rotate_inr ctx 2 1, triCyc3_apply]
        unfold expandDeg3ToTriangleCert; dsimp only
        rw [List.getD_eq_getElem _ _ (by simp [hclen]),
          List.getElem_append_right (by simp [hclen])]
        simp only [List.length_map, List.length_zipIdx, hclen, show 2 * m + 4 - 2 * m = 4 by omega,
          List.getElem_cons_succ, List.getElem_cons_zero]
        simp only [triSplitEquiv, triDart, Dart.index, m, Equiv.coe_fn_mk, Bool.toNat_true]
        omega
      · have hidx : (splitE (.inr (2, 2))).index = 2 * m + 3 := by
          simp [splitE, triSplitEquiv, Dart.index, m]; omega
        rw [hidx, triRotSystem_rotate_inr ctx 2 2, triCyc3_apply]
        unfold expandDeg3ToTriangleCert; dsimp only
        rw [List.getD_eq_getElem _ _ (by simp [hclen]),
          List.getElem_append_right (by simp [hclen])]
        simp only [List.length_map, List.length_zipIdx, hclen, show 2 * m + 3 - 2 * m = 3 by omega,
          List.getElem_cons_succ, List.getElem_cons_zero]
        rfl

private theorem triRotSystem_numericalGenusZero {G : Graph} {r : RotationSystem G}
    {v v0 v1 v2 : ℕ} {d0 d1 d2 : Dart G} (ctx : ExpandDeg3Ctx G r v v0 v1 v2 d0 d1 d2)
    (hgen : r.NumericalGenusZero) :
    (triRotSystem ctx).NumericalGenusZero := by
  let G' := triG' G v v0 v1 v2 d0 d1 d2
  let r' := triRotSystem ctx
  let splitE := triSplitEquiv ctx
  let m := G.edges.length
  have hm' := triG'_edges_len G v v0 v1 v2 d0 d1 d2
  let t01F : Dart G' := triDart 0 (by decide) false
  let t01T : Dart G' := triDart 0 (by decide) true
  let t12F : Dart G' := triDart 1 (by decide) false
  let t12T : Dart G' := triDart 1 (by decide) true
  let t20F : Dart G' := triDart 2 (by decide) false
  let t20T : Dart G' := triDart 2 (by decide) true
  let dOld (d : Dart G) : Dart G' := triDOld d
  obtain ⟨hv_t01F, hv_t01T, hv_t12F, hv_t12T, hv_t20F, hv_t20T⟩ :=
    triDart_vertex (G := G) (v := v) (v0 := v0) (v1 := v1) (v2 := v2)
      (d0 := d0) (d1 := d1) (d2 := d2)
  refine numericalGenusZero_of_faceEven_lifts r' (triG'_decl ctx) ?_
  intro x hx
  let i01 : Fin G'.edges.length := ⟨m, by rw [hm']; omega⟩
  let i12 : Fin G'.edges.length := ⟨m + 1, by rw [hm']; omega⟩
  let i20 : Fin G'.edges.length := ⟨m + 2, by rw [hm']; omega⟩
  have hfn_t01F : r'.faceNext t01F = t12F := by
    change r'.rotate.symm t01F.reverse = t12F
    apply r'.rotate.injective; rw [Equiv.apply_symm_apply]; symm
    exact (triRotSystem_rotate_inr ctx 1 1).trans (by rw [triCyc3_apply]; rfl)
  have hfn_t12F : r'.faceNext t12F = t20F := by
    change r'.rotate.symm t12F.reverse = t20F
    apply r'.rotate.injective; rw [Equiv.apply_symm_apply]; symm
    exact (triRotSystem_rotate_inr ctx 2 1).trans (by rw [triCyc3_apply]; rfl)
  have hfn_t20F : r'.faceNext t20F = t01F := by
    change r'.rotate.symm t20F.reverse = t01F
    apply r'.rotate.injective; rw [Equiv.apply_symm_apply]; symm
    exact (triRotSystem_rotate_inr ctx 0 1).trans (by rw [triCyc3_apply]; rfl)
  have htri_even : (x i01 ^^ x i12 ^^ x i20) = false := by
    have hfp := hx (Quotient.mk _ t01F)
    rw [faceParity_mk, parityOn_eq_sum] at hfp
    have hflt : (Finset.univ.filter fun e : Dart G' => r'.faceNext.SameCycle t01F e) =
        {t01F, t12F, t20F} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hsc
        obtain ⟨k, rfl⟩ := hsc.exists_nat_pow_eq
        rw [← Equiv.Perm.iterate_eq_pow]
        have hiter : ∀ n, r'.faceNext^[n] t01F = t01F ∨
            r'.faceNext^[n] t01F = t12F ∨ r'.faceNext^[n] t01F = t20F := by
          intro n
          induction n with
          | zero => exact Or.inl rfl
          | succ n ih =>
              rw [Function.iterate_succ_apply']
              rcases ih with h | h | h <;> rw [h]
              · exact Or.inr (Or.inl hfn_t01F)
              · exact Or.inr (Or.inr hfn_t12F)
              · exact Or.inl hfn_t20F
        exact hiter k
      · rintro (rfl | rfl | rfl)
        · exact .rfl
        · rw [← hfn_t01F]; exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
        · rw [← hfn_t12F, ← hfn_t01F]
          exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr .rfl)
    rw [hflt] at hfp
    have hne01 : t01F ≠ t12F := fun h => by
      have := congrArg (fun d : Dart G' => d.1.val) h; simp [t01F, t12F] at this
    have hne02 : t01F ≠ t20F := fun h => by
      have := congrArg (fun d : Dart G' => d.1.val) h; simp [t01F, t20F] at this
    have hne12 : t12F ≠ t20F := fun h => by
      have := congrArg (fun d : Dart G' => d.1.val) h; simp [t12F, t20F] at this
    rw [Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
      Finset.sum_singleton] at hfp
    simpa [t01F, t12F, t20F, i01, i12, i20, Bool.add_eq_xor, Bool.xor_assoc] using hfp
  let δ0 : Bool := false
  let δ1 : Bool := x i01
  let δ2 : Bool := x i20
  have hδ01 : (δ0 ^^ δ1) = x i01 := by simp [δ0, δ1]
  have hδ20 : (δ2 ^^ δ0) = x i20 := by simp [δ0, δ2]
  have hδ12 : (δ1 ^^ δ2) = x i12 := by
    dsimp only [δ1, δ2]
    have ht := htri_even
    cases h1 : x i01 <;> cases h2 : x i12 <;> cases h3 : x i20 <;>
      simp only [h1, h2, h3] at ht ⊢ <;>
      first | rfl | exact absurd ht (by decide)
  let dartOff (d : Dart G) : Bool :=
    if d = d0 then δ0 else if d = d1 then δ1 else if d = d2 then δ2 else false
  let x0 : Fin G.edges.length → Bool := fun i =>
    x ⟨i.val, by rw [hm']; omega⟩ ^^ dartOff (i, false) ^^ dartOff (i, true)
  have hfn_t20T : r'.faceNext t20T = dOld d2 := by
    change r'.rotate.symm t20T.reverse = dOld d2
    apply r'.rotate.injective; rw [Equiv.apply_symm_apply]; symm
    exact (triRotSystem_rotate_inr ctx 2 0).trans (by rw [triCyc3_apply]; rfl)
  have hfn_t01T : r'.faceNext t01T = dOld d0 := by
    change r'.rotate.symm t01T.reverse = dOld d0
    apply r'.rotate.injective; rw [Equiv.apply_symm_apply]; symm
    exact (triRotSystem_rotate_inr ctx 0 0).trans (by rw [triCyc3_apply]; rfl)
  have hfn_t12T : r'.faceNext t12T = dOld d1 := by
    change r'.rotate.symm t12T.reverse = dOld d1
    apply r'.rotate.injective; rw [Equiv.apply_symm_apply]; symm
    exact (triRotSystem_rotate_inr ctx 1 0).trans (by rw [triCyc3_apply]; rfl)
  have hfn_dOld : ∀ g : Dart G,
      r'.faceNext (dOld g) =
        if g.reverse = d0 then t20T
        else if g.reverse = d1 then t01T
        else if g.reverse = d2 then t12T
        else dOld (r.faceNext g) := by
    intro g
    have hrev : (dOld g).reverse = dOld g.reverse := rfl
    change r'.rotate.symm (dOld g).reverse = _
    rw [hrev]
    split_ifs with h0 h1 h2
    · rw [h0]; apply r'.rotate.injective; rw [Equiv.apply_symm_apply]; symm
      exact (triRotSystem_rotate_inr ctx 0 2).trans (by rw [triCyc3_apply]; rfl)
    · rw [h1]; apply r'.rotate.injective; rw [Equiv.apply_symm_apply]; symm
      exact (triRotSystem_rotate_inr ctx 1 2).trans (by rw [triCyc3_apply]; rfl)
    · rw [h2]; apply r'.rotate.injective; rw [Equiv.apply_symm_apply]; symm
      exact (triRotSystem_rotate_inr ctx 2 2).trans (by rw [triCyc3_apply]; rfl)
    · have hgv : g.reverse.vertex ≠ v := fun hv => by
        rcases ctx.hv_darts g.reverse hv with h' | h' | h'
        · exact h0 h'
        · exact h1 h'
        · exact h2 h'
      have hgv' : (r.rotate.symm g.reverse).vertex ≠ v := by
        have := r.vertex_rotate (r.rotate.symm g.reverse)
        rw [Equiv.apply_symm_apply] at this; rw [← this]; exact hgv
      change r'.rotate.symm (splitE (.inl ⟨g.reverse, hgv⟩)) =
        splitE (.inl ⟨r.rotate.symm g.reverse, hgv'⟩)
      apply r'.rotate.injective; rw [Equiv.apply_symm_apply]; symm
      exact (triRotSystem_rotate_inl ctx ⟨r.rotate.symm g.reverse, hgv'⟩).trans (by
        exact congrArg (triSplitEquiv ctx)
          (congrArg Sum.inl (Subtype.ext (Equiv.apply_symm_apply r.rotate g.reverse))))
  have hr_fn0 : r.faceNext d0.reverse = d2 := by
    change r.rotate.symm d0.reverse.reverse = d2
    rw [Dart.reverse_reverse]; exact (Equiv.symm_apply_eq _).mpr ctx.hr2.symm
  have hr_fn1 : r.faceNext d1.reverse = d0 := by
    change r.rotate.symm d1.reverse.reverse = d0
    rw [Dart.reverse_reverse]; exact (Equiv.symm_apply_eq _).mpr ctx.hr0.symm
  have hr_fn2 : r.faceNext d2.reverse = d1 := by
    change r.rotate.symm d2.reverse.reverse = d1
    rw [Dart.reverse_reverse]; exact (Equiv.symm_apply_eq _).mpr ctx.hr1.symm
  have hsc_fwd : ∀ a b : Dart G, r.faceNext.SameCycle a b →
      r'.faceNext.SameCycle (dOld a) (dOld b) := by
    intro a b hab
    obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
    clear hab
    rw [← Equiv.Perm.iterate_eq_pow]
    induction n with
    | zero => exact .rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ih.trans ?_
        set g := r.faceNext^[n] a
        have hstep := hfn_dOld g
        by_cases h0 : g.reverse = d0
        · have hg : g = d0.reverse := by rw [← h0, Dart.reverse_reverse]
          rw [hg, hr_fn0]
          exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
            rw [← hg, hstep, ite_eq_left h0]
            exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
              rw [hfn_t20T]
        · by_cases h1 : g.reverse = d1
          · have hg : g = d1.reverse := by rw [← h1, Dart.reverse_reverse]
            rw [hg, hr_fn1]
            exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
              rw [← hg, hstep, ite_eq_right h0, ite_eq_left h1]
              exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
                rw [hfn_t01T]
          · by_cases h2 : g.reverse = d2
            · have hg : g = d2.reverse := by rw [← h2, Dart.reverse_reverse]
              rw [hg, hr_fn2]
              exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
                rw [← hg, hstep, ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]
                exact (Equiv.Perm.sameCycle_apply_right.mpr .rfl).trans <| by
                  rw [hfn_t12T]
            · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2] at hstep
              rw [← hstep]
              exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
  let backG' (d : Dart G') : Option (Dart G) :=
    if h : d.1.val < m then some (⟨d.1.val, h⟩, d.2)
    else if d = t20T then some d2
    else if d = t01T then some d0
    else if d = t12T then some d1
    else none
  have hback'_dOld : ∀ g : Dart G, backG' (dOld g) = some g := fun g => by
    simp [backG', dOld, g.1.isLt, m]
  have hback'_none_iff : ∀ d : Dart G', backG' d = none ↔ d = t01F ∨ d = t12F ∨ d = t20F := by
    intro d
    rcases d with ⟨⟨i, hi⟩, b⟩
    by_cases hlt : i < m
    · simp [backG', hlt, t01F, t12F, t20F, m]; omega
    · have hlt3 : i < m + 3 := by rw [← hm']; exact hi
      by_cases h0 : i = m
      · subst h0; cases b <;> simp [backG', t01F, t01T, t12F, t12T, t20F, t20T, m]
      · by_cases h1 : i = m + 1
        · subst h1; cases b <;> simp [backG', t01F, t01T, t12F, t12T, t20F, t20T, m]
        · have h2 : i = m + 2 := by omega
          subst h2; cases b <;> simp [backG', t01F, t01T, t12F, t12T, t20F, t20T, m]
  have hback'_step : ∀ d : Dart G', ∀ g : Dart G, backG' d = some g →
      ∃ g', backG' (r'.faceNext d) = some g' ∧ r.faceNext.SameCycle g g' := by
    intro d g hd
    rcases d with ⟨⟨i, hi⟩, b⟩
    by_cases hlt : i < m
    · simp only [backG', hlt, ↓reduceDIte, Option.some.injEq] at hd
      subst hd
      have hfn := hfn_dOld (⟨i, hlt⟩, b)
      change ∃ g', backG' (r'.faceNext (dOld (⟨i, hlt⟩, b))) = some g' ∧ _
      rw [hfn]
      split_ifs with h0 h1 h2
      · refine ⟨d2, by simp [backG', t20T, m], ?_⟩
        have h1' : ((⟨i, hlt⟩, b) : Dart G) = d0.reverse := by rw [← h0, Dart.reverse_reverse]
        rw [h1', ← hr_fn0]; exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
      · refine ⟨d0, by simp [backG', t01T, t20T, m], ?_⟩
        have h1' : ((⟨i, hlt⟩, b) : Dart G) = d1.reverse := by rw [← h1, Dart.reverse_reverse]
        rw [h1', ← hr_fn1]; exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
      · refine ⟨d1, by simp [backG', t12T, t20T, t01T, m], ?_⟩
        have h1' : ((⟨i, hlt⟩, b) : Dart G) = d2.reverse := by rw [← h2, Dart.reverse_reverse]
        rw [h1', ← hr_fn2]; exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
      · refine ⟨r.faceNext (⟨i, hlt⟩, b), hback'_dOld _, Equiv.Perm.sameCycle_apply_right.mpr .rfl⟩
    · simp only [backG', hlt, ↓reduceDIte] at hd
      split_ifs at hd with h20 h01 h12
      · simp only [Option.some.injEq] at hd; subst hd; rw [h20, hfn_t20T]
        exact ⟨d2, hback'_dOld d2, .rfl⟩
      · simp only [Option.some.injEq] at hd; subst hd; rw [h01, hfn_t01T]
        exact ⟨d0, hback'_dOld d0, .rfl⟩
      · simp only [Option.some.injEq] at hd; subst hd; rw [h12, hfn_t12T]
        exact ⟨d1, hback'_dOld d1, .rfl⟩
  have hsc_dOld_iff : ∀ a d : Dart G', ∀ ga : Dart G, backG' a = some ga →
      (r'.faceNext.SameCycle a d ↔ ∃ gd, backG' d = some gd ∧ r.faceNext.SameCycle ga gd) := by
    intro a d ga ha
    constructor
    · intro hsc
      obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
      clear hsc
      rw [← Equiv.Perm.iterate_eq_pow]
      induction n with
      | zero => exact ⟨ga, ha, .rfl⟩
      | succ n ih =>
          obtain ⟨gd, hgd, hscn⟩ := ih
          rw [Function.iterate_succ_apply']
          obtain ⟨gd', hgd', hstep⟩ := hback'_step _ gd hgd
          exact ⟨gd', hgd', hscn.trans hstep⟩
    · rintro ⟨gd, hd, hsc⟩
      have hsc_a : r'.faceNext.SameCycle a (dOld ga) := by
        by_cases hlt : a.1.val < m
        · simp only [backG', hlt, ↓reduceDIte, Option.some.injEq] at ha
          have : a = dOld ga := by rw [← ha]
          rw [this]
        · simp only [backG', hlt, ↓reduceDIte] at ha
          split_ifs at ha with h20 h01 h12
          · simp only [Option.some.injEq] at ha; subst ha; rw [h20, ← hfn_t20T]
            exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
          · simp only [Option.some.injEq] at ha; subst ha; rw [h01, ← hfn_t01T]
            exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
          · simp only [Option.some.injEq] at ha; subst ha; rw [h12, ← hfn_t12T]
            exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
      have hsc_d : r'.faceNext.SameCycle d (dOld gd) := by
        by_cases hlt : d.1.val < m
        · simp only [backG', hlt, ↓reduceDIte, Option.some.injEq] at hd
          have : d = dOld gd := by rw [← hd]
          rw [this]
        · simp only [backG', hlt, ↓reduceDIte] at hd
          split_ifs at hd with h20 h01 h12
          · simp only [Option.some.injEq] at hd; subst hd; rw [h20, ← hfn_t20T]
            exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
          · simp only [Option.some.injEq] at hd; subst hd; rw [h01, ← hfn_t01T]
            exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
          · simp only [Option.some.injEq] at hd; subst hd; rw [h12, ← hfn_t12T]
            exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
      exact hsc_a.trans ((hsc_fwd ga gd hsc).trans hsc_d.symm)
  have hx0_even : r.FaceEven x0 := by
    rw [faceEven_iff_dart]
    intro a
    have hfp := hx (Quotient.mk _ (dOld a))
    rw [faceParity_mk, parityOn_eq_sum, Finset.sum_filter] at hfp ⊢
    let e6 : Dart G ⊕ Fin 6 ≃ Dart G' :=
      { toFun := fun x => match x with
          | .inl g => dOld g
          | .inr 0 => t01F
          | .inr 1 => t01T
          | .inr 2 => t12F
          | .inr 3 => t12T
          | .inr 4 => t20F
          | .inr 5 => t20T
        invFun := fun d =>
          if h : d.1.val < m then .inl (⟨d.1.val, h⟩, d.2)
          else if d.1.val = m then if d.2 then .inr 1 else .inr 0
          else if d.1.val = m + 1 then if d.2 then .inr 3 else .inr 2
          else if d.2 then .inr 5 else .inr 4
        left_inv := fun x => by
          rcases x with g | j
          · simp [dOld, g.1.isLt, m]
          · fin_cases j <;> dsimp only <;> simp [t01F, t01T, t12F, t12T, t20F, t20T, m]
        right_inv := fun d => by
          rcases d with ⟨⟨i, hi⟩, b⟩
          by_cases hlt : i < m
          · simp [hlt, dOld]
          · have hlt3 : i < m + 3 := by rw [← hm']; exact hi
            by_cases h0 : i = m
            · subst h0; cases b <;> simp [t01F, t01T, m]
            · by_cases h1 : i = m + 1
              · subst h1; cases b <;> simp [t12F, t12T, m]
              · have h2 : i = m + 2 := by omega
                subst h2; cases b <;> simp [t20F, t20T, m] }
    rw [← Equiv.sum_comp e6, Fintype.sum_sum_type] at hfp
    have hLeft : (∑ g : Dart G,
          if r'.faceNext.SameCycle (dOld a) (e6 (.inl g)) then x (e6 (.inl g)).1 else (0 : Bool)) =
        ∑ g : Dart G,
          if r.faceNext.SameCycle a g then x ⟨g.1.val, by rw [hm']; omega⟩ else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      change (if r'.faceNext.SameCycle (dOld a) (dOld g) then x (dOld g).1 else 0) = _
      simp only [hsc_dOld_iff (dOld a) (dOld g) a (hback'_dOld a), hback'_dOld, Option.some.injEq,
        exists_eq_left', dOld]
    have hRight : (∑ j : Fin 6,
          if r'.faceNext.SameCycle (dOld a) (e6 (.inr j)) then x (e6 (.inr j)).1 else (0 : Bool)) =
        (if r.faceNext.SameCycle a d0 then x i01 else 0) +
          (if r.faceNext.SameCycle a d1 then x i12 else 0) +
          (if r.faceNext.SameCycle a d2 then x i20 else 0) := by
      simp only [Fin.sum_univ_six]
      have h0 : ¬ r'.faceNext.SameCycle (dOld a) t01F := by
        rw [hsc_dOld_iff (dOld a) t01F a (hback'_dOld a)]
        rintro ⟨gd, hgd, _⟩
        have hnone : backG' t01F = none := (hback'_none_iff t01F).mpr (Or.inl rfl)
        rw [hnone] at hgd; simp at hgd
      have h2 : ¬ r'.faceNext.SameCycle (dOld a) t12F := by
        rw [hsc_dOld_iff (dOld a) t12F a (hback'_dOld a)]
        rintro ⟨gd, hgd, _⟩
        have hnone : backG' t12F = none := (hback'_none_iff t12F).mpr (Or.inr (Or.inl rfl))
        rw [hnone] at hgd; simp at hgd
      have h4 : ¬ r'.faceNext.SameCycle (dOld a) t20F := by
        rw [hsc_dOld_iff (dOld a) t20F a (hback'_dOld a)]
        rintro ⟨gd, hgd, _⟩
        have hnone : backG' t20F = none := (hback'_none_iff t20F).mpr (Or.inr (Or.inr rfl))
        rw [hnone] at hgd; simp at hgd
      have h1 : r'.faceNext.SameCycle (dOld a) t01T ↔ r.faceNext.SameCycle a d0 := by
        rw [hsc_dOld_iff (dOld a) t01T a (hback'_dOld a)]
        simp [backG', t01T, t20T, m]
      have h3 : r'.faceNext.SameCycle (dOld a) t12T ↔ r.faceNext.SameCycle a d1 := by
        rw [hsc_dOld_iff (dOld a) t12T a (hback'_dOld a)]
        simp [backG', t12T, t01T, t20T, m]
      have h5 : r'.faceNext.SameCycle (dOld a) t20T ↔ r.faceNext.SameCycle a d2 := by
        rw [hsc_dOld_iff (dOld a) t20T a (hback'_dOld a)]
        simp [backG', t20T, m]
      change (if r'.faceNext.SameCycle (dOld a) t01F then x i01 else 0) +
        (if r'.faceNext.SameCycle (dOld a) t01T then x i01 else 0) +
        (if r'.faceNext.SameCycle (dOld a) t12F then x i12 else 0) +
        (if r'.faceNext.SameCycle (dOld a) t12T then x i12 else 0) +
        (if r'.faceNext.SameCycle (dOld a) t20F then x i20 else 0) +
        (if r'.faceNext.SameCycle (dOld a) t20T then x i20 else 0) = _
      simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, zero_add, add_zero]
    rw [hLeft, hRight] at hfp
    have hx0_split : ∀ g : Dart G,
        x0 g.1 = x ⟨g.1.val, by rw [hm']; omega⟩ + dartOff g + dartOff g.reverse := by
      rintro ⟨i, b⟩
      cases b
      · simp only [x0, Dart.reverse, Bool.add_eq_xor, Bool.not_false]
      · simp only [x0, Dart.reverse, Bool.add_eq_xor, Bool.not_true]
        cases hxv : x ⟨i.val, by rw [hm']; omega⟩ <;>
          cases hf : dartOff (i, false) <;> cases ht : dartOff (i, true) <;> rfl
    have hsum_x0 : (∑ g : Dart G, if r.faceNext.SameCycle a g then x0 g.1 else (0 : Bool)) =
        (∑ g : Dart G, if r.faceNext.SameCycle a g then x ⟨g.1.val, by rw [hm']; omega⟩ else 0) +
        (∑ g : Dart G, if r.faceNext.SameCycle a g then dartOff g else 0) +
        (∑ g : Dart G, if r.faceNext.SameCycle a g then dartOff g.reverse else 0) := by
      simp_rw [hx0_split, ite_add_zero_bool, Finset.sum_add_distrib]
    have hsum1 : (∑ g : Dart G, if r.faceNext.SameCycle a g then dartOff g else (0 : Bool)) =
        (if r.faceNext.SameCycle a d0 then δ0 else 0) +
        (if r.faceNext.SameCycle a d1 then δ1 else 0) +
        (if r.faceNext.SameCycle a d2 then δ2 else 0) := by
      have hterm : ∀ g : Dart G,
          (if r.faceNext.SameCycle a g then dartOff g else (0 : Bool)) =
          (if g = d0 then if r.faceNext.SameCycle a d0 then δ0 else 0 else 0) +
          (if g = d1 then if r.faceNext.SameCycle a d1 then δ1 else 0 else 0) +
          (if g = d2 then if r.faceNext.SameCycle a d2 then δ2 else 0 else 0) := by
        intro g
        by_cases h0 : g = d0
        · subst g; simp [dartOff, ctx.hd01, ctx.hd02]
        · by_cases h1 : g = d1
          · subst g; simp [dartOff, h0, ctx.hd12]
          · by_cases h2 : g = d2
            · subst g; simp [dartOff, h0, h1]
            · simp [dartOff, h0, h1, h2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum2 :
        (∑ g : Dart G, if r.faceNext.SameCycle a g then dartOff g.reverse else (0 : Bool)) =
        (if r.faceNext.SameCycle a d2 then δ0 else 0) +
        (if r.faceNext.SameCycle a d0 then δ1 else 0) +
        (if r.faceNext.SameCycle a d1 then δ2 else 0) := by
      have hsc_rev0 : r.faceNext.SameCycle a d0.reverse ↔ r.faceNext.SameCycle a d2 := by
        rw [← hr_fn0]; exact Equiv.Perm.sameCycle_apply_right.symm
      have hsc_rev1 : r.faceNext.SameCycle a d1.reverse ↔ r.faceNext.SameCycle a d0 := by
        rw [← hr_fn1]; exact Equiv.Perm.sameCycle_apply_right.symm
      have hsc_rev2 : r.faceNext.SameCycle a d2.reverse ↔ r.faceNext.SameCycle a d1 := by
        rw [← hr_fn2]; exact Equiv.Perm.sameCycle_apply_right.symm
      have hterm : ∀ g : Dart G,
          (if r.faceNext.SameCycle a g then dartOff g.reverse else (0 : Bool)) =
          (if g = d0.reverse then if r.faceNext.SameCycle a d2 then δ0 else 0 else 0) +
          (if g = d1.reverse then if r.faceNext.SameCycle a d0 then δ1 else 0 else 0) +
          (if g = d2.reverse then if r.faceNext.SameCycle a d1 then δ2 else 0 else 0) := by
        intro g
        have hre : ∀ d' : Dart G, g.reverse = d' ↔ g = d'.reverse := fun d' =>
          ⟨fun h => by rw [← h, Dart.reverse_reverse], fun h => by rw [h, Dart.reverse_reverse]⟩
        by_cases h0 : g = d0.reverse
        · subst g
          have h1 : d0.reverse ≠ d1.reverse := fun h =>
            ctx.hd01 (by simpa using congrArg Dart.reverse h)
          have h2 : d0.reverse ≠ d2.reverse := fun h =>
            ctx.hd02 (by simpa using congrArg Dart.reverse h)
          simp [dartOff, h1, h2, hsc_rev0]
        · by_cases h1 : g = d1.reverse
          · subst g
            have h2 : d1.reverse ≠ d2.reverse := fun h =>
              ctx.hd12 (by simpa using congrArg Dart.reverse h)
            simp [dartOff, h0, h2, hsc_rev1, ctx.hd01.symm]
          · by_cases h2 : g = d2.reverse
            · subst g; simp [dartOff, h0, h1, hsc_rev2, ctx.hd02.symm, ctx.hd12.symm]
            · simp [dartOff, hre, h0, h1, h2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_x0, hsum1, hsum2, ← hfp]
    have h0 : (if r.faceNext.SameCycle a d0 then δ0 else (0 : Bool)) +
        (if r.faceNext.SameCycle a d0 then δ1 else 0) =
        if r.faceNext.SameCycle a d0 then x i01 else 0 := by
      split_ifs <;> simp [Bool.add_eq_xor, hδ01]
    have h1 : (if r.faceNext.SameCycle a d1 then δ1 else (0 : Bool)) +
        (if r.faceNext.SameCycle a d1 then δ2 else 0) =
        if r.faceNext.SameCycle a d1 then x i12 else 0 := by
      split_ifs <;> simp [Bool.add_eq_xor, hδ12]
    have h2 : (if r.faceNext.SameCycle a d2 then δ2 else (0 : Bool)) +
        (if r.faceNext.SameCycle a d2 then δ0 else 0) =
        if r.faceNext.SameCycle a d2 then x i20 else 0 := by
      split_ifs <;> simp [Bool.add_eq_xor, hδ20]
    conv_rhs => rw [← h0, ← h1, ← h2]
    ac_rfl
  obtain ⟨spin, hspin⟩ := exists_vertexSpins_of_faceEven r ctx.hG hgen x0 hx0_even
  let spin' : ℕ → Bool := fun u =>
    if u = v0 then spin v ^^ δ0
    else if u = v1 then spin v ^^ δ1
    else if u = v2 then spin v ^^ δ2
    else spin u
  refine ⟨spin', funext fun i => ?_⟩
  have hspin_old : ∀ u ∈ G.vertices, spin' u = spin u := fun u hu => by
    have hu0 : u ≠ v0 := fun h => ctx.hv0 (h ▸ hu)
    have hu1 : u ≠ v1 := fun h => ctx.hv1 (h ▸ hu)
    have hu2 : u ≠ v2 := fun h => ctx.hv2 (h ▸ hu)
    simp [spin', hu0, hu1, hu2]
  have hspin_dOld : ∀ d : Dart G, spin' (dOld d).vertex = (spin d.vertex ^^ dartOff d) := by
    intro d
    rw [triDOld_vertex]
    by_cases h0 : d = d0
    · subst d; simp [spin', dartOff, ctx.hd0]
    · by_cases h1 : d = d1
      · subst d; simp [spin', dartOff, ctx.hd1, h0, ctx.h01.symm]
      · by_cases h2 : d = d2
        · subst d; simp [spin', dartOff, ctx.hd2, h0, h1, ctx.h02.symm, ctx.h12.symm]
        · simp [dartOff, h0, h1, h2, hspin_old _ (RotationSystem.vertex_mem ctx.hG d)]
  by_cases hlt : i.val < m
  · change (spin' (dOld (⟨i.val, hlt⟩, false)).vertex ^^
      spin' (dOld (⟨i.val, hlt⟩, true)).vertex) = x i
    rw [hspin_dOld, hspin_dOld]
    have h := congrFun hspin ⟨i.val, hlt⟩
    simp only [edgeGradient, x0] at h
    have hval : (⟨i.val, by exact i.isLt⟩ : Fin G'.edges.length) = i := Fin.ext rfl
    rw [hval] at h
    cases h1 : spin (Dart.vertex (G := G) (⟨i.val, hlt⟩, false)) <;>
      cases h2 : spin (Dart.vertex (G := G) (⟨i.val, hlt⟩, true)) <;>
      cases h3 : dartOff (⟨i.val, hlt⟩, false) <;>
      cases h4 : dartOff (⟨i.val, hlt⟩, true) <;>
      cases h5 : x i <;>
      simp only [h1, h2, h3, h4, h5] at h ⊢ <;>
      first | rfl | exact absurd h (by decide)
  · have hlt3 : i.val < m + 3 := by rw [← hm']; exact i.isLt
    by_cases h0 : i.val = m
    · have hi_eq : i = i01 := Fin.ext h0
      subst hi_eq
      change (spin' t01F.vertex ^^ spin' t01T.vertex) = x i01
      rw [hv_t01F, hv_t01T]; simp only [spin', ctx.h01.symm, ↓reduceIte]
      rw [← hδ01]
      cases spin v <;> cases δ0 <;> cases δ1 <;> rfl
    · by_cases h1 : i.val = m + 1
      · have hi_eq : i = i12 := Fin.ext h1
        subst hi_eq
        change (spin' t12F.vertex ^^ spin' t12T.vertex) = x i12
        rw [hv_t12F, hv_t12T]
        simp only [spin', ctx.h01.symm, ctx.h02.symm, ctx.h12.symm, ↓reduceIte]
        rw [← hδ12]
        cases spin v <;> cases δ1 <;> cases δ2 <;> rfl
      · have hi_eq : i = i20 := Fin.ext (by change i.val = m + 2; omega)
        subst hi_eq
        change (spin' t20F.vertex ^^ spin' t20T.vertex) = x i20
        rw [hv_t20F, hv_t20T]; simp only [spin', ctx.h02.symm, ctx.h12.symm, ↓reduceIte]
        rw [← hδ20]
        cases spin v <;> cases δ2 <;> cases δ0 <;> rfl

/-- Soundness of planar degree-3 vertex-to-triangle expansion, proved via
`Lifting.numericalGenusZero_of_faceEven_lifts` (valid even with self-loops and parallel edges). -/
theorem verifyGenusZero_expandDeg3ToTriangle {G : Graph} {c : RotationCertificate}
    {v v0 v1 v2 : ℕ}
    (hv0 : v0 ∉ G.vertices) (hv1 : v1 ∉ G.vertices) (hv2 : v2 ∉ G.vertices)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
    (hG : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices)
    (hc : verifyGenusZero G c = true)
    (d0 d1 d2 : Dart G)
    (hd0 : d0.vertex = v) (hd1 : d1.vertex = v) (hd2 : d2.vertex = v)
    (hd01 : d0 ≠ d1) (hd02 : d0 ≠ d2) (hd12 : d1 ≠ d2)
    (hrot0 : c.successor.getD d0.index 0 = d1.index)
    (hrot1 : c.successor.getD d1.index 0 = d2.index)
    (hrot2 : c.successor.getD d2.index 0 = d0.index) :
    verifyGenusZero
      (expandDeg3ToTriangleGraph G v d0.index d1.index d2.index v0 v1 v2)
      (expandDeg3ToTriangleCert c d0.index d1.index d2.index) = true := by
  obtain ⟨hrot, hgen⟩ := (verifyGenusZero_eq_true_iff G c).mp hc
  let r := decode G c hrot
  have hr0 : r.rotate d0 = d1 :=
    (Dart.indexEquiv G).injective (Fin.ext (by
      change (r.rotate d0).index = d1.index
      rw [index_decode_rotate hrot d0, hrot0]))
  have hr1 : r.rotate d1 = d2 :=
    (Dart.indexEquiv G).injective (Fin.ext (by
      change (r.rotate d1).index = d2.index
      rw [index_decode_rotate hrot d1, hrot1]))
  have hr2 : r.rotate d2 = d0 :=
    (Dart.indexEquiv G).injective (Fin.ext (by
      change (r.rotate d2).index = d0.index
      rw [index_decode_rotate hrot d2, hrot2]))
  let ctx : ExpandDeg3Ctx G r v v0 v1 v2 d0 d1 d2 :=
    ⟨hv0, hv1, hv2, h01, h02, h12, hG, hd0, hd1, hd2, hd01, hd02, hd12, hr0, hr1, hr2⟩
  rw [← triRotSystem_ofRotation hrot ctx]
  exact verifyGenusZero_ofRotation (triRotSystem ctx) (triG'_decl ctx)
    (triRotSystem_numericalGenusZero ctx hgen)

end Papers.arxiv_1001_0464
