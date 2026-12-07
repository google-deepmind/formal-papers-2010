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

public import Papers.arxiv_1001_0464.FKTKasteleynCore
public import Papers.arxiv_1001_0464.HolantDefs
public import Papers.arxiv_1001_0464.PlanarTriangle

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fisher Triangle Expansion and Hadamard Holographic Matching Identity

Implements Fisher's closed-form planar degree-3 vertex-to-triangle expansion
(`fisherExpandGraph`, `fisherExpandCert`) on any planar 3-regular multigraph `(G, c)` (allowing
self-loops and parallel edges) and proves:

* `verifyGenusZero_fisherExpand`: genus-zero planarity preservation by induction using
  `PlanarTriangle.verifyGenusZero_expandDeg3ToTriangle`.
* `fisherExpand_nodup`, `fisherExpand_decl`, `fisherExpand_noLoop`, `fisherExpand_verts_len`:
  structural invariants of the expanded multigraph (in particular, all self-loops are eliminated
  and `|V'| = 3 |V| = 2 |E|`), together with dart endpoint lemmas `dart_vertex_eq_edges_fst` and
  `dart_vertex_eq_edges_snd`.
* `fisherAllSpokes`: canonical reference perfect matching consisting of all original spoke edges.
* `computableInPolyTime_fisherExpand`: polynomial-time computability of the expansion.
* `hol3Raw_diag_eq_matchSum`: exact Hadamard holographic reduction from `hol3Raw x 1 x G`
  (`x ≠ 1`) to the weighted perfect-matching sum on `fisherExpandGraph G c`.
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib Cslib.Complexity Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Turing.MultiTapeTM
open scoped BigOperators Matrix

/-! ### Helper Lemmas on `findIdx`, `incidenceVertices`, and Degree-3 Vertex Cycles -/

private theorem findIdx_decide_eq_idxOf (l : List ℕ) (v : ℕ) :
    l.findIdx (fun u => decide (u = v)) = l.idxOf v := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.findIdx_cons, List.idxOf_cons]
      by_cases h : a = v
      · subst h; simp
      · simp [h, beq_false_of_ne h, ih]

private theorem incidenceVertices_length (G : Graph) :
    G.incidenceVertices.length = 2 * G.edges.length := by
  simp [Graph.incidenceVertices, List.length_flatMap, List.sum_replicate, smul_eq_mul, mul_comm]

theorem dart_vertex_eq_edges_fst {G : Graph} (e : Fin G.edges.length) :
    Dart.vertex (G := G) (e, false) = G.edges[e.val].1 := by
  simp [Dart.vertex, Graph.edgeEndpoint]

theorem dart_vertex_eq_edges_snd {G : Graph} (e : Fin G.edges.length) :
    Dart.vertex (G := G) (e, true) = G.edges[e.val].2 := by
  simp [Dart.vertex, Graph.edgeEndpoint]

private theorem card_darts_at_eq_vertDeg (G : Graph) (v : ℕ) :
    (Finset.univ.filter fun d : Dart G => d.vertex = v).card = vertDeg G v := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hsum : ∀ (es : List (ℕ × ℕ)),
      (∑ i : Fin es.length, ((if es[i.val].1 = v then 1 else 0) +
        (if es[i.val].2 = v then 1 else 0))) =
      (es.map fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)).sum := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
        simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons,
          Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
        rfl
  rw [vertDeg_eq_sum_edges, ← hsum G.edges]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, add_comm, dart_vertex_eq_edges_fst, dart_vertex_eq_edges_snd]

private theorem fisher_vertex_dart_cycle {G : Graph} {c : RotationCertificate}
    (hG : IsReg3Graph G) (hrot : verifyRotation G c = true) {v : ℕ} (hv : v ∈ G.vertices) :
    let i0 := G.incidenceVertices.findIdx (fun u => decide (u = v))
    let i1 := c.successor.getD i0 0
    let i2 := c.successor.getD i1 0
    ∃ d0 d1 d2 : Dart G,
      d0.index = i0 ∧ d1.index = i1 ∧ d2.index = i2 ∧
      d0.vertex = v ∧ d1.vertex = v ∧ d2.vertex = v ∧
      d0 ≠ d1 ∧ d0 ≠ d2 ∧ d1 ≠ d2 ∧
      c.successor.getD d0.index 0 = d1.index ∧
      c.successor.getD d1.index 0 = d2.index ∧
      c.successor.getD d2.index 0 = d0.index ∧
      ∀ d : Dart G, d.vertex = v ↔ d = d0 ∨ d = d1 ∨ d = d2 := by
  intro i0 i1 i2
  let r := decode G c hrot
  let S : Finset (Dart G) := Finset.univ.filter (fun d : Dart G => d.vertex = v)
  have hScard : S.card = 3 := (card_darts_at_eq_vertDeg G v).trans (hG.2.2 v hv)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨da, hda⟩ := hSne
  have hv_inc : v ∈ G.incidenceVertices := by
    have h1 := Dart.vertex_index da
    have hlt : da.index < G.incidenceVertices.length := by
      rw [incidenceVertices_length]; exact (Dart.indexEquiv G da).isLt
    rw [List.getD_eq_getElem _ _ hlt, (Finset.mem_filter.mp hda).2] at h1
    rw [← h1]; exact List.getElem_mem hlt
  have hi0_eq : i0 = G.incidenceVertices.idxOf v := findIdx_decide_eq_idxOf _ _
  have hi0_lt : i0 < 2 * G.edges.length := by
    rw [hi0_eq, ← incidenceVertices_length]
    exact List.idxOf_lt_length_iff.mpr hv_inc
  let d0 : Dart G := (Dart.indexEquiv G).symm ⟨i0, hi0_lt⟩
  have hd0_idx : d0.index = i0 :=
    congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply ⟨i0, hi0_lt⟩)
  have hd0_v : d0.vertex = v := by
    have hlt_inc : G.incidenceVertices.idxOf v < G.incidenceVertices.length :=
      List.idxOf_lt_length_iff.mpr hv_inc
    rw [← Dart.vertex_index d0, hd0_idx, List.getD_eq_getElem _ _ (by rw [hi0_eq]; exact hlt_inc)]
    simpa only [hi0_eq] using List.getElem_idxOf hlt_inc
  let d1 : Dart G := r.rotate d0
  let d2 : Dart G := r.rotate d1
  have hd1_idx : d1.index = i1 := by
    change (r.rotate d0).index = c.successor.getD i0 0
    rw [index_decode_rotate hrot d0, hd0_idx]
  have hd2_idx : d2.index = i2 := by
    change (r.rotate d1).index = c.successor.getD i1 0
    rw [index_decode_rotate hrot d1, hd1_idx]
  have hd1_v : d1.vertex = v :=
    ((r.sameCycle_iff d0 d1).mp (Equiv.Perm.sameCycle_apply_right.mpr .rfl)).symm.trans hd0_v
  have hd2_v : d2.vertex = v :=
    ((r.sameCycle_iff d1 d2).mp (Equiv.Perm.sameCycle_apply_right.mpr .rfl)).symm.trans hd1_v
  have hd01 : d0 ≠ d1 := by
    intro h
    have hfix : ∀ n : ℕ, r.rotate^[n] d0 = d0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih]; exact h.symm
    have hsub : S ⊆ {d0} := by
      intro d hd
      have hsc : r.rotate.SameCycle d0 d :=
        (r.sameCycle_iff d0 d).mpr (hd0_v.trans (Finset.mem_filter.mp hd).2.symm)
      obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow, hfix n]; exact Finset.mem_singleton_self d0
    have hle := Finset.card_le_card hsub
    simp [hScard] at hle
  have hd02 : d0 ≠ d2 := by
    intro h
    have h2 : ∀ n : ℕ, r.rotate^[n] d0 = d0 ∨ r.rotate^[n] d0 = d1 := by
      intro n; induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with h' | h' <;> rw [h']
          · exact Or.inr rfl
          · exact Or.inl h.symm
    have hsub : S ⊆ {d0, d1} := by
      intro d hd
      have hsc : r.rotate.SameCycle d0 d :=
        (r.sameCycle_iff d0 d).mpr (hd0_v.trans (Finset.mem_filter.mp hd).2.symm)
      obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
      rw [← Equiv.Perm.iterate_eq_pow]
      rcases h2 n with h' | h' <;> simp [h']
    have hle := Finset.card_le_card hsub
    have hcard2 : ({d0, d1} : Finset (Dart G)).card ≤ 2 := Finset.card_le_two
    omega
  have hd12 : d1 ≠ d2 := fun h => hd01 (r.rotate.injective h)
  have htri_sub : ({d0, d1, d2} : Finset (Dart G)) ⊆ S := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have htri_card : ({d0, d1, d2} : Finset (Dart G)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hd01, hd02]),
      Finset.card_insert_of_notMem (by simp [hd12]), Finset.card_singleton]
  have hSeq : ({d0, d1, d2} : Finset (Dart G)) = S :=
    Finset.eq_of_subset_of_card_le htri_sub (by omega)
  have hmem_iff : ∀ d : Dart G, d.vertex = v ↔ d = d0 ∨ d = d1 ∨ d = d2 := by
    intro d
    have h1 : d ∈ S ↔ d.vertex = v := by simp [S]
    rw [← h1, ← hSeq]
    simp
  have hd3_v : (r.rotate d2).vertex = v :=
    ((r.sameCycle_iff d2 (r.rotate d2)).mp
      (Equiv.Perm.sameCycle_apply_right.mpr .rfl)).symm.trans hd2_v
  have hr2 : r.rotate d2 = d0 := by
    rcases (hmem_iff (r.rotate d2)).mp hd3_v with h | h | h
    · exact h
    · exact absurd (r.rotate.injective h) hd02.symm
    · exact absurd (r.rotate.injective h) hd12.symm
  refine ⟨d0, d1, d2, hd0_idx, hd1_idx, hd2_idx, hd0_v, hd1_v, hd2_v, hd01, hd02, hd12,
    ?_, ?_, ?_, hmem_iff⟩
  · rw [← index_decode_rotate hrot d0]
  · rw [← index_decode_rotate hrot d1]
  · rw [← index_decode_rotate hrot d2]; exact congrArg Dart.index hr2

/-! ### Closed-Form Fisher Triangle Expansion -/

/-- Closed-form prefix graph obtained by expanding the first `k` vertices of `G` into disjoint
triangles using fresh vertex labels `base + 3*j + {0, 1, 2}` where `base = G.vertices.sum + 1`. -/
@[expose] def fisherExpandPrefixGraph (G : Graph) (c : RotationCertificate) (k : ℕ) : Graph :=
  let base := G.vertices.sum + 1
  let inc := G.incidenceVertices
  let rep (d old : ℕ) : ℕ :=
    let pos := G.vertices.findIdx (fun u => decide (u = old))
    if pos < k then
      let i0 := inc.findIdx (fun u => decide (u = old))
      let i1 := c.successor.getD i0 0
      base + 3 * pos + (if d = i0 then 0 else if d = i1 then 1 else 2)
    else old
  let es' := G.edges.zipIdx.map fun q =>
    (rep (2 * q.2) q.1.1, rep (2 * q.2 + 1) q.1.2)
  let tris := (List.range k).flatMap fun j =>
    [(base + 3 * j, base + 3 * j + 1),
     (base + 3 * j + 1, base + 3 * j + 2),
     (base + 3 * j + 2, base + 3 * j)]
  ⟨G.vertices.drop k ++ (List.range (3 * k)).map (fun t => base + t), es' ++ tris⟩

/-- Closed-form prefix rotation certificate paired with `fisherExpandPrefixGraph G c k`. -/
@[expose] def fisherExpandPrefixCert (G : Graph) (c : RotationCertificate) (k : ℕ) :
    RotationCertificate :=
  let m0 := G.edges.length
  let inc := G.incidenceVertices
  let pref := c.successor.zipIdx.map fun q =>
    let old := inc.getD q.2 0
    let pos := G.vertices.findIdx (fun u => decide (u = old))
    if pos < k then
      let i0 := inc.findIdx (fun u => decide (u = old))
      let i1 := c.successor.getD i0 0
      let m2 := 2 * m0 + 6 * pos
      if q.2 = i0 then m2 else if q.2 = i1 then m2 + 2 else m2 + 4
    else q.1
  let tris := (List.range k).flatMap fun j =>
    let v := G.vertices.getD j 0
    let i0 := inc.findIdx (fun u => decide (u = v))
    let i1 := c.successor.getD i0 0
    let i2 := c.successor.getD i1 0
    let m2 := 2 * m0 + 6 * j
    [m2 + 5, i1, m2 + 1, i2, m2 + 3, i0]
  ⟨pref ++ tris⟩

/-- Full Fisher triangle expansion of a 3-regular planar multigraph `(G, c)`. -/
@[expose] def fisherExpandGraph (G : Graph) (c : RotationCertificate) : Graph :=
  fisherExpandPrefixGraph G c G.vertices.length

/-- Full Fisher triangle expansion rotation certificate paired with `fisherExpandGraph G c`. -/
@[expose] def fisherExpandCert (G : Graph) (c : RotationCertificate) : RotationCertificate :=
  fisherExpandPrefixCert G c G.vertices.length

private theorem fisherExpandPrefixGraph_zero (G : Graph) (c : RotationCertificate) :
    fisherExpandPrefixGraph G c 0 = G := by
  cases G with
  | mk vs es =>
      simp only [fisherExpandPrefixGraph, List.drop_zero, Nat.mul_zero, List.range_zero,
        List.map_nil, List.append_nil, List.flatMap_nil, Nat.not_lt_zero, ↓reduceIte]
      congr 1
      apply List.ext_getElem (by simp) fun i hi _ => ?_
      simp

private theorem fisherExpandPrefixCert_zero (G : Graph) (c : RotationCertificate) :
    fisherExpandPrefixCert G c 0 = c := by
  cases c with
  | mk s =>
      simp only [fisherExpandPrefixCert, List.range_zero, List.flatMap_nil, List.append_nil,
        Nat.not_lt_zero, ↓reduceIte]
      congr 1
      apply List.ext_getElem (by simp) fun i hi _ => ?_
      simp

private theorem fisherExpandPrefix_step {G : Graph} {c : RotationCertificate}
    (hG : IsReg3Graph G) (hrot : verifyRotation G c = true)
    {k : ℕ} (hk : k < G.vertices.length) :
    let v := G.vertices[k]
    let base := G.vertices.sum + 1
    let i0 := G.incidenceVertices.findIdx (fun u => decide (u = v))
    let i1 := c.successor.getD i0 0
    let i2 := c.successor.getD i1 0
    fisherExpandPrefixGraph G c (k + 1) =
      expandDeg3ToTriangleGraph (fisherExpandPrefixGraph G c k)
        v i0 i1 i2 (base + 3 * k) (base + 3 * k + 1) (base + 3 * k + 2) ∧
    fisherExpandPrefixCert G c (k + 1) =
      expandDeg3ToTriangleCert (fisherExpandPrefixCert G c k) i0 i1 i2 := by
  intro v base i0 i1 i2
  obtain ⟨d0, d1, d2, hi0, hi1, hi2, hv0, hv1, hv2, hd01, hd02, hd12, _, _, _, hmem_v⟩ :=
    fisher_vertex_dart_cycle hG hrot (List.getElem_mem hk)
  have hclen : c.successor.length = 2 * G.edges.length := length_of_verifyRotation hrot
  have hpos_v : G.vertices.findIdx (fun u => decide (u = v)) = k := by
    rw [findIdx_decide_eq_idxOf]; exact hG.1.idxOf_getElem k hk
  have hi0' : d0.index = i0 := hi0
  have hi1' : d1.index = i1 := hi1
  have hi2' : d2.index = i2 := hi2
  have hi0_lt : i0 < 2 * G.edges.length := by rw [← hi0']; exact (Dart.indexEquiv G d0).isLt
  have hi1_lt : i1 < 2 * G.edges.length := by rw [← hi1']; exact (Dart.indexEquiv G d1).isLt
  have hi2_lt : i2 < 2 * G.edges.length := by rw [← hi2']; exact (Dart.indexEquiv G d2).isLt
  have hi01 : i0 ≠ i1 := fun h => hd01 ((Dart.indexEquiv G).injective
    (Fin.ext (by change d0.index = d1.index; rw [hi0', hi1', h])))
  have hi02 : i0 ≠ i2 := fun h => hd02 ((Dart.indexEquiv G).injective
    (Fin.ext (by change d0.index = d2.index; rw [hi0', hi2', h])))
  have hi12 : i1 ≠ i2 := fun h => hd12 ((Dart.indexEquiv G).injective
    (Fin.ext (by change d1.index = d2.index; rw [hi1', hi2', h])))
  have hdart_iff : ∀ d : ℕ, d < 2 * G.edges.length →
      (G.incidenceVertices.getD d 0 = v ↔ d = i0 ∨ d = i1 ∨ d = i2) := by
    intro d hd
    let da : Dart G := (Dart.indexEquiv G).symm ⟨d, hd⟩
    have hda_idx : da.index = d :=
      congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply ⟨d, hd⟩)
    rw [← hda_idx, Dart.vertex_index da, hmem_v da]
    have heq : ∀ db : Dart G, da = db ↔ da.index = db.index := fun db =>
      ⟨congrArg Dart.index, fun h => (Dart.indexEquiv G).injective (Fin.ext h)⟩
    rw [heq d0, heq d1, heq d2, hi0, hi1, hi2]
  constructor
  · -- Graph equality
    rcases hEq : expandDeg3ToTriangleGraph (fisherExpandPrefixGraph G c k)
        v i0 i1 i2 (base + 3 * k) (base + 3 * k + 1) (base + 3 * k + 2) with ⟨vsE, esE⟩
    have hvE := expandDeg3ToTriangleGraph_vertices (fisherExpandPrefixGraph G c k)
      v i0 i1 i2 (base + 3 * k) (base + 3 * k + 1) (base + 3 * k + 2)
    have heE := expandDeg3ToTriangleGraph_edges (fisherExpandPrefixGraph G c k)
      v i0 i1 i2 (base + 3 * k) (base + 3 * k + 1) (base + 3 * k + 2)
    rw [hEq] at hvE heE; dsimp only at hvE heE; rw [hvE, heE]
    unfold fisherExpandPrefixGraph
    dsimp only
    congr 1
    · -- Vertices
      have hdrop : G.vertices.drop k = v :: G.vertices.drop (k + 1) :=
        List.drop_eq_getElem_cons hk
      have hv_not_drop : v ∉ G.vertices.drop (k + 1) := by
        intro hmem
        have hnd : (G.vertices.drop k).Nodup := List.Pairwise.drop hG.1
        rw [hdrop, List.nodup_cons] at hnd
        exact hnd.1 hmem
      have hfilt_drop : (G.vertices.drop k).filter (fun u => decide (u ≠ v)) =
          G.vertices.drop (k + 1) := by
        rw [hdrop, List.filter_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact List.filter_eq_self.mpr fun u hu => by
          simp only [decide_eq_true_eq]
          intro heq; exact hv_not_drop (heq ▸ hu)
      have hv_lt_base : v < base := Nat.lt_succ_of_le (List.le_sum_of_mem (List.getElem_mem hk))
      have hfilt_rng : ((List.range (3 * k)).map (fun t => base + t)).filter
          (fun u => decide (u ≠ v)) = (List.range (3 * k)).map (fun t => base + t) :=
        List.filter_eq_self.mpr fun u hu => by
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu
          simp only [ne_eq, decide_eq_true_eq]; omega
      rw [List.filter_append, hfilt_drop, hfilt_rng, List.append_assoc]
      congr 1
      rw [show 3 * (k + 1) = 3 * k + 3 by omega, List.range_add, List.map_append]
      simp [List.range_succ, Nat.add_assoc, base]
    · -- Edges
      set trisK := (List.range k).flatMap fun j =>
        [(base + 3 * j, base + 3 * j + 1),
         (base + 3 * j + 1, base + 3 * j + 2),
         (base + 3 * j + 2, base + 3 * j)]
      have htris_step : ((List.range (k + 1)).flatMap fun j =>
          [(base + 3 * j, base + 3 * j + 1),
           (base + 3 * j + 1, base + 3 * j + 2),
           (base + 3 * j + 2, base + 3 * j)]) =
          trisK ++ [(base + 3 * k, base + 3 * k + 1),
            (base + 3 * k + 1, base + 3 * k + 2),
            (base + 3 * k + 2, base + 3 * k)] := by
        simp [trisK, List.range_succ, List.flatMap_append]
      rw [htris_step, ← List.append_assoc]
      rw [List.zipIdx_append, List.map_append]
      congr 1; congr 1
      · -- Spoke edges
        apply List.ext_getElem (by simp) fun e he _ => ?_
        have he' : e < G.edges.length := by simpa using he
        simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
        have hstep_end : ∀ (b : Bool),
            let idx := 2 * e + b.toNat
            let old := if b then G.edges[e].2 else G.edges[e].1
            let pos := G.vertices.findIdx (fun u => decide (u = old))
            (if pos < k + 1 then
              let j0 := G.incidenceVertices.findIdx (fun u => decide (u = old))
              let j1 := c.successor.getD j0 0
              base + 3 * pos + (if idx = j0 then 0 else if idx = j1 then 1 else 2)
            else old) =
            (if idx = i0 then base + 3 * k
             else if idx = i1 then base + 3 * k + 1
             else if idx = i2 then base + 3 * k + 2
             else if pos < k then
               let j0 := G.incidenceVertices.findIdx (fun u => decide (u = old))
               let j1 := c.successor.getD j0 0
               base + 3 * pos + (if idx = j0 then 0 else if idx = j1 then 1 else 2)
             else old) := by
          intro b idx old pos
          have hold_eq : G.incidenceVertices.getD idx 0 = old := by
            let da : Dart G := (⟨e, he'⟩, b)
            have hidx : da.index = idx := rfl
            rw [← hidx, Dart.vertex_index da]
            cases b
            · exact dart_vertex_eq_edges_fst ⟨e, he'⟩
            · exact dart_vertex_eq_edges_snd ⟨e, he'⟩
          have hidx_lt : idx < 2 * G.edges.length := by cases b <;> dsimp [idx] <;> omega
          have hmem_old : old ∈ G.vertices := by
            have hend := hG.2.1 G.edges[e] (List.getElem_mem he')
            cases b
            · exact hend.1
            · exact hend.2
          have hpos_iff : pos = k ↔ old = v := by
            rw [show pos = G.vertices.idxOf old from findIdx_decide_eq_idxOf _ _]
            constructor
            · intro hp
              have hlt := List.idxOf_lt_length_iff.mpr hmem_old
              have hge := List.getElem_idxOf hlt
              calc old = G.vertices[G.vertices.idxOf old]'hlt := hge.symm
                _ = G.vertices[k]'hk := by simp [hp]
            · intro hov; rw [hov]; exact hG.1.idxOf_getElem k hk
          by_cases hov : old = v
          · have hpk : pos = k := hpos_iff.mpr hov
            have hor : idx = i0 ∨ idx = i1 ∨ idx = i2 :=
              (hdart_iff idx hidx_lt).mp (hold_eq.trans hov)
            have hkn : ¬ (pos < k) := by omega
            have hks : pos < k + 1 := by omega
            have hi0v : G.incidenceVertices.findIdx (fun u => decide (u = old)) = i0 := by
              rw [hov]
            dsimp only
            rw [ite_eq_left hks, ite_eq_right hkn, hpk, hi0v]
            change base + 3 * k + (if idx = i0 then 0 else if idx = i1 then 1 else 2) =
              if idx = i0 then base + 3 * k else if idx = i1 then base + 3 * k + 1
              else if idx = i2 then base + 3 * k + 2 else old
            rcases hor with h | h | h
            · simp [h]
            · simp [h, hi01.symm]
            · simp [h, hi02.symm, hi12.symm]
          · have hpne : pos ≠ k := mt hpos_iff.mp hov
            have hnot : ¬ (idx = i0 ∨ idx = i1 ∨ idx = i2) := fun h =>
              hov (hold_eq.symm.trans ((hdart_iff idx hidx_lt).mpr h))
            have h0 : idx ≠ i0 := fun h => hnot (Or.inl h)
            have h1 : idx ≠ i1 := fun h => hnot (Or.inr (Or.inl h))
            have h2 : idx ≠ i2 := fun h => hnot (Or.inr (Or.inr h))
            have hlt_iff : (pos < k + 1) ↔ (pos < k) := by omega
            simp only [h0, h1, h2, hlt_iff, ↓reduceIte]
        have hF := hstep_end false
        have hT := hstep_end true
        simp only [Bool.toNat_false, add_zero, Bool.false_eq_true, ↓reduceIte] at hF
        simp only [Bool.toNat_true, ↓reduceIte] at hT
        exact Prod.ext hF hT
      · -- Existing triangle edges untouched
        apply List.ext_getElem (by simp) fun t ht _ => ?_
        have ht' : t < trisK.length := by simpa using ht
        simp only [List.getElem_map, List.getElem_zipIdx, List.length_map, List.length_zipIdx]
        have hlt0 : 2 * (G.edges.length + t) ≠ i0 := by omega
        have hlt1 : 2 * (G.edges.length + t) ≠ i1 := by omega
        have hlt2 : 2 * (G.edges.length + t) ≠ i2 := by omega
        have hlt0' : 2 * (G.edges.length + t) + 1 ≠ i0 := by omega
        have hlt1' : 2 * (G.edges.length + t) + 1 ≠ i1 := by omega
        have hlt2' : 2 * (G.edges.length + t) + 1 ≠ i2 := by omega
        simp [hlt0, hlt1, hlt2, hlt0', hlt1', hlt2']
  · -- Certificate equality
    rcases hEq : expandDeg3ToTriangleCert (fisherExpandPrefixCert G c k) i0 i1 i2 with ⟨sE⟩
    have hsE := expandDeg3ToTriangleCert_successor (fisherExpandPrefixCert G c k) i0 i1 i2
    rw [hEq] at hsE; dsimp only at hsE; rw [hsE]
    unfold fisherExpandPrefixCert
    dsimp only
    congr 1
    set trisCK := (List.range k).flatMap fun j =>
      let vj := G.vertices.getD j 0
      let j0 := G.incidenceVertices.findIdx (fun u => decide (u = vj))
      let j1 := c.successor.getD j0 0
      let j2 := c.successor.getD j1 0
      let m2 := 2 * G.edges.length + 6 * j
      [m2 + 5, j1, m2 + 1, j2, m2 + 3, j0]
    have htrisCK_len : trisCK.length = 6 * k := by
      simp [trisCK, List.length_flatMap, List.sum_replicate, smul_eq_mul, mul_comm]
    have hlenK : ((c.successor.zipIdx.map fun q =>
        let old := G.incidenceVertices.getD q.2 0
        let pos := G.vertices.findIdx (fun u => decide (u = old))
        if pos < k then
          let j0 := G.incidenceVertices.findIdx (fun u => decide (u = old))
          let j1 := c.successor.getD j0 0
          let m2 := 2 * G.edges.length + 6 * pos
          if q.2 = j0 then m2 else if q.2 = j1 then m2 + 2 else m2 + 4
        else q.1) ++ trisCK).length = 2 * G.edges.length + 6 * k := by
      simp [hclen, htrisCK_len]
    rw [hlenK]
    have htris_step : ((List.range (k + 1)).flatMap fun j =>
        let vj := G.vertices.getD j 0
        let j0 := G.incidenceVertices.findIdx (fun u => decide (u = vj))
        let j1 := c.successor.getD j0 0
        let j2 := c.successor.getD j1 0
        let m2 := 2 * G.edges.length + 6 * j
        [m2 + 5, j1, m2 + 1, j2, m2 + 3, j0]) =
        trisCK ++ [2 * G.edges.length + 6 * k + 5, i1, 2 * G.edges.length + 6 * k + 1, i2,
          2 * G.edges.length + 6 * k + 3, i0] := by
      simp only [trisCK, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.getD_eq_getElem _ _ hk]
      rfl
    rw [htris_step, ← List.append_assoc, List.zipIdx_append, List.map_append]
    congr 1; congr 1
    · -- Prefix darts `0 .. 2*m0 - 1`
      apply List.ext_getElem (by simp) fun d hd _ => ?_
      have hd' : d < c.successor.length := by simpa using hd
      have hd_lt : d < 2 * G.edges.length := hclen ▸ hd'
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
      set old := G.incidenceVertices.getD d 0
      set pos := G.vertices.findIdx (fun u => decide (u = old))
      have hmem_old : old ∈ G.vertices := by
        let da : Dart G := (Dart.indexEquiv G).symm ⟨d, hd_lt⟩
        have hda_idx : da.index = d :=
          congrArg Fin.val ((Dart.indexEquiv G).apply_symm_apply ⟨d, hd_lt⟩)
        have hv_eq : old = da.vertex := by
          change G.incidenceVertices.getD d 0 = da.vertex
          rw [← hda_idx, Dart.vertex_index da]
        rw [hv_eq]
        have hdecl : ∀ u ∈ G.incidenceVertices, u ∈ G.vertices :=
          (endpointsDeclared_iff G).mpr hG.2.1
        exact RotationSystem.vertex_mem hdecl da
      have hpos_iff : pos = k ↔ old = v := by
        rw [show pos = G.vertices.idxOf old from findIdx_decide_eq_idxOf _ _]
        constructor
        · intro hp
          have hlt := List.idxOf_lt_length_iff.mpr hmem_old
          have hge := List.getElem_idxOf hlt
          calc old = G.vertices[G.vertices.idxOf old]'hlt := hge.symm
            _ = G.vertices[k]'hk := by simp [hp]
        · intro hov; rw [hov]; exact hG.1.idxOf_getElem k hk
      by_cases hov : old = v
      · have hpk : pos = k := hpos_iff.mpr hov
        have hor : d = i0 ∨ d = i1 ∨ d = i2 := (hdart_iff d hd_lt).mp hov
        have hks : pos < k + 1 := by omega
        have hi0v : G.incidenceVertices.findIdx (fun u => decide (u = old)) = i0 := by rw [hov]
        rw [ite_eq_left hks, hpk, hi0v]
        change (if d = i0 then 2 * G.edges.length + 6 * k
          else if d = i1 then 2 * G.edges.length + 6 * k + 2
          else 2 * G.edges.length + 6 * k + 4) =
          if d = i0 then 2 * G.edges.length + 6 * k
          else if d = i1 then 2 * G.edges.length + 6 * k + 2
          else if d = i2 then 2 * G.edges.length + 6 * k + 4
          else _
        rcases hor with h | h | h
        · simp [h]
        · simp [h, hi01.symm]
        · simp [h, hi02.symm, hi12.symm]
      · have hpne : pos ≠ k := mt hpos_iff.mp hov
        have hnot : ¬ (d = i0 ∨ d = i1 ∨ d = i2) := fun h =>
          hov ((hdart_iff d hd_lt).mpr h)
        have h0 : d ≠ i0 := fun h => hnot (Or.inl h)
        have h1 : d ≠ i1 := fun h => hnot (Or.inr (Or.inl h))
        have h2 : d ≠ i2 := fun h => hnot (Or.inr (Or.inr h))
        have hlt_iff : (pos < k + 1) ↔ (pos < k) := by omega
        simp only [h0, h1, h2, hlt_iff, ↓reduceIte]
    · -- Existing triangle darts untouched
      apply List.ext_getElem (by simp) fun t ht _ => ?_
      simp only [List.getElem_map, List.getElem_zipIdx, List.length_map, List.length_zipIdx, hclen]
      have h0 : 2 * G.edges.length + t ≠ i0 := by omega
      have h1 : 2 * G.edges.length + t ≠ i1 := by omega
      have h2 : 2 * G.edges.length + t ≠ i2 := by omega
      simp [h0, h1, h2]

/-- Structural and genus-zero planarity invariants for every prefix `k ≤ G.vertices.length` of
Fisher's triangle expansion. -/
private theorem fisherExpandPrefix_invariants {G : Graph} {c : RotationCertificate}
    (hP : IsPlaneReg3 (G, c)) :
    ∀ k ≤ G.vertices.length,
      verifyGenusZero (fisherExpandPrefixGraph G c k) (fisherExpandPrefixCert G c k) = true ∧
      ∀ u ∈ (fisherExpandPrefixGraph G c k).incidenceVertices,
        u ∈ (fisherExpandPrefixGraph G c k).vertices := by
  intro k
  induction k with
  | zero =>
      intro _
      rw [fisherExpandPrefixGraph_zero, fisherExpandPrefixCert_zero]
      exact ⟨hP.2, (endpointsDeclared_iff G).mpr hP.1.2.1⟩
  | succ k ih =>
      intro hk
      have hklt : k < G.vertices.length := by omega
      obtain ⟨hgenK, hdeclK⟩ := ih (by omega)
      have hrot : verifyRotation G c = true :=
        ((verifyGenusZero_eq_true_iff G c).mp hP.2).1
      obtain ⟨hGstep, hCstep⟩ := fisherExpandPrefix_step hP.1 hrot hklt
      rw [hGstep, hCstep]
      set v := G.vertices[k]
      set base := G.vertices.sum + 1
      set i0 := G.incidenceVertices.findIdx (fun u => decide (u = v))
      set i1 := c.successor.getD i0 0
      set i2 := c.successor.getD i1 0
      obtain ⟨d0, d1, d2, hi0, hi1, hi2, hv0, hv1, hv2, hd01, hd02, hd12,
        hrot0, hrot1, hrot2, _⟩ := fisher_vertex_dart_cycle hP.1 hrot (List.getElem_mem hklt)
      set Gk := fisherExpandPrefixGraph G c k
      set ck := fisherExpandPrefixCert G c k
      have hGk_elen : Gk.edges.length = G.edges.length + 3 * k := by
        simp [Gk, fisherExpandPrefixGraph, List.length_flatMap, List.sum_replicate, smul_eq_mul,
          mul_comm]
      have hpos_v : G.vertices.findIdx (fun u => decide (u = v)) = k := by
        rw [findIdx_decide_eq_idxOf]; exact hP.1.1.idxOf_getElem k hklt
      let liftD (d : Dart G) : Dart Gk := (⟨d.1.val, by rw [hGk_elen]; omega⟩, d.2)
      have hlift_idx : ∀ d : Dart G, (liftD d).index = d.index := fun d => rfl
      have hlift_v : ∀ d : Dart G, d.vertex = v → (liftD d).vertex = v := by
        intro d hdv
        rcases d with ⟨⟨e, he⟩, b⟩
        have hget : Gk.edges[e]'(by rw [hGk_elen]; omega) =
            (let rep (idx old : ℕ) : ℕ :=
              let pos := G.vertices.findIdx (fun u => decide (u = old))
              if pos < k then
                let j0 := G.incidenceVertices.findIdx (fun u => decide (u = old))
                let j1 := c.successor.getD j0 0
                base + 3 * pos + (if idx = j0 then 0 else if idx = j1 then 1 else 2)
              else old
             (rep (2 * e) G.edges[e].1, rep (2 * e + 1) G.edges[e].2)) := by
          simp only [Gk, fisherExpandPrefixGraph]
          rw [List.getElem_append_left (by simp [he]), List.getElem_map, List.getElem_zipIdx]
          simp [base]
        cases b
        · rw [dart_vertex_eq_edges_fst] at hdv
          change Dart.vertex (G := Gk) (⟨e, _⟩, false) = v
          rw [dart_vertex_eq_edges_fst, hget]
          dsimp only
          rw [hdv, hpos_v]; simp
        · rw [dart_vertex_eq_edges_snd] at hdv
          change Dart.vertex (G := Gk) (⟨e, _⟩, true) = v
          rw [dart_vertex_eq_edges_snd, hget]
          dsimp only
          rw [hdv, hpos_v]; simp
      have hck_getD : ∀ d : Dart G, d.vertex = v →
          ck.successor.getD d.index 0 = c.successor.getD d.index 0 := by
        intro d hdv
        have hclen : c.successor.length = 2 * G.edges.length := length_of_verifyRotation hrot
        have hd_lt : d.index < c.successor.length := hclen ▸ (Dart.indexEquiv G d).isLt
        simp only [ck, fisherExpandPrefixCert]
        rw [List.getD_eq_getElem _ _ (by simp; omega),
          List.getElem_append_left (by simp [hd_lt]), List.getElem_map, List.getElem_zipIdx]
        simp only [Nat.zero_add, Dart.vertex_index d, hdv, hpos_v, lt_self_iff_false, ↓reduceIte]
        rw [List.getD_eq_getElem _ _ hd_lt]
      have hnot_v : ∀ r : ℕ, base + 3 * k + r ∉ Gk.vertices := by
        intro r hm
        simp only [Gk, fisherExpandPrefixGraph, List.mem_append, List.mem_map, List.mem_range] at hm
        rcases hm with hm | ⟨t, ht, heq⟩
        · have hv_mem := List.mem_of_mem_drop hm
          have hle := List.le_sum_of_mem hv_mem
          omega
        · omega
      have hgen_next : verifyGenusZero
          (expandDeg3ToTriangleGraph Gk v (liftD d0).index (liftD d1).index (liftD d2).index
            (base + 3 * k) (base + 3 * k + 1) (base + 3 * k + 2))
          (expandDeg3ToTriangleCert ck (liftD d0).index (liftD d1).index (liftD d2).index) =
          true :=
        verifyGenusZero_expandDeg3ToTriangle (hnot_v 0) (hnot_v 1) (hnot_v 2)
          (by omega) (by omega) (by omega) hdeclK hgenK (liftD d0) (liftD d1) (liftD d2)
          (hlift_v d0 hv0) (hlift_v d1 hv1) (hlift_v d2 hv2)
          (fun h => hd01 ((Dart.indexEquiv G).injective
            (Fin.ext (congrArg (fun x : Dart Gk => x.index) h))))
          (fun h => hd02 ((Dart.indexEquiv G).injective
            (Fin.ext (congrArg (fun x : Dart Gk => x.index) h))))
          (fun h => hd12 ((Dart.indexEquiv G).injective
            (Fin.ext (congrArg (fun x : Dart Gk => x.index) h))))
          (by rw [hlift_idx, hck_getD d0 hv0, hrot0]; rfl)
          (by rw [hlift_idx, hck_getD d1 hv1, hrot1]; rfl)
          (by rw [hlift_idx, hck_getD d2 hv2, hrot2]; rfl)
      rw [hlift_idx, hlift_idx, hlift_idx, hi0, hi1, hi2] at hgen_next
      refine ⟨hgen_next, ?_⟩
      -- Endpoints declared directly from `verifyRotation = true`
      have hrot_next := ((verifyGenusZero_eq_true_iff _ _).mp hgen_next).1
      intro u hu
      have h1 := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp
        ((Bool.and_eq_true ..).mp hrot_next).1).1).1
      have h2 := (List.all_eq_true.mp h1) u hu
      obtain ⟨w, hw, hweq⟩ := List.any_eq_true.mp h2
      rwa [← of_decide_eq_true hweq]

/-- **Genus-zero planarity of Fisher's triangle expansion**. -/
theorem verifyGenusZero_fisherExpand {G : Graph} {c : RotationCertificate}
    (hP : IsPlaneReg3 (G, c)) :
    verifyGenusZero (fisherExpandGraph G c) (fisherExpandCert G c) = true :=
  (fisherExpandPrefix_invariants hP G.vertices.length le_rfl).1

/-- Declared vertex list of `fisherExpandGraph G c`. -/
theorem fisherExpandGraph_vertices (G : Graph) (c : RotationCertificate) :
    (fisherExpandGraph G c).vertices =
      (List.range (3 * G.vertices.length)).map (fun t => G.vertices.sum + 1 + t) := by
  simp [fisherExpandGraph, fisherExpandPrefixGraph]

/-- `fisherExpandGraph G c` has `2 * G.edges.length` distinct vertices. -/
theorem fisherExpandGraph_vertices_len {G : Graph} (hG : IsReg3Graph G)
    (c : RotationCertificate) :
    (fisherExpandGraph G c).vertices.length = 2 * G.edges.length := by
  rw [fisherExpandGraph_vertices, List.length_map, List.length_range, handshaking_reg3 hG]

/-- `fisherExpandGraph G c` has `G.edges.length + 3 * G.vertices.length` edges. -/
theorem fisherExpandGraph_edges_len (G : Graph) (c : RotationCertificate) :
    (fisherExpandGraph G c).edges.length = G.edges.length + 3 * G.vertices.length := by
  simp [fisherExpandGraph, fisherExpandPrefixGraph, List.length_flatMap, List.sum_replicate,
    smul_eq_mul, mul_comm]

theorem fisherExpandGraph_nodup (G : Graph) (c : RotationCertificate) :
    (fisherExpandGraph G c).vertices.Nodup := by
  rw [fisherExpandGraph_vertices]
  exact List.nodup_range.map (fun _ _ h => by omega)

theorem fisherExpandGraph_decl {G : Graph} {c : RotationCertificate} (hP : IsPlaneReg3 (G, c)) :
    ∀ u ∈ (fisherExpandGraph G c).incidenceVertices, u ∈ (fisherExpandGraph G c).vertices :=
  (fisherExpandPrefix_invariants hP G.vertices.length le_rfl).2

/-! ### Spoke-Dart Slot Bijection, Looplessness, and Canonical Reference Matching -/

/-- The local triangle slot `0, 1, 2` assigned to a dart `d : Dart G` at its vertex `d.vertex`. -/
@[expose] def fisherDartSlot (G : Graph) (c : RotationCertificate) (d : Dart G) : Fin 3 :=
  let i0 := G.incidenceVertices.findIdx (fun u => decide (u = d.vertex))
  let i1 := c.successor.getD i0 0
  if d.index = i0 then 0 else if d.index = i1 then 1 else 2

/-- Vertex of a spoke dart `(e, b)` (`e < G.edges.length`) in `fisherExpandGraph G c`. -/
theorem fisherExpand_spoke_vertex {G : Graph} {c : RotationCertificate}
    (hG : IsReg3Graph G) (d : Dart G) :
    Dart.vertex (G := fisherExpandGraph G c)
      (⟨d.1.val, by rw [fisherExpandGraph_edges_len]; omega⟩, d.2) =
      G.vertices.sum + 1 + 3 * G.vertices.idxOf d.vertex + (fisherDartSlot G c d).val := by
  rcases d with ⟨⟨e, he⟩, b⟩
  have hget : (fisherExpandGraph G c).edges[e]'(by rw [fisherExpandGraph_edges_len]; omega) =
      (let base := G.vertices.sum + 1
       let inc := G.incidenceVertices
       let rep (idx old : ℕ) : ℕ :=
         let pos := G.vertices.findIdx (fun u => decide (u = old))
         if pos < G.vertices.length then
           let i0 := inc.findIdx (fun u => decide (u = old))
           let i1 := c.successor.getD i0 0
           base + 3 * pos + (if idx = i0 then 0 else if idx = i1 then 1 else 2)
         else old
       (rep (2 * e) G.edges[e].1, rep (2 * e + 1) G.edges[e].2)) := by
    simp only [fisherExpandGraph, fisherExpandPrefixGraph]
    rw [List.getElem_append_left (by simp [he]), List.getElem_map, List.getElem_zipIdx]
    simp
  have hend := hG.2.1 G.edges[e] (List.getElem_mem he)
  cases b
  · have hv : Dart.vertex (G := G) (⟨e, he⟩, false) = G.edges[e].1 :=
      dart_vertex_eq_edges_fst ⟨e, he⟩
    have hlt : G.vertices.findIdx (fun u => decide (u = G.edges[e].1)) < G.vertices.length := by
      rw [findIdx_decide_eq_idxOf]; exact List.idxOf_lt_length_iff.mpr hend.1
    rw [dart_vertex_eq_edges_fst, hget]
    dsimp only
    rw [ite_eq_left hlt]
    simp only [findIdx_decide_eq_idxOf, hv, fisherDartSlot, Dart.index, Bool.toNat_false, add_zero]
    split_ifs <;> rfl
  · have hv : Dart.vertex (G := G) (⟨e, he⟩, true) = G.edges[e].2 :=
      dart_vertex_eq_edges_snd ⟨e, he⟩
    have hlt : G.vertices.findIdx (fun u => decide (u = G.edges[e].2)) < G.vertices.length := by
      rw [findIdx_decide_eq_idxOf]; exact List.idxOf_lt_length_iff.mpr hend.2
    rw [dart_vertex_eq_edges_snd, hget]
    dsimp only
    rw [ite_eq_left hlt]
    simp only [findIdx_decide_eq_idxOf, hv, fisherDartSlot, Dart.index, Bool.toNat_true]
    split_ifs <;> rfl

/-- Endpoints of the `r`-th triangle edge (`r < 3`) of triangle `j < G.vertices.length`. -/
theorem fisherExpand_tri_edge (G : Graph) (c : RotationCertificate)
    {j : ℕ} (hj : j < G.vertices.length) {r : ℕ} (hr : r < 3) :
    (fisherExpandGraph G c).edges[G.edges.length + 3 * j + r]'(by
      rw [fisherExpandGraph_edges_len]; omega) =
      (G.vertices.sum + 1 + 3 * j + r, G.vertices.sum + 1 + 3 * j + (r + 1) % 3) := by
  simp only [fisherExpandGraph, fisherExpandPrefixGraph]
  rw [List.getElem_append_right (by simp; omega)]
  simp only [List.length_map, List.length_zipIdx]
  have hsub : G.edges.length + 3 * j + r - G.edges.length = 3 * j + r := by omega
  simp only [hsub]
  have htri : ∀ (n : ℕ) (hjn : j < n),
      (((List.range n).flatMap fun j =>
        [(G.vertices.sum + 1 + 3 * j, G.vertices.sum + 1 + 3 * j + 1),
         (G.vertices.sum + 1 + 3 * j + 1, G.vertices.sum + 1 + 3 * j + 2),
         (G.vertices.sum + 1 + 3 * j + 2, G.vertices.sum + 1 + 3 * j)])[3 * j + r]'(by
          simp [List.length_flatMap, List.sum_replicate, smul_eq_mul, mul_comm]; omega)) =
      (G.vertices.sum + 1 + 3 * j + r, G.vertices.sum + 1 + 3 * j + (r + 1) % 3) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
        intro hjn
        simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hlen : ((List.range n).flatMap fun j =>
            [(G.vertices.sum + 1 + 3 * j, G.vertices.sum + 1 + 3 * j + 1),
             (G.vertices.sum + 1 + 3 * j + 1, G.vertices.sum + 1 + 3 * j + 2),
             (G.vertices.sum + 1 + 3 * j + 2, G.vertices.sum + 1 + 3 * j)]).length = 3 * n := by
          simp [List.length_flatMap, List.sum_replicate, smul_eq_mul, mul_comm]
        by_cases hlt : j < n
        · rw [List.getElem_append_left (by rw [hlen]; omega)]; exact ih hlt
        · have heq : j = n := by omega
          subst heq
          rw [List.getElem_append_right (by rw [hlen]; omega)]
          simp only [hlen]
          have hs : 3 * j + r - 3 * j = r := by omega
          simp only [hs]
          rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
            simp [Nat.add_assoc]
  exact htri G.vertices.length hj

/-- Bijection between darts of `G` and triangle vertices `(j, r) : Fin |V| × Fin 3`. -/
theorem fisherDartMap_bijective {G : Graph} {c : RotationCertificate}
    (hG : IsReg3Graph G) (hrot : verifyRotation G c = true) :
    Function.Bijective (fun d : Dart G =>
      ((⟨G.vertices.idxOf d.vertex, List.idxOf_lt_length_iff.mpr
          (RotationSystem.vertex_mem ((endpointsDeclared_iff G).mpr hG.2.1) d)⟩,
        fisherDartSlot G c d) : Fin G.vertices.length × Fin 3)) := by
  constructor
  · intro d₁ d₂ h
    have hv : d₁.vertex = d₂.vertex := by
      have hidx : G.vertices.idxOf d₁.vertex = G.vertices.idxOf d₂.vertex :=
        congrArg (fun p => p.1.val) h
      have hm1 := List.idxOf_lt_length_iff.mpr
        (RotationSystem.vertex_mem ((endpointsDeclared_iff G).mpr hG.2.1) d₁)
      have hm2 := List.idxOf_lt_length_iff.mpr
        (RotationSystem.vertex_mem ((endpointsDeclared_iff G).mpr hG.2.1) d₂)
      calc d₁.vertex = G.vertices[G.vertices.idxOf d₁.vertex]'hm1 := (List.getElem_idxOf hm1).symm
        _ = G.vertices[G.vertices.idxOf d₂.vertex]'hm2 := by simp [hidx]
        _ = d₂.vertex := List.getElem_idxOf hm2
    have hslot : fisherDartSlot G c d₁ = fisherDartSlot G c d₂ := congrArg Prod.snd h
    obtain ⟨da, db, dc, hi0, hi1, hi2, _, _, _, hab, hac, hbc, hrot0, _, _, hmem⟩ :=
      fisher_vertex_dart_cycle hG hrot
        (RotationSystem.vertex_mem ((endpointsDeclared_iff G).mpr hG.2.1) d₁)
    have h1 := (hmem d₁).mp rfl
    have h2 := (hmem d₂).mp hv.symm
    have hi01 : da.index ≠ db.index := fun heq => hab ((Dart.indexEquiv G).injective (Fin.ext heq))
    have hi02 : da.index ≠ dc.index := fun heq => hac ((Dart.indexEquiv G).injective (Fin.ext heq))
    have hi12 : db.index ≠ dc.index := fun heq => hbc ((Dart.indexEquiv G).injective (Fin.ext heq))
    have hval : ∀ d : Dart G, d.vertex = d₁.vertex →
        fisherDartSlot G c d = if d = da then 0 else if d = db then 1 else 2 := fun d hdv => by
      simp only [fisherDartSlot, hdv, ← hi0, hrot0]
      rcases (hmem d).mp hdv with rfl | rfl | rfl
      · simp
      · simp [hi01.symm, hab.symm]
      · simp [hi02.symm, hi12.symm, hac.symm, hbc.symm]
    rw [hval d₁ rfl, hval d₂ hv.symm] at hslot
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
    all_goals first | rfl | simp [hab.symm, hac.symm, hbc.symm] at hslot
  · rintro ⟨j, r⟩
    obtain ⟨da, db, dc, hi0, hi1, hi2, hva, hvb, hvc, hab, hac, hbc, hrot0, _, _, _⟩ :=
      fisher_vertex_dart_cycle hG hrot (List.getElem_mem j.isLt)
    have hi01 : da.index ≠ db.index := fun heq => hab ((Dart.indexEquiv G).injective (Fin.ext heq))
    have hi02 : da.index ≠ dc.index := fun heq => hac ((Dart.indexEquiv G).injective (Fin.ext heq))
    have hi12 : db.index ≠ dc.index := fun heq => hbc ((Dart.indexEquiv G).injective (Fin.ext heq))
    fin_cases r
    · refine ⟨da, Prod.ext (Fin.ext ?_) ?_⟩
      · simp [hva, hG.1.idxOf_getElem j.val j.isLt]
      · simp [fisherDartSlot, hva, ← hi0]
    · refine ⟨db, Prod.ext (Fin.ext ?_) ?_⟩
      · simp [hvb, hG.1.idxOf_getElem j.val j.isLt]
      · simp only [fisherDartSlot, hvb, ← hi0, hrot0, hi01.symm, ↓reduceIte]; rfl
    · refine ⟨dc, Prod.ext (Fin.ext ?_) ?_⟩
      · simp [hvc, hG.1.idxOf_getElem j.val j.isLt]
      · simp only [fisherDartSlot, hvc, ← hi0, hrot0, hi02.symm, hi12.symm, ↓reduceIte]; rfl

/-- Expanding every degree-3 vertex into a triangle eliminates all self-loops! -/
theorem fisherExpandGraph_noLoop {G : Graph} {c : RotationCertificate}
    (hP : IsPlaneReg3 (G, c)) :
    ∀ e : Fin (fisherExpandGraph G c).edges.length,
      Dart.vertex (G := fisherExpandGraph G c) (e, false) ≠
        Dart.vertex (G := fisherExpandGraph G c) (e, true) := by
  have hrot : verifyRotation G c = true := ((verifyGenusZero_eq_true_iff G c).mp hP.2).1
  intro e
  rw [dart_vertex_eq_edges_fst, dart_vertex_eq_edges_snd]
  by_cases hlt : e.val < G.edges.length
  · have hF := fisherExpand_spoke_vertex (c := c) hP.1 (⟨e.val, hlt⟩, false)
    have hT := fisherExpand_spoke_vertex (c := c) hP.1 (⟨e.val, hlt⟩, true)
    rw [dart_vertex_eq_edges_fst] at hF
    rw [dart_vertex_eq_edges_snd] at hT
    intro heq
    have h1 : G.vertices.sum + 1 +
        3 * G.vertices.idxOf (Dart.vertex (G := G) (⟨e.val, hlt⟩, false)) +
        (fisherDartSlot G c (⟨e.val, hlt⟩, false)).val =
        G.vertices.sum + 1 + 3 * G.vertices.idxOf (Dart.vertex (G := G) (⟨e.val, hlt⟩, true)) +
        (fisherDartSlot G c (⟨e.val, hlt⟩, true)).val := by
      rw [← hF, ← hT]; exact heq
    have hpos : G.vertices.idxOf (Dart.vertex (G := G) (⟨e.val, hlt⟩, false)) =
        G.vertices.idxOf (Dart.vertex (G := G) (⟨e.val, hlt⟩, true)) := by omega
    have hslot : fisherDartSlot G c (⟨e.val, hlt⟩, false) =
        fisherDartSlot G c (⟨e.val, hlt⟩, true) := Fin.ext (by omega)
    have hdeq : ((⟨e.val, hlt⟩, false) : Dart G) = (⟨e.val, hlt⟩, true) :=
      (fisherDartMap_bijective hP.1 hrot).1 (Prod.ext (Fin.ext hpos) hslot)
    exact absurd (show false = true from congrArg Prod.snd hdeq) (by decide)
  · have hlen := fisherExpandGraph_edges_len G c
    set t := e.val - G.edges.length
    have ht : t < 3 * G.vertices.length := by omega
    have hj : t / 3 < G.vertices.length := by omega
    have hr : t % 3 < 3 := Nat.mod_lt t (by decide)
    have he_eq : G.edges.length + 3 * (t / 3) + t % 3 = e.val := by omega
    have hte := fisherExpand_tri_edge G c hj hr
    have hget : (fisherExpandGraph G c).edges[e.val] =
        (G.vertices.sum + 1 + 3 * (t / 3) + t % 3,
          G.vertices.sum + 1 + 3 * (t / 3) + (t % 3 + 1) % 3) := by
      simpa only [he_eq] using hte
    rw [hget]
    dsimp only
    rcases (show t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 by omega) with h | h | h <;> omega

/-- Canonical reference perfect matching `M_all` of `fisherExpandGraph G c`: all original spoke
edges `e < G.edges.length`. -/
def fisherAllSpokes {G : Graph} {c : RotationCertificate} (hP : IsPlaneReg3 (G, c)) :
    EdgePerfMatch (fisherExpandGraph G c) := by
  have hrot : verifyRotation G c = true := ((verifyGenusZero_eq_true_iff G c).mp hP.2).1
  refine ⟨Finset.univ.filter (fun e : Fin (fisherExpandGraph G c).edges.length =>
    e.val < G.edges.length), fun v hv => ?_⟩
  rw [fisherExpandGraph_vertices] at hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
  have ht' : t < 3 * G.vertices.length := List.mem_range.mp ht
  let j : Fin G.vertices.length := ⟨t / 3, by omega⟩
  let r : Fin 3 := ⟨t % 3, Nat.mod_lt t (by decide)⟩
  obtain ⟨d0, hd0⟩ := (fisherDartMap_bijective hP.1 hrot).2 (j, r)
  have hd0_lt : d0.1.val < (fisherExpandGraph G c).edges.length := by
    rw [fisherExpandGraph_edges_len]; have : d0.1.val < G.edges.length := d0.1.isLt; omega
  let d0' : Dart (fisherExpandGraph G c) := (⟨d0.1.val, hd0_lt⟩, d0.2)
  have hd0'_v : d0'.vertex = G.vertices.sum + 1 + t := by
    rw [fisherExpand_spoke_vertex hP.1 d0]
    have hj_eq : G.vertices.idxOf d0.vertex = j.val := congrArg (fun p => p.1.val) hd0
    have hr_eq : (fisherDartSlot G c d0).val = r.val := congrArg (fun p => p.2.val) hd0
    rw [hj_eq, hr_eq]; dsimp only [j, r]; omega
  rw [Finset.card_eq_one]
  refine ⟨d0', ?_⟩
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hlt, hdv⟩
    let dg : Dart G := (⟨d.1.val, hlt⟩, d.2)
    have hdg_v := fisherExpand_spoke_vertex (c := c) hP.1 dg
    have heq : G.vertices.sum + 1 + 3 * G.vertices.idxOf dg.vertex + (fisherDartSlot G c dg).val =
        G.vertices.sum + 1 + t := hdg_v.symm.trans hdv
    have hdg_map : (⟨G.vertices.idxOf dg.vertex, List.idxOf_lt_length_iff.mpr
        (RotationSystem.vertex_mem ((endpointsDeclared_iff G).mpr hP.1.2.1) dg)⟩,
        fisherDartSlot G c dg) = (j, r) :=
      Prod.ext (Fin.ext (by dsimp [j]; omega)) (Fin.ext (by dsimp [r]; omega))
    have hdg_eq : dg = d0 := (fisherDartMap_bijective hP.1 hrot).1 (hdg_map.trans hd0.symm)
    exact Prod.ext (Fin.ext (congrArg (fun x : Dart G => x.1.val) hdg_eq))
      (congrArg (fun x : Dart G => x.2) hdg_eq)
  · rintro rfl
    exact ⟨d0.1.isLt, hd0'_v⟩

theorem mem_fisherAllSpokes {G : Graph} {c : RotationCertificate} (hP : IsPlaneReg3 (G, c))
    (e : Fin (fisherExpandGraph G c).edges.length) :
    e ∈ (fisherAllSpokes hP).val ↔ e.val < G.edges.length := by
  simp [fisherAllSpokes]

/-! ### Polynomial-Time Computability of `fisherExpandGraph` and `fisherExpandCert` -/

theorem computableInPolyTime_fisherExpand :
    ComputableInPolyTime
      (fun p : Graph × RotationCertificate => (fisherExpandGraph p.1 p.2, fisherExpandCert p.1 p.2))
      encGraphRotationCertificate encGraphRotationCertificate := by
  let encIn := encGraphRotationCertificate
  have hG : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1) encIn encGraph :=
    ComputableInPolyTime.fst _ _
  have hC : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.2)
      encIn encRotationCertificate := ComputableInPolyTime.snd _ _
  have hVs := encGraph_vertices_polyTime hG
  have hEs := encGraph_edges_polyTime hG
  have hInc := incidenceVertices_polyTime' hG
  have hSucc := computableInPolyTime_successor.comp hC
  have hBase : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1.vertices.sum + 1)
      encIn encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_sum.comp hVs)
      (ComputableInPolyTime.const 1)
  have hNVu : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1.vertices.length)
      encIn encUnary := (ComputableInPolyTime.length encNat).comp hVs
  have hNV : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1.vertices.length)
      encIn encNat := ComputableInPolyTime.unary_to_binary.comp hNVu
  have hMEu : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1.edges.length)
      encIn encUnary := (ComputableInPolyTime.length (encPair encNat encNat)).comp hEs
  have hME : ComputableInPolyTime (fun p : Graph × RotationCertificate => p.1.edges.length)
      encIn encNat := ComputableInPolyTime.unary_to_binary.comp hMEu
  have h3NVu := ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hNVu)
  -- Helper: `posOf (xs, v) = xs.findIdx (fun u => decide (u = v))` in binary
  have hFindBin : ComputableInPolyTime
      (fun q : List ℕ × ℕ => q.1.findIdx (fun u => decide (u = q.2)))
      (encPair (encList encNat) encNat) encNat := by
    refine ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.findIdxWithInput (ComputableInPolyTime.fst _ _) ?_)
    exact ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.snd (encPair (encList encNat) encNat) encNat)
      ((ComputableInPolyTime.snd (encList encNat) encNat).comp (ComputableInPolyTime.fst _ _))
  -- 1. Expanded vertices
  have hOutVs : ComputableInPolyTime (fun p => (fisherExpandGraph p.1 p.2).vertices)
      encIn (encList encNat) := by
    have hMap : ComputableInPolyTime
        (fun p : Graph × RotationCertificate =>
          (List.range (3 * p.1.vertices.length)).map (fun t => p.1.vertices.sum + 1 + t))
        encIn (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' h3NVu) ?_
      exact ComputableInPolyTime.binary_add'
        (hBase.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    convert hMap using 1
    funext p; exact fisherExpandGraph_vertices p.1 p.2
  -- 2. Expanded spoke edges
  have hRep : ComputableInPolyTime
      (fun q : (Graph × RotationCertificate) × (ℕ × ℕ) =>
        let G := q.1.1; let c := q.1.2; let d := q.2.1; let old := q.2.2
        let pos := G.vertices.findIdx (fun u => decide (u = old))
        if pos < G.vertices.length then
          let i0 := G.incidenceVertices.findIdx (fun u => decide (u = old))
          let i1 := c.successor.getD i0 0
          G.vertices.sum + 1 + 3 * pos + (if d = i0 then 0 else if d = i1 then 1 else 2)
        else old)
      (encPair encIn (encPair encNat encNat)) encNat := by
    let encQ := encPair encIn (encPair encNat encNat)
    have hP : ComputableInPolyTime (fun q : (Graph × RotationCertificate) × (ℕ × ℕ) => q.1)
        encQ encIn := ComputableInPolyTime.fst _ _
    have hD : ComputableInPolyTime (fun q : (Graph × RotationCertificate) × (ℕ × ℕ) => q.2.1)
        encQ encNat := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hOld : ComputableInPolyTime (fun q : (Graph × RotationCertificate) × (ℕ × ℕ) => q.2.2)
        encQ encNat := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hPos := hFindBin.comp ((hVs.comp hP).prod hOld)
    have hLt := ComputableInPolyTime.binary_lt' hPos (hNV.comp hP)
    have hI0 := hFindBin.comp ((hInc.comp hP).prod hOld)
    have hI1 := listGetD_binary_encList (0 : ℕ) (hSucc.comp hP) hI0
    have hC0 : ComputableInPolyTime (fun _ : (Graph × RotationCertificate) × (ℕ × ℕ) => (0 : ℕ))
        encQ encNat := ComputableInPolyTime.const 0
    have hC1 : ComputableInPolyTime (fun _ : (Graph × RotationCertificate) × (ℕ × ℕ) => (1 : ℕ))
        encQ encNat := ComputableInPolyTime.const 1
    have hC2 : ComputableInPolyTime (fun _ : (Graph × RotationCertificate) × (ℕ × ℕ) => (2 : ℕ))
        encQ encNat := ComputableInPolyTime.const 2
    have hSlot := ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hD hI0) hC0
      (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hD hI1) hC1 hC2)
    have h3Pos := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 3).prod hPos)
    have hNew := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' (hBase.comp hP) h3Pos) hSlot
    convert ComputableInPolyTime.ite' hLt hNew hOld using 1
    funext q; simp
  have hSpokes : ComputableInPolyTime
      (fun p : Graph × RotationCertificate =>
        let G := p.1; let c := p.2
        let rep (d old : ℕ) : ℕ :=
          let pos := G.vertices.findIdx (fun u => decide (u = old))
          if pos < G.vertices.length then
            let i0 := G.incidenceVertices.findIdx (fun u => decide (u = old))
            let i1 := c.successor.getD i0 0
            G.vertices.sum + 1 + 3 * pos + (if d = i0 then 0 else if d = i1 then 1 else 2)
          else old
        G.edges.zipIdx.map fun q => (rep (2 * q.2) q.1.1, rep (2 * q.2 + 1) q.1.2))
      encIn (encList (encPair encNat encNat)) := by
    have hZip := (ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hEs
    refine ComputableInPolyTime.mapWithInput hZip ?_
    let encE := encPair encIn (encPair (encPair encNat encNat) encUnary)
    have hP : ComputableInPolyTime
        (fun q : (Graph × RotationCertificate) × ((ℕ × ℕ) × ℕ) => q.1) encE encIn :=
      ComputableInPolyTime.fst _ _
    have hE1 : ComputableInPolyTime
        (fun q : (Graph × RotationCertificate) × ((ℕ × ℕ) × ℕ) => q.2.1.1) encE encNat :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    have hE2 : ComputableInPolyTime
        (fun q : (Graph × RotationCertificate) × ((ℕ × ℕ) × ℕ) => q.2.1.2) encE encNat :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    have hIdx : ComputableInPolyTime
        (fun q : (Graph × RotationCertificate) × ((ℕ × ℕ) × ℕ) => q.2.2) encE encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have h2i := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hIdx)
    have h2ip1 := ComputableInPolyTime.binary_add' h2i (ComputableInPolyTime.const 1)
    exact (hRep.comp (hP.prod (h2i.prod hE1))).prod (hRep.comp (hP.prod (h2ip1.prod hE2)))
  have hTriEs : ComputableInPolyTime
      (fun p : Graph × RotationCertificate =>
        (List.range p.1.vertices.length).flatMap fun j =>
          [(p.1.vertices.sum + 1 + 3 * j, p.1.vertices.sum + 1 + 3 * j + 1),
           (p.1.vertices.sum + 1 + 3 * j + 1, p.1.vertices.sum + 1 + 3 * j + 2),
           (p.1.vertices.sum + 1 + 3 * j + 2, p.1.vertices.sum + 1 + 3 * j)])
      encIn (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hNVu) ?_
    let encJ := encPair encIn encUnary
    have hP : ComputableInPolyTime (fun q : (Graph × RotationCertificate) × ℕ => q.1) encJ encIn :=
      ComputableInPolyTime.fst _ _
    have hJ : ComputableInPolyTime (fun q : (Graph × RotationCertificate) × ℕ => q.2) encJ encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have h3J := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 3).prod hJ)
    have hv0 := ComputableInPolyTime.binary_add' (hBase.comp hP) h3J
    have hv1 := ComputableInPolyTime.binary_add' hv0 (ComputableInPolyTime.const 1)
    have hv2 := ComputableInPolyTime.binary_add' hv0 (ComputableInPolyTime.const 2)
    exact ComputableInPolyTime.cons' (hv0.prod hv1)
      (ComputableInPolyTime.cons' (hv1.prod hv2)
        (ComputableInPolyTime.cons' (hv2.prod hv0) (ComputableInPolyTime.const [])))
  have hOutG : ComputableInPolyTime (fun p => fisherExpandGraph p.1 p.2) encIn encGraph := by
    convert encGraph_mk_polyTime hOutVs (ComputableInPolyTime.listAppend' hSpokes hTriEs) using 1
    funext p; cases p with | mk G c =>
      change fisherExpandGraph G c = _
      unfold fisherExpandGraph fisherExpandPrefixGraph
      simp only [List.drop_length, List.nil_append]
  -- 3. Expanded certificate
  have hCertPref : ComputableInPolyTime
      (fun p : Graph × RotationCertificate =>
        let G := p.1; let c := p.2
        c.successor.zipIdx.map fun q =>
          let old := G.incidenceVertices.getD q.2 0
          let pos := G.vertices.findIdx (fun u => decide (u = old))
          if pos < G.vertices.length then
            let i0 := G.incidenceVertices.findIdx (fun u => decide (u = old))
            let i1 := c.successor.getD i0 0
            let m2 := 2 * G.edges.length + 6 * pos
            if q.2 = i0 then m2 else if q.2 = i1 then m2 + 2 else m2 + 4
          else q.1)
      encIn (encList encNat) := by
    have hZip := (ComputableInPolyTime.zipIdx encNat).comp hSucc
    refine ComputableInPolyTime.mapWithInput hZip ?_
    let encQ := encPair encIn (encPair encNat encUnary)
    have hP : ComputableInPolyTime (fun q : (Graph × RotationCertificate) × (ℕ × ℕ) => q.1)
        encQ encIn := ComputableInPolyTime.fst _ _
    have hVal : ComputableInPolyTime (fun q : (Graph × RotationCertificate) × (ℕ × ℕ) => q.2.1)
        encQ encNat := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hIdx : ComputableInPolyTime (fun q : (Graph × RotationCertificate) × (ℕ × ℕ) => q.2.2)
        encQ encNat := ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
    have hOld := listGetD_binary_encList (0 : ℕ) (hInc.comp hP) hIdx
    have hPos := hFindBin.comp ((hVs.comp hP).prod hOld)
    have hLt := ComputableInPolyTime.binary_lt' hPos (hNV.comp hP)
    have hI0 := hFindBin.comp ((hInc.comp hP).prod hOld)
    have hI1 := listGetD_binary_encList (0 : ℕ) (hSucc.comp hP) hI0
    have h2M := ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const 2).prod (hME.comp hP))
    have h6Pos := ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const 6).prod hPos)
    have hM2 := ComputableInPolyTime.binary_add' h2M h6Pos
    have hM2p2 := ComputableInPolyTime.binary_add' hM2 (ComputableInPolyTime.const 2)
    have hM2p4 := ComputableInPolyTime.binary_add' hM2 (ComputableInPolyTime.const 4)
    have hNew := ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hIdx hI0) hM2
      (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hIdx hI1) hM2p2 hM2p4)
    convert ComputableInPolyTime.ite' hLt hNew hVal using 1
    funext q; simp
  have hCertTri : ComputableInPolyTime
      (fun p : Graph × RotationCertificate =>
        let G := p.1; let c := p.2
        (List.range G.vertices.length).flatMap fun j =>
          let v := G.vertices.getD j 0
          let i0 := G.incidenceVertices.findIdx (fun u => decide (u = v))
          let i1 := c.successor.getD i0 0
          let i2 := c.successor.getD i1 0
          let m2 := 2 * G.edges.length + 6 * j
          [m2 + 5, i1, m2 + 1, i2, m2 + 3, i0])
      encIn (encList encNat) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hNVu) ?_
    let encJ := encPair encIn encUnary
    have hP : ComputableInPolyTime (fun q : (Graph × RotationCertificate) × ℕ => q.1) encJ encIn :=
      ComputableInPolyTime.fst _ _
    have hJ : ComputableInPolyTime (fun q : (Graph × RotationCertificate) × ℕ => q.2) encJ encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _)
    have hV := listGetD_binary_encList (0 : ℕ) (hVs.comp hP) hJ
    have hI0 := hFindBin.comp ((hInc.comp hP).prod hV)
    have hI1 := listGetD_binary_encList (0 : ℕ) (hSucc.comp hP) hI0
    have hI2 := listGetD_binary_encList (0 : ℕ) (hSucc.comp hP) hI1
    have h2M := ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const 2).prod (hME.comp hP))
    have h6J := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 6).prod hJ)
    have hM2 := ComputableInPolyTime.binary_add' h2M h6J
    have hp1 := ComputableInPolyTime.binary_add' hM2 (ComputableInPolyTime.const 1)
    have hp3 := ComputableInPolyTime.binary_add' hM2 (ComputableInPolyTime.const 3)
    have hp5 := ComputableInPolyTime.binary_add' hM2 (ComputableInPolyTime.const 5)
    exact ComputableInPolyTime.cons' hp5
      (ComputableInPolyTime.cons' hI1
        (ComputableInPolyTime.cons' hp1
          (ComputableInPolyTime.cons' hI2
            (ComputableInPolyTime.cons' hp3
              (ComputableInPolyTime.cons' hI0 (ComputableInPolyTime.const []))))))
  have hOutC : ComputableInPolyTime (fun p => fisherExpandCert p.1 p.2)
      encIn encRotationCertificate :=
    encRotationCertificate_mk_polyTime (ComputableInPolyTime.listAppend' hCertPref hCertTri)
  exact hOutG.prod hOutC

end Papers.arxiv_1001_0464
