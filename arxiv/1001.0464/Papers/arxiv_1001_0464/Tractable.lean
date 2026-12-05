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

public import Papers.arxiv_1001_0464.AlgebraicLemmas
public import Papers.arxiv_1001_0464.BSSAlgo
public import Papers.arxiv_1001_0464.BSSTrans
public import Papers.arxiv_1001_0464.FKT
public import Papers.arxiv_1001_0464.HolantDefs
public import Papers.arxiv_1001_0464.TractableGauss

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Tractability Theorems for `Hol(a, b)` and Planar `Hol(a, b)`

Formalizes all polynomial-time tractable categories of Kowalczyk and Cai (`arXiv:1001.0464`,
Section 4):

1. **Category 1 (`X = a * b = 1`)**: rank-1 factorization `hol3Raw a 1 b G = a^|E| (1 + b³)^|V|`.
2. **Category 2 (`X = Y = 0`, i.e., `a = b = 0`)**: polynomial-time BFS 2-coloring counting
   `2^{#components}` on bipartite 3-regular multigraphs and `0` otherwise.
3. **Category 3 (`X = -1`, `Y ∈ {0, ±2i}`)**: `Corollary neatLittleTrick`
   (`Kowalczyk.tex:974-990`) via `Lemma transform` (`hol3_eq_of_XY_eq`) and the mod-4 quadratic
   Gauss-sum elimination algorithms for `Hol(1, -1)`, `Hol(i, i)`, and `Hol(-i, -i)`.
4. **Category 4 (`4 X³ = Y²`, planar)**: reduction to `Hol(c, c)` (`c = (b/a)² a`) and the
   planar FKT algorithm (`hol3Plane_diag_polyTime`).

## Main results

* `Papers.«arxiv-1001.0464».corollary_neatLittleTrick` (`Kowalczyk.tex:974-990`).
* `Papers.«arxiv-1001.0464».theorem_tractable_general` & `theorem_tractable_planar`
  (`Kowalczyk.tex:995-1004`).
-/

public section

namespace Papers.arxiv_1001_0464

open Cslib.Complexity Cslib.Complexity.Graph Turing.MultiTapeTM
open scoped BigOperators

/-! ### Planar Restriction Helper -/

/-- Any polynomial-time algorithm for general `hol3 a b` immediately yields a polynomial-time
algorithm for planar `hol3Plane a b` by validating `isPlaneReg3Bool` and querying `p.1`. -/
theorem bssPolyTime_hol3Plane_of_hol3 {a b : ℂ} (h : BSSPolyTime ℂ encGraph (hol3 a b)) :
    BSSPolyTime ℂ encGraphRotationCertificate (hol3Plane a b) := by
  have hRed : BSSOracleReducible ℂ encGraphRotationCertificate encGraph
      (hol3Plane a b) (hol3 a b) := by
    refine BSSOracleReducible.of_scaled_const_prod_query [] isPlaneReg3Bool
      (fun _ => []) Prod.fst computableInPolyTime_isPlaneReg3Bool (ComputableInPolyTime.const [])
      (ComputableInPolyTime.fst encGraph encRotationCertificate) (fun _ _ _ hmem => nomatch hmem)
      fun p => ?_
    dsimp only [List.foldl_nil, one_mul]
    by_cases hp : IsPlaneReg3 p
    · have hb : isPlaneReg3Bool p = true := (isPlaneReg3Bool_eq_true_iff p).mpr hp
      rw [hol3Plane_of_isPlaneReg3 hp, hol3_of_isReg3Graph hp.1, ite_eq_left hb, one_mul]
    · have hb : isPlaneReg3Bool p = false :=
        Bool.eq_false_iff.mpr fun h' => hp ((isPlaneReg3Bool_eq_true_iff p).mp h')
      rw [hol3Plane_of_not_isPlaneReg3 hp, ite_eq_right (by simp [hb])]
  exact hRed.comp_polyTime h

/-! ### Category 1: Degenerate Signatures (`a * b = 1`) -/

private theorem hol3Raw_eq_of_mul_eq_one {a b : ℂ} (hab : a * b = 1) {G : Graph}
    (hG : IsReg3Graph G) :
    hol3Raw a 1 b G = a ^ G.edges.length * (1 + b ^ 3) ^ G.vertices.length := by
  have hwt : ∀ x y : Bool, edgeWeight a 1 b x y = a * (if x then b else 1) * (if y then b else 1) :=
    fun x y => by cases x <;> cases y <;> simp [hab]
  have hterm : ∀ σ : Fin G.vertices.length → Bool,
      (∏ e : Fin G.edges.length,
        edgeWeight a 1 b (assignAt G σ G.edges[e.val].1) (assignAt G σ G.edges[e.val].2)) =
      a ^ G.edges.length * ∏ v : Fin G.vertices.length, if σ v then b ^ 3 else 1 := by
    intro σ
    simp_rw [hwt]
    have hsplit : (∏ e : Fin G.edges.length,
        a * (if assignAt G σ G.edges[e.val].1 then b else 1) *
          (if assignAt G σ G.edges[e.val].2 then b else 1)) =
        a ^ G.edges.length *
          ∏ d : Dart G, if assignAt G σ d.vertex then b else 1 := by
      have ha : a ^ G.edges.length = ∏ _e : Fin G.edges.length, a := by simp
      rw [ha, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [Fintype.prod_bool]
      have hF : Dart.vertex (G := G) (e, false) = G.edges[e.val].1 := by
        simp [Dart.vertex, Graph.edgeEndpoint]
      have hT : Dart.vertex (G := G) (e, true) = G.edges[e.val].2 := by
        simp [Dart.vertex, Graph.edgeEndpoint]
      rw [hF, hT]; ring
    rw [hsplit]
    congr 1
    -- Partition `Dart G` by vertex `v : Fin G.vertices.length` (each vertex has degree 3)
    have hdisj : (↑(Finset.univ : Finset (Fin G.vertices.length)) :
        Set (Fin G.vertices.length)).PairwiseDisjoint
        (fun v => Finset.univ.filter fun d : Dart G => d.vertex = G.vertices[v.val]) := by
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro d h1 h2
      have hv1 := (Finset.mem_filter.mp h1).2
      have hv2 := (Finset.mem_filter.mp h2).2
      exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hG.1).mp (hv1.symm.trans hv2)))
    have hbi : Finset.univ.biUnion
        (fun v : Fin G.vertices.length =>
          Finset.univ.filter fun d : Dart G => d.vertex = G.vertices[v.val]) = Finset.univ := by
      ext d
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      have hdv : d.vertex ∈ G.vertices := by
        rcases d with ⟨⟨i, hi⟩, side⟩
        have he := hG.2.1 G.edges[i] (List.getElem_mem hi)
        cases side
        · rw [Dart.vertex, Graph.edgeEndpoint, List.getD_eq_getElem _ _ hi]; exact he.1
        · rw [Dart.vertex, Graph.edgeEndpoint, List.getD_eq_getElem _ _ hi]; exact he.2
      obtain ⟨k, hk, hvk⟩ := List.mem_iff_getElem.mp hdv
      exact ⟨⟨k, hk⟩, hvk.symm⟩
    have hcard : ∀ v : Fin G.vertices.length,
        (Finset.univ.filter fun d : Dart G => d.vertex = G.vertices[v.val]).card = 3 := by
      intro v
      rw [Finset.card_filter, Fintype.sum_prod_type]
      have hsum : ∀ es : List (ℕ × ℕ),
          (∑ i : Fin es.length, ((if es[i.val].1 = G.vertices[v.val] then 1 else 0) +
            (if es[i.val].2 = G.vertices[v.val] then 1 else 0))) =
          (es.map fun e => (if e.1 = G.vertices[v.val] then 1 else 0) +
            (if e.2 = G.vertices[v.val] then 1 else 0)).sum := by
        intro es
        induction es with
        | nil => simp
        | cons e es ih =>
            simp only [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons,
              Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, ih]
            rfl
      have hdeg := hG.2.2 G.vertices[v.val] (List.getElem_mem v.isLt)
      rw [← hdeg, vertDeg_eq_sum_edges, ← hsum G.edges]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Fintype.sum_bool, add_comm]
      simp [Dart.vertex, Graph.edgeEndpoint]
    rw [← hbi, Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hconst : (∏ d ∈ Finset.univ.filter (fun d : Dart G => d.vertex = G.vertices[v.val]),
        if assignAt G σ d.vertex then b else (1 : ℂ)) =
        ∏ _d ∈ Finset.univ.filter (fun d : Dart G => d.vertex = G.vertices[v.val]),
          if σ v then b else 1 := by
      refine Finset.prod_congr rfl fun d hd => ?_
      rw [(Finset.mem_filter.mp hd).2, assignAt_getElem G hG.1]
    rw [hconst, Finset.prod_const, hcard v]
    cases σ v <;> simp
  rw [hol3Raw_eq_sum]
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hsum := (Fintype.prod_sum (fun (_v : Fin G.vertices.length) (c : Bool) =>
    if c then b ^ 3 else (1 : ℂ))).symm
  rw [hsum]
  have h1 : (∑ c : Bool, if c then b ^ 3 else (1 : ℂ)) = 1 + b ^ 3 := by
    rw [Fintype.sum_bool]; simp [add_comm]
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Category 1 (`X = a * b = 1`)**: `hol3 a b` is in `BSSPolyTime`. -/
theorem bssPolyTime_hol3_cat1 {a b : ℂ} (hab : a * b = 1) :
    BSSPolyTime ℂ encGraph (hol3 a b) := by
  let cs : List ℂ := [a, 1 + b ^ 3]
  let idxList (G : Graph) : List ℕ :=
    List.replicate G.edges.length 0 ++ List.replicate G.vertices.length 1
  have hVs := encGraph_vertices_polyTime (ComputableInPolyTime.id' (encIn := encGraph))
  have hEs := encGraph_edges_polyTime (ComputableInPolyTime.id' (encIn := encGraph))
  have hVlen := (ComputableInPolyTime.length encNat).comp hVs
  have hElen := (ComputableInPolyTime.length (encPair encNat encNat)).comp hEs
  have hIdx : ComputableInPolyTime idxList encGraph (encList encNat) :=
    ComputableInPolyTime.listAppend'
      (ComputableInPolyTime.replicate hElen (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.replicate hVlen (ComputableInPolyTime.const 1))
  have hBound : ∀ G, isReg3GraphBool G = true → ∀ i ∈ idxList G, i < cs.length := by
    intro G _ i hi
    rcases List.mem_append.mp hi with h1 | h2
    · rw [List.eq_of_mem_replicate h1]; simp [cs]
    · rw [List.eq_of_mem_replicate h2]; simp [cs]
  have hPoly := BSSPolyTime.of_polyTime_const_prod cs isReg3GraphBool idxList
    computableInPolyTime_isReg3GraphBool hIdx hBound
  suffices hEq : (fun G => if isReg3GraphBool G = true then
      (idxList G).foldl (fun acc i => acc * cs.getD i 0) 1 else 0) = hol3 a b from hEq ▸ hPoly
  funext G
  have hfold : ∀ (l : List ℕ) (init : ℂ),
      l.foldl (fun acc i => acc * cs.getD i 0) init = init * (l.map fun i => cs.getD i 0).prod := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih]; ring
  by_cases hG : IsReg3Graph G
  · have hb : isReg3GraphBool G = true := (isReg3GraphBool_eq_true_iff G).mpr hG
    rw [hol3_of_isReg3Graph hG, hol3Raw_eq_of_mul_eq_one hab hG, ite_eq_left hb, hfold]
    simp [idxList, cs]
  · have hb : isReg3GraphBool G = false :=
      Bool.eq_false_iff.mpr fun h => hG ((isReg3GraphBool_eq_true_iff G).mp h)
    simp [hol3_of_not_isReg3Graph hG, hb]

/-! ### Category 2: Proper 2-Colorings (`a = 0 ∧ b = 0`) -/

/-- Map graph edges to vertex-index pairs `(uIdx, vIdx)` using `findIdx`. -/
@[expose] def edgesIdx (G : Graph) : List (ℕ × ℕ) :=
  G.edges.map fun e =>
    (G.vertices.findIdx fun u => decide (u = e.1), G.vertices.findIdx fun u => decide (u = e.2))

/-- One vertex color update from incident colored neighbors during BFS relaxation. -/
@[expose] def relaxVertColor (es : List (ℕ × ℕ)) (cols : List (Bool × Bool)) (v : ℕ)
    (st : Bool × Bool) : Bool × Bool :=
  if st.1 then st
  else es.foldl (fun acc e =>
    if acc.1 then acc
    else if decide (e.1 = v) && (cols.getD e.2 (false, false)).1 then
      (true, !(cols.getD e.2 (false, false)).2)
    else if decide (e.2 = v) && (cols.getD e.1 (false, false)).1 then
      (true, !(cols.getD e.1 (false, false)).2)
    else acc) st

/-- One parallel BFS 2-coloring relaxation pass over all vertices. -/
@[expose] def relaxColorStep (es : List (ℕ × ℕ)) (cols : List (Bool × Bool)) :
    List (Bool × Bool) :=
  cols.zipIdx.map fun q => relaxVertColor es cols q.2 q.1

/-- Seed vertex `seed` as a new connected component if uncolored, then relax `n` times. -/
@[expose] def twoColorOuterStep (n : ℕ) (es : List (ℕ × ℕ))
    (st : List (Bool × Bool) × ℕ) (seed : ℕ) : List (Bool × Bool) × ℕ :=
  if (st.1.getD seed (false, false)).1 then st
  else
    let seeded := st.1.zipIdx.map fun q => if q.2 = seed then (true, false) else q.1
    ((relaxColorStep es)^[n] seeded, st.2 + 1)

/-- Full polynomial-time 2-coloring & connected-component counter on `G`. -/
@[expose] def twoColorRun (G : Graph) : List (Bool × Bool) × ℕ :=
  let n := G.vertices.length
  let es := edgesIdx G
  (List.range n).foldl (twoColorOuterStep n es) (List.replicate n (false, false), 0)

/-- Check that every indexed edge has differently colored endpoints. -/
@[expose] def isProperTwoColor (es : List (ℕ × ℕ)) (cols : List (Bool × Bool)) : Bool :=
  es.all fun e => (cols.getD e.1 (false, false)).2 != (cols.getD e.2 (false, false)).2

private theorem relaxVertColor_of_colored (es : List (ℕ × ℕ)) (cols : List (Bool × Bool))
    (v : ℕ) (st : Bool × Bool) (h : st.1 = true) :
    relaxVertColor es cols v st = st := by
  simp [relaxVertColor, h]

private theorem relaxVertColor_spec (es : List (ℕ × ℕ)) (cols : List (Bool × Bool))
    (v : ℕ) (st : Bool × Bool) (hF : st.1 = false) :
    ((relaxVertColor es cols v st).1 = false ∧
      ∀ e ∈ es, (e.1 = v → (cols.getD e.2 (false, false)).1 = false) ∧
        (e.2 = v → (cols.getD e.1 (false, false)).1 = false)) ∨
    (∃ e ∈ es,
      (e.1 = v ∧ (cols.getD e.2 (false, false)).1 = true ∧
        relaxVertColor es cols v st = (true, !(cols.getD e.2 (false, false)).2)) ∨
      (e.2 = v ∧ (cols.getD e.1 (false, false)).1 = true ∧
        relaxVertColor es cols v st = (true, !(cols.getD e.1 (false, false)).2))) := by
  simp only [relaxVertColor, hF, Bool.false_eq_true, ↓reduceIte]
  have hgen : ∀ (l : List (ℕ × ℕ)) (acc : Bool × Bool),
      (acc.1 = true →
        l.foldl (fun acc e =>
          if acc.1 then acc
          else if decide (e.1 = v) && (cols.getD e.2 (false, false)).1 then
            (true, !(cols.getD e.2 (false, false)).2)
          else if decide (e.2 = v) && (cols.getD e.1 (false, false)).1 then
            (true, !(cols.getD e.1 (false, false)).2)
          else acc) acc = acc) ∧
      (acc.1 = false →
        ((l.foldl (fun acc e =>
            if acc.1 then acc
            else if decide (e.1 = v) && (cols.getD e.2 (false, false)).1 then
              (true, !(cols.getD e.2 (false, false)).2)
            else if decide (e.2 = v) && (cols.getD e.1 (false, false)).1 then
              (true, !(cols.getD e.1 (false, false)).2)
            else acc) acc).1 = false ∧
          ∀ e ∈ l, (e.1 = v → (cols.getD e.2 (false, false)).1 = false) ∧
            (e.2 = v → (cols.getD e.1 (false, false)).1 = false)) ∨
        (∃ e ∈ l,
          (e.1 = v ∧ (cols.getD e.2 (false, false)).1 = true ∧
            l.foldl (fun acc e =>
              if acc.1 then acc
              else if decide (e.1 = v) && (cols.getD e.2 (false, false)).1 then
                (true, !(cols.getD e.2 (false, false)).2)
              else if decide (e.2 = v) && (cols.getD e.1 (false, false)).1 then
                (true, !(cols.getD e.1 (false, false)).2)
              else acc) acc = (true, !(cols.getD e.2 (false, false)).2)) ∨
          (e.2 = v ∧ (cols.getD e.1 (false, false)).1 = true ∧
            l.foldl (fun acc e =>
              if acc.1 then acc
              else if decide (e.1 = v) && (cols.getD e.2 (false, false)).1 then
                (true, !(cols.getD e.2 (false, false)).2)
              else if decide (e.2 = v) && (cols.getD e.1 (false, false)).1 then
                (true, !(cols.getD e.1 (false, false)).2)
              else acc) acc = (true, !(cols.getD e.1 (false, false)).2)))) := by
    intro l
    induction l with
    | nil =>
        intro acc; exact ⟨fun _ => rfl, fun h => Or.inl ⟨h, fun _ hm => nomatch hm⟩⟩
    | cons e ls ih =>
        intro acc
        constructor
        · intro hT
          simp only [List.foldl_cons, hT, ↓reduceIte]
          exact (ih acc).1 hT
        · intro hF'
          simp only [List.foldl_cons, hF', Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : e.1 = v ∧ (cols.getD e.2 (false, false)).1 = true
          · have hc1 : (decide (e.1 = v) && (cols.getD e.2 (false, false)).1) = true := by
              rw [decide_eq_true h1.1, h1.2]; rfl
            rw [ite_eq_left hc1, (ih _).1 rfl]
            exact Or.inr ⟨e, List.mem_cons_self, Or.inl ⟨h1.1, h1.2, rfl⟩⟩
          · have hc1 : (decide (e.1 = v) && (cols.getD e.2 (false, false)).1) = false := by
              rw [Bool.and_eq_false_iff]; by_cases ha : e.1 = v
              · right; exact Bool.eq_false_iff.mpr fun hb => h1 ⟨ha, hb⟩
              · left; simp [ha]
            rw [ite_eq_right (by rw [hc1]; decide)]
            by_cases h2 : e.2 = v ∧ (cols.getD e.1 (false, false)).1 = true
            · have hc2 : (decide (e.2 = v) && (cols.getD e.1 (false, false)).1) = true := by
                rw [decide_eq_true h2.1, h2.2]; rfl
              rw [ite_eq_left hc2, (ih _).1 rfl]
              exact Or.inr ⟨e, List.mem_cons_self, Or.inr ⟨h2.1, h2.2, rfl⟩⟩
            · have hc2 : (decide (e.2 = v) && (cols.getD e.1 (false, false)).1) = false := by
                rw [Bool.and_eq_false_iff]; by_cases ha : e.2 = v
                · right; exact Bool.eq_false_iff.mpr fun hb => h2 ⟨ha, hb⟩
                · left; simp [ha]
              rw [ite_eq_right (by rw [hc2]; decide)]
              rcases (ih acc).2 hF' with ⟨hres, hall⟩ | ⟨e', he', hor⟩
              · left
                refine ⟨hres, fun e0 he0 => ?_⟩
                rcases List.mem_cons.mp he0 with rfl | hmem
                · exact ⟨fun ha => Bool.eq_false_iff.mpr fun hb => h1 ⟨ha, hb⟩,
                    fun ha => Bool.eq_false_iff.mpr fun hb => h2 ⟨ha, hb⟩⟩
                · exact hall e0 hmem
              · exact Or.inr ⟨e', List.mem_cons_of_mem e he', hor⟩
  exact (hgen es st).2 hF

private theorem relaxColorStep_length (es : List (ℕ × ℕ)) (cols : List (Bool × Bool)) :
    (relaxColorStep es cols).length = cols.length := by
  simp [relaxColorStep]

private theorem relaxColorStep_getD (es : List (ℕ × ℕ)) (cols : List (Bool × Bool))
    {v : ℕ} (hv : v < cols.length) :
    (relaxColorStep es cols).getD v (false, false) =
      relaxVertColor es cols v (cols.getD v (false, false)) := by
  rw [List.getD_eq_getElem _ _ (by rw [relaxColorStep_length]; exact hv),
    List.getD_eq_getElem _ _ hv]
  simp [relaxColorStep]

private theorem relaxColorStep_iter_closed {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {cols : List (Bool × Bool)} (hlen : cols.length = n) :
    let cols' := (relaxColorStep es)^[n] cols
    cols'.length = n ∧
      ∀ e ∈ es, (cols'.getD e.1 (false, false)).1 = (cols'.getD e.2 (false, false)).1 := by
  have hlen_k : ∀ k, ((relaxColorStep es)^[k] cols).length = n := by
    intro k; induction k with
    | zero => exact hlen
    | succ k ih => rw [Function.iterate_succ_apply', relaxColorStep_length, ih]
  have hmono : ∀ (cs : List (Bool × Bool)) (v : ℕ), v < cs.length →
      (cs.getD v (false, false)).1 = true →
      ((relaxColorStep es cs).getD v (false, false)) = cs.getD v (false, false) := by
    intro cs v hv hT
    rw [relaxColorStep_getD es cs hv, relaxVertColor_of_colored _ _ _ _ hT]
  let cnt (cs : List (Bool × Bool)) : ℕ :=
    (Finset.univ.filter fun v : Fin n => (cs.getD v.val (false, false)).1 = true).card
  have hcnt_le : ∀ cs, cnt cs ≤ n := fun cs =>
    (Finset.card_filter_le _ _).trans (by simp)
  have hstep_cnt : ∀ cs : List (Bool × Bool), cs.length = n →
      (∀ e ∈ es, (cs.getD e.1 (false, false)).1 = (cs.getD e.2 (false, false)).1) ∨
        cnt cs + 1 ≤ cnt (relaxColorStep es cs) := by
    intro cs hcs
    by_cases hcl : ∀ e ∈ es, (cs.getD e.1 (false, false)).1 = (cs.getD e.2 (false, false)).1
    · exact Or.inl hcl
    · right
      push Not at hcl
      obtain ⟨e, he, hne⟩ := hcl
      have heLt := hes e he
      have hsub : (Finset.univ.filter fun v : Fin n => (cs.getD v.val (false, false)).1 = true) ⊆
          (Finset.univ.filter fun v : Fin n =>
            ((relaxColorStep es cs).getD v.val (false, false)).1 = true) := by
        intro v hv
        have hT := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [hmono cs v.val (by omega) hT]; exact hT⟩
      have hexNew : ∃ v0 : Fin n, (cs.getD v0.val (false, false)).1 = false ∧
          ((relaxColorStep es cs).getD v0.val (false, false)).1 = true := by
        cases h1 : (cs.getD e.1 (false, false)).1 <;> cases h2 : (cs.getD e.2 (false, false)).1
        · exact absurd (h1.trans h2.symm) hne
        · refine ⟨⟨e.1, heLt.1⟩, h1, ?_⟩
          rw [relaxColorStep_getD es cs (by omega)]
          rcases relaxVertColor_spec es cs e.1 _ h1 with
            ⟨_, hall⟩ | ⟨_, _, ⟨_, _, heq⟩ | ⟨_, _, heq⟩⟩
          · exact absurd (h2.symm.trans ((hall e he).1 rfl)) (by decide)
          · rw [heq]
          · rw [heq]
        · refine ⟨⟨e.2, heLt.2⟩, h2, ?_⟩
          rw [relaxColorStep_getD es cs (by omega)]
          rcases relaxVertColor_spec es cs e.2 _ h2 with
            ⟨_, hall⟩ | ⟨_, _, ⟨_, _, heq⟩ | ⟨_, _, heq⟩⟩
          · exact absurd (h1.symm.trans ((hall e he).2 rfl)) (by decide)
          · rw [heq]
          · rw [heq]
        · exact absurd (h1.trans h2.symm) hne
      obtain ⟨v0, hv0F, hv0T⟩ := hexNew
      have hssub : (Finset.univ.filter fun v : Fin n => (cs.getD v.val (false, false)).1 = true) ⊂
          (Finset.univ.filter fun v : Fin n =>
            ((relaxColorStep es cs).getD v.val (false, false)).1 = true) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
          have hm : v0 ∈ Finset.univ.filter (fun v : Fin n =>
              (cs.getD v.val (false, false)).1 = true) :=
            heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0T⟩
          exact absurd (hv0F.symm.trans (Finset.mem_filter.mp hm).2) (by decide)⟩
      exact Finset.card_lt_card hssub
  have hfix_of_closed : ∀ cs : List (Bool × Bool), cs.length = n →
      (∀ e ∈ es, (cs.getD e.1 (false, false)).1 = (cs.getD e.2 (false, false)).1) →
      relaxColorStep es cs = cs := by
    intro cs hcs hcl
    apply List.ext_getElem
    · rw [relaxColorStep_length]
    · intro v hv _
      have hv' : v < cs.length := by rwa [relaxColorStep_length] at hv
      rw [← List.getD_eq_getElem _ (false, false) hv, relaxColorStep_getD es cs hv',
        ← List.getD_eq_getElem _ (false, false) hv']
      cases hcv : (cs.getD v (false, false)).1
      · rcases relaxVertColor_spec es cs v _ hcv with ⟨_, _⟩ | ⟨e, he, ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩⟩
        · have hunch : ∀ (l : List (ℕ × ℕ)) (acc : Bool × Bool), acc.1 = false →
              (∀ e ∈ l, (e.1 = v → (cs.getD e.2 (false, false)).1 = false) ∧
                (e.2 = v → (cs.getD e.1 (false, false)).1 = false)) →
              l.foldl (fun acc e =>
                if acc.1 then acc
                else if decide (e.1 = v) && (cs.getD e.2 (false, false)).1 then
                  (true, !(cs.getD e.2 (false, false)).2)
                else if decide (e.2 = v) && (cs.getD e.1 (false, false)).1 then
                  (true, !(cs.getD e.1 (false, false)).2)
                else acc) acc = acc := by
            intro l
            induction l with
            | nil => intro acc _ _; rfl
            | cons e ls ih =>
                intro acc hF hall
                have he := hall e List.mem_cons_self
                have hc1 : (decide (e.1 = v) && (cs.getD e.2 (false, false)).1) = false := by
                  by_cases h : e.1 = v
                  · rw [decide_eq_true h, he.1 h]; rfl
                  · simp [h]
                have hc2 : (decide (e.2 = v) && (cs.getD e.1 (false, false)).1) = false := by
                  by_cases h : e.2 = v
                  · rw [decide_eq_true h, he.2 h]; rfl
                  · simp [h]
                simp only [List.foldl_cons, hF, Bool.false_eq_true, ↓reduceIte, hc1, hc2]
                exact ih acc hF (fun e' he' => hall e' (List.mem_cons_of_mem e he'))
          simp only [relaxVertColor, hcv, Bool.false_eq_true, ↓reduceIte]
          exact hunch es _ hcv (fun e he =>
            ⟨fun h1 => by rw [← hcl e he, h1]; exact hcv,
             fun h2 => by rw [hcl e he, h2]; exact hcv⟩)
        · exact absurd (hcv.symm.trans ((h1 ▸ hcl e he).trans h2)) (by decide)
        · exact absurd (hcv.symm.trans ((h1 ▸ (hcl e he).symm).trans h2)) (by decide)
      · exact relaxVertColor_of_colored es cs v _ hcv
  refine ⟨hlen_k n, ?_⟩
  -- Either some step k ≤ n is closed (fixed forever) or cnt increases n times from ≥ 0
  by_contra hnot
  have hall_inc : ∀ k < n, cnt ((relaxColorStep es)^[k] cols) + 1 ≤
      cnt ((relaxColorStep es)^[k + 1] cols) := by
    intro k hk
    rcases hstep_cnt _ (hlen_k k) with hcl | hinc
    · exfalso
      have hfix : ∀ t, (relaxColorStep es)^[t] ((relaxColorStep es)^[k] cols) =
          (relaxColorStep es)^[k] cols := fun t => by
        induction t with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply', iht, hfix_of_closed _ (hlen_k k) hcl]
      have hsame : (relaxColorStep es)^[n] cols = (relaxColorStep es)^[k] cols := by
        have hsub : n = (n - k) + k := by omega
        conv_lhs => rw [hsub, Function.iterate_add_apply]
        exact hfix (n - k)
      exact hnot (hsame ▸ hcl)
    · simpa only [Function.iterate_succ_apply'] using hinc
  have hge : ∀ k ≤ n, cnt cols + k ≤ cnt ((relaxColorStep es)^[k] cols) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hall_inc k (by omega)
        omega
  have hgeN := hge n le_rfl
  have hleN := hcnt_le ((relaxColorStep es)^[n] cols)
  -- Since `hnot`, at step `n` there is an edge with one colored and one uncolored endpoint,
  -- so `cnt ((relaxColorStep es)^[n] cols) < n`!
  push Not at hnot
  obtain ⟨e, he, hne⟩ := hnot
  have heLt := hes e he
  have hltN : cnt ((relaxColorStep es)^[n] cols) < n := by
    have hexF : ∃ v0 : Fin n,
        (((relaxColorStep es)^[n] cols).getD v0.val (false, false)).1 = false := by
      cases h1 : (((relaxColorStep es)^[n] cols).getD e.1 (false, false)).1
      · exact ⟨⟨e.1, heLt.1⟩, h1⟩
      · cases h2 : (((relaxColorStep es)^[n] cols).getD e.2 (false, false)).1
        · exact ⟨⟨e.2, heLt.2⟩, h2⟩
        · exact absurd (h1.trans h2.symm) hne
    obtain ⟨v0, hv0⟩ := hexF
    have hss : (Finset.univ.filter fun v : Fin n =>
        (((relaxColorStep es)^[n] cols).getD v.val (false, false)).1 = true) ⊂ Finset.univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => by
        have hm : v0 ∈ Finset.univ.filter (fun v : Fin n =>
            (((relaxColorStep es)^[n] cols).getD v.val (false, false)).1 = true) :=
          heq.symm ▸ Finset.mem_univ v0
        exact absurd (hv0.symm.trans (Finset.mem_filter.mp hm).2) (by decide)⟩
    simpa [cnt] using Finset.card_lt_card hss
  omega

private theorem hol3Raw_zero_zero_eq {G : Graph} (hG : IsReg3Graph G) :
    let res := twoColorRun G
    hol3Raw 0 1 0 G =
      if isProperTwoColor (edgesIdx G) res.1 then (2 : ℂ) ^ res.2 else 0 := by
  let n := G.vertices.length
  let es := edgesIdx G
  have hes_lt : ∀ e ∈ es, e.1 < n ∧ e.2 < n := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    have hend := hG.2.1 e₀ he₀
    have h1 : G.vertices.findIdx (fun u => decide (u = e₀.1)) < n :=
      List.findIdx_lt_length_of_exists ⟨e₀.1, hend.1, by simp⟩
    have h2 : G.vertices.findIdx (fun u => decide (u = e₀.2)) < n :=
      List.findIdx_lt_length_of_exists ⟨e₀.2, hend.2, by simp⟩
    exact ⟨h1, h2⟩
  have hfind_eq_idxOf : ∀ v ∈ G.vertices, G.vertices.findIdx (fun u => decide (u = v)) =
      G.vertices.idxOf v := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    rw [hG.1.idxOf_getElem k hk]
    have hfind_le : ∀ (l : List ℕ) (p : ℕ → Bool) (j : ℕ) (hj : j < l.length),
        p l[j] = true → l.findIdx p ≤ j := by
      intro l p; induction l with
      | nil => intro j hj; exact (Nat.not_lt_zero _ hj).elim
      | cons x xs ih =>
          intro j hj hp
          cases j with
          | zero =>
              simp only [List.getElem_cons_zero] at hp
              simp [List.findIdx_cons, hp]
          | succ j' =>
              simp only [List.findIdx_cons]
              split_ifs
              · exact Nat.zero_le _
              · exact Nat.succ_le_succ (ih j' (Nat.lt_of_succ_lt_succ hj) hp)
    have hle : G.vertices.findIdx (fun u => decide (u = G.vertices[k])) ≤ k :=
      hfind_le G.vertices (fun u => decide (u = G.vertices[k])) k hk (by simp)
    have hge : k ≤ G.vertices.findIdx (fun u => decide (u = G.vertices[k])) := by
      by_contra hlt
      have hlt' : G.vertices.findIdx (fun u => decide (u = G.vertices[k])) < G.vertices.length := by
        omega
      have hget := List.findIdx_getElem (w := hlt')
      simp only [decide_eq_true_eq] at hget
      have heq := (List.Nodup.getElem_inj_iff hG.1).mp hget
      omega
    omega
  -- Ghost-state induction over `k = 0 .. n`
  let stateAt (k : ℕ) : List (Bool × Bool) × ℕ :=
    (List.range k).foldl (twoColorOuterStep n es) (List.replicate n (false, false), 0)
  have hinv : ∀ k ≤ n,
      let cols := (stateAt k).1
      let comps := (stateAt k).2
      cols.length = n ∧
        (∀ v < k, (cols.getD v (false, false)).1 = true) ∧
        (∀ e ∈ es, (cols.getD e.1 (false, false)).1 = (cols.getD e.2 (false, false)).1) ∧
        ∃ (roots : List ℕ) (compOf : Fin n → ℕ),
          roots.length = comps ∧
          (∀ j : Fin roots.length,
            ∃ hlt : roots[j.val] < n,
              cols.getD roots[j.val] (false, false) = (true, false) ∧
              compOf ⟨roots[j.val], hlt⟩ = j.val) ∧
          (∀ v : Fin n, (cols.getD v.val (false, false)).1 = true → compOf v < comps) ∧
          (∀ e ∈ es, ∀ h1 : e.1 < n, ∀ h2 : e.2 < n,
            (cols.getD e.1 (false, false)).1 = true → compOf ⟨e.1, h1⟩ = compOf ⟨e.2, h2⟩) ∧
          (∀ σ : Fin n → Bool,
            (∀ e ∈ es, ∀ h1 : e.1 < n, ∀ h2 : e.2 < n, σ ⟨e.1, h1⟩ ≠ σ ⟨e.2, h2⟩) →
            ∀ v : Fin n, (cols.getD v.val (false, false)).1 = true →
              ∃ hr : roots.getD (compOf v) 0 < n,
                σ v = ((cols.getD v.val (false, false)).2 ^^ σ ⟨roots.getD (compOf v) 0, hr⟩)) := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨by simp [stateAt], fun _ h => (Nat.not_lt_zero _ h).elim, ?_,
          [], fun _ => 0, rfl, fun j => (Nat.not_lt_zero j.val j.isLt).elim, ?_, ?_, ?_⟩
        · intro e he
          have h1 := hes_lt e he
          dsimp only [stateAt]
          rw [List.range_zero, List.foldl_nil,
            List.getD_eq_getElem _ _ (by simp [h1.1]), List.getD_eq_getElem _ _ (by simp [h1.2])]
          simp
        · intro v hv
          dsimp only [stateAt] at hv
          rw [List.range_zero, List.foldl_nil, List.getD_eq_getElem _ _ (by simp [v.isLt])] at hv
          simp at hv
        · intro _ _ _ _ _; rfl
        · intro _ _ v hv
          dsimp only [stateAt] at hv
          rw [List.range_zero, List.foldl_nil, List.getD_eq_getElem _ _ (by simp [v.isLt])] at hv
          simp at hv
    | succ k ih =>
        intro hk
        obtain ⟨hlen, hcov, hcl, roots, compOf, hrlen, hroots, hcompLt, hcompEdge, hvalid⟩ :=
          ih (by omega)
        have hstep_eq : stateAt (k + 1) = twoColorOuterStep n es (stateAt k) k := by
          simp only [stateAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set cols := (stateAt k).1
        set comps := (stateAt k).2
        by_cases hck : (cols.getD k (false, false)).1 = true
        · have heq : stateAt (k + 1) = stateAt k := by
            rw [hstep_eq]; unfold twoColorOuterStep; exact ite_eq_left hck
          rw [heq]
          refine ⟨hlen, fun v hv => ?_, hcl, roots, compOf, hrlen, hroots, hcompLt, hcompEdge,
            hvalid⟩
          by_cases hvk : v < k
          · exact hcov v hvk
          · have : v = k := by omega
            subst this; exact hck
        · have hckF : (cols.getD k (false, false)).1 = false := Bool.eq_false_iff.mpr hck
          let seeded := cols.zipIdx.map fun q => if q.2 = k then (true, false) else q.1
          let cols' := (relaxColorStep es)^[n] seeded
          have hnext : stateAt (k + 1) = (cols', comps + 1) := by
            rw [hstep_eq]; unfold twoColorOuterStep; exact ite_eq_right (by rw [hckF]; decide)
          have hseed_len : seeded.length = n := by simp [seeded, hlen]
          have hseed_getD : ∀ v < n, seeded.getD v (false, false) =
              if v = k then (true, false) else cols.getD v (false, false) := fun v hv => by
            rw [List.getD_eq_getElem seeded _ (by rw [hseed_len]; exact hv)]
            simp only [seeded, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
            rw [List.getD_eq_getElem cols _ (by omega)]
          obtain ⟨hlen', hcl'⟩ := relaxColorStep_iter_closed hes_lt hseed_len
          -- Track properties through `t` iterations of `relaxColorStep es` starting from `seeded`
          have hrelax : ∀ t,
              let cs := (relaxColorStep es)^[t] seeded
              cs.length = n ∧
                (∀ v < n, (cols.getD v (false, false)).1 = true →
                  cs.getD v (false, false) = cols.getD v (false, false)) ∧
                cs.getD k (false, false) = (true, false) ∧
                (∀ σ : Fin n → Bool,
                  (∀ e ∈ es, ∀ h1 : e.1 < n, ∀ h2 : e.2 < n, σ ⟨e.1, h1⟩ ≠ σ ⟨e.2, h2⟩) →
                  ∀ v : Fin n, (cols.getD v.val (false, false)).1 = false →
                    (cs.getD v.val (false, false)).1 = true →
                    σ v = ((cs.getD v.val (false, false)).2 ^^ σ ⟨k, by omega⟩)) := by
            intro t
            induction t with
            | zero =>
                simp only [Function.iterate_zero, id_eq]
                refine ⟨hseed_len, fun v hv hT => ?_, ?_, fun σ _ v hF hT => ?_⟩
                · rw [hseed_getD v hv]
                  have hne : v ≠ k := fun h => by rw [h, hckF] at hT; exact absurd hT (by decide)
                  simp [hne]
                · rw [hseed_getD k (by omega)]; simp
                · rw [hseed_getD v.val v.isLt] at hT ⊢
                  by_cases hvk : v.val = k
                  · have hveq : v = ⟨k, by omega⟩ := Fin.ext hvk
                    rw [hveq]; simp
                  · rw [ite_eq_right hvk] at hT
                    exact absurd (hT.symm.trans hF) (by decide)
            | succ t iht =>
                obtain ⟨hlent, hpres, hk_eq, hnew⟩ := iht
                set cs := (relaxColorStep es)^[t] seeded
                rw [Function.iterate_succ_apply']
                refine ⟨by rw [relaxColorStep_length, hlent], fun v hv hT => ?_, ?_, ?_⟩
                · rw [relaxColorStep_getD es cs (by omega), hpres v hv hT,
                    relaxVertColor_of_colored _ _ _ _ hT]
                · rw [relaxColorStep_getD es cs (by omega), hk_eq]; rfl
                · intro σ hσ v hcolF hcs'T
                  rw [relaxColorStep_getD es cs (by omega)] at hcs'T ⊢
                  cases hcsT : (cs.getD v.val (false, false)).1
                  · rcases relaxVertColor_spec es cs v.val _ hcsT with
                      ⟨hF', _⟩ | ⟨e, he, ⟨h1, h2, heq⟩ | ⟨h1, h2, heq⟩⟩
                    · exact absurd (hcs'T.symm.trans hF') (by decide)
                    · have heLt := hes_lt e he
                      have hne : σ ⟨e.1, heLt.1⟩ ≠ σ ⟨e.2, heLt.2⟩ := hσ e he heLt.1 heLt.2
                      have hcol2 : (cols.getD e.2 (false, false)).1 = false := by
                        rw [← hcl e he, h1]; exact hcolF
                      have hih2 := hnew σ hσ ⟨e.2, heLt.2⟩ hcol2 h2
                      have hveq : v = ⟨e.1, heLt.1⟩ := Fin.ext h1.symm
                      rw [heq, hveq]
                      dsimp only
                      have hnot : σ ⟨e.1, heLt.1⟩ = !σ ⟨e.2, heLt.2⟩ := by
                        cases ha : σ ⟨e.1, heLt.1⟩ <;> cases hb : σ ⟨e.2, heLt.2⟩ <;>
                          simp [ha, hb] at hne ⊢
                      rw [hnot, hih2]
                      cases (cs.getD e.2 (false, false)).2 <;> cases σ ⟨k, by omega⟩ <;> rfl
                    · have heLt := hes_lt e he
                      have hne : σ ⟨e.1, heLt.1⟩ ≠ σ ⟨e.2, heLt.2⟩ := hσ e he heLt.1 heLt.2
                      have hcol1 : (cols.getD e.1 (false, false)).1 = false := by
                        rw [hcl e he, h1]; exact hcolF
                      have hih1 := hnew σ hσ ⟨e.1, heLt.1⟩ hcol1 h2
                      have hveq : v = ⟨e.2, heLt.2⟩ := Fin.ext h1.symm
                      rw [heq, hveq]
                      dsimp only
                      have hnot : σ ⟨e.2, heLt.2⟩ = !σ ⟨e.1, heLt.1⟩ := by
                        cases ha : σ ⟨e.1, heLt.1⟩ <;> cases hb : σ ⟨e.2, heLt.2⟩ <;>
                          simp [ha, hb] at hne ⊢
                      rw [hnot, hih1]
                      cases (cs.getD e.1 (false, false)).2 <;> cases σ ⟨k, by omega⟩ <;> rfl
                  · rw [relaxVertColor_of_colored _ _ _ _ hcsT]
                    exact hnew σ hσ v hcolF hcsT
          obtain ⟨_, hpres, hk_eq, hnew⟩ := hrelax n
          rw [hnext]
          let roots' := roots ++ [k]
          let compOf' : Fin n → ℕ := fun v =>
            if (cols.getD v.val (false, false)).1 then compOf v else comps
          refine ⟨hlen', fun v hv => ?_, hcl', roots', compOf', by simp [roots', hrlen], ?_,
            ?_, ?_, ?_⟩
          · by_cases hvk : v < k
            · rw [hpres v (by omega) (hcov v hvk)]; exact hcov v hvk
            · have : v = k := by omega
              subst this; rw [hk_eq]
          · intro j
            by_cases hj : j.val < roots.length
            · obtain ⟨hlt, hget, hcomp⟩ := hroots ⟨j.val, hj⟩
              have hgetR : roots'[j.val] = roots[j.val] := List.getElem_append_left hj
              refine ⟨by rw [hgetR]; exact hlt, ?_, ?_⟩
              · rw [hgetR, hpres _ hlt (by rw [hget])]
                exact hget
              · simp only [compOf', hgetR, hget, ↓reduceIte]
                exact hcomp
            · have hjeq : j.val = roots.length := by
                have := j.isLt
                simp only [roots', List.length_append, List.length_singleton] at this
                omega
              have hgetR : roots'[j.val] = k := by simp [roots', hjeq]
              refine ⟨by rw [hgetR]; omega, by rw [hgetR]; exact hk_eq, ?_⟩
              dsimp only [compOf']
              rw [ite_eq_right (by rw [hgetR, hckF]; decide)]
              exact (hjeq.trans hrlen).symm
          · intro v _
            dsimp only [compOf']
            split_ifs with hT
            · exact Nat.lt_succ_of_lt (hcompLt v hT)
            · exact Nat.lt_succ_self comps
          · intro e he h1 h2 _
            dsimp only [compOf']
            rw [hcl e he]
            split_ifs with hT
            · exact hcompEdge e he h1 h2 (by rw [hcl e he]; exact hT)
            · rfl
          · intro σ hσ v hv'
            dsimp only [compOf']
            cases hcol : (cols.getD v.val (false, false)).1
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hgetR : roots'.getD comps 0 = k := by
                rw [List.getD_eq_getElem _ _ (by simp [roots', hrlen]),
                  List.getElem_append_right (by omega)]
                simp [hrlen]
              refine ⟨by rw [hgetR]; omega, ?_⟩
              have h1 := hnew σ hσ v hcol hv'
              have hfin : (⟨roots'.getD comps 0, by rw [hgetR]; omega⟩ : Fin n) =
                  ⟨k, by omega⟩ := Fin.ext hgetR
              rw [hfin]; exact h1
            · simp only [↓reduceIte]
              have hltC : compOf v < roots.length := by rw [hrlen]; exact hcompLt v hcol
              have hgetR : roots'.getD (compOf v) 0 = roots.getD (compOf v) 0 := by
                rw [List.getD_eq_getElem _ _ (by simp [roots']; omega),
                  List.getElem_append_left hltC, ← List.getD_eq_getElem _ _ hltC]
              obtain ⟨hr, hval⟩ := hvalid σ hσ v hcol
              refine ⟨by rw [hgetR]; exact hr, ?_⟩
              have hfin : (⟨roots'.getD (compOf v) 0, by rw [hgetR]; exact hr⟩ : Fin n) =
                  ⟨roots.getD (compOf v) 0, hr⟩ := Fin.ext hgetR
              rw [hpres v.val v.isLt hcol, hfin]
              exact hval
  obtain ⟨hlen, hcov, _, roots, compOf, hrlen, hroots, hcompLt, hcompEdge, hvalid⟩ := hinv n le_rfl
  set res := twoColorRun G
  have hres_eq : res = stateAt n := rfl
  rw [hres_eq]
  set cols := (stateAt n).1
  set comps := (stateAt n).2
  have hallCol : ∀ v < n, (cols.getD v (false, false)).1 = true := hcov
  -- Rewrite `hol3Raw 0 1 0 G` as indicator sum over valid 2-colorings of `es`
  have hraw : hol3Raw 0 1 0 G =
      ∑ σ : Fin n → Bool,
        if ∀ e ∈ es, ∀ h1 : e.1 < n, ∀ h2 : e.2 < n, σ ⟨e.1, h1⟩ ≠ σ ⟨e.2, h2⟩
        then (1 : ℂ) else 0 := by
    rw [hol3Raw_eq_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hAssignFind : ∀ (v : ℕ) (hv : v ∈ G.vertices)
        (hlt : G.vertices.findIdx (fun u => decide (u = v)) < n),
        assignAt G σ v = σ ⟨G.vertices.findIdx (fun u => decide (u = v)), hlt⟩ := by
      intro v hv hlt
      have hf := hfind_eq_idxOf v hv
      have hlt' : G.vertices.idxOf v < G.vertices.length := by rw [← hf]; exact hlt
      rw [assignAt_eq_of_lt G σ v hlt']
      exact congrArg σ (Fin.ext hf.symm)
    have hedge_iff : (∀ e : Fin G.edges.length,
        assignAt G σ G.edges[e.val].1 ≠ assignAt G σ G.edges[e.val].2) ↔
        (∀ e ∈ es, ∀ h1 : e.1 < n, ∀ h2 : e.2 < n, σ ⟨e.1, h1⟩ ≠ σ ⟨e.2, h2⟩) := by
      constructor
      · intro h e he h1 h2
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he₀
        have hend := hG.2.1 G.edges[i] (List.getElem_mem hi)
        rw [← hAssignFind G.edges[i].1 hend.1 h1, ← hAssignFind G.edges[i].2 hend.2 h2]
        exact h ⟨i, hi⟩
      · intro h e
        have hend := hG.2.1 G.edges[e.val] (List.getElem_mem e.isLt)
        have hmem : (G.vertices.findIdx fun u => decide (u = G.edges[e.val].1),
            G.vertices.findIdx fun u => decide (u = G.edges[e.val].2)) ∈ es :=
          List.mem_map.mpr ⟨G.edges[e.val], List.getElem_mem e.isLt, rfl⟩
        have hlt := hes_lt _ hmem
        rw [hAssignFind G.edges[e.val].1 hend.1 hlt.1, hAssignFind G.edges[e.val].2 hend.2 hlt.2]
        exact h _ hmem hlt.1 hlt.2
    by_cases hv : ∀ e ∈ es, ∀ h1 : e.1 < n, ∀ h2 : e.2 < n, σ ⟨e.1, h1⟩ ≠ σ ⟨e.2, h2⟩
    · rw [ite_eq_left hv]
      have hv' := hedge_iff.mpr hv
      refine Finset.prod_eq_one fun e _ => ?_
      have hne := hv' e
      cases h1 : assignAt G σ G.edges[e.val].1 <;> cases h2 : assignAt G σ G.edges[e.val].2 <;>
        simp [h1, h2] at hne ⊢
    · rw [ite_eq_right hv]
      have hnv : ¬ ∀ e : Fin G.edges.length,
          assignAt G σ G.edges[e.val].1 ≠ assignAt G σ G.edges[e.val].2 := fun h =>
        hv (hedge_iff.mp h)
      push Not at hnv
      obtain ⟨e₀, he₀⟩ := hnv
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      cases h1 : assignAt G σ G.edges[e₀.val].1 <;> cases h2 : assignAt G σ G.edges[e₀.val].2 <;>
        simp [h1, h2] at he₀ ⊢
  rw [hraw]
  change _ = if isProperTwoColor es cols = true then (2 : ℂ) ^ comps else 0
  by_cases hprop : isProperTwoColor es cols = true
  · rw [ite_eq_left hprop]
    have hprop_es : ∀ e ∈ es,
        (cols.getD e.1 (false, false)).2 ≠ (cols.getD e.2 (false, false)).2 := by
      intro e he
      have h := List.all_eq_true.mp hprop e he
      simpa using h
    -- Bijection `(Fin comps → Bool) ≃ {σ : Fin n → Bool // valid}`
    let mkCol (b : Fin comps → Bool) : Fin n → Bool := fun v =>
      (cols.getD v.val (false, false)).2 ^^ b ⟨compOf v, hcompLt v (hallCol v.val v.isLt)⟩
    have hmk_valid : ∀ b : Fin comps → Bool,
        ∀ e ∈ es, ∀ h1 : e.1 < n, ∀ h2 : e.2 < n, mkCol b ⟨e.1, h1⟩ ≠ mkCol b ⟨e.2, h2⟩ := by
      intro b e he h1 h2
      have hsame : (⟨compOf ⟨e.1, h1⟩, hcompLt _ (hallCol e.1 h1)⟩ : Fin comps) =
          ⟨compOf ⟨e.2, h2⟩, hcompLt _ (hallCol e.2 h2)⟩ :=
        Fin.ext (hcompEdge e he h1 h2 (hallCol e.1 h1))
      dsimp only [mkCol]
      rw [hsame]
      have hne := hprop_es e he
      cases h1c : (cols.getD e.1 (false, false)).2 <;>
        cases h2c : (cols.getD e.2 (false, false)).2 <;>
        cases b ⟨compOf ⟨e.2, h2⟩, hcompLt _ (hallCol e.2 h2)⟩
      all_goals first | exact absurd (h1c.trans h2c.symm) hne | decide
    have hmk_inj : Function.Injective mkCol := by
      intro b₁ b₂ heq
      funext j
      obtain ⟨hlt, hget, hcomp⟩ := hroots ⟨j.val, by rw [hrlen]; exact j.isLt⟩
      have h1 := congrFun heq ⟨roots[j.val]'(by rw [hrlen]; exact j.isLt), hlt⟩
      dsimp only [mkCol] at h1
      have hfin : (⟨compOf ⟨roots[j.val]'(by rw [hrlen]; exact j.isLt), hlt⟩,
          hcompLt _ (hallCol _ hlt)⟩ : Fin comps) = j := Fin.ext hcomp
      rw [hget, hfin] at h1
      simpa using h1
    have hmk_surj : ∀ σ : Fin n → Bool,
        (∀ e ∈ es, ∀ h1 : e.1 < n, ∀ h2 : e.2 < n, σ ⟨e.1, h1⟩ ≠ σ ⟨e.2, h2⟩) →
        ∃ b : Fin comps → Bool, mkCol b = σ := by
      intro σ hσ
      let b : Fin comps → Bool := fun j =>
        let hj : j.val < roots.length := by rw [hrlen]; exact j.isLt
        let hlt := (hroots ⟨j.val, hj⟩).1
        σ ⟨roots[j.val]'hj, hlt⟩
      refine ⟨b, funext fun v => ?_⟩
      obtain ⟨hr, hval⟩ := hvalid σ hσ v (hallCol v.val v.isLt)
      have hclt : compOf v < roots.length := by rw [hrlen]; exact hcompLt v (hallCol v.val v.isLt)
      have hgetR : roots.getD (compOf v) 0 = roots[compOf v]'hclt := List.getD_eq_getElem _ _ hclt
      dsimp only [mkCol, b]
      rw [hval]
      congr 1; congr 1; exact Fin.ext hgetR.symm
    have hfilt : (Finset.univ.filter fun σ : Fin n → Bool =>
        ∀ e ∈ es, ∀ h1 : e.1 < n, ∀ h2 : e.2 < n, σ ⟨e.1, h1⟩ ≠ σ ⟨e.2, h2⟩) =
        Finset.univ.image mkCol := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨hmk_surj σ, fun ⟨b, hb⟩ => hb ▸ hmk_valid b⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_image (fun _ _ _ _ h => hmk_inj h),
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    simp
  · rw [ite_eq_right hprop]
    refine Finset.sum_eq_zero fun σ _ => ?_
    refine ite_eq_right fun hσ => hprop ?_
    rw [isProperTwoColor, List.all_eq_true]
    intro e he
    have heLt := hes_lt e he
    have hne := hσ e he heLt.1 heLt.2
    obtain ⟨hr1, hv1⟩ := hvalid σ hσ ⟨e.1, heLt.1⟩ (hallCol e.1 heLt.1)
    obtain ⟨hr2, hv2⟩ := hvalid σ hσ ⟨e.2, heLt.2⟩ (hallCol e.2 heLt.2)
    have hsame : compOf ⟨e.1, heLt.1⟩ = compOf ⟨e.2, heLt.2⟩ :=
      hcompEdge e he heLt.1 heLt.2 (hallCol e.1 heLt.1)
    have hrootEq : (⟨roots.getD (compOf ⟨e.1, heLt.1⟩) 0, hr1⟩ : Fin n) =
        ⟨roots.getD (compOf ⟨e.2, heLt.2⟩) 0, hr2⟩ :=
      Fin.ext (congrArg (fun idx => roots.getD idx 0) hsame)
    rw [hv1, hv2, hrootEq] at hne
    dsimp only at hne
    cases h1 : (cols.getD e.1 (false, false)).2 <;>
      cases h2 : (cols.getD e.2 (false, false)).2 <;>
      cases h3 : σ ⟨roots.getD (compOf ⟨e.2, heLt.2⟩) 0, hr2⟩
    all_goals first
      | (rw [h1, h2, h3] at hne; exact absurd rfl hne)
      | rfl

private theorem computableInPolyTime_twoColorRun :
    ComputableInPolyTime twoColorRun encGraph
      (encPair (encList (encPair encBool encBool)) encUnary) := by
  let encBB := encPair encBool encBool
  have hlenBB : ∀ x : Bool × Bool,
      (encBB x).length = (encBB (false, false)).length := fun ⟨a, b⟩ => by
    cases a <;> cases b <;> rfl
  have hlenListBB : ∀ l : List (Bool × Bool),
      (encList encBB l).length = (2 * (encBB (false, false)).length + 1) * l.length := by
    intro l
    rw [length_encList]
    have h : (l.map fun x => 2 * (encBB x).length + 1) =
        List.replicate l.length (2 * (encBB (false, false)).length + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi' : i < l.length := by simpa using hi
        simp [hlenBB (l[i]'hi')]
    rw [h, List.sum_replicate, smul_eq_mul, mul_comm]
  have hVs := encGraph_vertices_polyTime (ComputableInPolyTime.id' (encIn := encGraph))
  have hEs := encGraph_edges_polyTime (ComputableInPolyTime.id' (encIn := encGraph))
  have hN := (ComputableInPolyTime.length encNat).comp hVs
  have hEdgesIdx : ComputableInPolyTime edgesIdx encGraph
      (encList (encPair encUnary encUnary)) := by
    refine ComputableInPolyTime.mapWithInput hEs ?_
    let encM := encPair encGraph (encPair encNat encNat)
    have hVsM := hVs.comp (ComputableInPolyTime.fst encGraph (encPair encNat encNat))
    have hF1 : ComputableInPolyTime
        (fun q : Graph × (ℕ × ℕ) => q.1.vertices.findIdx fun u => decide (u = q.2.1))
        encM encUnary := by
      refine ComputableInPolyTime.findIdxWithInput hVsM ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hF2 : ComputableInPolyTime
        (fun q : Graph × (ℕ × ℕ) => q.1.vertices.findIdx fun u => decide (u = q.2.2))
        encM encUnary := by
      refine ComputableInPolyTime.findIdxWithInput hVsM ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    exact hF1.prod hF2
  have hRelaxStep : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × List (Bool × Bool) => relaxColorStep q.1 q.2)
      (encPair (encList (encPair encUnary encUnary)) (encList encBB)) (encList encBB) := by
    let encQ := encPair (encList (encPair encUnary encUnary)) (encList encBB)
    have hEsQ : ComputableInPolyTime (fun q : List (ℕ × ℕ) × List (Bool × Bool) => q.1) encQ
        (encList (encPair encUnary encUnary)) := ComputableInPolyTime.fst _ _
    have hColsQ : ComputableInPolyTime (fun q : List (ℕ × ℕ) × List (Bool × Bool) => q.2) encQ
        (encList encBB) := ComputableInPolyTime.snd _ _
    refine ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encBB).comp hColsQ) ?_
    let encM := encPair encQ (encPair encBB encUnary)
    have hQ : ComputableInPolyTime
        (fun r : (List (ℕ × ℕ) × List (Bool × Bool)) × ((Bool × Bool) × ℕ) => r.1) encM encQ :=
      ComputableInPolyTime.fst _ _
    have hSt : ComputableInPolyTime
        (fun r : (List (ℕ × ℕ) × List (Bool × Bool)) × ((Bool × Bool) × ℕ) => r.2.1) encM encBB :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
    have hV : ComputableInPolyTime
        (fun r : (List (ℕ × ℕ) × List (Bool × Bool)) × ((Bool × Bool) × ℕ) => r.2.2)
        encM encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
    have hFold : ComputableInPolyTime
        (fun r : (List (ℕ × ℕ) × List (Bool × Bool)) × ((Bool × Bool) × ℕ) =>
          r.1.1.foldl (fun acc e =>
            if acc.1 then acc
            else if decide (e.1 = r.2.2) && (r.1.2.getD e.2 (false, false)).1 then
              (true, !(r.1.2.getD e.2 (false, false)).2)
            else if decide (e.2 = r.2.2) && (r.1.2.getD e.1 (false, false)).1 then
              (true, !(r.1.2.getD e.1 (false, false)).2)
            else acc) r.2.1)
        encM encBB := by
      refine ComputableInPolyTime.foldlWith_of_bounded_growth (encP := encM)
        (encA := encPair encUnary encUnary)
        (step := fun (r : (List (ℕ × ℕ) × List (Bool × Bool)) × ((Bool × Bool) × ℕ)) acc e =>
          if acc.1 then acc
          else if decide (e.1 = r.2.2) && (r.1.2.getD e.2 (false, false)).1 then
            (true, !(r.1.2.getD e.2 (false, false)).2)
          else if decide (e.2 = r.2.2) && (r.1.2.getD e.1 (false, false)).1 then
            (true, !(r.1.2.getD e.1 (false, false)).2)
          else acc)
        ComputableInPolyTime.id' (hEsQ.comp hQ) hSt ?_ (.const 0)
        (fun _ s _ _ => by simp [hlenBB])
      let encS := encPair (encPair encM encBB) (encPair encUnary encUnary)
      have hM : ComputableInPolyTime
          (fun t : (((List (ℕ × ℕ) × List (Bool × Bool)) × ((Bool × Bool) × ℕ)) ×
            (Bool × Bool)) × (ℕ × ℕ) => t.1.1) encS encM :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hAcc : ComputableInPolyTime
          (fun t : (((List (ℕ × ℕ) × List (Bool × Bool)) × ((Bool × Bool) × ℕ)) ×
            (Bool × Bool)) × (ℕ × ℕ) => t.1.2) encS encBB :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hE1 : ComputableInPolyTime
          (fun t : (((List (ℕ × ℕ) × List (Bool × Bool)) × ((Bool × Bool) × ℕ)) ×
            (Bool × Bool)) × (ℕ × ℕ) => t.2.1) encS encUnary :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      have hE2 : ComputableInPolyTime
          (fun t : (((List (ℕ × ℕ) × List (Bool × Bool)) × ((Bool × Bool) × ℕ)) ×
            (Bool × Bool)) × (ℕ × ℕ) => t.2.2) encS encUnary :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
      have hColsS := hColsQ.comp (hQ.comp hM)
      have hVS := hV.comp hM
      have hG1 := ComputableInPolyTime.listGetDWithInput hColsS hE1 (false, false)
      have hG2 := ComputableInPolyTime.listGetDWithInput hColsS hE2 (false, false)
      have hC1 := ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.decide_eq' hE1 hVS).prod ((ComputableInPolyTime.fst _ _).comp hG2))
      have hC2 := ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.decide_eq' hE2 hVS).prod ((ComputableInPolyTime.fst _ _).comp hG1))
      have hV1 := (ComputableInPolyTime.const (encOut := encBool) true).prod
        (ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.snd _ _).comp hG2))
      have hV2 := (ComputableInPolyTime.const (encOut := encBool) true).prod
        (ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.snd _ _).comp hG1))
      exact ComputableInPolyTime.ite' ((ComputableInPolyTime.fst _ _).comp hAcc) hAcc
        (ComputableInPolyTime.ite' hC1 hV1 (ComputableInPolyTime.ite' hC2 hV2 hAcc))
    exact ComputableInPolyTime.ite' ((ComputableInPolyTime.fst _ _).comp hSt) hSt hFold
  have hOuterStep : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ)) × (List (Bool × Bool) × ℕ)) × ℕ =>
        twoColorOuterStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary (encList (encPair encUnary encUnary)))
        (encPair (encList encBB) encUnary)) encUnary)
      (encPair (encList encBB) encUnary) := by
    let encPar := encPair encUnary (encList (encPair encUnary encUnary))
    let encSt := encPair (encList encBB) encUnary
    let encQ := encPair (encPair encPar encSt) encUnary
    have hNq : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × (List (Bool × Bool) × ℕ)) × ℕ => q.1.1.1) encQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hEsq : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × (List (Bool × Bool) × ℕ)) × ℕ => q.1.1.2) encQ
        (encList (encPair encUnary encUnary)) :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hStq : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × (List (Bool × Bool) × ℕ)) × ℕ => q.1.2) encQ encSt :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hColsq : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × (List (Bool × Bool) × ℕ)) × ℕ => q.1.2.1) encQ
        (encList encBB) := (ComputableInPolyTime.fst _ _).comp hStq
    have hCompsq : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × (List (Bool × Bool) × ℕ)) × ℕ => q.1.2.2) encQ encUnary :=
      (ComputableInPolyTime.snd _ _).comp hStq
    have hSeedq : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × (List (Bool × Bool) × ℕ)) × ℕ => q.2) encQ encUnary :=
      ComputableInPolyTime.snd _ _
    have hCond := (ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.listGetDWithInput hColsq hSeedq (false, false))
    have hSeeded : ComputableInPolyTime
        (fun q : ((ℕ × List (ℕ × ℕ)) × (List (Bool × Bool) × ℕ)) × ℕ =>
          q.1.2.1.zipIdx.map fun x => if x.2 = q.2 then (true, false) else x.1)
        encQ (encList encBB) := by
      refine ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx encBB).comp hColsq) ?_
      let encM := encPair encQ (encPair encBB encUnary)
      have hEq := ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.snd encBB encUnary).comp
          (ComputableInPolyTime.snd encQ (encPair encBB encUnary)))
        (hSeedq.comp (ComputableInPolyTime.fst _ _))
      have hX1 : ComputableInPolyTime
          (fun r : (((ℕ × List (ℕ × ℕ)) × (List (Bool × Bool) × ℕ)) × ℕ) ×
            ((Bool × Bool) × ℕ) => r.2.1) encM encBB :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
      convert ComputableInPolyTime.ite' hEq (ComputableInPolyTime.const (true, false)) hX1 using 1
      funext r; by_cases h : r.2.2 = r.1.2 <;> simp [h]
    have hIter := ComputableInPolyTime.iterateWith_of_bounded_growth
      (step := fun es cols => relaxColorStep es cols)
      hEsq hNq hSeeded hRelaxStep (.const 0) (fun q s => by
        rw [hlenListBB, hlenListBB, relaxColorStep_length]; omega)
    have hInc := ComputableInPolyTime.unary_add.comp (hCompsq.prod (ComputableInPolyTime.const 1))
    exact ComputableInPolyTime.ite' hCond hStq (hIter.prod hInc)
  have hInitCols : ComputableInPolyTime
      (fun G : Graph => List.replicate G.vertices.length (false, false))
      encGraph (encList encBB) :=
    ComputableInPolyTime.replicate hN (ComputableInPolyTime.const (false, false))
  have hFold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (step := fun (par : ℕ × List (ℕ × ℕ)) st seed => twoColorOuterStep par.1 par.2 st seed)
    (hN.prod hEdgesIdx) (ComputableInPolyTime.unary_range' hN)
    (hInitCols.prod (ComputableInPolyTime.const 0)) hOuterStep (.const 1)
    (fun G st seed _ => by
      have hlen : (twoColorOuterStep G.vertices.length (edgesIdx G) st seed).1.length =
          st.1.length := by
        unfold twoColorOuterStep
        split_ifs
        · rfl
        · have hiter_len : ∀ k (cs : List (Bool × Bool)),
              ((relaxColorStep (edgesIdx G))^[k] cs).length = cs.length := fun k => by
            induction k with
            | zero => intro _; rfl
            | succ k ih => intro cs; rw [Function.iterate_succ_apply', relaxColorStep_length, ih]
          rw [hiter_len]; simp
      have hc : (twoColorOuterStep G.vertices.length (edgesIdx G) st seed).2 ≤ st.2 + 1 := by
        unfold twoColorOuterStep
        split_ifs
        · exact Nat.le_succ _
        · exact le_rfl
      dsimp only [Function.comp_apply]
      rw [length_encPair, length_encPair, hlenListBB, hlenListBB, hlen]
      simp only [encUnary_apply, List.length_replicate]; omega)
  convert hFold using 1
  funext G; rfl

/-- **Category 2 (`X = Y = 0`, i.e. `a = 0 ∧ b = 0`)**: `hol3 0 0` is in `BSSPolyTime`. -/
theorem bssPolyTime_hol3_cat2 : BSSPolyTime ℂ encGraph (hol3 0 0) := by
  let encBB := encPair encBool encBool
  have hVs := encGraph_vertices_polyTime (ComputableInPolyTime.id' (encIn := encGraph))
  have hEs := encGraph_edges_polyTime (ComputableInPolyTime.id' (encIn := encGraph))
  have hEdgesIdx : ComputableInPolyTime edgesIdx encGraph
      (encList (encPair encUnary encUnary)) := by
    refine ComputableInPolyTime.mapWithInput hEs ?_
    let encM := encPair encGraph (encPair encNat encNat)
    have hVsM := hVs.comp (ComputableInPolyTime.fst encGraph (encPair encNat encNat))
    have hF1 : ComputableInPolyTime
        (fun q : Graph × (ℕ × ℕ) => q.1.vertices.findIdx fun u => decide (u = q.2.1))
        encM encUnary := by
      refine ComputableInPolyTime.findIdxWithInput hVsM ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    have hF2 : ComputableInPolyTime
        (fun q : Graph × (ℕ × ℕ) => q.1.vertices.findIdx fun u => decide (u = q.2.2))
        encM encUnary := by
      refine ComputableInPolyTime.findIdxWithInput hVsM ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
    exact hF1.prod hF2
  have hCols : ComputableInPolyTime (fun G : Graph => (twoColorRun G).1) encGraph (encList encBB) :=
    (ComputableInPolyTime.fst _ _).comp computableInPolyTime_twoColorRun
  have hComps : ComputableInPolyTime (fun G : Graph => (twoColorRun G).2) encGraph encUnary :=
    (ComputableInPolyTime.snd _ _).comp computableInPolyTime_twoColorRun
  have hProper : ComputableInPolyTime
      (fun G : Graph => isProperTwoColor (edgesIdx G) (twoColorRun G).1)
      encGraph encBool := by
    refine ComputableInPolyTime.allWithInput hEdgesIdx ?_
    let encM := encPair encGraph (encPair encUnary encUnary)
    have hFstG : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.1) encM encGraph :=
      ComputableInPolyTime.fst encGraph (encPair encUnary encUnary)
    have hSndE : ComputableInPolyTime (fun p : Graph × (ℕ × ℕ) => p.2) encM
        (encPair encUnary encUnary) :=
      ComputableInPolyTime.snd encGraph (encPair encUnary encUnary)
    have hC1 := (ComputableInPolyTime.snd encBool encBool).comp
      (ComputableInPolyTime.listGetDWithInput (hCols.comp hFstG)
        ((ComputableInPolyTime.fst encUnary encUnary).comp hSndE) (false, false))
    have hC2 := (ComputableInPolyTime.snd encBool encBool).comp
      (ComputableInPolyTime.listGetDWithInput (hCols.comp hFstG)
        ((ComputableInPolyTime.snd encUnary encUnary).comp hSndE) (false, false))
    convert ComputableInPolyTime.bool_xor.comp (hC1.prod hC2) using 1
    funext p
    change (((twoColorRun p.1).1.getD p.2.1 (false, false)).2 !=
        ((twoColorRun p.1).1.getD p.2.2 (false, false)).2) =
      (((twoColorRun p.1).1.getD p.2.1 (false, false)).2 ^^
        ((twoColorRun p.1).1.getD p.2.2 (false, false)).2)
    cases ((twoColorRun p.1).1.getD p.2.1 (false, false)).2 <;>
      cases ((twoColorRun p.1).1.getD p.2.2 (false, false)).2 <;> rfl
  let cond (G : Graph) : Bool :=
    isReg3GraphBool G && isProperTwoColor (edgesIdx G) (twoColorRun G).1
  let idxList (G : Graph) : List ℕ := List.replicate (twoColorRun G).2 0
  have hPoly := BSSPolyTime.of_polyTime_const_prod [(2 : ℂ)] cond idxList
    (ComputableInPolyTime.bool_and.comp (computableInPolyTime_isReg3GraphBool.prod hProper))
    (ComputableInPolyTime.replicate hComps (ComputableInPolyTime.const 0))
    (fun G _ i hi => by rw [List.eq_of_mem_replicate hi]; decide)
  suffices hEq : (fun G => if cond G = true then
      (idxList G).foldl (fun acc i => acc * ([(2 : ℂ)] : List ℂ).getD i 0) 1 else 0) =
      hol3 0 0 from hEq ▸ hPoly
  funext G
  have hfold : ∀ (k : ℕ) (init : ℂ),
      (List.replicate k 0).foldl (fun acc i => acc * ([(2 : ℂ)] : List ℂ).getD i 0) init =
        init * (2 : ℂ) ^ k := by
    intro k
    induction k with
    | zero => intro init; simp
    | succ k ih => intro init; simp only [List.replicate_succ, List.foldl_cons, ih]; simp; ring
  by_cases hG : IsReg3Graph G
  · have hb : isReg3GraphBool G = true := (isReg3GraphBool_eq_true_iff G).mpr hG
    rw [hol3_of_isReg3Graph hG, hol3Raw_zero_zero_eq hG]
    simp only [cond, hb, Bool.true_and, idxList, hfold, one_mul]
  · have hb : isReg3GraphBool G = false :=
      Bool.eq_false_iff.mpr fun h => hG ((isReg3GraphBool_eq_true_iff G).mp h)
    simp [hol3_of_not_isReg3Graph hG, cond, hb]

/-! ### Category 3 (`Corollary neatLittleTrick`, `Kowalczyk.tex:974-990`) -/

/-- **Corollary `neatLittleTrick`** (`Kowalczyk.tex:974-990`):
If `X = a * b = -1` and `Y = a³ + b³ ∈ {0, 2i, -2i}`, then `hol3 a b` is computable in
polynomial time (`BSSPolyTime`). -/
theorem corollary_neatLittleTrick {a b : ℂ} (hX : a * b = -1)
    (hY : a ^ 3 + b ^ 3 = 0 ∨ a ^ 3 + b ^ 3 = 2 * Complex.I ∨
      a ^ 3 + b ^ 3 = -(2 * Complex.I)) :
    BSSPolyTime ℂ encGraph (hol3 a b) := by
  rcases hY with hY0 | hY2i | hYm2i
  · have hEq : hol3 1 (-1) = hol3 a b := funext fun G =>
      (hol3_eq_of_XY_eq (by rw [hX]; ring) (by rw [hY0]; ring) G).symm
    exact hEq ▸ bssPolyTime_hol3_one_neg_one
  · have hEq : hol3 (-Complex.I) (-Complex.I) = hol3 a b := funext fun G =>
      (hol3_eq_of_XY_eq
        (by rw [hX]; linear_combination -Complex.I_sq)
        (by rw [hY2i]; linear_combination 2 * Complex.I * Complex.I_sq) G).symm
    exact hEq ▸ bssPolyTime_hol3_neg_I_neg_I
  · have hEq : hol3 Complex.I Complex.I = hol3 a b := funext fun G =>
      (hol3_eq_of_XY_eq
        (by rw [hX]; linear_combination -Complex.I_sq)
        (by rw [hYm2i]; linear_combination -2 * Complex.I * Complex.I_sq) G).symm
    exact hEq ▸ bssPolyTime_hol3_I_I

/-! ### Category 4 (Planar Curve `4 X³ = Y²`) and `Theorem tractable` (`Kowalczyk.tex:995-1004`) -/

/-- **Category 4 (`4 X³ = Y²`, planar)**: for every `a, b ∈ ℂ` with `4 (ab)³ = (a³ + b³)²`,
planar `hol3Plane a b` is computable in polynomial time (`BSSPolyTime`). -/
theorem bssPolyTime_hol3Plane_cat4 {a b : ℂ} (hPl : 4 * (a * b) ^ 3 = (a ^ 3 + b ^ 3) ^ 2) :
    BSSPolyTime ℂ encGraphRotationCertificate (hol3Plane a b) := by
  have hcube : a ^ 3 = b ^ 3 := (coordinate_change_XZ a b).2.2.mp hPl
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := by
      have : b ^ 3 = 0 := by rw [← hcube, ha0]; ring
      exact eq_zero_of_pow_eq_zero this
    subst ha0 hb0
    exact bssPolyTime_hol3Plane_of_hol3 bssPolyTime_hol3_cat2
  · let ω := b / a
    have hω3 : ω ^ 3 = 1 := by
      dsimp only [ω]
      rw [div_pow, hcube, div_self (by rw [← hcube]; exact pow_ne_zero 3 ha0)]
    let c := ω ^ 2 * a
    have hX : a * b = c * c := by
      have hb : b = ω * a := by dsimp only [ω]; field_simp [ha0]
      rw [hb]; dsimp only [c]; linear_combination -ω * a ^ 2 * hω3
    have hY : a ^ 3 + b ^ 3 = c ^ 3 + c ^ 3 := by
      rw [← hcube]; dsimp only [c]
      have hω6 : (ω ^ 2) ^ 3 = 1 := by
        calc (ω ^ 2) ^ 3 = (ω ^ 3) ^ 2 := by ring
          _ = 1 ^ 2 := by rw [hω3]
          _ = 1 := one_pow 2
      linear_combination -2 * a ^ 3 * hω6
    by_cases hc1 : c = 1
    · have hab1 : a * b = 1 := by rw [hX, hc1]; ring
      exact bssPolyTime_hol3Plane_of_hol3 (bssPolyTime_hol3_cat1 hab1)
    · have hEq : hol3Plane c c = hol3Plane a b :=
        funext fun p => (hol3Plane_eq_of_XY_eq hX hY p).symm
      exact hEq ▸ hol3Plane_diag_polyTime c hc1

/-- **Theorem `tractable` (general 3-regular multigraphs)** (`Kowalczyk.tex:995-1004`):
If `X = 1`, or `X = Y = 0`, or (`X = -1` and `Y ∈ {0, ±2i}`), then `hol3 a b` is in `BSSPolyTime`.
-/
theorem theorem_tractable_general {a b : ℂ}
    (h : a * b = 1 ∨
      (a * b = 0 ∧ a ^ 3 + b ^ 3 = 0) ∨
      (a * b = -1 ∧ (a ^ 3 + b ^ 3 = 0 ∨ a ^ 3 + b ^ 3 = 2 * Complex.I ∨
        a ^ 3 + b ^ 3 = -(2 * Complex.I)))) :
    BSSPolyTime ℂ encGraph (hol3 a b) := by
  rcases h with h1 | ⟨hX0, hY0⟩ | ⟨hXm1, hY⟩
  · exact bssPolyTime_hol3_cat1 h1
  · rcases mul_eq_zero.mp hX0 with rfl | rfl
    · have hb : b = 0 := by simpa using hY0
      subst hb; exact bssPolyTime_hol3_cat2
    · have ha : a = 0 := by simpa using hY0
      subst ha; exact bssPolyTime_hol3_cat2
  · exact corollary_neatLittleTrick hXm1 hY

/-- **Theorem `tractable` (planar 3-regular multigraphs)** (`Kowalczyk.tex:995-1004`):
If `X = 1`, or `X = Y = 0`, or (`X = -1` and `Y ∈ {0, ±2i}`), or `4 X³ = Y²`, then planar
`hol3Plane a b` is in `BSSPolyTime`. -/
theorem theorem_tractable_planar {a b : ℂ}
    (h : a * b = 1 ∨
      (a * b = 0 ∧ a ^ 3 + b ^ 3 = 0) ∨
      (a * b = -1 ∧ (a ^ 3 + b ^ 3 = 0 ∨ a ^ 3 + b ^ 3 = 2 * Complex.I ∨
        a ^ 3 + b ^ 3 = -(2 * Complex.I))) ∨
      4 * (a * b) ^ 3 = (a ^ 3 + b ^ 3) ^ 2) :
    BSSPolyTime ℂ encGraphRotationCertificate (hol3Plane a b) := by
  rcases h with h1 | h2 | h3 | h4
  · exact bssPolyTime_hol3Plane_of_hol3 (theorem_tractable_general (Or.inl h1))
  · exact bssPolyTime_hol3Plane_of_hol3 (theorem_tractable_general (Or.inr (Or.inl h2)))
  · exact bssPolyTime_hol3Plane_of_hol3 (theorem_tractable_general (Or.inr (Or.inr h3)))
  · exact bssPolyTime_hol3Plane_cat4 h4

end Papers.arxiv_1001_0464
