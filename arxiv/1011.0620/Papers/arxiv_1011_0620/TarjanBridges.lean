module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manu Basavaraju, L. Sunil Chandran,
   Deepak Rajendraprasad, and Arunselvan Ramaswamy, "Rainbow Connection Number and Radius",
   arXiv:1011.0620, https://arxiv.org/abs/1011.0620. Original paper copyright (c) 2010
   the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TwoSweepDiam
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric

/-!
# Tarjan's Linear-Time Bridge-Finding Algorithm

This module implements and verifies Tarjan's linear-time $O(n + m)$ explicit-stack depth-first
search (DFS) algorithm for finding all bridges in a finite simple graph represented by computable
adjacency lists `SimpleGraph.AdjListGraph n` (inside `namespace Papers.arxiv_1011_0620`).

1. **Computable explicit-stack Tarjan DFS (`tarjanDfsLoop`, `tarjanRootsLoop`, `tarjanBridges`,
   `tarjanState`, `tarjanIsBridge`)**: maintains timestamps `tin`, low-link values `low`, active
   stack `(u, parent, rem)`, discovered bridges, and step counter `steps`, emitting `s(p, u)` on
   return when `tin[u] ≤ low[u]`, and providing an $O(1)$ timestamp/low-link bridge predicate.
2. **Duplicate-freeness and exact bridge characterization (`tarjanBridges_nodup`,
   `mem_tarjanBridges_iff`, `tarjanIsBridge_eq_true_iff`, `tarjanState_bridge_parent_unique`)**:
   proves `(tarjanBridges A).1` is `Nodup` and matches `G.IsBridge s(u, v) ∧ G.Adj u v`,
   verifies `tarjanIsBridge`, and establishes uniqueness of bridge parent endpoints.
3. **Linear step complexity (`tarjanBridges_steps_le`, `tarjanBridges_steps_le_of_connected`)**:
   proves `(tarjanBridges A).2 ≤ n + ∑ v, (A.adj v).length` and `≤ 2 * ∑ v, (A.adj v).length + 1`
   when `G.Connected`.
4. **Concrete witnesses**: verifies exact output and step counts on `pathGraph 4` and
   `cycleGraph 4`.

## Main declarations

- `tarjanDfsLoop`, `tarjanRootsLoop`, `tarjanBridges`, `tarjanBridges_def`,
  `tarjanState`, `tarjanState_def`, `tarjanIsBridge`, `tarjanIsBridge_def`
- `tarjanBridges_nodup`, `mem_tarjanBridges_iff`, `tarjanIsBridge_eq_true_iff`,
  `tarjanState_bridge_parent_unique`
- `tarjanBridges_steps_le`, `tarjanBridges_steps_le_of_connected`
- `cycleGraphAdjList`, `cycleGraphAdjList_def`, `represents_cycleGraphAdjList`,
  `tarjanBridges_pathGraph_four`, `tarjanBridges_cycleGraph_four`

## Source correspondence

Corresponds to the $O(m)$ bridge-finding subroutine cited as Tarjan (1974) in
`main.tex` (Section 3.2).
-/

@[expose] public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Computable Explicit-Stack Tarjan DFS Algorithm -/

section TarjanAlg

/-- Fuel-bounded explicit-stack DFS loop for Tarjan's bridge-finding algorithm on an adjacency-list
graph `A`. Maintains `(clock, tin, low, bridges, stack, steps)` where each stack frame
`(u, parent, rem)` records active vertex `u`, its optional DFS tree parent `parent`, and its
remaining uninspected neighbor list `rem`. -/
def tarjanDfsLoop {n : ℕ} (A : AdjListGraph n) :
    ℕ → ℕ → (Fin n → Option ℕ) → (Fin n → ℕ) → List (Sym2 (Fin n)) →
      List (Fin n × Option (Fin n) × List (Fin n)) → ℕ →
      ℕ × (Fin n → Option ℕ) × (Fin n → ℕ) × List (Sym2 (Fin n)) × ℕ
  | 0, clock, tin, low, bridges, _, steps => (clock, tin, low, bridges, steps)
  | _ + 1, clock, tin, low, bridges, [], steps => (clock, tin, low, bridges, steps)
  | fuel + 1, clock, tin, low, bridges, (u, parent, []) :: rest, steps =>
    match parent with
    | none => tarjanDfsLoop A fuel clock tin low bridges rest steps
    | some p =>
      let low' := Function.update low p (min (low p) (low u))
      let tu := (tin u).getD 0
      let bridges' := if tu ≤ low u then s(p, u) :: bridges else bridges
      tarjanDfsLoop A fuel clock tin low' bridges' rest steps
  | fuel + 1, clock, tin, low, bridges, (u, parent, w :: ws) :: rest, steps =>
    match tin w with
    | none =>
      let tin' := Function.update tin w (some clock)
      let low' := Function.update low w clock
      tarjanDfsLoop A fuel (clock + 1) tin' low' bridges
        ((w, some u, A.adj w) :: (u, parent, ws) :: rest) (steps + 1)
    | some tw =>
      let low' := if parent = some w then low else Function.update low u (min (low u) tw)
      tarjanDfsLoop A fuel clock tin low' bridges ((u, parent, ws) :: rest) (steps + 1)

@[simp, grind =]
lemma tarjanDfsLoop_zero {n : ℕ} (A : AdjListGraph n) (clock : ℕ) (tin : Fin n → Option ℕ)
    (low : Fin n → ℕ) (bridges : List (Sym2 (Fin n)))
    (stack : List (Fin n × Option (Fin n) × List (Fin n))) (steps : ℕ) :
    tarjanDfsLoop A 0 clock tin low bridges stack steps = (clock, tin, low, bridges, steps) := rfl

@[simp, grind =]
lemma tarjanDfsLoop_nil {n : ℕ} (A : AdjListGraph n) (fuel clock : ℕ) (tin : Fin n → Option ℕ)
    (low : Fin n → ℕ) (bridges : List (Sym2 (Fin n))) (steps : ℕ) :
    tarjanDfsLoop A fuel clock tin low bridges [] steps = (clock, tin, low, bridges, steps) := by
  cases fuel <;> rfl

@[simp, grind =]
lemma tarjanDfsLoop_cons_nil_none {n : ℕ} (A : AdjListGraph n) (fuel clock : ℕ)
    (tin : Fin n → Option ℕ) (low : Fin n → ℕ) (bridges : List (Sym2 (Fin n))) (u : Fin n)
    (rest : List (Fin n × Option (Fin n) × List (Fin n))) (steps : ℕ) :
    tarjanDfsLoop A (fuel + 1) clock tin low bridges ((u, none, []) :: rest) steps =
      tarjanDfsLoop A fuel clock tin low bridges rest steps := rfl

@[simp, grind =]
lemma tarjanDfsLoop_cons_nil_some {n : ℕ} (A : AdjListGraph n) (fuel clock : ℕ)
    (tin : Fin n → Option ℕ) (low : Fin n → ℕ) (bridges : List (Sym2 (Fin n))) (u p : Fin n)
    (rest : List (Fin n × Option (Fin n) × List (Fin n))) (steps : ℕ) :
    tarjanDfsLoop A (fuel + 1) clock tin low bridges ((u, some p, []) :: rest) steps =
      tarjanDfsLoop A fuel clock tin (Function.update low p (min (low p) (low u)))
        (if (tin u).getD 0 ≤ low u then s(p, u) :: bridges else bridges) rest steps := rfl

lemma tarjanDfsLoop_cons_cons {n : ℕ} (A : AdjListGraph n) (fuel clock : ℕ)
    (tin : Fin n → Option ℕ) (low : Fin n → ℕ) (bridges : List (Sym2 (Fin n))) (u : Fin n)
    (parent : Option (Fin n)) (w : Fin n) (ws : List (Fin n))
    (rest : List (Fin n × Option (Fin n) × List (Fin n))) (steps : ℕ) :
    tarjanDfsLoop A (fuel + 1) clock tin low bridges ((u, parent, w :: ws) :: rest) steps =
      match tin w with
      | none =>
        tarjanDfsLoop A fuel (clock + 1) (Function.update tin w (some clock))
          (Function.update low w clock) bridges
          ((w, some u, A.adj w) :: (u, parent, ws) :: rest) (steps + 1)
      | some tw =>
        let low' := if parent = some w then low else Function.update low u (min (low u) tw)
        tarjanDfsLoop A fuel clock tin low' bridges ((u, parent, ws) :: rest) (steps + 1) := rfl

/-- Outer root-scanning loop for Tarjan's bridge-finding algorithm, launching a DFS from each
unvisited vertex in `roots` using DFS fuel `fuel`. -/
def tarjanRootsLoop {n : ℕ} (A : AdjListGraph n) (fuel : ℕ) :
    List (Fin n) → ℕ → (Fin n → Option ℕ) → (Fin n → ℕ) → List (Sym2 (Fin n)) → ℕ →
      ℕ × (Fin n → Option ℕ) × (Fin n → ℕ) × List (Sym2 (Fin n)) × ℕ
  | [], clock, tin, low, bridges, steps => (clock, tin, low, bridges, steps)
  | r :: rs, clock, tin, low, bridges, steps =>
    match tin r with
    | some _ => tarjanRootsLoop A fuel rs clock tin low bridges (steps + 1)
    | none =>
      let tin' := Function.update tin r (some clock)
      let low' := Function.update low r clock
      let res := tarjanDfsLoop A fuel (clock + 1) tin' low' bridges [(r, none, A.adj r)]
        (steps + 1)
      tarjanRootsLoop A fuel rs res.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2

@[simp, grind =]
lemma tarjanRootsLoop_nil {n : ℕ} (A : AdjListGraph n) (fuel clock : ℕ) (tin : Fin n → Option ℕ)
    (low : Fin n → ℕ) (bridges : List (Sym2 (Fin n))) (steps : ℕ) :
    tarjanRootsLoop A fuel [] clock tin low bridges steps =
      (clock, tin, low, bridges, steps) := rfl

lemma tarjanRootsLoop_cons {n : ℕ} (A : AdjListGraph n) (fuel : ℕ) (r : Fin n) (rs : List (Fin n))
    (clock : ℕ) (tin : Fin n → Option ℕ) (low : Fin n → ℕ) (bridges : List (Sym2 (Fin n)))
    (steps : ℕ) :
    tarjanRootsLoop A fuel (r :: rs) clock tin low bridges steps =
      match tin r with
      | some _ => tarjanRootsLoop A fuel rs clock tin low bridges (steps + 1)
      | none =>
        let tin' := Function.update tin r (some clock)
        let low' := Function.update low r clock
        let res := tarjanDfsLoop A fuel (clock + 1) tin' low' bridges [(r, none, A.adj r)]
          (steps + 1)
        tarjanRootsLoop A fuel rs res.1 res.2.1 res.2.2.1 res.2.2.2.1 res.2.2.2.2 := rfl

/-- Computable Tarjan $O(n + m)$ DFS bridge-finding algorithm on an adjacency-list graph
`A : AdjListGraph n`. Returns `(bridges, steps)` where `bridges` is the duplicate-free list of
bridge edges of `A` and `steps` counts neighbor-edge inspections plus root checks. -/
def tarjanBridges {n : ℕ} (A : AdjListGraph n) : List (Sym2 (Fin n)) × ℕ :=
  let fuel := n + ∑ v : Fin n, (A.adj v).length
  let res := tarjanRootsLoop A fuel (List.finRange n) 0 (fun _ ↦ none) (fun _ ↦ 0) [] 0
  (res.2.2.2.1, res.2.2.2.2)

/-- Definitional characterization of `tarjanBridges`. -/
lemma tarjanBridges_def {n : ℕ} (A : AdjListGraph n) :
    tarjanBridges A =
      let fuel := n + ∑ v : Fin n, (A.adj v).length
      let res := tarjanRootsLoop A fuel (List.finRange n) 0 (fun _ ↦ none) (fun _ ↦ 0) [] 0
      (res.2.2.2.1, res.2.2.2.2) := rfl

end TarjanAlg

/-! ### 2. Linear Step-Count Bounds -/

section Complexity

private def edgePot {n : ℕ} (A : AdjListGraph n) (tin : Fin n → Option ℕ)
    (stack : List (Fin n × Option (Fin n) × List (Fin n))) : ℕ :=
  (stack.map fun f ↦ f.2.2.length).sum +
    ∑ v ∈ Finset.univ.filter (fun v ↦ tin v = none), (A.adj v).length

private lemma sum_filter_update_some {n : ℕ} (f : Fin n → ℕ) (tin : Fin n → Option ℕ)
    {w : Fin n} (hw : tin w = none) (c : ℕ) :
    f w + ∑ v ∈ Finset.univ.filter (fun v ↦ Function.update tin w (some c) v = none), f v =
      ∑ v ∈ Finset.univ.filter (fun v ↦ tin v = none), f v := by
  have hfilt : Finset.univ.filter (fun v ↦ Function.update tin w (some c) v = none) =
      (Finset.univ.filter (fun v ↦ tin v = none)).erase w := by
    ext v; by_cases hvw : v = w <;> simp [hvw]
  rw [hfilt]; exact Finset.add_sum_erase _ _ (by simp [hw])

private lemma tarjanDfsLoop_steps_add_filter_le {n : ℕ} (A : AdjListGraph n) :
    ∀ (fuel clock : ℕ) (tin : Fin n → Option ℕ) (low : Fin n → ℕ)
      (bridges : List (Sym2 (Fin n))) (stack : List (Fin n × Option (Fin n) × List (Fin n)))
      (steps : ℕ),
      (tarjanDfsLoop A fuel clock tin low bridges stack steps).2.2.2.2 +
        ∑ v ∈ Finset.univ.filter
            (fun v ↦ (tarjanDfsLoop A fuel clock tin low bridges stack steps).2.1 v = none),
          (A.adj v).length ≤ steps + edgePot A tin stack
  | 0, clock, tin, low, bridges, stack, steps => by
    simp only [tarjanDfsLoop_zero, edgePot]; exact Nat.add_le_add_left (Nat.le_add_left _ _) _
  | _ + 1, clock, tin, low, bridges, [], steps => by
    simp only [tarjanDfsLoop_nil, edgePot, List.map_nil, List.sum_nil, zero_add]; exact le_rfl
  | fuel + 1, clock, tin, low, bridges, (u, parent, []) :: rest, steps => by
    cases parent with
    | none =>
      rw [tarjanDfsLoop_cons_nil_none]
      simpa [edgePot] using
        tarjanDfsLoop_steps_add_filter_le A fuel clock tin low bridges rest steps
    | some p =>
      rw [tarjanDfsLoop_cons_nil_some]
      simpa [edgePot] using tarjanDfsLoop_steps_add_filter_le A fuel clock tin
        (Function.update low p (min (low p) (low u)))
        (if (tin u).getD 0 ≤ low u then s(p, u) :: bridges else bridges) rest steps
  | fuel + 1, clock, tin, low, bridges, (u, parent, w :: ws) :: rest, steps => by
    rw [tarjanDfsLoop_cons_cons]
    cases htw : tin w with
    | none =>
      dsimp only
      have ih := tarjanDfsLoop_steps_add_filter_le A fuel (clock + 1)
        (Function.update tin w (some clock)) (Function.update low w clock) bridges
        ((w, some u, A.adj w) :: (u, parent, ws) :: rest) (steps + 1)
      have hsum := sum_filter_update_some (fun v ↦ (A.adj v).length) tin htw clock
      simp only [edgePot, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
    | some tw =>
      dsimp only
      have ih := tarjanDfsLoop_steps_add_filter_le A fuel clock tin
        (if parent = some w then low else Function.update low u (min (low u) tw))
        bridges ((u, parent, ws) :: rest) (steps + 1)
      simp only [edgePot, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

private lemma tarjanRootsLoop_steps_add_filter_le {n : ℕ} (A : AdjListGraph n) (fuel : ℕ) :
    ∀ (roots : List (Fin n)) (clock : ℕ) (tin : Fin n → Option ℕ) (low : Fin n → ℕ)
      (bridges : List (Sym2 (Fin n))) (steps : ℕ),
      (tarjanRootsLoop A fuel roots clock tin low bridges steps).2.2.2.2 +
        ∑ v ∈ Finset.univ.filter
            (fun v ↦ (tarjanRootsLoop A fuel roots clock tin low bridges steps).2.1 v = none),
          (A.adj v).length ≤
        steps + roots.length + ∑ v ∈ Finset.univ.filter (fun v ↦ tin v = none), (A.adj v).length
  | [], clock, tin, low, bridges, steps => by
    simp only [tarjanRootsLoop_nil, List.length_nil, add_zero]; exact le_rfl
  | r :: rs, clock, tin, low, bridges, steps => by
    rw [tarjanRootsLoop_cons]
    cases htr : tin r with
    | some _ =>
      dsimp only
      have ih := tarjanRootsLoop_steps_add_filter_le A fuel rs clock tin low bridges (steps + 1)
      simp only [List.length_cons]; omega
    | none =>
      dsimp only
      set res := tarjanDfsLoop A fuel (clock + 1) (Function.update tin r (some clock))
        (Function.update low r clock) bridges [(r, none, A.adj r)] (steps + 1)
      have ih := tarjanRootsLoop_steps_add_filter_le A fuel rs res.1 res.2.1 res.2.2.1
        res.2.2.2.1 res.2.2.2.2
      have hdfs := tarjanDfsLoop_steps_add_filter_le A fuel (clock + 1)
        (Function.update tin r (some clock)) (Function.update low r clock) bridges
        [(r, none, A.adj r)] (steps + 1)
      have hsum := sum_filter_update_some (fun v ↦ (A.adj v).length) tin htr clock
      simp only [edgePot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        at hdfs
      simp only [List.length_cons]; dsimp only [res] at ih hdfs; omega

/-- General linear step-count bound for `tarjanBridges`: on any adjacency-list graph
`A : AdjListGraph n`, the total number of neighbor inspections and root checks is at most
`n + ∑ v : Fin n, (A.adj v).length`. -/
theorem tarjanBridges_steps_le {n : ℕ} (A : AdjListGraph n) :
    (tarjanBridges A).2 ≤ n + ∑ v : Fin n, (A.adj v).length := by
  rw [tarjanBridges_def]; dsimp only
  have h := tarjanRootsLoop_steps_add_filter_le A (n + ∑ v : Fin n, (A.adj v).length)
    (List.finRange n) 0 (fun _ ↦ none) (fun _ ↦ 0) [] 0
  simp only [zero_add, List.length_finRange, Finset.filter_true] at h; omega

/-- On a connected graph represented by `A`, `tarjanBridges A` performs at most
`2 * ∑ v : Fin n, (A.adj v).length + 1` steps ($O(m)$ work). -/
theorem tarjanBridges_steps_le_of_connected {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hA : A.Represents G) :
    (tarjanBridges A).2 ≤ 2 * ∑ v : Fin n, (A.adj v).length + 1 := by
  have hbase := tarjanBridges_steps_le A
  obtain ⟨v₀⟩ := hG.nonempty
  have hn_pos : 0 < n := v₀.pos
  by_cases hn1 : n = 1
  · subst hn1; omega
  · have hn2 : 2 ≤ n := by omega
    have hdeg : ∀ v : Fin n, 1 ≤ (A.adj v).length := fun v ↦ by
      have hex : ∃ w : Fin n, w ≠ v := by
        by_cases hv0 : v = ⟨0, hn_pos⟩
        · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [hv0, Fin.ext_iff] at h⟩
        · exact ⟨⟨0, hn_pos⟩, Ne.symm hv0⟩
      obtain ⟨w, hne_w⟩ := hex
      obtain ⟨p⟩ := hG v w
      exact List.length_pos_iff.mpr
        (List.ne_nil_of_mem ((hA.mem_adj_iff v p.snd).mpr (p.adj_snd (p.not_nil_of_ne hne_w.symm))))
    have hsum_ge : n ≤ ∑ v : Fin n, (A.adj v).length := by
      calc n = ∑ _v : Fin n, 1 := by simp
        _ ≤ ∑ v : Fin n, (A.adj v).length := Finset.sum_le_sum fun v _ ↦ hdeg v
    omega

end Complexity

/-! ### 3. DFS Invariants, Fuel Sufficiency, and Bridge Characterization -/

section Invariant

private inductive PmapLe {n : ℕ} (pmap : Fin n → Option (Fin n)) (u : Fin n) : Fin n → Prop
  | refl : PmapLe pmap u u
  | step {v w : Fin n} : PmapLe pmap u v → pmap w = some v → PmapLe pmap u w

private lemma PmapLe.trans {n : ℕ} {pmap : Fin n → Option (Fin n)} {a b c : Fin n}
    (hab : PmapLe pmap a b) (hbc : PmapLe pmap b c) : PmapLe pmap a c := by
  induction hbc with
  | refl => exact hab
  | step _ hvw ih => exact .step ih hvw

private lemma PmapLe.mono_update {n : ℕ} {pmap : Fin n → Option (Fin n)} {w : Fin n}
    (hw : pmap w = none) (p_opt : Option (Fin n)) {a b : Fin n} (hab : PmapLe pmap a b) :
    PmapLe (Function.update pmap w p_opt) a b := by
  induction hab with
  | refl => exact .refl
  | @step x y _ hxy ih =>
    have hne : y ≠ w := fun h ↦ by simp [h, hw] at hxy
    exact .step ih (by simp [hne, hxy])

private def stackChain {n : ℕ} : List (Fin n × Option (Fin n) × List (Fin n)) → Prop
  | [] | [(_, none, _)] => True
  | [(_, some _, _)] | (_, none, _) :: _ :: _ => False
  | (_, some p, _) :: (p', gp, prem) :: rest =>
    p = p' ∧ stackChain ((p', gp, prem) :: rest)

private lemma stackChain_cons_rem {n : ℕ} {u : Fin n} {p : Option (Fin n)}
    {rem₁ rem₂ : List (Fin n)} {rest : List (Fin n × Option (Fin n) × List (Fin n))} :
    stackChain ((u, p, rem₁) :: rest) ↔ stackChain ((u, p, rem₂) :: rest) := by
  cases rest <;> cases p <;> simp [stackChain]

private def remOf {n : ℕ} : List (Fin n × Option (Fin n) × List (Fin n)) → Fin n → List (Fin n)
  | [], _ => []
  | (u, _, rem) :: rest, x => if x = u then rem else remOf rest x

private def activeChildOf {n : ℕ} :
    List (Fin n × Option (Fin n) × List (Fin n)) → Fin n → Option (Fin n)
  | [], _ | [_], _ => none
  | (c, _, _) :: (p, gp, prem) :: rest, x =>
    if x = p then some c else activeChildOf ((p, gp, prem) :: rest) x

private lemma remOf_eq_nil_of_notMem {n : ℕ}
    {stack : List (Fin n × Option (Fin n) × List (Fin n))} {x : Fin n}
    (hx : x ∉ stack.map Prod.fst) : remOf stack x = [] := by
  induction stack with
  | nil => rfl
  | cons f rest ih =>
    rcases f with ⟨u, parent, rem⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    simp only [remOf, hx.1, ↓reduceIte]; exact ih hx.2

private lemma activeChildOf_eq_none_of_notMem {n : ℕ}
    {stack : List (Fin n × Option (Fin n) × List (Fin n))} {x : Fin n}
    (hx : x ∉ stack.map Prod.fst) : activeChildOf stack x = none := by
  induction stack with
  | nil => rfl
  | cons f rest ih =>
    cases rest with
    | nil => rfl
    | cons g rest' =>
      rcases f with ⟨c, pc, remc⟩; rcases g with ⟨p, gp, prem⟩
      have hx_rest : x ∉ ((p, gp, prem) :: rest').map Prod.fst :=
        fun h ↦ hx (List.mem_cons_of_mem _ h)
      have hne : x ≠ p := fun h ↦ hx_rest (by simp [h])
      simp only [activeChildOf, hne, ↓reduceIte]; exact ih hx_rest

private lemma activeChildOf_head {n : ℕ} {u : Fin n} {parent : Option (Fin n)}
    {rem : List (Fin n)} {rest : List (Fin n × Option (Fin n) × List (Fin n))}
    (hnd : ((u, parent, rem) :: rest).map Prod.fst |>.Nodup) :
    activeChildOf ((u, parent, rem) :: rest) u = none := by
  cases rest with
  | nil => rfl
  | cons g rest' =>
    rcases g with ⟨p, gp, prem⟩
    have hu_rest : u ∉ ((p, gp, prem) :: rest').map Prod.fst := (List.nodup_cons.mp hnd).1
    have hne : u ≠ p := fun h ↦ hu_rest (by simp [h])
    simp only [activeChildOf, hne, ↓reduceIte]; exact activeChildOf_eq_none_of_notMem hu_rest

private lemma pmapLe_head_of_mem_stack {n : ℕ} {pmap : Fin n → Option (Fin n)}
    {stack : List (Fin n × Option (Fin n) × List (Fin n))}
    (hpm : ∀ f ∈ stack, pmap f.1 = f.2.1) (hch : stackChain stack)
    {u : Fin n} {parent : Option (Fin n)} {rem : List (Fin n)}
    {rest : List (Fin n × Option (Fin n) × List (Fin n))}
    (hs : stack = (u, parent, rem) :: rest) {a : Fin n} (ha : a ∈ stack.map Prod.fst) :
    PmapLe pmap a u := by
  subst hs
  induction rest generalizing u parent rem with
  | nil =>
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha; subst ha; exact .refl
  | cons g rest' ih =>
    rcases g with ⟨p, gp, prem⟩
    cases parent with
    | none => exact absurd hch False.elim
    | some p' =>
      rcases hch with ⟨rfl, hch'⟩
      simp only [List.map_cons, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · exact .refl
      · have hpu : pmap u = some p' := hpm (u, some p', rem) (by simp)
        exact .step (ih (fun f hf ↦ hpm f (List.mem_cons_of_mem _ hf)) hch' (by simpa using ha'))
          hpu

private structure BaseInv {n : ℕ} (G : SimpleGraph (Fin n)) (clock : ℕ)
    (tin : Fin n → Option ℕ) (low : Fin n → ℕ) (pmap : Fin n → Option (Fin n)) : Prop where
  tin_lt_clock : ∀ v t, tin v = some t → t < clock
  tin_inj : ∀ u v t, tin u = some t → tin v = some t → u = v
  low_le_tin : ∀ v t, tin v = some t → low v ≤ t
  pmap_none_of_tin_none : ∀ v, tin v = none → pmap v = none
  pmap_some : ∀ v pv, pmap v = some pv →
    G.Adj pv v ∧ ∃ tpv tv, tin pv = some tpv ∧ tin v = some tv ∧ tpv < tv
  low_witness : ∀ x tx, tin x = some tx →
    low x = tx ∨
      ∃ y z tz, PmapLe pmap x y ∧ G.Adj y z ∧ (tin y).isSome ∧ tin z = some tz ∧
        some z ≠ pmap y ∧ low x = tz

private structure TarjanInv {n : ℕ} (G : SimpleGraph (Fin n))
    (clock : ℕ) (tin : Fin n → Option ℕ) (low : Fin n → ℕ) (bridges : List (Sym2 (Fin n)))
    (stack : List (Fin n × Option (Fin n) × List (Fin n)))
    (pmap : Fin n → Option (Fin n)) : Prop extends BaseInv G clock tin low pmap where
  stack_nodup : (stack.map Prod.fst).Nodup
  stack_visited : ∀ f ∈ stack, (tin f.1).isSome
  stack_pmap : ∀ f ∈ stack, pmap f.1 = f.2.1
  stack_adj : ∀ f ∈ stack, f.2.2.Nodup ∧ ∀ w ∈ f.2.2, G.Adj f.1 w
  stack_chain : stackChain stack
  visited_neighbors : ∀ x, (tin x).isSome → ∀ w, G.Adj x w → w ∉ remOf stack x → (tin w).isSome
  low_child_le : ∀ x c, (tin x).isSome → pmap c = some x → some c ≠ activeChildOf stack x →
    (tin c).isSome ∧ c ∉ stack.map Prod.fst ∧ low x ≤ low c
  low_adj_le : ∀ x w tw, (tin x).isSome → G.Adj x w → w ∉ remOf stack x → tin w = some tw →
    some w ≠ pmap x → some w ≠ activeChildOf stack x → low x ≤ tw
  ancestor_of_adj_lt : ∀ a b ta tb, G.Adj a b → tin a = some ta → tin b = some tb → ta < tb →
    PmapLe pmap a b
  bridges_spec : bridges.Nodup ∧
    ∀ e, e ∈ bridges ↔
      ∃ p u, e = s(p, u) ∧ pmap u = some p ∧ (tin u).isSome ∧
        u ∉ stack.map Prod.fst ∧ ∃ tu, tin u = some tu ∧ tu ≤ low u

private lemma PmapLe.tin_le {n : ℕ} {G : SimpleGraph (Fin n)} {tin : Fin n → Option ℕ}
    {pmap : Fin n → Option (Fin n)}
    (hp : ∀ v pv, pmap v = some pv →
      G.Adj pv v ∧ ∃ tpv tv, tin pv = some tpv ∧ tin v = some tv ∧ tpv < tv)
    {a b : Fin n} (hab : PmapLe pmap a b) {ta : ℕ} (hta : tin a = some ta) :
    ∃ tb, tin b = some tb ∧ ta ≤ tb := by
  induction hab with
  | refl => exact ⟨ta, hta, le_rfl⟩
  | @step v w _ hvw ih =>
    obtain ⟨tv, htv, hle⟩ := ih; obtain ⟨_, tpv, tw, htpv, htw, hlt⟩ := hp w v hvw
    rw [htv, Option.some.injEq] at htpv; exact ⟨tw, htw, by omega⟩

private lemma PmapLe.tin_lt_of_ne {n : ℕ} {G : SimpleGraph (Fin n)} {tin : Fin n → Option ℕ}
    {pmap : Fin n → Option (Fin n)}
    (hp : ∀ v pv, pmap v = some pv →
      G.Adj pv v ∧ ∃ tpv tv, tin pv = some tpv ∧ tin v = some tv ∧ tpv < tv)
    {a b : Fin n} (hab : PmapLe pmap a b) (hne : a ≠ b) {ta tb : ℕ}
    (hta : tin a = some ta) (htb : tin b = some tb) : ta < tb := by
  cases hab with
  | refl => exact absurd rfl hne
  | @step v _ hav hvb =>
    obtain ⟨tv, htv, hle⟩ := hav.tin_le hp hta
    obtain ⟨_, tpv, tb', htpv, htb', hlt⟩ := hp b v hvb
    rw [htv, Option.some.injEq] at htpv; rw [htb, Option.some.injEq] at htb'; omega

private lemma PmapLe.anc_of_le {n : ℕ} {G : SimpleGraph (Fin n)} {tin : Fin n → Option ℕ}
    {pmap : Fin n → Option (Fin n)}
    (hp : ∀ v pv, pmap v = some pv →
      G.Adj pv v ∧ ∃ tpv tv, tin pv = some tpv ∧ tin v = some tv ∧ tpv < tv)
    {a b y : Fin n} (hay : PmapLe pmap a y) (hby : PmapLe pmap b y)
    {ta tb : ℕ} (hta : tin a = some ta) (htb : tin b = some tb) (hle : ta ≤ tb) :
    PmapLe pmap a b := by
  induction hay generalizing b tb with
  | refl =>
    by_cases hba : b = a
    · subst hba; exact .refl
    · have := hby.tin_lt_of_ne hp hba htb hta; omega
  | @step v w hav hvw ih =>
    cases hby with
    | refl => exact .step hav hvw
    | @step v' _ hbv' hvw' =>
      rw [hvw, Option.some.injEq] at hvw'; subst hvw'; exact ih hbv' htb hle

private lemma PmapLe.exists_walk_le_le {n : ℕ} {G : SimpleGraph (Fin n)} {tin : Fin n → Option ℕ}
    {pmap : Fin n → Option (Fin n)}
    (hp : ∀ v pv, pmap v = some pv →
      G.Adj pv v ∧ ∃ tpv tv, tin pv = some tpv ∧ tin v = some tv ∧ tpv < tv)
    {a b : Fin n} (hab : PmapLe pmap a b) {ta tb : ℕ}
    (hta : tin a = some ta) (htb : tin b = some tb) :
    ∃ q : G.Walk a b, ∀ x ∈ q.support, ∃ tx, tin x = some tx ∧ ta ≤ tx ∧ tx ≤ tb := by
  induction hab generalizing tb with
  | refl =>
    rw [hta, Option.some.injEq] at htb; subst htb
    refine ⟨Walk.nil, fun x hx ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx
    exact ⟨ta, hta, le_rfl, le_rfl⟩
  | @step v w hav hvw ih =>
    obtain ⟨hadj, tpv, tw', htpv, htw', hlt⟩ := hp w v hvw
    obtain ⟨tv, htv, hle_av⟩ := hav.tin_le hp hta
    rw [htv, Option.some.injEq] at htpv; rw [htb, Option.some.injEq] at htw'
    obtain ⟨q, hq⟩ := ih htv
    refine ⟨q.concat hadj, fun x hx ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨tx, htx, h1, h2⟩ := hq x hx; exact ⟨tx, htx, h1, by omega⟩
    · exact ⟨tb, htb, by omega, le_rfl⟩

private lemma baseInv_discover {n : ℕ} {G : SimpleGraph (Fin n)} {clock : ℕ}
    {tin : Fin n → Option ℕ} {low : Fin n → ℕ} {pmap : Fin n → Option (Fin n)}
    (hb : BaseInv G clock tin low pmap) {w : Fin n} (htw : tin w = none)
    (p_opt : Option (Fin n))
    (hpar : ∀ pv, p_opt = some pv → G.Adj pv w ∧ ∃ tpv, tin pv = some tpv ∧ tpv < clock) :
    BaseInv G (clock + 1) (Function.update tin w (some clock)) (Function.update low w clock)
      (Function.update pmap w p_opt) := by
  have hpw : pmap w = none := hb.pmap_none_of_tin_none w htw
  refine
    { tin_lt_clock := fun v t ht ↦ ?_, tin_inj := fun a b t ha hb' ↦ ?_
      low_le_tin := fun v t ht ↦ ?_, pmap_none_of_tin_none := fun v hv ↦ ?_
      pmap_some := fun v pv hp ↦ ?_, low_witness := fun x tx hx ↦ ?_ }
  · by_cases hvw : v = w
    · subst hvw; simp at ht; omega
    · simp only [Function.update_of_ne hvw] at ht
      exact (hb.tin_lt_clock v t ht).trans (Nat.lt_succ_self _)
  · by_cases haw : a = w <;> by_cases hbw : b = w
    · exact haw.trans hbw.symm
    · subst haw; simp only [Function.update_self, Option.some.injEq] at ha
      simp only [Function.update_of_ne hbw] at hb'; have := hb.tin_lt_clock b t hb'; omega
    · subst hbw; simp only [Function.update_self, Option.some.injEq] at hb'
      simp only [Function.update_of_ne haw] at ha; have := hb.tin_lt_clock a t ha; omega
    · simp only [Function.update_of_ne haw] at ha; simp only [Function.update_of_ne hbw] at hb'
      exact hb.tin_inj a b t ha hb'
  · by_cases hvw : v = w
    · subst hvw; simp only [Function.update_self, Option.some.injEq] at ht; simp [← ht]
    · simp only [Function.update_of_ne hvw] at ht ⊢; exact hb.low_le_tin v t ht
  · by_cases hvw : v = w
    · subst hvw; simp at hv
    · simp only [Function.update_of_ne hvw] at hv ⊢; exact hb.pmap_none_of_tin_none v hv
  · by_cases hvw : v = w
    · subst hvw; simp only [Function.update_self] at hp
      obtain ⟨hadj, tpv, htpv, hlt⟩ := hpar pv hp
      have hpv_ne : pv ≠ v := fun h ↦ by simp [h, htw] at htpv
      exact ⟨hadj, tpv, clock, by simp [hpv_ne, htpv], by simp, hlt⟩
    · simp only [Function.update_of_ne hvw] at hp
      obtain ⟨hadj, tpv, tv, htpv, htv, hlt⟩ := hb.pmap_some v pv hp
      have hpv_ne : pv ≠ w := fun h ↦ by simp [h, htw] at htpv
      exact ⟨hadj, tpv, tv, by simp [hpv_ne, htpv], by simp [hvw, htv], hlt⟩
  · by_cases hxw : x = w
    · subst hxw; simp only [Function.update_self, Option.some.injEq] at hx; left; simp [hx]
    · simp only [Function.update_of_ne hxw] at hx
      rcases hb.low_witness x tx hx with h | ⟨y, z, tz, hxy, hyz, hys, htz, hzp, hlow⟩
      · left; simp [hxw, h]
      · have hyw : y ≠ w := fun h ↦ by simp [h, htw] at hys
        have hzw : z ≠ w := fun h ↦ by simp [h, htw] at htz
        right; exact ⟨y, z, tz, hxy.mono_update hpw p_opt, hyz, by simp [hyw, hys],
          by simp [hzw, htz], by simp [hyw, hzp], by simp [hxw, hlow]⟩

private lemma baseInv_lowerLow {n : ℕ} {G : SimpleGraph (Fin n)} {clock : ℕ}
    {tin : Fin n → Option ℕ} {low : Fin n → ℕ} {pmap : Fin n → Option (Fin n)}
    (hb : BaseInv G clock tin low pmap) (v : Fin n) (newLow : ℕ) (hle : newLow ≤ low v)
    (hwit : ∀ tv, tin v = some tv → newLow = tv ∨
      ∃ y z tz, PmapLe pmap v y ∧ G.Adj y z ∧ (tin y).isSome ∧ tin z = some tz ∧
        some z ≠ pmap y ∧ newLow = tz) :
    BaseInv G clock tin (Function.update low v newLow) pmap where
  tin_lt_clock := hb.tin_lt_clock
  tin_inj := hb.tin_inj
  low_le_tin x t hx := by
    by_cases hxv : x = v
    · subst x; simp only [Function.update_self]; exact hle.trans (hb.low_le_tin v t hx)
    · simp only [Function.update_of_ne hxv]; exact hb.low_le_tin x t hx
  pmap_none_of_tin_none := hb.pmap_none_of_tin_none
  pmap_some := hb.pmap_some
  low_witness x tx hx := by
    by_cases hxv : x = v
    · subst x; simp only [Function.update_self]; exact hwit tx hx
    · simp only [Function.update_of_ne hxv]; exact hb.low_witness x tx hx

private lemma bridges_spec_update_low {n : ℕ} {tin : Fin n → Option ℕ} {low : Fin n → ℕ}
    {bridges : List (Sym2 (Fin n))} {stack : List (Fin n × Option (Fin n) × List (Fin n))}
    {pmap : Fin n → Option (Fin n)} {v : Fin n} (hv : v ∈ stack.map Prod.fst) (newLow : ℕ)
    (hb : bridges.Nodup ∧ ∀ e, e ∈ bridges ↔ ∃ p u, e = s(p, u) ∧ pmap u = some p ∧
      (tin u).isSome ∧ u ∉ stack.map Prod.fst ∧ ∃ tu, tin u = some tu ∧ tu ≤ low u) :
    bridges.Nodup ∧ ∀ e, e ∈ bridges ↔ ∃ p u, e = s(p, u) ∧ pmap u = some p ∧
      (tin u).isSome ∧ u ∉ stack.map Prod.fst ∧
      ∃ tu, tin u = some tu ∧ tu ≤ Function.update low v newLow u := by
  refine ⟨hb.1, fun e ↦ (hb.2 e).trans (exists₂_congr fun p u ↦ ?_)⟩
  constructor
  · rintro ⟨rfl, hpu, hus, hu_not, tu, htu, hle⟩
    have huv : u ≠ v := fun h ↦ hu_not (h ▸ hv)
    exact ⟨rfl, hpu, hus, hu_not, tu, htu, by simp [huv, hle]⟩
  · rintro ⟨rfl, hpu, hus, hu_not, tu, htu, hle⟩
    have huv : u ≠ v := fun h ↦ hu_not (h ▸ hv)
    simp only [Function.update_of_ne huv] at hle
    exact ⟨rfl, hpu, hus, hu_not, tu, htu, hle⟩

private lemma tarjanInv_init {n : ℕ} {G : SimpleGraph (Fin n)} :
    TarjanInv G 0 (fun _ ↦ none) (fun _ ↦ 0) [] [] (fun _ ↦ none) where
  tin_lt_clock _ _ ht := by simp at ht
  tin_inj _ _ _ hu := by simp at hu
  low_le_tin _ _ ht := by simp at ht
  pmap_none_of_tin_none _ _ := rfl
  pmap_some _ _ hp := by simp at hp
  low_witness _ _ hx := by simp at hx
  stack_nodup := List.nodup_nil
  stack_visited _ hf := by simp at hf
  stack_pmap _ hf := by simp at hf
  stack_adj _ hf := by simp at hf
  stack_chain := trivial
  visited_neighbors _ hx := by simp at hx
  low_child_le _ _ hx := by simp at hx
  low_adj_le _ _ _ hx := by simp at hx
  ancestor_of_adj_lt _ _ _ _ _ ha := by simp at ha
  bridges_spec := ⟨List.nodup_nil, fun _ ↦ by simp⟩

private lemma tarjanInv_pushRoot {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {clock : ℕ} {tin : Fin n → Option ℕ} {low : Fin n → ℕ}
    {bridges : List (Sym2 (Fin n))} {pmap : Fin n → Option (Fin n)}
    (hinv : TarjanInv G clock tin low bridges [] pmap) {r : Fin n} (htr : tin r = none) :
    TarjanInv G (clock + 1) (Function.update tin r (some clock)) (Function.update low r clock)
      bridges [(r, none, A.adj r)] pmap := by
  have hpmap_r : pmap r = none := hinv.pmap_none_of_tin_none r htr
  have hpmap_eq : Function.update pmap r none = pmap := by
    funext x; by_cases h : x = r <;> simp [h, hpmap_r]
  have hbase := baseInv_discover hinv.toBaseInv htr none (fun _ h ↦ by simp at h)
  rw [hpmap_eq] at hbase
  have hnot_adj : ∀ {x}, (tin x).isSome → ¬ G.Adj x r := fun {x} hx hadj ↦ by
    have := hinv.visited_neighbors x hx r hadj (by simp [remOf]); simp [htr] at this
  refine
    { toBaseInv := hbase, stack_nodup := by simp
      stack_visited _ hf := by simp only [List.mem_singleton] at hf; subst hf; simp
      stack_pmap _ hf := by simp only [List.mem_singleton] at hf; subst hf; exact hpmap_r
      stack_adj _ hf := by
        simp only [List.mem_singleton] at hf; subst hf
        exact ⟨hA.nodup r, fun w hw ↦ (hA.mem_adj_iff r w).mp hw⟩
      stack_chain := trivial
      visited_neighbors := fun x hx w hadj hnr ↦ ?_, low_child_le := fun x c hx hpc _ ↦ ?_
      low_adj_le := fun x w tw hx hadj hnr htw hnep _ ↦ ?_
      ancestor_of_adj_lt := fun a b ta tb hadj ha hb hlt ↦ ?_
      bridges_spec := ⟨hinv.bridges_spec.1, fun e ↦ ?_⟩ }
  · by_cases hxr : x = r
    · subst x; exact absurd ((hA.mem_adj_iff r w).mpr hadj) (by simpa [remOf] using hnr)
    · simp only [Function.update_of_ne hxr] at hx
      have hws := hinv.visited_neighbors x hx w hadj (by simp [remOf])
      by_cases hwr : w = r <;> simp [hwr, hws]
  · by_cases hxr : x = r
    · subst x; obtain ⟨_, _, _, htpv, _, _⟩ := hinv.pmap_some c r hpc; simp [htr] at htpv
    · simp only [Function.update_of_ne hxr] at hx
      obtain ⟨hcs, hcn, hle⟩ := hinv.low_child_le x c hx hpc (by simp [activeChildOf])
      have hcr : c ≠ r := fun h ↦ by simp [h, htr] at hcs
      exact ⟨by simp [hcr, hcs], by simp [hcr], by simp [hxr, hcr, hle]⟩
  · by_cases hxr : x = r
    · subst x; exact absurd ((hA.mem_adj_iff r w).mpr hadj) (by simpa [remOf] using hnr)
    · simp only [Function.update_of_ne hxr] at hx
      have hwr : w ≠ r := fun h ↦ hnot_adj hx (h ▸ hadj)
      simp only [Function.update_of_ne hwr] at htw; simp only [Function.update_of_ne hxr]
      exact hinv.low_adj_le x w tw hx hadj (by simp [remOf]) htw hnep (by simp [activeChildOf])
  · by_cases har : a = r <;> by_cases hbr : b = r
    · subst har hbr; exact absurd rfl hadj.ne
    · subst har; simp only [Function.update_self, Option.some.injEq] at ha
      simp only [Function.update_of_ne hbr] at hb; have := hinv.tin_lt_clock b tb hb; omega
    · subst hbr; simp only [Function.update_of_ne har] at ha
      exact absurd hadj (hnot_adj (by simp [ha]))
    · simp only [Function.update_of_ne har] at ha; simp only [Function.update_of_ne hbr] at hb
      exact hinv.ancestor_of_adj_lt a b ta tb hadj ha hb hlt
  · rw [hinv.bridges_spec.2]
    constructor
    · rintro ⟨p, u, rfl, hpu, hus, _, tu, htu, hle⟩
      have hur : u ≠ r := fun h ↦ by simp [h, htr] at hus
      exact ⟨p, u, rfl, hpu, by simp [hur, hus], by simp [hur],
        tu, by simp [hur, htu], by simp [hur, hle]⟩
    · rintro ⟨p, u, rfl, hpu, hus, hun, tu, htu, hle⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hun
      simp only [Function.update_of_ne hun] at hus htu hle
      exact ⟨p, u, rfl, hpu, hus, by simp, tu, htu, hle⟩

private lemma tarjanInv_step_nil_none {n : ℕ} {G : SimpleGraph (Fin n)}
    {clock : ℕ} {tin : Fin n → Option ℕ} {low : Fin n → ℕ}
    {bridges : List (Sym2 (Fin n))} {u : Fin n}
    {rest : List (Fin n × Option (Fin n) × List (Fin n))} {pmap : Fin n → Option (Fin n)}
    (hinv : TarjanInv G clock tin low bridges ((u, none, []) :: rest) pmap) :
    TarjanInv G clock tin low bridges rest pmap := by
  have hrest : rest = [] := by
    cases rest with | nil => rfl | cons _ _ => exact absurd hinv.stack_chain False.elim
  subst hrest
  have hu_pmap : pmap u = none := hinv.stack_pmap (u, none, []) (by simp)
  have hrem : ∀ x, remOf [(u, none, [])] x = remOf [] x := fun x ↦ by
    by_cases hxu : x = u <;> simp [remOf, hxu]
  refine
    { toBaseInv := hinv.toBaseInv, stack_nodup := List.nodup_nil
      stack_visited _ hf := by simp at hf, stack_pmap _ hf := by simp at hf
      stack_adj _ hf := by simp at hf, stack_chain := trivial
      visited_neighbors x hx w hadj hnr :=
        hinv.visited_neighbors x hx w hadj (by simpa [hrem] using hnr)
      low_child_le x c hx hpc _ :=
        ⟨(hinv.low_child_le x c hx hpc (by simp [activeChildOf])).1, by simp,
         (hinv.low_child_le x c hx hpc (by simp [activeChildOf])).2.2⟩
      low_adj_le x w tw hx hadj hnr htw hnep _ :=
        hinv.low_adj_le x w tw hx hadj (by simpa [hrem] using hnr) htw hnep
          (by simp [activeChildOf])
      ancestor_of_adj_lt := hinv.ancestor_of_adj_lt
      bridges_spec := ⟨hinv.bridges_spec.1, fun e ↦ ?_⟩ }
  rw [hinv.bridges_spec.2]
  constructor
  · rintro ⟨p, u', rfl, hpu', hus', _, tu', htu', hle⟩
    exact ⟨p, u', rfl, hpu', hus', by simp, tu', htu', hle⟩
  · rintro ⟨p, u', rfl, hpu', hus', _, tu', htu', hle⟩
    have hu'_ne : u' ≠ u := fun h ↦ by simp [h, hu_pmap] at hpu'
    exact ⟨p, u', rfl, hpu', hus', by simp [hu'_ne], tu', htu', hle⟩

private lemma tarjanInv_step_nil_some {n : ℕ} {G : SimpleGraph (Fin n)}
    {clock : ℕ} {tin : Fin n → Option ℕ} {low : Fin n → ℕ}
    {bridges : List (Sym2 (Fin n))} {u p : Fin n}
    {rest : List (Fin n × Option (Fin n) × List (Fin n))} {pmap : Fin n → Option (Fin n)}
    (hinv : TarjanInv G clock tin low bridges ((u, some p, []) :: rest) pmap) :
    TarjanInv G clock tin (Function.update low p (min (low p) (low u)))
      (if (tin u).getD 0 ≤ low u then s(p, u) :: bridges else bridges) rest pmap := by
  rcases rest with _ | ⟨⟨p', gp, prem⟩, rest'⟩
  · exact absurd hinv.stack_chain False.elim
  have hchain := hinv.stack_chain; simp only [stackChain] at hchain
  rcases hchain with ⟨rfl, hchain'⟩
  have hnd_full := hinv.stack_nodup; simp only [List.map_cons, List.nodup_cons] at hnd_full
  rcases hnd_full with ⟨hu_not_rest, hrest_nd⟩
  have hu_ne_p : u ≠ p := fun h ↦ hu_not_rest (by simp [h])
  have hlow'_le : ∀ x, Function.update low p (min (low p) (low u)) x ≤ low x := fun x ↦ by
    by_cases hxp : x = p <;> simp [hxp]
  have hpmap_u : pmap u = some p := hinv.stack_pmap (u, some p, []) (by simp)
  obtain ⟨tu, htu⟩ := Option.isSome_iff_exists.mp (hinv.stack_visited (u, some p, []) (by simp))
  obtain ⟨_, tpu, tu', htpu, htu', _⟩ := hinv.pmap_some u p hpmap_u
  rw [htu, Option.some.injEq] at htu'; subst htu'
  have hbase := baseInv_lowerLow hinv.toBaseInv p (min (low p) (low u)) (min_le_left _ _)
    fun tx hx ↦ by
      by_cases hle : low p ≤ low u
      · rw [min_eq_left hle]; exact hinv.low_witness p tx hx
      · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le hle))]
        have hlp_le := hinv.low_le_tin p tpu htpu
        rcases hinv.low_witness u tu htu with h | ⟨y, z, tz, huy, hyz, hys, htz, hzp, hlu_eq⟩
        · exfalso; omega
        · exact Or.inr ⟨y, z, tz, .trans (.step .refl hpmap_u) huy, hyz, hys, htz, hzp, hlu_eq⟩
  have hrem : ∀ x, remOf ((u, some p, []) :: (p, gp, prem) :: rest') x =
      remOf ((p, gp, prem) :: rest') x := fun x ↦ by
    by_cases hxu : x = u
    · subst x; simp only [remOf, ↓reduceIte]
      exact (remOf_eq_nil_of_notMem (show u ∉ ((p, gp, prem) :: rest').map Prod.fst from
        hu_not_rest)).symm
    · simp [remOf, hxu]
  have hact_p : activeChildOf ((p, gp, prem) :: rest') p = none :=
    activeChildOf_head (List.nodup_cons.mpr hrest_nd)
  have hact_ne : ∀ {x}, x ≠ p → activeChildOf ((u, some p, []) :: (p, gp, prem) :: rest') x =
      activeChildOf ((p, gp, prem) :: rest') x := fun h ↦ by simp [activeChildOf, h]
  have hbridges_nd : (if (tin u).getD 0 ≤ low u then s(p, u) :: bridges else bridges).Nodup := by
    split_ifs with hle
    · rw [List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, hinv.bridges_spec.1⟩
      obtain ⟨p₀, u₀, heq, _, _, hu₀_not, _⟩ := (hinv.bridges_spec.2 s(p, u)).mp hmem
      have hu₀_mem : u₀ ∈ s(p, u) := heq ▸ Sym2.mem_mk_right p₀ u₀
      simp only [Sym2.mem_iff] at hu₀_mem
      rcases hu₀_mem with rfl | rfl <;> exact hu₀_not (by simp)
    · exact hinv.bridges_spec.1
  refine
    { toBaseInv := hbase, stack_nodup := List.nodup_cons.mpr hrest_nd
      stack_visited _ hf := hinv.stack_visited _ (List.mem_cons_of_mem _ hf)
      stack_pmap _ hf := hinv.stack_pmap _ (List.mem_cons_of_mem _ hf)
      stack_adj _ hf := hinv.stack_adj _ (List.mem_cons_of_mem _ hf), stack_chain := hchain'
      visited_neighbors x hx w hadj hnr :=
        hinv.visited_neighbors x hx w hadj (by simpa [hrem] using hnr)
      low_child_le := fun x c hx hpc hact ↦ ?_
      low_adj_le := fun x w tw hx hadj hnr htw hnep hnea ↦ ?_
      ancestor_of_adj_lt := hinv.ancestor_of_adj_lt
      bridges_spec := ⟨hbridges_nd, fun e ↦ ?_⟩ }
  · by_cases hxp : x = p
    · subst x; rw [hact_p] at hact
      by_cases hcu : c = u
      · subst c; exact ⟨by simp [htu], hu_not_rest, by simp [hu_ne_p]⟩
      · obtain ⟨hcs, hcn, hle⟩ := hinv.low_child_le p c hx hpc (by simp [activeChildOf, hcu])
        have hcp : c ≠ p := fun h ↦ hcn (by simp [h])
        refine ⟨hcs, fun h ↦ hcn (List.mem_cons_of_mem _ h), ?_⟩
        simp only [Function.update_of_ne hcp]; exact (hlow'_le p).trans hle
    · obtain ⟨hcs, hcn, hle⟩ := hinv.low_child_le x c hx hpc (by rwa [hact_ne hxp])
      have hcp : c ≠ p := fun h ↦ hcn (by simp [h])
      refine ⟨hcs, fun h ↦ hcn (List.mem_cons_of_mem _ h), ?_⟩
      simp only [Function.update_of_ne hxp, Function.update_of_ne hcp]; exact hle
  · by_cases hxp : x = p
    · subst x
      by_cases hwu : w = u
      · subst w; rw [htu, Option.some.injEq] at htw; subst tw
        simp only [Function.update_self, inf_le_iff]; exact Or.inr (hinv.low_le_tin u tu htu)
      · exact (hlow'_le p).trans (hinv.low_adj_le p w tw hx hadj (by simpa [hrem] using hnr) htw
          hnep (by simp [activeChildOf, hwu]))
    · simp only [Function.update_of_ne hxp]
      exact hinv.low_adj_le x w tw hx hadj (by simpa [hrem] using hnr) htw hnep
        (by rwa [hact_ne hxp])
  · have htu_get : (tin u).getD 0 = tu := by simp [htu]
    rw [htu_get]
    have hbu := bridges_spec_update_low (v := p) (by simp) (min (low p) (low u)) hinv.bridges_spec
    constructor
    · intro he
      split_ifs at he with hle
      · rcases List.mem_cons.mp he with rfl | he
        · exact ⟨p, u, rfl, hpmap_u, by simp [htu], hu_not_rest, tu, htu,
            by simp [hu_ne_p, hle]⟩
        · obtain ⟨p₀, u₀, rfl, hpu₀, hu₀s, hu₀_not, tu₀, htu₀, hle₀⟩ := (hbu.2 e).mp he
          exact ⟨p₀, u₀, rfl, hpu₀, hu₀s, fun h ↦ hu₀_not (List.mem_cons_of_mem _ h),
            tu₀, htu₀, hle₀⟩
      · obtain ⟨p₀, u₀, rfl, hpu₀, hu₀s, hu₀_not, tu₀, htu₀, hle₀⟩ := (hbu.2 e).mp he
        exact ⟨p₀, u₀, rfl, hpu₀, hu₀s, fun h ↦ hu₀_not (List.mem_cons_of_mem _ h),
          tu₀, htu₀, hle₀⟩
    · rintro ⟨p₀, u₀, rfl, hpu₀, hu₀s, hu₀_not, tu₀, htu₀, hle₀⟩
      by_cases hu₀u : u₀ = u
      · subst hu₀u; rw [hpmap_u, Option.some.injEq] at hpu₀; subst hpu₀
        rw [htu, Option.some.injEq] at htu₀; subst htu₀
        simp only [Function.update_of_ne hu_ne_p] at hle₀
        simp only [hle₀, ↓reduceIte, List.mem_cons, true_or]
      · have hu₀_not' : u₀ ∉ List.map Prod.fst ((u, some p, []) :: (p, gp, prem) :: rest') :=
          fun h ↦ (List.mem_cons.mp h).elim hu₀u hu₀_not
        have he_old := (hbu.2 s(p₀, u₀)).mpr ⟨p₀, u₀, rfl, hpu₀, hu₀s, hu₀_not', tu₀, htu₀, hle₀⟩
        split_ifs
        · exact List.mem_cons_of_mem _ he_old
        · exact he_old

private lemma tarjanInv_step_cons_none {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {clock : ℕ} {tin : Fin n → Option ℕ} {low : Fin n → ℕ}
    {bridges : List (Sym2 (Fin n))} {u w : Fin n} {parent : Option (Fin n)} {ws : List (Fin n)}
    {rest : List (Fin n × Option (Fin n) × List (Fin n))} {pmap : Fin n → Option (Fin n)}
    (hinv : TarjanInv G clock tin low bridges ((u, parent, w :: ws) :: rest) pmap)
    (htw : tin w = none) :
    TarjanInv G (clock + 1) (Function.update tin w (some clock)) (Function.update low w clock)
      bridges ((w, some u, A.adj w) :: (u, parent, ws) :: rest)
      (Function.update pmap w (some u)) := by
  have hw_not_stack : w ∉ ((u, parent, w :: ws) :: rest).map Prod.fst := fun hmem ↦ by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem; have := hinv.stack_visited f hf; simp [htw] at this
  have hnd_stack := hinv.stack_nodup; simp only [List.map_cons, List.nodup_cons] at hnd_stack
  have hadj_uw : G.Adj u w := (hinv.stack_adj (u, parent, w :: ws) (by simp)).2 w (by simp)
  have hu_ne_w : u ≠ w := hadj_uw.ne
  obtain ⟨tu, htu⟩ := Option.isSome_iff_exists.mp
    (hinv.stack_visited (u, parent, w :: ws) (by simp))
  have hpmap_w : pmap w = none := hinv.pmap_none_of_tin_none w htw
  have hbase := baseInv_discover hinv.toBaseInv htw (some u) fun pv hpv ↦ by
    rw [Option.some.injEq] at hpv; subst hpv
    exact ⟨hadj_uw, tu, htu, hinv.tin_lt_clock u tu htu⟩
  have hnd_stack' : (((w, some u, A.adj w) :: (u, parent, ws) :: rest).map Prod.fst).Nodup := by
    simp only [List.map_cons, List.nodup_cons] at hw_not_stack ⊢
    exact ⟨hw_not_stack, hnd_stack.1, hnd_stack.2⟩
  have hrem_u : remOf ((w, some u, A.adj w) :: (u, parent, ws) :: rest) u = ws := by
    simp [remOf, hu_ne_w]
  have hrem_other : ∀ {x}, x ≠ w → x ≠ u →
      remOf ((w, some u, A.adj w) :: (u, parent, ws) :: rest) x =
      remOf ((u, parent, w :: ws) :: rest) x := fun hxw hxu ↦ by simp [remOf, hxw, hxu]
  have hact_u : activeChildOf ((w, some u, A.adj w) :: (u, parent, ws) :: rest) u = some w := by
    simp [activeChildOf]
  have hact_u_old := activeChildOf_head hinv.stack_nodup
  have hact_other : ∀ {x}, x ≠ u →
      activeChildOf ((w, some u, A.adj w) :: (u, parent, ws) :: rest) x =
      activeChildOf ((u, parent, w :: ws) :: rest) x := fun hxu ↦ by
    rcases rest with _ | ⟨⟨p, gp, prem⟩, rest'⟩ <;> simp [activeChildOf, hxu]
  refine
    { toBaseInv := hbase, stack_nodup := hnd_stack'
      stack_visited f hf := by
        rcases List.mem_cons.mp hf with rfl | hf₁
        · simp
        · have hf_old : f.1 ∈ ((u, parent, w :: ws) :: rest).map Prod.fst := by
            rcases List.mem_cons.mp hf₁ with rfl | hf₂
            · exact List.Mem.head _
            · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hf₂, rfl⟩)
          have hfw : f.1 ≠ w := fun h ↦ hw_not_stack (h ▸ hf_old)
          have hvis_old : (tin f.1).isSome := by
            rcases List.mem_cons.mp hf₁ with rfl | hf₂
            · exact hinv.stack_visited (u, parent, w :: ws) (by simp)
            · exact hinv.stack_visited f (List.mem_cons_of_mem _ hf₂)
          simp [hfw, hvis_old]
      stack_pmap f hf := by
        rcases List.mem_cons.mp hf with rfl | hf₁
        · simp
        · rcases List.mem_cons.mp hf₁ with h_eq | hf₂
          · rw [h_eq]; simp [hu_ne_w, hinv.stack_pmap (u, parent, w :: ws) (by simp)]
          · have hfw : f.1 ≠ w := fun h ↦
              hw_not_stack (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f, hf₂, h⟩))
            simp [hfw, hinv.stack_pmap f (List.mem_cons_of_mem _ hf₂)]
      stack_adj f hf := by
        rcases List.mem_cons.mp hf with rfl | hf₁
        · exact ⟨hA.nodup w, fun z hz ↦ (hA.mem_adj_iff w z).mp hz⟩
        · rcases List.mem_cons.mp hf₁ with h_eq | hf₂
          · rw [h_eq]; have hadj_old := hinv.stack_adj (u, parent, w :: ws) (by simp)
            exact ⟨(List.nodup_cons.mp hadj_old.1).2,
              fun z hz ↦ hadj_old.2 z (List.mem_cons_of_mem _ hz)⟩
          · exact hinv.stack_adj f (List.mem_cons_of_mem _ hf₂)
      stack_chain := ⟨rfl, stackChain_cons_rem.mp hinv.stack_chain⟩
      visited_neighbors := fun x hx z hadj hnr ↦ ?_, low_child_le := fun x c hx hpc hact ↦ ?_
      low_adj_le := fun x z tz hx hadj hnr htz hnep hnea ↦ ?_
      ancestor_of_adj_lt := fun a b ta tb hadj ha hb hlt ↦ ?_
      bridges_spec := ⟨hinv.bridges_spec.1, fun e ↦ ?_⟩ }
  · by_cases hxw : x = w
    · subst x; exact absurd ((hA.mem_adj_iff w z).mpr hadj) (by simpa [remOf] using hnr)
    · simp only [Function.update_of_ne hxw] at hx
      by_cases hxu : x = u
      · subst x; rw [hrem_u] at hnr
        by_cases hzw : z = w
        · subst z; simp
        · have hnr_old : z ∉ remOf ((u, parent, w :: ws) :: rest) u := fun h ↦
            (List.mem_cons.mp (by simpa [remOf] using h)).elim hzw hnr
          simp [hzw, hinv.visited_neighbors u hx z hadj hnr_old]
      · rw [hrem_other hxw hxu] at hnr
        have hzs := hinv.visited_neighbors x hx z hadj hnr
        by_cases hzw : z = w <;> simp [hzw, hzs]
  · by_cases hxw : x = w
    · subst x
      by_cases hcw : c = w
      · subst c; simp only [Function.update_self, Option.some.injEq] at hpc
        exact (hu_ne_w hpc).elim
      · simp only [Function.update_of_ne hcw] at hpc
        obtain ⟨_, _, _, htpv, _, _⟩ := hinv.pmap_some c w hpc; simp [htw] at htpv
    · simp only [Function.update_of_ne hxw] at hx
      by_cases hxu : x = u
      · subst x; rw [hact_u] at hact
        by_cases hcw : c = w
        · subst c; exact absurd rfl hact
        · simp only [Function.update_of_ne hcw] at hpc
          obtain ⟨hcs, hcn, hle⟩ := hinv.low_child_le u c hx hpc (by rw [hact_u_old]; simp)
          exact ⟨by simp [hcw, hcs], fun h ↦ (List.mem_cons.mp h).elim hcw hcn,
            by simp [hxw, hcw, hle]⟩
      · have hcw : c ≠ w := fun h ↦ by
          subst c; simp only [Function.update_self, Option.some.injEq] at hpc; exact hxu hpc.symm
        simp only [Function.update_of_ne hcw] at hpc; rw [hact_other hxu] at hact
        obtain ⟨hcs, hcn, hle⟩ := hinv.low_child_le x c hx hpc hact
        exact ⟨by simp [hcw, hcs], fun h ↦ (List.mem_cons.mp h).elim hcw hcn,
          by simp [hxw, hcw, hle]⟩
  · by_cases hxw : x = w
    · subst x; exact absurd ((hA.mem_adj_iff w z).mpr hadj) (by simpa [remOf] using hnr)
    · simp only [Function.update_of_ne hxw] at hx hnep ⊢
      by_cases hxu : x = u
      · subst x; rw [hrem_u] at hnr; rw [hact_u] at hnea
        have hzw : z ≠ w := fun h ↦ hnea (congrArg some h)
        simp only [Function.update_of_ne hzw] at htz
        have hnr_old : z ∉ remOf ((u, parent, w :: ws) :: rest) u := fun h ↦
          (List.mem_cons.mp (by simpa [remOf] using h)).elim hzw hnr
        exact hinv.low_adj_le u z tz hx hadj hnr_old htz hnep (by rw [hact_u_old]; simp)
      · rw [hrem_other hxw hxu] at hnr; rw [hact_other hxu] at hnea
        have hzw : z ≠ w := fun h ↦ by
          subst z; have hzs := hinv.visited_neighbors x hx w hadj hnr; simp [htw] at hzs
        simp only [Function.update_of_ne hzw] at htz
        exact hinv.low_adj_le x z tz hx hadj hnr htz hnep hnea
  · by_cases haw : a = w <;> by_cases hbw : b = w
    · subst a; subst b; exact absurd rfl hadj.ne
    · subst a; simp only [Function.update_self, Option.some.injEq] at ha
      simp only [Function.update_of_ne hbw] at hb; have := hinv.tin_lt_clock b tb hb; omega
    · subst b; simp only [Function.update_of_ne haw] at ha
      have ha_mem : a ∈ ((u, parent, w :: ws) :: rest).map Prod.fst := by
        by_contra hnot
        have hzs := hinv.visited_neighbors a (by simp [ha]) w hadj
          (by rw [remOf_eq_nil_of_notMem hnot]; simp)
        simp [htw] at hzs
      exact .step ((pmapLe_head_of_mem_stack hinv.stack_pmap hinv.stack_chain rfl
        ha_mem).mono_update hpmap_w (some u)) (by simp)
    · simp only [Function.update_of_ne haw] at ha; simp only [Function.update_of_ne hbw] at hb
      exact (hinv.ancestor_of_adj_lt a b ta tb hadj ha hb hlt).mono_update hpmap_w (some u)
  · rw [hinv.bridges_spec.2]
    constructor
    · rintro ⟨p₀, u₀, rfl, hpu₀, hu₀s, hu₀_not, tu₀, htu₀, hle⟩
      have hu₀w : u₀ ≠ w := fun h ↦ by simp [h, htw] at hu₀s
      exact ⟨p₀, u₀, rfl, by simp [hu₀w, hpu₀], by simp [hu₀w, hu₀s],
        fun h ↦ (List.mem_cons.mp h).elim hu₀w hu₀_not,
        tu₀, by simp [hu₀w, htu₀], by simp [hu₀w, hle]⟩
    · rintro ⟨p₀, u₀, rfl, hpu₀, hu₀s, hu₀_not', tu₀, htu₀, hle⟩
      have hu₀w : u₀ ≠ w := fun h ↦ hu₀_not' (by simp [h])
      have hu₀_not : u₀ ∉ ((u, parent, w :: ws) :: rest).map Prod.fst :=
        fun h ↦ hu₀_not' (List.mem_cons_of_mem _ h)
      simp only [Function.update_of_ne hu₀w] at hpu₀ hu₀s htu₀ hle
      exact ⟨p₀, u₀, rfl, hpu₀, hu₀s, hu₀_not, tu₀, htu₀, hle⟩

private lemma tarjanInv_step_cons_some {n : ℕ} {G : SimpleGraph (Fin n)}
    {clock : ℕ} {tin : Fin n → Option ℕ} {low : Fin n → ℕ}
    {bridges : List (Sym2 (Fin n))} {u w : Fin n} {parent : Option (Fin n)} {ws : List (Fin n)}
    {rest : List (Fin n × Option (Fin n) × List (Fin n))} {pmap : Fin n → Option (Fin n)}
    (hinv : TarjanInv G clock tin low bridges ((u, parent, w :: ws) :: rest) pmap)
    {tw : ℕ} (htw : tin w = some tw) :
    TarjanInv G clock tin
      (if parent = some w then low else Function.update low u (min (low u) tw))
      bridges ((u, parent, ws) :: rest) pmap := by
  have hadj_full := hinv.stack_adj (u, parent, w :: ws) (by simp)
  have hadj_uw : G.Adj u w := hadj_full.2 w (by simp)
  have hpmap_u : pmap u = parent := hinv.stack_pmap (u, parent, w :: ws) (by simp)
  have hrem_u : remOf ((u, parent, ws) :: rest) u = ws := by simp [remOf]
  have hrem_other : ∀ {x}, x ≠ u → remOf ((u, parent, ws) :: rest) x =
      remOf ((u, parent, w :: ws) :: rest) x := fun h ↦ by simp [remOf, h]
  have hact_eq : ∀ x, activeChildOf ((u, parent, ws) :: rest) x =
      activeChildOf ((u, parent, w :: ws) :: rest) x := fun x ↦ by
    rcases rest with _ | ⟨⟨p, gp, prem⟩, rest'⟩ <;> simp [activeChildOf]
  have hbase : BaseInv G clock tin
      (if parent = some w then low else Function.update low u (min (low u) tw)) pmap := by
    split_ifs with hpar
    · exact hinv.toBaseInv
    · refine baseInv_lowerLow hinv.toBaseInv u (min (low u) tw) (min_le_left _ _) fun tx hx ↦ ?_
      by_cases hle : low u ≤ tw
      · rw [min_eq_left hle]; exact hinv.low_witness u tx hx
      · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le hle))]
        exact Or.inr ⟨u, w, tw, .refl, hadj_uw, by simp [hx], htw,
          fun h ↦ hpar (hpmap_u.symm.trans h.symm), rfl⟩
  have hlow'_ne : ∀ {x}, x ≠ u →
      (if parent = some w then low else Function.update low u (min (low u) tw)) x = low x :=
    fun h ↦ by split_ifs <;> simp [h]
  have hlow'_le : ∀ x,
      (if parent = some w then low else Function.update low u (min (low u) tw)) x ≤ low x :=
    fun x ↦ by
      split_ifs
      · exact le_rfl
      · by_cases hxu : x = u <;> simp [hxu]
  have hbr : bridges.Nodup ∧ ∀ e, e ∈ bridges ↔ ∃ p u', e = s(p, u') ∧ pmap u' = some p ∧
      (tin u').isSome ∧ u' ∉ ((u, parent, ws) :: rest).map Prod.fst ∧ ∃ tu, tin u' = some tu ∧
      tu ≤ (if parent = some w then low else Function.update low u (min (low u) tw)) u' := by
    split_ifs with hpar
    · exact hinv.bridges_spec
    · exact bridges_spec_update_low (v := u) (by simp) (min (low u) tw) hinv.bridges_spec
  refine
    { toBaseInv := hbase, stack_nodup := hinv.stack_nodup
      stack_visited f hf := by
        rcases List.mem_cons.mp hf with h_eq | hf'
        · rw [h_eq]; exact hinv.stack_visited (u, parent, w :: ws) (by simp)
        · exact hinv.stack_visited f (List.mem_cons_of_mem _ hf')
      stack_pmap f hf := by
        rcases List.mem_cons.mp hf with h_eq | hf'
        · rw [h_eq]; exact hpmap_u
        · exact hinv.stack_pmap f (List.mem_cons_of_mem _ hf')
      stack_adj f hf := by
        rcases List.mem_cons.mp hf with h_eq | hf'
        · rw [h_eq]
          exact ⟨(List.nodup_cons.mp hadj_full.1).2,
            fun z hz ↦ hadj_full.2 z (List.mem_cons_of_mem _ hz)⟩
        · exact hinv.stack_adj f (List.mem_cons_of_mem _ hf')
      stack_chain := stackChain_cons_rem.mp hinv.stack_chain
      visited_neighbors x hx z hadj hnr := ?_, low_child_le x c hx hpc hact := ?_
      low_adj_le x z tz hx hadj hnr htz hnep hnea := ?_
      ancestor_of_adj_lt := hinv.ancestor_of_adj_lt, bridges_spec := hbr }
  · by_cases hxu : x = u
    · subst x; rw [hrem_u] at hnr
      by_cases hzw : z = w
      · subst z; simp [htw]
      · exact hinv.visited_neighbors u hx z hadj (by simp [remOf, hzw, hnr])
    · rw [hrem_other hxu] at hnr; exact hinv.visited_neighbors x hx z hadj hnr
  · rw [hact_eq] at hact
    obtain ⟨hcs, hcn, hle⟩ := hinv.low_child_le x c hx hpc hact
    have hcu : c ≠ u := fun h ↦ hcn (by simp [h])
    exact ⟨hcs, hcn, by rw [hlow'_ne hcu]; exact (hlow'_le x).trans hle⟩
  · rw [hact_eq] at hnea
    by_cases hxu : x = u
    · subst x; rw [hrem_u] at hnr
      by_cases hzw : z = w
      · subst z; rw [htw, Option.some.injEq] at htz; subst htz
        have hne_par : parent ≠ some w := fun h ↦ hnep (by rw [hpmap_u, h])
        simp only [hne_par, ↓reduceIte, Function.update_self, inf_le_right]
      · exact (hlow'_le u).trans (hinv.low_adj_le u z tz hx hadj (by simp [remOf, hzw, hnr])
          htz hnep hnea)
    · rw [hrem_other hxu] at hnr; rw [hlow'_ne hxu]
      exact hinv.low_adj_le x z tz hx hadj hnr htz hnep hnea

private def dfsMeasure {n : ℕ} (A : AdjListGraph n) (tin : Fin n → Option ℕ)
    (stack : List (Fin n × Option (Fin n) × List (Fin n))) : ℕ :=
  stack.length + (stack.map fun f ↦ f.2.2.length).sum +
    ∑ v ∈ Finset.univ.filter (fun v ↦ tin v = none), (1 + (A.adj v).length)

private lemma dfsMeasure_pushRoot_le {n : ℕ} (A : AdjListGraph n) (tin : Fin n → Option ℕ)
    {r : Fin n} (htr : tin r = none) (clock : ℕ) :
    dfsMeasure A (Function.update tin r (some clock)) [(r, none, A.adj r)] ≤
      n + ∑ v : Fin n, (A.adj v).length := by
  simp only [dfsMeasure, List.length_singleton, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  have hsum := sum_filter_update_some (fun v ↦ 1 + (A.adj v).length) tin htr clock
  have hle := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter fun v ↦ tin v = none)
    (fun v ↦ Nat.zero_le (1 + (A.adj v).length))
  have htot : ∑ v : Fin n, (1 + (A.adj v).length) = n + ∑ v : Fin n, (A.adj v).length := by
    rw [Finset.sum_add_distrib]; simp
  omega

private lemma tarjanDfsLoop_inv {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) :
    ∀ (fuel clock : ℕ) (tin : Fin n → Option ℕ) (low : Fin n → ℕ)
      (bridges : List (Sym2 (Fin n))) (stack : List (Fin n × Option (Fin n) × List (Fin n)))
      (steps : ℕ) (pmap : Fin n → Option (Fin n)),
      TarjanInv G clock tin low bridges stack pmap → dfsMeasure A tin stack ≤ fuel →
      let res := tarjanDfsLoop A fuel clock tin low bridges stack steps
      (∃ pmap', TarjanInv G res.1 res.2.1 res.2.2.1 res.2.2.2.1 [] pmap') ∧
        (∀ v, (tin v).isSome → (res.2.1 v).isSome)
  | 0, clock, tin, low, bridges, stack, steps, pmap, hinv, hfuel => by
    have hs : stack = [] :=
      List.eq_nil_of_length_eq_zero (by simp only [dfsMeasure] at hfuel; omega)
    subst hs; exact ⟨⟨pmap, hinv⟩, fun _ ↦ id⟩
  | _ + 1, clock, tin, low, bridges, [], steps, pmap, hinv, _ => ⟨⟨pmap, hinv⟩, fun _ ↦ id⟩
  | fuel + 1, clock, tin, low, bridges, (u, parent, []) :: rest, steps, pmap, hinv, hfuel => by
    have hm : dfsMeasure A tin rest ≤ fuel := by
      simp only [dfsMeasure, List.length_cons, List.map_cons, List.sum_cons, List.length_nil,
        zero_add] at hfuel ⊢; omega
    cases parent with
    | none =>
      rw [tarjanDfsLoop_cons_nil_none]
      exact tarjanDfsLoop_inv hA fuel clock tin low bridges rest steps pmap
        (tarjanInv_step_nil_none hinv) hm
    | some p =>
      rw [tarjanDfsLoop_cons_nil_some]
      exact tarjanDfsLoop_inv hA fuel clock tin (Function.update low p (min (low p) (low u)))
        (if (tin u).getD 0 ≤ low u then s(p, u) :: bridges else bridges) rest steps pmap
        (tarjanInv_step_nil_some hinv) hm
  | fuel + 1, clock, tin, low, bridges, (u, parent, w :: ws) :: rest, steps, pmap, hinv, hfuel => by
    rw [tarjanDfsLoop_cons_cons]
    cases htw : tin w with
    | none =>
      dsimp only
      have hm : dfsMeasure A (Function.update tin w (some clock))
          ((w, some u, A.adj w) :: (u, parent, ws) :: rest) ≤ fuel := by
        have hsum := sum_filter_update_some (fun v ↦ 1 + (A.adj v).length) tin htw clock
        simp only [dfsMeasure, List.length_cons, List.map_cons, List.sum_cons] at hfuel ⊢; omega
      have ⟨hinv', hvis⟩ := tarjanDfsLoop_inv hA fuel (clock + 1)
        (Function.update tin w (some clock)) (Function.update low w clock) bridges
        ((w, some u, A.adj w) :: (u, parent, ws) :: rest) (steps + 1)
        (Function.update pmap w (some u)) (tarjanInv_step_cons_none hA hinv htw) hm
      refine ⟨hinv', fun v hv ↦ hvis v ?_⟩
      by_cases hvw : v = w <;> simp [hvw, hv]
    | some tw =>
      dsimp only
      have hm : dfsMeasure A tin ((u, parent, ws) :: rest) ≤ fuel := by
        simp only [dfsMeasure, List.length_cons, List.map_cons, List.sum_cons] at hfuel ⊢; omega
      exact tarjanDfsLoop_inv hA fuel clock tin
        (if parent = some w then low else Function.update low u (min (low u) tw))
        bridges ((u, parent, ws) :: rest) (steps + 1) pmap
        (tarjanInv_step_cons_some hinv htw) hm

private lemma tarjanRootsLoop_inv {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) :
    ∀ (roots : List (Fin n)) (clock : ℕ) (tin : Fin n → Option ℕ) (low : Fin n → ℕ)
      (bridges : List (Sym2 (Fin n))) (steps : ℕ) (pmap : Fin n → Option (Fin n)),
      TarjanInv G clock tin low bridges [] pmap →
      let res := tarjanRootsLoop A (n + ∑ v : Fin n, (A.adj v).length)
        roots clock tin low bridges steps
      (∃ pmap', TarjanInv G res.1 res.2.1 res.2.2.1 res.2.2.2.1 [] pmap') ∧
        (∀ v, (v ∈ roots ∨ (tin v).isSome) → (res.2.1 v).isSome)
  | [], clock, tin, low, bridges, steps, pmap, hinv => by
    simp only [tarjanRootsLoop_nil, List.not_mem_nil, false_or]; exact ⟨⟨pmap, hinv⟩, fun _ ↦ id⟩
  | r :: rs, clock, tin, low, bridges, steps, pmap, hinv => by
    rw [tarjanRootsLoop_cons]
    cases htr : tin r with
    | some _ =>
      dsimp only
      have ⟨hinv', hvis⟩ := tarjanRootsLoop_inv hA rs clock tin low bridges (steps + 1) pmap hinv
      refine ⟨hinv', fun v hv ↦ hvis v ?_⟩
      rcases hv with hmem | hvs
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact Or.inr (by simp [htr])
        · exact Or.inl hmem
      · exact Or.inr hvs
    | none =>
      dsimp only
      obtain ⟨⟨pmap₁, hinv₁⟩, hvis₁⟩ := tarjanDfsLoop_inv hA
        (n + ∑ v : Fin n, (A.adj v).length) (clock + 1) (Function.update tin r (some clock))
        (Function.update low r clock) bridges [(r, none, A.adj r)] (steps + 1) pmap
        (tarjanInv_pushRoot hA hinv htr) (dfsMeasure_pushRoot_le A tin htr clock)
      obtain ⟨hinv₂, hvis₂⟩ := tarjanRootsLoop_inv hA rs _ _ _ _ _ pmap₁ hinv₁
      refine ⟨hinv₂, fun v hv ↦ hvis₂ v ?_⟩
      rcases hv with hmem | hvs
      · rcases List.mem_cons.mp hmem with rfl | hmem
        · exact Or.inr (hvis₁ v (by simp))
        · exact Or.inl hmem
      · refine Or.inr (hvis₁ v ?_); by_cases hvr : v = r <;> simp [hvr, hvs]

private lemma tarjanBridges_inv {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) :
    let fuel := n + ∑ v : Fin n, (A.adj v).length
    let res := tarjanRootsLoop A fuel (List.finRange n) 0 (fun _ ↦ none) (fun _ ↦ 0) [] 0
    (∃ pmap, TarjanInv G res.1 res.2.1 res.2.2.1 res.2.2.2.1 [] pmap) ∧
      (∀ v : Fin n, (res.2.1 v).isSome) := by
  have ⟨hinv, hvis⟩ := tarjanRootsLoop_inv hA (List.finRange n) 0 (fun _ ↦ none) (fun _ ↦ 0) [] 0
    (fun _ ↦ none) tarjanInv_init
  exact ⟨hinv, fun v ↦ hvis v (Or.inl (List.mem_finRange v))⟩

private lemma low_le_of_pmapLe {n : ℕ} {G : SimpleGraph (Fin n)} {clock : ℕ}
    {tin : Fin n → Option ℕ} {low : Fin n → ℕ} {bridges : List (Sym2 (Fin n))}
    {pmap : Fin n → Option (Fin n)} (hinv : TarjanInv G clock tin low bridges [] pmap)
    {u x : Fin n} (hux : PmapLe pmap u x) : low u ≤ low x := by
  induction hux with
  | refl => exact le_rfl
  | @step v w _ hvw ih =>
    obtain ⟨_, tpv, _, htpv, _, _⟩ := hinv.pmap_some w v hvw
    exact ih.trans (hinv.low_child_le v w (by simp [htpv]) hvw (by simp [activeChildOf])).2.2

private lemma tarjan_sound {n : ℕ} {G : SimpleGraph (Fin n)} {clock : ℕ}
    {tin : Fin n → Option ℕ} {low : Fin n → ℕ} {bridges : List (Sym2 (Fin n))}
    {pmap : Fin n → Option (Fin n)} (hinv : TarjanInv G clock tin low bridges [] pmap)
    (hvis : ∀ v, (tin v).isSome) {p u : Fin n} (hpu : pmap u = some p) {tu : ℕ}
    (htu : tin u = some tu) (hle : tu ≤ low u) : G.IsBridge s(p, u) ∧ G.Adj p u := by
  obtain ⟨hadj_pu, tp, tu', htp, htu', _⟩ := hinv.pmap_some u p hpu
  rw [htu, Option.some.injEq] at htu'; subst htu'
  let S : Set (Fin n) := { x : Fin n | PmapLe pmap u x }
  have hcut : G.IsBridgeCut S u p := by
    refine ⟨hadj_pu.symm, PmapLe.refl, fun hpS ↦ ?_, fun x w hxw hxS hwS ↦ ?_⟩
    · obtain ⟨tp', htp', _⟩ := PmapLe.tin_le hinv.pmap_some hpS htu
      rw [htp, Option.some.injEq] at htp'; omega
    · obtain ⟨tx, htx⟩ := Option.isSome_iff_exists.mp (hvis x)
      obtain ⟨tw, htw⟩ := Option.isSome_iff_exists.mp (hvis w)
      obtain ⟨tx', htx', hux_le⟩ := PmapLe.tin_le hinv.pmap_some hxS htu
      rw [htx, Option.some.injEq] at htx'; subst htx'
      have hne_txw : tx ≠ tw := fun h ↦ hxw.ne (hinv.tin_inj x w tx htx (h ▸ htw))
      rcases lt_or_gt_of_ne hne_txw with hlt | hlt
      · exact (hwS (hxS.trans (hinv.ancestor_of_adj_lt x w tx tw hxw htx htw hlt))).elim
      · have hwx_pmap := hinv.ancestor_of_adj_lt w x tw tx hxw.symm htw htx hlt
        have htw_lt_tu : tw < tu := by
          by_contra! htu_le_tw
          exact hwS (PmapLe.anc_of_le hinv.pmap_some hxS hwx_pmap htu htw htu_le_tw)
        by_cases hwp : some w = pmap x
        · cases hxS with
          | refl => rw [hpu, Option.some.injEq] at hwp; exact ⟨rfl, hwp⟩
          | @step v _ huv hvx =>
            rw [hvx, Option.some.injEq] at hwp; subst hwp; exact (hwS huv).elim
        · have hadj_le := hinv.low_adj_le x w tw (by simp [htx]) hxw (by simp [remOf])
            htw hwp (by simp [activeChildOf])
          have hlow_ux := low_le_of_pmapLe hinv hxS; omega
  rw [Sym2.eq_swap]; exact ⟨hcut.isBridge, hadj_pu⟩

private lemma tarjan_complete_lt {n : ℕ} {G : SimpleGraph (Fin n)} {clock : ℕ}
    {tin : Fin n → Option ℕ} {low : Fin n → ℕ} {bridges : List (Sym2 (Fin n))}
    {pmap : Fin n → Option (Fin n)} (hinv : TarjanInv G clock tin low bridges [] pmap)
    {p u : Fin n} (hbr : G.IsBridge s(p, u)) (hadj : G.Adj p u) {tp tu : ℕ}
    (htp : tin p = some tp) (htu : tin u = some tu) (hlt : tp < tu) :
    pmap u = some p ∧ tu ≤ low u := by
  have hpu_le := hinv.ancestor_of_adj_lt p u tp tu hadj htp htu hlt
  have hne_pu : p ≠ u := hadj.ne
  have hpmap_u : pmap u = some p := by
    cases hpu_le with
    | refl => exact (hne_pu rfl).elim
    | @step v _ hpv hvu =>
      by_contra hv_ne_p
      obtain ⟨hadj_vu, tpv, tu', htpv, htu', _⟩ := hinv.pmap_some u v hvu
      rw [htu, Option.some.injEq] at htu'; subst htu'
      obtain ⟨q, hq⟩ := hpv.exists_walk_le_le hinv.pmap_some htp htpv
      have hne_u_q : u ∉ q.support := fun huq ↦ by
        obtain ⟨tu₀, htu₀, _, _⟩ := hq u huq; rw [htu, Option.some.injEq] at htu₀; omega
      have havoid : s(p, u) ∉ (q.concat hadj_vu).edges := by
        rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton, not_or]
        refine ⟨fun he ↦ hne_u_q ?_, fun he ↦ ?_⟩
        · rw [Walk.mem_support_iff_exists_mem_edges]
          exact Or.inr ⟨s(p, u), he, Sym2.mem_mk_right p u⟩
        · rcases Sym2.eq_iff.mp he.symm with ⟨rfl, _⟩ | ⟨_, huu⟩
          · exact hv_ne_p hvu
          · exact hne_pu huu.symm
      exact hbr (reachable_deleteEdges_iff_exists_walk.mpr ⟨q.concat hadj_vu, havoid⟩)
  refine ⟨hpmap_u, ?_⟩
  by_contra! hlu_lt
  rcases hinv.low_witness u tu htu with h | ⟨y, z, tz, huy, hyz, _, htz, hzp, hlu_eq⟩
  · omega
  · obtain ⟨ty, hty, hle_uy⟩ := huy.tin_le hinv.pmap_some htu
    obtain ⟨qy, hqy⟩ := huy.exists_walk_le_le hinv.pmap_some htu hty
    have hp_not_qy : p ∉ qy.support := fun hpq ↦ by
      obtain ⟨tp', htp', _, _⟩ := hqy p hpq; rw [htp, Option.some.injEq] at htp'; omega
    have hy_reach : y ∈ G.bridgeReachSet u p := by
      rw [mem_bridgeReachSet, reachable_deleteEdges_iff_exists_walk]
      refine ⟨qy, fun he ↦ hp_not_qy ?_⟩
      rw [Walk.mem_support_iff_exists_mem_edges]
      exact Or.inr ⟨s(u, p), he, Sym2.mem_mk_right u p⟩
    have hzy_le := hinv.ancestor_of_adj_lt z y tz ty hyz.symm htz hty (by omega)
    have hzu_le := PmapLe.anc_of_le hinv.pmap_some hzy_le huy htz htu (by omega)
    have hzp_le : PmapLe pmap z p := by
      cases hzu_le with
      | refl => rw [htu, Option.some.injEq] at htz; omega
      | @step v _ hzv hvu => rw [hpmap_u, Option.some.injEq] at hvu; exact hvu ▸ hzv
    obtain ⟨qz, hqz⟩ := hzp_le.exists_walk_le_le hinv.pmap_some htz htp
    have hu_not_qz : u ∉ qz.support := fun huq ↦ by
      obtain ⟨tu', htu', _, _⟩ := hqz u huq; rw [htu, Option.some.injEq] at htu'; omega
    have hz_reach : z ∈ G.bridgeReachSet p u := by
      rw [mem_bridgeReachSet, reachable_deleteEdges_iff_exists_walk]
      refine ⟨qz.reverse, fun he ↦ hu_not_qz ?_⟩
      rw [Walk.edges_reverse, List.mem_reverse] at he
      rw [Walk.mem_support_iff_exists_mem_edges]
      exact Or.inr ⟨s(p, u), he, Sym2.mem_mk_right p u⟩
    have hne_edge : s(y, z) ≠ s(u, p) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hzp hpmap_u.symm
      · rw [htp, Option.some.injEq] at hty; omega
    have hbr' : G.IsBridge s(u, p) := by rwa [Sym2.eq_swap]
    exact Set.disjoint_left.mp hbr'.disjoint_bridgeReachSet
      ((hyz.mem_bridgeReachSet_iff hne_edge).mp hy_reach) hz_reach

end Invariant

/-! ### 4. Public Correctness Theorems -/

section Correctness

/-- Duplicate-freeness of `tarjanBridges`: when `A` represents `G`, the returned
bridge list `(tarjanBridges A).1` has no duplicate edges. -/
theorem tarjanBridges_nodup {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) : ((tarjanBridges A).1).Nodup := by
  rw [tarjanBridges_def]
  obtain ⟨⟨_, hinv⟩, _⟩ := tarjanBridges_inv hA
  exact hinv.bridges_spec.1

/-- Complete soundness and completeness of `tarjanBridges`: when `A` represents `G`,
an unordered pair `s(u, v)` belongs to `(tarjanBridges A).1` if and only if it is a bridge edge
of `G`. -/
theorem mem_tarjanBridges_iff {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {u v : Fin n} :
    s(u, v) ∈ (tarjanBridges A).1 ↔ G.IsBridge s(u, v) ∧ G.Adj u v := by
  rw [tarjanBridges_def]; dsimp only
  obtain ⟨⟨pmap, hinv⟩, hvis⟩ := tarjanBridges_inv hA
  rw [hinv.bridges_spec.2]
  constructor
  · rintro ⟨p, c, heq, hpc, _, _, tc, htc, hle⟩
    have ⟨hbr, hadj⟩ := tarjan_sound hinv hvis hpc htc hle
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hbr, hadj⟩
    · rw [Sym2.eq_swap] at hbr; exact ⟨hbr, hadj.symm⟩
  · rintro ⟨hbr, hadj⟩
    obtain ⟨tu, htu⟩ := Option.isSome_iff_exists.mp (hvis u)
    obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (hvis v)
    have hne : tu ≠ tv := fun h ↦ hadj.ne (hinv.tin_inj u v tu htu (h ▸ htv))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨hpm, hle⟩ := tarjan_complete_lt hinv hbr hadj htu htv hlt
      exact ⟨u, v, rfl, hpm, by simp [htv], by simp, tv, htv, hle⟩
    · have hbr' : G.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
      obtain ⟨hpm, hle⟩ := tarjan_complete_lt hinv hbr' hadj.symm htv htu hlt
      exact ⟨v, u, Sym2.eq_swap, hpm, by simp [htu], by simp, tu, htu, hle⟩

/-- Computable Tarjan DFS state `(tin, low, bridges, steps)` on `A : AdjListGraph n`. -/
def tarjanState {n : ℕ} (A : AdjListGraph n) :
    (Fin n → Option ℕ) × (Fin n → ℕ) × List (Sym2 (Fin n)) × ℕ :=
  (tarjanRootsLoop A (n + ∑ v : Fin n, (A.adj v).length)
    (List.finRange n) 0 (fun _ ↦ none) (fun _ ↦ 0) [] 0).2

/-- Definitional expansion of `tarjanState`. -/
lemma tarjanState_def {n : ℕ} (A : AdjListGraph n) : tarjanState A =
    (tarjanRootsLoop A (n + ∑ v : Fin n, (A.adj v).length)
      (List.finRange n) 0 (fun _ ↦ none) (fun _ ↦ 0) [] 0).2 := rfl

/-- Computable $O(1)$ timestamp/low-link bridge predicate on endpoints `(u, v)`. -/
def tarjanIsBridge {n : ℕ} (tin : Fin n → Option ℕ) (low : Fin n → ℕ) (u v : Fin n) : Bool :=
  let tu := (tin u).getD 0; let tv := (tin v).getD 0
  decide ((tu < tv ∧ tv ≤ low v) ∨ (tv < tu ∧ tu ≤ low u))

/-- Definitional expansion of `tarjanIsBridge`. -/
lemma tarjanIsBridge_def {n : ℕ} (tin : Fin n → Option ℕ) (low : Fin n → ℕ) (u v : Fin n) :
    tarjanIsBridge tin low u v =
      decide (((tin u).getD 0 < (tin v).getD 0 ∧ (tin v).getD 0 ≤ low v) ∨
        ((tin v).getD 0 < (tin u).getD 0 ∧ (tin u).getD 0 ≤ low u)) := rfl

private lemma tarjan_lt_low_iff {n : ℕ} {G : SimpleGraph (Fin n)} {clock : ℕ}
    {tin : Fin n → Option ℕ} {low : Fin n → ℕ} {bridges : List (Sym2 (Fin n))}
    {pmap : Fin n → Option (Fin n)} (hinv : TarjanInv G clock tin low bridges [] pmap)
    (hvis : ∀ x, (tin x).isSome) {a b : Fin n} (hadj : G.Adj a b) {ta tb : ℕ}
    (hta : tin a = some ta) (htb : tin b = some tb) (hlt : ta < tb) :
    tb ≤ low b ↔ G.IsBridge s(a, b) := by
  refine ⟨fun hle ↦ ?_, fun hbr ↦ (tarjan_complete_lt hinv hbr hadj hta htb hlt).2⟩
  by_cases hpa : pmap b = some a
  · exact (tarjan_sound hinv hvis hpa htb hle).1
  · have := hinv.low_adj_le b a ta (by simp [htb]) hadj.symm (by simp [remOf]) hta
      (Ne.symm hpa) (by simp [activeChildOf]); omega

/-- Exact correctness of `tarjanIsBridge` on `tarjanState A`. -/
theorem tarjanIsBridge_eq_true_iff {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {u v : Fin n} (hadj : G.Adj u v) :
    tarjanIsBridge (tarjanState A).1 (tarjanState A).2.1 u v = true ↔ G.IsBridge s(u, v) := by
  rw [tarjanState_def, tarjanIsBridge_def, decide_eq_true_eq]
  obtain ⟨⟨pmap, hinv⟩, hvis⟩ := tarjanBridges_inv hA
  obtain ⟨tu, htu⟩ := Option.isSome_iff_exists.mp (hvis u)
  obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (hvis v)
  have hne : tu ≠ tv := fun h ↦ hadj.ne (hinv.tin_inj u v tu htu (h ▸ htv))
  rw [htu, htv, Option.getD_some, Option.getD_some]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · simp [hlt, not_lt_of_gt hlt, tarjan_lt_low_iff hinv hvis hadj htu htv hlt]
  · simpa [hlt, not_lt_of_gt hlt, Sym2.eq_swap] using
      tarjan_lt_low_iff hinv hvis hadj.symm htv htu hlt

/-- Uniqueness of the earlier-discovered parent endpoint of any bridge incident to `v`. -/
theorem tarjanState_bridge_parent_unique {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {u₁ u₂ v : Fin n} (hadj₁ : G.Adj u₁ v) (hadj₂ : G.Adj u₂ v)
    (hb₁ : G.IsBridge s(u₁, v)) (hb₂ : G.IsBridge s(u₂, v))
    (hlt₁ : ((tarjanState A).1 u₁).getD 0 < ((tarjanState A).1 v).getD 0)
    (hlt₂ : ((tarjanState A).1 u₂).getD 0 < ((tarjanState A).1 v).getD 0) : u₁ = u₂ := by
  obtain ⟨⟨pmap, hinv⟩, hvis⟩ := tarjanBridges_inv hA
  obtain ⟨tu₁, htu₁⟩ := Option.isSome_iff_exists.mp (hvis u₁)
  obtain ⟨tu₂, htu₂⟩ := Option.isSome_iff_exists.mp (hvis u₂)
  obtain ⟨tv, htv⟩ := Option.isSome_iff_exists.mp (hvis v)
  rw [tarjanState_def] at hlt₁ hlt₂; simp only [htu₁, htu₂, htv, Option.getD_some] at hlt₁ hlt₂
  exact Option.some.inj ((tarjan_complete_lt hinv hb₁ hadj₁ htu₁ htv hlt₁).1.symm.trans
    (tarjan_complete_lt hinv hb₂ hadj₂ htu₂ htv hlt₂).1)

end Correctness

/-! ### 5. Concrete Graph Witnesses -/

section Witnesses

/-- Computable adjacency-list representation of `SimpleGraph.cycleGraph n`. -/
def cycleGraphAdjList : (n : ℕ) → AdjListGraph n
  | 0 | 1 => ⟨fun _ ↦ []⟩ | 2 => ⟨fun i ↦ [i + 1]⟩ | _ + 3 => ⟨fun i ↦ [i - 1, i + 1]⟩

/-- Definitional characterization of `cycleGraphAdjList`. -/
lemma cycleGraphAdjList_def : (cycleGraphAdjList 0 = ⟨fun _ ↦ []⟩) ∧
    (cycleGraphAdjList 1 = ⟨fun _ ↦ []⟩) ∧ (cycleGraphAdjList 2 = ⟨fun i ↦ [i + 1]⟩) ∧
    (∀ m : ℕ, cycleGraphAdjList (m + 3) = ⟨fun i ↦ [i - 1, i + 1]⟩) := ⟨rfl, rfl, rfl, fun _ ↦ rfl⟩

/-- `cycleGraphAdjList n` represents `SimpleGraph.cycleGraph n`. -/
theorem represents_cycleGraphAdjList (n : ℕ) : (cycleGraphAdjList n).Represents (cycleGraph n) := by
  intro u
  match n with
  | 0 => exact u.elim0
  | 1 => refine ⟨List.nodup_nil, fun v ↦ ?_⟩; simp [cycleGraphAdjList, cycleGraph_one_adj]
  | 2 => refine ⟨List.nodup_singleton _, fun v ↦ ?_⟩; fin_cases u <;> fin_cases v <;> decide
  | m + 3 =>
    refine ⟨?_, fun v ↦ ?_⟩
    · simp only [cycleGraphAdjList, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true]
      rw [sub_eq_iff_eq_add, add_assoc u, left_eq_add]; exact ne_of_beq_false rfl
    · simp only [cycleGraphAdjList, List.mem_cons, List.not_mem_nil, or_false, cycleGraph_adj]
      rw [sub_eq_iff_eq_add', sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm (a := v)]; tauto

/-- Concrete positive witness on `pathGraph 4`: `tarjanBridges` returns all three bridge edges
`[s(0, 1), s(1, 2), s(2, 3)]` in `10` steps, and every edge is detected and certified. -/
theorem tarjanBridges_pathGraph_four :
    tarjanBridges (pathGraphAdjList 4) = ([s(0, 1), s(1, 2), s(2, 3)], 10) ∧
      ∀ u v : Fin 4, (pathGraph 4).Adj u v →
        s(u, v) ∈ (tarjanBridges (pathGraphAdjList 4)).1 ∧ (pathGraph 4).IsBridge s(u, v) := by
  have hmem : ∀ u v : Fin 4, (pathGraph 4).Adj u v →
      s(u, v) ∈ (tarjanBridges (pathGraphAdjList 4)).1 := by decide
  exact ⟨by decide, fun u v huv ↦
    ⟨hmem u v huv, ((mem_tarjanBridges_iff (represents_pathGraphAdjList 4)).mp (hmem u v huv)).1⟩⟩

/-- Concrete negative witness on `cycleGraph 4`: `tarjanBridges` returns `[]` in `12` steps, and
`cycleGraph 4` has no bridges. -/
theorem tarjanBridges_cycleGraph_four :
    tarjanBridges (cycleGraphAdjList 4) = ([], 12) ∧
      ∀ u v : Fin 4, ¬ (cycleGraph 4).IsBridge s(u, v) := by
  have hres : tarjanBridges (cycleGraphAdjList 4) = ([], 12) := by decide
  refine ⟨hres, fun u v hbr ↦ ?_⟩
  have hmem := (mem_tarjanBridges_iff (represents_cycleGraphAdjList 4)).mpr
    ⟨hbr, preconnected_cycleGraph.adj_of_isBridge hbr⟩
  rw [hres] at hmem; simp at hmem

end Witnesses

end Papers.arxiv_1011_0620
