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

public import Papers.arxiv_1011_0620.EarColoring
public import PaperLib.Combinatorics.SimpleGraph.TwoSweepDiam

/-!
# Linear-Time Multi-Source BFS Ear-Finding and Coloring (Algorithm 1)

This module implements and verifies Algorithm 1 from Section 3.1.2 of
Basavaraju, Chandran, Rajendraprasad, and Ramaswamy, *Rainbow Connection Number and Radius*
(`arXiv:1011.0620`, inside `namespace Papers.arxiv_1011_0620`), on computable adjacency-list
graphs `SimpleGraph.AdjListGraph n`:

1. **Computable Algorithm 1 (`DomGrowResult`, `colorAncestors`, `algDomGrow`)**:
   - Maintains per-vertex side information `parent`, `parentEdgeColour`, `foot`, and `depth`,
     symmetric partial edge coloring `earCol`, grown vertex set `dNext`, and step counter `steps`.
   - Colors only uncolored edges along each discovered ear `P = u₀ T u - v T v₀` in time
     proportional to the number of uncolored edges.
2. **Pure multi-source BFS forest & `foot` invariants**:
   - Exact shortest-path distance `G.edistToSet x Dk = res.depth x`, adjacency-list reachability,
     parent-chain reconstruction, and disjointness of distinct `foot` trees outside `Dk`.
3. **FIFO active-meeting depth window**:
   - Every active meeting `(u, v)` satisfies `depth u ≤ depth v ≤ depth u + 1`, yielding both
     `depth u ≤ p / 2` and `depth v ≤ p / 2` for `p = depth u + 1 + depth v`.
4. **Linear step-count bounds**:
   - `steps ≤ n + 2 * ∑ v, (A.adj v).length` on any `AdjListGraph n`, and
     `steps ≤ 3 * ∑ v, (A.adj v).length + 1` on connected graphs.

## Main declarations

- `DomGrowResult`, `setEdgeCol`, `colorAncestors`, `earTargetCol`, `algDomGrowMeetStep`,
  `algDomGrowStep`, `algDomGrowScan`, `algDomGrowLoop`, `algDomGrowInit`, `algDomGrowList`,
  `algDomGrow`, `algDomGrow_def`, `AlgDomGrowTrace`
- `algDomGrowList_trace`, `algDomGrow_trace`, `AlgDomGrowTrace.dk_sideInfo`,
  `AlgDomGrowTrace.foot_iff_parent`, `AlgDomGrowTrace.foot_not_mem`,
  `AlgDomGrowTrace.parent_spec`, `AlgDomGrowTrace.depth_eq_edist`,
  `AlgDomGrowTrace.pec_not_mem`, `AlgDomGrowTrace.pec_anc_closed`,
  `AlgDomGrowTrace.active_spec`, `AlgDomGrowTrace.foot_spec_and_treeWalk`,
  `AlgDomGrowTrace.active_meeting_depth_window`, `depth_le_half_of_active_window`
- `algDomGrow_visited_of_adj`, `algDomGrow_meeting_captured`, `algDomGrow_foot_spec`,
  `algDomGrow_depth_eq_edist`, `algDomGrow_steps_le`, `algDomGrow_steps_le_of_connected`

## Source correspondence

Corresponds to `main.tex` (Section 3.1.2 and Algorithm 1).
-/

public section

namespace Papers.arxiv_1011_0620

open SimpleGraph

/-! ### 1. Algorithm 1 Side Information and Computable Loops -/

section AlgorithmDef

/-- Output and side-information record for Algorithm 1 on `Fin n`,
storing BFS tree pointers `parent`, root-pool edge colors `parentEdgeColour`, BFS `foot` pairs
`(v₁, v₀)`, vertex `depth`, symmetric partial ear coloring `earCol`, grown vertex set `dNext`,
and explicit operation counter `steps`. -/
@[ext]
structure DomGrowResult (n : ℕ) where
  /-- BFS tree parent in `V \ Dk` (or `none` for vertices in `Dk` or unvisited). -/
  parent : Fin n → Option (Fin n)
  /-- Color assigned to `(v, parent v)` in `ℕ ⊕ ℕ` (`Sum.inl` = pool `A`, `Sum.inr` = pool `B`). -/
  parentEdgeColour : Fin n → Option (ℕ ⊕ ℕ)
  /-- Pair `(v₁, v₀)` where `v₀ ∈ Dk` and `v₁ ∈ N(Dk) \ Dk` lie at the foot of `v`'s tree. -/
  foot : Fin n → Option (Fin n × Fin n)
  /-- Multi-source BFS depth from `Dk`. -/
  depth : Fin n → ℕ
  /-- Symmetric partial edge-coloring map on `Fin n`. -/
  earCol : Fin n → Fin n → Option (ℕ ⊕ ℕ)
  /-- Grown vertex set `D^{k-1}` initialized to `Dk`. -/
  dNext : Finset (Fin n)
  /-- Explicit operation counter (neighbor checks + edge colorings). -/
  steps : ℕ

/-- Symmetrically assign color `col` to the undirected pair `{a, b}` in `ec`. -/
@[expose]
def setEdgeCol {n : ℕ} (ec : Fin n → Fin n → Option (ℕ ⊕ ℕ)) (a b : Fin n)
    (col : ℕ ⊕ ℕ) : Fin n → Fin n → Option (ℕ ⊕ ℕ) :=
  fun x y ↦ if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then some col else ec x y

lemma setEdgeCol_def {n : ℕ} (ec : Fin n → Fin n → Option (ℕ ⊕ ℕ)) (a b : Fin n)
    (col : ℕ ⊕ ℕ) : setEdgeCol ec a b col =
      fun x y ↦ if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then some col else ec x y := rfl

@[simp, grind =]
lemma setEdgeCol_apply {n : ℕ} (ec : Fin n → Fin n → Option (ℕ ⊕ ℕ)) (a b : Fin n)
    (col : ℕ ⊕ ℕ) (x y : Fin n) : setEdgeCol ec a b col x y =
      if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then some col else ec x y := rfl

/-- Walk up uncolored parent edges starting from `x`, assigning colors via `targetCol` and
stopping immediately upon reaching `Dk` (`parent x = none`) or an already-colored edge
(`pec x ≠ none`). -/
@[expose]
def colorAncestors {n : ℕ} (targetCol : ℕ → ℕ ⊕ ℕ) (parent : Fin n → Option (Fin n))
    (depth : Fin n → ℕ) (isLeft : Bool) (pLen : ℕ) :
    ℕ → Fin n → (Fin n → Option (ℕ ⊕ ℕ)) → (Fin n → Fin n → Option (ℕ ⊕ ℕ)) →
    Finset (Fin n) → ℕ →
    (Fin n → Option (ℕ ⊕ ℕ)) × (Fin n → Fin n → Option (ℕ ⊕ ℕ)) × Finset (Fin n) × ℕ
  | 0, _, pec, ec, dNext, steps => (pec, ec, dNext, steps)
  | fuel + 1, x, pec, ec, dNext, steps =>
    match parent x, pec x with
    | some px, none =>
      let col := targetCol (if isLeft then depth x - 1 else pLen - depth x)
      colorAncestors targetCol parent depth isLeft pLen fuel px
        (Function.update pec x (some col)) (setEdgeCol ec px x col)
        (insert x (insert px dNext)) (steps + 1)
    | _, _ => (pec, ec, dNext, steps)

@[simp]
lemma colorAncestors_zero {n : ℕ} (targetCol : ℕ → ℕ ⊕ ℕ) (parent : Fin n → Option (Fin n))
    (depth : Fin n → ℕ) (isLeft : Bool) (pLen : ℕ) (x : Fin n)
    (pec : Fin n → Option (ℕ ⊕ ℕ)) (ec : Fin n → Fin n → Option (ℕ ⊕ ℕ))
    (dNext : Finset (Fin n)) (steps : ℕ) :
    colorAncestors targetCol parent depth isLeft pLen 0 x pec ec dNext steps =
      (pec, ec, dNext, steps) := rfl

lemma colorAncestors_succ {n : ℕ} (targetCol : ℕ → ℕ ⊕ ℕ) (parent : Fin n → Option (Fin n))
    (depth : Fin n → ℕ) (isLeft : Bool) (pLen fuel : ℕ) (x : Fin n)
    (pec : Fin n → Option (ℕ ⊕ ℕ)) (ec : Fin n → Fin n → Option (ℕ ⊕ ℕ))
    (dNext : Finset (Fin n)) (steps : ℕ) :
    colorAncestors targetCol parent depth isLeft pLen (fuel + 1) x pec ec dNext steps =
      match parent x, pec x with
      | some px, none =>
        let col := targetCol (if isLeft then depth x - 1 else pLen - depth x)
        colorAncestors targetCol parent depth isLeft pLen fuel px
          (Function.update pec x (some col)) (setEdgeCol ec px x col)
          (insert x (insert px dNext)) (steps + 1)
      | _, _ => (pec, ec, dNext, steps) := rfl

/-- Target ear-color index helper for Algorithm 1: given length `p` and orientation flag `fwd`,
assigns `evenEarColor p j` if `fwd = true` and `evenEarColor p (p - 1 - j)` if `fwd = false`. -/
@[expose]
def earTargetCol (p : ℕ) (fwd : Bool) (j : ℕ) : ℕ ⊕ ℕ :=
  if fwd then evenEarColor p j else evenEarColor p (p - 1 - j)

lemma earTargetCol_def (p : ℕ) (fwd : Bool) (j : ℕ) :
    earTargetCol p fwd j = if fwd then evenEarColor p j else evenEarColor p (p - 1 - j) := rfl

/-- Active-meeting ear-coloring update of Algorithm 1 when `foot v ≠ foot u` and at least one
branch root is uncolored. -/
@[expose]
def algDomGrowMeetStep {n : ℕ} (u v : Fin n) (cU cV : Option (ℕ ⊕ ℕ))
    (st : DomGrowResult n) : DomGrowResult n :=
  let p := st.depth u + 1 + st.depth v
  let fwd := (cU == some (Sum.inl 0)) || (cV == some (Sum.inr 0)) || (cU.isNone && cV.isNone)
  let targetCol := earTargetCol p fwd
  let r1 := colorAncestors targetCol st.parent st.depth true p
    (st.depth u) u st.parentEdgeColour st.earCol st.dNext (st.steps + 1)
  let r3 := colorAncestors targetCol st.parent st.depth false p
    (st.depth v) v r1.1 (setEdgeCol r1.2.1 u v (targetCol (st.depth u)))
    (insert u (insert v r1.2.2.1)) (r1.2.2.2 + 1)
  { st with parentEdgeColour := r3.1, earCol := r3.2.1, dNext := r3.2.2.1, steps := r3.2.2.2 }

lemma algDomGrowMeetStep_def {n : ℕ} (u v : Fin n) (cU cV : Option (ℕ ⊕ ℕ))
    (st : DomGrowResult n) :
    algDomGrowMeetStep u v cU cV st =
      let p := st.depth u + 1 + st.depth v
      let fwd := (cU == some (Sum.inl 0)) || (cV == some (Sum.inr 0)) || (cU.isNone && cV.isNone)
      let targetCol := earTargetCol p fwd
      let r1 := colorAncestors targetCol st.parent st.depth true p
        (st.depth u) u st.parentEdgeColour st.earCol st.dNext (st.steps + 1)
      let r3 := colorAncestors targetCol st.parent st.depth false p
        (st.depth v) v r1.1 (setEdgeCol r1.2.1 u v (targetCol (st.depth u)))
        (insert u (insert v r1.2.2.1)) (r1.2.2.2 + 1)
      { st with
        parentEdgeColour := r3.1, earCol := r3.2.1, dNext := r3.2.2.1, steps := r3.2.2.2 } := rfl

/-- Single neighbor-inspection step of Algorithm 1 when popped vertex `u` inspects neighbor
`v`. Updates `(q, st)` on unvisited vertices (`foot v = none`) and evenly colors uncolored edges
on active meetings (`foot v ≠ foot u` and `cU = none ∨ cV = none`). -/
@[expose]
def algDomGrowStep {n : ℕ} (inDk : Fin n → Bool) (u v : Fin n)
    (q : List (Fin n)) (st : DomGrowResult n) : List (Fin n) × DomGrowResult n :=
  if inDk v then (q, { st with steps := st.steps + 1 })
  else match st.foot v with
    | none =>
      let f := match st.foot u with | none => (v, u) | some p => p
      (q ++ [v],
        { st with
          foot := Function.update st.foot v (some f)
          parent := Function.update st.parent v (some u)
          depth := Function.update st.depth v (st.depth u + 1)
          steps := st.steps + 1 })
    | some (v₁, _) =>
      if st.foot v = st.foot u then (q, { st with steps := st.steps + 1 })
      else
        let cU := match st.foot u with | none => none | some (u₁, _) => st.parentEdgeColour u₁
        if cU.isNone || (st.parentEdgeColour v₁).isNone then
          (q, algDomGrowMeetStep u v cU (st.parentEdgeColour v₁) st)
        else (q, { st with steps := st.steps + 1 })

lemma algDomGrowStep_def {n : ℕ} (inDk : Fin n → Bool) (u v : Fin n)
    (q : List (Fin n)) (st : DomGrowResult n) :
    algDomGrowStep inDk u v q st =
      (if inDk v then (q, { st with steps := st.steps + 1 })
      else match st.foot v with
        | none =>
          let f := match st.foot u with | none => (v, u) | some p => p
          (q ++ [v],
            { st with
              foot := Function.update st.foot v (some f)
              parent := Function.update st.parent v (some u)
              depth := Function.update st.depth v (st.depth u + 1)
              steps := st.steps + 1 })
        | some (v₁, _) =>
          if st.foot v = st.foot u then (q, { st with steps := st.steps + 1 })
          else
            let cU := match st.foot u with | none => none | some (u₁, _) => st.parentEdgeColour u₁
            if cU.isNone || (st.parentEdgeColour v₁).isNone then
              (q, algDomGrowMeetStep u v cU (st.parentEdgeColour v₁) st)
            else (q, { st with steps := st.steps + 1 })) := rfl

/-- Scan the remaining adjacency list `rem` of popped vertex `u` in Algorithm 1. -/
@[expose]
def algDomGrowScan {n : ℕ} (inDk : Fin n → Bool) (u : Fin n) :
    List (Fin n) → List (Fin n) → DomGrowResult n → List (Fin n) × DomGrowResult n
  | [], q, st => (q, st)
  | v :: rem, q, st =>
    let res := algDomGrowStep inDk u v q st; algDomGrowScan inDk u rem res.1 res.2

@[simp]
lemma algDomGrowScan_nil {n : ℕ} (inDk : Fin n → Bool) (u : Fin n)
    (q : List (Fin n)) (st : DomGrowResult n) : algDomGrowScan inDk u [] q st = (q, st) := rfl

@[simp]
lemma algDomGrowScan_cons {n : ℕ} (inDk : Fin n → Bool) (u v : Fin n)
    (rem q : List (Fin n)) (st : DomGrowResult n) :
    algDomGrowScan inDk u (v :: rem) q st =
      let res := algDomGrowStep inDk u v q st; algDomGrowScan inDk u rem res.1 res.2 := rfl

/-- Fuel-bounded outer BFS queue loop of Algorithm 1. -/
@[expose]
def algDomGrowLoop {n : ℕ} (A : AdjListGraph n) (inDk : Fin n → Bool) :
    ℕ → List (Fin n) → DomGrowResult n → DomGrowResult n
  | 0, _, st | _ + 1, [], st => st
  | fuel + 1, u :: rest, st =>
    let res := algDomGrowScan inDk u (A.adj u) rest st
    algDomGrowLoop A inDk fuel res.1 res.2

@[simp]
lemma algDomGrowLoop_zero {n : ℕ} (A : AdjListGraph n) (inDk : Fin n → Bool)
    (q : List (Fin n)) (st : DomGrowResult n) : algDomGrowLoop A inDk 0 q st = st := rfl

@[simp]
lemma algDomGrowLoop_nil {n : ℕ} (A : AdjListGraph n) (inDk : Fin n → Bool)
    (fuel : ℕ) (st : DomGrowResult n) : algDomGrowLoop A inDk fuel [] st = st := by
  cases fuel <;> rfl

lemma algDomGrowLoop_cons {n : ℕ} (A : AdjListGraph n) (inDk : Fin n → Bool)
    (fuel : ℕ) (u : Fin n) (rest : List (Fin n)) (st : DomGrowResult n) :
    algDomGrowLoop A inDk (fuel + 1) (u :: rest) st =
      let res := algDomGrowScan inDk u (A.adj u) rest st
      algDomGrowLoop A inDk fuel res.1 res.2 := rfl

/-- Initial state of Algorithm 1 for initial vertex set `dInit`. -/
@[expose]
def algDomGrowInit {n : ℕ} (dInit : Finset (Fin n)) : DomGrowResult n where
  parent := fun _ ↦ none
  parentEdgeColour := fun _ ↦ none
  foot := fun _ ↦ none
  depth := fun _ ↦ 0
  earCol := fun _ _ ↦ none
  dNext := dInit
  steps := 0

lemma algDomGrowInit_def {n : ℕ} (dInit : Finset (Fin n)) :
    algDomGrowInit dInit = ⟨fun _ ↦ none, fun _ ↦ none, fun _ ↦ none,
      fun _ ↦ 0, fun _ _ ↦ none, dInit, 0⟩ := rfl

/-- Algorithm 1 on an explicit duplicate-free initial queue `initQ` and
membership predicate `inDk : Fin n → Bool`. -/
@[expose]
def algDomGrowList {n : ℕ} (A : AdjListGraph n) (initQ : List (Fin n))
    (inDk : Fin n → Bool) : DomGrowResult n :=
  algDomGrowLoop A inDk n initQ (algDomGrowInit initQ.toFinset)

lemma algDomGrowList_def {n : ℕ} (A : AdjListGraph n) (initQ : List (Fin n))
    (inDk : Fin n → Bool) :
    algDomGrowList A initQ inDk =
      algDomGrowLoop A inDk n initQ (algDomGrowInit initQ.toFinset) := rfl

/-- Algorithm 1 taking an adjacency-list graph `A : AdjListGraph n` and
a finite set `Dk : Finset (Fin n)`. -/
@[expose]
def algDomGrow {n : ℕ} (A : AdjListGraph n) (Dk : Finset (Fin n)) : DomGrowResult n :=
  algDomGrowList A ((List.finRange n).filter (fun v ↦ decide (v ∈ Dk)))
    (fun v ↦ decide (v ∈ Dk))

lemma algDomGrow_def {n : ℕ} (A : AdjListGraph n) (Dk : Finset (Fin n)) :
    algDomGrow A Dk =
      algDomGrowList A ((List.finRange n).filter (fun v ↦ decide (v ∈ Dk)))
        (fun v ↦ decide (v ∈ Dk)) := rfl

/-- Operational reachability relation for Algorithm 1, tracking the
BFS queue `q`, currently scanning `(u, rem)` pair `active` (`none` at outer loop boundaries),
and side-information record `st`. -/
inductive AlgDomGrowTrace {n : ℕ} (A : AdjListGraph n) (initQ : List (Fin n))
    (inDk : Fin n → Bool) :
    List (Fin n) → Option (Fin n × List (Fin n)) → DomGrowResult n → Prop
  | init : AlgDomGrowTrace A initQ inDk initQ none (algDomGrowInit initQ.toFinset)
  | pop {u : Fin n} {rest : List (Fin n)} {st : DomGrowResult n} :
      AlgDomGrowTrace A initQ inDk (u :: rest) none st →
      AlgDomGrowTrace A initQ inDk rest (some (u, A.adj u)) st
  | scanStep {u v : Fin n} {rem q : List (Fin n)} {st : DomGrowResult n} :
      AlgDomGrowTrace A initQ inDk q (some (u, v :: rem)) st →
      AlgDomGrowTrace A initQ inDk (algDomGrowStep inDk u v q st).1 (some (u, rem))
        (algDomGrowStep inDk u v q st).2
  | finishScan {u : Fin n} {q : List (Fin n)} {st : DomGrowResult n} :
      AlgDomGrowTrace A initQ inDk q (some (u, [])) st →
      AlgDomGrowTrace A initQ inDk q none st

end AlgorithmDef

/-! ### 2. Multi-Source BFS Forest, `foot` Paths, and Depth-Window Helpers -/

section InvariantsAndHelpers

private lemma edistToSet_le_add_one_of_adj {V : Type*} {G : SimpleGraph V} {S : Set V}
    {x y : V} (hxy : G.Adj x y) : G.edistToSet y S ≤ G.edistToSet x S + 1 := by
  by_contra! hlt
  rcases eq_or_ne (G.edistToSet x S) ⊤ with htop | hntop
  · simp [htop] at hlt
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hntop; rw [← hd] at hlt
    have hex : ∃ s ∈ S, G.edist x s ≤ d := by
      by_contra! hno
      have hge := (le_edistToSet_iff).mpr fun s hs ↦ Order.add_one_le_of_lt (hno s hs)
      rw [← hd] at hge; norm_cast at hge; omega
    obtain ⟨s, hs, hxs⟩ := hex
    have hy : G.edistToSet y S ≤ (d : ℕ∞) + 1 := (edistToSet_le_of_mem hs).trans <|
      SimpleGraph.edist_triangle.trans <| by
        rw [edist_eq_one_iff_adj.mpr hxy.symm]
        exact (add_le_add_right hxs 1).trans_eq (add_comm _ _)
    exact absurd (hy.trans_lt hlt) (lt_irrefl _)

private lemma exists_adj_edistToSet_pred {V : Type*} {G : SimpleGraph V}
    {S : Set V} {z : V} {m : ℕ} (hz : G.edistToSet z S = ((m + 1 : ℕ) : ℕ∞)) :
    ∃ y : V, G.edistToSet y S = (m : ℕ∞) ∧ G.Adj y z := by
  have hex : ∃ s ∈ S, G.edist z s = ((m + 1 : ℕ) : ℕ∞) := by
    by_contra! hne
    have hge : ((m + 2 : ℕ) : ℕ∞) ≤ G.edistToSet z S := le_edistToSet_iff.mpr fun s hs ↦ by
      have hge1 : ((m + 1 : ℕ) : ℕ∞) ≤ G.edist z s := hz ▸ edistToSet_le_of_mem hs
      rcases eq_or_ne (G.edist z s) ⊤ with htop | hntop
      · rw [htop]; exact le_top
      · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hntop
        have := hne s hs; rw [← hd] at this hge1 ⊢; norm_cast at this hge1 ⊢; omega
    rw [hz] at hge; norm_cast at hge; omega
  obtain ⟨s, hsS, hzs⟩ := hex
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (hzs ▸ ENat.natCast_ne_top (m + 1))
  rw [hzs, Nat.cast_inj] at hp
  cases p with
  | nil => simp at hp
  | @cons _ y _ hadj q =>
    have hq_len : q.length = m := by simp only [Walk.length_cons] at hp; omega
    have hy_le : G.edistToSet y S ≤ (m : ℕ∞) :=
      (edistToSet_le_of_mem hsS).trans (q.edist_le.trans (by rw [hq_len]))
    have htri := edistToSet_le_add_one_of_adj (S := S) hadj.symm; rw [hz] at htri
    have hy_ge : (m : ℕ∞) ≤ G.edistToSet y S := by
      rcases eq_or_ne (G.edistToSet y S) ⊤ with htop | hntop
      · rw [htop]; exact le_top
      · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hntop
        rw [← hd] at htri ⊢; norm_cast at htri ⊢; omega
    exact ⟨y, le_antisymm hy_le hy_ge, hadj.symm⟩

private lemma edistToSet_eq_nat_of_le {V : Type*} {G : SimpleGraph V} {S : Set V}
    {x : V} {k : ℕ} (hle : G.edistToSet x S ≤ (k : ℕ∞)) :
    ∃ m : ℕ, m ≤ k ∧ G.edistToSet x S = (m : ℕ∞) := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle)
  rw [← hm] at hle; exact ⟨m, Nat.cast_le.mp hle, hm.symm⟩

private def IsVisited {n : ℕ} (inDk : Fin n → Bool) (st : DomGrowResult n) (x : Fin n) : Prop :=
  inDk x = true ∨ (st.foot x).isSome

private def IsProcessedEdge {n : ℕ} (G : SimpleGraph (Fin n)) (inDk : Fin n → Bool)
    (q : List (Fin n)) (active : Option (Fin n × List (Fin n))) (st : DomGrowResult n)
    (w z : Fin n) : Prop :=
  G.Adj w z ∧ IsVisited inDk st w ∧ w ∉ q ∧
    match active with
    | none => True
    | some (u, rem) => w = u → z ∉ rem

private def stepFilter {n : ℕ} (inDk : Fin n → Bool) (q : List (Fin n))
    (active : Option (Fin n × List (Fin n))) (st : DomGrowResult n) : Finset (Fin n) :=
  Finset.univ.filter fun w ↦
    (inDk w || (st.foot w).isSome) && decide (w ∉ q) &&
    match active with
    | none => true
    | some p => decide (w ≠ p.1)

private structure DomGrowInv {n : ℕ} (A : AdjListGraph n) (G : SimpleGraph (Fin n))
    (inDk : Fin n → Bool) (q : List (Fin n)) (active : Option (Fin n × List (Fin n)))
    (st : DomGrowResult n) : Prop where
  nodup : q.Nodup
  queue_visited : ∀ x ∈ q, IsVisited inDk st x
  active_spec : match active with
    | none => True
    | some (u, rem) =>
      IsVisited inDk st u ∧ u ∉ q ∧ rem <:+ A.adj u ∧
        (∀ x ∈ q, st.depth u ≤ st.depth x ∧ st.depth x ≤ st.depth u + 1)
  sorted : q.Pairwise (fun a b ↦ st.depth a ≤ st.depth b)
  diam_le_one : ∀ a ∈ q, ∀ b ∈ q, st.depth b ≤ st.depth a + 1
  dk_unflagged : ∀ x, inDk x = true → st.foot x = none ∧ st.parent x = none ∧ st.depth x = 0
  foot_iff_parent : ∀ x, (st.foot x).isSome ↔ (st.parent x).isSome
  foot_not_dk : ∀ x, (st.foot x).isSome → inDk x = false
  parent_spec : ∀ x px, st.parent x = some px →
    G.Adj px x ∧ IsVisited inDk st px ∧ st.depth x = st.depth px + 1 ∧
      st.foot x = match st.foot px with | none => some (x, px) | some f => some f
  parent_processed : ∀ x px, st.parent x = some px →
    px ∉ q ∧ match active with | none => True | some (u, rem) => px = u → x ∉ rem
  depth_eq_edist : ∀ x, IsVisited inDk st x →
    G.edistToSet x {z | inDk z = true} = (st.depth x : ℕ∞)
  expanded_closed : ∀ w z, IsProcessedEdge G inDk q active st w z → IsVisited inDk st z
  pec_not_dk : ∀ x, (st.parentEdgeColour x).isSome → inDk x = false ∧ (st.foot x).isSome
  pec_anc_closed : ∀ x px, st.parent x = some px → (st.parentEdgeColour x).isSome →
    inDk px = false → (st.parentEdgeColour px).isSome
  processed_meeting_pec : ∀ w z, IsProcessedEdge G inDk q active st w z →
    inDk z = false → st.foot z ≠ st.foot w → st.parent z ≠ some w →
    (inDk w = false → ∀ u₁ u₀, st.foot w = some (u₁, u₀) → (st.parentEdgeColour u₁).isSome) ∧
      (∀ v₁ v₀, st.foot z = some (v₁, v₀) → (st.parentEdgeColour v₁).isSome)
  steps_le : st.steps ≤
    2 * (∑ w ∈ stepFilter inDk q active st, (A.adj w).length +
      match active with | none => 0 | some p => (A.adj p.1).length - p.2.length) +
    (Finset.univ.filter fun x ↦ (st.parentEdgeColour x).isSome).card

private lemma visited_of_edist_le_active {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    {inDk : Fin n → Bool} {q : List (Fin n)} {u : Fin n} {rem : List (Fin n)}
    {st : DomGrowResult n} (hinv : DomGrowInv A G inDk q (some (u, rem)) st) :
    ∀ m : ℕ, m ≤ st.depth u → ∀ z : Fin n,
      G.edistToSet z {w | inDk w = true} = (m : ℕ∞) →
      IsVisited inDk st z ∧ (m < st.depth u → z ∉ q ∧ z ≠ u) := by
  intro m
  induction m with
  | zero =>
    intro hm z hz
    rw [Nat.cast_zero, edistToSet_eq_zero_iff] at hz
    refine ⟨.inl hz, fun hlt ↦ ?_⟩
    have hdz := (hinv.dk_unflagged z hz).2.2
    refine ⟨fun hzq ↦ ?_, fun heq ↦ by subst heq; rw [hdz] at hlt; omega⟩
    have hle := (hinv.active_spec.2.2.2 z hzq).1
    omega
  | succ m ih =>
    intro hm z hz
    obtain ⟨y, hy, hyz⟩ := exists_adj_edistToSet_pred hz
    have hy_step := ih (by omega) y hy
    have hy_out := hy_step.2 (by omega)
    have hpedge : IsProcessedEdge G inDk q (some (u, rem)) st y z :=
      ⟨hyz, hy_step.1, hy_out.1, fun heq ↦ absurd heq hy_out.2⟩
    have hz_vis := hinv.expanded_closed y z hpedge
    refine ⟨hz_vis, fun hlt ↦ ?_⟩
    have hdz : st.depth z = m + 1 := by
      have hde := hinv.depth_eq_edist z hz_vis
      rw [hz] at hde
      exact_mod_cast hde.symm
    refine ⟨fun hzq ↦ ?_, fun heq ↦ by subst heq; rw [hdz] at hlt; omega⟩
    have hle := (hinv.active_spec.2.2.2 z hzq).1
    omega

private lemma domGrowInv_active_window {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {inDk : Fin n → Bool} {q : List (Fin n)}
    {u v : Fin n} {rem : List (Fin n)} {st : DomGrowResult n}
    (hinv : DomGrowInv A G inDk q (some (u, v :: rem)) st)
    (hv_dk : inDk v = false) (v₁ v₀ : Fin n) (hv_foot : st.foot v = some (v₁, v₀))
    (hne_foot : st.foot v ≠ st.foot u)
    (hc : ((match st.foot u with | none => none | some (u₁, _) => st.parentEdgeColour u₁).isNone ||
      (st.parentEdgeColour v₁).isNone) = true) :
    st.depth u ≤ st.depth v ∧ st.depth v ≤ st.depth u + 1 := by
  have huv : G.Adj u v := (hA.mem_adj_iff u v).mp (hinv.active_spec.2.2.1.subset (by simp))
  have hv_vis : IsVisited inDk st v := .inr (by simp [hv_foot])
  have hdu_ed := hinv.depth_eq_edist u hinv.active_spec.1
  have hdv_ed := hinv.depth_eq_edist v hv_vis
  have hle_right : st.depth v ≤ st.depth u + 1 := by
    have htri := edistToSet_le_add_one_of_adj (S := {w | inDk w = true}) huv
    rw [hdu_ed, hdv_ed] at htri; exact_mod_cast htri
  refine ⟨?_, hle_right⟩
  by_contra! hlt
  obtain ⟨pv, hpv⟩ := Option.isSome_iff_exists.mp ((hinv.foot_iff_parent v).mp (by simp [hv_foot]))
  have hdv_pos : 1 ≤ st.depth v := by rw [(hinv.parent_spec v pv hpv).2.2.1]; omega
  have hu_dk : inDk u = false := by
    by_contra hu_t
    have hu_t' : inDk u = true := by cases h : inDk u <;> simp_all
    have := (hinv.dk_unflagged u hu_t').2.2; omega
  obtain ⟨⟨u₁, u₀⟩, hu_foot⟩ :=
    Option.isSome_iff_exists.mp (hinv.active_spec.1.resolve_left (by simp [hu_dk]))
  have hv_out := (visited_of_edist_le_active hinv (st.depth v) (by omega) v hdv_ed).2 hlt
  have hpedge : IsProcessedEdge G inDk q (some (u, v :: rem)) st v u :=
    ⟨huv.symm, hv_vis, hv_out.1, fun heq ↦ absurd heq hv_out.2⟩
  have hpar_ne : st.parent u ≠ some v := fun hpu ↦ by
    have hfu := (hinv.parent_spec u v hpu).2.2.2; rw [hv_foot] at hfu
    exact hne_foot (hv_foot.trans hfu.symm)
  have hcap := hinv.processed_meeting_pec v u hpedge hu_dk hne_foot.symm hpar_ne
  have hcv := hcap.1 hv_dk v₁ v₀ hv_foot
  have hcu := hcap.2 u₁ u₀ hu_foot
  simp only [hu_foot] at hc
  cases h1 : st.parentEdgeColour u₁ <;> cases h2 : st.parentEdgeColour v₁ <;> simp_all

end InvariantsAndHelpers

/-! ### 3. Step-by-Step Invariant Preservation -/

section Preservation

private lemma sum_filter_update_none_card {n : ℕ} (pec : Fin n → Option (ℕ ⊕ ℕ))
    {x : Fin n} (hx : pec x = none) (col : ℕ ⊕ ℕ) :
    (Finset.univ.filter fun w ↦ Function.update pec x (some col) w = none).card + 1 =
      (Finset.univ.filter fun w ↦ pec w = none).card := by
  have hfilt : (Finset.univ.filter fun w ↦ Function.update pec x (some col) w = none) =
      (Finset.univ.filter fun w ↦ pec w = none).erase x := by
    ext w
    by_cases hwx : w = x <;> simp [hwx]
  rw [hfilt, Finset.card_erase_of_mem (by simp [hx])]
  have hpos : 0 < (Finset.univ.filter fun w ↦ pec w = none).card :=
    Finset.card_pos.mpr ⟨x, by simp [hx]⟩
  omega

private lemma pec_root_isSome_of_anc {n : ℕ} (inDk : Fin n → Bool)
    (parent : Fin n → Option (Fin n)) (foot : Fin n → Option (Fin n × Fin n))
    (depth : Fin n → ℕ)
    (hdk : ∀ w, inDk w = true → foot w = none ∧ parent w = none ∧ depth w = 0)
    (hpar : ∀ w pw, parent w = some pw →
      depth w = depth pw + 1 ∧
      foot w = match foot pw with | none => some (w, pw) | some f => some f)
    (hfoot_par : ∀ w, (foot w).isSome ↔ (parent w).isSome)
    (pec : Fin n → Option (ℕ ⊕ ℕ))
    (hpec_anc : ∀ w pw, parent w = some pw → (pec w).isSome → inDk pw = false → (pec pw).isSome) :
    ∀ d x x₁ x₀, depth x = d → foot x = some (x₁, x₀) → (pec x).isSome → (pec x₁).isSome := by
  intro d
  induction d with
  | zero =>
    intro x x₁ x₀ hdx hfx _
    obtain ⟨px, hpx⟩ := Option.isSome_iff_exists.mp ((hfoot_par x).mp (by simp [hfx]))
    have := (hpar x px hpx).1
    omega
  | succ d ih =>
    intro x x₁ x₀ hdx hfx hx_some
    obtain ⟨px, hpx⟩ := Option.isSome_iff_exists.mp ((hfoot_par x).mp (by simp [hfx]))
    obtain ⟨hd_eq, hf_eq⟩ := hpar x px hpx
    cases hfpx : foot px with
    | none =>
      rw [hfpx] at hf_eq
      rw [hfx] at hf_eq
      have h1 : x = x₁ := (Prod.mk.inj (Option.some.inj hf_eq)).1.symm
      exact h1 ▸ hx_some
    | some f =>
      rw [hfpx] at hf_eq
      rw [hfx] at hf_eq
      obtain rfl : f = (x₁, x₀) := Option.some.inj hf_eq.symm
      have hpx_dk : inDk px = false := by
        cases h : inDk px with
        | false => rfl
        | true => rw [(hdk px h).1] at hfpx; simp at hfpx
      exact ih px x₁ x₀ (by omega) hfpx (hpec_anc x px hpx hx_some hpx_dk)

private lemma colorAncestors_pec_steps {n : ℕ} (targetCol : ℕ → ℕ ⊕ ℕ)
    (inDk : Fin n → Bool) (parent : Fin n → Option (Fin n))
    (foot : Fin n → Option (Fin n × Fin n)) (depth : Fin n → ℕ)
    (hdk : ∀ w, inDk w = true → foot w = none ∧ parent w = none ∧ depth w = 0)
    (hfoot_dk : ∀ w, (foot w).isSome → inDk w = false)
    (hfoot_par : ∀ w, (foot w).isSome ↔ (parent w).isSome)
    (hpar : ∀ w pw, parent w = some pw →
      (inDk pw = true ∨ (foot pw).isSome) ∧ depth w = depth pw + 1 ∧
      foot w = match foot pw with | none => some (w, pw) | some f => some f) :
    ∀ (fuel : ℕ) (x : Fin n), depth x = fuel →
      ∀ (pec : Fin n → Option (ℕ ⊕ ℕ)) (ec : Fin n → Fin n → Option (ℕ ⊕ ℕ))
        (dNext : Finset (Fin n)) (steps : ℕ) (isLeft : Bool) (pLen : ℕ),
      (∀ w, (pec w).isSome → inDk w = false ∧ (foot w).isSome) →
      (∀ w pw, parent w = some pw → (pec w).isSome → inDk pw = false →
        (pec pw).isSome ∨ pw = x) →
      let r := colorAncestors targetCol parent depth isLeft pLen fuel x pec ec dNext steps
      (∀ w, (pec w).isSome → r.1 w = pec w) ∧
      (∀ w, (r.1 w).isSome → inDk w = false ∧ (foot w).isSome) ∧
      (∀ w pw, parent w = some pw → (r.1 w).isSome → inDk pw = false → (r.1 pw).isSome) ∧
      (∀ x₁ x₀, foot x = some (x₁, x₀) → (r.1 x₁).isSome) ∧
      r.2.2.2 + (Finset.univ.filter fun w ↦ r.1 w = none).card =
        steps + (Finset.univ.filter fun w ↦ pec w = none).card := by
  have hanc_none : ∀ {x : Fin n} {pec : Fin n → Option (ℕ ⊕ ℕ)}, parent x = none →
      (∀ w pw, parent w = some pw → (pec w).isSome → inDk pw = false →
        (pec pw).isSome ∨ pw = x) →
      ∀ w pw, parent w = some pw → (pec w).isSome → inDk pw = false → (pec pw).isSome := by
    intro x pec hpx_none hanc w pw hpw hw hpw_dk
    rcases hanc w pw hpw hw hpw_dk with h | rfl
    · exact h
    · have hps := (hfoot_par pw).mp ((hpar w pw hpw).1.resolve_left (by simp [hpw_dk]))
      rw [hpx_none] at hps; simp at hps
  intro fuel
  induction fuel with
  | zero =>
    intro x hx_fuel pec ec dNext steps isLeft pLen hnot hanc
    dsimp only; rw [colorAncestors_zero]
    have hpar_x_none : parent x = none := by
      cases h : parent x with
      | none => rfl
      | some px => have := (hpar x px h).2.1; omega
    refine ⟨fun _ _ ↦ rfl, hnot, hanc_none hpar_x_none hanc, fun x₁ x₀ hfx ↦ ?_, rfl⟩
    have hps := (hfoot_par x).mp (by simp [hfx]); rw [hpar_x_none] at hps; simp at hps
  | succ fuel ih =>
    intro x hx_fuel pec ec dNext steps isLeft pLen hnot hanc
    dsimp only; rw [colorAncestors_succ]
    cases hpx_eq : parent x with
    | none =>
      refine ⟨fun _ _ ↦ rfl, hnot, hanc_none hpx_eq hanc, fun x₁ x₀ hfx ↦ ?_, rfl⟩
      have hps := (hfoot_par x).mp (by simp [hfx]); rw [hpx_eq] at hps; simp at hps
    | some px =>
      cases hpec_x : pec x with
      | some col =>
        have hanc' : ∀ w pw, parent w = some pw → (pec w).isSome → inDk pw = false →
            (pec pw).isSome := fun w pw hpw hw hpw_dk ↦
          (hanc w pw hpw hw hpw_dk).elim id (fun heq ↦ heq ▸ by simp [hpec_x])
        refine ⟨fun _ _ ↦ rfl, hnot, hanc', fun x₁ x₀ hfx ↦ ?_, rfl⟩
        exact pec_root_isSome_of_anc inDk parent foot depth hdk
          (fun w pw hpw ↦ (hpar w pw hpw).2) hfoot_par pec hanc'
          (fuel + 1) x x₁ x₀ hx_fuel hfx (by simp [hpec_x])
      | none =>
        have hpar_x := hpar x px hpx_eq
        let j := if isLeft then depth x - 1 else pLen - depth x
        let pec' := Function.update pec x (some (targetCol j))
        have hnot' : ∀ w, (pec' w).isSome → inDk w = false ∧ (foot w).isSome := fun w hw ↦ by
          by_cases hwx : w = x
          · subst w; have hfs := (hfoot_par x).mpr (by rw [hpx_eq]; rfl)
            exact ⟨hfoot_dk _ hfs, hfs⟩
          · simp only [pec', Function.update_of_ne hwx] at hw; exact hnot w hw
        have hanc' : ∀ w pw, parent w = some pw → (pec' w).isSome → inDk pw = false →
            (pec' pw).isSome ∨ pw = px := fun w pw hpw hw hpw_dk ↦ by
          by_cases hwx : w = x
          · subst w; rw [hpx_eq, Option.some.injEq] at hpw; exact .inr hpw.symm
          · simp only [pec', Function.update_of_ne hwx] at hw
            rcases hanc w pw hpw hw hpw_dk with h | rfl
            · by_cases hpx' : pw = x
              · subst pw; exact .inl (by simp [pec'])
              · exact .inl (by simp [pec', hpx', h])
            · exact .inl (by simp [pec'])
        have hih := ih px (by omega) pec' (setEdgeCol ec px x (targetCol j))
          (insert x (insert px dNext)) (steps + 1) isLeft pLen hnot' hanc'
        refine ⟨fun w hw ↦ ?_, hih.2.1, hih.2.2.1, fun x₁ x₀ hfx ↦ ?_, ?_⟩
        · have hne : w ≠ x := fun heq ↦ by rw [heq, hpec_x] at hw; simp at hw
          have hw' : (pec' w).isSome := by simp [pec', hne, hw]
          rw [hih.1 w hw']; simp [pec', hne]
        · cases hfpx : foot px with
          | none =>
            have hfeq := hpar_x.2.2; rw [hfpx, hfx] at hfeq
            have hx1 : x₁ = x := (Prod.mk.inj (Option.some.inj hfeq)).1
            rw [hx1, hih.1 x (by simp [pec'])]; simp [pec']
          | some f =>
            have hfeq := hpar_x.2.2; rw [hfpx, hfx] at hfeq
            exact hih.2.2.2.1 x₁ x₀ ((Option.some.inj hfeq.symm) ▸ hfpx)
        · have hcard := sum_filter_update_none_card pec hpec_x (targetCol j)
          have heq_s := hih.2.2.2.2; dsimp only [j, pec'] at hcard heq_s ⊢; omega

private lemma domGrowInv_init {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true) :
    DomGrowInv A G inDk initQ none (algDomGrowInit initQ.toFinset) := by
  have hno {w} (hw : IsVisited inDk (algDomGrowInit initQ.toFinset) w) (hwn : w ∉ initQ) :
      False := hw.elim (fun h ↦ hwn ((hmem w).mpr h)) (by simp [algDomGrowInit])
  exact {
    nodup := hnd, queue_visited := fun x hx ↦ .inl ((hmem x).mp hx), active_spec := trivial,
    sorted := List.pairwise_of_forall_mem_list fun _ _ _ _ ↦ le_rfl,
    diam_le_one := fun _ _ _ _ ↦ by simp [algDomGrowInit],
    dk_unflagged := fun _ _ ↦ ⟨rfl, rfl, rfl⟩,
    foot_iff_parent := fun _ ↦ by simp [algDomGrowInit],
    foot_not_dk := fun _ h ↦ by simp [algDomGrowInit] at h,
    parent_spec := fun _ _ h ↦ by simp [algDomGrowInit] at h,
    parent_processed := fun _ _ h ↦ by simp [algDomGrowInit] at h,
    depth_eq_edist := fun x hx ↦ hx.elim
      (fun h ↦ by
        have h0 : G.edistToSet x {z | inDk z = true} = 0 := edistToSet_eq_zero_iff.mpr h
        simpa [algDomGrowInit] using h0)
      (by simp [algDomGrowInit]),
    expanded_closed := fun _ _ ⟨_, hw, hwn, _⟩ ↦ (hno hw hwn).elim,
    pec_not_dk := fun _ h ↦ by simp [algDomGrowInit] at h,
    pec_anc_closed := fun _ _ h ↦ by simp [algDomGrowInit] at h,
    processed_meeting_pec := fun _ _ ⟨_, hw, hwn, _⟩ ↦ (hno hw hwn).elim,
    steps_le := by simp [algDomGrowInit] }

private lemma domGrowInv_pop {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {inDk : Fin n → Bool} {u : Fin n} {rest : List (Fin n)}
    {st : DomGrowResult n} (hinv : DomGrowInv A G inDk (u :: rest) none st) :
    DomGrowInv A G inDk rest (some (u, A.adj u)) st := by
  rcases List.nodup_cons.mp hinv.nodup with ⟨hu_rest, hrest_nd⟩
  have hpe : ∀ w z, IsProcessedEdge G inDk rest (some (u, A.adj u)) st w z ↔
      IsProcessedEdge G inDk (u :: rest) none st w z := fun w z ↦ by
    simp only [IsProcessedEdge, List.mem_cons, not_or]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, ⟨fun heq ↦ by
        subst heq; exact h4 rfl ((hA.mem_adj_iff w z).mpr h1), h3⟩, trivial⟩,
      fun ⟨h1, h2, ⟨hne, h3⟩, _⟩ ↦ ⟨h1, h2, h3, fun heq ↦ absurd heq hne⟩⟩
  refine {
    nodup := hrest_nd
    queue_visited := fun x hx ↦ hinv.queue_visited x (.tail _ hx)
    active_spec := ⟨hinv.queue_visited u (by simp), hu_rest, List.suffix_refl _, fun x hx ↦
      ⟨(List.pairwise_cons.mp hinv.sorted).1 x hx, hinv.diam_le_one u (by simp) x (.tail _ hx)⟩⟩
    sorted := (List.pairwise_cons.mp hinv.sorted).2
    diam_le_one := fun a ha b hb ↦ hinv.diam_le_one a (.tail _ ha) b (.tail _ hb)
    dk_unflagged := hinv.dk_unflagged
    foot_iff_parent := hinv.foot_iff_parent
    foot_not_dk := hinv.foot_not_dk
    parent_spec := hinv.parent_spec
    parent_processed := fun x px hpx ↦ by
      have h := (hinv.parent_processed x px hpx).1; rw [List.mem_cons, not_or] at h
      exact ⟨h.2, fun heq ↦ absurd heq h.1⟩
    depth_eq_edist := hinv.depth_eq_edist
    expanded_closed := fun w z h ↦ hinv.expanded_closed w z ((hpe w z).mp h)
    pec_not_dk := hinv.pec_not_dk
    pec_anc_closed := hinv.pec_anc_closed
    processed_meeting_pec := fun w z h ↦ hinv.processed_meeting_pec w z ((hpe w z).mp h)
    steps_le := ?_ }
  have hfilt : stepFilter inDk rest (some (u, A.adj u)) st =
      stepFilter inDk (u :: rest) none st := by
    ext w; simp only [stepFilter, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq, List.mem_cons, not_or]; tauto
  have hle := hinv.steps_le; dsimp only at hle ⊢; rw [hfilt, Nat.sub_self, add_zero]; exact hle

private lemma domGrowInv_finishScan {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    {inDk : Fin n → Bool} {u : Fin n} {q : List (Fin n)} {st : DomGrowResult n}
    (hinv : DomGrowInv A G inDk q (some (u, [])) st) : DomGrowInv A G inDk q none st := by
  have hpe : ∀ w z, IsProcessedEdge G inDk q none st w z ↔
      IsProcessedEdge G inDk q (some (u, [])) st w z := fun _ _ ↦ by simp [IsProcessedEdge]
  refine {
    nodup := hinv.nodup, queue_visited := hinv.queue_visited, active_spec := trivial,
    sorted := hinv.sorted, diam_le_one := hinv.diam_le_one, dk_unflagged := hinv.dk_unflagged,
    foot_iff_parent := hinv.foot_iff_parent, foot_not_dk := hinv.foot_not_dk,
    parent_spec := hinv.parent_spec,
    parent_processed := fun x px hpx ↦ ⟨(hinv.parent_processed x px hpx).1, trivial⟩,
    depth_eq_edist := hinv.depth_eq_edist,
    expanded_closed := fun w z h ↦ hinv.expanded_closed w z ((hpe w z).mp h),
    pec_not_dk := hinv.pec_not_dk, pec_anc_closed := hinv.pec_anc_closed,
    processed_meeting_pec := fun w z h ↦ hinv.processed_meeting_pec w z ((hpe w z).mp h),
    steps_le := ?_ }
  let Sw := stepFilter inDk q none st
  let Swo := stepFilter inDk q (some (u, [])) st
  have hu_mem : u ∈ Sw := by
    simp only [Sw, stepFilter, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_true,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.isSome_iff_exists]
    exact ⟨hinv.active_spec.1.imp id (fun h ↦ Option.isSome_iff_exists.mp h), hinv.active_spec.2.1⟩
  have herase : Swo = Sw.erase u := by
    ext w; simp only [Swo, Sw, stepFilter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Bool.and_eq_true, decide_eq_true_eq]; tauto
  have hsum := herase ▸ (add_comm (A.adj u).length _ ▸
    Finset.add_sum_erase Sw (fun w ↦ (A.adj w).length) hu_mem)
  have hs := hinv.steps_le; dsimp only at hs ⊢; rw [List.length_nil, Nat.sub_zero] at hs
  change st.steps ≤ 2 * (∑ w ∈ Swo, (A.adj w).length + (A.adj u).length) + _ at hs
  change st.steps ≤ 2 * (∑ w ∈ Sw, (A.adj w).length + 0) + _
  rw [hsum] at hs; simpa only [add_zero] using hs

private lemma domGrowInv_scanStep_stepsOnly {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} {inDk : Fin n → Bool} {q : List (Fin n)}
    {u v : Fin n} {rem : List (Fin n)} {st : DomGrowResult n}
    (hinv : DomGrowInv A G inDk q (some (u, v :: rem)) st) (hv_vis : IsVisited inDk st v)
    (hv_cap : inDk v = false → st.foot v ≠ st.foot u → st.parent v ≠ some u →
      (inDk u = false → ∀ u₁ u₀, st.foot u = some (u₁, u₀) → (st.parentEdgeColour u₁).isSome) ∧
      (∀ v₁ v₀, st.foot v = some (v₁, v₀) → (st.parentEdgeColour v₁).isSome)) :
    DomGrowInv A G inDk q (some (u, rem)) { st with steps := st.steps + 1 } := by
  have hsuf : rem <:+ A.adj u := (List.suffix_cons v rem).trans hinv.active_spec.2.2.1
  have hlen_lt : rem.length + 1 ≤ (A.adj u).length := by
    have := hinv.active_spec.2.2.1.length_le; simp only [List.length_cons] at this; exact this
  refine {
    nodup := hinv.nodup, queue_visited := hinv.queue_visited,
    active_spec := ⟨hinv.active_spec.1, hinv.active_spec.2.1, hsuf, hinv.active_spec.2.2.2⟩,
    sorted := hinv.sorted, diam_le_one := hinv.diam_le_one, dk_unflagged := hinv.dk_unflagged,
    foot_iff_parent := hinv.foot_iff_parent, foot_not_dk := hinv.foot_not_dk,
    parent_spec := hinv.parent_spec,
    parent_processed := fun x px hpx ↦
      ⟨(hinv.parent_processed x px hpx).1,
       fun heq hxrem ↦ (hinv.parent_processed x px hpx).2 heq (List.mem_cons_of_mem v hxrem)⟩,
    depth_eq_edist := hinv.depth_eq_edist,
    expanded_closed := fun w z h ↦ by
      rcases h with ⟨hadj, hw, hwn, hrem⟩
      by_cases hwu : w = u ∧ z = v
      · rcases hwu with ⟨rfl, rfl⟩; exact hv_vis
      · exact hinv.expanded_closed w z ⟨hadj, hw, hwn, fun heq hzvr ↦
          (List.mem_cons.mp hzvr).elim (fun hzv ↦ hwu ⟨heq, hzv⟩) (hrem heq)⟩,
    pec_not_dk := hinv.pec_not_dk, pec_anc_closed := hinv.pec_anc_closed,
    processed_meeting_pec := fun w z h hz_dk hne_f hpar_ne ↦ by
      rcases h with ⟨hadj, hw, hwn, hrem⟩
      by_cases hwu : w = u ∧ z = v
      · rcases hwu with ⟨rfl, rfl⟩; exact hv_cap hz_dk hne_f hpar_ne
      · exact hinv.processed_meeting_pec w z ⟨hadj, hw, hwn, fun heq hzvr ↦
          (List.mem_cons.mp hzvr).elim (fun hzv ↦ hwu ⟨heq, hzv⟩) (hrem heq)⟩
          hz_dk hne_f hpar_ne,
    steps_le := by
      have hle := hinv.steps_le; dsimp only [stepFilter] at hle ⊢
      simp only [List.length_cons] at hle; omega }

private lemma domGrowInv_scanStep_visit {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {inDk : Fin n → Bool} {q : List (Fin n)}
    {u v : Fin n} {rem : List (Fin n)} {st : DomGrowResult n}
    (hinv : DomGrowInv A G inDk q (some (u, v :: rem)) st)
    (hv_dk : inDk v = false) (hv_foot : st.foot v = none) :
    let f := match st.foot u with | none => (v, u) | some p => p
    let st' := { st with
      foot := Function.update st.foot v (some f), parent := Function.update st.parent v (some u),
      depth := Function.update st.depth v (st.depth u + 1), steps := st.steps + 1 }
    DomGrowInv A G inDk (q ++ [v]) (some (u, rem)) st' := by
  intro f st'
  have huv : G.Adj u v := (hA.mem_adj_iff u v).mp (hinv.active_spec.2.2.1.subset (by simp))
  have hne_uv : v ≠ u := huv.ne.symm
  have hv_not_vis : ¬ IsVisited inDk st v := by rintro (h | h) <;> simp [hv_dk, hv_foot] at h
  have hv_not_q : v ∉ q := fun hq ↦ hv_not_vis (hinv.queue_visited v hq)
  have hvis_iff : ∀ x, IsVisited inDk st' x ↔ IsVisited inDk st x ∨ x = v := fun x ↦ by
    by_cases hxv : x = v <;> simp [IsVisited, st', hxv]
  have hv_not_rem : v ∉ rem :=
    (List.nodup_cons.mp (hinv.active_spec.2.2.1.sublist.nodup (hA.nodup u))).1
  have hpedge_sub : ∀ w z, IsProcessedEdge G inDk (q ++ [v]) (some (u, rem)) st' w z →
      (w = u ∧ z = v) ∨ IsProcessedEdge G inDk q (some (u, v :: rem)) st w z := by
    intro w z ⟨hadj, hw, hwn, hrem⟩
    rw [List.mem_append, List.mem_singleton, not_or] at hwn
    have hw_old : IsVisited inDk st w := ((hvis_iff w).mp hw).resolve_right hwn.2
    by_cases hwu : w = u ∧ z = v
    · exact .inl hwu
    · exact .inr ⟨hadj, hw_old, hwn.1, fun heq hzvr ↦
        (List.mem_cons.mp hzvr).elim (fun hzv ↦ hwu ⟨heq, hzv⟩) (hrem heq)⟩
  have hed_v : G.edistToSet v {z | inDk z = true} = ((st.depth u + 1 : ℕ) : ℕ∞) := by
    have htri := edistToSet_le_add_one_of_adj (S := {z | inDk z = true}) huv
    rw [hinv.depth_eq_edist u hinv.active_spec.1] at htri
    have hge : ((st.depth u + 1 : ℕ) : ℕ∞) ≤ G.edistToSet v {z | inDk z = true} := by
      by_contra! hlt; obtain ⟨m, hm, hm_eq⟩ := edistToSet_eq_nat_of_le (le_of_lt hlt)
      have hm_lt : m ≤ st.depth u := by
        rw [hm_eq] at hlt; exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hlt)
      exact hv_not_vis (visited_of_edist_le_active hinv m hm_lt v hm_eq).1
    exact le_antisymm (by exact_mod_cast htri) hge
  refine {
    nodup := List.nodup_append.mpr ⟨hinv.nodup, List.nodup_singleton v, fun a ha b hb heq ↦ by
      simp only [List.mem_singleton] at hb; subst hb; exact hv_not_q (heq ▸ ha)⟩
    queue_visited := fun x hx ↦ by
      rw [List.mem_append, List.mem_singleton] at hx
      exact (hvis_iff x).mpr (hx.elim (fun h ↦ .inl (hinv.queue_visited x h)) (fun h ↦ .inr h))
    active_spec := ?_, sorted := ?_, diam_le_one := ?_,
    dk_unflagged := fun x hx ↦ by
      have hne : x ≠ v := fun heq ↦ by rw [← heq, hx] at hv_dk; simp at hv_dk
      simpa [st', hne] using hinv.dk_unflagged x hx
    foot_iff_parent := fun x ↦ by
      by_cases hxv : x = v
      · subst x; simp [st']
      · simpa [st', hxv] using hinv.foot_iff_parent x
    foot_not_dk := fun x hx ↦ by
      by_cases hxv : x = v
      · subst x; exact hv_dk
      · simp only [st', Function.update_of_ne hxv] at hx; exact hinv.foot_not_dk x hx
    parent_spec := fun x px hpx ↦ by
      by_cases hxv : x = v
      · subst x; simp only [st', Function.update_self, Option.some.injEq] at hpx; subst px
        refine ⟨huv, (hvis_iff u).mpr (.inl hinv.active_spec.1), by simp [st', hne_uv.symm], ?_⟩
        simp only [st', Function.update_self, Function.update_of_ne hne_uv.symm, f]
        cases st.foot u <;> rfl
      · simp only [st', Function.update_of_ne hxv] at hpx
        have hps := hinv.parent_spec x px hpx
        have hne_pxv : px ≠ v := fun heq ↦ hv_not_vis (heq ▸ hps.2.1)
        refine ⟨hps.1, (hvis_iff px).mpr (.inl hps.2.1),
          by simp [st', hxv, hne_pxv, hps.2.2.1], by simp [st', hxv, hne_pxv, hps.2.2.2]⟩
    parent_processed := fun x px hpx ↦ by
      by_cases hxv : x = v
      · subst x; simp only [st', Function.update_self, Option.some.injEq] at hpx; subst px
        exact ⟨by simp [hinv.active_spec.2.1, hne_uv.symm], fun _ ↦ hv_not_rem⟩
      · simp only [st', Function.update_of_ne hxv] at hpx
        have hpp := hinv.parent_processed x px hpx
        have hne_pxv : px ≠ v := fun heq ↦ hv_not_vis (heq ▸ (hinv.parent_spec x px hpx).2.1)
        exact ⟨by simp [hpp.1, hne_pxv], fun heq hxrem ↦
          hpp.2 heq (List.mem_cons_of_mem v hxrem)⟩
    depth_eq_edist := fun x hx ↦ by
      by_cases hxv : x = v
      · subst x; simpa [st'] using hed_v
      · simpa [st', hxv] using hinv.depth_eq_edist x (((hvis_iff x).mp hx).resolve_right hxv)
    expanded_closed := fun w z h ↦ (hpedge_sub w z h).elim
      (fun ⟨_, hzv⟩ ↦ (hvis_iff z).mpr (.inr hzv))
      (fun h' ↦ (hvis_iff z).mpr (.inl (hinv.expanded_closed w z h')))
    pec_not_dk := fun x hx ↦ by
      have h := hinv.pec_not_dk x hx
      by_cases hxv : x = v
      · subst x; rw [hv_foot] at h; simp at h
      · simpa [st', hxv] using h
    pec_anc_closed := fun x px hpx hx hpx_dk ↦ by
      have hne : x ≠ v := fun heq ↦ by
        have := (hinv.pec_not_dk x hx).2; rw [heq, hv_foot] at this; simp at this
      simp only [st', Function.update_of_ne hne] at hpx
      exact hinv.pec_anc_closed x px hpx hx hpx_dk
    processed_meeting_pec := fun w z h hz_dk hne_f hpar_ne ↦ by
      rcases hpedge_sub w z h with ⟨rfl, rfl⟩ | h'
      · exfalso; apply hpar_ne; simp [st']
      · have hne_wv : w ≠ v := fun heq ↦ hv_not_vis (heq ▸ h'.2.1)
        have hne_zv : z ≠ v := fun heq ↦ hv_not_vis (heq ▸ hinv.expanded_closed w z h')
        simpa [st', hne_wv, hne_zv] using hinv.processed_meeting_pec w z h' hz_dk
          (by simpa [st', hne_wv, hne_zv] using hne_f) (by simpa [st', hne_zv] using hpar_ne)
    steps_le := ?_ }
  · refine ⟨(hvis_iff u).mpr (.inl hinv.active_spec.1), by simp [hinv.active_spec.2.1, hne_uv.symm],
      (List.suffix_cons v rem).trans hinv.active_spec.2.2.1, fun x hx ↦ ?_⟩
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · simpa [st', hne_uv.symm, show x ≠ v from fun h ↦ hv_not_q (h ▸ hx)] using
        hinv.active_spec.2.2.2 x hx
    · simp [st', hne_uv.symm]
  · rw [List.pairwise_append]
    refine ⟨hinv.sorted.imp_of_mem fun {a b} ha hb hab ↦ ?_, List.pairwise_singleton _ _,
      fun a ha b hb ↦ ?_⟩
    · have ha' : a ≠ v := fun h ↦ hv_not_q (h ▸ ha)
      have hb' : b ≠ v := fun h ↦ hv_not_q (h ▸ hb)
      simpa [st', ha', hb'] using hab
    · simp only [List.mem_singleton] at hb; subst b
      simpa [st', show a ≠ v from fun h ↦ hv_not_q (h ▸ ha), hne_uv.symm] using
        (hinv.active_spec.2.2.2 a ha).2
  · intro a ha b hb; rw [List.mem_append, List.mem_singleton] at ha hb
    rcases ha with ha | hav <;> rcases hb with hb | hbv
    · simpa [st', show a ≠ v from fun h ↦ hv_not_q (h ▸ ha),
        show b ≠ v from fun h ↦ hv_not_q (h ▸ hb)] using hinv.diam_le_one a ha b hb
    · have ha' : a ≠ v := fun h ↦ hv_not_q (h ▸ ha)
      simpa [st', hbv, ha', hne_uv.symm] using (hinv.active_spec.2.2.2 a ha).1
    · have hb' : b ≠ v := fun h ↦ hv_not_q (h ▸ hb)
      have := (hinv.active_spec.2.2.2 b hb).2
      simpa [st', hav, hne_uv.symm, hb'] using by omega
    · simp [hav, hbv]
  · have hfilt : stepFilter inDk (q ++ [v]) (some (u, rem)) st' =
        stepFilter inDk q (some (u, v :: rem)) st := by
      ext w; simp only [stepFilter, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, List.mem_append, List.mem_singleton, not_or]
      by_cases hwv : w = v
      · subst w; simp [hv_dk, hv_foot, hv_not_q]
      · simp [st', hwv]
    have hlen_lt : rem.length + 1 ≤ (A.adj u).length := by
      have := hinv.active_spec.2.2.1.length_le; simp only [List.length_cons] at this; exact this
    have hle := hinv.steps_le; dsimp only at hle ⊢
    simp only [List.length_cons] at hle; rw [hfilt]; dsimp only [st']; omega

private lemma domGrowInv_scanStep_meet {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    {inDk : Fin n → Bool} {q : List (Fin n)} {u v : Fin n} {rem : List (Fin n)}
    {st : DomGrowResult n} (hinv : DomGrowInv A G inDk q (some (u, v :: rem)) st)
    (hv_dk : inDk v = false) (v₁ v₀ : Fin n) (hv_foot : st.foot v = some (v₁, v₀))
    (hne_foot : st.foot v ≠ st.foot u)
    (hc : ((match st.foot u with | none => none | some (u₁, _) => st.parentEdgeColour u₁).isNone ||
      (st.parentEdgeColour v₁).isNone) = true) :
    DomGrowInv A G inDk q (some (u, rem)) (algDomGrowStep inDk u v q st).2 := by
  set cU := match st.foot u with | none => none | some (u₁, _) => st.parentEdgeColour u₁
  set cV := st.parentEdgeColour v₁
  have hstep : algDomGrowStep inDk u v q st = (q, algDomGrowMeetStep u v cU cV st) := by
    simp only [algDomGrowStep, hv_dk, Bool.false_eq_true, ↓reduceIte, hv_foot]
    split_ifs with h1
    · exact absurd (hv_foot.trans h1) hne_foot
    · rfl
  rw [hstep]; dsimp only
  set p := st.depth u + 1 + st.depth v
  set fwd := (cU == some (Sum.inl 0)) || (cV == some (Sum.inr 0)) || (cU.isNone && cV.isNone)
  set targetCol := earTargetCol p fwd
  set r1 := colorAncestors targetCol st.parent st.depth true p
    (st.depth u) u st.parentEdgeColour st.earCol st.dNext (st.steps + 1)
  set r3 := colorAncestors targetCol st.parent st.depth false p
    (st.depth v) v r1.1 (setEdgeCol r1.2.1 u v (targetCol (st.depth u)))
    (insert u (insert v r1.2.2.1)) (r1.2.2.2 + 1)
  have hpar_spec : ∀ w pw, st.parent w = some pw →
      (inDk pw = true ∨ (st.foot pw).isSome) ∧ st.depth w = st.depth pw + 1 ∧
      st.foot w = match st.foot pw with | none => some (w, pw) | some f => some f :=
    fun w pw hpw ↦ ⟨(hinv.parent_spec w pw hpw).2.1, (hinv.parent_spec w pw hpw).2.2.1,
      (hinv.parent_spec w pw hpw).2.2.2⟩
  have hr1 := colorAncestors_pec_steps targetCol inDk st.parent st.foot st.depth
    hinv.dk_unflagged hinv.foot_not_dk hinv.foot_iff_parent hpar_spec
    (st.depth u) u rfl st.parentEdgeColour st.earCol st.dNext (st.steps + 1)
    true p hinv.pec_not_dk (fun w pw hpw hw hpw_dk ↦ .inl (hinv.pec_anc_closed w pw hpw hw hpw_dk))
  have hr3 := colorAncestors_pec_steps targetCol inDk st.parent st.foot st.depth
    hinv.dk_unflagged hinv.foot_not_dk hinv.foot_iff_parent hpar_spec
    (st.depth v) v rfl r1.1 (setEdgeCol r1.2.1 u v (targetCol (st.depth u)))
    (insert u (insert v r1.2.2.1)) (r1.2.2.2 + 1) false p hr1.2.1
    (fun w pw hpw hw hpw_dk ↦ .inl (hr1.2.2.1 w pw hpw hw hpw_dk))
  have hsuf : rem <:+ A.adj u := (List.suffix_cons v rem).trans hinv.active_spec.2.2.1
  have hlen_lt : rem.length + 1 ≤ (A.adj u).length := by
    have := hinv.active_spec.2.2.1.length_le; simp only [List.length_cons] at this; exact this
  refine {
    nodup := hinv.nodup, queue_visited := hinv.queue_visited,
    active_spec := ⟨hinv.active_spec.1, hinv.active_spec.2.1, hsuf, hinv.active_spec.2.2.2⟩,
    sorted := hinv.sorted, diam_le_one := hinv.diam_le_one, dk_unflagged := hinv.dk_unflagged,
    foot_iff_parent := hinv.foot_iff_parent, foot_not_dk := hinv.foot_not_dk,
    parent_spec := hinv.parent_spec,
    parent_processed := fun x px hpx ↦
      ⟨(hinv.parent_processed x px hpx).1,
       fun heq hxrem ↦ (hinv.parent_processed x px hpx).2 heq (List.mem_cons_of_mem v hxrem)⟩,
    depth_eq_edist := hinv.depth_eq_edist,
    expanded_closed := fun w z h ↦ by
      rcases h with ⟨hadj, hw, hwn, hrem⟩
      by_cases hwu : w = u ∧ z = v
      · rcases hwu with ⟨rfl, rfl⟩; exact .inr (by simp [algDomGrowMeetStep, hv_foot])
      · exact hinv.expanded_closed w z ⟨hadj, hw, hwn, fun heq hzvr ↦
          (List.mem_cons.mp hzvr).elim (fun hzv ↦ hwu ⟨heq, hzv⟩) (hrem heq)⟩,
    pec_not_dk := hr3.2.1, pec_anc_closed := hr3.2.2.1,
    processed_meeting_pec := fun w z h hz_dk hne_f hpar_ne ↦ by
      rcases h with ⟨hadj, hw, hwn, hrem⟩
      by_cases hwu : w = u ∧ z = v
      · rcases hwu with ⟨rfl, rfl⟩
        refine ⟨fun _ u₁ u₀ hu_foot ↦ ?_, fun v₁' v₀' hv_foot' ↦ ?_⟩
        · have h1 := hr1.2.2.2.1 u₁ u₀ hu_foot
          change (r3.1 u₁).isSome = true; rw [hr3.1 u₁ h1]; exact h1
        · simp only [algDomGrowMeetStep] at hv_foot'; rw [hv_foot, Option.some.injEq] at hv_foot'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv_foot'
          exact hr3.2.2.2.1 v₁ v₀ hv_foot
      · have hcap := hinv.processed_meeting_pec w z ⟨hadj, hw, hwn, fun heq hzvr ↦
          (List.mem_cons.mp hzvr).elim (fun hzv ↦ hwu ⟨heq, hzv⟩) (hrem heq)⟩
          hz_dk hne_f hpar_ne
        refine ⟨fun hw_dk u₁ u₀ hu_foot ↦ ?_, fun v₁' v₀' hv_foot' ↦ ?_⟩
        · have h0 := hcap.1 hw_dk u₁ u₀ hu_foot
          have h1 : (r1.1 u₁).isSome := by rw [hr1.1 u₁ h0]; exact h0
          change (r3.1 u₁).isSome = true; rw [hr3.1 u₁ h1]; exact h1
        · have h0 := hcap.2 v₁' v₀' hv_foot'
          have h1 : (r1.1 v₁').isSome := by rw [hr1.1 v₁' h0]; exact h0
          change (r3.1 v₁').isSome = true; rw [hr3.1 v₁' h1]; exact h1,
    steps_le := ?_ }
  have hsum_card : ∀ f₁ : Fin n → Option (ℕ ⊕ ℕ),
      (Finset.univ.filter fun w ↦ f₁ w = none).card +
        (Finset.univ.filter fun w ↦ (f₁ w).isSome).card = n := fun f₁ ↦ by
    have hdisj : Disjoint (Finset.univ.filter fun w ↦ f₁ w = none)
        (Finset.univ.filter fun w ↦ (f₁ w).isSome) :=
      Finset.disjoint_filter.mpr fun w _ h1 h2 ↦ by simp [h1] at h2
    have hunion : (Finset.univ.filter fun w ↦ f₁ w = none) ∪
        (Finset.univ.filter fun w ↦ (f₁ w).isSome) = Finset.univ := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases h : f₁ w <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hc0 := hsum_card st.parentEdgeColour
  have hc3 := hsum_card r3.1
  have heq1 : r1.2.2.2 + (Finset.univ.filter fun w ↦ r1.1 w = none).card =
      st.steps + 1 + (Finset.univ.filter fun w ↦ st.parentEdgeColour w = none).card :=
    hr1.2.2.2.2
  have heq3 : r3.2.2.2 + (Finset.univ.filter fun w ↦ r3.1 w = none).card =
      r1.2.2.2 + 1 + (Finset.univ.filter fun w ↦ r1.1 w = none).card :=
    hr3.2.2.2.2
  have hle := hinv.steps_le
  dsimp only [stepFilter] at hle
  change r3.2.2.2 ≤ 2 * (∑ w ∈ stepFilter inDk q (some (u, rem)) st, (A.adj w).length +
    ((A.adj u).length - rem.length)) + (Finset.univ.filter fun x ↦ (r3.1 x).isSome).card
  dsimp only [stepFilter]; simp only [List.length_cons] at hle; omega

private lemma domGrowInv_scanStep {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {inDk : Fin n → Bool} {q : List (Fin n)}
    {u v : Fin n} {rem : List (Fin n)} {st : DomGrowResult n}
    (hinv : DomGrowInv A G inDk q (some (u, v :: rem)) st) :
    let res := algDomGrowStep inDk u v q st
    DomGrowInv A G inDk res.1 (some (u, rem)) res.2 := by
  dsimp only
  cases hv_dk : inDk v with
  | true =>
    simpa [algDomGrowStep, hv_dk] using
      domGrowInv_scanStep_stepsOnly hinv (.inl hv_dk) (fun h ↦ by simp [hv_dk] at h)
  | false =>
    cases hv_foot : st.foot v with
    | none =>
      simpa [algDomGrowStep, hv_dk, hv_foot] using domGrowInv_scanStep_visit hA hinv hv_dk hv_foot
    | some vf =>
      rcases vf with ⟨v₁, v₀⟩
      by_cases hfeq : st.foot v = st.foot u
      · have hstep : algDomGrowStep inDk u v q st = (q, { st with steps := st.steps + 1 }) := by
          simp only [algDomGrowStep, hv_dk, Bool.false_eq_true, ↓reduceIte, hv_foot]
          exact ite_eq_left_iff.mpr (fun h ↦ absurd (hv_foot.symm.trans hfeq) h)
        rw [hstep]
        exact domGrowInv_scanStep_stepsOnly hinv (.inr (by simp [hv_foot]))
          (fun _ hne ↦ absurd hfeq hne)
      · have hfeq' : some (v₁, v₀) ≠ st.foot u := hv_foot ▸ hfeq
        cases hc : (match st.foot u with
          | none => none | some (u₁, _) => st.parentEdgeColour u₁).isNone ||
            (st.parentEdgeColour v₁).isNone with
        | true =>
          have hq : (algDomGrowStep inDk u v q st).1 = q := by
            simp only [algDomGrowStep, hv_dk, Bool.false_eq_true, ↓reduceIte, hv_foot]
            split_ifs <;> rfl
          rw [hq]; exact domGrowInv_scanStep_meet hinv hv_dk v₁ v₀ hv_foot hfeq hc
        | false =>
          have hstep : algDomGrowStep inDk u v q st = (q, { st with steps := st.steps + 1 }) := by
            simp only [algDomGrowStep, hv_dk, Bool.false_eq_true, ↓reduceIte, hv_foot, hfeq']
            split_ifs with h1 <;> simp_all
          rw [hstep]
          refine domGrowInv_scanStep_stepsOnly hinv (.inr (by simp [hv_foot]))
            (fun _ _ _ ↦ ⟨fun _ u₁ u₀ hu_foot ↦ ?_, fun v₁' v₀' hv_foot' ↦ ?_⟩)
          · simp only [hu_foot, Bool.or_eq_false_iff, Option.isNone_eq_false_iff] at hc; exact hc.1
          · rw [hv_foot, Option.some.injEq] at hv_foot'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv_foot'
            simp only [Bool.or_eq_false_iff, Option.isNone_eq_false_iff] at hc; exact hc.2

private lemma domGrowInv_trace {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    {q : List (Fin n)} {active : Option (Fin n × List (Fin n))} {st : DomGrowResult n}
    (htrace : AlgDomGrowTrace A initQ inDk q active st) :
    DomGrowInv A G inDk q active st := by
  induction htrace with
  | init => exact domGrowInv_init hnd hmem
  | pop _ ih => exact domGrowInv_pop hA ih
  | scanStep _ ih => exact domGrowInv_scanStep hA ih
  | finishScan _ ih => exact domGrowInv_finishScan ih

private lemma algDomGrowScan_trace {n : ℕ} (A : AdjListGraph n) (initQ : List (Fin n))
    (inDk : Fin n → Bool) (u : Fin n) (rem q : List (Fin n)) (st : DomGrowResult n)
    (htrace : AlgDomGrowTrace A initQ inDk q (some (u, rem)) st) :
    let res := algDomGrowScan inDk u rem q st
    AlgDomGrowTrace A initQ inDk res.1 none res.2 := by
  induction rem generalizing q st with
  | nil => exact AlgDomGrowTrace.finishScan htrace
  | cons _ _ ih => exact ih _ _ (AlgDomGrowTrace.scanStep htrace)

private lemma algDomGrowLoop_spec_aux {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool} :
    ∀ (fuel : ℕ) (q : List (Fin n)) (st : DomGrowResult n),
      DomGrowInv A G inDk q none st →
      q.length + (Finset.univ.filter fun w ↦ !inDk w && (st.foot w).isNone).card ≤ fuel →
      AlgDomGrowTrace A initQ inDk q none st →
      AlgDomGrowTrace A initQ inDk [] none (algDomGrowLoop A inDk fuel q st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro q st _ hfuel ht
    obtain rfl : q = [] := List.eq_nil_of_length_eq_zero (by omega); exact ht
  | succ fuel ih =>
    intro q st hinv hfuel ht
    cases q with
    | nil => exact ht
    | cons u rest =>
      rw [algDomGrowLoop_cons]
      have ht_pop := AlgDomGrowTrace.pop ht
      have hinv_pop := domGrowInv_pop hA hinv
      have ht_scan := algDomGrowScan_trace A initQ inDk u (A.adj u) rest st ht_pop
      have hinv_scan : ∀ (rem q' : List (Fin n)) (st' : DomGrowResult n),
          DomGrowInv A G inDk q' (some (u, rem)) st' →
          q'.length + (Finset.univ.filter fun w ↦ !inDk w && (st'.foot w).isNone).card ≤
            rest.length + (Finset.univ.filter fun w ↦ !inDk w && (st.foot w).isNone).card →
          let res := algDomGrowScan inDk u rem q' st'
          DomGrowInv A G inDk res.1 none res.2 ∧
            res.1.length + (Finset.univ.filter fun w ↦ !inDk w && (res.2.foot w).isNone).card ≤
              rest.length + (Finset.univ.filter fun w ↦ !inDk w && (st.foot w).isNone).card := by
        intro rem
        induction rem with
        | nil => exact fun _ _ hinv' hpot' ↦ ⟨domGrowInv_finishScan hinv', hpot'⟩
        | cons v rem ih_rem =>
          intro q' st' hinv' hpot'
          have hinv_step := domGrowInv_scanStep hA hinv'
          have hpot_step : (algDomGrowStep inDk u v q' st').1.length +
              (Finset.univ.filter fun w ↦
                !inDk w && ((algDomGrowStep inDk u v q' st').2.foot w).isNone).card ≤
              q'.length + (Finset.univ.filter fun w ↦ !inDk w && (st'.foot w).isNone).card := by
            cases hv_dk : inDk v with
            | true => simp [algDomGrowStep, hv_dk]
            | false =>
              cases hv_foot : st'.foot v with
              | some vf =>
                simp only [algDomGrowStep, hv_dk, Bool.false_eq_true, ↓reduceIte, hv_foot]
                split_ifs <;> simp [algDomGrowMeetStep]
              | none =>
                simp only [algDomGrowStep, hv_dk, Bool.false_eq_true, ↓reduceIte, hv_foot]
                have hfilt : (Finset.univ.filter fun w ↦ !inDk w && (Function.update st'.foot v
                    (some (match st'.foot u with | none => (v, u) | some p => p)) w).isNone) =
                    (Finset.univ.filter fun w ↦ !inDk w && (st'.foot w).isNone).erase v := by
                  ext w; by_cases hwv : w = v <;> simp [hwv]
                rw [hfilt, Finset.card_erase_of_mem (by simp [hv_dk, hv_foot])]
                have hpos : 0 < (Finset.univ.filter fun w ↦ !inDk w && (st'.foot w).isNone).card :=
                  Finset.card_pos.mpr ⟨v, by simp [hv_dk, hv_foot]⟩
                simp only [List.length_append, List.length_singleton]; omega
          exact ih_rem _ _ hinv_step (hpot_step.trans hpot')
      obtain ⟨hinv_done, _⟩ := hinv_scan (A.adj u) rest st hinv_pop le_rfl
      rw [List.length_cons] at hfuel
      exact ih _ _ hinv_done (by omega) ht_scan

private lemma walk_concat_getVert_le {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (h : G.Adj v w) {i : ℕ} (hi : i ≤ p.length) :
    (p.concat h).getVert i = p.getVert i := by
  rw [Walk.concat_eq_append, Walk.getVert_append]
  rcases Nat.lt_or_eq_of_le hi with hlt | rfl
  · rw [ite_eq_left_iff.mpr (by omega)]
  · rw [ite_eq_right_iff.mpr (by omega), Nat.sub_self, Walk.getVert_zero, Walk.getVert_length]

private lemma foot_spec_and_walk_aux {n : ℕ} {G : SimpleGraph (Fin n)} (inDk : Fin n → Bool)
    (parent : Fin n → Option (Fin n)) (foot : Fin n → Option (Fin n × Fin n))
    (depth : Fin n → ℕ)
    (hdk : ∀ w, inDk w = true → foot w = none ∧ parent w = none ∧ depth w = 0)
    (hfoot_par : ∀ w, (foot w).isSome ↔ (parent w).isSome)
    (hfoot_dk : ∀ w, (foot w).isSome → inDk w = false)
    (hpar : ∀ w pw, parent w = some pw → G.Adj pw w ∧ (inDk pw = true ∨ (foot pw).isSome) ∧
      depth w = depth pw + 1 ∧
      foot w = match foot pw with | none => some (w, pw) | some f => some f) :
    ∀ (d : ℕ) (x x₁ x₀ : Fin n), depth x = d → foot x = some (x₁, x₀) →
      inDk x = false ∧ inDk x₀ = true ∧ inDk x₁ = false ∧ G.Adj x₀ x₁ ∧
      parent x₁ = some x₀ ∧ depth x₁ = 1 ∧ foot x₁ = some (x₁, x₀) ∧
      1 ≤ depth x ∧ (depth x = 1 → x = x₁) ∧
      ∃ w : G.Walk x₀ x, w.length = depth x ∧ w.IsPath ∧
        (∀ i < w.length, parent (w.getVert (i + 1)) = some (w.getVert i) ∧
          depth (w.getVert (i + 1)) = i + 1 ∧ foot (w.getVert (i + 1)) = some (x₁, x₀)) := by
  intro d
  induction d with
  | zero =>
    intro x x₁ x₀ hdx hfx
    obtain ⟨px, hpx⟩ := Option.isSome_iff_exists.mp ((hfoot_par x).mp (by simp [hfx]))
    have := (hpar x px hpx).2.2.1; omega
  | succ d ih =>
    intro x x₁ x₀ hdx hfx
    obtain ⟨px, hpx⟩ := Option.isSome_iff_exists.mp ((hfoot_par x).mp (by simp [hfx]))
    obtain ⟨hadj, hpx_vis, hd_eq, hf_eq⟩ := hpar x px hpx
    have hx_dk : inDk x = false := hfoot_dk x (by simp [hfx])
    cases hfpx : foot px with
    | none =>
      rw [hfpx] at hf_eq; rw [hfx] at hf_eq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf_eq.symm)
      have hpx_dk : inDk px = true := hpx_vis.resolve_right (by simp [hfpx])
      have hd_px : depth px = 0 := (hdk px hpx_dk).2.2
      refine ⟨hx_dk, hpx_dk, hx_dk, hadj, hpx, by omega, hfx, by omega, fun _ ↦ rfl,
        hadj.toWalk, by simp [hd_eq, hd_px],
        (Walk.IsPath.cons Walk.IsPath.nil (fun h ↦ hadj.ne (List.mem_singleton.mp h))),
        fun i hi ↦ ?_⟩
      obtain rfl : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
      simpa using ⟨hpx, by omega, hfx⟩
    | some f =>
      rw [hfpx] at hf_eq; rw [hfx] at hf_eq
      obtain rfl : f = (x₁, x₀) := Option.some.inj hf_eq.symm
      obtain ⟨_, hx0_dk, hx1_dk, hadj01, hpx1, hdx1, hfx1, _, _, w₀, hw0_len,
          hw0_path, hw0_step⟩ := ih px x₁ x₀ (by omega) hfpx
      have hx_not : x ∉ w₀.support := by
        intro hx_mem; obtain ⟨j, hj_eq, _⟩ := w₀.mem_support_iff_exists_getVert.mp hx_mem
        cases j with
        | zero => rw [Walk.getVert_zero] at hj_eq; rw [← hj_eq, hx0_dk] at hx_dk; simp at hx_dk
        | succ m => have hdm := (hw0_step m (by omega)).2.1; rw [hj_eq] at hdm; omega
      refine ⟨hx_dk, hx0_dk, hx1_dk, hadj01, hpx1, hdx1, hfx1, by omega, fun h1 ↦ by omega,
        w₀.concat hadj, by rw [Walk.length_concat, hw0_len, hd_eq],
        hw0_path.concat hx_not hadj, fun i hi ↦ ?_⟩
      rw [Walk.length_concat] at hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
      · rw [walk_concat_getVert_le w₀ hadj hilt, walk_concat_getVert_le w₀ hadj hilt.le]
        exact hw0_step i hilt
      · have hlast : (w₀.concat hadj).getVert (w₀.length + 1) = x := by
          rw [← Walk.length_concat w₀ hadj, Walk.getVert_length]
        rw [hlast, walk_concat_getVert_le w₀ hadj le_rfl, Walk.getVert_length]
        exact ⟨hpx, by omega, hfx⟩

end Preservation

/-! ### 4. Public Trace, BFS Forest, Depth Window, and Complexity Theorems -/

section PublicTheorems

/-- Operational execution of `algDomGrowList` on a duplicate-free initial queue `initQ`
enumerating `inDk` reaches a terminal empty-queue trace state. -/
theorem algDomGrowList_trace {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true) :
    AlgDomGrowTrace A initQ inDk [] none (algDomGrowList A initQ inDk) := by
  rw [algDomGrowList_def]
  refine algDomGrowLoop_spec_aux hA n initQ (algDomGrowInit initQ.toFinset)
    (domGrowInv_init hnd hmem) ?_ AlgDomGrowTrace.init
  have hdisj : Disjoint initQ.toFinset (Finset.univ.filter fun w ↦ !inDk w) :=
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.not_eq_true'] at hw1 hw2
      rw [(hmem w).mp hw1] at hw2; simp at hw2
  have hcard : initQ.toFinset.card + (Finset.univ.filter fun w ↦ !inDk w).card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  simpa [List.toFinset_card_of_nodup hnd, algDomGrowInit] using hcard

/-- Operational execution of `algDomGrow A Dk` reaches a terminal empty-queue trace state. -/
theorem algDomGrow_trace {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (Dk : Finset (Fin n)) :
    AlgDomGrowTrace A ((List.finRange n).filter (fun v ↦ decide (v ∈ Dk)))
      (fun v ↦ decide (v ∈ Dk)) [] none (algDomGrow A Dk) := by
  rw [algDomGrow_def]
  exact algDomGrowList_trace hA ((List.nodup_finRange n).filter _) fun x ↦ by
    simp [List.mem_filter]

/-- Vertices of `Dk` remain unflagged (`foot = none`, `parent = none`, `depth = 0`) at every
trace step of Algorithm 1. -/
theorem AlgDomGrowTrace.dk_sideInfo {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    {q : List (Fin n)} {active : Option (Fin n × List (Fin n))} {st : DomGrowResult n}
    (ht : AlgDomGrowTrace A initQ inDk q active st) {x : Fin n} (hx : inDk x = true) :
    st.foot x = none ∧ st.parent x = none ∧ st.depth x = 0 :=
  (domGrowInv_trace hA hnd hmem ht).dk_unflagged x hx

/-- `foot` and `parent` are defined on the exact same set of vertices along any trace. -/
theorem AlgDomGrowTrace.foot_iff_parent {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    {q : List (Fin n)} {active : Option (Fin n × List (Fin n))} {st : DomGrowResult n}
    (ht : AlgDomGrowTrace A initQ inDk q active st) (x : Fin n) :
    (st.foot x).isSome ↔ (st.parent x).isSome :=
  (domGrowInv_trace hA hnd hmem ht).foot_iff_parent x

/-- Any vertex with `st.foot x ≠ none` lies outside `Dk`. -/
theorem AlgDomGrowTrace.foot_not_mem {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    {q : List (Fin n)} {active : Option (Fin n × List (Fin n))} {st : DomGrowResult n}
    (ht : AlgDomGrowTrace A initQ inDk q active st) {x : Fin n} (hx : (st.foot x).isSome) :
    inDk x = false :=
  (domGrowInv_trace hA hnd hmem ht).foot_not_dk x hx

/-- Parent edge, visitedness, depth increment, and `foot` propagation along any trace. -/
theorem AlgDomGrowTrace.parent_spec {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    {q : List (Fin n)} {active : Option (Fin n × List (Fin n))} {st : DomGrowResult n}
    (ht : AlgDomGrowTrace A initQ inDk q active st) {x px : Fin n}
    (hpx : st.parent x = some px) :
    G.Adj px x ∧ (inDk px = true ∨ (st.foot px).isSome) ∧ st.depth x = st.depth px + 1 ∧
      st.foot x = match st.foot px with | none => some (x, px) | some f => some f :=
  (domGrowInv_trace hA hnd hmem ht).parent_spec x px hpx

/-- Shortest-path distance to `Dk` equals `st.depth x` for every visited vertex along a trace. -/
theorem AlgDomGrowTrace.depth_eq_edist {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    {q : List (Fin n)} {active : Option (Fin n × List (Fin n))} {st : DomGrowResult n}
    (ht : AlgDomGrowTrace A initQ inDk q active st) {x : Fin n}
    (hx : inDk x = true ∨ (st.foot x).isSome) :
    G.edistToSet x {z | inDk z = true} = (st.depth x : ℕ∞) :=
  (domGrowInv_trace hA hnd hmem ht).depth_eq_edist x hx

/-- `parentEdgeColour` is only set on visited vertices outside `Dk`. -/
theorem AlgDomGrowTrace.pec_not_mem {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    {q : List (Fin n)} {active : Option (Fin n × List (Fin n))} {st : DomGrowResult n}
    (ht : AlgDomGrowTrace A initQ inDk q active st) {x : Fin n}
    (hx : (st.parentEdgeColour x).isSome) :
    inDk x = false ∧ (st.foot x).isSome :=
  (domGrowInv_trace hA hnd hmem ht).pec_not_dk x hx

/-- `parentEdgeColour` is upward-closed toward the BFS root along parent pointers outside `Dk`. -/
theorem AlgDomGrowTrace.pec_anc_closed {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    {q : List (Fin n)} {active : Option (Fin n × List (Fin n))} {st : DomGrowResult n}
    (ht : AlgDomGrowTrace A initQ inDk q active st) {x px : Fin n}
    (hpx : st.parent x = some px) (hx : (st.parentEdgeColour x).isSome) (hpx_dk : inDk px = false) :
    (st.parentEdgeColour px).isSome :=
  (domGrowInv_trace hA hnd hmem ht).pec_anc_closed x px hpx hx hpx_dk

/-- Active scan state guarantees adjacency `G.Adj u v`, visitedness of `u`, and
`st.parent v ≠ some u`. -/
theorem AlgDomGrowTrace.active_spec {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    {q : List (Fin n)} {u v : Fin n} {rem : List (Fin n)} {st : DomGrowResult n}
    (ht : AlgDomGrowTrace A initQ inDk q (some (u, v :: rem)) st) :
    G.Adj u v ∧ (inDk u = true ∨ (st.foot u).isSome) ∧ u ∉ q ∧
      v :: rem <:+ A.adj u ∧ st.parent v ≠ some u := by
  have hinv := domGrowInv_trace hA hnd hmem ht
  have hs := hinv.active_spec
  exact ⟨(hA.mem_adj_iff u v).mp (hs.2.2.1.subset (by simp)), hs.1, hs.2.1, hs.2.2.1,
    fun hpv ↦ (hinv.parent_processed v u hpv).2 rfl (by simp)⟩

/-- Exact `foot` specification and parent-chain simple path `w : G.Walk x₀ x` of length
`st.depth x` along any trace of Algorithm 1. -/
theorem AlgDomGrowTrace.foot_spec_and_treeWalk {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    {q : List (Fin n)} {active : Option (Fin n × List (Fin n))} {st : DomGrowResult n}
    (ht : AlgDomGrowTrace A initQ inDk q active st) {x x₁ x₀ : Fin n}
    (hfx : st.foot x = some (x₁, x₀)) :
    inDk x = false ∧ inDk x₀ = true ∧ inDk x₁ = false ∧ G.Adj x₀ x₁ ∧
      st.parent x₁ = some x₀ ∧ st.depth x₁ = 1 ∧ st.foot x₁ = some (x₁, x₀) ∧
      1 ≤ st.depth x ∧ (st.depth x = 1 → x = x₁) ∧
      ∃ w : G.Walk x₀ x, w.length = st.depth x ∧ w.IsPath ∧
        (∀ i < w.length, st.parent (w.getVert (i + 1)) = some (w.getVert i) ∧
          st.depth (w.getVert (i + 1)) = i + 1 ∧ st.foot (w.getVert (i + 1)) = some (x₁, x₀)) :=
  have hinv := domGrowInv_trace hA hnd hmem ht
  foot_spec_and_walk_aux inDk st.parent st.foot st.depth hinv.dk_unflagged hinv.foot_iff_parent
    hinv.foot_not_dk hinv.parent_spec (st.depth x) x x₁ x₀ rfl hfx

/-- FIFO active-meeting depth window: at any active meeting `(u, v)` (`inDk v = false`,
`st.foot v = some (v₁, v₀)`, `st.foot v ≠ st.foot u`, and at least one branch root uncolored),
`st.depth u ≤ st.depth v ≤ st.depth u + 1`. -/
theorem AlgDomGrowTrace.active_meeting_depth_window {n : ℕ} {A : AdjListGraph n}
    {G : SimpleGraph (Fin n)} (hA : A.Represents G) {initQ : List (Fin n)} {inDk : Fin n → Bool}
    (hnd : initQ.Nodup) (hmem : ∀ x, x ∈ initQ ↔ inDk x = true)
    {q : List (Fin n)} {u v : Fin n} {rem : List (Fin n)} {st : DomGrowResult n}
    (ht : AlgDomGrowTrace A initQ inDk q (some (u, v :: rem)) st)
    (hv_dk : inDk v = false) {v₁ v₀ : Fin n} (hv_foot : st.foot v = some (v₁, v₀))
    (hne_foot : st.foot v ≠ st.foot u)
    (hc : ((match st.foot u with | none => none | some (u₁, _) => st.parentEdgeColour u₁).isNone ||
      (st.parentEdgeColour v₁).isNone) = true) :
    st.depth u ≤ st.depth v ∧ st.depth v ≤ st.depth u + 1 :=
  domGrowInv_active_window hA (domGrowInv_trace hA hnd hmem ht) hv_dk v₁ v₀ hv_foot hne_foot hc

/-- From `du ≤ dv ≤ du + 1`, both `du ≤ p / 2` and `dv ≤ p / 2` for `p = du + 1 + dv`. -/
theorem depth_le_half_of_active_window {du dv : ℕ} (hlo : du ≤ dv) (hhi : dv ≤ du + 1) :
    du ≤ (du + 1 + dv) / 2 ∧ dv ≤ (du + 1 + dv) / 2 := by omega

/-- Every neighbor of a visited vertex is visited at termination of Algorithm 1. -/
theorem algDomGrow_visited_of_adj {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (Dk : Finset (Fin n)) {w z : Fin n}
    (hw : w ∈ Dk ∨ ((algDomGrow A Dk).foot w).isSome) (hwz : G.Adj w z) :
    z ∈ Dk ∨ ((algDomGrow A Dk).foot z).isSome := by
  have hinv := domGrowInv_trace hA ((List.nodup_finRange n).filter _)
    (fun x ↦ by simp [List.mem_filter]) (algDomGrow_trace hA Dk)
  simpa [IsVisited] using
    hinv.expanded_closed w z ⟨hwz, by simpa [IsVisited] using hw, by simp, trivial⟩

/-- Every cross-tree edge `(w, z)` with `z ∉ Dk`, `foot z ≠ foot w`, and `parent z ≠ some w`
is captured at termination of Algorithm 1 (both `foot`-roots have `parentEdgeColour ≠ none`). -/
theorem algDomGrow_meeting_captured {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (Dk : Finset (Fin n)) {w z : Fin n}
    (hw : w ∈ Dk ∨ ((algDomGrow A Dk).foot w).isSome) (hwz : G.Adj w z)
    (hz : z ∉ Dk) (hne : (algDomGrow A Dk).foot z ≠ (algDomGrow A Dk).foot w)
    (hpar : (algDomGrow A Dk).parent z ≠ some w) :
    (w ∉ Dk → ∀ u₁ u₀, (algDomGrow A Dk).foot w = some (u₁, u₀) →
      ((algDomGrow A Dk).parentEdgeColour u₁).isSome) ∧
    (∀ v₁ v₀, (algDomGrow A Dk).foot z = some (v₁, v₀) →
      ((algDomGrow A Dk).parentEdgeColour v₁).isSome) := by
  have hinv := domGrowInv_trace hA ((List.nodup_finRange n).filter _)
    (fun x ↦ by simp [List.mem_filter]) (algDomGrow_trace hA Dk)
  have hcap := hinv.processed_meeting_pec w z
    ⟨hwz, by simpa [IsVisited] using hw, by simp, trivial⟩ (by simp [hz]) hne hpar
  exact ⟨fun hw_dk u₁ u₀ ↦ hcap.1 (by simp [hw_dk]) u₁ u₀, hcap.2⟩

/-- Pure multi-source BFS `foot` specification for `algDomGrow A Dk`. -/
theorem algDomGrow_foot_spec {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (Dk : Finset (Fin n)) {x x₁ x₀ : Fin n}
    (hfx : (algDomGrow A Dk).foot x = some (x₁, x₀)) :
    x ∉ Dk ∧ x₀ ∈ Dk ∧ x₁ ∉ Dk ∧ G.Adj x₀ x₁ ∧
      (algDomGrow A Dk).parent x₁ = some x₀ ∧ (algDomGrow A Dk).depth x₁ = 1 ∧
      (algDomGrow A Dk).foot x₁ = some (x₁, x₀) ∧ 1 ≤ (algDomGrow A Dk).depth x ∧
      ((algDomGrow A Dk).depth x = 1 → x = x₁) := by
  have hspec := (algDomGrow_trace hA Dk).foot_spec_and_treeWalk hA
    ((List.nodup_finRange n).filter _) (fun z ↦ by simp [List.mem_filter]) hfx
  exact ⟨by simpa using hspec.1, by simpa using hspec.2.1, by simpa using hspec.2.2.1,
    hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1,
    hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1⟩

/-- Exact shortest-path distance equality `G.edistToSet x Dk = (algDomGrow A Dk).depth x` for
every visited vertex `x`. -/
theorem algDomGrow_depth_eq_edist {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (Dk : Finset (Fin n)) {x : Fin n}
    (hx : x ∈ Dk ∨ ((algDomGrow A Dk).foot x).isSome) :
    G.edistToSet x (Dk : Set (Fin n)) = ((algDomGrow A Dk).depth x : ℕ∞) := by
  simpa using (algDomGrow_trace hA Dk).depth_eq_edist hA ((List.nodup_finRange n).filter _)
    (fun z ↦ by simp [List.mem_filter]) (by simpa using hx)

/-- General linear step-count bound for Algorithm 1: on any `A : AdjListGraph n` representing `G`,
`(algDomGrow A Dk).steps ≤ n + 2 * ∑ v : Fin n, (A.adj v).length`. -/
theorem algDomGrow_steps_le {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hA : A.Represents G) (Dk : Finset (Fin n)) :
    (algDomGrow A Dk).steps ≤ n + 2 * ∑ v : Fin n, (A.adj v).length := by
  have hs := (domGrowInv_trace hA ((List.nodup_finRange n).filter _)
    (fun x ↦ by simp [List.mem_filter]) (algDomGrow_trace hA Dk)).steps_le
  dsimp only at hs
  have hsum : ∑ w ∈ stepFilter (fun v ↦ decide (v ∈ Dk)) [] none (algDomGrow A Dk),
      (A.adj w).length ≤ ∑ v : Fin n, (A.adj v).length :=
    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hcard : (Finset.univ.filter fun x ↦ ((algDomGrow A Dk).parentEdgeColour x).isSome).card ≤
      n := (Finset.card_filter_le _ _).trans (by simp)
  omega

/-- On a connected graph represented by `A`, `(algDomGrow A Dk).steps ≤
3 * ∑ v : Fin n, (A.adj v).length + 1` ($O(m)$ work). -/
theorem algDomGrow_steps_le_of_connected {n : ℕ} {A : AdjListGraph n} {G : SimpleGraph (Fin n)}
    (hG : G.Connected) (hA : A.Represents G) (Dk : Finset (Fin n)) :
    (algDomGrow A Dk).steps ≤ 3 * ∑ v : Fin n, (A.adj v).length + 1 := by
  have hbase := algDomGrow_steps_le hA Dk
  obtain ⟨v₀⟩ := hG.nonempty; have hn_pos : 0 < n := v₀.pos
  by_cases hn1 : n = 1
  · subst hn1; omega
  · have hdeg : ∀ v : Fin n, 1 ≤ (A.adj v).length := fun v ↦ by
      have hex : ∃ w : Fin n, w ≠ v := by
        by_cases hv0 : v = ⟨0, hn_pos⟩
        · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [hv0, Fin.ext_iff] at h⟩
        · exact ⟨⟨0, hn_pos⟩, Ne.symm hv0⟩
      obtain ⟨w, hne_w⟩ := hex; obtain ⟨p⟩ := hG v w
      exact List.length_pos_iff.mpr (List.ne_nil_of_mem
        ((hA.mem_adj_iff v p.snd).mpr (p.adj_snd (p.not_nil_of_ne hne_w.symm))))
    have hsum_ge : n ≤ ∑ v : Fin n, (A.adj v).length :=
      calc n = ∑ _v : Fin n, 1 := by simp
        _ ≤ ∑ v : Fin n, (A.adj v).length := Finset.sum_le_sum fun v _ ↦ hdeg v
    omega

end PublicTheorems

end Papers.arxiv_1011_0620
