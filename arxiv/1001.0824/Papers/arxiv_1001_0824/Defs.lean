module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelesh Khanna Surender Baswana,
   "Approximate Shortest Paths Avoiding a Failed Vertex: Optimal Size Data Structures for
   Unweighted Graph", arXiv:1001.0824, https://arxiv.org/abs/1001.0824. Original paper copyright
   (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.ENat.Basic
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Fault-Tolerant Approximate Shortest Paths (`arXiv:1001.0824`)

This module formalizes Section 2 (Preliminaries) of Khanna and Baswana,
*Approximate shortest paths avoiding a failed vertex: optimal size data structures for
unweighted graphs* (`arXiv:1001.0824`, `main.tex:212-245`):

1. **Weighted graphs and avoiding-vertex distances**: strictly positive symmetric edge weights
   `IsPosWeight`, finite walk weights `walkWeight`, extended-nonnegative weighted shortest-path
   distances `wdist`, avoiding-vertex weighted distances `wdistAvoid`, and unweighted
   avoiding-vertex distances `edistAvoid` (plus set distances `edistToSet` and `edistAvoidToSet`).
2. **Single-source shortest-path trees (`IsShortestPathTree`)**: spanning trees `T ≤ G` preserving
   distances from a root `r`, proved to exist for every finite connected positively-weighted graph
   (`exists_isShortestPathTree`), together with subpath optimality, LCA (`lca`), and child
   projection (`childToward`) reusing `PaperLib.Combinatorics.SimpleGraph.RootedTree`.
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_1001_0824

/-! ### Positive Symmetric Edge Weights and Walk Weights -/

section WeightedDistances

variable {V : Type*}

/-- A strictly positive, symmetric edge weight function $\omega : E \to \mathbb{R}^+$ on an
undirected simple graph `G`. -/
structure IsPosWeight (G : SimpleGraph V) (w : V → V → NNReal) : Prop where
  /-- Every edge of `G` has strictly positive weight. -/
  pos : ∀ ⦃u v : V⦄, G.Adj u v → 0 < w u v
  /-- The weight function is symmetric. -/
  symm : ∀ u v : V, w u v = w v u

/-- Restricting a positive symmetric edge weight to a subgraph preserves `IsPosWeight`. -/
theorem IsPosWeight.mono {H G : SimpleGraph V} {w : V → V → NNReal}
    (hw : IsPosWeight G w) (hHG : H ≤ G) : IsPosWeight H w :=
  ⟨fun _ _ h ↦ hw.pos (hHG h), hw.symm⟩

/-- Unit weights form a positive symmetric edge weight on every simple graph. -/
theorem isPosWeight_one (G : SimpleGraph V) : IsPosWeight G (fun _ _ ↦ 1) :=
  ⟨fun _ _ _ ↦ zero_lt_one, fun _ _ ↦ rfl⟩

/-- The total nonnegative weight of a walk `p` under edge weights `w`. -/
def walkWeight {G : SimpleGraph V} (w : V → V → NNReal) :
    ∀ {u v : V}, G.Walk u v → NNReal
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => w u v + walkWeight w p

@[simp]
theorem walkWeight_nil {G : SimpleGraph V} (w : V → V → NNReal) (u : V) :
    walkWeight w (SimpleGraph.Walk.nil : G.Walk u u) = 0 := by
  rfl

@[simp]
theorem walkWeight_cons {G : SimpleGraph V} (w : V → V → NNReal) {u v z : V}
    (h : G.Adj u v) (p : G.Walk v z) :
    walkWeight w (SimpleGraph.Walk.cons h p) = w u v + walkWeight w p := by
  rfl

/-- Walk weight is additive under walk concatenation. -/
@[simp]
theorem walkWeight_append {G : SimpleGraph V} (w : V → V → NNReal) {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) :
    walkWeight w (p.append q) = walkWeight w p + walkWeight w q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

/-- Under symmetric edge weights, reversing a walk preserves its weight. -/
theorem walkWeight_reverse {G : SimpleGraph V} {w : V → V → NNReal}
    (hsymm : ∀ a b : V, w a b = w b a) {u v : V} (p : G.Walk u v) :
    walkWeight w p.reverse = walkWeight w p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp [SimpleGraph.Walk.reverse_cons, walkWeight_append, ih, hsymm, add_comm]

/-- Mapping a walk into a supergraph preserves its weight. -/
@[simp]
theorem walkWeight_mapLe {H G : SimpleGraph V} (hHG : H ≤ G) (w : V → V → NNReal)
    {u v : V} (p : H.Walk u v) :
    walkWeight w (p.mapLe hHG) = walkWeight w p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [SimpleGraph.Walk.mapLe, ih]

/-- Under unit weights, the weight of a walk equals its length. -/
theorem walkWeight_one {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    walkWeight (fun _ _ ↦ (1 : NNReal)) p = (p.length : NNReal) := by
  induction p with
  | nil => simp
  | cons _ p ih => simp [ih, add_comm]

/-- Splitting a walk at a vertex in its support partitions its weight additively. -/
theorem walkWeight_takeUntil_add_dropUntil [DecidableEq V] {G : SimpleGraph V}
    (w : V → V → NNReal) {u v z : V} (p : G.Walk u v) (hz : z ∈ p.support) :
    walkWeight w (p.takeUntil z hz) + walkWeight w (p.dropUntil z hz) = walkWeight w p := by
  rw [← walkWeight_append, SimpleGraph.Walk.take_spec]

/-- Dropping a prefix of a walk cannot increase its weight. -/
theorem walkWeight_dropUntil_le [DecidableEq V] {G : SimpleGraph V}
    (w : V → V → NNReal) {u v z : V} (p : G.Walk u v) (hz : z ∈ p.support) :
    walkWeight w (p.dropUntil z hz) ≤ walkWeight w p := by
  rw [← walkWeight_takeUntil_add_dropUntil w p hz]
  exact le_add_self

/-- Taking a prefix of a walk cannot increase its weight. -/
theorem walkWeight_takeUntil_le [DecidableEq V] {G : SimpleGraph V}
    (w : V → V → NNReal) {u v z : V} (p : G.Walk u v) (hz : z ∈ p.support) :
    walkWeight w (p.takeUntil z hz) ≤ walkWeight w p := by
  rw [← walkWeight_takeUntil_add_dropUntil w p hz]
  exact le_self_add

/-- Bypassing cycles in a walk cannot increase its nonnegative weight. -/
theorem walkWeight_bypass_le [DecidableEq V] {G : SimpleGraph V}
    (w : V → V → NNReal) {u v : V} (p : G.Walk u v) :
    walkWeight w p.bypass ≤ walkWeight w p := by
  induction p with
  | nil => simp [SimpleGraph.Walk.bypass]
  | @cons a b c h p ih =>
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with hmem
    · calc
        walkWeight w (p.bypass.dropUntil a hmem) ≤ walkWeight w p.bypass :=
          walkWeight_dropUntil_le w p.bypass hmem
        _ ≤ walkWeight w p := ih
        _ ≤ w a b + walkWeight w p := le_add_self
    · rw [walkWeight_cons, walkWeight_cons]
      exact add_le_add le_rfl ih

/-- Copying a walk across endpoint equalities preserves its weight. -/
@[simp]
theorem walkWeight_copy {G : SimpleGraph V} (w : V → V → NNReal) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkWeight w (p.copy hu hv) = walkWeight w p := by
  subst hu; subst hv; rfl

/-- Any walk between distinct vertices under strictly positive weights has positive weight. -/
theorem walkWeight_pos_of_ne {G : SimpleGraph V} {w : V → V → NNReal}
    (hw : IsPosWeight G w) {u v : V} (huv : u ≠ v) (p : G.Walk u v) :
    0 < walkWeight w p := by
  cases p with
  | nil => exact (huv rfl).elim
  | cons h p => exact add_pos_of_pos_of_nonneg (hw.pos h) zero_le

/-- The weighted shortest-path distance $\delta(u, v) \in [0, \infty]$ in `(G, w)`. -/
noncomputable def wdist (G : SimpleGraph V) (w : V → V → NNReal) (u v : V) : ℝ≥0∞ :=
  ⨅ p : G.Walk u v, (walkWeight w p : ℝ≥0∞)

/-- The weighted shortest-path distance $\delta(u, v, x) \in [0, \infty]$ between `u` and `v`
in $G \setminus \{x\}$ (over walks avoiding `x`). -/
noncomputable def wdistAvoid (G : SimpleGraph V) (w : V → V → NNReal) (x u v : V) : ℝ≥0∞ :=
  ⨅ (p : G.Walk u v) (_ : x ∉ p.support), (walkWeight w p : ℝ≥0∞)

/-- The unweighted shortest-path distance $\delta(u, v, x) \in \mathbb{N}_\infty$ between `u` and
`v` avoiding vertex `x`. -/
noncomputable def edistAvoid (G : SimpleGraph V) (x u v : V) : ℕ∞ :=
  ⨅ (p : G.Walk u v) (_ : x ∉ p.support), (p.length : ℕ∞)

/-- The unweighted shortest-path distance from `u` to a vertex set `B`. -/
noncomputable def edistToSet (G : SimpleGraph V) (u : V) (B : Set V) : ℕ∞ :=
  ⨅ b ∈ B, G.edist u b

/-- The unweighted shortest-path distance from `u` to a vertex set `B` avoiding vertex `x`. -/
noncomputable def edistAvoidToSet (G : SimpleGraph V) (x u : V) (B : Set V) : ℕ∞ :=
  ⨅ b ∈ B, edistAvoid G x u b

theorem wdist_le {G : SimpleGraph V} (w : V → V → NNReal) {u v : V} (p : G.Walk u v) :
    wdist G w u v ≤ (walkWeight w p : ℝ≥0∞) :=
  iInf_le _ p

theorem wdistAvoid_le {G : SimpleGraph V} (w : V → V → NNReal) {x u v : V}
    (p : G.Walk u v) (hx : x ∉ p.support) :
    wdistAvoid G w x u v ≤ (walkWeight w p : ℝ≥0∞) :=
  iInf₂_le p hx

theorem edistAvoid_le {G : SimpleGraph V} {x u v : V}
    (p : G.Walk u v) (hx : x ∉ p.support) :
    edistAvoid G x u v ≤ (p.length : ℕ∞) :=
  iInf₂_le p hx

theorem le_wdist {G : SimpleGraph V} {w : V → V → NNReal} {u v : V} {d : ℝ≥0∞}
    (h : ∀ p : G.Walk u v, d ≤ (walkWeight w p : ℝ≥0∞)) :
    d ≤ wdist G w u v :=
  le_iInf h

theorem le_wdistAvoid {G : SimpleGraph V} {w : V → V → NNReal} {x u v : V} {d : ℝ≥0∞}
    (h : ∀ p : G.Walk u v, x ∉ p.support → d ≤ (walkWeight w p : ℝ≥0∞)) :
    d ≤ wdistAvoid G w x u v :=
  le_iInf fun p ↦ le_iInf fun hp ↦ h p hp

theorem le_edistAvoid {G : SimpleGraph V} {x u v : V} {d : ℕ∞}
    (h : ∀ p : G.Walk u v, x ∉ p.support → d ≤ (p.length : ℕ∞)) :
    d ≤ edistAvoid G x u v :=
  le_iInf fun p ↦ le_iInf fun hp ↦ h p hp

theorem le_edistToSet {G : SimpleGraph V} {u : V} {B : Set V} {d : ℕ∞}
    (h : ∀ b ∈ B, d ≤ G.edist u b) :
    d ≤ edistToSet G u B :=
  le_iInf fun b ↦ le_iInf fun hb ↦ h b hb

theorem le_edistAvoidToSet {G : SimpleGraph V} {x u : V} {B : Set V} {d : ℕ∞}
    (h : ∀ b ∈ B, d ≤ edistAvoid G x u b) :
    d ≤ edistAvoidToSet G x u B :=
  le_iInf fun b ↦ le_iInf fun hb ↦ h b hb

@[simp]
theorem wdist_self (G : SimpleGraph V) (w : V → V → NNReal) (u : V) :
    wdist G w u u = 0 :=
  le_antisymm (wdist_le w SimpleGraph.Walk.nil) zero_le

theorem wdistAvoid_self_of_ne (G : SimpleGraph V) (w : V → V → NNReal) {x u : V} (h : u ≠ x) :
    wdistAvoid G w x u u = 0 :=
  le_antisymm (wdistAvoid_le w SimpleGraph.Walk.nil (by simp [Ne.symm h])) zero_le

theorem wdistAvoid_eq_top_left (G : SimpleGraph V) (w : V → V → NNReal) (x v : V) :
    wdistAvoid G w x x v = ⊤ := by
  simp only [wdistAvoid, iInf_eq_top]
  intro p hp
  exact (hp p.start_mem_support).elim

theorem wdistAvoid_eq_top_right (G : SimpleGraph V) (w : V → V → NNReal) (x u : V) :
    wdistAvoid G w x u x = ⊤ := by
  simp only [wdistAvoid, iInf_eq_top]
  intro p hp
  exact (hp p.end_mem_support).elim

theorem edistAvoid_self_of_ne (G : SimpleGraph V) {x u : V} (h : u ≠ x) :
    edistAvoid G x u u = 0 :=
  le_antisymm (edistAvoid_le SimpleGraph.Walk.nil (by simp [Ne.symm h])) zero_le

theorem edistAvoid_eq_top_left (G : SimpleGraph V) (x v : V) :
    edistAvoid G x x v = ⊤ := by
  simp only [edistAvoid, iInf_eq_top]
  intro p hp
  exact (hp p.start_mem_support).elim

theorem edistAvoid_eq_top_right (G : SimpleGraph V) (x u : V) :
    edistAvoid G x u x = ⊤ := by
  simp only [edistAvoid, iInf_eq_top]
  intro p hp
  exact (hp p.end_mem_support).elim

/-- Avoiding a vertex can only increase weighted shortest-path distance. -/
theorem wdist_le_wdistAvoid (G : SimpleGraph V) (w : V → V → NNReal) (x u v : V) :
    wdist G w u v ≤ wdistAvoid G w x u v :=
  le_iInf fun p ↦ le_iInf fun _ ↦ wdist_le w p

/-- Avoiding a vertex can only increase unweighted shortest-path distance. -/
theorem edist_le_edistAvoid (G : SimpleGraph V) (x u v : V) :
    G.edist u v ≤ edistAvoid G x u v :=
  le_iInf fun p ↦ le_iInf fun _ ↦ G.edist_le p

/-- Weighted distance is monotone decreasing under passing to a supergraph. -/
theorem wdist_anti {H G : SimpleGraph V} (hHG : H ≤ G) (w : V → V → NNReal) (u v : V) :
    wdist G w u v ≤ wdist H w u v :=
  le_iInf fun p ↦ by
    simpa [walkWeight_mapLe] using wdist_le w (p.mapLe hHG)

/-- Avoiding-vertex weighted distance is monotone decreasing under passing to a supergraph. -/
theorem wdistAvoid_anti {H G : SimpleGraph V} (hHG : H ≤ G) (w : V → V → NNReal) (x u v : V) :
    wdistAvoid G w x u v ≤ wdistAvoid H w x u v :=
  le_iInf fun p ↦ le_iInf fun hp ↦ by
    have hp' : x ∉ (p.mapLe hHG).support := by
      simpa [SimpleGraph.Walk.support_mapLe_eq_support] using hp
    simpa [walkWeight_mapLe] using wdistAvoid_le w (p.mapLe hHG) hp'

/-- Avoiding-vertex unweighted distance is monotone decreasing under passing to a supergraph. -/
theorem edistAvoid_anti {H G : SimpleGraph V} (hHG : H ≤ G) (x u v : V) :
    edistAvoid G x u v ≤ edistAvoid H x u v :=
  le_iInf fun p ↦ le_iInf fun hp ↦ by
    have hp' : x ∉ (p.mapLe hHG).support := by
      simpa [SimpleGraph.Walk.support_mapLe_eq_support] using hp
    simpa using edistAvoid_le (p.mapLe hHG) hp'

/-- Symmetry of weighted distance under symmetric weights. -/
theorem wdist_comm {G : SimpleGraph V} {w : V → V → NNReal}
    (hsymm : ∀ a b : V, w a b = w b a) (u v : V) :
    wdist G w u v = wdist G w v u := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun p ↦ by
      simpa [walkWeight_reverse hsymm] using wdist_le w p.reverse
  · exact le_iInf fun p ↦ by
      simpa [walkWeight_reverse hsymm] using wdist_le w p.reverse

/-- Symmetry of avoiding-vertex weighted distance under symmetric weights. -/
theorem wdistAvoid_comm {G : SimpleGraph V} {w : V → V → NNReal}
    (hsymm : ∀ a b : V, w a b = w b a) (x u v : V) :
    wdistAvoid G w x u v = wdistAvoid G w x v u := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    have hp' : x ∉ p.reverse.support := by
      simpa [SimpleGraph.Walk.support_reverse] using hp
    simpa [walkWeight_reverse hsymm] using wdistAvoid_le w p.reverse hp'
  · refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    have hp' : x ∉ p.reverse.support := by
      simpa [SimpleGraph.Walk.support_reverse] using hp
    simpa [walkWeight_reverse hsymm] using wdistAvoid_le w p.reverse hp'

/-- Symmetry of avoiding-vertex unweighted distance. -/
theorem edistAvoid_comm (G : SimpleGraph V) (x u v : V) :
    edistAvoid G x u v = edistAvoid G x v u := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    have hp' : x ∉ p.reverse.support := by
      simpa [SimpleGraph.Walk.support_reverse] using hp
    simpa using edistAvoid_le p.reverse hp'
  · refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
    have hp' : x ∉ p.reverse.support := by
      simpa [SimpleGraph.Walk.support_reverse] using hp
    simpa using edistAvoid_le p.reverse hp'

/-- Triangle inequality for weighted shortest-path distance. -/
theorem wdist_triangle (G : SimpleGraph V) (w : V → V → NNReal) (u v z : V) :
    wdist G w u z ≤ wdist G w u v + wdist G w v z :=
  ENNReal.le_iInf_add_iInf fun p q ↦ by
    simpa [walkWeight_append] using wdist_le w (p.append q)

/-- Triangle inequality for avoiding-vertex weighted shortest-path distance. -/
theorem wdistAvoid_triangle (G : SimpleGraph V) (w : V → V → NNReal) (x u v z : V) :
    wdistAvoid G w x u z ≤ wdistAvoid G w x u v + wdistAvoid G w x v z := by
  refine ENNReal.le_iInf_add_iInf fun p q ↦ ?_
  refine ENNReal.le_iInf_add_iInf fun hp hq ↦ ?_
  have hpq : x ∉ (p.append q).support := by
    intro hmem
    rcases (SimpleGraph.Walk.mem_support_append_iff p q).mp hmem with h1 | h2
    · exact hp h1
    · exact hq h2
  simpa [walkWeight_append] using wdistAvoid_le w (p.append q) hpq

/-- Triangle inequality for avoiding-vertex unweighted shortest-path distance. -/
theorem edistAvoid_triangle (G : SimpleGraph V) (x u v z : V) :
    edistAvoid G x u z ≤ edistAvoid G x u v + edistAvoid G x v z := by
  refine ENat.le_iInf₂_add_iInf₂ fun p hp q hq ↦ ?_
  have hpq : x ∉ (p.append q).support := by
    intro hmem
    rcases (SimpleGraph.Walk.mem_support_append_iff p q).mp hmem with h1 | h2
    · exact hp h1
    · exact hq h2
  simpa [SimpleGraph.Walk.length_append] using edistAvoid_le (p.append q) hpq

/-- Weighted distance along a single edge is at most its edge weight. -/
theorem wdist_le_of_adj {G : SimpleGraph V} (w : V → V → NNReal) {u v : V} (h : G.Adj u v) :
    wdist G w u v ≤ (w u v : ℝ≥0∞) := by
  simpa using wdist_le w (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)

/-- Avoiding-vertex weighted distance along an edge avoiding `x` is at most its edge weight. -/
theorem wdistAvoid_le_of_adj {G : SimpleGraph V} (w : V → V → NNReal) {x u v : V}
    (h : G.Adj u v) (hu : u ≠ x) (hv : v ≠ x) :
    wdistAvoid G w x u v ≤ (w u v : ℝ≥0∞) := by
  have hx : x ∉ (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil).support := by
    simp [Ne.symm hu, Ne.symm hv]
  simpa using wdistAvoid_le w (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil) hx

/-- Weighted distance is finite if and only if `u` and `v` are reachable in `G`. -/
theorem wdist_ne_top_iff {G : SimpleGraph V} (w : V → V → NNReal) {u v : V} :
    wdist G w u v ≠ ⊤ ↔ G.Reachable u v := by
  constructor
  · intro h
    by_contra hnr
    apply h
    simp only [wdist, iInf_eq_top]
    intro p
    exact (hnr ⟨p⟩).elim
  · rintro ⟨p⟩
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (wdist_le w p)

/-- Avoiding-vertex weighted distance is finite if and only if there is a walk avoiding `x`. -/
theorem wdistAvoid_ne_top_iff {G : SimpleGraph V} (w : V → V → NNReal) {x u v : V} :
    wdistAvoid G w x u v ≠ ⊤ ↔ ∃ p : G.Walk u v, x ∉ p.support := by
  constructor
  · intro h
    by_contra hno
    apply h
    simp only [wdistAvoid, iInf_eq_top]
    intro p hp
    exact (hno ⟨p, hp⟩).elim
  · rintro ⟨p, hp⟩
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top (wdistAvoid_le w p hp)

/-- Avoiding-vertex unweighted distance is finite iff there is a walk avoiding `x`. -/
theorem edistAvoid_ne_top_iff {G : SimpleGraph V} {x u v : V} :
    edistAvoid G x u v ≠ ⊤ ↔ ∃ p : G.Walk u v, x ∉ p.support := by
  constructor
  · intro h
    by_contra hno
    apply h
    simp only [edistAvoid, iInf_eq_top]
    intro p hp
    exact (hno ⟨p, hp⟩).elim
  · rintro ⟨p, hp⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (edistAvoid_le p hp)

/-- Unweighted `edist` matches unit-weight `wdist` under `ENat.toENNReal`. -/
theorem toENNReal_edist_eq_wdist_one (G : SimpleGraph V) (u v : V) :
    ENat.toENNReal (G.edist u v) = wdist G (fun _ _ ↦ 1) u v := by
  classical
  by_cases hr : G.Reachable u v
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
    refine le_antisymm ?_ ?_
    · refine le_iInf fun q ↦ ?_
      have hle : G.edist u v ≤ q.length := G.edist_le q
      have hcast : ENat.toENNReal (G.edist u v) ≤ ENat.toENNReal (q.length : ℕ∞) :=
        ENat.toENNReal_le.mpr hle
      simpa [walkWeight_one, ENat.toENNReal_coe] using hcast
    · calc
        wdist G (fun _ _ ↦ 1) u v ≤ (walkWeight (fun _ _ ↦ 1) p : ℝ≥0∞) := wdist_le _ p
        _ = (p.length : ℝ≥0∞) := by simp [walkWeight_one]
        _ = ENat.toENNReal (G.edist u v) := by rw [← hp, ENat.toENNReal_coe]
  · have h1 : G.edist u v = ⊤ := SimpleGraph.edist_eq_top_of_not_reachable hr
    have h2 : wdist G (fun _ _ ↦ 1) u v = ⊤ := by
      by_contra hne
      exact hr ((wdist_ne_top_iff _).mp hne)
    rw [h1, h2]
    rfl

/-- Unweighted `edistAvoid` matches unit-weight `wdistAvoid` under `ENat.toENNReal`. -/
theorem toENNReal_edistAvoid_eq_wdistAvoid_one (G : SimpleGraph V) (x u v : V) :
    ENat.toENNReal (edistAvoid G x u v) = wdistAvoid G (fun _ _ ↦ 1) x u v := by
  classical
  by_cases hex : ∃ p : G.Walk u v, x ∉ p.support
  · have hne : edistAvoid G x u v ≠ ⊤ := edistAvoid_ne_top_iff.mpr hex
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hex_n : ∃ p : G.Walk u v, x ∉ p.support ∧ p.length = n := by
      by_contra hno
      push Not at hno
      have hgt : ((n + 1 : ℕ) : ℕ∞) ≤ edistAvoid G x u v := by
        refine le_iInf fun p ↦ le_iInf fun hp ↦ ?_
        have hle : (n : ℕ∞) ≤ (p.length : ℕ∞) := by
          rw [hn]
          exact edistAvoid_le p hp
        have hlen : n ≤ p.length := Nat.cast_le.mp hle
        have hne' : p.length ≠ n := hno p hp
        exact Nat.cast_le.mpr (by omega)
      rw [← hn] at hgt
      have hle' : n + 1 ≤ n := Nat.cast_le.mp hgt
      omega
    obtain ⟨p, hp, hplen⟩ := hex_n
    refine le_antisymm ?_ ?_
    · refine le_iInf fun q ↦ le_iInf fun hq ↦ ?_
      have hle : edistAvoid G x u v ≤ (q.length : ℕ∞) := edistAvoid_le q hq
      have hcast : ENat.toENNReal (edistAvoid G x u v) ≤ ENat.toENNReal (q.length : ℕ∞) :=
        ENat.toENNReal_le.mpr hle
      simpa [walkWeight_one, ENat.toENNReal_coe] using hcast
    · calc
        wdistAvoid G (fun _ _ ↦ 1) x u v ≤ (walkWeight (fun _ _ ↦ 1) p : ℝ≥0∞) :=
          wdistAvoid_le _ p hp
        _ = (p.length : ℝ≥0∞) := by simp [walkWeight_one]
        _ = ENat.toENNReal (edistAvoid G x u v) := by rw [← hn, hplen, ENat.toENNReal_coe]
  · have h1 : edistAvoid G x u v = ⊤ := by
      by_contra hne
      exact hex (edistAvoid_ne_top_iff.mp hne)
    have h2 : wdistAvoid G (fun _ _ ↦ 1) x u v = ⊤ := by
      by_contra hne
      exact hex ((wdistAvoid_ne_top_iff _).mp hne)
    rw [h1, h2]
    rfl

private theorem finite_path_of_finite [Finite V] (G : SimpleGraph V) (u v : V) :
    Finite (G.Path u v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- Inject `G.Path u v` into lists of length `≤ Fintype.card V` via `support`.
  let enc : G.Path u v → {l : List V // l.length ≤ Fintype.card V} := fun p ↦
    ⟨p.1.support, by
      have hnd := p.2.support_nodup
      have hlen : p.1.support.length ≤ Fintype.card V := hnd.length_le_card
      exact hlen⟩
  have hinj : Function.Injective enc := fun p q hpq ↦ by
    apply Subtype.ext
    exact SimpleGraph.Walk.ext_support (congrArg Subtype.val hpq)
  -- `{l : List V // l.length ≤ N}` is finite since it embeds into `Σ k : Fin (N + 1), Fin k → V`.
  let toVec : {l : List V // l.length ≤ Fintype.card V} →
      (Σ k : Fin (Fintype.card V + 1), Fin k.1 → V) := fun l ↦
    ⟨⟨l.1.length, Nat.lt_succ_of_le l.2⟩, fun i ↦ l.1[i.1]'i.2⟩
  have hvec_inj : Function.Injective toVec := fun l₁ l₂ h ↦ by
    apply Subtype.ext
    have hlen : l₁.1.length = l₂.1.length := congrArg (fun x ↦ x.1.1) h
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
    have h2 := congrArg (fun x : Σ k : Fin (Fintype.card V + 1), Fin k.1 → V ↦
      if hi : i < x.1.1 then some (x.2 ⟨i, hi⟩) else none) h
    simp only [toVec, hi₁, hi₂, ↓reduceDIte, Option.some.injEq] at h2
    exact h2
  exact Finite.of_injective (toVec ∘ enc) (hvec_inj.comp hinj)

/-- On a finite graph, any finite `wdistAvoid` is attained by a simple path avoiding `x`. -/
theorem exists_path_walkWeight_eq_wdistAvoid [Finite V] {G : SimpleGraph V}
    (w : V → V → NNReal) {x u v : V} (hfin : wdistAvoid G w x u v ≠ ⊤) :
    ∃ p : G.Path u v, x ∉ p.1.support ∧ (walkWeight w p.1 : ℝ≥0∞) = wdistAvoid G w x u v := by
  classical
  have : Finite (G.Path u v) := finite_path_of_finite G u v
  obtain ⟨q0, hq0⟩ := (wdistAvoid_ne_top_iff w).mp hfin
  let S : Set (G.Path u v) := {p | x ∉ p.1.support}
  have hSfin : S.Finite := Set.toFinite S
  have hSne : S.Nonempty := by
    refine ⟨⟨q0.bypass, q0.bypass_isPath⟩, ?_⟩
    intro hx
    exact hq0 (SimpleGraph.Walk.support_bypass_subset_support q0 hx)
  let Sf : Finset (G.Path u v) := hSfin.toFinset
  have hSfne : Sf.Nonempty := by
    obtain ⟨p0, hp0⟩ := hSne
    exact ⟨p0, hSfin.mem_toFinset.mpr hp0⟩
  obtain ⟨p, hpSf, hpmin⟩ := Sf.exists_min_image (fun q : G.Path u v ↦ walkWeight w q.1) hSfne
  have hpS : x ∉ p.1.support := hSfin.mem_toFinset.mp hpSf
  refine ⟨p, hpS, le_antisymm ?_ (wdistAvoid_le w p.1 hpS)⟩
  refine le_iInf fun q ↦ le_iInf fun hq ↦ ?_
  have hqb : (⟨q.bypass, q.bypass_isPath⟩ : G.Path u v) ∈ Sf := by
    rw [Set.Finite.mem_toFinset]
    intro hx
    exact hq (SimpleGraph.Walk.support_bypass_subset_support q hx)
  have hle1 : walkWeight w p.1 ≤ walkWeight w q.bypass := hpmin _ hqb
  have hle2 : walkWeight w q.bypass ≤ walkWeight w q := walkWeight_bypass_le w q
  exact ENNReal.coe_le_coe.mpr (hle1.trans hle2)

/-- On a finite graph, any finite `wdist` is attained by a simple path. -/
theorem exists_path_walkWeight_eq_wdist [Finite V] {G : SimpleGraph V}
    (w : V → V → NNReal) {u v : V} (hr : G.Reachable u v) :
    ∃ p : G.Path u v, (walkWeight w p.1 : ℝ≥0∞) = wdist G w u v := by
  classical
  have : Finite (G.Path u v) := finite_path_of_finite G u v
  let Sf : Finset (G.Path u v) := (Set.toFinite (Set.univ : Set (G.Path u v))).toFinset
  obtain ⟨q0⟩ := hr
  have hSfne : Sf.Nonempty :=
    ⟨⟨q0.bypass, q0.bypass_isPath⟩, by simp [Sf]⟩
  obtain ⟨p, _, hpmin⟩ := Sf.exists_min_image (fun q : G.Path u v ↦ walkWeight w q.1) hSfne
  refine ⟨p, le_antisymm ?_ (wdist_le w p.1)⟩
  refine le_iInf fun q ↦ ?_
  have hqb : (⟨q.bypass, q.bypass_isPath⟩ : G.Path u v) ∈ Sf := by simp [Sf]
  exact ENNReal.coe_le_coe.mpr ((hpmin _ hqb).trans (walkWeight_bypass_le w q))

/-- On a finite graph, any finite `edistAvoid` is attained by a simple path avoiding `x`. -/
theorem exists_path_length_eq_edistAvoid [Finite V] {G : SimpleGraph V}
    {x u v : V} (hfin : edistAvoid G x u v ≠ ⊤) :
    ∃ p : G.Path u v, x ∉ p.1.support ∧ (p.1.length : ℕ∞) = edistAvoid G x u v := by
  have hfin' : wdistAvoid G (fun _ _ ↦ 1) x u v ≠ ⊤ := by
    rw [← toENNReal_edistAvoid_eq_wdistAvoid_one]
    intro htop
    apply hfin
    exact ENat.toENNReal_inj.mp htop
  obtain ⟨p, hp, hpeq⟩ := exists_path_walkWeight_eq_wdistAvoid (fun _ _ ↦ 1) hfin'
  refine ⟨p, hp, ?_⟩
  rw [← toENNReal_edistAvoid_eq_wdistAvoid_one, walkWeight_one] at hpeq
  have hcast : ENat.toENNReal (p.1.length : ℕ∞) = ENat.toENNReal (edistAvoid G x u v) := by
    simpa [ENat.toENNReal_coe] using hpeq
  exact ENat.toENNReal_inj.mp hcast

/-- Under positive weights on a finite graph, `wdist G w u v = 0` iff `u = v`. -/
theorem wdist_eq_zero_iff [Finite V] {G : SimpleGraph V} {w : V → V → NNReal}
    (hw : IsPosWeight G w) {u v : V} :
    wdist G w u v = 0 ↔ u = v := by
  constructor
  · intro h0
    have hr : G.Reachable u v := (wdist_ne_top_iff w).mp (by simp [h0])
    obtain ⟨p, hp⟩ := exists_path_walkWeight_eq_wdist w hr
    by_contra hne
    have hpos := walkWeight_pos_of_ne hw hne p.1
    rw [h0] at hp
    have : walkWeight w p.1 = 0 := ENNReal.coe_eq_zero.mp hp
    exact hpos.ne' this
  · rintro rfl
    exact wdist_self G w u

/-- The finite nonnegative distance $\delta(u, v) \in \mathbb{R}_{\ge 0}$ when `u` and `v` are
reachable. -/
noncomputable def wdistNN (G : SimpleGraph V) (w : V → V → NNReal) (u v : V) : NNReal :=
  (wdist G w u v).toNNReal

theorem coe_wdistNN {G : SimpleGraph V} {w : V → V → NNReal} {u v : V} (hr : G.Reachable u v) :
    (wdistNN G w u v : ℝ≥0∞) = wdist G w u v :=
  ENNReal.coe_toNNReal ((wdist_ne_top_iff w).mpr hr)

/-- Set distance bounds for `edistToSet` and `edistAvoidToSet`. -/
theorem edistToSet_le_of_mem {G : SimpleGraph V} {u b : V} {B : Set V} (hb : b ∈ B) :
    edistToSet G u B ≤ G.edist u b :=
  iInf₂_le b hb

theorem edistAvoidToSet_le_of_mem {G : SimpleGraph V} {x u b : V} {B : Set V} (hb : b ∈ B) :
    edistAvoidToSet G x u B ≤ edistAvoid G x u b :=
  iInf₂_le b hb

theorem edistToSet_le_edistAvoidToSet (G : SimpleGraph V) (x u : V) (B : Set V) :
    edistToSet G u B ≤ edistAvoidToSet G x u B :=
  le_iInf fun b ↦ le_iInf fun hb ↦ (edistToSet_le_of_mem hb).trans (edist_le_edistAvoid G x u b)

theorem edistAvoidToSet_empty (G : SimpleGraph V) (x u : V) :
    edistAvoidToSet G x u ∅ = ⊤ := by
  simp [edistAvoidToSet]

/-- Static distance to the empty set is `⊤`. -/
theorem edistToSet_empty (G : SimpleGraph V) (u : V) :
    edistToSet G u ∅ = ⊤ := by
  simp [edistToSet]

/-- Avoiding distance from `x` to any set `B` is `⊤`. -/
theorem edistAvoidToSet_self (G : SimpleGraph V) (x : V) (B : Set V) :
    edistAvoidToSet G x x B = ⊤ := by
  simp [edistAvoidToSet, edistAvoid_eq_top_left]

/-- Adding a constant distributes into `edistAvoidToSet`. -/
theorem edistAvoidToSet_add (G : SimpleGraph V) (x u : V) (B : Set V) (c : ℕ∞) :
    edistAvoidToSet G x u B + c = ⨅ b ∈ B, (edistAvoid G x u b + c) := by
  unfold edistAvoidToSet
  rw [ENat.iInf_add]
  refine iInf_congr fun b ↦ ?_
  by_cases hb : b ∈ B
  · simp [hb]
  · simp [hb]

theorem edistAvoidToSet_triangle (G : SimpleGraph V) (x u v : V) (B : Set V) :
    edistAvoidToSet G x u B ≤ edistAvoid G x u v + edistAvoidToSet G x v B := by
  unfold edistAvoidToSet
  rw [ENat.add_iInf]
  refine le_iInf fun b ↦ ?_
  rw [ENat.add_iInf]
  refine le_iInf fun hb ↦ ?_
  exact (iInf₂_le b hb).trans (edistAvoid_triangle G x u v b)

end WeightedDistances

/-! ### Single-Source Shortest-Path Trees, LCA, and Child Projection -/

section ShortestPathTree

variable {V : Type*}

/-- A spanning tree `T ≤ G` rooted at `r` whose unique tree paths from `r` achieve the exact
weighted shortest-path distances in `(G, w)`. -/
structure IsShortestPathTree (G : SimpleGraph V) (w : V → V → NNReal)
    (r : V) (T : SimpleGraph V) : Prop where
  /-- `T` is a subgraph of `G`. -/
  le : T ≤ G
  /-- `T` is a tree. -/
  isTree : T.IsTree
  /-- Every tree path from `r` to `v` has weight equal to `wdist G w r v`. -/
  dist_eq : ∀ v : V,
    (walkWeight w ((isTree.uniquePath r v).mapLe le) : ℝ≥0∞) = wdist G w r v

/-- Helper: `getVert` matches indexing into `support`. -/
private theorem getElem_support_eq_getVert {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {i : ℕ} (hi : i < p.support.length) :
    p.support[i]'hi = p.getVert i := by
  have hle : i ≤ p.length := by
    have := p.length_support
    omega
  have hopt := SimpleGraph.Walk.getVert_eq_support_getElem? p hle
  rw [List.getElem?_eq_getElem hi] at hopt
  exact (Option.some.inj hopt).symm

/-- Every finite connected positively-weighted graph admits a single-source shortest-path tree
rooted at any vertex `r`. -/
theorem exists_isShortestPathTree [Finite V] {G : SimpleGraph V} {w : V → V → NNReal}
    (hG : G.Connected) (hw : IsPosWeight G w) (r : V) :
    ∃ T : SimpleGraph V, IsShortestPathTree G w r T := by
  classical
  have hparent : ∀ v : V, v ≠ r →
      ∃ u : V, G.Adj u v ∧ wdistNN G w r u + w u v = wdistNN G w r v := by
    intro v hvr
    obtain ⟨p, hp⟩ := exists_path_walkWeight_eq_wdist w (hG r v)
    cases hrev : p.1.reverse with
    | nil => exact (hvr rfl).elim
    | @cons _ u _ hadj q =>
      refine ⟨u, hadj.symm, ?_⟩
      have hlen : walkWeight w p.1 = w u v + walkWeight w q.reverse := by
        have h1 := congrArg (walkWeight w) hrev
        rw [walkWeight_reverse hw.symm, walkWeight_cons, hw.symm v u,
          ← walkWeight_reverse hw.symm q] at h1
        exact h1
      have hle1 : wdist G w r u ≤ (walkWeight w q.reverse : ℝ≥0∞) := wdist_le w q.reverse
      have hle2 : wdist G w r v ≤ wdist G w r u + (w u v : ℝ≥0∞) :=
        (wdist_triangle G w r u v).trans (add_le_add le_rfl (wdist_le_of_adj w hadj.symm))
      have hq_eq : wdist G w r u = (walkWeight w q.reverse : ℝ≥0∞) := by
        refine le_antisymm hle1 ?_
        have htot : wdist G w r u + (w u v : ℝ≥0∞) =
            (walkWeight w q.reverse : ℝ≥0∞) + (w u v : ℝ≥0∞) := by
          refine le_antisymm (add_le_add hle1 le_rfl) ?_
          calc
            (walkWeight w q.reverse : ℝ≥0∞) + (w u v : ℝ≥0∞)
                = (walkWeight w p.1 : ℝ≥0∞) := by rw [hlen, add_comm]; rfl
            _ = wdist G w r v := hp
            _ ≤ wdist G w r u + (w u v : ℝ≥0∞) := hle2
        exact ((ENNReal.add_left_inj ENNReal.coe_ne_top).mp htot).ge
      have hrv : (wdistNN G w r v : ℝ≥0∞) = ((wdistNN G w r u + w u v : NNReal) : ℝ≥0∞) := by
        rw [coe_wdistNN (hG r v), ENNReal.coe_add, coe_wdistNN (hG r u), hq_eq, ← hp, hlen,
          add_comm, ENNReal.coe_add]
      exact (ENNReal.coe_inj.mp hrv).symm
  let par : V → V := fun v ↦ if hv : v = r then r else Classical.choose (hparent v hv)
  have hpar_adj : ∀ v : V, v ≠ r → G.Adj (par v) v := fun v hv ↦ by
    simp only [par, hv, ↓reduceDIte]
    exact (Classical.choose_spec (hparent v hv)).1
  have hpar_dist : ∀ v : V, v ≠ r → wdistNN G w r (par v) + w (par v) v = wdistNN G w r v :=
    fun v hv ↦ by
      simp only [par, hv, ↓reduceDIte]
      exact (Classical.choose_spec (hparent v hv)).2
  have hpar_lt : ∀ v : V, v ≠ r → wdistNN G w r (par v) < wdistNN G w r v := fun v hv ↦ by
    have hpos : 0 < w (par v) v := hw.pos (hpar_adj v hv)
    rw [← hpar_dist v hv]
    exact lt_add_of_pos_right _ hpos
  let T : SimpleGraph V :=
    { Adj := fun a b ↦ (a ≠ r ∧ par a = b) ∨ (b ≠ r ∧ par b = a)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun a ha ↦ by
        rcases ha with ⟨har, hpa⟩ | ⟨har, hpa⟩ <;>
          exact (hpar_lt a har).ne (by rw [hpa])⟩ }
  have hTG : T ≤ G := fun a b h ↦ by
    rcases h with ⟨har, rfl⟩ | ⟨hbr, rfl⟩
    · exact (hpar_adj a har).symm
    · exact hpar_adj b hbr
  have hwalk : ∀ v : V, ∃ p : T.Walk r v, walkWeight w (p.mapLe hTG) = wdistNN G w r v := by
    have : Fintype V := Fintype.ofFinite V
    suffices ∀ k : ℕ, ∀ v : V,
        (Finset.univ.filter fun u : V ↦ wdistNN G w r u < wdistNN G w r v).card ≤ k →
        ∃ p : T.Walk r v, walkWeight w (p.mapLe hTG) = wdistNN G w r v by
      intro v
      exact this (Fintype.card V) v (Finset.card_filter_le _ _)
    intro k
    induction k with
    | zero =>
      intro v hv
      have hvr : v = r := by
        by_contra hne
        have hlt := hpar_lt v hne
        have hmem : par v ∈ Finset.univ.filter fun u : V ↦ wdistNN G w r u < wdistNN G w r v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hpos : 0 < (Finset.univ.filter fun u : V ↦
            wdistNN G w r u < wdistNN G w r v).card := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      subst hvr
      exact ⟨SimpleGraph.Walk.nil, by simp [wdistNN]⟩
    | succ k ih =>
      intro v hv
      by_cases hvr : v = r
      · subst hvr
        exact ⟨SimpleGraph.Walk.nil, by simp [wdistNN]⟩
      · have hsub : (Finset.univ.filter fun u : V ↦ wdistNN G w r u < wdistNN G w r (par v)) ⊂
            (Finset.univ.filter fun u : V ↦ wdistNN G w r u < wdistNN G w r v) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨par v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar_lt v hvr⟩, ?_⟩
            simp
          · intro u hu
            rw [Finset.mem_filter] at hu ⊢
            exact ⟨Finset.mem_univ _, hu.2.trans (hpar_lt v hvr)⟩
        have hcard : (Finset.univ.filter fun u : V ↦
            wdistNN G w r u < wdistNN G w r (par v)).card ≤ k := by
          have := Finset.card_lt_card hsub
          omega
        obtain ⟨p, hp⟩ := ih (par v) hcard
        have hadjT : T.Adj (par v) v := Or.inr ⟨hvr, rfl⟩
        refine ⟨p.concat hadjT, ?_⟩
        rw [walkWeight_mapLe, SimpleGraph.Walk.concat_eq_append, walkWeight_append,
          ← walkWeight_mapLe hTG w p, hp, walkWeight_cons, walkWeight_nil, add_zero]
        exact hpar_dist v hvr
  have hTconn : T.Connected := by
    have : Nonempty V := ⟨r⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨pu, _⟩ := hwalk u
    obtain ⟨pv, _⟩ := hwalk v
    exact ⟨pu.reverse.append pv⟩
  have hTacyc : T.IsAcyclic := by
    intro u c hc
    have hne_supp : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨m, hm_mem, hm_max⟩ :=
      c.support.toFinset.exists_max_image (fun v : V ↦ wdistNN G w r v) hne_supp
    have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
    let c' : T.Walk m m := c.rotate m hm_supp
    have hc' : c'.IsCycle := hc.rotate hm_supp
    have hlen3 : 3 ≤ c'.length := hc'.three_le_length
    let a : V := c'.getVert 1
    let b : V := c'.getVert (c'.length - 1)
    have hma : T.Adj m a := by
      have := c'.adj_getVert_succ (i := 0) (by omega)
      simpa [a] using this
    have hbm : T.Adj b m := by
      have := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
      have heq : c'.length - 1 + 1 = c'.length := by omega
      rw [heq, SimpleGraph.Walk.getVert_length] at this
      exact this
    have ha_supp : a ∈ c.support := by
      have : a ∈ c'.support := c'.getVert_mem_support 1
      exact (SimpleGraph.Walk.mem_support_rotate_iff c m hm_supp).mp this
    have hb_supp : b ∈ c.support := by
      have : b ∈ c'.support := c'.getVert_mem_support (c'.length - 1)
      exact (SimpleGraph.Walk.mem_support_rotate_iff c m hm_supp).mp this
    have ha_le : wdistNN G w r a ≤ wdistNN G w r m := hm_max a (List.mem_toFinset.mpr ha_supp)
    have hb_le : wdistNN G w r b ≤ wdistNN G w r m := hm_max b (List.mem_toFinset.mpr hb_supp)
    have ha_par : par m = a := by
      rcases hma with ⟨_, hpa⟩ | ⟨har, hpa⟩
      · exact hpa
      · exfalso
        have hlt := hpar_lt a har
        rw [hpa] at hlt
        exact not_lt_of_ge ha_le hlt
    have hb_par : par m = b := by
      rcases hbm.symm with ⟨_, hpb⟩ | ⟨hbr, hpb⟩
      · exact hpb
      · exfalso
        have hlt := hpar_lt b hbr
        rw [hpb] at hlt
        exact not_lt_of_ge hb_le hlt
    have hab_eq : a = b := ha_par.symm.trans hb_par
    have hnodup : c'.support.tail.Nodup := hc'.support_nodup
    have htail_len : c'.support.tail.length = c'.length := by
      simp [SimpleGraph.Walk.length_support]
    have h1_lt : 0 < c'.support.tail.length := by omega
    have h2_lt : c'.length - 2 < c'.support.tail.length := by omega
    have hget1 : c'.support.tail[0]'h1_lt = a := by
      rw [List.getElem_tail]
      exact getElem_support_eq_getVert c' (by rw [SimpleGraph.Walk.length_support]; omega)
    have hget2 : c'.support.tail[c'.length - 2]'h2_lt = b := by
      rw [List.getElem_tail]
      have hidx : c'.length - 2 + 1 = c'.length - 1 := by omega
      simp only [hidx]
      exact getElem_support_eq_getVert c' (by rw [SimpleGraph.Walk.length_support]; omega)
    have hidx_eq : (0 : ℕ) = c'.length - 2 :=
      (List.Nodup.getElem_inj_iff hnodup).mp (hget1.trans (hab_eq.trans hget2.symm))
    omega
  have hTtree : T.IsTree := ⟨hTconn, hTacyc⟩
  refine ⟨T, ⟨hTG, hTtree, fun v ↦ ?_⟩⟩
  obtain ⟨p, hp⟩ := hwalk v
  have hbp : p.bypass = hTtree.uniquePath r v :=
    hTtree.uniquePath_eq_of_isPath p.bypass_isPath
  refine le_antisymm ?_ (wdist_le w _)
  calc
    (walkWeight w ((hTtree.uniquePath r v).mapLe hTG) : ℝ≥0∞)
        = (walkWeight w p.bypass : ℝ≥0∞) := by rw [← hbp, walkWeight_mapLe]
    _ ≤ (walkWeight w p : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (walkWeight_bypass_le w p)
    _ = (walkWeight w (p.mapLe hTG) : ℝ≥0∞) := by rw [walkWeight_mapLe]
    _ = wdist G w r v := by rw [hp, coe_wdistNN (hG r v)]

/-- In a shortest-path tree `T`, if `u` is an ancestor of `v`, then `wdist G w r u + wdist G w u v
= wdist G w r v` and the tree path from `u` to `v` is a shortest path in `G`. -/
theorem IsShortestPathTree.dist_eq_of_isAncestor {G T : SimpleGraph V} {w : V → V → NNReal}
    {r u v : V} (hSPT : IsShortestPathTree G w r T) (hanc : hSPT.isTree.IsAncestor r u v) :
    (walkWeight w ((hSPT.isTree.uniquePath u v).mapLe hSPT.le) : ℝ≥0∞) = wdist G w u v ∧
      wdist G w r u + wdist G w u v = wdist G w r v := by
  have happ : (hSPT.isTree.uniquePath r u).append (hSPT.isTree.uniquePath u v) =
      hSPT.isTree.uniquePath r v :=
    hSPT.isTree.uniquePath_append_of_mem_support hanc
  have hsum : (walkWeight w ((hSPT.isTree.uniquePath r u).mapLe hSPT.le) : ℝ≥0∞) +
      (walkWeight w ((hSPT.isTree.uniquePath u v).mapLe hSPT.le) : ℝ≥0∞) = wdist G w r v := by
    rw [walkWeight_mapLe, walkWeight_mapLe, ← ENNReal.coe_add, ← walkWeight_append, happ,
      ← walkWeight_mapLe hSPT.le]
    exact hSPT.dist_eq v
  rw [hSPT.dist_eq u] at hsum
  have hle : wdist G w u v ≤ (walkWeight w ((hSPT.isTree.uniquePath u v).mapLe hSPT.le) : ℝ≥0∞) :=
    wdist_le w _
  have htri : wdist G w r v ≤ wdist G w r u + wdist G w u v := wdist_triangle G w r u v
  have hru_fin : wdist G w r u ≠ ⊤ := by
    rw [← hSPT.dist_eq u]
    exact ENNReal.coe_ne_top
  have hadd_eq : wdist G w r u + wdist G w u v =
      wdist G w r u + (walkWeight w ((hSPT.isTree.uniquePath u v).mapLe hSPT.le) : ℝ≥0∞) :=
    le_antisymm (add_le_add le_rfl hle) (hsum.symm ▸ htri)
  have huv_eq : wdist G w u v =
      (walkWeight w ((hSPT.isTree.uniquePath u v).mapLe hSPT.le) : ℝ≥0∞) :=
    (ENNReal.add_right_inj hru_fin).mp hadd_eq
  exact ⟨huv_eq.symm, by rw [← huv_eq] at hsum; exact hsum⟩

/-- In a shortest-path tree `T`, if `x` is not an ancestor of `v`, then the tree path from `r`
to `v` avoids `x`, so `wdistAvoid G w x r v = wdist G w r v`. -/
theorem IsShortestPathTree.wdistAvoid_eq_of_not_isAncestor {G T : SimpleGraph V}
    {w : V → V → NNReal} {r x v : V} (hSPT : IsShortestPathTree G w r T)
    (hnot : ¬ hSPT.isTree.IsAncestor r x v) :
    wdistAvoid G w x r v = wdist G w r v := by
  refine le_antisymm ?_ (wdist_le_wdistAvoid G w x r v)
  have hx : x ∉ ((hSPT.isTree.uniquePath r v).mapLe hSPT.le).support := by
    rw [SimpleGraph.Walk.support_mapLe_eq_support]
    exact hnot
  have hle := wdistAvoid_le w ((hSPT.isTree.uniquePath r v).mapLe hSPT.le) hx
  rwa [hSPT.dist_eq v] at hle

/-- Every vertex on the unique tree path from `u` to `v` (where `u` is an ancestor of `v`)
belongs to the subtree `sector r u`. -/
theorem mem_sector_of_mem_uniquePath {T : SimpleGraph V} (hT : T.IsTree) {r u v z : V}
    (hanc : hT.IsAncestor r u v) (hz : z ∈ (hT.uniquePath u v).support) :
    z ∈ hT.sector r u := by
  classical
  have happ := hT.uniquePath_append_of_mem_support hanc
  let q := (hT.uniquePath u v).takeUntil z hz
  have hsub : ((hT.uniquePath r u).append q).append ((hT.uniquePath u v).dropUntil z hz) =
      hT.uniquePath r v := by
    rw [← SimpleGraph.Walk.append_assoc, SimpleGraph.Walk.take_spec, happ]
  have hpv : (hT.uniquePath r v).IsPath := hT.uniquePath_isPath r v
  rw [← hsub] at hpv
  have heq : (hT.uniquePath r u).append q = hT.uniquePath r z :=
    hT.uniquePath_eq_of_isPath hpv.of_append_left
  rw [hT.mem_sector_iff, hT.isAncestor_def, ← heq, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl (hT.uniquePath r u).end_mem_support

/-- In a shortest-path tree `T`, if `u` is an ancestor of `v` and `x` is not in the subtree
`T_r(u)`, then the tree path from `u` to `v` avoids `x` and achieves
`wdistAvoid G w x u v = wdist G w u v`. -/
theorem IsShortestPathTree.wdistAvoid_eq_of_isAncestor_not_mem_sector {G T : SimpleGraph V}
    {w : V → V → NNReal} {r x u v : V} (hSPT : IsShortestPathTree G w r T)
    (hanc : hSPT.isTree.IsAncestor r u v) (hx : x ∉ hSPT.isTree.sector r u) :
    wdistAvoid G w x u v = wdist G w u v := by
  refine le_antisymm ?_ (wdist_le_wdistAvoid G w x u v)
  have hx_not : x ∉ ((hSPT.isTree.uniquePath u v).mapLe hSPT.le).support := by
    rw [SimpleGraph.Walk.support_mapLe_eq_support]
    intro hxuv
    exact hx (mem_sector_of_mem_uniquePath hSPT.isTree hanc hxuv)
  have hle := wdistAvoid_le w ((hSPT.isTree.uniquePath u v).mapLe hSPT.le) hx_not
  rwa [(hSPT.dist_eq_of_isAncestor hanc).1] at hle

/-- For a unit-weight shortest-path tree (BFS tree), `T.dist r v = G.dist r v`. -/
theorem IsShortestPathTree.bfs_dist_eq {G T : SimpleGraph V} {r : V}
    (hBFS : IsShortestPathTree G (fun _ _ ↦ 1) r T) (v : V) :
    T.dist r v = G.dist r v := by
  have h1 := hBFS.dist_eq v
  rw [walkWeight_mapLe, walkWeight_one, hBFS.isTree.uniquePath_length_eq_dist,
    ← toENNReal_edist_eq_wdist_one] at h1
  have hr : G.Reachable r v := (hBFS.isTree.connected r v).mono hBFS.le
  rw [← hr.coe_dist_eq_edist, ENat.toENNReal_coe] at h1
  exact Nat.cast_injective h1

/-- Lowest common ancestor (LCA) of `u` and `v` in a rooted tree `(T, r)`, defined as the
deepest common ancestor of `u` and `v`. -/
noncomputable def lca {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) : V := by
  classical
  have hne : (hT.ancestorFinset r u ∩ hT.ancestorFinset r v).Nonempty :=
    ⟨r, Finset.mem_inter.mpr ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r u),
      (hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r v)⟩⟩
  exact Classical.choose
    ((hT.ancestorFinset r u ∩ hT.ancestorFinset r v).exists_max_image (fun w ↦ T.dist r w) hne)

theorem lca_isAncestor_left {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) :
    hT.IsAncestor r (lca hT r u v) u := by
  classical
  have hne : (hT.ancestorFinset r u ∩ hT.ancestorFinset r v).Nonempty :=
    ⟨r, Finset.mem_inter.mpr ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r u),
      (hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r v)⟩⟩
  have hmem := (Classical.choose_spec
    ((hT.ancestorFinset r u ∩ hT.ancestorFinset r v).exists_max_image (fun w ↦ T.dist r w) hne)).1
  exact (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp hmem).1

theorem lca_isAncestor_right {T : SimpleGraph V} (hT : T.IsTree) (r u v : V) :
    hT.IsAncestor r (lca hT r u v) v := by
  classical
  have hne : (hT.ancestorFinset r u ∩ hT.ancestorFinset r v).Nonempty :=
    ⟨r, Finset.mem_inter.mpr ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r u),
      (hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r v)⟩⟩
  have hmem := (Classical.choose_spec
    ((hT.ancestorFinset r u ∩ hT.ancestorFinset r v).exists_max_image (fun w ↦ T.dist r w) hne)).1
  exact (hT.mem_ancestorFinset_iff).mp (Finset.mem_inter.mp hmem).2

/-- Two ancestors of the same vertex `u` in a rooted tree are comparable by depth. -/
theorem isAncestor_of_isAncestor_of_dist_le {T : SimpleGraph V} (hT : T.IsTree) {r a b u : V}
    (ha : hT.IsAncestor r a u) (hb : hT.IsAncestor r b u) (hle : T.dist r a ≤ T.dist r b) :
    hT.IsAncestor r a b := by
  have happ_a := hT.uniquePath_append_of_mem_support ha
  have happ_b := hT.uniquePath_append_of_mem_support hb
  have hlen_a : (hT.uniquePath r a).length = T.dist r a := hT.uniquePath_length_eq_dist r a
  have hlen_b : (hT.uniquePath r b).length = T.dist r b := hT.uniquePath_length_eq_dist r b
  have hget_a : (hT.uniquePath r u).getVert (T.dist r a) = a := by
    rw [← happ_a, SimpleGraph.Walk.getVert_append]
    simp [hlen_a]
  have hget_b : (hT.uniquePath r b).getVert (T.dist r a) = a := by
    have h1 : (hT.uniquePath r u).getVert (T.dist r a) =
        (hT.uniquePath r b).getVert (T.dist r a) := by
      rw [← happ_b, SimpleGraph.Walk.getVert_append]
      split_ifs with hlt
      · rfl
      · have heq : T.dist r a = (hT.uniquePath r b).length := by omega
        rw [heq, SimpleGraph.Walk.getVert_length, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
    exact h1.symm.trans hget_a
  rw [hT.isAncestor_def, ← hget_b]
  exact (hT.uniquePath r b).getVert_mem_support _

/-- Universal property of `lca`: `w` is an ancestor of `lca hT r u v` iff `w` is a common
ancestor of `u` and `v`. -/
theorem isAncestor_lca_iff {T : SimpleGraph V} (hT : T.IsTree) {r u v w : V} :
    hT.IsAncestor r w (lca hT r u v) ↔ hT.IsAncestor r w u ∧ hT.IsAncestor r w v := by
  classical
  constructor
  · intro hw
    exact ⟨hT.isAncestor_trans hw (lca_isAncestor_left hT r u v),
      hT.isAncestor_trans hw (lca_isAncestor_right hT r u v)⟩
  · rintro ⟨hwu, hwv⟩
    have hne : (hT.ancestorFinset r u ∩ hT.ancestorFinset r v).Nonempty :=
      ⟨r, Finset.mem_inter.mpr ⟨(hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r u),
        (hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_root r v)⟩⟩
    have hmax := (Classical.choose_spec
      ((hT.ancestorFinset r u ∩ hT.ancestorFinset r v).exists_max_image (fun x ↦ T.dist r x) hne)).2
    have hw_mem : w ∈ hT.ancestorFinset r u ∩ hT.ancestorFinset r v :=
      Finset.mem_inter.mpr ⟨(hT.mem_ancestorFinset_iff).mpr hwu,
        (hT.mem_ancestorFinset_iff).mpr hwv⟩
    have hle : T.dist r w ≤ T.dist r (lca hT r u v) := hmax w hw_mem
    exact isAncestor_of_isAncestor_of_dist_le hT hwu (lca_isAncestor_left hT r u v) hle

/-- `lca hT r v x = x` if and only if `x` is an ancestor of `v` in `T`. -/
theorem lca_eq_right_iff {T : SimpleGraph V} (hT : T.IsTree) {r v x : V} :
    lca hT r v x = x ↔ hT.IsAncestor r x v := by
  constructor
  · intro h
    rw [← h]
    exact lca_isAncestor_left hT r v x
  · intro h
    exact hT.isAncestor_antisymm (lca_isAncestor_right hT r v x)
      ((isAncestor_lca_iff hT).mpr ⟨h, hT.isAncestor_refl r x⟩)

/-- The ancestor of `v` at depth `d` along the tree path from `r` to `v`. -/
noncomputable def ancestorAtDepth {T : SimpleGraph V} (hT : T.IsTree) (r v : V) (d : ℕ) : V :=
  (hT.uniquePath r v).getVert d

theorem ancestorAtDepth_isAncestor {T : SimpleGraph V} (hT : T.IsTree) (r v : V) (d : ℕ) :
    hT.IsAncestor r (ancestorAtDepth hT r v d) v :=
  (hT.uniquePath r v).getVert_mem_support d

theorem dist_ancestorAtDepth {T : SimpleGraph V} (hT : T.IsTree) {r v : V} {d : ℕ}
    (hd : d ≤ T.dist r v) :
    T.dist r (ancestorAtDepth hT r v d) = d := by
  have hanc := ancestorAtDepth_isAncestor hT r v d
  have happ := hT.uniquePath_append_of_mem_support hanc
  have hlen_v : (hT.uniquePath r v).length = T.dist r v := hT.uniquePath_length_eq_dist r v
  have hlen_a : (hT.uniquePath r (ancestorAtDepth hT r v d)).length =
      T.dist r (ancestorAtDepth hT r v d) := hT.uniquePath_length_eq_dist r _
  have hget_a : (hT.uniquePath r v).getVert (T.dist r (ancestorAtDepth hT r v d)) =
      ancestorAtDepth hT r v d := by
    rw [← happ, SimpleGraph.Walk.getVert_append]
    simp [hlen_a]
  have hnodup := (hT.uniquePath_isPath r v).support_nodup
  have hdist_le : T.dist r (ancestorAtDepth hT r v d) ≤ T.dist r v :=
    hT.vertexLength_le_of_isAncestor hanc
  have hsupp_len : (hT.uniquePath r v).support.length = T.dist r v + 1 := by
    rw [SimpleGraph.Walk.length_support, hlen_v]
  have hi1 : T.dist r (ancestorAtDepth hT r v d) < (hT.uniquePath r v).support.length := by omega
  have hi2 : d < (hT.uniquePath r v).support.length := by omega
  have heq_elem : (hT.uniquePath r v).support[T.dist r (ancestorAtDepth hT r v d)]'hi1 =
      (hT.uniquePath r v).support[d]'hi2 := by
    rw [getElem_support_eq_getVert, getElem_support_eq_getVert, hget_a]
    rfl
  exact (List.Nodup.getElem_inj_iff hnodup).mp heq_elem

/-- Given a strict ancestor `x` of `v` in `(T, r)`, `childToward hT r x v` is the unique child
of `x` lying on the tree path from `x` to `v`. -/
noncomputable def childToward {T : SimpleGraph V} (hT : T.IsTree) (r x v : V) : V :=
  ancestorAtDepth hT r v (T.dist r x + 1)

theorem isChild_childToward {T : SimpleGraph V} (hT : T.IsTree) {r x v : V}
    (hanc : hT.IsAncestor r x v) (hne : x ≠ v) :
    hT.IsChild r x (childToward hT r x v) := by
  have hlt : T.dist r x < T.dist r v := hT.vertexLength_lt_of_isAncestor_ne hanc hne
  have hlen_v : (hT.uniquePath r v).length = T.dist r v := hT.uniquePath_length_eq_dist r v
  have hget_x : (hT.uniquePath r v).getVert (T.dist r x) = x := by
    have happ := hT.uniquePath_append_of_mem_support hanc
    rw [← happ, SimpleGraph.Walk.getVert_append]
    simp [hT.uniquePath_length_eq_dist r x]
  have hadj : T.Adj x (childToward hT r x v) := by
    have := (hT.uniquePath r v).adj_getVert_succ (i := T.dist r x) (by omega)
    simpa [hget_x, childToward, ancestorAtDepth] using this
  have hdist : T.dist r (childToward hT r x v) = T.dist r x + 1 :=
    dist_ancestorAtDepth hT (by omega)
  exact (hT.isChild_iff_adj_and_dist_eq).mpr ⟨hadj, hdist⟩

theorem childToward_isAncestor {T : SimpleGraph V} (hT : T.IsTree) {r x v : V} :
    hT.IsAncestor r (childToward hT r x v) v :=
  ancestorAtDepth_isAncestor hT r v (T.dist r x + 1)

end ShortestPathTree


end Papers.arxiv_1001_0824

end
