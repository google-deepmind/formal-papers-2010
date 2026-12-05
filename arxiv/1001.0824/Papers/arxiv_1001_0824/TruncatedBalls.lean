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

public import Papers.arxiv_1001_0824.CompactOracles

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1: $\epsilon$-Truncated Balls, Clusters, Lemma 5.2, and Witness Cover

This module formalizes the graph-theoretic core of Section 5 of Khanna and Baswana
(`arXiv:1001.0824`, `main.tex:710-838`):

- Static and single-failure Thorup–Zwick balls and clusters (`tzBall`, `tzCluster`, `tzBallAvoid`,
  `tzClusterAvoid`).
- **Definition 5.1 (`\label{epsilon-truncated}`, `main.tex:749-756`)**: $\epsilon$-truncated
  avoiding balls (`truncBallAvoid`) and clusters (`truncClusterAvoid`), their inverse equivalence,
  and the exact double-counting identity (`sum_ncard_unionTruncCluster_eq`, `main.tex:761`).
- **Shortest-path closure (`main.tex:737-741`)**: the induced subgraph
  $\mathbf{G}_i(w, \epsilon)$ on $\bigcup_{x \in V} C^x(w, A_i, A_{i+1}, \epsilon)$ preserves
  exact avoiding shortest paths $\mathbf{P}(w, v, x)$ (`edistAvoid_clusterGraph_eq`,
  `edist_clusterGraph_eq_of_not_mem`).
- **Lemma 5.2 (`\label{x1_and_x2}`, `main.tex:776-815`)**: `lemma_x1_and_x2`.
- **Small witness set $S$ (Equation `\ref{for-S}`, `main.tex:768-773, 817-838`)**:
  `exists_small_witness_set` and `ncard_unionTruncBall_le`.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_1001_0824

section TruncatedBalls

variable {V : Type*}

/-! ### Balls, Clusters, and Definition 5.1 -/

/-- Static Thorup–Zwick ball $Ball(v, A, B) = \{w \in A \mid \delta(v, w) < \delta(v, B)\}$. -/
def tzBall (G : SimpleGraph V) (v : V) (A B : Set V) : Set V :=
  {w ∈ A | G.edist v w < edistToSet G v B}

/-- Static Thorup–Zwick cluster $C(w, A, B) = \{v \in V \mid w \in A \land \delta(v, w) <
\delta(v, B)\}$. -/
def tzCluster (G : SimpleGraph V) (w : V) (A B : Set V) : Set V :=
  {v : V | w ∈ tzBall G v A B}

/-- Single-failure ball $Ball^x(v, A, B) = \{w \in A \mid \delta(v, w, x) < \delta(v, B, x)\}$
(`main.tex:717-719`). -/
def tzBallAvoid (G : SimpleGraph V) (x v : V) (A B : Set V) : Set V :=
  {w ∈ A | edistAvoid G x v w < edistAvoidToSet G x v B}

/-- Single-failure cluster $C^x(w, A, B) = \{v \in V \mid w \in A \land \delta(v, w, x) <
\delta(v, B, x)\}$ (`main.tex:720-722`). -/
def tzClusterAvoid (G : SimpleGraph V) (x w : V) (A B : Set V) : Set V :=
  {v : V | w ∈ tzBallAvoid G x v A B}

/-- **Definition 5.1 (`\label{epsilon-truncated}`, `main.tex:749-756`)**: The $\epsilon$-truncated
avoiding ball $Ball^x(v, A, B, \epsilon) = \{w \in A \mid \delta(v, w, x) <
\frac{\delta(v, B, x)}{1+\epsilon}\}$, interpreted in $\mathbb{N}_\infty$ with
$\frac{\top}{1+\epsilon} = \top$. -/
def truncBallAvoid (G : SimpleGraph V) (x v : V) (A B : Set V) (ε : ℝ) : Set V :=
  {w ∈ A | edistAvoid G x v w ≠ ⊤ ∧
    ∀ dB : ℕ, edistAvoidToSet G x v B = (dB : ℕ∞) →
      ∀ dw : ℕ, edistAvoid G x v w = (dw : ℕ∞) → (1 + ε) * (dw : ℝ) < (dB : ℝ)}

/-- The $\epsilon$-truncated avoiding cluster $C^x(w, A, B, \epsilon) = \{v \in V \mid w \in
Ball^x(v, A, B, \epsilon)\}$. -/
def truncClusterAvoid (G : SimpleGraph V) (x w : V) (A B : Set V) (ε : ℝ) : Set V :=
  {v : V | w ∈ truncBallAvoid G x v A B ε}

/-- Union of $\epsilon$-truncated avoiding balls across all failed vertices:
$\bigcup_{x \in V} Ball^x(v, A, B, \epsilon)$. -/
def unionTruncBall (G : SimpleGraph V) (v : V) (A B : Set V) (ε : ℝ) : Set V :=
  ⋃ x : V, truncBallAvoid G x v A B ε

/-- Union of $\epsilon$-truncated avoiding clusters across all failed vertices:
$\bigcup_{x \in V} C^x(w, A, B, \epsilon)$. -/
def unionTruncCluster (G : SimpleGraph V) (w : V) (A B : Set V) (ε : ℝ) : Set V :=
  ⋃ x : V, truncClusterAvoid G x w A B ε

/-- Membership characterization for `tzBall`. -/
theorem mem_tzBall_iff {G : SimpleGraph V} {v w : V} {A B : Set V} :
    w ∈ tzBall G v A B ↔ w ∈ A ∧ G.edist v w < edistToSet G v B :=
  Iff.rfl

/-- Membership characterization for `tzBallAvoid`. -/
theorem mem_tzBallAvoid_iff {G : SimpleGraph V} {x v w : V} {A B : Set V} :
    w ∈ tzBallAvoid G x v A B ↔ w ∈ A ∧ edistAvoid G x v w < edistAvoidToSet G x v B :=
  Iff.rfl

/-- Membership characterization for `truncBallAvoid`. -/
theorem mem_truncBallAvoid_iff {G : SimpleGraph V} {x v w : V} {A B : Set V} {ε : ℝ} :
    w ∈ truncBallAvoid G x v A B ε ↔
      w ∈ A ∧ edistAvoid G x v w ≠ ⊤ ∧
      ∀ dB : ℕ, edistAvoidToSet G x v B = (dB : ℕ∞) →
        ∀ dw : ℕ, edistAvoid G x v w = (dw : ℕ∞) → (1 + ε) * (dw : ℝ) < (dB : ℝ) :=
  Iff.rfl

/-- Inverse relation between $\epsilon$-truncated avoiding clusters and balls (`main.tex:759`). -/
theorem mem_truncClusterAvoid_iff {G : SimpleGraph V} {x w v : V} {A B : Set V} {ε : ℝ} :
    v ∈ truncClusterAvoid G x w A B ε ↔ w ∈ truncBallAvoid G x v A B ε :=
  Iff.rfl

/-- Inverse relation between unions of $\epsilon$-truncated clusters and balls. -/
theorem mem_unionTruncCluster_iff {G : SimpleGraph V} {w v : V} {A B : Set V} {ε : ℝ} :
    v ∈ unionTruncCluster G w A B ε ↔ w ∈ unionTruncBall G v A B ε := by
  simp [unionTruncCluster, unionTruncBall, truncClusterAvoid]

/-- Membership in any single-failure truncated cluster implies membership in
`unionTruncCluster`. -/
theorem mem_unionTruncCluster_of_mem {G : SimpleGraph V} {x w v : V} {A B : Set V} {ε : ℝ}
    (h : v ∈ truncClusterAvoid G x w A B ε) : v ∈ unionTruncCluster G w A B ε :=
  Set.mem_iUnion.mpr ⟨x, h⟩

/-- Every $\epsilon$-truncated avoiding ball ($\epsilon \ge 0$) is contained in the untruncated
avoiding ball. -/
theorem truncBallAvoid_subset_tzBallAvoid {G : SimpleGraph V} {x v : V} {A B : Set V}
    {ε : ℝ} (hε : 0 ≤ ε) :
    truncBallAvoid G x v A B ε ⊆ tzBallAvoid G x v A B := by
  rintro w ⟨hwA, hwfin, hlt⟩
  refine ⟨hwA, ?_⟩
  obtain ⟨dw, hdw⟩ := ENat.ne_top_iff_exists.mp hwfin
  rw [← hdw]
  cases hB : edistAvoidToSet G x v B with
  | top => exact WithTop.coe_lt_top dw
  | coe dB =>
    have h1 := hlt dB hB dw hdw.symm
    have hdw0 : (0 : ℝ) ≤ (dw : ℝ) := Nat.cast_nonneg dw
    have hlt_r : (dw : ℝ) < (dB : ℝ) := by nlinarith
    exact_mod_cast (by exact_mod_cast hlt_r : dw < dB)

/-- Every vertex in `unionTruncBall` belongs to `A`. -/
theorem unionTruncBall_subset {G : SimpleGraph V} {v : V} {A B : Set V} {ε : ℝ} :
    unionTruncBall G v A B ε ⊆ A := by
  intro w hw
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hw
  exact hx.1

/-- Exact double-counting identity (`main.tex:761`):
$\sum_{w \in A} |\bigcup_{x \in V} C^x(w, A, B, \epsilon)| =
\sum_{v \in V} |\bigcup_{x \in V} Ball^x(v, A, B, \epsilon)|$. -/
theorem sum_ncard_unionTruncCluster_eq [Fintype V] (G : SimpleGraph V) (A B : Set V) (ε : ℝ) :
    ∑ w ∈ (Set.toFinite A).toFinset, (unionTruncCluster G w A B ε).ncard =
      ∑ v : V, (unionTruncBall G v A B ε).ncard := by
  classical
  have hL : ∀ w : V, (unionTruncCluster G w A B ε).ncard =
      ∑ v : V, if v ∈ unionTruncCluster G w A B ε then 1 else 0 := by
    intro w
    rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext v
    simp
  have hR : ∀ v : V, (unionTruncBall G v A B ε).ncard =
      ∑ w ∈ (Set.toFinite A).toFinset, if w ∈ unionTruncBall G v A B ε then 1 else 0 := by
    intro v
    rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext w
    simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Set.mem_toFinset]
    exact ⟨fun hw ↦ ⟨unionTruncBall_subset hw, hw⟩, fun hw ↦ hw.2⟩
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [mem_unionTruncCluster_iff]

/-! ### Shortest-Path Closure of the Cluster Subgraph $\mathbf{G}_i(w, \epsilon)$ -/

/-- The induced subgraph $\mathbf{G}_i(w, \epsilon)$ on $\bigcup_{x \in V} C^x(w, A, B, \epsilon)$
(`main.tex:737-741, 858-860`). -/
abbrev clusterGraph (G : SimpleGraph V) (w : V) (A B : Set V) (ε : ℝ) :
    SimpleGraph (unionTruncCluster G w A B ε) :=
  G.induce (unionTruncCluster G w A B ε)

/-- Every vertex on an avoiding shortest walk from `w` to `v ∈ C^x(w, A, B, ε)` also belongs to
`C^x(w, A, B, ε)` (`main.tex:738-741`). -/
theorem mem_truncClusterAvoid_of_mem_shortest_walk {G : SimpleGraph V} {x w v y : V}
    {A B : Set V} {ε : ℝ} (hε : 0 ≤ ε)
    (hv : v ∈ truncClusterAvoid G x w A B ε)
    {p : G.Walk w v} (hpx : x ∉ p.support) (hplen : (p.length : ℕ∞) = edistAvoid G x w v)
    (hy : y ∈ p.support) :
    y ∈ truncClusterAvoid G x w A B ε := by
  classical
  let p1 := p.takeUntil y hy
  let p2 := p.dropUntil y hy
  have hspec := congrArg SimpleGraph.Walk.length (p.take_spec hy)
  rw [SimpleGraph.Walk.length_append] at hspec
  have hp1x : x ∉ p1.support := fun h ↦
    hpx (SimpleGraph.Walk.support_takeUntil_subset_support p hy h)
  have hp2x : x ∉ p2.support := fun h ↦
    hpx (SimpleGraph.Walk.support_dropUntil_subset_support p hy h)
  have hwy_le : edistAvoid G x y w ≤ (p1.length : ℕ∞) := by
    rw [edistAvoid_comm]; exact edistAvoid_le p1 hp1x
  have hvy_le : edistAvoid G x v y ≤ (p2.length : ℕ∞) := by
    rw [edistAvoid_comm]; exact edistAvoid_le p2 hp2x
  have hwy_fin : edistAvoid G x y w ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hwy_le
  refine ⟨hv.1, hwy_fin, fun dBy hdBy dy hdy ↦ ?_⟩
  have htri : edistAvoidToSet G x v B ≤ edistAvoid G x v y + edistAvoidToSet G x y B :=
    edistAvoidToSet_triangle G x v y B
  rw [hdBy] at htri
  have hBv_le : edistAvoidToSet G x v B ≤ ((p2.length + dBy : ℕ) : ℕ∞) :=
    htri.trans (by rw [Nat.cast_add]; exact add_le_add hvy_le le_rfl)
  have hBv_fin : edistAvoidToSet G x v B ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hBv_le
  obtain ⟨dBv, hdBv⟩ := ENat.ne_top_iff_exists.mp hBv_fin
  have hdBv_le : dBv ≤ p2.length + dBy := by
    rw [← hdBv] at hBv_le; exact_mod_cast hBv_le
  have hv_lt := hv.2.2 dBv hdBv.symm p.length (by rw [edistAvoid_comm, hplen])
  have hdy_le : dy ≤ p1.length := by rw [hdy] at hwy_le; exact_mod_cast hwy_le
  have hdy_r : (dy : ℝ) ≤ (p1.length : ℝ) := by exact_mod_cast hdy_le
  have hp_r : (p.length : ℝ) = (p1.length : ℝ) + (p2.length : ℝ) := by exact_mod_cast hspec.symm
  have hdBv_r : (dBv : ℝ) ≤ (p2.length : ℝ) + (dBy : ℝ) := by exact_mod_cast hdBv_le
  have hp2_0 : (0 : ℝ) ≤ (p2.length : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem adj_of_induce_c {G : SimpleGraph V} {U : Set V} {a b : U}
    (h : (G.induce U).Adj a b) : G.Adj a.1 b.1 :=
  h

private theorem induce_adj_of_c {G : SimpleGraph V} {U : Set V} {a b : U}
    (h : G.Adj a.1 b.1) : (G.induce U).Adj a b :=
  h

/-- Lift a walk in an induced subgraph `G.induce U` back to a walk in `G`. -/
private def liftIndWalk {G : SimpleGraph V} {U : Set V} :
    ∀ {a b : U}, (G.induce U).Walk a b → G.Walk a.1 b.1
  | _, _, .nil => SimpleGraph.Walk.nil
  | _, _, .cons hab q => SimpleGraph.Walk.cons (adj_of_induce_c hab) (liftIndWalk q)

private theorem liftIndWalk_support {G : SimpleGraph V} {U : Set V} :
    ∀ {a b : U} (q : (G.induce U).Walk a b), (liftIndWalk q).support = q.support.map Subtype.val
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
    dsimp only [liftIndWalk]
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons]
    congr 1; exact liftIndWalk_support q

private theorem liftIndWalk_length {G : SimpleGraph V} {U : Set V} :
    ∀ {a b : U} (q : (G.induce U).Walk a b), (liftIndWalk q).length = q.length
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
    dsimp only [liftIndWalk]
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
    congr 1; exact liftIndWalk_length q

/-- Project a walk in `G` whose support lies inside `U` into `G.induce U`. -/
private def projIndWalk {G : SimpleGraph V} {U : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hsub : ∀ y ∈ p.support, y ∈ U),
      (G.induce U).Walk ⟨a, hsub a p.start_mem_support⟩ ⟨b, hsub b p.end_mem_support⟩
  | _, _, .nil, _ => SimpleGraph.Walk.nil
  | a, _, .cons (v := m) hab q, hsub =>
    SimpleGraph.Walk.cons
      (induce_adj_of_c (U := U)
        (a := ⟨a, hsub a (SimpleGraph.Walk.cons hab q).start_mem_support⟩)
        (b := ⟨m, hsub m (by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ q.start_mem_support)⟩) hab)
      (projIndWalk q (fun y hy ↦ hsub y (by
        rw [SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ hy)))

private theorem projIndWalk_support {G : SimpleGraph V} {U : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hsub : ∀ y ∈ p.support, y ∈ U),
      (projIndWalk p hsub).support.map Subtype.val = p.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hsub => by
    dsimp only [projIndWalk]
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons]
    congr 1
    exact projIndWalk_support q _

private theorem projIndWalk_length {G : SimpleGraph V} {U : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hsub : ∀ y ∈ p.support, y ∈ U),
      (projIndWalk p hsub).length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hsub => by
    dsimp only [projIndWalk]
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons]
    congr 1
    exact projIndWalk_length q _

/-- Avoiding distance in `clusterGraph G w A B ε` is always at least avoiding distance in `G`. -/
theorem edistAvoid_le_clusterGraph {G : SimpleGraph V} {w : V} {A B : Set V} {ε : ℝ}
    {x u v : unionTruncCluster G w A B ε} :
    edistAvoid G x.1 u.1 v.1 ≤ edistAvoid (clusterGraph G w A B ε) x u v := by
  refine le_edistAvoid fun q hqx ↦ ?_
  have hqxG : x.1 ∉ (liftIndWalk q).support := by
    rw [liftIndWalk_support]
    intro hmem; obtain ⟨y, hyq, hyx⟩ := List.mem_map.mp hmem
    exact hqx ((Subtype.ext hyx : y = x) ▸ hyq)
  simpa [liftIndWalk_length] using edistAvoid_le (liftIndWalk q) hqxG

/-- When `x ∉ unionTruncCluster G w A B ε`, static distance in `clusterGraph G w A B ε` is at
least avoiding distance in `G`. -/
theorem edistAvoid_le_edist_clusterGraph {G : SimpleGraph V} {w x : V} {A B : Set V} {ε : ℝ}
    (hx : x ∉ unionTruncCluster G w A B ε) {u v : unionTruncCluster G w A B ε} :
    edistAvoid G x u.1 v.1 ≤ (clusterGraph G w A B ε).edist u v := by
  refine le_iInf fun q ↦ ?_
  have hqxG : x ∉ (liftIndWalk q).support := by
    rw [liftIndWalk_support]
    intro hmem; obtain ⟨y, _, hyx⟩ := List.mem_map.mp hmem
    exact hx (hyx ▸ y.2)
  simpa [liftIndWalk_length] using edistAvoid_le (liftIndWalk q) hqxG

/-- Exact shortest-path preservation in `clusterGraph G w A B ε` when `x` lies inside the cluster
union (`main.tex:737-741`). -/
theorem edistAvoid_clusterGraph_eq [Finite V] {G : SimpleGraph V} {x w v : V}
    {A B : Set V} {ε : ℝ} (hε : 0 ≤ ε)
    (hv : v ∈ truncClusterAvoid G x w A B ε)
    (hwU : w ∈ unionTruncCluster G w A B ε) (hvU : v ∈ unionTruncCluster G w A B ε)
    (hxU : x ∈ unionTruncCluster G w A B ε) :
    edistAvoid (clusterGraph G w A B ε) ⟨x, hxU⟩ ⟨w, hwU⟩ ⟨v, hvU⟩ = edistAvoid G x w v := by
  refine le_antisymm ?_
    (edistAvoid_le_clusterGraph (x := ⟨x, hxU⟩) (u := ⟨w, hwU⟩) (v := ⟨v, hvU⟩))
  have hfin : edistAvoid G x w v ≠ ⊤ := by rw [edistAvoid_comm]; exact hv.2.1
  obtain ⟨p, hpx, hplen⟩ := exists_path_length_eq_edistAvoid hfin
  have hsub : ∀ y ∈ p.1.support, y ∈ unionTruncCluster G w A B ε := fun y hy ↦
    Set.mem_iUnion.mpr ⟨x, mem_truncClusterAvoid_of_mem_shortest_walk hε hv hpx hplen hy⟩
  let q := projIndWalk p.1 hsub
  have hqx : (⟨x, hxU⟩ : unionTruncCluster G w A B ε) ∉ q.support := by
    intro hmem
    apply hpx
    rw [← projIndWalk_support p.1 hsub]
    exact List.mem_map.mpr ⟨⟨x, hxU⟩, hmem, rfl⟩
  have h1 := edistAvoid_le q hqx
  rwa [projIndWalk_length, hplen] at h1

/-- Exact shortest-path preservation in `clusterGraph G w A B ε` when `x` lies outside the cluster
union: the static distance in `clusterGraph` equals `edistAvoid G x w v`. -/
theorem edist_clusterGraph_eq_of_not_mem [Finite V] {G : SimpleGraph V} {x w v : V}
    {A B : Set V} {ε : ℝ} (hε : 0 ≤ ε)
    (hv : v ∈ truncClusterAvoid G x w A B ε)
    (hwU : w ∈ unionTruncCluster G w A B ε) (hvU : v ∈ unionTruncCluster G w A B ε)
    (hxU : x ∉ unionTruncCluster G w A B ε) :
    (clusterGraph G w A B ε).edist ⟨w, hwU⟩ ⟨v, hvU⟩ = edistAvoid G x w v := by
  refine le_antisymm ?_
    (edistAvoid_le_edist_clusterGraph hxU (u := ⟨w, hwU⟩) (v := ⟨v, hvU⟩))
  have hfin : edistAvoid G x w v ≠ ⊤ := by rw [edistAvoid_comm]; exact hv.2.1
  obtain ⟨p, hpx, hplen⟩ := exists_path_length_eq_edistAvoid hfin
  have hsub : ∀ y ∈ p.1.support, y ∈ unionTruncCluster G w A B ε := fun y hy ↦
    Set.mem_iUnion.mpr ⟨x, mem_truncClusterAvoid_of_mem_shortest_walk hε hv hpx hplen hy⟩
  let q := projIndWalk p.1 hsub
  have h1 := (clusterGraph G w A B ε).edist_le q
  rwa [projIndWalk_length, hplen] at h1

/-! ### Lemma 5.2 (`\label{x1_and_x2}`, `main.tex:776-815`) -/

/-- Support indexing matches `Walk.getVert`. -/
private theorem getElem_support_eq_getVert_c {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (i : ℕ) (hi : i < p.support.length),
      p.support[i]'hi = p.getVert i
  | _, _, .nil, 0, _ => rfl
  | _, _, .nil, _ + 1, hi => by simp at hi
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ q, i + 1, hi => getElem_support_eq_getVert_c q i (by simpa using hi)

/-- On any simple path `P : G.Path v u`, if `i₁ < i₂ ≤ P.1.length`, then `P.1.getVert i₁` does
not appear on the suffix `P.1.dropUntil (P.1.getVert i₂)`. -/
private theorem notMem_support_dropUntil_getVert [DecidableEq V] {G : SimpleGraph V} {v u : V}
    (P : G.Path v u) {i₁ i₂ : ℕ} (hi₁₂ : i₁ < i₂) (hi₂ : i₂ ≤ P.1.length) :
    P.1.getVert i₁ ∉
      (P.1.dropUntil (P.1.getVert i₂) (P.1.getVert_mem_support i₂)).support := by
  have hx₂ : P.1.getVert i₂ ∈ P.1.support := P.1.getVert_mem_support i₂
  let q1 := P.1.takeUntil (P.1.getVert i₂) hx₂
  let q2 := P.1.dropUntil (P.1.getVert i₂) hx₂
  have hspec : q1.append q2 = P.1 := P.1.take_spec hx₂
  have hlen_sum : q1.length + q2.length = P.1.length := by
    have := congrArg SimpleGraph.Walk.length hspec
    rwa [SimpleGraph.Walk.length_append] at this
  have hq1_len : q1.length = i₂ := by
    have hget : P.1.getVert q1.length = P.1.getVert i₂ := by
      have h1 := congrArg (fun r ↦ r.getVert q1.length) hspec.symm
      rw [SimpleGraph.Walk.getVert_append] at h1
      simpa [q1] using h1
    have hnd := P.2.support_nodup
    have hsupp_len : P.1.support.length = P.1.length + 1 := SimpleGraph.Walk.length_support P.1
    have h1 : q1.length < P.1.support.length := by omega
    have h2 : i₂ < P.1.support.length := by omega
    have heq : P.1.support[q1.length]'h1 = P.1.support[i₂]'h2 := by
      rw [getElem_support_eq_getVert_c, getElem_support_eq_getVert_c, hget]
    exact (List.Nodup.getElem_inj_iff hnd).mp heq
  have hne : P.1.getVert i₁ ≠ P.1.getVert i₂ := by
    intro h
    have hnd := P.2.support_nodup
    have hsupp_len : P.1.support.length = P.1.length + 1 := SimpleGraph.Walk.length_support P.1
    have h1 : i₁ < P.1.support.length := by omega
    have h2 : i₂ < P.1.support.length := by omega
    have heq : P.1.support[i₁]'h1 = P.1.support[i₂]'h2 := by
      rw [getElem_support_eq_getVert_c, getElem_support_eq_getVert_c, h]
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  have hmem_q1 : P.1.getVert i₁ ∈ q1.support := by
    have hget : P.1.getVert i₁ = q1.getVert i₁ := by
      have h1 := congrArg (fun r ↦ r.getVert i₁) hspec.symm
      rw [SimpleGraph.Walk.getVert_append] at h1
      simpa [hq1_len, hi₁₂] using h1
    rw [hget]
    exact q1.getVert_mem_support i₁
  have hsupp_eq : P.1.support = q1.support ++ q2.support.tail := by
    have := congrArg SimpleGraph.Walk.support hspec
    rw [SimpleGraph.Walk.support_append] at this
    exact this.symm
  have hnd_app := P.2.support_nodup
  rw [hsupp_eq, List.nodup_append] at hnd_app
  intro hmem_q2
  have hcases : P.1.getVert i₁ = P.1.getVert i₂ ∨ P.1.getVert i₁ ∈ q2.support.tail := by
    have hmem_split : ∀ {a b : V} (r : G.Walk a b) {z : V},
        z ∈ r.support → z = a ∨ z ∈ r.support.tail := by
      intro a b r z hz
      cases r with
      | nil =>
        rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact Or.inl hz
      | cons _ r' =>
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with h1 | h2
        · exact Or.inl h1
        · right; simpa [SimpleGraph.Walk.support_cons] using h2
    exact hmem_split q2 hmem_q2
  rcases hcases with h1 | h2
  · exact hne h1
  · exact hnd_app.2.2 _ hmem_q1 _ h2 rfl

/-- **Lemma 5.2 (`\label{x1_and_x2}`, `main.tex:776-815`)**: Let $v \in V$, let $u \in B$ be a
nearest vertex to $v$ in $B$ (`G.edist v u = edistToSet G v B`), and let $P$ be a shortest path
from $v$ to $u$. If $x_1 = P(i_1)$ and $x_2 = P(i_2)$ with $i_1 \le i_2 \le |P|$ satisfy
$\delta(v, B, x_1) \le (1 + \epsilon) \delta(v, B, x_2)$, then
$Ball^{x_1}(v, A, B, \epsilon) \subseteq Ball(v, A, B) \cup Ball^{x_2}(v, A, B)$. -/
theorem lemma_x1_and_x2 [Finite V] {G : SimpleGraph V} {A B : Set V} {v u x₁ x₂ : V}
    {ε : ℝ} (hε : 0 < ε)
    (huB : u ∈ B) (hu_near : G.edist v u = edistToSet G v B)
    (P : G.Path v u) (hP_short : (P.1.length : ℕ∞) = G.edist v u)
    {i₁ i₂ : ℕ} (hi₁₂ : i₁ ≤ i₂) (hi₂ : i₂ ≤ P.1.length)
    (hx₁ : x₁ = P.1.getVert i₁) (hx₂ : x₂ = P.1.getVert i₂)
    (hval : ∀ d₂ : ℕ, edistAvoidToSet G x₂ v B = (d₂ : ℕ∞) →
      ∃ d₁ : ℕ, edistAvoidToSet G x₁ v B = (d₁ : ℕ∞) ∧
        (d₁ : ℝ) ≤ (1 + ε) * (d₂ : ℝ)) :
    truncBallAvoid G x₁ v A B ε ⊆ tzBall G v A B ∪ tzBallAvoid G x₂ v A B := by
  classical
  intro w hw
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  obtain ⟨hnot_stat, hnot_x2⟩ := hnot
  have hwA : w ∈ A := hw.1
  have hstat_ge : G.edist v u ≤ G.edist v w := by
    rw [hu_near]
    by_contra hlt
    exact hnot_stat ⟨hwA, not_le.mp hlt⟩
  have hx2_ge : edistAvoidToSet G x₂ v B ≤ edistAvoid G x₂ v w := by
    by_contra hlt
    exact hnot_x2 ⟨hwA, not_le.mp hlt⟩
  obtain ⟨q, hqx1, hqlen⟩ := exists_path_length_eq_edistAvoid hw.2.1
  by_cases hx2_on : x₂ ∈ q.1.support
  · -- Case 1 (`main.tex:792-808`): `x₂` lies on the avoiding shortest path `q = P(v, w, x₁)`.
    have hx12_ne : x₁ ≠ x₂ := fun h ↦ hqx1 (h ▸ hx2_on)
    have hi₁₂_lt : i₁ < i₂ := lt_of_le_of_ne hi₁₂ fun h ↦ hx12_ne (by rw [hx₁, hx₂, h])
    have hx2_P : x₂ ∈ P.1.support := hx₂ ▸ P.1.getVert_mem_support i₂
    let P1 := P.1.takeUntil x₂ hx2_P
    let P2 := P.1.dropUntil x₂ hx2_P
    have hP_len_sum : P1.length + P2.length = P.1.length := by
      have := congrArg SimpleGraph.Walk.length (P.1.take_spec hx2_P)
      rwa [SimpleGraph.Walk.length_append] at this
    have hP2_av : x₁ ∉ P2.support := by
      subst hx₁ hx₂
      exact notMem_support_dropUntil_getVert P hi₁₂_lt hi₂
    -- `δ(v, x₂) + δ(x₂, u) = δ(v, u) ≤ δ(v, w) ≤ δ(v, x₂) + δ(x₂, w)`, so `δ(x₂, u) ≤ δ(x₂, w)`.
    have hP1_ge : G.edist v x₂ ≤ (P1.length : ℕ∞) := G.edist_le P1
    have hP2_ge : G.edist x₂ u ≤ (P2.length : ℕ∞) := G.edist_le P2
    have hP2_eq : G.edist x₂ u = (P2.length : ℕ∞) := by
      refine le_antisymm hP2_ge ?_
      have htri := G.edist_triangle (u := v) (v := x₂) (w := u)
      have h1 : (P1.length : ℕ∞) + (P2.length : ℕ∞) ≤ (P1.length : ℕ∞) + G.edist x₂ u := by
        calc
          (P1.length : ℕ∞) + (P2.length : ℕ∞) = (P.1.length : ℕ∞) := by
            rw [← Nat.cast_add, hP_len_sum]
          _ = G.edist v u := hP_short
          _ ≤ G.edist v x₂ + G.edist x₂ u := htri
          _ ≤ (P1.length : ℕ∞) + G.edist x₂ u := add_le_add hP1_ge le_rfl
      cases h : G.edist x₂ u with
      | top => simp
      | coe d =>
        rw [h] at h1
        have : P1.length + P2.length ≤ P1.length + d := by exact_mod_cast h1
        exact_mod_cast (by omega : P2.length ≤ d)
    have hx2u_le_x2w : (P2.length : ℕ∞) ≤ edistAvoid G x₁ x₂ w := by
      have hle_stat : (P2.length : ℕ∞) ≤ G.edist x₂ w := by
        have h1 : (P1.length : ℕ∞) + (P2.length : ℕ∞) ≤ (P1.length : ℕ∞) + G.edist x₂ w := by
          calc
            (P1.length : ℕ∞) + (P2.length : ℕ∞) = G.edist v u := by
              rw [← Nat.cast_add, hP_len_sum, hP_short]
            _ ≤ G.edist v w := hstat_ge
            _ ≤ G.edist v x₂ + G.edist x₂ w := G.edist_triangle
            _ ≤ (P1.length : ℕ∞) + G.edist x₂ w := add_le_add hP1_ge le_rfl
        cases h : G.edist x₂ w with
        | top => simp
        | coe d =>
          rw [h] at h1
          have : P1.length + P2.length ≤ P1.length + d := by exact_mod_cast h1
          exact_mod_cast (by omega : P2.length ≤ d)
      exact hle_stat.trans (edist_le_edistAvoid G x₁ x₂ w)
    have hcase1 : edistAvoid G x₁ x₂ u ≤ edistAvoid G x₁ x₂ w :=
      (edistAvoid_le P2 hP2_av).trans hx2u_le_x2w
    -- Split `q` at `x₂`: `δ(v, B, x₁) ≤ δ(v, u, x₁) ≤ δ(v, x₂, x₁) + δ(x₂, w, x₁) ≤ q.length`.
    let q1 := q.1.takeUntil x₂ hx2_on
    let q2 := q.1.dropUntil x₂ hx2_on
    have hq_len_sum : q1.length + q2.length = q.1.length := by
      have := congrArg SimpleGraph.Walk.length (q.1.take_spec hx2_on)
      rwa [SimpleGraph.Walk.length_append] at this
    have hq1_av : x₁ ∉ q1.support := fun h ↦
      hqx1 (SimpleGraph.Walk.support_takeUntil_subset_support q.1 hx2_on h)
    have hq2_av : x₁ ∉ q2.support := fun h ↦
      hqx1 (SimpleGraph.Walk.support_dropUntil_subset_support q.1 hx2_on h)
    have hB_le_q : edistAvoidToSet G x₁ v B ≤ (q.1.length : ℕ∞) := by
      calc
        edistAvoidToSet G x₁ v B ≤ edistAvoid G x₁ v u := edistAvoidToSet_le_of_mem huB
        _ ≤ edistAvoid G x₁ v x₂ + edistAvoid G x₁ x₂ u := edistAvoid_triangle G x₁ v x₂ u
        _ ≤ edistAvoid G x₁ v x₂ + edistAvoid G x₁ x₂ w := add_le_add le_rfl hcase1
        _ ≤ (q1.length : ℕ∞) + (q2.length : ℕ∞) :=
            add_le_add (edistAvoid_le q1 hq1_av) (edistAvoid_le q2 hq2_av)
        _ = (q.1.length : ℕ∞) := by rw [← Nat.cast_add, hq_len_sum]
    have hB_fin : edistAvoidToSet G x₁ v B ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hB_le_q
    obtain ⟨d₁, hd₁⟩ := ENat.ne_top_iff_exists.mp hB_fin
    have hd1_le : d₁ ≤ q.1.length := by rw [← hd₁] at hB_le_q; exact_mod_cast hB_le_q
    have hlt := hw.2.2 d₁ hd₁.symm q.1.length hqlen.symm
    have hd1_r : (d₁ : ℝ) ≤ (q.1.length : ℝ) := by exact_mod_cast hd1_le
    have hq0 : (0 : ℝ) ≤ (q.1.length : ℝ) := Nat.cast_nonneg _
    nlinarith
  · -- Case 2 (`main.tex:809-814`): `x₂` does not lie on `q = P(v, w, x₁)`.
    have hle_x2 : edistAvoidToSet G x₂ v B ≤ (q.1.length : ℕ∞) :=
      hx2_ge.trans (edistAvoid_le q.1 hx2_on)
    have hB2_fin : edistAvoidToSet G x₂ v B ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle_x2
    obtain ⟨d₂, hd₂⟩ := ENat.ne_top_iff_exists.mp hB2_fin
    have hd2_le : d₂ ≤ q.1.length := by rw [← hd₂] at hle_x2; exact_mod_cast hle_x2
    obtain ⟨d₁, hd₁, hd12⟩ := hval d₂ hd₂.symm
    have hlt := hw.2.2 d₁ hd₁ q.1.length hqlen.symm
    have hd2_r : (d₂ : ℝ) ≤ (q.1.length : ℝ) := by exact_mod_cast hd2_le
    nlinarith

/-! ### Small Witness Set $S$ (Equation `\ref{for-S}`, `main.tex:768-773, 817-838`) -/

/-- **Equation `\ref{for-S}` (`main.tex:768-773, 817-838`)**: For any vertex $v \in V$, sets
$A, B \subseteq V$, and $\epsilon > 0$, there exists a small witness set $S \subseteq V$ of size
$|S| \le \lfloor \frac{\ln n}{\ln(1+\epsilon)} \rfloor + 2$ covering every $\epsilon$-truncated
avoiding ball:
$\bigcup_{x \in V} Ball^x(v, A, B, \epsilon) \subseteq
\bigl(\bigcup_{x \in S} Ball^x(v, A, B)\bigr) \cup Ball(v, A, B)$. -/
theorem exists_small_witness_set [Fintype V] (G : SimpleGraph V) (v : V) (A B : Set V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset V,
      S.card ≤ Nat.floor (Real.log (Fintype.card V : ℝ) / Real.log (1 + ε)) + 2 ∧
      unionTruncBall G v A B ε ⊆
        (⋃ x ∈ (S : Set V), tzBallAvoid G x v A B) ∪ tzBall G v A B := by
  classical
  by_cases hB_top : edistToSet G v B = ⊤
  · -- When `B` is unreachable from `v`, every avoiding ball is contained in `tzBall G v A B`.
    refine ⟨∅, by simp, fun w hw ↦ Or.inr ?_⟩
    obtain ⟨x, hwx⟩ := Set.mem_iUnion.mp hw
    refine ⟨hwx.1, ?_⟩
    rw [hB_top]
    have hfin : G.edist v w ≠ ⊤ :=
      ne_top_of_le_ne_top hwx.2.1 (edist_le_edistAvoid G x v w)
    exact lt_top_iff_ne_top.mpr hfin
  · -- `B` is reachable from `v`: pick a nearest `u ∈ B` and a shortest path `P : G.Path v u`.
    let Bf : Finset V := (Set.toFinite B).toFinset
    have hBne : Bf.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
      have hBe : B = ∅ := by
        ext b; simp only [Set.mem_empty_iff_false, iff_false]
        intro hb; exact Finset.notMem_empty b (he ▸ (Set.toFinite B).mem_toFinset.mpr hb)
      rw [hBe, edistToSet_empty] at hB_top
      exact hB_top rfl
    obtain ⟨u, huBf, humin⟩ := Bf.exists_min_image (fun b ↦ G.edist v b) hBne
    have huB : u ∈ B := (Set.toFinite B).mem_toFinset.mp huBf
    have hu_near : G.edist v u = edistToSet G v B :=
      le_antisymm (le_edistToSet fun b hb ↦ humin b ((Set.toFinite B).mem_toFinset.mpr hb))
        (edistToSet_le_of_mem huB)
    have hreach_u : G.Reachable v u := by
      rw [← SimpleGraph.edist_ne_top_iff_reachable, hu_near]; exact hB_top
    obtain ⟨P, hPw⟩ := exists_path_walkWeight_eq_wdist (fun _ _ ↦ (1 : NNReal)) hreach_u
    have hP_short : (P.1.length : ℕ∞) = G.edist v u := by
      rw [walkWeight_one, ← toENNReal_edist_eq_wdist_one] at hPw
      exact ENat.toENNReal_inj.mp (by simpa using hPw)
    -- Partition indices `j ∈ {1, ..., P.1.length}` into `J_top` (`δ(v, B, x_j) = ⊤`) and `J_fin`.
    let idxs : Finset ℕ := (Finset.range P.1.length).image (· + 1)
    let Jtop : Finset ℕ := idxs.filter fun j ↦ edistAvoidToSet G (P.1.getVert j) v B = ⊤
    let S_top : Finset V :=
      if hne : Jtop.Nonempty then {P.1.getVert (Jtop.max' hne)} else ∅
    have hStop_card : S_top.card ≤ 1 := by
      dsimp only [S_top]; split_ifs <;> simp
    let cutoff : ℕ := if hne : Jtop.Nonempty then Jtop.max' hne else 0
    let Jfin : Finset ℕ := idxs.filter fun j ↦ cutoff < j
    have hJfin_fin : ∀ j ∈ Jfin, edistAvoidToSet G (P.1.getVert j) v B ≠ ⊤ := by
      intro j hj htop
      obtain ⟨hj_idx, hj_gt⟩ := Finset.mem_filter.mp hj
      have hj_top : j ∈ Jtop := Finset.mem_filter.mpr ⟨hj_idx, htop⟩
      have hne : Jtop.Nonempty := ⟨j, hj_top⟩
      have hle : j ≤ Jtop.max' hne := Finset.le_max' Jtop j hj_top
      have hcut : cutoff = Jtop.max' hne := by simp only [cutoff, hne, ↓reduceDIte]
      omega
    -- Bucket each `j ∈ Jfin` by `⌊log (val j) / log (1 + ε)⌋` and pick the MAXIMUM index in each.
    have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
    let val : ℕ → ℕ := fun j ↦ (edistAvoidToSet G (P.1.getVert j) v B).toNat
    have hval_bounds : ∀ j ∈ Jfin,
        edistAvoidToSet G (P.1.getVert j) v B = (val j : ℕ∞) ∧
        1 ≤ val j ∧ val j ≤ Fintype.card V := by
      intro j hj
      have hfin := hJfin_fin j hj
      obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfin
      have hveq : val j = d := by simp [val, ← hd]
      have hj_idx := (Finset.mem_filter.mp hj).1
      obtain ⟨m, hm_lt, rfl⟩ := Finset.mem_image.mp hj_idx
      have hP_pos : 0 < P.1.length := by
        have := Finset.mem_range.mp hm_lt; omega
      have hv_not_B : v ∉ B := by
        intro hvB
        have h0 : edistToSet G v B = 0 :=
          le_antisymm ((edistToSet_le_of_mem hvB).trans (by simp)) zero_le
        rw [h0] at hu_near
        rw [hu_near] at hP_short
        have : P.1.length = 0 := by exact_mod_cast hP_short
        omega
      -- Realize `d` by a shortest path from `v` to some `b ∈ B` avoiding `P.1.getVert (m + 1)`.
      obtain ⟨b, hbBf, hbmin⟩ := Bf.exists_min_image
        (fun b ↦ edistAvoid G (P.1.getVert (m + 1)) v b) hBne
      have hbB : b ∈ B := (Set.toFinite B).mem_toFinset.mp hbBf
      have hbeq : edistAvoid G (P.1.getVert (m + 1)) v b = (d : ℕ∞) := by
        rw [hd]
        refine le_antisymm ?_ (edistAvoidToSet_le_of_mem hbB)
        exact le_edistAvoidToSet fun b' hb' ↦ hbmin b' ((Set.toFinite B).mem_toFinset.mpr hb')
      obtain ⟨q, _, hqlen⟩ :=
        exists_path_length_eq_edistAvoid (by rw [hbeq]; exact ENat.natCast_ne_top d)
      have hqlen_d : q.1.length = d := by rw [hbeq] at hqlen; exact_mod_cast hqlen
      have hd_pos : 1 ≤ d := by
        rw [← hqlen_d]
        cases hq : q.1 with
        | nil => exact (hv_not_B hbB).elim
        | cons _ _ => simp
      have hd_le : d ≤ Fintype.card V := by
        have hnd := q.2.support_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support, hqlen_d] at hnd; omega
      exact ⟨by rw [hveq, hd], by omega, by omega⟩
    let bucket : ℕ → ℕ := fun j ↦ Nat.floor (Real.log (val j : ℝ) / Real.log (1 + ε))
    let Bimg : Finset ℕ := Jfin.image bucket
    have hBimg_sub :
        Bimg ⊆ Finset.range (Nat.floor (Real.log (Fintype.card V : ℝ) / Real.log (1 + ε)) + 1) := by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      rw [Finset.mem_range, Nat.lt_succ_iff]
      refine Nat.floor_mono (div_le_div_of_nonneg_right ?_ hlog_pos.le)
      exact Real.log_le_log (by exact_mod_cast (hval_bounds j hj).2.1)
        (by exact_mod_cast (hval_bounds j hj).2.2)
    have hrep_ex : ∀ b ∈ Bimg, ∃ j ∈ Jfin, bucket j = b ∧ ∀ m ∈ Jfin, bucket m = b → m ≤ j := by
      intro b hb
      let F := Jfin.filter fun j ↦ bucket j = b
      have hFne : F.Nonempty := by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
      obtain ⟨j, hjF, hjmax⟩ := F.exists_max_image id hFne
      exact ⟨j, (Finset.mem_filter.mp hjF).1, (Finset.mem_filter.mp hjF).2,
        fun m hm hbm ↦ hjmax m (Finset.mem_filter.mpr ⟨hm, hbm⟩)⟩
    let S_fin : Finset V :=
      Bimg.attach.image fun b ↦ P.1.getVert (Classical.choose (hrep_ex b.1 b.2))
    have hSfin_card : S_fin.card ≤
        Nat.floor (Real.log (Fintype.card V : ℝ) / Real.log (1 + ε)) + 1 := by
      let Bmax := Nat.floor (Real.log (Fintype.card V : ℝ) / Real.log (1 + ε)) + 1
      calc
        S_fin.card ≤ Bimg.attach.card := Finset.card_image_le
        _ = Bimg.card := Finset.card_attach
        _ ≤ (Finset.range Bmax).card := Finset.card_le_card hBimg_sub
        _ = Bmax := Finset.card_range Bmax
    refine ⟨S_top ∪ S_fin, ?_, ?_⟩
    · exact (Finset.card_union_le S_top S_fin).trans (by omega)
    · -- Verify coverage for every `x : V` and `w ∈ truncBallAvoid G x v A B ε`.
      intro w hw
      obtain ⟨x, hwx⟩ := Set.mem_iUnion.mp hw
      by_cases hx_on : x ∈ P.1.support
      · -- Find the index `j ≤ P.1.length` with `P.1.getVert j = x`.
        obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hx_on
        have hj_le : j ≤ P.1.length := by
          have := SimpleGraph.Walk.length_support P.1; omega
        have hx_get : x = P.1.getVert j := by
          rw [← hj_eq, getElem_support_eq_getVert_c]
        by_cases hj0 : j = 0
        · -- `x = v`: `truncBallAvoid G v v A B ε = ∅`.
          have hxv : x = v := by rw [hx_get, hj0, SimpleGraph.Walk.getVert_zero]
          rw [hxv] at hwx
          exact (hwx.2.1 (edistAvoid_eq_top_left G v w)).elim
        · have hj_idx : j ∈ idxs := by
            refine Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
          by_cases hj_le_cut : j ≤ cutoff
          · -- Covered by `x_cut ∈ S_top` via Lemma 5.2 (since `edistAvoidToSet ... = ⊤`).
            have hne : Jtop.Nonempty := by
              by_contra he
              have : cutoff = 0 := by simp only [cutoff, he, ↓reduceDIte]
              omega
            have hcut_mem : cutoff ∈ Jtop := by
              dsimp only [cutoff]; simp only [hne, ↓reduceDIte]; exact Finset.max'_mem Jtop hne
            have hcut_top : edistAvoidToSet G (P.1.getVert cutoff) v B = ⊤ :=
              (Finset.mem_filter.mp hcut_mem).2
            have hcut_le : cutoff ≤ P.1.length := by
              obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hcut_mem).1
              have := Finset.mem_range.mp hm; omega
            have hsub := lemma_x1_and_x2 (A := A) hε huB hu_near P hP_short hj_le_cut hcut_le
              hx_get rfl
              (fun d₂ hd₂ ↦ by rw [hcut_top] at hd₂; exact (ENat.natCast_ne_top d₂ hd₂.symm).elim)
            rcases hsub hwx with hstat | hav
            · exact Or.inr hstat
            · left
              refine Set.mem_iUnion.mpr ⟨P.1.getVert cutoff, Set.mem_iUnion.mpr ⟨?_, hav⟩⟩
              exact Finset.mem_coe.mpr (Finset.mem_union_left S_fin (by
                simp only [S_top, cutoff, hne, ↓reduceDIte, Finset.mem_singleton]))
          · -- `cutoff < j`, so `j ∈ Jfin`: pick `m ∈ Jfin` with `m ≥ j` maximizing `val m`!
            have hj_fin : j ∈ Jfin := Finset.mem_filter.mpr ⟨hj_idx, not_le.mp hj_le_cut⟩
            let Tail := Jfin.filter fun m ↦ j ≤ m
            have hTne : Tail.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj_fin, le_rfl⟩⟩
            obtain ⟨m, hmT, hmmax⟩ := Tail.exists_max_image val hTne
            obtain ⟨hm_fin, hjm⟩ := Finset.mem_filter.mp hmT
            have hval_jm : val j ≤ val m := hmmax j (Finset.mem_filter.mpr ⟨hj_fin, le_rfl⟩)
            have hbm_in : bucket m ∈ Bimg := Finset.mem_image.mpr ⟨m, hm_fin, rfl⟩
            let j_b := Classical.choose (hrep_ex (bucket m) hbm_in)
            have hjb_sp := Classical.choose_spec (hrep_ex (bucket m) hbm_in)
            have hm_le_jb : m ≤ j_b := hjb_sp.2.2 m hm_fin rfl
            have hj_le_jb : j ≤ j_b := hjm.trans hm_le_jb
            have hjb_le : j_b ≤ P.1.length := by
              obtain ⟨r, hr, hr_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hjb_sp.1).1
              have := Finset.mem_range.mp hr; omega
            -- `val j ≤ val m < (1 + ε) * val j_b` because `bucket m = bucket j_b`!
            have hval_ratio : (val j : ℝ) ≤ (1 + ε) * (val j_b : ℝ) := by
              have hvm_pos : (0 : ℝ) < (val m : ℝ) := by
                exact_mod_cast (hval_bounds m hm_fin).2.1
              have hvjb_pos : (0 : ℝ) < (val j_b : ℝ) := by
                exact_mod_cast (hval_bounds j_b hjb_sp.1).2.1
              have h1 : Real.log (val m : ℝ) / Real.log (1 + ε) < (bucket m : ℝ) + 1 :=
                Nat.lt_floor_add_one _
              have h2 : (bucket j_b : ℝ) ≤ Real.log (val j_b : ℝ) / Real.log (1 + ε) :=
                Nat.floor_le (div_nonneg (Real.log_nonneg (by
                  exact_mod_cast (hval_bounds j_b hjb_sp.1).2.1)) hlog_pos.le)
              rw [hjb_sp.2.1] at h2
              have h3 : Real.log (val m : ℝ) / Real.log (1 + ε) <
                  Real.log (val j_b : ℝ) / Real.log (1 + ε) + 1 := by linarith
              have h4 : Real.log (val m : ℝ) < Real.log (val j_b : ℝ) + Real.log (1 + ε) := by
                have := (mul_lt_mul_iff_left₀ hlog_pos).mpr h3
                have hm1 : Real.log (1 + ε) * (Real.log (val m : ℝ) / Real.log (1 + ε)) =
                    Real.log (val m : ℝ) := mul_div_cancel₀ _ hlog_pos.ne'
                have hm2 : Real.log (1 + ε) * (Real.log (val j_b : ℝ) / Real.log (1 + ε) + 1) =
                    Real.log (val j_b : ℝ) + Real.log (1 + ε) := by
                  rw [mul_add, mul_div_cancel₀ _ hlog_pos.ne', mul_one]
                linarith
              have h5 : Real.log (val m : ℝ) < Real.log ((1 + ε) * (val j_b : ℝ)) := by
                rw [Real.log_mul (by linarith) hvjb_pos.ne']; linarith
              have h6 : (val m : ℝ) < (1 + ε) * (val j_b : ℝ) := by
                have := Real.exp_lt_exp.mpr h5
                rwa [Real.exp_log hvm_pos, Real.exp_log (mul_pos (by linarith) hvjb_pos)] at this
              exact (Nat.cast_le.mpr hval_jm).trans h6.le
            have hsub := lemma_x1_and_x2 (A := A) hε huB hu_near P hP_short hj_le_jb hjb_le
              hx_get rfl
              (fun d₂ hd₂ ↦ by
                have hjb_eq := (hval_bounds j_b hjb_sp.1).1
                have hd2_eq : d₂ = val j_b := ENat.natCast_inj.mp (hd₂.symm.trans hjb_eq)
                refine ⟨val j, ?_, by rw [hd2_eq]; exact hval_ratio⟩
                rw [hx_get]; exact (hval_bounds j hj_fin).1)
            rcases hsub hwx with hstat | hav
            · exact Or.inr hstat
            · left
              refine Set.mem_iUnion.mpr ⟨P.1.getVert j_b, Set.mem_iUnion.mpr ⟨?_, hav⟩⟩
              refine Finset.mem_coe.mpr (Finset.mem_union_right S_top ?_)
              exact Finset.mem_image.mpr ⟨⟨bucket m, hbm_in⟩, Finset.mem_attach _ _, rfl⟩
      · -- `x ∉ P.1.support`: `P` avoids `x`, so `δ(v, B, x) = δ(v, B)` and `w ∈ tzBall G v A B`!
        right
        have hBx_eq : edistAvoidToSet G x v B = edistToSet G v B := by
          refine le_antisymm ?_ (edistToSet_le_edistAvoidToSet G x v B)
          rw [← hu_near, ← hP_short]
          exact (edistAvoidToSet_le_of_mem huB).trans (edistAvoid_le P.1 hx_on)
        have hwx_av := truncBallAvoid_subset_tzBallAvoid hε.le hwx
        refine ⟨hwx.1, ?_⟩
        rw [← hBx_eq]
        exact (edist_le_edistAvoid G x v w).trans_lt hwx_av.2

/-- Consequence of Equation `\ref{for-S}` (`main.tex:844`): if every avoiding ball and the static
ball of `v` has size at most `M`, then
`|⋃ x, truncBallAvoid G x v A B ε| ≤ (⌊log_{1+ε} n⌋ + 3) * M`. -/
theorem ncard_unionTruncBall_le [Fintype V] {G : SimpleGraph V} {v : V} {A B : Set V}
    {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hstat : (tzBall G v A B).ncard ≤ M)
    (havoid : ∀ x : V, (tzBallAvoid G x v A B).ncard ≤ M) :
    (unionTruncBall G v A B ε).ncard ≤
      (Nat.floor (Real.log (Fintype.card V : ℝ) / Real.log (1 + ε)) + 3) * M := by
  classical
  obtain ⟨S, hScard, hsub⟩ := exists_small_witness_set G v A B hε
  have h1 : (unionTruncBall G v A B ε).ncard ≤
      ((⋃ x ∈ (S : Set V), tzBallAvoid G x v A B) ∪ tzBall G v A B).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : ((⋃ x ∈ (S : Set V), tzBallAvoid G x v A B) ∪ tzBall G v A B).ncard ≤
      (⋃ x ∈ (S : Set V), tzBallAvoid G x v A B).ncard + (tzBall G v A B).ncard :=
    Set.ncard_union_le _ _
  have h3 : (⋃ x ∈ (S : Set V), tzBallAvoid G x v A B).ncard ≤ S.card * M := by
    have hbi : (⋃ x ∈ (S : Set V), tzBallAvoid G x v A B).ncard ≤
        ∑ x ∈ S, (tzBallAvoid G x v A B).ncard := by
      clear hScard hsub h1 h2
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
        exact (Set.ncard_union_le _ _).trans (add_le_add le_rfl ih)
    have hsum : ∑ x ∈ S, (tzBallAvoid G x v A B).ncard ≤ ∑ _x ∈ S, M :=
      Finset.sum_le_sum fun x _ ↦ havoid x
    simpa using hbi.trans hsum
  have h4 : S.card * M + M ≤
      (Nat.floor (Real.log (Fintype.card V : ℝ) / Real.log (1 + ε)) + 3) * M := by
    have : (S.card + 1) * M ≤
        (Nat.floor (Real.log (Fintype.card V : ℝ) / Real.log (1 + ε)) + 3) * M :=
      Nat.mul_le_mul_right M (by omega)
    linarith
  omega

end TruncatedBalls

end Papers.arxiv_1001_0824

end
