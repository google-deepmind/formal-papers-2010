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

public import Papers.arxiv_1001_0824.Defs

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Augmented Subtree Graphs $G_r(x)$ (`arXiv:1001.0824`, Section 2)

This module formalizes the incident edge set $E(X)$ and the augmented subtree graph $G_r(x)$
from Section 2 (Preliminaries, `main.tex:228-238`) of Khanna and Baswana (`arXiv:1001.0824`):

- `incidentEdges`: the set $E(X)$ of edges of `G` with at least one endpoint in `X`.
- `augGraph`, `augWeight`, `isPosWeight_augWeight`: the induced graph on $T_r(x)$ augmented with
  `r` and weighted edges $(r, v)$ of weight $\min_{(u,v)\in E, u\notin T_r(x)} (\delta(r, u) +
  \omega(u, v))$.
- `exists_expandAugWalk`: explicit expansion of any avoiding walk in $G_r(x)$ into an avoiding
  walk in `G` of no greater weight.
- `wdistAvoid_augGraph_eq` and `wdist_augGraph_eq`: exact preservation of avoiding-vertex and
  static distances from `r` into $T_r(x)$.
- `augTree`, `isShortestPathTree_augTree`: induced shortest-path tree of $G_r(x)$.
- `ncard_edgeSet_augGraph_le`: $|E(G_r(x))| \le |E(T_r(x))|$.
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_1001_0824

section AugmentedSubgraph

variable {V : Type*}

/-- The set $E(X)$ of edges of `G` with at least one endpoint in `X` (`main.tex:237`). -/
def incidentEdges (G : SimpleGraph V) (X : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ u ∈ e, u ∈ X}

/-- Membership characterization of `incidentEdges`. -/
theorem mem_incidentEdges_iff {G : SimpleGraph V} {X : Set V} {e : Sym2 V} :
    e ∈ incidentEdges G X ↔ e ∈ G.edgeSet ∧ ∃ u ∈ e, u ∈ X :=
  Iff.rfl

/-- Vertex type of the augmented subtree graph $G_r(x)$: the subtree $T_r(x)$ together with `r`. -/
abbrev AugVert {T : SimpleGraph V} (hT : T.IsTree) (r x : V) : Type _ :=
  {v : V // v ∈ hT.sector r x ∨ v = r}

/-- Auxiliary edge weight from `r` to `v ∈ T_r(x)` in $G_r(x)$, equal to
$\min_{(u, v) \in E, u \notin T_r(x)} (\delta(r, u) + \omega(u, v))$ (`main.tex:228-232`). -/
noncomputable def augRootWeight (G : SimpleGraph V) (w : V → V → NNReal)
    {T : SimpleGraph V} (hT : T.IsTree) (r x v : V) : NNReal :=
  (⨅ (u : V) (_ : u ∉ hT.sector r x) (_ : G.Adj u v),
    ((wdistNN G w r u + w u v : NNReal) : ℝ≥0∞)).toNNReal

/-- The augmented graph $G_r(x)$ on $T_r(x) \cup \{r\}$ (`main.tex:228-232`). -/
def augGraph (G : SimpleGraph V) {T : SimpleGraph V} (hT : T.IsTree) (r x : V) :
    SimpleGraph (AugVert hT r x) where
  Adj a b :=
    (a.1 ∈ hT.sector r x ∧ b.1 ∈ hT.sector r x ∧ G.Adj a.1 b.1) ∨
    (a.1 = r ∧ b.1 ≠ r ∧ b.1 ∈ hT.sector r x ∧ ∃ u : V, u ∉ hT.sector r x ∧ G.Adj u b.1) ∨
    (b.1 = r ∧ a.1 ≠ r ∧ a.1 ∈ hT.sector r x ∧ ∃ u : V, u ∉ hT.sector r x ∧ G.Adj u a.1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨ha, hb, hab⟩ | ⟨hr, hne, hb, hu⟩ | ⟨hr, hne, ha, hu⟩
    · exact Or.inl ⟨hb, ha, hab.symm⟩
    · exact Or.inr (Or.inr ⟨hr, hne, hb, hu⟩)
    · exact Or.inr (Or.inl ⟨hr, hne, ha, hu⟩)⟩
  loopless := ⟨fun a ha ↦ by
    rcases ha with ⟨_, _, hab⟩ | ⟨hr, hne, _, _⟩ | ⟨hr, hne, _, _⟩
    · exact G.loopless.irrefl a.1 hab
    · exact hne hr
    · exact hne hr⟩

/-- Adjacency characterization for `augGraph`. -/
theorem augGraph_adj_iff {G : SimpleGraph V} {T : SimpleGraph V} (hT : T.IsTree) {r x : V}
    {a b : AugVert hT r x} :
    (augGraph G hT r x).Adj a b ↔
      (a.1 ∈ hT.sector r x ∧ b.1 ∈ hT.sector r x ∧ G.Adj a.1 b.1) ∨
      (a.1 = r ∧ b.1 ≠ r ∧ b.1 ∈ hT.sector r x ∧ ∃ u : V, u ∉ hT.sector r x ∧ G.Adj u b.1) ∨
      (b.1 = r ∧ a.1 ≠ r ∧ a.1 ∈ hT.sector r x ∧ ∃ u : V, u ∉ hT.sector r x ∧ G.Adj u a.1) :=
  Iff.rfl

/-- Edge weights on the augmented graph $G_r(x)$: original weights inside $T_r(x)$ and
`augRootWeight` on edges incident to `r` (`main.tex:228-232`). -/
noncomputable def augWeight (G : SimpleGraph V) (w : V → V → NNReal)
    {T : SimpleGraph V} (hT : T.IsTree) (r x : V) (a b : AugVert hT r x) : NNReal := by
  classical
  exact if a.1 = r ∧ b.1 ≠ r then augRootWeight G w hT r x b.1
    else if b.1 = r ∧ a.1 ≠ r then augRootWeight G w hT r x a.1
    else w a.1 b.1

theorem not_mem_sector_root {T : SimpleGraph V} (hT : T.IsTree) {r x : V} (hx : x ≠ r) :
    r ∉ hT.sector r x := fun hr ↦ hx (hT.isAncestor_root_iff.mp hr)

theorem ne_root_of_mem_sector {T : SimpleGraph V} (hT : T.IsTree) {r x v : V}
    (hx : x ≠ r) (hv : v ∈ hT.sector r x) : v ≠ r := by
  intro h
  exact not_mem_sector_root hT hx (h ▸ hv)

private theorem augWeight_of_ne_root (G : SimpleGraph V) (w : V → V → NNReal)
    {T : SimpleGraph V} (hT : T.IsTree) {r x : V} {a b : AugVert hT r x}
    (ha : a.1 ≠ r) (hb : b.1 ≠ r) :
    augWeight G w hT r x a b = w a.1 b.1 := by
  classical
  unfold augWeight
  simp [ha, hb]

private theorem augWeight_of_left_root (G : SimpleGraph V) (w : V → V → NNReal)
    {T : SimpleGraph V} (hT : T.IsTree) {r x : V} {a b : AugVert hT r x}
    (ha : a.1 = r) (hb : b.1 ≠ r) :
    augWeight G w hT r x a b = augRootWeight G w hT r x b.1 := by
  classical
  unfold augWeight
  simp [ha, hb]

private theorem augWeight_of_right_root (G : SimpleGraph V) (w : V → V → NNReal)
    {T : SimpleGraph V} (hT : T.IsTree) {r x : V} {a b : AugVert hT r x}
    (ha : a.1 ≠ r) (hb : b.1 = r) :
    augWeight G w hT r x a b = augRootWeight G w hT r x a.1 := by
  classical
  unfold augWeight
  simp [ha, hb]

/-- On a finite graph, there exists an outside neighbor `u ∉ T_r(x)` attaining `augRootWeight`. -/
theorem exists_augRootWeight_attainer [Finite V] {G : SimpleGraph V} {w : V → V → NNReal}
    {T : SimpleGraph V} (hT : T.IsTree) {r x v : V}
    (hex : ∃ u : V, u ∉ hT.sector r x ∧ G.Adj u v) :
    ∃ u : V, u ∉ hT.sector r x ∧ G.Adj u v ∧
      augRootWeight G w hT r x v = wdistNN G w r u + w u v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let cand : Finset V := Finset.univ.filter fun u ↦ u ∉ hT.sector r x ∧ G.Adj u v
  have hne : cand.Nonempty := by
    obtain ⟨u, hu1, hu2⟩ := hex
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1, hu2⟩⟩
  obtain ⟨u, hu_mem, hu_min⟩ :=
    cand.exists_min_image (fun u ↦ wdistNN G w r u + w u v) hne
  have hspec := (Finset.mem_filter.mp hu_mem).2
  refine ⟨u, hspec.1, hspec.2, ?_⟩
  have hinf : (⨅ (y : V) (_ : y ∉ hT.sector r x) (_ : G.Adj y v),
      ((wdistNN G w r y + w y v : NNReal) : ℝ≥0∞)) =
      ((wdistNN G w r u + w u v : NNReal) : ℝ≥0∞) := by
    refine le_antisymm (iInf₂_le_of_le u hspec.1 (iInf_le _ hspec.2)) ?_
    refine le_iInf fun y ↦ le_iInf fun hy1 ↦ le_iInf fun hy2 ↦ ?_
    exact ENNReal.coe_le_coe.mpr (hu_min y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy1, hy2⟩))
  rw [augRootWeight, hinf, ENNReal.toNNReal_coe]

theorem augRootWeight_le {G : SimpleGraph V} {w : V → V → NNReal}
    {T : SimpleGraph V} (hT : T.IsTree) {r x u v : V}
    (hu : u ∉ hT.sector r x) (huv : G.Adj u v) :
    augRootWeight G w hT r x v ≤ wdistNN G w r u + w u v := by
  have hle : (⨅ (y : V) (_ : y ∉ hT.sector r x) (_ : G.Adj y v),
      ((wdistNN G w r y + w y v : NNReal) : ℝ≥0∞)) ≤
      ((wdistNN G w r u + w u v : NNReal) : ℝ≥0∞) :=
    iInf₂_le_of_le u hu (iInf_le _ huv)
  rw [augRootWeight]
  exact ENNReal.coe_le_coe.mp
    ((ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top hle)).symm ▸ hle)

/-- `augWeight` is a strictly positive symmetric edge weight on `augGraph` whenever `x ≠ r`. -/
theorem isPosWeight_augWeight [Finite V] {G T : SimpleGraph V} {w : V → V → NNReal}
    {r x : V} (hT : T.IsTree) (hw : IsPosWeight G w) (hx : x ≠ r) :
    IsPosWeight (augGraph G hT r x) (augWeight G w hT r x) := by
  classical
  refine ⟨?_, ?_⟩
  · intro a b hab
    rcases hab with ⟨ha, hb, hadj⟩ | ⟨har, hbn, _, hex⟩ | ⟨hbr, han, _, hex⟩
    · have han : a.1 ≠ r := ne_root_of_mem_sector hT hx ha
      have hbn : b.1 ≠ r := ne_root_of_mem_sector hT hx hb
      rw [augWeight_of_ne_root G w hT han hbn]
      exact hw.pos hadj
    · rw [augWeight_of_left_root G w hT har hbn]
      obtain ⟨u, _, huv, heq⟩ := exists_augRootWeight_attainer (w := w) hT hex
      rw [heq]
      exact add_pos_of_nonneg_of_pos zero_le (hw.pos huv)
    · rw [augWeight_of_right_root G w hT han hbr]
      obtain ⟨u, _, huv, heq⟩ := exists_augRootWeight_attainer (w := w) hT hex
      rw [heq]
      exact add_pos_of_nonneg_of_pos zero_le (hw.pos huv)
  · intro a b
    dsimp only [augWeight]
    by_cases ha : a.1 = r <;> by_cases hb : b.1 = r <;> simp [ha, hb, hw.symm]

/-- Any walk in $G_r(x)$ from `r` to `y ∈ T_r(x)` avoiding `z ∈ T_r(x)` expands to an explicit
walk in `G` from `r` to `y` avoiding `z` of no larger weight. -/
theorem exists_expandAugWalk [Finite V] {G T : SimpleGraph V} {w : V → V → NNReal}
    {r x y z : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w) (hx : x ≠ r)
    (hy : y ∈ hSPT.isTree.sector r x) (hz : z ∈ hSPT.isTree.sector r x)
    (q : (augGraph G hSPT.isTree r x).Walk ⟨r, Or.inr rfl⟩ ⟨y, Or.inl hy⟩)
    (hqz : (⟨z, Or.inl hz⟩ : AugVert hSPT.isTree r x) ∉ q.support) :
    ∃ p : G.Walk r y, z ∉ p.support ∧
      walkWeight w p ≤ walkWeight (augWeight G w hSPT.isTree r x) q := by
  classical
  suffices ∀ (a b : AugVert hSPT.isTree r x)
      (q : (augGraph G hSPT.isTree r x).Walk a b),
      (⟨z, Or.inl hz⟩ : AugVert hSPT.isTree r x) ∉ q.support →
      ∃ p : G.Walk a.1 b.1, z ∉ p.support ∧
        walkWeight w p ≤ walkWeight (augWeight G w hSPT.isTree r x) q from
    this ⟨r, Or.inr rfl⟩ ⟨y, Or.inl hy⟩ q hqz
  intro a b q hqz
  induction q with
  | nil =>
    refine ⟨SimpleGraph.Walk.nil, ?_, by simp⟩
    intro hza
    apply hqz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hza ⊢
    exact Subtype.ext hza
  | @cons a b c hab q ih =>
    have hza : a.1 ≠ z := fun h ↦ hqz (by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      exact Or.inl (Subtype.ext h.symm))
    have hqz' : (⟨z, Or.inl hz⟩ : AugVert hSPT.isTree r x) ∉ q.support := fun h ↦ hqz (by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      exact Or.inr h)
    obtain ⟨p', hp'z, hp'w⟩ := ih hqz'
    have hzb : b.1 ≠ z := fun h ↦ hqz' (by
      have hstart := q.start_mem_support
      have hsub : (⟨z, Or.inl hz⟩ : AugVert hSPT.isTree r x) = b := Subtype.ext h.symm
      rw [hsub]
      exact hstart)
    have hedge : ∃ e : G.Walk a.1 b.1, z ∉ e.support ∧
        walkWeight w e ≤ augWeight G w hSPT.isTree r x a b := by
      rcases hab with ⟨ha, hb, hadj⟩ | ⟨har, hbn, hb, hex⟩ | ⟨hbr, han, ha, hex⟩
      · have han : a.1 ≠ r := ne_root_of_mem_sector hSPT.isTree hx ha
        have hbn : b.1 ≠ r := ne_root_of_mem_sector hSPT.isTree hx hb
        refine ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, ?_, ?_⟩
        · simp [Ne.symm hza, Ne.symm hzb]
        · rw [augWeight_of_ne_root G w hSPT.isTree han hbn]
          simp
      · obtain ⟨u, hu_out, huv, hwt⟩ := exists_augRootWeight_attainer (w := w) hSPT.isTree hex
        have hzu_not : z ∉ ((hSPT.isTree.uniquePath r u).mapLe hSPT.le).support := by
          rw [SimpleGraph.Walk.support_mapLe_eq_support]
          intro hzu
          exact hu_out (hSPT.isTree.isAncestor_trans hz hzu)
        have htree_wt : walkWeight w ((hSPT.isTree.uniquePath r u).mapLe hSPT.le) =
            wdistNN G w r u := by
          have h1 := hSPT.dist_eq u
          rw [← coe_wdistNN ((hSPT.isTree.connected r u).mono hSPT.le)] at h1
          exact ENNReal.coe_inj.mp h1
        let e0 : G.Walk r b.1 := ((hSPT.isTree.uniquePath r u).mapLe hSPT.le).concat huv
        have he0_z : z ∉ e0.support := by
          intro hz_mem
          rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz_mem
          rcases hz_mem with h1 | h2
          · exact hzu_not h1
          · exact hzb h2.symm
        have he0_w : walkWeight w e0 = wdistNN G w r u + w u b.1 := by
          simp [e0, SimpleGraph.Walk.concat_eq_append, htree_wt]
        rw [augWeight_of_left_root G w hSPT.isTree har hbn, hwt]
        exact ⟨e0.copy har.symm rfl, by simpa using he0_z, by rw [walkWeight_copy, he0_w]⟩
      · obtain ⟨u, hu_out, hua, hwt⟩ := exists_augRootWeight_attainer (w := w) hSPT.isTree hex
        have hzu_not : z ∉ ((hSPT.isTree.uniquePath r u).mapLe hSPT.le).support := by
          rw [SimpleGraph.Walk.support_mapLe_eq_support]
          intro hzu
          exact hu_out (hSPT.isTree.isAncestor_trans hz hzu)
        have htree_wt : walkWeight w ((hSPT.isTree.uniquePath r u).mapLe hSPT.le) =
            wdistNN G w r u := by
          have h1 := hSPT.dist_eq u
          rw [← coe_wdistNN ((hSPT.isTree.connected r u).mono hSPT.le)] at h1
          exact ENNReal.coe_inj.mp h1
        let e0 : G.Walk a.1 r :=
          SimpleGraph.Walk.cons hua.symm ((hSPT.isTree.uniquePath r u).mapLe hSPT.le).reverse
        have he0_z : z ∉ e0.support := by
          intro hz_mem
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz_mem
          rcases hz_mem with h1 | h2
          · exact hza h1.symm
          · exact hzu_not (by simpa [SimpleGraph.Walk.support_reverse] using h2)
        have he0_w : walkWeight w e0 = wdistNN G w r u + w u a.1 := by
          rw [walkWeight_cons, walkWeight_reverse hw.symm, htree_wt, hw.symm a.1 u, add_comm]
        rw [augWeight_of_right_root G w hSPT.isTree han hbr, hwt]
        exact ⟨e0.copy rfl hbr.symm, by simpa using he0_z, by rw [walkWeight_copy, he0_w]⟩
    obtain ⟨e, hez, hew⟩ := hedge
    refine ⟨e.append p', ?_, ?_⟩
    · intro hz_mem
      rcases (SimpleGraph.Walk.mem_support_append_iff e p').mp hz_mem with h1 | h2
      · exact hez h1
      · exact hp'z h2
    · rw [walkWeight_append, walkWeight_cons]
      exact add_le_add hew hp'w

/-- Exact avoiding-vertex distance preservation of the augmented subtree graph $G_r(x)$:
for all $y, z \in T_r(x)$ with $x \neq r$, $\delta_{G_r(x)}(r, y, z) = \delta_G(r, y, z)$. -/
theorem wdistAvoid_augGraph_eq [Finite V] {G T : SimpleGraph V} {w : V → V → NNReal}
    {r x y z : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w) (hx : x ≠ r)
    (hy : y ∈ hSPT.isTree.sector r x) (hz : z ∈ hSPT.isTree.sector r x) :
    wdistAvoid (augGraph G hSPT.isTree r x) (augWeight G w hSPT.isTree r x)
      ⟨z, Or.inl hz⟩ ⟨r, Or.inr rfl⟩ ⟨y, Or.inl hy⟩ = wdistAvoid G w z r y := by
  classical
  have hr_not : r ∉ hSPT.isTree.sector r x := not_mem_sector_root hSPT.isTree hx
  refine le_antisymm ?_ ?_
  · refine le_wdistAvoid fun p hpz ↦ ?_
    suffices ∀ (k : ℕ) (a : V) (ha : a ∉ hSPT.isTree.sector r x) (q : G.Walk a y),
        q.length ≤ k → z ∉ q.support →
        wdistAvoid (augGraph G hSPT.isTree r x) (augWeight G w hSPT.isTree r x)
          ⟨z, Or.inl hz⟩ ⟨r, Or.inr rfl⟩ ⟨y, Or.inl hy⟩ ≤
          wdist G w r a + (walkWeight w q : ℝ≥0∞) by
      have h0 := this p.length r hr_not p le_rfl hpz
      simpa using h0
    intro k
    induction k with
    | zero =>
      intro a ha q hlen _
      cases q with
      | nil => exact (ha hy).elim
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro a ha q hlen hqz
      cases q with
      | nil => exact (ha hy).elim
      | @cons _ b _ hab q =>
        have hqz' : z ∉ q.support := fun h ↦ hqz (by simp [h])
        by_cases hb : b ∈ hSPT.isTree.sector r x
        · by_cases hall : ∀ v ∈ q.support, v ∈ hSPT.isTree.sector r x
          · have lift : ∀ {u v : V} (hu : u ∈ hSPT.isTree.sector r x)
                (hv : v ∈ hSPT.isTree.sector r x) (q' : G.Walk u v),
                (∀ t ∈ q'.support, t ∈ hSPT.isTree.sector r x) →
                z ∉ q'.support →
                ∃ qA : (augGraph G hSPT.isTree r x).Walk ⟨u, Or.inl hu⟩ ⟨v, Or.inl hv⟩,
                  (⟨z, Or.inl hz⟩ : AugVert hSPT.isTree r x) ∉ qA.support ∧
                  walkWeight (augWeight G w hSPT.isTree r x) qA = walkWeight w q' := by
              intro u v hu hv q' hall' hzq'
              induction q' with
              | nil =>
                refine ⟨SimpleGraph.Walk.nil, ?_, by simp⟩
                intro hmem
                apply hzq'
                simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem ⊢
                exact congrArg Subtype.val hmem
              | @cons u' v' w' huv' q'' ih' =>
                have hv' : v' ∈ hSPT.isTree.sector r x :=
                  hall' v' (by simp [q''.start_mem_support])
                have hall'' : ∀ t ∈ q''.support, t ∈ hSPT.isTree.sector r x := fun t ht ↦
                  hall' t (by simp [ht])
                have hzq'' : z ∉ q''.support := fun h ↦ hzq' (by simp [h])
                obtain ⟨qA'', hzqA'', hwA''⟩ := ih' hv' hv hall'' hzq''
                have hadjA : (augGraph G hSPT.isTree r x).Adj ⟨u', Or.inl hu⟩ ⟨v', Or.inl hv'⟩ :=
                  Or.inl ⟨hu, hv', huv'⟩
                refine ⟨SimpleGraph.Walk.cons hadjA qA'', ?_, ?_⟩
                · intro hmem
                  rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
                  rcases hmem with h1 | h2
                  · exact hzq' (by
                      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
                      exact Or.inl (congrArg Subtype.val h1))
                  · exact hzqA'' h2
                · have hu'n : u' ≠ r := ne_root_of_mem_sector hSPT.isTree hx hu
                  have hv'n : v' ≠ r := ne_root_of_mem_sector hSPT.isTree hx hv'
                  rw [walkWeight_cons, walkWeight_cons, hwA'',
                    augWeight_of_ne_root G w hSPT.isTree hu'n hv'n]
            obtain ⟨qA, hzqA, hwA⟩ := lift hb hy q hall hqz'
            have hbn : b ≠ r := ne_root_of_mem_sector hSPT.isTree hx hb
            have hrz : r ≠ z := (ne_root_of_mem_sector hSPT.isTree hx hz).symm
            have hadj_rb : (augGraph G hSPT.isTree r x).Adj ⟨r, Or.inr rfl⟩ ⟨b, Or.inl hb⟩ :=
              Or.inr (Or.inl ⟨rfl, hbn, hb, a, ha, hab⟩)
            let qFull := SimpleGraph.Walk.cons hadj_rb qA
            have hzqFull : (⟨z, Or.inl hz⟩ : AugVert hSPT.isTree r x) ∉ qFull.support := by
              intro hmem
              rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
              rcases hmem with h1 | h2
              · exact hrz (congrArg Subtype.val h1).symm
              · exact hzqA h2
            calc
              wdistAvoid (augGraph G hSPT.isTree r x) (augWeight G w hSPT.isTree r x)
                  ⟨z, Or.inl hz⟩ ⟨r, Or.inr rfl⟩ ⟨y, Or.inl hy⟩
                  ≤ (walkWeight (augWeight G w hSPT.isTree r x) qFull : ℝ≥0∞) :=
                    wdistAvoid_le _ qFull hzqFull
              _ = (augRootWeight G w hSPT.isTree r x b : ℝ≥0∞) + (walkWeight w q : ℝ≥0∞) := by
                    dsimp only [qFull]
                    rw [walkWeight_cons, ENNReal.coe_add, hwA,
                      augWeight_of_left_root G w hSPT.isTree rfl hbn]
              _ ≤ ((wdistNN G w r a + w a b : NNReal) : ℝ≥0∞) + (walkWeight w q : ℝ≥0∞) :=
                    add_le_add (ENNReal.coe_le_coe.mpr (augRootWeight_le hSPT.isTree ha hab)) le_rfl
              _ = wdist G w r a + (walkWeight w (SimpleGraph.Walk.cons hab q) : ℝ≥0∞) := by
                    rw [ENNReal.coe_add, coe_wdistNN ((hSPT.isTree.connected r a).mono hSPT.le)]
                    simp [add_assoc]
          · push Not at hall
            obtain ⟨t, ht_supp, ht_out⟩ := hall
            have hq_drop_z : z ∉ (q.dropUntil t ht_supp).support := fun h ↦
              hqz' (SimpleGraph.Walk.support_dropUntil_subset_support q ht_supp h)
            have hdrop_len : (q.dropUntil t ht_supp).length ≤ k := by
              have hspec := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec q ht_supp)
              rw [SimpleGraph.Walk.length_append] at hspec
              simp only [SimpleGraph.Walk.length_cons] at hlen
              omega
            have hstep := ih t ht_out (q.dropUntil t ht_supp) hdrop_len hq_drop_z
            have htri : wdist G w r t ≤ wdist G w r a + (w a b : ℝ≥0∞) +
                (walkWeight w (q.takeUntil t ht_supp) : ℝ≥0∞) := by
              calc
                wdist G w r t ≤ wdist G w r a + wdist G w a t := wdist_triangle G w r a t
                _ ≤ wdist G w r a +
                      (walkWeight w (SimpleGraph.Walk.cons hab (q.takeUntil t ht_supp)) : ℝ≥0∞) :=
                    add_le_add le_rfl (wdist_le w _)
                _ = wdist G w r a + (w a b : ℝ≥0∞) +
                      (walkWeight w (q.takeUntil t ht_supp) : ℝ≥0∞) := by
                    simp [add_assoc]
            have hsplit : (walkWeight w (q.takeUntil t ht_supp) : ℝ≥0∞) +
                (walkWeight w (q.dropUntil t ht_supp) : ℝ≥0∞) = (walkWeight w q : ℝ≥0∞) := by
              rw [← ENNReal.coe_add, walkWeight_takeUntil_add_dropUntil]
            calc
              wdistAvoid (augGraph G hSPT.isTree r x) (augWeight G w hSPT.isTree r x)
                  ⟨z, Or.inl hz⟩ ⟨r, Or.inr rfl⟩ ⟨y, Or.inl hy⟩
                  ≤ wdist G w r t + (walkWeight w (q.dropUntil t ht_supp) : ℝ≥0∞) := hstep
              _ ≤ (wdist G w r a + (w a b : ℝ≥0∞) +
                    (walkWeight w (q.takeUntil t ht_supp) : ℝ≥0∞)) +
                    (walkWeight w (q.dropUntil t ht_supp) : ℝ≥0∞) :=
                  add_le_add htri le_rfl
              _ = wdist G w r a + (w a b : ℝ≥0∞) + (walkWeight w q : ℝ≥0∞) := by
                  rw [add_assoc, hsplit]
              _ = wdist G w r a + (walkWeight w (SimpleGraph.Walk.cons hab q) : ℝ≥0∞) := by
                  simp [add_assoc]
        · have hq_len : q.length ≤ k := by
            simp only [SimpleGraph.Walk.length_cons] at hlen
            omega
          have hstep := ih b hb q hq_len hqz'
          have htri : wdist G w r b ≤ wdist G w r a + (w a b : ℝ≥0∞) :=
            (wdist_triangle G w r a b).trans (add_le_add le_rfl (wdist_le_of_adj w hab))
          calc
            wdistAvoid (augGraph G hSPT.isTree r x) (augWeight G w hSPT.isTree r x)
                ⟨z, Or.inl hz⟩ ⟨r, Or.inr rfl⟩ ⟨y, Or.inl hy⟩
                ≤ wdist G w r b + (walkWeight w q : ℝ≥0∞) := hstep
            _ ≤ (wdist G w r a + (w a b : ℝ≥0∞)) + (walkWeight w q : ℝ≥0∞) :=
                add_le_add htri le_rfl
            _ = wdist G w r a + (walkWeight w (SimpleGraph.Walk.cons hab q) : ℝ≥0∞) := by
                simp [add_assoc]
  · refine le_wdistAvoid fun q hqz ↦ ?_
    obtain ⟨p, hpz, hpw⟩ := exists_expandAugWalk hSPT hw hx hy hz q hqz
    exact (wdistAvoid_le w p hpz).trans (ENNReal.coe_le_coe.mpr hpw)

/-- Exact distance from `r` to any `y ∈ T_r(x)` in $G_r(x)$ equals $\delta_G(r, y)$. -/
theorem wdist_augGraph_eq [Finite V] {G T : SimpleGraph V} {w : V → V → NNReal}
    {r x y : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w) (hx : x ≠ r)
    (hy : y ∈ hSPT.isTree.sector r x) :
    wdist (augGraph G hSPT.isTree r x) (augWeight G w hSPT.isTree r x)
      ⟨r, Or.inr rfl⟩ ⟨y, Or.inl hy⟩ = wdist G w r y := by
  classical
  refine le_antisymm ?_ ?_
  · have hpar_out : hSPT.isTree.treeParent r x ∉ hSPT.isTree.sector r x := by
      intro hmem
      have hchild := hSPT.isTree.isChild_treeParent hx
      exact hchild.ne (hSPT.isTree.isAncestor_antisymm hchild.isAncestor hmem)
    have hpar_adj : G.Adj (hSPT.isTree.treeParent r x) x :=
      hSPT.le (hSPT.isTree.adj_treeParent hx)
    have hadj_rx : (augGraph G hSPT.isTree r x).Adj
        ⟨r, Or.inr rfl⟩ ⟨x, Or.inl (hSPT.isTree.self_mem_sector r x)⟩ :=
      Or.inr (Or.inl ⟨rfl, hx, hSPT.isTree.self_mem_sector r x, _, hpar_out, hpar_adj⟩)
    have liftTree : ∀ {u v : V} (hu : u ∈ hSPT.isTree.sector r x)
        (hv : v ∈ hSPT.isTree.sector r x) (q : T.Walk u v),
        (∀ t ∈ q.support, t ∈ hSPT.isTree.sector r x) →
        ∃ qA : (augGraph G hSPT.isTree r x).Walk ⟨u, Or.inl hu⟩ ⟨v, Or.inl hv⟩,
          walkWeight (augWeight G w hSPT.isTree r x) qA = walkWeight w (q.mapLe hSPT.le) := by
      intro u v hu hv q hall
      induction q with
      | nil => exact ⟨SimpleGraph.Walk.nil, by simp⟩
      | @cons u' v' w' huv' q' ih =>
        have hv' : v' ∈ hSPT.isTree.sector r x := hall v' (by simp [q'.start_mem_support])
        obtain ⟨qA', hwA'⟩ := ih hv' hv fun t ht ↦ hall t (by simp [ht])
        have hadjA : (augGraph G hSPT.isTree r x).Adj ⟨u', Or.inl hu⟩ ⟨v', Or.inl hv'⟩ :=
          Or.inl ⟨hu, hv', hSPT.le huv'⟩
        refine ⟨SimpleGraph.Walk.cons hadjA qA', ?_⟩
        have hu'n : u' ≠ r := ne_root_of_mem_sector hSPT.isTree hx hu
        have hv'n : v' ≠ r := ne_root_of_mem_sector hSPT.isTree hx hv'
        rw [walkWeight_cons, walkWeight_mapLe, walkWeight_cons, ← walkWeight_mapLe hSPT.le, hwA',
          augWeight_of_ne_root G w hSPT.isTree hu'n hv'n]
    obtain ⟨qxy, hqxy⟩ := liftTree (hSPT.isTree.self_mem_sector r x) hy
      (hSPT.isTree.uniquePath x y) (fun t ht ↦ mem_sector_of_mem_uniquePath hSPT.isTree hy ht)
    have hrx_le : augRootWeight G w hSPT.isTree r x x ≤ wdistNN G w r x := by
      have h1 := augRootWeight_le (w := w) hSPT.isTree hpar_out hpar_adj
      have hchild := hSPT.isTree.isChild_treeParent hx
      have hsum := (hSPT.dist_eq_of_isAncestor hchild.isAncestor).2
      have hadj_dist : wdist G w (hSPT.isTree.treeParent r x) x =
          (w (hSPT.isTree.treeParent r x) x : ℝ≥0∞) := by
        have hp_eq : hSPT.isTree.uniquePath (hSPT.isTree.treeParent r x) x =
            SimpleGraph.Walk.cons hchild.adj SimpleGraph.Walk.nil :=
          (hSPT.isTree.uniquePath_eq_of_isPath
            (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hchild.ne]))).symm
        have h2 := (hSPT.dist_eq_of_isAncestor hchild.isAncestor).1
        rw [hp_eq] at h2
        simpa using h2.symm
      rw [hadj_dist, ← coe_wdistNN ((hSPT.isTree.connected r _).mono hSPT.le),
        ← coe_wdistNN ((hSPT.isTree.connected r x).mono hSPT.le), ← ENNReal.coe_add] at hsum
      rw [← ENNReal.coe_inj.mp hsum]
      exact h1
    calc
      wdist (augGraph G hSPT.isTree r x) (augWeight G w hSPT.isTree r x)
          ⟨r, Or.inr rfl⟩ ⟨y, Or.inl hy⟩
          ≤ (walkWeight (augWeight G w hSPT.isTree r x)
              (SimpleGraph.Walk.cons hadj_rx qxy) : ℝ≥0∞) := wdist_le _ _
      _ = (augRootWeight G w hSPT.isTree r x x : ℝ≥0∞) +
            (walkWeight w ((hSPT.isTree.uniquePath x y).mapLe hSPT.le) : ℝ≥0∞) := by
          rw [walkWeight_cons, ENNReal.coe_add, hqxy,
            augWeight_of_left_root G w hSPT.isTree rfl hx]
      _ ≤ (wdistNN G w r x : ℝ≥0∞) + wdist G w x y := by
          rw [(hSPT.dist_eq_of_isAncestor hy).1]
          exact add_le_add (ENNReal.coe_le_coe.mpr hrx_le) le_rfl
      _ = wdist G w r y := by
          rw [coe_wdistNN ((hSPT.isTree.connected r x).mono hSPT.le)]
          exact (hSPT.dist_eq_of_isAncestor hy).2
  · refine le_wdist fun q ↦ ?_
    suffices ∀ (a b : AugVert hSPT.isTree r x)
        (q : (augGraph G hSPT.isTree r x).Walk a b),
        wdist G w a.1 b.1 ≤ (walkWeight (augWeight G w hSPT.isTree r x) q : ℝ≥0∞) from
      this ⟨r, Or.inr rfl⟩ ⟨y, Or.inl hy⟩ q
    intro a b q
    induction q with
    | nil => simp
    | @cons a b c hab q ih =>
      refine (wdist_triangle G w a.1 b.1 c.1).trans ?_
      rw [walkWeight_cons, ENNReal.coe_add]
      refine add_le_add ?_ ih
      rcases hab with ⟨ha, hb, hadj⟩ | ⟨har, hbn, _, hex⟩ | ⟨hbr, han, _, hex⟩
      · have han : a.1 ≠ r := ne_root_of_mem_sector hSPT.isTree hx ha
        have hbn : b.1 ≠ r := ne_root_of_mem_sector hSPT.isTree hx hb
        rw [augWeight_of_ne_root G w hSPT.isTree han hbn]
        exact wdist_le_of_adj w hadj
      · rw [augWeight_of_left_root G w hSPT.isTree har hbn]
        obtain ⟨u, _, huv, hwt⟩ := exists_augRootWeight_attainer (w := w) hSPT.isTree hex
        rw [hwt, har, ENNReal.coe_add, coe_wdistNN ((hSPT.isTree.connected r u).mono hSPT.le)]
        exact (wdist_triangle G w r u b.1).trans (add_le_add le_rfl (wdist_le_of_adj w huv))
      · rw [augWeight_of_right_root G w hSPT.isTree han hbr]
        obtain ⟨u, _, hua, hwt⟩ := exists_augRootWeight_attainer (w := w) hSPT.isTree hex
        rw [hwt, hbr, wdist_comm hw.symm, ENNReal.coe_add,
          coe_wdistNN ((hSPT.isTree.connected r u).mono hSPT.le)]
        exact (wdist_triangle G w r u a.1).trans (add_le_add le_rfl (wdist_le_of_adj w hua))

/-- The induced shortest-path tree of $G_r(x)$: the restriction of `T` to `T_r(x)` augmented by
the edge `(r, x)`. -/
def augTree {T : SimpleGraph V} (hT : T.IsTree) (r x : V) :
    SimpleGraph (AugVert hT r x) where
  Adj a b :=
    (a.1 ∈ hT.sector r x ∧ b.1 ∈ hT.sector r x ∧ T.Adj a.1 b.1) ∨
    (a.1 = r ∧ b.1 = x ∧ x ≠ r) ∨
    (b.1 = r ∧ a.1 = x ∧ x ≠ r)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨ha, hb, hab⟩ | ⟨hr, hx, hne⟩ | ⟨hr, hx, hne⟩
    · exact Or.inl ⟨hb, ha, hab.symm⟩
    · exact Or.inr (Or.inr ⟨hr, hx, hne⟩)
    · exact Or.inr (Or.inl ⟨hr, hx, hne⟩)⟩
  loopless := ⟨fun a ha ↦ by
    rcases ha with ⟨_, _, hab⟩ | ⟨hr, hx, hne⟩ | ⟨hr, hx, hne⟩
    · exact T.loopless.irrefl a.1 hab
    · exact hne (hx.symm.trans hr)
    · exact hne (hx.symm.trans hr)⟩

private theorem augTree_adj_of_mem_sector {T : SimpleGraph V} (hT : T.IsTree) {r x u v : V}
    (hu : u ∈ hT.sector r x) (hv : v ∈ hT.sector r x) (huv : T.Adj u v) :
    (augTree hT r x).Adj ⟨u, Or.inl hu⟩ ⟨v, Or.inl hv⟩ :=
  Or.inl ⟨hu, hv, huv⟩

private def mapSectorWalk {T : SimpleGraph V} (hT : T.IsTree) {r x : V} :
    ∀ {u v : V} (hu : u ∈ hT.sector r x) (hv : v ∈ hT.sector r x) (q : T.Walk u v),
      (∀ t ∈ q.support, t ∈ hT.sector r x) →
      (augTree hT r x).Walk ⟨u, Or.inl hu⟩ ⟨v, Or.inl hv⟩
  | _, _, _, _, .nil, _ => SimpleGraph.Walk.nil
  | _, _, hu, hv, .cons (v := m) huv q', hall =>
    have hv' : m ∈ hT.sector r x :=
      hall m (by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr q'.start_mem_support)
    SimpleGraph.Walk.cons (augTree_adj_of_mem_sector hT hu hv' huv)
      (mapSectorWalk hT hv' hv q' fun t ht ↦
        hall t (by rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr ht))

private theorem mapSectorWalk_support {T : SimpleGraph V} (hT : T.IsTree) {r x : V} :
    ∀ {u v : V} (hu : u ∈ hT.sector r x) (hv : v ∈ hT.sector r x) (q : T.Walk u v)
      (hall : ∀ t ∈ q.support, t ∈ hT.sector r x),
      (mapSectorWalk hT hu hv q hall).support.map Subtype.val = q.support
  | _, _, _, _, .nil, _ => rfl
  | _, _, hu, hv, .cons (v := m) huv q', hall => by
    have hv' : m ∈ hT.sector r x :=
      hall m (by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr q'.start_mem_support)
    dsimp only [mapSectorWalk]
    rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, List.map_cons]
    congr 1
    exact mapSectorWalk_support hT hv' hv q' fun t ht ↦
      hall t (by rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr ht)

private theorem mapSectorWalk_weight {G T : SimpleGraph V} {w : V → V → NNReal}
    {r x : V} (hSPT : IsShortestPathTree G w r T) (hx : x ≠ r)
    (hle : augTree hSPT.isTree r x ≤ augGraph G hSPT.isTree r x) :
    ∀ {u v : V} (hu : u ∈ hSPT.isTree.sector r x) (hv : v ∈ hSPT.isTree.sector r x)
      (q : T.Walk u v) (hall : ∀ t ∈ q.support, t ∈ hSPT.isTree.sector r x),
      walkWeight (augWeight G w hSPT.isTree r x)
        ((mapSectorWalk hSPT.isTree hu hv q hall).mapLe hle) =
        walkWeight w (q.mapLe hSPT.le)
  | _, _, _, _, .nil, _ => by simp [mapSectorWalk]
  | u', v', hu, hv, .cons (v := m) huv q', hall => by
    have hm : m ∈ hSPT.isTree.sector r x :=
      hall m (by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr q'.start_mem_support)
    have hu'n : u' ≠ r := ne_root_of_mem_sector hSPT.isTree hx hu
    have hmn : m ≠ r := ne_root_of_mem_sector hSPT.isTree hx hm
    rw [walkWeight_mapLe, walkWeight_mapLe]
    dsimp only [mapSectorWalk]
    rw [walkWeight_cons, walkWeight_cons, augWeight_of_ne_root G w hSPT.isTree hu'n hmn]
    congr 1
    have ih := mapSectorWalk_weight hSPT hx hle hm hv q' fun t ht ↦
      hall t (by rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr ht)
    simpa [walkWeight_mapLe] using ih

private def projAugTreeWalk {T : SimpleGraph V} (hT : T.IsTree) {r x : V} :
    ∀ {a b : AugVert hT r x} (p : (augTree hT r x).Walk a b),
      (⟨r, Or.inr rfl⟩ : AugVert hT r x) ∉ p.support → T.Walk a.1 b.1
  | _, _, .nil, _ => SimpleGraph.Walk.nil
  | a, _, .cons (v := b) hab p', hp =>
    have han : a.1 ≠ r := fun h ↦ hp (by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      exact Or.inl (Subtype.ext h.symm))
    have hp' : (⟨r, Or.inr rfl⟩ : AugVert hT r x) ∉ p'.support := fun h ↦ hp (by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      exact Or.inr h)
    have hbn : b.1 ≠ r := fun h ↦ hp' (by
      have hstart := p'.start_mem_support
      have hsub : (⟨r, Or.inr rfl⟩ : AugVert hT r x) = b := Subtype.ext h.symm
      rw [hsub]; exact hstart)
    have hTab : T.Adj a.1 b.1 := by
      rcases hab with ⟨_, _, hTadj⟩ | ⟨har, _, _⟩ | ⟨hbr, _, _⟩
      · exact hTadj
      · exact (han har).elim
      · exact (hbn hbr).elim
    SimpleGraph.Walk.cons hTab (projAugTreeWalk hT p' hp')

private theorem projAugTreeWalk_support {T : SimpleGraph V} (hT : T.IsTree) {r x : V} :
    ∀ {a b : AugVert hT r x} (p : (augTree hT r x).Walk a b)
      (hp : (⟨r, Or.inr rfl⟩ : AugVert hT r x) ∉ p.support),
      (projAugTreeWalk hT p hp).support = p.support.map Subtype.val
  | _, _, .nil, _ => rfl
  | _, _, .cons _ p', hp => by
    have hp' : (⟨r, Or.inr rfl⟩ : AugVert hT r x) ∉ p'.support := fun h ↦ hp (by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr h)
    simp only [projAugTreeWalk, SimpleGraph.Walk.support_cons, List.map_cons]
    congr 1
    exact projAugTreeWalk_support hT p' hp'

private theorem projAugTreeWalk_edges {T : SimpleGraph V} (hT : T.IsTree) {r x : V} :
    ∀ {a b : AugVert hT r x} (p : (augTree hT r x).Walk a b)
      (hp : (⟨r, Or.inr rfl⟩ : AugVert hT r x) ∉ p.support),
      (projAugTreeWalk hT p hp).edges = p.edges.map (Sym2.map Subtype.val)
  | _, _, .nil, _ => rfl
  | _, _, .cons _ p', hp => by
    have hp' : (⟨r, Or.inr rfl⟩ : AugVert hT r x) ∉ p'.support := fun h ↦ hp (by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr h)
    simp only [projAugTreeWalk, SimpleGraph.Walk.edges_cons, List.map_cons]
    congr 1
    exact projAugTreeWalk_edges hT p' hp'

private theorem projAugTreeWalk_length {T : SimpleGraph V} (hT : T.IsTree) {r x : V} :
    ∀ {a b : AugVert hT r x} (p : (augTree hT r x).Walk a b)
      (hp : (⟨r, Or.inr rfl⟩ : AugVert hT r x) ∉ p.support),
      (projAugTreeWalk hT p hp).length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ p', hp => by
    have hp' : (⟨r, Or.inr rfl⟩ : AugVert hT r x) ∉ p'.support := fun h ↦ hp (by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inr h)
    simp only [projAugTreeWalk, SimpleGraph.Walk.length_cons]
    congr 1
    exact projAugTreeWalk_length hT p' hp'

/-- `augTree hSPT.isTree r x` is a single-source shortest-path tree of `augGraph` rooted at `r`. -/
theorem isShortestPathTree_augTree [Finite V] {G T : SimpleGraph V} {w : V → V → NNReal}
    {r x : V} (hSPT : IsShortestPathTree G w r T) (hw : IsPosWeight G w) (hx : x ≠ r) :
    IsShortestPathTree (augGraph G hSPT.isTree r x) (augWeight G w hSPT.isTree r x)
      ⟨r, Or.inr rfl⟩ (augTree hSPT.isTree r x) := by
  classical
  have hr_not : r ∉ hSPT.isTree.sector r x := not_mem_sector_root hSPT.isTree hx
  have hpar_out : hSPT.isTree.treeParent r x ∉ hSPT.isTree.sector r x := by
    intro hmem
    have hchild := hSPT.isTree.isChild_treeParent hx
    exact hchild.ne (hSPT.isTree.isAncestor_antisymm hchild.isAncestor hmem)
  have hpar_adj : G.Adj (hSPT.isTree.treeParent r x) x :=
    hSPT.le (hSPT.isTree.adj_treeParent hx)
  have hle : augTree hSPT.isTree r x ≤ augGraph G hSPT.isTree r x := by
    intro a b hab
    rcases hab with ⟨ha, hb, hT⟩ | ⟨har, hbx, hne⟩ | ⟨hbr, hax, hne⟩
    · exact Or.inl ⟨ha, hb, hSPT.le hT⟩
    · exact Or.inr (Or.inl ⟨har, by rw [hbx]; exact hne,
        by rw [hbx]; exact hSPT.isTree.self_mem_sector r x,
        _, hpar_out, by rw [hbx]; exact hpar_adj⟩)
    · exact Or.inr (Or.inr ⟨hbr, by rw [hax]; exact hne,
        by rw [hax]; exact hSPT.isTree.self_mem_sector r x,
        _, hpar_out, by rw [hax]; exact hpar_adj⟩)
  have hadj_rx : (augTree hSPT.isTree r x).Adj
      ⟨r, Or.inr rfl⟩ ⟨x, Or.inl (hSPT.isTree.self_mem_sector r x)⟩ :=
    Or.inr (Or.inl ⟨rfl, rfl, hx⟩)
  have hreach_r : ∀ a : AugVert hSPT.isTree r x,
      (augTree hSPT.isTree r x).Reachable ⟨r, Or.inr rfl⟩ a := by
    intro a
    rcases a.2 with ha | har
    · let q := mapSectorWalk hSPT.isTree (hSPT.isTree.self_mem_sector r x) ha
        (hSPT.isTree.uniquePath x a.1) (fun t ht ↦ mem_sector_of_mem_uniquePath hSPT.isTree ha ht)
      exact ⟨SimpleGraph.Walk.cons hadj_rx q⟩
    · have : a = ⟨r, Or.inr rfl⟩ := Subtype.ext har
      rw [this]
  have hconn : (augTree hSPT.isTree r x).Connected := by
    have : Nonempty (AugVert hSPT.isTree r x) := ⟨⟨r, Or.inr rfl⟩⟩
    exact ⟨fun a b ↦ (hreach_r a).symm.trans (hreach_r b)⟩
  have hacyc : (augTree hSPT.isTree r x).IsAcyclic := by
    intro u c hc
    have hr_not_c : (⟨r, Or.inr rfl⟩ : AugVert hSPT.isTree r x) ∉ c.support := by
      intro hr_mem
      let c' := c.rotate ⟨r, Or.inr rfl⟩ hr_mem
      have hc' : c'.IsCycle := hc.rotate hr_mem
      have hlen3 : 3 ≤ c'.length := hc'.three_le_length
      have hadj1 : (augTree hSPT.isTree r x).Adj ⟨r, Or.inr rfl⟩ (c'.getVert 1) := by
        simpa using c'.adj_getVert_succ (i := 0) (by omega)
      have hadj2 : (augTree hSPT.isTree r x).Adj
          (c'.getVert (c'.length - 1)) ⟨r, Or.inr rfl⟩ := by
        have := c'.adj_getVert_succ (i := c'.length - 1) (by omega)
        have heq : c'.length - 1 + 1 = c'.length := by omega
        rw [heq, SimpleGraph.Walk.getVert_length] at this
        exact this
      have hval_eq : ∀ b : AugVert hSPT.isTree r x,
          (augTree hSPT.isTree r x).Adj ⟨r, Or.inr rfl⟩ b → b.1 = x := by
        intro b hb
        rcases hb with ⟨hr', _, _⟩ | ⟨_, hbx, _⟩ | ⟨_, hrx, _⟩
        · exact (hr_not hr').elim
        · exact hbx
        · exact (hx hrx.symm).elim
      have h1x : (c'.getVert 1).1 = x := hval_eq _ hadj1
      have h2x : (c'.getVert (c'.length - 1)).1 = x := hval_eq _ hadj2.symm
      have heq : c'.getVert 1 = c'.getVert (c'.length - 1) := Subtype.ext (h1x.trans h2x.symm)
      have hnodup : c'.support.tail.Nodup := hc'.support_nodup
      have htail_len : c'.support.tail.length = c'.length := by
        simp [SimpleGraph.Walk.length_support]
      have h1_lt : 0 < c'.support.tail.length := by omega
      have h2_lt : c'.length - 2 < c'.support.tail.length := by omega
      have hget1 : c'.support.tail[0]'h1_lt = c'.getVert 1 := by
        rw [List.getElem_tail]
        have hopt := SimpleGraph.Walk.getVert_eq_support_getElem? c' (n := 1) (by omega)
        rw [List.getElem?_eq_getElem (by rw [SimpleGraph.Walk.length_support]; omega)] at hopt
        exact (Option.some.inj hopt).symm
      have hget2 : c'.support.tail[c'.length - 2]'h2_lt = c'.getVert (c'.length - 1) := by
        rw [List.getElem_tail]
        have hidx : c'.length - 2 + 1 = c'.length - 1 := by omega
        simp only [hidx]
        have hopt :=
          SimpleGraph.Walk.getVert_eq_support_getElem? c' (n := c'.length - 1) (by omega)
        rw [List.getElem?_eq_getElem (by rw [SimpleGraph.Walk.length_support]; omega)] at hopt
        exact (Option.some.inj hopt).symm
      have hidx_eq : (0 : ℕ) = c'.length - 2 :=
        (List.Nodup.getElem_inj_iff hnodup).mp (hget1.trans (heq.trans hget2.symm))
      omega
    have hcycT : (projAugTreeWalk hSPT.isTree c hr_not_c).IsCycle := by
      have htrail : (projAugTreeWalk hSPT.isTree c hr_not_c).IsTrail := ⟨by
        rw [projAugTreeWalk_edges]
        exact hc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)⟩
      have hne_nil : projAugTreeWalk hSPT.isTree c hr_not_c ≠ SimpleGraph.Walk.nil := by
        intro hnil
        have hlen3 : 3 ≤ c.length := hc.three_le_length
        have h0 : (projAugTreeWalk hSPT.isTree c hr_not_c).length = 0 := by rw [hnil]; rfl
        rw [projAugTreeWalk_length] at h0
        omega
      have hnd : (projAugTreeWalk hSPT.isTree c hr_not_c).support.tail.Nodup := by
        have htail : (projAugTreeWalk hSPT.isTree c hr_not_c).support.tail =
            c.support.tail.map Subtype.val := by
          rw [projAugTreeWalk_support, List.map_tail]
        rw [htail]
        exact hc.support_nodup.map Subtype.val_injective
      exact ⟨⟨htrail, hne_nil⟩, hnd⟩
    exact hSPT.isTree.isAcyclic (projAugTreeWalk hSPT.isTree c hr_not_c) hcycT
  have htree : (augTree hSPT.isTree r x).IsTree := ⟨hconn, hacyc⟩
  refine ⟨hle, htree, fun v ↦ ?_⟩
  rcases v.2 with hv | hvr
  · let qS := mapSectorWalk hSPT.isTree (hSPT.isTree.self_mem_sector r x) hv
      (hSPT.isTree.uniquePath x v.1) (fun t ht ↦ mem_sector_of_mem_uniquePath hSPT.isTree hv ht)
    let p : (augTree hSPT.isTree r x).Walk ⟨r, Or.inr rfl⟩ v :=
      SimpleGraph.Walk.cons hadj_rx qS
    have hp_path : p.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hr_mem
        have : r ∈ qS.support.map Subtype.val := List.mem_map.mpr ⟨⟨r, Or.inr rfl⟩, hr_mem, rfl⟩
        rw [mapSectorWalk_support] at this
        exact hr_not (mem_sector_of_mem_uniquePath hSPT.isTree hv this)
      · have hnd : (qS.support.map Subtype.val).Nodup := by
          rw [mapSectorWalk_support]
          exact (hSPT.isTree.uniquePath_isPath x v.1).support_nodup
        exact List.Nodup.of_map Subtype.val hnd
    have huniq : htree.uniquePath ⟨r, Or.inr rfl⟩ v = p :=
      (htree.uniquePath_eq_of_isPath hp_path).symm
    rw [huniq, wdist_augGraph_eq hSPT hw hx hv]
    have hrx_eq : (augRootWeight G w hSPT.isTree r x x : ℝ≥0∞) = wdist G w r x := by
      refine le_antisymm ?_ ?_
      · have h1 := augRootWeight_le (w := w) hSPT.isTree hpar_out hpar_adj
        have hchild := hSPT.isTree.isChild_treeParent hx
        have hsum := (hSPT.dist_eq_of_isAncestor hchild.isAncestor).2
        have hadj_dist : wdist G w (hSPT.isTree.treeParent r x) x =
            (w (hSPT.isTree.treeParent r x) x : ℝ≥0∞) := by
          have hp_eq : hSPT.isTree.uniquePath (hSPT.isTree.treeParent r x) x =
              SimpleGraph.Walk.cons hchild.adj SimpleGraph.Walk.nil :=
            (hSPT.isTree.uniquePath_eq_of_isPath
              (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hchild.ne]))).symm
          have h2 := (hSPT.dist_eq_of_isAncestor hchild.isAncestor).1
          rw [hp_eq] at h2
          simpa using h2.symm
        rw [hadj_dist, ← coe_wdistNN ((hSPT.isTree.connected r _).mono hSPT.le),
          ← coe_wdistNN ((hSPT.isTree.connected r x).mono hSPT.le), ← ENNReal.coe_add] at hsum
        rw [← coe_wdistNN ((hSPT.isTree.connected r x).mono hSPT.le), ← ENNReal.coe_inj.mp hsum]
        exact ENNReal.coe_le_coe.mpr h1
      · obtain ⟨u, _, hux, hwt⟩ := exists_augRootWeight_attainer (w := w) hSPT.isTree
          ⟨_, hpar_out, hpar_adj⟩
        rw [hwt, ENNReal.coe_add, coe_wdistNN ((hSPT.isTree.connected r u).mono hSPT.le)]
        exact (wdist_triangle G w r u x).trans (add_le_add le_rfl (wdist_le_of_adj w hux))
    have hqS_wt : walkWeight (augWeight G w hSPT.isTree r x) qS =
        walkWeight w ((hSPT.isTree.uniquePath x v.1).mapLe hSPT.le) := by
      have h := mapSectorWalk_weight hSPT hx hle (hSPT.isTree.self_mem_sector r x) hv
        (hSPT.isTree.uniquePath x v.1) (fun t ht ↦ mem_sector_of_mem_uniquePath hSPT.isTree hv ht)
      simpa [qS, walkWeight_mapLe] using h
    calc
      (walkWeight (augWeight G w hSPT.isTree r x) (p.mapLe hle) : ℝ≥0∞)
          = (augRootWeight G w hSPT.isTree r x x : ℝ≥0∞) +
              (walkWeight w ((hSPT.isTree.uniquePath x v.1).mapLe hSPT.le) : ℝ≥0∞) := by
            rw [walkWeight_mapLe, walkWeight_cons, ENNReal.coe_add, hqS_wt,
              augWeight_of_left_root G w hSPT.isTree rfl hx]
      _ = wdist G w r x + wdist G w x v.1 := by
            rw [hrx_eq, (hSPT.dist_eq_of_isAncestor hv).1]
      _ = wdist G w r v.1 := (hSPT.dist_eq_of_isAncestor hv).2
  · have hv_eq : v = ⟨r, Or.inr rfl⟩ := Subtype.ext hvr
    subst hv_eq
    simp

/-- The number of edges in $G_r(x)$ is at most $|E(T_r(x))|$, the number of edges of `G` with
at least one endpoint in $T_r(x)$. -/
theorem ncard_edgeSet_augGraph_le [Finite V] {G T : SimpleGraph V} (hT : T.IsTree)
    {r x : V} (hx : x ≠ r) :
    (augGraph G hT r x).edgeSet.ncard ≤ (incidentEdges G (hT.sector r x)).ncard := by
  classical
  have hr_not : r ∉ hT.sector r x := not_mem_sector_root hT hx
  have hex_orig : ∀ e ∈ (augGraph G hT r x).edgeSet,
      ∃ e' ∈ incidentEdges G (hT.sector r x),
        (∃ a b : AugVert hT r x, e = s(a, b) ∧ a.1 ∈ hT.sector r x ∧ b.1 ∈ hT.sector r x ∧
          e' = s(a.1, b.1)) ∨
        (∃ b : AugVert hT r x, e = s(⟨r, Or.inr rfl⟩, b) ∧ b.1 ∈ hT.sector r x ∧
          ∃ u, u ∉ hT.sector r x ∧ e' = s(u, b.1)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : (augGraph G hT r x).Adj a b := he
      rcases hab with ⟨ha, hb, hG⟩ | ⟨har, _, hb, u, hu, huv⟩ | ⟨hbr, _, ha, u, hu, hua⟩
      · exact ⟨s(a.1, b.1), ⟨hG, a.1, by simp, ha⟩, Or.inl ⟨a, b, rfl, ha, hb, rfl⟩⟩
      · refine ⟨s(u, b.1), ⟨huv, b.1, by simp, hb⟩,
          Or.inr ⟨b, ?_, hb, u, hu, rfl⟩⟩
        congr 1; exact Subtype.ext har
      · refine ⟨s(u, a.1), ⟨hua, a.1, by simp, ha⟩,
          Or.inr ⟨a, ?_, ha, u, hu, rfl⟩⟩
        rw [Sym2.eq_swap]; congr 1; exact Subtype.ext hbr
  let f : Sym2 (AugVert hT r x) → Sym2 V := fun e ↦
    if he : e ∈ (augGraph G hT r x).edgeSet then Classical.choose (hex_orig e he) else s(r, r)
  have hfin1 : (augGraph G hT r x).edgeSet.Finite := Set.toFinite _
  have hfin2 : (incidentEdges G (hT.sector r x)).Finite := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ hfin1, Set.ncard_eq_toFinset_card _ hfin2]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro e he
    have he' : e ∈ (augGraph G hT r x).edgeSet := hfin1.mem_toFinset.mp he
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset, f, he', ↓reduceDIte]
    exact (Classical.choose_spec (hex_orig e he')).1
  · intro e₁ he₁ e₂ he₂ hfeq
    have he₁' : e₁ ∈ (augGraph G hT r x).edgeSet := hfin1.mem_toFinset.mp he₁
    have he₂' : e₂ ∈ (augGraph G hT r x).edgeSet := hfin1.mem_toFinset.mp he₂
    have hsp₁ := (Classical.choose_spec (hex_orig e₁ he₁')).2
    have hsp₂ := (Classical.choose_spec (hex_orig e₂ he₂')).2
    simp only [f, he₁', he₂', ↓reduceDIte] at hfeq
    rcases hsp₁ with ⟨a₁, b₁, rfl, ha₁, hb₁, hf₁⟩ | ⟨b₁, rfl, hb₁, u₁, hu₁, hf₁⟩ <;>
    rcases hsp₂ with ⟨a₂, b₂, rfl, ha₂, hb₂, hf₂⟩ | ⟨b₂, rfl, hb₂, u₂, hu₂, hf₂⟩
    · rw [hf₁, hf₂, Sym2.eq_iff] at hfeq
      rcases hfeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Subtype.ext h1, Subtype.ext h2]
      · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
    · exfalso
      rw [hf₁, hf₂, Sym2.eq_iff] at hfeq
      rcases hfeq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hu₂ (h1 ▸ ha₁)
      · exact hu₂ (h2 ▸ hb₁)
    · exfalso
      rw [hf₁, hf₂, Sym2.eq_iff] at hfeq
      rcases hfeq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hu₁ (h1.symm ▸ ha₂)
      · exact hu₁ (h1.symm ▸ hb₂)
    · rw [hf₁, hf₂, Sym2.eq_iff] at hfeq
      rcases hfeq with ⟨_, h2⟩ | ⟨h1, _⟩
      · rw [Subtype.ext h2]
      · exact (hu₁ (h1.symm ▸ hb₂)).elim

end AugmentedSubgraph

end Papers.arxiv_1001_0824

end
