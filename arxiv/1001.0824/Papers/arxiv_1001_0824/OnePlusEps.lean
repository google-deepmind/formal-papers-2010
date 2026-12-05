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
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Theorem 4.5 Single-Source Path Oracle

This module formalizes **Theorem 4.5** (`\label{main-theorem-1+epsilon}`, `main.tex:655-662`) of
Khanna and Baswana (`arXiv:1001.0824`): a concrete $O(n \frac{\log n}{\epsilon^3})$-space data
structure (`EpsPathOracle`) for any finite unweighted graph $G$, source $r \in V$, and
$\epsilon > 0$, combining Type I 1-hop special-vertex pointers, compressed Type II explicit
detours, and the Section 3 `uchild` detour table to report $(1+\epsilon)$-approximate avoiding
shortest walks from $r$ to any $z \in V$ avoiding any failed vertex $x \in V$.
-/

open scoped ENNReal BigOperators

public section

namespace Papers.arxiv_1001_0824


section OnePlusEpsPathOracle

variable {V : Type*}

/-- Predicate asserting that `x ≺ v'` admits a Type II shortest detour to `v` relative to `v'`. -/
def HasTypeIIDetour {G T : SimpleGraph V} {r : V}
    (hBFS : IsShortestPathTree G (fun _ _ ↦ 1) r T) (v v' x : V) : Prop :=
  ∃ (a b : V) (pab : G.Walk a b),
    IsShortestDetour hBFS x v a b pab ∧ T.dist r v' < T.dist r b

/-- Concrete data structure for **Theorem 4.5 (`\label{main-theorem-1+epsilon}`,
`main.tex:655-662`)**: stores the BFS tree on `r`'s connected component, the exact `uchild`
avoiding walk table (backed by Section 3's $O(n \log n)$ oracle), and for each special vertex
$v \in S$ its previous special ancestor $v'$, Type I 1-hop pointer table of size
$\mathrm{level}(v)$, and compressed explicit Type II detours of length
$< \frac{1}{\epsilon'}\mathrm{level}(v)$. -/
structure EpsPathOracle [Fintype V] (G : SimpleGraph V) (r : V) (ε : ℝ) where
  /-- Internal accuracy parameter $\epsilon' = \min(\epsilon / 6, 1 / 2) \in (0, 1/2]$. -/
  eps' : ℝ
  /-- Proof that `0 < eps' ∧ eps' < 1`. -/
  eps'_bounds : 0 < eps' ∧ eps' < 1
  /-- Fintype instance on the reachable component `R = {v | G.Reachable r v}`. -/
  compFintype : Fintype ({v : V | G.Reachable r v} : Set V)
  /-- BFS spanning tree on `G.induce R`. -/
  compTree : SimpleGraph ({v : V | G.Reachable r v} : Set V)
  /-- Proof that `compTree` is a unit-weight shortest-path tree rooted at `r`. -/
  compBFS : IsShortestPathTree (G.induce {v : V | G.Reachable r v}) (fun _ _ ↦ 1)
    ⟨r, SimpleGraph.Reachable.refl r⟩ compTree
  /-- Exact avoiding walk $\mathbf{P}(r, c, \mathrm{parent}(c))$ for each non-root vertex `c`. -/
  parentAvoidWalk : ∀ c : ({v : V | G.Reachable r v} : Set V),
    c ≠ ⟨r, SimpleGraph.Reachable.refl r⟩ →
    Option {p : (G.induce {v : V | G.Reachable r v}).Walk ⟨r, SimpleGraph.Reachable.refl r⟩ c //
      compBFS.isTree.treeParent ⟨r, SimpleGraph.Reachable.refl r⟩ c ∉ p.support}
  /-- Previous special ancestor `v'` for each special vertex `v ∈ S \ {r}`. -/
  prevSpecial : ({v : V | G.Reachable r v} : Set V) → ({v : V | G.Reachable r v} : Set V)
  /-- For each special vertex `v` and ancestor depth `d < level(v)`, optional 1-hop Type I
  pointer to a shallower special ancestor `w ∈ S`. -/
  typeIPtr : ∀ v : ({v : V | G.Reachable r v} : Set V), Fin (compTree.dist
    ⟨r, SimpleGraph.Reachable.refl r⟩ v) → Option ({v : V | G.Reachable r v} : Set V)
  /-- For each special vertex `v`, the finite list of compressed explicit Type II detours, each
  stored as a triple `(thresholdDepth, walk)` (where `walk` avoids every ancestor at depth
  `∈ [thresholdDepth, level(v')]`). -/
  typeIIDetours : ∀ v : ({v : V | G.Reachable r v} : Set V),
    List (ℕ × (G.induce {v : V | G.Reachable r v}).Walk ⟨r, SimpleGraph.Reachable.refl r⟩ v)
  /-- Total stored words across the base $O(n \log n)$ tree/uchild table, the Type I pointer
  arrays of length $\mathrm{level}(v)$ per $v \in S$, and the explicit Type II walk vertices. -/
  spaceWords : ℕ :=
    let _ := compFintype
    4 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) +
      ∑ v ∈ (Set.toFinite
          (specialSet compBFS.isTree ⟨r, SimpleGraph.Reachable.refl r⟩ eps')).toFinset,
        (compTree.dist ⟨r, SimpleGraph.Reachable.refl r⟩ v +
          ((typeIIDetours v).map (fun e ↦ e.2.length + 1)).sum)
  /-- Proof that `spaceWords` matches the concrete table-size formula. -/
  spaceWords_eq : spaceWords =
    let _ := compFintype
    4 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) +
      ∑ v ∈ (Set.toFinite
          (specialSet compBFS.isTree ⟨r, SimpleGraph.Reachable.refl r⟩ eps')).toFinset,
        (compTree.dist ⟨r, SimpleGraph.Reachable.refl r⟩ v +
          ((typeIIDetours v).map (fun e ↦ e.2.length + 1)).sum)

/-- Direct (non-Type-I) query at a special vertex `v` for a strict ancestor `x ≺ v`: uses the
`uchild(x)` walk if `v' ⪯ x` or no stored Type II detour is shorter, otherwise selects the
shortest stored Type II detour avoiding `x`. -/
noncomputable def EpsPathOracle.querySpecialDirect [Fintype V] {G : SimpleGraph V} {r : V} {ε : ℝ}
    (O : EpsPathOracle G r ε) (v x : ({v : V | G.Reachable r v} : Set V))
    (hxv : O.compBFS.isTree.IsAncestor ⟨r, SimpleGraph.Reachable.refl r⟩ x v)
    (hne : x ≠ v) :
    Option ((G.induce {v : V | G.Reachable r v}).Walk ⟨r, SimpleGraph.Reachable.refl r⟩ v) := by
  classical
  let rR : ({v : V | G.Reachable r v} : Set V) := ⟨r, SimpleGraph.Reachable.refl r⟩
  let c := childToward O.compBFS.isTree rR x v
  have hxc : O.compBFS.isTree.IsChild rR x c := isChild_childToward O.compBFS.isTree hxv hne
  have hcr : c ≠ rR := by
    intro h
    have hd := (O.compBFS.isTree.isChild_iff_adj_and_dist_eq.mp hxc).2
    rw [h, SimpleGraph.dist_self] at hd
    omega
  let uchildOpt : Option ((G.induce {v : V | G.Reachable r v}).Walk rR v) :=
    (O.parentAvoidWalk c hcr).map fun ⟨q, _⟩ ↦
      q.append ((O.compBFS.isTree.uniquePath c v).mapLe O.compBFS.le)
  let validII := (O.typeIIDetours v).filter fun e ↦ x ∉ e.2.support
  exact match validII with
  | [] => uchildOpt
  | e0 :: es =>
    let bestII := es.foldl (fun acc e ↦ if e.2.length < acc.2.length then e else acc) e0
    match uchildOpt with
    | none => some bestII.2
    | some uWalk =>
      if bestII.2.length ≤ uWalk.length then some bestII.2 else some uWalk

/-- Full query at a special vertex `v` for a strict ancestor `x ≺ v`: checks the 1-hop Type I
pointer first, otherwise falls back to `querySpecialDirect`. -/
noncomputable def EpsPathOracle.querySpecial [Fintype V] {G : SimpleGraph V} {r : V} {ε : ℝ}
    (O : EpsPathOracle G r ε) (v x : ({v : V | G.Reachable r v} : Set V))
    (hxv : O.compBFS.isTree.IsAncestor ⟨r, SimpleGraph.Reachable.refl r⟩ x v)
    (hne : x ≠ v) :
    Option ((G.induce {v : V | G.Reachable r v}).Walk ⟨r, SimpleGraph.Reachable.refl r⟩ v) := by
  classical
  let rR : ({v : V | G.Reachable r v} : Set V) := ⟨r, SimpleGraph.Reachable.refl r⟩
  have hlt : O.compTree.dist rR x < O.compTree.dist rR v := by
    have := O.compBFS.isTree.vertexLength_lt_of_isAncestor_ne hxv hne
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
    exact this
  exact match O.typeIPtr v ⟨O.compTree.dist rR x, hlt⟩ with
  | some w =>
    if hw : O.compBFS.isTree.IsAncestor rR x w ∧ x ≠ w ∧ O.compBFS.isTree.IsAncestor rR w v then
      (O.querySpecialDirect w x hw.1 hw.2.1).map fun q ↦
        q.append ((O.compBFS.isTree.uniquePath w v).mapLe O.compBFS.le)
    else
      O.querySpecialDirect v x hxv hne
  | none =>
    O.querySpecialDirect v x hxv hne

/-- Full query algorithm of **Theorem 4.5 (`main.tex:647-662`)** for any target `z : V` and any
failed vertex `x : V`: classifies `z` and `x` via the BFS tree and nearest special ancestor
`S(z)`, returning a $(1+\epsilon)$-approximate avoiding walk from `r` to `z`. -/
noncomputable def EpsPathOracle.queryWalk [Fintype V] {G : SimpleGraph V} {r : V} {ε : ℝ}
    (O : EpsPathOracle G r ε) (z x : V) : Option (G.Walk r z) := by
  classical
  let _ := O.compFintype
  let rR : ({v : V | G.Reachable r v} : Set V) := ⟨r, SimpleGraph.Reachable.refl r⟩
  exact if hz : G.Reachable r z then
    if hx : G.Reachable r x then
      let zR : ({v : V | G.Reachable r v} : Set V) := ⟨z, hz⟩
      let xR : ({v : V | G.Reachable r v} : Set V) := ⟨x, hx⟩
      if hxz : O.compBFS.isTree.IsAncestor rR xR zR then
        if hne : xR = zR then none
        else if hxr : xR = rR then none
        else if zR ∈ specialSet O.compBFS.isTree rR O.eps' then
          (O.querySpecial zR xR hxz hne).map liftUWalk
        else
          let u := nearestSpecial O.compBFS.isTree rR O.eps' zR
          if hxu : O.compBFS.isTree.IsAncestor rR xR u ∧ xR ≠ u then
            ((O.querySpecial u xR hxu.1 hxu.2).map fun q ↦
              q.append ((O.compBFS.isTree.uniquePath u zR).mapLe O.compBFS.le)).map liftUWalk
          else
            let c := childToward O.compBFS.isTree rR xR zR
            have hxc : O.compBFS.isTree.IsChild rR xR c :=
              isChild_childToward O.compBFS.isTree hxz hne
            have hcr : c ≠ rR := by
              intro h
              have hd := (O.compBFS.isTree.isChild_iff_adj_and_dist_eq.mp hxc).2
              rw [h, SimpleGraph.dist_self] at hd
              omega
            ((O.parentAvoidWalk c hcr).map fun ⟨q, _⟩ ↦
              q.append ((O.compBFS.isTree.uniquePath c zR).mapLe O.compBFS.le)).map liftUWalk
      else
        some (liftUWalk ((O.compBFS.isTree.uniquePath rR zR).mapLe O.compBFS.le))
    else
      some (liftUWalk ((O.compBFS.isTree.uniquePath rR ⟨z, hz⟩).mapLe O.compBFS.le))
  else none

/-- Helper for `List.foldl` minimum walk length. -/
private theorem foldl_min_walk_mem_and_le {G : SimpleGraph V} {r v : V}
    (es : List (ℕ × G.Walk r v)) (e0 : ℕ × G.Walk r v) :
    let best := es.foldl (fun acc e ↦ if e.2.length < acc.2.length then e else acc) e0
    best ∈ e0 :: es ∧ ∀ e ∈ e0 :: es, best.2.length ≤ e.2.length := by
  induction es generalizing e0 with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons]
    split_ifs with hlt
    · obtain ⟨hmem, hmin⟩ := ih a
      refine ⟨List.mem_cons_of_mem e0 hmem, fun e he ↦ ?_⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact (hmin a (List.mem_cons_self ..)).trans (le_of_lt hlt)
      · exact hmin e he'
    · obtain ⟨hmem, hmin⟩ := ih e0
      refine ⟨?_, fun e he ↦ ?_⟩
      · rcases List.mem_cons.mp hmem with h | hmem'
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem e0 (List.mem_cons_of_mem a hmem')
      · rcases List.mem_cons.mp he with he0 | he'
        · rw [he0]; exact hmin e0 (List.mem_cons_self ..)
        · rcases List.mem_cons.mp he' with hea | he''
          · rw [hea]; exact (hmin e0 (List.mem_cons_self ..)).trans (not_lt.mp hlt)
          · exact hmin e (List.mem_cons_of_mem e0 he'')

/-- Step 2 helper for Theorem 4.5: existence of the previous special ancestor `v'` of `v` such that
every strict ancestor `x` with `v' ⪯ x ≺ v` satisfies `dist(uchild(x), v) ≤ ε' dist(r, v)`. -/
private theorem prevS_exists {R : Type*} [Finite R] {GR TR : SimpleGraph R} {rR : R}
    (hBFS : IsShortestPathTree GR (fun _ _ ↦ 1) rR TR) {ε' : ℝ} (hε'0 : 0 < ε') (v : R) :
    ∃ v' : R,
      hBFS.isTree.IsAncestor rR v' v ∧ v' ∈ specialSet hBFS.isTree rR ε' ∧
      (v ∈ specialSet hBFS.isTree rR ε' → v ≠ rR →
        (∀ x : R, hBFS.isTree.IsAncestor rR v' x → hBFS.isTree.IsAncestor rR x v → x ≠ v →
          (TR.dist (childToward hBFS.isTree rR x v) v : ℝ) ≤ ε' * (TR.dist rR v : ℝ)) ∧
        (TR.dist rR v' < TR.dist rR v ∨ TR.dist rR v = 1)) := by
  classical
  let S := specialSet hBFS.isTree rR ε'
  by_cases hv : v ∈ S ∧ v ≠ rR
  · obtain ⟨⟨i, hi⟩, hsec⟩ := (mem_specialSet_iff_of_ne hBFS.isTree hv.2).mp hv.1
    let Iset := (Finset.range (i + 1)).filter fun j ↦ Nat.floor ((1 + ε') ^ j) = TR.dist rR v
    have hIne : Iset.Nonempty := ⟨i, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self i), hi⟩⟩
    obtain ⟨j, hjI, hjmin⟩ := Iset.exists_min_image id hIne
    have hj_eq : Nat.floor ((1 + ε') ^ j) = TR.dist rR v := (Finset.mem_filter.mp hjI).2
    by_cases hj0 : j = 0
    · subst hj0
      have hdv1 : TR.dist rR v = 1 := by simpa using hj_eq.symm
      refine ⟨rR, hBFS.isTree.isAncestor_root rR v, root_mem_specialSet hBFS.isTree rR ε',
        fun _ _ ↦ ⟨fun x _ hxv hne ↦ ?_, Or.inr hdv1⟩⟩
      have hdx0 : TR.dist rR x = 0 := by
        have := hBFS.isTree.vertexLength_lt_of_isAncestor_ne hxv hne
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
        omega
      have hcd : TR.dist rR (childToward hBFS.isTree rR x v) = 1 := by
        have hch := isChild_childToward hBFS.isTree hxv hne
        rw [(hBFS.isTree.isChild_iff_adj_and_dist_eq.mp hch).2]; omega
      have hcv : childToward hBFS.isTree rR x v = v :=
        hBFS.isTree.isAncestor_antisymm (childToward_isAncestor hBFS.isTree)
          (isAncestor_of_isAncestor_of_dist_le hBFS.isTree (hBFS.isTree.isAncestor_refl rR v)
            (childToward_isAncestor hBFS.isTree) (by omega))
      rw [hcv, SimpleGraph.dist_self, Nat.cast_zero]
      positivity
    · set ℓ' := Nat.floor ((1 + ε') ^ (j - 1))
      have hℓ'_le : ℓ' ≤ TR.dist rR v := by
        rw [← hj_eq]
        exact Nat.floor_mono (pow_le_pow_right₀ (by linarith) (Nat.sub_le j 1))
      have hℓ'_lt : ℓ' < TR.dist rR v := by
        refine lt_of_le_of_ne hℓ'_le fun heq ↦ ?_
        have hj_lt : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjI).1)
        have hmem : j - 1 ∈ Iset := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), heq⟩
        have := hjmin (j - 1) hmem
        dsimp only [id] at this
        omega
      let v' := ancestorAtDepth hBFS.isTree rR v ℓ'
      have hv'v : hBFS.isTree.IsAncestor rR v' v := ancestorAtDepth_isAncestor hBFS.isTree rR v ℓ'
      have hdv' : TR.dist rR v' = ℓ' := dist_ancestorAtDepth hBFS.isTree hℓ'_le
      have hv'_S : v' ∈ S := by
        by_cases hv'r : v' = rR
        · exact hv'r ▸ root_mem_specialSet hBFS.isTree rR ε'
        · rw [mem_specialSet_iff_of_ne hBFS.isTree hv'r]
          refine ⟨⟨j - 1, hdv'.symm⟩, ?_⟩
          have hsub : hBFS.isTree.sector rR v ⊆ hBFS.isTree.sector rR v' := fun w hw ↦
            hBFS.isTree.isAncestor_trans hv'v hw
          have hcard_le : (hBFS.isTree.sector rR v).ncard ≤ (hBFS.isTree.sector rR v').ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
          have hle_d : (TR.dist rR v' : ℝ) ≤ (TR.dist rR v : ℝ) := by
            rw [hdv']; exact_mod_cast hℓ'_le
          have h1 : ε' * (TR.dist rR v' : ℝ) ≤ ε' * (TR.dist rR v : ℝ) :=
            mul_le_mul_of_nonneg_left hle_d hε'0.le
          exact (h1.trans hsec).trans (by exact_mod_cast hcard_le)
      refine ⟨v', hv'v, hv'_S, fun _ _ ↦ ⟨fun x hv'x hxv hne ↦ ?_, Or.inl (by omega)⟩⟩
      let c := childToward hBFS.isTree rR x v
      have hxc := isChild_childToward hBFS.isTree hxv hne
      have hcv := childToward_isAncestor hBFS.isTree (r := rR) (x := x) (v := v)
      have hdc : TR.dist rR c = TR.dist rR x + 1 :=
        (hBFS.isTree.isChild_iff_adj_and_dist_eq.mp hxc).2
      have hdx_ge : ℓ' ≤ TR.dist rR x := by
        have := hBFS.isTree.vertexLength_le_of_isAncestor hv'x
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def, hdv'] at this
        exact this
      have hcv_eq : TR.dist c v = TR.dist rR v - TR.dist rR c := by
        have happ := hBFS.isTree.uniquePath_append_of_mem_support hcv
        have hlen := congrArg SimpleGraph.Walk.length happ
        rw [SimpleGraph.Walk.length_append, hBFS.isTree.uniquePath_length_eq_dist rR c,
          hBFS.isTree.uniquePath_length_eq_dist c v,
          hBFS.isTree.uniquePath_length_eq_dist rR v] at hlen
        omega
      have hpow_lt : (1 + ε') ^ (j - 1) < (ℓ' : ℝ) + 1 := Nat.lt_floor_add_one _
      have hpow_ge : (TR.dist rR v : ℝ) ≤ (1 + ε') ^ j := by
        have hcast : (TR.dist rR v : ℝ) = (Nat.floor ((1 + ε') ^ j) : ℝ) := by
          exact_mod_cast hj_eq.symm
        rw [hcast]
        exact Nat.floor_le (by positivity)
      have hj_succ : (1 + ε') ^ j = (1 + ε') * (1 + ε') ^ (j - 1) := by
        have : j - 1 + 1 = j := by omega
        conv_lhs => rw [← this, pow_succ, mul_comm]
      have hmul : (TR.dist rR v : ℝ) < (1 + ε') * ((ℓ' : ℝ) + 1) := by nlinarith
      have hdc_le_v : TR.dist rR c ≤ TR.dist rR v := by
        have := hBFS.isTree.vertexLength_le_of_isAncestor hcv
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
        exact this
      have hcv_le_sub : (TR.dist c v : ℝ) ≤ (TR.dist rR v : ℝ) - ((ℓ' : ℝ) + 1) := by
        rw [hcv_eq, Nat.cast_sub hdc_le_v]
        have : ((ℓ' + 1 : ℕ) : ℝ) ≤ (TR.dist rR c : ℝ) := by
          exact_mod_cast (by omega : ℓ' + 1 ≤ TR.dist rR c)
        push_cast at this
        linarith
      nlinarith
  · exact ⟨rR, hBFS.isTree.isAncestor_root rR v, root_mem_specialSet hBFS.isTree rR ε',
      fun h1 h2 ↦ (hv ⟨h1, h2⟩).elim⟩

/-- Step 3 helper for Theorem 4.5: compressed list of explicit Type II detours at `v` for
ancestors `x ⪯ prevS v` with `δ(r, v, x) < level(v) / ε'`. -/
private theorem detII_exists {R : Type*} [Fintype R] {GR TR : SimpleGraph R} {rR : R}
    (hBFS : IsShortestPathTree GR (fun _ _ ↦ 1) rR TR) {ε' : ℝ} (hε'0 : 0 < ε')
    (prevS : R → R) (hprev_anc : ∀ v : R, hBFS.isTree.IsAncestor rR (prevS v) v) (v : R) :
    ∃ L : List (ℕ × GR.Walk rR v),
      (L.map (fun e ↦ e.2.length + 1)).sum ≤
        (Nat.floor (Real.log (Fintype.card R : ℝ) / Real.log (1 + ε')) + 1) *
          (Nat.floor ((TR.dist rR v : ℝ) / ε') + 1) ∧
      (∀ e ∈ L, ∀ x : R, hBFS.isTree.IsAncestor rR x (prevS v) →
        e.1 ≤ TR.dist rR x → x ∉ e.2.support) ∧
      (v ∈ specialSet hBFS.isTree rR ε' → v ≠ rR → ∀ x : R,
        hBFS.isTree.IsAncestor rR x (prevS v) → HasTypeIIDetour hBFS v (prevS v) x →
        ∀ d : ℕ, edistAvoid GR x rR v = (d : ℕ∞) → (d : ℝ) < (TR.dist rR v : ℝ) / ε' →
          ∃ e ∈ L, x ∉ e.2.support ∧ (e.2.length : ℝ) ≤ (1 + ε') * (d : ℝ)) := by
  classical
  let S := specialSet hBFS.isTree rR ε'
  by_cases hv : v ∈ S ∧ v ≠ rR
  · let v' := prevS v
    have hv'v : hBFS.isTree.IsAncestor rR v' v := hprev_anc v
    let P_short (k : ℕ) : Prop :=
      k ≤ TR.dist rR v' ∧
      let x := ancestorAtDepth hBFS.isTree rR v' k
      HasTypeIIDetour hBFS v v' x ∧
      ∃ d : ℕ, edistAvoid GR x rR v = (d : ℕ∞) ∧ (d : ℝ) < (TR.dist rR v : ℝ) / ε'
    let Ks : Finset ℕ := (Finset.range (TR.dist rR v' + 1)).filter P_short
    let Klist : List ℕ := Ks.sort (· ≤ ·)
    let f : Fin Klist.length → ℕ := fun i ↦
      (edistAvoid GR (ancestorAtDepth hBFS.isTree rR v' (Klist[i.1]'i.2)) rR v).toNat
    have hf_eq : ∀ i : Fin Klist.length,
        edistAvoid GR (ancestorAtDepth hBFS.isTree rR v' (Klist[i.1]'i.2)) rR v = (f i : ℕ∞) ∧
        (f i : ℝ) < (TR.dist rR v : ℝ) / ε' ∧
        HasTypeIIDetour hBFS v v' (ancestorAtDepth hBFS.isTree rR v' (Klist[i.1]'i.2)) ∧
        Klist[i.1]'i.2 ≤ TR.dist rR v' := by
      intro i
      have hmem : Klist[i.1]'i.2 ∈ Ks := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.2)
      obtain ⟨hkle, hII, d, hd_eq, hd_lt⟩ := (Finset.mem_filter.mp hmem).2
      have hfi : f i = d := by simp [f, hd_eq]
      exact ⟨by rw [hfi, hd_eq], by rw [hfi]; exact hd_lt, hII, hkle⟩
    have hf_anti : Antitone f := by
      intro i j hij
      have hki_le : Klist[i.1]'i.2 ≤ Klist[j.1]'j.2 := by
        have hpair := Finset.pairwise_sort Ks (· ≤ ·)
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hpair i.1 j.1 i.2 j.2 hlt
      obtain ⟨hfi_eq, _, ⟨a, b, pab, hdet, hII⟩, hki⟩ := hf_eq i
      obtain ⟨hfj_eq, _, _, hkj⟩ := hf_eq j
      have hdi : TR.dist rR (ancestorAtDepth hBFS.isTree rR v' (Klist[i.1]'i.2)) = Klist[i.1]'i.2 :=
        dist_ancestorAtDepth hBFS.isTree hki
      have hdj : TR.dist rR (ancestorAtDepth hBFS.isTree rR v' (Klist[j.1]'j.2)) = Klist[j.1]'j.2 :=
        dist_ancestorAtDepth hBFS.isTree hkj
      have hle := (typeII_avoids_deeper hBFS hv'v
        (ancestorAtDepth_isAncestor hBFS.isTree rR v' (Klist[j.1]'j.2))
        (by rw [hdi, hdj]; exact hki_le) hdet hII).2.2
      rw [hfi_eq, hfj_eq] at hle
      exact_mod_cast hle
    have hf_range : ∀ i : Fin Klist.length, 1 ≤ f i ∧ f i ≤ Fintype.card R := by
      intro i
      obtain ⟨hfi_eq, _, _, _⟩ := hf_eq i
      have hfin : edistAvoid GR (ancestorAtDepth hBFS.isTree rR v' (Klist[i.1]'i.2)) rR v ≠ ⊤ := by
        rw [hfi_eq]; exact ENat.natCast_ne_top _
      obtain ⟨q, _, hqlen⟩ := exists_path_length_eq_edistAvoid hfin
      have hfi_len : q.1.length = f i := by
        rw [hfi_eq] at hqlen; exact_mod_cast hqlen
      have hpos : 1 ≤ f i := by
        rw [← hfi_len]
        cases hq : q.1 with
        | nil => exact (hv.2 rfl).elim
        | cons _ _ => simp
      have hle_card : f i ≤ Fintype.card R := by
        have hnd := q.2.support_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support, hfi_len] at hnd
        omega
      exact ⟨hpos, hle_card⟩
    have hcardR_pos : 1 ≤ Fintype.card R := Fintype.card_pos_iff.mpr ⟨rR⟩
    obtain ⟨I, hI_card, hI_cov⟩ := exists_compressed_antitone hcardR_pos hf_anti hf_range hε'0
    let buildEntry : Fin Klist.length → ℕ × GR.Walk rR v := fun i ↦
      let h := (hf_eq i).2.2.1
      let a := Classical.choose h
      let h1 := Classical.choose_spec h
      let b := Classical.choose h1
      let h2 := Classical.choose_spec h1
      let pab := Classical.choose h2
      (Klist[i.1]'i.2,
        (((hBFS.isTree.uniquePath rR a).mapLe hBFS.le).append pab).append
          ((hBFS.isTree.uniquePath b v).mapLe hBFS.le))
    have hbuild_spec : ∀ i : Fin Klist.length,
        (buildEntry i).1 = Klist[i.1]'i.2 ∧
        (buildEntry i).2.length = f i ∧
        ∀ x : R, hBFS.isTree.IsAncestor rR x v' → Klist[i.1]'i.2 ≤ TR.dist rR x →
          x ∉ (buildEntry i).2.support := by
      intro i
      obtain ⟨hfi_eq, _, _, hki⟩ := hf_eq i
      have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hf_eq i).2.2.1))
      have hdi : TR.dist rR (ancestorAtDepth hBFS.isTree rR v' (Klist[i.1]'i.2)) = Klist[i.1]'i.2 :=
        dist_ancestorAtDepth hBFS.isTree hki
      have hlen_self := (typeII_avoids_deeper hBFS hv'v
        (ancestorAtDepth_isAncestor hBFS.isTree rR v' _) le_rfl hsp.1 hsp.2).2.1
      have hlen_fi : ((((hBFS.isTree.uniquePath rR (Classical.choose (hf_eq i).2.2.1)).mapLe
          hBFS.le).append (Classical.choose (Classical.choose_spec
            (Classical.choose_spec (hf_eq i).2.2.1)))).append
          ((hBFS.isTree.uniquePath (Classical.choose (Classical.choose_spec (hf_eq i).2.2.1))
            v).mapLe hBFS.le)).length = f i := by
        exact_mod_cast hlen_self.trans hfi_eq
      refine ⟨rfl, hlen_fi, fun x hxv' hge ↦ ?_⟩
      exact (typeII_avoids_deeper hBFS hv'v hxv' (by omega) hsp.1 hsp.2).1
    let L : List (ℕ × GR.Walk rR v) := I.toList.map buildEntry
    refine ⟨L, ?_, ?_, ?_⟩
    · have hsum_le : (L.map (fun e ↦ e.2.length + 1)).sum ≤
          L.length * (Nat.floor ((TR.dist rR v : ℝ) / ε') + 1) := by
        have hall : ∀ x ∈ L.map (fun e ↦ e.2.length + 1),
            x ≤ Nat.floor ((TR.dist rR v : ℝ) / ε') + 1 := by
          intro x hx
          obtain ⟨e, heL, rfl⟩ := List.mem_map.mp hx
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp heL
          rw [(hbuild_spec i).2.1]
          have hlt := (hf_eq i).2.1
          have hle_fl : f i ≤ Nat.floor ((TR.dist rR v : ℝ) / ε') := by
            have hlt1 : f i < Nat.floor ((TR.dist rR v : ℝ) / ε') + 1 := by
              have h1 : (f i : ℝ) < (Nat.floor ((TR.dist rR v : ℝ) / ε') : ℝ) + 1 :=
                hlt.trans (Nat.lt_floor_add_one _)
              exact_mod_cast h1
            omega
          omega
        have h1 := List.sum_le_length_nsmul (L.map (fun e ↦ e.2.length + 1))
          (Nat.floor ((TR.dist rR v : ℝ) / ε') + 1) hall
        simpa [smul_eq_mul] using h1
      have hL_len : L.length = I.card := by simp [L]
      rw [hL_len] at hsum_le
      exact hsum_le.trans (Nat.mul_le_mul_right _ hI_card)
    · intro e heL x hxv' hge
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp heL
      exact (hbuild_spec i).2.2 x hxv' hge
    · intro _ _ x hxv' hII d hd_eq hd_lt
      have hdx_le : TR.dist rR x ≤ TR.dist rR v' := by
        have := hBFS.isTree.vertexLength_le_of_isAncestor hxv'
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
        exact this
      have hx_anc_eq : ancestorAtDepth hBFS.isTree rR v' (TR.dist rR x) = x := by
        have h1 := ancestorAtDepth_isAncestor hBFS.isTree rR v' (TR.dist rR x)
        have h2 := dist_ancestorAtDepth hBFS.isTree hdx_le
        exact hBFS.isTree.isAncestor_antisymm
          (isAncestor_of_isAncestor_of_dist_le hBFS.isTree h1 hxv' (by omega))
          (isAncestor_of_isAncestor_of_dist_le hBFS.isTree hxv' h1 (by omega))
      have hmemKs : TR.dist rR x ∈ Ks := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdx_le, ?_, d, ?_, hd_lt⟩
        · rwa [hx_anc_eq]
        · rwa [hx_anc_eq]
      have hmemKL : TR.dist rR x ∈ Klist := (Finset.mem_sort (· ≤ ·)).mpr hmemKs
      obtain ⟨j_idx, hj_lt, hj_val⟩ := List.mem_iff_getElem.mp hmemKL
      let j : Fin Klist.length := ⟨j_idx, hj_lt⟩
      obtain ⟨i, hiI, hij, hfi_le⟩ := hI_cov j
      have hfj_eq : f j = d := by
        have h1 := (hf_eq j).1
        dsimp only [j] at h1
        rw [hj_val, hx_anc_eq, hd_eq] at h1
        exact_mod_cast h1.symm
      have hki_le_dx : Klist[i.1]'i.2 ≤ TR.dist rR x := by
        rw [← hj_val]
        have hpair := Finset.pairwise_sort Ks (· ≤ ·)
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp hpair i.1 j.1 i.2 j.2 hlt
      refine ⟨buildEntry i, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hiI, rfl⟩,
        (hbuild_spec i).2.2 x hxv' hki_le_dx, ?_⟩
      rw [(hbuild_spec i).2.1, ← hfj_eq]
      exact hfi_le
  · refine ⟨[], by simp, fun _ h ↦ by simp at h, fun h1 h2 ↦ (hv ⟨h1, h2⟩).elim⟩

/-- Step 4 helper for Theorem 4.5: 1-hop Type I pointer at `(v, k)`. -/
private theorem ptrI_exists {R : Type*} [Finite R] {GR TR : SimpleGraph R} {rR : R}
    (hBFS : IsShortestPathTree GR (fun _ _ ↦ 1) rR TR) {ε' : ℝ}
    (prevS : R → R)
    (hprev : ∀ v : R, hBFS.isTree.IsAncestor rR (prevS v) v ∧
      prevS v ∈ specialSet hBFS.isTree rR ε' ∧
      (v ∈ specialSet hBFS.isTree rR ε' → v ≠ rR →
        TR.dist rR (prevS v) < TR.dist rR v ∨ TR.dist rR v = 1))
    (v : R) (k : Fin (TR.dist rR v)) :
    ∃ opt : Option R,
      (∀ w : R, opt = some w →
        let x := ancestorAtDepth hBFS.isTree rR v k.1
        hBFS.isTree.IsAncestor rR x w ∧ x ≠ w ∧ hBFS.isTree.IsAncestor rR w v ∧
        w ∈ specialSet hBFS.isTree rR ε' ∧ w ≠ rR ∧
        edistAvoid GR x rR w + (TR.dist w v : ℕ∞) = edistAvoid GR x rR v ∧
        (hBFS.isTree.IsAncestor rR (prevS w) x ∨ HasTypeIIDetour hBFS w (prevS w) x)) ∧
      (v ∈ specialSet hBFS.isTree rR ε' → v ≠ rR →
        let x := ancestorAtDepth hBFS.isTree rR v k.1
        hBFS.isTree.IsAncestor rR x (prevS v) → x ≠ prevS v →
        edistAvoid GR x rR v ≠ ⊤ → ¬ HasTypeIIDetour hBFS v (prevS v) x →
          opt.isSome) := by
  classical
  let := Fintype.ofFinite R
  let S := specialSet hBFS.isTree rR ε'
  let x := ancestorAtDepth hBFS.isTree rR v k.1
  by_cases hcond : v ∈ S ∧ v ≠ rR ∧ hBFS.isTree.IsAncestor rR x (prevS v) ∧ x ≠ prevS v ∧
      edistAvoid GR x rR v ≠ ⊤ ∧ ¬ HasTypeIIDetour hBFS v (prevS v) x
  · obtain ⟨hvS, hvr, hxv', hne_v', hfin, hnotII⟩ := hcond
    have hxv : hBFS.isTree.IsAncestor rR x v := ancestorAtDepth_isAncestor hBFS.isTree rR v k.1
    have hdx : TR.dist rR x = k.1 := dist_ancestorAtDepth hBFS.isTree (le_of_lt k.2)
    have hne_xv : x ≠ v := fun h ↦ by rw [h] at hdx; omega
    obtain ⟨a, b, pab, hdet⟩ := exists_detour_decomp hBFS hxv hne_xv hfin
    have hb_le_v' : TR.dist rR b ≤ TR.dist rR (prevS v) := by
      by_contra hgt
      push Not at hgt
      exact hnotII ⟨a, b, pab, hdet, hgt⟩
    have hbv' : hBFS.isTree.IsAncestor rR b (prevS v) :=
      isAncestor_of_isAncestor_of_dist_le hBFS.isTree hdet.b_anc (hprev v).1 hb_le_v'
    let W : Finset R := Finset.univ.filter fun w ↦
      w ∈ S ∧ hBFS.isTree.IsAncestor rR b w ∧ hBFS.isTree.IsAncestor rR w (prevS v)
    have hWne : W.Nonempty := ⟨prevS v, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hprev v).2.1, hbv', hBFS.isTree.isAncestor_refl rR _⟩⟩
    obtain ⟨w, hwW, hw_min⟩ := W.exists_min_image (fun w ↦ TR.dist rR w) hWne
    obtain ⟨hwS, hbw, hwv'⟩ := (Finset.mem_filter.mp hwW).2
    have hwv : hBFS.isTree.IsAncestor rR w v :=
      hBFS.isTree.isAncestor_trans hwv' (hprev v).1
    have hdb_le_w : TR.dist rR b ≤ TR.dist rR w := by
      have := hBFS.isTree.vertexLength_le_of_isAncestor hbw
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
      exact this
    have hdx_lt_w : TR.dist rR x < TR.dist rR w := lt_of_lt_of_le hdet.x_lt_b hdb_le_w
    have hxw : hBFS.isTree.IsAncestor rR x w :=
      isAncestor_of_isAncestor_of_dist_le hBFS.isTree hxv hwv (le_of_lt hdx_lt_w)
    have hxw_ne : x ≠ w := fun h ↦ by rw [h] at hdx_lt_w; omega
    have hwr : w ≠ rR := fun h ↦ by rw [h, SimpleGraph.dist_self] at hdx_lt_w; omega
    have hdist_sub : ∀ {a b : R}, hBFS.isTree.IsAncestor rR a b →
        TR.dist a b = TR.dist rR b - TR.dist rR a := fun hab ↦ by
      have hlen := congrArg SimpleGraph.Walk.length
        (hBFS.isTree.uniquePath_append_of_mem_support hab)
      rw [SimpleGraph.Walk.length_append, hBFS.isTree.uniquePath_length_eq_dist rR _,
        hBFS.isTree.uniquePath_length_eq_dist _ _,
        hBFS.isTree.uniquePath_length_eq_dist rR _] at hlen
      omega
    have hbv_eq : TR.dist b v = TR.dist rR v - TR.dist rR b := hdist_sub hdet.b_anc
    have hbw_eq : TR.dist b w = TR.dist rR w - TR.dist rR b := hdist_sub hbw
    have hwv_eq : TR.dist w v = TR.dist rR v - TR.dist rR w := hdist_sub hwv
    have hdw_le_v : TR.dist rR w ≤ TR.dist rR v := by
      have := hBFS.isTree.vertexLength_le_of_isAncestor hwv
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
      exact this
    have hwalk_w_avoid : x ∉ ((((hBFS.isTree.uniquePath rR a).mapLe hBFS.le).append pab).append
        ((hBFS.isTree.uniquePath b w).mapLe hBFS.le)).support := by
      intro hmem
      rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hmem with h1 | h2
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp h1 with h1a | h1b
        · rw [SimpleGraph.Walk.support_mapLe_eq_support] at h1a
          have hle := hBFS.isTree.vertexLength_le_of_isAncestor h1a
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle
          have := hdet.a_lt_x; omega
        · exact hdet.avoids_x h1b
      · rw [SimpleGraph.Walk.support_mapLe_eq_support] at h2
        have hbx := mem_sector_of_mem_uniquePath hBFS.isTree hbw h2
        have hle := hBFS.isTree.vertexLength_le_of_isAncestor hbx
        rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hle
        have := hdet.x_lt_b; omega
    have hwalk_w_le : edistAvoid GR x rR w ≤
        ((TR.dist rR a + pab.length + (TR.dist rR w - TR.dist rR b) : ℕ) : ℕ∞) := by
      have h1 := edistAvoid_le
        ((((hBFS.isTree.uniquePath rR a).mapLe hBFS.le).append pab).append
          ((hBFS.isTree.uniquePath b w).mapLe hBFS.le)) hwalk_w_avoid
      simpa [SimpleGraph.Walk.length_append, hBFS.isTree.uniquePath_length_eq_dist, hbw_eq] using h1
    have hxw_out : x ∉ hBFS.isTree.sector rR w := fun hwx ↦ by
      have := hBFS.isTree.vertexLength_le_of_isAncestor hwx
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
      omega
    have hwv_avoid : edistAvoid GR x w v = (TR.dist w v : ℕ∞) := by
      have h1 := hBFS.wdistAvoid_eq_of_isAncestor_not_mem_sector hwv hxw_out
      have h2 : wdist GR (fun _ _ ↦ 1) w v = (TR.dist w v : ℝ≥0∞) := by
        rw [← (hBFS.dist_eq_of_isAncestor hwv).1, walkWeight_mapLe, walkWeight_one,
          hBFS.isTree.uniquePath_length_eq_dist w v]; simp
      rw [← toENNReal_edistAvoid_eq_wdistAvoid_one, h2] at h1
      exact ENat.toENNReal_inj.mp (by simpa using h1)
    have htri_wv : edistAvoid GR x rR v ≤ edistAvoid GR x rR w + (TR.dist w v : ℕ∞) := by
      rw [← hwv_avoid]; exact edistAvoid_triangle GR x rR w v
    have hsum_eq_nat : (TR.dist rR a + pab.length + (TR.dist rR w - TR.dist rR b)) + TR.dist w v =
        TR.dist rR a + pab.length + (TR.dist rR v - TR.dist rR b) := by omega
    have hadd_le : edistAvoid GR x rR w + (TR.dist w v : ℕ∞) ≤ edistAvoid GR x rR v := by
      calc
        edistAvoid GR x rR w + (TR.dist w v : ℕ∞)
            ≤ ((TR.dist rR a + pab.length + (TR.dist rR w - TR.dist rR b) : ℕ) : ℕ∞) +
                (TR.dist w v : ℕ∞) := add_le_add hwalk_w_le le_rfl
        _ = ((TR.dist rR a + pab.length + (TR.dist rR v - TR.dist rR b) : ℕ) : ℕ∞) := by
              rw [← Nat.cast_add, hsum_eq_nat]
        _ = edistAvoid GR x rR v := hdet.optimal
    have hadd_eq : edistAvoid GR x rR w + (TR.dist w v : ℕ∞) = edistAvoid GR x rR v :=
      le_antisymm hadd_le htri_wv
    have hopt_w : ((TR.dist rR a + pab.length + (TR.dist rR w - TR.dist rR b) : ℕ) : ℕ∞) =
        edistAvoid GR x rR w := by
      refine le_antisymm ?_ hwalk_w_le
      have hfin_w : edistAvoid GR x rR w ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) hwalk_w_le
      obtain ⟨dw, hdw⟩ := ENat.ne_top_iff_exists.mp hfin_w
      rw [← hdw] at htri_wv ⊢
      rw [← hdet.optimal, ← hsum_eq_nat] at htri_wv
      have htri_nat : TR.dist rR a + pab.length + (TR.dist rR w - TR.dist rR b) + TR.dist w v ≤
          dw + TR.dist w v := by exact_mod_cast htri_wv
      exact_mod_cast (by omega : TR.dist rR a + pab.length + (TR.dist rR w - TR.dist rR b) ≤ dw)
    have haw : hBFS.isTree.IsAncestor rR a w :=
      have ha_lt_x : TR.dist rR a < TR.dist rR x := hdet.a_lt_x
      isAncestor_of_isAncestor_of_dist_le hBFS.isTree hdet.a_anc hwv (by omega)
    have hdet_w : IsShortestDetour hBFS x w a b pab :=
      ⟨haw, hbw, hdet.a_lt_x, hdet.x_lt_b,
        fun s hsp hsw ↦ hdet.meets_only_ends s hsp (hBFS.isTree.isAncestor_trans hsw hwv),
        hdet.avoids_x, hopt_w⟩
    have hor_w : hBFS.isTree.IsAncestor rR (prevS w) x ∨ HasTypeIIDetour hBFS w (prevS w) x := by
      by_cases hle_wx : TR.dist rR (prevS w) ≤ TR.dist rR x
      · exact Or.inl (isAncestor_of_isAncestor_of_dist_le hBFS.isTree
          (hprev w).1 hxw hle_wx)
      · right
        refine ⟨a, b, pab, hdet_w, ?_⟩
        by_contra hge_b
        push Not at hge_b
        have hpw_le_w : TR.dist rR (prevS w) ≤ TR.dist rR w := by
          have := hBFS.isTree.vertexLength_le_of_isAncestor (hprev w).1
          rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this; exact this
        have hpw_lt : TR.dist rR (prevS w) < TR.dist rR w := by
          rcases (hprev w).2.2 hwS hwr with hlt | hdw1
          · exact hlt
          · exfalso
            have hgt_x : TR.dist rR x < TR.dist rR (prevS w) := not_le.mp hle_wx
            have hdx0 : TR.dist rR x = 0 := by omega
            have hdx_r : x = rR := by
              have := hBFS.isTree.vertexLength_eq_zero_iff (o := rR) (v := x)
              rw [SimpleGraph.vertexLength_def] at this; exact this.mp hdx0
            have ha_lt := hdet.a_lt_x
            omega
        have hbpw : hBFS.isTree.IsAncestor rR b (prevS w) :=
          isAncestor_of_isAncestor_of_dist_le hBFS.isTree hbw (hprev w).1 hge_b
        have hpw_W : prevS w ∈ W := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hprev w).2.1, hbpw,
            hBFS.isTree.isAncestor_trans (hprev w).1 hwv'⟩
        have hmin := hw_min (prevS w) hpw_W
        omega
    refine ⟨some w, ?_, fun _ _ _ _ _ _ ↦ rfl⟩
    intro w' hw'
    obtain rfl := Option.some.inj hw'.symm
    exact ⟨hxw, hxw_ne, hwv, hwS, hwr, hadd_eq, hor_w⟩
  · exact ⟨none, fun _ h ↦ by simp at h, fun h1 h2 h3 h4 h5 h6 ↦
      (hcond ⟨h1, h2, h3, h4, h5, h6⟩).elim⟩

private theorem dite_true_eq {α : Sort*} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α}
    (h : c) : dite c t e = t h := by split_ifs; rfl

private theorem dite_false_eq {α : Sort*} {c : Prop} [Decidable c] {t : c → α} {e : ¬c → α}
    (h : ¬c) : dite c t e = e h := by split_ifs; rfl

private theorem ite_true_eq {α : Sort*} {c : Prop} [Decidable c] {t e : α} (h : c) :
    ite c t e = t := by split_ifs; rfl

private theorem ite_false_eq {α : Sort*} {c : Prop} [Decidable c] {t e : α} (h : ¬c) :
    ite c t e = e := by split_ifs; rfl

/-- Query correctness for `EpsPathOracle.queryWalk` given valid `parentAvoidWalk` and
`querySpecial` specifications. Extracted as a top-level theorem to keep elaboration fast. -/
private theorem queryWalk_correct [Fintype V] {G : SimpleGraph V} {r : V} {ε : ℝ}
    (O : EpsPathOracle G r ε) (h6ε' : 6 * O.eps' ≤ ε)
    (hparW_spec : ∀ (c : ({v : V | G.Reachable r v} : Set V))
      (hc : c ≠ ⟨r, SimpleGraph.Reachable.refl r⟩),
      (O.parentAvoidWalk c hc = none ↔
        edistAvoid (G.induce {v : V | G.Reachable r v})
          (O.compBFS.isTree.treeParent ⟨r, SimpleGraph.Reachable.refl r⟩ c)
          ⟨r, SimpleGraph.Reachable.refl r⟩ c = ⊤) ∧
      ∀ p hp, O.parentAvoidWalk c hc = some ⟨p, hp⟩ →
        (p.length : ℕ∞) = edistAvoid (G.induce {v : V | G.Reachable r v})
          (O.compBFS.isTree.treeParent ⟨r, SimpleGraph.Reachable.refl r⟩ c)
          ⟨r, SimpleGraph.Reachable.refl r⟩ c)
    (hqSpecial : let _ := O.compFintype; ∀ (v x : ({v : V | G.Reachable r v} : Set V))
      (_hvS : v ∈ specialSet O.compBFS.isTree ⟨r, SimpleGraph.Reachable.refl r⟩ O.eps')
      (_hvr : v ≠ ⟨r, SimpleGraph.Reachable.refl r⟩)
      (hxv : O.compBFS.isTree.IsAncestor ⟨r, SimpleGraph.Reachable.refl r⟩ x v)
      (hne : x ≠ v),
      (O.querySpecial v x hxv hne = none ↔
        edistAvoid (G.induce {v : V | G.Reachable r v}) x ⟨r, SimpleGraph.Reachable.refl r⟩ v = ⊤) ∧
      (∀ q : (G.induce {v : V | G.Reachable r v}).Walk ⟨r, SimpleGraph.Reachable.refl r⟩ v,
        O.querySpecial v x hxv hne = some q →
          x ∉ q.support ∧
          ∀ d : ℕ, edistAvoid (G.induce {v : V | G.Reachable r v}) x
            ⟨r, SimpleGraph.Reachable.refl r⟩ v = (d : ℕ∞) →
            (q.length : ℝ) ≤ (1 + 2 * O.eps') * (d : ℝ)))
    (z x : V) :
    (O.queryWalk z x = none ↔ edistAvoid G x r z = ⊤) ∧
    (∀ p : G.Walk r z, O.queryWalk z x = some p →
      x ∉ p.support ∧
      ∀ d : ℕ, edistAvoid G x r z = (d : ℕ∞) → (p.length : ℝ) ≤ (1 + ε) * (d : ℝ)) := by
  classical
  let : Fintype ({v : V | G.Reachable r v} : Set V) := O.compFintype
  let R := ({v : V | G.Reachable r v} : Set V)
  let GR := G.induce {v : V | G.Reachable r v}
  have hε'0 : 0 < O.eps' := O.eps'_bounds.1
  have hε'1 : O.eps' < 1 := O.eps'_bounds.2
  unfold EpsPathOracle.queryWalk
  dsimp only
  let rR : ({v : V | G.Reachable r v} : Set V) := ⟨r, SimpleGraph.Reachable.refl r⟩
  by_cases hz : G.Reachable r z
  · rw [dite_true_eq hz]
    by_cases hx : G.Reachable r x
    · rw [dite_true_eq hx]
      by_cases hxz : O.compBFS.isTree.IsAncestor ⟨r, SimpleGraph.Reachable.refl r⟩ ⟨x, hx⟩ ⟨z, hz⟩
      · rw [dite_true_eq hxz]
        by_cases hne : (⟨x, hx⟩ : R) = ⟨z, hz⟩
        · rw [dite_true_eq hne]
          have hxz_eq : x = z := congrArg Subtype.val hne
          subst hxz_eq
          exact ⟨⟨fun _ ↦ edistAvoid_eq_top_right G x r, fun _ ↦ rfl⟩, fun _ h ↦ by cases h⟩
        · rw [dite_false_eq hne]
          by_cases hxr : (⟨x, hx⟩ : R) = ⟨r, SimpleGraph.Reachable.refl r⟩
          · rw [dite_true_eq hxr]
            have hxr_eq : x = r := congrArg Subtype.val hxr
            subst hxr_eq
            exact ⟨⟨fun _ ↦ edistAvoid_eq_top_left G x z, fun _ ↦ rfl⟩, fun _ h ↦ by cases h⟩
          · rw [dite_false_eq hxr]
            by_cases hzS : (⟨z, hz⟩ : R) ∈
                specialSet O.compBFS.isTree ⟨r, SimpleGraph.Reachable.refl r⟩ O.eps'
            · rw [ite_true_eq hzS]
              have hw_eq := edistAvoid_induce_comp_eq hz hx
              have hzr : (⟨z, hz⟩ : R) ≠ rR := fun h ↦ by
                have hrz : O.compBFS.isTree.IsAncestor rR ⟨z, hz⟩ ⟨x, hx⟩ := by
                  rw [h]; exact O.compBFS.isTree.isAncestor_root rR _
                exact hne (O.compBFS.isTree.isAncestor_antisymm hxz hrz)
              have hqS := hqSpecial ⟨z, hz⟩ ⟨x, hx⟩ hzS hzr hxz hne
              cases hres : O.querySpecial ⟨z, hz⟩ ⟨x, hx⟩ hxz hne with
              | none =>
                have htop : edistAvoid G x r z = ⊤ := by rw [← hw_eq]; exact hqS.1.mp hres
                exact ⟨⟨fun _ ↦ htop, fun _ ↦ rfl⟩, fun _ h ↦ by cases h⟩
              | some q =>
                have hqsp := hqS.2 q hres
                have hfin : edistAvoid G x r z ≠ ⊤ := by rw [← hw_eq, ne_eq, ← hqS.1, hres]; simp
                refine ⟨by simp [hfin], fun p hp ↦ ?_⟩
                obtain rfl := Option.some.inj hp
                refine ⟨?_, fun d hd ↦ ?_⟩
                · rw [liftUWalk_support]
                  intro hmem
                  obtain ⟨y, hyq, hyx⟩ := List.mem_map.mp hmem
                  exact hqsp.1 ((Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hyq)
                · rw [liftUWalk_length]
                  have h1 := hqsp.2 d (by rw [hw_eq, hd])
                  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
                  nlinarith
            · rw [ite_false_eq hzS]
              set u := nearestSpecial O.compBFS.isTree ⟨r, SimpleGraph.Reachable.refl r⟩ O.eps'
                ⟨z, hz⟩
              by_cases hxu : O.compBFS.isTree.IsAncestor ⟨r, SimpleGraph.Reachable.refl r⟩
                  ⟨x, hx⟩ u ∧ (⟨x, hx⟩ : R) ≠ u
              · rw [dite_true_eq hxu]
                have hw_eq := edistAvoid_induce_comp_eq hz hx
                have huz : O.compBFS.isTree.IsAncestor rR u ⟨z, hz⟩ :=
                  nearestSpecial_isAncestor O.compBFS.isTree rR O.eps' _
                have huS : u ∈ specialSet O.compBFS.isTree rR O.eps' :=
                  nearestSpecial_mem O.compBFS.isTree rR O.eps' _
                have hur : u ≠ rR := fun h ↦ by
                  have hru : O.compBFS.isTree.IsAncestor rR u ⟨x, hx⟩ := by
                    rw [h]; exact O.compBFS.isTree.isAncestor_root rR _
                  exact hxu.2 (O.compBFS.isTree.isAncestor_antisymm hxu.1 hru)
                have hqU := hqSpecial u ⟨x, hx⟩ huS hur hxu.1 hxu.2
                have hx_out_u : (⟨x, hx⟩ : R) ∉ O.compBFS.isTree.sector rR u := fun hux ↦
                  hxu.2 (O.compBFS.isTree.isAncestor_antisymm hxu.1 hux)
                have hvia := edistAvoid_via_ancestor_le O.compBFS huz hx_out_u
                cases hres : O.querySpecial u ⟨x, hx⟩ hxu.1 hxu.2 with
                | none =>
                  have htop_u : edistAvoid GR ⟨x, hx⟩ rR u = ⊤ := hqU.1.mp hres
                  have htop_z : edistAvoid G x r z = ⊤ := by
                    rw [← hw_eq]; by_contra hfin; exact (hvia.2.mp hfin) htop_u
                  exact ⟨⟨fun _ ↦ htop_z, fun _ ↦ rfl⟩, fun _ h ↦ by cases h⟩
                | some qu =>
                  have hqusp := hqU.2 qu hres
                  have hfin_u : edistAvoid GR ⟨x, hx⟩ rR u ≠ ⊤ := by
                    rw [ne_eq, ← hqU.1, hres]; simp
                  have hfin_z : edistAvoid G x r z ≠ ⊤ := by
                    rw [← hw_eq]; exact hvia.2.mpr hfin_u
                  refine ⟨by simp [hfin_z], fun p hp ↦ ?_⟩
                  obtain rfl := Option.some.inj hp
                  refine ⟨?_, fun d hd ↦ ?_⟩
                  · rw [liftUWalk_support]; intro hmem
                    obtain ⟨y, hyq, hyx⟩ := List.mem_map.mp hmem
                    rw [(Subtype.ext hyx : y = ⟨x, hx⟩)] at hyq
                    rcases (SimpleGraph.Walk.mem_support_append_iff qu _).mp hyq with h1 | h2
                    · exact hqusp.1 h1
                    · rw [SimpleGraph.Walk.support_mapLe_eq_support] at h2
                      exact hx_out_u (mem_sector_of_mem_uniquePath O.compBFS.isTree huz h2)
                  · rw [liftUWalk_length, SimpleGraph.Walk.length_append,
                      SimpleGraph.Walk.length_mapLe,
                      O.compBFS.isTree.uniquePath_length_eq_dist u ⟨z, hz⟩]
                    obtain ⟨du, hdu⟩ := ENat.ne_top_iff_exists.mp hfin_u
                    have hqu_le := hqusp.2 du hdu.symm
                    have hvia_d := hvia.1; rw [← hdu, hw_eq, hd] at hvia_d
                    have hdu_nat : du + O.compTree.dist u ⟨z, hz⟩ ≤
                        d + 2 * O.compTree.dist u ⟨z, hz⟩ := by exact_mod_cast hvia_d
                    have hdu_le_d : (du : ℝ) ≤ (d : ℝ) + (O.compTree.dist u ⟨z, hz⟩ : ℝ) := by
                      exact_mod_cast (by omega : du ≤ d + O.compTree.dist u ⟨z, hz⟩)
                    have hprop1 := lemma_prop1 O.compBFS.isTree rR hε'0 hε'1 hzS
                    have htr_le : (O.compTree.dist rR ⟨z, hz⟩ : ℝ) ≤ (d : ℝ) := by
                      have h1 := tree_dist_le_edistAvoid (x := ⟨x, hx⟩) O.compBFS (v := ⟨z, hz⟩)
                      rw [hw_eq, hd] at h1; exact_mod_cast h1
                    have huv_le : (O.compTree.dist u ⟨z, hz⟩ : ℝ) ≤
                        (2 * O.eps' / (1 + O.eps')) * (d : ℝ) :=
                      hprop1.trans (mul_le_mul_of_nonneg_left htr_le (by positivity))
                    have hcancel :
                        (2 + 2 * O.eps') * ((2 * O.eps' / (1 + O.eps')) * (d : ℝ)) =
                          4 * O.eps' * (d : ℝ) := by
                      have h1p : (1 + O.eps' : ℝ) ≠ 0 := by linarith
                      field_simp [h1p]; ring
                    push_cast; have h2p : (0 : ℝ) ≤ 2 + 2 * O.eps' := by linarith
                    have hmul := mul_le_mul_of_nonneg_left huv_le h2p
                    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; nlinarith
              · rw [dite_false_eq hxu]
                have hw_eq := edistAvoid_induce_comp_eq hz hx
                set c := childToward O.compBFS.isTree ⟨r, SimpleGraph.Reachable.refl r⟩
                  ⟨x, hx⟩ ⟨z, hz⟩
                have hxc : O.compBFS.isTree.IsChild rR ⟨x, hx⟩ c :=
                  isChild_childToward O.compBFS.isTree hxz hne
                have hcv : O.compBFS.isTree.IsAncestor rR c ⟨z, hz⟩ :=
                  childToward_isAncestor O.compBFS.isTree
                have hcr : c ≠ rR := fun h ↦ by
                  have hd := (O.compBFS.isTree.isChild_iff_adj_and_dist_eq.mp hxc).2
                  rw [h, SimpleGraph.dist_self] at hd; omega
                have hpar_c : O.compBFS.isTree.treeParent rR c = ⟨x, hx⟩ :=
                  O.compBFS.isTree.isAncestor_treeParent_of_isChild hxc
                have hx_out_c : (⟨x, hx⟩ : R) ∉ O.compBFS.isTree.sector rR c :=
                  O.compBFS.isTree.notMem_sector_of_isChild hxc
                have hreach_eq := (edistAvoid_via_ancestor_le O.compBFS hcv hx_out_c).2
                have hux_le : O.compTree.dist rR u ≤ O.compTree.dist rR ⟨x, hx⟩ := by
                  by_contra hgt; push Not at hgt
                  have h1 : O.compBFS.isTree.IsAncestor rR ⟨x, hx⟩ u :=
                    isAncestor_of_isAncestor_of_dist_le O.compBFS.isTree hxz
                      (nearestSpecial_isAncestor O.compBFS.isTree rR O.eps' ⟨z, hz⟩) (le_of_lt hgt)
                  exact hxu ⟨h1, fun h ↦ by rw [h] at hgt; omega⟩
                have hcz_le_uz : O.compTree.dist c ⟨z, hz⟩ ≤ O.compTree.dist u ⟨z, hz⟩ := by
                  have hsub : ∀ {a : R}, O.compBFS.isTree.IsAncestor rR a ⟨z, hz⟩ →
                      O.compTree.dist rR a + O.compTree.dist a ⟨z, hz⟩ =
                        O.compTree.dist rR ⟨z, hz⟩ := fun ha ↦ by
                    have h := congrArg SimpleGraph.Walk.length
                      (O.compBFS.isTree.uniquePath_append_of_mem_support ha)
                    simpa [SimpleGraph.Walk.length_append,
                      O.compBFS.isTree.uniquePath_length_eq_dist] using h
                  have h1 : O.compTree.dist rR c + O.compTree.dist c ⟨z, hz⟩ =
                      O.compTree.dist rR ⟨z, hz⟩ := hsub hcv
                  have h2 : O.compTree.dist rR u + O.compTree.dist u ⟨z, hz⟩ =
                      O.compTree.dist rR ⟨z, hz⟩ :=
                    hsub (nearestSpecial_isAncestor O.compBFS.isTree rR O.eps' ⟨z, hz⟩)
                  have hdc : O.compTree.dist rR c = O.compTree.dist rR ⟨x, hx⟩ + 1 :=
                    (O.compBFS.isTree.isChild_iff_adj_and_dist_eq.mp hxc).2
                  omega
                cases hpw : O.parentAvoidWalk c hcr with
                | none =>
                  have htop_c : edistAvoid GR ⟨x, hx⟩ rR c = ⊤ := by
                    rw [← hpar_c]; exact (hparW_spec c hcr).1.mp hpw
                  have htop_z : edistAvoid G x r z = ⊤ := by
                    rw [← hw_eq]; by_contra hfin; exact (hreach_eq.mp hfin) htop_c
                  exact ⟨⟨fun _ ↦ htop_z, fun _ ↦ rfl⟩, fun _ h ↦ by cases h⟩
                | some qsub =>
                  rcases qsub with ⟨q0, hq0_av⟩
                  have hq0_len : (q0.length : ℕ∞) = edistAvoid GR ⟨x, hx⟩ rR c := by
                    rw [← hpar_c]; exact (hparW_spec c hcr).2 q0 hq0_av hpw
                  have hfin_c : edistAvoid GR ⟨x, hx⟩ rR c ≠ ⊤ := by
                    rw [← hq0_len]; exact ENat.natCast_ne_top _
                  have hfin_z : edistAvoid G x r z ≠ ⊤ := by
                    rw [← hw_eq]; exact hreach_eq.mpr hfin_c
                  refine ⟨by simp [hfin_z], fun p hp ↦ ?_⟩
                  obtain rfl := Option.some.inj hp
                  refine ⟨?_, fun d hd ↦ ?_⟩
                  · rw [liftUWalk_support]; intro hmem
                    obtain ⟨y, hyq, hyx⟩ := List.mem_map.mp hmem
                    rw [(Subtype.ext hyx : y = ⟨x, hx⟩)] at hyq
                    rcases (SimpleGraph.Walk.mem_support_append_iff q0 _).mp hyq with h1 | h2
                    · exact hq0_av (hpar_c.symm ▸ h1)
                    · rw [SimpleGraph.Walk.support_mapLe_eq_support] at h2
                      exact hx_out_c (mem_sector_of_mem_uniquePath O.compBFS.isTree hcv h2)
                  · rw [liftUWalk_length, SimpleGraph.Walk.length_append,
                      SimpleGraph.Walk.length_mapLe,
                      O.compBFS.isTree.uniquePath_length_eq_dist c ⟨z, hz⟩]
                    have hdet := unweighted_detour_via_child_le O.compBFS hxz hne
                    rw [← hq0_len, hw_eq, hd] at hdet
                    have hnat : q0.length + O.compTree.dist c ⟨z, hz⟩ ≤
                        d + 2 * O.compTree.dist c ⟨z, hz⟩ := by exact_mod_cast hdet
                    have hreal : ((q0.length + O.compTree.dist c ⟨z, hz⟩ : ℕ) : ℝ) ≤
                        (d : ℝ) + 2 * (O.compTree.dist c ⟨z, hz⟩ : ℝ) := by exact_mod_cast hnat
                    have hprop1 := lemma_prop1 O.compBFS.isTree rR hε'0 hε'1 hzS
                    have htr_le : (O.compTree.dist rR ⟨z, hz⟩ : ℝ) ≤ (d : ℝ) := by
                      have h1 := tree_dist_le_edistAvoid (x := ⟨x, hx⟩) O.compBFS (v := ⟨z, hz⟩)
                      rw [hw_eq, hd] at h1; exact_mod_cast h1
                    have hcz_r : (O.compTree.dist c ⟨z, hz⟩ : ℝ) ≤
                        (2 * O.eps' / (1 + O.eps')) * (d : ℝ) :=
                      (Nat.cast_le.mpr hcz_le_uz).trans
                        (hprop1.trans (mul_le_mul_of_nonneg_left htr_le (by positivity)))
                    have h2frac : 2 * O.eps' / (1 + O.eps') ≤ 2 * O.eps' := by
                      rw [div_le_iff₀ (by linarith)]; nlinarith
                    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
                    push_cast at hreal ⊢; nlinarith
      · rw [dite_false_eq hxz]
        have hw_eq := edistAvoid_induce_comp_eq hz hx
        have hfin : edistAvoid G x r z ≠ ⊤ := by
          rw [← hw_eq]
          have h1 := O.compBFS.wdistAvoid_eq_of_not_isAncestor hxz
          rw [← toENNReal_edistAvoid_eq_wdistAvoid_one, ← O.compBFS.dist_eq ⟨z, hz⟩,
            walkWeight_mapLe, walkWeight_one,
            O.compBFS.isTree.uniquePath_length_eq_dist rR ⟨z, hz⟩] at h1
          have h2 : edistAvoid GR ⟨x, hx⟩ rR ⟨z, hz⟩ = (O.compTree.dist rR ⟨z, hz⟩ : ℕ∞) :=
            ENat.toENNReal_inj.mp (by simpa using h1)
          rw [h2]; exact ENat.natCast_ne_top _
        refine ⟨by simp [hfin], fun p hp ↦ ?_⟩
        obtain rfl := Option.some.inj hp
        refine ⟨?_, fun d hd ↦ ?_⟩
        · rw [liftUWalk_support]
          intro hmem
          obtain ⟨y, hyq, hyx⟩ := List.mem_map.mp hmem
          rw [SimpleGraph.Walk.support_mapLe_eq_support] at hyq
          exact hxz ((Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hyq)
        · rw [liftUWalk_length, SimpleGraph.Walk.length_mapLe,
            O.compBFS.isTree.uniquePath_length_eq_dist rR ⟨z, hz⟩]
          have htr_le : (O.compTree.dist rR ⟨z, hz⟩ : ℝ) ≤ (d : ℝ) := by
            have h1 := tree_dist_le_edistAvoid (x := ⟨x, hx⟩) O.compBFS (v := ⟨z, hz⟩)
            rw [hw_eq, hd] at h1; exact_mod_cast h1
          have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          nlinarith
    · rw [dite_false_eq hx]
      have hfin : edistAvoid G x r z ≠ ⊤ := by
        obtain ⟨p⟩ := hz
        exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
          (edistAvoid_le p fun hmem ↦ hx ⟨p.takeUntil x hmem⟩)
      refine ⟨by simp [hfin], fun p hp ↦ ?_⟩
      obtain rfl := Option.some.inj hp
      refine ⟨?_, fun d hd ↦ ?_⟩
      · rw [liftUWalk_support]
        intro hmem
        obtain ⟨y, _, hyx⟩ := List.mem_map.mp hmem
        exact hx (hyx ▸ y.2)
      · rw [liftUWalk_length, SimpleGraph.Walk.length_mapLe,
          O.compBFS.isTree.uniquePath_length_eq_dist rR ⟨z, hz⟩]
        have h1 : (O.compTree.dist rR ⟨z, hz⟩ : ℝ≥0∞) = wdist GR (fun _ _ ↦ 1) rR ⟨z, hz⟩ := by
          rw [← O.compBFS.dist_eq ⟨z, hz⟩, walkWeight_mapLe, walkWeight_one,
            O.compBFS.isTree.uniquePath_length_eq_dist rR ⟨z, hz⟩]; simp
        have hle_G : (O.compTree.dist rR ⟨z, hz⟩ : ℕ∞) ≤ edistAvoid G x r z := by
          refine le_edistAvoid fun q _ ↦ ?_
          have hqR := wdist_le (fun _ _ ↦ (1 : NNReal))
            (projUWalk (SimpleGraph.Reachable.refl r) q)
          rw [← h1, walkWeight_one, projUWalk_length] at hqR
          exact_mod_cast hqR
        rw [hd] at hle_G
        have htr_le : (O.compTree.dist rR ⟨z, hz⟩ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle_G
        have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        nlinarith
  · rw [dite_false_eq hz]
    have htop : edistAvoid G x r z = ⊤ := by
      by_contra hfin
      obtain ⟨p, _, _⟩ := exists_path_length_eq_edistAvoid hfin
      exact hz ⟨p.1⟩
    exact ⟨⟨fun _ ↦ htop, fun _ ↦ rfl⟩, fun _ h ↦ by cases h⟩

/-- **Theorem 4.5 (`\label{main-theorem-1+epsilon}`, `main.tex:655-662`)**: Given any finite
undirected unweighted graph $G = (V, E)$, any source $r \in V$, and any $\epsilon > 0$, there
exists a concrete `EpsPathOracle G r ε` of size
$O\bigl(n \frac{\log n}{\min(\epsilon, 1)^3}\bigr)$ (specifically
$\le 896 n (\ln n + 1) / \min(\epsilon, 1)^3$ words, hence $\le 896 n (\ln n + 1) / \epsilon^3$
for $0 < \epsilon \le 1$) that reports a $(1+\epsilon)$-approximate avoiding shortest walk from
$r$ to any $z \in V$ avoiding any failed vertex $x \in V$. -/
theorem theorem_main_one_plus_eps [Fintype V] (G : SimpleGraph V) (r : V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ O : EpsPathOracle G r ε,
      (O.spaceWords : ℝ) ≤
        896 * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ) + 1) / (min ε 1) ^ 3 ∧
      ∀ z x : V,
        (O.queryWalk z x = none ↔ edistAvoid G x r z = ⊤) ∧
        (∀ p : G.Walk r z, O.queryWalk z x = some p →
          x ∉ p.support ∧
          ∀ d : ℕ, edistAvoid G x r z = (d : ℕ∞) → (p.length : ℝ) ≤ (1 + ε) * (d : ℝ)) := by
  classical
  set δ := min ε 1
  have hδ0 : 0 < δ := lt_min hε zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right ε 1
  have hδε : δ ≤ ε := min_le_left ε 1
  set ε' := δ / 6
  have hε'0 : 0 < ε' := by dsimp only [ε']; linarith
  have hε'1 : ε' < 1 := by dsimp only [ε']; linarith
  have h6ε' : 6 * ε' ≤ ε := by dsimp only [ε']; linarith
  -- Build BFS tree on `R = {v | G.Reachable r v}`.
  let R := ({v : V | G.Reachable r v} : Set V)
  let GR := G.induce {v : V | G.Reachable r v}
  let rR : R := ⟨r, SimpleGraph.Reachable.refl r⟩
  let instR : Fintype R := Fintype.ofFinite R
  have hw1 : IsPosWeight GR (fun _ _ ↦ (1 : NNReal)) :=
    ⟨fun {_ _} _ ↦ zero_lt_one, fun _ _ ↦ rfl⟩
  have hconnR : GR.Connected := by
    have : Nonempty R := ⟨rR⟩
    refine ⟨fun a b ↦ ?_⟩
    have hreach : ∀ u : R, GR.Reachable rR u := fun u ↦ by
      obtain ⟨p⟩ := u.2
      exact ⟨projUWalk (SimpleGraph.Reachable.refl r) p⟩
    exact (hreach a).symm.trans (hreach b)
  obtain ⟨TR, hBFS⟩ := exists_isShortestPathTree hconnR hw1 rR
  let : Fintype R := instR
  let S := specialSet hBFS.isTree rR ε'
  let Sfin := (Set.toFinite S).toFinset
  -- Step 1: Optimal avoiding walk `P(r, c, parent(c))` for each `c ≠ rR`.
  let parW : ∀ c : R, c ≠ rR →
      Option {p : GR.Walk rR c // hBFS.isTree.treeParent rR c ∉ p.support} := fun c _ ↦
    if hfin : edistAvoid GR (hBFS.isTree.treeParent rR c) rR c ≠ ⊤ then
      let h := exists_path_length_eq_edistAvoid hfin
      some ⟨(Classical.choose h).1, (Classical.choose_spec h).1⟩
    else none
  have hparW_spec : ∀ (c : R) (hc : c ≠ rR),
      (parW c hc = none ↔ edistAvoid GR (hBFS.isTree.treeParent rR c) rR c = ⊤) ∧
      ∀ p hp, parW c hc = some ⟨p, hp⟩ →
        (p.length : ℕ∞) = edistAvoid GR (hBFS.isTree.treeParent rR c) rR c := by
    intro c hc
    dsimp only [parW]
    split_ifs with hfin
    · refine ⟨by simp [hfin], fun p hp hsome ↦ ?_⟩
      have hpeq : p = (Classical.choose (exists_path_length_eq_edistAvoid hfin)).1 :=
        congrArg Subtype.val (Option.some.inj hsome).symm
      rw [hpeq]
      exact (Classical.choose_spec (exists_path_length_eq_edistAvoid hfin)).2
    · push Not at hfin
      exact ⟨by simp [hfin], fun _ _ h ↦ by simp at h⟩
  -- Steps 2–4: Instantiate the opaque helpers `prevS`, `detII`, `ptrI`.
  let prevS : R → R := fun v ↦ Classical.choose (prevS_exists hBFS hε'0 v)
  have hprevS_spec : ∀ v : R,
      hBFS.isTree.IsAncestor rR (prevS v) v ∧ prevS v ∈ S ∧
      (v ∈ S → v ≠ rR →
        (∀ x : R, hBFS.isTree.IsAncestor rR (prevS v) x → hBFS.isTree.IsAncestor rR x v →
          x ≠ v → (TR.dist (childToward hBFS.isTree rR x v) v : ℝ) ≤ ε' * (TR.dist rR v : ℝ)) ∧
        (TR.dist rR (prevS v) < TR.dist rR v ∨ TR.dist rR v = 1)) :=
    fun v ↦ Classical.choose_spec (prevS_exists hBFS hε'0 v)
  have hprev_short : ∀ v : R, hBFS.isTree.IsAncestor rR (prevS v) v ∧ prevS v ∈ S ∧
      (v ∈ S → v ≠ rR → TR.dist rR (prevS v) < TR.dist rR v ∨ TR.dist rR v = 1) :=
    fun v ↦ ⟨(hprevS_spec v).1, (hprevS_spec v).2.1, fun h1 h2 ↦ ((hprevS_spec v).2.2 h1 h2).2⟩
  let detII : ∀ v : R, List (ℕ × GR.Walk rR v) := fun v ↦
    Classical.choose (detII_exists hBFS hε'0 prevS (fun u ↦ (hprevS_spec u).1) v)
  have hdetII_spec : ∀ v : R,
      (detII v |>.map (fun e ↦ e.2.length + 1)).sum ≤
        (Nat.floor (Real.log (Fintype.card R : ℝ) / Real.log (1 + ε')) + 1) *
          (Nat.floor ((TR.dist rR v : ℝ) / ε') + 1) ∧
      (∀ e ∈ detII v, ∀ x : R, hBFS.isTree.IsAncestor rR x (prevS v) →
        e.1 ≤ TR.dist rR x → x ∉ e.2.support) ∧
      (v ∈ S → v ≠ rR → ∀ x : R, hBFS.isTree.IsAncestor rR x (prevS v) →
        HasTypeIIDetour hBFS v (prevS v) x →
        ∀ d : ℕ, edistAvoid GR x rR v = (d : ℕ∞) → (d : ℝ) < (TR.dist rR v : ℝ) / ε' →
          ∃ e ∈ detII v, x ∉ e.2.support ∧ (e.2.length : ℝ) ≤ (1 + ε') * (d : ℝ)) :=
    fun v ↦ Classical.choose_spec (detII_exists hBFS hε'0 prevS (fun u ↦ (hprevS_spec u).1) v)
  let ptrI : ∀ v : R, Fin (TR.dist rR v) → Option R := fun v k ↦
    Classical.choose (ptrI_exists hBFS prevS hprev_short v k)
  have hptrI_spec : ∀ (v : R) (k : Fin (TR.dist rR v)),
      (∀ w : R, ptrI v k = some w →
        let x := ancestorAtDepth hBFS.isTree rR v k.1
        hBFS.isTree.IsAncestor rR x w ∧ x ≠ w ∧ hBFS.isTree.IsAncestor rR w v ∧ w ∈ S ∧
        w ≠ rR ∧
        edistAvoid GR x rR w + (TR.dist w v : ℕ∞) = edistAvoid GR x rR v ∧
        (hBFS.isTree.IsAncestor rR (prevS w) x ∨ HasTypeIIDetour hBFS w (prevS w) x)) ∧
      (v ∈ S → v ≠ rR →
        let x := ancestorAtDepth hBFS.isTree rR v k.1
        hBFS.isTree.IsAncestor rR x (prevS v) → x ≠ prevS v →
        edistAvoid GR x rR v ≠ ⊤ → ¬ HasTypeIIDetour hBFS v (prevS v) x →
          (ptrI v k).isSome) :=
    fun v k ↦ Classical.choose_spec (ptrI_exists hBFS prevS hprev_short v k)
  -- Step 5: Assemble the concrete `EpsPathOracle`.
  let O : EpsPathOracle G r ε :=
    { eps' := ε'
      eps'_bounds := ⟨hε'0, hε'1⟩
      compFintype := instR
      compTree := TR
      compBFS := hBFS
      parentAvoidWalk := parW
      prevSpecial := prevS
      typeIPtr := ptrI
      typeIIDetours := detII
      spaceWords_eq := rfl }
  -- Helper: `O.querySpecialDirect v x` guarantees `(1 + 2ε')` stretch when `v' ⪯ x` or
  -- `HasTypeIIDetour` or `edistAvoid ≥ level(v) / ε'`.
  have hqDirect : ∀ (v x : R) (hvS : v ∈ S) (hvr : v ≠ rR)
      (hxv : hBFS.isTree.IsAncestor rR x v) (hne : x ≠ v),
      (hBFS.isTree.IsAncestor rR (prevS v) x ∨ HasTypeIIDetour hBFS v (prevS v) x ∨
        ∀ d : ℕ, edistAvoid GR x rR v = (d : ℕ∞) → (TR.dist rR v : ℝ) / ε' ≤ (d : ℝ)) →
      (O.querySpecialDirect v x hxv hne = none ↔ edistAvoid GR x rR v = ⊤) ∧
      (∀ q : GR.Walk rR v, O.querySpecialDirect v x hxv hne = some q →
        x ∉ q.support ∧
        ∀ d : ℕ, edistAvoid GR x rR v = (d : ℕ∞) → (q.length : ℝ) ≤ (1 + 2 * ε') * (d : ℝ)) := by
    intro v x hvS hvr hxv hne hcase
    let c := childToward hBFS.isTree rR x v
    have hxc : hBFS.isTree.IsChild rR x c := isChild_childToward hBFS.isTree hxv hne
    have hcv : hBFS.isTree.IsAncestor rR c v := childToward_isAncestor hBFS.isTree
    have hcr : c ≠ rR := by
      intro h
      have hd := (hBFS.isTree.isChild_iff_adj_and_dist_eq.mp hxc).2
      rw [h, SimpleGraph.dist_self] at hd; omega
    have hpar_c : hBFS.isTree.treeParent rR c = x :=
      hBFS.isTree.isAncestor_treeParent_of_isChild hxc
    have hx_out_c : x ∉ hBFS.isTree.sector rR c := hBFS.isTree.notMem_sector_of_isChild hxc
    have hreach_eq : edistAvoid GR x rR v ≠ ⊤ ↔ edistAvoid GR x rR c ≠ ⊤ :=
      (edistAvoid_via_ancestor_le hBFS hcv hx_out_c).2
    let uchildOpt : Option (GR.Walk rR v) :=
      (parW c hcr).map fun ⟨q, _⟩ ↦ q.append ((hBFS.isTree.uniquePath c v).mapLe hBFS.le)
    have huchild_spec :
        (uchildOpt = none ↔ edistAvoid GR x rR v = ⊤) ∧
        (∀ q, uchildOpt = some q → x ∉ q.support ∧
          (q.length : ℕ∞) = edistAvoid GR x rR c + (TR.dist c v : ℕ∞)) := by
      dsimp only [uchildOpt]
      cases hpw : parW c hcr with
      | none =>
        have htop_c : edistAvoid GR x rR c = ⊤ := by
          rw [← hpar_c]; exact (hparW_spec c hcr).1.mp hpw
        have htop_v : edistAvoid GR x rR v = ⊤ := by
          by_contra hfin; exact (hreach_eq.mp hfin) htop_c
        simp [htop_v]
      | some qsub =>
        rcases qsub with ⟨q0, hq0_av⟩
        have hq0_len : (q0.length : ℕ∞) = edistAvoid GR x rR c := by
          rw [← hpar_c]; exact (hparW_spec c hcr).2 q0 hq0_av hpw
        have hfin_c : edistAvoid GR x rR c ≠ ⊤ := by rw [← hq0_len]; exact ENat.natCast_ne_top _
        have hfin_v : edistAvoid GR x rR v ≠ ⊤ := hreach_eq.mpr hfin_c
        refine ⟨by simp [hfin_v], fun q hq ↦ ?_⟩
        obtain rfl := Option.some.inj hq
        refine ⟨?_, ?_⟩
        · intro hmem
          rcases (SimpleGraph.Walk.mem_support_append_iff q0 _).mp hmem with h1 | h2
          · exact hq0_av (hpar_c.symm ▸ h1)
          · rw [SimpleGraph.Walk.support_mapLe_eq_support] at h2
            exact hx_out_c (mem_sector_of_mem_uniquePath hBFS.isTree hcv h2)
        · rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_mapLe,
            hBFS.isTree.uniquePath_length_eq_dist c v, Nat.cast_add, hq0_len]
    -- Show `uchildOpt` bound when `v' ⪯ x` or `level(v) / ε' ≤ d`.
    have huchild_approx : ∀ (q : GR.Walk rR v) (d : ℕ), uchildOpt = some q →
        edistAvoid GR x rR v = (d : ℕ∞) →
        (hBFS.isTree.IsAncestor rR (prevS v) x ∨ (TR.dist rR v : ℝ) / ε' ≤ (d : ℝ)) →
        (q.length : ℝ) ≤ (1 + 2 * ε') * (d : ℝ) := by
      intro q d hq hd hor
      have hlen_eq := (huchild_spec.2 q hq).2
      have hdet_le := unweighted_detour_via_child_le hBFS hxv hne
      rw [← hlen_eq, hd] at hdet_le
      have hnat : q.length ≤ d + 2 * TR.dist c v := by exact_mod_cast hdet_le
      have hq_real : (q.length : ℝ) ≤ (d : ℝ) + 2 * (TR.dist c v : ℝ) := by exact_mod_cast hnat
      have htr_le : (TR.dist rR v : ℝ) ≤ (d : ℝ) := by
        have h1 := tree_dist_le_edistAvoid (x := x) hBFS (v := v)
        rw [hd] at h1
        exact_mod_cast h1
      rcases hor with hv'x | hlarge
      · have hcv_le := ((hprevS_spec v).2.2 hvS hvr).1 x hv'x hxv hne
        have h2 : (TR.dist c v : ℝ) ≤ ε' * (d : ℝ) :=
          hcv_le.trans (mul_le_mul_of_nonneg_left htr_le hε'0.le)
        linarith
      · have hcv_lt : TR.dist c v ≤ TR.dist rR v := by
          have happ := hBFS.isTree.uniquePath_append_of_mem_support hcv
          have hlen := congrArg SimpleGraph.Walk.length happ
          rw [SimpleGraph.Walk.length_append, hBFS.isTree.uniquePath_length_eq_dist rR c,
            hBFS.isTree.uniquePath_length_eq_dist c v,
            hBFS.isTree.uniquePath_length_eq_dist rR v] at hlen
          omega
        have h1 : (TR.dist rR v : ℝ) ≤ ε' * (d : ℝ) := by
          have := (div_le_iff₀ hε'0).mp hlarge
          linarith
        have h2 : (TR.dist c v : ℝ) ≤ ε' * (d : ℝ) :=
          (by exact_mod_cast hcv_lt : (TR.dist c v : ℝ) ≤ _).trans h1
        linarith
    have hnot_xv' : ¬ hBFS.isTree.IsAncestor rR x (prevS v) →
        hBFS.isTree.IsAncestor rR (prevS v) x := fun hxv' ↦ by
      have hle : TR.dist rR (prevS v) ≤ TR.dist rR x := by
        by_contra hgt; push Not at hgt
        exact hxv' (isAncestor_of_isAncestor_of_dist_le hBFS.isTree hxv
          (hprevS_spec v).1 (le_of_lt hgt))
      exact isAncestor_of_isAncestor_of_dist_le hBFS.isTree (hprevS_spec v).1 hxv hle
    -- Unfold `querySpecialDirect` and match on `validII`.
    unfold EpsPathOracle.querySpecialDirect
    dsimp only
    set validII := (O.typeIIDetours v).filter fun e ↦ x ∉ e.2.support
    cases hval : validII with
    | nil =>
      refine ⟨huchild_spec.1, fun q hq ↦ ⟨(huchild_spec.2 q hq).1, fun d hd ↦ ?_⟩⟩
      rcases hcase with hv'x | hII | hlarge
      · exact huchild_approx q d hq hd (Or.inl hv'x)
      · by_cases hlt : (d : ℝ) < (TR.dist rR v : ℝ) / ε'
        · by_cases hxv' : hBFS.isTree.IsAncestor rR x (prevS v)
          · obtain ⟨e, heL, hex, _⟩ := (hdetII_spec v).2.2 hvS hvr x hxv' hII d hd hlt
            have hmem : e ∈ validII := List.mem_filter.mpr ⟨heL, by simpa using hex⟩
            rw [hval] at hmem; simp at hmem
          · exact huchild_approx q d hq hd (Or.inl (hnot_xv' hxv'))
        · push Not at hlt; exact huchild_approx q d hq hd (Or.inr hlt)
      · exact huchild_approx q d hq hd (Or.inr (hlarge d hd))
    | cons e0 es =>
      dsimp only
      set bestII := es.foldl (fun acc e ↦ if e.2.length < acc.2.length then e else acc) e0
      have hbest_mem : bestII ∈ e0 :: es := (foldl_min_walk_mem_and_le es e0).1
      have hbest_min : ∀ e ∈ e0 :: es, bestII.2.length ≤ e.2.length :=
        (foldl_min_walk_mem_and_le es e0).2
      have hbest_av : x ∉ bestII.2.support := by
        have hm : bestII ∈ validII := hval ▸ hbest_mem
        simpa using (List.mem_filter.mp hm).2
      have hfin_v : edistAvoid GR x rR v ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) (edistAvoid_le bestII.2 hbest_av)
      have huc_defeq : ∀ (pf : childToward O.compBFS.isTree ⟨r, SimpleGraph.Reachable.refl r⟩ x v ≠
          ⟨r, SimpleGraph.Reachable.refl r⟩),
          (O.parentAvoidWalk (childToward O.compBFS.isTree ⟨r,
            SimpleGraph.Reachable.refl r⟩ x v) pf).map
            (fun ⟨q, _⟩ ↦ q.append ((O.compBFS.isTree.uniquePath
              (childToward O.compBFS.isTree ⟨r, SimpleGraph.Reachable.refl r⟩ x v) v).mapLe
              O.compBFS.le)) = uchildOpt := fun _ ↦ rfl
      rw [huc_defeq]
      cases huc : uchildOpt with
      | none => exact (hfin_v (huchild_spec.1.mp huc)).elim
      | some uWalk =>
        dsimp only
        have hmin_bound : ∀ d : ℕ, edistAvoid GR x rR v = (d : ℕ∞) →
            ((min bestII.2.length uWalk.length : ℕ) : ℝ) ≤ (1 + 2 * ε') * (d : ℝ) := by
          intro d hd
          have hle_u : ((min bestII.2.length uWalk.length : ℕ) : ℝ) ≤ (uWalk.length : ℝ) :=
            Nat.cast_le.mpr (min_le_right _ _)
          have hle_b : ((min bestII.2.length uWalk.length : ℕ) : ℝ) ≤ (bestII.2.length : ℝ) :=
            Nat.cast_le.mpr (min_le_left _ _)
          rcases hcase with hv'x | hII | hlarge
          · exact hle_u.trans (huchild_approx uWalk d huc hd (Or.inl hv'x))
          · by_cases hlt : (d : ℝ) < (TR.dist rR v : ℝ) / ε'
            · by_cases hxv' : hBFS.isTree.IsAncestor rR x (prevS v)
              · obtain ⟨e, heL, hex, helen⟩ := (hdetII_spec v).2.2 hvS hvr x hxv' hII d hd hlt
                have he_in : e ∈ e0 :: es := hval ▸ List.mem_filter.mpr ⟨heL, by simpa using hex⟩
                have h1 : (bestII.2.length : ℝ) ≤ (e.2.length : ℝ) :=
                  Nat.cast_le.mpr (hbest_min e he_in)
                have h2 : (1 + ε') * (d : ℝ) ≤ (1 + 2 * ε') * (d : ℝ) := by
                  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; nlinarith
                exact hle_b.trans (h1.trans (helen.trans h2))
              · exact hle_u.trans (huchild_approx uWalk d huc hd (Or.inl (hnot_xv' hxv')))
            · push Not at hlt; exact hle_u.trans (huchild_approx uWalk d huc hd (Or.inr hlt))
          · exact hle_u.trans (huchild_approx uWalk d huc hd (Or.inr (hlarge d hd)))
        split_ifs with hle_len
        · refine ⟨by simp [hfin_v], fun q hq ↦ ?_⟩
          obtain rfl := Option.some.inj hq
          refine ⟨hbest_av, fun d hd ↦ ?_⟩
          have hm : min bestII.2.length uWalk.length = bestII.2.length := min_eq_left hle_len
          rw [← hm]; exact hmin_bound d hd
        · refine ⟨by simp [hfin_v], fun q hq ↦ ?_⟩
          obtain rfl := Option.some.inj hq
          refine ⟨(huchild_spec.2 uWalk huc).1, fun d hd ↦ ?_⟩
          have hm : min bestII.2.length uWalk.length = uWalk.length :=
            min_eq_right (le_of_lt (not_le.mp hle_len))
          rw [← hm]; exact hmin_bound d hd
  -- Helper: `O.querySpecial v x` gives `(1 + 2ε')` stretch for EVERY `v ∈ S \ {rR}` and `x ≺ v`.
  have hqSpecial : ∀ (v x : R) (hvS : v ∈ S) (hvr : v ≠ rR)
      (hxv : hBFS.isTree.IsAncestor rR x v) (hne : x ≠ v),
      (O.querySpecial v x hxv hne = none ↔ edistAvoid GR x rR v = ⊤) ∧
      (∀ q : GR.Walk rR v, O.querySpecial v x hxv hne = some q →
        x ∉ q.support ∧
        ∀ d : ℕ, edistAvoid GR x rR v = (d : ℕ∞) → (q.length : ℝ) ≤ (1 + 2 * ε') * (d : ℝ)) := by
    intro v x hvS hvr hxv hne
    unfold EpsPathOracle.querySpecial
    dsimp only
    have hlt : TR.dist rR x < TR.dist rR v := by
      have := hBFS.isTree.vertexLength_lt_of_isAncestor_ne hxv hne
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at this
      exact this
    have hx_anc_eq : ancestorAtDepth hBFS.isTree rR v (TR.dist rR x) = x := by
      have h1 := ancestorAtDepth_isAncestor hBFS.isTree rR v (TR.dist rR x)
      have h2 := dist_ancestorAtDepth hBFS.isTree (le_of_lt hlt)
      exact hBFS.isTree.isAncestor_antisymm
        (isAncestor_of_isAncestor_of_dist_le hBFS.isTree h1 hxv (by omega))
        (isAncestor_of_isAncestor_of_dist_le hBFS.isTree hxv h1 (by omega))
    generalize_proofs hr_q hlt_q
    cases hptr : O.typeIPtr v ⟨O.compTree.dist ⟨r, hr_q⟩ x, hlt_q⟩ with
    | some w =>
      dsimp only
      have hptr' : ptrI v ⟨TR.dist rR x, hlt⟩ = some w := hptr
      have hwsp := (hptrI_spec v ⟨TR.dist rR x, hlt⟩).1 w hptr'
      dsimp only at hwsp
      rw [hx_anc_eq] at hwsp
      obtain ⟨hxw, hxw_ne, hwv, hwS, hwr, hadd_eq, hor_w⟩ := hwsp
      split_ifs with hw_if
      · have hqW := hqDirect w x hwS hwr hw_if.1 hw_if.2.1 (by
          rcases hor_w with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2))
        cases hres : O.querySpecialDirect w x hw_if.1 hw_if.2.1 with
        | none =>
          have htop_w : edistAvoid GR x rR w = ⊤ := hqW.1.mp hres
          have htop_v : edistAvoid GR x rR v = ⊤ := by rw [← hadd_eq, htop_w]; simp
          simp [htop_v]
        | some qw =>
          have hqwsp := hqW.2 qw hres
          have hfin_w : edistAvoid GR x rR w ≠ ⊤ := by rw [ne_eq, ← hqW.1, hres]; simp
          have hfin_v : edistAvoid GR x rR v ≠ ⊤ := by
            rw [← hadd_eq]
            intro h
            rw [ENat.add_eq_top] at h
            exact h.elim hfin_w (ENat.natCast_ne_top _)
          refine ⟨by simp [hfin_v], fun q hq ↦ ?_⟩
          obtain rfl := Option.some.inj hq
          refine ⟨?_, fun d hd ↦ ?_⟩
          · intro hmem
            rcases (SimpleGraph.Walk.mem_support_append_iff qw _).mp hmem with h1 | h2
            · exact hqwsp.1 h1
            · rw [SimpleGraph.Walk.support_mapLe_eq_support] at h2
              have hwx := mem_sector_of_mem_uniquePath hBFS.isTree hwv h2
              exact hxw_ne (hBFS.isTree.isAncestor_antisymm hxw hwx)
          · obtain ⟨dw, hdw⟩ := ENat.ne_top_iff_exists.mp hfin_w
            have hsum_d : dw + TR.dist w v = d := by
              rw [← hdw, hd] at hadd_eq
              exact_mod_cast hadd_eq
            have hqw_le := hqwsp.2 dw hdw.symm
            rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_mapLe,
              hBFS.isTree.uniquePath_length_eq_dist w v]
            push_cast
            have hsum_r : (dw : ℝ) + (TR.dist w v : ℝ) = (d : ℝ) := by exact_mod_cast hsum_d
            have hwv0 : (0 : ℝ) ≤ (TR.dist w v : ℝ) := Nat.cast_nonneg _
            nlinarith
      · exact (hw_if ⟨hxw, hxw_ne, hwv⟩).elim
    | none =>
      dsimp only
      have hptr' : ptrI v ⟨TR.dist rR x, hlt⟩ = none := hptr
      by_cases hfin : edistAvoid GR x rR v = ⊤
      · have hqD := hqDirect v x hvS hvr hxv hne (Or.inr (Or.inr fun d hd ↦ by
          rw [hfin] at hd; exact (ENat.natCast_ne_top d hd.symm).elim))
        exact hqD
      · have hcase_v : hBFS.isTree.IsAncestor rR (prevS v) x ∨
        HasTypeIIDetour hBFS v (prevS v) x := by
          by_cases h1 : hBFS.isTree.IsAncestor rR (prevS v) x
          · exact Or.inl h1
          · right
            by_contra hnotII
            have hxv' : hBFS.isTree.IsAncestor rR x (prevS v) := by
              have hle : TR.dist rR x ≤ TR.dist rR (prevS v) := by
                by_contra hgt
                push Not at hgt
                exact h1 (isAncestor_of_isAncestor_of_dist_le hBFS.isTree (hprevS_spec v).1 hxv
                  (le_of_lt hgt))
              exact isAncestor_of_isAncestor_of_dist_le hBFS.isTree hxv (hprevS_spec v).1 hle
            have hne_v' : x ≠ prevS v := fun h ↦ h1 (h ▸ hBFS.isTree.isAncestor_refl rR x)
            have his := (hptrI_spec v ⟨TR.dist rR x, hlt⟩).2 hvS hvr
              (by rwa [hx_anc_eq]) (by rwa [hx_anc_eq]) (by rwa [hx_anc_eq]) (by rwa [hx_anc_eq])
            rw [hptr'] at his
            simp at his
        exact hqDirect v x hvS hvr hxv hne (by
          rcases hcase_v with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2))
  -- Step 6: Prove space bound and full query correctness!
  refine ⟨O, ?_, ?_⟩
  · -- Space bound: `≤ 896 * n * (log n + 1) / δ ^ 3`.
    rw [O.spaceWords_eq]
    dsimp only [O]
    have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    have hnR_pos : 1 ≤ Fintype.card R := Fintype.card_pos_iff.mpr ⟨rR⟩
    have hnR_le : Fintype.card R ≤ Fintype.card V :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hn_r : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn_pos
    have hnR_r : (Fintype.card R : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hnR_le
    have hlogn0 : 0 ≤ Real.log (Fintype.card V : ℝ) := Real.log_nonneg hn_r
    have hlogR_le : Real.log (Fintype.card R : ℝ) ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_le_log (by exact_mod_cast hnR_pos) hnR_r
    have hlog1p : ε' / 2 ≤ Real.log (1 + ε') := half_le_log_one_add hε'0 hε'1.le
    have hlog1p_pos : 0 < Real.log (1 + ε') := by linarith
    have hK_le : ((Nat.floor (Real.log (Fintype.card R : ℝ) / Real.log (1 + ε')) + 1 : ℕ) : ℝ) ≤
        (12 / δ) * (Real.log (Fintype.card V : ℝ) + 1) := by
      have hfl : (Nat.floor (Real.log (Fintype.card R : ℝ) / Real.log (1 + ε')) : ℝ) ≤
          Real.log (Fintype.card R : ℝ) / Real.log (1 + ε') :=
        Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast hnR_pos)) hlog1p_pos.le)
      have hdiv_le : Real.log (Fintype.card R : ℝ) / Real.log (1 + ε') ≤
          (12 / δ) * Real.log (Fintype.card V : ℝ) := by
        have h1 : Real.log (Fintype.card R : ℝ) / Real.log (1 + ε') ≤
            Real.log (Fintype.card V : ℝ) / (ε' / 2) := by
          calc
            Real.log (Fintype.card R : ℝ) / Real.log (1 + ε')
                ≤ Real.log (Fintype.card V : ℝ) / Real.log (1 + ε') :=
                  div_le_div_of_nonneg_right hlogR_le hlog1p_pos.le
            _ ≤ Real.log (Fintype.card V : ℝ) / (ε' / 2) :=
                  div_le_div_of_nonneg_left hlogn0 (by linarith) hlog1p
        have h2 : Real.log (Fintype.card V : ℝ) / (ε' / 2) =
            (12 / δ) * Real.log (Fintype.card V : ℝ) := by
          dsimp only [ε']; field_simp; ring
        linarith
      have h12 : (1 : ℝ) ≤ 12 / δ := by rw [le_div_iff₀ hδ0]; linarith
      push_cast
      nlinarith
    have hsum_lvl : ∑ v ∈ Sfin, (TR.dist rR v : ℝ) ≤ (12 / δ) * (Fintype.card V : ℝ) := by
      have h1 := sum_level_specialSet_le hBFS.isTree rR hε'0
      have h2 : (2 / ε') * (Fintype.card R : ℝ) = (12 / δ) * (Fintype.card R : ℝ) := by
        dsimp only [ε']; field_simp; ring
      have h3 : (12 / δ) * (Fintype.card R : ℝ) ≤ (12 / δ) * (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_left hnR_r (by positivity)
      exact h1.trans (by linarith)
    have hSfin_card : (Sfin.card : ℝ) ≤ (Fintype.card V : ℝ) := by
      have : Sfin.card ≤ Fintype.card R := Finset.card_le_univ Sfin
      exact (Nat.cast_le.mpr this).trans hnR_r
    have hsum_II :
        ∑ v ∈ Sfin, ((List.sum ((detII v).map (fun e ↦ e.2.length + 1)) : ℕ) : ℝ) ≤
          (12 / δ) * (Real.log (Fintype.card V : ℝ) + 1) *
            ((73 / δ ^ 2) * (Fintype.card V : ℝ)) := by
      have hterm : ∀ v ∈ Sfin,
          ((List.sum ((detII v).map (fun e ↦ e.2.length + 1)) : ℕ) : ℝ) ≤
          ((12 / δ) * (Real.log (Fintype.card V : ℝ) + 1)) *
            ((6 / δ) * (TR.dist rR v : ℝ) + 1) := by
        intro v _
        have h1 : ((List.sum ((detII v).map (fun e ↦ e.2.length + 1)) : ℕ) : ℝ) ≤
            ((Nat.floor (Real.log (Fintype.card R : ℝ) / Real.log (1 + ε')) + 1 : ℕ) : ℝ) *
              ((Nat.floor ((TR.dist rR v : ℝ) / ε') + 1 : ℕ) : ℝ) := by
          exact_mod_cast (hdetII_spec v).1
        have h2 : ((Nat.floor ((TR.dist rR v : ℝ) / ε') + 1 : ℕ) : ℝ) ≤
            (6 / δ) * (TR.dist rR v : ℝ) + 1 := by
          have hfl := Nat.floor_le (div_nonneg (Nat.cast_nonneg (TR.dist rR v)) hε'0.le)
          have heq : (TR.dist rR v : ℝ) / ε' = (6 / δ) * (TR.dist rR v : ℝ) := by
            dsimp only [ε']; field_simp
          push_cast
          linarith
        exact h1.trans (mul_le_mul hK_le h2 (by positivity) (by positivity))
      calc
        ∑ v ∈ Sfin, ((List.sum ((detII v).map (fun e ↦ e.2.length + 1)) : ℕ) : ℝ)
            ≤ ∑ v ∈ Sfin, ((12 / δ) * (Real.log (Fintype.card V : ℝ) + 1)) *
                ((6 / δ) * (TR.dist rR v : ℝ) + 1) := Finset.sum_le_sum hterm
        _ = ((12 / δ) * (Real.log (Fintype.card V : ℝ) + 1)) *
              ((6 / δ) * (∑ v ∈ Sfin, (TR.dist rR v : ℝ)) + (Sfin.card : ℝ)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                nsmul_eq_mul, mul_one]
        _ ≤ ((12 / δ) * (Real.log (Fintype.card V : ℝ) + 1)) *
              ((73 / δ ^ 2) * (Fintype.card V : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have h6 : (6 / δ) * ∑ v ∈ Sfin, (TR.dist rR v : ℝ) ≤
                  (72 / δ ^ 2) * (Fintype.card V : ℝ) := by
                have h := mul_le_mul_of_nonneg_left hsum_lvl (by positivity : (0 : ℝ) ≤ 6 / δ)
                have heq : (6 / δ) * ((12 / δ) * (Fintype.card V : ℝ)) =
                    (72 / δ ^ 2) * (Fintype.card V : ℝ) := by field_simp; ring
                linarith
              have h1d : (1 : ℝ) ≤ 1 / δ ^ 2 := by
                rw [le_div_iff₀ (sq_pos_of_pos hδ0)]
                nlinarith
              have hcard_le : (Sfin.card : ℝ) ≤ (1 / δ ^ 2) * (Fintype.card V : ℝ) :=
                hSfin_card.trans (by nlinarith)
              have hadd_eq : (72 / δ ^ 2) * (Fintype.card V : ℝ) +
                  (1 / δ ^ 2) * (Fintype.card V : ℝ) = (73 / δ ^ 2) * (Fintype.card V : ℝ) := by
                ring
              linarith
    set W : ℝ := (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ) + 1) / δ ^ 3
    have hδ3_le : δ ^ 3 ≤ 1 := by
      have hsq : δ ^ 2 ≤ 1 := by nlinarith
      rw [pow_succ]; nlinarith
    have hterm1 : ((4 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) : ℕ) : ℝ) ≤ 8 * W := by
      have hlog2 := natLog_two_le_two_mul_log hn_pos
      have hstep : ((4 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) : ℕ) : ℝ) ≤
          8 * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ) + 1) := by push_cast; nlinarith
      have hdiv : 8 * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ) + 1) ≤ 8 * W := by
        dsimp only [W]; rw [mul_div_assoc', le_div_iff₀ (pow_pos hδ0 3)]; nlinarith
      exact hstep.trans hdiv
    have hterm2 : ∑ v ∈ Sfin, (TR.dist rR v : ℝ) ≤ 12 * W := by
      refine hsum_lvl.trans ?_
      dsimp only [W]; rw [mul_div_assoc', le_div_iff₀ (pow_pos hδ0 3)]
      have hsq : δ ^ 2 ≤ 1 := by nlinarith
      have heq : (12 / δ) * (Fintype.card V : ℝ) * δ ^ 3 = 12 * (Fintype.card V : ℝ) * δ ^ 2 := by
        field_simp
      rw [heq]; nlinarith
    have hterm3 : ∑ v ∈ Sfin, ((List.sum ((detII v).map (fun e ↦ e.2.length + 1)) : ℕ) : ℝ) ≤
        876 * W := by
      have heq : (12 / δ) * (Real.log (Fintype.card V : ℝ) + 1) *
          ((73 / δ ^ 2) * (Fintype.card V : ℝ)) = 876 * W := by dsimp only [W]; field_simp; ring
      linarith
    have hcast_eq :
        (((4 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) +
          ∑ v ∈ Sfin, (TR.dist rR v + List.sum ((detII v).map (fun e ↦ e.2.length +
            1)))) : ℕ) : ℝ) =
        ((4 * Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) : ℕ) : ℝ) +
          (∑ v ∈ Sfin, (TR.dist rR v : ℝ)) +
          ∑ v ∈ Sfin, ((List.sum ((detII v).map (fun e ↦ e.2.length + 1)) : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sum]; simp_rw [Nat.cast_add]; rw [Finset.sum_add_distrib,
        add_assoc]
    have h896 : 896 * (Fintype.card V : ℝ) * (Real.log (Fintype.card V : ℝ) + 1) / δ ^ 3 =
        896 * W := by dsimp only [W]; ring
    rw [hcast_eq, h896]
    linarith
  · -- Full query correctness for every `z, x : V`.
    exact queryWalk_correct O h6ε' hparW_spec hqSpecial

end OnePlusEpsPathOracle


end Papers.arxiv_1001_0824

end
