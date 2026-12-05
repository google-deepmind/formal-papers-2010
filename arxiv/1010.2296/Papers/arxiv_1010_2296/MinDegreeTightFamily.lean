module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Anita Das, Deepak
   Rajendraprasad, Nithin M. Varma, "Rainbow Connection Number and Connected Dominating Sets",
   arXiv:1010.2296 (v1), https://arxiv.org/abs/1010.2296, DOI: https://doi.org/10.1002/jgt.20643.
   Original paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.StepDomination
public import PaperLib.Combinatorics.EdgeColoring.RainbowConnection

import PaperLib.Combinatorics.EdgeColoring.RainbowMetric
import Mathlib.Tactic.Positivity

/-!
# Layered Minimum-Degree Tight Extremal Family for Domination and Rainbow Connection

This module formalizes the Erdős–Pach–Pollack–Tuza / Caro–Lev–Roditty–Tuza–Yuster layered extremal
graph family establishing the infinite-family lower bounds on the connected two-step domination
number $\gamma_{\mathrm{c}}^2(G)$ and the rainbow connection number $\mathrm{rc}(G)$ in terms of
order $n$ and minimum degree $\delta \ge 2$ from Sections 2 and 3.3 of Chandran, Das,
Rajendraprasad, and Varma (`arXiv:1010.2296v1`):

1. **Layered extremal graph construction (`minDegreeTightLayerSize`,
   `MinDegreeTightVertex`, `minDegreeTightGraph`)**:
   for parameters $\delta, k \in \mathbb{N}$, arranges $3k$ layers $V_0, \dots, V_{3k - 1}$ with
   $|V_1| = |V_{3k - 2}| = \delta$, $|V_i| = \delta - 1$ for all remaining layers with
   $i \equiv 1 \pmod{3}$, and $|V_i| = 1$ otherwise, joining two distinct vertices whenever their
   layer indices differ by at most $1$.
2. **Exact structural invariants for $2 \le \delta$ and $2 \le k$**: proves positive layer sizes,
   exact vertex count $|V| = k(\delta + 1) + 2$, connectivity, exact minimum degree $\delta$, and
   exact diameter $3k - 1$.
3. **Fractional diameter identity and infinite tight families**: proves the exact real identity
   $\mathrm{diam}(G) = \frac{3(|V| - 2)}{\delta(G) + 1} - 1$, deduces the lower bounds
   $\gamma_{\mathrm{c}}^2(G) \ge \frac{3(|V| - 2)}{\delta(G) + 1} - 4$ and
   $\mathrm{rc}(G) \ge \frac{3(|V| - 2)}{\delta(G) + 1} - 1$ on `minDegreeTightGraph δ k`, and
   transports the family to `SimpleGraph (Fin n)` to obtain both `Set.Infinite` and arbitrarily
   large order formulations for every $\delta \ge 2$.

## Main declarations

- **Layered extremal graph construction**:
  `minDegreeTightLayerSize`, `minDegreeTightLayerSize_def`,
  `MinDegreeTightVertex`, `minDegreeTightGraph`,
  `instDecidableRelMinDegreeTightGraphAdj`, `minDegreeTightGraph_def`,
  `minDegreeTightGraph_adj`.
- **Exact invariants**:
  `minDegreeTightLayerSize_pos`, `card_minDegreeTightVertex`,
  `connected_minDegreeTightGraph`, `minDegree_minDegreeTightGraph`,
  `ediam_minDegreeTightGraph`, `diam_minDegreeTightGraph`.
- **Fractional diameter identity and tight lower bounds**:
  `cast_diam_minDegreeTightGraph`,
  `three_mul_card_sub_two_div_minDegree_sub_four_le_connectedStepDominationNumber_two`,
  `three_mul_card_sub_two_div_minDegree_sub_one_le_rainbowConnectionNumber`,
  `infinite_orders_connectedStepDominationNumber_two_ge`,
  `exists_card_ge_connectedStepDominationNumber_two_ge`,
  `infinite_orders_rainbowConnectionNumber_ge`,
  `exists_card_ge_rainbowConnectionNumber_ge`.

## Source correspondence

Corresponds to Sections 2 and 3.3 of `raindom.tex`
(`arXiv:1010.2296v1`):
- Theorem 8 and Section 3.3 (lines 246–250, 317, and 346–347, infinite-family lower bound on
  $\gamma_{\mathrm{c}}^2(G)$):
  `minDegreeTightLayerSize`, `MinDegreeTightVertex`, `minDegreeTightGraph`,
  `card_minDegreeTightVertex`, `connected_minDegreeTightGraph`, `minDegree_minDegreeTightGraph`,
  `diam_minDegreeTightGraph`, `cast_diam_minDegreeTightGraph`,
  `three_mul_card_sub_two_div_minDegree_sub_four_le_connectedStepDominationNumber_two`,
  `infinite_orders_connectedStepDominationNumber_two_ge`,
  `exists_card_ge_connectedStepDominationNumber_two_ge`.
- Theorem 10 and Remark 5 (Section 2, lines 262–274, infinite-family lower bound on
  $\mathrm{rc}(G)$):
  `three_mul_card_sub_two_div_minDegree_sub_one_le_rainbowConnectionNumber`,
  `infinite_orders_rainbowConnectionNumber_ge`,
  `exists_card_ge_rainbowConnectionNumber_ge`.
-/

@[expose] public section

namespace Papers.arxiv_1010_2296

open SimpleGraph

/-! ### 1. Layered Extremal Graph Construction -/

section Construction

/-- Layer cardinality of the `(δ, k)` minimum-degree tight extremal graph at layer
`i : Fin (3 * k)`: layers `1` and `3 * k - 2` have size `δ`, remaining layers congruent to
`1` modulo `3` have size `δ - 1`, and all other layers have size `1`. -/
def minDegreeTightLayerSize (δ k : ℕ) (i : Fin (3 * k)) : ℕ :=
  if i.val = 1 ∨ i.val = 3 * k - 2 then δ
  else if i.val % 3 = 1 then δ - 1
  else 1

/-- Definitional expansion of `minDegreeTightLayerSize`. -/
theorem minDegreeTightLayerSize_def (δ k : ℕ) (i : Fin (3 * k)) :
    minDegreeTightLayerSize δ k i =
      if i.val = 1 ∨ i.val = 3 * k - 2 then δ
      else if i.val % 3 = 1 then δ - 1
      else 1 := rfl

/-- Vertex type of the `(δ, k)` minimum-degree tight extremal graph, given as the sigma type over
layers `i : Fin (3 * k)` of `Fin (minDegreeTightLayerSize δ k i)`. -/
abbrev MinDegreeTightVertex (δ k : ℕ) : Type :=
  Σ i : Fin (3 * k), Fin (minDegreeTightLayerSize δ k i)

/-- The `(δ, k)` layered extremal simple graph on `MinDegreeTightVertex δ k`: two distinct vertices
are adjacent if and only if their layer indices differ by at most `1`. -/
def minDegreeTightGraph (δ k : ℕ) : SimpleGraph (MinDegreeTightVertex δ k) where
  Adj u v := u ≠ v ∧ u.1.val ≤ v.1.val + 1 ∧ v.1.val ≤ u.1.val + 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency instance for `minDegreeTightGraph`. -/
instance instDecidableRelMinDegreeTightGraphAdj (δ k : ℕ) :
    DecidableRel (minDegreeTightGraph δ k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.1.val ≤ v.1.val + 1 ∧ v.1.val ≤ u.1.val + 1))

/-- Definitional expansion of `minDegreeTightGraph`. -/
theorem minDegreeTightGraph_def (δ k : ℕ) :
    minDegreeTightGraph δ k =
      { Adj := fun u v ↦ u ≠ v ∧ u.1.val ≤ v.1.val + 1 ∧ v.1.val ≤ u.1.val + 1
        symm := (minDegreeTightGraph δ k).symm
        loopless := (minDegreeTightGraph δ k).loopless } := rfl

@[simp, grind =]
theorem minDegreeTightGraph_adj {δ k : ℕ} {u v : MinDegreeTightVertex δ k} :
    (minDegreeTightGraph δ k).Adj u v ↔
      u ≠ v ∧ u.1.val ≤ v.1.val + 1 ∧ v.1.val ≤ u.1.val + 1 := Iff.rfl

end Construction

/-! ### 2. Exact Order, Connectivity, Minimum Degree, and Diameter -/

section Invariants

/-- Periodic base layer size before adding the two endpoint adjustments at layers `1` and
`3 * k - 2`. -/
private def baseTightLayerSize (δ m : ℕ) : ℕ :=
  if m % 3 = 1 then δ - 1 else 1

private lemma baseTightLayerSize_le {δ k : ℕ} (hδ : 2 ≤ δ) (i : Fin (3 * k)) :
    baseTightLayerSize δ i.val ≤ minDegreeTightLayerSize δ k i := by
  rw [minDegreeTightLayerSize_def]
  dsimp [baseTightLayerSize]
  split_ifs <;> omega

private lemma sum_three_consecutive_baseTightLayerSize {δ : ℕ} (hδ : 2 ≤ δ) (m : ℕ) :
    baseTightLayerSize δ m + baseTightLayerSize δ (m + 1) + baseTightLayerSize δ (m + 2) =
      δ + 1 := by
  dsimp [baseTightLayerSize]
  split_ifs <;> omega

private lemma sum_range_three_mul_baseTightLayerSize {δ : ℕ} (hδ : 2 ≤ δ) (k : ℕ) :
    ∑ m ∈ Finset.range (3 * k), baseTightLayerSize δ m = k * (δ + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 3 * (k + 1) = 3 * k + 1 + 1 + 1 := by omega
    rw [hmul, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Nat.succ_mul k (δ + 1)]
    have hconsec := sum_three_consecutive_baseTightLayerSize hδ (3 * k)
    omega

/-- For `2 ≤ δ`, every layer of `MinDegreeTightVertex δ k` has positive cardinality. -/
theorem minDegreeTightLayerSize_pos {δ k : ℕ} (hδ : 2 ≤ δ) (i : Fin (3 * k)) :
    0 < minDegreeTightLayerSize δ k i := by
  rw [minDegreeTightLayerSize_def]
  split_ifs <;> omega

/-- For `2 ≤ δ` and `2 ≤ k`, the vertex type `MinDegreeTightVertex δ k` has exact cardinality
`k * (δ + 1) + 2`. -/
theorem card_minDegreeTightVertex {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    Fintype.card (MinDegreeTightVertex δ k) = k * (δ + 1) + 2 := by
  let i₁ : Fin (3 * k) := ⟨1, by omega⟩
  let i₂ : Fin (3 * k) := ⟨3 * k - 2, by omega⟩
  have hdecomp : ∀ i : Fin (3 * k),
      minDegreeTightLayerSize δ k i =
        baseTightLayerSize δ i.val + (if i = i₁ then 1 else 0) + (if i = i₂ then 1 else 0) := by
    intro i
    rw [minDegreeTightLayerSize_def]
    dsimp [baseTightLayerSize, i₁, i₂]
    simp only [Fin.ext_iff]
    split_ifs <;> omega
  simp only [Fintype.card_sigma, Fintype.card_fin, hdecomp, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (baseTightLayerSize δ) (3 * k),
    sum_range_three_mul_baseTightLayerSize hδ k]

/-- Canonical vertex in layer `i` of `MinDegreeTightVertex δ k` when `2 ≤ δ`. -/
private def tightSpineVertex {δ k : ℕ} (hδ : 2 ≤ δ) (i : Fin (3 * k)) :
    MinDegreeTightVertex δ k :=
  ⟨i, ⟨0, minDegreeTightLayerSize_pos hδ i⟩⟩

private lemma layer_le_add_walk_length {δ k : ℕ} {u v : MinDegreeTightVertex δ k}
    (w : (minDegreeTightGraph δ k).Walk u v) :
    v.1.val ≤ u.1.val + w.length := by
  induction w with
  | nil => omega
  | @cons a b c hadj w' ih =>
    rw [Walk.length_cons]
    have hab : b.1.val ≤ a.1.val + 1 := hadj.2.2
    omega

private lemma exists_walk_of_layer_add {δ k : ℕ} (hδ : 2 ≤ δ) :
    ∀ (d : ℕ) {u v : MinDegreeTightVertex δ k},
      v.1.val = u.1.val + (d + 1) →
      ∃ w : (minDegreeTightGraph δ k).Walk u v, w.length = d + 1
  | 0, u, v, huv => by
    have hadj : (minDegreeTightGraph δ k).Adj u v :=
      ⟨fun hEq ↦ by rw [hEq] at huv; omega, by omega, by omega⟩
    exact ⟨hadj.toWalk, rfl⟩
  | d + 1, u, v, huv => by
    have hlt : u.1.val + 1 < 3 * k := by have := v.1.isLt; omega
    let mid : MinDegreeTightVertex δ k := tightSpineVertex hδ ⟨u.1.val + 1, hlt⟩
    have hadj : (minDegreeTightGraph δ k).Adj u mid :=
      ⟨fun hEq ↦ by
          have := congrArg (fun x ↦ x.1.val) hEq
          dsimp [mid, tightSpineVertex] at this; omega,
        by dsimp [mid, tightSpineVertex]; omega,
        by dsimp [mid, tightSpineVertex]; omega⟩
    obtain ⟨w', hw'⟩ := exists_walk_of_layer_add hδ d (u := mid) (v := v)
      (by dsimp [mid, tightSpineVertex]; omega)
    exact ⟨Walk.cons hadj w', by simp [hw']⟩

private lemma exists_walk_length_le {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k)
    (u v : MinDegreeTightVertex δ k) :
    ∃ w : (minDegreeTightGraph δ k).Walk u v, w.length ≤ 3 * k - 1 := by
  rcases eq_or_ne u v with rfl | hne
  · exact ⟨Walk.nil, by simp⟩
  · rcases lt_trichotomy u.1.val v.1.val with hlt | heq | hgt
    · obtain ⟨w, hw⟩ := exists_walk_of_layer_add hδ (v.1.val - u.1.val - 1) (u := u) (v := v)
        (by omega)
      exact ⟨w, by have := v.1.isLt; omega⟩
    · have hadj : (minDegreeTightGraph δ k).Adj u v := ⟨hne, by omega, by omega⟩
      exact ⟨hadj.toWalk, by change 1 ≤ 3 * k - 1; omega⟩
    · obtain ⟨w, hw⟩ := exists_walk_of_layer_add hδ (u.1.val - v.1.val - 1) (u := v) (v := u)
        (by omega)
      exact ⟨w.reverse, by rw [Walk.length_reverse]; have := u.1.isLt; omega⟩

/-- For `2 ≤ δ` and `2 ≤ k`, `SimpleGraph.minDegreeTightGraph δ k` is connected. -/
theorem connected_minDegreeTightGraph {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    (minDegreeTightGraph δ k).Connected := by
  refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨tightSpineVertex hδ ⟨0, by omega⟩⟩⟩
  obtain ⟨w, _⟩ := exists_walk_length_le hδ hk u v
  exact ⟨w⟩

/-- Consecutive-layer window `{j : Fin (3 * k) | i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1}`. -/
private def tightLayerWindow (k : ℕ) (i : Fin (3 * k)) : Finset (Fin (3 * k)) :=
  Finset.univ.filter fun j : Fin (3 * k) ↦ i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1

private lemma degree_add_one_eq_sum_tightLayerWindow {δ k : ℕ} (u : MinDegreeTightVertex δ k) :
    (minDegreeTightGraph δ k).degree u + 1 =
      ∑ j ∈ tightLayerWindow k u.1, minDegreeTightLayerSize δ k j := by
  have hcard : (insert u ((minDegreeTightGraph δ k).neighborFinset u)).card =
      (minDegreeTightGraph δ k).degree u + 1 := by
    rw [Finset.card_insert_of_notMem ((minDegreeTightGraph δ k).notMem_neighborFinset_self u),
      card_neighborFinset_eq_degree]
  have hEq : insert u ((minDegreeTightGraph δ k).neighborFinset u) =
      (tightLayerWindow k u.1).sigma
        (fun j ↦ (Finset.univ : Finset (Fin (minDegreeTightLayerSize δ k j)))) := by
    ext v
    simp only [Finset.mem_insert, mem_neighborFinset, minDegreeTightGraph_adj, Finset.mem_sigma,
      tightLayerWindow, Finset.mem_filter, Finset.mem_univ, and_true]
    by_cases hvu : v = u
    · subst hvu; simp
    · simp [hvu, Ne.symm hvu]
  rw [← hcard, hEq, Finset.card_sigma]
  simp

/-- For `2 ≤ δ` and `2 ≤ k`, `SimpleGraph.minDegreeTightGraph δ k` has exact minimum degree `δ`. -/
theorem minDegree_minDegreeTightGraph {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    (minDegreeTightGraph δ k).minDegree = δ := by
  let j₀ : Fin (3 * k) := ⟨0, by omega⟩
  let j₁ : Fin (3 * k) := ⟨1, by omega⟩
  let u₀ : MinDegreeTightVertex δ k := tightSpineVertex hδ j₀
  have : Nonempty (MinDegreeTightVertex δ k) := ⟨u₀⟩
  have hwin₀ : tightLayerWindow k j₀ = {j₀, j₁} := by
    ext j
    simp only [tightLayerWindow, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, j₀, j₁]
    omega
  have hj01 : j₀ ≠ j₁ := by
    intro h; have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
  have hs0 : minDegreeTightLayerSize δ k j₀ = 1 := by
    rw [minDegreeTightLayerSize_def, show j₀.val = 0 from rfl,
      ite_eq_right (by omega), ite_eq_right (by decide)]
  have hs1 : minDegreeTightLayerSize δ k j₁ = δ := by
    rw [minDegreeTightLayerSize_def, show j₁.val = 1 from rfl]
    simp
  have hdeg₀ : (minDegreeTightGraph δ k).degree u₀ = δ := by
    have hsum := degree_add_one_eq_sum_tightLayerWindow u₀
    change (minDegreeTightGraph δ k).degree u₀ + 1 =
      ∑ j ∈ tightLayerWindow k j₀, minDegreeTightLayerSize δ k j at hsum
    rw [hwin₀, Finset.sum_pair hj01, hs0, hs1] at hsum
    omega
  refine le_antisymm (((minDegreeTightGraph δ k).minDegree_le_degree u₀).trans_eq hdeg₀) ?_
  refine (minDegreeTightGraph δ k).le_minDegree_of_forall_le_degree δ fun u ↦ ?_
  have hsum := degree_add_one_eq_sum_tightLayerWindow u
  by_cases hi0 : u.1.val = 0
  · have hu1 : u.1 = j₀ := Fin.ext hi0
    rw [hu1, hwin₀, Finset.sum_pair hj01, hs0, hs1] at hsum
    omega
  · by_cases hilast : u.1.val = 3 * k - 1
    · let b₀ : Fin (3 * k) := ⟨3 * k - 2, by omega⟩
      let b₁ : Fin (3 * k) := ⟨3 * k - 1, by omega⟩
      have hsub : ({b₀, b₁} : Finset (Fin (3 * k))) ⊆ tightLayerWindow k u.1 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [tightLayerWindow, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl <;> dsimp [b₀, b₁] <;> omega
      have hle := Finset.sum_le_sum_of_subset hsub (f := minDegreeTightLayerSize δ k)
      rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp [b₀, b₁] at this; omega),
        ← hsum] at hle
      dsimp [minDegreeTightLayerSize, b₀, b₁] at hle
      split_ifs at hle <;> omega
    · have hlt : u.1.val + 1 < 3 * k := by have := u.1.isLt; omega
      let c₀ : Fin (3 * k) := ⟨u.1.val - 1, by omega⟩
      let c₁ : Fin (3 * k) := u.1
      let c₂ : Fin (3 * k) := ⟨u.1.val + 1, hlt⟩
      have hc012 : c₀ ∉ ({c₁, c₂} : Finset (Fin (3 * k))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, c₀, c₁, c₂]
        omega
      have hc12 : c₁ ≠ c₂ := by
        intro h; have := congrArg Fin.val h; dsimp [c₁, c₂] at this; omega
      have hsub : ({c₀, c₁, c₂} : Finset (Fin (3 * k))) ⊆ tightLayerWindow k u.1 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        simp only [tightLayerWindow, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hj with rfl | rfl | rfl <;> dsimp [c₀, c₁, c₂] <;> omega
      have hle := Finset.sum_le_sum_of_subset hsub (f := minDegreeTightLayerSize δ k)
      rw [Finset.sum_insert hc012, Finset.sum_pair hc12, ← hsum] at hle
      have hb0 := baseTightLayerSize_le hδ c₀
      have hb1 := baseTightLayerSize_le hδ c₁
      have hb2 := baseTightLayerSize_le hδ c₂
      have hconsec :
          baseTightLayerSize δ c₀.val + baseTightLayerSize δ c₁.val +
            baseTightLayerSize δ c₂.val = δ + 1 := by
        have h1 : c₁.val = c₀.val + 1 := by dsimp [c₀, c₁]; omega
        have h2 : c₂.val = c₀.val + 2 := by dsimp [c₀, c₂]; omega
        rw [h1, h2]
        exact sum_three_consecutive_baseTightLayerSize hδ c₀.val
      omega

/-- For `2 ≤ δ` and `2 ≤ k`, `SimpleGraph.minDegreeTightGraph δ k` has extended diameter
`3 * k - 1`. -/
theorem ediam_minDegreeTightGraph {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    (minDegreeTightGraph δ k).ediam = ((3 * k - 1 : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun u v ↦ ?_
    obtain ⟨w, hw⟩ := exists_walk_length_le hδ hk u v
    exact (edist_le w).trans (Nat.cast_le.mpr hw)
  · let u₀ := tightSpineVertex hδ (⟨0, by omega⟩ : Fin (3 * k))
    let u₁ := tightSpineVertex hδ (⟨3 * k - 1, by omega⟩ : Fin (3 * k))
    have hdist : ((3 * k - 1 : ℕ) : ℕ∞) ≤ (minDegreeTightGraph δ k).edist u₀ u₁ := by
      refine le_iInf fun w ↦ Nat.cast_le.mpr ?_
      have hlen := layer_le_add_walk_length w
      change 3 * k - 1 ≤ 0 + w.length at hlen
      omega
    exact hdist.trans edist_le_ediam

/-- For `2 ≤ δ` and `2 ≤ k`, `SimpleGraph.minDegreeTightGraph δ k` has exact diameter
`3 * k - 1`. -/
theorem diam_minDegreeTightGraph {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    (minDegreeTightGraph δ k).diam = 3 * k - 1 := by
  rw [diam, ediam_minDegreeTightGraph hδ hk, ENat.toNat_natCast]

end Invariants

/-! ### 3. Fractional Diameter Identity and Infinite Tight Families -/

section TightLowerBounds

/-- Exact real-valued fractional diameter identity on `SimpleGraph.minDegreeTightGraph δ k` for
`2 ≤ δ` and `2 ≤ k`:
`diam = 3 * (|V| - 2) / (minDegree + 1) - 1`. -/
theorem cast_diam_minDegreeTightGraph {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    ((minDegreeTightGraph δ k).diam : ℝ) =
      3 * ((Fintype.card (MinDegreeTightVertex δ k) : ℝ) - 2) /
        (((minDegreeTightGraph δ k).minDegree : ℝ) + 1) - 1 := by
  rw [diam_minDegreeTightGraph hδ hk, card_minDegreeTightVertex hδ hk,
    minDegree_minDegreeTightGraph hδ hk, Nat.cast_sub (by omega : 1 ≤ 3 * k)]
  push_cast
  have hpos : (0 : ℝ) < (δ : ℝ) + 1 := by positivity
  field_simp [hpos.ne']
  ring

/-- On `SimpleGraph.minDegreeTightGraph δ k` (`2 ≤ δ`, `2 ≤ k`), the connected two-step domination
number satisfies `3 * (|V| - 2) / (minDegree + 1) - 4 ≤ (connectedStepDominationNumber 2).toNat`. -/
theorem three_mul_card_sub_two_div_minDegree_sub_four_le_connectedStepDominationNumber_two
    {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    3 * ((Fintype.card (MinDegreeTightVertex δ k) : ℝ) - 2) /
        (((minDegreeTightGraph δ k).minDegree : ℝ) + 1) - 4 ≤
      (((minDegreeTightGraph δ k).connectedStepDominationNumber 2).toNat : ℝ) := by
  have hconn := connected_minDegreeTightGraph hδ hk
  have hdiam : ((minDegreeTightGraph δ k).diam : ℝ) ≤
      (((minDegreeTightGraph δ k).connectedStepDominationNumber 2).toNat : ℝ) + 3 := by
    exact_mod_cast hconn.diam_le_toNat_connectedStepDominationNumber_two_add_three
  rw [cast_diam_minDegreeTightGraph hδ hk] at hdiam
  linarith

/-- On `SimpleGraph.minDegreeTightGraph δ k` (`2 ≤ δ`, `2 ≤ k`), the rainbow connection number
satisfies `3 * (|V| - 2) / (minDegree + 1) - 1 ≤ rainbowConnectionNumber.toNat`. -/
theorem three_mul_card_sub_two_div_minDegree_sub_one_le_rainbowConnectionNumber
    {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    3 * ((Fintype.card (MinDegreeTightVertex δ k) : ℝ) - 2) /
        (((minDegreeTightGraph δ k).minDegree : ℝ) + 1) - 1 ≤
      ((minDegreeTightGraph δ k).rainbowConnectionNumber.toNat : ℝ) := by
  have hdiam : ((minDegreeTightGraph δ k).diam : ℝ) ≤
      ((minDegreeTightGraph δ k).rainbowConnectionNumber.toNat : ℝ) := by
    exact_mod_cast (connected_minDegreeTightGraph hδ hk).diam_le_toNat_rainbowConnectionNumber
  rwa [cast_diam_minDegreeTightGraph hδ hk] at hdiam

private lemma exists_fin_minDegreeTightGraph {δ k : ℕ} (hδ : 2 ≤ δ) (hk : 2 ≤ k) :
    ∃ (G : SimpleGraph (Fin (k * (δ + 1) + 2))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.minDegree = δ ∧
      3 * (((k * (δ + 1) + 2 : ℕ) : ℝ) - 2) / ((G.minDegree : ℝ) + 1) - 4 ≤
        ((G.connectedStepDominationNumber 2).toNat : ℝ) ∧
      3 * (((k * (δ + 1) + 2 : ℕ) : ℝ) - 2) / ((G.minDegree : ℝ) + 1) - 1 ≤
        (G.rainbowConnectionNumber.toNat : ℝ) := by
  classical
  let e : Fin (k * (δ + 1) + 2) ≃ MinDegreeTightVertex δ k :=
    (Fintype.equivFinOfCardEq (card_minDegreeTightVertex hδ hk)).symm
  let G : SimpleGraph (Fin (k * (δ + 1) + 2)) := (minDegreeTightGraph δ k).comap e
  let hAdj : DecidableRel G.Adj :=
    fun a b ↦ inferInstanceAs (Decidable ((minDegreeTightGraph δ k).Adj (e a) (e b)))
  let φ : G ≃g minDegreeTightGraph δ k := Iso.comap e (minDegreeTightGraph δ k)
  refine ⟨G, hAdj, φ.connected_iff.mpr (connected_minDegreeTightGraph hδ hk),
    φ.minDegree_eq.trans (minDegree_minDegreeTightGraph hδ hk), ?_, ?_⟩
  · rw [φ.minDegree_eq, φ.connectedStepDominationNumber_eq 2, ← card_minDegreeTightVertex hδ hk]
    exact three_mul_card_sub_two_div_minDegree_sub_four_le_connectedStepDominationNumber_two hδ hk
  · rw [φ.minDegree_eq, φ.rainbowConnectionNumber_eq, ← card_minDegreeTightVertex hδ hk]
    exact three_mul_card_sub_two_div_minDegree_sub_one_le_rainbowConnectionNumber hδ hk

private lemma injective_tight_order (δ : ℕ) :
    Function.Injective (fun m : ℕ ↦ (m + 2) * (δ + 1) + 2) := by
  intro a b hab
  dsimp only at hab
  have hmul : (a + 2) * (δ + 1) = (b + 2) * (δ + 1) := by omega
  have hcancel := Nat.mul_right_cancel (Nat.succ_pos δ) hmul
  omega

/-- For every `2 ≤ δ`, infinitely many orders `n` admit a connected simple graph `G` on `Fin n`
with `G.minDegree = δ` and
`3 * (n - 2) / (G.minDegree + 1) - 4 ≤ (G.connectedStepDominationNumber 2).toNat`. -/
theorem infinite_orders_connectedStepDominationNumber_two_ge {δ : ℕ} (hδ : 2 ≤ δ) :
    Set.Infinite {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.minDegree = δ ∧
      3 * ((n : ℝ) - 2) / ((G.minDegree : ℝ) + 1) - 4 ≤
        ((G.connectedStepDominationNumber 2).toNat : ℝ)} := by
  refine Set.infinite_of_injective_forall_mem (injective_tight_order δ) fun m ↦ ?_
  obtain ⟨G, hAdj, hconn, hmin, hdom, _⟩ :=
    exists_fin_minDegreeTightGraph hδ (by omega : 2 ≤ m + 2)
  exact ⟨G, hAdj, hconn, hmin, hdom⟩

/-- For every `2 ≤ δ` and every threshold `N : ℕ`, there exists an order `n ≥ N` and a connected
simple graph `G` on `Fin n` with `G.minDegree = δ` and
`3 * (n - 2) / (G.minDegree + 1) - 4 ≤ (G.connectedStepDominationNumber 2).toNat`. -/
theorem exists_card_ge_connectedStepDominationNumber_two_ge {δ : ℕ} (hδ : 2 ≤ δ) (N : ℕ) :
    ∃ n ≥ N, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.minDegree = δ ∧
      3 * ((n : ℝ) - 2) / ((G.minDegree : ℝ) + 1) - 4 ≤
        ((G.connectedStepDominationNumber 2).toNat : ℝ) := by
  obtain ⟨n, hmem, hlt⟩ := (infinite_orders_connectedStepDominationNumber_two_ge hδ).exists_gt N
  exact ⟨n, hlt.le, hmem⟩

/-- For every `2 ≤ δ`, infinitely many orders `n` admit a connected simple graph `G` on `Fin n`
with `G.minDegree = δ` and
`3 * (n - 2) / (G.minDegree + 1) - 1 ≤ G.rainbowConnectionNumber.toNat`. -/
theorem infinite_orders_rainbowConnectionNumber_ge {δ : ℕ} (hδ : 2 ≤ δ) :
    Set.Infinite {n : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.minDegree = δ ∧
      3 * ((n : ℝ) - 2) / ((G.minDegree : ℝ) + 1) - 1 ≤
        (G.rainbowConnectionNumber.toNat : ℝ)} := by
  refine Set.infinite_of_injective_forall_mem (injective_tight_order δ) fun m ↦ ?_
  obtain ⟨G, hAdj, hconn, hmin, _, hrc⟩ :=
    exists_fin_minDegreeTightGraph hδ (by omega : 2 ≤ m + 2)
  exact ⟨G, hAdj, hconn, hmin, hrc⟩

/-- For every `2 ≤ δ` and every threshold `N : ℕ`, there exists an order `n ≥ N` and a connected
simple graph `G` on `Fin n` with `G.minDegree = δ` and
`3 * (n - 2) / (G.minDegree + 1) - 1 ≤ G.rainbowConnectionNumber.toNat`. -/
theorem exists_card_ge_rainbowConnectionNumber_ge {δ : ℕ} (hδ : 2 ≤ δ) (N : ℕ) :
    ∃ n ≥ N, ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.minDegree = δ ∧
      3 * ((n : ℝ) - 2) / ((G.minDegree : ℝ) + 1) - 1 ≤
        (G.rainbowConnectionNumber.toNat : ℝ) := by
  obtain ⟨n, hmem, hlt⟩ := (infinite_orders_rainbowConnectionNumber_ge hδ).exists_gt N
  exact ⟨n, hlt.le, hmem⟩

end TightLowerBounds

end Papers.arxiv_1010_2296
