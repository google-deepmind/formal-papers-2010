module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Ocan Sankur, Warren Schudy,
   "Online Correlation Clustering", arXiv:1001.0920, https://arxiv.org/abs/1001.0920. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_0920.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Online Correlation Clustering: Algorithm `Greedy` and `MaxAgree` Bounds

Formalization of Section 2.1 (`algorithm:greedy`, `thm:greedy_max_bound`) of
Claire Mathieu, Ocan Sankur, and Warren Schudy, *"Online Correlation Clustering"*
(`arXiv:1001.0920`, STACS 2010).

## Main definitions

- `IsGreedyCluster` and `IsGreedyClustering`: inductive merge-tree characterization of any
  clustering produced by Algorithm `Greedy` (`algorithm:greedy`), independent of tie-breaking.
- `greedyAlg`: concrete deterministic online implementation of Algorithm `Greedy`.
- `crossPosEdges`: `|Γ⁺(C ∩ W₁, ..., C ∩ W_K)|` for a cluster `C` and clustering `W`.
- `greedyTightGraph`: the `2 * m`-vertex instance witnessing tightness of `Greedy` for `MaxAgree`.
- `twoCliqueBridgeGraph`: the `2 * m`-vertex two-clique bridge instance for `thm:greedy_bound`.

## Main results

- `profit_greedy_ge_half_edges` and `thm_greedy_max_bound_lower` (`thm:greedy_max_bound` part 1):
  `Greedy` satisfies at least half of all edges, hence `profit(Greedy) ≥ (1 / 2) * optProfit`.
- `thm_greedy_max_bound_tight` (`thm:greedy_max_bound` part 2): instances with
  `profit(Greedy) ≤ (1 / 2 + ε) * optProfit` for every `ε > 0`.
- `lemma_greedy_inequality` (`lemma:greedy_inequality`):
  `|C| ≤ max_i |C ∩ W_i| + 2 * |Γ⁺(C ∩ W₁, ..., C ∩ W_K)|` for every `Greedy` cluster `C`.
- `thm_greedy_min` (`thm:greedy_min`): `Greedy` is `(2 * n + 1)`-competitive for `MinDisAgree`.
- `thm_greedy_bound_det`, `thm_greedy_bound_competitive`, `thm_greedy_bound_omega_n`
  (`thm:greedy_bound`): `n - 1 - optCost` and `Ω(n)` competitive ratio lower bounds for
  `MinDisAgree`.
-/

public section

namespace Papers.arxiv_1001_0920

/-- A subset `C ⊆ Fin n` is a *greedy cluster* on `G` if it can be formed from singletons by
repeatedly merging disjoint clusters with strictly positive merge `gain`. -/
public inductive IsGreedyCluster {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Fin n) → Prop
  | singleton (v : Fin n) : IsGreedyCluster G {v}
  | merge {A B : Finset (Fin n)} (hA : IsGreedyCluster G A) (hB : IsGreedyCluster G B)
      (hdisj : Disjoint A B) (hgain : 0 < gain G A B) : IsGreedyCluster G (A ∪ B)

/-- A clustering `C` is a *greedy clustering* on `G` if every cluster is a greedy cluster and no
pair of distinct clusters has strictly positive merge gain (the postcondition of Algorithm 1). -/
public def IsGreedyClustering {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) : Prop :=
  (∀ A ∈ C.parts, IsGreedyCluster G A) ∧
  (∀ A ∈ C.parts, ∀ B ∈ C.parts, A ≠ B → gain G A B ≤ 0)

/-- Characterization of `IsGreedyClustering`. -/
public theorem isGreedyClustering_iff {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) :
    IsGreedyClustering G C ↔
      (∀ A ∈ C.parts, IsGreedyCluster G A) ∧
      (∀ A ∈ C.parts, ∀ B ∈ C.parts, A ≠ B → gain G A B ≤ 0) :=
  Iff.rfl

/-- Lifting a greedy cluster from `prefixGraph G n` to `G : SimpleGraph (Fin (n + 1))`. -/
public theorem IsGreedyCluster.map_castSucc {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {A : Finset (Fin n)} (hA : IsGreedyCluster (prefixGraph G n (Nat.le_succ n)) A) :
    IsGreedyCluster G (A.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
  induction hA with
  | singleton v =>
    simpa using IsGreedyCluster.singleton (G := G) v.castSucc
  | @merge A B hA hB hdisj hgain ihA ihB =>
    rw [Finset.map_union]
    refine IsGreedyCluster.merge ihA ihB ((Finset.disjoint_map _).2 hdisj) ?_
    have hpos : posEdgesBetween G (A.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩)
        (B.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) =
        posEdgesBetween (prefixGraph G n (Nat.le_succ n)) A B := by
      classical
      rw [posEdgesBetween_eq_card_filter, posEdgesBetween_eq_card_filter]
      refine (Finset.card_bij (fun p _ ↦ (p.1.castSucc, p.2.castSucc)) ?_ ?_ ?_).symm
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
          Function.Embedding.coeFn_mk] at hp ⊢
        exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, hp.2⟩
      · intro p₁ _ p₂ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.castSucc_injective n h.1) (Fin.castSucc_injective n h.2)
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
          Function.Embedding.coeFn_mk] at hp
        rcases hp.1.1 with ⟨u, hu, huEq⟩
        rcases hp.1.2 with ⟨v, hv, hvEq⟩
        refine ⟨(u, v), ?_, Prod.ext huEq hvEq⟩
        simp only [Finset.mem_filter, Finset.mem_product, prefixGraph_adj]
        have hG : G.Adj u.castSucc v.castSucc := huEq.symm ▸ hvEq.symm ▸ hp.2
        exact ⟨⟨hu, hv⟩, hG⟩
    rw [gain_eq_two_mul_pos_sub G ((Finset.disjoint_map _).2 hdisj)]
    rw [gain_eq_two_mul_pos_sub _ hdisj] at hgain
    rw [hpos, Finset.card_map, Finset.card_map]
    exact hgain

/-- Extending a clustering of `Fin n` to `Fin (n + 1)` by putting `Fin.last n` into its own
singleton cluster. -/
public noncomputable def extendSingleton {n : ℕ} (C : Clustering n) : Clustering (n + 1) :=
  clusteringOfLabel (fun v : Fin (n + 1) ↦
    if h : v.val < n then Sum.inl (C.part ⟨v.val, h⟩) else Sum.inr ())

/-- Two old vertices `u.castSucc, v.castSucc` share a cluster in `extendSingleton C` iff `u, v`
shared a cluster in `C`. -/
public theorem part_extendSingleton_castSucc_eq_iff {n : ℕ} (C : Clustering n) (u v : Fin n) :
    (extendSingleton C).part u.castSucc = (extendSingleton C).part v.castSucc ↔
      C.part u = C.part v := by
  rw [extendSingleton, part_clusteringOfLabel_eq_iff]
  simp [u.isLt, v.isLt]

/-- The parts of `extendSingleton C` are the embedded parts of `C` together with `{Fin.last n}`. -/
public theorem mem_parts_extendSingleton {n : ℕ} (C : Clustering n)
    (S : Finset (Fin (n + 1))) :
    S ∈ (extendSingleton C).parts ↔
      S = {Fin.last n} ∨
      ∃ A ∈ C.parts, S = A.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
  rw [extendSingleton, mem_parts_clusteringOfLabel]
  constructor
  · rintro ⟨w, rfl⟩
    by_cases hw : w.val < n
    · right
      let u : Fin n := ⟨w.val, hw⟩
      refine ⟨C.part u, C.part_mem.2 (Finset.mem_univ u), ?_⟩
      ext x
      rw [mem_part_clusteringOfLabel]
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hx
        by_cases hxlt : x.val < n
        · simp only [hxlt, hw, ↓reduceDIte, Sum.inl.injEq] at hx
          refine ⟨⟨x.val, hxlt⟩, ?_, Fin.ext rfl⟩
          exact (C.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)).2 hx
        · simp [hxlt, hw] at hx
      · rintro ⟨y, hy, rfl⟩
        simp only [Fin.val_castSucc, y.isLt, hw, ↓reduceDIte, Sum.inl.injEq]
        exact (C.mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ u)).1 hy
    · left
      ext x
      rw [mem_part_clusteringOfLabel, Finset.mem_singleton]
      have hwlast : w = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
      by_cases hxlt : x.val < n
      · simp only [hxlt, hw, ↓reduceDIte, reduceCtorEq, false_iff]
        intro hEq
        have := congrArg Fin.val hEq
        simp [Fin.val_last] at this
        omega
      · simp only [hxlt, hw, ↓reduceDIte, true_iff]
        exact Fin.ext (by simp [Fin.val_last]; omega)
  · rintro (rfl | ⟨A, hA, rfl⟩)
    · refine ⟨Fin.last n, ?_⟩
      ext x
      rw [mem_part_clusteringOfLabel, Finset.mem_singleton]
      by_cases hxlt : x.val < n
      · simp only [hxlt, Fin.val_last, lt_self_iff_false, ↓reduceDIte, reduceCtorEq, iff_false]
        intro hEq
        have := congrArg Fin.val hEq
        simp [Fin.val_last] at this
        omega
      · simp only [hxlt, Fin.val_last, lt_self_iff_false, ↓reduceDIte, iff_true]
        exact Fin.ext (by simp [Fin.val_last]; omega)
    · obtain ⟨u, hu⟩ := C.nonempty_of_mem_parts hA
      refine ⟨u.castSucc, ?_⟩
      ext x
      rw [mem_part_clusteringOfLabel]
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simp only [Fin.val_castSucc, y.isLt, u.isLt, ↓reduceDIte, Sum.inl.injEq]
        rw [C.part_eq_of_mem hA hy, C.part_eq_of_mem hA hu]
      · intro hx
        by_cases hxlt : x.val < n
        · simp only [hxlt, Fin.val_castSucc, u.isLt, ↓reduceDIte, Sum.inl.injEq] at hx
          refine ⟨⟨x.val, hxlt⟩, ?_, Fin.ext rfl⟩
          have huA : C.part ⟨u.val, u.isLt⟩ = A := C.part_eq_of_mem hA hu
          rw [huA] at hx
          exact (C.part_eq_iff_mem hA).1 hx
        · simp [hxlt, u.isLt] at hx

/-- The parts of `mergeParts C A B` for distinct `A, B ∈ C.parts` are `A ∪ B` together with the
remaining parts of `C`. -/
public theorem parts_mergeParts {n : ℕ} (C : Clustering n) {A B : Finset (Fin n)}
    (hA : A ∈ C.parts) (hB : B ∈ C.parts) (hAB : A ≠ B) :
    (mergeParts C A B).parts = insert (A ∪ B) ((C.parts.erase A).erase B) := by
  ext S
  rw [mergeParts_eq, mem_parts_clusteringOfLabel, Finset.mem_insert, Finset.mem_erase,
    Finset.mem_erase]
  constructor
  · rintro ⟨u, rfl⟩
    by_cases huA : u ∈ A
    · left
      ext v
      rw [mem_part_clusteringOfLabel, Finset.mem_union]
      have h1 : C.part u = A := C.part_eq_of_mem hA huA
      simp only [h1, hAB, ↓reduceIte]
      by_cases hvB : C.part v = B
      · simp [hvB, (C.part_eq_iff_mem hB).1 hvB]
      · simp [hvB, C.part_eq_iff_mem hA, (C.part_eq_iff_mem hB).not.1 hvB]
    · by_cases huB : u ∈ B
      · left
        ext v
        rw [mem_part_clusteringOfLabel, Finset.mem_union]
        have h1 : C.part u = B := C.part_eq_of_mem hB huB
        simp only [h1, ↓reduceIte]
        by_cases hvB : C.part v = B
        · simp [hvB, (C.part_eq_iff_mem hB).1 hvB]
        · simp [hvB, C.part_eq_iff_mem hA, (C.part_eq_iff_mem hB).not.1 hvB]
      · right
        have h1neA : C.part u ≠ A := (C.part_eq_iff_mem hA).not.2 huA
        have h1neB : C.part u ≠ B := (C.part_eq_iff_mem hB).not.2 huB
        have hpart : (clusteringOfLabel (fun v ↦ if C.part v = B then A else C.part v)).part u =
            C.part u := by
          ext v
          rw [mem_part_clusteringOfLabel]
          simp only [h1neB, ↓reduceIte]
          by_cases hvB : C.part v = B
          · simp only [hvB, ↓reduceIte]
            constructor
            · intro h; exact (h1neA h.symm).elim
            · intro hv
              have heq := (C.mem_part_iff_part_eq_part (Finset.mem_univ v)
                (Finset.mem_univ u)).1 hv
              exact (h1neB (heq.symm.trans hvB)).elim
          · simp only [hvB, ↓reduceIte]
            exact (C.mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u)).symm
        rw [hpart]
        exact ⟨h1neB, h1neA, C.part_mem.2 (Finset.mem_univ u)⟩
  · rintro (rfl | ⟨hSB, hSA, hS⟩)
    · obtain ⟨u, hu⟩ := C.nonempty_of_mem_parts hA
      refine ⟨u, ?_⟩
      ext v
      rw [mem_part_clusteringOfLabel, Finset.mem_union]
      have h1 : C.part u = A := C.part_eq_of_mem hA hu
      simp only [h1, hAB, ↓reduceIte]
      by_cases hvB : C.part v = B
      · simp [hvB, (C.part_eq_iff_mem hB).1 hvB]
      · simp [hvB, C.part_eq_iff_mem hA, (C.part_eq_iff_mem hB).not.1 hvB]
    · obtain ⟨u, hu⟩ := C.nonempty_of_mem_parts hS
      have h1 : C.part u = S := C.part_eq_of_mem hS hu
      refine ⟨u, ?_⟩
      ext v
      rw [mem_part_clusteringOfLabel]
      simp only [h1, hSB, ↓reduceIte]
      by_cases hvB : C.part v = B
      · simp only [hvB, ↓reduceIte]
        constructor
        · intro hv; exact (hSB ((C.part_eq_of_mem hS hv).symm.trans hvB)).elim
        · intro h; exact (hSA h.symm).elim
      · simp only [hvB, ↓reduceIte]
        exact (C.part_eq_iff_mem hS).symm

/-- Merging two distinct parts of `C` strictly decreases `C.parts.card`. -/
public theorem card_parts_mergeParts_lt {n : ℕ} (C : Clustering n) {A B : Finset (Fin n)}
    (hA : A ∈ C.parts) (hB : B ∈ C.parts) (hAB : A ≠ B) :
    (mergeParts C A B).parts.card < C.parts.card := by
  rw [parts_mergeParts C hA hB hAB]
  have h1 : ((C.parts.erase A).erase B).card + 1 = (C.parts.erase A).card := by
    refine Finset.card_erase_add_one ?_
    exact Finset.mem_erase.2 ⟨hAB.symm, hB⟩
  have h2 : (C.parts.erase A).card + 1 = C.parts.card := Finset.card_erase_add_one hA
  have h3 : (insert (A ∪ B) ((C.parts.erase A).erase B)).card ≤
      ((C.parts.erase A).erase B).card + 1 := Finset.card_insert_le _ _
  omega

/-- Deterministic `while` loop of Algorithm `Greedy`: repeatedly merges a pair of distinct clusters
with strictly positive gain until none remains. -/
public noncomputable def greedyMergeLoop {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) :
    Clustering n :=
  @dite _ (∃ p : Finset (Fin n) × Finset (Fin n),
      p.1 ∈ C.parts ∧ p.2 ∈ C.parts ∧ p.1 ≠ p.2 ∧ 0 < gain G p.1 p.2)
    (Classical.propDecidable _)
    (fun h ↦
      let p := Classical.choose h
      greedyMergeLoop G (mergeParts C p.1 p.2))
    (fun _ ↦ C)
termination_by C.parts.card
decreasing_by
  have hp := Classical.choose_spec h
  exact card_parts_mergeParts_lt C hp.1 hp.2.1 hp.2.2.1

/-- `greedyMergeLoop` never splits any cluster of `C`. -/
public theorem greedyMergeLoop_no_split {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    (u v : Fin n) (h : C.part u = C.part v) :
    (greedyMergeLoop G C).part u = (greedyMergeLoop G C).part v := by
  unfold greedyMergeLoop
  split_ifs with hpos
  · let p := Classical.choose hpos
    have hp := Classical.choose_spec hpos
    refine greedyMergeLoop_no_split G (mergeParts C p.1 p.2) u v ?_
    exact (part_mergeParts_eq_iff C hp.1 hp.2.1 u v).2 (Or.inl h)
  · exact h
termination_by C.parts.card
decreasing_by exact card_parts_mergeParts_lt C hp.1 hp.2.1 hp.2.2.1

/-- `greedyMergeLoop` preserves `IsGreedyCluster` on all parts and establishes non-positive
pairwise gain upon termination. -/
public theorem greedyMergeLoop_isGreedy {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    (hC : ∀ A ∈ C.parts, IsGreedyCluster G A) :
    IsGreedyClustering G (greedyMergeLoop G C) := by
  unfold greedyMergeLoop
  split_ifs with hpos
  · let p := Classical.choose hpos
    have hp := Classical.choose_spec hpos
    refine greedyMergeLoop_isGreedy G (mergeParts C p.1 p.2) ?_
    intro S hS
    rw [parts_mergeParts C hp.1 hp.2.1 hp.2.2.1, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_erase] at hS
    rcases hS with rfl | ⟨_, _, hSC⟩
    · exact IsGreedyCluster.merge (hC p.1 hp.1) (hC p.2 hp.2.1)
        (C.disjoint hp.1 hp.2.1 hp.2.2.1) hp.2.2.2
    · exact hC S hSC
  · refine ⟨hC, fun A hA B hB hAB ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    exact hpos ⟨(A, B), hA, hB, hAB, hgt⟩
termination_by C.parts.card
decreasing_by exact card_parts_mergeParts_lt C hp.1 hp.2.1 hp.2.2.1

/-- If no pair of distinct clusters of `C` has positive gain, `greedyMergeLoop` returns `C`. -/
public theorem greedyMergeLoop_eq_self {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    (h : ∀ A ∈ C.parts, ∀ B ∈ C.parts, A ≠ B → gain G A B ≤ 0) :
    greedyMergeLoop G C = C := by
  unfold greedyMergeLoop
  split_ifs with hpos
  · rcases hpos with ⟨⟨A, B⟩, hA, hB, hAB, hgt⟩
    exact (not_le_of_gt hgt (h A hA B hB hAB)).elim
  · rfl

/-- If `{A, B}` is the unique unordered pair of distinct clusters of `C` with positive gain,
one step of `greedyMergeLoop` merges `A` and `B`. -/
public theorem greedyMergeLoop_unique_step {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    {A B : Finset (Fin n)} (hA : A ∈ C.parts) (hB : B ∈ C.parts) (hAB : A ≠ B)
    (hgain : 0 < gain G A B)
    (huniq : ∀ X ∈ C.parts, ∀ Y ∈ C.parts, X ≠ Y → 0 < gain G X Y →
      (X = A ∧ Y = B) ∨ (X = B ∧ Y = A)) :
    greedyMergeLoop G C = greedyMergeLoop G (mergeParts C A B) := by
  have hpos : ∃ p : Finset (Fin n) × Finset (Fin n),
      p.1 ∈ C.parts ∧ p.2 ∈ C.parts ∧ p.1 ≠ p.2 ∧ 0 < gain G p.1 p.2 :=
    ⟨(A, B), hA, hB, hAB, hgain⟩
  conv_lhs => unfold greedyMergeLoop
  simp only [hpos, ↓reduceDIte]
  set p := Classical.choose hpos
  have hp := Classical.choose_spec hpos
  have hpair := huniq p.1 hp.1 p.2 hp.2.1 hp.2.2.1 hp.2.2.2
  have hmeq : mergeParts C p.1 p.2 = mergeParts C A B := by
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]
      refine Finpartition.ext ?_
      rw [parts_mergeParts C hB hA hAB.symm, parts_mergeParts C hA hB hAB, Finset.union_comm,
        Finset.erase_right_comm]
  rw [hmeq]

/-- Online execution of **Algorithm 1 (`algorithm:greedy`)** (`main.tex:142-155`). -/
public noncomputable def greedyRun : ∀ (n : ℕ), SimpleGraph (Fin n) → Clustering n
  | 0, _ => ⊥
  | n + 1, G =>
    greedyMergeLoop G (extendSingleton (greedyRun n (prefixGraph G n (Nat.le_succ n))))

/-- **Algorithm 1 (`algorithm:greedy`)** packaged as a `DetOnlineAlg`. -/
public noncomputable def greedyAlg : DetOnlineAlg where
  run := greedyRun
  no_split := by
    intro n G u v huv
    dsimp only [greedyRun]
    refine greedyMergeLoop_no_split G _ u.castSucc v.castSucc ?_
    exact (part_extendSingleton_castSucc_eq_iff _ u v).2 huv

/-- Every execution of `greedyAlg` satisfies `IsGreedyClustering`. -/
public theorem isGreedyClustering_greedyAlg (n : ℕ) (G : SimpleGraph (Fin n)) :
    IsGreedyClustering G (greedyAlg.run n G) := by
  induction n with
  | zero =>
    refine ⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩
    · simp [greedyAlg, greedyRun] at hA
    · simp [greedyAlg, greedyRun] at hA
  | succ m ih =>
    change IsGreedyClustering G
      (greedyMergeLoop G (extendSingleton (greedyAlg.run m (prefixGraph G m (Nat.le_succ m)))))
    refine greedyMergeLoop_isGreedy G _ ?_
    intro S hS
    rw [mem_parts_extendSingleton] at hS
    rcases hS with rfl | ⟨A, hA, rfl⟩
    · exact IsGreedyCluster.singleton (Fin.last m)
    · exact ((ih (prefixGraph G m (Nat.le_succ m))).1 A hA).map_castSucc

/-! ### Section 2.1: Competitiveness of `Greedy` for `MaxAgree` (`thm:greedy_max_bound`) -/

/-- Inside any greedy cluster `C`, the number of positive ordered internal pairs is at least the
number of negative ordered distinct internal pairs. -/
public theorem IsGreedyCluster.pos_ge_neg {n : ℕ} {G : SimpleGraph (Fin n)}
    {C : Finset (Fin n)} (hC : IsGreedyCluster G C) :
    negEdgesBetween G C C ≤ posEdgesBetween G C C := by
  induction hC with
  | singleton v =>
    classical
    rw [negEdgesBetween_eq_card_filter]
    have hempty : (({v} : Finset (Fin n)) ×ˢ {v}).filter (fun p ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2) =
        ∅ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      rintro ⟨rfl, rfl⟩ hne
      exact (hne rfl).elim
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  | @merge A B hA hB hdisj hgain ihA ihB =>
    classical
    have hsplit : ∀ (P : Fin n × Fin n → Prop) [DecidablePred P],
        (((A ∪ B) ×ˢ (A ∪ B)).filter P).card =
          ((A ×ˢ A).filter P).card + ((B ×ˢ B).filter P).card +
          ((A ×ˢ B).filter P).card + ((B ×ˢ A).filter P).card := by
      intro P _
      have hunion : (A ∪ B) ×ˢ (A ∪ B) = ((A ×ˢ A) ∪ (B ×ˢ B)) ∪ ((A ×ˢ B) ∪ (B ×ˢ A)) := by
        ext ⟨u, v⟩; simp [Finset.mem_union, Finset.mem_product]; tauto
      have hd1 : Disjoint (A ×ˢ A) (B ×ˢ B) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rw [Finset.mem_product] at h1 h2
        exact Finset.disjoint_left.1 hdisj h1.1 h2.1
      have hd2 : Disjoint (A ×ˢ B) (B ×ˢ A) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rw [Finset.mem_product] at h1 h2
        exact Finset.disjoint_left.1 hdisj h1.1 h2.1
      have hd3 : Disjoint ((A ×ˢ A) ∪ (B ×ˢ B)) ((A ×ˢ B) ∪ (B ×ˢ A)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_union, Finset.mem_product] at h1 h2
        rcases h1 with ⟨ha1, ha2⟩ | ⟨hb1, hb2⟩ <;> rcases h2 with ⟨hc1, hc2⟩ | ⟨hd1, hd2⟩
        · exact Finset.disjoint_left.1 hdisj ha2 hc2
        · exact Finset.disjoint_left.1 hdisj ha1 hd1
        · exact Finset.disjoint_left.1 hdisj hc1 hb1
        · exact Finset.disjoint_left.1 hdisj hd2 hb2
      have hdisj' : Disjoint ((A ×ˢ A).filter P ∪ (B ×ˢ B).filter P)
          ((A ×ˢ B).filter P ∪ (B ×ˢ A).filter P) := by
        rw [← Finset.filter_union, ← Finset.filter_union]
        exact hd3.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [hunion, Finset.filter_union, Finset.filter_union, Finset.filter_union,
        Finset.card_union_of_disjoint hdisj',
        Finset.card_union_of_disjoint (hd1.mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)),
        Finset.card_union_of_disjoint (hd2.mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))]
      omega
    rw [posEdgesBetween_eq_card_filter, negEdgesBetween_eq_card_filter, hsplit, hsplit]
    rw [← posEdgesBetween_eq_card_filter, ← posEdgesBetween_eq_card_filter,
      ← posEdgesBetween_eq_card_filter, ← posEdgesBetween_eq_card_filter,
      ← negEdgesBetween_eq_card_filter, ← negEdgesBetween_eq_card_filter,
      ← negEdgesBetween_eq_card_filter, ← negEdgesBetween_eq_card_filter,
      posEdgesBetween_comm G B A, negEdgesBetween_comm G B A]
    rw [gain_eq_pos_sub_neg] at hgain
    omega

/-- Any greedy clustering satisfies at least half of all edges (`2 * profit G C ≥ n.choose 2`),
i.e., `cost G C ≤ profit G C` (key observation of Section 2.3.1, `main.tex:208`). -/
public theorem cost_le_profit_of_isGreedy {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    (hC : IsGreedyClustering G C) :
    cost G C ≤ profit G C := by
  classical
  suffices h : 2 * cost G C ≤ 2 * profit G C by omega
  rw [two_mul_cost, two_mul_profit]
  let D := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p ↦ p.1 ≠ p.2 ∧ disagrees G C p.1 p.2)
  let P := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p ↦ p.1 ≠ p.2 ∧ agrees G C p.1 p.2)
  have hpartCard : ∀ (S : Finset (Fin n × Fin n)),
      S.card = ∑ q ∈ C.parts ×ˢ C.parts, (S ∩ (q.1 ×ˢ q.2)).card := by
    intro S
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_inter]
      constructor
      · intro hS
        exact ⟨(C.part u, C.part v),
          ⟨C.part_mem.2 (Finset.mem_univ u), C.part_mem.2 (Finset.mem_univ v)⟩,
          hS, C.mem_part_self.2 (Finset.mem_univ u), C.mem_part_self.2 (Finset.mem_univ v)⟩
      · rintro ⟨_, _, hS, _⟩; exact hS
    · intro q₁ hq₁ q₂ hq₂ hne
      change Disjoint (S ∩ (q₁.1 ×ˢ q₁.2)) (S ∩ (q₂.1 ×ˢ q₂.2))
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      simp only [Finset.mem_inter, Finset.mem_product] at h1 h2
      rw [Finset.mem_coe, Finset.mem_product] at hq₁ hq₂
      exact hne (Prod.ext (C.eq_of_mem_parts hq₁.1 hq₂.1 h1.2.1 h2.2.1)
        (C.eq_of_mem_parts hq₁.2 hq₂.2 h1.2.2 h2.2.2))
  have hmemD : ∀ p : Fin n × Fin n, p ∈ D ↔ p.1 ≠ p.2 ∧ disagrees G C p.1 p.2 :=
    fun p ↦ by simp [D]
  have hmemP : ∀ p : Fin n × Fin n, p ∈ P ↔ p.1 ≠ p.2 ∧ agrees G C p.1 p.2 :=
    fun p ↦ by simp [P]
  change D.card ≤ P.card
  rw [hpartCard D, hpartCard P]
  refine Finset.sum_le_sum fun ⟨A, B⟩ hAB ↦ ?_
  rw [Finset.mem_product] at hAB
  by_cases heq : A = B
  · subst heq
    have hD : (D ∩ (A ×ˢ A)).card = negEdgesBetween G A A := by
      rw [negEdgesBetween_eq_card_filter]
      congr 1; ext ⟨u, v⟩
      simp only [Finset.mem_inter, Finset.mem_filter, hmemD, Finset.mem_product, disagrees_iff]
      constructor
      · rintro ⟨⟨hne, hd⟩, hu, hv⟩
        have hCe : C.part u = C.part v := by
          rw [C.part_eq_of_mem hAB.1 hu, C.part_eq_of_mem hAB.1 hv]
        exact ⟨⟨hu, hv⟩, hne, fun hadj ↦ hd.1 hadj hCe⟩
      · rintro ⟨⟨hu, hv⟩, hne, hna⟩
        have hCe : C.part u = C.part v := by
          rw [C.part_eq_of_mem hAB.1 hu, C.part_eq_of_mem hAB.1 hv]
        exact ⟨⟨hne, by simp [hna, hCe]⟩, hu, hv⟩
    have hP : (P ∩ (A ×ˢ A)).card = posEdgesBetween G A A := by
      rw [posEdgesBetween_eq_card_filter]
      congr 1; ext ⟨u, v⟩
      simp only [Finset.mem_inter, Finset.mem_filter, hmemP, Finset.mem_product, agrees_iff]
      constructor
      · rintro ⟨⟨_, ha⟩, hu, hv⟩
        have hCe : C.part u = C.part v := by
          rw [C.part_eq_of_mem hAB.1 hu, C.part_eq_of_mem hAB.1 hv]
        exact ⟨⟨hu, hv⟩, ha.2 hCe⟩
      · rintro ⟨⟨hu, hv⟩, hadj⟩
        have hCe : C.part u = C.part v := by
          rw [C.part_eq_of_mem hAB.1 hu, C.part_eq_of_mem hAB.1 hv]
        exact ⟨⟨G.ne_of_adj hadj, by simp [hadj, hCe]⟩, hu, hv⟩
    rw [hD, hP]
    exact (hC.1 A hAB.1).pos_ge_neg
  · have hdisj : Disjoint A B := C.disjoint hAB.1 hAB.2 heq
    have hD : (D ∩ (A ×ˢ B)).card = posEdgesBetween G A B := by
      rw [posEdgesBetween_eq_card_filter]
      congr 1; ext ⟨u, v⟩
      simp only [Finset.mem_inter, Finset.mem_filter, hmemD, Finset.mem_product, disagrees_iff]
      constructor
      · rintro ⟨⟨_, hd⟩, hu, hv⟩
        have hCne : C.part u ≠ C.part v := by
          rw [C.part_eq_of_mem hAB.1 hu, C.part_eq_of_mem hAB.2 hv]; exact heq
        exact ⟨⟨hu, hv⟩, hd.2 hCne⟩
      · rintro ⟨⟨hu, hv⟩, hadj⟩
        have hne : u ≠ v := fun h ↦ Finset.disjoint_left.1 hdisj hu (h ▸ hv)
        have hCne : C.part u ≠ C.part v := by
          rw [C.part_eq_of_mem hAB.1 hu, C.part_eq_of_mem hAB.2 hv]; exact heq
        exact ⟨⟨hne, by simp [hadj, hCne]⟩, hu, hv⟩
    have hP : (P ∩ (A ×ˢ B)).card = negEdgesBetween G A B := by
      rw [negEdgesBetween_eq_card_filter]
      congr 1; ext ⟨u, v⟩
      simp only [Finset.mem_inter, Finset.mem_filter, hmemP, Finset.mem_product, agrees_iff]
      constructor
      · rintro ⟨⟨hne, ha⟩, hu, hv⟩
        have hCne : C.part u ≠ C.part v := by
          rw [C.part_eq_of_mem hAB.1 hu, C.part_eq_of_mem hAB.2 hv]; exact heq
        exact ⟨⟨hu, hv⟩, hne, fun hadj ↦ hCne (ha.1 hadj)⟩
      · rintro ⟨⟨hu, hv⟩, hne, hna⟩
        have hCne : C.part u ≠ C.part v := by
          rw [C.part_eq_of_mem hAB.1 hu, C.part_eq_of_mem hAB.2 hv]; exact heq
        exact ⟨⟨hne, by simp [hna, hCne]⟩, hu, hv⟩
    rw [hD, hP]
    have hg := hC.2 A hAB.1 B hAB.2 heq
    rw [gain_eq_pos_sub_neg] at hg
    omega

/-- Any greedy clustering satisfies at least half of all `n.choose 2` edges. -/
public theorem profit_greedy_ge_half_edges {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    (hC : IsGreedyClustering G C) :
    ((n.choose 2 : ℝ) / 2) ≤ (profit G C : ℝ) := by
  have h1 := cost_le_profit_of_isGreedy G C hC
  have h2 := cost_add_profit G C
  have h3 : (n.choose 2 : ℝ) ≤ 2 * (profit G C : ℝ) := by
    exact_mod_cast (by omega : n.choose 2 ≤ 2 * profit G C)
  linarith

/-- **Theorem `thm:greedy_max_bound` (part 1)** (`main.tex:157-160`):
For every instance `G`, `profit(Greedy) ≥ (1 / 2) * optProfit G`. -/
public theorem thm_greedy_max_bound_lower :
    IsDetCompetitiveMax greedyAlg (1 / 2) := by
  rw [isDetCompetitiveMax_iff]
  intro n G
  have h1 := profit_greedy_ge_half_edges G (greedyAlg.run n G) (isGreedyClustering_greedyAlg n G)
  have h2 : (optProfit G : ℝ) ≤ (n.choose 2 : ℝ) := by exact_mod_cast optProfit_le_choose_two G
  linarith

/-- The `2 * m`-vertex tightness graph for `Greedy` on `MaxAgree`: two positive cliques (even and
odd vertices) linked by a matching of `m` positive edges `(2i, 2i+1)`, arriving pair by pair. -/
public def greedyTightGraph (m : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj u v := u ≠ v ∧ (u.val % 2 = v.val % 2 ∨ u.val / 2 = v.val / 2)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun h1 ↦ Or.inl h1.symm)
    (fun h2 ↦ Or.inr h2.symm)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Exact trace of `greedyAlg` on every prefix `t ≤ 2 * m` of `greedyTightGraph m`:
every arrived pair `{2i, 2i+1}` forms a cluster of size 2, and a lone even vertex `{2k}` stays a
singleton until `2k + 1` arrives. -/
public theorem greedyAlg_run_greedyTightGraph_prefix (m t : ℕ) (ht : t ≤ 2 * m) :
    greedyAlg.run t (prefixGraph (greedyTightGraph m) t ht) =
      clusteringOfLabel (fun v : Fin t ↦ v.val / 2) := by
  induction t with
  | zero =>
    refine Finpartition.ext ?_
    ext S
    simp only [greedyAlg, greedyRun, Finpartition.parts_bot, Finset.univ_eq_empty,
      Finset.map_empty, Finset.notMem_empty, false_iff]
    intro hS
    obtain ⟨u, _⟩ := (clusteringOfLabel (fun v : Fin 0 ↦ v.val / 2)).nonempty_of_mem_parts hS
    exact Fin.elim0 u
  | succ t ih =>
    let G' := prefixGraph (greedyTightGraph m) (t + 1) ht
    have hprev := ih (Nat.le_of_succ_le ht)
    have hpre_eq : prefixGraph G' t (Nat.le_succ t) =
        prefixGraph (greedyTightGraph m) t (Nat.le_of_succ_le ht) :=
      prefixGraph_prefixGraph (greedyTightGraph m) (Nat.le_succ t) ht
    change greedyMergeLoop G'
        (extendSingleton (greedyAlg.run t (prefixGraph G' t (Nat.le_succ t)))) =
      clusteringOfLabel (fun v : Fin (t + 1) ↦ v.val / 2)
    rw [hpre_eq, hprev]
    -- Helper: compute gain between two distinct parts of clusteringOfLabel (· / 2) on G'.
    have hzero_gain : ∀ (A B : Finset (Fin (t + 1))),
        (∀ x ∈ A, ∀ y ∈ B, x.val / 2 ≠ y.val / 2) →
        (∃ a : ℕ, A = Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = a) ∧
          (A.card = 2 ∨ A.card = 1)) →
        (∃ b : ℕ, B = Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = b) ∧
          (B.card = 2 ∨ B.card = 1)) →
        (A.card = 2 ∨ B.card = 2) →
        gain G' A B = 0 := by
      intro A B hdiff ⟨a, hAeq, hAc⟩ ⟨b, hBeq, hBc⟩ htwo
      subst hAeq; subst hBeq
      classical
      have hdisj : Disjoint (Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = a))
          (Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = b)) := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        exact hdiff x hxA x hxB rfl
      rw [gain_eq_two_mul_pos_sub G' hdisj]
      -- In any size-2 fiber {2c, 2c+1}, one element is even and one is odd, so every vertex
      -- outside the fiber has exactly 1 positive edge and 1 negative edge to it!
      have hfiber_two : ∀ c : ℕ,
          (Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = c)).card = 2 →
          ∃ h0 : 2 * c < t + 1, ∃ h1 : 2 * c + 1 < t + 1,
            Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = c) =
              {⟨2 * c, h0⟩, ⟨2 * c + 1, h1⟩} := by
        intro c hcard
        have hne : (Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = c)).Nonempty :=
          Finset.card_pos.1 (by omega)
        obtain ⟨x, hx⟩ := hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hlt1 : 2 * c + 1 < t + 1 := by
          by_contra hge
          have hsub : Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = c) ⊆ {x} := by
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hy ⊢
            exact Fin.ext (by omega)
          have := Finset.card_le_card hsub
          simp at this
          omega
        refine ⟨by omega, hlt1, ?_⟩
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      have hpos_vs_two : ∀ (S : Finset (Fin (t + 1))) (c : ℕ)
          (h0 : 2 * c < t + 1) (h1 : 2 * c + 1 < t + 1),
          (∀ u ∈ S, u.val / 2 ≠ c) →
          posEdgesBetween G' S {⟨2 * c, h0⟩, ⟨2 * c + 1, h1⟩} = S.card := by
        intro S c h0 h1 hneS
        rw [posEdgesBetween_eq_card_filter]
        have hbij : ((S ×ˢ ({⟨2 * c, h0⟩, ⟨2 * c + 1, h1⟩} : Finset (Fin (t + 1)))).filter
            (fun p ↦ G'.Adj p.1 p.2)).card = S.card := by
          refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_product] at hp
            exact hp.1.1
          · intro p₁ hp₁ p₂ hp₂ h1eq
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
              Finset.mem_singleton] at hp₁ hp₂
            refine Prod.ext h1eq ?_
            have hne1 := hneS p₁.1 hp₁.1.1
            have hadj1 := hp₁.2
            have hadj2 := hp₂.2
            rw [← h1eq] at hadj2
            simp only [G', prefixGraph_adj, greedyTightGraph, Fin.val_castLE] at hadj1 hadj2
            rcases hp₁.1.2 with h1' | h1' <;> rcases hp₂.1.2 with h2' | h2'
            · rw [h1', h2']
            · rw [h1'] at hadj1; rw [h2'] at hadj2
              simp at hadj1 hadj2; omega
            · rw [h1'] at hadj1; rw [h2'] at hadj2
              simp at hadj1 hadj2; omega
            · rw [h1', h2']
          · intro u hu
            have hneU := hneS u hu
            by_cases heven : u.val % 2 = 0
            · refine ⟨(u, ⟨2 * c, h0⟩), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
                Finset.mem_singleton, G', prefixGraph_adj, greedyTightGraph, Fin.val_castLE]
              refine ⟨⟨hu, Or.inl trivial⟩, ?_, Or.inl (by omega)⟩
              intro heq
              have := congrArg Fin.val heq
              simp at this
              omega
            · refine ⟨(u, ⟨2 * c + 1, h1⟩), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
                Finset.mem_singleton, G', prefixGraph_adj, greedyTightGraph, Fin.val_castLE]
              refine ⟨⟨hu, Or.inr trivial⟩, ?_, Or.inl (by omega)⟩
              intro heq
              have := congrArg Fin.val heq
              simp at this
              omega
        exact hbij
      rcases htwo with hA2 | hB2
      · obtain ⟨h0, h1, hAeq⟩ := hfiber_two a hA2
        rw [posEdgesBetween_comm, hAeq, hpos_vs_two _ a h0 h1]
        · rw [← hAeq, hA2]; omega
        · intro u hu
          have h := (hdiff ⟨2 * a, h0⟩ (by simp [hAeq]) u hu).symm
          simpa using h
      · obtain ⟨h0, h1, hBeq⟩ := hfiber_two b hB2
        rw [hBeq, hpos_vs_two _ b h0 h1]
        · rw [← hBeq, hB2]; omega
        · intro u hu
          have h := hdiff u hu ⟨2 * b, h0⟩ (by simp [hBeq])
          simpa using h
    -- Helper: every fiber of (· / 2) on Fin (t + 1) has size 1 or 2, and size 2 if 2*c+1 < t+1.
    have hfiber_card : ∀ c : ℕ, (∃ v : Fin (t + 1), v.val / 2 = c) →
        (Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = c)).card = 2 ∨
        (Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = c)).card = 1 := by
      intro c ⟨v, hv⟩
      by_cases h1 : 2 * c + 1 < t + 1
      · left
        have heq : Finset.univ.filter (fun x : Fin (t + 1) ↦ x.val / 2 = c) =
            {⟨2 * c, by omega⟩, ⟨2 * c + 1, h1⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [heq, Finset.card_pair]
        intro h; simp [Fin.ext_iff] at h
      · right
        have heq : Finset.univ.filter (fun x : Fin (t + 1) ↦ x.val / 2 = c) =
            {⟨2 * c, by omega⟩} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          omega
        rw [heq, Finset.card_singleton]
    -- Split by parity of t:
    by_cases heven : t % 2 = 0
    · -- t = 2k: Fin.last t has (· / 2) = k, distinct from all earlier vertices!
      have hext_eq : extendSingleton (clusteringOfLabel (fun v : Fin t ↦ v.val / 2)) =
          clusteringOfLabel (fun v : Fin (t + 1) ↦ v.val / 2) := by
        refine Finpartition.ext ?_
        ext S
        rw [mem_parts_extendSingleton, mem_parts_clusteringOfLabel]
        constructor
        · rintro (rfl | ⟨A, hA, rfl⟩)
          · refine ⟨Fin.last t, ?_⟩
            rw [part_clusteringOfLabel]
            ext x
            simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.ext_iff, Fin.val_last]
            omega
          · rw [mem_parts_clusteringOfLabel] at hA
            rcases hA with ⟨u, rfl⟩
            refine ⟨u.castSucc, ?_⟩
            rw [part_clusteringOfLabel, part_clusteringOfLabel]
            ext x
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, Fin.val_castSucc]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · intro hx
              have hxlt : x.val < t := by omega
              exact ⟨⟨x.val, hxlt⟩, hx, Fin.ext rfl⟩
        · rintro ⟨u, rfl⟩
          rw [part_clusteringOfLabel]
          by_cases hult : u.val < t
          · right
            refine ⟨(clusteringOfLabel (fun v : Fin t ↦ v.val / 2)).part ⟨u.val, hult⟩,
              (clusteringOfLabel _).part_mem.2 (Finset.mem_univ _), ?_⟩
            rw [part_clusteringOfLabel]
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            constructor
            · intro hx
              have hxlt : x.val < t := by omega
              exact ⟨⟨x.val, hxlt⟩, hx, Fin.ext rfl⟩
            · rintro ⟨y, hy, rfl⟩; exact hy
          · left
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, Fin.val_last]
            omega
      rw [hext_eq]
      refine greedyMergeLoop_eq_self G' _ fun A hA B hB hAB ↦ ?_
      rw [mem_parts_clusteringOfLabel] at hA hB
      rcases hA with ⟨u, rfl⟩; rcases hB with ⟨v, rfl⟩
      have hne : u.val / 2 ≠ v.val / 2 := fun h ↦
        hAB ((part_clusteringOfLabel_eq_iff (fun x : Fin (t + 1) ↦ x.val / 2) u v).2 h)
      have hAeq : (clusteringOfLabel (fun x : Fin (t + 1) ↦ x.val / 2)).part u =
          Finset.univ.filter (fun x : Fin (t + 1) ↦ x.val / 2 = u.val / 2) :=
        part_clusteringOfLabel _ u
      have hBeq : (clusteringOfLabel (fun x : Fin (t + 1) ↦ x.val / 2)).part v =
          Finset.univ.filter (fun x : Fin (t + 1) ↦ x.val / 2 = v.val / 2) :=
        part_clusteringOfLabel _ v
      have htwo : (Finset.univ.filter (fun x : Fin (t + 1) ↦ x.val / 2 = u.val / 2)).card = 2 ∨
          (Finset.univ.filter (fun x : Fin (t + 1) ↦ x.val / 2 = v.val / 2)).card = 2 := by
        -- At least one of u.val/2, v.val/2 is < t/2, hence its fiber has size 2!
        have hlt_one : 2 * (u.val / 2) + 1 < t + 1 ∨ 2 * (v.val / 2) + 1 < t + 1 := by omega
        rcases hlt_one with h1 | h2
        · left
          have hf : Finset.univ.filter (fun x : Fin (t + 1) ↦ x.val / 2 = u.val / 2) =
              {⟨2 * (u.val / 2), by omega⟩, ⟨2 * (u.val / 2) + 1, h1⟩} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]; omega
          rw [hf, Finset.card_pair]; intro h; simp [Fin.ext_iff] at h
        · right
          have hf : Finset.univ.filter (fun x : Fin (t + 1) ↦ x.val / 2 = v.val / 2) =
              {⟨2 * (v.val / 2), by omega⟩, ⟨2 * (v.val / 2) + 1, h2⟩} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]; omega
          rw [hf, Finset.card_pair]; intro h; simp [Fin.ext_iff] at h
      have h0 := hzero_gain _ _
        (fun x hx y hy ↦ by
          rw [hAeq] at hx; rw [hBeq] at hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          omega)
        ⟨u.val / 2, hAeq, hAeq ▸ hfiber_card (u.val / 2) ⟨u, rfl⟩⟩
        ⟨v.val / 2, hBeq, hBeq ▸ hfiber_card (v.val / 2) ⟨v, rfl⟩⟩
        (by rw [hAeq, hBeq]; exact htwo)
      omega
    · -- t = 2k + 1: the unique positive-gain pair is {t-1} and {t}!
      let C₀ := extendSingleton (clusteringOfLabel (fun v : Fin t ↦ v.val / 2))
      have htpos : 0 < t := by omega
      let aLast : Fin (t + 1) := ⟨t - 1, by omega⟩
      let bLast : Fin (t + 1) := Fin.last t
      have haLast_mem : ({aLast} : Finset (Fin (t + 1))) ∈ C₀.parts := by
        rw [mem_parts_extendSingleton]
        right
        refine ⟨(clusteringOfLabel (fun v : Fin t ↦ v.val / 2)).part ⟨t - 1, by omega⟩,
          (clusteringOfLabel _).part_mem.2 (Finset.mem_univ _), ?_⟩
        rw [part_clusteringOfLabel]
        ext x
        simp only [Finset.mem_singleton, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coeFn_mk, Fin.ext_iff, aLast]
        constructor
        · intro hx; exact ⟨⟨t - 1, by omega⟩, rfl, hx.symm⟩
        · rintro ⟨y, hy, hyx⟩
          have hyval : y.val = x.val := hyx
          omega
      have hbLast_mem : ({bLast} : Finset (Fin (t + 1))) ∈ C₀.parts := by
        rw [mem_parts_extendSingleton]; exact Or.inl rfl
      have hab_ne : ({aLast} : Finset (Fin (t + 1))) ≠ {bLast} := by
        intro h
        have hmem : aLast ∈ ({bLast} : Finset (Fin (t + 1))) := h ▸ Finset.mem_singleton_self aLast
        simp only [Finset.mem_singleton, Fin.ext_iff, aLast, bLast, Fin.val_last] at hmem
        omega
      have hab_gain : 0 < gain G' {aLast} {bLast} := by
        have hdisj : Disjoint ({aLast} : Finset (Fin (t + 1))) {bLast} := by
          rw [Finset.disjoint_singleton]
          intro h; exact hab_ne (congrArg _ h)
        rw [gain_eq_two_mul_pos_sub G' hdisj, Finset.card_singleton, Finset.card_singleton]
        have hpos1 : posEdgesBetween G' {aLast} {bLast} = 1 := by
          classical
          rw [posEdgesBetween_eq_card_filter]
          have hfilt : (({aLast} : Finset (Fin (t + 1))) ×ˢ {bLast}).filter
              (fun p ↦ G'.Adj p.1 p.2) = {(aLast, bLast)} := by
            ext ⟨x, y⟩
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton, Prod.mk.injEq,
              G', prefixGraph_adj, greedyTightGraph, Fin.val_castLE, aLast, bLast]
            constructor
            · rintro ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, rfl⟩
            · rintro ⟨rfl, rfl⟩
              refine ⟨⟨rfl, rfl⟩, fun h ↦ ?_, Or.inr (by simp [Fin.val_last]; omega)⟩
              have := congrArg Fin.val h; simp [Fin.val_last] at this; omega
          rw [hfilt, Finset.card_singleton]
        omega
      -- Every other part of C₀ is a size-2 fiber {2c, 2c+1} with c < t / 2!
      have hother_two : ∀ X ∈ C₀.parts, X ≠ {aLast} → X ≠ {bLast} →
          ∃ c < t / 2, X = Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = c) ∧
            X.card = 2 := by
        intro X hX hXa hXb
        rw [mem_parts_extendSingleton] at hX
        rcases hX with rfl | ⟨A, hA, rfl⟩
        · exact (hXb rfl).elim
        · rw [mem_parts_clusteringOfLabel] at hA
          rcases hA with ⟨u, rfl⟩
          have hult : u.val / 2 < t / 2 := by
            by_contra hge
            have hAeq : (clusteringOfLabel (fun v : Fin t ↦ v.val / 2)).part u =
                {⟨t - 1, by omega⟩} := by
              rw [part_clusteringOfLabel]
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.ext_iff]
              omega
            apply hXa
            rw [hAeq]
            ext x
            simp [aLast, Fin.ext_iff]
          refine ⟨u.val / 2, hult, ?_, ?_⟩
          · rw [part_clusteringOfLabel]
            ext x
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · intro hx
              have hxlt : x.val < t := by omega
              exact ⟨⟨x.val, hxlt⟩, hx, Fin.ext rfl⟩
          · have hcard : (Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = u.val / 2)).card =
                2 := by
              have h1 : 2 * (u.val / 2) + 1 < t + 1 := by omega
              have hf : Finset.univ.filter (fun x : Fin (t + 1) ↦ x.val / 2 = u.val / 2) =
                  {⟨2 * (u.val / 2), by omega⟩, ⟨2 * (u.val / 2) + 1, h1⟩} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff]; omega
              rw [hf, Finset.card_pair]; intro h; simp [Fin.ext_iff] at h
            have hset_eq : ((clusteringOfLabel (fun v : Fin t ↦ v.val / 2)).part u).map
                ⟨Fin.castSucc, Fin.castSucc_injective t⟩ =
                Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = u.val / 2) := by
              rw [part_clusteringOfLabel]
              ext x
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.Embedding.coeFn_mk]
              constructor
              · rintro ⟨y, hy, rfl⟩; exact hy
              · intro hx
                have hxlt : x.val < t := by omega
                exact ⟨⟨x.val, hxlt⟩, hx, Fin.ext rfl⟩
            rw [hset_eq, hcard]
      -- Any part X of C₀ distinct from {aLast}, {bLast} has gain 0 with EVERY other part of C₀!
      have huniq : ∀ X ∈ C₀.parts, ∀ Y ∈ C₀.parts, X ≠ Y → 0 < gain G' X Y →
          (X = {aLast} ∧ Y = {bLast}) ∨ (X = {bLast} ∧ Y = {aLast}) := by
        intro X hX Y hY hXY hpos
        by_cases h1 : (X = {aLast} ∧ Y = {bLast}) ∨ (X = {bLast} ∧ Y = {aLast})
        · exact h1
        · exfalso
          have hgain0 : gain G' X Y = 0 := by
            have hX_or : (X = {aLast} ∨ X = {bLast}) ∨ (X ≠ {aLast} ∧ X ≠ {bLast}) := by tauto
            have hY_or : (Y = {aLast} ∨ Y = {bLast}) ∨ (Y ≠ {aLast} ∧ Y ≠ {bLast}) := by tauto
            have hfiber_vs_any : ∀ (S : Finset (Fin (t + 1))) (c : ℕ), c < t / 2 →
                (∀ u ∈ S, u.val / 2 ≠ c) →
                gain G' S (Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = c)) = 0 := by
              intro S c hclt hneS
              classical
              have hdisj : Disjoint S
                  (Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = c)) := by
                rw [Finset.disjoint_left]
                intro x hxS hxF
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxF
                exact hneS x hxS hxF
              have h0 : 2 * c < t + 1 := by omega
              have h1' : 2 * c + 1 < t + 1 := by omega
              have hf : Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = c) =
                  {⟨2 * c, h0⟩, ⟨2 * c + 1, h1'⟩} := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Finset.mem_singleton, Fin.ext_iff]; omega
              rw [gain_eq_two_mul_pos_sub G' hdisj, hf,
                Finset.card_pair (by intro h; simp [Fin.ext_iff] at h)]
              have hposS : posEdgesBetween G' S {⟨2 * c, h0⟩, ⟨2 * c + 1, h1'⟩} = S.card := by
                rw [posEdgesBetween_eq_card_filter]
                refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
                · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp; exact hp.1.1
                · intro p₁ hp₁ p₂ hp₂ heq1
                  simp only [Finset.mem_filter, Finset.mem_product,
                    Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
                  refine Prod.ext heq1 ?_
                  have hne1 := hneS p₁.1 hp₁.1.1
                  have hadj1 := hp₁.2; have hadj2 := hp₂.2; rw [← heq1] at hadj2
                  simp only [G', prefixGraph_adj, greedyTightGraph, Fin.val_castLE] at hadj1 hadj2
                  rcases hp₁.1.2 with h1'' | h1'' <;> rcases hp₂.1.2 with h2'' | h2''
                  · rw [h1'', h2'']
                  · rw [h1''] at hadj1; rw [h2''] at hadj2; simp at hadj1 hadj2; omega
                  · rw [h1''] at hadj1; rw [h2''] at hadj2; simp at hadj1 hadj2; omega
                  · rw [h1'', h2'']
                · intro u hu
                  have hneU := hneS u hu
                  by_cases hev : u.val % 2 = 0
                  · refine ⟨(u, ⟨2 * c, h0⟩), ?_, rfl⟩
                    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
                      Finset.mem_singleton, G', prefixGraph_adj, greedyTightGraph, Fin.val_castLE]
                    refine ⟨⟨hu, Or.inl trivial⟩, ?_, Or.inl (by omega)⟩
                    intro heq; have := congrArg Fin.val heq; simp at this; omega
                  · refine ⟨(u, ⟨2 * c + 1, h1'⟩), ?_, rfl⟩
                    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
                      Finset.mem_singleton, G', prefixGraph_adj, greedyTightGraph, Fin.val_castLE]
                    refine ⟨⟨hu, Or.inr trivial⟩, ?_, Or.inl (by omega)⟩
                    intro heq; have := congrArg Fin.val heq; simp at this; omega
              rw [hposS]; omega
            rcases hY_or with (rfl | rfl) | ⟨hYa, hYb⟩
            · rcases hX_or with (rfl | rfl) | ⟨hXa, hXb⟩
              · exact (hXY rfl).elim
              · exact (h1 (Or.inr ⟨rfl, rfl⟩)).elim
              · obtain ⟨c, hclt, hXeq, _⟩ := hother_two X hX hXa hXb
                rw [gain_comm, hXeq]
                exact hfiber_vs_any {aLast} c hclt (fun u hu ↦ by
                  rw [Finset.mem_singleton] at hu; subst hu; simp [aLast]; omega)
            · rcases hX_or with (rfl | rfl) | ⟨hXa, hXb⟩
              · exact (h1 (Or.inl ⟨rfl, rfl⟩)).elim
              · exact (hXY rfl).elim
              · obtain ⟨c, hclt, hXeq, _⟩ := hother_two X hX hXa hXb
                rw [gain_comm, hXeq]
                exact hfiber_vs_any {bLast} c hclt (fun u hu ↦ by
                  rw [Finset.mem_singleton] at hu; subst hu; simp [bLast, Fin.val_last]; omega)
            · obtain ⟨c, hclt, hYeq, _⟩ := hother_two Y hY hYa hYb
              rw [hYeq]
              refine hfiber_vs_any X c hclt fun u hu huc ↦ ?_
              have hdisj : Disjoint X Y := C₀.disjoint hX hY hXY
              have huY : u ∈ Y := by rw [hYeq]; simp [huc]
              exact Finset.disjoint_left.1 hdisj hu huY
          omega
      change greedyMergeLoop G' C₀ = clusteringOfLabel (fun v : Fin (t + 1) ↦ v.val / 2)
      rw [greedyMergeLoop_unique_step G' C₀ haLast_mem hbLast_mem hab_ne hab_gain huniq]
      -- Now mergeParts C₀ {aLast} {bLast} equals clusteringOfLabel (· / 2)!
      have hmerge_eq : mergeParts C₀ {aLast} {bLast} =
          clusteringOfLabel (fun v : Fin (t + 1) ↦ v.val / 2) := by
        refine Finpartition.ext ?_
        ext S
        rw [parts_mergeParts C₀ haLast_mem hbLast_mem hab_ne, Finset.mem_insert, Finset.mem_erase,
          Finset.mem_erase, mem_parts_clusteringOfLabel]
        constructor
        · rintro (rfl | ⟨hSb, hSa, hSC⟩)
          · refine ⟨bLast, ?_⟩
            rw [part_clusteringOfLabel]
            ext x
            simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
              true_and, Fin.ext_iff, aLast, bLast, Fin.val_last]
            omega
          · obtain ⟨c, hclt, hSeq, _⟩ := hother_two S hSC hSa hSb
            refine ⟨⟨2 * c, by omega⟩, ?_⟩
            rw [part_clusteringOfLabel, hSeq]
            congr 1; ext x; simp
        · rintro ⟨u, rfl⟩
          rw [part_clusteringOfLabel]
          by_cases hult : u.val / 2 < t / 2
          · right
            have hmem : Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = u.val / 2) ∈
                C₀.parts := by
              rw [mem_parts_extendSingleton]
              right
              refine ⟨(clusteringOfLabel (fun v : Fin t ↦ v.val / 2)).part
                ⟨2 * (u.val / 2), by omega⟩,
                (clusteringOfLabel _).part_mem.2 (Finset.mem_univ _), ?_⟩
              rw [part_clusteringOfLabel]
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Function.Embedding.coeFn_mk]
              constructor
              · intro hx
                have hxlt : x.val < t := by omega
                exact ⟨⟨x.val, hxlt⟩, by change x.val / 2 = (2 * (u.val / 2)) / 2; omega,
                  Fin.ext rfl⟩
              · rintro ⟨y, hy, rfl⟩
                change y.val / 2 = (2 * (u.val / 2)) / 2 at hy
                change y.val / 2 = u.val / 2; omega
            have hne_b : Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = u.val / 2) ≠
                {bLast} := by
              intro h
              have h2 : (⟨2 * (u.val / 2), by omega⟩ : Fin (t + 1)) ∈ ({bLast} : Finset _) := by
                rw [← h]; simp
              simp only [Finset.mem_singleton, Fin.ext_iff, bLast, Fin.val_last] at h2
              omega
            have hne_a : Finset.univ.filter (fun v : Fin (t + 1) ↦ v.val / 2 = u.val / 2) ≠
                {aLast} := by
              intro h
              have h2 : (⟨2 * (u.val / 2), by omega⟩ : Fin (t + 1)) ∈ ({aLast} : Finset _) := by
                rw [← h]; simp
              simp only [Finset.mem_singleton, Fin.ext_iff, aLast] at h2
              omega
            exact ⟨hne_b, hne_a, hmem⟩
          · left
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton, Fin.ext_iff, aLast, bLast, Fin.val_last]
            omega
      rw [hmerge_eq]
      refine greedyMergeLoop_eq_self G' _ fun A hA B hB hAB ↦ ?_
      rw [mem_parts_clusteringOfLabel] at hA hB
      rcases hA with ⟨u, rfl⟩; rcases hB with ⟨v, rfl⟩
      have hne : u.val / 2 ≠ v.val / 2 := fun h ↦
        hAB ((part_clusteringOfLabel_eq_iff (fun x : Fin (t + 1) ↦ x.val / 2) u v).2 h)
      have hAeq : (clusteringOfLabel (fun x : Fin (t + 1) ↦ x.val / 2)).part u =
          Finset.univ.filter (fun x : Fin (t + 1) ↦ x.val / 2 = u.val / 2) :=
        part_clusteringOfLabel _ u
      have hBeq : (clusteringOfLabel (fun x : Fin (t + 1) ↦ x.val / 2)).part v =
          Finset.univ.filter (fun x : Fin (t + 1) ↦ x.val / 2 = v.val / 2) :=
        part_clusteringOfLabel _ v
      have hA2 : (Finset.univ.filter (fun x : Fin (t + 1) ↦ x.val / 2 = u.val / 2)).card = 2 := by
        have h1 : 2 * (u.val / 2) + 1 < t + 1 := by omega
        have hf : Finset.univ.filter (fun x : Fin (t + 1) ↦ x.val / 2 = u.val / 2) =
            {⟨2 * (u.val / 2), by omega⟩, ⟨2 * (u.val / 2) + 1, h1⟩} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hf, Finset.card_pair]; intro h; simp [Fin.ext_iff] at h
      have h0 := hzero_gain _ _
        (fun x hx y hy ↦ by
          rw [hAeq] at hx; rw [hBeq] at hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          omega)
        ⟨u.val / 2, hAeq, Or.inl (hAeq ▸ hA2)⟩
        ⟨v.val / 2, hBeq, hBeq ▸ hfiber_card (v.val / 2) ⟨v, rfl⟩⟩
        (by rw [hAeq]; exact Or.inl hA2)
      omega

/-- Exact profit of `greedyAlg` on `greedyTightGraph m` is `m * m`, while
`optProfit ≥ 2 * m * m - 2 * m`. -/
public theorem profit_greedyTightGraph (m : ℕ) :
    profit (greedyTightGraph m) (greedyAlg.run (2 * m) (greedyTightGraph m)) = m * m ∧
    2 * m * m - 2 * m ≤ optProfit (greedyTightGraph m) := by
  classical
  have hrun : greedyAlg.run (2 * m) (greedyTightGraph m) =
      clusteringOfLabel (fun v : Fin (2 * m) ↦ v.val / 2) := by
    have h := greedyAlg_run_greedyTightGraph_prefix m (2 * m) (le_refl _)
    rwa [prefixGraph_self] at h
  constructor
  · rw [hrun]
    -- Compute 2 * profit directly: internal agreeing pairs (2m) + cross agreeing pairs (2m(m-1)).
    suffices h2 : 2 * profit (greedyTightGraph m)
        (clusteringOfLabel (fun v : Fin (2 * m) ↦ v.val / 2)) = 2 * (m * m) by omega
    rw [two_mul_profit]
    let S := (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
      (fun p ↦ p.1 ≠ p.2 ∧ agrees (greedyTightGraph m)
        (clusteringOfLabel (fun v : Fin (2 * m) ↦ v.val / 2)) p.1 p.2)
    have hS : S = (Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
        (fun p ↦ p.1.val % 2 ≠ p.2.val % 2) := by
      ext ⟨u, v⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, agrees_iff,
        part_clusteringOfLabel_eq_iff, greedyTightGraph]
      constructor
      · rintro ⟨hne, hiff⟩
        intro hmod
        have hdiv : u.val / 2 = v.val / 2 := hiff.1 ⟨hne, Or.inl hmod⟩
        exact hne (Fin.ext (by omega))
      · intro hmod
        have hne : u ≠ v := fun h ↦ hmod (congrArg (fun x : Fin (2 * m) ↦ x.val % 2) h)
        refine ⟨hne, ?_⟩
        constructor
        · rintro ⟨_, h1 | h2⟩
          · exact (hmod h1).elim
          · exact h2
        · intro hdiv
          exact ⟨hne, Or.inr hdiv⟩
    change S.card = 2 * (m * m)
    rw [hS]
    -- Count pairs (u, v) in Fin (2*m) × Fin (2*m) with different parity: 2 * m * m!
    have hsplit : ((Finset.univ : Finset (Fin (2 * m) × Fin (2 * m))).filter
        (fun p ↦ p.1.val % 2 ≠ p.2.val % 2)) =
        (Finset.univ.filter (fun u : Fin (2 * m) ↦ u.val % 2 = 0) ×ˢ
         Finset.univ.filter (fun v : Fin (2 * m) ↦ v.val % 2 = 1)) ∪
        (Finset.univ.filter (fun u : Fin (2 * m) ↦ u.val % 2 = 1) ×ˢ
         Finset.univ.filter (fun v : Fin (2 * m) ↦ v.val % 2 = 0)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_product]
      omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun u : Fin (2 * m) ↦ u.val % 2 = 0) ×ˢ
         Finset.univ.filter (fun v : Fin (2 * m) ↦ v.val % 2 = 1))
        (Finset.univ.filter (fun u : Fin (2 * m) ↦ u.val % 2 = 1) ×ˢ
         Finset.univ.filter (fun v : Fin (2 * m) ↦ v.val % 2 = 0)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hcard0 : (Finset.univ.filter (fun u : Fin (2 * m) ↦ u.val % 2 = 0)).card = m := by
      have h := Finset.card_bij (s := Finset.univ.filter (fun u : Fin (2 * m) ↦ u.val % 2 = 0))
        (t := (Finset.univ : Finset (Fin m)))
        (fun u _ ↦ (⟨u.val / 2, by omega⟩ : Fin m))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun u₁ hu₁ u₂ hu₂ h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
          simp only [Fin.mk.injEq] at h
          exact Fin.ext (by omega))
        (fun i _ ↦ ⟨⟨2 * i.val, by omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          Fin.ext (by simp)⟩)
      simpa using h
    have hcard1 : (Finset.univ.filter (fun u : Fin (2 * m) ↦ u.val % 2 = 1)).card = m := by
      have h := Finset.card_bij (s := Finset.univ.filter (fun u : Fin (2 * m) ↦ u.val % 2 = 1))
        (t := (Finset.univ : Finset (Fin m)))
        (fun u _ ↦ (⟨u.val / 2, by omega⟩ : Fin m))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun u₁ hu₁ u₂ hu₂ h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
          simp only [Fin.mk.injEq] at h
          exact Fin.ext (by omega))
        (fun i _ ↦ ⟨⟨2 * i.val + 1, by omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          Fin.ext (by simp; omega)⟩)
      simpa using h
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      hcard0, hcard1, two_mul]
  · -- Lower bound optProfit via parity clustering {even, odd}, whose cost is m!
    let Copt := clusteringOfLabel (fun v : Fin (2 * m) ↦ v.val % 2)
    have hle := le_optProfit (greedyTightGraph m) Copt
    have hsum := cost_add_profit (greedyTightGraph m) Copt
    have hcost : cost (greedyTightGraph m) Copt = m := by
      rw [cost_eq_card_filter]
      have h := Finset.card_bij
        (s := (orderedPairs (2 * m)).filter (fun p ↦ disagrees (greedyTightGraph m) Copt p.1 p.2))
        (t := (Finset.univ : Finset (Fin m)))
        (fun p _ ↦ (⟨p.1.val / 2, by omega⟩ : Fin m))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          simp only [Finset.mem_filter, mem_orderedPairs, disagrees_iff, Copt,
            greedyTightGraph] at hp₁ hp₂
          have h1 : p₁.1.val / 2 = p₁.2.val / 2 ∧ p₁.1.val % 2 ≠ p₁.2.val % 2 := by
            have hne : p₁.1 ≠ p₁.2 := ne_of_lt hp₁.1
            have hp1_iff := hp₁.2
            simp only [ne_eq, part_clusteringOfLabel_eq_iff] at hp1_iff
            by_cases hmod : p₁.1.val % 2 = p₁.2.val % 2
            · exfalso; exact (hp1_iff.1 ⟨hne, Or.inl hmod⟩) hmod
            · exact ⟨(hp1_iff.2 hmod).2.resolve_left hmod, hmod⟩
          have h2 : p₂.1.val / 2 = p₂.2.val / 2 ∧ p₂.1.val % 2 ≠ p₂.2.val % 2 := by
            have hne : p₂.1 ≠ p₂.2 := ne_of_lt hp₂.1
            have hp2_iff := hp₂.2
            simp only [ne_eq, part_clusteringOfLabel_eq_iff] at hp2_iff
            by_cases hmod : p₂.1.val % 2 = p₂.2.val % 2
            · exfalso; exact (hp2_iff.1 ⟨hne, Or.inl hmod⟩) hmod
            · exact ⟨(hp2_iff.2 hmod).2.resolve_left hmod, hmod⟩
          simp only [Fin.mk.injEq] at h
          have hlt1 : p₁.1.val < p₁.2.val := hp₁.1
          have hlt2 : p₂.1.val < p₂.2.val := hp₂.1
          exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
        (fun i _ ↦ ⟨(⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩), by
          simp only [Finset.mem_filter, mem_orderedPairs, disagrees_iff, Copt, greedyTightGraph]
          refine ⟨by change 2 * i.val < 2 * i.val + 1; omega, ?_⟩
          simp only [ne_eq, part_clusteringOfLabel_eq_iff]
          constructor
          · intro _; simp
          · intro _; refine ⟨fun h ↦ by simp [Fin.ext_iff] at h, Or.inr (by simp; omega)⟩,
          Fin.ext (by simp)⟩)
      simpa using h
    have hch : (2 * m).choose 2 = 2 * m * m - m := by
      rw [Nat.choose_two_right]
      rcases m with _ | k
      · simp
      · have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        have h2 : 2 * (k + 1) * (2 * k + 1) / 2 = (k + 1) * (2 * k + 1) := by
          rw [mul_assoc, Nat.mul_div_right _ (by omega)]
        rw [h1, h2]
        have : (k + 1) * (2 * k + 1) + (k + 1) = 2 * (k + 1) * (k + 1) := by ring
        omega
    omega

/-- **Theorem `thm:greedy_max_bound` (part 2)** (`main.tex:161`):
For every `ε > 0`, there is an instance `G` with `optProfit G > 0` such that
`profit(Greedy) ≤ (1 / 2 + ε) * optProfit G`. -/
public theorem thm_greedy_max_bound_tight :
    ∀ ε > (0 : ℝ), ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      0 < optProfit G ∧
      (profit G (greedyAlg.run n G) : ℝ) ≤ (1 / 2 + ε) * (optProfit G : ℝ) := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * ε) + 2)
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) < (m : ℝ) := by
      have : (0 : ℝ) < 1 / (2 * ε) := by positivity
      linarith
    exact_mod_cast le_of_lt this
  refine ⟨2 * m, greedyTightGraph m, ?_, ?_⟩
  · have hopt := (profit_greedyTightGraph m).2
    have hpos : 2 * m < 2 * m * m := by nlinarith
    omega
  · obtain ⟨hp, hopt⟩ := profit_greedyTightGraph m
    rw [hp]
    have hopt_r : (2 * (m : ℝ) * (m : ℝ) - 2 * (m : ℝ)) ≤ (optProfit (greedyTightGraph m) : ℝ) := by
      have hge : 2 * m ≤ 2 * m * m := by nlinarith
      have hcast : ((2 * m * m - 2 * m : ℕ) : ℝ) = 2 * (m : ℝ) * (m : ℝ) - 2 * (m : ℝ) := by
        rw [Nat.cast_sub hge]; push_cast; ring
      rw [← hcast]; exact_mod_cast hopt
    have hεm : 1 / 2 < ε * ((m : ℝ) - 1) := by
      have h1 : 1 / (2 * ε) < (m : ℝ) - 1 := by linarith
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).1 h1
      linarith
    have hpos_m : (0 : ℝ) < (m : ℝ) := by positivity
    have hstep : (m : ℝ) * (m : ℝ) ≤ (1 / 2 + ε) * (2 * (m : ℝ) * (m : ℝ) - 2 * (m : ℝ)) := by
      nlinarith
    have hcoef : (0 : ℝ) ≤ 1 / 2 + ε := by linarith
    have hmon := mul_le_mul_of_nonneg_left hopt_r hcoef
    push_cast
    linarith

end Papers.arxiv_1001_0920
