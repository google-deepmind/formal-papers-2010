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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Online Correlation Clustering: Core Definitions

Core definitions and foundational lemmas for our Lean 4 formalization of
Claire Mathieu, Ocan Sankur, and Warren Schudy, *"Online Correlation Clustering"*
(`arXiv:1001.0920`, STACS 2010).

## Main definitions

- `Clustering n`: a partition of `Fin n` (`Finpartition (Finset.univ : Finset (Fin n))`).
- `clusteringOfLabel`: the clustering induced by a vertex labeling function `Fin n → α`.
- `cost` and `profit`: disagreement and agreement counts of a clustering on a `SimpleGraph (Fin n)`.
- `optCost`, `optProfit`, and `exactOpt`: offline optima for `MinDisAgree` and `MaxAgree`.
- `posEdgesBetween`, `negEdgesBetween`, and `gain`: inter-cluster edge counts and merge gain.
- `prefixGraph`, `DetOnlineAlg`, and `RandOnlineAlg`: deterministic and randomized online
  hierarchical agglomerative clustering algorithms.
- `IsDetCompetitiveMax`, `IsCompetitiveMax`, `IsDetCompetitiveMin`, `IsCompetitiveMin`:
  competitive ratio predicates for `MaxAgree` and `MinDisAgree`.

## Main results

- `cost_add_profit`: `cost G C + profit G C = n.choose 2`.
- `profit_mergeParts`: merging two distinct clusters changes `profit` by `gain G A B`.
- `cost_diff_le_of_partial_injection` / `lemma_greedy_WW'`: cost comparison via an injection
  between clusterings (Lemma `lemma:greedy_WW'` of `main.tex`).
- `lemma_cost_of_splitting`: splitting small clusters of size `< c * n` increases cost by at most
  `c * n ^ 2 / 2` (Lemma `lemma:cost_of_splitting` of `main.tex`, citing Bansal et al. Lemma 14).
-/

public section

namespace Papers.arxiv_1001_0920

/-- A clustering of `n` vertices is a `Finpartition` of `Finset.univ : Finset (Fin n)`. -/
public abbrev Clustering (n : ℕ) : Type :=
  Finpartition (Finset.univ : Finset (Fin n))

/-- The clustering of `Fin n` whose clusters are the non-empty fibers of `f`. -/
public noncomputable def clusteringOfLabel {n : ℕ} {α : Type*} (f : Fin n → α) : Clustering n := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker f)

/-- Two vertices belong to the same cluster of `clusteringOfLabel f` iff they share a label. -/
public theorem part_clusteringOfLabel_eq_iff {n : ℕ} {α : Type*} (f : Fin n → α) (u v : Fin n) :
    (clusteringOfLabel f).part u = (clusteringOfLabel f).part v ↔ f u = f v := by
  classical
  have h1 : u ∈ (clusteringOfLabel f).part v ↔
      (clusteringOfLabel f).part u = (clusteringOfLabel f).part v :=
    (clusteringOfLabel f).mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ v)
  rw [← h1]
  change u ∈ (Finpartition.ofSetoid (Setoid.ker f)).part v ↔ f u = f v
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  exact eq_comm

/-- Membership of a vertex in `clusteringOfLabel f`'s part of `u`. -/
public theorem mem_part_clusteringOfLabel {n : ℕ} {α : Type*} (f : Fin n → α) (u v : Fin n) :
    v ∈ (clusteringOfLabel f).part u ↔ f v = f u := by
  rw [(clusteringOfLabel f).mem_part_iff_part_eq_part (Finset.mem_univ v) (Finset.mem_univ u)]
  exact part_clusteringOfLabel_eq_iff f v u

/-- The cluster of `u` in `clusteringOfLabel f` is the fiber `{v | f v = f u}`. -/
public theorem part_clusteringOfLabel {n : ℕ} {α : Type*} (f : Fin n → α) (u : Fin n)
    [DecidableEq α] :
    (clusteringOfLabel f).part u = Finset.univ.filter (fun v ↦ f v = f u) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_part_clusteringOfLabel f u v

/-- Every part of `clusteringOfLabel f` is the fiber of some vertex's label. -/
public theorem mem_parts_clusteringOfLabel {n : ℕ} {α : Type*} (f : Fin n → α)
    (S : Finset (Fin n)) :
    S ∈ (clusteringOfLabel f).parts ↔ ∃ u : Fin n, S = (clusteringOfLabel f).part u := by
  constructor
  · intro hS
    obtain ⟨u, hu⟩ := (clusteringOfLabel f).nonempty_of_mem_parts hS
    exact ⟨u, ((clusteringOfLabel f).part_eq_of_mem hS hu).symm⟩
  · rintro ⟨u, rfl⟩
    exact (clusteringOfLabel f).part_mem.2 (Finset.mem_univ u)

/-- A clustering `C` on `Fin n` is finite (there are finitely many partitions of `Fin n`). -/
public theorem finite_clustering (n : ℕ) : Finite (Clustering n) := by
  refine Finite.of_injective (fun C : Clustering n ↦ C.parts) ?_
  intro C₁ C₂ h
  exact Finpartition.ext h

/-- The set of strictly ordered pairs `(u, v)` with `u < v` in `Fin n`, representing unordered
edges of the complete graph on `Fin n`. -/
public def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)

/-- Membership in `orderedPairs n`. -/
@[simp]
public theorem mem_orderedPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ orderedPairs n ↔ p.1 < p.2 := by
  simp [orderedPairs]

/-- The number of unordered edges of the complete graph on `n` vertices is `n.choose 2`. -/
public theorem card_orderedPairs (n : ℕ) : (orderedPairs n).card = n.choose 2 := by
  have h1 : (orderedPairs n).card = ∑ v : Fin n, (Finset.Iio v).card := by
    rw [orderedPairs]
    have hbij : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)) =
        ((Finset.univ : Finset (Fin n)).sigma (fun v ↦ Finset.Iio v)).map
          ⟨fun x ↦ (x.2, x.1), fun x y h ↦ by
            cases x; cases y; simp only [Prod.mk.injEq] at h
            exact Sigma.ext h.2 (heq_of_eq h.1)⟩ := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
        Finset.mem_Iio]
      constructor
      · intro huv
        exact ⟨⟨v, u⟩, huv, rfl⟩
      · rintro ⟨⟨v', u'⟩, huv', hEq⟩
        cases hEq
        exact huv'
    rw [hbij, Finset.card_map, Finset.card_sigma]
  rw [h1]
  have h2 : ∑ v : Fin n, (Finset.Iio v).card = ∑ i ∈ Finset.range n, i := by
    have hcard : ∀ v : Fin n, (Finset.Iio v).card = v.val := fun v ↦ Fin.card_Iio v
    simp_rw [hcard]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) n]
  rw [h2, Nat.choose_two_right]
  have hsum := Finset.sum_range_id_mul_two n
  omega

/-- An edge `(u, v)` is a disagreement of clustering `C` on graph `G` iff either `(u, v)` is a
positive edge between distinct clusters or `(u, v)` is a negative edge inside the same cluster. -/
public def disagrees {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) (u v : Fin n) : Prop :=
  G.Adj u v ↔ C.part u ≠ C.part v

/-- Characterization of `disagrees`. -/
public theorem disagrees_iff {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) (u v : Fin n) :
    disagrees G C u v ↔ (G.Adj u v ↔ C.part u ≠ C.part v) :=
  Iff.rfl

/-- An edge `(u, v)` is an agreement of clustering `C` on graph `G` iff `(u, v)` is positive inside
a cluster or negative between distinct clusters. -/
public def agrees {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) (u v : Fin n) : Prop :=
  G.Adj u v ↔ C.part u = C.part v

/-- Characterization of `agrees`. -/
public theorem agrees_iff {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) (u v : Fin n) :
    agrees G C u v ↔ (G.Adj u v ↔ C.part u = C.part v) :=
  Iff.rfl

/-- `disagrees` is symmetric in `u` and `v`. -/
public theorem disagrees_comm {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) (u v : Fin n) :
    disagrees G C u v ↔ disagrees G C v u := by
  simp only [disagrees, G.adj_comm, ne_comm]

/-- `agrees` is symmetric in `u` and `v`. -/
public theorem agrees_comm {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) (u v : Fin n) :
    agrees G C u v ↔ agrees G C v u := by
  simp only [agrees, G.adj_comm, eq_comm]

/-- `disagrees` is the exact negation of `agrees`. -/
public theorem not_agrees_iff_disagrees {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    (u v : Fin n) : ¬ agrees G C u v ↔ disagrees G C u v := by
  simp only [agrees, disagrees]
  tauto

/-- `agrees` is the exact negation of `disagrees`. -/
public theorem not_disagrees_iff_agrees {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    (u v : Fin n) : ¬ disagrees G C u v ↔ agrees G C u v := by
  simp only [agrees, disagrees]
  tauto

/-- The cost (`MinDisAgree` objective) of clustering `C` on graph `G`: the number of unordered
pairs of distinct vertices on which `C` disagrees with `G`. -/
public noncomputable def cost {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) : ℕ := by
  classical
  exact ((orderedPairs n).filter (fun p ↦ disagrees G C p.1 p.2)).card

/-- The profit (`MaxAgree` objective) of clustering `C` on graph `G`: the number of unordered
pairs of distinct vertices on which `C` agrees with `G`. -/
public noncomputable def profit {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) : ℕ := by
  classical
  exact ((orderedPairs n).filter (fun p ↦ agrees G C p.1 p.2)).card

/-- Computing `cost` with any `DecidablePred` instance for `disagrees`. -/
public theorem cost_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    [DecidablePred (fun p : Fin n × Fin n ↦ disagrees G C p.1 p.2)] :
    cost G C = ((orderedPairs n).filter (fun p ↦ disagrees G C p.1 p.2)).card := by
  unfold cost
  congr 1
  ext p
  simp

/-- Computing `profit` with any `DecidablePred` instance for `agrees`. -/
public theorem profit_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    [DecidablePred (fun p : Fin n × Fin n ↦ agrees G C p.1 p.2)] :
    profit G C = ((orderedPairs n).filter (fun p ↦ agrees G C p.1 p.2)).card := by
  unfold profit
  congr 1
  ext p
  simp

/-- For any clustering `C` on `n` vertices, `cost G C + profit G C = n.choose 2`. -/
public theorem cost_add_profit {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) :
    cost G C + profit G C = n.choose 2 := by
  classical
  rw [cost_eq_card_filter, profit_eq_card_filter]
  have h : (orderedPairs n).filter (fun p ↦ agrees G C p.1 p.2) =
      (orderedPairs n).filter (fun p ↦ ¬ disagrees G C p.1 p.2) := by
    refine Finset.filter_congr fun p _ ↦ ?_
    exact (not_disagrees_iff_agrees G C p.1 p.2).symm
  rw [h, Finset.card_filter_add_card_filter_not, card_orderedPairs]

/-- `cost G C` never exceeds `n.choose 2`. -/
public theorem cost_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) :
    cost G C ≤ n.choose 2 := by
  have h := cost_add_profit G C
  omega

/-- `profit G C` never exceeds `n.choose 2`. -/
public theorem profit_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) :
    profit G C ≤ n.choose 2 := by
  have h := cost_add_profit G C
  omega

/-- Twice `cost G C` equals the number of ordered distinct pairs `(u, v)` on which `C` disagrees
with `G`. -/
public theorem two_mul_cost {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    [DecidablePred (fun p : Fin n × Fin n ↦ p.1 ≠ p.2 ∧ disagrees G C p.1 p.2)] :
    2 * cost G C =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ disagrees G C p.1 p.2)).card := by
  classical
  rw [cost_eq_card_filter]
  let A := (orderedPairs n).filter (fun p ↦ disagrees G C p.1 p.2)
  let B := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 < p.1 ∧ disagrees G C p.1 p.2)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter, mem_orderedPairs, Finset.mem_univ, true_and] at hpA hpB
    exact lt_asymm hpA.1 hpB.1
  have hcardB : B.card = A.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, Finset.mem_filter, mem_orderedPairs, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, (disagrees_comm G C p.1 p.2).1 hp.2⟩
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [A, B, Finset.mem_filter, mem_orderedPairs, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, (disagrees_comm G C p.1 p.2).1 hp.2⟩
  have hunion : A ∪ B =
      (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ disagrees G C p.1 p.2) := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter, mem_orderedPairs, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨ne_of_lt h1, h2⟩
      · exact ⟨ne_of_gt h1, h2⟩
    · rintro ⟨hne, hd⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, hd⟩
      · exact Or.inr ⟨hgt, hd⟩
  have hcard_eq : (A ∪ B).card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ disagrees G C p.1 p.2)).card := by
    rw [hunion]
  rw [Finset.card_union_of_disjoint hAB, hcardB, ← two_mul] at hcard_eq
  exact hcard_eq

/-- Twice `profit G C` equals the number of ordered distinct pairs `(u, v)` on which `C` agrees
with `G`. -/
public theorem two_mul_profit {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    [DecidablePred (fun p : Fin n × Fin n ↦ p.1 ≠ p.2 ∧ agrees G C p.1 p.2)] :
    2 * profit G C =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ agrees G C p.1 p.2)).card := by
  classical
  rw [profit_eq_card_filter]
  let A := (orderedPairs n).filter (fun p ↦ agrees G C p.1 p.2)
  let B := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.2 < p.1 ∧ agrees G C p.1 p.2)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    simp only [A, B, Finset.mem_filter, mem_orderedPairs, Finset.mem_univ, true_and] at hpA hpB
    exact lt_asymm hpA.1 hpB.1
  have hcardB : B.card = A.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [A, B, Finset.mem_filter, mem_orderedPairs, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, (agrees_comm G C p.1 p.2).1 hp.2⟩
    · intro p₁ _ p₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [A, B, Finset.mem_filter, mem_orderedPairs, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, (agrees_comm G C p.1 p.2).1 hp.2⟩
  have hunion : A ∪ B =
      (Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ agrees G C p.1 p.2) := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter, mem_orderedPairs, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨ne_of_lt h1, h2⟩
      · exact ⟨ne_of_gt h1, h2⟩
    · rintro ⟨hne, ha⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, ha⟩
      · exact Or.inr ⟨hgt, ha⟩
  have hcard_eq : (A ∪ B).card =
      ((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p ↦ p.1 ≠ p.2 ∧ agrees G C p.1 p.2)).card := by
    rw [hunion]
  rw [Finset.card_union_of_disjoint hAB, hcardB, ← two_mul] at hcard_eq
  exact hcard_eq

/-- The set of all clusterings of `Fin n`, as a `Finset`. -/
public noncomputable def allClusterings (n : ℕ) : Finset (Clustering n) :=
  @Finset.univ (Clustering n) (Fintype.ofFinite (Clustering n))

/-- `allClusterings n` is nonempty (it contains `⊥`). -/
public theorem allClusterings_nonempty (n : ℕ) : (allClusterings n).Nonempty :=
  ⟨⊥, by simp [allClusterings]⟩

/-- Every clustering belongs to `allClusterings n`. -/
public theorem mem_allClusterings {n : ℕ} (C : Clustering n) : C ∈ allClusterings n := by
  simp [allClusterings]

/-- The offline optimal `MinDisAgree` cost of `G`. -/
public noncomputable def optCost {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (allClusterings n).inf' (allClusterings_nonempty n) (cost G)

/-- The offline optimal `MaxAgree` profit of `G`. -/
public noncomputable def optProfit {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (allClusterings n).sup' (allClusterings_nonempty n) (profit G)

/-- `optCost G ≤ cost G C` for every clustering `C`. -/
public theorem optCost_le {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) :
    optCost G ≤ cost G C :=
  Finset.inf'_le (cost G) (mem_allClusterings C)

/-- `profit G C ≤ optProfit G` for every clustering `C`. -/
public theorem le_optProfit {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n) :
    profit G C ≤ optProfit G :=
  Finset.le_sup' (profit G) (mem_allClusterings C)

/-- `optProfit G ≤ n.choose 2`. -/
public theorem optProfit_le_choose_two {n : ℕ} (G : SimpleGraph (Fin n)) :
    optProfit G ≤ n.choose 2 := by
  exact Finset.sup'_le _ _ fun C _ ↦ profit_le_choose_two G C

/-- There exists an offline optimal clustering attaining `optCost G`. -/
public theorem exists_optCost_eq {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ C : Clustering n, cost G C = optCost G := by
  obtain ⟨C, _, hC⟩ := Finset.exists_mem_eq_inf' (allClusterings_nonempty n) (cost G)
  exact ⟨C, hC.symm⟩

/-- A canonical offline optimal clustering of `G` (simultaneously minimizing `cost` and maximizing
`profit`). -/
public noncomputable def exactOpt {n : ℕ} (G : SimpleGraph (Fin n)) : Clustering n :=
  Classical.choose (exists_optCost_eq G)

/-- `exactOpt G` attains `optCost G`. -/
public theorem cost_exactOpt {n : ℕ} (G : SimpleGraph (Fin n)) :
    cost G (exactOpt G) = optCost G :=
  Classical.choose_spec (exists_optCost_eq G)

/-- `optCost G + optProfit G = n.choose 2`. -/
public theorem optCost_add_optProfit {n : ℕ} (G : SimpleGraph (Fin n)) :
    optCost G + optProfit G = n.choose 2 := by
  have h1 : optCost G + optProfit G ≤ n.choose 2 := by
    obtain ⟨C, _, hC⟩ := Finset.exists_mem_eq_sup' (allClusterings_nonempty n) (profit G)
    have hle := optCost_le G C
    have hsum := cost_add_profit G C
    have hpeq : optProfit G = profit G C := hC
    omega
  have h2 : n.choose 2 ≤ optCost G + optProfit G := by
    have hsum := cost_add_profit G (exactOpt G)
    have hopt := cost_exactOpt G
    have hle := le_optProfit G (exactOpt G)
    omega
  omega

/-- `exactOpt G` also attains `optProfit G`. -/
public theorem profit_exactOpt {n : ℕ} (G : SimpleGraph (Fin n)) :
    profit G (exactOpt G) = optProfit G := by
  have h1 := cost_add_profit G (exactOpt G)
  have h2 := optCost_add_optProfit G
  have h3 := cost_exactOpt G
  omega

/-- Number of positive edges between vertex sets `S` and `T` (`|Γ⁺(S, T)|` for disjoint `S, T`). -/
public noncomputable def posEdgesBetween {n : ℕ} (G : SimpleGraph (Fin n))
    (S T : Finset (Fin n)) : ℕ := by
  classical
  exact ((S ×ˢ T).filter (fun p ↦ G.Adj p.1 p.2)).card

/-- Number of negative edges between vertex sets `S` and `T` (`|Γ⁻(S, T)|` for disjoint `S, T`). -/
public noncomputable def negEdgesBetween {n : ℕ} (G : SimpleGraph (Fin n))
    (S T : Finset (Fin n)) : ℕ := by
  classical
  exact ((S ×ˢ T).filter (fun p ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card

/-- Computing `posEdgesBetween` with any `DecidablePred`. -/
public theorem posEdgesBetween_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n))
    (S T : Finset (Fin n)) [DecidablePred (fun p : Fin n × Fin n ↦ G.Adj p.1 p.2)] :
    posEdgesBetween G S T = ((S ×ˢ T).filter (fun p ↦ G.Adj p.1 p.2)).card := by
  unfold posEdgesBetween
  congr 1
  ext p
  simp

/-- Computing `negEdgesBetween` with any `DecidablePred`. -/
public theorem negEdgesBetween_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n))
    (S T : Finset (Fin n))
    [DecidablePred (fun p : Fin n × Fin n ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)] :
    negEdgesBetween G S T = ((S ×ˢ T).filter (fun p ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)).card := by
  unfold negEdgesBetween
  congr 1
  ext p
  simp

/-- Symmetry of `posEdgesBetween`. -/
public theorem posEdgesBetween_comm {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    posEdgesBetween G S T = posEdgesBetween G T S := by
  classical
  rw [posEdgesBetween_eq_card_filter, posEdgesBetween_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, (G.adj_comm _ _).1 hp.2⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro p hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, (G.adj_comm _ _).1 hp.2⟩

/-- Symmetry of `negEdgesBetween`. -/
public theorem negEdgesBetween_comm {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    negEdgesBetween G S T = negEdgesBetween G T S := by
  classical
  rw [negEdgesBetween_eq_card_filter, negEdgesBetween_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, fun h ↦ hp.2.2 ((G.adj_comm _ _).1 h)⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro p hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1.symm, fun h ↦ hp.2.2 ((G.adj_comm _ _).1 h)⟩

/-- For disjoint `S` and `T`, positive and negative edges between `S` and `T` partition `S ×ˢ T`. -/
public theorem posEdgesBetween_add_negEdgesBetween {n : ℕ} (G : SimpleGraph (Fin n))
    {S T : Finset (Fin n)} (hST : Disjoint S T) :
    posEdgesBetween G S T + negEdgesBetween G S T = S.card * T.card := by
  classical
  rw [posEdgesBetween_eq_card_filter, negEdgesBetween_eq_card_filter]
  have hfilt : (S ×ˢ T).filter (fun p ↦ p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2) =
      (S ×ˢ T).filter (fun p ↦ ¬ G.Adj p.1 p.2) := by
    refine Finset.filter_congr fun p hp ↦ ?_
    rw [Finset.mem_product] at hp
    have hne : p.1 ≠ p.2 := fun h ↦
      Finset.disjoint_left.1 hST hp.1 (h ▸ hp.2)
    simp [hne]
  rw [hfilt, Finset.card_filter_add_card_filter_not, Finset.card_product]

/-- The merge gain `gain(S, T) = |Γ⁺(S, T)| - |Γ⁻(S, T)|` (Section 2.1 of `main.tex`). -/
public noncomputable def gain {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) : ℤ :=
  (posEdgesBetween G S T : ℤ) - (negEdgesBetween G S T : ℤ)

/-- Formula for `gain` in terms of positive and negative edge counts. -/
public theorem gain_eq_pos_sub_neg {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    gain G S T = (posEdgesBetween G S T : ℤ) - (negEdgesBetween G S T : ℤ) := by
  rfl

/-- Symmetry of `gain`. -/
public theorem gain_comm {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    gain G S T = gain G T S := by
  simp only [gain, posEdgesBetween_comm, negEdgesBetween_comm]

/-- For disjoint `S` and `T`, `gain G S T = 2 * |Γ⁺(S, T)| - |S| * |T|`. -/
public theorem gain_eq_two_mul_pos_sub {n : ℕ} (G : SimpleGraph (Fin n))
    {S T : Finset (Fin n)} (hST : Disjoint S T) :
    gain G S T = 2 * (posEdgesBetween G S T : ℤ) - (S.card * T.card : ℤ) := by
  have h := posEdgesBetween_add_negEdgesBetween G hST
  unfold gain
  omega

/-- Merging two parts `A, B` of clustering `C` into a single cluster. -/
public noncomputable def mergeParts {n : ℕ} (C : Clustering n) (A B : Finset (Fin n)) :
    Clustering n :=
  clusteringOfLabel (fun v ↦ if C.part v = B then A else C.part v)

/-- Formula for `mergeParts` as a `clusteringOfLabel`. -/
public theorem mergeParts_eq {n : ℕ} (C : Clustering n) (A B : Finset (Fin n)) :
    mergeParts C A B = clusteringOfLabel (fun v ↦ if C.part v = B then A else C.part v) := by
  rfl

/-- Two vertices are in the same cluster of `mergeParts C A B` iff either they were already in the
same cluster of `C`, or one is in `A` and the other in `B` (when `A, B ∈ C.parts`). -/
public theorem part_mergeParts_eq_iff {n : ℕ} (C : Clustering n)
    {A B : Finset (Fin n)} (hA : A ∈ C.parts) (hB : B ∈ C.parts) (u v : Fin n) :
    (mergeParts C A B).part u = (mergeParts C A B).part v ↔
      C.part u = C.part v ∨ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := by
  rw [mergeParts, part_clusteringOfLabel_eq_iff]
  have huA : C.part u = A ↔ u ∈ A := C.part_eq_iff_mem hA
  have huB : C.part u = B ↔ u ∈ B := C.part_eq_iff_mem hB
  have hvA : C.part v = A ↔ v ∈ A := C.part_eq_iff_mem hA
  have hvB : C.part v = B ↔ v ∈ B := C.part_eq_iff_mem hB
  by_cases h1 : C.part u = B <;> by_cases h2 : C.part v = B
  · simp [h1, h2]
  · simp only [h1, ↓reduceIte, h2]
    constructor
    · intro h; exact Or.inr (Or.inr ⟨huB.1 h1, hvA.1 h.symm⟩)
    · rintro (h | ⟨_, hv⟩ | ⟨_, hv⟩)
      · exact (h2 h.symm).elim
      · exact (h2 (hvB.2 hv)).elim
      · exact (hvA.2 hv).symm
  · simp only [h1, ↓reduceIte, h2]
    constructor
    · intro h; exact Or.inr (Or.inl ⟨huA.1 h, hvB.1 h2⟩)
    · rintro (h | ⟨hu, _⟩ | ⟨hu, _⟩)
      · exact h.elim
      · exact huA.2 hu
      · exact (h1 (huB.2 hu)).elim
  · simp only [h1, ↓reduceIte, h2]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_, hv⟩ | ⟨hu, _⟩)
      · exact h
      · exact (h2 (hvB.2 hv)).elim
      · exact (h1 (huB.2 hu)).elim

/-- Merging two distinct clusters `A, B ∈ C.parts` increases `profit` by `gain G A B`. -/
public theorem profit_mergeParts {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    {A B : Finset (Fin n)} (hA : A ∈ C.parts) (hB : B ∈ C.parts) (hAB : A ≠ B) :
    (profit G (mergeParts C A B) : ℤ) = (profit G C : ℤ) + gain G A B := by
  classical
  have hdisj : Disjoint A B := C.disjoint hA hB hAB
  let P₀ := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p ↦ p.1 ≠ p.2 ∧ agrees G C p.1 p.2)
  let P₁ := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p ↦ p.1 ≠ p.2 ∧ agrees G (mergeParts C A B) p.1 p.2)
  let Cross := (A ×ˢ B) ∪ (B ×ˢ A)
  have hCrossDisj : Disjoint (A ×ˢ B) (B ×ˢ A) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_product] at hp1 hp2
    exact Finset.disjoint_left.1 hdisj hp1.1 hp2.1
  have hmemCross : ∀ p : Fin n × Fin n,
      p ∈ Cross ↔ (p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A) := by
    intro p
    simp [Cross, Finset.mem_union, Finset.mem_product]
  have hCrossNe : ∀ p ∈ Cross, p.1 ≠ p.2 := by
    intro p hp hEq
    rw [hmemCross] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.disjoint_left.1 hdisj h1 (hEq ▸ h2)
    · exact Finset.disjoint_left.1 hdisj h2 (hEq ▸ h1)
  have hCrossPartNe : ∀ p ∈ Cross, C.part p.1 ≠ C.part p.2 := by
    intro p hp
    rw [hmemCross] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [C.part_eq_of_mem hA h1, C.part_eq_of_mem hB h2]; exact hAB
    · rw [C.part_eq_of_mem hB h1, C.part_eq_of_mem hA h2]; exact hAB.symm
  have hmemP0 : ∀ p : Fin n × Fin n, p ∈ P₀ ↔ p.1 ≠ p.2 ∧ agrees G C p.1 p.2 := fun p ↦ by
    simp [P₀]
  have hmemP1 : ∀ p : Fin n × Fin n,
      p ∈ P₁ ↔ p.1 ≠ p.2 ∧ agrees G (mergeParts C A B) p.1 p.2 := fun p ↦ by
    simp [P₁]
  have hout : P₀.filter (· ∉ Cross) = P₁.filter (· ∉ Cross) := by
    ext p
    simp only [Finset.mem_filter, hmemP0, hmemP1, agrees]
    constructor <;> rintro ⟨⟨hne, hag⟩, hnc⟩
    · refine ⟨⟨hne, ?_⟩, hnc⟩
      rw [part_mergeParts_eq_iff C hA hB]
      rw [hmemCross] at hnc
      tauto
    · refine ⟨⟨hne, ?_⟩, hnc⟩
      rw [part_mergeParts_eq_iff C hA hB] at hag
      rw [hmemCross] at hnc
      tauto
  have hin0 : P₀.filter (· ∈ Cross) = Cross.filter (fun p ↦ ¬ G.Adj p.1 p.2) := by
    ext p
    simp only [Finset.mem_filter, hmemP0, agrees]
    constructor
    · rintro ⟨⟨_, hag⟩, hmc⟩
      exact ⟨hmc, fun hadj ↦ hCrossPartNe p hmc (hag.1 hadj)⟩
    · rintro ⟨hmc, hna⟩
      refine ⟨⟨hCrossNe p hmc, ?_⟩, hmc⟩
      exact ⟨fun hadj ↦ (hna hadj).elim, fun heq ↦ (hCrossPartNe p hmc heq).elim⟩
  have hin1 : P₁.filter (· ∈ Cross) = Cross.filter (fun p ↦ G.Adj p.1 p.2) := by
    ext p
    simp only [Finset.mem_filter, hmemP1, agrees]
    constructor
    · rintro ⟨⟨_, hag⟩, hmc⟩
      refine ⟨hmc, hag.2 ?_⟩
      rw [part_mergeParts_eq_iff C hA hB]
      exact Or.inr ((hmemCross p).1 hmc)
    · rintro ⟨hmc, hadj⟩
      refine ⟨⟨hCrossNe p hmc, ?_⟩, hmc⟩
      rw [part_mergeParts_eq_iff C hA hB]
      exact ⟨fun _ ↦ Or.inr ((hmemCross p).1 hmc), fun _ ↦ hadj⟩
  have hcard_in0 : (P₀.filter (· ∈ Cross)).card = 2 * negEdgesBetween G A B := by
    rw [hin0]
    dsimp only [Cross]
    rw [Finset.filter_union,
      Finset.card_union_of_disjoint (hCrossDisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))]
    have hABneg : ((A ×ˢ B).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card = negEdgesBetween G A B := by
      rw [negEdgesBetween_eq_card_filter]
      congr 1
      refine Finset.filter_congr fun p hp ↦ ?_
      rw [Finset.mem_product] at hp
      have hne : p.1 ≠ p.2 := fun h ↦ Finset.disjoint_left.1 hdisj hp.1 (h ▸ hp.2)
      simp [hne]
    have hBAneg : ((B ×ˢ A).filter (fun p ↦ ¬ G.Adj p.1 p.2)).card = negEdgesBetween G B A := by
      rw [negEdgesBetween_eq_card_filter]
      congr 1
      refine Finset.filter_congr fun p hp ↦ ?_
      rw [Finset.mem_product] at hp
      have hne : p.1 ≠ p.2 := fun h ↦ Finset.disjoint_left.1 hdisj hp.2 (h ▸ hp.1)
      simp [hne]
    rw [hABneg, hBAneg, negEdgesBetween_comm G B A, two_mul]
  have hcard_in1 : (P₁.filter (· ∈ Cross)).card = 2 * posEdgesBetween G A B := by
    rw [hin1]
    dsimp only [Cross]
    rw [Finset.filter_union,
      Finset.card_union_of_disjoint (hCrossDisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)),
      ← posEdgesBetween_eq_card_filter, ← posEdgesBetween_eq_card_filter,
      posEdgesBetween_comm G B A, two_mul]
  have hsplit0 : P₀.card = (P₀.filter (· ∈ Cross)).card + (P₀.filter (· ∉ Cross)).card :=
    (Finset.card_filter_add_card_filter_not (· ∈ Cross)).symm
  have hsplit1 : P₁.card = (P₁.filter (· ∈ Cross)).card + (P₁.filter (· ∉ Cross)).card :=
    (Finset.card_filter_add_card_filter_not (· ∈ Cross)).symm
  have hP0 : 2 * profit G C = P₀.card := two_mul_profit G C
  have hP1 : 2 * profit G (mergeParts C A B) = P₁.card := two_mul_profit G (mergeParts C A B)
  have hout_card : (P₀.filter (· ∉ Cross)).card = (P₁.filter (· ∉ Cross)).card :=
    congrArg Finset.card hout
  unfold gain
  omega

/-- Merging two distinct clusters `A, B ∈ C.parts` decreases `cost` by `gain G A B`. -/
public theorem cost_mergeParts {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    {A B : Finset (Fin n)} (hA : A ∈ C.parts) (hB : B ∈ C.parts) (hAB : A ≠ B) :
    (cost G (mergeParts C A B) : ℤ) = (cost G C : ℤ) - gain G A B := by
  have h1 := cost_add_profit G C
  have h2 := cost_add_profit G (mergeParts C A B)
  have h3 := profit_mergeParts G C hA hB hAB
  omega

/-- Merging any coarsening of `C` in which every pair of distinct clusters of `C` has
`gain G A B ≤ 0` cannot decrease `cost` (used in `thm:greedy_min`). -/
public theorem cost_le_of_coarsening_nonpos_gain {n : ℕ} (G : SimpleGraph (Fin n))
    (C C' : Clustering n)
    (hcoarsen : ∀ u v : Fin n, C.part u = C.part v → C'.part u = C'.part v)
    (hgain : ∀ A ∈ C.parts, ∀ B ∈ C.parts, A ≠ B → gain G A B ≤ 0) :
    cost G C ≤ cost G C' := by
  classical
  suffices h : 2 * cost G C ≤ 2 * cost G C' by omega
  rw [two_mul_cost, two_mul_cost]
  let D₀ := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p ↦ p.1 ≠ p.2 ∧ disagrees G C p.1 p.2)
  let D₁ := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p ↦ p.1 ≠ p.2 ∧ disagrees G C' p.1 p.2)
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
      · rintro ⟨_, _, hS, _⟩
        exact hS
    · intro q₁ hq₁ q₂ hq₂ hne
      change Disjoint (S ∩ (q₁.1 ×ˢ q₁.2)) (S ∩ (q₂.1 ×ˢ q₂.2))
      rw [Finset.disjoint_left]
      intro ⟨u, v⟩ h1 h2
      simp only [Finset.mem_inter, Finset.mem_product] at h1 h2
      rw [Finset.mem_coe, Finset.mem_product] at hq₁ hq₂
      have hu : q₁.1 = q₂.1 := C.eq_of_mem_parts hq₁.1 hq₂.1 h1.2.1 h2.2.1
      have hv : q₁.2 = q₂.2 := C.eq_of_mem_parts hq₁.2 hq₂.2 h1.2.2 h2.2.2
      exact hne (Prod.ext hu hv)
  have hmemD0 : ∀ p : Fin n × Fin n, p ∈ D₀ ↔ p.1 ≠ p.2 ∧ disagrees G C p.1 p.2 := fun p ↦ by
    simp [D₀]
  have hmemD1 : ∀ p : Fin n × Fin n, p ∈ D₁ ↔ p.1 ≠ p.2 ∧ disagrees G C' p.1 p.2 := fun p ↦ by
    simp [D₁]
  change D₀.card ≤ D₁.card
  rw [hpartCard D₀, hpartCard D₁]
  refine Finset.sum_le_sum fun ⟨A, B⟩ hAB ↦ ?_
  rw [Finset.mem_product] at hAB
  by_cases heq : A = B
  · subst heq
    have hsub : D₀ ∩ (A ×ˢ A) = D₁ ∩ (A ×ˢ A) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_inter, hmemD0, hmemD1, Finset.mem_product, disagrees]
      constructor <;> rintro ⟨⟨hne, hd⟩, hu, hv⟩
      · have hCeq : C.part u = C.part v := by
          rw [C.part_eq_of_mem hAB.1 hu, C.part_eq_of_mem hAB.1 hv]
        have hC'eq : C'.part u = C'.part v := hcoarsen u v hCeq
        exact ⟨⟨hne, by simpa [hCeq, hC'eq] using hd⟩, hu, hv⟩
      · have hCeq : C.part u = C.part v := by
          rw [C.part_eq_of_mem hAB.1 hu, C.part_eq_of_mem hAB.1 hv]
        have hC'eq : C'.part u = C'.part v := hcoarsen u v hCeq
        exact ⟨⟨hne, by simpa [hCeq, hC'eq] using hd⟩, hu, hv⟩
    rw [hsub]
  · obtain ⟨u₀, hu₀⟩ := C.nonempty_of_mem_parts hAB.1
    obtain ⟨v₀, hv₀⟩ := C.nonempty_of_mem_parts hAB.2
    have hdisj : Disjoint A B := C.disjoint hAB.1 hAB.2 heq
    have hsameC' : ∀ u ∈ A, ∀ v ∈ B, (C'.part u = C'.part v ↔ C'.part u₀ = C'.part v₀) := by
      intro u hu v hv
      have hu' : C'.part u = C'.part u₀ :=
        hcoarsen u u₀ (by rw [C.part_eq_of_mem hAB.1 hu, C.part_eq_of_mem hAB.1 hu₀])
      have hv' : C'.part v = C'.part v₀ :=
        hcoarsen v v₀ (by rw [C.part_eq_of_mem hAB.2 hv, C.part_eq_of_mem hAB.2 hv₀])
      rw [hu', hv']
    have hD0_eq : (D₀ ∩ (A ×ˢ B)).card = posEdgesBetween G A B := by
      rw [posEdgesBetween_eq_card_filter]
      congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_inter, Finset.mem_filter, hmemD0, Finset.mem_product, disagrees]
      constructor
      · rintro ⟨⟨_, hd⟩, hu, hv⟩
        have hneC : C.part u ≠ C.part v := by
          rw [C.part_eq_of_mem hAB.1 hu, C.part_eq_of_mem hAB.2 hv]; exact heq
        exact ⟨⟨hu, hv⟩, hd.2 hneC⟩
      · rintro ⟨⟨hu, hv⟩, hadj⟩
        have hne : u ≠ v := fun h ↦ Finset.disjoint_left.1 hdisj hu (h ▸ hv)
        have hneC : C.part u ≠ C.part v := by
          rw [C.part_eq_of_mem hAB.1 hu, C.part_eq_of_mem hAB.2 hv]; exact heq
        exact ⟨⟨hne, by simp [hadj, hneC]⟩, hu, hv⟩
    by_cases hmerged : C'.part u₀ = C'.part v₀
    · have hD1_eq : (D₁ ∩ (A ×ˢ B)).card = negEdgesBetween G A B := by
        rw [negEdgesBetween_eq_card_filter]
        congr 1
        ext ⟨u, v⟩
        simp only [Finset.mem_inter, Finset.mem_filter, hmemD1, Finset.mem_product, disagrees]
        constructor
        · rintro ⟨⟨hne, hd⟩, hu, hv⟩
          have hC'eq : C'.part u = C'.part v := (hsameC' u hu v hv).2 hmerged
          exact ⟨⟨hu, hv⟩, hne, fun hadj ↦ hd.1 hadj hC'eq⟩
        · rintro ⟨⟨hu, hv⟩, hne, hna⟩
          have hC'eq : C'.part u = C'.part v := (hsameC' u hu v hv).2 hmerged
          exact ⟨⟨hne, by simp [hna, hC'eq]⟩, hu, hv⟩
      rw [hD0_eq, hD1_eq]
      have hg := hgain A hAB.1 B hAB.2 heq
      unfold gain at hg
      omega
    · have hD1_eq : (D₁ ∩ (A ×ˢ B)).card = posEdgesBetween G A B := by
        rw [posEdgesBetween_eq_card_filter]
        congr 1
        ext ⟨u, v⟩
        simp only [Finset.mem_inter, Finset.mem_filter, hmemD1, Finset.mem_product, disagrees]
        constructor
        · rintro ⟨⟨_, hd⟩, hu, hv⟩
          have hC'ne : C'.part u ≠ C'.part v := by
            intro heq'; exact hmerged ((hsameC' u hu v hv).1 heq')
          exact ⟨⟨hu, hv⟩, hd.2 hC'ne⟩
        · rintro ⟨⟨hu, hv⟩, hadj⟩
          have hne : u ≠ v := fun h ↦ Finset.disjoint_left.1 hdisj hu (h ▸ hv)
          have hC'ne : C'.part u ≠ C'.part v := by
            intro heq'; exact hmerged ((hsameC' u hu v hv).1 heq')
          exact ⟨⟨hne, by simp [hadj, hC'ne]⟩, hu, hv⟩
      rw [hD0_eq, hD1_eq]

/-- Induced subgraph of `G : SimpleGraph (Fin n)` on the prefix `Fin t` (for `t ≤ n`). -/
@[expose]
public def prefixGraph {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) (ht : t ≤ n) :
    SimpleGraph (Fin t) where
  Adj u v := G.Adj (Fin.castLE ht u) (Fin.castLE ht v)
  symm := ⟨fun _ _ h ↦ (G.adj_comm _ _).1 h⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

/-- Adjacency in `prefixGraph` is just adjacency in `G` via `Fin.castLE`. -/
@[simp]
public theorem prefixGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) (ht : t ≤ n)
    (u v : Fin t) :
    (prefixGraph G t ht).Adj u v ↔ G.Adj (Fin.castLE ht u) (Fin.castLE ht v) :=
  Iff.rfl

/-- Taking a prefix of a prefix equals taking the shorter prefix directly. -/
public theorem prefixGraph_prefixGraph {n : ℕ} (G : SimpleGraph (Fin n)) {t₁ t₂ : ℕ}
    (h12 : t₁ ≤ t₂) (h2n : t₂ ≤ n) :
    prefixGraph (prefixGraph G t₂ h2n) t₁ h12 = prefixGraph G t₁ (h12.trans h2n) := by
  ext u v
  simp [prefixGraph]

/-- Prefix of length `n` equals `G` itself. -/
public theorem prefixGraph_self {n : ℕ} (G : SimpleGraph (Fin n)) :
    prefixGraph G n (le_refl n) = G := by
  ext u v
  simp [prefixGraph]

/-- A deterministic online hierarchical agglomerative clustering algorithm:
at each step `n`, it outputs a clustering of `Fin n` depending only on the induced subgraph on
`Fin n`, and never splits any pre-existing cluster when a new vertex arrives. -/
@[ext]
public structure DetOnlineAlg where
  /-- The clustering produced on any `n`-vertex input graph. -/
  run : ∀ (n : ℕ), SimpleGraph (Fin n) → Clustering n
  /-- Non-splitting condition: vertices in the same cluster at step `n` remain in the same cluster
  at step `n + 1`. -/
  no_split : ∀ {n : ℕ} (G : SimpleGraph (Fin (n + 1))) (u v : Fin n),
    (run n (prefixGraph G n (Nat.le_succ n))).part u =
      (run n (prefixGraph G n (Nat.le_succ n))).part v →
    (run (n + 1) G).part u.castSucc = (run (n + 1) G).part v.castSucc

/-- Multi-step non-splitting: if `u, v : Fin t` are in the same cluster at step `t ≤ n`, then they
remain in the same cluster at step `n`. -/
public theorem DetOnlineAlg.no_split_le (A : DetOnlineAlg) {t n : ℕ} (ht : t ≤ n)
    (G : SimpleGraph (Fin n)) (u v : Fin t)
    (h : (A.run t (prefixGraph G t ht)).part u = (A.run t (prefixGraph G t ht)).part v) :
    (A.run n G).part (Fin.castLE ht u) = (A.run n G).part (Fin.castLE ht v) := by
  induction n with
  | zero =>
    have ht0 : t = 0 := Nat.le_zero.1 ht
    subst ht0
    exact Fin.elim0 u
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le ht with rfl | hlt
    · simpa [prefixGraph_self] using h
    · have htm : t ≤ m := Nat.lt_succ_iff.1 hlt
      have hG' : prefixGraph (prefixGraph G m (Nat.le_succ m)) t htm = prefixGraph G t ht :=
        prefixGraph_prefixGraph G htm (Nat.le_succ m)
      have hstep := ih htm (prefixGraph G m (Nat.le_succ m)) (by simpa [hG'] using h)
      have hns := A.no_split G (Fin.castLE htm u) (Fin.castLE htm v) hstep
      simpa using hns

/-- A randomized online algorithm for correlation clustering, modeled as a discrete probability
distribution (`PMF`) over deterministic online algorithms. -/
@[ext]
public structure RandOnlineAlg where
  /-- The sample space of random coins. -/
  Coins : Type
  /-- The probability distribution over coin outcomes. -/
  dist : PMF Coins
  /-- The deterministic online algorithm executed for each coin outcome. -/
  alg : Coins → DetOnlineAlg

/-- Embed a deterministic online algorithm as a degenerate randomized online algorithm. -/
public noncomputable def DetOnlineAlg.toRand (A : DetOnlineAlg) : RandOnlineAlg where
  Coins := PUnit
  dist := PMF.pure PUnit.unit
  alg := fun _ ↦ A

/-- Expected `MaxAgree` profit of a randomized online algorithm `R` on input `G`. -/
public noncomputable def expectedProfit (R : RandOnlineAlg) {n : ℕ} (G : SimpleGraph (Fin n)) :
    ℝ :=
  ∑' ω : R.Coins, (R.dist ω).toReal * (profit G ((R.alg ω).run n G) : ℝ)

/-- Series formula for `expectedProfit`. -/
public theorem expectedProfit_eq_tsum (R : RandOnlineAlg) {n : ℕ} (G : SimpleGraph (Fin n)) :
    expectedProfit R G =
      ∑' ω : R.Coins, (R.dist ω).toReal * (profit G ((R.alg ω).run n G) : ℝ) := by
  rfl

/-- Expected `MinDisAgree` cost of a randomized online algorithm `R` on input `G`. -/
public noncomputable def expectedCost (R : RandOnlineAlg) {n : ℕ} (G : SimpleGraph (Fin n)) :
    ℝ :=
  ∑' ω : R.Coins, (R.dist ω).toReal * (cost G ((R.alg ω).run n G) : ℝ)

/-- Series formula for `expectedCost`. -/
public theorem expectedCost_eq_tsum (R : RandOnlineAlg) {n : ℕ} (G : SimpleGraph (Fin n)) :
    expectedCost R G =
      ∑' ω : R.Coins, (R.dist ω).toReal * (cost G ((R.alg ω).run n G) : ℝ) := by
  rfl

/-- Summability of `fun ω ↦ (p ω).toReal` for any `PMF`. -/
public theorem pmf_toReal_summable {α : Type*} (p : PMF α) :
    Summable (fun ω ↦ (p ω).toReal) := by
  have hne : ∑' ω, p ω ≠ ⊤ := p.tsum_coe_ne_top
  exact ENNReal.summable_toReal hne

/-- The real probabilities of a `PMF` sum to `1`. -/
public theorem pmf_tsum_toReal {α : Type*} (p : PMF α) :
    ∑' ω, (p ω).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun ω ↦ p.apply_ne_top ω), p.tsum_coe]
  simp

/-- Summability of a bounded nonnegative function weighted by a `PMF`. -/
public theorem pmf_mul_bounded_summable {α : Type*} (p : PMF α) (f : α → ℝ) {B : ℝ}
    (hf0 : ∀ ω, 0 ≤ f ω) (hfB : ∀ ω, f ω ≤ B) :
    Summable (fun ω ↦ (p ω).toReal * f ω) := by
  have hB : Summable (fun ω ↦ (p ω).toReal * B) := (pmf_toReal_summable p).mul_right B
  refine Summable.of_nonneg_of_le (fun ω ↦ mul_nonneg ENNReal.toReal_nonneg (hf0 ω)) ?_ hB
  intro ω
  exact mul_le_mul_of_nonneg_left (hfB ω) ENNReal.toReal_nonneg

/-- Summability of the profit series for `expectedProfit`. -/
public theorem summable_expectedProfit (R : RandOnlineAlg) {n : ℕ} (G : SimpleGraph (Fin n)) :
    Summable (fun ω ↦ (R.dist ω).toReal * (profit G ((R.alg ω).run n G) : ℝ)) :=
  pmf_mul_bounded_summable R.dist _
    (fun _ ↦ Nat.cast_nonneg _)
    (fun ω ↦ Nat.cast_le.2 (profit_le_choose_two G ((R.alg ω).run n G)))

/-- Summability of the cost series for `expectedCost`. -/
public theorem summable_expectedCost (R : RandOnlineAlg) {n : ℕ} (G : SimpleGraph (Fin n)) :
    Summable (fun ω ↦ (R.dist ω).toReal * (cost G ((R.alg ω).run n G) : ℝ)) :=
  pmf_mul_bounded_summable R.dist _
    (fun _ ↦ Nat.cast_nonneg _)
    (fun ω ↦ Nat.cast_le.2 (cost_le_choose_two G ((R.alg ω).run n G)))

/-- `expectedCost R G + expectedProfit R G = n.choose 2`. -/
public theorem expectedCost_add_expectedProfit (R : RandOnlineAlg) {n : ℕ}
    (G : SimpleGraph (Fin n)) :
    expectedCost R G + expectedProfit R G = (n.choose 2 : ℝ) := by
  unfold expectedCost expectedProfit
  rw [← (summable_expectedCost R G).tsum_add (summable_expectedProfit R G)]
  have hterm : ∀ ω,
      (R.dist ω).toReal * (cost G ((R.alg ω).run n G) : ℝ) +
      (R.dist ω).toReal * (profit G ((R.alg ω).run n G) : ℝ) =
      (R.dist ω).toReal * (n.choose 2 : ℝ) := by
    intro ω
    rw [← mul_add]
    have h := cost_add_profit G ((R.alg ω).run n G)
    norm_cast
    rw [h]
  simp_rw [hterm]
  rw [tsum_mul_right, pmf_tsum_toReal, one_mul]

/-- `expectedProfit` of a deterministic algorithm equals its deterministic `profit`. -/
public theorem expectedProfit_toRand (A : DetOnlineAlg) {n : ℕ} (G : SimpleGraph (Fin n)) :
    expectedProfit A.toRand G = (profit G (A.run n G) : ℝ) := by
  unfold expectedProfit DetOnlineAlg.toRand
  simp

/-- `expectedCost` of a deterministic algorithm equals its deterministic `cost`. -/
public theorem expectedCost_toRand (A : DetOnlineAlg) {n : ℕ} (G : SimpleGraph (Fin n)) :
    expectedCost A.toRand G = (cost G (A.run n G) : ℝ) := by
  unfold expectedCost DetOnlineAlg.toRand
  simp

/-- A deterministic online algorithm `A` is `c`-competitive for `MaxAgree` if on every instance `G`,
`profit G (A.run n G) ≥ c * optProfit G`. -/
public def IsDetCompetitiveMax (A : DetOnlineAlg) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (profit G (A.run n G) : ℝ) ≥ c * (optProfit G : ℝ)

/-- Characterization of `IsDetCompetitiveMax`. -/
public theorem isDetCompetitiveMax_iff (A : DetOnlineAlg) (c : ℝ) :
    IsDetCompetitiveMax A c ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (profit G (A.run n G) : ℝ) ≥ c * (optProfit G : ℝ) :=
  Iff.rfl

/-- A randomized online algorithm `R` is `c`-competitive for `MaxAgree` if on every instance `G`,
`expectedProfit R G ≥ c * optProfit G`. -/
public def IsCompetitiveMax (R : RandOnlineAlg) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), expectedProfit R G ≥ c * (optProfit G : ℝ)

/-- Characterization of `IsCompetitiveMax`. -/
public theorem isCompetitiveMax_iff (R : RandOnlineAlg) (c : ℝ) :
    IsCompetitiveMax R c ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), expectedProfit R G ≥ c * (optProfit G : ℝ) :=
  Iff.rfl

/-- A deterministic online algorithm `A` is `c`-competitive (as a function of `n`) for `MinDisAgree`
if on every `n`-vertex instance `G`, `cost G (A.run n G) ≤ c n * optCost G`. -/
public def IsDetCompetitiveMin (A : DetOnlineAlg) (c : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (cost G (A.run n G) : ℝ) ≤ c n * (optCost G : ℝ)

/-- Characterization of `IsDetCompetitiveMin`. -/
public theorem isDetCompetitiveMin_iff (A : DetOnlineAlg) (c : ℕ → ℝ) :
    IsDetCompetitiveMin A c ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (cost G (A.run n G) : ℝ) ≤ c n * (optCost G : ℝ) :=
  Iff.rfl

/-- A randomized online algorithm `R` is `c`-competitive (as a function of `n`) for `MinDisAgree`
if on every `n`-vertex instance `G`, `expectedCost R G ≤ c n * optCost G`. -/
public def IsCompetitiveMin (R : RandOnlineAlg) (c : ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), expectedCost R G ≤ c n * (optCost G : ℝ)

/-- Characterization of `IsCompetitiveMin`. -/
public theorem isCompetitiveMin_iff (R : RandOnlineAlg) (c : ℕ → ℝ) :
    IsCompetitiveMin R c ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), expectedCost R G ≤ c n * (optCost G : ℝ) :=
  Iff.rfl

/-- General cost-difference bound via a partial map `φ : Finset (Fin n) → Finset (Fin n)`
from clusters of `W'` to clusters of `W` (or `∅`) that is injective on non-empty images:
every edge classified differently by `W'` and `W` is incident to `⋃_{W'ᵢ ∈ W'} (W'ᵢ \ φ(W'ᵢ))`.
This simultaneously yields Lemma `lemma:greedy_WW'` (for injections) and step (2.3) in the proof of
Lemma `lemma:delta_cost` (where some extensions `Cᵢ'` may be empty). -/
public theorem cost_diff_le_of_partial_injection {n : ℕ} (G : SimpleGraph (Fin n))
    (W W' : Clustering n) (φ : Finset (Fin n) → Finset (Fin n))
    (hmem : ∀ A ∈ W'.parts, φ A = ∅ ∨ φ A ∈ W.parts)
    (hinj : ∀ A ∈ W'.parts, ∀ B ∈ W'.parts, φ A ≠ ∅ → φ A = φ B → A = B) :
    (cost G W' : ℤ) - (cost G W : ℤ) ≤
      (n : ℤ) * (∑ A ∈ W'.parts, (A \ φ A).card : ℕ) ∧
    (cost G W : ℤ) - (cost G W' : ℤ) ≤
      (n : ℤ) * (∑ A ∈ W'.parts, (A \ φ A).card : ℕ) := by
  classical
  let X : Finset (Fin n) := W'.parts.biUnion (fun A ↦ A \ φ A)
  have hXcard : X.card = ∑ A ∈ W'.parts, (A \ φ A).card := by
    refine Finset.card_biUnion ?_
    intro A hA B hB hne
    exact (W'.disjoint hA hB hne).mono Finset.sdiff_subset Finset.sdiff_subset
  let E_diff := (orderedPairs n).filter
    (fun p ↦ ¬ (W'.part p.1 = W'.part p.2 ↔ W.part p.1 = W.part p.2))
  have hsub : E_diff ⊆ (orderedPairs n).filter (fun p ↦ p.1 ∈ X ∨ p.2 ∈ X) := by
    intro ⟨u, v⟩ hp
    dsimp only [E_diff] at hp
    simp only [Finset.mem_filter, mem_orderedPairs] at hp ⊢
    refine ⟨hp.1, ?_⟩
    by_cases hW' : W'.part u = W'.part v
    · have hW : W.part u ≠ W.part v := by tauto
      let A := W'.part u
      have hA : A ∈ W'.parts := W'.part_mem.2 (Finset.mem_univ u)
      have huA : u ∈ A := W'.mem_part_self.2 (Finset.mem_univ u)
      have hvA : v ∈ A := by
        change v ∈ W'.part u
        rw [hW']
        exact W'.mem_part_self.2 (Finset.mem_univ v)
      rcases hmem A hA with hφ0 | hφW
      · left
        exact Finset.mem_biUnion.2 ⟨A, hA, Finset.mem_sdiff.2 ⟨huA, by simp [hφ0]⟩⟩
      · by_cases huφ : u ∈ φ A
        · right
          have hvφ : v ∉ φ A := by
            intro hvφ
            have huW := W.part_eq_of_mem hφW huφ
            have hvW := W.part_eq_of_mem hφW hvφ
            exact hW (huW.trans hvW.symm)
          exact Finset.mem_biUnion.2 ⟨A, hA, Finset.mem_sdiff.2 ⟨hvA, hvφ⟩⟩
        · left
          exact Finset.mem_biUnion.2 ⟨A, hA, Finset.mem_sdiff.2 ⟨huA, huφ⟩⟩
    · have hW : W.part u = W.part v := by tauto
      let A := W'.part u
      let B := W'.part v
      have hA : A ∈ W'.parts := W'.part_mem.2 (Finset.mem_univ u)
      have hB : B ∈ W'.parts := W'.part_mem.2 (Finset.mem_univ v)
      have huA : u ∈ A := W'.mem_part_self.2 (Finset.mem_univ u)
      have hvB : v ∈ B := W'.mem_part_self.2 (Finset.mem_univ v)
      have hAB : A ≠ B := hW'
      by_cases huφ : u ∈ φ A
      · have hφA_ne : φ A ≠ ∅ := Finset.nonempty_iff_ne_empty.1 ⟨u, huφ⟩
        have hφA_W : φ A ∈ W.parts := (hmem A hA).resolve_left hφA_ne
        have hφA_eq : W.part u = φ A := W.part_eq_of_mem hφA_W huφ
        right
        have hvφ : v ∉ φ B := by
          intro hvφ
          have hφB_ne : φ B ≠ ∅ := Finset.nonempty_iff_ne_empty.1 ⟨v, hvφ⟩
          have hφB_W : φ B ∈ W.parts := (hmem B hB).resolve_left hφB_ne
          have hφB_eq : W.part v = φ B := W.part_eq_of_mem hφB_W hvφ
          have hφeq : φ A = φ B := hφA_eq.symm.trans (hW.trans hφB_eq)
          exact hAB (hinj A hA B hB hφA_ne hφeq)
        exact Finset.mem_biUnion.2 ⟨B, hB, Finset.mem_sdiff.2 ⟨hvB, hvφ⟩⟩
      · left
        exact Finset.mem_biUnion.2 ⟨A, hA, Finset.mem_sdiff.2 ⟨huA, huφ⟩⟩
  have hcard_inc :
      ((orderedPairs n).filter (fun p ↦ p.1 ∈ X ∨ p.2 ∈ X)).card ≤ n * X.card := by
    have hmap : ((orderedPairs n).filter (fun p ↦ p.1 ∈ X ∨ p.2 ∈ X)).card ≤
        (X ×ˢ (Finset.univ : Finset (Fin n))).card := by
      refine Finset.card_le_card_of_injOn
        (fun p ↦ if p.1 ∈ X then (p.1, p.2) else (p.2, p.1)) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, mem_orderedPairs] at hp
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
        by_cases h1 : p.1 ∈ X
        · simp [h1]
        · have h2 : p.2 ∈ X := hp.2.resolve_left h1
          simp [h1, h2]
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, mem_orderedPairs] at hp₁ hp₂
        by_cases h1 : p₁.1 ∈ X <;> by_cases h2 : p₂.1 ∈ X
        · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
          exact Prod.ext heq.1 heq.2
        · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
          have hlt1 : p₁.1 < p₁.2 := hp₁.1
          have hlt2 : p₂.1 < p₂.2 := hp₂.1
          rw [heq.1, heq.2] at hlt1
          exact (lt_asymm hlt1 hlt2).elim
        · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
          have hlt1 : p₁.1 < p₁.2 := hp₁.1
          have hlt2 : p₂.1 < p₂.2 := hp₂.1
          rw [← heq.1, ← heq.2] at hlt2
          exact (lt_asymm hlt1 hlt2).elim
        · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq
          exact Prod.ext heq.2 heq.1
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at hmap
    exact hmap
  have hEdiff : E_diff.card ≤ n * ∑ A ∈ W'.parts, (A \ φ A).card := by
    calc E_diff.card
        ≤ ((orderedPairs n).filter (fun p ↦ p.1 ∈ X ∨ p.2 ∈ X)).card :=
          Finset.card_le_card hsub
      _ ≤ n * X.card := hcard_inc
      _ = n * ∑ A ∈ W'.parts, (A \ φ A).card := by rw [hXcard]
  have hmemEdiff : ∀ p : Fin n × Fin n,
      p ∈ E_diff ↔ p.1 < p.2 ∧ ¬ (W'.part p.1 = W'.part p.2 ↔ W.part p.1 = W.part p.2) :=
    fun p ↦ by simp [E_diff]
  have h1 : cost G W' ≤ cost G W + E_diff.card := by
    rw [cost_eq_card_filter, cost_eq_card_filter]
    have hsub1 : (orderedPairs n).filter (fun p ↦ disagrees G W' p.1 p.2) ⊆
        (orderedPairs n).filter (fun p ↦ disagrees G W p.1 p.2) ∪ E_diff := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, mem_orderedPairs, hmemEdiff] at hp ⊢
      simp only [disagrees] at hp ⊢
      by_cases hsame : W'.part p.1 = W'.part p.2 ↔ W.part p.1 = W.part p.2
      · left; exact ⟨hp.1, by tauto⟩
      · right; exact ⟨hp.1, hsame⟩
    calc ((orderedPairs n).filter (fun p ↦ disagrees G W' p.1 p.2)).card
        ≤ ((orderedPairs n).filter (fun p ↦ disagrees G W p.1 p.2) ∪ E_diff).card :=
          Finset.card_le_card hsub1
      _ ≤ _ := Finset.card_union_le _ _
  have h2 : cost G W ≤ cost G W' + E_diff.card := by
    rw [cost_eq_card_filter, cost_eq_card_filter]
    have hsub2 : (orderedPairs n).filter (fun p ↦ disagrees G W p.1 p.2) ⊆
        (orderedPairs n).filter (fun p ↦ disagrees G W' p.1 p.2) ∪ E_diff := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, mem_orderedPairs, hmemEdiff] at hp ⊢
      simp only [disagrees] at hp ⊢
      by_cases hsame : W'.part p.1 = W'.part p.2 ↔ W.part p.1 = W.part p.2
      · left; exact ⟨hp.1, by tauto⟩
      · right; exact ⟨hp.1, hsame⟩
    calc ((orderedPairs n).filter (fun p ↦ disagrees G W p.1 p.2)).card
        ≤ ((orderedPairs n).filter (fun p ↦ disagrees G W' p.1 p.2) ∪ E_diff).card :=
          Finset.card_le_card hsub2
      _ ≤ _ := Finset.card_union_le _ _
  constructor <;> omega

/-- **Lemma `lemma:greedy_WW'`** (`main.tex:681-686`):
If there is an injection `φ : W'.parts → W.parts`, then
`cost G W' - cost G W ≤ n * ∑ A ∈ W'.parts, |A \ φ(A)|`. -/
public theorem lemma_greedy_WW' {n : ℕ} (G : SimpleGraph (Fin n))
    (W W' : Clustering n) (φ : Finset (Fin n) → Finset (Fin n))
    (hmem : ∀ A ∈ W'.parts, φ A ∈ W.parts)
    (hinj : Set.InjOn φ (W'.parts : Set (Finset (Fin n)))) :
    (cost G W' : ℤ) - (cost G W : ℤ) ≤
      (n : ℤ) * (∑ A ∈ W'.parts, (A \ φ A).card : ℕ) :=
  (cost_diff_le_of_partial_injection G W W' φ
    (fun A hA ↦ Or.inr (hmem A hA))
    (fun _ hA _ hB _ hEq ↦ hinj hA hB hEq)).1

/-- Splitting all clusters of `C` not in a kept subset `K ⊆ C.parts` into singletons. -/
public noncomputable def splitExcept {n : ℕ} (C : Clustering n)
    (K : Finset (Finset (Fin n))) : Clustering n :=
  clusteringOfLabel (fun v ↦ if C.part v ∈ K then Sum.inl (C.part v) else Sum.inr v)

/-- Two vertices share a cluster in `splitExcept C K` iff they are identical or share a cluster in
`K`. -/
public theorem part_splitExcept_eq_iff {n : ℕ} (C : Clustering n)
    (K : Finset (Finset (Fin n))) (u v : Fin n) :
    (splitExcept C K).part u = (splitExcept C K).part v ↔
      u = v ∨ (C.part u = C.part v ∧ C.part u ∈ K) := by
  rw [splitExcept, part_clusteringOfLabel_eq_iff]
  by_cases hu : C.part u ∈ K <;> by_cases hv : C.part v ∈ K
  · simp only [hu, hv, ↓reduceIte, Sum.inl.injEq, and_true]
    constructor
    · intro h; exact Or.inr h
    · rintro (rfl | h) <;> [rfl; exact h]
  · simp only [hu, hv, ↓reduceIte, reduceCtorEq, false_iff, not_or, not_and]
    refine ⟨fun h ↦ hv (h ▸ hu), fun h _ ↦ hv (h ▸ hu)⟩
  · simp only [hu, hv, ↓reduceIte, reduceCtorEq, false_iff, not_or, not_and]
    refine ⟨fun h ↦ hu (h.symm ▸ hv), fun _ h ↦ h.elim⟩
  · simp [hu, hv]

/-- **Splitting cost bound (general version of `lemma:cost_of_splitting`)**:
Splitting all clusters of `C` not in `K` into singletons increases `cost` by at most
`c * n ^ 2 / 2` whenever every split cluster `A ∈ C.parts \ K` has `(A.card : ℝ) ≤ c * n`. -/
public theorem cost_splitExcept_le {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    (K : Finset (Finset (Fin n))) {c : ℝ} (hc : 0 ≤ c)
    (hsmall : ∀ A ∈ C.parts, A ∉ K → (A.card : ℝ) ≤ c * (n : ℝ)) :
    (cost G (splitExcept C K) : ℝ) ≤ (cost G C : ℝ) + c * (n : ℝ) ^ 2 / 2 := by
  classical
  let Split := C.parts.filter (fun A ↦ A ∉ K)
  let NewErr := (orderedPairs n).filter
    (fun p ↦ disagrees G (splitExcept C K) p.1 p.2 ∧ ¬ disagrees G C p.1 p.2)
  have hcost_le : cost G (splitExcept C K) ≤ cost G C + NewErr.card := by
    rw [cost_eq_card_filter, cost_eq_card_filter]
    have hsub : (orderedPairs n).filter (fun p ↦ disagrees G (splitExcept C K) p.1 p.2) ⊆
        (orderedPairs n).filter (fun p ↦ disagrees G C p.1 p.2) ∪ NewErr := by
      intro p hp
      dsimp only [NewErr]
      simp only [Finset.mem_union, Finset.mem_filter, mem_orderedPairs] at hp ⊢
      by_cases hC : disagrees G C p.1 p.2
      · left; exact ⟨hp.1, hC⟩
      · right; exact ⟨hp.1, hp.2, hC⟩
    calc ((orderedPairs n).filter (fun p ↦ disagrees G (splitExcept C K) p.1 p.2)).card
        ≤ ((orderedPairs n).filter (fun p ↦ disagrees G C p.1 p.2) ∪ NewErr).card :=
          Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
  have hNewSub : NewErr ⊆ Split.biUnion (fun A ↦ (A ×ˢ A).filter (fun p ↦ p.1 < p.2)) := by
    intro ⟨u, v⟩ hp
    dsimp only [NewErr, Split] at hp ⊢
    simp only [Finset.mem_filter, mem_orderedPairs, Finset.mem_biUnion, Finset.mem_product] at hp ⊢
    have hne : u ≠ v := ne_of_lt hp.1
    have hCeq : C.part u = C.part v := by
      by_contra hCne
      have hSne : (splitExcept C K).part u ≠ (splitExcept C K).part v := by
        intro hSeq
        have hiff := (part_splitExcept_eq_iff C K u v).1 hSeq
        tauto
      have h1 := hp.2.1
      have h2 := hp.2.2
      simp only [disagrees] at h1 h2
      tauto
    have hnotK : C.part u ∉ K := by
      intro huK
      have hSeq : (splitExcept C K).part u = (splitExcept C K).part v :=
        (part_splitExcept_eq_iff C K u v).2 (Or.inr ⟨hCeq, huK⟩)
      have h1 := hp.2.1
      have h2 := hp.2.2
      simp only [disagrees] at h1 h2
      tauto
    refine ⟨C.part u, ⟨C.part_mem.2 (Finset.mem_univ u), hnotK⟩,
      ⟨C.mem_part_self.2 (Finset.mem_univ u), hCeq ▸ C.mem_part_self.2 (Finset.mem_univ v)⟩, hp.1⟩
  have hpair_card : ∀ A : Finset (Fin n),
      2 * ((A ×ˢ A).filter (fun p ↦ p.1 < p.2)).card ≤ A.card * A.card := by
    intro A
    let L := (A ×ˢ A).filter (fun p ↦ p.1 < p.2)
    let R := (A ×ˢ A).filter (fun p ↦ p.2 < p.1)
    have hLR : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      dsimp only [L, R] at hp1 hp2
      simp only [Finset.mem_filter] at hp1 hp2
      exact lt_asymm hp1.2 hp2.2
    have hRcard : R.card = L.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        dsimp only [L, R] at hp ⊢
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        dsimp only [L, R] at hp ⊢
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    have hunion : L ∪ R ⊆ A ×ˢ A :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hLR, hRcard, Finset.card_product] at hle
    change 2 * L.card ≤ A.card * A.card
    omega
  have hNewCard : 2 * (NewErr.card : ℝ) ≤ c * (n : ℝ) ^ 2 := by
    have h1 : NewErr.card ≤ ∑ A ∈ Split, ((A ×ˢ A).filter (fun p ↦ p.1 < p.2)).card :=
      (Finset.card_le_card hNewSub).trans Finset.card_biUnion_le
    have h2 : 2 * NewErr.card ≤ ∑ A ∈ Split, A.card * A.card := by
      calc 2 * NewErr.card
          ≤ 2 * ∑ A ∈ Split, ((A ×ˢ A).filter (fun p ↦ p.1 < p.2)).card :=
            Nat.mul_le_mul_left 2 h1
        _ = ∑ A ∈ Split, 2 * ((A ×ˢ A).filter (fun p ↦ p.1 < p.2)).card := Finset.mul_sum ..
        _ ≤ ∑ A ∈ Split, A.card * A.card := Finset.sum_le_sum fun A _ ↦ hpair_card A
    have hsum_le_n : ∑ A ∈ Split, A.card ≤ n := by
      have hsub_parts : Split ⊆ C.parts := Finset.filter_subset _ _
      calc ∑ A ∈ Split, A.card
          ≤ ∑ A ∈ C.parts, A.card := Finset.sum_le_sum_of_subset hsub_parts
        _ = (Finset.univ : Finset (Fin n)).card := C.sum_card_parts
        _ = n := Fintype.card_fin n
    have h2r : 2 * (NewErr.card : ℝ) ≤ ∑ A ∈ Split, (A.card : ℝ) * (A.card : ℝ) := by
      exact_mod_cast h2
    calc 2 * (NewErr.card : ℝ)
        ≤ ∑ A ∈ Split, (A.card : ℝ) * (A.card : ℝ) := h2r
      _ ≤ ∑ A ∈ Split, (c * (n : ℝ)) * (A.card : ℝ) := by
          refine Finset.sum_le_sum fun A hA ↦ ?_
          dsimp only [Split] at hA
          rw [Finset.mem_filter] at hA
          exact mul_le_mul_of_nonneg_right (hsmall A hA.1 hA.2) (Nat.cast_nonneg _)
      _ = (c * (n : ℝ)) * ∑ A ∈ Split, (A.card : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ (c * (n : ℝ)) * (n : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc (Nat.cast_nonneg _))
          exact_mod_cast hsum_le_n
      _ = c * (n : ℝ) ^ 2 := by ring
  have hcost_r : (cost G (splitExcept C K) : ℝ) ≤ (cost G C : ℝ) + (NewErr.card : ℝ) := by
    exact_mod_cast hcost_le
  linarith

/-- The clustering obtained from `C` by splitting all clusters of size `< c * n` into
singletons. -/
public noncomputable def splitSmallClusters {n : ℕ} (C : Clustering n) (c : ℝ) : Clustering n := by
  classical
  exact splitExcept C (C.parts.filter (fun A ↦ c * (n : ℝ) ≤ (A.card : ℝ)))

/-- **Lemma `lemma:cost_of_splitting`** (`main.tex:375-380`, citing Lemma 14 of Bansal et al. 2004):
For any `0 < c` and clustering `C`, splitting all clusters of `C` of size less than `c * n`
into singletons produces a clustering `splitSmallClusters C c` whose cost exceeds `cost G C` by at
most `c * n ^ 2 / 2`. -/
public theorem lemma_cost_of_splitting {n : ℕ} (G : SimpleGraph (Fin n)) (C : Clustering n)
    {c : ℝ} (hc0 : 0 < c) :
    (cost G (splitSmallClusters C c) : ℝ) ≤ (cost G C : ℝ) + c * (n : ℝ) ^ 2 / 2 := by
  classical
  unfold splitSmallClusters
  refine cost_splitExcept_le G C _ (le_of_lt hc0) fun A hA hnot ↦ ?_
  simp only [Finset.mem_filter, not_and, not_le] at hnot
  exact le_of_lt (hnot hA)

end Papers.arxiv_1001_0920
