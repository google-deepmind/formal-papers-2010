module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelio Alves, Yi-Kuo Yu, "Combining
   independent, arbitrarily weighted P-values: a new solution to an old problem using a novel
   expansion with controllable accuracy", arXiv:1011.6627, https://arxiv.org/abs/1011.6627.
   Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1011_6627.Clustering

import Mathlib.Data.List.SplitBy
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational-to-Real Clustering Naturality and Worked Clustering Examples

This module establishes naturality of the hierarchical clustering protocol under rational-to-real
casts and formalizes the worked `M = 8` clustering example from Section 5 (for both radii
`η = 0.005` and `η = 0.05`) as well as the five-weight symmetric clustering from Section 6
Example (c) together with odd-order moment vanishing.

## Main declarations

* `hierarchicalClusterStep_map_ratCast`, `initialInvWeightClusters_map_ratCast`,
  `hierarchicalCluster_map_ratCast`: rational-to-real cast naturality for hierarchical clustering.
* `paperExample8InvWeights`, `paperExample8InvWeights_sum`,
  `hierarchicalCluster_paperExample8InvWeights_fine`,
  `map_length_hierarchicalCluster_paperExample8InvWeights_fine`,
  `map_clusterCenter_hierarchicalCluster_paperExample8InvWeights_fine`: the `M = 8` worked
  example at `η = 0.005`.
* `paperExample8InvWeights_coarse_step_one`, `paperExample8InvWeights_coarse_step_two`,
  `paperExample8InvWeights_coarse_step_three`,
  `hierarchicalCluster_paperExample8InvWeights_coarse`,
  `map_length_hierarchicalCluster_paperExample8InvWeights_coarse`,
  `map_clusterCenter_hierarchicalCluster_paperExample8InvWeights_coarse`,
  `deviations_hierarchicalCluster_paperExample8InvWeights_coarse`: intermediate merge steps, final
  clusters, centers, and within-cluster deviations at `η = 0.05`.
* `hierarchicalCluster_example_c`, `map_clusterCenter_hierarchicalCluster_example_c`,
  `clusterMomentY_odd_example_c_eq_zero`: five-weight clustering at `η = 0.1` and vanishing of all
  odd-order deviation moments `Y_{k;g}`.

## Source correspondence

Anchored to `Stat_corr_arXiv.tex` (`arXiv:1011.6627`):

* Section 5, worked `M = 8` clustering example (lines 442–484): `paperExample8InvWeights`,
  `hierarchicalCluster_paperExample8InvWeights_fine`, `paperExample8InvWeights_coarse_step_one`,
  `paperExample8InvWeights_coarse_step_two`, `paperExample8InvWeights_coarse_step_three`,
  `hierarchicalCluster_paperExample8InvWeights_coarse`, and
  `deviations_hierarchicalCluster_paperExample8InvWeights_coarse`.
* Section 6, Example (c) clusters and zero odd moments (lines 669 & 684–703):
  `hierarchicalCluster_example_c`, `map_clusterCenter_hierarchicalCluster_example_c`, and
  `clusterMomentY_odd_example_c_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_1011_6627

/-! ### 1. Strictly monotone field-homomorphism naturality and `ℚ → ℝ` lifting -/

section MapNaturality

variable {𝕜₁ 𝕜₂ : Type*} [Field 𝕜₁] [LinearOrder 𝕜₁] [IsStrictOrderedRing 𝕜₁]
  [Field 𝕜₂] [LinearOrder 𝕜₂] [IsStrictOrderedRing 𝕜₂]

omit [LinearOrder 𝕜₁] [IsStrictOrderedRing 𝕜₁] [LinearOrder 𝕜₂] [IsStrictOrderedRing 𝕜₂] in
private lemma clusterCenter_map_ringHom (f : 𝕜₁ →+* 𝕜₂) (c : List 𝕜₁) :
    clusterCenter (c.map f) = f (clusterCenter c) := by
  simp [clusterCenter_def, map_list_sum]

omit [Field 𝕜₁] [IsStrictOrderedRing 𝕜₁] [Field 𝕜₂] [IsStrictOrderedRing 𝕜₂] in
private lemma pairwise_le_mergeSort {α : Type*} [LinearOrder α] (rs : List α) :
    (rs.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort (le := fun a b ↦ decide (a ≤ b))
    (fun _ _ _ hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b ↦ by rcases le_total a b with h | h <;> simp [h])
    rs
  |>.imp (fun h ↦ of_decide_eq_true h)

omit [Field 𝕜₁] [IsStrictOrderedRing 𝕜₁] [Field 𝕜₂] [IsStrictOrderedRing 𝕜₂] in
private lemma mergeSort_map_of_strictMono {f : 𝕜₁ → 𝕜₂} (hf : StrictMono f) (rs : List 𝕜₁) :
    (rs.map f).mergeSort (· ≤ ·) = (rs.mergeSort (· ≤ ·)).map f := by
  have hsort₁ : ((rs.map f).mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
    pairwise_le_mergeSort (rs.map f)
  have hsort₂ : ((rs.mergeSort (· ≤ ·)).map f).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr ((pairwise_le_mergeSort rs).imp (fun h ↦ hf.monotone h))
  have hperm : ((rs.map f).mergeSort (· ≤ ·)).Perm ((rs.mergeSort (· ≤ ·)).map f) :=
    (List.mergeSort_perm (rs.map f) _).trans ((List.mergeSort_perm rs _).symm.map f)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂) hsort₁ hsort₂

private lemma flatten_map_map {α β : Type*} (f : α → β) :
    ∀ (gs : List (List α)), (gs.map (List.map f)).flatten = gs.flatten.map f
  | [] => rfl
  | g :: gs => by
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append,
      flatten_map_map f gs]

omit [Field 𝕜₁] [IsStrictOrderedRing 𝕜₁] [Field 𝕜₂] [IsStrictOrderedRing 𝕜₂] in
private lemma splitBy_beq_map_of_injective {f : 𝕜₁ → 𝕜₂} (hf : Function.Injective f)
    (l : List 𝕜₁) :
    (l.map f).splitBy (fun a b ↦ decide (a = b)) =
      (l.splitBy (fun a b ↦ decide (a = b))).map (List.map f) := by
  set gs := l.splitBy (fun a b ↦ decide (a = b))
  rw [List.splitBy_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [flatten_map_map, List.flatten_splitBy]
  · intro hnil
    rw [List.mem_map] at hnil
    rcases hnil with ⟨c, hc, hmap⟩
    rw [List.map_eq_nil_iff] at hmap
    exact List.nil_notMem_splitBy _ l (hmap ▸ hc)
  · intro m' hm'
    rw [List.mem_map] at hm'
    rcases hm' with ⟨m, hm, rfl⟩
    rw [List.isChain_map]
    exact (List.isChain_of_mem_splitBy hm).imp fun a b h ↦
      decide_eq_true (congrArg f (of_decide_eq_true h))
  · rw [List.isChain_map]
    refine (List.isChain_getLast_head_splitBy _ l).imp fun a b h ↦ ?_
    rcases h with ⟨ha, hb, hfalse⟩
    refine ⟨List.map_eq_nil_iff.not.mpr ha, List.map_eq_nil_iff.not.mpr hb, ?_⟩
    rw [List.getLast_map, List.head_map, decide_eq_false_iff_not]
    intro heq
    have hab : a.getLast ha = b.head hb := hf heq
    exact Bool.false_ne_true (hfalse.symm.trans (decide_eq_true hab))

omit [Field 𝕜₁] [IsStrictOrderedRing 𝕜₁] [Field 𝕜₂] [IsStrictOrderedRing 𝕜₂] in
private lemma initialInvWeightClusters_map_of_strictMono {f : 𝕜₁ → 𝕜₂} (hf : StrictMono f)
    (rs : List 𝕜₁) :
    initialInvWeightClusters (rs.map f) = (initialInvWeightClusters rs).map (List.map f) := by
  rw [initialInvWeightClusters_def, initialInvWeightClusters_def,
    mergeSort_map_of_strictMono hf, splitBy_beq_map_of_injective hf.injective]

omit [IsStrictOrderedRing 𝕜₁] [IsStrictOrderedRing 𝕜₂] in
private lemma hierarchicalClusterStep_map_of_strictMono (f : 𝕜₁ →+* 𝕜₂) (hf : StrictMono f)
    (η : 𝕜₁) (cs : List (List 𝕜₁)) :
    hierarchicalClusterStep (f η) (cs.map (List.map f)) =
      (hierarchicalClusterStep η cs).map (List.map f) := by
  rcases cs with _ | ⟨c₀, _ | ⟨c₁, rest⟩⟩
  · rfl
  · rfl
  · have hlen_rest : (rest.map (List.map f)).length = rest.length := List.length_map _
    let gap₁ : Fin (rest.length + 1) → 𝕜₁ :=
      fun i ↦ clusterCenter (c₁ :: rest)[i] - clusterCenter (c₀ :: c₁ :: rest)[i.castSucc]
    let gap₂ : Fin ((rest.map (List.map f)).length + 1) → 𝕜₂ :=
      fun i ↦ clusterCenter (c₁.map f :: rest.map (List.map f))[i] -
        clusterCenter (c₀.map f :: c₁.map f :: rest.map (List.map f))[i.castSucc]
    have hget₁ : ∀ j : Fin (rest.length + 1),
        (c₁.map f :: rest.map (List.map f))[Fin.cast (congrArg (· + 1) hlen_rest.symm) j] =
          (c₁ :: rest)[j].map f := by
      intro j
      change ((c₁ :: rest).map (List.map f))[j.val]'_ = ((c₁ :: rest)[j.val]'_).map f
      exact List.getElem_map _
    have hget₂ : ∀ j : Fin (rest.length + 1),
        (c₀.map f :: c₁.map f :: rest.map (List.map f))[
          (Fin.cast (congrArg (· + 1) hlen_rest.symm) j).castSucc] =
          (c₀ :: c₁ :: rest)[j.castSucc].map f := by
      intro j
      change ((c₀ :: c₁ :: rest).map (List.map f))[j.val]'_ =
        ((c₀ :: c₁ :: rest)[j.val]'_).map f
      exact List.getElem_map _
    have hgap : ∀ j : Fin (rest.length + 1),
        gap₂ (Fin.cast (congrArg (· + 1) hlen_rest.symm) j) = f (gap₁ j) := by
      intro j
      simp only [gap₁, gap₂, hget₁, hget₂, clusterCenter_map_ringHom, map_sub]
    have hcast_fin : ∀ (l : List (Fin (rest.length + 1))) (init : Fin (rest.length + 1)),
        (l.map (Fin.cast (congrArg (· + 1) hlen_rest.symm))).foldl
          (fun b i ↦ if gap₂ i < gap₂ b then i else b)
          (Fin.cast (congrArg (· + 1) hlen_rest.symm) init) =
        Fin.cast (congrArg (· + 1) hlen_rest.symm)
          (l.foldl (fun b i ↦ if gap₁ i < gap₁ b then i else b) init) := by
      intro l
      induction l with
      | nil => intro init; rfl
      | cons a l ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, hgap, hf.lt_iff_lt]
        split_ifs <;> exact ih _
    have hfinRange :
        List.finRange ((rest.map (List.map f)).length + 1) =
          (List.finRange (rest.length + 1)).map (Fin.cast (congrArg (· + 1) hlen_rest.symm)) := by
      refine List.ext_getElem (by simp [hlen_rest]) fun k hk₁ hk₂ ↦ ?_
      ext
      simp
    let best₁ : Fin (rest.length + 1) :=
      (List.finRange (rest.length + 1)).foldl
        (fun b i ↦ if gap₁ i < gap₁ b then i else b) 0
    let best₂ : Fin ((rest.map (List.map f)).length + 1) :=
      (List.finRange ((rest.map (List.map f)).length + 1)).foldl
        (fun b i ↦ if gap₂ i < gap₂ b then i else b) 0
    have hbest₂ : best₂ = Fin.cast (congrArg (· + 1) hlen_rest.symm) best₁ := by
      change (List.finRange ((rest.map (List.map f)).length + 1)).foldl _ 0 = _
      rw [hfinRange]
      exact hcast_fin (List.finRange (rest.length + 1)) 0
    change
      (if gap₂ best₂ ≤ f η then
        (c₀.map f :: c₁.map f :: rest.map (List.map f)).take best₂.val ++
          ((c₀.map f :: c₁.map f :: rest.map (List.map f))[best₂.castSucc] ++
            (c₁.map f :: rest.map (List.map f))[best₂]) ::
            (rest.map (List.map f)).drop best₂.val
      else
        c₀.map f :: c₁.map f :: rest.map (List.map f)) =
      List.map (List.map f)
        (if gap₁ best₁ ≤ η then
          (c₀ :: c₁ :: rest).take best₁.val ++
            ((c₀ :: c₁ :: rest)[best₁.castSucc] ++ (c₁ :: rest)[best₁]) :: rest.drop best₁.val
        else
          c₀ :: c₁ :: rest)
    rw [hbest₂, hgap best₁]
    simp only [hf.le_iff_le]
    split_ifs
    · rw [hget₁ best₁, hget₂ best₁]
      change ((c₀ :: c₁ :: rest).map (List.map f)).take best₁.val ++
          (((c₀ :: c₁ :: rest)[best₁.castSucc].map f ++ (c₁ :: rest)[best₁].map f) ::
            (rest.map (List.map f)).drop best₁.val) = _
      simp
    · rfl

/-- Rational-to-real cast naturality for single clustering steps. -/
theorem hierarchicalClusterStep_map_ratCast (qη : ℚ) (qcs : List (List ℚ)) :
    hierarchicalClusterStep (qη : ℝ) (qcs.map (List.map (Rat.cast : ℚ → ℝ))) =
      (hierarchicalClusterStep qη qcs).map (List.map (Rat.cast : ℚ → ℝ)) :=
  hierarchicalClusterStep_map_of_strictMono (Rat.castHom ℝ)
    (fun _ _ h ↦ Rat.cast_lt.mpr h) qη qcs

/-- Rational-to-real cast naturality for `initialInvWeightClusters`. -/
theorem initialInvWeightClusters_map_ratCast (qrs : List ℚ) :
    initialInvWeightClusters (qrs.map (Rat.cast : ℚ → ℝ)) =
      (initialInvWeightClusters qrs).map (List.map (Rat.cast : ℚ → ℝ)) :=
  initialInvWeightClusters_map_of_strictMono (fun _ _ h ↦ Rat.cast_lt.mpr h) qrs

/-- Rational-to-real cast naturality for `hierarchicalCluster`: clustering rational inverse
weights at rational radius `qη` and casting to `ℝ` coincides with clustering directly over `ℝ`. -/
theorem hierarchicalCluster_map_ratCast (qη : ℚ) (qrs : List ℚ) :
    hierarchicalCluster (qη : ℝ) (qrs.map (Rat.cast : ℚ → ℝ)) =
      (hierarchicalCluster qη qrs).map (List.map (Rat.cast : ℚ → ℝ)) := by
  rw [hierarchicalCluster_def, hierarchicalCluster_def, List.length_map,
    initialInvWeightClusters_map_ratCast]
  have hsemi : Function.Semiconj (List.map (List.map (Rat.cast : ℚ → ℝ)))
      (hierarchicalClusterStep qη) (hierarchicalClusterStep (qη : ℝ)) :=
    fun cs ↦ (hierarchicalClusterStep_map_ratCast qη cs).symm
  exact (hsemi.iterate_right qrs.length _).symm

end MapNaturality

/-! ### 2. Worked `M = 8` example and five-weight symmetric clustering example -/

section WorkedExamples

private lemma mergeSort_eq_self_of_pairwise {α : Type*} [LinearOrder α] {rs : List α}
    (h : rs.Pairwise (· ≤ ·)) : rs.mergeSort (· ≤ ·) = rs :=
  (List.mergeSort_perm rs _).eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂)
    (pairwise_le_mergeSort rs) h

/-- The eight normalized inverse weights
`{0.50, 0.70, 0.70, 0.71, 0.74, 1.03, 1.80, 1.82}` illustrating the hierarchical clustering
protocol for `M = 8`. -/
noncomputable def paperExample8InvWeights : List ℝ :=
  [1 / 2, 7 / 10, 7 / 10, 71 / 100, 74 / 100, 103 / 100, 9 / 5, 91 / 50]

/-- Unfolding theorem for `paperExample8InvWeights`. -/
theorem paperExample8InvWeights_def :
    paperExample8InvWeights =
      ([1 / 2, 7 / 10, 7 / 10, 71 / 100, 74 / 100, 103 / 100, 9 / 5, 91 / 50] : List ℝ) :=
  rfl

@[simp, grind =]
theorem length_paperExample8InvWeights : paperExample8InvWeights.length = 8 :=
  rfl

/-- The eight inverse weights in `paperExample8InvWeights` are normalized so their sum equals
`M = 8`. -/
@[simp, grind =]
theorem paperExample8InvWeights_sum : paperExample8InvWeights.sum = 8 := by
  rw [paperExample8InvWeights_def]
  norm_num

private lemma initialInvWeightClusters_paperExample8 :
    initialInvWeightClusters paperExample8InvWeights =
      [[1 / 2], [7 / 10, 7 / 10], [71 / 100], [74 / 100], [103 / 100], [9 / 5], [91 / 50]] := by
  have hsort : paperExample8InvWeights.Pairwise (· ≤ ·) := by
    rw [paperExample8InvWeights_def]
    norm_num
  rw [initialInvWeightClusters_def, mergeSort_eq_self_of_pairwise hsort, List.splitBy_eq_iff,
    paperExample8InvWeights_def]
  norm_num

/-- At clustering radius `η = 0.005`, `paperExample8InvWeights` forms seven clusters: one pair of
identical weights `0.70` and six singletons. -/
theorem hierarchicalCluster_paperExample8InvWeights_fine :
    hierarchicalCluster (5 / 1000 : ℝ) paperExample8InvWeights =
      [[1 / 2], [7 / 10, 7 / 10], [71 / 100], [74 / 100], [103 / 100], [9 / 5], [91 / 50]] := by
  rw [hierarchicalCluster_def, length_paperExample8InvWeights,
    initialInvWeightClusters_paperExample8]
  refine Function.iterate_fixed (hierarchicalClusterStep_eq_self_of_pairwise ?_) 8
  norm_num [clusterCenter_def]

/-- Cluster sizes `n_1, ..., n_7 = [1, 2, 1, 1, 1, 1, 1]` for `paperExample8InvWeights` at radius
`η = 0.005`. -/
theorem map_length_hierarchicalCluster_paperExample8InvWeights_fine :
    (hierarchicalCluster (5 / 1000 : ℝ) paperExample8InvWeights).map List.length =
      [1, 2, 1, 1, 1, 1, 1] := by
  rw [hierarchicalCluster_paperExample8InvWeights_fine]
  rfl

/-- Cluster centers `[0.50, 0.70, 0.71, 0.74, 1.03, 1.80, 1.82]` for `paperExample8InvWeights` at
radius `η = 0.005`. -/
theorem map_clusterCenter_hierarchicalCluster_paperExample8InvWeights_fine :
    (hierarchicalCluster (5 / 1000 : ℝ) paperExample8InvWeights).map clusterCenter =
      [1 / 2, 7 / 10, 71 / 100, 74 / 100, 103 / 100, 9 / 5, 91 / 50] := by
  rw [hierarchicalCluster_paperExample8InvWeights_fine]
  norm_num [clusterCenter_def]

private lemma paperExample8_coarse_clusters_step_one :
    hierarchicalClusterStep (5 / 100 : ℝ)
      (initialInvWeightClusters paperExample8InvWeights) =
      [[1 / 2], [7 / 10, 7 / 10, 71 / 100], [74 / 100], [103 / 100], [9 / 5], [91 / 50]] := by
  rw [initialInvWeightClusters_paperExample8]
  simp only [hierarchicalClusterStep_def, clusterCenter_def, List.length_cons, List.length_nil,
    List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil]
  norm_num

private lemma paperExample8_coarse_clusters_step_two :
    (hierarchicalClusterStep (5 / 100 : ℝ))^[2]
      (initialInvWeightClusters paperExample8InvWeights) =
      [[1 / 2], [7 / 10, 7 / 10, 71 / 100], [74 / 100], [103 / 100], [9 / 5, 91 / 50]] := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
    paperExample8_coarse_clusters_step_one]
  simp only [hierarchicalClusterStep_def, clusterCenter_def, List.length_cons, List.length_nil,
    List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil]
  norm_num

private lemma paperExample8_coarse_clusters_step_three :
    (hierarchicalClusterStep (5 / 100 : ℝ))^[3]
      (initialInvWeightClusters paperExample8InvWeights) =
      [[1 / 2], [7 / 10, 7 / 10, 71 / 100, 74 / 100], [103 / 100], [9 / 5, 91 / 50]] := by
  change hierarchicalClusterStep (5 / 100 : ℝ)
      ((hierarchicalClusterStep (5 / 100 : ℝ))^[2]
        (initialInvWeightClusters paperExample8InvWeights)) = _
  rw [paperExample8_coarse_clusters_step_two]
  simp only [hierarchicalClusterStep_def, clusterCenter_def, List.length_cons, List.length_nil,
    List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.foldl_cons,
    List.foldl_nil]
  norm_num

/-- First merge step at radius `η = 0.05` on `paperExample8InvWeights`: the closest pair
`0.70(2)` and `0.71` merges into a size-`3` cluster with center `211 / 300 = 0.7033...`. -/
theorem paperExample8InvWeights_coarse_step_one :
    (hierarchicalClusterStep (5 / 100 : ℝ)
      (initialInvWeightClusters paperExample8InvWeights)).map clusterCenter =
      [1 / 2, 211 / 300, 74 / 100, 103 / 100, 9 / 5, 91 / 50] := by
  rw [paperExample8_coarse_clusters_step_one]
  norm_num [clusterCenter_def]

/-- Second merge step at radius `η = 0.05` on `paperExample8InvWeights`: the closest pair
`1.80` and `1.82` merges into a size-`2` cluster with center `181 / 100 = 1.81`. -/
theorem paperExample8InvWeights_coarse_step_two :
    ((hierarchicalClusterStep (5 / 100 : ℝ))^[2]
      (initialInvWeightClusters paperExample8InvWeights)).map clusterCenter =
      [1 / 2, 211 / 300, 74 / 100, 103 / 100, 181 / 100] := by
  rw [paperExample8_coarse_clusters_step_two]
  norm_num [clusterCenter_def]

/-- Third merge step at radius `η = 0.05` on `paperExample8InvWeights`: the closest pair
`211 / 300` and `0.74` merges into a size-`4` cluster with center `7125 / 10000 = 0.7125`. -/
theorem paperExample8InvWeights_coarse_step_three :
    ((hierarchicalClusterStep (5 / 100 : ℝ))^[3]
      (initialInvWeightClusters paperExample8InvWeights)).map clusterCenter =
      [1 / 2, 7125 / 10000, 103 / 100, 181 / 100] := by
  rw [paperExample8_coarse_clusters_step_three]
  norm_num [clusterCenter_def]

/-- Complete output clusters for `paperExample8InvWeights` at clustering radius `η = 0.05`. -/
theorem hierarchicalCluster_paperExample8InvWeights_coarse :
    hierarchicalCluster (5 / 100 : ℝ) paperExample8InvWeights =
      [[1 / 2], [7 / 10, 7 / 10, 71 / 100, 74 / 100], [103 / 100], [9 / 5, 91 / 50]] := by
  rw [hierarchicalCluster_def, length_paperExample8InvWeights]
  change (hierarchicalClusterStep (5 / 100 : ℝ))^[5]
      ((hierarchicalClusterStep (5 / 100 : ℝ))^[3]
        (initialInvWeightClusters paperExample8InvWeights)) = _
  rw [paperExample8_coarse_clusters_step_three]
  refine Function.iterate_fixed (hierarchicalClusterStep_eq_self_of_pairwise ?_) 5
  norm_num [clusterCenter_def]

/-- Final cluster sizes `n_1, n_2, n_3, n_4 = [1, 4, 1, 2]` for `paperExample8InvWeights` at
radius `η = 0.05`. -/
theorem map_length_hierarchicalCluster_paperExample8InvWeights_coarse :
    (hierarchicalCluster (5 / 100 : ℝ) paperExample8InvWeights).map List.length =
      [1, 4, 1, 2] := by
  rw [hierarchicalCluster_paperExample8InvWeights_coarse]
  rfl

/-- Final cluster centers `[0.50, 0.7125, 1.03, 1.81]` for `paperExample8InvWeights` at radius
`η = 0.05`. -/
theorem map_clusterCenter_hierarchicalCluster_paperExample8InvWeights_coarse :
    (hierarchicalCluster (5 / 100 : ℝ) paperExample8InvWeights).map clusterCenter =
      [1 / 2, 7125 / 10000, 103 / 100, 181 / 100] := by
  rw [hierarchicalCluster_paperExample8InvWeights_coarse]
  norm_num [clusterCenter_def]

/-- Exact within-cluster deviations `η_{k;j}` across all four clusters of
`paperExample8InvWeights` at radius `η = 0.05`. -/
theorem deviations_hierarchicalCluster_paperExample8InvWeights_coarse :
    (hierarchicalCluster (5 / 100 : ℝ) paperExample8InvWeights).map
        (fun c ↦ List.ofFn (clusterDeviation c)) =
      [[0], [-125 / 10000, -125 / 10000, -25 / 10000, 275 / 10000], [0],
        [-1 / 100, 1 / 100]] := by
  rw [hierarchicalCluster_paperExample8InvWeights_coarse]
  norm_num [List.ofFn_succ, clusterDeviation_def, clusterCenter_def]

/-- Clustering the five inverse weights `[0.6, 0.65, 1.2, 1.25, 1.3]` at radius `η = 0.1`
yields the two clusters `[0.6, 0.65]` and `[1.2, 1.25, 1.3]`. -/
theorem hierarchicalCluster_example_c :
    hierarchicalCluster (1 / 10 : ℝ) [3 / 5, 13 / 20, 6 / 5, 5 / 4, 13 / 10] =
      [[3 / 5, 13 / 20], [6 / 5, 5 / 4, 13 / 10]] := by
  have hsort : ([3 / 5, 13 / 20, 6 / 5, 5 / 4, 13 / 10] : List ℝ).Pairwise (· ≤ ·) := by norm_num
  have hinit : initialInvWeightClusters ([3 / 5, 13 / 20, 6 / 5, 5 / 4, 13 / 10] : List ℝ) =
      [[3 / 5], [13 / 20], [6 / 5], [5 / 4], [13 / 10]] := by
    rw [initialInvWeightClusters_def, mergeSort_eq_self_of_pairwise hsort, List.splitBy_eq_iff]
    norm_num
  have hs1 : hierarchicalClusterStep (1 / 10 : ℝ)
      [[3 / 5], [13 / 20], [6 / 5], [5 / 4], [13 / 10]] =
      [[3 / 5, 13 / 20], [6 / 5], [5 / 4], [13 / 10]] := by
    simp only [hierarchicalClusterStep_def, clusterCenter_def, List.length_cons, List.length_nil,
      List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil]
    norm_num
  have hs2 : hierarchicalClusterStep (1 / 10 : ℝ)
      [[3 / 5, 13 / 20], [6 / 5], [5 / 4], [13 / 10]] =
      [[3 / 5, 13 / 20], [6 / 5, 5 / 4], [13 / 10]] := by
    simp only [hierarchicalClusterStep_def, clusterCenter_def, List.length_cons, List.length_nil,
      List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil]
    norm_num
  have hs3 : hierarchicalClusterStep (1 / 10 : ℝ)
      [[3 / 5, 13 / 20], [6 / 5, 5 / 4], [13 / 10]] =
      [[3 / 5, 13 / 20], [6 / 5, 5 / 4, 13 / 10]] := by
    simp only [hierarchicalClusterStep_def, clusterCenter_def, List.length_cons, List.length_nil,
      List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, List.foldl_cons,
      List.foldl_nil]
    norm_num
  have hs4 : hierarchicalClusterStep (1 / 10 : ℝ)
      [[3 / 5, 13 / 20], [6 / 5, 5 / 4, 13 / 10]] =
      [[3 / 5, 13 / 20], [6 / 5, 5 / 4, 13 / 10]] := by
    refine hierarchicalClusterStep_eq_self_of_pairwise ?_
    norm_num [clusterCenter_def]
  rw [hierarchicalCluster_def, List.length_cons, List.length_cons, List.length_cons,
    List.length_cons, List.length_singleton, hinit]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, hs1, hs2, hs3, hs4]

/-- The two clusters obtained from `[0.6, 0.65, 1.2, 1.25, 1.3]` at radius `η = 0.1` have centers
`5 / 8 = 0.625` and `5 / 4 = 1.25`. -/
theorem map_clusterCenter_hierarchicalCluster_example_c :
    (hierarchicalCluster (1 / 10 : ℝ) [3 / 5, 13 / 20, 6 / 5, 5 / 4, 13 / 10]).map clusterCenter =
      [5 / 8, 5 / 4] := by
  rw [hierarchicalCluster_example_c]
  norm_num [clusterCenter_def]

/-- Both clusters in the five-weight example at `η = 0.1` are symmetric around their centers, so
all odd-order deviation moments `Y_{k;g}` (including `Y_{k;3}`) vanish. -/
theorem clusterMomentY_odd_example_c_eq_zero {c : List ℝ}
    (hc : c ∈ hierarchicalCluster (1 / 10 : ℝ) [3 / 5, 13 / 20, 6 / 5, 5 / 4, 13 / 10])
    {g : ℕ} (hodd : Odd g) :
    clusterMomentY (clusterDeviation c) g = 0 := by
  rw [hierarchicalCluster_example_c, List.mem_cons, List.mem_singleton] at hc
  rcases hc with rfl | rfl
  · refine clusterMomentY_odd_eq_zero_of_equiv_neg Fin.revPerm (fun j ↦ ?_) hodd
    match j with
    | ⟨0, _⟩ => norm_num [clusterDeviation_def, clusterCenter_def, Fin.revPerm]
    | ⟨1, _⟩ => norm_num [clusterDeviation_def, clusterCenter_def, Fin.revPerm]
    | ⟨k + 2, hk⟩ => simp at hk
  · refine clusterMomentY_odd_eq_zero_of_equiv_neg Fin.revPerm (fun j ↦ ?_) hodd
    match j with
    | ⟨0, _⟩ => norm_num [clusterDeviation_def, clusterCenter_def, Fin.revPerm]
    | ⟨1, _⟩ => norm_num [clusterDeviation_def, clusterCenter_def, Fin.revPerm]
    | ⟨2, _⟩ => norm_num [clusterDeviation_def, clusterCenter_def, Fin.revPerm]
    | ⟨k + 3, hk⟩ => simp at hk

end WorkedExamples

end Papers.arxiv_1011_6627
