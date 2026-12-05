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

public import Papers.arxiv_1011_6627.ClusterMoments

import Mathlib.Data.List.SplitBy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hierarchical Weighted-Average Clustering Protocol and Invariants

This module formalizes the Section 5 hierarchical weighted-average clustering algorithm on inverse
weights at radius `η ≥ 0` together with its permutation, nonemptiness, positivity, strict pairwise
center separation, center injectivity, and zero-radius invariants.

## Main declarations

* `initialInvWeightClusters`, `hierarchicalClusterStep`, `hierarchicalCluster`: polymorphic
  hierarchical clustering over ordered fields.
* `flatten_hierarchicalCluster`, `perm_flatten_hierarchicalCluster`,
  `sum_map_length_hierarchicalCluster`, `ne_nil_of_mem_hierarchicalCluster`,
  `length_pos_of_mem_hierarchicalCluster`: preservation of sorted inverse-weight multiplicities
  and nonemptiness of every output cluster.
* `clusterCenter_pos_of_mem_hierarchicalCluster`,
  `clusterCenter_add_clusterDeviation_pos_of_mem_hierarchicalCluster`: positivity of cluster
  centers and reconstructed member weights.
* `pairwise_clusterCenter_lt_hierarchicalCluster`, `pairwise_lt_sub_hierarchicalCluster`,
  `eta_lt_abs_sub_clusterCenter_hierarchicalCluster`, `clusterCenter_injective_hierarchicalCluster`:
  strict monotonicity and `> η` separation of output cluster centers.
* `hierarchicalCluster_zero`, `clusterDeviation_eq_zero_of_hierarchicalCluster_zero`: collapse at
  clustering radius `η = 0` to identical-weight runs with zero deviations.

## Source correspondence

Anchored to `Stat_corr_arXiv.tex` (`arXiv:1011.6627v1`), Section 5,
lines 434–442 and 571–573.
-/

@[expose] public section

namespace Papers.arxiv_1011_6627

/-! ### 1. Hierarchical clustering definitions -/

section HierarchicalProtocolDefs

/-- Initial clustering of inverse weights obtained by sorting in nondecreasing order and grouping
equal consecutive values into runs. -/
def initialInvWeightClusters {𝕜 : Type*} [LinearOrder 𝕜] (rs : List 𝕜) : List (List 𝕜) :=
  (rs.mergeSort (· ≤ ·)).splitBy (fun a b ↦ decide (a = b))

/-- Unfolding theorem for `initialInvWeightClusters`. -/
theorem initialInvWeightClusters_def {𝕜 : Type*} [LinearOrder 𝕜] (rs : List 𝕜) :
    initialInvWeightClusters rs =
      (rs.mergeSort (· ≤ ·)).splitBy (fun a b ↦ decide (a = b)) :=
  rfl

@[simp, grind =]
theorem initialInvWeightClusters_nil {𝕜 : Type*} [LinearOrder 𝕜] :
    initialInvWeightClusters ([] : List 𝕜) = [] := by
  simp [initialInvWeightClusters_def]

@[simp, grind =]
theorem initialInvWeightClusters_singleton {𝕜 : Type*} [LinearOrder 𝕜] (r : 𝕜) :
    initialInvWeightClusters [r] = [[r]] := by
  simp [initialInvWeightClusters_def, List.splitBy_eq_iff]

@[simp, grind =]
theorem flatten_initialInvWeightClusters {𝕜 : Type*} [LinearOrder 𝕜] (rs : List 𝕜) :
    (initialInvWeightClusters rs).flatten = rs.mergeSort (· ≤ ·) :=
  List.flatten_splitBy _ _

@[simp, grind =]
theorem initialInvWeightClusters_eq_nil_iff {𝕜 : Type*} [LinearOrder 𝕜] (rs : List 𝕜) :
    initialInvWeightClusters rs = [] ↔ rs = [] := by
  rw [initialInvWeightClusters_def, List.splitBy_eq_nil,
    ← List.length_eq_zero_iff, List.length_mergeSort, List.length_eq_zero_iff]

/-- Single step of hierarchical weighted-average clustering at radius `η`: if at least two
clusters remain and the minimum gap between adjacent cluster centers (breaking ties toward the
smallest index) is at most `η`, merge that closest adjacent pair; otherwise return the list
unchanged. -/
def hierarchicalClusterStep {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    (η : 𝕜) (cs : List (List 𝕜)) : List (List 𝕜) :=
  match cs with
  | [] => []
  | [c] => [c]
  | c₀ :: c₁ :: rest =>
    let gap : Fin (rest.length + 1) → 𝕜 :=
      fun i ↦ clusterCenter (c₁ :: rest)[i] - clusterCenter (c₀ :: c₁ :: rest)[i.castSucc]
    let best : Fin (rest.length + 1) :=
      (List.finRange (rest.length + 1)).foldl
        (fun b i ↦ if gap i < gap b then i else b) 0
    if gap best ≤ η then
      (c₀ :: c₁ :: rest).take best.val ++
        ((c₀ :: c₁ :: rest)[best.castSucc] ++ (c₁ :: rest)[best]) :: rest.drop best.val
    else
      c₀ :: c₁ :: rest

/-- Unfolding theorem for `hierarchicalClusterStep`. -/
theorem hierarchicalClusterStep_def {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    (η : 𝕜) (cs : List (List 𝕜)) :
    hierarchicalClusterStep η cs =
      match cs with
      | [] => []
      | [c] => [c]
      | c₀ :: c₁ :: rest =>
        let gap : Fin (rest.length + 1) → 𝕜 :=
          fun i ↦ clusterCenter (c₁ :: rest)[i] - clusterCenter (c₀ :: c₁ :: rest)[i.castSucc]
        let best : Fin (rest.length + 1) :=
          (List.finRange (rest.length + 1)).foldl
            (fun b i ↦ if gap i < gap b then i else b) 0
        if gap best ≤ η then
          (c₀ :: c₁ :: rest).take best.val ++
            ((c₀ :: c₁ :: rest)[best.castSucc] ++ (c₁ :: rest)[best]) :: rest.drop best.val
        else
          c₀ :: c₁ :: rest :=
  rfl

@[simp, grind =]
theorem hierarchicalClusterStep_nil {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] (η : 𝕜) :
    hierarchicalClusterStep η ([] : List (List 𝕜)) = [] :=
  rfl

@[simp, grind =]
theorem hierarchicalClusterStep_singleton {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    (η : 𝕜) (c : List 𝕜) :
    hierarchicalClusterStep η [c] = [c] :=
  rfl

/-- Complete hierarchical weighted-average clustering of inverse weights `rs` at radius `η`,
obtained by iterating `hierarchicalClusterStep η` from `initialInvWeightClusters rs` until
stabilization. -/
def hierarchicalCluster {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    (η : 𝕜) (rs : List 𝕜) : List (List 𝕜) :=
  (hierarchicalClusterStep η)^[rs.length] (initialInvWeightClusters rs)

/-- Unfolding theorem for `hierarchicalCluster`. -/
theorem hierarchicalCluster_def {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    (η : 𝕜) (rs : List 𝕜) :
    hierarchicalCluster η rs =
      (hierarchicalClusterStep η)^[rs.length] (initialInvWeightClusters rs) :=
  rfl

@[simp, grind =]
theorem hierarchicalCluster_nil {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] (η : 𝕜) :
    hierarchicalCluster η ([] : List 𝕜) = [] := by
  simp [hierarchicalCluster_def]

@[simp, grind =]
theorem hierarchicalCluster_singleton {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] (η r : 𝕜) :
    hierarchicalCluster η [r] = [[r]] := by
  simp [hierarchicalCluster_def]

end HierarchicalProtocolDefs

/-! ### 2. Structural and permutation invariants -/

section HierarchicalProtocolInvariants

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]

private lemma eq_take_append_cons_cons_drop {α : Type*} (cs : List α) (k : ℕ)
    (hk : k + 1 < cs.length) :
    cs = cs.take k ++ cs[k] :: cs[k + 1] :: cs.drop (k + 2) := by
  conv_lhs => rw [← List.take_append_drop k cs]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hk]

private lemma cons_cons_eq_take_append {α : Type*} (c₀ c₁ : α) (rest : List α)
    (i : Fin (rest.length + 1)) :
    c₀ :: c₁ :: rest =
      (c₀ :: c₁ :: rest).take i.val ++
        (c₀ :: c₁ :: rest)[i.castSucc] :: (c₁ :: rest)[i] :: rest.drop i.val := by
  have hlen : i.val + 1 < (c₀ :: c₁ :: rest).length := by
    simp only [List.length_cons]
    omega
  have h := eq_take_append_cons_cons_drop (c₀ :: c₁ :: rest) i.val hlen
  simpa [Fin.getElem_fin, Fin.val_castSucc] using h

omit [Field 𝕜] in
private lemma foldl_argmin_le_init {α : Type*} (gap : α → 𝕜) :
    ∀ (l : List α) (init : α),
      gap (l.foldl (fun b i ↦ if gap i < gap b then i else b) init) ≤ gap init
  | [], _ => le_rfl
  | a :: l, init => by
    simp only [List.foldl_cons]
    split_ifs with hlt
    · exact (foldl_argmin_le_init gap l a).trans hlt.le
    · exact foldl_argmin_le_init gap l init

omit [Field 𝕜] in
private lemma foldl_argmin_le_mem {α : Type*} (gap : α → 𝕜) :
    ∀ (l : List α) (init : α) {x : α}, x ∈ l →
      gap (l.foldl (fun b i ↦ if gap i < gap b then i else b) init) ≤ gap x
  | [], _, _, hx => nomatch hx
  | a :: l, init, x, hx => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · split_ifs with hlt
      · exact foldl_argmin_le_init gap l x
      · exact (foldl_argmin_le_init gap l init).trans (not_lt.mp hlt)
    · exact foldl_argmin_le_mem gap l _ hmem

omit [LinearOrder 𝕜] in
private def adjGap (c₀ c₁ : List 𝕜) (rest : List (List 𝕜))
    (i : Fin (rest.length + 1)) : 𝕜 :=
  clusterCenter (c₁ :: rest)[i] - clusterCenter (c₀ :: c₁ :: rest)[i.castSucc]

private def minGapIdx (c₀ c₁ : List 𝕜) (rest : List (List 𝕜)) : Fin (rest.length + 1) :=
  (List.finRange (rest.length + 1)).foldl
    (fun b i ↦ if adjGap c₀ c₁ rest i < adjGap c₀ c₁ rest b then i else b) 0

private lemma adjGap_minGapIdx_le (c₀ c₁ : List 𝕜) (rest : List (List 𝕜))
    (i : Fin (rest.length + 1)) :
    adjGap c₀ c₁ rest (minGapIdx c₀ c₁ rest) ≤ adjGap c₀ c₁ rest i :=
  foldl_argmin_le_mem (adjGap c₀ c₁ rest) (List.finRange (rest.length + 1)) 0
    (List.mem_finRange i)

private lemma hierarchicalClusterStep_cons_cons (η : 𝕜) (c₀ c₁ : List 𝕜)
    (rest : List (List 𝕜)) :
    hierarchicalClusterStep η (c₀ :: c₁ :: rest) =
      if adjGap c₀ c₁ rest (minGapIdx c₀ c₁ rest) ≤ η then
        (c₀ :: c₁ :: rest).take (minGapIdx c₀ c₁ rest).val ++
          ((c₀ :: c₁ :: rest)[(minGapIdx c₀ c₁ rest).castSucc] ++
            (c₁ :: rest)[minGapIdx c₀ c₁ rest]) ::
          rest.drop (minGapIdx c₀ c₁ rest).val
      else
        c₀ :: c₁ :: rest := by
  rw [hierarchicalClusterStep_def]
  rfl

/-- Every step of hierarchical clustering preserves the flattened sequence of inverse weights. -/
@[simp, grind =]
theorem flatten_hierarchicalClusterStep (η : 𝕜) (cs : List (List 𝕜)) :
    (hierarchicalClusterStep η cs).flatten = cs.flatten := by
  match cs with
  | [] => simp [hierarchicalClusterStep_def]
  | [c] => simp [hierarchicalClusterStep_def]
  | c₀ :: c₁ :: rest =>
    rw [hierarchicalClusterStep_cons_cons]
    split_ifs with hle
    · conv_rhs => rw [cons_cons_eq_take_append c₀ c₁ rest (minGapIdx c₀ c₁ rest)]
      simp [List.append_assoc]
    · rfl

/-- Flattening `hierarchicalCluster η rs` recovers `rs` sorted in nondecreasing order. -/
@[simp, grind =]
theorem flatten_hierarchicalCluster (η : 𝕜) (rs : List 𝕜) :
    (hierarchicalCluster η rs).flatten = rs.mergeSort (· ≤ ·) := by
  rw [hierarchicalCluster_def]
  have hiter : ∀ n (cs : List (List 𝕜)),
      ((hierarchicalClusterStep η)^[n] cs).flatten = cs.flatten := by
    intro n
    induction n with
    | zero => intro cs; rfl
    | succ n ih =>
      intro cs
      rw [Function.iterate_succ_apply, ih, flatten_hierarchicalClusterStep]
  rw [hiter, flatten_initialInvWeightClusters]

/-- Flattening `hierarchicalCluster η rs` is a permutation of the input inverse weights `rs`,
preserving exact multiplicities. -/
theorem perm_flatten_hierarchicalCluster (η : 𝕜) (rs : List 𝕜) :
    (hierarchicalCluster η rs).flatten.Perm rs := by
  rw [flatten_hierarchicalCluster]
  exact List.mergeSort_perm rs _

/-- The sum of the cluster sizes `n_k` produced by `hierarchicalCluster η rs` equals the total
number of input inverse weights `M`. -/
@[simp, grind =]
theorem sum_map_length_hierarchicalCluster (η : 𝕜) (rs : List 𝕜) :
    ((hierarchicalCluster η rs).map List.length).sum = rs.length := by
  rw [← List.length_flatten, flatten_hierarchicalCluster, List.length_mergeSort]

private lemma ne_nil_of_mem_step {η : 𝕜} {cs : List (List 𝕜)}
    (hne : ∀ c ∈ cs, c ≠ []) :
    ∀ c ∈ hierarchicalClusterStep η cs, c ≠ [] := by
  match cs with
  | [] => intro c hc; nomatch hc
  | [c₀] => exact hne
  | c₀ :: c₁ :: rest =>
    rw [hierarchicalClusterStep_cons_cons]
    split_ifs with hle
    · intro c hc
      rw [List.mem_append, List.mem_cons] at hc
      rcases hc with htake | rfl | hdrop
      · exact hne c (List.mem_of_mem_take htake)
      · exact List.append_ne_nil_of_left_ne_nil (hne _ (List.getElem_mem _)) _
      · exact hne c
          (List.mem_cons_of_mem c₀ (List.mem_cons_of_mem c₁ (List.mem_of_mem_drop hdrop)))
    · exact hne

/-- Every output cluster of `hierarchicalCluster η rs` is nonempty. -/
theorem ne_nil_of_mem_hierarchicalCluster {η : 𝕜} {rs : List 𝕜} {c : List 𝕜}
    (hc : c ∈ hierarchicalCluster η rs) : c ≠ [] := by
  rw [hierarchicalCluster_def] at hc
  have hinit : ∀ m ∈ initialInvWeightClusters rs, m ≠ [] :=
    fun _ hm ↦ List.ne_nil_of_mem_splitBy hm
  have hiter : ∀ n (cs : List (List 𝕜)), (∀ m ∈ cs, m ≠ []) →
      ∀ m ∈ (hierarchicalClusterStep η)^[n] cs, m ≠ [] := by
    intro n
    induction n with
    | zero => intro cs h; exact h
    | succ n ih =>
      intro cs h
      rw [Function.iterate_succ_apply]
      exact ih _ (ne_nil_of_mem_step h)
  exact hiter rs.length _ hinit c hc

/-- Every output cluster of `hierarchicalCluster η rs` has strictly positive length. -/
theorem length_pos_of_mem_hierarchicalCluster {η : 𝕜} {rs : List 𝕜} {c : List 𝕜}
    (hc : c ∈ hierarchicalCluster η rs) : 0 < c.length :=
  List.length_pos_iff.mpr (ne_nil_of_mem_hierarchicalCluster hc)

/-- If all input inverse weights in `rs` are strictly positive, then every reconstructed member
`r_k + η_{k;j}` in every output cluster is strictly positive. -/
theorem clusterCenter_add_clusterDeviation_pos_of_mem_hierarchicalCluster {η : 𝕜} {rs : List 𝕜}
    (hrs : ∀ r ∈ rs, 0 < r) {c : List 𝕜} (hc : c ∈ hierarchicalCluster η rs)
    (j : Fin c.length) :
    0 < clusterCenter c + clusterDeviation c j := by
  rw [clusterCenter_add_clusterDeviation]
  have hmem_flat : c[j] ∈ (hierarchicalCluster η rs).flatten :=
    List.mem_flatten.mpr ⟨c, hc, List.getElem_mem _⟩
  exact hrs c[j] ((perm_flatten_hierarchicalCluster η rs).subset hmem_flat)

@[simp, grind =]
theorem hierarchicalCluster_eq_nil_iff (η : 𝕜) (rs : List 𝕜) :
    hierarchicalCluster η rs = [] ↔ rs = [] := by
  constructor
  · intro h
    have hflat := flatten_hierarchicalCluster η rs
    rw [h, List.flatten_nil, eq_comm, ← List.length_eq_zero_iff, List.length_mergeSort,
      List.length_eq_zero_iff] at hflat
    exact hflat
  · rintro rfl
    simp

/-- For a nonempty input list `rs`, `hierarchicalCluster η rs` produces at least one cluster. -/
theorem hierarchicalCluster_nonempty (η : 𝕜) {rs : List 𝕜} (hrs : rs ≠ []) :
    hierarchicalCluster η rs ≠ [] :=
  (hierarchicalCluster_eq_nil_iff η rs).not.mpr hrs

private lemma step_eq_self_or_length_eq (η : 𝕜) (cs : List (List 𝕜)) :
    hierarchicalClusterStep η cs = cs ∨
      (hierarchicalClusterStep η cs).length + 1 = cs.length := by
  match cs with
  | [] => exact Or.inl rfl
  | [c] => exact Or.inl rfl
  | c₀ :: c₁ :: rest =>
    rw [hierarchicalClusterStep_cons_cons]
    split_ifs with hle
    · right
      have hdecomp :=
        congrArg List.length (cons_cons_eq_take_append c₀ c₁ rest (minGapIdx c₀ c₁ rest))
      simp only [List.length_append, List.length_cons] at hdecomp ⊢
      omega
    · exact Or.inl rfl

/-- If a cluster list already has every pairwise gap strictly larger than `η`, then
`hierarchicalClusterStep η` leaves it unchanged. -/
theorem hierarchicalClusterStep_eq_self_of_pairwise {η : 𝕜} {cs : List (List 𝕜)}
    (hpair : cs.Pairwise (fun c₁ c₂ ↦ η < clusterCenter c₂ - clusterCenter c₁)) :
    hierarchicalClusterStep η cs = cs := by
  match cs with
  | [] => rfl
  | [c] => rfl
  | c₀ :: c₁ :: rest =>
    rw [hierarchicalClusterStep_cons_cons]
    set best := minGapIdx c₀ c₁ rest
    have hgt : η < adjGap c₀ c₁ rest best := by
      have hlen : best.val + 1 < (c₀ :: c₁ :: rest).length := by
        simp only [List.length_cons]
        omega
      have h := List.pairwise_iff_getElem.mp hpair best.val (best.val + 1)
        (by omega) hlen (Nat.lt_succ_self _)
      simpa [adjGap, Fin.getElem_fin, Fin.val_castSucc] using h
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hgt)

private lemma iterate_step_fixed (η : 𝕜) :
    ∀ (n : ℕ) (cs : List (List 𝕜)), cs.length ≤ n + 1 →
      hierarchicalClusterStep η ((hierarchicalClusterStep η)^[n] cs) =
        (hierarchicalClusterStep η)^[n] cs
  | 0, cs, hlen => by
    match cs with
    | [] => rfl
    | [c] => rfl
    | _ :: _ :: _ => simp at hlen
  | n + 1, cs, hlen => by
    rw [Function.iterate_succ_apply]
    rcases step_eq_self_or_length_eq η cs with hfix | hdec
    · rw [hfix, Function.iterate_fixed hfix]
      exact hfix
    · exact iterate_step_fixed η n (hierarchicalClusterStep η cs) (by omega)

private lemma length_le_length_flatten {α : Type*} :
    ∀ (cs : List (List α)), (∀ c ∈ cs, c ≠ []) → cs.length ≤ cs.flatten.length
  | [], _ => le_rfl
  | c :: cs, hne => by
    have hc : 0 < c.length := List.length_pos_iff.mpr (hne c List.mem_cons_self)
    have hcs : cs.length ≤ cs.flatten.length :=
      length_le_length_flatten cs (fun m hm ↦ hne m (List.mem_cons_of_mem c hm))
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    omega

/-- `hierarchicalCluster η rs` is a fixed point of `hierarchicalClusterStep η`. -/
@[simp, grind =]
theorem hierarchicalClusterStep_hierarchicalCluster (η : 𝕜) (rs : List 𝕜) :
    hierarchicalClusterStep η (hierarchicalCluster η rs) = hierarchicalCluster η rs := by
  rw [hierarchicalCluster_def]
  apply iterate_step_fixed
  have hle : (initialInvWeightClusters rs).length ≤ (initialInvWeightClusters rs).flatten.length :=
    length_le_length_flatten _ (fun _ hm ↦ List.ne_nil_of_mem_splitBy hm)
  rw [flatten_initialInvWeightClusters, List.length_mergeSort] at hle
  omega

end HierarchicalProtocolInvariants

/-! ### 3. Ordered-field separation, injectivity, and zero-radius invariants -/

section OrderedFieldInvariants

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

private lemma sum_pos_of_ne_nil {c : List 𝕜} (hc : c ≠ []) (hpos : ∀ r ∈ c, 0 < r) :
    0 < c.sum := by
  induction c with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases eq_or_ne xs [] with rfl | hxs
    · simpa using hpos x List.mem_cons_self
    · exact add_pos (hpos x List.mem_cons_self)
        (ih hxs (fun r hr ↦ hpos r (List.mem_cons_of_mem x hr)))

/-- For a nonempty cluster of strictly positive inverse weights, the cluster center is strictly
positive. -/
theorem clusterCenter_pos {c : List 𝕜} (hc : c ≠ []) (hpos : ∀ r ∈ c, 0 < r) :
    0 < clusterCenter c := by
  have hlen : (0 : 𝕜) < c.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hc)
  exact div_pos (sum_pos_of_ne_nil hc hpos) hlen

/-- If all input inverse weights in `rs` are strictly positive, then every cluster produced by
`hierarchicalCluster η rs` has a strictly positive center. -/
theorem clusterCenter_pos_of_mem_hierarchicalCluster {η : 𝕜} {rs : List 𝕜}
    (hrs : ∀ r ∈ rs, 0 < r) {c : List 𝕜} (hc : c ∈ hierarchicalCluster η rs) :
    0 < clusterCenter c := by
  refine clusterCenter_pos (ne_nil_of_mem_hierarchicalCluster hc) (fun r hr ↦ ?_)
  have hmem_flat : r ∈ (hierarchicalCluster η rs).flatten := List.mem_flatten.mpr ⟨c, hc, hr⟩
  exact hrs r ((perm_flatten_hierarchicalCluster η rs).subset hmem_flat)

private lemma clusterCenter_eq_of_forall_eq {c : List 𝕜} {x : 𝕜} (hc : c ≠ [])
    (heq : ∀ r ∈ c, r = x) : clusterCenter c = x := by
  have hsum : c.sum = (c.length : 𝕜) * x := by
    induction c with
    | nil => simp
    | cons a as ih =>
      have ha : a = x := heq a List.mem_cons_self
      have has : as.sum = (as.length : 𝕜) * x := by
        rcases eq_or_ne as [] with rfl | hne
        · simp
        · exact ih hne (fun r hr ↦ heq r (List.mem_cons_of_mem a hr))
      rw [List.sum_cons, ha, has, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
  have hlen : (c.length : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hc).ne'
  rw [clusterCenter_def, hsum, mul_div_cancel_left₀ x hlen]

omit [Field 𝕜] [IsStrictOrderedRing 𝕜] in
private lemma forall_eq_of_mem_initialInvWeightClusters {rs : List 𝕜} {c : List 𝕜}
    (hc : c ∈ initialInvWeightClusters rs) : ∀ x ∈ c, ∀ y ∈ c, x = y := by
  have hchain := List.isChain_of_mem_splitBy hc
  have hchain' : c.IsChain (· = ·) :=
    hchain.imp (fun _ _ h ↦ of_decide_eq_true h)
  have hpair : c.Pairwise (· = ·) := List.isChain_iff_pairwise.mp hchain'
  intro x hx y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact List.pairwise_iff_getElem.mp hpair i j hi hj hij
  · rfl
  · exact (List.pairwise_iff_getElem.mp hpair j i hj hi hji).symm

private lemma pairwise_le_mergeSort {α : Type*} [LinearOrder α] (rs : List α) :
    (rs.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort (le := fun a b ↦ decide (a ≤ b))
    (fun _ _ _ hab hbc ↦ decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b ↦ by rcases le_total a b with h | h <;> simp [h])
    rs
  |>.imp (fun h ↦ of_decide_eq_true h)

private lemma pairwise_clusterCenter_lt_initialInvWeightClusters (rs : List 𝕜) :
    (initialInvWeightClusters rs).Pairwise (fun c₁ c₂ ↦ clusterCenter c₁ < clusterCenter c₂) := by
  set l := rs.mergeSort (· ≤ ·)
  set cs := initialInvWeightClusters rs
  have hflat : cs.flatten = l := flatten_initialInvWeightClusters rs
  have hsort : l.Pairwise (· ≤ ·) := pairwise_le_mergeSort rs
  have hpair_le : cs.Pairwise (fun a b ↦ ∀ x ∈ a, ∀ y ∈ b, x ≤ y) :=
    (List.pairwise_flatten.mp (hflat ▸ hsort)).2
  have hchain_ne := List.isChain_getLast_head_splitBy (fun a b ↦ decide (a = b)) l
  have htrans : IsTrans (List 𝕜) (fun c₁ c₂ ↦ clusterCenter c₁ < clusterCenter c₂) :=
    ⟨fun _ _ _ h₁ h₂ ↦ lt_trans h₁ h₂⟩
  refine List.isChain_iff_pairwise.mp ?_
  rw [List.isChain_iff_getElem]
  intro i hi
  have hi₀ : i < cs.length := by omega
  have hmem₀ : cs[i] ∈ cs := List.getElem_mem hi₀
  have hmem₁ : cs[i + 1] ∈ cs := List.getElem_mem hi
  obtain ⟨ha, hb, hne_dec⟩ := List.isChain_iff_getElem.mp hchain_ne i hi
  have hne : cs[i].getLast ha ≠ cs[i + 1].head hb := by
    intro heq
    exact Bool.false_ne_true (hne_dec.symm.trans (decide_eq_true heq))
  have hle : cs[i].getLast ha ≤ cs[i + 1].head hb :=
    List.pairwise_iff_getElem.mp hpair_le i (i + 1) hi₀ hi (Nat.lt_succ_self i)
      _ (List.getLast_mem ha) _ (List.head_mem hb)
  have hlt : cs[i].getLast ha < cs[i + 1].head hb := lt_of_le_of_ne hle hne
  have hca : clusterCenter cs[i] = cs[i].getLast ha :=
    clusterCenter_eq_of_forall_eq ha fun r hr ↦
      forall_eq_of_mem_initialInvWeightClusters hmem₀ r hr _ (List.getLast_mem ha)
  have hcb : clusterCenter cs[i + 1] = cs[i + 1].head hb :=
    clusterCenter_eq_of_forall_eq hb fun r hr ↦
      forall_eq_of_mem_initialInvWeightClusters hmem₁ r hr _ (List.head_mem hb)
  rwa [hca, hcb]

/-- Merging two nonempty clusters with strictly ordered centers produces a cluster whose center
lies strictly above the lower center. -/
theorem clusterCenter_lt_clusterCenter_append {c₁ c₂ : List 𝕜}
    (hc₁ : c₁ ≠ []) (hc₂ : c₂ ≠ []) (hlt : clusterCenter c₁ < clusterCenter c₂) :
    clusterCenter c₁ < clusterCenter (c₁ ++ c₂) := by
  have hn₁ : (0 : 𝕜) < c₁.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hc₁)
  have hn₂ : (0 : 𝕜) < c₂.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hc₂)
  rw [clusterCenter_append hc₁ hc₂, Nat.cast_add, lt_div_iff₀ (add_pos hn₁ hn₂)]
  have hmul : (c₂.length : 𝕜) * clusterCenter c₁ < (c₂.length : 𝕜) * clusterCenter c₂ :=
    mul_lt_mul_of_pos_left hlt hn₂
  linarith

/-- Merging two nonempty clusters with strictly ordered centers produces a cluster whose center
lies strictly below the upper center. -/
theorem clusterCenter_append_lt_clusterCenter {c₁ c₂ : List 𝕜}
    (hc₁ : c₁ ≠ []) (hc₂ : c₂ ≠ []) (hlt : clusterCenter c₁ < clusterCenter c₂) :
    clusterCenter (c₁ ++ c₂) < clusterCenter c₂ := by
  have hn₁ : (0 : 𝕜) < c₁.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hc₁)
  have hn₂ : (0 : 𝕜) < c₂.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hc₂)
  rw [clusterCenter_append hc₁ hc₂, Nat.cast_add, div_lt_iff₀ (add_pos hn₁ hn₂)]
  have hmul : (c₁.length : 𝕜) * clusterCenter c₁ < (c₁.length : 𝕜) * clusterCenter c₂ :=
    mul_lt_mul_of_pos_left hlt hn₁
  linarith

private lemma pairwise_clusterCenter_lt_step (η : 𝕜) {cs : List (List 𝕜)}
    (hne : ∀ c ∈ cs, c ≠ [])
    (hpair : cs.Pairwise (fun c₁ c₂ ↦ clusterCenter c₁ < clusterCenter c₂)) :
    (hierarchicalClusterStep η cs).Pairwise (fun c₁ c₂ ↦ clusterCenter c₁ < clusterCenter c₂) := by
  match cs with
  | [] => exact hpair
  | [c] => exact hpair
  | c₀ :: c₁ :: rest =>
    rw [hierarchicalClusterStep_cons_cons]
    split_ifs with hle
    · set best := minGapIdx c₀ c₁ rest
      have hdecomp := cons_cons_eq_take_append c₀ c₁ rest best
      set L := (c₀ :: c₁ :: rest).take best.val
      set a := (c₀ :: c₁ :: rest)[best.castSucc]
      set b := (c₁ :: rest)[best]
      set R := rest.drop best.val
      have ha : a ≠ [] := hne a (List.getElem_mem _)
      have hb : b ≠ [] := hne b (List.mem_cons_of_mem c₀ (List.getElem_mem _))
      rw [hdecomp] at hpair
      rw [List.pairwise_append] at hpair ⊢
      rcases hpair with ⟨hL, hcons, hLR⟩
      rw [List.pairwise_cons] at hcons
      rcases hcons with ⟨ha_rest, hbR⟩
      rw [List.pairwise_cons] at hbR
      rcases hbR with ⟨hb_R, hR⟩
      have hab : clusterCenter a < clusterCenter b := ha_rest b List.mem_cons_self
      have ha_ab : clusterCenter a < clusterCenter (a ++ b) :=
        clusterCenter_lt_clusterCenter_append ha hb hab
      have hab_b : clusterCenter (a ++ b) < clusterCenter b :=
        clusterCenter_append_lt_clusterCenter ha hb hab
      refine ⟨hL, List.pairwise_cons.mpr ⟨fun y hy ↦ hab_b.trans (hb_R y hy), hR⟩, ?_⟩
      intro x hx y hy
      rcases List.mem_cons.mp hy with rfl | hyR
      · exact (hLR x hx a List.mem_cons_self).trans ha_ab
      · exact hLR x hx y (List.mem_cons_of_mem a (List.mem_cons_of_mem b hyR))
    · exact hpair

/-- The output clusters of `hierarchicalCluster η rs` have strictly increasing centers for every
threshold `η`. -/
theorem pairwise_clusterCenter_lt_hierarchicalCluster (η : 𝕜) (rs : List 𝕜) :
    (hierarchicalCluster η rs).Pairwise (fun c₁ c₂ ↦ clusterCenter c₁ < clusterCenter c₂) := by
  rw [hierarchicalCluster_def]
  have hiter : ∀ n (cs : List (List 𝕜)),
      (∀ m ∈ cs, m ≠ []) →
      cs.Pairwise (fun c₁ c₂ ↦ clusterCenter c₁ < clusterCenter c₂) →
      ((hierarchicalClusterStep η)^[n] cs).Pairwise
        (fun c₁ c₂ ↦ clusterCenter c₁ < clusterCenter c₂) := by
    intro n
    induction n with
    | zero => intro cs _ hp; exact hp
    | succ n ih =>
      intro cs hne hp
      rw [Function.iterate_succ_apply]
      exact ih _ (ne_nil_of_mem_step hne) (pairwise_clusterCenter_lt_step η hne hp)
  exact hiter rs.length _ (fun _ hm ↦ List.ne_nil_of_mem_splitBy hm)
    (pairwise_clusterCenter_lt_initialInvWeightClusters rs)

/-- For any clustering radius `0 ≤ η`, the output clusters of `hierarchicalCluster η rs` have
strictly increasing centers with every pairwise gap strictly exceeding `η`. -/
theorem pairwise_lt_sub_hierarchicalCluster {η : 𝕜} (hη : 0 ≤ η) (rs : List 𝕜) :
    (hierarchicalCluster η rs).Pairwise
      (fun c₁ c₂ ↦ η < clusterCenter c₂ - clusterCenter c₁) := by
  have hfix := hierarchicalClusterStep_hierarchicalCluster η rs
  set cs := hierarchicalCluster η rs
  have htrans : IsTrans (List 𝕜) (fun c₁ c₂ ↦ η < clusterCenter c₂ - clusterCenter c₁) :=
    ⟨fun a b d h₁ h₂ ↦ by linarith⟩
  refine List.isChain_iff_pairwise.mp ?_
  match cs with
  | [] => exact List.isChain_nil
  | [c] => exact List.isChain_singleton c
  | c₀ :: c₁ :: rest =>
    rw [hierarchicalClusterStep_cons_cons] at hfix
    set best := minGapIdx c₀ c₁ rest
    have hnot_le : ¬ adjGap c₀ c₁ rest best ≤ η := by
      intro hle
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h] at hfix
      have hdecomp := congrArg List.length (cons_cons_eq_take_append c₀ c₁ rest best)
      have hfix_len := congrArg List.length hfix
      simp only [List.length_append, List.length_cons] at hdecomp hfix_len
      omega
    have hgt_best : η < adjGap c₀ c₁ rest best := not_le.mp hnot_le
    rw [List.isChain_iff_getElem]
    intro i hi
    have hlen_cs : (c₀ :: c₁ :: rest).length = rest.length + 2 := by simp
    let idx : Fin (rest.length + 1) := ⟨i, by omega⟩
    have hle_i : adjGap c₀ c₁ rest best ≤ adjGap c₀ c₁ rest idx :=
      adjGap_minGapIdx_le c₀ c₁ rest idx
    simpa [adjGap, idx, Fin.getElem_fin, Fin.val_castSucc] using hgt_best.trans_le hle_i

/-- Any two distinct output clusters of `hierarchicalCluster η rs` (with `0 ≤ η`) have centers
separated by strictly more than `η`. -/
theorem eta_lt_abs_sub_clusterCenter_hierarchicalCluster {η : 𝕜} (hη : 0 ≤ η) (rs : List 𝕜)
    {j k : Fin (hierarchicalCluster η rs).length} (hjk : j ≠ k) :
    η < |clusterCenter (hierarchicalCluster η rs)[j] -
      clusterCenter (hierarchicalCluster η rs)[k]| := by
  have hpair := List.pairwise_iff_getElem.mp (pairwise_lt_sub_hierarchicalCluster hη rs)
  rcases lt_trichotomy j.val k.val with hlt | heq | hgt
  · have h := hpair j.val k.val j.isLt k.isLt hlt
    have habs :
        clusterCenter (hierarchicalCluster η rs)[k] -
          clusterCenter (hierarchicalCluster η rs)[j] ≤
        |clusterCenter (hierarchicalCluster η rs)[j] -
          clusterCenter (hierarchicalCluster η rs)[k]| := by
      have hneg := neg_le_abs (clusterCenter (hierarchicalCluster η rs)[j] -
        clusterCenter (hierarchicalCluster η rs)[k])
      linarith
    exact h.trans_le habs
  · exact absurd (Fin.ext heq) hjk
  · have h := hpair k.val j.val k.isLt j.isLt hgt
    exact h.trans_le (le_abs_self _)

/-- Cluster centers are strictly injective across cluster indices of `hierarchicalCluster η rs`
for every `0 ≤ η`. -/
theorem clusterCenter_injective_hierarchicalCluster {η : 𝕜} (hη : 0 ≤ η) (rs : List 𝕜) :
    Function.Injective
      (fun k : Fin (hierarchicalCluster η rs).length ↦
        clusterCenter (hierarchicalCluster η rs)[k]) := by
  intro j k heq
  by_contra hjk
  have hlt := eta_lt_abs_sub_clusterCenter_hierarchicalCluster hη rs hjk
  simp only [Fin.getElem_fin] at heq hlt
  rw [heq, sub_self, abs_zero] at hlt
  exact not_lt_of_ge hη hlt

/-- At zero clustering radius `η = 0`, no distinct centers are merged and `hierarchicalCluster`
coincides with `initialInvWeightClusters`. -/
@[simp, grind =]
theorem hierarchicalCluster_zero (rs : List 𝕜) :
    hierarchicalCluster (0 : 𝕜) rs = initialInvWeightClusters rs := by
  rw [hierarchicalCluster_def]
  have hpair : (initialInvWeightClusters rs).Pairwise
      (fun c₁ c₂ ↦ (0 : 𝕜) < clusterCenter c₂ - clusterCenter c₁) :=
    (pairwise_clusterCenter_lt_initialInvWeightClusters rs).imp (fun h ↦ sub_pos.mpr h)
  exact Function.iterate_fixed (hierarchicalClusterStep_eq_self_of_pairwise hpair) rs.length

/-- At zero clustering radius `η = 0`, every cluster consists solely of identical inverse
weights, so every within-cluster deviation `η_{k;j}` vanishes. -/
theorem clusterDeviation_eq_zero_of_hierarchicalCluster_zero {rs : List 𝕜}
    {c : List 𝕜} (hc : c ∈ hierarchicalCluster (0 : 𝕜) rs) (j : Fin c.length) :
    clusterDeviation c j = 0 := by
  rw [hierarchicalCluster_zero] at hc
  have hne : c ≠ [] := List.ne_nil_of_mem_splitBy hc
  have hcenter : clusterCenter c = c[j] :=
    clusterCenter_eq_of_forall_eq hne fun r hr ↦
      forall_eq_of_mem_initialInvWeightClusters hc r hr c[j] (List.getElem_mem _)
  rw [clusterDeviation_apply, hcenter, sub_self]

end OrderedFieldInvariants

end Papers.arxiv_1011_6627
