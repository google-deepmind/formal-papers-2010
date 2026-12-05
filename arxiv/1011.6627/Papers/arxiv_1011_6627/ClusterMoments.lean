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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inverse-Weight Normalization, Cluster Centers, and Deviation Moments

This module formalizes Section 5 inverse-weight normalization, cluster arithmetic centers and
within-cluster deviations, and the cluster deviation moments `clusterMomentY` (`Y_{k;g}`).

## Main declarations

* `normalizeInvWeights`, `normalizeInvWeights_pos`, `normalizeInvWeights_smul`,
  `sum_normalizeInvWeights`, `sum_normalizeInvWeights_div_card`: inverse-weight normalization
  scaling positive inverse weights so their sum equals the number of methods `M` and their average
  equals `1`.
* `clusterMomentY`, `clusterMomentY_one_eq_zero`, `clusterMomentY_eq_zero_of_forall_zero`,
  `clusterMomentY_even_nonneg`, `clusterMomentY_even_pos`, `abs_clusterMomentY_le`,
  `clusterMomentY_odd_eq_zero_of_equiv_neg`, `clusterMomentY_three_eq_zero_of_equiv_neg`: cluster
  deviation moments `Y_{k;g} = ∑ j, (-η_{k;j})^g / g`, vanishing of `Y_{k;1}` for centered
  deviations, even-order positivity, magnitude bounds, and odd-order symmetry vanishing.
* `clusterCenter`, `clusterCenter_append`, `clusterDeviation`, `clusterCenter_add_clusterDeviation`,
  `sum_clusterDeviation`, `clusterMomentY_one_clusterDeviation`: cluster arithmetic-mean centers,
  weighted merge averaging, and zero-sum deviation identities.

## Source correspondence

Anchored to `Stat_corr_arXiv.tex` (`arXiv:1011.6627`):

* Section 5, Eq. (25) (lines 424–432): `normalizeInvWeights`, `sum_normalizeInvWeights`,
  and `sum_normalizeInvWeights_div_card`.
* Section 5, cluster centers and deviations (lines 438–485): `clusterCenter`,
  `clusterCenter_append`, `clusterDeviation`, `clusterCenter_add_clusterDeviation`, and
  `sum_clusterDeviation`.
* Section 5, Eq. (28) and zero-skewness symmetry (lines 523–536 & 696–703):
  `clusterMomentY`, `clusterMomentY_one_eq_zero`, `clusterMomentY_one_clusterDeviation`,
  `clusterMomentY_odd_eq_zero_of_equiv_neg`, and `clusterMomentY_three_eq_zero_of_equiv_neg`.
-/

@[expose] public section

namespace Papers.arxiv_1011_6627

/-! ### 1. Inverse-weight normalization -/

section NormalizeInvWeights

variable {ι : Type*} [Fintype ι]

/-- Normalized inverse weight `|ι| * r j / ∑ i, r i`, scaling a finite family of inverse weights
so that their sum equals `|ι|` and their average equals `1`. -/
noncomputable def normalizeInvWeights (r : ι → ℝ) (j : ι) : ℝ :=
  (Fintype.card ι : ℝ) * r j / ∑ i, r i

/-- Unfolding theorem for `normalizeInvWeights`. -/
theorem normalizeInvWeights_def (r : ι → ℝ) :
    normalizeInvWeights r = fun j ↦ (Fintype.card ι : ℝ) * r j / ∑ i, r i :=
  rfl

@[simp, grind =]
theorem normalizeInvWeights_apply (r : ι → ℝ) (j : ι) :
    normalizeInvWeights r j = (Fintype.card ι : ℝ) * r j / ∑ i, r i :=
  rfl

/-- Every normalized inverse weight is strictly positive when all input inverse weights are
strictly positive. -/
theorem normalizeInvWeights_pos {r : ι → ℝ} (hr : ∀ i, 0 < r i) (j : ι) :
    0 < normalizeInvWeights r j := by
  have _ : Nonempty ι := ⟨j⟩
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 0 < ∑ i, r i := Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty
  exact div_pos (mul_pos hcard (hr j)) hsum

/-- Scale invariance of `normalizeInvWeights` under multiplication by a positive scalar. -/
theorem normalizeInvWeights_smul (r : ι → ℝ) {c : ℝ} (hc : 0 < c) :
    normalizeInvWeights (fun i ↦ c * r i) = normalizeInvWeights r := by
  funext j
  simp only [normalizeInvWeights_apply]
  rw [← Finset.mul_sum,
    show (Fintype.card ι : ℝ) * (c * r j) = c * ((Fintype.card ι : ℝ) * r j) by ring]
  exact mul_div_mul_left _ _ hc.ne'

/-- Over a nonempty finite index type, positive normalized inverse weights sum to the number of
methods `|ι|`. -/
theorem sum_normalizeInvWeights [Nonempty ι] {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    ∑ j, normalizeInvWeights r j = Fintype.card ι := by
  have hsum : (∑ i, r i) ≠ 0 := (Finset.sum_pos (fun i _ ↦ hr i) Finset.univ_nonempty).ne'
  calc
    ∑ j, normalizeInvWeights r j
        = ∑ j, (Fintype.card ι : ℝ) * r j / ∑ i, r i := by simp
    _ = ((Fintype.card ι : ℝ) * ∑ j, r j) / ∑ i, r i := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = Fintype.card ι := mul_div_cancel_right₀ _ hsum

/-- Over a nonempty finite index type, the arithmetic mean of positive normalized inverse weights
equals `1`. -/
theorem sum_normalizeInvWeights_div_card [Nonempty ι] {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    (∑ j, normalizeInvWeights r j) / Fintype.card ι = 1 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_normalizeInvWeights hr, div_self hcard]

end NormalizeInvWeights

/-! ### 2. Cluster deviation moments `Y_{k;g}` and odd-order symmetry -/

section ClusterMomentY

/-- Cluster deviation moment `Y_{k;g} = ∑ j, (-η j) ^ g / g` for `g ≥ 1`, set to `0` at
`g = 0`. -/
noncomputable def clusterMomentY {n : ℕ} (η : Fin n → ℝ) (g : ℕ) : ℝ :=
  if g = 0 then 0 else ∑ j : Fin n, (-η j) ^ g / (g : ℝ)

/-- Unfolding theorem for `clusterMomentY`. -/
theorem clusterMomentY_def {n : ℕ} (η : Fin n → ℝ) (g : ℕ) :
    clusterMomentY η g = if g = 0 then 0 else ∑ j : Fin n, (-η j) ^ g / (g : ℝ) :=
  rfl

@[simp, grind =]
theorem clusterMomentY_zero {n : ℕ} (η : Fin n → ℝ) :
    clusterMomentY η 0 = 0 :=
  rfl

@[simp, grind =]
theorem clusterMomentY_of_pos {n g : ℕ} (η : Fin n → ℝ) (hg : 0 < g) :
    clusterMomentY η g = ∑ j : Fin n, (-η j) ^ g / (g : ℝ) := by
  simp [clusterMomentY_def, hg.ne']

/-- When the within-cluster deviations sum to zero, the first-order cluster moment `Y_{k;1}`
vanishes identically. -/
theorem clusterMomentY_one_eq_zero {n : ℕ} {η : Fin n → ℝ} (hsum : ∑ j : Fin n, η j = 0) :
    clusterMomentY η 1 = 0 := by
  simp [hsum]

/-- When all within-cluster deviations are zero, every cluster moment `Y_{k;g}` vanishes. -/
theorem clusterMomentY_eq_zero_of_forall_zero {n : ℕ} {η : Fin n → ℝ}
    (hη : ∀ j, η j = 0) (g : ℕ) :
    clusterMomentY η g = 0 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · simp [Nat.pos_of_ne_zero hg, hη, zero_pow hg]

/-- Even-order cluster moments `Y_{k;g}` are nonnegative. -/
theorem clusterMomentY_even_nonneg {n g : ℕ} (η : Fin n → ℝ) (heven : Even g) :
    0 ≤ clusterMomentY η g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · rw [clusterMomentY_of_pos η (Nat.pos_of_ne_zero hg)]
    exact Finset.sum_nonneg fun j _ ↦ div_nonneg (heven.pow_nonneg (-η j)) (Nat.cast_nonneg g)

/-- Positive even-order cluster moments `Y_{k;g}` are strictly positive whenever at least one
within-cluster deviation is nonzero. -/
theorem clusterMomentY_even_pos {n g : ℕ} {η : Fin n → ℝ}
    (heven : Even g) (hg : 0 < g) (hne : ∃ j, η j ≠ 0) :
    0 < clusterMomentY η g := by
  rcases hne with ⟨j₀, hj₀⟩
  rw [clusterMomentY_of_pos η hg]
  refine Finset.sum_pos' (fun j _ ↦ div_nonneg (heven.pow_nonneg (-η j)) (Nat.cast_nonneg g))
    ⟨j₀, Finset.mem_univ j₀, ?_⟩
  have hpow : 0 < (-η j₀) ^ g :=
    (heven.pow_pos_iff hg.ne').mpr (neg_ne_zero.mpr hj₀)
  exact div_pos hpow (Nat.cast_pos.mpr hg)

/-- Uniform magnitude bound `|Y_{k;g}| ≤ n * δ ^ g / g` for `g ≥ 1` when `|η j| ≤ δ` for every
member `j` of the cluster. -/
theorem abs_clusterMomentY_le {n g : ℕ} {η : Fin n → ℝ} {δ : ℝ}
    (hη : ∀ j, |η j| ≤ δ) (hg : 0 < g) :
    |clusterMomentY η g| ≤ (n : ℝ) * δ ^ g / (g : ℝ) := by
  have hg_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hsum_div : (∑ j : Fin n, (-η j) ^ g / (g : ℝ)) = (∑ j : Fin n, (-η j) ^ g) / (g : ℝ) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [clusterMomentY_of_pos η hg, hsum_div, abs_div, abs_of_pos hg_pos]
  refine div_le_div_of_nonneg_right ?_ hg_pos.le
  calc
    |∑ j : Fin n, (-η j) ^ g|
        ≤ ∑ j : Fin n, |(-η j) ^ g| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |η j| ^ g := by simp [abs_pow]
    _ ≤ ∑ _j : Fin n, δ ^ g :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (abs_nonneg (η j)) (hη j) g
    _ = (n : ℝ) * δ ^ g := by simp

/-- If a cluster's deviations are invariant under negation up to a permutation of its indices,
then every odd-order cluster moment `Y_{k;g}` vanishes. -/
theorem clusterMomentY_odd_eq_zero_of_equiv_neg {n g : ℕ} {η : Fin n → ℝ}
    (e : Fin n ≃ Fin n) (hsym : ∀ j, η (e j) = -η j) (hodd : Odd g) :
    clusterMomentY η g = 0 := by
  have hg : 0 < g := hodd.pos
  rw [clusterMomentY_of_pos η hg]
  have hneg :
      (∑ j : Fin n, (-η j) ^ g / (g : ℝ)) = -(∑ j : Fin n, (-η j) ^ g / (g : ℝ)) := by
    conv_lhs => rw [← e.sum_comp (fun j ↦ (-η j) ^ g / (g : ℝ))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym j, neg_neg, hodd.neg_pow]
    ring
  linarith

/-- Symmetric clusters have zero third-order skewness moment `Y_{k;3} = 0`. -/
theorem clusterMomentY_three_eq_zero_of_equiv_neg {n : ℕ} {η : Fin n → ℝ}
    (e : Fin n ≃ Fin n) (hsym : ∀ j, η (e j) = -η j) :
    clusterMomentY η 3 = 0 :=
  clusterMomentY_odd_eq_zero_of_equiv_neg e hsym (by decide)

end ClusterMomentY

/-! ### 3. Cluster centers and deviations -/

section ClusterCenterField

variable {𝕜 : Type*} [Field 𝕜]

/-- Arithmetic mean of the inverse weights belonging to a cluster `c`, returning `0` on the empty
list via totalized field division. -/
def clusterCenter (c : List 𝕜) : 𝕜 :=
  c.sum / (c.length : 𝕜)

/-- Unfolding theorem for `clusterCenter`. -/
theorem clusterCenter_def (c : List 𝕜) :
    clusterCenter c = c.sum / (c.length : 𝕜) :=
  rfl

@[simp, grind =]
theorem clusterCenter_nil : clusterCenter ([] : List 𝕜) = 0 := by
  simp [clusterCenter_def]

@[simp, grind =]
theorem clusterCenter_singleton (x : 𝕜) : clusterCenter [x] = x := by
  simp [clusterCenter_def]

/-- Deviation `η_{k;j} = c j - r_k` of the `j`-th member of cluster `c` from its center `r_k`. -/
def clusterDeviation (c : List 𝕜) (j : Fin c.length) : 𝕜 :=
  c[j] - clusterCenter c

/-- Unfolding theorem for `clusterDeviation`. -/
theorem clusterDeviation_def (c : List 𝕜) (j : Fin c.length) :
    clusterDeviation c j = c[j] - clusterCenter c :=
  rfl

@[simp, grind =]
theorem clusterDeviation_apply (c : List 𝕜) (j : Fin c.length) :
    clusterDeviation c j = c[j] - clusterCenter c :=
  rfl

/-- Reconstructing the `j`-th cluster member as `r_k + η_{k;j}`. -/
@[grind =]
theorem clusterCenter_add_clusterDeviation (c : List 𝕜) (j : Fin c.length) :
    clusterCenter c + clusterDeviation c j = c[j] :=
  add_sub_cancel _ _

end ClusterCenterField

section ClusterCenterCharZero

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- Multiplying `clusterCenter c` by the cluster cardinality recovers `c.sum` for nonempty
clusters over a characteristic-zero field. -/
theorem length_mul_clusterCenter {c : List 𝕜} (hc : c ≠ []) :
    (c.length : 𝕜) * clusterCenter c = c.sum := by
  have hlen : (c.length : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hc).ne'
  rw [clusterCenter_def, mul_div_cancel₀ _ hlen]

/-- Weighted-average merge law: merging two nonempty clusters `c₁` and `c₂` yields a cluster
whose center is the occurrence-weighted average of their centers. -/
theorem clusterCenter_append {c₁ c₂ : List 𝕜} (hc₁ : c₁ ≠ []) (hc₂ : c₂ ≠ []) :
    clusterCenter (c₁ ++ c₂) =
      ((c₁.length : 𝕜) * clusterCenter c₁ + (c₂.length : 𝕜) * clusterCenter c₂) /
        ((c₁.length + c₂.length : ℕ) : 𝕜) := by
  rw [clusterCenter_def, List.sum_append, List.length_append, length_mul_clusterCenter hc₁,
    length_mul_clusterCenter hc₂]

/-- The deviations of a cluster from its arithmetic-mean center always sum to zero. -/
@[grind =]
theorem sum_clusterDeviation (c : List 𝕜) :
    ∑ j : Fin c.length, clusterDeviation c j = 0 := by
  rcases eq_or_ne c [] with rfl | hc
  · simp
  · simp [Finset.sum_sub_distrib, length_mul_clusterCenter hc]

end ClusterCenterCharZero

/-- First-order moment `Y_{k;1}` vanishes for the deviations of any real cluster from its
center. -/
@[grind =]
theorem clusterMomentY_one_clusterDeviation (c : List ℝ) :
    clusterMomentY (clusterDeviation c) 1 = 0 :=
  clusterMomentY_one_eq_zero (sum_clusterDeviation c)

end Papers.arxiv_1011_6627
