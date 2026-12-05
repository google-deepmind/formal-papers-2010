module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kai Yang and Chenhong Zhu,
"From Uniform Continuity to Absolute Continuity", arXiv:1011.6471 (v1),
https://arxiv.org/abs/1011.6471. Original paper copyright (c) 2010 the author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (Sections 5–6; see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Set-Indexed Absolute Continuity and Piecewise Convex Functions

This module defines set-indexed global absolute continuity (`AbsolutelyContinuousOn`) on arbitrary
subsets of $\mathbb{R}$ and piecewise convex functions (`IsPiecewiseConvexOn`) on arbitrary real
intervals (bounded or unbounded; open, closed, or half-open), together with their foundational
equivalence, algebraic, monotonicity, and partition-gluing APIs.

## Main declarations

- `disjWithinSet`, `disjWithinSet_def`, `disjWithinSet_uIcc`, `disjWithinSet_mono`: finite
  sequences of pairwise-disjoint `uIoc` intervals with endpoints in $s \subseteq \mathbb{R}$.
- `AbsolutelyContinuousOn`, `absolutelyContinuousOn_iff`, `absolutelyContinuousOn_uIcc_iff`,
  `absolutelyContinuousOn_Icc_iff`, `absolutelyContinuousOn_iff_Ioo`,
  `absolutelyContinuousOn_iff_strictMono`: set-indexed absolute continuity and its equivalences with
  `AbsolutelyContinuousOnInterval`, pairwise-disjoint open subintervals, and ordered nonoverlapping
  open subintervals.
- `AbsolutelyContinuousOn.uniformContinuousOn`, `AbsolutelyContinuousOn.continuousOn`,
  `absolutelyContinuousOn_of_lipschitzOnWith`, `absolutelyContinuousOn_of_lipschitzWith`:
  relationships between Lipschitz continuity, absolute continuity, and uniform continuity.
- `AbsolutelyContinuousOn.add`, `AbsolutelyContinuousOn.neg`, `AbsolutelyContinuousOn.sub`,
  `AbsolutelyContinuousOn.const_smul`, `AbsolutelyContinuousOn.const_mul`: algebraic closure
  properties of `AbsolutelyContinuousOn`.
- `AbsolutelyContinuousOn.of_inter_Iic_Ici`, `AbsolutelyContinuousOn.of_partition`: gluing of
  absolutely continuous functions across breakpoints in $s$ and finite `EReal` partitions.
- `IsPiecewiseConvexOn`, `IsPiecewiseConvexOn.ordConnected`, `IsPiecewiseConvexOn.convex`,
  `isPiecewiseConvexOn_of_concaveOn`, `isPiecewiseConvexOn_of_convexOn`, `IsPiecewiseConvexOn.neg`,
  `IsPiecewiseConvexOn.congr`, `IsPiecewiseConvexOn.mono`,
  `IsPiecewiseConvexOn.exists_strictMono`, `isPiecewiseConvexOn_iff_strictMono`,
  `isPiecewiseConvexOn_iff_strictMono_of_ordConnected`, `isPiecewiseConvexOn_Icc_iff`: piecewise
  convex/concave functions on general real intervals and their strictly monotone partition
  characterizations.

## Source correspondence

- Introductory background on Lipschitz continuity and uniform continuity
  (`From_Uniform_Continuity_to_Absolute_Continuity.tex`, lines 64–68):
  `absolutelyContinuousOn_of_lipschitzOnWith`, `absolutelyContinuousOn_of_lipschitzWith`,
  `AbsolutelyContinuousOn.uniformContinuousOn`.
- Definition 1 and following Remark (`From_Uniform_Continuity_to_Absolute_Continuity.tex`,
  lines 72–82): `IsPiecewiseConvexOn`, `isPiecewiseConvexOn_iff_strictMono`,
  `isPiecewiseConvexOn_Icc_iff`.
- Partition-gluing infrastructure for Theorem 1 (lines 204–230):
  `AbsolutelyContinuousOn.of_inter_Iic_Ici`, `AbsolutelyContinuousOn.of_partition`.
-/

public section

namespace Papers.arxiv_1011_6471

open Set Filter Function
open scoped Topology NNReal

/-- The subcollection of finite sequences of `uIoc` intervals whose endpoints lie in `s` and whose
intervals `uIoc (a i) (b i)` (`i < n`) are pairwise disjoint. -/
@[expose]
def disjWithinSet (s : Set ℝ) : Set (ℕ × (ℕ → ℝ × ℝ)) :=
  {E : ℕ × (ℕ → ℝ × ℝ) |
    (∀ i ∈ Finset.range E.1, (E.2 i).1 ∈ s ∧ (E.2 i).2 ∈ s) ∧
    Set.PairwiseDisjoint (Finset.range E.1) (fun i ↦ uIoc (E.2 i).1 (E.2 i).2)}

/-- Definitional expansion of `disjWithinSet`. -/
theorem disjWithinSet_def (s : Set ℝ) :
    disjWithinSet s =
      {E : ℕ × (ℕ → ℝ × ℝ) |
        (∀ i ∈ Finset.range E.1, (E.2 i).1 ∈ s ∧ (E.2 i).2 ∈ s) ∧
        Set.PairwiseDisjoint (Finset.range E.1) (fun i ↦ uIoc (E.2 i).1 (E.2 i).2)} := rfl

@[simp]
theorem disjWithinSet_uIcc (a b : ℝ) :
    disjWithinSet (uIcc a b) = AbsolutelyContinuousOnInterval.disjWithin a b := rfl

/-- Monotonicity of `disjWithinSet` with respect to set inclusion. -/
theorem disjWithinSet_mono {s t : Set ℝ} (hst : s ⊆ t) :
    disjWithinSet s ⊆ disjWithinSet t :=
  fun _ hE ↦ ⟨fun i hi ↦ ⟨hst (hE.1 i hi).1, hst (hE.1 i hi).2⟩, hE.2⟩

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- A function `f : ℝ → X` is *absolutely continuous* on a subset `s : Set ℝ` if the sum of
distances `∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2)` tends to `0` along
`totalLengthFilter ⊓ 𝓟 (disjWithinSet s)`. -/
@[expose]
def AbsolutelyContinuousOn (f : ℝ → X) (s : Set ℝ) : Prop :=
  Tendsto (fun E ↦ ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2))
    (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓ 𝓟 (disjWithinSet s)) (𝓝 0)

/-- Definitional expansion of `AbsolutelyContinuousOn`. -/
theorem absolutelyContinuousOn_def {f : ℝ → X} {s : Set ℝ} :
    AbsolutelyContinuousOn f s =
      Tendsto (fun E ↦ ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2))
        (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓ 𝓟 (disjWithinSet s)) (𝓝 0) := rfl

/-- Traditional $\varepsilon$-$\delta$ characterization of `AbsolutelyContinuousOn` via finite
families of pairwise-disjoint `uIoc` intervals with endpoints in `s`. -/
theorem absolutelyContinuousOn_iff {f : ℝ → X} {s : Set ℝ} :
    AbsolutelyContinuousOn f s ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ E ∈ disjWithinSet s,
        ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 < δ →
        ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) < ε := by
  simp [AbsolutelyContinuousOn, Metric.tendsto_nhds,
    Filter.HasBasis.eventually_iff
      (AbsolutelyContinuousOnInterval.hasBasis_totalLengthFilter.inf_principal _),
    imp.swap, abs_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ dist_nonneg))]

@[simp, grind =]
theorem absolutelyContinuousOn_uIcc_iff {f : ℝ → X} {a b : ℝ} :
    AbsolutelyContinuousOn f (uIcc a b) ↔ AbsolutelyContinuousOnInterval f a b := Iff.rfl

/-- On an ordered closed interval `Icc a b` with `a ≤ b`, `AbsolutelyContinuousOn` coincides with
`AbsolutelyContinuousOnInterval`. -/
theorem absolutelyContinuousOn_Icc_iff {f : ℝ → X} {a b : ℝ} (hab : a ≤ b) :
    AbsolutelyContinuousOn f (Icc a b) ↔ AbsolutelyContinuousOnInterval f a b := by
  rw [← uIcc_of_le hab, absolutelyContinuousOn_uIcc_iff]

private lemma disjoint_Ioo_iff_le {x₁ y₁ x₂ y₂ : ℝ} (h₁ : x₁ < y₁) (h₂ : x₂ < y₂) :
    Disjoint (Ioo x₁ y₁) (Ioo x₂ y₂) ↔ y₁ ≤ x₂ ∨ y₂ ≤ x₁ := by
  constructor
  · intro hd
    by_contra! h
    have hm : (max x₁ x₂ + min y₁ y₂) / 2 ∈ Ioo x₁ y₁ ∧
        (max x₁ x₂ + min y₁ y₂) / 2 ∈ Ioo x₂ y₂ := by
      simp only [mem_Ioo]
      rcases max_cases x₁ x₂ with ⟨_, _⟩ | ⟨_, _⟩ <;>
        rcases min_cases y₁ y₂ with ⟨_, _⟩ | ⟨_, _⟩ <;>
        constructor <;> constructor <;> linarith
    exact Set.disjoint_left.mp hd hm.1 hm.2
  · rintro (h | h) <;> rw [Set.disjoint_left] <;> intro z hz₁ hz₂ <;>
      simp only [mem_Ioo] at hz₁ hz₂ <;> linarith

private lemma disjoint_Ioc_of_le_or_le {x₁ y₁ x₂ y₂ : ℝ} (h : y₁ ≤ x₂ ∨ y₂ ≤ x₁) :
    Disjoint (Ioc x₁ y₁) (Ioc x₂ y₂) := by
  rcases h with h | h <;> rw [Set.disjoint_left] <;> intro z hz₁ hz₂ <;>
    simp only [mem_Ioc] at hz₁ hz₂ <;> linarith

/-- Characterization of `AbsolutelyContinuousOn` via finite families of pairwise-disjoint open
intervals `Ioo (x i) (y i)` with `x i < y i` and endpoints in `s`. -/
theorem absolutelyContinuousOn_iff_Ioo {f : ℝ → X} {s : Set ℝ} :
    AbsolutelyContinuousOn f s ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (x y : Fin n → ℝ),
        (∀ i, x i ∈ s ∧ y i ∈ s) →
        (∀ i, x i < y i) →
        Set.PairwiseDisjoint (Set.univ : Set (Fin n)) (fun i ↦ Ioo (x i) (y i)) →
        ∑ i, (y i - x i) < δ →
        ∑ i, dist (f (x i)) (f (y i)) < ε := by
  rw [absolutelyContinuousOn_iff]
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, hE⟩ := hf ε hε
    refine ⟨δ, hδ, fun n x y hmem hlt hdisj hsum ↦ ?_⟩
    let g : ℕ → ℝ × ℝ := fun i ↦ if hi : i < n then (x ⟨i, hi⟩, y ⟨i, hi⟩) else (0, 0)
    have hg_lt : ∀ (i : ℕ) (hi : i < n), g i = (x ⟨i, hi⟩, y ⟨i, hi⟩) :=
      fun i hi ↦ by simp [g, hi]
    have hg_fin : ∀ i : Fin n, g i.1 = (x i, y i) := fun i ↦ by simp [g]
    have hg_mem : (n, g) ∈ disjWithinSet s := by
      refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
      · rw [Finset.mem_range] at hi
        dsimp only
        rw [hg_lt i hi]
        exact hmem ⟨i, hi⟩
      · simp only [Finset.mem_coe, Finset.mem_range] at hi hj
        simp only [Function.onFun, hg_lt i hi, hg_lt j hj]
        rw [uIoc_of_le (hlt ⟨i, hi⟩).le, uIoc_of_le (hlt ⟨j, hj⟩).le]
        apply disjoint_Ioc_of_le_or_le
        rw [← disjoint_Ioo_iff_le (hlt ⟨i, hi⟩) (hlt ⟨j, hj⟩)]
        exact hdisj trivial trivial (fun h ↦ hij (congrArg Fin.val h))
    have hg_len : ∑ i ∈ Finset.range n, dist (g i).1 (g i).2 < δ := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ dist (g i).1 (g i).2) n]
      convert hsum using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hg_fin i, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (hlt i))]
    have hg_val := hE (n, g) hg_mem hg_len
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ dist (f (g i).1) (f (g i).2)) n] at hg_val
    convert hg_val using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hg_fin i]
  · intro hf ε hε
    obtain ⟨δ, hδ, hIoo⟩ := hf ε hε
    refine ⟨δ, hδ, fun ⟨m, I⟩ hmI hlen ↦ ?_⟩
    classical
    let S : Finset ℕ := {i ∈ Finset.range m | (I i).1 ≠ (I i).2}
    let e : Fin S.card ≃ {i // i ∈ S} := S.equivFin.symm
    let x : Fin S.card → ℝ := fun k ↦ min (I (e k).1).1 (I (e k).1).2
    let y : Fin S.card → ℝ := fun k ↦ max (I (e k).1).1 (I (e k).1).2
    have hk_range : ∀ k : Fin S.card, (e k).1 ∈ Finset.range m :=
      fun k ↦ (Finset.mem_filter.mp (e k).2).1
    have hk_ne : ∀ k : Fin S.card, (I (e k).1).1 ≠ (I (e k).1).2 :=
      fun k ↦ (Finset.mem_filter.mp (e k).2).2
    have hxy_mem : ∀ k : Fin S.card, x k ∈ s ∧ y k ∈ s := by
      intro k
      obtain ⟨h₁, h₂⟩ := hmI.1 (e k).1 (hk_range k)
      refine ⟨?_, ?_⟩
      · rcases min_choice (I (e k).1).1 (I (e k).1).2 with h | h <;> simp only [x, h] <;>
          assumption
      · rcases max_choice (I (e k).1).1 (I (e k).1).2 with h | h <;> simp only [y, h] <;>
          assumption
    have hxy_lt : ∀ k : Fin S.card, x k < y k :=
      fun k ↦ min_lt_max.mpr (hk_ne k)
    have hxy_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin S.card))
        (fun k ↦ Ioo (x k) (y k)) := by
      intro k₁ _ k₂ _ hk
      have he : (e k₁).1 ≠ (e k₂).1 := fun h ↦ hk (e.injective (Subtype.ext h))
      have hd := hmI.2 (hk_range k₁) (hk_range k₂) he
      exact hd.mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self
    have hxy_len : ∑ k : Fin S.card, (y k - x k) < δ := by
      have h_eq : ∑ k : Fin S.card, (y k - x k) =
          ∑ i ∈ S, (max (I i).1 (I i).2 - min (I i).1 (I i).2) := by
        rw [← Finset.sum_attach S]
        exact e.sum_comp (fun z : {i // i ∈ S} ↦ max (I z.1).1 (I z.1).2 - min (I z.1).1 (I z.1).2)
      rw [h_eq]
      refine lt_of_le_of_lt ?_ hlen
      calc
        ∑ i ∈ S, (max (I i).1 (I i).2 - min (I i).1 (I i).2)
            = ∑ i ∈ S, dist (I i).1 (I i).2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [max_sub_min_eq_abs', Real.dist_eq]
        _ ≤ ∑ i ∈ Finset.range m, dist (I i).1 (I i).2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ ↦ dist_nonneg)
    have hxy_val := hIoo S.card x y hxy_mem hxy_lt hxy_disj hxy_len
    suffices ∑ i ∈ Finset.range m, dist (f (I i).1) (f (I i).2) =
        ∑ k : Fin S.card, dist (f (x k)) (f (y k)) by
      rwa [this]
    have h_eq₂ : ∑ k : Fin S.card, dist (f (x k)) (f (y k)) =
        ∑ i ∈ S, dist (f (min (I i).1 (I i).2)) (f (max (I i).1 (I i).2)) := by
      rw [← Finset.sum_attach S]
      exact e.sum_comp
        (fun z : {i // i ∈ S} ↦ dist (f (min (I z.1).1 (I z.1).2)) (f (max (I z.1).1 (I z.1).2)))
    have hS_sub : S ⊆ Finset.range m := Finset.filter_subset _ _
    rw [h_eq₂, ← Finset.sum_subset hS_sub]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases le_total (I i).1 (I i).2 with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, dist_comm]
    · intro i hi hni
      have heq : (I i).1 = (I i).2 := by
        simpa [S, hi] using hni
      simp [heq]

/-- Characterization of `AbsolutelyContinuousOn` via finite strictly ordered families of
nonoverlapping open intervals `Ioo (x i) (y i)` (`x i < y i` and `y i ≤ x j` for `i < j`). -/
theorem absolutelyContinuousOn_iff_strictMono {f : ℝ → X} {s : Set ℝ} :
    AbsolutelyContinuousOn f s ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (x y : Fin n → ℝ),
        (∀ i, x i ∈ s ∧ y i ∈ s) →
        (∀ i, x i < y i) →
        (∀ i j : Fin n, i < j → y i ≤ x j) →
        ∑ i, (y i - x i) < δ →
        ∑ i, dist (f (x i)) (f (y i)) < ε := by
  rw [absolutelyContinuousOn_iff_Ioo]
  constructor
  · intro hf ε hε
    obtain ⟨δ, hδ, hIoo⟩ := hf ε hε
    refine ⟨δ, hδ, fun n x y hmem hlt hord hsum ↦ hIoo n x y hmem hlt ?_ hsum⟩
    intro i _ j _ hij
    rw [Function.onFun, disjoint_Ioo_iff_le (hlt i) (hlt j)]
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inl (hord i j h)
    · exact (hij rfl).elim
    · exact Or.inr (hord j i h)
  · intro hf ε hε
    obtain ⟨δ, hδ, hord⟩ := hf ε hε
    refine ⟨δ, hδ, fun n x y hmem hlt hdisj hsum ↦ ?_⟩
    let σ : Equiv.Perm (Fin n) := Tuple.sort x
    have hmono : Monotone (x ∘ σ) := Tuple.monotone_sort x
    have hσ_ord : ∀ i j : Fin n, i < j → y (σ i) ≤ x (σ j) := by
      intro i j hij
      have hne : σ i ≠ σ j := σ.injective.ne hij.ne
      have hd := (disjoint_Ioo_iff_le (hlt (σ i)) (hlt (σ j))).mp (hdisj trivial trivial hne)
      rcases hd with h | h
      · exact h
      · exfalso
        have hxle : x (σ i) ≤ x (σ j) := hmono hij.le
        linarith [hlt (σ j)]
    have hσ_len : ∑ i : Fin n, (y (σ i) - x (σ i)) < δ := by
      rwa [Equiv.sum_comp σ (fun i ↦ y i - x i)]
    have hσ_val := hord n (x ∘ σ) (y ∘ σ) (fun i ↦ hmem (σ i)) (fun i ↦ hlt (σ i)) hσ_ord hσ_len
    simpa only [Function.comp_apply, Equiv.sum_comp σ (fun i ↦ dist (f (x i)) (f (y i)))]
      using hσ_val

/-- Monotonicity of `AbsolutelyContinuousOn` under shrinking the domain. -/
theorem AbsolutelyContinuousOn.mono {f : ℝ → X} {s t : Set ℝ}
    (hf : AbsolutelyContinuousOn f t) (hst : s ⊆ t) : AbsolutelyContinuousOn f s :=
  hf.mono_left (inf_le_inf_left _ (principal_mono.mpr (disjWithinSet_mono hst)))

/-- Congruence of `AbsolutelyContinuousOn` under pointwise equality on `s`. -/
theorem AbsolutelyContinuousOn.congr {f g : ℝ → X} {s : Set ℝ}
    (hf : AbsolutelyContinuousOn f s) (hfg : Set.EqOn f g s) : AbsolutelyContinuousOn g s := by
  apply hf.congr'
  rw [eventuallyEq_inf_principal_iff]
  filter_upwards with ⟨n, I⟩ hnI
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hfg (hnI.1 i hi).1, hfg (hnI.1 i hi).2]

/-- Equivalence of `AbsolutelyContinuousOn` for two functions agreeing on `s`. -/
theorem absolutelyContinuousOn_congr {f g : ℝ → X} {s : Set ℝ} (hfg : Set.EqOn f g s) :
    AbsolutelyContinuousOn f s ↔ AbsolutelyContinuousOn g s :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

@[simp]
theorem absolutelyContinuousOn_empty {f : ℝ → X} : AbsolutelyContinuousOn f ∅ := by
  rw [absolutelyContinuousOn_iff_Ioo]
  refine fun ε hε ↦ ⟨1, zero_lt_one, fun n x y hmem _ _ _ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hε]
  · exact ((hmem ⟨0, hn⟩).1).elim

@[simp]
theorem absolutelyContinuousOn_singleton {f : ℝ → X} {a : ℝ} : AbsolutelyContinuousOn f {a} := by
  rw [← uIcc_self, absolutelyContinuousOn_uIcc_iff]

/-- Every function is absolutely continuous on a subsingleton subset of `ℝ`. -/
theorem AbsolutelyContinuousOn.of_subsingleton {f : ℝ → X} {s : Set ℝ} (hs : s.Subsingleton) :
    AbsolutelyContinuousOn f s := by
  rcases hs.eq_empty_or_singleton with rfl | ⟨a, rfl⟩ <;> simp

/-- Every function that is absolutely continuous on `s` is uniformly continuous on `s`. -/
theorem AbsolutelyContinuousOn.uniformContinuousOn {f : ℝ → X} {s : Set ℝ}
    (hf : AbsolutelyContinuousOn f s) : UniformContinuousOn f s := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hE⟩ := absolutelyContinuousOn_iff.mp hf ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  have hmem : (1, fun _ ↦ (x, y)) ∈ disjWithinSet s := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · simp only [Finset.range_one, Finset.mem_singleton] at hi
      exact ⟨hx, hy⟩
    · simp [Finset.range_one]
  simpa using hE (1, fun _ ↦ (x, y)) hmem (by simpa using hxy)

/-- Every function that is absolutely continuous on `s` is continuous on `s`. -/
theorem AbsolutelyContinuousOn.continuousOn {f : ℝ → X} {s : Set ℝ}
    (hf : AbsolutelyContinuousOn f s) : ContinuousOn f s :=
  hf.uniformContinuousOn.continuousOn

/-- Every function that is Lipschitz continuous on `s` is absolutely continuous on `s`. -/
theorem absolutelyContinuousOn_of_lipschitzOnWith {f : ℝ → X} {K : ℝ≥0} {s : Set ℝ}
    (hf : LipschitzOnWith K f s) : AbsolutelyContinuousOn f s := by
  rw [absolutelyContinuousOn_iff]
  intro ε hε
  refine ⟨ε / (K + 1), by positivity, fun ⟨n, I⟩ hnI₁ hnI₂ ↦ ?_⟩
  calc
    ∑ i ∈ Finset.range n, dist (f (I i).1) (f (I i).2)
        ≤ ∑ i ∈ Finset.range n, (K : ℝ) * dist (I i).1 (I i).2 :=
          Finset.sum_le_sum fun i hi ↦ hf.dist_le_mul _ (hnI₁.1 i hi).1 _ (hnI₁.1 i hi).2
    _ = (K : ℝ) * ∑ i ∈ Finset.range n, dist (I i).1 (I i).2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (K : ℝ) * (ε / (K + 1)) := by gcongr
    _ < ((K : ℝ) + 1) * (ε / (K + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- Every globally Lipschitz continuous function is absolutely continuous on every subset `s`. -/
theorem absolutelyContinuousOn_of_lipschitzWith {f : ℝ → X} {K : ℝ≥0} {s : Set ℝ}
    (hf : LipschitzWith K f) : AbsolutelyContinuousOn f s :=
  absolutelyContinuousOn_of_lipschitzOnWith (hf.lipschitzOnWith (s := s))

/-- Gluing of `AbsolutelyContinuousOn` across a breakpoint `c ∈ s`: if `f` is absolutely continuous
on both `s ∩ Iic c` and `s ∩ Ici c`, then `f` is absolutely continuous on `s`. -/
theorem AbsolutelyContinuousOn.of_inter_Iic_Ici {f : ℝ → X} {s : Set ℝ} {c : ℝ} (hc : c ∈ s)
    (h₁ : AbsolutelyContinuousOn f (s ∩ Iic c)) (h₂ : AbsolutelyContinuousOn f (s ∩ Ici c)) :
    AbsolutelyContinuousOn f s := by
  rw [absolutelyContinuousOn_iff_Ioo] at h₁ h₂ ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hL⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hR⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun n x y hmem hlt hdisj hsum ↦ ?_⟩
  classical
  let L : Finset (Fin n) := {i | x i < c}
  let R : Finset (Fin n) := {i | c < y i}
  let eL : Fin L.card ≃ {i // i ∈ L} := L.equivFin.symm
  let eR : Fin R.card ≃ {i // i ∈ R} := R.equivFin.symm
  let xL : Fin L.card → ℝ := fun k ↦ x (eL k).1
  let yL : Fin L.card → ℝ := fun k ↦ min (y (eL k).1) c
  let xR : Fin R.card → ℝ := fun k ↦ max (x (eR k).1) c
  let yR : Fin R.card → ℝ := fun k ↦ y (eR k).1
  have hL_lt : ∀ k : Fin L.card, x (eL k).1 < c :=
    fun k ↦ (Finset.mem_filter.mp (eL k).2).2
  have hR_lt : ∀ k : Fin R.card, c < y (eR k).1 :=
    fun k ↦ (Finset.mem_filter.mp (eR k).2).2
  have hL_mem : ∀ k : Fin L.card, xL k ∈ s ∩ Iic c ∧ yL k ∈ s ∩ Iic c := by
    intro k
    refine ⟨⟨(hmem (eL k).1).1, (hL_lt k).le⟩, ?_, min_le_right _ _⟩
    rcases min_choice (y (eL k).1) c with h | h <;> simp only [yL, h]
    · exact (hmem (eL k).1).2
    · exact hc
  have hR_mem : ∀ k : Fin R.card, xR k ∈ s ∩ Ici c ∧ yR k ∈ s ∩ Ici c := by
    intro k
    refine ⟨⟨?_, le_max_right _ _⟩, (hmem (eR k).1).2, (hR_lt k).le⟩
    rcases max_choice (x (eR k).1) c with h | h <;> simp only [xR, h]
    · exact (hmem (eR k).1).1
    · exact hc
  have hL_ord : ∀ k : Fin L.card, xL k < yL k :=
    fun k ↦ lt_min (hlt (eL k).1) (hL_lt k)
  have hR_ord : ∀ k : Fin R.card, xR k < yR k :=
    fun k ↦ max_lt (hlt (eR k).1) (hR_lt k)
  have hL_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin L.card))
      (fun k ↦ Ioo (xL k) (yL k)) := by
    intro k₁ _ k₂ _ hk
    have he : (eL k₁).1 ≠ (eL k₂).1 := fun h ↦ hk (eL.injective (Subtype.ext h))
    exact (hdisj trivial trivial he).mono
      (Ioo_subset_Ioo_right (min_le_left _ _)) (Ioo_subset_Ioo_right (min_le_left _ _))
  have hR_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin R.card))
      (fun k ↦ Ioo (xR k) (yR k)) := by
    intro k₁ _ k₂ _ hk
    have he : (eR k₁).1 ≠ (eR k₂).1 := fun h ↦ hk (eR.injective (Subtype.ext h))
    exact (hdisj trivial trivial he).mono
      (Ioo_subset_Ioo_left (le_max_left _ _)) (Ioo_subset_Ioo_left (le_max_left _ _))
  have hL_sum : ∑ k : Fin L.card, (yL k - xL k) < δ₁ := by
    have h_eq : ∑ k : Fin L.card, (yL k - xL k) = ∑ i ∈ L, (min (y i) c - x i) := by
      rw [← Finset.sum_attach L]
      exact eL.sum_comp (fun z : {i // i ∈ L} ↦ min (y z.1) c - x z.1)
    rw [h_eq]
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hsum (min_le_left _ _))
    calc
      ∑ i ∈ L, (min (y i) c - x i) ≤ ∑ i ∈ L, (y i - x i) :=
        Finset.sum_le_sum fun i _ ↦ sub_le_sub_right (min_le_left _ _) _
      _ ≤ ∑ i : Fin n, (y i - x i) :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ (sub_pos.mpr (hlt i)).le
  have hR_sum : ∑ k : Fin R.card, (yR k - xR k) < δ₂ := by
    have h_eq : ∑ k : Fin R.card, (yR k - xR k) = ∑ i ∈ R, (y i - max (x i) c) := by
      rw [← Finset.sum_attach R]
      exact eR.sum_comp (fun z : {i // i ∈ R} ↦ y z.1 - max (x z.1) c)
    rw [h_eq]
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hsum (min_le_right _ _))
    calc
      ∑ i ∈ R, (y i - max (x i) c) ≤ ∑ i ∈ R, (y i - x i) :=
        Finset.sum_le_sum fun i _ ↦ sub_le_sub_left (le_max_left _ _) _
      _ ≤ ∑ i : Fin n, (y i - x i) :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ (sub_pos.mpr (hlt i)).le
  have hL_bound : ∑ i ∈ L, dist (f (x i)) (f (min (y i) c)) < ε / 2 := by
    have h_eq : ∑ k : Fin L.card, dist (f (xL k)) (f (yL k)) =
        ∑ i ∈ L, dist (f (x i)) (f (min (y i) c)) := by
      rw [← Finset.sum_attach L]
      exact eL.sum_comp (fun z : {i // i ∈ L} ↦ dist (f (x z.1)) (f (min (y z.1) c)))
    rw [← h_eq]
    exact hL L.card xL yL hL_mem hL_ord hL_disj hL_sum
  have hR_bound : ∑ i ∈ R, dist (f (max (x i) c)) (f (y i)) < ε / 2 := by
    have h_eq : ∑ k : Fin R.card, dist (f (xR k)) (f (yR k)) =
        ∑ i ∈ R, dist (f (max (x i) c)) (f (y i)) := by
      rw [← Finset.sum_attach R]
      exact eR.sum_comp (fun z : {i // i ∈ R} ↦ dist (f (max (x z.1) c)) (f (y z.1)))
    rw [← h_eq]
    exact hR R.card xR yR hR_mem hR_ord hR_disj hR_sum
  calc
    ∑ i : Fin n, dist (f (x i)) (f (y i))
        ≤ ∑ i : Fin n, ((if x i < c then dist (f (x i)) (f (min (y i) c)) else 0) +
            (if c < y i then dist (f (max (x i) c)) (f (y i)) else 0)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs with hx hy hy
          · rw [min_eq_right hy.le, max_eq_right hx.le]
            exact dist_triangle _ _ _
          · rw [min_eq_left (not_lt.mp hy), add_zero]
          · rw [max_eq_left (not_lt.mp hx), zero_add]
          · exact (hy (lt_of_le_of_lt (not_lt.mp hx) (hlt i))).elim
    _ = (∑ i ∈ L, dist (f (x i)) (f (min (y i) c))) +
          (∑ i ∈ R, dist (f (max (x i) c)) (f (y i))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    _ < ε / 2 + ε / 2 := add_lt_add hL_bound hR_bound
    _ = ε := add_halves ε

/-- Partition gluing for `AbsolutelyContinuousOn`: if an interval `I ⊆ ℝ` is partitioned by a
monotone finite sequence `P : Fin (N + 1) → EReal` (`0 < N`) and `f` is absolutely continuous on
each piece `{x ∈ I | P i.castSucc ≤ x ∧ x ≤ P i.succ}`, then `f` is absolutely continuous on `I`. -/
theorem AbsolutelyContinuousOn.of_partition {f : ℝ → X} {I : Set ℝ} {N : ℕ} (hN : 0 < N)
    {P : Fin (N + 1) → EReal} (hP : Monotone P)
    (hsub₁ : {x : ℝ | P 0 < (x : EReal) ∧ (x : EReal) < P (Fin.last N)} ⊆ I)
    (hsub₂ : I ⊆ {x : ℝ | P 0 ≤ (x : EReal) ∧ (x : EReal) ≤ P (Fin.last N)})
    (hac : ∀ i : Fin N,
      AbsolutelyContinuousOn f {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ}) :
    AbsolutelyContinuousOn f I := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  induction m generalizing I with
  | zero => exact (hac 0).mono fun x hx ↦ ⟨hx, hsub₂ hx⟩
  | succ m ih =>
    let ilast : Fin (m + 2) := Fin.last (m + 1)
    let P' : Fin (m + 2) → EReal := fun j ↦ P j.castSucc
    have hP' : Monotone P' := fun a b hab ↦ hP (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hP'_last : P' (Fin.last (m + 1)) = P ilast.castSucc := rfl
    have hilast_succ : ilast.succ = Fin.last (m + 2) := by ext; simp [ilast]
    have hpiece_init : ∀ (J : Set ℝ), J ⊆ I → ∀ j : Fin (m + 1),
        AbsolutelyContinuousOn f
          {x ∈ J | P' j.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P' j.succ} := by
      intro J hJI j
      exact (hac j.castSucc).mono fun x hx ↦
        ⟨hJI hx.1, hx.2.1, by simpa only [P', Fin.castSucc_succ] using hx.2.2⟩
    generalize hq : P ilast.castSucc = q
    induction q using EReal.rec with
    | bot =>
      exact (hac ilast).mono fun x hx ↦ ⟨hx, hq ▸ bot_le, hilast_succ ▸ (hsub₂ hx).2⟩
    | top =>
      have htop_last : P (Fin.last (m + 2)) = ⊤ :=
        top_unique (hq ▸ hP (Fin.le_last ilast.castSucc))
      refine ih (Nat.succ_pos m) hP' (fun x hx ↦ hsub₁ ⟨hx.1, htop_last ▸ EReal.coe_lt_top x⟩)
        (fun x hx ↦ ⟨(hsub₂ hx).1, ?_⟩) (hpiece_init I Subset.rfl)
      rw [hP'_last, hq]; exact le_top
    | coe c =>
      by_cases hc : c ∈ I
      · refine AbsolutelyContinuousOn.of_inter_Iic_Ici hc ?_ ?_
        · refine ih (Nat.succ_pos m) hP' ?_ ?_ (hpiece_init (I ∩ Iic c) inter_subset_left)
          · intro x hx
            have hxc : (x : EReal) < (c : EReal) := by simpa only [hP'_last, hq] using hx.2
            exact ⟨hsub₁ ⟨hx.1, lt_of_lt_of_le hxc (hq ▸ hP (Fin.le_last _))⟩,
              (EReal.coe_lt_coe_iff.mp hxc).le⟩
          · intro x hx
            exact ⟨(hsub₂ hx.1).1, by rw [hP'_last, hq]; exact EReal.coe_le_coe_iff.mpr hx.2⟩
        · exact (hac ilast).mono fun x hx ↦
            ⟨hx.1, hq ▸ EReal.coe_le_coe_iff.mpr hx.2, hilast_succ ▸ (hsub₂ hx.1).2⟩
      · have hP0_le : P 0 ≤ (c : EReal) := hq ▸ hP (Fin.zero_le _)
        have hc_le : (c : EReal) ≤ P (Fin.last (m + 2)) := hq ▸ hP (Fin.le_last _)
        rcases eq_or_lt_of_le hP0_le with hP0_eq | hP0_lt
        · exact (hac ilast).mono fun x hx ↦
            ⟨hx, by rw [hq, ← hP0_eq]; exact (hsub₂ hx).1, hilast_succ ▸ (hsub₂ hx).2⟩
        · rcases eq_or_lt_of_le hc_le with hlast_eq | hlast_lt
          · refine ih (Nat.succ_pos m) hP'
              (fun x hx ↦ hsub₁ ⟨hx.1, by simpa only [hP'_last, hq, hlast_eq] using hx.2⟩)
              (fun x hx ↦ ⟨(hsub₂ hx).1, by rw [hP'_last, hq, hlast_eq]; exact (hsub₂ hx).2⟩)
              (hpiece_init I Subset.rfl)
          · exact (hc (hsub₁ ⟨hP0_lt, hlast_lt⟩)).elim

end PseudoMetricSpace

section SeminormedAddCommGroup

variable {F : Type*} [SeminormedAddCommGroup F] {f g : ℝ → F} {s : Set ℝ}

/-- The sum of two functions that are absolutely continuous on `s` is absolutely continuous on
`s`. -/
@[to_fun]
theorem AbsolutelyContinuousOn.add (hf : AbsolutelyContinuousOn f s)
    (hg : AbsolutelyContinuousOn g s) : AbsolutelyContinuousOn (f + g) s := by
  apply squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (fun _ ↦ ?_)
    (by simpa using Filter.Tendsto.add hf hg)
  rw [← Finset.sum_add_distrib]
  gcongr
  exact dist_add_add_le _ _ _ _

/-- The negation of a function that is absolutely continuous on `s` is absolutely continuous on
`s`. -/
@[to_fun]
theorem AbsolutelyContinuousOn.neg (hf : AbsolutelyContinuousOn f s) :
    AbsolutelyContinuousOn (-f) s := by
  simpa [AbsolutelyContinuousOn] using hf

/-- The difference of two functions that are absolutely continuous on `s` is absolutely continuous
on `s`. -/
@[to_fun]
theorem AbsolutelyContinuousOn.sub (hf : AbsolutelyContinuousOn f s)
    (hg : AbsolutelyContinuousOn g s) : AbsolutelyContinuousOn (f - g) s := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar multiplication by a constant preserves `AbsolutelyContinuousOn`. -/
theorem AbsolutelyContinuousOn.const_smul {M : Type*} [SeminormedRing M] [Module M F]
    [NormSMulClass M F] (c : M) (hf : AbsolutelyContinuousOn f s) :
    AbsolutelyContinuousOn (fun x ↦ c • f x) s := by
  apply squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (fun _ ↦ ?_)
    (by simpa using Filter.Tendsto.const_mul ‖c‖ hf)
  simp [Finset.mul_sum, dist_smul₀]

/-- Multiplication by a real constant preserves `AbsolutelyContinuousOn` for real-valued
functions. -/
theorem AbsolutelyContinuousOn.const_mul {f : ℝ → ℝ} (c : ℝ) (hf : AbsolutelyContinuousOn f s) :
    AbsolutelyContinuousOn (fun x ↦ c * f x) s :=
  hf.const_smul c

end SeminormedAddCommGroup

section PiecewiseConvex

/-- A real-valued function `f : ℝ → ℝ` is *piecewise convex* on an interval `I : Set ℝ` if there
exists a monotone finite partition `P : Fin (N + 1) → EReal` (`0 < N`) whose open hull `(P 0, P N)`
lies in `I`, whose closed hull `[P 0, P N]` contains `I`, and such that on each subinterval piece
`{x ∈ I | P i.castSucc ≤ x ∧ x ≤ P i.succ}` (`i : Fin N`), `f` is either concave or convex. -/
@[expose]
def IsPiecewiseConvexOn (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∃ P : Fin (N + 1) → EReal,
    Monotone P ∧
    {x : ℝ | P 0 < (x : EReal) ∧ (x : EReal) < P (Fin.last N)} ⊆ I ∧
    I ⊆ {x : ℝ | P 0 ≤ (x : EReal) ∧ (x : EReal) ≤ P (Fin.last N)} ∧
    ∀ i : Fin N,
      ConcaveOn ℝ {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} f ∨
      ConvexOn ℝ {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} f

/-- Definitional expansion of `IsPiecewiseConvexOn`. -/
theorem isPiecewiseConvexOn_def {f : ℝ → ℝ} {I : Set ℝ} :
    IsPiecewiseConvexOn f I =
      (∃ N : ℕ, 0 < N ∧ ∃ P : Fin (N + 1) → EReal,
        Monotone P ∧
        {x : ℝ | P 0 < (x : EReal) ∧ (x : EReal) < P (Fin.last N)} ⊆ I ∧
        I ⊆ {x : ℝ | P 0 ≤ (x : EReal) ∧ (x : EReal) ≤ P (Fin.last N)} ∧
        ∀ i : Fin N,
          ConcaveOn ℝ {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} f ∨
          ConvexOn ℝ {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} f) := rfl

/-- Equivalence expansion of `IsPiecewiseConvexOn`. -/
theorem isPiecewiseConvexOn_iff {f : ℝ → ℝ} {I : Set ℝ} :
    IsPiecewiseConvexOn f I ↔
      ∃ N : ℕ, 0 < N ∧ ∃ P : Fin (N + 1) → EReal,
        Monotone P ∧
        {x : ℝ | P 0 < (x : EReal) ∧ (x : EReal) < P (Fin.last N)} ⊆ I ∧
        I ⊆ {x : ℝ | P 0 ≤ (x : EReal) ∧ (x : EReal) ≤ P (Fin.last N)} ∧
        ∀ i : Fin N,
          ConcaveOn ℝ {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} f ∨
          ConvexOn ℝ {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} f := Iff.rfl

/-- Any set `I` on which a function is piecewise convex is order-connected (an interval of `ℝ`). -/
theorem IsPiecewiseConvexOn.ordConnected {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsPiecewiseConvexOn f I) : I.OrdConnected := by
  obtain ⟨N, _, P, _, hsub₁, hsub₂, _⟩ := hf
  refine ⟨fun x hx y hy z hz ↦ ?_⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hxz
  · exact hx
  · rcases eq_or_lt_of_le hz.2 with rfl | hzy
    · exact hy
    · exact hsub₁ ⟨lt_of_le_of_lt (hsub₂ hx).1 (EReal.coe_lt_coe_iff.mpr hxz),
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hzy) (hsub₂ hy).2⟩

/-- Any set `I` on which a function is piecewise convex is convex in `ℝ`. -/
theorem IsPiecewiseConvexOn.convex {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsPiecewiseConvexOn f I) : Convex ℝ I :=
  hf.ordConnected.convex

private lemma ordConnected_ereal_bounds {I : Set ℝ} (hI : I.OrdConnected) (hne : I.Nonempty) :
    sInf (((↑) : ℝ → EReal) '' I) ≤ sSup (((↑) : ℝ → EReal) '' I) ∧
      {x : ℝ | sInf (((↑) : ℝ → EReal) '' I) < (x : EReal) ∧
        (x : EReal) < sSup (((↑) : ℝ → EReal) '' I)} ⊆ I ∧
      I ⊆ {x : ℝ | sInf (((↑) : ℝ → EReal) '' I) ≤ (x : EReal) ∧
        (x : EReal) ≤ sSup (((↑) : ℝ → EReal) '' I)} := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_mem : (x₀ : EReal) ∈ ((↑) : ℝ → EReal) '' I := mem_image_of_mem _ hx₀
  refine ⟨le_trans (sInf_le hx₀_mem) (le_sSup hx₀_mem), fun x ⟨hx₁, hx₂⟩ ↦ ?_,
    fun x hx ↦ ⟨sInf_le (mem_image_of_mem _ hx), le_sSup (mem_image_of_mem _ hx)⟩⟩
  obtain ⟨_, ⟨y₁, hy₁, rfl⟩, hy₁x⟩ := sInf_lt_iff.mp hx₁
  obtain ⟨_, ⟨y₂, hy₂, rfl⟩, hxy₂⟩ := lt_sSup_iff.mp hx₂
  exact hI.out hy₁ hy₂ ⟨(EReal.coe_lt_coe_iff.mp hy₁x).le, (EReal.coe_lt_coe_iff.mp hxy₂).le⟩

private lemma convexOn_of_subsingleton {I : Set ℝ} (hI : I.Subsingleton) (f : ℝ → ℝ) :
    ConvexOn ℝ I f := by
  have hord : I.OrdConnected :=
    ⟨fun x hx y hy z hz ↦ by
      have hxy : y = x := hI hy hx
      have hzx : z = x := le_antisymm (hxy ▸ hz.2) hz.1
      exact hzx ▸ hx⟩
  refine ⟨hord.convex, fun x hx y hy a b _ _ hab ↦ ?_⟩
  rw [hI hy hx]
  have hpx : a • x + b • x = x := by
    rw [smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]
  have hfx : a • f x + b • f x = f x := by
    rw [smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]
  rw [hpx, hfx]

/-- Negation preserves `IsPiecewiseConvexOn` by interchanging concave and convex pieces. -/
theorem IsPiecewiseConvexOn.neg {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsPiecewiseConvexOn f I) : IsPiecewiseConvexOn (-f) I := by
  obtain ⟨N, hN, P, hP, hsub₁, hsub₂, hpiece⟩ := hf
  refine ⟨N, hN, P, hP, hsub₁, hsub₂, fun i ↦ ?_⟩
  rcases hpiece i with h | h
  · exact Or.inr h.neg
  · exact Or.inl h.neg

/-- Every concave function on `I` is piecewise convex on `I`. -/
theorem isPiecewiseConvexOn_of_concaveOn {f : ℝ → ℝ} {I : Set ℝ}
    (hf : ConcaveOn ℝ I f) : IsPiecewiseConvexOn f I := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, Nat.zero_lt_one, fun _ ↦ 0, monotone_const,
      fun _ hx ↦ (lt_irrefl (0 : EReal) (lt_trans hx.1 hx.2)).elim, empty_subset _,
      fun _ ↦ Or.inl ?_⟩
    convert hf using 1; ext x; simp
  · obtain ⟨hle, hsub₁, hsub₂⟩ := ordConnected_ereal_bounds (convex_iff_ordConnected.mp hf.1) hne
    let P : Fin 2 → EReal := fun k ↦
      if k = 0 then sInf (((↑) : ℝ → EReal) '' I) else sSup (((↑) : ℝ → EReal) '' I)
    have hP : Monotone P := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [P, hle] at hij ⊢
    refine ⟨1, Nat.zero_lt_one, P, hP, by simpa [P] using hsub₁, by simpa [P] using hsub₂,
      fun i ↦ Or.inl ?_⟩
    fin_cases i
    convert hf using 1
    ext x
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, by simpa [P] using hsub₂ hx⟩⟩

/-- Every convex function on `I` is piecewise convex on `I`. -/
theorem isPiecewiseConvexOn_of_convexOn {f : ℝ → ℝ} {I : Set ℝ}
    (hf : ConvexOn ℝ I f) : IsPiecewiseConvexOn f I := by
  simpa only [neg_neg] using (isPiecewiseConvexOn_of_concaveOn hf.neg).neg

@[simp]
theorem isPiecewiseConvexOn_empty {f : ℝ → ℝ} : IsPiecewiseConvexOn f ∅ :=
  isPiecewiseConvexOn_of_convexOn (convexOn_of_subsingleton subsingleton_empty f)

@[simp]
theorem isPiecewiseConvexOn_singleton {f : ℝ → ℝ} {a : ℝ} : IsPiecewiseConvexOn f {a} :=
  isPiecewiseConvexOn_of_convexOn (convexOn_of_subsingleton subsingleton_singleton f)

/-- Every real-valued function on a subsingleton set is piecewise convex. -/
theorem IsPiecewiseConvexOn.of_subsingleton {f : ℝ → ℝ} {I : Set ℝ} (hI : I.Subsingleton) :
    IsPiecewiseConvexOn f I :=
  isPiecewiseConvexOn_of_convexOn (convexOn_of_subsingleton hI f)

/-- Congruence of `IsPiecewiseConvexOn` under pointwise equality on `I`. -/
theorem IsPiecewiseConvexOn.congr {f g : ℝ → ℝ} {I : Set ℝ}
    (hf : IsPiecewiseConvexOn f I) (hfg : Set.EqOn f g I) : IsPiecewiseConvexOn g I := by
  obtain ⟨N, hN, P, hP, hsub₁, hsub₂, hpiece⟩ := hf
  refine ⟨N, hN, P, hP, hsub₁, hsub₂, fun i ↦ ?_⟩
  have hfg_i : Set.EqOn f g {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} :=
    hfg.mono fun _ hx ↦ hx.1
  exact (hpiece i).imp (fun h ↦ h.congr hfg_i) (fun h ↦ h.congr hfg_i)

/-- Equivalence of `IsPiecewiseConvexOn` for functions agreeing on `I`. -/
theorem isPiecewiseConvexOn_congr {f g : ℝ → ℝ} {I : Set ℝ} (hfg : Set.EqOn f g I) :
    IsPiecewiseConvexOn f I ↔ IsPiecewiseConvexOn g I :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Restriction of `IsPiecewiseConvexOn` to an order-connected subinterval `J ⊆ I`. -/
theorem IsPiecewiseConvexOn.mono {f : ℝ → ℝ} {I J : Set ℝ}
    (hf : IsPiecewiseConvexOn f I) (hJI : J ⊆ I) (hJ : J.OrdConnected) :
    IsPiecewiseConvexOn f J := by
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · simp
  obtain ⟨N, hN, P, hP, _, hsub₂, hpiece⟩ := hf
  let a : EReal := sInf (((↑) : ℝ → EReal) '' J)
  let b : EReal := sSup (((↑) : ℝ → EReal) '' J)
  obtain ⟨hab, hJ_sub₁, hJ_sub₂⟩ := ordConnected_ereal_bounds hJ hJne
  have hP0_le_a : P 0 ≤ a := le_sInf (by rintro _ ⟨x, hx, rfl⟩; exact (hsub₂ (hJI hx)).1)
  have hb_le_PN : b ≤ P (Fin.last N) :=
    sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact (hsub₂ (hJI hx)).2)
  let Q : Fin (N + 1) → EReal := fun k ↦ max a (min b (P k))
  have hQ : Monotone Q := fun k₁ k₂ hk ↦ max_le_max_left a (min_le_min_left b (hP hk))
  have hQ0 : Q 0 = a := by
    dsimp only [Q]; rw [min_eq_right (le_trans hP0_le_a hab), max_eq_left hP0_le_a]
  have hQN : Q (Fin.last N) = b := by dsimp only [Q]; rw [min_eq_left hb_le_PN, max_eq_right hab]
  refine ⟨N, hN, Q, hQ, by simpa only [hQ0, hQN] using hJ_sub₁,
    by simpa only [hQ0, hQN] using hJ_sub₂, fun i ↦ ?_⟩
  let T : Set ℝ := {x ∈ J | Q i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ Q i.succ}
  by_cases hbP : b < P i.castSucc
  · refine Or.inr (convexOn_of_subsingleton (fun x hx y hy ↦ ?_) f)
    have hQi : Q i.castSucc = b := by dsimp only [Q]; rw [min_eq_left hbP.le, max_eq_right hab]
    have hQs : Q i.succ = b := by
      dsimp only [Q]; rw [min_eq_left (le_trans hbP.le (hP i.castSucc_le_succ)), max_eq_right hab]
    exact EReal.coe_injective
      ((le_antisymm (hQs ▸ hx.2.2) (hQi ▸ hx.2.1)).trans
        (le_antisymm (hQs ▸ hy.2.2) (hQi ▸ hy.2.1)).symm)
  · by_cases hPa : P i.succ < a
    · refine Or.inr (convexOn_of_subsingleton (fun x hx y hy ↦ ?_) f)
      have hle : P i.castSucc ≤ a := le_trans (hP i.castSucc_le_succ) hPa.le
      have hQi : Q i.castSucc = a := by
        dsimp only [Q]; rw [min_eq_right (le_trans hle hab), max_eq_left hle]
      have hQs : Q i.succ = a := by
        dsimp only [Q]; rw [min_eq_right (le_trans hPa.le hab), max_eq_left hPa.le]
      exact EReal.coe_injective
        ((le_antisymm (hQs ▸ hx.2.2) (hQi ▸ hx.2.1)).trans
          (le_antisymm (hQs ▸ hy.2.2) (hQi ▸ hy.2.1)).symm)
    · have hPi_le_Qi : P i.castSucc ≤ Q i.castSucc := by
        dsimp only [Q]; rw [min_eq_right (not_lt.mp hbP)]; exact le_max_right a _
      have hQs_le_Ps : Q i.succ ≤ P i.succ := max_le (not_lt.mp hPa) (min_le_right b _)
      have hT_ord : T.OrdConnected := ⟨fun x hx y hy z hz ↦
        ⟨hJ.out hx.1 hy.1 hz, le_trans hx.2.1 (EReal.coe_le_coe_iff.mpr hz.1),
          le_trans (EReal.coe_le_coe_iff.mpr hz.2) hy.2.2⟩⟩
      have hT_sub : T ⊆ {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} :=
        fun x hx ↦ ⟨hJI hx.1, le_trans hPi_le_Qi hx.2.1, le_trans hx.2.2 hQs_le_Ps⟩
      exact (hpiece i).imp (fun h ↦ h.subset hT_sub hT_ord.convex)
        (fun h ↦ h.subset hT_sub hT_ord.convex)

private lemma exists_coe_in_ereal_Ioo {u v : EReal} (huv : u < v) :
    ∃ r : ℝ, u < (r : EReal) ∧ (r : EReal) < v := by
  induction u using EReal.rec with
  | bot =>
    induction v using EReal.rec with
    | bot => exact (lt_irrefl _ huv).elim
    | coe c => exact ⟨c - 1, EReal.bot_lt_coe _, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨0, EReal.bot_lt_coe 0, EReal.coe_lt_top 0⟩
  | coe c₁ =>
    induction v using EReal.rec with
    | bot => exact (not_lt_bot huv).elim
    | coe c₂ =>
      have hc : c₁ < c₂ := EReal.coe_lt_coe_iff.mp huv
      exact ⟨(c₁ + c₂) / 2, EReal.coe_lt_coe_iff.mpr (by linarith),
        EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨c₁ + 1, EReal.coe_lt_coe_iff.mpr (by linarith), EReal.coe_lt_top _⟩
  | top => exact (not_top_lt huv).elim

private lemma ereal_partition_endpoints_eq {I : Set ℝ} (hI : I.Nontrivial) {N : ℕ}
    {P : Fin (N + 1) → EReal}
    (hsub₁ : {x : ℝ | P 0 < (x : EReal) ∧ (x : EReal) < P (Fin.last N)} ⊆ I)
    (hsub₂ : I ⊆ {x : ℝ | P 0 ≤ (x : EReal) ∧ (x : EReal) ≤ P (Fin.last N)}) :
    P 0 = sInf (((↑) : ℝ → EReal) '' I) ∧
      P (Fin.last N) = sSup (((↑) : ℝ → EReal) '' I) ∧
      P 0 < P (Fin.last N) := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hI
  have hpair : ∃ u ∈ I, ∃ v ∈ I, u < v := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x₁, hx₁, x₂, hx₂, h⟩
    · exact ⟨x₂, hx₂, x₁, hx₁, h⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hpair
  have hlt : P 0 < P (Fin.last N) :=
    lt_of_le_of_lt (hsub₂ hu).1 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr huv) (hsub₂ hv).2)
  have hP0_le : P 0 ≤ sInf (((↑) : ℝ → EReal) '' I) :=
    le_sInf (by rintro _ ⟨x, hx, rfl⟩; exact (hsub₂ hx).1)
  have hPN_ge : sSup (((↑) : ℝ → EReal) '' I) ≤ P (Fin.last N) :=
    sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact (hsub₂ hx).2)
  have hsInf_lt_PN : sInf (((↑) : ℝ → EReal) '' I) < P (Fin.last N) :=
    lt_of_le_of_lt (sInf_le (mem_image_of_mem _ hu))
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr huv) (hsub₂ hv).2)
  have hP0_lt_sSup : P 0 < sSup (((↑) : ℝ → EReal) '' I) :=
    lt_of_le_of_lt (hsub₂ hu).1
      (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr huv) (le_sSup (mem_image_of_mem _ hv)))
  refine ⟨le_antisymm hP0_le ?_, le_antisymm ?_ hPN_ge, hlt⟩
  · by_contra! hP0_lt
    obtain ⟨r, hr₁, hr₂⟩ := exists_coe_in_ereal_Ioo hP0_lt
    exact not_le_of_gt hr₂ (sInf_le (mem_image_of_mem _ (hsub₁ ⟨hr₁, lt_trans hr₂ hsInf_lt_PN⟩)))
  · by_contra! hPN_gt
    obtain ⟨r, hr₁, hr₂⟩ := exists_coe_in_ereal_Ioo hPN_gt
    exact not_le_of_gt hr₁ (le_sSup (mem_image_of_mem _ (hsub₁ ⟨lt_trans hP0_lt_sSup hr₁, hr₂⟩)))

/-- Extraction of a strictly monotone finite `EReal` partition on a nontrivial interval `I` from
`IsPiecewiseConvexOn f I`. -/
theorem IsPiecewiseConvexOn.exists_strictMono {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsPiecewiseConvexOn f I) (hI : I.Nontrivial) :
    ∃ N : ℕ, 0 < N ∧ ∃ P : Fin (N + 1) → EReal,
      StrictMono P ∧
      P 0 = sInf (((↑) : ℝ → EReal) '' I) ∧
      P (Fin.last N) = sSup (((↑) : ℝ → EReal) '' I) ∧
      {x : ℝ | P 0 < (x : EReal) ∧ (x : EReal) < P (Fin.last N)} ⊆ I ∧
      I ⊆ {x : ℝ | P 0 ≤ (x : EReal) ∧ (x : EReal) ≤ P (Fin.last N)} ∧
      ∀ i : Fin N,
        ConcaveOn ℝ {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} f ∨
        ConvexOn ℝ {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} f := by
  obtain ⟨N, _, P, hP, hsub₁, hsub₂, hpiece⟩ := hf
  obtain ⟨hP0, hPN, hPlt⟩ := ereal_partition_endpoints_eq hI hsub₁ hsub₂
  classical
  let S : Finset EReal := Finset.univ.image P
  have hP0_mem : P 0 ∈ S := Finset.mem_image_of_mem P (Finset.mem_univ 0)
  have hPN_mem : P (Fin.last N) ∈ S := Finset.mem_image_of_mem P (Finset.mem_univ (Fin.last N))
  have hcard : 1 < S.card := Finset.one_lt_card.mpr ⟨P 0, hP0_mem, P (Fin.last N), hPN_mem, hPlt.ne⟩
  let M : ℕ := S.card - 1
  have hM : 0 < M := by omega
  have hSM : S.card = M + 1 := by omega
  let e := S.orderEmbOfFin hSM
  let Q : Fin (M + 1) → EReal := fun k ↦ e k
  have hQ_strict : StrictMono Q := e.strictMono
  have hQ_mem : ∀ k : Fin (M + 1), Q k ∈ S := fun k ↦ Finset.orderEmbOfFin_mem S hSM k
  have hS_surj : ∀ s ∈ S, ∃ k : Fin (M + 1), Q k = s := fun s hs ↦ by
    have hs_range : s ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin S hSM]
    exact hs_range
  have hQ0 : Q 0 = P 0 := by
    obtain ⟨k₀, hk₀⟩ := hS_surj (P 0) hP0_mem
    obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp (hQ_mem 0)
    exact le_antisymm (hk₀ ▸ hQ_strict.monotone (Fin.zero_le k₀)) (hj₀ ▸ hP (Fin.zero_le j₀))
  have hQM : Q (Fin.last M) = P (Fin.last N) := by
    obtain ⟨k₁, hk₁⟩ := hS_surj (P (Fin.last N)) hPN_mem
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp (hQ_mem (Fin.last M))
    exact le_antisymm (hj₁ ▸ hP (Fin.le_last j₁)) (hk₁ ▸ hQ_strict.monotone (Fin.le_last k₁))
  refine ⟨M, hM, Q, hQ_strict, hQ0.trans hP0, hQM.trans hPN,
    by simpa only [hQ0, hQM] using hsub₁, by simpa only [hQ0, hQM] using hsub₂, fun k ↦ ?_⟩
  let A : Finset (Fin (N + 1)) := {j | P j ≤ Q k.castSucc}
  have h0A : (0 : Fin (N + 1)) ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, ← hQ0]
    exact hQ_strict.monotone (Fin.zero_le _)
  let j₀ : Fin (N + 1) := A.max' ⟨0, h0A⟩
  have hj₀_le_Q : P j₀ ≤ Q k.castSucc := (Finset.mem_filter.mp (Finset.max'_mem A ⟨0, h0A⟩)).2
  have hQ_le_j₀ : Q k.castSucc ≤ P j₀ := by
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.mp (hQ_mem k.castSucc)
    exact hj₁ ▸ hP (Finset.le_max' A j₁ (by simp [A, hj₁]))
  have hPj₀ : P j₀ = Q k.castSucc := le_antisymm hj₀_le_Q hQ_le_j₀
  have hj₀_lt_last : j₀ < Fin.last N := lt_of_le_of_ne (Fin.le_last j₀) fun h ↦ by
    have hlt_k : Q k.castSucc < Q (Fin.last M) :=
      lt_of_lt_of_le (hQ_strict k.castSucc_lt_succ) (hQ_strict.monotone (Fin.le_last k.succ))
    rw [hQM, ← h, hPj₀] at hlt_k; exact lt_irrefl _ hlt_k
  let i : Fin N := ⟨j₀.1, hj₀_lt_last⟩
  have hi_cast : i.castSucc = j₀ := rfl
  have hi_succ_notMem : i.succ ∉ A := fun hmem ↦ by
    have hle : i.succ ≤ j₀ := Finset.le_max' A i.succ hmem
    exact not_lt_of_ge hle (hi_cast ▸ i.castSucc_lt_succ)
  have hQk_lt_Ps : Q k.castSucc < P i.succ := by simpa [A] using hi_succ_notMem
  have hPs_le_Qks : P i.succ ≤ Q k.succ := by
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.mp (hQ_mem k.succ)
    have hj₀_lt_j₂ : j₀ < j₂ := by
      by_contra! hle
      exact not_lt_of_ge (hj₂ ▸ le_trans (hP hle) hj₀_le_Q) (hQ_strict k.castSucc_lt_succ)
    exact hj₂ ▸ hP (hj₀_lt_j₂ : i.succ ≤ j₂)
  have hPs_eq_Qks : P i.succ = Q k.succ := le_antisymm hPs_le_Qks (by
    obtain ⟨m, hm⟩ := hS_surj (P i.succ) (Finset.mem_image_of_mem P (Finset.mem_univ _))
    rw [← hm] at hQk_lt_Ps ⊢
    exact hQ_strict.monotone (hQ_strict.lt_iff_lt.mp hQk_lt_Ps))
  have hset_eq : {x ∈ I | Q k.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ Q k.succ} =
      {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} := by
    rw [hi_cast, hPj₀, hPs_eq_Qks]
  exact hset_eq ▸ hpiece i

/-- On a nontrivial order-connected interval `I`, `IsPiecewiseConvexOn f I` is equivalent to the
existence of a strictly monotone partition `P : Fin (N + 1) → EReal` running from `sInf I` to
`sSup I` on whose pieces `f` is concave or convex. -/
theorem isPiecewiseConvexOn_iff_strictMono_of_ordConnected {f : ℝ → ℝ} {I : Set ℝ}
    (hI : I.Nontrivial) (hI_ord : I.OrdConnected) :
    IsPiecewiseConvexOn f I ↔
      ∃ N : ℕ, 0 < N ∧ ∃ P : Fin (N + 1) → EReal,
        StrictMono P ∧
        P 0 = sInf (((↑) : ℝ → EReal) '' I) ∧
        P (Fin.last N) = sSup (((↑) : ℝ → EReal) '' I) ∧
        ∀ i : Fin N,
          ConcaveOn ℝ {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} f ∨
          ConvexOn ℝ {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} f := by
  constructor
  · intro hf
    obtain ⟨N, hN, P, hP, hP0, hPN, _, _, hpiece⟩ := hf.exists_strictMono hI
    exact ⟨N, hN, P, hP, hP0, hPN, hpiece⟩
  · rintro ⟨N, hN, P, hP, hP0, hPN, hpiece⟩
    obtain ⟨_, hsub₁, hsub₂⟩ := ordConnected_ereal_bounds hI_ord hI.nonempty
    exact ⟨N, hN, P, hP.monotone, by simpa only [hP0, hPN] using hsub₁,
      by simpa only [hP0, hPN] using hsub₂, hpiece⟩

/-- Characterization of `IsPiecewiseConvexOn f I` for any nontrivial set `I ⊆ ℝ` via
order-connectedness and a strictly monotone finite `EReal` partition from `sInf I` to `sSup I`. -/
theorem isPiecewiseConvexOn_iff_strictMono {f : ℝ → ℝ} {I : Set ℝ} (hI : I.Nontrivial) :
    IsPiecewiseConvexOn f I ↔
      I.OrdConnected ∧
        ∃ N : ℕ, 0 < N ∧ ∃ P : Fin (N + 1) → EReal,
          StrictMono P ∧
          P 0 = sInf (((↑) : ℝ → EReal) '' I) ∧
          P (Fin.last N) = sSup (((↑) : ℝ → EReal) '' I) ∧
          ∀ i : Fin N,
            ConcaveOn ℝ {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} f ∨
            ConvexOn ℝ {x ∈ I | P i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ P i.succ} f :=
  ⟨fun hf ↦ ⟨hf.ordConnected,
    (isPiecewiseConvexOn_iff_strictMono_of_ordConnected hI hf.ordConnected).mp hf⟩,
    fun ⟨hord, h⟩ ↦ (isPiecewiseConvexOn_iff_strictMono_of_ordConnected hI hord).mpr h⟩

/-- On a nontrivial compact interval `Icc a b` (`a < b`), `IsPiecewiseConvexOn` is equivalent to
the existence of a strictly monotone real partition `a = P 0 < P 1 < ⋯ < P N = b` such that `f` is
concave or convex on each subinterval `Icc (P i.castSucc) (P i.succ)`. -/
theorem isPiecewiseConvexOn_Icc_iff {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    IsPiecewiseConvexOn f (Icc a b) ↔
      ∃ N : ℕ, 0 < N ∧ ∃ P : Fin (N + 1) → ℝ,
        StrictMono P ∧ P 0 = a ∧ P (Fin.last N) = b ∧
        ∀ i : Fin N,
          ConcaveOn ℝ (Icc (P i.castSucc) (P i.succ)) f ∨
          ConvexOn ℝ (Icc (P i.castSucc) (P i.succ)) f := by
  have hnt : (Icc a b).Nontrivial :=
    ⟨a, left_mem_Icc.mpr hab.le, b, right_mem_Icc.mpr hab.le, hab.ne⟩
  rw [isPiecewiseConvexOn_iff_strictMono_of_ordConnected hnt ordConnected_Icc]
  have hsInf : sInf (((↑) : ℝ → EReal) '' Icc a b) = (a : EReal) :=
    le_antisymm (sInf_le (mem_image_of_mem _ (left_mem_Icc.mpr hab.le)))
      (le_sInf (by rintro _ ⟨x, hx, rfl⟩; exact EReal.coe_le_coe_iff.mpr hx.1))
  have hsSup : sSup (((↑) : ℝ → EReal) '' Icc a b) = (b : EReal) :=
    le_antisymm (sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact EReal.coe_le_coe_iff.mpr hx.2))
      (le_sSup (mem_image_of_mem _ (right_mem_Icc.mpr hab.le)))
  rw [hsInf, hsSup]
  constructor
  · rintro ⟨N, hN, Q, hQ, hQ0, hQN, hpiece⟩
    have hQ_coe : ∀ k : Fin (N + 1), ((Q k).toReal : EReal) = Q k := fun k ↦
      EReal.coe_toReal
        (ne_of_lt (lt_of_le_of_lt (hQN ▸ hQ.monotone (Fin.le_last k)) (EReal.coe_lt_top b)))
        (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe a) (hQ0 ▸ hQ.monotone (Fin.zero_le k))))
    let P : Fin (N + 1) → ℝ := fun k ↦ (Q k).toReal
    have hP : StrictMono P := fun k₁ k₂ hk ↦
      EReal.coe_lt_coe_iff.mp (by simpa only [P, hQ_coe] using hQ hk)
    have hP0 : P 0 = a := by simp [P, hQ0]
    have hPN : P (Fin.last N) = b := by simp [P, hQN]
    refine ⟨N, hN, P, hP, hP0, hPN, fun i ↦ ?_⟩
    have hset : {x ∈ Icc a b | Q i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ Q i.succ} =
        Icc (P i.castSucc) (P i.succ) := by
      ext x
      have hQP_i : Q i.castSucc = (P i.castSucc : EReal) := (hQ_coe i.castSucc).symm
      have hQP_s : Q i.succ = (P i.succ : EReal) := (hQ_coe i.succ).symm
      simp only [Set.mem_ofPred_eq, mem_Icc, hQP_i, hQP_s, EReal.coe_le_coe_iff]
      exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨⟨le_trans (hP0 ▸ hP.monotone (Fin.zero_le _)) hx.1,
        le_trans hx.2 (hPN ▸ hP.monotone (Fin.le_last _))⟩, hx⟩⟩
    simpa only [hset] using hpiece i
  · rintro ⟨N, hN, P, hP, hP0, hPN, hpiece⟩
    let Q : Fin (N + 1) → EReal := fun k ↦ (P k : EReal)
    refine ⟨N, hN, Q, fun k₁ k₂ hk ↦ EReal.coe_lt_coe_iff.mpr (hP hk),
      by simp [Q, hP0], by simp [Q, hPN], fun i ↦ ?_⟩
    have hset : {x ∈ Icc a b | Q i.castSucc ≤ (x : EReal) ∧ (x : EReal) ≤ Q i.succ} =
        Icc (P i.castSucc) (P i.succ) := by
      ext x
      simp only [Q, Set.mem_ofPred_eq, mem_Icc, EReal.coe_le_coe_iff]
      exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨⟨le_trans (hP0 ▸ hP.monotone (Fin.zero_le _)) hx.1,
        le_trans hx.2 (hPN ▸ hP.monotone (Fin.le_last _))⟩, hx⟩⟩
    simpa only [hset] using hpiece i

end PiecewiseConvex

end Papers.arxiv_1011_6471

end
