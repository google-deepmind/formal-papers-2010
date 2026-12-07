module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kai Yang and Chenhong Zhu,
"From Uniform Continuity to Absolute Continuity", arXiv:1011.6471 (v2),
https://arxiv.org/abs/1011.6471. Original paper copyright (c) 2010 the author(s),
licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
without warranties (Sections 5–6; see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1011_6471.Defs
public import TauCeti.Analysis.SpecialFunctions.CantorFunction

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Papers.arxiv_1011_6471.ChordSlope

/-!
# From Uniform Continuity to Absolute Continuity for Piecewise Convex Functions

This module proves the main results on upgrading uniform continuity to absolute continuity under
convexity hypotheses on real intervals (bounded or unbounded; open, closed, or half-open), together
with concrete applications and sharpness witnesses:

1. Every uniformly continuous function `f : ℝ → ℝ` on `I ⊆ ℝ` that is monotone or antitone and
   concave or convex on `I` is absolutely continuous on `I`.
2. Every uniformly continuous piecewise convex function `f : ℝ → ℝ` on an interval `I ⊆ ℝ` is
   absolutely continuous on `I` (and hence `AbsolutelyContinuousOnInterval f a b` when `I` is a
   compact interval).
3. As a corollary, the Cantor–Lebesgue function `TauCeti.cantorFunction` is not piecewise convex on
   `[0, 1]`.
4. Concrete applications to `Real.sqrt` on `[0, +∞)` and `[0, c]` (absolutely continuous on an
   unbounded interval and non-Lipschitz on `[0, c]` for `c > 0`), as well as the multi-piece cusp
   witness `sqrtAbs x = √|x|` on `[-1, 1]`, which is absolutely continuous via the piecewise convex
   criterion while being neither monotone, antitone, convex, concave, nor Lipschitz on `[-1, 1]`.

## Main declarations

- `absolutelyContinuousOn_of_monotone_of_concaveOn_or_convexOn`,
  `absolutelyContinuousOnInterval_of_monotone_of_concaveOn_or_convexOn`,
  `absolutelyContinuousOnInterval_of_monotone_of_concaveOn_or_convexOn_Icc`: uniform continuity plus
  monotonicity (or antitonicity) and concavity (or convexity) imply absolute continuity.
- `absolutelyContinuousOn_of_uniformContinuousOn_of_concaveOn_or_convexOn`: uniform continuity plus
  concavity or convexity on a single interval piece imply absolute continuity.
- `absolutelyContinuousOn_of_uniformContinuousOn_of_isPiecewiseConvexOn`,
  `absolutelyContinuousOnInterval_of_uniformContinuousOn_of_isPiecewiseConvexOn`,
  `absolutelyContinuousOnInterval_of_uniformContinuousOn_of_isPiecewiseConvexOn_Icc`: uniform
  continuity plus piecewise convexity imply absolute continuity.
- `not_isPiecewiseConvexOn_cantorFunction_Icc`: `TauCeti.cantorFunction` is not piecewise convex on
  `[0, 1]`.
- `uniformContinuousOn_sqrt_Ici`, `isPiecewiseConvexOn_sqrt_Ici`,
  `absolutelyContinuousOn_sqrt_Ici`, `uniformContinuousOn_sqrt_Icc`,
  `isPiecewiseConvexOn_sqrt_Icc`, `absolutelyContinuousOn_sqrt_Icc`,
  `not_lipschitzOnWith_sqrt_Icc`: uniform continuity, piecewise convexity, absolute continuity, and
  failure of Lipschitz continuity for `Real.sqrt` on `[0, +∞)` and `[0, c]`.
- `sqrtAbs`, `sqrtAbs_def`, `sqrtAbs_apply`, `uniformContinuousOn_sqrtAbs_Icc`,
  `isPiecewiseConvexOn_sqrtAbs_Icc`, `absolutelyContinuousOnInterval_sqrtAbs`,
  `not_monotoneOn_sqrtAbs_Icc`, `not_antitoneOn_sqrtAbs_Icc`, `not_convexOn_sqrtAbs_Icc`,
  `not_concaveOn_sqrtAbs_Icc`, `not_lipschitzOnWith_sqrtAbs_Icc`: the genuine two-piece non-monotone
  non-Lipschitz witness `x ↦ √|x|` on `[-1, 1]`.

## Source correspondence

- Lemma 2 (`From_Uniform_Continuity_to_Absolute_Continuity.tex`, lines 141–170):
  `absolutelyContinuousOn_of_monotone_of_concaveOn_or_convexOn`,
  `absolutelyContinuousOnInterval_of_monotone_of_concaveOn_or_convexOn`,
  `absolutelyContinuousOnInterval_of_monotone_of_concaveOn_or_convexOn_Icc`.
- Theorem 1 (`From_Uniform_Continuity_to_Absolute_Continuity.tex`, lines 83–86 and 194–230):
  `absolutelyContinuousOn_of_uniformContinuousOn_of_concaveOn_or_convexOn`,
  `absolutelyContinuousOn_of_uniformContinuousOn_of_isPiecewiseConvexOn`,
  `absolutelyContinuousOnInterval_of_uniformContinuousOn_of_isPiecewiseConvexOn`,
  `absolutelyContinuousOnInterval_of_uniformContinuousOn_of_isPiecewiseConvexOn_Icc`.
- Remark on `f(x) = √x` and the Cantor function
  (`From_Uniform_Continuity_to_Absolute_Continuity.tex`, lines 90–96 and 181–187):
  `not_isPiecewiseConvexOn_cantorFunction_Icc`, `uniformContinuousOn_sqrt_Ici`,
  `isPiecewiseConvexOn_sqrt_Ici`, `absolutelyContinuousOn_sqrt_Ici`,
  `uniformContinuousOn_sqrt_Icc`, `isPiecewiseConvexOn_sqrt_Icc`,
  `absolutelyContinuousOn_sqrt_Icc`, `not_lipschitzOnWith_sqrt_Icc`, and the multi-piece witness
  `sqrtAbs` (`absolutelyContinuousOnInterval_sqrtAbs`).

## Implementation notes

- In the proof that monotone convex/concave uniformly continuous functions are absolutely
  continuous, nonoverlapping subintervals `(x i, y i)` of lengths `σ i = y i - x i` are packed into
  a contiguous chain `z : Fin (n + 1) → ℝ` anchored at `x 0` (in the antitone-increment case) or at
  `y (Fin.last m)` (in the monotone-increment case); order-connectedness of `I` (derived from
  convexity of `I`) guarantees that all intermediate points `z k` remain in `I`.
- On a single convex or concave piece `J`, continuity from `UniformContinuousOn.continuousOn` allows
  splitting any non-monotone piece at an interior global extremum `c ∈ J` into `J ∩ Iic c` and
  `J ∩ Ici c`, after which `AbsolutelyContinuousOn.of_inter_Iic_Ici` and
  `AbsolutelyContinuousOn.of_partition` assemble absolute continuity across the full partition.
-/

public section

namespace Papers.arxiv_1011_6471

open Set
open scoped Topology NNReal

/-! ### Monotone concave or convex functions -/

private lemma sum_sub_succ_castSucc {n : ℕ} (g : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (g i.succ - g i.castSucc) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hstep := ih (fun k ↦ g k.castSucc)
    simp only [Fin.castSucc_zero] at hstep
    simp only [Fin.succ_castSucc]
    rw [hstep, Fin.succ_last]
    ring

private lemma sum_abs_sub_eq_of_monotoneOn {f : ℝ → ℝ} {I : Set ℝ} {n : ℕ}
    (hf : MonotoneOn f I) {z : Fin (n + 1) → ℝ}
    (hz_mono : Monotone z) (hz_mem : ∀ k, z k ∈ I) :
    ∑ i : Fin n, |f (z i.succ) - f (z i.castSucc)| = |f (z (Fin.last n)) - f (z 0)| := by
  have h0_le_last : z 0 ≤ z (Fin.last n) := hz_mono (Fin.zero_le _)
  have hterm : ∀ i : Fin n,
      |f (z i.succ) - f (z i.castSucc)| = f (z i.succ) - f (z i.castSucc) := fun i ↦
    abs_of_nonneg (sub_nonneg.mpr (hf (hz_mem _) (hz_mem _) (hz_mono i.castSucc_le_succ)))
  simp_rw [hterm]
  rw [sum_sub_succ_castSucc (fun k ↦ f (z k)),
    abs_of_nonneg (sub_nonneg.mpr (hf (hz_mem 0) (hz_mem _) h0_le_last))]

private lemma sum_abs_sub_eq_of_monotone {f : ℝ → ℝ} {I : Set ℝ} {n : ℕ}
    (hmono : MonotoneOn f I ∨ AntitoneOn f I) {z : Fin (n + 1) → ℝ}
    (hz_mono : Monotone z) (hz_mem : ∀ k, z k ∈ I) :
    ∑ i : Fin n, |f (z i.succ) - f (z i.castSucc)| = |f (z (Fin.last n)) - f (z 0)| := by
  rcases hmono with hf | hf
  · exact sum_abs_sub_eq_of_monotoneOn hf hz_mono hz_mem
  · have h := sum_abs_sub_eq_of_monotoneOn hf.neg hz_mono hz_mem
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using h

private lemma sum_dist_lt_of_packed_chain {f : ℝ → ℝ} {I : Set ℝ} {ε δ : ℝ}
    (hI : I.OrdConnected) (hmono : MonotoneOn f I ∨ AntitoneOn f I)
    (hδ : ∀ x ∈ I, ∀ y ∈ I, dist x y < δ → dist (f x) (f y) < ε)
    {m : ℕ} {x y : Fin (m + 1) → ℝ}
    (hmem : ∀ i, x i ∈ I ∧ y i ∈ I) (hlt : ∀ i, x i < y i)
    (hsum : ∑ i, (y i - x i) < δ)
    {z : Fin (m + 2) → ℝ}
    (hz_step : ∀ i : Fin (m + 1), z i.succ = z i.castSucc + (y i - x i))
    (hz0 : x 0 ≤ z 0) (hz_last : z (Fin.last (m + 1)) ≤ y (Fin.last m))
    (hinc : ∀ i : Fin (m + 1),
      (∀ k, z k ∈ I) →
        chordAbsDiff f (y i - x i) (x i) ≤ chordAbsDiff f (y i - x i) (z i.castSucc)) :
    ∑ i, dist (f (x i)) (f (y i)) < ε := by
  have hz_strict : StrictMono z := by
    refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
    rw [hz_step i]
    linarith [hlt i]
  have hz_mono : Monotone z := hz_strict.monotone
  have hz_mem : ∀ k : Fin (m + 2), z k ∈ I := fun k ↦
    hI.out (hmem 0).1 (hmem (Fin.last m)).2
      ⟨hz0.trans (hz_mono (Fin.zero_le k)), (hz_mono (Fin.le_last k)).trans hz_last⟩
  have hz_len : z (Fin.last (m + 1)) - z 0 = ∑ i : Fin (m + 1), (y i - x i) := by
    rw [← sum_sub_succ_castSucc z]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linarith [hz_step i]
  have hdist_z : dist (z (Fin.last (m + 1))) (z 0) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hz_mono (Fin.zero_le _))), hz_len]
    exact hsum
  calc
    ∑ i : Fin (m + 1), dist (f (x i)) (f (y i))
        = ∑ i : Fin (m + 1), chordAbsDiff f (y i - x i) (x i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Real.dist_eq, abs_sub_comm, chordAbsDiff_apply, add_sub_cancel]
    _ ≤ ∑ i : Fin (m + 1), chordAbsDiff f (y i - x i) (z i.castSucc) :=
          Finset.sum_le_sum fun i _ ↦ hinc i hz_mem
    _ = ∑ i : Fin (m + 1), |f (z i.succ) - f (z i.castSucc)| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [chordAbsDiff_apply, ← hz_step i]
    _ = |f (z (Fin.last (m + 1))) - f (z 0)| :=
          sum_abs_sub_eq_of_monotone hmono hz_mono hz_mem
    _ = dist (f (z (Fin.last (m + 1)))) (f (z 0)) := (Real.dist_eq _ _).symm
    _ < ε := hδ _ (hz_mem _) _ (hz_mem 0) hdist_z

/-- If `f : ℝ → ℝ` is monotone or antitone, concave or convex, and uniformly continuous on `I`,
then `f` is absolutely continuous on `I`. -/
theorem absolutelyContinuousOn_of_monotone_of_concaveOn_or_convexOn {f : ℝ → ℝ} {I : Set ℝ}
    (hmono : MonotoneOn f I ∨ AntitoneOn f I)
    (hconv : ConcaveOn ℝ I f ∨ ConvexOn ℝ I f)
    (huc : UniformContinuousOn f I) :
    AbsolutelyContinuousOn f I := by
  have hI : I.OrdConnected := hconv.elim (·.1.ordConnected) (·.1.ordConnected)
  rw [absolutelyContinuousOn_iff_strictMono]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨δ, hδ_pos, fun n x y hmem hlt hord hsum ↦ ?_⟩
  rcases n with _ | m
  · simp [hε]
  rcases forall_monotoneOn_or_forall_antitoneOn_chordAbsDiff hmono hconv with hG_mono | hG_anti
  · let S (p : ℕ) : Finset (Fin (m + 1)) := Finset.univ.filter (fun j ↦ p ≤ j.1)
    let z : Fin (m + 2) → ℝ := fun k ↦ y (Fin.last m) - ∑ j ∈ S k.1, (y j - x j)
    have hz_step : ∀ i : Fin (m + 1), z i.succ = z i.castSucc + (y i - x i) := fun i ↦ by
      have hset : S i.1 = insert i (S (i.1 + 1)) := by
        ext j
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotMem : i ∉ S (i.1 + 1) := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      dsimp only [z]
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [hset, Finset.sum_insert hnotMem]
      ring
    have hz_last_eq : z (Fin.last (m + 1)) = y (Fin.last m) := by
      have hempty : S (m + 1) = ∅ := by
        ext j
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      dsimp only [z]
      simp only [Fin.val_last, hempty, Finset.sum_empty, sub_zero]
    have hy_le_z : ∀ (d : ℕ) (i : Fin (m + 1)), m - i.1 = d → y i ≤ z i.succ := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have hilast : i = Fin.last m := by ext; simp; omega
        rw [hilast, Fin.succ_last, hz_last_eq]
      | succ d ih =>
        intro i hi
        let i' : Fin (m + 1) := ⟨i.1 + 1, by omega⟩
        have hi'_succ : y i' ≤ z i'.succ := ih i' (by dsimp [i']; omega)
        have hcast : i'.castSucc = i.succ := by ext; simp [i']
        have hstep := hz_step i'
        have hord_i : y i ≤ x i' := hord i i' (by rw [Fin.lt_def]; dsimp [i']; omega)
        rw [hcast] at hstep
        linarith
    have hx_le_z : ∀ i : Fin (m + 1), x i ≤ z i.castSucc := fun i ↦ by
      have hy := hy_le_z (m - i.1) i rfl
      linarith [hz_step i]
    refine sum_dist_lt_of_packed_chain hI hmono hδ hmem hlt hsum hz_step (hx_le_z 0)
      hz_last_eq.le fun i hz_mem ↦ ?_
    exact hG_mono (sub_pos.mpr (hlt i))
      ⟨(hmem i).1, by rw [add_sub_cancel]; exact (hmem i).2⟩
      ⟨hz_mem i.castSucc, by rw [← hz_step i]; exact hz_mem i.succ⟩
      (hx_le_z i)
  · let T (p : ℕ) : Finset (Fin (m + 1)) := Finset.univ.filter (fun j ↦ j.1 < p)
    let z : Fin (m + 2) → ℝ := fun k ↦ x 0 + ∑ j ∈ T k.1, (y j - x j)
    have hz_step : ∀ i : Fin (m + 1), z i.succ = z i.castSucc + (y i - x i) := fun i ↦ by
      have hset : T (i.1 + 1) = insert i (T i.1) := by
        ext j
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotMem : i ∉ T i.1 := by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      dsimp only [z]
      simp only [Fin.val_succ, Fin.val_castSucc]
      rw [hset, Finset.sum_insert hnotMem]
      ring
    have hz0_eq : z 0 = x 0 := by simp [z, T]
    have hz_le_x : ∀ (q : ℕ) (hq : q < m + 1), z ⟨q, by omega⟩ ≤ x ⟨q, hq⟩ := by
      intro q
      induction q with
      | zero =>
        intro _
        exact hz0_eq.le
      | succ q ih =>
        intro hq
        let j : Fin (m + 1) := ⟨q, by omega⟩
        let j' : Fin (m + 1) := ⟨q + 1, hq⟩
        have hj_ih : z j.castSucc ≤ x j := ih (by omega)
        have hstep : z j.succ = z j.castSucc + (y j - x j) := hz_step j
        have hord_j : y j ≤ x j' := hord j j' (by rw [Fin.lt_def]; dsimp [j, j']; omega)
        have hsucc_eq : (⟨q + 1, by omega⟩ : Fin (m + 2)) = j.succ := rfl
        rw [hsucc_eq]
        linarith
    have hz_cast_le_x : ∀ i : Fin (m + 1), z i.castSucc ≤ x i := fun i ↦ hz_le_x i.1 i.2
    have hz_last_le : z (Fin.last (m + 1)) ≤ y (Fin.last m) := by
      rw [← Fin.succ_last, hz_step (Fin.last m)]
      linarith [hz_cast_le_x (Fin.last m)]
    refine sum_dist_lt_of_packed_chain hI hmono hδ hmem hlt hsum hz_step hz0_eq.ge hz_last_le
      fun i hz_mem ↦ ?_
    exact hG_anti (sub_pos.mpr (hlt i))
      ⟨hz_mem i.castSucc, by rw [← hz_step i]; exact hz_mem i.succ⟩
      ⟨(hmem i).1, by rw [add_sub_cancel]; exact (hmem i).2⟩
      (hz_cast_le_x i)

/-- Closed-interval (`uIcc a b`) specialization: if `f` is monotone or antitone, concave or convex,
and uniformly continuous on `uIcc a b`, then `f` is absolutely continuous between `a` and `b`. -/
theorem absolutelyContinuousOnInterval_of_monotone_of_concaveOn_or_convexOn {f : ℝ → ℝ} {a b : ℝ}
    (hmono : MonotoneOn f (uIcc a b) ∨ AntitoneOn f (uIcc a b))
    (hconv : ConcaveOn ℝ (uIcc a b) f ∨ ConvexOn ℝ (uIcc a b) f)
    (huc : UniformContinuousOn f (uIcc a b)) :
    AbsolutelyContinuousOnInterval f a b :=
  absolutelyContinuousOn_uIcc_iff.mp
    (absolutelyContinuousOn_of_monotone_of_concaveOn_or_convexOn hmono hconv huc)

/-- Ordered closed-interval (`Icc a b`, `a ≤ b`) specialization: if `f` is monotone or antitone,
concave or convex, and uniformly continuous on `Icc a b`, then `f` is absolutely continuous on
`[a, b]`. -/
theorem absolutelyContinuousOnInterval_of_monotone_of_concaveOn_or_convexOn_Icc
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hmono : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b))
    (hconv : ConcaveOn ℝ (Icc a b) f ∨ ConvexOn ℝ (Icc a b) f)
    (huc : UniformContinuousOn f (Icc a b)) :
    AbsolutelyContinuousOnInterval f a b :=
  (absolutelyContinuousOn_Icc_iff hab).mp
    (absolutelyContinuousOn_of_monotone_of_concaveOn_or_convexOn hmono hconv huc)

/-! ### Piecewise convex functions -/

/-- If `f : ℝ → ℝ` is uniformly continuous and either concave or convex on `J`, then `f` is
absolutely continuous on `J`. -/
theorem absolutelyContinuousOn_of_uniformContinuousOn_of_concaveOn_or_convexOn
    {f : ℝ → ℝ} {J : Set ℝ}
    (huc : UniformContinuousOn f J) (hconv : ConcaveOn ℝ J f ∨ ConvexOn ℝ J f) :
    AbsolutelyContinuousOn f J := by
  rcases hconv with hconc | hcvx
  · rcases exists_split_monotoneOn_antitoneOn_of_concaveOn huc.continuousOn hconc with
      hmono | ⟨c, hcJ, hleft, hright⟩
    · exact absolutelyContinuousOn_of_monotone_of_concaveOn_or_convexOn hmono (Or.inl hconc) huc
    · refine AbsolutelyContinuousOn.of_inter_Iic_Ici hcJ ?_ ?_
      · exact absolutelyContinuousOn_of_monotone_of_concaveOn_or_convexOn (Or.inl hleft)
          (Or.inl (hconc.subset inter_subset_left (hconc.1.inter (convex_Iic c))))
          (huc.mono inter_subset_left)
      · exact absolutelyContinuousOn_of_monotone_of_concaveOn_or_convexOn (Or.inr hright)
          (Or.inl (hconc.subset inter_subset_left (hconc.1.inter (convex_Ici c))))
          (huc.mono inter_subset_left)
  · rcases exists_split_antitoneOn_monotoneOn_of_convexOn huc.continuousOn hcvx with
      hmono | ⟨c, hcJ, hleft, hright⟩
    · exact absolutelyContinuousOn_of_monotone_of_concaveOn_or_convexOn hmono (Or.inr hcvx) huc
    · refine AbsolutelyContinuousOn.of_inter_Iic_Ici hcJ ?_ ?_
      · exact absolutelyContinuousOn_of_monotone_of_concaveOn_or_convexOn (Or.inr hleft)
          (Or.inr (hcvx.subset inter_subset_left (hcvx.1.inter (convex_Iic c))))
          (huc.mono inter_subset_left)
      · exact absolutelyContinuousOn_of_monotone_of_concaveOn_or_convexOn (Or.inl hright)
          (Or.inr (hcvx.subset inter_subset_left (hcvx.1.inter (convex_Ici c))))
          (huc.mono inter_subset_left)

/-- Every uniformly continuous piecewise convex function `f : ℝ → ℝ` on an interval `I ⊆ ℝ` is
absolutely continuous on `I`. -/
theorem absolutelyContinuousOn_of_uniformContinuousOn_of_isPiecewiseConvexOn
    {f : ℝ → ℝ} {I : Set ℝ}
    (huc : UniformContinuousOn f I) (hpc : IsPiecewiseConvexOn f I) :
    AbsolutelyContinuousOn f I := by
  obtain ⟨N, hN, P, hP, hsub₁, hsub₂, hpiece⟩ := isPiecewiseConvexOn_iff.mp hpc
  exact AbsolutelyContinuousOn.of_partition hN hP hsub₁ hsub₂ fun i ↦
    absolutelyContinuousOn_of_uniformContinuousOn_of_concaveOn_or_convexOn
      (huc.mono fun _ hx ↦ hx.1) (hpiece i)

/-- Closed-interval (`uIcc a b`) specialization: if `f` is uniformly continuous and piecewise
convex on `uIcc a b`, then `f` is absolutely continuous between `a` and `b`. -/
theorem absolutelyContinuousOnInterval_of_uniformContinuousOn_of_isPiecewiseConvexOn
    {f : ℝ → ℝ} {a b : ℝ}
    (huc : UniformContinuousOn f (uIcc a b)) (hpc : IsPiecewiseConvexOn f (uIcc a b)) :
    AbsolutelyContinuousOnInterval f a b :=
  absolutelyContinuousOn_uIcc_iff.mp
    (absolutelyContinuousOn_of_uniformContinuousOn_of_isPiecewiseConvexOn huc hpc)

/-- Ordered closed-interval (`Icc a b`, `a ≤ b`) specialization: if `f` is uniformly continuous and
piecewise convex on `Icc a b`, then `f` is absolutely continuous on `[a, b]`. -/
theorem absolutelyContinuousOnInterval_of_uniformContinuousOn_of_isPiecewiseConvexOn_Icc
    {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (huc : UniformContinuousOn f (Icc a b)) (hpc : IsPiecewiseConvexOn f (Icc a b)) :
    AbsolutelyContinuousOnInterval f a b :=
  (absolutelyContinuousOn_Icc_iff hab).mp
    (absolutelyContinuousOn_of_uniformContinuousOn_of_isPiecewiseConvexOn huc hpc)

/-- The Cantor–Lebesgue function `TauCeti.cantorFunction` is not piecewise convex on `[0, 1]`,
since it is uniformly continuous on `[0, 1]` yet fails to be absolutely continuous there. -/
theorem not_isPiecewiseConvexOn_cantorFunction_Icc :
    ¬ IsPiecewiseConvexOn TauCeti.cantorFunction (Icc 0 1) := by
  intro hpc
  have huc : UniformContinuousOn TauCeti.cantorFunction (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous TauCeti.continuous_cantorFunction.continuousOn
  exact TauCeti.not_absolutelyContinuousOnInterval_cantorFunction
    (absolutelyContinuousOnInterval_of_uniformContinuousOn_of_isPiecewiseConvexOn_Icc
      zero_le_one huc hpc)

/-! ### Square root on `[0, +∞)` and `[0, c]` -/

private lemma abs_sqrt_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  have hordered : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → Real.sqrt v - Real.sqrt u ≤ Real.sqrt (v - u) := by
    intro u v hu huv
    have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
    have hv : 0 ≤ v := hu.trans huv
    suffices Real.sqrt v ≤ Real.sqrt u + Real.sqrt (v - u) by linarith
    rw [← sq_le_sq₀ (Real.sqrt_nonneg v) (by positivity)]
    nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg (v - u),
      Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sq_sqrt hvu]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hordered hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hordered hy hyx

/-- The square-root function `Real.sqrt` is uniformly continuous on `[0, +∞)`. -/
theorem uniformContinuousOn_sqrt_Ici : UniformContinuousOn Real.sqrt (Ici 0) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  refine ⟨ε ^ 2, sq_pos_of_pos hε, fun x hx y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  calc
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := abs_sqrt_sub_sqrt_le hx hy
    _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (abs_nonneg _) hxy
    _ = ε := Real.sqrt_sq hε.le

/-- The square-root function `Real.sqrt` is piecewise convex on `[0, +∞)`. -/
theorem isPiecewiseConvexOn_sqrt_Ici : IsPiecewiseConvexOn Real.sqrt (Ici 0) :=
  isPiecewiseConvexOn_of_concaveOn Real.strictConcaveOn_sqrt.concaveOn

/-- The square-root function `Real.sqrt` is absolutely continuous on the unbounded interval
`[0, +∞)`. -/
theorem absolutelyContinuousOn_sqrt_Ici : AbsolutelyContinuousOn Real.sqrt (Ici 0) :=
  absolutelyContinuousOn_of_uniformContinuousOn_of_isPiecewiseConvexOn
    uniformContinuousOn_sqrt_Ici isPiecewiseConvexOn_sqrt_Ici

/-- The square-root function `Real.sqrt` is uniformly continuous on `[0, c]`. -/
theorem uniformContinuousOn_sqrt_Icc {c : ℝ} : UniformContinuousOn Real.sqrt (Icc 0 c) :=
  uniformContinuousOn_sqrt_Ici.mono Icc_subset_Ici_self

/-- For `0 ≤ c`, `Real.sqrt` is piecewise convex on `[0, c]`. -/
theorem isPiecewiseConvexOn_sqrt_Icc {c : ℝ} (hc : 0 ≤ c) :
    IsPiecewiseConvexOn Real.sqrt (Icc 0 c) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · rw [isPiecewiseConvexOn_Icc_iff hc_pos]
    let P : Fin 2 → ℝ := fun k ↦ if k = 0 then 0 else c
    have hP : StrictMono P := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [P, hc_pos] at hij ⊢
    refine ⟨1, Nat.zero_lt_one, P, hP, rfl, rfl, fun i ↦ Or.inl ?_⟩
    fin_cases i
    exact Real.strictConcaveOn_sqrt.concaveOn.subset Icc_subset_Ici_self (convex_Icc 0 c)

/-- For `0 ≤ c`, `Real.sqrt` is absolutely continuous on `[0, c]`. -/
theorem absolutelyContinuousOn_sqrt_Icc {c : ℝ} (hc : 0 ≤ c) :
    AbsolutelyContinuousOn Real.sqrt (Icc 0 c) :=
  absolutelyContinuousOn_of_uniformContinuousOn_of_isPiecewiseConvexOn
    uniformContinuousOn_sqrt_Icc (isPiecewiseConvexOn_sqrt_Icc hc)

/-- On any nondegenerate interval `[0, c]` (`0 < c`), `Real.sqrt` is not Lipschitz continuous for
any Lipschitz constant `K : ℝ≥0`. -/
theorem not_lipschitzOnWith_sqrt_Icc {c : ℝ} (hc : 0 < c) (K : ℝ≥0) :
    ¬ LipschitzOnWith K Real.sqrt (Icc 0 c) := by
  intro hL
  let r : ℝ := 1 / ((K : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  let x : ℝ := min c (r ^ 2)
  have hx_pos : 0 < x := lt_min hc (sq_pos_of_pos hr_pos)
  have hx_mem : x ∈ Icc 0 c := ⟨hx_pos.le, min_le_left _ _⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 c := ⟨le_rfl, hc.le⟩
  have hdist := hL.dist_le_mul x hx_mem 0 h0_mem
  simp only [Real.sqrt_zero, Real.dist_eq, sub_zero,
    abs_of_nonneg (Real.sqrt_nonneg x), abs_of_pos hx_pos] at hdist
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hx_eq : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx_pos.le).symm
  have h1_le : 1 ≤ (K : ℝ) * Real.sqrt x := by
    have hmul : 1 * Real.sqrt x ≤ ((K : ℝ) * Real.sqrt x) * Real.sqrt x := by
      calc
        1 * Real.sqrt x = Real.sqrt x := one_mul _
        _ ≤ (K : ℝ) * x := hdist
        _ = ((K : ℝ) * Real.sqrt x) * Real.sqrt x := by linear_combination (K : ℝ) * hx_eq
    exact le_of_mul_le_mul_right hmul hsqrt_pos
  have hsqrt_le_r : Real.sqrt x ≤ r := by
    calc
      Real.sqrt x ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
      _ = r := Real.sqrt_sq hr_pos.le
  have hK_lt_1 : (K : ℝ) * Real.sqrt x < 1 := by
    calc
      (K : ℝ) * Real.sqrt x ≤ (K : ℝ) * r :=
        mul_le_mul_of_nonneg_left hsqrt_le_r K.coe_nonneg
      _ < ((K : ℝ) + 1) * r := by gcongr; linarith
      _ = 1 := by dsimp [r]; field_simp
  linarith

/-! ### Multi-piece non-monotone non-Lipschitz witness `sqrtAbs` on `[-1, 1]` -/

/-- The cusp function `x ↦ √|x|`, which is uniformly continuous and two-piece concave on
`[-1, 1]` (hence absolutely continuous there), while being neither monotone, antitone, convex,
concave, nor Lipschitz on `[-1, 1]`. -/
@[expose]
noncomputable def sqrtAbs (x : ℝ) : ℝ :=
  Real.sqrt |x|

/-- Definitional expansion of `sqrtAbs`. -/
theorem sqrtAbs_def (x : ℝ) : sqrtAbs x = Real.sqrt |x| :=
  rfl

@[simp, grind =]
theorem sqrtAbs_apply (x : ℝ) : sqrtAbs x = Real.sqrt |x| :=
  rfl

/-- `sqrtAbs` is uniformly continuous on `[-1, 1]`. -/
theorem uniformContinuousOn_sqrtAbs_Icc : UniformContinuousOn sqrtAbs (Icc (-1) 1) := by
  have hcont : Continuous sqrtAbs := Real.continuous_sqrt.comp continuous_abs
  exact isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn

/-- `sqrtAbs` is piecewise convex on `[-1, 1]`, witnessed by the two-piece partition
`[-1, 0]` and `[0, 1]` on each of which `sqrtAbs` is concave. -/
theorem isPiecewiseConvexOn_sqrtAbs_Icc : IsPiecewiseConvexOn sqrtAbs (Icc (-1) 1) := by
  rw [isPiecewiseConvexOn_Icc_iff (by norm_num : (-1 : ℝ) < 1)]
  let P : Fin 3 → ℝ := fun k ↦ (k.1 : ℝ) - 1
  have hP : StrictMono P := fun k₁ k₂ hk ↦ by
    dsimp [P]
    have hlt : (k₁.1 : ℝ) < (k₂.1 : ℝ) := Nat.cast_lt.mpr hk
    linarith
  refine ⟨2, by omega, P, hP, by norm_num [P], by norm_num [P, Fin.last], fun i ↦ Or.inl ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta]
    have hset : Icc (P (0 : Fin 2).castSucc) (P (0 : Fin 2).succ) = Icc (-1) 0 := by
      dsimp [P]; norm_num
    rw [hset]
    have hneg : ConcaveOn ℝ ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ) ⁻¹' Ici 0)
        (fun x ↦ Real.sqrt (-x)) :=
      Real.strictConcaveOn_sqrt.concaveOn.comp_linearMap (-LinearMap.id)
    refine (hneg.subset (fun x hx ↦ ?_) (convex_Icc (-1) 0)).congr fun x hx ↦ ?_
    · simp only [mem_preimage, LinearMap.neg_apply, LinearMap.id_coe, id_eq, mem_Ici,
        Left.nonneg_neg_iff]
      exact hx.2
    · simp [abs_of_nonpos hx.2]
  · simp only [Fin.mk_one]
    have hset : Icc (P (1 : Fin 2).castSucc) (P (1 : Fin 2).succ) = Icc 0 1 := by
      dsimp [P]; norm_num
    rw [hset]
    exact (Real.strictConcaveOn_sqrt.concaveOn.subset Icc_subset_Ici_self
      (convex_Icc 0 1)).congr fun x hx ↦ by simp [abs_of_nonneg hx.1]

/-- `sqrtAbs` is absolutely continuous on `[-1, 1]`. -/
theorem absolutelyContinuousOnInterval_sqrtAbs :
    AbsolutelyContinuousOnInterval sqrtAbs (-1) 1 :=
  absolutelyContinuousOnInterval_of_uniformContinuousOn_of_isPiecewiseConvexOn_Icc
    (by norm_num) uniformContinuousOn_sqrtAbs_Icc isPiecewiseConvexOn_sqrtAbs_Icc

/-- `sqrtAbs` is not monotone on `[-1, 1]`. -/
theorem not_monotoneOn_sqrtAbs_Icc : ¬ MonotoneOn sqrtAbs (Icc (-1) 1) := by
  intro hmono
  have h := hmono (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1) (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)
    (by norm_num)
  norm_num at h

/-- `sqrtAbs` is not antitone on `[-1, 1]`. -/
theorem not_antitoneOn_sqrtAbs_Icc : ¬ AntitoneOn sqrtAbs (Icc (-1) 1) := by
  intro hanti
  have h := hanti (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
    (by norm_num)
  norm_num at h

/-- `sqrtAbs` is not convex on `[-1, 1]`. -/
theorem not_convexOn_sqrtAbs_Icc : ¬ ConvexOn ℝ (Icc (-1) 1) sqrtAbs := by
  intro hconv
  have h := hconv.2 (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sqrtAbs_apply, abs_zero, Real.sqrt_zero,
    abs_one, Real.sqrt_one] at h
  have hpos : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have habs : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg hpos
  rw [habs] at h
  nlinarith [Real.sqrt_nonneg (1 / 2), Real.sq_sqrt hpos]

/-- `sqrtAbs` is not concave on `[-1, 1]`. -/
theorem not_concaveOn_sqrtAbs_Icc : ¬ ConcaveOn ℝ (Icc (-1) 1) sqrtAbs := by
  intro hconc
  have h := hconc.2 (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1) (by norm_num : (1 : ℝ) ∈ Icc (-1) 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at h

/-- `sqrtAbs` is not Lipschitz continuous on `[-1, 1]` for any constant `K : ℝ≥0`. -/
theorem not_lipschitzOnWith_sqrtAbs_Icc (K : ℝ≥0) :
    ¬ LipschitzOnWith K sqrtAbs (Icc (-1) 1) := by
  intro hL
  refine not_lipschitzOnWith_sqrt_Icc zero_lt_one K ?_
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hx' : x ∈ Icc (-1) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hy' : y ∈ Icc (-1) 1 := ⟨by linarith [hy.1], hy.2⟩
  have hxy := hL.dist_le_mul x hx' y hy'
  simpa only [sqrtAbs_apply, abs_of_nonneg hx.1, abs_of_nonneg hy.1] using hxy

end Papers.arxiv_1011_6471

end
