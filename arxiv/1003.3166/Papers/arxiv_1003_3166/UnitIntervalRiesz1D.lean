module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hichem Hajaiej, "On the necessity of the
   assumptions used to prove Hardy-Littlewood and Riesz Rearrangement Inequalities",
   arXiv:1003.3166 (v1), https://arxiv.org/abs/1003.3166. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Regular

/-!
# One-Dimensional Unit-Interval Riesz Rearrangement Helper

Self-contained one-dimensional Riesz rearrangement inequality on `(ℝ, volume)` for the fixed
unit-interval kernel `Ioo (-1 : ℝ) 1`, used exclusively to verify the non-vacuity witnesses
`exists_prop_3_2_witness` and `exists_remark_2_witness` for `arXiv:1003.3166v1` under standard Lean
axioms without external `PaperLib` dependencies.

## Main declarations

* `lintegral_unitInterval_riesz_1d`: for measurable functions `f g : ℝ → ℝ≥0∞` whose positive
  superlevel sets have finite measure, replacing each superlevel set by its centered open interval
  of equal measure increases the double integral against `(Ioo (-1 : ℝ) 1).indicator 1 (x - y)`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal symmDiff

namespace Papers.arxiv_1003_3166

/-! ### Double Convolution Against `Ioo (-1) 1` -/

private abbrev unitConv (A B : Set ℝ) : ℝ≥0∞ :=
  ∫⁻ x : ℝ, ∫⁻ y : ℝ, A.indicator 1 x * (Ioo (-1 : ℝ) 1).indicator 1 (x - y) * B.indicator 1 y

private lemma unitConv_congr_ae {A₁ A₂ B₁ B₂ : Set ℝ}
    (hA : A₁ =ᵐ[volume] A₂) (hB : B₁ =ᵐ[volume] B₂) :
    unitConv A₁ B₁ = unitConv A₂ B₂ := by
  have hind : ∀ {S₁ S₂ : Set ℝ}, S₁ =ᵐ[volume] S₂ →
      S₁.indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume] S₂.indicator 1 := fun {S₁ S₂} hS ↦
    hS.mono fun z hz ↦ by by_cases h : z ∈ S₁ <;> simp [h, ← hz]
  refine lintegral_congr_ae ?_
  filter_upwards [hind hA] with x hAx
  refine lintegral_congr_ae ?_
  filter_upwards [hind hB] with y hBy
  rw [hAx, hBy]

private lemma unitConv_mono {A₁ A₂ B₁ B₂ : Set ℝ} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    unitConv A₁ B₁ ≤ unitConv A₂ B₂ :=
  lintegral_mono fun x ↦ lintegral_mono fun y ↦
    mul_le_mul' (mul_le_mul' (Set.indicator_le_indicator_of_subset hA (fun _ ↦ zero_le) x) le_rfl)
      (Set.indicator_le_indicator_of_subset hB (fun _ ↦ zero_le) y)

private lemma unitConv_eq_setLIntegral (A B : Set ℝ) (hA : MeasurableSet A) :
    unitConv A B = ∫⁻ x in A, ∫⁻ y : ℝ, (Ioo (-1 : ℝ) 1).indicator 1 (x - y) * B.indicator 1 y := by
  rw [unitConv, ← lintegral_indicator hA]
  exact lintegral_congr fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]

private lemma unitConv_union_left {A₁ A₂ B : Set ℝ}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hdisj : Disjoint A₁ A₂) :
    unitConv (A₁ ∪ A₂) B = unitConv A₁ B + unitConv A₂ B := by
  rw [unitConv_eq_setLIntegral _ _ (hA₁.union hA₂),
    unitConv_eq_setLIntegral _ _ hA₁, unitConv_eq_setLIntegral _ _ hA₂]
  exact lintegral_union hA₂ hdisj

private lemma unitConv_symm {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    unitConv A B = unitConv B A := by
  have hm : Measurable fun p : ℝ × ℝ ↦
      A.indicator (1 : ℝ → ℝ≥0∞) p.1 * (Ioo (-1 : ℝ) 1).indicator 1 (p.1 - p.2) *
        B.indicator 1 p.2 :=
    (((measurable_const.indicator hA).comp measurable_fst).mul
      ((measurable_const.indicator measurableSet_Ioo).comp (measurable_fst.sub measurable_snd))).mul
      ((measurable_const.indicator hB).comp measurable_snd)
  rw [unitConv, lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
  have hsym : (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) (x - y) =
      (Ioo (-1 : ℝ) 1).indicator 1 (y - x) := by
    by_cases h : x - y ∈ Ioo (-1 : ℝ) 1
    · have h' : y - x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [h, h']
    · have h' : y - x ∉ Ioo (-1 : ℝ) 1 := fun hy ↦ h ⟨by linarith [hy.2], by linarith [hy.1]⟩
      simp [h, h']
  rw [hsym]
  ring

private lemma unitConv_union_right {A B₁ B₂ : Set ℝ}
    (hA : MeasurableSet A) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hdisj : Disjoint B₁ B₂) :
    unitConv A (B₁ ∪ B₂) = unitConv A B₁ + unitConv A B₂ := by
  rw [unitConv_symm hA (hB₁.union hB₂), unitConv_union_left hB₁ hB₂ hdisj,
    unitConv_symm hB₁ hA, unitConv_symm hB₂ hA]

private lemma unitConv_le_two_mul_left {A B : Set ℝ} (hA : MeasurableSet A) :
    unitConv A B ≤ 2 * volume A := by
  rw [unitConv_eq_setLIntegral _ _ hA]
  have hinner : ∀ x : ℝ,
      (∫⁻ y : ℝ, (Ioo (-1 : ℝ) 1).indicator 1 (x - y) * B.indicator 1 y) ≤ 2 := by
    intro x
    have hle : ∀ y : ℝ,
        (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) (x - y) * B.indicator 1 y ≤
          (Ioo (-1 : ℝ) 1).indicator 1 (x - y) := fun y ↦ by
      by_cases hy : y ∈ B <;> simp [hy]
    refine (lintegral_mono hle).trans_eq ?_
    rw [lintegral_sub_left_eq_self ((Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)) x,
      lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
    norm_num
  calc ∫⁻ x in A, ∫⁻ y : ℝ, (Ioo (-1 : ℝ) 1).indicator 1 (x - y) * B.indicator 1 y
      ≤ ∫⁻ _ in A, (2 : ℝ≥0∞) := setLIntegral_mono' hA fun x _ ↦ hinner x
    _ = 2 * volume A := setLIntegral_const A (2 : ℝ≥0∞)

private lemma unitConv_le_two_mul_right {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    unitConv A B ≤ 2 * volume B := by
  rw [unitConv_symm hA hB]
  exact unitConv_le_two_mul_left hB

private lemma unitConv_le_add_symmDiff {A A' B B' : Set ℝ}
    (hA : MeasurableSet A) (hA' : MeasurableSet A')
    (hB : MeasurableSet B) (hB' : MeasurableSet B') :
    unitConv A B ≤ unitConv A' B' + 2 * volume (A ∆ A') + 2 * volume (B ∆ B') := by
  have hsubA : A ⊆ A' ∪ (A \ A') := fun x hx ↦ by
    by_cases h : x ∈ A' <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]
  have hsubB : B ⊆ B' ∪ (B \ B') := fun x hx ↦ by
    by_cases h : x ∈ B' <;> [exact Or.inl h; exact Or.inr ⟨hx, h⟩]
  have h1 : unitConv A B ≤ unitConv A' B + 2 * volume (A \ A') :=
    (unitConv_mono hsubA Subset.rfl).trans <|
      (unitConv_union_left hA' (hA.diff hA') disjoint_sdiff_self_right).trans_le <|
        add_le_add_right (unitConv_le_two_mul_left (hA.diff hA')) _
  have h2 : unitConv A' B ≤ unitConv A' B' + 2 * volume (B \ B') :=
    (unitConv_mono Subset.rfl hsubB).trans <|
      (unitConv_union_right hA' hB' (hB.diff hB') disjoint_sdiff_self_right).trans_le <|
        add_le_add_right (unitConv_le_two_mul_right hA' (hB.diff hB')) _
  have h3 : unitConv A B ≤ unitConv A' B' + 2 * volume (A \ A') + 2 * volume (B \ B') := by
    calc unitConv A B ≤ unitConv A' B + 2 * volume (A \ A') := h1
      _ ≤ (unitConv A' B' + 2 * volume (B \ B')) + 2 * volume (A \ A') :=
          add_le_add_left h2 _
      _ = unitConv A' B' + 2 * volume (A \ A') + 2 * volume (B \ B') := by ac_rfl
  exact h3.trans (add_le_add (add_le_add_right
    (mul_le_mul_right (measure_mono subset_union_left) 2) _)
    (mul_le_mul_right (measure_mono subset_union_left) 2))

/-! ### Single-Interval Monotonicity via Midpoint Reflection -/

private lemma inner_unit_Ioo (s x : ℝ) :
    (∫⁻ y : ℝ, (Ioo (-1 : ℝ) 1).indicator 1 (x - y) * (Ioo (-s) s).indicator 1 y) =
      ENNReal.ofReal (min (min 2 (2 * s)) (s + 1 - |x|)) := by
  have hpt : ∀ y : ℝ,
      (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) (x - y) * (Ioo (-s) s).indicator 1 y =
        (Ioo (max (x - 1) (-s)) (min (x + 1) s)).indicator 1 y := by
    intro y
    by_cases h1 : x - y ∈ Ioo (-1 : ℝ) 1 <;> by_cases h2 : y ∈ Ioo (-s) s
    · have hm : y ∈ Ioo (max (x - 1) (-s)) (min (x + 1) s) :=
        ⟨max_lt (by linarith [h1.2]) h2.1, lt_min (by linarith [h1.1]) h2.2⟩
      simp [h1, h2, hm]
    · have hm : y ∉ Ioo (max (x - 1) (-s)) (min (x + 1) s) := fun h ↦
        h2 ⟨(le_max_right _ _).trans_lt h.1, h.2.trans_le (min_le_right _ _)⟩
      simp [h1, h2, hm]
    · have hm : y ∉ Ioo (max (x - 1) (-s)) (min (x + 1) s) := fun h ↦
        h1 ⟨by linarith [h.2.trans_le (min_le_left _ _)],
          by linarith [(le_max_left _ _).trans_lt h.1]⟩
      simp [h1, h2, hm]
    · have hm : y ∉ Ioo (max (x - 1) (-s)) (min (x + 1) s) := fun h ↦
        h2 ⟨(le_max_right _ _).trans_lt h.1, h.2.trans_le (min_le_right _ _)⟩
      simp [h1, h2, hm]
  simp_rw [hpt]
  rw [lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
  congr 1
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    simp only [min_def, max_def]
    split_ifs <;> linarith
  · rw [abs_of_neg hx]
    simp only [min_def, max_def]
    split_ifs <;> linarith

private lemma setLIntegral_Ioo_anti_center {φ : ℝ → ℝ≥0∞}
    (hφ_anti : ∀ x y : ℝ, |x| ≤ |y| → φ y ≤ φ x)
    {r d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hd₁₂ : d₁ ≤ d₂) :
    ∫⁻ x in Ioo (d₂ - r) (d₂ + r), φ x ≤ ∫⁻ x in Ioo (d₁ - r) (d₁ + r), φ x := by
  let I₁ : Set ℝ := Ioo (d₁ - r) (d₁ + r)
  let I₂ : Set ℝ := Ioo (d₂ - r) (d₂ + r)
  change ∫⁻ x in I₂, φ x ≤ ∫⁻ x in I₁, φ x
  have hI₁_eq : I₁ = (I₁ ∩ I₂) ∪ (I₁ \ I₂) := (Set.inter_union_sdiff I₁ I₂).symm
  have hI₂_eq : I₂ = (I₁ ∩ I₂) ∪ (I₂ \ I₁) := by
    rw [inter_comm]; exact (Set.inter_union_sdiff I₂ I₁).symm
  conv_lhs => rw [hI₂_eq]
  conv_rhs => rw [hI₁_eq]
  rw [lintegral_union (measurableSet_Ioo.diff measurableSet_Ioo)
      (by rw [inter_comm]; exact disjoint_inf_sdiff),
    lintegral_union (measurableSet_Ioo.diff measurableSet_Ioo) disjoint_inf_sdiff]
  refine add_le_add_right ?_ _
  have hpre : (fun x : ℝ ↦ d₁ + d₂ - x) ⁻¹' (I₂ \ I₁) = I₁ \ I₂ := by
    ext x
    simp only [mem_preimage, Set.mem_sdiff, I₁, I₂, mem_Ioo]
    constructor <;> intro ⟨⟨h1, h2⟩, hnot⟩
    · refine ⟨⟨by linarith, by linarith⟩, fun ⟨h3, h4⟩ ↦ hnot ⟨by linarith, by linarith⟩⟩
    · refine ⟨⟨by linarith, by linarith⟩, fun ⟨h3, h4⟩ ↦ hnot ⟨by linarith, by linarith⟩⟩
  have hrefl : ∫⁻ y in I₂ \ I₁, φ y = ∫⁻ x in I₁ \ I₂, φ (d₁ + d₂ - x) := by
    rw [← lintegral_indicator (measurableSet_Ioo.diff measurableSet_Ioo),
      ← lintegral_sub_left_eq_self _ (d₁ + d₂),
      ← lintegral_indicator (measurableSet_Ioo.diff measurableSet_Ioo)]
    refine lintegral_congr fun x ↦ ?_
    have hmem : d₁ + d₂ - x ∈ I₂ \ I₁ ↔ x ∈ I₁ \ I₂ := by
      rw [← hpre]; rfl
    by_cases hx : x ∈ I₁ \ I₂
    · rw [indicator_of_mem (hmem.2 hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (mt hmem.1 hx), indicator_of_notMem hx]
  rw [hrefl]
  refine setLIntegral_mono' (measurableSet_Ioo.diff measurableSet_Ioo) fun x hx ↦ hφ_anti _ _ ?_
  have hx1 : x < d₁ + r := hx.1.2
  have hx2 : x ≤ d₂ - r := by
    by_contra hlt
    push Not at hlt
    exact hx.2 ⟨hlt, hx1.trans_le (by linarith)⟩
  have hsq : x ^ 2 ≤ (d₁ + d₂ - x) ^ 2 := by nlinarith
  exact sq_le_sq.1 hsq

private lemma unitConv_Ioo_mono_dist {a b a' b' r s : ℝ} (hdist : |a' - b'| ≤ |a - b|) :
    unitConv (Ioo (a - r) (a + r)) (Ioo (b - s) (b + s)) ≤
      unitConv (Ioo (a' - r) (a' + r)) (Ioo (b' - s) (b' + s)) := by
  have hshift : ∀ u v : ℝ,
      unitConv (Ioo (u - r) (u + r)) (Ioo (v - s) (v + s)) =
        ∫⁻ x in Ioo (|u - v| - r) (|u - v| + r),
          ENNReal.ofReal (min (min 2 (2 * s)) (s + 1 - |x|)) := by
    intro u v
    have htr : unitConv (Ioo (u - r) (u + r)) (Ioo (v - s) (v + s)) =
        unitConv (Ioo (u - v - r) (u - v + r)) (Ioo (-s) s) := by
      rw [unitConv, ← lintegral_add_right_eq_self _ v]
      refine lintegral_congr fun x ↦ ?_
      rw [← lintegral_add_right_eq_self _ v]
      refine lintegral_congr fun y ↦ ?_
      have hx : x + v ∈ Ioo (u - r) (u + r) ↔ x ∈ Ioo (u - v - r) (u - v + r) := by
        simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hy : y + v ∈ Ioo (v - s) (v + s) ↔ y ∈ Ioo (-s) s := by
        simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hxy : x + v - (y + v) = x - y := by ring
      rw [hxy]
      by_cases hx' : x ∈ Ioo (u - v - r) (u - v + r) <;> by_cases hy' : y ∈ Ioo (-s) s <;>
        simp [hx', hy', hx.2, mt hx.1, hy.2, mt hy.1]
    rw [htr, unitConv_eq_setLIntegral _ _ measurableSet_Ioo]
    simp_rw [inner_unit_Ioo]
    rcases le_or_gt 0 (u - v) with huv | huv
    · rw [abs_of_nonneg huv]
    · rw [abs_of_neg huv, ← lintegral_indicator measurableSet_Ioo,
        ← lintegral_neg_eq_self, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x ↦ ?_
      have hx : -x ∈ Ioo (u - v - r) (u - v + r) ↔ x ∈ Ioo (-(u - v) - r) (-(u - v) + r) := by
        simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      by_cases hx' : x ∈ Ioo (-(u - v) - r) (-(u - v) + r)
      · rw [indicator_of_mem (hx.2 hx'), indicator_of_mem hx', abs_neg]
      · rw [indicator_of_notMem (mt hx.1 hx'), indicator_of_notMem hx']
  rw [hshift a b, hshift a' b']
  exact setLIntegral_Ioo_anti_center (fun x y hxy ↦
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (sub_le_sub_left hxy _))) (abs_nonneg _) hdist

/-! ### Finite Disjoint Open-Interval Unions and Center Contraction -/

private def ValidIntervals : List (ℝ × ℝ) → Prop
  | [] => True
  | [p] => p.1 < p.2
  | p₁ :: p₂ :: rest => p₁.1 < p₁.2 ∧ p₁.2 ≤ p₂.1 ∧ ValidIntervals (p₂ :: rest)

private def unionIntervals (L : List (ℝ × ℝ)) : Set ℝ :=
  ⋃ p ∈ L, Ioo p.1 p.2

private def totalLen (L : List (ℝ × ℝ)) : ℝ :=
  (L.map fun p ↦ p.2 - p.1).sum

private lemma measurableSet_unionIntervals (L : List (ℝ × ℝ)) :
    MeasurableSet (unionIntervals L) := by
  induction L with
  | nil => simp [unionIntervals]
  | cons p rest ih =>
    simpa [unionIntervals] using measurableSet_Ioo.union ih

private lemma validIntervals_tail {p : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (h : ValidIntervals (p :: rest)) : ValidIntervals rest := by
  cases rest with
  | nil => trivial
  | cons q tl => exact h.2.2

private lemma validIntervals_head_lt {p : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (h : ValidIntervals (p :: rest)) : p.1 < p.2 := by
  cases rest with
  | nil => exact h
  | cons q tl => exact h.1

private lemma validIntervals_all_ge {p : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (h : ValidIntervals (p :: rest)) : ∀ q ∈ rest, p.2 ≤ q.1 := by
  induction rest generalizing p with
  | nil => intro q hq; simp at hq
  | cons q tl ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | htl
    · exact h.2.1
    · exact h.2.1.trans ((validIntervals_head_lt h.2.2).le.trans (ih h.2.2 r htl))

private lemma validIntervals_disjoint_head {p : ℝ × ℝ} {rest : List (ℝ × ℝ)}
    (h : ValidIntervals (p :: rest)) : Disjoint (Ioo p.1 p.2) (unionIntervals rest) := by
  refine disjoint_left.2 fun x hxp hxrest ↦ ?_
  simp only [unionIntervals, mem_iUnion, exists_prop] at hxrest
  obtain ⟨q, hq, hxq⟩ := hxrest
  linarith [hxp.2, hxq.1, validIntervals_all_ge h q hq]

private lemma totalLen_nonneg {L : List (ℝ × ℝ)} (h : ValidIntervals L) : 0 ≤ totalLen L := by
  induction L with
  | nil => simp [totalLen]
  | cons p rest ih =>
    simp only [totalLen, List.map_cons, List.sum_cons]
    exact add_nonneg (sub_nonneg.2 (validIntervals_head_lt h).le) (ih (validIntervals_tail h))

private lemma volume_unionIntervals {L : List (ℝ × ℝ)} (h : ValidIntervals L) :
    volume (unionIntervals L) = ENNReal.ofReal (totalLen L) := by
  induction L with
  | nil => simp [unionIntervals, totalLen]
  | cons p rest ih =>
    have hU : unionIntervals (p :: rest) = Ioo p.1 p.2 ∪ unionIntervals rest := by
      simp [unionIntervals]
    rw [hU, measure_union (validIntervals_disjoint_head h) (measurableSet_unionIntervals rest),
      Real.volume_Ioo, ih (validIntervals_tail h),
      ← ENNReal.ofReal_add (sub_nonneg.2 (validIntervals_head_lt h).le)
        (totalLen_nonneg (validIntervals_tail h))]
    simp [totalLen]

private lemma unitConv_unionIntervals {LA LB : List (ℝ × ℝ)}
    (hA : ValidIntervals LA) (hB : ValidIntervals LB) :
    unitConv (unionIntervals LA) (unionIntervals LB) =
      (LA.map fun p ↦ (LB.map fun q ↦ unitConv (Ioo p.1 p.2) (Ioo q.1 q.2)).sum).sum := by
  induction LA with
  | nil =>
    simp [unionIntervals, unitConv]
  | cons p restA ihA =>
    have hUA : unionIntervals (p :: restA) = Ioo p.1 p.2 ∪ unionIntervals restA := by
      simp [unionIntervals]
    rw [hUA, unitConv_union_left measurableSet_Ioo (measurableSet_unionIntervals restA)
        (validIntervals_disjoint_head hA),
      ihA (validIntervals_tail hA), List.map_cons, List.sum_cons]
    congr 1
    clear ihA hA hUA restA
    induction LB with
    | nil => simp [unionIntervals, unitConv]
    | cons q restB ihB =>
      have hUB : unionIntervals (q :: restB) = Ioo q.1 q.2 ∪ unionIntervals restB := by
        simp [unionIntervals]
      rw [hUB, unitConv_union_right measurableSet_Ioo measurableSet_Ioo
          (measurableSet_unionIntervals restB) (validIntervals_disjoint_head hB),
        ihB (validIntervals_tail hB), List.map_cons, List.sum_cons]

private def scaleInterval (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (t * ((p.1 + p.2) / 2) - (p.2 - p.1) / 2, t * ((p.1 + p.2) / 2) + (p.2 - p.1) / 2)

private def collisionRatio (p₁ p₂ : ℝ × ℝ) : ℝ :=
  ((p₁.2 - p₁.1) + (p₂.2 - p₂.1)) / ((p₂.1 + p₂.2) - (p₁.1 + p₁.2))

private def maxCollision : List (ℝ × ℝ) → ℝ
  | [] => 0
  | [_] => 0
  | p₁ :: p₂ :: rest => max (collisionRatio p₁ p₂) (maxCollision (p₂ :: rest))

private def HasTouch : List (ℝ × ℝ) → Prop
  | [] => False
  | [_] => False
  | p₁ :: p₂ :: rest => p₁.2 = p₂.1 ∨ HasTouch (p₂ :: rest)

private def mergeTouch : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | [p] => [p]
  | p₁ :: p₂ :: rest =>
      if p₁.2 = p₂.1 then (p₁.1, p₂.2) :: rest
      else p₁ :: mergeTouch (p₂ :: rest)

private lemma collisionRatio_pos_and_le_one {p₁ p₂ : ℝ × ℝ}
    (h1 : p₁.1 < p₁.2) (h12 : p₁.2 ≤ p₂.1) (h2 : p₂.1 < p₂.2) :
    0 < collisionRatio p₁ p₂ ∧ collisionRatio p₁ p₂ ≤ 1 := by
  dsimp [collisionRatio]
  have hden : 0 < (p₂.1 + p₂.2) - (p₁.1 + p₁.2) := by linarith
  have hnum : 0 < (p₁.2 - p₁.1) + (p₂.2 - p₂.1) := by linarith
  refine ⟨div_pos hnum hden, (div_le_one hden).2 (by linarith)⟩

private lemma maxCollision_bounds {L : List (ℝ × ℝ)} (h : ValidIntervals L) :
    0 ≤ maxCollision L ∧ maxCollision L ≤ 1 := by
  induction L with
  | nil => simp [maxCollision]
  | cons p₁ rest ih =>
    cases rest with
    | nil => simp [maxCollision]
    | cons p₂ tl =>
      have hc := collisionRatio_pos_and_le_one h.1 h.2.1 (validIntervals_head_lt h.2.2)
      have hih := ih h.2.2
      simp only [maxCollision]
      exact ⟨le_max_of_le_left hc.1.le, max_le hc.2 hih.2⟩

private lemma maxCollision_pos {L : List (ℝ × ℝ)} (h : ValidIntervals L) (hlen : 2 ≤ L.length) :
    0 < maxCollision L := by
  match L with
  | [] => simp at hlen
  | [_] => simp at hlen
  | p₁ :: p₂ :: _ =>
    have hc := collisionRatio_pos_and_le_one h.1 h.2.1 (validIntervals_head_lt h.2.2)
    exact lt_of_lt_of_le hc.1 (le_max_left _ _)

private lemma validIntervals_map_scale {L : List (ℝ × ℝ)} {t : ℝ}
    (h : ValidIntervals L) (ht : maxCollision L ≤ t) :
    ValidIntervals (L.map (scaleInterval t)) := by
  induction L with
  | nil => trivial
  | cons p₁ rest ih =>
    cases rest with
    | nil =>
      change p₁.1 < p₁.2 at h
      simp only [List.map_cons, List.map_nil, ValidIntervals, scaleInterval]
      linarith
    | cons p₂ tl =>
      simp only [maxCollision, max_le_iff] at ht
      have hden : 0 < (p₂.1 + p₂.2) - (p₁.1 + p₁.2) := by
        linarith [h.1, h.2.1, validIntervals_head_lt h.2.2]
      have hmul : (p₁.2 - p₁.1) + (p₂.2 - p₂.1) ≤ t * ((p₂.1 + p₂.2) - (p₁.1 + p₁.2)) :=
        (div_le_iff₀ hden).1 ht.1
      refine ⟨?_, ?_, ih h.2.2 ht.2⟩
      · simp only [scaleInterval]; linarith [h.1]
      · simp only [scaleInterval]; linarith

private lemma hasTouch_map_scale {L : List (ℝ × ℝ)}
    (h : ValidIntervals L) (hlen : 2 ≤ L.length) :
    HasTouch (L.map (scaleInterval (maxCollision L))) := by
  match L with
  | [] => simp at hlen
  | [_] => simp at hlen
  | p₁ :: p₂ :: tl =>
    cases tl with
    | nil =>
      have hden : (p₂.1 + p₂.2) - (p₁.1 + p₁.2) ≠ 0 := by
        linarith [h.1, h.2.1, validIntervals_head_lt h.2.2]
      have hc := (collisionRatio_pos_and_le_one h.1 h.2.1 (validIntervals_head_lt h.2.2)).1
      have hmax : maxCollision [p₁, p₂] = collisionRatio p₁ p₂ := by
        simp [maxCollision, max_eq_left hc.le]
      rw [hmax]
      left
      simp only [scaleInterval, collisionRatio]
      field_simp
      ring
    | cons p₃ tl' =>
      have hmax_def : maxCollision (p₁ :: p₂ :: p₃ :: tl') =
          max (collisionRatio p₁ p₂) (maxCollision (p₂ :: p₃ :: tl')) := rfl
      rcases le_total (maxCollision (p₂ :: p₃ :: tl')) (collisionRatio p₁ p₂) with hle | hle
      · have hmax : maxCollision (p₁ :: p₂ :: p₃ :: tl') = collisionRatio p₁ p₂ := by
          rw [hmax_def, max_eq_left hle]
        rw [hmax]
        left
        have hden : (p₂.1 + p₂.2) - (p₁.1 + p₁.2) ≠ 0 := by
          linarith [h.1, h.2.1, validIntervals_head_lt h.2.2]
        simp only [scaleInterval, collisionRatio]
        field_simp
        ring
      · have hmax : maxCollision (p₁ :: p₂ :: p₃ :: tl') = maxCollision (p₂ :: p₃ :: tl') := by
          rw [hmax_def, max_eq_right hle]
        rw [hmax]
        right
        exact hasTouch_map_scale h.2.2 (by simp)

private lemma totalLen_map_scale (t : ℝ) (L : List (ℝ × ℝ)) :
    totalLen (L.map (scaleInterval t)) = totalLen L := by
  induction L with
  | nil => simp [totalLen]
  | cons p rest ih =>
    simp only [totalLen, List.map_cons, List.sum_cons, scaleInterval] at ih ⊢
    linarith

private lemma validIntervals_mergeTouch {L : List (ℝ × ℝ)} (h : ValidIntervals L) :
    ValidIntervals (mergeTouch L) := by
  induction L with
  | nil => trivial
  | cons p₁ rest ih =>
    cases rest with
    | nil => exact h
    | cons p₂ tl =>
      simp only [mergeTouch]
      split_ifs with heq
      · cases tl with
        | nil =>
          simp only [ValidIntervals]
          linarith [h.1, h.2.1, validIntervals_head_lt h.2.2]
        | cons p₃ tl' =>
          exact ⟨by linarith [h.1, h.2.1, h.2.2.1], h.2.2.2.1, h.2.2.2.2⟩
      · have hrec := ih h.2.2
        cases hmt : mergeTouch (p₂ :: tl) with
        | nil =>
          cases tl <;> simp [mergeTouch] at hmt
          split_ifs at hmt
        | cons q qrest =>
          have hq1 : p₂.1 = q.1 := by
            cases tl with
            | nil => simp only [mergeTouch, List.cons.injEq] at hmt; rw [hmt.1]
            | cons p₃ tl' =>
              simp only [mergeTouch] at hmt
              split_ifs at hmt
              · have := (List.cons.inj hmt).1; rw [← this]
              · have := (List.cons.inj hmt).1; rw [← this]
          rw [hmt] at hrec
          exact ⟨h.1, hq1 ▸ h.2.1, hrec⟩

private lemma totalLen_mergeTouch (L : List (ℝ × ℝ)) :
    totalLen (mergeTouch L) = totalLen L := by
  induction L with
  | nil => rfl
  | cons p₁ rest ih =>
    cases rest with
    | nil => rfl
    | cons p₂ tl =>
      simp only [mergeTouch]
      split_ifs with heq
      · simp only [totalLen, List.map_cons, List.sum_cons]
        linarith
      · simp only [totalLen, List.map_cons, List.sum_cons] at ih ⊢
        linarith

private lemma mergeTouch_length_lt {L : List (ℝ × ℝ)} (ht : HasTouch L) :
    (mergeTouch L).length < L.length := by
  induction L with
  | nil => exact False.elim ht
  | cons p₁ rest ih =>
    cases rest with
    | nil => exact False.elim ht
    | cons p₂ tl =>
      simp only [mergeTouch]
      split_ifs with heq
      · simp
      · rcases ht with h1 | h2
        · exact absurd h1 heq
        · simp only [List.length_cons]
          exact Nat.add_lt_add_right (ih h2) 1

private lemma unionIntervals_mergeTouch_ae {L : List (ℝ × ℝ)} (h : ValidIntervals L) :
    unionIntervals (mergeTouch L) =ᵐ[volume] unionIntervals L := by
  induction L with
  | nil => exact EventuallyEqSet.rfl
  | cons p₁ rest ih =>
    cases rest with
    | nil => exact EventuallyEqSet.rfl
    | cons p₂ tl =>
      simp only [mergeTouch]
      split_ifs with heq
      · have hU1 : unionIntervals ((p₁.1, p₂.2) :: tl) =
            Ioo p₁.1 p₂.2 ∪ unionIntervals tl := by simp [unionIntervals]
        have hU2 : unionIntervals (p₁ :: p₂ :: tl) =
            (Ioo p₁.1 p₁.2 ∪ Ioo p₂.1 p₂.2) ∪ unionIntervals tl := by
          simp [unionIntervals, union_assoc]
        rw [hU1, hU2]
        refine EventuallyEqSet.union ?_ EventuallyEqSet.rfl
        refine MeasureTheory.ae_eq_set.2 ⟨?_, ?_⟩
        · refine measure_mono_null (t := ({p₁.2} : Set ℝ)) (fun x ⟨hx1, hx2⟩ ↦ ?_) (by simp)
          simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hx2
          rcases lt_or_ge x p₁.2 with hlt | hge
          · exact absurd hlt (not_lt.2 (hx2.1.resolve_left (not_le.2 hx1.1)))
          · rcases eq_or_lt_of_le hge with rfl | hgt
            · rfl
            · exact absurd hx1.2 (not_lt.2 (hx2.2.resolve_left (not_le.2 (heq ▸ hgt))))
        · rw [Set.sdiff_eq_empty.2 (union_subset
            (Ioo_subset_Ioo le_rfl (heq ▸ (validIntervals_head_lt h.2.2).le))
            (Ioo_subset_Ioo (heq ▸ h.1.le) le_rfl)), measure_empty]
      · have hU1 : unionIntervals (p₁ :: mergeTouch (p₂ :: tl)) =
            Ioo p₁.1 p₁.2 ∪ unionIntervals (mergeTouch (p₂ :: tl)) := by simp [unionIntervals]
        have hU2 : unionIntervals (p₁ :: p₂ :: tl) =
            Ioo p₁.1 p₁.2 ∪ unionIntervals (p₂ :: tl) := by simp [unionIntervals]
        rw [hU1, hU2]
        exact EventuallyEqSet.union EventuallyEqSet.rfl (ih h.2.2)

private lemma list_sum_map_le {α : Type} (l : List α) (f g : α → ℝ≥0∞)
    (hfg : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hfg x List.mem_cons_self) (ih fun y hy ↦ hfg y (List.mem_cons_of_mem _ hy))

private lemma unitConv_scale_le {LA LB : List (ℝ × ℝ)} {t : ℝ}
    (hA : ValidIntervals LA) (hB : ValidIntervals LB)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (htA : maxCollision LA ≤ t) (htB : maxCollision LB ≤ t) :
    unitConv (unionIntervals LA) (unionIntervals LB) ≤
      unitConv (unionIntervals (LA.map (scaleInterval t)))
        (unionIntervals (LB.map (scaleInterval t))) := by
  rw [unitConv_unionIntervals hA hB,
    unitConv_unionIntervals (validIntervals_map_scale hA htA) (validIntervals_map_scale hB htB)]
  simp only [List.map_map]
  refine list_sum_map_le LA _ _ fun p _ ↦ ?_
  refine list_sum_map_le LB _ _ fun q _ ↦ ?_
  dsimp only [Function.comp_apply, scaleInterval]
  have hp : Ioo p.1 p.2 = Ioo ((p.1 + p.2) / 2 - (p.2 - p.1) / 2)
      ((p.1 + p.2) / 2 + (p.2 - p.1) / 2) := by congr 1 <;> ring
  have hq : Ioo q.1 q.2 = Ioo ((q.1 + q.2) / 2 - (q.2 - q.1) / 2)
      ((q.1 + q.2) / 2 + (q.2 - q.1) / 2) := by congr 1 <;> ring
  rw [hp, hq]
  refine unitConv_Ioo_mono_dist ?_
  rw [show t * ((p.1 + p.2) / 2) - t * ((q.1 + q.2) / 2) =
      t * ((p.1 + p.2) / 2 - (q.1 + q.2) / 2) by ring, abs_mul, abs_of_nonneg ht0]
  exact mul_le_of_le_one_left (abs_nonneg _) ht1

private lemma unitConv_unionIntervals_le :
    ∀ n : ℕ, ∀ LA LB : List (ℝ × ℝ), LA.length + LB.length ≤ n →
      ValidIntervals LA → ValidIntervals LB →
      unitConv (unionIntervals LA) (unionIntervals LB) ≤
        unitConv (Ioo (-(totalLen LA / 2)) (totalLen LA / 2))
          (Ioo (-(totalLen LB / 2)) (totalLen LB / 2)) := by
  intro n
  induction n with
  | zero =>
    intro LA LB hlen _ _
    have hA0 : LA = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hB0 : LB = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hA0; subst hB0
    simp [unionIntervals, unitConv]
  | succ k ih =>
    intro LA LB hlen hA hB
    by_cases hsmall : LA.length ≤ 1 ∧ LB.length ≤ 1
    · rcases LA with _ | ⟨p, _ | _⟩
      · simp [unionIntervals, unitConv]
      · rcases LB with _ | ⟨q, _ | _⟩
        · simp [unionIntervals, unitConv]
        · have hUA : unionIntervals [p] = Ioo ((p.1 + p.2) / 2 - (p.2 - p.1) / 2)
              ((p.1 + p.2) / 2 + (p.2 - p.1) / 2) := by
            simp only [unionIntervals, List.mem_singleton, iUnion_iUnion_eq_left]
            congr 1 <;> ring
          have hUB : unionIntervals [q] = Ioo ((q.1 + q.2) / 2 - (q.2 - q.1) / 2)
              ((q.1 + q.2) / 2 + (q.2 - q.1) / 2) := by
            simp only [unionIntervals, List.mem_singleton, iUnion_iUnion_eq_left]
            congr 1 <;> ring
          have hLA : totalLen [p] = p.2 - p.1 := by simp [totalLen]
          have hLB : totalLen [q] = q.2 - q.1 := by simp [totalLen]
          rw [hUA, hUB, hLA, hLB,
            show Ioo (-((p.2 - p.1) / 2)) ((p.2 - p.1) / 2) =
              Ioo (0 - (p.2 - p.1) / 2) (0 + (p.2 - p.1) / 2) by simp,
            show Ioo (-((q.2 - q.1) / 2)) ((q.2 - q.1) / 2) =
              Ioo (0 - (q.2 - q.1) / 2) (0 + (q.2 - q.1) / 2) by simp]
          exact unitConv_Ioo_mono_dist (by simp)
        · simp at hsmall
      · simp at hsmall
    · let t : ℝ := max (maxCollision LA) (maxCollision LB)
      have htA_b := maxCollision_bounds hA
      have htB_b := maxCollision_bounds hB
      have ht0 : 0 ≤ t := le_max_of_le_left htA_b.1
      have ht1 : t ≤ 1 := max_le htA_b.2 htB_b.2
      have hsc := unitConv_scale_le hA hB ht0 ht1 (le_max_left _ _) (le_max_right _ _)
      let LA' := LA.map (scaleInterval t)
      let LB' := LB.map (scaleInterval t)
      have hA' : ValidIntervals LA' := validIntervals_map_scale hA (le_max_left _ _)
      have hB' : ValidIntervals LB' := validIntervals_map_scale hB (le_max_right _ _)
      rcases le_total (maxCollision LB) (maxCollision LA) with hle | hle
      · have ht_eq : t = maxCollision LA := max_eq_left hle
        have hlenA : 2 ≤ LA.length := by
          by_contra hnot
          have hA1 : LA.length ≤ 1 := by omega
          have hB2 : 2 ≤ LB.length := by omega
          have hA0 : maxCollision LA = 0 := by
            rcases LA with _ | ⟨_, _ | _⟩ <;> simp [maxCollision] at hA1 ⊢
          linarith [maxCollision_pos hB hB2]
        have htouch : HasTouch LA' := by
          dsimp [LA']; rw [ht_eq]; exact hasTouch_map_scale hA hlenA
        let LA'' := mergeTouch LA'
        have hlen'' : LA''.length + LB'.length ≤ k := by
          have hlt := mergeTouch_length_lt htouch
          simp only [LA'', LA', LB', List.length_map] at hlt ⊢
          omega
        have hstep := ih LA'' LB' hlen'' (validIntervals_mergeTouch hA') hB'
        rw [totalLen_mergeTouch, totalLen_map_scale, totalLen_map_scale] at hstep
        exact hsc.trans ((unitConv_congr_ae (unionIntervals_mergeTouch_ae hA').symm
          EventuallyEqSet.rfl).trans_le hstep)
      · have ht_eq : t = maxCollision LB := max_eq_right hle
        have hlenB : 2 ≤ LB.length := by
          by_contra hnot
          have hB1 : LB.length ≤ 1 := by omega
          have hA2 : 2 ≤ LA.length := by omega
          have hB0 : maxCollision LB = 0 := by
            rcases LB with _ | ⟨_, _ | _⟩ <;> simp [maxCollision] at hB1 ⊢
          linarith [maxCollision_pos hA hA2]
        have htouch : HasTouch LB' := by
          dsimp [LB']; rw [ht_eq]; exact hasTouch_map_scale hB hlenB
        let LB'' := mergeTouch LB'
        have hlen'' : LA'.length + LB''.length ≤ k := by
          have hlt := mergeTouch_length_lt htouch
          simp only [LB'', LA', LB', List.length_map] at hlt ⊢
          omega
        have hstep := ih LA' LB'' hlen'' hA' (validIntervals_mergeTouch hB')
        rw [totalLen_mergeTouch, totalLen_map_scale, totalLen_map_scale] at hstep
        exact hsc.trans ((unitConv_congr_ae EventuallyEqSet.rfl
          (unionIntervals_mergeTouch_ae hB').symm).trans_le hstep)

/-! ### Approximation of Finite-Measure Sets and Layer-Cake Form -/

private def insertInterval (a b : ℝ) : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [(a, b)]
  | p :: rest =>
      if b ≤ p.1 then (a, b) :: p :: rest
      else if p.2 ≤ a then p :: insertInterval a b rest
      else insertInterval (min a p.1) (max b p.2) rest

private lemma insertInterval_spec {a b : ℝ} {L : List (ℝ × ℝ)}
    (hab : a < b) (hL : ValidIntervals L) :
    ValidIntervals (insertInterval a b L) ∧
      unionIntervals (insertInterval a b L) = Ioo a b ∪ unionIntervals L ∧
      (∀ c : ℝ, c ≤ a → (∀ q ∈ L, c ≤ q.1) → ∀ q ∈ insertInterval a b L, c ≤ q.1) := by
  induction L generalizing a b with
  | nil =>
    refine ⟨hab, by simp [insertInterval, unionIntervals], fun c hc _ q hq ↦ ?_⟩
    simp only [insertInterval, List.mem_singleton] at hq
    rw [hq]; exact hc
  | cons p rest ih =>
    simp only [insertInterval]
    split_ifs with h1 h2
    · refine ⟨⟨hab, h1, hL⟩, by simp [unionIntervals], fun c hc hM q hq ↦ ?_⟩
      rcases List.mem_cons.1 hq with rfl | hmem
      · exact hc
      · exact hM q hmem
    · obtain ⟨hrec, hU, hge⟩ := ih hab (validIntervals_tail hL)
      have hU_eq : unionIntervals (p :: insertInterval a b rest) =
          Ioo a b ∪ unionIntervals (p :: rest) := by
        simp only [unionIntervals, List.mem_cons, iUnion_iUnion_eq_or_left] at hU ⊢
        rw [hU, union_left_comm]
      have hvalid : ValidIntervals (p :: insertInterval a b rest) := by
        cases hres : insertInterval a b rest with
        | nil =>
          have hmem : (Ioo a b).Nonempty := nonempty_Ioo.2 hab
          have : Ioo a b ∪ unionIntervals rest = ∅ := by simpa [hres, unionIntervals] using hU.symm
          exact absurd (this ▸ subset_union_left (s := Ioo a b) hmem.some_mem) (by simp)
        | cons q qrest =>
          rw [hres] at hrec
          have hpq : p.2 ≤ q.1 := hge p.2 h2 (validIntervals_all_ge hL) q (by rw [hres]; simp)
          exact ⟨validIntervals_head_lt hL, hpq, hrec⟩
      refine ⟨hvalid, hU_eq, fun c hc hM q hq ↦ ?_⟩
      rcases List.mem_cons.1 hq with rfl | hmem
      · exact hM q List.mem_cons_self
      · exact hge c hc (fun r hr ↦ hM r (List.mem_cons_of_mem _ hr)) q hmem
    · have hmin_lt : min a p.1 < max b p.2 :=
        (min_le_left a p.1).trans_lt (hab.trans_le (le_max_left b p.2))
      obtain ⟨hrec, hU, hge⟩ := ih hmin_lt (validIntervals_tail hL)
      have hmerge : Ioo (min a p.1) (max b p.2) = Ioo a b ∪ Ioo p.1 p.2 := by
        ext x
        simp only [mem_Ioo, mem_union, min_lt_iff, lt_max_iff]
        constructor
        · rintro ⟨hlo, hhi⟩
          rcases lt_or_ge x b with hxb | hbx
          · rcases lt_or_ge a x with hax | hxa
            · exact Or.inl ⟨hax, hxb⟩
            · exact Or.inr ⟨hlo.resolve_left (not_lt.2 hxa), hxa.trans_lt (not_le.1 h2)⟩
          · exact Or.inr ⟨(not_le.1 h1).trans_le hbx, hhi.resolve_left (not_lt.2 hbx)⟩
        · rintro (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩)
          · exact ⟨Or.inl hlo, Or.inl hhi⟩
          · exact ⟨Or.inr hlo, Or.inr hhi⟩
      have hU_eq : unionIntervals (insertInterval (min a p.1) (max b p.2) rest) =
          Ioo a b ∪ unionIntervals (p :: rest) := by
        rw [hU, hmerge, union_assoc]
        simp [unionIntervals]
      exact ⟨hrec, hU_eq, fun c hc hM ↦
        hge c (le_min hc (hM p List.mem_cons_self)) (fun r hr ↦ hM r (List.mem_cons_of_mem _ hr))⟩

private lemma exists_validIntervals_symmDiff_lt {A : Set ℝ}
    (hA : MeasurableSet A) (hAfin : volume A ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ L : List (ℝ × ℝ), ValidIntervals L ∧ volume (A ∆ unionIntervals L) < ε := by
  have hε2 : ε / 2 ≠ 0 := ENNReal.div_ne_zero.2 ⟨hε.ne', ENNReal.ofNat_ne_top⟩
  obtain ⟨U, hAU, hUopen, hUfin, hUdiff⟩ := hA.exists_isOpen_sdiff_lt hAfin hε2
  let P : Set (ℚ × ℚ) := {q | q.1 < q.2 ∧ Ioo (q.1 : ℝ) (q.2 : ℝ) ⊆ U}
  have hU_eq : U = ⋃ q ∈ P, Ioo (q.1 : ℝ) (q.2 : ℝ) := by
    ext x
    simp only [mem_iUnion, exists_prop, P, mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun ⟨_, ⟨_, hsub⟩, hxq⟩ ↦ hsub hxq⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUopen x hx
    rw [Real.ball_eq_Ioo] at hball
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (sub_lt_self x hδ)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
    exact ⟨(q₁, q₂), ⟨Rat.cast_lt.1 (hq₁b.trans hq₂a),
      (Ioo_subset_Ioo hq₁a.le hq₂b.le).trans hball⟩, hq₁b, hq₂a⟩
  rcases eq_empty_or_nonempty P with hPempty | hPne
  · refine ⟨[], trivial, ?_⟩
    have hUempty : U = ∅ := by rw [hU_eq, hPempty]; simp
    have hAempty : A = ∅ := subset_empty_iff.1 (hUempty ▸ hAU)
    simpa [hAempty, unionIntervals] using hε
  · obtain ⟨e, he⟩ := (Set.to_countable P).exists_eq_range hPne
    let S : ℕ → Set ℝ := fun n ↦ ⋃ k ∈ Finset.range n, Ioo ((e k).1 : ℝ) ((e k).2 : ℝ)
    have hS_mono : Monotone S := fun _ _ hmn ↦ biUnion_subset_biUnion_left fun _ hk ↦
      Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le hmn)
    have hS_union : ⋃ n, S n = U := by
      rw [hU_eq, he]
      ext x
      simp only [S, mem_iUnion, Finset.mem_range, exists_prop, mem_range]
      exact ⟨fun ⟨_, k, _, h⟩ ↦ ⟨e k, ⟨k, rfl⟩, h⟩,
        fun ⟨_, ⟨k, rfl⟩, h⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, h⟩⟩
    obtain ⟨n, hn⟩ : ∃ n, volume (U \ S n) < ε / 2 := by
      rcases eq_or_ne (volume U) 0 with hU0 | hUpos
      · exact ⟨0, (measure_mono sdiff_subset).trans_lt (hU0.symm ▸ pos_iff_ne_zero.2 hε2)⟩
      · obtain ⟨n, hn⟩ := lt_iSup_iff.1 (by
          rw [← hS_mono.measure_iUnion, hS_union]
          exact ENNReal.sub_lt_self hUfin.ne hUpos hε2 : volume U - ε / 2 < ⨆ n, volume (S n))
        have hsub : S n ⊆ U := hS_union ▸ subset_iUnion S n
        have hfin : volume (S n) ≠ ∞ := ((measure_mono hsub).trans_lt hUfin).ne
        refine ⟨n, ?_⟩
        rw [measure_sdiff hsub (MeasurableSet.biUnion (Finset.range n).countable_toSet
            fun _ _ ↦ measurableSet_Ioo).nullMeasurableSet hfin,
          ENNReal.sub_lt_iff_lt_right hfin (measure_mono hsub)]
        rcases le_or_gt (ε / 2) (volume U) with hle | hgt
        · rwa [ENNReal.sub_lt_iff_lt_right (ne_top_of_le_ne_top hUfin.ne hle) hle, add_comm] at hn
        · exact hgt.trans_le (le_add_right le_rfl)
    have hSlist : ∀ m, ∃ L, ValidIntervals L ∧ unionIntervals L = S m := fun m ↦ by
      induction m with
      | zero => exact ⟨[], trivial, by simp [S, unionIntervals]⟩
      | succ k ih =>
        obtain ⟨L, hL, hLeq⟩ := ih
        obtain ⟨hv, hU', -⟩ := insertInterval_spec
          (Rat.cast_lt.2 ((he ▸ mem_range_self k : e k ∈ P).1)) hL
        refine ⟨insertInterval (e k).1 (e k).2 L, hv, ?_⟩
        simp only [S, Finset.range_add_one, Finset.set_biUnion_insert]
        rw [hU', hLeq]
    obtain ⟨L, hLv, hLeq⟩ := hSlist n
    have hsub : S n ⊆ U := hS_union ▸ subset_iUnion S n
    refine ⟨L, hLv, (measure_symmDiff_le A U (unionIntervals L)).trans_lt ?_⟩
    rw [hLeq, symmDiff_def, Set.sdiff_eq_empty.2 hAU, empty_union,
      symmDiff_def, Set.sdiff_eq_empty.2 hsub, union_empty]
    exact (ENNReal.add_lt_add hUdiff hn).trans_eq (ENNReal.add_halves ε)

private lemma unitConv_measurable_finite {A B : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAfin : volume A ≠ ∞) (hBfin : volume B ≠ ∞) :
    unitConv A B ≤
      unitConv (Ioo (-((volume A).toReal / 2)) ((volume A).toReal / 2))
        (Ioo (-((volume B).toReal / 2)) ((volume B).toReal / 2)) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 8
  have hδpos : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.2 hε).ne' ENNReal.ofNat_ne_top
  obtain ⟨LA, hLA, hAδ⟩ := exists_validIntervals_symmDiff_lt hA hAfin hδpos
  obtain ⟨LB, hLB, hBδ⟩ := exists_validIntervals_symmDiff_lt hB hBfin hδpos
  let A' := unionIntervals LA
  let B' := unionIntervals LB
  let As := Ioo (-((volume A).toReal / 2)) ((volume A).toReal / 2)
  let Bs := Ioo (-((volume B).toReal / 2)) ((volume B).toReal / 2)
  let A's := Ioo (-(totalLen LA / 2)) (totalLen LA / 2)
  let B's := Ioo (-(totalLen LB / 2)) (totalLen LB / 2)
  have hvol_symm : ∀ {S : Set ℝ} {L : List (ℝ × ℝ)},
      ValidIntervals L → volume S ≠ ∞ → volume (S ∆ unionIntervals L) < δ →
      volume (Ioo (-(totalLen L / 2)) (totalLen L / 2) ∆
        Ioo (-((volume S).toReal / 2)) ((volume S).toReal / 2)) ≤ δ := by
    intro S L hL hSfin hSδ
    have hvolL : volume (unionIntervals L) = ENNReal.ofReal (totalLen L) := volume_unionIntervals hL
    have hvolL_fin : volume (unionIntervals L) ≠ ∞ := hvolL ▸ ENNReal.ofReal_ne_top
    have hlenL : totalLen L = (volume (unionIntervals L)).toReal := by
      rw [hvolL, ENNReal.toReal_ofReal (totalLen_nonneg hL)]
    have hIoo_symm : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ →
        volume (Ioo (-r₁) r₁ ∆ Ioo (-r₂) r₂) ≤ ENNReal.ofReal (2 * |r₁ - r₂|) := by
      intro r₁ r₂ hr₁ hr₂
      rcases le_total r₁ r₂ with hle | hle
      · have hsub : Ioo (-r₁) r₁ ⊆ Ioo (-r₂) r₂ := Ioo_subset_Ioo (by linarith) hle
        rw [symmDiff_def, Set.sdiff_eq_empty.2 hsub, empty_union,
          measure_sdiff hsub measurableSet_Ioo.nullMeasurableSet
            (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top),
          Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_sub _ (by linarith),
          abs_of_nonpos (sub_nonpos.2 hle)]
        exact le_of_eq (by congr 1; ring)
      · have hsub : Ioo (-r₂) r₂ ⊆ Ioo (-r₁) r₁ := Ioo_subset_Ioo (by linarith) hle
        rw [symmDiff_def, Set.sdiff_eq_empty.2 hsub, union_empty,
          measure_sdiff hsub measurableSet_Ioo.nullMeasurableSet
            (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top),
          Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_sub _ (by linarith),
          abs_of_nonneg (sub_nonneg.2 hle)]
        exact le_of_eq (by congr 1; ring)
    have h1 := hIoo_symm (r₁ := totalLen L / 2) (r₂ := (volume S).toReal / 2)
      (div_nonneg (totalLen_nonneg hL) zero_le_two) (div_nonneg ENNReal.toReal_nonneg zero_le_two)
    rw [show 2 * |totalLen L / 2 - (volume S).toReal / 2| =
        |(volume (unionIntervals L)).toReal - (volume S).toReal| by
      rw [hlenL, ← sub_div, abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring] at h1
    have hdiff_le : ENNReal.ofReal |(volume (unionIntervals L)).toReal - (volume S).toReal| ≤
        volume (S ∆ unionIntervals L) := by
      rcases le_total (volume (unionIntervals L)) (volume S) with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.2 (ENNReal.toReal_mono hSfin hle)), neg_sub,
          ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hSfin,
          ENNReal.ofReal_toReal hvolL_fin]
        exact le_measure_sdiff.trans (measure_mono subset_union_left)
      · rw [abs_of_nonneg (sub_nonneg.2 (ENNReal.toReal_mono hvolL_fin hle)),
          ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hvolL_fin,
          ENNReal.ofReal_toReal hSfin]
        exact le_measure_sdiff.trans (measure_mono subset_union_right)
    exact (h1.trans hdiff_le).trans hSδ.le
  have h1 : unitConv A B ≤ unitConv A' B' + 2 * δ + 2 * δ :=
    (unitConv_le_add_symmDiff hA (measurableSet_unionIntervals LA)
      hB (measurableSet_unionIntervals LB)).trans
      (add_le_add (add_le_add_right (mul_le_mul_right hAδ.le 2) _) (mul_le_mul_right hBδ.le 2))
  have h2 : unitConv A' B' ≤ unitConv A's B's :=
    unitConv_unionIntervals_le (LA.length + LB.length) LA LB le_rfl hLA hLB
  have h3 : unitConv A's B's ≤ unitConv As Bs + 2 * δ + 2 * δ :=
    (unitConv_le_add_symmDiff measurableSet_Ioo measurableSet_Ioo
      measurableSet_Ioo measurableSet_Ioo).trans
      (add_le_add (add_le_add_right (mul_le_mul_right (hvol_symm hLA hAfin hAδ) 2) _)
        (mul_le_mul_right (hvol_symm hLB hBfin hBδ) 2))
  have h8 : 2 * δ + 2 * δ + (2 * δ + 2 * δ) = (ε : ℝ≥0∞) := by
    dsimp [δ]
    rw [show 2 * ((ε : ℝ≥0∞) / 8) + 2 * ((ε : ℝ≥0∞) / 8) +
        (2 * ((ε : ℝ≥0∞) / 8) + 2 * ((ε : ℝ≥0∞) / 8)) = ((ε : ℝ≥0∞) / 8) * 8 by ring]
    exact ENNReal.div_mul_cancel (by norm_num) ENNReal.ofNat_ne_top
  calc unitConv A B ≤ unitConv A' B' + 2 * δ + 2 * δ := h1
    _ ≤ (unitConv A's B's) + 2 * δ + 2 * δ := add_le_add_left (add_le_add_left h2 _) _
    _ ≤ (unitConv As Bs + 2 * δ + 2 * δ) + 2 * δ + 2 * δ := add_le_add_left (add_le_add_left h3 _) _
    _ = unitConv As Bs + (2 * δ + 2 * δ + (2 * δ + 2 * δ)) := by ac_rfl
    _ = unitConv As Bs + ε := by rw [h8]

private lemma lintegral_unitConv_layerCake {f g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * (Ioo (-1 : ℝ) 1).indicator 1 (x - y) * g y) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
        unitConv {x | ENNReal.ofReal s < f x} {y | ENNReal.ofReal t < g y} := by
  let μI : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ind : ℝ≥0∞ → ℝ → ℝ≥0∞ := fun a u ↦ ({v : ℝ | ENNReal.ofReal v < a}).indicator 1 u
  have hm_ic : ∀ {α : Type} [MeasurableSpace α] {u : α → ℝ} {v : α → ℝ≥0∞},
      Measurable u → Measurable v → Measurable fun a ↦ ind (v a) (u a) := fun {_ _ u v} hu hv ↦ by
    rw [show (fun a ↦ ind (v a) (u a)) = {a | ENNReal.ofReal (u a) < v a}.indicator 1 from
      funext fun a ↦ by simp only [ind, Set.indicator, Pi.one_apply, mem_ofPred_eq]]
    exact measurable_const.indicator (measurableSet_lt (ENNReal.measurable_ofReal.comp hu) hv)
  have hmi : ∀ a : ℝ≥0∞, Measurable (ind a) :=
    fun _ ↦ hm_ic (u := id) measurable_id measurable_const
  have hlayer : ∀ a : ℝ≥0∞, a = ∫⁻ r, ind a r ∂μI := fun a ↦ by
    have hm := measurableSet_lt ENNReal.measurable_ofReal (measurable_const (a := a))
    rw [lintegral_indicator_one hm, Measure.restrict_apply hm]
    rcases eq_or_ne a ∞ with rfl | ha
    · rw [show {u : ℝ | ENNReal.ofReal u < ∞} ∩ Ioi (0 : ℝ) = Ioi 0 by ext; simp, Real.volume_Ioi]
    · rw [show {u : ℝ | ENNReal.ofReal u < a} ∩ Ioi (0 : ℝ) = Ioo 0 a.toReal by
        ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (ENNReal.ofReal_lt_iff_lt_toReal h2.le ha).1 h1⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le ha).2 h2, h1⟩⟩,
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal ha]
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun q ↦
    ind (f q.1.1) q.2.1 * (Ioo (-1 : ℝ) 1).indicator 1 (q.1.1 - q.1.2) * ind (g q.1.2) q.2.2
  have hFm : Measurable F :=
    ((hm_ic (measurable_fst.comp measurable_snd) (hf.comp (measurable_fst.comp measurable_fst))).mul
      ((measurable_const.indicator measurableSet_Ioo).comp
        ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)))).mul
      (hm_ic (measurable_snd.comp measurable_snd) (hg.comp (measurable_snd.comp measurable_fst)))
  let νxy : Measure (ℝ × ℝ) := volume.prod volume
  have hpoint : ∀ xy : ℝ × ℝ, f xy.1 * (Ioo (-1 : ℝ) 1).indicator 1 (xy.1 - xy.2) * g xy.2 =
      ∫⁻ st : ℝ × ℝ, F (xy, st) ∂(μI.prod μI) := fun ⟨x, y⟩ ↦ by
    have hmr : Measurable fun st ↦ F ((x, y), st) :=
      hFm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hmr.aemeasurable, hlayer (f x), hlayer (g y),
      ← lintegral_mul_const _ (hmi _),
      ← lintegral_mul_const _ ((hmi _).mul_const _)]
    refine lintegral_congr fun s ↦ ?_
    rw [← lintegral_const_mul _ (hmi _)]
  have hLHS : (∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * (Ioo (-1 : ℝ) 1).indicator 1 (x - y) * g y) =
      ∫⁻ xy : ℝ × ℝ, f xy.1 * (Ioo (-1 : ℝ) 1).indicator 1 (xy.1 - xy.2) * g xy.2 ∂νxy :=
    (lintegral_prod _ (((hf.comp measurable_fst).mul
      ((measurable_const.indicator measurableSet_Ioo).comp
        (measurable_fst.sub measurable_snd))).mul
      (hg.comp measurable_snd)).aemeasurable).symm
  have hInt : Measurable fun st ↦ ∫⁻ xy : ℝ × ℝ, F (xy, st) ∂νxy :=
    Measurable.lintegral_prod_right' (hFm.comp measurable_swap)
  rw [hLHS, lintegral_congr hpoint, lintegral_lintegral_swap hFm.aemeasurable,
    lintegral_prod _ hInt.aemeasurable]
  refine lintegral_congr fun s ↦ lintegral_congr fun t ↦ ?_
  have hmxy : Measurable fun xy : ℝ × ℝ ↦ F (xy, (s, t)) :=
    hFm.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_prod _ hmxy.aemeasurable]
  exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
    simp only [F, ind, Set.indicator, Pi.one_apply, mem_ofPred_eq]

/-- One-dimensional unit-interval Riesz rearrangement inequality: for measurable functions
`f, g, fs, gs : ℝ → ℝ≥0∞` whose positive superlevel sets have finite measure and satisfy
`{x | ENNReal.ofReal s < fs x} = Ioo (-v_f / 2) (v_f / 2)` (and similarly for `gs`), the double
integral against the indicator of `Ioo (-1 : ℝ) 1` can only increase under symmetrization. -/
theorem lintegral_unitInterval_riesz_1d {f g fs gs : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hfs : Measurable fs) (hgs : Measurable gs)
    (hf_fin : ∀ s : ℝ, 0 < s → volume {x : ℝ | ENNReal.ofReal s < f x} ≠ ∞)
    (hg_fin : ∀ t : ℝ, 0 < t → volume {y : ℝ | ENNReal.ofReal t < g y} ≠ ∞)
    (hfs_eq : ∀ s : ℝ, 0 < s →
      {x : ℝ | ENNReal.ofReal s < fs x} =
        Ioo (-((volume {x : ℝ | ENNReal.ofReal s < f x}).toReal / 2))
          ((volume {x : ℝ | ENNReal.ofReal s < f x}).toReal / 2))
    (hgs_eq : ∀ t : ℝ, 0 < t →
      {y : ℝ | ENNReal.ofReal t < gs y} =
        Ioo (-((volume {y : ℝ | ENNReal.ofReal t < g y}).toReal / 2))
          ((volume {y : ℝ | ENNReal.ofReal t < g y}).toReal / 2)) :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ, f x * (Ioo (-1 : ℝ) 1).indicator 1 (x - y) * g y) ≤
      ∫⁻ x : ℝ, ∫⁻ y : ℝ, fs x * (Ioo (-1 : ℝ) 1).indicator 1 (x - y) * gs y := by
  rw [lintegral_unitConv_layerCake hf hg, lintegral_unitConv_layerCake hfs hgs]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦
    setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
  rw [hfs_eq s hs, hgs_eq t ht]
  exact unitConv_measurable_finite (measurableSet_lt measurable_const hf)
    (measurableSet_lt measurable_const hg) (hf_fin s hs) (hg_fin t ht)

end Papers.arxiv_1003_3166

end
