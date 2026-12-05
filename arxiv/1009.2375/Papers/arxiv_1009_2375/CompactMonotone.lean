module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2375.HeightProfile
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.VietorisTopology

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Hausdorff Compactness, Volume Continuity, and 2D Truncation of Orthant-Monotone Sets

This module develops two structural ingredients for Claim 5 (`\label{claim_final}`, lines
292–337 of `kkmultidim.tex`) in Boris Bukh's *Multidimensional Kruskal–Katona theorem*
(`arXiv:1009.2375v2`):

1. **Hausdorff compactness and volume continuity**:
   - `isClosed_isOrthantMonotone`: the orthant-monotone nonempty compact subsets of `Fin d → ℝ`
     form a closed subset of `TopologicalSpace.NonemptyCompacts (Fin d → ℝ)`.
   - `orthantInflate`, `orthantDeflate`: `δ`-inflations and `δ`-deflations inside `[0, ∞)^d`.
   - `continuousOn_volume_real_orthantMonotone`: `K ↦ volume.real (K : Set (Fin d → ℝ))` is
     continuous with respect to the Hausdorff metric on orthant-monotone nonempty compacts.
   - `continuousOn_volume_real_image_orthantMonotone`: `K ↦ volume.real (f '' K)` is continuous
     on orthant-monotone nonempty compacts for continuous strictly increasing `f` on `[0, ∞)`
     with `f 0 = 0`.
   - `exists_isMinOn_monotone_orthantBox`: existence of a minimizer of `K ↦ volume.real (f '' K)`
     among orthant-monotone nonempty compact subsets of `orthantBox b` of prescribed volume `V`.

2. **Two-dimensional axis swap and mass-preserving truncation**:
   - `swapFinTwo`: coordinate transposition `![p 1, p 0]` on `Fin 2 → ℝ`, preserving Lebesgue
     measure, orthant-monotonicity, and coordinatewise maps `f`.
   - `truncProfile`, `truncSet`: the truncated height profile `g_t` and truncated monotone set
     `M_t` on `[0, t]`, together with closedness, compactness, bounding box,
     orthant-monotonicity, height-profile identity, and area preservation
     `volume.real (truncSet M t) = volume.real M`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1009_2375

open Filter MeasureTheory Metric Set Topology
open scoped Topology ENNReal

/-! ### 1. Hausdorff Closedness, Volume Continuity, and Minimizers -/

section HausdorffCompact

/-- The subset of `TopologicalSpace.NonemptyCompacts (Fin d → ℝ)` consisting of orthant-monotone
sets is closed in the Hausdorff topology. -/
theorem isClosed_isOrthantMonotone (d : ℕ) :
    IsClosed {K : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) |
      IsOrthantMonotone (K : Set (Fin d → ℝ))} := by
  let S : Set (TopologicalSpace.NonemptyCompacts (Fin d → ℝ)) :=
    {K | IsOrthantMonotone (K : Set (Fin d → ℝ))}
  rw [← closure_subset_iff_isClosed]
  intro K hK
  have hS_nonneg :
      S ⊆ {L : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) |
        (L : Set (Fin d → ℝ)) ⊆ Set.univ.pi fun _ : Fin d ↦ Set.Ici 0} :=
    fun L hL x hx i _ ↦ hL.nonneg hx i
  have hclosed_nonneg :
      IsClosed {L : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) |
        (L : Set (Fin d → ℝ)) ⊆ Set.univ.pi fun _ : Fin d ↦ Set.Ici 0} :=
    TopologicalSpace.NonemptyCompacts.isClosed_subsets_of_isClosed
      (isClosed_set_pi fun _ _ ↦ isClosed_Ici)
  have hK_nonneg_sub : (K : Set (Fin d → ℝ)) ⊆ Set.univ.pi fun _ : Fin d ↦ Set.Ici 0 :=
    closure_minimal hS_nonneg hclosed_nonneg hK
  refine isOrthantMonotone_iff.mpr ⟨fun x hx i ↦ hK_nonneg_sub hx i (mem_univ i), ?_⟩
  intro x y hy hx0 hxy
  rw [← K.isCompact.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨L, hLS, hdistKL⟩ := Metric.mem_closure_iff.mp hK (ε / 2) (half_pos hε)
  have hL_mono : IsOrthantMonotone (L : Set (Fin d → ℝ)) := hLS
  have hKL_hd : hausdorffDist (K : Set (Fin d → ℝ)) (L : Set (Fin d → ℝ)) < ε / 2 := by
    rwa [← TopologicalSpace.NonemptyCompacts.dist_eq]
  have hKL_fin : hausdorffEDist (K : Set (Fin d → ℝ)) (L : Set (Fin d → ℝ)) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty L.nonempty
      K.isCompact.isBounded L.isCompact.isBounded
  obtain ⟨y', hy'L, hyy'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy hKL_hd hKL_fin
  let x' : Fin d → ℝ := fun i ↦ min (x i) (y' i)
  have hx'L : x' ∈ (L : Set (Fin d → ℝ)) :=
    hL_mono.down hy'L (fun i ↦ le_min (hx0 i) (hL_mono.nonneg hy'L i))
      (fun i ↦ min_le_right _ _)
  have hxx' : dist x x' < ε / 2 := by
    rw [dist_pi_lt_iff (half_pos hε)]
    intro i
    have hyi : dist (y i) (y' i) < ε / 2 := (dist_le_pi_dist y y' i).trans_lt hyy'
    rw [Real.dist_eq] at hyi ⊢
    rcases le_or_gt (x i) (y' i) with hle | hlt
    · simp only [x', min_eq_left hle, sub_self, abs_zero]
      exact half_pos hε
    · have hpos : 0 ≤ x i - y' i := sub_nonneg.mpr hlt.le
      have hle_y : x i - y' i ≤ y i - y' i := sub_le_sub_right (hxy i) (y' i)
      simp only [x', min_eq_right hlt.le, abs_of_nonneg hpos]
      exact hle_y.trans_lt ((le_abs_self _).trans_lt hyi)
  obtain ⟨z, hzK, hzx'⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hx'L hKL_hd hKL_fin
  rw [dist_comm] at hzx'
  exact ⟨z, hzK, (dist_triangle x x' z).trans_lt (by linarith)⟩

/-- The `δ`-inflation of a subset `K ⊆ [0, ∞)^d` inside the nonnegative orthant `[0, ∞)^d`:
points `x ∈ [0, ∞)^d` whose coordinatewise `δ`-deflation `(max 0 (x i - δ))_i` lies in `K`. -/
def orthantInflate {d : ℕ} (K : Set (Fin d → ℝ)) (δ : ℝ) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ | (∀ i : Fin d, 0 ≤ x i) ∧ (fun i ↦ max 0 (x i - δ)) ∈ K}

/-- Definitional expansion of `orthantInflate`. -/
theorem orthantInflate_def {d : ℕ} (K : Set (Fin d → ℝ)) (δ : ℝ) :
    orthantInflate K δ =
      {x : Fin d → ℝ | (∀ i : Fin d, 0 ≤ x i) ∧ (fun i ↦ max 0 (x i - δ)) ∈ K} := by
  rfl

/-- Membership characterization for `orthantInflate K δ`. -/
@[simp, grind =]
theorem mem_orthantInflate {d : ℕ} {K : Set (Fin d → ℝ)} {δ : ℝ} {x : Fin d → ℝ} :
    x ∈ orthantInflate K δ ↔ (∀ i : Fin d, 0 ≤ x i) ∧ (fun i ↦ max 0 (x i - δ)) ∈ K :=
  Iff.rfl

/-- The `δ`-deflation of a subset `K ⊆ Fin d → ℝ`: the downward translate by `(δ, …, δ)` of the
points of `K` having all coordinates at least `δ`. -/
def orthantDeflate {d : ℕ} (K : Set (Fin d → ℝ)) (δ : ℝ) : Set (Fin d → ℝ) :=
  (fun x : Fin d → ℝ ↦ fun i ↦ x i - δ) '' (K ∩ Set.univ.pi fun _ : Fin d ↦ Set.Ici δ)

/-- Definitional expansion of `orthantDeflate`. -/
theorem orthantDeflate_def {d : ℕ} (K : Set (Fin d → ℝ)) (δ : ℝ) :
    orthantDeflate K δ =
      (fun x : Fin d → ℝ ↦ fun i ↦ x i - δ) ''
        (K ∩ Set.univ.pi fun _ : Fin d ↦ Set.Ici δ) := by
  rfl

/-- Membership characterization for `orthantDeflate K δ`. -/
@[simp, grind =]
theorem mem_orthantDeflate {d : ℕ} {K : Set (Fin d → ℝ)} {δ : ℝ} {y : Fin d → ℝ} :
    y ∈ orthantDeflate K δ ↔ (∀ i : Fin d, 0 ≤ y i) ∧ (fun i ↦ y i + δ) ∈ K := by
  rw [orthantDeflate_def]
  constructor
  · rintro ⟨x, ⟨hxK, hxIci⟩, rfl⟩
    refine ⟨fun i ↦ sub_nonneg.mpr (hxIci i (mem_univ i)), ?_⟩
    simpa [sub_add_cancel] using hxK
  · rintro ⟨hy0, hyK⟩
    exact ⟨fun i ↦ y i + δ, ⟨hyK, fun i _ ↦ le_add_of_nonneg_left (hy0 i)⟩,
      funext fun i ↦ add_sub_cancel_right (y i) δ⟩

private lemma isClosed_orthantInflate {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsClosed K)
    (δ : ℝ) : IsClosed (orthantInflate K δ) := by
  have heq : orthantInflate K δ =
      (Set.univ.pi fun _ : Fin d ↦ Set.Ici 0) ∩
        (fun x : Fin d → ℝ ↦ fun i ↦ max 0 (x i - δ)) ⁻¹' K := by
    ext x
    simp only [mem_orthantInflate, mem_inter_iff, mem_univ_pi, mem_Ici, mem_preimage]
  rw [heq]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Ici).inter (hK.preimage
    (continuous_pi fun i ↦ continuous_const.max ((continuous_apply i).sub continuous_const)))

private lemma orthantInflate_measure_ne_top {d : ℕ}
    (K : TopologicalSpace.NonemptyCompacts (Fin d → ℝ)) (δ : ℝ) :
    volume (orthantInflate (K : Set (Fin d → ℝ)) δ) ≠ ⊤ := by
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let R' : ℝ := max R 0
  have hK_bdd : ∀ x ∈ (K : Set (Fin d → ℝ)), ∀ i : Fin d, x i ≤ R' := fun x hx i ↦ by
    have hball : x ∈ Metric.closedBall (0 : Fin d → ℝ) R' :=
      (Metric.closedBall_subset_closedBall (le_max_left R 0)) (hR hx)
    rw [closedBall_pi _ (le_max_right R 0)] at hball
    have hbi := hball i (mem_univ i)
    rw [Metric.mem_closedBall, Pi.zero_apply, dist_zero_right, Real.norm_eq_abs] at hbi
    exact (le_abs_self (x i)).trans hbi
  have hsub : orthantInflate (K : Set (Fin d → ℝ)) δ ⊆ orthantCube (R' + δ) d := by
    intro x hx
    rw [mem_orthantInflate] at hx
    rw [mem_orthantCube]
    intro i
    refine ⟨hx.1 i, ?_⟩
    linarith [hK_bdd _ hx.2 i, le_max_right (0 : ℝ) (x i - δ)]
  exact ((measure_mono hsub).trans_lt (isCompact_orthantCube _ _).measure_lt_top).ne

private lemma orthantDeflate_subset_of_hausdorffDist_lt {d : ℕ}
    {K L : TopologicalSpace.NonemptyCompacts (Fin d → ℝ)}
    (hL_mono : IsOrthantMonotone (L : Set (Fin d → ℝ))) {δ : ℝ} (hdist : dist K L < δ) :
    orthantDeflate (K : Set (Fin d → ℝ)) δ ⊆ (L : Set (Fin d → ℝ)) := by
  intro y hy
  rw [mem_orthantDeflate] at hy
  have hKL_hd : hausdorffDist (K : Set (Fin d → ℝ)) (L : Set (Fin d → ℝ)) < δ := by
    rwa [← TopologicalSpace.NonemptyCompacts.dist_eq]
  have hKL_fin : hausdorffEDist (K : Set (Fin d → ℝ)) (L : Set (Fin d → ℝ)) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty L.nonempty
      K.isCompact.isBounded L.isCompact.isBounded
  obtain ⟨z, hzL, hxz⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy.2 hKL_hd hKL_fin
  refine hL_mono.down hzL hy.1 fun i ↦ ?_
  have hi : dist (y i + δ) (z i) < δ := (dist_le_pi_dist (fun i ↦ y i + δ) z i).trans_lt hxz
  rw [Real.dist_eq, abs_lt] at hi
  linarith [hi.2]

private lemma subset_orthantInflate_of_hausdorffDist_lt {d : ℕ}
    {K L : TopologicalSpace.NonemptyCompacts (Fin d → ℝ)}
    (hK_mono : IsOrthantMonotone (K : Set (Fin d → ℝ)))
    (hL_mono : IsOrthantMonotone (L : Set (Fin d → ℝ))) {δ : ℝ} (hdist : dist K L < δ) :
    (L : Set (Fin d → ℝ)) ⊆ orthantInflate (K : Set (Fin d → ℝ)) δ := by
  intro y hyL
  rw [mem_orthantInflate]
  refine ⟨fun i ↦ hL_mono.nonneg hyL i, ?_⟩
  have hKL_hd : hausdorffDist (K : Set (Fin d → ℝ)) (L : Set (Fin d → ℝ)) < δ := by
    rwa [← TopologicalSpace.NonemptyCompacts.dist_eq]
  have hKL_fin : hausdorffEDist (K : Set (Fin d → ℝ)) (L : Set (Fin d → ℝ)) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty L.nonempty
      K.isCompact.isBounded L.isCompact.isBounded
  obtain ⟨x, hxK, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hyL hKL_hd hKL_fin
  refine hK_mono.down hxK (fun i ↦ le_max_left _ _) fun i ↦ max_le (hK_mono.nonneg hxK i) ?_
  have hi : dist (x i) (y i) < δ := (dist_le_pi_dist x y i).trans_lt hxy
  rw [Real.dist_eq, abs_lt] at hi
  linarith [hi.1]

private lemma volume_orthantDeflate_eq {d : ℕ} (K : Set (Fin d → ℝ)) (δ : ℝ) :
    volume (orthantDeflate K δ) = volume (K ∩ Set.univ.pi fun _ : Fin d ↦ Set.Ici δ) := by
  let c : Fin d → ℝ := fun _ ↦ δ
  have himg : orthantDeflate K δ =
      (fun y : Fin d → ℝ ↦ c + y) ⁻¹' (K ∩ Set.univ.pi fun _ : Fin d ↦ Set.Ici δ) := by
    ext y
    simp only [mem_orthantDeflate, mem_preimage, mem_inter_iff, mem_univ_pi, mem_Ici, c,
      Pi.add_apply]
    have hadd : c + y = fun i ↦ y i + δ := funext fun i ↦ add_comm δ (y i)
    constructor
    · rintro ⟨hy0, hyK⟩
      refine ⟨?_, fun i ↦ by linarith [hy0 i]⟩
      rw [hadd]
      exact hyK
    · rintro ⟨hyK, hyc⟩
      refine ⟨fun i ↦ by linarith [hyc i], ?_⟩
      rw [← hadd]
      exact hyK
  rw [himg, MeasureTheory.measure_preimage_add]

private lemma tendsto_volume_orthantDeflate {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK_mono : IsOrthantMonotone K) :
    Tendsto (fun n : ℕ ↦ volume (orthantDeflate K (1 / ((n : ℝ) + 1))))
      atTop (𝓝 (volume K)) := by
  let D : ℕ → Set (Fin d → ℝ) := fun n ↦ K ∩ Set.univ.pi fun _ : Fin d ↦ Set.Ici (1 / ((n : ℝ) + 1))
  have hmono : Monotone D := by
    intro m n hmn x ⟨hxK, hxIci⟩
    refine ⟨hxK, fun i _ ↦ ?_⟩
    have hδ : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
    exact hδ.trans (hxIci i (mem_univ i))
  have hunion : (⋃ n : ℕ, D n) = K ∩ posOrthant d := by
    ext x
    simp only [mem_iUnion, D, mem_inter_iff, mem_univ_pi, mem_Ici, mem_posOrthant]
    constructor
    · rintro ⟨n, hxK, hxn⟩
      exact ⟨hxK, fun i ↦ lt_of_lt_of_le (by positivity) (hxn i)⟩
    · rintro ⟨hxK, hxpos⟩
      have hex : ∀ i : Fin d, ∃ n : ℕ, 1 / ((n : ℝ) + 1) ≤ x i := fun i ↦ by
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hxpos i)
        exact ⟨n, hn.le⟩
      choose f hf using hex
      refine ⟨Finset.univ.sup f, hxK, fun i ↦ ?_⟩
      have hle : f i ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ i)
      have hdiv : (1 : ℝ) / ((Finset.univ.sup f : ℕ) + 1) ≤ 1 / ((f i : ℝ) + 1) := by gcongr
      exact hdiv.trans (hf i)
  have hvol_eq : volume (K ∩ posOrthant d) = volume K := by
    have hnull : volume (K \ posOrthant d) = 0 :=
      volume_sdiff_posOrthant_eq_zero fun x hx i ↦ hK_mono.nonneg hx i
    refine le_antisymm (measure_mono inter_subset_left) ?_
    have hsub : K ⊆ (K ∩ posOrthant d) ∪ (K \ posOrthant d) := fun x hx ↦ by
      by_cases hp : x ∈ posOrthant d
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hx, hp⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by simp [hnull]))
  have hten := tendsto_measure_iUnion_atTop (μ := (volume : Measure (Fin d → ℝ))) hmono
  rw [hunion, hvol_eq] at hten
  exact hten.congr fun n ↦ (volume_orthantDeflate_eq K (1 / ((n : ℝ) + 1))).symm

private lemma tendsto_volume_orthantInflate {d : ℕ}
    {K : TopologicalSpace.NonemptyCompacts (Fin d → ℝ)}
    (hK_mono : IsOrthantMonotone (K : Set (Fin d → ℝ))) :
    Tendsto (fun n : ℕ ↦ volume (orthantInflate (K : Set (Fin d → ℝ)) (1 / ((n : ℝ) + 1))))
      atTop (𝓝 (volume (K : Set (Fin d → ℝ)))) := by
  let I : ℕ → Set (Fin d → ℝ) := fun n ↦ orthantInflate (K : Set (Fin d → ℝ)) (1 / ((n : ℝ) + 1))
  have hanti : Antitone I := fun m n hmn x hx ↦ by
    rw [mem_orthantInflate] at hx ⊢
    refine ⟨hx.1, hK_mono.down hx.2 (fun _ ↦ le_max_left _ _) fun i ↦ ?_⟩
    gcongr
  have hnull_meas : ∀ n : ℕ, NullMeasurableSet (I n) (volume : Measure (Fin d → ℝ)) := fun n ↦
    (isClosed_orthantInflate K.isCompact.isClosed _).measurableSet.nullMeasurableSet
  have hinter : (⋂ n : ℕ, I n) = (K : Set (Fin d → ℝ)) := by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx
      have h_mem : ∀ n : ℕ, (fun i : Fin d ↦ max 0 (x i - 1 / ((n : ℝ) + 1))) ∈
          (K : Set (Fin d → ℝ)) := fun n ↦ (mem_orthantInflate.mp (hx n)).2
      have hx0 : ∀ i : Fin d, 0 ≤ x i := (mem_orthantInflate.mp (hx 0)).1
      have hten : Tendsto (fun n : ℕ ↦ fun i : Fin d ↦ max 0 (x i - 1 / ((n : ℝ) + 1)))
          atTop (𝓝 x) := by
        rw [tendsto_pi_nhds]
        intro i
        have hsub : Tendsto (fun n : ℕ ↦ x i - 1 / ((n : ℝ) + 1)) atTop (𝓝 (x i - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        have hmax : Tendsto (fun n : ℕ ↦ max (0 : ℝ) (x i - 1 / ((n : ℝ) + 1))) atTop
            (𝓝 (max (0 : ℝ) (x i - 0))) :=
          (Continuous.tendsto (continuous_const.max continuous_id) _).comp hsub
        simpa [sub_zero, max_eq_right (hx0 i)] using hmax
      exact K.isCompact.isClosed.mem_of_tendsto hten (Filter.Eventually.of_forall h_mem)
    · intro hxK n
      rw [mem_orthantInflate]
      exact ⟨fun i ↦ hK_mono.nonneg hxK i,
        hK_mono.down hxK (fun _ ↦ le_max_left _ _) fun i ↦
          max_le (hK_mono.nonneg hxK i) (sub_le_self _ (by positivity))⟩
  have hten := tendsto_measure_iInter_atTop (μ := (volume : Measure (Fin d → ℝ)))
    hnull_meas hanti ⟨0, orthantInflate_measure_ne_top K _⟩
  rwa [hinter] at hten

/-- Lebesgue volume `K ↦ volume.real (K : Set (Fin d → ℝ))` is continuous with respect to the
Hausdorff metric on the set of orthant-monotone nonempty compact subsets of `Fin d → ℝ`. -/
theorem continuousOn_volume_real_orthantMonotone (d : ℕ) :
    ContinuousOn
      (fun K : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) ↦
        volume.real (K : Set (Fin d → ℝ)))
      {K | IsOrthantMonotone (K : Set (Fin d → ℝ))} := by
  intro K hK
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hK_mono : IsOrthantMonotone (K : Set (Fin d → ℝ)) := hK
  have hK_fin : volume (K : Set (Fin d → ℝ)) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have hten_def : Tendsto (fun n : ℕ ↦ volume.real (orthantDeflate (K : Set (Fin d → ℝ))
      (1 / ((n : ℝ) + 1)))) atTop (𝓝 (volume.real (K : Set (Fin d → ℝ)))) :=
    (ENNReal.tendsto_toReal hK_fin).comp (tendsto_volume_orthantDeflate hK_mono)
  have hten_inf : Tendsto (fun n : ℕ ↦ volume.real (orthantInflate (K : Set (Fin d → ℝ))
      (1 / ((n : ℝ) + 1)))) atTop (𝓝 (volume.real (K : Set (Fin d → ℝ)))) :=
    (ENNReal.tendsto_toReal hK_fin).comp (tendsto_volume_orthantInflate hK_mono)
  have hev_def : ∀ᶠ n : ℕ in atTop,
      volume.real (K : Set (Fin d → ℝ)) - ε <
        volume.real (orthantDeflate (K : Set (Fin d → ℝ)) (1 / ((n : ℝ) + 1))) :=
    (tendsto_order.1 hten_def).1 _ (sub_lt_self _ hε)
  have hev_inf : ∀ᶠ n : ℕ in atTop,
      volume.real (orthantInflate (K : Set (Fin d → ℝ)) (1 / ((n : ℝ) + 1))) <
        volume.real (K : Set (Fin d → ℝ)) + ε :=
    (tendsto_order.1 hten_inf).2 _ (lt_add_of_pos_right _ hε)
  obtain ⟨n, hndef, hninf⟩ := (hev_def.and hev_inf).exists
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  refine ⟨δ, by positivity, fun L hL hdist ↦ ?_⟩
  have hL_mono : IsOrthantMonotone (L : Set (Fin d → ℝ)) := hL
  rw [dist_comm] at hdist
  have hsub1 : orthantDeflate (K : Set (Fin d → ℝ)) δ ⊆ (L : Set (Fin d → ℝ)) :=
    orthantDeflate_subset_of_hausdorffDist_lt hL_mono hdist
  have hsub2 : (L : Set (Fin d → ℝ)) ⊆ orthantInflate (K : Set (Fin d → ℝ)) δ :=
    subset_orthantInflate_of_hausdorffDist_lt hK_mono hL_mono hdist
  have hle1 : volume.real (orthantDeflate (K : Set (Fin d → ℝ)) δ) ≤
      volume.real (L : Set (Fin d → ℝ)) := measureReal_mono hsub1 L.isCompact.measure_lt_top.ne
  have hle2 : volume.real (L : Set (Fin d → ℝ)) ≤
      volume.real (orthantInflate (K : Set (Fin d → ℝ)) δ) :=
    measureReal_mono hsub2 (orthantInflate_measure_ne_top K δ)
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Coordinatewise image volume `K ↦ volume.real ((fun x i ↦ f (x i)) '' (K : Set _))` is
continuous on orthant-monotone nonempty compact subsets of `Fin d → ℝ` when `f : ℝ → ℝ` vanishes
at `0` and is continuous and strictly increasing on `[0, ∞)`. -/
theorem continuousOn_volume_real_image_orthantMonotone (d : ℕ) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_mono : StrictMonoOn f (Set.Ici 0)) :
    ContinuousOn
      (fun K : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) ↦
        volume.real ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' (K : Set (Fin d → ℝ))))
      {K | IsOrthantMonotone (K : Set (Fin d → ℝ))} := by
  let g : (Fin d → ℝ) → (Fin d → ℝ) := fun x i ↦ f (max 0 (x i))
  have hg_cont : Continuous g :=
    continuous_pi fun i ↦ (hf_cont.comp_continuous (continuous_const.max continuous_id)
      fun t ↦ mem_Ici.mpr (le_max_left 0 t)).comp (continuous_apply i)
  let Φ : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) →
      TopologicalSpace.NonemptyCompacts (Fin d → ℝ) :=
    TopologicalSpace.NonemptyCompacts.map g hg_cont
  have hΦ_coe : ∀ K : TopologicalSpace.NonemptyCompacts (Fin d → ℝ),
      IsOrthantMonotone (K : Set (Fin d → ℝ)) →
      ((Φ K : TopologicalSpace.NonemptyCompacts (Fin d → ℝ)) : Set (Fin d → ℝ)) =
        (fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' (K : Set (Fin d → ℝ)) := by
    intro K hK
    rw [TopologicalSpace.NonemptyCompacts.coe_map]
    ext y
    constructor <;> · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, funext fun i ↦ by
      simp [g, max_eq_right (hK.nonneg hx i)]⟩
  have hcomp : ContinuousOn
      (fun K : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) ↦
        volume.real ((Φ K : Set (Fin d → ℝ))))
      {K | IsOrthantMonotone (K : Set (Fin d → ℝ))} := by
    refine (continuousOn_volume_real_orthantMonotone d).comp
      hg_cont.nonemptyCompacts_map.continuousOn ?_
    intro K hK
    rw [mem_ofPred_eq] at hK ⊢
    rw [hΦ_coe K hK]
    exact hK.image hf0 hf_mono hf_cont
  refine hcomp.congr fun K hK ↦ ?_
  dsimp only
  rw [hΦ_coe K hK]

/-- Among orthant-monotone nonempty compact subsets of `orthantBox b` with fixed Lebesgue volume
`V`, the coordinatewise image volume `K ↦ volume.real ((fun x i ↦ f (x i)) '' (K : Set _))`
attains its minimum whenever the feasible family is nonempty. -/
theorem exists_isMinOn_monotone_orthantBox {d : ℕ} (b : Fin d → ℝ) (V : ℝ) {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hne : ({K : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) |
      (K : Set (Fin d → ℝ)) ⊆ orthantBox b ∧
        IsOrthantMonotone (K : Set (Fin d → ℝ)) ∧
        volume.real (K : Set (Fin d → ℝ)) = V}).Nonempty) :
    ∃ K₀ ∈ ({K : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) |
      (K : Set (Fin d → ℝ)) ⊆ orthantBox b ∧
        IsOrthantMonotone (K : Set (Fin d → ℝ)) ∧
        volume.real (K : Set (Fin d → ℝ)) = V}),
      IsMinOn
        (fun K : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) ↦
          volume.real ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' (K : Set (Fin d → ℝ))))
        {K : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) |
          (K : Set (Fin d → ℝ)) ⊆ orthantBox b ∧
            IsOrthantMonotone (K : Set (Fin d → ℝ)) ∧
            volume.real (K : Set (Fin d → ℝ)) = V} K₀ := by
  let S_box : Set (TopologicalSpace.NonemptyCompacts (Fin d → ℝ)) :=
    {K | (K : Set (Fin d → ℝ)) ⊆ orthantBox b}
  let S_mono : Set (TopologicalSpace.NonemptyCompacts (Fin d → ℝ)) :=
    {K | IsOrthantMonotone (K : Set (Fin d → ℝ))}
  let S_vol : Set (TopologicalSpace.NonemptyCompacts (Fin d → ℝ)) :=
    {K ∈ S_mono | volume.real (K : Set (Fin d → ℝ)) = V}
  have hS_box_cpt : IsCompact S_box :=
    TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_orthantBox b)
  have hS_mono_closed : IsClosed S_mono := isClosed_isOrthantMonotone d
  have hS_vol_closed : IsClosed S_vol :=
    (continuousOn_volume_real_orthantMonotone d).preimage_isClosed_of_isClosed
      hS_mono_closed isClosed_singleton
  have hS_eq :
      {K : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) |
        (K : Set (Fin d → ℝ)) ⊆ orthantBox b ∧
          IsOrthantMonotone (K : Set (Fin d → ℝ)) ∧
          volume.real (K : Set (Fin d → ℝ)) = V} = S_box ∩ S_vol := by
    ext K
    simp only [S_box, S_vol, S_mono, mem_ofPred_eq, mem_inter_iff]
  have hS_cpt : IsCompact (S_box ∩ S_vol) := hS_box_cpt.inter_right hS_vol_closed
  have hcont : ContinuousOn
      (fun K : TopologicalSpace.NonemptyCompacts (Fin d → ℝ) ↦
        volume.real ((fun x : Fin d → ℝ ↦ fun i ↦ f (x i)) '' (K : Set (Fin d → ℝ))))
      (S_box ∩ S_vol) :=
    (continuousOn_volume_real_image_orthantMonotone d hf0 hf_cont hf_mono).mono fun _ hK ↦ hK.2.1
  rw [hS_eq]
  exact hS_cpt.exists_isMinOn (hS_eq ▸ hne) hcont

end HausdorffCompact

/-! ### 2. Coordinate Swap and 2D Mass-Preserving Truncation -/

section SwapAndTruncation

/-- Coordinate transposition `![p 1, p 0]` on `Fin 2 → ℝ`. -/
def swapFinTwo (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![p 1, p 0]

/-- Definitional expansion of `swapFinTwo`. -/
theorem swapFinTwo_def (p : Fin 2 → ℝ) : swapFinTwo p = ![p 1, p 0] := by rfl

/-- Coordinate evaluation of `swapFinTwo`. -/
@[simp, grind =]
theorem swapFinTwo_apply (p : Fin 2 → ℝ) (i : Fin 2) : swapFinTwo p i = ![p 1, p 0] i := by
  rw [swapFinTwo_def]

/-- Vector evaluation of `swapFinTwo` on `![x, y]`. -/
@[simp]
theorem swapFinTwo_vec (x y : ℝ) : swapFinTwo ![x, y] = ![y, x] := by
  ext i
  fin_cases i <;> simp

/-- `swapFinTwo` is an involution on `Fin 2 → ℝ`. -/
theorem swapFinTwo_involutive : Function.Involutive swapFinTwo := fun p ↦ by
  ext i
  fin_cases i <;> simp

/-- Applying `swapFinTwo` twice returns the original point. -/
@[simp]
theorem swapFinTwo_swapFinTwo (p : Fin 2 → ℝ) : swapFinTwo (swapFinTwo p) = p :=
  swapFinTwo_involutive p

/-- `swapFinTwo` is continuous on `Fin 2 → ℝ`. -/
theorem continuous_swapFinTwo : Continuous swapFinTwo := by
  have heq : swapFinTwo = fun p : Fin 2 → ℝ ↦ ![p 1, p 0] := funext swapFinTwo_def
  rw [heq]
  exact continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_apply 1
    · exact continuous_apply 0

/-- `swapFinTwo` preserves two-dimensional Lebesgue measure. -/
theorem measurePreserving_swapFinTwo :
    MeasurePreserving swapFinTwo (volume : Measure (Fin 2 → ℝ)) volume := by
  refine ⟨continuous_swapFinTwo.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply continuous_swapFinTwo.measurable (MeasurableSet.univ_pi hs)]
  have hpre : swapFinTwo ⁻¹' (Set.univ.pi s) = Set.univ.pi ![s 1, s 0] := by
    ext p
    simp only [mem_preimage, mem_univ_pi, swapFinTwo_apply]
    exact ⟨fun h i ↦ by fin_cases i <;> [exact h 1; exact h 0],
      fun h i ↦ by fin_cases i <;> [exact h 1; exact h 0]⟩
  rw [hpre, MeasureTheory.volume_pi_pi, Fin.prod_univ_two, Fin.prod_univ_two]
  exact mul_comm _ _

/-- Because `swapFinTwo` is an involution, `swapFinTwo '' M` coincides with `swapFinTwo ⁻¹' M`. -/
theorem image_swapFinTwo_eq_preimage (M : Set (Fin 2 → ℝ)) :
    swapFinTwo '' M = swapFinTwo ⁻¹' M := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [mem_preimage] using hq
  · intro hp
    exact ⟨swapFinTwo p, hp, swapFinTwo_swapFinTwo p⟩

/-- `swapFinTwo` preserves orthant-monotonicity. -/
theorem IsOrthantMonotone.image_swapFinTwo {M : Set (Fin 2 → ℝ)} (hM : IsOrthantMonotone M) :
    IsOrthantMonotone (swapFinTwo '' M) := by
  refine isOrthantMonotone_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ i
    fin_cases i <;> [exact hM.nonneg hp 1; exact hM.nonneg hp 0]
  · rintro x _ ⟨w, hw, rfl⟩ hx0 hxy
    refine ⟨swapFinTwo x, hM.down hw ?_ ?_, swapFinTwo_swapFinTwo x⟩
    · intro i; fin_cases i <;> simp [hx0]
    · intro i; fin_cases i <;> [simpa using hxy 1; simpa using hxy 0]

/-- `swapFinTwo` preserves the Lebesgue measure of arbitrary subsets `M : Set (Fin 2 → ℝ)`. -/
theorem volume_image_swapFinTwo_eq (M : Set (Fin 2 → ℝ)) :
    volume (swapFinTwo '' M) = volume M := by
  let e : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    (Homeomorph.mk ⟨swapFinTwo, swapFinTwo, swapFinTwo_involutive, swapFinTwo_involutive⟩
      continuous_swapFinTwo continuous_swapFinTwo).toMeasurableEquiv
  rw [image_swapFinTwo_eq_preimage]
  exact measurePreserving_swapFinTwo.measure_preimage_emb e.measurableEmbedding M

/-- `swapFinTwo` preserves the real-valued Lebesgue measure `volume.real`. -/
theorem volume_real_image_swapFinTwo_eq (M : Set (Fin 2 → ℝ)) :
    volume.real (swapFinTwo '' M) = volume.real M := by
  simp [Measure.real, volume_image_swapFinTwo_eq]

/-- `swapFinTwo` preserves closedness of sets in `Fin 2 → ℝ`. -/
theorem isClosed_image_swapFinTwo {M : Set (Fin 2 → ℝ)} (hM : IsClosed M) :
    IsClosed (swapFinTwo '' M) := by
  rw [image_swapFinTwo_eq_preimage]
  exact hM.preimage continuous_swapFinTwo

/-- `swapFinTwo` preserves compactness of sets in `Fin 2 → ℝ`. -/
theorem isCompact_image_swapFinTwo {M : Set (Fin 2 → ℝ)} (hM : IsCompact M) :
    IsCompact (swapFinTwo '' M) :=
  hM.image continuous_swapFinTwo

/-- `swapFinTwo` swaps the box bounds of `orthantBox ![X, Y]`. -/
theorem image_swapFinTwo_subset_orthantBox {M : Set (Fin 2 → ℝ)} {X Y : ℝ}
    (hM : M ⊆ orthantBox ![X, Y]) :
    swapFinTwo '' M ⊆ orthantBox ![Y, X] := by
  rintro _ ⟨p, hp, rfl⟩
  rw [mem_orthantBox]
  intro i
  have hpi := mem_orthantBox.mp (hM hp)
  fin_cases i <;> [simpa using hpi 1; simpa using hpi 0]

/-- `swapFinTwo` commutes with coordinatewise application of any function `f : ℝ → ℝ`. -/
theorem swapFinTwo_comp_map (f : ℝ → ℝ) (p : Fin 2 → ℝ) :
    swapFinTwo (fun i ↦ f (p i)) = fun i ↦ f (swapFinTwo p i) := by
  ext i
  fin_cases i <;> simp

/-- Coordinatewise `f` commutes with `swapFinTwo` on sets. -/
theorem image_swapFinTwo_image_map (f : ℝ → ℝ) (M : Set (Fin 2 → ℝ)) :
    (fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' (swapFinTwo '' M) =
      swapFinTwo '' ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) := by
  ext q
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨fun i ↦ f (p i), ⟨p, hp, rfl⟩, swapFinTwo_comp_map f p⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨swapFinTwo p, ⟨p, hp, rfl⟩, (swapFinTwo_comp_map f p).symm⟩

/-- `swapFinTwo` preserves the Lebesgue measure of the coordinatewise `f`-image of `M`. -/
theorem volume_image_map_swapFinTwo_eq (f : ℝ → ℝ) (M : Set (Fin 2 → ℝ)) :
    volume ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' (swapFinTwo '' M)) =
      volume ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) := by
  rw [image_swapFinTwo_image_map, volume_image_swapFinTwo_eq]

/-- `swapFinTwo` preserves `volume.real` of the coordinatewise `f`-image of `M`. -/
theorem volume_real_image_map_swapFinTwo_eq (f : ℝ → ℝ) (M : Set (Fin 2 → ℝ)) :
    volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' (swapFinTwo '' M)) =
      volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) := by
  simp [Measure.real, volume_image_map_swapFinTwo_eq]

/-- Truncated height profile `g_t` at horizontal cutoff `t`: on `[0, t]`, adds the average excess
mass `(1 / t) * ∫_{u > t} heightProfile M u du` vertically; vanishes for `x > t`. -/
noncomputable def truncProfile (M : Set (Fin 2 → ℝ)) (t x : ℝ) : ℝ :=
  if x ≤ t then heightProfile M x + (1 / t) * ∫ u in Set.Ioi t, heightProfile M u else 0

/-- Definitional expansion of `truncProfile`. -/
theorem truncProfile_def (M : Set (Fin 2 → ℝ)) (t x : ℝ) :
    truncProfile M t x =
      if x ≤ t then heightProfile M x + (1 / t) * ∫ u in Set.Ioi t, heightProfile M u else 0 := by
  rfl

/-- Evaluation of `truncProfile M t x` when `x ≤ t`. -/
lemma truncProfile_of_le {M : Set (Fin 2 → ℝ)} {t x : ℝ} (hx : x ≤ t) :
    truncProfile M t x = heightProfile M x + (1 / t) * ∫ u in Set.Ioi t, heightProfile M u := by
  rw [truncProfile_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `truncProfile M t x` when `t < x`. -/
lemma truncProfile_of_gt {M : Set (Fin 2 → ℝ)} {t x : ℝ} (hx : t < x) :
    truncProfile M t x = 0 := by
  rw [truncProfile_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge]

/-- `truncProfile M t` is everywhere nonnegative when `volume M ≠ ⊤`, `IsOrthantMonotone M`,
and `0 ≤ t`. -/
theorem truncProfile_nonneg {M : Set (Fin 2 → ℝ)} (hM_vol : volume M ≠ ⊤)
    (hM_mono : IsOrthantMonotone M) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ truncProfile M t x := by
  rw [truncProfile_def]
  split_ifs
  · exact add_nonneg (heightProfile_nonneg hM_vol hM_mono x)
      (mul_nonneg (one_div_nonneg.mpr ht)
        (integral_nonneg fun u ↦ heightProfile_nonneg hM_vol hM_mono u))
  · exact le_rfl

/-- `truncProfile M t` is antitone on `(0, ∞)` when `volume M ≠ ⊤`, `IsOrthantMonotone M`,
and `0 ≤ t`. -/
theorem truncProfile_antitoneOn {M : Set (Fin 2 → ℝ)} (hM_vol : volume M ≠ ⊤)
    (hM_mono : IsOrthantMonotone M) {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (truncProfile M t) (Set.Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  by_cases h2 : x₂ ≤ t
  · have h1 : x₁ ≤ t := hx₁₂.trans h2
    rw [truncProfile_of_le h1, truncProfile_of_le h2]
    exact add_le_add (heightProfile_antitoneOn hM_vol hM_mono hx₁ hx₂ hx₁₂) le_rfl
  · rw [truncProfile_of_gt (lt_of_not_ge h2)]
    exact truncProfile_nonneg hM_vol hM_mono ht x₁

private lemma heightProfile_antitoneOn_Ici {M : Set (Fin 2 → ℝ)} {X Y : ℝ}
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) :
    AntitoneOn (heightProfile M) (Set.Ici 0) := by
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  rcases eq_or_lt_of_le hx₁ with rfl | hx₁_pos
  · by_cases h2 : ∃ y ≥ 0, ![x₂, y] ∈ M
    · have h1 : ∃ y ≥ 0, ![(0 : ℝ), y] ∈ M :=
        let ⟨y, hy0, hy⟩ := h2
        ⟨y, hy0, hM_mono.down hy (Fin.forall_fin_two.mpr ⟨le_rfl, hy0⟩)
          (Fin.forall_fin_two.mpr ⟨hx₂, le_rfl⟩)⟩
      rw [heightProfile_of_mem ⟨le_rfl, h1⟩, heightProfile_of_mem ⟨hx₂, h2⟩]
      have hbdd0 : BddAbove {y : ℝ | 0 ≤ y ∧ ![(0 : ℝ), y] ∈ M} :=
        ⟨Y, fun y hy ↦ (mem_orthantBox.mp (hM_sub hy.2) 1).2⟩
      refine csSup_le_csSup hbdd0 h2 fun y hy ↦ ?_
      exact ⟨hy.1, hM_mono.down hy.2 (Fin.forall_fin_two.mpr ⟨le_rfl, hy.1⟩)
        (Fin.forall_fin_two.mpr ⟨hx₂, le_rfl⟩)⟩
    · rw [heightProfile_of_not fun h ↦ h2 h.2]
      exact heightProfile_nonneg hM_vol hM_mono 0
  · exact heightProfile_antitoneOn hM_vol hM_mono hx₁_pos (hx₁_pos.trans_le hx₁₂) hx₁₂

/-- `truncProfile M t` is antitone on `[0, ∞)` when `M ⊆ orthantBox ![X, Y]`,
`IsOrthantMonotone M`, and `0 ≤ t`. -/
theorem truncProfile_antitoneOn_Ici {M : Set (Fin 2 → ℝ)} {X Y : ℝ}
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (truncProfile M t) (Set.Ici 0) := by
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  intro x₁ hx₁ x₂ hx₂ hx₁₂
  by_cases h2 : x₂ ≤ t
  · have h1 : x₁ ≤ t := hx₁₂.trans h2
    rw [truncProfile_of_le h1, truncProfile_of_le h2]
    exact add_le_add (heightProfile_antitoneOn_Ici hM_mono hM_sub hx₁ hx₂ hx₁₂) le_rfl
  · rw [truncProfile_of_gt (lt_of_not_ge h2)]
    exact truncProfile_nonneg hM_vol hM_mono ht x₁

/-- Truncated monotone set `M_t = {(x, y) ∈ [0, ∞)^2 | x ≤ t ∧ y ≤ truncProfile M t x}`. -/
def truncSet (M : Set (Fin 2 → ℝ)) (t : ℝ) : Set (Fin 2 → ℝ) :=
  {p : Fin 2 → ℝ | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 ≤ t ∧ p 1 ≤ truncProfile M t (p 0)}

/-- Definitional expansion of `truncSet`. -/
theorem truncSet_def (M : Set (Fin 2 → ℝ)) (t : ℝ) :
    truncSet M t =
      {p : Fin 2 → ℝ | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 ≤ t ∧ p 1 ≤ truncProfile M t (p 0)} := by
  rfl

/-- Membership characterization for `truncSet M t`. -/
@[simp, grind =]
theorem mem_truncSet {M : Set (Fin 2 → ℝ)} {t : ℝ} {p : Fin 2 → ℝ} :
    p ∈ truncSet M t ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 ≤ t ∧ p 1 ≤ truncProfile M t (p 0) :=
  Iff.rfl

private lemma mem_iff_le_heightProfile_of_nonneg_of_pos {M : Set (Fin 2 → ℝ)} {X Y : ℝ}
    (hM_closed : IsClosed M) (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y])
    {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) :
    ![x, z] ∈ M ↔ z ≤ heightProfile M x := by
  have hbdd : BddAbove {w : ℝ | 0 ≤ w ∧ ![x, w] ∈ M} :=
    ⟨Y, fun w hw ↦ (mem_orthantBox.mp (hM_sub hw.2) 1).2⟩
  constructor
  · intro hxz
    rw [heightProfile_of_mem ⟨hx, z, hz.le, hxz⟩]
    exact le_csSup hbdd ⟨hz.le, hxz⟩
  · intro hzle
    by_cases hcond : 0 ≤ x ∧ ∃ w ≥ 0, ![x, w] ∈ M
    · rw [heightProfile_of_mem hcond] at hzle
      have hclosed_slice : IsClosed {w : ℝ | 0 ≤ w ∧ ![x, w] ∈ M} := by
        change IsClosed (Set.Ici (0 : ℝ) ∩ {w : ℝ | ![x, w] ∈ M})
        have hcont : Continuous fun w : ℝ ↦ ![x, w] :=
          continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id]
        exact isClosed_Ici.inter (hM_closed.preimage hcont)
      have hsup_mem := hclosed_slice.csSup_mem hcond.2 hbdd
      exact hM_mono.down hsup_mem.2 (Fin.forall_fin_two.mpr ⟨hx, hz.le⟩)
        (Fin.forall_fin_two.mpr ⟨le_rfl, hzle⟩)
    · rw [heightProfile_of_not hcond] at hzle
      exact False.elim (hz.not_ge hzle)

/-- `truncSet M t` is closed when `M ⊆ orthantBox ![X, Y]` is closed and orthant-monotone. -/
theorem isClosed_truncSet {M : Set (Fin 2 → ℝ)} {X Y : ℝ} (hM_closed : IsClosed M)
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) (t : ℝ) :
    IsClosed (truncSet M t) := by
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  let c : ℝ := (1 / t) * ∫ u in Set.Ioi t, heightProfile M u
  have htrunc_eq : truncSet M t =
      {p : Fin 2 → ℝ | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 ≤ t ∧ (p 1 ≤ c ∨ ![p 0, p 1 - c] ∈ M)} := by
    ext p
    simp only [mem_truncSet, mem_ofPred_eq]
    constructor
    · rintro ⟨hp0, hp1, hpt, hpy⟩
      refine ⟨hp0, hp1, hpt, ?_⟩
      rw [truncProfile_of_le hpt] at hpy
      by_cases hle : p 1 ≤ c
      · exact Or.inl hle
      · refine Or.inr ?_
        have hpos : 0 < p 1 - c := sub_pos.mpr (lt_of_not_ge hle)
        exact (mem_iff_le_heightProfile_of_nonneg_of_pos hM_closed hM_mono hM_sub hp0 hpos).mpr
          (by linarith)
    · rintro ⟨hp0, hp1, hpt, hor⟩
      refine ⟨hp0, hp1, hpt, ?_⟩
      rw [truncProfile_of_le hpt]
      rcases hor with hle | hmem
      · exact hle.trans (le_add_of_nonneg_left (heightProfile_nonneg hM_vol hM_mono (p 0)))
      · have hyc_le : p 1 - c ≤ heightProfile M (p 0) := by
          by_cases hpos : 0 < p 1 - c
          · exact (mem_iff_le_heightProfile_of_nonneg_of_pos hM_closed hM_mono hM_sub hp0 hpos).mp
              hmem
          · exact (not_lt.mp hpos).trans (heightProfile_nonneg hM_vol hM_mono (p 0))
        linarith
  rw [htrunc_eq]
  have h1 : IsClosed {p : Fin 2 → ℝ | 0 ≤ p 0} := isClosed_Ici.preimage (continuous_apply 0)
  have h2 : IsClosed {p : Fin 2 → ℝ | 0 ≤ p 1} := isClosed_Ici.preimage (continuous_apply 1)
  have h3 : IsClosed {p : Fin 2 → ℝ | p 0 ≤ t} := isClosed_Iic.preimage (continuous_apply 0)
  have h4 : IsClosed {p : Fin 2 → ℝ | p 1 ≤ c ∨ ![p 0, p 1 - c] ∈ M} := by
    have ha : IsClosed {p : Fin 2 → ℝ | p 1 ≤ c} := isClosed_Iic.preimage (continuous_apply 1)
    have hmap : Continuous fun p : Fin 2 → ℝ ↦ ![p 0, p 1 - c] :=
      continuous_pi fun i ↦ by
        fin_cases i <;> [exact continuous_apply 0; exact (continuous_apply 1).sub continuous_const]
    exact ha.union (hM_closed.preimage hmap)
  exact h1.inter (h2.inter (h3.inter h4))

/-- If `M ⊆ orthantBox ![X, Y]` with `0 ≤ Y` is closed and orthant-monotone, and `0 ≤ t`, then
`truncSet M t ⊆ orthantBox ![t, Y + (1 / t) * volume.real M]`. -/
theorem truncSet_subset_orthantBox {M : Set (Fin 2 → ℝ)} {X Y t : ℝ} (hM_closed : IsClosed M)
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) (hY : 0 ≤ Y)
    (ht : 0 ≤ t) :
    truncSet M t ⊆ orthantBox ![t, Y + (1 / t) * volume.real M] := by
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  have hint_Ioi : IntegrableOn (heightProfile M) (Set.Ioi 0) volume :=
    integrableOn_heightProfile_Ioi hM_closed hM_vol hM_mono
  have hint_le : ∫ u in Set.Ioi t, heightProfile M u ≤ volume.real M := by
    rw [volume_real_two_eq_integral_heightProfile hM_closed hM_vol hM_mono]
    refine setIntegral_mono_set hint_Ioi ?_ (Set.Ioi_subset_Ioi ht).eventuallySubset
    exact Filter.Eventually.of_forall fun u ↦ heightProfile_nonneg hM_vol hM_mono u
  intro p hp
  rw [mem_truncSet] at hp
  rw [mem_orthantBox]
  intro i
  fin_cases i
  · exact ⟨hp.1, hp.2.2.1⟩
  · refine ⟨hp.2.1, ?_⟩
    have hpy := hp.2.2.2
    rw [truncProfile_of_le hp.2.2.1] at hpy
    have hg_le : heightProfile M (p 0) ≤ Y := heightProfile_le_of_subset_orthantBox hM_sub hY (p 0)
    have hmul : (1 / t) * ∫ u in Set.Ioi t, heightProfile M u ≤ (1 / t) * volume.real M :=
      mul_le_mul_of_nonneg_left hint_le (one_div_nonneg.mpr ht)
    change p 1 ≤ Y + (1 / t) * volume.real M
    linarith

/-- Under the bounding, closedness, and orthant-monotonicity hypotheses, `truncSet M t` is
compact. -/
theorem isCompact_truncSet {M : Set (Fin 2 → ℝ)} {X Y t : ℝ} (hM_closed : IsClosed M)
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) (hY : 0 ≤ Y)
    (ht : 0 ≤ t) :
    IsCompact (truncSet M t) :=
  (isCompact_orthantBox _).of_isClosed_subset
    (isClosed_truncSet hM_closed hM_mono hM_sub t)
    (truncSet_subset_orthantBox hM_closed hM_mono hM_sub hY ht)

/-- For `volume M ≠ ⊤`, `IsOrthantMonotone M`, and `0 ≤ t`, `truncSet M t` contains the origin and
is therefore nonempty. -/
theorem truncSet_nonempty {M : Set (Fin 2 → ℝ)} (hM_vol : volume M ≠ ⊤)
    (hM_mono : IsOrthantMonotone M) {t : ℝ} (ht : 0 ≤ t) :
    (truncSet M t).Nonempty :=
  ⟨0, mem_truncSet.mpr ⟨le_rfl, le_rfl, ht, truncProfile_nonneg hM_vol hM_mono ht 0⟩⟩

/-- `truncSet M t` is orthant-monotone when `M ⊆ orthantBox ![X, Y]` is orthant-monotone and
`0 ≤ t`. -/
theorem isOrthantMonotone_truncSet {M : Set (Fin 2 → ℝ)} {X Y t : ℝ}
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) (ht : 0 ≤ t) :
    IsOrthantMonotone (truncSet M t) := by
  refine isOrthantMonotone_iff.mpr ⟨fun p hp i ↦ ?_, ?_⟩
  · rw [mem_truncSet] at hp
    fin_cases i <;> [exact hp.1; exact hp.2.1]
  · intro p q hq hp0 hpq
    rw [mem_truncSet] at hq ⊢
    refine ⟨hp0 0, hp0 1, (hpq 0).trans hq.2.2.1, ?_⟩
    have hanti := truncProfile_antitoneOn_Ici hM_mono hM_sub ht (hp0 0) hq.1 (hpq 0)
    exact (hpq 1).trans (hq.2.2.2.trans hanti)

/-- The height profile of `truncSet M t` agrees with `truncProfile M t` on `[0, ∞)`. -/
lemma heightProfile_truncSet_eq_of_nonneg {M : Set (Fin 2 → ℝ)} (hM_vol : volume M ≠ ⊤)
    (hM_mono : IsOrthantMonotone M) {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : 0 ≤ x) :
    heightProfile (truncSet M t) x = truncProfile M t x := by
  by_cases hxt : x ≤ t
  · have hy_nn : 0 ≤ truncProfile M t x := truncProfile_nonneg hM_vol hM_mono ht x
    have hy_mem : ![x, truncProfile M t x] ∈ truncSet M t :=
      mem_truncSet.mpr ⟨hx, hy_nn, hxt, le_rfl⟩
    rw [heightProfile_of_mem ⟨hx, truncProfile M t x, hy_nn, hy_mem⟩]
    exact le_antisymm
      (csSup_le ⟨truncProfile M t x, hy_nn, hy_mem⟩ fun y hy ↦ (mem_truncSet.mp hy.2).2.2.2)
      (le_csSup ⟨truncProfile M t x, fun y hy ↦ (mem_truncSet.mp hy.2).2.2.2⟩ ⟨hy_nn, hy_mem⟩)
  · have hnot : ¬ (0 ≤ x ∧ ∃ y ≥ 0, ![x, y] ∈ truncSet M t) := fun ⟨_, y, _, hy⟩ ↦
      hxt (mem_truncSet.mp hy).2.2.1
    rw [heightProfile_of_not hnot, truncProfile_of_gt (lt_of_not_ge hxt)]

/-- The height profile of `truncSet M t` agrees with `truncProfile M t` on `(0, ∞)`. -/
theorem heightProfile_truncSet_eq {M : Set (Fin 2 → ℝ)} (hM_vol : volume M ≠ ⊤)
    (hM_mono : IsOrthantMonotone M) {t : ℝ} (ht : 0 ≤ t) {x : ℝ} (hx : 0 < x) :
    heightProfile (truncSet M t) x = truncProfile M t x :=
  heightProfile_truncSet_eq_of_nonneg hM_vol hM_mono ht hx.le

/-- The truncation `truncSet M t` preserves area: `volume.real (truncSet M t) = volume.real M`. -/
theorem volume_real_truncSet_eq {M : Set (Fin 2 → ℝ)} {X Y t : ℝ} (hM_closed : IsClosed M)
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) (hY : 0 ≤ Y)
    (ht : 0 < t) :
    volume.real (truncSet M t) = volume.real M := by
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  have hT_closed : IsClosed (truncSet M t) := isClosed_truncSet hM_closed hM_mono hM_sub t
  have hT_vol : volume (truncSet M t) ≠ ⊤ :=
    (isCompact_truncSet hM_closed hM_mono hM_sub hY ht.le).measure_lt_top.ne
  have hT_mono : IsOrthantMonotone (truncSet M t) :=
    isOrthantMonotone_truncSet hM_mono hM_sub ht.le
  rw [volume_real_two_eq_integral_heightProfile hT_closed hT_vol hT_mono]
  have hcongr_ioi : ∫ x in Set.Ioi (0 : ℝ), heightProfile (truncSet M t) x =
      ∫ x in Set.Ioi (0 : ℝ), truncProfile M t x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
      heightProfile_truncSet_eq hM_vol hM_mono ht.le hx
  rw [hcongr_ioi]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 t ∪ Set.Ioi t := (Set.Ioc_union_Ioi_eq_Ioi ht.le).symm
  have hint_M : IntegrableOn (heightProfile M) (Set.Ioi 0) volume :=
    integrableOn_heightProfile_Ioi hM_closed hM_vol hM_mono
  have hint_Ioc_M : IntegrableOn (heightProfile M) (Set.Ioc 0 t) volume :=
    hint_M.mono_set Set.Ioc_subset_Ioi_self
  let c : ℝ := (1 / t) * ∫ u in Set.Ioi t, heightProfile M u
  have hint_Ioc_c : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioc 0 t) volume :=
    integrableOn_const (by simp)
  have hint_Ioc : IntegrableOn (truncProfile M t) (Set.Ioc 0 t) volume :=
    (hint_Ioc_M.add hint_Ioc_c).congr_fun (fun x hx ↦ (truncProfile_of_le hx.2).symm)
      measurableSet_Ioc
  have hint_Ioi_t : IntegrableOn (truncProfile M t) (Set.Ioi t) volume :=
    (integrableOn_zero (μ := volume) (s := Set.Ioi t)).congr_fun
      (fun x hx ↦ (truncProfile_of_gt hx).symm) measurableSet_Ioi
  rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_Ioi_t]
  have hzero : ∫ x in Set.Ioi t, truncProfile M t x = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ truncProfile_of_gt hx]
    simp
  have hIoc_eq : ∫ x in Set.Ioc 0 t, truncProfile M t x =
      (∫ x in Set.Ioc 0 t, heightProfile M x) + ∫ u in Set.Ioi t, heightProfile M u := by
    rw [setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ truncProfile_of_le hx.2,
      integral_add hint_Ioc_M hint_Ioc_c, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le ht.le, sub_zero]
    have hmul : t * ((1 / t) * ∫ u in Set.Ioi t, heightProfile M u) =
        ∫ u in Set.Ioi t, heightProfile M u := by
      field_simp [ht.ne']
    rw [hmul]
  rw [hzero, add_zero, hIoc_eq]
  have hint_Ioi_M : IntegrableOn (heightProfile M) (Set.Ioi t) volume :=
    hint_M.mono_set (Set.Ioi_subset_Ioi ht.le)
  rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc_M hint_Ioi_M,
    ← hunion, ← volume_real_two_eq_integral_heightProfile hM_closed hM_vol hM_mono]

end SwapAndTruncation

end Papers.arxiv_1009_2375
