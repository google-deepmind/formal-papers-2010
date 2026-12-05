module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Constantin Lalescu (C.C. Lalescu),
   "Patterns in the sine map bifurcation diagram", arXiv:1011.6552v1 (2010-11-30),
   https://arxiv.org/abs/1011.6552. Original paper copyright (c) 2010 Cristian Constantin
   Lalescu, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see Sections 5-6 at https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Dynamics.Attractor.Continuity
public import Mathlib.Dynamics.OmegaLimit
public import Papers.arxiv_1011_6552.Defs

/-!
# Invariant Limit Set, Fiberwise Hausdorff Convergence, and Symmetries

This module develops the topological, invariance, maximality, Hausdorff-convergence, and symmetry
theory of the generalized skew-fiber invariant set `fiberInvariantLimit f` and the sine map
bifurcation diagram `sineBifurcationSet` from C. C. Lalescu, *Patterns in the sine map bifurcation
diagram* (`arXiv:1011.6552v1`, Sections 2, 3, and 5):

1. **Cone trapping, closedness, invariance, and maximality (Sections 2 & 5)**: introducing the
   trapping cone `fiberCone = {(x, y) | |y| ≤ |x|}`, sandwiching
   `fiberIterateSet f (n + 1) ⊆ (skewFiberMap f)^[n] '' fiberCone ⊆ fiberIterateSet f n` when
   `f : ℝ → [-1, 1]`, proving closedness of `(skewFiberMap f)^[n] '' fiberCone` and
   `fiberInvariantLimit f` under continuity of `f` (and closedness of `fiberIterateSet f n` when
   `Set.range f` is also closed), proving exact surjectivity
   `skewFiberMap f '' fiberInvariantLimit f = fiberInvariantLimit f`, maximality among forward- or
   two-sided invariant sets, and containment of all `ω`-limit sets in `fiberInvariantLimit f`.
2. **Fiberwise Hausdorff convergence**: packaging the `n`-step vertical trapping slices
   `fiberTrappingSlice` as an antitone sequence in `TopologicalSpace.NonemptyCompacts ℝ` and
   proving Hausdorff convergence to the fiber `{y | (x, y) ∈ fiberInvariantLimit f}` via
   `Dynamics.tendsto_antitone_nonemptyCompacts_iInter`.
3. **Sine specializations, axis symmetries, and asymptotic pattern limits (Sections 2–4)**:
   specializing closedness, exact invariance, and maximality to `psi` and `sineBifurcationSet`,
   establishing reflection symmetries across both coordinate axes for `fiberIterateSet`,
   `fiberInvariantLimit`, `sineBifurcationSet`, `fiberPatternCurves`, and `patternCurves`, and
   proving that the `ω`-limit sets of `fiberPatternCurves f 0` and `patternCurves 0` lie inside
   `fiberInvariantLimit f` and `sineBifurcationSet`.

## Main declarations

- `Papers.«arxiv-1011.6552».fiberCone`, `Papers.«arxiv-1011.6552».fiberCone_def`,
  `Papers.«arxiv-1011.6552».mem_fiberCone_iff`, `Papers.«arxiv-1011.6552».isClosed_fiberCone`.
- `Papers.«arxiv-1011.6552».fiberIterateSet_one_subset_fiberCone`,
  `Papers.«arxiv-1011.6552».fiberIterateSet_subset_fiberCone`,
  `Papers.«arxiv-1011.6552».mapsTo_skewFiberMap_fiberCone`,
  `Papers.«arxiv-1011.6552».fiberIterateSet_succ_subset_iterate_image_fiberCone`,
  `Papers.«arxiv-1011.6552».iterate_image_fiberCone_subset_fiberIterateSet`,
  `Papers.«arxiv-1011.6552».fiberInvariantLimit_eq_iInter_cone`.
- `Papers.«arxiv-1011.6552».isClosed_iterate_image_fiberCone`,
  `Papers.«arxiv-1011.6552».isClosed_fiberInvariantLimit`,
  `Papers.«arxiv-1011.6552».isClosed_fiberIterateSet`,
  `Papers.«arxiv-1011.6552».mapsTo_skewFiberMap_fiberInvariantLimit`,
  `Papers.«arxiv-1011.6552».image_skewFiberMap_fiberInvariantLimit`,
  `Papers.«arxiv-1011.6552».subset_fiberInvariantLimit_of_subset_image`,
  `Papers.«arxiv-1011.6552».subset_fiberInvariantLimit_of_image_eq`,
  `Papers.«arxiv-1011.6552».omegaLimit_subset_fiberInvariantLimit`.
- `Papers.«arxiv-1011.6552».fiberStep_mem_Icc`,
  `Papers.«arxiv-1011.6552».fiberTrappingSlice`,
  `Papers.«arxiv-1011.6552».fiberTrappingSlice_def`,
  `Papers.«arxiv-1011.6552».coe_fiberTrappingSlice`,
  `Papers.«arxiv-1011.6552».antitone_fiberTrappingSlice`,
  `Papers.«arxiv-1011.6552».coe_iInter_fiberTrappingSlice`,
  `Papers.«arxiv-1011.6552».tendsto_fiberTrappingSlice`,
  `Papers.«arxiv-1011.6552».tendsto_hausdorffDist_fiberTrappingSlice`.
- `Papers.«arxiv-1011.6552».isClosed_iterate_psi`,
  `Papers.«arxiv-1011.6552».isClosed_sineBifurcationSet`,
  `Papers.«arxiv-1011.6552».image_psi_sineBifurcationSet`,
  `Papers.«arxiv-1011.6552».subset_sineBifurcationSet_of_subset_image`,
  `Papers.«arxiv-1011.6552».subset_sineBifurcationSet_of_image_eq`.
- `Papers.«arxiv-1011.6552».mem_fiberIterateSet_reflY_iff_of_odd`,
  `Papers.«arxiv-1011.6552».mem_fiberIterateSet_reflX_iff_of_odd`,
  `Papers.«arxiv-1011.6552».mem_fiberInvariantLimit_reflY_iff_of_odd`,
  `Papers.«arxiv-1011.6552».mem_fiberInvariantLimit_reflX_iff_of_odd`,
  `Papers.«arxiv-1011.6552».mem_sineBifurcationSet_neg_fst_iff`,
  `Papers.«arxiv-1011.6552».mem_sineBifurcationSet_neg_snd_iff`,
  `Papers.«arxiv-1011.6552».mem_fiberPatternCurves_reflY_iff_of_odd`,
  `Papers.«arxiv-1011.6552».mem_fiberPatternCurves_reflX_iff_of_odd`,
  `Papers.«arxiv-1011.6552».mem_patternCurves_neg_fst_iff`,
  `Papers.«arxiv-1011.6552».mem_patternCurves_neg_snd_iff`.
- `Papers.«arxiv-1011.6552».omegaLimit_fiberPatternCurves_eq_iInter`,
  `Papers.«arxiv-1011.6552».omegaLimit_fiberPatternCurves_subset`,
  `Papers.«arxiv-1011.6552».omegaLimit_patternCurves_subset_sineBifurcationSet`.

## Source correspondence

- `sinemap.tex` (`arXiv:1011.6552v1`):
  - Section 2 (Sine map, Eqs. (2)–(4)): `isClosed_iterate_psi`,
    `isClosed_sineBifurcationSet`, `image_psi_sineBifurcationSet`,
    `subset_sineBifurcationSet_of_subset_image`, `subset_sineBifurcationSet_of_image_eq`,
    `mem_sineBifurcationSet_neg_fst_iff`, `mem_sineBifurcationSet_neg_snd_iff`.
  - Section 3 (Patterns, Eqs. (5)–(6)): `mem_patternCurves_neg_fst_iff`,
    `mem_patternCurves_neg_snd_iff`.
  - Section 4 (Exact results, `C^(∞) ⊆ ℬ`):
    `omegaLimit_patternCurves_subset_sineBifurcationSet`.
  - Section 5 (Generalization, Eqs. (13)–(15)): `fiberCone`,
    `fiberInvariantLimit_eq_iInter_cone`, `isClosed_iterate_image_fiberCone`,
    `isClosed_fiberInvariantLimit`, `isClosed_fiberIterateSet`,
    `image_skewFiberMap_fiberInvariantLimit`, `subset_fiberInvariantLimit_of_subset_image`,
    `subset_fiberInvariantLimit_of_image_eq`, `omegaLimit_subset_fiberInvariantLimit`,
    `fiberTrappingSlice`, `tendsto_fiberTrappingSlice`, `omegaLimit_fiberPatternCurves_subset`.
-/

public section

open Filter Topology

namespace Papers.arxiv_1011_6552

section ConeAndClosedness

/-- The trapping cone `{(x, y) ∈ ℝ² | |y| ≤ |x|}` containing `fiberIterateSet f 1` whenever
`f : ℝ → [-1, 1]`. -/
@[expose] def fiberCone : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | |p.2| ≤ |p.1|}

/-- Definitional characterization of `Papers.«arxiv-1011.6552».fiberCone`. -/
theorem fiberCone_def :
    fiberCone = {p : ℝ × ℝ | |p.2| ≤ |p.1|} := rfl

/-- Membership characterization for `Papers.«arxiv-1011.6552».fiberCone`. -/
@[simp, grind =]
theorem mem_fiberCone_iff (p : ℝ × ℝ) :
    p ∈ fiberCone ↔ |p.2| ≤ |p.1| := Iff.rfl

/-- `fiberCone` is a closed subset of `ℝ × ℝ`. -/
theorem isClosed_fiberCone : IsClosed fiberCone := by
  rw [fiberCone_def]
  exact isClosed_le continuous_snd.abs continuous_fst.abs

/-- When `f` maps into `[-1, 1]`, every step `x * f z` lies in the symmetric interval
`[-|x|, |x|]`. -/
theorem fiberStep_mem_Icc {f : ℝ → ℝ}
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) (x z : ℝ) :
    x * f z ∈ Set.Icc (-|x|) |x| := by
  rw [Set.mem_Icc, ← abs_le, abs_mul]
  have hfz : |f z| ≤ 1 := abs_le.mpr (hf_bound z)
  calc
    |x| * |f z| ≤ |x| * 1 := mul_le_mul_of_nonneg_left hfz (abs_nonneg x)
    _ = |x| := mul_one |x|

private lemma skewFiberMap_mem_fiberCone {f : ℝ → ℝ}
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) (p : ℝ × ℝ) :
    skewFiberMap f p ∈ fiberCone := by
  rw [mem_fiberCone_iff, fst_skewFiberMap, snd_skewFiberMap]
  exact abs_le.mpr (fiberStep_mem_Icc hf_bound p.1 p.2)

/-- When `f` maps into `[-1, 1]`, the first iterate image `fiberIterateSet f 1` lies inside
`fiberCone`. -/
theorem fiberIterateSet_one_subset_fiberCone {f : ℝ → ℝ}
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) :
    fiberIterateSet f 1 ⊆ fiberCone := by
  intro p hp
  rw [mem_fiberIterateSet_iff] at hp
  obtain ⟨q, rfl⟩ := hp
  rw [Function.iterate_one]
  exact skewFiberMap_mem_fiberCone hf_bound q

/-- When `f` maps into `[-1, 1]`, every positive iterate image `fiberIterateSet f n` (`n ≥ 1`)
lies inside `fiberCone`. -/
theorem fiberIterateSet_subset_fiberCone {f : ℝ → ℝ}
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    fiberIterateSet f n ⊆ fiberCone :=
  (fiberIterateSet_subset_of_le f hn).trans (fiberIterateSet_one_subset_fiberCone hf_bound)

/-- When `f` maps into `[-1, 1]`, `skewFiberMap f` maps `fiberCone` into itself. -/
theorem mapsTo_skewFiberMap_fiberCone {f : ℝ → ℝ}
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) :
    Set.MapsTo (skewFiberMap f) fiberCone fiberCone :=
  fun p _ ↦ skewFiberMap_mem_fiberCone hf_bound p

/-- Sandwiching lower bound: `fiberIterateSet f (n + 1) ⊆ (skewFiberMap f)^[n] '' fiberCone`. -/
theorem fiberIterateSet_succ_subset_iterate_image_fiberCone {f : ℝ → ℝ}
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
    fiberIterateSet f (n + 1) ⊆ (skewFiberMap f)^[n] '' fiberCone := by
  intro p hp
  rw [mem_fiberIterateSet_iff] at hp
  obtain ⟨q, rfl⟩ := hp
  rw [Function.iterate_succ_apply]
  exact ⟨skewFiberMap f q, skewFiberMap_mem_fiberCone hf_bound q, rfl⟩

/-- Sandwiching upper bound: `(skewFiberMap f)^[n] '' fiberCone ⊆ fiberIterateSet f n`. -/
theorem iterate_image_fiberCone_subset_fiberIterateSet (f : ℝ → ℝ) (n : ℕ) :
    (skewFiberMap f)^[n] '' fiberCone ⊆ fiberIterateSet f n := by
  rw [fiberIterateSet_def]
  exact Set.image_mono (Set.subset_univ fiberCone)

/-- When `f` maps into `[-1, 1]`, `fiberInvariantLimit f` equals the intersection of the
`skewFiberMap f`-iterates of `fiberCone`. -/
theorem fiberInvariantLimit_eq_iInter_cone {f : ℝ → ℝ}
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) :
    fiberInvariantLimit f = ⋂ n : ℕ, (skewFiberMap f)^[n] '' fiberCone := by
  rw [fiberInvariantLimit_def]
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.subset_iInter fun n ↦ ?_
    exact (Set.iInter_subset _ (n + 1)).trans
      (fiberIterateSet_succ_subset_iterate_image_fiberCone hf_bound n)
  · refine Set.subset_iInter fun n ↦ ?_
    exact (Set.iInter_subset _ n).trans (iterate_image_fiberCone_subset_fiberIterateSet f n)

private lemma isClosed_iterate_image_of_isClosed_subset_fiberCone {f : ℝ → ℝ}
    (hf_cont : Continuous f) {S : Set (ℝ × ℝ)} (hS_closed : IsClosed S) (hS_cone : S ⊆ fiberCone)
    (n : ℕ) : IsClosed ((skewFiberMap f)^[n] '' S) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u q hu_mem hu_lim
  choose p hp_S hp_eq using hu_mem
  have hp1_lim : Tendsto (fun k ↦ (p k).1) atTop (𝓝 q.1) := by
    have hcomp : Tendsto (fun k ↦ (u k).1) atTop (𝓝 q.1) :=
      (continuous_fst.tendsto q).comp hu_lim
    refine hcomp.congr fun k ↦ ?_
    rw [← hp_eq k, fst_iterate_skewFiberMap]
  have hfreq : ∃ᶠ k in atTop, (p k).2 ∈ Set.Icc (-(|q.1| + 1)) (|q.1| + 1) := by
    have hev : ∀ᶠ k in atTop, dist (p k).1 q.1 < 1 :=
      (Metric.tendsto_nhds.mp hp1_lim) 1 zero_lt_one
    refine hev.frequently.mono fun k hk ↦ ?_
    have hk_abs : |(p k).1 - q.1| < 1 := by
      simpa [Real.dist_eq] using hk
    have hk1 : |(p k).1| ≤ |q.1| + 1 := by
      have htri : |(p k).1| - |q.1| ≤ |(p k).1 - q.1| := abs_sub_abs_le_abs_sub (p k).1 q.1
      linarith
    have hk2 : |(p k).2| ≤ |(p k).1| := (mem_fiberCone_iff (p k)).mp (hS_cone (hp_S k))
    exact Set.mem_Icc.mpr (abs_le.mp (hk2.trans hk1))
  obtain ⟨z, _, φ, hφ_mono, hz_lim⟩ := isCompact_Icc.tendsto_subseq' hfreq
  have hp_sub_lim : Tendsto (fun j ↦ p (φ j)) atTop (𝓝 (q.1, z)) := by
    have h1 : Tendsto (fun j ↦ (p (φ j)).1) atTop (𝓝 q.1) :=
      hp1_lim.comp hφ_mono.tendsto_atTop
    have h2 : Tendsto (fun j ↦ (p (φ j)).2) atTop (𝓝 z) := hz_lim
    exact h1.prodMk_nhds h2
  have hqz_mem : (q.1, z) ∈ S :=
    hS_closed.mem_of_tendsto hp_sub_lim (Eventually.of_forall fun j ↦ hp_S (φ j))
  have himg_lim : Tendsto (fun j ↦ (skewFiberMap f)^[n] (p (φ j))) atTop
      (𝓝 ((skewFiberMap f)^[n] (q.1, z))) :=
    (((continuous_skewFiberMap hf_cont).iterate n).tendsto (q.1, z)).comp hp_sub_lim
  have hu_sub_lim : Tendsto (fun j ↦ (skewFiberMap f)^[n] (p (φ j))) atTop (𝓝 q) := by
    refine (hu_lim.comp hφ_mono.tendsto_atTop).congr fun j ↦ ?_
    exact (hp_eq (φ j)).symm
  have hq_eq : (skewFiberMap f)^[n] (q.1, z) = q := tendsto_nhds_unique himg_lim hu_sub_lim
  exact ⟨(q.1, z), hqz_mem, hq_eq⟩

/-- For any continuous `f : ℝ → ℝ` and `n : ℕ`, `(skewFiberMap f)^[n] '' fiberCone` is closed in
`ℝ × ℝ`. -/
theorem isClosed_iterate_image_fiberCone {f : ℝ → ℝ} (hf_cont : Continuous f) (n : ℕ) :
    IsClosed ((skewFiberMap f)^[n] '' fiberCone) :=
  isClosed_iterate_image_of_isClosed_subset_fiberCone hf_cont isClosed_fiberCone Set.Subset.rfl n

/-- If `f : ℝ → ℝ` is continuous and maps into `[-1, 1]`, then `fiberInvariantLimit f` is closed
in `ℝ × ℝ`. -/
theorem isClosed_fiberInvariantLimit {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) :
    IsClosed (fiberInvariantLimit f) := by
  rw [fiberInvariantLimit_eq_iInter_cone hf_bound]
  exact isClosed_iInter (isClosed_iterate_image_fiberCone hf_cont)

private lemma isClosed_fiberIterateSet_one {f : ℝ → ℝ}
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) (hrange : IsClosed (Set.range f)) :
    IsClosed (fiberIterateSet f 1) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u q hu_mem hu_lim
  rcases q with ⟨x, y⟩
  have hu_cone : ∀ k, |(u k).2| ≤ |(u k).1| := fun k ↦
    (mem_fiberCone_iff (u k)).mp (fiberIterateSet_one_subset_fiberCone hf_bound (hu_mem k))
  have hu1_lim : Tendsto (fun k ↦ (u k).1) atTop (𝓝 x) :=
    (continuous_fst.tendsto (x, y)).comp hu_lim
  have hu2_lim : Tendsto (fun k ↦ (u k).2) atTop (𝓝 y) :=
    (continuous_snd.tendsto (x, y)).comp hu_lim
  rcases eq_or_ne x 0 with rfl | hx
  · have hy_le : |y| ≤ |(0 : ℝ)| :=
      le_of_tendsto_of_tendsto' hu2_lim.abs hu1_lim.abs hu_cone
    have hy0 : y = 0 := abs_nonpos_iff.mp (by simpa using hy_le)
    rw [hy0, mem_fiberIterateSet_iff]
    exact ⟨(0, 0), by simp [skewFiberMap_apply]⟩
  · have hdiv_lim : Tendsto (fun k ↦ (u k).2 / (u k).1) atTop (𝓝 (y / x)) :=
      hu2_lim.div hu1_lim hx
    have hfreq : ∃ᶠ k in atTop, (u k).2 / (u k).1 ∈ Set.range f := by
      have hev : ∀ᶠ k in atTop, (u k).1 ≠ 0 := hu1_lim.eventually_ne hx
      refine hev.frequently.mono fun k hk1 ↦ ?_
      obtain ⟨r, hr_eq⟩ := (mem_fiberIterateSet_iff f 1 (u k)).mp (hu_mem k)
      rw [Function.iterate_one, skewFiberMap_apply] at hr_eq
      have hr1 : r.1 = (u k).1 := by rw [← hr_eq]
      have hr2 : r.1 * f r.2 = (u k).2 := by rw [← hr_eq]
      have hr1_ne : r.1 ≠ 0 := hr1 ▸ hk1
      refine ⟨r.2, ?_⟩
      rw [← hr2, ← hr1, mul_div_cancel_left₀ _ hr1_ne]
    obtain ⟨z, hz⟩ := hrange.mem_of_frequently_of_tendsto hfreq hdiv_lim
    rw [mem_fiberIterateSet_iff]
    refine ⟨(x, z), ?_⟩
    rw [Function.iterate_one, skewFiberMap_apply, hz, mul_div_cancel₀ y hx]

/-- If `f : ℝ → ℝ` is continuous, maps into `[-1, 1]`, and has closed range `Set.range f`, then
every iterate image `fiberIterateSet f n` is closed in `ℝ × ℝ`. -/
theorem isClosed_fiberIterateSet {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) (hrange : IsClosed (Set.range f)) (n : ℕ) :
    IsClosed (fiberIterateSet f n) := by
  cases n with
  | zero =>
    rw [fiberIterateSet_zero]
    exact isClosed_univ
  | succ m =>
    have heq : fiberIterateSet f (m + 1) = (skewFiberMap f)^[m] '' fiberIterateSet f 1 := by
      rw [fiberIterateSet_def, fiberIterateSet_def, ← Set.image_comp, ← Function.iterate_add]
    rw [heq]
    exact isClosed_iterate_image_of_isClosed_subset_fiberCone hf_cont
      (isClosed_fiberIterateSet_one hf_bound hrange) (fiberIterateSet_one_subset_fiberCone hf_bound)
      m

end ConeAndClosedness

section InvarianceAndMaximality

private lemma mem_iterate_image_fiberCone_pair_iff (f : ℝ → ℝ) (n : ℕ) (x y : ℝ) :
    (x, y) ∈ (skewFiberMap f)^[n] '' fiberCone ↔
      y ∈ (fun z ↦ x * f z)^[n] '' Set.Icc (-|x|) |x| := by
  constructor
  · rintro ⟨⟨a, b⟩, hab, hpeq⟩
    rw [iterate_skewFiberMap] at hpeq
    obtain ⟨rfl, hy⟩ := Prod.ext_iff.mp hpeq
    rw [mem_fiberCone_iff] at hab
    exact ⟨b, abs_le.mp hab, hy⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨(x, b), ?_, iterate_skewFiberMap f n x b⟩
    rw [mem_fiberCone_iff]
    exact abs_le.mpr hb

private lemma mem_fiberInvariantLimit_pair_iff {f : ℝ → ℝ}
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) (x y : ℝ) :
    (x, y) ∈ fiberInvariantLimit f ↔
      y ∈ ⋂ n : ℕ, (fun z ↦ x * f z)^[n] '' Set.Icc (-|x|) |x| := by
  rw [fiberInvariantLimit_eq_iInter_cone hf_bound, Set.mem_iInter, Set.mem_iInter]
  exact forall_congr' fun n ↦ mem_iterate_image_fiberCone_pair_iff f n x y

/-- For any `f : ℝ → ℝ`, `skewFiberMap f` maps `fiberInvariantLimit f` into itself. -/
theorem mapsTo_skewFiberMap_fiberInvariantLimit (f : ℝ → ℝ) :
    Set.MapsTo (skewFiberMap f) (fiberInvariantLimit f) (fiberInvariantLimit f) := by
  intro p hp
  rw [mem_fiberInvariantLimit_iff] at hp ⊢
  intro n
  obtain ⟨q, rfl⟩ := (mem_fiberIterateSet_iff f n p).mp (hp n)
  refine fiberIterateSet_succ_subset f n ?_
  rw [mem_fiberIterateSet_iff]
  exact ⟨q, Function.iterate_succ_apply' (skewFiberMap f) n q⟩

/-- If `f : ℝ → ℝ` is continuous and maps into `[-1, 1]`, then `fiberInvariantLimit f` is
exactly invariant under `skewFiberMap f`: `skewFiberMap f '' fiberInvariantLimit f =
fiberInvariantLimit f`. -/
theorem image_skewFiberMap_fiberInvariantLimit {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) :
    skewFiberMap f '' fiberInvariantLimit f = fiberInvariantLimit f := by
  refine Set.Subset.antisymm (mapsTo_skewFiberMap_fiberInvariantLimit f).image_subset ?_
  rintro ⟨x, y⟩ hxy
  let g : ℝ → ℝ := fun z ↦ x * f z
  let I : Set ℝ := Set.Icc (-|x|) |x|
  have hg_cont : Continuous g := continuous_const.mul hf_cont
  have hg_maps : Set.MapsTo g I I := fun z _ ↦ fiberStep_mem_Icc hf_bound x z
  let K : ℕ → Set ℝ := fun n ↦ (g^[n] '' I) ∩ g ⁻¹' {y}
  have hK_anti : ∀ n : ℕ, K (n + 1) ⊆ K n := by
    intro n
    refine Set.inter_subset_inter_left _ ?_
    rw [Function.iterate_succ, Set.image_comp]
    exact Set.image_mono hg_maps.image_subset
  have hK_ne : ∀ n : ℕ, (K n).Nonempty := by
    intro n
    have hmem : (x, y) ∈ fiberIterateSet f (n + 2) :=
      (mem_fiberInvariantLimit_iff f (x, y)).mp hxy (n + 2)
    obtain ⟨⟨a, b⟩, hab⟩ := (mem_fiberIterateSet_iff f (n + 2) (x, y)).mp hmem
    rw [iterate_skewFiberMap] at hab
    obtain ⟨rfl, hy⟩ := Prod.ext_iff.mp hab
    refine ⟨g^[n] (g b), ⟨g b, fiberStep_mem_Icc hf_bound a b, rfl⟩, ?_⟩
    change g (g^[n] (g b)) = y
    rw [← Function.iterate_succ_apply' g n (g b), ← Function.iterate_succ_apply g (n + 1) b]
    exact hy
  have hK0_compact : IsCompact (K 0) := by
    change IsCompact ((g^[0] '' I) ∩ g ⁻¹' {y})
    rw [Function.iterate_zero, Set.image_id]
    exact isCompact_Icc.inter_right (isClosed_singleton.preimage hg_cont)
  have hK_closed : ∀ n : ℕ, IsClosed (K n) := fun n ↦
    (isCompact_Icc.image (hg_cont.iterate n)).isClosed.inter (isClosed_singleton.preimage hg_cont)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hK_anti hK_ne hK0_compact hK_closed
  rw [Set.mem_iInter] at hz
  have hxz_mem : (x, z) ∈ fiberInvariantLimit f := by
    rw [mem_fiberInvariantLimit_pair_iff hf_bound, Set.mem_iInter]
    exact fun n ↦ (hz n).1
  have hgz : g z = y := (hz 0).2
  refine ⟨(x, z), hxz_mem, ?_⟩
  rw [skewFiberMap_apply]
  exact Prod.ext rfl hgz

/-- Maximality of `fiberInvariantLimit f`: any subset `S ⊆ ℝ × ℝ` satisfying
`S ⊆ skewFiberMap f '' S` is contained in `fiberInvariantLimit f`. -/
theorem subset_fiberInvariantLimit_of_subset_image {f : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : S ⊆ skewFiberMap f '' S) : S ⊆ fiberInvariantLimit f := by
  have hiter : ∀ n : ℕ, S ⊆ (skewFiberMap f)^[n] '' S := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      calc
        S ⊆ (skewFiberMap f)^[k] '' S := ih
        _ ⊆ (skewFiberMap f)^[k] '' (skewFiberMap f '' S) := Set.image_mono hS
        _ = (skewFiberMap f)^[k + 1] '' S := by
          rw [← Set.image_comp, ← Function.iterate_succ]
  rw [fiberInvariantLimit_def]
  refine Set.subset_iInter fun n ↦ (hiter n).trans ?_
  rw [fiberIterateSet_def]
  exact Set.image_mono (Set.subset_univ S)

/-- Any `S ⊆ ℝ × ℝ` invariant in the sense `skewFiberMap f '' S = S` is contained in
`fiberInvariantLimit f`. -/
theorem subset_fiberInvariantLimit_of_image_eq {f : ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hS : skewFiberMap f '' S = S) : S ⊆ fiberInvariantLimit f :=
  subset_fiberInvariantLimit_of_subset_image hS.symm.subset

/-- If `f : ℝ → ℝ` is continuous and maps into `[-1, 1]`, then the `ω`-limit set of any subset
`s ⊆ ℝ × ℝ` under iterates of `skewFiberMap f` is contained in `fiberInvariantLimit f`. -/
theorem omegaLimit_subset_fiberInvariantLimit {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) (s : Set (ℝ × ℝ)) :
    omegaLimit Filter.atTop (fun n p ↦ (skewFiberMap f)^[n] p) s ⊆ fiberInvariantLimit f := by
  rw [fiberInvariantLimit_eq_iInter_cone hf_bound]
  refine Set.subset_iInter fun n ↦ ?_
  refine (omegaLimit_subset_closure_image2 Filter.atTop
    (fun k p ↦ (skewFiberMap f)^[k] p) s (Filter.Ici_mem_atTop (n + 1))).trans ?_
  refine closure_minimal ?_ (isClosed_iterate_image_fiberCone hf_cont n)
  rintro q ⟨k, hk, p, _, rfl⟩
  have hmem : (skewFiberMap f)^[k] p ∈ fiberIterateSet f k :=
    (mem_fiberIterateSet_iff f k _).mpr ⟨p, rfl⟩
  exact fiberIterateSet_succ_subset_iterate_image_fiberCone hf_bound n
    (fiberIterateSet_subset_of_le f hk hmem)

end InvarianceAndMaximality

section FiberwiseHausdorffConvergence

/-- The `n`-th vertical trapping slice `(fun z ↦ x * f z)^[n] '' [-|x|, |x|]` at parameter `x`,
packaged as a `TopologicalSpace.NonemptyCompacts ℝ`. -/
@[expose] noncomputable def fiberTrappingSlice (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) (x : ℝ) (n : ℕ) :
    TopologicalSpace.NonemptyCompacts ℝ :=
  ⟨⟨(fun z ↦ x * f z)^[n] '' Set.Icc (-|x|) |x|,
      isCompact_Icc.image ((continuous_const.mul hf_cont).iterate n)⟩,
    ⟨_, Set.mem_image_of_mem _ (fiberStep_mem_Icc hf_bound x 0)⟩⟩

/-- Definitional equality for `Papers.«arxiv-1011.6552».fiberTrappingSlice`. -/
theorem fiberTrappingSlice_def (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) (x : ℝ) (n : ℕ) :
    fiberTrappingSlice f hf_cont hf_bound x n =
      ⟨⟨(fun z ↦ x * f z)^[n] '' Set.Icc (-|x|) |x|,
          isCompact_Icc.image ((continuous_const.mul hf_cont).iterate n)⟩,
        ⟨_, Set.mem_image_of_mem _ (fiberStep_mem_Icc hf_bound x 0)⟩⟩ :=
  rfl

/-- Underlying-set coercion of `Papers.«arxiv-1011.6552».fiberTrappingSlice`. -/
@[simp, grind =]
theorem coe_fiberTrappingSlice (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) (x : ℝ) (n : ℕ) :
    (fiberTrappingSlice f hf_cont hf_bound x n : Set ℝ) =
      (fun z ↦ x * f z)^[n] '' Set.Icc (-|x|) |x| :=
  rfl

/-- The sequence of trapping slices `fiberTrappingSlice f hf_cont hf_bound x` is step-wise
antitone in `n`. -/
theorem antitone_fiberTrappingSlice (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) (x : ℝ) :
    ∀ n : ℕ, (fiberTrappingSlice f hf_cont hf_bound x (n + 1) : Set ℝ) ⊆
      fiberTrappingSlice f hf_cont hf_bound x n := by
  intro n
  simp only [coe_fiberTrappingSlice, Function.iterate_succ, Set.image_comp]
  exact Set.image_mono (Set.MapsTo.image_subset fun z _ ↦ fiberStep_mem_Icc hf_bound x z)

/-- The intersection of the trapping slices `fiberTrappingSlice f hf_cont hf_bound x n` equals
the vertical fiber `{y : ℝ | (x, y) ∈ fiberInvariantLimit f}`. -/
theorem coe_iInter_fiberTrappingSlice (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) (x : ℝ) :
    (⋂ n : ℕ, (fiberTrappingSlice f hf_cont hf_bound x n : Set ℝ)) =
      {y : ℝ | (x, y) ∈ fiberInvariantLimit f} := by
  ext y
  simp only [Set.mem_iInter, coe_fiberTrappingSlice, Set.mem_ofPred_eq]
  rw [mem_fiberInvariantLimit_pair_iff hf_bound, Set.mem_iInter]

/-- The vertical trapping slices `fiberTrappingSlice f hf_cont hf_bound x n` converge in the
Hausdorff metric (`TopologicalSpace.NonemptyCompacts ℝ`) to their nested intersection. -/
theorem tendsto_fiberTrappingSlice (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) (x : ℝ) :
    Tendsto (fiberTrappingSlice f hf_cont hf_bound x) atTop
      (𝓝 (Dynamics.iInterNonemptyCompacts (fiberTrappingSlice f hf_cont hf_bound x)
        (antitone_fiberTrappingSlice f hf_cont hf_bound x))) :=
  Dynamics.tendsto_antitone_nonemptyCompacts_iInter
    (fiberTrappingSlice f hf_cont hf_bound x)
    (antitone_fiberTrappingSlice f hf_cont hf_bound x)

/-- Raw Hausdorff-distance convergence of `fiberTrappingSlice f hf_cont hf_bound x n` to the
vertical fiber `{y : ℝ | (x, y) ∈ fiberInvariantLimit f}`. -/
theorem tendsto_hausdorffDist_fiberTrappingSlice (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ Metric.hausdorffDist
        (fiberTrappingSlice f hf_cont hf_bound x n : Set ℝ)
        {y : ℝ | (x, y) ∈ fiberInvariantLimit f}) atTop (𝓝 0) := by
  rw [← coe_iInter_fiberTrappingSlice f hf_cont hf_bound x]
  exact Dynamics.tendsto_hausdorffDist_antitone_nonemptyCompacts_iInter
    (fiberTrappingSlice f hf_cont hf_bound x)
    (antitone_fiberTrappingSlice f hf_cont hf_bound x)

end FiberwiseHausdorffConvergence

section SineDiagramAndSymmetries

private lemma sin_mem_Icc (y : ℝ) : Real.sin y ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨Real.neg_one_le_sin y, Real.sin_le_one y⟩

/-- Every iterate image `fiberIterateSet Real.sin n` of `psi` is closed in `ℝ × ℝ`. -/
theorem isClosed_iterate_psi (n : ℕ) : IsClosed (fiberIterateSet Real.sin n) := by
  have hrange : IsClosed (Set.range Real.sin) := by
    rw [Real.range_sin]
    exact isClosed_Icc
  exact isClosed_fiberIterateSet Real.continuous_sin sin_mem_Icc hrange n

/-- The sine bifurcation diagram `sineBifurcationSet` is closed in `ℝ × ℝ`. -/
theorem isClosed_sineBifurcationSet : IsClosed sineBifurcationSet := by
  rw [sineBifurcationSet_def]
  exact isClosed_fiberInvariantLimit Real.continuous_sin sin_mem_Icc

/-- `sineBifurcationSet` is exactly invariant under `psi`:
`psi '' sineBifurcationSet = sineBifurcationSet`. -/
theorem image_psi_sineBifurcationSet :
    psi '' sineBifurcationSet = sineBifurcationSet := by
  rw [sineBifurcationSet_def, psi_def]
  exact image_skewFiberMap_fiberInvariantLimit Real.continuous_sin sin_mem_Icc

/-- Any subset `S ⊆ ℝ × ℝ` satisfying `S ⊆ psi '' S` is contained in `sineBifurcationSet`. -/
theorem subset_sineBifurcationSet_of_subset_image {S : Set (ℝ × ℝ)} (hS : S ⊆ psi '' S) :
    S ⊆ sineBifurcationSet := by
  rw [sineBifurcationSet_def]
  rw [psi_def] at hS
  exact subset_fiberInvariantLimit_of_subset_image hS

/-- Maximality of `sineBifurcationSet`: any subset `S ⊆ ℝ × ℝ` with `psi '' S = S` is
contained in `sineBifurcationSet`. -/
theorem subset_sineBifurcationSet_of_image_eq {S : Set (ℝ × ℝ)} (hS : psi '' S = S) :
    S ⊆ sineBifurcationSet :=
  subset_sineBifurcationSet_of_subset_image hS.symm.subset

private lemma mem_fiberIterateSet_reflY_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (n : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ fiberIterateSet f n) :
    reflY p ∈ fiberIterateSet f n := by
  rw [mem_fiberIterateSet_iff] at hp ⊢
  obtain ⟨q, rfl⟩ := hp
  exact ⟨reflY q, iterate_skewFiberMap_reflY_of_odd hf n q⟩

/-- For odd `f : ℝ → ℝ`, `fiberIterateSet f n` is symmetric under vertical reflection `reflY`. -/
theorem mem_fiberIterateSet_reflY_iff_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (n : ℕ)
    (p : ℝ × ℝ) :
    reflY p ∈ fiberIterateSet f n ↔ p ∈ fiberIterateSet f n := by
  refine ⟨fun h ↦ ?_, mem_fiberIterateSet_reflY_of_odd hf n⟩
  simpa only [reflY_reflY] using mem_fiberIterateSet_reflY_of_odd hf n h

private lemma mem_fiberIterateSet_reflX_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (n : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ fiberIterateSet f n) :
    reflX p ∈ fiberIterateSet f n := by
  rw [mem_fiberIterateSet_iff] at hp ⊢
  obtain ⟨q, rfl⟩ := hp
  rcases Nat.even_or_odd n with hn | hn
  · exact ⟨reflX q, iterate_skewFiberMap_reflX_of_even hf hn q⟩
  · refine ⟨reflX (reflY q), ?_⟩
    rw [iterate_skewFiberMap_reflX_of_odd hf hn, iterate_skewFiberMap_reflY_of_odd hf n]
    ext <;> simp

/-- For odd `f : ℝ → ℝ`, `fiberIterateSet f n` is symmetric under horizontal reflection `reflX`. -/
theorem mem_fiberIterateSet_reflX_iff_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (n : ℕ)
    (p : ℝ × ℝ) :
    reflX p ∈ fiberIterateSet f n ↔ p ∈ fiberIterateSet f n := by
  refine ⟨fun h ↦ ?_, mem_fiberIterateSet_reflX_of_odd hf n⟩
  simpa only [reflX_reflX] using mem_fiberIterateSet_reflX_of_odd hf n h

/-- For odd `f : ℝ → ℝ`, `fiberInvariantLimit f` is symmetric under `reflY`. -/
theorem mem_fiberInvariantLimit_reflY_iff_of_odd {f : ℝ → ℝ} (hf : Function.Odd f)
    (p : ℝ × ℝ) :
    reflY p ∈ fiberInvariantLimit f ↔ p ∈ fiberInvariantLimit f := by
  simp only [mem_fiberInvariantLimit_iff, mem_fiberIterateSet_reflY_iff_of_odd hf]

/-- For odd `f : ℝ → ℝ`, `fiberInvariantLimit f` is symmetric under `reflX`. -/
theorem mem_fiberInvariantLimit_reflX_iff_of_odd {f : ℝ → ℝ} (hf : Function.Odd f)
    (p : ℝ × ℝ) :
    reflX p ∈ fiberInvariantLimit f ↔ p ∈ fiberInvariantLimit f := by
  simp only [mem_fiberInvariantLimit_iff, mem_fiberIterateSet_reflX_iff_of_odd hf]

/-- `sineBifurcationSet` is symmetric with respect to reflection across the vertical axis. -/
theorem mem_sineBifurcationSet_neg_fst_iff (x y : ℝ) :
    (-x, y) ∈ sineBifurcationSet ↔ (x, y) ∈ sineBifurcationSet := by
  rw [mem_sineBifurcationSet_iff, mem_sineBifurcationSet_iff]
  simpa only [reflX_apply] using mem_fiberInvariantLimit_reflX_iff_of_odd Real.sin_neg (x, y)

/-- `sineBifurcationSet` is symmetric with respect to reflection across the horizontal axis. -/
theorem mem_sineBifurcationSet_neg_snd_iff (x y : ℝ) :
    (x, -y) ∈ sineBifurcationSet ↔ (x, y) ∈ sineBifurcationSet := by
  rw [mem_sineBifurcationSet_iff, mem_sineBifurcationSet_iff]
  simpa only [reflY_apply] using mem_fiberInvariantLimit_reflY_iff_of_odd Real.sin_neg (x, y)

private lemma mem_fiberPatternCurves_reflY_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (n : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ fiberPatternCurves f n) :
    reflY p ∈ fiberPatternCurves f n := by
  rcases p with ⟨a, b⟩
  rw [mem_fiberPatternCurves_pair_iff] at hp ⊢
  rw [reflY_apply]
  rcases hp with h | h
  · right
    have hrefl : reflY (a, b) = reflY ((skewFiberMap f)^[n] (a, a)) := congrArg reflY h
    rw [reflY_apply, ← iterate_skewFiberMap_reflY_of_odd hf n, reflY_apply] at hrefl
    exact hrefl
  · left
    have hrefl : reflY (a, b) = reflY ((skewFiberMap f)^[n] (a, -a)) := congrArg reflY h
    rw [reflY_apply, ← iterate_skewFiberMap_reflY_of_odd hf n, reflY_apply, neg_neg] at hrefl
    exact hrefl

/-- For odd `f : ℝ → ℝ`, `fiberPatternCurves f n` is symmetric under vertical reflection
`reflY`. -/
theorem mem_fiberPatternCurves_reflY_iff_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (n : ℕ)
    (p : ℝ × ℝ) :
    reflY p ∈ fiberPatternCurves f n ↔ p ∈ fiberPatternCurves f n := by
  refine ⟨fun h ↦ ?_, mem_fiberPatternCurves_reflY_of_odd hf n⟩
  simpa only [reflY_reflY] using mem_fiberPatternCurves_reflY_of_odd hf n h

private lemma mem_fiberPatternCurves_reflX_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (n : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ fiberPatternCurves f n) :
    reflX p ∈ fiberPatternCurves f n := by
  rw [mem_fiberPatternCurves_iff] at hp ⊢
  obtain ⟨x, rfl | rfl⟩ := hp
  · rcases Nat.even_or_odd n with hn | hn
    · refine ⟨x, Or.inr ?_⟩
      simpa only [reflX_apply] using (iterate_skewFiberMap_reflX_of_even hf hn (x, x)).symm
    · refine ⟨-x, Or.inl ?_⟩
      have h1 : (skewFiberMap f)^[n] (-x, -x) = (skewFiberMap f)^[n] (reflX (reflY (x, x))) := by
        simp [reflX_apply, reflY_apply]
      rw [h1, iterate_skewFiberMap_reflX_of_odd hf hn, iterate_skewFiberMap_reflY_of_odd hf n,
        ← reflX_reflY]
      ext <;> simp
  · rcases Nat.even_or_odd n with hn | hn
    · refine ⟨x, Or.inl ?_⟩
      simpa only [reflX_apply, neg_neg] using
        (iterate_skewFiberMap_reflX_of_even hf hn (-x, x)).symm
    · refine ⟨-x, Or.inr ?_⟩
      have h1 : (skewFiberMap f)^[n] (-(-x), -x) =
          (skewFiberMap f)^[n] (reflX (reflY (-x, x))) := by
        simp [reflX_apply, reflY_apply]
      rw [h1, iterate_skewFiberMap_reflX_of_odd hf hn, iterate_skewFiberMap_reflY_of_odd hf n,
        ← reflX_reflY]
      ext <;> simp

/-- For odd `f : ℝ → ℝ`, `fiberPatternCurves f n` is symmetric under horizontal reflection
`reflX`. -/
theorem mem_fiberPatternCurves_reflX_iff_of_odd {f : ℝ → ℝ} (hf : Function.Odd f) (n : ℕ)
    (p : ℝ × ℝ) :
    reflX p ∈ fiberPatternCurves f n ↔ p ∈ fiberPatternCurves f n := by
  refine ⟨fun h ↦ ?_, mem_fiberPatternCurves_reflX_of_odd hf n⟩
  simpa only [reflX_reflX] using mem_fiberPatternCurves_reflX_of_odd hf n h

/-- `patternCurves n` is symmetric with respect to reflection across the vertical axis. -/
theorem mem_patternCurves_neg_fst_iff (n : ℕ) (x y : ℝ) :
    (-x, y) ∈ patternCurves n ↔ (x, y) ∈ patternCurves n := by
  rw [mem_patternCurves_iff, mem_patternCurves_iff]
  simpa only [reflX_apply] using mem_fiberPatternCurves_reflX_iff_of_odd Real.sin_neg n (x, y)

/-- `patternCurves n` is symmetric with respect to reflection across the horizontal axis. -/
theorem mem_patternCurves_neg_snd_iff (n : ℕ) (x y : ℝ) :
    (x, -y) ∈ patternCurves n ↔ (x, y) ∈ patternCurves n := by
  rw [mem_patternCurves_iff, mem_patternCurves_iff]
  simpa only [reflY_apply] using mem_fiberPatternCurves_reflY_iff_of_odd Real.sin_neg n (x, y)

/-- Kuratowski upper-limit characterization of the `ω`-limit of `fiberPatternCurves f 0`:
`omegaLimit Filter.atTop (fun n p ↦ (skewFiberMap f)^[n] p) (fiberPatternCurves f 0)` equals
`⋂ N : ℕ, closure (⋃ n ≥ N, fiberPatternCurves f n)`. -/
theorem omegaLimit_fiberPatternCurves_eq_iInter (f : ℝ → ℝ) :
    omegaLimit Filter.atTop (fun n p ↦ (skewFiberMap f)^[n] p) (fiberPatternCurves f 0) =
      ⋂ N : ℕ, closure (⋃ n ≥ N, fiberPatternCurves f n) := by
  rw [omegaLimit_def]
  ext p
  simp only [Set.mem_iInter]
  constructor
  · intro hp N
    have himg : Set.image2 (fun n q ↦ (skewFiberMap f)^[n] q) (Set.Ici N)
        (fiberPatternCurves f 0) = ⋃ n ≥ N, fiberPatternCurves f n := by
      ext q
      simp only [Set.mem_image2, Set.mem_Ici, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨n, hn, r, hr, rfl⟩
        refine ⟨n, hn, ?_⟩
        rw [fiberPatternCurves_eq_iterate_image]
        exact ⟨r, hr, rfl⟩
      · rintro ⟨n, hn, hq⟩
        rw [fiberPatternCurves_eq_iterate_image] at hq
        obtain ⟨r, hr, rfl⟩ := hq
        exact ⟨n, hn, r, hr, rfl⟩
    rw [← himg]
    exact hp (Set.Ici N) (Filter.Ici_mem_atTop N)
  · intro hp u hu
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hu
    refine closure_mono ?_ (hp N)
    rintro q hq
    simp only [Set.mem_iUnion, exists_prop] at hq
    obtain ⟨n, hn, hqn⟩ := hq
    rw [fiberPatternCurves_eq_iterate_image] at hqn
    obtain ⟨r, hr, rfl⟩ := hqn
    exact ⟨n, hN n hn, r, hr, rfl⟩

/-- Asymptotic pattern limit `D^(∞) ⊆ 𝒟`: if `f : ℝ → ℝ` is continuous and maps into `[-1, 1]`,
then the `ω`-limit set of `fiberPatternCurves f 0` under `skewFiberMap f` lies inside
`fiberInvariantLimit f`. -/
theorem omegaLimit_fiberPatternCurves_subset {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, f y ∈ Set.Icc (-1 : ℝ) 1) :
    omegaLimit Filter.atTop (fun n p ↦ (skewFiberMap f)^[n] p) (fiberPatternCurves f 0) ⊆
      fiberInvariantLimit f :=
  omegaLimit_subset_fiberInvariantLimit hf_cont hf_bound (fiberPatternCurves f 0)

/-- Asymptotic pattern limit `C^(∞) ⊆ ℬ`: the `ω`-limit set of `patternCurves 0` under `psi`
lies inside `sineBifurcationSet`. -/
theorem omegaLimit_patternCurves_subset_sineBifurcationSet :
    omegaLimit Filter.atTop (fun n p ↦ psi^[n] p) (patternCurves 0) ⊆ sineBifurcationSet := by
  rw [sineBifurcationSet_def, patternCurves_def, psi_def]
  exact omegaLimit_fiberPatternCurves_subset Real.continuous_sin sin_mem_Icc

end SineDiagramAndSymmetries

end Papers.arxiv_1011_6552
