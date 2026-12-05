module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2375.TruncatedArea

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Two-Dimensional Case of Claim 5 (`\label{claim_final}`)

This module completes the proof of the two-dimensional case of Claim 5 (`\label{claim_final}`,
lines 322–337 of `kkmultidim.tex`) in Boris Bukh's *Multidimensional Kruskal–Katona theorem*
(`arXiv:1009.2375v2`), building on `Papers.«arxiv-1009.2375».TruncatedArea`:

1. **Truncation area bounds and compact two-dimensional minimization**:
   - `truncImageArea_le_volume_real_image`: for any compact orthant-monotone set
     `M ⊆ orthantBox ![X, Y]` and cutoff `t ≥ √(area(M)) > 0`, `truncImageArea M f t` does not
     exceed `volume.real (f '' M)`.
   - `volume_real_image_truncSet_lt_of_excess_pos` and `volume_real_image_truncSet_le`:
     truncating `M` at `T = √(area(M))` weakly decreases `area(f(M))`, and strictly decreases it
     whenever `truncExcess M T > 0`.
   - `compact_claim_final_two_dim_ineq`: combining horizontal and vertical truncations with
     Hausdorff compactness on `orthantBox ![2 * T, T]` yields `(f T) ^ 2 ≤ area(f(M))`.

2. **General closed finite-volume two-dimensional inequality and equality characterization**:
   - `claim_final_two_dim_ineq`: exhausting a general closed finite-volume orthant-monotone set
     `M ⊆ [0, ∞)^2` by `M ∩ [0, n]^2` establishes
     `ENNReal.ofReal ((f (√(area(M)))) ^ 2) ≤ volume (f '' M)`.
   - `claim_final_two_dim_eq_ae`: if equality holds, uniform lower bounds on the truncation
     derivative across `[t₁, t₂]` force both coordinate tail integrals beyond `T = √(area(M))`
     to vanish, whence `M =ᵐ[volume] [0, T]^2`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1009_2375

open Filter MeasureTheory Set Topology
open scoped Topology ENNReal

/-! ### 1. Compact Two-Dimensional Reduction -/

section CompactTwoDim

/-- For any closed orthant-monotone set `M ⊆ orthantBox ![X, Y]` with `0 ≤ Y`,
`0 < Real.sqrt (volume.real M)`, and `Real.sqrt (volume.real M) ≤ t`, the truncated `f`-image
area `truncImageArea M f t` does not exceed `volume.real (f '' M)`. -/
theorem truncImageArea_le_volume_real_image {M : Set (Fin 2 → ℝ)} {X Y t : ℝ}
    (hM_closed : IsClosed M) (hM_mono : IsOrthantMonotone M)
    (hM_sub : M ⊆ orthantBox ![X, Y]) (hY : 0 ≤ Y)
    (hT_pos : 0 < Real.sqrt (volume.real M)) (ht : Real.sqrt (volume.real M) ≤ t)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x)) :
    truncImageArea M f t ≤
      volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) := by
  set T := Real.sqrt (volume.real M)
  have ht_pos : 0 < t := hT_pos.trans_le ht
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  have h_fin := volume_image_ne_top_of_subset_orthantBox hM_mono hM_sub hf0 hf_mono
  set R_tail : ℝ → ℝ := fun s ↦ ∫ u in Set.Ioi s, heightProfile M u
  have hRt_nn : 0 ≤ R_tail t :=
    integral_nonneg fun u ↦ heightProfile_nonneg hM_vol hM_mono u
  rcases eq_or_lt_of_le hRt_nn with hR0 | hR_pos
  · exact (truncImageArea_of_tail_eq_zero hM_closed hM_vol hM_mono ht_pos
      ((integral_heightProfile_tail_eq_zero_iff hM_closed hM_vol hM_mono ht_pos.le).mp hR0.symm)
      hf0 hf_cont hf_c1 hf_mono h_fin).le
  · have hR_cont : ContinuousOn R_tail (Set.Ici t) := by
      rw [Metric.continuousOn_iff]
      intro s₁ hs₁ ε hε
      refine ⟨ε / (Y + 1), div_pos hε (by linarith), fun s₂ hs₂ hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hlip := tailIntegral_lipschitz hM_closed hM_mono hM_sub hY (ht_pos.le.trans hs₁)
        (ht_pos.le.trans hs₂)
      calc |R_tail s₂ - R_tail s₁| ≤ Y * |s₂ - s₁| := hlip
        _ < (Y + 1) * (ε / (Y + 1)) := by
          nlinarith [abs_nonneg (s₂ - s₁), div_pos hε (by linarith : 0 < Y + 1)]
        _ = ε := by field_simp
    let E : Set ℝ := {s ∈ Set.Ici t | R_tail s = 0}
    have hE_closed : IsClosed E :=
      hR_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
    have hE_ne : E.Nonempty := ⟨max t X, le_max_left _ _, by
      dsimp [R_tail]
      rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
        heightProfile_eq_zero_of_lt hM_sub (lt_of_le_of_lt (le_max_right t X) hu)]
      simp⟩
    set t_star : ℝ := sInf E
    have ht_star_mem : t_star ∈ E := hE_closed.csInf_mem hE_ne ⟨t, fun _ hs ↦ hs.1⟩
    have ht_lt_star : t < t_star :=
      lt_of_le_of_ne ht_star_mem.1 fun h ↦ hR_pos.ne' (h ▸ ht_star_mem.2)
    have hT_lt_star : T < t_star := ht.trans_lt ht_lt_star
    have hb_ex : ∀ b ∈ Set.Ioo t t_star, 0 < truncExcess M b := fun b hb ↦ by
      have hb_not : b ∉ E := fun h ↦ hb.2.not_ge (csInf_le ⟨t, fun _ hs ↦ hs.1⟩ h)
      have hRb_ne : R_tail b ≠ 0 := fun h ↦ hb_not ⟨hb.1.le, h⟩
      have hRb_pos : 0 < R_tail b := lt_of_le_of_ne
        (integral_nonneg fun u ↦ heightProfile_nonneg hM_vol hM_mono u) (Ne.symm hRb_ne)
      rw [truncExcess_def]
      exact mul_pos (one_div_pos.mpr (ht_pos.trans hb.1)) hRb_pos
    have hcont_at : ContinuousAt (truncImageArea M f) t_star :=
      ((continuousOn_truncImageArea hM_closed hM_mono hM_sub hY hT_pos hf0 hf_cont hf_c1
        hf_mono hf_conc) t_star hT_lt_star.le).continuousAt (Ici_mem_nhds hT_lt_star)
    have hten : Tendsto (truncImageArea M f) (𝓝[<] t_star) (𝓝 (truncImageArea M f t_star)) :=
      hcont_at.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ b in 𝓝[<] t_star, truncImageArea M f t ≤ truncImageArea M f b := by
      have hmem : Set.Ioo t t_star ∈ 𝓝[<] t_star :=
        inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ht_lt_star)) self_mem_nhdsWithin
      filter_upwards [hmem] with b hb
      have hmono_b := truncImageArea_monoOn hM_closed hM_mono hM_sub hY hT_pos
        (ht.trans hb.1.le) (hb_ex b hb) hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
      exact hmono_b ⟨ht, hb.1.le⟩ ⟨ht.trans hb.1.le, le_rfl⟩ hb.1.le
    have : (𝓝[<] t_star).NeBot := nhdsWithin_Iio_neBot le_rfl
    have hle_star : truncImageArea M f t ≤ truncImageArea M f t_star :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hten hev
    have h_eq_M : truncImageArea M f t_star =
        volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) :=
      truncImageArea_of_tail_eq_zero hM_closed hM_vol hM_mono (hT_pos.trans hT_lt_star)
        ((integral_heightProfile_tail_eq_zero_iff hM_closed hM_vol hM_mono
          (hT_pos.trans hT_lt_star).le).mp ht_star_mem.2)
        hf0 hf_cont hf_c1 hf_mono h_fin
    exact h_eq_M ▸ hle_star

/-- If `truncExcess M T > 0` for `T = Real.sqrt (volume.real M) > 0`, then truncating `M` at `T`
strictly decreases the coordinatewise `f`-image area. -/
theorem volume_real_image_truncSet_lt_of_excess_pos {M : Set (Fin 2 → ℝ)} {X Y : ℝ}
    (hM_closed : IsClosed M) (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y])
    (hY : 0 ≤ Y) (hT_pos : 0 < Real.sqrt (volume.real M))
    (hex : 0 < truncExcess M (Real.sqrt (volume.real M))) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0)) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x)) :
    volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) ''
      truncSet M (Real.sqrt (volume.real M))) <
      volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) := by
  set T := Real.sqrt (volume.real M)
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  set L : ℝ := volume.real M / T ^ 2 + Y / T
  have hL_nn : 0 ≤ L := add_nonneg (div_nonneg MeasureTheory.measureReal_nonneg (sq_nonneg T))
    (div_nonneg hY hT_pos.le)
  have hden_pos : 0 < 2 * (L + 1) := by linarith
  set δ : ℝ := truncExcess M T / (2 * (L + 1))
  have hδ_pos : 0 < δ := div_pos hex hden_pos
  set b₁ : ℝ := T + δ
  have hb₁_gt : T < b₁ := by linarith
  have hcb₁ : 0 < truncExcess M b₁ := by
    have hlip := truncExcess_lipschitz hM_closed hM_mono hM_sub hY hT_pos le_rfl hb₁_gt.le
    have hsub : b₁ - T = δ := by ring
    rw [hsub, abs_of_pos hδ_pos, abs_le] at hlip
    have hLδ : L * δ < truncExcess M T := by
      have h1 : L * δ ≤ (L + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le
      have h2 : (L + 1) * δ = truncExcess M T / 2 := by
        dsimp [δ]; field_simp [(by linarith : L + 1 ≠ 0)]
      linarith
    linarith [hlip.1]
  have hmono₁ := truncImageArea_monoOn hM_closed hM_mono hM_sub hY hT_pos hb₁_gt.le hcb₁ hf0
    hf_cont hf_c1 hf_mono hf_conc hf_elast
  let C := {t : ℝ | t ∈ Set.Ioi (0 : ℝ) ∧ ¬ ContinuousAt (heightProfile M) t}
  have hC := countable_not_continuousAt_heightProfile hM_vol hM_mono
  have hex_t₁ : (Set.Ioo T b₁ \ C).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hne
    have hle : volume (Set.Ioo T b₁) ≤ volume C := measure_mono hne
    rw [hC.measure_zero, Real.volume_Ioo, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle
    linarith
  obtain ⟨t₁, ht₁_Ioo, ht₁_C⟩ := hex_t₁
  have ht₁_cont : ContinuousAt (heightProfile M) t₁ := by
    by_contra hnc; exact ht₁_C ⟨hT_pos.trans ht₁_Ioo.1, hnc⟩
  obtain ⟨d, hd, _, hd_pos⟩ := hasDerivAt_truncImageArea hM_closed hM_mono hM_sub hY hT_pos
    ht₁_Ioo ht₁_cont hcb₁ hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
  have hlt_b₁ : truncImageArea M f T < truncImageArea M f b₁ :=
    strictMono_step_of_monotone_deriv_pos
      (fun x y hx hxy hy ↦ hmono₁ ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy)
      ⟨t₁, ht₁_Ioo, d, hd_pos, hd⟩
  have hle_M := truncImageArea_le_volume_real_image hM_closed hM_mono hM_sub hY hT_pos hb₁_gt.le
    hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
  rw [volume_real_image_truncSet_eq hM_closed hM_mono hM_sub hY hT_pos hf0 hf_cont hf_c1 hf_mono]
  exact hlt_b₁.trans_le hle_M

/-- Truncating a compact orthant-monotone set `M ⊆ orthantBox ![X, Y]` at `T = √(volume.real M)`
does not increase the coordinatewise `f`-image area. -/
theorem volume_real_image_truncSet_le {M : Set (Fin 2 → ℝ)} {X Y : ℝ} (hM_closed : IsClosed M)
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) (hY : 0 ≤ Y)
    (hT_pos : 0 < Real.sqrt (volume.real M)) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0)) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x)) :
    volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) ''
      truncSet M (Real.sqrt (volume.real M))) ≤
      volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) := by
  rw [volume_real_image_truncSet_eq hM_closed hM_mono hM_sub hY hT_pos hf0 hf_cont hf_c1 hf_mono]
  exact truncImageArea_le_volume_real_image hM_closed hM_mono hM_sub hY hT_pos le_rfl hf0 hf_cont
    hf_c1 hf_mono hf_conc hf_elast

private lemma compact_claim_final_two_dim_min_eq {T : ℝ} (hT_pos : 0 < T) {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0)) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x)) :
    ∀ K ∈ ({K : TopologicalSpace.NonemptyCompacts (Fin 2 → ℝ) |
      (K : Set (Fin 2 → ℝ)) ⊆ orthantBox ![2 * T, T] ∧
        IsOrthantMonotone (K : Set (Fin 2 → ℝ)) ∧
        volume.real (K : Set (Fin 2 → ℝ)) = T ^ 2}),
      (f T) ^ 2 ≤
        volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' (K : Set (Fin 2 → ℝ))) := by
  let ℱ : Set (TopologicalSpace.NonemptyCompacts (Fin 2 → ℝ)) :=
    {K | (K : Set (Fin 2 → ℝ)) ⊆ orthantBox ![2 * T, T] ∧
      IsOrthantMonotone (K : Set (Fin 2 → ℝ)) ∧ volume.real (K : Set (Fin 2 → ℝ)) = T ^ 2}
  let Q : TopologicalSpace.NonemptyCompacts (Fin 2 → ℝ) :=
    ⟨⟨orthantCube T 2, isCompact_orthantCube T 2⟩,
      ⟨0, mem_orthantCube.mpr fun _ ↦ ⟨le_rfl, hT_pos.le⟩⟩⟩
  have hQ_mem : Q ∈ ℱ := ⟨fun p hp ↦ mem_orthantBox.mpr fun i ↦ by
      fin_cases i
      · have hi := mem_orthantCube.mp hp 0
        exact ⟨hi.1, by simp; linarith [hi.2]⟩
      · simpa using mem_orthantCube.mp hp 1,
    isOrthantMonotone_orthantCube T 2, volume_real_orthantCube hT_pos.le 2⟩
  obtain ⟨K₀, hK₀_mem, hK₀_min⟩ :=
    exists_isMinOn_monotone_orthantBox ![2 * T, T] (T ^ 2) hf0 hf_cont hf_mono ⟨Q, hQ_mem⟩
  have hK₀_sub := hK₀_mem.1
  have hK₀_mono := hK₀_mem.2.1
  have hK₀_vol_eq := hK₀_mem.2.2
  have hK₀_closed : IsClosed (K₀ : Set (Fin 2 → ℝ)) := K₀.isCompact.isClosed
  have hK₀_vol : volume (K₀ : Set (Fin 2 → ℝ)) ≠ ⊤ := K₀.isCompact.measure_lt_top.ne
  have hTK₀ : Real.sqrt (volume.real (K₀ : Set (Fin 2 → ℝ))) = T := by
    rw [hK₀_vol_eq, Real.sqrt_sq hT_pos.le]
  have hex_zero : truncExcess (K₀ : Set (Fin 2 → ℝ)) T = 0 := by
    by_contra hne
    have hpos : 0 < truncExcess (K₀ : Set (Fin 2 → ℝ)) T :=
      lt_of_le_of_ne (truncExcess_nonneg hK₀_vol hK₀_mono hT_pos.le) (Ne.symm hne)
    let L : TopologicalSpace.NonemptyCompacts (Fin 2 → ℝ) :=
      ⟨⟨swapFinTwo '' truncSet (K₀ : Set (Fin 2 → ℝ)) T,
          isCompact_image_swapFinTwo (isCompact_truncSet hK₀_closed hK₀_mono hK₀_sub hT_pos.le
            hT_pos.le)⟩,
        (truncSet_nonempty hK₀_vol hK₀_mono hT_pos.le).image swapFinTwo⟩
    have hL_sub : (L : Set (Fin 2 → ℝ)) ⊆ orthantBox ![2 * T, T] := by
      have hts := truncSet_subset_orthantBox hK₀_closed hK₀_mono hK₀_sub hT_pos.le hT_pos.le
      rw [hK₀_vol_eq, show T + (1 / T) * T ^ 2 = 2 * T by field_simp [hT_pos.ne']; ring] at hts
      exact image_swapFinTwo_subset_orthantBox hts
    have hL_mem : L ∈ ℱ :=
      ⟨hL_sub, (isOrthantMonotone_truncSet hK₀_mono hK₀_sub hT_pos.le).image_swapFinTwo, by
        change volume.real (swapFinTwo '' truncSet (K₀ : Set (Fin 2 → ℝ)) T) = T ^ 2
        rw [volume_real_image_swapFinTwo_eq,
          volume_real_truncSet_eq hK₀_closed hK₀_mono hK₀_sub hT_pos.le hT_pos, hK₀_vol_eq]⟩
    have hlt := volume_real_image_truncSet_lt_of_excess_pos hK₀_closed hK₀_mono hK₀_sub hT_pos.le
      (hTK₀.symm ▸ hT_pos) (hTK₀.symm ▸ hpos) hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
    rw [hTK₀, ← volume_real_image_map_swapFinTwo_eq f (truncSet (K₀ : Set (Fin 2 → ℝ)) T)] at hlt
    exact (hK₀_min hL_mem).not_gt hlt
  have htail0 : ∀ x > T, heightProfile (K₀ : Set (Fin 2 → ℝ)) x = 0 := by
    have hR0 : ∫ u in Set.Ioi T, heightProfile (K₀ : Set (Fin 2 → ℝ)) u = 0 := by
      rw [truncExcess_def] at hex_zero
      exact (mul_eq_zero.mp hex_zero).resolve_left (one_div_pos.mpr hT_pos).ne'
    exact (integral_heightProfile_tail_eq_zero_iff hK₀_closed hK₀_vol hK₀_mono hT_pos.le).mp hR0
  have hbulk_T : ∀ x ∈ Set.Ioo 0 T, heightProfile (K₀ : Set (Fin 2 → ℝ)) x = T := by
    intro x hx
    have hle := heightProfile_le_of_subset_orthantBox hK₀_sub hT_pos.le x
    by_contra hne
    have hlt := lt_of_le_of_ne hle hne
    have hint := integrableOn_heightProfile_Ioi hK₀_closed hK₀_vol hK₀_mono
    have hvol_ioc : T ^ 2 = ∫ u in Set.Ioc 0 T, heightProfile (K₀ : Set (Fin 2 → ℝ)) u := by
      rw [← hK₀_vol_eq, volume_real_two_eq_integral_heightProfile hK₀_closed hK₀_vol hK₀_mono,
        ← Set.Ioc_union_Ioi_eq_Ioi hT_pos.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
        measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
        (hint.mono_set (Set.Ioi_subset_Ioi hT_pos.le))]
      have h0 : ∫ u in Set.Ioi T, heightProfile (K₀ : Set (Fin 2 → ℝ)) u =
          ∫ _ in Set.Ioi T, (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ htail0 u hu
      rw [h0, integral_zero, add_zero]
    have h_diff_int : ∫ u in Set.Ioc 0 T, (T - heightProfile (K₀ : Set (Fin 2 → ℝ)) u) = 0 := by
      rw [integral_sub (integrableOn_const (by simp)) (hint.mono_set Set.Ioc_subset_Ioi_self),
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT_pos.le, sub_zero,
        ← hvol_ioc]
      ring
    have h_sub_ge : (T - x) * (T - heightProfile (K₀ : Set (Fin 2 → ℝ)) x) ≤
        ∫ u in Set.Ioc x T, (T - heightProfile (K₀ : Set (Fin 2 → ℝ)) u) := by
      have hsub_int : IntegrableOn (fun u ↦ T - heightProfile (K₀ : Set (Fin 2 → ℝ)) u)
          (Set.Ioc x T) volume :=
        (integrableOn_const (by simp)).sub
          (hint.mono_set fun u hu ↦ hx.1.trans hu.1)
      have h := setIntegral_mono_on (integrableOn_const (by simp)) hsub_int measurableSet_Ioc
        fun u hu ↦ sub_le_sub_left
          (heightProfile_antitoneOn hK₀_vol hK₀_mono hx.1 (hx.1.trans hu.1) hu.1.le) T
      simpa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hx.2.le] using h
    have h_sub_le : ∫ u in Set.Ioc x T, (T - heightProfile (K₀ : Set (Fin 2 → ℝ)) u) ≤
        ∫ u in Set.Ioc 0 T, (T - heightProfile (K₀ : Set (Fin 2 → ℝ)) u) := by
      have hsub_int : IntegrableOn (fun u ↦ T - heightProfile (K₀ : Set (Fin 2 → ℝ)) u)
          (Set.Ioc 0 T) volume :=
        (integrableOn_const (by simp)).sub (hint.mono_set Set.Ioc_subset_Ioi_self)
      exact setIntegral_mono_set hsub_int (Filter.Eventually.of_forall fun u ↦
        sub_nonneg.mpr (heightProfile_le_of_subset_orthantBox hK₀_sub hT_pos.le u))
        (Set.Ioc_subset_Ioc_left hx.1.le).eventuallySubset
    linarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hlt)]
  have hK₀_val : volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) ''
      (K₀ : Set (Fin 2 → ℝ))) = (f T) ^ 2 := by
    have h_fin := volume_image_ne_top_of_subset_orthantBox hK₀_mono hK₀_sub hf0 hf_mono
    obtain ⟨hint, hvol⟩ :=
      volume_image_two_real_eq_integral hK₀_closed hK₀_vol hK₀_mono hf0 hf_cont hf_c1 hf_mono h_fin
    rw [hvol, ← Set.Ioc_union_Ioi_eq_Ioi hT_pos.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi hT_pos.le))]
    have h_tail : ∫ x in Set.Ioi T, deriv f x * f (heightProfile (K₀ : Set (Fin 2 → ℝ)) x) =
        ∫ _ in Set.Ioi T, (0 : ℝ) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [htail0 x hx, hf0, mul_zero]
    have h_head : ∫ x in Set.Ioc 0 T, deriv f x * f (heightProfile (K₀ : Set (Fin 2 → ℝ)) x) =
        ∫ x in Set.Ioc 0 T, deriv f x * f T := by
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hneT : ∀ᵐ x ∂volume, x ≠ T := ae_iff.mpr (by simp)
      filter_upwards [hneT] with x hx_ne hx_mem
      have hx_lt : x < T := lt_of_le_of_ne hx_mem.2 hx_ne
      rw [hbulk_T x ⟨hx_mem.1, hx_lt⟩]
    rw [h_tail, integral_zero, add_zero, h_head, integral_mul_const,
      integral_deriv_Ioc_eq hf0 hf_cont hf_c1 hf_mono hT_pos.le, sq]
  intro K hK
  exact hK₀_val.symm.trans_le (hK₀_min hK)

/-- For any compact orthant-monotone set `M ⊆ orthantBox ![X, Y]` with `0 < T = √(volume.real M)`,
`(f T) ^ 2 ≤ volume.real (f '' M)`. -/
theorem compact_claim_final_two_dim_ineq {M : Set (Fin 2 → ℝ)} {X Y : ℝ} (hM_closed : IsClosed M)
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) (hY : 0 ≤ Y)
    (hT_pos : 0 < Real.sqrt (volume.real M)) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0)) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x)) :
    (f (Real.sqrt (volume.real M))) ^ 2 ≤
      volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) := by
  set T := Real.sqrt (volume.real M)
  have hT_sq : T ^ 2 = volume.real M := Real.sq_sqrt MeasureTheory.measureReal_nonneg
  let M₁ := truncSet M T
  have hM₁_closed := isClosed_truncSet hM_closed hM_mono hM_sub T
  have hM₁_mono := isOrthantMonotone_truncSet hM_mono hM_sub hT_pos.le
  have hM₁_sub : M₁ ⊆ orthantBox ![T, Y + T] := by
    have hts := truncSet_subset_orthantBox hM_closed hM_mono hM_sub hY hT_pos.le
    rwa [← hT_sq, show (1 / T) * T ^ 2 = T by field_simp [hT_pos.ne']] at hts
  have hM₁_vol : volume.real M₁ = T ^ 2 := by
    rw [volume_real_truncSet_eq hM_closed hM_mono hM_sub hY hT_pos, hT_sq]
  let M₂ := swapFinTwo '' M₁
  have hM₂_closed := isClosed_image_swapFinTwo hM₁_closed
  have hM₂_mono := hM₁_mono.image_swapFinTwo
  have hM₂_sub := image_swapFinTwo_subset_orthantBox hM₁_sub
  have hM₂_vol : volume.real M₂ = T ^ 2 := by
    rw [volume_real_image_swapFinTwo_eq, hM₁_vol]
  have hTM₂ : Real.sqrt (volume.real M₂) = T := by rw [hM₂_vol, Real.sqrt_sq hT_pos.le]
  let M₃ : TopologicalSpace.NonemptyCompacts (Fin 2 → ℝ) :=
    ⟨⟨swapFinTwo '' truncSet M₂ T,
        isCompact_image_swapFinTwo (isCompact_truncSet hM₂_closed hM₂_mono hM₂_sub hT_pos.le
          hT_pos.le)⟩,
      (truncSet_nonempty ((measure_mono hM₂_sub).trans_lt
        (isCompact_orthantBox _).measure_lt_top).ne hM₂_mono hT_pos.le).image swapFinTwo⟩
  have hM₃_sub : (M₃ : Set (Fin 2 → ℝ)) ⊆ orthantBox ![2 * T, T] := by
    have hts := truncSet_subset_orthantBox hM₂_closed hM₂_mono hM₂_sub hT_pos.le hT_pos.le
    rw [hM₂_vol, show T + (1 / T) * T ^ 2 = 2 * T by field_simp [hT_pos.ne']; ring] at hts
    exact image_swapFinTwo_subset_orthantBox hts
  have hM₃_mem : (M₃ : Set (Fin 2 → ℝ)) ⊆ orthantBox ![2 * T, T] ∧
      IsOrthantMonotone (M₃ : Set (Fin 2 → ℝ)) ∧ volume.real (M₃ : Set (Fin 2 → ℝ)) = T ^ 2 :=
    ⟨hM₃_sub, (isOrthantMonotone_truncSet hM₂_mono hM₂_sub hT_pos.le).image_swapFinTwo, by
      change volume.real (swapFinTwo '' truncSet M₂ T) = T ^ 2
      rw [volume_real_image_swapFinTwo_eq,
        volume_real_truncSet_eq hM₂_closed hM₂_mono hM₂_sub hT_pos.le hT_pos, hM₂_vol]⟩
  have h0 := compact_claim_final_two_dim_min_eq hT_pos hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
    M₃ hM₃_mem
  have h1 : volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' (M₃ : Set (Fin 2 → ℝ))) =
      volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' truncSet M₂ T) :=
    volume_real_image_map_swapFinTwo_eq f _
  have h2 := volume_real_image_truncSet_le hM₂_closed hM₂_mono hM₂_sub hT_pos.le
    (hTM₂.symm ▸ hT_pos) hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
  rw [hTM₂] at h2
  have h3 : volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M₂) =
      volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M₁) :=
    volume_real_image_map_swapFinTwo_eq f M₁
  have h4 := volume_real_image_truncSet_le hM_closed hM_mono hM_sub hY hT_pos hf0 hf_cont hf_c1
    hf_mono hf_conc hf_elast
  linarith

end CompactTwoDim

/-! ### 2. General Closed Finite-Volume Two-Dimensional Inequality and Equality -/

section GeneralTwoDim

private lemma eq_ae_cube_of_tails_zero {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M)
    (hT : Real.sqrt (volume.real M) > 0)
    (hx : ∫ u in Set.Ioi (Real.sqrt (volume.real M)), heightProfile M u = 0)
    (hy : ∫ u in Set.Ioi (Real.sqrt (volume.real M)), heightProfile (swapFinTwo '' M) u = 0) :
    M =ᵐ[volume] orthantCube (Real.sqrt (volume.real M)) 2 := by
  set T := Real.sqrt (volume.real M)
  have hT_sq : T ^ 2 = volume.real M := Real.sq_sqrt MeasureTheory.measureReal_nonneg
  have hzx := (integral_heightProfile_tail_eq_zero_iff hM_closed hM_vol hM_mono hT.le).mp hx
  have hS_vol : volume (swapFinTwo '' M) ≠ ⊤ := by rwa [volume_image_swapFinTwo_eq]
  have hzy := (integral_heightProfile_tail_eq_zero_iff (isClosed_image_swapFinTwo hM_closed)
    hS_vol hM_mono.image_swapFinTwo hT.le).mp hy
  have hpos_sub : M ∩ posOrthant 2 ⊆ orthantCube T 2 := by
    rintro p ⟨hpM, hp_pos⟩
    rw [mem_posOrthant] at hp_pos
    rw [mem_orthantCube]
    have hp0_pos := hp_pos 0
    have hp1_pos := hp_pos 1
    have hp0_le : p 0 ≤ T := by
      by_contra hgt
      push Not at hgt
      have hp_vec : ![p 0, p 1] ∈ M := by
        convert hpM using 1; ext i; fin_cases i <;> rfl
      have hle := (mem_iff_le_heightProfile_of_pos hM_closed hM_vol hM_mono hp0_pos hp1_pos).mp
        hp_vec
      rw [hzx (p 0) hgt] at hle
      exact hp1_pos.not_ge hle
    have hp1_le : p 1 ≤ T := by
      by_contra hgt
      push Not at hgt
      have hp_vec : ![p 1, p 0] ∈ swapFinTwo '' M := by
        refine ⟨p, hpM, ?_⟩; ext i; fin_cases i <;> simp
      have hle := (mem_iff_le_heightProfile_of_pos (isClosed_image_swapFinTwo hM_closed) hS_vol
        hM_mono.image_swapFinTwo hp1_pos hp0_pos).mp hp_vec
      rw [hzy (p 1) hgt] at hle
      exact hp0_pos.not_ge hle
    intro i; fin_cases i <;> [exact ⟨hp0_pos.le, hp0_le⟩; exact ⟨hp1_pos.le, hp1_le⟩]
  have hdiff1 : volume (M \ orthantCube T 2) = 0 := by
    have hsub : M \ orthantCube T 2 ⊆ M \ posOrthant 2 := fun p ⟨hpM, hp_not⟩ ↦
      ⟨hpM, fun hp_pos ↦ hp_not (hpos_sub ⟨hpM, hp_pos⟩)⟩
    exact measure_mono_null hsub (volume_sdiff_posOrthant_eq_zero fun p hp i ↦ hM_mono.nonneg hp i)
  have h_cube_vol : volume (orthantCube T 2) = volume M := by
    rw [volume_orthantCube hT.le 2, hT_sq]
    simp [Measure.real, ENNReal.ofReal_toReal hM_vol]
  have h_inter : volume (M ∩ orthantCube T 2) = volume M := by
    have hsplit : volume (M ∩ orthantCube T 2) + volume (M \ orthantCube T 2) = volume M :=
      measure_inter_add_sdiff M (isClosed_orthantCube T 2).measurableSet
    rw [hdiff1, add_zero] at hsplit
    exact hsplit
  have hdiff2 : volume (orthantCube T 2 \ M) = 0 := by
    have hfin : volume (orthantCube T 2 \ M) ≠ ⊤ :=
      ne_top_of_le_ne_top (h_cube_vol.symm ▸ hM_vol) (measure_mono Set.sdiff_subset)
    have hsplit : volume (orthantCube T 2 ∩ M) + volume (orthantCube T 2 \ M) =
        volume (orthantCube T 2) :=
      measure_inter_add_sdiff (orthantCube T 2) hM_closed.measurableSet
    rw [inter_comm, h_inter, h_cube_vol] at hsplit
    have hreal := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add hM_vol hfin] at hreal
    exact (measureReal_eq_zero_iff hfin).mp (by dsimp [Measure.real]; linarith)
  exact ae_eq_set.mpr ⟨hdiff1, hdiff2⟩

/-- For every closed finite-volume orthant-monotone set `M ⊆ [0, ∞)^2` and strictly increasing
concave `C^1` function `f` on `[0, ∞)` with `f 0 = 0` and strictly increasing elasticity on
`(0, ∞)`, `ENNReal.ofReal ((f (Real.sqrt (volume.real M))) ^ 2)` does not exceed the Lebesgue
measure of the coordinatewise `f`-image of `M`. -/
theorem claim_final_two_dim_ineq {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x)) :
    ENNReal.ofReal ((f (Real.sqrt (volume.real M))) ^ 2) ≤
      volume ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) := by
  rcases eq_or_lt_of_le (MeasureTheory.measureReal_nonneg (μ := volume) (s := M)) with h0 | hpos
  · simp [← h0, hf0]
  let M_n : ℕ → Set (Fin 2 → ℝ) := fun n ↦ M ∩ orthantCube (n : ℝ) 2
  have hmono : Monotone M_n := fun m n hmn p hp ↦
    ⟨hp.1, mem_orthantCube.mpr fun i ↦
      ⟨(mem_orthantCube.mp hp.2 i).1, (mem_orthantCube.mp hp.2 i).2.trans (Nat.cast_le.mpr hmn)⟩⟩
  have hunion : (⋃ n : ℕ, M_n n) = M := by
    ext p; simp only [mem_iUnion, M_n, mem_inter_iff, mem_orthantCube]
    refine ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (max (p 0) (p 1))
    exact ⟨n, hp, fun i ↦ ⟨hM_mono.nonneg hp i, by
      fin_cases i <;> [exact (le_max_left _ _).trans hn; exact (le_max_right _ _).trans hn]⟩⟩
  have hten_vol : Tendsto (fun n : ℕ ↦ volume.real (M_n n)) atTop (𝓝 (volume.real M)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := (volume : Measure (Fin 2 → ℝ))) hmono
    rw [hunion] at ht
    exact (ENNReal.tendsto_toReal hM_vol).comp ht
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < volume.real (M_n n) :=
    hten_vol.eventually (Ioi_mem_nhds hpos)
  have hev_ineq : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((f (Real.sqrt (volume.real (M_n n)))) ^ 2) ≤
        volume ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) := by
    filter_upwards [hev_pos] with n hn_pos
    have hMn_closed : IsClosed (M_n n) := hM_closed.inter (isClosed_orthantCube (n : ℝ) 2)
    have hMn_mono : IsOrthantMonotone (M_n n) := hM_mono.inter (isOrthantMonotone_orthantCube _ 2)
    have hMn_sub : M_n n ⊆ orthantBox ![(n : ℝ), (n : ℝ)] := fun p hp ↦
      mem_orthantBox.mpr fun i ↦ by fin_cases i <;> exact mem_orthantCube.mp hp.2 _
    have hineq := compact_claim_final_two_dim_ineq hMn_closed hMn_mono hMn_sub (Nat.cast_nonneg n)
      (Real.sqrt_pos.mpr hn_pos) hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
    calc ENNReal.ofReal ((f (Real.sqrt (volume.real (M_n n)))) ^ 2)
        ≤ ENNReal.ofReal (volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M_n n)) :=
          ENNReal.ofReal_le_ofReal hineq
      _ ≤ volume ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M_n n) := by
          simp only [Measure.real]; exact ENNReal.ofReal_toReal_le
      _ ≤ volume ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) :=
          measure_mono (Set.image_mono Set.inter_subset_left)
  have hten_f : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((f (Real.sqrt (volume.real (M_n n)))) ^ 2))
      atTop (𝓝 (ENNReal.ofReal ((f (Real.sqrt (volume.real M))) ^ 2))) := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (volume.real (M_n n))) atTop
        (𝓝 (Real.sqrt (volume.real M))) := Real.continuous_sqrt.continuousAt.tendsto.comp hten_vol
    have hf_t : Tendsto (fun n : ℕ ↦ f (Real.sqrt (volume.real (M_n n)))) atTop
        (𝓝 (f (Real.sqrt (volume.real M)))) := by
      refine (hf_cont _ (mem_Ici.mpr (Real.sqrt_nonneg _))).tendsto.comp ?_
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsq
        (Filter.Eventually.of_forall fun n ↦ mem_Ici.mpr (Real.sqrt_nonneg _))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hf_t.pow 2)
  exact le_of_tendsto hten_f hev_ineq

private lemma eq_contradiction_of_excess_pos {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M)
    (hT_pos : 0 < Real.sqrt (volume.real M))
    (hex : 0 < ∫ u in Set.Ioi (Real.sqrt (volume.real M)), heightProfile M u)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x))
    (heq : volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) =
      (f (Real.sqrt (volume.real M))) ^ 2) :
    False := by
  set T := Real.sqrt (volume.real M)
  have hex_x₁ : ∃ x₁ > T, 0 < heightProfile M x₁ := by
    by_contra hnone
    push Not at hnone
    have h0 : ∀ x > T, heightProfile M x = 0 := fun x hx ↦
      le_antisymm (hnone x hx) (heightProfile_nonneg hM_vol hM_mono x)
    have hint0 :=
      (integral_heightProfile_tail_eq_zero_iff hM_closed hM_vol hM_mono hT_pos.le).mpr h0
    linarith
  obtain ⟨x₁, hx₁, hh₁⟩ := hex_x₁
  set h₁ := heightProfile M x₁
  set x₀ := (T + x₁) / 2
  set t₁ := (2 * T + x₀) / 3
  set t₂ := (T + 2 * x₀) / 3
  have ht_ord : T < t₁ ∧ t₁ < t₂ ∧ t₂ < x₀ ∧ x₀ < x₁ := by
    dsimp only [t₁, t₂, x₀]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  set c_min := (1 / t₂) * (x₁ - x₀) * min h₁ 1
  have hc_min_pos : 0 < c_min :=
    mul_pos (mul_pos (one_div_pos.mpr (hT_pos.trans (ht_ord.1.trans ht_ord.2.1)))
      (sub_pos.mpr ht_ord.2.2.2)) (lt_min hh₁ zero_lt_one)
  set A := T ^ 2 / t₁
  have hA_pos : 0 < A := div_pos (sq_pos_of_pos hT_pos) (hT_pos.trans ht_ord.1)
  have hA_lt_t₁ : A < t₁ := by
    dsimp [A]
    rw [div_lt_iff₀ (hT_pos.trans ht_ord.1)]
    nlinarith [ht_ord.1]
  have hft₁_pos : 0 < f t₁ := hf0 ▸ hf_mono (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr (hT_pos.trans ht_ord.1).le) (hT_pos.trans ht_ord.1)
  have hfcmin_pos : 0 < f c_min :=
    hf0 ▸ hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hc_min_pos.le) hc_min_pos
  have ht₂_pos : 0 < t₂ := hT_pos.trans (ht_ord.1.trans ht_ord.2.1)
  set γ := (f t₁ * f c_min / t₂) *
    (t₁ * (deriv f t₁ / f t₁) - A * (deriv f A / f A))
  have hγ_pos : 0 < γ :=
    mul_pos (div_pos (mul_pos hft₁_pos hfcmin_pos) ht₂_pos) (sub_pos.mpr (hf_elast hA_pos hA_lt_t₁))
  have hfT_pos : 0 < f T :=
    hf0 ▸ hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT_pos.le) hT_pos
  have h_fin_M : volume ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) ≠ ⊤ := by
    intro htop
    have hzero : volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) = 0 := by
      simp [Measure.real, htop]
    linarith [sq_pos_of_pos hfT_pos]
  let M_R : ℕ → Set (Fin 2 → ℝ) := fun R ↦ M ∩ orthantCube (R : ℝ) 2
  have hmono : Monotone M_R := fun m n hmn p hp ↦
    ⟨hp.1, mem_orthantCube.mpr fun i ↦
      ⟨(mem_orthantCube.mp hp.2 i).1, (mem_orthantCube.mp hp.2 i).2.trans (Nat.cast_le.mpr hmn)⟩⟩
  have hunion : (⋃ R : ℕ, M_R R) = M := by
    ext p; simp only [mem_iUnion, M_R, mem_inter_iff, mem_orthantCube]
    refine ⟨fun ⟨_, hp, _⟩ ↦ hp, fun hp ↦ ?_⟩
    obtain ⟨R, hR⟩ := exists_nat_ge (max (p 0) (p 1))
    exact ⟨R, hp, fun i ↦ ⟨hM_mono.nonneg hp i, by
      fin_cases i <;> [exact (le_max_left _ _).trans hR; exact (le_max_right _ _).trans hR]⟩⟩
  have hten_vol : Tendsto (fun R : ℕ ↦ volume.real (M_R R)) atTop (𝓝 (volume.real M)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := (volume : Measure (Fin 2 → ℝ))) hmono
    rw [hunion] at ht
    exact (ENNReal.tendsto_toReal hM_vol).comp ht
  have hvol_M_pos : 0 < volume.real M := by
    have hsq := Real.sq_sqrt (MeasureTheory.measureReal_nonneg (μ := volume) (s := M))
    nlinarith [sq_pos_of_pos hT_pos]
  have hev_pos : ∀ᶠ R : ℕ in atTop, 0 < volume.real (M_R R) :=
    hten_vol.eventually (Ioi_mem_nhds hvol_M_pos)
  have hev_R : ∀ᶠ R : ℕ in atTop, max x₁ 1 ≤ (R : ℝ) :=
    eventually_atTop.mpr (let ⟨R₀, hR₀⟩ := exists_nat_ge (max x₁ 1); ⟨R₀, fun R hR ↦
      hR₀.trans (Nat.cast_le.mpr hR)⟩)
  have hev_bound : ∀ᶠ R : ℕ in atTop,
      (f (Real.sqrt (volume.real (M_R R)))) ^ 2 + γ * (t₂ - t₁) ≤ (f T) ^ 2 := by
    filter_upwards [hev_pos, hev_R] with R hR_pos hR_ge
    have hR1 : (1 : ℝ) ≤ R := (le_max_right x₁ 1).trans hR_ge
    have hRx₁ : x₁ ≤ R := (le_max_left x₁ 1).trans hR_ge
    have hMR_closed : IsClosed (M_R R) := hM_closed.inter (isClosed_orthantCube (R : ℝ) 2)
    have hMR_mono : IsOrthantMonotone (M_R R) := hM_mono.inter (isOrthantMonotone_orthantCube _ 2)
    have hMR_sub : M_R R ⊆ orthantBox ![(R : ℝ), (R : ℝ)] := fun p hp ↦
      mem_orthantBox.mpr fun i ↦ by fin_cases i <;> exact mem_orthantCube.mp hp.2 _
    have hMR_vol : volume (M_R R) ≠ ⊤ :=
      ((measure_mono hMR_sub).trans_lt (isCompact_orthantBox _).measure_lt_top).ne
    set T_R := Real.sqrt (volume.real (M_R R))
    have hTR_pos : 0 < T_R := Real.sqrt_pos.mpr hR_pos
    have hTR_le_T : T_R ≤ T := Real.sqrt_le_sqrt (measureReal_mono Set.inter_subset_left hM_vol)
    have hmin_le : ∀ u ∈ Set.Ioc x₀ x₁, min h₁ 1 ≤ heightProfile (M_R R) u := by
      intro u hu
      have hu_pos : 0 < u := (hT_pos.trans (ht_ord.1.trans (ht_ord.2.1.trans ht_ord.2.2.1))).trans
        hu.1
      have hm_pos : 0 < min h₁ 1 := lt_min hh₁ zero_lt_one
      have hle_g : min h₁ 1 ≤ heightProfile M u :=
        (min_le_left _ _).trans (heightProfile_antitoneOn hM_vol hM_mono hu_pos
          (hT_pos.trans hx₁) hu.2)
      have huM : ![u, min h₁ 1] ∈ M :=
        (mem_iff_le_heightProfile_of_pos hM_closed hM_vol hM_mono hu_pos hm_pos).mpr hle_g
      have huC : ![u, min h₁ 1] ∈ orthantCube (R : ℝ) 2 := mem_orthantCube.mpr fun i ↦ by
        fin_cases i
        · exact ⟨hu_pos.le, hu.2.trans hRx₁⟩
        · exact ⟨hm_pos.le, (min_le_right h₁ 1).trans hR1⟩
      exact (mem_iff_le_heightProfile_of_pos hMR_closed hMR_vol hMR_mono hu_pos hm_pos).mp
        ⟨huM, huC⟩
    have hc_ge_cmin : ∀ t ∈ Set.Icc t₁ t₂, c_min ≤ truncExcess (M_R R) t := by
      intro t ht
      have ht_pos : 0 < t := (hT_pos.trans ht_ord.1).trans_le ht.1
      have hint_MR := integrableOn_heightProfile_Ioi hMR_closed hMR_vol hMR_mono
      have hint_ioc : IntegrableOn (heightProfile (M_R R)) (Set.Ioc x₀ x₁) volume :=
        hint_MR.mono_set fun u hu ↦
          (hT_pos.trans (ht_ord.1.trans (ht_ord.2.1.trans ht_ord.2.2.1))).trans hu.1
      have h_int_ge : (x₁ - x₀) * min h₁ 1 ≤ ∫ u in Set.Ioc x₀ x₁, heightProfile (M_R R) u := by
        have h := setIntegral_mono_on (integrableOn_const (by simp)) hint_ioc measurableSet_Ioc
          hmin_le
        simpa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht_ord.2.2.2.le] using h
      have hsub_ioi : Set.Ioc x₀ x₁ ⊆ Set.Ioi t := fun u hu ↦
        (ht.2.trans_lt ht_ord.2.2.1).trans hu.1
      have h_tail_ge : ∫ u in Set.Ioc x₀ x₁, heightProfile (M_R R) u ≤
          ∫ u in Set.Ioi t, heightProfile (M_R R) u :=
        setIntegral_mono_set (hint_MR.mono_set (Set.Ioi_subset_Ioi ht_pos.le))
          (Filter.Eventually.of_forall fun u ↦ heightProfile_nonneg hMR_vol hMR_mono u)
          hsub_ioi.eventuallySubset
      rw [truncExcess_def]
      calc c_min = (1 / t₂) * ((x₁ - x₀) * min h₁ 1) := by dsimp [c_min]; ring
        _ ≤ (1 / t) * ∫ u in Set.Ioi t, heightProfile (M_R R) u :=
          mul_le_mul (one_div_le_one_div_of_le ht_pos ht.2) (h_int_ge.trans h_tail_ge)
            (mul_nonneg (sub_nonneg.mpr ht_ord.2.2.2.le) (lt_min hh₁ zero_lt_one).le)
            (one_div_nonneg.mpr ht_pos.le)
    have hc_t₂ : 0 < truncExcess (M_R R) t₂ :=
      hc_min_pos.trans_le (hc_ge_cmin t₂ ⟨ht_ord.2.1.le, le_rfl⟩)
    have h_step1 : (f T_R) ^ 2 ≤ truncImageArea (M_R R) f t₁ := by
      let K_R := truncSet (M_R R) T_R
      have hKR_closed := isClosed_truncSet hMR_closed hMR_mono hMR_sub T_R
      have hKR_mono := isOrthantMonotone_truncSet hMR_mono hMR_sub hTR_pos.le
      have hKR_sub := truncSet_subset_orthantBox hMR_closed hMR_mono hMR_sub (Nat.cast_nonneg R)
        hTR_pos.le
      have hYR_nn : 0 ≤ (R : ℝ) + (1 / T_R) * volume.real (M_R R) :=
        add_nonneg (Nat.cast_nonneg R)
          (mul_nonneg (one_div_nonneg.mpr hTR_pos.le) MeasureTheory.measureReal_nonneg)
      have hKR_sqrt : Real.sqrt (volume.real K_R) = T_R := by
        rw [volume_real_truncSet_eq hMR_closed hMR_mono hMR_sub (Nat.cast_nonneg R) hTR_pos]
      have h0 := compact_claim_final_two_dim_ineq hKR_closed hKR_mono hKR_sub hYR_nn
        (hKR_sqrt.symm ▸ hTR_pos) hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
      rw [hKR_sqrt, volume_real_image_truncSet_eq hMR_closed hMR_mono hMR_sub (Nat.cast_nonneg R)
        hTR_pos hf0 hf_cont hf_c1 hf_mono] at h0
      have hmono_area := truncImageArea_monoOn hMR_closed hMR_mono hMR_sub (Nat.cast_nonneg R)
        hTR_pos (hTR_le_T.trans (ht_ord.1.trans ht_ord.2.1).le) hc_t₂ hf0 hf_cont hf_c1 hf_mono
        hf_conc hf_elast
      have h2 := hmono_area ⟨le_rfl, hTR_le_T.trans (ht_ord.1.trans ht_ord.2.1).le⟩
        ⟨hTR_le_T.trans ht_ord.1.le, ht_ord.2.1.le⟩ (hTR_le_T.trans ht_ord.1.le)
      exact h0.trans h2
    have h_step2 : truncImageArea (M_R R) f t₁ + γ * (t₂ - t₁) ≤ truncImageArea (M_R R) f t₂ := by
      obtain ⟨K, hK_nn, hLip⟩ := lipschitzOn_truncImageArea hMR_closed hMR_mono hMR_sub
        (Nat.cast_nonneg R) hTR_pos (hTR_le_T.trans (ht_ord.1.trans ht_ord.2.1).le) hc_t₂
        hf0 hf_cont hf_c1 hf_mono hf_conc
      let ψ : ℝ → ℝ := fun t ↦ truncImageArea (M_R R) f t - γ * t
      have hLip_ψ : ∀ x ∈ Set.Icc t₁ t₂, ∀ y ∈ Set.Icc t₁ t₂,
          |ψ y - ψ x| ≤ (K + γ) * |y - x| := fun x hx y hy ↦ by
        have hL := hLip x ⟨hTR_le_T.trans (ht_ord.1.le.trans hx.1), hx.2⟩ y
          ⟨hTR_le_T.trans (ht_ord.1.le.trans hy.1), hy.2⟩
        dsimp [ψ]
        calc |(truncImageArea (M_R R) f y - γ * y) - (truncImageArea (M_R R) f x - γ * x)|
            = |(truncImageArea (M_R R) f y - truncImageArea (M_R R) f x) - γ * (y - x)| := by
              ring_nf
          _ ≤ |truncImageArea (M_R R) f y - truncImageArea (M_R R) f x| + |γ * (y - x)| :=
            abs_sub _ _
          _ ≤ K * |y - x| + γ * |y - x| := by
            rw [abs_mul, abs_of_nonneg hγ_pos.le]; exact add_le_add hL le_rfl
          _ = (K + γ) * |y - x| := by ring
      let C := {t : ℝ | t ∈ Set.Ioi (0 : ℝ) ∧ ¬ ContinuousAt (heightProfile (M_R R)) t}
      have hC := countable_not_continuousAt_heightProfile hMR_vol hMR_mono
      have hmono_ψ := monotoneOn_Icc_of_countable_deriv_nonneg ht_ord.2.1.le (by linarith) hC
        hLip_ψ fun t ht ↦ by
          have ht_mem : t ∈ Set.Ioo T_R t₂ := ⟨hTR_le_T.trans_lt (ht_ord.1.trans ht.1.1), ht.1.2⟩
          have ht_cont : ContinuousAt (heightProfile (M_R R)) t := by
            by_contra hnc
            exact ht.2 ⟨hTR_pos.trans ht_mem.1, hnc⟩
          obtain ⟨d, hd, hd_lb, _⟩ := hasDerivAt_truncImageArea hMR_closed hMR_mono hMR_sub
            (Nat.cast_nonneg R) hTR_pos ht_mem ht_cont hc_t₂ hf0 hf_cont hf_c1 hf_mono hf_conc
            hf_elast
          set y_t := heightProfile (M_R R) t + truncExcess (M_R R) t
          have hy_ge_cmin : c_min ≤ y_t :=
            le_add_of_nonneg_of_le (heightProfile_nonneg hMR_vol hMR_mono t)
              (hc_ge_cmin t ⟨ht.1.1.le, ht.1.2.le⟩)
          have hy_pos : 0 < y_t := hc_min_pos.trans_le hy_ge_cmin
          have hy_le_A : y_t ≤ A := by
            have hmul := mul_truncProfile_self_le_volume_real hMR_closed hMR_vol hMR_mono
              (hTR_pos.trans ht_mem.1)
            have hsq_R : T_R ^ 2 = volume.real (M_R R) :=
              Real.sq_sqrt MeasureTheory.measureReal_nonneg
            have hTR_nn : 0 ≤ T_R := hTR_pos.le
            have hle_T : t * y_t ≤ T ^ 2 := by nlinarith [hTR_le_T, hsq_R, hTR_nn]
            calc y_t ≤ T ^ 2 / t := (le_div_iff₀' (hTR_pos.trans ht_mem.1)).mpr hle_T
              _ ≤ T ^ 2 / t₁ := div_le_div_of_nonneg_left (sq_nonneg T) (hT_pos.trans ht_ord.1)
                ht.1.1.le
          have ht_pos : 0 < t := hTR_pos.trans ht_mem.1
          have hft_ge : f t₁ ≤ f t := hf_mono.monotoneOn
            (mem_Ici.mpr (hT_pos.trans ht_ord.1).le) (mem_Ici.mpr ht_pos.le) ht.1.1.le
          have hfy_ge : f c_min ≤ f y_t := hf_mono.monotoneOn
            (mem_Ici.mpr hc_min_pos.le) (mem_Ici.mpr hy_pos.le) hy_ge_cmin
          have hft_nn : 0 ≤ f t := hft₁_pos.le.trans hft_ge
          have hfy_nn : 0 ≤ f y_t := hfcmin_pos.le.trans hfy_ge
          have helast_t₁ : t₁ * (deriv f t₁ / f t₁) ≤ t * (deriv f t / f t) := by
            rcases eq_or_lt_of_le ht.1.1.le with heqt | hlt
            · rw [heqt]
            · exact (hf_elast (hT_pos.trans ht_ord.1) hlt).le
          have helast_A : y_t * (deriv f y_t / f y_t) ≤ A * (deriv f A / f A) := by
            rcases eq_or_lt_of_le hy_le_A with heqA | hlt
            · rw [heqA]
            · exact (hf_elast hy_pos hlt).le
          have hγ_le_lb : γ ≤ (f t * f y_t / t) *
              (t * (deriv f t / f t) - y_t * (deriv f y_t / f y_t)) :=
            mul_le_mul (div_le_div₀ (mul_nonneg hft_nn hfy_nn)
              (mul_le_mul hft_ge hfy_ge hfcmin_pos.le hft_nn)
              ht_pos ht.1.2.le) (sub_le_sub helast_t₁ helast_A)
              (sub_nonneg.mpr (hf_elast hA_pos hA_lt_t₁).le)
              (div_nonneg (mul_nonneg hft_nn hfy_nn) ht_pos.le)
          have hd_lin : HasDerivAt (fun s : ℝ ↦ γ * s) γ t := by
            simpa using (hasDerivAt_id t).const_mul γ
          have hd_ψ : HasDerivAt ψ (d - γ) t := hd.fun_sub hd_lin
          exact ⟨d - γ, sub_nonneg.mpr (hγ_le_lb.trans hd_lb), hd_ψ⟩
      dsimp [ψ] at hmono_ψ
      linarith
    have h_step3 : truncImageArea (M_R R) f t₂ ≤ (f T) ^ 2 := by
      have hle_MR := truncImageArea_le_volume_real_image hMR_closed hMR_mono hMR_sub
        (Nat.cast_nonneg R) hTR_pos (hTR_le_T.trans (ht_ord.1.trans ht_ord.2.1).le)
        hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
      have hle_M : volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M_R R) ≤
          volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) :=
        measureReal_mono (Set.image_mono Set.inter_subset_left) h_fin_M
      linarith [heq]
    linarith
  have hten_lhs : Tendsto
      (fun R : ℕ ↦ (f (Real.sqrt (volume.real (M_R R)))) ^ 2 + γ * (t₂ - t₁))
      atTop (𝓝 ((f T) ^ 2 + γ * (t₂ - t₁))) := by
    have hsq : Tendsto (fun R : ℕ ↦ Real.sqrt (volume.real (M_R R))) atTop (𝓝 T) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hten_vol
    have hf_t : Tendsto (fun R : ℕ ↦ f (Real.sqrt (volume.real (M_R R)))) atTop (𝓝 (f T)) := by
      refine (hf_cont T (mem_Ici.mpr hT_pos.le)).tendsto.comp ?_
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsq
        (Filter.Eventually.of_forall fun R ↦ mem_Ici.mpr (Real.sqrt_nonneg _))
    exact (hf_t.pow 2).add_const (γ * (t₂ - t₁))
  have hcontr : (f T) ^ 2 + γ * (t₂ - t₁) ≤ (f T) ^ 2 := le_of_tendsto hten_lhs hev_bound
  linarith [mul_pos hγ_pos (sub_pos.mpr ht_ord.2.1)]

/-- If a closed finite-volume orthant-monotone set `M ⊆ [0, ∞)^2` achieves equality in
`claim_final_two_dim_ineq`, then `M` agrees almost everywhere with the square
`orthantCube (Real.sqrt (volume.real M)) 2`. -/
theorem claim_final_two_dim_eq_ae {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x))
    (heq : volume ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) =
      ENNReal.ofReal ((f (Real.sqrt (volume.real M))) ^ 2)) :
    M =ᵐ[volume] orthantCube (Real.sqrt (volume.real M)) 2 := by
  set T := Real.sqrt (volume.real M)
  rcases eq_or_lt_of_le (MeasureTheory.measureReal_nonneg (μ := volume) (s := M)) with h0 | hpos
  · have hM0 : volume M = 0 := (measureReal_eq_zero_iff hM_vol).mp h0.symm
    have hT0 : T = 0 := by simp [T, ← h0]
    have hC0 : volume (orthantCube T 2) = 0 := by rw [hT0, volume_orthantCube le_rfl 2]; simp
    exact (ae_eq_empty.mpr hM0).trans (ae_eq_empty.mpr hC0).symm
  · have hT_pos : 0 < T := Real.sqrt_pos.mpr hpos
    have hreal_eq : volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) = (f T) ^ 2 := by
      rw [Measure.real, heq, ENNReal.toReal_ofReal (sq_nonneg _)]
    by_contra hnot
    have hex_or : 0 < (∫ u in Set.Ioi T, heightProfile M u) ∨
        0 < ∫ u in Set.Ioi T, heightProfile (swapFinTwo '' M) u := by
      by_contra hboth
      push Not at hboth
      have hx0 : ∫ u in Set.Ioi T, heightProfile M u = 0 := le_antisymm hboth.1
        (integral_nonneg fun u ↦ heightProfile_nonneg hM_vol hM_mono u)
      have hS_vol : volume (swapFinTwo '' M) ≠ ⊤ := by rwa [volume_image_swapFinTwo_eq]
      have hy0 : ∫ u in Set.Ioi T, heightProfile (swapFinTwo '' M) u = 0 := le_antisymm hboth.2
        (integral_nonneg fun u ↦ heightProfile_nonneg hS_vol hM_mono.image_swapFinTwo u)
      exact hnot (eq_ae_cube_of_tails_zero hM_closed hM_vol hM_mono hT_pos hx0 hy0)
    rcases hex_or with hx_pos | hy_pos
    · exact eq_contradiction_of_excess_pos hM_closed hM_vol hM_mono hT_pos hx_pos hf0 hf_cont hf_c1
        hf_mono hf_conc hf_elast hreal_eq
    · have hS_vol : volume (swapFinTwo '' M) ≠ ⊤ := by rwa [volume_image_swapFinTwo_eq]
      have hS_real : volume.real (swapFinTwo '' M) = volume.real M :=
        volume_real_image_swapFinTwo_eq M
      have hS_im : volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' (swapFinTwo '' M)) =
          (f (Real.sqrt (volume.real (swapFinTwo '' M)))) ^ 2 := by
        rw [volume_real_image_map_swapFinTwo_eq, hS_real]
        exact hreal_eq
      exact eq_contradiction_of_excess_pos (isClosed_image_swapFinTwo hM_closed) hS_vol
        hM_mono.image_swapFinTwo (hS_real.symm ▸ hT_pos) (hS_real.symm ▸ hy_pos)
        hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast hS_im

end GeneralTwoDim

end Papers.arxiv_1009_2375
