module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2375.TupleFamilies
public import Papers.arxiv_1009_2375.ColexRanks
public import Papers.arxiv_1009_2375.ChooseInv
public import Papers.arxiv_1009_2375.SmoothLovasz
public import Papers.arxiv_1009_2375.OrthantVolume
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Explicit Counterexamples to Source Statement Discrepancies

This module formalizes compiling counterexamples to the five statement discrepancies in Boris
Bukh's *Multidimensional Kruskal–Katona theorem* (`kkmultidim.tex`,
`arXiv:1009.2375v2`), proved entirely under standard Lean axioms.

## Main declarations

- `erratum_superlogconc_reversed`: counterexample to the reversed inequality in
  `\label{superlogconc}` (eq. `(3)`), showing `smoothLovasz 2` has strictly increasing elasticity
  at `y = 1 < 3 = x` (`1 / 3 < 2 / 5`).
- `erratum_bukhLovaszQuad_decreasing_elasticity`: counterexample showing the quadratic extension
  `bukhLovaszQuad 2` from `\label{llfdown}` (eq. `(4)`) has strictly decreasing elasticity on
  `(0, 1)` (`y = 1 / 4 < 3 / 4 = x`).
- `erratum_no_c1_concave_increasing_elasticity`: general impossibility theorem proving no function
  `f` with `f 0 = 0`, `ContDiffOn ℝ 1 f (Set.Ici 0)`, `ConcaveOn ℝ (Set.Icc 0 1) f`,
  `0 < derivWithin f (Set.Ici 0) 0`, and `∀ u ∈ Set.Ioo 0 1, 0 < f u` can have strictly
  increasing elasticity on `(0, 1)`.
- `erratum_lemma_monotone_shadow_extr`: explicit `2`-dimensional `2`-uniform colex-monotone
  family on `Fin 4` refuting `\extr \ind_{r-1}(\partial \mathcal{F}) = KK_r(\extr \ind_r(\F))`
  in Lemma 3 (`\label{lemma_monotone_shadow}`).
- `erratum_claim_final_whisker`: closed orthant-monotone cube-plus-whisker counterexample on `ℝ²`
  refuting strict uniqueness `M = M_0` in Claim 5 (`\label{claim_final}`).
- `erratum_main_theorem_r_eq_one_equality`: diagonal `1`-uniform counterexample refuting the
  equality characterization of Theorem 1 (`\label{main_theorem}`) at `r = 1`.
-/

public section

namespace Papers.arxiv_1009_2375

open Filter Finset MeasureTheory Set Topology
open scoped Topology FinsetFamily ENNReal

/-! ### 1. Discrepancy 1: Reversed elasticity inequality -/

private lemma lovaszEps_two_eq : lovaszEps 2 = 2 / 3 := by
  rw [lovaszEps_def, harmonicSum_def, show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide]
  norm_num

private lemma deriv_smoothLovasz_two_one : deriv (smoothLovasz 2) 1 = 2 / 3 := by
  have hdiff_s : DifferentiableAt ℝ (smoothLovasz 2) 1 :=
    ((contDiffOn_smoothLovasz (by omega : 2 ≤ 2)).differentiableOn one_ne_zero).differentiableAt
      (Ioi_mem_nhds zero_lt_one)
  have hdiff_u : DifferentiableAt ℝ (lovaszUpper 2) 1 :=
    (hasDerivAt_lovaszUpper (by omega : 2 ≤ 2) zero_lt_one).differentiableAt
  have hcongr : derivWithin (smoothLovasz 2) (Set.Ici 1) 1 =
      derivWithin (lovaszUpper 2) (Set.Ici 1) 1 :=
    derivWithin_congr (fun _ hu ↦ smoothLovasz_of_one_le hu) (smoothLovasz_of_one_le le_rfl)
  rw [← hdiff_s.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1), hcongr,
    hdiff_u.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1),
    deriv_lovaszUpper_one (by omega : 2 ≤ 2), lovaszEps_two_eq]
  norm_num

private lemma smoothLovasz_two_three : smoothLovasz 2 3 = 3 := by
  have hch : Ring.choose (3 : ℝ) 2 = 3 := by
    rw [choose_real_eq_prod, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have h := smoothLovasz_choose (r := 2) (by omega) (by norm_num : (2 : ℝ) ≤ 3)
  rw [hch] at h
  rw [h, Ring.choose_one_right]

private lemma deriv_smoothLovasz_two_three : deriv (smoothLovasz 2) 3 = 2 / 5 := by
  have hch : Ring.choose (3 : ℝ) 2 = 3 := by
    rw [choose_real_eq_prod, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have hci : chooseInv 2 3 = 3 := by
    have h := chooseInv_choose (r := 2) (by omega : 1 ≤ 2) (by norm_num : ((2 - 1 : ℕ) : ℝ) ≤ 3)
    rwa [hch] at h
  have hev : smoothLovasz 2 =ᶠ[𝓝 (3 : ℝ)] lovaszUpper 2 := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 3)] with u hu
    exact smoothLovasz_of_one_le hu.le
  have hinv := inv_deriv_lovaszUpper (r := 2) (by omega) (by norm_num : (0 : ℝ) < 3)
  rw [hci] at hinv
  norm_num [Finset.sum_range_one] at hinv
  have hd : deriv (lovaszUpper 2) 3 = 2 / 5 := by
    rw [← inv_inv (deriv (lovaszUpper 2) 3), hinv]
    norm_num
  rw [hev.deriv_eq, hd]

/-- Counterexample showing the elasticity of `smoothLovasz 2` strictly increases between `y = 1`
and `x = 3` (`1 / 3 < 2 / 5`), refuting the reversed elasticity inequality. -/
theorem erratum_superlogconc_reversed :
    let f := smoothLovasz 2
    let y : ℝ := 1
    let x : ℝ := 3
    0 < y ∧ y < x ∧
      y * (deriv f y / f y) = 1 / 3 ∧
      x * (deriv f x / f x) = 2 / 5 ∧
      y * (deriv f y / f y) < x * (deriv f x / f x) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [deriv_smoothLovasz_two_one, smoothLovasz_one (by omega : 2 ≤ 2)]
    norm_num
  · rw [deriv_smoothLovasz_two_three, smoothLovasz_two_three]
    norm_num
  · rw [deriv_smoothLovasz_two_one, smoothLovasz_one (by omega : 2 ≤ 2),
      deriv_smoothLovasz_two_three, smoothLovasz_two_three]
    norm_num

/-! ### 2. Discrepancy 2: Quadratic candidate and general C¹ impossibility -/

/-- Counterexample showing Bukh's quadratic candidate `bukhLovaszQuad 2` has strictly decreasing
elasticity on `(0, 1)`, evaluated at `y = 1 / 4` and `x = 3 / 4`. -/
theorem erratum_bukhLovaszQuad_decreasing_elasticity :
    let y : ℝ := 1 / 4
    let x : ℝ := 3 / 4
    0 < y ∧ y < x ∧ x < 1 ∧
      x * (deriv (bukhLovaszQuad 2) x / bukhLovaszQuad 2 x) <
        y * (deriv (bukhLovaszQuad 2) y / bukhLovaszQuad 2 y) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [deriv_bukhLovaszQuad, bukhLovaszQuad_apply, lovaszEps_two_eq]
  norm_num

/-- No function `f : ℝ → ℝ` vanishing at `0` that is `C¹` on `[0, ∞)`, concave on `[0, 1]`,
strictly positive on `(0, 1)`, and satisfies `0 < derivWithin f (Set.Ici 0) 0` can have strictly
increasing elasticity `u ↦ u * (deriv f u / f u)` on `(0, 1)`. -/
theorem erratum_no_c1_concave_increasing_elasticity (f : ℝ → ℝ)
    (hf0 : f 0 = 0) (hf_c1 : ContDiffOn ℝ 1 f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Icc 0 1) f) (hf'_pos : 0 < derivWithin f (Set.Ici 0) 0)
    (hf_pos : ∀ u ∈ Set.Ioo 0 1, 0 < f u) :
    ¬ StrictMonoOn (fun u ↦ u * (deriv f u / f u)) (Set.Ioo 0 1) := by
  intro hmono
  let E : ℝ → ℝ := fun u ↦ u * (deriv f u / f u)
  have hle_one : ∀ u ∈ Set.Ioo 0 1, E u ≤ 1 := by
    intro u hu
    have hdiff : DifferentiableAt ℝ f u :=
      (hf_c1.differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds hu.1)
    have hslope := hf_conc.deriv_le_slope (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
      ⟨hu.1.le, hu.2.le⟩ hu.1 hdiff
    rw [slope_def_field, hf0, sub_zero, sub_zero] at hslope
    have hfu : 0 < f u := hf_pos u hu
    dsimp only [E]
    calc u * (deriv f u / f u)
        ≤ u * ((f u / u) / f u) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hslope hfu.le) hu.1.le
      _ = 1 := by field_simp [hu.1.ne', hfu.ne']
  have hlt_one : E (1 / 4) < 1 := by
    have h14 : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    have h12 : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    exact (hmono h14 h12 (by norm_num)).trans_le (hle_one (1 / 2) h12)
  have hcd := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hf_c1
  have hderiv_at0 : HasDerivWithinAt f (derivWithin f (Set.Ici 0) 0) (Set.Ici 0) 0 :=
    (hcd.1 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).hasDerivWithinAt
  have htend_slope :
      Tendsto (fun u ↦ f u / u) (𝓝[Set.Ioi 0] 0) (𝓝 (derivWithin f (Set.Ici 0) 0)) := by
    have hts := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv_at0).mono_left
      (nhdsWithin_mono 0 (fun u hu ↦ ⟨hu.le, hu.ne'⟩ : Set.Ioi (0 : ℝ) ⊆ Set.Ici 0 \ {0}))
    refine hts.congr fun u ↦ ?_
    simp [slope_def_field, hf0]
  have htend_deriv :
      Tendsto (deriv f) (𝓝[Set.Ioi 0] 0) (𝓝 (derivWithin f (Set.Ici 0) 0)) := by
    have hcont0 := (hcd.2 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    refine hcont0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hdiff : DifferentiableAt ℝ f u :=
      (hf_c1.differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds hu)
    exact hdiff.hasDerivAt.hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Ici 0).uniqueDiffWithinAt hu.le)
  have htend_E : Tendsto E (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
    have hdiv := htend_deriv.div htend_slope hf'_pos.ne'
    rw [div_self hf'_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu_ne : u ≠ 0 := (mem_Ioi.mp hu).ne'
    simp only [Pi.div_apply, E]
    field_simp [hu_ne]
  have hev_pos : ∀ᶠ u in 𝓝[Set.Ioi (0 : ℝ)] 0, 0 < u := self_mem_nhdsWithin
  have hev_gt : ∀ᶠ u in 𝓝[Set.Ioi (0 : ℝ)] 0, E (1 / 4) < E u :=
    htend_E.eventually (Ioi_mem_nhds hlt_one)
  have hev_lt : ∀ᶠ u in 𝓝[Set.Ioi (0 : ℝ)] 0, u < 1 / 4 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨u, ⟨hu_pos, hu_gt⟩, hu_lt⟩ := ((hev_pos.and hev_gt).and hev_lt).exists
  have hu_mem : u ∈ Set.Ioo 0 1 := ⟨hu_pos, hu_lt.trans (by norm_num)⟩
  have h14_mem : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  exact (hmono hu_mem h14_mem hu_lt).not_gt hu_gt

/-! ### 3. Discrepancy 3: Extreme points under `KK_r` -/

private lemma filter_lt_fin4_two :
    (Finset.univ.filter fun i : Fin 4 ↦ i.val < 2) = {0, 1} := by
  ext x; fin_cases x <;> simp

private lemma filter_lt_fin4_three :
    (Finset.univ.filter fun i : Fin 4 ↦ i.val < 3) = {0, 1, 2} := by
  ext x; fin_cases x <;> simp

private lemma kruskalKatonaNat_four_two_one : kruskalKatonaNat 4 2 1 = 2 := by
  have h1 := colexInitSeg_choose_eq_powersetCard (n := 4) (r := 2) (t := 2) (by omega)
  rw [show Nat.choose 2 2 = 1 by decide, filter_lt_fin4_two] at h1
  have hcard : #({0, 1} : Finset (Fin 4)) = 2 := card_pair (by decide)
  rw [kruskalKatonaNat_def, h1, shadow_powersetCard (by omega) (by omega),
    card_powersetCard, hcard]
  decide

private lemma kruskalKatonaNat_four_two_three : kruskalKatonaNat 4 2 3 = 3 := by
  have h3 := colexInitSeg_choose_eq_powersetCard (n := 4) (r := 2) (t := 3) (by omega)
  rw [show Nat.choose 3 2 = 3 by decide, filter_lt_fin4_three] at h3
  have hcard : #({0, 1, 2} : Finset (Fin 4)) = 3 := by
    rw [card_insert_of_notMem (by simp), card_pair (by decide)]
  rw [kruskalKatonaNat_def, h3, shadow_powersetCard (by omega) (by omega),
    card_powersetCard, hcard]
  decide

private lemma kruskalKatonaNat_four_two_two : kruskalKatonaNat 4 2 2 = 3 := by
  have h01 : ({0, 1} : Finset (Fin 4)) ∈ colexInitSeg 4 2 2 := by
    have h1 := colexInitSeg_choose_eq_powersetCard (n := 4) (r := 2) (t := 2) (by omega)
    rw [show Nat.choose 2 2 = 1 by decide, filter_lt_fin4_two] at h1
    refine colexInitSeg_mono (by omega : 1 ≤ 2) ?_
    rw [h1, mem_powersetCard]
    exact ⟨Finset.Subset.rfl, card_pair (by decide)⟩
  have h02 : ({0, 2} : Finset (Fin 4)) ∈ colexInitSeg 4 2 2 := by
    rw [mem_colexInitSeg]
    refine ⟨card_pair (by decide), ?_⟩
    have hsub : ((univ : Finset (Fin 4)).powersetCard 2).filter
        (fun B ↦ toColex B < toColex ({0, 2} : Finset (Fin 4))) ⊆
          {({0, 1} : Finset (Fin 4))} := by
      intro B hB
      rw [Finset.mem_filter, mem_powersetCard_univ] at hB
      have hlt_all : ∀ x ∈ B, x < (3 : Fin 4) :=
        Colex.forall_lt_mono hB.2.le fun b hb ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl <;> decide
      have h2_not : (2 : Fin 4) ∉ B := by
        intro h2B
        obtain ⟨x, hxB, hx2⟩ := Finset.exists_mem_ne (by rw [hB.1]; omega) (2 : Fin 4)
        have hlt3 := hlt_all x hxB
        have hx01 : x = 0 ∨ x = 1 := by fin_cases x <;> simp_all
        rcases hx01 with rfl | rfl
        · have heq : B = {0, 2} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hxB, Finset.singleton_subset_iff.mpr h2B⟩)
            (by rw [hB.1, card_pair (by decide)])).symm
          exact (heq ▸ hB.2).false
        · have heq : B = {1, 2} := (Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hxB, Finset.singleton_subset_iff.mpr h2B⟩)
            (by rw [hB.1, card_pair (by decide)])).symm
          have hlt12 : toColex ({1, 2} : Finset (Fin 4)) < toColex ({0, 2} : Finset (Fin 4)) :=
            heq ▸ hB.2
          obtain ⟨b, hb, hb_not, h1b⟩ := Colex.toColex_le_toColex.mp hlt12.le
            (by simp : (1 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)))
            (by decide : (1 : Fin 4) ∉ ({0, 2} : Finset (Fin 4)))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with rfl | rfl
          · exact absurd h1b (by decide)
          · exact hb_not (by simp)
      have hsub01 : B ⊆ ({0, 1} : Finset (Fin 4)) := fun x hx ↦ by
        have hlt3 := hlt_all x hx
        have hne2 : x ≠ 2 := fun h ↦ h2_not (h ▸ hx)
        fin_cases x <;> simp_all
      exact Finset.mem_singleton.mpr
        (Finset.eq_of_subset_of_card_le hsub01 (by rw [hB.1, card_pair (by decide)]))
    exact (Finset.card_le_card hsub).trans_lt (by rw [Finset.card_singleton]; omega)
  have hsub : ∂ (colexInitSeg 4 2 2) ⊆ ∂ (colexInitSeg 4 2 3) :=
    shadow_mono (colexInitSeg_mono (by omega : 2 ≤ 3))
  have hsup : ∂ (colexInitSeg 4 2 3) ⊆ ∂ (colexInitSeg 4 2 2) := by
    have h3 := colexInitSeg_choose_eq_powersetCard (n := 4) (r := 2) (t := 3) (by omega)
    rw [show Nat.choose 3 2 = 3 by decide, filter_lt_fin4_three] at h3
    have hcard : #({0, 1, 2} : Finset (Fin 4)) = 3 := by
      rw [card_insert_of_notMem (by simp), card_pair (by decide)]
    rw [h3, shadow_powersetCard (by omega) (by omega)]
    intro A hA
    rw [mem_powersetCard] at hA
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA.2
    have ha := hA.1 (Finset.mem_singleton_self a)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rw [mem_shadow_iff]
    rcases ha with rfl | rfl | rfl
    · exact ⟨{0, 1}, h01, 1, by simp, by ext x; fin_cases x <;> simp⟩
    · exact ⟨{0, 1}, h01, 0, by simp, by ext x; fin_cases x <;> simp⟩
    · exact ⟨{0, 2}, h02, 0, by simp, by ext x; fin_cases x <;> simp⟩
  rw [kruskalKatonaNat_def, Finset.eq_of_subset_of_card_le hsub (Finset.card_le_card hsup),
    ← kruskalKatonaNat_def, kruskalKatonaNat_four_two_three]

private lemma tupleShadow_pi_pair {α : Type*} [DecidableEq α] (A B : Finset (Finset α)) :
    tupleShadow (Fintype.piFinset ![A, B]) = Fintype.piFinset ![∂ A, ∂ B] := by
  ext S'
  rw [mem_tupleShadow_iff, Fintype.mem_piFinset, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_shadow_iff]
  constructor
  · rintro ⟨S, hS, hs⟩
    rw [Fintype.mem_piFinset, Fin.forall_fin_two] at hS
    obtain ⟨x, hx, hS'0⟩ := hs 0
    obtain ⟨y, hy, hS'1⟩ := hs 1
    exact ⟨⟨S 0, hS.1, x, hx, hS'0.symm⟩, ⟨S 1, hS.2, y, hy, hS'1.symm⟩⟩
  · rintro ⟨⟨a, ha, x, hx, ha_eq⟩, ⟨b, hb, y, hy, hb_eq⟩⟩
    refine ⟨![a, b], ?_, fun i ↦ ?_⟩
    · rw [Fintype.mem_piFinset, Fin.forall_fin_two]; exact ⟨ha, hb⟩
    · fin_cases i
      · exact ⟨x, hx, ha_eq.symm⟩
      · exact ⟨y, hy, hb_eq.symm⟩

private lemma tupleShadow_union {α : Type*} [DecidableEq α] {d : ℕ}
    (ℱ₁ ℱ₂ : Finset (Fin d → Finset α)) :
    tupleShadow (ℱ₁ ∪ ℱ₂) = tupleShadow ℱ₁ ∪ tupleShadow ℱ₂ := by
  ext S
  simp only [Finset.mem_union, mem_tupleShadow_iff]
  exact ⟨fun ⟨T, hT, hx⟩ ↦ hT.elim (fun h ↦ Or.inl ⟨T, h, hx⟩) (fun h ↦ Or.inr ⟨T, h, hx⟩),
    fun h ↦ h.elim (fun ⟨T, hT, hx⟩ ↦ ⟨T, Or.inl hT, hx⟩)
      (fun ⟨T, hT, hx⟩ ↦ ⟨T, Or.inr hT, hx⟩)⟩

private lemma piFinset_subset_piFinset_pair {α : Type*}
    {A₁ A₂ B₁ B₂ : Finset α} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    Fintype.piFinset ![A₁, B₁] ⊆ Fintype.piFinset ![A₂, B₂] := by
  intro x hx
  simp only [Fintype.mem_piFinset, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hx ⊢
  exact ⟨hA hx.1, hB hx.2⟩

private lemma exists_mem_colexInitSeg_rank {n r m : ℕ} {k : ℕ+}
    (hm : m ≤ n.choose r) (hk : (k : ℕ) ≤ m) :
    ∃ A ∈ colexInitSeg n r m, colexRankPNat n r A = k := by
  obtain ⟨A, hAs, hr⟩ := exists_colexRankPNat_eq (hk.trans hm)
  exact ⟨A, (colexRankPNat_le_iff_mem_colexInitSeg hAs).mp (hr ▸ hk), hr⟩

private lemma mem_coordSection_pi_union {α : Type*} [DecidableEq α]
    (A₁ B₁ A₂ B₂ : Finset (Finset α)) (i : Fin 2) (S : Fin 2 → Finset α) (X : Finset α) :
    X ∈ coordSection (Fintype.piFinset ![A₁, B₁] ∪ Fintype.piFinset ![A₂, B₂]) i S ↔
      if i = 0 then (X ∈ A₁ ∧ S 1 ∈ B₁) ∨ (X ∈ A₂ ∧ S 1 ∈ B₂)
      else (S 0 ∈ A₁ ∧ X ∈ B₁) ∨ (S 0 ∈ A₂ ∧ X ∈ B₂) := by
  simp only [mem_coordSection, Finset.mem_union, Fintype.mem_piFinset, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases i <;> simp [Function.update_self, Function.update_of_ne]

/-- Counterexample showing that for a colex-monotone `2`-dimensional `2`-uniform family on
`Fin 4`, `pnatExtr (tupleColexRanks 4 1 (tupleShadow ℱ))` need not equal the coordinatewise
`kruskalKatonaPNat 4 2` image of `pnatExtr (tupleColexRanks 4 2 ℱ)`. -/
theorem erratum_lemma_monotone_shadow_extr :
    let ℱ : Finset (Fin 2 → Finset (Fin 4)) :=
      Fintype.piFinset ![colexInitSeg 4 2 3, colexInitSeg 4 2 1] ∪
        Fintype.piFinset ![colexInitSeg 4 2 2, colexInitSeg 4 2 2]
    IsTupleSized ℱ 2 ∧
      IsTupleColexMonotone ℱ 2 ∧
      tupleColexRanks 4 2 ℱ = pnatMclos {![3, 1], ![2, 2]} ∧
      pnatExtr (tupleColexRanks 4 1 (tupleShadow ℱ)) = {![3, 3]} ∧
      (pnatExtr (tupleColexRanks 4 2 ℱ)).image (fun a i ↦ kruskalKatonaPNat 4 2 (a i)) =
        {![3, 2], ![3, 3]} ∧
      #(pnatExtr (tupleColexRanks 4 1 (tupleShadow ℱ))) = 1 ∧
      #((pnatExtr (tupleColexRanks 4 2 ℱ)).image (fun a i ↦ kruskalKatonaPNat 4 2 (a i))) = 2 ∧
      pnatExtr (tupleColexRanks 4 1 (tupleShadow ℱ)) ≠
        (pnatExtr (tupleColexRanks 4 2 ℱ)).image fun a i ↦ kruskalKatonaPNat 4 2 (a i) := by
  intro ℱ
  have hmono : IsTupleColexMonotone ℱ 2 := by
    rw [isTupleColexMonotone_def, Fin.forall_fin_two]
    refine ⟨fun S ↦ ?_, fun S ↦ ?_⟩
    · by_cases h1 : S 1 ∈ colexInitSeg 4 2 1
      · have hsec : coordSection ℱ 0 S = colexInitSeg 4 2 3 := by
          ext A; rw [mem_coordSection_pi_union]; simp only [↓reduceIte]
          exact ⟨fun h ↦ h.elim And.left fun h' ↦ colexInitSeg_mono (by omega) h'.1,
            fun hA ↦ Or.inl ⟨hA, h1⟩⟩
        rw [hsec]; exact isInitSeg_colexInitSeg 4 2 3
      · by_cases h2 : S 1 ∈ colexInitSeg 4 2 2
        · have hsec : coordSection ℱ 0 S = colexInitSeg 4 2 2 := by
            ext A; rw [mem_coordSection_pi_union]; simp only [↓reduceIte]
            exact ⟨fun h ↦ h.elim (fun h' ↦ (h1 h'.2).elim) And.left,
              fun hA ↦ Or.inr ⟨hA, h2⟩⟩
          rw [hsec]; exact isInitSeg_colexInitSeg 4 2 2
        · have hsec : coordSection ℱ 0 S = ∅ := by
            ext A; rw [mem_coordSection_pi_union]
            simp only [↓reduceIte, Finset.notMem_empty]
            exact ⟨fun h ↦ h.elim (fun h' ↦ h1 h'.2) fun h' ↦ h2 h'.2, False.elim⟩
          rw [hsec]; exact Colex.isInitSeg_empty
    · by_cases h2 : S 0 ∈ colexInitSeg 4 2 2
      · have hsec : coordSection ℱ 1 S = colexInitSeg 4 2 2 := by
          ext A; rw [mem_coordSection_pi_union]
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          exact ⟨fun h ↦ h.elim (fun h' ↦ colexInitSeg_mono (by omega) h'.2) And.right,
            fun hA ↦ Or.inr ⟨h2, hA⟩⟩
        rw [hsec]; exact isInitSeg_colexInitSeg 4 2 2
      · by_cases h3 : S 0 ∈ colexInitSeg 4 2 3
        · have hsec : coordSection ℱ 1 S = colexInitSeg 4 2 1 := by
            ext A; rw [mem_coordSection_pi_union]
            simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
            exact ⟨fun h ↦ h.elim And.right fun h' ↦ (h2 h'.1).elim,
              fun hA ↦ Or.inl ⟨h3, hA⟩⟩
          rw [hsec]; exact isInitSeg_colexInitSeg 4 2 1
        · have hsec : coordSection ℱ 1 S = ∅ := by
            ext A; rw [mem_coordSection_pi_union]
            simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Finset.notMem_empty]
            exact ⟨fun h ↦ h.elim (fun h' ↦ h3 h'.1) fun h' ↦ h2 h'.1, False.elim⟩
          rw [hsec]; exact Colex.isInitSeg_empty
  have hsized : IsTupleSized ℱ 2 := hmono.sized
  have hranks2 : tupleColexRanks 4 2 ℱ = pnatMclos {![3, 1], ![2, 2]} := by
    ext a
    simp only [mem_tupleColexRanks, mem_pnatMclos, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨S, hS, rfl⟩
      simp only [ℱ, Finset.mem_union, Fintype.mem_piFinset, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hS
      rcases hS with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · refine ⟨![3, 1], Or.inl rfl, fun i ↦ ?_⟩
        fin_cases i
        · exact (colexRankPNat_le_iff_mem_colexInitSeg (sized_colexInitSeg 4 2 3 h0)).mpr h0
        · exact (colexRankPNat_le_iff_mem_colexInitSeg (sized_colexInitSeg 4 2 1 h1)).mpr h1
      · refine ⟨![2, 2], Or.inr rfl, fun i ↦ ?_⟩
        fin_cases i
        · exact (colexRankPNat_le_iff_mem_colexInitSeg (sized_colexInitSeg 4 2 2 h0)).mpr h0
        · exact (colexRankPNat_le_iff_mem_colexInitSeg (sized_colexInitSeg 4 2 2 h1)).mpr h1
    · rintro ⟨y, rfl | rfl, hay⟩
      · obtain ⟨A0, hA0, hr0⟩ := exists_mem_colexInitSeg_rank (by decide : 3 ≤ Nat.choose 4 2)
          (hay 0)
        obtain ⟨A1, hA1, hr1⟩ := exists_mem_colexInitSeg_rank (by decide : 1 ≤ Nat.choose 4 2)
          (hay 1)
        refine ⟨![A0, A1], Finset.mem_union.mpr (Or.inl ?_), funext fun i ↦ ?_⟩
        · rw [Fintype.mem_piFinset, Fin.forall_fin_two]; exact ⟨hA0, hA1⟩
        · fin_cases i <;> simp [hr0, hr1]
      · obtain ⟨A0, hA0, hr0⟩ := exists_mem_colexInitSeg_rank (by decide : 2 ≤ Nat.choose 4 2)
          (hay 0)
        obtain ⟨A1, hA1, hr1⟩ := exists_mem_colexInitSeg_rank (by decide : 2 ≤ Nat.choose 4 2)
          (hay 1)
        refine ⟨![A0, A1], Finset.mem_union.mpr (Or.inr ?_), funext fun i ↦ ?_⟩
        · rw [Fintype.mem_piFinset, Fin.forall_fin_two]; exact ⟨hA0, hA1⟩
        · fin_cases i <;> simp [hr0, hr1]
  have hextr2 : pnatExtr (tupleColexRanks 4 2 ℱ) = {![3, 1], ![2, 2]} := by
    rw [hranks2]
    ext a
    simp only [mem_pnatExtr, mem_pnatMclos, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨y, rfl | rfl, hay⟩, hmax⟩
      · exact Or.inl (hmax ![3, 1] ⟨![3, 1], Or.inl rfl, le_rfl⟩ hay).symm
      · exact Or.inr (hmax ![2, 2] ⟨![2, 2], Or.inr rfl, le_rfl⟩ hay).symm
    · rintro (rfl | rfl)
      · refine ⟨⟨![3, 1], Or.inl rfl, le_rfl⟩, ?_⟩
        rintro y ⟨z, rfl | rfl, hyz⟩ hle
        · exact le_antisymm hyz hle
        · exfalso; have h0 := hle 0; have h0' := hyz 0; exact absurd (h0.trans h0') (by decide)
      · refine ⟨⟨![2, 2], Or.inr rfl, le_rfl⟩, ?_⟩
        rintro y ⟨z, rfl | rfl, hyz⟩ hle
        · exfalso; have h1 := hle 1; have h1' := hyz 1; exact absurd (h1.trans h1') (by decide)
        · exact le_antisymm hyz hle
  have hk1 : kruskalKatonaPNat 4 2 1 = 2 := PNat.coe_inj.mp
    (by rw [kruskalKatonaPNat_coe (by omega) (by omega)]; exact kruskalKatonaNat_four_two_one)
  have hk2 : kruskalKatonaPNat 4 2 2 = 3 := PNat.coe_inj.mp
    (by rw [kruskalKatonaPNat_coe (by omega) (by omega)]; exact kruskalKatonaNat_four_two_two)
  have hk3 : kruskalKatonaPNat 4 2 3 = 3 := PNat.coe_inj.mp
    (by rw [kruskalKatonaPNat_coe (by omega) (by omega)]; exact kruskalKatonaNat_four_two_three)
  have himg : (pnatExtr (tupleColexRanks 4 2 ℱ)).image (fun a i ↦ kruskalKatonaPNat 4 2 (a i)) =
      {![3, 2], ![3, 3]} := by
    rw [hextr2]
    ext b
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩
      · left; ext i; fin_cases i <;> simp [hk3, hk1]
      · right; ext i; fin_cases i <;> simp [hk2]
    · rintro (rfl | rfl)
      · exact ⟨![3, 1], Or.inl rfl, funext fun i ↦ by fin_cases i <;> simp [hk3, hk1]⟩
      · exact ⟨![2, 2], Or.inr rfl, funext fun i ↦ by fin_cases i <;> simp [hk2]⟩
  have hshadow : tupleShadow ℱ =
      Fintype.piFinset ![colexInitSeg 4 1 3, colexInitSeg 4 1 3] := by
    dsimp only [ℱ]
    rw [tupleShadow_union, tupleShadow_pi_pair, tupleShadow_pi_pair,
      shadow_colexInitSeg_eq (by omega : 1 ≤ 2),
      shadow_colexInitSeg_eq (by omega : 1 ≤ 2),
      shadow_colexInitSeg_eq (by omega : 1 ≤ 2),
      kruskalKatonaNat_four_two_one, kruskalKatonaNat_four_two_two,
      kruskalKatonaNat_four_two_three]
    exact Finset.union_eq_right.mpr
      (piFinset_subset_piFinset_pair Finset.Subset.rfl (colexInitSeg_mono (by omega : 2 ≤ 3)))
  have hranks1 : tupleColexRanks 4 1 (tupleShadow ℱ) = pnatMclos {![3, 3]} := by
    rw [hshadow]
    ext a
    simp only [mem_tupleColexRanks, mem_pnatMclos, Finset.mem_singleton, Fintype.mem_piFinset,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨S, ⟨h0, h1⟩, rfl⟩
      refine ⟨![3, 3], rfl, fun i ↦ ?_⟩
      fin_cases i
      · exact (colexRankPNat_le_iff_mem_colexInitSeg (sized_colexInitSeg 4 1 3 h0)).mpr h0
      · exact (colexRankPNat_le_iff_mem_colexInitSeg (sized_colexInitSeg 4 1 3 h1)).mpr h1
    · rintro ⟨y, rfl, hay⟩
      obtain ⟨A0, hA0, hr0⟩ := exists_mem_colexInitSeg_rank (by decide : 3 ≤ Nat.choose 4 1) (hay 0)
      obtain ⟨A1, hA1, hr1⟩ := exists_mem_colexInitSeg_rank (by decide : 3 ≤ Nat.choose 4 1) (hay 1)
      refine ⟨![A0, A1], ⟨hA0, hA1⟩, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [hr0, hr1]
  have hextr1 : pnatExtr (tupleColexRanks 4 1 (tupleShadow ℱ)) = {![3, 3]} := by
    rw [hranks1]
    ext a
    simp only [mem_pnatExtr, mem_pnatMclos, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨y, rfl, hay⟩, hmax⟩
      exact (hmax ![3, 3] ⟨![3, 3], rfl, le_rfl⟩ hay).symm
    · rintro rfl
      refine ⟨⟨![3, 3], rfl, le_rfl⟩, ?_⟩
      rintro y ⟨z, rfl, hyz⟩ hle
      exact le_antisymm hyz hle
  have hcard1 : #(pnatExtr (tupleColexRanks 4 1 (tupleShadow ℱ))) = 1 := by
    rw [hextr1, Finset.card_singleton]
  have hcard2 : #((pnatExtr (tupleColexRanks 4 2 ℱ)).image
      (fun a i ↦ kruskalKatonaPNat 4 2 (a i))) = 2 := by
    rw [himg, Finset.card_pair]
    intro h
    have h1 := congrArg (fun x ↦ x 1) h
    simp at h1
  have hne : pnatExtr (tupleColexRanks 4 1 (tupleShadow ℱ)) ≠
      (pnatExtr (tupleColexRanks 4 2 ℱ)).image fun a i ↦ kruskalKatonaPNat 4 2 (a i) := by
    intro h
    have hc := congrArg Finset.card h
    omega
  exact ⟨hsized, hmono, hranks2, hextr1, himg, hcard1, hcard2, hne⟩

/-! ### 4. Discrepancy 4: Whisker counterexample to unregularized uniqueness -/

/-- Counterexample showing `[0, 1]^2 ∪ ([0, 2] × {0})` is closed, orthant-monotone, has finite
area `1`, and achieves the same `smoothLovasz 2`-image area as `orthantCube 1 2` while differing
from `orthantCube 1 2`. -/
theorem erratum_claim_final_whisker :
    let f := smoothLovasz 2
    let M : Set (Fin 2 → ℝ) :=
      orthantCube 1 2 ∪ {p : Fin 2 → ℝ | 0 ≤ p 0 ∧ p 0 ≤ 2 ∧ p 1 = 0}
    IsClosed M ∧
      IsOrthantMonotone M ∧
      volume M ≠ ⊤ ∧
      volume.real M = 1 ∧
      volume ((fun p i ↦ f (p i)) '' M) = volume ((fun p i ↦ f (p i)) '' orthantCube 1 2) ∧
      M ≠ orthantCube 1 2 := by
  intro f M
  let W : Set (Fin 2 → ℝ) := {p : Fin 2 → ℝ | 0 ≤ p 0 ∧ p 0 ≤ 2 ∧ p 1 = 0}
  have hW_closed : IsClosed W := by
    have h0 : W = ((fun p : Fin 2 → ℝ ↦ p 0) ⁻¹' Set.Icc 0 2) ∩
        ((fun p : Fin 2 → ℝ ↦ p 1) ⁻¹' {0}) := by
      ext p; simp [W, and_assoc]
    rw [h0]
    exact (isClosed_Icc.preimage (continuous_apply 0)).inter
      (isClosed_singleton.preimage (continuous_apply 1))
  have hM_closed : IsClosed M := (isClosed_orthantCube 1 2).union hW_closed
  have hW_mono : IsOrthantMonotone W := by
    rw [isOrthantMonotone_iff]
    refine ⟨fun p hp i ↦ ?_, fun x y hy hx0 hxy ↦ ?_⟩
    · fin_cases i
      · exact hp.1
      · exact hp.2.2.ge
    · exact ⟨hx0 0, (hxy 0).trans hy.2.1, le_antisymm ((hxy 1).trans hy.2.2.le) (hx0 1)⟩
  have hM_mono : IsOrthantMonotone M := (isOrthantMonotone_orthantCube 1 2).union hW_mono
  have hW_zero : volume W = 0 := by
    have hsub : W ⊆ W \ posOrthant 2 := fun p hp ↦
      ⟨hp, fun hpos ↦ (mem_posOrthant.mp hpos 1).ne' hp.2.2⟩
    exact measure_mono_null hsub (volume_sdiff_posOrthant_eq_zero fun p hp i ↦ hW_mono.nonneg hp i)
  have hM_vol : volume M = 1 := by
    have hle : volume M ≤ volume (orthantCube 1 2) + volume W := measure_union_le _ _
    have hge : volume (orthantCube 1 2) ≤ volume M := measure_mono Set.subset_union_left
    have hcube : volume (orthantCube 1 2) = 1 := by
      rw [volume_orthantCube zero_le_one 2]; simp
    rw [hW_zero, add_zero, hcube] at hle
    rw [hcube] at hge
    exact le_antisymm hle hge
  have hM_ne_top : volume M ≠ ⊤ := by rw [hM_vol]; exact ENNReal.one_ne_top
  have hM_real : volume.real M = 1 := by simp [Measure.real, hM_vol]
  have hFW_zero : volume ((fun p i ↦ f (p i)) '' W) = 0 := by
    let FW := (fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' W
    have hnonneg : ∀ q ∈ FW, ∀ i : Fin 2, 0 ≤ q i := by
      rintro q ⟨p, _, rfl⟩ i
      exact smoothLovasz_nonneg (by omega : 2 ≤ 2) (p i)
    have hsub : FW ⊆ FW \ posOrthant 2 := by
      rintro q ⟨p, hp, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, fun hpos ↦ ?_⟩
      have h1 : 0 < f (p 1) := mem_posOrthant.mp hpos 1
      rw [hp.2.2] at h1
      simp [f, smoothLovasz_zero] at h1
    exact measure_mono_null hsub (volume_sdiff_posOrthant_eq_zero hnonneg)
  have hFM_eq : volume ((fun p i ↦ f (p i)) '' M) =
      volume ((fun p i ↦ f (p i)) '' orthantCube 1 2) := by
    have hunion : (fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M =
        ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' orthantCube 1 2) ∪
          ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' W) :=
      Set.image_union _ _ _
    have hle : volume ((fun p i ↦ f (p i)) '' M) ≤
        volume ((fun p i ↦ f (p i)) '' orthantCube 1 2) +
          volume ((fun p i ↦ f (p i)) '' W) := hunion ▸ measure_union_le _ _
    rw [hFW_zero, add_zero] at hle
    exact le_antisymm hle (measure_mono (Set.image_mono Set.subset_union_left))
  have hM_ne : M ≠ orthantCube 1 2 := by
    intro h
    have hp : (![2, 0] : Fin 2 → ℝ) ∈ M := Or.inr ⟨by norm_num, by norm_num, rfl⟩
    rw [h, mem_orthantCube] at hp
    have h0 := (hp 0).2
    norm_num at h0
  exact ⟨hM_closed, hM_mono, hM_ne_top, hM_real, hFM_eq, hM_ne⟩

/-! ### 5. Discrepancy 5: Non-product equality at `r = 1` -/

/-- Counterexample showing the diagonal `1`-uniform family
`{![{0}, {0}], ![{1}, {1}], ![{2}, {2}], ![{3}, {3}]}` achieves `(#ℱ : ℝ) = (choose 2 1) ^ 2`
and `(#(tupleShadow ℱ) : ℝ) = (choose 2 0) ^ 2` without being a product powerset
`tuplePowersetCard 1 Y`. -/
theorem erratum_main_theorem_r_eq_one_equality :
    let ℱ : Finset (Fin 2 → Finset (Fin 4)) :=
      {![{0}, {0}], ![{1}, {1}], ![{2}, {2}], ![{3}, {3}]}
    IsTupleSized ℱ 1 ∧
      (#ℱ : ℝ) = (Ring.choose (2 : ℝ) 1) ^ 2 ∧
      (#(tupleShadow ℱ) : ℝ) = (Ring.choose (2 : ℝ) 0) ^ 2 ∧
      ¬ ∃ Y : Fin 2 → Finset (Fin 4), ℱ = tuplePowersetCard 1 Y := by
  intro ℱ
  have hsized : IsTupleSized ℱ 1 := by
    rw [isTupleSized_iff]
    intro S hS i
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl | rfl | rfl <;> fin_cases i <;> simp
  have hcard : (#ℱ : ℝ) = (Ring.choose (2 : ℝ) 1) ^ 2 := by
    have h4 : #ℱ = 4 := by decide
    rw [h4, Ring.choose_one_right]
    norm_num
  have hshadow_eq : tupleShadow ℱ = {![∅, ∅]} := by
    ext S'
    rw [mem_tupleShadow_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨S, hS, hx⟩
      ext i j
      fin_cases i
      · obtain ⟨x, hxmem, hS'0⟩ := hx 0
        have hcard1 : #(S 0) = 1 := isTupleSized_iff.mp hsized hS 0
        have hcard0 : #(S' 0) = 0 := by rw [hS'0, card_erase_of_mem hxmem, hcard1]
        simp [card_eq_zero.mp hcard0]
      · obtain ⟨x, hxmem, hS'1⟩ := hx 1
        have hcard1 : #(S 1) = 1 := isTupleSized_iff.mp hsized hS 1
        have hcard0 : #(S' 1) = 0 := by rw [hS'1, card_erase_of_mem hxmem, hcard1]
        simp [card_eq_zero.mp hcard0]
    · rintro rfl
      refine ⟨![{0}, {0}], by simp [ℱ], fun i ↦ ?_⟩
      fin_cases i <;> exact ⟨0, by simp, by simp⟩
  have hshadow_card : (#(tupleShadow ℱ) : ℝ) = (Ring.choose (2 : ℝ) 0) ^ 2 := by
    rw [hshadow_eq, Finset.card_singleton, Ring.choose_zero_right]
    norm_num
  have hnot_prod : ¬ ∃ Y : Fin 2 → Finset (Fin 4), ℱ = tuplePowersetCard 1 Y := by
    rintro ⟨Y, hY⟩
    have h00 : (![{0}, {0}] : Fin 2 → Finset (Fin 4)) ∈ tuplePowersetCard 1 Y := by
      rw [← hY]; simp [ℱ]
    have h11 : (![{1}, {1}] : Fin 2 → Finset (Fin 4)) ∈ tuplePowersetCard 1 Y := by
      rw [← hY]; simp [ℱ]
    have h01 : (![{0}, {1}] : Fin 2 → Finset (Fin 4)) ∈ tuplePowersetCard 1 Y := by
      rw [mem_tuplePowersetCard]
      intro i
      fin_cases i
      · exact mem_tuplePowersetCard.mp h00 0
      · exact mem_tuplePowersetCard.mp h11 1
    rw [← hY] at h01
    exact absurd h01 (by decide)
  exact ⟨hsized, hcard, hshadow_card, hnot_prod⟩

end Papers.arxiv_1009_2375
