module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aaron Bailey, "Sampling and
   Recovery of Multidimensional Bandlimited Functions via Frames", arXiv:1009.2043,
   https://arxiv.org/abs/1009.2043. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PaleyWienerConvex
public import Papers.arxiv_1009_2043.Preliminaries

/-!
# Section 3 (Part 1): Domain Geometry, Schwartz Bump Existence, and Dilation Scaling

Formalizes the geometric and functional-analytic ingredients of Section 3 (`\label{S:2}`, lines
232–396) of Benjamin Aaron Bailey, *Sampling and Recovery of Multidimensional Bandlimited Functions
via Frames*, `arXiv:1009.2043`, under standard Lean axioms.

## Main declarations

* Star-shapedness, radial domain characterization (Proposition 3.2), and smooth Schwartz bump
  existence:
  `Papers.«arxiv-1009.2043».starConvex_zero_of_subset_interior_smul`,
  `Papers.«arxiv-1009.2043».compact_subset_interior_smul_iff_exists_radial_profile`,
  `Papers.«arxiv-1009.2043».not_compact_subset_interior_smul_iff_finZero`,
  `Papers.«arxiv-1009.2043».exists_schwartz_baileyFourierInv_bump`.
* Paley–Wiener Schwartz embedding, translation, and isotropic frame dilation:
  `Papers.«arxiv-1009.2043».schwartzToPW`,
  `Papers.«arxiv-1009.2043».translatePW`,
  `Papers.«arxiv-1009.2043».isHilbertFrame_expRestrictLp_smul`,
  `Papers.«arxiv-1009.2043».inner_dualFamily_expRestrictLp_smul`.

## Source correspondence

From `main.tex`, Section 3 (`\label{S:2}`, lines 232–396):

* Existence of smooth rapid-decay bump `g` via smooth Urysohn lemma (lines 242–245):
  `starConvex_zero_of_subset_interior_smul`, `exists_schwartz_baileyFourierInv_bump`.
* Dilation invariance and dual-frame Gram entry rescaling in Theorem 3.1 (lines 254, 301–329):
  `isHilbertFrame_expRestrictLp_smul`, `inner_dualFamily_expRestrictLp_smul`.
* Proposition 3.2 (radial stretching characterization, lines 392–396):
  `compact_subset_interior_smul_iff_exists_radial_profile` and the `d = 0` counterexample
  `not_compact_subset_interior_smul_iff_finZero`.

## Formalization Notes

* Section 3, Proposition 3.2 (lines 392–396 of `arXiv:1009.2043v1`) states the radial profile
  characterization without `0 < d`; at `d = 0` with `E = {0}`, condition (1) holds while `S^{-1}`
  is empty so (2) fails (`not_compact_subset_interior_smul_iff_finZero`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace
  Pointwise RealInnerProductSpace SchwartzMap lp

namespace Papers.arxiv_1009_2043

/-! ### 1. Star-Shaped Domains, Radial Characterization, and Schwartz Bump Existence -/

section DomainGeometryAndBump

variable {d : ℕ}

/-- If `0 ∈ E` and `E ⊆ interior (μ • E)` for all `μ > 1`, then `E` is star-convex at `0`. -/
theorem starConvex_zero_of_subset_interior_smul {E : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ E)
    (hsub : ∀ μ : ℝ, 1 < μ → E ⊆ interior (μ • E)) :
    StarConvex ℝ (0 : EuclideanSpace ℝ (Fin d)) E := by
  intro x hx a b ha hb hab
  rw [smul_zero, zero_add]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simpa using h0
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hx
  have hb_lt_one : b < 1 := by linarith
  have hμ_gt : 1 < b⁻¹ := (one_lt_inv₀ hb_pos).mpr hb_lt_one
  have hx_mem : x ∈ b⁻¹ • E := interior_subset (hsub b⁻¹ hμ_gt hx)
  obtain ⟨y, hy, hyx⟩ := Set.mem_smul_set.mp hx_mem
  have hbx : b • x = y := by
    rw [← hyx, smul_smul, mul_inv_cancel₀ hb_pos.ne', one_smul]
  rwa [hbx]

/-- Monotonicity of positive dilations `r₁ • E ⊆ r₂ • E` for sets star-convex at `0`. -/
theorem smul_subset_smul_of_starConvex_zero {E : Set (EuclideanSpace ℝ (Fin d))}
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin d)) E)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    r₁ • E ⊆ r₂ • E := by
  rcases eq_or_lt_of_le (hr₁.trans hr) with rfl | hr₂_pos
  · have hr₁_zero : r₁ = 0 := le_antisymm hr hr₁
    subst hr₁_zero
    exact Subset.rfl
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨(r₂⁻¹ * r₁) • x, ?_, ?_⟩
  · have h_nonneg : 0 ≤ r₂⁻¹ * r₁ := mul_nonneg (inv_nonneg.mpr hr₂_pos.le) hr₁
    have h_le_one : r₂⁻¹ * r₁ ≤ 1 := by
      rw [inv_mul_le_iff₀ hr₂_pos]
      simpa using hr
    simpa using hstar hx (sub_nonneg.mpr h_le_one) h_nonneg (sub_add_cancel 1 (r₂⁻¹ * r₁))
  · dsimp only
    rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hr₂_pos.ne', one_mul]

/-- If `0 ∈ E`, `E ⊆ interior (μ • E)` for all `μ > 1`, `1 < lam₀`, and `lam₀ ≤ r`, then
`E ⊆ interior (r • E)`. -/
theorem subset_interior_smul_of_ge {E : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ E)
    (hsub : ∀ μ : ℝ, 1 < μ → E ⊆ interior (μ • E))
    {lam₀ r : ℝ} (hlam₀ : 1 < lam₀) (hr : lam₀ ≤ r) :
    E ⊆ interior (r • E) :=
  (hsub lam₀ hlam₀).trans <| interior_mono <|
    smul_subset_smul_of_starConvex_zero
      (starConvex_zero_of_subset_interior_smul h0 hsub) (zero_lt_one.trans hlam₀).le hr

private lemma unitVec_mem_sphere {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- **Proposition 3.2 (`main.tex:392–396`)**: for `0 < d` and compact `0 ∈ E ⊆ ℝ^d`,
`E ⊆ interior (μ • E)` for all `μ > 1` if and only if `E` is the radial image of `[0, 1] × S^{d-1}`
under a continuous strictly positive radial profile `φ : S^{d-1} → (0, ∞)`. -/
theorem compact_subset_interior_smul_iff_exists_radial_profile {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ E) :
    (∀ μ : ℝ, 1 < μ → E ⊆ interior (μ • E)) ↔
      ∃ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ,
        Continuous φ ∧ (∀ y, 0 < φ y) ∧
        E = {x | ∃ (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : ℝ),
          r ∈ Set.Icc (0 : ℝ) 1 ∧ x = (r * φ y) • y.1} := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    refine ⟨⟨e₀, ?_⟩⟩
    rw [mem_sphere_zero_iff_norm]
    simp [e₀]
  constructor
  · intro hsub
    have hstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin d)) E :=
      starConvex_zero_of_subset_interior_smul h0 hsub
    have h0_int2 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior ((2 : ℝ) • E) :=
      hsub 2 one_lt_two h0
    have h0_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior E := by
      obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ :=
        Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int2)
      refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ₀ / 2, half_pos hδ₀_pos, ?_⟩)
      intro x hx
      have h2x : (2 : ℝ) • x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ₀ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two]
        rw [Metric.mem_ball, dist_zero_right] at hx
        linarith
      obtain ⟨z, hzE, hz2⟩ := Set.mem_smul_set.mp (hδ₀_ball h2x)
      have hzx : z = x := by
        have h := congrArg ((2 : ℝ)⁻¹ • ·) hz2
        simpa [smul_smul] using h
      rwa [← hzx]
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
    obtain ⟨R₀, hE_bdd⟩ := hE.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    let R : ℝ := max R₀ 1
    have hR_pos : 0 < R := by positivity
    let raySet (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Set ℝ :=
      {r : ℝ | 0 ≤ r ∧ r • y.1 ∈ E}
    have hray_bdd : ∀ y, BddAbove (raySet y) := fun y ↦ ⟨R, by
      rintro r ⟨hr0, hrE⟩
      have hmem := hE_bdd hrE
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr0,
        mem_sphere_zero_iff_norm.mp y.2, mul_one] at hmem
      exact hmem.trans (le_max_left R₀ 1)⟩
    have hray_closed : ∀ y, IsClosed (raySet y) := fun y ↦
      isClosed_Ici.inter (hE.isClosed.preimage (continuous_id.smul continuous_const))
    have hray_nonempty : ∀ y, (raySet y).Nonempty := fun y ↦ ⟨0, le_rfl, by simpa using h0⟩
    let φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ := fun y ↦ sSup (raySet y)
    have hφ_pos : ∀ y, 0 < φ y := fun y ↦ by
      have hhalf : r₀ / 2 ∈ raySet y := by
        refine ⟨by positivity, hr₀_ball ?_⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          mem_sphere_zero_iff_norm.mp y.2, mul_one]
        linarith
      exact lt_of_lt_of_le (by positivity) (le_csSup (hray_bdd y) hhalf)
    have hφ_mem : ∀ y, φ y • y.1 ∈ E := fun y ↦
      ((hray_closed y).csSup_mem (hray_nonempty y) (hray_bdd y)).2
    have hφ_cont : Continuous φ := by
      rw [Metric.continuous_iff]
      intro y₀ ε hε
      have hε_low : 0 < min (ε / 2) (φ y₀ / 2) := lt_min (half_pos hε) (half_pos (hφ_pos y₀))
      have h_lt : φ y₀ - min (ε / 2) (φ y₀ / 2) < φ y₀ := by linarith
      let μ : ℝ := φ y₀ / (φ y₀ - min (ε / 2) (φ y₀ / 2))
      have hden_pos : 0 < φ y₀ - min (ε / 2) (φ y₀ / 2) := by
        linarith [min_le_right (ε / 2) (φ y₀ / 2)]
      have hμ_gt : 1 < μ := (one_lt_div hden_pos).mpr h_lt
      have hpt_int : φ y₀ • y₀.1 ∈ interior (μ • E) := hsub μ hμ_gt (hφ_mem y₀)
      obtain ⟨δ₁, hδ₁_pos, hball₁⟩ :=
        Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hpt_int)
      have h_upper : ∀ᶠ y in 𝓝 y₀, φ y < φ y₀ + ε := by
        by_contra hnot
        rw [Filter.not_eventually] at hnot
        have hex : ∀ n : ℕ, ∃ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            dist y y₀ < 1 / ((n : ℝ) + 1) ∧ ¬ (φ y < φ y₀ + ε) := fun n ↦
          ((hnot.and_eventually
            (Metric.ball_mem_nhds y₀ (by positivity : (0 : ℝ) < 1 / (n + 1)))).exists).imp
            fun y hy ↦ ⟨hy.2, hy.1⟩
        choose u hu_dist hu_ge using hex
        have hu_tendsto : Tendsto u atTop (𝓝 y₀) := by
          rw [Metric.tendsto_atTop]
          intro η hη
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
          refine ⟨N, fun n hn ↦ (hu_dist n).trans_le (hN.le.trans' ?_)⟩
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        have hray_in : ∀ n : ℕ, (φ y₀ + ε) • (u n).1 ∈ E := fun n ↦ by
          have hle : φ y₀ + ε ≤ φ (u n) := not_lt.mp (hu_ge n)
          have hpos' : 0 < φ y₀ + ε := by linarith [hφ_pos y₀]
          have hratio_nonneg : 0 ≤ (φ y₀ + ε) / φ (u n) := div_nonneg hpos'.le (hφ_pos (u n)).le
          have hratio_le : (φ y₀ + ε) / φ (u n) ≤ 1 := (div_le_one (hφ_pos (u n))).mpr hle
          have hsc := hstar (hφ_mem (u n)) (sub_nonneg.mpr hratio_le) hratio_nonneg
            (sub_add_cancel 1 ((φ y₀ + ε) / φ (u n)))
          simpa [smul_smul, div_mul_cancel₀ _ (hφ_pos (u n)).ne'] using hsc
        have hcont_smul : Continuous
            (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ (φ y₀ + ε) • y.1) :=
          continuous_subtype_val.const_smul (φ y₀ + ε)
        have hlim_pt : Tendsto (fun n ↦ (φ y₀ + ε) • (u n).1) atTop (𝓝 ((φ y₀ + ε) • y₀.1)) :=
          (hcont_smul.tendsto y₀).comp hu_tendsto
        have hmem_lim : (φ y₀ + ε) • y₀.1 ∈ E :=
          hE.isClosed.mem_of_tendsto hlim_pt (Eventually.of_forall hray_in)
        have hle_sup : φ y₀ + ε ≤ φ y₀ :=
          le_csSup (hray_bdd y₀) ⟨by linarith [hφ_pos y₀], hmem_lim⟩
        linarith
      obtain ⟨δ₂, hδ₂_pos, hball₂⟩ := Metric.mem_nhds_iff.mp h_upper
      refine ⟨min (δ₁ / φ y₀) δ₂, lt_min (div_pos hδ₁_pos (hφ_pos y₀)) hδ₂_pos, fun y hy ↦ ?_⟩
      rw [Real.dist_eq, abs_lt]
      refine ⟨?_, ?_⟩
      · have hy₁ : dist y y₀ < δ₁ / φ y₀ := hy.trans_le (min_le_left _ _)
        have hdist_pt : dist (φ y₀ • y.1) (φ y₀ • y₀.1) < δ₁ := by
          rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (hφ_pos y₀).le]
          exact (lt_div_iff₀' (hφ_pos y₀)).mp hy₁
        have hmem_μE : φ y₀ • y.1 ∈ μ • E := hball₁ hdist_pt
        obtain ⟨z, hzE, hz_eq⟩ := Set.mem_smul_set.mp hmem_μE
        have hz_val : (μ⁻¹ * φ y₀) • y.1 = z := by
          calc (μ⁻¹ * φ y₀) • y.1 = μ⁻¹ • (φ y₀ • y.1) := mul_smul _ _ _
            _ = μ⁻¹ • (μ • z) := by rw [← hz_eq]
            _ = z := inv_smul_smul₀ (zero_lt_one.trans hμ_gt).ne' z
        have hmem_ray : μ⁻¹ * φ y₀ ∈ raySet y :=
          ⟨mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans hμ_gt).le) (hφ_pos y₀).le,
            hz_val.symm ▸ hzE⟩
        have hle_φy : μ⁻¹ * φ y₀ ≤ φ y := le_csSup (hray_bdd y) hmem_ray
        have h_eq_sub : μ⁻¹ * φ y₀ = φ y₀ - min (ε / 2) (φ y₀ / 2) := by
          dsimp [μ]
          field_simp [(hφ_pos y₀).ne', hden_pos.ne']
        rw [h_eq_sub] at hle_φy
        linarith [min_le_left (ε / 2) (φ y₀ / 2)]
      · have hy₂ : y ∈ Metric.ball y₀ δ₂ := hy.trans_le (min_le_right _ _)
        have hlt_φy : φ y < φ y₀ + ε := hball₂ hy₂
        linarith
    refine ⟨φ, hφ_cont, hφ_pos, ?_⟩
    ext x
    constructor
    · intro hxE
      by_cases hx0 : x = 0
      · obtain ⟨y₀⟩ := ‹Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)›
        refine ⟨y₀, 0, Set.left_mem_Icc.mpr zero_le_one, ?_⟩
        simp [hx0]
      · let y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
          ⟨‖x‖⁻¹ • x, unitVec_mem_sphere hx0⟩
        have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hx_ray : ‖x‖ • y.1 = x := by
          dsimp [y]
          rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        have hnorm_le : ‖x‖ ≤ φ y :=
          le_csSup (hray_bdd y) ⟨hnorm_pos.le, hx_ray.symm ▸ hxE⟩
        refine ⟨y, ‖x‖ / φ y, ⟨div_nonneg hnorm_pos.le (hφ_pos y).le,
          (div_le_one (hφ_pos y)).mpr hnorm_le⟩, ?_⟩
        rw [div_mul_cancel₀ _ (hφ_pos y).ne', hx_ray]
    · rintro ⟨y, r, ⟨hr0, hr1⟩, rfl⟩
      have hsc := hstar (hφ_mem y) (sub_nonneg.mpr hr1) hr0 (sub_add_cancel 1 r)
      simpa [smul_smul] using hsc
  · rintro ⟨φ, hφ_cont, hφ_pos, rfl⟩
    intro μ hμ
    have hμ_pos : 0 < μ := zero_lt_one.trans hμ
    have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    obtain ⟨y_min, _, hy_min⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hφ_cont.continuousOn
    let m : ℝ := φ y_min
    have hm_pos : 0 < m := hφ_pos y_min
    let U : Set (EuclideanSpace ℝ (Fin d)) :=
      {z | z = 0 ∨ ∃ (hz : z ≠ 0), ‖z‖ < μ * φ ⟨‖z‖⁻¹ • z, unitVec_mem_sphere hz⟩}
    have hU_open : IsOpen U := by
      rw [isOpen_iff_mem_nhds]
      intro z hz
      rcases hz with rfl | ⟨hz0, hz_lt⟩
      · refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (mul_pos hμ_pos hm_pos)) ?_
        intro w hw
        by_cases hw0 : w = 0
        · exact Or.inl hw0
        · refine Or.inr ⟨hw0, ?_⟩
          rw [Metric.mem_ball, dist_zero_right] at hw
          exact hw.trans_le (mul_le_mul_of_nonneg_left (hy_min trivial) hμ_pos.le)
      · let V : Set (EuclideanSpace ℝ (Fin d)) := {w | w ≠ 0}
        have hV_open : IsOpen V := isOpen_ne
        let g_rad : V → ℝ := fun w ↦
          ‖w.1‖ - μ * φ ⟨‖w.1‖⁻¹ • w.1, unitVec_mem_sphere w.2⟩
        have hg_cont : Continuous g_rad := by
          have h1 : Continuous (fun w : V ↦ ‖w.1‖) := continuous_norm.comp continuous_subtype_val
          have hunit : Continuous (fun w : V ↦
              (⟨‖w.1‖⁻¹ • w.1, unitVec_mem_sphere w.2⟩ :
                Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := by
            refine Continuous.subtype_mk ?_ _
            exact ((continuous_norm.comp continuous_subtype_val).inv₀
              (fun w ↦ norm_ne_zero_iff.mpr w.2)).smul continuous_subtype_val
          exact h1.sub (continuous_const.mul (hφ_cont.comp hunit))
        let W : Set (EuclideanSpace ℝ (Fin d)) := Subtype.val '' {w : V | g_rad w < 0}
        have hW_open : IsOpen W :=
          hV_open.isOpenMap_subtype_val _ (isOpen_lt hg_cont continuous_const)
        have hzW : z ∈ W := ⟨⟨z, hz0⟩, sub_neg.mpr hz_lt, rfl⟩
        refine Filter.mem_of_superset (hW_open.mem_nhds hzW) ?_
        rintro _ ⟨w, hw, rfl⟩
        exact Or.inr ⟨w.2, sub_neg.mp hw⟩
    have hE_sub_U : {x | ∃ (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : ℝ),
        r ∈ Set.Icc (0 : ℝ) 1 ∧ x = (r * φ y) • y.1} ⊆ U := by
      rintro _ ⟨y, r, ⟨hr0, hr1⟩, rfl⟩
      by_cases hr0' : r = 0
      · exact Or.inl (by simp [hr0'])
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr0')
        have hy_norm : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
        have hx_norm : ‖(r * φ y) • y.1‖ = r * φ y := by
          rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hr0 (hφ_pos y).le), hy_norm, mul_one]
        have hx0 : (r * φ y) • y.1 ≠ 0 := by
          rw [← norm_ne_zero_iff, hx_norm]
          exact mul_ne_zero hr_pos.ne' (hφ_pos y).ne'
        refine Or.inr ⟨hx0, ?_⟩
        have hy_eq : (⟨‖(r * φ y) • y.1‖⁻¹ • ((r * φ y) • y.1), unitVec_mem_sphere hx0⟩ :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) = y := by
          ext1
          dsimp only
          rw [hx_norm, smul_smul, inv_mul_cancel₀ (mul_ne_zero hr_pos.ne' (hφ_pos y).ne'),
            one_smul]
        rw [hy_eq, hx_norm]
        calc r * φ y ≤ 1 * φ y := mul_le_mul_of_nonneg_right hr1 (hφ_pos y).le
          _ = φ y := one_mul _
          _ < μ * φ y := lt_mul_of_one_lt_left (hφ_pos y) hμ
    have hU_sub_μE : U ⊆ μ • {x | ∃ (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (r : ℝ),
        r ∈ Set.Icc (0 : ℝ) 1 ∧ x = (r * φ y) • y.1} := by
      intro z hz
      rw [Set.mem_smul_set]
      rcases hz with rfl | ⟨hz0, hz_lt⟩
      · obtain ⟨y₀⟩ := ‹Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)›
        exact ⟨0, ⟨y₀, 0, Set.left_mem_Icc.mpr zero_le_one, by simp⟩, smul_zero μ⟩
      · let y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
          ⟨‖z‖⁻¹ • z, unitVec_mem_sphere hz0⟩
        let r : ℝ := ‖z‖ / (μ * φ y)
        have hden : 0 < μ * φ y := mul_pos hμ_pos (hφ_pos y)
        refine ⟨(r * φ y) • y.1, ⟨y, r, ⟨div_nonneg (norm_nonneg z) hden.le,
          (div_le_one hden).mpr hz_lt.le⟩, rfl⟩, ?_⟩
        dsimp [r, y]
        rw [smul_smul, smul_smul]
        have hcoeff : μ * (‖z‖ / (μ * φ ⟨‖z‖⁻¹ • z, unitVec_mem_sphere hz0⟩) *
            φ ⟨‖z‖⁻¹ • z, unitVec_mem_sphere hz0⟩) * ‖z‖⁻¹ = 1 := by
          field_simp [hμ_pos.ne', (hφ_pos _).ne', norm_ne_zero_iff.mpr hz0]
        rw [hcoeff, one_smul]
    exact hE_sub_U.trans (interior_maximal hU_sub_μE hU_open)

/-- Counterexample at `d = 0` to Proposition 3.2: for `E = {0} ⊆ EuclideanSpace ℝ (Fin 0)`,
`E ⊆ interior (μ • E)` holds for all `μ > 1`, whereas `Metric.sphere 0 1` is empty so no radial
parameterization over `S^{-1}` can equal `E`. -/
theorem not_compact_subset_interior_smul_iff_finZero :
    let E : Set (EuclideanSpace ℝ (Fin 0)) := {0}
    IsCompact E ∧ (0 : EuclideanSpace ℝ (Fin 0)) ∈ E ∧
      (∀ μ : ℝ, 1 < μ → E ⊆ interior (μ • E)) ∧
      ¬ ∃ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 → ℝ,
        Continuous φ ∧ (∀ y, 0 < φ y) ∧
        E = {x | ∃ (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) (r : ℝ),
          r ∈ Set.Icc (0 : ℝ) 1 ∧ x = (r * φ y) • y.1} := by
  dsimp only
  refine ⟨isCompact_singleton, Set.mem_singleton 0, fun μ hμ ↦ ?_, ?_⟩
  · have hsmul : μ • ({0} : Set (EuclideanSpace ℝ (Fin 0))) = Set.univ := by
      ext x
      have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0
      exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨0, Set.mem_singleton 0, smul_zero μ⟩⟩
    rw [hsmul, interior_univ]
    exact Set.subset_univ _
  · rintro ⟨φ, _, _, hE⟩
    have h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈
        {x | ∃ (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) (r : ℝ),
          r ∈ Set.Icc (0 : ℝ) 1 ∧ x = (r * φ y) • y.1} := by
      rw [← hE]
      exact Set.mem_singleton 0
    obtain ⟨y, _, _, _⟩ := h0
    have hy := mem_sphere_zero_iff_norm.mp y.2
    have hy0 : (y.1 : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
    rw [hy0, norm_zero] at hy
    norm_num at hy

private def negInvTwoPiEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let c : ℝ := -(2 * Real.pi)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  { toFun := fun ξ ↦ c • ξ
    invFun := fun ξ ↦ c⁻¹ • ξ
    left_inv := fun ξ ↦ by simp [smul_smul, inv_mul_cancel₀ hc]
    right_inv := fun ξ ↦ by simp [smul_smul, mul_inv_cancel₀ hc]
    map_add' := fun _ _ ↦ smul_add _ _ _
    map_smul' := fun _ _ ↦ smul_comm _ _ _
    continuous_toFun := continuous_const_smul c
    continuous_invFun := continuous_const_smul c⁻¹ }

private lemma baileyFourierInv_comp_negInvTwoPiEquiv
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    baileyFourierInv
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (negInvTwoPiEquiv d) φ :
        𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) x =
      𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ) x := by
  let a : ℝ := -(2 * Real.pi)
  have ha : a ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have ha_pow : |a| ^ d = (2 * Real.pi) ^ d := by
    simp [a, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hmp : MeasurePreserving (a • ·) (ENNReal.ofReal ((2 * Real.pi) ^ d) • volume)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨measurable_const_smul a, ?_⟩
    rw [Measure.map_smul _ (measurable_const_smul a).aemeasurable, Measure.map_addHaar_smul _ ha,
      smul_smul, hfin, abs_inv, abs_pow, ha_pow, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]
  rw [baileyFourierInv_apply, ← hmp.integral_comp
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr ha).unit).measurableEmbedding]
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_smul,
    ← Real.rpow_natCast, ← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero,
    one_smul]
  have hfour : 𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ) x =
      ∫ η : EuclideanSpace ℝ (Fin d),
        Complex.exp (-((⟪(2 * Real.pi : ℝ) • x, η⟫_ℝ : ℂ) * Complex.I)) * φ η := by
    have hexp0 : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
    have hb := MeasureTheory.bochnerFourier_eq_smul_fourier
      (φ : EuclideanSpace ℝ (Fin d) → ℂ) ((2 * Real.pi : ℝ) • x)
    rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul, hfin,
      MeasureTheory.bochnerFourier_apply, hfin] at hb
    have hb' := congrArg (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) • ·) hb.symm
    rw [smul_smul, ← Real.rpow_add (by positivity), hexp0, Real.rpow_zero, one_smul,
      smul_smul, ← Real.rpow_add (by positivity), hexp0, Real.rpow_zero, one_smul] at hb'
    rw [hb']
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp only
    rw [real_inner_comm, smul_eq_mul, neg_mul]
  rw [hfour]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  dsimp only [Function.comp_def, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.compCLM_apply, ContinuousLinearEquiv.coe_coe, negInvTwoPiEquiv, a]
  change Complex.exp ((⟪x, -(2 * Real.pi) • η⟫_ℝ : ℂ) * Complex.I) *
      φ (-(2 * Real.pi)⁻¹ • (-(2 * Real.pi) • η)) =
    Complex.exp (-((⟪(2 * Real.pi : ℝ) • x, η⟫_ℝ : ℂ) * Complex.I)) * φ η
  rw [smul_smul, neg_mul_neg, inv_mul_cancel₀ (by positivity), one_smul,
    real_inner_smul_right, real_inner_smul_left]
  congr 2
  push_cast
  ring

/-- **Smooth Schwartz bump existence (`main.tex:242–245`)**: for any compact `E ⊆ ℝ^d` and
`lam₀ > 1` with `E ⊆ interior (lam₀ • E)`, there exists `g : 𝓢(ℝ^d, ℂ)` whose inverse Fourier
transform `baileyFourierInv g` is `C^∞`, real `[0, 1]`-valued, equals `1` on `E`, and has
topological support contained in `interior (lam₀ • E)` (hence vanishes outside `lam₀ • E`). -/
theorem exists_schwartz_baileyFourierInv_bump
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E)
    {lam₀ : ℝ} (_hlam₀ : 1 < lam₀) (hsub : E ⊆ interior (lam₀ • E)) :
    ∃ g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      ContDiff ℝ ∞ (baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ)) ∧
      (∀ ξ : EuclideanSpace ℝ (Fin d),
        0 ≤ (baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ).re ∧
        (baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ).im = 0 ∧
        ‖baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ‖ ≤ 1) ∧
      (∀ ξ ∈ E, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 1) ∧
      tsupport (baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ)) ⊆ interior (lam₀ • E) := by
  obtain ⟨φ, hφ_real, hφ_one, hφ_norm, hφ_supp⟩ :=
    MeasureTheory.exists_schwartz_fourier_one_on_compact hE isOpen_interior hsub
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (negInvTwoPiEquiv d) φ
  have hinv_eq : baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) =
      𝓕 (φ : EuclideanSpace ℝ (Fin d) → ℂ) :=
    funext (baileyFourierInv_comp_negInvTwoPiEquiv φ)
  refine ⟨g, ?_, fun ξ ↦ ?_, fun ξ hξ ↦ ?_, ?_⟩
  · rw [hinv_eq, ← SchwartzMap.fourier_coe]
    exact (𝓕 φ).smooth ⊤
  · rw [hinv_eq]
    exact ⟨(hφ_real ξ).1, (hφ_real ξ).2, hφ_norm ξ⟩
  · rw [hinv_eq]
    exact hφ_one ξ hξ
  · rw [hinv_eq]
    exact hφ_supp

end DomainGeometryAndBump

/-! ### 2. Paley–Wiener Schwartz Embedding, Translation, and Frame Dilation -/

section PaleyWienerTranslationAndDilation

variable {d : ℕ}

/-- Embed a Schwartz function `g : 𝓢(ℝ^d, ℂ)` whose inverse Fourier transform vanishes outside `Ω`
into `PaleyWienerSpace Ω`. -/
def schwartzToPW (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hsupp : ∀ ξ ∉ Ω, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0) :
    PaleyWienerSpace Ω where
  toLp := (g.memLp 2).toLp (g : EuclideanSpace ℝ (Fin d) → ℂ)
  isPaleyWiener := by
    rw [isPaleyWienerOnLp_iff]
    filter_upwards [coeFn_baileyFourierEquiv_symm_toLp g.integrable (g.memLp 2)] with ξ hξ hnot
    rw [hξ, hsupp ξ hnot]

theorem schwartzToPW_toLp (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hsupp : ∀ ξ ∉ Ω, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0) :
    (schwartzToPW g Ω hsupp).toLp = (g.memLp 2).toLp (g : EuclideanSpace ℝ (Fin d) → ℂ) :=
  rfl

theorem coeFn_schwartzToPW_toLp (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hsupp : ∀ ξ ∉ Ω, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0) :
    (⇑(schwartzToPW g Ω hsupp).toLp : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      (g : EuclideanSpace ℝ (Fin d) → ℂ) :=
  (g.memLp 2).coeFn_toLp

/-- Pointwise evaluation of `schwartzToPW g Ω hsupp` agrees everywhere with `g` when
`volume Ω ≠ ⊤`. -/
@[simp, grind =]
theorem schwartzToPW_eval {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : volume Ω ≠ ⊤)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hsupp : ∀ ξ ∉ Ω, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0)
    (t : EuclideanSpace ℝ (Fin d)) :
    (schwartzToPW g Ω hsupp).eval t = g t := by
  have hae : (schwartzToPW g Ω hsupp).eval =ᵐ[volume] (g : EuclideanSpace ℝ (Fin d) → ℂ) :=
    (PaleyWienerSpace.coeFn_toLp_ae_eq_eval hΩ _).symm.trans (coeFn_schwartzToPW_toLp g Ω hsupp)
  exact congrFun
    (((PaleyWienerSpace.continuous_eval hΩ _).ae_eq_iff_eq volume g.continuous).mp hae) t

/-- Membership in `L²(Ω)` for `ξ ↦ exp (i ⟪a, ξ⟫) * φ ξ`. -/
theorem memLp_expMulRestrictLp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) (φ : Lp ℂ 2 (volume.restrict Ω)) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((⟪a, ξ⟫_ℝ : ℂ) * Complex.I) * (φ : EuclideanSpace ℝ (Fin d) → ℂ) ξ)
      2 (volume.restrict Ω) := by
  refine MemLp.mono (Lp.memLp φ)
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul (Lp.aestronglyMeasurable φ))
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Pointwise multiplication by `ξ ↦ exp (i ⟪a, ξ⟫)` on `L²(Ω)`. -/
def expMulRestrictLp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) (φ : Lp ℂ 2 (volume.restrict Ω)) :
    Lp ℂ 2 (volume.restrict Ω) :=
  (memLp_expMulRestrictLp Ω a φ).toLp _

/-- Almost-everywhere evaluation of `expMulRestrictLp Ω a φ` on `Ω`. -/
theorem coeFn_expMulRestrictLp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) (φ : Lp ℂ 2 (volume.restrict Ω)) :
    (⇑(expMulRestrictLp Ω a φ) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict Ω]
      fun ξ ↦ Complex.exp ((⟪a, ξ⟫_ℝ : ℂ) * Complex.I) * (φ : EuclideanSpace ℝ (Fin d) → ℂ) ξ :=
  (memLp_expMulRestrictLp Ω a φ).coeFn_toLp

private lemma norm_expMulRestrictLp (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d)) (φ : Lp ℂ 2 (volume.restrict Ω)) :
    ‖expMulRestrictLp Ω a φ‖ = ‖φ‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_expMulRestrictLp Ω a φ)]
  refine congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    ((memLp_expMulRestrictLp Ω a φ).aestronglyMeasurable) (Lp.aestronglyMeasurable φ)
    (Filter.Eventually.of_forall fun ξ ↦ ?_))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Spatial translation `f ↦ (t ↦ f (t - a))` on `PaleyWienerSpace Ω`. -/
def translatePW {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (f : PaleyWienerSpace Ω) (a : EuclideanSpace ℝ (Fin d)) :
    PaleyWienerSpace Ω :=
  baileyFourierRestrictEquiv Ω hΩ
    (expMulRestrictLp Ω a ((baileyFourierRestrictEquiv Ω hΩ).symm f))

theorem translatePW_def {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (f : PaleyWienerSpace Ω) (a : EuclideanSpace ℝ (Fin d)) :
    translatePW hΩ f a =
      baileyFourierRestrictEquiv Ω hΩ
        (expMulRestrictLp Ω a ((baileyFourierRestrictEquiv Ω hΩ).symm f)) :=
  rfl

/-- Evaluation formula `(translatePW hΩ f a).eval t = f.eval (t - a)`. -/
@[simp, grind =]
theorem translatePW_eval {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (f : PaleyWienerSpace Ω) (a t : EuclideanSpace ℝ (Fin d)) :
    (translatePW hΩ f a).eval t = f.eval (t - a) := by
  let φ := (baileyFourierRestrictEquiv Ω hΩ).symm f
  have hf_eq : f = baileyFourierRestrictEquiv Ω hΩ φ :=
    ((baileyFourierRestrictEquiv Ω hΩ).apply_symm_apply f).symm
  rw [translatePW_def, baileyFourierRestrictEquiv_eval hΩ]
  conv_rhs => rw [hf_eq, baileyFourierRestrictEquiv_eval hΩ]
  refine setIntegral_congr_ae hΩ ?_
  filter_upwards [(ae_restrict_iff' hΩ).mp (coeFn_expMulRestrictLp Ω a φ)] with ξ hξ hmem
  rw [hξ hmem, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [inner_sub_left, Complex.ofReal_sub]
  ring

theorem norm_translatePW {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (f : PaleyWienerSpace Ω) (a : EuclideanSpace ℝ (Fin d)) :
    ‖translatePW hΩ f a‖ = ‖f‖ := by
  let φ := (baileyFourierRestrictEquiv Ω hΩ).symm f
  have hf_eq : f = baileyFourierRestrictEquiv Ω hΩ φ :=
    ((baileyFourierRestrictEquiv Ω hΩ).apply_symm_apply f).symm
  rw [translatePW_def, norm_baileyFourierRestrictEquiv hΩ, norm_expMulRestrictLp]
  conv_rhs => rw [hf_eq, norm_baileyFourierRestrictEquiv hΩ]

theorem coeFn_translatePW_schwartzToPW {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    [hfin : IsFiniteMeasure (volume.restrict Ω)]
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hsupp : ∀ ξ ∉ Ω, baileyFourierInv (g : EuclideanSpace ℝ (Fin d) → ℂ) ξ = 0)
    (a : EuclideanSpace ℝ (Fin d)) :
    (⇑(translatePW hΩ (schwartzToPW g Ω hsupp) a).toLp : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun t ↦ g (t - a) := by
  have hΩ_vol := PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure hfin
  filter_upwards [PaleyWienerSpace.coeFn_toLp_ae_eq_eval hΩ_vol
    (translatePW hΩ (schwartzToPW g Ω hsupp) a)] with t ht
  rw [ht, translatePW_eval, schwartzToPW_eval hΩ_vol]

/-- Dilation invariance of exponential Hilbert frames (`main.tex:254`): if
`n ↦ expRestrictLp E (t n)` is an `(A, B)`-Hilbert frame for `L²(E)` and `0 < r`, then
`n ↦ expRestrictLp (r • E) (r⁻¹ • t n)` is an `(r^d * A, r^d * B)`-Hilbert frame for
`L²(r • E)`. -/
theorem isHilbertFrame_expRestrictLp_smul {ι : Type*}
    {E : Set (EuclideanSpace ℝ (Fin d))} [hfin : IsFiniteMeasure (volume.restrict E)]
    {t : ι → EuclideanSpace ℝ (Fin d)} {A B r : ℝ} (hr : 0 < r)
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun n ↦ expRestrictLp E (t n)) A B) :
    have : IsFiniteMeasure (volume.restrict (r • E)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Measure.addHaar_smul _ r, finrank_euclideanSpace_fin]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.mpr (PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure hfin))
    InnerProductSpace.IsHilbertFrame ℂ (fun n ↦ expRestrictLp (r • E) (r⁻¹ • t n))
      (r ^ d * A) (r ^ d * B) := by
  intro _
  have hE_vol : volume E ≠ ⊤ := PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure hfin
  have hr_abs : |r| ^ d = r ^ d := by rw [abs_of_pos hr]
  have hdil := (MeasureTheory.isHilbertFrame_expBasisLp_smul_iff hE_vol hr.ne'
    (fun n ↦ (2 * Real.pi)⁻¹ • t n) A B).mpr hf
  rw [hr_abs] at hdil
  have hfn : (fun n : ι ↦ expBasisLp (r • E)
        (MeasureTheory.volume_smul_ne_top hE_vol r) (r⁻¹ • (2 * Real.pi)⁻¹ • t n)) =
      fun n : ι ↦ expRestrictLp (r • E) (r⁻¹ • t n) := by
    ext1 n
    rw [expRestrictLp_def, smul_comm]
  exact hfn ▸ hdil

/-- Abstract unitary rescaling identity for canonical dual frame inner products: if
`U : H₂ ≃ₗᵢ[𝕜] H₁` satisfies `∀ i, U (v₂ i) = α • v₁ i` with `α ≠ 0`, then
`⟪hf₂.dualFamily n, hf₂.dualFamily k⟫_𝕜 =
  ((‖α‖ ^ 2 : ℝ) : 𝕜)⁻¹ * ⟪hf₁.dualFamily n, hf₁.dualFamily k⟫_𝕜`. -/
theorem inner_dualFamily_of_linearIsometryEquiv_smul
    {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (U : H₂ ≃ₗᵢ[𝕜] H₁) {α : 𝕜} (hα : α ≠ 0)
    {v₁ : ι → H₁} {v₂ : ι → H₂} (hUv : ∀ i : ι, U (v₂ i) = α • v₁ i)
    {A₁ B₁ A₂ B₂ : ℝ} (hf₁ : InnerProductSpace.IsHilbertFrame 𝕜 v₁ A₁ B₁)
    (hf₂ : InnerProductSpace.IsHilbertFrame 𝕜 v₂ A₂ B₂) (n k : ι) :
    ⟪hf₂.dualFamily n, hf₂.dualFamily k⟫_𝕜 =
      (((‖α‖ ^ 2 : ℝ) : 𝕜)⁻¹) * ⟪hf₁.dualFamily n, hf₁.dualFamily k⟫_𝕜 := by
  have hnorm_sq_ne : (((‖α‖ ^ 2 : ℝ) : 𝕜)) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hα))
  have hα_mul : (starRingEnd 𝕜) α * α = (((‖α‖ ^ 2 : ℝ) : 𝕜)) := by
    rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
  have hS : ∀ x : H₂, U (hf₂.isBesselFamily.frameCLM x) =
      (((‖α‖ ^ 2 : ℝ) : 𝕜)) • hf₁.isBesselFamily.frameCLM (U x) := fun x ↦ by
    refine ext_inner_right 𝕜 fun y ↦ ?_
    have hU_in : ⟪U (hf₂.isBesselFamily.frameCLM x), y⟫_𝕜 =
        ⟪hf₂.isBesselFamily.frameCLM x, U.symm y⟫_𝕜 := by
      rw [← U.symm.inner_map_map, U.symm_apply_apply]
    rw [hU_in, inner_smul_left, RCLike.conj_ofReal,
      hf₂.isBesselFamily.inner_frameCLM_left, hf₁.isBesselFamily.inner_frameCLM_left]
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    simp only [InnerProductSpace.IsBesselFamily.analysisCLM_apply, RCLike.inner_apply]
    have hi1 : ⟪v₂ i, x⟫_𝕜 = (starRingEnd 𝕜) α * ⟪v₁ i, U x⟫_𝕜 := by
      rw [← U.inner_map_map, hUv i, inner_smul_left]
    have hi2 : ⟪v₂ i, U.symm y⟫_𝕜 = (starRingEnd 𝕜) α * ⟪v₁ i, y⟫_𝕜 := by
      rw [← U.inner_map_map, hUv i, U.apply_symm_apply, inner_smul_left]
    rw [hi1, hi2, map_mul, starRingEnd_self_apply]
    calc (starRingEnd 𝕜) α * ⟪v₁ i, y⟫_𝕜 * (α * (starRingEnd 𝕜) ⟪v₁ i, U x⟫_𝕜)
        = ((starRingEnd 𝕜) α * α) * (⟪v₁ i, y⟫_𝕜 * (starRingEnd 𝕜) ⟪v₁ i, U x⟫_𝕜) := by ring
      _ = (((‖α‖ ^ 2 : ℝ) : 𝕜)) * (⟪v₁ i, y⟫_𝕜 * (starRingEnd 𝕜) ⟪v₁ i, U x⟫_𝕜) := by
          rw [hα_mul]
  have hSinv : ∀ z : H₂, U (hf₂.frameEquiv.symm z) =
      ((((‖α‖ ^ 2 : ℝ) : 𝕜))⁻¹) • hf₁.frameEquiv.symm (U z) := fun z ↦ by
    apply hf₁.frameEquiv.injective
    simp_rw [hf₁.frameEquiv_apply]
    rw [map_smul, hf₁.frameCLM_frameEquiv_symm]
    have h1 := hS (hf₂.frameEquiv.symm z)
    rw [hf₂.frameCLM_frameEquiv_symm] at h1
    calc hf₁.isBesselFamily.frameCLM (U (hf₂.frameEquiv.symm z))
        = ((((‖α‖ ^ 2 : ℝ) : 𝕜))⁻¹) •
            ((((‖α‖ ^ 2 : ℝ) : 𝕜)) • hf₁.isBesselFamily.frameCLM (U (hf₂.frameEquiv.symm z))) := by
          rw [inv_smul_smul₀ hnorm_sq_ne]
      _ = ((((‖α‖ ^ 2 : ℝ) : 𝕜))⁻¹) • U z := by rw [← h1]
  have hdual : ∀ i : ι, U (hf₂.dualFamily i) =
      ((((‖α‖ ^ 2 : ℝ) : 𝕜))⁻¹ * α) • hf₁.dualFamily i := fun i ↦ by
    rw [hf₂.dualFamily_apply, hSinv, hUv i, map_smul, smul_smul, hf₁.dualFamily_apply]
  rw [← U.inner_map_map, hdual n, hdual k, inner_smul_left, inner_smul_right]
  have hstar_mul :
      (starRingEnd 𝕜) ((((‖α‖ ^ 2 : ℝ) : 𝕜))⁻¹ * α) * ((((‖α‖ ^ 2 : ℝ) : 𝕜))⁻¹ * α) =
        (((‖α‖ ^ 2 : ℝ) : 𝕜))⁻¹ := by
    rw [map_mul, map_inv₀, RCLike.conj_ofReal]
    calc ((((‖α‖ ^ 2 : ℝ) : 𝕜))⁻¹ * (starRingEnd 𝕜) α) * ((((‖α‖ ^ 2 : ℝ) : 𝕜))⁻¹ * α)
        = (((‖α‖ ^ 2 : ℝ) : 𝕜))⁻¹ * ((((‖α‖ ^ 2 : ℝ) : 𝕜))⁻¹ * ((starRingEnd 𝕜) α * α)) := by
            ring
      _ = (((‖α‖ ^ 2 : ℝ) : 𝕜))⁻¹ * ((((‖α‖ ^ 2 : ℝ) : 𝕜))⁻¹ * (((‖α‖ ^ 2 : ℝ) : 𝕜))) := by
            rw [hα_mul]
      _ = (((‖α‖ ^ 2 : ℝ) : 𝕜))⁻¹ := by
            rw [inv_mul_cancel₀ hnorm_sq_ne, mul_one]
  rw [← mul_assoc, hstar_mul]

private lemma eLpNorm_smul_measure_two_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℝ} (ha : 0 < a) (f : α → ℂ) :
    eLpNorm f 2 (ENNReal.ofReal a • μ) = ENNReal.ofReal (√a) * eLpNorm f 2 μ := by
  have hc0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  rw [eLpNorm_smul_measure_of_ne_zero hc0 f 2 μ]
  congr 1
  have h2 : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by simp
  rw [h2, ENNReal.ofReal_rpow_of_pos ha, Real.sqrt_eq_rpow]

private lemma memLp_smul_measure_iff_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℝ} (ha : 0 < a) {f : α → ℂ} :
    MemLp f 2 (ENNReal.ofReal a • μ) ↔ MemLp f 2 μ := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.smul_measure ENNReal.ofReal_ne_top⟩
  rw [MemLp] at hf ⊢
  rw [eLpNorm_smul_measure_two_aux ha f] at hf
  have hrt0 : ENNReal.ofReal (√a) ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr ha)).ne'
  by_contra htop
  rw [not_lt_top_iff.mp htop, ENNReal.mul_top hrt0] at hf
  exact lt_irrefl ⊤ hf

private def lpSmulMeasureEquivAux {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a : ℝ} (ha : 0 < a) :
    Lp ℂ 2 (ENNReal.ofReal a • μ) ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  have hc0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hrt : 0 < √a := Real.sqrt_pos.mpr ha
  have hrtC : (√a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrt.ne'
  let toFun : Lp ℂ 2 (ENNReal.ofReal a • μ) → Lp ℂ 2 μ :=
    fun f ↦ (√a : ℂ) • ((memLp_smul_measure_iff_aux ha).mp (Lp.memLp f)).toLp f
  let invFun : Lp ℂ 2 μ → Lp ℂ 2 (ENNReal.ofReal a • μ) :=
    fun g ↦ ((√a : ℂ)⁻¹) • ((memLp_smul_measure_iff_aux ha).mpr (Lp.memLp g)).toLp g
  have hto_ae : ∀ f : Lp ℂ 2 (ENNReal.ofReal a • μ),
      (toFun f : α → ℂ) =ᵐ[μ] fun x ↦ (√a : ℂ) * f x := fun f ↦ by
    filter_upwards [Lp.coeFn_smul (√a : ℂ)
        (((memLp_smul_measure_iff_aux ha).mp (Lp.memLp f)).toLp f),
      MemLp.coeFn_toLp ((memLp_smul_measure_iff_aux ha).mp (Lp.memLp f))] with x h1 h2
    dsimp only [toFun]; rw [h1]; simp only [Pi.smul_apply, smul_eq_mul]; rw [h2]
  have hinv_ae : ∀ g : Lp ℂ 2 μ,
      (invFun g : α → ℂ) =ᵐ[μ] fun x ↦ (√a : ℂ)⁻¹ * g x := fun g ↦ by
    have h1 := Lp.coeFn_smul ((√a : ℂ)⁻¹)
      (((memLp_smul_measure_iff_aux ha).mpr (Lp.memLp g)).toLp g)
    have h2 := MemLp.coeFn_toLp ((memLp_smul_measure_iff_aux ha).mpr (Lp.memLp g))
    rw [Measure.ae_ennreal_smul_measure_eq hc0] at h1 h2
    filter_upwards [h1, h2] with x hx1 hx2
    dsimp only [invFun]; rw [hx1]; simp only [Pi.smul_apply, smul_eq_mul]; rw [hx2]
  { toFun := toFun
    invFun := invFun
    map_add' := fun f₁ f₂ ↦ Lp.ext <| by
      have hadd := Lp.coeFn_add f₁ f₂
      rw [Measure.ae_ennreal_smul_measure_eq hc0] at hadd
      filter_upwards [hto_ae (f₁ + f₂), Lp.coeFn_add (toFun f₁) (toFun f₂),
        hto_ae f₁, hto_ae f₂, hadd] with x hx hta h1 h2 ha'
      simp only [Pi.add_apply] at hta ha' ⊢
      rw [hx, hta, h1, h2, ha', mul_add]
    map_smul' := fun r f ↦ Lp.ext <| by
      have hsm := Lp.coeFn_smul r f
      rw [Measure.ae_ennreal_smul_measure_eq hc0] at hsm
      filter_upwards [hto_ae (r • f), Lp.coeFn_smul r (toFun f), hto_ae f, hsm]
        with x hx hts h1 hs
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hts hs ⊢
      rw [hx, hts, h1, hs]; ring
    left_inv := fun f ↦ Lp.ext <| by
      rw [Measure.ae_ennreal_smul_measure_eq hc0]
      filter_upwards [hinv_ae (toFun f), hto_ae f] with x hx1 hx2
      rw [hx1, hx2, ← mul_assoc, inv_mul_cancel₀ hrtC, one_mul]
    right_inv := fun g ↦ Lp.ext <| by
      filter_upwards [hto_ae (invFun g), hinv_ae g] with x hx1 hx2
      rw [hx1, hx2, ← mul_assoc, mul_inv_cancel₀ hrtC, one_mul]
    norm_map' := fun f ↦ by
      change ‖(√a : ℂ) • ((memLp_smul_measure_iff_aux ha).mp (Lp.memLp f)).toLp f‖ = ‖f‖
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hrt.le,
        Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (MemLp.coeFn_toLp ((memLp_smul_measure_iff_aux ha).mp (Lp.memLp f))),
        eLpNorm_smul_measure_two_aux ha f, ENNReal.toReal_mul, ENNReal.toReal_ofReal hrt.le] }

private lemma measurePreserving_smul_restrict_pos (E : Set (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (r • ·) (ENNReal.ofReal (r ^ d) • volume.restrict E)
      (volume.restrict (r • E)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hpos : 0 < r ^ d := pow_pos hr d
  have hmp : MeasurePreserving (r • ·) (ENNReal.ofReal (r ^ d) • volume)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine ⟨measurable_const_smul r, ?_⟩
    rw [Measure.map_smul _ (measurable_const_smul r).aemeasurable,
      Measure.map_addHaar_smul _ hr.ne',
      smul_smul, hfin, abs_inv, abs_pow, abs_of_pos hr, ← ENNReal.ofReal_mul hpos.le,
      mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_smul]
  have hemb : MeasurableEmbedding (r • · : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr hr.ne').unit).measurableEmbedding
  have hres := hmp.restrict_image_emb hemb E
  rwa [Measure.restrict_smul] at hres

private def lpDilateEquiv (E : Set (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    Lp ℂ 2 (volume.restrict (r • E)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume.restrict E) :=
  have hpos : 0 < r ^ d := pow_pos hr d
  have hmp_fwd := measurePreserving_smul_restrict_pos E hr
  have hinv_meas : MeasurePreserving (r⁻¹ • ·) (volume.restrict (r • E))
      (ENNReal.ofReal (r ^ d) • volume.restrict E) := by
    have h0 := measurePreserving_smul_restrict_pos (r • E) (inv_pos.mpr hr)
    rw [show r⁻¹ • (r • E) = E by simp [smul_smul, inv_mul_cancel₀ hr.ne']] at h0
    refine ⟨h0.measurable, ?_⟩
    have hmap := congrArg (ENNReal.ofReal (r ^ d) • ·) h0.map_eq
    rw [← Measure.map_smul _ (measurable_const_smul r⁻¹).aemeasurable, smul_smul,
      inv_pow, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne',
      ENNReal.ofReal_one, one_smul] at hmap
    exact hmap
  let fwd : Lp ℂ 2 (volume.restrict (r • E)) →ₗᵢ[ℂ]
      Lp ℂ 2 (ENNReal.ofReal (r ^ d) • volume.restrict E) :=
    Lp.compMeasurePreservingₗᵢ ℂ (r • ·) hmp_fwd
  let bwd : Lp ℂ 2 (ENNReal.ofReal (r ^ d) • volume.restrict E) →ₗᵢ[ℂ]
      Lp ℂ 2 (volume.restrict (r • E)) :=
    Lp.compMeasurePreservingₗᵢ ℂ (r⁻¹ • ·) hinv_meas
  let eq1 : Lp ℂ 2 (volume.restrict (r • E)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (ENNReal.ofReal (r ^ d) • volume.restrict E) :=
    { toLinearEquiv :=
        { toFun := fwd
          invFun := bwd
          map_add' := fwd.map_add
          map_smul' := fwd.map_smul
          left_inv := fun f ↦ Lp.ext <| by
            have h1 := Lp.coeFn_compMeasurePreserving (fwd f) hinv_meas
            have h2 := hinv_meas.quasiMeasurePreserving.ae_eq_comp
              (Lp.coeFn_compMeasurePreserving f hmp_fwd)
            filter_upwards [h1, h2] with x hx1 hx2
            exact hx1.trans (hx2.trans (by
              simp only [Function.comp_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]))
          right_inv := fun g ↦ Lp.ext <| by
            have h1 := Lp.coeFn_compMeasurePreserving (bwd g) hmp_fwd
            have h2 := hmp_fwd.quasiMeasurePreserving.ae_eq_comp
              (Lp.coeFn_compMeasurePreserving g hinv_meas)
            filter_upwards [h1, h2] with x hx1 hx2
            exact hx1.trans (hx2.trans (by
              simp only [Function.comp_apply, smul_smul, inv_mul_cancel₀ hr.ne', one_smul])) }
      norm_map' := fwd.norm_map }
  eq1.trans (lpSmulMeasureEquivAux (volume.restrict E) hpos)

private lemma lpDilateEquiv_expRestrictLp (E : Set (EuclideanSpace ℝ (Fin d)))
    [hfin : IsFiniteMeasure (volume.restrict E)]
    {r : ℝ} (hr : 0 < r) (t : EuclideanSpace ℝ (Fin d)) :
    have : IsFiniteMeasure (volume.restrict (r • E)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Measure.addHaar_smul _ r, finrank_euclideanSpace_fin]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.mpr (PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure hfin))
    lpDilateEquiv E hr (expRestrictLp (r • E) (r⁻¹ • t)) =
      (√(r ^ d) : ℂ) • expRestrictLp E t := by
  intro _
  have hpos : 0 < r ^ d := pow_pos hr d
  have hc0 : ENNReal.ofReal (r ^ d) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  set g : Lp ℂ 2 (ENNReal.ofReal (r ^ d) • volume.restrict E) :=
    Lp.compMeasurePreserving (r • ·) (measurePreserving_smul_restrict_pos E hr)
      (expRestrictLp (r • E) (r⁻¹ • t))
  have hg_ae : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict E]
      fun ξ ↦ Complex.exp ((⟪t, ξ⟫_ℝ : ℂ) * Complex.I) := by
    have h1 := Lp.coeFn_compMeasurePreserving (expRestrictLp (r • E) (r⁻¹ • t))
      (measurePreserving_smul_restrict_pos E hr)
    have h2 := (measurePreserving_smul_restrict_pos E hr).quasiMeasurePreserving.ae_eq_comp
      (coeFn_expRestrictLp (r • E) (r⁻¹ • t))
    rw [Measure.ae_ennreal_smul_measure_eq hc0] at h1 h2
    filter_upwards [h1, h2] with ξ hξ1 hξ2
    rw [hξ1, hξ2, Function.comp_apply]
    congr 1
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hr.ne',
      one_mul]
  have hdef : lpDilateEquiv E hr (expRestrictLp (r • E) (r⁻¹ • t)) =
      lpSmulMeasureEquivAux (volume.restrict E) hpos g := rfl
  rw [hdef]
  refine Lp.ext ?_
  have hsm1 := Lp.coeFn_smul (√(r ^ d) : ℂ)
    (((memLp_smul_measure_iff_aux hpos).mp (Lp.memLp g)).toLp g)
  have hto := MemLp.coeFn_toLp ((memLp_smul_measure_iff_aux hpos).mp (Lp.memLp g))
  have hsm2 := Lp.coeFn_smul (√(r ^ d) : ℂ) (expRestrictLp E t)
  have h4 := coeFn_expRestrictLp E t
  filter_upwards [hsm1, hto, hg_ae, hsm2, h4] with ξ hξ1 hξ2 hξ3 hξ4 hξ5
  change (((√(r ^ d) : ℂ) • ((memLp_smul_measure_iff_aux hpos).mp (Lp.memLp g)).toLp g :
    Lp ℂ 2 (volume.restrict E)) : EuclideanSpace ℝ (Fin d) → ℂ) ξ = _
  rw [hξ1, hξ4]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hξ2, hξ3, hξ5]

/-- **Dilation scaling of dual frame Gram entries (Step 3 of Theorem 3.1, `main.tex:301–329`)**:
`⟪S_r⁻¹ f_{r, n}, S_r⁻¹ f_{r, k}⟫_{r • E} = r^(-d) * ⟪S⁻¹ f_n, S⁻¹ f_k⟫_E`. -/
theorem inner_dualFamily_expRestrictLp_smul {ι : Type*}
    {E : Set (EuclideanSpace ℝ (Fin d))} [hfin : IsFiniteMeasure (volume.restrict E)]
    {t : ι → EuclideanSpace ℝ (Fin d)} {A B r : ℝ} (hr : 0 < r)
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun n ↦ expRestrictLp E (t n)) A B)
    (n k : ι) :
    have : IsFiniteMeasure (volume.restrict (r • E)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Measure.addHaar_smul _ r, finrank_euclideanSpace_fin]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.mpr (PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure hfin))
    let hf_r := isHilbertFrame_expRestrictLp_smul hr hf
    ⟪hf_r.dualFamily n, hf_r.dualFamily k⟫_ℂ =
      (((r ^ (-(d : ℝ)) : ℝ) : ℂ)) * ⟪hf.dualFamily n, hf.dualFamily k⟫_ℂ := by
  intro _ hf_r
  have hpos : 0 < r ^ d := pow_pos hr d
  have hα_ne : (√(r ^ d) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hid := inner_dualFamily_of_linearIsometryEquiv_smul (lpDilateEquiv E hr) hα_ne
    (fun i ↦ lpDilateEquiv_expRestrictLp E hr (t i)) hf hf_r n k
  have hnorm_sq : (((‖(√(r ^ d) : ℂ)‖ ^ 2 : ℝ) : ℂ)⁻¹) = (((r ^ (-(d : ℝ)) : ℝ) : ℂ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le,
      ← Complex.ofReal_inv, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
  exact hnorm_sq ▸ hid

end PaleyWienerTranslationAndDilation

end Papers.arxiv_1009_2043
