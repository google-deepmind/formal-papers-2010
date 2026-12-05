module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2375.CompactMonotone
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone

/-!
# Truncated `f`-Image Area and Monotonicity in Dimension Two

This module formalizes the continuous-time truncation calculus for Claim 5 (`\label{claim_final}`,
lines 292–321 of `kkmultidim.tex`) in Boris Bukh's *Multidimensional Kruskal–Katona theorem*
(`arXiv:1009.2375v2`):

1. **Countable-exception Lipschitz monotonicity**:
   - `monotoneOn_Icc_of_countable_deriv_nonneg`: a Lipschitz function on `[a, b]` whose derivative
     exists and is nonnegative outside a countable set satisfies `φ a ≤ φ b`.
   - `exists_step_of_hasDerivAt_pos` and `strictMono_step_of_monotone_deriv_pos`: strict growth
     from a single interior point of positive derivative.

2. **Truncated `f`-image area, regularity, and differentiation**:
   - `truncExcess` and `truncImageArea`: the vertical excess `(1 / t) * ∫_{u > t} g_∞(u) du` and
     the integral representation `∫_{0 < x ≤ t} f'(x) f(g_∞(x) + c(t)) dx` of `area(f(M_t))`,
     identified with `volume.real (f '' truncSet M t)` in `volume_real_image_truncSet_eq`.
   - `continuousOn_truncImageArea` and `lipschitzOn_truncImageArea`: continuity on `[T, ∞)` and
     Lipschitz regularity on `[T, b]` whenever `truncExcess M b > 0`.
   - `hasDerivAt_truncImageArea` and `truncImageArea_monoOn`: differentiation of `t ↦ area(f(M_t))`
     away from the countable discontinuity set of `heightProfile M`, lower-bounded via concavity of
     `f` and strict elasticity growth `y f'(y)/f(y) < x f'(x)/f(x)` for `0 < y < x`, yielding
     monotonicity on `[√(area(M)), b]`.
   - `integral_heightProfile_tail_eq_zero_iff` and `truncImageArea_of_tail_eq_zero`: vanishing of
     the tail integral characterizes horizontal support in `[0, t]` and identifies
     `truncImageArea M f t` with `volume.real (f '' M)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1009_2375

open Filter MeasureTheory Set Topology
open scoped Topology ENNReal

/-! ### 1. Countable-Exception Lipschitz Monotonicity -/

section CountableMonotonicity

/-- A Lipschitz function on `[a, b]` whose derivative exists and is nonnegative outside a countable
set `C` satisfies `φ a ≤ φ b`. -/
theorem monotoneOn_Icc_of_countable_deriv_nonneg {φ : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b)
    (hK : 0 ≤ K) {C : Set ℝ} (hC : C.Countable)
    (hLip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |φ y - φ x| ≤ K * |y - x|)
    (hderiv : ∀ t ∈ Set.Ioo a b \ C, ∃ d ≥ 0, HasDerivAt φ d t) :
    φ a ≤ φ b := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact le_rfl
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (φ a - φ b) / (b - a + 4 * K + 3)
  have hden : 0 < b - a + 4 * K + 3 := by linarith
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) hden
  obtain ⟨c, hc⟩ := Set.countable_iff_exists_subset_range.mp (hC.insert a)
  let w : ℕ → ℝ := fun n ↦ (2 * K + 1) * (ε * (1 / 2 : ℝ) ^ n)
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ mul_pos (by linarith) (mul_pos hε (by positivity))
  have hw_sum : Summable w := ((summable_geometric_two).mul_left ε).mul_left (2 * K + 1)
  have hw_tsum : ∑' n : ℕ, w n = (2 * K + 1) * (2 * ε) := by
    simp only [w, tsum_mul_left, tsum_geometric_two]; ring
  let term : ℝ → ℕ → ℝ := fun t n ↦ if c n < t then w n else 0
  have hterm_sum : ∀ t : ℝ, Summable (term t) := fun t ↦
    hw_sum.of_nonneg_of_le
      (fun n ↦ by dsimp [term]; split_ifs <;> [exact (hw_pos n).le; exact le_rfl])
      (fun n ↦ by dsimp [term]; split_ifs <;> [exact le_rfl; exact (hw_pos n).le])
  let J : ℝ → ℝ := fun t ↦ ∑' n : ℕ, term t n
  have hJ_nonneg : ∀ t : ℝ, 0 ≤ J t := fun t ↦
    tsum_nonneg fun n ↦ by dsimp [term]; split_ifs <;> [exact (hw_pos n).le; exact le_rfl]
  have hJ_le : ∀ t : ℝ, J t ≤ (2 * K + 1) * (2 * ε) := fun t ↦ by
    rw [← hw_tsum]
    exact (hterm_sum t).tsum_le_tsum
      (fun n ↦ by dsimp [term]; split_ifs <;> [exact le_rfl; exact (hw_pos n).le]) hw_sum
  have hJ_mono : Monotone J := fun s t hst ↦
    (hterm_sum s).tsum_le_tsum
      (fun n ↦ by
        dsimp [term]
        by_cases h1 : c n < s <;> by_cases h2 : c n < t
        · simp [h1, h2]
        · exact absurd (lt_of_lt_of_le h1 hst) h2
        · simp [h1, h2, (hw_pos n).le]
        · simp [h1, h2])
      (hterm_sum t)
  let S : Set ℝ := {t ∈ Set.Icc a b | -ε * (t - a) - J t ≤ φ t - φ a}
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, by linarith [hJ_nonneg a]⟩
  have hSbdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_Icc : t₀ ∈ Set.Icc a b := ⟨le_csSup hSbdd haS, csSup_le ⟨a, haS⟩ fun _ ht ↦ ht.1.2⟩
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro x hx δ hδ
    refine ⟨δ / (K + 1), div_pos hδ (by linarith), fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |φ y - φ x| ≤ K * |y - x| := hLip x hx y hy
      _ < (K + 1) * (δ / (K + 1)) := by
        nlinarith [abs_nonneg (y - x), div_pos hδ (by linarith : 0 < K + 1)]
      _ = δ := by field_simp
  have ht₀S : t₀ ∈ S := by
    refine ⟨ht₀_Icc, ?_⟩
    by_contra hbad
    push Not at hbad
    let η : ℝ := (-ε * (t₀ - a) - J t₀) - (φ t₀ - φ a)
    have hη_eq : η = (-ε * (t₀ - a) - J t₀) - (φ t₀ - φ a) := rfl
    have hη : 0 < η := sub_pos.mpr hbad
    obtain ⟨δ, hδ, hδ_le⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hφ_cont t₀ ht₀_Icc).tendsto (η / 2) (half_pos hη)
    obtain ⟨s, hsS, hst₀⟩ := (lt_csSup_iff hSbdd ⟨a, haS⟩).mp (by linarith : t₀ - δ < t₀)
    have hs_le : s ≤ t₀ := le_csSup hSbdd hsS
    have hdist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_le)]; linarith
    have hφs := hδ_le hsS.1 hdist
    rw [Real.dist_eq, abs_lt] at hφs
    have hJs : J s ≤ J t₀ := hJ_mono hs_le
    have h1 : -ε * (s - a) - J s ≤ φ s - φ a := hsS.2
    have hε_sub : -ε * (t₀ - a) = -ε * (s - a) - ε * (t₀ - s) := by ring
    have hε_nn : 0 ≤ ε * (t₀ - s) := mul_nonneg hε.le (sub_nonneg.mpr hs_le)
    linarith
  have ht₀_eq_b : t₀ = b := by
    by_contra hne
    have ht₀_lt : t₀ < b := lt_of_le_of_ne ht₀_Icc.2 hne
    by_cases ht₀C : t₀ ∈ insert a C
    · obtain ⟨n₀, hn₀⟩ := hc ht₀C
      let hstep : ℝ := min ((b - t₀) / 2) ((ε * (1 / 2 : ℝ) ^ n₀) / 2)
      have hh_pos : 0 < hstep := lt_min (by linarith) (by positivity)
      let t : ℝ := t₀ + hstep
      have ht_Icc : t ∈ Set.Icc a b :=
        ⟨by dsimp [t]; linarith [ht₀_Icc.1],
         by dsimp [t, hstep]; linarith [min_le_left ((b - t₀) / 2) ((ε * (1 / 2 : ℝ) ^ n₀) / 2)]⟩
      have ht_lt : t₀ < t := by dsimp [t]; linarith
      have ht_diff : t - t₀ ≤ ε * (1 / 2 : ℝ) ^ n₀ := by
        dsimp [t, hstep]
        have := min_le_right ((b - t₀) / 2) ((ε * (1 / 2 : ℝ) ^ n₀) / 2); linarith
      have hjump : w n₀ ≤ J t - J t₀ := by
        have hsub : J t - J t₀ = ∑' n : ℕ, (term t n - term t₀ n) :=
          ((hterm_sum t).tsum_sub (hterm_sum t₀)).symm
        have hterm0 : w n₀ = term t n₀ - term t₀ n₀ := by
          have h1 : c n₀ < t := hn₀.symm ▸ ht_lt
          have h2 : ¬ c n₀ < t₀ := hn₀.symm ▸ lt_irrefl t₀
          simp [term, h1, h2]
        rw [hsub, hterm0]
        refine ((hterm_sum t).sub (hterm_sum t₀)).le_tsum n₀ fun n _ ↦ ?_
        dsimp [term]
        by_cases h1 : c n < t <;> by_cases h2 : c n < t₀
        · simp [h1, h2]
        · simp [h1, h2, (hw_pos n).le]
        · exact absurd (lt_of_lt_of_le h2 ht_lt.le) h1
        · simp [h1, h2]
      have hLip_step := hLip t₀ ht₀_Icc t ht_Icc
      rw [abs_of_nonneg (sub_nonneg.mpr ht_lt.le), abs_le] at hLip_step
      have hw_ge : (2 * K + 1) * (t - t₀) ≤ w n₀ :=
        mul_le_mul_of_nonneg_left ht_diff (by linarith)
      have htS : t ∈ S := ⟨ht_Icc, by nlinarith [ht₀S.2, hLip_step.1, hjump, hw_ge]⟩
      exact ht_lt.not_ge (le_csSup hSbdd htS)
    · have ht₀_gt : a < t₀ := lt_of_le_of_ne ht₀_Icc.1 (fun h ↦ ht₀C (Or.inl h.symm))
      obtain ⟨d, hd_nn, hd⟩ := hderiv t₀ ⟨⟨ht₀_gt, ht₀_lt⟩, fun h ↦ ht₀C (Or.inr h)⟩
      have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
      have hev1 := hslope.eventually (Ioi_mem_nhds (by linarith : -ε < d))
      have hev2 : ∀ᶠ t in 𝓝[>] t₀, t < b := nhdsWithin_le_nhds (Iio_mem_nhds ht₀_lt)
      have hev3 : ∀ᶠ t in 𝓝[>] t₀, t₀ < t := self_mem_nhdsWithin
      have : (𝓝[>] t₀).NeBot := nhdsWithin_Ioi_neBot le_rfl
      obtain ⟨t, ⟨ht_slope, ht_ltb⟩, ht_gt⟩ := ((hev1.and hev2).and hev3).exists
      have ht_slope' : -ε < slope φ t₀ t := ht_slope
      rw [slope_def_field] at ht_slope'
      have ht_sub : -ε * (t - t₀) < φ t - φ t₀ := by
        have hpos : 0 < t - t₀ := sub_pos.mpr ht_gt
        have := mul_lt_mul_of_pos_right ht_slope' hpos
        rwa [div_mul_cancel₀ _ hpos.ne'] at this
      have ht_Icc : t ∈ Set.Icc a b := ⟨ht₀_Icc.1.trans ht_gt.le, ht_ltb.le⟩
      have hJ_le' : J t₀ ≤ J t := hJ_mono ht_gt.le
      have htS : t ∈ S := ⟨ht_Icc, by nlinarith [ht₀S.2, ht_sub, hJ_le']⟩
      exact ht_gt.not_ge (le_csSup hSbdd htS)
  have hbS : b ∈ S := ht₀_eq_b ▸ ht₀S
  have h_gap := hbS.2
  have hJb := hJ_le b
  have hcontr : φ a - φ b ≤ ε * (b - a + 4 * K + 2) := by nlinarith [h_gap, hJb]
  have hε_eq : ε * (b - a + 4 * K + 3) = φ a - φ b := by dsimp [ε]; field_simp [hden.ne']
  linarith

/-- If `φ` has a strictly positive derivative `d > 0` at `t₁`, then for all `t₂ > t₁` sufficiently
close, `φ t₂ - φ t₁ ≥ (d / 2) * (t₂ - t₁)`. -/
theorem exists_step_of_hasDerivAt_pos {φ : ℝ → ℝ} {d t₁ : ℝ} (hd_pos : 0 < d)
    (hd : HasDerivAt φ d t₁) :
    ∃ δ > 0, ∀ t₂ ∈ Set.Ioo t₁ (t₁ + δ), (d / 2) * (t₂ - t₁) ≤ φ t₂ - φ t₁ := by
  have hslope := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have hev : {t₂ | d / 2 < slope φ t₁ t₂} ∈ 𝓝[>] t₁ :=
    hslope.eventually (Ioi_mem_nhds (by linarith : d / 2 < d))
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, h⟩ := hev
  refine ⟨δ, hδ, fun t₂ ht₂ ↦ ?_⟩
  have hdist : dist t₂ t₁ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₂.1)]; linarith [ht₂.2]
  have hsl : d / 2 < slope φ t₁ t₂ := h ⟨hdist, ht₂.1⟩
  rw [slope_def_field] at hsl
  have hpos : 0 < t₂ - t₁ := sub_pos.mpr ht₂.1
  have := mul_lt_mul_of_pos_right hsl hpos
  rw [div_mul_cancel₀ _ hpos.ne'] at this
  exact this.le

/-- If `φ` is monotone on `[a, b]` and has a strictly positive derivative at some point
`t₁ ∈ (a, b)`, then `φ a < φ b`. -/
theorem strictMono_step_of_monotone_deriv_pos {φ : ℝ → ℝ} {a b : ℝ}
    (hmono : ∀ x y, a ≤ x → x ≤ y → y ≤ b → φ x ≤ φ y)
    (hderiv : ∃ t₁ ∈ Set.Ioo a b, ∃ d > 0, HasDerivAt φ d t₁) :
    φ a < φ b := by
  obtain ⟨t₁, ht₁, d, hd_pos, hd⟩ := hderiv
  obtain ⟨δ, hδ, hstep⟩ := exists_step_of_hasDerivAt_pos hd_pos hd
  have hm_pos : 0 < min δ (b - t₁) := lt_min hδ (sub_pos.mpr ht₁.2)
  let t₂ : ℝ := t₁ + min δ (b - t₁) / 2
  have ht₂_mem : t₂ ∈ Set.Ioo t₁ (t₁ + δ) :=
    ⟨by dsimp [t₂]; linarith, by dsimp [t₂]; linarith [min_le_left δ (b - t₁)]⟩
  have ht₂_le : t₂ ≤ b := by dsimp [t₂]; linarith [min_le_right δ (b - t₁)]
  have hdiff : 0 < φ t₂ - φ t₁ :=
    lt_of_lt_of_le (mul_pos (half_pos hd_pos) (sub_pos.mpr ht₂_mem.1)) (hstep t₂ ht₂_mem)
  have h1 : φ a ≤ φ t₁ := hmono a t₁ le_rfl ht₁.1.le ht₁.2.le
  have h2 : φ t₂ ≤ φ b := hmono t₂ b (ht₁.1.le.trans ht₂_mem.1.le) ht₂_le le_rfl
  linarith

end CountableMonotonicity

/-! ### 2. Truncated `f`-Image Area and Monotonicity -/

section TruncatedAreaMonotonicity

/-- Vertical excess mass `(1 / t) * ∫ u in Set.Ioi t, heightProfile M u` redistributed onto
`[0, t]` by the truncation `truncSet M t`. -/
noncomputable def truncExcess (M : Set (Fin 2 → ℝ)) (t : ℝ) : ℝ :=
  (1 / t) * ∫ u in Set.Ioi t, heightProfile M u

/-- Definitional expansion of `truncExcess`. -/
theorem truncExcess_def (M : Set (Fin 2 → ℝ)) (t : ℝ) :
    truncExcess M t = (1 / t) * ∫ u in Set.Ioi t, heightProfile M u := by rfl

/-- Area of the coordinatewise `f`-image of `truncSet M t`, expressed as the one-dimensional
integral `∫ x in Set.Ioc 0 t, deriv f x * f (heightProfile M x + truncExcess M t)`. -/
noncomputable def truncImageArea (M : Set (Fin 2 → ℝ)) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Set.Ioc 0 t, deriv f x * f (heightProfile M x + truncExcess M t)

/-- Definitional expansion of `truncImageArea`. -/
theorem truncImageArea_def (M : Set (Fin 2 → ℝ)) (f : ℝ → ℝ) (t : ℝ) :
    truncImageArea M f t =
      ∫ x in Set.Ioc 0 t, deriv f x * f (heightProfile M x + truncExcess M t) := by rfl

private lemma measurable_deriv_pos {f : ℝ → ℝ} (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) :
    Measurable fun x : ℝ ↦ if 0 < x then deriv f x else 0 := by
  let g : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioi (0 : ℝ) then deriv f x else 0
  have hd_cont : ContinuousOn (deriv f) (Set.Ioi 0) :=
    hf_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have h1 : Measurable ((Set.Ioi (0 : ℝ)).domRestrict g) := by
    have heq : (Set.Ioi (0 : ℝ)).domRestrict g = (Set.Ioi (0 : ℝ)).domRestrict (deriv f) := by
      ext ⟨x, hx⟩; simp only [Set.domRestrict_apply, g]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
    rw [heq]; exact hd_cont.domRestrict.measurable
  have h2 : Measurable ((Set.Ioi (0 : ℝ))ᶜ.domRestrict g) := by
    have heq : (Set.Ioi (0 : ℝ))ᶜ.domRestrict g = fun _ ↦ 0 := by
      ext ⟨x, hx⟩; simp only [Set.domRestrict_apply, g]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
    rw [heq]; exact measurable_const
  exact measurable_of_restrict_of_restrict_compl measurableSet_Ioi h1 h2

private lemma measurable_f_nonneg {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0)) :
    Measurable fun y : ℝ ↦ if 0 ≤ y then f y else 0 := by
  let g : ℝ → ℝ := fun y ↦ if y ∈ Set.Ici (0 : ℝ) then f y else 0
  have h1 : Measurable ((Set.Ici (0 : ℝ)).domRestrict g) := by
    have heq : (Set.Ici (0 : ℝ)).domRestrict g = (Set.Ici (0 : ℝ)).domRestrict f := by
      ext ⟨y, hy⟩; simp only [Set.domRestrict_apply, g]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
    rw [heq]; exact hf_cont.domRestrict.measurable
  have h2 : Measurable ((Set.Ici (0 : ℝ))ᶜ.domRestrict g) := by
    have heq : (Set.Ici (0 : ℝ))ᶜ.domRestrict g = fun _ ↦ 0 := by
      ext ⟨y, hy⟩; simp only [Set.domRestrict_apply, g]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hy
    rw [heq]; exact measurable_const
  exact measurable_of_restrict_of_restrict_compl measurableSet_Ici h1 h2

/-- If an orthant-monotone set `M` is contained in `orthantBox ![X, Y]`, then its coordinatewise
image under a strictly increasing map `f` on `[0, ∞)` with `f 0 = 0` has finite Lebesgue
measure. -/
theorem volume_image_ne_top_of_subset_orthantBox {M : Set (Fin 2 → ℝ)} {X Y : ℝ}
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y])
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_mono : StrictMonoOn f (Set.Ici 0)) :
    volume ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) ≠ ⊤ := by
  let B : ℝ := max (max X Y) 0
  have hB : 0 ≤ B := le_max_right _ _
  have hsub : (fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M ⊆ orthantCube (f B) 2 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_orthantCube]
    intro i
    have hpi := mem_orthantBox.mp (hM_sub hp) i
    have hpi_le : p i ≤ B := by
      fin_cases i
      · exact hpi.2.trans ((le_max_left X Y).trans (le_max_left _ 0))
      · exact hpi.2.trans ((le_max_right X Y).trans (le_max_left _ 0))
    have hp0 : 0 ≤ p i := hM_mono.nonneg hp i
    exact ⟨hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hp0) hp0,
      hf_mono.monotoneOn (mem_Ici.mpr hp0) (mem_Ici.mpr hB) hpi_le⟩
  exact ((measure_mono hsub).trans_lt (isCompact_orthantCube (f B) 2).measure_lt_top).ne

private lemma integrableOn_deriv_mul_heightProfile_add {M : Set (Fin 2 → ℝ)} (hM_vol : volume M ≠ ⊤)
    (hM_mono : IsOrthantMonotone M) {B : ℝ} (hB : ∀ x, heightProfile M x ≤ B)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    IntegrableOn (fun x ↦ deriv f x * f (heightProfile M x + c)) (Set.Ioc 0 t) volume := by
  have hae_meas : AEStronglyMeasurable (fun x ↦ deriv f x * f (heightProfile M x + c))
      (volume.restrict (Set.Ioc 0 t)) := by
    have hm_tot : Measurable (fun x ↦ (if 0 < x then deriv f x else 0) *
        (if 0 ≤ heightProfile M x + c then f (heightProfile M x + c) else 0)) :=
      (measurable_deriv_pos hf_c1).mul
        ((measurable_f_nonneg hf_cont).comp ((measurable_heightProfile hM_vol hM_mono).add
          measurable_const))
    refine hm_tot.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioc
      fun x hx ↦ ?_)
    simp [hx.1, add_nonneg (heightProfile_nonneg hM_vol hM_mono x) hc]
  have hB_nn : 0 ≤ B + c := add_nonneg ((heightProfile_nonneg hM_vol hM_mono 0).trans (hB 0)) hc
  refine ((integrableOn_deriv_Ioc hf_cont hf_c1 hf_mono ht).mul_const (f (B + c))).mono'
    hae_meas (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_)
  have hd_nn := deriv_nonneg_of_strictMonoOn hf_mono hx.1
  have hgx_nn := add_nonneg (heightProfile_nonneg hM_vol hM_mono x) hc
  have hf_nn := hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgx_nn) hgx_nn
  have hf_le := hf_mono.monotoneOn (mem_Ici.mpr hgx_nn) (mem_Ici.mpr hB_nn)
    (add_le_add (hB x) le_rfl)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd_nn hf_nn)]
  exact mul_le_mul_of_nonneg_left hf_le hd_nn

/-- Real-valued area of the coordinatewise `f`-image of `truncSet M t` equals `truncImageArea M f t`
for `t > 0`. -/
theorem volume_real_image_truncSet_eq {M : Set (Fin 2 → ℝ)} {X Y t : ℝ} (hM_closed : IsClosed M)
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) (hY : 0 ≤ Y)
    (ht : 0 < t) {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0)) :
    volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' truncSet M t) =
      truncImageArea M f t := by
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  let K := truncSet M t
  have hK_cpt := isCompact_truncSet hM_closed hM_mono hM_sub hY ht.le
  have hK_mono := isOrthantMonotone_truncSet hM_mono hM_sub ht.le
  have h_fin := volume_image_ne_top_of_subset_orthantBox hK_mono
    (truncSet_subset_orthantBox hM_closed hM_mono hM_sub hY ht.le) hf0 hf_mono
  obtain ⟨hint_ioi, hvol⟩ := volume_image_two_real_eq_integral
    (isClosed_truncSet hM_closed hM_mono hM_sub t) hK_cpt.measure_lt_top.ne hK_mono
    hf0 hf_cont hf_c1 hf_mono h_fin
  rw [hvol, ← Set.Ioc_union_Ioi_eq_Ioi ht.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hint_ioi.mono_set Set.Ioc_subset_Ioi_self)
    (hint_ioi.mono_set (Set.Ioi_subset_Ioi ht.le))]
  have h_tail : ∫ x in Set.Ioi t, deriv f x * f (heightProfile K x) =
      ∫ _ in Set.Ioi t, (0 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [heightProfile_truncSet_eq hM_vol hM_mono ht.le (ht.trans hx), truncProfile_of_gt hx, hf0,
        mul_zero]
  rw [h_tail, integral_zero, add_zero, truncImageArea_def]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
  rw [heightProfile_truncSet_eq hM_vol hM_mono ht.le hx.1, truncProfile_of_le hx.2, truncExcess_def]

/-- `truncExcess M t` is nonnegative for `0 ≤ t` whenever `M` has finite volume and is
orthant-monotone. -/
theorem truncExcess_nonneg {M : Set (Fin 2 → ℝ)} (hM_vol : volume M ≠ ⊤)
    (hM_mono : IsOrthantMonotone M) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ truncExcess M t := by
  rw [truncExcess_def]
  exact mul_nonneg (one_div_nonneg.mpr ht)
    (integral_nonneg fun u ↦ heightProfile_nonneg hM_vol hM_mono u)

/-- For `t > 0`, the vertical truncation excess `truncExcess M t` is at most `volume.real M / t`. -/
theorem truncExcess_le_volume_div {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M) {t : ℝ} (ht : 0 < t) :
    truncExcess M t ≤ volume.real M / t := by
  rw [truncExcess_def, one_div, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ ht.le
  rw [volume_real_two_eq_integral_heightProfile hM_closed hM_vol hM_mono]
  exact setIntegral_mono_set (integrableOn_heightProfile_Ioi hM_closed hM_vol hM_mono)
    (Filter.Eventually.of_forall fun u ↦ heightProfile_nonneg hM_vol hM_mono u)
    (Set.Ioi_subset_Ioi ht.le).eventuallySubset

/-- `truncExcess M` is antitone on `(0, ∞)` for any closed finite-volume orthant-monotone set
`M`. -/
theorem truncExcess_antitoneOn {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M) :
    AntitoneOn (truncExcess M) (Set.Ioi 0) := by
  intro s hs t _ hst
  rw [truncExcess_def, truncExcess_def]
  have hint := integrableOn_heightProfile_Ioi hM_closed hM_vol hM_mono
  have hle_int := setIntegral_mono_set (hint.mono_set (Set.Ioi_subset_Ioi hs.le))
    (Filter.Eventually.of_forall fun u ↦ heightProfile_nonneg hM_vol hM_mono u)
    (Set.Ioi_subset_Ioi hst).eventuallySubset
  have hnn_int : 0 ≤ ∫ u in Set.Ioi t, heightProfile M u :=
    integral_nonneg fun u ↦ heightProfile_nonneg hM_vol hM_mono u
  exact mul_le_mul (one_div_le_one_div_of_le hs hst) hle_int hnn_int (one_div_nonneg.mpr hs.le)

/-- For `M ⊆ orthantBox ![X, Y]` with `0 ≤ Y`, the tail integral
`t ↦ ∫ u in Set.Ioi t, heightProfile M u` is `Y`-Lipschitz on `[0, ∞)`. -/
theorem tailIntegral_lipschitz {M : Set (Fin 2 → ℝ)} {X Y s t : ℝ} (hM_closed : IsClosed M)
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) (hY : 0 ≤ Y)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |(∫ u in Set.Ioi t, heightProfile M u) - ∫ u in Set.Ioi s, heightProfile M u| ≤
      Y * |t - s| := by
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  have hint := integrableOn_heightProfile_Ioi hM_closed hM_vol hM_mono
  have h_le : ∀ s₁ s₂, 0 ≤ s₁ → s₁ ≤ s₂ →
      (∫ u in Set.Ioi s₁, heightProfile M u) - ∫ u in Set.Ioi s₂, heightProfile M u ≤
        Y * (s₂ - s₁) := by
    intro s₁ s₂ hs₁ hst
    have hint_ioc : IntegrableOn (heightProfile M) (Set.Ioc s₁ s₂) volume :=
      hint.mono_set fun _ hx ↦ lt_of_le_of_lt hs₁ hx.1
    have hsplit : ∫ u in Set.Ioi s₁, heightProfile M u =
        (∫ u in Set.Ioc s₁ s₂, heightProfile M u) + ∫ u in Set.Ioi s₂, heightProfile M u := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hst]
      exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_ioc
        (hint.mono_set (Set.Ioi_subset_Ioi (hs₁.trans hst)))
    have hle := setIntegral_mono_on hint_ioc
      (integrableOn_const (by simp)) measurableSet_Ioc fun u _ ↦
      heightProfile_le_of_subset_orthantBox hM_sub hY u
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hst, mul_comm] at hle
    linarith
  rcases le_total s t with hst | hts
  · have hle_int := setIntegral_mono_set (hint.mono_set (Set.Ioi_subset_Ioi hs))
      (Filter.Eventually.of_forall fun u ↦ heightProfile_nonneg hM_vol hM_mono u)
      (Set.Ioi_subset_Ioi hst).eventuallySubset
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_int), abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h_le s t hs hst
  · have hle_int := setIntegral_mono_set (hint.mono_set (Set.Ioi_subset_Ioi ht))
      (Filter.Eventually.of_forall fun u ↦ heightProfile_nonneg hM_vol hM_mono u)
      (Set.Ioi_subset_Ioi hts).eventuallySubset
    rw [abs_of_nonneg (sub_nonneg.mpr hle_int), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h_le t s ht hts

/-- On `[T, ∞)` with `0 < T`, `truncExcess M` is Lipschitz with constant
`volume.real M / T ^ 2 + Y / T` when `M ⊆ orthantBox ![X, Y]`. -/
theorem truncExcess_lipschitz {M : Set (Fin 2 → ℝ)} {X Y T s t : ℝ}
    (hM_closed : IsClosed M) (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y])
    (hY : 0 ≤ Y) (hT : 0 < T) (hs : T ≤ s) (ht : T ≤ t) :
    |truncExcess M t - truncExcess M s| ≤ (volume.real M / T ^ 2 + Y / T) * |t - s| := by
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  have h_le : ∀ s₁ s₂, T ≤ s₁ → s₁ ≤ s₂ →
      truncExcess M s₁ - truncExcess M s₂ ≤ (volume.real M / T ^ 2 + Y / T) * (s₂ - s₁) := by
    intro s₁ s₂ hs₁ hst
    have hs₁_pos := lt_of_lt_of_le hT hs₁
    have hs₂_pos := hs₁_pos.trans_le hst
    have hint := integrableOn_heightProfile_Ioi hM_closed hM_vol hM_mono
    have hint_ioc : IntegrableOn (heightProfile M) (Set.Ioc s₁ s₂) volume :=
      hint.mono_set fun _ hx ↦ hs₁_pos.trans hx.1
    have hsplit : ∫ u in Set.Ioi s₁, heightProfile M u =
        (∫ u in Set.Ioc s₁ s₂, heightProfile M u) + ∫ u in Set.Ioi s₂, heightProfile M u := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hst]
      exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_ioc
        (hint.mono_set (Set.Ioi_subset_Ioi hs₂_pos.le))
    have h_id : truncExcess M s₁ - truncExcess M s₂ =
        (1 / s₁ - 1 / s₂) * (∫ u in Set.Ioi s₂, heightProfile M u) +
          (1 / s₁) * (∫ u in Set.Ioc s₁ s₂, heightProfile M u) := by
      rw [truncExcess_def, truncExcess_def, hsplit]; ring
    have h_inv : 1 / s₁ - 1 / s₂ ≤ (s₂ - s₁) / T ^ 2 := by
      have heq : 1 / s₁ - 1 / s₂ = (s₂ - s₁) / (s₁ * s₂) := by
        field_simp [hs₁_pos.ne', hs₂_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hst) (sq_pos_of_pos hT)
        (by nlinarith : T ^ 2 ≤ s₁ * s₂)
    have h_tail : ∫ u in Set.Ioi s₂, heightProfile M u ≤ volume.real M := by
      rw [volume_real_two_eq_integral_heightProfile hM_closed hM_vol hM_mono]
      exact setIntegral_mono_set hint
        (Filter.Eventually.of_forall fun u ↦ heightProfile_nonneg hM_vol hM_mono u)
        (Set.Ioi_subset_Ioi hs₂_pos.le).eventuallySubset
    have h_mid : ∫ u in Set.Ioc s₁ s₂, heightProfile M u ≤ Y * (s₂ - s₁) := by
      have hle := setIntegral_mono_on hint_ioc
        (integrableOn_const (by simp)) measurableSet_Ioc fun u _ ↦
        heightProfile_le_of_subset_orthantBox hM_sub hY u
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hst] at hle; linarith
    have h1 := mul_le_mul h_inv h_tail
      (integral_nonneg fun u ↦ heightProfile_nonneg hM_vol hM_mono u)
      (div_nonneg (sub_nonneg.mpr hst) (sq_nonneg T))
    have h2 := mul_le_mul (one_div_le_one_div_of_le hT hs₁) h_mid
      (integral_nonneg fun u ↦ heightProfile_nonneg hM_vol hM_mono u) (one_div_nonneg.mpr hT.le)
    have hrhs : (s₂ - s₁) / T ^ 2 * volume.real M + (1 / T) * (Y * (s₂ - s₁)) =
        (volume.real M / T ^ 2 + Y / T) * (s₂ - s₁) := by ring
    rw [h_id, ← hrhs]
    exact add_le_add h1 h2
  rcases le_total s t with hst | hts
  · have hanti := truncExcess_antitoneOn hM_closed hM_vol hM_mono (lt_of_lt_of_le hT hs)
      (lt_of_lt_of_le hT ht) hst
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hanti), abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h_le s t hs hst
  · have hanti := truncExcess_antitoneOn hM_closed hM_vol hM_mono (lt_of_lt_of_le hT ht)
      (lt_of_lt_of_le hT hs) hts
    rw [abs_of_nonneg (sub_nonneg.mpr hanti), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h_le t s ht hts

private lemma abs_sub_le_deriv_mul_of_concave {f : ℝ → ℝ} (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0)) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {u v : ℝ} (hu : c₀ ≤ u) (hv : c₀ ≤ v) :
    |f v - f u| ≤ deriv f c₀ * |v - u| := by
  have hconc_ioi : ConcaveOn ℝ (Set.Ioi 0) f := hf_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)
  have hdiff : ∀ z ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f z := fun z hz ↦
    (hf_c1.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hz)
  have hanti : AntitoneOn (deriv f) (Set.Ioi 0) := hconc_ioi.antitoneOn_deriv hdiff
  have hd₀_nn := (deriv_pos_of_strictMono_concave hf_c1 hf_mono hf_conc hc₀).le
  have hLip : LipschitzOnWith (Real.nnabs (deriv f c₀)) f (Set.Ici c₀) := by
    refine (convex_Ici c₀).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun z hz ↦ (hdiff z (lt_of_lt_of_le hc₀ hz)).hasDerivAt.hasDerivWithinAt) fun z hz ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs, Real.norm_eq_abs,
      abs_of_nonneg (deriv_nonneg_of_strictMonoOn hf_mono (lt_of_lt_of_le hc₀ hz)),
      abs_of_nonneg hd₀_nn]
    exact hanti hc₀ (lt_of_lt_of_le hc₀ hz) hz
  have hdist := lipschitzOnWith_iff_dist_le_mul.mp hLip v hv u hu
  rwa [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hd₀_nn] at hdist

private lemma truncImageArea_sub_abs_le {M : Set (Fin 2 → ℝ)} {X Y T s₁ s₂ M_diff : ℝ}
    (hM_closed : IsClosed M) (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y])
    (hY : 0 ≤ Y) (hT : 0 < T) (hs₁ : T ≤ s₁) (hle : s₁ ≤ s₂)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_gap : ∀ x ∈ Set.Ioc 0 s₁,
      |f (heightProfile M x + truncExcess M s₂) - f (heightProfile M x + truncExcess M s₁)| ≤
        M_diff) :
    |truncImageArea M f s₂ - truncImageArea M f s₁| ≤
      M_diff * f s₁ + deriv f T * f (Y + volume.real M / T) * (s₂ - s₁) := by
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  have hs₁_pos := lt_of_lt_of_le hT hs₁
  have hs₂_pos := hs₁_pos.trans_le hle
  have hB := heightProfile_le_of_subset_orthantBox hM_sub hY
  have hint_t := integrableOn_deriv_mul_heightProfile_add hM_vol hM_mono hB hf0 hf_cont hf_c1
    hf_mono (truncExcess_nonneg hM_vol hM_mono hs₂_pos.le) hs₂_pos.le
  have hint_s := integrableOn_deriv_mul_heightProfile_add hM_vol hM_mono hB hf0 hf_cont hf_c1
    hf_mono (truncExcess_nonneg hM_vol hM_mono hs₁_pos.le) hs₁_pos.le
  have hunion : Set.Ioc 0 s₂ = Set.Ioc 0 s₁ ∪ Set.Ioc s₁ s₂ :=
    (Set.Ioc_union_Ioc_eq_Ioc hs₁_pos.le hle).symm
  have hsplit : truncImageArea M f s₂ - truncImageArea M f s₁ =
      (∫ x in Set.Ioc 0 s₁, deriv f x * (f (heightProfile M x + truncExcess M s₂) -
        f (heightProfile M x + truncExcess M s₁))) +
      ∫ x in Set.Ioc s₁ s₂, deriv f x * f (heightProfile M x + truncExcess M s₂) := by
    rw [truncImageArea_def, truncImageArea_def, hunion,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_t.mono_set (Set.Ioc_subset_Ioc_right hle))
        (hint_t.mono_set (Set.Ioc_subset_Ioc_left hs₁_pos.le))]
    have hsub : (∫ x in Set.Ioc 0 s₁, deriv f x * f (heightProfile M x + truncExcess M s₂)) -
        (∫ x in Set.Ioc 0 s₁, deriv f x * f (heightProfile M x + truncExcess M s₁)) =
        ∫ x in Set.Ioc 0 s₁, deriv f x * (f (heightProfile M x + truncExcess M s₂) -
          f (heightProfile M x + truncExcess M s₁)) := by
      rw [← integral_sub (hint_t.mono_set (Set.Ioc_subset_Ioc_right hle)) hint_s]
      exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by ring
    linarith
  have hint1 : IntegrableOn (fun x ↦ deriv f x * (f (heightProfile M x + truncExcess M s₂) -
      f (heightProfile M x + truncExcess M s₁))) (Set.Ioc 0 s₁) volume :=
    ((hint_t.mono_set (Set.Ioc_subset_Ioc_right hle)).sub hint_s).congr_fun
      (fun x _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
  have hterm1 : ‖∫ x in Set.Ioc 0 s₁, deriv f x * (f (heightProfile M x + truncExcess M s₂) -
      f (heightProfile M x + truncExcess M s₁))‖ ≤ M_diff * f s₁ := by
    have hle_int := setIntegral_mono_on hint1.norm
      ((integrableOn_deriv_Ioc hf_cont hf_c1 hf_mono hs₁_pos.le).const_mul M_diff)
      measurableSet_Ioc fun x hx ↦ by
        have hd_nn := deriv_nonneg_of_strictMonoOn hf_mono hx.1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd_nn, mul_comm M_diff]
        exact mul_le_mul_of_nonneg_left (hf_gap x hx) hd_nn
    rw [integral_const_mul, integral_deriv_Ioc_eq hf0 hf_cont hf_c1 hf_mono hs₁_pos.le] at hle_int
    exact (norm_integral_le_integral_norm _).trans hle_int
  let B := Y + volume.real M / T
  have hB_nn : 0 ≤ B := add_nonneg hY (div_nonneg MeasureTheory.measureReal_nonneg hT.le)
  have hanti_f' : AntitoneOn (deriv f) (Set.Ioi 0) :=
    (hf_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)).antitoneOn_deriv fun z hz ↦
      (hf_c1.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hz)
  have hterm2 : ‖∫ x in Set.Ioc s₁ s₂, deriv f x * f (heightProfile M x + truncExcess M s₂)‖ ≤
      deriv f T * f B * (s₂ - s₁) := by
    have hint2 := hint_t.mono_set (Set.Ioc_subset_Ioc_left hs₁_pos.le)
    have hle_int : ∫ x in Set.Ioc s₁ s₂,
        ‖deriv f x * f (heightProfile M x + truncExcess M s₂)‖ ≤
        ∫ _ in Set.Ioc s₁ s₂, deriv f T * f B := by
      refine setIntegral_mono_on hint2.norm (integrableOn_const (by simp)) measurableSet_Ioc
        fun x hx ↦ ?_
      have hxT : T ≤ x := hs₁.trans hx.1.le
      have hd_le := hanti_f' hT (lt_of_lt_of_le hT hxT) hxT
      have hd_nn := deriv_nonneg_of_strictMonoOn hf_mono (lt_of_lt_of_le hT hxT)
      have hgx_nn := add_nonneg (heightProfile_nonneg hM_vol hM_mono x)
        (truncExcess_nonneg hM_vol hM_mono hs₂_pos.le)
      have hgx_le : heightProfile M x + truncExcess M s₂ ≤ B :=
        add_le_add (hB x) ((truncExcess_le_volume_div hM_closed hM_vol hM_mono hs₂_pos).trans
          (div_le_div_of_nonneg_left MeasureTheory.measureReal_nonneg hT (hs₁.trans hle)))
      have hf_le := hf_mono.monotoneOn (mem_Ici.mpr hgx_nn) (mem_Ici.mpr hB_nn) hgx_le
      have hf_nn := hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hgx_nn) hgx_nn
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd_nn hf_nn)]
      exact mul_le_mul hd_le hf_le hf_nn
        (deriv_pos_of_strictMono_concave hf_c1 hf_mono hf_conc hT).le
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle, mul_comm] at hle_int
    exact (norm_integral_le_integral_norm _).trans hle_int
  rw [hsplit]
  have hnorm := norm_add_le
    (∫ x in Set.Ioc 0 s₁, deriv f x * (f (heightProfile M x + truncExcess M s₂) -
      f (heightProfile M x + truncExcess M s₁)))
    (∫ x in Set.Ioc s₁ s₂, deriv f x * f (heightProfile M x + truncExcess M s₂))
  simp only [Real.norm_eq_abs] at hnorm hterm1 hterm2
  dsimp only [B] at hterm2
  linarith

/-- On `[T, ∞)` with `0 < T`, `t ↦ truncImageArea M f t` is continuous. -/
theorem continuousOn_truncImageArea {M : Set (Fin 2 → ℝ)} {X Y T : ℝ} (hM_closed : IsClosed M)
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) (hY : 0 ≤ Y)
    (hT : 0 < T) {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) :
    ContinuousOn (truncImageArea M f) (Set.Ici T) := by
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  let B := Y + volume.real M / T
  have hB_nn : 0 ≤ B := add_nonneg hY (div_nonneg MeasureTheory.measureReal_nonneg hT.le)
  have huc := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := B)).uniformContinuousOn_of_continuous
      (hf_cont.mono Icc_subset_Ici_self))
  let M_f := f (t₀ + 1) + 1
  have hMf_pos : 0 < M_f := by
    have ht₀1 : 0 ≤ t₀ + 1 := by linarith [mem_Ici.mp ht₀]
    have := hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht₀1) ht₀1; linarith
  let ε₁ := ε / (2 * M_f)
  obtain ⟨δ₀, hδ₀, huc_δ⟩ := huc ε₁ (div_pos hε (by positivity))
  let L_c := volume.real M / T ^ 2 + Y / T
  let M_tail := deriv f T * f B + 1
  have hMtail_pos : 0 < M_tail := by
    have hdT := (deriv_pos_of_strictMono_concave hf_c1 hf_mono hf_conc hT).le
    have hfB := hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hB_nn) hB_nn
    linarith [mul_nonneg hdT hfB]
  let δ := min 1 (min (δ₀ / (L_c + 1)) (ε / (2 * M_tail)))
  have hδ : 0 < δ := lt_min zero_lt_one
    (lt_min (div_pos hδ₀ (by linarith [show 0 ≤ L_c by positivity])) (div_pos hε (by positivity)))
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h_pair : ∀ s₁ s₂, T ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t₀ + 1 → s₂ - s₁ < δ →
      |truncImageArea M f s₂ - truncImageArea M f s₁| < ε := by
    intro s₁ s₂ hs₁ hle hs₂_le hds
    have hgap_c : |truncExcess M s₂ - truncExcess M s₁| < δ₀ := by
      have h1 := truncExcess_lipschitz hM_closed hM_mono hM_sub hY hT hs₁ (hs₁.trans hle)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h1
      have h2 := hds.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hLc1_pos : 0 < L_c + 1 := by linarith [show 0 ≤ L_c by positivity]
      calc |truncExcess M s₂ - truncExcess M s₁| ≤ L_c * (s₂ - s₁) := h1
        _ ≤ (L_c + 1) * (s₂ - s₁) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hle)
        _ < (L_c + 1) * (δ₀ / (L_c + 1)) := mul_lt_mul_of_pos_left h2 hLc1_pos
        _ = δ₀ := mul_div_cancel₀ δ₀ hLc1_pos.ne'
    have hB_in : ∀ s ≥ T, ∀ x, heightProfile M x + truncExcess M s ∈ Set.Icc 0 B := fun s hs x ↦
      ⟨add_nonneg (heightProfile_nonneg hM_vol hM_mono x)
        (truncExcess_nonneg hM_vol hM_mono (hT.le.trans hs)),
       add_le_add (heightProfile_le_of_subset_orthantBox hM_sub hY x)
         ((truncExcess_le_volume_div hM_closed hM_vol hM_mono (lt_of_lt_of_le hT hs)).trans
           (div_le_div_of_nonneg_left MeasureTheory.measureReal_nonneg hT hs))⟩
    have hsub := truncImageArea_sub_abs_le hM_closed hM_mono hM_sub hY hT hs₁ hle
      hf0 hf_cont hf_c1 hf_mono hf_conc fun x _ ↦
        (huc_δ _ (hB_in s₂ (hs₁.trans hle) x) _ (hB_in s₁ hs₁ x)
          (by simpa [Real.dist_eq] using hgap_c)).le
    have hfs₁ : f s₁ ≤ f (t₀ + 1) := hf_mono.monotoneOn
      (mem_Ici.mpr (hT.le.trans hs₁)) (mem_Ici.mpr (by linarith [mem_Ici.mp ht₀]))
      (hle.trans hs₂_le)
    have h1 : ε₁ * f s₁ < ε / 2 := by
      have : ε₁ * f s₁ ≤ ε₁ * f (t₀ + 1) := mul_le_mul_of_nonneg_left hfs₁
        (div_nonneg hε.le (by positivity))
      have hlt : ε₁ * f (t₀ + 1) < ε / 2 := by
        dsimp [ε₁]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [show f (t₀ + 1) < M_f by dsimp [M_f]; linarith]
      exact this.trans_lt hlt
    have h2 : deriv f T * f B * (s₂ - s₁) < ε / 2 := by
      have hds' := hds.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      calc deriv f T * f B * (s₂ - s₁) ≤ M_tail * (s₂ - s₁) :=
            mul_le_mul_of_nonneg_right (by dsimp [M_tail]; linarith) (sub_nonneg.mpr hle)
        _ < M_tail * (ε / (2 * M_tail)) := mul_lt_mul_of_pos_left hds' hMtail_pos
        _ = ε / 2 := by field_simp [hMtail_pos.ne']
    linarith
  rcases le_total t t₀ with hle | hle
  · rw [abs_sub_comm]
    refine h_pair t t₀ ht hle (by linarith [mem_Ici.mp ht₀]) ?_
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
  · have hd := hdist
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hd
    exact h_pair t₀ t ht₀ hle (by linarith [hd.trans_le (min_le_left _ _)]) hd

/-- Whenever `0 < truncExcess M b` and `T ≤ b`, `truncImageArea M f` is Lipschitz on `[T, b]`. -/
theorem lipschitzOn_truncImageArea {M : Set (Fin 2 → ℝ)} {X Y T b : ℝ} (hM_closed : IsClosed M)
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) (hY : 0 ≤ Y)
    (hT : 0 < T) (hb : T ≤ b) (hcb : 0 < truncExcess M b)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f) :
    ∃ K ≥ 0, ∀ s ∈ Set.Icc T b, ∀ t ∈ Set.Icc T b,
      |truncImageArea M f t - truncImageArea M f s| ≤ K * |t - s| := by
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  let c₀ := truncExcess M b
  let L_c := volume.real M / T ^ 2 + Y / T
  let K : ℝ := deriv f c₀ * L_c * f b + deriv f T * f (Y + volume.real M / T)
  have hB_nn : 0 ≤ Y + volume.real M / T :=
    add_nonneg hY (div_nonneg MeasureTheory.measureReal_nonneg hT.le)
  have hfb_nn : 0 ≤ f b := hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr (hT.le.trans hb)) (hT.le.trans hb)
  have hfB_nn : 0 ≤ f (Y + volume.real M / T) :=
    hf0 ▸ hf_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hB_nn) hB_nn
  have hK_nn : 0 ≤ K :=
    add_nonneg
      (mul_nonneg (mul_nonneg (deriv_pos_of_strictMono_concave hf_c1 hf_mono hf_conc hcb).le
        (by positivity)) hfb_nn)
      (mul_nonneg (deriv_pos_of_strictMono_concave hf_c1 hf_mono hf_conc hT).le hfB_nn)
  refine ⟨K, hK_nn, fun s hs t ht ↦ ?_⟩
  have h_le : ∀ s₁ s₂, s₁ ∈ Set.Icc T b → s₂ ∈ Set.Icc T b → s₁ ≤ s₂ →
      |truncImageArea M f s₂ - truncImageArea M f s₁| ≤ K * (s₂ - s₁) := by
    intro s₁ s₂ hs₁ hs₂ hle
    have hgap_c := truncExcess_lipschitz hM_closed hM_mono hM_sub hY hT hs₁.1 hs₂.1
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hgap_c
    have hc₁ := truncExcess_antitoneOn hM_closed hM_vol hM_mono (lt_of_lt_of_le hT hs₁.1)
      (lt_of_lt_of_le hT hb) hs₁.2
    have hc₂ := truncExcess_antitoneOn hM_closed hM_vol hM_mono (lt_of_lt_of_le hT hs₂.1)
      (lt_of_lt_of_le hT hb) hs₂.2
    have hMd : 0 ≤ deriv f c₀ * L_c * (s₂ - s₁) :=
      mul_nonneg (mul_nonneg (deriv_pos_of_strictMono_concave hf_c1 hf_mono hf_conc hcb).le
        (by positivity)) (sub_nonneg.mpr hle)
    have hsub := truncImageArea_sub_abs_le (M_diff := deriv f c₀ * L_c * (s₂ - s₁))
      hM_closed hM_mono hM_sub hY hT hs₁.1 hle hf0 hf_cont hf_c1 hf_mono hf_conc fun x _ ↦ by
        have hlip_f := abs_sub_le_deriv_mul_of_concave hf_c1 hf_mono hf_conc hcb
          (le_add_of_nonneg_of_le (heightProfile_nonneg hM_vol hM_mono x) hc₁)
          (le_add_of_nonneg_of_le (heightProfile_nonneg hM_vol hM_mono x) hc₂)
        have heq : (heightProfile M x + truncExcess M s₂) -
            (heightProfile M x + truncExcess M s₁) = truncExcess M s₂ - truncExcess M s₁ := by
          ring
        rw [heq] at hlip_f
        exact hlip_f.trans ((mul_le_mul_of_nonneg_left hgap_c
          (deriv_pos_of_strictMono_concave hf_c1 hf_mono hf_conc hcb).le).trans_eq (by ring))
    have hfs₁ := hf_mono.monotoneOn (mem_Ici.mpr (hT.le.trans hs₁.1))
      (mem_Ici.mpr (hT.le.trans hb)) hs₁.2
    have h1 := mul_le_mul_of_nonneg_left hfs₁ hMd
    nlinarith [show deriv f c₀ * L_c * (s₂ - s₁) * f b +
      deriv f T * f (Y + volume.real M / T) * (s₂ - s₁) = K * (s₂ - s₁) by dsimp [K]; ring]
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact h_le s t hs ht hst
  · rw [abs_sub_comm (truncImageArea M f t), abs_sub_comm t s,
      abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h_le t s ht hs hts

/-- The set of discontinuity points of `heightProfile M` on `(0, ∞)` is countable. -/
theorem countable_not_continuousAt_heightProfile {M : Set (Fin 2 → ℝ)} (hM_vol : volume M ≠ ⊤)
    (hM_mono : IsOrthantMonotone M) :
    Set.Countable {t : ℝ | t ∈ Set.Ioi (0 : ℝ) ∧ ¬ ContinuousAt (heightProfile M) t} := by
  refine Set.Countable.mono (fun t ht ↦ ?_)
    (heightProfile_antitoneOn hM_vol hM_mono).countable_not_continuousWithinAt
  exact ⟨ht.1, fun hcont ↦ ht.2 ((continuousWithinAt_iff_continuousAt
    (isOpen_Ioi.mem_nhds ht.1)).mp hcont)⟩

/-- At any cutoff `t > 0`, the inscribed rectangle `[0, t] × [0, g_t(t)]` inside `truncSet M t`
has area `t * (heightProfile M t + truncExcess M t) ≤ volume.real M`. -/
theorem mul_truncProfile_self_le_volume_real {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M) {t : ℝ} (ht : 0 < t) :
    t * (heightProfile M t + truncExcess M t) ≤ volume.real M := by
  rw [volume_real_two_eq_integral_heightProfile hM_closed hM_vol hM_mono]
  have hint := integrableOn_heightProfile_Ioi hM_closed hM_vol hM_mono
  rw [← Set.Ioc_union_Ioi_eq_Ioi ht.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
    (hint.mono_set (Set.Ioi_subset_Ioi ht.le))]
  have hle : t * heightProfile M t ≤ ∫ x in Set.Ioc 0 t, heightProfile M x := by
    have hconst := setIntegral_mono_on (integrableOn_const (by simp))
      (hint.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun x hx ↦
      heightProfile_antitoneOn hM_vol hM_mono hx.1 ht hx.2
    simpa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht.le] using hconst
  rw [truncExcess_def, mul_add, ← mul_assoc, mul_one_div_cancel ht.ne', one_mul]
  exact add_le_add hle le_rfl

/-- Away from the countable discontinuity set of `heightProfile M`, `truncImageArea M f` is
differentiable at `t₀ ∈ (T, b)` with derivative bounded below by the positive elasticity gap. -/
theorem hasDerivAt_truncImageArea {M : Set (Fin 2 → ℝ)} {X Y b t₀ : ℝ} (hM_closed : IsClosed M)
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) (hY : 0 ≤ Y)
    (hT_pos : 0 < Real.sqrt (volume.real M)) (ht₀ : t₀ ∈ Set.Ioo (Real.sqrt (volume.real M)) b)
    (hcont_g : ContinuousAt (heightProfile M) t₀) (hcb : 0 < truncExcess M b)
    {f : ℝ → ℝ} (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0)) (hf_mono : StrictMonoOn f (Set.Ici 0))
    (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x)) :
    ∃ d : ℝ, HasDerivAt (truncImageArea M f) d t₀ ∧
      (f t₀ * f (heightProfile M t₀ + truncExcess M t₀) / t₀) *
        (t₀ * (deriv f t₀ / f t₀) - (heightProfile M t₀ + truncExcess M t₀) *
          (deriv f (heightProfile M t₀ + truncExcess M t₀) /
            f (heightProfile M t₀ + truncExcess M t₀))) ≤ d ∧ 0 < d := by
  let T := Real.sqrt (volume.real M)
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  have hT_lt := ht₀.1
  have ht₀_lt_b := ht₀.2
  have ht₀_pos := hT_pos.trans hT_lt
  have hb_pos := ht₀_pos.trans ht₀_lt_b
  have hint_g := integrableOn_heightProfile_Ioi hM_closed hM_vol hM_mono
  have hderiv_tail : HasDerivAt (fun t ↦ ∫ u in Set.Ioi t, heightProfile M u)
      (-heightProfile M t₀) t₀ := by
    let A := b + 1
    have ht₀_lt_A : t₀ < A := by linarith
    have heq : (fun t ↦ ∫ u in Set.Ioi t, heightProfile M u) =ᶠ[𝓝 t₀]
        fun t ↦ (∫ u in t..A, heightProfile M u) + ∫ u in Set.Ioi A, heightProfile M u := by
      filter_upwards [Ioo_mem_nhds hT_lt ht₀_lt_b] with t ht
      have ht_pos := hT_pos.trans ht.1
      have ht_le_A : t ≤ A := by linarith [ht.2]
      rw [← Set.Ioc_union_Ioi_eq_Ioi ht_le_A,
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_g.mono_set fun _ hx ↦ ht_pos.trans hx.1)
          (hint_g.mono_set (Set.Ioi_subset_Ioi (ht_pos.le.trans ht_le_A))),
        intervalIntegral.integral_of_le ht_le_A]
    have hii : IntervalIntegrable (heightProfile M) volume t₀ A :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_lt_A.le).mpr
        (hint_g.mono_set fun _ hx ↦ ht₀_pos.trans hx.1)
    have hsm : StronglyMeasurableAtFilter (heightProfile M) (𝓝 t₀) volume :=
      (measurable_heightProfile hM_vol hM_mono).stronglyMeasurable.stronglyMeasurableAtFilter
    exact ((intervalIntegral.integral_hasDerivAt_left hii hsm hcont_g).add_const
      (∫ u in Set.Ioi A, heightProfile M u)).congr_of_eventuallyEq heq
  let y₀ := heightProfile M t₀ + truncExcess M t₀
  have hderiv_c : HasDerivAt (truncExcess M) (-y₀ / t₀) t₀ := by
    have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(t₀ ^ 2)⁻¹) t₀ := hasDerivAt_inv ht₀_pos.ne'
    have hmul : HasDerivAt (truncExcess M)
        (-(t₀ ^ 2)⁻¹ * (∫ u in Set.Ioi t₀, heightProfile M u) + t₀⁻¹ * (-heightProfile M t₀))
        t₀ :=
      (hinv.fun_mul hderiv_tail).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by rw [truncExcess_def, one_div])
    have h_eq : -y₀ / t₀ =
        -(t₀ ^ 2)⁻¹ * (∫ u in Set.Ioi t₀, heightProfile M u) + t₀⁻¹ * (-heightProfile M t₀) := by
      dsimp [y₀]; rw [truncExcess_def]; field_simp [ht₀_pos.ne']; ring
    exact h_eq ▸ hmul
  let F : ℝ → ℝ → ℝ := fun t x ↦ deriv f x * f (heightProfile M x + truncExcess M t)
  let c₀ := truncExcess M b
  let L_c := volume.real M / T ^ 2 + Y / T
  let F' : ℝ → ℝ := fun x ↦ deriv f x * deriv f (heightProfile M x + truncExcess M t₀) * (-y₀ / t₀)
  have hdiff_f : ∀ z ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f z := fun z hz ↦
    (hf_c1.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hz)
  have hc_ge : ∀ t ∈ Set.Ioo T b, c₀ ≤ truncExcess M t := fun t ht ↦
    truncExcess_antitoneOn hM_closed hM_vol hM_mono (hT_pos.trans ht.1) hb_pos ht.2.le
  have hF_lip : ∀ t₁ ∈ Set.Ioo T b, ∀ t₂ ∈ Set.Ioo T b, ∀ x ∈ Set.Ioc 0 b,
      |F t₁ x - F t₂ x| ≤ (deriv f x * deriv f c₀ * L_c) * |t₁ - t₂| := by
    intro t₁ ht₁ t₂ ht₂ x hx
    have hu1 := le_add_of_nonneg_of_le (heightProfile_nonneg hM_vol hM_mono x) (hc_ge t₁ ht₁)
    have hu2 := le_add_of_nonneg_of_le (heightProfile_nonneg hM_vol hM_mono x) (hc_ge t₂ ht₂)
    have hlip_f := abs_sub_le_deriv_mul_of_concave hf_c1 hf_mono hf_conc hcb hu2 hu1
    have hlip_c := truncExcess_lipschitz hM_closed hM_mono hM_sub hY hT_pos ht₂.1.le ht₁.1.le
    have hd_nn := deriv_nonneg_of_strictMonoOn hf_mono hx.1
    dsimp [F]
    rw [← mul_sub, abs_mul, abs_of_nonneg hd_nn]
    calc deriv f x * |f (heightProfile M x + truncExcess M t₁) -
          f (heightProfile M x + truncExcess M t₂)|
        ≤ deriv f x * (deriv f c₀ * |truncExcess M t₁ - truncExcess M t₂|) := by
          refine mul_le_mul_of_nonneg_left ?_ hd_nn
          simpa [add_comm, add_sub_add_left_eq_sub] using hlip_f
      _ ≤ deriv f x * (deriv f c₀ * (L_c * |t₁ - t₂|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlip_c
          (deriv_pos_of_strictMono_concave hf_c1 hf_mono hf_conc hcb).le) hd_nn
      _ = deriv f x * deriv f c₀ * L_c * |t₁ - t₂| := by ring
  have hΨ1 : IntegrableOn F' (Set.Ioc 0 t₀) volume ∧
      HasDerivAt (fun t ↦ ∫ x in Set.Ioc 0 t₀, F t x) (∫ x in Set.Ioc 0 t₀, F' x) t₀ := by
    have hs : Set.Ioo T b ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
    have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) (volume.restrict (Set.Ioc 0 t₀)) := by
      filter_upwards [hs] with t ht
      exact (integrableOn_deriv_mul_heightProfile_add hM_vol hM_mono
        (heightProfile_le_of_subset_orthantBox hM_sub hY) hf0 hf_cont hf_c1 hf_mono
        (truncExcess_nonneg hM_vol hM_mono (hT_pos.trans ht.1).le) ht₀_pos.le).aestronglyMeasurable
    have hF_int : Integrable (F t₀) (volume.restrict (Set.Ioc 0 t₀)) :=
      integrableOn_deriv_mul_heightProfile_add hM_vol hM_mono
        (heightProfile_le_of_subset_orthantBox hM_sub hY) hf0 hf_cont hf_c1 hf_mono
        (truncExcess_nonneg hM_vol hM_mono ht₀_pos.le) ht₀_pos.le
    have hF'_meas : AEStronglyMeasurable F' (volume.restrict (Set.Ioc 0 t₀)) := by
      have hm_d := measurable_deriv_pos hf_c1
      have hm_tot : Measurable (fun x ↦ (if 0 < x then deriv f x else 0) *
          (if 0 < heightProfile M x + truncExcess M t₀ then
            deriv f (heightProfile M x + truncExcess M t₀) else 0) * (-y₀ / t₀)) :=
        (hm_d.mul (hm_d.comp ((measurable_heightProfile hM_vol hM_mono).add
          measurable_const))).mul measurable_const
      refine hm_tot.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Ioc
        fun x hx ↦ ?_)
      have hpos_y := add_pos_of_nonneg_of_pos (heightProfile_nonneg hM_vol hM_mono x)
        (hcb.trans_le (hc_ge t₀ ht₀))
      simp [F', hx.1, hpos_y]
    let bound : ℝ → ℝ := fun x ↦ deriv f x * deriv f c₀ * L_c
    have h_lipsch : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 t₀)),
        LipschitzOnWith (Real.nnabs (bound x)) (fun t ↦ F t x) (Set.Ioo T b) :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        lipschitzOnWith_iff_dist_le_mul.mpr fun t₁ ht₁ t₂ ht₂ ↦ by
          have hd_nn := deriv_nonneg_of_strictMonoOn hf_mono hx.1
          have hbd_nn : 0 ≤ bound x := mul_nonneg (mul_nonneg hd_nn
            (deriv_pos_of_strictMono_concave hf_c1 hf_mono hf_conc hcb).le) (by positivity)
          rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg hbd_nn]
          exact hF_lip t₁ ht₁ t₂ ht₂ x ⟨hx.1, hx.2.trans ht₀_lt_b.le⟩
    have h_bound_int : Integrable bound (volume.restrict (Set.Ioc 0 t₀)) :=
      ((integrableOn_deriv_Ioc hf_cont hf_c1 hf_mono ht₀_pos.le).mul_const (deriv f c₀)).mul_const
        L_c
    have h_diff : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 t₀)),
        HasDerivAt (fun t ↦ F t x) (F' x) t₀ :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun x _ ↦ by
        have hy_pos := add_pos_of_nonneg_of_pos (heightProfile_nonneg hM_vol hM_mono x)
          (hcb.trans_le (hc_ge t₀ ht₀))
        have harg : HasDerivAt (fun t ↦ heightProfile M x + truncExcess M t) (-y₀ / t₀) t₀ := by
          simpa using (hasDerivAt_const t₀ (heightProfile M x)).fun_add hderiv_c
        have hd_comp : HasDerivAt (fun t ↦ F t x)
            (deriv f x * (deriv f (heightProfile M x + truncExcess M t₀) * (-y₀ / t₀))) t₀ :=
          (((hdiff_f _ hy_pos).hasDerivAt).comp t₀ harg).const_mul (deriv f x)
        have hF'_eq : F' x =
            deriv f x * (deriv f (heightProfile M x + truncExcess M t₀) * (-y₀ / t₀)) := by
          dsimp [F']; ring
        exact hF'_eq ▸ hd_comp
    exact hasDerivAt_integral_of_dominated_loc_of_lip hs hF_meas hF_int hF'_meas h_lipsch
      h_bound_int h_diff
  have hΨ2 : HasDerivAt (fun t ↦ ∫ x in t₀..t, F t₀ x) (F t₀ t₀) t₀ := by
    have haes := (integrableOn_deriv_mul_heightProfile_add hM_vol hM_mono
      (heightProfile_le_of_subset_orthantBox hM_sub hY) hf0 hf_cont hf_c1 hf_mono
      (truncExcess_nonneg hM_vol hM_mono ht₀_pos.le) hb_pos.le).aestronglyMeasurable
    have hsm := AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem haes
      (Filter.mem_of_superset (Ioo_mem_nhds ht₀_pos ht₀_lt_b) fun _ hx ↦ ⟨hx.1, hx.2.le⟩)
    have hcont_F : ContinuousAt (F t₀) t₀ := by
      have hcont_df : ContinuousAt (deriv f) t₀ :=
        (hf_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt
          (isOpen_Ioi.mem_nhds ht₀_pos)
      have hcont_f : ContinuousAt f (heightProfile M t₀ + truncExcess M t₀) :=
        (hdiff_f _ (add_pos_of_nonneg_of_pos (heightProfile_nonneg hM_vol hM_mono t₀)
          (hcb.trans_le (hc_ge t₀ ht₀)))).continuousAt
      have hcont_arg : ContinuousAt (fun x ↦ heightProfile M x + truncExcess M t₀) t₀ :=
        hcont_g.add continuousAt_const
      exact hcont_df.mul (ContinuousAt.comp hcont_f hcont_arg)
    exact intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl hsm hcont_F
  have hΨ3 : HasDerivAt (fun t ↦ ∫ x in t₀..t, (F t x - F t₀ x)) 0 t₀ := by
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
    let C₃ := deriv f T * deriv f c₀ * L_c
    have hbound : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
        ‖h⁻¹ • ((∫ x in t₀..(t₀ + h), (F (t₀ + h) x - F t₀ x)) -
          ∫ x in t₀..t₀, (F t₀ x - F t₀ x))‖ ≤ C₃ * |h| := by
      have hmem : Set.Ioo (T - t₀) (b - t₀) ∈ 𝓝 (0 : ℝ) :=
        isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with h hh hne
      have ht_mem : t₀ + h ∈ Set.Ioo T b := ⟨by linarith [hh.1], by linarith [hh.2]⟩
      have hanti_f' := (hf_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)).antitoneOn_deriv hdiff_f
      have hint_u : ‖∫ x in t₀..(t₀ + h), (F (t₀ + h) x - F t₀ x)‖ ≤ (C₃ * |h|) * |h| := by
        have hle_int := intervalIntegral.norm_integral_le_of_norm_le_const (C := C₃ * |h|)
          (a := t₀) (b := t₀ + h) (f := fun x ↦ F (t₀ + h) x - F t₀ x) fun x hx ↦ by
            have hx_u := Set.uIoc_subset_uIcc hx
            have hx_mem : x ∈ Set.Ioo T b :=
              ⟨lt_of_lt_of_le (lt_min hT_lt ht_mem.1) hx_u.1,
               lt_of_le_of_lt hx_u.2 (max_lt ht₀_lt_b ht_mem.2)⟩
            have hd_le := hanti_f' hT_pos (hT_pos.trans hx_mem.1) hx_mem.1.le
            have hlip := hF_lip (t₀ + h) ht_mem t₀ ht₀ x ⟨hT_pos.trans hx_mem.1, hx_mem.2.le⟩
            have hsub_h : t₀ + h - t₀ = h := by ring
            rw [hsub_h] at hlip
            rw [Real.norm_eq_abs]
            exact hlip.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hd_le
                (deriv_pos_of_strictMono_concave hf_c1 hf_mono hf_conc hcb).le)
              (by positivity)) (abs_nonneg h))
        simpa [add_sub_cancel_left] using hle_int
      rw [intervalIntegral.integral_same, sub_zero, smul_eq_mul, norm_mul, norm_inv,
        Real.norm_eq_abs]
      have hdiv := mul_le_mul_of_nonneg_left hint_u (inv_nonneg.mpr (abs_nonneg h))
      calc |h|⁻¹ * ‖∫ x in t₀..(t₀ + h), F (t₀ + h) x - F t₀ x‖
          ≤ |h|⁻¹ * (C₃ * |h| * |h|) := hdiv
        _ = C₃ * |h| := by field_simp [abs_ne_zero.mpr hne]
    have hzero : Tendsto (fun h : ℝ ↦ C₃ * |h|) (𝓝[≠] 0) (𝓝 0) := by
      have hc_cont : Continuous (fun h : ℝ ↦ C₃ * |h|) :=
        (continuous_const (y := C₃)).mul continuous_abs
      simpa using (hc_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
  have hsplit_Φ : truncImageArea M f =ᶠ[𝓝 t₀] fun t ↦
      (∫ x in Set.Ioc 0 t₀, F t x) + (∫ x in t₀..t, F t₀ x) +
        (∫ x in t₀..t, (F t x - F t₀ x)) := by
    filter_upwards [Ioo_mem_nhds hT_lt ht₀_lt_b] with t ht
    have ht_pos := hT_pos.trans ht.1
    have hint_b := integrableOn_deriv_mul_heightProfile_add hM_vol hM_mono
      (heightProfile_le_of_subset_orthantBox hM_sub hY) hf0 hf_cont hf_c1 hf_mono
      (truncExcess_nonneg hM_vol hM_mono ht_pos.le) hb_pos.le
    have hint_b0 := integrableOn_deriv_mul_heightProfile_add hM_vol hM_mono
      (heightProfile_le_of_subset_orthantBox hM_sub hY) hf0 hf_cont hf_c1 hf_mono
      (truncExcess_nonneg hM_vol hM_mono ht₀_pos.le) hb_pos.le
    have hii_t : IntervalIntegrable (F t) volume t₀ t := by
      rcases le_total t₀ t with hle | hle
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
          (hint_b.mono_set fun x hx ↦ ⟨ht₀_pos.trans hx.1, hx.2.trans ht.2.le⟩)
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
          (hint_b.mono_set fun x hx ↦ ⟨ht_pos.trans hx.1, hx.2.trans ht₀_lt_b.le⟩)).symm
    have hii_t₀ : IntervalIntegrable (F t₀) volume t₀ t := by
      rcases le_total t₀ t with hle | hle
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
          (hint_b0.mono_set fun x hx ↦ ⟨ht₀_pos.trans hx.1, hx.2.trans ht.2.le⟩)
      · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
          (hint_b0.mono_set fun x hx ↦ ⟨ht_pos.trans hx.1, hx.2.trans ht₀_lt_b.le⟩)).symm
    have hsum_int : (∫ x in t₀..t, F t₀ x) + ∫ x in t₀..t, (F t x - F t₀ x) =
        ∫ x in t₀..t, F t x := by
      rw [← intervalIntegral.integral_add hii_t₀ (hii_t.sub hii_t₀)]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    have hsplit_main : truncImageArea M f t =
        (∫ x in Set.Ioc 0 t₀, F t x) + ∫ x in t₀..t, F t x := by
      rw [truncImageArea_def]
      rcases le_total t₀ t with hle | hle
      · rw [← Set.Ioc_union_Ioc_eq_Ioc ht₀_pos.le hle, setIntegral_union
          (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_b.mono_set (Set.Ioc_subset_Ioc_right ht₀_lt_b.le))
          (hint_b.mono_set fun x hx ↦ ⟨ht₀_pos.trans hx.1, hx.2.trans ht.2.le⟩),
          intervalIntegral.integral_of_le hle]
      · rw [← Set.Ioc_union_Ioc_eq_Ioc ht_pos.le hle, setIntegral_union
          (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hint_b.mono_set (Set.Ioc_subset_Ioc_right ht.2.le))
          (hint_b.mono_set fun x hx ↦ ⟨ht_pos.trans hx.1, hx.2.trans ht₀_lt_b.le⟩),
          intervalIntegral.integral_of_ge hle]
        ring
    linarith
  have hd_sum := ((hΨ1.2.fun_add hΨ2).fun_add hΨ3).congr_of_eventuallyEq hsplit_Φ
  rw [add_zero] at hd_sum
  let d := F t₀ t₀ + ∫ x in Set.Ioc 0 t₀, F' x
  have hd_eq : d = (∫ x in Set.Ioc 0 t₀, F' x) + F t₀ t₀ := by dsimp [d]; ring
  have hd_at : HasDerivAt (truncImageArea M f) d t₀ := hd_eq ▸ hd_sum
  have hy₀_ge : c₀ ≤ y₀ :=
    le_add_of_nonneg_of_le (heightProfile_nonneg hM_vol hM_mono t₀) (hc_ge t₀ ht₀)
  have hy₀_pos : 0 < y₀ := hcb.trans_le hy₀_ge
  have hy₀_lt : y₀ < t₀ := by
    have hmul := mul_truncProfile_self_le_volume_real hM_closed hM_vol hM_mono ht₀_pos
    have hsq : T ^ 2 = volume.real M := Real.sq_sqrt MeasureTheory.measureReal_nonneg
    have hlt_sq : t₀ * y₀ < t₀ * t₀ := by nlinarith
    exact lt_of_mul_lt_mul_left hlt_sq ht₀_pos.le
  have hanti_f' := (hf_conc.subset Ioi_subset_Ici_self (convex_Ioi 0)).antitoneOn_deriv hdiff_f
  have h_lower_F' : deriv f y₀ * (-y₀ / t₀) * f t₀ ≤ ∫ x in Set.Ioc 0 t₀, F' x := by
    have hconst_int := (integrableOn_deriv_Ioc hf_cont hf_c1 hf_mono ht₀_pos.le).mul_const
      (deriv f y₀ * (-y₀ / t₀))
    have hmono_int := setIntegral_mono_on hconst_int hΨ1.1 measurableSet_Ioc fun x hx ↦ by
      have hg_le : y₀ ≤ heightProfile M x + truncExcess M t₀ := by
        dsimp [y₀]
        exact add_le_add (heightProfile_antitoneOn hM_vol hM_mono hx.1 ht₀_pos hx.2) le_rfl
      have hd_le := hanti_f' hy₀_pos (hy₀_pos.trans_le hg_le) hg_le
      have hneg : deriv f x * (-y₀ / t₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (deriv_nonneg_of_strictMonoOn hf_mono hx.1)
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy₀_pos.le) ht₀_pos.le)
      calc deriv f x * (deriv f y₀ * (-y₀ / t₀))
          = deriv f y₀ * (deriv f x * (-y₀ / t₀)) := by ring
        _ ≤ deriv f (heightProfile M x + truncExcess M t₀) * (deriv f x * (-y₀ / t₀)) :=
          mul_le_mul_of_nonpos_right hd_le hneg
        _ = F' x := by dsimp [F']; ring
    rw [integral_mul_const, integral_deriv_Ioc_eq hf0 hf_cont hf_c1 hf_mono ht₀_pos.le] at hmono_int
    linarith
  have hft₀_pos : 0 < f t₀ := hf0 ▸ hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht₀_pos.le) ht₀_pos
  have hfy₀_pos : 0 < f y₀ := hf0 ▸ hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy₀_pos.le) hy₀_pos
  have hfy₀_ne : f (heightProfile M t₀ + truncExcess M t₀) ≠ 0 := hfy₀_pos.ne'
  have h_gap_id : (f t₀ * f y₀ / t₀) * (t₀ * (deriv f t₀ / f t₀) - y₀ * (deriv f y₀ / f y₀)) =
      F t₀ t₀ + deriv f y₀ * (-y₀ / t₀) * f t₀ := by
    dsimp [F, y₀]
    field_simp [ht₀_pos.ne', hft₀_pos.ne', hfy₀_ne]
    ring
  have helast := sub_pos.mpr (hf_elast hy₀_pos hy₀_lt)
  have hpos_lhs : 0 < (f t₀ * f y₀ / t₀) *
      (t₀ * (deriv f t₀ / f t₀) - y₀ * (deriv f y₀ / f y₀)) :=
    mul_pos (div_pos (mul_pos hft₀_pos hfy₀_pos) ht₀_pos) helast
  exact ⟨d, hd_at, by linarith, by linarith⟩

/-- When `0 < truncExcess M b`, `truncImageArea M f` is monotone on `[T, b]` for
`T = Real.sqrt (volume.real M) > 0`. -/
theorem truncImageArea_monoOn {M : Set (Fin 2 → ℝ)} {X Y b : ℝ} (hM_closed : IsClosed M)
    (hM_mono : IsOrthantMonotone M) (hM_sub : M ⊆ orthantBox ![X, Y]) (hY : 0 ≤ Y)
    (hT_pos : 0 < Real.sqrt (volume.real M)) (hb : Real.sqrt (volume.real M) ≤ b)
    (hcb : 0 < truncExcess M b) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0)) (hf_conc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf_elast : ∀ ⦃x y : ℝ⦄, 0 < y → y < x →
      y * (deriv f y / f y) < x * (deriv f x / f x)) :
    MonotoneOn (truncImageArea M f) (Set.Icc (Real.sqrt (volume.real M)) b) := by
  let T := Real.sqrt (volume.real M)
  have hM_vol : volume M ≠ ⊤ :=
    ((measure_mono hM_sub).trans_lt (isCompact_orthantBox ![X, Y]).measure_lt_top).ne
  obtain ⟨K, hK_nn, hLip⟩ := lipschitzOn_truncImageArea hM_closed hM_mono hM_sub hY hT_pos hb hcb
    hf0 hf_cont hf_c1 hf_mono hf_conc
  let C := {t : ℝ | t ∈ Set.Ioi (0 : ℝ) ∧ ¬ ContinuousAt (heightProfile M) t}
  have hC := countable_not_continuousAt_heightProfile hM_vol hM_mono
  intro u hu v hv huv
  refine monotoneOn_Icc_of_countable_deriv_nonneg huv hK_nn hC
    (fun x hx y hy ↦ hLip x ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩ y
      ⟨hu.1.trans hy.1, hy.2.trans hv.2⟩)
    fun t ht ↦ ?_
  have ht_mem : t ∈ Set.Ioo T b := ⟨hu.1.trans_lt ht.1.1, ht.1.2.trans_le hv.2⟩
  have ht_cont : ContinuousAt (heightProfile M) t := by
    by_contra hnc
    exact ht.2 ⟨hT_pos.trans ht_mem.1, hnc⟩
  obtain ⟨d, hd, _, hd_pos⟩ := hasDerivAt_truncImageArea hM_closed hM_mono hM_sub hY hT_pos
    ht_mem ht_cont hcb hf0 hf_cont hf_c1 hf_mono hf_conc hf_elast
  exact ⟨d, hd_pos.le, hd⟩

/-- For a closed finite-volume orthant-monotone set `M` and `0 ≤ T`, the tail integral
`∫ u in Set.Ioi T, heightProfile M u` vanishes if and only if `heightProfile M x = 0` for all
`x > T`. -/
theorem integral_heightProfile_tail_eq_zero_iff {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M) {T : ℝ} (hT : 0 ≤ T) :
    (∫ u in Set.Ioi T, heightProfile M u) = 0 ↔ ∀ x > T, heightProfile M x = 0 := by
  constructor
  · intro hint_zero x hx
    by_contra hne
    have hpos : 0 < heightProfile M x := lt_of_le_of_ne (heightProfile_nonneg hM_vol hM_mono x)
      (Ne.symm hne)
    have hint := integrableOn_heightProfile_Ioi hM_closed hM_vol hM_mono
    have hint_ioc : IntegrableOn (heightProfile M) (Set.Ioc T x) volume :=
      hint.mono_set fun u hu ↦ hT.trans_lt hu.1
    have hle_const : (x - T) * heightProfile M x ≤ ∫ u in Set.Ioc T x, heightProfile M u := by
      have h := setIntegral_mono_on (integrableOn_const (by simp)) hint_ioc measurableSet_Ioc
        fun u hu ↦ heightProfile_antitoneOn hM_vol hM_mono (hT.trans_lt hu.1) (hT.trans_lt hx) hu.2
      simpa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (show T ≤ x from hx.le)]
        using h
    have hle_tail : ∫ u in Set.Ioc T x, heightProfile M u ≤ ∫ u in Set.Ioi T, heightProfile M u :=
      setIntegral_mono_set (hint.mono_set (Set.Ioi_subset_Ioi hT))
        (Filter.Eventually.of_forall fun u ↦ heightProfile_nonneg hM_vol hM_mono u)
        Set.Ioc_subset_Ioi_self.eventuallySubset
    linarith [mul_pos (sub_pos.mpr hx) hpos]
  · intro hzero
    rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ hzero u hu]
    simp

/-- When `heightProfile M` vanishes on `(t, ∞)` for `t > 0`, `truncImageArea M f t` coincides with
the full coordinatewise image area `volume.real (f '' M)`. -/
theorem truncImageArea_of_tail_eq_zero {M : Set (Fin 2 → ℝ)} (hM_closed : IsClosed M)
    (hM_vol : volume M ≠ ⊤) (hM_mono : IsOrthantMonotone M) {t : ℝ} (ht : 0 < t)
    (hzero : ∀ x > t, heightProfile M x = 0) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_mono : StrictMonoOn f (Set.Ici 0))
    (h_fin : volume ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) ≠ ⊤) :
    truncImageArea M f t =
      volume.real ((fun p : Fin 2 → ℝ ↦ fun i ↦ f (p i)) '' M) := by
  have hc0 : truncExcess M t = 0 := by
    rw [truncExcess_def,
      (integral_heightProfile_tail_eq_zero_iff hM_closed hM_vol hM_mono ht.le).mpr hzero, mul_zero]
  obtain ⟨hint_ioi, hvol⟩ :=
    volume_image_two_real_eq_integral hM_closed hM_vol hM_mono hf0 hf_cont hf_c1 hf_mono h_fin
  rw [hvol, ← Set.Ioc_union_Ioi_eq_Ioi ht.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hint_ioi.mono_set Set.Ioc_subset_Ioi_self)
    (hint_ioi.mono_set (Set.Ioi_subset_Ioi ht.le))]
  have h_tail : ∫ x in Set.Ioi t, deriv f x * f (heightProfile M x) =
      ∫ _ in Set.Ioi t, (0 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [hzero x hx, hf0, mul_zero]
  rw [h_tail, integral_zero, add_zero, truncImageArea_def, hc0]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by simp

end TruncatedAreaMonotonicity

end Papers.arxiv_1009_2375
