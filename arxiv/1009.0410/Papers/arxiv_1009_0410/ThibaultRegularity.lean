module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Hoheisel, C. Kanzow, B. S. Mordukhovich,
   H. Phan, "Generalized Newton's Method based on Graphical Derivatives", arXiv:1009.0410v1,
   https://arxiv.org/abs/1009.0410v1. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothCalculus
public import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity
public import PaperLib.Optimization.VariationalAnalysis.ClarkeInverse
public import PaperLib.Optimization.VariationalAnalysis.GraphicalDerivative

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Thibault Derivatives, Kummer's Inverse Function Theorem, and Directional Boundedness

This module formalizes the variational-analytic regularity criteria and generalized-Jacobian
comparisons under standard Lean axioms for generalized Newton methods based on graphical
derivatives:

1. **Thibault derivative (`thibaultDeriv`) and Jacobian inclusions**: sequential outer-limit
   definition of the Thibault (strict graphical) derivative, closedness, positive homogeneity,
   the general normed-space lower inclusion of the Bouligand limiting Jacobian, the
   finite-dimensional upper inclusion into Clarke's generalized Jacobian via Hahn–Banach separation
   and Lebourg's mean value theorem, and nonsingularity under maximal-rank Clarke Jacobians.
2. **Kummer's inverse function theorem and metric regularity**: equivalence between trivial kernel
   of the Thibault derivative and local bijectivity with locally Lipschitz inverse on
   finite-dimensional real normed spaces via unit-sphere compactness and Brouwer's invariance of
   domain, together with the metric regularity and local injectivity corollaries.
3. **Directional boundedness (`IsDirectionallyBoundedAround`)**: neighborhood-bounded difference
   quotients, guarded `EReal` `Filter.limsup` characterization, sufficient conditions from local
   Lipschitz continuity or local right directional differentiability, and the oscillatory example
   `x ↦ x * sin (1 / x)` which is continuous and directionally bounded around `0` with exact radial
   `limsup` equal to `|z|` yet not right directionally differentiable at `0`.
4. **Graphical derivatives and Clarke's generalized Jacobian**: inclusion of the single-valued
   graphical derivative in the Thibault derivative and in Clarke's generalized Jacobian, the
   Qi–Sun directional-derivative selection corollary, and the strict inclusion example `x ↦ |x|`
   at `0` in direction `1` separating the convexified graphical derivative from both the Bouligand
   and Clarke Jacobians.

## Main declarations

- `Papers.arxiv_1009_0410.thibaultDeriv`, `Papers.arxiv_1009_0410.thibaultDeriv_def`,
  `Papers.arxiv_1009_0410.mem_thibaultDeriv_iff`,
  `Papers.arxiv_1009_0410.zero_mem_thibaultDeriv_zero`,
  `Papers.arxiv_1009_0410.smul_mem_thibaultDeriv`,
  `Papers.arxiv_1009_0410.isClosed_thibaultDeriv`,
  `Papers.arxiv_1009_0410.bouligandJacobian_apply_subset_thibaultDeriv`,
  `Papers.arxiv_1009_0410.thibaultDeriv_subset_clarkeJacobian_apply`,
  `Papers.arxiv_1009_0410.zero_notMem_thibaultDeriv_of_hasMaximalRankClarkeJacobian`.
- `Papers.arxiv_1009_0410.exists_ball_bilipschitz_of_zero_notMem_thibaultDeriv`,
  `Papers.arxiv_1009_0410.kummer_inverse_function_iff`,
  `Papers.arxiv_1009_0410.isMetricallyRegularAt_of_zero_notMem_thibaultDeriv`,
  `Papers.arxiv_1009_0410.exists_nhds_injOn_of_zero_notMem_thibaultDeriv`.
- `Papers.arxiv_1009_0410.IsDirectionallyBoundedAround`,
  `Papers.arxiv_1009_0410.isDirectionallyBoundedAround_def`,
  `Papers.arxiv_1009_0410.isDirectionallyBoundedAround_iff`,
  `Papers.arxiv_1009_0410.isDirectionallyBoundedAround_iff_limsup_lt_top`,
  `Papers.arxiv_1009_0410.isDirectionallyBoundedAround_of_locallyLipschitzAt`,
  `Papers.arxiv_1009_0410.isDirectionallyBoundedAround_of_eventually_hasRightDirDerivAt`,
  `Papers.arxiv_1009_0410.sinRecipOscFun`,
  `Papers.arxiv_1009_0410.continuous_sinRecipOscFun`,
  `Papers.arxiv_1009_0410.isDirectionallyBoundedAround_sinRecipOscFun`,
  `Papers.arxiv_1009_0410.not_exists_hasRightDirDerivAt_sinRecipOscFun_zero`,
  `Papers.arxiv_1009_0410.limsup_sinRecipOscFun_zero`.
- `Papers.arxiv_1009_0410.graphicalDeriv_singleton_subset_thibaultDeriv_of_locallyLipschitzAt`,
  `Papers.arxiv_1009_0410.graphicalDeriv_singleton_subset_clarkeJacobian_apply`,
  `Papers.arxiv_1009_0410.exists_mem_clarkeJacobian_apply_eq_of_hasRightDirDerivAt`,
  `Papers.arxiv_1009_0410.graphicalDeriv_abs_zero_one`,
  `Papers.arxiv_1009_0410.convexHull_graphicalDeriv_abs_zero_one`,
  `Papers.arxiv_1009_0410.bouligandJacobian_abs_zero_apply_one`,
  `Papers.arxiv_1009_0410.clarkeJacobian_abs_zero_apply_one`,
  `Papers.arxiv_1009_0410.convexHull_graphicalDeriv_abs_ssubset_bouligandJacobian`,
  `Papers.arxiv_1009_0410.bouligandJacobian_abs_ssubset_clarkeJacobian`.

## Source correspondence

Anchored to `hkmp10.tex` (`arXiv:1009.0410v1`, Section 4):
- Equations (4.4) and (4.5): `thibaultDeriv`,
  `bouligandJacobian_apply_subset_thibaultDeriv`, `thibaultDeriv_subset_clarkeJacobian_apply`,
  `zero_notMem_thibaultDeriv_of_hasMaximalRankClarkeJacobian`.
- `Proposition 4.1` and equation (4.6): `kummer_inverse_function_iff`,
  `isMetricallyRegularAt_of_zero_notMem_thibaultDeriv`,
  `exists_nhds_injOn_of_zero_notMem_thibaultDeriv`.
- `Definition 4.2` and equation (4.7): `IsDirectionallyBoundedAround`,
  `isDirectionallyBoundedAround_iff_limsup_lt_top`,
  `isDirectionallyBoundedAround_of_locallyLipschitzAt`,
  `isDirectionallyBoundedAround_of_eventually_hasRightDirDerivAt`.
- `Example 4.3`: `sinRecipOscFun`, `continuous_sinRecipOscFun`,
  `isDirectionallyBoundedAround_sinRecipOscFun`,
  `not_exists_hasRightDirDerivAt_sinRecipOscFun_zero`, `limsup_sinRecipOscFun_zero`.
- `Proposition 4.6` and equation (4.8):
  `graphicalDeriv_singleton_subset_thibaultDeriv_of_locallyLipschitzAt`,
  `graphicalDeriv_singleton_subset_clarkeJacobian_apply`,
  `exists_mem_clarkeJacobian_apply_eq_of_hasRightDirDerivAt`.
- `Example 4.7`: `graphicalDeriv_abs_zero_one`,
  `convexHull_graphicalDeriv_abs_zero_one`, `bouligandJacobian_abs_zero_apply_one`,
  `clarkeJacobian_abs_zero_apply_one`,
  `convexHull_graphicalDeriv_abs_ssubset_bouligandJacobian`,
  `bouligandJacobian_abs_ssubset_clarkeJacobian`.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace Papers.arxiv_1009_0410

private lemma tendsto_inv_add_one : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
  simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma inv_add_one_pos (k : ℕ) : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity

private lemma tendsto_of_dist_inv_add_one {α : Type*} [PseudoMetricSpace α] {a b : ℕ → α} {c : α}
    (hb : Tendsto b atTop (𝓝 c)) (hab : ∀ k, dist (a k) (b k) < ((k : ℝ) + 1)⁻¹) :
    Tendsto a atTop (𝓝 c) :=
  tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ (dist_triangle (a k) (b k) c).trans (add_le_add (hab k).le le_rfl))
    (by simpa using tendsto_inv_add_one.add (tendsto_iff_dist_tendsto_zero.1 hb))

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u z : E) (s : ℝ) : HasDerivAt (fun t : ℝ ↦ u + t • z) z s := by
  simpa using ((hasDerivAt_id s).smul_const z).const_add u

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  rw [← Filter.limsup_const (f := l) b, Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma le_limsup_ereal_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} [l.NeBot]
    {Φ : α → β} (hΦ : Tendsto Φ l l') {g : β → EReal} {a : EReal}
    (ha : Tendsto (fun k ↦ g (Φ k)) l (𝓝 a)) : a ≤ Filter.limsup g l' := by
  rw [← ha.limsup_eq, Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ↦ hΦ.eventually

private lemma ereal_le_limsup_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  rw [← Filter.limsup_const (f := l) a, Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

/-! ### Part 1: Thibault Derivative and Generalized Jacobian Inclusions -/

section ThibaultBasic

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Thibault derivative (strict graphical derivative) `D_T H(xBar)(z)` of a map `H : E → F` at
`xBar` in direction `z`: the set of all sequential limits of `(t_k)⁻¹ • (H (x_k + t_k • z) - H x_k)`
as `x_k → xBar` and `t_k ↓ 0` (`t_k > 0`). -/
def thibaultDeriv (H : E → F) (xBar z : E) : Set F :=
  {w | ∃ (xSeq : ℕ → E) (tSeq : ℕ → ℝ), (∀ k, 0 < tSeq k) ∧
    Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto tSeq atTop (𝓝 0) ∧
    Tendsto (fun k ↦ (tSeq k)⁻¹ • (H (xSeq k + tSeq k • z) - H (xSeq k))) atTop (𝓝 w)}

/-- Definitional unfolding of `thibaultDeriv`. -/
theorem thibaultDeriv_def (H : E → F) (xBar z : E) :
    thibaultDeriv H xBar z = {w | ∃ (xSeq : ℕ → E) (tSeq : ℕ → ℝ), (∀ k, 0 < tSeq k) ∧
      Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto tSeq atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (tSeq k)⁻¹ • (H (xSeq k + tSeq k • z) - H (xSeq k))) atTop (𝓝 w)} := by rfl

/-- Membership characterization of `thibaultDeriv`. -/
@[simp, grind =]
theorem mem_thibaultDeriv_iff {H : E → F} {xBar z : E} {w : F} :
    w ∈ thibaultDeriv H xBar z ↔
      ∃ (xSeq : ℕ → E) (tSeq : ℕ → ℝ), (∀ k, 0 < tSeq k) ∧
        Tendsto xSeq atTop (𝓝 xBar) ∧ Tendsto tSeq atTop (𝓝 0) ∧
        Tendsto (fun k ↦ (tSeq k)⁻¹ • (H (xSeq k + tSeq k • z) - H (xSeq k))) atTop (𝓝 w) := by
  rfl

/-- At direction `0`, `0` always belongs to `thibaultDeriv H xBar 0`. -/
theorem zero_mem_thibaultDeriv_zero (H : E → F) (xBar : E) :
    (0 : F) ∈ thibaultDeriv H xBar 0 :=
  ⟨fun _ ↦ xBar, fun k ↦ ((k : ℝ) + 1)⁻¹, inv_add_one_pos, tendsto_const_nhds,
    tendsto_inv_add_one, by simpa using tendsto_const_nhds⟩

/-- Positive homogeneity of `thibaultDeriv`: if `w ∈ thibaultDeriv H xBar z` and `0 ≤ c`, then
`c • w ∈ thibaultDeriv H xBar (c • z)`. -/
theorem smul_mem_thibaultDeriv {H : E → F} {xBar z : E} {w : F}
    (hw : w ∈ thibaultDeriv H xBar z) {c : ℝ} (hc : 0 ≤ c) :
    c • w ∈ thibaultDeriv H xBar (c • z) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simpa using zero_mem_thibaultDeriv_zero H xBar
  · obtain ⟨xSeq, tSeq, ht_pos, hx_lim, ht_lim, hw_lim⟩ := hw
    refine ⟨xSeq, fun k ↦ c⁻¹ * tSeq k, fun k ↦ mul_pos (inv_pos.2 hc_pos) (ht_pos k), hx_lim,
      by simpa using ht_lim.const_mul c⁻¹, (hw_lim.const_smul c).congr fun k ↦ ?_⟩
    dsimp only
    have h1 : (c⁻¹ * tSeq k)⁻¹ = c * (tSeq k)⁻¹ := by rw [mul_inv, inv_inv]
    have h2 : (c⁻¹ * tSeq k) • (c • z) = tSeq k • z := by
      rw [smul_smul, show c⁻¹ * tSeq k * c = c⁻¹ * c * tSeq k by ring,
        inv_mul_cancel₀ hc_pos.ne', one_mul]
    rw [h1, h2, mul_smul]

/-- Every value `thibaultDeriv H xBar z` is a closed subset of `F`. -/
theorem isClosed_thibaultDeriv (H : E → F) (xBar z : E) :
    IsClosed (thibaultDeriv H xBar z) := by
  refine isSeqClosed_iff_isClosed.1 fun ws w hws hw_lim ↦ ?_
  choose xk tk htk_pos hxk_dist htk_lt hwk_dist using fun n : ℕ ↦
    show ∃ (x : E) (t : ℝ), 0 < t ∧ dist x xBar < ((n : ℝ) + 1)⁻¹ ∧ t < ((n : ℝ) + 1)⁻¹ ∧
        dist (t⁻¹ • (H (x + t • z) - H x)) (ws n) < ((n : ℝ) + 1)⁻¹ by
      obtain ⟨xSeq, tSeq, ht_pos, hx, ht, hw⟩ := hws n
      have h1 := hx.eventually (Metric.ball_mem_nhds xBar (inv_add_one_pos n))
      have h2 := ht.eventually (Iio_mem_nhds (inv_add_one_pos n))
      have h3 := hw.eventually (Metric.ball_mem_nhds (ws n) (inv_add_one_pos n))
      obtain ⟨m, hm1, hm2, hm3⟩ := (h1.and (h2.and h3)).exists
      exact ⟨xSeq m, tSeq m, ht_pos m, Metric.mem_ball.1 hm1, hm2, Metric.mem_ball.1 hm3⟩
  exact ⟨xk, tk, htk_pos, tendsto_of_dist_inv_add_one tendsto_const_nhds hxk_dist,
    tendsto_of_dist_inv_add_one tendsto_const_nhds fun n ↦ by
      simpa [Real.dist_eq, abs_of_pos (htk_pos n)] using htk_lt n,
    tendsto_of_dist_inv_add_one hw_lim hwk_dist⟩

end ThibaultBasic

section ThibaultInclusions

/-- Lower inclusion of the Thibault derivative on general real normed spaces: evaluating elements
of the Bouligand limiting Jacobian `bouligandJacobian H xBar` at `z` yields elements of
`thibaultDeriv H xBar z`. -/
theorem bouligandJacobian_apply_subset_thibaultDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : E → F) (xBar z : E) :
    (fun A : E →L[ℝ] F ↦ A z) '' VariationalAnalysis.bouligandJacobian H xBar ⊆
      thibaultDeriv H xBar z := by
  rintro _ ⟨A, ⟨u, hux, hud, huf⟩, rfl⟩
  choose t ht_pos ht_lt ht_approx using fun k : ℕ ↦
    show ∃ t : ℝ, 0 < t ∧ t < ((k : ℝ) + 1)⁻¹ ∧
        dist (t⁻¹ • (H (u k + t • z) - H (u k))) (fderiv ℝ H (u k) z) < ((k : ℝ) + 1)⁻¹ by
      have hhd : HasDerivAt (fun s : ℝ ↦ H (u k + s • z)) (fderiv ℝ H (u k) z) 0 :=
        (by simpa using (hud k).hasFDerivAt :
          HasFDerivAt H (fderiv ℝ H (u k)) (u k + (0 : ℝ) • z)).comp_hasDerivAt 0
            (hasDerivAt_line (u k) z 0)
      have hslope := (hasDerivAt_iff_tendsto_slope.1 hhd).mono_left
        (nhdsWithin_mono 0 (s := Ioi 0) (t := {0}ᶜ) fun _ hs ↦ ne_of_gt hs)
      have h0 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
      have h1 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s < ((k : ℝ) + 1)⁻¹ :=
        nhdsWithin_le_nhds (Iio_mem_nhds (inv_add_one_pos k))
      have h2 := hslope.eventually (Metric.ball_mem_nhds _ (inv_add_one_pos k))
      obtain ⟨s, hs0, hs1, hs2⟩ := (h0.and (h1.and h2)).exists
      exact ⟨s, hs0, hs1, by simpa [slope, vsub_eq_sub, sub_zero, zero_smul, add_zero] using hs2⟩
  refine ⟨u, t, ht_pos, hux, tendsto_of_dist_inv_add_one tendsto_const_nhds fun k ↦ by
      simpa [Real.dist_eq, abs_of_pos (ht_pos k)] using ht_lt k,
    tendsto_of_dist_inv_add_one
      (((ContinuousLinearMap.apply ℝ F z).continuous.tendsto A).comp huf) ht_approx⟩

/-- At direction `0`, for any map `H` into a real normed space, `thibaultDeriv H xBar 0 = {0}`. -/
@[simp]
theorem thibaultDeriv_zero {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H : E → F) (xBar : E) :
    thibaultDeriv H xBar 0 = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 (zero_mem_thibaultDeriv_zero H xBar))
  rintro w ⟨_, _, _, _, _, hw_lim⟩
  rw [mem_singleton_iff]
  exact tendsto_nhds_unique hw_lim (by simp)

/-- Upper inclusion of the Thibault derivative into Clarke's generalized Jacobian on
finite-dimensional real normed spaces: under `LocallyLipschitzAt H xBar`,
`thibaultDeriv H xBar z ⊆ (fun A ↦ A z) '' clarkeJacobian H xBar`. -/
theorem thibaultDeriv_subset_clarkeJacobian_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : E → F} {xBar : E} (hH : VariationalAnalysis.LocallyLipschitzAt H xBar) (z : E) :
    thibaultDeriv H xBar z ⊆
      (fun A : E →L[ℝ] F ↦ A z) '' VariationalAnalysis.clarkeJacobian H xBar := by
  by_cases hz : z = 0
  · subst hz
    rw [thibaultDeriv_zero, singleton_subset_iff]
    obtain ⟨A, hA⟩ := hH.nonempty_clarkeJacobian
    exact ⟨A, hA, map_zero A⟩
  · intro w hw
    by_contra hnot
    let ev : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F z
    have hnot' : w ∉ ev '' VariationalAnalysis.clarkeJacobian H xBar := hnot
    obtain ⟨ξ, α, hlt, hgt⟩ := geometric_hahn_banach_closed_point
      ((VariationalAnalysis.convex_clarkeJacobian H xBar).linear_image ev.toLinearMap)
      (hH.isCompact_clarkeJacobian.image ev.continuous).isClosed hnot'
    obtain ⟨K, r, hr, hlip⟩ := hH.exists_ball_lipschitzOnWith
    obtain ⟨xSeq, tSeq, ht_pos, hx_lim, ht_lim, hw_lim⟩ := hw
    have hy_lim : Tendsto (fun k ↦ xSeq k + tSeq k • z) atTop (𝓝 xBar) := by
      simpa using hx_lim.add (ht_lim.smul_const z)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((hx_lim.eventually (Metric.ball_mem_nhds xBar hr)).and
        (hy_lim.eventually (Metric.ball_mem_nhds xBar hr)))
    have hstep : ∀ k : ℕ, ∃ p ∈ segment ℝ (xSeq (k + N)) (xSeq (k + N) + tSeq (k + N) • z),
        ∃ A ∈ VariationalAnalysis.clarkeJacobian H p,
          (tSeq (k + N))⁻¹ * (ξ (H (xSeq (k + N) + tSeq (k + N) • z)) - ξ (H (xSeq (k + N)))) =
            ξ (A z) := fun k ↦ by
      set xk := xSeq (k + N)
      set tk := tSeq (k + N)
      have htk : 0 < tk := ht_pos (k + N)
      have hxk_b : xk ∈ Metric.ball xBar r := (hN (k + N) (Nat.le_add_left N k)).1
      have hyk_b : xk + tk • z ∈ Metric.ball xBar r := (hN (k + N) (Nat.le_add_left N k)).2
      have hxy_ne : xk ≠ xk + tk • z := fun heq ↦
        hz ((smul_eq_zero.1 (by simpa using sub_eq_zero.2 heq.symm)).resolve_left htk.ne')
      have hseg_lip : ∀ q ∈ segment ℝ xk (xk + tk • z),
          VariationalAnalysis.IsLocallyLipschitzAt (ξ ∘ H) q := fun q hq ↦ by
        have hq_b : q ∈ Metric.ball xBar r := (convex_ball xBar r).segment_subset hxk_b hyk_b hq
        exact VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt.1 <|
          (ξ.lipschitzWith.locallyLipschitzAt (H q)).comp
            (hlip.locallyLipschitzAt (Metric.isOpen_ball.mem_nhds hq_b))
      obtain ⟨p, hp_open, ζ, hζ, hmv⟩ :=
        VariationalAnalysis.exists_mem_openSegment_clarkeSubdiff_eq hxy_ne hseg_lip
      have hp_seg : p ∈ segment ℝ xk (xk + tk • z) := openSegment_subset_segment ℝ _ _ hp_open
      have hp_b : p ∈ Metric.ball xBar r := (convex_ball xBar r).segment_subset hxk_b hyk_b hp_seg
      rw [VariationalAnalysis.clarkeSubdiff_comp_eq_of_hasStrictFDerivAt
        (Metric.isOpen_ball.mem_nhds hp_b) hlip (ξ.hasStrictFDerivAt (x := H p))] at hζ
      obtain ⟨A, hA, rfl⟩ := hζ
      refine ⟨p, hp_seg, A, hA, ?_⟩
      change ξ (H (xk + tk • z)) - ξ (H xk) = (ξ.comp A) (xk + tk • z - xk) at hmv
      rw [add_sub_cancel_left, ContinuousLinearMap.comp_apply, map_smul, map_smul, smul_eq_mul]
        at hmv
      rw [hmv, inv_mul_cancel_left₀ htk.ne']
    choose p hp_seg A hA_mem hA_eq using hstep
    have hp_b : ∀ k, p k ∈ Metric.ball xBar r := fun k ↦
      (convex_ball xBar r).segment_subset (hN (k + N) (Nat.le_add_left N k)).1
        (hN (k + N) (Nat.le_add_left N k)).2 (hp_seg k)
    have hp_lim : Tendsto p atTop (𝓝 xBar) := by
      refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
      have hx_ev :=
        (hx_lim.comp (tendsto_add_atTop_nat N)).eventually (Metric.ball_mem_nhds xBar hε)
      have hy_ev :=
        (hy_lim.comp (tendsto_add_atTop_nat N)).eventually (Metric.ball_mem_nhds xBar hε)
      filter_upwards [hx_ev, hy_ev] with k hxk hyk
      exact (convex_ball xBar ε).segment_subset hxk hyk (hp_seg k)
    obtain ⟨A₀, _, φ, hφ, hA_lim⟩ := (isCompact_closedBall (0 : E →L[ℝ] F) (K : ℝ)).tendsto_subseq
      fun k ↦ by
        simpa [dist_zero_right] using VariationalAnalysis.norm_le_of_mem_clarkeJacobian
          (Metric.isOpen_ball.mem_nhds (hp_b k)) hlip (hA_mem k)
    have hA₀_mem : A₀ ∈ VariationalAnalysis.clarkeJacobian H xBar :=
      VariationalAnalysis.mem_clarkeJacobian_of_tendsto (Metric.ball_mem_nhds xBar hr) hlip
        (hp_lim.comp hφ.tendsto_atTop) (fun k ↦ hA_mem (φ k)) hA_lim
    have hξw_lim : Tendsto (fun k ↦ ξ (A (φ k) z)) atTop (𝓝 (ξ w)) := by
      have h1 := ((ξ.continuous.tendsto w).comp hw_lim).comp
        ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
      refine h1.congr fun k ↦ ?_
      dsimp only [Function.comp_def]
      rw [map_smul, map_sub, smul_eq_mul, hA_eq (φ k)]
    have hξA₀_lim : Tendsto (fun k ↦ ξ (A (φ k) z)) atTop (𝓝 (ξ (A₀ z))) :=
      ((ξ.comp ev).continuous.tendsto A₀).comp hA_lim
    have hEq : ξ w = ξ (A₀ z) := tendsto_nhds_unique hξw_lim hξA₀_lim
    exact (hlt (A₀ z) ⟨A₀, hA₀_mem, rfl⟩).not_ge (hEq ▸ hgt.le)

/-- If `H : E → E` on a finite-dimensional real normed space is locally Lipschitz at `xBar` and has
maximal-rank Clarke generalized Jacobian at `xBar`, then `0 ∉ thibaultDeriv H xBar z` for every
nonzero `z`. -/
theorem zero_notMem_thibaultDeriv_of_hasMaximalRankClarkeJacobian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : E → E} {xBar : E} (hH : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hmax : VariationalAnalysis.HasMaximalRankClarkeJacobian H xBar)
    {z : E} (hz : z ≠ 0) :
    (0 : E) ∉ thibaultDeriv H xBar z := by
  intro h0
  obtain ⟨A, hA, hAz⟩ := thibaultDeriv_subset_clarkeJacobian_apply hH z h0
  exact hz ((hmax A hA).1 (hAz.trans (map_zero A).symm))

end ThibaultInclusions

/-! ### Part 2: Kummer's Inverse Function Theorem and Metric Regularity -/

section KummerInverseFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Quantitative bi-Lipschitz ball estimate under trivial Thibault kernel: if `H : E → E` is
locally Lipschitz at `xBar` on a finite-dimensional real normed space and
`0 ∉ thibaultDeriv H xBar z` for all `z ≠ 0`, then `H` is bi-Lipschitz on an open ball around
`xBar`. -/
theorem exists_ball_bilipschitz_of_zero_notMem_thibaultDeriv {H : E → E} {xBar : E}
    (hH : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hthib : ∀ z : E, z ≠ 0 → (0 : E) ∉ thibaultDeriv H xBar z) :
    ∃ K : ℝ≥0, ∃ c > (0 : ℝ), ∃ r > (0 : ℝ),
      LipschitzOnWith K H (Metric.ball xBar r) ∧
      ∀ x₁ ∈ Metric.ball xBar r, ∀ x₂ ∈ Metric.ball xBar r,
        c * ‖x₁ - x₂‖ ≤ ‖H x₁ - H x₂‖ := by
  obtain ⟨K, r₀, hr₀, hlip⟩ := hH.exists_ball_lipschitzOnWith
  by_cases hsub : Subsingleton E
  · exact ⟨K, 1, zero_lt_one, r₀, hr₀, hlip, fun x₁ _ x₂ _ ↦ by
      rw [Subsingleton.elim x₁ x₂]; simp⟩
  have : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
  refine ⟨K, ?_⟩
  by_contra hno; push Not at hno
  let cSeq (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  let rSeq (k : ℕ) : ℝ := min (r₀ / 4) (((k : ℝ) + 1)⁻¹)
  have hex : ∀ k : ℕ, ∃ x₁ ∈ Metric.ball xBar (rSeq k), ∃ x₂ ∈ Metric.ball xBar (rSeq k),
      ‖H x₁ - H x₂‖ < cSeq k * ‖x₁ - x₂‖ := fun k ↦
    hno (cSeq k) (inv_add_one_pos k) (rSeq k) (lt_min (by positivity) (inv_add_one_pos k))
      (hlip.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (by linarith))))
  choose u hu_b v hv_b hlt using hex
  have hne : ∀ k, u k ≠ v k := fun k heq ↦ by
    have h := hlt k; simp [heq] at h
  let t : ℕ → ℝ := fun k ↦ ‖u k - v k‖
  have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.2 (sub_ne_zero.2 (hne k))
  let z : ℕ → E := fun k ↦ (t k)⁻¹ • (u k - v k)
  have hz_sph : ∀ k, z k ∈ Metric.sphere (0 : E) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le), inv_mul_cancel₀ (ht_pos k).ne']
  obtain ⟨z₀, hz₀_sph, φ, hφ, hz_lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hz_sph
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hz₀_sph
  have hz₀_norm : ‖z₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz₀_sph
  have hu_lim : Tendsto u atTop (𝓝 xBar) :=
    tendsto_of_dist_inv_add_one tendsto_const_nhds fun k ↦
      (Metric.mem_ball.1 (hu_b k)).trans_le (min_le_right _ _)
  have hv_lim : Tendsto v atTop (𝓝 xBar) :=
    tendsto_of_dist_inv_add_one tendsto_const_nhds fun k ↦
      (Metric.mem_ball.1 (hv_b k)).trans_le (min_le_right _ _)
  have ht_lim : Tendsto t atTop (𝓝 (0 : ℝ)) := by simpa [t] using (hu_lim.sub hv_lim).norm
  have hsec_lim : Tendsto (fun k ↦ (t (φ k))⁻¹ • (H (v (φ k) + t (φ k) • z₀) - H (v (φ k))))
      atTop (𝓝 (0 : E)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim_rhs : Tendsto (fun k ↦ (K : ℝ) * ‖z₀ - z (φ k)‖ + cSeq (φ k)) atTop (𝓝 (0 : ℝ)) := by
      have hc0 : Tendsto (fun k ↦ cSeq (φ k)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_add_one.comp hφ.tendsto_atTop
      have hz0 : Tendsto (fun k ↦ (K : ℝ) * ‖z₀ - z (φ k)‖) atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun k ↦ (K : ℝ) * ‖z (φ k) - z₀‖) atTop (𝓝 (0 : ℝ)) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hz_lim).const_mul (K : ℝ)
        exact h1.congr fun k ↦ by rw [norm_sub_rev]
      simpa using hz0.add hc0
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim_rhs
    have htk : 0 < t (φ k) := ht_pos (φ k)
    have hveq : v (φ k) + t (φ k) • z (φ k) = u (φ k) := by
      dsimp only [z]; rw [smul_inv_smul₀ htk.ne', add_sub_cancel]
    have hu_r4 : dist (u (φ k)) xBar < r₀ / 4 :=
      (Metric.mem_ball.1 (hu_b (φ k))).trans_le (min_le_left _ _)
    have hv_r4 : dist (v (φ k)) xBar < r₀ / 4 :=
      (Metric.mem_ball.1 (hv_b (φ k))).trans_le (min_le_left _ _)
    have ht_lt : t (φ k) < r₀ / 2 := by
      rw [show t (φ k) = dist (u (φ k)) (v (φ k)) from (dist_eq_norm _ _).symm]
      linarith [dist_triangle_right (u (φ k)) (v (φ k)) xBar]
    have hu_r0 : u (φ k) ∈ Metric.ball xBar r₀ := Metric.mem_ball.2 (by linarith)
    have hvz_r0 : v (φ k) + t (φ k) • z₀ ∈ Metric.ball xBar r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      rw [dist_eq_norm] at hv_r4
      have h1 : ‖v (φ k) + t (φ k) • z₀ - xBar‖ ≤ ‖v (φ k) - xBar‖ + ‖t (φ k) • z₀‖ := by
        rw [show v (φ k) + t (φ k) • z₀ - xBar = (v (φ k) - xBar) + t (φ k) • z₀ by abel]
        exact norm_add_le _ _
      rw [norm_smul, Real.norm_of_nonneg htk.le, hz₀_norm, mul_one] at h1
      linarith
    have hdiff_lip : ‖H (v (φ k) + t (φ k) • z₀) - H (u (φ k))‖ ≤
        (K : ℝ) * (t (φ k) * ‖z₀ - z (φ k)‖) := by
      have hl := hlip.dist_le_mul _ hvz_r0 _ hu_r0
      rw [dist_eq_norm, dist_eq_norm] at hl
      have heq_sub : v (φ k) + t (φ k) • z₀ - u (φ k) = t (φ k) • (z₀ - z (φ k)) := by
        rw [← hveq, add_sub_add_left_eq_sub, smul_sub]
      rwa [heq_sub, norm_smul, Real.norm_of_nonneg htk.le] at hl
    have htri : ‖H (v (φ k) + t (φ k) • z₀) - H (v (φ k))‖ ≤
        ‖H (v (φ k) + t (φ k) • z₀) - H (u (φ k))‖ + ‖H (u (φ k)) - H (v (φ k))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 htk.le)]
    calc (t (φ k))⁻¹ * ‖H (v (φ k) + t (φ k) • z₀) - H (v (φ k))‖
        ≤ (t (φ k))⁻¹ * ((K : ℝ) * (t (φ k) * ‖z₀ - z (φ k)‖) + cSeq (φ k) * t (φ k)) :=
          mul_le_mul_of_nonneg_left (htri.trans (add_le_add hdiff_lip (hlt (φ k)).le))
            (inv_nonneg.2 htk.le)
      _ = (K : ℝ) * ‖z₀ - z (φ k)‖ + cSeq (φ k) := by field_simp [htk.ne']
  exact hthib z₀ hz₀_ne ⟨v ∘ φ, t ∘ φ, fun k ↦ ht_pos (φ k), hv_lim.comp hφ.tendsto_atTop,
    ht_lim.comp hφ.tendsto_atTop, hsec_lim⟩

/-- **Kummer's Inverse Function Theorem**: for a locally Lipschitz map `H : E → E` at `xBar` on a
finite-dimensional real normed space `E`, `0 ∉ thibaultDeriv H xBar z` for every `z ≠ 0` if and
only if there exist open neighborhoods `U` of `xBar` and `V` of `H xBar`, a map `G : E → E`, and a
Lipschitz constant `L : ℝ≥0` such that `H` maps `U` bijectively onto `V` with inverse `G` on `V`
and `LipschitzOnWith L G V`. -/
theorem kummer_inverse_function_iff {H : E → E} {xBar : E}
    (hH : VariationalAnalysis.LocallyLipschitzAt H xBar) :
    (∀ z : E, z ≠ 0 → (0 : E) ∉ thibaultDeriv H xBar z) ↔
      ∃ (U V : Set E) (G : E → E) (L : ℝ≥0),
        IsOpen U ∧ xBar ∈ U ∧ IsOpen V ∧ H xBar ∈ V ∧
        Set.BijOn H U V ∧ (∀ x ∈ U, G (H x) = x) ∧ (∀ y ∈ V, H (G y) = y) ∧
        LipschitzOnWith L G V := by
  constructor
  · intro hthib
    classical
    obtain ⟨K, c, hc, r, hr, hlip, hbilip⟩ :=
      exists_ball_bilipschitz_of_zero_notMem_thibaultDeriv hH hthib
    set U : Set E := Metric.ball xBar r
    have hU_open : IsOpen U := Metric.isOpen_ball
    have hxU : xBar ∈ U := Metric.mem_ball_self hr
    have hinj : Set.InjOn H U := fun x₁ hx₁ x₂ hx₂ hEq ↦ by
      have h0 := hbilip x₁ hx₁ x₂ hx₂
      rw [hEq, sub_self, norm_zero] at h0
      exact sub_eq_zero.1 <| norm_eq_zero.1 <|
        le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (norm_nonneg _)
    set V : Set E := H '' U
    have hV_open : IsOpen V :=
      hU_open.image_of_continuousOn_of_injOn hlip.continuousOn hinj
        (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
    have hyV : H xBar ∈ V := ⟨xBar, hxU, rfl⟩
    let G : E → E := fun y ↦ if hy : ∃ x ∈ U, H x = y then Classical.choose hy else xBar
    have hG_spec : ∀ y ∈ V, G y ∈ U ∧ H (G y) = y := fun y hy ↦ by
      have hex : ∃ x ∈ U, H x = y := hy
      simp only [G, hex, ↓reduceDIte]
      exact Classical.choose_spec hex
    let L : ℝ≥0 := ⟨c⁻¹, inv_nonneg.2 hc.le⟩
    refine ⟨U, V, G, L, hU_open, hxU, hV_open, hyV, hinj.bijOn_image,
      fun x hx ↦ hinj (hG_spec (H x) ⟨x, hx, rfl⟩).1 hx (hG_spec (H x) ⟨x, hx, rfl⟩).2,
      fun y hy ↦ (hG_spec y hy).2,
      lipschitzOnWith_iff_dist_le_mul.2 fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    have h1 := hbilip (G y₁) (hG_spec y₁ hy₁).1 (G y₂) (hG_spec y₂ hy₂).1
    rw [(hG_spec y₁ hy₁).2, (hG_spec y₂ hy₂).2] at h1
    rw [dist_eq_norm, dist_eq_norm, show (L : ℝ) = c⁻¹ from rfl, inv_mul_eq_div]
    exact (le_div_iff₀' hc).2 h1
  · rintro ⟨U, V, G, L, hU_open, hxU, hV_open, hyV, _, hGH, _, hGlip⟩ z hz ⟨xSeq, tSeq, ht_pos,
      hx_lim, ht_lim, hw_lim⟩
    have hy1_lim : Tendsto (fun k ↦ xSeq k + tSeq k • z) atTop (𝓝 xBar) := by
      simpa using hx_lim.add (ht_lim.smul_const z)
    have hHx_lim : Tendsto (fun k ↦ H (xSeq k)) atTop (𝓝 (H xBar)) :=
      hH.continuousAt.tendsto.comp hx_lim
    have hHy_lim : Tendsto (fun k ↦ H (xSeq k + tSeq k • z)) atTop (𝓝 (H xBar)) :=
      hH.continuousAt.tendsto.comp hy1_lim
    have h_ev := (hx_lim.eventually (hU_open.mem_nhds hxU)).and
      ((hy1_lim.eventually (hU_open.mem_nhds hxU)).and
        ((hHx_lim.eventually (hV_open.mem_nhds hyV)).and
          (hHy_lim.eventually (hV_open.mem_nhds hyV))))
    let M : ℝ := (L : ℝ) + 1
    have hM_pos : 0 < M := by positivity
    have hlb : ∀ᶠ k in atTop,
        M⁻¹ * ‖z‖ ≤ ‖(tSeq k)⁻¹ • (H (xSeq k + tSeq k • z) - H (xSeq k))‖ := by
      filter_upwards [h_ev] with k ⟨hxU_k, hyU_k, hHxV_k, hHyV_k⟩
      have htk : 0 < tSeq k := ht_pos k
      have hlip_k := hGlip.dist_le_mul _ hHyV_k _ hHxV_k
      rw [hGH _ hyU_k, hGH _ hxU_k, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg htk.le] at hlip_k
      have hleM : tSeq k * ‖z‖ ≤ M * ‖H (xSeq k + tSeq k • z) - H (xSeq k)‖ :=
        hlip_k.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 htk.le), inv_mul_le_iff₀ hM_pos]
      calc ‖z‖ = (tSeq k)⁻¹ * (tSeq k * ‖z‖) := by field_simp [htk.ne']
        _ ≤ (tSeq k)⁻¹ * (M * ‖H (xSeq k + tSeq k • z) - H (xSeq k)‖) :=
            mul_le_mul_of_nonneg_left hleM (inv_nonneg.2 htk.le)
        _ = M * ((tSeq k)⁻¹ * ‖H (xSeq k + tSeq k • z) - H (xSeq k)‖) := by ring
    have h0 : M⁻¹ * ‖z‖ ≤ 0 := by
      simpa using ge_of_tendsto hw_lim.norm hlb
    exact hz (norm_eq_zero.1 <| le_antisymm
      (nonpos_of_mul_nonpos_right h0 (inv_pos.2 hM_pos)) (norm_nonneg z))

/-- Sufficient condition for metric regularity in terms of Thibault's derivative: if `H : E → E` on
a finite-dimensional real normed space is locally Lipschitz at `xBar` and
`0 ∉ thibaultDeriv H xBar z` whenever `z ≠ 0`, then `H` is metrically regular at `xBar`. -/
theorem isMetricallyRegularAt_of_zero_notMem_thibaultDeriv {H : E → E} {xBar : E}
    (hH : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hthib : ∀ z : E, z ≠ 0 → (0 : E) ∉ thibaultDeriv H xBar z) :
    VariationalAnalysis.IsMetricallyRegularAt H xBar := by
  obtain ⟨U, V, G, L, hU_open, hxU, hV_open, hyV, _, hGH, hHG, hGlip⟩ :=
    (kummer_inverse_function_iff hH).1 hthib
  let κ : ℝ := (L : ℝ) + 1
  have hκ : 0 < κ := by positivity
  refine ⟨κ, hκ, U ∩ H ⁻¹' V,
    Filter.inter_mem (hU_open.mem_nhds hxU)
      (hH.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hyV)),
    V, hV_open.mem_nhds hyV, fun x ⟨hxU', hHxV⟩ y hyV' ↦ ⟨G y, hHG y hyV', ?_⟩⟩
  have h1 := hGlip.dist_le_mul y hyV' (H x) hHxV
  rw [hGH x hxU', dist_eq_norm, dist_eq_norm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (by dsimp [κ]; linarith) (norm_nonneg _))

/-- Local injectivity around `xBar` under trivial Thibault kernel. -/
theorem exists_nhds_injOn_of_zero_notMem_thibaultDeriv {H : E → E} {xBar : E}
    (hH : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hthib : ∀ z : E, z ≠ 0 → (0 : E) ∉ thibaultDeriv H xBar z) :
    ∃ U ∈ 𝓝 xBar, Set.InjOn H U := by
  obtain ⟨U, _, _, _, hU_open, hxU, _, _, hBij, _⟩ := (kummer_inverse_function_iff hH).1 hthib
  exact ⟨U, hU_open.mem_nhds hxU, hBij.injOn⟩

end KummerInverseFunction

/-! ### Part 3: Directional Boundedness and Oscillatory Counterexample -/

section DirectionalBoundedness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Directional boundedness of `H : E → F` around `xBar`: for all `x` sufficiently close to `xBar`
and every direction `z : E`, the right difference quotient `t⁻¹ • (H (x + t • z) - H x)` is bounded
in norm for small `t > 0`. -/
def IsDirectionallyBoundedAround (H : E → F) (xBar : E) : Prop :=
  ∀ᶠ x in 𝓝 xBar, ∀ z : E, ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t⁻¹ • (H (x + t • z) - H x)‖ ≤ M

/-- Definitional unfolding of `IsDirectionallyBoundedAround`. -/
theorem isDirectionallyBoundedAround_def (H : E → F) (xBar : E) :
    IsDirectionallyBoundedAround H xBar =
      (∀ᶠ x in 𝓝 xBar, ∀ z : E, ∃ M : ℝ,
        ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t⁻¹ • (H (x + t • z) - H x)‖ ≤ M) := by rfl

/-- Logical equivalence unfolding `IsDirectionallyBoundedAround`. -/
@[simp, grind =]
theorem isDirectionallyBoundedAround_iff {H : E → F} {xBar : E} :
    IsDirectionallyBoundedAround H xBar ↔
      ∀ᶠ x in 𝓝 xBar, ∀ z : E, ∃ M : ℝ,
        ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t⁻¹ • (H (x + t • z) - H x)‖ ≤ M := by rfl

/-- Guarded `EReal` `Filter.limsup` characterization of `IsDirectionallyBoundedAround`:
`limsup_{t → 0⁺} ‖t⁻¹ • (H (x + t • z) - H x)‖ < ⊤` for all `x` near `xBar` and all `z`. -/
theorem isDirectionallyBoundedAround_iff_limsup_lt_top {H : E → F} {xBar : E} :
    IsDirectionallyBoundedAround H xBar ↔
      ∀ᶠ x in 𝓝 xBar, ∀ z : E,
        Filter.limsup (fun t : ℝ ↦ (‖t⁻¹ • (H (x + t • z) - H x)‖ : EReal)) (𝓝[>] (0 : ℝ)) < ⊤ := by
  rw [isDirectionallyBoundedAround_iff]
  refine eventually_congr (Eventually.of_forall fun x ↦ forall_congr' fun z ↦ ?_)
  constructor
  · rintro ⟨M, hM⟩
    refine (ereal_limsup_le_of_eventually_le (b := (M : EReal)) ?_).trans_lt (EReal.coe_lt_top M)
    exact hM.mono fun t ht ↦ EReal.coe_le_coe_iff.2 ht
  · intro hlt
    set L := Filter.limsup (fun t : ℝ ↦ (‖t⁻¹ • (H (x + t • z) - H x)‖ : EReal)) (𝓝[>] (0 : ℝ))
    have hbot : (0 : EReal) ≤ L :=
      ereal_le_limsup_of_eventually_le (.of_forall fun _ ↦ EReal.coe_nonneg.2 (norm_nonneg _))
    have hne_bot : L ≠ ⊥ := fun hb ↦ by rw [hb] at hbot; exact absurd hbot (by decide)
    have hcoe : ((L.toReal : ℝ) : EReal) = L := EReal.coe_toReal hlt.ne hne_bot
    have hlt1 : L < ((L.toReal + 1 : ℝ) : EReal) := by
      rw [← hcoe]; exact EReal.coe_lt_coe_iff.2 (lt_add_one _)
    exact ⟨L.toReal + 1, (eventually_lt_of_limsup_lt hlt1).mono fun t ht ↦
      (EReal.coe_lt_coe_iff.1 ht).le⟩

/-- Every locally Lipschitz map at `xBar` is directionally bounded around `xBar`. -/
theorem isDirectionallyBoundedAround_of_locallyLipschitzAt {H : E → F} {xBar : E}
    (hH : VariationalAnalysis.LocallyLipschitzAt H xBar) :
    IsDirectionallyBoundedAround H xBar := by
  obtain ⟨K, U, hU, hlip⟩ := hH
  filter_upwards [interior_mem_nhds.2 hU] with x hx z
  have hx_nhds : U ∈ 𝓝 x := Filter.mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
  have ht0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
  have ht_cont : Tendsto (fun t : ℝ ↦ x + t • z) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (ht0.smul_const z)
  refine ⟨(K : ℝ) * ‖z‖, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ht_cont.eventually hx_nhds] with t (ht : 0 < t) hxt
  have hl := hlip.dist_le_mul (x + t • z) hxt x (interior_subset hx)
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hl
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  calc t⁻¹ * ‖H (x + t • z) - H x‖ ≤ t⁻¹ * ((K : ℝ) * (t * ‖z‖)) :=
        mul_le_mul_of_nonneg_left hl (inv_nonneg.2 ht.le)
    _ = (K : ℝ) * ‖z‖ := by field_simp [ht.ne']

/-- Every map that is right directionally differentiable at all points near `xBar` is directionally
bounded around `xBar`. -/
theorem isDirectionallyBoundedAround_of_eventually_hasRightDirDerivAt {H : E → F} {xBar : E}
    (hH : ∀ᶠ x in 𝓝 xBar, ∃ D, Optimization.HasRightDirDerivAt H D x) :
    IsDirectionallyBoundedAround H xBar := by
  filter_upwards [hH] with x ⟨D, hD⟩ z
  refine ⟨‖D z‖ + 1, ?_⟩
  filter_upwards [(hD z).norm.eventually (Iio_mem_nhds (lt_add_one ‖D z‖))] with t ht
  exact ht.le

end DirectionalBoundedness

section SinRecipOscExample

/-- Oscillatory scalar function `x ↦ x * sin (1 / x)` (with `0` at `0`), providing a continuous map
that is directionally bounded around `0` yet not right directionally differentiable at `0`. -/
noncomputable def sinRecipOscFun (x : ℝ) : ℝ :=
  if x = 0 then 0 else x * Real.sin (1 / x)

/-- Definitional unfolding of `sinRecipOscFun`. -/
theorem sinRecipOscFun_def (x : ℝ) :
    sinRecipOscFun x = if x = 0 then 0 else x * Real.sin (1 / x) := by rfl

/-- Value of `sinRecipOscFun` at `0`. -/
@[simp, grind =]
theorem sinRecipOscFun_zero : sinRecipOscFun 0 = 0 := by simp [sinRecipOscFun]

/-- Value of `sinRecipOscFun` away from `0`. -/
@[simp, grind =]
theorem sinRecipOscFun_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    sinRecipOscFun x = x * Real.sin (1 / x) := by simp [sinRecipOscFun, hx]

/-- Pointwise bound `|sinRecipOscFun x| ≤ |x|` for all `x : ℝ`. -/
theorem abs_sinRecipOscFun_le (x : ℝ) : |sinRecipOscFun x| ≤ |x| := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [sinRecipOscFun_of_ne_zero hx, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)

/-- `sinRecipOscFun` is differentiable at every nonzero `x : ℝ`. -/
theorem differentiableAt_sinRecipOscFun_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ sinRecipOscFun x := by
  have heq : sinRecipOscFun =ᶠ[𝓝 x] fun y : ℝ ↦ y * Real.sin (1 / y) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact sinRecipOscFun_of_ne_zero hy
  have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ y * Real.sin (1 / y)) x := by
    have hinv : DifferentiableAt ℝ (fun y : ℝ ↦ 1 / y) x := by
      simpa [one_div] using differentiableAt_inv hx
    exact differentiableAt_id.mul (Real.differentiable_sin.differentiableAt.comp x hinv)
  exact hdiff.congr_of_eventuallyEq heq

/-- `sinRecipOscFun` is continuous on `ℝ`. -/
theorem continuous_sinRecipOscFun : Continuous sinRecipOscFun := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [sinRecipOscFun_zero, Real.dist_eq, sub_zero]
    rw [Real.dist_eq, sub_zero] at hy
    exact (abs_sinRecipOscFun_le y).trans_lt hy
  · exact (differentiableAt_sinRecipOscFun_of_ne_zero hx).continuousAt

/-- `sinRecipOscFun` is directionally bounded around `0`. -/
theorem isDirectionallyBoundedAround_sinRecipOscFun :
    IsDirectionallyBoundedAround sinRecipOscFun 0 := by
  refine Eventually.of_forall fun x z ↦ ?_
  by_cases hx : x = 0
  · subst hx
    refine ⟨|z|, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, sinRecipOscFun_zero, sub_zero, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_of_pos (inv_pos.2 ht)]
    calc t⁻¹ * |sinRecipOscFun (t * z)| ≤ t⁻¹ * |t * z| :=
          mul_le_mul_of_nonneg_left (abs_sinRecipOscFun_le _) (inv_nonneg.2 ht.le)
      _ = |z| := by rw [abs_mul, abs_of_pos ht, inv_mul_cancel_left₀ ht.ne']
  · have hd := (differentiableAt_sinRecipOscFun_of_ne_zero hx).hasFDerivAt.hasRightDirDerivAt
    refine ⟨‖fderiv ℝ sinRecipOscFun x z‖ + 1, ?_⟩
    filter_upwards [(hd z).norm.eventually
      (Iio_mem_nhds (lt_add_one ‖fderiv ℝ sinRecipOscFun x z‖))] with t ht
    exact ht.le

/-- `sinRecipOscFun` is not right directionally differentiable at `0`. -/
theorem not_exists_hasRightDirDerivAt_sinRecipOscFun_zero :
    ¬ ∃ D, Optimization.HasRightDirDerivAt sinRecipOscFun D 0 := by
  rintro ⟨D, hD⟩
  let t₁ : ℕ → ℝ := fun k ↦ (2 * Real.pi * ((k : ℝ) + 1) + Real.pi / 2)⁻¹
  let t₂ : ℕ → ℝ := fun k ↦ (2 * Real.pi * ((k : ℝ) + 1))⁻¹
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht₁_pos : ∀ k, 0 < t₁ k := fun k ↦ inv_pos.2 (by positivity)
  have ht₂_pos : ∀ k, 0 < t₂ k := fun k ↦ inv_pos.2 (by positivity)
  have ht₁_le : ∀ k, t₁ k ≤ ((k : ℝ) + 1)⁻¹ := fun k ↦
    inv_anti₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      (by nlinarith [Real.two_le_pi, show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
  have ht₂_le : ∀ k, t₂ k ≤ ((k : ℝ) + 1)⁻¹ := fun k ↦
    inv_anti₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      (by nlinarith [Real.two_le_pi, show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
  have ht₁_gt : Tendsto t₁ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun k ↦ (ht₁_pos k).le) ht₁_le tendsto_inv_add_one,
      .of_forall ht₁_pos⟩
  have ht₂_gt : Tendsto t₂ atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun k ↦ (ht₂_pos k).le) ht₂_le tendsto_inv_add_one,
      .of_forall ht₂_pos⟩
  have hlim₁ : Tendsto (fun k ↦ (t₁ k)⁻¹ * (sinRecipOscFun (0 + t₁ k * 1) - sinRecipOscFun 0))
      atTop (𝓝 (D 1)) :=
    ((hD 1).comp ht₁_gt).congr fun k ↦ by simp [smul_eq_mul]
  have hlim₂ : Tendsto (fun k ↦ (t₂ k)⁻¹ * (sinRecipOscFun (0 + t₂ k * 1) - sinRecipOscFun 0))
      atTop (𝓝 (D 1)) :=
    ((hD 1).comp ht₂_gt).congr fun k ↦ by simp [smul_eq_mul]
  have hval₁ : ∀ k, (t₁ k)⁻¹ * (sinRecipOscFun (0 + t₁ k * 1) - sinRecipOscFun 0) = 1 := fun k ↦ by
    rw [zero_add, mul_one, sinRecipOscFun_zero, sub_zero,
      sinRecipOscFun_of_ne_zero (ht₁_pos k).ne', inv_mul_cancel_left₀ (ht₁_pos k).ne']
    dsimp only [t₁]
    rw [one_div, inv_inv, add_comm,
      show 2 * Real.pi * ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hval₂ : ∀ k, (t₂ k)⁻¹ * (sinRecipOscFun (0 + t₂ k * 1) - sinRecipOscFun 0) = 0 := fun k ↦ by
    rw [zero_add, mul_one, sinRecipOscFun_zero, sub_zero,
      sinRecipOscFun_of_ne_zero (ht₂_pos k).ne', inv_mul_cancel_left₀ (ht₂_pos k).ne']
    dsimp only [t₂]
    rw [one_div, inv_inv,
      show 2 * Real.pi * ((k : ℝ) + 1) = (0 : ℝ) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_zero]
  have hD1 : D 1 = 1 := tendsto_nhds_unique hlim₁ (tendsto_const_nhds.congr fun k ↦ (hval₁ k).symm)
  have hD0 : D 1 = 0 := tendsto_nhds_unique hlim₂ (tendsto_const_nhds.congr fun k ↦ (hval₂ k).symm)
  linarith

/-- Exact `EReal` radial `limsup` computation for `sinRecipOscFun` at `0`: for every `z : ℝ`,
`limsup_{t → 0⁺} |t⁻¹ * (sinRecipOscFun (t * z) - sinRecipOscFun 0)| = |z|`. -/
theorem limsup_sinRecipOscFun_zero (z : ℝ) :
    Filter.limsup
        (fun t : ℝ ↦ ((|t⁻¹ * (sinRecipOscFun (t * z) - sinRecipOscFun 0)| : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) = ((|z| : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [EReal.coe_le_coe_iff, sinRecipOscFun_zero, sub_zero, abs_mul, abs_of_pos (inv_pos.2 ht)]
    calc t⁻¹ * |sinRecipOscFun (t * z)| ≤ t⁻¹ * |t * z| :=
          mul_le_mul_of_nonneg_left (abs_sinRecipOscFun_le _) (inv_nonneg.2 ht.le)
      _ = |z| := by rw [abs_mul, abs_of_pos ht, inv_mul_cancel_left₀ ht.ne']
  · by_cases hz : z = 0
    · subst hz
      rw [abs_zero]
      exact ereal_le_limsup_of_eventually_le
        (.of_forall fun _ ↦ EReal.coe_nonneg.2 (abs_nonneg _))
    · have hz_pos : 0 < |z| := abs_pos.2 hz
      have hpi : 0 < Real.pi := Real.pi_pos
      let tk : ℕ → ℝ := fun k ↦ (|z| * (2 * Real.pi * ((k : ℝ) + 1) + Real.pi / 2))⁻¹
      have htk_pos : ∀ k, 0 < tk k := fun k ↦ inv_pos.2 (mul_pos hz_pos (by positivity))
      have htk_le : ∀ k, tk k ≤ |z|⁻¹ * ((k : ℝ) + 1)⁻¹ := fun k ↦ by
        dsimp only [tk]
        rw [mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hz_pos.le)
        exact inv_anti₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)
          (by nlinarith [Real.two_le_pi, show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
      have htk_gt : Tendsto tk atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun k ↦ (htk_pos k).le) htk_le
          (by simpa using tendsto_inv_add_one.const_mul |z|⁻¹), .of_forall htk_pos⟩
      refine le_limsup_ereal_of_tendsto htk_gt ?_
      refine (tendsto_const_nhds (x := ((|z| : ℝ) : EReal))).congr fun k ↦ ?_
      congr 1
      have htz_ne : tk k * z ≠ 0 := mul_ne_zero (htk_pos k).ne' hz
      rw [sinRecipOscFun_zero, sub_zero, sinRecipOscFun_of_ne_zero htz_ne]
      have hmul : (tk k)⁻¹ * (tk k * z * Real.sin (1 / (tk k * z))) =
          z * Real.sin (1 / (tk k * z)) := by
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (htk_pos k).ne', one_mul]
      rw [hmul, abs_mul]
      have hsin_abs : |Real.sin (1 / (tk k * z))| = 1 := by
        let θ : ℝ := 2 * Real.pi * ((k : ℝ) + 1) + Real.pi / 2
        have hsinθ : Real.sin θ = 1 := by
          dsimp only [θ]
          rw [add_comm,
            show 2 * Real.pi * ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) by
              push_cast; ring,
            Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
        rcases lt_or_gt_of_ne hz with hneg | hpos
        · have harg : 1 / (tk k * z) = -θ := by
            dsimp only [tk, θ]
            rw [abs_of_neg hneg]
            field_simp [hz]
          rw [harg, Real.sin_neg, abs_neg, hsinθ, abs_one]
        · have harg : 1 / (tk k * z) = θ := by
            dsimp only [tk, θ]
            rw [abs_of_pos hpos]
            field_simp [hz]
          rw [harg, hsinθ, abs_one]
      rw [hsin_abs, mul_one]

end SinRecipOscExample

/-! ### Part 4: Graphical Derivatives vs. Generalized Jacobians and Strict Inclusions -/

section GraphicalVsClarke

/-- Under `LocallyLipschitzAt H xBar` on real normed spaces, the single-valued graphical derivative
`graphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z` is contained in `thibaultDeriv H xBar z`
(in fact via radial difference quotients at `xBar`). -/
theorem graphicalDeriv_singleton_subset_thibaultDeriv_of_locallyLipschitzAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : E → F} {xBar : E} (hH : VariationalAnalysis.LocallyLipschitzAt H xBar) (z : E) :
    VariationalAnalysis.graphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z ⊆
      thibaultDeriv H xBar z := by
  intro w hw
  rw [VariationalAnalysis.mem_graphicalDeriv_iff,
    VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos] at hw
  obtain ⟨tSeq, pSeq, ht_pos, ht_lim, hp_lim, hp_mem⟩ := hw
  obtain ⟨K, U, hU, hlip⟩ := hH
  have hu_lim : Tendsto (fun k ↦ (pSeq k).1) atTop (𝓝 z) :=
    (continuous_fst.tendsto (z, w)).comp hp_lim
  have hv_lim : Tendsto (fun k ↦ (pSeq k).2) atTop (𝓝 w) :=
    (continuous_snd.tendsto (z, w)).comp hp_lim
  have hx1 : Tendsto (fun k ↦ xBar + tSeq k • (pSeq k).1) atTop (𝓝 xBar) := by
    simpa using (tendsto_const_nhds (x := xBar)).add (ht_lim.smul hu_lim)
  have hx2 : Tendsto (fun k ↦ xBar + tSeq k • z) atTop (𝓝 xBar) := by
    simpa using (tendsto_const_nhds (x := xBar)).add (ht_lim.smul_const z)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hx1.eventually hU).and (hx2.eventually hU))
  refine ⟨fun _ ↦ xBar, fun k ↦ tSeq (k + N), fun k ↦ ht_pos (k + N), tendsto_const_nhds,
    ht_lim.comp (tendsto_add_atTop_nat N), ?_⟩
  have hdiff_zero : Tendsto (fun k ↦
      (tSeq (k + N))⁻¹ • (H (xBar + tSeq (k + N) • z) - H xBar) - (pSeq (k + N)).2)
      atTop (𝓝 (0 : F)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by
        simpa using ((tendsto_iff_norm_sub_tendsto_zero.1
          (hu_lim.comp (tendsto_add_atTop_nat N))).const_mul (K : ℝ)))
    have htk : 0 < tSeq (k + N) := ht_pos (k + N)
    have hmem_k : H xBar + tSeq (k + N) • (pSeq (k + N)).2 =
        H (xBar + tSeq (k + N) • (pSeq (k + N)).1) :=
      mem_singleton_iff.1 (hp_mem (k + N))
    have hp2_eq : (pSeq (k + N)).2 =
        (tSeq (k + N))⁻¹ • (H (xBar + tSeq (k + N) • (pSeq (k + N)).1) - H xBar) := by
      rw [← hmem_k, add_sub_cancel_left, inv_smul_smul₀ htk.ne']
    rw [hp2_eq, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 htk.le)]
    have h1 := (hN (k + N) (Nat.le_add_left N k)).1
    have h2 := (hN (k + N) (Nat.le_add_left N k)).2
    have hl := hlip.dist_le_mul _ h2 _ h1
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg htk.le, norm_sub_rev z] at hl
    calc (tSeq (k + N))⁻¹ * ‖H (xBar + tSeq (k + N) • z) -
            H (xBar + tSeq (k + N) • (pSeq (k + N)).1)‖
        ≤ (tSeq (k + N))⁻¹ * ((K : ℝ) * (tSeq (k + N) * ‖(pSeq (k + N)).1 - z‖)) :=
          mul_le_mul_of_nonneg_left hl (inv_nonneg.2 htk.le)
      _ = (K : ℝ) * ‖(pSeq (k + N)).1 - z‖ := by field_simp [htk.ne']
  simpa using hdiff_zero.add (hv_lim.comp (tendsto_add_atTop_nat N))

/-- Relationship between the graphical derivative and Clarke's generalized Jacobian: on
finite-dimensional real normed spaces, if `H : E → F` is locally Lipschitz at `xBar`, then
`graphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z ⊆ (fun A ↦ A z) '' clarkeJacobian H xBar` for
all `z : E`. -/
theorem graphicalDeriv_singleton_subset_clarkeJacobian_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : E → F} {xBar : E} (hH : VariationalAnalysis.LocallyLipschitzAt H xBar) (z : E) :
    VariationalAnalysis.graphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z ⊆
      (fun A : E →L[ℝ] F ↦ A z) '' VariationalAnalysis.clarkeJacobian H xBar :=
  (graphicalDeriv_singleton_subset_thibaultDeriv_of_locallyLipschitzAt hH z).trans
    (thibaultDeriv_subset_clarkeJacobian_apply hH z)

/-- If `H : E → F` has right directional derivative `D` at `xBar`, then `D z` belongs to the
graphical derivative `graphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z` for every `z : E`. -/
theorem mem_graphicalDeriv_singleton_of_hasRightDirDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : E → F} {D : E → F} {xBar : E}
    (hD : Optimization.HasRightDirDerivAt H D xBar) (z : E) :
    D z ∈ VariationalAnalysis.graphicalDeriv (fun x ↦ {H x}) xBar (H xBar) z := by
  rw [VariationalAnalysis.mem_graphicalDeriv_iff]
  refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
    (ξ := fun t : ℝ ↦ (xBar + t • z, H (xBar + t • z)))
    (Eventually.of_forall fun _ ↦ rfl) ?_
  have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (xBar + t • z - xBar)) (𝓝[>] (0 : ℝ)) (𝓝 z) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne']
  exact h1.prodMk_nhds (hD z)

/-- Qi–Sun directional-derivative representation: on finite-dimensional real normed spaces, if
`H : E → F` is locally Lipschitz at `xBar` and has right directional derivative `D` at `xBar`, then
for every `z : E` there exists `A ∈ clarkeJacobian H xBar` such that `D z = A z`. -/
theorem exists_mem_clarkeJacobian_apply_eq_of_hasRightDirDerivAt {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : E → F} {D : E → F} {xBar : E}
    (hH : VariationalAnalysis.LocallyLipschitzAt H xBar)
    (hD : Optimization.HasRightDirDerivAt H D xBar) (z : E) :
    ∃ A ∈ VariationalAnalysis.clarkeJacobian H xBar, D z = A z := by
  obtain ⟨A, hA, hAz⟩ := graphicalDeriv_singleton_subset_clarkeJacobian_apply hH z
    (mem_graphicalDeriv_singleton_of_hasRightDirDerivAt hD z)
  exact ⟨A, hA, hAz.symm⟩

end GraphicalVsClarke

section AbsStrictInclusionExample

/-- Right directional derivative of `abs : ℝ → ℝ` at `0`: `HasRightDirDerivAt abs abs 0`. -/
theorem hasRightDirDerivAt_abs_zero :
    Optimization.HasRightDirDerivAt (abs : ℝ → ℝ) abs 0 := by
  intro z
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp [smul_eq_mul, abs_mul, abs_of_pos ht, inv_mul_cancel_left₀ ht.ne']

/-- Exact graphical derivative of `x ↦ {|x|}` at `(0, 0)` in direction `1`: `{1}`. -/
theorem graphicalDeriv_abs_zero_one :
    VariationalAnalysis.graphicalDeriv (fun x : ℝ ↦ {|x|}) 0 0 1 = {1} := by
  refine Subset.antisymm (fun w hw ↦ ?_) ?_
  · rw [VariationalAnalysis.mem_graphicalDeriv_iff,
      VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos] at hw
    obtain ⟨tSeq, pSeq, ht_pos, _, hp_lim, hp_mem⟩ := hw
    have hu_lim : Tendsto (fun k ↦ (pSeq k).1) atTop (𝓝 (1 : ℝ)) :=
      (continuous_fst.tendsto (1, w)).comp hp_lim
    have hv_lim : Tendsto (fun k ↦ (pSeq k).2) atTop (𝓝 w) :=
      (continuous_snd.tendsto (1, w)).comp hp_lim
    have hev : ∀ᶠ k in atTop, (pSeq k).2 = (pSeq k).1 := by
      filter_upwards [hu_lim.eventually (Ioi_mem_nhds zero_lt_one)] with k (hk : 0 < (pSeq k).1)
      have hmem : 0 + tSeq k * (pSeq k).2 = |0 + tSeq k * (pSeq k).1| := by
        simpa [smul_eq_mul] using mem_singleton_iff.1 (hp_mem k)
      rw [zero_add, zero_add, abs_of_pos (mul_pos (ht_pos k) hk)] at hmem
      exact mul_left_cancel₀ (ht_pos k).ne' hmem
    rw [mem_singleton_iff]
    exact tendsto_nhds_unique hv_lim (hu_lim.congr' (hev.mono fun _ h ↦ h.symm))
  · rw [singleton_subset_iff]
    simpa using
      mem_graphicalDeriv_singleton_of_hasRightDirDerivAt hasRightDirDerivAt_abs_zero (1 : ℝ)

/-- Convex hull of `graphicalDeriv (fun x : ℝ ↦ {|x|}) 0 0 1` equals `{1}`. -/
theorem convexHull_graphicalDeriv_abs_zero_one :
    convexHull ℝ (VariationalAnalysis.graphicalDeriv (fun x : ℝ ↦ {|x|}) 0 0 1) = {1} := by
  rw [graphicalDeriv_abs_zero_one, convexHull_singleton]

/-- Directional evaluation of `bouligandJacobian (abs : ℝ → ℝ) 0` at `1` equals `{-1, 1}`. -/
theorem bouligandJacobian_abs_zero_apply_one :
    (fun A : ℝ →L[ℝ] ℝ ↦ A 1) '' VariationalAnalysis.bouligandJacobian (abs : ℝ → ℝ) 0 =
      {-1, 1} := by
  rw [VariationalAnalysis.bouligandJacobian_abs_zero]
  ext y
  simp [or_comm]

/-- Directional evaluation of `clarkeJacobian (abs : ℝ → ℝ) 0` at `1` equals `[-1, 1]`. -/
theorem clarkeJacobian_abs_zero_apply_one :
    (fun A : ℝ →L[ℝ] ℝ ↦ A 1) '' VariationalAnalysis.clarkeJacobian (abs : ℝ → ℝ) 0 =
      Set.Icc (-1 : ℝ) 1 := by
  rw [VariationalAnalysis.clarkeJacobian_abs_zero, ← image_comp]
  ext y
  simp

/-- Strict inclusion `convexHull ℝ (D(|·|)(0)(1)) ⊂ ∂_B(|·|)(0)(1)`. -/
theorem convexHull_graphicalDeriv_abs_ssubset_bouligandJacobian :
    convexHull ℝ (VariationalAnalysis.graphicalDeriv (fun x : ℝ ↦ {|x|}) 0 0 1) ⊂
      (fun A : ℝ →L[ℝ] ℝ ↦ A 1) '' VariationalAnalysis.bouligandJacobian (abs : ℝ → ℝ) 0 := by
  rw [convexHull_graphicalDeriv_abs_zero_one, bouligandJacobian_abs_zero_apply_one,
    ssubset_iff_subset_ne]
  refine ⟨by simp, fun hEq ↦ ?_⟩
  have hmem : (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) := by simp
  rw [← hEq, mem_singleton_iff] at hmem
  norm_num at hmem

/-- Strict inclusion `∂_B(|·|)(0)(1) ⊂ ∂_C(|·|)(0)(1)`. -/
theorem bouligandJacobian_abs_ssubset_clarkeJacobian :
    (fun A : ℝ →L[ℝ] ℝ ↦ A 1) '' VariationalAnalysis.bouligandJacobian (abs : ℝ → ℝ) 0 ⊂
      (fun A : ℝ →L[ℝ] ℝ ↦ A 1) '' VariationalAnalysis.clarkeJacobian (abs : ℝ → ℝ) 0 := by
  rw [bouligandJacobian_abs_zero_apply_one, clarkeJacobian_abs_zero_apply_one,
    ssubset_iff_subset_ne]
  refine ⟨fun x hx ↦ ?_, fun hEq ↦ ?_⟩
  · rcases hx with rfl | rfl <;> norm_num
  · have hmem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    rw [← hEq] at hmem
    rcases hmem with h0 | h0 <;> norm_num at h0

end AbsStrictInclusionExample

end Papers.arxiv_1009_0410
