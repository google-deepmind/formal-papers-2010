module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
W. Ross Morrow and Steven J. Skerlos, "Fixed-Point Approaches to Computing Bertrand-Nash
Equilibrium Prices Under Mixed-Logit Demand: A Technical Framework for Analysis and Efficient
Computational Methods", arXiv:1012.5836 (v1), https://arxiv.org/abs/1012.5836. Original paper
copyright (c) 2010 the authors, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1012_5836.ConcreteModels
public import Papers.arxiv_1012_5836.VariationalAndResolution

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Separation.Hausdorff
import Papers.arxiv_1012_5836.ProfitsAndDerivatives

/-!
# Resolution of Equilibria with $\zeta$ and Repaired Subquadratic Utility Bounds

Formalization of Section 5.1.3 (`othermethods.tex`, lines 187–401) of Morrow & Skerlos
(`arXiv:1012.5836v1`):
1. **Repaired Claim `MustBeSubQuadratic`**: for $C^2$ utility $w : (0, \varsigma) \to \mathbb{R}$
   with $w' < 0$ and $w'(p) \to -\infty$ as $p \uparrow \varsigma$, the ratio
   $w''(p) / (w'(p))^2$ is frequently strictly negative near $\varsigma$
   (`mustBeSubQuadratic_frequently_neg`) and satisfies $L \le 0 < 1$ whenever its left-hand limit
   $L$ exists (`mustBeSubQuadratic_of_tendsto`), while any eventual upper bound
   $w''(p) / (w'(p))^2 \le \kappa$ combined with $w(p) \to -\infty$ automatically forces
   $w'(p) \to -\infty$ (`deriv_tendsto_atBot_of_ratio_eventually_le`).
2. **Finite-sample resolution of equilibria (`finiteSample_resolution_of_gt`,
   `finiteSample_resolution_of_ge`, `finiteSample_resolution_of_ge_of_tendsto_ratio`)**: in any
   finite-sample empirical model with distinct finite reservation prices
   $0 < \varsigma_1 < \dots < \varsigma_S$, if $\mathbf{p} = \mathbf{c} + \bsym{\zeta}(\mathbf{p})$
   and $p_k \ge \varsigma_S$, then firm $f(k)$'s profit strictly increases on
   $(\varsigma_S - \delta, \varsigma_S)$ and any exclusion price $t \ge \varsigma_S$ strictly
   dominates prices in $(\varsigma_S - \delta, \varsigma_S)$.
3. **Berry-Levinsohn-Pakes (1995) finite-sample simulator (`blpFiniteSampleModel`,
   `EX:ResolutionExample`)**: concrete verification of equilibrium resolution for logarithmic
   income-constrained utilities $u_j(\theta_s, p_j) = \alpha \log(\phi_s - p_j) + v_{j,s}$.

## Main declarations
- `Papers.arxiv_1012_5836.mustBeSubQuadratic_frequently_neg`,
  `Papers.arxiv_1012_5836.mustBeSubQuadratic_of_tendsto`,
  `Papers.arxiv_1012_5836.deriv_tendsto_atBot_of_ratio_eventually_le`.
- `Papers.arxiv_1012_5836.finiteSampleLastIndex`,
  `Papers.arxiv_1012_5836.finiteSampleModel_ςStar_eq_last`,
  `Papers.arxiv_1012_5836.finiteSample_resolution_of_gt`,
  `Papers.arxiv_1012_5836.finiteSample_resolution_of_ge`,
  `Papers.arxiv_1012_5836.finiteSample_resolution_of_ge_of_tendsto_ratio`.
- `Papers.arxiv_1012_5836.blpFiniteSampleModel`,
  `Papers.arxiv_1012_5836.blpFiniteSampleModel_resolution_gt`,
  `Papers.arxiv_1012_5836.blpFiniteSampleModel_resolution_ge`.

## Source correspondence
- `othermethods.tex`, Section 5.1.3 (lines 187–401):
  Example `\label{EX:ResolutionExample}` (`blpFiniteSampleModel_resolution_gt`),
  finite-sample resolution proposition (`finiteSample_resolution_of_ge`,
  `finiteSample_resolution_of_ge_of_tendsto_ratio`), and Claim `\label{MustBeSubQuadratic}`
  (`mustBeSubQuadratic_frequently_neg`, `mustBeSubQuadratic_of_tendsto`).

## Formalization Notes
- `othermethods.tex` (lines 368–401, Claim `MustBeSubQuadratic`, and
  lines 281–366): $C^2$ regularity with $w' < 0$ and $w' \to -\infty$ implies that
  $w'' / (w')^2$ cannot remain nonnegative near $\varsigma$ (`mustBeSubQuadratic_frequently_neg`)
  and has limit $\le 0 < 1$ whenever that limit exists (`mustBeSubQuadratic_of_tendsto`), though
  the limit itself need not exist (`oscillatingUtil` in `Counterexamples.lean`). Accordingly, the
  $p_k = \varsigma_S$ case of `finiteSample_resolution_of_ge` assumes an eventual upper bound
  $< 1$ on $w'' / (w')^2$, and `finiteSample_resolution_of_ge_of_tendsto_ratio` recovers the
  unguarded conclusion whenever $\lim_{q \uparrow \varsigma_S} w''(q) / (w'(q))^2$ exists. In
  addition, lines 331–335 omit the $+ (Dw_k) P_k^L (p_k - c_k)$ term when expanding
  $\sum_{j \in J_{f(k)}} (D_k P_j^L)(p_j - c_j)$, which does not affect the conclusion because both
  terms vanish as $q \uparrow \varsigma_S$ under `HasVanishingLambdaAssump`.
-/

@[expose] public section

namespace Papers.arxiv_1012_5836

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

section SubQuadraticBounds

private lemma hasDerivAt_neg_inv_deriv {w : ℝ → ℝ} {ς q : ℝ}
    (hw_cd : ContDiffOn ℝ 2 w (Set.Ioo 0 ς)) (hq : q ∈ Set.Ioo 0 ς)
    (hw_neg : deriv w q < 0) :
    HasDerivAt (fun x ↦ -(deriv w x)⁻¹) (deriv (deriv w) q / (deriv w q) ^ 2) q := by
  have hd : DifferentiableAt ℝ (deriv w) q :=
    ((hw_cd.deriv_of_isOpen isOpen_Ioo (m := 1) (by norm_num)).differentiableOn
      one_ne_zero q hq).differentiableAt (isOpen_Ioo.mem_nhds hq)
  convert (hd.hasDerivAt.inv hw_neg.ne).neg using 1
  ring

/-- Repaired Claim `MustBeSubQuadratic` (frequency form): for `C^2` utility `w` on `(0, ς)` with
`w' < 0` and `w'(p) → -∞` as `p ↑ ς`, the ratio `w''(p) / (w'(p))^2` is frequently strictly
negative as `p ↑ ς` (and hence cannot remain `≥ 0` on any left neighborhood of `ς`). -/
theorem mustBeSubQuadratic_frequently_neg {w : ℝ → ℝ} {ς : ℝ} (hς : 0 < ς)
    (hw_cd : ContDiffOn ℝ 2 w (Set.Ioo 0 ς)) (hw_neg : ∀ p ∈ Set.Ioo 0 ς, deriv w p < 0)
    (hw_bot : Tendsto (deriv w) (𝓝[<] ς) atBot) :
    ∃ᶠ p in 𝓝[<] ς, deriv (deriv w) p / (deriv w p) ^ 2 < 0 := by
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨a, ha_lt_mem, ha_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
  have ha_lt : a < ς := ha_lt_mem
  by_contra hnone
  push Not at hnone
  let p₀ : ℝ := (max a 0 + ς) / 2
  have hp₀_gt_a : a < p₀ := by dsimp [p₀]; linarith [le_max_left a 0, ha_lt]
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; linarith [le_max_right a 0, hς]
  have hp₀_lt : p₀ < ς := by dsimp [p₀]; linarith [max_lt ha_lt hς]
  let g : ℝ → ℝ := fun x ↦ -(deriv w x)⁻¹
  have hg_hd : ∀ x ∈ Set.Ico p₀ ς,
      HasDerivAt g (deriv (deriv w) x / (deriv w x) ^ 2) x := fun x hx ↦
    hasDerivAt_neg_inv_deriv hw_cd ⟨lt_of_lt_of_le hp₀_pos hx.1, hx.2⟩
      (hw_neg x ⟨lt_of_lt_of_le hp₀_pos hx.1, hx.2⟩)
  have hg_mono : MonotoneOn g (Set.Ico p₀ ς) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico p₀ ς)
      (fun x hx ↦ (hg_hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ico] at hx
      exact (hg_hd x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ico] at hx; rw [(hg_hd x ⟨hx.1.le, hx.2⟩).deriv]
      exact hnone x (ha_sub ⟨lt_trans hp₀_gt_a hx.1, hx.2⟩)
  have hg_lim : Tendsto g (𝓝[<] ς) (nhds 0) := by
    simpa [g] using (tendsto_inv_atBot_zero.comp hw_bot).neg
  have hg_le : ∀ᶠ x in 𝓝[<] ς, g p₀ ≤ g x := by
    filter_upwards [Ioo_mem_nhdsLT hp₀_lt] with x hx
    exact hg_mono ⟨le_rfl, hp₀_lt⟩ ⟨hx.1.le, hx.2⟩ hx.1.le
  exact (neg_pos.mpr (inv_lt_zero.mpr (hw_neg p₀ ⟨hp₀_pos, hp₀_lt⟩))).not_ge
    (ge_of_tendsto hg_lim hg_le)

/-- Repaired Claim `MustBeSubQuadratic` (limit form): whenever `w''(p) / (w'(p))^2` admits a
left-hand limit `L` as `p ↑ ς` for `C^2` utility `w` with `w' < 0` and `w' → -∞`, necessarily
`L ≤ 0` and hence `L < 1`. -/
theorem mustBeSubQuadratic_of_tendsto {w : ℝ → ℝ} {ς L : ℝ} (hς : 0 < ς)
    (hw_cd : ContDiffOn ℝ 2 w (Set.Ioo 0 ς)) (hw_neg : ∀ p ∈ Set.Ioo 0 ς, deriv w p < 0)
    (hw_bot : Tendsto (deriv w) (𝓝[<] ς) atBot)
    (htend : Tendsto (fun p ↦ deriv (deriv w) p / (deriv w p) ^ 2) (𝓝[<] ς) (nhds L)) :
    L ≤ 0 ∧ L < 1 := by
  have hle : L ≤ 0 := by
    by_contra hpos
    have hev : ∀ᶠ p in 𝓝[<] ς, 0 ≤ deriv (deriv w) p / (deriv w p) ^ 2 :=
      (htend.eventually (Ioi_mem_nhds (not_le.mp hpos))).mono fun _ hp ↦ le_of_lt hp
    exact (mustBeSubQuadratic_frequently_neg hς hw_cd hw_neg hw_bot) (hev.mono fun _ hp ↦ hp.not_gt)
  exact ⟨hle, by linarith⟩

/-- Any eventual upper bound `w''(p) / (w'(p))^2 ≤ κ` near a finite reservation price `ς`,
combined with `w' < 0` and `w(p) → -∞` as `p ↑ ς`, automatically forces `w'(p) → -∞` as `p ↑ ς`. -/
theorem deriv_tendsto_atBot_of_ratio_eventually_le {w : ℝ → ℝ} {ς κ : ℝ} (hς : 0 < ς)
    (hw_cd : ContDiffOn ℝ 2 w (Set.Ioo 0 ς)) (hw_neg : ∀ p ∈ Set.Ioo 0 ς, deriv w p < 0)
    (hw_val_bot : Tendsto w (𝓝[<] ς) atBot)
    (hratio : ∀ᶠ p in 𝓝[<] ς, deriv (deriv w) p / (deriv w p) ^ 2 ≤ κ) :
    Tendsto (deriv w) (𝓝[<] ς) atBot := by
  obtain ⟨a, ha_lt_mem, ha_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hratio
  have ha_lt : a < ς := ha_lt_mem
  let p₀ : ℝ := (max a 0 + ς) / 2
  have hp₀_gt_a : a < p₀ := by dsimp [p₀]; linarith [le_max_left a 0, ha_lt]
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; linarith [le_max_right a 0, hς]
  have hp₀_lt : p₀ < ς := by dsimp [p₀]; linarith [max_lt ha_lt hς]
  let h : ℝ → ℝ := fun x ↦ -(deriv w x)⁻¹ - κ * x
  have hh_hd : ∀ x ∈ Set.Ico p₀ ς,
      HasDerivAt h (deriv (deriv w) x / (deriv w x) ^ 2 - κ) x := fun x hx ↦ by
    have hg := hasDerivAt_neg_inv_deriv hw_cd ⟨lt_of_lt_of_le hp₀_pos hx.1, hx.2⟩
      (hw_neg x ⟨lt_of_lt_of_le hp₀_pos hx.1, hx.2⟩)
    simpa [h] using hg.fun_sub ((hasDerivAt_id x).const_mul κ)
  have hh_anti : AntitoneOn h (Set.Ico p₀ ς) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico p₀ ς)
      (fun x hx ↦ (hh_hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Ico] at hx
      exact (hh_hd x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ico] at hx; rw [(hh_hd x ⟨hx.1.le, hx.2⟩).deriv]
      have hx_le : deriv (deriv w) x / (deriv w x) ^ 2 ≤ κ :=
        ha_sub ⟨lt_trans hp₀_gt_a hx.1, hx.2⟩
      linarith
  have hh_bdd : BddBelow (h '' Set.Ioo p₀ ς) := by
    refine ⟨-|κ| * ς, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hg_pos : 0 < -(deriv w x)⁻¹ :=
      neg_pos.mpr (inv_lt_zero.mpr (hw_neg x ⟨lt_trans hp₀_pos hx.1, hx.2⟩))
    have hkx : κ * x ≤ |κ| * ς :=
      (le_abs_self (κ * x)).trans
        (by rw [abs_mul, abs_of_pos (lt_trans hp₀_pos hx.1)]; gcongr; exact hx.2.le)
    dsimp [h]; linarith
  have hh_ne : (h '' Set.Ioo p₀ ς).Nonempty :=
    ⟨h ((p₀ + ς) / 2), ⟨(p₀ + ς) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
  set M := sInf (h '' Set.Ioo p₀ ς)
  have hh_lim : Tendsto h (𝓝[<] ς) (nhds M) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨q₁, hq₁, rfl⟩, hq₁_lt⟩ := exists_lt_of_csInf_lt hh_ne (lt_add_of_pos_right M hε)
    filter_upwards [Ioo_mem_nhdsLT hq₁.2] with q hq
    have hq_Ioo : q ∈ Set.Ioo p₀ ς := ⟨lt_trans hq₁.1 hq.1, hq.2⟩
    have hle1 : M ≤ h q := csInf_le hh_bdd ⟨q, hq_Ioo, rfl⟩
    have hle2 : h q ≤ h q₁ := hh_anti ⟨hq₁.1.le, hq₁.2⟩ ⟨hq_Ioo.1.le, hq_Ioo.2⟩ hq.1.le
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]; linarith
  let g : ℝ → ℝ := fun x ↦ -(deriv w x)⁻¹
  have hg_lim : Tendsto g (𝓝[<] ς) (nhds (M + κ * ς)) := by
    have hlin : Tendsto (fun x : ℝ ↦ κ * x) (𝓝[<] ς) (nhds (κ * ς)) :=
      (continuous_const.mul continuous_id).continuousWithinAt
    exact (hh_lim.add hlin).congr fun x ↦ by dsimp [h, g]; ring
  set L := M + κ * ς
  have hL_nonneg : 0 ≤ L := by
    refine ge_of_tendsto hg_lim ?_
    filter_upwards [Ioo_mem_nhdsLT hp₀_lt] with x hx
    exact (neg_pos.mpr (inv_lt_zero.mpr (hw_neg x ⟨lt_trans hp₀_pos hx.1, hx.2⟩))).le
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
    obtain ⟨b, hb_lt_mem, hb_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (hg_lim.eventually (Ioi_mem_nhds (half_lt_self hL_pos)))
    have hb_lt : b < ς := hb_lt_mem
    let p₁ : ℝ := (max b p₀ + ς) / 2
    have hp₁_gt_b : b < p₁ := by dsimp [p₁]; linarith [le_max_left b p₀, hb_lt]
    have hp₁_pos : 0 < p₁ := by dsimp [p₁]; linarith [le_max_right b p₀, hp₀_pos, hp₀_lt]
    have hp₁_lt : p₁ < ς := by dsimp [p₁]; linarith [max_lt hb_lt hp₀_lt]
    let φ_fn : ℝ → ℝ := fun x ↦ w x + (L / 2)⁻¹ * x
    have hφ_hd : ∀ x ∈ Set.Ico p₁ ς, HasDerivAt φ_fn (deriv w x + (L / 2)⁻¹) x := fun x hx ↦ by
      have hwx : DifferentiableAt ℝ w x :=
        (hw_cd.contDiffAt
          (isOpen_Ioo.mem_nhds ⟨lt_of_lt_of_le hp₁_pos hx.1, hx.2⟩)).differentiableAt (by norm_num)
      simpa [φ_fn] using hwx.hasDerivAt.fun_add ((hasDerivAt_id x).const_mul (L / 2)⁻¹)
    have hφ_mono : MonotoneOn φ_fn (Set.Ico p₁ ς) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico p₁ ς)
        (fun x hx ↦ (hφ_hd x hx).continuousAt.continuousWithinAt)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Ico] at hx
        exact (hφ_hd x ⟨hx.1.le, hx.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Ico] at hx; rw [(hφ_hd x ⟨hx.1.le, hx.2⟩).deriv]
        have hgx : L / 2 < g x := hb_sub ⟨lt_trans hp₁_gt_b hx.1, hx.2⟩
        have hinv_le : (g x)⁻¹ ≤ (L / 2)⁻¹ := inv_anti₀ (half_pos hL_pos) hgx.le
        have hgx_inv : (g x)⁻¹ = -deriv w x := by dsimp [g]; rw [inv_neg, inv_inv]
        linarith
    obtain ⟨c, hc_lt_mem, hc_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (hw_val_bot.eventually (eventually_lt_atBot (φ_fn p₁ - (L / 2)⁻¹ * ς - 1)))
    have hc_lt : c < ς := hc_lt_mem
    let q : ℝ := (max c p₁ + ς) / 2
    have hq_gt_c : c < q := by dsimp [q]; linarith [le_max_left c p₁, hc_lt]
    have hq_gt_p₁ : p₁ < q := by dsimp [q]; linarith [le_max_right c p₁, hp₁_lt]
    have hq_lt : q < ς := by dsimp [q]; linarith [max_lt hc_lt hp₁_lt]
    have hmono_q := hφ_mono ⟨le_rfl, hp₁_lt⟩ ⟨hq_gt_p₁.le, hq_lt⟩ hq_gt_p₁.le
    have hw_q_lt : w q < φ_fn p₁ - (L / 2)⁻¹ * ς - 1 := hc_sub ⟨hq_gt_c, hq_lt⟩
    have hlin_le : (L / 2)⁻¹ * q ≤ (L / 2)⁻¹ * ς :=
      mul_le_mul_of_nonneg_left hq_lt.le (inv_nonneg.mpr (half_pos hL_pos).le)
    dsimp [φ_fn] at hmono_q; linarith
  have hg_gt : Tendsto g (𝓝[<] ς) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hL_zero ▸ hg_lim, by
      filter_upwards [Ioo_mem_nhdsLT hς] with x hx
      exact neg_pos.mpr (inv_lt_zero.mpr (hw_neg x hx))⟩
  have hinv_bot : Tendsto (fun x ↦ -(g x)⁻¹) (𝓝[<] ς) atBot :=
    Filter.tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp hg_gt)
  refine hinv_bot.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hς] with x _
  dsimp [g]; rw [inv_neg, inv_inv, neg_neg]

end SubQuadraticBounds

section FiniteSampleResolution

/-- Top sample index `⟨S - 1, _⟩` in `Fin S` for `[NeZero S]`. -/
def finiteSampleLastIndex (S : ℕ) [NeZero S] : Fin S :=
  ⟨S - 1, Nat.sub_lt (NeZero.pos S) zero_lt_one⟩

lemma finiteSampleLastIndex_def (S : ℕ) [NeZero S] :
    finiteSampleLastIndex S = ⟨S - 1, Nat.sub_lt (NeZero.pos S) zero_lt_one⟩ := rfl

lemma le_finiteSampleLastIndex {S : ℕ} [NeZero S] (s : Fin S) :
    s ≤ finiteSampleLastIndex S :=
  Fin.le_def.mpr (Nat.le_sub_one_of_lt s.2)

/-- When `ς : Fin S → ℝ≥0∞` is finite and strictly increasing in `.toReal`, `ςStar` of
`finiteSampleModel` equals `ς (finiteSampleLastIndex S)`. -/
theorem finiteSampleModel_ςStar_eq_last {S : ℕ} [NeZero S] {J F : ℕ}
    (firm : Fin J → Fin F) (cost : Fin J → ℝ) (hcost : ∀ j, 0 ≤ cost j)
    (w : Fin J → Fin S → ℝ → ℝ) (v : Fin J → Fin S → ℝ) (ϑ : Fin S → ℝ)
    (ς : Fin S → ℝ≥0∞) (hς : ∀ s, 0 < ς s) (hfin : ∀ s, ς s ≠ ⊤)
    (hmono : StrictMono (fun s : Fin S ↦ (ς s).toReal)) :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).ςStar = ς (finiteSampleLastIndex S) := by
  rw [finiteSampleModel_ςStar]
  refine le_antisymm (ciSup_le fun s ↦ ?_)
    (le_ciSup (OrderTop.bddAbove _) (finiteSampleLastIndex S))
  rw [← ENNReal.ofReal_toReal (hfin s), ← ENNReal.ofReal_toReal (hfin (finiteSampleLastIndex S))]
  exact ENNReal.ofReal_le_ofReal (hmono.monotone (le_finiteSampleLastIndex s))

private lemma exists_threshold_lt_last {S : ℕ} [NeZero S] {ς : Fin S → ℝ≥0∞}
    (hς : ∀ s, 0 < ς s) (hfin : ∀ s, ς s ≠ ⊤)
    (hmono : StrictMono (fun s : Fin S ↦ (ς s).toReal)) :
    ∃ a : ℝ, 0 ≤ a ∧ a < (ς (finiteSampleLastIndex S)).toReal ∧
      ∀ s : Fin S, s ≠ finiteSampleLastIndex S → (ς s).toReal ≤ a := by
  classical
  let sMax := finiteSampleLastIndex S
  have hsMax_pos : 0 < (ς sMax).toReal := ENNReal.toReal_pos (hς sMax).ne' (hfin sMax)
  by_cases hne : (Finset.univ.erase sMax).Nonempty
  · let a := (Finset.univ.erase sMax).sup' hne (fun s ↦ (ς s).toReal)
    have ha_lt : a < (ς sMax).toReal :=
      (Finset.sup'_lt_iff _).mpr fun s hs ↦
        hmono (lt_of_le_of_ne (le_finiteSampleLastIndex s) (Finset.ne_of_mem_erase hs))
    obtain ⟨s₀, hs₀⟩ := hne
    exact ⟨a, ENNReal.toReal_nonneg.trans (Finset.le_sup' (fun s ↦ (ς s).toReal) hs₀), ha_lt,
      fun s hs ↦ Finset.le_sup' (fun r ↦ (ς r).toReal)
        (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩)⟩
  · exact ⟨0, le_rfl, hsMax_pos, fun s hs ↦
      absurd ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ s⟩⟩ hne⟩

private lemma finiteSample_top_identities {S : ℕ} [NeZero S] {J F : ℕ}
    (firm : Fin J → Fin F) (cost : Fin J → ℝ) (hcost : ∀ j, 0 ≤ cost j)
    (w : Fin J → Fin S → ℝ → ℝ) (v : Fin J → Fin S → ℝ) (ϑ : Fin S → ℝ)
    (ς : Fin S → ℝ≥0∞) (hς : ∀ s, 0 < ς s) (hfin : ∀ s, ς s ≠ ⊤)
    {k : Fin J} {a q : ℝ} (ha0 : 0 ≤ a)
    (ha_sep : ∀ s : Fin S, s ≠ finiteSampleLastIndex S → (ς s).toReal ≤ a)
    (hq : q ∈ Set.Ioo a (ς (finiteSampleLastIndex S)).toReal)
    (hw_cd : ContDiffOn ℝ 1 (w k (finiteSampleLastIndex S))
      (Set.Ioo 0 (ς (finiteSampleLastIndex S)).toReal))
    (hw_neg : deriv (w k (finiteSampleLastIndex S)) q < 0) (p : Fin J → ℝ) :
    let m := finiteSampleModel firm cost hcost w v ϑ ς hς
    let sMax := finiteSampleLastIndex S
    let r := Function.update p k q
    m.lambdaDiag r k < 0 ∧
      m.zetaComp r k = m.logitProfit (firm k) sMax r - (deriv (w k sMax) q)⁻¹ ∧
      HasDerivAt (fun t ↦ m.profit (firm k) (Function.update p k t))
        (m.lambdaDiag r k * (q - cost k - m.zetaComp r k)) q ∧
      m.combinedGrad r k = m.lambdaDiag r k * (q - cost k - m.zetaComp r k) := by
  dsimp only
  set m := finiteSampleModel firm cost hcost w v ϑ ς hς
  set sMax := finiteSampleLastIndex S
  set r := Function.update p k q
  have hq0 : 0 < q := lt_of_le_of_lt ha0 hq.1
  have hsMax_pos : 0 < (ς sMax).toReal := lt_trans hq0 hq.2
  have hq_lt_ς : ENNReal.ofReal q < ς sMax := by
    rw [← ENNReal.ofReal_toReal (hfin sMax)]
    exact (ENNReal.ofReal_lt_ofReal_iff hsMax_pos).mpr hq.2
  have hnot_other : ∀ s : Fin S, s ≠ sMax → ¬ (ENNReal.ofReal q < ς s) := by
    intro s hs hlt
    have hle : ς s ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_toReal (hfin s)]
      exact ENNReal.ofReal_le_ofReal ((ha_sep s hs).trans hq.1.le)
    exact hlt.not_ge hle
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (NeZero.pos S)
  have hprob_pos : 0 < m.logitProb k sMax r :=
    m.logitProb_pos_of_mem_activeSet (by simpa [m, r] using hq_lt_ς)
  have hlam_eq : m.lambdaDiag r k =
      (S : ℝ)⁻¹ * (deriv (w k sMax) q * m.logitProb k sMax r) := by
    rw [finiteSampleModel_lambdaDiag]
    congr 1
    rw [Finset.sum_eq_single sMax]
    · simp only [r, Function.update_self, hq_lt_ς, ↓reduceIte]; rfl
    · intro s _ hs; simp [r, hnot_other s hs]
    · intro h; exact absurd (Finset.mem_univ sMax) h
  have hlam_neg : m.lambdaDiag r k < 0 := by
    rw [hlam_eq]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hS_pos) (mul_neg_of_neg_of_pos hw_neg hprob_pos)
  have hgam_eq : ∀ j : Fin J, m.gammaMat r j k =
      (S : ℝ)⁻¹ * (m.logitProb j sMax r * m.logitProb k sMax r * deriv (w k sMax) q) := by
    intro j
    rw [finiteSampleModel_gammaMat]
    congr 1
    rw [Finset.sum_eq_single sMax]
    · simp only [r, Function.update_self, hq_lt_ς, and_true]
      by_cases hj : ENNReal.ofReal (Function.update p k q j) < ς sMax
      · simp only [hj, ↓reduceIte]; rfl
      · have hp0 : m.logitProb j sMax r = 0 :=
          m.logitProb_eq_zero_of_notMem_activeSet (by simpa [m, r] using hj)
        rw [hp0]; simp [hj]
    · intro s _ hs; simp [r, hnot_other s hs]
    · intro h; exact absurd (Finset.mem_univ sMax) h
  have hcp_k_eq : m.choiceProb k r = (S : ℝ)⁻¹ * m.logitProb k sMax r := by
    rw [finiteSampleModel_choiceProb]
    congr 1
    rw [Finset.sum_eq_single sMax]
    · intro s _ hs
      exact m.logitProb_eq_zero_of_notMem_activeSet (by simpa [m, r] using hnot_other s hs)
    · intro h; exact absurd (Finset.mem_univ sMax) h
  have hzeta_eq : m.zetaComp r k = m.logitProfit (firm k) sMax r - (deriv (w k sMax) q)⁻¹ := by
    rw [m.zetaComp_apply, hlam_eq, hcp_k_eq, m.logitProfit_def]
    have hsum : (∑ j : Fin J, if m.firm j = m.firm k then m.gammaMat r j k * (r j - m.cost j)
        else 0) = ((S : ℝ)⁻¹ * (deriv (w k sMax) q * m.logitProb k sMax r)) *
          ∑ j : Fin J, if firm j = firm k then m.logitProb j sMax r * (r j - cost j) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfj : m.firm j = firm j := rfl
      have hfk : m.firm k = firm k := rfl
      have hcj : m.cost j = cost j := rfl
      rw [hfj, hfk, hcj, hgam_eq j]; split_ifs <;> ring
    rw [hsum]
    have hS_ne : (S : ℝ)⁻¹ ≠ 0 := inv_ne_zero hS_pos.ne'
    have hdw_ne : deriv (w k sMax) q ≠ 0 := hw_neg.ne
    have hp_ne : m.logitProb k sMax r ≠ 0 := hprob_pos.ne'
    have hfj_all : (∑ j : Fin J, if m.firm j = firm k then m.logitProb j sMax r * (r j - m.cost j)
        else 0) = ∑ j : Fin J, if firm j = firm k then m.logitProb j sMax r * (r j - cost j)
        else 0 := rfl
    rw [hfj_all]; field_simp [hS_ne, hdw_ne, hp_ne]
  have hcp_hd : ∀ j : Fin J, HasDerivAt (fun t ↦ m.choiceProb j (Function.update r k t))
      ((if j = k then m.lambdaDiag r k else 0) - m.gammaMat r j k) (r k) := by
    intro j
    have hfun : (fun t ↦ m.choiceProb j (Function.update r k t)) = fun t ↦
        (S : ℝ)⁻¹ * ∑ s : Fin S, m.logitProb j s (Function.update r k t) := by
      ext t; exact finiteSampleModel_choiceProb _ _ _ _ _ _ _ _ j _
    rw [hfun]
    have hs_hd : ∀ s ∈ (Finset.univ : Finset (Fin S)),
        HasDerivAt (fun t ↦ m.logitProb j s (Function.update r k t))
          (if s = sMax then deriv (w k sMax) q * m.logitProb k sMax r *
            ((if j = k then (1 : ℝ) else 0) - m.logitProb j sMax r) else 0) (r k) := by
      intro s _
      by_cases hs : s = sMax
      · subst hs; simp only [↓reduceIte]
        have hw_diff : DifferentiableAt ℝ (w k sMax) q :=
          (hw_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨hq0, hq.2⟩)).differentiableAt one_ne_zero
        have hact : sMax ∈ m.activeSet (r k) := by simpa [m, r] using hq_lt_ς
        have hw_hd : HasDerivAt (m.w k sMax) (deriv (w k sMax) q) (r k) := by
          simpa [m, r] using hw_diff.hasDerivAt
        exact m.hasDerivAt_logitProb_of_mem_activeSet hact hw_hd
      · simp only [hs, ↓reduceIte]
        refine (hasDerivAt_const (r k)
          (m.logitProb j s (Function.update r k q))).congr_of_eventuallyEq ?_
        have hrk : r k = q := by simp [r]
        rw [hrk]
        filter_upwards [isOpen_Ioo.mem_nhds hq] with t ht
        have h1 : m.ς s ≤ ENNReal.ofReal t := by
          change ς s ≤ ENNReal.ofReal t; rw [← ENNReal.ofReal_toReal (hfin s)]
          exact ENNReal.ofReal_le_ofReal ((ha_sep s hs).trans ht.1.le)
        have h2 : m.ς s ≤ ENNReal.ofReal q := by
          change ς s ≤ ENNReal.ofReal q; rw [← ENNReal.ofReal_toReal (hfin s)]
          exact ENNReal.ofReal_le_ofReal ((ha_sep s hs).trans hq.1.le)
        exact m.logitProb_update_eq_of_ς_le h1 h2
    refine ((HasDerivAt.fun_sum hs_hd).const_mul (S : ℝ)⁻¹).congr_deriv ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hlam_eq, hgam_eq j]
    split_ifs <;> ring
  have hprof_hd := m.hasDerivAt_profit_of_hasDerivAt_choiceProb (f := m.firm k) (k := k)
    (p := r) rfl (fun j _ ↦ hcp_hd j)
  have hrk : r k = q := by simp [r]
  have hck : m.cost k = cost k := rfl
  have hlam_ne : m.lambdaDiag r k ≠ 0 := hlam_neg.ne
  have hderiv_val : ((∑ j : Fin J, if m.firm j = m.firm k then
      ((if j = k then m.lambdaDiag r k else 0) - m.gammaMat r j k) * (r j - m.cost j) else 0) +
      m.choiceProb k r) = m.lambdaDiag r k * (q - cost k - m.zetaComp r k) := by
    have hsplit : (∑ j : Fin J, if m.firm j = m.firm k then
        ((if j = k then m.lambdaDiag r k else 0) - m.gammaMat r j k) * (r j - m.cost j) else 0) =
        m.lambdaDiag r k * (q - cost k) -
          ∑ j : Fin J, if m.firm j = m.firm k then m.gammaMat r j k * (r j - m.cost j) else 0 := by
      have h1 : (∑ j : Fin J, if m.firm j = m.firm k then
          ((if j = k then m.lambdaDiag r k else 0) - m.gammaMat r j k) * (r j - m.cost j)
          else 0) = (∑ j : Fin J, if j = k then m.lambdaDiag r k * (r j - m.cost j) else 0) -
          ∑ j : Fin J, if m.firm j = m.firm k then m.gammaMat r j k * (r j - m.cost j) else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjk : j = k
        · subst hjk; simp; ring
        · by_cases hfj : m.firm j = m.firm k <;> simp [hjk, hfj]
      rw [h1, Finset.sum_ite_eq' Finset.univ k]; simp [hrk, hck]
    rw [hsplit, m.zetaComp_apply]; field_simp [hlam_ne]; ring
  have hprof_hd_p : HasDerivAt (fun t ↦ m.profit (firm k) (Function.update p k t))
      (m.lambdaDiag r k * (q - cost k - m.zetaComp r k)) q := by
    have hfn : (fun t ↦ m.profit (m.firm k) (Function.update r k t)) =
        fun t ↦ m.profit (firm k) (Function.update p k t) := by
      ext t; simp [m, r, Function.update_idem]
    have hd' := hprof_hd.congr_deriv hderiv_val
    rwa [hfn, hrk] at hd'
  have hgrad_eq : m.combinedGrad r k = m.lambdaDiag r k * (q - cost k - m.zetaComp r k) := by
    rw [m.combinedGrad_apply, partialDeriv_def, (hprof_hd.congr_deriv hderiv_val).deriv]
  exact ⟨hlam_neg, hzeta_eq, hprof_hd_p, hgrad_eq⟩

private lemma finiteSample_zetaComp_tendsto_top {S : ℕ} [NeZero S] {J F : ℕ}
    (firm : Fin J → Fin F) (cost : Fin J → ℝ) (hcost : ∀ j, 0 ≤ cost j)
    (w : Fin J → Fin S → ℝ → ℝ) (v : Fin J → Fin S → ℝ) (ϑ : Fin S → ℝ)
    (ς : Fin S → ℝ≥0∞) (hς : ∀ s, 0 < ς s) (hfin : ∀ s, ς s ≠ ⊤)
    (hmono : StrictMono (fun s : Fin S ↦ (ς s).toReal)) {k : Fin J}
    (hw_cd : ContDiffOn ℝ 1 (w k (finiteSampleLastIndex S))
      (Set.Ioo 0 (ς (finiteSampleLastIndex S)).toReal))
    (hw_neg : ∀ q ∈ Set.Ioo 0 (ς (finiteSampleLastIndex S)).toReal,
      deriv (w k (finiteSampleLastIndex S)) q < 0)
    (hw_val_bot : Tendsto (w k (finiteSampleLastIndex S))
      (𝓝[<] (ς (finiteSampleLastIndex S)).toReal) atBot)
    (hw_deriv_bot : Tendsto (deriv (w k (finiteSampleLastIndex S)))
      (𝓝[<] (ς (finiteSampleLastIndex S)).toReal) atBot) (p : Fin J → ℝ) :
    let m := finiteSampleModel firm cost hcost w v ϑ ς hς
    let sMax := finiteSampleLastIndex S
    let ςMax := (ς sMax).toReal
    Tendsto (fun q ↦ m.zetaComp (Function.update p k q) k) (𝓝[<] ςMax)
      (nhds (m.logitProfit (firm k) sMax (Function.update p k ςMax))) := by
  dsimp only
  set m := finiteSampleModel firm cost hcost w v ϑ ς hς
  set sMax := finiteSampleLastIndex S
  set ςMax := (ς sMax).toReal
  obtain ⟨a, ha0, ha_lt, ha_sep⟩ := exists_threshold_lt_last hς hfin hmono
  let b : ℝ := (a + ςMax) / 2
  have hb_gt_a : a < b := by dsimp [b]; linarith
  have hb_pos : 0 < b := lt_of_le_of_lt ha0 hb_gt_a
  have hb_lt : b < ςMax := by dsimp [b]; linarith
  have hprob_tend : ∀ j : Fin J,
      Tendsto (fun q ↦ m.logitProb j sMax (Function.update p k q)) (𝓝[<] ςMax)
        (nhds (m.logitProb j sMax (Function.update p k ςMax))) := fun j ↦ by
    have hcont : ContinuousOn (fun q ↦ m.logitProb j sMax (Function.update p k q))
        (Set.Icc b ςMax) := by
      refine m.continuousOn_logitProb_update_Icc hb_pos (hfin sMax) hb_lt ?_ hw_val_bot
      have hset : {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ς sMax} = Set.Ioo 0 ςMax := by
        ext q; rw [Set.mem_ofPred_eq, Set.mem_Ioo, and_congr_right_iff]
        intro _
        change ENNReal.ofReal q < ς sMax ↔ q < ςMax
        rw [← ENNReal.ofReal_toReal (hfin sMax)]
        exact ENNReal.ofReal_lt_ofReal_iff (lt_trans hb_pos hb_lt)
      rwa [hset]
    have hcwa := (hcont ςMax ⟨hb_lt.le, le_rfl⟩).mono Set.Ioo_subset_Icc_self
    rw [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hb_lt] at hcwa
    exact hcwa
  have hprof_tend : Tendsto (fun q ↦ m.logitProfit (firm k) sMax (Function.update p k q))
      (𝓝[<] ςMax) (nhds (m.logitProfit (firm k) sMax (Function.update p k ςMax))) := by
    simp only [m.logitProfit_def]
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    by_cases hfj : m.firm j = firm k
    · simp only [hfj, ↓reduceIte]
      have hlin : Tendsto (fun q : ℝ ↦ Function.update p k q j - m.cost j) (𝓝[<] ςMax)
          (nhds (Function.update p k ςMax j - m.cost j)) := by
        by_cases hjk : j = k
        · subst hjk; simp only [Function.update_self]
          exact continuous_id.continuousWithinAt.sub tendsto_const_nhds
        · simp [Function.update_of_ne hjk]
      exact (hprob_tend j).mul hlin
    · simp [hfj]
  have hinv_tend : Tendsto (fun q ↦ (deriv (w k sMax) q)⁻¹) (𝓝[<] ςMax) (nhds 0) :=
    tendsto_inv_atBot_zero.comp hw_deriv_bot
  have hdiff_tend := hprof_tend.sub hinv_tend
  rw [sub_zero] at hdiff_tend
  refine hdiff_tend.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT ha_lt] with q hq
  exact ((finiteSample_top_identities firm cost hcost w v ϑ ς hς hfin ha0 ha_sep hq hw_cd
    (hw_neg q ⟨lt_of_le_of_lt ha0 hq.1, hq.2⟩) p).2.1).symm

private lemma finiteSample_profit_strict_lt_of_res_neg {S : ℕ} [NeZero S] {J F : ℕ}
    (firm : Fin J → Fin F) (cost : Fin J → ℝ) (hcost : ∀ j, 0 ≤ cost j)
    (w : Fin J → Fin S → ℝ → ℝ) (v : Fin J → Fin S → ℝ) (ϑ : Fin S → ℝ)
    (ς : Fin S → ℝ≥0∞) (hς : ∀ s, 0 < ς s) (hfin : ∀ s, ς s ≠ ⊤)
    (hmono : StrictMono (fun s : Fin S ↦ (ς s).toReal)) {k : Fin J} {a c : ℝ}
    (ha0 : 0 ≤ a) (ha_le_c : a ≤ c)
    (ha_sep : ∀ s : Fin S, s ≠ finiteSampleLastIndex S → (ς s).toReal ≤ a)
    (hw_cd : ContDiffOn ℝ 1 (w k (finiteSampleLastIndex S))
      (Set.Ioo 0 (ς (finiteSampleLastIndex S)).toReal))
    (hw_neg : ∀ q ∈ Set.Ioo 0 (ς (finiteSampleLastIndex S)).toReal,
      deriv (w k (finiteSampleLastIndex S)) q < 0)
    (hw_val_bot : Tendsto (w k (finiteSampleLastIndex S))
      (𝓝[<] (ς (finiteSampleLastIndex S)).toReal) atBot)
    {p : Fin J → ℝ}
    (hres_neg : ∀ x ∈ Set.Ioo c (ς (finiteSampleLastIndex S)).toReal,
      x - cost k - (finiteSampleModel firm cost hcost w v ϑ ς hς).zetaComp
        (Function.update p k x) k < 0) :
    ∀ q ∈ Set.Ioo c (ς (finiteSampleLastIndex S)).toReal,
      0 < (finiteSampleModel firm cost hcost w v ϑ ς hς).combinedGrad
            (Function.update p k q) k ∧
        ∀ t ≥ (ς (finiteSampleLastIndex S)).toReal,
          (finiteSampleModel firm cost hcost w v ϑ ς hς).profit (firm k)
            (Function.update p k q) <
          (finiteSampleModel firm cost hcost w v ϑ ς hς).profit (firm k)
            (Function.update p k t) := by
  let sMax := finiteSampleLastIndex S
  let m := finiteSampleModel firm cost hcost w v ϑ ς hς
  let ςMax := (ς sMax).toReal
  have hςStar : m.ςStar = ς sMax :=
    finiteSampleModel_ςStar_eq_last firm cost hcost w v ϑ ς hς hfin hmono
  intro q hq
  have hq_a : q ∈ Set.Ioo a ςMax := ⟨lt_of_le_of_lt ha_le_c hq.1, hq.2⟩
  have hq0 : 0 < q := lt_of_le_of_lt ha0 hq_a.1
  have hid_q := finiteSample_top_identities firm cost hcost w v ϑ ς hς hfin ha0 ha_sep hq_a hw_cd
    (hw_neg q ⟨hq0, hq.2⟩) p
  have hgrad_pos : 0 < m.combinedGrad (Function.update p k q) k := by
    rw [hid_q.2.2.2]
    exact mul_pos_of_neg_of_neg hid_q.1 (hres_neg q hq)
  refine ⟨hgrad_pos, fun t ht ↦ ?_⟩
  let P_fn : ℝ → ℝ := fun x ↦ m.profit (firm k) (Function.update p k x)
  have hcp_cont : ∀ j : Fin J,
      ContinuousOn (fun x ↦ m.choiceProb j (Function.update p k x)) (Set.Icc q ςMax) := by
    intro j
    have hfun : (fun x ↦ m.choiceProb j (Function.update p k x)) = fun x ↦
        (S : ℝ)⁻¹ * ∑ s : Fin S, m.logitProb j s (Function.update p k x) := by
      ext x; exact finiteSampleModel_choiceProb _ _ _ _ _ _ _ _ j _
    rw [hfun]
    have hsum_cont : ContinuousOn
        (fun x ↦ ∑ s : Fin S, m.logitProb j s (Function.update p k x)) (Set.Icc q ςMax) := by
      have hs_cont : ∀ s : Fin S,
          ContinuousOn (fun x ↦ m.logitProb j s (Function.update p k x)) (Set.Icc q ςMax) := by
        intro s
        by_cases hs : s = sMax
        · subst hs
          refine m.continuousOn_logitProb_update_Icc hq0 (hfin sMax) hq.2 ?_ hw_val_bot
          have hset : {x : ℝ | 0 < x ∧ ENNReal.ofReal x < m.ς sMax} = Set.Ioo 0 ςMax := by
            ext x; rw [Set.mem_ofPred_eq, Set.mem_Ioo, and_congr_right_iff]
            intro _; change ENNReal.ofReal x < ς sMax ↔ x < ςMax
            rw [← ENNReal.ofReal_toReal (hfin sMax)]
            exact ENNReal.ofReal_lt_ofReal_iff (lt_trans hq0 hq.2)
          rwa [hset]
        · refine (continuousOn_const
            (c := m.logitProb j s (Function.update p k ςMax))).congr fun x hx ↦ ?_
          have h1 : m.ς s ≤ ENNReal.ofReal x := by
            change ς s ≤ ENNReal.ofReal x; rw [← ENNReal.ofReal_toReal (hfin s)]
            exact ENNReal.ofReal_le_ofReal ((ha_sep s hs).trans (hq_a.1.le.trans hx.1))
          have h2 : m.ς s ≤ ENNReal.ofReal ςMax := by
            change ς s ≤ ENNReal.ofReal ςMax; rw [← ENNReal.ofReal_toReal (hfin s)]
            exact ENNReal.ofReal_le_ofReal ((ha_sep s hs).trans (hq_a.1.le.trans hq.2.le))
          exact m.logitProb_update_eq_of_ς_le h1 h2
      exact fun x hx ↦ tendsto_finsetSum _ fun s _ ↦ hs_cont s x hx
    exact continuousOn_const.mul hsum_cont
  have hP_cont : ContinuousOn P_fn (Set.Icc q ςMax) := by
    have hfun : P_fn = fun x ↦ ∑ j : Fin J,
        if m.firm j = firm k then m.choiceProb j (Function.update p k x) *
          (Function.update p k x j - m.cost j) else 0 := by
      ext x; simp [P_fn, m.profit_def]
    rw [hfun]
    have hj_cont : ∀ j : Fin J, ContinuousOn (fun x ↦
        if m.firm j = firm k then m.choiceProb j (Function.update p k x) *
          (Function.update p k x j - m.cost j) else 0) (Set.Icc q ςMax) := fun j ↦ by
      by_cases hfj : m.firm j = firm k
      · simp only [hfj, ↓reduceIte]
        have hlin : ContinuousOn (fun x : ℝ ↦ Function.update p k x j - m.cost j)
            (Set.Icc q ςMax) := by
          by_cases hjk : j = k
          · subst hjk; simp only [Function.update_self]
            exact continuousOn_id.sub continuousOn_const
          · simp only [Function.update_of_ne hjk]; exact continuousOn_const
        exact (hcp_cont j).mul hlin
      · simp only [hfj, ↓reduceIte]; exact continuousOn_const
    exact fun x hx ↦ tendsto_finsetSum _ fun j _ ↦ hj_cont j x hx
  have hP_smono : StrictMonoOn P_fn (Set.Icc q ςMax) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc q ςMax) hP_cont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hx_c : x ∈ Set.Ioo c ςMax := ⟨lt_trans hq.1 hx.1, hx.2⟩
    have hx_a : x ∈ Set.Ioo a ςMax := ⟨lt_of_le_of_lt ha_le_c hx_c.1, hx.2⟩
    have hid_x := finiteSample_top_identities firm cost hcost w v ϑ ς hς hfin ha0 ha_sep hx_a
      hw_cd (hw_neg x ⟨lt_trans hq0 hx.1, hx.2⟩) p
    rw [hid_x.2.2.1.deriv]
    exact mul_pos_of_neg_of_neg hid_x.1 (hres_neg x hx_c)
  have hlt_max : P_fn q < P_fn ςMax := hP_smono ⟨le_rfl, hq.2.le⟩ ⟨hq.2.le, le_rfl⟩ hq.2
  have ht_eq : P_fn t = P_fn ςMax := by
    dsimp only [P_fn]
    rw [m.profit_def, m.profit_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · have h1 : m.ςStar ≤ ENNReal.ofReal t := by
        rw [hςStar, ← ENNReal.ofReal_toReal (hfin sMax)]; exact ENNReal.ofReal_le_ofReal ht
      have h2 : m.ςStar ≤ ENNReal.ofReal ςMax := by
        rw [hςStar, ENNReal.ofReal_toReal (hfin sMax)]
      by_cases hjk : j = k
      · subst hjk
        have hc1 : m.choiceProb j (Function.update p j t) = 0 :=
          m.choiceProb_eq_zero_of_ςStar_le (by simpa using h1)
        have hc2 : m.choiceProb j (Function.update p j ςMax) = 0 :=
          m.choiceProb_eq_zero_of_ςStar_le (by simpa using h2)
        rw [hc1, hc2, zero_mul, zero_mul]
      · simp only [Function.update_of_ne hjk]
        rw [m.choiceProb_update_eq_of_ςStar_le h1 h2]
    · rfl
  change P_fn q < P_fn t
  rwa [ht_eq]

/-- Product `k` is resolved in favor of exclusion near reservation price `ςMax`: there exists
`δ > 0` such that on `(ςMax - δ, ςMax)`, firm `f(k)`'s profit derivative with respect to `p_k` is
strictly positive and every exclusion price `t ≥ ςMax` strictly dominates `q`. -/
def MixedLogitModel.ResolvesExclusionNear {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ}
    (m : MixedLogitModel Θ J F) (p : Fin J → ℝ) (k : Fin J) (ςMax : ℝ) : Prop :=
  ∃ δ > 0, ∀ q ∈ Set.Ioo (ςMax - δ) ςMax,
    0 < m.combinedGrad (Function.update p k q) k ∧
      ∀ t ≥ ςMax, m.profit (m.firm k) (Function.update p k q) <
        m.profit (m.firm k) (Function.update p k t)

lemma MixedLogitModel.resolvesExclusionNear_def {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ}
    (m : MixedLogitModel Θ J F) (p : Fin J → ℝ) (k : Fin J) (ςMax : ℝ) :
    m.ResolvesExclusionNear p k ςMax =
      ∃ δ > 0, ∀ q ∈ Set.Ioo (ςMax - δ) ςMax,
        0 < m.combinedGrad (Function.update p k q) k ∧
          ∀ t ≥ ςMax, m.profit (m.firm k) (Function.update p k q) <
            m.profit (m.firm k) (Function.update p k t) := rfl

@[simp]
lemma MixedLogitModel.resolvesExclusionNear_iff {Θ : Type*} [MeasurableSpace Θ] {J F : ℕ}
    {m : MixedLogitModel Θ J F} {p : Fin J → ℝ} {k : Fin J} {ςMax : ℝ} :
    m.ResolvesExclusionNear p k ςMax ↔
      ∃ δ > 0, ∀ q ∈ Set.Ioo (ςMax - δ) ςMax,
        0 < m.combinedGrad (Function.update p k q) k ∧
          ∀ t ≥ ςMax, m.profit (m.firm k) (Function.update p k q) <
            m.profit (m.firm k) (Function.update p k t) := Iff.rfl

/-- Finite-sample resolution of equilibria when `p_k > ς_S`: if `p = cost + zetaExt p` and
`p_k > ς_S`, then firm `f(k)`'s profit strictly increases with `p_k` on `(ς_S - δ, ς_S)` and any
exclusion price `t ≥ ς_S` yields strictly higher profit than `q ∈ (ς_S - δ, ς_S)`. -/
theorem finiteSample_resolution_of_gt {S : ℕ} [NeZero S] {J F : ℕ}
    {firm : Fin J → Fin F} {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j}
    {w : Fin J → Fin S → ℝ → ℝ} {v : Fin J → Fin S → ℝ} {ϑ : Fin S → ℝ}
    {ς : Fin S → ℝ≥0∞} {hς : ∀ s, 0 < ς s} (hfin : ∀ s, ς s ≠ ⊤)
    (hmono : StrictMono (fun s : Fin S ↦ (ς s).toReal)) {k : Fin J}
    (hw_cd : ContDiffOn ℝ 1 (w k (finiteSampleLastIndex S))
      (Set.Ioo 0 (ς (finiteSampleLastIndex S)).toReal))
    (hw_neg : ∀ q ∈ Set.Ioo 0 (ς (finiteSampleLastIndex S)).toReal,
      deriv (w k (finiteSampleLastIndex S)) q < 0)
    (hw_val_bot : Tendsto (w k (finiteSampleLastIndex S))
      (𝓝[<] (ς (finiteSampleLastIndex S)).toReal) atBot)
    (hw_deriv_bot : Tendsto (deriv (w k (finiteSampleLastIndex S)))
      (𝓝[<] (ς (finiteSampleLastIndex S)).toReal) atBot)
    {p : Fin J → ℝ} (hfp : p = cost + (finiteSampleModel firm cost hcost w v ϑ ς hς).zetaExt p)
    (hgt : (ς (finiteSampleLastIndex S)).toReal < p k) :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).ResolvesExclusionNear p k
      (ς (finiteSampleLastIndex S)).toReal := by
  rw [MixedLogitModel.resolvesExclusionNear_iff]
  set m := finiteSampleModel firm cost hcost w v ϑ ς hς
  set sMax := finiteSampleLastIndex S
  set ςMax := (ς sMax).toReal
  have hςStar : m.ςStar = ς sMax :=
    finiteSampleModel_ςStar_eq_last firm cost hcost w v ϑ ς hς hfin hmono
  have hς_toReal : m.ςStar.toReal = ςMax := congrArg ENNReal.toReal hςStar
  have hpk_le : m.ςStar ≤ ENNReal.ofReal (p k) := by
    rw [hςStar, ← ENNReal.ofReal_toReal (hfin sMax)]; exact ENNReal.ofReal_le_ofReal hgt.le
  have htend_zeta : Tendsto (fun q ↦ m.zetaComp (Function.update p k q) k) (𝓝[<] ςMax)
      (nhds (m.logitProfit (firm k) sMax (Function.update p k ςMax))) :=
    finiteSample_zetaComp_tendsto_top firm cost hcost w v ϑ ς hς hfin hmono
      hw_cd hw_neg hw_val_bot hw_deriv_bot p
  have hzeta_pk : m.zetaExt p k = m.logitProfit (firm k) sMax (Function.update p k ςMax) := by
    rw [m.zetaExt_apply_of_le hpk_le, hς_toReal]; exact htend_zeta.limUnder_eq
  have hfp_k : p k = cost k + m.zetaExt p k := congr_fun hfp k
  have hlim_neg : ςMax - cost k - m.zetaExt p k < 0 := by linarith
  have hres_tend : Tendsto (fun q ↦ q - cost k - m.zetaComp (Function.update p k q) k)
      (𝓝[<] ςMax) (nhds (ςMax - cost k - m.zetaExt p k)) := by
    rw [hzeta_pk]
    exact Tendsto.sub (continuous_id.continuousWithinAt.sub tendsto_const_nhds) htend_zeta
  obtain ⟨a, ha0, ha_lt, ha_sep⟩ := exists_threshold_lt_last hς hfin hmono
  obtain ⟨b, hb_lt_mem, hb_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hres_tend.eventually (Iio_mem_nhds hlim_neg))
  have hb_lt : b < ςMax := hb_lt_mem
  let c : ℝ := max a b
  have hc_lt : c < ςMax := max_lt ha_lt hb_lt
  refine ⟨ςMax - c, sub_pos.mpr hc_lt, ?_⟩
  have hAll := finiteSample_profit_strict_lt_of_res_neg firm cost hcost w v ϑ ς hς hfin hmono
    ha0 (le_max_left a b) ha_sep hw_cd hw_neg hw_val_bot (p := p)
    (fun x hx ↦ hb_sub ⟨lt_of_le_of_lt (le_max_right a b) hx.1, hx.2⟩)
  intro q hq
  exact hAll q ⟨by linarith [hq.1], hq.2⟩

/-- Full finite-sample resolution proposition (`p_k ≥ ς_S`): under `C^2` utility at the top
consumer `sMax`, `HasVanishingLambdaAssump` (`LVA`), and the repaired subquadratic bound
`w'' / (w')^2 ≤ κ < 1` near `ς_S`, any fixed point `p = cost + zetaExt p` with `p_k ≥ ς_S` has
strictly positive profit derivative `(D_k \hat{\pi}_{f(k)}) > 0` on `(ς_S - δ, ς_S)`, making
product exclusion strictly profit-optimal near `ς_S`. -/
theorem finiteSample_resolution_of_ge {S : ℕ} [NeZero S] {J F : ℕ}
    {firm : Fin J → Fin F} {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j}
    {w : Fin J → Fin S → ℝ → ℝ} {v : Fin J → Fin S → ℝ} {ϑ : Fin S → ℝ}
    {ς : Fin S → ℝ≥0∞} {hς : ∀ s, 0 < ς s} (hfin : ∀ s, ς s ≠ ⊤)
    (hmono : StrictMono (fun s : Fin S ↦ (ς s).toReal)) {k : Fin J}
    (hw_cd2 : ContDiffOn ℝ 2 (w k (finiteSampleLastIndex S))
      (Set.Ioo 0 (ς (finiteSampleLastIndex S)).toReal))
    (hw_neg : ∀ q ∈ Set.Ioo 0 (ς (finiteSampleLastIndex S)).toReal,
      deriv (w k (finiteSampleLastIndex S)) q < 0)
    (hw_val_bot : Tendsto (w k (finiteSampleLastIndex S))
      (𝓝[<] (ς (finiteSampleLastIndex S)).toReal) atBot)
    (hlva : (finiteSampleModel firm cost hcost w v ϑ ς hς).HasVanishingLambdaAssump)
    {κ : ℝ} (hκ : κ < 1)
    (hratio : ∀ᶠ q in 𝓝[<] (ς (finiteSampleLastIndex S)).toReal,
      deriv (deriv (w k (finiteSampleLastIndex S))) q /
        (deriv (w k (finiteSampleLastIndex S)) q) ^ 2 ≤ κ)
    {p : Fin J → ℝ} (hfp : p = cost + (finiteSampleModel firm cost hcost w v ϑ ς hς).zetaExt p)
    (hge : (ς (finiteSampleLastIndex S)).toReal ≤ p k) :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).ResolvesExclusionNear p k
      (ς (finiteSampleLastIndex S)).toReal := by
  set m := finiteSampleModel firm cost hcost w v ϑ ς hς
  set sMax := finiteSampleLastIndex S
  set ςMax := (ς sMax).toReal
  have hςMax_pos : 0 < ςMax := ENNReal.toReal_pos (hς sMax).ne' (hfin sMax)
  have hw_cd1 : ContDiffOn ℝ 1 (w k sMax) (Set.Ioo 0 ςMax) := hw_cd2.of_le (by norm_num)
  have hw_deriv_bot : Tendsto (deriv (w k sMax)) (𝓝[<] ςMax) atBot :=
    deriv_tendsto_atBot_of_ratio_eventually_le hςMax_pos hw_cd2 hw_neg hw_val_bot hratio
  rcases lt_or_eq_of_le hge with hgt | heq
  · exact finiteSample_resolution_of_gt hfin hmono hw_cd1 hw_neg hw_val_bot hw_deriv_bot hfp hgt
  · rw [MixedLogitModel.resolvesExclusionNear_iff]
    have hςStar : m.ςStar = ς sMax :=
      finiteSampleModel_ςStar_eq_last firm cost hcost w v ϑ ς hς hfin hmono
    have hς_toReal : m.ςStar.toReal = ςMax := congrArg ENNReal.toReal hςStar
    have hpk_le : m.ςStar ≤ ENNReal.ofReal (p k) := by
      rw [hςStar, ← heq, ENNReal.ofReal_toReal (hfin sMax)]
    have htend_zeta : Tendsto (fun q ↦ m.zetaComp (Function.update p k q) k) (𝓝[<] ςMax)
        (nhds (m.logitProfit (firm k) sMax (Function.update p k ςMax))) :=
      finiteSample_zetaComp_tendsto_top firm cost hcost w v ϑ ς hς hfin hmono
        hw_cd1 hw_neg hw_val_bot hw_deriv_bot p
    have hzeta_pk : m.zetaExt p k = m.logitProfit (firm k) sMax (Function.update p k ςMax) := by
      rw [m.zetaExt_apply_of_le hpk_le, hς_toReal]; exact htend_zeta.limUnder_eq
    have hfp_k : p k = cost k + m.zetaExt p k := congr_fun hfp k
    have hres_zero : ςMax - cost k - m.zetaExt p k = 0 := by linarith
    have hsMax_meas_ne : m.μ {sMax} ≠ 0 := by
      intro h0
      have h1 : ∫ s : Fin S, Set.indicator {sMax} (fun _ ↦ (1 : ℝ)) s ∂m.μ = 0 := by
        rw [integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul,
          mul_one, Measure.real_def, h0, ENNReal.toReal_zero]
      rw [finiteSampleModel_μ, integral_finiteSampleMeasure, Finset.sum_eq_single sMax
        (fun s _ hs ↦ by simp [hs]) (fun h ↦ absurd (Finset.mem_univ _) h)] at h1
      simp [NeZero.ne S] at h1
    have hpsi_sMax : Tendsto (fun q ↦ q * m.psiDom k sMax q) (𝓝[<] ςMax) (nhds 0) := by
      have hae := (hlva k).1
      have hall : ∀ s : Fin S,
          (m.ς s = ⊤ → Tendsto (fun q ↦ q * m.psiDom k s q) atTop (nhds 0)) ∧
          (m.ς s ≠ ⊤ → Tendsto (fun q ↦ q * m.psiDom k s q) (𝓝[<] (m.ς s).toReal) (nhds 0)) := by
        intro s
        by_contra hnot
        have hsub : ({s} : Set (Fin S)) ⊆ {r | ¬((m.ς r = ⊤ →
            Tendsto (fun q ↦ q * m.psiDom k r q) atTop (nhds 0)) ∧
            (m.ς r ≠ ⊤ →
              Tendsto (fun q ↦ q * m.psiDom k r q) (𝓝[<] (m.ς r).toReal) (nhds 0)))} :=
          fun r hr ↦ (Set.mem_singleton_iff.mp hr) ▸ hnot
        have h0 : m.μ {s} = 0 := measure_mono_null hsub (ae_iff.mp hae)
        have hsame : m.μ {s} = m.μ {sMax} := by
          simp [m, finiteSampleMeasure_def, ProbabilityTheory.uniformOn, ProbabilityTheory.cond]
        exact hsMax_meas_ne (hsame ▸ h0)
      exact (hall sMax).2 (hfin sMax)
    have hpsi_zero : Tendsto (m.psiDom k sMax) (𝓝[<] ςMax) (nhds 0) := by
      have hprod := Tendsto.mul (continuousAt_inv₀ hςMax_pos.ne').continuousWithinAt hpsi_sMax
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hςMax_pos] with q hq
      rw [inv_mul_cancel_left₀ hq.1.ne']
    obtain ⟨a, ha0, ha_lt, ha_sep⟩ := exists_threshold_lt_last hς hfin hmono
    let d_lp : ℝ → ℝ := fun q ↦
      deriv (w k sMax) q * m.logitProb k sMax (Function.update p k q) *
        ((q - cost k) - m.logitProfit (firm k) sMax (Function.update p k q)) +
        m.logitProb k sMax (Function.update p k q)
    have hPk_zero : Tendsto (fun q ↦ m.logitProb k sMax (Function.update p k q))
        (𝓝[<] ςMax) (nhds 0) := by
      have hmς : (m.ς sMax).toReal = ςMax := rfl
      have hcont := m.continuousOn_logitProb_update_Icc (j := k) (k := k) (θ := sMax) (p := p)
        (half_pos hςMax_pos) (hfin sMax) (by rw [hmς]; exact half_lt_self hςMax_pos)
        (by
          have hset : {q : ℝ | 0 < q ∧ ENNReal.ofReal q < m.ς sMax} = Set.Ioo 0 ςMax := by
            ext q; rw [Set.mem_ofPred_eq, Set.mem_Ioo, and_congr_right_iff]
            intro _; change ENNReal.ofReal q < ς sMax ↔ q < ςMax
            rw [← ENNReal.ofReal_toReal (hfin sMax)]
            exact ENNReal.ofReal_lt_ofReal_iff hςMax_pos
          rwa [hset]) hw_val_bot
      have hcwa := (hcont ςMax ⟨(half_lt_self hςMax_pos).le, hmς.symm.le⟩).mono
        Set.Ioo_subset_Icc_self
      rw [ContinuousWithinAt, hmς, nhdsWithin_Ioo_eq_nhdsLT (half_lt_self hςMax_pos)] at hcwa
      have h0 : m.logitProb k sMax (Function.update p k ςMax) = 0 :=
        m.logitProb_eq_zero_of_notMem_activeSet (not_lt.mpr (by
          change ς sMax ≤ ENNReal.ofReal (Function.update p k ςMax k)
          rw [Function.update_self, ENNReal.ofReal_toReal (hfin sMax)]))
      rwa [h0] at hcwa
    have hdwPk_zero : Tendsto (fun q ↦ deriv (w k sMax) q *
        m.logitProb k sMax (Function.update p k q)) (𝓝[<] ςMax) (nhds 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpsi_zero
        (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      filter_upwards [Ioo_mem_nhdsLT hςMax_pos] with q hq
      have hq_lt_ς : ENNReal.ofReal q < m.ς sMax := by
        change ENNReal.ofReal q < ς sMax; rw [← ENNReal.ofReal_toReal (hfin sMax)]
        exact (ENNReal.ofReal_lt_ofReal_iff hςMax_pos).mpr hq.2
      dsimp only [Function.comp_apply]
      rw [m.psiDom_of_lt hq_lt_ς, abs_mul,
        abs_of_nonneg (m.logitProb_nonneg k sMax (Function.update p k q))]
      have hw_eq : deriv (m.w k sMax) q = deriv (w k sMax) q := rfl
      rw [hw_eq]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [m.logitProb_def, Function.update_self]
      refine div_le_div_of_nonneg_left
        (m.expUtil_nonneg k sMax q)
        (add_pos_of_pos_of_nonneg (Real.exp_pos _) (m.expUtil_nonneg k sMax q)) ?_
      rw [m.denom_def]
      have hle := Finset.single_le_sum
        (fun i _ ↦ m.expUtil_nonneg i sMax (Function.update p k q i)) (Finset.mem_univ k)
      simpa using add_le_add_right hle (Real.exp (m.ϑ sMax))
    have hdlp_zero : Tendsto d_lp (𝓝[<] ςMax) (nhds 0) := by
      have hprof_lim : Tendsto (fun q ↦ (q - cost k) -
          m.logitProfit (firm k) sMax (Function.update p k q)) (𝓝[<] ςMax)
          (nhds ((ςMax - cost k) -
            m.logitProfit (firm k) sMax (Function.update p k ςMax))) := by
        have hp_lim : Tendsto (fun q ↦ m.logitProfit (firm k) sMax (Function.update p k q))
            (𝓝[<] ςMax)
            (nhds (m.logitProfit (firm k) sMax (Function.update p k ςMax))) := by
          have h1 : Tendsto (fun q ↦ m.zetaComp (Function.update p k q) k +
              (deriv (w k sMax) q)⁻¹) (𝓝[<] ςMax)
              (nhds (m.logitProfit (firm k) sMax (Function.update p k ςMax) + 0)) :=
            htend_zeta.add (tendsto_inv_atBot_zero.comp hw_deriv_bot)
          rw [add_zero] at h1
          refine h1.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT ha_lt] with q hq
          have hid : m.zetaComp (Function.update p k q) k =
              m.logitProfit (firm k) sMax (Function.update p k q) - (deriv (w k sMax) q)⁻¹ :=
            (finiteSample_top_identities firm cost hcost w v ϑ ς hς hfin ha0 ha_sep hq
              hw_cd1 (hw_neg q ⟨lt_of_le_of_lt ha0 hq.1, hq.2⟩) p).2.1
          linarith
        exact Tendsto.sub (continuous_id.continuousWithinAt.sub tendsto_const_nhds) hp_lim
      simpa [d_lp] using (hdwPk_zero.mul hprof_lim).add hPk_zero
    have h1_sub : Tendsto (fun q ↦ 1 - d_lp q) (𝓝[<] ςMax) (nhds 1) := by
      simpa using tendsto_const_nhds.sub hdlp_zero
    have hmid_lt : (1 + κ) / 2 < 1 := by linarith
    obtain ⟨b₁, hb₁_lt_mem, hb₁_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
      (h1_sub.eventually (Ioi_mem_nhds hmid_lt))
    obtain ⟨b₂, hb₂_lt_mem, hb₂_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hratio
    have hb₁_lt : b₁ < ςMax := hb₁_lt_mem
    have hb₂_lt : b₂ < ςMax := hb₂_lt_mem
    let c : ℝ := max a (max b₁ b₂)
    have hc_lt : c < ςMax := max_lt ha_lt (max_lt hb₁_lt hb₂_lt)
    let H_res : ℝ → ℝ := fun q ↦
      if q < ςMax then q - cost k - m.zetaComp (Function.update p k q) k else 0
    have hH_cont : ContinuousOn H_res (Set.Icc ((c + ςMax) / 2) ςMax) := by
      intro q hq
      have hc_mid_gt : c < (c + ςMax) / 2 := by linarith
      rcases lt_or_eq_of_le hq.2 with hq_lt | rfl
      · have hq_a : q ∈ Set.Ioo a ςMax :=
          ⟨lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hc_mid_gt hq.1), hq_lt⟩
        have hq0 : 0 < q := lt_of_le_of_lt ha0 hq_a.1
        have hlp_cont : ContinuousAt
            (fun x ↦ m.logitProfit (firm k) sMax (Function.update p k x)) q := by
          have hfun : (fun x ↦ m.logitProfit (firm k) sMax (Function.update p k x)) = fun x ↦
              ∑ j : Fin J, if m.firm j = firm k then
                m.logitProb j sMax (Function.update p k x) *
                  (Function.update p k x j - m.cost j) else 0 := by
            ext x; simp [m.logitProfit_def]
          rw [hfun, ContinuousAt]
          refine tendsto_finsetSum _ fun j _ ↦ ?_
          by_cases hfj : m.firm j = firm k
          · simp only [hfj, ↓reduceIte]
            have hact : sMax ∈ m.activeSet (Function.update p k q k) := by
              simp only [Function.update_self, m.mem_activeSet_iff]
              change ENNReal.ofReal q < ς sMax
              rw [← ENNReal.ofReal_toReal (hfin sMax)]
              exact (ENNReal.ofReal_lt_ofReal_iff hςMax_pos).mpr hq_lt
            have hw_hd : HasDerivAt (m.w k sMax) (deriv (w k sMax) q)
                (Function.update p k q k) := by
              simp only [Function.update_self]
              exact ((hw_cd1.contDiffAt
                (isOpen_Ioo.mem_nhds ⟨hq0, hq_lt⟩)).differentiableAt one_ne_zero).hasDerivAt
            have hd_prob := m.hasDerivAt_logitProb_of_mem_activeSet (j := j)
              (p := Function.update p k q) hact hw_hd
            have hfn_p : (fun r ↦ m.logitProb j sMax
                (Function.update (Function.update p k q) k r)) =
                fun r ↦ m.logitProb j sMax (Function.update p k r) := by
              ext r; simp [Function.update_idem]
            rw [hfn_p, Function.update_self] at hd_prob
            have hlin : ContinuousAt (fun x : ℝ ↦ Function.update p k x j - m.cost j) q := by
              by_cases hjk : j = k
              · subst hjk; simp only [Function.update_self]
                exact continuousAt_id.sub continuousAt_const
              · simp only [Function.update_of_ne hjk]; exact continuousAt_const
            exact hd_prob.continuousAt.mul hlin
          · simp only [hfj, ↓reduceIte]; exact tendsto_const_nhds
        have hinv_cont : ContinuousAt (fun x ↦ -(deriv (w k sMax) x)⁻¹) q :=
          (hasDerivAt_neg_inv_deriv hw_cd2 ⟨hq0, hq_lt⟩ (hw_neg q ⟨hq0, hq_lt⟩)).continuousAt
        have hcomb : ContinuousAt (fun x ↦ x - cost k -
            m.logitProfit (firm k) sMax (Function.update p k x) -
            (-(deriv (w k sMax) x)⁻¹)) q :=
          ((continuousAt_id.sub continuousAt_const).sub hlp_cont).sub hinv_cont
        refine (hcomb.congr ?_).continuousWithinAt
        filter_upwards [isOpen_Ioo.mem_nhds hq_a] with x hx
        have hid_x : m.zetaComp (Function.update p k x) k =
            m.logitProfit (firm k) sMax (Function.update p k x) - (deriv (w k sMax) x)⁻¹ :=
          (finiteSample_top_identities firm cost hcost w v ϑ ς hς hfin ha0 ha_sep hx
            hw_cd1 (hw_neg x ⟨lt_of_le_of_lt ha0 hx.1, hx.2⟩) p).2.1
        simp only [H_res, hx.2, ↓reduceIte]; rw [hid_x]; ring
      · rw [ContinuousWithinAt]
        have hH_top : H_res ςMax = 0 := by simp [H_res]
        rw [hH_top]
        have hleft : Tendsto H_res (𝓝[<] ςMax) (nhds 0) := by
          have ht : Tendsto (fun x ↦ x - cost k - m.zetaComp (Function.update p k x) k)
              (𝓝[<] ςMax) (nhds (ςMax - cost k - m.zetaExt p k)) := by
            rw [hzeta_pk]
            exact Tendsto.sub (continuous_id.continuousWithinAt.sub tendsto_const_nhds) htend_zeta
          rw [hres_zero] at ht
          refine ht.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          have hx' : x < ςMax := hx
          simp [H_res, hx']
        have hright : Tendsto H_res (𝓝[≥] ςMax) (nhds 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with x hx
          have hx' : ¬(x < ςMax) := not_lt.mpr hx
          simp [H_res, hx']
        have hboth : Tendsto H_res (𝓝 ςMax) (nhds 0) := by
          rw [← nhdsLT_sup_nhdsGE ςMax, tendsto_sup]; exact ⟨hleft, hright⟩
        exact hboth.mono_left nhdsWithin_le_nhds
    have hH_smono : StrictMonoOn H_res (Set.Icc ((c + ςMax) / 2) ςMax) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hH_cont fun q hq ↦ ?_
      rw [interior_Icc] at hq
      have hc_mid : c < (c + ςMax) / 2 := by linarith
      have hq_c : q ∈ Set.Ioo c ςMax := ⟨lt_trans hc_mid hq.1, hq.2⟩
      have hq_a : q ∈ Set.Ioo a ςMax :=
        ⟨lt_of_le_of_lt (le_max_left _ _) hq_c.1, hq.2⟩
      have hq_b₁ : q ∈ Set.Ioo b₁ ςMax :=
        ⟨lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hq_c.1, hq.2⟩
      have hq_b₂ : q ∈ Set.Ioo b₂ ςMax :=
        ⟨lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hq_c.1, hq.2⟩
      have hq0 : 0 < q := lt_of_le_of_lt ha0 hq_a.1
      have hlp_hd : HasDerivAt (fun x ↦ m.logitProfit (firm k) sMax (Function.update p k x))
          (d_lp q) q := by
        have hfun : (fun x ↦ m.logitProfit (firm k) sMax (Function.update p k x)) = fun x ↦
            ∑ j : Fin J, if m.firm j = firm k then
              m.logitProb j sMax (Function.update p k x) *
                (Function.update p k x j - m.cost j) else 0 := by
          ext x; simp [m.logitProfit_def]
        rw [hfun]
        have hact : sMax ∈ m.activeSet (Function.update p k q k) := by
          simp only [Function.update_self, m.mem_activeSet_iff]
          change ENNReal.ofReal q < ς sMax; rw [← ENNReal.ofReal_toReal (hfin sMax)]
          exact (ENNReal.ofReal_lt_ofReal_iff hςMax_pos).mpr hq.2
        have hw_hd : HasDerivAt (m.w k sMax) (deriv (w k sMax) q) (Function.update p k q k) := by
          simp only [Function.update_self]
          exact ((hw_cd1.contDiffAt
            (isOpen_Ioo.mem_nhds ⟨hq0, hq.2⟩)).differentiableAt one_ne_zero).hasDerivAt
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin J)),
            HasDerivAt (fun x ↦ if m.firm j = firm k then
              m.logitProb j sMax (Function.update p k x) *
                (Function.update p k x j - m.cost j) else 0)
              ((if m.firm j = firm k then
                (deriv (w k sMax) q * m.logitProb k sMax (Function.update p k q) *
                  ((if j = k then (1 : ℝ) else 0) -
                    m.logitProb j sMax (Function.update p k q))) *
                  (Function.update p k q j - m.cost j) else 0) +
                if j = k then m.logitProb k sMax (Function.update p k q) else 0) q := by
          intro j _
          have hd_j := m.hasDerivAt_logitProb_of_mem_activeSet (j := j)
            (p := Function.update p k q) hact hw_hd
          have hfn_j : (fun r ↦ m.logitProb j sMax
              (Function.update (Function.update p k q) k r)) =
              fun r ↦ m.logitProb j sMax (Function.update p k r) := by
            ext r; simp [Function.update_idem]
          rw [hfn_j, Function.update_self] at hd_j
          by_cases hfj : m.firm j = firm k
          · simp only [hfj, ↓reduceIte]
            by_cases hjk : j = k
            · subst hjk
              have hlin : HasDerivAt (fun x : ℝ ↦ Function.update p j x j - m.cost j) 1 q := by
                simpa using (hasDerivAt_id' q).sub_const (m.cost j)
              simpa [Function.update_self, mul_one] using hd_j.fun_mul hlin
            · have hconst : (fun x : ℝ ↦ Function.update p k x j - m.cost j) =
                  fun _ ↦ p j - m.cost j := by ext x; simp [Function.update_of_ne hjk]
              simpa [hjk, hconst, Function.update_of_ne hjk] using hd_j.mul_const (p j - m.cost j)
          · have hjk : j ≠ k := fun h ↦ hfj (h ▸ rfl)
            simpa [hfj, hjk] using hasDerivAt_const q (0 : ℝ)
        refine (HasDerivAt.fun_sum hterm).congr_deriv ?_
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k]
        simp only [Finset.mem_univ, ↓reduceIte, d_lp, m.logitProfit_def]
        have hck : m.cost k = cost k := rfl
        have hsplit : (∑ x : Fin J, if m.firm x = firm k then
            deriv (w k sMax) q * m.logitProb k sMax (Function.update p k q) *
              ((if x = k then (1 : ℝ) else 0) - m.logitProb x sMax (Function.update p k q)) *
              (Function.update p k q x - m.cost x) else 0) =
            (∑ x : Fin J, if x = k then
              deriv (w k sMax) q * m.logitProb k sMax (Function.update p k q) *
                (q - cost k) else 0) -
            deriv (w k sMax) q * m.logitProb k sMax (Function.update p k q) *
              ∑ x : Fin J, if m.firm x = firm k then
                m.logitProb x sMax (Function.update p k q) *
                  (Function.update p k q x - m.cost x) else 0 := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hxk : x = k
          · subst hxk; have hfk : m.firm x = firm x := rfl
            simp [hfk, hck]; ring
          · by_cases hfx : m.firm x = firm k <;> simp [hxk, hfx]; ring
        rw [hsplit, Finset.sum_ite_eq' Finset.univ k]
        simp only [Finset.mem_univ, ↓reduceIte]; ring
      have hinv_hd := hasDerivAt_neg_inv_deriv hw_cd2 ⟨hq0, hq.2⟩ (hw_neg q ⟨hq0, hq.2⟩)
      have hH_hd : HasDerivAt H_res
          ((1 - d_lp q) - deriv (deriv (w k sMax)) q / (deriv (w k sMax) q) ^ 2) q := by
        have hsub := (((hasDerivAt_id' q).sub_const (cost k)).fun_sub hlp_hd).fun_sub hinv_hd
        refine hsub.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hq_a] with x hx
        have hid_x : m.zetaComp (Function.update p k x) k =
            m.logitProfit (firm k) sMax (Function.update p k x) - (deriv (w k sMax) x)⁻¹ :=
          (finiteSample_top_identities firm cost hcost w v ϑ ς hς hfin ha0 ha_sep hx
            hw_cd1 (hw_neg x ⟨lt_of_le_of_lt ha0 hx.1, hx.2⟩) p).2.1
        dsimp only [H_res]
        simp only [hx.2, ↓reduceIte]; rw [hid_x]; ring
      rw [hH_hd.deriv]
      have h1_gt : (1 + κ) / 2 < 1 - d_lp q := hb₁_sub hq_b₁
      have h2_le : deriv (deriv (w k sMax)) q / (deriv (w k sMax) q) ^ 2 ≤ κ := hb₂_sub hq_b₂
      linarith
    let c' : ℝ := (c + ςMax) / 2
    have hc'_lt : c' < ςMax := by dsimp [c']; linarith
    have ha_le_c' : a ≤ c' := (le_max_left a (max b₁ b₂)).trans (by dsimp [c, c']; linarith)
    refine ⟨ςMax - c', sub_pos.mpr hc'_lt, ?_⟩
    have hAll := finiteSample_profit_strict_lt_of_res_neg firm cost hcost w v ϑ ς hς hfin hmono
      ha0 ha_le_c' ha_sep hw_cd1 hw_neg hw_val_bot (p := p) (fun x hx ↦ by
        have hlt0 : H_res x < H_res ςMax :=
          hH_smono ⟨hx.1.le, hx.2.le⟩ ⟨hc'_lt.le, le_rfl⟩ hx.2
        have hx2 : x < ςMax := hx.2
        dsimp only [H_res] at hlt0
        simp only [hx2, lt_irrefl, ↓reduceIte] at hlt0
        exact hlt0)
    intro q hq
    exact hAll q ⟨by linarith [hq.1], hq.2⟩

/-- Corollary of `finiteSample_resolution_of_ge` when `w''(q) / (w'(q))^2` converges to any real
limit `L` as `q ↑ ς_S` (automatically implying `w' → -∞` and `L ≤ 0 < 1` via
`deriv_tendsto_atBot_of_ratio_eventually_le` and `mustBeSubQuadratic_of_tendsto`). -/
theorem finiteSample_resolution_of_ge_of_tendsto_ratio {S : ℕ} [NeZero S] {J F : ℕ}
    {firm : Fin J → Fin F} {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j}
    {w : Fin J → Fin S → ℝ → ℝ} {v : Fin J → Fin S → ℝ} {ϑ : Fin S → ℝ}
    {ς : Fin S → ℝ≥0∞} {hς : ∀ s, 0 < ς s} (hfin : ∀ s, ς s ≠ ⊤)
    (hmono : StrictMono (fun s : Fin S ↦ (ς s).toReal)) {k : Fin J}
    (hw_cd2 : ContDiffOn ℝ 2 (w k (finiteSampleLastIndex S))
      (Set.Ioo 0 (ς (finiteSampleLastIndex S)).toReal))
    (hw_neg : ∀ q ∈ Set.Ioo 0 (ς (finiteSampleLastIndex S)).toReal,
      deriv (w k (finiteSampleLastIndex S)) q < 0)
    (hw_val_bot : Tendsto (w k (finiteSampleLastIndex S))
      (𝓝[<] (ς (finiteSampleLastIndex S)).toReal) atBot)
    (hlva : (finiteSampleModel firm cost hcost w v ϑ ς hς).HasVanishingLambdaAssump)
    {L : ℝ}
    (htend : Tendsto (fun q ↦ deriv (deriv (w k (finiteSampleLastIndex S))) q /
      (deriv (w k (finiteSampleLastIndex S)) q) ^ 2)
      (𝓝[<] (ς (finiteSampleLastIndex S)).toReal) (nhds L))
    {p : Fin J → ℝ} (hfp : p = cost + (finiteSampleModel firm cost hcost w v ϑ ς hς).zetaExt p)
    (hge : (ς (finiteSampleLastIndex S)).toReal ≤ p k) :
    (finiteSampleModel firm cost hcost w v ϑ ς hς).ResolvesExclusionNear p k
      (ς (finiteSampleLastIndex S)).toReal := by
  have hςMax_pos : 0 < (ς (finiteSampleLastIndex S)).toReal :=
    ENNReal.toReal_pos (hς _).ne' (hfin _)
  have hev_upper : ∀ᶠ q in 𝓝[<] (ς (finiteSampleLastIndex S)).toReal,
      deriv (deriv (w k (finiteSampleLastIndex S))) q /
        (deriv (w k (finiteSampleLastIndex S)) q) ^ 2 ≤ L + 1 :=
    (htend.eventually (Iio_mem_nhds (lt_add_one L))).mono fun _ hq ↦ le_of_lt hq
  have hw_bot := deriv_tendsto_atBot_of_ratio_eventually_le hςMax_pos hw_cd2 hw_neg hw_val_bot
    hev_upper
  have hL := (mustBeSubQuadratic_of_tendsto hςMax_pos hw_cd2 hw_neg hw_bot htend).1
  have hev_half : ∀ᶠ q in 𝓝[<] (ς (finiteSampleLastIndex S)).toReal,
      deriv (deriv (w k (finiteSampleLastIndex S))) q /
        (deriv (w k (finiteSampleLastIndex S)) q) ^ 2 ≤ (1 / 2 : ℝ) :=
    (htend.eventually (Iio_mem_nhds (by linarith : L < 1 / 2))).mono fun _ hq ↦ le_of_lt hq
  exact finiteSample_resolution_of_ge hfin hmono hw_cd2 hw_neg hw_val_bot hlva
    (by norm_num : (1 / 2 : ℝ) < 1) hev_half hfp hge

/-- Finite-sample Berry-Levinsohn-Pakes (1995) simulator (`EX:ResolutionExample`) on `S`
consumer draws with positive incomes `φ : Fin S → ℝ`, price sensitivity `α > 0`, non-price
utilities `v`, and outside-good utility `α log (φ s) + β₀ s`. -/
noncomputable def blpFiniteSampleModel {S : ℕ} [NeZero S] {J F : ℕ}
    (firm : Fin J → Fin F) (cost : Fin J → ℝ) (hcost : ∀ j, 0 ≤ cost j)
    (α : ℝ) (φ : Fin S → ℝ) (hφ : ∀ s, 0 < φ s)
    (v : Fin J → Fin S → ℝ) (β₀ : Fin S → ℝ) : MixedLogitModel (Fin S) J F :=
  finiteSampleModel firm cost hcost (fun _ s p ↦ α * Real.log (φ s - p)) v
    (fun s ↦ α * Real.log (φ s) + β₀ s) (fun s ↦ ENNReal.ofReal (φ s))
    (fun s ↦ ENNReal.ofReal_pos.mpr (hφ s))

private lemma blp_hasDerivAt {α φs q : ℝ} (hq : q < φs) :
    HasDerivAt (fun x ↦ α * Real.log (φs - x)) (-α / (φs - q)) q := by
  have hlin : HasDerivAt (fun x ↦ φs - x) (-1) q := by
    simpa using (hasDerivAt_const q φs).fun_sub (hasDerivAt_id' q)
  convert (hlin.log (sub_pos.mpr hq).ne').const_mul α using 1; ring

private lemma blp_hasDerivAt2 {α φs q : ℝ} (hq : q < φs) :
    HasDerivAt (fun x ↦ -α / (φs - x)) (-α / (φs - q) ^ 2) q := by
  have hlin : HasDerivAt (fun x ↦ φs - x) (-1) q := by
    simpa using (hasDerivAt_const q φs).fun_sub (hasDerivAt_id' q)
  have hinv := (hlin.inv (sub_pos.mpr hq).ne').const_mul (-α)
  convert hinv using 1
  · ext x; rw [div_eq_mul_inv]; rfl
  · field_simp [(sub_pos.mpr hq).ne']

/-- Resolution of equilibria for `blpFiniteSampleModel` (`EX:ResolutionExample`): for any `α > 0`
and strictly increasing incomes `0 < φ_0 < ⋯ < φ_{S-1}`, if `p = cost + zetaExt p` and
`p_k > φ_{S-1}`, then firm `f(k)`'s profit strictly increases near `φ_{S-1}` and excluding product
`k` is strictly profit-optimal near `φ_{S-1}`. -/
theorem blpFiniteSampleModel_resolution_gt {S : ℕ} [NeZero S] {J F : ℕ}
    {firm : Fin J → Fin F} {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j}
    {α : ℝ} (hα : 0 < α) {φ : Fin S → ℝ} (hφ : ∀ s, 0 < φ s) (hmono : StrictMono φ)
    {v : Fin J → Fin S → ℝ} {β₀ : Fin S → ℝ} {k : Fin J} {p : Fin J → ℝ}
    (hfp : p = cost + (blpFiniteSampleModel firm cost hcost α φ hφ v β₀).zetaExt p)
    (hgt : φ (finiteSampleLastIndex S) < p k) :
    (blpFiniteSampleModel firm cost hcost α φ hφ v β₀).ResolvesExclusionNear p k
      (φ (finiteSampleLastIndex S)) := by
  let sMax := finiteSampleLastIndex S
  have htoReal : ∀ s : Fin S, (ENNReal.ofReal (φ s)).toReal = φ s :=
    fun s ↦ ENNReal.toReal_ofReal (hφ s).le
  have hfin : ∀ s : Fin S, ENNReal.ofReal (φ s) ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hmono' : StrictMono (fun s : Fin S ↦ (ENNReal.ofReal (φ s)).toReal) := by
    simpa [htoReal] using hmono
  have hw_cd : ContDiffOn ℝ 1 (fun x ↦ α * Real.log (φ sMax - x))
      (Set.Ioo 0 (ENNReal.ofReal (φ sMax)).toReal) := by
    rw [htoReal]
    exact ContDiffOn.const_smul α (ContDiffOn.log
      (contDiff_const.sub contDiff_id).contDiffOn fun x hx ↦ (sub_pos.mpr hx.2).ne')
  have hw_neg : ∀ q ∈ Set.Ioo 0 (ENNReal.ofReal (φ sMax)).toReal,
      deriv (fun x ↦ α * Real.log (φ sMax - x)) q < 0 := by
    rw [htoReal]; intro q hq
    rw [(blp_hasDerivAt hq.2).deriv]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hα) (sub_pos.mpr hq.2)
  have hsub_gt0 : Tendsto (fun q : ℝ ↦ φ sMax - q) (𝓝[<] (φ sMax)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : Continuous (fun q : ℝ ↦ φ sMax - q) := continuous_const.sub continuous_id
      have h0 := hc.continuousWithinAt (x := φ sMax) (s := Set.Iio (φ sMax))
      rwa [ContinuousWithinAt, sub_self] at h0,
      by filter_upwards [self_mem_nhdsWithin] with q hq; exact sub_pos.mpr hq⟩
  have hw_val_bot : Tendsto (fun x ↦ α * Real.log (φ sMax - x))
      (𝓝[<] (ENNReal.ofReal (φ sMax)).toReal) atBot := by
    rw [htoReal]
    exact Filter.Tendsto.const_mul_atBot hα (Real.tendsto_log_nhdsGT_zero.comp hsub_gt0)
  have hw_deriv_bot : Tendsto (deriv (fun x ↦ α * Real.log (φ sMax - x)))
      (𝓝[<] (ENNReal.ofReal (φ sMax)).toReal) atBot := by
    rw [htoReal]
    have hinv_bot : Tendsto (fun q : ℝ ↦ (-α) * (φ sMax - q)⁻¹) (𝓝[<] (φ sMax)) atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
        (tendsto_inv_nhdsGT_zero.comp hsub_gt0)
    refine hinv_bot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [(blp_hasDerivAt hq).deriv, div_eq_mul_inv]
  simpa [blpFiniteSampleModel, htoReal] using
    finiteSample_resolution_of_gt hfin hmono' hw_cd hw_neg hw_val_bot hw_deriv_bot hfp
      (by simpa [htoReal] using hgt)

/-- When `1 < α`, `blpFiniteSampleModel` satisfies `HasDominatedVanishingLambda` and resolves
equilibria for all `p_k ≥ φ_{S-1}` (including `p_k = φ_{S-1}`). -/
theorem blpFiniteSampleModel_resolution_ge {S : ℕ} [NeZero S] {J F : ℕ}
    {firm : Fin J → Fin F} {cost : Fin J → ℝ} {hcost : ∀ j, 0 ≤ cost j}
    {α : ℝ} (hα : 1 < α) {φ : Fin S → ℝ} (hφ : ∀ s, 0 < φ s) (hmono : StrictMono φ)
    {v : Fin J → Fin S → ℝ} {β₀ : Fin S → ℝ} {k : Fin J} {p : Fin J → ℝ}
    (hfp : p = cost + (blpFiniteSampleModel firm cost hcost α φ hφ v β₀).zetaExt p)
    (hge : φ (finiteSampleLastIndex S) ≤ p k) :
    (blpFiniteSampleModel firm cost hcost α φ hφ v β₀).ResolvesExclusionNear p k
      (φ (finiteSampleLastIndex S)) := by
  let sMax := finiteSampleLastIndex S
  let m := blpFiniteSampleModel firm cost hcost α φ hφ v β₀
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have htoReal : ∀ s : Fin S, (ENNReal.ofReal (φ s)).toReal = φ s :=
    fun s ↦ ENNReal.toReal_ofReal (hφ s).le
  have hfin : ∀ s : Fin S, ENNReal.ofReal (φ s) ≠ ⊤ := fun _ ↦ ENNReal.ofReal_ne_top
  have hmono' : StrictMono (fun s : Fin S ↦ (ENNReal.ofReal (φ s)).toReal) := by
    simpa [htoReal] using hmono
  have hw_cd2 : ContDiffOn ℝ 2 (fun x ↦ α * Real.log (φ sMax - x))
      (Set.Ioo 0 (ENNReal.ofReal (φ sMax)).toReal) := by
    rw [htoReal]
    exact ContDiffOn.const_smul α (ContDiffOn.log
      (contDiff_const.sub contDiff_id).contDiffOn fun x hx ↦ (sub_pos.mpr hx.2).ne')
  have hw_neg : ∀ q ∈ Set.Ioo 0 (ENNReal.ofReal (φ sMax)).toReal,
      deriv (fun x ↦ α * Real.log (φ sMax - x)) q < 0 := by
    rw [htoReal]; intro q hq; rw [(blp_hasDerivAt hq.2).deriv]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hα_pos) (sub_pos.mpr hq.2)
  have hsub_gt0 : Tendsto (fun q : ℝ ↦ φ sMax - q) (𝓝[<] (φ sMax)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc : Continuous (fun q : ℝ ↦ φ sMax - q) := continuous_const.sub continuous_id
      have h0 := hc.continuousWithinAt (x := φ sMax) (s := Set.Iio (φ sMax))
      rwa [ContinuousWithinAt, sub_self] at h0,
      by filter_upwards [self_mem_nhdsWithin] with q hq; exact sub_pos.mpr hq⟩
  have hw_val_bot : Tendsto (fun x ↦ α * Real.log (φ sMax - x))
      (𝓝[<] (ENNReal.ofReal (φ sMax)).toReal) atBot := by
    rw [htoReal]
    exact Filter.Tendsto.const_mul_atBot hα_pos (Real.tendsto_log_nhdsGT_zero.comp hsub_gt0)
  have hpsi_bound : ∀ (j : Fin J) (s : Fin S) (q : ℝ), 0 ≤ q →
      m.psiDom j s q ≤ α * Real.exp (v j s - m.ϑ s) * (max (φ s - q) 0) ^ (α - 1) := by
    intro j s q hq0
    by_cases hlt : ENNReal.ofReal q < m.ς s
    · have hqs : q < φ s := by
        change ENNReal.ofReal q < ENNReal.ofReal (φ s) at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff (hφ s)).mp hlt
      have hpos : 0 < φ s - q := sub_pos.mpr hqs
      rw [m.psiDom_of_lt hlt, m.expUtil_of_lt hlt]
      have hdw : deriv (m.w j s) q = -α / (φ s - q) := (blp_hasDerivAt hqs).deriv
      have hexp : Real.exp (m.w j s q + m.v j s) = Real.exp (v j s) * (φ s - q) ^ α := by
        change Real.exp (α * Real.log (φ s - q) + v j s) = _
        rw [Real.exp_add, mul_comm α, ← Real.rpow_def_of_pos hpos, mul_comm]
      rw [hdw, hexp, max_eq_left hpos.le, abs_div, abs_neg, abs_of_pos hα_pos,
        abs_of_pos hpos]
      have hdiv_le : Real.exp (v j s) * (φ s - q) ^ α /
          (Real.exp (m.ϑ s) + Real.exp (v j s) * (φ s - q) ^ α) ≤
          Real.exp (v j s - m.ϑ s) * (φ s - q) ^ α := by
        rw [Real.exp_sub, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hpos.le α)) (Real.exp_pos _)
          (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hpos.le α)))
      calc α / (φ s - q) * (Real.exp (v j s) * (φ s - q) ^ α /
            (Real.exp (m.ϑ s) + Real.exp (v j s) * (φ s - q) ^ α))
          ≤ α / (φ s - q) * (Real.exp (v j s - m.ϑ s) * (φ s - q) ^ α) :=
            mul_le_mul_of_nonneg_left hdiv_le (div_pos hα_pos hpos).le
        _ = α * Real.exp (v j s - m.ϑ s) * ((φ s - q) ^ α / (φ s - q) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = α * Real.exp (v j s - m.ϑ s) * (φ s - q) ^ (α - 1) := by
            rw [← Real.rpow_sub hpos]
    · rw [m.psiDom_of_le (not_lt.mp hlt)]
      exact mul_nonneg (mul_nonneg hα_pos.le (Real.exp_pos _).le)
        (Real.rpow_nonneg (le_max_right _ _) _)
  have hlva : m.HasDominatedVanishingLambda := by
    rw [m.hasDominatedVanishingLambda_def]
    intro j
    have hςStar : m.ςStar = ENNReal.ofReal (φ sMax) :=
      finiteSampleModel_ςStar_eq_last _ _ _ _ _ _ _ _ hfin hmono'
    refine ⟨Eventually.of_forall fun s ↦ ⟨fun htop ↦ absurd htop (hfin s), fun _ ↦ ?_⟩,
      fun s ↦ φ sMax * (α * Real.exp (v j s - m.ϑ s) * (φ s) ^ (α - 1)), 0, le_rfl,
      by rw [hςStar, ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr (hφ sMax),
      Integrable.of_finite,
      fun s ↦ mul_nonneg (hφ sMax).le (mul_nonneg (mul_nonneg hα_pos.le (Real.exp_pos _).le)
        (Real.rpow_nonneg (hφ s).le _)),
      fun _ _ _ ↦ (measurable_of_finite _).aestronglyMeasurable,
      Eventually.of_forall fun s q hq0 hqς ↦ ?_⟩
    · change Tendsto (fun q ↦ q * m.psiDom j s q) (𝓝[<] (ENNReal.ofReal (φ s)).toReal) (nhds 0)
      rw [htoReal s]
      have hrpow0 : Tendsto (fun q : ℝ ↦ (max (φ s - q) 0) ^ (α - 1)) (𝓝[<] (φ s)) (nhds 0) := by
        have hcont : Continuous (fun q : ℝ ↦ (max (φ s - q) 0) ^ (α - 1)) :=
          ((continuous_const.sub continuous_id).max continuous_const).rpow_const
            fun _ ↦ Or.inr (sub_pos.mpr hα).le
        have hcwa := hcont.continuousWithinAt (x := φ s) (s := Set.Iio (φ s))
        rw [ContinuousWithinAt, sub_self, max_self,
          Real.zero_rpow (sub_pos.mpr hα).ne'] at hcwa
        exact hcwa
      have hupper : Tendsto (fun q : ℝ ↦ q * (α * Real.exp (v j s - m.ϑ s) *
          (max (φ s - q) 0) ^ (α - 1))) (𝓝[<] (φ s)) (nhds 0) := by
        have hmul_c :=
          (tendsto_const_nhds (x := α * Real.exp (v j s - m.ϑ s))).mul hrpow0
        simpa using Tendsto.mul continuous_id.continuousWithinAt hmul_c
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (by filter_upwards [Ioo_mem_nhdsLT (hφ s)] with q hq
            exact mul_nonneg hq.1.le (m.psiDom_nonneg j s q)) ?_
      filter_upwards [Ioo_mem_nhdsLT (hφ s)] with q hq
      exact mul_le_mul_of_nonneg_left (hpsi_bound j s q hq.1.le) hq.1.le
    · have hq_lt_max : q < φ sMax := by
        rw [hςStar] at hqς; exact (ENNReal.ofReal_lt_ofReal_iff (hφ sMax)).mp hqς
      have hmax_le : max (φ s - q) 0 ≤ φ s := max_le (by linarith) (hφ s).le
      have hc_nn : 0 ≤ α * Real.exp (v j s - m.ϑ s) :=
        mul_nonneg hα_pos.le (Real.exp_pos _).le
      calc q * m.psiDom j s q
          ≤ q * (α * Real.exp (v j s - m.ϑ s) * (max (φ s - q) 0) ^ (α - 1)) :=
            mul_le_mul_of_nonneg_left (hpsi_bound j s q hq0.le) hq0.le
        _ ≤ φ sMax * (α * Real.exp (v j s - m.ϑ s) * (φ s) ^ (α - 1)) :=
            mul_le_mul hq_lt_max.le
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (le_max_right _ _) hmax_le (sub_pos.mpr hα).le) hc_nn)
              (mul_nonneg hc_nn (Real.rpow_nonneg (le_max_right _ _) _)) (hφ sMax).le
  have hratio : ∀ᶠ q in 𝓝[<] (ENNReal.ofReal (φ sMax)).toReal,
      deriv (deriv (fun x ↦ α * Real.log (φ sMax - x))) q /
        (deriv (fun x ↦ α * Real.log (φ sMax - x)) q) ^ 2 ≤ (0 : ℝ) := by
    rw [htoReal]
    filter_upwards [Ioo_mem_nhdsLT (hφ sMax)] with q hq
    have hd1 : deriv (fun x ↦ α * Real.log (φ sMax - x)) q = -α / (φ sMax - q) :=
      (blp_hasDerivAt hq.2).deriv
    have hd2 : deriv (deriv (fun x ↦ α * Real.log (φ sMax - x))) q = -α / (φ sMax - q) ^ 2 := by
      have hev : deriv (fun x ↦ α * Real.log (φ sMax - x)) =ᶠ[𝓝 q] fun x ↦ -α / (φ sMax - x) := by
        filter_upwards [isOpen_Iio.mem_nhds hq.2] with x hx
        exact (blp_hasDerivAt hx).deriv
      rw [hev.deriv_eq, (blp_hasDerivAt2 hq.2).deriv]
    rw [hd1, hd2]
    have hpos : 0 < φ sMax - q := sub_pos.mpr hq.2
    have hval : (-α / (φ sMax - q) ^ 2) / (-α / (φ sMax - q)) ^ 2 = -α⁻¹ := by
      field_simp [hpos.ne', hα_pos.ne']
    rw [hval]
    exact neg_nonpos.mpr (inv_nonneg.mpr hα_pos.le)
  simpa [m, blpFiniteSampleModel, htoReal] using
    finiteSample_resolution_of_ge hfin hmono' hw_cd2 hw_neg hw_val_bot
      hlva.hasVanishingLambdaAssump zero_lt_one hratio hfp (by simpa [htoReal] using hge)

end FiniteSampleResolution

end Papers.arxiv_1012_5836
end
