module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuqing Jiang, Zongxia Liang, Weiming Wu,
   "Stock loan with Automatic termination clause, cap and margin", arXiv:1005.1357 (v3),
   https://arxiv.org/abs/1005.1357. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1005_1357.Defs
public import Papers.arxiv_1005_1357.CappedBarrier
public import Papers.arxiv_1005_1357.CappedPayoffExit
public import PaperLib.Probability.FunctionalLimit.Donsker
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Probability.BrownianMotion.Filtered

import Papers.arxiv_1005_1357.BasicBounds
import PaperLib.Probability.OptimalStopping.DiscountedVerification
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Process.HittingTime

/-!
# Stock Loans with Automatic Termination, Cap, and Margin (Section 5)

Sound verification and exact stopping-time optimality of `cappedValueHigh` (`\label{solution11}`)
for `L ≥ b` and `r ≤ γ` and of `cappedValueLow` (`\label{solution12}`) for `q < L` under the
sharp non-domination margin condition, together with Case-2 standard-Lean-axioms disproofs of
literal Theorem 5.1 (`\label{wuweiming4}`, `\label{equivalent31}`, `\label{equivalent32}`) and
Theorem 5.2 (`\label{wuweiming5}`, `\label{solution11}`, `\label{solution12}`) for
Jiang–Liang–Wu (`arXiv:1005.1357v3`).

## Main declarations

* `cappedValueHigh_upper_bound`, `cappedValueHigh_attained`, `cappedValueHigh_eq_stockLoanValue`:
  superharmonic verification, attainment by `bandExerciseTime`, and equality with
  `cappedMarginStockLoanValue` for `L ≥ b` and `r ≤ γ` (`\label{solution11}`).
* `cappedValueLow_upper_bound`, `cappedValueLow_attained`,
  `cappedValueLow_eq_stockLoanValue_of_margin_cond`: verification, attainment by
  `bandExerciseTime x r γ δ σ L L W`, and equality with `cappedMarginStockLoanValue` under the
  sharp margin condition (`\label{solution12}`).
* `thm_5_1_part1_regularity_inconsistent`, `thm_5_1_part1_disproof`, `thm_5_1_part2_disproof`,
  `thm_5_2_low_cap_disproof`, `thm_5_2_high_cap_stopping_time_disproof`: standard-axiom
  refutations of literal Theorem 5.1 (`\label{wuweiming4}`) and Theorem 5.2 (`\label{wuweiming5}`).

## Formalization notes

* Literal Theorem 5.1(1) (`\label{wuweiming4}`, `\label{equivalent31}`) requires `C¹` regularity on
  `(0, ∞) \ {a, min b L}`, which is inconsistent with `g(x) = min x L - q` for `x ≥ b` when
  `b < L` (`thm_5_1_part1_regularity_inconsistent`); even with `L` excluded from the smoothness
  locus, `\label{equivalent31}` fails to identify `cappedMarginStockLoanValue` when `r < γ` and
  `x > L` (`thm_5_1_part1_disproof`).
* Literal Theorem 5.1(2) (`\label{wuweiming4}`, `\label{equivalent32}`) and Theorem 5.2
  (`\label{wuweiming5}`, `\label{solution12}`) omit the non-domination margin condition
  `k * a * (L / a) ^ λ₂ ≤ L - q` needed when `L < b` (`thm_5_1_part2_disproof`,
  `thm_5_2_low_cap_disproof`), and Theorem 5.2 misstates the optimal stopping time for `L > b` as
  `τ_b ∧ τ_L` rather than the band hitting time `bandExerciseTime` (`\label{wuweiming5}`,
  `thm_5_2_high_cap_stopping_time_disproof`).
-/

public section
noncomputable section
namespace Papers.arxiv_1005_1357
open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped NNReal Topology ENNReal

section CappedVerificationAndAttainment

private lemma charExponentNeg_nonneg_of_le {r γ δ σ : ℝ} (hrγ : r ≤ γ) (hσ : 0 < σ)
    (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    0 ≤ charExponentNeg r γ δ σ := by
  rcases lt_or_eq_of_le hrγ with hlt | rfl
  · exact ((charExponentNeg_pos_iff hσ hreg).mpr hlt).le
  · exact ((charExponentNeg_eq_zero_iff hσ hreg).mpr rfl).ge

private lemma contDiffOn_cappedContinuation (r γ δ σ q a u k : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (cappedContinuation r γ δ σ q a u k) (Ioi 0) := by
  let mu := driftParam r γ δ σ; let d := Real.sqrt (discriminant r γ δ σ)
  let c := normConstC r γ δ σ a u
  let C₁ := (u - q) / c * (u ^ (mu / σ) * a ^ (-d / σ)) -
    (k * a / c) * (a ^ (mu / σ) * u ^ (-d / σ))
  let C₂ := (k * a / c) * (a ^ (mu / σ) * u ^ (d / σ)) -
    (u - q) / c * (u ^ (mu / σ) * a ^ (d / σ))
  have hfun : cappedContinuation r γ δ σ q a u k =
      fun x ↦ C₁ * x ^ charExponentPos r γ δ σ + C₂ * x ^ charExponentNeg r γ δ σ := by
    ext x; rw [cappedContinuation_def]; dsimp only [C₁, C₂, mu, d, c]; ring
  rw [hfun]
  exact (contDiffOn_const.mul fun _ hx ↦
      (contDiffAt_id.rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt).add
    (contDiffOn_const.mul fun _ hx ↦
      (contDiffAt_id.rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt)

private lemma contDiffOn_capTail (L q α : ℝ) (hL : 0 < L) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun y : ℝ ↦ (L - q) * (y / L) ^ α) (Ioi 0) :=
  contDiffOn_const.mul fun _ hy ↦
    ((contDiffAt_id.div_const L).rpow_const_of_ne (div_pos hy hL).ne').contDiffWithinAt

private lemma deriv_capTail_at_L (L q α : ℝ) (hL : 0 < L) :
    deriv (fun z : ℝ ↦ (L - q) * (z / L) ^ α) L = α * (L - q) / L := by
  have hd : HasDerivAt (fun z : ℝ ↦ (L - q) * (z / L) ^ α)
      ((L - q) * (1 / L * α * (L / L) ^ (α - 1))) L :=
    (((hasDerivAt_id L).div_const L).rpow_const (Or.inl (div_pos hL hL).ne')).const_mul (L - q)
  rw [hd.deriv, div_self hL.ne', Real.one_rpow]; ring

private lemma stockLoanOperator_capTail_le {r γ δ σ : ℝ} (q L y : ℝ)
    (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ) (hL : 0 < L) (hy : 0 < y) :
    stockLoanOperator r γ δ σ (fun z ↦ (L - q) * (z / L) ^ charExponentNeg r γ δ σ) y ≤ 0 := by
  let l2 := charExponentNeg r γ δ σ
  have hpt : ∀ z : ℝ, 0 < z → (L - q) * (z / L) ^ l2 =
      0 * z ^ charExponentPos r γ δ σ + ((L - q) * L ^ (-l2)) * z ^ l2 := fun z hz ↦ by
    rw [zero_mul, zero_add, Real.div_rpow hz.le hL.le, Real.rpow_neg hL.le, div_eq_mul_inv]; ring
  have hev : (fun z : ℝ ↦ (L - q) * (z / L) ^ l2) =ᶠ[𝓝 y]
      fun z : ℝ ↦ 0 * z ^ charExponentPos r γ δ σ + ((L - q) * L ^ (-l2)) * z ^ l2 :=
    eventually_of_mem (Ioi_mem_nhds hy) hpt
  have hev_d : deriv (fun z : ℝ ↦ (L - q) * (z / L) ^ l2) =ᶠ[𝓝 y]
      deriv (fun z : ℝ ↦ 0 * z ^ charExponentPos r γ δ σ + ((L - q) * L ^ (-l2)) * z ^ l2) :=
    eventually_of_mem (Ioi_mem_nhds hy) fun _ hz ↦
      Filter.EventuallyEq.deriv_eq (eventually_of_mem (Ioi_mem_nhds hz) hpt)
  rw [stockLoanOperator_apply, hev.deriv_eq, hev_d.deriv_eq, hev.eq_of_nhds,
    ← stockLoanOperator_apply]
  exact (stockLoanOperator_linear_rpow r γ δ hσ.ne' hΔ.le 0 ((L - q) * L ^ (-l2)) hy).le

private lemma continuousOn_deriv_of_contDiffOn {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    ContinuousOn (deriv f) (Ioi 0) ∧ ContinuousOn (deriv (deriv f)) (Ioi 0) := by
  have hf1 : ContDiffOn ℝ (1 : WithTop ℕ∞) (deriv f) (Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp (hf.of_le (by decide))).2.2
  have hf2 : ContDiffOn ℝ (0 : WithTop ℕ∞) (deriv (deriv f)) (Ioi 0) :=
    ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hf1).2.2
  exact ⟨hf1.continuousOn, contDiffOn_zero.mp hf2⟩

private lemma exists_deriv2_bound_on_Icc {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    {l r' : ℝ} (hl : 0 < l) :
    ∃ B : ℝ, ∀ y ∈ Icc l r', |deriv f y| ≤ B ∧ |deriv (deriv f) y| ≤ B := by
  obtain ⟨hc1, hc2⟩ := continuousOn_deriv_of_contDiffOn hf
  have hsub : Icc l r' ⊆ Ioi 0 := fun _ hz ↦ hl.trans_le hz.1
  obtain ⟨B1, hB1⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc (hc1.mono hsub)
  obtain ⟨B2, hB2⟩ := IsCompact.exists_bound_of_continuousOn isCompact_Icc (hc2.mono hsub)
  exact ⟨max B1 B2, fun y hy ↦
    ⟨(hB1 y hy).trans (le_max_left _ _), (hB2 y hy).trans (le_max_right _ _)⟩⟩

private lemma deriv_eq_of_eqOn_open {g f : ℝ → ℝ} {U : Set ℝ} {y : ℝ}
    (hU : IsOpen U) (hy : y ∈ U) (hEq : EqOn g f U) :
    deriv g y = deriv f y ∧ deriv (deriv g) y = deriv (deriv f) y :=
  ⟨Filter.EventuallyEq.deriv_eq (eventually_of_mem (hU.mem_nhds hy) hEq),
   Filter.EventuallyEq.deriv_eq (eventually_of_mem (hU.mem_nhds hy) fun _ hz ↦
     Filter.EventuallyEq.deriv_eq (eventually_of_mem (hU.mem_nhds hz) hEq))⟩

private lemma piecewise3_props {r γ δ σ a u L : ℝ} (ha : 0 < a) (hau : a < u) (huL : u ≤ L)
    {g f₁ f₂ f₃ : ℝ → ℝ}
    (hf₁ : ContDiffOn ℝ 2 f₁ (Ioi 0)) (hf₂ : ContDiffOn ℝ 2 f₂ (Ioi 0))
    (hf₃ : ContDiffOn ℝ 2 f₃ (Ioi 0))
    (h1 : EqOn g f₁ (Ioo a u)) (h2 : EqOn g f₂ (Ioo u L)) (h3 : EqOn g f₃ (Ioi L))
    (hL1 : ∀ y ∈ Ioo a u, stockLoanOperator r γ δ σ f₁ y ≤ 0)
    (hL2 : ∀ y ∈ Ioo u L, stockLoanOperator r γ δ σ f₂ y ≤ 0)
    (hL3 : ∀ y ∈ Ioi L, stockLoanOperator r γ δ σ f₃ y ≤ 0) :
    ContDiffOn ℝ 2 g (Ioi a \ (({u, L} : Finset ℝ) : Set ℝ)) ∧
    (∀ ⦃l r' : ℝ⦄, a < l → l ≤ r' → ∃ B : ℝ,
      ∀ y ∈ Icc l r' \ (({u, L} : Finset ℝ) : Set ℝ), |deriv g y| ≤ B ∧ |deriv (deriv g) y| ≤ B) ∧
    (∀ y ∈ Ioi a \ (({u, L} : Finset ℝ) : Set ℝ), gbmOperator (rTilde r γ) δ σ g y ≤ 0) := by
  let S : Set ℝ := (({u, L} : Finset ℝ) : Set ℝ)
  have h_eq : ∀ y ∈ Ioi a \ S,
      (y ∈ Ioo a u ∧ EqOn g f₁ (Ioo a u) ∧ Ioo a u ⊆ Ioi 0) ∨
      (y ∈ Ioo u L ∧ EqOn g f₂ (Ioo u L) ∧ Ioo u L ⊆ Ioi 0) ∨
      (y ∈ Ioi L ∧ EqOn g f₃ (Ioi L) ∧ Ioi L ⊆ Ioi 0) := fun y hy ↦ by
    have hyu : y ≠ u := fun h ↦ hy.2 (Finset.mem_coe.mpr (by simp [h]))
    have hyL : y ≠ L := fun h ↦ hy.2 (Finset.mem_coe.mpr (by simp [h]))
    rcases lt_trichotomy y u with hy_lt | rfl | hy_gt
    · exact Or.inl ⟨⟨hy.1, hy_lt⟩, h1, fun _ hz ↦ ha.trans hz.1⟩
    · exact absurd rfl hyu
    · rcases lt_trichotomy y L with hyL_lt | rfl | hyL_gt
      · exact Or.inr (Or.inl ⟨⟨hy_gt, hyL_lt⟩, h2, fun _ hz ↦ ha.trans (hau.trans hz.1)⟩)
      · exact absurd rfl hyL
      · exact Or.inr (Or.inr ⟨hyL_gt, h3, fun _ hz ↦ ha.trans (hau.trans (huL.trans_lt hz))⟩)
  refine ⟨?_, ?_, ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun y hy ↦ ?_
    rcases h_eq y hy with ⟨hyU, hEq, hsub⟩ | ⟨hyU, hEq, hsub⟩ | ⟨hyU, hEq, hsub⟩
    · exact ⟨Ioo a u, isOpen_Ioo, hyU,
        (hf₁.mono fun _ (hz : _ ∈ (Ioi a \ S) ∩ Ioo a u) ↦ hsub hz.2).congr fun _ hz ↦ hEq hz.2⟩
    · exact ⟨Ioo u L, isOpen_Ioo, hyU,
        (hf₂.mono fun _ (hz : _ ∈ (Ioi a \ S) ∩ Ioo u L) ↦ hsub hz.2).congr fun _ hz ↦ hEq hz.2⟩
    · exact ⟨Ioi L, isOpen_Ioi, hyU,
        (hf₃.mono fun _ (hz : _ ∈ (Ioi a \ S) ∩ Ioi L) ↦ hsub hz.2).congr fun _ hz ↦ hEq hz.2⟩
  · intro l r' hal _
    obtain ⟨B₁, hB₁⟩ := exists_deriv2_bound_on_Icc hf₁ (ha.trans hal) (r' := r')
    obtain ⟨B₂, hB₂⟩ := exists_deriv2_bound_on_Icc hf₂ (ha.trans hal) (r' := r')
    obtain ⟨B₃, hB₃⟩ := exists_deriv2_bound_on_Icc hf₃ (ha.trans hal) (r' := r')
    refine ⟨max (max B₁ B₂) B₃, fun y hy ↦ ?_⟩
    have hbd : ∀ {U f' B'}, IsOpen U → y ∈ U → EqOn g f' U →
        (|deriv f' y| ≤ B' ∧ |deriv (deriv f') y| ≤ B') → B' ≤ max (max B₁ B₂) B₃ →
        |deriv g y| ≤ max (max B₁ B₂) B₃ ∧ |deriv (deriv g) y| ≤ max (max B₁ B₂) B₃ :=
      fun hU hyU hEq ⟨h1, h2⟩ hle ↦ by
        obtain ⟨hd1, hd2⟩ := deriv_eq_of_eqOn_open hU hyU hEq
        rw [hd1, hd2]; exact ⟨h1.trans hle, h2.trans hle⟩
    rcases h_eq y ⟨hal.trans_le hy.1.1, hy.2⟩ with
      ⟨hyU, hEq, _⟩ | ⟨hyU, hEq, _⟩ | ⟨hyU, hEq, _⟩
    · exact hbd isOpen_Ioo hyU hEq (hB₁ y hy.1) ((le_max_left _ _).trans (le_max_left _ _))
    · exact hbd isOpen_Ioo hyU hEq (hB₂ y hy.1) ((le_max_right _ _).trans (le_max_left _ _))
    · exact hbd isOpen_Ioi hyU hEq (hB₃ y hy.1) (le_max_right _ _)
  · intro y hy
    have hop : ∀ {U f'}, IsOpen U → y ∈ U → EqOn g f' U →
        (∀ z ∈ U, stockLoanOperator r γ δ σ f' z ≤ 0) →
        gbmOperator (rTilde r γ) δ σ g y ≤ 0 := fun hU hyU hEq hLU ↦ by
      obtain ⟨hd1, hd2⟩ := deriv_eq_of_eqOn_open hU hyU hEq
      rw [gbmOperator_apply, hEq hyU, hd1, hd2, ← stockLoanOperator_apply]
      exact hLU y hyU
    rcases h_eq y hy with ⟨hyU, hEq, _⟩ | ⟨hyU, hEq, _⟩ | ⟨hyU, hEq, _⟩
    · exact hop isOpen_Ioo hyU hEq hL1
    · exact hop isOpen_Ioo hyU hEq hL2
    · exact hop isOpen_Ioi hyU hEq hL3

private lemma tendsto_deriv_nhdsWithin_of_eqOn {g f : ℝ → ℝ} {U s : Set ℝ} {c : ℝ}
    (hU : IsOpen U) (hUs : U ∈ 𝓝[s] c) (hEq : EqOn g f U) (hf : ContinuousAt (deriv f) c) :
    Tendsto (deriv g) (𝓝[s] c) (𝓝 (deriv f c)) :=
  (hf.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (eventually_of_mem hUs fun _ hz ↦
      (Filter.EventuallyEq.deriv_eq (eventually_of_mem (hU.mem_nhds hz) hEq)).symm)

private lemma zero_lt_lowerTerminationTime {Ω : Type*} {x r γ δ σ a : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hS : Continuous (discountedStockPrice x r γ δ σ W · ω))
    (hS0 : discountedStockPrice x r γ δ σ W 0 ω = x) (hax : a < x) :
    ((0 : ℝ≥0) : WithTop ℝ≥0) < lowerTerminationTime x r γ δ σ a W ω := by
  refine not_le.mp fun hle ↦ ?_
  rw [lowerTerminationTime_apply, IsClosed.hittingAfter_le_iff isClosed_Iic hS] at hle
  obtain ⟨t, ⟨ht0, ht0'⟩, hta⟩ := hle
  rw [le_antisymm ht0' ht0, hS0] at hta; exact hta.not_gt hax

private lemma le_of_le_hittingAfter_Iic' {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) {c : ℝ} (hc : c < S 0 ω) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ hittingAfter S (Iic c) 0 ω) : c ≤ S t ω := by
  by_contra hlt
  obtain ⟨u, hu, huc⟩ := intermediate_value_Icc' (f := fun r : ℝ≥0 ↦ S r ω)
    (bot_le : (0 : ℝ≥0) ≤ t) hS.continuousOn ⟨(not_le.mp hlt).le, hc.le⟩
  have hut : u < t := hu.2.lt_of_ne fun h ↦ by rw [h] at huc; linarith
  exact ((hittingAfter_le_of_mem bot_le (show S u ω ≤ c by linarith)).trans_lt
    (WithTop.coe_lt_coe.mpr hut)).not_ge ht

private lemma eq_of_hittingAfter_Ici_lt_top' {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) {c : ℝ} (hc : S 0 ω < c)
    (hfin : hittingAfter S (Ici c) 0 ω < ⊤) :
    S ((hittingAfter S (Ici c) 0 ω).untopD 0) ω = c := by
  obtain ⟨u, hu_eq, _, hu_mem⟩ := isClosed_Ici.exists_hittingAfter_eq hS hfin.ne
  have hu_pos : 0 < u := pos_iff_ne_zero.mpr fun h0 ↦ (mem_Ici.mp (h0 ▸ hu_mem)).not_gt hc
  have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu_pos⟩
  have hle : S u ω ≤ c := le_of_tendsto hS.continuousAt.continuousWithinAt.tendsto
    (eventually_nhdsWithin_of_forall fun t ht ↦ by
      by_contra hgt
      obtain ⟨v, hv, hvc⟩ := intermediate_value_Icc (f := fun r : ℝ≥0 ↦ S r ω)
        (bot_le : (0 : ℝ≥0) ≤ t) hS.continuousOn ⟨hc.le, (not_le.mp hgt).le⟩
      have hvt : v < t := hv.2.lt_of_ne fun h ↦ by rw [h] at hvc; linarith
      exact ((hittingAfter_le_of_mem bot_le (show c ≤ S v ω by linarith)).trans_lt
        (WithTop.coe_lt_coe.mpr hvt)).not_ge (hu_eq ▸ WithTop.coe_le_coe.mpr (mem_Iio.mp ht).le))
  rw [hu_eq, WithTop.untopD_coe]; exact le_antisymm hle (mem_Ici.mp hu_mem)

private lemma eq_of_hittingAfter_Iic_lt_top' {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) {c : ℝ} (hc : c < S 0 ω)
    (hfin : hittingAfter S (Iic c) 0 ω < ⊤) :
    S ((hittingAfter S (Iic c) 0 ω).untopD 0) ω = c := by
  have hhit : hittingAfter S (Iic c) 0 ω =
      hittingAfter (fun s ω' ↦ -S s ω') (Ici (-c)) 0 ω := by
    classical
    simp only [hittingAfter_def, mem_Iic, mem_Ici, neg_le_neg_iff]
  have h := eq_of_hittingAfter_Ici_lt_top' hS.neg (neg_lt_neg hc) (hhit ▸ hfin)
  rw [← hhit] at h; exact neg_inj.mp h

private lemma ae_cappedMarginPayoff_le_stopped {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a L k x : ℝ} (hax : a < x) {g : ℝ → ℝ} (hga : g a = k * a)
    (hgpay : ∀ y ∈ Ici a, max (min y L - q) 0 ≤ g y) (τ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂P,
      let S := geometricBrownianMotion x (rTilde r γ - δ) σ W
      let τa := hittingAfter S (Iic a) 0
      cappedMarginPayoff r γ δ σ q a L k x W τ ω ≤
        if min (τ ω) (τa ω) < ⊤ then
          Real.exp (-rTilde r γ * (((min (τ ω) (τa ω)).untopD 0 : ℝ≥0) : ℝ)) *
            g (S ((min (τ ω) (τa ω)).untopD 0) ω)
        else 0 := by
  filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
    with ω hS0
  dsimp only
  have hS_cont : Continuous (geometricBrownianMotion x (rTilde r γ - δ) σ W · ω) := by
    simpa only [← discountedStockPrice_def, rTilde_def r γ] using
      continuous_discountedStockPrice x r γ δ σ hcont ω
  have hS0' : geometricBrownianMotion x (rTilde r γ - δ) σ W 0 ω = x := by
    simpa [rTilde_def r γ] using hS0
  by_cases hlt : τ ω < lowerTerminationTime x r γ δ σ a W ω
  · have hlt' : τ ω <
        hittingAfter (geometricBrownianMotion x (rTilde r γ - δ) σ W) (Iic a) 0 ω := by
      rwa [lowerTerminationTime_apply, discountedStockPrice_def, ← rTilde_def r γ] at hlt
    have hfin : τ ω < ⊤ := hlt'.trans_le le_top
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
    rw [min_eq_left hlt'.le, ite_eq_left_iff.mpr fun hn ↦ (hn hfin).elim,
      cappedMarginPayoff_of_lt hlt, ← ht, WithTop.untopD_coe, discountedStockPrice_def,
      ← rTilde_def r γ]
    exact mul_le_mul_of_nonneg_left
      (hgpay _ (le_of_le_hittingAfter_Iic' hS_cont (hS0'.symm ▸ hax) (ht ▸ hlt'.le)))
      (Real.exp_pos _).le
  · have hle : lowerTerminationTime x r γ δ σ a W ω ≤ τ ω := not_lt.mp hlt
    have hle' : hittingAfter (geometricBrownianMotion x (rTilde r γ - δ) σ W) (Iic a) 0 ω ≤
        τ ω := by
      rwa [lowerTerminationTime_apply, discountedStockPrice_def, ← rTilde_def r γ] at hle
    rw [min_eq_right hle']
    by_cases hτa_fin : lowerTerminationTime x r γ δ σ a W ω < ⊤
    · have hτa_fin' :
          hittingAfter (geometricBrownianMotion x (rTilde r γ - δ) σ W) (Iic a) 0 ω < ⊤ := by
        rwa [lowerTerminationTime_apply, discountedStockPrice_def, ← rTilde_def r γ] at hτa_fin
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hτa_fin'.ne
      have ht1 : hittingAfter (geometricBrownianMotion x (rTilde r γ - δ) σ W) (Iic a) 0 ω =
          (t : WithTop ℝ≥0) := ht.symm
      have ht2 : lowerTerminationTime x r γ δ σ a W ω = (t : WithTop ℝ≥0) := by
        rw [lowerTerminationTime_apply, discountedStockPrice_def, ← rTilde_def r γ]; exact ht1
      have hSa : geometricBrownianMotion x (rTilde r γ - δ) σ W t ω = a := by
        have h1 := eq_of_hittingAfter_Iic_lt_top' hS_cont (hS0'.symm ▸ hax) hτa_fin'
        rwa [ht1, WithTop.untopD_coe] at h1
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hτa_fin').elim,
        cappedMarginPayoff_of_le_of_lt_top hle hτa_fin]
      dsimp only
      rw [ht1, ht2, WithTop.untopD_coe, discountedStockPrice_def, ← rTilde_def r γ, hSa, hga]
      exact le_of_eq (by ring)
    · have hτa_top : lowerTerminationTime x r γ δ σ a W ω = ⊤ :=
        eq_top_iff.mpr (not_lt.mp hτa_fin)
      have hτ_top : τ ω = ⊤ := top_le_iff.mp (hτa_top ▸ hle)
      rw [ite_eq_right_iff.mpr fun h ↦ (hτa_fin (by
        rwa [lowerTerminationTime_apply, discountedStockPrice_def, ← rTilde_def r γ])).elim,
        cappedMarginPayoff_of_top hτa_top hτ_top]

private lemma integral_cappedMarginPayoff_of_le_a {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    {r γ δ σ q a L k x : ℝ} (hxa : x ≤ a) (τ : Ω → WithTop ℝ≥0) :
    ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ ω ∂P = k * x := by
  have hae : cappedMarginPayoff r γ δ σ q a L k x W τ =ᵐ[P] fun _ ↦ k * x := by
    filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
      with ω hS0
    have hS0' : discountedStockPrice x r γ δ σ W 0 ω = x := by rw [discountedStockPrice_apply, hS0]
    have hτa_eq : lowerTerminationTime x r γ δ σ a W ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := by
      rw [lowerTerminationTime_apply]
      exact le_antisymm (hittingAfter_le_of_mem le_rfl (hS0'.symm ▸ hxa)) bot_le
    rw [cappedMarginPayoff_of_le_of_lt_top (hτa_eq ▸ bot_le) (hτa_eq ▸ WithTop.coe_lt_top 0)]
    dsimp only
    rw [hτa_eq, WithTop.untopD_coe, NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one, hS0']
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul]

private lemma bandExerciseTime_eq_upper {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) {u L : ℝ} (hxu : S 0 ω < u) (huL : u ≤ L) :
    hittingAfter S (Icc u L) 0 ω = hittingAfter S (Ici u) 0 ω := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (hittingAfter S (Ici u) 0 ω) ⊤ with htop | hne
    · exact htop ▸ le_top
    · obtain ⟨t, ht, _, _⟩ := isClosed_Ici.exists_hittingAfter_eq hS hne
      have hSt : S t ω = u := by
        have h1 := eq_of_hittingAfter_Ici_lt_top' hS hxu (lt_top_iff_ne_top.mpr hne)
        rwa [ht, WithTop.untopD_coe] at h1
      rw [ht]; exact hittingAfter_le_of_mem bot_le ⟨hSt.ge, hSt.le.trans huL⟩
  · rcases eq_or_ne (hittingAfter S (Icc u L) 0 ω) ⊤ with htop | hne
    · exact htop ▸ le_top
    · obtain ⟨t, ht, _, hSt⟩ := isClosed_Icc.exists_hittingAfter_eq hS hne
      rw [ht]; exact hittingAfter_le_of_mem bot_le hSt.1

private lemma bandExerciseTime_eq_downward {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hS : Continuous (S · ω)) {L u : ℝ} (hLx : L < S 0 ω) (huL : u ≤ L) :
    hittingAfter S (Icc u L) 0 ω = hittingAfter S (Iic L) 0 ω := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (hittingAfter S (Iic L) 0 ω) ⊤ with htop | hne
    · exact htop ▸ le_top
    · obtain ⟨t, ht, _, _⟩ := isClosed_Iic.exists_hittingAfter_eq hS hne
      have hSt : S t ω = L := by
        have h1 := eq_of_hittingAfter_Iic_lt_top' hS hLx (lt_top_iff_ne_top.mpr hne)
        rwa [ht, WithTop.untopD_coe] at h1
      rw [ht]; exact hittingAfter_le_of_mem bot_le ⟨huL.trans hSt.ge, hSt.le⟩
  · rcases eq_or_ne (hittingAfter S (Icc u L) 0 ω) ⊤ with htop | hne
    · exact htop ▸ le_top
    · obtain ⟨t, ht, _, hSt⟩ := isClosed_Icc.exists_hittingAfter_eq hS hne
      rw [ht]; exact hittingAfter_le_of_mem bot_le hSt.2

private lemma integral_cappedMarginPayoff_bandExerciseTime {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a u L k x : ℝ} (ha : 0 < a) (haq : a < q) (hqu : q < u) (huL : u ≤ L)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r) :
    ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W (bandExerciseTime x r γ δ σ u L W) ω ∂P =
      if x ≤ a then k * x
      else if x < u then cappedContinuation r γ δ σ q a u k x
      else if x ≤ L then x - q
      else (L - q) * (x / L) ^ charExponentNeg r γ δ σ := by
  have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
  rcases le_or_gt x a with hxa | hax
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hxa).elim]
    exact integral_cappedMarginPayoff_of_le_a hW hxa _
  · rw [ite_eq_right_iff.mpr fun hle ↦ (hax.not_ge hle).elim]
    rcases lt_or_ge x u with hxu | hux
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hxu).elim]
      have hae : cappedMarginPayoff r γ δ σ q a L k x W (bandExerciseTime x r γ δ σ u L W) =ᵐ[P]
          cappedMarginPayoff r γ δ σ q a L k x W (upperExerciseTime x r γ δ σ u W) := by
        filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
          with ω hS0
        have hS0' : discountedStockPrice x r γ δ σ W 0 ω = x := by
          rw [discountedStockPrice_apply, hS0]
        simp only [cappedMarginPayoff_apply, bandExerciseTime_apply, upperExerciseTime_apply,
          bandExerciseTime_eq_upper (continuous_discountedStockPrice x r γ δ σ hcont ω)
            (hS0'.symm ▸ hxu) huL]
      rw [integral_congr_ae hae]
      exact integral_cappedMarginPayoff_upperExerciseTime hW hcont ha hσ hΔ hqu.le huL hax hxu
    · rw [ite_eq_right_iff.mpr fun hlt ↦ (hlt.not_ge hux).elim]
      rcases le_or_gt x L with hxL | hLx
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hxL).elim]
        have hae : cappedMarginPayoff r γ δ σ q a L k x W
            (bandExerciseTime x r γ δ σ u L W) =ᵐ[P] fun _ ↦ x - q := by
          filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
            with ω hS0
          have hS0' : discountedStockPrice x r γ δ σ W 0 ω = x := by
            rw [discountedStockPrice_apply, hS0]
          have hband0 : bandExerciseTime x r γ δ σ u L W ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := by
            rw [bandExerciseTime_apply]
            exact le_antisymm (hittingAfter_le_of_mem le_rfl (hS0'.symm ▸ ⟨hux, hxL⟩)) bot_le
          have hτa_pos := zero_lt_lowerTerminationTime
            (continuous_discountedStockPrice x r γ δ σ hcont ω) hS0' hax
          rw [cappedMarginPayoff_of_lt (hband0.symm ▸ hτa_pos), hband0, WithTop.untopD_coe,
            NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul, hS0', min_eq_left hxL,
            max_eq_left (sub_nonneg.mpr (hqu.le.trans hux))]
        rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul]
      · rw [ite_eq_right_iff.mpr fun hle ↦ (hLx.not_ge hle).elim]
        have hae : cappedMarginPayoff r γ δ σ q a L k x W (bandExerciseTime x r γ δ σ u L W) =ᵐ[P]
            cappedMarginPayoff r γ δ σ q a L k x W (downwardExerciseTime x r γ δ σ L W) := by
          filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
            with ω hS0
          have hS0' : discountedStockPrice x r γ δ σ W 0 ω = x := by
            rw [discountedStockPrice_apply, hS0]
          simp only [cappedMarginPayoff_apply, bandExerciseTime_apply, downwardExerciseTime_apply,
            bandExerciseTime_eq_downward (continuous_discountedStockPrice x r γ δ σ hcont ω)
              (hS0'.symm ▸ hLx) huL]
        rw [integral_congr_ae hae]
        exact integral_cappedMarginPayoff_downwardExerciseTime hW hcont ha haq
          (hqu.trans_le huL) hLx hσ hreg

private lemma cappedValue_upper_bound_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a u L k : ℝ} (ha : 0 < a) (haq : a < q) (hqu : q < u) (huL : u ≤ L)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hrγ : r ≤ γ) (hk0 : 0 ≤ k)
    (hfit : cappedSmoothFitPoly r γ δ σ q a k (u / a) ≤ 0)
    (hkink_u : charExponentNeg r γ δ σ * (u - q) / u ≤
      deriv (cappedContinuation r γ δ σ q a u k) u)
    (h_if_lt : u < L → deriv (cappedContinuation r γ δ σ q a u k) u = 1)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ioi 0))
    (hg_le_a : ∀ y ≤ a, g y = k * y)
    (hg_Ioo : ∀ y, a < y → y < u → g y = cappedContinuation r γ δ σ q a u k y)
    (hg_Icc : ∀ y, u ≤ y → y ≤ L → g y = y - q)
    (hg_gt : ∀ y > L, g y = (L - q) * (y / L) ^ charExponentNeg r γ δ σ)
    {x : ℝ} (hx : 0 < x) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ ω ∂P ≤ g x := by
  rcases le_or_gt x a with hxa | hax
  · rw [hg_le_a x hxa]; exact (integral_cappedMarginPayoff_of_le_a hW hxa τ).le
  · have hq : 0 < q := ha.trans haq
    have hau : a < u := haq.trans hqu
    have hqL : q < L := hqu.trans_le huL
    have hL : 0 < L := hq.trans hqL
    have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
    have hl2_nn : 0 ≤ charExponentNeg r γ δ σ := charExponentNeg_nonneg_of_le hrγ hσ hreg
    have hl2_le : charExponentNeg r γ δ σ ≤ 1 := charExponentNeg_le_one hσ hreg
    have hg_nn : ∀ y ∈ Ici a, 0 ≤ g y := fun y hy ↦ by
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hay
      · rw [hg_le_a a le_rfl]; exact mul_nonneg hk0 ha.le
      · rcases lt_or_ge y u with hyu | huy
        · rw [hg_Ioo y hay hyu]
          exact cappedContinuation_nonneg_of_mem_Icc ha hau hqu.le hσ hΔ hk0 hay.le hyu.le
        · rcases le_or_gt y L with hyL | hLy
          · rw [hg_Icc y huy hyL]; linarith
          · rw [hg_gt y hLy]
            exact mul_nonneg (sub_pos.mpr hqL).le
              (Real.rpow_pos_of_pos (div_pos (hL.trans hLy) hL) _).le
    have hg_pay : ∀ y ∈ Ici a, max (min y L - q) 0 ≤ g y := fun y hy ↦ by
      refine max_le ?_ (hg_nn y hy)
      rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hay
      · rw [hg_le_a a le_rfl]
        exact (by linarith [min_le_left a L] : min a L - q ≤ 0).trans (mul_nonneg hk0 ha.le)
      · rcases lt_or_ge y u with hyu | huy
        · rw [hg_Ioo y hay hyu]
          exact (by linarith [min_le_left y L] : min y L - q ≤ y - q).trans
            (sub_lt_cappedContinuation_of_smoothFit_nonpos ha haq hqu hσ hreg hk0 hfit
              hay.le hyu).le
        · rcases le_or_gt y L with hyL | hLy
          · rw [hg_Icc y huy hyL, min_eq_left hyL]
          · rw [hg_gt y hLy, min_eq_right hLy.le]
            exact le_mul_of_one_le_right (sub_pos.mpr hqL).le
              (Real.one_le_rpow ((one_le_div hL).mpr hLy.le) hl2_nn)
    have hpw := piecewise3_props (r := r) (γ := γ) (δ := δ) (σ := σ) ha hau huL (g := g)
      (contDiffOn_cappedContinuation r γ δ σ q a u k 2)
      (contDiff_id.sub contDiff_const).contDiffOn
      (contDiffOn_capTail L q (charExponentNeg r γ δ σ) hL 2)
      (fun y hy ↦ hg_Ioo y hy.1 hy.2) (fun y hy ↦ hg_Icc y hy.1.le hy.2.le) (fun y hy ↦ hg_gt y hy)
      (fun y hy ↦ (stockLoanOperator_cappedContinuation r γ δ q a u k hσ.ne' hΔ.le
        (ha.trans hy.1)).le)
      (fun y hy ↦ stockLoanOperator_affine_sub_nonpos hq (hqu.le.trans hy.1.le) hσ hreg)
      (fun y hy ↦ stockLoanOperator_capTail_le q L y hσ hΔ hL (hL.trans hy))
    have hkinks : ∀ c ∈ ({u, L} : Finset ℝ), c ∈ Ioi a → ∃ dL dR : ℝ,
        Tendsto (deriv g) (𝓝[<] c) (𝓝 dL) ∧ Tendsto (deriv g) (𝓝[>] c) (𝓝 dR) ∧ dR ≤ dL := by
      intro c hc _
      have hcc_cont := (continuousOn_deriv_of_contDiffOn
        (contDiffOn_cappedContinuation r γ δ σ q a u k 2)).1
      have htail_cont := (continuousOn_deriv_of_contDiffOn
        (contDiffOn_capTail L q (charExponentNeg r γ δ σ) hL 2)).1
      have hlin_deriv : deriv (fun y : ℝ ↦ y - q) = fun _ ↦ (1 : ℝ) := by
        ext y; exact ((hasDerivAt_id y).sub_const q).deriv
      have h1 : deriv (fun y : ℝ ↦ y - q) c = 1 := by rw [hlin_deriv]
      have hlin_cont : ContinuousAt (deriv fun y : ℝ ↦ y - q) c := by
        rw [hlin_deriv]; exact continuousAt_const
      have hR_L : Tendsto (deriv g) (𝓝[>] L) (𝓝 (charExponentNeg r γ δ σ * (L - q) / L)) := by
        rw [← deriv_capTail_at_L L q (charExponentNeg r γ δ σ) hL]
        exact tendsto_deriv_nhdsWithin_of_eqOn isOpen_Ioi self_mem_nhdsWithin
          (fun y hy ↦ hg_gt y hy) (htail_cont.continuousAt (Ioi_mem_nhds hL))
      rcases eq_or_lt_of_le huL with rfl | huL_lt
      · obtain rfl : c = u := (Finset.mem_insert.mp hc).elim id Finset.mem_singleton.mp
        exact ⟨deriv (cappedContinuation r γ δ σ q a c k) c,
          charExponentNeg r γ δ σ * (c - q) / c,
          tendsto_deriv_nhdsWithin_of_eqOn isOpen_Ioo
            (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hau)) self_mem_nhdsWithin)
            (fun y hy ↦ hg_Ioo y hy.1 hy.2) (hcc_cont.continuousAt (Ioi_mem_nhds hL)),
          hR_L, hkink_u⟩
      · have hdu : deriv (cappedContinuation r γ δ σ q a u k) u = 1 := h_if_lt huL_lt
        rcases Finset.mem_insert.mp hc with rfl | hcL
        · exact ⟨1, 1,
            by rw [← hdu]
               exact tendsto_deriv_nhdsWithin_of_eqOn isOpen_Ioo
                 (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hau)) self_mem_nhdsWithin)
                 (fun y hy ↦ hg_Ioo y hy.1 hy.2)
                   (hcc_cont.continuousAt (Ioi_mem_nhds (ha.trans hau))),
            by rw [← h1]
               exact tendsto_deriv_nhdsWithin_of_eqOn isOpen_Ioo
                 (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds huL_lt)))
                 (fun y hy ↦ hg_Icc y hy.1.le hy.2.le) hlin_cont,
            le_rfl⟩
        · obtain rfl := Finset.mem_singleton.mp hcL
          have hdiv_le : (c - q) / c ≤ 1 := div_le_one_of_le₀ (by linarith) hL.le
          have hdiv_nn : 0 ≤ (c - q) / c := div_nonneg (sub_pos.mpr hqL).le hL.le
          exact ⟨1, charExponentNeg r γ δ σ * (c - q) / c,
            by rw [← h1]
               exact tendsto_deriv_nhdsWithin_of_eqOn isOpen_Ioo
                 (inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds huL_lt)) self_mem_nhdsWithin)
                 (fun y hy ↦ hg_Icc y hy.1.le hy.2.le) hlin_cont,
            hR_L,
            by rw [mul_div_assoc]; exact (mul_le_of_le_one_left hdiv_nn hl2_le).trans hdiv_le⟩
    exact expected_discounted_stopped_le_of_piecewise_concavity hW hcont hax
      (hg_cont.mono fun y hy ↦ ha.trans_le hy) hg_nn hpw.1 hkinks hpw.2.1 hpw.2.2 hτ
      (.of_forall (cappedMarginPayoff_nonneg r γ δ σ q a L hk0 hx.le W τ))
      (ae_cappedMarginPayoff_le_stopped hW hcont hax (hg_le_a a le_rfl) hg_pay τ)

private lemma continuousOn_piecewise3 {a u : ℝ} (hau : a ≤ u) (g f₁ f₂ f₃ : ℝ → ℝ)
    (h1 : EqOn g f₁ (Iic a)) (h2 : EqOn g f₂ (Icc a u)) (h3 : EqOn g f₃ (Ici u))
    (hf₁ : ContinuousOn f₁ (Iic a)) (hf₂ : ContinuousOn f₂ (Icc a u))
    (hf₃ : ContinuousOn f₃ (Ici u)) :
    ContinuousOn g (Ioi 0) := by
  have huniv : Iic a ∪ (Icc a u ∪ Ici u) = (univ : Set ℝ) := by
    rw [Icc_union_Ici_eq_Ici hau, Iic_union_Ici]
  exact (huniv ▸ (hf₁.congr h1).union_of_isClosed
    ((hf₂.congr h2).union_of_isClosed (hf₃.congr h3) isClosed_Icc isClosed_Ici)
    isClosed_Iic (isClosed_Icc.union isClosed_Ici)).mono (subset_univ _)

private lemma continuousOn_cappedValueHigh {r γ δ σ q a L b k : ℝ}
    (ha : 0 < a) (hab : a < b) (hbL : b ≤ L) (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ) :
    ContinuousOn (cappedValueHigh r γ δ σ q a L b k) (Ioi 0) := by
  have hL : 0 < L := ha.trans (hab.trans_le hbL)
  have h3 : ContinuousOn (cappedValueHigh r γ δ σ q a L b k) (Icc b L) :=
    (continuous_id.sub continuous_const).continuousOn.congr fun _ hx ↦
      cappedValueHigh_of_mem_Icc (hab.trans_le hx.1) hx.1 hx.2
  have h4 : ContinuousOn (cappedValueHigh r γ δ σ q a L b k) (Ici L) := by
    refine ((contDiffOn_capTail L q (charExponentNeg r γ δ σ) hL 0).continuousOn.mono
      fun _ (hx : _ ∈ Ici L) ↦ hL.trans_le hx).congr fun x hx ↦ ?_
    rcases eq_or_lt_of_le hx with rfl | hLx
    · dsimp only
      rw [cappedValueHigh_of_mem_Icc (hab.trans_le hbL) hbL le_rfl, div_self hL.ne',
        Real.one_rpow, mul_one]
    · exact cappedValueHigh_of_gt (hab.trans_le (hbL.trans hLx.le)) (hbL.trans hLx.le) hLx
  refine continuousOn_piecewise3 hab.le (cappedValueHigh r γ δ σ q a L b k)
    (fun y ↦ k * y) (cappedContinuation r γ δ σ q a b k) (cappedValueHigh r γ δ σ q a L b k)
    (fun _ hx ↦ cappedValueHigh_of_le hx) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
    (continuous_const.mul continuous_id).continuousOn
    ((contDiffOn_cappedContinuation r γ δ σ q a b k 0).continuousOn.mono
      fun _ (hx : _ ∈ Icc a b) ↦ ha.trans_le hx.1)
    ((Icc_union_Ici_eq_Ici hbL) ▸ h3.union_of_isClosed h4 isClosed_Icc isClosed_Ici)
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rw [cappedValueHigh_of_le le_rfl, cappedContinuation_at_a r γ δ q k ha hab hσ hΔ]
  · rcases eq_or_lt_of_le hx.2 with rfl | hxb
    · rw [cappedValueHigh_of_mem_Icc hax le_rfl hbL, cappedContinuation_at_u r γ δ q k ha hab hσ hΔ]
    · exact cappedValueHigh_of_mem_Ioo hax hxb

private lemma continuousOn_cappedValueLow {r γ δ σ q a L k : ℝ}
    (ha : 0 < a) (haL : a < L) (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ) :
    ContinuousOn (cappedValueLow r γ δ σ q a L k) (Ioi 0) := by
  have hL : 0 < L := ha.trans haL
  refine continuousOn_piecewise3 haL.le (cappedValueLow r γ δ σ q a L k)
    (fun y ↦ k * y) (cappedContinuation r γ δ σ q a L k)
    (fun y ↦ (L - q) * (y / L) ^ charExponentNeg r γ δ σ)
    (fun _ hx ↦ cappedValueLow_of_le hx) (fun x hx ↦ ?_)
    (fun _ hx ↦ cappedValueLow_of_ge (haL.trans_le hx) hx)
    (continuous_const.mul continuous_id).continuousOn
    ((contDiffOn_cappedContinuation r γ δ σ q a L k 0).continuousOn.mono
      fun _ (hx : _ ∈ Icc a L) ↦ ha.trans_le hx.1)
    ((contDiffOn_capTail L q (charExponentNeg r γ δ σ) hL 0).continuousOn.mono
      fun _ (hx : _ ∈ Ici L) ↦ hL.trans_le hx)
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rw [cappedValueLow_of_le le_rfl, cappedContinuation_at_a r γ δ q k ha haL hσ hΔ]
  · rcases eq_or_lt_of_le hx.2 with rfl | hxL
    · rw [cappedValueLow_of_ge hax le_rfl, div_self hL.ne', Real.one_rpow, mul_one,
        cappedContinuation_at_u r γ δ q k ha haL hσ hΔ]
    · exact cappedValueLow_of_mem_Ioo hax hxL

private lemma stockLoanValue_eq_of_upper_and_attained {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {r γ δ σ q a L k x v : ℝ} {τ_opt : Ω → WithTop ℝ≥0}
    (hst : IsStoppingTime ℱ τ_opt)
    (hup : ∀ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ →
      ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ ω ∂P ≤ v)
    (hatt : ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ_opt ω ∂P = v) :
    cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x = v ∧
    cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x =
      ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ_opt ω ∂P := by
  have hbdd : BddAbove {u : ℝ | ∃ τ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ τ ∧
      u = ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ ω ∂P} :=
    ⟨v, fun _ ⟨_, hτ, hv⟩ ↦ hv ▸ hup _ hτ⟩
  have hval : cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x = v := by
    rw [cappedMarginStockLoanValue_def]
    exact le_antisymm (csSup_le ⟨_, ⟨_, hst, rfl⟩⟩ fun _ ⟨_, hτ, hv⟩ ↦ hv ▸ hup _ hτ)
      (hatt ▸ le_csSup hbdd ⟨_, hst, rfl⟩)
  exact ⟨hval, hval.trans hatt.symm⟩

/-- Superharmonic verification upper bound for `cappedValueHigh` (`\label{solution11}`) when
`L ≥ b` and `r ≤ γ`: for every stopping time `τ`, `E[cappedMarginPayoff τ] ≤ cappedValueHigh x`. -/
theorem cappedValueHigh_upper_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a L b k : ℝ} (ha : 0 < a) (haq : a < q) (hqb : q < b) (hbL : b ≤ L)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hrγ : r ≤ γ) (hk0 : 0 ≤ k)
    (hfit : cappedSmoothFitPoly r γ δ σ q a k (b / a) = 0)
    {x : ℝ} (hx : 0 < x) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ ω ∂P ≤
      cappedValueHigh r γ δ σ q a L b k x := by
  have hab : a < b := haq.trans hqb
  have hb : 0 < b := ha.trans hab
  have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
  have hdb : deriv (cappedContinuation r γ δ σ q a b k) b = 1 :=
    (deriv_cappedContinuation_at_b_eq_one_iff r γ δ q k ha hab hσ hΔ).mpr hfit
  have hkink : charExponentNeg r γ δ σ * (b - q) / b ≤
      deriv (cappedContinuation r γ δ σ q a b k) b := by
    rw [hdb, mul_div_assoc]
    exact (mul_le_of_le_one_left (div_nonneg (sub_pos.mpr hqb).le hb.le)
      (charExponentNeg_le_one hσ hreg)).trans (div_le_one_of_le₀ (by linarith) hb.le)
  exact cappedValue_upper_bound_aux hW hcont ha haq hqb hbL hσ hreg hrγ hk0 hfit.le hkink
    (fun _ ↦ hdb) (continuousOn_cappedValueHigh ha hab hbL hσ hΔ)
    (fun _ hy ↦ cappedValueHigh_of_le hy)
    (fun _ hay hyb ↦ cappedValueHigh_of_mem_Ioo hay hyb)
    (fun _ hby hyL ↦ cappedValueHigh_of_mem_Icc (hab.trans_le hby) hby hyL)
    (fun _ hLy ↦ cappedValueHigh_of_gt (hab.trans (hbL.trans_lt hLy)) (hbL.trans hLy.le) hLy)
    hx hτ

/-- Exact attainment of `cappedValueHigh` (`\label{solution11}`) by `bandExerciseTime` when
`L ≥ b`. -/
theorem cappedValueHigh_attained {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a L b k : ℝ} (ha : 0 < a) (haq : a < q) (hqb : q < b) (hbL : b ≤ L)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (x : ℝ) :
    ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W (bandExerciseTime x r γ δ σ b L W) ω ∂P =
      cappedValueHigh r γ δ σ q a L b k x := by
  rw [integral_cappedMarginPayoff_bandExerciseTime hW hcont ha haq hqb hbL hσ hreg,
    cappedValueHigh_def]

/-- Optimality of `bandExerciseTime` and identification `cappedMarginStockLoanValue =
cappedValueHigh` (`\label{solution11}`) when `L ≥ b` and `r ≤ γ`. -/
theorem cappedValueHigh_eq_stockLoanValue {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a L b k : ℝ} (ha : 0 < a) (haq : a < q) (hqb : q < b) (hbL : b ≤ L)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hrγ : r ≤ γ) (hk0 : 0 ≤ k)
    (hfit : cappedSmoothFitPoly r γ δ σ q a k (b / a) = 0)
    {x : ℝ} (hx : 0 < x) :
    cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x =
      cappedValueHigh r γ δ σ q a L b k x ∧
    cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x =
      ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W (bandExerciseTime x r γ δ σ b L W) ω ∂P :=
  stockLoanValue_eq_of_upper_and_attained
    (isStoppingTime_bandExerciseTime hW.adapted hcont x r γ δ σ b L)
    (fun _ hτ ↦ cappedValueHigh_upper_bound hW hcont ha haq hqb hbL hσ hreg hrγ hk0 hfit hx hτ)
    (cappedValueHigh_attained hW hcont ha haq hqb hbL hσ hreg x)

/-- Superharmonic verification upper bound for `cappedValueLow` (`\label{solution12}`) under the
non-domination margin condition `k * a * (L / a) ^ λ₂ ≤ L - q` and `r ≤ γ`. -/
theorem cappedValueLow_upper_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a L k : ℝ} (ha : 0 < a) (haq : a < q) (hqL : q < L)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hrγ : r ≤ γ) (hk0 : 0 ≤ k)
    (hfit : cappedSmoothFitPoly r γ δ σ q a k (L / a) ≤ 0)
    (hno_dom : k * a * (L / a) ^ charExponentNeg r γ δ σ ≤ L - q)
    {x : ℝ} (hx : 0 < x) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ ω ∂P ≤
      cappedValueLow r γ δ σ q a L k x := by
  have haL : a < L := haq.trans hqL
  have hL : 0 < L := ha.trans haL
  have hΔ : 0 < discriminant r γ δ σ := discriminant_pos hσ hreg
  have hkink := cappedContinuation_kink_le_of_margin_cond ha haL hσ hΔ hno_dom
  exact cappedValue_upper_bound_aux hW hcont ha haq hqL le_rfl hσ hreg hrγ hk0 hfit hkink
    (fun h ↦ absurd h (lt_irrefl L)) (continuousOn_cappedValueLow ha haL hσ hΔ)
    (fun _ hy ↦ cappedValueLow_of_le hy)
    (fun _ hay hyL ↦ cappedValueLow_of_mem_Ioo hay hyL)
    (fun y hLy hyL' ↦ by
      obtain rfl := le_antisymm hyL' hLy
      rw [cappedValueLow_of_ge haL le_rfl, div_self hL.ne', Real.one_rpow, mul_one])
    (fun _ hLy ↦ cappedValueLow_of_ge (haL.trans hLy) hLy.le)
    hx hτ

/-- Exact attainment of `cappedValueLow` (`\label{solution12}`) by
`bandExerciseTime x r γ δ σ L L W` for `q < L`. -/
theorem cappedValueLow_attained {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a L k : ℝ} (ha : 0 < a) (haq : a < q) (hqL : q < L)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (x : ℝ) :
    ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W (bandExerciseTime x r γ δ σ L L W) ω ∂P =
      cappedValueLow r γ δ σ q a L k x := by
  have hL : 0 < L := (ha.trans haq).trans hqL
  rw [integral_cappedMarginPayoff_bandExerciseTime hW hcont ha haq hqL le_rfl hσ hreg]
  rcases le_or_gt x a with hxa | hax
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hxa).elim, cappedValueLow_of_le hxa]
  · rw [ite_eq_right_iff.mpr fun hle ↦ (hax.not_ge hle).elim]
    rcases lt_or_ge x L with hxL | hLx
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hxL).elim, cappedValueLow_of_mem_Ioo hax hxL]
    · rcases eq_or_lt_of_le hLx with rfl | hLx_gt
      · rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl _ h).elim,
          ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim,
          cappedValueLow_of_ge hax le_rfl, div_self hL.ne', Real.one_rpow, mul_one]
      · rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hLx_gt.le h).elim,
          ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hLx_gt h).elim,
          cappedValueLow_of_ge hax hLx]

/-- Optimality of `bandExerciseTime x r γ δ σ L L W` and identification
`cappedMarginStockLoanValue = cappedValueLow` (`\label{solution12}`) under the sharp
non-domination margin condition. -/
theorem cappedValueLow_eq_stockLoanValue_of_margin_cond {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω))
    {r γ δ σ q a L k : ℝ} (ha : 0 < a) (haq : a < q) (hqL : q < L)
    (hσ : 0 < σ) (hreg : 0 < δ ∧ 0 ≤ γ - r + δ ∨ δ = 0 ∧ σ ^ 2 / 2 < γ - r)
    (hrγ : r ≤ γ) (hk0 : 0 ≤ k)
    (hfit : cappedSmoothFitPoly r γ δ σ q a k (L / a) ≤ 0)
    (hno_dom : k * a * (L / a) ^ charExponentNeg r γ δ σ ≤ L - q)
    {x : ℝ} (hx : 0 < x) :
    cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x =
      cappedValueLow r γ δ σ q a L k x ∧
    cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x =
      ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W (bandExerciseTime x r γ δ σ L L W) ω ∂P :=
  stockLoanValue_eq_of_upper_and_attained
    (isStoppingTime_bandExerciseTime hW.adapted hcont x r γ δ σ L L)
    (fun _ hτ ↦ cappedValueLow_upper_bound hW hcont ha haq hqL hσ hreg hrγ hk0 hfit hno_dom hx hτ)
    (cappedValueLow_attained hW hcont ha haq hqL hσ hreg x)

end CappedVerificationAndAttainment

section Section5Disproofs

/-- Inconsistency of the `C¹[(0, ∞) \ {a, min b L}]` regularity hypothesis of literal
Theorem 5.1(1) (`\label{wuweiming4}`) with the exercise condition `g(x) = min x L - q` for `x ≥ b`
(`\label{equivalent31}`) when `b < L`. -/
theorem thm_5_1_part1_regularity_inconsistent {a b L q : ℝ} (hL : 0 < L) (haL : a ≠ L)
    (hbL : b < L) {g : ℝ → ℝ} (hge : ∀ x ≥ b, g x = min x L - q) :
    ¬ DifferentiableAt ℝ g L ∧ ¬ ContDiffOn ℝ 1 g (Ioi 0 \ {a, min b L}) := by
  have hnot : ¬ DifferentiableAt ℝ g L := by
    intro hg
    have hd_right : HasDerivWithinAt g 0 (Ioi L) L :=
      (hasDerivAt_const L (L - q)).hasDerivWithinAt.congr
        (fun x hx ↦ by rw [hge x (hbL.le.trans hx.le), min_eq_right hx.le])
        (by rw [hge L hbL.le, min_self])
    have hd_left : HasDerivWithinAt g 1 (Iio L) L := by
      have hev : g =ᶠ[𝓝[<] L] fun x : ℝ ↦ x - q := by
        filter_upwards [inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hbL))
          self_mem_nhdsWithin] with x hx
        rw [hge x hx.1.le, min_eq_left hx.2.le]
      exact (((hasDerivAt_id L).sub_const q).hasDerivWithinAt.congr_of_eventuallyEq hev
        (by rw [hge L hbL.le, min_self]; simp))
    have h0 : deriv g L = 0 :=
      (hg.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi L)).symm.trans
        (hd_right.derivWithin (uniqueDiffWithinAt_Ioi L))
    have h1 : deriv g L = 1 :=
      (hg.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio L)).symm.trans
        (hd_left.derivWithin (uniqueDiffWithinAt_Iio L))
    linarith
  refine ⟨hnot, fun hc ↦ hnot ?_⟩
  have hmem : L ∈ Ioi 0 \ ({a, min b L} : Set ℝ) := by
    refine ⟨hL, ?_⟩
    rw [mem_insert_iff, mem_singleton_iff, min_eq_left hbL.le, not_or]
    exact ⟨haL.symm, hbL.ne'⟩
  have hopen : IsOpen (Ioi 0 \ ({a, min b L} : Set ℝ)) :=
    isOpen_Ioi.sdiff (by simp : IsClosed ({a, min b L} : Set ℝ))
  exact (hc.contDiffAt (hopen.mem_nhds hmem)).differentiableAt one_ne_zero

private lemma sq_rpow_half {n : ℝ} (hn : 0 ≤ n) : (n ^ 2 : ℝ) ^ (1 / 2 : ℝ) = n := by
  calc (n ^ 2 : ℝ) ^ (1 / 2 : ℝ)
      = (n ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by norm_cast
    _ = n ^ ((2 : ℝ) * (1 / 2 : ℝ)) := (Real.rpow_mul hn 2 (1 / 2)).symm
    _ = n := by norm_num

private lemma concrete_exponents :
    driftParam (1 / 2) (5 / 2) 1 2 = -(5 / 2) ∧
    discriminant (1 / 2) (5 / 2) 1 2 = 9 / 4 ∧
    charExponentPos (1 / 2) (5 / 2) 1 2 = 2 ∧
    charExponentNeg (1 / 2) (5 / 2) 1 2 = 1 / 2 ∧
    (1 / 2 : ℝ) ≤ marginBoundFun (1 / 2) (5 / 2) 1 2 15 4 (15 / 4) := by
  have hmu : driftParam (1 / 2) (5 / 2) 1 2 = -(5 / 2) := by rw [driftParam_def]; norm_num
  have hΔ : discriminant (1 / 2) (5 / 2) 1 2 = 9 / 4 := by
    rw [discriminant_def, hmu, lambdaParam_def]; norm_num
  have hsqrt : Real.sqrt (discriminant (1 / 2) (5 / 2) 1 2) = 3 / 2 := by
    rw [hΔ, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hl1 : charExponentPos (1 / 2) (5 / 2) 1 2 = 2 := by
    rw [charExponentPos_def, hmu, hsqrt]; norm_num
  have hl2 : charExponentNeg (1 / 2) (5 / 2) 1 2 = 1 / 2 := by
    rw [charExponentNeg_def, hmu, hsqrt]; norm_num
  have hmb : (1 / 2 : ℝ) ≤ marginBoundFun (1 / 2) (5 / 2) 1 2 15 4 (15 / 4) := by
    rw [marginBoundFun_def]; dsimp only
    rw [hl1, hl2]
    have hpos : (0 : ℝ) < 15 / 4 := by norm_num
    have h1 : (15 / 4 : ℝ) ^ (1 - 1 / 2 : ℝ) =
        (15 / 4 : ℝ) * (15 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [show (1 - 1 / 2 : ℝ) = 1 + -(1 / 2 : ℝ) by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [h1]
    have hfac : (2 + 1 - 1 / 2 : ℝ) / 2 * ((15 / 4 : ℝ) * (15 / 4 : ℝ) ^ (-(1 / 2 : ℝ))) -
        (15 / 4 : ℝ) * ((2 - 1 - 1 / 2 : ℝ) / (2 - 1)) * (15 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) =
        (45 / 16 : ℝ) * (15 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    rw [hfac]
    have hle2 : (15 / 4 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
      (Real.rpow_le_rpow hpos.le (by norm_num) (by norm_num)).trans_eq (sq_rpow_half (by norm_num))
    have hge_half : (1 / 2 : ℝ) ≤ (15 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hpos.le]
      exact (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hpos _) hle2).trans_eq (by norm_num)
    linarith
  exact ⟨hmu, hΔ, hl1, hl2, hmb⟩

private lemma concrete_poly_at_sq {u : ℝ} (hu : 0 < u) :
    cappedSmoothFitPoly (1 / 2) (5 / 2) 1 2 15 4 (1 / 2) (u ^ 2) =
      u * (u ^ 5 - (3 / 4) * u ^ 4 - (15 / 2) * u ^ 3 + (1 / 2) * u ^ 2 + 15 / 8) := by
  obtain ⟨_, _, hl1, hl2, _⟩ := concrete_exponents
  rw [cappedSmoothFitPoly_def, smoothFitPoly_def]; dsimp only
  rw [hl1, hl2]
  have hu2 : 0 < u ^ 2 := sq_pos_of_pos hu
  have hp3 : (u ^ 2 : ℝ) ^ (2 + 1 : ℝ) = u ^ 6 := by
    rw [show (2 + 1 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
  have hp2 : (u ^ 2 : ℝ) ^ (2 : ℝ) = u ^ 4 := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
  have hp32 : (u ^ 2 : ℝ) ^ (1 / 2 + 1 : ℝ) = u ^ 3 := by
    rw [Real.rpow_add hu2, Real.rpow_one, sq_rpow_half hu.le]; ring
  have hp12 : (u ^ 2 : ℝ) ^ (1 / 2 : ℝ) = u := sq_rpow_half hu.le
  have hp52 : (u ^ 2 : ℝ) ^ (2 + 1 / 2 : ℝ) = u ^ 5 := by
    rw [Real.rpow_add hu2, hp2, hp12]; ring
  rw [hp3, hp2, hp32, hp12, hp52]; ring

private lemma convexOn_Ici_sep {f : ℝ → ℝ} {c x y : ℝ}
    (hconv : ConvexOn ℝ (Ici c) f) (hcx : c < x) (hcy : c < y) (hfc : f c < 0)
    (hfx : f x ≤ 0) (hfy : 0 ≤ f y) (hne : f x < 0 ∨ 0 < f y) : x < y := by
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hyx
  · rcases hne with h | h <;> linarith
  · let t₁ : ℝ := (x - y) / (x - c)
    let t₂ : ℝ := (y - c) / (x - c)
    have ht1 : 0 < t₁ := div_pos (sub_pos.mpr hyx) (sub_pos.mpr hcx)
    have ht2 : 0 < t₂ := div_pos (sub_pos.mpr hcy) (sub_pos.mpr hcx)
    have hsum : t₁ + t₂ = 1 := by
      dsimp [t₁, t₂]; rw [← add_div, sub_add_sub_cancel, div_self (sub_ne_zero.mpr hcx.ne')]
    have hpt : t₁ * c + t₂ * x = y := by
      dsimp [t₁, t₂]
      have hne0 : x - c ≠ 0 := sub_ne_zero.mpr hcx.ne'
      calc (x - y) / (x - c) * c + (y - c) / (x - c) * x
          = ((x - y) * c + (y - c) * x) / (x - c) := by ring
        _ = y * (x - c) / (x - c) := by ring
        _ = y := mul_div_cancel_right₀ y hne0
    have hineq := hconv.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hcx.le) ht1.le ht2.le hsum
    simp only [smul_eq_mul, hpt] at hineq
    rcases hne with h | h
    · linarith [mul_neg_of_pos_of_neg ht1 hfc, mul_neg_of_pos_of_neg ht2 h, mul_nonneg ht1.le hfy]
    · linarith [mul_neg_of_pos_of_neg ht1 hfc, mul_nonpos_of_nonneg_of_nonpos ht2.le hfx]

private lemma concrete_barrier_bounds :
    let b := cappedOptimalBarrier (1 / 2) (5 / 2) 1 2 15 4 (1 / 2)
    36 < b ∧ b < 64 := by
  obtain ⟨_, _, _, _, hmb⟩ := concrete_exponents
  obtain ⟨hqb, hroot⟩ := cappedOptimalBarrier_spec (r := 1 / 2) (γ := 5 / 2) (δ := 1) (σ := 2)
    (q := 15) (a := 4) (k := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) hmb
  set b := cappedOptimalBarrier (1 / 2) (5 / 2) 1 2 15 4 (1 / 2)
  have hconv := cappedSmoothFitPolyScaled_convexOn (r := 1 / 2) (γ := 5 / 2) (δ := 1) (σ := 2)
    (q := 15) (a := 4) (k := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) hmb
  have hneg_qa := cappedSmoothFitPolyScaled_at_div_neg (r := 1 / 2) (γ := 5 / 2) (δ := 1)
    (σ := 2) (q := 15) (a := 4) (k := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num)
  have hb_s : cappedSmoothFitPolyScaled (1 / 2) (5 / 2) 1 2 15 4 (1 / 2) (b / 4) = 0 := by
    rw [cappedSmoothFitPolyScaled_def, hroot, mul_zero]
  have h9_s : cappedSmoothFitPolyScaled (1 / 2) (5 / 2) 1 2 15 4 (1 / 2) 9 < 0 := by
    rw [cappedSmoothFitPolyScaled_def, show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num,
      concrete_poly_at_sq (by norm_num)]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
  have h16_s : 0 < cappedSmoothFitPolyScaled (1 / 2) (5 / 2) 1 2 15 4 (1 / 2) 16 := by
    rw [cappedSmoothFitPolyScaled_def, show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num,
      concrete_poly_at_sq (by norm_num)]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
  have h9_lt := convexOn_Ici_sep hconv (by norm_num) (div_lt_div_of_pos_right hqb (by norm_num))
    hneg_qa h9_s.le hb_s.ge (Or.inl h9_s)
  have h_lt16 := convexOn_Ici_sep hconv (div_lt_div_of_pos_right hqb (by norm_num)) (by norm_num)
    hneg_qa hb_s.le h16_s.le (Or.inr h16_s)
  exact ⟨by linarith, by linarith⟩

private lemma integral_cappedMarginPayoff_of_zero_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω)) {r γ δ σ q a L k x : ℝ} (hax : a < x)
    {τ : Ω → WithTop ℝ≥0}
    (hτ0 : ∀ ω, discountedStockPrice x r γ δ σ W 0 ω = x → τ ω = ((0 : ℝ≥0) : WithTop ℝ≥0)) :
    ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ ω ∂P = max (min x L - q) 0 := by
  have hae : cappedMarginPayoff r γ δ σ q a L k x W τ =ᵐ[P] fun _ ↦ max (min x L - q) 0 := by
    filter_upwards [hW.toIsPreBrownianReal.ae_geometricBrownianMotion_zero x (r - γ - δ) σ]
      with ω hS0
    have hS0' : discountedStockPrice x r γ δ σ W 0 ω = x := by rw [discountedStockPrice_apply, hS0]
    have hτa_pos := zero_lt_lowerTerminationTime
      (continuous_discountedStockPrice x r γ δ σ hcont ω) hS0' hax
    have h0 : τ ω = ((0 : ℝ≥0) : WithTop ℝ≥0) := hτ0 ω hS0'
    rw [cappedMarginPayoff_of_lt (h0.symm ▸ hτa_pos), h0, WithTop.untopD_coe, NNReal.coe_zero,
      mul_zero, Real.exp_zero, one_mul, hS0']
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, probReal_univ, one_mul]

private lemma le_cappedMarginStockLoanValue {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) [IsProbabilityMeasure P]
    (hcont : ∀ ω, Continuous (W · ω)) (r γ σ a L : ℝ) {δ q k x : ℝ}
    (hq : 0 < q) (hδ : 0 ≤ δ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hx : 0 ≤ x)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W τ ω ∂P ≤
      cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x := by
  rw [cappedMarginStockLoanValue_def]
  exact le_csSup (bddAbove_cappedMarginStockLoanValue_set hW hcont r γ σ a L hq hδ hk0 hk1 hx)
    ⟨τ, hτ, rfl⟩

private lemma stockLoanOperator_cappedContinuation_of_eqOn {f : ℝ → ℝ}
    {r γ δ σ q a u k y : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hΔ : 0 < discriminant r γ δ σ)
    (hay : a < y) (hyu : y < u)
    (hEq : EqOn f (cappedContinuation r γ δ σ q a u k) (Ioo a u)) :
    stockLoanOperator r γ δ σ f y = 0 := by
  have hev : f =ᶠ[𝓝 y] cappedContinuation r γ δ σ q a u k :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hay, hyu⟩) fun _ hz ↦ hEq hz
  have hev_d : deriv f =ᶠ[𝓝 y] deriv (cappedContinuation r γ δ σ q a u k) :=
    eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hay, hyu⟩) fun _ hz ↦
      Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioo.mem_nhds hz) fun _ hw ↦ hEq hw)
  rw [stockLoanOperator_apply, hev.eq_of_nhds, hev.deriv_eq, hev_d.deriv_eq,
    ← stockLoanOperator_apply]
  exact stockLoanOperator_cappedContinuation r γ δ q a u k hσ.ne' hΔ.le (ha.trans hay)

private lemma concrete_base_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      Nontrivial Ω ∧ IsBrownianReal W P ∧ IsFilteredPreBrownianReal ℱ W P ∧
      (∀ ω, W 0 ω = 0 ∧ Continuous (W · ω)) ∧
      (1 / 2 : ℝ) ≤ marginBoundFun (1 / 2) (5 / 2) 1 2 15 4 (15 / 4) ∧
      36 < cappedOptimalBarrier (1 / 2) (5 / 2) 1 2 15 4 (1 / 2) ∧
      cappedOptimalBarrier (1 / 2) (5 / 2) 1 2 15 4 (1 / 2) < 64 ∧
      (∀ u : ℝ, 1 < u →
        ∫ ω, cappedMarginPayoff (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2) (4 * u ^ 2) W
          (fun _ ↦ ⊤) ω ∂P = 2 * u ∧
        2 * u ≤ cappedMarginStockLoanValue ℱ P W (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2) (4 * u ^ 2)) ∧
      (let b := cappedOptimalBarrier (1 / 2) (5 / 2) 1 2 15 4 (1 / 2)
       ∫ ω, cappedMarginPayoff (1 / 2) (5 / 2) 1 2 15 4 400 (1 / 2) 1600 W
         (fun ω ↦ min (upperExerciseTime 1600 (1 / 2) (5 / 2) 1 2 b W ω)
           (upperExerciseTime 1600 (1 / 2) (5 / 2) 1 2 400 W ω)) ω ∂P = 385 ∧
       770 ≤ cappedMarginStockLoanValue ℱ P W (1 / 2) (5 / 2) 1 2 15 4 400 (1 / 2) 1600) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) :=
    ⟨⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun g : ℕ → C(unitInterval, ℝ) ↦ g 0 0) h)⟩⟩
  obtain ⟨_, _, _, hl2, hmb⟩ := concrete_exponents
  obtain ⟨hb_gt, hb_lt⟩ := concrete_barrier_bounds
  set b := cappedOptimalBarrier (1 / 2) (5 / 2) 1 2 15 4 (1 / 2)
  have hlow : ∀ u : ℝ, 1 < u →
      ∫ ω, cappedMarginPayoff (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2) (4 * u ^ 2)
        gluedWienerProcess (fun _ ↦ ⊤) ω ∂stdWienerInfinitePi = 2 * u ∧
      2 * u ≤ cappedMarginStockLoanValue ℱ stdWienerInfinitePi gluedWienerProcess
        (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2) (4 * u ^ 2) := fun u hu ↦ by
    have h4u : (4 : ℝ) < 4 * u ^ 2 := by nlinarith
    have htop : ∫ ω, cappedMarginPayoff (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2) (4 * u ^ 2)
        gluedWienerProcess (fun _ ↦ ⊤) ω ∂stdWienerInfinitePi = 2 * u := by
      rw [integral_cappedMarginPayoff_top hW continuous_gluedWienerProcess (by norm_num) h4u
        (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩), hl2,
        show 4 * u ^ 2 / 4 = u ^ 2 by ring, sq_rpow_half (by positivity)]
      ring
    have hle := le_cappedMarginStockLoanValue hW continuous_gluedWienerProcess
      (1 / 2) (5 / 2) 2 4 16 (δ := 1) (q := 15) (k := 1 / 2) (x := 4 * u ^ 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)
      (τ := fun _ ↦ ⊤) (fun _ ↦ by simp)
    exact ⟨htop, htop ▸ hle⟩
  have hτmin_int : ∫ ω, cappedMarginPayoff (1 / 2) (5 / 2) 1 2 15 4 400 (1 / 2) 1600
      gluedWienerProcess (fun ω ↦
        min (upperExerciseTime 1600 (1 / 2) (5 / 2) 1 2 b gluedWienerProcess ω)
          (upperExerciseTime 1600 (1 / 2) (5 / 2) 1 2 400 gluedWienerProcess ω))
      ω ∂stdWienerInfinitePi = 385 := by
    have h0 : ∀ ω, discountedStockPrice 1600 (1 / 2) (5 / 2) 1 2 gluedWienerProcess 0 ω = 1600 →
        min (upperExerciseTime 1600 (1 / 2) (5 / 2) 1 2 b gluedWienerProcess ω)
          (upperExerciseTime 1600 (1 / 2) (5 / 2) 1 2 400 gluedWienerProcess ω) =
          ((0 : ℝ≥0) : WithTop ℝ≥0) := fun ω hS0 ↦ by
      have hb0 : upperExerciseTime 1600 (1 / 2) (5 / 2) 1 2 b gluedWienerProcess ω =
          ((0 : ℝ≥0) : WithTop ℝ≥0) := by
        rw [upperExerciseTime_apply]
        exact le_antisymm
          (hittingAfter_le_of_mem le_rfl (by rw [hS0]; exact mem_Ici.mpr (by linarith))) bot_le
      have hL0 : upperExerciseTime 1600 (1 / 2) (5 / 2) 1 2 400 gluedWienerProcess ω =
          ((0 : ℝ≥0) : WithTop ℝ≥0) := by
        rw [upperExerciseTime_apply]
        exact le_antisymm
          (hittingAfter_le_of_mem le_rfl (by rw [hS0]; exact mem_Ici.mpr (by norm_num))) bot_le
      rw [hb0, hL0, min_self]
    rw [integral_cappedMarginPayoff_of_zero_ae hW continuous_gluedWienerProcess (by norm_num) h0]
    norm_num
  have hdown_int : ∫ ω, cappedMarginPayoff (1 / 2) (5 / 2) 1 2 15 4 400 (1 / 2) 1600
      gluedWienerProcess (downwardExerciseTime 1600 (1 / 2) (5 / 2) 1 2 400 gluedWienerProcess)
      ω ∂stdWienerInfinitePi = 770 := by
    rw [integral_cappedMarginPayoff_downwardExerciseTime hW continuous_gluedWienerProcess
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num⟩), hl2, show (1600 / 400 : ℝ) = 2 ^ 2 by norm_num,
      sq_rpow_half (by norm_num)]
    norm_num
  have hval_ge : 770 ≤ cappedMarginStockLoanValue ℱ stdWienerInfinitePi gluedWienerProcess
      (1 / 2) (5 / 2) 1 2 15 4 400 (1 / 2) 1600 :=
    hdown_int ▸ le_cappedMarginStockLoanValue hW continuous_gluedWienerProcess
      (1 / 2) (5 / 2) 2 4 400 (δ := 1) (q := 15) (k := 1 / 2) (x := 1600)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (isStoppingTime_downwardExerciseTime hW.adapted continuous_gluedWienerProcess _ _ _ _ _ _)
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ,
    gluedWienerProcess, hnt, isBrownianReal_gluedWienerProcess, hW,
    fun ω ↦ ⟨gluedWienerProcess_zero ω, continuous_gluedWienerProcess ω⟩,
    hmb, hb_gt, hb_lt, hlow, ⟨hτmin_int, hval_ge⟩⟩

/-- Case-2 standard-axiom disproof of literal Theorem 5.1(1) (`\label{wuweiming4}`,
`\label{equivalent31}`): even when `L` is excluded from the smoothness locus, `cappedValueHighAlt`
satisfies all equations of `\label{equivalent31}` with `b < L` yet is strictly smaller than
`cappedMarginStockLoanValue` (and `min τ_b τ_L` is strictly suboptimal) when `r < γ` and
`x > L`. -/
theorem thm_5_1_part1_disproof :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (r γ δ σ q a L b k x : ℝ) (f : ℝ → ℝ),
      Nontrivial Ω ∧ IsBrownianReal W P ∧ IsFilteredPreBrownianReal ℱ W P ∧
      (∀ ω, W 0 ω = 0 ∧ Continuous (W · ω)) ∧
      0 < r ∧ r < γ ∧ 0 < δ ∧ 0 ≤ γ - r + δ ∧ 0 < σ ∧
      0 < a ∧ a < q ∧ q < L ∧ 0 ≤ k ∧ k < 1 ∧ k ≤ marginBoundFun r γ δ σ q a (q / a) ∧
      b = cappedOptimalBarrier r γ δ σ q a k ∧ q < b ∧ b < L ∧ 0 < x ∧
      ContinuousOn f (Ioi 0) ∧
      ContDiffOn ℝ 1 f (Ioi 0 \ {a, b, L}) ∧
      ContDiffOn ℝ 2 f (Ioi 0 \ {a, b, L}) ∧
      (∀ y ≥ b, f y = min y L - q) ∧
      (∀ y ∈ Ioo a b, stockLoanOperator r γ δ σ f y = 0) ∧
      (∀ y ≤ a, f y = k * y) ∧
      f b = b - q ∧
      deriv (cappedContinuation r γ δ σ q a b k) b = 1 ∧
      f a = k * a ∧
      f x < cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x ∧
      ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W
        (fun ω ↦ min (upperExerciseTime x r γ δ σ b W ω)
          (upperExerciseTime x r γ δ σ L W ω)) ω ∂P <
        cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x := by
  obtain ⟨Ω, mΩ, P, _, ℱ, W, hnt, hB, hW, hcont, hmb, hb_gt, hb_lt, _, hτmin_int, hval_ge⟩ :=
    concrete_base_witness
  set b := cappedOptimalBarrier (1 / 2) (5 / 2) 1 2 15 4 (1 / 2)
  have hspec := cappedOptimalBarrier_spec (r := 1 / 2) (γ := 5 / 2) (δ := 1) (σ := 2)
    (q := 15) (a := 4) (k := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (by norm_num) hmb
  have hΔ : 0 < discriminant (1 / 2) (5 / 2) 1 2 :=
    discriminant_pos (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
  let f := cappedValueHighAlt (1 / 2) (5 / 2) 1 2 15 4 400 b (1 / 2)
  have hf_cont : ContinuousOn f (Ioi 0) := by
    refine continuousOn_piecewise3 (by linarith) f
      (fun y ↦ (1 / 2) * y) (cappedContinuation (1 / 2) (5 / 2) 1 2 15 4 b (1 / 2))
      (fun y ↦ min y 400 - 15)
      (fun _ hy ↦ cappedValueHighAlt_of_le hy)
      (fun y hy ↦ ?_)
      (fun _ hy ↦ cappedValueHighAlt_of_ge (by linarith [mem_Ici.mp hy]) hy)
      (continuous_const.mul continuous_id).continuousOn
      ((contDiffOn_cappedContinuation (1 / 2) (5 / 2) 1 2 15 4 b (1 / 2) 0).continuousOn.mono
        fun _ hy ↦ lt_of_lt_of_le (by norm_num) hy.1)
      ((continuous_id.min continuous_const).sub continuous_const).continuousOn
    dsimp only [f]
    rcases eq_or_lt_of_le hy.1 with h4y | hay
    · rw [← h4y, cappedValueHighAlt_of_le le_rfl,
        cappedContinuation_at_a (1 / 2) (5 / 2) 1 15 (1 / 2) (by norm_num) (by linarith)
          (by norm_num) hΔ]
    · rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · rw [cappedValueHighAlt_of_ge hay le_rfl, min_eq_left (by linarith),
          cappedContinuation_at_u (1 / 2) (5 / 2) 1 15 (1 / 2) (by norm_num) (by linarith)
            (by norm_num) hΔ]
      · exact cappedValueHighAlt_of_mem_Ioo hay hyb
  have hf_c2 : ContDiffOn ℝ 2 f (Ioi 0 \ {4, b, 400}) := by
    refine contDiffOn_of_locally_contDiffOn fun y hy ↦ ?_
    rcases lt_or_gt_of_ne (fun h ↦ hy.2 (Or.inl h)) with hy_lt | hy_gt
    · exact ⟨Iio 4, isOpen_Iio, hy_lt, (contDiffOn_const.mul contDiffOn_id).congr fun _ hz ↦
        cappedValueHighAlt_of_le hz.2.le⟩
    · rcases lt_or_gt_of_ne (fun h ↦ hy.2 (Or.inr (Or.inl h))) with hyb_lt | hyb_gt
      · refine ⟨Ioo 4 b, isOpen_Ioo, ⟨hy_gt, hyb_lt⟩, ?_⟩
        have hsub : (Ioi 0 \ ({4, b, 400} : Set ℝ)) ∩ Ioo 4 b ⊆ Ioi 0 := fun _ hz ↦ hz.1.1
        exact ((contDiffOn_cappedContinuation (1 / 2) (5 / 2) 1 2 15 4 b (1 / 2) 2).mono
          hsub).congr fun _ hz ↦ cappedValueHighAlt_of_mem_Ioo hz.2.1 hz.2.2
      · rcases lt_or_gt_of_ne (fun h ↦ hy.2 (Or.inr (Or.inr h))) with hyL_lt | hyL_gt
        · refine ⟨Ioo b 400, isOpen_Ioo, ⟨hyb_gt, hyL_lt⟩, ?_⟩
          refine (contDiff_id.sub (contDiff_const (c := (15 : ℝ)))).contDiffOn.congr fun z hz ↦ ?_
          dsimp only [f, id_eq]
          rw [cappedValueHighAlt_of_ge (by linarith [hz.2.1]) hz.2.1.le, min_eq_left hz.2.2.le]
        · refine ⟨Ioi 400, isOpen_Ioi, hyL_gt, ?_⟩
          refine (contDiffOn_const (c := (385 : ℝ))).congr fun z hz ↦ ?_
          dsimp only [f]
          have hz_gt : b < z := lt_trans hb_lt (by linarith [mem_Ioi.mp hz.2])
          rw [cappedValueHighAlt_of_ge (by linarith) hz_gt.le, min_eq_right hz.2.le]
          norm_num
  have hfb : f b = b - 15 := by
    dsimp only [f]
    rw [cappedValueHighAlt_of_ge (by linarith) le_rfl, min_eq_left (by linarith)]
  have hdb : deriv (cappedContinuation (1 / 2) (5 / 2) 1 2 15 4 b (1 / 2)) b = 1 :=
    (deriv_cappedContinuation_at_b_eq_one_iff (1 / 2) (5 / 2) 1 15 (1 / 2) (by norm_num)
      (by linarith) (by norm_num) hΔ).mpr hspec.2
  have hf1600 : f 1600 = 385 := by
    dsimp only [f]; rw [cappedValueHighAlt_of_ge (by norm_num) (by linarith)]; norm_num
  refine ⟨Ω, mΩ, P, inferInstance, ℱ, W, 1 / 2, 5 / 2, 1, 2, 15, 4, 400, b, 1 / 2, 1600, f,
    hnt, hB, hW, hcont,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hmb,
    rfl, hspec.1, by linarith, by norm_num,
    hf_cont, hf_c2.of_le (by decide), hf_c2,
    fun _ hy ↦ cappedValueHighAlt_of_ge (by linarith) hy,
    fun _ hy ↦ stockLoanOperator_cappedContinuation_of_eqOn (by norm_num) (by norm_num) hΔ hy.1 hy.2
      fun _ hz ↦ cappedValueHighAlt_of_mem_Ioo hz.1 hz.2,
    fun _ hy ↦ cappedValueHighAlt_of_le hy, hfb, hdb, cappedValueHighAlt_of_le le_rfl,
    by linarith, by linarith⟩

/-- Case-2 standard-axiom disproof of literal Theorem 5.1(2) (`\label{wuweiming4}`,
`\label{equivalent32}`): `cappedValueLowAlt` with `L = 16 ≤ b` satisfies `ContinuousOn`,
`ContDiffOn ℝ 1`, `ContDiffOn ℝ 2` off `{a, min b L}`, and every equation of `\label{equivalent32}`
with zero relaxation, yet is strictly smaller than `cappedMarginStockLoanValue` (and `τ_L` is
strictly suboptimal). -/
theorem thm_5_1_part2_disproof :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (r γ δ σ q a L b k x : ℝ) (f : ℝ → ℝ),
      Nontrivial Ω ∧ IsBrownianReal W P ∧ IsFilteredPreBrownianReal ℱ W P ∧
      (∀ ω, W 0 ω = 0 ∧ Continuous (W · ω)) ∧
      0 < r ∧ r < γ ∧ 0 < δ ∧ 0 ≤ γ - r + δ ∧ 0 < σ ∧
      0 < a ∧ a < q ∧ q < L ∧ 0 ≤ k ∧ k < 1 ∧ k ≤ marginBoundFun r γ δ σ q a (q / a) ∧
      b = cappedOptimalBarrier r γ δ σ q a k ∧ L ≤ b ∧ 0 < x ∧
      ContinuousOn f (Ioi 0) ∧
      ContDiffOn ℝ 1 f (Ioi 0 \ {a, min b L}) ∧
      ContDiffOn ℝ 2 f (Ioi 0 \ {a, min b L}) ∧
      (∀ y ≥ L, f y = L - q) ∧
      (∀ y ∈ Ioo a L, stockLoanOperator r γ δ σ f y = 0) ∧
      (∀ y ≤ a, f y = k * y) ∧
      f L = L - q ∧
      f a = k * a ∧
      f x < cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x ∧
      ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W
        (upperExerciseTime x r γ δ σ L W) ω ∂P <
        cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x := by
  obtain ⟨Ω, mΩ, P, _, ℱ, W, hnt, hB, hW, hcont, hmb, hb_gt, _, hlow, _⟩ :=
    concrete_base_witness
  obtain ⟨_, hval_ge⟩ := hlow 4 (by norm_num)
  have hval64 : 8 ≤ cappedMarginStockLoanValue ℱ P W (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2) 64 := by
    convert hval_ge using 2 <;> norm_num
  set b := cappedOptimalBarrier (1 / 2) (5 / 2) 1 2 15 4 (1 / 2)
  have hLb : (16 : ℝ) ≤ b := by linarith
  have hΔ : 0 < discriminant (1 / 2) (5 / 2) 1 2 :=
    discriminant_pos (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
  let f := cappedValueLowAlt (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2)
  have hf_cont : ContinuousOn f (Ioi 0) := by
    refine continuousOn_piecewise3 (by norm_num) f
      (fun y ↦ (1 / 2) * y) (cappedContinuation (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2))
      (fun _ ↦ 16 - 15)
      (fun _ hy ↦ cappedValueLowAlt_of_le hy)
      (fun y hy ↦ ?_)
      (fun _ hy ↦ cappedValueLowAlt_of_ge (by linarith [mem_Ici.mp hy]) hy)
      (continuous_const.mul continuous_id).continuousOn
      ((contDiffOn_cappedContinuation (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2) 0).continuousOn.mono
        fun _ hy ↦ lt_of_lt_of_le (by norm_num) hy.1)
      continuousOn_const
    dsimp only [f]
    rcases eq_or_lt_of_le hy.1 with h4y | hay
    · rw [← h4y, cappedValueLowAlt_of_le le_rfl,
        cappedContinuation_at_a (1 / 2) (5 / 2) 1 15 (1 / 2) (by norm_num) (by norm_num)
          (by norm_num) hΔ]
    · rcases eq_or_lt_of_le hy.2 with hy16 | hyL
      · rw [hy16] at hay ⊢
        rw [cappedValueLowAlt_of_ge hay le_rfl,
          cappedContinuation_at_u (1 / 2) (5 / 2) 1 15 (1 / 2) (by norm_num) (by norm_num)
            (by norm_num) hΔ]
      · exact cappedValueLowAlt_of_mem_Ioo hay hyL
  have hf_c2 : ContDiffOn ℝ 2 f (Ioi 0 \ {4, min b 16}) := by
    rw [min_eq_right hLb]
    refine contDiffOn_of_locally_contDiffOn fun y hy ↦ ?_
    rcases lt_or_gt_of_ne (fun h ↦ hy.2 (Or.inl h)) with hy_lt | hy_gt
    · exact ⟨Iio 4, isOpen_Iio, hy_lt, (contDiffOn_const.mul contDiffOn_id).congr fun _ hz ↦
        cappedValueLowAlt_of_le hz.2.le⟩
    · rcases lt_or_gt_of_ne (fun h ↦ hy.2 (Or.inr h)) with hyL_lt | hyL_gt
      · refine ⟨Ioo 4 16, isOpen_Ioo, ⟨hy_gt, hyL_lt⟩, ?_⟩
        have hsub : (Ioi 0 \ ({4, 16} : Set ℝ)) ∩ Ioo 4 16 ⊆ Ioi 0 := fun _ hz ↦ hz.1.1
        exact ((contDiffOn_cappedContinuation (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2) 2).mono
          hsub).congr fun _ hz ↦ cappedValueLowAlt_of_mem_Ioo hz.2.1 hz.2.2
      · exact ⟨Ioi 16, isOpen_Ioi, hyL_gt, contDiffOn_const.congr fun _ hz ↦
          cappedValueLowAlt_of_ge (lt_trans (by norm_num) hz.2) hz.2.le⟩
  have hf64 : f 64 = 1 := by
    dsimp only [f]; rw [cappedValueLowAlt_of_ge (by norm_num) (by norm_num)]; norm_num
  have hup_int : ∫ ω, cappedMarginPayoff (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2) 64
      W (upperExerciseTime 64 (1 / 2) (5 / 2) 1 2 16 W) ω ∂P = 1 := by
    have h0 : ∀ ω, discountedStockPrice 64 (1 / 2) (5 / 2) 1 2 W 0 ω = 64 →
        upperExerciseTime 64 (1 / 2) (5 / 2) 1 2 16 W ω = ((0 : ℝ≥0) : WithTop ℝ≥0) :=
      fun ω hS0 ↦ by
        rw [upperExerciseTime_apply]
        exact le_antisymm
          (hittingAfter_le_of_mem le_rfl (by rw [hS0]; exact mem_Ici.mpr (by norm_num))) bot_le
    rw [integral_cappedMarginPayoff_of_zero_ae hW (fun ω ↦ (hcont ω).2) (by norm_num) h0]
    norm_num
  refine ⟨Ω, mΩ, P, inferInstance, ℱ, W, 1 / 2, 5 / 2, 1, 2, 15, 4, 16, b, 1 / 2, 64, f,
    hnt, hB, hW, hcont,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hmb,
    rfl, hLb, by norm_num,
    hf_cont, hf_c2.of_le (by decide), hf_c2,
    fun _ hy ↦ cappedValueLowAlt_of_ge (by linarith) hy,
    fun _ hy ↦ stockLoanOperator_cappedContinuation_of_eqOn (by norm_num) (by norm_num) hΔ hy.1 hy.2
      fun _ hz ↦ cappedValueLowAlt_of_mem_Ioo hz.1 hz.2,
    fun _ hy ↦ cappedValueLowAlt_of_le hy,
    cappedValueLowAlt_of_ge (by norm_num) le_rfl, cappedValueLowAlt_of_le le_rfl,
    by linarith, by linarith⟩

/-- Case-2 standard-axiom disproof of literal Theorem 5.2 (`\label{wuweiming5}`,
`\label{solution12}`) in the `L < b` regime: without the margin condition
`k * a * (L / a) ^ λ₂ ≤ L - q`, `cappedValueLow ... L` is strictly dominated by never exercising
(`τ = ⊤`) and hence strictly smaller than `cappedMarginStockLoanValue ... L` (and stopping at
`τ_L` is strictly suboptimal). -/
theorem thm_5_2_low_cap_disproof :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (r γ δ σ q a L b k x : ℝ),
      Nontrivial Ω ∧ IsBrownianReal W P ∧ IsFilteredPreBrownianReal ℱ W P ∧
      (∀ ω, W 0 ω = 0 ∧ Continuous (W · ω)) ∧
      0 < r ∧ r < γ ∧ 0 < δ ∧ 0 ≤ γ - r + δ ∧ 0 < σ ∧
      0 < a ∧ a < q ∧ q < L ∧ 0 ≤ k ∧ k < 1 ∧ k ≤ marginBoundFun r γ δ σ q a (q / a) ∧
      b = cappedOptimalBarrier r γ δ σ q a k ∧ L < b ∧ x = L ∧ 0 < x ∧
      cappedValueLow r γ δ σ q a L k x <
        ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W (fun _ ↦ ⊤) ω ∂P ∧
      cappedValueLow r γ δ σ q a L k x <
        cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x ∧
      ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W
        (upperExerciseTime x r γ δ σ L W) ω ∂P <
        cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x := by
  obtain ⟨Ω, mΩ, P, _, ℱ, W, hnt, hB, hW, hcont, hmb, hb_gt, _, hlow, _⟩ :=
    concrete_base_witness
  obtain ⟨htop_int, hval_ge⟩ := hlow 2 (by norm_num)
  have htop16 : ∫ ω, cappedMarginPayoff (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2) 16
      W (fun _ ↦ ⊤) ω ∂P = 4 := by
    convert htop_int using 2 <;> norm_num
  have hval16 : 4 ≤ cappedMarginStockLoanValue ℱ P W (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2) 16 := by
    convert hval_ge using 2 <;> norm_num
  set b := cappedOptimalBarrier (1 / 2) (5 / 2) 1 2 15 4 (1 / 2)
  have hlow16 : cappedValueLow (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2) 16 = 1 := by
    rw [cappedValueLow_of_ge (by norm_num) le_rfl, div_self (by norm_num), Real.one_rpow]
    norm_num
  have hup_int : ∫ ω, cappedMarginPayoff (1 / 2) (5 / 2) 1 2 15 4 16 (1 / 2) 16
      W (upperExerciseTime 16 (1 / 2) (5 / 2) 1 2 16 W) ω ∂P = 1 := by
    have h0 : ∀ ω, discountedStockPrice 16 (1 / 2) (5 / 2) 1 2 W 0 ω = 16 →
        upperExerciseTime 16 (1 / 2) (5 / 2) 1 2 16 W ω = ((0 : ℝ≥0) : WithTop ℝ≥0) :=
      fun ω hS0 ↦ by
        rw [upperExerciseTime_apply]
        exact le_antisymm (hittingAfter_le_of_mem le_rfl (by rw [hS0]; exact le_rfl)) bot_le
    rw [integral_cappedMarginPayoff_of_zero_ae hW (fun ω ↦ (hcont ω).2) (by norm_num) h0]
    norm_num
  refine ⟨Ω, mΩ, P, inferInstance, ℱ, W, 1 / 2, 5 / 2, 1, 2, 15, 4, 16, b, 1 / 2, 16,
    hnt, hB, hW, hcont,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hmb,
    rfl, by linarith, rfl, by norm_num,
    by linarith, by linarith, by linarith⟩

/-- Case-2 standard-axiom disproof of literal Theorem 5.2 (`\label{wuweiming5}`) stopping-time
claim for `L > b`: when `x > L > b`, `τ_b ∧ τ_L = 0` exercises immediately for payoff `L - q`,
strictly below both `cappedValueHigh` and `cappedMarginStockLoanValue`. -/
theorem thm_5_2_high_cap_stopping_time_disproof :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
      (r γ δ σ q a L b k x : ℝ),
      Nontrivial Ω ∧ IsBrownianReal W P ∧ IsFilteredPreBrownianReal ℱ W P ∧
      (∀ ω, W 0 ω = 0 ∧ Continuous (W · ω)) ∧
      0 < r ∧ r < γ ∧ 0 < δ ∧ 0 ≤ γ - r + δ ∧ 0 < σ ∧
      0 < a ∧ a < q ∧ q < L ∧ 0 ≤ k ∧ k < 1 ∧ k ≤ marginBoundFun r γ δ σ q a (q / a) ∧
      b = cappedOptimalBarrier r γ δ σ q a k ∧ b < L ∧ 0 < x ∧
      ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W
        (fun ω ↦ min (upperExerciseTime x r γ δ σ b W ω)
          (upperExerciseTime x r γ δ σ L W ω)) ω ∂P <
        cappedValueHigh r γ δ σ q a L b k x ∧
      ∫ ω, cappedMarginPayoff r γ δ σ q a L k x W
        (fun ω ↦ min (upperExerciseTime x r γ δ σ b W ω)
          (upperExerciseTime x r γ δ σ L W ω)) ω ∂P <
        cappedMarginStockLoanValue ℱ P W r γ δ σ q a L k x := by
  obtain ⟨Ω, mΩ, P, _, ℱ, W, hnt, hB, hW, hcont, hmb, _, hb_lt, _, hτmin_int, hval_ge⟩ :=
    concrete_base_witness
  obtain ⟨_, _, _, hl2, _⟩ := concrete_exponents
  set b := cappedOptimalBarrier (1 / 2) (5 / 2) 1 2 15 4 (1 / 2)
  have hhigh1600 : cappedValueHigh (1 / 2) (5 / 2) 1 2 15 4 400 b (1 / 2) 1600 = 770 := by
    rw [cappedValueHigh_of_gt (by linarith) (by linarith) (by norm_num), hl2,
      show (1600 / 400 : ℝ) = 2 ^ 2 by norm_num, sq_rpow_half (by norm_num)]
    norm_num
  refine ⟨Ω, mΩ, P, inferInstance, ℱ, W, 1 / 2, 5 / 2, 1, 2, 15, 4, 400, b, 1 / 2, 1600,
    hnt, hB, hW, hcont,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hmb,
    rfl, by linarith, by norm_num,
    by linarith [hτmin_int, hhigh1600], by linarith [hτmin_int, hval_ge]⟩

end Section5Disproofs

end Papers.arxiv_1005_1357
