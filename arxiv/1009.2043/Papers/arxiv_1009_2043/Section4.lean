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

public import PaperLib.Analysis.Fourier.BandLimited
public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Papers.arxiv_1009_2043.Preliminaries

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stability of Multidimensional Oversampling and Single-Node Perturbation

Formalizes Section 4 (`\label{S:3}`, lines 452–492) of Benjamin Aaron Bailey, *Sampling and
Recovery of Multidimensional Bandlimited Functions via Frames*, `arXiv:1009.2043`, under standard
Lean axioms:

1. **Daubechies–DeVore $\ell^\infty$-perturbation stability bound** (lines 454–457):
   `dd_perturbation_bound`, `dd_perturbation_summable`, `c1_sampling_sum_summable`,
   `c1_sampling_sum_bound`, and `dd_perturbation_c1_bound`.
2. **Explicit 1D single-node perturbation example** $t_0 = D \notin \mathbb{Z}$, $t_n = n$
   ($n \ne 0$) (lines 463–485): biorthogonal functions `biorthZeroFun` and `biorthFun`, entire
   exponential-type extension `biorthEntire`, Paley–Wiener elements `biorthPW`, biorthogonality
   `biorthPW_inner_sincShiftPW`, exact Gram matrix entries `biorthMatrix`
   (`biorthMatrix_zero_right`, `biorthMatrix_zero_zero`, `biorthMatrix_of_ne_zero`), and failure
   of `biorthMatrix D` to act boundedly on $\ell^\infty(\mathbb{Z})$
   (`biorthMatrix_row_zero_not_summable_norm`, `biorthMatrix_row_not_summable_norm`,
   `biorthMatrix_unbounded_on_linfty`).
3. **Perturbed multidimensional oversampling stability bound** (equation `(15)`, lines 488–491,
   recording the sharp $\lambda^{-d}$ scaling factor from equation `(4)`):
   `multidim_oversampling_perturbation_bound`, `multidim_oversampling_perturbation_iSup_bound`,
   the in-regime free-variable counterexample `oversampling_printed_formula_sup_counterexample`,
   and the algebraic $0 < \lambda < 1$ comparison `oversampling_unscaled_pointwise_counterexample`.

## Main declarations

* `Papers.«arxiv-1009.2043».dd_perturbation_bound`,
  `Papers.«arxiv-1009.2043».dd_perturbation_summable`,
  `Papers.«arxiv-1009.2043».c1_sampling_sum_summable`,
  `Papers.«arxiv-1009.2043».c1_sampling_sum_bound`,
  `Papers.«arxiv-1009.2043».dd_perturbation_c1_bound`
* `Papers.«arxiv-1009.2043».singleNodePerturbSeq`,
  `Papers.«arxiv-1009.2043».biorthZeroFun`,
  `Papers.«arxiv-1009.2043».biorthFun`,
  `Papers.«arxiv-1009.2043».biorthFun_eq_sinc_add`,
  `Papers.«arxiv-1009.2043».biorthEntire`,
  `Papers.«arxiv-1009.2043».differentiable_biorthEntire`,
  `Papers.«arxiv-1009.2043».norm_biorthEntire_le`,
  `Papers.«arxiv-1009.2043».biorthFun_isBandLimited`,
  `Papers.«arxiv-1009.2043».biorthPW`,
  `Papers.«arxiv-1009.2043».biorthPW_apply_single`,
  `Papers.«arxiv-1009.2043».biorthPW_inner_sincShiftPW`,
  `Papers.«arxiv-1009.2043».biorthMatrix`,
  `Papers.«arxiv-1009.2043».biorthMatrix_zero_right`,
  `Papers.«arxiv-1009.2043».biorthMatrix_zero_zero`,
  `Papers.«arxiv-1009.2043».biorthMatrix_of_ne_zero`,
  `Papers.«arxiv-1009.2043».biorthMatrix_row_zero_not_summable_norm`,
  `Papers.«arxiv-1009.2043».biorthMatrix_row_not_summable_norm`,
  `Papers.«arxiv-1009.2043».biorthMatrix_unbounded_on_linfty`
* `Papers.«arxiv-1009.2043».multidim_oversampling_perturbation_bound`,
  `Papers.«arxiv-1009.2043».multidim_oversampling_perturbation_iSup_bound`,
  `Papers.«arxiv-1009.2043».oversampling_printed_formula_sup_counterexample`,
  `Papers.«arxiv-1009.2043».oversampling_unscaled_pointwise_counterexample`

## Source correspondence

From `main.tex`, Section 4 (`\label{S:3}`, lines 452–492):

* Daubechies–DeVore $\ell^\infty$ perturbation and $W^{1,1}$ sampling sum estimates (lines
  454–457): `dd_perturbation_bound`, `dd_perturbation_summable`, `c1_sampling_sum_summable`,
  `c1_sampling_sum_bound`, `dd_perturbation_c1_bound`.
* Explicit 1D single-node shift $t_0 = D \notin \mathbb{Z}$, $t_n = n$ ($n \ne 0$) and its
  biorthogonal functions $G_n, G_0$ (lines 463–473): `singleNodePerturbSeq`, `biorthZeroFun`,
  `biorthFun`, `biorthFun_eq_sinc_add`, `biorthEntire`, `differentiable_biorthEntire`,
  `norm_biorthEntire_le`, `biorthFun_isBandLimited`, `biorthPW`, `biorthPW_apply_single`,
  `biorthPW_inner_sincShiftPW`.
* Exact biorthogonal Gram matrix entries $B_{m0}, B_{00}, B_{mn}$ (lines 475–477):
  `biorthMatrix`, `biorthMatrix_zero_right`, `biorthMatrix_zero_zero`, `biorthMatrix_of_ne_zero`.
* Non-$\ell^1$ rows of $B$ and unboundedness on $\ell^\infty(\mathbb{Z})$ (`\label{perturbed}`,
  lines 480–484): `biorthMatrix_row_zero_not_summable_norm`, `biorthMatrix_row_not_summable_norm`,
  `biorthMatrix_unbounded_on_linfty`.
* Perturbed multidimensional oversampling bound (lines 488–491):
  `multidim_oversampling_perturbation_bound`, `multidim_oversampling_perturbation_iSup_bound`,
  `oversampling_printed_formula_sup_counterexample`,
  `oversampling_unscaled_pointwise_counterexample`.

## Formalization Notes

* Section 4, equation `(15)` (`main.tex:490` of `arXiv:1009.2043v1`) writes
  $\sup_{t \in \mathbb{R}^d} |f(t) - \tilde{f}(t)| \le \varepsilon \sum_k |g(t - t_k / \lambda)|$,
  leaving $t$ free on the right-hand side under $\sup_{t \in \mathbb{R}^d}$ on the left (in
  Theorem 3.1's oversampling regime $\lambda \ge \lambda_0 > 1$, omitting $\lambda^{-d} < 1$ yields
  a valid looser pointwise bound, whereas the free variable $t$ under $\sup_{t \in \mathbb{R}^d}$
  fails in-regime at $\lambda = 2 > 1$, as witnessed by
  `oversampling_printed_formula_sup_counterexample`; note also that equation `(14)` at
  `main.tex:482` writes $1/\lambda$ inside the $d = 1$ example of `main.tex:463–484`, where
  $\lambda^{-1} = \lambda^{-d}$ is exact). `multidim_oversampling_perturbation_bound` and
  `multidim_oversampling_perturbation_iSup_bound` formalize the sharp pointwise and uniform
  estimates carrying $\lambda^{-d}$, and `oversampling_unscaled_pointwise_counterexample` records
  an algebraic witness at $\lambda = 1/2 < 1$ (outside Theorem 3.1's $\lambda > 1$ regime) showing
  that $\lambda^{-d}$ cannot be omitted for arbitrary $\lambda > 0$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_1009_2043

/-! ### 1. Daubechies–DeVore $\ell^\infty$-Perturbation Stability Bound -/

section DaubechiesDeVoreStability

/-- Difference series bound for arbitrary index types: if `‖y n - x n‖ ≤ eps` and
`Summable (fun n ↦ ‖w n‖)` with `0 ≤ eps`, then
`‖c * ∑' n, x n * w n - c * ∑' n, y n * w n‖ ≤ ‖c‖ * eps * ∑' n, ‖w n‖`. -/
private lemma norm_smul_tsum_sub_le {ι : Type*} {x y w : ι → ℂ} {c : ℂ} {eps : ℝ}
    (heps : 0 ≤ eps) (hdiff : ∀ n : ι, ‖y n - x n‖ ≤ eps)
    (hsumm : Summable (fun n : ι ↦ ‖w n‖)) :
    ‖c * ∑' n : ι, x n * w n - c * ∑' n : ι, y n * w n‖ ≤
      ‖c‖ * eps * ∑' n : ι, ‖w n‖ := by
  have hdiff_summ : Summable (fun n : ι ↦ (x n - y n) * w n) := by
    refine Summable.of_norm_bounded (hsumm.mul_left eps) fun n ↦ ?_
    rw [norm_mul, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (hdiff n) (norm_nonneg _)
  by_cases hx : Summable (fun n : ι ↦ x n * w n)
  · have hy : Summable (fun n : ι ↦ y n * w n) := by
      have heq : (fun n : ι ↦ y n * w n) =
          fun n : ι ↦ x n * w n - (x n - y n) * w n := by
        ext n; ring
      rw [heq]
      exact hx.sub hdiff_summ
    rw [← mul_sub, ← hx.tsum_sub hy, norm_mul]
    have htsum_le : ‖∑' n : ι, (x n * w n - y n * w n)‖ ≤ eps * ∑' n : ι, ‖w n‖ := by
      calc ‖∑' n : ι, (x n * w n - y n * w n)‖
          ≤ ∑' n : ι, ‖x n * w n - y n * w n‖ :=
            norm_tsum_le_tsum_norm (hdiff_summ.congr fun n ↦ by ring).norm
        _ ≤ ∑' n : ι, eps * ‖w n‖ := by
            refine Summable.tsum_le_tsum (fun n ↦ ?_)
              (hdiff_summ.congr fun n ↦ by ring).norm (hsumm.mul_left eps)
            rw [← sub_mul, norm_mul, norm_sub_rev]
            exact mul_le_mul_of_nonneg_right (hdiff n) (norm_nonneg _)
        _ = eps * ∑' n : ι, ‖w n‖ := tsum_mul_left
    calc ‖c‖ * ‖∑' n : ι, (x n * w n - y n * w n)‖
        ≤ ‖c‖ * (eps * ∑' n : ι, ‖w n‖) :=
          mul_le_mul_of_nonneg_left htsum_le (norm_nonneg _)
      _ = ‖c‖ * eps * ∑' n : ι, ‖w n‖ := by ring
  · have hy : ¬ Summable (fun n : ι ↦ y n * w n) := by
      intro hy'
      have heq : (fun n : ι ↦ x n * w n) =
          fun n : ι ↦ y n * w n + (x n - y n) * w n := by
        ext n; ring
      exact hx (heq ▸ hy'.add hdiff_summ)
    rw [tsum_eq_zero_of_not_summable hx, tsum_eq_zero_of_not_summable hy]
    simp only [mul_zero, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg c) heps) (tsum_nonneg fun _ ↦ norm_nonneg _)

/-- Daubechies–DeVore $\ell^\infty$-perturbation stability bound (`main.tex:454–457`):
if $\|\tilde{f}_n - f_n\| \le \varepsilon$ for all $n \in \mathbb{Z}$ and
$\sum_{n \in \mathbb{Z}} \|g(t - n/\lambda)\| < \infty$ with $\lambda > 0$, then
$\|\lambda^{-1} \sum_n f_n g(t - n/\lambda) - \lambda^{-1} \sum_n \tilde{f}_n g(t - n/\lambda)\|
\le \varepsilon \lambda^{-1} \sum_{n \in \mathbb{Z}} \|g(t - n/\lambda)\|$. -/
theorem dd_perturbation_bound (g : ℝ → ℂ) {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 ≤ eps)
    {f_samples f_tilde : ℤ → ℂ} (hdiff : ∀ n : ℤ, ‖f_tilde n - f_samples n‖ ≤ eps)
    (t : ℝ) (hsumm : Summable (fun n : ℤ ↦ ‖g (t - (n : ℝ) / lam)‖)) :
    ‖(lam⁻¹ : ℂ) * ∑' n : ℤ, f_samples n * g (t - (n : ℝ) / lam) -
        (lam⁻¹ : ℂ) * ∑' n : ℤ, f_tilde n * g (t - (n : ℝ) / lam)‖ ≤
      eps * lam⁻¹ * ∑' n : ℤ, ‖g (t - (n : ℝ) / lam)‖ := by
  have h := norm_smul_tsum_sub_le (c := (lam⁻¹ : ℂ)) heps hdiff hsumm
  have hnorm_c : ‖(lam⁻¹ : ℂ)‖ = lam⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  rw [hnorm_c, mul_comm lam⁻¹ eps] at h
  exact h

/-- When `f_samples` is uniformly bounded and `n ↦ ‖g (t - n / lam)‖` is summable, both the
unperturbed and perturbed Daubechies–DeVore series are summable. -/
theorem dd_perturbation_summable (g : ℝ → ℂ) {lam eps M : ℝ}
    {f_samples f_tilde : ℤ → ℂ} (hf_bdd : ∀ n : ℤ, ‖f_samples n‖ ≤ M)
    (hdiff : ∀ n : ℤ, ‖f_tilde n - f_samples n‖ ≤ eps)
    (t : ℝ) (hsumm : Summable (fun n : ℤ ↦ ‖g (t - (n : ℝ) / lam)‖)) :
    Summable (fun n : ℤ ↦ f_samples n * g (t - (n : ℝ) / lam)) ∧
      Summable (fun n : ℤ ↦ f_tilde n * g (t - (n : ℝ) / lam)) := by
  have h1 : Summable (fun n : ℤ ↦ f_samples n * g (t - (n : ℝ) / lam)) := by
    refine Summable.of_norm_bounded (hsumm.mul_left (max M 0)) fun n ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hf_bdd n).trans (le_max_left M 0)) (norm_nonneg _)
  have h2 : Summable (fun n : ℤ ↦ f_tilde n * g (t - (n : ℝ) / lam)) := by
    refine Summable.of_norm_bounded (hsumm.mul_left (max (M + eps) 0)) fun n ↦ ?_
    rw [norm_mul]
    have hfn : ‖f_tilde n‖ ≤ max (M + eps) 0 := by
      calc ‖f_tilde n‖ = ‖(f_tilde n - f_samples n) + f_samples n‖ := by ring_nf
        _ ≤ ‖f_tilde n - f_samples n‖ + ‖f_samples n‖ := norm_add_le _ _
        _ ≤ eps + M := add_le_add (hdiff n) (hf_bdd n)
        _ ≤ max (M + eps) 0 := by linarith [le_max_left (M + eps) 0]
    exact mul_le_mul_of_nonneg_right hfn (norm_nonneg _)
  exact ⟨h1, h2⟩

private def samplingCell (lam t : ℝ) (n : ℤ) : Set ℝ :=
  Set.Ioc (t - ((n + 1 : ℤ) : ℝ) / lam) (t - (n : ℝ) / lam)

private lemma samplingCell_le {lam : ℝ} (hlam : 0 < lam) (t : ℝ) (n : ℤ) :
    t - ((n + 1 : ℤ) : ℝ) / lam ≤ t - (n : ℝ) / lam := by
  have h1 : ((n : ℝ)) ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h2 : (n : ℝ) / lam ≤ ((n + 1 : ℤ) : ℝ) / lam :=
    div_le_div_of_nonneg_right h1 hlam.le
  linarith

private lemma measurableSet_samplingCell (lam t : ℝ) (n : ℤ) :
    MeasurableSet (samplingCell lam t n) :=
  measurableSet_Ioc

private lemma iUnion_samplingCell {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (⋃ n : ℤ, samplingCell lam t n) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, samplingCell, Set.mem_Ioc, Set.mem_univ, iff_true]
  refine ⟨⌊lam * (t - x)⌋, ?_, ?_⟩
  · have hlt : lam * (t - x) < ((⌊lam * (t - x)⌋ + 1 : ℤ) : ℝ) := by
      push_cast
      exact Int.lt_floor_add_one _
    have hdiv : t - x < ((⌊lam * (t - x)⌋ + 1 : ℤ) : ℝ) / lam :=
      (lt_div_iff₀' hlam).mpr hlt
    linarith
  · have hle : (⌊lam * (t - x)⌋ : ℝ) ≤ lam * (t - x) := Int.floor_le _
    have hdiv : (⌊lam * (t - x)⌋ : ℝ) / lam ≤ t - x :=
      (div_le_iff₀' hlam).mpr hle
    linarith

private lemma pairwise_disjoint_samplingCell {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    Pairwise (Disjoint on samplingCell lam t) := by
  intro m n hmn
  change Disjoint (samplingCell lam t m) (samplingCell lam t n)
  rw [Set.disjoint_left]
  intro x hxm hxn
  simp only [samplingCell, Set.mem_Ioc] at hxm hxn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hle : ((m + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hdiv : ((m + 1 : ℤ) : ℝ) / lam ≤ (n : ℝ) / lam :=
      div_le_div_of_nonneg_right hle hlam.le
    linarith
  · have hle : ((n + 1 : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have hdiv : ((n + 1 : ℤ) : ℝ) / lam ≤ (m : ℝ) / lam :=
      div_le_div_of_nonneg_right hle hlam.le
    linarith

private lemma cell_norm_le_integrals {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    {lam : ℝ} (hlam : 0 < lam) (t : ℝ) (n : ℤ) :
    lam⁻¹ * ‖g (t - (n : ℝ) / lam)‖ ≤
      (∫ x in samplingCell lam t n, ‖g x‖) +
        lam⁻¹ * (∫ u in samplingCell lam t n, ‖deriv g u‖) := by
  let a : ℝ := t - ((n + 1 : ℤ) : ℝ) / lam
  let b : ℝ := t - (n : ℝ) / lam
  have hab : a ≤ b := samplingCell_le hlam t n
  have hba : b - a = lam⁻¹ := by
    dsimp only [a, b]
    push_cast
    field_simp [hlam.ne']
    ring
  have hvol : volume.real (samplingCell lam t n) = lam⁻¹ := by
    rw [Measure.real, show samplingCell lam t n = Set.Ioc a b from rfl, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), hba]
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hcont_deriv : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hpt : ∀ x ∈ samplingCell lam t n,
      ‖g b‖ ≤ ‖g x‖ + ∫ u in samplingCell lam t n, ‖deriv g u‖ := by
    intro x hx
    have hax : a < x := hx.1
    have hxb : x ≤ b := hx.2
    have hftc : ∫ u in x..b, deriv g u = g b - g x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hdiff.differentiableAt (x := u)).hasDerivAt)
        (hcont_deriv.intervalIntegrable x b)
    have hgb : g b = g x + ∫ u in x..b, deriv g u := by rw [hftc]; ring
    have hint_le : ‖∫ u in x..b, deriv g u‖ ≤ ∫ u in samplingCell lam t n, ‖deriv g u‖ := by
      calc ‖∫ u in x..b, deriv g u‖
          ≤ ∫ u in x..b, ‖deriv g u‖ := intervalIntegral.norm_integral_le_integral_norm hxb
        _ = ∫ u in Set.Ioc x b, ‖deriv g u‖ := intervalIntegral.integral_of_le hxb
        _ ≤ ∫ u in Set.Ioc a b, ‖deriv g u‖ :=
            setIntegral_mono_set (hcont_deriv.norm.integrableOn_Ioc)
              (.of_forall fun _ ↦ norm_nonneg _)
              (ae_of_all _ fun _ hu ↦ Set.Ioc_subset_Ioc_left hax.le hu)
    calc ‖g b‖ = ‖g x + ∫ u in x..b, deriv g u‖ := by rw [hgb]
      _ ≤ ‖g x‖ + ‖∫ u in x..b, deriv g u‖ := norm_add_le _ _
      _ ≤ ‖g x‖ + ∫ u in samplingCell lam t n, ‖deriv g u‖ := add_le_add le_rfl hint_le
  have hcell_eq : samplingCell lam t n = Set.Ioc a b := rfl
  have hint_const :
      ∫ _x in samplingCell lam t n, ‖g b‖ = lam⁻¹ * ‖g b‖ := by
    rw [setIntegral_const, hvol, smul_eq_mul]
  have hint_rhs :
      ∫ x in samplingCell lam t n, (‖g x‖ + ∫ u in samplingCell lam t n, ‖deriv g u‖) =
        (∫ x in samplingCell lam t n, ‖g x‖) +
          lam⁻¹ * (∫ u in samplingCell lam t n, ‖deriv g u‖) := by
    rw [hcell_eq, integral_add (hg.continuous.norm.integrableOn_Ioc)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
      ← hcell_eq, setIntegral_const, hvol, smul_eq_mul]
  have hmono :
      ∫ _x in samplingCell lam t n, ‖g b‖ ≤
        ∫ x in samplingCell lam t n, (‖g x‖ + ∫ u in samplingCell lam t n, ‖deriv g u‖) := by
    rw [hcell_eq]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      ((hg.continuous.norm.integrableOn_Ioc).add
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)))
      measurableSet_Ioc hpt
  rw [hint_const, hint_rhs] at hmono
  exact hmono

/-- For $g \in C^1(\mathbb{R}; \mathbb{C})$ with $g, g' \in L^1(\mathbb{R})$, the sampled norm
series $\sum_{n \in \mathbb{Z}} \|g(t - n/\lambda)\|$ is summable for every $t \in \mathbb{R}$
and $\lambda > 0$. -/
theorem c1_sampling_sum_summable {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hg_int : Integrable g volume) (hg'_int : Integrable (deriv g) volume)
    {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    Summable (fun n : ℤ ↦ ‖g (t - (n : ℝ) / lam)‖) := by
  have hsum_g : Summable (fun n : ℤ ↦ ∫ x in samplingCell lam t n, ‖g x‖) :=
    (hasSum_integral_iUnion (measurableSet_samplingCell lam t)
      (pairwise_disjoint_samplingCell hlam t)
      (by rw [iUnion_samplingCell hlam t]; exact integrableOn_univ.mpr hg_int.norm)).summable
  have hsum_g' : Summable (fun n : ℤ ↦ ∫ u in samplingCell lam t n, ‖deriv g u‖) :=
    (hasSum_integral_iUnion (measurableSet_samplingCell lam t)
      (pairwise_disjoint_samplingCell hlam t)
      (by rw [iUnion_samplingCell hlam t]; exact integrableOn_univ.mpr hg'_int.norm)).summable
  have hscaled : Summable (fun n : ℤ ↦ lam⁻¹ * ‖g (t - (n : ℝ) / lam)‖) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (inv_nonneg.mpr hlam.le) (norm_nonneg _))
      (cell_norm_le_integrals hg hlam t)
      (hsum_g.add (hsum_g'.mul_left lam⁻¹))
  simpa [mul_inv_cancel_left₀ hlam.ne'] using hscaled.mul_left lam

/-- $C^1$ integral bound (`main.tex:456`): for $g \in C^1(\mathbb{R}; \mathbb{C})$ with
$g, g' \in L^1(\mathbb{R})$, $t \in \mathbb{R}$, and $\lambda > 0$,
$\lambda^{-1} \sum_{n \in \mathbb{Z}} \|g(t - n/\lambda)\| \le
\lambda^{-1} \|g'\|_{L^1} + \|g\|_{L^1}$. -/
theorem c1_sampling_sum_bound {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hg_int : Integrable g volume) (hg'_int : Integrable (deriv g) volume)
    {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    lam⁻¹ * ∑' n : ℤ, ‖g (t - (n : ℝ) / lam)‖ ≤
      lam⁻¹ * (∫ x : ℝ, ‖deriv g x‖) + ∫ x : ℝ, ‖g x‖ := by
  have hhas_g : HasSum (fun n : ℤ ↦ ∫ x in samplingCell lam t n, ‖g x‖) (∫ x : ℝ, ‖g x‖) := by
    simpa [iUnion_samplingCell hlam t] using
      hasSum_integral_iUnion (measurableSet_samplingCell lam t)
        (pairwise_disjoint_samplingCell hlam t)
        (by rw [iUnion_samplingCell hlam t]; exact integrableOn_univ.mpr hg_int.norm)
  have hhas_g' :
      HasSum (fun n : ℤ ↦ ∫ u in samplingCell lam t n, ‖deriv g u‖) (∫ x : ℝ, ‖deriv g x‖) := by
    simpa [iUnion_samplingCell hlam t] using
      hasSum_integral_iUnion (measurableSet_samplingCell lam t)
        (pairwise_disjoint_samplingCell hlam t)
        (by rw [iUnion_samplingCell hlam t]; exact integrableOn_univ.mpr hg'_int.norm)
  have hsumm := (c1_sampling_sum_summable hg hg_int hg'_int hlam t).mul_left lam⁻¹
  rw [← tsum_mul_left]
  calc ∑' n : ℤ, lam⁻¹ * ‖g (t - (n : ℝ) / lam)‖
      ≤ ∑' n : ℤ, ((∫ x in samplingCell lam t n, ‖g x‖) +
          lam⁻¹ * (∫ u in samplingCell lam t n, ‖deriv g u‖)) :=
        Summable.tsum_le_tsum (cell_norm_le_integrals hg hlam t) hsumm
          (hhas_g.summable.add (hhas_g'.summable.mul_left lam⁻¹))
    _ = (∑' n : ℤ, ∫ x in samplingCell lam t n, ‖g x‖) +
          lam⁻¹ * (∑' n : ℤ, ∫ u in samplingCell lam t n, ‖deriv g u‖) := by
        rw [Summable.tsum_add hhas_g.summable (hhas_g'.summable.mul_left lam⁻¹), tsum_mul_left]
    _ = (∫ x : ℝ, ‖g x‖) + lam⁻¹ * (∫ x : ℝ, ‖deriv g x‖) := by
        rw [hhas_g.tsum_eq, hhas_g'.tsum_eq]
    _ = lam⁻¹ * (∫ x : ℝ, ‖deriv g x‖) + ∫ x : ℝ, ‖g x‖ := add_comm _ _

/-- Full Daubechies–DeVore $C^1$ perturbation estimate (`main.tex:456`): combining the
$\ell^\infty$ series bound and the $W^{1,1}$ integral bound yields
$\|\lambda^{-1} \sum_n f_n g(t - n/\lambda) - \lambda^{-1} \sum_n \tilde{f}_n g(t - n/\lambda)\|
\le \varepsilon (\lambda^{-1} \|g'\|_{L^1} + \|g\|_{L^1})$. -/
theorem dd_perturbation_c1_bound {g : ℝ → ℂ} (hg : ContDiff ℝ 1 g)
    (hg_int : Integrable g volume) (hg'_int : Integrable (deriv g) volume)
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 ≤ eps)
    {f_samples f_tilde : ℤ → ℂ} (hdiff : ∀ n : ℤ, ‖f_tilde n - f_samples n‖ ≤ eps)
    (t : ℝ) :
    ‖(lam⁻¹ : ℂ) * ∑' n : ℤ, f_samples n * g (t - (n : ℝ) / lam) -
        (lam⁻¹ : ℂ) * ∑' n : ℤ, f_tilde n * g (t - (n : ℝ) / lam)‖ ≤
      eps * (lam⁻¹ * (∫ x : ℝ, ‖deriv g x‖) + ∫ x : ℝ, ‖g x‖) := by
  have h1 := dd_perturbation_bound g hlam heps hdiff t
    (c1_sampling_sum_summable hg hg_int hg'_int hlam t)
  have h2 := c1_sampling_sum_bound hg hg_int hg'_int hlam t
  calc ‖(lam⁻¹ : ℂ) * ∑' n : ℤ, f_samples n * g (t - (n : ℝ) / lam) -
          (lam⁻¹ : ℂ) * ∑' n : ℤ, f_tilde n * g (t - (n : ℝ) / lam)‖
      ≤ eps * (lam⁻¹ * ∑' n : ℤ, ‖g (t - (n : ℝ) / lam)‖) := by
        simpa [mul_assoc] using h1
    _ ≤ eps * (lam⁻¹ * (∫ x : ℝ, ‖deriv g x‖) + ∫ x : ℝ, ‖g x‖) :=
        mul_le_mul_of_nonneg_left h2 heps

end DaubechiesDeVoreStability

/-! ### 2. Explicit 1D Single-Node Perturbation Example -/

section SingleNodePerturbation

/-- Single-node perturbed sampling sequence `t_0 = D` and `t_n = n` for `n ≠ 0` (`main.tex:463`). -/
@[expose] def singleNodePerturbSeq (D : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then D else (n : ℝ)

theorem singleNodePerturbSeq_def (D : ℝ) (n : ℤ) :
    singleNodePerturbSeq D n = if n = 0 then D else (n : ℝ) :=
  rfl

@[simp, grind =]
theorem singleNodePerturbSeq_apply (D : ℝ) (n : ℤ) :
    singleNodePerturbSeq D n = if n = 0 then D else (n : ℝ) :=
  rfl

theorem singleNodePerturbSeq_zero (D : ℝ) : singleNodePerturbSeq D 0 = D := by
  simp

theorem singleNodePerturbSeq_of_ne_zero (D : ℝ) {n : ℤ} (hn : n ≠ 0) :
    singleNodePerturbSeq D n = (n : ℝ) := by
  simp [hn]

/-- If `D ∉ ℤ`, then `D ≠ 0`. -/
private lemma not_int_ne_zero {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) : D ≠ 0 := by
  simpa using hD 0

/-- If `D ∉ ℤ`, then `(n : ℝ) - D ≠ 0` for every `n : ℤ`. -/
private lemma sub_not_int_ne_zero {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) (n : ℤ) : (n : ℝ) - D ≠ 0 :=
  sub_ne_zero.mpr (hD n).symm

/-- If `D ∉ ℤ`, then `Real.sinc (π * D) ≠ 0`. -/
theorem sinc_pi_mul_ne_zero_of_not_int {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) :
    Real.sinc (Real.pi * D) ≠ 0 := by
  intro hsinc
  have hpiD : Real.pi * D ≠ 0 := mul_ne_zero Real.pi_ne_zero (not_int_ne_zero hD)
  rw [Real.sinc_of_ne_zero hpiD, div_eq_zero_iff] at hsinc
  rcases hsinc with hsin | hzero
  · obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    have hDk : D = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    exact hD k hDk
  · exact hpiD hzero

private lemma sinc_pi_mul_int_eq (k : ℤ) :
    Real.sinc (Real.pi * (k : ℝ)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hne : Real.pi * (k : ℝ) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk)
    simp only [hk, ↓reduceIte]
    rw [Real.sinc_of_ne_zero hne, mul_comm, Real.sin_int_mul_pi, zero_div]

private lemma sin_pi_sub_int (t : ℝ) (n : ℤ) :
    Real.sin (Real.pi * (t - (n : ℝ))) = (-1 : ℝ) ^ n * Real.sin (Real.pi * t) := by
  have harg : Real.pi * t = Real.pi * (t - (n : ℝ)) + (n : ℝ) * Real.pi := by ring
  have hsin : Real.sin (Real.pi * t) =
      (-1 : ℝ) ^ n * Real.sin (Real.pi * (t - (n : ℝ))) := by
    rw [harg]
    exact Real.sin_add_int_mul_pi (Real.pi * (t - (n : ℝ))) n
  have hpow : ((-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n) = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
    norm_num
  calc Real.sin (Real.pi * (t - (n : ℝ)))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * Real.sin (Real.pi * (t - (n : ℝ))) := by
          rw [hpow, one_mul]
    _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * Real.sin (Real.pi * (t - (n : ℝ)))) := by ring
    _ = (-1 : ℝ) ^ n * Real.sin (Real.pi * t) := by rw [← hsin]

/-- Zeroth biorthogonal function `G_0(t) = sinc(π t) / sinc(π D)` (`main.tex:471`). -/
@[expose] def biorthZeroFun (D t : ℝ) : ℂ :=
  ((Real.sinc (Real.pi * t) / Real.sinc (Real.pi * D) : ℝ) : ℂ)

theorem biorthZeroFun_def (D t : ℝ) :
    biorthZeroFun D t = ((Real.sinc (Real.pi * t) / Real.sinc (Real.pi * D) : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem biorthZeroFun_apply (D t : ℝ) :
    biorthZeroFun D t = ((Real.sinc (Real.pi * t) / Real.sinc (Real.pi * D) : ℝ) : ℂ) :=
  rfl

/-- `n`-th biorthogonal function `G_n(t)` for `(sinc(π(· - t_n)))_{n ∈ ℤ}` (`main.tex:470–471`),
with the removable singularity at `t = n` (`n ≠ 0`) filled by `G_n(n) = 1`. -/
@[expose] def biorthFun (D : ℝ) (n : ℤ) (t : ℝ) : ℂ :=
  if n = 0 then
    biorthZeroFun D t
  else if t = (n : ℝ) then
    1
  else
    ((((-1 : ℝ) ^ n * (n : ℝ) * (t - D) * Real.sinc (Real.pi * t)) /
      (((n : ℝ) - D) * (t - (n : ℝ))) : ℝ) : ℂ)

theorem biorthFun_def (D : ℝ) (n : ℤ) (t : ℝ) :
    biorthFun D n t =
      if n = 0 then
        biorthZeroFun D t
      else if t = (n : ℝ) then
        1
      else
        ((((-1 : ℝ) ^ n * (n : ℝ) * (t - D) * Real.sinc (Real.pi * t)) /
          (((n : ℝ) - D) * (t - (n : ℝ))) : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
theorem biorthFun_apply (D : ℝ) (n : ℤ) (t : ℝ) :
    biorthFun D n t =
      if n = 0 then
        biorthZeroFun D t
      else if t = (n : ℝ) then
        1
      else
        ((((-1 : ℝ) ^ n * (n : ℝ) * (t - D) * Real.sinc (Real.pi * t)) /
          (((n : ℝ) - D) * (t - (n : ℝ))) : ℝ) : ℂ) :=
  rfl

/-- Algebraic decomposition of `G_n(t)` for `n ≠ 0` and `D ∉ ℤ`:
`G_n(t) = sinc(π(t - n)) + (D (-1)^n / (n - D)) sinc(π t)` for all `t : ℝ`. -/
theorem biorthFun_eq_sinc_add {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) {n : ℤ} (hn : n ≠ 0)
    (t : ℝ) :
    biorthFun D n t =
      ((Real.sinc (Real.pi * (t - (n : ℝ))) +
        (D * (-1 : ℝ) ^ n / ((n : ℝ) - D)) * Real.sinc (Real.pi * t) : ℝ) : ℂ) := by
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hnD : (n : ℝ) - D ≠ 0 := sub_not_int_ne_zero hD n
  simp only [biorthFun_apply, hn, ↓reduceIte]
  by_cases htn : t = (n : ℝ)
  · subst htn
    simp [sinc_pi_mul_int_eq n, hn]
  · simp only [htn, ↓reduceIte]
    congr 1
    have htn_sub : t - (n : ℝ) ≠ 0 := sub_ne_zero.mpr htn
    have hpi_tn : Real.pi * (t - (n : ℝ)) ≠ 0 := mul_ne_zero Real.pi_ne_zero htn_sub
    by_cases ht0 : t = 0
    · subst ht0
      simp only [zero_sub, mul_zero, Real.sinc_zero, mul_one]
      have hneg_pin : Real.pi * -(n : ℝ) = -(Real.pi * (n : ℝ)) := by ring
      rw [hneg_pin, Real.sinc_neg, sinc_pi_mul_int_eq n]
      simp only [hn, ↓reduceIte, zero_add]
      field_simp [hnR, hnD]
    · have hpit : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht0
      rw [Real.sinc_of_ne_zero hpi_tn, Real.sinc_of_ne_zero hpit, sin_pi_sub_int t n]
      field_simp [Real.pi_ne_zero, htn_sub, ht0, hnD]
      ring

/-- Entire holomorphic extension of `biorthFun D n` to `ℂ`. -/
@[expose] def biorthEntire (D : ℝ) (n : ℤ) (z : ℂ) : ℂ :=
  if n = 0 then
    Complex.sinc ((Real.pi : ℂ) * z) / (Real.sinc (Real.pi * D) : ℂ)
  else
    Complex.sinc ((Real.pi : ℂ) * (z - (n : ℂ))) +
      (((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ)) * Complex.sinc ((Real.pi : ℂ) * z)

theorem biorthEntire_def (D : ℝ) (n : ℤ) (z : ℂ) :
    biorthEntire D n z =
      if n = 0 then
        Complex.sinc ((Real.pi : ℂ) * z) / (Real.sinc (Real.pi * D) : ℂ)
      else
        Complex.sinc ((Real.pi : ℂ) * (z - (n : ℂ))) +
          (((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ)) * Complex.sinc ((Real.pi : ℂ) * z) :=
  rfl

@[simp, grind =]
theorem biorthEntire_apply (D : ℝ) (n : ℤ) (z : ℂ) :
    biorthEntire D n z =
      if n = 0 then
        Complex.sinc ((Real.pi : ℂ) * z) / (Real.sinc (Real.pi * D) : ℂ)
      else
        Complex.sinc ((Real.pi : ℂ) * (z - (n : ℂ))) +
          (((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ)) * Complex.sinc ((Real.pi : ℂ) * z) :=
  rfl

/-- `biorthEntire D n` restricts on `ℝ` to `biorthFun D n` whenever `D ∉ ℤ`. -/
theorem biorthEntire_ofReal {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) (n : ℤ) (t : ℝ) :
    biorthEntire D n (t : ℂ) = biorthFun D n t := by
  by_cases hn : n = 0
  · subst hn
    simp [biorthEntire_apply, biorthFun_apply, biorthZeroFun_apply, Complex.sinc_ofReal,
      ← Complex.ofReal_mul]
  · simp only [biorthEntire_apply, hn, ↓reduceIte, biorthFun_eq_sinc_add hD hn]
    have h1 : (Real.pi : ℂ) * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) := by push_cast; ring
    have h2 : (Real.pi : ℂ) * ((t : ℂ) - (n : ℂ)) = ((Real.pi * (t - (n : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, h2, Complex.sinc_ofReal, Complex.sinc_ofReal]
    push_cast
    ring

/-- Each `biorthEntire D n` is entire on `ℂ`. -/
theorem differentiable_biorthEntire (D : ℝ) (n : ℤ) : Differentiable ℂ (biorthEntire D n) := by
  by_cases hn : n = 0
  · subst hn
    have heq : biorthEntire D 0 =
        fun z : ℂ ↦ Complex.sinc ((Real.pi : ℂ) * z) / (Real.sinc (Real.pi * D) : ℂ) := by
      ext z; simp [biorthEntire_apply]
    rw [heq]
    exact (Complex.differentiable_sinc.comp (differentiable_id.const_mul (Real.pi : ℂ))).div_const _
  · have heq : biorthEntire D n =
        fun z : ℂ ↦ Complex.sinc ((Real.pi : ℂ) * (z - (n : ℂ))) +
          (((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ)) * Complex.sinc ((Real.pi : ℂ) * z) := by
      ext z; simp [biorthEntire_apply, hn]
    rw [heq]
    refine (Complex.differentiable_sinc.comp
      ((differentiable_id.sub_const (n : ℂ)).const_mul (Real.pi : ℂ))).add ?_
    exact (Complex.differentiable_sinc.comp
      (differentiable_id.const_mul (Real.pi : ℂ))).const_mul _

private lemma norm_complex_sinc_le_exp_im (w : ℂ) : ‖Complex.sinc w‖ ≤ Real.exp |w.im| := by
  by_cases hw : w = 0
  · simp [hw]
  · have hiw : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero hw
    let G : ℝ → ℂ := fun u ↦ Complex.exp (Complex.I * (u : ℂ) * w) / (Complex.I * w)
    have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt G (Complex.exp (Complex.I * (u : ℂ) * w)) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ) * w) (Complex.I * w) u := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I).mul_const w
      simpa [G, mul_div_cancel_right₀ _ hiw] using hlin.cexp.div_const (Complex.I * w)
    have hsinc_eq : Complex.sinc w =
        (2 : ℂ)⁻¹ * ∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * (u : ℂ) * w) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous _).intervalIntegrable (-1) 1), Complex.sinc_of_ne_zero hw]
      dsimp only [G]
      have harg1 : Complex.I * ((1 : ℝ) : ℂ) * w = w * Complex.I := by push_cast; ring
      have harg2 : Complex.I * ((-1 : ℝ) : ℂ) * w = (-w) * Complex.I := by push_cast; ring
      rw [← sub_div, harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg]
      have hnum : (Complex.cos w + Complex.sin w * Complex.I) -
          (Complex.cos w + -Complex.sin w * Complex.I) = 2 * Complex.sin w * Complex.I := by ring
      rw [hnum]
      field_simp [hw, Complex.I_ne_zero]
    rw [hsinc_eq, norm_mul, norm_inv, Complex.norm_ofNat]
    have hint : ‖∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * (u : ℂ) * w)‖ ≤
        Real.exp |w.im| * |1 - (-1 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      have hu_abs : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le, hu.2⟩
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre : (Complex.I * (u : ℂ) * w).re = -(u * w.im) := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre]
      calc -(u * w.im) ≤ |-(u * w.im)| := le_abs_self _
        _ = |u| * |w.im| := by rw [abs_neg, abs_mul]
        _ ≤ 1 * |w.im| := mul_le_mul_of_nonneg_right hu_abs (abs_nonneg _)
        _ = |w.im| := one_mul _
    have habs : |1 - (-1 : ℝ)| = 2 := by norm_num
    rw [habs] at hint
    calc (2 : ℝ)⁻¹ * ‖∫ u in (-1 : ℝ)..1, Complex.exp (Complex.I * (u : ℂ) * w)‖
        ≤ (2 : ℝ)⁻¹ * (Real.exp |w.im| * 2) := by gcongr
      _ = Real.exp |w.im| := by ring

/-- Exponential-type `π` bound for `biorthEntire D n` on `ℂ`. -/
theorem norm_biorthEntire_le (D : ℝ) (n : ℤ) :
    ∃ C : ℝ, ∀ z : ℂ, ‖biorthEntire D n z‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
  have him_pi : ∀ w : ℂ, |((Real.pi : ℂ) * w).im| = Real.pi * |w.im| := fun w ↦ by
    simp [Complex.mul_im, abs_mul, abs_of_pos Real.pi_pos]
  by_cases hn : n = 0
  · subst hn
    refine ⟨|Real.sinc (Real.pi * D)|⁻¹, fun z ↦ ?_⟩
    simp only [biorthEntire_apply, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs]
    rw [div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa [him_pi z] using norm_complex_sinc_le_exp_im ((Real.pi : ℂ) * z)
  · let a : ℝ := |D * (-1 : ℝ) ^ n / ((n : ℝ) - D)|
    refine ⟨1 + a, fun z ↦ ?_⟩
    simp only [biorthEntire_apply, hn, ↓reduceIte]
    have h1 : ‖Complex.sinc ((Real.pi : ℂ) * (z - (n : ℂ)))‖ ≤ Real.exp (Real.pi * |z.im|) := by
      have hb := norm_complex_sinc_le_exp_im ((Real.pi : ℂ) * (z - (n : ℂ)))
      have him : (z - (n : ℂ)).im = z.im := by simp
      simpa [him_pi, him] using hb
    have h2 : ‖Complex.sinc ((Real.pi : ℂ) * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
      simpa [him_pi z] using norm_complex_sinc_le_exp_im ((Real.pi : ℂ) * z)
    have ha : ‖(((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ))‖ = a := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    calc ‖Complex.sinc ((Real.pi : ℂ) * (z - (n : ℂ))) +
            (((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ)) * Complex.sinc ((Real.pi : ℂ) * z)‖
        ≤ ‖Complex.sinc ((Real.pi : ℂ) * (z - (n : ℂ)))‖ +
            ‖(((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ)) * Complex.sinc ((Real.pi : ℂ) * z)‖ :=
          norm_add_le _ _
      _ = ‖Complex.sinc ((Real.pi : ℂ) * (z - (n : ℂ)))‖ +
            a * ‖Complex.sinc ((Real.pi : ℂ) * z)‖ := by rw [norm_mul, ha]
      _ ≤ Real.exp (Real.pi * |z.im|) + a * Real.exp (Real.pi * |z.im|) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (1 + a) * Real.exp (Real.pi * |z.im|) := by ring

private lemma memLp_real_sinc_pi_shift (c : ℝ) :
    MemLp (fun t : ℝ ↦ (Real.sinc (Real.pi * (t - c)) : ℂ)) 2 volume := by
  have hsinc_base : MemLp (fun x : ℝ ↦ (Real.sinc x : ℂ)) 2 volume := by
    have hreal : MemLp Real.sinc 2 volume := memLp_two_sinc
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (Real.sinc x : ℂ)) volume :=
      (Complex.continuous_ofReal.comp Real.continuous_sinc).aestronglyMeasurable
    refine hreal.mono hmeas (.of_forall fun x ↦ ?_)
    simp [Complex.norm_real]
  have hpi0 : ENNReal.ofReal Real.pi ≠ 0 := (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
  have hmp_pi : MeasurePreserving (Real.pi * ·)
      (ENNReal.ofReal Real.pi • volume) (volume : Measure ℝ) := by
    refine ⟨measurable_const_mul Real.pi, ?_⟩
    have hmul_eq : (Real.pi * · : ℝ → ℝ) = (Real.pi • ·) := funext fun x ↦ smul_eq_mul Real.pi x
    calc Measure.map (Real.pi * ·) (ENNReal.ofReal Real.pi • volume)
        = Measure.map (Real.pi • ·) (ENNReal.ofReal Real.pi • volume) := by rw [hmul_eq]
      _ = ENNReal.ofReal Real.pi • Measure.map (Real.pi • ·) volume :=
          Measure.map_smul _ (measurable_const_mul Real.pi).aemeasurable
      _ = volume := by
          rw [Measure.map_addHaar_smul _ Real.pi_ne_zero, Module.finrank_self, pow_one,
            smul_smul, abs_inv, abs_of_pos Real.pi_pos,
            ← ENNReal.ofReal_mul Real.pi_pos.le, mul_inv_cancel₀ Real.pi_pos.ne',
            ENNReal.ofReal_one, one_smul]
  have hcomp_pi_smul : MemLp (fun u : ℝ ↦ (Real.sinc (Real.pi * u) : ℂ)) 2
      (ENNReal.ofReal Real.pi • volume) :=
    hsinc_base.comp_measurePreserving hmp_pi
  have hcomp_pi : MemLp (fun u : ℝ ↦ (Real.sinc (Real.pi * u) : ℂ)) 2 volume := by
    rw [MemLp] at hcomp_pi_smul ⊢
    rw [eLpNorm_smul_measure_of_ne_zero hpi0] at hcomp_pi_smul
    have h2 : (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by simp
    rw [h2, ENNReal.ofReal_rpow_of_pos Real.pi_pos] at hcomp_pi_smul
    have hrt0 : ENNReal.ofReal (Real.pi ^ (1 / 2 : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos Real.pi_pos _)).ne'
    by_contra htop
    rw [not_lt_top_iff.mp htop, smul_eq_mul, ENNReal.mul_top hrt0] at hcomp_pi_smul
    exact lt_irrefl ⊤ hcomp_pi_smul
  have hcomp_shift : MemLp (fun t : ℝ ↦ (Real.sinc (Real.pi * (t - c)) : ℂ)) 2 volume := by
    have heq : (fun t : ℝ ↦ (Real.sinc (Real.pi * (t - c)) : ℂ)) =
        (fun u : ℝ ↦ (Real.sinc (Real.pi * u) : ℂ)) ∘ fun t : ℝ ↦ t - c := rfl
    rw [heq]
    exact hcomp_pi.comp_measurePreserving (measurePreserving_sub_right volume c)
  exact hcomp_shift

/-- Each `biorthFun D n` belongs to `L²(ℝ)` for `D ∉ ℤ`. -/
theorem biorthFun_memLp_two {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) (n : ℤ) :
    MemLp (biorthFun D n) 2 volume := by
  have hs0 : MemLp (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ)) 2 volume := by
    simpa using memLp_real_sinc_pi_shift 0
  by_cases hn : n = 0
  · subst hn
    have heq : biorthFun D 0 =
        (((Real.sinc (Real.pi * D))⁻¹ : ℝ) : ℂ) •
          fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ) := by
      ext t
      simp [biorthFun_apply, biorthZeroFun_apply, div_eq_mul_inv, mul_comm, smul_eq_mul]
    rw [heq]
    exact hs0.const_smul (((Real.sinc (Real.pi * D))⁻¹ : ℝ) : ℂ)
  · have heq : biorthFun D n =
        (fun t : ℝ ↦ (Real.sinc (Real.pi * (t - (n : ℝ))) : ℂ)) +
          (((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ)) •
            fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ) := by
      ext t
      rw [biorthFun_eq_sinc_add hD hn t]
      simp [smul_eq_mul]
    rw [heq]
    exact (memLp_real_sinc_pi_shift (n : ℝ)).add
      (hs0.const_smul (((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ)))

private lemma isBandLimited_real_sinc_pi_shift (c : ℝ) :
    MeasureTheory.IsBandLimited Real.pi (fun t : ℝ ↦ (Real.sinc (Real.pi * (t - c)) : ℂ)) := by
  let scale : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  let spec : ℝ → ℂ := (Set.Icc (-Real.pi) Real.pi).indicator
    fun ξ : ℝ ↦ (scale : ℂ) * Complex.exp (-Complex.I * (c : ℂ) * (ξ : ℂ))
  have hcont : Continuous
      (fun ξ : ℝ ↦ (scale : ℂ) * Complex.exp (-Complex.I * (c : ℂ) * (ξ : ℂ))) := by
    fun_prop
  have hint : Integrable spec volume :=
    (hcont.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hmem : MemLp spec 2 volume := by
    have hbdd : ∀ ξ : ℝ, ‖spec ξ‖ ≤ (Set.Icc (-Real.pi) Real.pi).indicator (fun _ ↦ scale) ξ := by
      intro ξ
      by_cases hm : ξ ∈ Set.Icc (-Real.pi) Real.pi
      · simp only [spec, Set.indicator_of_mem hm, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ scale)]
        have hexp : ‖Complex.exp (-Complex.I * (c : ℂ) * (ξ : ℂ))‖ = 1 := by
          rw [show -Complex.I * (c : ℂ) * (ξ : ℂ) = ((-(c * ξ) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [hexp, mul_one]
      · simp [spec, hm]
    have hconst_mem : MemLp ((Set.Icc (-Real.pi) Real.pi).indicator (fun _ : ℝ ↦ scale)) 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
        (memLp_const scale)
    exact hconst_mem.mono' hint.aestronglyMeasurable (.of_forall hbdd)
  rw [MeasureTheory.isBandLimited_def]
  refine ⟨hmem.toLp spec, ?_, ?_⟩
  · filter_upwards [hmem.coeFn_toLp] with ξ hξ hlt
    rw [hξ]
    refine Set.indicator_of_notMem (fun hm ↦ ?_) _
    have habs : ‖ξ‖ ≤ Real.pi := by rw [Real.norm_eq_abs, abs_le]; exact hm
    linarith
  · filter_upwards [hint.coeFn_bochnerPlancherelEquiv_symm_toLp hmem] with t ht
    rw [ht, bochnerFourierInv_apply, Module.finrank_self, Nat.cast_one]
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hscale_sq : ((scale : ℂ)) * ((scale : ℂ)) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by
      dsimp only [scale]
      rw [← Complex.ofReal_mul, ← Real.rpow_add h2pi_pos,
        show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -(1 : ℝ) by ring, Real.rpow_neg_one]
    have hint_eq : (∫ ξ : ℝ,
        Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) • spec ξ) =
        (scale : ℂ) * ∫ ξ in Set.Icc (-Real.pi) Real.pi,
          Complex.exp (((t - c : ℝ) : ℂ) * (ξ : ℂ) * Complex.I) := by
      have hind : (fun ξ : ℝ ↦ Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) • spec ξ) =
          (Set.Icc (-Real.pi) Real.pi).indicator (fun ξ : ℝ ↦
            Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) *
              ((scale : ℂ) * Complex.exp (-Complex.I * (c : ℂ) * (ξ : ℂ)))) := by
        ext ξ
        by_cases hm : ξ ∈ Set.Icc (-Real.pi) Real.pi
        · simp [spec, hm, smul_eq_mul]
        · simp [spec, hm]
      rw [hind, integral_indicator measurableSet_Icc, ← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Icc (.of_forall fun ξ _ ↦ ?_)
      have hinner_rt : ⟪ξ, t⟫_ℝ = t * ξ := by simp
      have harg : (⟪ξ, t⟫_ℝ : ℂ) * Complex.I + -Complex.I * (c : ℂ) * (ξ : ℂ) =
          ((t - c : ℝ) : ℂ) * (ξ : ℂ) * Complex.I := by
        rw [hinner_rt]
        push_cast
        ring
      calc Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) *
              ((scale : ℂ) * Complex.exp (-Complex.I * (c : ℂ) * (ξ : ℂ)))
          = (scale : ℂ) * (Complex.exp ((⟪ξ, t⟫_ℝ : ℂ) * Complex.I) *
              Complex.exp (-Complex.I * (c : ℂ) * (ξ : ℂ))) := by ring
        _ = (scale : ℂ) * Complex.exp (((t - c : ℝ) : ℂ) * (ξ : ℂ) * Complex.I) := by
            rw [← Complex.exp_add, harg]
    have hIcc_int : (∫ ξ in Set.Icc (-Real.pi) Real.pi,
        Complex.exp (((t - c : ℝ) : ℂ) * (ξ : ℂ) * Complex.I)) =
        ((2 * Real.pi * Real.sinc (Real.pi * (t - c)) : ℝ) : ℂ) := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      by_cases htc : t - c = 0
      · simp [htc]; ring
      · set a : ℂ := ((t - c : ℝ) : ℂ) * Complex.I
        have ha_ne : a ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr htc) Complex.I_ne_zero
        let F : ℝ → ℂ := fun ξ ↦ Complex.exp ((ξ : ℂ) * a) / a
        have hd : ∀ ξ ∈ Set.uIcc (-Real.pi) Real.pi,
            HasDerivAt F (Complex.exp (((t - c : ℝ) : ℂ) * (ξ : ℂ) * Complex.I)) ξ := fun ξ _ ↦ by
          have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * a) a ξ := by
            simpa using Complex.ofRealCLM.hasDerivAt.mul_const a
          have hexp_d : HasDerivAt F (Complex.exp ((ξ : ℂ) * a) * a / a) ξ :=
            ((Complex.hasDerivAt_exp _).comp ξ hlin).div_const a
          refine hexp_d.congr_deriv ?_
          rw [mul_div_cancel_right₀ _ ha_ne]
          congr 1
          dsimp only [a]
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable (-Real.pi) Real.pi)]
        dsimp only [F, a]
        have ha1 : (Real.pi : ℂ) * (((t - c : ℝ) : ℂ) * Complex.I) =
            ((Real.pi * (t - c) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have ha2 : ((-Real.pi : ℝ) : ℂ) * (((t - c : ℝ) : ℂ) * Complex.I) =
            ((-(Real.pi * (t - c)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [← sub_div, ha1, ha2, Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        set z : ℂ := ((Real.pi * (t - c) : ℝ) : ℂ)
        have hz_ne : z ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero htc)
        have hnum : (Complex.cos z + Complex.sin z * Complex.I) -
            (Complex.cos z + -Complex.sin z * Complex.I) = 2 * Complex.sin z * Complex.I := by ring
        rw [hnum, Complex.ofReal_mul, ← Complex.sinc_ofReal, Complex.sinc_of_ne_zero hz_ne]
        dsimp only [z]
        push_cast
        field_simp [Complex.I_ne_zero, Real.pi_ne_zero, show (t : ℂ) - (c : ℂ) ≠ 0 by
          exact_mod_cast htc]
    rw [hint_eq, hIcc_int, Complex.real_smul, ← mul_assoc, hscale_sq]
    push_cast
    field_simp [h2pi_pos.ne']

/-- Paley–Wiener band-limitedness (`main.tex:473`): `biorthFun D n` is `π`-band-limited on `ℝ`. -/
theorem biorthFun_isBandLimited {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) (n : ℤ) :
    MeasureTheory.IsBandLimited Real.pi (biorthFun D n) := by
  have hs0 : MeasureTheory.IsBandLimited Real.pi
      (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ)) := by
    simpa using isBandLimited_real_sinc_pi_shift 0
  by_cases hn : n = 0
  · subst hn
    have heq : biorthFun D 0 =
        (((Real.sinc (Real.pi * D))⁻¹ : ℝ) : ℂ) •
          fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ) := by
      ext t
      simp [biorthFun_apply, biorthZeroFun_apply, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact hs0.smul _
  · have heq : biorthFun D n =
        (fun t : ℝ ↦ (Real.sinc (Real.pi * (t - (n : ℝ))) : ℂ)) +
          (((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ)) •
            fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ) := by
      ext t
      rw [biorthFun_eq_sinc_add hD hn t]
      simp [smul_eq_mul]
    rw [heq]
    exact (isBandLimited_real_sinc_pi_shift (n : ℝ)).add (hs0.smul _)

/-- The `n`-th biorthogonal function viewed as an element of `PaleyWienerSpace (piCube 1)`. -/
@[expose] def biorthPW (D : ℝ) (n : ℤ) : PaleyWienerSpace (piCube 1) :=
  if n = 0 then
    (((Real.sinc (Real.pi * D))⁻¹ : ℝ) : ℂ) • sincShiftPW 0
  else
    sincShiftPW (EuclideanSpace.single 0 (n : ℝ)) +
      (((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ)) • sincShiftPW 0

theorem biorthPW_def (D : ℝ) (n : ℤ) :
    biorthPW D n =
      if n = 0 then
        (((Real.sinc (Real.pi * D))⁻¹ : ℝ) : ℂ) • sincShiftPW 0
      else
        sincShiftPW (EuclideanSpace.single 0 (n : ℝ)) +
          (((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ)) • sincShiftPW 0 :=
  rfl

@[simp, grind =]
theorem biorthPW_apply (D : ℝ) (n : ℤ) :
    biorthPW D n =
      if n = 0 then
        (((Real.sinc (Real.pi * D))⁻¹ : ℝ) : ℂ) • sincShiftPW 0
      else
        sincShiftPW (EuclideanSpace.single 0 (n : ℝ)) +
          (((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ)) • sincShiftPW 0 :=
  rfl

private lemma sincShiftPW_single_apply (c t : ℝ) :
    (sincShiftPW (EuclideanSpace.single (0 : Fin 1) c)) (EuclideanSpace.single (0 : Fin 1) t) =
      (Real.sinc (Real.pi * (t - c)) : ℂ) := by
  rw [sincShiftPW_apply]
  congr 1
  simp [baileySINC_apply, EuclideanSpace.single]

/-- For `D ∉ ℤ`, evaluating `biorthPW D n` at `e₀ t` recovers `biorthFun D n t` for all `t : ℝ`. -/
theorem biorthPW_apply_single {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) (n : ℤ) (t : ℝ) :
    (biorthPW D n) (EuclideanSpace.single (0 : Fin 1) t) = biorthFun D n t := by
  have hpi1 : volume (piCube 1) ≠ ⊤ :=
    PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure inferInstance
  by_cases hn : n = 0
  · subst hn
    simp only [biorthPW_apply, ↓reduceIte, biorthFun_apply, biorthZeroFun_apply]
    rw [PaleyWienerSpace.coe_apply_eq_eval, PaleyWienerSpace.eval_smul hpi1,
      ← PaleyWienerSpace.coe_apply_eq_eval,
      show (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single (0 : Fin 1) (0 : ℝ) by
        ext i; simp,
      sincShiftPW_single_apply, sub_zero, div_eq_mul_inv]
    push_cast
    ring
  · simp only [biorthPW_apply, hn, ↓reduceIte]
    rw [PaleyWienerSpace.coe_apply_eq_eval, PaleyWienerSpace.eval_add hpi1,
      PaleyWienerSpace.eval_smul hpi1, ← PaleyWienerSpace.coe_apply_eq_eval,
      ← PaleyWienerSpace.coe_apply_eq_eval, sincShiftPW_single_apply,
      show (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single (0 : Fin 1) (0 : ℝ) by
        ext i; simp,
      sincShiftPW_single_apply, sub_zero, biorthFun_eq_sinc_add hD hn t]
    push_cast
    ring

/-- Evaluation of `biorthFun D n` at the perturbed nodes `singleNodePerturbSeq D m`:
`G_n(t_m) = δ_{n, m}` (`main.tex:473`). -/
theorem biorthFun_singleNodePerturbSeq {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) (n m : ℤ) :
    biorthFun D n (singleNodePerturbSeq D m) = if n = m then 1 else 0 := by
  have hsincD : Real.sinc (Real.pi * D) ≠ 0 := sinc_pi_mul_ne_zero_of_not_int hD
  by_cases hn : n = 0
  · subst hn
    simp only [biorthFun_apply, ↓reduceIte, biorthZeroFun_apply]
    by_cases hm : m = 0
    · subst hm
      simp [div_self hsincD]
    · have h0m : (0 : ℤ) ≠ m := Ne.symm hm
      simp only [h0m, ↓reduceIte]
      rw [singleNodePerturbSeq_of_ne_zero D hm, sinc_pi_mul_int_eq m]
      simp [hm]
  · rw [biorthFun_eq_sinc_add hD hn]
    by_cases hm : m = 0
    · subst hm
      simp only [hn, ↓reduceIte, singleNodePerturbSeq_zero]
      have hsinD : Real.sin (Real.pi * (D - (n : ℝ))) =
          (-1 : ℝ) ^ n * Real.sin (Real.pi * D) := sin_pi_sub_int D n
      have hpiD : Real.pi * D ≠ 0 := mul_ne_zero Real.pi_ne_zero (not_int_ne_zero hD)
      have hDn : D - (n : ℝ) ≠ 0 := sub_ne_zero.mpr (hD n)
      have hpiDn : Real.pi * (D - (n : ℝ)) ≠ 0 := mul_ne_zero Real.pi_ne_zero hDn
      rw [Real.sinc_of_ne_zero hpiDn, Real.sinc_of_ne_zero hpiD, hsinD]
      have hzero : ((-1 : ℝ) ^ n * Real.sin (Real.pi * D)) / (Real.pi * (D - (n : ℝ))) +
          D * (-1 : ℝ) ^ n / ((n : ℝ) - D) * (Real.sin (Real.pi * D) / (Real.pi * D)) = 0 := by
        have hnD : (n : ℝ) - D ≠ 0 := sub_not_int_ne_zero hD n
        field_simp [Real.pi_ne_zero, not_int_ne_zero hD, hpiD, hDn, hnD]
        ring
      rw [hzero, Complex.ofReal_zero]
    · rw [singleNodePerturbSeq_of_ne_zero D hm, sinc_pi_mul_int_eq m]
      simp only [hm, ↓reduceIte, mul_zero, add_zero]
      rw [show Real.pi * ((m : ℝ) - (n : ℝ)) = Real.pi * ((m - n : ℤ) : ℝ) by
        push_cast; ring, sinc_pi_mul_int_eq (m - n)]
      by_cases hnm : n = m
      · subst hnm; simp
      · have hsub : m - n ≠ 0 := sub_ne_zero.mpr (Ne.symm hnm)
        simp [hnm, hsub]

private lemma sincShiftPW_eq_scalarKer (t : EuclideanSpace ℝ (Fin 1)) :
    sincShiftPW t = RKHS.scalarKer (PaleyWienerSpace (piCube 1)) t :=
  RKHS.coeCLM_injective (funext fun x ↦ by
    change (sincShiftPW t) x = (RKHS.scalarKer (PaleyWienerSpace (piCube 1)) t) x
    rw [sincShiftPW_apply, scalarKer_piCube])

/-- Biorthogonality in `PaleyWienerSpace (piCube 1)` (`main.tex:473`):
`⟪biorthPW D n, sincShiftPW (e₀ (t_m))⟫_ℂ = if n = m then 1 else 0`. -/
theorem biorthPW_inner_sincShiftPW {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) (n m : ℤ) :
    ⟪biorthPW D n, sincShiftPW (EuclideanSpace.single 0 (singleNodePerturbSeq D m))⟫_ℂ =
      if n = m then 1 else 0 := by
  have h1 : ⟪sincShiftPW (EuclideanSpace.single 0 (singleNodePerturbSeq D m)),
      biorthPW D n⟫_ℂ = (biorthPW D n) (EuclideanSpace.single 0 (singleNodePerturbSeq D m)) := by
    rw [sincShiftPW_eq_scalarKer, RKHS.inner_scalarKer_left, PaleyWienerSpace.coe_apply_eq_eval]
  rw [← inner_conj_symm, h1, biorthPW_apply_single hD n, biorthFun_singleNodePerturbSeq hD n m]
  split_ifs <;> simp

/-- Biorthogonality with `sincShiftPW` on the left (`main.tex:473`). -/
theorem sincShiftPW_inner_biorthPW {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) (n m : ℤ) :
    ⟪sincShiftPW (EuclideanSpace.single 0 (singleNodePerturbSeq D m)), biorthPW D n⟫_ℂ =
      if n = m then 1 else 0 := by
  rw [← inner_conj_symm, biorthPW_inner_sincShiftPW hD n m]
  split_ifs <;> simp

/-- Gram / biorthogonal matrix entry `B_{mn} = ⟪G_n, G_m⟫_ℂ` (`main.tex:475–477`). -/
@[expose] def biorthMatrix (D : ℝ) (m n : ℤ) : ℂ :=
  ⟪biorthPW D n, biorthPW D m⟫_ℂ

theorem biorthMatrix_def (D : ℝ) (m n : ℤ) :
    biorthMatrix D m n = ⟪biorthPW D n, biorthPW D m⟫_ℂ :=
  rfl

@[simp, grind =]
theorem biorthMatrix_apply (D : ℝ) (m n : ℤ) :
    biorthMatrix D m n = ⟪biorthPW D n, biorthPW D m⟫_ℂ :=
  rfl

private lemma inner_sincShiftPW_single_left {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ))
    (c : ℝ) (m : ℤ) :
    ⟪sincShiftPW (EuclideanSpace.single 0 c), biorthPW D m⟫_ℂ = biorthFun D m c := by
  rw [sincShiftPW_eq_scalarKer, RKHS.inner_scalarKer_left, biorthPW_apply_single hD m c]

/-- Symmetry `B_{mn} = B_{nm}` of the real-valued biorthogonal Gram matrix. -/
theorem biorthMatrix_symm {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) (m n : ℤ) :
    biorthMatrix D m n = biorthMatrix D n m := by
  have h0_eq : (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 (0 : ℝ) := by ext i; simp
  rw [biorthMatrix_apply, biorthMatrix_apply, ← inner_conj_symm]
  by_cases hm : m = 0
  · subst hm
    rw [biorthPW_apply]
    simp only [↓reduceIte]
    rw [inner_smul_left, h0_eq, inner_sincShiftPW_single_left hD]
    by_cases hn : n = 0
    · subst hn; simp [biorthFun_apply, biorthZeroFun_apply]
    · rw [biorthFun_eq_sinc_add hD hn 0]; simp
  · rw [biorthPW_apply]
    simp only [hm, ↓reduceIte]
    rw [inner_add_left, inner_smul_left, h0_eq,
      inner_sincShiftPW_single_left hD, inner_sincShiftPW_single_left hD]
    by_cases hn : n = 0
    · subst hn; simp [biorthFun_apply, biorthZeroFun_apply]
    · rw [biorthFun_eq_sinc_add hD hn (m : ℝ), biorthFun_eq_sinc_add hD hn 0]; simp

/-- Exact formula `(i)` (`main.tex:475`): for `m ≠ 0` and `D ∉ ℤ`,
`B_{m, 0} = (D * (-1)^m) / (sinc(π D) * (m - D))`. -/
theorem biorthMatrix_zero_right {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) {m : ℤ} (hm : m ≠ 0) :
    biorthMatrix D m 0 =
      (((D * (-1 : ℝ) ^ m) / (Real.sinc (Real.pi * D) * ((m : ℝ) - D)) : ℝ) : ℂ) := by
  have hsincD : Real.sinc (Real.pi * D) ≠ 0 := sinc_pi_mul_ne_zero_of_not_int hD
  have h0_eq : (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 (0 : ℝ) := by ext i; simp
  rw [biorthMatrix_apply, biorthPW_apply]
  simp only [↓reduceIte]
  rw [inner_smul_left, h0_eq, inner_sincShiftPW_single_left hD 0 m, biorthFun_eq_sinc_add hD hm 0]
  simp only [mul_zero, Real.sinc_zero, mul_one,
    show Real.pi * (0 - (m : ℝ)) = -(Real.pi * (m : ℝ)) by ring,
    Real.sinc_neg, sinc_pi_mul_int_eq m, hm, ↓reduceIte, zero_add]
  rw [Complex.conj_ofReal]
  have hne_mD : ((m : ℝ) - D : ℂ) ≠ 0 := by exact_mod_cast sub_not_int_ne_zero hD m
  have hsincDC : (Real.sinc (Real.pi * D) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsincD
  push_cast
  field_simp [hsincDC, hne_mD]

/-- Exact formula `(ii)` (`main.tex:476`): for `D ∉ ℤ`,
`B_{0, 0} = 1 / sinc^2(π D)`. -/
theorem biorthMatrix_zero_zero {D : ℝ} (_hD : ∀ k : ℤ, D ≠ (k : ℝ)) :
    biorthMatrix D 0 0 = (((1 / (Real.sinc (Real.pi * D)) ^ 2 : ℝ) : ℂ)) := by
  have h0_eq : (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 (0 : ℝ) := by ext i; simp
  rw [biorthMatrix_apply, biorthPW_apply]
  simp only [↓reduceIte]
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hker0 : ⟪sincShiftPW (0 : EuclideanSpace ℝ (Fin 1)), sincShiftPW 0⟫_ℂ = 1 := by
    rw [sincShiftPW_eq_scalarKer, RKHS.inner_scalarKer_left, ← sincShiftPW_eq_scalarKer,
      h0_eq, sincShiftPW_single_apply, sub_self, mul_zero, Real.sinc_zero, Complex.ofReal_one]
  rw [hker0]
  push_cast
  ring

/-- Exact formula `(iii)` (`main.tex:477`): for `m ≠ 0`, `n ≠ 0`, and `D ∉ ℤ`,
`B_{m, n} = δ_{n, m} + (D^2 * (-1)^(n + m)) / ((n - D) * (m - D))`. -/
theorem biorthMatrix_of_ne_zero {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) {m n : ℤ}
    (hm : m ≠ 0) (hn : n ≠ 0) :
    biorthMatrix D m n =
      (if n = m then 1 else 0) +
        (((D ^ 2 * (-1 : ℝ) ^ (n + m)) / (((n : ℝ) - D) * ((m : ℝ) - D)) : ℝ) : ℂ) := by
  have h0_eq : (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 (0 : ℝ) := by ext i; simp
  rw [biorthMatrix_apply, biorthPW_apply]
  simp only [hn, ↓reduceIte]
  rw [inner_add_left, inner_smul_left, h0_eq,
    inner_sincShiftPW_single_left hD (n : ℝ) m, inner_sincShiftPW_single_left hD 0 m,
    biorthFun_eq_sinc_add hD hm (n : ℝ), biorthFun_eq_sinc_add hD hm 0]
  have h1 : Real.sinc (Real.pi * ((n : ℝ) - (m : ℝ))) = if n = m then 1 else 0 := by
    rw [show Real.pi * ((n : ℝ) - (m : ℝ)) = Real.pi * ((n - m : ℤ) : ℝ) by push_cast; ring,
      sinc_pi_mul_int_eq (n - m)]
    by_cases hnm : n = m
    · subst hnm; simp
    · have hsub : n - m ≠ 0 := sub_ne_zero.mpr hnm
      simp [hnm, hsub]
  have h2 : Real.sinc (Real.pi * (n : ℝ)) = 0 := by
    rw [sinc_pi_mul_int_eq n]
    simp [hn]
  have h3 : Real.sinc (Real.pi * (0 - (m : ℝ))) = 0 := by
    rw [show Real.pi * (0 - (m : ℝ)) = -(Real.pi * (m : ℝ)) by ring,
      Real.sinc_neg, sinc_pi_mul_int_eq m]
    simp [hm]
  rw [h1, h2, h3]
  simp only [mul_zero, add_zero, Real.sinc_zero, mul_one, zero_add]
  have hpow : (-1 : ℂ) ^ (n + m) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ m :=
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0) n m
  have hconj_n : (starRingEnd ℂ) (((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ)) =
      (((D * (-1 : ℝ) ^ n / ((n : ℝ) - D) : ℝ) : ℂ)) := Complex.conj_ofReal _
  rw [hconj_n]
  have hne_nD : ((n : ℂ) - (D : ℂ)) ≠ 0 := by exact_mod_cast sub_not_int_ne_zero hD n
  have hne_mD : ((m : ℂ) - (D : ℂ)) ≠ 0 := by exact_mod_cast sub_not_int_ne_zero hD m
  by_cases hnm : n = m
  · subst hnm
    simp only [↓reduceIte]
    push_cast
    rw [hpow]
    field_simp [hne_nD]
  · simp only [hnm, ↓reduceIte, zero_add]
    push_cast
    rw [hpow]
    field_simp [hne_nD, hne_mD]
    ring

private lemma not_summable_int_inv_sub {c : ℝ} (hc : ∀ k : ℤ, c ≠ (k : ℝ)) :
    ¬ Summable (fun m : ℤ ↦ (|(m : ℝ) - c|)⁻¹) := by
  intro hsumm
  have hnat : Summable (fun k : ℕ ↦ (|((k : ℤ) : ℝ) - c|)⁻¹) :=
    hsumm.comp_injective Int.ofNat_injective
  have htail : Summable (fun k : ℕ ↦ (|(((k + 1 : ℕ) : ℤ) : ℝ) - c|)⁻¹) :=
    (summable_nat_add_iff 1).mpr hnat
  have hharm : Summable (fun k : ℕ ↦ ((1 + |c|)⁻¹) * ((k + 1 : ℝ)⁻¹)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) htail
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have habs_pos : 0 < |(((k + 1 : ℕ) : ℤ) : ℝ) - c| :=
      abs_pos.mpr (sub_ne_zero.mpr (hc (k + 1 : ℕ)).symm)
    have habs : |(((k + 1 : ℕ) : ℤ) : ℝ) - c| ≤ (1 + |c|) * ((k : ℝ) + 1) := by
      push_cast
      calc |(k : ℝ) + 1 - c| ≤ |(k : ℝ) + 1| + |c| := abs_sub _ _
        _ = (k : ℝ) + 1 + |c| := by rw [abs_of_pos hk1]
        _ ≤ (k : ℝ) + 1 + |c| * ((k : ℝ) + 1) := by nlinarith [abs_nonneg c]
        _ = (1 + |c|) * ((k : ℝ) + 1) := by ring
    calc ((1 + |c|)⁻¹) * ((k + 1 : ℝ)⁻¹)
        = ((1 + |c|) * ((k : ℝ) + 1))⁻¹ := by
          rw [mul_inv_rev, mul_comm]
      _ ≤ (|(((k + 1 : ℕ) : ℤ) : ℝ) - c|)⁻¹ :=
          inv_anti₀ habs_pos habs
  have hharm' : Summable (fun k : ℕ ↦ (k + 1 : ℝ)⁻¹) := by
    have hpos : (1 + |c|) ≠ 0 := by positivity
    simpa [mul_inv_cancel_left₀ hpos] using hharm.mul_left (1 + |c|)
  have hharm'' : Summable (fun k : ℕ ↦ ((k : ℝ))⁻¹) := by
    have hshift : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹) := by
      simpa [Nat.cast_add, Nat.cast_one] using hharm'
    exact (summable_nat_add_iff 1).mp hshift
  exact Real.not_summable_natCast_inv hharm''

/-- Row `0` of `biorthMatrix D` is not in $\ell^1(\mathbb{Z})$ (`main.tex:480`). -/
theorem biorthMatrix_row_zero_not_summable_norm {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) :
    ¬ Summable (fun m : ℤ ↦ ‖biorthMatrix D 0 m‖) := by
  intro hsumm
  have hD0 : D ≠ 0 := not_int_ne_zero hD
  have hsincD : Real.sinc (Real.pi * D) ≠ 0 := sinc_pi_mul_ne_zero_of_not_int hD
  let c : ℝ := |D| / |Real.sinc (Real.pi * D)|
  have hc_pos : 0 < c := by positivity
  have hinv_summ : Summable (fun m : ℤ ↦ (|(m : ℝ) - D|)⁻¹) := by
    have hscaled : Summable (fun m : ℤ ↦ c * (|(m : ℝ) - D|)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hsumm
      by_cases hm : m = 0
      · subst hm
        rw [biorthMatrix_zero_zero hD, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_one,
          abs_pow]
        simp only [Int.cast_zero, zero_sub, abs_neg]
        dsimp only [c]
        have hsinc_le1 : |Real.sinc (Real.pi * D)| ≤ 1 := Real.abs_sinc_le_one (Real.pi * D)
        rw [div_mul_eq_mul_div, mul_inv_cancel₀ (abs_ne_zero.mpr hD0), one_div, one_div]
        exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg (Real.sinc (Real.pi * D))])
      · rw [biorthMatrix_symm hD 0 m, biorthMatrix_zero_right hD hm, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
          mul_one]
        dsimp only [c]
        ring_nf
        exact le_rfl
    simpa [inv_mul_cancel_left₀ hc_pos.ne'] using hscaled.mul_left c⁻¹
  exact not_summable_int_inv_sub hD hinv_summ

/-- Every row `n : ℤ` of `biorthMatrix D` fails to belong to $\ell^1(\mathbb{Z})$
(`main.tex:480`). -/
theorem biorthMatrix_row_not_summable_norm {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) (n : ℤ) :
    ¬ Summable (fun m : ℤ ↦ ‖biorthMatrix D n m‖) := by
  by_cases hn : n = 0
  · subst hn; exact biorthMatrix_row_zero_not_summable_norm hD
  · intro hsumm
    have hD0 : D ≠ 0 := not_int_ne_zero hD
    have hnD : (n : ℝ) - D ≠ 0 := sub_not_int_ne_zero hD n
    let c : ℝ := D ^ 2 / |(n : ℝ) - D|
    have hc_pos : 0 < c := by positivity
    have hinv_summ : Summable (fun m : ℤ ↦ (|(m : ℝ) - D|)⁻¹) := by
      have hdiff_summ : Summable (fun m : ℤ ↦
          ‖biorthMatrix D n m‖ +
            (if m = 0 ∨ m = n then c * (|(m : ℝ) - D|)⁻¹ else 0)) := by
        refine hsumm.add ?_
        have hfin_set : ({0, n} : Set ℤ).Finite := by simp
        refine summable_of_ne_finset_zero (s := hfin_set.toFinset) fun m hm ↦ ?_
        simp only [Set.Finite.mem_toFinset, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
        simp only [hm, ↓reduceIte]
      have hscaled : Summable (fun m : ℤ ↦ c * (|(m : ℝ) - D|)⁻¹) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hdiff_summ
        by_cases hm0 : m = 0
        · subst hm0
          simp only [true_or, ↓reduceIte, le_add_iff_nonneg_left, norm_nonneg]
        · by_cases hmn : m = n
          · subst hmn
            simp only [or_true, ↓reduceIte, le_add_iff_nonneg_left, norm_nonneg]
          · have hnot : ¬ (m = 0 ∨ m = n) := not_or.mpr ⟨hm0, hmn⟩
            simp only [hnot, ↓reduceIte, add_zero]
            rw [biorthMatrix_symm hD n m, biorthMatrix_of_ne_zero hD hm0 hn]
            have hnm : n ≠ m := Ne.symm hmn
            simp only [hnm, ↓reduceIte, zero_add, Complex.norm_real, Real.norm_eq_abs, abs_div,
              abs_mul, abs_sq, abs_zpow, abs_neg, abs_one, one_zpow, mul_one]
            dsimp only [c]
            ring_nf
            exact le_rfl
      simpa [inv_mul_cancel_left₀ hc_pos.ne'] using hscaled.mul_left c⁻¹
    exact not_summable_int_inv_sub hD hinv_summ

private lemma biorthMatrix_isReal {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ)) (n m : ℤ) :
    ((biorthMatrix D n m).re : ℂ) = biorthMatrix D n m := by
  by_cases hn : n = 0
  · subst hn
    by_cases hm : m = 0
    · subst hm
      rw [biorthMatrix_zero_zero hD, Complex.ofReal_re]
    · rw [biorthMatrix_symm hD 0 m, biorthMatrix_zero_right hD hm, Complex.ofReal_re]
  · by_cases hm : m = 0
    · subst hm
      rw [biorthMatrix_zero_right hD hn, Complex.ofReal_re]
    · rw [biorthMatrix_symm hD n m, biorthMatrix_of_ne_zero hD hm hn]
      split_ifs <;>
        simp only [zero_add, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_re]

/-- `biorthMatrix D` does not act boundedly on $\ell^\infty(\mathbb{Z})$ (`main.tex:480–484`):
for any `D ∉ ℤ` and any `eps > 0`, there exists a sequence `err : ℤ → ℂ` with `‖err m‖ = eps`
for all `m : ℤ` such that the `0`-th coordinate series `∑' m : ℤ, B_{0, m} * err_m` diverges. -/
theorem biorthMatrix_unbounded_on_linfty {D : ℝ} (hD : ∀ k : ℤ, D ≠ (k : ℝ))
    {eps : ℝ} (heps : 0 < eps) :
    ∃ err : ℤ → ℂ, (∀ m : ℤ, ‖err m‖ = eps) ∧
      ¬ Summable (fun m : ℤ ↦ biorthMatrix D 0 m * err m) := by
  let sgn : ℤ → ℝ := fun m ↦ if 0 ≤ (biorthMatrix D 0 m).re then 1 else -1
  let err : ℤ → ℂ := fun m ↦ ((eps * sgn m : ℝ) : ℂ)
  refine ⟨err, fun m ↦ ?_, fun hsumm ↦ ?_⟩
  · dsimp only [err, sgn]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos heps]
    split_ifs <;> norm_num
  · have hre_summ : Summable (fun m : ℤ ↦ (biorthMatrix D 0 m * err m).re) :=
      Complex.reCLM.summable hsumm
    have hprod : ∀ m : ℤ, (biorthMatrix D 0 m * err m).re = eps * ‖biorthMatrix D 0 m‖ := by
      intro m
      have hreal := biorthMatrix_isReal hD 0 m
      have hnorm : ‖biorthMatrix D 0 m‖ = |(biorthMatrix D 0 m).re| := by
        calc ‖biorthMatrix D 0 m‖ = ‖((biorthMatrix D 0 m).re : ℂ)‖ := by rw [hreal]
          _ = |(biorthMatrix D 0 m).re| := by rw [Complex.norm_real, Real.norm_eq_abs]
      have hmul : biorthMatrix D 0 m * err m =
          (((biorthMatrix D 0 m).re * (eps * sgn m) : ℝ) : ℂ) := by
        dsimp only [err]
        conv_lhs => rw [← hreal]
        push_cast
        ring
      rw [hmul, Complex.ofReal_re, hnorm]
      dsimp only [sgn]
      split_ifs with hnonneg
      · rw [abs_of_nonneg hnonneg]; ring
      · rw [abs_of_neg (lt_of_not_ge hnonneg)]; ring
    have hnorm_summ : Summable (fun m : ℤ ↦ ‖biorthMatrix D 0 m‖) := by
      have h1 : Summable (fun m : ℤ ↦ eps * ‖biorthMatrix D 0 m‖) :=
        hre_summ.congr hprod
      simpa [inv_mul_cancel_left₀ heps.ne'] using h1.mul_left eps⁻¹
    exact biorthMatrix_row_zero_not_summable_norm hD hnorm_summ

end SingleNodePerturbation

/-! ### 3. Perturbed Multidimensional Oversampling Stability Bound -/

section MultidimOversamplingStability

/-- Sharp multidimensional oversampling perturbation bound (equation `(15)`, `main.tex:488–491`,
retaining the $\lambda^{-d}$ prefactor from equation `(4)`): if
$\|(B\tilde{y})_k - (By)_k\| \le \varepsilon$ for all $k \in \mathbb{N}$ and
$\sum_{k \in \mathbb{N}} \|g(t - \lambda^{-1} t_k)\| < \infty$ with $\lambda > 0$, then
$\|\lambda^{-d} \sum_k (By)_k g(t - \lambda^{-1} t_k) -
\lambda^{-d} \sum_k (B\tilde{y})_k g(t - \lambda^{-1} t_k)\|
\le \varepsilon \lambda^{-d} \sum_{k \in \mathbb{N}} \|g(t - \lambda^{-1} t_k)\|$. -/
theorem multidim_oversampling_perturbation_bound {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (t_seq : ℕ → EuclideanSpace ℝ (Fin d))
    {lam eps : ℝ} (hlam : 0 < lam) (heps : 0 ≤ eps)
    {B_y B_y_tilde : ℕ → ℂ} (hdiff : ∀ k : ℕ, ‖B_y_tilde k - B_y k‖ ≤ eps)
    (t : EuclideanSpace ℝ (Fin d))
    (hsumm : Summable (fun k : ℕ ↦ ‖g (t - lam⁻¹ • t_seq k)‖)) :
    ‖((lam ^ (-(d : ℝ)) : ℝ) : ℂ) * ∑' k : ℕ, B_y k * g (t - lam⁻¹ • t_seq k) -
        ((lam ^ (-(d : ℝ)) : ℝ) : ℂ) * ∑' k : ℕ, B_y_tilde k * g (t - lam⁻¹ • t_seq k)‖ ≤
      eps * lam ^ (-(d : ℝ)) * ∑' k : ℕ, ‖g (t - lam⁻¹ • t_seq k)‖ := by
  have hnorm_c : ‖((lam ^ (-(d : ℝ)) : ℝ) : ℂ)‖ = lam ^ (-(d : ℝ)) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hlam.le _)]
  have h := norm_smul_tsum_sub_le (c := ((lam ^ (-(d : ℝ)) : ℝ) : ℂ)) heps hdiff hsumm
  rw [hnorm_c, mul_comm (lam ^ (-(d : ℝ))) eps] at h
  exact h

/-- Uniform supremum version of `multidim_oversampling_perturbation_bound` when the shifted
kernel sum is bounded by `M` across `ℝ^d` (equation `(15)`, `main.tex:490`, retaining $\lambda^{-d}$
and binding $t$ uniformly). -/
theorem multidim_oversampling_perturbation_iSup_bound {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℂ) (t_seq : ℕ → EuclideanSpace ℝ (Fin d))
    {lam eps M : ℝ} (hlam : 0 < lam) (heps : 0 ≤ eps)
    {B_y B_y_tilde : ℕ → ℂ} (hdiff : ∀ k : ℕ, ‖B_y_tilde k - B_y k‖ ≤ eps)
    (hsumm : ∀ t : EuclideanSpace ℝ (Fin d), Summable (fun k : ℕ ↦ ‖g (t - lam⁻¹ • t_seq k)‖))
    (hbound : ∀ t : EuclideanSpace ℝ (Fin d), ∑' k : ℕ, ‖g (t - lam⁻¹ • t_seq k)‖ ≤ M) :
    ⨆ t : EuclideanSpace ℝ (Fin d),
      ‖((lam ^ (-(d : ℝ)) : ℝ) : ℂ) * ∑' k : ℕ, B_y k * g (t - lam⁻¹ • t_seq k) -
          ((lam ^ (-(d : ℝ)) : ℝ) : ℂ) * ∑' k : ℕ, B_y_tilde k * g (t - lam⁻¹ • t_seq k)‖ ≤
      eps * lam ^ (-(d : ℝ)) * M := by
  refine ciSup_le fun t ↦ ?_
  calc ‖((lam ^ (-(d : ℝ)) : ℝ) : ℂ) * ∑' k : ℕ, B_y k * g (t - lam⁻¹ • t_seq k) -
          ((lam ^ (-(d : ℝ)) : ℝ) : ℂ) * ∑' k : ℕ, B_y_tilde k * g (t - lam⁻¹ • t_seq k)‖
      ≤ eps * lam ^ (-(d : ℝ)) * ∑' k : ℕ, ‖g (t - lam⁻¹ • t_seq k)‖ :=
        multidim_oversampling_perturbation_bound g t_seq hlam heps hdiff t (hsumm t)
    _ ≤ eps * lam ^ (-(d : ℝ)) * M :=
        mul_le_mul_of_nonneg_left (hbound t)
          (mul_nonneg heps (Real.rpow_nonneg hlam.le _))

/-- Explicit in-regime 1D counterexample (`λ = 2 > 1`, `ε = 1`, `g(0) = 1`) showing that equation
`(15)` (`main.tex:490`) fails when the left-hand side takes $\sup_{s \in \mathbb{R}}$ while $t$
remains unquantified on the right-hand side (`t = e₀ (1/3)` gives RHS `0` while LHS supremum is
`1 / 2`). -/
theorem oversampling_printed_formula_sup_counterexample :
    ∃ (g : EuclideanSpace ℝ (Fin 1) → ℂ) (t_seq : ℕ → EuclideanSpace ℝ (Fin 1))
      (B_y B_y_tilde : ℕ → ℂ) (t : EuclideanSpace ℝ (Fin 1)),
      g 0 = 1 ∧
      (∀ k : ℕ, ‖B_y_tilde k - B_y k‖ ≤ (1 : ℝ)) ∧
      (∀ s : EuclideanSpace ℝ (Fin 1),
        Summable (fun k : ℕ ↦ ‖g (s - (2 : ℝ)⁻¹ • t_seq k)‖)) ∧
      (1 : ℝ) * ∑' k : ℕ, ‖g (t - (2 : ℝ)⁻¹ • t_seq k)‖ <
        ⨆ s : EuclideanSpace ℝ (Fin 1),
          ‖(((2 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) * ∑' k : ℕ, B_y k * g (s - (2 : ℝ)⁻¹ • t_seq k) -
              (((2 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) * ∑' k : ℕ,
                B_y_tilde k * g (s - (2 : ℝ)⁻¹ • t_seq k)‖ := by
  classical
  let g : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ if x = 0 then 1 else 0
  let t_seq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ EuclideanSpace.single 0 (k : ℝ)
  let B_y : ℕ → ℂ := fun _ ↦ 0
  let B_y_tilde : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  let t : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 3 : ℝ)
  have ht_seq_inj : Function.Injective t_seq := by
    intro a b hab
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hab
    have h0' : (a : ℝ) = (b : ℝ) := by simpa [t_seq, EuclideanSpace.single] using h0
    exact Nat.cast_injective h0'
  have hsumm : ∀ s : EuclideanSpace ℝ (Fin 1),
      Summable (fun k : ℕ ↦ ‖g (s - (2 : ℝ)⁻¹ • t_seq k)‖) := by
    intro s
    refine summable_of_ne_finset_zero (s := (Set.Finite.preimage (ht_seq_inj.injOn)
      (Set.finite_singleton ((2 : ℝ) • s))).toFinset) fun k hk ↦ ?_
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at hk
    have hne : s - (2 : ℝ)⁻¹ • t_seq k ≠ 0 := by
      intro heq
      have h1 : (2 : ℝ)⁻¹ • t_seq k = s := (sub_eq_zero.mp heq).symm
      apply hk
      calc t_seq k = (2 : ℝ) • ((2 : ℝ)⁻¹ • t_seq k) := by
            rw [smul_smul]; norm_num
        _ = (2 : ℝ) • s := by rw [h1]
    simp [g, hne]
  have hrhs_zero : (1 : ℝ) * ∑' k : ℕ, ‖g (t - (2 : ℝ)⁻¹ • t_seq k)‖ = 0 := by
    have hterm : ∀ k : ℕ, ‖g (t - (2 : ℝ)⁻¹ • t_seq k)‖ = 0 := by
      intro k
      have hne : t - (2 : ℝ)⁻¹ • t_seq k ≠ 0 := by
        intro heq
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
        simp only [t, t_seq, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
          EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, smul_eq_mul] at h0
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · norm_num at h0
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
          linarith
      simp [g, hne]
    simp [hterm]
  have hval0 :
      ‖(((2 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) * ∑' k : ℕ, B_y k * g (0 - (2 : ℝ)⁻¹ • t_seq k) -
          (((2 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) * ∑' k : ℕ,
            B_y_tilde k * g (0 - (2 : ℝ)⁻¹ • t_seq k)‖ = (1 / 2 : ℝ) := by
    have htsum : (∑' k : ℕ, B_y_tilde k * g (-((2 : ℝ)⁻¹ • t_seq k))) = 1 := by
      rw [tsum_eq_single 0]
      · simp [B_y_tilde, g, t_seq]
      · intro k hk
        simp [B_y_tilde, hk]
    simp only [B_y, zero_mul, tsum_zero, mul_zero, zero_sub, norm_neg]
    rw [htsum, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    norm_num
  have hbdd : BddAbove (Set.range fun s : EuclideanSpace ℝ (Fin 1) ↦
      ‖(((2 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) * ∑' k : ℕ, B_y k * g (s - (2 : ℝ)⁻¹ • t_seq k) -
          (((2 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) * ∑' k : ℕ,
            B_y_tilde k * g (s - (2 : ℝ)⁻¹ • t_seq k)‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨s, rfl⟩
    have htsum_s : ‖∑' k : ℕ, B_y_tilde k * g (s - (2 : ℝ)⁻¹ • t_seq k)‖ ≤ 1 := by
      rw [tsum_eq_single 0 (fun k hk ↦ by simp [B_y_tilde, hk])]
      dsimp only [B_y_tilde, g, t_seq]
      simp only [↓reduceIte, Nat.cast_zero, one_mul]
      split_ifs <;> norm_num
    simp only [B_y, zero_mul, tsum_zero, mul_zero, zero_sub, norm_neg, norm_mul]
    have hc : ‖(((2 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ)‖ = (1 / 2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      norm_num
    rw [hc]
    linarith
  refine ⟨g, t_seq, B_y, B_y_tilde, t, ?_, ?_, hsumm, ?_⟩
  · simp [g]
  · intro k
    dsimp only [B_y_tilde, B_y]
    split_ifs <;> norm_num
  · rw [hrhs_zero]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (hval0 ▸ le_ciSup hbdd (0 : EuclideanSpace ℝ (Fin 1)))

/-- Algebraic 1D example (`λ = 1/2 < 1`, outside Theorem 3.1's `λ ≥ λ₀ > 1` oversampling regime,
with `ε = 1`, `g(0) = 1`) illustrating that omitting the $\lambda^{-d}$ prefactor violates the
pointwise inequality for $0 < \lambda < 1$ (`2 ≰ 1` at `t = 0`), whereas for $\lambda > 1$
omitting $\lambda^{-d} < 1$ gives a valid looser pointwise bound. -/
theorem oversampling_unscaled_pointwise_counterexample :
    ∃ (g : EuclideanSpace ℝ (Fin 1) → ℂ) (t_seq : ℕ → EuclideanSpace ℝ (Fin 1))
      (B_y B_y_tilde : ℕ → ℂ) (t : EuclideanSpace ℝ (Fin 1)),
      g 0 = 1 ∧
      (∀ k : ℕ, ‖B_y_tilde k - B_y k‖ ≤ (1 : ℝ)) ∧
      Summable (fun k : ℕ ↦ ‖g (t - ((1 / 2 : ℝ)⁻¹) • t_seq k)‖) ∧
      (1 : ℝ) * ∑' k : ℕ, ‖g (t - ((1 / 2 : ℝ)⁻¹) • t_seq k)‖ <
        ‖((((1 / 2 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) *
              ∑' k : ℕ, B_y k * g (t - ((1 / 2 : ℝ)⁻¹) • t_seq k)) -
            ((((1 / 2 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) *
              ∑' k : ℕ, B_y_tilde k * g (t - ((1 / 2 : ℝ)⁻¹) • t_seq k))‖ := by
  classical
  let g : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ if x = 0 then 1 else 0
  let t_seq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ EuclideanSpace.single 0 (k : ℝ)
  let B_y : ℕ → ℂ := fun _ ↦ 0
  let B_y_tilde : ℕ → ℂ := fun k ↦ if k = 0 then 1 else 0
  let t : EuclideanSpace ℝ (Fin 1) := 0
  have hinv : ((1 / 2 : ℝ)⁻¹) = (2 : ℝ) := by norm_num
  have hterm0 : ∀ k : ℕ, k ≠ 0 → g (t - (2 : ℝ) • t_seq k) = 0 := by
    intro k hk
    have hne : t - (2 : ℝ) • t_seq k ≠ 0 := by
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
      have hk0 : k = 0 := by simpa [t, t_seq, EuclideanSpace.single] using h0
      exact hk hk0
    simp [g, hne]
  have hsumm : Summable (fun k : ℕ ↦ ‖g (t - ((1 / 2 : ℝ)⁻¹) • t_seq k)‖) := by
    rw [hinv]
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    rw [Finset.mem_singleton] at hk
    simp [hterm0 k hk]
  have hrhs : (1 : ℝ) * ∑' k : ℕ, ‖g (t - ((1 / 2 : ℝ)⁻¹) • t_seq k)‖ = 1 := by
    rw [hinv, one_mul, tsum_eq_single 0 (fun k hk ↦ by simp [hterm0 k hk])]
    simp [t, t_seq, g]
  have hlhs :
      ‖((((1 / 2 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) *
            ∑' k : ℕ, B_y k * g (t - ((1 / 2 : ℝ)⁻¹) • t_seq k)) -
          ((((1 / 2 : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) *
            ∑' k : ℕ, B_y_tilde k * g (t - ((1 / 2 : ℝ)⁻¹) • t_seq k))‖ = 2 := by
    have htsum : (∑' k : ℕ, B_y_tilde k * g (t - ((1 / 2 : ℝ)⁻¹) • t_seq k)) = 1 := by
      rw [hinv, tsum_eq_single 0 (fun k hk ↦ by simp [B_y_tilde, hk])]
      simp [B_y_tilde, t, t_seq, g]
    simp only [B_y, zero_mul, tsum_zero, mul_zero, zero_sub, norm_neg, htsum, mul_one]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    norm_num
  refine ⟨g, t_seq, B_y, B_y_tilde, t, ?_, ?_, hsumm, ?_⟩
  · simp [g]
  · intro k
    dsimp only [B_y_tilde, B_y]
    split_ifs <;> norm_num
  · rw [hrhs, hlhs]
    norm_num

end MultidimOversamplingStability

end Papers.arxiv_1009_2043
