module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Bailey, "An asymptotic equivalence
   between two frame perturbation theorems", arXiv:1009.2045 (v1),
   https://arxiv.org/abs/1009.2045. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.KadecQuarter
public import Papers.arxiv_1009_2045.AsymptoticEquivalence
public import Papers.arxiv_1009_2045.ExponentialPerturbation

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Multivariate Sun–Zhou Exponential Frame Perturbation Theorem

This module formalizes Theorem 3 of Section 1 of B. A. Bailey,
*"An asymptotic equivalence between two frame perturbation theorems"* (`arXiv:1009.2045v1`),
unconditionally under standard Lean axioms, via Kadec's trigonometric expansion on $[-\pi, \pi]^d$:

1. **Three-mode Kadec decomposition on $[-\pi, \pi]$**: splits
   $e^{i \mu t} = \mathrm{sinc}(\pi \mu) - \sum_{n=0}^\infty a_{n+1}(\mu) \cos((n+1) t)
   + i \sum_{n=0}^\infty b_n(\mu) \sin((n + 1/2) t)$ with $\ell^1$ bounds
   $1$, $\mathrm{sinc}(\pi \delta) - \cos(\pi \delta)$, and $\sin(\pi \delta)$
   for $|\mu| \le \delta \le 1/4$.
2. **Multivariate Sun–Zhou synthesis perturbation bound** (`norm_sum_expSystem_sub_le_sunZhouD`):
   for $d \ge 1$, $0 \le \delta \le 1/4$, and any $B^2$-Bessel exponential system,
   $$\Big\| \sum_{k \in s} a_k (h_k - f_k) \Big\|_{L^2([-\pi,\pi]^d)}
     \le B \, D_d(\delta) \Big(\sum_{k \in s} |a_k|^2\Big)^{1/2}.$$
3. **Sun–Zhou frame perturbation theorem** (Theorem 3):
   if $(h_k)_{k \in \mathbb{N}}$ is an $(A^2, B^2)$-frame of $L^2([-\pi, \pi]^d)$ ($0 < A \le B$)
   and $\sup_{k \in \mathbb{N}} \|\tau_k - t_k\|_\infty < x_d$ where $x_d \in (0, 1/4]$ solves
   $D_d(x_d) = A / B$, then $(f_k)_{k \in \mathbb{N}}$ is also a frame of $L^2([-\pi, \pi]^d)$.
4. **Joint intended-domain non-vacuity and asymptotic comparison witness**:
   `exists_joint_frame_perturbation_and_asymptotic_witness`.

## Main declarations

- `norm_sum_expSystem_sub_le_sunZhouD`: multivariate Sun–Zhou synthesis bound with constant
  $B \, D_d(\delta)$.
- `isHilbertFrame_expSystem_of_sSup_lt_sunZhouRoot`,
  `exists_isHilbertFrame_expSystem_of_sSup_lt_sunZhouRoot`: Theorem 3.
- `exists_joint_frame_perturbation_and_asymptotic_witness`: joint intended-domain witness
  combining Theorems 1, 2, 3, and 4 on concrete exponential frames.

## Source correspondence

From `main.tex`:

- Theorem 3 (`main.tex:186–193`): `norm_sum_expSystem_sub_le_sunZhouD`,
  `isHilbertFrame_expSystem_of_sSup_lt_sunZhouRoot`,
  `exists_isHilbertFrame_expSystem_of_sSup_lt_sunZhouRoot`.

## Formalization notes

In Theorem 3 (`main.tex:187`), the unperturbed system $h_k$ is modeled with the imaginary unit $i$
via `expSystem` (see `Papers/arxiv_1009_2045/README.md`), and an explicit `BddAbove` guard is
included on the perturbation-norm range for `Real.sSup`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Real

namespace Papers.arxiv_1009_2045

/-! ### 1. Three-Mode Kadec Decomposition and $d$-Fold Product Expansion -/

section KadecSunZhouExpansion

private def kadecModeCoeff (m : Fin 3) (μ : ℝ) (n : ℕ) : ℂ :=
  match m with
  | 0 => if n = 0 then (Real.sinc (Real.pi * μ) : ℂ) else 0
  | 1 => ((-Fourier.kadecCosCoeff μ (n + 1) : ℝ) : ℂ)
  | 2 => Complex.I * ((Fourier.kadecSinCoeff μ n : ℝ) : ℂ)

private def kadecModeTrig (m : Fin 3) (n : ℕ) (t : ℝ) : ℂ :=
  match m with
  | 0 => 1
  | 1 => (Real.cos (((n + 1 : ℕ) : ℝ) * t) : ℂ)
  | 2 => (Real.sin (((n : ℝ) + 1 / 2) * t) : ℂ)

private def kadecModeBound (m : Fin 3) (δ : ℝ) : ℝ :=
  match m with
  | 0 => 1
  | 1 => Real.sinc (Real.pi * δ) - Real.cos (Real.pi * δ)
  | 2 => Real.sin (Real.pi * δ)

private lemma norm_kadecModeTrig_le_one (m : Fin 3) (n : ℕ) (t : ℝ) :
    ‖kadecModeTrig m n t‖ ≤ 1 := by
  fin_cases m
  · simp [kadecModeTrig]
  · simp only [kadecModeTrig, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  · simp only [kadecModeTrig, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _

private lemma prod_kadecModeTrig_norm_le_one {d : ℕ} (α : Fin d → Fin 3) (ν : Fin d → ℕ)
    (x : Fin d → ℝ) :
    ‖∏ j : Fin d, kadecModeTrig (α j) (ν j) (x j)‖ ≤ 1 := by
  rw [norm_prod]
  have hstep : ∀ S : Finset (Fin d), ∏ j ∈ S, ‖kadecModeTrig (α j) (ν j) (x j)‖ ≤ 1 := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha]
      calc ‖kadecModeTrig (α a) (ν a) (x a)‖ * ∏ j ∈ S, ‖kadecModeTrig (α j) (ν j) (x j)‖
          ≤ 1 * 1 :=
            mul_le_mul (norm_kadecModeTrig_le_one _ _ _) ih
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  exact hstep Finset.univ

private lemma continuous_kadecModeTrig (m : Fin 3) (n : ℕ) :
    Continuous (kadecModeTrig m n) := by
  fin_cases m
  · exact continuous_const
  · exact Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  · exact Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))

private lemma sinc_sub_cos_monotoneOn_Icc :
    MonotoneOn (fun u : ℝ ↦ Real.sinc u - Real.cos u) (Set.Icc 0 (Real.pi / 4)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 4))
    (Real.continuous_sinc.sub Real.continuous_cos).continuousOn ?_ ?_
  · intro u hu
    rw [interior_Icc] at hu
    exact ((hasDerivAt_sunZhouG hu.1.ne').differentiableAt.sub
      (Real.hasDerivAt_cos u).differentiableAt).differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    have hd : HasDerivAt (fun t : ℝ ↦ Real.sinc t - Real.cos t)
        ((u * Real.cos u - Real.sin u) / u ^ 2 - -Real.sin u) u :=
      (hasDerivAt_sunZhouG hu.1.ne').sub (Real.hasDerivAt_cos u)
    rw [hd.deriv]
    have hu1 : u < 1 := by linarith [Real.pi_lt_four, hu.2]
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1]
    have hcos : 1 - u ^ 2 ≤ Real.cos u := by
      have := Real.one_sub_sq_div_two_le_cos (x := u)
      nlinarith [sq_nonneg u]
    have hsin : Real.sin u ≤ u := Real.sin_le hu.1.le
    have hnum : 0 ≤ u * Real.cos u - Real.sin u + u ^ 2 * Real.sin u := by nlinarith [hu.1]
    have heq : (u * Real.cos u - Real.sin u) / u ^ 2 - -Real.sin u =
        (u * Real.cos u - Real.sin u + u ^ 2 * Real.sin u) / u ^ 2 := by
      field_simp [hu.1.ne']
      ring
    rw [heq]
    exact div_nonneg hnum (sq_nonneg u)

private lemma kadecModeBound_nonneg (m : Fin 3) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    0 ≤ kadecModeBound m δ := by
  fin_cases m
  · simp [kadecModeBound]
  · dsimp [kadecModeBound]
    have h0 : Real.sinc 0 - Real.cos 0 ≤ Real.sinc (Real.pi * δ) - Real.cos (Real.pi * δ) :=
      sinc_sub_cos_monotoneOn_Icc ⟨le_rfl, by positivity [Real.pi_pos]⟩
        ⟨mul_nonneg Real.pi_pos.le hδ0, by nlinarith [Real.pi_pos]⟩
        (mul_nonneg Real.pi_pos.le hδ0)
    simpa using h0
  · dsimp [kadecModeBound]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hδ0)
      (by nlinarith [Real.pi_pos])

private lemma sum_kadecModeBound (δ : ℝ) :
    (∑ m : Fin 3, kadecModeBound m δ) = sunZhouF (Real.pi * δ) := by
  rw [Fin.sum_univ_three]
  dsimp [kadecModeBound]
  rw [sunZhouF_def]
  ring

private lemma mul_cos_pi_mul_monotoneOn_Icc :
    MonotoneOn (fun x : ℝ ↦ x * Real.cos (Real.pi * x)) (Set.Icc 0 (1 / 4)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 4))
    (continuous_id.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
    ?_ ?_
  · intro x _
    have hdiff_mul : DifferentiableAt ℝ (fun t : ℝ ↦ Real.pi * t) x :=
      differentiableAt_id.const_mul Real.pi
    exact (differentiableAt_id.mul
      (Real.differentiableAt_cos.comp x hdiff_mul)).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun t : ℝ ↦ t * Real.cos (Real.pi * t))
        (1 * Real.cos (Real.pi * x) + x * (-Real.sin (Real.pi * x) * Real.pi)) x := by
      have hmul_pi : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
        simpa using (hasDerivAt_id x).const_mul Real.pi
      exact (hasDerivAt_id x).mul ((Real.hasDerivAt_cos (Real.pi * x)).comp x hmul_pi)
    rw [hd.deriv]
    have hpx_nn : 0 ≤ Real.pi * x := mul_nonneg Real.pi_pos.le hx.1.le
    have hpx_le : Real.pi * x ≤ Real.pi / 4 := by nlinarith [Real.pi_pos, hx.2]
    have hsin_le_cos : Real.sin (Real.pi * x) ≤ Real.cos (Real.pi * x) := by
      have h1 : Real.sin (Real.pi * x) ≤ Real.sin (Real.pi / 4) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]) hpx_le
      have h2 : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi * x) :=
        Real.cos_le_cos_of_nonneg_of_le_pi hpx_nn (by linarith [Real.pi_pos]) hpx_le
      rw [Real.sin_pi_div_four] at h1
      rw [Real.cos_pi_div_four] at h2
      linarith
    have hcos_nn : 0 ≤ Real.cos (Real.pi * x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin_nn : 0 ≤ Real.sin (Real.pi * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hpx_nn (by linarith [Real.pi_pos])
    have hpx_le1 : Real.pi * x ≤ 1 := by linarith [Real.pi_lt_four, hx.2]
    nlinarith

private def kadecModeTermBound (m : Fin 3) (δ : ℝ) (n : ℕ) : ℝ :=
  match m with
  | 0 => if n = 0 then 1 else 0
  | 1 => |Fourier.kadecCosCoeff δ (n + 1)|
  | 2 => |Fourier.kadecSinCoeff δ n|

private lemma kadecModeTermBound_nonneg (m : Fin 3) (δ : ℝ) (n : ℕ) :
    0 ≤ kadecModeTermBound m δ n := by
  fin_cases m
  · dsimp [kadecModeTermBound]; split_ifs <;> norm_num
  · exact abs_nonneg _
  · exact abs_nonneg _

private lemma norm_kadecModeCoeff_le_kadecModeTermBound (m : Fin 3) {μ δ : ℝ}
    (hμ : |μ| ≤ δ) (hδ1 : δ ≤ 1 / 4) (n : ℕ) :
    ‖kadecModeCoeff m μ n‖ ≤ kadecModeTermBound m δ n := by
  have hδ0 : 0 ≤ δ := (abs_nonneg μ).trans hμ
  fin_cases m
  · dsimp [kadecModeCoeff, kadecModeTermBound]
    split_ifs with hn
    · simp only [Complex.norm_real, Real.norm_eq_abs]
      exact Real.abs_sinc_le_one _
    · simp
  · dsimp [kadecModeCoeff, kadecModeTermBound]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg]
    have hpi_abs_nn : 0 ≤ Real.pi * |μ| := mul_nonneg Real.pi_pos.le (abs_nonneg μ)
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |μ|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hpi_abs_nn (by nlinarith [Real.pi_pos])
    have hsin_δ_nn : 0 ≤ Real.sin (Real.pi * δ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hδ0)
        (by nlinarith [Real.pi_pos])
    have hμ_exp : |Fourier.kadecCosCoeff μ (n + 1)| =
        (2 * |μ| * Real.sin (Real.pi * |μ|)) /
          (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - |μ| ^ 2)) := by
      have h1 : |Fourier.kadecCosCoeff μ (n + 1)| = |Fourier.kadecCosCoeff |μ| (n + 1)| := by
        rcases le_or_gt 0 μ with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg h0, Fourier.kadecCosCoeff_neg]
      have hpos_den : 0 < Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - |μ| ^ 2) := by
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hμ2 : |μ| ^ 2 < 1 := by
          have : |μ| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg μ) (by linarith) 2
          linarith
        exact mul_pos Real.pi_pos (by nlinarith)
      rw [h1, Fourier.kadecCosCoeff_succ, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, show |(2 : ℝ)| = 2 by norm_num,
        abs_abs, abs_of_nonneg hsin_nn, abs_of_pos hpos_den]
    have hδ_exp : |Fourier.kadecCosCoeff δ (n + 1)| =
        (2 * δ * Real.sin (Real.pi * δ)) /
          (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2)) := by
      have hpos_den : 0 < Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2) := by
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hδ2 : δ ^ 2 < 1 := by
          have : δ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hδ0 hδ1 2
          linarith
        exact mul_pos Real.pi_pos (by nlinarith)
      rw [Fourier.kadecCosCoeff_succ, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_nonneg hδ0,
        abs_of_nonneg hsin_δ_nn, abs_of_pos hpos_den]
    rw [hμ_exp, hδ_exp]
    have hsin_le : Real.sin (Real.pi * |μ|) ≤ Real.sin (Real.pi * δ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left hμ Real.pi_pos.le)
    have hnum_le : 2 * |μ| * Real.sin (Real.pi * |μ|) ≤ 2 * δ * Real.sin (Real.pi * δ) :=
      mul_le_mul (by linarith) hsin_le hsin_nn (by positivity)
    have hden_pos : 0 < Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2) := by
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hδ2 : δ ^ 2 < 1 := by
        have : δ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hδ0 hδ1 2
        linarith
      exact mul_pos Real.pi_pos (by nlinarith)
    have hden_le : Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2) ≤
        Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2 - |μ| ^ 2) := by
      have hsq : |μ| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg μ) hμ 2
      exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
    exact div_le_div₀ (by positivity) hnum_le hden_pos hden_le
  · dsimp [kadecModeCoeff, kadecModeTermBound]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpi_abs_nn : 0 ≤ Real.pi * |μ| := mul_nonneg Real.pi_pos.le (abs_nonneg μ)
    have hpi_δ_nn : 0 ≤ Real.pi * δ := mul_nonneg Real.pi_pos.le hδ0
    have hcos_δ_nn : 0 ≤ Real.cos (Real.pi * δ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    have hμ_exp : |Fourier.kadecSinCoeff μ n| =
        (2 * |μ| * Real.cos (Real.pi * |μ|)) /
          (Real.pi * (((n : ℝ) + 1 / 2) ^ 2 - |μ| ^ 2)) := by
      have h1 : |Fourier.kadecSinCoeff μ n| = |Fourier.kadecSinCoeff |μ| n| := by
        rcases le_or_gt 0 μ with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg h0, Fourier.kadecSinCoeff_neg, abs_neg]
      have hpos_den : 0 < Real.pi * (((n : ℝ) + 1 / 2) ^ 2 - |μ| ^ 2) := by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hμ2 : |μ| ^ 2 < 1 / 4 := by
          have : |μ| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg μ) (by linarith) 2
          linarith
        exact mul_pos Real.pi_pos (by nlinarith)
      rw [h1, Fourier.kadecSinCoeff_def, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, show |(2 : ℝ)| = 2 by norm_num,
        abs_abs,
        abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩),
        abs_of_pos hpos_den]
    have hδ_exp : |Fourier.kadecSinCoeff δ n| =
        (2 * δ * Real.cos (Real.pi * δ)) /
          (Real.pi * (((n : ℝ) + 1 / 2) ^ 2 - δ ^ 2)) := by
      have hpos_den : 0 < Real.pi * (((n : ℝ) + 1 / 2) ^ 2 - δ ^ 2) := by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have hδ2 : δ ^ 2 < 1 / 4 := by
          have : δ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hδ0 hδ1 2
          linarith
        exact mul_pos Real.pi_pos (by nlinarith)
      rw [Fourier.kadecSinCoeff_def, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_nonneg hδ0,
        abs_of_nonneg hcos_δ_nn, abs_of_pos hpos_den]
    rw [hμ_exp, hδ_exp]
    have hnum_le : 2 * |μ| * Real.cos (Real.pi * |μ|) ≤ 2 * δ * Real.cos (Real.pi * δ) := by
      have hmono := mul_cos_pi_mul_monotoneOn_Icc ⟨abs_nonneg μ, by linarith⟩ ⟨hδ0, hδ1⟩ hμ
      dsimp only at hmono
      linarith
    have hden_pos : 0 < Real.pi * (((n : ℝ) + 1 / 2) ^ 2 - δ ^ 2) := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hδ2 : δ ^ 2 < 1 / 4 := by nlinarith
      exact mul_pos Real.pi_pos (by nlinarith)
    have hden_le : Real.pi * (((n : ℝ) + 1 / 2) ^ 2 - δ ^ 2) ≤
        Real.pi * (((n : ℝ) + 1 / 2) ^ 2 - |μ| ^ 2) := by
      have hsq : |μ| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg μ) hμ 2
      exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
    exact div_le_div₀ (by positivity) hnum_le hden_pos hden_le

private lemma hasSum_kadecModeTermBound (m : Fin 3) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    HasSum (kadecModeTermBound m δ) (kadecModeBound m δ) := by
  fin_cases m
  · have h0 : HasSum (kadecModeTermBound 0 δ) (kadecModeTermBound 0 δ 0) :=
      hasSum_single 0 fun n hn ↦ by simp [kadecModeTermBound, hn]
    simpa [kadecModeTermBound, kadecModeBound] using h0
  · have hcos := Fourier.hasSum_abs_kadecCosCoeff
      (show |δ| < 1 by rw [abs_of_nonneg hδ0]; linarith)
    have hcos' : HasSum (fun n : ℕ ↦ |Fourier.kadecCosCoeff δ n|)
        ((1 - Real.cos (Real.pi * δ) - |Fourier.kadecCosCoeff δ 0|) +
          ∑ i ∈ Finset.range 1, |Fourier.kadecCosCoeff δ i|) := by
      simpa [Finset.sum_range_one] using hcos
    have hsplit : HasSum (fun n : ℕ ↦ |Fourier.kadecCosCoeff δ (n + 1)|)
        (1 - Real.cos (Real.pi * δ) - |Fourier.kadecCosCoeff δ 0|) :=
      (hasSum_nat_add_iff 1).mpr hcos'
    have h0_eq : |Fourier.kadecCosCoeff δ 0| = 1 - Real.sinc (Real.pi * δ) := by
      rw [Fourier.kadecCosCoeff_zero]
      exact abs_of_nonneg (by linarith [Real.sinc_le_one (Real.pi * δ)])
    rw [h0_eq] at hsplit
    convert hsplit using 1
    · ext n
      dsimp [kadecModeTermBound]
    · dsimp [kadecModeBound]
      ring
  · simp only [kadecModeBound]
    have hsin := Fourier.hasSum_abs_kadecSinCoeff
      (show |δ| < 1 / 2 by rw [abs_of_nonneg hδ0]; linarith)
    rw [abs_of_nonneg hδ0] at hsin
    convert hsin using 1
    ext n
    dsimp [kadecModeTermBound]

private lemma hasSum_norm_kadecModeCoeff (m : Fin 3) {μ δ : ℝ} (hμ : |μ| ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    ∃ s : ℝ, HasSum (fun n : ℕ ↦ ‖kadecModeCoeff m μ n‖) s ∧ s ≤ kadecModeBound m δ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg μ).trans hμ
  have hμ_lt1 : |μ| < 1 := by linarith
  have hμ_lt_half : |μ| < 1 / 2 := by linarith
  fin_cases m
  · simp only [Fin.zero_eta, Fin.isValue]
    refine ⟨|Real.sinc (Real.pi * μ)|, ?_, ?_⟩
    · have h0 : HasSum (fun n : ℕ ↦ ‖kadecModeCoeff 0 μ n‖) ‖kadecModeCoeff 0 μ 0‖ :=
        hasSum_single 0 fun n hn ↦ by simp [kadecModeCoeff, hn]
      simpa [kadecModeCoeff] using h0
    · dsimp [kadecModeBound]
      exact Real.abs_sinc_le_one _
  · simp only [Fin.mk_one, Fin.isValue]
    have hcos := Fourier.hasSum_abs_kadecCosCoeff hμ_lt1
    have hcos' : HasSum (fun n : ℕ ↦ |Fourier.kadecCosCoeff μ n|)
        ((1 - Real.cos (Real.pi * μ) - |Fourier.kadecCosCoeff μ 0|) +
          ∑ i ∈ Finset.range 1, |Fourier.kadecCosCoeff μ i|) := by
      simpa [Finset.sum_range_one] using hcos
    have hsplit : HasSum (fun n : ℕ ↦ |Fourier.kadecCosCoeff μ (n + 1)|)
        (1 - Real.cos (Real.pi * μ) - |Fourier.kadecCosCoeff μ 0|) :=
      (hasSum_nat_add_iff 1).mpr hcos'
    have h0_eq : |Fourier.kadecCosCoeff μ 0| = 1 - Real.sinc (Real.pi * |μ|) := by
      rw [Fourier.kadecCosCoeff_zero]
      have hsinc_abs : Real.sinc (Real.pi * |μ|) = Real.sinc (Real.pi * μ) := by
        rcases le_or_gt 0 μ with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg h0, mul_neg, Real.sinc_neg]
      rw [hsinc_abs]
      have hsinc_le : Real.sinc (Real.pi * μ) ≤ 1 := Real.sinc_le_one _
      exact abs_of_nonneg (by linarith)
    rw [h0_eq] at hsplit
    have hnorm_eq : (fun n : ℕ ↦ ‖kadecModeCoeff 1 μ n‖) =
        fun n : ℕ ↦ |Fourier.kadecCosCoeff μ (n + 1)| := by
      ext n
      simp only [kadecModeCoeff, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    rw [hnorm_eq]
    refine ⟨1 - Real.cos (Real.pi * μ) - (1 - Real.sinc (Real.pi * |μ|)), hsplit, ?_⟩
    have hcos_abs : Real.cos (Real.pi * μ) = Real.cos (Real.pi * |μ|) := by
      rcases le_or_gt 0 μ with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, mul_neg, Real.cos_neg]
    rw [hcos_abs]
    have hmono : Real.sinc (Real.pi * |μ|) - Real.cos (Real.pi * |μ|) ≤
        Real.sinc (Real.pi * δ) - Real.cos (Real.pi * δ) :=
      sinc_sub_cos_monotoneOn_Icc
        ⟨mul_nonneg Real.pi_pos.le (abs_nonneg μ), by nlinarith [Real.pi_pos]⟩
        ⟨mul_nonneg Real.pi_pos.le hδ0, by nlinarith [Real.pi_pos]⟩
        (mul_le_mul_of_nonneg_left hμ Real.pi_pos.le)
    dsimp [kadecModeBound]
    linarith
  · simp only [Fin.reduceFinMk, Fin.isValue]
    have hsin := Fourier.hasSum_abs_kadecSinCoeff hμ_lt_half
    have hnorm_eq : (fun n : ℕ ↦ ‖kadecModeCoeff 2 μ n‖) =
        fun n : ℕ ↦ |Fourier.kadecSinCoeff μ n| := by
      ext n
      simp [kadecModeCoeff, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq]
    refine ⟨Real.sin (Real.pi * |μ|), hsin, ?_⟩
    dsimp [kadecModeBound]
    have hpi_abs_nn : 0 ≤ Real.pi * |μ| := mul_nonneg Real.pi_pos.le (abs_nonneg μ)
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left hμ Real.pi_pos.le)

private lemma hasSum_kadecMode_sum3 {μ t : ℝ} (hμ : |μ| < 1 / 2)
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    HasSum (fun n : ℕ ↦ ∑ m : Fin 3, kadecModeCoeff m μ n * kadecModeTrig m n t)
      (Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ))) := by
  have hμ1 : |μ| < 1 := by linarith
  have hcos := Fourier.hasSum_kadecCosCoeff hμ1 ht
  have hcos' : HasSum (fun n : ℕ ↦ Fourier.kadecCosCoeff μ n * Real.cos ((n : ℝ) * t))
      ((1 - Real.cos (μ * t) - Fourier.kadecCosCoeff μ 0 * Real.cos ((0 : ℕ) * t)) +
        ∑ i ∈ Finset.range 1, Fourier.kadecCosCoeff μ i * Real.cos ((i : ℝ) * t)) := by
    simpa [Finset.sum_range_one] using hcos
  have hcos1 :
      HasSum (fun n : ℕ ↦ Fourier.kadecCosCoeff μ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t))
        (1 - Real.cos (μ * t) - Fourier.kadecCosCoeff μ 0 * Real.cos ((0 : ℕ) * t)) :=
    (hasSum_nat_add_iff 1).mpr hcos'
  rw [Fourier.kadecCosCoeff_zero, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hcos1
  have hcos_c : HasSum (fun n : ℕ ↦ kadecModeCoeff 1 μ n * kadecModeTrig 1 n t)
      (((Real.cos (μ * t) - Real.sinc (Real.pi * μ) : ℝ) : ℂ)) := by
    have h1 : HasSum (fun n : ℕ ↦
        ((-(Fourier.kadecCosCoeff μ (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * t)) : ℝ) : ℂ))
        (((-(1 - Real.cos (μ * t) - (1 - Real.sinc (Real.pi * μ))) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.hasSum hcos1.neg
    convert h1 using 1
    · ext n; simp [kadecModeCoeff, kadecModeTrig]
    · congr 1; ring
  have hsin := Fourier.hasSum_kadecSinCoeff hμ ht
  have hsin_c : HasSum (fun n : ℕ ↦ kadecModeCoeff 2 μ n * kadecModeTrig 2 n t)
      (Complex.I * ((Real.sin (μ * t) : ℝ) : ℂ)) := by
    have h1 := (Complex.ofRealCLM.hasSum hsin).mul_left Complex.I
    convert h1 using 1
    · ext n; simp [kadecModeCoeff, kadecModeTrig]; ring
    · rfl
  have h0_c : HasSum (fun n : ℕ ↦ kadecModeCoeff 0 μ n * kadecModeTrig 0 n t)
      ((Real.sinc (Real.pi * μ) : ℝ) : ℂ) := by
    have h1 : HasSum (fun n : ℕ ↦ kadecModeCoeff 0 μ n * kadecModeTrig 0 n t)
        (kadecModeCoeff 0 μ 0 * kadecModeTrig 0 0 t) :=
      hasSum_single 0 fun n hn ↦ by simp [kadecModeCoeff, hn]
    simpa [kadecModeCoeff, kadecModeTrig] using h1
  have hsum3 : HasSum (fun n : ℕ ↦ ∑ m : Fin 3, kadecModeCoeff m μ n * kadecModeTrig m n t)
      (((Real.sinc (Real.pi * μ) : ℝ) : ℂ) +
        ((Real.cos (μ * t) - Real.sinc (Real.pi * μ) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (μ * t) : ℝ) : ℂ)) := by
    have h := (h0_c.add hcos_c).add hsin_c
    convert h using 1
    ext n
    rw [Fin.sum_univ_three]
  have hexp_eq :
      ((Real.sinc (Real.pi * μ) : ℝ) : ℂ) +
        ((Real.cos (μ * t) - Real.sinc (Real.pi * μ) : ℝ) : ℂ) +
        Complex.I * ((Real.sin (μ * t) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) := by
    have harg : Complex.I * (μ : ℂ) * (t : ℂ) = ((μ * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rwa [hexp_eq] at hsum3

private lemma summable_mul_of_nonneg {α β : Type*} {u : α → ℝ} {v : β → ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (hv0 : ∀ b, 0 ≤ v b) (hu : Summable u) (hv : Summable v) :
    Summable (fun p : α × β ↦ u p.1 * v p.2) := by
  classical
  refine summable_of_sum_le (fun p ↦ mul_nonneg (hu0 p.1) (hv0 p.2))
    (c := (∑' a, u a) * (∑' b, v b)) fun S ↦ ?_
  have hsub : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc ∑ p ∈ S, u p.1 * v p.2
      ≤ ∑ p ∈ S.image Prod.fst ×ˢ S.image Prod.snd, u p.1 * v p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mul_nonneg (hu0 _) (hv0 _)
    _ = (∑ a ∈ S.image Prod.fst, u a) * (∑ b ∈ S.image Prod.snd, v b) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        exact (Finset.mul_sum (S.image Prod.snd) v (u a)).symm
    _ ≤ (∑' a, u a) * (∑' b, v b) :=
        mul_le_mul (hu.sum_le_tsum _ fun _ _ ↦ hu0 _) (hv.sum_le_tsum _ fun _ _ ↦ hv0 _)
          (Finset.sum_nonneg fun _ _ ↦ hv0 _) (tsum_nonneg hu0)

private noncomputable def finConsProdEquiv (α : Type*) (d : ℕ) :
    (α × (Fin d → α)) ≃ (Fin (d + 1) → α) :=
  Equiv.ofBijective (fun p : α × (Fin d → α) ↦ Fin.cons p.1 p.2)
    ⟨fun ⟨n₁, ν₁⟩ ⟨n₂, ν₂⟩ h ↦ by
      have h0 : n₁ = n₂ := by simpa using congrFun h 0
      have ht : ν₁ = ν₂ := funext fun j ↦ by simpa using congrFun h j.succ
      exact Prod.ext h0 ht,
     fun ν ↦ ⟨(ν 0, Fin.tail ν), Fin.cons_self_tail ν⟩⟩

private lemma finConsProdEquiv_apply (α : Type*) (d : ℕ) (n : α) (ν : Fin d → α) :
    finConsProdEquiv α d (n, ν) = Fin.cons n ν :=
  Equiv.ofBijective_apply _ _ (n, ν)

private lemma hasSum_pi_prod_real :
    ∀ {d : ℕ} {f : Fin d → ℕ → ℝ} {a : Fin d → ℝ},
      (∀ j : Fin d, ∀ n : ℕ, 0 ≤ f j n) →
      (∀ j : Fin d, Summable (f j)) →
      (∀ j : Fin d, HasSum (f j) (a j)) →
      HasSum (fun ν : Fin d → ℕ ↦ ∏ j : Fin d, f j (ν j)) (∏ j : Fin d, a j)
  | 0, _, _, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique _
  | d + 1, f, a, hf0, hnorm, hsum => by
    let e := finConsProdEquiv ℕ d
    have ih := hasSum_pi_prod_real (f := fun j : Fin d ↦ f j.succ)
      (a := fun j : Fin d ↦ a j.succ) (fun j n ↦ hf0 j.succ n)
      (fun j ↦ hnorm j.succ) (fun j ↦ hsum j.succ)
    have hprod_norm : Summable (fun p : ℕ × (Fin d → ℕ) ↦
        ‖f 0 p.1‖ * ‖∏ j : Fin d, f j.succ (p.2 j)‖) := by
      have heq : (fun p : ℕ × (Fin d → ℕ) ↦ ‖f 0 p.1‖ * ‖∏ j : Fin d, f j.succ (p.2 j)‖) =
          fun p : ℕ × (Fin d → ℕ) ↦ f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
        ext p
        rw [Real.norm_of_nonneg (hf0 0 p.1),
          Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ hf0 j.succ (p.2 j))]
      rw [heq]
      exact (hnorm 0).mul_of_nonneg ih.summable (hf0 0)
        (fun _ ↦ Finset.prod_nonneg fun j _ ↦ hf0 j.succ _)
    have hmul : HasSum (fun p : ℕ × (Fin d → ℕ) ↦ f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j))
        (a 0 * ∏ j : Fin d, a j.succ) :=
      (hsum 0).mul ih (Summable.of_norm (by simpa only [norm_mul] using hprod_norm))
    have hterm_eq : ∀ p : ℕ × (Fin d → ℕ),
        (∏ j : Fin (d + 1), f j (e p j)) = f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
      rintro ⟨n, ν⟩
      simp [e, finConsProdEquiv_apply, Fin.prod_univ_succ]
    have hsumm : Summable (fun ν : Fin (d + 1) → ℕ ↦ ∏ j : Fin (d + 1), f j (ν j)) :=
      (e.summable_iff).mp (hmul.summable.congr fun p ↦ (hterm_eq p).symm)
    have htsum : (∑' ν : Fin (d + 1) → ℕ, ∏ j : Fin (d + 1), f j (ν j)) =
        ∏ j : Fin (d + 1), a j := by
      rw [← e.tsum_eq, tsum_congr hterm_eq, hmul.tsum_eq, Fin.prod_univ_succ]
    exact htsum ▸ hsumm.hasSum

private lemma hasSum_pi_prod_complex :
    ∀ {d : ℕ} {f : Fin d → ℕ → ℂ} {a : Fin d → ℂ},
      (∀ j : Fin d, Summable (fun n : ℕ ↦ ‖f j n‖)) →
      (∀ j : Fin d, HasSum (f j) (a j)) →
      HasSum (fun ν : Fin d → ℕ ↦ ∏ j : Fin d, f j (ν j)) (∏ j : Fin d, a j)
  | 0, _, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique _
  | d + 1, f, a, hnorm, hsum => by
    let e := finConsProdEquiv ℕ d
    have ih := hasSum_pi_prod_complex (f := fun j : Fin d ↦ f j.succ)
      (a := fun j : Fin d ↦ a j.succ) (fun j ↦ hnorm j.succ) (fun j ↦ hsum j.succ)
    have ih_norm := hasSum_pi_prod_real (f := fun j : Fin d ↦ fun n ↦ ‖f j.succ n‖)
      (a := fun j : Fin d ↦ ∑' n, ‖f j.succ n‖) (fun _ _ ↦ norm_nonneg _)
      (fun j ↦ hnorm j.succ) (fun j ↦ (hnorm j.succ).hasSum)
    have hprod_norm : Summable (fun p : ℕ × (Fin d → ℕ) ↦
        ‖f 0 p.1‖ * ‖∏ j : Fin d, f j.succ (p.2 j)‖) := by
      have heq : (fun p : ℕ × (Fin d → ℕ) ↦ ‖f 0 p.1‖ * ‖∏ j : Fin d, f j.succ (p.2 j)‖) =
          fun p : ℕ × (Fin d → ℕ) ↦ ‖f 0 p.1‖ * ∏ j : Fin d, ‖f j.succ (p.2 j)‖ := by
        ext p; rw [norm_prod]
      rw [heq]
      exact (hnorm 0).mul_of_nonneg ih_norm.summable (fun _ ↦ norm_nonneg _)
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    have hmul : HasSum (fun p : ℕ × (Fin d → ℕ) ↦ f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j))
        (a 0 * ∏ j : Fin d, a j.succ) :=
      (hsum 0).mul ih (Summable.of_norm (by simpa only [norm_mul] using hprod_norm))
    have hterm_eq : ∀ p : ℕ × (Fin d → ℕ),
        (∏ j : Fin (d + 1), f j (e p j)) = f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
      rintro ⟨n, ν⟩
      simp [e, finConsProdEquiv_apply, Fin.prod_univ_succ]
    have hsumm : Summable (fun ν : Fin (d + 1) → ℕ ↦ ∏ j : Fin (d + 1), f j (ν j)) :=
      (e.summable_iff).mp (hmul.summable.congr fun p ↦ (hterm_eq p).symm)
    have htsum : (∑' ν : Fin (d + 1) → ℕ, ∏ j : Fin (d + 1), f j (ν j)) =
        ∏ j : Fin (d + 1), a j := by
      rw [← e.tsum_eq, tsum_congr hterm_eq, hmul.tsum_eq, Fin.prod_univ_succ]
    exact htsum ▸ hsumm.hasSum

private lemma sinc_pi_mul_bounds {μ δ : ℝ} (hμ : |μ| ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    Real.sinc (Real.pi * δ) ≤ Real.sinc (Real.pi * μ) ∧ Real.sinc (Real.pi * μ) ≤ 1 := by
  have hδ0 : 0 ≤ δ := (abs_nonneg μ).trans hμ
  have hsinc_abs : Real.sinc (Real.pi * μ) = Real.sinc (Real.pi * |μ|) := by
    rcases le_or_gt 0 μ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, mul_neg, Real.sinc_neg]
  rw [hsinc_abs]
  refine ⟨?_, Real.sinc_le_one _⟩
  rcases eq_or_lt_of_le (mul_le_mul_of_nonneg_left hμ Real.pi_pos.le) with heq | hlt
  · rw [heq]
  · exact (Real.strictAntiOn_sinc_Icc
      ⟨mul_nonneg Real.pi_pos.le (abs_nonneg μ), by nlinarith [Real.pi_pos]⟩
      ⟨mul_nonneg Real.pi_pos.le hδ0, by nlinarith [Real.pi_pos]⟩ hlt).le

/-- Multivariate Sun–Zhou synthesis perturbation bound: for `d ≥ 1`, `0 ≤ δ ≤ 1 / 4`, and any
`B ^ 2`-Bessel family `(expSystem d (t k))_{k ∈ ℕ}` (`0 ≤ B`), if `‖τ k - t k‖ ≤ δ` for all
`k ∈ s`, then
`‖∑ k ∈ s, a k • (expSystem d (t k) - expSystem d (τ k))‖ ≤ B * D_d(δ) * √(∑ k ∈ s, ‖a k‖²)`. -/
theorem norm_sum_expSystem_sub_le_sunZhouD {d : ℕ} (hd : 1 ≤ d) {t τ : ℕ → Fin d → ℝ}
    {B δ : ℝ} (hB : 0 ≤ B) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (ht : InnerProductSpace.IsBesselFamily ℂ (fun k : ℕ ↦ expSystem d (t k)) (B ^ 2))
    (s : Finset ℕ) (hτ : ∀ k ∈ s, ‖τ k - t k‖ ≤ δ) (a : ℕ → ℂ) :
    ‖∑ k ∈ s, a k • (expSystem d (t k) - expSystem d (τ k))‖ ≤
      B * sunZhouD d δ * √(∑ k ∈ s, ‖a k‖ ^ 2) := by
  let μ := (volume : Measure (Fin d → ℝ)).restrict (cubePi d)
  set u : Lp ℂ 2 μ := ∑ k ∈ s, a k • (expSystem d (t k) - expSystem d (τ k))
  by_cases hu : ‖u‖ = 0
  · rw [hu]
    have hD_nn : 0 ≤ sunZhouD d δ := by
      rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
      · simp
      · rcases eq_or_lt_of_le hδ1 with rfl | hδ_lt
        · linarith [one_le_sunZhouD_one_quarter hd]
        · exact (sunZhouD_pos (by omega) ⟨hδ_pos, hδ_lt⟩).le
    positivity
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
  let C_a : ℝ := √(∑ k ∈ s, ‖a k‖ ^ 2)
  -- Split off the constant (`α = 0`) term from the non-constant (`α ≠ 0`) Kadec modes:
  -- `1 - exp(i ⟨x, δ_k⟩) = (1 - ∏_j sinc(π δ_{k,j})) - ∑_{α ≠ 0} ∑_ν (...)`.
  let c₀ : ℕ → ℂ := fun k ↦
    a k * ((1 - ∏ j : Fin d, Real.sinc (Real.pi * (τ k - t k) j) : ℝ) : ℂ)
  let u₀ : Lp ℂ 2 μ := ∑ k ∈ s, c₀ k • expSystem d (t k)
  have hu₀_bound : ‖u₀‖ ≤ B * (1 - sunZhouG (Real.pi * δ) ^ d) * C_a := by
    have hsyn := finset_synthesis_bound_of_isBesselFamily hB ht s c₀
    have hg_nn : 0 ≤ sunZhouG (Real.pi * δ) := by
      rw [sunZhouG_def]
      exact Real.sinc_nonneg_of_abs_le_pi
        (by rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hδ0)]; nlinarith [Real.pi_pos])
    have hg_le1 : sunZhouG (Real.pi * δ) ≤ 1 := by
      rw [sunZhouG_def]; exact Real.sinc_le_one _
    have h1g_nn : 0 ≤ 1 - sunZhouG (Real.pi * δ) ^ d := by
      linarith [pow_le_one₀ hg_nn hg_le1 (n := d)]
    have hsq_le : ∑ k ∈ s, ‖c₀ k‖ ^ 2 ≤ ((1 - sunZhouG (Real.pi * δ) ^ d) * C_a) ^ 2 := by
      have hk_le : ∀ k ∈ s,
          ‖c₀ k‖ ^ 2 ≤ (1 - sunZhouG (Real.pi * δ) ^ d) ^ 2 * ‖a k‖ ^ 2 := by
        intro k hk
        have hprod_bounds :
            sunZhouG (Real.pi * δ) ^ d ≤ ∏ j : Fin d, Real.sinc (Real.pi * (τ k - t k) j) ∧
              ∏ j : Fin d, Real.sinc (Real.pi * (τ k - t k) j) ≤ 1 := by
          refine ⟨?_, ?_⟩
          · rw [sunZhouG_def]
            have hstep : ∀ S : Finset (Fin d),
                ∏ _ ∈ S, Real.sinc (Real.pi * δ) ≤
                  ∏ j ∈ S, Real.sinc (Real.pi * (τ k - t k) j) := by
              intro S
              induction S using Finset.induction_on with
              | empty => simp
              | @insert a S ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                have ha_b := sinc_pi_mul_bounds
                  ((abs_apply_le_norm (τ k - t k) a).trans (hτ k hk)) hδ1
                have hg_nn' : 0 ≤ Real.sinc (Real.pi * δ) := by
                  rw [← sunZhouG_def]; exact hg_nn
                have hS_nn : 0 ≤ ∏ _ ∈ S, Real.sinc (Real.pi * δ) :=
                  Finset.prod_nonneg fun _ _ ↦ hg_nn'
                exact mul_le_mul ha_b.1 ih hS_nn (hg_nn'.trans ha_b.1)
            simpa using hstep Finset.univ
          · have hstep : ∀ S : Finset (Fin d),
                ∏ j ∈ S, Real.sinc (Real.pi * (τ k - t k) j) ≤ 1 := by
              intro S
              induction S using Finset.induction_on with
              | empty => simp
              | @insert a S ha ih =>
                rw [Finset.prod_insert ha]
                have ha_b := sinc_pi_mul_bounds
                  ((abs_apply_le_norm (τ k - t k) a).trans (hτ k hk)) hδ1
                have ha_nn : 0 ≤ Real.sinc (Real.pi * (τ k - t k) a) := hg_nn.trans ha_b.1
                have hS_nn : 0 ≤ ∏ j ∈ S, Real.sinc (Real.pi * (τ k - t k) j) :=
                  Finset.prod_nonneg fun j _ ↦ hg_nn.trans
                    (sinc_pi_mul_bounds ((abs_apply_le_norm (τ k - t k) j).trans (hτ k hk)) hδ1).1
                calc Real.sinc (Real.pi * (τ k - t k) a) *
                        ∏ j ∈ S, Real.sinc (Real.pi * (τ k - t k) j)
                    ≤ 1 * 1 := mul_le_mul ha_b.2 ih hS_nn zero_le_one
                  _ = 1 := one_mul 1
            exact hstep Finset.univ
        have habs :
            |1 - ∏ j : Fin d, Real.sinc (Real.pi * (τ k - t k) j)| ≤
              1 - sunZhouG (Real.pi * δ) ^ d := by
          rw [abs_of_nonneg (by linarith [hprod_bounds.2])]
          linarith [hprod_bounds.1]
        dsimp only [c₀]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        calc ‖a k‖ ^ 2 * |1 - ∏ j : Fin d, Real.sinc (Real.pi * (τ k - t k) j)| ^ 2
            ≤ ‖a k‖ ^ 2 * (1 - sunZhouG (Real.pi * δ) ^ d) ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) habs 2) (sq_nonneg _)
          _ = (1 - sunZhouG (Real.pi * δ) ^ d) ^ 2 * ‖a k‖ ^ 2 := by ring
      calc ∑ k ∈ s, ‖c₀ k‖ ^ 2
          ≤ ∑ k ∈ s, (1 - sunZhouG (Real.pi * δ) ^ d) ^ 2 * ‖a k‖ ^ 2 := Finset.sum_le_sum hk_le
        _ = (1 - sunZhouG (Real.pi * δ) ^ d) ^ 2 * ∑ k ∈ s, ‖a k‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = ((1 - sunZhouG (Real.pi * δ) ^ d) * C_a) ^ 2 := by
            dsimp [C_a]
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ‖u₀‖ ≤ B * √(∑ k ∈ s, ‖c₀ k‖ ^ 2) := hsyn
      _ ≤ B * √(((1 - sunZhouG (Real.pi * δ) ^ d) * C_a) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_le) hB
      _ = B * (1 - sunZhouG (Real.pi * δ) ^ d) * C_a := by
          rw [Real.sqrt_sq (mul_nonneg h1g_nn (Real.sqrt_nonneg _)), mul_assoc]
  set u₁ : Lp ℂ 2 μ := u - u₀
  have hu_le : ‖u‖ ≤ ‖u₀‖ + ‖u₁‖ := by
    have : u = u₀ + u₁ := by simp [u₁]
    rw [this]; exact norm_add_le u₀ u₁
  let NonZeroMode := {α : Fin d → Fin 3 // α ≠ 0}
  let Idx := NonZeroMode × (Fin d → ℕ)
  let M_idx : Idx → ℝ := fun p ↦
    B * (∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j)) * C_a
  let M_term : Idx → ℝ := fun p ↦
    ∑ k ∈ s, ‖a k‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∏ j : Fin d, ‖kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)‖
  have hM_term_summable : Summable M_term := by
    refine summable_sum fun k hk ↦ ?_
    have h_all : Summable (fun q : (Fin d → Fin 3) × (Fin d → ℕ) ↦
        ∏ j : Fin d, ‖kadecModeCoeff (q.1 j) ((τ k - t k) j) (q.2 j)‖) := by
      refine (summable_prod_of_nonneg (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).mpr
        ⟨?_, ?_⟩
      · intro α
        exact (hasSum_pi_prod_real
          (fun _ _ ↦ norm_nonneg _)
          (fun j ↦ (hasSum_norm_kadecModeCoeff (α j)
            ((abs_apply_le_norm (τ k - t k) j).trans (hτ k hk)) hδ1).choose_spec.1.summable)
          (fun j ↦ (hasSum_norm_kadecModeCoeff (α j)
            ((abs_apply_le_norm (τ k - t k) j).trans (hτ k hk)) hδ1).choose_spec.1)).summable
      · exact (hasSum_fintype _).summable
    have hinj : Function.Injective (fun p : Idx ↦ (p.1.1, p.2)) := by
      intro ⟨⟨α₁, h₁⟩, ν₁⟩ ⟨⟨α₂, h₂⟩, ν₂⟩ h
      cases h; rfl
    exact (h_all.comp_injective hinj).mul_left (‖a k‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2))
  have hM_idx_hasSum : HasSum M_idx (B * (sunZhouF (Real.pi * δ) ^ d - 1) * C_a) := by
    have hα_sum : (∑ α : NonZeroMode, ∏ j : Fin d, kadecModeBound (α.1 j) δ) =
        sunZhouF (Real.pi * δ) ^ d - 1 := by
      have htotal : (∑ α : Fin d → Fin 3, ∏ j : Fin d, kadecModeBound (α j) δ) =
          sunZhouF (Real.pi * δ) ^ d := by
        rw [← Fintype.prod_sum (fun (_ : Fin d) (m : Fin 3) ↦ kadecModeBound m δ)]
        simp only [sum_kadecModeBound, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hzero : (∏ j : Fin d, kadecModeBound ((0 : Fin d → Fin 3) j) δ) = 1 := by
        simp [kadecModeBound]
      rw [← htotal, ← hzero, ← Finset.add_sum_erase Finset.univ
        (fun α : Fin d → Fin 3 ↦ ∏ j : Fin d, kadecModeBound (α j) δ) (Finset.mem_univ 0)]
      have h_eq : (∑ α ∈ Finset.univ.erase (0 : Fin d → Fin 3),
          ∏ j : Fin d, kadecModeBound (α j) δ) =
          ∑ α : NonZeroMode, ∏ j : Fin d, kadecModeBound (α.1 j) δ := by
        refine Finset.sum_bij (fun α hα ↦ ⟨α, (Finset.mem_erase.mp hα).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨α, hα⟩ _ ↦ ⟨α, Finset.mem_erase.mpr ⟨hα, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      linarith
    have hν_hs : ∀ α : NonZeroMode,
        HasSum (fun ν : Fin d → ℕ ↦ ∏ j : Fin d, kadecModeTermBound (α.1 j) δ (ν j))
          (∏ j : Fin d, kadecModeBound (α.1 j) δ) := fun α ↦
      hasSum_pi_prod_real
        (fun j n ↦ kadecModeTermBound_nonneg (α.1 j) δ n)
        (fun j ↦ (hasSum_kadecModeTermBound (α.1 j) hδ0 hδ1).summable)
        (fun j ↦ hasSum_kadecModeTermBound (α.1 j) hδ0 hδ1)
    let g : NonZeroMode → Idx → ℝ := fun α p ↦
      if p.1 = α then ∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j) else 0
    have hα_piece : ∀ α : NonZeroMode,
        HasSum (g α) (∏ j : Fin d, kadecModeBound (α.1 j) δ) := by
      intro α
      let emb : (Fin d → ℕ) → Idx := fun ν ↦ (α, ν)
      have hemb_inj : Function.Injective emb := fun _ _ h ↦ (Prod.mk.inj h).2
      have hsupp : ∀ p : Idx, p ∉ Set.range emb → g α p = 0 := by
        intro p hp
        simp only [g, ite_eq_right_iff]
        intro h
        exact False.elim (hp ⟨p.2, Prod.ext h.symm rfl⟩)
      rw [← hemb_inj.hasSum_iff hsupp]
      have hcomp_eq : g α ∘ emb =
          fun ν : Fin d → ℕ ↦ ∏ j : Fin d, kadecModeTermBound (α.1 j) δ (ν j) := by
        ext ν
        simp [g, emb]
      rw [hcomp_eq]
      exact hν_hs α
    have hsum_all : HasSum (fun p : Idx ↦ ∑ α : NonZeroMode, g α p)
        (∑ α : NonZeroMode, ∏ j : Fin d, kadecModeBound (α.1 j) δ) :=
      hasSum_sum fun α _ ↦ hα_piece α
    have hsum_eq : (fun p : Idx ↦ ∑ α : NonZeroMode, g α p) =
        fun p : Idx ↦ ∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j) := by
      ext p
      simp [g]
    rw [hsum_eq, hα_sum] at hsum_all
    exact (hsum_all.mul_left B).mul_right C_a
  let term : Idx → (Fin d → ℝ) → ℂ := fun p x ↦
    starRingEnd ℂ ((u₁ : (Fin d → ℝ) → ℂ) x) *
      ∑ k ∈ s, (-a k) *
        ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
        (∏ j : Fin d, kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)) *
        (∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j))
  have hterm_meas : ∀ p : Idx, AEStronglyMeasurable (term p) μ := fun p ↦ by
    refine (Lp.aestronglyMeasurable u₁).star.mul ?_
    refine Finset.aestronglyMeasurable_fun_sum s fun k _ ↦ ?_
    have hsum_cont : Continuous fun x : Fin d → ℝ ↦
        ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ) := by
      have hstep : ∀ S : Finset (Fin d),
          Continuous fun x : Fin d → ℝ ↦ ∑ j ∈ S, (x j : ℂ) * (t k j : ℂ) := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert a S ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact ((Complex.continuous_ofReal.comp (continuous_apply a)).mul continuous_const).add ih
      exact hstep Finset.univ
    have hprod_cont : Continuous fun x : Fin d → ℝ ↦
        ∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j) := by
      have hstep : ∀ S : Finset (Fin d),
          Continuous fun x : Fin d → ℝ ↦ ∏ j ∈ S, kadecModeTrig (p.1.1 j) (p.2 j) (x j) := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert a S ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact ((continuous_kadecModeTrig (p.1.1 a) (p.2 a)).comp (continuous_apply a)).mul ih
      exact hstep Finset.univ
    have hc : Continuous fun x : Fin d → ℝ ↦
        (-a k) *
          ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
          (∏ j : Fin d, kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)) *
          (∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j)) :=
      (((continuous_const.mul (continuous_const.mul
        (Continuous.cexp (continuous_const.mul hsum_cont)))).mul continuous_const).mul hprod_cont)
    exact hc.aestronglyMeasurable
  have hterm_bound : ∀ p : Idx, ∀ᵐ x ∂μ,
      ‖term p x‖ ≤ ‖(u₁ : (Fin d → ℝ) → ℂ) x‖ * M_term p := by
    intro p
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only [term, M_term]
    rw [norm_mul, RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖∑ k ∈ s, (-a k) *
            ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
            (∏ j : Fin d, kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)) *
            (∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j))‖
        ≤ ∑ k ∈ s, ‖(-a k) *
            ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
            (∏ j : Fin d, kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)) *
            (∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ s, ‖a k‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
            ∏ j : Fin d, ‖kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hunit : ‖Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))‖ = 1 := by
            have heq : Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ) =
                ((∑ j : Fin d, x j * t k j : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq, Complex.norm_exp_ofReal_mul_I]
          have htrig_le : ‖∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j)‖ ≤ 1 :=
            prod_kadecModeTrig_norm_le_one p.1.1 p.2 x
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), hunit, mul_one, norm_prod]
          exact mul_le_of_le_one_right (by positivity) htrig_le
  have hu₁_norm_int : Integrable (fun x : Fin d → ℝ ↦ ‖(u₁ : (Fin d → ℝ) → ℂ) x‖) μ :=
    (Lp.memLp u₁).norm.integrable one_le_two
  have hdom_summable : Summable (fun p : Idx ↦ ∫ x, ‖term p x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun p ↦ ?_) (hM_term_summable.mul_left (∫ x, ‖(u₁ : (Fin d → ℝ) → ℂ) x‖ ∂μ))
    have hbound' : ∀ᵐ x ∂μ, ‖term p x‖ ≤ M_term p * ‖(u₁ : (Fin d → ℝ) → ℂ) x‖ := by
      filter_upwards [hterm_bound p] with x hx
      exact hx.trans_eq (mul_comm (‖(u₁ : (Fin d → ℝ) → ℂ) x‖) (M_term p))
    have hle := integral_mono_ae
      ((hu₁_norm_int.const_mul (M_term p)).mono' (hterm_meas p) hbound').norm
      (hu₁_norm_int.const_mul (M_term p)) hbound'
    rw [integral_const_mul] at hle
    exact hle.trans_eq (mul_comm (M_term p) (∫ x, ‖(u₁ : (Fin d → ℝ) → ℂ) x‖ ∂μ))
  have hae_u₁ : (fun x : Fin d → ℝ ↦ starRingEnd ℂ ((u₁ : (Fin d → ℝ) → ℂ) x) *
      (u₁ : (Fin d → ℝ) → ℂ) x) =ᵐ[μ] fun x ↦ ∑' p : Idx, term p x := by
    have hu₁_ae : ((u₁ : Lp ℂ 2 μ) : (Fin d → ℝ) → ℂ) =ᵐ[μ]
        fun x ↦ ∑ k ∈ s, a k *
          ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
          (((∏ j : Fin d, Real.sinc (Real.pi * (τ k - t k) j) : ℝ) : ℂ) -
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ))) := by
      filter_upwards [Lp.coeFn_sub u u₀,
        coeFn_finset_sum_cubePi s (fun k ↦ a k • (expSystem d (t k) - expSystem d (τ k))),
        coeFn_finset_sum_cubePi s (fun k ↦ c₀ k • expSystem d (t k)),
        (eventually_all_finset s).mpr fun k _ ↦
          Lp.coeFn_smul (a k) (expSystem d (t k) - expSystem d (τ k)),
        (eventually_all_finset s).mpr fun k _ ↦
          Lp.coeFn_smul (c₀ k) (expSystem d (t k)),
        (eventually_all_finset s).mpr fun k _ ↦
          Lp.coeFn_sub (expSystem d (t k)) (expSystem d (τ k)),
        (eventually_all_finset s).mpr fun k _ ↦ coeFn_expSystem d (t k),
        (eventually_all_finset s).mpr fun k _ ↦ coeFn_expSystem d (τ k)]
        with x hsub_u hsum1 hsum2 hsm1 hsm2 hsub_e ht_x hτ_x
      change ((u - u₀ : Lp ℂ 2 μ) : (Fin d → ℝ) → ℂ) x = _
      rw [hsub_u, Pi.sub_apply, hsum1, hsum2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hsm1 k hk, Pi.smul_apply, smul_eq_mul, hsm2 k hk, Pi.smul_apply, smul_eq_mul,
        hsub_e k hk, Pi.sub_apply, ht_x k hk, hτ_x k hk]
      have hexp_split : Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (τ k j : ℂ)) =
          Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ)) *
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [Pi.sub_apply, Complex.ofReal_sub, ← mul_add]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      dsimp only [c₀]
      rw [hexp_split]
      push_cast
      ring
    filter_upwards [hu₁_ae, ae_restrict_mem (measurableSet_cubePi d)] with x hux hx_cube
    have hk_expand : ∀ k ∈ s,
        a k *
          ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
          (((∏ j : Fin d, Real.sinc (Real.pi * (τ k - t k) j) : ℝ) : ℂ) -
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ))) =
        ∑' p : Idx, (-a k) *
          ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
          (∏ j : Fin d, kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)) *
          (∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j)) := by
      intro k hk
      have hμ_lt : ∀ j : Fin d, |(τ k - t k) j| < 1 / 2 := fun j ↦
        ((abs_apply_le_norm (τ k - t k) j).trans (hτ k hk)).trans_lt (by linarith)
      have hx_j : ∀ j : Fin d, x j ∈ Set.Icc (-Real.pi) Real.pi := mem_cubePi.mp hx_cube
      have h1d : ∀ j : Fin d,
          HasSum (fun n : ℕ ↦ ∑ m : Fin 3,
              kadecModeCoeff m ((τ k - t k) j) n * kadecModeTrig m n (x j))
            (Complex.exp (Complex.I * (((τ k - t k) j : ℝ) : ℂ) * (x j : ℂ))) := fun j ↦
        hasSum_kadecMode_sum3 (hμ_lt j) (hx_j j)
      have h1d_norm : ∀ j : Fin d,
          Summable (fun n : ℕ ↦ ‖∑ m : Fin 3,
              kadecModeCoeff m ((τ k - t k) j) n * kadecModeTrig m n (x j)‖) := fun j ↦ by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          (summable_sum (s := Finset.univ) fun m _ ↦
            (hasSum_norm_kadecModeCoeff m ((abs_apply_le_norm (τ k - t k) j).trans (hτ k hk))
              hδ1).choose_spec.1.summable)
        calc ‖∑ m : Fin 3, kadecModeCoeff m ((τ k - t k) j) n * kadecModeTrig m n (x j)‖
            ≤ ∑ m : Fin 3, ‖kadecModeCoeff m ((τ k - t k) j) n * kadecModeTrig m n (x j)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ m : Fin 3, ‖kadecModeCoeff m ((τ k - t k) j) n‖ := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              rw [norm_mul]
              exact mul_le_of_le_one_right (norm_nonneg (kadecModeCoeff m ((τ k - t k) j) n))
                (norm_kadecModeTrig_le_one m n (x j))
      have hprod_hs := hasSum_pi_prod_complex h1d_norm h1d
      have hexp_prod :
          (∏ j : Fin d, Complex.exp (Complex.I * (((τ k - t k) j : ℝ) : ℂ) * (x j : ℂ))) =
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) := by
        rw [← Complex.exp_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp_prod] at hprod_hs
      have hprod_expand :
          (fun ν : Fin d → ℕ ↦
              ∏ j : Fin d, ∑ m : Fin 3,
                kadecModeCoeff m ((τ k - t k) j) (ν j) * kadecModeTrig m (ν j) (x j)) =
            fun ν : Fin d → ℕ ↦
              ∑ α : Fin d → Fin 3,
                (∏ j : Fin d, kadecModeCoeff (α j) ((τ k - t k) j) (ν j)) *
                  (∏ j : Fin d, kadecModeTrig (α j) (ν j) (x j)) := by
        ext ν
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.prod_mul_distrib]
      rw [hprod_expand] at hprod_hs
      have hα_summ : ∀ α : Fin d → Fin 3,
          Summable (fun ν : Fin d → ℕ ↦
            (∏ j : Fin d, kadecModeCoeff (α j) ((τ k - t k) j) (ν j)) *
              (∏ j : Fin d, kadecModeTrig (α j) (ν j) (x j))) := by
        intro α
        refine Summable.of_norm_bounded
          (hasSum_pi_prod_real
            (fun _ _ ↦ norm_nonneg _)
            (fun j ↦ (hasSum_norm_kadecModeCoeff (α j)
              ((abs_apply_le_norm (τ k - t k) j).trans (hτ k hk)) hδ1).choose_spec.1.summable)
            (fun j ↦ (hasSum_norm_kadecModeCoeff (α j)
              ((abs_apply_le_norm (τ k - t k) j).trans (hτ k hk)) hδ1).choose_spec.1)).summable
          fun ν ↦ ?_
        rw [norm_mul, norm_prod]
        exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (prod_kadecModeTrig_norm_le_one α ν x)
      have hsum_α_ν :
          (∑ α : Fin d → Fin 3, ∑' ν : Fin d → ℕ,
              (∏ j : Fin d, kadecModeCoeff (α j) ((τ k - t k) j) (ν j)) *
                (∏ j : Fin d, kadecModeTrig (α j) (ν j) (x j))) =
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) := by
        rw [← Summable.tsum_finsetSum fun α _ ↦ hα_summ α]
        exact hprod_hs.tsum_eq
      have h0_term :
          (∑' ν : Fin d → ℕ,
              (∏ j : Fin d, kadecModeCoeff ((0 : Fin d → Fin 3) j) ((τ k - t k) j) (ν j)) *
                (∏ j : Fin d, kadecModeTrig ((0 : Fin d → Fin 3) j) (ν j) (x j))) =
            ((∏ j : Fin d, Real.sinc (Real.pi * (τ k - t k) j) : ℝ) : ℂ) := by
        have hhs0 : HasSum
            (fun ν : Fin d → ℕ ↦
              (∏ j : Fin d, kadecModeCoeff ((0 : Fin d → Fin 3) j) ((τ k - t k) j) (ν j)) *
                (∏ j : Fin d, kadecModeTrig ((0 : Fin d → Fin 3) j) (ν j) (x j)))
            ((∏ j : Fin d, Real.sinc (Real.pi * (τ k - t k) j) : ℝ) : ℂ) := by
          have h0_eq :
              ((fun ν : Fin d → ℕ ↦
                  (∏ j : Fin d, kadecModeCoeff ((0 : Fin d → Fin 3) j) ((τ k - t k) j) (ν j)) *
                    (∏ j : Fin d, kadecModeTrig ((0 : Fin d → Fin 3) j) (ν j) (x j))) 0) =
                ((∏ j : Fin d, Real.sinc (Real.pi * (τ k - t k) j) : ℝ) : ℂ) := by
            simp [kadecModeCoeff, kadecModeTrig]
          rw [← h0_eq]
          refine hasSum_single (0 : Fin d → ℕ) fun ν hν ↦ ?_
          have hj : ∃ j : Fin d, ν j ≠ 0 := by
            by_contra! hall
            exact hν (funext hall)
          obtain ⟨j₀, hj₀⟩ := hj
          have hprod0 : (∏ j : Fin d, kadecModeCoeff 0 ((τ k - t k) j) (ν j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [kadecModeCoeff, hj₀])
          simp only [Pi.zero_apply, hprod0, zero_mul]
        exact hhs0.tsum_eq
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin d → Fin 3)), h0_term]
        at hsum_α_ν
      have hsub_eq :
          ((∏ j : Fin d, Real.sinc (Real.pi * (τ k - t k) j) : ℝ) : ℂ) -
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) =
          -∑ α ∈ Finset.univ.erase (0 : Fin d → Fin 3), ∑' ν : Fin d → ℕ,
            (∏ j : Fin d, kadecModeCoeff (α j) ((τ k - t k) j) (ν j)) *
              (∏ j : Fin d, kadecModeTrig (α j) (ν j) (x j)) := by
        rw [← hsum_α_ν]
        ring
      rw [hsub_eq]
      have h_nz :
          (∑ α ∈ Finset.univ.erase (0 : Fin d → Fin 3), ∑' ν : Fin d → ℕ,
              (∏ j : Fin d, kadecModeCoeff (α j) ((τ k - t k) j) (ν j)) *
                (∏ j : Fin d, kadecModeTrig (α j) (ν j) (x j))) =
            ∑' p : Idx,
              (∏ j : Fin d, kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)) *
                (∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j)) := by
        have h_bij :
            (∑ α ∈ Finset.univ.erase (0 : Fin d → Fin 3), ∑' ν : Fin d → ℕ,
                (∏ j : Fin d, kadecModeCoeff (α j) ((τ k - t k) j) (ν j)) *
                  (∏ j : Fin d, kadecModeTrig (α j) (ν j) (x j))) =
              ∑ α : NonZeroMode, ∑' ν : Fin d → ℕ,
                (∏ j : Fin d, kadecModeCoeff (α.1 j) ((τ k - t k) j) (ν j)) *
                  (∏ j : Fin d, kadecModeTrig (α.1 j) (ν j) (x j)) :=
          Finset.sum_bij (fun α hα ↦ ⟨α, (Finset.mem_erase.mp hα).1⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun ⟨α, hα⟩ _ ↦ ⟨α, Finset.mem_erase.mpr ⟨hα, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [h_bij]
        let G : Idx → ℂ := fun p ↦
          (∏ j : Fin d, kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)) *
            (∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j))
        have hG_summ : Summable G := by
          have hG_norm_summ : Summable fun p : Idx ↦ ‖G p‖ := by
            refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
              (c := ∑ α : NonZeroMode, ∑' ν : Fin d → ℕ, ‖G (α, ν)‖) fun S ↦ ?_
            have hsub : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd := fun p hp ↦
              Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
            calc ∑ p ∈ S, ‖G p‖
                ≤ ∑ p ∈ S.image Prod.fst ×ˢ S.image Prod.snd, ‖G p‖ :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
              _ = ∑ α ∈ S.image Prod.fst, ∑ ν ∈ S.image Prod.snd, ‖G (α, ν)‖ :=
                  Finset.sum_product _ _ _
              _ ≤ ∑ α ∈ S.image Prod.fst, ∑' ν : Fin d → ℕ, ‖G (α, ν)‖ :=
                  Finset.sum_le_sum fun α _ ↦
                    (hα_summ α.1).norm.sum_le_tsum _ fun _ _ ↦ norm_nonneg _
              _ ≤ ∑ α : NonZeroMode, ∑' ν : Fin d → ℕ, ‖G (α, ν)‖ :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun _ _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _
          exact hG_norm_summ.of_norm
        rw [hG_summ.tsum_prod, tsum_fintype]
      let G₀ : Idx → ℂ := fun p ↦
        (∏ j : Fin d, kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)) *
          (∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j))
      rw [h_nz]
      have h_eq_term : (fun p : Idx ↦
          (-a k *
              ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
              ∏ j : Fin d, kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)) *
            ∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j)) =
          fun p : Idx ↦ (-a k *
              ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ)))) * G₀ p :=
        funext fun p ↦ by dsimp only [G₀]; ring
      rw [h_eq_term, tsum_mul_left]
      ring
    have hsumm_idx : ∀ k ∈ s, Summable (fun p : Idx ↦
        (-a k) *
          ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
          (∏ j : Fin d, kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)) *
          (∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j))) := by
      intro k hk
      refine Summable.of_norm_bounded (hM_term_summable) fun p ↦ ?_
      have hunit : ‖Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))‖ = 1 := by
        have heq : Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ) =
            ((∑ j : Fin d, x j * t k j : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.norm_exp_ofReal_mul_I]
      have htrig_le : ‖∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j)‖ ≤ 1 :=
        prod_kadecModeTrig_norm_le_one p.1.1 p.2 x
      calc ‖(-a k) *
              ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
              (∏ j : Fin d, kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)) *
              (∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j))‖
          ≤ ‖a k‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
              ∏ j : Fin d, ‖kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)‖ := by
            rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_real,
              Real.norm_of_nonneg (by positivity), hunit, mul_one, norm_prod]
            exact mul_le_of_le_one_right (by positivity) htrig_le
        _ ≤ M_term p :=
            Finset.single_le_sum (f := fun k' ↦ ‖a k'‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
              ∏ j : Fin d, ‖kadecModeCoeff (p.1.1 j) ((τ k' - t k') j) (p.2 j)‖)
              (fun _ _ ↦ by positivity) hk
    have h_rhs_eq :
        (∑ k ∈ s, a k *
          ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
          (((∏ j : Fin d, Real.sinc (Real.pi * (τ k - t k) j) : ℝ) : ℂ) -
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)))) =
        ∑' p : Idx, ∑ k ∈ s,
          (-a k) *
            ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
            (∏ j : Fin d, kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)) *
            (∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j)) := by
      rw [Finset.sum_congr rfl hk_expand]
      exact (Summable.tsum_finsetSum hsumm_idx).symm
    calc starRingEnd ℂ ((u₁ : (Fin d → ℝ) → ℂ) x) * (u₁ : (Fin d → ℝ) → ℂ) x
        = starRingEnd ℂ ((u₁ : (Fin d → ℝ) → ℂ) x) *
            ∑' p : Idx, ∑ k ∈ s,
              (-a k) *
                ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
                (∏ j : Fin d, kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)) *
                (∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j)) := by
          rw [← h_rhs_eq]
          exact congrArg (starRingEnd ℂ ((u₁ : (Fin d → ℝ) → ℂ) x) * ·) hux
      _ = ∑' p : Idx, term p x := by
          rw [← tsum_mul_left]
  have hterm_int_le : ∀ p : Idx, ‖∫ x, term p x ∂μ‖ ≤ ‖u₁‖ * M_idx p := by
    intro p
    let Φ : (Fin d → ℝ) → ℂ := fun x ↦ ∏ j : Fin d, kadecModeTrig (p.1.1 j) (p.2 j) (x j)
    have hΦ_cont : Continuous Φ := by
      dsimp [Φ]
      have hstep : ∀ S : Finset (Fin d),
          Continuous fun x : Fin d → ℝ ↦ ∏ j ∈ S, kadecModeTrig (p.1.1 j) (p.2 j) (x j) := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert a S ha ih =>
          simp_rw [Finset.prod_insert ha]
          exact ((continuous_kadecModeTrig (p.1.1 a) (p.2 a)).comp (continuous_apply a)).mul ih
      exact hstep Finset.univ
    have hΦ_le : ∀ x ∈ cubePi d, ‖Φ x‖ ≤ 1 := fun _ _ ↦
      prod_kadecModeTrig_norm_le_one p.1.1 p.2 _
    let b_p : ℕ → ℂ := fun k ↦
      (-a k) * ∏ j : Fin d, kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)
    let v_p : Lp ℂ 2 μ := ∑ k ∈ s, b_p k • expSystem d (t k)
    have hint_eq : ∫ x, term p x ∂μ =
        ⟪u₁, mulBoundedCubePi Φ 1 hΦ_cont zero_le_one hΦ_le v_p⟫_ℂ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_mulBoundedCubePi Φ 1 hΦ_cont zero_le_one hΦ_le v_p,
        coeFn_finset_sum_cubePi s (fun k ↦ b_p k • expSystem d (t k)),
        (eventually_all_finset s).mpr fun k _ ↦ Lp.coeFn_smul (b_p k) (expSystem d (t k)),
        (eventually_all_finset s).mpr fun k _ ↦ coeFn_expSystem d (t k)]
        with x hmul hsum hsm h_ex
      dsimp only [term, b_p, Φ]
      rw [hmul, hsum, RCLike.inner_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hsm k hk, Pi.smul_apply, smul_eq_mul, h_ex k hk]
      ring
    rw [hint_eq]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) u₁
      (mulBoundedCubePi Φ 1 hΦ_cont zero_le_one hΦ_le v_p)
    have hmul_b := norm_mulBoundedCubePi_le Φ 1 hΦ_cont zero_le_one hΦ_le v_p
    rw [one_mul] at hmul_b
    have hbound_prod_nn : 0 ≤ ∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j) :=
      Finset.prod_nonneg fun j _ ↦ kadecModeTermBound_nonneg (p.1.1 j) δ (p.2 j)
    have hv_b : ‖v_p‖ ≤ B * (∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j)) * C_a := by
      have hsyn := finset_synthesis_bound_of_isBesselFamily hB ht s b_p
      have hsq_le : ∑ k ∈ s, ‖b_p k‖ ^ 2 ≤
          ((∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j)) * C_a) ^ 2 := by
        have hk_le : ∀ k ∈ s,
            ‖b_p k‖ ^ 2 ≤
              (∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j)) ^ 2 * ‖a k‖ ^ 2 := by
          intro k hk
          dsimp only [b_p]
          rw [norm_mul, norm_neg, norm_prod, mul_pow]
          have hcoeff_prod :
              (∏ j : Fin d, ‖kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)‖) ≤
                ∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j) := by
            have hstep : ∀ S : Finset (Fin d),
                (∏ j ∈ S, ‖kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)‖) ≤
                  ∏ j ∈ S, kadecModeTermBound (p.1.1 j) δ (p.2 j) := by
              intro S
              induction S using Finset.induction_on with
              | empty => simp
              | @insert a S ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha]
                have ha_le : ‖kadecModeCoeff (p.1.1 a) ((τ k - t k) a) (p.2 a)‖ ≤
                    kadecModeTermBound (p.1.1 a) δ (p.2 a) :=
                  norm_kadecModeCoeff_le_kadecModeTermBound (p.1.1 a)
                    ((abs_apply_le_norm (τ k - t k) a).trans (hτ k hk)) hδ1 (p.2 a)
                exact mul_le_mul ha_le ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                  (kadecModeTermBound_nonneg (p.1.1 a) δ (p.2 a))
            exact hstep Finset.univ
          calc ‖a k‖ ^ 2 * (∏ j : Fin d, ‖kadecModeCoeff (p.1.1 j) ((τ k - t k) j) (p.2 j)‖) ^ 2
              ≤ ‖a k‖ ^ 2 * (∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j)) ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hcoeff_prod 2)
                  (sq_nonneg _)
            _ = (∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j)) ^ 2 * ‖a k‖ ^ 2 := by ring
        calc ∑ k ∈ s, ‖b_p k‖ ^ 2
            ≤ ∑ k ∈ s, (∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j)) ^ 2 * ‖a k‖ ^ 2 :=
              Finset.sum_le_sum hk_le
          _ = (∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j)) ^ 2 * ∑ k ∈ s, ‖a k‖ ^ 2 := by
              rw [← Finset.mul_sum]
          _ = ((∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j)) * C_a) ^ 2 := by
              dsimp [C_a]
              rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      calc ‖v_p‖ ≤ B * √(∑ k ∈ s, ‖b_p k‖ ^ 2) := hsyn
        _ ≤ B * √(((∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j)) * C_a) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_le) hB
        _ = B * (∏ j : Fin d, kadecModeTermBound (p.1.1 j) δ (p.2 j)) * C_a := by
            rw [Real.sqrt_sq (mul_nonneg hbound_prod_nn (Real.sqrt_nonneg _)), mul_assoc]
    exact hcs.trans (mul_le_mul_of_nonneg_left (hmul_b.trans hv_b) (norm_nonneg u₁))
  have hu₁_bound : ‖u₁‖ ≤ B * (sunZhouF (Real.pi * δ) ^ d - 1) * C_a := by
    by_cases hu₁0 : ‖u₁‖ = 0
    · rw [hu₁0]
      have hf1 : 1 ≤ sunZhouF (Real.pi * δ) := by
        rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
        · simp
        · rcases eq_or_lt_of_le hδ1 with rfl | hδ_lt
          · have hsinc_nn : 0 ≤ Real.sinc (Real.pi * (1 / 4 : ℝ)) := by
              rw [Real.sinc_of_ne_zero (by positivity)]
              exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
                (by nlinarith [Real.pi_pos])) (by positivity)
            have hcos_eq : Real.cos (Real.pi * (1 / 4 : ℝ)) = Real.sin (Real.pi * (1 / 4 : ℝ)) := by
              have h1 : Real.pi * (1 / 4 : ℝ) = Real.pi / 4 := by ring
              rw [h1, Real.cos_pi_div_four, Real.sin_pi_div_four]
            rw [sunZhouF_def]
            linarith
          · exact (one_lt_sunZhouF_of_mem_Ioo
              ⟨mul_pos Real.pi_pos hδ_pos, by nlinarith [Real.pi_pos]⟩).le
      have hfd1 : 1 ≤ sunZhouF (Real.pi * δ) ^ d := one_le_pow₀ hf1
      positivity
    have hu₁_pos : 0 < ‖u₁‖ := lt_of_le_of_ne (norm_nonneg u₁) (Ne.symm hu₁0)
    have h_inner_eq : ((‖u₁‖ : ℂ) ^ 2) = ∑' p : Idx, ∫ x, term p x ∂μ := by
      have hint_real :
          ((∫ a, starRingEnd ℂ ((u₁ : (Fin d → ℝ) → ℂ) a) *
              (u₁ : (Fin d → ℝ) → ℂ) a ∂μ).re : ℂ) =
            ∫ a, starRingEnd ℂ ((u₁ : (Fin d → ℝ) → ℂ) a) * (u₁ : (Fin d → ℝ) → ℂ) a ∂μ := by
        refine Complex.conj_eq_iff_re.mp ?_
        rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
        simp only [map_mul, starRingEnd_self_apply]
        exact mul_comm _ _
      rw [← Complex.ofReal_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ) u₁, L2.inner_def]
      simp only [RCLike.inner_apply, RCLike.re_to_complex]
      have hcomm :
          (∫ a, (u₁ : (Fin d → ℝ) → ℂ) a * starRingEnd ℂ ((u₁ : (Fin d → ℝ) → ℂ) a) ∂μ) =
            ∫ a, starRingEnd ℂ ((u₁ : (Fin d → ℝ) → ℂ) a) * (u₁ : (Fin d → ℝ) → ℂ) a ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun a ↦ mul_comm _ _)
      rw [hcomm, hint_real, integral_congr_ae hae_u₁]
      have hterm_int : ∀ p : Idx, Integrable (term p) μ := fun p ↦
        (hu₁_norm_int.mul_const (M_term p)).mono' (hterm_meas p) (by
          filter_upwards [hterm_bound p] with x hx
          exact hx.trans_eq (by ring))
      have h_lint_ne_top : (∑' p : Idx, ∫⁻ a, ‖term p a‖ₑ ∂μ) ≠ ⊤ := by
        have heq : (fun p : Idx ↦ ∫⁻ a, ‖term p a‖ₑ ∂μ) =
            fun p : Idx ↦ ENNReal.ofReal (∫ x, ‖term p x‖ ∂μ) := funext fun p ↦ by
          simp_rw [← ofReal_norm]
          exact (ofReal_integral_eq_lintegral_ofReal (hterm_int p).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
        rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          hdom_summable]
        exact ENNReal.ofReal_ne_top
      exact integral_tsum hterm_meas h_lint_ne_top
    have h_summ_int : Summable (fun p : Idx ↦ ∫ x, term p x ∂μ) :=
      Summable.of_norm_bounded hdom_summable fun p ↦ norm_integral_le_integral_norm _
    have h_summ_bound : Summable (fun p : Idx ↦ ‖u₁‖ * M_idx p) :=
      hM_idx_hasSum.summable.mul_left ‖u₁‖
    have h_norm_sq_real : ‖u₁‖ ^ 2 = ‖(∑' p : Idx, ∫ x, term p x ∂μ : ℂ)‖ := by
      rw [← h_inner_eq, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u₁)]
    have hnorm_sq_le : ‖u₁‖ ^ 2 ≤ ‖u₁‖ * (B * (sunZhouF (Real.pi * δ) ^ d - 1) * C_a) := by
      rw [h_norm_sq_real]
      calc ‖∑' p : Idx, ∫ x, term p x ∂μ‖
          ≤ ∑' p : Idx, ‖∫ x, term p x ∂μ‖ := norm_tsum_le_tsum_norm h_summ_int.norm
        _ ≤ ∑' p : Idx, ‖u₁‖ * M_idx p := h_summ_int.norm.tsum_le_tsum hterm_int_le h_summ_bound
        _ = ‖u₁‖ * (B * (sunZhouF (Real.pi * δ) ^ d - 1) * C_a) := by
            rw [tsum_mul_left, hM_idx_hasSum.tsum_eq]
    have hmul : ‖u₁‖ * ‖u₁‖ ≤ ‖u₁‖ * (B * (sunZhouF (Real.pi * δ) ^ d - 1) * C_a) := by
      simpa only [sq] using hnorm_sq_le
    exact le_of_mul_le_mul_left hmul hu₁_pos
  calc ‖u‖ ≤ ‖u₀‖ + ‖u₁‖ := hu_le
    _ ≤ B * (1 - sunZhouG (Real.pi * δ) ^ d) * C_a +
          B * (sunZhouF (Real.pi * δ) ^ d - 1) * C_a := add_le_add hu₀_bound hu₁_bound
    _ = B * sunZhouD d δ * C_a := by
        rw [sunZhouD_eq_sunZhouF_sub_sunZhouG]
        ring

end KadecSunZhouExpansion

/-! ### 2. Theorem 3 and Joint Non-Vacuity Witness -/

section SunZhouTheorem

/-- Theorem 3 (`main.tex:186–193`): for `d ≥ 1` and `0 < A ≤ B`, let
`x_d = sunZhouRoot d (A / B) ∈ (0, 1 / 4]` be the unique root of `D_d(x_d) = A / B`. If
`(expSystem d (t k))_{k ∈ ℕ}` is an `(A ^ 2, B ^ 2)`-Hilbert frame of `L²([-π, π]^d, ℂ)` and
`sup_{k ∈ ℕ} ‖τ k - t k‖_∞ < x_d` (with bounded perturbations), then `(expSystem d (τ k))_{k ∈ ℕ}`
is also a Hilbert frame of `L²([-π, π]^d, ℂ)` with explicit frame bounds. -/
theorem isHilbertFrame_expSystem_of_sSup_lt_sunZhouRoot {d : ℕ} (hd : 1 ≤ d)
    {t τ : ℕ → Fin d → ℝ} {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (ht : InnerProductSpace.IsHilbertFrame ℂ (fun k : ℕ ↦ expSystem d (t k)) (A ^ 2) (B ^ 2))
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖τ k - t k‖))
    (hsup : sSup (Set.range fun k : ℕ ↦ ‖τ k - t k‖) < sunZhouRoot d (A / B)) :
    let δ := sSup (Set.range fun k : ℕ ↦ ‖τ k - t k‖)
    let μ := B * sunZhouD d δ
    InnerProductSpace.IsHilbertFrame ℂ (fun k : ℕ ↦ expSystem d (τ k))
      (A ^ 2 * (1 - μ / √(A ^ 2)) ^ 2) (B ^ 2 * (1 + μ / √(B ^ 2)) ^ 2) := by
  intro δ μ
  have hB : 0 < B := hA.trans_le hAB
  have hr₀ : 0 < A / B := div_pos hA hB
  have hr₁ : A / B ≤ 1 := (div_le_one hB).mpr hAB
  have hx_mem := sunZhouRoot_mem_Ioc hd hr₀ hr₁
  have hx_eq := sunZhouD_sunZhouRoot hd hr₀ hr₁
  have hδ0 : 0 ≤ δ := (norm_nonneg (τ 0 - t 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hδ1 : δ ≤ 1 / 4 := (hsup.trans_le hx_mem.2).le
  have hD_lt : sunZhouD d δ < A / B := by
    rw [← hx_eq]
    exact strictMonoOn_sunZhouD (by omega) ⟨hδ0, hδ1⟩ ⟨hx_mem.1.le, hx_mem.2⟩ hsup
  have hD_nn : 0 ≤ sunZhouD d δ := by
    rw [← sunZhouD_zero d]
    exact (strictMonoOn_sunZhouD (by omega)).monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hδ0, hδ1⟩ hδ0
  have hμ0 : 0 ≤ μ := mul_nonneg hB.le hD_nn
  have hμ_lt_A : μ < A := by
    have hmul := mul_lt_mul_of_pos_left hD_lt hB
    have hcancel : B * (A / B) = A := mul_div_cancel₀ A hB.ne'
    dsimp [μ]
    linarith
  have hsqrtA : √(A ^ 2) = A := Real.sqrt_sq hA.le
  have hθ : 0 + μ / √(A ^ 2) < 1 := by
    rw [zero_add, hsqrtA, div_lt_one hA]
    exact hμ_lt_A
  simpa only [zero_add, add_zero] using ht.of_perturbation_synthesis_bound le_rfl hμ0 hθ
    fun s c ↦ by
      rw [zero_mul, zero_add]
      exact norm_sum_expSystem_sub_le_sunZhouD hd hB.le hδ0 hδ1 ht.isBesselFamily s
        (fun k _ ↦ le_csSup hbdd ⟨k, rfl⟩) c

/-- Existential frame-preservation form of Theorem 3 (`main.tex:186–193`):
under `sup_{k ∈ ℕ} ‖τ k - t k‖_∞ < x_d`, there exist `0 < A' ≤ B'` such that
`(expSystem d (τ k))_{k ∈ ℕ}` is an `(A' ^ 2, B' ^ 2)`-Hilbert frame. -/
theorem exists_isHilbertFrame_expSystem_of_sSup_lt_sunZhouRoot {d : ℕ} (hd : 1 ≤ d)
    {t τ : ℕ → Fin d → ℝ} {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (ht : InnerProductSpace.IsHilbertFrame ℂ (fun k : ℕ ↦ expSystem d (t k)) (A ^ 2) (B ^ 2))
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖τ k - t k‖))
    (hsup : sSup (Set.range fun k : ℕ ↦ ‖τ k - t k‖) < sunZhouRoot d (A / B)) :
    ∃ A' B' : ℝ, 0 < A' ∧ A' ≤ B' ∧
      InnerProductSpace.IsHilbertFrame ℂ (fun k : ℕ ↦ expSystem d (τ k)) (A' ^ 2) (B' ^ 2) := by
  have hf := isHilbertFrame_expSystem_of_sSup_lt_sunZhouRoot hd hA hAB ht hbdd hsup
  obtain ⟨hlow, hlow_le, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
  set A₁ := A ^ 2 * (1 - B * sunZhouD d (sSup (Set.range fun k : ℕ ↦ ‖τ k - t k‖)) /
    √(A ^ 2)) ^ 2
  set B₁ := B ^ 2 * (1 + B * sunZhouD d (sSup (Set.range fun k : ℕ ↦ ‖τ k - t k‖)) /
    √(B ^ 2)) ^ 2
  refine ⟨√A₁, √B₁, Real.sqrt_pos.mpr hlow, Real.sqrt_le_sqrt hlow_le, ?_⟩
  rwa [Real.sq_sqrt hlow.le, Real.sq_sqrt (hlow.trans_le hlow_le).le]

/-- Joint intended-domain non-vacuity and asymptotic comparison witness:
for every dimension `d ≥ 1` and every `0 < A ≤ 1 ≤ B`, there exists a genuine `ℕ`-indexed
exponential frame `(expSystem d (t k))_{k ∈ ℕ}` on `L²([-π, π]^d, ℂ)` with bounds `(A ^ 2, B ^ 2)`
and a perturbed sequence `(τ_k)` strictly inside both `baileyRadius d A B` and
`sunZhouRoot d (A / B)` that remains a Hilbert frame of `L²([-π, π]^d, ℂ)`, while
`baileyRadius d A B < sunZhouRoot d (A / B)` holds for all sufficiently large `d` and
`sunZhouRoot d (A / B) / baileyRadius d A B → 1` as `d → ∞`. -/
theorem exists_joint_frame_perturbation_and_asymptotic_witness {A B : ℝ}
    (hA : 0 < A) (hA1 : A ≤ 1) (h1B : 1 ≤ B) :
    (∀ d : ℕ, 1 ≤ d →
      ∃ t τ : ℕ → Fin d → ℝ,
        InnerProductSpace.IsHilbertFrame ℂ (fun k : ℕ ↦ expSystem d (t k)) (A ^ 2) (B ^ 2) ∧
        BddAbove (Set.range fun k : ℕ ↦ ‖τ k - t k‖) ∧
        sSup (Set.range fun k : ℕ ↦ ‖τ k - t k‖) < baileyRadius d A B ∧
        (∃ A' B' : ℝ, 0 < A' ∧ A' ≤ B' ∧
          InnerProductSpace.IsHilbertFrame ℂ (fun k : ℕ ↦ expSystem d (τ k))
            (A' ^ 2) (B' ^ 2))) ∧
    (∀ᶠ d : ℕ in Filter.atTop, baileyRadius d A B < sunZhouRoot d (A / B)) ∧
    Filter.Tendsto (fun d : ℕ ↦ sunZhouRoot d (A / B) / baileyRadius d A B)
      Filter.atTop (nhds 1) := by
  have hAB : A ≤ B := hA1.trans h1B
  have hB : 0 < B := hA.trans_le hAB
  refine ⟨fun d hd ↦ ?_, eventually_baileyRadius_lt_sunZhouRoot hA hAB,
    tendsto_sunZhouRoot_div_baileyRadius_one hA hAB⟩
  obtain ⟨t, ht1⟩ := exists_nat_parsevalFrame_expSystem hd
  have ht : InnerProductSpace.IsHilbertFrame ℂ (fun k : ℕ ↦ expSystem d (t k)) (A ^ 2) (B ^ 2) := by
    rw [InnerProductSpace.isHilbertFrame_iff] at ht1 ⊢
    obtain ⟨_, _, hf⟩ := ht1
    refine ⟨sq_pos_of_pos hA, (sq_le_sq₀ hA.le hB.le).mpr hAB, fun f ↦ ?_⟩
    obtain ⟨hsum, hlow, hupp⟩ := hf f
    have hA_sq : A ^ 2 ≤ 1 := by nlinarith
    have hB_sq : 1 ≤ B ^ 2 := by nlinarith
    exact ⟨hsum, by nlinarith [sq_nonneg ‖f‖], by nlinarith [sq_nonneg ‖f‖]⟩
  let δ₀ := baileyRadius d A B / 2
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog_pos : 0 < Real.log (1 + A / B) := Real.log_pos (by linarith [div_pos hA hB])
  have hω_pos : 0 < baileyRadius d A B := by
    rw [baileyRadius_def]; positivity [Real.pi_pos]
  let τ : ℕ → Fin d → ℝ := fun k j ↦ t k j + δ₀
  have hdiff_norm : ∀ k : ℕ, ‖τ k - t k‖ = δ₀ := fun k ↦ by
    have heq : τ k - t k = fun _ : Fin d ↦ δ₀ := by ext j; simp [τ]
    rw [heq, norm_pi_eq_sup'_abs hd, Finset.sup'_const ⟨⟨0, hd⟩, Finset.mem_univ _⟩,
      abs_of_pos (half_pos hω_pos)]
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖τ k - t k‖) :=
    ⟨δ₀, by rintro _ ⟨k, rfl⟩; exact (hdiff_norm k).le⟩
  have hsup : sSup (Set.range fun k : ℕ ↦ ‖τ k - t k‖) < baileyRadius d A B := by
    have hsup_eq : sSup (Set.range fun k : ℕ ↦ ‖τ k - t k‖) = δ₀ := by
      have hrange : (Set.range fun k : ℕ ↦ ‖τ k - t k‖) = {δ₀} := by
        ext r; simp [hdiff_norm]
      rw [hrange, csSup_singleton]
    rw [hsup_eq]; dsimp [δ₀]; linarith
  exact ⟨t, τ, ht, hbdd, hsup, exists_isHilbertFrame_expSystem_of_sSup_lt hd hA hAB ht hbdd hsup⟩

end SunZhouTheorem

end Papers.arxiv_1009_2045
