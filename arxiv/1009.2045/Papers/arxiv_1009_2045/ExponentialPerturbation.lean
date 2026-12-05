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

public import Papers.arxiv_1009_2045.ExponentialFrames

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Multivariate Taylor Synthesis Bound and Exponential Frame Stability

This module formalizes Lemma 1, Theorem 1, and Theorem 2 of Section 1 of B. A. Bailey,
*"An asymptotic equivalence between two frame perturbation theorems"* (`arXiv:1009.2045v1`), under
standard Lean axioms, together with canonical integer-lattice and redundant exponential frame
witnesses on $L^2([-\pi, \pi]^d, \mathbb{C})$:

1. **Canonical $d$-dimensional frame witnesses**: `isHilbertFrame_expSystem_intLattice`,
   `exists_nat_parsevalFrame_expSystem`, and `exists_nat_redundantFrame_expSystem`.
2. **Multivariate Taylor synthesis perturbation bound** (Lemma 1):
   `norm_sum_expSystem_sub_le_of_isBesselFamily` and `norm_sum_Icc_expSystem_sub_le`.
3. **Exponential frame stability in $d \ge 1$ dimensions** (Theorem 2):
   `isHilbertFrame_expSystem_of_sSup_lt` and `exists_isHilbertFrame_expSystem_of_sSup_lt`.
4. **Exponential frame stability in $1$ dimension** (Theorem 1):
   `isHilbertFrame_expSystem1D_of_sSup_lt` and `exists_isHilbertFrame_expSystem1D_of_sSup_lt`.

## Main declarations

- `isHilbertFrame_expSystem_intLattice`, `exists_nat_parsevalFrame_expSystem`,
  `exists_nat_redundantFrame_expSystem`.
- `norm_sum_expSystem_sub_le_of_isBesselFamily`, `norm_sum_Icc_expSystem_sub_le`.
- `isHilbertFrame_expSystem_of_sSup_lt`, `exists_isHilbertFrame_expSystem_of_sSup_lt`.
- `isHilbertFrame_expSystem1D_of_sSup_lt`, `exists_isHilbertFrame_expSystem1D_of_sSup_lt`.

## Source correspondence

From `main.tex` (Section 1):

- Theorem 1 (`main.tex:142–148`): `isHilbertFrame_expSystem1D_of_sSup_lt`,
  `exists_isHilbertFrame_expSystem1D_of_sSup_lt`.
- Theorem 2 (`main.tex:152–158`): `isHilbertFrame_expSystem_of_sSup_lt`,
  `exists_isHilbertFrame_expSystem_of_sSup_lt`.
- Lemma 1 (`main.tex:162–168`): `norm_sum_expSystem_sub_le_of_isBesselFamily`,
  `norm_sum_Icc_expSystem_sub_le`.

## Formalization notes

In Theorem 2 (`main.tex:153`) and Lemma 1 (`main.tex:163`), the unperturbed system $h_k$ is modeled
with the imaginary unit $i$ via `expSystem` (see `Papers/arxiv_1009_2045/README.md`). Theorems 1
and 2 include an explicit `BddAbove` guard on the perturbation-norm range for `Real.sSup`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Real lp

namespace Papers.arxiv_1009_2045

/-! ### 1. Canonical $d$-Dimensional Exponential Frame Witnesses -/

section CanonicalFrameWitnesses

private lemma norm_sq_lp_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖(f : α → ℂ) x‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) f, L2.inner_def,
    ← integral_re (L2.integrable_inner f f)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (f x))

private lemma hasSum_parseval_of_tightFrame_one {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} (hf : InnerProductSpace.IsHilbertFrame ℂ v 1 1)
    (x : H) : HasSum (fun i : ι ↦ ‖⟪v i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  obtain ⟨hsum, hlow, hupp⟩ := (InnerProductSpace.isHilbertFrame_iff.mp hf).2.2 x
  have heq : (∑' i : ι, ‖⟪v i, x⟫_ℂ‖ ^ 2) = ‖x‖ ^ 2 := by linarith
  exact heq ▸ hsum.hasSum

/-- The integer-lattice normalized exponentials `(expSystem d m)_{m ∈ ℤ^d}` form a `(1, 1)`-Hilbert
frame (Parseval frame) of `L²([-π, π]^d, ℂ)`. -/
theorem isHilbertFrame_expSystem_intLattice (d : ℕ) :
    InnerProductSpace.IsHilbertFrame ℂ
      (fun m : Fin d → ℤ ↦ expSystem d (fun j ↦ (m j : ℝ))) 1 1 := by
  induction d with
  | zero =>
    refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun f ↦ ?_⟩
    let c : ℂ := (f : (Fin 0 → ℝ) → ℂ) 0
    have hf_const : ∀ x : Fin 0 → ℝ, (f : (Fin 0 → ℝ) → ℂ) x = c := fun x ↦
      congrArg (f : (Fin 0 → ℝ) → ℂ) (Subsingleton.elim x 0)
    have hnorm : ‖f‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [norm_sq_lp_eq_integral]
      have hconst : (fun x : Fin 0 → ℝ ↦ ‖(f : (Fin 0 → ℝ) → ℂ) x‖ ^ 2) = fun _ ↦ ‖c‖ ^ 2 := by
        ext x; rw [hf_const x]
      rw [hconst, setIntegral_const, Measure.real, volume_cubePi, pow_zero,
        ENNReal.toReal_ofReal zero_le_one, one_smul]
    have hinner : ∀ m : Fin 0 → ℤ,
        ⟪expSystem 0 (fun j ↦ (m j : ℝ)), f⟫_ℂ = c := fun m ↦ by
      rw [inner_expSystem_eq_integral]
      have hint : (fun x : Fin 0 → ℝ ↦
          Complex.exp (-Complex.I * ∑ j : Fin 0, (x j : ℂ) * ((m j : ℝ) : ℂ)) *
            (f : (Fin 0 → ℝ) → ℂ) x) = fun _ ↦ c := by
        ext x; simp [hf_const x]
      rw [hint, setIntegral_const, Measure.real, volume_cubePi, pow_zero,
        ENNReal.toReal_ofReal zero_le_one, one_smul]
      simp
    have htsum : (∑' m : Fin 0 → ℤ, ‖⟪expSystem 0 (fun j ↦ (m j : ℝ)), f⟫_ℂ‖ ^ 2) =
        ‖c‖ ^ 2 := by
      rw [tsum_fintype]
      have huniv : (Finset.univ : Finset (Fin 0 → ℤ)) = {0} := by
        ext m; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim m 0
      rw [huniv, Finset.sum_singleton, hinner 0]
    exact ⟨Summable.of_finite, by linarith, by linarith⟩
  | succ d ih =>
    let ν : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)
    have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
    let μd : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict (cubePi d)
    let μs : Measure (Fin (d + 1) → ℝ) :=
      (volume : Measure (Fin (d + 1) → ℝ)).restrict (cubePi (d + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have he_mp : MeasurePreserving e μs (ν.prod μd) := by
      dsimp only [μs, μd, ν]
      rw [restrict_cubePi_eq_pi (d + 1), restrict_cubePi_eq_pi d]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ν) 0
    have hsymm_mp : MeasurePreserving e.symm (ν.prod μd) μs := he_mp.symm e
    have he_symm_apply : ∀ (t : ℝ) (y : Fin d → ℝ), e.symm (t, y) = Fin.cons t y := fun t y ↦ by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hscale_factor : (((2 * Real.pi) ^ (-((d + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) =
        (((1 / √(2 * Real.pi) : ℝ) : ℂ)) * (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
      rw [rpow_neg_half_eq_inv_sqrt_pow h2pi.le (d + 1), rpow_neg_half_eq_inv_sqrt_pow h2pi.le d,
        pow_succ', Real.sqrt_mul h2pi.le, mul_inv, one_div, Complex.ofReal_mul]
    refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun f ↦ ?_⟩
    let F : ℝ × (Fin d → ℝ) → ℂ := fun p ↦ (f : (Fin (d + 1) → ℝ) → ℂ) (e.symm p)
    have hF_memLp : MemLp F 2 (ν.prod μd) := (Lp.memLp f).comp_measurePreserving hsymm_mp
    have hF_int : Integrable F (ν.prod μd) := hF_memLp.integrable one_le_two
    have hF_sq_int : Integrable (fun p ↦ ‖F p‖ ^ 2) (ν.prod μd) := hF_memLp.norm.integrable_sq
    have hF_norm_eq : ∫ p, ‖F p‖ ^ 2 ∂(ν.prod μd) = ‖f‖ ^ 2 := by
      rw [norm_sq_lp_eq_integral f]
      exact hsymm_mp.integral_comp e.symm.measurableEmbedding
        (fun x ↦ ‖(f : (Fin (d + 1) → ℝ) → ℂ) x‖ ^ 2)
    have hae_slice : ∀ᵐ t ∂ν,
        Integrable (fun y ↦ F (t, y)) μd ∧ Integrable (fun y ↦ ‖F (t, y)‖ ^ 2) μd :=
      hF_int.prod_right_ae.and hF_sq_int.prod_right_ae
    have hae_memLp : ∀ᵐ t ∂ν, MemLp (fun y ↦ F (t, y)) 2 μd := by
      filter_upwards [hae_slice] with t ⟨hint, hsq⟩
      exact (memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mpr hsq
    let hkFun : (Fin d → ℤ) → ℝ → ℂ := fun k t ↦
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ∫ y, Complex.exp (-Complex.I * ∑ j : Fin d, (y j : ℂ) * ((k j : ℝ) : ℂ)) * F (t, y) ∂μd
    have hhk_memLp : ∀ k : Fin d → ℤ, MemLp (hkFun k) 2 ν := fun k ↦ by
      let Gk : ℝ × (Fin d → ℝ) → ℂ := fun p ↦
        (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * ∑ j : Fin d, (p.2 j : ℂ) * ((k j : ℝ) : ℂ)) * F p)
      have hGk_int : Integrable Gk (ν.prod μd) := by
        refine (hF_int.norm.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))).mono' ?_ ?_
        · exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul
            hF_int.aestronglyMeasurable).const_mul _
        · refine Eventually.of_forall fun p ↦ ?_
          have hunit : ‖Complex.exp (-Complex.I * ∑ j : Fin d, (p.2 j : ℂ) * ((k j : ℝ) : ℂ))‖ =
              1 := by
            have heq : -Complex.I * ∑ j : Fin d, (p.2 j : ℂ) * ((k j : ℝ) : ℂ) =
                ((-∑ j : Fin d, p.2 j * (k j : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), hunit, one_mul]
      have hhk_eq : hkFun k = fun t ↦ ∫ y, Gk (t, y) ∂μd := by
        ext t; simp only [hkFun, Gk, integral_const_mul]
      have hhk_asm : AEStronglyMeasurable (hkFun k) ν := by
        rw [hhk_eq]; exact hGk_int.integral_prod_left.aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq_norm hhk_asm).mpr ?_
      refine hF_sq_int.integral_prod_left.mono'
        ((continuous_pow 2).comp_aestronglyMeasurable hhk_asm.norm) ?_
      filter_upwards [hae_memLp] with t ht
      let Ft : Lp ℂ 2 μd := ht.toLp (fun y ↦ F (t, y))
      have hinner_eq : hkFun k t = ⟪expSystem d (fun j ↦ (k j : ℝ)), Ft⟫_ℂ := by
        rw [inner_expSystem_eq_integral]
        dsimp only [hkFun]
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [ht.coeFn_toLp] with y hy
        rw [hy]
      have hFt_norm : ‖Ft‖ ^ 2 = ∫ y, ‖F (t, y)‖ ^ 2 ∂μd := by
        rw [norm_sq_lp_eq_integral]
        refine integral_congr_ae (μ := μd) ?_
        filter_upwards [ht.coeFn_toLp] with y hy
        rw [hy]
      rw [Real.norm_of_nonneg (sq_nonneg _), hinner_eq, ← hFt_norm]
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (expSystem d (fun j ↦ (k j : ℝ))) Ft
      rw [norm_expSystem, one_mul] at hcs
      exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
    let Hk : (Fin d → ℤ) → Lp ℂ 2 ν := fun k ↦ (hhk_memLp k).toLp (hkFun k)
    have hcoeff : ∀ (n : ℤ) (k : Fin d → ℤ),
        ⟪expSystem (d + 1) (fun j ↦ (((Fin.cons n k : Fin (d + 1) → ℤ) j : ℤ) : ℝ)), f⟫_ℂ =
          ⟪expSystem1D (n : ℝ), Hk k⟫_ℂ := fun n k ↦ by
      rw [inner_expSystem_eq_integral, inner_expSystem1D_eq_integral]
      let ψ : (Fin (d + 1) → ℝ) → ℂ := fun x ↦
        Complex.exp (-Complex.I *
          ∑ j : Fin (d + 1), (x j : ℂ) * ((((Fin.cons n k : Fin (d + 1) → ℤ) j : ℤ) : ℝ) : ℂ)) *
            (f : (Fin (d + 1) → ℝ) → ℂ) x
      have hcomp_eq : ∫ p, ψ (e.symm p) ∂(ν.prod μd) = ∫ x, ψ x ∂μs :=
        hsymm_mp.integral_comp e.symm.measurableEmbedding ψ
      let Φ : ℝ × (Fin d → ℝ) → ℂ := fun p ↦
        Complex.exp (-Complex.I * ((n : ℝ) : ℂ) * (p.1 : ℂ)) *
          (Complex.exp (-Complex.I * ∑ j : Fin d, (p.2 j : ℂ) * ((k j : ℝ) : ℂ)) * F p)
      have hΦ_eq : (fun p : ℝ × (Fin d → ℝ) ↦ ψ (e.symm p)) = Φ := by
        ext ⟨t, y⟩
        dsimp only [ψ, Φ, F]
        rw [he_symm_apply, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [← he_symm_apply, mul_add, Complex.exp_add, mul_assoc]
        congr 2; ring
      have hΦ_int : Integrable Φ (ν.prod μd) := by
        refine hF_int.norm.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
        · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
            ((Continuous.aestronglyMeasurable (by fun_prop)).mul hF_int.aestronglyMeasurable)
        · have h1 : ‖Complex.exp (-Complex.I * ((n : ℝ) : ℂ) * (p.1 : ℂ))‖ = 1 := by
            have heq : -Complex.I * ((n : ℝ) : ℂ) * (p.1 : ℂ) =
                ((-(n : ℝ) * p.1 : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq, Complex.norm_exp_ofReal_mul_I]
          have h2 : ‖Complex.exp (-Complex.I * ∑ j : Fin d, (p.2 j : ℂ) * ((k j : ℝ) : ℂ))‖ =
              1 := by
            have heq : -Complex.I * ∑ j : Fin d, (p.2 j : ℂ) * ((k j : ℝ) : ℂ) =
                ((-∑ j : Fin d, p.2 j * (k j : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq, Complex.norm_exp_ofReal_mul_I]
          simp only [Φ, norm_mul, h1, h2, one_mul, le_rfl]
      have hint_lhs : ∫ x in cubePi (d + 1),
          Complex.exp (-Complex.I *
            ∑ j : Fin (d + 1),
              (x j : ℂ) * ((((Fin.cons n k : Fin (d + 1) → ℤ) j : ℤ) : ℝ) : ℂ)) *
              (f : (Fin (d + 1) → ℝ) → ℂ) x = ∫ p, Φ p ∂(ν.prod μd) := by
        rw [← hΦ_eq, hcomp_eq]
      rw [hint_lhs, integral_prod Φ hΦ_int, hscale_factor, mul_assoc]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (μ := ν) ?_
      filter_upwards [(hhk_memLp k).coeFn_toLp] with t ht
      simp only [Φ, integral_const_mul]
      rw [ht]
      dsimp only [hkFun]
      ring
    have h1D_sum : ∀ k : Fin d → ℤ,
        HasSum (fun n : ℤ ↦ ‖⟪expSystem1D (n : ℝ), Hk k⟫_ℂ‖ ^ 2)
          (∫ t, ‖hkFun k t‖ ^ 2 ∂ν) := fun k ↦ by
      have hhs := hasSum_parseval_of_tightFrame_one isHilbertFrame_expSystem1D_int (Hk k)
      have hnorm_Hk : ‖Hk k‖ ^ 2 = ∫ t, ‖hkFun k t‖ ^ 2 ∂ν := by
        rw [norm_sq_lp_eq_integral]
        refine integral_congr_ae (μ := ν) ?_
        filter_upwards [(hhk_memLp k).coeFn_toLp] with t ht
        rw [ht]
      rwa [hnorm_Hk] at hhs
    have hk_tsum_ae : ∀ᵐ t ∂ν,
        HasSum (fun k : Fin d → ℤ ↦ ‖hkFun k t‖ ^ 2) (∫ y, ‖F (t, y)‖ ^ 2 ∂μd) := by
      filter_upwards [hae_memLp] with t ht
      let Ft : Lp ℂ 2 μd := ht.toLp (fun y ↦ F (t, y))
      have hhs := hasSum_parseval_of_tightFrame_one ih Ft
      have hterm : (fun k : Fin d → ℤ ↦ ‖⟪expSystem d (fun j ↦ (k j : ℝ)), Ft⟫_ℂ‖ ^ 2) =
          fun k : Fin d → ℤ ↦ ‖hkFun k t‖ ^ 2 := by
        ext k
        congr 2
        rw [inner_expSystem_eq_integral]
        congr 1
        refine integral_congr_ae (μ := μd) ?_
        filter_upwards [ht.coeFn_toLp] with y hy
        rw [hy]
      have hFt_norm : ‖Ft‖ ^ 2 = ∫ y, ‖F (t, y)‖ ^ 2 ∂μd := by
        rw [norm_sq_lp_eq_integral]
        refine integral_congr_ae (μ := μd) ?_
        filter_upwards [ht.coeFn_toLp] with y hy
        rw [hy]
      rwa [hterm, hFt_norm] at hhs
    have hk_int_sum : HasSum (fun k : Fin d → ℤ ↦ ∫ t, ‖hkFun k t‖ ^ 2 ∂ν) (‖f‖ ^ 2) := by
      have h_lint : (∑' k : Fin d → ℤ, ∫⁻ t, ENNReal.ofReal (‖hkFun k t‖ ^ 2) ∂ν) =
          ∫⁻ t, ENNReal.ofReal (∫ y, ‖F (t, y)‖ ^ 2 ∂μd) ∂ν := by
        have h_lint_tsum :
            (∫⁻ t, ∑' k : Fin d → ℤ, ENNReal.ofReal (‖hkFun k t‖ ^ 2) ∂ν) =
              ∑' k : Fin d → ℤ, ∫⁻ t, ENNReal.ofReal (‖hkFun k t‖ ^ 2) ∂ν :=
          lintegral_tsum fun k ↦
            ((hhk_memLp k).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
        rw [← h_lint_tsum]
        refine lintegral_congr_ae ?_
        filter_upwards [hk_tsum_ae] with t ht
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) ht.summable, ht.tsum_eq]
      have h_rhs_fin : (∫⁻ t, ENNReal.ofReal (∫ y, ‖F (t, y)‖ ^ 2 ∂μd) ∂ν) ≠ ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hF_sq_int.integral_prod_left
          (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_ne_top
      have h_summable : Summable (fun k : Fin d → ℤ ↦ ∫ t, ‖hkFun k t‖ ^ 2 ∂ν) := by
        have h_nn : ∀ k : Fin d → ℤ, 0 ≤ ∫ t, ‖hkFun k t‖ ^ 2 ∂ν :=
          fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        have h_eq_lint : ∀ k : Fin d → ℤ,
            ENNReal.ofReal (∫ t, ‖hkFun k t‖ ^ 2 ∂ν) =
              ∫⁻ t, ENNReal.ofReal (‖hkFun k t‖ ^ 2) ∂ν := fun k ↦
          ofReal_integral_eq_lintegral_ofReal (hhk_memLp k).norm.integrable_sq
            (Eventually.of_forall fun _ ↦ sq_nonneg _)
        refine summable_of_sum_le h_nn
          (c := (∫⁻ t, ENNReal.ofReal (∫ y, ‖F (t, y)‖ ^ 2 ∂μd) ∂ν).toReal) fun s ↦ ?_
        rw [← ENNReal.ofReal_le_iff_le_toReal h_rhs_fin,
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦ h_nn k]
        simp_rw [h_eq_lint]
        rw [← h_lint]
        exact sum_le_tsum s
      have h_tsum_eq : (∑' k : Fin d → ℤ, ∫ t, ‖hkFun k t‖ ^ 2 ∂ν) = ‖f‖ ^ 2 := by
        have h_nn : ∀ k : Fin d → ℤ, 0 ≤ ∫ t, ‖hkFun k t‖ ^ 2 ∂ν :=
          fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        have h1 : ENNReal.ofReal (∑' k : Fin d → ℤ, ∫ t, ‖hkFun k t‖ ^ 2 ∂ν) =
            ENNReal.ofReal (‖f‖ ^ 2) := by
          rw [ENNReal.ofReal_tsum_of_nonneg h_nn h_summable]
          simp_rw [ofReal_integral_eq_lintegral_ofReal (hhk_memLp _).norm.integrable_sq
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          rw [h_lint, ← ofReal_integral_eq_lintegral_ofReal hF_sq_int.integral_prod_left
            (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _),
            ← integral_prod _ hF_sq_int, hF_norm_eq]
        exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg h_nn) (sq_nonneg ‖f‖)).mp h1
      exact h_tsum_eq ▸ h_summable.hasSum
    let σ : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun m ↦ (m 0, Fin.tail m)
        left_inv := fun ⟨n, k⟩ ↦ by simp
        right_inv := fun m ↦ Fin.cons_self_tail m }
    have hprod_hs : HasSum
        (fun p : ℤ × (Fin d → ℤ) ↦
          ‖⟪expSystem (d + 1) (fun j ↦ ((σ p j : ℤ) : ℝ)), f⟫_ℂ‖ ^ 2)
        (‖f‖ ^ 2) := by
      let F_q : (Fin d → ℤ) × ℤ → ℝ := fun q ↦
        ‖⟪expSystem (d + 1) (fun j ↦ ((σ q.swap j : ℤ) : ℝ)), f⟫_ℂ‖ ^ 2
      have hrow : ∀ k : Fin d → ℤ,
          HasSum (fun n : ℤ ↦ F_q (k, n)) (∫ t, ‖hkFun k t‖ ^ 2 ∂ν) := fun k ↦ by
        have heq : (fun n : ℤ ↦ F_q (k, n)) =
            fun n : ℤ ↦ ‖⟪expSystem1D (n : ℝ), Hk k⟫_ℂ‖ ^ 2 := funext fun n ↦ by
          dsimp only [F_q, σ]
          simp only [Prod.swap_prod_mk, Equiv.coe_fn_mk]
          rw [hcoeff]
        exact heq ▸ h1D_sum k
      have hiter_summ : Summable F_q := by
        refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := ‖f‖ ^ 2) fun S ↦ ?_
        have hsub : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd := fun q hq ↦
          Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
        calc ∑ q ∈ S, F_q q
            ≤ ∑ q ∈ S.image Prod.fst ×ˢ S.image Prod.snd, F_q q :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
          _ = ∑ k ∈ S.image Prod.fst, ∑ n ∈ S.image Prod.snd, F_q (k, n) :=
              Finset.sum_product _ _ _
          _ ≤ ∑ k ∈ S.image Prod.fst, ∫ t, ‖hkFun k t‖ ^ 2 ∂ν :=
              Finset.sum_le_sum fun k _ ↦
                ((hrow k).summable.sum_le_tsum (S.image Prod.snd)
                  fun _ _ ↦ sq_nonneg _).trans_eq (hrow k).tsum_eq
          _ ≤ ‖f‖ ^ 2 :=
              (hk_int_sum.summable.sum_le_tsum (S.image Prod.fst)
                fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _).trans_eq hk_int_sum.tsum_eq
      have hiter : HasSum F_q (‖f‖ ^ 2) := by
        have htsum_eq : (∑' q, F_q q) = ‖f‖ ^ 2 := by
          rw [hiter_summ.tsum_prod]
          simp_rw [fun k ↦ (hrow k).tsum_eq]
          exact hk_int_sum.tsum_eq
        exact htsum_eq ▸ hiter_summ.hasSum
      exact (Equiv.prodComm (Fin d → ℤ) ℤ).hasSum_iff.mp hiter
    have hfinal := (σ.hasSum_iff (f := fun m : Fin (d + 1) → ℤ ↦
      ‖⟪expSystem (d + 1) (fun j ↦ (m j : ℝ)), f⟫_ℂ‖ ^ 2)).mp hprod_hs
    exact ⟨hfinal.summable, by linarith [hfinal.tsum_eq], by linarith [hfinal.tsum_eq]⟩

/-- For every `d ≥ 1`, there exists a `ℕ`-indexed sequence `t : ℕ → Fin d → ℝ` generating a
`(1, 1)`-Hilbert frame (Parseval frame) of `L²([-π, π]^d, ℂ)`. -/
theorem exists_nat_parsevalFrame_expSystem {d : ℕ} (hd : 1 ≤ d) :
    ∃ t : ℕ → Fin d → ℝ,
      InnerProductSpace.IsHilbertFrame ℂ (fun k : ℕ ↦ expSystem d (t k)) 1 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Infinite (Fin d → ℤ) := Infinite.of_surjective (fun m : Fin d → ℤ ↦ m ⟨0, hd⟩) fun z ↦
    ⟨fun _ ↦ z, rfl⟩
  obtain ⟨σ⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Fin d → ℤ)
  refine ⟨fun k j ↦ (σ k j : ℝ), ?_⟩
  exact (InnerProductSpace.isHilbertFrame_comp_equiv_iff
    (v := fun m : Fin d → ℤ ↦ expSystem d (fun j ↦ (m j : ℝ))) σ).mpr
    (isHilbertFrame_expSystem_intLattice d)

/-- For every `d ≥ 1`, there exists a `ℕ`-indexed sequence `t : ℕ → Fin d → ℝ` generating a
redundant `(1 ^ 2, (√2) ^ 2)`-Hilbert frame of `L²([-π, π]^d, ℂ)`. -/
theorem exists_nat_redundantFrame_expSystem {d : ℕ} (hd : 1 ≤ d) :
    ∃ t : ℕ → Fin d → ℝ,
      InnerProductSpace.IsHilbertFrame ℂ (fun k : ℕ ↦ expSystem d (t k))
        (1 ^ 2) ((√2) ^ 2) := by
  obtain ⟨t₀, ht₀⟩ := exists_nat_parsevalFrame_expSystem hd
  let t : ℕ → Fin d → ℝ := fun k ↦ Nat.casesOn k 0 t₀
  refine ⟨t, InnerProductSpace.isHilbertFrame_iff.mpr ⟨by norm_num, ?_, fun f ↦ ?_⟩⟩
  · rw [one_pow, Real.sq_sqrt (by positivity)]; norm_num
  · obtain ⟨hsum₀, hlow₀, hupp₀⟩ := (InnerProductSpace.isHilbertFrame_iff.mp ht₀).2.2 f
    let g : ℕ → ℝ := fun k ↦ ‖⟪expSystem d (t k), f⟫_ℂ‖ ^ 2
    have hg_succ : (fun k : ℕ ↦ g (k + 1)) = fun k : ℕ ↦ ‖⟪expSystem d (t₀ k), f⟫_ℂ‖ ^ 2 := rfl
    have hg_sum : Summable g := (summable_nat_add_iff 1).mp (hg_succ ▸ hsum₀)
    have htsum_split : (∑' k : ℕ, g k) = g 0 + ∑' k : ℕ, g (k + 1) :=
      hg_sum.tsum_eq_zero_add
    have hg0_le : g 0 ≤ ‖f‖ ^ 2 := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ) (expSystem d 0) f
      rw [norm_expSystem, one_mul] at hcs
      exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
    have hg0_nn : 0 ≤ g 0 := sq_nonneg _
    rw [hg_succ] at htsum_split
    refine ⟨hg_sum, ?_, ?_⟩
    · rw [one_pow, htsum_split]; linarith
    · rw [Real.sq_sqrt (by positivity), htsum_split]; linarith

end CanonicalFrameWitnesses

/-! ### 2. Multivariate Taylor Synthesis Perturbation Bound (Lemma 1) -/

section TaylorSynthesisBound

private lemma one_sub_exp_I_sum_eq_tsum {d : ℕ} (x δv : Fin d → ℝ) :
    (1 : ℂ) - Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (δv j : ℂ)) =
      ∑' m : ℕ,
        -((Complex.I * ∑ j : Fin d, (x j : ℂ) * (δv j : ℂ)) ^ (m + 1) /
          ((Nat.factorial (m + 1) : ℝ) : ℂ)) := by
  let z : ℂ := Complex.I * ∑ j : Fin d, (x j : ℂ) * (δv j : ℂ)
  have hsplit :
      HasSum (fun m : ℕ ↦ z ^ (m + 1) / (Nat.factorial (m + 1) : ℂ)) (Complex.exp z - 1) := by
    rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ z ^ n / (Nat.factorial n : ℂ)) 1,
      Complex.exp_eq_exp_ℂ]
    simpa [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero] using
      (NormedSpace.expSeries_div_hasSum_exp z :
        HasSum (fun n : ℕ ↦ z ^ n / (Nat.factorial n : ℂ)) (NormedSpace.exp z))
  have hneg := hsplit.neg
  have heq : (fun m : ℕ ↦ -(z ^ (m + 1) / (Nat.factorial (m + 1) : ℂ))) =
      fun m : ℕ ↦
        -((Complex.I * ∑ j : Fin d, (x j : ℂ) * (δv j : ℂ)) ^ (m + 1) /
          ((Nat.factorial (m + 1) : ℝ) : ℂ)) := by
    ext m; rfl
  rw [heq] at hneg
  simpa [sub_eq_add_neg, add_comm] using hneg.tsum_eq.symm

private lemma norm_I_sum_mul_le {d : ℕ} {x δv : Fin d → ℝ} (hx : x ∈ cubePi d)
    {δ : ℝ} (hδ : ‖δv‖ ≤ δ) :
    ‖Complex.I * ∑ j : Fin d, (x j : ℂ) * (δv j : ℂ)‖ ≤ Real.pi * (d : ℝ) * δ := by
  have hδ_nn : 0 ≤ δ := (norm_nonneg δv).trans hδ
  rw [norm_mul, Complex.norm_I, one_mul]
  calc ‖∑ j : Fin d, (x j : ℂ) * (δv j : ℂ)‖
      ≤ ∑ j : Fin d, ‖(x j : ℂ) * (δv j : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin d, Real.pi * δ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul (abs_le.mpr (mem_cubePi.mp hx j))
          ((abs_apply_le_norm δv j).trans hδ) (abs_nonneg _) Real.pi_pos.le
    _ = Real.pi * (d : ℝ) * δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma hasSum_pow_div_factorial_succ (y : ℝ) :
    HasSum (fun m : ℕ ↦ y ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) (Real.exp y - 1) := by
  have h1 : HasSum (fun n : ℕ ↦ y ^ n / (Nat.factorial n : ℝ)) (Real.exp y) := by
    simpa only [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp y :
        HasSum (fun n : ℕ ↦ y ^ n / (Nat.factorial n : ℝ)) (NormedSpace.exp y))
  rw [hasSum_nat_add_iff (f := fun n : ℕ ↦ y ^ n / (Nat.factorial n : ℝ)) 1]
  simpa [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero] using h1

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma pow_sum_mul_eq_sum_pi {d n : ℕ} (x δv : Fin d → ℝ) :
    (∑ j : Fin d, (x j : ℂ) * (δv j : ℂ)) ^ n =
      ∑ α : Fin n → Fin d,
        (∏ l : Fin n, (x (α l) : ℂ)) * (∏ l : Fin n, (δv (α l) : ℂ)) := by
  have hprod : (∑ j : Fin d, (x j : ℂ) * (δv j : ℂ)) ^ n =
      ∏ _ : Fin n, ∑ j : Fin d, (x j : ℂ) * (δv j : ℂ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.prod_mul_distrib]

private lemma taylor_term_integral_norm_le {d : ℕ} {t τ : ℕ → Fin d → ℝ} {B δ : ℝ}
    (hB : 0 ≤ B) (hδ0 : 0 ≤ δ)
    (ht : InnerProductSpace.IsBesselFamily ℂ (fun k : ℕ ↦ expSystem d (t k)) (B ^ 2))
    (s : Finset ℕ) (hτ : ∀ k ∈ s, ‖τ k - t k‖ ≤ δ) (a : ℕ → ℂ)
    (u : Lp ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict (cubePi d))) (m : ℕ) :
    ‖∫ x,
        starRingEnd ℂ ((u : (Fin d → ℝ) → ℂ) x) *
          ∑ k ∈ s, a k *
            ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
            (-((Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) ^ (m + 1) /
              ((Nat.factorial (m + 1) : ℝ) : ℂ)))
      ∂((volume : Measure (Fin d → ℝ)).restrict (cubePi d))‖ ≤
      ‖u‖ * (B * ((Real.pi * (d : ℝ) * δ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
        √(∑ k ∈ s, ‖a k‖ ^ 2)) := by
  let μ := (volume : Measure (Fin d → ℝ)).restrict (cubePi d)
  let C_a : ℝ := √(∑ k ∈ s, ‖a k‖ ^ 2)
  let n := m + 1
  let φ : (Fin n → Fin d) → (Fin d → ℝ) → ℂ := fun α x ↦
    ∏ l : Fin n, (x (α l) : ℂ)
  have hφ_cont : ∀ α : Fin n → Fin d, Continuous (φ α) := fun α ↦ by
    dsimp [φ]; fun_prop
  have hφ_le : ∀ (α : Fin n → Fin d), ∀ x ∈ cubePi d, ‖φ α x‖ ≤ Real.pi ^ n := fun α x hx ↦ by
    dsimp [φ]
    rw [norm_prod]
    calc ∏ l : Fin n, ‖(x (α l) : ℂ)‖
        ≤ ∏ _ : Fin n, Real.pi := by
          refine finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _)
            fun l _ ↦ ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact abs_le.mpr (mem_cubePi.mp hx (α l))
      _ = Real.pi ^ n := by simp
  let v_α : (Fin n → Fin d) → Lp ℂ 2 μ := fun α ↦
    ∑ k ∈ s, (a k * ∏ l : Fin n, ((τ k - t k) (α l) : ℂ)) • expSystem d (t k)
  have hdecomp :
      (∫ x,
          starRingEnd ℂ ((u : (Fin d → ℝ) → ℂ) x) *
            ∑ k ∈ s, a k *
              ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
              (-((Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) ^ n /
                ((Nat.factorial n : ℝ) : ℂ))) ∂μ) =
      -(Complex.I ^ n / ((Nat.factorial n : ℝ) : ℂ)) *
        ∑ α : Fin n → Fin d,
          ⟪u, mulBoundedCubePi (φ α) (Real.pi ^ n) (hφ_cont α) (pow_nonneg Real.pi_pos.le n)
            (hφ_le α) (v_α α)⟫_ℂ := by
    have hae_term :
        (fun x ↦ starRingEnd ℂ ((u : (Fin d → ℝ) → ℂ) x) *
          ∑ k ∈ s, a k *
            ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
            (-((Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) ^ n /
              ((Nat.factorial n : ℝ) : ℂ)))) =ᵐ[μ] fun x ↦
        -(Complex.I ^ n / ((Nat.factorial n : ℝ) : ℂ)) *
          ∑ α : Fin n → Fin d,
            starRingEnd ℂ ((u : (Fin d → ℝ) → ℂ) x) *
              ((mulBoundedCubePi (φ α) (Real.pi ^ n) (hφ_cont α) (pow_nonneg Real.pi_pos.le n)
                (hφ_le α) (v_α α) : Lp ℂ 2 μ) : (Fin d → ℝ) → ℂ) x := by
      have hv_ae : ∀ α : Fin n → Fin d,
          ((v_α α : Lp ℂ 2 μ) : (Fin d → ℝ) → ℂ) =ᵐ[μ] fun x ↦
            ∑ k ∈ s, (a k * ∏ l : Fin n, ((τ k - t k) (α l) : ℂ)) *
              ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) := by
        intro α
        filter_upwards [coeFn_finset_sum_cubePi s
            (fun k ↦ (a k * ∏ l : Fin n, ((τ k - t k) (α l) : ℂ)) • expSystem d (t k)),
          (eventually_all_finset s).mpr fun k _ ↦
            Lp.coeFn_smul (a k * ∏ l : Fin n, ((τ k - t k) (α l) : ℂ)) (expSystem d (t k)),
          (eventually_all_finset s).mpr fun k _ ↦ coeFn_expSystem d (t k)] with x h1 h2 h3
        rw [h1]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [h2 k hk, Pi.smul_apply, smul_eq_mul, h3 k hk]
      filter_upwards [eventually_all.mpr fun α ↦
          coeFn_mulBoundedCubePi (φ α) (Real.pi ^ n) (hφ_cont α) (pow_nonneg Real.pi_pos.le n)
            (hφ_le α) (v_α α),
        eventually_all.mpr fun α ↦ hv_ae α] with x hmul hv
      have h_inner_x :
          (∑ α : Fin n → Fin d,
            starRingEnd ℂ ((u : (Fin d → ℝ) → ℂ) x) *
              ((mulBoundedCubePi (φ α) (Real.pi ^ n) (hφ_cont α) (pow_nonneg Real.pi_pos.le n)
                (hφ_le α) (v_α α) : Lp ℂ 2 μ) : (Fin d → ℝ) → ℂ) x) =
          starRingEnd ℂ ((u : (Fin d → ℝ) → ℂ) x) *
            ∑ k ∈ s, a k *
              ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
              (∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) ^ n := by
        simp_rw [hmul, hv, pow_sum_mul_eq_sum_pi x (τ _ - t _), Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        dsimp [φ]
        ring
      rw [h_inner_x]
      have h_term_factor :
          (∑ k ∈ s, a k *
            ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
            (-((Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) ^ n /
              ((Nat.factorial n : ℝ) : ℂ)))) =
          -(Complex.I ^ n / ((Nat.factorial n : ℝ) : ℂ)) *
            ∑ k ∈ s, a k *
              ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
              (∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow]; ring
      rw [h_term_factor]
      ring
    rw [integral_congr_ae hae_term, integral_const_mul]
    congr 1
    let g_α : (Fin n → Fin d) → (Fin d → ℝ) → ℂ := fun α x ↦
      starRingEnd ℂ ((u : (Fin d → ℝ) → ℂ) x) *
        ((mulBoundedCubePi (φ α) (Real.pi ^ n) (hφ_cont α) (pow_nonneg Real.pi_pos.le n)
          (hφ_le α) (v_α α) : Lp ℂ 2 μ) : (Fin d → ℝ) → ℂ) x
    have hint_α : ∀ α : Fin n → Fin d, Integrable (g_α α) μ := fun α ↦ by
      have h0 := L2.integrable_inner (𝕜 := ℂ) u
        (mulBoundedCubePi (φ α) (Real.pi ^ n) (hφ_cont α)
          (pow_nonneg Real.pi_pos.le n) (hφ_le α) (v_α α))
      refine h0.congr (Eventually.of_forall fun x ↦ ?_)
      simp only [g_α, RCLike.inner_apply]
      exact mul_comm _ _
    have hfin_int : ∀ S : Finset (Fin n → Fin d),
        Integrable (fun x ↦ ∑ α ∈ S, g_α α x) μ ∧
          (∫ x, ∑ α ∈ S, g_α α x ∂μ) = ∑ α ∈ S, ∫ x, g_α α x ∂μ := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert α S hα ih =>
        have hadd_fn : (fun x ↦ ∑ β ∈ insert α S, g_α β x) =
            fun x ↦ g_α α x + ∑ β ∈ S, g_α β x := by
          ext x; exact Finset.sum_insert hα
        rw [hadd_fn]
        refine ⟨(hint_α α).add ih.1, ?_⟩
        rw [integral_add (hint_α α) ih.1, ih.2, Finset.sum_insert hα]
    rw [(hfin_int Finset.univ).2]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    simp only [g_α, RCLike.inner_apply]
    exact mul_comm _ _
  rw [hdecomp, norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_I, one_pow,
    Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hα_bound : ∀ α : Fin n → Fin d,
      ‖⟪u, mulBoundedCubePi (φ α) (Real.pi ^ n) (hφ_cont α) (pow_nonneg Real.pi_pos.le n)
        (hφ_le α) (v_α α)⟫_ℂ‖ ≤ ‖u‖ * (Real.pi ^ n * (B * (δ ^ n * C_a))) := by
    intro α
    have hcs := norm_inner_le_norm (𝕜 := ℂ) u
      (mulBoundedCubePi (φ α) (Real.pi ^ n) (hφ_cont α) (pow_nonneg Real.pi_pos.le n)
        (hφ_le α) (v_α α))
    have hmul_b := norm_mulBoundedCubePi_le (φ α) (Real.pi ^ n) (hφ_cont α)
      (pow_nonneg Real.pi_pos.le n) (hφ_le α) (v_α α)
    have hv_b : ‖v_α α‖ ≤ B * (δ ^ n * C_a) := by
      have hsyn := finset_synthesis_bound_of_isBesselFamily hB ht s
        (fun k ↦ a k * ∏ l : Fin n, ((τ k - t k) (α l) : ℂ))
      have hsq_le : ∑ k ∈ s, ‖a k * ∏ l : Fin n, ((τ k - t k) (α l) : ℂ)‖ ^ 2 ≤
          (δ ^ n * C_a) ^ 2 := by
        have hcoeff_le : ∀ k ∈ s,
            ‖a k * ∏ l : Fin n, ((τ k - t k) (α l) : ℂ)‖ ^ 2 ≤ δ ^ (2 * n) * ‖a k‖ ^ 2 := by
          intro k hk
          rw [norm_mul, norm_prod, mul_pow]
          have hprod_le : ∏ l : Fin n, ‖((τ k - t k) (α l) : ℂ)‖ ≤ δ ^ n := by
            calc ∏ l : Fin n, ‖((τ k - t k) (α l) : ℂ)‖
                ≤ ∏ _ : Fin n, δ := by
                  refine finset_prod_le_prod_of_nonneg Finset.univ (fun _ _ ↦ norm_nonneg _)
                    fun l _ ↦ ?_
                  rw [Complex.norm_real, Real.norm_eq_abs]
                  exact (abs_apply_le_norm (τ k - t k) (α l)).trans (hτ k hk)
              _ = δ ^ n := by simp
          calc ‖a k‖ ^ 2 * (∏ l : Fin n, ‖((τ k - t k) (α l) : ℂ)‖) ^ 2
              ≤ ‖a k‖ ^ 2 * (δ ^ n) ^ 2 :=
                mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hprod_le 2)
                  (sq_nonneg _)
            _ = δ ^ (2 * n) * ‖a k‖ ^ 2 := by rw [← pow_mul, mul_comm 2 n]; ring
        calc ∑ k ∈ s, ‖a k * ∏ l : Fin n, ((τ k - t k) (α l) : ℂ)‖ ^ 2
            ≤ ∑ k ∈ s, δ ^ (2 * n) * ‖a k‖ ^ 2 := Finset.sum_le_sum hcoeff_le
          _ = δ ^ (2 * n) * ∑ k ∈ s, ‖a k‖ ^ 2 := by rw [← Finset.mul_sum]
          _ = (δ ^ n * C_a) ^ 2 := by
              dsimp [C_a]
              rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← pow_mul,
                mul_comm 2 n]
      calc ‖v_α α‖ ≤ B * √(∑ k ∈ s, ‖a k * ∏ l : Fin n, ((τ k - t k) (α l) : ℂ)‖ ^ 2) := hsyn
        _ ≤ B * √((δ ^ n * C_a) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_le) hB
        _ = B * (δ ^ n * C_a) := by
            rw [Real.sqrt_sq (mul_nonneg (pow_nonneg hδ0 n) (Real.sqrt_nonneg _))]
    calc ‖⟪u, mulBoundedCubePi (φ α) (Real.pi ^ n) (hφ_cont α) (pow_nonneg Real.pi_pos.le n)
            (hφ_le α) (v_α α)⟫_ℂ‖
        ≤ ‖u‖ * ‖mulBoundedCubePi (φ α) (Real.pi ^ n) (hφ_cont α) (pow_nonneg Real.pi_pos.le n)
            (hφ_le α) (v_α α)‖ := hcs
      _ ≤ ‖u‖ * (Real.pi ^ n * ‖v_α α‖) := mul_le_mul_of_nonneg_left hmul_b (norm_nonneg u)
      _ ≤ ‖u‖ * (Real.pi ^ n * (B * (δ ^ n * C_a))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hv_b (pow_nonneg Real.pi_pos.le n)) (norm_nonneg u)
  have hsum_α :
      ‖∑ α : Fin n → Fin d,
        ⟪u, mulBoundedCubePi (φ α) (Real.pi ^ n) (hφ_cont α) (pow_nonneg Real.pi_pos.le n)
          (hφ_le α) (v_α α)⟫_ℂ‖ ≤
      (d : ℝ) ^ n * (‖u‖ * (Real.pi ^ n * (B * (δ ^ n * C_a)))) := by
    calc ‖∑ α : Fin n → Fin d, _‖
        ≤ ∑ α : Fin n → Fin d, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n → Fin d, ‖u‖ * (Real.pi ^ n * (B * (δ ^ n * C_a))) :=
          Finset.sum_le_sum fun α _ ↦ hα_bound α
      _ = (d : ℝ) ^ n * (‖u‖ * (Real.pi ^ n * (B * (δ ^ n * C_a)))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow]
  calc 1 / (Nat.factorial n : ℝ) * ‖∑ α : Fin n → Fin d, _‖
      ≤ 1 / (Nat.factorial n : ℝ) *
          ((d : ℝ) ^ n * (‖u‖ * (Real.pi ^ n * (B * (δ ^ n * C_a))))) :=
        mul_le_mul_of_nonneg_left hsum_α (by positivity)
    _ = ‖u‖ * (B * ((Real.pi * (d : ℝ) * δ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
          √(∑ k ∈ s, ‖a k‖ ^ 2)) := by
        dsimp [C_a, n]
        rw [mul_pow, mul_pow]
        ring

/-- Multivariate Taylor synthesis perturbation bound for `B ^ 2`-Bessel exponential families on
`[-π, π]^d` (`0 ≤ B`): for any finite index set `s : Finset ℕ` and uniform `ℓ^∞` perturbation
bound `‖τ k - t k‖ ≤ δ` (`k ∈ s`),
`‖∑ k ∈ s, a k • (expSystem d (t k) - expSystem d (τ k))‖ ≤`
`B * (exp(π d δ) - 1) * √(∑ k ∈ s, ‖a k‖²)`. -/
theorem norm_sum_expSystem_sub_le_of_isBesselFamily {d : ℕ} {t τ : ℕ → Fin d → ℝ} {B δ : ℝ}
    (hB : 0 ≤ B) (hδ0 : 0 ≤ δ)
    (ht : InnerProductSpace.IsBesselFamily ℂ (fun k : ℕ ↦ expSystem d (t k)) (B ^ 2))
    (s : Finset ℕ) (hτ : ∀ k ∈ s, ‖τ k - t k‖ ≤ δ) (a : ℕ → ℂ) :
    ‖∑ k ∈ s, a k • (expSystem d (t k) - expSystem d (τ k))‖ ≤
      B * (Real.exp (Real.pi * (d : ℝ) * δ) - 1) * √(∑ k ∈ s, ‖a k‖ ^ 2) := by
  let μ := (volume : Measure (Fin d → ℝ)).restrict (cubePi d)
  set u : Lp ℂ 2 μ := ∑ k ∈ s, a k • (expSystem d (t k) - expSystem d (τ k))
  by_cases hu : ‖u‖ = 0
  · rw [hu]
    have hexp : 0 ≤ Real.exp (Real.pi * (d : ℝ) * δ) - 1 := by
      linarith [Real.one_le_exp (show 0 ≤ Real.pi * (d : ℝ) * δ by positivity [Real.pi_pos])]
    positivity
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
  let C_a : ℝ := √(∑ k ∈ s, ‖a k‖ ^ 2)
  let M_m : ℕ → ℝ := fun m ↦
    B * ((Real.pi * (d : ℝ) * δ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) * C_a
  have hM_hasSum : HasSum M_m (B * (Real.exp (Real.pi * (d : ℝ) * δ) - 1) * C_a) := by
    have h1 := ((hasSum_pow_div_factorial_succ (Real.pi * (d : ℝ) * δ)).mul_left B).mul_right C_a
    simpa only [M_m] using h1
  let term : ℕ → (Fin d → ℝ) → ℂ := fun m x ↦
    starRingEnd ℂ ((u : (Fin d → ℝ) → ℂ) x) *
      ∑ k ∈ s, a k *
        ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
        (-((Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) ^ (m + 1) /
          ((Nat.factorial (m + 1) : ℝ) : ℂ)))
  have hterm_meas : ∀ m : ℕ, AEStronglyMeasurable (term m) μ := fun m ↦
    (Lp.aestronglyMeasurable u).star.mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hterm_bound : ∀ m : ℕ, ∀ᵐ x ∂μ,
      ‖term m x‖ ≤
        ‖(u : (Fin d → ℝ) → ℂ) x‖ *
          ((∑ k ∈ s, ‖a k‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
            ((Real.pi * (d : ℝ) * δ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) := by
    intro m
    filter_upwards [ae_restrict_mem (measurableSet_cubePi d)] with x hx
    dsimp only [term]
    rw [norm_mul, RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖∑ k ∈ s, a k *
            ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
            (-((Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) ^ (m + 1) /
              ((Nat.factorial (m + 1) : ℝ) : ℂ)))‖
        ≤ ∑ k ∈ s, ‖a k *
            ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
            (-((Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) ^ (m + 1) /
              ((Nat.factorial (m + 1) : ℝ) : ℂ)))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ s, ‖a k‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
            ((Real.pi * (d : ℝ) * δ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hunit : ‖Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))‖ = 1 := by
            have heq : Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ) =
                ((∑ j : Fin d, x j * t k j : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [heq, Complex.norm_exp_ofReal_mul_I]
          have hpow_le :
              ‖-((Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) ^ (m + 1) /
                ((Nat.factorial (m + 1) : ℝ) : ℂ))‖ ≤
                (Real.pi * (d : ℝ) * δ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
            rw [norm_neg, norm_div, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (Nat.cast_nonneg _)]
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (norm_I_sum_mul_le hx (hτ k hk)) _)
              (Nat.cast_nonneg _)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity), hunit, mul_one]
          exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (∑ k ∈ s, ‖a k‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2)) *
            ((Real.pi * (d : ℝ) * δ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) := by
          rw [← Finset.sum_mul]
  let K_s : ℝ := ∑ k ∈ s, ‖a k‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hu_norm_int : Integrable (fun x : Fin d → ℝ ↦ ‖(u : (Fin d → ℝ) → ℂ) x‖) μ :=
    (Lp.memLp u).norm.integrable one_le_two
  have hterm_int : ∀ m : ℕ, Integrable (term m) μ := fun m ↦
    (hu_norm_int.const_mul
      (K_s * ((Real.pi * (d : ℝ) * δ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)))).mono'
      (hterm_meas m) (by
        filter_upwards [hterm_bound m] with x hx
        calc ‖term m x‖ ≤ ‖(u : (Fin d → ℝ) → ℂ) x‖ * _ := hx
          _ = K_s * ((Real.pi * (d : ℝ) * δ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) *
                ‖(u : (Fin d → ℝ) → ℂ) x‖ := by ring)
  have hdom_summable : Summable (fun m : ℕ ↦ ∫ x, ‖term m x‖ ∂μ) := by
    have hdom_eq : Summable (fun m : ℕ ↦
        (∫ x, ‖(u : (Fin d → ℝ) → ℂ) x‖ ∂μ) * K_s *
          ((Real.pi * (d : ℝ) * δ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))) :=
      ((hasSum_pow_div_factorial_succ (Real.pi * (d : ℝ) * δ)).summable.mul_left
        ((∫ x, ‖(u : (Fin d → ℝ) → ℂ) x‖ ∂μ) * K_s))
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ ?_) hdom_eq
    have hle := integral_mono_ae (hterm_int m).norm
      (hu_norm_int.mul_const
        (K_s * ((Real.pi * (d : ℝ) * δ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ))))
      (hterm_bound m)
    rw [integral_mul_const] at hle
    exact hle.trans_eq (by ring)
  have hae_u : (fun x : Fin d → ℝ ↦ starRingEnd ℂ ((u : (Fin d → ℝ) → ℂ) x) *
      (u : (Fin d → ℝ) → ℂ) x) =ᵐ[μ] fun x ↦ ∑' m : ℕ, term m x := by
    have hsum_ae := coeFn_finset_sum_cubePi s
      (fun k ↦ a k • (expSystem d (t k) - expSystem d (τ k)))
    have hdiff_ae : ∀ k ∈ s,
        ((a k • (expSystem d (t k) - expSystem d (τ k)) : Lp ℂ 2 μ) : (Fin d → ℝ) → ℂ) =ᵐ[μ]
          fun x ↦ a k *
            ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
            ((1 : ℂ) - Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ))) := by
      intro k _
      filter_upwards [Lp.coeFn_smul (a k) (expSystem d (t k) - expSystem d (τ k)),
        Lp.coeFn_sub (expSystem d (t k)) (expSystem d (τ k)),
        coeFn_expSystem d (t k), coeFn_expSystem d (τ k)] with x hsm hsub ht_x hτ_x
      rw [hsm, Pi.smul_apply, smul_eq_mul, hsub, Pi.sub_apply, ht_x, hτ_x]
      have hexp_split : Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (τ k j : ℂ)) =
          Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ)) *
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [Pi.sub_apply, Complex.ofReal_sub, ← mul_add]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hexp_split]
      ring
    have hfin_ae : ∀ᵐ x ∂μ, ∀ k ∈ s,
        ((a k • (expSystem d (t k) - expSystem d (τ k)) : Lp ℂ 2 μ) : (Fin d → ℝ) → ℂ) x =
          a k *
            ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
            ((1 : ℂ) - Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ))) :=
      (eventually_all_finset s).mpr hdiff_ae
    filter_upwards [hsum_ae, hfin_ae] with x hx hfin
    change starRingEnd ℂ ((u : (Fin d → ℝ) → ℂ) x) *
        ((∑ k ∈ s, a k • (expSystem d (t k) - expSystem d (τ k)) : Lp ℂ 2 μ) :
          (Fin d → ℝ) → ℂ) x = ∑' m : ℕ, term m x
    rw [hx]
    have hinner_sum : (∑ k ∈ s,
          ((a k • (expSystem d (t k) - expSystem d (τ k)) : Lp ℂ 2 μ) : (Fin d → ℝ) → ℂ) x) =
        ∑' m : ℕ, ∑ k ∈ s, a k *
          ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
          (-((Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) ^ (m + 1) /
            ((Nat.factorial (m + 1) : ℝ) : ℂ))) := by
      have hterm_k : ∀ k ∈ s,
          ((a k • (expSystem d (t k) - expSystem d (τ k)) : Lp ℂ 2 μ) : (Fin d → ℝ) → ℂ) x =
            ∑' m : ℕ, a k *
              ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
              (-((Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) ^ (m + 1) /
                ((Nat.factorial (m + 1) : ℝ) : ℂ))) := by
        intro k hk
        rw [hfin k hk, one_sub_exp_I_sum_eq_tsum x (τ k - t k), ← tsum_mul_left]
      have hsumm_k : ∀ k ∈ s, Summable (fun m : ℕ ↦
          a k *
            ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))) *
            (-((Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)) ^ (m + 1) /
              ((Nat.factorial (m + 1) : ℝ) : ℂ)))) := by
        intro k _
        let r_k := ‖Complex.I * ∑ j : Fin d, (x j : ℂ) * ((τ k - t k) j : ℂ)‖
        refine Summable.of_norm_bounded
          (((hasSum_pow_div_factorial_succ r_k).summable).mul_left
            (‖a k‖ * (2 * Real.pi) ^ (-(d : ℝ) / 2))) fun m ↦ ?_
        have hunit : ‖Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ))‖ = 1 := by
          have heq : Complex.I * ∑ j : Fin d, (x j : ℂ) * (t k j : ℂ) =
              ((∑ j : Fin d, x j * t k j : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          hunit, mul_one, norm_neg, norm_div, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (Nat.cast_nonneg _)]
      rw [Finset.sum_congr rfl hterm_k, Summable.tsum_finsetSum hsumm_k]
    conv_lhs =>
      rhs
      rw [hinner_sum]
    rw [← tsum_mul_left]
    simp only [term, u, hx]
  have hterm_int_le : ∀ m : ℕ, ‖∫ x, term m x ∂μ‖ ≤ ‖u‖ * M_m m := fun m ↦
    taylor_term_integral_norm_le hB hδ0 ht s hτ a u m
  have hnorm_sq_le : ‖u‖ ^ 2 ≤ ‖u‖ * (B * (Real.exp (Real.pi * (d : ℝ) * δ) - 1) * C_a) := by
    have h_inner_eq : ((‖u‖ : ℂ) ^ 2) = ∑' m : ℕ, ∫ x, term m x ∂μ := by
      have hint_real :
          ((∫ a, starRingEnd ℂ ((u : (Fin d → ℝ) → ℂ) a) *
              (u : (Fin d → ℝ) → ℂ) a ∂μ).re : ℂ) =
            ∫ a, starRingEnd ℂ ((u : (Fin d → ℝ) → ℂ) a) * (u : (Fin d → ℝ) → ℂ) a ∂μ := by
        refine Complex.conj_eq_iff_re.mp ?_
        rw [← integral_conj]
        refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
        simp only [map_mul, starRingEnd_self_apply]
        exact mul_comm _ _
      rw [← Complex.ofReal_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ) u, L2.inner_def]
      simp only [RCLike.inner_apply, RCLike.re_to_complex]
      have hcomm :
          (∫ a, (u : (Fin d → ℝ) → ℂ) a * starRingEnd ℂ ((u : (Fin d → ℝ) → ℂ) a) ∂μ) =
            ∫ a, starRingEnd ℂ ((u : (Fin d → ℝ) → ℂ) a) * (u : (Fin d → ℝ) → ℂ) a ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun a ↦ mul_comm _ _)
      rw [hcomm, hint_real, integral_congr_ae hae_u]
      have h_lint_ne_top : (∑' m : ℕ, ∫⁻ a, ‖term m a‖ₑ ∂μ) ≠ ⊤ := by
        have heq : (fun m : ℕ ↦ ∫⁻ a, ‖term m a‖ₑ ∂μ) =
            fun m : ℕ ↦ ENNReal.ofReal (∫ x, ‖term m x‖ ∂μ) := funext fun m ↦ by
          simp_rw [← ofReal_norm]
          exact (ofReal_integral_eq_lintegral_ofReal (hterm_int m).norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
        rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          hdom_summable]
        exact ENNReal.ofReal_ne_top
      exact integral_tsum hterm_meas h_lint_ne_top
    have h_summ_int : Summable (fun m : ℕ ↦ ∫ x, term m x ∂μ) :=
      Summable.of_norm_bounded hdom_summable fun m ↦ norm_integral_le_integral_norm _
    have h_summ_bound : Summable (fun m : ℕ ↦ ‖u‖ * M_m m) :=
      hM_hasSum.summable.mul_left ‖u‖
    have h_norm_sq_real : ‖u‖ ^ 2 = ‖(∑' m : ℕ, ∫ x, term m x ∂μ : ℂ)‖ := by
      rw [← h_inner_eq, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u)]
    rw [h_norm_sq_real]
    calc ‖∑' m : ℕ, ∫ x, term m x ∂μ‖
        ≤ ∑' m : ℕ, ‖∫ x, term m x ∂μ‖ := norm_tsum_le_tsum_norm h_summ_int.norm
      _ ≤ ∑' m : ℕ, ‖u‖ * M_m m := h_summ_int.norm.tsum_le_tsum hterm_int_le h_summ_bound
      _ = ‖u‖ * (B * (Real.exp (Real.pi * (d : ℝ) * δ) - 1) * C_a) := by
          rw [tsum_mul_left, hM_hasSum.tsum_eq]
  have hmul : ‖u‖ * ‖u‖ ≤ ‖u‖ * (B * (Real.exp (Real.pi * (d : ℝ) * δ) - 1) * C_a) := by
    simpa only [sq] using hnorm_sq_le
  exact le_of_mul_le_mul_left hmul hu_pos

/-- Lemma 1 (`main.tex:162–168`): if `(expSystem d (t k))_{k ∈ ℕ}`
satisfies the finite Bessel synthesis bound with constant `B ≥ 0`, then for all `1 ≤ r ≤ s` and
any sequence `(a_k)_{k ∈ ℕ} ⊂ ℂ`,
`‖∑ k ∈ Icc r s, a k • (expSystem d (t k) - expSystem d (τ k))‖ ≤`
`B * (exp(π d sup_{r ≤ k ≤ s} ‖τ k - t k‖) - 1) * (∑ k ∈ Icc r s, |a k|^2)^(1/2)`. -/
theorem norm_sum_Icc_expSystem_sub_le {d : ℕ} {t τ : ℕ → Fin d → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (ht : ∀ (n : ℕ) (a : ℕ → ℂ),
      ‖∑ k ∈ Finset.Icc 1 n, a k • expSystem d (t k)‖ ≤
        B * √(∑ k ∈ Finset.Icc 1 n, ‖a k‖ ^ 2))
    {r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (a : ℕ → ℂ) :
    ‖∑ k ∈ Finset.Icc r s, a k • (expSystem d (t k) - expSystem d (τ k))‖ ≤
      B *
        (Real.exp
            (Real.pi * (d : ℝ) * sSup ((fun k : ℕ ↦ ‖τ k - t k‖) '' Set.Icc r s)) -
          1) *
        √(∑ k ∈ Finset.Icc r s, ‖a k‖ ^ 2) := by
  have hbessel_shift :
      InnerProductSpace.IsBesselFamily ℂ (fun k : ℕ ↦ expSystem d (t (k + 1))) (B ^ 2) := by
    refine InnerProductSpace.isBesselFamily_of_finset_synthesis_bound fun S c ↦ ?_
    let S₁ : Finset ℕ := S.image (· + 1)
    let N : ℕ := S₁.sup id + 1
    let c' : ℕ → ℂ := fun m ↦ if m ∈ S₁ then c (m - 1) else 0
    have hsub : S₁ ⊆ Finset.Icc 1 N := fun m hm ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
      simp only [Finset.mem_Icc, N]
      exact ⟨by omega, (Finset.le_sup (f := id) hm).trans (Nat.le_succ _)⟩
    have hsum1 : ∑ k ∈ S, c k • expSystem d (t (k + 1)) =
        ∑ m ∈ Finset.Icc 1 N, c' m • expSystem d (t m) := by
      rw [← Finset.sum_subset hsub (fun m _ hm ↦ by simp [c', hm]), Finset.sum_image (by
        intro a _ b _ hab; dsimp only at hab; omega)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hmem : k + 1 ∈ S₁ := Finset.mem_image_of_mem _ hk
      simp [c', hmem]
    have hsum2 : ∑ m ∈ Finset.Icc 1 N, ‖c' m‖ ^ 2 = ∑ k ∈ S, ‖c k‖ ^ 2 := by
      rw [← Finset.sum_subset hsub (fun m _ hm ↦ by simp [c', hm]), Finset.sum_image (by
        intro a _ b _ hab; dsimp only at hab; omega)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hmem : k + 1 ∈ S₁ := Finset.mem_image_of_mem _ hk
      simp [c', hmem]
    rw [hsum1, ← hsum2]
    exact ht N c'
  let δ := sSup ((fun k : ℕ ↦ ‖τ k - t k‖) '' Set.Icc r s)
  have hbdd : BddAbove ((fun k : ℕ ↦ ‖τ k - t k‖) '' Set.Icc r s) := by
    have hfin : (Finset.Icc r s : Set ℕ) = Set.Icc r s := Finset.coe_Icc r s
    rw [← hfin]
    exact (Finset.bddAbove ((Finset.Icc r s).image fun k ↦ ‖τ k - t k‖)).mono (by simp)
  have hδ0 : 0 ≤ δ :=
    (norm_nonneg (τ r - t r)).trans (le_csSup hbdd ⟨r, ⟨le_rfl, hrs⟩, rfl⟩)
  let S₀ : Finset ℕ := Finset.Icc (r - 1) (s - 1)
  have hbij : Finset.Icc r s = S₀.image (· + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, S₀]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
    rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    exact ⟨by omega, by omega⟩
  rw [hbij, Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega),
    Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
  refine norm_sum_expSystem_sub_le_of_isBesselFamily hB hδ0 hbessel_shift S₀
    (fun j hj ↦ ?_) (fun j ↦ a (j + 1))
  simp only [Finset.mem_Icc, S₀] at hj
  exact le_csSup hbdd ⟨j + 1, ⟨by omega, by omega⟩, rfl⟩

end TaylorSynthesisBound

/-! ### 3. Exponential Frame Stability in $d \ge 1$ and $1$ Dimensions (Theorems 2 and 1) -/

section FrameStability

/-- Theorem 2 (`main.tex:152–158`): for `d ≥ 1` and `0 < A ≤ B`, if
`(expSystem d (t k))_{k ∈ ℕ}` is an `(A ^ 2, B ^ 2)`-Hilbert frame of `L²([-π, π]^d, ℂ)` and
`sup_{k ∈ ℕ} ‖τ k - t k‖_∞ < (1 / (π d)) ln(1 + A / B)` (with bounded perturbations), then
`(expSystem d (τ k))_{k ∈ ℕ}` is also a Hilbert frame of `L²([-π, π]^d, ℂ)` with explicit bounds. -/
theorem isHilbertFrame_expSystem_of_sSup_lt {d : ℕ} (hd : 1 ≤ d) {t τ : ℕ → Fin d → ℝ}
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (ht : InnerProductSpace.IsHilbertFrame ℂ (fun k : ℕ ↦ expSystem d (t k)) (A ^ 2) (B ^ 2))
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖τ k - t k‖))
    (hsup : sSup (Set.range fun k : ℕ ↦ ‖τ k - t k‖) <
      (1 / (Real.pi * (d : ℝ))) * Real.log (1 + A / B)) :
    let δ := sSup (Set.range fun k : ℕ ↦ ‖τ k - t k‖)
    let μ := B * (Real.exp (Real.pi * (d : ℝ) * δ) - 1)
    InnerProductSpace.IsHilbertFrame ℂ (fun k : ℕ ↦ expSystem d (τ k))
      (A ^ 2 * (1 - μ / √(A ^ 2)) ^ 2) (B ^ 2 * (1 + μ / √(B ^ 2)) ^ 2) := by
  intro δ μ
  have hB : 0 < B := hA.trans_le hAB
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpid_pos : 0 < Real.pi * (d : ℝ) := mul_pos Real.pi_pos hd_pos
  have hδ0 : 0 ≤ δ :=
    (norm_nonneg (τ 0 - t 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hpid_lt : Real.pi * (d : ℝ) * δ < Real.log (1 + A / B) := by
    have hmul := mul_lt_mul_of_pos_left hsup hpid_pos
    have hcancel : Real.pi * (d : ℝ) * ((1 / (Real.pi * (d : ℝ))) * Real.log (1 + A / B)) =
        Real.log (1 + A / B) := by
      field_simp [hpid_pos.ne']
    linarith
  have hexp_lt : Real.exp (Real.pi * (d : ℝ) * δ) < 1 + A / B := by
    calc Real.exp (Real.pi * (d : ℝ) * δ) < Real.exp (Real.log (1 + A / B)) :=
          Real.exp_lt_exp.mpr hpid_lt
      _ = 1 + A / B := Real.exp_log (by positivity)
  have hexp_ge : 1 ≤ Real.exp (Real.pi * (d : ℝ) * δ) :=
    Real.one_le_exp (mul_nonneg hpid_pos.le hδ0)
  have hμ0 : 0 ≤ μ := mul_nonneg hB.le (by linarith)
  have hμ_lt_A : μ < A := by
    have hsub : Real.exp (Real.pi * (d : ℝ) * δ) - 1 < A / B := by linarith
    have hmul := mul_lt_mul_of_pos_left hsub hB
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
      exact norm_sum_expSystem_sub_le_of_isBesselFamily hB.le hδ0 ht.isBesselFamily s
        (fun k _ ↦ le_csSup hbdd ⟨k, rfl⟩) c

/-- Existential frame-preservation form of Theorem 2 (`main.tex:152–158`): under the hypotheses
of `isHilbertFrame_expSystem_of_sSup_lt`, there exist `0 < A' ≤ B'` such that
`(expSystem d (τ k))_{k ∈ ℕ}` is an `(A' ^ 2, B' ^ 2)`-Hilbert frame. -/
theorem exists_isHilbertFrame_expSystem_of_sSup_lt {d : ℕ} (hd : 1 ≤ d) {t τ : ℕ → Fin d → ℝ}
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B)
    (ht : InnerProductSpace.IsHilbertFrame ℂ (fun k : ℕ ↦ expSystem d (t k)) (A ^ 2) (B ^ 2))
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ ‖τ k - t k‖))
    (hsup : sSup (Set.range fun k : ℕ ↦ ‖τ k - t k‖) <
      (1 / (Real.pi * (d : ℝ))) * Real.log (1 + A / B)) :
    ∃ A' B' : ℝ, 0 < A' ∧ A' ≤ B' ∧
      InnerProductSpace.IsHilbertFrame ℂ (fun k : ℕ ↦ expSystem d (τ k)) (A' ^ 2) (B' ^ 2) := by
  have hf := isHilbertFrame_expSystem_of_sSup_lt hd hA hAB ht hbdd hsup
  obtain ⟨hlow, hlow_le, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
  set A₁ := A ^ 2 * (1 - B * (Real.exp (Real.pi * (d : ℝ) *
    sSup (Set.range fun k : ℕ ↦ ‖τ k - t k‖)) - 1) / √(A ^ 2)) ^ 2
  set B₁ := B ^ 2 * (1 + B * (Real.exp (Real.pi * (d : ℝ) *
    sSup (Set.range fun k : ℕ ↦ ‖τ k - t k‖)) - 1) / √(B ^ 2)) ^ 2
  refine ⟨√A₁, √B₁, Real.sqrt_pos.mpr hlow, Real.sqrt_le_sqrt hlow_le, ?_⟩
  rwa [Real.sq_sqrt hlow.le, Real.sq_sqrt (hlow.trans_le hlow_le).le]

private lemma one_sub_cos_add_sin_le_exp_sub_one {u : ℝ} (hu0 : 0 ≤ u) (huπ : u ≤ Real.pi) :
    1 - Real.cos u + Real.sin u ≤ Real.exp u - 1 := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp t + Real.cos t - Real.sin t - 2
  let ψ : ℝ → ℝ := fun t ↦ Real.exp t - Real.sin t - Real.cos t
  have hψ_nonneg : ∀ t ∈ Set.Icc 0 Real.pi, 0 ≤ ψ t := by
    intro t ht
    have hψ_mono : MonotoneOn ψ (Set.Icc 0 Real.pi) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) (by dsimp [ψ]; fun_prop)
      · intro s _; dsimp [ψ]; fun_prop
      · intro s hs
        rw [interior_Icc] at hs
        have hd : HasDerivAt ψ (Real.exp s - Real.cos s + Real.sin s) s := by
          convert ((Real.hasDerivAt_exp s).sub (Real.hasDerivAt_sin s)).sub
            (Real.hasDerivAt_cos s) using 1
          ring
        rw [hd.deriv]
        have hexp1 : 1 ≤ Real.exp s := Real.one_le_exp hs.1.le
        have hcos1 : Real.cos s ≤ 1 := Real.cos_le_one s
        have hsin0 : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le hs.2.le
        linarith
    have h0 : ψ 0 ≤ ψ t := hψ_mono ⟨le_rfl, Real.pi_pos.le⟩ ht ht.1
    dsimp [ψ] at h0
    simp only [Real.exp_zero, Real.sin_zero, Real.cos_zero] at h0
    linarith
  have hφ_mono : MonotoneOn φ (Set.Icc 0 Real.pi) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) (by dsimp [φ]; fun_prop)
    · intro s _; dsimp [φ]; fun_prop
    · intro s hs
      rw [interior_Icc] at hs
      have hd : HasDerivAt φ (ψ s) s := by
        convert (((Real.hasDerivAt_exp s).add (Real.hasDerivAt_cos s)).sub
          (Real.hasDerivAt_sin s)).sub (hasDerivAt_const s (2 : ℝ)) using 1
        dsimp [ψ]; ring
      rw [hd.deriv]
      exact hψ_nonneg s (Ioo_subset_Icc_self hs)
  have h0 : φ 0 ≤ φ u := hφ_mono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0, huπ⟩ hu0
  dsimp [φ] at h0
  simp only [Real.exp_zero, Real.cos_zero, Real.sin_zero] at h0
  linarith

private lemma isHilbertFrame_expSystem1D_iff_expIccPiLp {t : ℤ → ℝ} {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) :
    InnerProductSpace.IsHilbertFrame ℂ (fun n : ℤ ↦ expSystem1D (t n)) (A ^ 2) (B ^ 2) ↔
      InnerProductSpace.IsHilbertFrame ℂ (fun n : ℤ ↦ Fourier.expIccPiLp (t n))
        (2 * Real.pi * A ^ 2) (2 * Real.pi * B ^ 2) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hB : 0 < B := hA.trans_le hAB
  rw [InnerProductSpace.isHilbertFrame_iff, InnerProductSpace.isHilbertFrame_iff]
  have hterm : ∀ f : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)),
      (fun n : ℤ ↦ ‖⟪expSystem1D (t n), f⟫_ℂ‖ ^ 2) =
        fun n : ℤ ↦ (2 * Real.pi)⁻¹ * ‖⟪Fourier.expIccPiLp (t n), f⟫_ℂ‖ ^ 2 := by
    intro f; ext n
    have hnorm_c : ‖(((1 / √(2 * Real.pi) : ℝ) : ℂ))‖ = 1 / √(2 * Real.pi) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [expSystem1D_def, inner_smul_left, norm_mul, RCLike.norm_conj, hnorm_c, mul_pow, div_pow,
      one_pow, Real.sq_sqrt h2pi.le, one_div]
  refine ⟨fun ⟨_, _, hf⟩ ↦
      ⟨by positivity, by nlinarith [(sq_le_sq₀ hA.le hB.le).mpr hAB], fun f ↦ ?_⟩,
    fun ⟨_, _, hf⟩ ↦ ⟨sq_pos_of_pos hA, (sq_le_sq₀ hA.le hB.le).mpr hAB, fun f ↦ ?_⟩⟩
  · obtain ⟨hsum, hlow, hupp⟩ := hf f
    rw [hterm f] at hsum hlow hupp
    have hsum' : Summable (fun n : ℤ ↦ ‖⟪Fourier.expIccPiLp (t n), f⟫_ℂ‖ ^ 2) := by
      simpa [mul_assoc, h2pi.ne'] using hsum.mul_left (2 * Real.pi)
    rw [tsum_mul_left] at hlow hupp
    refine ⟨hsum', ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left hlow h2pi.le
      have hcancel : 2 * Real.pi * ((2 * Real.pi)⁻¹ *
          ∑' n : ℤ, ‖⟪Fourier.expIccPiLp (t n), f⟫_ℂ‖ ^ 2) =
          ∑' n : ℤ, ‖⟪Fourier.expIccPiLp (t n), f⟫_ℂ‖ ^ 2 := by field_simp [h2pi.ne']
      linarith
    · have := mul_le_mul_of_nonneg_left hupp h2pi.le
      have hcancel : 2 * Real.pi * ((2 * Real.pi)⁻¹ *
          ∑' n : ℤ, ‖⟪Fourier.expIccPiLp (t n), f⟫_ℂ‖ ^ 2) =
          ∑' n : ℤ, ‖⟪Fourier.expIccPiLp (t n), f⟫_ℂ‖ ^ 2 := by field_simp [h2pi.ne']
      linarith
  · obtain ⟨hsum, hlow, hupp⟩ := hf f
    rw [hterm f]
    refine ⟨hsum.mul_left _, ?_, ?_⟩
    · rw [tsum_mul_left]
      have := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr h2pi.le)
      have hcancel : (2 * Real.pi)⁻¹ * (2 * Real.pi * A ^ 2 * ‖f‖ ^ 2) = A ^ 2 * ‖f‖ ^ 2 := by
        field_simp [h2pi.ne']
      linarith
    · rw [tsum_mul_left]
      have := mul_le_mul_of_nonneg_left hupp (inv_nonneg.mpr h2pi.le)
      have hcancel : (2 * Real.pi)⁻¹ * (2 * Real.pi * B ^ 2 * ‖f‖ ^ 2) = B ^ 2 * ‖f‖ ^ 2 := by
        field_simp [h2pi.ne']
      linarith

/-- Theorem 1 (`main.tex:142–148`): for `0 < A ≤ B`, if
`(expSystem1D (t n))_{n ∈ ℤ}` is an `(A ^ 2, B ^ 2)`-Hilbert frame of `L²([-π, π], ℂ)` and
`sup_{n ∈ ℤ} |τ n - t n| < (1 / π) ln(1 + A / B)` (with bounded perturbations), then
`(expSystem1D (τ n))_{n ∈ ℤ}` is also a Hilbert frame of `L²([-π, π], ℂ)`. -/
theorem isHilbertFrame_expSystem1D_of_sSup_lt {t τ : ℤ → ℝ} {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B)
    (ht : InnerProductSpace.IsHilbertFrame ℂ (fun n : ℤ ↦ expSystem1D (t n)) (A ^ 2) (B ^ 2))
    (hbdd : BddAbove (Set.range fun n : ℤ ↦ |τ n - t n|))
    (hsup : sSup (Set.range fun n : ℤ ↦ |τ n - t n|) <
      (1 / Real.pi) * Real.log (1 + A / B)) :
    ∃ A' B' : ℝ, 0 < A' ∧ A' ≤ B' ∧
      InnerProductSpace.IsHilbertFrame ℂ (fun n : ℤ ↦ expSystem1D (τ n)) (A' ^ 2) (B' ^ 2) := by
  have hB : 0 < B := hA.trans_le hAB
  have h2pi : 0 < 2 * Real.pi := by positivity
  let δ := sSup (Set.range fun n : ℤ ↦ |τ n - t n|)
  have hδ0 : 0 ≤ δ := (abs_nonneg (τ 0 - t 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hlog_le : Real.log (1 + A / B) ≤ 3 / 4 := by
    have hle2 : 1 + A / B ≤ 2 := by linarith [(div_le_one hB).mpr hAB]
    have hexp_gt2 : (2 : ℝ) ≤ Real.exp (3 / 4) := by
      have h1 : (1 + 1 / 8 : ℝ) ≤ Real.exp (1 / 8) := by
        linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
      have hpow : (1 + 1 / 8 : ℝ) ^ 6 ≤ Real.exp (3 / 4) := by
        calc (1 + 1 / 8 : ℝ) ^ 6 ≤ (Real.exp (1 / 8)) ^ 6 :=
              pow_le_pow_left₀ (by norm_num) h1 6
          _ = Real.exp (6 * (1 / 8 : ℝ)) := (Real.exp_nat_mul (1 / 8) 6).symm
          _ = Real.exp (3 / 4) := by norm_num
      linarith [show (2 : ℝ) ≤ (1 + 1 / 8 : ℝ) ^ 6 by norm_num]
    calc Real.log (1 + A / B) ≤ Real.log 2 := Real.log_le_log (by positivity) hle2
      _ ≤ 3 / 4 := (Real.log_le_iff_le_exp (by norm_num)).mpr hexp_gt2
  have hδ_lt_quarter : δ < 1 / 4 := by
    have h1 : δ < 1 / Real.pi * (3 / 4) := by
      have : (1 / Real.pi) * Real.log (1 + A / B) ≤ (1 / Real.pi) * (3 / 4) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      linarith
    have h2 : 1 / Real.pi * (3 / 4) < 1 / 4 := by
      have hinv : 1 / Real.pi < 1 / 3 := by
        rw [one_div_lt_one_div Real.pi_pos (by norm_num)]
        linarith [Real.pi_gt_three]
      linarith
    exact h1.trans h2
  have hpiδ_lt : δ * Real.pi < Real.log (1 + A / B) := by
    have := mul_lt_mul_of_pos_left hsup Real.pi_pos
    have hcancel : Real.pi * ((1 / Real.pi) * Real.log (1 + A / B)) = Real.log (1 + A / B) := by
      field_simp [Real.pi_ne_zero]
    linarith
  have hpiδ_le_pi : δ * Real.pi ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hkad_lt : 1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi) <
      √((2 * Real.pi * A ^ 2) / (2 * Real.pi * B ^ 2)) := by
    have hdiv_eq : (2 * Real.pi * A ^ 2) / (2 * Real.pi * B ^ 2) = (A / B) ^ 2 := by
      field_simp [h2pi.ne', hB.ne']
    rw [hdiv_eq, Real.sqrt_sq (div_nonneg hA.le hB.le)]
    calc 1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi)
        ≤ Real.exp (δ * Real.pi) - 1 :=
          one_sub_cos_add_sin_le_exp_sub_one (mul_nonneg hδ0 Real.pi_pos.le) hpiδ_le_pi
      _ < Real.exp (Real.log (1 + A / B)) - 1 := by linarith [Real.exp_lt_exp.mpr hpiδ_lt]
      _ = A / B := by rw [Real.exp_log (by positivity)]; ring
  have ht_unnorm := (isHilbertFrame_expSystem1D_iff_expIccPiLp hA hAB).mp ht
  have hτ_unnorm := Fourier.isHilbertFrame_kadec_generalized ht_unnorm hδ0 hδ_lt_quarter hkad_lt
    (fun n ↦ le_csSup hbdd ⟨n, rfl⟩)
  obtain ⟨hlow, hlow_le, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hτ_unnorm
  let A' := √(2 * Real.pi * A ^ 2 *
    (1 - √((2 * Real.pi * B ^ 2) / (2 * Real.pi * A ^ 2)) *
      (1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi))) ^ 2) / √(2 * Real.pi)
  let B' := √(2 * Real.pi * B ^ 2 *
    (2 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi)) ^ 2) / √(2 * Real.pi)
  have hA' : 0 < A' := div_pos (Real.sqrt_pos.mpr hlow) (Real.sqrt_pos.mpr h2pi)
  have hA'B' : A' ≤ B' := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hlow_le)
    (Real.sqrt_nonneg _)
  refine ⟨A', B', hA', hA'B', (isHilbertFrame_expSystem1D_iff_expIccPiLp hA' hA'B').mpr ?_⟩
  have hsqA : 2 * Real.pi * A' ^ 2 =
      2 * Real.pi * A ^ 2 *
        (1 - √((2 * Real.pi * B ^ 2) / (2 * Real.pi * A ^ 2)) *
          (1 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi))) ^ 2 := by
    dsimp [A']
    rw [div_pow, Real.sq_sqrt hlow.le, Real.sq_sqrt h2pi.le]
    field_simp [h2pi.ne']
  have hsqB : 2 * Real.pi * B' ^ 2 =
      2 * Real.pi * B ^ 2 *
        (2 - Real.cos (δ * Real.pi) + Real.sin (δ * Real.pi)) ^ 2 := by
    dsimp [B']
    rw [div_pow, Real.sq_sqrt (hlow.trans_le hlow_le).le, Real.sq_sqrt h2pi.le]
    field_simp [h2pi.ne']
  rwa [hsqA, hsqB]

/-- Existential frame-preservation alias for Theorem 1 (`main.tex:142–148`):
under `sup_{n ∈ ℤ} |τ n - t n| < (1 / π) ln(1 + A / B)`, `(expSystem1D (τ n))_{n ∈ ℤ}` is a
Hilbert frame of `L²([-π, π], ℂ)`. -/
theorem exists_isHilbertFrame_expSystem1D_of_sSup_lt {t τ : ℤ → ℝ} {A B : ℝ}
    (hA : 0 < A) (hAB : A ≤ B)
    (ht : InnerProductSpace.IsHilbertFrame ℂ (fun n : ℤ ↦ expSystem1D (t n)) (A ^ 2) (B ^ 2))
    (hbdd : BddAbove (Set.range fun n : ℤ ↦ |τ n - t n|))
    (hsup : sSup (Set.range fun n : ℤ ↦ |τ n - t n|) <
      (1 / Real.pi) * Real.log (1 + A / B)) :
    ∃ A' B' : ℝ, 0 < A' ∧ A' ≤ B' ∧
      InnerProductSpace.IsHilbertFrame ℂ (fun n : ℤ ↦ expSystem1D (τ n)) (A' ^ 2) (B' ^ 2) :=
  isHilbertFrame_expSystem1D_of_sSup_lt hA hAB ht hbdd hsup

end FrameStability

end Papers.arxiv_1009_2045
