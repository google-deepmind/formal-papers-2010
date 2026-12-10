module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir V. Kisil, "Covariant Transform", arXiv:1011.3947v2, https://arxiv.org/abs/1011.3947v2
(published in J. Phys.: Conf. Ser. 284 (2011), 012038, DOI: 10.1088/1742-6596/284/1/012038).
Original paper copyright (c) 2010 Vladimir V. Kisil, licensed under CC BY 3.0
(https://creativecommons.org/licenses/by/3.0/), provided without warranties
(see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_1011_3947.Core
public import Papers.arxiv_1011_3947.SL2PrincipalSeries

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod

/-!
# `SL(2, ℝ)` Complementary Series (`0 < s < 1`) and Riesz Invariant Inner Product

This module formalizes the complementary-series representations of `SL(2, ℝ)` (`0 < s < 1`)
from Example 8 (Eq. (8), `covariant-transfrom.tex:291-326`) of Vladimir V. Kisil's paper
*"Covariant Transform"* (`arXiv:1011.3947v2`), acting on the weighted subspace of `L¹(ℝ)`
dominated by `(1 + x^2)^{-(1 + s) / 2}` and equipped with the `SL(2, ℝ)`-invariant Riesz kernel
sesquilinear pairing `⟪f₁, f₂⟫_s = ∫ x, ∫ y, |x - y|^{s - 1} f₁(x) \overline{f₂(y)} dy dx`.

## Main declarations

* `sl2ComplementaryFactor`, `sl2ComplementaryAction`, `sl2ComplementaryWeight`:
  complementary-series cocycle `|c x + d|^{-(1 + s)}` and canonical weight
  `(1 + x^2)^{-(1 + s) / 2}`.
* `sl2ComplementarySubmodule`, `sl2ComplementaryLinearMap`, `sl2ComplementaryRep`:
  `SL(2, ℝ)`-invariant weighted subspace of `L¹(ℝ)` and group representation.
* `sl2ComplementaryInner`, `sl2ComplementaryInner_invariant`, `sl2ComplementaryTestVec`,
  `sl2ComplementaryInner_testVec_re_pos`: invariant Riesz sesquilinear form and strict
  positivity on the canonical test vector for `0 < s < 1`.
* `sl2ComplementaryFiducial`, `covariantTransformRep_sl2Complementary`,
  `covariantTransformRep_sl2Complementary_intertwines`, `sl2ComplementaryCovariantIntertwining`,
  `covariantTransformRep_sl2Complementary_testVec_one_ne_zero`: complementary-series linear
  pairing fiducial, matrix-coefficient covariant transform formula, left-regular intertwining,
  and non-triviality.
* `sl2ComplementaryRep_so2Mat_testVec`, `lintegral_sl2Complementary_iwasawa_sq_eq_top`,
  `lintegral_sl2ComplementaryInner_iwasawa_sq_eq_top`: `SO(2)`-invariance of the canonical test
  vector and divergence of the `SL(2, ℝ)` Iwasawa Haar `L²` matrix-coefficient integral for all
  `0 < s < 1`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Complex Topology
open scoped MatrixGroups ENNReal

namespace Papers.arxiv_1011_3947

/-- Pointwise complementary-series cocycle factor `|c x + d|^{-(1 + s)}` on `ℝ`. -/
def sl2ComplementaryFactor (s : ℝ) (g : SL(2, ℝ)) (x : ℝ) : ℂ :=
  ((|sl2RealDenom g x| ^ (-(1 + s)) : ℝ) : ℂ)

theorem sl2ComplementaryFactor_def (s : ℝ) (g : SL(2, ℝ)) (x : ℝ) :
    sl2ComplementaryFactor s g x = ((|sl2RealDenom g x| ^ (-(1 + s)) : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem sl2ComplementaryFactor_one (s x : ℝ) : sl2ComplementaryFactor s 1 x = 1 := by
  simp [sl2ComplementaryFactor_def]

/-- Pointwise Möbius complementary-series action of `SL(2, ℝ)` on functions `ℝ → ℂ`. -/
def sl2ComplementaryAction (s : ℝ) (g : SL(2, ℝ)) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  sl2ComplementaryFactor s g⁻¹ x * f (sl2RealMoebius g⁻¹ x)

theorem sl2ComplementaryAction_def (s : ℝ) (g : SL(2, ℝ)) (f : ℝ → ℂ) (x : ℝ) :
    sl2ComplementaryAction s g f x =
      sl2ComplementaryFactor s g⁻¹ x * f (sl2RealMoebius g⁻¹ x) := by rfl

@[simp, grind =]
theorem sl2ComplementaryAction_apply (s : ℝ) (g : SL(2, ℝ)) (f : ℝ → ℂ) (x : ℝ) :
    sl2ComplementaryAction s g f x =
      sl2ComplementaryFactor s g⁻¹ x * f (sl2RealMoebius g⁻¹ x) := by rfl

@[simp]
theorem sl2ComplementaryAction_one (s : ℝ) (f : ℝ → ℂ) :
    sl2ComplementaryAction s 1 f = f := by
  ext x
  simp

private lemma sl2ComplementaryFactor_cocycle (s : ℝ) (g h : SL(2, ℝ)) {x : ℝ}
    (hx : sl2RealDenom h x ≠ 0) :
    sl2ComplementaryFactor s (g * h) x =
      sl2ComplementaryFactor s g (sl2RealMoebius h x) * sl2ComplementaryFactor s h x := by
  rw [sl2ComplementaryFactor_def, sl2ComplementaryFactor_def, sl2ComplementaryFactor_def,
    sl2RealDenom_mul g h hx, abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Complex.ofReal_mul]

theorem sl2ComplementaryAction_mul_ae (s : ℝ) (g₁ g₂ : SL(2, ℝ)) (f : ℝ → ℂ) :
    sl2ComplementaryAction s (g₁ * g₂) f =ᵐ[volume]
      sl2ComplementaryAction s g₁ (sl2ComplementaryAction s g₂ f) := by
  have hbad1 : volume {x : ℝ | sl2RealDenom g₁⁻¹ x = 0} = 0 := volume_sl2RealDenom_eq_zero g₁⁻¹
  have hbad2 : volume ((sl2RealMoebius g₁⁻¹) ⁻¹' {y : ℝ | sl2RealDenom g₂⁻¹ y = 0}) = 0 :=
    (quasiMeasurePreserving_sl2RealMoebius g₁⁻¹).preimage_null (volume_sl2RealDenom_eq_zero g₂⁻¹)
  have hzero : volume ({x : ℝ | sl2RealDenom g₁⁻¹ x = 0} ∪
      (sl2RealMoebius g₁⁻¹) ⁻¹' {y : ℝ | sl2RealDenom g₂⁻¹ y = 0}) = 0 :=
    measure_union_null hbad1 hbad2
  filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage, not_or] at hx
  rw [sl2ComplementaryAction_apply, sl2ComplementaryAction_apply, sl2ComplementaryAction_apply,
    mul_inv_rev, sl2ComplementaryFactor_cocycle s g₂⁻¹ g₁⁻¹ hx.1,
    sl2RealMoebius_mul g₂⁻¹ g₁⁻¹ hx.1]
  ring

theorem measurable_sl2ComplementaryFactor (s : ℝ) (g : SL(2, ℝ)) :
    Measurable (sl2ComplementaryFactor s g) := by
  have hfact : sl2ComplementaryFactor s g =
      fun x : ℝ ↦ ((|sl2RealDenom g x| ^ (-(1 + s)) : ℝ) : ℂ) :=
    funext (sl2ComplementaryFactor_def s g)
  rw [hfact]
  exact Complex.continuous_ofReal.measurable.comp
    ((continuous_abs.measurable.comp (by fun_prop)).pow_const _)

/-- Canonical complementary-series weight `w_s(x) = (1 + x^2)^{-(1 + s) / 2}` on `ℝ`. -/
def sl2ComplementaryWeight (s x : ℝ) : ℝ :=
  (1 + x ^ 2) ^ (-(1 + s) / 2)

theorem sl2ComplementaryWeight_pos (s x : ℝ) : 0 < sl2ComplementaryWeight s x :=
  Real.rpow_pos_of_pos (by positivity) _

theorem integrable_sl2ComplementaryWeight {s : ℝ} (hs : 0 < s) :
    Integrable (sl2ComplementaryWeight s) (volume : Measure ℝ) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume)
    (r := 1 + s) (by simp [hs])
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [sl2ComplementaryWeight]
  rw [Real.norm_eq_abs, sq_abs]

private lemma one_add_sq_le_sl2_quad (g : SL(2, ℝ)) (x : ℝ) :
    1 + x ^ 2 ≤
      (g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2) *
        ((g 0 0 * x + g 0 1) ^ 2 + (g 1 0 * x + g 1 1) ^ 2) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rwa [Matrix.det_fin_two] at h
  have hid :
      (g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2) *
          ((g 0 0 * x + g 0 1) ^ 2 + (g 1 0 * x + g 1 1) ^ 2) -
        (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * (1 + x ^ 2) =
      ((g 0 0 ^ 2 + g 1 0 ^ 2) * x + (g 0 0 * g 0 1 + g 1 0 * g 1 1)) ^ 2 +
        ((g 0 0 * g 0 1 + g 1 0 * g 1 1) * x + (g 0 1 ^ 2 + g 1 1 ^ 2)) ^ 2 := by
    ring
  have hnn : 0 ≤
      ((g 0 0 ^ 2 + g 1 0 ^ 2) * x + (g 0 0 * g 0 1 + g 1 0 * g 1 1)) ^ 2 +
        ((g 0 0 * g 0 1 + g 1 0 * g 1 1) * x + (g 0 1 ^ 2 + g 1 1 ^ 2)) ^ 2 := by
    positivity
  rw [hdet, one_pow, one_mul] at hid
  linarith

private lemma sl2_frobenius_norm_sq_pos (g : SL(2, ℝ)) :
    0 < g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2 := by
  by_contra! hle
  have hs0 : 0 ≤ g 0 0 ^ 2 := sq_nonneg _
  have hs1 : 0 ≤ g 0 1 ^ 2 := sq_nonneg _
  have hs2 : 0 ≤ g 1 0 ^ 2 := sq_nonneg _
  have hs3 : 0 ≤ g 1 1 ^ 2 := sq_nonneg _
  have h00 : g 0 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h01 : g 0 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h11 : g 1 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, h00, h11, h01] at hdet
  norm_num at hdet

private lemma norm_sl2ComplementaryAction_le {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (g : SL(2, ℝ)) {f : ℝ → ℂ}
    (hf : ∀ᵐ x : ℝ, ‖f x‖ ≤ C * sl2ComplementaryWeight s x) :
    ∀ᵐ x : ℝ, ‖sl2ComplementaryAction s g f x‖ ≤
      (C * (g⁻¹ 0 0 ^ 2 + g⁻¹ 0 1 ^ 2 + g⁻¹ 1 0 ^ 2 + g⁻¹ 1 1 ^ 2) ^ ((1 + s) / 2)) *
        sl2ComplementaryWeight s x := by
  have hf_comp : ∀ᵐ x : ℝ, ‖f (sl2RealMoebius g⁻¹ x)‖ ≤
      C * sl2ComplementaryWeight s (sl2RealMoebius g⁻¹ x) := by
    have hpre := (quasiMeasurePreserving_sl2RealMoebius g⁻¹).preimage_null (ae_iff.mp hf)
    filter_upwards [compl_mem_ae_iff.mpr hpre] with x hx
    simpa using hx
  filter_upwards [hf_comp, compl_mem_ae_iff.mpr (volume_sl2RealDenom_eq_zero g⁻¹)] with x hfx hden
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hden
  rw [sl2ComplementaryAction_apply, sl2ComplementaryFactor_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hden_pos : 0 < |sl2RealDenom g⁻¹ x| := abs_pos.mpr hden
  have hden_sq_pos : 0 < sl2RealDenom g⁻¹ x ^ 2 := sq_pos_of_ne_zero hden
  have hquad := one_add_sq_le_sl2_quad g⁻¹ x
  set K : ℝ := g⁻¹ 0 0 ^ 2 + g⁻¹ 0 1 ^ 2 + g⁻¹ 1 0 ^ 2 + g⁻¹ 1 1 ^ 2
  have hK : 0 < K := sl2_frobenius_norm_sq_pos g⁻¹
  have hmoeb_sq : 1 + (sl2RealMoebius g⁻¹ x) ^ 2 =
      ((g⁻¹ 0 0 * x + g⁻¹ 0 1) ^ 2 + (g⁻¹ 1 0 * x + g⁻¹ 1 1) ^ 2) /
        (sl2RealDenom g⁻¹ x) ^ 2 := by
    have hden2 : (g⁻¹ 1 0 * x + g⁻¹ 1 1) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by simpa [sl2RealDenom_apply] using hden)
    rw [sl2RealMoebius_apply, sl2RealDenom_apply, div_pow, one_add_div hden2]
    congr 1
    ring
  have hlow : (1 + x ^ 2) / (K * (sl2RealDenom g⁻¹ x) ^ 2) ≤ 1 + (sl2RealMoebius g⁻¹ x) ^ 2 := by
    rw [hmoeb_sq, div_le_div_iff₀ (mul_pos hK hden_sq_pos) hden_sq_pos]
    nlinarith [hden_sq_pos]
  have hexp_neg : -(1 + s) / 2 ≤ 0 := by linarith
  have hw_le : sl2ComplementaryWeight s (sl2RealMoebius g⁻¹ x) ≤
      ((1 + x ^ 2) / (K * (sl2RealDenom g⁻¹ x) ^ 2)) ^ (-(1 + s) / 2) :=
    Real.rpow_le_rpow_of_nonpos (div_pos (by positivity) (mul_pos hK hden_sq_pos))
      hlow hexp_neg
  have hpow_split :
      ((1 + x ^ 2) / (K * (sl2RealDenom g⁻¹ x) ^ 2)) ^ (-(1 + s) / 2) =
        K ^ ((1 + s) / 2) * |sl2RealDenom g⁻¹ x| ^ (1 + s) * sl2ComplementaryWeight s x := by
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity)
        (inv_nonneg.mpr (mul_pos hK hden_sq_pos).le),
      Real.inv_rpow (mul_pos hK hden_sq_pos).le,
      Real.mul_rpow hK.le hden_sq_pos.le, mul_inv,
      ← Real.rpow_neg hK.le, neg_div, neg_neg,
      ← sq_abs (sl2RealDenom g⁻¹ x), ← Real.rpow_natCast |sl2RealDenom g⁻¹ x| 2,
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _), Nat.cast_ofNat]
    have h2 : -((2 : ℝ) * -((1 + s) / 2)) = 1 + s := by ring
    rw [h2, sl2ComplementaryWeight]
    ring_nf
  have hcancel : |sl2RealDenom g⁻¹ x| ^ (-(1 + s)) * |sl2RealDenom g⁻¹ x| ^ (1 + s) = 1 := by
    rw [← Real.rpow_add hden_pos, neg_add_cancel, Real.rpow_zero]
  calc |sl2RealDenom g⁻¹ x| ^ (-(1 + s)) * ‖f (sl2RealMoebius g⁻¹ x)‖
      ≤ |sl2RealDenom g⁻¹ x| ^ (-(1 + s)) *
          (C * sl2ComplementaryWeight s (sl2RealMoebius g⁻¹ x)) :=
        mul_le_mul_of_nonneg_left hfx (Real.rpow_nonneg (abs_nonneg _) _)
    _ ≤ |sl2RealDenom g⁻¹ x| ^ (-(1 + s)) *
          (C * (K ^ ((1 + s) / 2) * |sl2RealDenom g⁻¹ x| ^ (1 + s) *
            sl2ComplementaryWeight s x)) := by
        gcongr
        exact hw_le.trans_eq hpow_split
    _ = C * K ^ ((1 + s) / 2) *
          (|sl2RealDenom g⁻¹ x| ^ (-(1 + s)) * |sl2RealDenom g⁻¹ x| ^ (1 + s)) *
          sl2ComplementaryWeight s x := by ring
    _ = C * K ^ ((1 + s) / 2) * sl2ComplementaryWeight s x := by rw [hcancel, mul_one]

/-- The `SL(2, ℝ)`-invariant weighted subspace of `L¹(ℝ)` carrying the complementary series
(`0 < s < 1`), consisting of `f ∈ L¹(ℝ)` dominated a.e. by `C * (1 + x^2)^{-(1 + s) / 2}`. -/
def sl2ComplementarySubmodule (s : ℝ) (_hs : 0 < s) :
    Submodule ℂ (MeasureTheory.Lp ℂ 1 (volume : Measure ℝ)) where
  carrier := {f | ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x : ℝ, ‖(f : ℝ → ℂ) x‖ ≤ C * sl2ComplementaryWeight s x}
  zero_mem' := ⟨0, le_rfl, by
    filter_upwards [Lp.coeFn_zero ℂ 1 (volume : Measure ℝ)] with x
    simp⟩
  add_mem' {f₁ f₂} h₁ h₂ := by
    rcases h₁ with ⟨C₁, hC₁, hf₁⟩
    rcases h₂ with ⟨C₂, hC₂, hf₂⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
    filter_upwards [Lp.coeFn_add f₁ f₂, hf₁, hf₂] with x hadd hx₁ hx₂
    rw [hadd, Pi.add_apply]
    calc ‖(f₁ : ℝ → ℂ) x + (f₂ : ℝ → ℂ) x‖ ≤ ‖(f₁ : ℝ → ℂ) x‖ + ‖(f₂ : ℝ → ℂ) x‖ := norm_add_le _ _
      _ ≤ C₁ * sl2ComplementaryWeight s x + C₂ * sl2ComplementaryWeight s x := add_le_add hx₁ hx₂
      _ = (C₁ + C₂) * sl2ComplementaryWeight s x := by ring
  smul_mem' c {f} hf := by
    rcases hf with ⟨C, hC, hfb⟩
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, ?_⟩
    filter_upwards [Lp.coeFn_smul c f, hfb] with x hsmul hx
    rw [hsmul, Pi.smul_apply, norm_smul]
    calc ‖c‖ * ‖(f : ℝ → ℂ) x‖ ≤ ‖c‖ * (C * sl2ComplementaryWeight s x) :=
          mul_le_mul_of_nonneg_left hx (norm_nonneg c)
      _ = (‖c‖ * C) * sl2ComplementaryWeight s x := by ring

theorem mem_sl2ComplementarySubmodule_iff {s : ℝ} {hs : 0 < s}
    {f : MeasureTheory.Lp ℂ 1 (volume : Measure ℝ)} :
    f ∈ sl2ComplementarySubmodule s hs ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x : ℝ, ‖(f : ℝ → ℂ) x‖ ≤ C * sl2ComplementaryWeight s x :=
  Iff.rfl

theorem memLp_sl2ComplementaryAction {s : ℝ} (hs : 0 < s) (g : SL(2, ℝ))
    {f : MeasureTheory.Lp ℂ 1 (volume : Measure ℝ)} (hf : f ∈ sl2ComplementarySubmodule s hs) :
    MemLp (sl2ComplementaryAction s g f) 1 (volume : Measure ℝ) := by
  rcases hf with ⟨C, hC, hfb⟩
  have hmeas : AEStronglyMeasurable (sl2ComplementaryAction s g f) volume :=
    (measurable_sl2ComplementaryFactor s g⁻¹).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sl2RealMoebius g⁻¹))
  refine memLp_one_iff_integrable.mpr ?_
  refine ((integrable_sl2ComplementaryWeight hs).const_mul
    (C * (g⁻¹ 0 0 ^ 2 + g⁻¹ 0 1 ^ 2 + g⁻¹ 1 0 ^ 2 + g⁻¹ 1 1 ^ 2) ^ ((1 + s) / 2))).mono'
    hmeas (norm_sl2ComplementaryAction_le hs hC g hfb)

/-- Complementary-series linear operator on `sl2ComplementarySubmodule s hs` for `g : SL(2, ℝ)`. -/
def sl2ComplementaryLinearMap (s : ℝ) (hs : 0 < s) (g : SL(2, ℝ)) :
    sl2ComplementarySubmodule s hs →ₗ[ℂ] sl2ComplementarySubmodule s hs where
  toFun f :=
    ⟨MemLp.toLp (sl2ComplementaryAction s g f.1) (memLp_sl2ComplementaryAction hs g f.2), by
      rcases f.2 with ⟨C, hC, hfb⟩
      refine ⟨C * (g⁻¹ 0 0 ^ 2 + g⁻¹ 0 1 ^ 2 + g⁻¹ 1 0 ^ 2 + g⁻¹ 1 1 ^ 2) ^ ((1 + s) / 2),
        mul_nonneg hC (Real.rpow_nonneg (sl2_frobenius_norm_sq_pos g⁻¹).le _), ?_⟩
      filter_upwards [MemLp.coeFn_toLp (memLp_sl2ComplementaryAction hs g f.2),
        norm_sl2ComplementaryAction_le hs hC g hfb] with x hx hle
      rwa [hx]⟩
  map_add' f₁ f₂ := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_sl2ComplementaryAction hs g (f₁ + f₂).2),
      MemLp.coeFn_toLp (memLp_sl2ComplementaryAction hs g f₁.2),
      MemLp.coeFn_toLp (memLp_sl2ComplementaryAction hs g f₂.2),
      Lp.coeFn_add
        (MemLp.toLp (sl2ComplementaryAction s g f₁.1) (memLp_sl2ComplementaryAction hs g f₁.2))
        (MemLp.toLp (sl2ComplementaryAction s g f₂.1) (memLp_sl2ComplementaryAction hs g f₂.2)),
      (quasiMeasurePreserving_sl2RealMoebius g⁻¹).ae_eq_comp (Lp.coeFn_add f₁.1 f₂.1)] with
      x hx hx₁ hx₂ hadd_lp hadd
    dsimp only [Function.comp_apply] at hadd
    conv_rhs => rw [Submodule.coe_add]
    rw [hx, hadd_lp, Pi.add_apply, hx₁, hx₂,
      sl2ComplementaryAction_apply, sl2ComplementaryAction_apply,
      sl2ComplementaryAction_apply, Submodule.coe_add, hadd, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_sl2ComplementaryAction hs g (c • f).2),
      MemLp.coeFn_toLp (memLp_sl2ComplementaryAction hs g f.2),
      Lp.coeFn_smul c
        (MemLp.toLp (sl2ComplementaryAction s g f.1) (memLp_sl2ComplementaryAction hs g f.2)),
      (quasiMeasurePreserving_sl2RealMoebius g⁻¹).ae_eq_comp (Lp.coeFn_smul c f.1)] with
      x hx hx₁ hsmul_lp hsmul
    dsimp only [Function.comp_apply] at hsmul
    conv_rhs => rw [Submodule.coe_smul]
    rw [hx, RingHom.id_apply, hsmul_lp, Pi.smul_apply, hx₁,
      sl2ComplementaryAction_apply, sl2ComplementaryAction_apply,
      Submodule.coe_smul, hsmul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

theorem sl2ComplementaryLinearMap_ae (s : ℝ) (hs : 0 < s) (g : SL(2, ℝ))
    (f : sl2ComplementarySubmodule s hs) :
    ((sl2ComplementaryLinearMap s hs g f : MeasureTheory.Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ)
      =ᵐ[volume] sl2ComplementaryAction s g f.1 :=
  MemLp.coeFn_toLp (memLp_sl2ComplementaryAction hs g f.2)

/-- **Example 8 (Eq. (8), `covariant-transfrom.tex:291-326`)**: complementary-series
representation of `SL(2, ℝ)` on `sl2ComplementarySubmodule s hs` (`0 < s < 1`). -/
def sl2ComplementaryRep (s : ℝ) (hs : 0 < s) :
    Representation ℂ SL(2, ℝ) (sl2ComplementarySubmodule s hs) where
  toFun := sl2ComplementaryLinearMap s hs
  map_one' := by
    ext1 f
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [sl2ComplementaryLinearMap_ae s hs 1 f] with x hx
    change ((sl2ComplementaryLinearMap s hs 1 f :
      MeasureTheory.Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) x = (f.1 : ℝ → ℂ) x
    rw [hx, sl2ComplementaryAction_one]
  map_mul' g₁ g₂ := by
    ext1 f
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [sl2ComplementaryLinearMap_ae s hs (g₁ * g₂) f,
      sl2ComplementaryLinearMap_ae s hs g₁ (sl2ComplementaryLinearMap s hs g₂ f),
      (quasiMeasurePreserving_sl2RealMoebius g₁⁻¹).ae_eq_comp
        (sl2ComplementaryLinearMap_ae s hs g₂ f),
      sl2ComplementaryAction_mul_ae s g₁ g₂ f.1] with x hx12 hx1 hx2 hmul
    dsimp only [Function.comp_apply] at hx2
    change ((sl2ComplementaryLinearMap s hs (g₁ * g₂) f :
      MeasureTheory.Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) x =
      ((sl2ComplementaryLinearMap s hs g₁ (sl2ComplementaryLinearMap s hs g₂ f) :
        MeasureTheory.Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) x
    rw [hx12, hx1, hmul]
    nth_rw 2 [sl2ComplementaryAction_apply]
    rw [hx2]
    rfl

@[simp, grind =]
theorem sl2ComplementaryRep_apply (s : ℝ) (hs : 0 < s) (g : SL(2, ℝ))
    (f : sl2ComplementarySubmodule s hs) :
    sl2ComplementaryRep s hs g f = sl2ComplementaryLinearMap s hs g f := by rfl

theorem sl2ComplementaryRep_ae (s : ℝ) (hs : 0 < s) (g : SL(2, ℝ))
    (f : sl2ComplementarySubmodule s hs) :
    ((sl2ComplementaryRep s hs g f : MeasureTheory.Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ)
      =ᵐ[volume] sl2ComplementaryAction s g f.1 :=
  sl2ComplementaryLinearMap_ae s hs g f

/-- Riesz-kernel invariant sesquilinear form on `sl2ComplementarySubmodule s hs` (`0 < s < 1`):
`⟪f₁, f₂⟫_s = ∫ x, ∫ y, |x - y|^{s - 1} f₁(x) \overline{f₂(y)} dy dx`. -/
def sl2ComplementaryInner (s : ℝ) (hs : 0 < s)
    (f₁ f₂ : sl2ComplementarySubmodule s hs) : ℂ :=
  ∫ x : ℝ, ∫ y : ℝ,
    ((|x - y| ^ (s - 1) : ℝ) : ℂ) * ((f₁.1 : ℝ → ℂ) x * star ((f₂.1 : ℝ → ℂ) y))

theorem sl2ComplementaryInner_def (s : ℝ) (hs : 0 < s)
    (f₁ f₂ : sl2ComplementarySubmodule s hs) :
    sl2ComplementaryInner s hs f₁ f₂ =
      ∫ x : ℝ, ∫ y : ℝ,
        ((|x - y| ^ (s - 1) : ℝ) : ℂ) * ((f₁.1 : ℝ → ℂ) x * star ((f₂.1 : ℝ → ℂ) y)) := by rfl

private lemma integrable_rpow_abs_sub_Ioo {s : ℝ} (hs : 0 < s) (x : ℝ) :
    IntegrableOn (fun y : ℝ ↦ |x - y| ^ (s - 1)) (Set.Ioo (x - 1) (x + 1)) volume := by
  have hint : IntervalIntegrable (fun y : ℝ ↦ |x - y| ^ (s - 1)) volume (x - 1) (x + 1) := by
    have h1 : IntervalIntegrable (fun y : ℝ ↦ |x - y| ^ (s - 1)) volume (x - 1) x := by
      have hpow0 : IntervalIntegrable (fun y : ℝ ↦ (x - y) ^ (s - 1)) volume x (x - 1) := by
        simpa using (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
          (by linarith : -1 < s - 1)).comp_sub_left x
      refine hpow0.symm.congr fun y hy ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at hy
      rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
    have h2 : IntervalIntegrable (fun y : ℝ ↦ |x - y| ^ (s - 1)) volume x (x + 1) := by
      have hpow : IntervalIntegrable (fun y : ℝ ↦ (y - x) ^ (s - 1)) volume x (x + 1) := by
        simpa [add_comm] using (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
          (by linarith : -1 < s - 1)).comp_sub_right x
      refine hpow.congr fun y hy ↦ ?_
      rw [Set.uIoc_of_le (by linarith)] at hy
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy.1)]
    exact h1.trans h2
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp hint

private lemma setIntegral_rpow_abs_sub_Ioo {s : ℝ} (hs : 0 < s) (x : ℝ) :
    ∫ y in Set.Ioo (x - 1) (x + 1), |x - y| ^ (s - 1) = 2 / s := by
  have h1 : IntervalIntegrable (fun y : ℝ ↦ |x - y| ^ (s - 1)) volume (x - 1) x :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : x - 1 ≤ x)).mpr
      ((integrable_rpow_abs_sub_Ioo hs x).mono_set (Set.Ioo_subset_Ioo_right (by linarith)))
  have h2 : IntervalIntegrable (fun y : ℝ ↦ |x - y| ^ (s - 1)) volume x (x + 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : x ≤ x + 1)).mpr
      ((integrable_rpow_abs_sub_Ioo hs x).mono_set (Set.Ioo_subset_Ioo_left (by linarith)))
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : x - 1 ≤ x + 1),
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hi1 : ∫ y in (x - 1)..x, |x - y| ^ (s - 1) = 1 / s := by
    have hc : ∫ y in (x - 1)..x, |x - y| ^ (s - 1) = ∫ y in (x - 1)..x, (x - y) ^ (s - 1) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
    rw [hc]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (s - 1))
      (a := x - 1) (b := x) x
    have hlim1 : x - x = 0 := sub_self x
    have hlim2 : x - (x - 1) = 1 := by ring
    rw [hlim1, hlim2] at hsub
    rw [hsub, integral_rpow (Or.inl (by linarith : -1 < s - 1)), sub_add_cancel,
      Real.zero_rpow hs.ne', Real.one_rpow, sub_zero]
  have hi2 : ∫ y in x..(x + 1), |x - y| ^ (s - 1) = 1 / s := by
    have hc : ∫ y in x..(x + 1), |x - y| ^ (s - 1) = ∫ y in x..(x + 1), (y - x) ^ (s - 1) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hy
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
    rw [hc]
    have hsub := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (s - 1))
      (a := x) (b := x + 1) x
    have hlim1 : x - x = 0 := sub_self x
    have hlim2 : x + 1 - x = 1 := by ring
    rw [hlim1, hlim2] at hsub
    rw [hsub, integral_rpow (Or.inl (by linarith : -1 < s - 1)), sub_add_cancel,
      Real.zero_rpow hs.ne', Real.one_rpow, sub_zero]
  rw [hi1, hi2]
  ring

private lemma integrable_riesz_fiber {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (x : ℝ) :
    Integrable (fun y : ℝ ↦ |x - y| ^ (s - 1) * sl2ComplementaryWeight s y) volume := by
  let S : Set ℝ := Set.Ioo (x - 1) (x + 1)
  have hS : MeasurableSet S := measurableSet_Ioo
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ |x - y| ^ (s - 1) * sl2ComplementaryWeight s y) volume :=
    (((continuous_abs.comp (continuous_const.sub continuous_id)).measurable.pow_const _).mul
      (by unfold sl2ComplementaryWeight; fun_prop)).aestronglyMeasurable
  rw [← integrableOn_univ, ← Set.union_compl_self S]
  refine IntegrableOn.union ?_ ?_
  · refine (integrable_rpow_abs_sub_Ioo hs0 x).mono' hmeas.restrict ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (sl2ComplementaryWeight_pos s y).le)]
    have hw1 : sl2ComplementaryWeight s y ≤ 1 := by
      simpa [sl2ComplementaryWeight] using
        Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg y]) (by linarith)
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _) hw1
  · refine (integrable_sl2ComplementaryWeight hs0).integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem hS.compl] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (sl2ComplementaryWeight_pos s y).le)]
    have hge1 : 1 ≤ |x - y| := by
      by_contra! hlt
      apply hy
      rw [abs_sub_lt_iff] at hlt
      exact ⟨by linarith, by linarith⟩
    have hr1 : |x - y| ^ (s - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)
    exact mul_le_of_le_one_left (sl2ComplementaryWeight_pos s y).le hr1

private lemma integral_riesz_fiber_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (x : ℝ) :
    ∫ y : ℝ, |x - y| ^ (s - 1) * sl2ComplementaryWeight s y ≤
      2 / s + ∫ y : ℝ, sl2ComplementaryWeight s y := by
  let S : Set ℝ := Set.Ioo (x - 1) (x + 1)
  have hS : MeasurableSet S := measurableSet_Ioo
  have hint := integrable_riesz_fiber hs0 hs1 x
  rw [← setIntegral_univ, ← Set.union_compl_self S,
    setIntegral_union disjoint_compl_right hS.compl hint.integrableOn hint.integrableOn]
  have h1 : ∫ y in S, |x - y| ^ (s - 1) * sl2ComplementaryWeight s y ≤ 2 / s := by
    rw [← setIntegral_rpow_abs_sub_Ioo hs0 x]
    refine setIntegral_mono_on hint.integrableOn (integrable_rpow_abs_sub_Ioo hs0 x) hS
      fun y _ ↦ ?_
    have hw1 : sl2ComplementaryWeight s y ≤ 1 := by
      simpa [sl2ComplementaryWeight] using
        Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg y]) (by linarith)
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) _) hw1
  have h2 : ∫ y in Sᶜ, |x - y| ^ (s - 1) * sl2ComplementaryWeight s y ≤
      ∫ y : ℝ, sl2ComplementaryWeight s y := by
    calc ∫ y in Sᶜ, |x - y| ^ (s - 1) * sl2ComplementaryWeight s y
        ≤ ∫ y in Sᶜ, sl2ComplementaryWeight s y := by
          refine setIntegral_mono_on hint.integrableOn
            (integrable_sl2ComplementaryWeight hs0).integrableOn hS.compl fun y hy ↦ ?_
          have hge1 : 1 ≤ |x - y| := by
            by_contra! hlt
            apply hy
            rw [abs_sub_lt_iff] at hlt
            exact ⟨by linarith, by linarith⟩
          exact mul_le_of_le_one_left (sl2ComplementaryWeight_pos s y).le
            (Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith))
      _ ≤ ∫ y : ℝ, sl2ComplementaryWeight s y :=
          setIntegral_le_integral (integrable_sl2ComplementaryWeight hs0)
            (Eventually.of_forall fun y ↦ (sl2ComplementaryWeight_pos s y).le)
  linarith

private lemma integrable_riesz_weight_prod {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Integrable (fun p : ℝ × ℝ ↦
      |p.1 - p.2| ^ (s - 1) * sl2ComplementaryWeight s p.1 * sl2ComplementaryWeight s p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      |p.1 - p.2| ^ (s - 1) * sl2ComplementaryWeight s p.1 * sl2ComplementaryWeight s p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ (s - 1)) :=
      ((continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable).pow_const _
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ sl2ComplementaryWeight s p.1) := by
      unfold sl2ComplementaryWeight; fun_prop
    have hm3 : Measurable (fun p : ℝ × ℝ ↦ sl2ComplementaryWeight s p.2) := by
      unfold sl2ComplementaryWeight; fun_prop
    exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
  · have heq : (fun y : ℝ ↦
        |x - y| ^ (s - 1) * sl2ComplementaryWeight s x * sl2ComplementaryWeight s y) =
        fun y : ℝ ↦ sl2ComplementaryWeight s x *
          (|x - y| ^ (s - 1) * sl2ComplementaryWeight s y) := by
      ext y; ring
    rw [heq]
    exact (integrable_riesz_fiber hs0 hs1 x).const_mul _
  · let C₀ : ℝ := 2 / s + ∫ y : ℝ, sl2ComplementaryWeight s y
    have hC₀ : 0 ≤ C₀ := add_nonneg (by positivity)
      (integral_nonneg fun y ↦ (sl2ComplementaryWeight_pos s y).le)
    refine ((integrable_sl2ComplementaryWeight hs0).const_mul C₀).mono'
      hmeas.norm.integral_prod_right' ?_
    refine Eventually.of_forall fun x ↦ ?_
    have hnonneg : 0 ≤ ∫ y : ℝ,
        ‖|x - y| ^ (s - 1) * sl2ComplementaryWeight s x * sl2ComplementaryWeight s y‖ :=
      integral_nonneg fun y ↦ norm_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    have heq : (fun y : ℝ ↦
        ‖|x - y| ^ (s - 1) * sl2ComplementaryWeight s x * sl2ComplementaryWeight s y‖) =
        fun y : ℝ ↦ sl2ComplementaryWeight s x *
          (|x - y| ^ (s - 1) * sl2ComplementaryWeight s y) := by
      ext y
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (sl2ComplementaryWeight_pos s x).le) (sl2ComplementaryWeight_pos s y).le)]
      ring
    rw [heq, integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (integral_riesz_fiber_le hs0 hs1 x)
      (sl2ComplementaryWeight_pos s x).le

private lemma abs_sl2RealMoebius_sub (g : SL(2, ℝ)) {x y : ℝ}
    (hx : sl2RealDenom g x ≠ 0) (hy : sl2RealDenom g y ≠ 0) :
    |sl2RealMoebius g x - sl2RealMoebius g y| =
      |x - y| / (|sl2RealDenom g x| * |sl2RealDenom g y|) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.det_coe
    rwa [Matrix.det_fin_two] at h
  have hsub : sl2RealMoebius g x - sl2RealMoebius g y =
      (x - y) / (sl2RealDenom g x * sl2RealDenom g y) := by
    rw [sl2RealMoebius_apply, sl2RealMoebius_apply, sl2RealDenom_apply, sl2RealDenom_apply]
    have hx' : g 1 0 * x + g 1 1 ≠ 0 := by simpa [sl2RealDenom_apply] using hx
    have hy' : g 1 0 * y + g 1 1 ≠ 0 := by simpa [sl2RealDenom_apply] using hy
    rw [div_sub_div _ _ hx' hy']
    congr 1
    linear_combination (x - y) * hdet
  rw [hsub, abs_div, abs_mul]

/-- Invariance of `sl2ComplementaryInner s hs` under the complementary-series action of `SL(2, ℝ)`.
-/
theorem sl2ComplementaryInner_invariant {s : ℝ} (hs0 : 0 < s) (g : SL(2, ℝ))
    (f₁ f₂ : sl2ComplementarySubmodule s hs0) :
    sl2ComplementaryInner s hs0 (sl2ComplementaryRep s hs0 g f₁)
        (sl2ComplementaryRep s hs0 g f₂) =
      sl2ComplementaryInner s hs0 f₁ f₂ := by
  let φ : ℝ → ℝ := sl2RealMoebius g⁻¹
  let d : ℝ → ℝ := sl2RealDenom g⁻¹
  have hd_null : volume {x : ℝ | d x = 0} = 0 := volume_sl2RealDenom_eq_zero g⁻¹
  have hinner_eq :
      sl2ComplementaryInner s hs0 (sl2ComplementaryRep s hs0 g f₁)
        (sl2ComplementaryRep s hs0 g f₂) =
      ∫ x : ℝ, ∫ y : ℝ,
        ((d x ^ 2)⁻¹ : ℝ) •
          (((d y ^ 2)⁻¹ : ℝ) •
            (((|φ x - φ y| ^ (s - 1) : ℝ) : ℂ) *
              ((f₁.1 : ℝ → ℂ) (φ x) * star ((f₂.1 : ℝ → ℂ) (φ y))))) := by
    rw [sl2ComplementaryInner_def]
    refine integral_congr_ae ?_
    filter_upwards [sl2ComplementaryRep_ae s hs0 g f₁,
      compl_mem_ae_iff.mpr hd_null] with x hx1 hdx
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hdx
    refine integral_congr_ae ?_
    filter_upwards [sl2ComplementaryRep_ae s hs0 g f₂,
      compl_mem_ae_iff.mpr hd_null] with y hy2 hdy
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hdy
    rw [hx1, hy2, sl2ComplementaryAction_apply, sl2ComplementaryAction_apply,
      sl2ComplementaryFactor_def, sl2ComplementaryFactor_def, star_mul',
      RCLike.star_def, Complex.conj_ofReal, abs_sl2RealMoebius_sub g⁻¹ hdx hdy,
      Real.div_rpow (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Complex.ofReal_div, Complex.ofReal_mul,
      Complex.real_smul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_pow]
    have hdx_pos : 0 < |d x| := abs_pos.mpr hdx
    have hdy_pos : 0 < |d y| := abs_pos.mpr hdy
    have hcx : ((|d x| ^ (-(1 + s)) : ℝ) : ℂ) * ((|d x| ^ (s - 1) : ℝ) : ℂ) =
        ((d x : ℂ) ^ 2)⁻¹ := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hdx_pos]
      have hexp : -(1 + s) + (s - 1) = (-2 : ℝ) := by ring
      rw [hexp, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
        zpow_ofNat, sq_abs, Complex.ofReal_inv, Complex.ofReal_pow]
    have hcy : ((|d y| ^ (-(1 + s)) : ℝ) : ℂ) * ((|d y| ^ (s - 1) : ℝ) : ℂ) =
        ((d y : ℂ) ^ 2)⁻¹ := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add hdy_pos]
      have hexp : -(1 + s) + (s - 1) = (-2 : ℝ) := by ring
      rw [hexp, show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
        zpow_ofNat, sq_abs, Complex.ofReal_inv, Complex.ofReal_pow]
    have hpx : ((|d x| ^ (s - 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hdx_pos _).ne'
    have hpy : ((|d y| ^ (s - 1) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hdy_pos _).ne'
    calc ((|x - y| ^ (s - 1) : ℝ) : ℂ) *
          (((|d x| ^ (-(1 + s)) : ℝ) : ℂ) * (f₁.1 : ℝ → ℂ) (φ x) *
            (((|d y| ^ (-(1 + s)) : ℝ) : ℂ) * star ((f₂.1 : ℝ → ℂ) (φ y))))
        = (((|d x| ^ (-(1 + s)) : ℝ) : ℂ) * ((|d x| ^ (s - 1) : ℝ) : ℂ)) *
            (((|d y| ^ (-(1 + s)) : ℝ) : ℂ) * ((|d y| ^ (s - 1) : ℝ) : ℂ)) *
            (((|x - y| ^ (s - 1) : ℝ) : ℂ) /
              (((|d x| ^ (s - 1) : ℝ) : ℂ) * ((|d y| ^ (s - 1) : ℝ) : ℂ)) *
              ((f₁.1 : ℝ → ℂ) (φ x) * star ((f₂.1 : ℝ → ℂ) (φ y)))) := by
          field_simp [hpx, hpy]
      _ = ((d x : ℂ) ^ 2)⁻¹ * (((d y : ℂ) ^ 2)⁻¹ *
            (((|x - y| ^ (s - 1) : ℝ) : ℂ) /
              (((|d x| ^ (s - 1) : ℝ) : ℂ) * ((|d y| ^ (s - 1) : ℝ) : ℂ)) *
              ((f₁.1 : ℝ → ℂ) (φ x) * star ((f₂.1 : ℝ → ℂ) (φ y))))) := by
          rw [hcx, hcy, mul_assoc]
  rw [hinner_eq]
  have hinner_y : ∀ x : ℝ,
      (∫ y : ℝ, ((d x ^ 2)⁻¹ : ℝ) • (((d y ^ 2)⁻¹ : ℝ) •
        (((|φ x - φ y| ^ (s - 1) : ℝ) : ℂ) *
          ((f₁.1 : ℝ → ℂ) (φ x) * star ((f₂.1 : ℝ → ℂ) (φ y)))))) =
      ((d x ^ 2)⁻¹ : ℝ) • ∫ v : ℝ,
        ((|φ x - v| ^ (s - 1) : ℝ) : ℂ) * ((f₁.1 : ℝ → ℂ) (φ x) * star ((f₂.1 : ℝ → ℂ) v)) := by
    intro x
    rw [integral_smul]
    congr 1
    exact integral_sl2RealMoebius_deriv g⁻¹ (fun v : ℝ ↦
      ((|φ x - v| ^ (s - 1) : ℝ) : ℂ) * ((f₁.1 : ℝ → ℂ) (φ x) * star ((f₂.1 : ℝ → ℂ) v)))
  simp_rw [hinner_y]
  rw [integral_sl2RealMoebius_deriv g⁻¹ (fun u : ℝ ↦
    ∫ v : ℝ, ((|u - v| ^ (s - 1) : ℝ) : ℂ) * ((f₁.1 : ℝ → ℂ) u * star ((f₂.1 : ℝ → ℂ) v))),
    sl2ComplementaryInner_def]

/-- `L¹(ℝ)` membership of the complexified complementary-series weight `w_s`. -/
theorem sl2ComplementaryWeightComplexMemLp (s : ℝ) (hs : 0 < s) :
    MemLp (fun x : ℝ ↦ (sl2ComplementaryWeight s x : ℂ)) 1 (volume : Measure ℝ) :=
  memLp_one_iff_integrable.mpr ((integrable_sl2ComplementaryWeight hs).ofReal (𝕜 := ℂ))

/-- Canonical non-zero test vector `x ↦ (1 + x^2)^{-(1 + s) / 2}` in
`sl2ComplementarySubmodule s hs`. -/
def sl2ComplementaryTestVec (s : ℝ) (hs : 0 < s) : sl2ComplementarySubmodule s hs :=
  ⟨(sl2ComplementaryWeightComplexMemLp s hs).toLp (fun x : ℝ ↦ (sl2ComplementaryWeight s x : ℂ)),
   ⟨1, zero_le_one, by
     filter_upwards [(sl2ComplementaryWeightComplexMemLp s hs).coeFn_toLp] with x hx
     rw [hx, one_mul, Complex.norm_real,
       Real.norm_of_nonneg (sl2ComplementaryWeight_pos s x).le]⟩⟩

/-- Strict positivity `0 < (sl2ComplementaryInner s hs (sl2ComplementaryTestVec s hs)
(sl2ComplementaryTestVec s hs)).re` for `0 < s < 1` (confirming non-degeneracy of the Riesz
invariant inner product). -/
theorem sl2ComplementaryInner_testVec_re_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    0 < (sl2ComplementaryInner s hs0
      (sl2ComplementaryTestVec s hs0) (sl2ComplementaryTestVec s hs0)).re := by
  let ψ : ℝ → ℝ := fun x ↦
    ∫ y : ℝ, |x - y| ^ (s - 1) * sl2ComplementaryWeight s x * sl2ComplementaryWeight s y
  have hprod := integrable_riesz_weight_prod hs0 hs1
  have hinner_eq :
      sl2ComplementaryInner s hs0
        (sl2ComplementaryTestVec s hs0) (sl2ComplementaryTestVec s hs0) =
      ∫ x : ℝ, (ψ x : ℂ) := by
    rw [sl2ComplementaryInner_def]
    have hcoe := (sl2ComplementaryWeightComplexMemLp s hs0).coeFn_toLp
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with x hx
    have hinner_y :
        (∫ y : ℝ, ((|x - y| ^ (s - 1) : ℝ) : ℂ) *
          (((sl2ComplementaryTestVec s hs0).1 : ℝ → ℂ) x *
            star (((sl2ComplementaryTestVec s hs0).1 : ℝ → ℂ) y))) =
        ∫ y : ℝ, ((|x - y| ^ (s - 1) * sl2ComplementaryWeight s x *
          sl2ComplementaryWeight s y : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with y hy
      dsimp only [sl2ComplementaryTestVec]
      rw [hx, hy, RCLike.star_def, Complex.conj_ofReal]
      push_cast
      ring
    rw [hinner_y, integral_complex_ofReal]
  rw [hinner_eq, integral_complex_ofReal, Complex.ofReal_re]
  have hψ_int : Integrable ψ volume := hprod.integral_prod_left
  have hψ_nonneg : ∀ x : ℝ, 0 ≤ ψ x := fun x ↦
    integral_nonneg fun y ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (sl2ComplementaryWeight_pos s x).le) (sl2ComplementaryWeight_pos s y).le
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hlow_x : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1), (2 : ℝ) ^ (-(1 + s)) ≤ ψ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hprod.prod_right_ae] with x hx hfib
    have hlow_y : ∀ᵐ y ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        (2 : ℝ) ^ (-(1 + s)) ≤
          |x - y| ^ (s - 1) * sl2ComplementaryWeight s x * sl2ComplementaryWeight s y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hy hyx
      simp only [Set.mem_singleton_iff] at hyx
      have habs1 : |x - y| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have hf1 : (1 : ℝ) ≤ |x - y| ^ (s - 1) := by
        have hr := Real.rpow_le_rpow_of_nonpos
          (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hyx))) habs1 (by linarith : s - 1 ≤ 0)
        rwa [Real.one_rpow] at hr
      have hf2 : (2 : ℝ) ^ (-(1 + s) / 2) ≤ sl2ComplementaryWeight s x :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hx.1, hx.2]) (by linarith)
      have hf3 : (2 : ℝ) ^ (-(1 + s) / 2) ≤ sl2ComplementaryWeight s y :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hy.1, hy.2]) (by linarith)
      calc (2 : ℝ) ^ (-(1 + s))
          = 1 * (2 : ℝ) ^ (-(1 + s) / 2) * (2 : ℝ) ^ (-(1 + s) / 2) := by
            rw [one_mul, ← Real.rpow_add two_pos]; congr 1; ring
        _ ≤ |x - y| ^ (s - 1) * sl2ComplementaryWeight s x * sl2ComplementaryWeight s y :=
          mul_le_mul (mul_le_mul hf1 hf2 (by positivity) (by positivity)) hf3 (by positivity)
            (mul_nonneg (by positivity) (sl2ComplementaryWeight_pos s x).le)
    have hint_y := integral_mono_ae (integrable_const _) hfib.integrableOn hlow_y
    rw [setIntegral_const, smul_eq_mul] at hint_y
    change (volume (Set.Ioo (0 : ℝ) 1)).toReal * (2 : ℝ) ^ (-(1 + s)) ≤ _ at hint_y
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul] at hint_y
    exact hint_y.trans (setIntegral_le_integral hfib (Eventually.of_forall fun y ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (sl2ComplementaryWeight_pos s x).le) (sl2ComplementaryWeight_pos s y).le))
  have hint_x := integral_mono_ae (integrable_const _) hψ_int.integrableOn hlow_x
  rw [setIntegral_const, smul_eq_mul] at hint_x
  change (volume (Set.Ioo (0 : ℝ) 1)).toReal * (2 : ℝ) ^ (-(1 + s)) ≤ _ at hint_x
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul] at hint_x
  exact (Real.rpow_pos_of_pos two_pos _).trans_le
    (hint_x.trans (setIntegral_le_integral hψ_int (Eventually.of_forall hψ_nonneg)))

private lemma integrable_riesz_weight_prod_of_pos {s : ℝ} (hs0 : 0 < s) :
    Integrable (fun p : ℝ × ℝ ↦
      |p.1 - p.2| ^ (s - 1) * sl2ComplementaryWeight s p.1 * sl2ComplementaryWeight s p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  by_cases hs1 : s < 1
  · exact integrable_riesz_weight_prod hs0 hs1
  · have hs_ge : 1 ≤ s := le_of_not_gt hs1
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        |p.1 - p.2| ^ (s - 1) * sl2ComplementaryWeight s p.1 * sl2ComplementaryWeight s p.2)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      have hm1 : Measurable (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ (s - 1)) :=
        ((continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable).pow_const _
      have hm2 : Measurable (fun p : ℝ × ℝ ↦ sl2ComplementaryWeight s p.1) := by
        unfold sl2ComplementaryWeight; fun_prop
      have hm3 : Measurable (fun p : ℝ × ℝ ↦ sl2ComplementaryWeight s p.2) := by
        unfold sl2ComplementaryWeight; fun_prop
      exact ((hm1.mul hm2).mul hm3).aestronglyMeasurable
    have hdom_prod : Integrable
        (fun p : ℝ × ℝ ↦ sl2ComplementaryWeight 1 p.1 * sl2ComplementaryWeight 1 p.2)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      have hm_dom : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ sl2ComplementaryWeight 1 p.1 * sl2ComplementaryWeight 1 p.2)
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        unfold sl2ComplementaryWeight; fun_prop
      rw [integrable_prod_iff hm_dom]
      refine ⟨Eventually.of_forall fun x ↦ by
          simpa using (integrable_sl2ComplementaryWeight zero_lt_one).const_mul
            (sl2ComplementaryWeight 1 x),
        ((integrable_sl2ComplementaryWeight zero_lt_one).mul_const
          (∫ y : ℝ, sl2ComplementaryWeight 1 y)).congr (Eventually.of_forall fun x ↦ ?_)⟩
      simp_rw [Real.norm_of_nonneg (mul_nonneg (sl2ComplementaryWeight_pos 1 x).le
        (sl2ComplementaryWeight_pos 1 _).le), integral_const_mul]
    refine hdom_prod.mono' hmeas (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (sl2ComplementaryWeight_pos s p.1).le) (sl2ComplementaryWeight_pos s p.2).le)]
    have habs : |p.1 - p.2| ≤ (1 + p.1 ^ 2) ^ (1 / 2 : ℝ) * (1 + p.2 ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 + p.1 * p.2)])
    have hrpow : |p.1 - p.2| ^ (s - 1) ≤
        (1 + p.1 ^ 2) ^ ((s - 1) / 2) * (1 + p.2 ^ 2) ^ ((s - 1) / 2) := by
      refine (Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      congr 2 <;> ring
    have hw (t : ℝ) : (1 + t ^ 2) ^ ((s - 1) / 2) * sl2ComplementaryWeight s t =
        sl2ComplementaryWeight 1 t := by
      dsimp only [sl2ComplementaryWeight]; rw [← Real.rpow_add (by positivity)]; congr 1; ring
    calc |p.1 - p.2| ^ (s - 1) * sl2ComplementaryWeight s p.1 * sl2ComplementaryWeight s p.2
        ≤ (1 + p.1 ^ 2) ^ ((s - 1) / 2) * (1 + p.2 ^ 2) ^ ((s - 1) / 2) *
            sl2ComplementaryWeight s p.1 * sl2ComplementaryWeight s p.2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrpow (sl2ComplementaryWeight_pos s p.1).le)
            (sl2ComplementaryWeight_pos s p.2).le
      _ = ((1 + p.1 ^ 2) ^ ((s - 1) / 2) * sl2ComplementaryWeight s p.1) *
            ((1 + p.2 ^ 2) ^ ((s - 1) / 2) * sl2ComplementaryWeight s p.2) := by ring
      _ = sl2ComplementaryWeight 1 p.1 * sl2ComplementaryWeight 1 p.2 := by rw [hw p.1, hw p.2]

private lemma integrable_sl2ComplementaryInner_prod {s : ℝ} (hs0 : 0 < s)
    (f₁ f₂ : sl2ComplementarySubmodule s hs0) :
    Integrable (fun p : ℝ × ℝ ↦
      ((|p.1 - p.2| ^ (s - 1) : ℝ) : ℂ) * ((f₁.1 : ℝ → ℂ) p.1 * star ((f₂.1 : ℝ → ℂ) p.2)))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  rcases f₁.2 with ⟨C₁, hC₁, hf₁⟩
  rcases f₂.2 with ⟨C₂, hC₂, hf₂⟩
  have hm_ker : Measurable (fun p : ℝ × ℝ ↦ ((|p.1 - p.2| ^ (s - 1) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (((continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable).pow_const _)
  have hmeas := hm_ker.aestronglyMeasurable.mul
    (((Lp.aestronglyMeasurable f₁.1).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      (((Lp.aestronglyMeasurable f₂.1).star).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd))
  refine ((integrable_riesz_weight_prod_of_pos hs0).const_mul (C₁ * C₂)).mono' hmeas ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf₁,
    Measure.quasiMeasurePreserving_snd.ae hf₂] with p hp₁ hp₂
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc |p.1 - p.2| ^ (s - 1) * (‖(f₁.1 : ℝ → ℂ) p.1‖ * ‖(f₂.1 : ℝ → ℂ) p.2‖)
      ≤ |p.1 - p.2| ^ (s - 1) *
          ((C₁ * sl2ComplementaryWeight s p.1) * (C₂ * sl2ComplementaryWeight s p.2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hp₁ hp₂ (norm_nonneg _)
            (mul_nonneg hC₁ (sl2ComplementaryWeight_pos s p.1).le))
          (Real.rpow_nonneg (abs_nonneg _) _)
    _ = C₁ * C₂ * (|p.1 - p.2| ^ (s - 1) * sl2ComplementaryWeight s p.1 *
          sl2ComplementaryWeight s p.2) := by ring

@[simp]
theorem sl2ComplementaryInner_add_left {s : ℝ} (hs0 : 0 < s)
    (f₁ f₂ w : sl2ComplementarySubmodule s hs0) :
    sl2ComplementaryInner s hs0 (f₁ + f₂) w =
      sl2ComplementaryInner s hs0 f₁ w + sl2ComplementaryInner s hs0 f₂ w := by
  have hprod₁ := integrable_sl2ComplementaryInner_prod hs0 f₁ w
  have hprod₂ := integrable_sl2ComplementaryInner_prod hs0 f₂ w
  rw [sl2ComplementaryInner_def, sl2ComplementaryInner_def, sl2ComplementaryInner_def,
    ← integral_add hprod₁.integral_prod_left hprod₂.integral_prod_left]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f₁.1 f₂.1, hprod₁.prod_right_ae, hprod₂.prod_right_ae] with
    x hadd hx₁ hx₂
  rw [← integral_add hx₁ hx₂]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change ((|x - y| ^ (s - 1) : ℝ) : ℂ) * (((f₁.1 + f₂.1 : MeasureTheory.Lp ℂ 1 volume) : ℝ → ℂ) x *
      star ((w.1 : ℝ → ℂ) y)) = _
  rw [hadd, Pi.add_apply]; ring

@[simp]
theorem sl2ComplementaryInner_smul_left {s : ℝ} (hs0 : 0 < s) (c : ℂ)
    (f w : sl2ComplementarySubmodule s hs0) :
    sl2ComplementaryInner s hs0 (c • f) w = c * sl2ComplementaryInner s hs0 f w := by
  rw [sl2ComplementaryInner_def, sl2ComplementaryInner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f.1] with x hsmul
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  change ((|x - y| ^ (s - 1) : ℝ) : ℂ) * (((c • f.1 : MeasureTheory.Lp ℂ 1 volume) : ℝ → ℂ) x *
      star ((w.1 : ℝ → ℂ) y)) = _
  rw [hsmul, Pi.smul_apply, smul_eq_mul]; ring

/-- Complementary-series linear pairing fiducial `f ↦ sl2ComplementaryInner s hs0 f w` on
`sl2ComplementarySubmodule s hs0`. -/
def sl2ComplementaryFiducial (s : ℝ) (hs0 : 0 < s)
    (w : sl2ComplementarySubmodule s hs0) :
    sl2ComplementarySubmodule s hs0 →ₗ[ℂ] ℂ where
  toFun f := sl2ComplementaryInner s hs0 f w
  map_add' f₁ f₂ := sl2ComplementaryInner_add_left hs0 f₁ f₂ w
  map_smul' c f := by simp [sl2ComplementaryInner_smul_left]

theorem sl2ComplementaryFiducial_def (s : ℝ) (hs0 : 0 < s)
    (w : sl2ComplementarySubmodule s hs0) :
    (sl2ComplementaryFiducial s hs0 w : sl2ComplementarySubmodule s hs0 → ℂ) =
      fun f ↦ sl2ComplementaryInner s hs0 f w := by rfl

@[simp, grind =]
theorem sl2ComplementaryFiducial_apply (s : ℝ) (hs0 : 0 < s)
    (w f : sl2ComplementarySubmodule s hs0) :
    sl2ComplementaryFiducial s hs0 w f = sl2ComplementaryInner s hs0 f w := by rfl

/-- Matrix-coefficient formula for `covariantTransformRep` of `sl2ComplementaryRep` with fiducial
`sl2ComplementaryFiducial s hs0 w`: `[𝒲_w v](g) = ⟪v, ρ_s(g) w⟫_s`. -/
theorem covariantTransformRep_sl2Complementary {s : ℝ} (hs0 : 0 < s)
    (w v : sl2ComplementarySubmodule s hs0) (g : SL(2, ℝ)) :
    covariantTransformRep (sl2ComplementaryRep s hs0)
        (sl2ComplementaryFiducial s hs0 w) v g =
      sl2ComplementaryInner s hs0 v (sl2ComplementaryRep s hs0 g w) := by
  rw [covariantTransformRep_apply, sl2ComplementaryFiducial_apply,
    ← sl2ComplementaryInner_invariant hs0 g]
  have hcancel : sl2ComplementaryRep s hs0 g (sl2ComplementaryRep s hs0 g⁻¹ v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [hcancel]

/-- Unbundled companion to `covariantTransformRep_sl2Complementary` for the raw pairing map
`fun f ↦ sl2ComplementaryInner s hs0 f w`. -/
theorem covariantTransformRep_sl2ComplementaryInner {s : ℝ} (hs0 : 0 < s)
    (w v : sl2ComplementarySubmodule s hs0) (g : SL(2, ℝ)) :
    covariantTransformRep (sl2ComplementaryRep s hs0)
        (fun f ↦ sl2ComplementaryInner s hs0 f w) v g =
      sl2ComplementaryInner s hs0 v (sl2ComplementaryRep s hs0 g w) :=
  covariantTransformRep_sl2Complementary hs0 w v g

/-- Left-regular intertwining of the complementary-series covariant transform. -/
theorem covariantTransformRep_sl2Complementary_intertwines {s : ℝ} (hs0 : 0 < s)
    (w v : sl2ComplementarySubmodule s hs0) (g : SL(2, ℝ)) :
    covariantTransformRep (sl2ComplementaryRep s hs0) (sl2ComplementaryFiducial s hs0 w)
        (sl2ComplementaryRep s hs0 g v) =
      leftRegularAction g
        (covariantTransformRep (sl2ComplementaryRep s hs0)
          (sl2ComplementaryFiducial s hs0 w) v) :=
  covariantTransformRep_intertwines (sl2ComplementaryRep s hs0)
    (sl2ComplementaryFiducial s hs0 w) g v

/-- Bundled `Representation.IntertwiningMap` from `sl2ComplementaryRep s hs0` to
`leftRegularRep ℂ SL(2, ℝ) ℂ` induced by `sl2ComplementaryFiducial s hs0 w`. -/
def sl2ComplementaryCovariantIntertwining (s : ℝ) (hs0 : 0 < s)
    (w : sl2ComplementarySubmodule s hs0) :
    (sl2ComplementaryRep s hs0).IntertwiningMap (leftRegularRep ℂ SL(2, ℝ) ℂ) :=
  covariantTransformIntertwining (sl2ComplementaryRep s hs0) (sl2ComplementaryFiducial s hs0 w)

@[simp, grind =]
theorem sl2ComplementaryCovariantIntertwining_apply (s : ℝ) (hs0 : 0 < s)
    (w v : sl2ComplementarySubmodule s hs0) :
    sl2ComplementaryCovariantIntertwining s hs0 w v =
      covariantTransformRep (sl2ComplementaryRep s hs0) (sl2ComplementaryFiducial s hs0 w) v := by
        rfl

/-- Non-vanishing of the complementary-series covariant transform on
`v = w = sl2ComplementaryTestVec s hs0` at `g = 1` for `0 < s < 1`. -/
theorem covariantTransformRep_sl2Complementary_testVec_one_ne_zero
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    covariantTransformRep (sl2ComplementaryRep s hs0)
        (sl2ComplementaryFiducial s hs0 (sl2ComplementaryTestVec s hs0))
        (sl2ComplementaryTestVec s hs0) 1 ≠ 0 := by
  rw [covariantTransformRep_sl2Complementary, map_one, one_apply_eq_self]
  intro hzero
  exact (sl2ComplementaryInner_testVec_re_pos hs0 hs1).ne'
    (by rw [hzero, Complex.zero_re])

private lemma sl2ComplementaryTestVec_ae (s : ℝ) (hs0 : 0 < s) :
    ((sl2ComplementaryTestVec s hs0 : MeasureTheory.Lp ℂ 1 volume) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (sl2ComplementaryWeight s x : ℂ) :=
  (sl2ComplementaryWeightComplexMemLp s hs0).coeFn_toLp

/-- `SO(2)`-sphericality of the canonical test vector `sl2ComplementaryTestVec s hs0`. -/
theorem sl2ComplementaryRep_so2Mat_testVec {s : ℝ} (hs0 : 0 < s) (θ : ℝ) :
    sl2ComplementaryRep s hs0 (so2Mat θ) (sl2ComplementaryTestVec s hs0) =
      sl2ComplementaryTestVec s hs0 := by
  apply Subtype.ext; apply Lp.ext
  let k : SL(2, ℝ) := so2Mat θ
  filter_upwards [sl2ComplementaryRep_ae s hs0 k (sl2ComplementaryTestVec s hs0),
    (quasiMeasurePreserving_sl2RealMoebius k⁻¹).ae_eq_comp (sl2ComplementaryTestVec_ae s hs0),
    sl2ComplementaryTestVec_ae s hs0,
    compl_mem_ae_iff.mpr (volume_sl2RealDenom_eq_zero k⁻¹)] with x hx hcomp hx0 hden
  dsimp only [Function.comp_apply] at hcomp
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hden
  change ((sl2ComplementaryRep s hs0 k (sl2ComplementaryTestVec s hs0) :
    MeasureTheory.Lp ℂ 1 volume) : ℝ → ℂ) x =
    ((sl2ComplementaryTestVec s hs0 : MeasureTheory.Lp ℂ 1 volume) : ℝ → ℂ) x
  rw [hx, sl2ComplementaryAction_apply, sl2ComplementaryFactor_def, hcomp, hx0,
    ← Complex.ofReal_mul]
  congr 1
  set d : ℝ := sl2RealDenom k⁻¹ x
  have hd_pos : 0 < |d| := abs_pos.mpr hden
  have hd2_pos : 0 < d ^ 2 := sq_pos_of_ne_zero hden
  have hmoeb_sq : 1 + (sl2RealMoebius k⁻¹ x) ^ 2 = (1 + x ^ 2) / d ^ 2 := by
    have hnum : (k⁻¹ 0 0 * x + k⁻¹ 0 1) ^ 2 + (k⁻¹ 1 0 * x + k⁻¹ 1 1) ^ 2 = 1 + x ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq (-θ)
      simp only [k, so2Mat_inv, so2Mat_00, so2Mat_01, so2Mat_10, so2Mat_11]
      linear_combination (1 + x ^ 2) * hcs
    have hden_eq : d = k⁻¹ 1 0 * x + k⁻¹ 1 1 := sl2RealDenom_apply k⁻¹ x
    rw [sl2RealMoebius_apply, ← hden_eq, div_pow, one_add_div (pow_ne_zero 2 hden)]
    congr 1
    rw [hden_eq]; linear_combination hnum
  have hw_eq : (1 + (sl2RealMoebius k⁻¹ x) ^ 2) ^ (-(1 + s) / 2) =
      sl2ComplementaryWeight s x * |d| ^ (1 + s) := by
    rw [hmoeb_sq, div_eq_mul_inv,
      Real.mul_rpow (by positivity) (inv_nonneg.mpr hd2_pos.le),
      Real.inv_rpow hd2_pos.le, ← Real.rpow_neg hd2_pos.le, neg_div, neg_neg,
      ← sq_abs d, ← Real.rpow_natCast |d| 2, ← Real.rpow_mul (abs_nonneg d), Nat.cast_ofNat]
    have h2 : (2 : ℝ) * ((1 + s) / 2) = 1 + s := by ring
    rw [h2, ← neg_div]; rfl
  have hcancel : |d| ^ (-(1 + s)) * |d| ^ (1 + s) = 1 := by
    rw [← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero]
  change |d| ^ (-(1 + s)) * (1 + (sl2RealMoebius k⁻¹ x) ^ 2) ^ (-(1 + s) / 2) =
    sl2ComplementaryWeight s x
  rw [hw_eq, mul_left_comm, hcancel, mul_one]

private lemma sl2ComplementaryRep_upperTriangular_testVec_ae {s : ℝ} (hs0 : 0 < s)
    (a b : ℝ) (ha : 0 < a) :
    ((sl2ComplementaryRep s hs0 (sl2UpperTriangular a b ha)
        (sl2ComplementaryTestVec s hs0)).1 : ℝ → ℂ) =ᵐ[volume]
      fun y : ℝ ↦ ((a ^ (-(1 + s) / 2) * sl2ComplementaryWeight s ((y - b) / a) : ℝ) : ℂ) := by
  let u : SL(2, ℝ) := sl2UpperTriangular a b ha
  filter_upwards [sl2ComplementaryRep_ae s hs0 u (sl2ComplementaryTestVec s hs0),
    (quasiMeasurePreserving_sl2RealMoebius u⁻¹).ae_eq_comp
      (sl2ComplementaryTestVec_ae s hs0)] with y hy hcomp
  dsimp only [Function.comp_apply] at hcomp
  change ((sl2ComplementaryRep s hs0 u (sl2ComplementaryTestVec s hs0) :
    MeasureTheory.Lp ℂ 1 volume) : ℝ → ℂ) y = _
  rw [hy, sl2ComplementaryAction_apply, sl2ComplementaryFactor_def, hcomp, ← Complex.ofReal_mul]
  congr 1
  have hsa : Real.sqrt a ≠ 0 := Real.sqrt_ne_zero'.mpr ha
  have hden : sl2RealDenom u⁻¹ y = Real.sqrt a := by
    simp [u, sl2RealDenom_apply, sl2UpperTriangular_inv, Real.sqrt_inv]
  have hfact : |Real.sqrt a| ^ (-(1 + s)) = a ^ (-(1 + s) / 2) := by
    rw [abs_of_pos (Real.sqrt_pos.mpr ha), Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]
    congr 1; ring
  have hmoeb : sl2RealMoebius u⁻¹ y = (y - b) / a := by
    simp only [u, sl2RealMoebius_apply, sl2UpperTriangular_inv, sl2UpperTriangular_00,
      sl2UpperTriangular_01, sl2UpperTriangular_10, sl2UpperTriangular_11, Real.sqrt_inv,
      inv_inv, zero_mul, zero_add]
    rw [div_inv_eq_mul, div_eq_mul_inv, add_mul, mul_assoc (-b / a), mul_inv_cancel₀ hsa,
      mul_one, mul_right_comm _ y, ← mul_inv, Real.mul_self_sqrt ha.le]; ring
  rw [hden, hfact, hmoeb]

private lemma norm_covariantTransformRep_sl2Complementary_iwasawa_ge
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) (θ : ℝ) :
    (1 / 4 : ℝ) * a ^ ((1 - s) / 2) ≤
      ‖covariantTransformRep (sl2ComplementaryRep s hs0)
        (sl2ComplementaryFiducial s hs0 (sl2ComplementaryTestVec s hs0))
        (sl2ComplementaryTestVec s hs0) (sl2Iwasawa a b θ ha.1)‖ := by
  let v₀ := sl2ComplementaryTestVec s hs0
  let u := sl2UpperTriangular a b ha.1
  let G : ℝ → ℝ → ℝ := fun x y ↦ |x - y| ^ (s - 1) * sl2ComplementaryWeight s x *
    (a ^ (-(1 + s) / 2) * sl2ComplementaryWeight s ((y - b) / a))
  let ψ : ℝ → ℝ := fun x ↦ ∫ y : ℝ, G x y
  have hθ : covariantTransformRep (sl2ComplementaryRep s hs0)
      (sl2ComplementaryFiducial s hs0 v₀) v₀ (sl2Iwasawa a b θ ha.1) =
      sl2ComplementaryInner s hs0 v₀ (sl2ComplementaryRep s hs0 u v₀) := by
    rw [covariantTransformRep_sl2Complementary, sl2Iwasawa_apply, map_mul, mul_apply_eq_comp,
      sl2ComplementaryRep_so2Mat_testVec]
  have hcoe := sl2ComplementaryTestVec_ae s hs0
  have hu := sl2ComplementaryRep_upperTriangular_testVec_ae hs0 a b ha.1
  have hinner_eq : sl2ComplementaryInner s hs0 v₀ (sl2ComplementaryRep s hs0 u v₀) =
      ((∫ x : ℝ, ψ x : ℝ) : ℂ) := by
    rw [sl2ComplementaryInner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hcoe] with x hx
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hu] with y hy
    change ((|x - y| ^ (s - 1) : ℝ) : ℂ) *
      (((sl2ComplementaryTestVec s hs0 : MeasureTheory.Lp ℂ 1 volume) : ℝ → ℂ) x *
        star (((sl2ComplementaryRep s hs0 u
          (sl2ComplementaryTestVec s hs0)).1 : ℝ → ℂ) y)) = ((G x y : ℝ) : ℂ)
    rw [hx, hy, RCLike.star_def, Complex.conj_ofReal]
    dsimp only [G]; push_cast; ring
  have hG_prod : Integrable (fun p : ℝ × ℝ ↦ G p.1 p.2)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    refine (Complex.reCLM.integrable_comp
      (integrable_sl2ComplementaryInner_prod hs0 v₀ (sl2ComplementaryRep s hs0 u v₀))).congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcoe,
      Measure.quasiMeasurePreserving_snd.ae hu] with p hp₁ hp₂
    change Complex.reCLM (((|p.1 - p.2| ^ (s - 1) : ℝ) : ℂ) *
      (((sl2ComplementaryTestVec s hs0 : MeasureTheory.Lp ℂ 1 volume) : ℝ → ℂ) p.1 *
        star (((sl2ComplementaryRep s hs0 u
          (sl2ComplementaryTestVec s hs0)).1 : ℝ → ℂ) p.2))) = G p.1 p.2
    rw [hp₁, hp₂, RCLike.star_def, Complex.conj_ofReal]
    dsimp only [G]; push_cast; simp [mul_assoc]
  have hG_nn (x y : ℝ) : 0 ≤ G x y :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sl2ComplementaryWeight_pos s x).le)
      (mul_nonneg (Real.rpow_nonneg ha.1.le _) (sl2ComplementaryWeight_pos s _).le)
  have hψ_nn (x : ℝ) : 0 ≤ ψ x := integral_nonneg (hG_nn x)
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioo b (b + a))) := ⟨by simp⟩
  have hlow_x : ∀ᵐ x ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      (1 / 4 : ℝ) * a ^ ((1 - s) / 2) ≤ ψ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hG_prod.prod_right_ae] with x hx hGx
    have hsub_y : ∫ y in Set.Ioo b (b + a), G x y ≤ ψ x :=
      setIntegral_le_integral hGx (Eventually.of_forall (hG_nn x))
    have hlow_y : ∀ᵐ y ∂volume.restrict (Set.Ioo b (b + a)),
        (1 / 4 : ℝ) * a ^ (-(1 + s) / 2) ≤ G x y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hy hyx
      simp only [Set.mem_singleton_iff] at hyx
      have hf1 : (2 : ℝ) ^ (s - 1) ≤ |x - y| ^ (s - 1) :=
        Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hyx)))
          (abs_le.mpr ⟨by linarith [hx.1, hy.2, hb.2, ha.2],
            by linarith [hx.2, hy.1, hb.1]⟩) (by linarith)
      have hf2 : (2 : ℝ) ^ (-(1 + s) / 2) ≤ sl2ComplementaryWeight s x :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hx.1, hx.2]) (by linarith)
      have hdiv0 : 0 < (y - b) / a := div_pos (by linarith [hy.1]) ha.1
      have hdiv1 : (y - b) / a < 1 := (div_lt_one ha.1).mpr (by linarith [hy.2])
      have hf3 : (2 : ℝ) ^ (-(1 + s) / 2) ≤ sl2ComplementaryWeight s ((y - b) / a) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hdiv0, hdiv1]) (by linarith)
      have htwo : (2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-(1 + s) / 2) * (2 : ℝ) ^ (-(1 + s) / 2) =
          1 / 4 := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        have hexp : s - 1 + -(1 + s) / 2 + -(1 + s) / 2 = ((-2 : ℤ) : ℝ) := by norm_num; ring
        rw [hexp, Real.rpow_intCast]; norm_num
      calc (1 / 4 : ℝ) * a ^ (-(1 + s) / 2)
          = (2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-(1 + s) / 2) *
              (a ^ (-(1 + s) / 2) * (2 : ℝ) ^ (-(1 + s) / 2)) := by
            linear_combination -a ^ (-(1 + s) / 2) * htwo
        _ ≤ G x y :=
          mul_le_mul (mul_le_mul hf1 hf2 (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_left hf3 (Real.rpow_nonneg ha.1.le _))
            (mul_nonneg (Real.rpow_nonneg ha.1.le _) (by positivity))
            (mul_nonneg (by positivity) (sl2ComplementaryWeight_pos s x).le)
    have hint_y := integral_mono_ae (integrable_const _) hGx.integrableOn hlow_y
    rw [setIntegral_const, smul_eq_mul] at hint_y
    change (volume (Set.Ioo b (b + a))).toReal * ((1 / 4 : ℝ) * a ^ (-(1 + s) / 2)) ≤ _ at hint_y
    rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.toReal_ofReal ha.1.le] at hint_y
    have ha_pow : a * ((1 / 4 : ℝ) * a ^ (-(1 + s) / 2)) = (1 / 4 : ℝ) * a ^ ((1 - s) / 2) := by
      calc a * ((1 / 4 : ℝ) * a ^ (-(1 + s) / 2))
          = (1 / 4 : ℝ) * (a ^ (1 : ℝ) * a ^ (-(1 + s) / 2)) := by rw [Real.rpow_one]; ring
        _ = (1 / 4 : ℝ) * a ^ ((1 - s) / 2) := by rw [← Real.rpow_add ha.1]; congr 2; ring
    linarith
  have hint_x := integral_mono_ae (integrable_const _)
    hG_prod.integral_prod_left.integrableOn hlow_x
  rw [setIntegral_const, smul_eq_mul] at hint_x
  change (volume (Set.Ioo (0 : ℝ) 1)).toReal * ((1 / 4 : ℝ) * a ^ ((1 - s) / 2)) ≤ _ at hint_x
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul] at hint_x
  rw [hθ, hinner_eq, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hψ_nn)]
  exact hint_x.trans
    (setIntegral_le_integral hG_prod.integral_prod_left (Eventually.of_forall hψ_nn))

private lemma setLIntegral_Ioo_rpow_eq_top {r : ℝ} (hr : r ≤ -1) :
    ∫⁻ a in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (a ^ r) = ⊤ := by
  by_contra hne
  have hnn : ∀ᵐ a ∂volume.restrict (Set.Ioo (0 : ℝ) 1), 0 ≤ a ^ r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    exact Real.rpow_nonneg ha.1.le r
  have hint : IntegrableOn (fun a : ℝ ↦ a ^ r) (Set.Ioo (0 : ℝ) 1) volume :=
    ⟨((measurable_id.pow_const r).aestronglyMeasurable).restrict,
      (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_top_iff_ne_top.mpr hne)⟩
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hint]

/-- Non-square-integrability of the complementary-series representation (`0 < s < 1`) on
`SL(2, ℝ)`: the diagonal matrix coefficient of `sl2ComplementaryTestVec s hs0` has infinite `L²`
norm with respect to the Iwasawa Haar measure `a⁻² da db dθ` on `(0, ∞) × ℝ × (-π, π]`. -/
theorem lintegral_sl2Complementary_iwasawa_sq_eq_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫⁻ a in Set.Ioi (0 : ℝ),
      (∫⁻ b : ℝ, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
        if ha : 0 < a then
          ‖covariantTransformRep (sl2ComplementaryRep s hs0)
            (sl2ComplementaryFiducial s hs0 (sl2ComplementaryTestVec s hs0))
            (sl2ComplementaryTestVec s hs0) (sl2Iwasawa a b θ ha)‖ₑ ^ 2
        else 0) * ENNReal.ofReal (a⁻¹ ^ 2) = ⊤ := by
  let v₀ := sl2ComplementaryTestVec s hs0
  have h_inner : ∀ {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1),
      ENNReal.ofReal (Real.pi / 8) * ENNReal.ofReal (a ^ (-1 - s)) ≤
        (∫⁻ b : ℝ, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
          if ha0 : 0 < a then
            ‖covariantTransformRep (sl2ComplementaryRep s hs0)
              (sl2ComplementaryFiducial s hs0 v₀) v₀ (sl2Iwasawa a b θ ha0)‖ₑ ^ 2
          else 0) * ENNReal.ofReal (a⁻¹ ^ 2) := by
    intro a ha
    have ha0_pos : 0 < a := ha.1
    have hb_low : ∀ b ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (Real.pi / 8 * a ^ (1 - s)) ≤
          ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
            if ha0 : 0 < a then
              ‖covariantTransformRep (sl2ComplementaryRep s hs0)
                (sl2ComplementaryFiducial s hs0 v₀) v₀ (sl2Iwasawa a b θ ha0)‖ₑ ^ 2
            else 0 := by
      intro b hb
      have hθ_low : ∫⁻ _θ in Set.Ioc (-Real.pi) Real.pi,
            ENNReal.ofReal ((1 / 16 : ℝ) * a ^ (1 - s)) ≤
          ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
            if ha0 : 0 < a then
              ‖covariantTransformRep (sl2ComplementaryRep s hs0)
                (sl2ComplementaryFiducial s hs0 v₀) v₀ (sl2Iwasawa a b θ ha0)‖ₑ ^ 2
            else 0 := by
        refine setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ ?_
        split_ifs
        have hge := norm_covariantTransformRep_sl2Complementary_iwasawa_ge hs0 hs1 ha hb θ
        have hen : ENNReal.ofReal ((1 / 4 : ℝ) * a ^ ((1 - s) / 2)) ≤
            ‖covariantTransformRep (sl2ComplementaryRep s hs0)
              (sl2ComplementaryFiducial s hs0 v₀) v₀ (sl2Iwasawa a b θ ha0_pos)‖ₑ := by
          rw [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
          exact ENNReal.ofReal_le_ofReal hge
        have hsq : ((1 / 4 : ℝ) * a ^ ((1 - s) / 2)) ^ 2 = (1 / 16 : ℝ) * a ^ (1 - s) := by
          rw [mul_pow, ← Real.rpow_natCast (a ^ _), ← Real.rpow_mul ha0_pos.le, Nat.cast_ofNat]
          congr 1 <;> [norm_num; (congr 1; ring)]
        rw [← hsq, ENNReal.ofReal_pow (by positivity) 2]
        exact pow_le_pow_left' hen 2
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc, sub_neg_eq_add,
        ← ENNReal.ofReal_mul (by positivity)] at hθ_low
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hθ_low
    have hb_int : ENNReal.ofReal (Real.pi / 8 * a ^ (1 - s)) ≤
        ∫⁻ b : ℝ, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
          if ha0 : 0 < a then
            ‖covariantTransformRep (sl2ComplementaryRep s hs0)
              (sl2ComplementaryFiducial s hs0 v₀) v₀ (sl2Iwasawa a b θ ha0)‖ₑ ^ 2
          else 0 := by
      have hmono := (setLIntegral_mono' (μ := volume) measurableSet_Ioo hb_low).trans
        (lintegral_mono_set (Set.subset_univ (Set.Ioo (0 : ℝ) 1)))
      simpa [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo] using hmono
    have ha_mul : Real.pi / 8 * a ^ (1 - s) * a⁻¹ ^ 2 = Real.pi / 8 * a ^ (-1 - s) := by
      have hinv2 : a⁻¹ ^ 2 = a ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
          zpow_ofNat, inv_pow]
      rw [mul_assoc, hinv2, ← Real.rpow_add ha0_pos]; congr 2; ring
    rw [← ENNReal.ofReal_mul (by positivity), ← ha_mul, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left hb_int _
  have h_top : ENNReal.ofReal (Real.pi / 8) *
      (∫⁻ a in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (a ^ (-1 - s))) = ⊤ := by
    rw [setLIntegral_Ioo_rpow_eq_top (by linarith),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
  have hcmul : ENNReal.ofReal (Real.pi / 8) *
      (∫⁻ a in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (a ^ (-1 - s))) =
      ∫⁻ a in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (Real.pi / 8) * ENNReal.ofReal (a ^ (-1 - s)) :=
    (lintegral_const_mul (ENNReal.ofReal (Real.pi / 8))
      (f := fun a : ℝ ↦ ENNReal.ofReal (a ^ (-1 - s))) (by fun_prop)).symm
  refine eq_top_iff.mpr ?_
  rw [← h_top, hcmul]
  exact (setLIntegral_mono' measurableSet_Ioo fun a ha ↦ h_inner ha).trans
    (lintegral_mono_set Set.Ioo_subset_Ioi_self)

/-- Unbundled companion to `lintegral_sl2Complementary_iwasawa_sq_eq_top` for the raw pairing map
`fun f ↦ sl2ComplementaryInner s hs0 f (sl2ComplementaryTestVec s hs0)`. -/
theorem lintegral_sl2ComplementaryInner_iwasawa_sq_eq_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∫⁻ a in Set.Ioi (0 : ℝ),
      (∫⁻ b : ℝ, ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
        if ha : 0 < a then
          ‖covariantTransformRep (sl2ComplementaryRep s hs0)
            (fun f ↦ sl2ComplementaryInner s hs0 f (sl2ComplementaryTestVec s hs0))
            (sl2ComplementaryTestVec s hs0) (sl2Iwasawa a b θ ha)‖ₑ ^ 2
        else 0) * ENNReal.ofReal (a⁻¹ ^ 2) = ⊤ :=
  lintegral_sl2Complementary_iwasawa_sq_eq_top hs0 hs1

end Papers.arxiv_1011_3947
