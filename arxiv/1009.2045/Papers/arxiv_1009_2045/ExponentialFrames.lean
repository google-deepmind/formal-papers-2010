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
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame
public import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Exponential Frame Carriers and Synthesis Bounds on $L^2([-\pi, \pi]^d)$

This module formalizes the frame operator characterizations and normalized exponential system
carriers of Section 1 of B. A. Bailey, *"An asymptotic equivalence between two frame perturbation
theorems"* (`arXiv:1009.2045v1`), under standard Lean axioms, establishing:

1. **Synthesis and adjoint operator characterizations of frames**: equivalence between the existence
   of frame bounds $(A^2, B^2)$ ($0 < A \le B$) for $(f_i)_{i \in \iota}$ and surjectivity of a
   bounded synthesis operator $L : H \to H$ mapping an orthonormal basis $(b_i)_{i \in \iota}$ to
   $(f_i)_{i \in \iota}$, together with the two-sided adjoint norm equivalence
   $A \|x\| \le \|L^* x\| \le B \|x\|$.
2. **Normalized exponential carriers on $[-\pi, \pi]$ and $[-\pi, \pi]^d$**: the unit-norm
   exponential systems `expSystem1D` on $L^2([-\pi, \pi], \mathbb{C})$ and `expSystem` on
   $L^2([-\pi, \pi]^d, \mathbb{C})$, product-measure and bounded-multiplier APIs on `cubePi d`,
   finite-sum Bessel synthesis bounds, and non-Besselness of unmodulated real exponentials.

## Main declarations

- Frame operator remarks: `exists_isHilbertFrame_iff_exists_surjective_clm`,
  `isHilbertFrame_sq_iff_norm_adjoint_bounds`.
- 1D exponential system: `expSystem1D`, `expSystem1D_def`, `coeFn_expSystem1D`,
  `norm_expSystem1D`, `inner_expSystem1D_eq_integral`, `isHilbertFrame_expSystem1D_int`.
- $d$-dimensional cube and exponential system: `cubePi`, `abs_apply_le_norm`, `expSystem`,
  `mulBoundedCubePi`, `norm_mulBoundedCubePi_le`, `norm_lp_cubePi_le_of_ae_bound`,
  `coeFn_finset_sum_cubePi`, `finset_synthesis_bound_of_isBesselFamily`,
  `not_isBesselFamily_unmodulatedExp`.

## Source correspondence

From `main.tex` (Section 1):

- Lines 133–139 (synthesis and adjoint characterizations):
  `exists_isHilbertFrame_iff_exists_surjective_clm`, `isHilbertFrame_sq_iff_norm_adjoint_bounds`.
- Lines 143, 153, 163, 187–188 (exponential systems $h_n, f_n$ and $h_k, f_k$):
  `expSystem1D`, `cubePi`, `expSystem`.

## Formalization notes

In `main.tex:153, 163, 187` (Theorem 2, Lemma 1, and Theorem 3), the unperturbed exponential $h_k$
omits the imaginary unit $i$ in the exponent $e^{\langle (\cdot), t_k \rangle}$, whereas the
abstract (`main.tex:129`), Theorem 1 (`main.tex:143`), and $f_k$ (`main.tex:153, 163, 188`) carry
$i$ in the exponent. Both $h_k$ and $f_k$ are modeled via `expSystem`, and
`not_isBesselFamily_unmodulatedExp` verifies that unmodulated real exponentials are never Bessel.
-/

public noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Real lp

namespace Papers.arxiv_1009_2045

/-! ### 1. Synthesis and Adjoint Operator Characterizations of Hilbert Frames -/

section FrameOperatorRemarks

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma inner_adjoint_basis_eq (b : HilbertBasis ι ℂ H) {f : ι → H}
    (L : H →L[ℂ] H) (hL : ∀ i : ι, L (b i) = f i) (x : H) (i : ι) :
    (b.repr (L.adjoint x) : ι → ℂ) i = ⟪f i, x⟫_ℂ := by
  rw [b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right, hL i]

private lemma hasSum_norm_inner_sq_adjoint (b : HilbertBasis ι ℂ H) {f : ι → H}
    (L : H →L[ℂ] H) (hL : ∀ i : ι, L (b i) = f i) (x : H) :
    HasSum (fun i : ι ↦ ‖⟪f i, x⟫_ℂ‖ ^ 2) (‖L.adjoint x‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hlp := lp.hasSum_norm (p := 2) (by rw [h2]; positivity) (b.repr (L.adjoint x))
  rw [h2, b.repr.norm_map] at hlp
  simpa only [Real.rpow_two, inner_adjoint_basis_eq b L hL x] using hlp

/-- Given an orthonormal basis `b` of a complex Hilbert space `H`, a family `f : ι → H` is a
Hilbert frame with bounds `(A ^ 2, B ^ 2)` (`0 < A ≤ B`) if and only if there exists a surjective
continuous linear operator `L : H →L[ℂ] H` satisfying `L (b i) = f i` for all `i`. -/
theorem exists_isHilbertFrame_iff_exists_surjective_clm
    (b : HilbertBasis ι ℂ H) (f : ι → H) :
    (∃ A B : ℝ, 0 < A ∧ A ≤ B ∧ InnerProductSpace.IsHilbertFrame ℂ f (A ^ 2) (B ^ 2)) ↔
      ∃ L : H →L[ℂ] H, Function.Surjective L ∧ ∀ i : ι, L (b i) = f i := by
  classical
  refine ⟨fun ⟨A, B, _, _, hf⟩ ↦ ?_, fun ⟨L, hsurj, hL⟩ ↦ ?_⟩
  · let L : H →L[ℂ] H :=
      hf.isBesselFamily.synthesisCLM.comp b.repr.toLinearIsometry.toContinuousLinearMap
    have hsurj_syn : Function.Surjective hf.isBesselFamily.synthesisCLM :=
      hf.isBesselFamily.exists_isHilbertFrame_iff_surjective_synthesisCLM.mp ⟨A ^ 2, B ^ 2, hf⟩
    refine ⟨L, hsurj_syn.comp b.repr.surjective, fun i ↦ ?_⟩
    change hf.isBesselFamily.synthesisCLM (b.repr (b i)) = f i
    rw [b.repr_self, InnerProductSpace.IsBesselFamily.synthesisCLM_single, one_smul]
  · let T : lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] H :=
      L.comp b.repr.symm.toLinearIsometry.toContinuousLinearMap
    have hT_single : ∀ (i : ι) (c : ℂ), T (lp.single 2 i c) = c • f i := fun i c ↦ by
      have hsingle : lp.single (E := fun _ : ι ↦ ℂ) 2 i c = c • lp.single 2 i (1 : ℂ) := by
        ext j; simp [lp.single_apply, Pi.single_apply]
      change L (b.repr.symm (lp.single 2 i c)) = c • f i
      rw [hsingle, map_smul, map_smul, b.repr_symm_single, hL i]
    have hT_hasSum : ∀ c : lp (fun _ : ι ↦ ℂ) 2, HasSum (fun i ↦ c i • f i) (T c) := fun c ↦ by
      have hc := T.hasSum (lp.hasSum_single (E := fun _ : ι ↦ ℂ) (p := 2) (by norm_num) c)
      simpa only [Function.comp_def, hT_single] using hc
    have hsurj_T : Function.Surjective T := hsurj.comp b.repr.symm.surjective
    obtain ⟨A₀, B₀, hf₀⟩ := InnerProductSpace.isHilbertFrame_iff_synthesis_surjective.mpr
      ⟨fun c ↦ ⟨T c, hT_hasSum c⟩, fun x ↦ let ⟨c, hc⟩ := hsurj_T x; ⟨c, hc ▸ hT_hasSum c⟩⟩
    obtain ⟨hA₀, hA₀B₀, _⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf₀
    refine ⟨√A₀, √B₀, Real.sqrt_pos.mpr hA₀, Real.sqrt_le_sqrt hA₀B₀, ?_⟩
    rwa [Real.sq_sqrt hA₀.le, Real.sq_sqrt (hA₀.trans_le hA₀B₀).le]

/-- For a continuous linear operator `L : H →L[ℂ] H` mapping an orthonormal basis `b` to `f`
(`L (b i) = f i`) and constants `0 < A ≤ B`, `f` is an `(A ^ 2, B ^ 2)`-Hilbert frame if and only
if `A * ‖x‖ ≤ ‖L.adjoint x‖ ≤ B * ‖x‖` for every `x : H`. -/
theorem isHilbertFrame_sq_iff_norm_adjoint_bounds
    (b : HilbertBasis ι ℂ H) {f : ι → H} (L : H →L[ℂ] H) (hL : ∀ i : ι, L (b i) = f i)
    {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    InnerProductSpace.IsHilbertFrame ℂ f (A ^ 2) (B ^ 2) ↔
      ∀ x : H, A * ‖x‖ ≤ ‖L.adjoint x‖ ∧ ‖L.adjoint x‖ ≤ B * ‖x‖ := by
  have hB : 0 ≤ B := (hA.trans_le hAB).le
  rw [InnerProductSpace.isHilbertFrame_iff]
  refine ⟨fun ⟨_, _, hx⟩ x ↦ ?_, fun hx ↦ ⟨sq_pos_of_pos hA, pow_le_pow_left₀ hA.le hAB 2,
    fun x ↦ ?_⟩⟩
  · have hsum := (hasSum_norm_inner_sq_adjoint b L hL x).tsum_eq
    obtain ⟨_, hlow, hupp⟩ := hx x
    rw [hsum] at hlow hupp
    have hlow' : (A * ‖x‖) ^ 2 ≤ ‖L.adjoint x‖ ^ 2 := by simpa [mul_pow] using hlow
    have hupp' : ‖L.adjoint x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := by simpa [mul_pow] using hupp
    exact ⟨(sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hlow',
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hupp'⟩
  · have hhs := hasSum_norm_inner_sq_adjoint b L hL x
    obtain ⟨hlow, hupp⟩ := hx x
    refine ⟨hhs.summable, ?_, ?_⟩
    · rw [hhs.tsum_eq]
      calc A ^ 2 * ‖x‖ ^ 2 = (A * ‖x‖) ^ 2 := (mul_pow A ‖x‖ 2).symm
        _ ≤ ‖L.adjoint x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
    · rw [hhs.tsum_eq]
      calc ‖L.adjoint x‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hupp 2
        _ = B ^ 2 * ‖x‖ ^ 2 := mul_pow B ‖x‖ 2

end FrameOperatorRemarks

/-! ### 2. Normalized 1D Exponential System on $L^2([-\pi, \pi], \mathbb{C})$ -/

section ExpSystem1D

/-- Unit-norm complex exponential `(1 / √(2π)) e^{i t x}` in
`Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))`. -/
def expSystem1D (t : ℝ) : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
  (((1 / √(2 * Real.pi) : ℝ) : ℂ)) • Fourier.expIccPiLp t

/-- Definitional equation for `expSystem1D`. -/
theorem expSystem1D_def (t : ℝ) :
    expSystem1D t = (((1 / √(2 * Real.pi) : ℝ) : ℂ)) • Fourier.expIccPiLp t := by rfl

/-- Almost-everywhere evaluation of `expSystem1D t` on `[-π, π]`. -/
theorem coeFn_expSystem1D (t : ℝ) :
    (expSystem1D t : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (-Real.pi) Real.pi)]
      fun x : ℝ ↦ (((1 / √(2 * Real.pi) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) := by
  rw [expSystem1D_def]
  filter_upwards [Lp.coeFn_smul (((1 / √(2 * Real.pi) : ℝ) : ℂ)) (Fourier.expIccPiLp t),
    Fourier.coeFn_expIccPiLp t] with x hx1 hx2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]

private lemma norm_inv_sqrt_two_pi_complex :
    ‖(((1 / √(2 * Real.pi) : ℝ) : ℂ))‖ = 1 / √(2 * Real.pi) := by
  have hpos : 0 ≤ 1 / √(2 * Real.pi) := by positivity
  rw [Complex.norm_real, Real.norm_of_nonneg hpos]

/-- Every `expSystem1D t` has unit `L²([-π, π])` norm. -/
@[simp]
theorem norm_expSystem1D (t : ℝ) : ‖expSystem1D t‖ = 1 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr h2pi
  have hnorm_exp : ‖Fourier.expIccPiLp t‖ = √(2 * Real.pi) := by
    rw [← Real.sqrt_sq (norm_nonneg _), Fourier.norm_expIccPiLp_sq]
  rw [expSystem1D_def, norm_smul, norm_inv_sqrt_two_pi_complex, hnorm_exp,
    one_div_mul_cancel hrt.ne']

/-- Inner product of `expSystem1D t` with `u ∈ L²([-π, π], ℂ)` as an integral over `[-π, π]`. -/
theorem inner_expSystem1D_eq_integral (t : ℝ)
    (u : Lp ℂ 2 (volume.restrict (Set.Icc (-Real.pi) Real.pi))) :
    ⟪expSystem1D t, u⟫_ℂ =
      (((1 / √(2 * Real.pi) : ℝ) : ℂ)) *
        ∫ x in Set.Icc (-Real.pi) Real.pi,
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) * u x := by
  rw [expSystem1D_def, inner_smul_left, Fourier.inner_expIccPiLp_eq_integral,
    Complex.conj_ofReal]

/-- The integer-frequency normalized exponentials `(expSystem1D n)_{n ∈ ℤ}` form a `(1, 1)`-Hilbert
frame of `L²([-π, π], ℂ)`. -/
theorem isHilbertFrame_expSystem1D_int :
    InnerProductSpace.IsHilbertFrame ℂ (fun n : ℤ ↦ expSystem1D (n : ℝ)) 1 1 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun f ↦ ?_⟩
  obtain ⟨hsum, hlow, hupp⟩ :=
    (InnerProductSpace.isHilbertFrame_iff.mp Fourier.isHilbertFrame_expIccPiLp_int).2.2 f
  have hterm : (fun n : ℤ ↦ ‖⟪expSystem1D (n : ℝ), f⟫_ℂ‖ ^ 2) =
      fun n : ℤ ↦ (2 * Real.pi)⁻¹ * ‖⟪Fourier.expIccPiLp (n : ℝ), f⟫_ℂ‖ ^ 2 := by
    ext n
    rw [expSystem1D_def, inner_smul_left, norm_mul, RCLike.norm_conj,
      norm_inv_sqrt_two_pi_complex, mul_pow, div_pow, one_pow, Real.sq_sqrt h2pi.le, one_div]
  rw [hterm]
  refine ⟨hsum.mul_left _, ?_, ?_⟩
  · rw [tsum_mul_left]
    calc 1 * ‖f‖ ^ 2 = (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ‖f‖ ^ 2) := by
          field_simp [h2pi.ne']
      _ ≤ (2 * Real.pi)⁻¹ * ∑' n : ℤ, ‖⟪Fourier.expIccPiLp (n : ℝ), f⟫_ℂ‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
  · rw [tsum_mul_left]
    calc (2 * Real.pi)⁻¹ * ∑' n : ℤ, ‖⟪Fourier.expIccPiLp (n : ℝ), f⟫_ℂ‖ ^ 2
        ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hupp (by positivity)
      _ = 1 * ‖f‖ ^ 2 := by field_simp [h2pi.ne']

end ExpSystem1D

/-! ### 3. The Cube $[-\pi, \pi]^d$, `expSystem`, and Multiplier Helpers -/

section CubeAndExpSystem

/-- The $d$-dimensional closed cube $[-\pi, \pi]^d \subseteq \mathbb{R}^d$ modeled on
`Fin d → ℝ` (with the $\ell^\infty$ norm). -/
def cubePi (d : ℕ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi

/-- Definitional equation for `cubePi`. -/
theorem cubePi_def (d : ℕ) :
    cubePi d = Set.univ.pi fun _ : Fin d ↦ Set.Icc (-Real.pi) Real.pi := by rfl

/-- Coordinatewise membership characterization of `cubePi d`. -/
@[simp, grind =]
theorem mem_cubePi {d : ℕ} {x : Fin d → ℝ} :
    x ∈ cubePi d ↔ ∀ j : Fin d, x j ∈ Set.Icc (-Real.pi) Real.pi := by
  simp only [cubePi_def, Set.mem_univ_pi]

/-- Compactness of `cubePi d`. -/
theorem isCompact_cubePi (d : ℕ) : IsCompact (cubePi d) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Measurability of `cubePi d`. -/
theorem measurableSet_cubePi (d : ℕ) : MeasurableSet (cubePi d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- The Lebesgue volume of `cubePi d` equals `(2π) ^ d`. -/
theorem volume_cubePi (d : ℕ) :
    volume (cubePi d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  rw [cubePi_def, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, show Real.pi - -Real.pi = 2 * Real.pi by ring, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow h2pi]

/-- Lebesgue measure restricted to `cubePi d` is finite. -/
instance isFiniteMeasure_restrict_cubePi (d : ℕ) :
    IsFiniteMeasure ((volume : Measure (Fin d → ℝ)).restrict (cubePi d)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_cubePi]; exact ENNReal.ofReal_lt_top⟩

/-- Product factorization of Lebesgue measure restricted to `cubePi d`. -/
theorem restrict_cubePi_eq_pi (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (cubePi d) =
      Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi) :=
  (Measure.pi_eq fun s hs ↦ by
    rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), cubePi_def, ← Set.pi_inter_distrib,
      MeasureTheory.volume_pi_pi]
    exact Finset.prod_congr rfl fun j _ ↦ (Measure.restrict_apply (hs j)).symm).symm

/-- Each coordinate of `v : Fin d → ℝ` is bounded in absolute value by the `ℓ^∞` norm `‖v‖`. -/
theorem abs_apply_le_norm {d : ℕ} (v : Fin d → ℝ) (j : Fin d) : |v j| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j

/-- Explicit `Finset.sup'` formula for the `ℓ^∞` norm on `Fin d → ℝ` when `1 ≤ d`. -/
theorem norm_pi_eq_sup'_abs {d : ℕ} (hd : 1 ≤ d) (v : Fin d → ℝ) :
    ‖v‖ = Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j : Fin d ↦ |v j|) := by
  set M := Finset.univ.sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun j : Fin d ↦ |v j|)
  have hM_nn : 0 ≤ M := (abs_nonneg (v ⟨0, hd⟩)).trans
    (Finset.le_sup' (fun j : Fin d ↦ |v j|) (Finset.mem_univ ⟨0, hd⟩))
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ abs_apply_le_norm v j)
  refine (pi_norm_le_iff_of_nonneg hM_nn).mpr fun j ↦ ?_
  rw [Real.norm_eq_abs]
  exact Finset.le_sup' (fun k : Fin d ↦ |v k|) (Finset.mem_univ j)

/-- Identity `a ^ (-(d : ℝ) / 2) = (√(a ^ d))⁻¹` for `0 ≤ a` and `d : ℕ`. -/
theorem rpow_neg_half_eq_inv_sqrt_pow {a : ℝ} (ha : 0 ≤ a) (d : ℕ) :
    a ^ (-(d : ℝ) / 2) = (√(a ^ d))⁻¹ := by
  rw [neg_div, Real.rpow_neg ha, Real.sqrt_eq_rpow, ← Real.rpow_natCast a d,
    ← Real.rpow_mul ha, mul_one_div]

private lemma norm_exp_I_sum_mul (d : ℕ) (x t : Fin d → ℝ) :
    ‖Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ))‖ = 1 := by
  have h : Complex.I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ) =
      ((∑ j : Fin d, x j * t j : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Square-integrability of `x ↦ (2π)^{-d/2} exp(i ∑_{j=1}^d x_j t_j)` on `cubePi d`. -/
theorem memLp_expSystemFun (d : ℕ) (t : Fin d → ℝ) :
    MemLp (fun x : Fin d → ℝ ↦ (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ))) 2
      ((volume : Measure (Fin d → ℝ)).restrict (cubePi d)) := by
  have hpos : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) := by positivity
  refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
    ((2 * Real.pi) ^ (-(d : ℝ) / 2)) (.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos, norm_exp_I_sum_mul, mul_one]

/-- The normalized $d$-dimensional complex exponential
`x ↦ (2π)^{-d/2} exp(i ∑_{j=1}^d x_j t_j)` as an element of `L²([-π, π]^d, ℂ)`. -/
def expSystem (d : ℕ) (t : Fin d → ℝ) :
    Lp ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict (cubePi d)) :=
  (memLp_expSystemFun d t).toLp _

/-- Definitional equation for `expSystem`. -/
theorem expSystem_def (d : ℕ) (t : Fin d → ℝ) :
    expSystem d t = (memLp_expSystemFun d t).toLp
      (fun x : Fin d → ℝ ↦ (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ))) := by rfl

/-- Almost-everywhere evaluation of `expSystem d t` on `cubePi d`. -/
theorem coeFn_expSystem (d : ℕ) (t : Fin d → ℝ) :
    (expSystem d t : (Fin d → ℝ) → ℂ) =ᵐ[(volume : Measure (Fin d → ℝ)).restrict (cubePi d)]
      fun x : Fin d → ℝ ↦ (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ)) :=
  (memLp_expSystemFun d t).coeFn_toLp

/-- Inner product of `expSystem d t` with `u ∈ L²([-π, π]^d, ℂ)` as an integral over `cubePi d`. -/
theorem inner_expSystem_eq_integral (d : ℕ) (t : Fin d → ℝ)
    (u : Lp ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict (cubePi d))) :
    ⟪expSystem d t, u⟫_ℂ =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x in cubePi d,
          Complex.exp (-Complex.I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ)) * u x := by
  rw [L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_expSystem d t] with x hx
  rw [hx, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (Complex.I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ)) =
      -Complex.I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ) := by
    simp [map_sum]
  rw [hconj]; ring

/-- Every `expSystem d t` has unit `L²([-π, π]^d)` norm. -/
@[simp]
theorem norm_expSystem (d : ℕ) (t : Fin d → ℝ) : ‖expSystem d t‖ = 1 := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpow : 0 < (2 * Real.pi) ^ d := pow_pos h2pi d
  have hsq : ‖expSystem d t‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_expSystem_eq_integral]
    have hint : (∫ x in cubePi d,
        Complex.exp (-Complex.I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ)) *
          (expSystem d t : (Fin d → ℝ) → ℂ) x) =
        ∫ _ in cubePi d, (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_expSystem d t] with x hx
      rw [hx, mul_left_comm, ← Complex.exp_add,
        show -Complex.I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ) +
          Complex.I * ∑ j : Fin d, (x j : ℂ) * (t j : ℂ) = 0 by ring,
        Complex.exp_zero, mul_one]
    rw [hint, setIntegral_const, Measure.real, volume_cubePi, ENNReal.toReal_ofReal hpow.le,
      Complex.real_smul, ← mul_assoc]
    have hre : (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ d : ℝ) : ℂ) * (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) = 1 := by
      rw [rpow_neg_half_eq_inv_sqrt_pow h2pi.le d]
      have hrt : 0 < √((2 * Real.pi) ^ d) := Real.sqrt_pos.mpr hpow
      norm_cast
      calc (√((2 * Real.pi) ^ d))⁻¹ * (2 * Real.pi) ^ d * (√((2 * Real.pi) ^ d))⁻¹
          = ((√((2 * Real.pi) ^ d))⁻¹ * (√((2 * Real.pi) ^ d))⁻¹) *
              (√((2 * Real.pi) ^ d) * √((2 * Real.pi) ^ d)) := by
            rw [Real.mul_self_sqrt hpow.le]; ring
        _ = 1 := by field_simp [hrt.ne']
    rw [hre]; simp
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (expSystem d t)])

/-- Square-integrability of `x ↦ (2π)^{-d/2} exp(∑ x_j v_j)` on `cubePi d`. -/
theorem memLp_unmodulatedExp (d : ℕ) (v : Fin d → ℝ) :
    MemLp (fun x : Fin d → ℝ ↦
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (∑ j : Fin d, x j * v j) : ℝ) : ℂ)) 2
      ((volume : Measure (Fin d → ℝ)).restrict (cubePi d)) := by
  let M : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (∑ j : Fin d, Real.pi * |v j|)
  refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) M ?_
  filter_upwards [ae_restrict_mem (measurableSet_cubePi d)] with x hx
  have hpos : 0 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (∑ j : Fin d, x j * v j) := by
    positivity
  rw [Complex.norm_real, Real.norm_of_nonneg hpos]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc x j * v j ≤ |x j * v j| := le_abs_self _
    _ = |x j| * |v j| := abs_mul _ _
    _ ≤ Real.pi * |v j| := mul_le_mul_of_nonneg_right (abs_le.mpr (mem_cubePi.mp hx j))
        (abs_nonneg _)

/-- Unmodulated real-exponential element `x ↦ (2π)^{-d/2} exp(∑ x_j v_j)` in
`L²([-π, π]^d, ℂ)`. -/
def unmodulatedExp (d : ℕ) (v : Fin d → ℝ) :
    Lp ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict (cubePi d)) :=
  (memLp_unmodulatedExp d v).toLp _

/-- Definitional equation for `unmodulatedExp`. -/
theorem unmodulatedExp_def (d : ℕ) (v : Fin d → ℝ) :
    unmodulatedExp d v = (memLp_unmodulatedExp d v).toLp
      (fun x : Fin d → ℝ ↦
        (((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (∑ j : Fin d, x j * v j) : ℝ) : ℂ)) := by rfl

/-- Almost-everywhere evaluation of `unmodulatedExp d v` on `cubePi d`. -/
theorem coeFn_unmodulatedExp (d : ℕ) (v : Fin d → ℝ) :
    (unmodulatedExp d v : (Fin d → ℝ) → ℂ) =ᵐ[(volume : Measure (Fin d → ℝ)).restrict (cubePi d)]
      fun x : Fin d → ℝ ↦
        (((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (∑ j : Fin d, x j * v j) : ℝ) : ℂ) :=
  (memLp_unmodulatedExp d v).coeFn_toLp

/-- No `ℕ`-indexed sequence of unmodulated real exponentials
`x ↦ (2π)^{-d/2} exp(∑ x_j t_{k,j})` on `[-π, π]^d` is a Bessel family in `L²([-π, π]^d, ℂ)` for
any bound `B : ℝ` (justifying that `h_k` in `main.tex` lines 153, 163, 187 carries `Complex.I`). -/
theorem not_isBesselFamily_unmodulatedExp (d : ℕ) (B : ℝ) (t : ℕ → Fin d → ℝ) :
    ¬ InnerProductSpace.IsBesselFamily ℂ (fun k : ℕ ↦ unmodulatedExp d (t k)) B := by
  intro hb
  let μ := (volume : Measure (Fin d → ℝ)).restrict (cubePi d)
  have h1_mem : MemLp (fun _ : Fin d → ℝ ↦ (1 : ℂ)) 2 μ :=
    MemLp.of_bound aestronglyMeasurable_const 1 (.of_forall fun _ ↦ by simp)
  let u : Lp ℂ 2 μ := h1_mem.toLp _
  have hsum : Summable (fun k : ℕ ↦ ‖⟪unmodulatedExp d (t k), u⟫_ℂ‖ ^ 2) := hb.summable u
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hpow : 0 < (2 * Real.pi) ^ d := pow_pos h2pi d
  have hlow : ∀ k : ℕ, (2 * Real.pi) ^ d ≤ ‖⟪unmodulatedExp d (t k), u⟫_ℂ‖ ^ 2 := fun k ↦ by
    let g : (Fin d → ℝ) → ℝ := fun x ↦ Real.exp (∑ j : Fin d, x j * t k j)
    have hg_cont : Continuous g := by fun_prop
    have hg_int : IntegrableOn g (cubePi d) volume :=
      hg_cont.continuousOn.integrableOn_compact (isCompact_cubePi d)
    have hinner_re : RCLike.re ⟪unmodulatedExp d (t k), u⟫_ℂ =
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ x in cubePi d, g x := by
      rw [L2.inner_def, ← integral_re (L2.integrable_inner (unmodulatedExp d (t k)) u)]
      have hae : (fun x ↦ RCLike.re
          ⟪(unmodulatedExp d (t k) : (Fin d → ℝ) → ℂ) x, (u : (Fin d → ℝ) → ℂ) x⟫_ℂ)
          =ᵐ[μ] fun x ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * g x := by
        filter_upwards [coeFn_unmodulatedExp d (t k), h1_mem.coeFn_toLp] with x hx hu
        rw [hx, hu, RCLike.inner_apply, Complex.conj_ofReal, one_mul]
        rfl
      rw [integral_congr_ae hae, integral_const_mul]
    have hneg_pre : Neg.neg ⁻¹' (cubePi d) = cubePi d := by
      ext x; simp only [mem_preimage, mem_cubePi, Pi.neg_apply, mem_Icc]
      exact forall_congr' fun j ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hneg_vol : MeasurePreserving (Neg.neg : (Fin d → ℝ) → (Fin d → ℝ)) volume volume := by
      refine ⟨measurable_neg, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
      rw [Measure.map_apply measurable_neg (MeasurableSet.univ_pi hs)]
      have hpre : (Neg.neg : (Fin d → ℝ) → (Fin d → ℝ)) ⁻¹' Set.univ.pi s =
          Set.univ.pi fun j ↦ Neg.neg ⁻¹' s j := by
        ext x; simp only [mem_preimage, mem_univ_pi, Pi.neg_apply]
      rw [hpre, MeasureTheory.volume_pi_pi]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
        (hs j).nullMeasurableSet
    have hsymm : ∫ x in cubePi d, g (-x) = ∫ x in cubePi d, g x := by
      have hmp := hneg_vol.setIntegral_preimage_emb
        (Homeomorph.neg (Fin d → ℝ)).measurableEmbedding g (cubePi d)
      rwa [hneg_pre] at hmp
    have hpair : ∀ x : Fin d → ℝ, 2 ≤ g x + g (-x) := fun x ↦ by
      have hexp1 := Real.add_one_le_exp (∑ j : Fin d, x j * t k j)
      have hexp2 := Real.add_one_le_exp (-(∑ j : Fin d, x j * t k j))
      have hgn : g (-x) = Real.exp (-(∑ j : Fin d, x j * t k j)) := by
        simp only [g, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      rw [hgn]; linarith
    have hint_ge : (2 * Real.pi) ^ d ≤ ∫ x in cubePi d, g x := by
      have hg_neg_int : IntegrableOn (fun x ↦ g (-x)) (cubePi d) volume :=
        (hg_cont.comp continuous_neg).continuousOn.integrableOn_compact (isCompact_cubePi d)
      have h2_int : IntegrableOn (fun _ : Fin d → ℝ ↦ (2 : ℝ)) (cubePi d) volume :=
        integrableOn_const (by rw [volume_cubePi]; exact ENNReal.ofReal_ne_top)
      have hle : ∫ x in cubePi d, (2 : ℝ) ≤ ∫ x in cubePi d, (g x + g (-x)) :=
        setIntegral_mono h2_int (hg_int.add hg_neg_int) hpair
      rw [setIntegral_const, Measure.real, volume_cubePi, ENNReal.toReal_ofReal hpow.le,
        smul_eq_mul, integral_add hg_int hg_neg_int, hsymm] at hle
      linarith
    have hprod_ge : √((2 * Real.pi) ^ d) ≤
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ x in cubePi d, g x := by
      rw [rpow_neg_half_eq_inv_sqrt_pow h2pi.le d]
      have hrt : 0 < √((2 * Real.pi) ^ d) := Real.sqrt_pos.mpr hpow
      have hId : √((2 * Real.pi) ^ d) = (√((2 * Real.pi) ^ d))⁻¹ * (2 * Real.pi) ^ d := by
        rw [inv_mul_eq_div, eq_div_iff hrt.ne', Real.mul_self_sqrt hpow.le]
      exact hId.trans_le (mul_le_mul_of_nonneg_left hint_ge (by positivity))
    have hnorm_ge : √((2 * Real.pi) ^ d) ≤ ‖⟪unmodulatedExp d (t k), u⟫_ℂ‖ :=
      (hprod_ge.trans_eq hinner_re.symm).trans (RCLike.re_le_norm _)
    calc (2 * Real.pi) ^ d = (√((2 * Real.pi) ^ d)) ^ 2 := (Real.sq_sqrt hpow.le).symm
      _ ≤ ‖⟪unmodulatedExp d (t k), u⟫_ℂ‖ ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm_ge 2
  have ht0 := hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht0 ((2 * Real.pi) ^ d) hpow
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (sq_nonneg ‖⟪unmodulatedExp d (t N), u⟫_ℂ‖)] at hlt
  linarith [hlow N]

private lemma memLp_mulBoundedCubePi {d : ℕ} (φ : (Fin d → ℝ) → ℂ) (M : ℝ)
    (hφ_cont : Continuous φ) (_hM : 0 ≤ M) (hφ_le : ∀ x ∈ cubePi d, ‖φ x‖ ≤ M)
    (g : Lp ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict (cubePi d))) :
    MemLp (fun x ↦ φ x * (g : (Fin d → ℝ) → ℂ) x) 2
      ((volume : Measure (Fin d → ℝ)).restrict (cubePi d)) := by
  let μ := (volume : Measure (Fin d → ℝ)).restrict (cubePi d)
  have hasm : AEStronglyMeasurable (fun x ↦ φ x * (g : (Fin d → ℝ) → ℂ) x) μ :=
    hφ_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  refine (memLp_two_iff_integrable_sq_norm hasm).mpr ?_
  refine ((Lp.memLp g).norm.integrable_sq.const_mul (M ^ 2)).mono'
    ((continuous_pow 2).comp_aestronglyMeasurable hasm.norm) ?_
  filter_upwards [ae_restrict_mem (measurableSet_cubePi d)] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hφ_le x hx) 2) (sq_nonneg _)

/-- Pointwise multiplication on `L²([-π, π]^d, ℂ)` by a continuous function `φ` bounded by `M`
on `cubePi d`. -/
def mulBoundedCubePi {d : ℕ} (φ : (Fin d → ℝ) → ℂ) (M : ℝ)
    (hφ_cont : Continuous φ) (hM : 0 ≤ M) (hφ_le : ∀ x ∈ cubePi d, ‖φ x‖ ≤ M)
    (g : Lp ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict (cubePi d))) :
    Lp ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict (cubePi d)) :=
  (memLp_mulBoundedCubePi φ M hφ_cont hM hφ_le g).toLp (fun x ↦ φ x * g x)

/-- Almost-everywhere evaluation of `mulBoundedCubePi`. -/
theorem coeFn_mulBoundedCubePi {d : ℕ} (φ : (Fin d → ℝ) → ℂ) (M : ℝ)
    (hφ_cont : Continuous φ) (hM : 0 ≤ M) (hφ_le : ∀ x ∈ cubePi d, ‖φ x‖ ≤ M)
    (g : Lp ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict (cubePi d))) :
    (mulBoundedCubePi φ M hφ_cont hM hφ_le g : (Fin d → ℝ) → ℂ) =ᵐ[
      (volume : Measure (Fin d → ℝ)).restrict (cubePi d)]
      fun x ↦ φ x * g x :=
  (memLp_mulBoundedCubePi φ M hφ_cont hM hφ_le g).coeFn_toLp

/-- Operator-norm-type bound `‖mulBoundedCubePi φ M ... g‖ ≤ M * ‖g‖` on `L²([-π, π]^d, ℂ)`. -/
theorem norm_mulBoundedCubePi_le {d : ℕ} (φ : (Fin d → ℝ) → ℂ) (M : ℝ)
    (hφ_cont : Continuous φ) (hM : 0 ≤ M) (hφ_le : ∀ x ∈ cubePi d, ‖φ x‖ ≤ M)
    (g : Lp ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict (cubePi d))) :
    ‖mulBoundedCubePi φ M hφ_cont hM hφ_le g‖ ≤ M * ‖g‖ := by
  let μ := (volume : Measure (Fin d → ℝ)).restrict (cubePi d)
  set h := mulBoundedCubePi φ M hφ_cont hM hφ_le g
  have hsq : ‖h‖ ^ 2 ≤ (M * ‖g‖) ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) h, mul_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ) g,
      L2.inner_def, L2.inner_def, ← integral_re (L2.integrable_inner h h),
      ← integral_re (L2.integrable_inner g g), ← integral_const_mul]
    refine integral_mono_ae (L2.integrable_inner h h).re
      ((L2.integrable_inner g g).re.const_mul (M ^ 2)) ?_
    filter_upwards [coeFn_mulBoundedCubePi φ M hφ_cont hM hφ_le g,
      ae_restrict_mem (measurableSet_cubePi d)] with x hx hmem
    rw [inner_self_eq_norm_sq (𝕜 := ℂ), inner_self_eq_norm_sq (𝕜 := ℂ), hx, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hφ_le x hmem) 2)
      (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg h) (mul_nonneg hM (norm_nonneg g))).mp hsq

/-- Uniform a.e. bound `‖g x‖ ≤ C` on `cubePi d` yields `‖g‖ ≤ C * (√(2π)) ^ d` in
`L²([-π, π]^d, ℂ)`. -/
theorem norm_lp_cubePi_le_of_ae_bound {d : ℕ}
    {g : Lp ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict (cubePi d))} {C : ℝ}
    (hC : 0 ≤ C)
    (hg : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)).restrict (cubePi d),
      ‖(g : (Fin d → ℝ) → ℂ) x‖ ≤ C) :
    ‖g‖ ≤ C * (√(2 * Real.pi)) ^ d := by
  let μ := (volume : Measure (Fin d → ℝ)).restrict (cubePi d)
  have h2pi : 0 ≤ 2 * Real.pi := by positivity
  have hsq : ‖g‖ ^ 2 ≤ (C * (√(2 * Real.pi)) ^ d) ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) g, L2.inner_def,
      ← integral_re (L2.integrable_inner g g)]
    have hconst : Integrable (fun _ : Fin d → ℝ ↦ C ^ 2) μ := integrable_const (C ^ 2)
    have hle := integral_mono_ae (L2.integrable_inner g g).re hconst <| by
      filter_upwards [hg] with x hx
      rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, volume_cubePi,
      ENNReal.toReal_ofReal (pow_nonneg h2pi d), smul_eq_mul] at hle
    have hpow_eq : (2 * Real.pi) ^ d * C ^ 2 = (C * (√(2 * Real.pi)) ^ d) ^ 2 := by
      calc (2 * Real.pi) ^ d * C ^ 2 = ((√(2 * Real.pi)) ^ 2) ^ d * C ^ 2 := by
            rw [Real.sq_sqrt h2pi]
        _ = (C * (√(2 * Real.pi)) ^ d) ^ 2 := by ring
    exact hle.trans_eq hpow_eq
  exact (sq_le_sq₀ (norm_nonneg g) (by positivity)).mp hsq

/-- Pointwise a.e. evaluation of a finite sum `∑ k ∈ s, g k` in `L²([-π, π]^d, ℂ)`. -/
theorem coeFn_finset_sum_cubePi {ι : Type*} {d : ℕ} (s : Finset ι)
    (g : ι → Lp ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict (cubePi d))) :
    ((∑ k ∈ s, g k : Lp ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict (cubePi d))) :
      (Fin d → ℝ) → ℂ) =ᵐ[(volume : Measure (Fin d → ℝ)).restrict (cubePi d)]
      fun x ↦ ∑ k ∈ s, (g k : (Fin d → ℝ) → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 ((volume : Measure (Fin d → ℝ)).restrict (cubePi d))]
      with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ k ∈ s, g k), ih] with x hx hsum
    rw [hx, Pi.add_apply, hsum]

/-- Finite-sum synthesis upper bound `‖∑ k ∈ s, c k • v k‖ ≤ B * √(∑ k ∈ s, ‖c k‖ ^ 2)` for any
`B ^ 2`-Bessel family (`0 ≤ B`). -/
theorem finset_synthesis_bound_of_isBesselFamily {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} {B : ℝ} (hB : 0 ≤ B)
    (hv : InnerProductSpace.IsBesselFamily ℂ v (B ^ 2)) (s : Finset ι) (c : ι → ℂ) :
    ‖∑ k ∈ s, c k • v k‖ ≤ B * √(∑ k ∈ s, ‖c k‖ ^ 2) := by
  set u : H := ∑ k ∈ s, c k • v k
  by_cases hu : ‖u‖ = 0
  · rw [hu]; positivity
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
  have hsum_in : ∑ k ∈ s, ‖⟪v k, u⟫_ℂ‖ ^ 2 ≤ B ^ 2 * ‖u‖ ^ 2 :=
    ((hv.summable u).sum_le_tsum s fun _ _ ↦ sq_nonneg _).trans (hv.tsum_le u)
  have hcs : ‖u‖ ^ 2 ≤ √(∑ k ∈ s, ‖c k‖ ^ 2) * √(∑ k ∈ s, ‖⟪v k, u⟫_ℂ‖ ^ 2) := by
    have h1 : ‖u‖ ^ 2 ≤ ∑ k ∈ s, ‖c k‖ * ‖⟪v k, u⟫_ℂ‖ := by
      calc ‖u‖ ^ 2 = RCLike.re ⟪u, u⟫_ℂ := (inner_self_eq_norm_sq (𝕜 := ℂ) u).symm
        _ ≤ ‖∑ k ∈ s, starRingEnd ℂ (c k) * ⟪v k, u⟫_ℂ‖ := by
            simpa only [u, sum_inner, inner_smul_left] using RCLike.re_le_norm ⟪u, u⟫_ℂ
        _ ≤ ∑ k ∈ s, ‖c k‖ * ‖⟪v k, u⟫_ℂ‖ := by
            simpa only [norm_mul, RCLike.norm_conj] using
              norm_sum_le s (fun k ↦ starRingEnd ℂ (c k) * ⟪v k, u⟫_ℂ)
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun k ↦ ‖c k‖) (fun k ↦ ‖⟪v k, u⟫_ℂ‖)
    have hsq := (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans h2
    rw [← Real.sqrt_sq (sq_nonneg ‖u‖), ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.sqrt_le_sqrt hsq
  have hrt_in : √(∑ k ∈ s, ‖⟪v k, u⟫_ℂ‖ ^ 2) ≤ B * ‖u‖ := by
    calc √(∑ k ∈ s, ‖⟪v k, u⟫_ℂ‖ ^ 2) ≤ √(B ^ 2 * ‖u‖ ^ 2) := Real.sqrt_le_sqrt hsum_in
      _ = B * ‖u‖ := by rw [← mul_pow, Real.sqrt_sq (mul_nonneg hB (norm_nonneg u))]
  have hmul : ‖u‖ * ‖u‖ ≤ ‖u‖ * (B * √(∑ k ∈ s, ‖c k‖ ^ 2)) := by
    calc ‖u‖ * ‖u‖ = ‖u‖ ^ 2 := (sq ‖u‖).symm
      _ ≤ √(∑ k ∈ s, ‖c k‖ ^ 2) * (B * ‖u‖) :=
          hcs.trans (mul_le_mul_of_nonneg_left hrt_in (Real.sqrt_nonneg _))
      _ = ‖u‖ * (B * √(∑ k ∈ s, ‖c k‖ ^ 2)) := by ring
  exact le_of_mul_le_mul_left hmul hu_pos

end CubeAndExpSystem

end Papers.arxiv_1009_2045
