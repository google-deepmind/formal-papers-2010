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

public import Papers.arxiv_1009_2043.Section6a

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 6 (Part 2): Sun–Zhou Theorem 6.2 and Kadec's 1/4 Theorem

Formalizes Sun–Zhou's Theorem 6.2 (`\label{sunzhou}`) and the 1D Kadec `1/4` recovery
(`main.tex:725, 739, 850`) from Section 6 (`\label{S:5}`, lines 725–739) of Benjamin Aaron Bailey,
*Sampling and Recovery of Multidimensional Bandlimited Functions via Frames*, `arXiv:1009.2043`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-1009.2043».sunZhou_rieszBasis` (**Theorem 6.2**, `\label{sunzhou}`,
  `main.tex:731–737` with unit-norm prefactor `(2π)^{-d/2}`).
* `Papers.«arxiv-1009.2043».sunZhou_rieszBasis_literal_prefactor` and
  `Papers.«arxiv-1009.2043».not_isRieszBasis_sunZhou_literal_bounds_finOne`: scaled version for
  the printed `(2π)^{-d}` prefactor and explicit 1D counterexample to the unscaled bounds.
* `Papers.«arxiv-1009.2043».sunZhou_bound_lt_one_finOne`, `Papers.«arxiv-1009.2043».exp1DLp`,
  `Papers.«arxiv-1009.2043».exp1DHilbertBasis`, `Papers.«arxiv-1009.2043».kadec_quarter_preframe`,
  and `Papers.«arxiv-1009.2043».kadec_quarter_rieszBasis`: recovery of Kadec's `1/4` theorem in
  one dimension (`main.tex:725, 739, 850`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_1009_2043

/-! ### 1. Tensorized Kadec Expansion and Sun–Zhou Theorem 6.2 (`\label{sunzhou}`) -/

section SunZhouTheorem

private abbrev KadecMode1D : Type := Unit ⊕ ℕ ⊕ ℕ

private instance : Zero KadecMode1D := ⟨Sum.inl ()⟩

private noncomputable def kadecModeCoeff (δ : ℝ) : KadecMode1D → ℂ
  | Sum.inl () => (Real.sinc (Real.pi * δ) : ℂ)
  | Sum.inr (Sum.inl m) =>
      (((-1 : ℝ) ^ (m + 2) * (2 * δ * Real.sin (Real.pi * δ)) /
        (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2)) : ℝ) : ℂ)
  | Sum.inr (Sum.inr m) =>
      Complex.I * (((-1 : ℝ) ^ m * (2 * δ * Real.cos (Real.pi * δ)) /
        (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - δ ^ 2)) : ℝ) : ℂ)

private noncomputable def kadecModeFun : KadecMode1D → ℝ → ℂ
  | Sum.inl () => fun _ ↦ 1
  | Sum.inr (Sum.inl m) => fun x ↦ (Real.cos (((m + 1 : ℕ) : ℝ) * x) : ℂ)
  | Sum.inr (Sum.inr m) => fun x ↦ (Real.sin (((m : ℝ) + 1 / 2) * x) : ℂ)

private noncomputable def kadecModeBound (L : ℝ) : KadecMode1D → ℝ
  | Sum.inl () => 1
  | Sum.inr (Sum.inl m) =>
      2 * L * Real.sin (Real.pi * L) / (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - L ^ 2))
  | Sum.inr (Sum.inr m) =>
      2 * L * Real.cos (Real.pi * L) / (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - L ^ 2))

private lemma norm_kadecModeFun_le_one (q : KadecMode1D) (x : ℝ) :
    ‖kadecModeFun q x‖ ≤ 1 := by
  rcases q with ⟨⟩ | (m | m)
  · simp [kadecModeFun]
  · simp only [kadecModeFun, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  · simp only [kadecModeFun, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _

private lemma continuous_kadecModeFun (q : KadecMode1D) : Continuous (kadecModeFun q) := by
  rcases q with ⟨⟩ | (m | m) <;> unfold kadecModeFun <;> fun_prop

private lemma kadecModeBound_nonneg {L : ℝ} (hL₀ : 0 < L) (hL₁ : L < 1 / 4) (q : KadecMode1D) :
    0 ≤ kadecModeBound L q := by
  have hpiL_lt : Real.pi * L < Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * L) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos (Real.pi * L) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], hpiL_lt.le⟩
  rcases q with ⟨⟩ | (m | m)
  · exact zero_le_one
  · dsimp only [kadecModeBound]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hden_pos : 0 < ((m + 1 : ℕ) : ℝ) ^ 2 - L ^ 2 := by nlinarith
    positivity
  · dsimp only [kadecModeBound]
    have hm0 : (1 / 4 : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
      have hge : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hden_pos : 0 < ((m : ℝ) + 1 / 2) ^ 2 - L ^ 2 := by nlinarith
    positivity

private lemma mul_cos_le_mul_cos_of_le {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hle : u₁ ≤ u₂)
    (hu₂ : u₂ ≤ Real.pi / 4) : u₁ * Real.cos u₁ ≤ u₂ * Real.cos u₂ := by
  have hcont : ContinuousOn (fun u : ℝ ↦ u * Real.cos u) (Set.Icc u₁ u₂) := by fun_prop
  have hdiff : DifferentiableOn ℝ (fun u : ℝ ↦ u * Real.cos u) (interior (Set.Icc u₁ u₂)) := by
    fun_prop
  refine monotoneOn_of_deriv_nonneg (convex_Icc u₁ u₂) hcont hdiff (fun u hu ↦ ?_)
    ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have hu_mem : u ∈ Set.Icc u₁ u₂ := interior_subset hu
  have hd : HasDerivAt (fun t : ℝ ↦ t * Real.cos t) (1 * Real.cos u - u * Real.sin u) u :=
    ((hasDerivAt_id u).fun_mul (Real.hasDerivAt_cos u)).congr_deriv (by dsimp only [id]; ring)
  rw [hd.deriv]
  have hu_nn : 0 ≤ u := hu₁.trans hu_mem.1
  have hu_pi4 : u ≤ Real.pi / 4 := hu_mem.2.trans hu₂
  have hu_le1 : u ≤ 1 := by linarith [Real.pi_lt_four]
  have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos u :=
    Real.strictAntiOn_cos.antitoneOn ⟨hu_nn, by nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩ hu_pi4
  have hsin_le : Real.sin u ≤ Real.sin (Real.pi / 4) :=
    Real.strictMonoOn_sin.monotoneOn
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ hu_pi4
  have hsin_nn : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu_nn (by nlinarith [Real.pi_pos])
  rw [Real.cos_pi_div_four] at hcos_ge
  rw [Real.sin_pi_div_four] at hsin_le
  nlinarith

private lemma norm_kadecModeCoeff_le {L δ : ℝ} (hL₀ : 0 < L) (hL₁ : L < 1 / 4)
    (hδ : |δ| ≤ L) (q : KadecMode1D) :
    ‖kadecModeCoeff δ q‖ ≤ kadecModeBound L q := by
  have hpi_abs_le : Real.pi * |δ| ≤ Real.pi := by nlinarith [Real.pi_pos, hδ, hL₁]
  rcases q with ⟨⟩ | (m | m)
  · simp only [kadecModeCoeff, kadecModeBound, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sinc_le_one (Real.pi * δ)
  · dsimp only [kadecModeCoeff, kadecModeBound]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      nlinarith
    have hδ_sq : δ ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg δ) hδ 2
    have hden_L : 0 < ((m + 1 : ℕ) : ℝ) ^ 2 - L ^ 2 := by nlinarith
    have hden_δ : 0 < ((m + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2 := by nlinarith
    rw [abs_of_pos (mul_pos Real.pi_pos hden_δ)]
    have hsin_eq : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
      rcases le_total 0 δ with h0 | h0
      · have hle : Real.pi * δ ≤ Real.pi := by simpa [abs_of_nonneg h0] using hpi_abs_le
        rw [abs_of_nonneg h0, abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hle)]
      · have hle : Real.pi * (-δ) ≤ Real.pi := by simpa [abs_of_nonpos h0] using hpi_abs_le
        rw [abs_of_nonpos h0, show Real.pi * δ = -(Real.pi * (-δ)) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) hle)]
    have hsin_L_nn : 0 ≤ Real.sin (Real.pi * L) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, hL₁])
    have hsin_le : Real.sin (Real.pi * |δ|) ≤ Real.sin (Real.pi * L) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by nlinarith [Real.pi_pos, abs_nonneg δ], by nlinarith [Real.pi_pos, hδ, hL₁]⟩
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, hL₁]⟩
        (mul_le_mul_of_nonneg_left hδ Real.pi_pos.le)
    have hnum_le : 2 * (|δ| * |Real.sin (Real.pi * δ)|) ≤ 2 * L * Real.sin (Real.pi * L) := by
      rw [hsin_eq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      exact mul_le_mul hδ hsin_le
        (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (abs_nonneg δ)) hpi_abs_le)
        hL₀.le
    have hc_nn : 0 ≤ 2 * L * Real.sin (Real.pi * L) := mul_nonneg (by positivity) hsin_L_nn
    exact div_le_div₀ hc_nn hnum_le (mul_pos Real.pi_pos hden_L)
      (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
  · dsimp only [kadecModeCoeff, kadecModeBound]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_mul, abs_of_pos two_pos,
      mul_assoc]
    have hm0 : (1 / 4 : ℝ) ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
      have hge : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have hδ_sq : δ ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs δ]; exact pow_le_pow_left₀ (abs_nonneg δ) hδ 2
    have hden_L : 0 < ((m : ℝ) + 1 / 2) ^ 2 - L ^ 2 := by nlinarith
    have hden_δ : 0 < ((m : ℝ) + 1 / 2) ^ 2 - δ ^ 2 := by nlinarith
    rw [abs_of_pos (mul_pos Real.pi_pos hden_δ)]
    have hcos_L_nn : 0 ≤ Real.cos (Real.pi * L) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, hL₁]⟩
    have hcos_eq : |Real.cos (Real.pi * δ)| = Real.cos (Real.pi * |δ|) := by
      have h1 : Real.cos (Real.pi * δ) = Real.cos (Real.pi * |δ|) := by
        rw [← Real.cos_abs (Real.pi * δ), abs_mul, abs_of_pos Real.pi_pos]
      rw [h1]
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos, abs_nonneg δ], by nlinarith [Real.pi_pos, hδ, hL₁]⟩)
    have hprod_le := mul_cos_le_mul_cos_of_le (mul_nonneg Real.pi_pos.le (abs_nonneg δ))
      (mul_le_mul_of_nonneg_left hδ Real.pi_pos.le)
      (by nlinarith [Real.pi_pos, hL₁])
    have hnum_le : 2 * (|δ| * |Real.cos (Real.pi * δ)|) ≤ 2 * L * Real.cos (Real.pi * L) := by
      rw [hcos_eq]
      have hpi_pos := Real.pi_pos
      have hmul_inv := mul_le_mul_of_nonneg_left hprod_le (inv_nonneg.mpr hpi_pos.le)
      have h1 : Real.pi⁻¹ * (Real.pi * |δ| * Real.cos (Real.pi * |δ|)) =
          |δ| * Real.cos (Real.pi * |δ|) := by field_simp [hpi_pos.ne']
      have h2 : Real.pi⁻¹ * (Real.pi * L * Real.cos (Real.pi * L)) =
          L * Real.cos (Real.pi * L) := by field_simp [hpi_pos.ne']
      linarith
    have hc_nn : 0 ≤ 2 * L * Real.cos (Real.pi * L) := mul_nonneg (by positivity) hcos_L_nn
    exact div_le_div₀ hc_nn hnum_le (mul_pos Real.pi_pos hden_L)
      (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)

private lemma hasSum_sum_type {α β E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] (f : α ⊕ β → E) {a b : E}
    (ha : HasSum (f ∘ Sum.inl) a) (hb : HasSum (f ∘ Sum.inr) b) :
    HasSum f (a + b) := by
  let f₁ : α ⊕ β → E := Sum.elim (f ∘ Sum.inl) 0
  let f₂ : α ⊕ β → E := Sum.elim 0 (f ∘ Sum.inr)
  have hf₁ : HasSum f₁ a := by
    refine (Function.Injective.hasSum_iff Sum.inl_injective ?_).mp ha
    rintro (x | y) hnot
    · exact absurd ⟨x, rfl⟩ hnot
    · rfl
  have hf₂ : HasSum f₂ b := by
    refine (Function.Injective.hasSum_iff Sum.inr_injective ?_).mp hb
    rintro (x | y) hnot
    · rfl
    · exact absurd ⟨y, rfl⟩ hnot
  refine (hf₁.add hf₂).congr_fun fun q ↦ ?_
  rcases q with x | y <;> simp [f₁, f₂]

private lemma hasSum_kadecMode1D {δ x : ℝ} (hδ : |δ| < 1 / 2)
    (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    HasSum (fun q : KadecMode1D ↦ kadecModeCoeff δ q * kadecModeFun q x)
      (Complex.exp ((δ * x : ℂ) * Complex.I)) := by
  let F : KadecMode1D → ℂ := fun q ↦ kadecModeCoeff δ q * kadecModeFun q x
  have h1 : HasSum (F ∘ Sum.inl) (Real.sinc (Real.pi * δ) : ℂ) := by
    simp [F, Function.comp_def, kadecModeCoeff, kadecModeFun]
  have h2 := hasSum_kadec_cos (hδ.trans (by norm_num)) hx
  have h3 := hasSum_kadec_sin hδ hx
  have h23 := hasSum_sum_type (F ∘ Sum.inr)
    (by
      refine h2.congr_fun fun m ↦ ?_
      dsimp only [F, Function.comp_def, kadecModeCoeff, kadecModeFun]
      push_cast; rfl)
    (by
      refine h3.congr_fun fun m ↦ ?_
      dsimp only [F, Function.comp_def, kadecModeCoeff, kadecModeFun]
      simp only [Complex.ofReal_mul]; ring)
  have htot := hasSum_sum_type F h1 h23
  have heq : (Real.sinc (Real.pi * δ) : ℂ) +
      (((Real.cos (δ * x) - Real.sinc (Real.pi * δ) : ℝ) : ℂ) +
        Complex.I * (Real.sin (δ * x) : ℂ)) =
      Complex.exp ((δ * x : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, show ((δ : ℂ) * (x : ℂ)) = ((δ * x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_sub]
    ring
  rwa [heq] at htot

private lemma hasSum_kadecModeBound {L : ℝ} (hL₀ : 0 < L) (hL₁ : L < 1 / 4) :
    HasSum (kadecModeBound L)
      (1 - Real.cos (Real.pi * L) + Real.sin (Real.pi * L) + Real.sinc (Real.pi * L)) := by
  have h1 : HasSum (kadecModeBound L ∘ Sum.inl) 1 := by
    simp [Function.comp_def, kadecModeBound]
  have h2 := hasSum_kadec_cos_abs hL₀ (hL₁.trans (by norm_num))
  have h3 := hasSum_kadec_sin_abs hL₀ (hL₁.trans (by norm_num))
  have h23 := hasSum_sum_type (kadecModeBound L ∘ Sum.inr) h2 h3
  have htot := hasSum_sum_type (kadecModeBound L) h1 h23
  have heq : 1 + (Real.sinc (Real.pi * L) - Real.cos (Real.pi * L) + Real.sin (Real.pi * L)) =
      1 - Real.cos (Real.pi * L) + Real.sin (Real.pi * L) + Real.sinc (Real.pi * L) := by ring
  rwa [heq] at htot

private lemma hasSum_fin_prod_kadec :
    ∀ (d : ℕ) (f : Fin d → KadecMode1D → ℂ) (S : Fin d → ℂ) (B : Fin d → KadecMode1D → ℝ),
      (∀ l q, 0 ≤ B l q) →
      (∀ l q, ‖f l q‖ ≤ B l q) →
      (∀ l, Summable (B l)) →
      (∀ l, HasSum (f l) (S l)) →
      HasSum (fun τ : Fin d → KadecMode1D ↦ ∏ l : Fin d, f l (τ l)) (∏ l : Fin d, S l) := by
  intro d
  induction d with
  | zero =>
      intro f S _ _ _ _ _
      simp
  | succ d ih =>
      intro f S B hB_nn hle hB_sum hf_sum
      have hB_prod_sum :
          ∀ (n : ℕ) (G : Fin n → KadecMode1D → ℝ),
            (∀ l q, 0 ≤ G l q) → (∀ l, Summable (G l)) →
            Summable (fun τ : Fin n → KadecMode1D ↦ ∏ l : Fin n, G l (τ l)) := by
        intro n
        induction n with
        | zero => intro _ _ _; exact Summable.of_finite
        | succ n ihn =>
            intro G hG_nn hG_s
            have hs0 := hG_s 0
            have hs' := ihn (fun i ↦ G i.succ) (fun i q ↦ hG_nn i.succ q) (fun i ↦ hG_s i.succ)
            have hmul := hs0.mul_of_nonneg hs' (hG_nn 0)
              (fun τ' ↦ Finset.prod_nonneg fun i _ ↦ hG_nn i.succ (τ' i))
            let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ KadecMode1D)
            rw [← e.summable_iff]
            refine hmul.congr fun ⟨q0, τ'⟩ ↦ ?_
            dsimp only [Function.comp_def, e]
            rw [Fin.prod_univ_succ]; rfl
      have hs0 : HasSum (f 0) (S 0) := hf_sum 0
      have hs' : HasSum (fun τ' : Fin d → KadecMode1D ↦ ∏ i : Fin d, f i.succ (τ' i))
          (∏ i : Fin d, S i.succ) :=
        ih (fun i ↦ f i.succ) (fun i ↦ S i.succ) (fun i ↦ B i.succ)
          (fun i q ↦ hB_nn i.succ q) (fun i q ↦ hle i.succ q)
          (fun i ↦ hB_sum i.succ) (fun i ↦ hf_sum i.succ)
      have hn0 : Summable fun q : KadecMode1D ↦ ‖f 0 q‖ :=
        (hB_sum 0).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hle 0)
      have hn' : Summable fun τ' : Fin d → KadecMode1D ↦ ‖∏ i : Fin d, f i.succ (τ' i)‖ := by
        refine (hB_prod_sum d (fun i ↦ B i.succ) (fun i q ↦ hB_nn i.succ q)
          (fun i ↦ hB_sum i.succ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun τ' ↦ ?_
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hle i.succ (τ' i)
      have hprod := hs0.mul hs'
        ((hn0.mul_of_nonneg hn' (fun _ ↦ norm_nonneg _)
          (fun _ ↦ norm_nonneg _)).of_norm_bounded fun _ ↦ (norm_mul _ _).le)
      rw [Fin.prod_univ_succ]
      let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ KadecMode1D)
      rw [← e.hasSum_iff]
      refine hprod.congr_fun fun ⟨q0, τ'⟩ ↦ ?_
      dsimp only [Function.comp_def, e]
      rw [Fin.prod_univ_succ]; rfl

private lemma hasSum_fin_prod_kadecModeBound {d : ℕ} {L : ℝ} (hL₀ : 0 < L) (hL₁ : L < 1 / 4) :
    HasSum (fun τ : Fin d → KadecMode1D ↦ ∏ l : Fin d, kadecModeBound L (τ l))
      ((1 - Real.cos (Real.pi * L) + Real.sin (Real.pi * L) + Real.sinc (Real.pi * L)) ^ d) := by
  let S₁ : ℝ := 1 - Real.cos (Real.pi * L) + Real.sin (Real.pi * L) + Real.sinc (Real.pi * L)
  have hs1 := hasSum_kadecModeBound hL₀ hL₁
  have hc := hasSum_fin_prod_kadec d
    (fun _ q ↦ (kadecModeBound L q : ℂ))
    (fun _ ↦ (S₁ : ℂ))
    (fun _ q ↦ kadecModeBound L q)
    (fun _ q ↦ kadecModeBound_nonneg hL₀ hL₁ q)
    (fun _ q ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (kadecModeBound_nonneg hL₀ hL₁ q)])
    (fun _ ↦ hs1.summable)
    (fun _ ↦ Complex.ofRealCLM.hasSum hs1)
  have hprod_c : (∏ _l : Fin d, (S₁ : ℂ)) = ((S₁ ^ d : ℝ) : ℂ) := by simp
  rw [hprod_c] at hc
  have hre := Complex.reCLM.hasSum hc
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun τ ↦ ?_
  have hp : (∏ l : Fin d, (kadecModeBound L (τ l) : ℂ)) =
      ((∏ l : Fin d, kadecModeBound L (τ l) : ℝ) : ℂ) := by push_cast; rfl
  rw [hp, Complex.ofReal_re]

private lemma hasSum_subtype_ne_zero_kadec {α E : Type*} [Zero α] [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {f : α → E} {S : E} (hs : HasSum f S) :
    HasSum (fun j : {j : α // j ≠ 0} ↦ f j.1) (S - f 0) := by
  classical
  let g : α → E := fun j ↦ if j = 0 then 0 else f j
  have hg : HasSum g (S - f 0) := by
    refine (hs.sub (hasSum_ite_eq 0 (f 0))).congr_fun fun j ↦ ?_
    dsimp only [g]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  have hg_sub : HasSum (fun j : {j : α // j ≠ 0} ↦ g j.1) (S - f 0) := by
    refine (Function.Injective.hasSum_iff (f := g) Subtype.val_injective ?_).mpr hg
    intro x hx
    have hx0 : x = 0 := by
      by_contra hne
      exact hx ⟨⟨x, hne⟩, rfl⟩
    simp [g, hx0]
  exact hg_sub.congr_fun fun j ↦ by simp [g, j.2]

private def kadecModeRank : KadecMode1D → ℕ
  | Sum.inl () => 0
  | Sum.inr (Sum.inl m) => m + 1
  | Sum.inr (Sum.inr m) => m + 1

private noncomputable def kadecModeFinset (m : ℕ) : Finset KadecMode1D := by
  classical
  exact {Sum.inl ()} ∪
    (Finset.range m).map ⟨Sum.inr ∘ Sum.inl, Sum.inr_injective.comp Sum.inl_injective⟩ ∪
    (Finset.range m).map ⟨Sum.inr ∘ Sum.inr, Sum.inr_injective.comp Sum.inr_injective⟩

private lemma mem_kadecModeFinset_of_rank_le {q : KadecMode1D} {m : ℕ}
    (hq : kadecModeRank q ≤ m) : q ∈ kadecModeFinset m := by
  classical
  dsimp only [kadecModeFinset]
  rcases q with ⟨⟩ | (k | k)
  · simp
  · simp only [kadecModeRank] at hq
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk,
      Function.comp_apply]
    exact Or.inl (Or.inr ⟨k, by omega, rfl⟩)
  · simp only [kadecModeRank] at hq
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk,
      Function.comp_apply]
    exact Or.inr ⟨k, by omega, rfl⟩

private lemma coeFn_finset_sum_Lp_aux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (g : ι → Lp ℂ 2 μ) :
    (⇑(∑ i ∈ s, g i) : α → ℂ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (⇑(g i) : α → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
      simpa using hx
  | insert a s' ha ih =>
      filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s', g i), ih] with x hx1 hx2
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact hx1.trans (congrArg ((⇑(g a) : α → ℂ) x + ·) hx2)

private lemma coeFn_tsum_Lp_kadec {d : ℕ}
    {H_lp : {τ : Fin d → KadecMode1D // τ ≠ 0} → Lp ℂ 2 (volume.restrict (piCube d))}
    {H_fun : {τ : Fin d → KadecMode1D // τ ≠ 0} → EuclideanSpace ℝ (Fin d) → ℂ}
    (hH_sum : Summable H_lp)
    (hH_ae : ∀ τ, (⇑(H_lp τ) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict (piCube d)]
      H_fun τ)
    (hpt_sum : ∀ x, Summable fun τ ↦ H_fun τ x) :
    (⇑(∑' τ, H_lp τ) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict (piCube d)]
      fun x ↦ ∑' τ, H_fun τ x := by
  classical
  let F_seq : ℕ → Finset {τ : Fin d → KadecMode1D // τ ≠ 0} := fun m ↦
    (Fintype.piFinset fun _ : Fin d ↦ kadecModeFinset m).subtype
      (fun τ : Fin d → KadecMode1D ↦ τ ≠ 0)
  have hF_top : Tendsto F_seq atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun K ↦ ?_
    let M₀ : ℕ := K.sup fun τ ↦ Finset.univ.sup fun l ↦ kadecModeRank (τ.1 l)
    refine ⟨M₀, fun m hm τ hτ ↦ ?_⟩
    dsimp only [F_seq]
    rw [Finset.mem_subtype, Fintype.mem_piFinset]
    intro l
    refine mem_kadecModeFinset_of_rank_le ?_
    have h1 : kadecModeRank (τ.1 l) ≤ Finset.univ.sup fun i ↦ kadecModeRank (τ.1 i) :=
      Finset.le_sup (f := fun i : Fin d ↦ kadecModeRank (τ.1 i)) (Finset.mem_univ l)
    have h2 : (Finset.univ.sup fun i ↦ kadecModeRank (τ.1 i)) ≤ M₀ :=
      Finset.le_sup (f := fun σ : {τ : Fin d → KadecMode1D // τ ≠ 0} ↦
        Finset.univ.sup fun i ↦ kadecModeRank (σ.1 i)) hτ
    exact h1.trans (h2.trans hm)
  have hhas := hH_sum.hasSum.comp hF_top
  obtain ⟨ns, hns_mono, hψ⟩ := (tendstoInMeasure_of_tendsto_Lp hhas).exists_seq_tendsto_ae
  let ψ : ℕ → Finset {τ : Fin d → KadecMode1D // τ ≠ 0} := fun m ↦ F_seq (ns m)
  have hψ_top : Tendsto ψ atTop atTop := hF_top.comp hns_mono.tendsto_atTop
  have hae_fin : ∀ᵐ x ∂(volume.restrict (piCube d)), ∀ m : ℕ,
      (⇑(∑ τ ∈ ψ m, H_lp τ) : EuclideanSpace ℝ (Fin d) → ℂ) x = ∑ τ ∈ ψ m, H_fun τ x := by
    refine ae_all_iff.mpr fun m ↦ ?_
    have hs_m := coeFn_finset_sum_Lp_aux (ψ m) H_lp
    have hall_m := ae_ball_finset_aux (ψ m) fun τ _ ↦ hH_ae τ
    filter_upwards [hs_m, hall_m] with x hx1 hx2
    exact hx1.trans (Finset.sum_congr rfl fun τ hτ ↦ hx2 τ hτ)
  filter_upwards [hψ, hae_fin] with x hx1 hx2
  have hlim_pt : Tendsto (fun m ↦ ∑ τ ∈ ψ m, H_fun τ x) atTop (𝓝 (∑' τ, H_fun τ x)) :=
    (hpt_sum x).hasSum.comp hψ_top
  have hx1' : Tendsto (fun m ↦ ∑ τ ∈ ψ m, H_fun τ x) atTop (𝓝 ((⇑(∑' τ, H_lp τ) : _) x)) :=
    hx1.congr fun m ↦ hx2 m
  exact tendsto_nhds_unique hx1' hlim_pt

lemma nonneg_of_deriv_nonneg_Icc {B : ℝ} (hB : 0 ≤ B) {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hd : ∀ x ∈ Set.Icc 0 B, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Icc 0 B, 0 ≤ f' x) {u : ℝ} (hu : u ∈ Set.Icc 0 B) :
    0 ≤ f u := by
  have hcont : ContinuousOn f (Set.Icc 0 B) :=
    fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 B)) :=
    fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 B) hcont hdiff fun x hx ↦ by
    rw [(hd x (interior_subset hx)).deriv]; exact hnn x (interior_subset hx)
  simpa [hf0] using hmono ⟨le_rfl, hB⟩ hu hu.1

private lemma sin_sub_mul_cos_nonneg {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ Real.pi / 2) :
    0 ≤ Real.sin u - u * Real.cos u := by
  refine nonneg_of_deriv_nonneg_Icc (B := Real.pi / 2) (by positivity)
    (f := fun t ↦ Real.sin t - t * Real.cos t) (f' := fun t ↦ t * Real.sin t) (by simp)
    (fun x _ ↦ ?_) (fun x hx ↦ ?_) ⟨hu₀, hu₁⟩
  · have hd_mc : HasDerivAt (fun t : ℝ ↦ t * Real.cos t)
        (1 * Real.cos x - x * Real.sin x) x :=
      ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_cos x)).congr_deriv (by dsimp only [id]; ring)
    exact ((Real.hasDerivAt_sin x).sub hd_mc).congr_deriv (by ring)
  · exact mul_nonneg hx.1
      (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [Real.pi_pos, hx.2]))

lemma sinc_le_sinc_of_abs_le {u₁ u₂ : ℝ} (hle : |u₁| ≤ u₂) (hu₂ : u₂ ≤ Real.pi / 2) :
    Real.sinc u₂ ≤ Real.sinc u₁ := by
  have h_even : Real.sinc u₁ = Real.sinc |u₁| := by
    rcases le_total 0 u₁ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, Real.sinc_neg]
  rw [h_even]
  rcases eq_or_lt_of_le (abs_nonneg u₁) with h0 | hpos
  · rw [← h0, Real.sinc_zero]
    exact Real.sinc_le_one u₂
  · have hcont : ContinuousOn Real.sinc (Set.Icc |u₁| u₂) :=
      Real.continuous_sinc.continuousOn
    have hdiff : DifferentiableOn ℝ Real.sinc (interior (Set.Icc |u₁| u₂)) := fun x hx ↦ by
      have hx_pos : 0 < x := hpos.trans_le (interior_subset hx).1
      have heq : Real.sinc =ᶠ[𝓝 x] fun t ↦ Real.sin t / t := by
        filter_upwards [Ioi_mem_nhds hx_pos] with t ht
        exact Real.sinc_of_ne_zero (ne_of_gt ht)
      exact (((Real.differentiableAt_sin.div differentiableAt_id hx_pos.ne').congr_of_eventuallyEq
        heq)).differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc |u₁| u₂) hcont hdiff (fun x hx ↦ ?_)
      ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    have hx_mem := interior_subset hx
    have hx_pos : 0 < x := hpos.trans_le hx_mem.1
    have heq : Real.sinc =ᶠ[𝓝 x] fun t ↦ Real.sin t / t := by
      filter_upwards [Ioi_mem_nhds hx_pos] with t ht
      exact Real.sinc_of_ne_zero (ne_of_gt ht)
    have hd : HasDerivAt Real.sinc ((Real.cos x * x - Real.sin x * 1) / x ^ 2) x :=
      ((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx_pos.ne').congr_of_eventuallyEq heq
    rw [hd.deriv]
    have hq := sin_sub_mul_cos_nonneg hx_pos.le (hx_mem.2.trans hu₂)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg x)

theorem memLp_restrict_piCube_of_continuous {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Continuous f) : MemLp f 2 (volume.restrict (piCube d)) := by
  obtain ⟨C, hC⟩ := (isCompact_piCube d).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' (measurableSet_piCube d)).mpr (.of_forall hC))

private lemma tsum_finset_sum_aux {ι β : Type*} (s : Finset ι) (f : ι → β → ℂ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑ i ∈ s, ∑' b : β, f i b) = ∑' b : β, ∑ i ∈ s, f i b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
      have ha_s : Summable (f a) := hf a (Finset.mem_insert_self a s')
      have hs'_f : ∀ i ∈ s', Summable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hs'_sum : Summable (fun b : β ↦ ∑ i ∈ s', f i b) := by
        clear ha ih hf
        induction s' using Finset.induction_on with
        | empty => simp
        | insert k t hk iht =>
            have hk_s := hs'_f k (Finset.mem_insert_self k t)
            have ht_s := iht fun i hi ↦ hs'_f i (Finset.mem_insert_of_mem hi)
            exact (hk_s.add ht_s).congr fun b ↦ (Finset.sum_insert hk (f := fun i ↦ f i b)).symm
      rw [Finset.sum_insert ha, ih hs'_f, ← (ha_s.hasSum.add hs'_sum.hasSum).tsum_eq]
      exact tsum_congr fun b ↦ (Finset.sum_insert ha (f := fun i ↦ f i b)).symm

private lemma norm_sum_smul_sub_exp_sunZhou {d : ℕ}
    {a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL₀ : 0 < L) (hL₁ : L < 1 / 4)
    (ha : ∀ n : Fin d → ℤ, ‖WithLp.ofLp (a n - zLatticeVec n)‖ ≤ L)
    (s : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    let e_n : (Fin d → ℤ) → Lp ℂ 2 (volume.restrict (piCube d)) := piCube_exp_hilbertBasis d
    let v_n : (Fin d → ℤ) → Lp ℂ 2 (volume.restrict (piCube d)) :=
      fun n ↦ (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) (a n)
    ‖∑ n ∈ s, c n • (e_n n - v_n n)‖ ≤
      sunZhouBound d L * Real.sqrt (∑ n ∈ s, ‖c n‖ ^ 2) := by
  intro e_n v_n
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (piCube d)
  let cd : ℂ := (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
  let δ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) := fun n ↦ a n - zLatticeVec n
  have hδ_le : ∀ (n : Fin d → ℤ) (l : Fin d), |δ n l| ≤ L := fun n l ↦
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (WithLp.ofLp (δ n)) l)).trans (ha n)
  let J := {τ : Fin d → KadecMode1D // τ ≠ 0}
  let diagCoeff (n : Fin d → ℤ) : ℝ := 1 - ∏ l : Fin d, Real.sinc (Real.pi * δ n l)
  have hsinc_pos : 0 < Real.sinc (Real.pi * L) := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hL₀.ne')]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [Real.pi_pos])) (by positivity)
  have hdiag_bound : ∀ n : Fin d → ℤ,
      |diagCoeff n| ≤ 1 - (Real.sinc (Real.pi * L)) ^ d := fun n ↦ by
    have hprod_ge : (Real.sinc (Real.pi * L)) ^ d ≤
        ∏ l : Fin d, Real.sinc (Real.pi * δ n l) := by
      have hcard : (∏ _l : Fin d, Real.sinc (Real.pi * L)) = (Real.sinc (Real.pi * L)) ^ d := by
        simp
      rw [← hcard]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ hsinc_pos.le) fun l _ ↦ ?_
      refine sinc_le_sinc_of_abs_le ?_ (by nlinarith [Real.pi_pos])
      rw [abs_mul, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (hδ_le n l) Real.pi_pos.le
    have hprod_le : (∏ l : Fin d, Real.sinc (Real.pi * δ n l)) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun l _ ↦ hsinc_pos.le.trans ?_)
        (fun _ _ ↦ Real.sinc_le_one _)
      refine sinc_le_sinc_of_abs_le ?_ (by nlinarith [Real.pi_pos])
      rw [abs_mul, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left (hδ_le n l) Real.pi_pos.le
    dsimp only [diagCoeff]
    rw [abs_of_nonneg (by linarith)]
    linarith
  let D_zero : Lp ℂ 2 μ := ∑ n ∈ s, (c n * (diagCoeff n : ℂ)) • e_n n
  have hD_zero_norm : ‖D_zero‖ ≤
      (1 - (Real.sinc (Real.pi * L)) ^ d) * Real.sqrt (∑ n ∈ s, ‖c n‖ ^ 2) := by
    have hpyth : ‖D_zero‖ ^ 2 = ∑ n ∈ s, ‖c n * (diagCoeff n : ℂ)‖ ^ 2 :=
      norm_sq_sum_smul_orthonormal_finset (piCube_exp_hilbertBasis d).orthonormal s
        (fun n ↦ c n * (diagCoeff n : ℂ))
    have h1m_nn : 0 ≤ 1 - (Real.sinc (Real.pi * L)) ^ d := by
      have hle1 : (Real.sinc (Real.pi * L)) ^ d ≤ 1 :=
        pow_le_one₀ hsinc_pos.le (Real.sinc_le_one _)
      linarith
    have hsq_le : ‖D_zero‖ ^ 2 ≤
        ((1 - (Real.sinc (Real.pi * L)) ^ d) * Real.sqrt (∑ n ∈ s, ‖c n‖ ^ 2)) ^ 2 := by
      rw [hpyth, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_comm (‖c n‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hdiag_bound n) 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  let modeProdCoeff (τ : J) (n : Fin d → ℤ) : ℂ :=
    ∏ l : Fin d, kadecModeCoeff (δ n l) (τ.1 l)
  let modeProdFun (τ : J) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
    ∏ l : Fin d, kadecModeFun (τ.1 l) (x l)
  let G_lp (τ : J) : Lp ℂ 2 μ := ∑ n ∈ s, (c n * modeProdCoeff τ n) • e_n n
  let g_fun (τ : J) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
    ∑ n ∈ s, (c n * modeProdCoeff τ n) *
      (cd * Complex.exp ((⟪zLatticeVec n, x⟫_ℝ : ℂ) * Complex.I))
  let H_fun (τ : J) (x : EuclideanSpace ℝ (Fin d)) : ℂ := modeProdFun τ x * g_fun τ x
  have he_ae : ∀ n : Fin d → ℤ, (⇑(e_n n) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ]
      fun x ↦ cd * Complex.exp ((⟪zLatticeVec n, x⟫_ℝ : ℂ) * Complex.I) := fun n ↦ by
    have heq : e_n n = cd • expRestrictLp (piCube d) (zLatticeVec n) :=
      piCube_exp_hilbertBasis_apply d n
    rw [heq]
    filter_upwards [Lp.coeFn_smul cd (expRestrictLp (piCube d) (zLatticeVec n)),
      coeFn_expRestrictLp (piCube d) (zLatticeVec n)] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  have hv_ae : ∀ n : Fin d → ℤ, (⇑(v_n n) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ]
      fun x ↦ cd * Complex.exp ((⟪a n, x⟫_ℝ : ℂ) * Complex.I) := fun n ↦ by
    filter_upwards [Lp.coeFn_smul cd (expRestrictLp (piCube d) (a n)),
      coeFn_expRestrictLp (piCube d) (a n)] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  have hG_ae : ∀ τ : J, (⇑(G_lp τ) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] g_fun τ := fun τ ↦ by
    have hsum := coeFn_finset_sum_Lp_aux s (fun n ↦ (c n * modeProdCoeff τ n) • e_n n)
    have hall : ∀ᵐ x ∂μ, ∀ n ∈ s,
        (⇑((c n * modeProdCoeff τ n) • e_n n) : EuclideanSpace ℝ (Fin d) → ℂ) x =
          (c n * modeProdCoeff τ n) *
            (cd * Complex.exp ((⟪zLatticeVec n, x⟫_ℝ : ℂ) * Complex.I)) :=
      ae_ball_finset_aux s fun n _ ↦ by
        filter_upwards [Lp.coeFn_smul (c n * modeProdCoeff τ n) (e_n n), he_ae n] with x hx1 hx2
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    filter_upwards [hsum, hall] with x hx1 hx2
    exact hx1.trans (Finset.sum_congr rfl fun n hn ↦ hx2 n hn)
  have hG_norm : ∀ τ : J,
      ‖G_lp τ‖ ≤ (∏ l : Fin d, kadecModeBound L (τ.1 l)) * Real.sqrt (∑ n ∈ s, ‖c n‖ ^ 2) := by
    intro τ
    have hpyth : ‖G_lp τ‖ ^ 2 = ∑ n ∈ s, ‖c n * modeProdCoeff τ n‖ ^ 2 :=
      norm_sq_sum_smul_orthonormal_finset (piCube_exp_hilbertBasis d).orthonormal s
        (fun n ↦ c n * modeProdCoeff τ n)
    have hB_nn : 0 ≤ ∏ l : Fin d, kadecModeBound L (τ.1 l) :=
      Finset.prod_nonneg fun l _ ↦ kadecModeBound_nonneg hL₀ hL₁ (τ.1 l)
    have hsq_le : ‖G_lp τ‖ ^ 2 ≤
        ((∏ l : Fin d, kadecModeBound L (τ.1 l)) * Real.sqrt (∑ n ∈ s, ‖c n‖ ^ 2)) ^ 2 := by
      rw [hpyth, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [norm_mul, mul_pow, mul_comm (‖c n‖ ^ 2)]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun l _ ↦ norm_kadecModeCoeff_le hL₀ hL₁ (hδ_le n l) (τ.1 l)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le
  have hH_cont : ∀ τ : J, Continuous (H_fun τ) := fun τ ↦ by
    have hc1 : Continuous (modeProdFun τ) :=
      continuous_finsetProd Finset.univ fun l _ ↦
        (continuous_kadecModeFun (τ.1 l)).comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l)
    have hc2 : Continuous (g_fun τ) := by dsimp only [g_fun]; fun_prop
    exact hc1.mul hc2
  have hH_mem : ∀ τ : J, MemLp (H_fun τ) 2 μ := fun τ ↦
    memLp_restrict_piCube_of_continuous (hH_cont τ)
  let H_lp (τ : J) : Lp ℂ 2 μ := (hH_mem τ).toLp (H_fun τ)
  have hH_norm_le : ∀ τ : J,
      ‖H_lp τ‖ ≤ (∏ l : Fin d, kadecModeBound L (τ.1 l)) * Real.sqrt (∑ n ∈ s, ‖c n‖ ^ 2) := by
    intro τ
    have hae_le : ∀ᵐ x ∂μ, ‖(⇑(H_lp τ) : _) x‖ ≤ ‖(⇑(G_lp τ) : _) x‖ := by
      filter_upwards [(hH_mem τ).coeFn_toLp, hG_ae τ] with x hx1 hx2
      dsimp only [H_fun] at hx1
      rw [hx1, hx2, norm_mul]
      have hm_le : ‖modeProdFun τ x‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦
          norm_kadecModeFun_le_one (τ.1 l) (x l)
      exact (mul_le_mul_of_nonneg_right hm_le (norm_nonneg _)).trans_eq (one_mul _)
    have he := eLpNorm_mono_ae (p := 2) (Lp.aestronglyMeasurable (H_lp τ)) hae_le
    have hle : ‖H_lp τ‖ ≤ ‖G_lp τ‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) he
    exact hle.trans (hG_norm τ)
  have htail_bound_hs :=
    hasSum_subtype_ne_zero_kadec (hasSum_fin_prod_kadecModeBound (d := d) hL₀ hL₁)
  have hzero_val : (∏ l : Fin d, kadecModeBound L ((0 : Fin d → KadecMode1D) l)) = 1 := by
    simp [kadecModeBound]
  rw [hzero_val] at htail_bound_hs
  have hsum_bound : Summable fun τ : J ↦
      (∏ l : Fin d, kadecModeBound L (τ.1 l)) * Real.sqrt (∑ n ∈ s, ‖c n‖ ^ 2) :=
    htail_bound_hs.summable.mul_right _
  have hH_norm_summable : Summable fun τ : J ↦ ‖H_lp τ‖ :=
    hsum_bound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hH_norm_le
  have hH_summable : Summable H_lp := .of_norm hH_norm_summable
  have hpt_summable : ∀ x : EuclideanSpace ℝ (Fin d), Summable fun τ : J ↦ H_fun τ x := fun x ↦ by
    let C_x : ℝ := ∑ n ∈ s, ‖c n‖ * ‖cd‖
    refine .of_norm ((htail_bound_hs.summable.mul_right C_x).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun τ ↦ ?_)
    dsimp only [H_fun, g_fun]
    rw [norm_mul]
    have hm1 : ‖modeProdFun τ x‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦
        norm_kadecModeFun_le_one (τ.1 l) (x l)
    calc ‖modeProdFun τ x‖ *
            ‖∑ n ∈ s, c n * modeProdCoeff τ n *
              (cd * Complex.exp ((⟪zLatticeVec n, x⟫_ℝ : ℂ) * Complex.I))‖
        ≤ 1 * ∑ n ∈ s,
            ‖c n * modeProdCoeff τ n *
              (cd * Complex.exp ((⟪zLatticeVec n, x⟫_ℝ : ℂ) * Complex.I))‖ :=
          mul_le_mul hm1 (norm_sum_le s _) (norm_nonneg _) zero_le_one
      _ ≤ (∏ l : Fin d, kadecModeBound L (τ.1 l)) * C_x := by
          rw [one_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hmc : ‖modeProdCoeff τ n‖ ≤ ∏ l : Fin d, kadecModeBound L (τ.1 l) := by
            rw [norm_prod]
            exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦
              norm_kadecModeCoeff_le hL₀ hL₁ (hδ_le n l) (τ.1 l)
          calc ‖c n‖ * ‖modeProdCoeff τ n‖ * ‖cd‖
              ≤ ‖c n‖ * (∏ l : Fin d, kadecModeBound L (τ.1 l)) * ‖cd‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hmc (norm_nonneg _)) (norm_nonneg _)
            _ = (∏ l : Fin d, kadecModeBound L (τ.1 l)) * (‖c n‖ * ‖cd‖) := by ring
  let φ : Lp ℂ 2 μ := ∑ n ∈ s, c n • (e_n n - v_n n)
  have hφ_eq : φ = D_zero - ∑' τ : J, H_lp τ := by
    refine Lp.ext ?_
    have hsum_ae := coeFn_tsum_Lp_kadec hH_summable (fun τ ↦ (hH_mem τ).coeFn_toLp) hpt_summable
    have hφ_sum := coeFn_finset_sum_Lp_aux s (fun n ↦ c n • (e_n n - v_n n))
    have hφ_terms : ∀ᵐ x ∂μ, ∀ n ∈ s,
        (⇑(c n • (e_n n - v_n n)) : EuclideanSpace ℝ (Fin d) → ℂ) x =
          c n * (cd * Complex.exp ((⟪zLatticeVec n, x⟫_ℝ : ℂ) * Complex.I) -
            cd * Complex.exp ((⟪a n, x⟫_ℝ : ℂ) * Complex.I)) :=
      ae_ball_finset_aux s fun n _ ↦ by
        filter_upwards [Lp.coeFn_smul (c n) (e_n n - v_n n), Lp.coeFn_sub (e_n n) (v_n n),
          he_ae n, hv_ae n] with x hx1 hx2 hx3 hx4
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, Pi.sub_apply, hx3, hx4]
    have hD_sum := coeFn_finset_sum_Lp_aux s (fun n ↦ (c n * (diagCoeff n : ℂ)) • e_n n)
    have hD_terms : ∀ᵐ x ∂μ, ∀ n ∈ s,
        (⇑((c n * (diagCoeff n : ℂ)) • e_n n) : EuclideanSpace ℝ (Fin d) → ℂ) x =
          (c n * (diagCoeff n : ℂ)) *
            (cd * Complex.exp ((⟪zLatticeVec n, x⟫_ℝ : ℂ) * Complex.I)) :=
      ae_ball_finset_aux s fun n _ ↦ by
        filter_upwards [Lp.coeFn_smul (c n * (diagCoeff n : ℂ)) (e_n n), he_ae n] with x hx1 hx2
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    filter_upwards [hφ_sum, hφ_terms, Lp.coeFn_sub D_zero (∑' τ : J, H_lp τ),
      hD_sum, hD_terms, hsum_ae, ae_restrict_mem (measurableSet_piCube d)]
      with x hx_φ hx_φt hx_sub hx_D hx_Dt hx_tsum hmem
    rw [hx_φ, Finset.sum_congr rfl fun n hn ↦ hx_φt n hn, hx_sub, Pi.sub_apply,
      hx_D, Finset.sum_congr rfl fun n hn ↦ hx_Dt n hn, hx_tsum]
    have hexp_n : ∀ n ∈ s,
        c n * (cd * Complex.exp ((⟪zLatticeVec n, x⟫_ℝ : ℂ) * Complex.I) -
          cd * Complex.exp ((⟪a n, x⟫_ℝ : ℂ) * Complex.I)) =
          c n * (diagCoeff n : ℂ) *
            (cd * Complex.exp ((⟪zLatticeVec n, x⟫_ℝ : ℂ) * Complex.I)) -
          ∑' τ : J, modeProdFun τ x * ((c n * modeProdCoeff τ n) *
            (cd * Complex.exp ((⟪zLatticeVec n, x⟫_ℝ : ℂ) * Complex.I))) := by
      intro n _
      have han : a n = zLatticeVec n + δ n := by simp [δ]
      have hexp_split : Complex.exp ((⟪a n, x⟫_ℝ : ℂ) * Complex.I) =
          Complex.exp ((⟪zLatticeVec n, x⟫_ℝ : ℂ) * Complex.I) *
            Complex.exp ((⟪δ n, x⟫_ℝ : ℂ) * Complex.I) := by
        rw [han, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
      have hprod_exp : Complex.exp ((⟪δ n, x⟫_ℝ : ℂ) * Complex.I) =
          ∏ l : Fin d, Complex.exp (((δ n l) * (x l) : ℂ) * Complex.I) := by
        rw [← Complex.exp_sum, PiLp.inner_apply]
        congr 1
        simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Complex.ofReal_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        push_cast; ring
      have hhs_prod := hasSum_fin_prod_kadec d
        (fun l q ↦ kadecModeCoeff (δ n l) q * kadecModeFun q (x l))
        (fun l ↦ Complex.exp (((δ n l) * (x l) : ℂ) * Complex.I))
        (fun l q ↦ kadecModeBound L q)
        (fun _ q ↦ kadecModeBound_nonneg hL₀ hL₁ q)
        (fun l q ↦ by
          rw [norm_mul]
          exact (mul_le_mul (norm_kadecModeCoeff_le hL₀ hL₁ (hδ_le n l) q)
            (norm_kadecModeFun_le_one q (x l)) (norm_nonneg _)
            (kadecModeBound_nonneg hL₀ hL₁ q)).trans_eq (mul_one _))
        (fun _ ↦ (hasSum_kadecModeBound hL₀ hL₁).summable)
        (fun l ↦ hasSum_kadecMode1D ((hδ_le n l).trans_lt (hL₁.trans (by norm_num))) (hmem l))
      rw [← hprod_exp] at hhs_prod
      have htail_n := hasSum_subtype_ne_zero_kadec hhs_prod
      have hz_n : (∏ l : Fin d,
          kadecModeCoeff (δ n l) ((0 : Fin d → KadecMode1D) l) *
            kadecModeFun ((0 : Fin d → KadecMode1D) l) (x l)) =
          ∏ l : Fin d, (Real.sinc (Real.pi * δ n l) : ℂ) := by
        simp [kadecModeCoeff, kadecModeFun]
      rw [hz_n] at htail_n
      have h1_sub : 1 - Complex.exp ((⟪δ n, x⟫_ℝ : ℂ) * Complex.I) =
          (diagCoeff n : ℂ) -
            ∑' τ : J, modeProdCoeff τ n * modeProdFun τ x := by
        have hts := htail_n.tsum_eq
        have hcongr : (∑' τ : J,
            ∏ l : Fin d, kadecModeCoeff (δ n l) (τ.1 l) * kadecModeFun (τ.1 l) (x l)) =
            ∑' τ : J, modeProdCoeff τ n * modeProdFun τ x :=
          tsum_congr fun τ ↦ Finset.prod_mul_distrib
        rw [hcongr] at hts
        dsimp only [diagCoeff]
        push_cast
        linear_combination hts
      rw [hexp_split, ← mul_sub, ← mul_one_sub, h1_sub]
      set E_nx : ℂ := cd * Complex.exp ((⟪zLatticeVec n, x⟫_ℝ : ℂ) * Complex.I)
      have hmul_tsum : c n * (E_nx * ∑' τ : J, modeProdCoeff τ n * modeProdFun τ x) =
          ∑' τ : J, modeProdFun τ x * ((c n * modeProdCoeff τ n) * E_nx) := by
        rw [← tsum_mul_left, ← tsum_mul_left]
        exact tsum_congr fun τ ↦ by ring
      linear_combination -hmul_tsum
    rw [Finset.sum_congr rfl hexp_n, Finset.sum_sub_distrib]
    congr 1
    have hsum_tau : ∀ n ∈ s, Summable fun τ : J ↦
        modeProdFun τ x * ((c n * modeProdCoeff τ n) *
          (cd * Complex.exp ((⟪zLatticeVec n, x⟫_ℝ : ℂ) * Complex.I))) := fun n _ ↦ by
      refine .of_norm ((htail_bound_hs.summable.mul_right (‖c n‖ * ‖cd‖)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun τ ↦ ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hm1 : ‖modeProdFun τ x‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦
          norm_kadecModeFun_le_one (τ.1 l) (x l)
      have hmc : ‖modeProdCoeff τ n‖ ≤ ∏ l : Fin d, kadecModeBound L (τ.1 l) := by
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦
          norm_kadecModeCoeff_le hL₀ hL₁ (hδ_le n l) (τ.1 l)
      calc ‖modeProdFun τ x‖ * (‖c n‖ * ‖modeProdCoeff τ n‖ * ‖cd‖)
          ≤ 1 * (‖c n‖ * (∏ l : Fin d, kadecModeBound L (τ.1 l)) * ‖cd‖) :=
            mul_le_mul hm1
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hmc (norm_nonneg _)) (norm_nonneg _))
              (by positivity) zero_le_one
        _ = (∏ l : Fin d, kadecModeBound L (τ.1 l)) * (‖c n‖ * ‖cd‖) := by ring
    rw [tsum_finset_sum_aux s _ hsum_tau]
    refine tsum_congr fun τ ↦ ?_
    dsimp only [H_fun, g_fun]
    rw [Finset.mul_sum]
  calc ‖φ‖ = ‖D_zero - ∑' τ : J, H_lp τ‖ := by rw [hφ_eq]
    _ ≤ ‖D_zero‖ + ‖∑' τ : J, H_lp τ‖ := norm_sub_le _ _
    _ ≤ ‖D_zero‖ + ∑' τ : J, ‖H_lp τ‖ :=
        add_le_add le_rfl (norm_tsum_le_tsum_norm hH_norm_summable)
    _ ≤ (1 - (Real.sinc (Real.pi * L)) ^ d) * Real.sqrt (∑ n ∈ s, ‖c n‖ ^ 2) +
          ∑' τ : J, (∏ l : Fin d, kadecModeBound L (τ.1 l)) *
            Real.sqrt (∑ n ∈ s, ‖c n‖ ^ 2) :=
        add_le_add hD_zero_norm
          (Summable.tsum_le_tsum hH_norm_le hH_norm_summable hsum_bound)
    _ = sunZhouBound d L * Real.sqrt (∑ n ∈ s, ‖c n‖ ^ 2) := by
        rw [tsum_mul_right, htail_bound_hs.tsum_eq, sunZhouBound_eq_sinc d hL₀.ne']
        ring

private lemma exists_clm_of_finset_hilbertBasis_bound {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (w : ι → H)
    {C : ℝ} (hC₀ : 0 ≤ C)
    (hfin : ∀ (s : Finset ι) (c : ι → ℂ),
      ‖∑ i ∈ s, c i • w i‖ ≤ C * Real.sqrt (∑ i ∈ s, ‖c i‖ ^ 2)) :
    ∃ T : H →L[ℂ] H, (∀ i : ι, T (b i) = w i) ∧ ‖T‖ ≤ C := by
  classical
  have hw : InnerProductSpace.IsBesselFamily ℂ w (C ^ 2) := by
    rw [InnerProductSpace.isBesselFamily_iff]
    refine ⟨sq_nonneg C, fun x ↦ ?_⟩
    have hbound : ∀ F : Finset ι, ∑ i ∈ F, ‖⟪w i, x⟫_ℂ‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := fun F ↦ by
      set S := ∑ i ∈ F, ‖⟪w i, x⟫_ℂ‖ ^ 2
      by_cases hS : S = 0
      · rw [hS]; positivity
      have hS_pos : 0 < S :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS)
      let u := ∑ i ∈ F, ⟪w i, x⟫_ℂ • w i
      have hux : RCLike.re ⟪u, x⟫_ℂ = S := by
        simp only [u, S, sum_inner, inner_smul_left, RCLike.conj_mul, ← RCLike.ofReal_pow,
          map_sum, RCLike.ofReal_re]
      have hle1 : S ≤ ‖u‖ * ‖x‖ := hux ▸ (RCLike.re_le_norm _).trans (norm_inner_le_norm u x)
      have hu_norm : ‖u‖ ^ 2 ≤ C ^ 2 * S := by
        have h1 := pow_le_pow_left₀ (norm_nonneg u) (hfin F fun i ↦ ⟪w i, x⟫_ℂ) 2
        simpa [u, S, mul_pow, Real.sq_sqrt hS_pos.le] using h1
      have hle2 : S * S ≤ S * (C ^ 2 * ‖x‖ ^ 2) := by
        calc S * S = S ^ 2 := (sq S).symm
          _ ≤ (‖u‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ hS_pos.le hle1 2
          _ = ‖u‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
          _ ≤ (C ^ 2 * S) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hu_norm (sq_nonneg _)
          _ = S * (C ^ 2 * ‖x‖ ^ 2) := by ring
      exact le_of_mul_le_mul_left hle2 hS_pos
    have hsum := summable_of_sum_le (fun _ ↦ sq_nonneg _) hbound
    exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩
  let T : H →L[ℂ] H := hw.synthesisCLM.comp b.repr.toLinearIsometry.toContinuousLinearMap
  refine ⟨T, fun i ↦ ?_, ?_⟩
  · change hw.synthesisCLM (b.repr (b i)) = w i
    rw [b.repr_self, hw.synthesisCLM_single, one_smul]
  · refine ContinuousLinearMap.opNorm_le_bound _ hC₀ fun x ↦ ?_
    calc ‖T x‖ = ‖hw.synthesisCLM (b.repr x)‖ := rfl
      _ ≤ ‖hw.synthesisCLM‖ * ‖b.repr x‖ := hw.synthesisCLM.le_opNorm (b.repr x)
      _ ≤ Real.sqrt (C ^ 2) * ‖x‖ := by
          rw [b.repr.norm_map]
          exact mul_le_mul_of_nonneg_right hw.norm_synthesisCLM_le (norm_nonneg x)
      _ = C * ‖x‖ := by rw [Real.sqrt_sq hC₀]

private lemma sunZhouBound_nonneg (d : ℕ) {L : ℝ} (hL₀ : 0 < L) (hL₁ : L < 1 / 4) :
    0 ≤ sunZhouBound d L := by
  rw [sunZhouBound_eq_sinc d hL₀.ne']
  have hsinc_nn : 0 ≤ Real.sinc (Real.pi * L) := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hL₀.ne')]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [Real.pi_pos])) (by positivity)
  have h1m : 0 ≤ 1 - Real.cos (Real.pi * L) := by linarith [Real.cos_le_one (Real.pi * L)]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * L) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  exact sub_nonneg.mpr (pow_le_pow_left₀ hsinc_nn (by linarith) d)

/-- Preframe operator isomorphism and operator-norm estimate underlying **Theorem 6.2**
(`\label{sunzhou}`, `main.tex:731–737`). -/
theorem sunZhou_preframe_equiv {d : ℕ} {a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hL₀ : 0 < L) (hL₁ : L < 1 / 4) (hD_lt : sunZhouBound d L < 1)
    (ha : ∀ n : Fin d → ℤ, ‖WithLp.ofLp (a n - zLatticeVec n)‖ ≤ L) :
    let e_n : (Fin d → ℤ) → Lp ℂ 2 (volume.restrict (piCube d)) := piCube_exp_hilbertBasis d
    let v_n : (Fin d → ℤ) → Lp ℂ 2 (volume.restrict (piCube d)) :=
      fun n ↦ (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) (a n)
    (∃ e : Lp ℂ 2 (volume.restrict (piCube d)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube d)),
      (∀ n : Fin d → ℤ, e (e_n n) = v_n n) ∧
        ‖(1 : Lp ℂ 2 (volume.restrict (piCube d)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube d))) -
            e.toContinuousLinearMap‖ ≤
          sunZhouBound d L ∧
        ‖e.symm.toContinuousLinearMap‖ ≤
          (1 - sunZhouBound d L)⁻¹) ∧
      InnerProductSpace.IsRieszBasis ℂ v_n
        ((1 - sunZhouBound d L) ^ 2) ((1 + sunZhouBound d L) ^ 2) := by
  intro e_n v_n
  have hD₀ : 0 ≤ sunZhouBound d L := sunZhouBound_nonneg d hL₀ hL₁
  obtain ⟨T, hT_basis, hT_norm⟩ := exists_clm_of_finset_hilbertBasis_bound
    (piCube_exp_hilbertBasis d) (fun n ↦ e_n n - v_n n) hD₀
    (norm_sum_smul_sub_exp_sunZhou hL₀ hL₁ ha)
  obtain ⟨⟨e, he_coe, he_basis, he_symm⟩, hrb⟩ :=
    exists_cle_and_isRieszBasis_of_norm_sub_le (piCube_exp_hilbertBasis d) T v_n hD₀ hD_lt
      hT_norm hT_basis
  refine ⟨⟨e, he_basis, ?_, he_symm⟩, hrb⟩
  rw [he_coe, sub_sub_cancel]
  exact hT_norm

/-- **Theorem 6.2** (`\label{sunzhou}`, `main.tex:731–737`, unit-norm prefactor `(2π)^{-d/2}`):
if `0 < L < 1/4`, `sunZhouBound d L < 1`, and `‖a_n - n‖_∞ ≤ L` for every `n ∈ ℤ^d`, then
`((2π)^{-d/2} e^{i ⟪a_n, ·⟫})_{n ∈ ℤ^d}` is a Riesz basis for `L²([-π, π]^d)` with frame bounds
`(1 - D_d(L))^2` and `(1 + D_d(L))^2`. -/
theorem sunZhou_rieszBasis {d : ℕ} {a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hL₀ : 0 < L) (hL₁ : L < 1 / 4) (hD_lt : sunZhouBound d L < 1)
    (ha : ∀ n : Fin d → ℤ, ‖WithLp.ofLp (a n - zLatticeVec n)‖ ≤ L) :
    InnerProductSpace.IsRieszBasis ℂ
      (fun n : Fin d → ℤ ↦
        (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) (a n))
      ((1 - sunZhouBound d L) ^ 2) ((1 + sunZhouBound d L) ^ 2) :=
  (sunZhou_preframe_equiv hL₀ hL₁ hD_lt ha).2

/-- Scaled companion to **Theorem 6.2** (`main.tex:736`) for the printed prefactor `(2π)^{-d}`:
`((2π)^{-d} e^{i ⟪a_n, ·⟫})_{n ∈ ℤ^d}` is a Riesz basis for `L²([-π, π]^d)` with scaled frame
bounds `(2π)^{-d} (1 - D_d(L))^2` and `(2π)^{-d} (1 + D_d(L))^2`. -/
theorem sunZhou_rieszBasis_literal_prefactor {d : ℕ}
    {a : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hL₀ : 0 < L) (hL₁ : L < 1 / 4) (hD_lt : sunZhouBound d L < 1)
    (ha : ∀ n : Fin d → ℤ, ‖WithLp.ofLp (a n - zLatticeVec n)‖ ≤ L) :
    InnerProductSpace.IsRieszBasis ℂ
      (fun n : Fin d → ℤ ↦
        (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) • expRestrictLp (piCube d) (a n))
      ((2 * Real.pi) ^ (-(d : ℝ)) * (1 - sunZhouBound d L) ^ 2)
      ((2 * Real.pi) ^ (-(d : ℝ)) * (1 + sunZhouBound d L) ^ 2) := by
  have hrb := sunZhou_rieszBasis hL₀ hL₁ hD_lt ha
  let r : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hr_pos : 0 < r := by positivity
  have hr_sq : r ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  let v₀ : (Fin d → ℤ) → Lp ℂ 2 (volume.restrict (piCube d)) := fun n ↦
    ((r : ℝ) : ℂ) • expRestrictLp (piCube d) (a n)
  let v₁ : (Fin d → ℤ) → Lp ℂ 2 (volume.restrict (piCube d)) := fun n ↦
    (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) • expRestrictLp (piCube d) (a n)
  have hv₁_eq : ∀ n, v₁ n = (r : ℂ) • v₀ n := fun n ↦ by
    dsimp only [v₀, v₁]
    rw [smul_smul, ← Complex.ofReal_mul, ← sq, hr_sq]
  rw [InnerProductSpace.isRieszBasis_iff] at hrb ⊢
  refine ⟨?_, ?_⟩
  · classical
    obtain ⟨hA, hAB, hseq⟩ := InnerProductSpace.isRieszSequence_iff_finset.mp hrb.1
    refine InnerProductSpace.isRieszSequence_iff_finset.mpr
      ⟨by positivity, mul_le_mul_of_nonneg_left hAB (by positivity), fun s c ↦ ?_⟩
    have hsum_eq : (∑ n ∈ s, c n • v₁ n) = (r : ℂ) • ∑ n ∈ s, c n • v₀ n := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [hv₁_eq n, smul_comm]
    have hnorm_eq : ‖∑ n ∈ s, c n • v₁ n‖ ^ 2 =
        (2 * Real.pi) ^ (-(d : ℝ)) * ‖∑ n ∈ s, c n • v₀ n‖ ^ 2 := by
      rw [hsum_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_pow, hr_sq]
    rw [hnorm_eq]
    obtain ⟨hlow, hhigh⟩ := hseq s c
    exact ⟨by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlow (by positivity),
      by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hhigh (by positivity)⟩
  · have hspan : Submodule.span ℂ (Set.range v₀) ≤ Submodule.span ℂ (Set.range v₁) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, rfl⟩
      have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      have heq : v₀ n = (r : ℂ)⁻¹ • v₁ n := by rw [hv₁_eq n, inv_smul_smul₀ hne]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
    exact hrb.2.mono hspan

/-- Explicit `d = 1` counterexample showing that the printed `(2π)^{-d}` prefactor on
`main.tex:736` cannot satisfy the unscaled frame bounds `(1 - D_d(L))^2` and `(1 + D_d(L))^2`:
at the unperturbed lattice `a_n = n` with `L = 1/10 ∈ (0, 1/4)`, `D_1(1/10) < 1`, yet the lower
Riesz-basis bound `(1 - D_1(1/10))^2` fails. -/
theorem not_isRieszBasis_sunZhou_literal_bounds_finOne :
    let L : ℝ := 1 / 10
    0 < L ∧ L < 1 / 4 ∧ sunZhouBound 1 L < 1 ∧
      (∀ n : Fin 1 → ℤ,
        ‖WithLp.ofLp (zLatticeVec n - zLatticeVec n)‖ ≤ L) ∧
      ¬ InnerProductSpace.IsRieszBasis ℂ
          (fun n : Fin 1 → ℤ ↦
            (((2 * Real.pi) ^ (-(1 : ℝ)) : ℝ) : ℂ) •
              expRestrictLp (piCube 1) (zLatticeVec n))
          ((1 - sunZhouBound 1 L) ^ 2) ((1 + sunZhouBound 1 L) ^ 2) := by
  intro L
  have hL₀ : 0 < L := by norm_num [L]
  have hL₁ : L < 1 / 4 := by norm_num [L]
  have hpiL_pos : 0 < Real.pi * L := mul_pos Real.pi_pos hL₀
  have hpiL_lt : Real.pi * L < 32 / 100 := by
    have hpi : Real.pi < 32 / 10 := (Real.pi_lt_d2).trans (by norm_num)
    dsimp only [L]; linarith
  have hcos_ge : 1 - (Real.pi * L) ^ 2 / 2 ≤ Real.cos (Real.pi * L) := by
    have hn := nonneg_of_deriv_nonneg_Icc hpiL_pos.le (f := fun t ↦ Real.cos t - (1 - t ^ 2 / 2))
      (f' := fun t ↦ t - Real.sin t) (by simp)
      (fun x _ ↦ by
        have hd_q : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2) (-x) x := by
          have hd2 := ((hasDerivAt_pow 2 x).div_const 2)
          exact ((hasDerivAt_const x (1 : ℝ)).sub hd2).congr_deriv (by ring)
        exact ((Real.hasDerivAt_cos x).sub hd_q).congr_deriv (by ring))
      (fun x hx ↦ sub_nonneg.mpr (Real.sin_le hx.1)) ⟨hpiL_pos.le, le_rfl⟩
    linarith
  have hsin_le : Real.sin (Real.pi * L) ≤ Real.pi * L := Real.sin_le hpiL_pos.le
  have hD_lt_half : sunZhouBound 1 L < 38 / 100 := by
    rw [sunZhouBound_eq_sinc 1 hL₀.ne', pow_one, pow_one, add_sub_cancel_right]
    have hsq : (Real.pi * L) ^ 2 < 1024 / 10000 :=
      (pow_lt_pow_left₀ hpiL_lt hpiL_pos.le (by norm_num)).trans_eq (by norm_num)
    calc 1 - Real.cos (Real.pi * L) + Real.sin (Real.pi * L)
        ≤ 1 - (1 - (Real.pi * L) ^ 2 / 2) + Real.pi * L :=
          add_le_add (sub_le_sub_left hcos_ge 1) hsin_le
      _ = (Real.pi * L) ^ 2 / 2 + Real.pi * L := by ring
      _ < (1024 / 10000) / 2 + 32 / 100 :=
          add_lt_add (div_lt_div_of_pos_right hsq two_pos) hpiL_lt
      _ < 38 / 100 := by norm_num
  refine ⟨hL₀, hL₁, by linarith, fun n ↦ by simp [hL₀.le], fun hrb ↦ ?_⟩
  have hrs := (InnerProductSpace.isRieszBasis_iff.mp hrb).1
  have hlow := hrs.le_norm_sum_sq ({0} : Finset (Fin 1 → ℤ)) (fun _ ↦ (1 : ℂ))
  simp only [Finset.sum_singleton, norm_one, one_pow, mul_one, one_smul] at hlow
  let w0 : Lp ℂ 2 (volume.restrict (piCube 1)) :=
    (((2 * Real.pi) ^ (-(1 : ℝ)) : ℝ) : ℂ) • expRestrictLp (piCube 1) (zLatticeVec 0)
  have hw0_eq : w0 = (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) •
      piCube_exp_hilbertBasis 1 0 := by
    rw [piCube_exp_hilbertBasis_apply, smul_smul, ← Complex.ofReal_mul,
      ← Real.rpow_add (by positivity),
      show -(1 : ℝ) / 2 + -((1 : ℕ) : ℝ) / 2 = -(1 : ℝ) by norm_num]
  have hw0_norm : ‖w0‖ ^ 2 = (2 * Real.pi)⁻¹ := by
    rw [hw0_eq, norm_smul, (piCube_exp_hilbertBasis 1).orthonormal.1 0, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), show (-(1 : ℝ) / 2) * (2 : ℕ) = -1 by push_cast; ring,
      Real.rpow_neg_one]
  change (1 - sunZhouBound 1 L) ^ 2 ≤ ‖w0‖ ^ 2 at hlow
  rw [hw0_norm] at hlow
  have h2pi_gt : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hinv_lt : (2 * Real.pi)⁻¹ < 1 / 6 := by
    rw [one_div]; exact inv_strictAnti₀ (by norm_num) h2pi_gt
  nlinarith

end SunZhouTheorem

/-! ### 2. One-Dimensional Kadec `1/4` Recovery (`main.tex:725, 739, 850`) -/

section KadecQuarterTheorem

/-- In dimension `d = 1`, `sunZhouBound 1 L = 1 - cos(π L) + sin(π L) < 1` for every
`L ∈ (0, 1/4)` (`main.tex:739`). -/
theorem sunZhou_bound_lt_one_finOne {L : ℝ} (hL₀ : 0 < L) (hL₁ : L < 1 / 4) :
    sunZhouBound 1 L < 1 := by
  rw [sunZhouBound_eq_sinc 1 hL₀.ne', pow_one, pow_one]
  have hsin : Real.sin (Real.pi * L) < Real.sin (Real.pi / 4) :=
    Real.strictMonoOn_sin
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      (by nlinarith [Real.pi_pos])
  have hcos : Real.cos (Real.pi / 4) < Real.cos (Real.pi * L) :=
    Real.strictAntiOn_cos
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      (by nlinarith [Real.pi_pos])
  rw [Real.sin_pi_div_four] at hsin
  rw [Real.cos_pi_div_four] at hcos
  linarith

/-- Normalized one-dimensional exponential `f(x) = (2π)^{-1/2} e^{i t x}` in `L²([-π, π]^1)`. -/
def exp1DLp (t : ℝ) : Lp ℂ 2 (volume.restrict (piCube 1)) :=
  (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) •
    expRestrictLp (piCube 1) (EuclideanSpace.single 0 t)

theorem exp1DLp_def (t : ℝ) :
    exp1DLp t = (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) •
      expRestrictLp (piCube 1) (EuclideanSpace.single 0 t) :=
  rfl

/-- `baileyFourierRestrictIso` maps `exp1DLp t` to `sincShiftPW (EuclideanSpace.single 0 t)`
(`(2π)^{-1/2} ℱ(f_t)(x) = sinc(π(x - t))`, `main.tex:756, 794`). -/
theorem baileyFourierRestrictIso_exp1DLp (t : ℝ) :
    baileyFourierRestrictIso (piCube 1) (measurableSet_piCube 1) (exp1DLp t) =
      sincShiftPW (EuclideanSpace.single 0 t) := by
  rw [exp1DLp_def, map_smul, baileyFourierRestrictIso_apply, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity),
    show -(1 : ℝ) / 2 + -((1 : ℕ) : ℝ) / 2 = -((1 : ℕ) : ℝ) by norm_num]
  exact (scalarKer_eq_baileyFourierRestrictEquiv (measurableSet_piCube 1)
    (EuclideanSpace.single 0 t)).symm

private lemma zLatticeVec_finOne_single (n : ℤ) :
    zLatticeVec (fun _ : Fin 1 ↦ n) = EuclideanSpace.single (0 : Fin 1) (n : ℝ) := by
  ext i
  fin_cases i
  simp [zLatticeVec_apply, EuclideanSpace.single]

lemma exp1DLp_intCast_eq_piCube_exp (n : ℤ) :
    exp1DLp (n : ℝ) = piCube_exp_hilbertBasis 1 (fun _ : Fin 1 ↦ n) := by
  rw [piCube_exp_hilbertBasis_apply, zLatticeVec_finOne_single, exp1DLp_def]
  norm_num

lemma orthonormal_exp1DLp_int :
    Orthonormal ℂ (fun n : ℤ ↦ exp1DLp (n : ℝ)) := by
  have heq : (fun n : ℤ ↦ exp1DLp (n : ℝ)) =
      (piCube_exp_hilbertBasis 1) ∘ (Equiv.funUnique (Fin 1) ℤ).symm :=
    funext exp1DLp_intCast_eq_piCube_exp
  rw [heq]
  exact (piCube_exp_hilbertBasis 1).orthonormal.comp _
    (Equiv.funUnique (Fin 1) ℤ).symm.injective

lemma top_le_span_exp1DLp_int :
    ⊤ ≤ (Submodule.span ℂ (Set.range fun n : ℤ ↦ exp1DLp (n : ℝ))).topologicalClosure := by
  have hrange : Set.range (fun n : ℤ ↦ exp1DLp (n : ℝ)) =
      Set.range (piCube_exp_hilbertBasis 1) := by
    have heq : (fun n : ℤ ↦ exp1DLp (n : ℝ)) =
        (piCube_exp_hilbertBasis 1) ∘ (Equiv.funUnique (Fin 1) ℤ).symm :=
      funext exp1DLp_intCast_eq_piCube_exp
    rw [heq, (Equiv.funUnique (Fin 1) ℤ).symm.surjective.range_comp]
  rw [hrange]
  exact (piCube_exp_hilbertBasis 1).dense_span.ge

/-- `ℤ`-indexed standard exponential orthonormal basis `e_n(x) = (2π)^{-1/2} e^{i n x}` of
`L²([-π, π]^1)`. -/
def exp1DHilbertBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (piCube 1))) :=
  HilbertBasis.mk orthonormal_exp1DLp_int top_le_span_exp1DLp_int

theorem exp1DHilbertBasis_apply (n : ℤ) :
    exp1DHilbertBasis n = exp1DLp (n : ℝ) := by
  rw [exp1DHilbertBasis]
  exact congrFun (HilbertBasis.coe_mk orthonormal_exp1DLp_int top_le_span_exp1DLp_int) n

/-- **Kadec's `1/4` Preframe Theorem** (`main.tex:725, 739, 850`): for any sequence `t : ℤ → ℝ`
with `∀ n : ℤ, |t n - n| ≤ D` and `0 ≤ D < 1/4`, there is a topological linear isomorphism
`L_op : L²([-π, π]^1) ≃L[ℂ] L²([-π, π]^1)` mapping `exp1DHilbertBasis n ↦ exp1DLp (t n)` with
`‖1 - L_op‖ ≤ 1 - cos(π D) + sin(π D) < 1`, and `(exp1DLp (t n))_{n ∈ ℤ}` is a Riesz basis of
`L²([-π, π]^1)` with bounds `(cos(π D) - sin(π D))^2` and `(2 - cos(π D) + sin(π D))^2`. -/
theorem kadec_quarter_preframe {t : ℤ → ℝ} {D : ℝ} (hD₀ : 0 ≤ D) (hD₁ : D < 1 / 4)
    (ht : ∀ n : ℤ, |t n - (n : ℝ)| ≤ D) :
    let θ : ℝ := 1 - Real.cos (Real.pi * D) + Real.sin (Real.pi * D)
    θ < 1 ∧
      (∃ L_op : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)),
        (∀ n : ℤ, L_op (exp1DHilbertBasis n) = exp1DLp (t n)) ∧
          ‖(1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
              L_op.toContinuousLinearMap‖ ≤ θ ∧
          ‖L_op.symm.toContinuousLinearMap‖ ≤ (1 - θ)⁻¹) ∧
      InnerProductSpace.IsRieszBasis ℂ (fun n : ℤ ↦ exp1DLp (t n))
        ((1 - θ) ^ 2) ((1 + θ) ^ 2) := by
  intro θ
  rcases eq_or_lt_of_le hD₀ with rfl | hD_pos
  · have hθ_zero : θ = 0 := by dsimp only [θ]; simp
    have ht_eq : ∀ n : ℤ, t n = (n : ℝ) := fun n ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (ht n))
    obtain ⟨⟨e, he_coe, he_b, he_symm⟩, hrb⟩ :=
      exists_cle_and_isRieszBasis_of_norm_sub_le exp1DHilbertBasis 0 (fun n : ℤ ↦ exp1DLp (t n))
        le_rfl zero_lt_one (by simp) (fun n ↦ by rw [ht_eq n, ← exp1DHilbertBasis_apply]; simp)
    rw [hθ_zero]
    refine ⟨zero_lt_one, ⟨e, he_b, ?_, he_symm⟩, hrb⟩
    change ‖(1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
      (e : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))‖ ≤ 0
    rw [he_coe]; simp
  · have hD_lt : sunZhouBound 1 D < 1 := sunZhou_bound_lt_one_finOne hD_pos hD₁
    have hθ_eq : sunZhouBound 1 D = θ := by
      rw [sunZhouBound_eq_sinc 1 hD_pos.ne', pow_one, pow_one]; ring
    let a : (Fin 1 → ℤ) → EuclideanSpace ℝ (Fin 1) :=
      fun m ↦ EuclideanSpace.single 0 (t (m 0))
    have ha : ∀ m : Fin 1 → ℤ, ‖WithLp.ofLp (a m - zLatticeVec m)‖ ≤ D := fun m ↦ by
      have hm_eq : m = fun _ : Fin 1 ↦ m 0 := by ext i; fin_cases i; rfl
      rw [pi_norm_le_iff_of_nonneg hD_pos.le]
      intro i
      fin_cases i
      dsimp only [a]
      rw [hm_eq, zLatticeVec_finOne_single]
      simpa [Real.norm_eq_abs, EuclideanSpace.single] using ht (m 0)
    obtain ⟨⟨e, he_b, he_norm, he_symm⟩, hrb_fin⟩ :=
      sunZhou_preframe_equiv hD_pos hD₁ hD_lt ha
    rw [hθ_eq] at hD_lt he_norm he_symm hrb_fin
    refine ⟨hD_lt, ⟨e, fun n ↦ ?_, he_norm, he_symm⟩, ?_⟩
    · rw [exp1DHilbertBasis_apply, exp1DLp_intCast_eq_piCube_exp, he_b]
      simp [a, exp1DLp_def]
    · let eqv : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
      have hv_comp : (fun n : ℤ ↦ exp1DLp (t n)) =
          (fun m : Fin 1 → ℤ ↦
            (((2 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) : ℝ) : ℂ) • expRestrictLp (piCube 1) (a m)) ∘
            eqv.symm := by
        ext1 n
        dsimp only [Function.comp_apply, exp1DLp_def, a]
        norm_num; rfl
      rw [hv_comp, InnerProductSpace.isRieszBasis_comp_equiv_iff]
      exact hrb_fin

/-- **Kadec's `1/4` Theorem** (`main.tex:725, 739`): if `|t_n - n| ≤ D` for all `n ∈ ℤ` with
`0 ≤ D < 1/4`, then `((2π)^{-1/2} e^{i t_n x})_{n ∈ ℤ}` is a Riesz basis of `L²([-π, π]^1)`. -/
theorem kadec_quarter_rieszBasis {t : ℤ → ℝ} {D : ℝ} (hD₀ : 0 ≤ D) (hD₁ : D < 1 / 4)
    (ht : ∀ n : ℤ, |t n - (n : ℝ)| ≤ D) :
    let θ : ℝ := 1 - Real.cos (Real.pi * D) + Real.sin (Real.pi * D)
    InnerProductSpace.IsRieszBasis ℂ (fun n : ℤ ↦ exp1DLp (t n))
      ((1 - θ) ^ 2) ((1 + θ) ^ 2) :=
  (kadec_quarter_preframe hD₀ hD₁ ht).2.2

end KadecQuarterTheorem

end Papers.arxiv_1009_2043
