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

public import Papers.arxiv_1009_2043.Section5a

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 6 (Part 1): Corollary 6.1 and Kadec's One-Dimensional Fourier Expansion

Formalizes the Paley–Wiener / Neumann perturbation criterion, Corollary 6.1 (`\label{kadeclike}`),
the Sun–Zhou perturbation constant `sunZhouBound`, and Kadec's one-dimensional orthogonal Fourier
expansions (`main.tex:727`) from Section 6 (`\label{S:5}`, lines 712–735) of Benjamin Aaron
Bailey, *Sampling and Recovery of Multidimensional Bandlimited Functions via Frames*,
`arXiv:1009.2043`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-1009.2043».exists_cle_and_isRieszBasis_of_norm_sub_le`: Paley–Wiener / Neumann
  perturbation isomorphism and `(1 - θ)^2, (1 + θ)^2` Riesz-basis bounds.
* `Papers.«arxiv-1009.2043».kadeclike_rieszBasis`: Corollary 6.1 (`\label{kadeclike}`, equation
  `\label{ineq}`, `main.tex:716–722`).
* `Papers.«arxiv-1009.2043».sunZhouBound`: the multidimensional perturbation constant `D_d(L)`
  (`main.tex:734`).
* `Papers.«arxiv-1009.2043».hasSum_kadec_cos`, `Papers.«arxiv-1009.2043».hasSum_kadec_cos_abs`,
  `Papers.«arxiv-1009.2043».hasSum_kadec_sin`, `Papers.«arxiv-1009.2043».hasSum_kadec_sin_abs`:
  Kadec's expansion of `e^{i δ x}` with respect to `{1, cos(n x), sin((n - 1/2) x)}_{n ∈ ℕ}` on
  `[-π, π]` (`main.tex:727`) and exact coefficient-sum evaluations at `x = π`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_1009_2043

/-! ### 1. Paley–Wiener Perturbation Criterion and Corollary 6.1 (`\label{kadeclike}`) -/

section KadeclikeCorollary

lemma ae_ball_finset_aux {ι α : Type*} [MeasurableSpace α] {μ : Measure α} (F : Finset ι)
    {P : α → ι → Prop} (h : ∀ i ∈ F, ∀ᵐ x ∂μ, P x i) :
    ∀ᵐ x ∂μ, ∀ i ∈ F, P x i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact .of_forall fun _ i hi ↦ absurd hi (Finset.notMem_empty i)
  | insert i F' _ ih =>
      have hi_ae := h i (Finset.mem_insert_self i F')
      have hF_ae := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
      filter_upwards [hi_ae, hF_ae] with x hx1 hx2 j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hx1
      · exact hx2 j hj'

lemma norm_sq_sum_smul_orthonormal_finset {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ι → H} (hv : Orthonormal ℂ v) (F : Finset ι) (c : ι → ℂ) :
    ‖∑ k ∈ F, c k • v k‖ ^ 2 = ∑ k ∈ F, ‖c k‖ ^ 2 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert k F' hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
      have horth_sum : ⟪c k • v k, ∑ m ∈ F', c m • v m⟫_ℂ = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hne : k ≠ m := fun h ↦ hk (h ▸ hm)
        rw [inner_smul_left, inner_smul_right, hv.2 hne, mul_zero, mul_zero]
      have horth_symm : ⟪∑ m ∈ F', c m • v m, c k • v k⟫_ℂ = 0 := by
        rw [← inner_conj_symm, horth_sum, map_zero]
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_add_left, inner_add_right, inner_add_right,
        horth_sum, horth_symm, add_zero, zero_add, map_add, inner_self_eq_norm_sq,
        inner_self_eq_norm_sq, norm_smul, hv.1 k, mul_one]

/-- **Paley–Wiener / Neumann Perturbation Criterion**: if `b : HilbertBasis ι ℂ H` is an
orthonormal basis of a complete complex Hilbert space `H`, `T : H →L[ℂ] H` satisfies
`‖T‖ ≤ θ < 1` (`0 ≤ θ`), and `v : ι → H` satisfies `T (b i) = b i - v i` for all `i : ι`, then
`1 - T` is a topological linear isomorphism `e : H ≃L[ℂ] H` mapping `b i ↦ v i` with
`‖e.symm‖ ≤ (1 - θ)⁻¹`, and `v` is a Riesz basis of `H` with bounds `(1 - θ)^2` and `(1 + θ)^2`. -/
theorem exists_cle_and_isRieszBasis_of_norm_sub_le {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H)
    (v : ι → H) {θ : ℝ} (_hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (hT_norm : ‖T‖ ≤ θ)
    (hT_basis : ∀ i : ι, T (b i) = b i - v i) :
    (∃ e : H ≃L[ℂ] H, (e : H →L[ℂ] H) = 1 - T ∧ (∀ i : ι, e (b i) = v i) ∧
      ‖(e.symm : H →L[ℂ] H)‖ ≤ (1 - θ)⁻¹) ∧
      InnerProductSpace.IsRieszBasis ℂ v ((1 - θ) ^ 2) ((1 + θ) ^ 2) := by
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hlow : ∀ x : H, (1 - θ) * ‖x‖ ≤ ‖(1 - T) x‖ := fun x ↦ by
    have h1 : ‖x‖ ≤ ‖x - T x‖ + ‖T x‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - T x) (T x)
    have h2 : ‖T x‖ ≤ θ * ‖x‖ := (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT_norm
      (norm_nonneg x))
    rw [sub_apply, one_apply_eq_self]
    linarith
  have hhigh : ∀ x : H, ‖(1 - T) x‖ ≤ (1 + θ) * ‖x‖ := fun x ↦ by
    have h1 : ‖x - T x‖ ≤ ‖x‖ + ‖T x‖ := norm_sub_le x (T x)
    have h2 : ‖T x‖ ≤ θ * ‖x‖ := (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right hT_norm
      (norm_nonneg x))
    rw [sub_apply, one_apply_eq_self]
    linarith
  let u : (H →L[ℂ] H)ˣ := Units.oneSub T (hT_norm.trans_lt hθ₁)
  have hu_val : u.val = 1 - T := Units.val_oneSub T (hT_norm.trans_lt hθ₁)
  let e : H ≃L[ℂ] H := ContinuousLinearEquiv.equivOfInverse u.val u.inv
    (fun x ↦ DFunLike.congr_fun u.inv_val x) (fun x ↦ DFunLike.congr_fun u.val_inv x)
  have he_coe : (e : H →L[ℂ] H) = 1 - T := hu_val
  have he_basis : ∀ i : ι, e (b i) = v i := fun i ↦ by
    change u.val (b i) = v i
    rw [hu_val, sub_apply, one_apply_eq_self, hT_basis i, sub_sub_cancel]
  have he_symm_norm : ‖(e.symm : H →L[ℂ] H)‖ ≤ (1 - θ)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr h1mθ_pos.le) fun y ↦ ?_
    have hy : (1 - T) (e.symm y) = y := by
      rw [← he_coe]
      exact e.apply_symm_apply y
    have hle := hlow (e.symm y)
    rw [hy] at hle
    exact (le_inv_mul_iff₀ h1mθ_pos).mpr hle
  refine ⟨⟨e, he_coe, he_basis, he_symm_norm⟩, ?_⟩
  rw [InnerProductSpace.isRieszBasis_iff]
  refine ⟨?_, ?_⟩
  · classical
    refine InnerProductSpace.isRieszSequence_iff_finset.mpr
      ⟨sq_pos_of_pos h1mθ_pos,
        pow_le_pow_left₀ h1mθ_pos.le (by linarith [norm_nonneg T, hT_norm]) 2, fun s c ↦ ?_⟩
    let w : H := ∑ i ∈ s, c i • b i
    have hw_sq : ‖w‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 :=
      norm_sq_sum_smul_orthonormal_finset b.orthonormal s c
    have hTw : (1 - T) w = ∑ i ∈ s, c i • v i := by
      rw [← he_coe]
      change e (∑ i ∈ s, c i • b i) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, he_basis i]
    refine ⟨?_, ?_⟩
    · calc (1 - θ) ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2
          = ((1 - θ) * ‖w‖) ^ 2 := by rw [mul_pow, hw_sq]
        _ ≤ ‖(1 - T) w‖ ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg h1mθ_pos.le (norm_nonneg w)) (hlow w) 2
        _ = ‖∑ i ∈ s, c i • v i‖ ^ 2 := by rw [hTw]
    · calc ‖∑ i ∈ s, c i • v i‖ ^ 2
          = ‖(1 - T) w‖ ^ 2 := by rw [← hTw]
        _ ≤ ((1 + θ) * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hhigh w) 2
        _ = (1 + θ) ^ 2 * ∑ i ∈ s, ‖c i‖ ^ 2 := by rw [mul_pow, hw_sq]
  · have himg : (e '' (Submodule.span ℂ (Set.range b) : Set H)) ⊆
        (Submodule.span ℂ (Set.range v) : Set H) := by
      rintro _ ⟨x, hx, rfl⟩
      induction hx using Submodule.span_induction with
      | mem _ hmem =>
          obtain ⟨i, rfl⟩ := hmem
          rw [he_basis i]
          exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r x₁ _ ih₁ => rw [map_smul]; exact Submodule.smul_mem _ r ih₁
    have hdense_b : Dense (Submodule.span ℂ (Set.range b) : Set H) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
    exact (e.surjective.denseRange.dense_image e.continuous hdense_b).mono himg

/-- **Corollary 6.1** (`\label{kadeclike}`, equation `\label{ineq}`, `main.tex:716–722`):
for `0 < d`, any bijection `n_k : ℕ → (Fin d → ℤ)`, and nodes `t_k : ℕ → ℝ^d` satisfying
`‖t_k k - zLatticeVec (n_k k)‖_∞ ≤ L` with `0 ≤ L < ln 2 / (π d)`, the exponential system
`f_k(x) = (2π)^{-d/2} e^{i ⟪t_k, x⟫}` (`baileyPerturbedExp t_k`) is a Riesz basis for
`L²([-π, π]^d)` with bounds `(2 - exp (π d L))^2` and `exp (2 π d L)`. -/
theorem kadeclike_rieszBasis {d : ℕ} (hd : 0 < d) {n_k : ℕ → (Fin d → ℤ)}
    (hn : Function.Bijective n_k) {t_k : ℕ → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hL₀ : 0 ≤ L) (hL_lt : L < Real.log 2 / (Real.pi * (d : ℝ)))
    (hL : ∀ k : ℕ, ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖ ≤ L) :
    let θ : ℝ := Real.exp (Real.pi * (d : ℝ) * L) - 1
    InnerProductSpace.IsRieszBasis ℂ (baileyPerturbedExp t_k)
      ((1 - θ) ^ 2) ((1 + θ) ^ 2) := by
  intro θ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpid_pos : 0 < Real.pi * (d : ℝ) := mul_pos Real.pi_pos hd_pos
  have hprod_lt : Real.pi * (d : ℝ) * L < Real.log 2 := by
    have hmul := mul_lt_mul_of_pos_left hL_lt hpid_pos
    rwa [mul_div_cancel₀ _ hpid_pos.ne'] at hmul
  have hexp_lt : Real.exp (Real.pi * (d : ℝ) * L) < 2 := by
    calc Real.exp (Real.pi * (d : ℝ) * L) < Real.exp (Real.log 2) :=
          Real.exp_lt_exp.mpr hprod_lt
      _ = 2 := Real.exp_log two_pos
  have hθ₀ : 0 ≤ θ := by
    dsimp only [θ]
    linarith [Real.one_le_exp (by positivity : 0 ≤ Real.pi * (d : ℝ) * L)]
  have hθ₁ : θ < 1 := by dsimp only [θ]; linarith
  have hT_norm : ‖perturbationDiffOp hn t_k‖ ≤ θ := norm_perturbationDiffOp_le hn hL₀ hL
  have hT_basis : ∀ k : ℕ,
      perturbationDiffOp hn t_k (baileyLatticeHilbertBasis hn k) =
        baileyLatticeHilbertBasis hn k - baileyPerturbedExp t_k k := fun k ↦ by
    rw [baileyLatticeHilbertBasis_apply hn k]
    exact perturbationDiffOp_apply_basis hn hL₀ hL k
  exact (exists_cle_and_isRieszBasis_of_norm_sub_le (baileyLatticeHilbertBasis hn)
    (perturbationDiffOp hn t_k) (baileyPerturbedExp t_k) hθ₀ hθ₁ hT_norm hT_basis).2

end KadeclikeCorollary

/-! ### 2. Sun–Zhou Constant and Kadec's 1D Orthogonal Expansion (`main.tex:727–734`) -/

section KadecOneDimExpansion

/-- Sun–Zhou multidimensional perturbation constant (`main.tex:734`):
`D_d(L) = (1 - cos(π L) + sin(π L) + sin(π L)/(π L))^d - (sin(π L)/(π L))^d`. -/
def sunZhouBound (d : ℕ) (L : ℝ) : ℝ :=
  (1 - Real.cos (Real.pi * L) + Real.sin (Real.pi * L) +
    Real.sin (Real.pi * L) / (Real.pi * L)) ^ d -
    (Real.sin (Real.pi * L) / (Real.pi * L)) ^ d

theorem sunZhouBound_def (d : ℕ) (L : ℝ) :
    sunZhouBound d L =
      (1 - Real.cos (Real.pi * L) + Real.sin (Real.pi * L) +
        Real.sin (Real.pi * L) / (Real.pi * L)) ^ d -
        (Real.sin (Real.pi * L) / (Real.pi * L)) ^ d :=
  rfl

theorem sunZhouBound_eq_sinc (d : ℕ) {L : ℝ} (hL : L ≠ 0) :
    sunZhouBound d L =
      (1 - Real.cos (Real.pi * L) + Real.sin (Real.pi * L) + Real.sinc (Real.pi * L)) ^ d -
        (Real.sinc (Real.pi * L)) ^ d := by
  have hpiL : Real.pi * L ≠ 0 := mul_ne_zero Real.pi_ne_zero hL
  rw [sunZhouBound_def, Real.sinc_of_ne_zero hpiL]

private noncomputable def kadecEvenFun (δ v : ℝ) : ℂ :=
  (Real.cos (2 * Real.pi * δ * v) : ℂ)

private noncomputable def kadecEvenCircle (δ : ℝ) : C(UnitAddCircle, ℂ) where
  toFun := AddCircle.liftIoc (1 : ℝ) (-1 / 2) (kadecEvenFun δ)
  continuous_toFun := by
    refine AddCircle.liftIoc_continuous ?_
      (Continuous.continuousOn (by unfold kadecEvenFun; fun_prop))
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    dsimp only [kadecEvenFun]
    congr 1
    rw [show 2 * Real.pi * δ * (-1 / 2) = -(2 * Real.pi * δ * (1 / 2)) by ring, Real.cos_neg]

private lemma exp_int_pi_I_aux (k : ℤ) :
    Complex.exp ((k : ℂ) * Real.pi * Complex.I) = (-1 : ℂ) ^ k := by
  rw [mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma neg_one_zpow_neg_aux (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma fourierCoeff_kadecEvenCircle_zero (δ : ℝ) :
    fourierCoeff (kadecEvenCircle δ) 0 = (Real.sinc (Real.pi * δ) : ℂ) := by
  change fourierCoeff (AddCircle.liftIoc (1 : ℝ) (-1 / 2) (kadecEvenFun δ)) 0 = _
  rw [fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
  have hlen : (-1 / 2 + (1 : ℝ)) - (-1 / 2) = 1 := by norm_num
  have hend : (-1 / 2 : ℝ) + (1 : ℝ) = 1 / 2 := by norm_num
  rw [hlen, div_one, one_smul, hend]
  have hint_eq : ∀ v : ℝ,
      fourier (-(0 : ℤ)) (v : UnitAddCircle) • kadecEvenFun δ v =
        (Real.cos (2 * Real.pi * δ * v) : ℂ) := fun v ↦ by
    rw [neg_zero, fourier_zero, one_smul, kadecEvenFun]
  rcases eq_or_ne δ 0 with rfl | hδ
  · rw [mul_zero, Real.sinc_zero]
    have hc1 : ∀ v : ℝ, (Real.cos (2 * Real.pi * 0 * v) : ℂ) = 1 := fun v ↦ by simp
    refine (intervalIntegral.integral_congr fun v _ ↦ (hint_eq v).trans (hc1 v)).trans ?_
    simp; norm_num
  · have hpiδ : Real.pi * δ ≠ 0 := mul_ne_zero Real.pi_ne_zero hδ
    have h2piδ_c : (2 * Real.pi * δ : ℂ) ≠ 0 := by
      rw [mul_assoc]
      exact_mod_cast mul_ne_zero two_ne_zero hpiδ
    let F : ℝ → ℂ := fun v ↦ (Real.sin (2 * Real.pi * δ * v) : ℂ) / (2 * Real.pi * δ : ℂ)
    have hderiv : ∀ v ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt F (Real.cos (2 * Real.pi * δ * v) : ℂ) v := by
      intro v _
      have hd_real : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * δ * x))
          (Real.cos (2 * Real.pi * δ * v) * (2 * Real.pi * δ)) v :=
        (((hasDerivAt_id v).const_mul (2 * Real.pi * δ)).sin).congr_deriv (by simp)
      have hd_c : HasDerivAt (fun x : ℝ ↦ (Real.sin (2 * Real.pi * δ * x) : ℂ))
          ((Real.cos (2 * Real.pi * δ * v) * (2 * Real.pi * δ) : ℝ) : ℂ) v :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v hd_real
      refine (hd_c.div_const (2 * Real.pi * δ : ℂ)).congr_deriv ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      exact mul_div_cancel_right₀ _ h2piδ_c
    have hf_int : IntervalIntegrable
        (fun v : ℝ ↦ (Real.cos (2 * Real.pi * δ * v) : ℂ)) volume (-1 / 2) (1 / 2) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    refine ((intervalIntegral.integral_congr fun v _ ↦ hint_eq v).trans
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf_int)).trans ?_
    rw [Real.sinc_of_ne_zero hpiδ]
    dsimp only [F]
    have hs_pos : 2 * Real.pi * δ * (1 / 2) = Real.pi * δ := by ring
    have hs_neg : 2 * Real.pi * δ * (-1 / 2) = -(Real.pi * δ) := by ring
    rw [hs_pos, hs_neg, Real.sin_neg]
    have hpiδ_c : ((Real.pi * δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpiδ
    simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul] at hpiδ_c ⊢
    field_simp [hpiδ_c, h2piδ_c]
    ring

private lemma fourierCoeff_kadecEvenCircle_ne_zero {δ : ℝ} (hδ : |δ| < 1) {k : ℤ} (hk : k ≠ 0) :
    fourierCoeff (kadecEvenCircle δ) k =
      ((-1 : ℂ) ^ (k + 1)) *
        (((δ * Real.sin (Real.pi * δ) / (Real.pi * ((k : ℝ) ^ 2 - δ ^ 2)) : ℝ) : ℂ)) := by
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hsq_pos : 0 < (k : ℝ) ^ 2 - δ ^ 2 := by
    have hlt : δ ^ 2 < (k : ℝ) ^ 2 := by
      rw [← sq_abs δ, ← sq_abs (k : ℝ)]
      exact pow_lt_pow_left₀ (hδ.trans_le hk_abs) (abs_nonneg _) two_ne_zero
    linarith
  have hd1 : δ - (k : ℝ) ≠ 0 := fun h ↦ by
    have heq : δ = (k : ℝ) := sub_eq_zero.mp h
    linarith [heq ▸ hδ, hk_abs, le_abs_self (k : ℝ), neg_le_abs (k : ℝ)]
  have hd2 : δ + (k : ℝ) ≠ 0 := fun h ↦ by
    have heq : δ = -(k : ℝ) := eq_neg_of_add_eq_zero_left h
    have habs : |δ| = |(k : ℝ)| := by rw [heq, abs_neg]
    linarith
  change fourierCoeff (AddCircle.liftIoc (1 : ℝ) (-1 / 2) (kadecEvenFun δ)) k = _
  rw [fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
  have hlen : (-1 / 2 + (1 : ℝ)) - (-1 / 2) = 1 := by norm_num
  have hend : (-1 / 2 : ℝ) + (1 : ℝ) = 1 / 2 := by norm_num
  rw [hlen, div_one, one_smul, hend]
  let α₁ : ℝ := 2 * Real.pi * (δ - (k : ℝ))
  let α₂ : ℝ := -2 * Real.pi * (δ + (k : ℝ))
  have hα₁ : (α₁ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) hd1)
  have hα₂ : (α₂ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (by linarith [Real.pi_pos]) hd2)
  let f : ℝ → ℂ := fun v ↦
    (1 / 2 : ℂ) * (Complex.exp (Complex.I * (α₁ : ℂ) * (v : ℂ)) +
      Complex.exp (Complex.I * (α₂ : ℂ) * (v : ℂ)))
  let F : ℝ → ℂ := fun v ↦
    (1 / 2 : ℂ) * (Complex.exp (Complex.I * (α₁ : ℂ) * (v : ℂ)) / (Complex.I * (α₁ : ℂ)) +
      Complex.exp (Complex.I * (α₂ : ℂ) * (v : ℂ)) / (Complex.I * (α₂ : ℂ)))
  have hint_eq : ∀ v : ℝ,
      fourier (-k) (v : UnitAddCircle) • kadecEvenFun δ v = f v := fun v ↦ by
    rw [fourier_coe_apply, smul_eq_mul, Complex.ofReal_one, div_one]
    dsimp only [kadecEvenFun, f, α₁, α₂]
    rw [Complex.ofReal_cos, Complex.cos]
    have he1 : Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (v : ℂ)) *
        Complex.exp (((2 * Real.pi * δ * v : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((2 * Real.pi * (δ - (k : ℝ)) : ℝ) : ℂ) * (v : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (v : ℂ)) *
        Complex.exp (-((2 * Real.pi * δ * v : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I * ((-2 * Real.pi * (δ + (k : ℝ)) : ℝ) : ℂ) * (v : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (v : ℂ)) *
            ((Complex.exp (((2 * Real.pi * δ * v : ℝ) : ℂ) * Complex.I) +
              Complex.exp (-((2 * Real.pi * δ * v : ℝ) : ℂ) * Complex.I)) / 2)
        = (1 / 2 : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (v : ℂ)) *
            Complex.exp (((2 * Real.pi * δ * v : ℝ) : ℂ) * Complex.I) +
            Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (v : ℂ)) *
            Complex.exp (-((2 * Real.pi * δ * v : ℝ) : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [he1, he2]
  have hderiv : ∀ v ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt F (f v) v := fun v _ ↦ by
    have hd_a1 := (((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul
      (Complex.I * (α₁ : ℂ))).cexp.div_const (Complex.I * (α₁ : ℂ)))
    have hd_a2 := (((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul
      (Complex.I * (α₂ : ℂ))).cexp.div_const (Complex.I * (α₂ : ℂ)))
    refine ((hd_a1.add hd_a2).const_mul (1 / 2 : ℂ)).congr_deriv ?_
    dsimp only [f]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
    have hI1 : Complex.I * (α₁ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hα₁
    have hI2 : Complex.I * (α₂ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hα₂
    rw [mul_div_cancel_right₀ _ hI1, mul_div_cancel_right₀ _ hI2]
  have hf_int : IntervalIntegrable f volume (-1 / 2) (1 / 2) :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  refine ((intervalIntegral.integral_congr fun v _ ↦ hint_eq v).trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf_int)).trans ?_
  have he1_pos : Complex.exp (Complex.I * (α₁ : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
      (-1 : ℂ) ^ k * Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) := by
    have ha : Complex.I * (α₁ : ℂ) * ((1 / 2 : ℝ) : ℂ) =
        ((-k : ℤ) : ℂ) * Real.pi * Complex.I + ((Real.pi * δ : ℝ) : ℂ) * Complex.I := by
      dsimp only [α₁]; push_cast; ring
    rw [ha, Complex.exp_add, exp_int_pi_I_aux (-k), neg_one_zpow_neg_aux k]
  have he1_neg : Complex.exp (Complex.I * (α₁ : ℂ) * ((-1 / 2 : ℝ) : ℂ)) =
      (-1 : ℂ) ^ k * Complex.exp (-(((Real.pi * δ : ℝ) : ℂ) * Complex.I)) := by
    have ha : Complex.I * (α₁ : ℂ) * ((-1 / 2 : ℝ) : ℂ) =
        (k : ℂ) * Real.pi * Complex.I + -(((Real.pi * δ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [α₁]; push_cast; ring
    rw [ha, Complex.exp_add, exp_int_pi_I_aux k]
  have he2_pos : Complex.exp (Complex.I * (α₂ : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
      (-1 : ℂ) ^ k * Complex.exp (-(((Real.pi * δ : ℝ) : ℂ) * Complex.I)) := by
    have ha : Complex.I * (α₂ : ℂ) * ((1 / 2 : ℝ) : ℂ) =
        ((-k : ℤ) : ℂ) * Real.pi * Complex.I + -(((Real.pi * δ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [α₂]; push_cast; ring
    rw [ha, Complex.exp_add, exp_int_pi_I_aux (-k), neg_one_zpow_neg_aux k]
  have he2_neg : Complex.exp (Complex.I * (α₂ : ℂ) * ((-1 / 2 : ℝ) : ℂ)) =
      (-1 : ℂ) ^ k * Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) := by
    have ha : Complex.I * (α₂ : ℂ) * ((-1 / 2 : ℝ) : ℂ) =
        (k : ℂ) * Real.pi * Complex.I + ((Real.pi * δ : ℝ) : ℂ) * Complex.I := by
      dsimp only [α₂]; push_cast; ring
    rw [ha, Complex.exp_add, exp_int_pi_I_aux k]
  have hsin_diff : Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-(((Real.pi * δ : ℝ) : ℂ) * Complex.I)) =
      2 * Complex.I * (Real.sin (Real.pi * δ) : ℂ) := by
    have hp := Complex.exp_mul_I ((Real.pi * δ : ℝ) : ℂ)
    have hn := Complex.exp_mul_I (-((Real.pi * δ : ℝ) : ℂ))
    rw [neg_mul] at hn
    rw [hp, hn, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hexp_sub : Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (-(((Real.pi * δ : ℝ) : ℂ) * Complex.I)) +
        2 * Complex.I * (Real.sin (Real.pi * δ) : ℂ) := by
    linear_combination hsin_diff
  dsimp only [F]
  rw [he1_pos, he1_neg, he2_pos, he2_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one,
    hexp_sub]
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq_c : (((k : ℝ) ^ 2 - δ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  have hd1c : (δ : ℂ) - (k : ℂ) ≠ 0 := by exact_mod_cast hd1
  have hd2c : (δ : ℂ) + (k : ℂ) ≠ 0 := by exact_mod_cast hd2
  have hIc : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  dsimp only [α₁, α₂]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_intCast,
    Complex.ofReal_ofNat] at hsq_c ⊢
  field_simp [hd1c, hd2c, hpi_c, hsq_c, hIc]
  ring

private noncomputable def kadecOddFun (δ v : ℝ) : ℂ :=
  Complex.I * Complex.exp (-Complex.I * Real.pi * (v : ℂ)) * (Real.sin (2 * Real.pi * δ * v) : ℂ)

private lemma kadecOddFun_pos_half (δ : ℝ) :
    kadecOddFun δ (1 / 2) = (Real.sin (Real.pi * δ) : ℂ) := by
  dsimp only [kadecOddFun]
  have he : Complex.exp (-Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ)) = -Complex.I := by
    have ha : -Complex.I * Real.pi * ((1 / 2 : ℝ) : ℂ) =
        -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  rw [he, show 2 * Real.pi * δ * (1 / 2) = Real.pi * δ by ring]
  ring_nf; rw [Complex.I_sq]; ring

private lemma kadecOddFun_neg_half (δ : ℝ) :
    kadecOddFun δ (-1 / 2) = (Real.sin (Real.pi * δ) : ℂ) := by
  dsimp only [kadecOddFun]
  have he : Complex.exp (-Complex.I * Real.pi * ((-1 / 2 : ℝ) : ℂ)) = Complex.I := by
    have ha : -Complex.I * Real.pi * ((-1 / 2 : ℝ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha, Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  rw [he, show 2 * Real.pi * δ * (-1 / 2) = -(Real.pi * δ) by ring, Real.sin_neg,
    Complex.ofReal_neg]
  ring_nf; rw [Complex.I_sq]; ring

private noncomputable def kadecOddCircle (δ : ℝ) : C(UnitAddCircle, ℂ) where
  toFun := AddCircle.liftIoc (1 : ℝ) (-1 / 2) (kadecOddFun δ)
  continuous_toFun := by
    refine AddCircle.liftIoc_continuous ?_
      (Continuous.continuousOn (by unfold kadecOddFun; fun_prop))
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, kadecOddFun_neg_half, kadecOddFun_pos_half]

private lemma half_int_abs_ge_half (k : ℤ) : (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2| := by
  rcases le_or_gt 0 k with hk | hk
  · have hk0 : (0 : ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_pos (by linarith)]; linarith
  · have hk1 : k ≤ -1 := Int.le_sub_one_of_lt hk
    have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
    rw [abs_of_neg (by linarith)]; linarith

private lemma fourierCoeff_kadecOddCircle {δ : ℝ} (hδ : |δ| < 1 / 2) (k : ℤ) :
    fourierCoeff (kadecOddCircle δ) k =
      ((-1 : ℂ) ^ k) *
        (((δ * Real.cos (Real.pi * δ) /
          (Real.pi * (((k : ℝ) + 1 / 2) ^ 2 - δ ^ 2)) : ℝ) : ℂ)) := by
  have hk_half := half_int_abs_ge_half k
  have hsq_pos : 0 < ((k : ℝ) + 1 / 2) ^ 2 - δ ^ 2 := by
    have hlt : δ ^ 2 < ((k : ℝ) + 1 / 2) ^ 2 := by
      rw [← sq_abs δ, ← sq_abs ((k : ℝ) + 1 / 2)]
      exact pow_lt_pow_left₀ (hδ.trans_le hk_half) (abs_nonneg _) two_ne_zero
    linarith
  have hd1 : δ - ((k : ℝ) + 1 / 2) ≠ 0 := fun h ↦ by
    have heq : δ = (k : ℝ) + 1 / 2 := sub_eq_zero.mp h
    linarith [heq ▸ hδ, hk_half, le_abs_self ((k : ℝ) + 1 / 2), neg_le_abs ((k : ℝ) + 1 / 2)]
  have hd2 : δ + ((k : ℝ) + 1 / 2) ≠ 0 := fun h ↦ by
    have heq : δ = -((k : ℝ) + 1 / 2) := eq_neg_of_add_eq_zero_left h
    have habs : |δ| = |(k : ℝ) + 1 / 2| := by rw [heq, abs_neg]
    linarith
  change fourierCoeff (AddCircle.liftIoc (1 : ℝ) (-1 / 2) (kadecOddFun δ)) k = _
  rw [fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral]
  have hlen : (-1 / 2 + (1 : ℝ)) - (-1 / 2) = 1 := by norm_num
  have hend : (-1 / 2 : ℝ) + (1 : ℝ) = 1 / 2 := by norm_num
  rw [hlen, div_one, one_smul, hend]
  let β₁ : ℝ := 2 * Real.pi * (δ - ((k : ℝ) + 1 / 2))
  let β₂ : ℝ := -2 * Real.pi * (δ + ((k : ℝ) + 1 / 2))
  have hβ₁ : (β₁ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) hd1)
  have hβ₂ : (β₂ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (by linarith [Real.pi_pos]) hd2)
  let f : ℝ → ℂ := fun v ↦
    (1 / 2 : ℂ) * (Complex.exp (Complex.I * (β₁ : ℂ) * (v : ℂ)) -
      Complex.exp (Complex.I * (β₂ : ℂ) * (v : ℂ)))
  let F : ℝ → ℂ := fun v ↦
    (1 / 2 : ℂ) * (Complex.exp (Complex.I * (β₁ : ℂ) * (v : ℂ)) / (Complex.I * (β₁ : ℂ)) -
      Complex.exp (Complex.I * (β₂ : ℂ) * (v : ℂ)) / (Complex.I * (β₂ : ℂ)))
  have hint_eq : ∀ v : ℝ,
      fourier (-k) (v : UnitAddCircle) • kadecOddFun δ v = f v := fun v ↦ by
    rw [fourier_coe_apply, smul_eq_mul, Complex.ofReal_one, div_one]
    dsimp only [kadecOddFun, f, β₁, β₂]
    rw [Complex.ofReal_sin, Complex.sin]
    have he1 : Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (v : ℂ)) *
        Complex.exp (-Complex.I * Real.pi * (v : ℂ)) *
        Complex.exp (((2 * Real.pi * δ * v : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I *
          ((2 * Real.pi * (δ - ((k : ℝ) + 1 / 2)) : ℝ) : ℂ) * (v : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (v : ℂ)) *
        Complex.exp (-Complex.I * Real.pi * (v : ℂ)) *
        Complex.exp (-((2 * Real.pi * δ * v : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Complex.I *
          ((-2 * Real.pi * (δ + ((k : ℝ) + 1 / 2)) : ℝ) : ℂ) * (v : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    calc Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (v : ℂ)) *
            (Complex.I * Complex.exp (-Complex.I * Real.pi * (v : ℂ)) *
              ((Complex.exp (-((2 * Real.pi * δ * v : ℝ) : ℂ) * Complex.I) -
                Complex.exp (((2 * Real.pi * δ * v : ℝ) : ℂ) * Complex.I)) * Complex.I / 2))
        = -(Complex.I ^ 2) * (1 / 2 : ℂ) *
            (Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (v : ℂ)) *
              Complex.exp (-Complex.I * Real.pi * (v : ℂ)) *
              Complex.exp (((2 * Real.pi * δ * v : ℝ) : ℂ) * Complex.I) -
            Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (v : ℂ)) *
              Complex.exp (-Complex.I * Real.pi * (v : ℂ)) *
              Complex.exp (-((2 * Real.pi * δ * v : ℝ) : ℂ) * Complex.I)) := by ring
      _ = _ := by rw [Complex.I_sq, neg_neg, one_mul, he1, he2]
  have hderiv : ∀ v ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt F (f v) v := fun v _ ↦ by
    have hd_b1 := (((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul
      (Complex.I * (β₁ : ℂ))).cexp.div_const (Complex.I * (β₁ : ℂ)))
    have hd_b2 := (((Complex.ofRealCLM.hasDerivAt (x := v)).const_mul
      (Complex.I * (β₂ : ℂ))).cexp.div_const (Complex.I * (β₂ : ℂ)))
    refine ((hd_b1.sub hd_b2).const_mul (1 / 2 : ℂ)).congr_deriv ?_
    dsimp only [f]
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
    have hI1 : Complex.I * (β₁ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hβ₁
    have hI2 : Complex.I * (β₂ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hβ₂
    rw [mul_div_cancel_right₀ _ hI1, mul_div_cancel_right₀ _ hI2]
  have hf_int : IntervalIntegrable f volume (-1 / 2) (1 / 2) :=
    Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  refine ((intervalIntegral.integral_congr fun v _ ↦ hint_eq v).trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf_int)).trans ?_
  have hexp_neg_i : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  have hexp_pos_i : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  have he1_pos : Complex.exp (Complex.I * (β₁ : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
      -Complex.I * (-1 : ℂ) ^ k * Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) := by
    have ha : Complex.I * (β₁ : ℂ) * ((1 / 2 : ℝ) : ℂ) =
        (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * Real.pi * Complex.I) +
          ((Real.pi * δ : ℝ) : ℂ) * Complex.I := by
      dsimp only [β₁]; push_cast; ring
    rw [ha, Complex.exp_add, Complex.exp_add, hexp_neg_i, exp_int_pi_I_aux (-k),
      neg_one_zpow_neg_aux k]
  have he1_neg : Complex.exp (Complex.I * (β₁ : ℂ) * ((-1 / 2 : ℝ) : ℂ)) =
      Complex.I * (-1 : ℂ) ^ k * Complex.exp (-(((Real.pi * δ : ℝ) : ℂ) * Complex.I)) := by
    have ha : Complex.I * (β₁ : ℂ) * ((-1 / 2 : ℝ) : ℂ) =
        (((Real.pi / 2 : ℝ) : ℂ) * Complex.I + (k : ℂ) * Real.pi * Complex.I) +
          -(((Real.pi * δ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [β₁]; push_cast; ring
    rw [ha, Complex.exp_add, Complex.exp_add, hexp_pos_i, exp_int_pi_I_aux k]
  have he2_pos : Complex.exp (Complex.I * (β₂ : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
      -Complex.I * (-1 : ℂ) ^ k * Complex.exp (-(((Real.pi * δ : ℝ) : ℂ) * Complex.I)) := by
    have ha : Complex.I * (β₂ : ℂ) * ((1 / 2 : ℝ) : ℂ) =
        (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * Real.pi * Complex.I) +
          -(((Real.pi * δ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [β₂]; push_cast; ring
    rw [ha, Complex.exp_add, Complex.exp_add, hexp_neg_i, exp_int_pi_I_aux (-k),
      neg_one_zpow_neg_aux k]
  have he2_neg : Complex.exp (Complex.I * (β₂ : ℂ) * ((-1 / 2 : ℝ) : ℂ)) =
      Complex.I * (-1 : ℂ) ^ k * Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) := by
    have ha : Complex.I * (β₂ : ℂ) * ((-1 / 2 : ℝ) : ℂ) =
        (((Real.pi / 2 : ℝ) : ℂ) * Complex.I + (k : ℂ) * Real.pi * Complex.I) +
          ((Real.pi * δ : ℝ) : ℂ) * Complex.I := by
      dsimp only [β₂]; push_cast; ring
    rw [ha, Complex.exp_add, Complex.exp_add, hexp_pos_i, exp_int_pi_I_aux k]
  have hcos_sum : Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) +
      Complex.exp (-(((Real.pi * δ : ℝ) : ℂ) * Complex.I)) =
      2 * (Real.cos (Real.pi * δ) : ℂ) := by
    have hp := Complex.exp_mul_I ((Real.pi * δ : ℝ) : ℂ)
    have hn := Complex.exp_mul_I (-((Real.pi * δ : ℝ) : ℂ))
    rw [neg_mul] at hn
    rw [hp, hn, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos]
    ring
  have hexp_add_eq : Complex.exp (((Real.pi * δ : ℝ) : ℂ) * Complex.I) =
      2 * (Real.cos (Real.pi * δ) : ℂ) -
        Complex.exp (-(((Real.pi * δ : ℝ) : ℂ) * Complex.I)) := by
    linear_combination hcos_sum
  dsimp only [F]
  rw [he1_pos, he1_neg, he2_pos, he2_neg, hexp_add_eq]
  set s_k : ℝ := ((k : ℝ) + 1 / 2) ^ 2 - δ ^ 2
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs_kc : (s_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  have hIc : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  simp only [Complex.ofReal_div, Complex.ofReal_mul]
  field_simp [hβ₁, hβ₂, hs_kc, hpi_c, hIc]
  dsimp only [β₁, β₂, s_k]
  push_cast
  ring

private lemma summable_kadecEven_nat {δ : ℝ} (hδ : |δ| < 1) :
    Summable fun m : ℕ ↦
      |δ * Real.sin (Real.pi * δ) / (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2))| := by
  have h1m : 0 < 1 - δ ^ 2 := by
    have hsq : δ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg δ]
    linarith
  let C : ℝ := 1 / (Real.pi * (1 - δ ^ 2))
  have hp2 : Summable fun m : ℕ ↦ C * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left C
  refine hp2.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun m ↦ ?_
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith
  have hden : (1 - δ ^ 2) * ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2 := by
    nlinarith [sq_nonneg δ]
  have hnum : |δ * Real.sin (Real.pi * δ)| ≤ 1 := by
    rw [abs_mul]
    calc |δ| * |Real.sin (Real.pi * δ)| ≤ 1 * 1 :=
          mul_le_mul hδ.le (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [abs_div, abs_of_pos (mul_pos Real.pi_pos (by nlinarith))]
  calc |δ * Real.sin (Real.pi * δ)| / (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2))
      ≤ 1 / (Real.pi * ((1 - δ ^ 2) * ((m + 1 : ℕ) : ℝ) ^ 2)) :=
        div_le_div₀ zero_le_one hnum (by positivity)
          (mul_le_mul_of_nonneg_left hden Real.pi_pos.le)
    _ = C * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
        dsimp only [C]
        have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [Real.pi_ne_zero, h1m.ne', hm_ne]

private lemma summable_fourierCoeff_kadecEvenCircle {δ : ℝ} (hδ : |δ| < 1) :
    Summable (fourierCoeff (kadecEvenCircle δ)) := by
  refine .of_norm ?_
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · rw [← summable_nat_add_iff 1]
    refine (summable_kadecEven_nat hδ).congr fun m ↦ ?_
    have hk : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [fourierCoeff_kadecEvenCircle_ne_zero hδ hk, norm_mul, norm_zpow, norm_neg, norm_one,
      one_zpow, one_mul, Complex.norm_real, Real.norm_eq_abs]
    push_cast; rfl
  · rw [← summable_nat_add_iff 1]
    refine (summable_kadecEven_nat hδ).congr fun m ↦ ?_
    have hk : -((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [fourierCoeff_kadecEvenCircle_ne_zero hδ hk, norm_mul, norm_zpow, norm_neg, norm_one,
      one_zpow, one_mul, Complex.norm_real, Real.norm_eq_abs]
    congr 2; push_cast; ring

private lemma summable_kadecOdd_nat {δ : ℝ} (hδ : |δ| < 1 / 2) :
    Summable fun m : ℕ ↦
      |δ * Real.cos (Real.pi * δ) / (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - δ ^ 2))| := by
  have h1m : 0 < 1 - 4 * δ ^ 2 := by
    have hsq : δ ^ 2 < 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg δ]
    linarith
  let C : ℝ := 4 / (Real.pi * (1 - 4 * δ ^ 2))
  have hp2 : Summable fun m : ℕ ↦ C * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left C
  refine hp2.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun m ↦ ?_
  have hm_half : ((m + 1 : ℕ) : ℝ) / 2 ≤ (m : ℝ) + 1 / 2 := by
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    push_cast; linarith
  have hsq_ge : ((m + 1 : ℕ) : ℝ) ^ 2 / 4 ≤ ((m : ℝ) + 1 / 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hm_half 2
    linarith [show (((m + 1 : ℕ) : ℝ) / 2) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 / 4 by ring]
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have hge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    nlinarith
  have hden : ((1 - 4 * δ ^ 2) / 4) * ((m + 1 : ℕ) : ℝ) ^ 2 ≤
      ((m : ℝ) + 1 / 2) ^ 2 - δ ^ 2 := by
    nlinarith [sq_nonneg δ]
  have hnum : |δ * Real.cos (Real.pi * δ)| ≤ 1 := by
    rw [abs_mul]
    calc |δ| * |Real.cos (Real.pi * δ)| ≤ 1 * 1 :=
          mul_le_mul (hδ.le.trans (by norm_num)) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [abs_div, abs_of_pos (mul_pos Real.pi_pos (by nlinarith))]
  calc |δ * Real.cos (Real.pi * δ)| / (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - δ ^ 2))
      ≤ 1 / (Real.pi * (((1 - 4 * δ ^ 2) / 4) * ((m + 1 : ℕ) : ℝ) ^ 2)) :=
        div_le_div₀ zero_le_one hnum (by positivity)
          (mul_le_mul_of_nonneg_left hden Real.pi_pos.le)
    _ = C * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
        dsimp only [C]
        have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [Real.pi_ne_zero, h1m.ne', hm_ne]

private lemma summable_fourierCoeff_kadecOddCircle {δ : ℝ} (hδ : |δ| < 1 / 2) :
    Summable (fourierCoeff (kadecOddCircle δ)) := by
  refine .of_norm ?_
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine (summable_kadecOdd_nat hδ).congr fun m ↦ ?_
    rw [fourierCoeff_kadecOddCircle hδ m, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
    push_cast; rfl
  · rw [← summable_nat_add_iff 1]
    refine (summable_kadecOdd_nat hδ).congr fun m ↦ ?_
    rw [fourierCoeff_kadecOddCircle hδ (-((m + 1 : ℕ) : ℤ)), norm_mul, norm_zpow, norm_neg,
      norm_one, one_zpow, one_mul, Complex.norm_real, Real.norm_eq_abs]
    congr 2; push_cast; ring

private lemma hasSum_symm_int_pair_succ {g : ℤ → ℂ} {S : ℂ} (hg : HasSum g S)
    (hpair_sum : Summable fun m : ℕ ↦ g ((m + 1 : ℕ) : ℤ) + g (-((m + 1 : ℕ) : ℤ))) :
    HasSum (fun m : ℕ ↦ g ((m + 1 : ℕ) : ℤ) + g (-((m + 1 : ℕ) : ℤ))) (S - g 0) := by
  have hIcc_top : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun K ↦ ?_
    refine ⟨K.sup Int.natAbs, fun N hN z hz ↦ Finset.mem_Icc.mpr ?_⟩
    have hle : z.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hz).trans hN
    omega
  have hIcc_eq : ∀ N : ℕ,
      (∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), g z) =
        g 0 + ∑ m ∈ Finset.range N, (g ((m + 1 : ℕ) : ℤ) + g (-((m + 1 : ℕ) : ℤ))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
            insert ((N + 1 : ℕ) : ℤ)
              (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
          ext z
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot1 : ((N + 1 : ℕ) : ℤ) ∉
            insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hnot2 : -((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
          simp only [Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Finset.sum_range_succ]
        ring
  have hlim1 : Tendsto (fun N : ℕ ↦
      g 0 + ∑ m ∈ Finset.range N, (g ((m + 1 : ℕ) : ℤ) + g (-((m + 1 : ℕ) : ℤ))))
      atTop (𝓝 S) := (hg.comp hIcc_top).congr hIcc_eq
  have hlim2 : Tendsto (fun N : ℕ ↦
      ∑ m ∈ Finset.range N, (g ((m + 1 : ℕ) : ℤ) + g (-((m + 1 : ℕ) : ℤ))))
      atTop (𝓝 (S - g 0)) := by
    simpa using hlim1.sub_const (g 0)
  have ht := tendsto_nhds_unique hpair_sum.hasSum.tendsto_sum_nat hlim2
  exact ht ▸ hpair_sum.hasSum

private lemma hasSum_symm_int_pair_ico {g : ℤ → ℂ} {S : ℂ} (hg : HasSum g S)
    (hpair_sum : Summable fun m : ℕ ↦ g (m : ℤ) + g (-((m + 1 : ℕ) : ℤ))) :
    HasSum (fun m : ℕ ↦ g (m : ℤ) + g (-((m + 1 : ℕ) : ℤ))) S := by
  have hIco_top : Tendsto (fun N : ℕ ↦ Finset.Ico (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun K ↦ ?_
    refine ⟨K.sup Int.natAbs + 1, fun N hN z hz ↦ Finset.mem_Ico.mpr ?_⟩
    have hle : z.natAbs < N := Nat.lt_of_le_of_lt (Finset.le_sup (f := Int.natAbs) hz) hN
    omega
  have hIco_eq : ∀ N : ℕ,
      (∑ z ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), g z) =
        ∑ m ∈ Finset.range N, (g (m : ℤ) + g (-((m + 1 : ℕ) : ℤ))) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        have hsplit : Finset.Ico (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
            insert (N : ℤ)
              (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Ico (-(N : ℤ)) (N : ℤ))) := by
          ext z
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnot1 : (N : ℤ) ∉
            insert (-((N + 1 : ℕ) : ℤ)) (Finset.Ico (-(N : ℤ)) (N : ℤ)) := by
          simp only [Finset.mem_insert, Finset.mem_Ico]; omega
        have hnot2 : -((N + 1 : ℕ) : ℤ) ∉ Finset.Ico (-(N : ℤ)) (N : ℤ) := by
          simp only [Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Finset.sum_range_succ]
        ring
  have hlim : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (g (m : ℤ) + g (-((m + 1 : ℕ) : ℤ))))
      atTop (𝓝 S) := (hg.comp hIco_top).congr hIco_eq
  have ht := tendsto_nhds_unique hpair_sum.hasSum.tendsto_sum_nat hlim
  exact ht ▸ hpair_sum.hasSum

/-- Even part of Kadec's orthogonal expansion on `[-π, π]` (`main.tex:727`):
`cos(δ x) - sinc(π δ) = ∑_{m=0}^∞ (-1)^{m+2} (2 δ sin(π δ)) / (π ((m + 1)^2 - δ^2)) cos((m + 1) x)`
for `|δ| < 1` and `x ∈ [-π, π]`. -/
theorem hasSum_kadec_cos {δ x : ℝ} (hδ : |δ| < 1) (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    HasSum (fun m : ℕ ↦
      (((-1 : ℝ) ^ (m + 2) * (2 * δ * Real.sin (Real.pi * δ)) /
          (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2)) *
        Real.cos (((m + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ))
      ((Real.cos (δ * x) - Real.sinc (Real.pi * δ) : ℝ) : ℂ) := by
  let v : ℝ := x / (2 * Real.pi)
  have hv_mem : v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    refine ⟨(le_div_iff₀ (by positivity)).mpr (by linarith [hx.1]),
      (div_le_iff₀ (by positivity)).mpr (by linarith [hx.2])⟩
  have hval : kadecEvenCircle δ (v : UnitAddCircle) = (Real.cos (δ * x) : ℂ) := by
    change AddCircle.liftIoc (1 : ℝ) (-1 / 2) (kadecEvenFun δ) (v : UnitAddCircle) = _
    rcases eq_or_lt_of_le hv_mem.1 with hv_eq | hv_gt
    · have hper : ((-1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
        simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
          (AddCircle.coe_add_period (1 : ℝ) (-1 / 2)).symm
      rw [← hv_eq, hper, AddCircle.liftIoc_coe_apply ⟨by norm_num, by norm_num⟩]
      dsimp only [kadecEvenFun]
      have hx_eq : x = -Real.pi := by
        dsimp only [v] at hv_eq
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [hpi] at hv_eq; linarith
      rw [hx_eq, show 2 * Real.pi * δ * (1 / 2) = Real.pi * δ by ring,
        show δ * -Real.pi = -(Real.pi * δ) by ring, Real.cos_neg]
    · rw [AddCircle.liftIoc_coe_apply ⟨hv_gt, by linarith [hv_mem.2]⟩]
      dsimp only [kadecEvenFun, v]
      congr 2; field_simp [Real.pi_ne_zero]
  have hp := has_pointwise_sum_fourier_series_of_summable
    (summable_fourierCoeff_kadecEvenCircle hδ) (v : UnitAddCircle)
  rw [hval] at hp
  let g : ℤ → ℂ := fun k ↦ fourierCoeff (kadecEvenCircle δ) k • fourier k (v : UnitAddCircle)
  have hg0 : g 0 = (Real.sinc (Real.pi * δ) : ℂ) := by
    dsimp only [g]
    rw [fourierCoeff_kadecEvenCircle_zero, fourier_zero, smul_eq_mul, mul_one]
  have hterm_eq : ∀ m : ℕ, g ((m + 1 : ℕ) : ℤ) + g (-((m + 1 : ℕ) : ℤ)) =
      (((-1 : ℝ) ^ (m + 2) * (2 * δ * Real.sin (Real.pi * δ)) /
          (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2)) *
        Real.cos (((m + 1 : ℕ) : ℝ) * x) : ℝ) : ℂ) := fun m ↦ by
    have hk1 : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have hk2 : -((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
    dsimp only [g]
    rw [fourierCoeff_kadecEvenCircle_ne_zero hδ hk1, fourierCoeff_kadecEvenCircle_ne_zero hδ hk2]
    simp only [fourier_coe_apply, smul_eq_mul, Complex.ofReal_one, div_one]
    have hpow_eq : (-1 : ℂ) ^ (-((m + 1 : ℕ) : ℤ) + 1) = (-1 : ℂ) ^ (m + 2 : ℕ) := by
      have he : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
      rw [he, neg_one_zpow_neg_aux, zpow_natCast, show (m + 2 : ℕ) = m + 2 from rfl, pow_add]
      ring
    have hpow1 : (-1 : ℂ) ^ (((m + 1 : ℕ) : ℤ) + 1) = (-1 : ℂ) ^ (m + 2 : ℕ) := by
      exact_mod_cast rfl
    simp only [Int.cast_neg, Int.cast_natCast]
    have hden2 : (-((m + 1 : ℕ) : ℝ)) ^ 2 - δ ^ 2 =
        (((m + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2) := by ring
    rw [hpow1, hpow_eq, hden2]
    have hexp_sum : Complex.exp (2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (v : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * ((-((m + 1 : ℕ) : ℤ)) : ℂ) * (v : ℂ)) =
        2 * (Real.cos (((m + 1 : ℕ) : ℝ) * x) : ℂ) := by
      have harg1 : 2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (v : ℂ) =
          ((((m + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by
        dsimp only [v]
        have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi_c]
      have harg2 : 2 * Real.pi * Complex.I * ((-((m + 1 : ℕ) : ℤ)) : ℂ) * (v : ℂ) =
          -((((m + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by
        dsimp only [v]
        have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi_c]
      rw [harg1, harg2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        ← Complex.ofReal_cos]
      ring
    calc (-1 : ℂ) ^ (m + 2) *
            (((δ * Real.sin (Real.pi * δ) /
              (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2)) : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (v : ℂ)) +
          (-1 : ℂ) ^ (m + 2) *
            (((δ * Real.sin (Real.pi * δ) /
              (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2)) : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((-((m + 1 : ℕ) : ℤ)) : ℂ) * (v : ℂ))
        = (-1 : ℂ) ^ (m + 2) *
            (((δ * Real.sin (Real.pi * δ) /
              (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2)) : ℝ) : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (v : ℂ)) +
              Complex.exp (2 * Real.pi * Complex.I * ((-((m + 1 : ℕ) : ℤ)) : ℂ) * (v : ℂ))) := by
          ring
      _ = _ := by
          rw [hexp_sum]
          simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
            Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
          ring
  have hpair_sum : Summable fun m : ℕ ↦ g ((m + 1 : ℕ) : ℤ) + g (-((m + 1 : ℕ) : ℤ)) := by
    refine .of_norm (((summable_kadecEven_nat hδ).mul_left 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
    rw [hterm_eq m, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_mul, abs_of_pos two_pos,
      mul_assoc, ← abs_mul]
    calc 2 * |δ * Real.sin (Real.pi * δ)| / |Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2)| *
            |Real.cos (((m + 1 : ℕ) : ℝ) * x)|
        ≤ 2 * |δ * Real.sin (Real.pi * δ)| / |Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2)| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = 2 * |δ * Real.sin (Real.pi * δ) / (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - δ ^ 2))| := by
          rw [mul_one, abs_div, mul_div_assoc]
  have hhs : HasSum (fun m : ℕ ↦ g ((m + 1 : ℕ) : ℤ) + g (-((m + 1 : ℕ) : ℤ)))
      ((Real.cos (δ * x) : ℂ) - g 0) := hasSum_symm_int_pair_succ hp hpair_sum
  rw [hg0, ← Complex.ofReal_sub] at hhs
  exact hhs.congr_fun fun m ↦ (hterm_eq m).symm

/-- Exact sum of absolute cosine coefficients at `x = π`:
`∑_{m=0}^∞ (2 L sin(π L)) / (π ((m + 1)^2 - L^2)) = sinc(π L) - cos(π L)` for `0 < L < 1`. -/
theorem hasSum_kadec_cos_abs {L : ℝ} (hL₀ : 0 < L) (hL₁ : L < 1) :
    HasSum (fun m : ℕ ↦
      2 * L * Real.sin (Real.pi * L) / (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - L ^ 2)))
      (Real.sinc (Real.pi * L) - Real.cos (Real.pi * L)) := by
  have hc := hasSum_kadec_cos (δ := L) (x := Real.pi) (by rwa [abs_of_pos hL₀])
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hre := Complex.reCLM.hasSum hc
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  have hneg := hre.neg
  rw [neg_sub, mul_comm L Real.pi] at hneg
  refine hneg.congr_fun fun m ↦ ?_
  have hcos_pi : Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi) = (-1 : ℝ) ^ (m + 1) := by
    simpa using Real.cos_nat_mul_pi (m + 1)
  rw [hcos_pi]
  have hpow : (-1 : ℝ) ^ (m + 2) * (-1 : ℝ) ^ (m + 1) = -1 := by
    rw [← pow_add, show (m + 2) + (m + 1) = 2 * (m + 1) + 1 by omega, pow_succ, pow_mul,
      show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  calc 2 * L * Real.sin (Real.pi * L) / (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - L ^ 2))
      = -(((-1 : ℝ) ^ (m + 2) * (-1 : ℝ) ^ (m + 1)) *
          (2 * L * Real.sin (Real.pi * L) / (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - L ^ 2)))) := by
        rw [hpow]; ring
    _ = -((-1 : ℝ) ^ (m + 2) * (2 * L * Real.sin (Real.pi * L)) /
          (Real.pi * (((m + 1 : ℕ) : ℝ) ^ 2 - L ^ 2)) * (-1 : ℝ) ^ (m + 1)) := by ring

/-- Odd part of Kadec's orthogonal expansion on `[-π, π]` (`main.tex:727`):
`i sin(δ x) = ∑_{m=0}^∞ i (-1)^m (2 δ cos(π δ)) / (π ((m + 1/2)^2 - δ^2)) sin((m + 1/2) x)`
for `|δ| < 1/2` and `x ∈ [-π, π]`. -/
theorem hasSum_kadec_sin {δ x : ℝ} (hδ : |δ| < 1 / 2) (hx : x ∈ Set.Icc (-Real.pi) Real.pi) :
    HasSum (fun m : ℕ ↦
      Complex.I * (((-1 : ℝ) ^ m * (2 * δ * Real.cos (Real.pi * δ)) /
          (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - δ ^ 2)) *
        Real.sin (((m : ℝ) + 1 / 2) * x) : ℝ) : ℂ))
      (Complex.I * (Real.sin (δ * x) : ℂ)) := by
  let v : ℝ := x / (2 * Real.pi)
  have hv_mem : v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    refine ⟨(le_div_iff₀ (by positivity)).mpr (by linarith [hx.1]),
      (div_le_iff₀ (by positivity)).mpr (by linarith [hx.2])⟩
  have hval : kadecOddCircle δ (v : UnitAddCircle) = kadecOddFun δ v := by
    change AddCircle.liftIoc (1 : ℝ) (-1 / 2) (kadecOddFun δ) (v : UnitAddCircle) = _
    rcases eq_or_lt_of_le hv_mem.1 with hv_eq | hv_gt
    · have hper : ((-1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
        simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
          (AddCircle.coe_add_period (1 : ℝ) (-1 / 2)).symm
      rw [← hv_eq, hper, AddCircle.liftIoc_coe_apply ⟨by norm_num, by norm_num⟩,
        kadecOddFun_pos_half, kadecOddFun_neg_half]
    · exact AddCircle.liftIoc_coe_apply ⟨hv_gt, by linarith [hv_mem.2]⟩
  have hp := (has_pointwise_sum_fourier_series_of_summable
    (summable_fourierCoeff_kadecOddCircle hδ) (v : UnitAddCircle)).mul_left
      (Complex.exp (Complex.I * Real.pi * (v : ℂ)))
  have hrhs : Complex.exp (Complex.I * Real.pi * (v : ℂ)) * kadecOddCircle δ (v : UnitAddCircle) =
      Complex.I * (Real.sin (δ * x) : ℂ) := by
    rw [hval]
    dsimp only [kadecOddFun]
    have hexp1 : Complex.exp (Complex.I * Real.pi * (v : ℂ)) *
        Complex.exp (-Complex.I * Real.pi * (v : ℂ)) = 1 := by
      rw [← Complex.exp_add, show Complex.I * Real.pi * (v : ℂ) +
        -Complex.I * Real.pi * (v : ℂ) = 0 by ring, Complex.exp_zero]
    have harg : 2 * Real.pi * δ * v = δ * x := by
      dsimp only [v]; field_simp [Real.pi_ne_zero]
    rw [harg]
    calc Complex.exp (Complex.I * Real.pi * (v : ℂ)) *
            (Complex.I * Complex.exp (-Complex.I * Real.pi * (v : ℂ)) *
              (Real.sin (δ * x) : ℂ))
        = Complex.I * (Complex.exp (Complex.I * Real.pi * (v : ℂ)) *
            Complex.exp (-Complex.I * Real.pi * (v : ℂ))) * (Real.sin (δ * x) : ℂ) := by ring
      _ = Complex.I * (Real.sin (δ * x) : ℂ) := by rw [hexp1, mul_one]
  rw [hrhs] at hp
  let g : ℤ → ℂ := fun k ↦
    Complex.exp (Complex.I * Real.pi * (v : ℂ)) *
      (fourierCoeff (kadecOddCircle δ) k • fourier k (v : UnitAddCircle))
  have hterm_eq : ∀ m : ℕ, g (m : ℤ) + g (-((m + 1 : ℕ) : ℤ)) =
      Complex.I * (((-1 : ℝ) ^ m * (2 * δ * Real.cos (Real.pi * δ)) /
          (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - δ ^ 2)) *
        Real.sin (((m : ℝ) + 1 / 2) * x) : ℝ) : ℂ) := fun m ↦ by
    dsimp only [g]
    rw [fourierCoeff_kadecOddCircle hδ (m : ℤ),
      fourierCoeff_kadecOddCircle hδ (-((m + 1 : ℕ) : ℤ))]
    simp only [fourier_coe_apply, smul_eq_mul, Complex.ofReal_one, div_one]
    have hpow_neg : (-1 : ℂ) ^ (-((m + 1 : ℕ) : ℤ)) = -((-1 : ℂ) ^ m) := by
      rw [neg_one_zpow_neg_aux, zpow_natCast, pow_succ]
      ring
    have hpow_pos : (-1 : ℂ) ^ (m : ℤ) = (-1 : ℂ) ^ m := by exact_mod_cast rfl
    simp only [Int.cast_neg, Int.cast_natCast]
    have hden2 : (-((m + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 - δ ^ 2 =
        (((m : ℝ) + 1 / 2) ^ 2 - δ ^ 2) := by push_cast; ring
    rw [hpow_pos, hpow_neg, hden2]
    have hexp_diff :
        Complex.exp (Complex.I * Real.pi * (v : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (v : ℂ)) -
        Complex.exp (Complex.I * Real.pi * (v : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((-((m + 1 : ℕ) : ℤ)) : ℂ) * (v : ℂ)) =
        2 * Complex.I * (Real.sin (((m : ℝ) + 1 / 2) * x) : ℂ) := by
      have ha1 : Complex.I * Real.pi * (v : ℂ) +
          2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (v : ℂ) =
          ((((m : ℝ) + 1 / 2) * x : ℝ) : ℂ) * Complex.I := by
        dsimp only [v]
        have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi_c]; ring
      have ha2 : Complex.I * Real.pi * (v : ℂ) +
          2 * Real.pi * Complex.I * ((-((m + 1 : ℕ) : ℤ)) : ℂ) * (v : ℂ) =
          -((((m : ℝ) + 1 / 2) * x : ℝ) : ℂ) * Complex.I := by
        dsimp only [v]
        have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpi_c]; ring
      rw [← Complex.exp_add, ← Complex.exp_add, ha1, ha2, Complex.exp_mul_I, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
      ring
    set c_m : ℂ := ((δ * Real.cos (Real.pi * δ) /
      (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - δ ^ 2)) : ℝ) : ℂ)
    calc Complex.exp (Complex.I * Real.pi * (v : ℂ)) *
            ((-1 : ℂ) ^ m * c_m *
              Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (v : ℂ))) +
          Complex.exp (Complex.I * Real.pi * (v : ℂ)) *
            (-((-1 : ℂ) ^ m) * c_m *
              Complex.exp (2 * Real.pi * Complex.I * ((-((m + 1 : ℕ) : ℤ)) : ℂ) * (v : ℂ)))
        = (-1 : ℂ) ^ m * c_m *
            (Complex.exp (Complex.I * Real.pi * (v : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (v : ℂ)) -
            Complex.exp (Complex.I * Real.pi * (v : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((-((m + 1 : ℕ) : ℤ)) : ℂ) * (v : ℂ))) := by
          ring
      _ = _ := by
          rw [hexp_diff]
          dsimp only [c_m]
          simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
            Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
          ring
  have hpair_sum : Summable fun m : ℕ ↦ g (m : ℤ) + g (-((m + 1 : ℕ) : ℤ)) := by
    refine .of_norm (((summable_kadecOdd_nat hδ).mul_left 2).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
    rw [hterm_eq m, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
      abs_mul, abs_of_pos two_pos, mul_assoc, ← abs_mul]
    calc 2 * |δ * Real.cos (Real.pi * δ)| / |Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - δ ^ 2)| *
            |Real.sin (((m : ℝ) + 1 / 2) * x)|
        ≤ 2 * |δ * Real.cos (Real.pi * δ)| / |Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - δ ^ 2)| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ = 2 * |δ * Real.cos (Real.pi * δ) / (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - δ ^ 2))| := by
          rw [mul_one, abs_div, mul_div_assoc]
  exact (hasSum_symm_int_pair_ico hp hpair_sum).congr_fun fun m ↦ (hterm_eq m).symm

/-- Exact sum of absolute half-integer sine coefficients at `x = π`:
`∑_{m=0}^∞ (2 L cos(π L)) / (π ((m + 1/2)^2 - L^2)) = sin(π L)` for `0 < L < 1/2`. -/
theorem hasSum_kadec_sin_abs {L : ℝ} (hL₀ : 0 < L) (hL₁ : L < 1 / 2) :
    HasSum (fun m : ℕ ↦
      2 * L * Real.cos (Real.pi * L) / (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - L ^ 2)))
      (Real.sin (Real.pi * L)) := by
  have hs := (hasSum_kadec_sin (δ := L) (x := Real.pi) (by rwa [abs_of_pos hL₀])
    ⟨by linarith [Real.pi_pos], le_rfl⟩).mul_left (-Complex.I)
  have hrhs : -Complex.I * (Complex.I * (Real.sin (L * Real.pi) : ℂ)) =
      (Real.sin (Real.pi * L) : ℂ) := by
    rw [mul_comm L Real.pi]; ring_nf; rw [Complex.I_sq]; ring
  rw [hrhs] at hs
  have hre := Complex.reCLM.hasSum hs
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun m ↦ ?_
  have hsin_pi : Real.sin (((m : ℝ) + 1 / 2) * Real.pi) = (-1 : ℝ) ^ m := by
    rw [add_mul, one_div_mul_eq_div, Real.sin_add, Real.cos_pi_div_two, mul_zero, zero_add,
      Real.sin_pi_div_two, mul_one]
    exact Real.cos_nat_mul_pi m
  have hterm : (-Complex.I * (Complex.I * (((-1 : ℝ) ^ m * (2 * L * Real.cos (Real.pi * L)) /
      (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - L ^ 2)) *
      Real.sin (((m : ℝ) + 1 / 2) * Real.pi) : ℝ) : ℂ))) =
      ((2 * L * Real.cos (Real.pi * L) /
        (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - L ^ 2)) : ℝ) : ℂ) := by
    rw [hsin_pi]
    have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num, one_pow]
    have halg : (-1 : ℝ) ^ m * (2 * L * Real.cos (Real.pi * L)) /
        (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - L ^ 2)) * (-1 : ℝ) ^ m =
        2 * L * Real.cos (Real.pi * L) / (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - L ^ 2)) := by
      calc (-1 : ℝ) ^ m * (2 * L * Real.cos (Real.pi * L)) /
              (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - L ^ 2)) * (-1 : ℝ) ^ m
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
              (2 * L * Real.cos (Real.pi * L) /
                (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 - L ^ 2))) := by ring
        _ = _ := by rw [hpow, one_mul]
    rw [halg]
    ring_nf; rw [Complex.I_sq]; ring
  rw [hterm, Complex.ofReal_re]

end KadecOneDimExpansion

end Papers.arxiv_1009_2043
