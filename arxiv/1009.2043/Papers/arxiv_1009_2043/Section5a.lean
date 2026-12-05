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

public import PaperLib.Analysis.Spectral.FiniteSection
public import Papers.arxiv_1009_2043.Preliminaries

import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Section 5 (Part 1): Perturbation Estimates and Finite-Section Frame Inverse

Formalizes Lemma 5.3 (`\label{finiteversion}`), Corollary 5.4 (`\label{estimate}`),
Corollary 5.5 (`\label{truncate}`), and Step 1 of Theorem 5.1 (`\label{main2}`) from Section 5
(`\label{S:4}`, lines 554–668, 691–697) of Benjamin Aaron Bailey, *Sampling and Recovery of
Multidimensional Bandlimited Functions via Frames*, `arXiv:1009.2043`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Exponential basis perturbation estimates (`\label{finiteversion}`, `\label{estimate}`,
  `\label{truncate}`):
  `Papers.«arxiv-1009.2043».baileyLatticeExp`,
  `Papers.«arxiv-1009.2043».baileyPerturbedExp`,
  `Papers.«arxiv-1009.2043».baileyLatticeHilbertBasis`,
  `Papers.«arxiv-1009.2043».norm_sum_smul_sub_exp_le`,
  `Papers.«arxiv-1009.2043».perturbationDiffOp`,
  `Papers.«arxiv-1009.2043».exists_unique_perturbationDiffOp`,
  `Papers.«arxiv-1009.2043».truncPerturbationDiffOp`,
  `Papers.«arxiv-1009.2043».tendsto_truncPerturbationDiffOp_and_isCompactOperator`.
* Finite-section Gram matrices and truncated frame-inverse operators (`\label{main2}` Step 1):
  `Papers.«arxiv-1009.2043».rieszGramMatrix`,
  `Papers.«arxiv-1009.2043».rieszFrameInvOp`,
  `Papers.«arxiv-1009.2043».truncRieszFrameInvOp`,
  `Papers.«arxiv-1009.2043».rieszBasis_frameInvOp_properties`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal FourierTransform
  InnerProductSpace Matrix Pointwise RealInnerProductSpace lp

namespace Papers.arxiv_1009_2043

/-! ### 1. Exponential Basis Perturbation Estimates (Lemma 5.3, Corollaries 5.4–5.5) -/

section PerturbationEstimates

variable {d : ℕ}

/-- Normalized lattice exponential `e_k = (2π)^{-d/2} exp (i ⟪n_k, ·⟫)` in `L²([-π, π]^d)`. -/
def baileyLatticeExp (n_k : ℕ → (Fin d → ℤ)) (k : ℕ) :
    Lp ℂ 2 (volume.restrict (piCube d)) :=
  (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) (zLatticeVec (n_k k))

theorem baileyLatticeExp_def (n_k : ℕ → (Fin d → ℤ)) (k : ℕ) :
    baileyLatticeExp n_k k =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
        expRestrictLp (piCube d) (zLatticeVec (n_k k)) :=
  rfl

@[simp, grind =]
theorem baileyLatticeExp_apply (n_k : ℕ → (Fin d → ℤ)) (k : ℕ) :
    baileyLatticeExp n_k k =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
        expRestrictLp (piCube d) (zLatticeVec (n_k k)) :=
  rfl

/-- Normalized perturbed exponential `f_k = (2π)^{-d/2} exp (i ⟪t_k, ·⟫)` in `L²([-π, π]^d)`. -/
def baileyPerturbedExp (t_k : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    Lp ℂ 2 (volume.restrict (piCube d)) :=
  (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) (t_k k)

theorem baileyPerturbedExp_def (t_k : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    baileyPerturbedExp t_k k =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) (t_k k) :=
  rfl

@[simp, grind =]
theorem baileyPerturbedExp_apply (t_k : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    baileyPerturbedExp t_k k =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) (t_k k) :=
  rfl

lemma orthonormal_baileyLatticeExp {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k) :
    Orthonormal ℂ (baileyLatticeExp n_k) := by
  have heq : baileyLatticeExp n_k = (piCube_exp_hilbertBasis d) ∘ n_k := by
    ext1 k
    rw [Function.comp_apply, piCube_exp_hilbertBasis_apply, baileyLatticeExp_apply]
  rw [heq]
  exact (piCube_exp_hilbertBasis d).orthonormal.comp n_k hn.injective

lemma top_le_span_baileyLatticeExp {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (baileyLatticeExp n_k))).topologicalClosure := by
  have hrange : Set.range (baileyLatticeExp n_k) = Set.range (piCube_exp_hilbertBasis d) := by
    have heq : baileyLatticeExp n_k = (piCube_exp_hilbertBasis d) ∘ n_k := by
      ext1 k
      rw [Function.comp_apply, piCube_exp_hilbertBasis_apply, baileyLatticeExp_apply]
    rw [heq, hn.surjective.range_comp]
  rw [hrange]
  exact (piCube_exp_hilbertBasis d).dense_span.ge

/-- `ℕ`-indexed Fourier orthonormal basis of `L²([-π, π]^d)` induced by a bijection
`n_k : ℕ → (Fin d → ℤ)`. -/
def baileyLatticeHilbertBasis {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (piCube d))) :=
  HilbertBasis.mk (orthonormal_baileyLatticeExp hn) (top_le_span_baileyLatticeExp hn)

theorem baileyLatticeHilbertBasis_def {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k) :
    baileyLatticeHilbertBasis hn =
      HilbertBasis.mk (orthonormal_baileyLatticeExp hn) (top_le_span_baileyLatticeExp hn) :=
  rfl

@[simp, grind =]
theorem baileyLatticeHilbertBasis_apply {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    (k : ℕ) : baileyLatticeHilbertBasis hn k = baileyLatticeExp n_k k := by
  rw [baileyLatticeHilbertBasis_def]
  exact congrFun (HilbertBasis.coe_mk (orthonormal_baileyLatticeExp hn)
    (top_le_span_baileyLatticeExp hn)) k

private lemma hasSum_fin_complex_exp_taylor :
    ∀ (d : ℕ) (y : Fin d → ℂ),
      HasSum (fun j : Fin d → ℕ ↦ ∏ l : Fin d, y l ^ j l / ((j l).factorial : ℂ))
        (Complex.exp (∑ l : Fin d, y l))
  | 0, y => by
      have huniq : Unique (Fin 0 → ℕ) := Pi.uniqueOfIsEmpty (fun _ : Fin 0 ↦ ℕ)
      convert hasSum_unique
        (fun j : Fin 0 → ℕ ↦ ∏ l : Fin 0, y l ^ j l / ((j l).factorial : ℂ))
      simp
  | d + 1, y => by
      let y₀ : ℂ := y 0
      let y' : Fin d → ℂ := fun l ↦ y l.succ
      have hs0 : HasSum (fun m : ℕ ↦ y₀ ^ m / (m.factorial : ℂ)) (Complex.exp y₀) := by
        simpa [NormedSpace.exp_eq_tsum_div, Complex.exp_eq_exp_ℂ] using
          (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) y₀)
      have hs0_norm : Summable (fun m : ℕ ↦ ‖y₀ ^ m / (m.factorial : ℂ)‖) := by
        have hr := Real.summable_pow_div_factorial ‖y₀‖
        refine hr.congr fun m ↦ ?_
        rw [norm_div, norm_pow, Complex.norm_natCast]
      have hs' : HasSum (fun j' : Fin d → ℕ ↦ ∏ l : Fin d, y' l ^ j' l / ((j' l).factorial : ℂ))
          (Complex.exp (∑ l : Fin d, y' l)) :=
        hasSum_fin_complex_exp_taylor d y'
      have hs'_norm :
          Summable (fun j' : Fin d → ℕ ↦ ‖∏ l : Fin d, y' l ^ j' l / ((j' l).factorial : ℂ)‖) := by
        have hreal := hasSum_fin_complex_exp_taylor d (fun l ↦ (‖y' l‖ : ℂ))
        refine hreal.summable.norm.congr fun j' ↦ ?_
        simp only [norm_prod, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _)]
      have hprod := hs0.mul hs'
        ((hs0_norm.mul_of_nonneg hs'_norm (fun _ ↦ norm_nonneg _)
          (fun _ ↦ norm_nonneg _)).of_norm_bounded fun _ ↦ (norm_mul _ _).le)
      rw [← Complex.exp_add] at hprod
      rw [Fin.sum_univ_succ]
      let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ ℕ)
      rw [← e.hasSum_iff]
      refine hprod.congr_fun fun ⟨m, j'⟩ ↦ ?_
      dsimp only [Function.comp_def, e, y₀, y']
      rw [Fin.prod_univ_succ]
      rfl

private lemma hasSum_fin_real_exp_taylor (d : ℕ) (r : ℝ) :
    HasSum (fun j : Fin d → ℕ ↦ ∏ l : Fin d, r ^ j l / ((j l).factorial : ℝ))
      (Real.exp (r * (d : ℝ))) := by
  have hc := hasSum_fin_complex_exp_taylor d (fun _ : Fin d ↦ (r : ℂ))
  have hre := Complex.reCLM.hasSum hc
  have hsum_eq : (∑ _l : Fin d, (r : ℂ)) = ((r * (d : ℝ) : ℝ) : ℂ) := by
    simp [mul_comm]
  rw [hsum_eq, Complex.reCLM_apply, ← Complex.ofReal_exp, Complex.ofReal_re] at hre
  refine hre.congr_fun fun j ↦ ?_
  have hprod : (∏ l : Fin d, (r : ℂ) ^ j l / ((j l).factorial : ℂ)) =
      ((∏ l : Fin d, r ^ j l / ((j l).factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hprod, Complex.reCLM_apply, Complex.ofReal_re]

private lemma hasSum_subtype_ne_zero {α E : Type*} [Zero α] [AddCommGroup E]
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

private lemma one_sub_exp_inner_eq_tsum (δ x : EuclideanSpace ℝ (Fin d)) :
    1 - Complex.exp ((⟪δ, x⟫_ℝ : ℂ) * Complex.I) =
      - ∑' j : {j : Fin d → ℕ // j ≠ 0},
          (∏ l : Fin d, ((x l : ℂ) * Complex.I) ^ (j.1 l) / ((j.1 l).factorial : ℂ)) *
            (∏ l : Fin d, (δ l : ℂ) ^ (j.1 l)) := by
  let y : Fin d → ℂ := fun l ↦ (δ l : ℂ) * ((x l : ℂ) * Complex.I)
  have hy_sum : ∑ l : Fin d, y l = (⟪δ, x⟫_ℝ : ℂ) * Complex.I := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp only [y]
    ring
  have hs := hasSum_fin_complex_exp_taylor d y
  rw [hy_sum] at hs
  have htail := (hasSum_subtype_ne_zero hs).tsum_eq
  have hzero : (∏ l : Fin d, y l ^ ((0 : Fin d → ℕ) l) / (((0 : Fin d → ℕ) l).factorial : ℂ)) =
      1 := by
    simp
  rw [hzero] at htail
  have hsub : 1 - Complex.exp ((⟪δ, x⟫_ℝ : ℂ) * Complex.I) =
      - ∑' j : {j : Fin d → ℕ // j ≠ 0},
          ∏ l : Fin d, y l ^ (j.1 l) / ((j.1 l).factorial : ℂ) := by
    rw [htail]
    ring
  rw [hsub]
  congr 1
  refine tsum_congr fun j ↦ ?_
  dsimp only [y]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [mul_pow, div_mul_eq_mul_div, mul_comm (((x l : ℂ) * Complex.I) ^ (j.1 l))]

private lemma tsum_nonneg_piCube_tail_eq {d : ℕ} {M : ℝ} (_hM : 0 ≤ M) :
    (∑' j : {j : Fin d → ℕ // j ≠ 0},
        ∏ l : Fin d, (Real.pi * M) ^ (j.1 l) / ((j.1 l).factorial : ℝ)) =
      Real.exp (Real.pi * (d : ℝ) * M) - 1 := by
  have hs := hasSum_fin_real_exp_taylor d (Real.pi * M)
  have htail := (hasSum_subtype_ne_zero hs).tsum_eq
  have hzero :
      (∏ l : Fin d, (Real.pi * M) ^ ((0 : Fin d → ℕ) l) / (((0 : Fin d → ℕ) l).factorial : ℝ)) =
        1 := by
    simp
  rw [hzero, show Real.pi * M * (d : ℝ) = Real.pi * (d : ℝ) * M by ring] at htail
  exact htail

private lemma summable_piCube_tail (d : ℕ) (M : ℝ) :
    Summable fun j : {j : Fin d → ℕ // j ≠ 0} ↦
      ∏ l : Fin d, (Real.pi * M) ^ (j.1 l) / ((j.1 l).factorial : ℝ) :=
  (hasSum_fin_real_exp_taylor d (Real.pi * M)).summable.subtype _

private lemma ae_ball_finset {ι α : Type*} [MeasurableSpace α] {μ : Measure α} (F : Finset ι)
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

private lemma coeFn_finset_sum_Lp {ι : Type*} (F : Finset ι)
    (u : ι → Lp ℂ 2 (volume.restrict (piCube d))) :
    (⇑(∑ i ∈ F, u i) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict (piCube d)]
      fun x ↦ ∑ i ∈ F, (⇑(u i) : _) x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (piCube d))] with x hx
      simpa using hx
  | insert i F' hi ih =>
      filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ F', u j), ih] with x hx1 hx2
      rw [Finset.sum_insert hi, hx1, Pi.add_apply, Finset.sum_insert hi, hx2]

private lemma norm_sq_sum_smul_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {v : ℕ → H} (hv : Orthonormal ℂ v) (F : Finset ℕ) (c : ℕ → ℂ) :
    ‖∑ k ∈ F, c k • v k‖ ^ 2 = ∑ k ∈ F, ‖c k‖ ^ 2 := by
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

private def taylorCoeffX (j : {j : Fin d → ℕ // j ≠ 0}) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∏ l : Fin d, ((x l : ℂ) * Complex.I) ^ (j.1 l) / ((j.1 l).factorial : ℂ)

private def taylorCoeffDelta (δ : ℕ → EuclideanSpace ℝ (Fin d))
    (j : {j : Fin d → ℕ // j ≠ 0}) (k : ℕ) : ℂ :=
  ∏ l : Fin d, (δ k l : ℂ) ^ (j.1 l)

private def taylorWeightPi (j : {j : Fin d → ℕ // j ≠ 0}) : ℝ :=
  ∏ l : Fin d, Real.pi ^ (j.1 l) / ((j.1 l).factorial : ℝ)

private lemma norm_taylorCoeffX_mul_delta_le (δ : ℕ → EuclideanSpace ℝ (Fin d))
    (j : {j : Fin d → ℕ // j ≠ 0}) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (hx : ‖WithLp.ofLp x‖ ≤ R) (hδ : ‖WithLp.ofLp (δ k)‖ ≤ R) :
    ‖taylorCoeffX j x‖ * ‖taylorCoeffDelta δ j k‖ ≤
      ∏ l : Fin d, (R * R) ^ (j.1 l) / ((j.1 l).factorial : ℝ) := by
  rw [taylorCoeffX, taylorCoeffDelta, norm_prod, norm_prod, ← Finset.prod_mul_distrib]
  gcongr with l _
  rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    div_mul_eq_mul_div]
  have hxl : |x l| ≤ R :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (WithLp.ofLp x) l)).trans hx
  have hδl : |δ k l| ≤ R :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (WithLp.ofLp (δ k)) l)).trans hδ
  have hpow : |x l| ^ j.1 l * |δ k l| ^ j.1 l ≤ (R * R) ^ j.1 l := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul hxl hδl (abs_nonneg _) hR) _
  exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)

private lemma summable_taylor_term (δ : ℕ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (c : ℂ) :
    Summable fun j : {j : Fin d → ℕ // j ≠ 0} ↦
      taylorCoeffX j x * (c * taylorCoeffDelta δ j k) := by
  let R : ℝ := max (‖WithLp.ofLp x‖) (‖WithLp.ofLp (δ k)‖)
  have hR : 0 ≤ R := le_trans (norm_nonneg _) (le_max_left _ _)
  have hdom : Summable fun j : {j : Fin d → ℕ // j ≠ 0} ↦
      ‖c‖ * ∏ l : Fin d, (R * R) ^ (j.1 l) / ((j.1 l).factorial : ℝ) :=
    ((hasSum_fin_real_exp_taylor d (R * R)).summable.subtype _).mul_left _
  refine (hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_).of_norm
  have hnorm_eq :
      ‖taylorCoeffX j x * (c * taylorCoeffDelta δ j k)‖ =
        ‖c‖ * (‖taylorCoeffX j x‖ * ‖taylorCoeffDelta δ j k‖) := by
    rw [norm_mul, norm_mul]
    ring
  rw [hnorm_eq]
  exact mul_le_mul_of_nonneg_left
    (norm_taylorCoeffX_mul_delta_le δ j x k hR (le_max_left _ _) (le_max_right _ _))
    (norm_nonneg c)

private lemma coeFn_tsum_Lp_multiIndex
    {H_lp : {j : Fin d → ℕ // j ≠ 0} → Lp ℂ 2 (volume.restrict (piCube d))}
    {H_fun : {j : Fin d → ℕ // j ≠ 0} → EuclideanSpace ℝ (Fin d) → ℂ}
    (hH_sum : Summable H_lp)
    (hH_ae : ∀ j, (⇑(H_lp j) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict (piCube d)]
      H_fun j)
    (hpt_sum : ∀ x, Summable fun j ↦ H_fun j x) :
    (⇑(∑' j, H_lp j) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume.restrict (piCube d)]
      fun x ↦ ∑' j, H_fun j x := by
  classical
  let F_seq : ℕ → Finset {j : Fin d → ℕ // j ≠ 0} := fun m ↦
    (Fintype.piFinset fun _ : Fin d ↦ Finset.range m).subtype (fun j : Fin d → ℕ ↦ j ≠ 0)
  have hF_top : Tendsto F_seq atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun K ↦ ?_
    let M₀ : ℕ := (K.sup fun j ↦ Finset.univ.sup j.1) + 1
    refine ⟨M₀, fun m hm j hj ↦ ?_⟩
    dsimp only [F_seq]
    rw [Finset.mem_subtype, Fintype.mem_piFinset]
    intro l
    rw [Finset.mem_range]
    have hle1 : j.1 l ≤ Finset.univ.sup j.1 := Finset.le_sup (Finset.mem_univ l)
    have hle2 : Finset.univ.sup j.1 ≤ K.sup fun i ↦ Finset.univ.sup i.1 :=
      Finset.le_sup (f := fun i : {j : Fin d → ℕ // j ≠ 0} ↦ Finset.univ.sup i.1) hj
    omega
  have hhas := hH_sum.hasSum.comp hF_top
  obtain ⟨ns, hns_mono, hψ⟩ := (tendstoInMeasure_of_tendsto_Lp hhas).exists_seq_tendsto_ae
  let ψ : ℕ → Finset {j : Fin d → ℕ // j ≠ 0} := fun m ↦ F_seq (ns m)
  have hψ_top : Tendsto ψ atTop atTop := hF_top.comp hns_mono.tendsto_atTop
  have hae_fin : ∀ᵐ x ∂(volume.restrict (piCube d)), ∀ m : ℕ,
      (⇑(∑ j ∈ ψ m, H_lp j) : EuclideanSpace ℝ (Fin d) → ℂ) x = ∑ j ∈ ψ m, H_fun j x := by
    refine ae_all_iff.mpr fun m ↦ ?_
    have hs_m := coeFn_finset_sum_Lp (ψ m) H_lp
    have hall_m := ae_ball_finset (ψ m) fun j _ ↦ hH_ae j
    filter_upwards [hs_m, hall_m] with x hx1 hx2
    exact hx1.trans (Finset.sum_congr rfl fun j hj ↦ hx2 j hj)
  filter_upwards [hψ, hae_fin] with x hx1 hx2
  have hlim_pt : Tendsto (fun m ↦ ∑ j ∈ ψ m, H_fun j x) atTop (𝓝 (∑' j, H_fun j x)) :=
    (hpt_sum x).hasSum.comp hψ_top
  have hx1' : Tendsto (fun m ↦ ∑ j ∈ ψ m, H_fun j x) atTop (𝓝 ((⇑(∑' j, H_lp j) : _) x)) :=
    hx1.congr fun m ↦ hx2 m
  exact tendsto_nhds_unique hx1' hlim_pt

lemma norm_sum_smul_sub_exp_le_aux {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    (t_k : ℕ → EuclideanSpace ℝ (Fin d)) (s : Finset ℕ) (a : ℕ → ℂ) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ k ∈ s, ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖ ≤ M) :
    ‖∑ k ∈ s, a k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k)‖ ≤
      (Real.exp (Real.pi * (d : ℝ) * M) - 1) * Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2) := by
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (piCube d)
  let δ : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ t_k k - zLatticeVec (n_k k)
  let cd : ℂ := (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)
  let J := {j : Fin d → ℕ // j ≠ 0}
  let G_lp (j : J) : Lp ℂ 2 μ :=
    ∑ k ∈ s, (a k * taylorCoeffDelta δ j k) • baileyLatticeExp n_k k
  let g_fun (j : J) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
    ∑ k ∈ s, (a k * taylorCoeffDelta δ j k) *
      (cd * Complex.exp ((⟪zLatticeVec (n_k k), x⟫_ℝ : ℂ) * Complex.I))
  let H_fun (j : J) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
    taylorCoeffX j x * g_fun j x
  have hG_ae : ∀ j : J, (⇑(G_lp j) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] g_fun j := by
    intro j
    have hsum := coeFn_finset_sum_Lp s
      (fun k ↦ (a k * taylorCoeffDelta δ j k) • baileyLatticeExp n_k k)
    have hall : ∀ᵐ x ∂μ, ∀ k ∈ s,
        (⇑((a k * taylorCoeffDelta δ j k) • baileyLatticeExp n_k k) : _) x =
          (a k * taylorCoeffDelta δ j k) *
            (cd * Complex.exp ((⟪zLatticeVec (n_k k), x⟫_ℝ : ℂ) * Complex.I)) := by
      refine ae_ball_finset s fun k _ ↦ ?_
      filter_upwards [Lp.coeFn_smul (a k * taylorCoeffDelta δ j k) (baileyLatticeExp n_k k),
        Lp.coeFn_smul cd (expRestrictLp (piCube d) (zLatticeVec (n_k k))),
        coeFn_expRestrictLp (piCube d) (zLatticeVec (n_k k))] with x hx1 hx2 hx3
      rw [hx1, Pi.smul_apply, smul_eq_mul]
      congr 1
      rw [baileyLatticeExp_apply, hx2, Pi.smul_apply, smul_eq_mul, hx3]
    filter_upwards [hsum, hall] with x hx1 hx2
    exact hx1.trans (Finset.sum_congr rfl fun k hk ↦ hx2 k hk)
  have hG_norm : ∀ j : J,
      ‖G_lp j‖ ≤ (∏ l : Fin d, M ^ (j.1 l)) * Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2) := by
    intro j
    have hsq : ‖G_lp j‖ ^ 2 = ∑ k ∈ s, ‖a k * taylorCoeffDelta δ j k‖ ^ 2 :=
      norm_sq_sum_smul_orthonormal (orthonormal_baileyLatticeExp hn) s
        (fun k ↦ a k * taylorCoeffDelta δ j k)
    have hsq_le : ‖G_lp j‖ ^ 2 ≤
        ((∏ l : Fin d, M ^ (j.1 l)) * Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2)) ^ 2 := by
      rw [hsq, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [norm_mul, mul_pow, mul_comm (‖a k‖ ^ 2)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hcd : ‖taylorCoeffDelta δ j k‖ ≤ ∏ l : Fin d, M ^ (j.1 l) := by
        rw [taylorCoeffDelta, norm_prod]
        gcongr with l _
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hl : |δ k l| ≤ M :=
          ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (WithLp.ofLp (δ k)) l)).trans
            (hM k hk)
        exact pow_le_pow_left₀ (abs_nonneg _) hl _
      exact pow_le_pow_left₀ (norm_nonneg _) hcd 2
    have hrhs_nonneg : 0 ≤ (∏ l : Fin d, M ^ (j.1 l)) * Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2) :=
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hM₀ _) (Real.sqrt_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) hrhs_nonneg).mp hsq_le
  have hH_cont : ∀ j : J, Continuous (H_fun j) := by
    intro j
    have hcoord : ∀ l : Fin d, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (x l : ℂ)) :=
      fun l ↦ Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l)
    have hcX : Continuous (taylorCoeffX j) := by
      rw [show taylorCoeffX j = fun x ↦ ∏ l : Fin d,
        ((x l : ℂ) * Complex.I) ^ (j.1 l) / ((j.1 l).factorial : ℂ) from rfl]
      refine continuous_finsetProd Finset.univ fun l _ ↦ ?_
      exact (((hcoord l).mul continuous_const).pow _).div_const _
    have hcg : Continuous (g_fun j) := by
      dsimp only [g_fun]
      fun_prop
    exact hcX.mul hcg
  have hH_mem : ∀ j : J, MemLp (H_fun j) 2 μ := fun j ↦
    ContinuousOn.memLp_restrict_of_subset_isCompact (hH_cont j).continuousOn
      (isCompact_piCube d) (measurableSet_piCube d) Subset.rfl 2
  let H_lp (j : J) : Lp ℂ 2 μ := (hH_mem j).toLp (H_fun j)
  have hH_norm : ∀ j : J, ‖H_lp j‖ ≤ taylorWeightPi j * ‖G_lp j‖ := by
    intro j
    have hw_nonneg : 0 ≤ taylorWeightPi j := by
      rw [taylorWeightPi]
      exact Finset.prod_nonneg fun l _ ↦ div_nonneg (pow_nonneg Real.pi_pos.le _)
        (Nat.cast_nonneg _)
    have hae_le : ∀ᵐ x ∂μ,
        ‖(⇑(H_lp j) : _) x‖ ≤ ‖(⇑((taylorWeightPi j : ℂ) • G_lp j) : _) x‖ := by
      filter_upwards [(hH_mem j).coeFn_toLp, hG_ae j,
        Lp.coeFn_smul (taylorWeightPi j : ℂ) (G_lp j),
        ae_restrict_mem (measurableSet_piCube d)] with x hx1 hx2 hx3 hmem
      dsimp only [H_fun] at hx1
      rw [hx1, hx3, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hw_nonneg, hx2]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [taylorCoeffX, taylorWeightPi, norm_prod]
      gcongr with l _
      rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        mul_one, Complex.norm_natCast]
      have hxl : |x l| ≤ Real.pi := abs_le.mpr (hmem l)
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxl _) (Nat.cast_nonneg _)
    have he := eLpNorm_mono_ae (p := 2) (Lp.aestronglyMeasurable (H_lp j)) hae_le
    have hle : ‖H_lp j‖ ≤ ‖(taylorWeightPi j : ℂ) • G_lp j‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) he
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hw_nonneg] at hle
    exact hle
  have hH_norm_le : ∀ j : J,
      ‖H_lp j‖ ≤ (∏ l : Fin d, (Real.pi * M) ^ (j.1 l) / ((j.1 l).factorial : ℝ)) *
        Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2) := by
    intro j
    have hw_nonneg : 0 ≤ taylorWeightPi j := by
      rw [taylorWeightPi]
      exact Finset.prod_nonneg fun l _ ↦ div_nonneg (pow_nonneg Real.pi_pos.le _)
        (Nat.cast_nonneg _)
    calc ‖H_lp j‖ ≤ taylorWeightPi j * ‖G_lp j‖ := hH_norm j
      _ ≤ taylorWeightPi j * ((∏ l : Fin d, M ^ (j.1 l)) * Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hG_norm j) hw_nonneg
      _ = (∏ l : Fin d, (Real.pi * M) ^ (j.1 l) / ((j.1 l).factorial : ℝ)) *
            Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2) := by
          rw [← mul_assoc]
          congr 1
          rw [taylorWeightPi, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun l _ ↦ ?_
          rw [mul_pow, div_mul_eq_mul_div]
  have hsum_bound :
      Summable fun j : J ↦
        (∏ l : Fin d, (Real.pi * M) ^ (j.1 l) / ((j.1 l).factorial : ℝ)) *
          Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2) :=
    (summable_piCube_tail d M).mul_right _
  have hH_norm_summable : Summable fun j : J ↦ ‖H_lp j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hH_norm_le hsum_bound
  have hH_summable : Summable H_lp := .of_norm hH_norm_summable
  let φ : Lp ℂ 2 μ := ∑ k ∈ s, a k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k)
  have hφ_ae : (⇑φ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ] fun x ↦ - ∑' j : J, H_fun j x := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        (∑ k ∈ s, a k * (cd * Complex.exp ((⟪zLatticeVec (n_k k), x⟫_ℝ : ℂ) * Complex.I) -
          cd * Complex.exp ((⟪t_k k, x⟫_ℝ : ℂ) * Complex.I))) =
          - ∑' j : J, H_fun j x := by
      intro x
      have hterm : ∀ k ∈ s,
          a k * (cd * Complex.exp ((⟪zLatticeVec (n_k k), x⟫_ℝ : ℂ) * Complex.I) -
            cd * Complex.exp ((⟪t_k k, x⟫_ℝ : ℂ) * Complex.I)) =
            - ∑' j : J, taylorCoeffX j x * (a k * taylorCoeffDelta δ j k *
              (cd * Complex.exp ((⟪zLatticeVec (n_k k), x⟫_ℝ : ℂ) * Complex.I))) := by
        intro k _
        have htk : t_k k = zLatticeVec (n_k k) + δ k := by simp [δ]
        have hexp_split : Complex.exp ((⟪t_k k, x⟫_ℝ : ℂ) * Complex.I) =
            Complex.exp ((⟪zLatticeVec (n_k k), x⟫_ℝ : ℂ) * Complex.I) *
              Complex.exp ((⟪δ k, x⟫_ℝ : ℂ) * Complex.I) := by
          rw [htk, inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add]
        rw [hexp_split, ← mul_sub, ← mul_one_sub, one_sub_exp_inner_eq_tsum (δ k) x, mul_neg,
          mul_neg, mul_neg]
        congr 1
        rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        rw [taylorCoeffX, taylorCoeffDelta]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
      congr 1
      have hsum_j : ∀ k ∈ s,
          Summable fun j : J ↦ taylorCoeffX j x * (a k * taylorCoeffDelta δ j k *
            (cd * Complex.exp ((⟪zLatticeVec (n_k k), x⟫_ℝ : ℂ) * Complex.I))) := by
        intro k _
        refine (summable_taylor_term δ x k
          (a k * (cd * Complex.exp ((⟪zLatticeVec (n_k k), x⟫_ℝ : ℂ) * Complex.I)))).congr
          fun j ↦ ?_
        ring
      rw [← (hasSum_sum fun k hk ↦ (hsum_j k hk).hasSum).tsum_eq]
      refine tsum_congr fun j ↦ ?_
      dsimp only [H_fun, g_fun]
      rw [Finset.mul_sum]
    have hφ_sum := coeFn_finset_sum_Lp s
      (fun k ↦ a k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k))
    have hall : ∀ᵐ x ∂μ, ∀ k ∈ s,
        (⇑(a k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k)) : _) x =
          a k * (cd * Complex.exp ((⟪zLatticeVec (n_k k), x⟫_ℝ : ℂ) * Complex.I) -
            cd * Complex.exp ((⟪t_k k, x⟫_ℝ : ℂ) * Complex.I)) := by
      refine ae_ball_finset s fun k _ ↦ ?_
      filter_upwards [Lp.coeFn_smul (a k) (baileyLatticeExp n_k k - baileyPerturbedExp t_k k),
        Lp.coeFn_sub (baileyLatticeExp n_k k) (baileyPerturbedExp t_k k),
        Lp.coeFn_smul cd (expRestrictLp (piCube d) (zLatticeVec (n_k k))),
        Lp.coeFn_smul cd (expRestrictLp (piCube d) (t_k k)),
        coeFn_expRestrictLp (piCube d) (zLatticeVec (n_k k)),
        coeFn_expRestrictLp (piCube d) (t_k k)] with x hx1 hx2 hx3 hx4 hx5 hx6
      rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, Pi.sub_apply]
      congr 1
      change (⇑(baileyLatticeExp n_k k) : _) x - (⇑(baileyPerturbedExp t_k k) : _) x = _
      rw [baileyLatticeExp_apply, baileyPerturbedExp_apply, hx3, hx4, Pi.smul_apply,
        Pi.smul_apply, smul_eq_mul, smul_eq_mul, hx5, hx6]
    filter_upwards [hφ_sum, hall] with x hx1 hx2
    rw [hx1, Finset.sum_congr rfl (fun k hk ↦ hx2 k hk), hpt x]
  have hpt_summable : ∀ x : EuclideanSpace ℝ (Fin d), Summable fun j : J ↦ H_fun j x := by
    intro x
    refine ((hasSum_sum fun k (_ : k ∈ s) ↦
      (summable_taylor_term δ x k
        (a k * (cd * Complex.exp ((⟪zLatticeVec (n_k k), x⟫_ℝ : ℂ) * Complex.I)))).hasSum).summable
      ).congr fun j ↦ ?_
    dsimp only [H_fun, g_fun]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hsum_ae : (⇑(∑' j : J, H_lp j) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[μ]
      fun x ↦ ∑' j : J, H_fun j x :=
    coeFn_tsum_Lp_multiIndex hH_summable (fun j ↦ (hH_mem j).coeFn_toLp) hpt_summable
  have hφ_eq : φ = -(∑' j : J, H_lp j) := by
    refine Lp.ext ?_
    filter_upwards [hφ_ae, hsum_ae, Lp.coeFn_neg (∑' j : J, H_lp j)] with x hx1 hx2 hx3
    rw [hx1, hx3, Pi.neg_apply, hx2]
  calc ‖φ‖ = ‖∑' j : J, H_lp j‖ := by rw [hφ_eq, norm_neg]
    _ ≤ ∑' j : J, ‖H_lp j‖ := norm_tsum_le_tsum_norm hH_norm_summable
    _ ≤ ∑' j : J,
          (∏ l : Fin d, (Real.pi * M) ^ (j.1 l) / ((j.1 l).factorial : ℝ)) *
            Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2) :=
        Summable.tsum_le_tsum hH_norm_le hH_norm_summable hsum_bound
    _ = (Real.exp (Real.pi * (d : ℝ) * M) - 1) * Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2) := by
        rw [tsum_mul_right, tsum_nonneg_piCube_tail_eq hM₀]

/-- **Lemma 5.3** (`\label{finiteversion}`, `\label{norm}`): for any bijection `n_k : ℕ → ℤ^d`,
arbitrary nodes `t_k : ℕ → ℝ^d`, nonempty finite index set `s : Finset ℕ`, and coefficients
`a : ℕ → ℂ`,
`‖∑ k ∈ s, a k • (e_k k - f_k k)‖ ≤ (exp (π d M) - 1) * √(∑ k ∈ s, ‖a k‖ ^ 2)`
where `M = sup_{k ∈ s} ‖t_k k - zLatticeVec (n_k k)‖_∞`. -/
theorem norm_sum_smul_sub_exp_le {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    (t_k : ℕ → EuclideanSpace ℝ (Fin d)) (s : Finset ℕ) (hs : s.Nonempty) (a : ℕ → ℂ) :
    let M : ℝ := s.sup' hs fun k ↦ ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖
    ‖∑ k ∈ s, a k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k)‖ ≤
      (Real.exp (Real.pi * (d : ℝ) * M) - 1) * Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2) := by
  intro M
  obtain ⟨k₀, hk₀⟩ := hs
  have hM₀ : 0 ≤ M :=
    (norm_nonneg _).trans
      (Finset.le_sup' (fun k ↦ ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖) hk₀)
  exact norm_sum_smul_sub_exp_le_aux hn t_k s a hM₀ fun k hk ↦
    Finset.le_sup' (fun m ↦ ‖WithLp.ofLp (t_k m - zLatticeVec (n_k m))‖) hk

/-- Uniform-bound variant of Lemma 5.3 applicable to any finite subset `s : Finset ℕ` (including
`s = ∅`). -/
theorem norm_sum_smul_sub_exp_le_of_forall {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    (t_k : ℕ → EuclideanSpace ℝ (Fin d)) (s : Finset ℕ) (a : ℕ → ℂ) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ k ∈ s, ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖ ≤ M) :
    ‖∑ k ∈ s, a k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k)‖ ≤
      (Real.exp (Real.pi * (d : ℝ) * M) - 1) * Real.sqrt (∑ k ∈ s, ‖a k‖ ^ 2) :=
  norm_sum_smul_sub_exp_le_aux hn t_k s a hM₀ hM

lemma exists_unique_perturbation_clm {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    {t_k : ℕ → EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ k : ℕ, ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖ ≤ L) :
    ∃! T : Lp ℂ 2 (volume.restrict (piCube d)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube d)),
      (∀ k : ℕ, T (baileyLatticeExp n_k k) = baileyLatticeExp n_k k - baileyPerturbedExp t_k k) ∧
        ‖T‖ ≤ Real.exp (Real.pi * (d : ℝ) * L) - 1 := by
  let H := Lp ℂ 2 (volume.restrict (piCube d))
  let b : HilbertBasis ℕ ℂ H := baileyLatticeHilbertBasis hn
  let C : ℝ := Real.exp (Real.pi * (d : ℝ) * L) - 1
  have hC₀ : 0 ≤ C := by
    dsimp only [C]
    linarith [Real.one_le_exp (by positivity : 0 ≤ Real.pi * (d : ℝ) * L)]
  let partialSum (x : H) (N : ℕ) : H :=
    ∑ k ∈ Finset.range N, b.repr x k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k)
  have hpartial_norm : ∀ (x : H) (s : Finset ℕ),
      ‖∑ k ∈ s, b.repr x k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k)‖ ≤
        C * Real.sqrt (∑ k ∈ s, ‖b.repr x k‖ ^ 2) := fun x s ↦
    norm_sum_smul_sub_exp_le_of_forall hn t_k s (b.repr x) hL₀ fun k _ ↦ hL k
  have hsq_summable : ∀ x : H, Summable fun k : ℕ ↦ ‖b.repr x k‖ ^ 2 := fun x ↦ by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    simpa [h2, Real.rpow_two] using
      (lp.hasSum_norm (p := 2) (by rw [h2]; positivity) (b.repr x)).summable
  have hsq_tsum : ∀ x : H, (∑' k : ℕ, ‖b.repr x k‖ ^ 2) = ‖x‖ ^ 2 := fun x ↦ by
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hs := lp.hasSum_norm (p := 2) (by rw [h2]; positivity) (b.repr x)
    rw [h2] at hs
    simpa [Real.rpow_two, b.repr.norm_map] using hs.tsum_eq
  have hcauchy : ∀ x : H, CauchySeq (partialSum x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hc_sq : CauchySeq fun N : ℕ ↦ ∑ k ∈ Finset.range N, ‖b.repr x k‖ ^ 2 :=
      (hsq_summable x).hasSum.tendsto_sum_nat.cauchySeq
    rw [Metric.cauchySeq_iff] at hc_sq
    let δ : ℝ := (ε / (C + 1)) ^ 2
    obtain ⟨N₀, hN₀⟩ := hc_sq δ (by positivity)
    have haux : ∀ m n : ℕ, N₀ ≤ m → m ≤ n → dist (partialSum x m) (partialSum x n) < ε := by
      intro m n hm hle
      have hmn : N₀ ≤ n := hm.trans hle
      have hdiff : partialSum x n - partialSum x m =
          ∑ k ∈ Finset.Ico m n,
            b.repr x k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k) := by
        dsimp only [partialSum]
        rw [← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left]
      have hsq_diff : ∑ k ∈ Finset.Ico m n, ‖b.repr x k‖ ^ 2 < δ := by
        have hd := hN₀ n hmn m hm
        rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico _ hle, add_sub_cancel_left,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hd
        exact hd
      rw [dist_eq_norm, norm_sub_rev, hdiff]
      have hsqrt_pos : 0 < Real.sqrt δ := by
        dsimp only [δ]
        rw [Real.sqrt_sq (by positivity)]
        positivity
      calc ‖∑ k ∈ Finset.Ico m n,
              b.repr x k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k)‖
          ≤ C * Real.sqrt (∑ k ∈ Finset.Ico m n, ‖b.repr x k‖ ^ 2) := hpartial_norm x _
        _ ≤ C * Real.sqrt δ :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq_diff.le) hC₀
        _ < (C + 1) * Real.sqrt δ := by linarith
        _ = (C + 1) * (ε / (C + 1)) := by
            dsimp only [δ]
            rw [Real.sqrt_sq (by positivity)]
        _ = ε := mul_div_cancel₀ ε (by positivity)
    refine ⟨N₀, fun m hm n hmn ↦ ?_⟩
    rcases le_total m n with hle | hle
    · exact haux m n hm hle
    · rw [dist_comm]
      exact haux n m hmn hle
  choose T_fun hT_lim using fun x : H ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  have hT_bound : ∀ x : H, ‖T_fun x‖ ≤ C * ‖x‖ := by
    intro x
    have hle_N : ∀ N : ℕ, ‖partialSum x N‖ ≤ C * ‖x‖ := fun N ↦ by
      calc ‖partialSum x N‖ ≤ C * Real.sqrt (∑ k ∈ Finset.range N, ‖b.repr x k‖ ^ 2) :=
            hpartial_norm x (Finset.range N)
        _ ≤ C * Real.sqrt (‖x‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC₀
            rw [← hsq_tsum x]
            exact (hsq_summable x).sum_le_tsum (Finset.range N) fun _ _ ↦ sq_nonneg _
        _ = C * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
    exact le_of_tendsto_of_tendsto (hT_lim x).norm tendsto_const_nhds (Eventually.of_forall hle_N)
  let T_lin : H →ₗ[ℂ] H :=
    { toFun := T_fun
      map_add' := fun x y ↦ by
        have hsum_N : ∀ N : ℕ, partialSum (x + y) N = partialSum x N + partialSum y N := fun N ↦ by
          simp only [partialSum, map_add, lp.coeFn_add, Pi.add_apply, add_smul,
            Finset.sum_add_distrib]
        have hlim1 : Tendsto (partialSum (x + y)) atTop (𝓝 (T_fun x + T_fun y)) :=
          ((hT_lim x).add (hT_lim y)).congr fun N ↦ (hsum_N N).symm
        exact tendsto_nhds_unique (hT_lim (x + y)) hlim1
      map_smul' := fun r x ↦ by
        have hsm_N : ∀ N : ℕ, partialSum (r • x) N = r • partialSum x N := fun N ↦ by
          simp only [partialSum, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
            Finset.smul_sum]
        have hlim1 : Tendsto (partialSum (r • x)) atTop (𝓝 (r • T_fun x)) :=
          ((hT_lim x).const_smul r).congr fun N ↦ (hsm_N N).symm
        exact tendsto_nhds_unique (hT_lim (r • x)) hlim1 }
  let T : H →L[ℂ] H := LinearMap.mkContinuous T_lin C hT_bound
  have hT_basis : ∀ k : ℕ,
      T (baileyLatticeExp n_k k) = baileyLatticeExp n_k k - baileyPerturbedExp t_k k := by
    intro k
    have hev : ∀ᶠ N in atTop, partialSum (baileyLatticeExp n_k k) N =
        baileyLatticeExp n_k k - baileyPerturbedExp t_k k := by
      refine eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩
      dsimp only [partialSum]
      rw [Finset.sum_eq_single k]
      · have hrep : b.repr (baileyLatticeExp n_k k) k = 1 := by
          rw [← baileyLatticeHilbertBasis_apply hn k, b.repr_self, lp.single_apply,
            Pi.single_eq_same]
        rw [hrep, one_smul]
      · intro m _ hmk
        have hrep : b.repr (baileyLatticeExp n_k k) m = 0 := by
          rw [← baileyLatticeHilbertBasis_apply hn k, b.repr_self, lp.single_apply,
            Pi.single_eq_of_ne hmk]
        rw [hrep, zero_smul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hN)) hnot
    exact tendsto_nhds_unique (hT_lim (baileyLatticeExp n_k k)) (tendsto_const_nhds.congr'
      (hev.mono fun _ h ↦ h.symm))
  refine ⟨T, ⟨hT_basis, LinearMap.mkContinuous_norm_le T_lin hC₀ hT_bound⟩, ?_⟩
  rintro T' ⟨hT'_basis, _⟩
  ext1 x
  have hrepr := b.hasSum_repr x
  have h1 : Tendsto (fun N : ℕ ↦ T' (∑ k ∈ Finset.range N, b.repr x k • b k)) atTop (𝓝 (T' x)) :=
    (T'.continuous.tendsto x).comp hrepr.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ ↦ T' (∑ k ∈ Finset.range N, b.repr x k • b k)) atTop (𝓝 (T x)) := by
    refine (hT_lim x).congr fun N ↦ ?_
    rw [map_sum]
    dsimp only [partialSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, baileyLatticeHilbertBasis_apply hn k, hT'_basis k]
  exact tendsto_nhds_unique h1 h2

/-- Canonical bounded linear perturbation difference operator
`T : L²([-π, π]^d) →L[ℂ] L²([-π, π]^d)` mapping `e_k k ↦ e_k k - f_k k` when
`sup_k ‖t_k k - n_k k‖_∞ < ∞` (and `0` otherwise). -/
def perturbationDiffOp {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    (t_k : ℕ → EuclideanSpace ℝ (Fin d)) :
    Lp ℂ 2 (volume.restrict (piCube d)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube d)) :=
  @dite _ (∃ L : ℝ, 0 ≤ L ∧ ∀ k : ℕ, ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖ ≤ L)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_unique_perturbation_clm hn h.choose_spec.1 h.choose_spec.2))
    (fun _ ↦ 0)

theorem perturbationDiffOp_def {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    (t_k : ℕ → EuclideanSpace ℝ (Fin d)) :
    perturbationDiffOp hn t_k =
      @dite _ (∃ L : ℝ, 0 ≤ L ∧ ∀ k : ℕ, ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖ ≤ L)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose
          (exists_unique_perturbation_clm hn h.choose_spec.1 h.choose_spec.2))
        (fun _ ↦ 0) :=
  rfl

theorem perturbationDiffOp_apply_basis {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    {t_k : ℕ → EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ k : ℕ, ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖ ≤ L) (k : ℕ) :
    perturbationDiffOp hn t_k (baileyLatticeExp n_k k) =
      baileyLatticeExp n_k k - baileyPerturbedExp t_k k := by
  have hex : ∃ L' : ℝ, 0 ≤ L' ∧ ∀ m : ℕ, ‖WithLp.ofLp (t_k m - zLatticeVec (n_k m))‖ ≤ L' :=
    ⟨L, hL₀, hL⟩
  simp only [perturbationDiffOp_def, hex, ↓reduceDIte]
  exact (Classical.choose_spec
    (exists_unique_perturbation_clm hn hex.choose_spec.1 hex.choose_spec.2)).1.1 k

theorem norm_perturbationDiffOp_le {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    {t_k : ℕ → EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ k : ℕ, ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖ ≤ L) :
    ‖perturbationDiffOp hn t_k‖ ≤ Real.exp (Real.pi * (d : ℝ) * L) - 1 := by
  obtain ⟨T', ⟨hT'_basis, hT'_norm⟩, _⟩ := exists_unique_perturbation_clm hn hL₀ hL
  have heq : perturbationDiffOp hn t_k = T' := by
    let b := baileyLatticeHilbertBasis hn
    ext1 x
    have hrepr := b.hasSum_repr x
    have h1 := ((perturbationDiffOp hn t_k).continuous.tendsto x).comp hrepr.tendsto_sum_nat
    have h2 := (T'.continuous.tendsto x).comp hrepr.tendsto_sum_nat
    refine tendsto_nhds_unique h1 (h2.congr fun N ↦ ?_)
    dsimp only [Function.comp_def]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, baileyLatticeHilbertBasis_apply hn k,
      perturbationDiffOp_apply_basis hn hL₀ hL k, hT'_basis k]
  rwa [heq]

/-- **Corollary 5.4** (`\label{estimate}`, `\label{norm2}`): if `‖t_k k - n_k k‖_∞ ≤ L` for all
`k : ℕ`, there exists a unique bounded linear operator `T` on `L²([-π, π]^d)` with
`T (e_k k) = e_k k - f_k k` for all `k` and `‖T‖ ≤ exp (π d L) - 1`. -/
theorem exists_unique_perturbationDiffOp {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    {t_k : ℕ → EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ k : ℕ, ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖ ≤ L) :
    ∃! T : Lp ℂ 2 (volume.restrict (piCube d)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube d)),
      (∀ k : ℕ, T (baileyLatticeExp n_k k) = baileyLatticeExp n_k k - baileyPerturbedExp t_k k) ∧
        ‖T‖ ≤ Real.exp (Real.pi * (d : ℝ) * L) - 1 :=
  exists_unique_perturbation_clm hn hL₀ hL

/-- Finite-rank truncation `T_l` of `perturbationDiffOp` mapping `e_k k ↦ e_k k - f_k k` for
`k < l` and `0` for `l ≤ k`. -/
def truncPerturbationDiffOp {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    (t_k : ℕ → EuclideanSpace ℝ (Fin d)) (l : ℕ) :
    Lp ℂ 2 (volume.restrict (piCube d)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube d)) :=
  ∑ k ∈ Finset.range l,
    ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 k).comp
      (baileyLatticeHilbertBasis hn).repr.toLinearIsometry.toContinuousLinearMap).smulRight
        (perturbationDiffOp hn t_k (baileyLatticeExp n_k k))

theorem truncPerturbationDiffOp_def {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    (t_k : ℕ → EuclideanSpace ℝ (Fin d)) (l : ℕ) :
    truncPerturbationDiffOp hn t_k l =
      ∑ k ∈ Finset.range l,
        ((lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 k).comp
          (baileyLatticeHilbertBasis hn).repr.toLinearIsometry.toContinuousLinearMap).smulRight
            (perturbationDiffOp hn t_k (baileyLatticeExp n_k k)) :=
  rfl

@[simp, grind =]
theorem truncPerturbationDiffOp_apply {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    (t_k : ℕ → EuclideanSpace ℝ (Fin d)) (l : ℕ)
    (x : Lp ℂ 2 (volume.restrict (piCube d))) :
    truncPerturbationDiffOp hn t_k l x =
      ∑ k ∈ Finset.range l,
        (baileyLatticeHilbertBasis hn).repr x k •
          perturbationDiffOp hn t_k (baileyLatticeExp n_k k) := by
  rw [truncPerturbationDiffOp_def, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply]
  rfl

theorem truncPerturbationDiffOp_apply_basis {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    {t_k : ℕ → EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ k : ℕ, ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖ ≤ L) (l k : ℕ) :
    truncPerturbationDiffOp hn t_k l (baileyLatticeExp n_k k) =
      if k < l then baileyLatticeExp n_k k - baileyPerturbedExp t_k k else 0 := by
  rw [truncPerturbationDiffOp_apply, ← baileyLatticeHilbertBasis_apply hn k]
  by_cases hkl : k < l
  · simp only [hkl, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · rw [(baileyLatticeHilbertBasis hn).repr_self, lp.single_apply, Pi.single_eq_same, one_smul,
        baileyLatticeHilbertBasis_apply, perturbationDiffOp_apply_basis hn hL₀ hL k]
    · intro m _ hmk
      rw [(baileyLatticeHilbertBasis hn).repr_self, lp.single_apply, Pi.single_eq_of_ne hmk,
        zero_smul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hkl) hnot
  · simp only [hkl, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmk : m ≠ k := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm) (Nat.le_of_not_lt hkl))
    rw [(baileyLatticeHilbertBasis hn).repr_self, lp.single_apply, Pi.single_eq_of_ne hmk,
      zero_smul]

private lemma isCompactOperator_truncPerturbationDiffOp {n_k : ℕ → (Fin d → ℤ)}
    (hn : Function.Bijective n_k) (t_k : ℕ → EuclideanSpace ℝ (Fin d)) (l : ℕ) :
    IsCompactOperator (truncPerturbationDiffOp hn t_k l) := by
  rw [truncPerturbationDiffOp_def]
  induction l with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact isCompactOperator_zero
  | succ l ih =>
      rw [Finset.sum_range_succ]
      refine ih.add ?_
      let φ_l := (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 l).comp
        (baileyLatticeHilbertBasis hn).repr.toLinearIsometry.toContinuousLinearMap
      let ψ_l := (ContinuousLinearMap.id ℂ ℂ).smulRight
        (perturbationDiffOp hn t_k (baileyLatticeExp n_k l))
      have hfac : φ_l.smulRight (perturbationDiffOp hn t_k (baileyLatticeExp n_k l)) =
          ψ_l.comp φ_l := by
        ext1 x
        simp [φ_l, ψ_l]
      rw [hfac]
      exact (isCompactOperator_of_locallyCompactSpace_dom φ_l).clm_comp ψ_l

lemma exists_bound_of_tendsto_zero {u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k)
    (hlim : Tendsto u atTop (𝓝 0)) : ∃ L : ℝ, 0 ≤ L ∧ ∀ k : ℕ, u k ≤ L := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  let s : Finset ℕ := insert 0 (Finset.range N)
  refine ⟨max 1 (s.sup' (Finset.insert_nonempty 0 _) u), zero_le_one.trans (le_max_left _ _),
    fun k ↦ ?_⟩
  by_cases hk : k < N
  · exact (Finset.le_sup' u (Finset.mem_insert_of_mem (Finset.mem_range.mpr hk))).trans
      (le_max_right _ _)
  · have hd := hN k (Nat.le_of_not_lt hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu0 k)] at hd
    exact hd.le.trans (le_max_left _ _)

/-- **Corollary 5.5** (`\label{truncate}`): if `‖t_k k - n_k k‖_∞ → 0` as `k → ∞`, then the
finite-rank truncations `T_l` converge to `T` in operator norm and `T` is a compact operator. -/
theorem tendsto_truncPerturbationDiffOp_and_isCompactOperator {n_k : ℕ → (Fin d → ℤ)}
    (hn : Function.Bijective n_k) {t_k : ℕ → EuclideanSpace ℝ (Fin d)}
    (hlim : Tendsto (fun k : ℕ ↦ ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖) atTop (𝓝 0)) :
    Tendsto (fun l : ℕ ↦ truncPerturbationDiffOp hn t_k l) atTop
      (𝓝 (perturbationDiffOp hn t_k)) ∧
      IsCompactOperator (perturbationDiffOp hn t_k) := by
  let H := Lp ℂ 2 (volume.restrict (piCube d))
  let b : HilbertBasis ℕ ℂ H := baileyLatticeHilbertBasis hn
  let T : H →L[ℂ] H := perturbationDiffOp hn t_k
  obtain ⟨L, hL₀, hL⟩ := exists_bound_of_tendsto_zero (fun _ ↦ norm_nonneg _) hlim
  have hT_basis := perturbationDiffOp_apply_basis hn hL₀ hL
  have ht_conv : Tendsto (fun l : ℕ ↦ truncPerturbationDiffOp hn t_k l) atTop (𝓝 T) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hexp_lim : Tendsto (fun δ : ℝ ↦ Real.exp (Real.pi * (d : ℝ) * δ) - 1) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun δ : ℝ ↦ Real.exp (Real.pi * (d : ℝ) * δ) - 1 := by fun_prop
      simpa using hc.tendsto 0
    obtain ⟨η, hη, hη_bound⟩ := Metric.tendsto_nhds_nhds.mp hexp_lim (ε / 2) (half_pos hε)
    let η' : ℝ := η / 2
    have hη' : 0 < η' := half_pos hη
    obtain ⟨L₀, hL₀_lim⟩ := Metric.tendsto_atTop.mp hlim η' hη'
    refine ⟨L₀, fun l hl ↦ ?_⟩
    rw [dist_eq_norm]
    have hop_le : ‖truncPerturbationDiffOp hn t_k l - T‖ ≤ ε / 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_
      have hrepr := b.hasSum_repr x
      have hT_lim : Tendsto (fun N : ℕ ↦
          ∑ k ∈ Finset.range N, b.repr x k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k))
          atTop (𝓝 (T x)) := by
        have h1 := (T.continuous.tendsto x).comp hrepr.tendsto_sum_nat
        refine h1.congr fun N ↦ ?_
        dsimp only [Function.comp_def]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, baileyLatticeHilbertBasis_apply hn k, hT_basis k]
      have hdiff_lim : Tendsto (fun N : ℕ ↦
          ∑ k ∈ Finset.Ico l N, b.repr x k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k))
          atTop (𝓝 (T x - truncPerturbationDiffOp hn t_k l x)) := by
        have hsub := hT_lim.sub (tendsto_const_nhds (x := truncPerturbationDiffOp hn t_k l x))
        refine hsub.congr' ?_
        refine (eventually_atTop.mpr ⟨l, fun N hN ↦ ?_⟩)
        dsimp only
        rw [← Finset.sum_range_add_sum_Ico _ hN]
        have hhead : ∑ k ∈ Finset.range l,
            b.repr x k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k) =
            truncPerturbationDiffOp hn t_k l x := by
          rw [truncPerturbationDiffOp_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hT_basis k]
        rw [hhead, add_sub_cancel_left]
      have hsq_summable : Summable fun k : ℕ ↦ ‖b.repr x k‖ ^ 2 := by
        have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
        simpa [h2, Real.rpow_two] using
          (lp.hasSum_norm (p := 2) (by rw [h2]; positivity) (b.repr x)).summable
      have hsq_tsum : (∑' k : ℕ, ‖b.repr x k‖ ^ 2) = ‖x‖ ^ 2 := by
        have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
        have hs := lp.hasSum_norm (p := 2) (by rw [h2]; positivity) (b.repr x)
        rw [h2] at hs
        simpa [Real.rpow_two, b.repr.norm_map] using hs.tsum_eq
      have hδ_le : Real.exp (Real.pi * (d : ℝ) * η') - 1 ≤ ε / 2 := by
        have hdist : dist η' 0 < η := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hη']
          exact half_lt_self hη
        have h0 := hη_bound hdist
        rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h0
        · exact h0.le
        · linarith [Real.one_le_exp (by positivity : 0 ≤ Real.pi * (d : ℝ) * η')]
      have hbound_N : ∀ N ≥ l,
          ‖∑ k ∈ Finset.Ico l N,
            b.repr x k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k)‖ ≤
            (ε / 2) * ‖x‖ := by
        intro N _
        have hM_ico : ∀ k ∈ Finset.Ico l N,
            ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖ ≤ η' := by
          intro k hk
          have hkl : L₀ ≤ k := hl.trans (Finset.mem_Ico.mp hk).1
          have hd := hL₀_lim k hkl
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
          exact hd.le
        calc ‖∑ k ∈ Finset.Ico l N,
                b.repr x k • (baileyLatticeExp n_k k - baileyPerturbedExp t_k k)‖
            ≤ (Real.exp (Real.pi * (d : ℝ) * η') - 1) *
                Real.sqrt (∑ k ∈ Finset.Ico l N, ‖b.repr x k‖ ^ 2) :=
              norm_sum_smul_sub_exp_le_of_forall hn t_k (Finset.Ico l N) (b.repr x) hη'.le hM_ico
          _ ≤ (ε / 2) * Real.sqrt (‖x‖ ^ 2) := by
              refine mul_le_mul hδ_le (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (half_pos hε).le
              rw [← hsq_tsum]
              exact hsq_summable.sum_le_tsum (Finset.Ico l N) fun _ _ ↦ sq_nonneg _
          _ = (ε / 2) * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
      have hlim_norm := le_of_tendsto_of_tendsto hdiff_lim.norm tendsto_const_nhds
        ((eventually_atTop.mpr ⟨l, hbound_N⟩))
      rw [sub_apply, norm_sub_rev]
      exact hlim_norm
    exact hop_le.trans_lt (half_lt_self hε)
  exact ⟨ht_conv, isCompactOperator_of_tendsto ht_conv
    (Eventually.of_forall (isCompactOperator_truncPerturbationDiffOp hn t_k))⟩

end PerturbationEstimates

/-! ### 2. Finite-Section Gram Matrices & Truncated Frame Inverse (Theorem 5.1 Step 1) -/

section FiniteSectionFrameOp

variable {d : ℕ}

/-- Standard orthonormal Hilbert basis `(h_k)_{k ∈ ℕ}` of `ℓ²(ℕ, ℂ)`. -/
def stdEll2Basis : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2))

theorem stdEll2Basis_def :
    stdEll2Basis = HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
  rfl

@[simp, grind =]
theorem stdEll2Basis_apply (k : ℕ) :
    stdEll2Basis k = lp.single 2 k (1 : ℂ) := by
  rw [← stdEll2Basis.repr_symm_single k]
  rfl

/-- `l × l` Gram matrix `G_l` with `(i, j)` entry `baileySINC (π • (t_k j - t_k i))`. -/
def rieszGramMatrix (t_k : ℕ → EuclideanSpace ℝ (Fin d)) (l : ℕ) : Matrix (Fin l) (Fin l) ℂ :=
  Matrix.of fun (i j : Fin l) ↦ (baileySINC (Real.pi • (t_k j.1 - t_k i.1)) : ℂ)

theorem rieszGramMatrix_def (t_k : ℕ → EuclideanSpace ℝ (Fin d)) (l : ℕ) :
    rieszGramMatrix t_k l =
      Matrix.of fun (i j : Fin l) ↦ (baileySINC (Real.pi • (t_k j.1 - t_k i.1)) : ℂ) :=
  rfl

@[simp, grind =]
theorem rieszGramMatrix_apply (t_k : ℕ → EuclideanSpace ℝ (Fin d)) (l : ℕ) (i j : Fin l) :
    rieszGramMatrix t_k l i j = (baileySINC (Real.pi • (t_k j.1 - t_k i.1)) : ℂ) :=
  rfl

/-- Unitary conjugation `U ∘L K ∘L U.symm` on bounded linear operators induced by a
`LinearIsometryEquiv`. -/
def lieConjCLM {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (U : H₁ ≃ₗᵢ[𝕜] H₂) (K : H₁ →L[𝕜] H₁) : H₂ →L[𝕜] H₂ :=
  U.toLinearIsometry.toContinuousLinearMap ∘L K ∘L U.symm.toLinearIsometry.toContinuousLinearMap

@[simp, grind =]
theorem lieConjCLM_apply {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (U : H₁ ≃ₗᵢ[𝕜] H₂) (K : H₁ →L[𝕜] H₁) (x : H₂) :
    lieConjCLM U K x = U (K (U.symm x)) :=
  rfl

@[simp]
theorem lieConjCLM_one {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (U : H₁ ≃ₗᵢ[𝕜] H₂) :
    lieConjCLM U 1 = 1 := by
  ext1 x
  simp [lieConjCLM_apply]

@[simp]
theorem lieConjCLM_sub {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (U : H₁ ≃ₗᵢ[𝕜] H₂) (A B : H₁ →L[𝕜] H₁) :
    lieConjCLM U (A - B) = lieConjCLM U A - lieConjCLM U B := by
  ext1 x
  simp [lieConjCLM_apply]

@[simp]
theorem lieConjCLM_mul {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (U : H₁ ≃ₗᵢ[𝕜] H₂) (A B : H₁ →L[𝕜] H₁) :
    lieConjCLM U (A * B) = lieConjCLM U A * lieConjCLM U B := by
  ext1 x
  simp [lieConjCLM_apply]

/-- Inverse frame Gram operator `B = ((I - T)^* (I - T))⁻¹` on `ℓ²(ℕ, ℂ)` conjugated via the
lattice Fourier orthonormal basis `baileyLatticeHilbertBasis hn`. -/
def rieszFrameInvOp {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    (t_k : ℕ → EuclideanSpace ℝ (Fin d)) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let Tℓ2 := lieConjCLM (baileyLatticeHilbertBasis hn).repr (perturbationDiffOp hn t_k)
  Ring.inverse ((1 - Tℓ2).adjoint * (1 - Tℓ2))

theorem rieszFrameInvOp_def {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    (t_k : ℕ → EuclideanSpace ℝ (Fin d)) :
    rieszFrameInvOp hn t_k =
      let Tℓ2 := lieConjCLM (baileyLatticeHilbertBasis hn).repr (perturbationDiffOp hn t_k)
      Ring.inverse ((1 - Tℓ2).adjoint * (1 - Tℓ2)) :=
  rfl

/-- Finite-section approximation `B_l = (I - P_l) + ι_l G_l⁻¹ P_l` on `ℓ²(ℕ, ℂ)`. -/
def truncRieszFrameInvOp (t_k : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
  | 0 => 1
  | n + 1 =>
      (1 - stdEll2Basis.finiteProjection n) +
        (stdEll2Basis.finiteInclusion n).cornerEmbedding
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (rieszGramMatrix t_k (n + 1))⁻¹)

/-- Coordinate action of the finite-section inverse approximation `truncRieszFrameInvOp`. -/
theorem truncRieszFrameInvOp_apply (t_k : ℕ → EuclideanSpace ℝ (Fin d))
    (y : lp (fun _ : ℕ ↦ ℂ) 2) (l m : ℕ) :
    (truncRieszFrameInvOp t_k l y) m =
      if hm : m < l then
        ((rieszGramMatrix t_k l)⁻¹.mulVec (fun j : Fin l ↦ y j.1)) ⟨m, hm⟩
      else y m := by
  cases l with
  | zero =>
      simp [truncRieszFrameInvOp]
  | succ n =>
      dsimp only [truncRieszFrameInvOp]
      rw [add_apply, sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
        lp.coeFn_add, Pi.add_apply, lp.coeFn_sub, Pi.sub_apply,
        LinearIsometry.cornerEmbedding_apply_apply, HilbertBasis.adjoint_finiteInclusion]
      have hproj : (stdEll2Basis.finiteProjection n y) m = if m < n + 1 then y m else 0 :=
        stdEll2Basis.repr_finiteProjection n y m
      have hinc : (stdEll2Basis.finiteInclusion n
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (rieszGramMatrix t_k (n + 1))⁻¹
            (stdEll2Basis.coordinateCutoff n y))) m =
          if hm : m < n + 1 then
            ((rieszGramMatrix t_k (n + 1))⁻¹.mulVec (fun j : Fin (n + 1) ↦ y j.1)) ⟨m, hm⟩
          else 0 := by
        set w := Matrix.toEuclideanCLM (𝕜 := ℂ) (rieszGramMatrix t_k (n + 1))⁻¹
          (stdEll2Basis.coordinateCutoff n y)
        rw [stdEll2Basis.finiteInclusion_apply]
        have hsum_eval : ∀ (s : Finset (Fin (n + 1))),
            ((∑ i ∈ s, w i • stdEll2Basis i : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) m =
              ∑ i ∈ s, w i * (if i.1 = m then 1 else 0) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert i s' hi ih =>
              rw [Finset.sum_insert hi, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
                smul_eq_mul, stdEll2Basis_apply, lp.single_apply, Pi.single_apply,
                Finset.sum_insert hi, ih]
              simp only [eq_comm]
        rw [hsum_eval Finset.univ]
        by_cases hm : m < n + 1
        · simp only [hm, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨m, hm⟩]
          · simp only [↓reduceIte, mul_one, w, Matrix.toEuclideanCLM_apply_apply,
              Matrix.mulVec, dotProduct]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [stdEll2Basis.coordinateCutoff_apply n y j]
            rfl
          · intro i _ him
            have hne : i.1 ≠ m := fun h ↦ him (Fin.ext h)
            simp [hne]
          · intro hnot
            exact absurd (Finset.mem_univ _) hnot
        · simp only [hm, ↓reduceDIte]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : i.1 ≠ m := fun h ↦ hm (h ▸ i.2)
          simp [hne]
      rw [hproj, hinc]
      by_cases hm : m < n + 1
      · simp [hm]
      · simp [hm]

private lemma inner_baileyPerturbedExp (t₁ t₂ : EuclideanSpace ℝ (Fin d)) :
    ⟪(((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) t₁,
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) t₂⟫_ℂ =
      (baileySINC (Real.pi • (t₂ - t₁)) : ℂ) := by
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add (by positivity), show -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) by ring]
  have hinner : ⟪expRestrictLp (piCube d) t₁, expRestrictLp (piCube d) t₂⟫_ℂ =
      ∫ ξ in piCube d, Complex.exp ((⟪t₂ - t₁, ξ⟫_ℝ : ℂ) * Complex.I) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expRestrictLp (piCube d) t₁, coeFn_expRestrictLp (piCube d) t₂]
      with ξ hξ₁ hξ₂
    rw [hξ₁, hξ₂, RCLike.inner_apply, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, inner_sub_left, Complex.ofReal_sub]
    ring
  have hbailey := baileyFourier_indicator_piCube_exp t₂ t₁
  rw [baileyFourier_apply] at hbailey
  have hint_eq : ∫ ξ in piCube d, Complex.exp ((⟪t₂ - t₁, ξ⟫_ℝ : ℂ) * Complex.I) =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        Complex.exp (-((⟪t₁, ξ⟫_ℝ : ℂ) * Complex.I)) *
          (piCube d).indicator (fun ξ ↦ Complex.exp ((⟪t₂, ξ⟫_ℝ : ℂ) * Complex.I)) ξ := by
    rw [← integral_indicator (measurableSet_piCube d)]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    by_cases hmem : ξ ∈ piCube d
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, ← Complex.exp_add]
      congr 1
      simp only [inner_sub_left, Complex.ofReal_sub]
      ring
    · simp [hmem]
  rw [hinner, hint_eq, ← Complex.real_smul, hbailey,
    show Real.pi • (t₁ - t₂) = -(Real.pi • (t₂ - t₁)) by rw [← smul_neg, neg_sub],
    baileySINC_neg]

private lemma isUnit_one_sub_perturbationDiffOp_of_isRieszBasis
    {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    {t_k : ℕ → EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ k : ℕ, ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖ ≤ L)
    {A B : ℝ} (hrb : InnerProductSpace.IsRieszBasis ℂ (baileyPerturbedExp t_k) A B) :
    IsUnit (1 - perturbationDiffOp hn t_k) := by
  let H := Lp ℂ 2 (volume.restrict (piCube d))
  let b := baileyLatticeHilbertBasis hn
  obtain ⟨e', V, hV⟩ :=
    InnerProductSpace.exists_isRieszBasis_iff_exists_hilbertBasis_equiv.mp ⟨A, B, hrb⟩
  let U : H ≃ₗᵢ[ℂ] H := b.repr.trans e'.repr.symm
  let W : H ≃L[ℂ] H := U.toContinuousLinearEquiv.trans V
  have hW_eq : (1 - perturbationDiffOp hn t_k) = (W : H →L[ℂ] H) := by
    have hbasis : ∀ k : ℕ, (1 - perturbationDiffOp hn t_k) (b k) = (W : H →L[ℂ] H) (b k) := by
      intro k
      rw [sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
        baileyLatticeHilbertBasis_apply hn k, perturbationDiffOp_apply_basis hn hL₀ hL k,
        sub_sub_cancel]
      have hUk : U (b k) = e' k := by
        dsimp only [U]
        rw [LinearIsometryEquiv.trans_apply, b.repr_self]
        exact e'.repr_symm_single k
      dsimp only [W]
      rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, ← baileyLatticeHilbertBasis_apply hn k,
        hUk, hV k]
    ext1 x
    have hrepr := b.hasSum_repr x
    have h1 : Tendsto (fun N : ℕ ↦
        (1 - perturbationDiffOp hn t_k) (∑ k ∈ Finset.range N, b.repr x k • b k))
        atTop (𝓝 ((1 - perturbationDiffOp hn t_k) x)) :=
      ((1 - perturbationDiffOp hn t_k).continuous.tendsto x).comp hrepr.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ ↦
        (1 - perturbationDiffOp hn t_k) (∑ k ∈ Finset.range N, b.repr x k • b k))
        atTop (𝓝 ((W : H →L[ℂ] H) x)) := by
      have hW_lim := ((W : H →L[ℂ] H).continuous.tendsto x).comp hrepr.tendsto_sum_nat
      refine hW_lim.congr fun N ↦ ?_
      dsimp only [Function.comp_def]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, map_smul, hbasis k]
    exact tendsto_nhds_unique h1 h2
  rw [hW_eq]
  exact ⟨⟨(W : H →L[ℂ] H), (W.symm : H →L[ℂ] H),
    by ext1 x; simp, by ext1 x; simp⟩, rfl⟩

private lemma isCompactOperator_conj_iff {𝕜 H₁ H₂ : Type*} [RCLike 𝕜] [NormedAddCommGroup H₁]
    [InnerProductSpace 𝕜 H₁] [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]
    (φ : H₁ ≃ₗᵢ[𝕜] H₂) (K : H₁ →L[𝕜] H₁) :
    IsCompactOperator (lieConjCLM φ K) ↔ IsCompactOperator K := by
  refine ⟨fun hK ↦ ?_, fun hK ↦ ?_⟩
  · have heq : K = φ.symm.toLinearIsometry.toContinuousLinearMap ∘L
        (lieConjCLM φ K) ∘L φ.toLinearIsometry.toContinuousLinearMap := by
      ext1 x
      simp [lieConjCLM_apply]
    rw [heq]
    exact (hK.clm_comp φ.symm.toLinearIsometry.toContinuousLinearMap).comp_clm
      φ.toLinearIsometry.toContinuousLinearMap
  · exact (hK.clm_comp φ.toLinearIsometry.toContinuousLinearMap).comp_clm
      φ.symm.toLinearIsometry.toContinuousLinearMap

private lemma rieszGramMatrix_eq_finiteSectionMatrix {n_k : ℕ → (Fin d → ℤ)}
    (hn : Function.Bijective n_k) {t_k : ℕ → EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ k : ℕ, ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖ ≤ L) (n : ℕ) :
    let Tℓ2 := lieConjCLM (baileyLatticeHilbertBasis hn).repr (perturbationDiffOp hn t_k)
    ((1 - Tℓ2).adjoint * (1 - Tℓ2)).finiteSectionMatrix stdEll2Basis n =
      rieszGramMatrix t_k (n + 1) := by
  intro Tℓ2
  let φ := (baileyLatticeHilbertBasis hn).repr
  ext i j
  rw [ContinuousLinearMap.finiteSectionMatrix_apply, rieszGramMatrix_apply,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  have h1 : (1 - Tℓ2) (stdEll2Basis i) = φ (baileyPerturbedExp t_k i.1) := by
    have hst : φ.symm (stdEll2Basis i) = baileyLatticeExp n_k i.1 := by
      rw [stdEll2Basis_apply, (baileyLatticeHilbertBasis hn).repr_symm_single i.1,
        baileyLatticeHilbertBasis_apply]
    dsimp only [Tℓ2]
    rw [sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      lieConjCLM_apply, hst, perturbationDiffOp_apply_basis hn hL₀ hL i.1,
      ← hst, map_sub, φ.apply_symm_apply, sub_sub_cancel]
  have h2 : (1 - Tℓ2) (stdEll2Basis j) = φ (baileyPerturbedExp t_k j.1) := by
    have hst : φ.symm (stdEll2Basis j) = baileyLatticeExp n_k j.1 := by
      rw [stdEll2Basis_apply, (baileyLatticeHilbertBasis hn).repr_symm_single j.1,
        baileyLatticeHilbertBasis_apply]
    dsimp only [Tℓ2]
    rw [sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
      lieConjCLM_apply, hst, perturbationDiffOp_apply_basis hn hL₀ hL j.1,
      ← hst, map_sub, φ.apply_symm_apply, sub_sub_cancel]
  rw [h1, h2, φ.inner_map_map, baileyPerturbedExp_apply, baileyPerturbedExp_apply,
    inner_baileyPerturbedExp]

private lemma rieszGramMatrix_posDef_and_isUnit
    {t_k : ℕ → EuclideanSpace ℝ (Fin d)}
    {A B : ℝ} (hrb : InnerProductSpace.IsRieszBasis ℂ (baileyPerturbedExp t_k) A B) (l : ℕ) :
    (rieszGramMatrix t_k l).PosDef ∧ IsUnit (rieszGramMatrix t_k l) := by
  have hli : LinearIndependent ℂ (baileyPerturbedExp t_k) :=
    (InnerProductSpace.isRieszBasis_iff.mp hrb).1.linearIndependent
  cases l with
  | zero =>
      have hpos : (rieszGramMatrix t_k 0).PosDef := by
        refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
        · ext i
          exact Fin.elim0 i
        · exact absurd (Subsingleton.elim x 0) hx
      exact ⟨hpos, hpos.isUnit⟩
  | succ n =>
      have hgram_eq : Matrix.gram ℂ (fun i : Fin (n + 1) ↦ baileyPerturbedExp t_k i.1) =
          rieszGramMatrix t_k (n + 1) := by
        ext i j
        rw [Matrix.gram_apply, rieszGramMatrix_apply, baileyPerturbedExp_apply,
          baileyPerturbedExp_apply, inner_baileyPerturbedExp]
      obtain ⟨hpos, _, hunit⟩ := Matrix.posDef_gram_of_linearIndependent_nat hli n
      rw [hgram_eq] at hpos hunit
      exact ⟨hpos, hunit⟩

/-- **Theorem 5.1 (Step 1: Operator & Finite-Section Convergence)**: under `Bijective n_k`,
`‖t_k k - n_k k‖_∞ → 0`, and `(f_k)` being a Riesz basis of `L²([-π, π]^d)`:
1. `1 - T` and `B = ((1 - Tℓ2)^* (1 - Tℓ2))⁻¹` are invertible units;
2. `B⁻¹ = 1 + (Tℓ2^* Tℓ2 - Tℓ2 - Tℓ2^*)` is a compact perturbation of the identity;
3. Every `l × l` Gram matrix `G_l` (`rieszGramMatrix t_k l`) is positive definite and invertible,
   and agrees with `(B⁻¹).finiteSectionMatrix stdEll2Basis n` for `l = n + 1`;
4. `B_l = truncRieszFrameInvOp t_k l` converges to `B` in operator norm as `l → ∞`. -/
theorem rieszBasis_frameInvOp_properties {n_k : ℕ → (Fin d → ℤ)} (hn : Function.Bijective n_k)
    {t_k : ℕ → EuclideanSpace ℝ (Fin d)}
    (hlim : Tendsto (fun k : ℕ ↦ ‖WithLp.ofLp (t_k k - zLatticeVec (n_k k))‖) atTop (𝓝 0))
    {A B : ℝ} (hrb : InnerProductSpace.IsRieszBasis ℂ (baileyPerturbedExp t_k) A B) :
    let Tℓ2 := lieConjCLM (baileyLatticeHilbertBasis hn).repr (perturbationDiffOp hn t_k)
    IsUnit (1 - perturbationDiffOp hn t_k) ∧
      IsUnit (rieszFrameInvOp hn t_k) ∧
      Ring.inverse (rieszFrameInvOp hn t_k) =
        1 + (Tℓ2.adjoint * Tℓ2 - Tℓ2 - Tℓ2.adjoint) ∧
      IsCompactOperator (Ring.inverse (rieszFrameInvOp hn t_k) -
        (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      (∀ l : ℕ, (rieszGramMatrix t_k l).PosDef ∧ IsUnit (rieszGramMatrix t_k l)) ∧
      (∀ n : ℕ, (Ring.inverse (rieszFrameInvOp hn t_k)).finiteSectionMatrix stdEll2Basis n =
        rieszGramMatrix t_k (n + 1)) ∧
      Tendsto (fun l : ℕ ↦ truncRieszFrameInvOp t_k l) atTop (𝓝 (rieszFrameInvOp hn t_k)) := by
  intro Tℓ2
  obtain ⟨L, hL₀, hL⟩ := exists_bound_of_tendsto_zero (fun _ ↦ norm_nonneg _) hlim
  have hT_comp : IsCompactOperator (perturbationDiffOp hn t_k) :=
    (tendsto_truncPerturbationDiffOp_and_isCompactOperator hn hlim).2
  have hTℓ2_comp : IsCompactOperator Tℓ2 :=
    (isCompactOperator_conj_iff (baileyLatticeHilbertBasis hn).repr _).mpr hT_comp
  have h1T_unit : IsUnit (1 - perturbationDiffOp hn t_k) :=
    isUnit_one_sub_perturbationDiffOp_of_isRieszBasis hn hL₀ hL hrb
  have h1Tℓ2_unit : IsUnit (1 - Tℓ2) := by
    have hconj : lieConjCLM (baileyLatticeHilbertBasis hn).repr (1 - perturbationDiffOp hn t_k) =
        1 - Tℓ2 := by
      simp [Tℓ2]
    rw [← hconj]
    obtain ⟨u, hu⟩ := h1T_unit
    exact ⟨⟨lieConjCLM (baileyLatticeHilbertBasis hn).repr u.val,
      lieConjCLM (baileyLatticeHilbertBasis hn).repr u.inv,
      by rw [← lieConjCLM_mul, u.val_inv, lieConjCLM_one],
      by rw [← lieConjCLM_mul, u.inv_val, lieConjCLM_one]⟩,
      congrArg (lieConjCLM (baileyLatticeHilbertBasis hn).repr) hu⟩
  have h1Tℓ2_adj_unit : IsUnit (1 - Tℓ2).adjoint := by
    obtain ⟨u, hu⟩ := h1Tℓ2_unit
    exact ⟨⟨u.val.adjoint, u.inv.adjoint,
      by rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.mul_def, u.inv_val, ContinuousLinearMap.adjoint_one],
      by rw [ContinuousLinearMap.mul_def, ← ContinuousLinearMap.adjoint_comp,
        ← ContinuousLinearMap.mul_def, u.val_inv, ContinuousLinearMap.adjoint_one]⟩,
      congrArg ContinuousLinearMap.adjoint hu⟩
  have hprod_unit : IsUnit ((1 - Tℓ2).adjoint * (1 - Tℓ2)) := h1Tℓ2_adj_unit.mul h1Tℓ2_unit
  have hB_unit : IsUnit (rieszFrameInvOp hn t_k) := isUnit_ringInverse.mpr hprod_unit
  have hB_inv : Ring.inverse (rieszFrameInvOp hn t_k) = (1 - Tℓ2).adjoint * (1 - Tℓ2) :=
    Ring.inverse_inverse hprod_unit
  have hB_inv_expand : Ring.inverse (rieszFrameInvOp hn t_k) =
      1 + (Tℓ2.adjoint * Tℓ2 - Tℓ2 - Tℓ2.adjoint) := by
    rw [hB_inv, map_sub, ContinuousLinearMap.adjoint_one]
    noncomm_ring
  have hDelta_comp : IsCompactOperator (Ring.inverse (rieszFrameInvOp hn t_k) -
      (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
    rw [hB_inv_expand, add_sub_cancel_left]
    exact ((hTℓ2_comp.clm_comp Tℓ2.adjoint).sub hTℓ2_comp).sub hTℓ2_comp.adjoint
  have hgram_eq : ∀ n : ℕ,
      (Ring.inverse (rieszFrameInvOp hn t_k)).finiteSectionMatrix stdEll2Basis n =
        rieszGramMatrix t_k (n + 1) := by
    intro n
    rw [hB_inv]
    exact rieszGramMatrix_eq_finiteSectionMatrix hn hL₀ hL n
  have hlim_succ : Tendsto (fun n : ℕ ↦ truncRieszFrameInvOp t_k (n + 1)) atTop
      (𝓝 (rieszFrameInvOp hn t_k)) := by
    have hfs :=
      ContinuousLinearMap.tendsto_ringInverse_finiteSectionSupplement_inv_of_isCompactOperator
        hB_unit hDelta_comp stdEll2Basis
    refine hfs.2.1.congr fun n ↦ ?_
    dsimp only [truncRieszFrameInvOp]
    rw [← hgram_eq n, ContinuousLinearMap.toEuclideanCLM_inv_finiteSectionMatrix]
  refine ⟨h1T_unit, hB_unit, hB_inv_expand, hDelta_comp,
    rieszGramMatrix_posDef_and_isUnit hrb, hgram_eq,
    (tendsto_add_atTop_iff_nat 1).mp hlim_succ⟩

end FiniteSectionFrameOp

end Papers.arxiv_1009_2043
