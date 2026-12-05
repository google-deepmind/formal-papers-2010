module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Weihua, Wu Zhaoqi, Wu Junde, "Remarks
   on the Sequential Products", arXiv:1009.2593 (v1), https://arxiv.org/abs/1009.2593. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2593.Defs
public import Papers.arxiv_1009_2593.EffectStructure
public import Papers.arxiv_1009_2593.Lemma1

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Pointwise Unitary Conjugation for Generalized Sequential Products

This module formalizes the valid pointwise unitary conjugation construction from the proof of
`Theorem 2` in Liu Weihua, Wu Zhaoqi, and Wu Junde, *Remarks on the Sequential Products*
(`arXiv:1009.2593v1`):

- `pointwisePhaseUnitary`: for a fixed effect `A ∈ E(H)` with spectral decomposition
  `A = ∑ k, λ_k E_k` (`λ_k > 0`) and `f` satisfying `SeqCondI`, the operator
  `U_A = ∑ k, (f_A(λ_k) / √λ_k) E_k + (I - ∑ k, E_k)`.
- `commute_pointwisePhaseUnitary` and `pointwisePhaseUnitary_mem_unitary`: `U_A` is unitary and
  commutes with `A`.
- `opFun_eq_cfcSqrt_comp_pointwisePhaseUnitary`: `f_A(A) = A^{1/2} U_A`.
- `generalSeqProd_eq_pointwise_unitary_conj` and `exists_pointwise_unitary_conj`: for each fixed
  effect `A ∈ E(H)` on a finite-dimensional complex Hilbert space `H`, there exists a unitary
  `U` commuting with `A` such that `generalSeqProd f A B = U ∘L (standardSeqProd A B).1 ∘L U^*`
  for every `B ∈ E(H)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1009.2593v1`), lines 232–243.
-/

public section

namespace Papers.arxiv_1009_2593

open QuantumLogic
open scoped InnerProductSpace ComplexOrder HilbertEffect

noncomputable section

section SharedHelpers

private lemma real_smul_clm_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {c : ℝ} (hc : 0 ≤ c)
    {T : H →L[ℂ] H} (hT : 0 ≤ T) : 0 ≤ (c : ℂ) • T := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
      hpos.isSelfAdjoint.adjoint_eq, Complex.star_def, Complex.conj_ofReal]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, inner_smul_left,
      Complex.conj_ofReal, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg hc (hpos.re_inner_nonneg_left x)

end SharedHelpers

section PointwiseUnitaryConjugation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The effect-dependent unitary operator `U_A = ∑ k, (f_A(λ_k) / √λ_k) E_k + (I - ∑ k, E_k)`
constructed in the proof of `Theorem 2` (`main.tex:238-240`). -/
@[expose] def pointwisePhaseUnitary {n : ℕ} (f : HilbertEffect H → ℝ → ℂ)
    (A : HilbertEffect H) (E : Fin n → (H →L[ℂ] H)) (lam : Fin n → ℝ) : H →L[ℂ] H :=
  ∑ k, (f A (lam k) / (Real.sqrt (lam k) : ℂ)) • E k + (1 - ∑ k, E k)

/-- Definitional unfolding of `pointwisePhaseUnitary`. -/
theorem pointwisePhaseUnitary_def {n : ℕ} (f : HilbertEffect H → ℝ → ℂ)
    (A : HilbertEffect H) (E : Fin n → (H →L[ℂ] H)) (lam : Fin n → ℝ) :
    pointwisePhaseUnitary f A E lam =
      ∑ k, (f A (lam k) / (Real.sqrt (lam k) : ℂ)) • E k + (1 - ∑ k, E k) := rfl

section Complete

variable [CompleteSpace H]

private lemma comp_sum_proj_eq {n : ℕ} {E : Fin n → (H →L[ℂ] H)}
    (hE : ∀ k, IsStarProjection (E k)) (hE_orth : ∀ j k, j ≠ k → E j ∘L E k = 0)
    (a b : Fin n → ℂ) :
    (∑ j, a j • E j) ∘L (∑ k, b k • E k) = ∑ k, (a k * b k) • E k := by
  rw [← ContinuousLinearMap.mul_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  have hterm : ∀ k : Fin n, (a j • E j) * (b k • E k) =
      if k = j then (a j * b j) • E j else 0 := by
    intro k
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, (hE k).isIdempotentElem]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkj, ContinuousLinearMap.mul_def,
        hE_orth j k (Ne.symm hkj), smul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma sum_proj_comp_complement {n : ℕ} {E : Fin n → (H →L[ℂ] H)}
    (hE : ∀ k, IsStarProjection (E k)) (hE_orth : ∀ j k, j ≠ k → E j ∘L E k = 0)
    (a : Fin n → ℂ) :
    (∑ j, a j • E j) ∘L (1 - ∑ k, E k) = 0 := by
  rw [ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.mul_def _ (1 : H →L[ℂ] H), mul_one]
  have hprod := comp_sum_proj_eq hE hE_orth a (fun _ ↦ 1)
  simp only [one_smul, mul_one] at hprod
  rw [hprod, sub_self]

private lemma complement_comp_sum_proj {n : ℕ} {E : Fin n → (H →L[ℂ] H)}
    (hE : ∀ k, IsStarProjection (E k)) (hE_orth : ∀ j k, j ≠ k → E j ∘L E k = 0)
    (a : Fin n → ℂ) :
    (1 - ∑ k, E k) ∘L (∑ j, a j • E j) = 0 := by
  rw [ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.mul_def (1 : H →L[ℂ] H), one_mul]
  have hprod := comp_sum_proj_eq hE hE_orth (fun _ ↦ 1) a
  simp only [one_smul, one_mul] at hprod
  rw [hprod, sub_self]

private lemma complement_idemp {n : ℕ} {E : Fin n → (H →L[ℂ] H)}
    (hE : ∀ k, IsStarProjection (E k)) (hE_orth : ∀ j k, j ≠ k → E j ∘L E k = 0) :
    (1 - ∑ k, E k) ∘L (1 - ∑ k, E k) = 1 - ∑ k, E k := by
  have hsum := comp_sum_proj_eq hE hE_orth (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [one_smul, mul_one] at hsum
  rw [ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.mul_def (1 : H →L[ℂ] H), one_mul,
    ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.mul_def _ (1 : H →L[ℂ] H), mul_one,
    hsum, sub_self, sub_zero]

private lemma diag_proj_unitary_prod {n : ℕ} {E : Fin n → (H →L[ℂ] H)}
    (hE : ∀ k, IsStarProjection (E k)) (hE_orth : ∀ j k, j ≠ k → E j ∘L E k = 0)
    {a b : Fin n → ℂ} (hab : ∀ k, (a k * b k) • E k = E k) :
    (∑ k, a k • E k + (1 - ∑ k, E k)) * (∑ k, b k • E k + (1 - ∑ k, E k)) = 1 := by
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_add, sum_proj_comp_complement hE hE_orth,
    complement_comp_sum_proj hE hE_orth, complement_idemp hE hE_orth,
    comp_sum_proj_eq hE hE_orth]
  simp only [add_zero, zero_add]
  rw [Finset.sum_congr rfl fun k _ ↦ hab k, add_sub_cancel]

/-- Commutativity of `A` and `pointwisePhaseUnitary` (`main.tex:240`). -/
theorem commute_pointwisePhaseUnitary {n : ℕ} (f : HilbertEffect H → ℝ → ℂ)
    (A : HilbertEffect H) (E : Fin n → (H →L[ℂ] H)) (lam : Fin n → ℝ)
    (hE : ∀ k, IsStarProjection (E k))
    (hE_orth : ∀ j k, j ≠ k → E j ∘L E k = 0)
    (hA : A.1 = ∑ k, (lam k : ℂ) • E k) :
    Commute A.1 (pointwisePhaseUnitary f A E lam) := by
  rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    pointwisePhaseUnitary_def, hA, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    sum_proj_comp_complement hE hE_orth, complement_comp_sum_proj hE hE_orth, add_zero, add_zero,
    comp_sum_proj_eq hE hE_orth, comp_sum_proj_eq hE hE_orth]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]

private lemma spectrum_mem_of_proj_ne_zero {n : ℕ} {A : HilbertEffect H}
    {E : Fin n → (H →L[ℂ] H)} {lam : Fin n → ℝ}
    (hE : ∀ k, IsStarProjection (E k))
    (hE_orth : ∀ j k, j ≠ k → E j ∘L E k = 0)
    (hA : A.1 = ∑ k, (lam k : ℂ) • E k) {k : Fin n} (hEk : E k ≠ 0) :
    lam k ∈ spectrum ℝ A.1 := by
  have hex : ∃ x : H, E k x ≠ 0 := by
    by_contra! hall
    exact hEk (ContinuousLinearMap.ext hall)
  obtain ⟨x, hx⟩ := hex
  let v : H := E k x
  have hEv : E k v = v := by
    change (E k ∘L E k) x = E k x
    rw [← ContinuousLinearMap.mul_def, (hE k).isIdempotentElem]
  have hEjv : ∀ j, j ≠ k → E j v = 0 := fun j hjk ↦ by
    change (E j ∘L E k) x = 0
    rw [hE_orth j k hjk, zero_apply]
  have hAv : A.1 v = (lam k : ℂ) • v := by
    rw [hA, sum_apply]
    have hterm : ∀ j : Fin n, ((lam j : ℂ) • E j) v =
        if j = k then (lam k : ℂ) • v else 0 := by
      intro j
      rw [smul_apply]
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hEv]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, hEjv j hjk, smul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← spectrum.preimage_algebraMap (A := H →L[ℂ] H) (R := ℝ) ℂ, Set.mem_preimage,
    spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  rintro ⟨u, hu_eq⟩
  have hsub : (algebraMap ℝ ℂ (lam k) • (1 : H →L[ℂ] H) - A.1) v = 0 := by
    rw [sub_apply, smul_apply, one_apply_eq_self]
    change (lam k : ℂ) • v - A.1 v = 0
    rw [hAv, sub_self]
  have hv_eq : v = u.inv ((algebraMap ℝ ℂ (lam k) • (1 : H →L[ℂ] H) - A.1) v) := by
    have hu_val : u.val = algebraMap ℝ ℂ (lam k) • (1 : H →L[ℂ] H) - A.1 := hu_eq
    have hinv : u.inv * u.val = 1 := u.inv_mul
    calc v = (u.inv * u.val) v := by rw [hinv, one_apply_eq_self]
      _ = u.inv ((algebraMap ℝ ℂ (lam k) • (1 : H →L[ℂ] H) - A.1) v) := by rw [← hu_val]; rfl
  rw [hsub, map_zero] at hv_eq
  exact hx hv_eq

/-- The operator `pointwisePhaseUnitary f A E lam` is unitary (`main.tex:239-240`). -/
theorem pointwisePhaseUnitary_mem_unitary {n : ℕ} {f : HilbertEffect H → ℝ → ℂ}
    (hf : SeqCondI f) (A : HilbertEffect H) (E : Fin n → (H →L[ℂ] H)) (lam : Fin n → ℝ)
    (hE : ∀ k, IsStarProjection (E k))
    (hE_orth : ∀ j k, j ≠ k → E j ∘L E k = 0)
    (hlam : ∀ k, 0 < lam k)
    (hA : A.1 = ∑ k, (lam k : ℂ) • E k) :
    pointwisePhaseUnitary f A E lam ∈ unitary (H →L[ℂ] H) := by
  let c : Fin n → ℂ := fun k ↦ f A (lam k) / (Real.sqrt (lam k) : ℂ)
  let U := pointwisePhaseUnitary f A E lam
  have hE_star : ∀ k, star (E k) = E k := fun k ↦ (hE k).isSelfAdjoint.star_eq
  have hU_star : star U = ∑ k, star (c k) • E k + (1 - ∑ k, E k) := by
    simp only [U, pointwisePhaseUnitary_def, c, star_add, star_sub, star_one, star_sum,
      star_smul, hE_star]
  have hc_term : ∀ k : Fin n, (star (c k) * c k) • E k = E k := by
    intro k
    by_cases hEk : E k = 0
    · simp [hEk]
    · have hnorm := hf A (lam k) (spectrum_mem_of_proj_ne_zero hE hE_orth hA hEk)
      have hsqrt_pos : 0 < Real.sqrt (lam k) := Real.sqrt_pos.mpr (hlam k)
      have hnorm_c : ‖c k‖ = 1 := by
        simp only [c, norm_div, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, hnorm,
          div_self hsqrt_pos.ne']
      have hmul : star (c k) * c k = 1 := by
        rw [← starRingEnd_apply, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_c,
          one_pow, Complex.ofReal_one]
      rw [hmul, one_smul]
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · rw [hU_star]
    exact diag_proj_unitary_prod hE hE_orth hc_term
  · rw [hU_star]
    exact diag_proj_unitary_prod hE hE_orth fun k ↦ by rw [mul_comm]; exact hc_term k

end Complete

section FiniteDimensional

variable [FiniteDimensional ℂ H]

/-- Factorization `f_A(A) = A^{1/2} U_A` (`main.tex:240-241`). -/
theorem opFun_eq_cfcSqrt_comp_pointwisePhaseUnitary {n : ℕ} {f : HilbertEffect H → ℝ → ℂ}
    (hf : SeqCondI f) (A : HilbertEffect H) (E : Fin n → (H →L[ℂ] H)) (lam : Fin n → ℝ)
    (hE : ∀ k, IsStarProjection (E k))
    (hE_orth : ∀ j k, j ≠ k → E j ∘L E k = 0)
    (hlam : ∀ k, 0 < lam k)
    (hA : A.1 = ∑ k, (lam k : ℂ) • E k) :
    opFun (f A) A = CFC.sqrt A.1 ∘L pointwisePhaseUnitary f A E lam := by
  let S : H →L[ℂ] H := ∑ k, (Real.sqrt (lam k) : ℂ) • E k
  have hS_nonneg : 0 ≤ S := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_sum Finset.univ fun k _ ↦
      ContinuousLinearMap.nonneg_iff_isPositive.mp
        (real_smul_clm_nonneg (Real.sqrt_nonneg _) (hE k).nonneg))
  have hS_sq : S ∘L S = A.1 := by
    rw [comp_sum_proj_eq hE hE_orth, hA]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam k).le]
  have hsqrt : CFC.sqrt A.1 = S :=
    ((ContinuousLinearMap.eq_cfcSqrt_iff A.nonneg).mpr ⟨hS_nonneg, hS_sq⟩).symm
  rw [lemma1_1_part3 hf A E lam hE hE_orth hA, hsqrt,
    pointwisePhaseUnitary_def, ContinuousLinearMap.comp_add,
    sum_proj_comp_complement hE hE_orth, add_zero, comp_sum_proj_eq hE hE_orth]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : (Real.sqrt (lam k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hlam k))
  rw [mul_div_cancel₀ _ hne]

/-- Pointwise unitary conjugation identity (`main.tex:241-243`): for a fixed effect `A` with
spectral decomposition `A = ∑ k, λ_k E_k` (`λ_k > 0`), `generalSeqProd f A B =
U_A (A ∘ B) U_A^*` for all `B ∈ E(H)`, where `U_A = pointwisePhaseUnitary f A E lam`. -/
theorem generalSeqProd_eq_pointwise_unitary_conj {n : ℕ} {f : HilbertEffect H → ℝ → ℂ}
    (hf : SeqCondI f) (A : HilbertEffect H) (E : Fin n → (H →L[ℂ] H)) (lam : Fin n → ℝ)
    (hE : ∀ k, IsStarProjection (E k))
    (hE_orth : ∀ j k, j ≠ k → E j ∘L E k = 0)
    (hlam : ∀ k, 0 < lam k)
    (hA : A.1 = ∑ k, (lam k : ℂ) • E k) (B : HilbertEffect H) :
    generalSeqProd f A B =
      pointwisePhaseUnitary f A E lam ∘L (standardSeqProd A B).1 ∘L
        (pointwisePhaseUnitary f A E lam).adjoint := by
  let U := pointwisePhaseUnitary f A E lam
  have hcomm_AU : Commute A.1 U := commute_pointwisePhaseUnitary f A E lam hE hE_orth hA
  have hcomm_sqrtU : Commute (CFC.sqrt A.1) U := by
    rw [CFC.sqrt_eq_real_sqrt A.1 A.nonneg, cfcₙ_eq_cfc]
    exact hcomm_AU.cfc_real Real.sqrt
  have hfA := opFun_eq_cfcSqrt_comp_pointwisePhaseUnitary hf A E lam hE hE_orth hlam hA
  rw [generalSeqProd_def, hfA, ← ContinuousLinearMap.mul_def (CFC.sqrt A.1) U, hcomm_sqrtU.eq,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_cfcSqrt, coe_standardSeqProd]
  simp only [U, ContinuousLinearMap.comp_assoc]

/-- Existence of a pointwise unitary conjugation operator `U_A` for every effect `A ∈ E(H)`
(`main.tex:232-243`): on a finite-dimensional complex Hilbert space `H`, for each fixed `A ∈ E(H)`
there exists a unitary operator `U` commuting with `A` such that
`generalSeqProd f A B = U ∘L (standardSeqProd A B).1 ∘L U^*` for every `B ∈ E(H)`. -/
theorem exists_pointwise_unitary_conj {f : HilbertEffect H → ℝ → ℂ} (hf : SeqCondI f)
    (A : HilbertEffect H) :
    ∃ U : H →L[ℂ] H, U ∈ unitary (H →L[ℂ] H) ∧ Commute A.1 U ∧
      ∀ B : HilbertEffect H,
        generalSeqProd f A B = U ∘L (standardSeqProd A B).1 ∘L U.adjoint := by
  let hsym := A.isSelfAdjoint.isSymmetric
  let b := hsym.eigenvectorBasis rfl
  let μ := hsym.eigenvalues rfl
  have hAbi : ∀ i, A.1 (b i) = (μ i : ℂ) • b i := fun i ↦ hsym.apply_eigenvectorBasis rfl i
  have hμ_nonneg : ∀ i : Fin (Module.finrank ℂ H), 0 ≤ μ i := by
    intro i
    have hpos := A.isPositive.re_inner_nonneg_left (b i)
    simp only [hAbi i, inner_smul_left, inner_self_eq_norm_sq_to_K,
      b.orthonormal.norm_eq_one i, map_one, one_pow, mul_one,
      Complex.conj_ofReal, RCLike.re_to_complex, Complex.ofReal_re] at hpos
    exact hpos
  let S : Finset (Fin (Module.finrank ℂ H)) := Finset.univ.filter (fun i ↦ 0 < μ i)
  let n : ℕ := Fintype.card S
  let e : Fin n ≃ S := (Fintype.equivFin S).symm
  let E : Fin n → (H →L[ℂ] H) := fun k ↦ InnerProductSpace.rankOne ℂ (b (e k).1) (b (e k).1)
  let lam : Fin n → ℝ := fun k ↦ μ (e k).1
  have hE : ∀ k, IsStarProjection (E k) := fun k ↦
    InnerProductSpace.isStarProjection_rankOne_self (b.orthonormal.norm_eq_one (e k).1)
  have hE_orth : ∀ j k, j ≠ k → E j ∘L E k = 0 := by
    intro j k hjk
    have hij : (e j).1 ≠ (e k).1 := fun h ↦ hjk (e.injective (Subtype.ext h))
    ext x
    simp [E, InnerProductSpace.rankOne_apply, b.orthonormal.inner_eq_zero hij]
  have hlam : ∀ k, 0 < lam k := fun k ↦ (Finset.mem_filter.mp (e k).2).2
  have hA : A.1 = ∑ k, (lam k : ℂ) • E k := by
    ext x
    calc A.1 x
        = A.1 (∑ i, ⟪b i, x⟫_ℂ • b i) := by conv_lhs => rw [← b.sum_repr' x]
      _ = ∑ i, ⟪b i, x⟫_ℂ • A.1 (b i) := by simp only [map_sum, map_smul]
      _ = ∑ i, ((μ i : ℂ) * ⟪b i, x⟫_ℂ) • b i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hAbi i, smul_smul, mul_comm]
      _ = ∑ i ∈ S, ((μ i : ℂ) * ⟪b i, x⟫_ℂ) • b i := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ ?_
            have hle : μ i ≤ 0 :=
              not_lt.mp fun hlt ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
            have h0 : μ i = 0 := le_antisymm hle (hμ_nonneg i)
            simp [h0]
      _ = ∑ k : Fin n, ((lam k : ℂ) * ⟪b (e k).1, x⟫_ℂ) • b (e k).1 := by
            rw [← Finset.sum_coe_sort S]
            exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
      _ = (∑ k, (lam k : ℂ) • E k) x := by
            simp only [sum_apply, smul_apply, E, InnerProductSpace.rankOne_apply, smul_smul]
  exact ⟨pointwisePhaseUnitary f A E lam,
    pointwisePhaseUnitary_mem_unitary hf A E lam hE hE_orth hlam hA,
    commute_pointwisePhaseUnitary f A E lam hE hE_orth hA,
    generalSeqProd_eq_pointwise_unitary_conj hf A E lam hE hE_orth hlam hA⟩

end FiniteDimensional

end PointwiseUnitaryConjugation

end

end Papers.arxiv_1009_2593
