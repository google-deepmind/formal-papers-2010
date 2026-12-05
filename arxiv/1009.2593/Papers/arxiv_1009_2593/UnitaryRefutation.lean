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
public import Papers.arxiv_1009_2593.Theorem1

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Unitary Conjugation and Unitary-Equivalence Refutations of Theorem 2

This module formalizes the unitary conjugation action `unitaryConjEffect` on quantum effects
`E(H)` and proves that `Theorem 2` of Liu Weihua, Wu Zhaoqi, and Wu Junde, *Remarks on the
Sequential Products* (`arXiv:1009.2593v1`), fails on `EuclideanSpace ℂ (Fin 2)` under both
unitary-conjugation and unitary-equivalence formulations:

- `unitaryConjEffect`: conjugation `A ↦ U A U^*` of an effect `A ∈ E(H)` by a unitary operator
  `U ∈ unitary (H →L[ℂ] H)`.
- `standardSeqProd_unitaryConjEffect`: invariance `(U A U^*) ∘ (U B U^*) = U (A ∘ B) U^*` of
  Gudder's standard sequential product under unitary conjugation.
- `refute_theorem2_unitary_conj`: no single unitary `U` satisfies
  `A ◇_1 B = U (A ∘ B) U^*` for all `A, B ∈ E(ℂ²)`.
- `refute_theorem2_unitary_equiv`: no unitary `U` induces a unitary equivalence
  `U (A ∘ B) U^* = (U A U^*) ◇_1 (U B U^*)` between `(E(ℂ²), ∘)` and `(E(ℂ²), ◇_1)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1009.2593v1`), lines 224–227.

## Formalization Notes

See `README.md#formalization-notes` and `README.md` (`## Refuted Key Results`) for full
documentation of the
refutation of `Theorem 2`.
-/

public section

namespace Papers.arxiv_1009_2593

open QuantumLogic
open scoped InnerProductSpace ComplexOrder HilbertEffect

noncomputable section

section FinTwoShared

private abbrev Fin2 : Type := EuclideanSpace ℂ (Fin 2)

private def finTwoE0 : Fin2 := EuclideanSpace.basisFun (Fin 2) ℂ 0
private def finTwoE1 : Fin2 := EuclideanSpace.basisFun (Fin 2) ℂ 1
private def finTwoPlus : Fin2 := ((Real.sqrt 2)⁻¹ : ℂ) • (finTwoE0 + finTwoE1)

private lemma finTwoE0_norm : ‖finTwoE0‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one 0

private lemma finTwoE1_norm : ‖finTwoE1‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one 1

private lemma finTwoE0_inner_E0 : ⟪finTwoE0, finTwoE0⟫_ℂ = 1 := by
  dsimp only [finTwoE0]; rw [EuclideanSpace.basisFun_inner]; simp

private lemma finTwoE0_inner_E1 : ⟪finTwoE0, finTwoE1⟫_ℂ = 0 := by
  dsimp only [finTwoE0, finTwoE1]; rw [EuclideanSpace.basisFun_inner]; simp

private lemma finTwoE1_inner_E0 : ⟪finTwoE1, finTwoE0⟫_ℂ = 0 := by
  dsimp only [finTwoE0, finTwoE1]; rw [EuclideanSpace.basisFun_inner]; simp

private lemma finTwoE1_inner_E1 : ⟪finTwoE1, finTwoE1⟫_ℂ = 1 := by
  dsimp only [finTwoE1]; rw [EuclideanSpace.basisFun_inner]; simp

private lemma finTwoPlus_norm : ‖finTwoPlus‖ = 1 := by
  have hsq : ‖finTwoE0 + finTwoE1‖ ^ 2 = 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ finTwoE0_inner_E1,
      finTwoE0_norm, finTwoE1_norm]
    norm_num
  have hnorm : ‖finTwoE0 + finTwoE1‖ = Real.sqrt 2 := by
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [finTwoPlus, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    hnorm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

private lemma finTwo_repr (x : Fin2) :
    x = ⟪finTwoE0, x⟫_ℂ • finTwoE0 + ⟪finTwoE1, x⟫_ℂ • finTwoE1 := by
  have hr := ((EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr' x).symm
  rwa [Fin.sum_univ_two] at hr

private lemma finTwoE0_inner_plus : ⟪finTwoE0, finTwoPlus⟫_ℂ = ((Real.sqrt 2)⁻¹ : ℂ) := by
  simp only [finTwoPlus, inner_smul_right, inner_add_right, finTwoE0_inner_E0, finTwoE0_inner_E1,
    add_zero, mul_one]

private lemma finTwoE1_inner_plus : ⟪finTwoE1, finTwoPlus⟫_ℂ = ((Real.sqrt 2)⁻¹ : ℂ) := by
  simp only [finTwoPlus, inner_smul_right, inner_add_right, finTwoE1_inner_E0, finTwoE1_inner_E1,
    zero_add, mul_one]

private lemma finTwoPlus_inner_E0 : ⟪finTwoPlus, finTwoE0⟫_ℂ = ((Real.sqrt 2)⁻¹ : ℂ) := by
  rw [← inner_conj_symm (𝕜 := ℂ) finTwoPlus finTwoE0, finTwoE0_inner_plus, map_inv₀,
    Complex.conj_ofReal]

private lemma finTwoPlus_inner_E1 : ⟪finTwoPlus, finTwoE1⟫_ℂ = ((Real.sqrt 2)⁻¹ : ℂ) := by
  rw [← inner_conj_symm (𝕜 := ℂ) finTwoPlus finTwoE1, finTwoE1_inner_plus, map_inv₀,
    Complex.conj_ofReal]

end FinTwoShared

section UnitaryRefutations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Conjugation `A ↦ U A U^*` of a quantum effect `A ∈ E(H)` by a unitary operator
`U ∈ unitary (H →L[ℂ] H)`. -/
@[expose] def unitaryConjEffect {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (A : HilbertEffect H) : HilbertEffect H :=
  ⟨U ∘L A.1 ∘L U.adjoint,
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (A.isPositive.conj_adjoint U),
    by
      have hUU : U ∘L U.adjoint = 1 := by
        rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def]
        exact (Unitary.mem_iff.mp hU).2
      have hdiff : 1 - U ∘L A.1 ∘L U.adjoint = U ∘L (1 - A.1) ∘L U.adjoint := by
        rw [ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.mul_def (1 : H →L[ℂ] H), one_mul,
          ContinuousLinearMap.comp_sub, hUU]
      have hpos : (U ∘L (1 - A.1) ∘L U.adjoint).IsPositive :=
        (HilbertEffect.compl A).isPositive.conj_adjoint U
      exact sub_nonneg.mp (hdiff ▸ ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)⟩

/-- Definitional unfolding of `unitaryConjEffect`. -/
theorem unitaryConjEffect_def {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (A : HilbertEffect H) : (unitaryConjEffect hU A).1 = U ∘L A.1 ∘L U.adjoint := rfl

/-- Coercion of `unitaryConjEffect hU A` to `H →L[ℂ] H`. -/
@[simp]
theorem coe_unitaryConjEffect {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (A : HilbertEffect H) : (unitaryConjEffect hU A : H →L[ℂ] H) = U ∘L A.1 ∘L U.adjoint := rfl

/-- Unitary conjugation by `U` cancels unitary conjugation by `U^*`. -/
theorem unitaryConjEffect_adjoint_cancel {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (A : HilbertEffect H) :
    unitaryConjEffect hU (unitaryConjEffect (Unitary.star_mem hU) A) = A := by
  apply HilbertEffect.ext
  have hUU : U ∘L U.adjoint = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def]
    exact (Unitary.mem_iff.mp hU).2
  change U ∘L (U.adjoint ∘L A.1 ∘L U.adjoint.adjoint) ∘L U.adjoint = A.1
  rw [ContinuousLinearMap.adjoint_adjoint]
  simp only [← ContinuousLinearMap.mul_def] at hUU ⊢
  rw [← mul_assoc, ← mul_assoc, hUU, one_mul, mul_assoc, hUU, mul_one]

/-- Unitary conjugation preserves Gudder's standard sequential product `standardSeqProd`. -/
theorem standardSeqProd_unitaryConjEffect {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H))
    (A B : HilbertEffect H) :
    (standardSeqProd (unitaryConjEffect hU A) (unitaryConjEffect hU B)).1 =
      U ∘L (standardSeqProd A B).1 ∘L U.adjoint := by
  have hUadjU : U.adjoint * U = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (Unitary.mem_iff.mp hU).1
  let R : H →L[ℂ] H := U ∘L CFC.sqrt A.1 ∘L U.adjoint
  have hR_nonneg : 0 ≤ R := ContinuousLinearMap.nonneg_iff_isPositive.mpr
    ((ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A.1)).conj_adjoint U)
  have hsqA : CFC.sqrt A.1 * CFC.sqrt A.1 = A.1 := by
    rw [ContinuousLinearMap.mul_def]; exact ContinuousLinearMap.cfcSqrt_comp_cfcSqrt A.nonneg
  have hR_sq : R ∘L R = (unitaryConjEffect hU A).1 := by
    simp only [R, coe_unitaryConjEffect, ← ContinuousLinearMap.mul_def]
    calc (U * (CFC.sqrt A.1 * U.adjoint)) * (U * (CFC.sqrt A.1 * U.adjoint))
        = U * CFC.sqrt A.1 * (U.adjoint * U) * CFC.sqrt A.1 * U.adjoint := by
            simp only [mul_assoc]
      _ = U * (CFC.sqrt A.1 * CFC.sqrt A.1) * U.adjoint := by
            rw [hUadjU, mul_one]; simp only [mul_assoc]
      _ = U * (A.1 * U.adjoint) := by rw [hsqA, mul_assoc]
  have hsqrt : CFC.sqrt (unitaryConjEffect hU A).1 = R :=
    ((ContinuousLinearMap.eq_cfcSqrt_iff (unitaryConjEffect hU A).nonneg).mpr
      ⟨hR_nonneg, hR_sq⟩).symm
  rw [coe_standardSeqProd, hsqrt]
  simp only [R, coe_unitaryConjEffect, coe_standardSeqProd, ← ContinuousLinearMap.mul_def]
  calc (U * (CFC.sqrt A.1 * U.adjoint)) *
        ((U * (B.1 * U.adjoint)) * (U * (CFC.sqrt A.1 * U.adjoint)))
      = U * (CFC.sqrt A.1 * ((U.adjoint * U) * (B.1 * ((U.adjoint * U) *
          (CFC.sqrt A.1 * U.adjoint))))) := by simp only [mul_assoc]
    _ = U * (CFC.sqrt A.1 * (B.1 * CFC.sqrt A.1) * U.adjoint) := by
          rw [hUadjU, one_mul, one_mul]; simp only [mul_assoc]

private lemma scalar_of_commute_finTwo {U : Fin2 →L[ℂ] Fin2}
    (hcomm : ∀ A : HilbertEffect Fin2, A.1 ∘L U = U ∘L A.1) :
    ∃ c : ℂ, U = c • (1 : Fin2 →L[ℂ] Fin2) := by
  let P0 : HilbertEffect Fin2 :=
    ⟨InnerProductSpace.rankOne ℂ finTwoE0 finTwoE0,
      (InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) finTwoE0_norm).mem_Icc⟩
  have hP0_comm := hcomm P0
  have hUe0_1 : ⟪finTwoE1, U finTwoE0⟫_ℂ = 0 := by
    have happ := DFunLike.congr_fun hP0_comm finTwoE0
    have hP0e0 : P0.1 finTwoE0 = finTwoE0 := by
      change InnerProductSpace.rankOne ℂ finTwoE0 finTwoE0 finTwoE0 = finTwoE0
      rw [InnerProductSpace.rankOne_apply, finTwoE0_inner_E0, one_smul]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hP0e0] at happ
    have hP0Ue0 : P0.1 (U finTwoE0) = ⟪finTwoE0, U finTwoE0⟫_ℂ • finTwoE0 := rfl
    rw [← happ, hP0Ue0, inner_smul_right, finTwoE1_inner_E0, mul_zero]
  have hUe1_0 : ⟪finTwoE0, U finTwoE1⟫_ℂ = 0 := by
    have happ := DFunLike.congr_fun hP0_comm finTwoE1
    have hP0e1 : P0.1 finTwoE1 = 0 := by
      change InnerProductSpace.rankOne ℂ finTwoE0 finTwoE0 finTwoE1 = 0
      rw [InnerProductSpace.rankOne_apply, finTwoE0_inner_E1, zero_smul]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hP0e1, map_zero] at happ
    have hP0Ue1 : P0.1 (U finTwoE1) = ⟪finTwoE0, U finTwoE1⟫_ℂ • finTwoE0 := rfl
    rw [hP0Ue1] at happ
    have h0 := congrArg (fun v ↦ ⟪finTwoE0, v⟫_ℂ) happ
    rwa [inner_smul_right, finTwoE0_inner_E0, mul_one, inner_zero_right] at h0
  let c : ℂ := ⟪finTwoE0, U finTwoE0⟫_ℂ
  let d : ℂ := ⟪finTwoE1, U finTwoE1⟫_ℂ
  have hUe0 : U finTwoE0 = c • finTwoE0 := by
    have hr := finTwo_repr (U finTwoE0)
    simpa only [c, hUe0_1, zero_smul, add_zero] using hr
  have hUe1 : U finTwoE1 = d • finTwoE1 := by
    have hr := finTwo_repr (U finTwoE1)
    simpa only [d, hUe1_0, zero_smul, zero_add] using hr
  have hu_sum : finTwoE0 + finTwoE1 = (Real.sqrt 2 : ℂ) • finTwoPlus := by
    rw [finTwoPlus, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), Complex.ofReal_one, one_smul]
  have hQe01 : finTwoProjB0.1 (finTwoE0 + finTwoE1) = finTwoE0 + finTwoE1 := by
    have huu : ⟪finTwoPlus, finTwoPlus⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, finTwoPlus_norm]; simp
    have hu_proj : finTwoProjB0.1 finTwoPlus = finTwoPlus := by
      change InnerProductSpace.rankOne ℂ finTwoPlus finTwoPlus finTwoPlus = finTwoPlus
      rw [InnerProductSpace.rankOne_apply, huu, one_smul]
    rw [hu_sum, map_smul, hu_proj]
  have happQ := DFunLike.congr_fun (hcomm finTwoProjB0) (finTwoE0 + finTwoE1)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hQe01, map_add, hUe0, hUe1,
    coe_finTwoProjB0] at happQ
  change InnerProductSpace.rankOne ℂ finTwoPlus finTwoPlus (c • finTwoE0 + d • finTwoE1) =
    c • finTwoE0 + d • finTwoE1 at happQ
  rw [InnerProductSpace.rankOne_apply] at happQ
  set α : ℂ := ⟪finTwoPlus, c • finTwoE0 + d • finTwoE1⟫_ℂ
  have he0_eq := congrArg (fun v ↦ ⟪finTwoE0, v⟫_ℂ) happQ
  have he1_eq := congrArg (fun v ↦ ⟪finTwoE1, v⟫_ℂ) happQ
  have hcd : c = d := by
    have hc' : c = α * ⟪finTwoE0, finTwoPlus⟫_ℂ := by
      simpa only [inner_smul_right, inner_add_right, finTwoE0_inner_E0, finTwoE0_inner_E1,
        mul_one, mul_zero, add_zero] using he0_eq.symm
    have hd' : d = α * ⟪finTwoE1, finTwoPlus⟫_ℂ := by
      simpa only [inner_smul_right, inner_add_right, finTwoE1_inner_E0, finTwoE1_inner_E1,
        mul_zero, mul_one, zero_add] using he1_eq.symm
    rw [hc', hd', finTwoE0_inner_plus, finTwoE1_inner_plus]
  refine ⟨c, ContinuousLinearMap.ext fun x ↦ ?_⟩
  have hx := finTwo_repr x
  conv_lhs => rw [hx, map_add, map_smul, map_smul, hUe0, hUe1, ← hcd,
    smul_comm ⟪finTwoE0, x⟫_ℂ c, smul_comm ⟪finTwoE1, x⟫_ℂ c, ← smul_add, ← hx]
  rw [smul_apply, one_apply_eq_self]

/-- **Refutation of `Theorem 2` (strong unitary conjugation form, `main.tex:224-227`)**:
no single unitary operator `U` satisfies `A ◇_1 B = U (A ∘ B) U^*` for all
`A, B ∈ E(ℂ²)`. -/
theorem refute_theorem2_unitary_conj :
    ¬ ∃ U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      U ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      ∀ A B : HilbertEffect (EuclideanSpace ℂ (Fin 2)),
        (liuWuSeqProd A B).1 = U ∘L (standardSeqProd A B).1 ∘L U.adjoint := by
  rintro ⟨U, hU, heq⟩
  have hUadj : U.adjoint ∘L U = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def]
    exact (Unitary.mem_iff.mp hU).1
  have hUUadj : U ∘L U.adjoint = 1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def]
    exact (Unitary.mem_iff.mp hU).2
  have hcomm : ∀ A : HilbertEffect Fin2, A.1 ∘L U = U ∘L A.1 := by
    intro A
    have h1 := heq A 1
    have hlw1 : (liuWuSeqProd A 1).1 = A.1 := by
      have hp := lemma1_1_part1 seqCondI_liuWuSeqFun A
      rw [coe_liuWuSeqProd, generalSeqProd_def, HilbertEffect.coe_one,
        ← ContinuousLinearMap.mul_def (1 : _ →L[ℂ] _), one_mul, hp.2.2]
      exact hp.1
    rw [hlw1, standardSeqProd_one] at h1
    simp only [← ContinuousLinearMap.mul_def] at hUadj h1 ⊢
    calc A.1 * U = (U * (A.1 * U.adjoint)) * U := by rw [← h1]
      _ = U * A.1 * (U.adjoint * U) := by simp only [mul_assoc]
      _ = U * A.1 := by rw [hUadj, mul_one]
  obtain ⟨c, rfl⟩ := scalar_of_commute_finTwo hcomm
  have hc_mul : c * star c = 1 := by
    have h1 : (c • (1 : Fin2 →L[ℂ] Fin2)) * (c • (1 : Fin2 →L[ℂ] Fin2)).adjoint = 1 := hUUadj
    rw [← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_one, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul] at h1
    have happ := DFunLike.congr_fun h1 finTwoE0
    simp only [smul_apply, one_apply_eq_self] at happ
    have hne : finTwoE0 ≠ 0 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.ne_zero 0
    exact smul_left_injective ℂ hne (by simpa using happ)
  have heq' : liuWuSeqProd finTwoDiagA0 finTwoProjB0 =
      standardSeqProd finTwoDiagA0 finTwoProjB0 := by
    apply HilbertEffect.ext
    rw [heq finTwoDiagA0 finTwoProjB0, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_one,
      ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, smul_smul, hc_mul, one_smul]
  exact liuWuSeqProd_ne_standardSeqProd_finTwo heq'

/-- **Refutation of `Theorem 2` (unitary equivalence form, `main.tex:224-227`)**:
no unitary operator `U` on `ℂ²` intertwines `standardSeqProd` and `liuWuSeqProd` via
`U (A ∘ B) U^* = (U A U^*) ◇_1 (U B U^*)`. -/
theorem refute_theorem2_unitary_equiv :
    ¬ ∃ U : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      ∃ hU : U ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        ∀ A B : HilbertEffect (EuclideanSpace ℂ (Fin 2)),
          U ∘L (standardSeqProd A B).1 ∘L U.adjoint =
            (liuWuSeqProd (unitaryConjEffect hU A) (unitaryConjEffect hU B)).1 := by
  rintro ⟨U, hU, heq⟩
  apply liuWuSeqProd_ne_standardSeqProd_finTwo
  apply HilbertEffect.ext
  let A := unitaryConjEffect (Unitary.star_mem hU) finTwoDiagA0
  let B := unitaryConjEffect (Unitary.star_mem hU) finTwoProjB0
  have hA := unitaryConjEffect_adjoint_cancel hU finTwoDiagA0
  have hB := unitaryConjEffect_adjoint_cancel hU finTwoProjB0
  have h1 := heq A B
  rw [hA, hB, ← standardSeqProd_unitaryConjEffect hU A B, hA, hB] at h1
  exact h1.symm

end UnitaryRefutations

end

end Papers.arxiv_1009_2593
