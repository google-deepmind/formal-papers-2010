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

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Effect Algebra Structure, Gudder–Nagy Theorem, and Functional Calculus API

This module establishes the canonical `QuantumLogic.EffectAlgebra` and
`QuantumLogic.SequentialEffectAlgebra` instances on `HilbertEffect H`, the Gudder–Nagy
commutativity characterization (`standardSeqProd A B = standardSeqProd B A ↔ Commute A.1 B.1`),
the characterization of sharp effects as orthogonal projections (`isSharp_hilbertEffect_iff`),
the equivalence between `SatisfiesSeqAxioms` and `QuantumLogic.SequentialEffectAlgebra`, and the
basic functional calculus properties of `opFun`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1009.2593v1`), lines 68–124 and
163–167.
-/

public section

namespace Papers.arxiv_1009_2593

open QuantumLogic
open scoped InnerProductSpace ComplexOrder

noncomputable section

section EffectAlgebraStructure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace HilbertEffect

private lemma oadd_dite_pos {A B : HilbertEffect H} {hdec : Decidable (A.1 + B.1 ≤ 1)}
    (h : A.1 + B.1 ≤ 1) :
    @dite (Option (HilbertEffect H)) (A.1 + B.1 ≤ 1) hdec
      (fun hp ↦ some ⟨A.1 + B.1, ⟨add_nonneg A.nonneg B.nonneg, hp⟩⟩) (fun _ ↦ none) =
      some ⟨A.1 + B.1, ⟨add_nonneg A.nonneg B.nonneg, h⟩⟩ := by
  cases hdec with
  | isFalse hn => exact absurd h hn
  | isTrue _ => rfl

private lemma oadd_dite_neg {A B : HilbertEffect H} {hdec : Decidable (A.1 + B.1 ≤ 1)}
    (h : ¬ (A.1 + B.1 ≤ 1)) :
    @dite (Option (HilbertEffect H)) (A.1 + B.1 ≤ 1) hdec
      (fun hp ↦ some ⟨A.1 + B.1, ⟨add_nonneg A.nonneg B.nonneg, hp⟩⟩) (fun _ ↦ none) =
      none := by
  cases hdec with
  | isFalse _ => rfl
  | isTrue hp => exact absurd hp h

private lemma effectOadd_eq_some {A B : HilbertEffect H} (h : A.1 + B.1 ≤ 1) :
    effectOadd A B = some ⟨A.1 + B.1, ⟨add_nonneg A.nonneg B.nonneg, h⟩⟩ :=
  oadd_dite_pos h

private lemma effectOadd_eq_none {A B : HilbertEffect H} (h : ¬ A.1 + B.1 ≤ 1) :
    effectOadd A B = none :=
  oadd_dite_neg h

private lemma effectOadd_eq_some_iff {A B C : HilbertEffect H} :
    effectOadd A B = some C ↔ A.1 + B.1 ≤ 1 ∧ A.1 + B.1 = C.1 := by
  by_cases h : A.1 + B.1 ≤ 1
  · rw [effectOadd_eq_some h, Option.some.injEq, Subtype.ext_iff]
    exact ⟨fun heq ↦ ⟨h, heq⟩, fun ⟨_, heq⟩ ↦ heq⟩
  · rw [effectOadd_eq_none h]
    constructor
    · intro hnone; cases hnone
    · rintro ⟨hle, _⟩; exact absurd hle h

private lemma effectOadd_comm (A B : HilbertEffect H) : effectOadd A B = effectOadd B A := by
  by_cases h : A.1 + B.1 ≤ 1
  · have h' : B.1 + A.1 ≤ 1 := by rwa [add_comm]
    rw [effectOadd_eq_some h, effectOadd_eq_some h']
    exact congrArg some (ext (add_comm A.1 B.1))
  · have h' : ¬ (B.1 + A.1 ≤ 1) := by rwa [add_comm]
    rw [effectOadd_eq_none h, effectOadd_eq_none h']

private lemma effectOadd_bind_assoc (A B C : HilbertEffect H) :
    (effectOadd A B).bind (effectOadd · C) = (effectOadd B C).bind (effectOadd A) := by
  refine Option.ext fun D ↦ ?_
  simp only [Option.bind_eq_some_iff, effectOadd_eq_some_iff]
  constructor
  · rintro ⟨AB, ⟨hab, hab_eq⟩, habc, habc_eq⟩
    have hbc : B.1 + C.1 ≤ 1 :=
      (le_add_of_nonneg_left A.nonneg).trans (by rw [← add_assoc, hab_eq]; exact habc)
    have hbc_nonneg : 0 ≤ B.1 + C.1 := add_nonneg B.nonneg C.nonneg
    refine ⟨⟨B.1 + C.1, hbc_nonneg, hbc⟩, ⟨hbc, rfl⟩, ?_, ?_⟩
    · rw [← add_assoc, hab_eq]; exact habc
    · rw [← add_assoc, hab_eq]; exact habc_eq
  · rintro ⟨BC, ⟨hbc, hbc_eq⟩, habc, habc_eq⟩
    have hab : A.1 + B.1 ≤ 1 :=
      (le_add_of_nonneg_right C.nonneg).trans (by rw [add_assoc, hbc_eq]; exact habc)
    have hab_nonneg : 0 ≤ A.1 + B.1 := add_nonneg A.nonneg B.nonneg
    refine ⟨⟨A.1 + B.1, hab_nonneg, hab⟩, ⟨hab, rfl⟩, ?_, ?_⟩
    · rw [add_assoc, hbc_eq]; exact habc
    · rw [add_assoc, hbc_eq]; exact habc_eq

/-- Canonical Foulis–Bennett effect algebra structure on `HilbertEffect H` when `H` is
nontrivial (`0 ≠ I`). -/
@[instance_reducible]
scoped instance instEffectAlgebra [Nontrivial H] : EffectAlgebra (HilbertEffect H) :=
  EffectAlgebra.ofCoreWithOrder
    effectOadd
    compl
    (by
      intro h
      have h01 : (0 : H →L[ℂ] H) = 1 := congrArg Subtype.val h
      obtain ⟨x, hx⟩ := exists_ne (0 : H)
      exact hx (by simpa using (DFunLike.congr_fun h01 x).symm))
    (by exact effectOadd_comm)
    (by exact effectOadd_bind_assoc)
    (by
      intro A
      have h : A.1 + (compl A).1 ≤ 1 := by simp [add_sub_cancel]
      rw [effectOadd_eq_some h]
      exact congrArg some (ext (by simp [add_sub_cancel])))
    (by
      intro A B h
      obtain ⟨_, heq⟩ := effectOadd_eq_some_iff.mp h
      exact ext (eq_sub_of_add_eq' heq))
    (by
      intro A h
      obtain ⟨C, hc⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨hle, _⟩ := effectOadd_eq_some_iff.mp hc
      have ha0 : A.1 ≤ 0 := by
        have hle' : A.1 + 1 ≤ 1 := by simpa using hle
        exact add_le_iff_nonpos_left.mp hle'
      exact ext (le_antisymm ha0 A.nonneg))
    (by
      intro A B
      constructor
      · intro hab
        refine ⟨⟨B.1 - A.1, ⟨sub_nonneg.mpr hab, (sub_le_self B.1 A.nonneg).trans B.le_one⟩⟩, ?_⟩
        exact effectOadd_eq_some_iff.mpr ⟨by rw [add_sub_cancel]; exact B.le_one,
          add_sub_cancel A.1 B.1⟩
      · rintro ⟨C, hc⟩
        obtain ⟨_, hv⟩ := effectOadd_eq_some_iff.mp hc
        change A.1 ≤ B.1
        rw [← hv]
        exact le_add_of_nonneg_right C.nonneg)

section EffectAlgebraAPI

open scoped HilbertEffect

variable [Nontrivial H]

@[scoped simp]
theorem coe_ocompl (A : HilbertEffect H) :
    ((EffectAlgebra.ocompl A : HilbertEffect H) : H →L[ℂ] H) = 1 - A.1 := rfl

@[scoped simp]
theorem orth_iff {A B : HilbertEffect H} :
    EffectAlgebra.Orth A B ↔ A.1 + B.1 ≤ 1 := by
  rw [EffectAlgebra.orth_def]
  change (effectOadd A B).isSome = true ↔ A.1 + B.1 ≤ 1
  by_cases h : A.1 + B.1 ≤ 1
  · rw [effectOadd_eq_some h]
    simp [h]
  · rw [effectOadd_eq_none h]
    simp [h]

theorem oadd_eq_some_of_le_one {A B : HilbertEffect H} (h : A.1 + B.1 ≤ 1) :
    EffectAlgebra.oadd A B = some ⟨A.1 + B.1, ⟨add_nonneg A.nonneg B.nonneg, h⟩⟩ :=
  effectOadd_eq_some h

theorem oadd_eq_none_of_not_le_one {A B : HilbertEffect H} (h : ¬ A.1 + B.1 ≤ 1) :
    EffectAlgebra.oadd A B = none :=
  effectOadd_eq_none h

@[scoped simp]
theorem coe_osum_of_le_one {A B : HilbertEffect H} (h : A.1 + B.1 ≤ 1) :
    ((EffectAlgebra.osum A B : HilbertEffect H) : H →L[ℂ] H) = A.1 + B.1 := by
  rw [EffectAlgebra.osum_of_oadd_eq_some (oadd_eq_some_of_le_one h)]

end EffectAlgebraAPI

end HilbertEffect

end EffectAlgebraStructure

section StandardSequentialProperties

open scoped HilbertEffect

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp]
theorem one_standardSeqProd (A : HilbertEffect H) :
    standardSeqProd 1 A = A := by
  apply HilbertEffect.ext
  rw [coe_standardSeqProd, HilbertEffect.coe_one, CFC.sqrt_one,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, one_mul, mul_one]

@[simp]
theorem standardSeqProd_one (A : HilbertEffect H) :
    standardSeqProd A 1 = A := by
  apply HilbertEffect.ext
  rw [coe_standardSeqProd, HilbertEffect.coe_one, ← ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.mul_def, one_mul, ContinuousLinearMap.mul_def]
  exact ContinuousLinearMap.cfcSqrt_comp_cfcSqrt A.nonneg

@[simp]
theorem zero_standardSeqProd (A : HilbertEffect H) :
    standardSeqProd 0 A = 0 := by
  apply HilbertEffect.ext
  simp [coe_standardSeqProd]

@[simp]
theorem standardSeqProd_zero (A : HilbertEffect H) :
    standardSeqProd A 0 = 0 := by
  apply HilbertEffect.ext
  simp [coe_standardSeqProd]

theorem standardSeqProd_eq_mul_of_commute {A B : HilbertEffect H} (hAB : Commute A.1 B.1) :
    (standardSeqProd A B : H →L[ℂ] H) = A.1 ∘L B.1 := by
  have hsqrt : Commute (CFC.sqrt A.1) B.1 := by
    rw [CFC.sqrt_eq_real_sqrt A.1 A.nonneg, cfcₙ_eq_cfc]
    exact hAB.cfc_real Real.sqrt
  rw [coe_standardSeqProd, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
    ← hsqrt.eq, ← mul_assoc, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.cfcSqrt_comp_cfcSqrt A.nonneg]

theorem standardSeqProd_comm_of_commute {A B : HilbertEffect H} (hAB : Commute A.1 B.1) :
    standardSeqProd A B = standardSeqProd B A := by
  apply HilbertEffect.ext
  rw [standardSeqProd_eq_mul_of_commute hAB, standardSeqProd_eq_mul_of_commute hAB.symm]
  exact hAB.eq

private lemma mul_eq_zero_of_cfcSqrt_conj_eq_zero {A B : HilbertEffect H}
    (h : CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1 = 0) : A.1 ∘L B.1 = 0 := by
  have h1 : CFC.sqrt A.1 ∘L CFC.sqrt B.1 = 0 := by
    set X := CFC.sqrt A.1 ∘L CFC.sqrt B.1
    have hXX : X * star X = 0 := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
      calc X ∘L X.adjoint
          = (CFC.sqrt A.1 ∘L CFC.sqrt B.1) ∘L
              (CFC.sqrt B.1 ∘L CFC.sqrt A.1) := by
                simp only [X, ContinuousLinearMap.adjoint_comp,
                  ContinuousLinearMap.adjoint_cfcSqrt]
        _ = CFC.sqrt A.1 ∘L (CFC.sqrt B.1 ∘L CFC.sqrt B.1) ∘L CFC.sqrt A.1 := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1 := by
              rw [ContinuousLinearMap.cfcSqrt_comp_cfcSqrt B.nonneg]
        _ = 0 := h
    have hn : ‖X‖ * ‖X‖ = 0 := by
      have hC : ‖X * star X‖ = ‖X‖ * ‖X‖ := by
        simpa [← sq] using CStarRing.norm_self_mul_star (x := X)
      rw [hXX, norm_zero] at hC
      exact hC.symm
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
  calc A.1 ∘L B.1
      = (CFC.sqrt A.1 ∘L CFC.sqrt A.1) ∘L (CFC.sqrt B.1 ∘L CFC.sqrt B.1) := by
          rw [ContinuousLinearMap.cfcSqrt_comp_cfcSqrt A.nonneg,
            ContinuousLinearMap.cfcSqrt_comp_cfcSqrt B.nonneg]
    _ = CFC.sqrt A.1 ∘L (CFC.sqrt A.1 ∘L CFC.sqrt B.1) ∘L CFC.sqrt B.1 := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = 0 := by rw [h1, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]

private lemma cfcSqrt_conj_eq_zero_of_mul_eq_zero {A B : HilbertEffect H}
    (h : A.1 ∘L B.1 = 0) : CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1 = 0 := by
  have hBA : B.1 ∘L A.1 = 0 := by
    have hs := congrArg star h
    simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      A.adjoint_eq, B.adjoint_eq] using hs
  have h1 : CFC.sqrt B.1 ∘L A.1 = 0 := by
    set Y := CFC.sqrt B.1 ∘L A.1
    have hYY : star Y * Y = 0 := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
      calc Y.adjoint ∘L Y
          = (A.1 ∘L CFC.sqrt B.1) ∘L (CFC.sqrt B.1 ∘L A.1) := by
              simp only [Y, ContinuousLinearMap.adjoint_comp,
                ContinuousLinearMap.adjoint_cfcSqrt, A.adjoint_eq]
        _ = A.1 ∘L (CFC.sqrt B.1 ∘L CFC.sqrt B.1) ∘L A.1 := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = A.1 ∘L (B.1 ∘L A.1) := by
              rw [ContinuousLinearMap.cfcSqrt_comp_cfcSqrt B.nonneg]
        _ = 0 := by rw [hBA, ContinuousLinearMap.comp_zero]
    have hn : ‖Y‖ * ‖Y‖ = 0 := by
      have hC : ‖star Y * Y‖ = ‖Y‖ * ‖Y‖ := CStarRing.norm_star_mul_self
      rw [hYY, norm_zero] at hC
      exact hC.symm
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
  have hBA1 : B.1 ∘L CFC.sqrt A.1 = 0 := by
    have hA_half : CFC.sqrt B.1 ∘L CFC.sqrt A.1 = 0 := by
      set Z := CFC.sqrt B.1 ∘L CFC.sqrt A.1
      have hZZ : Z * star Z = 0 := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
        calc Z ∘L Z.adjoint
            = (CFC.sqrt B.1 ∘L CFC.sqrt A.1) ∘L (CFC.sqrt A.1 ∘L CFC.sqrt B.1) := by
                simp only [Z, ContinuousLinearMap.adjoint_comp,
                  ContinuousLinearMap.adjoint_cfcSqrt]
          _ = CFC.sqrt B.1 ∘L (CFC.sqrt A.1 ∘L CFC.sqrt A.1) ∘L CFC.sqrt B.1 := by
                simp only [ContinuousLinearMap.comp_assoc]
          _ = (CFC.sqrt B.1 ∘L A.1) ∘L CFC.sqrt B.1 := by
                rw [ContinuousLinearMap.cfcSqrt_comp_cfcSqrt A.nonneg,
                  ← ContinuousLinearMap.comp_assoc]
          _ = 0 := by rw [h1, ContinuousLinearMap.zero_comp]
      have hn : ‖Z‖ * ‖Z‖ = 0 := by
        have hC : ‖Z * star Z‖ = ‖Z‖ * ‖Z‖ := CStarRing.norm_self_mul_star
        rw [hZZ, norm_zero] at hC
        exact hC.symm
      exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
    calc B.1 ∘L CFC.sqrt A.1
        = CFC.sqrt B.1 ∘L (CFC.sqrt B.1 ∘L CFC.sqrt A.1) := by
            rw [← ContinuousLinearMap.comp_assoc,
              ContinuousLinearMap.cfcSqrt_comp_cfcSqrt B.nonneg]
      _ = 0 := by rw [hA_half, ContinuousLinearMap.comp_zero]
  rw [hBA1, ContinuousLinearMap.comp_zero]

/-- **Gudder–Nagy commutativity theorem** on general complex Hilbert spaces:
`A ∘ B = B ∘ A ↔ AB = BA` (`main.tex:115-124`). -/
theorem standardSeqProd_comm_iff {A B : HilbertEffect H} :
    standardSeqProd A B = standardSeqProd B A ↔ Commute A.1 B.1 := by
  refine ⟨fun h ↦ ?_, standardSeqProd_comm_of_commute⟩
  set C : H →L[ℂ] H := CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1
  have hC_eq : C = CFC.sqrt B.1 ∘L A.1 ∘L CFC.sqrt B.1 := congrArg Subtype.val h
  have hT_normal : IsStarNormal (CFC.sqrt A.1 ∘L CFC.sqrt B.1) := by
    rw [isStarNormal_iff, Commute, SemiconjBy]
    set T := CFC.sqrt A.1 ∘L CFC.sqrt B.1
    have h1 : star T * T = CFC.sqrt B.1 ∘L A.1 ∘L CFC.sqrt B.1 := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
      calc T.adjoint ∘L T
          = (CFC.sqrt B.1 ∘L CFC.sqrt A.1) ∘L (CFC.sqrt A.1 ∘L CFC.sqrt B.1) := by
              simp only [T, ContinuousLinearMap.adjoint_comp,
                ContinuousLinearMap.adjoint_cfcSqrt]
        _ = CFC.sqrt B.1 ∘L (CFC.sqrt A.1 ∘L CFC.sqrt A.1) ∘L CFC.sqrt B.1 := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = CFC.sqrt B.1 ∘L A.1 ∘L CFC.sqrt B.1 := by
              rw [ContinuousLinearMap.cfcSqrt_comp_cfcSqrt A.nonneg]
    have h2 : T * star T = CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1 := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
      calc T ∘L T.adjoint
          = (CFC.sqrt A.1 ∘L CFC.sqrt B.1) ∘L (CFC.sqrt B.1 ∘L CFC.sqrt A.1) := by
              simp only [T, ContinuousLinearMap.adjoint_comp,
                ContinuousLinearMap.adjoint_cfcSqrt]
        _ = CFC.sqrt A.1 ∘L (CFC.sqrt B.1 ∘L CFC.sqrt B.1) ∘L CFC.sqrt A.1 := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1 := by
              rw [ContinuousLinearMap.cfcSqrt_comp_cfcSqrt B.nonneg]
    rw [h1, h2, ← hC_eq]
  have hT_spec : ∀ z ∈ spectrum ℂ (CFC.sqrt A.1 ∘L CFC.sqrt B.1), z = (z.re : ℂ) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · have hz_unit : IsUnit z := hz0.isUnit
      set B4 := CFC.sqrt (CFC.sqrt B.1)
      have hB4_sq : B4 * B4 = CFC.sqrt B.1 := by
        rw [ContinuousLinearMap.mul_def]
        exact ContinuousLinearMap.cfcSqrt_comp_cfcSqrt (CFC.sqrt_nonneg B.1)
      have hT_eq : CFC.sqrt A.1 ∘L CFC.sqrt B.1 = (CFC.sqrt A.1 ∘L B4) * B4 := by
        rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, mul_assoc, hB4_sq]
      have hz_mem : z ∈ {r : ℂ | IsUnit r} ∩ spectrum ℂ ((CFC.sqrt A.1 ∘L B4) * B4) :=
        ⟨hz_unit, hT_eq ▸ hz⟩
      rw [spectrum.setOfPred_isUnit_inter_mul_comm] at hz_mem
      set S : H →L[ℂ] H := B4 * (CFC.sqrt A.1 ∘L B4)
      have hS_pos : S.IsPositive := by
        have hpos :=
          (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A.1)).adjoint_conj B4
        rw [ContinuousLinearMap.adjoint_cfcSqrt] at hpos
        simpa only [S, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using hpos
      exact hS_pos.isSelfAdjoint.mem_spectrum_eq_re hz_mem.2
  have hT_sa : IsSelfAdjoint (CFC.sqrt A.1 ∘L CFC.sqrt B.1) := by
    rw [isSelfAdjoint_iff_isStarNormal_and_quasispectrumRestricts]
    refine ⟨hT_normal, ?_⟩
    rw [quasispectrumRestricts_iff_spectrumRestricts, SpectrumRestricts.real_iff]
    intro z hz
    exact hT_spec z hz
  have hsqrt_comm : Commute (CFC.sqrt A.1) (CFC.sqrt B.1) := by
    rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    have hstar := hT_sa.star_eq
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_cfcSqrt, ContinuousLinearMap.adjoint_cfcSqrt] at hstar
    exact hstar.symm
  have hA_sq : A.1 = CFC.sqrt A.1 * CFC.sqrt A.1 := by
    rw [ContinuousLinearMap.mul_def]
    exact (ContinuousLinearMap.cfcSqrt_comp_cfcSqrt A.nonneg).symm
  have hB_sq : B.1 = CFC.sqrt B.1 * CFC.sqrt B.1 := by
    rw [ContinuousLinearMap.mul_def]
    exact (ContinuousLinearMap.cfcSqrt_comp_cfcSqrt B.nonneg).symm
  rw [hA_sq, hB_sq]
  exact (hsqrt_comm.mul_left hsqrt_comm).mul_right (hsqrt_comm.mul_left hsqrt_comm)

section SequentialAlgebraInstance

/-- Canonical `SequentialEffectAlgebra` instance on `HilbertEffect H` equipped with Gudder's
standard sequential product `A ∘ B = A^{1/2} B A^{1/2}` (`main.tex:99-124`). -/
@[instance_reducible]
scoped instance instSequentialEffectAlgebra [Nontrivial H] :
    SequentialEffectAlgebra (HilbertEffect H) :=
  SequentialEffectAlgebra.ofOrth
    standardSeqProd
    (by
      intro A B C hBC
      rw [HilbertEffect.orth_iff] at hBC ⊢
      have hpos : (0 : H →L[ℂ] H) ≤ CFC.sqrt A.1 ∘L (1 - (B.1 + C.1)) ∘L CFC.sqrt A.1 := by
        have hp : (1 - (B.1 + C.1)).IsPositive :=
          ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hBC)
        simpa [ContinuousLinearMap.adjoint_cfcSqrt] using
          ContinuousLinearMap.nonneg_iff_isPositive.mpr (hp.conj_adjoint (CFC.sqrt A.1))
      have heq : CFC.sqrt A.1 ∘L (1 - (B.1 + C.1)) ∘L CFC.sqrt A.1 =
          A.1 - (CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1 +
            CFC.sqrt A.1 ∘L C.1 ∘L CFC.sqrt A.1) := by
        rw [ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.mul_def (1 : H →L[ℂ] H), one_mul,
          ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.comp_add, ContinuousLinearMap.cfcSqrt_comp_cfcSqrt A.nonneg]
      have hleA : (standardSeqProd A B).1 + (standardSeqProd A C).1 ≤ A.1 :=
        sub_nonneg.mp (heq ▸ hpos)
      exact hleA.trans A.le_one)
    (by
      intro A B C hBC
      rw [HilbertEffect.orth_iff] at hBC
      have hBC' : (standardSeqProd A B).1 + (standardSeqProd A C).1 ≤ 1 := by
        have hpos : (0 : H →L[ℂ] H) ≤ CFC.sqrt A.1 ∘L (1 - (B.1 + C.1)) ∘L CFC.sqrt A.1 := by
          have hp : (1 - (B.1 + C.1)).IsPositive :=
            ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hBC)
          simpa [ContinuousLinearMap.adjoint_cfcSqrt] using
            ContinuousLinearMap.nonneg_iff_isPositive.mpr (hp.conj_adjoint (CFC.sqrt A.1))
        have heq : CFC.sqrt A.1 ∘L (1 - (B.1 + C.1)) ∘L CFC.sqrt A.1 =
            A.1 - ((standardSeqProd A B).1 + (standardSeqProd A C).1) := by
          rw [ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.mul_def (1 : H →L[ℂ] H), one_mul,
            ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_sub,
            ContinuousLinearMap.comp_add, ContinuousLinearMap.cfcSqrt_comp_cfcSqrt A.nonneg]
          rfl
        exact (sub_nonneg.mp (heq ▸ hpos)).trans A.le_one
      apply HilbertEffect.ext
      rw [HilbertEffect.coe_osum_of_le_one hBC', coe_standardSeqProd, coe_standardSeqProd,
        coe_standardSeqProd, HilbertEffect.coe_osum_of_le_one hBC,
        ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add])
    (by exact one_standardSeqProd)
    (by
      intro A B h
      have h0 : CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1 = 0 := congrArg Subtype.val h
      have hAB : A.1 ∘L B.1 = 0 := mul_eq_zero_of_cfcSqrt_conj_eq_zero h0
      have hBA : B.1 ∘L A.1 = 0 := by
        have hs := congrArg ContinuousLinearMap.adjoint hAB
        simpa [ContinuousLinearMap.adjoint_comp, A.adjoint_eq, B.adjoint_eq] using hs
      exact HilbertEffect.ext (cfcSqrt_conj_eq_zero_of_mul_eq_zero hBA))
    (by
      intro A B h
      rw [standardSeqProd_comm_iff] at h ⊢
      exact (Commute.one_right A.1).sub_right h)
    (by
      intro A B C h
      rw [standardSeqProd_comm_iff] at h
      have hsqrt_comm : Commute (CFC.sqrt A.1) (CFC.sqrt B.1) := by
        have h1 : Commute (CFC.sqrt A.1) B.1 := by
          rw [CFC.sqrt_eq_real_sqrt A.1 A.nonneg, cfcₙ_eq_cfc]
          exact h.cfc_real Real.sqrt
        rw [CFC.sqrt_eq_real_sqrt B.1 B.nonneg, cfcₙ_eq_cfc]
        exact (h1.symm.cfc_real Real.sqrt).symm
      have hprod_sqrt : CFC.sqrt A.1 ∘L CFC.sqrt B.1 = CFC.sqrt (standardSeqProd A B).1 := by
        symm
        apply CFC.sqrt_unique
        · rw [ContinuousLinearMap.mul_def, standardSeqProd_eq_mul_of_commute h]
          simp only [← ContinuousLinearMap.mul_def]
          calc CFC.sqrt A.1 * CFC.sqrt B.1 * (CFC.sqrt A.1 * CFC.sqrt B.1)
              = CFC.sqrt A.1 * (CFC.sqrt B.1 * CFC.sqrt A.1) * CFC.sqrt B.1 := by
                  simp only [mul_assoc]
            _ = CFC.sqrt A.1 * (CFC.sqrt A.1 * CFC.sqrt B.1) * CFC.sqrt B.1 := by
                  rw [hsqrt_comm.eq]
            _ = (CFC.sqrt A.1 * CFC.sqrt A.1) * (CFC.sqrt B.1 * CFC.sqrt B.1) := by
                  simp only [mul_assoc]
            _ = A.1 * B.1 := by
                  simp only [ContinuousLinearMap.mul_def,
                    ContinuousLinearMap.cfcSqrt_comp_cfcSqrt A.nonneg,
                    ContinuousLinearMap.cfcSqrt_comp_cfcSqrt B.nonneg]
        · rw [← ContinuousLinearMap.mul_def]
          exact Commute.mul_nonneg (CFC.sqrt_nonneg A.1) (CFC.sqrt_nonneg B.1) hsqrt_comm
      apply HilbertEffect.ext
      calc (standardSeqProd A (standardSeqProd B C)).1
          = (CFC.sqrt A.1 ∘L CFC.sqrt B.1) ∘L C.1 ∘L (CFC.sqrt B.1 ∘L CFC.sqrt A.1) := by
              simp only [coe_standardSeqProd, ContinuousLinearMap.comp_assoc]
        _ = (CFC.sqrt A.1 ∘L CFC.sqrt B.1) ∘L C.1 ∘L (CFC.sqrt A.1 ∘L CFC.sqrt B.1) := by
              simp only [← ContinuousLinearMap.mul_def]
              rw [hsqrt_comm.eq]
        _ = CFC.sqrt (standardSeqProd A B).1 ∘L C.1 ∘L CFC.sqrt (standardSeqProd A B).1 := by
              rw [hprod_sqrt]
        _ = (standardSeqProd (standardSeqProd A B) C).1 := rfl)
    (by
      intro A B C hCA hCB
      rw [standardSeqProd_comm_iff] at hCA hCB ⊢
      have hsqrt : Commute C.1 (CFC.sqrt A.1) := by
        rw [CFC.sqrt_eq_real_sqrt A.1 A.nonneg, cfcₙ_eq_cfc]
        exact (hCA.symm.cfc_real Real.sqrt).symm
      rw [coe_standardSeqProd, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
      exact (hsqrt.mul_right hCB).mul_right hsqrt)
    (by
      intro A B C hAB hCA hCB
      rw [HilbertEffect.orth_iff] at hAB
      rw [standardSeqProd_comm_iff] at hCA hCB ⊢
      rw [HilbertEffect.coe_osum_of_le_one hAB]
      exact hCA.add_right hCB)

theorem isSharp_hilbertEffect_iff [Nontrivial H] (A : HilbertEffect H) :
    EffectAlgebra.IsSharp A ↔ IsStarProjection A.1 := by
  rw [SequentialEffectAlgebra.isSharp_iff_sq_eq_self, SequentialEffectAlgebra.sq_def]
  have hsprod : SequentialEffectAlgebra.sprod A A = standardSeqProd A A := rfl
  rw [hsprod]
  have hcomm : Commute (CFC.sqrt A.1) A.1 := by
    rw [CFC.sqrt_eq_real_sqrt A.1 A.nonneg, cfcₙ_eq_cfc]
    exact (Commute.refl A.1).cfc_real Real.sqrt
  have hsq_eq : CFC.sqrt A.1 ∘L A.1 ∘L CFC.sqrt A.1 = A.1 * A.1 := by
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← mul_assoc, hcomm.eq,
      mul_assoc, ContinuousLinearMap.mul_def (CFC.sqrt A.1),
      ContinuousLinearMap.cfcSqrt_comp_cfcSqrt A.nonneg]
  constructor
  · intro h
    have heq : CFC.sqrt A.1 ∘L A.1 ∘L CFC.sqrt A.1 = A.1 := congrArg Subtype.val h
    rw [isStarProjection_iff']
    exact ⟨hsq_eq.symm.trans heq, A.isSelfAdjoint.star_eq⟩
  · intro hp
    apply HilbertEffect.ext
    rw [coe_standardSeqProd, hsq_eq]
    exact hp.isIdempotentElem

omit [CompleteSpace H] in
theorem satisfiesSeqAxioms_iff_sequentialEffectAlgebra [Nontrivial H]
    (s : HilbertEffect H → HilbertEffect H → HilbertEffect H) :
    SatisfiesSeqAxioms s ↔
      Nonempty { S : SequentialEffectAlgebra (HilbertEffect H) //
        S.toEffectAlgebra = HilbertEffect.instEffectAlgebra ∧
        @SequentialEffectAlgebra.sprod _ S = s } := by
  let _instEA : EffectAlgebra (HilbertEffect H) := HilbertEffect.instEffectAlgebra
  constructor
  · intro hs
    rcases (satisfiesSeqAxioms_def s).mp hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
    refine ⟨⟨SequentialEffectAlgebra.ofOrth s
      (fun {A B C} hBC ↦ by
        rw [HilbertEffect.orth_iff] at hBC ⊢
        exact (hs1 A B C hBC).1)
      (fun {A B C} hBC ↦ by
        rw [HilbertEffect.orth_iff] at hBC
        have hBC' := (hs1 A B C hBC).1
        apply HilbertEffect.ext
        rw [HilbertEffect.coe_osum_of_le_one hBC']
        have hsum : EffectAlgebra.osum B C =
            ⟨B.1 + C.1, add_nonneg B.nonneg C.nonneg, hBC⟩ :=
          HilbertEffect.ext (HilbertEffect.coe_osum_of_le_one hBC)
        rw [hsum]
        exact (hs1 A B C hBC).2.symm)
      hs2
      (fun {A B} h0 ↦ (hs3 A B h0).symm.trans h0)
      (fun {A B} h ↦ (hs4 A B h).1)
      (fun {A B} C h ↦ (hs4 A B h).2 C)
      (fun {A B C} hCA hCB ↦ (hs5 A B C hCA hCB).1)
      (fun {A B C} hAB hCA hCB ↦ by
        rw [HilbertEffect.orth_iff] at hAB
        have hsum : EffectAlgebra.osum A B =
            ⟨A.1 + B.1, add_nonneg A.nonneg B.nonneg, hAB⟩ := by
          apply HilbertEffect.ext
          exact HilbertEffect.coe_osum_of_le_one hAB
        rw [hsum]
        exact (hs5 A B C hCA hCB).2 hAB), rfl, rfl⟩⟩
  · rintro ⟨⟨S, hEA, hsprod⟩⟩
    have h1 : ∀ A B C : HilbertEffect H, ∀ hBC : B.1 + C.1 ≤ 1,
        (s A B).1 + (s A C).1 ≤ 1 ∧
          (s A B).1 + (s A C).1 =
            (s A ⟨B.1 + C.1, add_nonneg B.nonneg C.nonneg, hBC⟩).1 := by
      intro A B C hBC
      have hoadd : @EffectAlgebra.oadd _ S.toEffectAlgebra B C =
          some ⟨B.1 + C.1, add_nonneg B.nonneg C.nonneg, hBC⟩ := by
        rw [hEA]
        exact HilbertEffect.oadd_eq_some_of_le_one hBC
      have hres := S.oadd_sprod (a := A) hoadd
      rw [hEA, hsprod] at hres
      obtain ⟨horth, hsum⟩ := EffectAlgebra.oadd_eq_some_iff.mp hres
      have hle : (s A B).1 + (s A C).1 ≤ 1 := HilbertEffect.orth_iff.mp horth
      refine ⟨hle, ?_⟩
      have hcoe := congrArg Subtype.val hsum
      rwa [HilbertEffect.coe_osum_of_le_one hle] at hcoe
    refine (satisfiesSeqAxioms_def s).mpr ⟨h1, fun A ↦ ?_, fun A B h ↦ ?_,
        fun A B h ↦ ⟨?_, fun C ↦ ?_⟩, fun A B C hCA hCB ↦ ⟨?_, fun hAB ↦ ?_⟩⟩
    · have h0 := S.one_sprod A
      have h1_eq : @One.one _ S.toEffectAlgebra.toOne = (1 : HilbertEffect H) :=
        congrArg (fun E : EffectAlgebra (HilbertEffect H) ↦ @One.one _ E.toOne) hEA
      rw [hsprod] at h0
      have h0' : s (@One.one _ S.toEffectAlgebra.toOne) A = A := h0
      rwa [h1_eq] at h0'
    · have hz : @Zero.zero _ S.toEffectAlgebra.toZero = (0 : HilbertEffect H) :=
        congrArg (fun E : EffectAlgebra (HilbertEffect H) ↦ @Zero.zero _ E.toZero) hEA
      have h0 : @SequentialEffectAlgebra.sprod _ S A B = @Zero.zero _ S.toZero := by
        rw [hsprod, hz]
        exact h
      have hba : @SequentialEffectAlgebra.sprod _ S B A = @Zero.zero _ S.toZero :=
        S.sprod_comm_of_eq_zero h0
      rw [hsprod] at hba
      rw [hz] at hba
      exact h.trans hba.symm
    · have h' : @SequentialEffectAlgebra.sprod _ S A B =
          @SequentialEffectAlgebra.sprod _ S B A := by rwa [hsprod]
      have hres := S.seqIndep_ocompl h'
      rw [hEA, hsprod] at hres
      exact hres
    · have h' : @SequentialEffectAlgebra.sprod _ S A B =
          @SequentialEffectAlgebra.sprod _ S B A := by rwa [hsprod]
      have hres := S.sprod_assoc_of_seqIndep C h'
      rwa [hsprod] at hres
    · have hCA' : @SequentialEffectAlgebra.sprod _ S C A =
          @SequentialEffectAlgebra.sprod _ S A C := by rwa [hsprod]
      have hCB' : @SequentialEffectAlgebra.sprod _ S C B =
          @SequentialEffectAlgebra.sprod _ S B C := by rwa [hsprod]
      have hres := S.seqIndep_sprod hCA' hCB'
      rwa [hsprod] at hres
    · have hAB_orth : @EffectAlgebra.Orth _ S.toEffectAlgebra A B := by
        rw [hEA, HilbertEffect.orth_iff]
        exact hAB
      have hCA' : @SequentialEffectAlgebra.sprod _ S C A =
          @SequentialEffectAlgebra.sprod _ S A C := by rwa [hsprod]
      have hCB' : @SequentialEffectAlgebra.sprod _ S C B =
          @SequentialEffectAlgebra.sprod _ S B C := by rwa [hsprod]
      have hres := S.seqIndep_osum hAB_orth hCA' hCB'
      rw [hEA, hsprod] at hres
      have hsum : @EffectAlgebra.osum _ HilbertEffect.instEffectAlgebra A B =
          ⟨A.1 + B.1, add_nonneg A.nonneg B.nonneg, hAB⟩ := by
        apply HilbertEffect.ext
        exact HilbertEffect.coe_osum_of_le_one hAB
      rwa [hsum] at hres

end SequentialAlgebraInstance

end StandardSequentialProperties

section OpFunAPI

open scoped HilbertEffect

section Complete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem opFun_isStarNormal (g : ℝ → ℂ) (A : HilbertEffect H) :
    IsStarNormal (opFun g A) := by
  rw [opFun_def]
  infer_instance

@[simp]
theorem opFun_adjoint (g : ℝ → ℂ) (A : HilbertEffect H) :
    (opFun g A).adjoint = opFun (fun t ↦ star (g t)) A := by
  rw [opFun_def, opFun_def, ← ContinuousLinearMap.star_eq_adjoint, ← cfc_star]

@[simp]
theorem opFun_one (A : HilbertEffect H) :
    opFun (fun _ ↦ 1) A = 1 := by
  rw [opFun_def]
  exact cfc_const_one ℂ A.1

@[simp]
theorem opFun_zero (A : HilbertEffect H) :
    opFun (fun _ ↦ 0) A = 0 := by
  rw [opFun_def]
  exact cfc_const_zero ℂ A.1

theorem opFun_ofReal (h : ℝ → ℝ) (A : HilbertEffect H) :
    opFun (fun t ↦ (h t : ℂ)) A = cfc h A.1 := by
  rw [opFun_def]
  exact (cfc_real_eq_complex h A.isSelfAdjoint).symm

@[simp]
theorem opFun_id_ofReal (A : HilbertEffect H) :
    opFun (fun t : ℝ ↦ (t : ℂ)) A = A.1 := by
  rw [show (fun t : ℝ ↦ (t : ℂ)) = (fun t : ℝ ↦ ((id t : ℝ) : ℂ)) from rfl, opFun_ofReal id A]
  exact cfc_id ℝ A.1

theorem opFun_eq_of_eqOn {g₁ g₂ : ℝ → ℂ} {A : HilbertEffect H}
    (h : ∀ t ∈ spectrum ℝ A.1, g₁ t = g₂ t) : opFun g₁ A = opFun g₂ A := by
  rw [opFun_def, opFun_def]
  refine cfc_congr fun z hz ↦ ?_
  have hzre : z = (z.re : ℂ) := A.isSelfAdjoint.mem_spectrum_eq_re hz
  have hmem : z.re ∈ spectrum ℝ A.1 := by
    rw [← spectrum.preimage_algebraMap ℂ]
    change (z.re : ℂ) ∈ spectrum ℂ A.1
    rwa [← hzre]
  exact h z.re hmem

theorem commute_opFun (g : ℝ → ℂ) {A : HilbertEffect H} {B : H →L[ℂ] H}
    (hAB : Commute A.1 B) : Commute (opFun g A) B := by
  rw [opFun_def]
  have hstar : Commute (star A.1) B := by
    simpa [ContinuousLinearMap.star_eq_adjoint, A.adjoint_eq] using hAB
  exact hAB.cfc (𝕜 := ℂ) hstar (fun z : ℂ ↦ g z.re)

@[simp]
theorem generalSeqProd_zero (f : HilbertEffect H → ℝ → ℂ) (A : HilbertEffect H) :
    generalSeqProd f A 0 = 0 := by
  simp [generalSeqProd_def]

theorem generalSeqProd_isPositive (f : HilbertEffect H → ℝ → ℂ) (A B : HilbertEffect H) :
    (generalSeqProd f A B).IsPositive := by
  rw [generalSeqProd_def]
  exact B.isPositive.conj_adjoint (opFun (f A) A)

theorem generalSeqProd_nonneg (f : HilbertEffect H → ℝ → ℂ) (A B : HilbertEffect H) :
    0 ≤ generalSeqProd f A B :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (generalSeqProd_isPositive f A B)

end Complete

section FiniteDimensional

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma finite_spectrum_effect (A : HilbertEffect H) : (spectrum ℂ A.1).Finite := by
  let hsym := A.isSelfAdjoint.isSymmetric
  let b := hsym.eigenvectorBasis rfl
  let μ := hsym.eigenvalues rfl
  have hbi : ∀ i, A.1 (b i) = (μ i : ℂ) • b i := hsym.apply_eigenvectorBasis rfl
  refine (Set.finite_range (fun i : Fin (Module.finrank ℂ H) ↦ (μ i : ℂ))).subset ?_
  intro z hz
  by_contra hz_not
  have hne : ∀ i, z - (μ i : ℂ) ≠ 0 := fun i heq ↦
    hz_not ⟨i, (sub_eq_zero.mp heq).symm⟩
  let S : H →L[ℂ] H :=
    ∑ i, (z - (μ i : ℂ))⁻¹ • InnerProductSpace.rankOne ℂ (b i) (b i)
  have hleft : (algebraMap ℂ (H →L[ℂ] H) z - A.1) * S = 1 := by
    rw [ContinuousLinearMap.mul_def]
    ext1 x
    rw [ContinuousLinearMap.comp_apply, one_apply_eq_self, sub_apply,
      Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
    simp only [S, sum_apply, smul_apply, InnerProductSpace.rankOne_apply, map_sum, map_smul,
      hbi, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (b.sum_repr' x)
    rw [← sub_smul]
    congr 1
    calc z * ((z - (μ i : ℂ))⁻¹ * ⟪b i, x⟫_ℂ) - ((z - (μ i : ℂ))⁻¹ * ⟪b i, x⟫_ℂ) * (μ i : ℂ)
        = ((z - (μ i : ℂ)) * (z - (μ i : ℂ))⁻¹) * ⟪b i, x⟫_ℂ := by ring
      _ = ⟪b i, x⟫_ℂ := by rw [mul_inv_cancel₀ (hne i), one_mul]
  have hright : S * (algebraMap ℂ (H →L[ℂ] H) z - A.1) = 1 := by
    rw [ContinuousLinearMap.mul_def]
    ext1 x
    rw [ContinuousLinearMap.comp_apply, one_apply_eq_self]
    simp only [S, sum_apply, smul_apply, InnerProductSpace.rankOne_apply]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (b.sum_repr' x)
    have hinner : ⟪b i, (algebraMap ℂ (H →L[ℂ] H) z - A.1) x⟫_ℂ =
        (z - (μ i : ℂ)) * ⟪b i, x⟫_ℂ := by
      rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
        inner_sub_right, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left A.1,
        A.adjoint_eq, hbi i, inner_smul_left,
        Complex.conj_ofReal, sub_mul]
    rw [hinner, smul_smul, ← mul_assoc, inv_mul_cancel₀ (hne i), one_mul]
  rw [spectrum.mem_iff] at hz
  exact hz ⟨⟨algebraMap ℂ (H →L[ℂ] H) z - A.1, S, hleft, hright⟩, rfl⟩

private lemma opFun_continuousOn (g : ℝ → ℂ) (A : HilbertEffect H) :
    ContinuousOn (fun z : ℂ ↦ g z.re) (spectrum ℂ A.1) :=
  (finite_spectrum_effect A).continuousOn _

@[simp]
theorem opFun_mul (g₁ g₂ : ℝ → ℂ) (A : HilbertEffect H) :
    opFun g₁ A ∘L opFun g₂ A = opFun (fun t ↦ g₁ t * g₂ t) A := by
  rw [opFun_def, opFun_def, opFun_def, ← ContinuousLinearMap.mul_def]
  exact (cfc_mul (fun z : ℂ ↦ g₁ z.re) (fun z : ℂ ↦ g₂ z.re) A.1
    (opFun_continuousOn g₁ A) (opFun_continuousOn g₂ A)).symm

theorem opFun_apply_of_apply_eq_smul (g : ℝ → ℂ) {A : HilbertEffect H} {v : H} {μ : ℝ}
    (hv : A.1 v = (μ : ℂ) • v) : opFun g A v = g μ • v := by
  rw [opFun_def]
  have hsmul : A.1 • v = algebraMap ℂ (H →L[ℂ] H) (μ : ℂ) • v := by
    simpa [ContinuousLinearMap.smul_def, Algebra.algebraMap_eq_smul_one] using hv
  have hres := TauCeti.cfc_smul_of_smul_eq_algebraMap_smul (R := ℂ) (fun z : ℂ ↦ g z.re) hsmul
    ((finite_spectrum_effect A).continuousOn _) A.isStarNormal
  simpa [Algebra.algebraMap_eq_smul_one] using hres

theorem opFun_eq_opFun_iff {g₁ g₂ : ℝ → ℂ} {A : HilbertEffect H} :
    opFun g₁ A = opFun g₂ A ↔ ∀ t ∈ spectrum ℝ A.1, g₁ t = g₂ t := by
  rw [opFun_def, opFun_def, cfc_eq_cfc_iff_eqOn (R := ℂ) (ha := A.isStarNormal)
    (hf := opFun_continuousOn g₁ A) (hg := opFun_continuousOn g₂ A)]
  constructor
  · intro h t ht
    have htC : (t : ℂ) ∈ spectrum ℂ A.1 := by
      have hp := spectrum.preimage_algebraMap (A := H →L[ℂ] H) (R := ℝ) ℂ (a := A.1)
      have : t ∈ algebraMap ℝ ℂ ⁻¹' spectrum ℂ A.1 := by rwa [hp]
      simpa using this
    simpa using h htC
  · intro h z hz
    have hzre : z = (z.re : ℂ) := A.isSelfAdjoint.mem_spectrum_eq_re hz
    have hmem : z.re ∈ spectrum ℝ A.1 := by
      rw [← spectrum.preimage_algebraMap (A := H →L[ℂ] H) (R := ℝ) ℂ (a := A.1)]
      change (z.re : ℂ) ∈ spectrum ℂ A.1
      rwa [← hzre]
    exact h z.re hmem

end FiniteDimensional

end OpFunAPI

end

end Papers.arxiv_1009_2593
