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

public import PaperLib.Algebra.EffectAlgebra.Defs
public import PaperLib.Algebra.EffectAlgebra.Sequential
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Eigenvector
public import TauCeti.Analysis.Normed.Operator.FiniteDimensional

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Core Definitions for Quantum Effects and Sequential Products on `E(H)`

Core definitions and elementary `@[simp]` lemmas for the formalization of Liu Weihua, Wu Zhaoqi,
and Wu Junde, *Remarks on the Sequential Products* (`arXiv:1009.2593v1`):

- `HilbertEffect H`: the set of quantum effects `E(H) = {A : H →L[ℂ] H | 0 ≤ A ≤ 1}` on a complex
  Hilbert space `H`, equipped with scoped `Zero`, `One`, and complement `HilbertEffect.compl`.
- `HilbertEffect.commMul` and `HilbertEffect.effectOadd`: commuting product and partial orthogonal
  sum `A ⊕ B` on `E(H)`.
- `luedersOp`: generalized Lüders operation `Φ_L^B(T) = B^{1/2} T B^{1/2}` (`main.tex:91-93`).
- `standardSeqProd`: Gudder's standard sequential product `A ∘ B = A^{1/2} B A^{1/2}`
  (`main.tex:99-100`).
- `opFun` and `generalSeqProd`: finite-dimensional continuous/Borel functional calculus evaluation
  `f_A(A)` and generalized sequential product `A ◇ B = f_A(A) B f_A(A)^*` (`main.tex:163-167`).
- `SatisfiesSeqAxioms`: the sequential product axioms `(S1)`–`(S5)` (`main.tex:105-124`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:1009.2593v1`), lines 68–124 and
163–167.
-/

public section

namespace Papers.arxiv_1009_2593

open QuantumLogic
open scoped InnerProductSpace ComplexOrder

noncomputable section

section HilbertEffects

/-- The set `E(H) = {A : H →L[ℂ] H | 0 ≤ A ≤ 1}` of quantum effects on a complex Hilbert space
`H`. -/
abbrev HilbertEffect (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] : Type _ :=
  Set.Icc (0 : H →L[ℂ] H) 1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace HilbertEffect

@[scoped ext]
theorem ext {A B : HilbertEffect H} (h : A.1 = B.1) : A = B :=
  Subtype.ext h

/-- The zero quantum effect `0 ∈ E(H)`. -/
@[expose] def zero : HilbertEffect H :=
  ⟨0, le_rfl, ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one⟩

/-- The identity quantum effect `I ∈ E(H)`. -/
@[expose] def one : HilbertEffect H :=
  ⟨1, ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one, le_rfl⟩

/-- Scoped `Zero` instance on `HilbertEffect H` given by `0`. -/
scoped instance instZero : Zero (HilbertEffect H) := ⟨zero⟩

/-- Scoped `One` instance on `HilbertEffect H` given by `I`. -/
scoped instance instOne : One (HilbertEffect H) := ⟨one⟩

@[scoped simp]
theorem coe_zero : ((0 : HilbertEffect H) : H →L[ℂ] H) = 0 := rfl

@[scoped simp]
theorem coe_one : ((1 : HilbertEffect H) : H →L[ℂ] H) = 1 := rfl

theorem coe_le_coe_iff {A B : HilbertEffect H} : A.1 ≤ B.1 ↔ A ≤ B := Iff.rfl

theorem nonneg (A : HilbertEffect H) : (0 : H →L[ℂ] H) ≤ A.1 := A.2.1

theorem le_one (A : HilbertEffect H) : A.1 ≤ (1 : H →L[ℂ] H) := A.2.2

theorem isPositive (A : HilbertEffect H) : A.1.IsPositive :=
  ContinuousLinearMap.nonneg_iff_isPositive.mp A.nonneg

/-- Complement `A' = I - A` of a quantum effect `A ∈ E(H)`. -/
@[expose] def compl (A : HilbertEffect H) : HilbertEffect H :=
  ⟨1 - A.1, sub_nonneg.mpr A.le_one, sub_le_self 1 A.nonneg⟩

theorem compl_def (A : HilbertEffect H) :
    compl A = ⟨1 - A.1, sub_nonneg.mpr A.le_one, sub_le_self 1 A.nonneg⟩ := rfl

@[simp]
theorem coe_compl (A : HilbertEffect H) : (compl A : H →L[ℂ] H) = 1 - A.1 := rfl

@[simp]
theorem compl_compl (A : HilbertEffect H) : compl (compl A) = A :=
  ext (sub_sub_cancel 1 A.1)

section Complete

variable [CompleteSpace H]

theorem isSelfAdjoint (A : HilbertEffect H) : IsSelfAdjoint A.1 :=
  A.isPositive.isSelfAdjoint

@[scoped simp]
theorem adjoint_eq (A : HilbertEffect H) : A.1.adjoint = A.1 :=
  A.isSelfAdjoint.adjoint_eq

theorem isStarNormal (A : HilbertEffect H) : IsStarNormal A.1 :=
  A.isSelfAdjoint.isStarNormal

theorem spectrum_subset_Icc (A : HilbertEffect H) :
    spectrum ℝ A.1 ⊆ Set.Icc (0 : ℝ) 1 := by
  have h1 : (0 : ℝ) • (1 : H →L[ℂ] H) ≤ A.1 := by simpa only [zero_smul] using A.nonneg
  have h2 : A.1 ≤ (1 : ℝ) • (1 : H →L[ℂ] H) := by simpa only [one_smul] using A.le_one
  exact (ContinuousLinearMap.smul_one_le_and_le_smul_one_iff_spectrum_subset_Icc
    A.isSelfAdjoint 0 1).mp ⟨h1, h2⟩

theorem opNorm_le_one (A : HilbertEffect H) : ‖A.1‖ ≤ 1 := by
  have h1 : (0 : ℝ) • (1 : H →L[ℂ] H) ≤ A.1 := by simpa only [zero_smul] using A.nonneg
  have h2 : A.1 ≤ (1 : ℝ) • (1 : H →L[ℂ] H) := by simpa only [one_smul] using A.le_one
  exact A.isSelfAdjoint.opNorm_le_of_bounds (a := 0) (b := 1) le_rfl zero_le_one h1 h2

/-- Effect product `A ∘_comm B = A B` for commuting effects `A, B ∈ E(H)` (`AB = BA`). -/
@[expose] def commMul (A B : HilbertEffect H) (hAB : Commute A.1 B.1) : HilbertEffect H :=
  ⟨A.1 ∘L B.1,
    by
      rw [← ContinuousLinearMap.mul_def]
      exact Commute.mul_nonneg A.nonneg B.nonneg hAB,
    by
      have h1m : 0 ≤ (1 - A.1) * B.1 :=
        Commute.mul_nonneg (compl A).nonneg B.nonneg ((Commute.one_left B.1).sub_left hAB)
      have hsub : (1 - A.1) * B.1 = B.1 - A.1 ∘L B.1 := by
        rw [sub_mul, one_mul, ContinuousLinearMap.mul_def]
      exact (sub_nonneg.mp (hsub ▸ h1m)).trans B.le_one⟩

theorem commMul_def (A B : HilbertEffect H) (hAB : Commute A.1 B.1) :
    (commMul A B hAB).1 = A.1 ∘L B.1 := rfl

@[simp]
theorem coe_commMul (A B : HilbertEffect H) (hAB : Commute A.1 B.1) :
    (commMul A B hAB : H →L[ℂ] H) = A.1 ∘L B.1 := rfl

end Complete

/-- Partial orthogonal sum `A ⊕ B` on `HilbertEffect H`, defined as `some (A + B)` when
`A + B ≤ I` and `none` otherwise. -/
@[expose] def effectOadd (A B : HilbertEffect H) : Option (HilbertEffect H) :=
  @dite (Option (HilbertEffect H)) (A.1 + B.1 ≤ 1) (Classical.propDecidable _)
    (fun h ↦ some ⟨A.1 + B.1, ⟨add_nonneg A.nonneg B.nonneg, h⟩⟩)
    (fun _ ↦ none)

end HilbertEffect

end HilbertEffects

section CoreOperations

open scoped HilbertEffect

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section CompleteOps

variable [CompleteSpace H]

/-- Generalized Lüders operation `Φ_L^B(T) = B^{1/2} T B^{1/2}` (`main.tex:91-93`). -/
@[expose] def luedersOp (B : HilbertEffect H) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt B.1 ∘L T ∘L CFC.sqrt B.1

theorem luedersOp_def (B : HilbertEffect H) (T : H →L[ℂ] H) :
    luedersOp B T = CFC.sqrt B.1 ∘L T ∘L CFC.sqrt B.1 := rfl

@[simp]
theorem luedersOp_apply (B : HilbertEffect H) (T : H →L[ℂ] H) (x : H) :
    luedersOp B T x = CFC.sqrt B.1 (T (CFC.sqrt B.1 x)) := rfl

private lemma cfcSqrt_conj_mem_Icc (A B : HilbertEffect H) :
    CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1 ∈ Set.Icc (0 : H →L[ℂ] H) 1 := by
  have hpos : (CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1).IsPositive := by
    have h := B.isPositive.conj_adjoint (CFC.sqrt A.1)
    rwa [ContinuousLinearMap.adjoint_cfcSqrt] at h
  have h0 : 0 ≤ CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1 :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos
  have hdiff : (CFC.sqrt A.1 ∘L (1 - B.1) ∘L CFC.sqrt A.1).IsPositive := by
    have h := (HilbertEffect.compl B).isPositive.conj_adjoint (CFC.sqrt A.1)
    rwa [ContinuousLinearMap.adjoint_cfcSqrt] at h
  have hleA : CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1 ≤ A.1 := by
    have hnn : 0 ≤ CFC.sqrt A.1 ∘L (1 - B.1) ∘L CFC.sqrt A.1 :=
      ContinuousLinearMap.nonneg_iff_isPositive.mpr hdiff
    have heq : CFC.sqrt A.1 ∘L (1 - B.1) ∘L CFC.sqrt A.1 =
        A.1 - CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1 := by
      rw [ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.mul_def (1 : H →L[ℂ] H), one_mul,
        ContinuousLinearMap.comp_sub, ContinuousLinearMap.cfcSqrt_comp_cfcSqrt A.nonneg]
    exact sub_nonneg.mp (heq ▸ hnn)
  exact ⟨h0, hleA.trans A.le_one⟩

/-- Gudder's standard sequential product `A ∘ B = A^{1/2} B A^{1/2}` on `E(H)`
(`main.tex:99-100`). -/
@[expose] def standardSeqProd (A B : HilbertEffect H) : HilbertEffect H :=
  ⟨CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1, by exact cfcSqrt_conj_mem_Icc A B⟩

theorem standardSeqProd_def (A B : HilbertEffect H) :
    (standardSeqProd A B).1 = CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1 := rfl

@[simp]
theorem coe_standardSeqProd (A B : HilbertEffect H) :
    (standardSeqProd A B : H →L[ℂ] H) = CFC.sqrt A.1 ∘L B.1 ∘L CFC.sqrt A.1 := rfl

/-- Continuous/Borel functional calculus `g(A)` of a quantum effect `A ∈ E(H)` for a complex-valued
function `g : ℝ → ℂ`. -/
@[expose] def opFun (g : ℝ → ℂ) (A : HilbertEffect H) : H →L[ℂ] H :=
  cfc (fun z : ℂ ↦ g z.re) A.1

theorem opFun_def (g : ℝ → ℂ) (A : HilbertEffect H) :
    opFun g A = cfc (fun z : ℂ ↦ g z.re) A.1 := rfl

/-- Generalized sequential product `A ◇ B = f_A(A) B f_A(A)^*` (`main.tex:163-167`). -/
@[expose] def generalSeqProd (f : HilbertEffect H → ℝ → ℂ) (A B : HilbertEffect H) : H →L[ℂ] H :=
  opFun (f A) A ∘L B.1 ∘L (opFun (f A) A).adjoint

theorem generalSeqProd_def (f : HilbertEffect H → ℝ → ℂ) (A B : HilbertEffect H) :
    generalSeqProd f A B = opFun (f A) A ∘L B.1 ∘L (opFun (f A) A).adjoint := rfl

end CompleteOps

/-- The sequential product axioms `(S1)`–`(S5)` (`main.tex:105-124`) for a binary operation `s`
on `HilbertEffect H`, expressed without `[Nontrivial H]` via operator addition `B.1 + C.1 ≤ 1`. -/
def SatisfiesSeqAxioms (s : HilbertEffect H → HilbertEffect H → HilbertEffect H) : Prop :=
  (∀ A B C : HilbertEffect H, ∀ hBC : B.1 + C.1 ≤ 1,
    (s A B).1 + (s A C).1 ≤ 1 ∧
      (s A B).1 + (s A C).1 =
        (s A ⟨B.1 + C.1, add_nonneg B.nonneg C.nonneg, hBC⟩).1) ∧
  (∀ A : HilbertEffect H, s 1 A = A) ∧
  (∀ A B : HilbertEffect H, s A B = 0 → s A B = s B A) ∧
  (∀ A B : HilbertEffect H, s A B = s B A →
    s A (HilbertEffect.compl B) = s (HilbertEffect.compl B) A ∧
    ∀ C : HilbertEffect H, s A (s B C) = s (s A B) C) ∧
  (∀ A B C : HilbertEffect H, s C A = s A C → s C B = s B C →
    s C (s A B) = s (s A B) C ∧
    ∀ hAB : A.1 + B.1 ≤ 1,
      s C ⟨A.1 + B.1, add_nonneg A.nonneg B.nonneg, hAB⟩ =
        s ⟨A.1 + B.1, add_nonneg A.nonneg B.nonneg, hAB⟩ C)

theorem satisfiesSeqAxioms_def (s : HilbertEffect H → HilbertEffect H → HilbertEffect H) :
    SatisfiesSeqAxioms s ↔
      (∀ A B C : HilbertEffect H, ∀ hBC : B.1 + C.1 ≤ 1,
        (s A B).1 + (s A C).1 ≤ 1 ∧
          (s A B).1 + (s A C).1 =
            (s A ⟨B.1 + C.1, add_nonneg B.nonneg C.nonneg, hBC⟩).1) ∧
      (∀ A : HilbertEffect H, s 1 A = A) ∧
      (∀ A B : HilbertEffect H, s A B = 0 → s A B = s B A) ∧
      (∀ A B : HilbertEffect H, s A B = s B A →
        s A (HilbertEffect.compl B) = s (HilbertEffect.compl B) A ∧
        ∀ C : HilbertEffect H, s A (s B C) = s (s A B) C) ∧
      (∀ A B C : HilbertEffect H, s C A = s A C → s C B = s B C →
        s C (s A B) = s (s A B) C ∧
        ∀ hAB : A.1 + B.1 ≤ 1,
          s C ⟨A.1 + B.1, add_nonneg A.nonneg B.nonneg, hAB⟩ =
            s ⟨A.1 + B.1, add_nonneg A.nonneg B.nonneg, hAB⟩ C) :=
  Iff.rfl

end CoreOperations

end

end Papers.arxiv_1009_2593
