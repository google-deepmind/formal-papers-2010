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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spectral Conditions, Lemma 1.1, and Generalized Gudder–Nagy Commutativity

This module formalizes the spectral conditions `(i)` and `(ii)` (`SeqCondI`, `SeqCondII`),
Lemma 1.1, the effect-valued generalized sequential product `generalSeqProdEffect`, and the
generalized Gudder–Nagy commutativity theorem (`generalSeqProd_comm_iff`) from Liu Weihua, Wu
Zhaoqi, and Wu Junde, *Remarks on the Sequential Products* (`arXiv:1009.2593v1`).

## Main declarations

- `SeqCondI`, `SeqCondII`: the spectral norm condition `(i)` and commuting-composition phase
  condition `(ii)` for functional-calculus sequential products `generalSeqProd f`.
- `lemma1_1_part1`, `lemma1_1_part2`, `lemma1_1_part3`, `lemma1_1`: functional-calculus
  identities (all proved sharply from `SeqCondI` alone).
- `generalSeqProd_le_one_of_seqCondI`, `generalSeqProdEffect`: effect-valued generalized
  sequential product under `SeqCondI`.
- `generalSeqProd_comm_iff`: commutativity `generalSeqProd f A B = generalSeqProd f B A ↔
  Commute A.1 B.1` via finite-dimensional spectral induction.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1009.2593v1`), lines 163–217
(Theorem 1 setup and Lemma 1.1).
-/

public section

namespace Papers.arxiv_1009_2593

open QuantumLogic
open scoped InnerProductSpace ComplexOrder HilbertEffect

noncomputable section

section ConditionsAndLemma11

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Spectral norm condition `(i)` for a functional-calculus sequential product:
`‖f A t‖ = √t` for every `A ∈ E(H)` and `t ∈ spectrum ℝ A`. -/
@[expose] def SeqCondI (f : HilbertEffect H → ℝ → ℂ) : Prop :=
  ∀ A : HilbertEffect H, ∀ t ∈ spectrum ℝ A.1, ‖f A t‖ = Real.sqrt t

/-- Definitional unfolding of `SeqCondI`. -/
theorem seqCondI_def (f : HilbertEffect H → ℝ → ℂ) :
    SeqCondI f ↔ ∀ A : HilbertEffect H, ∀ t ∈ spectrum ℝ A.1, ‖f A t‖ = Real.sqrt t :=
  Iff.rfl

/-- Part `(2)` of Lemma 1.1 (holding from `SeqCondI` alone): if `0 ∈ spectrum ℝ A`, then
`f A 0 = 0`. -/
theorem lemma1_1_part2 {f : HilbertEffect H → ℝ → ℂ} (hf : SeqCondI f) (A : HilbertEffect H)
    (h0 : (0 : ℝ) ∈ spectrum ℝ A.1) : f A 0 = 0 := by
  have hn := hf A 0 h0
  rw [Real.sqrt_zero] at hn
  exact norm_eq_zero.mp hn

section Complete

variable [CompleteSpace H]

/-- Commuting-composition phase condition `(ii)` for a functional-calculus sequential product:
whenever `A` and `B` commute, `f_A(A) f_B(B) = ξ f_{AB}(AB)` for some unit-modulus `ξ : ℂ`. -/
@[expose] def SeqCondII (f : HilbertEffect H → ℝ → ℂ) : Prop :=
  ∀ (A B : HilbertEffect H) (hAB : Commute A.1 B.1), ∃ ξ : ℂ, ‖ξ‖ = 1 ∧
    opFun (f A) A ∘L opFun (f B) B =
      ξ • opFun (f (HilbertEffect.commMul A B hAB)) (HilbertEffect.commMul A B hAB)

/-- Definitional unfolding of `SeqCondII`. -/
theorem seqCondII_def (f : HilbertEffect H → ℝ → ℂ) :
    SeqCondII f ↔ ∀ (A B : HilbertEffect H) (hAB : Commute A.1 B.1), ∃ ξ : ℂ, ‖ξ‖ = 1 ∧
      opFun (f A) A ∘L opFun (f B) B =
        ξ • opFun (f (HilbertEffect.commMul A B hAB)) (HilbertEffect.commMul A B hAB) :=
  Iff.rfl

end Complete

section FiniteDimensional

variable [FiniteDimensional ℂ H]

/-- Part `(1)` of Lemma 1.1 (holding from `SeqCondI` alone): `f_A(A)` and its adjoint
`conj(f_A)(A)` satisfy `f_A(A) f_A(A)^* = f_A(A)^* f_A(A) = A` and
`f_A(A)^* = conj(f_A)(A)`. -/
theorem lemma1_1_part1 {f : HilbertEffect H → ℝ → ℂ} (hf : SeqCondI f) (A : HilbertEffect H) :
    opFun (f A) A ∘L opFun (fun t ↦ star (f A t)) A = A.1 ∧
      opFun (fun t ↦ star (f A t)) A ∘L opFun (f A) A = A.1 ∧
      (opFun (f A) A).adjoint = opFun (fun t ↦ star (f A t)) A := by
  have hspec : ∀ t ∈ spectrum ℝ A.1, f A t * star (f A t) = (t : ℂ) := by
    intro t ht
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg A.nonneg ht
    have hnorm : ‖f A t‖ = Real.sqrt t := hf A t ht
    have hsq : f A t * star (f A t) = ((‖f A t‖ ^ 2 : ℝ) : ℂ) := by
      rw [← starRingEnd_apply (f A t), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsq, hnorm, Real.sq_sqrt ht0]
  have h1 : opFun (f A) A ∘L opFun (fun t ↦ star (f A t)) A = A.1 := by
    rw [opFun_mul, opFun_eq_of_eqOn hspec, opFun_id_ofReal]
  have h2 : opFun (fun t ↦ star (f A t)) A ∘L opFun (f A) A = A.1 := by
    rw [opFun_mul]
    have hspec' : ∀ t ∈ spectrum ℝ A.1, star (f A t) * f A t = (t : ℂ) := by
      intro t ht
      rw [mul_comm]
      exact hspec t ht
    rw [opFun_eq_of_eqOn hspec', opFun_id_ofReal]
  exact ⟨h1, h2, opFun_adjoint (f A) A⟩

/-- Part `(3)` of Lemma 1.1 (strictly generalized: holds from `SeqCondI` alone, without requiring
`SeqCondII` or `λ_k ≠ 0`): on any finite orthogonal spectral decomposition `A = ∑ k, λ_k E_k`,
`f_A(A) = ∑ k, f_A(λ_k) E_k`. -/
theorem lemma1_1_part3 {f : HilbertEffect H → ℝ → ℂ} (hf : SeqCondI f) {n : ℕ}
    (A : HilbertEffect H) (E : Fin n → (H →L[ℂ] H)) (lam : Fin n → ℝ)
    (hE : ∀ k, IsStarProjection (E k))
    (hE_orth : ∀ j k, j ≠ k → E j ∘L E k = 0)
    (hA : A.1 = ∑ k, (lam k : ℂ) • E k) :
    opFun (f A) A = ∑ k, f A (lam k) • E k := by
  ext x
  have hEk_apply : ∀ k, A.1 (E k x) = (lam k : ℂ) • E k x := by
    intro k
    rw [hA, sum_apply]
    have hterm : ∀ j : Fin n, ((lam j : ℂ) • E j) (E k x) =
        if j = k then (lam k : ℂ) • E k x else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        have hid : E j ∘L E j = E j := by
          rw [← ContinuousLinearMap.mul_def]
          exact (hE j).isIdempotentElem
        simp [← ContinuousLinearMap.comp_apply, hid]
      · simp [hjk, ← ContinuousLinearMap.comp_apply, hE_orth j k hjk]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let v : H := x - ∑ k, E k x
  have hEv : ∀ j, E j v = 0 := by
    intro j
    simp only [v, map_sub, map_sum, sub_eq_zero]
    have hterm : ∀ k : Fin n, E j (E k x) = if k = j then E j x else 0 := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        have hid : E k ∘L E k = E k := by
          rw [← ContinuousLinearMap.mul_def]
          exact (hE k).isIdempotentElem
        simp [← ContinuousLinearMap.comp_apply, hid]
      · simp [hkj, ← ContinuousLinearMap.comp_apply, hE_orth j k (Ne.symm hkj)]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hAv : A.1 v = 0 := by
    rw [hA, sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [smul_apply, hEv j, smul_zero]
  have hfAv : opFun (f A) A v = 0 := by
    by_cases hv : v = 0
    · rw [hv, map_zero]
    · have h0_spec : (0 : ℝ) ∈ spectrum ℝ A.1 := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub]
        intro hu
        obtain ⟨u, hu_eq⟩ := hu
        have hinv : u.inv * u.val = 1 := u.inv_mul
        have hvu : v = u.inv ((-A.1) v) := by
          have hu_val : u.val = -A.1 := hu_eq
          calc v = (1 : H →L[ℂ] H) v := (one_apply_eq_self v).symm
            _ = (u.inv * u.val) v := by rw [hinv]
            _ = u.inv (u.val v) := rfl
            _ = u.inv ((-A.1) v) := by rw [hu_val]
        rw [neg_apply, hAv, neg_zero, map_zero] at hvu
        exact hv hvu
      have hv0 : A.1 v = (0 : ℂ) • v := by rw [hAv, zero_smul]
      rw [opFun_apply_of_apply_eq_smul (f A) hv0, lemma1_1_part2 hf A h0_spec, zero_smul]
  have hx_eq : x = v + ∑ k, E k x := by simp [v]
  conv_lhs => rw [hx_eq, map_add, hfAv, zero_add, map_sum]
  rw [sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_apply]
  exact opFun_apply_of_apply_eq_smul (f A) (hEk_apply k)

/-- Combined Lemma 1.1 under `SeqCondI` alone (dropping unneeded `SeqCondII` and `λ_k ≠ 0`):
parts `(1)`, `(2)`, and `(3)`. -/
theorem lemma1_1 {f : HilbertEffect H → ℝ → ℂ} (hf : SeqCondI f) :
    (∀ A : HilbertEffect H,
      opFun (f A) A ∘L opFun (fun t ↦ star (f A t)) A = A.1 ∧
      opFun (fun t ↦ star (f A t)) A ∘L opFun (f A) A = A.1 ∧
      (opFun (f A) A).adjoint = opFun (fun t ↦ star (f A t)) A) ∧
    (∀ A : HilbertEffect H, (0 : ℝ) ∈ spectrum ℝ A.1 → f A 0 = 0) ∧
    (∀ {n : ℕ} (A : HilbertEffect H) (E : Fin n → (H →L[ℂ] H)) (lam : Fin n → ℝ),
      (∀ k, IsStarProjection (E k)) → (∀ j k, j ≠ k → E j ∘L E k = 0) →
      A.1 = ∑ k, (lam k : ℂ) • E k →
      opFun (f A) A = ∑ k, f A (lam k) • E k) :=
  ⟨lemma1_1_part1 hf, lemma1_1_part2 hf, fun A E lam hE ho hA ↦
    lemma1_1_part3 hf A E lam hE ho hA⟩

/-- Under `SeqCondI`, the generalized sequential product satisfies `generalSeqProd f A B ≤ A`. -/
theorem generalSeqProd_le_left_of_seqCondI {f : HilbertEffect H → ℝ → ℂ} (hf : SeqCondI f)
    (A B : HilbertEffect H) : generalSeqProd f A B ≤ A.1 := by
  have hpos : (opFun (f A) A ∘L (1 - B.1) ∘L (opFun (f A) A).adjoint).IsPositive :=
    (HilbertEffect.compl B).isPositive.conj_adjoint (opFun (f A) A)
  have hnn : 0 ≤ opFun (f A) A ∘L (1 - B.1) ∘L (opFun (f A) A).adjoint :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos
  have hadj : opFun (f A) A ∘L (opFun (f A) A).adjoint = A.1 := by
    have hp := lemma1_1_part1 hf A
    rw [hp.2.2]
    exact hp.1
  have heq : opFun (f A) A ∘L (1 - B.1) ∘L (opFun (f A) A).adjoint =
      A.1 - generalSeqProd f A B := by
    rw [ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.mul_def (1 : H →L[ℂ] H), one_mul,
      ContinuousLinearMap.comp_sub, hadj, generalSeqProd_def]
  exact sub_nonneg.mp (heq ▸ hnn)

/-- Under `SeqCondI`, every generalized sequential product is bounded above by `I`. -/
theorem generalSeqProd_le_one_of_seqCondI {f : HilbertEffect H → ℝ → ℂ} (hf : SeqCondI f)
    (A B : HilbertEffect H) : generalSeqProd f A B ≤ 1 :=
  (generalSeqProd_le_left_of_seqCondI hf A B).trans A.le_one

/-- Effect-valued generalized sequential product `A ◇ B = f_A(A) B f_A(A)^* ∈ E(H)` under
`SeqCondI f`. -/
@[expose] def generalSeqProdEffect (f : HilbertEffect H → ℝ → ℂ) (hf : SeqCondI f)
    (A B : HilbertEffect H) : HilbertEffect H :=
  ⟨generalSeqProd f A B, generalSeqProd_nonneg f A B,
    generalSeqProd_le_one_of_seqCondI hf A B⟩

/-- Definitional equation for `generalSeqProdEffect`. -/
theorem generalSeqProdEffect_def (f : HilbertEffect H → ℝ → ℂ) (hf : SeqCondI f)
    (A B : HilbertEffect H) :
    (generalSeqProdEffect f hf A B).1 = generalSeqProd f A B := rfl

@[simp]
theorem coe_generalSeqProdEffect (f : HilbertEffect H → ℝ → ℂ) (hf : SeqCondI f)
    (A B : HilbertEffect H) :
    (generalSeqProdEffect f hf A B : H →L[ℂ] H) = generalSeqProd f A B := rfl

end FiniteDimensional

end ConditionsAndLemma11

section Commutativity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Under `SeqCondI`, if `A` and `B` commute then `generalSeqProd f A B = A B`. -/
theorem generalSeqProd_eq_mul_of_commute {f : HilbertEffect H → ℝ → ℂ} (hf : SeqCondI f)
    {A B : HilbertEffect H} (hAB : Commute A.1 B.1) :
    generalSeqProd f A B = A.1 ∘L B.1 := by
  have hcomm : Commute (opFun (f A) A) B.1 := commute_opFun (f A) hAB
  have hp := lemma1_1_part1 hf A
  have hadj : opFun (f A) A ∘L (opFun (f A) A).adjoint = A.1 := by
    rw [hp.2.2]
    exact hp.1
  calc generalSeqProd f A B
      = (opFun (f A) A ∘L B.1) ∘L (opFun (f A) A).adjoint := by
          rw [generalSeqProd_def, ContinuousLinearMap.comp_assoc]
    _ = (B.1 ∘L opFun (f A) A) ∘L (opFun (f A) A).adjoint := by
          rw [← ContinuousLinearMap.mul_def (opFun (f A) A) B.1, hcomm.eq,
            ContinuousLinearMap.mul_def]
    _ = B.1 ∘L (opFun (f A) A ∘L (opFun (f A) A).adjoint) := by
          rw [ContinuousLinearMap.comp_assoc]
    _ = B.1 ∘L A.1 := by rw [hadj]
    _ = A.1 ∘L B.1 := by
          rw [← ContinuousLinearMap.mul_def B.1 A.1, hAB.symm.eq, ContinuousLinearMap.mul_def]

/-- Under `SeqCondI`, commuting effects satisfy `generalSeqProd f A B = generalSeqProd f B A`. -/
theorem generalSeqProd_comm_of_commute {f : HilbertEffect H → ℝ → ℂ} (hf : SeqCondI f)
    {A B : HilbertEffect H} (hAB : Commute A.1 B.1) :
    generalSeqProd f A B = generalSeqProd f B A := by
  rw [generalSeqProd_eq_mul_of_commute hf hAB, generalSeqProd_eq_mul_of_commute hf hAB.symm,
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, hAB.eq]

private lemma eigenvalues_mem_spectrum_real (A : HilbertEffect H) {n : ℕ}
    (hn : Module.finrank ℂ H = n) (i : Fin n) :
    A.isSelfAdjoint.isSymmetric.eigenvalues hn i ∈ spectrum ℝ A.1 := by
  let hsym := A.isSelfAdjoint.isSymmetric
  let b := hsym.eigenvectorBasis hn
  let μ := hsym.eigenvalues hn
  rw [← spectrum.preimage_algebraMap (A := H →L[ℂ] H) (R := ℝ) ℂ, Set.mem_preimage,
    spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hu
  obtain ⟨u, hu_eq⟩ := hu
  have hAbi : A.1 (b i) = (μ i : ℂ) • b i := hsym.apply_eigenvectorBasis hn i
  have hsub : (algebraMap ℝ ℂ (μ i) • (1 : H →L[ℂ] H) - A.1) (b i) = 0 := by
    rw [sub_apply, smul_apply, one_apply_eq_self]
    change (μ i : ℂ) • b i - A.1 (b i) = 0
    rw [hAbi, sub_self]
  have hinv : u.inv * u.val = 1 := u.inv_mul
  have hbi : b i =
      u.inv ((algebraMap ℝ ℂ (μ i) • (1 : H →L[ℂ] H) - A.1) (b i)) := by
    have hu_val : u.val = algebraMap ℝ ℂ (μ i) • (1 : H →L[ℂ] H) - A.1 := hu_eq
    calc b i = (1 : H →L[ℂ] H) (b i) := (one_apply_eq_self (b i)).symm
      _ = (u.inv * u.val) (b i) := by rw [hinv]
      _ = u.inv (u.val (b i)) := rfl
      _ = u.inv ((algebraMap ℝ ℂ (μ i) • (1 : H →L[ℂ] H) - A.1) (b i)) := by rw [hu_val]
  rw [hsub, map_zero] at hbi
  exact b.orthonormal.ne_zero i hbi

private lemma generalSeqProd_comm_induction {f : HilbertEffect H → ℝ → ℂ} (hf : SeqCondI f)
    {A B : HilbertEffect H} (hcomm : generalSeqProd f A B = generalSeqProd f B A) :
    ∀ k : ℕ, ∀ a : ℝ,
      (Finset.univ.filter (fun l : Fin (Module.finrank ℂ H) ↦
        a < A.isSelfAdjoint.isSymmetric.eigenvalues rfl l)).card = k →
      ∀ i j : Fin (Module.finrank ℂ H),
        A.isSelfAdjoint.isSymmetric.eigenvalues rfl i = a →
        A.isSelfAdjoint.isSymmetric.eigenvalues rfl j < a →
        ⟪A.isSelfAdjoint.isSymmetric.eigenvectorBasis rfl j,
          (opFun (f B) B).adjoint (A.isSelfAdjoint.isSymmetric.eigenvectorBasis rfl i)⟫_ℂ = 0 ∧
        ⟪A.isSelfAdjoint.isSymmetric.eigenvectorBasis rfl j,
          opFun (f B) B (A.isSelfAdjoint.isSymmetric.eigenvectorBasis rfl i)⟫_ℂ = 0 := by
  let hsym := A.isSelfAdjoint.isSymmetric
  let b := hsym.eigenvectorBasis rfl
  let μ := hsym.eigenvalues rfl
  let fA := opFun (f A) A
  let fB := opFun (f B) B
  have hpA := lemma1_1_part1 hf A
  have hpB := lemma1_1_part1 hf B
  have hfA_adj : fA.adjoint = opFun (fun t ↦ star (f A t)) A := hpA.2.2
  have hfB_self : fB ∘L fB.adjoint = B.1 := by rw [hpB.2.2]; exact hpB.1
  have hadj_fB : fB.adjoint ∘L fB = B.1 := by rw [hpB.2.2]; exact hpB.2.1
  have hnorm_fA : ∀ i, f A (μ i) * star (f A (μ i)) = (μ i : ℂ) := by
    intro i
    have hmem := eigenvalues_mem_spectrum_real A rfl i
    have hμ0 : 0 ≤ μ i := spectrum_nonneg_of_nonneg A.nonneg hmem
    rw [← starRingEnd_apply (f A (μ i)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hf A (μ i) hmem, Real.sq_sqrt hμ0]
  have hfA_eig : ∀ i, fA.adjoint (b i) = star (f A (μ i)) • b i := by
    intro i
    rw [hfA_adj]
    exact opFun_apply_of_apply_eq_smul (fun t ↦ star (f A t)) (hsym.apply_eigenvectorBasis rfl i)
  have h_eq_sum : ∀ i : Fin (Module.finrank ℂ H),
      ∑ j : Fin (Module.finrank ℂ H),
        (μ i - μ j) * ‖⟪b j, fB.adjoint (b i)⟫_ℂ‖ ^ 2 = 0 := by
    intro i
    have hlhs : ⟪b i, generalSeqProd f A B (b i)⟫_ℂ =
        ((μ i * ‖fB.adjoint (b i)‖ ^ 2 : ℝ) : ℂ) := by
      calc ⟪b i, generalSeqProd f A B (b i)⟫_ℂ
          = ⟪b i, fA (B.1 (fA.adjoint (b i)))⟫_ℂ := rfl
        _ = ⟪fA.adjoint (b i), B.1 (fA.adjoint (b i))⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left fA (B.1 (fA.adjoint (b i))) (b i)).symm
        _ = ⟪star (f A (μ i)) • b i, B.1 (star (f A (μ i)) • b i)⟫_ℂ := by
              rw [hfA_eig i]
        _ = (f A (μ i) * star (f A (μ i))) * ⟪b i, B.1 (b i)⟫_ℂ := by
              rw [map_smul, inner_smul_left, inner_smul_right, ← starRingEnd_apply,
                starRingEnd_self_apply]
              ring
        _ = (μ i : ℂ) * ⟪b i, (fB ∘L fB.adjoint) (b i)⟫_ℂ := by
              rw [hnorm_fA i, hfB_self]
        _ = (μ i : ℂ) * ⟪fB.adjoint (b i), fB.adjoint (b i)⟫_ℂ := by
              rw [ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.adjoint_inner_left fB (fB.adjoint (b i)) (b i)]
        _ = ((μ i * ‖fB.adjoint (b i)‖ ^ 2 : ℝ) : ℂ) := by
              rw [inner_self_eq_norm_sq_to_K]
              push_cast
              rfl
    have hrhs : ⟪b i, generalSeqProd f B A (b i)⟫_ℂ =
        ∑ j : Fin (Module.finrank ℂ H),
          ((μ j * ‖⟪b j, fB.adjoint (b i)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      let v : H := fB.adjoint (b i)
      have hv_exp : v = ∑ j, ⟪b j, v⟫_ℂ • b j := (b.sum_repr' v).symm
      have hAv : A.1 v = ∑ j, (⟪b j, v⟫_ℂ * (μ j : ℂ)) • b j := by
        conv_lhs => rw [hv_exp, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hbj : A.1 (b j) = (μ j : ℂ) • b j := hsym.apply_eigenvectorBasis rfl j
        rw [map_smul, hbj, smul_smul]
      calc ⟪b i, generalSeqProd f B A (b i)⟫_ℂ
          = ⟪b i, fB (A.1 v)⟫_ℂ := rfl
        _ = ⟪v, A.1 v⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left fB (A.1 v) (b i)).symm
        _ = ∑ j, ⟪v, (⟪b j, v⟫_ℂ * (μ j : ℂ)) • b j⟫_ℂ := by
              rw [hAv, inner_sum]
        _ = ∑ j, ((μ j * ‖⟪b j, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [inner_smul_right, (inner_conj_symm v (b j)).symm, mul_comm (⟪b j, v⟫_ℂ),
                mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              push_cast
              ring
    have hc_eq : ((μ i * ‖fB.adjoint (b i)‖ ^ 2 : ℝ) : ℂ) =
        ∑ j : Fin (Module.finrank ℂ H),
          ((μ j * ‖⟪b j, fB.adjoint (b i)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hlhs, ← hrhs, hcomm]
    have hre := congrArg Complex.re hc_eq
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [← b.sum_sq_norm_inner_right (fB.adjoint (b i)), Finset.mul_sum] at hre
    have hsub : ∑ j, μ i * ‖⟪b j, fB.adjoint (b i)⟫_ℂ‖ ^ 2 -
        ∑ j, μ j * ‖⟪b j, fB.adjoint (b i)⟫_ℂ‖ ^ 2 = 0 := sub_eq_zero.mpr hre
    rw [← Finset.sum_sub_distrib] at hsub
    simpa only [← sub_mul] using hsub
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a hcard
    have hgt : ∀ i l : Fin (Module.finrank ℂ H), μ i = a → a < μ l →
        ⟪b l, fB.adjoint (b i)⟫_ℂ = 0 ∧ ⟪b l, fB (b i)⟫_ℂ = 0 := by
      intro i l hi hl
      let S_l := Finset.univ.filter (fun m : Fin (Module.finrank ℂ H) ↦ μ l < μ m)
      let S_a := Finset.univ.filter (fun m : Fin (Module.finrank ℂ H) ↦ a < μ m)
      have hss : S_l ⊂ S_a := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩, by simp [S_l]⟩
        · intro m hm
          rw [Finset.mem_filter] at hm ⊢
          exact ⟨hm.1, hl.trans hm.2⟩
      have hlt : S_l.card < k := hcard ▸ Finset.card_lt_card hss
      have hrec := ih S_l.card hlt (μ l) rfl l i rfl (by change μ i < μ l; rwa [hi])
      have h1 : ⟪b l, fB.adjoint (b i)⟫_ℂ = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (fB (b l)) (b i),
          hrec.2, map_zero]
      have h2 : ⟪b l, fB (b i)⟫_ℂ = 0 := by
        have hadj2 : fB.adjoint.adjoint = fB := ContinuousLinearMap.adjoint_adjoint fB
        calc ⟪b l, fB (b i)⟫_ℂ
            = ⟪b l, fB.adjoint.adjoint (b i)⟫_ℂ := by rw [hadj2]
          _ = ⟪fB.adjoint (b l), b i⟫_ℂ := ContinuousLinearMap.adjoint_inner_right fB.adjoint _ _
          _ = star ⟪b i, fB.adjoint (b l)⟫_ℂ := (inner_conj_symm _ _).symm
          _ = 0 := by rw [hrec.1, star_zero]
      exact ⟨h1, h2⟩
    have hlt_adj : ∀ i j : Fin (Module.finrank ℂ H), μ i = a → μ j < a →
        ⟪b j, fB.adjoint (b i)⟫_ℂ = 0 := by
      intro i j hi hj
      have hsum0 : ∑ l, (if μ l ≤ a then (a - μ l) * ‖⟪b l, fB.adjoint (b i)⟫_ℂ‖ ^ 2 else 0) =
          0 := by
        conv_rhs => rw [← h_eq_sum i]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hi]
        by_cases hl : μ l ≤ a
        · simp [hl]
        · simp [hl, (hgt i l hi (lt_of_not_ge hl)).1]
      have hnonneg : ∀ l ∈ (Finset.univ : Finset (Fin (Module.finrank ℂ H))),
          0 ≤ if μ l ≤ a then (a - μ l) * ‖⟪b l, fB.adjoint (b i)⟫_ℂ‖ ^ 2 else 0 := by
        intro l _
        split_ifs with hl
        · exact mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg _)
        · exact le_rfl
      have hterm : (a - μ j) * ‖⟪b j, fB.adjoint (b i)⟫_ℂ‖ ^ 2 = 0 := by
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0 j (Finset.mem_univ j)
        simpa only [hj.le, ite_true] using h0
      rcases mul_eq_zero.mp hterm with hdiff | hnorm
      · exact absurd (sub_eq_zero.mp hdiff) hj.ne'
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    let S : Finset (Fin (Module.finrank ℂ H)) := Finset.univ.filter (fun l ↦ μ l = a)
    have hnorm_eq : ∑ i ∈ S, ‖fB.adjoint (b i)‖ ^ 2 = ∑ i ∈ S, ‖fB (b i)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : (‖fB.adjoint (b i)‖ : ℂ) ^ 2 = ⟪b i, B.1 (b i)⟫_ℂ := by
        rw [← hfB_self, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_left fB, inner_self_eq_norm_sq_to_K]
        rfl
      have h2 : (‖fB (b i)‖ : ℂ) ^ 2 = ⟪b i, B.1 (b i)⟫_ℂ := by
        rw [← hadj_fB, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_left fB.adjoint,
          ContinuousLinearMap.adjoint_adjoint, inner_self_eq_norm_sq_to_K]
        rfl
      exact_mod_cast (h1.trans h2.symm)
    have hsum_adj : ∑ i ∈ S, ‖fB.adjoint (b i)‖ ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, ‖⟪b j, fB.adjoint (b i)⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' : μ i = a := (Finset.mem_filter.mp hi).2
      rw [← b.sum_sq_norm_inner_right (fB.adjoint (b i))]
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
      have hj' : μ j ≠ a := fun heq ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
      rcases lt_or_gt_of_ne hj' with hlt | hgt'
      · rw [hlt_adj i j hi' hlt, norm_zero, sq, mul_zero]
      · rw [(hgt i j hi' hgt').1, norm_zero, sq, mul_zero]
    have hsum_swap : ∑ i ∈ S, ∑ j ∈ S, ‖⟪b j, fB.adjoint (b i)⟫_ℂ‖ ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, ‖⟪b j, fB (b i)⟫_ℂ‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (fB (b i)) (b j),
        RCLike.norm_conj]
    have hsum_fB : ∑ i ∈ S, ‖fB (b i)‖ ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, ‖⟪b j, fB (b i)⟫_ℂ‖ ^ 2 +
        ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, ‖⟪b j, fB (b i)⟫_ℂ‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← b.sum_sq_norm_inner_right (fB (b i)), ← Finset.sum_sdiff (Finset.subset_univ S),
        add_comm]
    have hrem : ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, ‖⟪b j, fB (b i)⟫_ℂ‖ ^ 2 = 0 := by
      linarith [hnorm_eq, hsum_adj, hsum_swap, hsum_fB]
    have hrem_zero := (Finset.sum_eq_zero_iff_of_nonneg
      fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _).mp hrem
    intro i j hi hj
    refine ⟨hlt_adj i j hi hj, ?_⟩
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hj_sdiff : j ∈ Finset.univ \ S := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ j, fun hjS ↦ hj.ne (Finset.mem_filter.mp hjS).2⟩
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp
      (hrem_zero i hiS) j hj_sdiff
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hinner)

/-- **Generalized Gudder–Nagy commutativity theorem**: under `SeqCondI`,
`generalSeqProd f A B = generalSeqProd f B A ↔ Commute A.1 B.1`. -/
theorem generalSeqProd_comm_iff {f : HilbertEffect H → ℝ → ℂ} (hf : SeqCondI f)
    {A B : HilbertEffect H} :
    generalSeqProd f A B = generalSeqProd f B A ↔ Commute A.1 B.1 := by
  refine ⟨fun hcomm ↦ ?_, generalSeqProd_comm_of_commute hf⟩
  let hsym := A.isSelfAdjoint.isSymmetric
  let b := hsym.eigenvectorBasis rfl
  let μ := hsym.eigenvalues rfl
  let fB := opFun (f B) B
  have hpB := lemma1_1_part1 hf B
  have hfB_self : fB ∘L fB.adjoint = B.1 := by rw [hpB.2.2]; exact hpB.1
  have hvanish := generalSeqProd_comm_induction hf hcomm
  have hne_adj : ∀ i j : Fin (Module.finrank ℂ H), μ i ≠ μ j →
      ⟪b j, fB.adjoint (b i)⟫_ℂ = 0 := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hrec := hvanish _ (μ j) rfl j i rfl hlt
      rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm (fB (b j)) (b i),
        hrec.2, map_zero]
    · exact (hvanish _ (μ i) rfl i j rfl hgt).1
  have hB_off : ∀ i j : Fin (Module.finrank ℂ H), μ i ≠ μ j → ⟪b i, B.1 (b j)⟫_ℂ = 0 := by
    intro i j hne
    rw [← hfB_self, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left fB,
      ← b.sum_inner_mul_inner]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hli : μ l = μ i
    · have hlj : μ l ≠ μ j := hli ▸ hne
      rw [hne_adj j l hlj.symm, mul_zero]
    · rw [← inner_conj_symm (fB.adjoint (b i)) (b l), hne_adj i l (Ne.symm hli), map_zero,
        zero_mul]
  rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx : x = ∑ j, ⟪b j, x⟫_ℂ • b j := (b.sum_repr' x).symm
  suffices hbasis : ∀ j : Fin (Module.finrank ℂ H),
      (A.1 ∘L B.1) (b j) = (B.1 ∘L A.1) (b j) by
    conv_lhs => rw [hx, map_sum]
    conv_rhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, hbasis j]
  intro j
  rw [← b.sum_repr' ((A.1 ∘L B.1) (b j)), ← b.sum_repr' ((B.1 ∘L A.1) (b j))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have h1 : ⟪b i, (A.1 ∘L B.1) (b j)⟫_ℂ = (μ i : ℂ) * ⟪b i, B.1 (b j)⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left A.1,
      A.adjoint_eq]
    have hbi : A.1 (b i) = (μ i : ℂ) • b i := hsym.apply_eigenvectorBasis rfl i
    rw [hbi, inner_smul_left, Complex.conj_ofReal]
  have h2 : ⟪b i, (B.1 ∘L A.1) (b j)⟫_ℂ = (μ j : ℂ) * ⟪b i, B.1 (b j)⟫_ℂ := by
    have hbj : A.1 (b j) = (μ j : ℂ) • b j := hsym.apply_eigenvectorBasis rfl j
    rw [ContinuousLinearMap.comp_apply, hbj, map_smul, inner_smul_right]
  rw [h1, h2]
  by_cases hij : μ i = μ j
  · rw [hij]
  · rw [hB_off i j hij, mul_zero, mul_zero]

end Commutativity

end

end Papers.arxiv_1009_2593
