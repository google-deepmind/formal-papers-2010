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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Characterization of Generalized Sequential Products and the Liu–Wu Family

This module formalizes the characterization theorem of Shen and Wu (Theorem 1) and the Liu–Wu
non-standard family of sequential products from Liu Weihua, Wu Zhaoqi, and Wu Junde, *Remarks on
the Sequential Products* (`arXiv:1009.2593v1`).

## Main declarations

- `satisfiesSeqAxioms_generalSeqProdEffect`: sufficiency of `SeqCondI` and `SeqCondII` for the
  sequential product axioms `(S1)`–`(S5)`.
- `theorem1`: full equivalence characterizing when `generalSeqProd f` satisfies `(S1)`–`(S5)`.
- `liuWuPowFun`, `liuWuSeqFun`, `liuWuSeqProd`, `satisfiesSeqAxioms_liuWuSeqProd`,
  `liuWuSeqProd_ne_standardSeqProd`: the Liu–Wu sequential product
  `A^{1/2} A^i B A^{-i} A^{1/2}` satisfying `(S1)`–`(S5)` and strictly distinct from
  `standardSeqProd` on `EuclideanSpace ℂ (Fin 2)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1009.2593v1`), lines 131–138
(Liu–Wu sequential product) and lines 163–179 (Theorem 1).
-/

public section

namespace Papers.arxiv_1009_2593

open QuantumLogic
open scoped InnerProductSpace ComplexOrder HilbertEffect

noncomputable section

section Theorem1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Backward direction of Theorem 1: if `f` satisfies `SeqCondI` and `SeqCondII`, then
`generalSeqProdEffect f hf1` satisfies the sequential product axioms `(S1)`–`(S5)`. -/
theorem satisfiesSeqAxioms_generalSeqProdEffect {f : HilbertEffect H → ℝ → ℂ}
    (hf1 : SeqCondI f) (hf2 : SeqCondII f) :
    SatisfiesSeqAxioms (generalSeqProdEffect f hf1) := by
  refine (satisfiesSeqAxioms_def _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B C hBC
    let BC : HilbertEffect H := ⟨B.1 + C.1, add_nonneg B.nonneg C.nonneg, hBC⟩
    have hsum : (generalSeqProdEffect f hf1 A B).1 + (generalSeqProdEffect f hf1 A C).1 =
        (generalSeqProdEffect f hf1 A BC).1 := by
      simp only [coe_generalSeqProdEffect, generalSeqProd_def]
      change opFun (f A) A ∘L B.1 ∘L (opFun (f A) A).adjoint +
          opFun (f A) A ∘L C.1 ∘L (opFun (f A) A).adjoint =
        opFun (f A) A ∘L (B.1 + C.1) ∘L (opFun (f A) A).adjoint
      rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    exact ⟨hsum ▸ (generalSeqProdEffect f hf1 A BC).le_one, hsum⟩
  · intro A
    apply HilbertEffect.ext
    rw [coe_generalSeqProdEffect, generalSeqProd_def]
    by_cases hH : Subsingleton H
    · exact Subsingleton.elim _ _
    · have _inst : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
      have h1_spec : (1 : ℝ) ∈ spectrum ℝ (1 : HilbertEffect H).1 := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, one_smul, HilbertEffect.coe_one,
          sub_self]
        exact not_isUnit_zero
      have hnorm : ‖f 1 1‖ = 1 := by simpa using hf1 1 1 h1_spec
      have hf1_eq : opFun (f 1) (1 : HilbertEffect H) = f 1 1 • (1 : H →L[ℂ] H) := by
        ext x
        exact opFun_apply_of_apply_eq_smul (f 1) (by simp)
      have hadj_eq : (opFun (f 1) (1 : HilbertEffect H)).adjoint =
          star (f 1 1) • (1 : H →L[ℂ] H) := by
        rw [hf1_eq, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_one]
      rw [hadj_eq, hf1_eq, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
        ← starRingEnd_apply, mul_comm ((starRingEnd ℂ) (f 1 1)) (f 1 1), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one, one_smul]
  · intro A B hAB
    have hpA := lemma1_1_part1 hf1 A
    have hpB := lemma1_1_part1 hf1 B
    let fA := opFun (f A) A
    let fB := opFun (f B) B
    let X : H →L[ℂ] H := fA ∘L fB.adjoint
    have hXX : X * star X = 0 := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
      calc X ∘L X.adjoint
          = (fA ∘L fB.adjoint) ∘L (fB ∘L fA.adjoint) := by
              simp [X, ContinuousLinearMap.adjoint_comp]
        _ = fA ∘L (fB.adjoint ∘L fB) ∘L fA.adjoint := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = fA ∘L B.1 ∘L fA.adjoint := by
              have hBB : fB.adjoint ∘L fB = B.1 := by rw [hpB.2.2]; exact hpB.2.1
              rw [hBB]
        _ = 0 := congrArg Subtype.val hAB
    have hX0 : X = 0 := by
      have hC : ‖X * star X‖ = ‖X‖ * ‖X‖ := by
        simpa [← sq] using CStarRing.norm_self_mul_star (x := X)
      rw [hXX, norm_zero] at hC
      exact norm_eq_zero.mp (mul_self_eq_zero.mp hC.symm)
    have hXadj0 : fB ∘L fA.adjoint = 0 := by
      have := congrArg ContinuousLinearMap.adjoint hX0
      simpa [X, ContinuousLinearMap.adjoint_comp] using this
    have hBA : generalSeqProd f B A = 0 := by
      have hAA : fA.adjoint ∘L fA = A.1 := by rw [hpA.2.2]; exact hpA.2.1
      calc generalSeqProd f B A
          = fB ∘L (fA.adjoint ∘L fA) ∘L fB.adjoint := by rw [generalSeqProd_def, hAA]
        _ = (fB ∘L fA.adjoint) ∘L (fA ∘L fB.adjoint) := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = 0 := by rw [hXadj0, ContinuousLinearMap.zero_comp]
    rw [hAB]
    symm
    apply HilbertEffect.ext
    rw [coe_generalSeqProdEffect, hBA, HilbertEffect.coe_zero]
  · intro A B hcomm
    have hcomm' : generalSeqProd f A B = generalSeqProd f B A := congrArg Subtype.val hcomm
    have hAB : Commute A.1 B.1 := (generalSeqProd_comm_iff hf1).mp hcomm'
    refine ⟨?_, fun C ↦ ?_⟩
    · apply HilbertEffect.ext
      rw [coe_generalSeqProdEffect, coe_generalSeqProdEffect]
      exact (generalSeqProd_comm_iff hf1).mpr
        ((Commute.one_right A.1).sub_right hAB)
    · obtain ⟨ξ, hξ, hPQ⟩ := hf2 A B hAB
      let AB := HilbertEffect.commMul A B hAB
      have hsAB : generalSeqProdEffect f hf1 A B = AB := by
        apply HilbertEffect.ext
        exact generalSeqProd_eq_mul_of_commute hf1 hAB
      have hξ_mul : ξ * star ξ = 1 := by
        rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ, one_pow,
          Complex.ofReal_one]
      have hPQ_adj : (opFun (f A) A ∘L opFun (f B) B).adjoint =
          star ξ • (opFun (f AB) AB).adjoint := by
        rw [hPQ, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
          ContinuousLinearMap.star_eq_adjoint]
      apply HilbertEffect.ext
      rw [hsAB]
      calc (generalSeqProdEffect f hf1 A (generalSeqProdEffect f hf1 B C)).1
          = (opFun (f A) A ∘L opFun (f B) B) ∘L C.1 ∘L
              (opFun (f A) A ∘L opFun (f B) B).adjoint := by
                simp only [coe_generalSeqProdEffect, generalSeqProd_def,
                  ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
        _ = (ξ • opFun (f AB) AB) ∘L C.1 ∘L (star ξ • (opFun (f AB) AB).adjoint) := by
              rw [hPQ_adj, hPQ]
        _ = (ξ * star ξ) • (opFun (f AB) AB ∘L C.1 ∘L (opFun (f AB) AB).adjoint) := by
              simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
                mul_comm (star ξ) ξ]
        _ = (generalSeqProdEffect f hf1 AB C).1 := by
              rw [hξ_mul, one_smul, coe_generalSeqProdEffect, generalSeqProd_def]
  · intro A B C hCA hCB
    have hCA' : Commute C.1 A.1 :=
      (generalSeqProd_comm_iff hf1).mp (congrArg Subtype.val hCA)
    have hCB' : Commute C.1 B.1 :=
      (generalSeqProd_comm_iff hf1).mp (congrArg Subtype.val hCB)
    refine ⟨?_, fun hAB ↦ ?_⟩
    · apply HilbertEffect.ext
      rw [coe_generalSeqProdEffect, coe_generalSeqProdEffect]
      refine (generalSeqProd_comm_iff hf1).mpr ?_
      have hfA_comm : Commute C.1 (opFun (f A) A) := (commute_opFun (f A) hCA'.symm).symm
      have hfA_adj : Commute C.1 (opFun (f A) A).adjoint := by
        rw [(lemma1_1_part1 hf1 A).2.2]
        exact (commute_opFun (fun t ↦ star (f A t)) hCA'.symm).symm
      rw [coe_generalSeqProdEffect, generalSeqProd_def, ← ContinuousLinearMap.mul_def,
        ← ContinuousLinearMap.mul_def]
      exact (hfA_comm.mul_right hCB').mul_right hfA_adj
    · apply HilbertEffect.ext
      rw [coe_generalSeqProdEffect, coe_generalSeqProdEffect]
      exact (generalSeqProd_comm_iff hf1).mpr (hCA'.add_right hCB')

omit [FiniteDimensional ℂ H] in
private lemma rankOne_self_eq_imp_exists_smul {P Q : H →L[ℂ] H}
    (h : ∀ v : H, InnerProductSpace.rankOne ℂ (P v) (P v) =
      InnerProductSpace.rankOne ℂ (Q v) (Q v)) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ P = ξ • Q := by
  have hnorm : ∀ v : H, ‖P v‖ = ‖Q v‖ := by
    intro v
    have hn := congrArg norm (h v)
    rw [InnerProductSpace.norm_rankOne, InnerProductSpace.norm_rankOne, ← sq, ← sq] at hn
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn
  have hpt : ∀ v : H, Q v ≠ 0 → ∃ c : ℂ, ‖c‖ = 1 ∧ P v = c • Q v := by
    intro v hQv
    have happ := DFunLike.congr_fun (h v) (Q v)
    simp only [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K] at happ
    have hQ2 : (‖Q v‖ : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hQv))
    have hin : ⟪P v, Q v⟫_ℂ ≠ 0 := by
      intro hin0
      rw [hin0, zero_smul] at happ
      exact absurd happ.symm (smul_ne_zero hQ2 hQv)
    let c : ℂ := ((‖Q v‖ : ℂ) ^ 2) / ⟪P v, Q v⟫_ℂ
    have hPv : P v = c • Q v := by
      have := congrArg (fun x : H ↦ (⟪P v, Q v⟫_ℂ)⁻¹ • x) happ
      simpa [c, smul_smul, hin, div_eq_mul_inv, mul_comm] using this
    have hc : ‖c‖ = 1 := by
      have hn := congrArg norm hPv
      rw [norm_smul, hnorm v] at hn
      exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hQv) (by simpa using hn.symm)
    exact ⟨c, hc, hPv⟩
  by_cases hQ : Q = 0
  · refine ⟨1, norm_one, ?_⟩
    rw [hQ, smul_zero]
    ext v
    have hn : ‖P v‖ = 0 := by rw [hnorm v, hQ, zero_apply, norm_zero]
    exact norm_eq_zero.mp hn
  · have hex : ∃ v₀ : H, Q v₀ ≠ 0 := by
      by_contra! hall
      exact hQ (ContinuousLinearMap.ext hall)
    obtain ⟨v₀, hv₀⟩ := hex
    obtain ⟨ξ, hξ, hPv₀⟩ := hpt v₀ hv₀
    refine ⟨ξ, hξ, ContinuousLinearMap.ext fun w ↦ ?_⟩
    by_cases hdep : ∃ r : ℂ, Q w = r • Q v₀
    · obtain ⟨r, hr⟩ := hdep
      have hker : Q (w - r • v₀) = 0 := by rw [map_sub, map_smul, hr, sub_self]
      have hPker : P (w - r • v₀) = 0 := by
        rw [← norm_eq_zero, hnorm, hker, norm_zero]
      rw [map_sub, map_smul, sub_eq_zero] at hPker
      rw [smul_apply, hPker, hPv₀, hr, smul_comm]
    · have hQw : Q w ≠ 0 := fun hz ↦ hdep ⟨0, by rw [hz, zero_smul]⟩
      have hQsum : Q (v₀ + w) ≠ 0 := by
        intro hz
        rw [map_add, add_eq_zero_iff_eq_neg] at hz
        exact hdep ⟨-1, by rw [hz, neg_one_smul, neg_neg]⟩
      obtain ⟨η, _, hPw⟩ := hpt w hQw
      obtain ⟨ζ, _, hPsum⟩ := hpt (v₀ + w) hQsum
      have hlin : (ζ - η) • Q w = (ξ - ζ) • Q v₀ := by
        have h1 : P v₀ + P w = P (v₀ + w) := (map_add P v₀ w).symm
        rw [hPv₀, hPw, hPsum, map_add, smul_add] at h1
        have h2 : ζ • Q w - η • Q w = ξ • Q v₀ - ζ • Q v₀ := by
          calc ζ • Q w - η • Q w
              = (ζ • Q v₀ + ζ • Q w) - ζ • Q v₀ - η • Q w := by abel
            _ = (ξ • Q v₀ + η • Q w) - ζ • Q v₀ - η • Q w := by rw [← h1]
            _ = ξ • Q v₀ - ζ • Q v₀ := by abel
        simpa only [sub_smul] using h2
      have hζη : ζ - η = 0 := by
        by_contra hne
        have hqw : Q w = ((ζ - η)⁻¹ * (ξ - ζ)) • Q v₀ := by
          calc Q w = (ζ - η)⁻¹ • ((ζ - η) • Q w) := by
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
            _ = (ζ - η)⁻¹ • ((ξ - ζ) • Q v₀) := by rw [hlin]
            _ = ((ζ - η)⁻¹ * (ξ - ζ)) • Q v₀ := by rw [smul_smul]
        exact hdep ⟨_, hqw⟩
      rw [hζη, zero_smul, eq_comm, smul_eq_zero] at hlin
      have hξζ : ξ - ζ = 0 := hlin.resolve_right hv₀
      have hηξ : η = ξ := (sub_eq_zero.mp hζη).symm.trans (sub_eq_zero.mp hξζ).symm
      rw [smul_apply, hPw, hηξ]

/-- **Theorem 1** (Shen–Wu characterization, `main.tex:163-179`): a generalized sequential
product `generalSeqProd f` admits an implementation satisfying the sequential product axioms
`(S1)`–`(S5)` on `E(H)` if and only if `f` satisfies `SeqCondI f` and `SeqCondII f`. -/
theorem theorem1 (f : HilbertEffect H → ℝ → ℂ) :
    (∃ s : HilbertEffect H → HilbertEffect H → HilbertEffect H,
      (∀ A B : HilbertEffect H, (s A B).1 = generalSeqProd f A B) ∧
      SatisfiesSeqAxioms s) ↔ SeqCondI f ∧ SeqCondII f := by
  refine ⟨?_, fun ⟨hf1, hf2⟩ ↦ ⟨generalSeqProdEffect f hf1,
    fun _ _ ↦ rfl, satisfiesSeqAxioms_generalSeqProdEffect hf1 hf2⟩⟩
  rintro ⟨s, hs_eq, hs_ax⟩
  by_cases hH : Subsingleton H
  · refine ⟨fun A t ht ↦ ?_, fun A B hAB ↦ ⟨1, norm_one, Subsingleton.elim _ _⟩⟩
    rw [spectrum.mem_iff] at ht
    exact False.elim (ht (isUnit_of_subsingleton _))
  · have _inst : Nontrivial H := not_subsingleton_iff_nontrivial.mp hH
    obtain ⟨S, hEA, hsprod⟩ :=
      (satisfiesSeqAxioms_iff_sequentialEffectAlgebra s).mp hs_ax
    have hf1 : SeqCondI f := by
      intro A t ht
      have h1_eq : @One.one _ S.toEffectAlgebra.toOne = (1 : HilbertEffect H) :=
        congrArg (fun E : EffectAlgebra (HilbertEffect H) ↦ @One.one _ E.toOne) hEA
      have hsA1 : s A 1 = A := by
        have h0 := S.sprod_one A
        rw [hsprod] at h0
        have h0' : s A (@One.one _ S.toEffectAlgebra.toOne) = A := h0
        rwa [h1_eq] at h0'
      have hprod1 : opFun (f A) A ∘L (opFun (f A) A).adjoint = A.1 := by
        have hval := congrArg Subtype.val hsA1
        rw [hs_eq A 1, generalSeqProd_def, HilbertEffect.coe_one,
          ← ContinuousLinearMap.mul_def (1 : H →L[ℂ] H), one_mul] at hval
        exact hval
      rw [opFun_adjoint, opFun_mul, ← opFun_id_ofReal A, opFun_eq_opFun_iff] at hprod1
      have hspec := hprod1 t ht
      have hre := congrArg Complex.re hspec
      rw [← starRingEnd_apply (f A t), Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re, Complex.ofReal_re] at hre
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hre)
    refine ⟨hf1, fun A B hAB ↦ ?_⟩
    have hsAB_comm : s A B = s B A := by
      apply HilbertEffect.ext
      rw [hs_eq, hs_eq]
      exact generalSeqProd_comm_of_commute hf1 hAB
    have hsAB_eq : s A B = HilbertEffect.commMul A B hAB := by
      apply HilbertEffect.ext
      rw [hs_eq, HilbertEffect.coe_commMul]
      exact generalSeqProd_eq_mul_of_commute hf1 hAB
    have hs4 := (((satisfiesSeqAxioms_def s).mp hs_ax).2.2.2.1 A B hsAB_comm).2
    let P : H →L[ℂ] H := opFun (f A) A ∘L opFun (f B) B
    let Q : H →L[ℂ] H :=
      opFun (f (HilbertEffect.commMul A B hAB)) (HilbertEffect.commMul A B hAB)
    have hconj : ∀ C : HilbertEffect H, P ∘L C.1 ∘L P.adjoint = Q ∘L C.1 ∘L Q.adjoint := by
      intro C
      have hC := congrArg Subtype.val (hs4 C)
      rw [hsAB_eq, hs_eq, hs_eq] at hC
      simp only [generalSeqProd_def, ContinuousLinearMap.comp_assoc, hs_eq] at hC
      simpa only [P, Q, ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.comp_assoc] using hC
    refine rankOne_self_eq_imp_exists_smul fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · let c : ℂ := ((‖v‖⁻¹ : ℝ) : ℂ)
      let u : H := c • v
      have hu : ‖u‖ = 1 := by
        simp [u, c, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      let Cu : HilbertEffect H :=
        ⟨InnerProductSpace.rankOne ℂ u u,
          (InnerProductSpace.isStarProjection_rankOne_self hu).mem_Icc⟩
      have hCu := hconj Cu
      have hP : P ∘L Cu.1 ∘L P.adjoint = InnerProductSpace.rankOne ℂ (P u) (P u) := by
        change P ∘L (InnerProductSpace.rankOne ℂ u u ∘L P.adjoint) = _
        rw [InnerProductSpace.rankOne_comp, ContinuousLinearMap.adjoint_adjoint,
          InnerProductSpace.comp_rankOne]
      have hQ : Q ∘L Cu.1 ∘L Q.adjoint = InnerProductSpace.rankOne ℂ (Q u) (Q u) := by
        change Q ∘L (InnerProductSpace.rankOne ℂ u u ∘L Q.adjoint) = _
        rw [InnerProductSpace.rankOne_comp, ContinuousLinearMap.adjoint_adjoint,
          InnerProductSpace.comp_rankOne]
      rw [hP, hQ] at hCu
      have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))
      have hscale : ∀ T : H →L[ℂ] H,
          InnerProductSpace.rankOne ℂ (T u) (T u) =
            (star c * c) • InnerProductSpace.rankOne ℂ (T v) (T v) := by
        intro T
        ext w
        simp only [u, map_smul, InnerProductSpace.rankOne_apply, inner_smul_left,
          smul_apply, smul_smul, ← starRingEnd_apply]
        ring_nf
      rw [hscale P, hscale Q] at hCu
      exact smul_right_injective (H →L[ℂ] H) (mul_ne_zero (star_ne_zero.mpr hc0) hc0) hCu

end Theorem1

section LiuWuCounterexample

/-- Complex power kernel `f_z(u) = exp (z * log u)` for `u > 0`, and `0` for `u ≤ 0`
(`main.tex:133-135`). -/
@[expose] def liuWuPowFun (z : ℂ) (u : ℝ) : ℂ :=
  if u ≤ 0 then 0 else Complex.exp (z * (Real.log u : ℂ))

/-- Definitional equation for `liuWuPowFun`. -/
theorem liuWuPowFun_def (z : ℂ) (u : ℝ) :
    liuWuPowFun z u = if u ≤ 0 then 0 else Complex.exp (z * (Real.log u : ℂ)) := rfl

@[simp]
theorem liuWuPowFun_nonpos (z : ℂ) {u : ℝ} (hu : u ≤ 0) : liuWuPowFun z u = 0 := by
  simp [liuWuPowFun, hu]

theorem liuWuPowFun_zero (z : ℂ) : liuWuPowFun z 0 = 0 :=
  liuWuPowFun_nonpos z le_rfl

theorem liuWuPowFun_pos (z : ℂ) {u : ℝ} (hu : 0 < u) :
    liuWuPowFun z u = Complex.exp (z * (Real.log u : ℂ)) := by
  simp [liuWuPowFun, hu.not_ge]

@[simp]
theorem liuWuPowFun_one (z : ℂ) : liuWuPowFun z 1 = 1 := by
  rw [liuWuPowFun_pos z zero_lt_one, Real.log_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]

theorem liuWuPowFun_mul (z : ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    liuWuPowFun z (a * b) = liuWuPowFun z a * liuWuPowFun z b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp
  rw [liuWuPowFun_pos z (mul_pos ha_pos hb_pos), liuWuPowFun_pos z ha_pos,
    liuWuPowFun_pos z hb_pos, Real.log_mul ha_pos.ne' hb_pos.ne', Complex.ofReal_add,
    mul_add, Complex.exp_add]

@[simp]
theorem star_liuWuPowFun (z : ℂ) (u : ℝ) :
    star (liuWuPowFun z u) = liuWuPowFun (star z) u := by
  by_cases hu : u ≤ 0
  · simp [hu]
  · have hu_pos : 0 < u := lt_of_not_ge hu
    rw [liuWuPowFun_pos z hu_pos, liuWuPowFun_pos (star z) hu_pos]
    change (starRingEnd ℂ) (Complex.exp (z * (Real.log u : ℂ))) = _
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    rfl

private lemma liuWuPowFun_half_add_I_eq (u : ℝ) :
    liuWuPowFun ((1 / 2 : ℂ) + Complex.I) u =
      (Real.sqrt u : ℂ) * liuWuPowFun Complex.I u := by
  by_cases hu : u ≤ 0
  · simp [hu, Real.sqrt_eq_zero_of_nonpos hu]
  · have hu_pos : 0 < u := lt_of_not_ge hu
    have hsqrt : (Real.sqrt u : ℂ) = Complex.exp ((1 / 2 : ℂ) * (Real.log u : ℂ)) := by
      have hre : Real.sqrt u = Real.exp (1 / 2 * Real.log u) := by
        rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
        simp [Real.exp_log hu_pos]
      rw [hre, Complex.ofReal_exp]
      push_cast
      rfl
    rw [liuWuPowFun_pos _ hu_pos, liuWuPowFun_pos _ hu_pos, hsqrt, ← Complex.exp_add, add_mul]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The Liu–Wu functional-calculus kernel `u ↦ u^{1/2 + i}` for `A ◇_1 B` (`main.tex:135-136`). -/
@[expose] def liuWuSeqFun (_ : HilbertEffect H) (u : ℝ) : ℂ :=
  liuWuPowFun ((1 / 2 : ℂ) + Complex.I) u

/-- Definitional equation for `liuWuSeqFun`. -/
theorem liuWuSeqFun_def (A : HilbertEffect H) (u : ℝ) :
    liuWuSeqFun A u = liuWuPowFun ((1 / 2 : ℂ) + Complex.I) u := rfl

@[simp]
theorem norm_liuWuSeqFun (A : HilbertEffect H) {u : ℝ} (hu : 0 ≤ u) :
    ‖liuWuSeqFun A u‖ = Real.sqrt u := by
  rw [liuWuSeqFun_def, liuWuPowFun_half_add_I_eq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg u)]
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · rw [liuWuPowFun_pos Complex.I hu_pos, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
      mul_one]

section LiuWuComplete

variable [CompleteSpace H]

/-- The Liu–Wu kernel satisfies `SeqCondI`. -/
theorem seqCondI_liuWuSeqFun : SeqCondI (liuWuSeqFun (H := H)) :=
  fun A t ht ↦ norm_liuWuSeqFun A (u := t) (spectrum_nonneg_of_nonneg A.nonneg ht)

end LiuWuComplete

section LiuWuFiniteDim

variable [FiniteDimensional ℂ H]

private lemma opFun_comp_opFun_of_commute {g : ℝ → ℂ}
    (hg : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → g (a * b) = g a * g b)
    {A B : HilbertEffect H} (hAB : Commute A.1 B.1) :
    opFun g A ∘L opFun g B = opFun g (HilbertEffect.commMul A B hAB) := by
  let hsym := A.isSelfAdjoint.isSymmetric
  let b := hsym.eigenvectorBasis rfl
  let μ := hsym.eigenvalues rfl
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hx : x = ∑ i, ⟪b i, x⟫_ℂ • b i := (b.sum_repr' x).symm
  suffices hbasis : ∀ i : Fin (Module.finrank ℂ H),
      (opFun g A ∘L opFun g B) (b i) = opFun g (HilbertEffect.commMul A B hAB) (b i) by
    conv_lhs => rw [hx, map_sum]
    conv_rhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, hbasis i]
  intro i
  let a : ℝ := μ i
  let V : Submodule ℂ H := Module.End.eigenspace A.1.toLinearMap (a : ℂ)
  have ha0 : 0 ≤ a := by
    have hAbi : A.1 (b i) = (a : ℂ) • b i := hsym.apply_eigenvectorBasis rfl i
    have hre : a = RCLike.re ⟪b i, A.1 (b i)⟫_ℂ := by
      rw [hAbi, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one i]
      simp [a]
    rw [hre]
    exact A.isPositive.re_inner_nonneg_right (b i)
  have hbi_mem : b i ∈ V := by
    rw [Module.End.mem_eigenspace_iff]
    exact hsym.apply_eigenvectorBasis rfl i
  have hV_inv : ∀ v ∈ V, B.1.toLinearMap v ∈ V := by
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change A.1 (B.1 v) = (a : ℂ) • B.1 v
    calc A.1 (B.1 v)
        = (A.1 ∘L B.1) v := rfl
      _ = (B.1 ∘L A.1) v := by
            rw [← ContinuousLinearMap.mul_def, hAB.eq, ContinuousLinearMap.mul_def]
      _ = B.1 (A.1 v) := rfl
      _ = B.1 ((a : ℂ) • v) := by
            have hv' : A.1 v = (a : ℂ) • v := hv
            rw [hv']
      _ = (a : ℂ) • B.1 v := map_smul B.1 _ v
  let BV : V →ₗ[ℂ] V := B.1.toLinearMap.restrict hV_inv
  have hBV_sym : BV.IsSymmetric := B.isSelfAdjoint.isSymmetric.restrict_invariant hV_inv
  let e := hBV_sym.eigenvectorBasis rfl
  let ν := hBV_sym.eigenvalues rfl
  have hbi_sum : b i = ∑ j, e.repr ⟨b i, hbi_mem⟩ j • (e j : H) := by
    have hsum := e.sum_repr ⟨b i, hbi_mem⟩
    have hval := congrArg Subtype.val hsum
    simpa only [Submodule.coe_sum, SetLike.val_smul] using hval.symm
  have hjoint : ∀ j,
      (opFun g A ∘L opFun g B) (e j : H) =
        opFun g (HilbertEffect.commMul A B hAB) (e j : H) := by
    intro j
    have hAw : A.1 (e j : H) = (a : ℂ) • (e j : H) :=
      Module.End.mem_eigenspace_iff.mp (e j).2
    have hBw : B.1 (e j : H) = (ν j : ℂ) • (e j : H) := by
      have hev : BV (e j) = (ν j : ℂ) • (e j) := hBV_sym.apply_eigenvectorBasis rfl j
      simpa only [BV, LinearMap.restrict_apply, ContinuousLinearMap.coe_coe,
        SetLike.val_smul] using congrArg Subtype.val hev
    have hABw : (HilbertEffect.commMul A B hAB).1 (e j : H) = ((a * ν j : ℝ) : ℂ) • (e j : H) := by
      rw [HilbertEffect.coe_commMul, ContinuousLinearMap.comp_apply, hBw, map_smul, hAw,
        smul_smul]
      push_cast
      ring_nf
    have hν0 : 0 ≤ ν j := by
      have hnorm_ej : ‖(e j : H)‖ = 1 := e.orthonormal.norm_eq_one j
      have hre : ν j = RCLike.re ⟪(e j : H), B.1 (e j : H)⟫_ℂ := by
        rw [hBw, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm_ej]
        simp
      rw [hre]
      exact B.isPositive.re_inner_nonneg_right (e j : H)
    rw [ContinuousLinearMap.comp_apply, opFun_apply_of_apply_eq_smul g hBw, map_smul,
      opFun_apply_of_apply_eq_smul g hAw, smul_smul,
      opFun_apply_of_apply_eq_smul g hABw, hg a (ν j) ha0 hν0, mul_comm]
  conv_lhs => rw [hbi_sum, map_sum]
  conv_rhs => rw [hbi_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, hjoint j]

/-- The Liu–Wu kernel satisfies `SeqCondII` (with phase `ξ = 1`). -/
theorem seqCondII_liuWuSeqFun : SeqCondII (liuWuSeqFun (H := H)) := by
  intro A B hAB
  refine ⟨1, norm_one, ?_⟩
  rw [one_smul]
  exact opFun_comp_opFun_of_commute
    (fun a b ha hb ↦ liuWuPowFun_mul ((1 / 2 : ℂ) + Complex.I) ha hb) hAB

/-- The Liu–Wu non-standard sequential product `A ◇_1 B = A^{1/2} A^i B A^{-i} A^{1/2}` on
`E(H)` (`main.tex:135-136`). -/
@[expose] def liuWuSeqProd (A B : HilbertEffect H) : HilbertEffect H :=
  generalSeqProdEffect liuWuSeqFun (seqCondI_liuWuSeqFun (H := H)) A B

/-- Definitional equation for `liuWuSeqProd`. -/
theorem liuWuSeqProd_def (A B : HilbertEffect H) :
    (liuWuSeqProd A B).1 = generalSeqProd liuWuSeqFun A B := rfl

@[simp]
theorem coe_liuWuSeqProd (A B : HilbertEffect H) :
    (liuWuSeqProd A B : H →L[ℂ] H) = generalSeqProd liuWuSeqFun A B := rfl

/-- Explicit power representation `liuWuSeqProd A B = A^{1/2} A^i B A^{-i} A^{1/2}`. -/
theorem liuWuSeqProd_eq_liuWuPowFun (A B : HilbertEffect H) :
    (liuWuSeqProd A B).1 =
      CFC.sqrt A.1 ∘L opFun (liuWuPowFun Complex.I) A ∘L B.1 ∘L
        opFun (liuWuPowFun (-Complex.I)) A ∘L CFC.sqrt A.1 := by
  have hsqrt : opFun (fun t ↦ (Real.sqrt t : ℂ)) A = CFC.sqrt A.1 := by
    rw [opFun_ofReal Real.sqrt A, ← cfcₙ_eq_cfc, ← CFC.sqrt_eq_real_sqrt A.1 A.nonneg]
  have hfA : opFun (liuWuSeqFun A) A = CFC.sqrt A.1 ∘L opFun (liuWuPowFun Complex.I) A := by
    rw [← hsqrt, opFun_mul]
    exact opFun_eq_of_eqOn fun t _ ↦ liuWuPowFun_half_add_I_eq t
  have hfA_adj : (opFun (liuWuSeqFun A) A).adjoint =
      opFun (liuWuPowFun (-Complex.I)) A ∘L CFC.sqrt A.1 := by
    rw [hfA, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_cfcSqrt,
      opFun_adjoint]
    have hstar : opFun (fun t ↦ star (liuWuPowFun Complex.I t)) A =
        opFun (liuWuPowFun (-Complex.I)) A := by
      refine opFun_eq_of_eqOn fun t _ ↦ ?_
      rw [star_liuWuPowFun]
      simp
    rw [hstar]
  rw [coe_liuWuSeqProd, generalSeqProd_def, hfA_adj, hfA]
  simp only [ContinuousLinearMap.comp_assoc]

/-- The Liu–Wu sequential product satisfies all sequential product axioms `(S1)`–`(S5)`
(`main.tex:136-138`). -/
theorem satisfiesSeqAxioms_liuWuSeqProd :
    SatisfiesSeqAxioms (liuWuSeqProd (H := H)) :=
  satisfiesSeqAxioms_generalSeqProdEffect seqCondI_liuWuSeqFun seqCondII_liuWuSeqFun

/-- Diagonal effect `diag(1, exp (-π / 2))` on `EuclideanSpace ℂ (Fin 2)`. -/
@[expose] def finTwoDiagA0 : HilbertEffect (EuclideanSpace ℂ (Fin 2)) :=
  ⟨InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (Fin 2) ℂ 0)
      (EuclideanSpace.basisFun (Fin 2) ℂ 0) +
    (Real.exp (-Real.pi / 2) : ℂ) •
      InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (Fin 2) ℂ 1)
        (EuclideanSpace.basisFun (Fin 2) ℂ 1),
    by
      let e0 := EuclideanSpace.basisFun (Fin 2) ℂ 0
      let e1 := EuclideanSpace.basisFun (Fin 2) ℂ 1
      have h0 : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
          InnerProductSpace.rankOne ℂ e0 e0 :=
        ContinuousLinearMap.nonneg_iff_isPositive.mpr
          (InnerProductSpace.isPositive_rankOne_self e0)
      have h1 : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
          (Real.exp (-Real.pi / 2) : ℂ) • InnerProductSpace.rankOne ℂ e1 e1 := by
        rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
        refine ⟨?_, fun x ↦ ?_⟩
        · rw [IsSelfAdjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
            InnerProductSpace.adjoint_rankOne, Complex.star_def, Complex.conj_ofReal]
        · rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply,
            InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_left,
            Complex.conj_ofReal, mul_comm ((starRingEnd ℂ) ⟪e1, x⟫_ℂ) ⟪e1, x⟫_ℂ,
            Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
            RCLike.re_to_complex, Complex.ofReal_re]
          exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      exact add_nonneg h0 h1,
    by
      let e0 := EuclideanSpace.basisFun (Fin 2) ℂ 0
      let e1 := EuclideanSpace.basisFun (Fin 2) ℂ 1
      let d : ℝ := Real.exp (-Real.pi / 2)
      change InnerProductSpace.rankOne ℂ e0 e0 +
          (d : ℂ) • InnerProductSpace.rankOne ℂ e1 e1 ≤ 1
      have hsum : InnerProductSpace.rankOne ℂ e0 e0 + InnerProductSpace.rankOne ℂ e1 e1 =
          (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
        ext1 x
        rw [add_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
          one_apply_eq_self]
        have hrepr := (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr' x
        rw [Fin.sum_univ_two] at hrepr
        exact hrepr
      have hd1 : d ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
      have hsub : (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ≤
          ((1 - d : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e1 e1 := by
        rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
        refine ⟨?_, fun x ↦ ?_⟩
        · rw [IsSelfAdjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
            InnerProductSpace.adjoint_rankOne, Complex.star_def, Complex.conj_ofReal]
        · rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply,
            InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_left,
            Complex.conj_ofReal, mul_comm ((starRingEnd ℂ) ⟪e1, x⟫_ℂ) ⟪e1, x⟫_ℂ,
            Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul,
            RCLike.re_to_complex, Complex.ofReal_re]
          exact mul_nonneg (sub_nonneg.mpr hd1) (sq_nonneg _)
      rw [← sub_nonneg, ← hsum]
      have hdiff : (InnerProductSpace.rankOne ℂ e0 e0 + InnerProductSpace.rankOne ℂ e1 e1) -
          (InnerProductSpace.rankOne ℂ e0 e0 + (d : ℂ) • InnerProductSpace.rankOne ℂ e1 e1) =
          ((1 - d : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ e1 e1 := by
        rw [add_sub_add_left_eq_sub, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      rw [hdiff]
      exact hsub⟩

/-- Definitional equation for the operator underlying `finTwoDiagA0`. -/
theorem coe_finTwoDiagA0 :
    (finTwoDiagA0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (Fin 2) ℂ 0)
        (EuclideanSpace.basisFun (Fin 2) ℂ 0) +
      (Real.exp (-Real.pi / 2) : ℂ) •
        InnerProductSpace.rankOne ℂ (EuclideanSpace.basisFun (Fin 2) ℂ 1)
          (EuclideanSpace.basisFun (Fin 2) ℂ 1) := rfl

/-- Rank-one projection effect `(1 / √2)(e₀ + e₁) ⊗ (1 / √2)(e₀ + e₁)` on
`EuclideanSpace ℂ (Fin 2)`. -/
@[expose] def finTwoProjB0 : HilbertEffect (EuclideanSpace ℂ (Fin 2)) :=
  ⟨InnerProductSpace.rankOne ℂ
      (((Real.sqrt 2)⁻¹ : ℂ) •
        (EuclideanSpace.basisFun (Fin 2) ℂ 0 + EuclideanSpace.basisFun (Fin 2) ℂ 1))
      (((Real.sqrt 2)⁻¹ : ℂ) •
        (EuclideanSpace.basisFun (Fin 2) ℂ 0 + EuclideanSpace.basisFun (Fin 2) ℂ 1)),
    by
      have hunit : ‖(((Real.sqrt 2)⁻¹ : ℂ) •
          (EuclideanSpace.basisFun (Fin 2) ℂ 0 + EuclideanSpace.basisFun (Fin 2) ℂ 1))‖ = 1 := by
        let e0 := EuclideanSpace.basisFun (Fin 2) ℂ 0
        let e1 := EuclideanSpace.basisFun (Fin 2) ℂ 1
        have horth : ⟪e0, e1⟫_ℂ = 0 := by
          dsimp only [e0, e1]
          rw [EuclideanSpace.basisFun_inner]
          simp
        have hn0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one 0
        have hn1 : ‖e1‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.norm_eq_one 1
        have hsq : ‖e0 + e1‖ ^ 2 = 2 := by
          rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero e0 e1 horth, hn0, hn1]
          norm_num
        have hnorm : ‖e0 + e1‖ = Real.sqrt 2 := by
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          hnorm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]
      exact (InnerProductSpace.isStarProjection_rankOne_self hunit).mem_Icc⟩

/-- Definitional equation for the operator underlying `finTwoProjB0`. -/
theorem coe_finTwoProjB0 :
    (finTwoProjB0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
      InnerProductSpace.rankOne ℂ
        (((Real.sqrt 2)⁻¹ : ℂ) •
          (EuclideanSpace.basisFun (Fin 2) ℂ 0 + EuclideanSpace.basisFun (Fin 2) ℂ 1))
        (((Real.sqrt 2)⁻¹ : ℂ) •
          (EuclideanSpace.basisFun (Fin 2) ℂ 0 + EuclideanSpace.basisFun (Fin 2) ℂ 1)) := rfl

/-- Explicit 2-dimensional separation: `liuWuSeqProd` and `standardSeqProd` differ on
`(finTwoDiagA0, finTwoProjB0)`. -/
theorem liuWuSeqProd_ne_standardSeqProd_finTwo :
    liuWuSeqProd finTwoDiagA0 finTwoProjB0 ≠ standardSeqProd finTwoDiagA0 finTwoProjB0 := by
  let hb := EuclideanSpace.basisFun (Fin 2) ℂ
  let e0 := hb 0
  let e1 := hb 1
  let d : ℝ := Real.exp (-Real.pi / 2)
  have h00 : ⟪e0, e0⟫_ℂ = 1 := by dsimp only [e0, hb]; rw [EuclideanSpace.basisFun_inner]; simp
  have h01 : ⟪e0, e1⟫_ℂ = 0 := by dsimp only [e0, e1, hb]; rw [EuclideanSpace.basisFun_inner]; simp
  have h10 : ⟪e1, e0⟫_ℂ = 0 := by dsimp only [e0, e1, hb]; rw [EuclideanSpace.basisFun_inner]; simp
  have h11 : ⟪e1, e1⟫_ℂ = 1 := by dsimp only [e1, hb]; rw [EuclideanSpace.basisFun_inner]; simp
  have he0_eig : finTwoDiagA0.1 e0 = (1 : ℂ) • e0 := by
    rw [coe_finTwoDiagA0, add_apply, smul_apply,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, h00, h10,
      zero_smul, smul_zero, add_zero]
  have he1_eig : finTwoDiagA0.1 e1 = (d : ℂ) • e1 := by
    rw [coe_finTwoDiagA0, add_apply, smul_apply,
      InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, h01, h11,
      zero_smul, zero_add, one_smul]
  let u : EuclideanSpace ℂ (Fin 2) := ((Real.sqrt 2)⁻¹ : ℂ) • (e0 + e1)
  have hB_inner : ⟪e0, finTwoProjB0.1 e1⟫_ℂ = (1 / 2 : ℂ) := by
    have hu0 : ⟪e0, u⟫_ℂ = ((Real.sqrt 2)⁻¹ : ℂ) := by
      rw [inner_smul_right, inner_add_right, h00, h01, add_zero, mul_one]
    have hu1 : ⟪u, e1⟫_ℂ = ((Real.sqrt 2)⁻¹ : ℂ) := by
      rw [inner_smul_left, inner_add_left, h01, h11, zero_add, mul_one, map_inv₀,
        Complex.conj_ofReal]
    rw [coe_finTwoProjB0, InnerProductSpace.rankOne_apply, inner_smul_right, hu1, hu0,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  have hstd_im : (⟪e0, (standardSeqProd finTwoDiagA0 finTwoProjB0).1 e1⟫_ℂ).im = 0 := by
    have he0_eig' : finTwoDiagA0.1 e0 = ((1 : ℝ) : ℂ) • e0 := by
      rw [he0_eig, Complex.ofReal_one]
    have hs0 : CFC.sqrt finTwoDiagA0.1 e0 = e0 := by
      have h := ContinuousLinearMap.cfcSqrt_apply_of_apply_eq_smul finTwoDiagA0.nonneg he0_eig'
      rw [h]
      change ((Real.sqrt 1 : ℝ) : ℂ) • e0 = e0
      rw [Real.sqrt_one, Complex.ofReal_one, one_smul]
    have hs1 : CFC.sqrt finTwoDiagA0.1 e1 = (Real.sqrt d : ℂ) • e1 :=
      ContinuousLinearMap.cfcSqrt_apply_of_apply_eq_smul finTwoDiagA0.nonneg he1_eig
    have hval : ⟪e0, (standardSeqProd finTwoDiagA0 finTwoProjB0).1 e1⟫_ℂ =
        ((Real.sqrt d / 2 : ℝ) : ℂ) := by
      rw [coe_standardSeqProd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left (CFC.sqrt finTwoDiagA0.1),
        ContinuousLinearMap.adjoint_cfcSqrt, hs0, hs1, map_smul, inner_smul_right, hB_inner]
      push_cast
      ring
    rw [hval, Complex.ofReal_im]
  have hlw_im : (⟪e0, (liuWuSeqProd finTwoDiagA0 finTwoProjB0).1 e1⟫_ℂ).im =
      Real.sqrt d / 2 := by
    let fA := opFun (liuWuSeqFun finTwoDiagA0) finTwoDiagA0
    have hfA_adj0 : fA.adjoint e0 = e0 := by
      rw [opFun_adjoint, opFun_apply_of_apply_eq_smul _ he0_eig, liuWuSeqFun_def,
        liuWuPowFun_one, star_one, one_smul]
    have hd_val : liuWuSeqFun finTwoDiagA0 d = (Real.sqrt d : ℂ) * (-Complex.I) := by
      have hd_pos : 0 < d := Real.exp_pos _
      have hsqrt_d_real : Real.sqrt d = Real.exp (-Real.pi / 4) := by
        dsimp [d]
        rw [← Real.sqrt_sq (Real.exp_pos (-Real.pi / 4)).le, ← Real.exp_nat_mul]
        have h2 : (2 : ℕ) * (-Real.pi / 4) = -Real.pi / 2 := by ring
        rw [h2]
      have hsqrt_d : (Real.sqrt d : ℂ) = Complex.exp ((-Real.pi / 4 : ℝ) : ℂ) := by
        rw [hsqrt_d_real, Complex.ofReal_exp]
      have hlogd : Real.log d = -Real.pi / 2 := Real.log_exp _
      rw [liuWuSeqFun_def, liuWuPowFun_pos _ hd_pos, hlogd, hsqrt_d,
        ← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hfA_adj1 : fA.adjoint e1 = ((Real.sqrt d : ℂ) * Complex.I) • e1 := by
      rw [opFun_adjoint, opFun_apply_of_apply_eq_smul _ he1_eig, hd_val]
      simp
    have hval : ⟪e0, (liuWuSeqProd finTwoDiagA0 finTwoProjB0).1 e1⟫_ℂ =
        ((Real.sqrt d / 2 : ℝ) : ℂ) * Complex.I := by
      rw [coe_liuWuSeqProd, generalSeqProd_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left fA,
        hfA_adj0, hfA_adj1, map_smul, inner_smul_right, hB_inner]
      push_cast
      ring
    rw [hval, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  intro heq
  have hcongr := congrArg (fun E : HilbertEffect (EuclideanSpace ℂ (Fin 2)) ↦
    (⟪e0, E.1 e1⟫_ℂ).im) heq
  rw [hlw_im, hstd_im] at hcongr
  have hpos : 0 < Real.sqrt d / 2 :=
    half_pos (Real.sqrt_pos.mpr (Real.exp_pos _))
  exact hpos.ne' hcongr

/-- The Liu–Wu sequential product is strictly different from Gudder's standard sequential
product on `EuclideanSpace ℂ (Fin 2)` (`main.tex:135-138`). -/
theorem liuWuSeqProd_ne_standardSeqProd :
    (liuWuSeqProd : HilbertEffect (EuclideanSpace ℂ (Fin 2)) →
      HilbertEffect (EuclideanSpace ℂ (Fin 2)) →
      HilbertEffect (EuclideanSpace ℂ (Fin 2))) ≠ standardSeqProd := by
  intro heq
  exact liuWuSeqProd_ne_standardSeqProd_finTwo (congrArg (fun s ↦ s finTwoDiagA0 finTwoProjB0) heq)

end LiuWuFiniteDim

end LiuWuCounterexample

end

end Papers.arxiv_1009_2593
