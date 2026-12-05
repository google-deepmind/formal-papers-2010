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
public import Papers.arxiv_1009_2593.PointwiseUnitary
public import Papers.arxiv_1009_2593.UnitaryRefutation

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sequential-Isomorphism Refutation of Theorem 2, Non-Vacuity, and Lüders Erratum

This module completes the mathematical analysis of `Theorem 2` and the background Lüders
composition claim from Liu Weihua, Wu Zhaoqi, and Wu Junde, *Remarks on the Sequential Products*
(`arXiv:1009.2593v1`), building on `PointwiseUnitary` and `UnitaryRefutation`:

1. **Abstract sequential-isomorphism refutation of `Theorem 2` (`main.tex:224-227`)**:
   `liuWuSequentialEffectAlgebra` equips `HilbertEffect H` with `liuWuSeqProd`, and
   `refute_theorem2_sequentialEquiv` proves there is no bijective `SequentialHom` at all between
   `(E(ℂ²), ∘)` and `(E(ℂ²), ◇_1)`.
2. **Non-vacuity and background erratum (`main.tex:97-98`)**:
   `nonvacuity_theorem2_standing_hypotheses` witnesses joint satisfiability of all standing and
   local hypotheses of `Theorem 2`, `luedersOp_comp_eq_of_commute` proves that
   `Φ_L^B ∘ Φ_L^A = Φ_L^{A ∘ B}` holds when `A` and `B` commute, and
   `luedersOp_comp_ne_example` / `luedersOp_comp_ne_density_example` exhibit non-commuting
   effects and a trace-1 density operator on `EuclideanSpace ℂ (Fin 2)` where it fails.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1009.2593v1`), lines 96–99 and
lines 224–227.

## Formalization Notes

See `README.md#formalization-notes` and `README.md` (`## Refuted Key Results`) for full
documentation of the
refutation of `Theorem 2` and the commutativity hypothesis missing at `main.tex:97-98`.
-/

public section

namespace Papers.arxiv_1009_2593

open QuantumLogic
open scoped InnerProductSpace ComplexOrder HilbertEffect

noncomputable section

section LocalHelpers

private abbrev Fin2 : Type := EuclideanSpace ℂ (Fin 2)

private def finTwoE0 : Fin2 := EuclideanSpace.basisFun (Fin 2) ℂ 0
private def finTwoE1 : Fin2 := EuclideanSpace.basisFun (Fin 2) ℂ 1
private def finTwoPlus : Fin2 := ((Real.sqrt 2)⁻¹ : ℂ) • (finTwoE0 + finTwoE1)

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

private lemma cfcSqrt_eq_self_of_proj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : HilbertEffect H}
    (hA : IsStarProjection A.1) : CFC.sqrt A.1 = A.1 := by
  have hid : A.1 ∘L A.1 = A.1 := by
    rw [← ContinuousLinearMap.mul_def]; exact hA.isIdempotentElem
  exact ((ContinuousLinearMap.eq_cfcSqrt_iff A.nonneg).mpr ⟨A.nonneg, hid⟩).symm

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

private lemma norm_inv_sqrt2_sq : ‖((Real.sqrt 2)⁻¹ : ℂ)‖ ^ 2 = 1 / 2 := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

end LocalHelpers

section SequentialEquivRefutation

/-- Explicit `SequentialEffectAlgebra (HilbertEffect H)` structure equipped with `liuWuSeqProd`,
sharing the canonical `HilbertEffect.instEffectAlgebra` structure definitionally. -/
@[expose, instance_reducible] def liuWuSequentialEffectAlgebra
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H] :
    SequentialEffectAlgebra (HilbertEffect H) :=
  let hax := (satisfiesSeqAxioms_def (liuWuSeqProd (H := H))).mp satisfiesSeqAxioms_liuWuSeqProd
  @SequentialEffectAlgebra.ofOrth (HilbertEffect H) HilbertEffect.instEffectAlgebra
    liuWuSeqProd
    (fun {A B C} hBC ↦ by rw [HilbertEffect.orth_iff] at hBC ⊢; exact (hax.1 A B C hBC).1)
    (fun {A B C} hBC ↦ by
      rw [HilbertEffect.orth_iff] at hBC
      apply HilbertEffect.ext
      rw [HilbertEffect.coe_osum_of_le_one (hax.1 A B C hBC).1]
      have hsum : EffectAlgebra.osum B C =
          ⟨B.1 + C.1, add_nonneg B.nonneg C.nonneg, hBC⟩ :=
        HilbertEffect.ext (HilbertEffect.coe_osum_of_le_one hBC)
      rw [hsum]; exact (hax.1 A B C hBC).2.symm)
    hax.2.1
    (fun {A B} h0 ↦ (hax.2.2.1 A B h0).symm.trans h0)
    (fun {A B} h ↦ (hax.2.2.2.1 A B h).1)
    (fun {A B} C h ↦ (hax.2.2.2.1 A B h).2 C)
    (fun {A B C} hCA hCB ↦ (hax.2.2.2.2 A B C hCA hCB).1)
    (fun {A B C} hAB hCA hCB ↦ by
      rw [HilbertEffect.orth_iff] at hAB
      have hsum : EffectAlgebra.osum A B =
          ⟨A.1 + B.1, add_nonneg A.nonneg B.nonneg, hAB⟩ :=
        HilbertEffect.ext (HilbertEffect.coe_osum_of_le_one hAB)
      rw [hsum]; exact (hax.2.2.2.2 A B C hCA hCB).2 hAB)

/-- Definitional `EffectAlgebra` compatibility of `liuWuSequentialEffectAlgebra`. -/
theorem liuWuSequentialEffectAlgebra_toEffectAlgebra
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H] :
    (liuWuSequentialEffectAlgebra (H := H)).toEffectAlgebra = HilbertEffect.instEffectAlgebra :=
  rfl

/-- Definitional `sprod` formula of `liuWuSequentialEffectAlgebra`. -/
theorem liuWuSequentialEffectAlgebra_sprod
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H] :
    @SequentialEffectAlgebra.sprod _ (liuWuSequentialEffectAlgebra (H := H)) = liuWuSeqProd :=
  rfl

private abbrev StdLwHom : Type :=
  @SequentialHom (HilbertEffect Fin2) (HilbertEffect Fin2)
    instSequentialEffectAlgebra liuWuSequentialEffectAlgebra

private def phiToEffectHom (Φ : StdLwHom) :
    @EffectHom (HilbertEffect Fin2) (HilbertEffect Fin2)
      HilbertEffect.instEffectAlgebra HilbertEffect.instEffectAlgebra :=
  @SequentialHom.toEffectHom _ _ instSequentialEffectAlgebra liuWuSequentialEffectAlgebra Φ

private lemma ea_zero_eq :
    (0 : HilbertEffect Fin2) = @Zero.zero _ HilbertEffect.instEffectAlgebra.toZero := by
  let o : HilbertEffect Fin2 := @One.one _ HilbertEffect.instEffectAlgebra.toOne
  have hle : (0 : HilbertEffect Fin2).1 + o.1 ≤ 1 := by
    rw [HilbertEffect.coe_zero, zero_add]; exact o.le_one
  exact (@EffectAlgebra.orth_one_right_iff _ HilbertEffect.instEffectAlgebra
    (0 : HilbertEffect Fin2)).mp (HilbertEffect.orth_iff.mpr hle)

private lemma phi_map_zero (Φ : StdLwHom) : Φ 0 = 0 := by
  rw [ea_zero_eq]; exact (phiToEffectHom Φ).map_zero

private lemma phi_map_one (Φ : StdLwHom) : Φ 1 = 1 := by
  let o : HilbertEffect Fin2 := @One.one _ HilbertEffect.instEffectAlgebra.toOne
  have hle : (HilbertEffect.compl o).1 + o.1 ≤ 1 := by
    rw [HilbertEffect.coe_compl, sub_add_cancel]
  have hcz : HilbertEffect.compl o = @Zero.zero _ HilbertEffect.instEffectAlgebra.toZero :=
    (@EffectAlgebra.orth_one_right_iff _ HilbertEffect.instEffectAlgebra _).mp
      (HilbertEffect.orth_iff.mpr hle)
  have hc0 : (HilbertEffect.compl o).1 = 0 := by
    rw [hcz, ← ea_zero_eq, HilbertEffect.coe_zero]
  have h1 : (1 : HilbertEffect Fin2) = o :=
    HilbertEffect.ext (by rw [HilbertEffect.coe_one]; exact (sub_eq_zero.mp hc0).symm)
  rw [h1]; exact (phiToEffectHom Φ).map_one

private lemma phi_map_ocompl (Φ : StdLwHom) (A : HilbertEffect Fin2) :
    Φ (HilbertEffect.compl A) = HilbertEffect.compl (Φ A) :=
  (phiToEffectHom Φ).map_ocompl A

private lemma phi_map_orth (Φ : StdLwHom) {A B : HilbertEffect Fin2}
    (h : EffectAlgebra.Orth A B) : EffectAlgebra.Orth (Φ A) (Φ B) :=
  (phiToEffectHom Φ).map_orth h

private lemma phi_map_osum (Φ : StdLwHom) {A B : HilbertEffect Fin2}
    (h : EffectAlgebra.Orth A B) :
    Φ (EffectAlgebra.osum A B) = EffectAlgebra.osum (Φ A) (Φ B) :=
  (phiToEffectHom Φ).map_osum h

private lemma phi_mono (Φ : StdLwHom) {A B : HilbertEffect Fin2} (h : A ≤ B) : Φ A ≤ Φ B :=
  (phiToEffectHom Φ).mono h

private lemma phi_map_sprod (Φ : StdLwHom) (A B : HilbertEffect Fin2) :
    Φ (standardSeqProd A B) = liuWuSeqProd (Φ A) (Φ B) :=
  @SequentialHom.map_sprod _ _ instSequentialEffectAlgebra liuWuSequentialEffectAlgebra Φ A B

private def smulEffect (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (A : HilbertEffect Fin2) : HilbertEffect Fin2 :=
  ⟨(c : ℂ) • A.1, real_smul_clm_nonneg hc0 A.nonneg,
    (sub_nonneg.mp (by
      have hdiff : ((1 - c : ℝ) : ℂ) • A.1 = A.1 - (c : ℂ) • A.1 := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
      exact (hdiff ▸ real_smul_clm_nonneg (sub_nonneg.mpr hc1) A.nonneg))).trans A.le_one⟩

private def natSmulEffect (n : ℕ) (B : HilbertEffect Fin2) (hnB : ((n : ℝ) : ℂ) • B.1 ≤ 1) :
    HilbertEffect Fin2 :=
  ⟨((n : ℝ) : ℂ) • B.1, real_smul_clm_nonneg (Nat.cast_nonneg n) B.nonneg, hnB⟩

private lemma map_nat_smul (Φ : StdLwHom) (n : ℕ) (B : HilbertEffect Fin2)
    (hnB : ((n : ℝ) : ℂ) • B.1 ≤ 1) :
    (Φ (natSmulEffect n B hnB)).1 = ((n : ℝ) : ℂ) • (Φ B).1 := by
  induction n with
  | zero =>
    have h0 : natSmulEffect 0 B hnB = 0 := HilbertEffect.ext (by simp [natSmulEffect])
    rw [h0, phi_map_zero, HilbertEffect.coe_zero, Nat.cast_zero, Complex.ofReal_zero, zero_smul]
  | succ n ih =>
    have hsplit : (((n + 1 : ℕ) : ℝ) : ℂ) • B.1 = ((n : ℝ) : ℂ) • B.1 + B.1 := by
      rw [Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]
    have hle : ((n : ℝ) : ℂ) • B.1 ≤ 1 := (le_add_of_nonneg_right B.nonneg).trans (hsplit ▸ hnB)
    let nB := natSmulEffect n B hle
    have hadd_le : nB.1 + B.1 ≤ 1 := hsplit ▸ hnB
    have horth : EffectAlgebra.Orth nB B := HilbertEffect.orth_iff.mpr hadd_le
    have hΦ_le : (Φ nB).1 + (Φ B).1 ≤ 1 := HilbertEffect.orth_iff.mp (phi_map_orth Φ horth)
    have hosum : EffectAlgebra.osum nB B = natSmulEffect (n + 1) B hnB :=
      HilbertEffect.ext (by rw [HilbertEffect.coe_osum_of_le_one hadd_le]; exact hsplit.symm)
    have hmap := congrArg Subtype.val (phi_map_osum Φ horth)
    rw [hosum, HilbertEffect.coe_osum_of_le_one hΦ_le, ih hle] at hmap
    rw [hmap, Nat.cast_add, Nat.cast_one, Complex.ofReal_add, Complex.ofReal_one, add_smul,
      one_smul]

private lemma map_rat_smul (Φ : StdLwHom) (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (A : HilbertEffect Fin2) :
    (Φ (smulEffect (q : ℝ) (by exact_mod_cast hq0) (by exact_mod_cast hq1) A)).1 =
      ((q : ℝ) : ℂ) • (Φ A).1 := by
  let m : ℕ := q.num.natAbs
  let n : ℕ := q.den
  have hn0 : 0 < n := q.pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hm_eq : (m : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq0)
  have hq_eq : (q : ℝ) = (m : ℝ) / (n : ℝ) := by
    rw [Rat.cast_def, ← hm_eq, Int.cast_natCast]
  have hn_inv0 : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  have hn_inv1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn0)
  let B : HilbertEffect Fin2 := smulEffect (n : ℝ)⁻¹ hn_inv0 hn_inv1 A
  have hnB_eq : ((n : ℝ) : ℂ) • B.1 = A.1 := by
    change ((n : ℝ) : ℂ) • (((n : ℝ)⁻¹ : ℝ) : ℂ) • A.1 = A.1
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn_ne, Complex.ofReal_one, one_smul]
  have hnB_le : ((n : ℝ) : ℂ) • B.1 ≤ 1 := hnB_eq ▸ A.le_one
  have hΦB_eq : (Φ B).1 = (((n : ℝ)⁻¹ : ℝ) : ℂ) • (Φ A).1 := by
    have hA' : natSmulEffect n B hnB_le = A := HilbertEffect.ext hnB_eq
    have hΦA : (Φ A).1 = ((n : ℝ) : ℂ) • (Φ B).1 := by
      rw [← hA']; exact map_nat_smul Φ n B hnB_le
    rw [hΦA, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hn_ne, Complex.ofReal_one, one_smul]
  have hmB_eq : ((m : ℝ) : ℂ) • B.1 = ((q : ℝ) : ℂ) • A.1 := by
    change ((m : ℝ) : ℂ) • (((n : ℝ)⁻¹ : ℝ) : ℂ) • A.1 = ((q : ℝ) : ℂ) • A.1
    rw [smul_smul, ← Complex.ofReal_mul, hq_eq, div_eq_mul_inv]
  have hmB_le : ((m : ℝ) : ℂ) • B.1 ≤ 1 := by
    rw [hmB_eq]
    exact (smulEffect (q : ℝ) (by exact_mod_cast hq0) (by exact_mod_cast hq1) A).le_one
  have hsmul_eq : natSmulEffect m B hmB_le =
      smulEffect (q : ℝ) (by exact_mod_cast hq0) (by exact_mod_cast hq1) A :=
    HilbertEffect.ext hmB_eq
  rw [← hsmul_eq, map_nat_smul Φ m B hmB_le, hΦB_eq, smul_smul, ← Complex.ofReal_mul,
    ← div_eq_mul_inv, ← hq_eq]

private lemma real_smul_eq_ofReal_smul (r : ℝ) (T : Fin2 →L[ℂ] Fin2) :
    r • T = (r : ℂ) • T := by
  ext x; simp [Complex.real_smul]

private lemma map_smul_unit (Φ : StdLwHom) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (A : HilbertEffect Fin2) :
    (Φ (smulEffect c hc0 hc1 A)).1 = (c : ℂ) • (Φ A).1 := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · have hz : smulEffect 0 le_rfl hc1 A = 0 := HilbertEffect.ext (by simp [smulEffect])
    rw [hz, phi_map_zero, HilbertEffect.coe_zero, Complex.ofReal_zero, zero_smul]
  rcases eq_or_lt_of_le hc1 with rfl | hc_lt
  · have h1 : smulEffect 1 hc0 le_rfl A = A := HilbertEffect.ext (by simp [smulEffect])
    rw [h1, Complex.ofReal_one, one_smul]
  let T : Fin2 →L[ℂ] Fin2 := (Φ (smulEffect c hc0 hc1 A)).1 - (c : ℂ) • (Φ A).1
  have hT_sa : IsSelfAdjoint T := by
    rw [IsSelfAdjoint, star_sub, star_smul, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, (Φ (smulEffect c hc0 hc1 A)).adjoint_eq,
      (Φ A).adjoint_eq, Complex.star_def, Complex.conj_ofReal]
  have hsmul_le : ∀ {a b : ℝ} {S : Fin2 →L[ℂ] Fin2}, a ≤ b → 0 ≤ S →
      (a : ℂ) • S ≤ (b : ℂ) • S := fun hab hS ↦ sub_nonneg.mp (by
    rw [← sub_smul, ← Complex.ofReal_sub]
    exact real_smul_clm_nonneg (sub_nonneg.mpr hab) hS)
  have hnorm_le : ∀ ε : ℝ, 0 < ε → ‖T‖ ≤ ε := by
    intro ε hε
    obtain ⟨q₁, hq₁a, hq₁c⟩ := exists_rat_btwn (max_lt hc_pos (sub_lt_self c hε))
    obtain ⟨q₂, hq₂c, hq₂b⟩ := exists_rat_btwn (lt_min hc_lt (lt_add_of_pos_right c hε))
    have hq₁0 : (0 : ℚ) ≤ q₁ := by exact_mod_cast (le_max_left (0 : ℝ) (c - ε)).trans hq₁a.le
    have hq₁1 : q₁ ≤ (1 : ℚ) := by exact_mod_cast hq₁c.le.trans hc1
    have hq₂0 : (0 : ℚ) ≤ q₂ := by exact_mod_cast hc0.trans hq₂c.le
    have hq₂1 : q₂ ≤ (1 : ℚ) := by exact_mod_cast hq₂b.le.trans (min_le_left (1 : ℝ) (c + ε))
    have hΦ₁ : ((q₁ : ℝ) : ℂ) • (Φ A).1 ≤ (Φ (smulEffect c hc0 hc1 A)).1 := by
      rw [← map_rat_smul Φ q₁ hq₁0 hq₁1 A]
      exact HilbertEffect.coe_le_coe_iff.mpr (phi_mono Φ (hsmul_le hq₁c.le A.nonneg))
    have hΦ₂ : (Φ (smulEffect c hc0 hc1 A)).1 ≤ ((q₂ : ℝ) : ℂ) • (Φ A).1 := by
      rw [← map_rat_smul Φ q₂ hq₂0 hq₂1 A]
      exact HilbertEffect.coe_le_coe_iff.mpr (phi_mono Φ (hsmul_le hq₂c.le A.nonneg))
    have hT_lo : (-ε) • (1 : Fin2 →L[ℂ] Fin2) ≤ T := by
      have h1 : (((q₁ : ℝ) - c : ℝ) : ℂ) • (Φ A).1 ≤ T := by
        rw [Complex.ofReal_sub, sub_smul]; exact sub_le_sub_right hΦ₁ _
      have h2 : (((q₁ : ℝ) - c : ℝ) : ℂ) • (1 : Fin2 →L[ℂ] Fin2) ≤
          (((q₁ : ℝ) - c : ℝ) : ℂ) • (Φ A).1 := sub_nonneg.mp (by
        have heq : (((q₁ : ℝ) - c : ℝ) : ℂ) • (Φ A).1 -
            (((q₁ : ℝ) - c : ℝ) : ℂ) • (1 : Fin2 →L[ℂ] Fin2) =
            ((c - (q₁ : ℝ) : ℝ) : ℂ) • (1 - (Φ A).1) := by
          rw [Complex.ofReal_sub, Complex.ofReal_sub, smul_sub]; simp only [sub_smul]; abel
        rw [heq]; exact real_smul_clm_nonneg (sub_nonneg.mpr hq₁c.le) (sub_nonneg.mpr (Φ A).le_one))
      have h3 : (-ε) • (1 : Fin2 →L[ℂ] Fin2) ≤
          (((q₁ : ℝ) - c : ℝ) : ℂ) • (1 : Fin2 →L[ℂ] Fin2) := by
        rw [real_smul_eq_ofReal_smul]
        exact hsmul_le (by linarith [(le_max_right (0 : ℝ) (c - ε)).trans hq₁a.le])
          (HilbertEffect.one (H := Fin2)).nonneg
      exact h3.trans (h2.trans h1)
    have hT_hi : T ≤ ε • (1 : Fin2 →L[ℂ] Fin2) := by
      have h1 : T ≤ (((q₂ : ℝ) - c : ℝ) : ℂ) • (Φ A).1 := by
        rw [Complex.ofReal_sub, sub_smul]; exact sub_le_sub_right hΦ₂ _
      have h2 : (((q₂ : ℝ) - c : ℝ) : ℂ) • (Φ A).1 ≤
          (((q₂ : ℝ) - c : ℝ) : ℂ) • (1 : Fin2 →L[ℂ] Fin2) := sub_nonneg.mp (by
        rw [← smul_sub]
        exact real_smul_clm_nonneg (sub_nonneg.mpr hq₂c.le) (sub_nonneg.mpr (Φ A).le_one))
      have h3 : (((q₂ : ℝ) - c : ℝ) : ℂ) • (1 : Fin2 →L[ℂ] Fin2) ≤
          ε • (1 : Fin2 →L[ℂ] Fin2) := by
        rw [real_smul_eq_ofReal_smul]
        exact hsmul_le (by linarith [hq₂b.le.trans (min_le_right (1 : ℝ) (c + ε))])
          (HilbertEffect.one (H := Fin2)).nonneg
      exact h1.trans (h2.trans h3)
    exact (hT_sa.opNorm_le_iff_smul_one_bounds hε.le).mpr ⟨hT_lo, hT_hi⟩
  have hT0 : T = 0 := by
    rw [← norm_eq_zero]
    exact le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by simpa using hnorm_le ε hε)
      (norm_nonneg T)
  exact sub_eq_zero.mp hT0

private lemma isStarProjection_map_of_isStarProjection (Φ : StdLwHom)
    {P : HilbertEffect Fin2} (hP : IsStarProjection P.1) : IsStarProjection (Φ P).1 := by
  have hsq : standardSeqProd P P = P := by
    apply HilbertEffect.ext
    rw [← isSharp_hilbertEffect_iff] at hP
    exact congrArg Subtype.val
      (@SequentialEffectAlgebra.sq_eq_self_of_isSharp _ instSequentialEffectAlgebra P hP)
  have hΦsq := congrArg Subtype.val (phi_map_sprod Φ P P)
  rw [hsq, coe_liuWuSeqProd, generalSeqProd_eq_mul_of_commute seqCondI_liuWuSeqFun
    (Commute.refl (Φ P).1), ← ContinuousLinearMap.mul_def] at hΦsq
  exact isStarProjection_iff'.mpr ⟨hΦsq.symm, (Φ P).isSelfAdjoint.star_eq⟩

private lemma rankOne_of_isStarProjection_finTwo {P : HilbertEffect Fin2}
    (hP : IsStarProjection P.1) (hP0 : P ≠ 0) (hP1 : P ≠ 1) :
    ∃ u w : Fin2, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪u, w⟫_ℂ = 0 ∧
      P.1 = InnerProductSpace.rankOne ℂ u u ∧
      1 - P.1 = InnerProductSpace.rankOne ℂ w w := by
  have hn : Module.finrank ℂ Fin2 = 2 := finrank_euclideanSpace_fin
  let hsym := P.isSelfAdjoint.isSymmetric
  let b := hsym.eigenvectorBasis hn
  let μ := hsym.eigenvalues hn
  have hμ_eig : ∀ i : Fin 2, P.1 (b i) = (μ i : ℂ) • b i := hsym.apply_eigenvectorBasis hn
  have hμ_01 : ∀ i : Fin 2, μ i = 0 ∨ μ i = 1 := by
    intro i
    have hid : P.1 (P.1 (b i)) = P.1 (b i) := by
      change (P.1 * P.1) (b i) = P.1 (b i); rw [hP.isIdempotentElem]
    rw [hμ_eig i, map_smul, hμ_eig i, smul_smul] at hid
    have heqR : μ i * μ i = μ i := Complex.ofReal_injective (by
      simpa [Complex.ofReal_mul] using smul_left_injective ℂ (b.orthonormal.ne_zero i) hid)
    rcases eq_or_ne (μ i) 0 with h0 | hne
    · exact Or.inl h0
    · exact Or.inr (mul_left_cancel₀ hne (by simpa using heqR))
  have hpair : ∀ u w : Fin2, (∀ x : Fin2, x = ⟪u, x⟫_ℂ • u + ⟪w, x⟫_ℂ • w) →
      P.1 u = u → P.1 w = 0 →
      P.1 = InnerProductSpace.rankOne ℂ u u ∧
        1 - P.1 = InnerProductSpace.rankOne ℂ w w := by
    intro u w hrepr hPu hPw
    refine ⟨ContinuousLinearMap.ext fun x ↦ ?_, ContinuousLinearMap.ext fun x ↦ ?_⟩
    · conv_lhs => rw [hrepr x, map_add, map_smul, map_smul, hPu, hPw, smul_zero, add_zero]
      rfl
    · rw [sub_apply, one_apply_eq_self]
      have hPx : P.1 x = ⟪u, x⟫_ℂ • u := by
        conv_lhs => rw [hrepr x, map_add, map_smul, map_smul, hPu, hPw, smul_zero, add_zero]
      rw [hPx]
      conv_lhs => arg 1; rw [hrepr x]
      rw [add_sub_cancel_left]; rfl
  rcases hμ_01 0 with h0 | h0 <;> rcases hμ_01 1 with h1 | h1
  · exfalso; apply hP0; apply HilbertEffect.ext; ext1 x
    have hx := (b.sum_repr' x).symm; rw [Fin.sum_univ_two] at hx
    have hb0 : P.1 (b 0) = 0 := by rw [hμ_eig 0, h0, Complex.ofReal_zero, zero_smul]
    have hb1 : P.1 (b 1) = 0 := by rw [hμ_eig 1, h1, Complex.ofReal_zero, zero_smul]
    conv_lhs => rw [hx, map_add, map_smul, map_smul, hb0, hb1, smul_zero, smul_zero, add_zero]
    rfl
  · refine ⟨b 1, b 0, b.orthonormal.norm_eq_one 1, b.orthonormal.norm_eq_one 0,
      b.orthonormal.inner_eq_zero (by decide), hpair (b 1) (b 0) (fun x ↦ ?_) ?_ ?_⟩
    · have hx := (b.sum_repr' x).symm; rwa [Fin.sum_univ_two, add_comm] at hx
    · rw [hμ_eig 1, h1, Complex.ofReal_one, one_smul]
    · rw [hμ_eig 0, h0, Complex.ofReal_zero, zero_smul]
  · refine ⟨b 0, b 1, b.orthonormal.norm_eq_one 0, b.orthonormal.norm_eq_one 1,
      b.orthonormal.inner_eq_zero (by decide), hpair (b 0) (b 1) (fun x ↦ ?_) ?_ ?_⟩
    · have hx := (b.sum_repr' x).symm; rwa [Fin.sum_univ_two] at hx
    · rw [hμ_eig 0, h0, Complex.ofReal_one, one_smul]
    · rw [hμ_eig 1, h1, Complex.ofReal_zero, zero_smul]
  · exfalso; apply hP1; apply HilbertEffect.ext; ext1 x
    have hx := (b.sum_repr' x).symm; rw [Fin.sum_univ_two] at hx
    have hb0 : P.1 (b 0) = b 0 := by rw [hμ_eig 0, h0, Complex.ofReal_one, one_smul]
    have hb1 : P.1 (b 1) = b 1 := by rw [hμ_eig 1, h1, Complex.ofReal_one, one_smul]
    conv_lhs => rw [hx, map_add, map_smul, map_smul, hb0, hb1]
    rw [← hx, HilbertEffect.coe_one, one_apply_eq_self]

private lemma orthonormal_two_sum_repr {u w : Fin2} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : ⟪u, w⟫_ℂ = 0) (x : Fin2) : x = ⟪u, x⟫_ℂ • u + ⟪w, x⟫_ℂ • w := by
  let r : Fin2 := x - (⟪u, x⟫_ℂ • u + ⟪w, x⟫_ℂ • w)
  have hwu : ⟪w, u⟫_ℂ = 0 := by rw [← inner_conj_symm (𝕜 := ℂ) w u, huw, map_zero]
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have hww : ⟪w, w⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw]; simp
  have hur : ⟪u, r⟫_ℂ = 0 := by
    simp only [r, inner_sub_right, inner_add_right, inner_smul_right, huu, huw, mul_one, mul_zero,
      add_zero, sub_self]
  have hwr : ⟪w, r⟫_ℂ = 0 := by
    simp only [r, inner_sub_right, inner_add_right, inner_smul_right, hwu, hww, mul_one, mul_zero,
      zero_add, sub_self]
  by_cases hr : r = 0
  · exact sub_eq_zero.mp hr
  · exfalso
    let r0 : Fin2 := ((‖r‖⁻¹ : ℝ) : ℂ) • r
    have hr0 : ‖r0‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr)]
    have hur0 : ⟪u, r0⟫_ℂ = 0 := by rw [inner_smul_right, hur, mul_zero]
    have hwr0 : ⟪w, r0⟫_ℂ = 0 := by rw [inner_smul_right, hwr, mul_zero]
    have hr0u : ⟪r0, u⟫_ℂ = 0 := by rw [← inner_conj_symm (𝕜 := ℂ) r0 u, hur0, map_zero]
    have hr0w : ⟪r0, w⟫_ℂ = 0 := by rw [← inner_conj_symm (𝕜 := ℂ) r0 w, hwr0, map_zero]
    let v : Fin 3 → Fin2 := ![u, w, r0]
    have hv : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]; intro i j
      fin_cases i <;> fin_cases j <;> simp [v, hu, hw, hr0, huw, hwu, hur0, hwr0, hr0u, hr0w]
    have hle : 3 ≤ Module.finrank ℂ Fin2 := by
      simpa using hv.linearIndependent.fintype_card_le_finrank
    have hfin : Module.finrank ℂ Fin2 = 2 := finrank_euclideanSpace_fin
    omega

private lemma rankOne_effect_ne_zero_ne_one {v : Fin2} (hv : ‖v‖ = 1) :
    let P : HilbertEffect Fin2 :=
      ⟨InnerProductSpace.rankOne ℂ v v,
        (InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) hv).mem_Icc⟩
    P ≠ 0 ∧ P ≠ 1 := by
  intro P
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · have happ := congrArg (fun E : HilbertEffect Fin2 ↦ E.1 v) h0
    change InnerProductSpace.rankOne ℂ v v v = 0 at happ
    rw [InnerProductSpace.rankOne_apply, hvv, one_smul] at happ
    exact norm_ne_zero_iff.mp (by rw [hv]; norm_num) happ
  · have htr := congrArg (fun E : HilbertEffect Fin2 ↦ LinearMap.trace ℂ Fin2 E.1.toLinearMap) h1
    have hlhs : LinearMap.trace ℂ Fin2 P.1.toLinearMap = 1 := by
      change LinearMap.trace ℂ Fin2 (InnerProductSpace.rankOne ℂ v v).toLinearMap = 1
      rw [InnerProductSpace.trace_rankOne, hvv]
    have hrhs : LinearMap.trace ℂ Fin2 (1 : HilbertEffect Fin2).1.toLinearMap = 2 := by
      change LinearMap.trace ℂ Fin2 (LinearMap.id : Fin2 →ₗ[ℂ] Fin2) = 2
      rw [LinearMap.trace_id, finrank_euclideanSpace_fin]; simp
    rw [hlhs, hrhs] at htr; norm_num at htr

private lemma inner_mul_inner_rev (u v : Fin2) :
    ⟪u, v⟫_ℂ * ⟪v, u⟫_ℂ = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_conj_symm (𝕜 := ℂ) v u, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma rankOne_comp_rankOne_comp_rankOne (u v : Fin2) :
    InnerProductSpace.rankOne ℂ u u ∘L InnerProductSpace.rankOne ℂ v v ∘L
      InnerProductSpace.rankOne ℂ u u =
      ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ u u := by
  ext1 x
  simp only [ContinuousLinearMap.comp_apply, smul_apply, InnerProductSpace.rankOne_apply,
    inner_smul_right, smul_smul]
  rw [mul_assoc ⟪u, x⟫_ℂ, mul_comm ⟪v, u⟫_ℂ, inner_mul_inner_rev, mul_comm]

private lemma standardSeqProd_rankOne {P Q : HilbertEffect Fin2} {u v : Fin2}
    (hu : ‖u‖ = 1) (hP : P.1 = InnerProductSpace.rankOne ℂ u u)
    (hQ : Q.1 = InnerProductSpace.rankOne ℂ v v) :
    (standardSeqProd P Q).1 = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) • P.1 := by
  have hP_proj : IsStarProjection P.1 := by
    rw [hP]; exact InnerProductSpace.isStarProjection_rankOne_self hu
  rw [coe_standardSeqProd, cfcSqrt_eq_self_of_proj hP_proj, hP, hQ,
    rankOne_comp_rankOne_comp_rankOne]

private lemma opFun_liuWuSeqFun_proj {P : HilbertEffect Fin2} (hP : IsStarProjection P.1) :
    opFun (liuWuSeqFun P) P = P.1 := by
  have hspec : P.1 = ∑ _ : Fin 1, ((1 : ℝ) : ℂ) • P.1 := by simp
  have h1 := lemma1_1_part3 seqCondI_liuWuSeqFun P (fun _ : Fin 1 ↦ P.1) (fun _ ↦ 1)
    (fun _ ↦ hP) (fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk) hspec
  simpa [liuWuSeqFun_def] using h1

private lemma liuWuSeqProd_rankOne {P Q : HilbertEffect Fin2} {u v : Fin2}
    (hu : ‖u‖ = 1) (hP : P.1 = InnerProductSpace.rankOne ℂ u u)
    (hQ : Q.1 = InnerProductSpace.rankOne ℂ v v) :
    (liuWuSeqProd P Q).1 = ((‖⟪u, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) • P.1 := by
  have hP_proj : IsStarProjection P.1 := by
    rw [hP]; exact InnerProductSpace.isStarProjection_rankOne_self hu
  rw [coe_liuWuSeqProd, generalSeqProd_def, opFun_liuWuSeqFun_proj hP_proj, P.adjoint_eq, hP, hQ,
    rankOne_comp_rankOne_comp_rankOne]

private lemma norm_inner_sq_preserved (Φ : StdLwHom) {P Q : HilbertEffect Fin2}
    {u v u' v' : Fin2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu' : ‖u'‖ = 1)
    (hP : P.1 = InnerProductSpace.rankOne ℂ u u) (hQ : Q.1 = InnerProductSpace.rankOne ℂ v v)
    (hΦP : (Φ P).1 = InnerProductSpace.rankOne ℂ u' u')
    (hΦQ : (Φ Q).1 = InnerProductSpace.rankOne ℂ v' v') :
    ‖⟪u', v'⟫_ℂ‖ ^ 2 = ‖⟪u, v⟫_ℂ‖ ^ 2 := by
  let c : ℝ := ‖⟪u, v⟫_ℂ‖ ^ 2
  have hc0 : 0 ≤ c := sq_nonneg _
  have hc1 : c ≤ 1 := by
    have hcs : ‖⟪u, v⟫_ℂ‖ ≤ 1 := by simpa [hu, hv] using norm_inner_le_norm u v
    nlinarith [norm_nonneg ⟪u, v⟫_ℂ]
  have hstd : standardSeqProd P Q = smulEffect c hc0 hc1 P :=
    HilbertEffect.ext (standardSeqProd_rankOne hu hP hQ)
  have hmap := congrArg Subtype.val (phi_map_sprod Φ P Q)
  rw [hstd, map_smul_unit Φ c hc0 hc1 P, liuWuSeqProd_rankOne hu' hΦP hΦQ] at hmap
  have happ := DFunLike.congr_fun hmap u'
  rw [smul_apply, smul_apply, hΦP] at happ
  have hΦP_eq : InnerProductSpace.rankOne ℂ u' u' u' = u' := by
    rw [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hu']; simp
  rw [hΦP_eq] at happ
  have hu'_ne : u' ≠ 0 := norm_ne_zero_iff.mp (by rw [hu']; norm_num)
  exact (Complex.ofReal_injective (smul_left_injective ℂ hu'_ne happ)).symm

private lemma finTwoDiagA0_eig_zero :
    finTwoDiagA0.1 finTwoE0 = ((1 : ℝ) : ℂ) • finTwoE0 := by
  rw [coe_finTwoDiagA0, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply]
  change ⟪finTwoE0, finTwoE0⟫_ℂ • finTwoE0 +
    (Real.exp (-Real.pi / 2) : ℂ) • ⟪finTwoE1, finTwoE0⟫_ℂ • finTwoE1 = ((1 : ℝ) : ℂ) • finTwoE0
  rw [finTwoE0_inner_E0, finTwoE1_inner_E0, zero_smul, smul_zero, add_zero, Complex.ofReal_one]

private lemma finTwoDiagA0_eig_one :
    finTwoDiagA0.1 finTwoE1 = (Real.exp (-Real.pi / 2) : ℂ) • finTwoE1 := by
  rw [coe_finTwoDiagA0, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply]
  change ⟪finTwoE0, finTwoE1⟫_ℂ • finTwoE0 +
    (Real.exp (-Real.pi / 2) : ℂ) • ⟪finTwoE1, finTwoE1⟫_ℂ • finTwoE1 = _
  rw [finTwoE0_inner_E1, finTwoE1_inner_E1, zero_smul, zero_add, one_smul]

/-- **Refutation of `Theorem 2` (abstract sequential isomorphism form,
`main.tex:224-227`)**: there does not exist any bijective sequential effect algebra morphism
between `(E(ℂ²), ∘)` (`instSequentialEffectAlgebra`) and `(E(ℂ²), ◇_1)`
(`liuWuSequentialEffectAlgebra`). -/
theorem refute_theorem2_sequentialEquiv :
    ¬ ∃ Φ : @SequentialHom (HilbertEffect (EuclideanSpace ℂ (Fin 2)))
        (HilbertEffect (EuclideanSpace ℂ (Fin 2)))
        instSequentialEffectAlgebra liuWuSequentialEffectAlgebra,
      Function.Bijective Φ := by
  rintro ⟨Φ, hbij⟩
  let P0 : HilbertEffect Fin2 :=
    ⟨InnerProductSpace.rankOne ℂ finTwoE0 finTwoE0,
      (InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) finTwoE0_norm).mem_Icc⟩
  let P1 : HilbertEffect Fin2 :=
    ⟨InnerProductSpace.rankOne ℂ finTwoE1 finTwoE1,
      (InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) finTwoE1_norm).mem_Icc⟩
  have hP0_ne := rankOne_effect_ne_zero_ne_one finTwoE0_norm
  have hP1_eq_compl : P1 = HilbertEffect.compl P0 := by
    apply HilbertEffect.ext; ext1 x
    rw [HilbertEffect.coe_compl, sub_apply, one_apply_eq_self]
    change InnerProductSpace.rankOne ℂ finTwoE1 finTwoE1 x =
      x - InnerProductSpace.rankOne ℂ finTwoE0 finTwoE0 x
    rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply]
    conv_rhs => arg 1; rw [finTwo_repr x]
    rw [add_sub_cancel_left]
  obtain ⟨u', w', hu', hw', huw', hΦP0_eq, hΦP0_compl⟩ := rankOne_of_isStarProjection_finTwo
    (isStarProjection_map_of_isStarProjection Φ
      (InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) finTwoE0_norm))
    (fun h ↦ hP0_ne.1 (hbij.1 (h.trans (phi_map_zero Φ).symm)))
    (fun h ↦ hP0_ne.2 (hbij.1 (h.trans (phi_map_one Φ).symm)))
  have hΦP1_eq : (Φ P1).1 = InnerProductSpace.rankOne ℂ w' w' := by
    have hc := congrArg Subtype.val (phi_map_ocompl Φ P0)
    rw [hP1_eq_compl, hc, HilbertEffect.coe_compl, hΦP0_compl]
  let Q : HilbertEffect Fin2 := finTwoProjB0
  have hQ_ne : Q ≠ 0 ∧ Q ≠ 1 := rankOne_effect_ne_zero_ne_one finTwoPlus_norm
  obtain ⟨v', _, _, _, _, hΦQ_eq, _⟩ := rankOne_of_isStarProjection_finTwo
    (isStarProjection_map_of_isStarProjection Φ
      (InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) finTwoPlus_norm))
    (fun h ↦ hQ_ne.1 (hbij.1 (h.trans (phi_map_zero Φ).symm)))
    (fun h ↦ hQ_ne.2 (hbij.1 (h.trans (phi_map_one Φ).symm)))
  have hu'v'_sq : ‖⟪u', v'⟫_ℂ‖ ^ 2 = 1 / 2 := by
    rw [norm_inner_sq_preserved Φ finTwoE0_norm finTwoPlus_norm hu' rfl coe_finTwoProjB0
      hΦP0_eq hΦQ_eq, finTwoE0_inner_plus, norm_inv_sqrt2_sq]
  have hw'v'_sq : ‖⟪w', v'⟫_ℂ‖ ^ 2 = 1 / 2 := by
    rw [norm_inner_sq_preserved Φ finTwoE1_norm finTwoPlus_norm hw' rfl coe_finTwoProjB0
      hΦP1_eq hΦQ_eq, finTwoE1_inner_plus, norm_inv_sqrt2_sq]
  let d : ℝ := Real.exp (-Real.pi / 2)
  have hd_pos : 0 < d := Real.exp_pos _
  have hd_le1 : d ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
  have hA0_orth : EffectAlgebra.Orth P0 (smulEffect d hd_pos.le hd_le1 P1) :=
    HilbertEffect.orth_iff.mpr (by change finTwoDiagA0.1 ≤ 1; exact finTwoDiagA0.le_one)
  have hΦA0_eq : (Φ finTwoDiagA0).1 =
      InnerProductSpace.rankOne ℂ u' u' + (d : ℂ) • InnerProductSpace.rankOne ℂ w' w' := by
    have hA0_osum : finTwoDiagA0 =
        EffectAlgebra.osum P0 (smulEffect d hd_pos.le hd_le1 P1) := by
      apply HilbertEffect.ext
      rw [HilbertEffect.coe_osum_of_le_one (HilbertEffect.orth_iff.mp hA0_orth),
        coe_finTwoDiagA0]
      rfl
    have h1 := congrArg Subtype.val (phi_map_osum Φ hA0_orth)
    have hΦ_le : (Φ P0).1 + (Φ (smulEffect d hd_pos.le hd_le1 P1)).1 ≤ 1 :=
      HilbertEffect.orth_iff.mp (phi_map_orth Φ hA0_orth)
    rw [← hA0_osum, HilbertEffect.coe_osum_of_le_one hΦ_le,
      map_smul_unit Φ d hd_pos.le hd_le1 P1, hΦP0_eq, hΦP1_eq] at h1
    exact h1
  let c_std : ℝ := (1 + d) / 2
  have hc_std0 : 0 ≤ c_std := by positivity
  have hc_std1 : c_std ≤ 1 := by dsimp [c_std]; linarith
  let z_std : Fin2 := ((Real.sqrt (1 + d))⁻¹ : ℂ) • (finTwoE0 + (Real.sqrt d : ℂ) • finTwoE1)
  have hz_std_norm : ‖z_std‖ = 1 := by
    have horth_e : ⟪finTwoE0, (Real.sqrt d : ℂ) • finTwoE1⟫_ℂ = 0 := by
      rw [inner_smul_right, finTwoE0_inner_E1, mul_zero]
    have hsq : ‖finTwoE0 + (Real.sqrt d : ℂ) • finTwoE1‖ ^ 2 = 1 + d := by
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_e, finTwoE0_norm,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg d), finTwoE1_norm]
      simp only [mul_one, Real.mul_self_sqrt hd_pos.le]
    have hnorm : ‖finTwoE0 + (Real.sqrt d : ℂ) • finTwoE1‖ = Real.sqrt (1 + d) := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg (1 + d)),
      hnorm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]
  let R_std : HilbertEffect Fin2 :=
    ⟨InnerProductSpace.rankOne ℂ z_std z_std,
      (InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) hz_std_norm).mem_Icc⟩
  have hR_ne := rankOne_effect_ne_zero_ne_one hz_std_norm
  obtain ⟨z', _, hz', _, _, hΦR_eq, _⟩ := rankOne_of_isStarProjection_finTwo
    (isStarProjection_map_of_isStarProjection Φ
      (InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) hz_std_norm))
    (fun h ↦ hR_ne.1 (hbij.1 (h.trans (phi_map_zero Φ).symm)))
    (fun h ↦ hR_ne.2 (hbij.1 (h.trans (phi_map_one Φ).symm)))
  have hz'v'_sq : ‖⟪z', v'⟫_ℂ‖ ^ 2 = (1 + Real.sqrt d) ^ 2 / (2 * (1 + d)) := by
    have hp := norm_inner_sq_preserved Φ hz_std_norm finTwoPlus_norm hz' rfl coe_finTwoProjB0
      hΦR_eq hΦQ_eq
    have hin_z : ⟪z_std, finTwoPlus⟫_ℂ =
        (((Real.sqrt (1 + d))⁻¹ * (Real.sqrt 2)⁻¹ * (1 + Real.sqrt d) : ℝ) : ℂ) := by
      simp only [z_std, finTwoPlus, inner_smul_left, inner_smul_right, inner_add_left,
        inner_add_right, finTwoE0_inner_E0, finTwoE0_inner_E1, finTwoE1_inner_E0,
        finTwoE1_inner_E1, map_inv₀, Complex.conj_ofReal]
      push_cast; ring
    rw [hin_z, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hp
    have h1d_ne : 1 + d ≠ 0 := by positivity
    rw [hp, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by norm_num)]
    field_simp
  have hstd_A0Q : standardSeqProd finTwoDiagA0 Q = smulEffect c_std hc_std0 hc_std1 R_std := by
    apply HilbertEffect.ext
    have hs0 : CFC.sqrt finTwoDiagA0.1 finTwoE0 = finTwoE0 := by
      rw [ContinuousLinearMap.cfcSqrt_apply_of_apply_eq_smul finTwoDiagA0.nonneg
        finTwoDiagA0_eig_zero]
      change (Real.sqrt 1 : ℂ) • finTwoE0 = finTwoE0
      rw [Real.sqrt_one, Complex.ofReal_one, one_smul]
    have hs1 : CFC.sqrt finTwoDiagA0.1 finTwoE1 = (Real.sqrt d : ℂ) • finTwoE1 :=
      ContinuousLinearMap.cfcSqrt_apply_of_apply_eq_smul finTwoDiagA0.nonneg finTwoDiagA0_eig_one
    have hsu : CFC.sqrt finTwoDiagA0.1 finTwoPlus = (Real.sqrt c_std : ℂ) • z_std := by
      rw [finTwoPlus, map_smul, map_add, hs0, hs1]
      dsimp only [z_std, c_std]
      rw [smul_smul]; congr 1
      rw [Real.sqrt_div (by positivity) 2, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul]
      congr 1
      have h1d : Real.sqrt (1 + d) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
      have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      field_simp
    rw [coe_standardSeqProd, coe_finTwoProjB0]
    change CFC.sqrt finTwoDiagA0.1 ∘L (InnerProductSpace.rankOne ℂ finTwoPlus finTwoPlus ∘L
        CFC.sqrt finTwoDiagA0.1) = (c_std : ℂ) • InnerProductSpace.rankOne ℂ z_std z_std
    rw [InnerProductSpace.rankOne_comp, ContinuousLinearMap.adjoint_cfcSqrt,
      InnerProductSpace.comp_rankOne, hsu]
    ext1 x
    simp only [smul_apply, InnerProductSpace.rankOne_apply, inner_smul_left,
      Complex.conj_ofReal, smul_smul]
    congr 1
    rw [mul_comm (Real.sqrt c_std : ℂ) ⟪z_std, x⟫_ℂ, mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hc_std0, mul_comm]
  have hΦ_std_eq : (liuWuSeqProd (Φ finTwoDiagA0) (Φ Q)).1 =
      (c_std : ℂ) • InnerProductSpace.rankOne ℂ z' z' := by
    have hmap := congrArg Subtype.val (phi_map_sprod Φ finTwoDiagA0 Q)
    rw [← hmap, hstd_A0Q, map_smul_unit Φ c_std hc_std0 hc_std1 R_std, hΦR_eq]
  let fA := opFun (liuWuSeqFun (Φ finTwoDiagA0)) (Φ finTwoDiagA0)
  have hu'u' : ⟪u', u'⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu']; simp
  have hw'w' : ⟪w', w'⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw']; simp
  have hw'u' : ⟪w', u'⟫_ℂ = 0 := by rw [← inner_conj_symm (𝕜 := ℂ) w' u', huw', map_zero]
  have hΦA0_u' : (Φ finTwoDiagA0).1 u' = ((1 : ℝ) : ℂ) • u' := by
    rw [hΦA0_eq, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, hu'u', hw'u', zero_smul, smul_zero, add_zero,
      Complex.ofReal_one]
  have hΦA0_w' : (Φ finTwoDiagA0).1 w' = (d : ℂ) • w' := by
    rw [hΦA0_eq, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, huw', hw'w', zero_smul, zero_add, one_smul]
  have hd_val : liuWuSeqFun (Φ finTwoDiagA0) d = (Real.sqrt d : ℂ) * (-Complex.I) := by
    have hsr : Real.sqrt d = Real.exp (-Real.pi / 4) := by
      dsimp [d]
      rw [← Real.sqrt_sq (Real.exp_pos (-Real.pi / 4)).le, ← Real.exp_nat_mul]
      congr 2; ring
    rw [liuWuSeqFun_def, liuWuPowFun_pos _ hd_pos, Real.log_exp, hsr, Complex.ofReal_exp,
      ← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hfA_u' : fA u' = u' := by
    rw [opFun_apply_of_apply_eq_smul _ hΦA0_u', liuWuSeqFun_def, liuWuPowFun_one, one_smul]
  have hfA_w' : fA w' = ((Real.sqrt d : ℂ) * (-Complex.I)) • w' := by
    rw [opFun_apply_of_apply_eq_smul _ hΦA0_w', hd_val]
  let y : Fin2 := fA v'
  have hy_repr : y = ⟪u', v'⟫_ℂ • u' + (((Real.sqrt d : ℂ) * (-Complex.I)) * ⟪w', v'⟫_ℂ) • w' := by
    dsimp only [y]
    have hv'_repr := orthonormal_two_sum_repr hu' hw' huw' v'
    conv_lhs => rw [hv'_repr, map_add, map_smul, map_smul, hfA_u', hfA_w', smul_smul, mul_comm]
  have hΦ_lw_eq : (liuWuSeqProd (Φ finTwoDiagA0) (Φ Q)).1 = InnerProductSpace.rankOne ℂ y y := by
    rw [coe_liuWuSeqProd, generalSeqProd_def, hΦQ_eq]
    change fA ∘L (InnerProductSpace.rankOne ℂ v' v' ∘L fA.adjoint) = _
    rw [InnerProductSpace.rankOne_comp, ContinuousLinearMap.adjoint_adjoint,
      InnerProductSpace.comp_rankOne]
  have hkey := congrArg (fun T : Fin2 →L[ℂ] Fin2 ↦ ⟪v', T v'⟫_ℂ) (hΦ_std_eq.symm.trans hΦ_lw_eq)
  have hlhs_val : ⟪v', ((c_std : ℂ) • InnerProductSpace.rankOne ℂ z' z') v'⟫_ℂ =
      (((1 + Real.sqrt d) ^ 2 / 4 : ℝ) : ℂ) := by
    rw [smul_apply, InnerProductSpace.rankOne_apply, inner_smul_right, inner_smul_right,
      inner_mul_inner_rev z' v', hz'v'_sq, ← Complex.ofReal_mul]
    congr 1; dsimp [c_std]
    have h1d : 1 + d ≠ 0 := by positivity
    field_simp; norm_num
  have hrhs_in : ⟪v', y⟫_ℂ = (1 / 2 : ℂ) - ((Real.sqrt d / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hy_repr, inner_add_right, inner_smul_right, inner_smul_right, inner_mul_inner_rev u' v',
      mul_assoc _ ⟪w', v'⟫_ℂ ⟪v', w'⟫_ℂ, inner_mul_inner_rev w' v', hu'v'_sq, hw'v'_sq]
    push_cast; ring
  have hrhs_val : ⟪v', InnerProductSpace.rankOne ℂ y y v'⟫_ℂ = (((1 + d) / 4 : ℝ) : ℂ) := by
    rw [InnerProductSpace.rankOne_apply, inner_smul_right,
      ← inner_conj_symm (𝕜 := ℂ) y v', hrhs_in]
    have hsqd : (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, map_div₀, map_one,
      map_ofNat]
    push_cast
    linear_combination (1 / 4 : ℂ) * hsqd - ((Real.sqrt d : ℂ) ^ 2 / 4) * Complex.I_sq
  rw [hlhs_val, hrhs_val] at hkey
  have hreal := Complex.ofReal_injective hkey
  have hpos : 0 < Real.sqrt d / 2 := half_pos (Real.sqrt_pos.mpr hd_pos)
  linarith [Real.mul_self_sqrt hd_pos.le]

end SequentialEquivRefutation

section NonVacuityAndErratum

/-- **Standing-hypothesis non-vacuity for `Theorem 2`**: on `H = EuclideanSpace ℂ (Fin 2)` with
`f = liuWuSeqFun`, all standing and local hypotheses of `Theorem 2` (`SeqCondI`, `SeqCondII`,
`SatisfiesSeqAxioms`, nontriviality, and finite-dimensionality) hold jointly. -/
theorem nonvacuity_theorem2_standing_hypotheses :
    SeqCondI (liuWuSeqFun (H := EuclideanSpace ℂ (Fin 2))) ∧
      SeqCondII (liuWuSeqFun (H := EuclideanSpace ℂ (Fin 2))) ∧
      SatisfiesSeqAxioms (liuWuSeqProd (H := EuclideanSpace ℂ (Fin 2))) ∧
      Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      FiniteDimensional ℂ (EuclideanSpace ℂ (Fin 2)) :=
  ⟨seqCondI_liuWuSeqFun, seqCondII_liuWuSeqFun, satisfiesSeqAxioms_liuWuSeqProd,
    inferInstance, inferInstance⟩

/-- **Sharp repair of the background Lüders composition claim (`main.tex:97-98`)**: when `A` and
`B` commute (`Commute A.1 B.1`), `Φ_L^B ∘ Φ_L^A = Φ_L^{A ∘ B}`. -/
theorem luedersOp_comp_eq_of_commute {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : HilbertEffect H}
    (hAB : Commute A.1 B.1) (T : H →L[ℂ] H) :
    luedersOp B (luedersOp A T) = luedersOp (standardSeqProd A B) T := by
  have hsqrt_comm : Commute (CFC.sqrt A.1) (CFC.sqrt B.1) := by
    have h1 : Commute (CFC.sqrt A.1) B.1 := by
      rw [CFC.sqrt_eq_real_sqrt A.1 A.nonneg, cfcₙ_eq_cfc]; exact hAB.cfc_real Real.sqrt
    rw [CFC.sqrt_eq_real_sqrt B.1 B.nonneg, cfcₙ_eq_cfc]
    exact (h1.symm.cfc_real Real.sqrt).symm
  have hprod_sqrt : CFC.sqrt A.1 ∘L CFC.sqrt B.1 = CFC.sqrt (standardSeqProd A B).1 := by
    symm
    apply CFC.sqrt_unique
    · rw [ContinuousLinearMap.mul_def, standardSeqProd_eq_mul_of_commute hAB]
      simp only [← ContinuousLinearMap.mul_def]
      calc CFC.sqrt A.1 * CFC.sqrt B.1 * (CFC.sqrt A.1 * CFC.sqrt B.1)
          = CFC.sqrt A.1 * (CFC.sqrt B.1 * CFC.sqrt A.1) * CFC.sqrt B.1 := by
              simp only [mul_assoc]
        _ = CFC.sqrt A.1 * (CFC.sqrt A.1 * CFC.sqrt B.1) * CFC.sqrt B.1 := by rw [hsqrt_comm.eq]
        _ = (CFC.sqrt A.1 * CFC.sqrt A.1) * (CFC.sqrt B.1 * CFC.sqrt B.1) := by
              simp only [mul_assoc]
        _ = A.1 * B.1 := by
              simp only [ContinuousLinearMap.mul_def,
                ContinuousLinearMap.cfcSqrt_comp_cfcSqrt A.nonneg,
                ContinuousLinearMap.cfcSqrt_comp_cfcSqrt B.nonneg]
    · rw [← ContinuousLinearMap.mul_def]
      exact Commute.mul_nonneg (CFC.sqrt_nonneg A.1) (CFC.sqrt_nonneg B.1) hsqrt_comm
  have hBA_sqrt : CFC.sqrt B.1 ∘L CFC.sqrt A.1 = CFC.sqrt (standardSeqProd A B).1 := by
    rw [← ContinuousLinearMap.mul_def, hsqrt_comm.symm.eq, ContinuousLinearMap.mul_def, hprod_sqrt]
  calc luedersOp B (luedersOp A T)
      = (CFC.sqrt B.1 ∘L CFC.sqrt A.1) ∘L T ∘L (CFC.sqrt A.1 ∘L CFC.sqrt B.1) := by
          simp only [luedersOp_def, ContinuousLinearMap.comp_assoc]
    _ = luedersOp (standardSeqProd A B) T := by rw [hBA_sqrt, hprod_sqrt, luedersOp_def]

private lemma luedersOp_finTwo_one_ne :
    let A : HilbertEffect Fin2 :=
      ⟨InnerProductSpace.rankOne ℂ finTwoE0 finTwoE0,
        (InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) finTwoE0_norm).mem_Icc⟩
    luedersOp finTwoProjB0 (luedersOp A (1 : HilbertEffect Fin2).1) ≠
      luedersOp (standardSeqProd A finTwoProjB0) (1 : HilbertEffect Fin2).1 := by
  intro A heq
  let B : HilbertEffect Fin2 := finTwoProjB0
  have hA_proj := InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) finTwoE0_norm
  have hsqrtA : CFC.sqrt A.1 = A.1 := cfcSqrt_eq_self_of_proj hA_proj
  have hB_proj : IsStarProjection B.1 := by
    change IsStarProjection (InnerProductSpace.rankOne ℂ finTwoPlus finTwoPlus)
    exact InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) finTwoPlus_norm
  have hsqrtB : CFC.sqrt B.1 = B.1 := cfcSqrt_eq_self_of_proj hB_proj
  have hlhs_simp : luedersOp B (luedersOp A (1 : HilbertEffect _).1) = B.1 ∘L A.1 ∘L B.1 := by
    rw [luedersOp_def, luedersOp_def, hsqrtB, hsqrtA, HilbertEffect.coe_one,
      ← ContinuousLinearMap.mul_def (1 : _ →L[ℂ] _), one_mul]
    rw [← ContinuousLinearMap.mul_def A.1 A.1, hA_proj.isIdempotentElem]
  have hrhs_simp : luedersOp (standardSeqProd A B) (1 : HilbertEffect _).1 =
      A.1 ∘L B.1 ∘L A.1 := by
    rw [luedersOp_def, HilbertEffect.coe_one, ← ContinuousLinearMap.mul_def (1 : _ →L[ℂ] _),
      one_mul, ContinuousLinearMap.cfcSqrt_comp_cfcSqrt (standardSeqProd A B).nonneg,
      coe_standardSeqProd, hsqrtA]
  have heval := congrArg (fun T : Fin2 →L[ℂ] Fin2 ↦ ⟪finTwoE1, T finTwoE1⟫_ℂ) heq
  rw [hlhs_simp, hrhs_simp] at heval
  have h1_rhs : ⟪finTwoE1, (A.1 ∘L B.1 ∘L A.1) finTwoE1⟫_ℂ = 0 := by
    have hAe1 : A.1 finTwoE1 = 0 := by
      change InnerProductSpace.rankOne ℂ finTwoE0 finTwoE0 finTwoE1 = 0
      rw [InnerProductSpace.rankOne_apply, finTwoE0_inner_E1, zero_smul]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hAe1, map_zero, map_zero,
      inner_zero_right]
  have h1_lhs : ⟪finTwoE1, (B.1 ∘L A.1 ∘L B.1) finTwoE1⟫_ℂ = (1 / 4 : ℂ) := by
    have hBe1 : B.1 finTwoE1 = ((Real.sqrt 2)⁻¹ : ℂ) • finTwoPlus := by
      change InnerProductSpace.rankOne ℂ finTwoPlus finTwoPlus finTwoE1 = _
      rw [InnerProductSpace.rankOne_apply, finTwoPlus_inner_E1]
    have hABe1 : A.1 (B.1 finTwoE1) =
        (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) • finTwoE0 := by
      rw [hBe1, map_smul]
      change ((Real.sqrt 2)⁻¹ : ℂ) • InnerProductSpace.rankOne ℂ finTwoE0 finTwoE0 finTwoPlus = _
      rw [InnerProductSpace.rankOne_apply, finTwoE0_inner_plus, smul_smul,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hABe1, map_smul,
      inner_smul_right]
    change (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ⟪finTwoE1, InnerProductSpace.rankOne ℂ finTwoPlus finTwoPlus finTwoE0⟫_ℂ = 1 / 4
    rw [InnerProductSpace.rankOne_apply, inner_smul_right, finTwoPlus_inner_E0,
      finTwoE1_inner_plus, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [show ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) =
        ((Real.sqrt 2) ^ 2)⁻¹ * ((Real.sqrt 2) ^ 2)⁻¹ by ring,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h1_lhs, h1_rhs] at heval
  norm_num at heval

/-- **Counterexample to the unconditioned background composition claim (`main.tex:97-98`)**:
there exist non-commuting effects `A, B, T ∈ E(ℂ²)` with
`luedersOp B (luedersOp A T.1) ≠ luedersOp (standardSeqProd A B) T.1`. -/
theorem luedersOp_comp_ne_example :
    ∃ A B T : HilbertEffect (EuclideanSpace ℂ (Fin 2)),
      luedersOp B (luedersOp A T.1) ≠ luedersOp (standardSeqProd A B) T.1 :=
  ⟨⟨InnerProductSpace.rankOne ℂ finTwoE0 finTwoE0,
      (InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) finTwoE0_norm).mem_Icc⟩,
    finTwoProjB0, 1, luedersOp_finTwo_one_ne⟩

/-- **Density-operator counterexample to the unconditioned Lüders composition claim
(`main.tex:97-98`)**: there exist non-commuting effects `A, B ∈ E(ℂ²)` and a unit-trace density
effect `W = (1 / 2) I ∈ E(ℂ²)` (`Tr(W) = 1`) with
`luedersOp B (luedersOp A W.1) ≠ luedersOp (standardSeqProd A B) W.1`. -/
theorem luedersOp_comp_ne_density_example :
    ∃ A B W : HilbertEffect (EuclideanSpace ℂ (Fin 2)),
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2)) W.1.toLinearMap = 1 ∧
      luedersOp B (luedersOp A W.1) ≠ luedersOp (standardSeqProd A B) W.1 := by
  let A : HilbertEffect Fin2 :=
    ⟨InnerProductSpace.rankOne ℂ finTwoE0 finTwoE0,
      (InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) finTwoE0_norm).mem_Icc⟩
  let W : HilbertEffect Fin2 := smulEffect (1 / 2) (by norm_num) (by norm_num) 1
  refine ⟨A, finTwoProjB0, W, ?_, fun heq ↦ ?_⟩
  · change LinearMap.trace ℂ Fin2 (((1 / 2 : ℝ) : ℂ) • (LinearMap.id : Fin2 →ₗ[ℂ] Fin2)) = 1
    rw [map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin]
    norm_num
  · have hlhs : luedersOp finTwoProjB0 (luedersOp A W.1) =
        ((1 / 2 : ℝ) : ℂ) • luedersOp finTwoProjB0 (luedersOp A (1 : HilbertEffect Fin2).1) := by
      simp only [W, smulEffect, luedersOp_def, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.smul_comp]
    have hrhs : luedersOp (standardSeqProd A finTwoProjB0) W.1 =
        ((1 / 2 : ℝ) : ℂ) •
          luedersOp (standardSeqProd A finTwoProjB0) (1 : HilbertEffect Fin2).1 := by
      simp only [W, smulEffect, luedersOp_def, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.smul_comp]
    rw [hlhs, hrhs] at heq
    exact luedersOp_finTwo_one_ne (smul_right_injective (Fin2 →L[ℂ] Fin2) (by norm_num) heq)

end NonVacuityAndErratum

end

end Papers.arxiv_1009_2593
