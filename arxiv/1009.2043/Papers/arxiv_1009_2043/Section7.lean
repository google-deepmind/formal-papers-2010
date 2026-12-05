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

public import PaperLib.Analysis.SpecialFunctions.ComplexSincProduct
public import Papers.arxiv_1009_2043.Section6b

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 7: Approximation of Biorthogonal Functions and Recovery of Levinson's Theorem

Formalizes Section 7 (`\label{S:6}`, lines 747–852) of Benjamin Aaron Bailey, *Sampling and
Recovery of Multidimensional Bandlimited Functions via Frames*, `arXiv:1009.2043`, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Definition 7.1** (`main.tex:751–753`): `Papers.«arxiv-1009.2043».IsKadecSequence`,
  `Papers.«arxiv-1009.2043».isKadecSequence_iff_iSup`.
* **Definition 7.3 & Orthogonal Truncation Projection** (`main.tex:766–770`):
  `Papers.«arxiv-1009.2043».truncNodeSeq`, `Papers.«arxiv-1009.2043».truncExp1DLp`,
  `Papers.«arxiv-1009.2043».expSpanProj1D`, `Papers.«arxiv-1009.2043».expSpanProj1D_properties`.
* **Proposition 7.4** (`\label{asdf}`, equation `\label{asdfg}`, `main.tex:772–791`):
  `Papers.«arxiv-1009.2043».truncPreframe_rieszBasis_and_invNorm`.
* **Lemma 7.5** (`\label{biorthapprox}`, `main.tex:794–818`):
  `Papers.«arxiv-1009.2043».preframeBiorthExp1D`, `Papers.«arxiv-1009.2043».preframeBiorthSincPW`,
  `Papers.«arxiv-1009.2043».tendsto_truncBiorthSincPW`.
* **Theorem 7.2** (`\label{levinsonlike}`, equations `(23)`–`(24)`, `main.tex:755–764`):
  `Papers.«arxiv-1009.2043».biorthogonal_sinc_canonicalProd`,
  `Papers.«arxiv-1009.2043».biorthogonal_sinc_canonicalProd_of_ne`.
* **Levinson's Theorem** (`main.tex:850`):
  `Papers.«arxiv-1009.2043».levinson_kadec_biorthogonal_sinc`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_1009_2043

/-! ### 1. Definition 7.1: Kadec Sequences (`main.tex:751–753`) -/

section KadecSequences

/-- **Definition 7.1** (`main.tex:751–753`): a sequence `t : ℤ → ℝ` is a *Kadec sequence* if
`sup_{n ∈ ℤ} |t_n - n| = D < 1/4`. -/
def IsKadecSequence (t : ℤ → ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ D < 1 / 4 ∧ ∀ n : ℤ, |t n - (n : ℝ)| ≤ D

theorem isKadecSequence_def (t : ℤ → ℝ) :
    IsKadecSequence t ↔ ∃ D : ℝ, 0 ≤ D ∧ D < 1 / 4 ∧ ∀ n : ℤ, |t n - (n : ℝ)| ≤ D :=
  Iff.rfl

/-- Equivalence of `IsKadecSequence t` with boundedness of `n ↦ |t n - n|` and
`⨆ n : ℤ, |t n - n| < 1/4` (`main.tex:752`). -/
theorem isKadecSequence_iff_iSup (t : ℤ → ℝ) :
    IsKadecSequence t ↔
      BddAbove (Set.range fun n : ℤ ↦ |t n - (n : ℝ)|) ∧
        (⨆ n : ℤ, |t n - (n : ℝ)|) < 1 / 4 := by
  constructor
  · rintro ⟨D, _, hD₁, ht⟩
    have hbdd : BddAbove (Set.range fun n : ℤ ↦ |t n - (n : ℝ)|) := by
      refine ⟨D, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact ht n
    exact ⟨hbdd, (ciSup_le fun n ↦ ht n).trans_lt hD₁⟩
  · rintro ⟨hbdd, hsup⟩
    refine ⟨⨆ n : ℤ, |t n - (n : ℝ)|,
      (abs_nonneg _).trans (le_ciSup hbdd 0), hsup, fun n ↦ le_ciSup hbdd n⟩

end KadecSequences

/-! ### 2. Definition 7.3, Projection `P_l`, and Proposition 7.4 (`\label{asdf}`) -/

section TruncatedPreframe

/-- **Definition 7.3** (`main.tex:766–768`): the `l`-truncated node sequence `t_{l,n}` equals
`t_n` for `|n| ≤ l` and `n` for `|n| > l`. -/
def truncNodeSeq (t : ℤ → ℝ) (l : ℕ) (n : ℤ) : ℝ :=
  if n.natAbs ≤ l then t n else (n : ℝ)

theorem truncNodeSeq_def (t : ℤ → ℝ) (l : ℕ) (n : ℤ) :
    truncNodeSeq t l n = if n.natAbs ≤ l then t n else (n : ℝ) :=
  rfl

theorem truncNodeSeq_of_le (t : ℤ → ℝ) {l : ℕ} {n : ℤ} (hn : n.natAbs ≤ l) :
    truncNodeSeq t l n = t n := by
  simp [truncNodeSeq_def, hn]

theorem truncNodeSeq_of_gt (t : ℤ → ℝ) {l : ℕ} {n : ℤ} (hn : l < n.natAbs) :
    truncNodeSeq t l n = (n : ℝ) := by
  simp [truncNodeSeq_def, not_le.mpr hn]

theorem ofReal_truncNodeSeq_eq_truncSeq (t : ℤ → ℝ) (l : ℕ) (n : ℤ) :
    (truncNodeSeq t l n : ℂ) = Complex.truncSeq (fun k : ℤ ↦ (t k : ℂ)) l n := by
  rcases le_or_gt n.natAbs l with hle | hgt
  · rw [truncNodeSeq_of_le t hle, Complex.truncSeq_apply_le hle]
  · rw [truncNodeSeq_of_gt t hgt, Complex.truncSeq_apply_gt hgt, Complex.ofReal_intCast]

/-- **Definition 7.3** (`main.tex:767`): the `l`-truncated exponential family
`f_{l,n}(x) = (2π)^{-1/2} e^{i t_{l,n} x}` in `L²([-π, π]^1)`. -/
def truncExp1DLp (t : ℤ → ℝ) (l : ℕ) (n : ℤ) : Lp ℂ 2 (volume.restrict (piCube 1)) :=
  exp1DLp (truncNodeSeq t l n)

theorem truncExp1DLp_def (t : ℤ → ℝ) (l : ℕ) (n : ℤ) :
    truncExp1DLp t l n = exp1DLp (truncNodeSeq t l n) :=
  rfl

/-- Orthogonal projection `P_l : L²([-π, π]^1) →L[ℂ] L²([-π, π]^1)` onto
`span {e_{-l}, …, e_l}` (`main.tex:770`). -/
def expSpanProj1D (l : ℕ) :
    Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)) :=
  ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
    ContinuousLinearMap.smulRight
      ((lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k).comp
        exp1DHilbertBasis.repr.toLinearIsometry.toContinuousLinearMap)
      (exp1DHilbertBasis k)

theorem expSpanProj1D_apply (l : ℕ) (x : Lp ℂ 2 (volume.restrict (piCube 1))) :
    expSpanProj1D l x =
      ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
        (exp1DHilbertBasis.repr x k) • exp1DHilbertBasis k := by
  dsimp only [expSpanProj1D]
  rw [sum_apply]
  rfl

private lemma mem_Icc_neg_iff_natAbs_le (l : ℕ) (n : ℤ) :
    n ∈ Finset.Icc (-(l : ℤ)) (l : ℤ) ↔ n.natAbs ≤ l := by
  rw [Finset.mem_Icc]
  omega

theorem expSpanProj1D_apply_basis_of_le {l : ℕ} {n : ℤ} (hn : n.natAbs ≤ l) :
    expSpanProj1D l (exp1DHilbertBasis n) = exp1DHilbertBasis n := by
  rw [expSpanProj1D_apply, Finset.sum_eq_single n]
  · rw [exp1DHilbertBasis.repr_self, lp.single_apply, Pi.single_eq_same, one_smul]
  · intro k _ hkn
    rw [exp1DHilbertBasis.repr_self, lp.single_apply, Pi.single_eq_of_ne hkn, zero_smul]
  · intro hnot
    exact absurd ((mem_Icc_neg_iff_natAbs_le l n).mpr hn) hnot

theorem expSpanProj1D_apply_basis_of_gt {l : ℕ} {n : ℤ} (hn : l < n.natAbs) :
    expSpanProj1D l (exp1DHilbertBasis n) = 0 := by
  rw [expSpanProj1D_apply]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkn : k ≠ n := fun h ↦ by
    subst h
    exact absurd ((mem_Icc_neg_iff_natAbs_le l k).mp hk) (not_le.mpr hn)
  rw [exp1DHilbertBasis.repr_self, lp.single_apply, Pi.single_eq_of_ne hkn, zero_smul]

theorem isSelfAdjoint_expSpanProj1D (l : ℕ) : IsSelfAdjoint (expSpanProj1D l) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  simp only [ContinuousLinearMap.coe_coe]
  rw [expSpanProj1D_apply, expSpanProj1D_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, exp1DHilbertBasis.repr_apply_apply,
    exp1DHilbertBasis.repr_apply_apply, inner_conj_symm, mul_comm]

theorem norm_expSpanProj1D_le_one (l : ℕ) : ‖expSpanProj1D l‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖expSpanProj1D l x‖ ^ 2 =
      ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ), ‖exp1DHilbertBasis.repr x k‖ ^ 2 := by
    rw [expSpanProj1D_apply]
    exact norm_sq_sum_smul_orthonormal_finset exp1DHilbertBasis.orthonormal _ _
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hhs := lp.hasSum_norm (p := 2) (by rw [h2]; positivity) (exp1DHilbertBasis.repr x)
  rw [h2] at hhs
  have hhs' : HasSum (fun k : ℤ ↦ ‖exp1DHilbertBasis.repr x k‖ ^ 2) (‖x‖ ^ 2) := by
    simpa [Real.rpow_two, exp1DHilbertBasis.repr.norm_map] using hhs
  have hle_sq : ‖expSpanProj1D l x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hsq, ← hhs'.tsum_eq]
    exact hhs'.summable.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq

/-- Structural orthogonal-projection properties of `expSpanProj1D l` (`main.tex:770`):
idempotence, self-adjointness, range equal to `span {e_{-l}, …, e_l}`, and strong convergence
`(1 - P_l) x → 0` as `l → ∞`. -/
theorem expSpanProj1D_properties (l : ℕ) :
    (expSpanProj1D l).comp (expSpanProj1D l) = expSpanProj1D l ∧
      IsSelfAdjoint (expSpanProj1D l) ∧
      LinearMap.range (expSpanProj1D l : Lp ℂ 2 (volume.restrict (piCube 1)) →ₗ[ℂ] _) =
        Submodule.span ℂ (exp1DHilbertBasis '' ↑(Finset.Icc (-(l : ℤ)) (l : ℤ))) ∧
      ∀ x : Lp ℂ 2 (volume.restrict (piCube 1)),
        Tendsto (fun m : ℕ ↦ (1 - expSpanProj1D m) x) atTop (𝓝 0) := by
  refine ⟨?_, isSelfAdjoint_expSpanProj1D l, ?_, fun x ↦ ?_⟩
  · ext1 x
    rw [ContinuousLinearMap.comp_apply, expSpanProj1D_apply l x, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [map_smul, expSpanProj1D_apply_basis_of_le ((mem_Icc_neg_iff_natAbs_le l k).mp hk)]
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change expSpanProj1D l x ∈ _
      rw [expSpanProj1D_apply]
      refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨exp1DHilbertBasis k,
        expSpanProj1D_apply_basis_of_le ((mem_Icc_neg_iff_natAbs_le l k).mp hk)⟩
  · have hIcc_top : Tendsto (fun m : ℕ ↦ Finset.Icc (-(m : ℤ)) (m : ℤ)) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun K ↦ ?_
      refine ⟨K.sup Int.natAbs, fun m hm z hz ↦ Finset.mem_Icc.mpr ?_⟩
      have hle : z.natAbs ≤ m := (Finset.le_sup (f := Int.natAbs) hz).trans hm
      omega
    have hlim : Tendsto (fun m : ℕ ↦ expSpanProj1D m x) atTop (𝓝 x) :=
      ((exp1DHilbertBasis.hasSum_repr x).comp hIcc_top).congr fun m ↦
        (expSpanProj1D_apply m x).symm
    have hsub := tendsto_const_nhds (x := x).sub hlim
    rw [sub_self] at hsub
    exact hsub.congr fun m ↦ by rw [sub_apply, one_apply_eq_self]

/-- **Proposition 7.4** (`\label{asdf}`, equation `\label{asdfg}`, `main.tex:772–791`):
if `L_op : L²([-π, π]^1) ≃L[ℂ] L²([-π, π]^1)` maps `e_n ↦ f_n = exp1DLp (t n)` and satisfies
`‖1 - L_op‖ ≤ δ < 1` (`0 ≤ δ`), then for every `l : ℕ`:
1. `(f_{l,n})_{n ∈ ℤ}` (`truncExp1DLp t l`) is a Riesz basis for `L²([-π, π]^1)` with bounds
   `(1 - δ)^2` and `(1 + δ)^2`;
2. there is a topological linear isomorphism `L_l : L²([-π, π]^1) ≃L[ℂ] L²([-π, π]^1)` mapping
   `e_n ↦ f_{l,n}` such that `1 - L_l = (1 - L_op) ∘ P_l` (equation `\label{asdfg}`) and
   `‖L_l⁻¹‖ ≤ (1 - δ)⁻¹`. -/
theorem truncPreframe_rieszBasis_and_invNorm {t : ℤ → ℝ}
    (L_op : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))
    (hL_basis : ∀ n : ℤ, L_op (exp1DHilbertBasis n) = exp1DLp (t n))
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hL_norm :
      ‖(1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
        L_op.toContinuousLinearMap‖ ≤ δ)
    (l : ℕ) :
    InnerProductSpace.IsRieszBasis ℂ (truncExp1DLp t l) ((1 - δ) ^ 2) ((1 + δ) ^ 2) ∧
      ∃ L_l : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)),
        (∀ n : ℤ, L_l (exp1DHilbertBasis n) = truncExp1DLp t l n) ∧
          (1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
              L_l.toContinuousLinearMap =
            ((1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
                L_op.toContinuousLinearMap).comp
              (expSpanProj1D l) ∧
          ‖L_l.symm.toContinuousLinearMap‖ ≤ (1 - δ)⁻¹ := by
  let H1 := Lp ℂ 2 (volume.restrict (piCube 1))
  let T_l : H1 →L[ℂ] H1 :=
    ((1 : H1 →L[ℂ] H1) - L_op.toContinuousLinearMap).comp (expSpanProj1D l)
  have hT_l_norm : ‖T_l‖ ≤ δ := by
    calc ‖T_l‖ ≤ ‖(1 : H1 →L[ℂ] H1) - L_op.toContinuousLinearMap‖ *
            ‖expSpanProj1D l‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ δ * 1 := mul_le_mul hL_norm (norm_expSpanProj1D_le_one l) (norm_nonneg _) hδ₀
      _ = δ := mul_one δ
  have hT_l_basis : ∀ n : ℤ,
      T_l (exp1DHilbertBasis n) = exp1DHilbertBasis n - truncExp1DLp t l n := fun n ↦ by
    change ((1 : H1 →L[ℂ] H1) - L_op.toContinuousLinearMap)
      (expSpanProj1D l (exp1DHilbertBasis n)) = _
    by_cases hn : n.natAbs ≤ l
    · rw [expSpanProj1D_apply_basis_of_le hn, sub_apply, one_apply_eq_self,
        ContinuousLinearEquiv.coe_coe, hL_basis n, truncExp1DLp_def, truncNodeSeq_of_le t hn]
    · have hgt : l < n.natAbs := not_le.mp hn
      rw [expSpanProj1D_apply_basis_of_gt hgt, map_zero, truncExp1DLp_def,
        truncNodeSeq_of_gt t hgt, ← exp1DHilbertBasis_apply n, sub_self]
  obtain ⟨⟨L_l, hL_l_coe, hL_l_b, hL_l_symm⟩, hrb⟩ :=
    exists_cle_and_isRieszBasis_of_norm_sub_le exp1DHilbertBasis T_l (truncExp1DLp t l)
      hδ₀ hδ₁ hT_l_norm hT_l_basis
  refine ⟨hrb, ⟨L_l, hL_l_b, ?_, hL_l_symm⟩⟩
  change (1 : H1 →L[ℂ] H1) - (L_l : H1 →L[ℂ] H1) = T_l
  rw [hL_l_coe, sub_sub_cancel]

end TruncatedPreframe

/-! ### 3. Lemma 7.5 (`\label{biorthapprox}`, `main.tex:794–818`) -/

section BiorthogonalApproximation

/-- Unique biorthogonal family `f_m^* := (L^*)⁻¹ e_m` in `L²([-π, π]^1)` associated with a
preframe isomorphism `L_op` mapping `e_n ↦ f_n` (`main.tex:805`). -/
def preframeBiorthExp1D
    (L_op : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))
    (m : ℤ) : Lp ℂ 2 (volume.restrict (piCube 1)) :=
  L_op.symm.toContinuousLinearMap.adjoint (exp1DHilbertBasis m)

/-- Image `G_m := (2π)^{-1/2} ℱ(f_m^*)` in `PW_{[-π, π]^1}` (`main.tex:794`). -/
def preframeBiorthSincPW
    (L_op : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))
    (m : ℤ) : PaleyWienerSpace (piCube 1) :=
  baileyFourierRestrictIso (piCube 1) (measurableSet_piCube 1) (preframeBiorthExp1D L_op m)

theorem inner_preframeBiorthExp1D
    (L_op : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))
    (n m : ℤ) :
    ⟪L_op (exp1DHilbertBasis n), preframeBiorthExp1D L_op m⟫_ℂ = if n = m then 1 else 0 := by
  dsimp only [preframeBiorthExp1D]
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe,
    L_op.symm_apply_apply]
  exact orthonormal_iff_ite.mp exp1DHilbertBasis.orthonormal n m

theorem inner_preframeBiorthSincPW {t : ℤ → ℝ}
    (L_op : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))
    (hL_basis : ∀ n : ℤ, L_op (exp1DHilbertBasis n) = exp1DLp (t n)) (n m : ℤ) :
    ⟪sincShiftPW (EuclideanSpace.single 0 (t n)), preframeBiorthSincPW L_op m⟫_ℂ =
      if n = m then 1 else 0 := by
  rw [← baileyFourierRestrictIso_exp1DLp (t n), preframeBiorthSincPW,
    LinearIsometryEquiv.inner_map_map, ← hL_basis n]
  exact inner_preframeBiorthExp1D L_op n m

/-- Uniqueness of biorthogonal elements in `PW_{[-π, π]^1}` for any Riesz basis of sinc shifts. -/
theorem eq_preframeBiorthSincPW_of_biorthogonal {t : ℤ → ℝ}
    (L_op : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))
    (hL_basis : ∀ n : ℤ, L_op (exp1DHilbertBasis n) = exp1DLp (t n))
    {A B : ℝ} (hrb : InnerProductSpace.IsRieszBasis ℂ (fun n : ℤ ↦ exp1DLp (t n)) A B)
    {m : ℤ} {G : PaleyWienerSpace (piCube 1)}
    (hG : ∀ n : ℤ, ⟪sincShiftPW (EuclideanSpace.single 0 (t n)), G⟫_ℂ =
      if n = m then 1 else 0) :
    G = preframeBiorthSincPW L_op m := by
  let iso := baileyFourierRestrictIso (piCube 1) (measurableSet_piCube 1)
  suffices hdiff : iso.symm G - preframeBiorthExp1D L_op m = 0 by
    have heq := sub_eq_zero.mp hdiff
    calc G = iso (iso.symm G) := (iso.apply_symm_apply G).symm
      _ = preframeBiorthSincPW L_op m := congrArg iso heq
  have horth_range : ∀ n : ℤ, ⟪exp1DLp (t n), iso.symm G - preframeBiorthExp1D L_op m⟫_ℂ = 0 := by
    intro n
    rw [inner_sub_right]
    have h1 : ⟪exp1DLp (t n), iso.symm G⟫_ℂ = if n = m then 1 else 0 := by
      rw [← iso.inner_map_map, iso.apply_symm_apply, baileyFourierRestrictIso_exp1DLp]
      exact hG n
    have h2 : ⟪exp1DLp (t n), preframeBiorthExp1D L_op m⟫_ℂ = if n = m then 1 else 0 := by
      rw [← hL_basis n]
      exact inner_preframeBiorthExp1D L_op n m
    rw [h1, h2, sub_self]
  have horth_span : ∀ u ∈ Submodule.span ℂ (Set.range fun n : ℤ ↦ exp1DLp (t n)),
      ⟪u, iso.symm G - preframeBiorthExp1D L_op m⟫_ℂ = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ hmem =>
        obtain ⟨n, rfl⟩ := hmem
        exact horth_range n
    | zero => exact inner_zero_left _
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
    | smul c x₁ _ ih₁ => rw [inner_smul_left, ih₁, mul_zero]
  have hdense := (InnerProductSpace.isRieszBasis_iff.mp hrb).2
  have hclosed : IsClosed
      {u : Lp ℂ 2 (volume.restrict (piCube 1)) |
        ⟪u, iso.symm G - preframeBiorthExp1D L_op m⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hclosure_sub := closure_minimal (fun u hu ↦ horth_span u hu) hclosed
  rw [hdense.closure_eq] at hclosure_sub
  exact inner_self_eq_zero.mp (hclosure_sub (Set.mem_univ _))

/-- Canonical `l`-truncated preframe isomorphism `L_l` from Proposition 7.4. -/
def truncPreframeEquiv {t : ℤ → ℝ}
    (L_op : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))
    (hL_basis : ∀ n : ℤ, L_op (exp1DHilbertBasis n) = exp1DLp (t n))
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hL_norm :
      ‖(1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
        L_op.toContinuousLinearMap‖ ≤ δ)
    (l : ℕ) :
    Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)) :=
  Classical.choose ((truncPreframe_rieszBasis_and_invNorm L_op hL_basis hδ₀ hδ₁ hL_norm l).2)

theorem truncPreframeEquiv_spec {t : ℤ → ℝ}
    (L_op : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))
    (hL_basis : ∀ n : ℤ, L_op (exp1DHilbertBasis n) = exp1DLp (t n))
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hL_norm :
      ‖(1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
        L_op.toContinuousLinearMap‖ ≤ δ)
    (l : ℕ) :
    let L_l := truncPreframeEquiv L_op hL_basis hδ₀ hδ₁ hL_norm l
    (∀ n : ℤ, L_l (exp1DHilbertBasis n) = truncExp1DLp t l n) ∧
      (1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
          L_l.toContinuousLinearMap =
        ((1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
            L_op.toContinuousLinearMap).comp
          (expSpanProj1D l) ∧
      ‖L_l.symm.toContinuousLinearMap‖ ≤ (1 - δ)⁻¹ :=
  Classical.choose_spec ((truncPreframe_rieszBasis_and_invNorm L_op hL_basis hδ₀ hδ₁ hL_norm l).2)

private lemma inner_apply_preframeBiorthExp1D
    (U : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))
    (x : Lp ℂ 2 (volume.restrict (piCube 1))) (m : ℤ) :
    ⟪U.toContinuousLinearMap x, preframeBiorthExp1D U m⟫_ℂ = ⟪x, exp1DHilbertBasis m⟫_ℂ := by
  change ⟪U x, U.symm.toContinuousLinearMap.adjoint (exp1DHilbertBasis m)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe, U.symm_apply_apply]

private lemma norm_preframeBiorthExp1D_sub_le
    (L_op L_l : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))
    {δ : ℝ} {l : ℕ} (m : ℤ)
    (hL_l_eq :
      (1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
          L_l.toContinuousLinearMap =
        ((1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
            L_op.toContinuousLinearMap).comp
          (expSpanProj1D l))
    (hL_l_symm_norm : ‖L_l.symm.toContinuousLinearMap‖ ≤ (1 - δ)⁻¹)
    {f_star w : Lp ℂ 2 (volume.restrict (piCube 1))}
    (hf_star : f_star = preframeBiorthExp1D L_op m)
    (hw : w = exp1DHilbertBasis m - f_star) :
    ‖preframeBiorthExp1D L_l m - f_star‖ ≤ (1 - δ)⁻¹ * ‖w - expSpanProj1D l w‖ := by
  have happly_Ll : L_l.toContinuousLinearMap.adjoint (preframeBiorthExp1D L_l m - f_star) =
      w - expSpanProj1D l w := by
    refine ext_inner_left ℂ fun x ↦ ?_
    have h1 := DFunLike.congr_fun hL_l_eq x
    rw [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      sub_apply, one_apply_eq_self] at h1
    have hLl_x : L_l.toContinuousLinearMap x =
        (x - expSpanProj1D l x) + L_op.toContinuousLinearMap (expSpanProj1D l x) := by
      rw [← sub_eq_zero] at h1 ⊢
      have hneg : L_l.toContinuousLinearMap x -
          ((x - expSpanProj1D l x) + L_op.toContinuousLinearMap (expSpanProj1D l x)) =
          -((x - L_l.toContinuousLinearMap x) -
            (expSpanProj1D l x - L_op.toContinuousLinearMap (expSpanProj1D l x))) := by abel
      rw [hneg, h1, neg_zero]
    have h_fl := inner_apply_preframeBiorthExp1D L_l x m
    have h_op : ⟪L_op.toContinuousLinearMap (expSpanProj1D l x), f_star⟫_ℂ =
        ⟪expSpanProj1D l x, exp1DHilbertBasis m⟫_ℂ := by
      rw [hf_star]
      exact inner_apply_preframeBiorthExp1D L_op (expSpanProj1D l x) m
    have h_sa : ⟪x, expSpanProj1D l w⟫_ℂ = ⟪expSpanProj1D l x, w⟫_ℂ :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
        (isSelfAdjoint_expSpanProj1D l) x w).symm
    rw [ContinuousLinearMap.adjoint_inner_right, inner_sub_right, h_fl, hLl_x, inner_add_left,
      h_op, inner_sub_right, h_sa, hw, inner_sub_right, inner_sub_right, inner_sub_left]
    ring
  have h1 := congrArg L_l.symm.toContinuousLinearMap.adjoint happly_Ll
  have h2 : L_l.symm.toContinuousLinearMap.adjoint
      (L_l.toContinuousLinearMap.adjoint (preframeBiorthExp1D L_l m - f_star)) =
      preframeBiorthExp1D L_l m - f_star := by
    refine ext_inner_left ℂ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    change ⟪L_l (L_l.symm x), preframeBiorthExp1D L_l m - f_star⟫_ℂ = _
    rw [L_l.apply_symm_apply]
  have hinv : preframeBiorthExp1D L_l m - f_star =
      L_l.symm.toContinuousLinearMap.adjoint (w - expSpanProj1D l w) :=
    h2.symm.trans h1
  rw [hinv]
  calc ‖L_l.symm.toContinuousLinearMap.adjoint (w - expSpanProj1D l w)‖
      ≤ ‖L_l.symm.toContinuousLinearMap.adjoint‖ * ‖w - expSpanProj1D l w‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖L_l.symm.toContinuousLinearMap‖ * ‖w - expSpanProj1D l w‖ := by
        rw [LinearIsometryEquiv.norm_map]
    _ ≤ (1 - δ)⁻¹ * ‖w - expSpanProj1D l w‖ :=
        mul_le_mul_of_nonneg_right hL_l_symm_norm (norm_nonneg _)

/-- **Lemma 7.5** (`\label{biorthapprox}`, `main.tex:796–818`): under the hypotheses of
Proposition 7.4, for each `m : ℤ`, the `l`-truncated biorthogonal functions
`G_{l,m} = preframeBiorthSincPW L_l m` converge to `G_m = preframeBiorthSincPW L_op m` in
`PW_{[-π, π]^1}` as `l → ∞`. -/
theorem tendsto_truncBiorthSincPW {t : ℤ → ℝ}
    (L_op : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))
    (hL_basis : ∀ n : ℤ, L_op (exp1DHilbertBasis n) = exp1DLp (t n))
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (hL_norm :
      ‖(1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
        L_op.toContinuousLinearMap‖ ≤ δ)
    (m : ℤ) :
    Tendsto
      (fun l : ℕ ↦
        preframeBiorthSincPW (truncPreframeEquiv L_op hL_basis hδ₀ hδ₁ hL_norm l) m)
      atTop (𝓝 (preframeBiorthSincPW L_op m)) := by
  obtain ⟨f_star, hf_star⟩ :
      ∃ f_star : Lp ℂ 2 (volume.restrict (piCube 1)), f_star = preframeBiorthExp1D L_op m :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ :
      ∃ w : Lp ℂ 2 (volume.restrict (piCube 1)), w = exp1DHilbertBasis m - f_star :=
    ⟨_, rfl⟩
  have hw_proj : Tendsto (fun l : ℕ ↦ ‖w - expSpanProj1D l w‖) atTop (𝓝 0) := by
    have h : Tendsto (fun l : ℕ ↦ ‖(1 - expSpanProj1D l) w‖) atTop (𝓝 0) := by
      simpa using ((expSpanProj1D_properties 0).2.2.2 w).norm
    exact h.congr fun l ↦ by rw [sub_apply, one_apply_eq_self]
  have hbound : ∀ l : ℕ,
      ‖preframeBiorthExp1D (truncPreframeEquiv L_op hL_basis hδ₀ hδ₁ hL_norm l) m - f_star‖ ≤
        (1 - δ)⁻¹ * ‖w - expSpanProj1D l w‖ := fun l ↦ by
    obtain ⟨_, h1, h2⟩ := truncPreframeEquiv_spec L_op hL_basis hδ₀ hδ₁ hL_norm l
    exact norm_preframeBiorthExp1D_sub_le L_op _ m h1 h2 hf_star hw
  have hnorm_zero : Tendsto
      (fun l : ℕ ↦
        ‖preframeBiorthExp1D (truncPreframeEquiv L_op hL_basis hδ₀ hδ₁ hL_norm l) m - f_star‖)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (by simpa using hw_proj.const_mul (1 - δ)⁻¹)
  have hexp_lim : Tendsto
      (fun l : ℕ ↦ preframeBiorthExp1D (truncPreframeEquiv L_op hL_basis hδ₀ hδ₁ hL_norm l) m)
      atTop (𝓝 f_star) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_zero
  rw [hf_star] at hexp_lim
  exact ((baileyFourierRestrictIso (piCube 1) (measurableSet_piCube 1)).continuous.tendsto
    (preframeBiorthExp1D L_op m)).comp hexp_lim

end BiorthogonalApproximation

/-! ### 4. Theorem 7.2 (`\label{levinsonlike}`) and Levinson's Theorem (`main.tex:755–850`) -/

section LevinsonLikeTheorem

private lemma inner_exp1DLp_eq_sinc (a b : ℝ) :
    ⟪exp1DLp a, exp1DLp b⟫_ℂ = (Real.sinc (Real.pi * (a - b)) : ℂ) := by
  let iso := baileyFourierRestrictIso (piCube 1) (measurableSet_piCube 1)
  rw [← iso.inner_map_map, baileyFourierRestrictIso_exp1DLp, baileyFourierRestrictIso_exp1DLp]
  change ⟪RKHS.scalarKer (PaleyWienerSpace (piCube 1)) (EuclideanSpace.single 0 a),
    sincShiftPW (EuclideanSpace.single 0 b)⟫_ℂ = _
  rw [RKHS.inner_scalarKer_left, sincShiftPW_apply]
  congr 1
  rw [baileySINC_def, Fin.prod_univ_one]
  congr 1

private lemma norm_exp1DLp (a : ℝ) : ‖exp1DLp a‖ = 1 := by
  have hsq : ‖exp1DLp a‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_exp1DLp_eq_sinc, sub_self, mul_zero,
      Real.sinc_zero, Complex.ofReal_one]
    simp
  nlinarith [norm_nonneg (exp1DLp a)]

private lemma abs_sub_int_le_one_of_preframe_lt_one {t : ℤ → ℝ}
    (L_op : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))
    (hL_basis : ∀ n : ℤ, L_op (exp1DHilbertBasis n) = exp1DLp (t n))
    (hL_lt :
      ‖(1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
        L_op.toContinuousLinearMap‖ < 1)
    (n : ℤ) :
    |t n - (n : ℝ)| ≤ 1 := by
  let H1 := Lp ℂ 2 (volume.restrict (piCube 1))
  let en := exp1DHilbertBasis n
  let fn := exp1DLp (t n)
  have hdiff_lt : ‖en - fn‖ < 1 := by
    have heq : en - fn = ((1 : H1 →L[ℂ] H1) - L_op.toContinuousLinearMap) en := by
      rw [sub_apply, one_apply_eq_self, ContinuousLinearEquiv.coe_coe, hL_basis n]
    rw [heq]
    calc ‖((1 : H1 →L[ℂ] H1) - L_op.toContinuousLinearMap) en‖
        ≤ ‖(1 : H1 →L[ℂ] H1) - L_op.toContinuousLinearMap‖ * ‖en‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(1 : H1 →L[ℂ] H1) - L_op.toContinuousLinearMap‖ := by
          rw [exp1DHilbertBasis.orthonormal.1 n, mul_one]
      _ < 1 := hL_lt
  have hsq_lt : ‖en - fn‖ ^ 2 < 1 := by nlinarith [norm_nonneg (en - fn)]
  have hsq_eq : ‖en - fn‖ ^ 2 = 2 - 2 * Real.sinc (Real.pi * (t n - (n : ℝ))) := by
    have h1 := norm_sub_sq (𝕜 := ℂ) en fn
    have hre : RCLike.re ⟪en, fn⟫_ℂ = Real.sinc (Real.pi * (t n - (n : ℝ))) := by
      dsimp only [en, fn]
      rw [exp1DHilbertBasis_apply n, inner_exp1DLp_eq_sinc]
      change (Real.sinc (Real.pi * ((n : ℝ) - t n)) : ℂ).re = _
      rw [Complex.ofReal_re,
        show Real.pi * ((n : ℝ) - t n) = -(Real.pi * (t n - (n : ℝ))) by ring, Real.sinc_neg]
    rw [h1, exp1DHilbertBasis.orthonormal.1 n, norm_exp1DLp (t n), hre]
    ring
  have hsinc_gt : 1 / 2 < Real.sinc (Real.pi * (t n - (n : ℝ))) := by linarith
  by_contra hgt
  push Not at hgt
  have hpi_gt : (2 : ℝ) < |Real.pi * (t n - (n : ℝ))| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hne : Real.pi * (t n - (n : ℝ)) ≠ 0 := fun h ↦ by
    rw [h, abs_zero] at hpi_gt
    linarith
  have hsinc_le : Real.sinc (Real.pi * (t n - (n : ℝ))) ≤ 1 / 2 := by
    calc Real.sinc (Real.pi * (t n - (n : ℝ)))
        ≤ |Real.sinc (Real.pi * (t n - (n : ℝ)))| := le_abs_self _
      _ = |Real.sin (Real.pi * (t n - (n : ℝ)))| / |Real.pi * (t n - (n : ℝ))| := by
          rw [Real.sinc_of_ne_zero hne, abs_div]
      _ ≤ 1 / |Real.pi * (t n - (n : ℝ))| :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
      _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hpi_gt.le
  linarith

private lemma injective_of_isRieszBasis_exp1DLp {s : ℤ → ℝ} {A B : ℝ}
    (hrb : InnerProductSpace.IsRieszBasis ℂ (fun n : ℤ ↦ exp1DLp (s n)) A B) :
    Function.Injective s := by
  intro n m hnm
  by_contra hne
  have hli := (InnerProductSpace.isRieszBasis_iff.mp hrb).1.linearIndependent
  let c : ℤ →₀ ℂ := Finsupp.single n 1 - Finsupp.single m 1
  have hcomb : Finsupp.linearCombination ℂ (fun k : ℤ ↦ exp1DLp (s k)) c = 0 := by
    simp [c, map_sub, hnm]
  have hc0 : c = 0 := linearIndependent_iff.mp hli c hcomb
  have hcn : c n = 0 := by rw [hc0]; rfl
  have hsm : (Finsupp.single m (1 : ℂ)) n = 0 := by
    simp [hne]
  dsimp only [c] at hcn
  rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same, hsm, sub_zero] at hcn
  exact one_ne_zero hcn

/-- **Theorem 7.2** (`\label{levinsonlike}`, equations `(23)`–`(24)`, `main.tex:755–764`):
let `t : ℤ → ℝ` satisfy `t n ≠ 0` for `n ≠ 0`, suppose `(exp1DLp (t n))_{n ∈ ℤ}` is a Riesz basis
for `L²([-π, π]^1)`, and suppose the preframe isomorphism `L_op` with `L_op e_n = f_n` satisfies
`‖1 - L_op‖ < 1`. Then for every `m : ℤ` and every `x : ℝ`, the unique biorthogonal function
`G_m = preframeBiorthSincPW L_op m` to `(sinc(π(· - t_n)))_{n ∈ ℤ}` in `PW_{[-π, π]^1}` is given
by the canonical-product Lagrange formula
`G_m(x) = dslope H (t_m) x / H'(t_m)`, where
`H(z) = Complex.nonharmonicProd (fun k ↦ (t k : ℂ)) z`. -/
theorem biorthogonal_sinc_canonicalProd {t : ℤ → ℝ} (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0)
    {A B : ℝ} (hrb : InnerProductSpace.IsRieszBasis ℂ (fun n : ℤ ↦ exp1DLp (t n)) A B)
    (L_op : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))
    (hL_basis : ∀ n : ℤ, L_op (exp1DHilbertBasis n) = exp1DLp (t n))
    (hL_lt :
      ‖(1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
        L_op.toContinuousLinearMap‖ < 1)
    (m : ℤ) (x : ℝ) :
    let tC : ℤ → ℂ := fun k ↦ (t k : ℂ)
    (preframeBiorthSincPW L_op m) (EuclideanSpace.single 0 x) =
      dslope (Complex.nonharmonicProd tC) (tC m) (x : ℂ) /
        deriv (Complex.nonharmonicProd tC) (tC m) := by
  intro tC
  let H1 := Lp ℂ 2 (volume.restrict (piCube 1))
  let δ : ℝ := ‖(1 : H1 →L[ℂ] H1) - L_op.toContinuousLinearMap‖
  have hδ₀ : 0 ≤ δ := norm_nonneg _
  have hδ₁ : δ < 1 := hL_lt
  have hL_norm : ‖(1 : H1 →L[ℂ] H1) - L_op.toContinuousLinearMap‖ ≤ δ := le_rfl
  have ht0C : ∀ n : ℤ, n ≠ 0 → tC n ≠ 0 := fun n hn ↦ Complex.ofReal_ne_zero.mpr (ht0 n hn)
  have htbdR : ∀ n : ℤ, |t n - (n : ℝ)| ≤ 1 :=
    abs_sub_int_le_one_of_preframe_lt_one L_op hL_basis hL_lt
  have htbdC : ∃ M : ℝ, ∀ n : ℤ, ‖tC n - (n : ℂ)‖ ≤ M := ⟨1, fun n ↦ by
    simpa [tC, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using htbdR n⟩
  have htinjR : Function.Injective t := injective_of_isRieszBasis_exp1DLp hrb
  have htinjC : Function.Injective tC := Complex.ofReal_injective.comp htinjR
  have hlim_pw := tendsto_truncBiorthSincPW L_op hL_basis hδ₀ hδ₁ hL_norm m
  have heval_cont : Continuous (fun g : PaleyWienerSpace (piCube 1) ↦
      g (EuclideanSpace.single 0 x)) := by
    have heq : (fun g : PaleyWienerSpace (piCube 1) ↦ g (EuclideanSpace.single 0 x)) =
        fun g ↦ ⟪RKHS.scalarKer (PaleyWienerSpace (piCube 1)) (EuclideanSpace.single 0 x), g⟫_ℂ :=
      funext fun g ↦ (RKHS.inner_scalarKer_left _ g).symm
    rw [heq]
    exact continuous_const.inner continuous_id
  have hlim_lhs : Tendsto
      (fun l : ℕ ↦
        (preframeBiorthSincPW (truncPreframeEquiv L_op hL_basis hδ₀ hδ₁ hL_norm l) m)
          (EuclideanSpace.single 0 x))
      atTop (𝓝 ((preframeBiorthSincPW L_op m) (EuclideanSpace.single 0 x))) :=
    (heval_cont.tendsto _).comp hlim_pw
  have hlim_rhs := Complex.tendsto_dslope_nonharmonicProd_truncSeq_div ht0C htbdC htinjC m (x : ℂ)
  refine tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop m.natAbs] with l hml
  let L_l := truncPreframeEquiv L_op hL_basis hδ₀ hδ₁ hL_norm l
  have hrb_l := (truncPreframe_rieszBasis_and_invNorm L_op hL_basis hδ₀ hδ₁ hL_norm l).1
  obtain ⟨hLl_b, _, _⟩ := truncPreframeEquiv_spec L_op hL_basis hδ₀ hδ₁ hL_norm l
  let t_l : ℤ → ℝ := truncNodeSeq t l
  have htl_C : Complex.truncSeq tC l = fun k : ℤ ↦ (t_l k : ℂ) :=
    funext fun k ↦ (ofReal_truncNodeSeq_eq_truncSeq t l k).symm
  have htl_0 : ∀ n : ℤ, n ≠ 0 → t_l n ≠ 0 := fun n hn ↦ by
    dsimp only [t_l]
    by_cases hle : n.natAbs ≤ l
    · rw [truncNodeSeq_of_le t hle]; exact ht0 n hn
    · rw [truncNodeSeq_of_gt t (not_le.mp hle)]; exact Int.cast_ne_zero.mpr hn
  have htl_inj : Function.Injective t_l := injective_of_isRieszBasis_exp1DLp hrb_l
  have htl_injC : Function.Injective (Complex.truncSeq tC l) := by
    rw [htl_C]; exact Complex.ofReal_injective.comp htl_inj
  have htl_bdC : ∃ M : ℝ, ∀ n : ℤ, ‖Complex.truncSeq tC l n - (n : ℂ)‖ ≤ M :=
    ⟨1, Complex.norm_truncSeq_sub_intCast_le (M := 1)
      (fun n ↦ by
        simpa [tC, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs] using htbdR n)
      l⟩
  have htl_0C : ∀ n : ℤ, n ≠ 0 → Complex.truncSeq tC l n ≠ 0 :=
    Complex.truncSeq_ne_zero ht0C l
  let coeff (k : ℤ) : ℂ :=
    dslope (Complex.nonharmonicProd (Complex.truncSeq tC l)) (tC m) (k : ℂ) /
      deriv (Complex.nonharmonicProd (Complex.truncSeq tC l)) (tC m)
  let Q : PaleyWienerSpace (piCube 1) :=
    ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
      coeff k • sincShiftPW (EuclideanSpace.single (0 : Fin 1) (k : ℝ))
  have hQ_eval : ∀ r : ℝ, Q (EuclideanSpace.single (0 : Fin 1) r) =
      dslope (Complex.nonharmonicProd (Complex.truncSeq tC l)) (tC m) (r : ℂ) /
        deriv (Complex.nonharmonicProd (Complex.truncSeq tC l)) (tC m) := fun r ↦ by
    have hexp := Complex.dslope_nonharmonicProd_truncSeq_eq_sum_sinc ht0C hml (r : ℂ)
    rw [hexp]
    have hE_ne : volume (piCube 1) ≠ ⊤ :=
      PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure inferInstance
    have hsum_eval : Q (EuclideanSpace.single (0 : Fin 1) r) =
        ∑ k ∈ Finset.Icc (-(l : ℤ)) (l : ℤ),
          coeff k * (sincShiftPW (EuclideanSpace.single (0 : Fin 1) (k : ℝ)))
            (EuclideanSpace.single (0 : Fin 1) r) := by
      dsimp only [Q]
      induction Finset.Icc (-(l : ℤ)) (l : ℤ) using Finset.induction_on with
      | empty =>
          rw [Finset.sum_empty, Finset.sum_empty, PaleyWienerSpace.coe_apply_eq_eval,
            PaleyWienerSpace.eval_zero]
      | insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, PaleyWienerSpace.coe_apply_eq_eval,
            PaleyWienerSpace.eval_add hE_ne, PaleyWienerSpace.eval_smul hE_ne,
            ← PaleyWienerSpace.coe_apply_eq_eval, ← PaleyWienerSpace.coe_apply_eq_eval, ih]
    rw [hsum_eval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    rw [sincShiftPW_apply, baileySINC_def, Fin.prod_univ_one]
    have hsub : (Real.pi • (EuclideanSpace.single (0 : Fin 1) r -
        EuclideanSpace.single (0 : Fin 1) (k : ℝ))) 0 = Real.pi * (r - (k : ℝ)) := by
      simp [PiLp.smul_apply, PiLp.sub_apply, EuclideanSpace.single, smul_eq_mul]
    rw [hsub, ← Complex.sinc_ofReal]
    congr 1
    push_cast; ring
  have hQ_biorth : ∀ n : ℤ,
      ⟪sincShiftPW (EuclideanSpace.single (0 : Fin 1) (t_l n)), Q⟫_ℂ =
        if n = m then 1 else 0 := fun n ↦ by
    change ⟪RKHS.scalarKer (PaleyWienerSpace (piCube 1))
      (EuclideanSpace.single (0 : Fin 1) (t_l n)), Q⟫_ℂ = _
    rw [RKHS.inner_scalarKer_left, hQ_eval (t_l n)]
    have htm_eq : tC m = Complex.truncSeq tC l m :=
      (Complex.truncSeq_apply_le hml).symm
    have hderiv_ne : deriv (Complex.nonharmonicProd (Complex.truncSeq tC l)) (tC m) ≠ 0 := by
      rw [htm_eq]
      exact Complex.deriv_nonharmonicProd_ne_zero htl_0C htl_bdC htl_injC m
    by_cases hnm : n = m
    · subst hnm
      have htn_eq : (t_l n : ℂ) = tC n := by
        dsimp only [t_l, tC]
        rw [truncNodeSeq_of_le t hml]
      rw [htn_eq, dslope_same, div_self hderiv_ne]
      simp
    · simp only [hnm, ↓reduceIte]
      have hne_val : (t_l n : ℂ) ≠ tC m := by
        rw [htm_eq, show (t_l n : ℂ) = Complex.truncSeq tC l n from (congrFun htl_C n).symm]
        exact fun h ↦ hnm (htl_injC h)
      rw [dslope_of_ne _ hne_val, slope_def_field]
      have hz1 : Complex.nonharmonicProd (Complex.truncSeq tC l) (t_l n : ℂ) = 0 := by
        rw [show (t_l n : ℂ) = Complex.truncSeq tC l n from (congrFun htl_C n).symm]
        exact Complex.nonharmonicProd_apply_eq_zero htl_0C n
      have hz2 : Complex.nonharmonicProd (Complex.truncSeq tC l) (tC m) = 0 := by
        rw [htm_eq]
        exact Complex.nonharmonicProd_apply_eq_zero htl_0C m
      rw [hz1, hz2, sub_self, zero_div, zero_div]
  have hQ_eq : Q = preframeBiorthSincPW L_l m :=
    eq_preframeBiorthSincPW_of_biorthogonal L_l hLl_b hrb_l hQ_biorth
  rw [← hQ_eq, hQ_eval x]

/-- Off-node quotient form `(23)` (`main.tex:758`) of **Theorem 7.2**: for `x ≠ t m`,
`G_m(x) = H(x) / ((x - t_m) H'(t_m))`. -/
theorem biorthogonal_sinc_canonicalProd_of_ne {t : ℤ → ℝ} (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0)
    {A B : ℝ} (hrb : InnerProductSpace.IsRieszBasis ℂ (fun n : ℤ ↦ exp1DLp (t n)) A B)
    (L_op : Lp ℂ 2 (volume.restrict (piCube 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1)))
    (hL_basis : ∀ n : ℤ, L_op (exp1DHilbertBasis n) = exp1DLp (t n))
    (hL_lt :
      ‖(1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
        L_op.toContinuousLinearMap‖ < 1)
    (m : ℤ) {x : ℝ} (hx : x ≠ t m) :
    let tC : ℤ → ℂ := fun k ↦ (t k : ℂ)
    (preframeBiorthSincPW L_op m) (EuclideanSpace.single 0 x) =
      Complex.nonharmonicProd tC (x : ℂ) /
        (((x : ℂ) - tC m) * deriv (Complex.nonharmonicProd tC) (tC m)) := by
  intro tC
  rw [biorthogonal_sinc_canonicalProd ht0 hrb L_op hL_basis hL_lt m x]
  have hxC : (x : ℂ) ≠ tC m := fun h ↦ hx (Complex.ofReal_injective h)
  have ht0C : ∀ n : ℤ, n ≠ 0 → tC n ≠ 0 := fun n hn ↦ Complex.ofReal_ne_zero.mpr (ht0 n hn)
  have hzero : Complex.nonharmonicProd tC (tC m) = 0 :=
    Complex.nonharmonicProd_apply_eq_zero ht0C m
  rw [dslope_of_ne _ hxC, slope_def_field, hzero, sub_zero, div_div]

/-- **Levinson's Theorem** (`main.tex:850`): if `t : ℤ → ℝ` is a Kadec sequence
(`IsKadecSequence t`) with `t n ≠ 0` for `n ≠ 0`, then `(sinc(π(· - t_n)))_{n ∈ ℤ}` is a Riesz
basis for `PW_{[-π, π]^1}` whose unique biorthogonal family `(G_m)_{m ∈ ℤ}` in `PW_{[-π, π]^1}` is
given for all `m : ℤ` and `x : ℝ` by
`G_m(x) = dslope H (t_m) x / H'(t_m)` (`H(x) / ((x - t_m) H'(t_m))` for `x ≠ t_m`), where
`H = Complex.nonharmonicProd (fun k ↦ (t k : ℂ))`. -/
theorem levinson_kadec_biorthogonal_sinc {t : ℤ → ℝ} (ht_kadec : IsKadecSequence t)
    (ht0 : ∀ n : ℤ, n ≠ 0 → t n ≠ 0) :
    let tC : ℤ → ℂ := fun k ↦ (t k : ℂ)
    ∃ G : ℤ → PaleyWienerSpace (piCube 1),
      (∀ n m : ℤ, ⟪sincShiftPW (EuclideanSpace.single 0 (t n)), G m⟫_ℂ =
        if n = m then 1 else 0) ∧
      (∀ m : ℤ, ∀ x : ℝ,
        G m (EuclideanSpace.single 0 x) =
          dslope (Complex.nonharmonicProd tC) (tC m) (x : ℂ) /
            deriv (Complex.nonharmonicProd tC) (tC m)) ∧
      (∀ m : ℤ, ∀ x : ℝ, x ≠ t m →
        G m (EuclideanSpace.single 0 x) =
          Complex.nonharmonicProd tC (x : ℂ) /
            (((x : ℂ) - tC m) * deriv (Complex.nonharmonicProd tC) (tC m))) := by
  intro tC
  obtain ⟨D, hD₀, hD₁, htD⟩ := ht_kadec
  obtain ⟨hθ_lt, ⟨L_op, hL_basis, hL_norm, _⟩, hrb⟩ := kadec_quarter_preframe hD₀ hD₁ htD
  have hL_lt :
      ‖(1 : Lp ℂ 2 (volume.restrict (piCube 1)) →L[ℂ] Lp ℂ 2 (volume.restrict (piCube 1))) -
        L_op.toContinuousLinearMap‖ < 1 :=
    hL_norm.trans_lt hθ_lt
  refine ⟨preframeBiorthSincPW L_op, inner_preframeBiorthSincPW L_op hL_basis,
    biorthogonal_sinc_canonicalProd ht0 hrb L_op hL_basis hL_lt,
    fun m x hx ↦ biorthogonal_sinc_canonicalProd_of_ne ht0 hrb L_op hL_basis hL_lt m hx⟩

end LevinsonLikeTheorem

end Papers.arxiv_1009_2043
