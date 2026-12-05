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

public import Papers.arxiv_1009_2043.Section6b

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.LiminfLimsup

/-!
# Section 5 (Part 3): Pak–Shin Theorem 5.6 and Single-Node Riesz-Basis Replacement

Formalizes Pak and Shin's Theorem 5.6 (`\label{pakshin}`, `main.tex:700–702`) and the contrasting
abstract and multidimensional single-node Riesz-basis replacement characterizations (`main.tex:706`)
from Section 5 (`\label{S:4}`, lines 699–707) of Benjamin Aaron Bailey, *Sampling and Recovery of
Multidimensional Bandlimited Functions via Frames*, `arXiv:1009.2043`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Abstract Hilbert-space Riesz-basis isomorphism and single-node replacement (`main.tex:706`):
  `Papers.«arxiv-1009.2043».exists_cle_hilbertBasis_iff_isRieszBasis`,
  `Papers.«arxiv-1009.2043».isRieszBasis_update_hilbertBasis_iff`,
  `Papers.«arxiv-1009.2043».isRieszBasis_update_hilbertBasis_unit_iff`.
* Multidimensional exponential single-node replacement (`main.tex:706`):
  `Papers.«arxiv-1009.2043».baileySINC_pi_smul_ne_zero_iff`,
  `Papers.«arxiv-1009.2043».isRieszBasis_singleNode_multidim_iff`.
* One-dimensional exponential single-node replacement and **Theorem 5.6 (Pak–Shin)**
  (`\label{pakshin}`, `main.tex:700–702`):
  `Papers.«arxiv-1009.2043».isRieszBasis_update_exp1DLp`,
  `Papers.«arxiv-1009.2043».pakShin_rieszBasis_of_eventually_le`,
  `Papers.«arxiv-1009.2043».pakShin_rieszBasis`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise
open scoped RealInnerProductSpace

namespace Papers.arxiv_1009_2043

/-! ### 1. Abstract Single-Node Riesz-Basis Replacement (`main.tex:706`) -/

section AbstractSingleNodeReplacement

/-- Bari isomorphism characterization of Riesz bases: a family `v : ι → H` in a complete complex
Hilbert space `H` with an orthonormal basis `b : HilbertBasis ι ℂ H` is a Riesz basis iff there
exists a topological linear isomorphism `U : H ≃L[ℂ] H` mapping `b i ↦ v i` for every `i : ι`. -/
theorem exists_cle_hilbertBasis_iff_isRieszBasis {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H) (v : ι → H) :
    (∃ U : H ≃L[ℂ] H, ∀ i : ι, U (b i) = v i) ↔
      ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ v A B := by
  constructor
  · rintro ⟨U, hU⟩
    by_cases hι : Nonempty ι
    · obtain ⟨i₁⟩ := hι
      have hbi₁_ne : b i₁ ≠ 0 := by
        intro h0
        have h1 := b.orthonormal.1 i₁
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      have hvi₁_ne : v i₁ ≠ 0 := by
        rw [← hU i₁]
        exact fun h0 ↦ hbi₁_ne (U.injective (h0.trans (map_zero U).symm))
      have hU_pos : 0 < ‖(U : H →L[ℂ] H)‖ := by
        have hle := (U : H →L[ℂ] H).le_opNorm (b i₁)
        rw [b.orthonormal.1 i₁, mul_one, ContinuousLinearEquiv.coe_coe, hU i₁] at hle
        exact (norm_pos_iff.mpr hvi₁_ne).trans_le hle
      have hUs_pos : 0 < ‖(U.symm : H →L[ℂ] H)‖ := by
        have hle := (U.symm : H →L[ℂ] H).le_opNorm (v i₁)
        have hsymm : U.symm (v i₁) = b i₁ := by rw [← hU i₁, U.symm_apply_apply]
        rw [ContinuousLinearEquiv.coe_coe, hsymm, b.orthonormal.1 i₁] at hle
        have hpos_v : 0 < ‖v i₁‖ := norm_pos_iff.mpr hvi₁_ne
        by_contra hnp
        have hz : ‖(U.symm : H →L[ℂ] H)‖ = 0 :=
          le_antisymm (not_lt.mp hnp) (norm_nonneg _)
        rw [hz, zero_mul] at hle
        linarith
      let A : ℝ := (‖(U.symm : H →L[ℂ] H)‖ ^ 2)⁻¹
      let B : ℝ := ‖(U : H →L[ℂ] H)‖ ^ 2
      have hA_pos : 0 < A := inv_pos.mpr (sq_pos_of_pos hUs_pos)
      have hprod_ge1 : 1 ≤ ‖(U.symm : H →L[ℂ] H)‖ * ‖(U : H →L[ℂ] H)‖ := by
        calc (1 : ℝ) = ‖b i₁‖ := (b.orthonormal.1 i₁).symm
          _ = ‖(U.symm : H →L[ℂ] H) ((U : H →L[ℂ] H) (b i₁))‖ := by simp
          _ ≤ ‖(U.symm : H →L[ℂ] H)‖ * ‖(U : H →L[ℂ] H) (b i₁)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖(U.symm : H →L[ℂ] H)‖ * (‖(U : H →L[ℂ] H)‖ * ‖b i₁‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hUs_pos.le
          _ = ‖(U.symm : H →L[ℂ] H)‖ * ‖(U : H →L[ℂ] H)‖ := by rw [b.orthonormal.1 i₁, mul_one]
      have hAB : A ≤ B := by
        dsimp only [A, B]
        rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos hUs_pos), ← mul_pow, mul_comm]
        exact one_le_pow₀ hprod_ge1
      refine ⟨A, B, InnerProductSpace.isRieszBasis_iff.mpr ⟨?_, ?_⟩⟩
      · classical
        refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA_pos, hAB, fun s c ↦ ?_⟩
        let w : H := ∑ i ∈ s, c i • b i
        have hw_sq : ‖w‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 :=
          norm_sq_sum_smul_orthonormal_finset b.orthonormal s c
        have hUw : U w = ∑ i ∈ s, c i • v i := by
          dsimp only [w]
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hU i]
        refine ⟨?_, ?_⟩
        · have h1 : ‖w‖ ≤ ‖(U.symm : H →L[ℂ] H)‖ * ‖U w‖ := by
            calc ‖w‖ = ‖(U.symm : H →L[ℂ] H) (U w)‖ := by simp
              _ ≤ ‖(U.symm : H →L[ℂ] H)‖ * ‖U w‖ := ContinuousLinearMap.le_opNorm _ _
          have h2 : ‖w‖ ^ 2 ≤ ‖(U.symm : H →L[ℂ] H)‖ ^ 2 * ‖U w‖ ^ 2 := by
            calc ‖w‖ ^ 2 ≤ (‖(U.symm : H →L[ℂ] H)‖ * ‖U w‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg w) h1 2
              _ = ‖(U.symm : H →L[ℂ] H)‖ ^ 2 * ‖U w‖ ^ 2 := mul_pow _ _ 2
          rw [← hw_sq, ← hUw]
          exact (inv_mul_le_iff₀ (sq_pos_of_pos hUs_pos)).mpr h2
        · rw [← hw_sq, ← hUw]
          calc ‖(U : H →L[ℂ] H) w‖ ^ 2 ≤ (‖(U : H →L[ℂ] H)‖ * ‖w‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
            _ = B * ‖w‖ ^ 2 := mul_pow _ _ 2
      · have himg : (U '' (Submodule.span ℂ (Set.range b) : Set H)) ⊆
            (Submodule.span ℂ (Set.range v) : Set H) := by
          rintro _ ⟨x, hx, rfl⟩
          induction hx using Submodule.span_induction with
          | mem _ hm => obtain ⟨i, rfl⟩ := hm; rw [hU i]; exact Submodule.subset_span ⟨i, rfl⟩
          | zero => simp
          | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
          | smul r x₁ _ ih₁ => rw [map_smul]; exact Submodule.smul_mem _ r ih₁
        have hdense_b : Dense (Submodule.span ℂ (Set.range b) : Set H) :=
          Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
        exact (U.surjective.denseRange.dense_image U.continuous hdense_b).mono himg
    · have : IsEmpty ι := not_nonempty_iff.mp hι
      have hsub : Subsingleton H := by
        refine ⟨fun x y ↦ b.repr.injective ?_⟩
        ext i
        exact IsEmpty.elim ‹IsEmpty ι› i
      refine ⟨1, 1, InnerProductSpace.isRieszBasis_iff.mpr ⟨?_, ?_⟩⟩
      · classical
        refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨zero_lt_one, le_rfl, fun s c ↦ ?_⟩
        have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
        subst hs
        simp
      · intro x
        rw [Subsingleton.elim x 0]
        exact subset_closure (Submodule.zero_mem _)
  · rintro ⟨A, B, hrb⟩
    classical
    obtain ⟨hrs, hdense⟩ := InnerProductSpace.isRieszBasis_iff.mp hrb
    have hA_pos : 0 < A := (InnerProductSpace.isRieszSequence_iff.mp hrs).1
    have hv := hrs.isBesselFamily
    let S := hv.synthesisCLM
    let cA : ℝ≥0 := ⟨Real.sqrt A, Real.sqrt_nonneg A⟩
    have hanti : AntilipschitzWith cA⁻¹ S := S.antilipschitz_of_bound fun c ↦ by
      rw [NNReal.coe_inv]
      refine (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hA_pos)).mpr ?_
      rw [← Real.sqrt_sq (norm_nonneg (S c)), ← Real.sqrt_sq (norm_nonneg c),
        ← Real.sqrt_mul hA_pos.le]
      exact Real.sqrt_le_sqrt (hrs.le_norm_synthesisCLM_sq c)
    have hsurj_range : LinearMap.range (S : lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] H) = ⊤ ↔
        Function.Surjective S := LinearMap.range_eq_top
    have hbij : Function.Bijective S := by
      refine S.bijective_iff_dense_range_and_antilipschitz.mpr ⟨?_, _, hanti⟩
      rw [eq_top_iff, ← Submodule.dense_iff_topologicalClosure_eq_top.mp hdense]
      refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨i, rfl⟩
      exact ⟨lp.single 2 i 1, by simp [S]⟩
    let e_S : lp (fun _ : ι ↦ ℂ) 2 ≃L[ℂ] H :=
      ContinuousLinearEquiv.ofBijective S (LinearMap.ker_eq_bot.mpr hbij.1)
        (LinearMap.range_eq_top.mpr hbij.2)
    refine ⟨b.repr.toContinuousLinearEquiv.trans e_S, fun i ↦ ?_⟩
    change S (b.repr (b i)) = v i
    rw [b.repr_self, hv.synthesisCLM_single, one_smul]

/-- **Single-Node Orthonormal-Basis Replacement** (`main.tex:706`): for any orthonormal basis
`b : HilbertBasis ι ℂ H` of a complete complex Hilbert space `H`, any index `i₀ : ι`, and any
vector `f₁ : H`, the family `Function.update b i₀ f₁` is a Riesz basis of `H` if and only if
`⟪f₁, b i₀⟫_ℂ ≠ 0`. -/
theorem isRieszBasis_update_hilbertBasis_iff {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (i₀ : ι) (f₁ : H) :
    (∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ (Function.update b i₀ f₁) A B) ↔
      ⟪f₁, b i₀⟫_ℂ ≠ 0 := by
  rw [← exists_cle_hilbertBasis_iff_isRieszBasis b (Function.update b i₀ f₁)]
  constructor
  · rintro ⟨U, hU⟩ hzero
    have hzero' : ⟪b i₀, f₁⟫_ℂ = 0 := by
      rw [← inner_conj_symm, hzero, map_zero]
    have horth_all : ∀ i : ι, ⟪b i₀, U (b i)⟫_ℂ = 0 := fun i ↦ by
      rw [hU i]
      by_cases hi : i = i₀
      · subst hi; simpa using hzero'
      · rw [Function.update_of_ne hi]
        exact b.orthonormal.2 (Ne.symm hi)
    have horth_span : ∀ y ∈ Submodule.span ℂ (Set.range (U ∘ b)), ⟪b i₀, y⟫_ℂ = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem _ hm => obtain ⟨i, rfl⟩ := hm; exact horth_all i
      | zero => exact inner_zero_right _
      | add x₁ x₂ _ _ ih₁ ih₂ => rw [inner_add_right, ih₁, ih₂, add_zero]
      | smul c x₁ _ ih₁ => rw [inner_smul_right, ih₁, mul_zero]
    have hdense_b : Dense (Submodule.span ℂ (Set.range b) : Set H) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
    have hdense_Ub : Dense (Submodule.span ℂ (Set.range (U ∘ b)) : Set H) := by
      refine (U.surjective.denseRange.dense_image U.continuous hdense_b).mono ?_
      rintro _ ⟨x, hx, rfl⟩
      induction hx using Submodule.span_induction with
      | mem _ hm => obtain ⟨i, rfl⟩ := hm; exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | smul r x₁ _ ih₁ => rw [map_smul]; exact Submodule.smul_mem _ r ih₁
    have hclosed : IsClosed {y : H | ⟪b i₀, y⟫_ℂ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hcl := closure_minimal (fun y hy ↦ horth_span y hy) hclosed
    rw [hdense_Ub.closure_eq] at hcl
    have hmem_orth : b i₀ = 0 := inner_self_eq_zero.mp (hcl (Set.mem_univ (b i₀)))
    have hn := b.orthonormal.1 i₀
    rw [hmem_orth, norm_zero] at hn
    exact zero_ne_one hn
  · intro hne
    have hα : ⟪b i₀, f₁⟫_ℂ ≠ 0 := by
      intro h0
      apply hne
      rw [← inner_conj_symm, h0, map_zero]
    set α : ℂ := ⟪b i₀, f₁⟫_ℂ
    let φ : H →L[ℂ] ℂ :=
      (lp.evalCLM ℂ (fun _ : ι ↦ ℂ) 2 i₀).comp b.repr.toLinearIsometry.toContinuousLinearMap
    have hφ_apply : ∀ x : H, φ x = ⟪b i₀, x⟫_ℂ := fun x ↦ b.repr_apply_apply x i₀
    let T : H →L[ℂ] H :=
      ContinuousLinearMap.id ℂ H + ContinuousLinearMap.smulRight φ (f₁ - b i₀)
    let S : H →L[ℂ] H :=
      ContinuousLinearMap.id ℂ H - ContinuousLinearMap.smulRight (α⁻¹ • φ) (f₁ - b i₀)
    have hbi₀_self : ⟪b i₀, b i₀⟫_ℂ = 1 := by
      simpa using orthonormal_iff_ite.mp b.orthonormal i₀ i₀
    have hφ_Tx : ∀ x : H, φ (T x) = α * φ x := fun x ↦ by
      rw [hφ_apply, hφ_apply]
      dsimp only [T]
      rw [add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, hφ_apply, inner_add_right, inner_smul_right,
        inner_sub_right, hbi₀_self]
      dsimp only [α]
      ring
    have hφ_Sy : ∀ y : H, φ (S y) = α⁻¹ * φ y := fun y ↦ by
      rw [hφ_apply, hφ_apply]
      dsimp only [S]
      rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, smul_eq_mul, hφ_apply, inner_sub_right,
        inner_smul_right, inner_sub_right, hbi₀_self, show ⟪b i₀, f₁⟫_ℂ = α from rfl]
      field_simp [hα]
      ring
    have hST : ∀ x : H, S (T x) = x := fun x ↦ by
      dsimp only [S]
      rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, smul_eq_mul, hφ_Tx x, inv_mul_cancel_left₀ hα]
      dsimp only [T]
      rw [add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, add_sub_cancel_right]
    have hTS : ∀ y : H, T (S y) = y := fun y ↦ by
      dsimp only [T]
      rw [add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, hφ_Sy y]
      dsimp only [S]
      rw [sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, smul_eq_mul, sub_add_cancel]
    let U : H ≃L[ℂ] H := ContinuousLinearEquiv.equivOfInverse T S hST hTS
    refine ⟨U, fun i ↦ ?_⟩
    change T (b i) = Function.update b i₀ f₁ i
    dsimp only [T]
    rw [add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, hφ_apply]
    by_cases hi : i = i₀
    · subst hi
      rw [hbi₀_self, one_smul, add_sub_cancel, Function.update_self]
    · rw [orthonormal_iff_ite.mp b.orthonormal i₀ i, Function.update_of_ne hi]
      simp [Ne.symm hi]

/-- Unit-vector specialization (`‖f₁‖ = 1`) stated literally on `main.tex:706`. -/
theorem isRieszBasis_update_hilbertBasis_unit_iff {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (i₀ : ι) {f₁ : H} (_hf₁ : ‖f₁‖ = 1) :
    (∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ (Function.update b i₀ f₁) A B) ↔
      ⟪f₁, b i₀⟫_ℂ ≠ 0 :=
  isRieszBasis_update_hilbertBasis_iff b i₀ f₁

end AbstractSingleNodeReplacement

/-! ### 2. Multidimensional Sinc Single-Node Replacement (`main.tex:706`) -/

section MultidimSingleNodeExample

/-- Zero-set characterization of `baileySINC (π • t₁)` (`main.tex:706`):
`baileySINC (π • t₁) ≠ 0` iff `t₁ ∈ (ℝ \ (ℤ \ {0}))^d`. -/
theorem baileySINC_pi_smul_ne_zero_iff {d : ℕ} (t₁ : EuclideanSpace ℝ (Fin d)) :
    baileySINC (Real.pi • t₁) ≠ 0 ↔ ∀ l : Fin d, ∀ m : ℤ, m ≠ 0 → t₁ l ≠ (m : ℝ) := by
  rw [baileySINC_def, Finset.prod_ne_zero_iff]
  constructor
  · intro h l m hm htl
    have hl := h l (Finset.mem_univ l)
    have hpi_ne : Real.pi * (m : ℝ) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hm)
    have heq : (Real.pi • t₁) l = Real.pi * (m : ℝ) := by
      simp [PiLp.smul_apply, htl, smul_eq_mul]
    rw [heq, Real.sinc_of_ne_zero hpi_ne, mul_comm, Real.sin_int_mul_pi, zero_div] at hl
    exact hl rfl
  · intro h l _ hsinc
    have heq : (Real.pi • t₁) l = Real.pi * t₁ l := by
      simp [PiLp.smul_apply, smul_eq_mul]
    rw [heq] at hsinc
    rcases eq_or_ne (t₁ l) 0 with h0 | hne
    · rw [h0, mul_zero, Real.sinc_zero] at hsinc
      exact one_ne_zero hsinc
    · have hpi_ne : Real.pi * t₁ l ≠ 0 := mul_ne_zero Real.pi_ne_zero hne
      rw [Real.sinc_of_ne_zero hpi_ne, div_eq_zero_iff] at hsinc
      rcases hsinc with hsin | hbad
      · obtain ⟨m, hm_eq⟩ := Real.sin_eq_zero_iff.mp hsin
        have htl_eq : t₁ l = (m : ℝ) :=
          mul_left_cancel₀ Real.pi_ne_zero (by linarith)
        have hm_ne : m ≠ 0 := fun hm0 ↦ by
          subst hm0
          rw [Int.cast_zero] at htl_eq
          exact hne htl_eq
        exact h l m hm_ne htl_eq
      · exact hpi_ne hbad

/-- **Multidimensional Single-Node Replacement Example** (`main.tex:706`): for any bijection
`n_k : ℕ → (Fin d → ℤ)` with `n_k 0 = 0` (`e_1 = (2π)^{-d/2}` on `[-π, π]^d`) and any point
`t₁ ∈ ℝ^d`, replacing `e_1` by `f₁(x) = (2π)^{-d/2} e^{i ⟪t₁, x⟫}` yields a Riesz basis of
`L²([-π, π]^d)` iff `baileySINC (π • t₁) ≠ 0`, iff `∀ l : Fin d, ∀ m : ℤ, m ≠ 0 → t₁ l ≠ m`. -/
theorem isRieszBasis_singleNode_multidim_iff {d : ℕ} {n_k : ℕ → (Fin d → ℤ)}
    (hn : Function.Bijective n_k) (hn0 : n_k 0 = 0) (t₁ : EuclideanSpace ℝ (Fin d)) :
    let f₁ : Lp ℂ 2 (volume.restrict (piCube d)) :=
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) t₁
    ((∃ A B : ℝ,
        InnerProductSpace.IsRieszBasis ℂ
          (Function.update (baileyLatticeHilbertBasis hn) 0 f₁) A B) ↔
      baileySINC (Real.pi • t₁) ≠ 0) ∧
      (baileySINC (Real.pi • t₁) ≠ 0 ↔ ∀ l : Fin d, ∀ m : ℤ, m ≠ 0 → t₁ l ≠ (m : ℝ)) := by
  intro f₁
  refine ⟨?_, baileySINC_pi_smul_ne_zero_iff t₁⟩
  rw [isRieszBasis_update_hilbertBasis_iff]
  have hinner : ⟪f₁, baileyLatticeHilbertBasis hn 0⟫_ℂ = (baileySINC (Real.pi • t₁) : ℂ) := by
    let iso := baileyFourierRestrictIso (piCube d) (measurableSet_piCube d)
    have hiso_t : ∀ t : EuclideanSpace ℝ (Fin d),
        iso ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) • expRestrictLp (piCube d) t) =
          sincShiftPW t := fun t ↦ by
      rw [map_smul, baileyFourierRestrictIso_apply, smul_smul, ← Complex.ofReal_mul,
        ← Real.rpow_add (by positivity), show -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) by ring]
      exact (scalarKer_eq_baileyFourierRestrictEquiv (measurableSet_piCube d) t).symm
    rw [baileyLatticeHilbertBasis_apply, baileyLatticeExp_def, hn0, zLatticeVec_zero,
      ← iso.inner_map_map, hiso_t t₁, hiso_t 0]
    change ⟪RKHS.scalarKer (PaleyWienerSpace (piCube d)) t₁, sincShiftPW 0⟫_ℂ = _
    rw [RKHS.inner_scalarKer_left, sincShiftPW_apply, sub_zero]
  rw [hinner, Ne, Complex.ofReal_eq_zero]

end MultidimSingleNodeExample

/-! ### 3. One-Dimensional Exponential Replacement and Pak–Shin Theorem 5.6 (`\label{pakshin}`) -/

section PakShinTheorem

private noncomputable def realToEuclid1 : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

private lemma measurePreserving_realToEuclid1 :
    MeasurePreserving realToEuclid1 volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
    ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

private lemma realToEuclid1_apply (η : ℝ) :
    realToEuclid1 η = EuclideanSpace.single (0 : Fin 1) η := by
  ext i; fin_cases i
  change ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ η)).ofLp 0 =
    (EuclideanSpace.single (0 : Fin 1) η).ofLp 0
  simp

private lemma preimage_realToEuclid1_piCube :
    realToEuclid1 ⁻¹' (piCube 1) = Set.Icc (-Real.pi) Real.pi := by
  ext η
  rw [Set.mem_preimage, realToEuclid1_apply η, piCube_def]
  constructor
  · intro h; simpa [EuclideanSpace.single] using h 0
  · intro h i; fin_cases i; simpa [EuclideanSpace.single] using h

private lemma measurePreserving_realToEuclid1_Icc :
    MeasurePreserving realToEuclid1
      (volume.restrict (Set.Icc (-Real.pi) Real.pi))
      (volume.restrict (piCube 1)) := by
  have h1 := measurePreserving_realToEuclid1.restrict_preimage_emb
    realToEuclid1.measurableEmbedding (piCube 1)
  rw [preimage_realToEuclid1_piCube] at h1
  exact h1

private lemma inner_exp1DLp_eq_setIntegral_Icc (t : ℝ)
    (u : Lp ℂ 2 (volume.restrict (piCube 1))) :
    ⟪exp1DLp t, u⟫_ℂ =
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ∫ η in Set.Icc (-Real.pi) Real.pi,
          Complex.exp (-((t * η : ℝ) : ℂ) * Complex.I) * (u : _) (realToEuclid1 η) := by
  have he_mp := measurePreserving_realToEuclid1
  have he_eq := realToEuclid1_apply
  have hpre := preimage_realToEuclid1_piCube
  rw [exp1DLp_def, inner_smul_left, Complex.conj_ofReal]
  congr 1
  rw [L2.inner_def]
  have h1 : ∫ ξ in piCube 1,
      ⟪(expRestrictLp (piCube 1) (EuclideanSpace.single 0 t) : _) ξ, (u : _) ξ⟫_ℂ =
      ∫ ξ in piCube 1,
        Complex.exp (-((⟪EuclideanSpace.single 0 t, ξ⟫_ℝ : ℂ) * Complex.I)) * (u : _) ξ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_expRestrictLp (piCube 1) (EuclideanSpace.single 0 t)] with ξ hξ
    rw [hξ, RCLike.inner_apply, mul_comm, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    congr 2
    ring
  rw [h1, ← hpre, ← he_mp.setIntegral_preimage_emb realToEuclid1.measurableEmbedding, hpre]
  refine setIntegral_congr_ae measurableSet_Icc (.of_forall fun η _ ↦ ?_)
  rw [he_eq η]
  congr 2
  have hin : ⟪EuclideanSpace.single (0 : Fin 1) t, EuclideanSpace.single (0 : Fin 1) η⟫_ℝ =
      t * η := by
    simp [PiLp.inner_apply, EuclideanSpace.single, mul_comm]
  rw [hin]; ring

private lemma inner_exp1DLp_ne_zero_of_biorthogonal {s : ℤ → ℝ}
    (hrb : ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ (fun n : ℤ ↦ exp1DLp (s n)) A B)
    (m₀ : ℤ) {r₀ : ℝ} (hr₀ : ∀ n : ℤ, n ≠ m₀ → r₀ ≠ s n)
    (u : Lp ℂ 2 (volume.restrict (piCube 1)))
    (hu_biorth : ∀ n : ℤ, ⟪exp1DLp (s n), u⟫_ℂ = if n = m₀ then 1 else 0) :
    ⟪exp1DLp r₀, u⟫_ℂ ≠ 0 := by
  intro hzero_r
  let I_set : Set ℝ := Set.Icc (-Real.pi) Real.pi
  let μ_I : Measure ℝ := volume.restrict I_set
  have he_mp_I : MeasurePreserving realToEuclid1 μ_I (volume.restrict (piCube 1)) :=
    measurePreserving_realToEuclid1_Icc
  let g : ℝ → ℂ := (u : EuclideanSpace ℝ (Fin 1) → ℂ) ∘ realToEuclid1
  have hg_mem2 : MemLp g 2 μ_I :=
    MemLp.comp_measurePreserving (Lp.memLp u) measurePreserving_realToEuclid1_Icc
  have hg_int_I : Integrable g μ_I := hg_mem2.integrable one_le_two
  let c1 : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  have hc1_ne : (c1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hFu_zero : ∫ η in I_set, Complex.exp (-((r₀ * η : ℝ) : ℂ) * Complex.I) * g η = 0 := by
    have hz := inner_exp1DLp_eq_setIntegral_Icc r₀ u
    rw [hzero_r] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left hc1_ne
  let k : ℝ → ℂ := I_set.indicator fun η ↦
    Complex.exp (-((r₀ * η : ℝ) : ℂ) * Complex.I) * g η
  have hk_int_I : Integrable (fun η ↦ Complex.exp (-((r₀ * η : ℝ) : ℂ) * Complex.I) * g η) μ_I := by
    refine hg_int_I.norm.mono' ?_ (.of_forall fun η ↦ ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hg_int_I.aestronglyMeasurable
    · rw [norm_mul, show -((r₀ * η : ℝ) : ℂ) * Complex.I =
        ((-(r₀ * η) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
  have hk_int : Integrable k volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hk_int_I
  let H_cont : ℝ → ℂ := fun ξ ↦
    Complex.I * Complex.exp (((r₀ * ξ : ℝ) : ℂ) * Complex.I) *
      ∫ η in (-Real.pi)..ξ, k η
  have hH_cont : Continuous H_cont := by
    refine (Continuous.mul continuous_const (by fun_prop)).mul ?_
    exact intervalIntegral.continuous_primitive (fun _ _ ↦ hk_int.intervalIntegrable) (-Real.pi)
  let ψ_fn : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ H_cont (x 0)
  have hψ_cont : Continuous ψ_fn :=
    hH_cont.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  have hψ_mem : MemLp ψ_fn 2 (volume.restrict (piCube 1)) :=
    memLp_restrict_piCube_of_continuous hψ_cont
  obtain ⟨ψ_Lp, hψ_ae⟩ :
      ∃ ψ_Lp : Lp ℂ 2 (volume.restrict (piCube 1)),
        ψ_Lp =ᵐ[volume.restrict (piCube 1)] ψ_fn :=
    ⟨hψ_mem.toLp ψ_fn, hψ_mem.coeFn_toLp⟩
  have hvolterra_id : ∀ t : ℝ,
      ((t - r₀ : ℝ) : ℂ) * ⟪exp1DLp t, ψ_Lp⟫_ℂ = ⟪exp1DLp t, u⟫_ℂ := by
    intro t
    have hψ_inner : ⟪exp1DLp t, ψ_Lp⟫_ℂ =
        (c1 : ℂ) * ∫ ξ in I_set,
          Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * H_cont ξ := by
      rw [inner_exp1DLp_eq_setIntegral_Icc t ψ_Lp]
      congr 1
      have hae_I : ∀ᵐ η ∂μ_I,
          (ψ_Lp : EuclideanSpace ℝ (Fin 1) → ℂ) (realToEuclid1 η) = H_cont η := by
        have hae1 := he_mp_I.quasiMeasurePreserving.ae_eq_comp hψ_ae
        filter_upwards [hae1] with η hη
        rw [Function.comp_apply] at hη
        rw [hη]
        dsimp only [Function.comp_apply, ψ_fn]
        rw [realToEuclid1_apply η]
        simp [EuclideanSpace.single]
      refine integral_congr_ae ?_
      filter_upwards [hae_I] with η hη
      rw [hη]
    rw [hψ_inner, inner_exp1DLp_eq_setIntegral_Icc t u, ← mul_assoc,
      mul_comm ((t - r₀ : ℝ) : ℂ) (c1 : ℂ), mul_assoc]
    congr 1
    let φ₁ : ℝ → ℂ := fun ξ ↦
      (-(t - r₀ : ℝ) : ℂ) * Complex.I * Complex.exp (-(((t - r₀) * ξ : ℝ) : ℂ) * Complex.I)
    let φ₂ : ℝ → ℂ := fun η ↦
      Complex.exp (-((r₀ * η : ℝ) : ℂ) * Complex.I) * g η
    have hφ₁_int : Integrable φ₁ μ_I :=
      Continuous.integrableOn_Icc (by unfold φ₁; fun_prop)
    have hφ₂_int : Integrable φ₂ μ_I := hk_int_I
    let K : ℝ → ℝ → ℂ := fun ξ η ↦ if η ≤ ξ then φ₁ ξ * φ₂ η else 0
    have hK_eq : Function.uncurry K =
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p : ℝ × ℝ ↦ φ₁ p.1 * φ₂ p.2) := by
      ext ⟨ξ, η⟩
      by_cases hle : η ≤ ξ <;> simp [K, hle]
    have hK_int : Integrable (Function.uncurry K) (μ_I.prod μ_I) := by
      rw [hK_eq]
      exact (hφ₁_int.mul_prod hφ₂_int).indicator (measurableSet_le measurable_snd measurable_fst)
    have hswap := MeasureTheory.integral_integral_swap hK_int
    have hlhs_swap : (∫ ξ, ∫ η, K ξ η ∂μ_I ∂μ_I) =
        -((t - r₀ : ℝ) : ℂ) *
          ∫ ξ in I_set, Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) * H_cont ξ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Icc (.of_forall fun ξ hξ ↦ ?_)
      have h_inner_ξ : (∫ η, K ξ η ∂μ_I) = φ₁ ξ * ∫ η in (-Real.pi)..ξ, k η := by
        have h1 : (fun η ↦ K ξ η) = (Set.Iic ξ).indicator (fun η ↦ φ₁ ξ * φ₂ η) := by
          ext η; by_cases hle : η ≤ ξ <;> simp [K, hle]
        have hIic : Set.Iic ξ ∩ I_set = Set.Icc (-Real.pi) ξ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, I_set]
          exact ⟨fun ⟨h_le, h_lo, _⟩ ↦ ⟨h_lo, h_le⟩,
            fun ⟨h_lo, h_le⟩ ↦ ⟨h_le, h_lo, h_le.trans hξ.2⟩⟩
        rw [h1, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          hIic, integral_const_mul]
        congr 1
        rw [intervalIntegral.integral_of_le hξ.1, ← integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_ae measurableSet_Icc (.of_forall fun η hη ↦ ?_)
        have hη_I : η ∈ I_set := ⟨hη.1, hη.2.trans hξ.2⟩
        simp [k, φ₂, Set.indicator_of_mem hη_I]
      rw [h_inner_ξ]
      dsimp only [φ₁, H_cont]
      have hexp_mul : Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((r₀ * ξ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-(((t - r₀) * ξ : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (-((t - r₀ : ℝ) : ℂ) * Complex.I *
              Complex.exp (-(((t - r₀) * ξ : ℝ) : ℂ) * Complex.I)) *
            ∫ η in (-Real.pi)..ξ, k η
          = -((t - r₀ : ℝ) : ℂ) * Complex.I *
              (Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((r₀ * ξ : ℝ) : ℂ) * Complex.I)) *
              ∫ η in (-Real.pi)..ξ, k η := by rw [hexp_mul]
        _ = -((t - r₀ : ℝ) : ℂ) *
              (Complex.exp (-((t * ξ : ℝ) : ℂ) * Complex.I) *
                (Complex.I * Complex.exp (((r₀ * ξ : ℝ) : ℂ) * Complex.I) *
                  ∫ η in (-Real.pi)..ξ, k η)) := by ring
    have hrhs_swap : (∫ η, ∫ ξ, K ξ η ∂μ_I ∂μ_I) =
        - ∫ η in I_set, Complex.exp (-((t * η : ℝ) : ℂ) * Complex.I) * g η := by
      have h_ftc : ∀ η ∈ I_set, (∫ ξ, K ξ η ∂μ_I) =
          (Complex.exp (-(((t - r₀) * Real.pi : ℝ) : ℂ) * Complex.I) -
            Complex.exp (-(((t - r₀) * η : ℝ) : ℂ) * Complex.I)) * φ₂ η := by
        intro η hη
        have h1 : (fun ξ ↦ K ξ η) = (Set.Ici η).indicator (fun ξ ↦ φ₁ ξ * φ₂ η) := by
          ext ξ; by_cases hle : η ≤ ξ <;> simp [K, hle]
        have hIci : Set.Ici η ∩ I_set = Set.Icc η Real.pi := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, I_set]
          exact ⟨fun ⟨h_ge, _, h_hi⟩ ↦ ⟨h_ge, h_hi⟩,
            fun ⟨h_ge, h_hi⟩ ↦ ⟨h_ge, hη.1.trans h_ge, h_hi⟩⟩
        rw [h1, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          hIci, integral_mul_const]
        congr 1
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hη.2]
        let F_exp : ℝ → ℂ := fun ξ ↦ Complex.exp (-(((t - r₀) * ξ : ℝ) : ℂ) * Complex.I)
        have hd_exp : ∀ ξ ∈ Set.uIcc η Real.pi, HasDerivAt F_exp (φ₁ ξ) ξ := by
          intro ξ _
          have hlin : HasDerivAt (fun x : ℝ ↦ -(((t - r₀) * x : ℝ) : ℂ) * Complex.I)
              (-((t - r₀ : ℝ) : ℂ) * Complex.I) ξ := by
            have h1 := ((Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul
              (-((t - r₀ : ℝ) : ℂ))).mul_const Complex.I
            refine h1.congr_of_eventuallyEq (.of_forall fun x ↦ ?_) |>.congr_deriv ?_
            · simp only [Complex.ofRealCLM_apply]; push_cast; ring
            · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring
          exact hlin.cexp.congr_deriv (by dsimp only [φ₁, F_exp]; ring)
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd_exp
          (Continuous.intervalIntegrable (by unfold φ₁; fun_prop) η Real.pi)
      have hcongr := setIntegral_congr_ae (μ := volume) measurableSet_Icc (.of_forall h_ftc)
      change (∫ η in I_set, ∫ ξ, K ξ η ∂μ_I) = _
      rw [hcongr]
      have hsplit : ∀ η : ℝ,
          (Complex.exp (-(((t - r₀) * Real.pi : ℝ) : ℂ) * Complex.I) -
            Complex.exp (-(((t - r₀) * η : ℝ) : ℂ) * Complex.I)) * φ₂ η =
          Complex.exp (-(((t - r₀) * Real.pi : ℝ) : ℂ) * Complex.I) * φ₂ η -
            Complex.exp (-((t * η : ℝ) : ℂ) * Complex.I) * g η := by
        intro η
        rw [sub_mul]
        congr 1
        dsimp only [φ₂]
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast; ring
      have hint_t :
          Integrable (fun η ↦ Complex.exp (-((t * η : ℝ) : ℂ) * Complex.I) * g η) μ_I := by
        refine hg_int_I.norm.mono' ?_ (.of_forall fun η ↦ ?_)
        · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hg_int_I.aestronglyMeasurable
        · rw [norm_mul, show -((t * η : ℝ) : ℂ) * Complex.I =
            ((-(t * η) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
      simp_rw [hsplit]
      rw [integral_sub (hφ₂_int.const_mul _) hint_t, integral_const_mul]
      dsimp only [φ₂]
      rw [hFu_zero, mul_zero, zero_sub]
    rw [hlhs_swap, hrhs_swap, neg_mul] at hswap
    exact neg_inj.mp hswap
  let c₀ : ℂ := ⟪exp1DLp (s m₀), ψ_Lp⟫_ℂ
  have horth_diff : ∀ n : ℤ, ⟪exp1DLp (s n), ψ_Lp - c₀ • u⟫_ℂ = 0 := by
    intro n
    rw [inner_sub_right, inner_smul_right, hu_biorth n]
    by_cases hnm : n = m₀
    · subst hnm; simp [c₀]
    · simp only [hnm, ↓reduceIte, mul_zero, sub_zero]
      have hvid := hvolterra_id (s n)
      rw [hu_biorth n] at hvid
      simp only [hnm, ↓reduceIte] at hvid
      have hne_c : ((s n - r₀ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hr₀ n hnm).symm)
      exact (mul_eq_zero.mp hvid).resolve_left hne_c
  obtain ⟨_, _, hrb_s⟩ := hrb
  have horth_span : ∀ v ∈ Submodule.span ℂ (Set.range fun n : ℤ ↦ exp1DLp (s n)),
      ⟪v, ψ_Lp - c₀ • u⟫_ℂ = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem _ hm => obtain ⟨n, rfl⟩ := hm; exact horth_diff n
    | zero => exact inner_zero_left _
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
    | smul r x₁ _ ih₁ => rw [inner_smul_left, ih₁, mul_zero]
  have hdense_s := (InnerProductSpace.isRieszBasis_iff.mp hrb_s).2
  have hclosed_s :
      IsClosed {v : Lp ℂ 2 (volume.restrict (piCube 1)) | ⟪v, ψ_Lp - c₀ • u⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hcl_s := closure_minimal (fun v hv ↦ horth_span v hv) hclosed_s
  rw [hdense_s.closure_eq] at hcl_s
  have hmem_bot : ψ_Lp - c₀ • u = 0 := inner_self_eq_zero.mp (hcl_s (Set.mem_univ _))
  have hψ_eq : ψ_Lp = c₀ • u := sub_eq_zero.mp hmem_bot
  have hrel : ∀ t : ℝ, (((t - r₀ : ℝ) : ℂ) * c₀ - 1) * ⟪exp1DLp t, u⟫_ℂ = 0 := by
    intro t
    have hv := hvolterra_id t
    rw [hψ_eq, inner_smul_right] at hv
    linear_combination hv
  have hc₀_eq : ((s m₀ - r₀ : ℝ) : ℂ) * c₀ = 1 := by
    have hv0 := hrel (s m₀)
    rw [hu_biorth m₀] at hv0
    simp only [↓reduceIte, mul_one] at hv0
    exact sub_eq_zero.mp hv0
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hc₀_eq; exact zero_ne_one hc₀_eq
  have hvanish_off : ∀ t : ℝ, t ≠ s m₀ → ⟪exp1DLp t, u⟫_ℂ = 0 := by
    intro t ht
    have hv := hrel t
    have hfac_ne : ((t - r₀ : ℝ) : ℂ) * c₀ - 1 ≠ 0 := fun h0 ↦ by
      have heq_mul : ((t - r₀ : ℝ) : ℂ) * c₀ = ((s m₀ - r₀ : ℝ) : ℂ) * c₀ :=
        (sub_eq_zero.mp h0).trans hc₀_eq.symm
      have heq_c : ((t - r₀ : ℝ) : ℂ) = ((s m₀ - r₀ : ℝ) : ℂ) :=
        mul_right_cancel₀ hc₀_ne heq_mul
      have heq_r : t - r₀ = s m₀ - r₀ := Complex.ofReal_injective heq_c
      exact ht (by linarith)
    exact (mul_eq_zero.mp hv).resolve_left hfac_ne
  let iso := baileyFourierRestrictIso (piCube 1) (measurableSet_piCube 1)
  have hG_eval : ∀ t : ℝ, ⟪exp1DLp t, u⟫_ℂ =
      (iso u).eval (EuclideanSpace.single (0 : Fin 1) t) := by
    intro t
    rw [← iso.inner_map_map, baileyFourierRestrictIso_exp1DLp, ← PaleyWienerSpace.coe_apply_eq_eval]
    exact RKHS.inner_scalarKer_left (EuclideanSpace.single (0 : Fin 1) t) (iso u)
  have hcont_t : Continuous (fun t : ℝ ↦ ⟪exp1DLp t, u⟫_ℂ) := by
    simp_rw [hG_eval]
    have hsing_cont : Continuous (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) := by
      have hsing_eq : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) =
          fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext t i; fin_cases i; simp [EuclideanSpace.single]
      rw [hsing_eq]
      exact continuous_id.smul continuous_const
    exact (PaleyWienerSpace.continuous_eval
      (PaleyWienerSpace.volume_ne_top_of_isFiniteMeasure inferInstance) (iso u)).comp hsing_cont
  have hinv_lim : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat 1)
  have hseq_lim : Tendsto (fun k : ℕ ↦ s m₀ + 1 / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 (s m₀)) := by
    simpa using (tendsto_const_nhds (x := s m₀)).add hinv_lim
  have hlim1 : Tendsto (fun k : ℕ ↦ ⟪exp1DLp (s m₀ + 1 / ((k + 1 : ℕ) : ℝ)), u⟫_ℂ)
      atTop (𝓝 ⟪exp1DLp (s m₀), u⟫_ℂ) :=
    (hcont_t.tendsto (s m₀)).comp hseq_lim
  have hlim0 : Tendsto (fun k : ℕ ↦ ⟪exp1DLp (s m₀ + 1 / ((k + 1 : ℕ) : ℝ)), u⟫_ℂ)
      atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℂ))).congr fun k ↦ (hvanish_off _ ?_).symm
    have hpos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    linarith
  have h10 : ⟪exp1DLp (s m₀), u⟫_ℂ = 0 := tendsto_nhds_unique hlim1 hlim0
  rw [hu_biorth m₀] at h10
  simp only [↓reduceIte] at h10
  exact one_ne_zero h10

/-- **One-Dimensional Exponential Single-Node Replacement**: if `(exp1DLp (s n))_{n ∈ ℤ}` is a
Riesz basis of `L²([-π, π]^1)` and `r₀ : ℝ` satisfies `r₀ ≠ s n` for all `n ≠ m₀`, then replacing
`s m₀` by `r₀` preserves the Riesz-basis property on `L²([-π, π]^1)`. -/
theorem isRieszBasis_update_exp1DLp {s : ℤ → ℝ}
    (hrb : ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ (fun n : ℤ ↦ exp1DLp (s n)) A B)
    (m₀ : ℤ) {r₀ : ℝ} (hr₀ : ∀ n : ℤ, n ≠ m₀ → r₀ ≠ s n) :
    ∃ A' B' : ℝ,
      InnerProductSpace.IsRieszBasis ℂ (fun n : ℤ ↦ exp1DLp (Function.update s m₀ r₀ n)) A' B' := by
  let b := exp1DHilbertBasis
  obtain ⟨U, hU⟩ := (exists_cle_hilbertBasis_iff_isRieszBasis b (fun n : ℤ ↦ exp1DLp (s n))).mpr hrb
  obtain ⟨u, hu_def⟩ :
      ∃ u : Lp ℂ 2 (volume.restrict (piCube 1)),
        u = U.symm.toContinuousLinearMap.adjoint (b m₀) :=
    ⟨_, rfl⟩
  have hu_biorth : ∀ n : ℤ, ⟪exp1DLp (s n), u⟫_ℂ = if n = m₀ then 1 else 0 := fun n ↦ by
    rw [hu_def, ← hU n, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe,
      U.symm_apply_apply]
    exact orthonormal_iff_ite.mp b.orthonormal n m₀
  have hinner_ne : ⟪exp1DLp r₀, u⟫_ℂ ≠ 0 :=
    inner_exp1DLp_ne_zero_of_biorthogonal hrb m₀ hr₀ u hu_biorth
  have hinner_b : ⟪U.symm (exp1DLp r₀), b m₀⟫_ℂ ≠ 0 := by
    have heq : ⟪U.symm (exp1DLp r₀), b m₀⟫_ℂ = ⟪exp1DLp r₀, u⟫_ℂ := by
      rw [hu_def, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearEquiv.coe_coe]
    rwa [heq]
  obtain ⟨A₁, B₁, hrb₁⟩ :=
    (isRieszBasis_update_hilbertBasis_iff b m₀ (U.symm (exp1DLp r₀))).mpr hinner_b
  obtain ⟨V, hV⟩ := (exists_cle_hilbertBasis_iff_isRieszBasis b _).mpr ⟨A₁, B₁, hrb₁⟩
  refine (exists_cle_hilbertBasis_iff_isRieszBasis b _).mp ⟨V.trans U, fun n ↦ ?_⟩
  rw [ContinuousLinearEquiv.trans_apply, hV n]
  by_cases hn : n = m₀
  · subst hn
    rw [Function.update_self, Function.update_self, U.apply_symm_apply]
  · have h1 : Function.update (⇑b) m₀ (U.symm (exp1DLp r₀)) n = b n :=
      Function.update_of_ne hn _ _
    have h2 : Function.update s m₀ r₀ n = s n := Function.update_of_ne hn r₀ s
    exact (congrArg U h1).trans ((hU n).trans (congrArg exp1DLp h2.symm))

/-- Concrete cofinite-bound form of **Theorem 5.6 (Pak–Shin)** (`\label{pakshin}`,
`main.tex:700–702`): if `t : ℤ → ℝ` is injective and eventually satisfies `|n - t n| ≤ D < 1/4`
along `Filter.cofinite`, then `(exp1DLp (t k))_{k ∈ ℤ}` is a Riesz basis for `L²([-π, π]^1)`. -/
theorem pakShin_rieszBasis_of_eventually_le {t : ℤ → ℝ} (ht_inj : Function.Injective t)
    {D : ℝ} (hD₁ : D < 1 / 4)
    (ht_cof : ∀ᶠ n : ℤ in Filter.cofinite, |(n : ℝ) - t n| ≤ D) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ (fun k : ℤ ↦ exp1DLp (t k)) A B := by
  classical
  let D' : ℝ := max (max D 0) (1 / 8)
  have hD'_pos : 0 < D' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hD'_lt : D' < 1 / 4 := max_lt (max_lt hD₁ (by norm_num)) (by norm_num)
  have hfin : {n : ℤ | ¬ |t n - (n : ℝ)| ≤ D'}.Finite :=
    Filter.eventually_cofinite.mp (ht_cof.mono fun n hn ↦ by
      rw [abs_sub_comm]
      exact hn.trans ((le_max_left D 0).trans (le_max_left _ _)))
  let S : Finset ℤ := hfin.toFinset
  have hnot_S : ∀ n : ℤ, n ∉ S → |t n - (n : ℝ)| ≤ D' := by
    intro n hn
    by_contra hbad
    exact hn (hfin.mem_toFinset.mpr hbad)
  let Bad : Finset ℝ := S.biUnion fun n ↦ S.image fun k ↦ t k - (n : ℝ)
  let candFn : ℕ → ℝ := fun j ↦ D' / ((j + 2 : ℕ) : ℝ)
  have hcand_inj : Set.InjOn candFn ↑(Finset.range (Bad.card + 1)) := by
    intro j₁ _ j₂ _ h
    dsimp only [candFn] at h
    have h1 : ((j₁ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((j₂ + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul : D' * ((j₂ + 2 : ℕ) : ℝ) = D' * ((j₁ + 2 : ℕ) : ℝ) :=
      (div_eq_div_iff h1 h2).mp h
    have heq : ((j₁ + 2 : ℕ) : ℝ) = ((j₂ + 2 : ℕ) : ℝ) :=
      (mul_left_cancel₀ hD'_pos.ne' hmul).symm
    have hnat : j₁ + 2 = j₂ + 2 := Nat.cast_injective heq
    omega
  let Cand : Finset ℝ := (Finset.range (Bad.card + 1)).image candFn
  have hcard_lt : Bad.card < Cand.card := by
    rw [Finset.card_image_of_injOn hcand_inj, Finset.card_range]
    omega
  obtain ⟨δs, hδ_mem, hδ_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  obtain ⟨j₀, _, hδs_eq⟩ := Finset.mem_image.mp hδ_mem
  have hδ_pos : 0 < δs := by rw [← hδs_eq]; dsimp only [candFn]; positivity
  have hδ_le : δs ≤ D' := by
    rw [← hδs_eq]; dsimp only [candFn]
    refine div_le_self hD'_pos.le ?_
    exact_mod_cast (by omega : 1 ≤ j₀ + 2)
  let t_base (n : ℤ) : ℝ := if n ∈ S then (n : ℝ) + δs else t n
  have ht_base_kadec : ∀ n : ℤ, |t_base n - (n : ℝ)| ≤ D' := fun n ↦ by
    dsimp only [t_base]
    split_ifs with hn
    · simp [abs_of_pos hδ_pos, hδ_le]
    · exact hnot_S n hn
  let seqFor (T : Finset ℤ) (n : ℤ) : ℝ := if n ∈ T then t n else t_base n
  have hseq_inj : ∀ T : Finset ℤ, T ⊆ S → Function.Injective (seqFor T) := by
    intro T hTS n₁ n₂ heq
    have hdisj_balls : ∀ a b : ℤ, a ≠ b →
        ∀ x y : ℝ, |x - (a : ℝ)| ≤ D' → |y - (b : ℝ)| ≤ D' → x ≠ y := by
      intro a b hab x y hx hy hxy
      have hint : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
        have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
        have h1 : (1 : ℝ) ≤ |(a - b : ℤ)| := by exact_mod_cast Int.one_le_abs hsub
        simpa [Int.cast_sub] using h1
      have htri : |(a : ℝ) - (b : ℝ)| ≤ |x - (a : ℝ)| + |y - (b : ℝ)| := by
        rw [hxy]
        have := abs_add_le ((y - (b : ℝ))) (-((y - (a : ℝ))))
        have h_id : (y - (b : ℝ)) + -(y - (a : ℝ)) = (a : ℝ) - (b : ℝ) := by ring
        rw [h_id, abs_neg] at this
        linarith
      linarith
    have hnot_bad_eq : ∀ a ∈ S, ∀ k ∈ S, (a : ℝ) + δs ≠ t k := by
      intro a ha k hk h_eq
      apply hδ_not_bad
      refine Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr ⟨k, hk, ?_⟩⟩
      linarith
    dsimp only [seqFor] at heq
    by_cases h1 : n₁ ∈ T <;> by_cases h2 : n₂ ∈ T
    · simp only [h1, h2, ↓reduceIte] at heq
      exact ht_inj heq
    · simp only [h1, h2, ↓reduceIte, t_base] at heq
      split_ifs at heq with h2S
      · exact absurd heq.symm (hnot_bad_eq n₂ h2S n₁ (hTS h1))
      · exact absurd heq (ht_inj.ne fun h ↦ h2S (h ▸ hTS h1))
    · simp only [h1, h2, ↓reduceIte, t_base] at heq
      split_ifs at heq with h1S
      · exact absurd heq (hnot_bad_eq n₁ h1S n₂ (hTS h2))
      · exact absurd heq (ht_inj.ne fun h ↦ h1S (h ▸ hTS h2))
    · simp only [h1, h2, ↓reduceIte] at heq
      by_contra hne
      exact hdisj_balls n₁ n₂ hne (t_base n₁) (t_base n₂)
        (ht_base_kadec n₁) (ht_base_kadec n₂) heq
  have hmain_ind : ∀ T : Finset ℤ, T ⊆ S →
      ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ (fun k : ℤ ↦ exp1DLp (seqFor T k)) A B := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro _
        have heq : seqFor ∅ = t_base := funext fun n ↦ by simp [seqFor]
        rw [heq]
        exact ⟨_, _, kadec_quarter_rieszBasis hD'_pos.le hD'_lt ht_base_kadec⟩
    | insert m₀ T' hm₀ ih =>
        intro hTS
        have hT'_sub : T' ⊆ S := (Finset.subset_insert m₀ T').trans hTS
        have hrb_T' := ih hT'_sub
        have hinj_ins := hseq_inj (insert m₀ T') hTS
        have hupd : seqFor (insert m₀ T') = Function.update (seqFor T') m₀ (t m₀) := by
          ext n
          by_cases hnm : n = m₀
          · subst hnm; simp [seqFor]
          · simp [seqFor, hnm]
        have hno_coll : ∀ n : ℤ, n ≠ m₀ → t m₀ ≠ seqFor T' n := by
          intro n hne hbad
          have h1 : seqFor (insert m₀ T') m₀ = t m₀ := by simp [seqFor]
          have h2 : seqFor (insert m₀ T') n = seqFor T' n := by simp [seqFor, hne]
          exact hne (hinj_ins (by rw [h2, ← hbad, ← h1]))
        rw [hupd]
        exact isRieszBasis_update_exp1DLp hrb_T' m₀ hno_coll
  have hseq_S : seqFor S = t := by
    ext n
    dsimp only [seqFor, t_base]
    by_cases hn : n ∈ S <;> simp [hn]
  simpa [hseq_S] using hmain_ind S Subset.rfl

/-- **Theorem 5.6 (Pak–Shin)** (`\label{pakshin}`, `main.tex:700–702`): let `(t_n)_{n ∈ ℤ} ⊂ ℝ`
be a sequence of distinct points such that `limsup_{|n| → ∞} |n - t_n| = L < 1/4`. Then
`(f_k)_{k ∈ ℤ}`, defined by `f_k(x) = (2π)^{-1/2} e^{i t_k x}` (`exp1DLp (t k)`), is a Riesz
basis for `L²([-π, π]^1)`. -/
theorem pakShin_rieszBasis {t : ℤ → ℝ} (ht_inj : Function.Injective t)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.cofinite fun n : ℤ ↦ |(n : ℝ) - t n|)
    (hlim : Filter.limsup (fun n : ℤ ↦ |(n : ℝ) - t n|) Filter.cofinite < 1 / 4) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ (fun k : ℤ ↦ exp1DLp (t k)) A B := by
  let L := Filter.limsup (fun n : ℤ ↦ |(n : ℝ) - t n|) Filter.cofinite
  let D : ℝ := (L + 1 / 4) / 2
  have hL_lt_D : L < D := by dsimp only [D]; linarith
  have hD_lt : D < 1 / 4 := by dsimp only [D]; linarith
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.cofinite (fun n : ℤ ↦ |(n : ℝ) - t n|) :=
    Filter.isCoboundedUnder_le_of_le Filter.cofinite fun n ↦ abs_nonneg _
  have hev_lt : ∀ᶠ n : ℤ in Filter.cofinite, |(n : ℝ) - t n| < D :=
    (Filter.limsup_le_iff (h₁ := hcob) (h₂ := hbdd)).mp le_rfl D hL_lt_D
  exact pakShin_rieszBasis_of_eventually_le ht_inj hD_lt (hev_lt.mono fun _ hn ↦ hn.le)

end PakShinTheorem

end Papers.arxiv_1009_2043
