module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Pritchard, "An LP with Integrality
   Gap 1+epsilon for Multidimensional Knapsack", arXiv:1005.3324,
   https://arxiv.org/abs/1005.3324. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1005_3324.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: Rounding and Filtering for Multidimensional Knapsack

This module formalizes Section 2 (`sec:knap-ptas`) of David Pritchard,
*An LP with Integrality Gap $1+\epsilon$ for Multidimensional Knapsack* (`arXiv:1005.3324`):

- **Lemma (`lemma:knapstruct`, `main.tex:110-112`)**: Every extreme point solution of the
  $k$-dimensional packing (or covering) knapsack LP relaxation has at most $k$ fractional
  coordinates (`lemma_knapstruct_packing`, `lemma_knapstruct_covering`).
- **Corollary (`cor:knapround`, `main.tex:118-120`)**: Rounding down an extreme point of the
  packing LP loses at most $k c_{\max}$ in objective (`cor_knapround_packing`), and rounding up an
  extreme point of the covering LP increases the objective by at most $k c_{\max}$
  (`cor_knapround_covering`).
- **Filtering and residual knapsack instances (`main.tex:121-128`, `main.tex:168`)**: Exact
  top-$\gamma$ multiset extraction `topItems`, minimum-support threshold `minSupp`, and residual
  bounds and right-hand sides `residualBound`, `residualRhsPacking`, `residualRhsCovering`.
- **Corollary (`cor:knapoptround`, `main.tex:129-132`)**: Guessing the $\gamma$ most profitable
  items of an optimal integral solution $x_{\mathrm{OPT}}$ and rounding down an optimal extreme
  point of the residual LP yields a feasible integral solution of value at least
  $(1 - k/\gamma)\,\mathrm{OPT}$ (`cor_knapoptround`).
-/

public section

namespace Papers.arxiv_1005_3324

open Matrix Set

section ExtremePointStructure

variable {k n : ℕ}

/-- Constraint functionals for `PackingLP A b d` expressed as a `TauCeti.polyhedron`. -/
private def packingDual (A : Matrix (Fin k) (Fin n) ℝ) (d : Fin n → WithTop ℕ) :
    (Fin k ⊕ Fin n ⊕ {i : Fin n // d i ≠ ⊤}) → Module.Dual ℝ (Fin n → ℝ)
  | Sum.inl r =>
      { toFun := fun x ↦ -(A r ⬝ᵥ x)
        map_add' := fun x y ↦ by rw [dotProduct_add, neg_add]
        map_smul' := fun a x ↦ by rw [dotProduct_smul, smul_eq_mul, neg_mul_eq_mul_neg]; rfl }
  | Sum.inr (Sum.inl i) =>
      { toFun := fun x ↦ x i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  | Sum.inr (Sum.inr ⟨i, _⟩) =>
      { toFun := fun x ↦ -x i
        map_add' := fun _ _ ↦ neg_add _ _
        map_smul' := fun a x ↦ by simp [Pi.smul_apply, smul_eq_mul] }

/-- Right-hand side thresholds for `PackingLP A b d` expressed as a `TauCeti.polyhedron`. -/
private def packingRhs (b : Fin k → ℝ) (d : Fin n → WithTop ℕ) :
    (Fin k ⊕ Fin n ⊕ {i : Fin n // d i ≠ ⊤}) → ℝ
  | Sum.inl r => -b r
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr ⟨i, hi⟩) => -(((d i).untop hi : ℕ) : ℝ)

/-- `PackingLP A b d` coincides with the half-space intersection `TauCeti.polyhedron`. -/
private theorem packingLP_eq_polyhedron (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) :
    PackingLP A b d = TauCeti.polyhedron (packingDual A d) (packingRhs b d) := by
  ext x
  simp only [mem_packingLP_iff, withinUpperBound_iff, TauCeti.mem_polyhedron]
  constructor
  · rintro ⟨hnn, hub, hAx⟩ j
    rcases j with r | (i | ⟨i, hi⟩)
    · have hr := hAx r
      simp only [packingDual, packingRhs, LinearMap.coe_mk, AddHom.coe_mk, neg_le_neg_iff]
      exact hr
    · simpa [packingDual, packingRhs] using hnn i
    · have hle : x i ≤ (((d i).untop hi : ℕ) : ℝ) :=
        hub i ((d i).untop hi) (WithTop.coe_untop (d i) hi).symm
      simpa [packingDual, packingRhs] using hle
  · intro hx
    refine ⟨fun i ↦ ?_, fun i m hm ↦ ?_, fun r ↦ ?_⟩
    · simpa [packingDual, packingRhs] using hx (Sum.inr (Sum.inl i))
    · have hi : d i ≠ ⊤ := by simp [hm]
      have huntop : (d i).untop hi = m :=
        WithTop.coe_injective ((WithTop.coe_untop (d i) hi).trans hm)
      have hle := hx (Sum.inr (Sum.inr ⟨i, hi⟩))
      simp only [packingDual, packingRhs, LinearMap.coe_mk, AddHom.coe_mk, neg_le_neg_iff,
        huntop] at hle
      exact hle
    · have hr := hx (Sum.inl r)
      simp only [packingDual, packingRhs, LinearMap.coe_mk, AddHom.coe_mk, neg_le_neg_iff] at hr
      exact hr

/-- Matrix representation of `PackingLP A b d` as `{x | M *ᵥ x ≤ r}` for LP optimization. -/
private def packingMat (A : Matrix (Fin k) (Fin n) ℝ) (d : Fin n → WithTop ℕ) :
    Matrix (Fin k ⊕ Fin n ⊕ {i : Fin n // d i ≠ ⊤}) (Fin n) ℝ :=
  Matrix.of fun row j ↦ match row with
    | Sum.inl r => A r j
    | Sum.inr (Sum.inl i) => if j = i then -1 else 0
    | Sum.inr (Sum.inr ⟨i, _⟩) => if j = i then 1 else 0

private def packingVec (b : Fin k → ℝ) (d : Fin n → WithTop ℕ) :
    (Fin k ⊕ Fin n ⊕ {i : Fin n // d i ≠ ⊤}) → ℝ
  | Sum.inl r => b r
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr ⟨i, hi⟩) => (((d i).untop hi : ℕ) : ℝ)

private theorem packingLP_eq_setOf_mulVec_le (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) :
    PackingLP A b d = {x | packingMat A d *ᵥ x ≤ packingVec b d} := by
  ext x
  simp only [mem_packingLP_iff, withinUpperBound_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hnn, hub, hAx⟩ row
    rcases row with r | (i | ⟨i, hi⟩)
    · simpa [packingMat, packingVec, mulVec, dotProduct] using hAx r
    · simp only [packingMat, packingVec, mulVec, dotProduct, Matrix.of_apply]
      have hsum : (∑ j : Fin n, (if j = i then (-1 : ℝ) else 0) * x j) = -x i := by
        simp
      rw [hsum]
      linarith [hnn i]
    · simp only [packingMat, packingVec, mulVec, dotProduct, Matrix.of_apply]
      have hsum : (∑ j : Fin n, (if j = i then (1 : ℝ) else 0) * x j) = x i := by
        simp
      rw [hsum]
      exact hub i ((d i).untop hi) (WithTop.coe_untop (d i) hi).symm
  · intro hMx
    refine ⟨fun i ↦ ?_, fun i m hm ↦ ?_, fun r ↦ ?_⟩
    · have hrow := hMx (Sum.inr (Sum.inl i))
      simp only [packingMat, packingVec, mulVec, dotProduct, Matrix.of_apply] at hrow
      have hsum : (∑ j : Fin n, (if j = i then (-1 : ℝ) else 0) * x j) = -x i := by
        simp
      rw [hsum] at hrow
      linarith
    · have hi : d i ≠ ⊤ := by simp [hm]
      have huntop : (d i).untop hi = m :=
        WithTop.coe_injective ((WithTop.coe_untop (d i) hi).trans hm)
      have hrow := hMx (Sum.inr (Sum.inr ⟨i, hi⟩))
      simp only [packingMat, packingVec, mulVec, dotProduct, Matrix.of_apply, huntop] at hrow
      have hsum : (∑ j : Fin n, (if j = i then (1 : ℝ) else 0) * x j) = x i := by
        simp
      rw [hsum] at hrow
      exact hrow
    · simpa [packingMat, packingVec, mulVec, dotProduct] using hMx (Sum.inl r)

/-- `CoveringLP A b d` is literally `PackingLP (-A) (-b) d`. -/
theorem coveringLP_eq_packingLP_neg (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) :
    CoveringLP A b d = PackingLP (-A) (-b) d := by
  ext x
  simp only [mem_coveringLP_iff, mem_packingLP_iff, neg_mulVec]
  constructor
  · rintro ⟨hnn, hub, hAx⟩
    exact ⟨hnn, hub, fun r ↦ by simpa using hAx r⟩
  · rintro ⟨hnn, hub, hAx⟩
    exact ⟨hnn, hub, fun r ↦ by simpa using hAx r⟩

/-- **Lemma (`lemma:knapstruct`, `main.tex:110-112`), packing version**:
Every extreme point solution `x` of the $k$-dimensional packing knapsack LP relaxation
$\mathcal{K}(A, b, c, d)$ is fractional in at most `k` coordinates. -/
theorem lemma_knapstruct_packing {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} {x : Fin n → ℝ}
    (hx : x ∈ (PackingLP A b d).extremePoints ℝ) :
    (fracCoords x).card ≤ k := by
  classical
  rw [packingLP_eq_polyhedron] at hx
  obtain ⟨_, hker⟩ := (TauCeti.mem_extremePoints_polyhedron_iff).1 hx
  let extendZero : (fracCoords x → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun u i ↦ if h : i ∈ fracCoords x then u ⟨i, h⟩ else 0
      map_add' := fun u v ↦ by ext i; by_cases h : i ∈ fracCoords x <;> simp [h]
      map_smul' := fun a u ↦ by ext i; by_cases h : i ∈ fracCoords x <;> simp [h] }
  let T : (fracCoords x → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun u ↦ A *ᵥ extendZero u
      map_add' := fun u v ↦ by simp [map_add, mulVec_add]
      map_smul' := fun a u ↦ by simp [map_smul, mulVec_smul] }
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have hw : extendZero u = 0 := by
      refine hker (extendZero u) fun j hj ↦ ?_
      rcases j with r | (i | ⟨i, hi⟩)
      · have hTr : (A *ᵥ extendZero u) r = 0 := congr_fun hu r
        simpa [packingDual, mulVec] using congr_arg Neg.neg hTr
      · have hxi : x i = 0 := by simpa [TauCeti.mem_activeSet, packingDual, packingRhs] using hj
        have hnot : i ∉ fracCoords x := by
          rw [mem_fracCoords_iff]
          push Not
          exact ⟨0, by simpa using hxi⟩
        simp [packingDual, extendZero, hnot]
      · have hxi : x i = (((d i).untop hi : ℕ) : ℝ) := by
          have := hj
          simp only [TauCeti.mem_activeSet, packingDual, packingRhs, LinearMap.coe_mk,
            AddHom.coe_mk, neg_inj] at this
          exact this
        have hnot : i ∉ fracCoords x := by
          rw [mem_fracCoords_iff]
          push Not
          exact ⟨((d i).untop hi : ℤ), by simpa using hxi⟩
        simp [packingDual, extendZero, hnot]
    ext ⟨i, hi⟩
    have hwi : extendZero u i = 0 := congr_fun hw i
    simpa [extendZero, hi] using hwi
  have hrank := LinearMap.finrank_le_finrank_of_injective hTinj
  simpa [Module.finrank_fintype_fun_eq_card] using hrank

/-- **Lemma (`lemma:knapstruct`, `main.tex:110-112`), covering version**:
Every extreme point solution `x` of the $k$-dimensional covering knapsack LP relaxation is
fractional in at most `k` coordinates. -/
theorem lemma_knapstruct_covering {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} {x : Fin n → ℝ}
    (hx : x ∈ (CoveringLP A b d).extremePoints ℝ) :
    (fracCoords x).card ≤ k := by
  rw [coveringLP_eq_packingLP_neg] at hx
  exact lemma_knapstruct_packing hx

/-- A linear objective bounded above on a nonempty `PackingLP A b d` attains its maximum at an
extreme point. -/
theorem exists_isGreatest_extremePoint_packingLP (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (c : Fin n → ℝ)
    (hne : (PackingLP A b d).Nonempty)
    (hbdd : BddAbove ((c ⬝ᵥ ·) '' PackingLP A b d)) :
    ∃ x ∈ (PackingLP A b d).extremePoints ℝ,
      IsGreatest ((c ⬝ᵥ ·) '' PackingLP A b d) (c ⬝ᵥ x) := by
  rw [packingLP_eq_setOf_mulVec_le] at hne hbdd ⊢
  refine exists_isGreatest_extremePoint_of_nonneg (packingMat A d) (packingVec b d) c hne ?_ hbdd
  intro x hx
  have hx' : x ∈ PackingLP A b d := by rw [packingLP_eq_setOf_mulVec_le]; exact hx
  exact (mem_packingLP_iff.1 hx').1

/-- A nonnegative linear objective on a nonempty `CoveringLP A b d` attains its minimum at an
extreme point. -/
theorem exists_isLeast_extremePoint_coveringLP (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hne : (CoveringLP A b d).Nonempty) :
    ∃ x ∈ (CoveringLP A b d).extremePoints ℝ,
      IsLeast ((c ⬝ᵥ ·) '' CoveringLP A b d) (c ⬝ᵥ x) := by
  rw [coveringLP_eq_packingLP_neg, packingLP_eq_setOf_mulVec_le] at hne ⊢
  refine exists_isLeast_extremePoint_of_nonneg (packingMat (-A) d) (packingVec (-b) d) c hne ?_ hc
  intro x hx
  have hx' : x ∈ PackingLP (-A) (-b) d := by rw [packingLP_eq_setOf_mulVec_le]; exact hx
  exact (mem_packingLP_iff.1 hx').1

end ExtremePointStructure

section RoundingBounds

variable {k n : ℕ}

/-- Rounding down loses at most `|fracCoords x| * M` when `0 ≤ c` and every fractional coordinate
has cost at most `M`. -/
theorem dotProduct_sub_le_dotProduct_floorVec {x c : Fin n → ℝ} {M : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hM : ∀ i ∈ fracCoords x, c i ≤ M) :
    c ⬝ᵥ x - ((fracCoords x).card : ℝ) * M ≤ c ⬝ᵥ floorVec x := by
  classical
  have hdiff : c ⬝ᵥ x - c ⬝ᵥ floorVec x =
      ∑ i ∈ fracCoords x, c i * (x i - (⌊x i⌋ : ℝ)) := by
    rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ (fracCoords x))]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [floorVec_apply]
      ring
    · intro i _ hi
      rw [mem_fracCoords_iff] at hi
      push Not at hi
      obtain ⟨z, hz⟩ := hi
      simp [floorVec_apply, hz]
  have hle : ∑ i ∈ fracCoords x, c i * (x i - (⌊x i⌋ : ℝ)) ≤
      ((fracCoords x).card : ℝ) * M := by
    calc ∑ i ∈ fracCoords x, c i * (x i - (⌊x i⌋ : ℝ))
        ≤ ∑ i ∈ fracCoords x, c i * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hfrac : x i - (⌊x i⌋ : ℝ) ≤ 1 := le_of_lt (by linarith [Int.lt_floor_add_one (x i)])
          exact mul_le_mul_of_nonneg_left hfrac (hc i)
      _ ≤ ∑ _i ∈ fracCoords x, M := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          simpa using hM i hi
      _ = ((fracCoords x).card : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Rounding up increases a nonnegative linear objective by at most `|fracCoords x| * M` when
every fractional coordinate has cost at most `M`. -/
theorem dotProduct_ceilVec_le_dotProduct_add {x c : Fin n → ℝ} {M : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hM : ∀ i ∈ fracCoords x, c i ≤ M) :
    c ⬝ᵥ ceilVec x ≤ c ⬝ᵥ x + ((fracCoords x).card : ℝ) * M := by
  classical
  have hdiff : c ⬝ᵥ ceilVec x - c ⬝ᵥ x =
      ∑ i ∈ fracCoords x, c i * ((⌈x i⌉ : ℝ) - x i) := by
    rw [dotProduct, dotProduct, ← Finset.sum_sub_distrib]
    rw [← Finset.sum_subset (Finset.subset_univ (fracCoords x))]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [ceilVec_apply]
      ring
    · intro i _ hi
      rw [mem_fracCoords_iff] at hi
      push Not at hi
      obtain ⟨z, hz⟩ := hi
      simp [ceilVec_apply, hz]
  have hle : ∑ i ∈ fracCoords x, c i * ((⌈x i⌉ : ℝ) - x i) ≤
      ((fracCoords x).card : ℝ) * M := by
    calc ∑ i ∈ fracCoords x, c i * ((⌈x i⌉ : ℝ) - x i)
        ≤ ∑ i ∈ fracCoords x, c i * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hfrac : (⌈x i⌉ : ℝ) - x i ≤ 1 := le_of_lt (by linarith [Int.ceil_lt_add_one (x i)])
          exact mul_le_mul_of_nonneg_left hfrac (hc i)
      _ ≤ ∑ _i ∈ fracCoords x, M := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          simpa using hM i hi
      _ = ((fracCoords x).card : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- **Corollary (`cor:knapround`, `main.tex:118-120`), packing version**:
For any extreme point solution `x` of $\mathcal{K}(A, b, c, d)$ with `0 ≤ c`,
`c ⬝ᵥ floorVec x ≥ c ⬝ᵥ x - k * cMax c`. -/
theorem cor_knapround_packing {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {x : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hx : x ∈ (PackingLP A b d).extremePoints ℝ) :
    c ⬝ᵥ x - (k : ℝ) * cMax c ≤ c ⬝ᵥ floorVec x := by
  have hcard : ((fracCoords x).card : ℝ) ≤ (k : ℝ) :=
    Nat.cast_le.2 (lemma_knapstruct_packing hx)
  have h1 := dotProduct_sub_le_dotProduct_floorVec (x := x) hc (fun i _ ↦ le_cMax i)
  have h2 : ((fracCoords x).card : ℝ) * cMax c ≤ (k : ℝ) * cMax c :=
    mul_le_mul_of_nonneg_right hcard (cMax_nonneg hc)
  linarith

/-- **Corollary (`cor:knapround`, `main.tex:118-120`), covering analogue**:
For any extreme point solution `x` of the covering LP with `0 ≤ c`,
`c ⬝ᵥ ceilVec x ≤ c ⬝ᵥ x + k * cMax c`. -/
theorem cor_knapround_covering {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {x : Fin n → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hx : x ∈ (CoveringLP A b d).extremePoints ℝ) :
    c ⬝ᵥ ceilVec x ≤ c ⬝ᵥ x + (k : ℝ) * cMax c := by
  have hcard : ((fracCoords x).card : ℝ) ≤ (k : ℝ) :=
    Nat.cast_le.2 (lemma_knapstruct_covering hx)
  have h1 := dotProduct_ceilVec_le_dotProduct_add (x := x) hc (fun i _ ↦ le_cMax i)
  have h2 : ((fracCoords x).card : ℝ) * cMax c ≤ (k : ℝ) * cMax c :=
    mul_le_mul_of_nonneg_right hcard (cMax_nonneg hc)
  linarith

end RoundingBounds

section FilteringAndResidual

variable {k n : ℕ}

/-- Tie-broken weak linear order on item indices `Fin n` induced by a weight vector `w`:
`i ≤_w j` iff `w i < w j` or (`w i = w j` and `i ≤ j`). When `Monotone w`, this reduces to
the standard order `i ≤ j` (matching footnote 2 of `main.tex:124`). -/
def rankLe (w : Fin n → ℝ) (i j : Fin n) : Prop :=
  w i < w j ∨ (w i = w j ∧ i ≤ j)

/-- Tie-broken strict linear order on item indices `Fin n` induced by `w`. -/
def rankLt (w : Fin n → ℝ) (i j : Fin n) : Prop :=
  w i < w j ∨ (w i = w j ∧ i < j)

theorem rankLe_refl (w : Fin n → ℝ) (i : Fin n) : rankLe w i i :=
  Or.inr ⟨rfl, le_rfl⟩

theorem rankLe_trans {w : Fin n → ℝ} {a b c : Fin n}
    (hab : rankLe w a b) (hbc : rankLe w b c) : rankLe w a c := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1.symm ▸ h3)
  · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩

theorem rankLt_trans {w : Fin n → ℝ} {a b c : Fin n}
    (hab : rankLt w a b) (hbc : rankLt w b c) : rankLt w a c := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1.symm ▸ h3)
  · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩

theorem rankLt_irrefl (w : Fin n → ℝ) (i : Fin n) : ¬rankLt w i i := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact lt_irrefl _ h

theorem rankLe_antisymm {w : Fin n → ℝ} {a b : Fin n}
    (hab : rankLe w a b) (hba : rankLe w b a) : a = b := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
  · exact absurd (lt_trans h1 h3) (lt_irrefl _)
  · exact absurd (h3 ▸ h1) (lt_irrefl _)
  · exact absurd (h1 ▸ h3) (lt_irrefl _)
  · exact le_antisymm h2 h4

theorem rankLe_total (w : Fin n → ℝ) (a b : Fin n) : rankLe w a b ∨ rankLe w b a := by
  rcases lt_trichotomy (w a) (w b) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total a b with hab | hba
    · exact Or.inl (Or.inr ⟨h, hab⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
  · exact Or.inr (Or.inl h)

theorem rankLt_iff_rankLe_and_ne {w : Fin n → ℝ} {a b : Fin n} :
    rankLt w a b ↔ rankLe w a b ∧ a ≠ b := by
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact ⟨Or.inl h, fun heq ↦ lt_irrefl (w a) (heq ▸ h)⟩
    · exact ⟨Or.inr ⟨h1, le_of_lt h2⟩, ne_of_lt h2⟩
  · rintro ⟨h | ⟨h1, h2⟩, hne⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, lt_of_le_of_ne h2 hne⟩

theorem not_rankLe_iff_rankLt {w : Fin n → ℝ} {a b : Fin n} :
    ¬rankLe w a b ↔ rankLt w b a := by
  constructor
  · intro h
    rcases rankLe_total w a b with hab | hba
    · exact absurd hab h
    · refine rankLt_iff_rankLe_and_ne.2 ⟨hba, fun heq ↦ h (heq ▸ rankLe_refl w b)⟩
  · intro hlt hle
    have ⟨hba, hne⟩ := rankLt_iff_rankLe_and_ne.1 hlt
    exact hne (rankLe_antisymm hba hle)

theorem le_of_rankLe {w : Fin n → ℝ} {a b : Fin n} (h : rankLe w a b) : w a ≤ w b := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

theorem rankLe_iff_le_of_monotone {w : Fin n → ℝ} (hw : Monotone w) {a b : Fin n} :
    rankLe w a b ↔ a ≤ b := by
  constructor
  · rintro (hlt | ⟨_, hle⟩)
    · by_contra hgt
      push Not at hgt
      exact not_lt_of_ge (hw (le_of_lt hgt)) hlt
    · exact hle
  · intro hle
    rcases lt_or_eq_of_le (hw hle) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hle⟩

/-- Every nonempty finite subset of `Fin n` has a minimum element under `rankLe w`. -/
theorem exists_min_rankLe (w : Fin n → ℝ) {s : Finset (Fin n)} (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ j ∈ s, rankLe w m j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih ht
      rcases rankLe_total w a m with ham | hma
      · refine ⟨a, Finset.mem_insert_self a t, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hjt
        · exact rankLe_refl w j
        · exact rankLe_trans ham (hmin j hjt)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.1 hj with rfl | hjt
        · exact hma
        · exact hmin j hjt
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, fun j hj ↦ by
        rw [Finset.mem_singleton.1 hj]; exact rankLe_refl w a⟩

/-- The minimum-rank item `μ(g) := min_{≤_w} {i | g i > 0}` in the support of a nonzero multiset
`g : Fin n → ℕ` (`main.tex:124`). -/
noncomputable def minSupp (w : Fin n → ℝ) (g : Fin n → ℕ) (hg : ∃ i, 0 < g i) : Fin n :=
  Classical.choose (exists_min_rankLe w (s := Finset.univ.filter fun i ↦ 0 < g i)
    (let ⟨i, hi⟩ := hg; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩))

theorem minSupp_pos (w : Fin n → ℝ) (g : Fin n → ℕ) (hg : ∃ i, 0 < g i) :
    0 < g (minSupp w g hg) := by
  have hspec := Classical.choose_spec (exists_min_rankLe w (s := Finset.univ.filter fun i ↦ 0 < g i)
    (let ⟨i, hi⟩ := hg; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩))
  exact (Finset.mem_filter.1 hspec.1).2

theorem minSupp_le (w : Fin n → ℝ) (g : Fin n → ℕ) (hg : ∃ i, 0 < g i)
    {i : Fin n} (hi : 0 < g i) :
    rankLe w (minSupp w g hg) i := by
  have hspec := Classical.choose_spec (exists_min_rankLe w (s := Finset.univ.filter fun i ↦ 0 < g i)
    (let ⟨j, hj⟩ := hg; ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩))
  exact hspec.2 i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)

/-- Averaging bound (`main.tex:126`): `‖g‖₁ * w (μ(g)) ≤ w ⬝ᵥ g`. -/
theorem mul_w_minSupp_le_dotProduct (w : Fin n → ℝ) (g : Fin n → ℕ) (hg : ∃ i, 0 < g i) :
    (l1NormNat g : ℝ) * w (minSupp w g hg) ≤ w ⬝ᵥ natVecToReal g := by
  rw [l1NormNat_eq_sum]
  simp only [Nat.cast_sum, Finset.sum_mul, dotProduct, natVecToReal_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : 0 < g i
  · have hle : w (minSupp w g hg) ≤ w i := le_of_rankLe (minSupp_le w g hg hi)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (g i))
  · have hzero : g i = 0 := Nat.eq_zero_of_not_pos hi
    simp [hzero]

/-- Total multiplicity in `x` of items strictly above `i` under `rankLt w`. -/
noncomputable def strictlyAboveCount (w : Fin n → ℝ) (x : Fin n → ℕ) (i : Fin n) : ℕ := by
  classical
  exact ∑ j ∈ Finset.univ.filter (fun j ↦ rankLt w i j), x j

/-- Extract the multiset of the `γ` highest-ranked items in `x` under `rankLe w` (or all of `x`
if `‖x‖₁ < γ`), matching `main.tex:124, 130-131`. -/
noncomputable def topItems (w : Fin n → ℝ) (γ : ℕ) (x : Fin n → ℕ) : Fin n → ℕ :=
  fun i ↦ min (x i) (γ - strictlyAboveCount w x i)

theorem topItems_le (w : Fin n → ℝ) (γ : ℕ) (x : Fin n → ℕ) (i : Fin n) :
    topItems w γ x i ≤ x i :=
  Nat.min_le_left _ _

theorem topItems_eq_self_of_l1NormNat_le (w : Fin n → ℝ) {γ : ℕ} {x : Fin n → ℕ}
    (hx : l1NormNat x ≤ γ) :
    topItems w γ x = x := by
  classical
  ext i
  have hsub : insert i (Finset.univ.filter fun j ↦ rankLt w i j) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hnotmem : i ∉ Finset.univ.filter fun j ↦ rankLt w i j := by
    simp [rankLt_irrefl]
  have hsum : x i + strictlyAboveCount w x i ≤ l1NormNat x := by
    calc x i + strictlyAboveCount w x i
        = ∑ j ∈ insert i (Finset.univ.filter fun j ↦ rankLt w i j), x j := by
          rw [Finset.sum_insert hnotmem, strictlyAboveCount]
      _ ≤ ∑ j ∈ Finset.univ, x j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
      _ = l1NormNat x := (l1NormNat_eq_sum x).symm
  simp only [topItems]
  exact Nat.min_eq_left (by omega)

/-- Telescoping sum over any upper-closed subset `U` under `rankLt w`. -/
private theorem sum_topItems_of_upperClosed (w : Fin n → ℝ) (γ : ℕ) (x : Fin n → ℕ) :
    ∀ m : ℕ, ∀ U : Finset (Fin n), U.card = m →
      (∀ a ∈ U, ∀ b : Fin n, rankLt w a b → b ∈ U) →
      ∑ i ∈ U, topItems w γ x i = min γ (∑ i ∈ U, x i) := by
  classical
  intro m
  induction m with
  | zero =>
    intro U hcard _
    have hU : U = ∅ := Finset.card_eq_zero.1 hcard
    subst hU
    simp
  | succ m ih =>
    intro U hcard hupper
    have hUne : U.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, haU, hamin⟩ := exists_min_rankLe w hUne
    let U' : Finset (Fin n) := U.erase a
    have hU'eq : U' = Finset.univ.filter fun j ↦ rankLt w a j := by
      ext j
      simp only [U', Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hjU⟩
        exact rankLt_iff_rankLe_and_ne.2 ⟨hamin j hjU, hne.symm⟩
      · intro hlt
        exact ⟨(rankLt_iff_rankLe_and_ne.1 hlt).2.symm, hupper a haU j hlt⟩
    have hU'upper : ∀ b ∈ U', ∀ c : Fin n, rankLt w b c → c ∈ U' := by
      intro b hb c hbc
      rw [hU'eq] at hb ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact rankLt_trans hb hbc
    have hU'card : U'.card = m := by
      rw [Finset.card_erase_of_mem haU, hcard]
      rfl
    have hIH := ih U' hU'card hU'upper
    have habove : strictlyAboveCount w x a = ∑ j ∈ U', x j := by
      simp [strictlyAboveCount, hU'eq]
    have hsum_top : ∑ i ∈ U, topItems w γ x i =
        topItems w γ x a + ∑ i ∈ U', topItems w γ x i :=
      (Finset.add_sum_erase U (topItems w γ x) haU).symm
    have hsum_x : ∑ i ∈ U, x i = x a + ∑ i ∈ U', x i :=
      (Finset.add_sum_erase U x haU).symm
    rw [hsum_top, hIH, hsum_x, topItems, habove]
    omega

theorem l1NormNat_topItems (w : Fin n → ℝ) (γ : ℕ) (x : Fin n → ℕ) :
    l1NormNat (topItems w γ x) = min γ (l1NormNat x) := by
  rw [l1NormNat_eq_sum, l1NormNat_eq_sum]
  exact sum_topItems_of_upperClosed w γ x (Finset.univ : Finset (Fin n)).card Finset.univ rfl
    (fun _ _ _ _ ↦ Finset.mem_univ _)

theorem exists_pos_of_l1NormNat_pos {g : Fin n → ℕ} (h : 0 < l1NormNat g) :
    ∃ i : Fin n, 0 < g i := by
  rw [l1NormNat_eq_sum] at h
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt h)
  exact ⟨i, Nat.pos_of_ne_zero hi⟩

/-- Whenever `topItems w γ x` is nonzero, it includes all copies of every item strictly better
than `minSupp w (topItems w γ x)`. -/
theorem topItems_eq_of_rankLt_minSupp (w : Fin n → ℝ) {γ : ℕ} {x : Fin n → ℕ}
    (hg : ∃ i, 0 < topItems w γ x i)
    {j : Fin n} (hj : rankLt w (minSupp w (topItems w γ x) hg) j) :
    topItems w γ x j = x j := by
  classical
  set μ := minSupp w (topItems w γ x) hg
  have hμpos : 0 < topItems w γ x μ := minSupp_pos w (topItems w γ x) hg
  have haboveμ : strictlyAboveCount w x μ < γ := by
    simp only [topItems] at hμpos
    omega
  have hsub : insert j (Finset.univ.filter fun m ↦ rankLt w j m) ⊆
      Finset.univ.filter fun m ↦ rankLt w μ m := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    rcases hm with rfl | hm
    · exact hj
    · exact rankLt_trans hj hm
  have hnotmem : j ∉ Finset.univ.filter fun m ↦ rankLt w j m := by
    simp [rankLt_irrefl]
  have hsum : x j + strictlyAboveCount w x j ≤ strictlyAboveCount w x μ := by
    calc x j + strictlyAboveCount w x j
        = ∑ m ∈ insert j (Finset.univ.filter fun m ↦ rankLt w j m), x m := by
          rw [Finset.sum_insert hnotmem, strictlyAboveCount]
      _ ≤ ∑ m ∈ Finset.univ.filter (fun m ↦ rankLt w μ m), x m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
      _ = strictlyAboveCount w x μ := rfl
  simp only [topItems]
  exact Nat.min_eq_left (by omega)

/-- Subtract a natural number from `WithTop ℕ` (leaving `⊤` unchanged). -/
def subWithTop (a : WithTop ℕ) (m : ℕ) : WithTop ℕ :=
  match a with
  | ⊤ => ⊤
  | (b : ℕ) => ((b - m : ℕ) : WithTop ℕ)

theorem subWithTop_top (m : ℕ) : subWithTop ⊤ m = ⊤ := by rfl

theorem subWithTop_coe (b m : ℕ) :
    subWithTop (b : WithTop ℕ) m = ((b - m : ℕ) : WithTop ℕ) := by rfl

theorem subWithTop_some (b m : ℕ) :
    subWithTop (WithTop.some b) m = ((b - m : ℕ) : WithTop ℕ) := by rfl

/-- Residual upper bound vector `d^g` for a guess `g` with ordering `w` (`main.tex:125, 128`).
When `‖g‖₁ = γ > 0`, coordinates with `i ≤_w μ(g)` receive `d i - g i` and coordinates strictly
above `μ(g)` are forced to `0`. When `‖g‖₁ < γ`, `d^g` is identically `0`. -/
noncomputable def residualBound (w : Fin n → ℝ) (d : Fin n → WithTop ℕ) (γ : ℕ)
    (g : Fin n → ℕ) : Fin n → WithTop ℕ := by
  classical
  exact if h : l1NormNat g = γ ∧ 0 < γ then
    let hg : ∃ i, 0 < g i := exists_pos_of_l1NormNat_pos (h.1.symm ▸ h.2)
    fun i ↦ if rankLe w i (minSupp w g hg) then subWithTop (d i) (g i) else (0 : ℕ)
  else
    fun _ ↦ (0 : ℕ)

/-- Residual right-hand side `b^g` for packing (`main.tex:125, 128`): `b - A g` when `‖g‖₁ = γ > 0`
and `0` otherwise. -/
noncomputable def residualRhsPacking (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ) (γ : ℕ)
    (g : Fin n → ℕ) : Fin k → ℝ := by
  classical
  exact if l1NormNat g = γ ∧ 0 < γ then b - A *ᵥ natVecToReal g else 0

/-- Residual right-hand side `b^g` for covering (`main.tex:168`): componentwise `max 0 (b - A g)`
when `‖g‖₁ = γ > 0` and `0` otherwise. -/
noncomputable def residualRhsCovering (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ) (γ : ℕ)
    (g : Fin n → ℕ) : Fin k → ℝ := by
  classical
  exact if l1NormNat g = γ ∧ 0 < γ then
    fun r ↦ max 0 (b r - (A *ᵥ natVecToReal g) r)
  else
    0

theorem residualBound_full_le {w : Fin n → ℝ} {d : Fin n → WithTop ℕ} {γ : ℕ} {g : Fin n → ℕ}
    (hfull : l1NormNat g = γ ∧ 0 < γ)
    {i : Fin n}
    (hle : rankLe w i (minSupp w g (exists_pos_of_l1NormNat_pos (hfull.1.symm ▸ hfull.2)))) :
    residualBound w d γ g i = subWithTop (d i) (g i) := by
  classical
  simp [residualBound, hfull, hle]

theorem residualBound_full_not_le {w : Fin n → ℝ} {d : Fin n → WithTop ℕ} {γ : ℕ} {g : Fin n → ℕ}
    (hfull : l1NormNat g = γ ∧ 0 < γ)
    {i : Fin n}
    (hle : ¬rankLe w i (minSupp w g (exists_pos_of_l1NormNat_pos (hfull.1.symm ▸ hfull.2)))) :
    residualBound w d γ g i = (0 : ℕ) := by
  classical
  simp [residualBound, hfull, hle]

theorem residualBound_not_full (w : Fin n → ℝ) (d : Fin n → WithTop ℕ) {γ : ℕ} {g : Fin n → ℕ}
    (hnot : ¬(l1NormNat g = γ ∧ 0 < γ)) (i : Fin n) :
    residualBound w d γ g i = (0 : ℕ) := by
  classical
  simp [residualBound, hnot]

theorem residualBound_ne_top_of_ne_top (w : Fin n → ℝ) {d : Fin n → WithTop ℕ}
    (hd : ∀ i, d i ≠ ⊤) (γ : ℕ) (g : Fin n → ℕ) (i : Fin n) :
    residualBound w d γ g i ≠ ⊤ := by
  classical
  by_cases hfull : l1NormNat g = γ ∧ 0 < γ
  · by_cases hle :
        rankLe w i (minSupp w g (exists_pos_of_l1NormNat_pos (hfull.1.symm ▸ hfull.2)))
    · rw [residualBound_full_le hfull hle]
      cases hdi : d i with
      | top => exact absurd hdi (hd i)
      | coe m => simp [subWithTop_coe]
    · rw [residualBound_full_not_le hfull hle]
      simp
  · rw [residualBound_not_full w d hfull i]
    simp

theorem residualRhsPacking_full (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ) {γ : ℕ}
    {g : Fin n → ℕ} (hfull : l1NormNat g = γ ∧ 0 < γ) :
    residualRhsPacking A b γ g = b - A *ᵥ natVecToReal g := by
  classical
  simp [residualRhsPacking, hfull]

theorem residualRhsPacking_not_full (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ) {γ : ℕ}
    {g : Fin n → ℕ} (hnot : ¬(l1NormNat g = γ ∧ 0 < γ)) :
    residualRhsPacking A b γ g = 0 := by
  classical
  simp [residualRhsPacking, hnot]

theorem residualRhsCovering_full (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ) {γ : ℕ}
    {g : Fin n → ℕ} (hfull : l1NormNat g = γ ∧ 0 < γ) (r : Fin k) :
    residualRhsCovering A b γ g r = max 0 (b r - (A *ᵥ natVecToReal g) r) := by
  classical
  simp [residualRhsCovering, hfull]

theorem residualRhsCovering_not_full (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ) {γ : ℕ}
    {g : Fin n → ℕ} (hnot : ¬(l1NormNat g = γ ∧ 0 < γ)) :
    residualRhsCovering A b γ g = 0 := by
  classical
  simp [residualRhsCovering, hnot]

theorem residualBound_of_lt (w : Fin n → ℝ) (d : Fin n → WithTop ℕ) {γ : ℕ} {g : Fin n → ℕ}
    (hlt : l1NormNat g < γ) (i : Fin n) :
    residualBound w d γ g i = (0 : ℕ) := by
  classical
  have hne : ¬(l1NormNat g = γ ∧ 0 < γ) := fun h ↦ absurd h.1 (Nat.ne_of_lt hlt)
  simp [residualBound, hne]

theorem residualRhsPacking_of_lt (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ) {γ : ℕ}
    {g : Fin n → ℕ} (hlt : l1NormNat g < γ) :
    residualRhsPacking A b γ g = 0 := by
  classical
  have hne : ¬(l1NormNat g = γ ∧ 0 < γ) := fun h ↦ absurd h.1 (Nat.ne_of_lt hlt)
  simp [residualRhsPacking, hne]

theorem withinUpperBound_add_of_residualBound {w : Fin n → ℝ} {d : Fin n → WithTop ℕ}
    {γ : ℕ} {g : Fin n → ℕ} {x : Fin n → ℝ}
    (hg : NatWithinUpperBound d g) (hx : WithinUpperBound (residualBound w d γ g) x) :
    WithinUpperBound d (natVecToReal g + x) := by
  classical
  rw [withinUpperBound_iff] at hx ⊢
  rw [natWithinUpperBound_iff] at hg
  intro i m hm
  have hgi : g i ≤ m := by
    have := hg i
    rw [hm] at this
    exact WithTop.coe_le_coe.1 this
  simp only [Pi.add_apply, natVecToReal_apply]
  by_cases hfull : l1NormNat g = γ ∧ 0 < γ
  · let hgpos : ∃ j, 0 < g j := exists_pos_of_l1NormNat_pos (hfull.1.symm ▸ hfull.2)
    by_cases hle : rankLe w i (minSupp w g hgpos)
    · have hrb : residualBound w d γ g i = ((m - g i : ℕ) : WithTop ℕ) := by
        simp [residualBound, hfull, hle, subWithTop, hm]
      have hxi : x i ≤ ((m - g i : ℕ) : ℝ) := hx i (m - g i) hrb
      have hcast : ((m - g i : ℕ) : ℝ) = (m : ℝ) - (g i : ℝ) := Nat.cast_sub hgi
      linarith
    · have hrb : residualBound w d γ g i = (0 : ℕ) := by
        simp [residualBound, hfull, hle]
      have hxi : x i ≤ 0 := by simpa using hx i 0 hrb
      have hgm : (g i : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hgi
      linarith
  · have hrb : residualBound w d γ g i = (0 : ℕ) := by
      simp [residualBound, hfull]
    have hxi : x i ≤ 0 := by simpa using hx i 0 hrb
    have hgm : (g i : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hgi
    linarith

/-- Any vector `x` satisfying `0 ≤ x ≤ d^g` when `‖g‖₁ = γ > 0` vanishes strictly above `μ(g)`. -/
theorem eq_zero_of_rankLt_minSupp_of_residualBound {w : Fin n → ℝ} {d : Fin n → WithTop ℕ}
    {γ : ℕ} {g : Fin n → ℕ} {x : Fin n → ℝ}
    (hγ : 0 < γ) (hnorm : l1NormNat g = γ)
    (hnn : ∀ i, 0 ≤ x i) (hub : WithinUpperBound (residualBound w d γ g) x)
    (hg : ∃ i, 0 < g i) {i : Fin n} (hi : rankLt w (minSupp w g hg) i) :
    x i = 0 := by
  classical
  have hnotle : ¬rankLe w i (minSupp w g hg) := not_rankLe_iff_rankLt.2 hi
  have hrb : residualBound w d γ g i = (0 : ℕ) := by
    simp [residualBound, hnorm, hγ, hnotle]
  have hle : x i ≤ 0 := by simpa using (withinUpperBound_iff.1 hub) i 0 hrb
  exact le_antisymm hle (hnn i)

/-- Every coordinate `i ∈ fracCoords x` of a point `x ∈ [0, d^g]` with `‖g‖₁ = γ > 0` satisfies
`w i ≤ w (μ(g))`. -/
theorem w_le_w_minSupp_of_mem_fracCoords {w : Fin n → ℝ} {d : Fin n → WithTop ℕ}
    {γ : ℕ} {g : Fin n → ℕ} {x : Fin n → ℝ}
    (hγ : 0 < γ) (hnorm : l1NormNat g = γ)
    (hnn : ∀ i, 0 ≤ x i) (hub : WithinUpperBound (residualBound w d γ g) x)
    (hg : ∃ i, 0 < g i) {i : Fin n} (hi : i ∈ fracCoords x) :
    w i ≤ w (minSupp w g hg) := by
  by_contra hgt
  push Not at hgt
  have hlt : rankLt w (minSupp w g hg) i := Or.inl hgt
  have hx0 : x i = 0 :=
    eq_zero_of_rankLt_minSupp_of_residualBound hγ hnorm hnn hub hg hlt
  rw [mem_fracCoords_iff] at hi
  exact hi ⟨0, by simpa using hx0⟩

/-- If `x` is a feasible integral packing solution and `g = topItems w γ x` (`γ > 0`), then `x - g`
is feasible for the residual packing LP `(A, b^g, d^g)`. -/
theorem sub_topItems_mem_residualPackingLP {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} (w : Fin n → ℝ) {γ : ℕ} (hγ : 0 < γ) {x : Fin n → ℕ}
    (hx : natVecToReal x ∈ PackingIP A b d) :
    natVecToReal x - natVecToReal (topItems w γ x) ∈
      PackingLP A (residualRhsPacking A b γ (topItems w γ x))
        (residualBound w d γ (topItems w γ x)) := by
  classical
  have hxLP := mem_packingLP_iff.1 (mem_packingIP_iff.1 hx).2
  set g := topItems w γ x
  have hgle : ∀ i, g i ≤ x i := topItems_le w γ x
  have hnn : ∀ i, 0 ≤ (natVecToReal x - natVecToReal g) i := fun i ↦ by
    simp only [Pi.sub_apply, natVecToReal_apply, sub_nonneg]
    exact Nat.cast_le.2 (hgle i)
  rw [mem_packingLP_iff]
  by_cases hfull : l1NormNat g = γ ∧ 0 < γ
  · let hgpos : ∃ i, 0 < g i := exists_pos_of_l1NormNat_pos (hfull.1.symm ▸ hfull.2)
    refine ⟨hnn, withinUpperBound_iff.2 fun i m hm ↦ ?_, ?_⟩
    · simp only [Pi.sub_apply, natVecToReal_apply]
      by_cases hle : rankLe w i (minSupp w g hgpos)
      · rw [residualBound_full_le hfull hle] at hm
        cases hdi : d i with
        | top => simp [hdi, subWithTop_top] at hm
        | coe u =>
          rw [hdi] at hm
          have hmu : u - g i = m := WithTop.coe_injective hm
          have hxi : (x i : ℝ) ≤ (u : ℝ) := by
            simpa [natVecToReal_apply] using (withinUpperBound_iff.1 hxLP.2.1) i u hdi
          have hgi_le : g i ≤ u := by
            have : (g i : ℝ) ≤ (u : ℝ) := le_trans (Nat.cast_le.2 (hgle i)) hxi
            exact_mod_cast this
          have hcast : (m : ℝ) = (u : ℝ) - (g i : ℝ) := by rw [← hmu, Nat.cast_sub hgi_le]
          linarith
      · rw [residualBound_full_not_le hfull hle] at hm
        have hm0 : 0 = m := WithTop.coe_injective hm
        have hlt : rankLt w (minSupp w g hgpos) i := not_rankLe_iff_rankLt.1 hle
        have hgx : g i = x i := topItems_eq_of_rankLt_minSupp w hgpos hlt
        simp [← hm0, hgx]
    · rw [residualRhsPacking_full A b hfull, mulVec_sub]
      intro r
      simp only [Pi.sub_apply, sub_le_sub_iff_right]
      exact hxLP.2.2 r
  · have hlt : l1NormNat x < γ := by
      have hnorm : l1NormNat g = min γ (l1NormNat x) := l1NormNat_topItems w γ x
      omega
    have hgx : g = x := topItems_eq_self_of_l1NormNat_le w (le_of_lt hlt)
    refine ⟨fun i ↦ by simp [hgx], withinUpperBound_iff.2 fun i m hm ↦ ?_, fun r ↦ ?_⟩
    · simp only [hgx, sub_self, Pi.zero_apply]
      exact Nat.cast_nonneg m
    · rw [residualRhsPacking_not_full A b hfull, hgx]
      simp

/-- If `x` is a feasible integral covering solution and `g = topItems w γ x` (`γ > 0`), then
`x - g` is feasible for the residual covering LP `(A, b^g, d^g)`. -/
theorem sub_topItems_mem_residualCoveringLP {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} (hA : ∀ r i, 0 ≤ A r i) (w : Fin n → ℝ) {γ : ℕ} (hγ : 0 < γ)
    {x : Fin n → ℕ} (hx : natVecToReal x ∈ CoveringIP A b d) :
    natVecToReal x - natVecToReal (topItems w γ x) ∈
      CoveringLP A (residualRhsCovering A b γ (topItems w γ x))
        (residualBound w d γ (topItems w γ x)) := by
  classical
  have hxLP := mem_coveringLP_iff.1 (mem_coveringIP_iff.1 hx).2
  set g := topItems w γ x
  have hgle : ∀ i, g i ≤ x i := topItems_le w γ x
  have hnn : ∀ i, 0 ≤ (natVecToReal x - natVecToReal g) i := fun i ↦ by
    simp only [Pi.sub_apply, natVecToReal_apply, sub_nonneg]
    exact Nat.cast_le.2 (hgle i)
  rw [mem_coveringLP_iff]
  by_cases hfull : l1NormNat g = γ ∧ 0 < γ
  · let hgpos : ∃ i, 0 < g i := exists_pos_of_l1NormNat_pos (hfull.1.symm ▸ hfull.2)
    refine ⟨hnn, withinUpperBound_iff.2 fun i m hm ↦ ?_, ?_⟩
    · simp only [Pi.sub_apply, natVecToReal_apply]
      by_cases hle : rankLe w i (minSupp w g hgpos)
      · rw [residualBound_full_le hfull hle] at hm
        cases hdi : d i with
        | top => simp [hdi, subWithTop_top] at hm
        | coe u =>
          rw [hdi] at hm
          have hmu : u - g i = m := WithTop.coe_injective hm
          have hxi : (x i : ℝ) ≤ (u : ℝ) := by
            simpa [natVecToReal_apply] using (withinUpperBound_iff.1 hxLP.2.1) i u hdi
          have hgi_le : g i ≤ u := by
            have : (g i : ℝ) ≤ (u : ℝ) := le_trans (Nat.cast_le.2 (hgle i)) hxi
            exact_mod_cast this
          have hcast : (m : ℝ) = (u : ℝ) - (g i : ℝ) := by rw [← hmu, Nat.cast_sub hgi_le]
          linarith
      · rw [residualBound_full_not_le hfull hle] at hm
        have hm0 : 0 = m := WithTop.coe_injective hm
        have hlt : rankLt w (minSupp w g hgpos) i := not_rankLe_iff_rankLt.1 hle
        have hgx : g i = x i := topItems_eq_of_rankLt_minSupp w hgpos hlt
        simp [← hm0, hgx]
    · intro r
      rw [residualRhsCovering_full A b hfull r, max_le_iff]
      refine ⟨?_, ?_⟩
      · have h0 := mulVec_mono_of_nonneg hA (show (0 : Fin n → ℝ) ≤ natVecToReal x - natVecToReal g
          from hnn) r
        simpa using h0
      · rw [mulVec_sub]
        simp only [Pi.sub_apply, sub_le_sub_iff_right]
        exact hxLP.2.2 r
  · have hlt : l1NormNat x < γ := by
      have hnorm : l1NormNat g = min γ (l1NormNat x) := l1NormNat_topItems w γ x
      omega
    have hgx : g = x := topItems_eq_self_of_l1NormNat_le w (le_of_lt hlt)
    refine ⟨fun i ↦ by simp [hgx], withinUpperBound_iff.2 fun i m hm ↦ ?_, fun r ↦ ?_⟩
    · simp only [hgx, sub_self, Pi.zero_apply]
      exact Nat.cast_nonneg m
    · rw [residualRhsCovering_not_full A b hfull, hgx]
      simp

/-- Rounding down an extreme point `x*` of the residual packing LP for a feasible guess `g`
(`‖g‖₁ ≤ γ`, `γ > 0`) yields a feasible integral packing solution `g + ⌊x*⌋` satisfying
`c ⬝ᵥ (g + ⌊x*⌋) ≥ (1 - k / γ) * c ⬝ᵥ (g + x*)`. This core step powers both Corollary 5
(`cor:knapoptround`) and Theorem 1 (`theorem:maint`). -/
theorem residual_packing_extremePoint_round {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {γ : ℕ} {g : Fin n → ℕ} {xStar : Fin n → ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hc : ∀ i, 0 ≤ c i) (hγ : 0 < γ)
    (hg_ub : NatWithinUpperBound d g) (hg_feas : A *ᵥ natVecToReal g ≤ b)
    (hg_norm : l1NormNat g ≤ γ)
    (hxStar : xStar ∈ (PackingLP A (residualRhsPacking A b γ g)
      (residualBound c d γ g)).extremePoints ℝ) :
    natVecToReal g + floorVec xStar ∈ PackingIP A b d ∧
      (1 - (k : ℝ) / (γ : ℝ)) * (c ⬝ᵥ (natVecToReal g + xStar)) ≤
        c ⬝ᵥ (natVecToReal g + floorVec xStar) := by
  have hxMem := mem_packingLP_iff.1 (extremePoints_subset hxStar)
  have hfeas : natVecToReal g + floorVec xStar ∈ PackingIP A b d := by
    rw [mem_packingIP_iff, mem_packingLP_iff]
    refine ⟨isIntegralVec_iff.2 fun i ↦ ⟨(g i : ℤ) + ⌊xStar i⌋, by
        simp [natVecToReal_apply, floorVec_apply]⟩,
      fun i ↦ add_nonneg (natVecToReal_nonneg g i) (floorVec_nonneg hxMem.1 i),
      withinUpperBound_add_of_residualBound hg_ub (withinUpperBound_floorVec hxMem.2.1), ?_⟩
    rw [mulVec_add]
    by_cases hfull : l1NormNat g = γ
    · have hAx : A *ᵥ floorVec xStar ≤ b - A *ᵥ natVecToReal g := by
        have h1 := mulVec_mono_of_nonneg hA (floorVec_le xStar)
        have h2 := hxMem.2.2
        simp only [residualRhsPacking, hfull, hγ, and_self, ↓reduceIte] at h2
        exact le_trans h1 h2
      intro r
      have := hAx r
      simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
      linarith
    · have hlt : l1NormNat g < γ := lt_of_le_of_ne hg_norm hfull
      have hx0 : xStar = 0 := by
        ext i
        have hle : xStar i ≤ 0 := by
          simpa using (withinUpperBound_iff.1 hxMem.2.1) i 0 (residualBound_of_lt c d hlt i)
        exact le_antisymm hle (hxMem.1 i)
      have hfl0 : floorVec xStar = 0 := by rw [hx0, floorVec_zero]
      simpa [hfl0] using hg_feas
  refine ⟨hfeas, ?_⟩
  by_cases hfull : l1NormNat g = γ
  · have hgpos : ∃ i, 0 < g i := exists_pos_of_l1NormNat_pos (hfull.symm ▸ hγ)
    have hcard : ((fracCoords xStar).card : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.2 (lemma_knapstruct_packing hxStar)
    have hM : ∀ i ∈ fracCoords xStar, c i ≤ c (minSupp c g hgpos) :=
      fun i hi ↦ w_le_w_minSupp_of_mem_fracCoords hγ hfull hxMem.1 hxMem.2.1 hgpos hi
    have hround := dotProduct_sub_le_dotProduct_floorVec hc hM
    have havg : (γ : ℝ) * c (minSupp c g hgpos) ≤ c ⬝ᵥ natVecToReal g := by
      have := mul_w_minSupp_le_dotProduct c g hgpos
      rwa [hfull] at this
    have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.2 hγ
    have hcmin_le : c (minSupp c g hgpos) ≤ (c ⬝ᵥ natVecToReal g) / (γ : ℝ) := by
      rw [le_div_iff₀ hγpos, mul_comm]
      exact havg
    have hcg_le : c ⬝ᵥ natVecToReal g ≤ c ⬝ᵥ (natVecToReal g + xStar) := by
      rw [dotProduct_add]
      have hxnn : 0 ≤ c ⬝ᵥ xStar :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hxMem.1 i)
      linarith
    have hcmin_nn : 0 ≤ c (minSupp c g hgpos) := hc _
    have hloss : ((fracCoords xStar).card : ℝ) * c (minSupp c g hgpos) ≤
        ((k : ℝ) / (γ : ℝ)) * (c ⬝ᵥ (natVecToReal g + xStar)) := by
      calc ((fracCoords xStar).card : ℝ) * c (minSupp c g hgpos)
          ≤ (k : ℝ) * c (minSupp c g hgpos) := mul_le_mul_of_nonneg_right hcard hcmin_nn
        _ ≤ (k : ℝ) * ((c ⬝ᵥ natVecToReal g) / (γ : ℝ)) :=
            mul_le_mul_of_nonneg_left hcmin_le (Nat.cast_nonneg k)
        _ = ((k : ℝ) / (γ : ℝ)) * (c ⬝ᵥ natVecToReal g) := by ring
        _ ≤ ((k : ℝ) / (γ : ℝ)) * (c ⬝ᵥ (natVecToReal g + xStar)) :=
            mul_le_mul_of_nonneg_left hcg_le (div_nonneg (Nat.cast_nonneg k) hγpos.le)
    rw [dotProduct_add] at hloss
    rw [dotProduct_add, dotProduct_add]
    linarith
  · have hlt : l1NormNat g < γ := lt_of_le_of_ne hg_norm hfull
    have hx0 : xStar = 0 := by
      ext i
      have hle : xStar i ≤ 0 := by
        simpa using (withinUpperBound_iff.1 hxMem.2.1) i 0 (residualBound_of_lt c d hlt i)
      exact le_antisymm hle (hxMem.1 i)
    have hcg_nn : 0 ≤ c ⬝ᵥ natVecToReal g :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (natVecToReal_nonneg g i)
    have hratio_nn : 0 ≤ (k : ℝ) / (γ : ℝ) :=
      div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg γ)
    rw [hx0, floorVec_zero, add_zero]
    nlinarith

/-- Rounding up an extreme point `x*` of the residual covering LP for an admissible guess `g`
(`‖g‖₁ ≤ γ`, `γ > 0`, and `A g ≥ b` when `‖g‖₁ < γ`) yields a feasible integral covering solution
`g + ⌈x*⌉` satisfying `c ⬝ᵥ (g + ⌈x*⌉) ≤ (1 + k / γ) * c ⬝ᵥ (g + x*)`. -/
theorem residual_covering_extremePoint_round {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {γ : ℕ} {g : Fin n → ℕ} {xStar : Fin n → ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hc : ∀ i, 0 ≤ c i) (hγ : 0 < γ)
    (hg_ub : NatWithinUpperBound d g)
    (hg_small : l1NormNat g < γ → b ≤ A *ᵥ natVecToReal g)
    (hg_norm : l1NormNat g ≤ γ)
    (hxStar : xStar ∈ (CoveringLP A (residualRhsCovering A b γ g)
      (residualBound c d γ g)).extremePoints ℝ) :
    natVecToReal g + ceilVec xStar ∈ CoveringIP A b d ∧
      c ⬝ᵥ (natVecToReal g + ceilVec xStar) ≤
        (1 + (k : ℝ) / (γ : ℝ)) * (c ⬝ᵥ (natVecToReal g + xStar)) := by
  have hxMem := mem_coveringLP_iff.1 (extremePoints_subset hxStar)
  have hfeas : natVecToReal g + ceilVec xStar ∈ CoveringIP A b d := by
    rw [mem_coveringIP_iff, mem_coveringLP_iff]
    refine ⟨isIntegralVec_iff.2 fun i ↦ ⟨(g i : ℤ) + ⌈xStar i⌉, by
        simp [natVecToReal_apply, ceilVec_apply]⟩,
      fun i ↦ add_nonneg (natVecToReal_nonneg g i) (ceilVec_nonneg hxMem.1 i),
      withinUpperBound_add_of_residualBound hg_ub (withinUpperBound_ceilVec hxMem.2.1), ?_⟩
    rw [mulVec_add]
    by_cases hfull : l1NormNat g = γ
    · have h1 := mulVec_mono_of_nonneg hA (le_ceilVec xStar)
      have h2 := hxMem.2.2
      simp only [residualRhsCovering, hfull, hγ, and_self, ↓reduceIte] at h2
      intro r
      have hr := le_trans (h2 r) (h1 r)
      have hmax : b r - (A *ᵥ natVecToReal g) r ≤ (A *ᵥ ceilVec xStar) r :=
        le_trans (le_max_right _ _) hr
      simp only [Pi.add_apply]
      linarith
    · have hlt : l1NormNat g < γ := lt_of_le_of_ne hg_norm hfull
      have hx0 : xStar = 0 := by
        ext i
        have hle : xStar i ≤ 0 := by
          simpa using (withinUpperBound_iff.1 hxMem.2.1) i 0 (residualBound_of_lt c d hlt i)
        exact le_antisymm hle (hxMem.1 i)
      have hcl0 : ceilVec xStar = 0 := by rw [hx0, ceilVec_zero]
      simpa [hcl0] using hg_small hlt
  refine ⟨hfeas, ?_⟩
  by_cases hfull : l1NormNat g = γ
  · have hgpos : ∃ i, 0 < g i := exists_pos_of_l1NormNat_pos (hfull.symm ▸ hγ)
    have hcard : ((fracCoords xStar).card : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.2 (lemma_knapstruct_covering hxStar)
    have hM : ∀ i ∈ fracCoords xStar, c i ≤ c (minSupp c g hgpos) :=
      fun i hi ↦ w_le_w_minSupp_of_mem_fracCoords hγ hfull hxMem.1 hxMem.2.1 hgpos hi
    have hround := dotProduct_ceilVec_le_dotProduct_add hc hM
    have havg : (γ : ℝ) * c (minSupp c g hgpos) ≤ c ⬝ᵥ natVecToReal g := by
      have := mul_w_minSupp_le_dotProduct c g hgpos
      rwa [hfull] at this
    have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.2 hγ
    have hcmin_le : c (minSupp c g hgpos) ≤ (c ⬝ᵥ natVecToReal g) / (γ : ℝ) := by
      rw [le_div_iff₀ hγpos, mul_comm]
      exact havg
    have hcg_le : c ⬝ᵥ natVecToReal g ≤ c ⬝ᵥ (natVecToReal g + xStar) := by
      rw [dotProduct_add]
      have hxnn : 0 ≤ c ⬝ᵥ xStar :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hxMem.1 i)
      linarith
    have hcmin_nn : 0 ≤ c (minSupp c g hgpos) := hc _
    have hloss : ((fracCoords xStar).card : ℝ) * c (minSupp c g hgpos) ≤
        ((k : ℝ) / (γ : ℝ)) * (c ⬝ᵥ (natVecToReal g + xStar)) := by
      calc ((fracCoords xStar).card : ℝ) * c (minSupp c g hgpos)
          ≤ (k : ℝ) * c (minSupp c g hgpos) := mul_le_mul_of_nonneg_right hcard hcmin_nn
        _ ≤ (k : ℝ) * ((c ⬝ᵥ natVecToReal g) / (γ : ℝ)) :=
            mul_le_mul_of_nonneg_left hcmin_le (Nat.cast_nonneg k)
        _ = ((k : ℝ) / (γ : ℝ)) * (c ⬝ᵥ natVecToReal g) := by ring
        _ ≤ ((k : ℝ) / (γ : ℝ)) * (c ⬝ᵥ (natVecToReal g + xStar)) :=
            mul_le_mul_of_nonneg_left hcg_le (div_nonneg (Nat.cast_nonneg k) hγpos.le)
    rw [dotProduct_add] at hloss
    rw [dotProduct_add, dotProduct_add]
    linarith
  · have hlt : l1NormNat g < γ := lt_of_le_of_ne hg_norm hfull
    have hx0 : xStar = 0 := by
      ext i
      have hle : xStar i ≤ 0 := by
        simpa using (withinUpperBound_iff.1 hxMem.2.1) i 0 (residualBound_of_lt c d hlt i)
      exact le_antisymm hle (hxMem.1 i)
    have hcg_nn : 0 ≤ c ⬝ᵥ natVecToReal g :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (natVecToReal_nonneg g i)
    have hratio_nn : 0 ≤ (k : ℝ) / (γ : ℝ) :=
      div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg γ)
    rw [hx0, ceilVec_zero, add_zero]
    nlinarith

/-- **Corollary (`cor:knapoptround`, `main.tex:129-132`)**:
Let `xOpt` be an (optimal) integral knapsack solution for `(A, b, c, d)` with nonnegative `A, c`,
let `g = topItems c γ xOpt` be the `γ` most profitable items in `xOpt` (`γ > 0`), and let `xStar`
be an optimal extreme point solution to the residual LP $\mathcal{K}(A, b^g, c, d^g)$. Then
`g + ⌊xStar⌋` is a feasible integral knapsack solution with objective value at least
`(1 - k / γ) * (c ⬝ᵥ xOpt)`. (Requires neither pre-sorting `Monotone c` nor optimality of `xOpt`;
when `Monotone c`, `rankLe c` coincides with the standard index order `≤` on `Fin n` by
`rankLe_iff_le_of_monotone`.) -/
theorem cor_knapoptround {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ} {γ : ℕ}
    {xOpt : Fin n → ℕ} {xStar : Fin n → ℝ}
    (hA : ∀ r i, 0 ≤ A r i) (hc : ∀ i, 0 ≤ c i) (hγ : 0 < γ)
    (hxOpt : natVecToReal xOpt ∈ PackingIP A b d)
    (hxStar_ext : xStar ∈ (PackingLP A (residualRhsPacking A b γ (topItems c γ xOpt))
      (residualBound c d γ (topItems c γ xOpt))).extremePoints ℝ)
    (hxStar_opt : ∀ y ∈ PackingLP A (residualRhsPacking A b γ (topItems c γ xOpt))
      (residualBound c d γ (topItems c γ xOpt)), c ⬝ᵥ y ≤ c ⬝ᵥ xStar) :
    natVecToReal (topItems c γ xOpt) + floorVec xStar ∈ PackingIP A b d ∧
      (1 - (k : ℝ) / (γ : ℝ)) * (c ⬝ᵥ natVecToReal xOpt) ≤
        c ⬝ᵥ (natVecToReal (topItems c γ xOpt) + floorVec xStar) := by
  have hxOptLP := mem_packingLP_iff.1 (mem_packingIP_iff.1 hxOpt).2
  set g := topItems c γ xOpt
  have hgle : ∀ i, g i ≤ xOpt i := topItems_le c γ xOpt
  have hgle_real : natVecToReal g ≤ natVecToReal xOpt := natVecToReal_mono hgle
  have hg_ub : NatWithinUpperBound d g := by
    rw [natWithinUpperBound_iff_withinUpperBound, withinUpperBound_iff]
    intro i m hm
    exact le_trans (hgle_real i) ((withinUpperBound_iff.1 hxOptLP.2.1) i m hm)
  have hg_feas : A *ᵥ natVecToReal g ≤ b :=
    le_trans (mulVec_mono_of_nonneg hA hgle_real) hxOptLP.2.2
  have hg_norm : l1NormNat g ≤ γ := by
    rw [l1NormNat_topItems]
    exact Nat.min_le_left _ _
  have hsub_mem := sub_topItems_mem_residualPackingLP c hγ hxOpt
  have hopt_ge : c ⬝ᵥ (natVecToReal xOpt - natVecToReal g) ≤ c ⬝ᵥ xStar :=
    hxStar_opt _ hsub_mem
  have hval_ge : c ⬝ᵥ natVecToReal xOpt ≤ c ⬝ᵥ (natVecToReal g + xStar) := by
    rw [dotProduct_sub] at hopt_ge
    rw [dotProduct_add]
    linarith
  obtain ⟨hfeas, hgap⟩ :=
    residual_packing_extremePoint_round hA hc hγ hg_ub hg_feas hg_norm hxStar_ext
  refine ⟨hfeas, ?_⟩
  by_cases h1 : (k : ℝ) ≤ (γ : ℝ)
  · have hfac : 0 ≤ 1 - (k : ℝ) / (γ : ℝ) := by
      have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.2 hγ
      rw [sub_nonneg, div_le_one hγpos]
      exact h1
    exact le_trans (mul_le_mul_of_nonneg_left hval_ge hfac) hgap
  · push Not at h1
    have hγpos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.2 hγ
    have hfac : 1 - (k : ℝ) / (γ : ℝ) ≤ 0 := by
      rw [sub_nonpos, one_le_div hγpos]
      exact le_of_lt h1
    have hxOpt_nn : 0 ≤ c ⬝ᵥ natVecToReal xOpt :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (natVecToReal_nonneg xOpt i)
    have hlhs : (1 - (k : ℝ) / (γ : ℝ)) * (c ⬝ᵥ natVecToReal xOpt) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hfac hxOpt_nn
    have hfeasLP := mem_packingLP_iff.1 (mem_packingIP_iff.1 hfeas).2
    have hrhs : 0 ≤ c ⬝ᵥ (natVecToReal g + floorVec xStar) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (hfeasLP.1 i)
    linarith

end FilteringAndResidual

end Papers.arxiv_1005_3324
