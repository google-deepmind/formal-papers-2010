module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. A. De Loera, C. Hillar, P. N. Malkin, M.
   Omar, "Recognizing Graph Theoretic Properties with Polynomial Ideals", arXiv:1002.4435,
   https://arxiv.org/abs/1002.4435. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.ThetaBody
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.RingTheory.MvPolynomial.ToricIdeal.Basic

import PaperLib.Algebra.Order.RealNullstellensatz
import PaperLib.RingTheory.Nullstellensatz.ZeroDimensional
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Permutation Matrix Configurations, Exactness & Alternating Group Variety (Section 4.2, Part 1)

This module sets up the permutation-matrix toric configuration framework and formalizes the
alternating group variety equations in Section 4 of J. A. De Loera, C. Hillar, P. N. Malkin, and
M. Omar, *"Recognizing Graph Theoretic Properties with Polynomial Ideals"* (`arXiv:1002.4435v3`):

1. **Permutation toric ideals & exactness (`ejc.tex:973-982`)**:
   - `permConfigOn` / `permConfig`, `permGroupPointSetOn` / `permGroupPointSet`,
     `permGroupToricIdealOn` / `permGroupToricIdeal`, `IsExactPermGroupOn` / `IsExactPermGroup`,
     `isExactPermGroupOn_iff_isThetaExact`, `vanishingIdeal_permGroupPointSetOn_isReal`,
     `zeroLocus_vanishingIdeal_permGroupPointSetOn`,
     `isExactPermGroupOn_iff_isThetaExact_vanishingIdeal`, and `IsExactPermGroupOn.map_permCongr`.
2. **Alternating group variety & non-graph-automorphism (`ejc.tex:958-968`)**:
   - `alternatingPermIdeal`, `zeroLocus_alternatingPermIdeal_eq`,
     `zeroLocus_alternatingPermIdeal_equiv`,
     `zeroLocus_alternatingPermIdeal_subset_extremePoints_doublyStochastic`,
     `alternatingPermIdeal_isReal`, and `isExact_alternatingGroup_iff_isThetaExact`.
   - `not_exists_graphAut_eq_alternatingGroup`: for `n ≥ 2`, `alternatingGroup (Fin n)` is never
     the automorphism group of a simple graph on `Fin n`.

All declarations live in `namespace Papers.arxiv_1002_4435` and depend only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

- Source paper (`arXiv:1002.4435v3`, Section 4, lines 956–982): alternating group variety and
  permutation subgroup toric configurations.
-/

public section

namespace Papers.arxiv_1002_4435

open MvPolynomial

/-! ### 1. Permutation Matrix Configurations, Toric Ideals, and Exactness -/

section PermConfigurations

/-- The `{0, 1}` exponent vector of a permutation `σ : Equiv.Perm α` regarded as a matrix over `ℕ`
with `1` at `(i, σ i)` for each `i : α`. -/
noncomputable def permConfigOn {α : Type*} [Fintype α] (σ : Equiv.Perm α) : (α × α) →₀ ℕ :=
  ∑ i : α, Finsupp.single (i, σ i) 1

/-- Definitional unfolding of `permConfigOn`. -/
lemma permConfigOn_def {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    permConfigOn σ = ∑ i : α, Finsupp.single (i, σ i) 1 := by
  delta permConfigOn; rfl

/-- Entrywise evaluation of `permConfigOn σ` at `(i, j)`. -/
@[simp]
theorem permConfigOn_apply {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (i j : α) :
    permConfigOn σ (i, j) = if σ i = j then 1 else 0 := by
  classical
  rw [permConfigOn_def, Finset.sum_apply']
  have hterm : ∀ k : α,
      Finsupp.single (k, σ k) (1 : ℕ) (i, j) =
        if k = i then (if σ i = j then 1 else 0) else 0 := fun k ↦ by
    by_cases hki : k = i
    · subst hki
      by_cases hσ : σ k = j <;> simp [hσ]
    · simp [Prod.mk.injEq, hki]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp

/-- Casting `permConfigOn σ (i, j)` to `ℝ` equals `σ.permMatrix ℝ i j`. -/
theorem cast_permConfigOn_eq_permMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (i j : α) :
    ((permConfigOn σ (i, j) : ℕ) : ℝ) = σ.permMatrix ℝ i j := by
  simp only [permConfigOn_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  split_ifs <;> simp

/-- `permConfigOn` is injective on `Equiv.Perm α`. -/
theorem permConfigOn_injective {α : Type*} [Fintype α] :
    Function.Injective (permConfigOn (α := α)) := by
  classical
  intro σ τ h
  ext i
  have hi := congrArg (fun f : (α × α) →₀ ℕ ↦ f (i, σ i)) h
  simp only [permConfigOn_apply, ↓reduceIte] at hi
  by_contra hne
  have hne' : τ i ≠ σ i := fun heq ↦ hne heq.symm
  simp [hne'] at hi

/-- The coordinate sum of `permConfigOn σ` equals `Fintype.card α`. -/
@[simp]
theorem permConfigOn_sum {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    ∑ p : α × α, permConfigOn σ p = Fintype.card α := by
  classical
  rw [Fintype.sum_prod_type]
  have hrow : ∀ i : α, ∑ j : α, permConfigOn σ (i, j) = 1 := fun i ↦ by
    simp only [permConfigOn_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp

/-- Shifting a permutation by `τ⁻¹` on the left shifts column coordinates of `permConfigOn`
by `τ`. -/
@[simp]
theorem permConfigOn_inv_mul_apply {α : Type*} [Fintype α] (τ σ : Equiv.Perm α) (i j : α) :
    permConfigOn (τ⁻¹ * σ) (i, j) = permConfigOn σ (i, τ j) := by
  classical
  simp only [permConfigOn_apply, Equiv.Perm.mul_apply]
  change (if τ.symm (σ i) = j then 1 else 0) = if σ i = τ j then 1 else 0
  rw [Equiv.symm_apply_eq]

/-- Left multiplication by `τ` transports `(i, j)` to `(i, τ j)` in `permConfigOn`. -/
@[simp]
theorem permConfigOn_mul_apply_right {α : Type*} [Fintype α] (τ σ : Equiv.Perm α) (i j : α) :
    permConfigOn (τ * σ) (i, τ j) = permConfigOn σ (i, j) := by
  classical
  simp only [permConfigOn_apply, Equiv.Perm.mul_apply, τ.apply_eq_iff_eq]

/-- Specialization of `permConfigOn` to `Fin n`. -/
noncomputable def permConfig (n : ℕ) (σ : Equiv.Perm (Fin n)) : (Fin n × Fin n) →₀ ℕ :=
  permConfigOn σ

/-- Definitional unfolding of `permConfig`. -/
lemma permConfig_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permConfig n σ = permConfigOn σ := by
  delta permConfig; rfl

/-- Entrywise evaluation of `permConfig n σ`. -/
@[simp]
theorem permConfig_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permConfig n σ (i, j) = if σ i = j then 1 else 0 := by
  rw [permConfig_def, permConfigOn_apply]

/-- The real permutation matrix configuration `Set.range` associated to `A ≤ Equiv.Perm α`. -/
noncomputable def permGroupPointSetOn {α : Type*} [Fintype α] (A : Subgroup (Equiv.Perm α)) :
    Set ((α × α) → ℝ) :=
  Set.range fun σ : A ↦ fun p : α × α ↦ ((permConfigOn σ.1 p : ℕ) : ℝ)

/-- Definitional unfolding of `permGroupPointSetOn`. -/
lemma permGroupPointSetOn_def {α : Type*} [Fintype α] (A : Subgroup (Equiv.Perm α)) :
    permGroupPointSetOn A =
      Set.range fun σ : A ↦ fun p : α × α ↦ ((permConfigOn σ.1 p : ℕ) : ℝ) := by
  delta permGroupPointSetOn; rfl

/-- The real point set of permutation matrices in `A ≤ Equiv.Perm (Fin n)`. -/
noncomputable def permGroupPointSet (n : ℕ) (A : Subgroup (Equiv.Perm (Fin n))) :
    Set ((Fin n × Fin n) → ℝ) :=
  permGroupPointSetOn A

/-- Definitional unfolding of `permGroupPointSet`. -/
lemma permGroupPointSet_def (n : ℕ) (A : Subgroup (Equiv.Perm (Fin n))) :
    permGroupPointSet n A = permGroupPointSetOn A := by
  delta permGroupPointSet; rfl

/-- The complex toric ideal `I_A ⊆ ℂ[x_σ : σ ∈ A]` attached to the permutation matrices in `A`. -/
noncomputable def permGroupToricIdealOn {α : Type*} [Fintype α]
    (A : Subgroup (Equiv.Perm α)) : Ideal (MvPolynomial A ℂ) :=
  TauCeti.toricIdeal ℂ (fun σ : A ↦ permConfigOn σ.1)

/-- Definitional unfolding of `permGroupToricIdealOn`. -/
lemma permGroupToricIdealOn_def {α : Type*} [Fintype α] (A : Subgroup (Equiv.Perm α)) :
    permGroupToricIdealOn A = TauCeti.toricIdeal ℂ (fun σ : A ↦ permConfigOn σ.1) := by
  delta permGroupToricIdealOn; rfl

/-- The complex toric ideal `I_A ⊆ ℂ[x_σ : σ ∈ A]` for `A ≤ Equiv.Perm (Fin n)`. -/
noncomputable def permGroupToricIdeal (n : ℕ) (A : Subgroup (Equiv.Perm (Fin n))) :
    Ideal (MvPolynomial A ℂ) :=
  permGroupToricIdealOn A

/-- Definitional unfolding of `permGroupToricIdeal`. -/
lemma permGroupToricIdeal_def (n : ℕ) (A : Subgroup (Equiv.Perm (Fin n))) :
    permGroupToricIdeal n A = permGroupToricIdealOn A := by
  delta permGroupToricIdeal; rfl

/-- Exactness (`TH_1`-exactness / 2-levelness) of a permutation subgroup `A ≤ Equiv.Perm α`. -/
def IsExactPermGroupOn {α : Type*} [Fintype α] (A : Subgroup (Equiv.Perm α)) : Prop :=
  Optimization.SumOfSquares.IsTwoLevel (permGroupPointSetOn A)

/-- Definitional unfolding of `IsExactPermGroupOn`. -/
lemma isExactPermGroupOn_def {α : Type*} [Fintype α] (A : Subgroup (Equiv.Perm α)) :
    IsExactPermGroupOn A = Optimization.SumOfSquares.IsTwoLevel (permGroupPointSetOn A) := by
  delta IsExactPermGroupOn; rfl

/-- Exactness of a permutation subgroup `A ≤ Equiv.Perm (Fin n)`. -/
def IsExactPermGroup {n : ℕ} (A : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  IsExactPermGroupOn A

/-- Definitional unfolding of `IsExactPermGroup`. -/
lemma isExactPermGroup_def {n : ℕ} (A : Subgroup (Equiv.Perm (Fin n))) :
    IsExactPermGroup A = IsExactPermGroupOn A := by
  delta IsExactPermGroup; rfl

/-- Link between `IsExactPermGroupOn A` and `Optimization.SumOfSquares.IsThetaExact 1 I` for any
real polynomial ideal `I` cutting out `permGroupPointSetOn A`. -/
theorem isExactPermGroupOn_iff_isThetaExact {α : Type*} [Fintype α]
    (A : Subgroup (Equiv.Perm α)) {I : Ideal (MvPolynomial (α × α) ℝ)} (hI : I.IsReal)
    (hV : MvPolynomial.zeroLocus ℝ I = permGroupPointSetOn A) :
    IsExactPermGroupOn A ↔ Optimization.SumOfSquares.IsThetaExact 1 I := by
  have hfin : (MvPolynomial.zeroLocus ℝ I).Finite := by
    rw [hV, permGroupPointSetOn_def]
    exact Set.finite_range _
  rw [isExactPermGroupOn_def, ← hV,
    Optimization.SumOfSquares.isThetaExact_one_iff_isTwoLevel hI hfin]

/-- Transport of `IsExactPermGroupOn` along a bijection `e : α ≃ β`. -/
theorem IsExactPermGroupOn.map_permCongr {α β : Type*} [Fintype α] [Fintype β]
    {A : Subgroup (Equiv.Perm α)} (e : α ≃ β) (hA : IsExactPermGroupOn A) :
    IsExactPermGroupOn (A.map (Equiv.permCongrHom e).toMonoidHom) := by
  classical
  rw [isExactPermGroupOn_def] at hA ⊢
  let φ : ((α × α) → ℝ) ≃ₗ[ℝ] ((β × β) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (e.prodCongr e).symm
  have him : φ.toAffineEquiv '' permGroupPointSetOn A =
      permGroupPointSetOn (A.map (Equiv.permCongrHom e).toMonoidHom) := by
    have hφ : ∀ (g : (α × α) → ℝ) (a b : β), φ.toAffineEquiv g (a, b) = g (e.symm a, e.symm b) :=
      fun _ _ _ ↦ rfl
    ext x
    simp only [Set.mem_image, permGroupPointSetOn_def, Set.mem_range, Subtype.exists,
      Subgroup.mem_map]
    constructor
    · rintro ⟨_, ⟨σ, hσA, rfl⟩, rfl⟩
      refine ⟨e.permCongr σ, ⟨σ, hσA, rfl⟩, funext fun ⟨a, b⟩ ↦ ?_⟩
      rw [hφ]
      simp only [permConfigOn_apply, Equiv.permCongr_apply]
      by_cases h1 : σ (e.symm a) = e.symm b
      · have h2 : e (σ (e.symm a)) = b := (Equiv.eq_symm_apply e).mp h1
        simp [h1]
      · have h2 : e (σ (e.symm a)) ≠ b := fun h ↦ h1 ((Equiv.eq_symm_apply e).mpr h)
        simp [h1, h2]
    · rintro ⟨_, ⟨σ, hσA, rfl⟩, rfl⟩
      refine ⟨_, ⟨σ, hσA, rfl⟩, funext fun ⟨a, b⟩ ↦ ?_⟩
      rw [hφ]
      simp only [permConfigOn_apply]
      change ((if σ (e.symm a) = e.symm b then 1 else 0 : ℕ) : ℝ) =
        ((if e (σ (e.symm a)) = b then 1 else 0 : ℕ) : ℝ)
      by_cases h1 : σ (e.symm a) = e.symm b
      · have h2 : e (σ (e.symm a)) = b := (Equiv.eq_symm_apply e).mp h1
        simp [h1]
      · have h2 : e (σ (e.symm a)) ≠ b := fun h ↦ h1 ((Equiv.eq_symm_apply e).mpr h)
        simp [h1, h2]
  rw [← him]
  exact Optimization.SumOfSquares.IsTwoLevel.of_affineEquiv φ.toAffineEquiv hA

/-- The vanishing ideal of `permGroupPointSetOn A` in `ℝ[x_{i,j}]` is a real ideal. -/
theorem vanishingIdeal_permGroupPointSetOn_isReal {α : Type*} [Fintype α]
    (A : Subgroup (Equiv.Perm α)) :
    (MvPolynomial.vanishingIdeal ℝ (permGroupPointSetOn A)).IsReal := by
  rw [Ideal.isReal_iff]
  intro a s hs has
  rw [MvPolynomial.mem_vanishingIdeal_iff] at has ⊢
  intro x hx
  have has' : eval x (a ^ 2 + s) = 0 := has x hx
  rw [map_add, map_pow] at has'
  have hs_nonneg : 0 ≤ eval x s := MvPolynomial.isSumSq_eval_nonneg hs x
  exact (by nlinarith [sq_nonneg (eval x a)] : eval x a = 0)

/-- The real zero locus of the vanishing ideal of `permGroupPointSetOn A` equals
`permGroupPointSetOn A`. -/
theorem zeroLocus_vanishingIdeal_permGroupPointSetOn {α : Type*} [Fintype α]
    (A : Subgroup (Equiv.Perm α)) :
    MvPolynomial.zeroLocus ℝ (MvPolynomial.vanishingIdeal ℝ (permGroupPointSetOn A)) =
      permGroupPointSetOn A := by
  classical
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (MvPolynomial.zeroLocus_vanishingIdeal_le (permGroupPointSetOn A))
  by_contra hxV
  have hfin : (permGroupPointSetOn A).Finite := by
    rw [permGroupPointSetOn_def]
    exact Set.finite_range _
  let f : MvPolynomial (α × α) ℝ :=
    ∏ y ∈ hfin.toFinset, ∑ p : α × α, (X p - C (y p)) ^ 2
  have hf : f ∈ MvPolynomial.vanishingIdeal ℝ (permGroupPointSetOn A) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    have hzf : eval z f = 0 := by
      simp only [f, map_prod, map_sum, map_pow, map_sub, eval_X, eval_C]
      refine Finset.prod_eq_zero (hfin.mem_toFinset.mpr hz) ?_
      simp
    exact hzf
  have hfx : eval x f = 0 := MvPolynomial.mem_zeroLocus_iff.mp hx f hf
  have hpos : 0 < eval x f := by
    simp only [f, map_prod, map_sum, map_pow, map_sub, eval_X, eval_C]
    refine Finset.prod_pos fun y hy ↦ ?_
    have hyV : y ∈ permGroupPointSetOn A := hfin.mem_toFinset.mp hy
    have hxy : x ≠ y := fun h ↦ hxV (h ▸ hyV)
    obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hxy
    have hle : (x p₀ - y p₀) ^ 2 ≤ ∑ p : α × α, (x p - y p) ^ 2 := by
      simpa using Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.singleton_subset_iff.mpr (Finset.mem_univ p₀))
        (fun p _ _ ↦ sq_nonneg (x p - y p))
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hp₀)) hle
  linarith

/-- Exactness of `A ≤ Equiv.Perm α` coincides with `TH_1`-exactness of the vanishing ideal
of `permGroupPointSetOn A`. -/
theorem isExactPermGroupOn_iff_isThetaExact_vanishingIdeal {α : Type*} [Fintype α]
    (A : Subgroup (Equiv.Perm α)) :
    IsExactPermGroupOn A ↔
      Optimization.SumOfSquares.IsThetaExact 1
        (MvPolynomial.vanishingIdeal ℝ (permGroupPointSetOn A)) :=
  isExactPermGroupOn_iff_isThetaExact A
    (vanishingIdeal_permGroupPointSetOn_isReal A)
    (zeroLocus_vanishingIdeal_permGroupPointSetOn A)

end PermConfigurations

/-! ### 2. Alternating Group Equations & Non-Graph-Automorphism (`ejc.tex:958-968`) -/

section AlternatingVariety

/-- The real polynomial ideal defining the alternating group `A_n` as a subvariety of `ℝ^{n×n}`:
row sums `1`, column sums `1`, binary equations `P_{i,j}^2 - P_{i,j} = 0`, and `det P - 1 = 0`. -/
noncomputable def alternatingPermIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n × Fin n) ℝ) :=
  Ideal.span
    ({p : MvPolynomial (Fin n × Fin n) ℝ | ∃ i : Fin n, p = (∑ j : Fin n, X (i, j)) - 1} ∪
      {p : MvPolynomial (Fin n × Fin n) ℝ | ∃ j : Fin n, p = (∑ i : Fin n, X (i, j)) - 1} ∪
      {p : MvPolynomial (Fin n × Fin n) ℝ | ∃ i j : Fin n, p = X (i, j) ^ 2 - X (i, j)} ∪
      {Matrix.det (Matrix.of fun i j : Fin n ↦ X (i, j)) - 1})

/-- Definitional unfolding of `alternatingPermIdeal`. -/
lemma alternatingPermIdeal_def (n : ℕ) :
    alternatingPermIdeal n =
      Ideal.span
        ({p : MvPolynomial (Fin n × Fin n) ℝ | ∃ i : Fin n, p = (∑ j : Fin n, X (i, j)) - 1} ∪
          {p : MvPolynomial (Fin n × Fin n) ℝ | ∃ j : Fin n, p = (∑ i : Fin n, X (i, j)) - 1} ∪
          {p : MvPolynomial (Fin n × Fin n) ℝ | ∃ i j : Fin n, p = X (i, j) ^ 2 - X (i, j)} ∪
          {Matrix.det (Matrix.of fun i j : Fin n ↦ X (i, j)) - 1}) := by
  delta alternatingPermIdeal; rfl

/-- Characterization of points in the real zero locus of `alternatingPermIdeal n`. -/
theorem mem_zeroLocus_alternatingPermIdeal_iff {n : ℕ} {x : Fin n × Fin n → ℝ} :
    x ∈ MvPolynomial.zeroLocus ℝ (alternatingPermIdeal n) ↔
      (∀ i : Fin n, ∑ j : Fin n, x (i, j) = 1) ∧
      (∀ j : Fin n, ∑ i : Fin n, x (i, j) = 1) ∧
      (∀ i j : Fin n, x (i, j) = 0 ∨ x (i, j) = 1) ∧
      Matrix.det (Matrix.of fun i j : Fin n ↦ x (i, j)) = 1 := by
  have hmap : (aeval x).mapMatrix
      (Matrix.of fun i j : Fin n ↦ (X (i, j) : MvPolynomial (Fin n × Fin n) ℝ)) =
      Matrix.of fun i j : Fin n ↦ x (i, j) :=
    Matrix.ext fun i j ↦ by simp
  rw [alternatingPermIdeal_def, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · intro hx
    refine ⟨fun i ↦ sub_eq_zero.mp ?_, fun j ↦ sub_eq_zero.mp ?_, fun i j ↦ ?_,
      sub_eq_zero.mp ?_⟩
    · simpa using hx ((∑ j : Fin n, X (i, j)) - 1) (.inl (.inl (.inl ⟨i, rfl⟩)))
    · simpa using hx ((∑ i : Fin n, X (i, j)) - 1) (.inl (.inl (.inr ⟨j, rfl⟩)))
    · have hbin := hx (X (i, j) ^ 2 - X (i, j)) (.inl (.inr ⟨i, j, rfl⟩))
      simp only [map_sub, map_pow, aeval_X, sub_eq_zero] at hbin
      have hfac : x (i, j) * (x (i, j) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact .inl h0
      · exact .inr (sub_eq_zero.mp h1)
    · have hdet := hx (Matrix.det (Matrix.of fun i j : Fin n ↦ X (i, j)) - 1) (.inr rfl)
      rw [map_sub, map_one, AlgHom.map_det, hmap] at hdet
      exact hdet
  · rintro ⟨hrow, hcol, hbin, hdet⟩ p (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, j, rfl⟩) | rfl)
    · simp [hrow i]
    · simp [hcol j]
    · rcases hbin i j with h | h <;> simp [h]
    · rw [map_sub, map_one, AlgHom.map_det, hmap]
      exact sub_eq_zero.mpr hdet

private lemma exists_perm_of_binary_doublyStochastic {n : ℕ} {x : Fin n × Fin n → ℝ}
    (hrow : ∀ i : Fin n, ∑ j : Fin n, x (i, j) = 1)
    (hcol : ∀ j : Fin n, ∑ i : Fin n, x (i, j) = 1)
    (hbin : ∀ i j : Fin n, x (i, j) = 0 ∨ x (i, j) = 1) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, x (i, j) = σ.permMatrix ℝ i j := by
  have hnonneg : ∀ i j : Fin n, 0 ≤ x (i, j) := fun i j ↦ by
    rcases hbin i j with h0 | h1 <;> linarith
  have hex_row : ∀ i : Fin n, ∃! j : Fin n, x (i, j) = 1 := fun i ↦ by
    have hsum1 := hrow i
    have hex1 : ∃ j : Fin n, x (i, j) = 1 := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ j : Fin n, x (i, j) = 0 := fun j ↦ (hbin i j).resolve_right (hno j)
      simp [hall0] at hsum1
    obtain ⟨j₀, hj₀⟩ := hex1
    refine ⟨j₀, hj₀, fun j₁ hj₁ ↦ ?_⟩
    by_contra hne
    have hge : (2 : ℝ) ≤ ∑ j : Fin n, x (i, j) := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {j₀, j₁})
        (fun j _ _ ↦ hnonneg i j)
      rw [Finset.sum_pair (Ne.symm hne), hj₀, hj₁] at hle
      linarith
    linarith
  have hex_col : ∀ j : Fin n, ∃! i : Fin n, x (i, j) = 1 := fun j ↦ by
    have hsum1 := hcol j
    have hex1 : ∃ i : Fin n, x (i, j) = 1 := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ i : Fin n, x (i, j) = 0 := fun i ↦ (hbin i j).resolve_right (hno i)
      simp [hall0] at hsum1
    obtain ⟨i₀, hi₀⟩ := hex1
    refine ⟨i₀, hi₀, fun i₁ hi₁ ↦ ?_⟩
    by_contra hne
    have hge : (2 : ℝ) ≤ ∑ i : Fin n, x (i, j) := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i₀, i₁})
        (fun i _ _ ↦ hnonneg i j)
      rw [Finset.sum_pair (Ne.symm hne), hi₀, hi₁] at hle
      linarith
    linarith
  let toFun : Fin n → Fin n := fun i ↦ (hex_row i).choose
  let invFun : Fin n → Fin n := fun j ↦ (hex_col j).choose
  let σ : Equiv.Perm (Fin n) :=
    ⟨toFun, invFun,
      fun i ↦ ((hex_col (toFun i)).choose_spec.2 i (hex_row i).choose_spec.1).symm,
      fun j ↦ ((hex_row (invFun j)).choose_spec.2 j (hex_col j).choose_spec.1).symm⟩
  refine ⟨σ, fun i j ↦ ?_⟩
  rw [← cast_permConfigOn_eq_permMatrix, permConfigOn_apply]
  by_cases hij : σ i = j
  · simp only [hij, ↓reduceIte, Nat.cast_one]
    rw [← hij]
    exact (hex_row i).choose_spec.1
  · have hx_ne : x (i, j) ≠ 1 := fun h1 ↦ hij ((hex_row i).choose_spec.2 j h1).symm
    simp [hij, (hbin i j).resolve_right hx_ne]

/-- The real zero locus of `alternatingPermIdeal n` equals
`permGroupPointSet n (alternatingGroup (Fin n))`. -/
theorem zeroLocus_alternatingPermIdeal_eq (n : ℕ) :
    MvPolynomial.zeroLocus ℝ (alternatingPermIdeal n) =
      permGroupPointSet n (alternatingGroup (Fin n)) := by
  ext x
  rw [mem_zeroLocus_alternatingPermIdeal_iff, permGroupPointSet_def, permGroupPointSetOn_def]
  simp only [Set.mem_range, Subtype.exists, Equiv.Perm.mem_alternatingGroup]
  constructor
  · rintro ⟨hrow, hcol, hbin, hdet⟩
    obtain ⟨σ, hσ⟩ := exists_perm_of_binary_doublyStochastic hrow hcol hbin
    have hmat : (Matrix.of fun i j : Fin n ↦ x (i, j)) = σ.permMatrix ℝ := Matrix.ext hσ
    rw [hmat, Matrix.det_permutation] at hdet
    have hsign : Equiv.Perm.sign σ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · exact h1
      · exfalso
        rw [hm1] at hdet
        norm_num at hdet
    refine ⟨σ, hsign, funext fun ⟨i, j⟩ ↦ ?_⟩
    rw [cast_permConfigOn_eq_permMatrix, hσ]
  · rintro ⟨σ, hsign, rfl⟩
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i j ↦ ?_, ?_⟩
    · simp only [permConfigOn_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp only [permConfigOn_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      have hsum : ∑ i : Fin n, (if σ i = j then (1 : ℝ) else 0) =
          ∑ i : Fin n, (if i = σ.symm j then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ ↦ by
          congr 1
          exact propext ⟨fun h ↦ by rw [← h, Equiv.symm_apply_apply],
            fun h ↦ by rw [h, Equiv.apply_symm_apply]⟩
      rw [hsum, Finset.sum_ite_eq' Finset.univ (σ.symm j)]
      simp
    · simp only [permConfigOn_apply]
      split_ifs <;> simp
    · have hmat :
          (Matrix.of fun i j : Fin n ↦ ((permConfigOn σ (i, j) : ℕ) : ℝ)) = σ.permMatrix ℝ :=
        Matrix.ext fun i j ↦ cast_permConfigOn_eq_permMatrix σ i j
      rw [hmat, Matrix.det_permutation, hsign, Units.val_one, Int.cast_one]

/-- Canonical bijection between `MvPolynomial.zeroLocus ℝ (alternatingPermIdeal n)` and
`alternatingGroup (Fin n)`, matching `ejc.tex:963-968`. -/
noncomputable def zeroLocus_alternatingPermIdeal_equiv (n : ℕ) :
    MvPolynomial.zeroLocus ℝ (alternatingPermIdeal n) ≃ alternatingGroup (Fin n) :=
  let φ : alternatingGroup (Fin n) → MvPolynomial.zeroLocus ℝ (alternatingPermIdeal n) :=
    fun σ ↦ ⟨fun p ↦ ((permConfigOn σ.1 p : ℕ) : ℝ),
      (zeroLocus_alternatingPermIdeal_eq n).symm ▸ ⟨σ, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro σ τ h
      apply Subtype.ext
      apply permConfigOn_injective
      ext ⟨i, j⟩
      have hij := congrArg
        (fun x : MvPolynomial.zeroLocus ℝ (alternatingPermIdeal n) ↦ x.1 (i, j)) h
      have hcast : ((permConfigOn σ.1 (i, j) : ℕ) : ℝ) = ((permConfigOn τ.1 (i, j) : ℕ) : ℝ) :=
        hij
      exact Nat.cast_injective hcast
    · rintro ⟨x, hx⟩
      rw [zeroLocus_alternatingPermIdeal_eq, permGroupPointSet_def, permGroupPointSetOn_def] at hx
      obtain ⟨σ, hσ⟩ := hx
      exact ⟨σ, Subtype.ext hσ⟩
  (Equiv.ofBijective φ hbij).symm

/-- Inverse evaluation of `zeroLocus_alternatingPermIdeal_equiv n` sends
`σ : alternatingGroup (Fin n)` to its permutation matrix. -/
@[simp]
theorem zeroLocus_alternatingPermIdeal_equiv_symm_apply (n : ℕ) (σ : alternatingGroup (Fin n))
    (i j : Fin n) :
    ((zeroLocus_alternatingPermIdeal_equiv n).symm σ).1 (i, j) = σ.1.permMatrix ℝ i j := by
  change ((permConfigOn σ.1 (i, j) : ℕ) : ℝ) = σ.1.permMatrix ℝ i j
  exact cast_permConfigOn_eq_permMatrix σ.1 i j

/-- Every point in the real zero locus of `alternatingPermIdeal n` defines an extreme point
(vertex) of the `n × n` Birkhoff polytope `doublyStochastic ℝ (Fin n)`. -/
theorem zeroLocus_alternatingPermIdeal_subset_extremePoints_doublyStochastic {n : ℕ}
    {x : Fin n × Fin n → ℝ} (hx : x ∈ MvPolynomial.zeroLocus ℝ (alternatingPermIdeal n)) :
    Matrix.of (fun i j : Fin n ↦ x (i, j)) ∈
      Set.extremePoints ℝ (doublyStochastic ℝ (Fin n)) := by
  rw [zeroLocus_alternatingPermIdeal_eq, permGroupPointSet_def, permGroupPointSetOn_def] at hx
  obtain ⟨σ, rfl⟩ := hx
  rw [extremePoints_doublyStochastic]
  exact ⟨σ.1, Matrix.ext fun i j ↦ (cast_permConfigOn_eq_permMatrix σ.1 i j).symm⟩

private noncomputable def reMvPoly {σ : Type*} : MvPolynomial σ ℂ →ₗ[ℝ] MvPolynomial σ ℝ where
  toFun p := AddMonoidAlgebra.ofCoeff (p.coeff.mapRange Complex.re (by simp))
  map_add' p q := by
    ext d
    simp [Finsupp.mapRange_apply]
  map_smul' r p := by
    ext d
    simp only [RingHom.id_apply, Finsupp.mapRange_apply, AddMonoidAlgebra.coeff_smul_apply]
    change (r • p.coeff d).re = r * (p.coeff d).re
    simp [Complex.real_smul]

private lemma reMvPoly_coeff {σ : Type*} (p : MvPolynomial σ ℂ) (d : σ →₀ ℕ) :
    (reMvPoly p).coeff d = (p.coeff d).re := by
  simp [reMvPoly, Finsupp.mapRange_apply]

private lemma reMvPoly_map_algebraMap {σ : Type*} (g : MvPolynomial σ ℝ) :
    reMvPoly (MvPolynomial.map (algebraMap ℝ ℂ) g) = g := by
  ext d
  rw [reMvPoly_coeff, MvPolynomial.coeff_map]
  simp

private lemma reMvPoly_mul_X {σ : Type*} (h : MvPolynomial σ ℂ) (p : σ) :
    reMvPoly (h * X p) = reMvPoly h * X p := by
  ext d
  classical
  rw [reMvPoly_coeff, MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  split_ifs with hd
  · exact (reMvPoly_coeff h _).symm
  · simp

private lemma reMvPoly_C_mul_map {σ : Type*} (z : ℂ) (g : MvPolynomial σ ℂ) :
    reMvPoly (C z * g) = z.re • reMvPoly g - z.im • reMvPoly (C (-Complex.I) * g) := by
  ext d
  change (reMvPoly (C z * g)).coeff d =
    (z.re • reMvPoly g - z.im • reMvPoly (C (-Complex.I) * g)).coeff d
  rw [reMvPoly_coeff, AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
    AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
    reMvPoly_coeff, reMvPoly_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
  change (z * g.coeff d).re = z.re * (g.coeff d).re - z.im * ((-Complex.I) * g.coeff d).re
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, Complex.neg_im,
    Complex.I_im, zero_mul]
  ring

/-- `alternatingPermIdeal n` is real radical (`I = \sqrt[\R]{I}`). -/
theorem alternatingPermIdeal_isReal (n : ℕ) : (alternatingPermIdeal n).IsReal := by
  rw [Ideal.isReal_iff_realRadical_eq_self,
    ← MvPolynomial.vanishingIdeal_zeroLocus_eq_realRadical (R := ℝ)]
  refine le_antisymm (fun f hf ↦ ?_) (MvPolynomial.le_vanishingIdeal_zeroLocus _)
  let J : Ideal (MvPolynomial (Fin n × Fin n) ℂ) :=
    (alternatingPermIdeal n).map (MvPolynomial.map (algebraMap ℝ ℂ))
  have hsep : ∀ p : Fin n × Fin n, ∃ q : Polynomial ℂ,
      q.Separable ∧ Polynomial.aeval (X p : MvPolynomial (Fin n × Fin n) ℂ) q ∈ J := by
    intro ⟨i, j⟩
    refine ⟨Polynomial.X ^ 2 - Polynomial.X, ?_, ?_⟩
    · rw [Polynomial.Separable]
      refine ⟨-4, 2 * Polynomial.X - 1, ?_⟩
      have hderiv : Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℂ) =
          2 * Polynomial.X - 1 := by
        simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow,
          Polynomial.derivative_X, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        rw [map_ofNat]
      rw [hderiv]
      ring
    · have hbin : (X (i, j) ^ 2 - X (i, j) : MvPolynomial (Fin n × Fin n) ℝ) ∈
          alternatingPermIdeal n :=
        Ideal.subset_span (.inl (.inr ⟨i, j, rfl⟩))
      have hmem : (X (i, j) ^ 2 - X (i, j) : MvPolynomial (Fin n × Fin n) ℂ) ∈ J := by
        simpa [J] using Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap ℝ ℂ)) hbin
      simpa only [map_sub, map_pow, Polynomial.aeval_X] using hmem
  have hJvan : MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ J) = J := by
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
    exact (Ideal.isRadical_of_forall_exists_separable_mem J hsep).radical
  have hfC : MvPolynomial.map (algebraMap ℝ ℂ) f ∈
      MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ J) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    have hz_eq : ∀ p : Fin n × Fin n, z p = 0 ∨ z p = 1 := fun ⟨i, j⟩ ↦ by
      have hbin₀ : (X (i, j) ^ 2 - X (i, j) : MvPolynomial (Fin n × Fin n) ℝ) ∈
          alternatingPermIdeal n :=
        Ideal.subset_span (.inl (.inr ⟨i, j, rfl⟩))
      have hbin : (X (i, j) ^ 2 - X (i, j) : MvPolynomial (Fin n × Fin n) ℂ) ∈ J := by
        simpa only [map_sub, map_pow, MvPolynomial.map_X] using
          Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap ℝ ℂ)) hbin₀
      have hev := hz _ hbin
      simp only [map_sub, map_pow, aeval_X, sub_eq_zero] at hev
      have hfac : z (i, j) * (z (i, j) - 1) = 0 := by linear_combination hev
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact .inl h0
      · exact .inr (sub_eq_zero.mp h1)
    let x : Fin n × Fin n → ℝ := fun p ↦ (z p).re
    have hzx : ∀ p : Fin n × Fin n, z p = algebraMap ℝ ℂ (x p) := fun p ↦ by
      rcases hz_eq p with hp | hp <;> simp [x, hp]
    have hcomp : ∀ g : MvPolynomial (Fin n × Fin n) ℝ,
        aeval z (MvPolynomial.map (algebraMap ℝ ℂ) g) = algebraMap ℝ ℂ (aeval x g) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq =>
        rw [map_add, map_add, map_add, hp, hq, ← map_add]
      | mul_X p k hp =>
        rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, aeval_X, aeval_X, hp, hzx k, ← map_mul]
    have hx_mem : x ∈ MvPolynomial.zeroLocus ℝ (alternatingPermIdeal n) := by
      intro g hg
      have hgJ : MvPolynomial.map (algebraMap ℝ ℂ) g ∈ J := Ideal.mem_map_of_mem _ hg
      have hev := hz _ hgJ
      rw [hcomp g] at hev
      exact (algebraMap ℝ ℂ).injective (by simpa using hev)
    have hfx := (MvPolynomial.mem_vanishingIdeal_iff.mp hf) x hx_mem
    rw [hcomp f, hfx, map_zero]
  rw [hJvan] at hfC
  have hre : ∀ h ∈ J, reMvPoly h ∈ alternatingPermIdeal n ∧
      reMvPoly (C (-Complex.I) * h) ∈ alternatingPermIdeal n := fun h hh ↦ by
    refine Submodule.span_induction ?_ ⟨by simp, by simp⟩ ?_ ?_ hh
    · rintro _ ⟨g, hgI, rfl⟩
      refine ⟨?_, ?_⟩
      · rwa [reMvPoly_map_algebraMap]
      · have h0 : reMvPoly (C (-Complex.I) * MvPolynomial.map (algebraMap ℝ ℂ) g) = 0 := by
          ext d
          rw [reMvPoly_coeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
          change ((-Complex.I) * (algebraMap ℝ ℂ (g.coeff d))).re = 0
          simp
        rw [h0]
        exact zero_mem _
    · intro a b _ _ ha hb
      refine ⟨?_, ?_⟩
      · rw [map_add]; exact add_mem ha.1 hb.1
      · rw [mul_add, map_add]; exact add_mem ha.2 hb.2
    · intro c a ha_mem ha
      revert a ha_mem ha
      induction c using MvPolynomial.induction_on with
      | C z =>
        intro a _ ha
        refine ⟨?_, ?_⟩
        · have hsm : (C z • a) = C z * a := smul_eq_mul _ _
          rw [hsm, reMvPoly_C_mul_map, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
          exact sub_mem (Ideal.mul_mem_left _ _ ha.1) (Ideal.mul_mem_left _ _ ha.2)
        · have hsm : C (-Complex.I) * ((C z : MvPolynomial (Fin n × Fin n) ℂ) • a) =
              C (-Complex.I * z) * a := by
            rw [smul_eq_mul, ← mul_assoc, ← C_mul]
          rw [hsm, reMvPoly_C_mul_map, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
          exact sub_mem (Ideal.mul_mem_left _ _ ha.1) (Ideal.mul_mem_left _ _ ha.2)
      | add p q hp hq =>
        intro a ha_mem ha
        have hsm : ((p + q) • a) = p • a + q • a := add_smul _ _ _
        refine ⟨?_, ?_⟩
        · rw [hsm, map_add]; exact add_mem (hp a ha_mem ha).1 (hq a ha_mem ha).1
        · rw [hsm, mul_add, map_add]; exact add_mem (hp a ha_mem ha).2 (hq a ha_mem ha).2
      | mul_X p i hp =>
        intro a ha_mem ha
        have hsm : ((p * X i) • a) = (p • a) * X i := by
          rw [smul_eq_mul]; ring
        have hsmI : C (-Complex.I) * ((p * X i) • a) = (C (-Complex.I) * (p • a)) * X i := by
          rw [smul_eq_mul]; ring
        refine ⟨?_, ?_⟩
        · rw [hsm, reMvPoly_mul_X]; exact Ideal.mul_mem_right _ _ (hp a ha_mem ha).1
        · rw [hsmI, reMvPoly_mul_X]; exact Ideal.mul_mem_right _ _ (hp a ha_mem ha).2
  simpa [reMvPoly_map_algebraMap] using (hre _ hfC).1

/-- Exactness of `alternatingGroup (Fin n)` coincides with `TH_1`-exactness of
`alternatingPermIdeal n`. -/
theorem isExact_alternatingGroup_iff_isThetaExact (n : ℕ) :
    IsExactPermGroup (alternatingGroup (Fin n)) ↔
      Optimization.SumOfSquares.IsThetaExact 1 (alternatingPermIdeal n) :=
  isExactPermGroupOn_iff_isThetaExact (alternatingGroup (Fin n))
    (alternatingPermIdeal_isReal n) (zeroLocus_alternatingPermIdeal_eq n)

/-- For `n ≥ 2`, the alternating group `alternatingGroup (Fin n)` is never the automorphism group
of a simple graph on `Fin n` (`ejc.tex:958-960`). -/
theorem not_exists_graphAut_eq_alternatingGroup {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    {σ : Equiv.Perm (Fin n) | ∀ u v : Fin n, G.Adj u v ↔ G.Adj (σ u) (σ v)} ≠
      (alternatingGroup (Fin n) : Set (Equiv.Perm (Fin n))) := by
  intro heq
  let swap01 : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
    simp [Fin.ext_iff]
  have hswap_notin : swap01 ∉ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap hne01]
    decide
  have hswap_in : swap01 ∈
      {σ : Equiv.Perm (Fin n) | ∀ u v : Fin n, G.Adj u v ↔ G.Adj (σ u) (σ v)} := by
    rcases lt_or_eq_of_le hn with h3 | rfl
    · have hrot : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c → (G.Adj a b ↔ G.Adj b c) :=
        fun a b c hab hbc hac ↦ by
          let τ : Equiv.Perm (Fin n) := Equiv.swap a b * Equiv.swap b c
          have hsign : τ ∈ alternatingGroup (Fin n) := by
            rw [Equiv.Perm.mem_alternatingGroup, map_mul,
              Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]
            decide
          have hτ : ∀ u v : Fin n, G.Adj u v ↔ G.Adj (τ u) (τ v) := by
            change τ ∈ {σ : Equiv.Perm (Fin n) | ∀ u v : Fin n, G.Adj u v ↔ G.Adj (σ u) (σ v)}
            rw [heq]
            exact hsign
          have hτa : τ a = b := by
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
          have hτb : τ b = c := by
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)]
          simpa [hτa, hτb] using hτ a b
      have hconst : ∀ u v : Fin n, u ≠ v → (G.Adj u v ↔ G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩) := by
        intro u v huv
        let a : Fin n := ⟨0, by omega⟩
        let b : Fin n := ⟨1, by omega⟩
        by_cases hua : u = a
        · subst hua
          by_cases hvb : v = b
          · subst hvb; rfl
          · have h1 := hrot b a v hne01.symm huv (Ne.symm hvb)
            rw [SimpleGraph.adj_comm G b a] at h1
            exact h1.symm
        · by_cases hub : u = b
          · subst hub
            by_cases hva : v = a
            · subst hva; exact SimpleGraph.adj_comm G b a
            · exact (hrot a b v hne01 huv (Ne.symm hva)).symm
          · by_cases hva : v = a
            · subst hva
              exact hrot u a b huv hne01 hub
            · by_cases hvb : v = b
              · subst hvb
                have h1 := hrot u b a huv hne01.symm hua
                rw [SimpleGraph.adj_comm G b a] at h1
                exact h1
              · have h1 := hrot u v a huv hva hua
                have h2 := hrot v a b hva hne01 hvb
                exact h1.trans h2
      intro u v
      by_cases huv : u = v
      · subst huv
        simp [swap01]
      · have hne_sw : swap01 u ≠ swap01 v := swap01.injective.ne huv
        exact (hconst u v huv).trans (hconst (swap01 u) (swap01 v) hne_sw).symm
    · intro u v
      fin_cases u <;> fin_cases v <;> simp [swap01, SimpleGraph.adj_comm]
  rw [heq] at hswap_in
  exact hswap_notin hswap_in

end AlternatingVariety

end Papers.arxiv_1002_4435
