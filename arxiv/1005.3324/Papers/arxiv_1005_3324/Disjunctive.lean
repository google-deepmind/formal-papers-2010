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

public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Papers.arxiv_1005_3324.Rounding

import Mathlib.Analysis.Convex.Join
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 1): Disjunctive Programming Engine

This module formalizes the Balas disjunctive programming machinery underlying Sections 3 and 4
(`main.tex:140-169`) of David Pritchard, *An LP with Integrality Gap $1+\epsilon$ for
Multidimensional Knapsack* (`arXiv:1005.3324`):

- **Balas disjunctive formulation for two bounded polyhedra (`main.tex:143-147`)**:
  `balasUnionTwo_eq_convexHull` proves that the homogenized linear formulation equals
  `convexHull ℝ (P₁ ∪ P₂)` whenever `P₁` and `P₂` are nonempty and bounded.
- **Generic shifted-knapsack disjunctive LP engine**:
  `DisjunctiveLifted`, `DisjunctiveProj`, explicit `IsExtendedFormulation` (reusing
  `CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation`), extreme-point single-branch
  characterization (`disjunctiveLifted_extremePoint_branch`), and optimal extreme-point
  existence (`exists_isGreatest_extremePoint_disjunctiveLifted`,
  `exists_isLeast_extremePoint_disjunctiveLifted`).
- **Integral packing optimum attainment**:
  `exists_isGreatest_packingIP_of_bddAbove` (shared by `TheoremOne` and `CostIndependent`).
-/

public section

namespace Papers.arxiv_1005_3324

open Matrix Set

section BalasTwoPolyhedra

/-- Balas's linear disjunctive formulation (`main.tex:146`) for two polyhedra
`{x | A₁ *ᵥ x ≤ b₁}` and `{x | A₂ *ᵥ x ≤ b₂}`. -/
def balasUnionTwo {m₁ m₂ n : ℕ}
    (A₁ : Matrix (Fin m₁) (Fin n) ℝ) (b₁ : Fin m₁ → ℝ)
    (A₂ : Matrix (Fin m₂) (Fin n) ℝ) (b₂ : Fin m₂ → ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ (x₁ x₂ : Fin n → ℝ) (lam : ℝ),
    x = x₁ + x₂ ∧ 0 ≤ lam ∧ lam ≤ 1 ∧
    A₁ *ᵥ x₁ ≤ lam • b₁ ∧ A₂ *ᵥ x₂ ≤ (1 - lam) • b₂}

theorem mem_balasUnionTwo_iff {m₁ m₂ n : ℕ}
    {A₁ : Matrix (Fin m₁) (Fin n) ℝ} {b₁ : Fin m₁ → ℝ}
    {A₂ : Matrix (Fin m₂) (Fin n) ℝ} {b₂ : Fin m₂ → ℝ} {x : Fin n → ℝ} :
    x ∈ balasUnionTwo A₁ b₁ A₂ b₂ ↔
      ∃ (x₁ x₂ : Fin n → ℝ) (lam : ℝ),
        x = x₁ + x₂ ∧ 0 ≤ lam ∧ lam ≤ 1 ∧
        A₁ *ᵥ x₁ ≤ lam • b₁ ∧ A₂ *ᵥ x₂ ≤ (1 - lam) • b₂ := by rfl

/-- A bounded nonempty polyhedron `{x | A *ᵥ x ≤ b}` has trivial recession cone:
`A *ᵥ v ≤ 0 → v = 0`. -/
private theorem eq_zero_of_mulVec_le_zero_of_isBounded {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hne : ({x : Fin n → ℝ | A *ᵥ x ≤ b}).Nonempty)
    (hbdd : Bornology.IsBounded {x : Fin n → ℝ | A *ᵥ x ≤ b})
    {v : Fin n → ℝ} (hv : A *ᵥ v ≤ 0) : v = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  by_contra hvne
  have hex : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hvne (funext h)
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < |v i| := abs_pos.2 hi
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall x₀
  let t : ℝ := (|R| + 1) / |v i|
  have ht0 : 0 ≤ t := div_nonneg (by positivity) hpos.le
  have hmem : x₀ + t • v ∈ {x : Fin n → ℝ | A *ᵥ x ≤ b} := by
    intro r
    have h1 := hx₀ r
    have h2 : (A *ᵥ v) r ≤ 0 := hv r
    simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hdist : dist (x₀ + t • v) x₀ ≤ R := Metric.mem_closedBall.1 (hR hmem)
  have hcoord : dist ((x₀ + t • v) i) (x₀ i) ≤ dist (x₀ + t • v) x₀ :=
    dist_le_pi_dist (x₀ + t • v) x₀ i
  have hcalc : dist ((x₀ + t • v) i) (x₀ i) = |R| + 1 := by
    rw [Real.dist_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
      abs_of_nonneg ht0, t, div_mul_cancel₀ _ hpos.ne']
  linarith [le_abs_self R]

private theorem convex_setOf_mulVec_le {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ {x : Fin n → ℝ | A *ᵥ x ≤ b} := by
  intro x hx y hy a b' ha hb' hab r
  have h1 := hx r
  have h2 := hy r
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc a * (A *ᵥ x) r + b' * (A *ᵥ y) r
      ≤ a * b r + b' * b r := by nlinarith
    _ = (a + b') * b r := by ring
    _ = b r := by rw [hab, one_mul]

/-- **Balas disjunctive programming theorem (`main.tex:144-146`)**: for two nonempty bounded
polyhedra `P₁ = {x | A₁ *ᵥ x ≤ b₁}` and `P₂ = {x | A₂ *ᵥ x ≤ b₂}`, the homogenized linear
system `balasUnionTwo A₁ b₁ A₂ b₂` equals `convexHull ℝ (P₁ ∪ P₂)`. -/
theorem balasUnionTwo_eq_convexHull {m₁ m₂ n : ℕ}
    {A₁ : Matrix (Fin m₁) (Fin n) ℝ} {b₁ : Fin m₁ → ℝ}
    {A₂ : Matrix (Fin m₂) (Fin n) ℝ} {b₂ : Fin m₂ → ℝ}
    (hne₁ : ({x : Fin n → ℝ | A₁ *ᵥ x ≤ b₁}).Nonempty)
    (hne₂ : ({x : Fin n → ℝ | A₂ *ᵥ x ≤ b₂}).Nonempty)
    (hbdd₁ : Bornology.IsBounded {x : Fin n → ℝ | A₁ *ᵥ x ≤ b₁})
    (hbdd₂ : Bornology.IsBounded {x : Fin n → ℝ | A₂ *ᵥ x ≤ b₂}) :
    balasUnionTwo A₁ b₁ A₂ b₂ =
      convexHull ℝ ({x : Fin n → ℝ | A₁ *ᵥ x ≤ b₁} ∪ {x : Fin n → ℝ | A₂ *ᵥ x ≤ b₂}) := by
  rw [(convex_setOf_mulVec_le A₁ b₁).convexHull_union (convex_setOf_mulVec_le A₂ b₂) hne₁ hne₂]
  ext x
  simp only [balasUnionTwo, Set.mem_ofPred_eq, mem_convexJoin]
  constructor
  · rintro ⟨x₁, x₂, lam, rfl, hlam0, hlam1, h1, h2⟩
    by_cases h0 : lam = 0
    · subst h0
      have hx1 : x₁ = 0 :=
        eq_zero_of_mulVec_le_zero_of_isBounded hne₁ hbdd₁ (by simpa using h1)
      obtain ⟨u, hu⟩ := hne₁
      refine ⟨u, hu, x₂, by simpa using h2, 0, 1, le_rfl, zero_le_one, by norm_num, ?_⟩
      simp [hx1]
    · by_cases h1eq : lam = 1
      · subst h1eq
        have hx2 : x₂ = 0 :=
          eq_zero_of_mulVec_le_zero_of_isBounded hne₂ hbdd₂ (by simpa using h2)
        obtain ⟨v, hv⟩ := hne₂
        refine ⟨x₁, by simpa using h1, v, hv, 1, 0, zero_le_one, le_rfl, by norm_num, ?_⟩
        simp [hx2]
      · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm h0)
        have h1m_pos : 0 < 1 - lam := sub_pos.2 (lt_of_le_of_ne hlam1 h1eq)
        refine ⟨lam⁻¹ • x₁, ?_, (1 - lam)⁻¹ • x₂, ?_, lam, 1 - lam, hlam0, h1m_pos.le,
          by ring, ?_⟩
        · intro r
          have hr := h1 r
          simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul] at hr ⊢
          calc lam⁻¹ * (A₁ *ᵥ x₁) r ≤ lam⁻¹ * (lam * b₁ r) :=
                mul_le_mul_of_nonneg_left hr (inv_nonneg.2 hlam0)
            _ = b₁ r := by field_simp [hlam_pos.ne']
        · intro r
          have hr := h2 r
          simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul] at hr ⊢
          calc (1 - lam)⁻¹ * (A₂ *ᵥ x₂) r ≤ (1 - lam)⁻¹ * ((1 - lam) * b₂ r) :=
                mul_le_mul_of_nonneg_left hr (inv_nonneg.2 h1m_pos.le)
            _ = b₂ r := by field_simp [h1m_pos.ne']
        · rw [smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul,
            smul_smul, mul_inv_cancel₀ h1m_pos.ne', one_smul]
  · rintro ⟨u, hu, v, hv, a, b', ha, hb', hab, rfl⟩
    have hb'eq : b' = 1 - a := by linarith
    refine ⟨a • u, b' • v, a, rfl, ha, by linarith, ?_, ?_⟩
    · intro r
      simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hu r) ha
    · intro r
      simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, ← hb'eq]
      exact mul_le_mul_of_nonneg_left (hv r) hb'

end BalasTwoPolyhedra

section GenericDisjunctiveEngine

variable {M k n : ℕ}

/-- Lifted feasible region of the homogenized disjunctive LP over `M` shifted knapsack branches
`{y = x + shift t | 0 ≤ x ≤ ub t, A *ᵥ x ≤ rhs t}` (`main.tex:152`, corrected to
`A *ᵥ x^g ≤ λ^g b^g`). Passing `(-A, -rhs)` handles covering branches uniformly. -/
def DisjunctiveLifted (A : Matrix (Fin k) (Fin n) ℝ)
    (shift : Fin M → Fin n → ℝ) (ub : Fin M → Fin n → WithTop ℕ)
    (rhs : Fin M → Fin k → ℝ) :
    Set ((Fin n → ℝ) × (Fin M → ℝ) × (Fin M → Fin n → ℝ)) :=
  {p |
    p.1 = (∑ t : Fin M, (p.2.2 t + p.2.1 t • shift t)) ∧
    (∑ t : Fin M, p.2.1 t = 1) ∧
    (∀ t, 0 ≤ p.2.1 t) ∧
    (∀ t i, 0 ≤ p.2.2 t i) ∧
    (∀ t i (m : ℕ), ub t i = (m : WithTop ℕ) → p.2.2 t i ≤ p.2.1 t * (m : ℝ)) ∧
    (∀ t, A *ᵥ p.2.2 t ≤ p.2.1 t • rhs t)}

/-- Projection of `DisjunctiveLifted` onto the original `n` variables `y : Fin n → ℝ`. -/
def DisjunctiveProj (A : Matrix (Fin k) (Fin n) ℝ)
    (shift : Fin M → Fin n → ℝ) (ub : Fin M → Fin n → WithTop ℕ)
    (rhs : Fin M → Fin k → ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ (lam : Fin M → ℝ) (x : Fin M → Fin n → ℝ),
    (y, lam, x) ∈ DisjunctiveLifted A shift ub rhs}

theorem mem_disjunctiveLifted_iff {A : Matrix (Fin k) (Fin n) ℝ}
    {shift : Fin M → Fin n → ℝ} {ub : Fin M → Fin n → WithTop ℕ}
    {rhs : Fin M → Fin k → ℝ}
    {p : (Fin n → ℝ) × (Fin M → ℝ) × (Fin M → Fin n → ℝ)} :
    p ∈ DisjunctiveLifted A shift ub rhs ↔
      p.1 = (∑ t : Fin M, (p.2.2 t + p.2.1 t • shift t)) ∧
      (∑ t : Fin M, p.2.1 t = 1) ∧
      (∀ t, 0 ≤ p.2.1 t) ∧
      (∀ t i, 0 ≤ p.2.2 t i) ∧
      (∀ t i (m : ℕ), ub t i = (m : WithTop ℕ) → p.2.2 t i ≤ p.2.1 t * (m : ℝ)) ∧
      (∀ t, A *ᵥ p.2.2 t ≤ p.2.1 t • rhs t) := by rfl

theorem mem_disjunctiveProj_iff {A : Matrix (Fin k) (Fin n) ℝ}
    {shift : Fin M → Fin n → ℝ} {ub : Fin M → Fin n → WithTop ℕ}
    {rhs : Fin M → Fin k → ℝ} {y : Fin n → ℝ} :
    y ∈ DisjunctiveProj A shift ub rhs ↔
      ∃ (lam : Fin M → ℝ) (x : Fin M → Fin n → ℝ),
        (y, lam, x) ∈ DisjunctiveLifted A shift ub rhs := by rfl

/-- Canonical equivalence `Fin (n + 1) ≃ Option (Fin n)` sending `0 ↦ none` and
`i.succ ↦ some i`. -/
private def finSuccEquivOption (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun j := Fin.cases none some j
  invFun o := Option.elim' 0 Fin.succ o
  left_inv j := by
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro i; rfl
  right_inv o := by cases o <;> rfl

/-- Indexing equivalence for extra variables `Fin (M * (n + 1)) ≃ Fin M × Option (Fin n)`.
`(t, none)` indexes `λ t`, and `(t, some i)` indexes `x t i`. -/
private def extraEquiv (M n : ℕ) : Fin (M * (n + 1)) ≃ Fin M × Option (Fin n) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin M)) (finSuccEquivOption n))

/-- Indexing equivalence for per-branch inequality rows
`Fin (k + 2 * n + 1) ≃ Unit ⊕ Fin n ⊕ Fin n ⊕ Fin k`. -/
private def branchIneqEquiv (k n : ℕ) :
    Fin (k + 2 * n + 1) ≃ Unit ⊕ Fin n ⊕ Fin n ⊕ Fin k := by
  have hcard : k + 2 * n + 1 = 1 + (n + (n + k)) := by omega
  exact (finCongr hcard).trans <|
    finSumFinEquiv.symm.trans <|
      Equiv.sumCongr (finOneEquiv) <|
        finSumFinEquiv.symm.trans <|
          Equiv.sumCongr (Equiv.refl (Fin n)) finSumFinEquiv.symm

/-- Indexing equivalence for all inequality rows of the disjunctive LP. -/
private def ineqEquiv (M k n : ℕ) :
    Fin (M * (k + 2 * n + 1)) ≃ Fin M × (Unit ⊕ Fin n ⊕ Fin n ⊕ Fin k) :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin M)) (branchIneqEquiv k n))

/-- Inequality matrix `E` on original variables `y` (identically `0`). -/
def disjMatE (M k n : ℕ) : Matrix (Fin (M * (k + 2 * n + 1))) (Fin n) ℝ := 0

/-- Inequality matrix `F` on extra variables `(λ, x)`. -/
noncomputable def disjMatF (A : Matrix (Fin k) (Fin n) ℝ)
    (ub : Fin M → Fin n → WithTop ℕ) (rhs : Fin M → Fin k → ℝ) :
    Matrix (Fin (M * (k + 2 * n + 1))) (Fin (M * (n + 1))) ℝ := by
  classical
  exact Matrix.of fun row col ↦
    let ⟨t, kind⟩ := ineqEquiv M k n row
    let ⟨t', var⟩ := extraEquiv M n col
    if t' = t then
      match kind, var with
      | Sum.inl (), none => -1
      | Sum.inl (), some _ => 0
      | Sum.inr (Sum.inl i), some j => if j = i then -1 else 0
      | Sum.inr (Sum.inl _), none => 0
      | Sum.inr (Sum.inr (Sum.inl i)), none =>
          match ub t i with
          | ⊤ => 0
          | (m : ℕ) => -(m : ℝ)
      | Sum.inr (Sum.inr (Sum.inl i)), some j =>
          match ub t i with
          | ⊤ => 0
          | (_ : ℕ) => if j = i then 1 else 0
      | Sum.inr (Sum.inr (Sum.inr r)), none => -(rhs t r)
      | Sum.inr (Sum.inr (Sum.inr r)), some j => A r j
    else 0

/-- Inequality right-hand side vector `g` (identically `0`). -/
def disjRhsG (M k n : ℕ) : Fin (M * (k + 2 * n + 1)) → ℝ := 0

/-- Equality matrix `E'` on original variables `y`. -/
def disjMatE' (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun row j ↦
    match finSuccEquivOption n row with
    | none => 0
    | some i => if j = i then 1 else 0

/-- Equality matrix `F'` on extra variables `(λ, x)`. -/
def disjMatF' (shift : Fin M → Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (M * (n + 1))) ℝ :=
  Matrix.of fun row col ↦
    let ⟨t, var⟩ := extraEquiv M n col
    match finSuccEquivOption n row, var with
    | none, none => 1
    | none, some _ => 0
    | some i, none => -(shift t i)
    | some i, some j => if j = i then -1 else 0

/-- Equality right-hand side vector `g'`: `1` on row `none` (`∑ λ = 1`) and `0` on rows
`some i`. -/
def disjRhsG' (n : ℕ) : Fin (n + 1) → ℝ :=
  fun row ↦ match finSuccEquivOption n row with
    | none => 1
    | some _ => 0

/-- Pack `(lam, x)` into a flat vector `Fin (M * (n + 1)) → ℝ`. -/
private def packExtra (lam : Fin M → ℝ) (x : Fin M → Fin n → ℝ) :
    Fin (M * (n + 1)) → ℝ :=
  fun col ↦ match extraEquiv M n col with
    | (t, none) => lam t
    | (t, some i) => x t i

/-- Unpack a flat vector `u : Fin (M * (n + 1)) → ℝ` into `lam : Fin M → ℝ`. -/
private def unpackLam (u : Fin (M * (n + 1)) → ℝ) : Fin M → ℝ :=
  fun t ↦ u ((extraEquiv M n).symm (t, none))

/-- Unpack a flat vector `u : Fin (M * (n + 1)) → ℝ` into `x : Fin M → Fin n → ℝ`. -/
private def unpackX (u : Fin (M * (n + 1)) → ℝ) : Fin M → Fin n → ℝ :=
  fun t i ↦ u ((extraEquiv M n).symm (t, some i))

private theorem packExtra_unpack (u : Fin (M * (n + 1)) → ℝ) :
    packExtra (unpackLam u) (unpackX u) = u := by
  ext col
  simp only [packExtra, unpackLam, unpackX]
  cases h : extraEquiv M n col with
  | mk t var =>
    cases var with
    | none => simp [← h]
    | some i => simp [← h]

/-- Helper evaluating `disjMatF *ᵥ u` on each inequality row `(t, kind)`. -/
private theorem disjMatF_mulVec_apply (A : Matrix (Fin k) (Fin n) ℝ)
    (ub : Fin M → Fin n → WithTop ℕ) (rhs : Fin M → Fin k → ℝ)
    (u : Fin (M * (n + 1)) → ℝ) (row : Fin (M * (k + 2 * n + 1))) :
    (disjMatF A ub rhs *ᵥ u) row =
      let ⟨t, kind⟩ := ineqEquiv M k n row
      match kind with
      | Sum.inl () => -(unpackLam u t)
      | Sum.inr (Sum.inl i) => -(unpackX u t i)
      | Sum.inr (Sum.inr (Sum.inl i)) =>
          match ub t i with
          | ⊤ => 0
          | (m : ℕ) => unpackX u t i - (m : ℝ) * unpackLam u t
      | Sum.inr (Sum.inr (Sum.inr r)) =>
          (A *ᵥ unpackX u t) r - rhs t r * unpackLam u t := by
  classical
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_equiv (extraEquiv M n) _
    (fun p ↦ disjMatF A ub rhs row ((extraEquiv M n).symm p) * u ((extraEquiv M n).symm p))
    (fun col ↦ by simp)]
  rw [Fintype.sum_prod_type]
  cases hrow : ineqEquiv M k n row with
  | mk t kind =>
    have hrewrite :
        (∑ t' : Fin M, ∑ var : Option (Fin n),
          disjMatF A ub rhs row ((extraEquiv M n).symm (t', var)) *
            u ((extraEquiv M n).symm (t', var))) =
        ∑ var : Option (Fin n),
          disjMatF A ub rhs row ((extraEquiv M n).symm (t, var)) *
            u ((extraEquiv M n).symm (t, var)) := by
      have hzero : ∀ t' : Fin M, t' ≠ t →
          (∑ var : Option (Fin n),
            disjMatF A ub rhs row ((extraEquiv M n).symm (t', var)) *
              u ((extraEquiv M n).symm (t', var))) = 0 := by
        intro t' ht'
        refine Finset.sum_eq_zero fun var _ ↦ ?_
        simp [disjMatF, hrow, ht']
      rw [Finset.sum_eq_single t (fun t' _ ht' ↦ hzero t' ht') (by simp)]
    rw [hrewrite, Fintype.sum_option]
    rcases kind with ⟨⟩ | i | i | r
    · simp [disjMatF, hrow, unpackLam]
    · simp [disjMatF, hrow, unpackX]
    · cases hub : ub t i with
      | top => simp [disjMatF, hrow, hub]
      | coe m =>
        simp only [disjMatF, Matrix.of_apply, hrow, Equiv.apply_symm_apply, ↓reduceIte, hub,
          unpackLam, unpackX]
        have hsum : (∑ j : Fin n, (if j = i then (1 : ℝ) else 0) *
            u ((extraEquiv M n).symm (t, some j))) = u ((extraEquiv M n).symm (t, some i)) := by
          simp
        rw [hsum]
        ring
    · simp only [disjMatF, Matrix.of_apply, hrow, Equiv.apply_symm_apply, ↓reduceIte,
        unpackLam, unpackX]
      ring

/-- Helper evaluating `(disjMatE' *ᵥ y + disjMatF' *ᵥ u)` on each equation row. -/
private theorem disjMatEq_mulVec_apply (shift : Fin M → Fin n → ℝ)
    (y : Fin n → ℝ) (u : Fin (M * (n + 1)) → ℝ) (row : Fin (n + 1)) :
    (disjMatE' n *ᵥ y + disjMatF' shift *ᵥ u) row =
      match finSuccEquivOption n row with
      | none => ∑ t : Fin M, unpackLam u t
      | some i => y i - ∑ t : Fin M, (unpackX u t i + unpackLam u t * shift t i) := by
  simp only [Pi.add_apply, mulVec, dotProduct]
  rw [Fintype.sum_equiv (extraEquiv M n) _
    (fun p ↦ disjMatF' shift row ((extraEquiv M n).symm p) * u ((extraEquiv M n).symm p))
    (fun col ↦ by simp)]
  rw [Fintype.sum_prod_type]
  cases hrow : finSuccEquivOption n row with
  | none =>
    simp [disjMatE', disjMatF', hrow, Fintype.sum_option, unpackLam]
  | some i =>
    have hE : (∑ j : Fin n, disjMatE' n row j * y j) = y i := by
      simp [disjMatE', hrow]
    have hF : (∑ t : Fin M, ∑ var : Option (Fin n),
        disjMatF' shift row ((extraEquiv M n).symm (t, var)) *
          u ((extraEquiv M n).symm (t, var))) =
        -(∑ t : Fin M, (unpackX u t i + unpackLam u t * shift t i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Fintype.sum_option]
      simp only [disjMatF', Matrix.of_apply, Equiv.apply_symm_apply, hrow, unpackLam, unpackX]
      have hsum : (∑ j : Fin n, (if j = i then (-1 : ℝ) else 0) *
          u ((extraEquiv M n).symm (t, some j))) = -(u ((extraEquiv M n).symm (t, some i))) := by
        simp
      rw [hsum]
      ring
    rw [hE, hF]
    ring

/-- **Extended formulation theorem** (reusing
`CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation`):
`DisjunctiveProj A shift ub rhs` has an explicit extended formulation with `M * (n + 1)` extra
variables, `M * (k + 2 * n + 1)` linear inequalities, and `n + 1` linear equations. -/
theorem isExtendedFormulation_disjunctiveProj (A : Matrix (Fin k) (Fin n) ℝ)
    (shift : Fin M → Fin n → ℝ) (ub : Fin M → Fin n → WithTop ℕ)
    (rhs : Fin M → Fin k → ℝ) :
    IsExtendedFormulation (DisjunctiveProj A shift ub rhs)
      (disjMatE M k n) (disjMatF A ub rhs) (disjRhsG M k n)
      (disjMatE' n) (disjMatF' shift) (disjRhsG' n) := by
  intro y
  constructor
  · rintro ⟨lam, x, hmem⟩
    obtain ⟨hy, hlam1, hlam0, hx0, hub, hAx⟩ := hmem
    dsimp only at hy hlam1 hlam0 hx0 hub hAx
    refine ⟨packExtra lam x, ?_, ?_⟩
    · intro row
      simp only [disjMatE, zero_mulVec, zero_add, disjRhsG, Pi.zero_apply]
      rw [disjMatF_mulVec_apply]
      have hL : unpackLam (packExtra lam x) = lam := by
        ext t; simp [unpackLam, packExtra]
      have hX : unpackX (packExtra lam x) = x := by
        ext t i; simp [unpackX, packExtra]
      rw [hL, hX]
      cases hrow : ineqEquiv M k n row with
      | mk t kind =>
        dsimp only
        rcases kind with ⟨⟩ | i | i | r
        · linarith [hlam0 t]
        · linarith [hx0 t i]
        · cases hubi : ub t i with
          | top => simp [hubi]
          | coe m =>
            simp only [hubi]
            have hle := hub t i m hubi
            linarith
        · have hle := hAx t r
          simp only [Pi.smul_apply, smul_eq_mul] at hle
          linarith
    · ext row
      rw [disjMatEq_mulVec_apply]
      have hL : unpackLam (packExtra lam x) = lam := by
        ext t; simp [unpackLam, packExtra]
      have hX : unpackX (packExtra lam x) = x := by
        ext t i; simp [unpackX, packExtra]
      rw [hL, hX]
      cases hrow : finSuccEquivOption n row with
      | none =>
        simp [disjRhsG', hrow, hlam1]
      | some i =>
        simp only [disjRhsG', hrow]
        have hyi : y i = ∑ t : Fin M, (x t i + lam t * shift t i) := by
          have := congr_fun hy i
          simpa [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
        linarith
  · rintro ⟨u, hineq, heq⟩
    refine ⟨unpackLam u, unpackX u, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i
      have hrow := congr_fun heq ((finSuccEquivOption n).symm (some i))
      rw [disjMatEq_mulVec_apply] at hrow
      simp only [Equiv.apply_symm_apply, disjRhsG'] at hrow
      have hsub : y i = ∑ t : Fin M, (unpackX u t i + unpackLam u t * shift t i) := by linarith
      simpa [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hsub
    · have hrow := congr_fun heq ((finSuccEquivOption n).symm none)
      rw [disjMatEq_mulVec_apply] at hrow
      simpa [disjRhsG'] using hrow
    · intro t
      have hrow := hineq ((ineqEquiv M k n).symm (t, Sum.inl ()))
      simp only [disjMatE, zero_mulVec, zero_add, disjRhsG, Pi.zero_apply] at hrow
      rw [disjMatF_mulVec_apply] at hrow
      simp only [Equiv.apply_symm_apply] at hrow
      linarith
    · intro t i
      have hrow := hineq ((ineqEquiv M k n).symm (t, Sum.inr (Sum.inl i)))
      simp only [disjMatE, zero_mulVec, zero_add, disjRhsG, Pi.zero_apply] at hrow
      rw [disjMatF_mulVec_apply] at hrow
      simp only [Equiv.apply_symm_apply] at hrow
      linarith
    · intro t i m hm
      have hrow := hineq ((ineqEquiv M k n).symm (t, Sum.inr (Sum.inr (Sum.inl i))))
      simp only [disjMatE, zero_mulVec, zero_add, disjRhsG, Pi.zero_apply] at hrow
      rw [disjMatF_mulVec_apply] at hrow
      simp only [Equiv.apply_symm_apply, hm, Nat.cast_id] at hrow
      change unpackX u t i ≤ unpackLam u t * (m : ℝ)
      linarith
    · intro t r
      have hrow := hineq ((ineqEquiv M k n).symm (t, Sum.inr (Sum.inr (Sum.inr r))))
      simp only [disjMatE, zero_mulVec, zero_add, disjRhsG, Pi.zero_apply] at hrow
      rw [disjMatF_mulVec_apply] at hrow
      simp only [Equiv.apply_symm_apply] at hrow
      change (A *ᵥ unpackX u t) r ≤ unpackLam u t * rhs t r
      linarith

theorem hasExtendedFormulation_disjunctiveProj (A : Matrix (Fin k) (Fin n) ℝ)
    (shift : Fin M → Fin n → ℝ) (ub : Fin M → Fin n → WithTop ℕ)
    (rhs : Fin M → Fin k → ℝ) :
    HasExtendedFormulation (DisjunctiveProj A shift ub rhs) (M * (k + 2 * n + 1)) := by
  simpa using (isExtendedFormulation_disjunctiveProj A shift ub rhs).hasExtendedFormulation

theorem extensionComplexity_disjunctiveProj_le (A : Matrix (Fin k) (Fin n) ℝ)
    (shift : Fin M → Fin n → ℝ) (ub : Fin M → Fin n → WithTop ℕ)
    (rhs : Fin M → Fin k → ℝ) :
    extensionComplexity (DisjunctiveProj A shift ub rhs) ≤ (M * (k + 2 * n + 1) : ℕ∞) := by
  simpa using (isExtendedFormulation_disjunctiveProj A shift ub rhs).extensionComplexity_le

/-- **Extreme-point characterization of `DisjunctiveLifted` (`main.tex:161`)**:
Every extreme point `(y, λ, x)` of `DisjunctiveLifted` concentrates all weight on a single branch
`tStar` (`λ tStar = 1`, `λ t = 0` and `x t = 0` for all `t ≠ tStar`), with
`y = x tStar + shift tStar` and `x tStar` an extreme point of `PackingLP A (rhs tStar) (ub tStar)`.
Holds uniformly for both bounded and unbounded upper bounds `ub`, and for both packing and covering
(`-A, -rhs`). -/
theorem disjunctiveLifted_extremePoint_branch {A : Matrix (Fin k) (Fin n) ℝ}
    {shift : Fin M → Fin n → ℝ} {ub : Fin M → Fin n → WithTop ℕ}
    {rhs : Fin M → Fin k → ℝ}
    {p : (Fin n → ℝ) × (Fin M → ℝ) × (Fin M → Fin n → ℝ)}
    (hp : p ∈ (DisjunctiveLifted A shift ub rhs).extremePoints ℝ) :
    ∃ tStar : Fin M,
      p.2.1 tStar = 1 ∧
      (∀ t : Fin M, t ≠ tStar → p.2.1 t = 0 ∧ p.2.2 t = 0) ∧
      p.1 = p.2.2 tStar + shift tStar ∧
      p.2.2 tStar ∈ (PackingLP A (rhs tStar) (ub tStar)).extremePoints ℝ := by
  classical
  rcases p with ⟨y, lam, x⟩
  have hmem : (y, lam, x) ∈ DisjunctiveLifted A shift ub rhs := extremePoints_subset hp
  rcases hmem with ⟨hy, hlam1, hlam0, hx0, hub, hAx⟩
  dsimp only at hy hlam1 hlam0 hx0 hub hAx
  -- Step 1: Any branch with `lam t = 0` must have `x t = 0`.
  have hzero_of_lam_zero : ∀ t : Fin M, lam t = 0 → x t = 0 := by
    intro t ht
    let x₁ : Fin M → Fin n → ℝ := fun s ↦ if s = t then (1 / 2 : ℝ) • x s else x s
    let x₂ : Fin M → Fin n → ℝ := fun s ↦ if s = t then (3 / 2 : ℝ) • x s else x s
    let y₁ : Fin n → ℝ := ∑ s : Fin M, (x₁ s + lam s • shift s)
    let y₂ : Fin n → ℝ := ∑ s : Fin M, (x₂ s + lam s • shift s)
    have h1mem : (y₁, lam, x₁) ∈ DisjunctiveLifted A shift ub rhs := by
      refine ⟨rfl, hlam1, hlam0, fun s i ↦ ?_, fun s i m hm ↦ ?_, fun s ↦ ?_⟩
      · by_cases hs : s = t
        · subst hs; simp only [x₁, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; linarith [hx0 s i]
        · simp [x₁, hs, hx0 s i]
      · by_cases hs : s = t
        · subst hs
          have hle := hub s i m hm
          rw [ht, zero_mul] at hle
          have h0 : x s i = 0 := le_antisymm hle (hx0 s i)
          simp [x₁, ht, h0]
        · simp [x₁, hs, hub s i m hm]
      · by_cases hs : s = t
        · subst hs
          have hle := hAx s
          rw [ht, zero_smul] at hle
          intro r
          have hr : (A *ᵥ x s) r ≤ 0 := hle r
          simp only [x₁, ↓reduceIte, mulVec_smul, Pi.smul_apply, smul_eq_mul, ht, zero_mul]
          linarith
        · simp [x₁, hs, hAx s]
    have h2mem : (y₂, lam, x₂) ∈ DisjunctiveLifted A shift ub rhs := by
      refine ⟨rfl, hlam1, hlam0, fun s i ↦ ?_, fun s i m hm ↦ ?_, fun s ↦ ?_⟩
      · by_cases hs : s = t
        · subst hs; simp only [x₂, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; linarith [hx0 s i]
        · simp [x₂, hs, hx0 s i]
      · by_cases hs : s = t
        · subst hs
          have hle := hub s i m hm
          rw [ht, zero_mul] at hle
          have h0 : x s i = 0 := le_antisymm hle (hx0 s i)
          simp [x₂, ht, h0]
        · simp [x₂, hs, hub s i m hm]
      · by_cases hs : s = t
        · subst hs
          have hle := hAx s
          rw [ht, zero_smul] at hle
          intro r
          have hr : (A *ᵥ x s) r ≤ 0 := hle r
          simp only [x₂, ↓reduceIte, mulVec_smul, Pi.smul_apply, smul_eq_mul, ht, zero_mul]
          linarith
        · simp [x₂, hs, hAx s]
    have hseg : (y, lam, x) ∈ openSegment ℝ (y₁, lam, x₁) (y₂, lam, x₂) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      have hxmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = x := by
        ext s i
        by_cases hs : s = t
        · subst hs
          simp only [x₁, x₂, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · simp only [x₁, x₂, hs, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hymid : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ = y := by
        ext i
        rw [hy]
        simp only [y₁, y₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hs : s = t
        · subst hs; simp only [x₁, x₂, ↓reduceIte, Pi.smul_apply, smul_eq_mul]; ring
        · simp only [x₁, x₂, hs, ↓reduceIte]; ring
      have hlammid : (1 / 2 : ℝ) • lam + (1 / 2 : ℝ) • lam = lam := by
        ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      exact Prod.ext hymid (Prod.ext hlammid hxmid)
    have heq := (mem_extremePoints_iff_left.1 hp).2 _ h1mem _ h2mem hseg
    have hxt : x₁ t = x t := congr_fun (congr_arg (fun q ↦ q.2.2) heq) t
    ext i
    have hxi := congr_fun hxt i
    simp only [x₁, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hxi
    simp only [Pi.zero_apply]
    linarith
  -- Step 2: Some `tStar` has `0 < lam tStar`, and extremality forces `lam tStar = 1`.
  have hex : ∃ tStar : Fin M, 0 < lam tStar := by
    by_contra h
    push Not at h
    have hsum0 : ∑ t : Fin M, lam t = 0 :=
      Finset.sum_eq_zero fun t _ ↦ le_antisymm (h t) (hlam0 t)
    linarith
  obtain ⟨tStar, htStar_pos⟩ := hex
  have htStar_le1 : lam tStar ≤ 1 := by
    rw [← hlam1]
    exact Finset.single_le_sum (fun t _ ↦ hlam0 t) (Finset.mem_univ tStar)
  have htStar_eq1 : lam tStar = 1 := by
    by_contra hne1
    have hlt1 : lam tStar < 1 := lt_of_le_of_ne htStar_le1 hne1
    set α := lam tStar
    have h1m : 0 < 1 - α := sub_pos.2 hlt1
    let lam₁ : Fin M → ℝ := fun t ↦ if t = tStar then 1 else 0
    let x₁ : Fin M → Fin n → ℝ := fun t ↦ if t = tStar then α⁻¹ • x tStar else 0
    let y₁ : Fin n → ℝ := ∑ t : Fin M, (x₁ t + lam₁ t • shift t)
    let lam₂ : Fin M → ℝ := fun t ↦ if t = tStar then 0 else (1 - α)⁻¹ * lam t
    let x₂ : Fin M → Fin n → ℝ := fun t ↦ if t = tStar then 0 else (1 - α)⁻¹ • x t
    let y₂ : Fin n → ℝ := ∑ t : Fin M, (x₂ t + lam₂ t • shift t)
    have h1mem : (y₁, lam₁, x₁) ∈ DisjunctiveLifted A shift ub rhs := by
      refine ⟨rfl, ?_, fun t ↦ ?_, fun t i ↦ ?_, fun t i m hm ↦ ?_, fun t ↦ ?_⟩
      · simp [lam₁]
      · by_cases ht : t = tStar <;> simp [lam₁, ht]
      · by_cases ht : t = tStar
        · subst ht; simp only [x₁, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.2 htStar_pos.le) (hx0 t i)
        · simp [x₁, ht]
      · by_cases ht : t = tStar
        · subst ht
          simp only [x₁, lam₁, ↓reduceIte, Pi.smul_apply, smul_eq_mul, one_mul]
          calc α⁻¹ * x t i ≤ α⁻¹ * (α * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left (hub t i m hm) (inv_nonneg.2 htStar_pos.le)
            _ = (m : ℝ) := by field_simp [htStar_pos.ne']
        · simp [x₁, lam₁, ht]
      · by_cases ht : t = tStar
        · subst ht
          intro r
          simp only [x₁, lam₁, ↓reduceIte, mulVec_smul, Pi.smul_apply, smul_eq_mul, one_mul]
          calc α⁻¹ * (A *ᵥ x t) r ≤ α⁻¹ * (α * rhs t r) :=
                mul_le_mul_of_nonneg_left (hAx t r) (inv_nonneg.2 htStar_pos.le)
            _ = rhs t r := by field_simp [htStar_pos.ne']
        · simp [x₁, lam₁, ht]
    have h2mem : (y₂, lam₂, x₂) ∈ DisjunctiveLifted A shift ub rhs := by
      refine ⟨rfl, ?_, fun t ↦ ?_, fun t i ↦ ?_, fun t i m hm ↦ ?_, fun t ↦ ?_⟩
      · have hsum_erase : ∑ t ∈ Finset.univ.erase tStar, lam t = 1 - α := by
          have := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ tStar)
          linarith
        have hsum_lam2 : ∑ t : Fin M, lam₂ t =
            (1 - α)⁻¹ * ∑ t ∈ Finset.univ.erase tStar, lam t := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tStar)]
          simp only [lam₂, ↓reduceIte, zero_add, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          simp [Finset.ne_of_mem_erase ht]
        rw [hsum_lam2, hsum_erase, inv_mul_cancel₀ h1m.ne']
      · by_cases ht : t = tStar
        · simp [lam₂, ht]
        · simp only [lam₂, ht, ↓reduceIte]
          exact mul_nonneg (inv_nonneg.2 h1m.le) (hlam0 t)
      · by_cases ht : t = tStar
        · simp [x₂, ht]
        · simp only [x₂, ht, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.2 h1m.le) (hx0 t i)
      · by_cases ht : t = tStar
        · simp [x₂, lam₂, ht]
        · simp only [x₂, lam₂, ht, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
          have hle := hub t i m hm
          calc (1 - α)⁻¹ * x t i ≤ (1 - α)⁻¹ * (lam t * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.2 h1m.le)
            _ = (1 - α)⁻¹ * lam t * (m : ℝ) := by ring
      · by_cases ht : t = tStar
        · simp [x₂, lam₂, ht]
        · intro r
          simp only [x₂, lam₂, ht, ↓reduceIte, mulVec_smul, Pi.smul_apply, smul_eq_mul]
          have hle := hAx t r
          simp only [Pi.smul_apply, smul_eq_mul] at hle
          calc (1 - α)⁻¹ * (A *ᵥ x t) r ≤ (1 - α)⁻¹ * (lam t * rhs t r) :=
                mul_le_mul_of_nonneg_left hle (inv_nonneg.2 h1m.le)
            _ = (1 - α)⁻¹ * lam t * rhs t r := by ring
    have hseg : (y, lam, x) ∈ openSegment ℝ (y₁, lam₁, x₁) (y₂, lam₂, x₂) := by
      refine ⟨α, 1 - α, htStar_pos, h1m, by ring, ?_⟩
      have hlammid : α • lam₁ + (1 - α) • lam₂ = lam := by
        ext t
        by_cases ht : t = tStar
        · subst ht; simp [lam₁, lam₂, α]
        · simp only [lam₁, lam₂, ht, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            mul_zero, zero_add]
          field_simp [h1m.ne']
      have hxmid : α • x₁ + (1 - α) • x₂ = x := by
        ext t i
        by_cases ht : t = tStar
        · subst ht
          simp only [x₁, x₂, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
            mul_zero, add_zero]
          field_simp [htStar_pos.ne']
        · simp only [x₁, x₂, ht, ↓reduceIte, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
            smul_eq_mul, mul_zero, zero_add]
          field_simp [h1m.ne']
      have hymid : α • y₁ + (1 - α) • y₂ = y := by
        ext i
        rw [hy]
        simp only [y₁, y₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        by_cases ht : t = tStar
        · subst ht
          simp only [x₁, x₂, lam₁, lam₂, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply, zero_mul, add_zero, mul_zero, one_mul]
          field_simp [htStar_pos.ne']
          simp only [α]
          ring
        · simp only [x₁, x₂, lam₁, lam₂, ht, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
            Pi.zero_apply, zero_mul, add_zero, mul_zero, zero_add]
          field_simp [h1m.ne']
      exact Prod.ext hymid (Prod.ext hlammid hxmid)
    have heq := (mem_extremePoints_iff_left.1 hp).2 _ h1mem _ h2mem hseg
    have hlam_eq : lam₁ tStar = lam tStar := congr_fun (congr_arg (fun q ↦ q.2.1) heq) tStar
    simp only [lam₁, ↓reduceIte] at hlam_eq
    exact hne1 hlam_eq.symm
  -- Step 3: All other branches vanish, `y = x tStar + shift tStar`, and `x tStar` is extreme.
  have hother : ∀ t : Fin M, t ≠ tStar → lam t = 0 ∧ x t = 0 := by
    intro t ht
    have hsum_erase : ∑ s ∈ Finset.univ.erase tStar, lam s = 0 := by
      have := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ tStar)
      linarith
    have hlamt : lam t = 0 := by
      have hle : lam t ≤ ∑ s ∈ Finset.univ.erase tStar, lam s :=
        Finset.single_le_sum (fun s _ ↦ hlam0 s) (Finset.mem_erase.2 ⟨ht, Finset.mem_univ t⟩)
      linarith [hlam0 t]
    exact ⟨hlamt, hzero_of_lam_zero t hlamt⟩
  have hyeq : y = x tStar + shift tStar := by
    rw [hy, Finset.sum_eq_single tStar]
    · simp [htStar_eq1]
    · intro t _ ht
      obtain ⟨h1, h2⟩ := hother t ht
      simp [h1, h2]
    · simp
  have hxStar_mem : x tStar ∈ PackingLP A (rhs tStar) (ub tStar) := by
    rw [mem_packingLP_iff]
    refine ⟨hx0 tStar, withinUpperBound_iff.2 fun i m hm ↦ ?_, ?_⟩
    · simpa [htStar_eq1] using hub tStar i m hm
    · simpa [htStar_eq1] using hAx tStar
  have hxStar_ext : x tStar ∈ (PackingLP A (rhs tStar) (ub tStar)).extremePoints ℝ := by
    refine mem_extremePoints_iff_left.2 ⟨hxStar_mem, fun u hu v hv hseg ↦ ?_⟩
    have hu' := mem_packingLP_iff.1 hu
    have hv' := mem_packingLP_iff.1 hv
    obtain ⟨a, b', ha, hb', hab, hcomb⟩ := hseg
    let x₁ : Fin M → Fin n → ℝ := fun t ↦ if t = tStar then u else 0
    let x₂ : Fin M → Fin n → ℝ := fun t ↦ if t = tStar then v else 0
    have h1mem : (u + shift tStar, lam, x₁) ∈ DisjunctiveLifted A shift ub rhs := by
      refine ⟨?_, hlam1, hlam0, fun t i ↦ ?_, fun t i m hm ↦ ?_, fun t ↦ ?_⟩
      · rw [Finset.sum_eq_single tStar]
        · simp [x₁, htStar_eq1]
        · intro t _ ht; simp [x₁, ht, (hother t ht).1]
        · simp
      · by_cases ht : t = tStar
        · subst ht; simp [x₁, hu'.1 i]
        · simp [x₁, ht]
      · by_cases ht : t = tStar
        · subst ht; simpa [x₁, htStar_eq1] using (withinUpperBound_iff.1 hu'.2.1) i m hm
        · simp [x₁, ht, (hother t ht).1]
      · by_cases ht : t = tStar
        · subst ht; simpa [x₁, htStar_eq1] using hu'.2.2
        · simp [x₁, ht, (hother t ht).1]
    have h2mem : (v + shift tStar, lam, x₂) ∈ DisjunctiveLifted A shift ub rhs := by
      refine ⟨?_, hlam1, hlam0, fun t i ↦ ?_, fun t i m hm ↦ ?_, fun t ↦ ?_⟩
      · rw [Finset.sum_eq_single tStar]
        · simp [x₂, htStar_eq1]
        · intro t _ ht; simp [x₂, ht, (hother t ht).1]
        · simp
      · by_cases ht : t = tStar
        · subst ht; simp [x₂, hv'.1 i]
        · simp [x₂, ht]
      · by_cases ht : t = tStar
        · subst ht; simpa [x₂, htStar_eq1] using (withinUpperBound_iff.1 hv'.2.1) i m hm
        · simp [x₂, ht, (hother t ht).1]
      · by_cases ht : t = tStar
        · subst ht; simpa [x₂, htStar_eq1] using hv'.2.2
        · simp [x₂, ht, (hother t ht).1]
    have hpseg : (y, lam, x) ∈
        openSegment ℝ (u + shift tStar, lam, x₁) (v + shift tStar, lam, x₂) := by
      refine ⟨a, b', ha, hb', hab, ?_⟩
      have hymid : a • (u + shift tStar) + b' • (v + shift tStar) = y := by
        rw [smul_add, smul_add, add_add_add_comm, hcomb, ← add_smul, hab, one_smul, hyeq]
      have hlammid : a • lam + b' • lam = lam := by
        rw [← add_smul, hab, one_smul]
      have hxmid : a • x₁ + b' • x₂ = x := by
        ext t i
        by_cases ht : t = tStar
        · subst ht
          have := congr_fun hcomb i
          simpa [x₁, x₂, Pi.add_apply, Pi.smul_apply] using this
        · simp [x₁, x₂, ht, (hother t ht).2]
      exact Prod.ext hymid (Prod.ext hlammid hxmid)
    have heq := (mem_extremePoints_iff_left.1 hp).2 _ h1mem _ h2mem hpseg
    have hux : x₁ tStar = x tStar := congr_fun (congr_arg (fun q ↦ q.2.2) heq) tStar
    simpa [x₁] using hux
  exact ⟨tStar, htStar_eq1, hother, hyeq, hxStar_ext⟩

/-- Linear equivalence flattening `(Fin n → ℝ) × (Fin M → ℝ) × (Fin M → Fin n → ℝ)` into
`Fin (n + M * (n + 1)) → ℝ`. -/
private def liftedFlatEquiv (M n : ℕ) :
    ((Fin n → ℝ) × (Fin M → ℝ) × (Fin M → Fin n → ℝ)) ≃ₗ[ℝ]
      (Fin (n + M * (n + 1)) → ℝ) where
  toFun p := Fin.append p.1 (packExtra p.2.1 p.2.2)
  invFun z :=
    (fun i ↦ z (Fin.castAdd (M * (n + 1)) i),
     unpackLam (fun j ↦ z (Fin.natAdd n j)),
     unpackX (fun j ↦ z (Fin.natAdd n j)))
  map_add' p q := by
    ext idx
    refine Fin.addCases (fun i ↦ by simp) (fun j ↦ ?_) idx
    simp only [Fin.append_right, Pi.add_apply, packExtra]
    cases extraEquiv M n j with
    | mk t var => cases var <;> simp
  map_smul' a p := by
    ext idx
    refine Fin.addCases (fun i ↦ by simp) (fun j ↦ ?_) idx
    simp only [Fin.append_right, Pi.smul_apply, RingHom.id_apply, packExtra]
    cases extraEquiv M n j with
    | mk t var => cases var <;> simp
  left_inv p := by
    rcases p with ⟨y, lam, x⟩
    refine Prod.ext (by ext i; simp) (Prod.ext ?_ ?_)
    · ext t; simp [unpackLam, packExtra]
    · ext t i; simp [unpackX, packExtra]
  right_inv z := by
    ext idx
    refine Fin.addCases (fun i ↦ by simp) (fun j ↦ ?_) idx
    simpa [Fin.append_right] using congr_fun (packExtra_unpack (fun j ↦ z (Fin.natAdd n j))) j

/-- Combined inequality matrix representing `DisjunctiveLifted` in flat coordinates
`Fin (n + M * (n + 1)) → ℝ` as `{z | flatMat *ᵥ z ≤ flatVec}`. -/
private noncomputable def disjFlatMat (A : Matrix (Fin k) (Fin n) ℝ)
    (shift : Fin M → Fin n → ℝ) (ub : Fin M → Fin n → WithTop ℕ)
    (rhs : Fin M → Fin k → ℝ) :
    Matrix (Fin (M * (k + 2 * n + 1)) ⊕ Fin (n + 1) ⊕ Fin (n + 1))
      (Fin (n + M * (n + 1))) ℝ :=
  Matrix.of fun row col ↦
    Fin.addCases
      (fun i ↦ match row with
        | Sum.inl r => disjMatE M k n r i
        | Sum.inr (Sum.inl r) => disjMatE' n r i
        | Sum.inr (Sum.inr r) => -(disjMatE' n r i))
      (fun j ↦ match row with
        | Sum.inl r => disjMatF A ub rhs r j
        | Sum.inr (Sum.inl r) => disjMatF' shift r j
        | Sum.inr (Sum.inr r) => -(disjMatF' shift r j))
      col

private def disjFlatVec (M k n : ℕ) :
    (Fin (M * (k + 2 * n + 1)) ⊕ Fin (n + 1) ⊕ Fin (n + 1)) → ℝ
  | Sum.inl r => disjRhsG M k n r
  | Sum.inr (Sum.inl r) => disjRhsG' n r
  | Sum.inr (Sum.inr r) => -(disjRhsG' n r)

private theorem liftedFlatEquiv_image_disjunctiveLifted (A : Matrix (Fin k) (Fin n) ℝ)
    (shift : Fin M → Fin n → ℝ) (ub : Fin M → Fin n → WithTop ℕ)
    (rhs : Fin M → Fin k → ℝ) :
    (liftedFlatEquiv M n) '' DisjunctiveLifted A shift ub rhs =
      {z | disjFlatMat A shift ub rhs *ᵥ z ≤ disjFlatVec M k n} := by
  ext z
  rw [Set.mem_image]
  have hmul : ∀ (row : Fin (M * (k + 2 * n + 1)) ⊕ Fin (n + 1) ⊕ Fin (n + 1)),
      (disjFlatMat A shift ub rhs *ᵥ z) row =
        let y : Fin n → ℝ := fun i ↦ z (Fin.castAdd (M * (n + 1)) i)
        let u : Fin (M * (n + 1)) → ℝ := fun j ↦ z (Fin.natAdd n j)
        match row with
        | Sum.inl r => (disjMatE M k n *ᵥ y + disjMatF A ub rhs *ᵥ u) r
        | Sum.inr (Sum.inl r) => (disjMatE' n *ᵥ y + disjMatF' shift *ᵥ u) r
        | Sum.inr (Sum.inr r) => -((disjMatE' n *ᵥ y + disjMatF' shift *ᵥ u) r) := by
    intro row
    simp only [mulVec, dotProduct, Fin.sum_univ_add, Pi.add_apply]
    rcases row with r | (r | r)
    · simp [disjFlatMat]
    · simp [disjFlatMat]
    · simp only [disjFlatMat, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, neg_mul,
        Finset.sum_neg_distrib]
      ring
  have hiff : z ∈ {z | disjFlatMat A shift ub rhs *ᵥ z ≤ disjFlatVec M k n} ↔
      let y : Fin n → ℝ := fun i ↦ z (Fin.castAdd (M * (n + 1)) i)
      let u : Fin (M * (n + 1)) → ℝ := fun j ↦ z (Fin.natAdd n j)
      disjMatE M k n *ᵥ y + disjMatF A ub rhs *ᵥ u ≤ disjRhsG M k n ∧
      disjMatE' n *ᵥ y + disjMatF' shift *ᵥ u = disjRhsG' n := by
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      refine ⟨fun r ↦ ?_, funext fun r ↦ ?_⟩
      · simpa [hmul, disjFlatVec] using hz (Sum.inl r)
      · have hle : (disjMatE' n *ᵥ (fun i ↦ z (Fin.castAdd (M * (n + 1)) i)) +
            disjMatF' shift *ᵥ (fun j ↦ z (Fin.natAdd n j))) r ≤ disjRhsG' n r := by
          simpa [hmul, disjFlatVec] using hz (Sum.inr (Sum.inl r))
        have hge : -(disjMatE' n *ᵥ (fun i ↦ z (Fin.castAdd (M * (n + 1)) i)) +
            disjMatF' shift *ᵥ (fun j ↦ z (Fin.natAdd n j))) r ≤ -(disjRhsG' n r) := by
          simpa [hmul, disjFlatVec] using hz (Sum.inr (Sum.inr r))
        linarith
    · rintro ⟨hineq, heq⟩ row
      rcases row with r | (r | r)
      · simpa [hmul, disjFlatVec] using hineq r
      · rw [hmul, disjFlatVec]
        exact le_of_eq (congr_fun heq r)
      · rw [hmul, disjFlatVec]
        exact le_of_eq (congr_arg Neg.neg (congr_fun heq r))
  rw [hiff]
  constructor
  · rintro ⟨⟨y, lam, x⟩, hmem, rfl⟩
    have hpack :
        disjMatE M k n *ᵥ y + disjMatF A ub rhs *ᵥ packExtra lam x ≤ disjRhsG M k n ∧
        disjMatE' n *ᵥ y + disjMatF' shift *ᵥ packExtra lam x = disjRhsG' n := by
      rcases hmem with ⟨hy, hlam1, hlam0, hx0, hub, hAx⟩
      dsimp only at hy hlam1 hlam0 hx0 hub hAx
      have hL : unpackLam (packExtra lam x) = lam := by ext t; simp [unpackLam, packExtra]
      have hX : unpackX (packExtra lam x) = x := by ext t i; simp [unpackX, packExtra]
      refine ⟨fun row ↦ ?_, funext fun row ↦ ?_⟩
      · simp only [disjMatE, zero_mulVec, zero_add, disjRhsG, Pi.zero_apply]
        rw [disjMatF_mulVec_apply, hL, hX]
        cases hrow : ineqEquiv M k n row with
        | mk t kind =>
          dsimp only
          rcases kind with ⟨⟩ | i | i | r
          · linarith [hlam0 t]
          · linarith [hx0 t i]
          · cases hubi : ub t i with
            | top => simp [hubi]
            | coe m =>
              simp only [hubi]
              linarith [hub t i m hubi]
          · have hle := hAx t r
            simp only [Pi.smul_apply, smul_eq_mul] at hle
            linarith
      · rw [disjMatEq_mulVec_apply, hL, hX]
        cases hrow : finSuccEquivOption n row with
        | none => simp [disjRhsG', hrow, hlam1]
        | some i =>
          simp only [disjRhsG', hrow]
          have hyi : y i = ∑ t : Fin M, (x t i + lam t * shift t i) := by
            have := congr_fun hy i
            simpa [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
          linarith
    simpa [liftedFlatEquiv] using hpack
  · rintro ⟨hineq, heq⟩
    refine ⟨(liftedFlatEquiv M n).symm z, ?_, (liftedFlatEquiv M n).apply_symm_apply z⟩
    set y : Fin n → ℝ := fun i ↦ z (Fin.castAdd (M * (n + 1)) i)
    set u : Fin (M * (n + 1)) → ℝ := fun j ↦ z (Fin.natAdd n j)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i
      have hrow := congr_fun heq ((finSuccEquivOption n).symm (some i))
      rw [disjMatEq_mulVec_apply] at hrow
      simp only [Equiv.apply_symm_apply, disjRhsG'] at hrow
      have hsub : y i = ∑ t : Fin M, (unpackX u t i + unpackLam u t * shift t i) := by linarith
      simpa [liftedFlatEquiv, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] using hsub
    · have hrow := congr_fun heq ((finSuccEquivOption n).symm none)
      rw [disjMatEq_mulVec_apply] at hrow
      simpa [liftedFlatEquiv, disjRhsG'] using hrow
    · intro t
      have hrow := hineq ((ineqEquiv M k n).symm (t, Sum.inl ()))
      simp only [disjMatE, zero_mulVec, zero_add, disjRhsG, Pi.zero_apply] at hrow
      rw [disjMatF_mulVec_apply] at hrow
      simp only [Equiv.apply_symm_apply] at hrow
      change 0 ≤ unpackLam u t
      linarith
    · intro t i
      have hrow := hineq ((ineqEquiv M k n).symm (t, Sum.inr (Sum.inl i)))
      simp only [disjMatE, zero_mulVec, zero_add, disjRhsG, Pi.zero_apply] at hrow
      rw [disjMatF_mulVec_apply] at hrow
      simp only [Equiv.apply_symm_apply] at hrow
      change 0 ≤ unpackX u t i
      linarith
    · intro t i m hm
      have hrow := hineq ((ineqEquiv M k n).symm (t, Sum.inr (Sum.inr (Sum.inl i))))
      simp only [disjMatE, zero_mulVec, zero_add, disjRhsG, Pi.zero_apply] at hrow
      rw [disjMatF_mulVec_apply] at hrow
      simp only [Equiv.apply_symm_apply, hm, Nat.cast_id] at hrow
      change unpackX u t i ≤ unpackLam u t * (m : ℝ)
      linarith
    · intro t r
      have hrow := hineq ((ineqEquiv M k n).symm (t, Sum.inr (Sum.inr (Sum.inr r))))
      simp only [disjMatE, zero_mulVec, zero_add, disjRhsG, Pi.zero_apply] at hrow
      rw [disjMatF_mulVec_apply] at hrow
      simp only [Equiv.apply_symm_apply] at hrow
      change (A *ᵥ unpackX u t) r ≤ unpackLam u t * rhs t r
      linarith

/-- Transfer of `extremePoints ℝ` back across a linear equivalence. -/
private theorem mem_extremePoints_of_linearEquiv_image {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) {S : Set E} {x : E}
    (hx : e x ∈ (e '' S).extremePoints ℝ) : x ∈ S.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.2 ⟨?_, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  · obtain ⟨y, hy, hyx⟩ := extremePoints_subset hx
    exact (e.injective hyx) ▸ hy
  · obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hseg' : e x ∈ openSegment ℝ (e x₁) (e x₂) :=
      ⟨a, b, ha, hb, hab, by rw [← map_smul, ← map_smul, ← map_add, hcomb]⟩
    have heq := (mem_extremePoints_iff_left.1 hx).2 _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hseg'
    exact e.injective heq

/-- If `DisjunctiveProj` is nonempty, all shift vectors are nonnegative, and `c ⬝ᵥ ·` is bounded
above on `DisjunctiveProj`, then `DisjunctiveLifted` has an optimal extreme point attaining
`IsGreatest ((c ⬝ᵥ ·) '' DisjunctiveProj) (c ⬝ᵥ p.1)`. -/
theorem exists_isGreatest_extremePoint_disjunctiveLifted
    (A : Matrix (Fin k) (Fin n) ℝ)
    (shift : Fin M → Fin n → ℝ) (ub : Fin M → Fin n → WithTop ℕ)
    (rhs : Fin M → Fin k → ℝ) (c : Fin n → ℝ)
    (hshift : ∀ t i, 0 ≤ shift t i)
    (hne : (DisjunctiveProj A shift ub rhs).Nonempty)
    (hbdd : BddAbove ((c ⬝ᵥ ·) '' DisjunctiveProj A shift ub rhs)) :
    ∃ p ∈ (DisjunctiveLifted A shift ub rhs).extremePoints ℝ,
      IsGreatest ((c ⬝ᵥ ·) '' DisjunctiveProj A shift ub rhs) (c ⬝ᵥ p.1) := by
  let obj : Fin (n + M * (n + 1)) → ℝ := Fin.append c 0
  have hobj_eq : ∀ p : (Fin n → ℝ) × (Fin M → ℝ) × (Fin M → Fin n → ℝ),
      obj ⬝ᵥ liftedFlatEquiv M n p = c ⬝ᵥ p.1 := by
    intro p
    simp [obj, liftedFlatEquiv, dotProduct, Fin.sum_univ_add]
  have himg_eq : (obj ⬝ᵥ ·) '' {z | disjFlatMat A shift ub rhs *ᵥ z ≤ disjFlatVec M k n} =
      (c ⬝ᵥ ·) '' DisjunctiveProj A shift ub rhs := by
    rw [← liftedFlatEquiv_image_disjunctiveLifted]
    ext v
    constructor
    · rintro ⟨z, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p.1, ⟨p.2.1, p.2.2, hp⟩, (hobj_eq p).symm⟩
    · rintro ⟨y, ⟨lam, x, hp⟩, rfl⟩
      exact ⟨liftedFlatEquiv M n (y, lam, x), ⟨(y, lam, x), hp, rfl⟩, hobj_eq (y, lam, x)⟩
  have hne_flat : ({z | disjFlatMat A shift ub rhs *ᵥ z ≤ disjFlatVec M k n}).Nonempty := by
    rw [← liftedFlatEquiv_image_disjunctiveLifted]
    obtain ⟨y, lam, x, hp⟩ := hne
    exact ⟨liftedFlatEquiv M n (y, lam, x), (y, lam, x), hp, rfl⟩
  have hnn_flat : ∀ z, disjFlatMat A shift ub rhs *ᵥ z ≤ disjFlatVec M k n →
      ∀ idx : Fin (n + M * (n + 1)), 0 ≤ z idx := by
    intro z hz idx
    have hzmem : z ∈ (liftedFlatEquiv M n) '' DisjunctiveLifted A shift ub rhs := by
      rw [liftedFlatEquiv_image_disjunctiveLifted]; exact hz
    obtain ⟨⟨y, lam, x⟩, ⟨hy, _, hlam0, hx0, _, _⟩, rfl⟩ := hzmem
    dsimp only at hy hlam0 hx0
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [liftedFlatEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.append_left]
      rw [hy]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun t _ ↦ add_nonneg (hx0 t i) (mul_nonneg (hlam0 t) (hshift t i))
    · simp only [liftedFlatEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.append_right, packExtra]
      cases extraEquiv M n j with
      | mk t var =>
        cases var with
        | none => exact hlam0 t
        | some i => exact hx0 t i
  obtain ⟨zStar, hzStar_ext, hzStar_max⟩ :=
    exists_isGreatest_extremePoint_of_nonneg (disjFlatMat A shift ub rhs) (disjFlatVec M k n)
      obj hne_flat hnn_flat (himg_eq.symm ▸ hbdd)
  rw [← liftedFlatEquiv_image_disjunctiveLifted] at hzStar_ext
  let pStar := (liftedFlatEquiv M n).symm zStar
  have hpStar_eq : liftedFlatEquiv M n pStar = zStar :=
    (liftedFlatEquiv M n).apply_symm_apply zStar
  have hpStar_ext : pStar ∈ (DisjunctiveLifted A shift ub rhs).extremePoints ℝ :=
    mem_extremePoints_of_linearEquiv_image (liftedFlatEquiv M n) (hpStar_eq.symm ▸ hzStar_ext)
  rw [himg_eq] at hzStar_max
  have hval : c ⬝ᵥ pStar.1 = obj ⬝ᵥ zStar := by
    rw [← hpStar_eq, hobj_eq]
  exact ⟨pStar, hpStar_ext, hval ▸ hzStar_max⟩

/-- If `DisjunctiveProj` is nonempty, all shift vectors are nonnegative, and `0 ≤ c`, then
`DisjunctiveLifted` has an optimal extreme point attaining
`IsLeast ((c ⬝ᵥ ·) '' DisjunctiveProj) (c ⬝ᵥ p.1)`. -/
theorem exists_isLeast_extremePoint_disjunctiveLifted
    (A : Matrix (Fin k) (Fin n) ℝ)
    (shift : Fin M → Fin n → ℝ) (ub : Fin M → Fin n → WithTop ℕ)
    (rhs : Fin M → Fin k → ℝ) (c : Fin n → ℝ)
    (hshift : ∀ t i, 0 ≤ shift t i) (hc : ∀ i, 0 ≤ c i)
    (hne : (DisjunctiveProj A shift ub rhs).Nonempty) :
    ∃ p ∈ (DisjunctiveLifted A shift ub rhs).extremePoints ℝ,
      IsLeast ((c ⬝ᵥ ·) '' DisjunctiveProj A shift ub rhs) (c ⬝ᵥ p.1) := by
  have hbdd : BddAbove (((-c) ⬝ᵥ ·) '' DisjunctiveProj A shift ub rhs) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, ⟨lam, x, hy, _, hlam0, hx0, _, _⟩, rfl⟩
    dsimp only at hy hlam0 hx0 ⊢
    rw [neg_dotProduct, neg_nonpos]
    simp only [dotProduct]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) ?_
    rw [hy]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun t _ ↦ add_nonneg (hx0 t i) (mul_nonneg (hlam0 t) (hshift t i))
  obtain ⟨pStar, hpStar_ext, hpStar_max⟩ :=
    exists_isGreatest_extremePoint_disjunctiveLifted A shift ub rhs (-c) hshift hne hbdd
  refine ⟨pStar, hpStar_ext, ⟨pStar.1, ⟨pStar.2.1, pStar.2.2, extremePoints_subset hpStar_ext⟩,
    rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hle : (-c) ⬝ᵥ y ≤ (-c) ⬝ᵥ pStar.1 := hpStar_max.2 ⟨y, hy, rfl⟩
  simp only [neg_dotProduct, neg_le_neg_iff] at hle
  exact hle

end GenericDisjunctiveEngine

section IntegralOptima

variable {k n : ℕ}

/-- Auxiliary lemma: whenever `c ⬝ᵥ ·` is bounded above on `PackingLP A b d` (`0 ≤ A, 0 ≤ b,
0 ≤ c`), the set of integral objective values `(c ⬝ᵥ ·) '' PackingIP A b d` is finite and
nonempty, hence attains a greatest element. -/
theorem exists_isGreatest_packingIP_of_bddAbove {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {c : Fin n → ℝ} {d : Fin n → WithTop ℕ}
    (hA : ∀ r i, 0 ≤ A r i) (hb : ∀ r, 0 ≤ b r) (hc : ∀ i, 0 ≤ c i)
    (hbdd : BddAbove ((c ⬝ᵥ ·) '' PackingLP A b d)) :
    ∃ v : ℝ, IsGreatest ((c ⬝ᵥ ·) '' PackingIP A b d) v := by
  classical
  have hexB : ∀ i : Fin n, ∃ B : ℕ, ∀ x : Fin n → ℝ, x ∈ PackingLP A b d →
      c i ≠ 0 → x i ≤ (B : ℝ) := by
    intro i
    by_cases hci : c i = 0
    · exact ⟨0, fun _ _ h ↦ absurd hci h⟩
    · have hcpos : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm hci)
      cases hdi : d i with
      | coe m =>
        exact ⟨m, fun x hx _ ↦ (withinUpperBound_iff.1 (mem_packingLP_iff.1 hx).2.1) i m hdi⟩
      | top =>
        have hexr : ∃ r : Fin k, 0 < A r i := by
          by_contra h
          push Not at h
          have hA0 : ∀ r : Fin k, A r i = 0 := fun r ↦ le_antisymm (h r) (hA r i)
          obtain ⟨U, hU⟩ := hbdd
          let t : ℝ := (max 0 U + 1) / c i
          have ht0 : 0 ≤ t := div_nonneg (by positivity) hcpos.le
          let w : Fin n → ℝ := fun j ↦ if j = i then t else 0
          have hwmem : w ∈ PackingLP A b d := by
            rw [mem_packingLP_iff]
            refine ⟨fun j ↦ by by_cases hj : j = i <;> simp [w, hj, ht0],
              withinUpperBound_iff.2 fun j m hm ↦ ?_, fun r ↦ ?_⟩
            · by_cases hj : j = i
              · subst hj; simp [hdi] at hm
              · simp [w, hj, Nat.cast_nonneg]
            · simp only [mulVec, dotProduct]
              have hsum : (∑ j : Fin n, A r j * w j) = A r i * t := by
                rw [Finset.sum_eq_single i]
                · simp [w]
                · intro j _ hj; simp [w, hj]
                · simp
              rw [hsum, hA0 r, zero_mul]
              exact hb r
          have hle : c ⬝ᵥ w ≤ U := hU ⟨w, hwmem, rfl⟩
          have hval : c ⬝ᵥ w = max 0 U + 1 := by
            simp only [dotProduct]
            rw [Finset.sum_eq_single i]
            · simp only [w, ↓reduceIte, t]
              field_simp [hcpos.ne']
            · intro j _ hj; simp [w, hj]
            · simp
          linarith [le_max_right (0 : ℝ) U]
        obtain ⟨r, hrpos⟩ := hexr
        refine ⟨⌈b r / A r i⌉₊, fun x hx _ ↦ ?_⟩
        have hxLP := mem_packingLP_iff.1 hx
        have hsum : A r i * x i ≤ (A *ᵥ x) r := by
          simp only [mulVec, dotProduct]
          exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hA r j) (hxLP.1 j)) (Finset.mem_univ i)
        have hxi : x i ≤ b r / A r i := by
          rw [le_div_iff₀ hrpos, mul_comm]
          exact le_trans hsum (hxLP.2.2 r)
        exact le_trans hxi (Nat.le_ceil _)
  choose B hB using hexB
  let box : Set (Fin n → ℕ) := Set.pi Set.univ fun i ↦ Set.Iic (B i)
  have hbox_fin : box.Finite := Set.Finite.pi fun i ↦ Set.finite_Iic (B i)
  have hval_fin : ((c ⬝ᵥ ·) '' PackingIP A b d).Finite := by
    refine (hbox_fin.image (fun g ↦ c ⬝ᵥ natVecToReal g)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxIP := mem_packingIP_iff.1 hx
    have hxLP := mem_packingLP_iff.1 hxIP.2
    obtain ⟨g, rfl⟩ := exists_natVecToReal_eq_of_isIntegralVec_nonneg hxIP.1 hxLP.1
    let g' : Fin n → ℕ := fun i ↦ if c i = 0 then 0 else g i
    refine ⟨g', fun i _ ↦ ?_, ?_⟩
    · by_cases hci : c i = 0
      · simp [g', hci]
      · simp only [g', hci, ↓reduceIte, Set.mem_Iic]
        have hle : (g i : ℝ) ≤ (B i : ℝ) := by
          simpa [natVecToReal_apply] using hB i (natVecToReal g) hxIP.2 hci
        exact_mod_cast hle
    · simp only [dotProduct, natVecToReal_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hci : c i = 0 <;> simp [g', hci]
  have hval_ne : ((c ⬝ᵥ ·) '' PackingIP A b d).Nonempty :=
    ⟨c ⬝ᵥ 0, 0, zero_mem_packingIP hb d, rfl⟩
  obtain ⟨v, hv, hmax⟩ := hval_fin.toFinset.exists_max_image id (by simpa using hval_ne)
  exact ⟨v, hval_fin.mem_toFinset.1 hv, fun u hu ↦ hmax u (hval_fin.mem_toFinset.2 hu)⟩

end IntegralOptima

end Papers.arxiv_1005_3324
