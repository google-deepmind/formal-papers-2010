module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandru Popa, "Uniform Model of Geometric Spaces", arXiv:1011.0706v1,
https://arxiv.org/abs/1011.0706v1. Original paper copyright (c) 2010 Alexandru Popa, licensed under
CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Cayley–Klein Spaces, Vector Products, Projective Unit Ball, and Generalized Orthogonal Group

Foundational definitions and invariance theorems for Alexandru Popa's uniform model of
$n$-dimensional Cayley–Klein geometric spaces (`arXiv:1011.0706v1`, Section 1), parameterized by
characteristics $k_1, \dots, k_n \in \{-1, 0, 1\}$, cumulative weights $K_i = \prod_{j=1}^i k_j$,
dot product $x \odot y$, symbolically cancelled cross product $x \otimes y$, projective unit ball
$\mathbb{B}^n \subset \mathbb{PR}^n$, and generalized orthogonal subgroup of
$\mathrm{GL}_{n+1}(\mathbb{R})$.

## Main declarations

- `Papers.arxiv_1011_0706.IsCharTuple`, `Papers.arxiv_1011_0706.isCharTuple_iff`,
  `Papers.arxiv_1011_0706.IsCharTuple.sq_or_zero`.
- `Papers.arxiv_1011_0706.cumChar`, `Papers.arxiv_1011_0706.relChar`,
  `Papers.arxiv_1011_0706.cumChar_zero`,
  `Papers.arxiv_1011_0706.cumChar_succ`, `Papers.arxiv_1011_0706.cumChar_castSucc`,
  `Papers.arxiv_1011_0706.relChar_self`,
  `Papers.arxiv_1011_0706.relChar_zero_left`, `Papers.arxiv_1011_0706.relChar_mul_relChar`,
  `Papers.arxiv_1011_0706.cumChar_eq_cumChar_mul_relChar`,
  `Papers.arxiv_1011_0706.relChar_sq_eq_one_of_ne_zero`.
- `Papers.arxiv_1011_0706.vecDot`, `Papers.arxiv_1011_0706.vecDotBilin`,
  `Papers.arxiv_1011_0706.vecCrossSq`, `Papers.arxiv_1011_0706.vecCross`,
  `Papers.arxiv_1011_0706.vecCrossSq_eq_div_of_ne_zero`,
  `Papers.arxiv_1011_0706.vecDot_sq_add_mul_vecCrossSq`,
  `Papers.arxiv_1011_0706.vecDot_sq_add_mul_vecCross_sq`,
  `Papers.arxiv_1011_0706.vecCrossSq_nonneg_of_nonneg`,
  `Papers.arxiv_1011_0706.vecCrossSq_nonneg_of_unit_hyperbolic`.
- `Papers.arxiv_1011_0706.unitBall`, `Papers.arxiv_1011_0706.mem_unitBall_iff`,
  `Papers.arxiv_1011_0706.mem_unitBall_mk_iff`,
  `Papers.arxiv_1011_0706.eq_or_eq_neg_of_mk_eq_mk_of_vecDot_eq_one`,
  `Papers.arxiv_1011_0706.abs_vecDot_eq_of_mk_eq_mk`,
  `Papers.arxiv_1011_0706.vecCrossSq_eq_of_mk_eq_mk`,
  `Papers.arxiv_1011_0706.vecCross_eq_of_mk_eq_mk`.
- `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal`,
  `Papers.arxiv_1011_0706.isGeneralizedOrthogonal_iff_of_ne_zero`,
  `Papers.arxiv_1011_0706.isGeneralizedOrthogonal_one`,
  `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.mul`,
  `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.det_sq_eq_one`,
  `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.inv`,
  `Papers.arxiv_1011_0706.generalizedOrthogonalGroup`,
  `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.vecDot_mulVec`,
  `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.vecCrossSq_mulVec`,
  `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.vecCross_mulVec`,
  `Papers.arxiv_1011_0706.IsGeneralizedOrthogonal.map_mem_unitBall`.

## Source correspondence

- Section 1, Eqs. (1)–(4) & Footnote 1 (`main.tex` lines 58–92, 122–126, 160–161).

## Formalization notes

Footnote 1's symbolic cancellation of vanishing characteristics $k_u = 0$ in Eqs. (3) and (4) is
modeled directly via interval products `relChar` and block lower-triangular vanishing conditions.
-/

public section

noncomputable section

namespace Papers.arxiv_1011_0706

open scoped Matrix

variable {n : ℕ}

/-! ### 1. Characteristic tuples, cumulative products, and relative products -/

/-- Predicate that $k : \mathrm{Fin}\,n \to \mathbb{R}$ has entries in $\{-1, 0, 1\}$. -/
def IsCharTuple (k : Fin n → ℝ) : Prop := ∀ i : Fin n, k i ∈ ({-1, 0, 1} : Set ℝ)

theorem isCharTuple_def (k : Fin n → ℝ) :
    IsCharTuple k ↔ ∀ i : Fin n, k i ∈ ({-1, 0, 1} : Set ℝ) := by rfl

@[simp, grind =] theorem isCharTuple_iff {k : Fin n → ℝ} :
    IsCharTuple k ↔ ∀ i : Fin n, k i = -1 ∨ k i = 0 ∨ k i = 1 := by simp [IsCharTuple]

/-- Every entry of a characteristic tuple satisfies $k_i^2 = 1$ or $k_i = 0$. -/
theorem IsCharTuple.sq_or_zero {k : Fin n → ℝ} (hk : IsCharTuple k) (i : Fin n) :
    k i ^ 2 = 1 ∨ k i = 0 := by rcases isCharTuple_iff.mp hk i with h | h | h <;> simp [h]

/-- Every nonzero entry of a characteristic tuple has square equal to $1$. -/
theorem IsCharTuple.sq_eq_one_of_ne_zero {k : Fin n → ℝ} (hk : IsCharTuple k) {i : Fin n}
    (hi : k i ≠ 0) : k i ^ 2 = 1 := (hk.sq_or_zero i).resolve_right hi

/-- Dropping the first entry of a characteristic tuple preserves `IsCharTuple`. -/
theorem IsCharTuple.tail {k : Fin (n + 1) → ℝ} (hk : IsCharTuple k) :
    IsCharTuple (Fin.tail k) := fun i ↦ hk i.succ

/-- Cumulative product $K_i = \prod_{j < i} k_j$ for $i \in \mathrm{Fin}\,(n + 1)$. -/
def cumChar (k : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∏ j : Fin n, if (j : ℕ) < (i : ℕ) then k j else 1

theorem cumChar_def (k : Fin n → ℝ) (i : Fin (n + 1)) :
    cumChar k i = ∏ j : Fin n, if (j : ℕ) < (i : ℕ) then k j else 1 := by rfl

@[simp, grind =] theorem cumChar_zero (k : Fin n → ℝ) : cumChar k 0 = 1 := by simp [cumChar]

/-- Stepping $i$ to $i + 1$ multiplies the cumulative characteristic product by $k_i$. -/
theorem cumChar_succ (k : Fin n → ℝ) (i : Fin n) :
    cumChar k i.succ = cumChar k i.castSucc * k i := by
  have hsplit : ∀ j : Fin n, (if (j : ℕ) < (i.succ : ℕ) then k j else 1) =
      (if (j : ℕ) < (i : ℕ) then k j else 1) * (if j = i then k j else 1) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · have hjne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
      simp only [Fin.val_succ, hji, ↓reduceIte]; split_ifs <;> first | omega | ring
  simp_rw [cumChar, Fin.val_castSucc, hsplit, Finset.prod_mul_distrib]; simp

/-- Evaluating `cumChar` at `i.castSucc` agrees with `cumChar` of the initial $n$-tuple. -/
theorem cumChar_castSucc (k : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    cumChar k i.castSucc = cumChar (Fin.init k) i := by
  rw [cumChar, Fin.prod_univ_castSucc]
  have hlast : ¬ n < (i : ℕ) := Nat.not_lt.mpr (Nat.le_of_lt_succ i.isLt)
  simp [cumChar, Fin.init, hlast]

private lemma cumChar_succ' (k : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    cumChar k i.succ = k 0 * cumChar (Fin.tail k) i := by
  rw [cumChar, Fin.prod_univ_succ]; simp [cumChar, Fin.tail]

/-- Relative characteristic product $\kappa(a, b) = \prod_{a \le j < b} k_j$. -/
def relChar (k : Fin n → ℝ) (a b : Fin (n + 1)) : ℝ :=
  ∏ j : Fin n, if (a : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (b : ℕ) then k j else 1

theorem relChar_def (k : Fin n → ℝ) (a b : Fin (n + 1)) :
    relChar k a b = ∏ j : Fin n, if (a : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (b : ℕ) then k j else 1 := by rfl

@[simp, grind =] theorem relChar_self (k : Fin n → ℝ) (a : Fin (n + 1)) : relChar k a a = 1 := by
  refine Finset.prod_eq_one fun j _ ↦ ?_; split_ifs with h <;> [omega; rfl]

@[simp, grind =] theorem relChar_zero_left (k : Fin n → ℝ) (b : Fin (n + 1)) :
    relChar k 0 b = cumChar k b := by simp [relChar, cumChar]

private lemma relChar_succ_succ (k : Fin (n + 1) → ℝ) (a b : Fin (n + 1)) :
    relChar k a.succ b.succ = relChar (Fin.tail k) a b := by
  rw [relChar, Fin.prod_univ_succ]; simp [relChar, Fin.tail, Fin.val_succ]

/-- Multiplicativity of `relChar` across ordered endpoints $a \le b \le c$. -/
theorem relChar_mul_relChar (k : Fin n → ℝ) {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b ≤ c) :
    relChar k a b * relChar k b c = relChar k a c := by
  rw [relChar, relChar, relChar, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hab' : (a : ℕ) ≤ (b : ℕ) := hab; have hbc' : (b : ℕ) ≤ (c : ℕ) := hbc
  split_ifs <;> first | omega | ring

/-- Factorization $K_b = K_a \cdot \kappa(a, b)$ for $a \le b$. -/
theorem cumChar_eq_cumChar_mul_relChar (k : Fin n → ℝ) {a b : Fin (n + 1)} (hab : a ≤ b) :
    cumChar k b = cumChar k a * relChar k a b := by
  rw [← relChar_zero_left k b, ← relChar_zero_left k a, relChar_mul_relChar k (Fin.zero_le a) hab]

/-- Characterization of when `relChar k a b` is nonzero. -/
theorem relChar_ne_zero_iff {k : Fin n → ℝ} {a b : Fin (n + 1)} :
    relChar k a b ≠ 0 ↔ ∀ j : Fin n, (a : ℕ) ≤ (j : ℕ) → (j : ℕ) < (b : ℕ) → k j ≠ 0 := by
  rw [relChar, Finset.prod_ne_zero_iff]
  refine ⟨fun h j haj hjb ↦ by simpa [haj, hjb] using h j (Finset.mem_univ j), fun h j _ ↦ ?_⟩
  split_ifs with hj <;> [exact h j hj.1 hj.2; exact one_ne_zero]

/-- Any nonzero relative characteristic product of a characteristic tuple has square $1$. -/
theorem relChar_sq_eq_one_of_ne_zero {k : Fin n → ℝ} (hk : IsCharTuple k) {a b : Fin (n + 1)}
    (h : relChar k a b ≠ 0) : relChar k a b ^ 2 = 1 := by
  have hne := relChar_ne_zero_iff.mp h
  rw [relChar, ← Finset.prod_pow]; refine Finset.prod_eq_one fun j _ ↦ ?_
  split_ifs with hj <;> [exact hk.sq_eq_one_of_ne_zero (hne j hj.1 hj.2); norm_num]

private lemma cumChar_nonneg {k : Fin n → ℝ} (hk : ∀ j : Fin n, 0 ≤ k j) (i : Fin (n + 1)) :
    0 ≤ cumChar k i :=
  Finset.prod_nonneg fun j _ ↦ by split_ifs <;> [exact hk j; exact zero_le_one]

private lemma relChar_nonneg {k : Fin n → ℝ} {a : Fin (n + 1)}
    (hk : ∀ j : Fin n, (a : ℕ) ≤ (j : ℕ) → 0 ≤ k j) (b : Fin (n + 1)) : 0 ≤ relChar k a b :=
  Finset.prod_nonneg fun j _ ↦ by split_ifs with hj <;> [exact hk j hj.1; exact zero_le_one]

/-! ### 2. Vector dot product, cross product, and Lagrange identity -/

/-- Weighted Cayley–Klein dot product $x \odot y = \sum_{i=0}^n K_i x_i y_i$. -/
def vecDot (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), cumChar k i * (x i * y i)

theorem vecDot_def (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    vecDot k x y = ∑ i : Fin (n + 1), cumChar k i * (x i * y i) := by rfl

/-- Symmetry of the Cayley–Klein vector dot product. -/
theorem vecDot_symm (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) : vecDot k x y = vecDot k y x := by
  simp only [vecDot, mul_comm (x _) (y _)]

@[simp, grind =] theorem vecDot_add_left (k : Fin n → ℝ) (x y z : Fin (n + 1) → ℝ) :
    vecDot k (x + y) z = vecDot k x z + vecDot k y z := by
  simp only [vecDot, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem vecDot_add_right (k : Fin n → ℝ) (x y z : Fin (n + 1) → ℝ) :
    vecDot k x (y + z) = vecDot k x y + vecDot k x z := by
  rw [vecDot_symm, vecDot_add_left, vecDot_symm k y x, vecDot_symm k z x]

@[simp, grind =] theorem vecDot_smul_left (k : Fin n → ℝ) (c : ℝ) (x y : Fin (n + 1) → ℝ) :
    vecDot k (c • x) y = c * vecDot k x y := by
  simp only [vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem vecDot_smul_right (k : Fin n → ℝ) (c : ℝ) (x y : Fin (n + 1) → ℝ) :
    vecDot k x (c • y) = c * vecDot k x y := by rw [vecDot_symm, vecDot_smul_left, vecDot_symm]

@[simp, grind =] theorem vecDot_zero_left (k : Fin n → ℝ) (y : Fin (n + 1) → ℝ) :
    vecDot k 0 y = 0 := by simp [vecDot]

@[simp, grind =] theorem vecDot_zero_right (k : Fin n → ℝ) (x : Fin (n + 1) → ℝ) :
    vecDot k x 0 = 0 := by simp [vecDot]

@[simp, grind =] theorem vecDot_neg_left (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    vecDot k (-x) y = -vecDot k x y := by simpa using vecDot_smul_left k (-1) x y

@[simp, grind =] theorem vecDot_neg_right (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    vecDot k x (-y) = -vecDot k x y := by simpa using vecDot_smul_right k (-1) x y

/-- The Cayley–Klein dot product bundled as a symmetric $\mathbb{R}$-bilinear form. -/
def vecDotBilin (k : Fin n → ℝ) : LinearMap.BilinForm ℝ (Fin (n + 1) → ℝ) :=
  LinearMap.mk₂ ℝ (vecDot k) (vecDot_add_left k) (vecDot_smul_left k)
    (vecDot_add_right k) (vecDot_smul_right k)

@[simp, grind =] theorem vecDotBilin_apply (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    vecDotBilin k x y = vecDot k x y := by rfl

/-- `vecDotBilin k` is a symmetric bilinear form. -/
theorem isSymm_vecDotBilin (k : Fin n → ℝ) : (vecDotBilin k).IsSymm := ⟨vecDot_symm k⟩

/-- Symbolically cancelled squared Cayley–Klein cross product on $\mathbb{R}^{n+1}$. -/
def vecCrossSq (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) : ℝ :=
  if hn : 0 < n then ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
    if i < j then cumChar k i * relChar k ⟨1, Nat.succ_lt_succ hn⟩ j * (x i * y j - x j * y i) ^ 2
    else 0 else 0

theorem vecCrossSq_def (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    vecCrossSq k x y = if hn : 0 < n then ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      if i < j then cumChar k i * relChar k ⟨1, Nat.succ_lt_succ hn⟩ j * (x i * y j - x j * y i) ^ 2
      else 0 else 0 := by rfl

/-- Cayley–Klein vector cross product $x \otimes y = \sqrt{\mathrm{vecCrossSq}\,k\,x\,y}$. -/
def vecCross (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) : ℝ := Real.sqrt (vecCrossSq k x y)

theorem vecCross_def (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    vecCross k x y = Real.sqrt (vecCrossSq k x y) := by rfl

@[simp, grind =] theorem vecCrossSq_self (k : Fin n → ℝ) (x : Fin (n + 1) → ℝ) :
    vecCrossSq k x x = 0 := by
  rw [vecCrossSq]; split_ifs
  · exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> ring
  · rfl

/-- Symmetry of `vecCrossSq`. -/
theorem vecCrossSq_symm (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    vecCrossSq k x y = vecCrossSq k y x := by
  simp only [vecCrossSq]; split_ifs
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs <;> [ring; rfl]
  · rfl

/-- Quadratic scaling of `vecCrossSq` in the first vector argument. -/
theorem vecCrossSq_smul_left (k : Fin n → ℝ) (c : ℝ) (x y : Fin (n + 1) → ℝ) :
    vecCrossSq k (c • x) y = c ^ 2 * vecCrossSq k x y := by
  simp only [vecCrossSq, Pi.smul_apply, smul_eq_mul]; split_ifs
  · simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  · ring

/-- Quadratic scaling of `vecCrossSq` in the second vector argument. -/
theorem vecCrossSq_smul_right (k : Fin n → ℝ) (c : ℝ) (x y : Fin (n + 1) → ℝ) :
    vecCrossSq k x (c • y) = c ^ 2 * vecCrossSq k x y := by
  rw [vecCrossSq_symm, vecCrossSq_smul_left, vecCrossSq_symm]

@[simp, grind =] theorem vecCrossSq_neg_left (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    vecCrossSq k (-x) y = vecCrossSq k x y := by simpa using vecCrossSq_smul_left k (-1) x y

@[simp, grind =] theorem vecCrossSq_neg_right (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    vecCrossSq k x (-y) = vecCrossSq k x y := by simpa using vecCrossSq_smul_right k (-1) x y

@[simp, grind =] theorem vecCross_neg_left (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    vecCross k (-x) y = vecCross k x y := by simp [vecCross]

@[simp, grind =] theorem vecCross_neg_right (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    vecCross k x (-y) = vecCross k x y := by simp [vecCross]

private lemma mul_vecCrossSq_eq_sum (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    (if hn : 0 < n then k ⟨0, hn⟩ else 0) * vecCrossSq k x y =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i < j then cumChar k i * cumChar k j * (x i * y j - x j * y i) ^ 2 else 0 := by
  by_cases hn : 0 < n
  · have hc1 : cumChar k ⟨1, Nat.succ_lt_succ hn⟩ = k ⟨0, hn⟩ := by
      have heq : (⟨1, Nat.succ_lt_succ hn⟩ : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).succ := rfl
      have h0 : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
      rw [heq, cumChar_succ, h0, cumChar_zero, one_mul]
    simp only [hn, ↓reduceDIte, vecCrossSq]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · have hj1 : (⟨1, Nat.succ_lt_succ hn⟩ : Fin (n + 1)) ≤ j :=
        Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hij)
      rw [cumChar_eq_cumChar_mul_relChar k hj1, hc1]; ring
    · ring
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn; simp

/-- When $k_1 \ne 0$, `vecCrossSq` equals the uncancelled sum divided by $k_1$. -/
theorem vecCrossSq_eq_div_of_ne_zero {k : Fin n → ℝ} (hn : 0 < n) (hk₀ : k ⟨0, hn⟩ ≠ 0)
    (x y : Fin (n + 1) → ℝ) :
    vecCrossSq k x y =
      (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        if i < j then cumChar k i * cumChar k j * (x i * y j - x j * y i) ^ 2 else 0) /
        k ⟨0, hn⟩ := by
  rw [eq_div_iff hk₀, mul_comm]; simpa [hn] using mul_vecCrossSq_eq_sum k x y

private lemma weighted_lagrange_sum {m : ℕ} (w x y : Fin m → ℝ) :
    (∑ i : Fin m, w i * (x i * y i)) ^ 2 +
      (∑ i : Fin m, ∑ j : Fin m, if i < j then w i * w j * (x i * y j - x j * y i) ^ 2 else 0) =
      (∑ i : Fin m, w i * (x i * x i)) * (∑ j : Fin m, w j * (y j * y j)) := by
  let f : Fin m → Fin m → ℝ := fun i j ↦ w i * w j * (x i * y j - x j * y i) ^ 2
  have hsplit : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) :=
    fun i j ↦ by rcases lt_trichotomy i j with hij | rfl | hji <;>
      [simp [hij, asymm hij]; simp [f]; simp [hji, asymm hji]]
  have hswap : (∑ i, ∑ j, if j < i then f i j else 0) = ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> [ (simp only [f]; ring); rfl]
  have hdouble : 2 * (∑ i, ∑ j, if i < j then f i j else 0) = ∑ i, ∑ j, f i j := by
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j]
    simp_rw [Finset.sum_add_distrib]; linarith [hswap]
  let g : Fin m → Fin m → ℝ := fun i j ↦ w i * w j * (x i ^ 2 * y j ^ 2 - x i * y i * x j * y j)
  have hdiff1 : (∑ i, w i * (x i * x i)) * (∑ j, w j * (y j * y j)) -
      (∑ i, w i * (x i * y i)) ^ 2 = ∑ i, ∑ j, g i j := by
    rw [sq, Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [g]; ring
  have hdiff2 : 2 * (∑ i, ∑ j, g i j) = ∑ i, ∑ j, f i j := by
    have hfg : ∀ i j, f i j = g i j + g j i := fun i j ↦ by simp only [f, g]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hfg i j]
    simp_rw [Finset.sum_add_distrib]; rw [← Finset.sum_comm (f := fun j i ↦ g j i)]; ring
  linarith

/-- Universal Cayley–Klein Lagrange identity
$(x \odot y)^2 + k_1 \, \mathrm{vecCrossSq}(k, x, y) = (x \odot x)(y \odot y)$. -/
theorem vecDot_sq_add_mul_vecCrossSq (k : Fin n → ℝ) (x y : Fin (n + 1) → ℝ) :
    vecDot k x y ^ 2 + (if hn : 0 < n then k ⟨0, hn⟩ else 0) * vecCrossSq k x y =
      vecDot k x x * vecDot k y y := by
  rw [mul_vecCrossSq_eq_sum, vecDot, vecDot, vecDot]; exact weighted_lagrange_sum (cumChar k) x y

/-- Cayley–Klein Lagrange identity in terms of $(x \otimes y)^2$ when `0 ≤ vecCrossSq k x y`. -/
theorem vecDot_sq_add_mul_vecCross_sq (k : Fin n → ℝ) {x y : Fin (n + 1) → ℝ}
    (h : 0 ≤ vecCrossSq k x y) :
    vecDot k x y ^ 2 + (if hn : 0 < n then k ⟨0, hn⟩ else 0) * vecCross k x y ^ 2 =
      vecDot k x x * vecDot k y y := by
  rw [vecCross, Real.sq_sqrt h, vecDot_sq_add_mul_vecCrossSq]

/-- When all characteristics are non-negative, `vecCrossSq k x y` is non-negative. -/
theorem vecCrossSq_nonneg_of_nonneg {k : Fin n → ℝ} (hk : ∀ i : Fin n, 0 ≤ k i)
    (x y : Fin (n + 1) → ℝ) : 0 ≤ vecCrossSq k x y := by
  rw [vecCrossSq]; split_ifs with hn
  · refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs <;> [exact mul_nonneg (mul_nonneg (cumChar_nonneg hk i)
      (relChar_nonneg (fun r _ ↦ hk r) j)) (sq_nonneg _); exact le_rfl]
  · exact le_rfl

/-- For any space with $k_j \ge 0$ for all $j \ge 1$ (including hyperbolic, Euclidean, and elliptic
spaces), `vecCrossSq k x y` is non-negative for all unit vectors $x \odot x = y \odot y = 1$. -/
theorem vecCrossSq_nonneg_of_unit_hyperbolic {k : Fin n → ℝ}
    (hk : ∀ i : Fin n, 0 < (i : ℕ) → 0 ≤ k i)
    {x y : Fin (n + 1) → ℝ} (hx : vecDot k x x = 1) (hy : vecDot k y y = 1) :
    0 ≤ vecCrossSq k x y := by
  by_cases hn : 0 < n
  · by_cases hk0 : 0 ≤ k ⟨0, hn⟩
    · refine vecCrossSq_nonneg_of_nonneg (fun i ↦ ?_) x y
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
      · have hi_eq : i = ⟨0, hn⟩ := Fin.ext hi0; rwa [hi_eq]
      · exact hk i hipos
    · push Not at hk0; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      let w : Fin (m + 1) → ℝ := fun j ↦ -cumChar k j.succ
      have hw : ∀ j : Fin (m + 1), 0 ≤ w j := fun j ↦ by
        have hk0' : k 0 < 0 := hk0; dsimp only [w]; rw [cumChar_succ']
        nlinarith [cumChar_nonneg (k := Fin.tail k) (fun r ↦ hk r.succ (Nat.succ_pos _)) j]
      have hdot : ∀ u v : Fin (m + 2) → ℝ,
          vecDot k u v = u 0 * v 0 - ∑ j, w j * (u j.succ * v j.succ) := fun u v ↦ by
        rw [vecDot, Fin.sum_univ_succ, cumChar_zero, one_mul]
        simp only [w, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg, neg_neg]
      set Sx := ∑ j, w j * (x j.succ * x j.succ); set Sy := ∑ j, w j * (y j.succ * y j.succ)
      set P := ∑ j, w j * (x j.succ * y j.succ)
      have hx0 : x 0 ^ 2 = 1 + Sx := by linarith [hdot x x, hx, sq (x 0)]
      have hy0 : y 0 ^ 2 = 1 + Sy := by linarith [hdot y y, hy, sq (y 0)]
      have hCS : P ^ 2 ≤ Sx * Sy := by
        have hlag := weighted_lagrange_sum w (fun j ↦ x j.succ) (fun j ↦ y j.succ)
        have hrem : 0 ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            if i < j then w i * w j * (x i.succ * y j.succ - x j.succ * y i.succ) ^ 2 else 0 :=
          Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
            split_ifs <;> [exact mul_nonneg (mul_nonneg (hw i) (hw j)) (sq_nonneg _); exact le_rfl]
        linarith
      have hSx0 : 0 ≤ Sx := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (mul_self_nonneg _)
      have hSy0 : 0 ≤ Sy := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j) (mul_self_nonneg _)
      have h2P : 2 * |P| ≤ Sx + Sy := by
        have : (2 * |P|) ^ 2 ≤ (Sx + Sy) ^ 2 := by nlinarith [sq_abs P, sq_nonneg (Sx - Sy)]
        nlinarith [abs_nonneg P]
      have hxy_sq : (1 + |P|) ^ 2 ≤ (x 0 * y 0) ^ 2 := by
        have : (1 + Sx) * (1 + Sy) = (x 0 * y 0) ^ 2 := by rw [← hx0, ← hy0]; ring
        nlinarith [sq_abs P]
      have habs_xy : 1 + |P| ≤ |x 0 * y 0| :=
        by simpa [abs_of_nonneg (by positivity : 0 ≤ 1 + |P|)] using sq_le_sq.mp hxy_sq
      have hge : 1 ≤ |vecDot k x y| := by
        rw [hdot x y]; linarith [abs_sub_abs_le_abs_sub (x 0 * y 0) P]
      have hdot_ge : 1 ≤ vecDot k x y ^ 2 :=
        by simpa using sq_le_sq.mpr (by simpa using hge : |1| ≤ |vecDot k x y|)
      have hlag := vecDot_sq_add_mul_vecCrossSq k x y
      simp only [hn, ↓reduceDIte, hx, hy, mul_one] at hlag
      have hk0' : k 0 < 0 := hk0; nlinarith
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn; simp [vecCrossSq]

/-! ### 3. Projective unit ball $\mathbb{B}^n \subset \mathbb{PR}^n$ -/

/-- The Cayley–Klein unit ball $\mathbb{B}^n$ in real projective space, consisting of points
admitting a representative $v \ne 0$ with $v \odot v = 1$. -/
def unitBall (k : Fin n → ℝ) : Set (Projectivization ℝ (Fin (n + 1) → ℝ)) :=
  {p | ∃ (v : Fin (n + 1) → ℝ) (hv : v ≠ 0), p = Projectivization.mk ℝ v hv ∧ vecDot k v v = 1}

theorem unitBall_def (k : Fin n → ℝ) :
    unitBall k = {p | ∃ (v : Fin (n + 1) → ℝ) (hv : v ≠ 0),
      p = Projectivization.mk ℝ v hv ∧ vecDot k v v = 1} := by rfl

@[grind =] theorem mem_unitBall_iff {k : Fin n → ℝ} {p : Projectivization ℝ (Fin (n + 1) → ℝ)} :
    p ∈ unitBall k ↔
      ∃ (v : Fin (n + 1) → ℝ) (hv : v ≠ 0), p = Projectivization.mk ℝ v hv ∧ vecDot k v v = 1 := by
  rfl

/-- A projective point `[v]` belongs to `unitBall k` if and only if $0 < v \odot v$. -/
@[simp, grind =] theorem mem_unitBall_mk_iff {k : Fin n → ℝ} {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    Projectivization.mk ℝ v hv ∈ unitBall k ↔ 0 < vecDot k v v := by
  constructor
  · rintro ⟨w, hw, hmk, hw1⟩
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℝ v w hv hw).mp hmk
    rw [Units.smul_def] at ha; rw [← ha, vecDot_smul_left, vecDot_smul_right, hw1, mul_one]
    exact mul_self_pos.mpr a.ne_zero
  · intro hpos
    have hrt : Real.sqrt (vecDot k v v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    let w : Fin (n + 1) → ℝ := (Real.sqrt (vecDot k v v))⁻¹ • v
    have hw : w ≠ 0 := smul_ne_zero (inv_ne_zero hrt) hv
    refine ⟨w, hw, (Projectivization.mk_eq_mk_iff' ℝ v w hv hw).mpr
      ⟨Real.sqrt (vecDot k v v), by simp [w, smul_smul, mul_inv_cancel₀ hrt]⟩, ?_⟩
    simp only [w, vecDot_smul_left, vecDot_smul_right]
    have hsq := Real.mul_self_sqrt (le_of_lt hpos)
    calc (Real.sqrt (vecDot k v v))⁻¹ * ((Real.sqrt (vecDot k v v))⁻¹ * vecDot k v v)
        = (Real.sqrt (vecDot k v v) * Real.sqrt (vecDot k v v))⁻¹ * vecDot k v v := by ring
      _ = 1 := by rw [hsq, inv_mul_cancel₀ (ne_of_gt hpos)]

/-- Unit representatives of the same projective point in `unitBall k` are unique up to sign. -/
theorem eq_or_eq_neg_of_mk_eq_mk_of_vecDot_eq_one {k : Fin n → ℝ} {v w : Fin (n + 1) → ℝ}
    {hv : v ≠ 0} {hw : w ≠ 0} (hp : Projectivization.mk ℝ v hv = Projectivization.mk ℝ w hw)
    (hv₁ : vecDot k v v = 1) (hw₁ : vecDot k w w = 1) : v = w ∨ v = -w := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ v w hv hw).mp hp
  rw [← ha, vecDot_smul_left, vecDot_smul_right, hw₁, mul_one, ← sq] at hv₁
  rcases sq_eq_one_iff.mp hv₁ with rfl | rfl <;>
    [exact Or.inl (by simpa using ha.symm); exact Or.inr (by simpa using ha.symm)]

/-- Projective invariance of $|u \odot v|$ across unit representatives of projective points. -/
theorem abs_vecDot_eq_of_mk_eq_mk {k : Fin n → ℝ}
    {u₁ u₂ v₁ v₂ : Fin (n + 1) → ℝ} {hu₁ : u₁ ≠ 0} {hu₂ : u₂ ≠ 0} {hv₁ : v₁ ≠ 0} {hv₂ : v₂ ≠ 0}
    (hu : Projectivization.mk ℝ u₁ hu₁ = Projectivization.mk ℝ u₂ hu₂)
    (hv : Projectivization.mk ℝ v₁ hv₁ = Projectivization.mk ℝ v₂ hv₂)
    (hu₁_u : vecDot k u₁ u₁ = 1) (hu₂_u : vecDot k u₂ u₂ = 1)
    (hv₁_u : vecDot k v₁ v₁ = 1) (hv₂_u : vecDot k v₂ v₂ = 1) :
    |vecDot k u₁ v₁| = |vecDot k u₂ v₂| := by
  rcases eq_or_eq_neg_of_mk_eq_mk_of_vecDot_eq_one hu hu₁_u hu₂_u with rfl | rfl <;>
    rcases eq_or_eq_neg_of_mk_eq_mk_of_vecDot_eq_one hv hv₁_u hv₂_u with rfl | rfl <;> simp

/-- Projective invariance of `vecCrossSq` across unit representatives of projective points. -/
theorem vecCrossSq_eq_of_mk_eq_mk {k : Fin n → ℝ}
    {u₁ u₂ v₁ v₂ : Fin (n + 1) → ℝ} {hu₁ : u₁ ≠ 0} {hu₂ : u₂ ≠ 0} {hv₁ : v₁ ≠ 0} {hv₂ : v₂ ≠ 0}
    (hu : Projectivization.mk ℝ u₁ hu₁ = Projectivization.mk ℝ u₂ hu₂)
    (hv : Projectivization.mk ℝ v₁ hv₁ = Projectivization.mk ℝ v₂ hv₂)
    (hu₁_u : vecDot k u₁ u₁ = 1) (hu₂_u : vecDot k u₂ u₂ = 1)
    (hv₁_u : vecDot k v₁ v₁ = 1) (hv₂_u : vecDot k v₂ v₂ = 1) :
    vecCrossSq k u₁ v₁ = vecCrossSq k u₂ v₂ := by
  rcases eq_or_eq_neg_of_mk_eq_mk_of_vecDot_eq_one hu hu₁_u hu₂_u with rfl | rfl <;>
    rcases eq_or_eq_neg_of_mk_eq_mk_of_vecDot_eq_one hv hv₁_u hv₂_u with rfl | rfl <;> simp

/-- Projective invariance of `vecCross` across unit representatives of projective points. -/
theorem vecCross_eq_of_mk_eq_mk {k : Fin n → ℝ}
    {u₁ u₂ v₁ v₂ : Fin (n + 1) → ℝ} {hu₁ : u₁ ≠ 0} {hu₂ : u₂ ≠ 0} {hv₁ : v₁ ≠ 0} {hv₂ : v₂ ≠ 0}
    (hu : Projectivization.mk ℝ u₁ hu₁ = Projectivization.mk ℝ u₂ hu₂)
    (hv : Projectivization.mk ℝ v₁ hv₁ = Projectivization.mk ℝ v₂ hv₂)
    (hu₁_u : vecDot k u₁ u₁ = 1) (hu₂_u : vecDot k u₂ u₂ = 1)
    (hv₁_u : vecDot k v₁ v₁ = 1) (hv₂_u : vecDot k v₂ v₂ = 1) :
    vecCross k u₁ v₁ = vecCross k u₂ v₂ := by
  rw [vecCross, vecCross, vecCrossSq_eq_of_mk_eq_mk hu hv hu₁_u hu₂_u hv₁_u hv₂_u]

/-! ### 4. Generalized orthogonal matrices and subgroup of $\mathrm{GL}_{n+1}(\mathbb{R})$ -/

/-- A matrix $M \in M_{n+1}(\mathbb{R})$ is generalized orthogonal with respect to $k_1, \dots, k_n$
if $M_{r, j} = 0$ whenever $r < j$ and $\kappa(r, j) = 0$, and its columns satisfy the symbolically
cancelled orthogonality relations $\frac{1}{K_{\min(i, j)}} c_i \odot c_j = \delta_{i, j}$. -/
def IsGeneralizedOrthogonal (k : Fin n → ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  (∀ r j : Fin (n + 1), r < j → relChar k r j = 0 → M r j = 0) ∧
    ∀ i j : Fin (n + 1), ∑ r : Fin (n + 1),
      (if r ≤ min i j then relChar k r (min i j) else relChar k (min i j) r) * M r i * M r j =
      if i = j then 1 else 0

theorem isGeneralizedOrthogonal_def (k : Fin n → ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsGeneralizedOrthogonal k M ↔
      (∀ r j : Fin (n + 1), r < j → relChar k r j = 0 → M r j = 0) ∧
        ∀ i j : Fin (n + 1), ∑ r : Fin (n + 1),
          (if r ≤ min i j then relChar k r (min i j) else relChar k (min i j) r) * M r i * M r j =
          if i = j then 1 else 0 := by rfl

/-- When all characteristics are nonzero, `IsGeneralizedOrthogonal` is equivalent to the uncancelled
column orthogonality identity $K_{\min(i, j)}^{-1} (c_i \odot c_j) = \delta_{i, j}$. -/
theorem isGeneralizedOrthogonal_iff_of_ne_zero {k : Fin n → ℝ} (hk : IsCharTuple k)
    (hne : ∀ u : Fin n, k u ≠ 0) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsGeneralizedOrthogonal k M ↔ ∀ i j : Fin (n + 1),
      (cumChar k (min i j))⁻¹ * vecDot k (fun r ↦ M r i) (fun r ↦ M r j) =
        if i = j then 1 else 0 := by
  have hrel_ne : ∀ a b, relChar k a b ≠ 0 :=
    fun a b ↦ relChar_ne_zero_iff.mpr fun u _ _ ↦ hne u
  have hcum_ne : ∀ a, cumChar k a ≠ 0 := fun a ↦ relChar_zero_left k a ▸ hrel_ne 0 a
  have hweight : ∀ m r : Fin (n + 1),
      (if r ≤ m then relChar k r m else relChar k m r) = (cumChar k m)⁻¹ * cumChar k r := by
    intro m r; split_ifs with hrm
    · rw [eq_inv_mul_iff_mul_eq₀ (hcum_ne m), cumChar_eq_cumChar_mul_relChar k hrm, mul_assoc,
        ← sq, relChar_sq_eq_one_of_ne_zero hk (hrel_ne r m), mul_one]
    · rw [cumChar_eq_cumChar_mul_relChar k (le_of_not_ge hrm), inv_mul_cancel_left₀ (hcum_ne m)]
  rw [IsGeneralizedOrthogonal]
  refine ⟨fun h i j ↦ ?_, fun h ↦ ⟨fun r j _ h0 ↦ absurd h0 (hrel_ne r j), fun i j ↦ ?_⟩⟩
  · rw [← h.2 i j, vecDot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hweight (min i j) r]; ring
  · rw [← h i j, vecDot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hweight (min i j) r]; ring

/-- The $(n + 1) \times (n + 1)$ identity matrix is generalized orthogonal for every $k$. -/
@[simp] theorem isGeneralizedOrthogonal_one (k : Fin n → ℝ) :
    IsGeneralizedOrthogonal k (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  refine ⟨fun r j hrj _ ↦ Matrix.one_apply_ne (ne_of_lt hrj), fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hri; simp [Matrix.one_apply_ne hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hri : r = i <;> [ (subst hri; simp [Matrix.one_apply_ne hij]);
      simp [Matrix.one_apply_ne hri]]

section BlockHelpers

private def zeroCount (k : Fin n → ℝ) (a : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun u : Fin n ↦ (u : ℕ) < (a : ℕ) ∧ k u = 0).card

private lemma zeroCount_mono (k : Fin n → ℝ) {a b : Fin (n + 1)} (hab : a ≤ b) :
    zeroCount k a ≤ zeroCount k b := by
  rw [zeroCount, zeroCount]; refine Finset.card_le_card fun u hu ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact ⟨lt_of_lt_of_le hu.1 hab, hu.2⟩

private lemma relChar_ne_zero_iff_zeroCount_eq {k : Fin n → ℝ} {a b : Fin (n + 1)} (hab : a ≤ b) :
    relChar k a b ≠ 0 ↔ zeroCount k a = zeroCount k b := by
  let Sa := Finset.univ.filter fun u : Fin n ↦ (u : ℕ) < (a : ℕ) ∧ k u = 0
  let Sb := Finset.univ.filter fun u : Fin n ↦ (u : ℕ) < (b : ℕ) ∧ k u = 0
  have hsub : Sa ⊆ Sb := fun u hu ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ u, lt_of_lt_of_le (Finset.mem_filter.mp hu).2.1 hab,
      (Finset.mem_filter.mp hu).2.2⟩
  rw [relChar_ne_zero_iff]
  change (∀ j : Fin n, (a : ℕ) ≤ (j : ℕ) → (j : ℕ) < (b : ℕ) → k j ≠ 0) ↔ Sa.card = Sb.card
  refine ⟨fun h ↦ congrArg Finset.card (Finset.Subset.antisymm hsub fun u hu ↦ ?_),
    fun hcard j haj hjb hkj ↦ ?_⟩
  · have hu' := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hu'.1,
      by by_contra hnot; exact h u (Nat.le_of_not_lt hnot) hu'.2.1 hu'.2.2, hu'.2.2⟩
  · have hjSb : j ∈ Sb := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjb, hkj⟩
    rw [← Finset.eq_of_subset_of_card_le hsub (ge_of_eq hcard)] at hjSb
    have := (Finset.mem_filter.mp hjSb).2.1; omega

private lemma zeroCount_lt_iff {k : Fin n → ℝ} {r j : Fin (n + 1)} :
    zeroCount k r < zeroCount k j ↔ r < j ∧ relChar k r j = 0 := by
  refine ⟨fun hlt ↦ ?_, fun ⟨hrj, h0⟩ ↦ ?_⟩
  · have hrj : r < j := by
      by_contra hnot; exact absurd (zeroCount_mono k (le_of_not_gt hnot)) (not_le_of_gt hlt)
    exact ⟨hrj, by_contra fun hne ↦
      ne_of_lt hlt ((relChar_ne_zero_iff_zeroCount_eq (le_of_lt hrj)).mp hne)⟩
  · have hle := zeroCount_mono k (le_of_lt hrj)
    have hne : zeroCount k r ≠ zeroCount k j :=
      fun heq ↦ absurd h0 ((relChar_ne_zero_iff_zeroCount_eq (le_of_lt hrj)).mpr heq)
    omega

private def symRelChar (k : Fin n → ℝ) (a b : Fin (n + 1)) : ℝ :=
  if b ≤ a then relChar k b a else relChar k a b

private lemma symRelChar_eq_zero_of_ne {k : Fin n → ℝ} {a b : Fin (n + 1)}
    (h : zeroCount k a ≠ zeroCount k b) : symRelChar k a b = 0 := by
  have hmm : symRelChar k a b = relChar k (min a b) (max a b) := by
    rw [symRelChar]; split_ifs with hba <;>
      [rw [min_eq_right hba, max_eq_left hba];
       rw [min_eq_left (le_of_not_ge hba), max_eq_right (le_of_not_ge hba)]]
  by_contra hne
  have hzc := (relChar_ne_zero_iff_zeroCount_eq (min_le_max (a := a) (b := b))).mp (hmm ▸ hne)
  rcases le_total a b with hab | hba <;>
    [ (rw [min_eq_left hab, max_eq_right hab] at hzc; exact h hzc);
      (rw [min_eq_right hba, max_eq_left hba] at hzc; exact h hzc.symm)]

private def blockMin (k : Fin n → ℝ) (i : Fin (n + 1)) : Fin (n + 1) :=
  (Finset.univ.filter fun q : Fin (n + 1) ↦ zeroCount k q = zeroCount k i).min' ⟨i, by simp⟩
private lemma blockMin_le (k : Fin n → ℝ) (i : Fin (n + 1)) : blockMin k i ≤ i :=
  Finset.min'_le _ i (by simp)
private def blockSign (k : Fin n → ℝ) (i : Fin (n + 1)) : ℝ := relChar k (blockMin k i) i

private lemma blockSign_sq_eq_one {k : Fin n → ℝ} (hk : IsCharTuple k) (i : Fin (n + 1)) :
    blockSign k i ^ 2 = 1 := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun q : Fin (n + 1) ↦ zeroCount k q = zeroCount k i) ⟨i, by simp⟩
  have hzc : zeroCount k (blockMin k i) = zeroCount k i := by rw [blockMin]; simpa using hmem
  exact relChar_sq_eq_one_of_ne_zero hk
    ((relChar_ne_zero_iff_zeroCount_eq (blockMin_le k i)).mpr hzc)

private lemma symRelChar_eq_blockSign_mul {k : Fin n → ℝ} (hk : IsCharTuple k)
    {i j : Fin (n + 1)} (h : zeroCount k i = zeroCount k j) :
    symRelChar k i j = blockSign k i * blockSign k j := by
  have hbm : blockMin k j = blockMin k i := by simp only [blockMin, h]
  rw [symRelChar]; split_ifs with hji
  · have hprod : blockSign k i = blockSign k j * relChar k j i := by
      simpa [blockSign, hbm] using (relChar_mul_relChar k (blockMin_le k j) hji).symm
    rw [← mul_one (relChar k j i), ← blockSign_sq_eq_one hk j]; rw [hprod]; ring
  · have hprod : blockSign k j = blockSign k i * relChar k i j := by
      simpa [blockSign, hbm] using (relChar_mul_relChar k (blockMin_le k i) (le_of_not_ge hji)).symm
    rw [← one_mul (relChar k i j), ← blockSign_sq_eq_one hk i]; rw [hprod]; ring

private def diagPart (k : Fin n → ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r j ↦ if zeroCount k r = zeroCount k j then M r j else 0
private def pseudoAdj (k : Fin n → ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (blockSign k) * (diagPart k M)ᵀ * Matrix.diagonal (blockSign k)

private lemma diagonal_blockSign_mul_self {k : Fin n → ℝ} (hk : IsCharTuple k) :
    Matrix.diagonal (blockSign k) * Matrix.diagonal (blockSign k) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; simpa [sq] using blockSign_sq_eq_one hk i

private lemma pseudoAdj_apply (k : Fin n → ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i r : Fin (n + 1)) : pseudoAdj k M i r =
      if zeroCount k r = zeroCount k i then blockSign k i * blockSign k r * M r i else 0 := by
  rw [pseudoAdj, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, diagPart,
    Matrix.of_apply]; split_ifs <;> ring

private lemma isGeneralizedOrthogonal_iff_pseudoAdj {k : Fin n → ℝ} (hk : IsCharTuple k)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    IsGeneralizedOrthogonal k M ↔
      (∀ r j : Fin (n + 1), zeroCount k r < zeroCount k j → M r j = 0) ∧
        pseudoAdj k M * diagPart k M = 1 := by
  have h1_iff : (∀ r j : Fin (n + 1), r < j → relChar k r j = 0 → M r j = 0) ↔
      ∀ r j : Fin (n + 1), zeroCount k r < zeroCount k j → M r j = 0 :=
    ⟨fun h r j hlt ↦ let ⟨hrj, hrj0⟩ := zeroCount_lt_iff.mp hlt; h r j hrj hrj0,
     fun h r j hrj hrj0 ↦ h r j (zeroCount_lt_iff.mpr ⟨hrj, hrj0⟩)⟩
  rw [IsGeneralizedOrthogonal, h1_iff]; refine and_congr_right fun hlow ↦ ?_
  rw [← Matrix.ext_iff]; refine forall₂_congr fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ r : Fin (n + 1), symRelChar k (min i j) r * M r i * M r j =
    if i = j then 1 else 0) ↔ _
  by_cases hij_zc : zeroCount k i = zeroCount k j
  · have hm_zc : zeroCount k (min i j) = zeroCount k i := by
      rcases min_choice i j with hm | hm <;> simp [hm, hij_zc]
    have hsum : (∑ r, symRelChar k (min i j) r * M r i * M r j) =
        blockSign k (min i j) * blockSign k i * ∑ r, pseudoAdj k M i r * diagPart k M r j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pseudoAdj_apply, diagPart, Matrix.of_apply]
      by_cases hri : zeroCount k r = zeroCount k i
      · simp only [hri, hij_zc, ↓reduceIte]
        rw [symRelChar_eq_blockSign_mul hk (hm_zc.trans hri.symm),
          ← one_mul (blockSign k (min i j) * blockSign k r * M r i * M r j),
          ← blockSign_sq_eq_one hk i]; ring
      · simp only [hri, ↓reduceIte, zero_mul]
        rw [symRelChar_eq_zero_of_ne fun e ↦ hri (e.symm.trans hm_zc)]; ring
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      have hsq : blockSign k i * blockSign k i = 1 := by simpa [sq] using blockSign_sq_eq_one hk i
      simp [hsq]
    · simp only [hij, ↓reduceIte]
      have hne : ∀ a, blockSign k a ≠ 0 := fun a h0 ↦ by
        have := blockSign_sq_eq_one hk a; simp [h0] at this
      exact mul_eq_zero_iff_left (mul_ne_zero (hne (min i j)) (hne i))
  · have hij : i ≠ j := fun e ↦ hij_zc (congrArg (zeroCount k) e)
    have hlhs : ∑ r : Fin (n + 1), symRelChar k (min i j) r * M r i * M r j = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        by_cases hmr : zeroCount k (min i j) = zeroCount k r
        · rcases lt_or_gt_of_ne hij_zc with hlt | hgt
          · rw [min_eq_left (le_of_lt (zeroCount_lt_iff.mp hlt).1)] at hmr
            rw [hlow r j (hmr ▸ hlt), mul_zero]
          · rw [min_eq_right (le_of_lt (zeroCount_lt_iff.mp hgt).1)] at hmr
            rw [hlow r i (hmr ▸ hgt), mul_zero, zero_mul]
        · rw [symRelChar_eq_zero_of_ne hmr, zero_mul, zero_mul]
    have hrhs : ∑ r : Fin (n + 1), pseudoAdj k M i r * diagPart k M r j = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [pseudoAdj_apply, diagPart, Matrix.of_apply]
        by_cases hri : zeroCount k r = zeroCount k i
        · simp only [show zeroCount k r ≠ zeroCount k j from fun e ↦ hij_zc (hri.symm.trans e),
            ↓reduceIte, mul_zero]
        · simp only [hri, ↓reduceIte, zero_mul]
    simp only [hij, ↓reduceIte, hlhs, hrhs]

private lemma diagPart_mul_of_low {k : Fin n → ℝ} {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : ∀ r j, zeroCount k r < zeroCount k j → M r j = 0)
    (hN : ∀ r j, zeroCount k r < zeroCount k j → N r j = 0) :
    diagPart k (M * N) = diagPart k M * diagPart k N := by
  ext r j; simp only [diagPart, Matrix.of_apply, Matrix.mul_apply]
  by_cases hrj : zeroCount k r = zeroCount k j
  · simp only [hrj, ↓reduceIte]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hrs : zeroCount k r = zeroCount k s
    · simp only [hrs.symm.trans hrj, ↓reduceIte]
    · rcases lt_or_gt_of_ne hrs with hlt | hgt
      · simp [hM r s hlt]
      · simp [ne_of_lt (hrj ▸ hgt), hN s j (hrj ▸ hgt)]
  · simp only [hrj, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hrs : zeroCount k r = zeroCount k s
    · simp only [show zeroCount k s ≠ zeroCount k j from fun e ↦ hrj (hrs.trans e),
        ↓reduceIte, mul_zero]
    · simp only [hrs, ↓reduceIte, zero_mul]

end BlockHelpers

/-- Closure of `IsGeneralizedOrthogonal` under matrix multiplication. -/
theorem IsGeneralizedOrthogonal.mul {k : Fin n → ℝ} {M N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsGeneralizedOrthogonal k M) (hN : IsGeneralizedOrthogonal k N) (hk : IsCharTuple k) :
    IsGeneralizedOrthogonal k (M * N) := by
  obtain ⟨hM_low, hM_adj⟩ := (isGeneralizedOrthogonal_iff_pseudoAdj hk M).mp hM
  obtain ⟨hN_low, hN_adj⟩ := (isGeneralizedOrthogonal_iff_pseudoAdj hk N).mp hN
  rw [isGeneralizedOrthogonal_iff_pseudoAdj hk]
  refine ⟨fun r j hlt ↦ ?_, ?_⟩
  · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hrs : zeroCount k r < zeroCount k s
    · rw [hM_low r s hrs, zero_mul]
    · rw [hN_low s j (lt_of_le_of_lt (Nat.le_of_not_lt hrs) hlt), mul_zero]
  · have hdiag := diagPart_mul_of_low hM_low hN_low
    let E := Matrix.diagonal (blockSign k)
    have hE2 : E * E = 1 := diagonal_blockSign_mul_self hk
    have hadj : pseudoAdj k (M * N) = pseudoAdj k N * pseudoAdj k M := by
      calc pseudoAdj k (M * N) = E * ((diagPart k N)ᵀ * (diagPart k M)ᵀ) * E := by
              simp [pseudoAdj, E, hdiag, Matrix.transpose_mul]
        _ = (E * (diagPart k N)ᵀ * E) * (E * (diagPart k M)ᵀ * E) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc E E, hE2, Matrix.one_mul]
        _ = pseudoAdj k N * pseudoAdj k M := rfl
    rw [hadj, hdiag, Matrix.mul_assoc, ← Matrix.mul_assoc (pseudoAdj k M), hM_adj, Matrix.one_mul,
      hN_adj]

private lemma pseudoAdj_mul_eq_on_le {k : Fin n → ℝ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsGeneralizedOrthogonal k M) (hk : IsCharTuple k) {i j : Fin (n + 1)}
    (hij : zeroCount k i ≤ zeroCount k j) :
    (pseudoAdj k M * M) i j = if i = j then 1 else 0 := by
  obtain ⟨hlow, hadj⟩ := (isGeneralizedOrthogonal_iff_pseudoAdj hk M).mp hM
  have heq : (pseudoAdj k M * M) i j = (pseudoAdj k M * diagPart k M) i j := by
    simp only [Matrix.mul_apply, pseudoAdj_apply, diagPart, Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hri : zeroCount k r = zeroCount k i
    · by_cases hrj : zeroCount k r = zeroCount k j
      · simp only [hrj, ↓reduceIte]
      · simp only [hrj, ↓reduceIte, hlow r j (lt_of_le_of_ne (hri ▸ hij) hrj), mul_zero]
    · simp only [hri, ↓reduceIte, zero_mul]
  rw [heq, hadj, Matrix.one_apply]

/-- Every generalized orthogonal matrix over a characteristic tuple has $(\det M)^2 = 1$. -/
theorem IsGeneralizedOrthogonal.det_sq_eq_one {k : Fin n → ℝ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsGeneralizedOrthogonal k M) (hk : IsCharTuple k) : M.det ^ 2 = 1 := by
  obtain ⟨-, hadj⟩ := (isGeneralizedOrthogonal_iff_pseudoAdj hk M).mp hM
  have htri : (pseudoAdj k M * M).IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := hij
    simp [pseudoAdj_mul_eq_on_le hM hk (zeroCount_mono k (le_of_lt hij')), ne_of_lt hij']
  have hdet_PM : (pseudoAdj k M * M).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [pseudoAdj_mul_eq_on_le hM hk le_rfl]
  have hdet_E2 : (Matrix.diagonal (blockSign k)).det ^ 2 = 1 := by
    rw [sq, ← Matrix.det_mul, diagonal_blockSign_mul_self hk, Matrix.det_one]
  have hdet_P : (pseudoAdj k M).det = (diagPart k M).det := by
    simp only [pseudoAdj, Matrix.det_mul, Matrix.det_transpose]
    calc (Matrix.diagonal (blockSign k)).det * (diagPart k M).det *
            (Matrix.diagonal (blockSign k)).det
        = (Matrix.diagonal (blockSign k)).det ^ 2 * (diagPart k M).det := by ring
      _ = (diagPart k M).det := by rw [hdet_E2, one_mul]
  have hdet_D2 : (diagPart k M).det ^ 2 = 1 := by
    rw [sq, ← hdet_P]; nth_rw 2 [hdet_P]; rw [← Matrix.det_mul, hadj, Matrix.det_one]
  have hprod : (diagPart k M).det * M.det = 1 := by rw [← hdet_P, ← Matrix.det_mul, hdet_PM]
  calc M.det ^ 2 = ((diagPart k M).det * M.det) ^ 2 := by rw [mul_pow, hdet_D2, one_mul]
    _ = 1 := by rw [hprod]; norm_num

/-- Every generalized orthogonal matrix over a characteristic tuple has nonzero determinant. -/
theorem IsGeneralizedOrthogonal.det_ne_zero {k : Fin n → ℝ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsGeneralizedOrthogonal k M) (hk : IsCharTuple k) : M.det ≠ 0 :=
  fun h0 ↦ by have := hM.det_sq_eq_one hk; simp [h0] at this

/-- Closure of `IsGeneralizedOrthogonal` under matrix inversion. -/
theorem IsGeneralizedOrthogonal.inv {k : Fin n → ℝ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsGeneralizedOrthogonal k M) (hk : IsCharTuple k) : IsGeneralizedOrthogonal k M⁻¹ := by
  have hMM_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr (hM.det_ne_zero hk))
  obtain ⟨hM_low, hM_adj⟩ := (isGeneralizedOrthogonal_iff_pseudoAdj hk M).mp hM
  let U := pseudoAdj k M * M
  have hUM_inv : U * M⁻¹ = pseudoAdj k M := by
    simp only [U, Matrix.mul_assoc, hMM_inv, Matrix.mul_one]
  have hinv_low_aux : ∀ m : ℕ, ∀ r j : Fin (n + 1),
      zeroCount k r = m → zeroCount k r < zeroCount k j → M⁻¹ r j = 0 := by
    intro m; refine Nat.strong_induction_on m fun m ih r j hrm hlt ↦ ?_
    have hentry : (U * M⁻¹) r j = 0 := by rw [hUM_inv, pseudoAdj_apply]; simp [ne_of_gt hlt]
    rw [Matrix.mul_apply, Finset.sum_eq_single r] at hentry
    · simpa [U, pseudoAdj_mul_eq_on_le hM hk le_rfl] using hentry
    · intro s _ hsr
      rcases lt_trichotomy (zeroCount k s) (zeroCount k r) with hslt | hseq | hsgt
      · rw [ih (zeroCount k s) (hrm ▸ hslt) s j rfl (lt_trans hslt hlt), mul_zero]
      · simp [U, pseudoAdj_mul_eq_on_le hM hk (le_of_eq hseq.symm), hsr.symm]
      · simp [U, pseudoAdj_mul_eq_on_le hM hk (le_of_lt hsgt), hsr.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hinv_low : ∀ r j, zeroCount k r < zeroCount k j → M⁻¹ r j = 0 :=
    fun r j hlt ↦ hinv_low_aux (zeroCount k r) r j rfl hlt
  rw [isGeneralizedOrthogonal_iff_pseudoAdj hk]; refine ⟨hinv_low, ?_⟩
  have hdiag1 : diagPart k (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
    ext r j; simp only [diagPart, Matrix.of_apply, Matrix.one_apply]
    by_cases hrj : r = j <;> [ (subst hrj; simp); simp [hrj]]
  have hD_mul : diagPart k M * diagPart k M⁻¹ = 1 := by
    rw [← diagPart_mul_of_low hM_low hinv_low, hMM_inv, hdiag1]
  have hD_inv_eq : diagPart k M⁻¹ = pseudoAdj k M := by
    rw [← Matrix.one_mul (diagPart k M⁻¹), ← hM_adj, Matrix.mul_assoc, hD_mul, Matrix.mul_one]
  let E := Matrix.diagonal (blockSign k)
  have hE2 : E * E = 1 := diagonal_blockSign_mul_self hk
  have hadj_inv : pseudoAdj k M⁻¹ = diagPart k M := by
    calc pseudoAdj k M⁻¹ = E * (Eᵀ * ((diagPart k M)ᵀ)ᵀ * Eᵀ) * E := by
            simp [pseudoAdj, E, hD_inv_eq, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (E * E) * diagPart k M * (E * E) := by
            rw [Matrix.diagonal_transpose, Matrix.transpose_transpose]
            simp only [Matrix.mul_assoc]; rfl
      _ = diagPart k M := by rw [hE2, Matrix.one_mul, Matrix.mul_one]
  rw [hadj_inv, hD_mul]

/-- The subgroup of $\mathrm{GL}_{n+1}(\mathbb{R})$ of generalized orthogonal matrices for $k$. -/
def generalizedOrthogonalGroup {k : Fin n → ℝ} (hk : IsCharTuple k) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) where
  carrier := {g | IsGeneralizedOrthogonal k (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := ha.mul hb hk
  inv_mem' {a} ha := by
    change IsGeneralizedOrthogonal k ↑a⁻¹; rw [Matrix.coe_units_inv]; exact ha.inv hk

@[simp, grind =] theorem mem_generalizedOrthogonalGroup_iff {k : Fin n → ℝ} (hk : IsCharTuple k)
    {g : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ} :
    g ∈ generalizedOrthogonalGroup hk ↔
      IsGeneralizedOrthogonal k (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by rfl

/-- Generalized orthogonal transformations preserve the Cayley–Klein dot product $x \odot y$. -/
theorem IsGeneralizedOrthogonal.vecDot_mulVec {k : Fin n → ℝ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsGeneralizedOrthogonal k M) (hk : IsCharTuple k) (x y : Fin (n + 1) → ℝ) :
    vecDot k (M *ᵥ x) (M *ᵥ y) = vecDot k x y := by
  have hcol_dot : ∀ i j : Fin (n + 1), (∑ r : Fin (n + 1), cumChar k r * M r i * M r j) =
      if i = j then cumChar k i else 0 := fun i j ↦ by
    let m := min i j
    have hterm : ∀ r : Fin (n + 1), cumChar k r * M r i * M r j =
        cumChar k m * ((if r ≤ m then relChar k r m else relChar k m r) * M r i * M r j) := by
      intro r; split_ifs with hrm
      · have hcm := cumChar_eq_cumChar_mul_relChar k hrm
        by_cases hrel0 : relChar k r m = 0
        · rw [hrel0, hcm]
          have hrm_lt : r < m := (lt_or_eq_of_le hrm).resolve_right fun e ↦ by simp [e] at hrel0
          rcases min_choice i j with hm | hm <;>
            [ (rw [hM.1 r i (hm ▸ hrm_lt) (hm ▸ hrel0)]; ring);
              (rw [hM.1 r j (hm ▸ hrm_lt) (hm ▸ hrel0)]; ring)]
        · rw [hcm]
          calc cumChar k r * M r i * M r j
              = cumChar k r * relChar k r m ^ 2 * M r i * M r j := by
                  rw [relChar_sq_eq_one_of_ne_zero hk hrel0, mul_one]
            _ = cumChar k r * relChar k r m * (relChar k r m * M r i * M r j) := by ring
      · rw [cumChar_eq_cumChar_mul_relChar k (le_of_not_ge hrm)]; ring
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum, hM.2 i j]
    split_ifs with hij <;> [ (subst hij; simp [m]); ring]
  calc vecDot k (M *ᵥ x) (M *ᵥ y)
      = ∑ r, ∑ i, ∑ j, (cumChar k r * M r i * M r j) * (x i * y j) := by
          simp only [vecDot, Matrix.mulVec, dotProduct]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i, ∑ j, (∑ r, cumChar k r * M r i * M r j) * (x i * y j) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = vecDot k x y := by
          rw [vecDot]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · simp [hcol_dot i i]
          · intro j _ hji; simp [hcol_dot i j, Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Generalized orthogonal transformations preserve `vecCrossSq` (including when $k_1 = 0$). -/
theorem IsGeneralizedOrthogonal.vecCrossSq_mulVec {k : Fin n → ℝ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsGeneralizedOrthogonal k M) (hk : IsCharTuple k) (x y : Fin (n + 1) → ℝ) :
    vecCrossSq k (M *ᵥ x) (M *ᵥ y) = vecCrossSq k x y := by
  by_cases hn : 0 < n
  · by_cases hk0 : k ⟨0, hn⟩ ≠ 0
    · have hlag1 := vecDot_sq_add_mul_vecCrossSq k (M *ᵥ x) (M *ᵥ y)
      have hlag2 := vecDot_sq_add_mul_vecCrossSq k x y
      simp only [hn, ↓reduceDIte, hM.vecDot_mulVec hk] at hlag1 hlag2
      exact mul_left_cancel₀ hk0 (by linarith)
    · push Not at hk0; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      have hk0' : k 0 = 0 := hk0
      have hcross_eq : ∀ u v : Fin (m + 2) → ℝ, vecCrossSq k u v =
          vecDot (Fin.tail k) (u 0 • Fin.tail v - v 0 • Fin.tail u)
            (u 0 • Fin.tail v - v 0 • Fin.tail u) := fun u v ↦ by
        rw [vecCrossSq]; simp only [Nat.succ_pos m, ↓reduceDIte]; rw [Fin.sum_univ_succ]
        have htail_zero : (∑ i : Fin (m + 1), ∑ j : Fin (m + 2),
            if i.succ < j then cumChar k i.succ *
              relChar k ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩ j *
              (u i.succ * v j - u j * v i.succ) ^ 2 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
            rw [cumChar_succ', hk0', zero_mul]; split_ifs <;> ring
        rw [htail_zero, add_zero, Fin.sum_univ_succ]
        have h00 : ¬ (0 : Fin (m + 2)) < 0 := lt_irrefl 0
        simp only [h00, ↓reduceIte, zero_add, cumChar_zero, one_mul, vecDot]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1eq : (⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩ : Fin (m + 2)) =
            (0 : Fin (m + 1)).succ := rfl
        simp only [Fin.succ_pos j, ↓reduceIte, h1eq, relChar_succ_succ, relChar_zero_left,
          Pi.sub_apply, Pi.smul_apply, Fin.tail, smul_eq_mul]; ring
      have hM_top : ∀ j : Fin (m + 1), M 0 j.succ = 0 := fun j ↦
        hM.1 0 j.succ (Fin.succ_pos j) (by rw [relChar_zero_left, cumChar_succ', hk0', zero_mul])
      have hM00_sq : M 0 0 ^ 2 = 1 := by
        have hcol0 := hM.2 0 0; simp only [min_self, ↓reduceIte] at hcol0
        rw [Fin.sum_univ_succ] at hcol0
        have hrest : (∑ r : Fin (m + 1), (if r.succ ≤ 0 then relChar k r.succ 0
            else relChar k 0 r.succ) * M r.succ 0 * M r.succ 0) = 0 :=
          Finset.sum_eq_zero fun r _ ↦ by
            simp only [not_le_of_gt (Fin.succ_pos r), ↓reduceIte, relChar_zero_left,
              cumChar_succ', hk0']; ring
        rw [hrest, add_zero] at hcol0; simpa [sq] using hcol0
      let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun r j ↦ M r.succ j.succ
      have hR : IsGeneralizedOrthogonal (Fin.tail k) R := by
        refine ⟨fun r j hrj hrel0 ↦ hM.1 r.succ j.succ (Fin.succ_lt_succ_iff.mpr hrj)
          (by rwa [relChar_succ_succ]), fun i j ↦ ?_⟩
        have hcol := hM.2 i.succ j.succ
        have hmin : min i.succ j.succ = (min i j).succ := by
          rcases le_total i j with hij | hji <;>
            [rw [min_eq_left hij, min_eq_left (Fin.succ_le_succ_iff.mpr hij)];
             rw [min_eq_right hji, min_eq_right (Fin.succ_le_succ_iff.mpr hji)]]
        rw [Fin.sum_univ_succ, hmin] at hcol
        have h0term : (if (0 : Fin (m + 2)) ≤ (min i j).succ then relChar k 0 (min i j).succ
            else relChar k (min i j).succ 0) * M 0 i.succ * M 0 j.succ = 0 := by
          rw [hM_top i, mul_zero, zero_mul]
        rw [h0term, zero_add] at hcol
        simpa [R, Fin.succ_le_succ_iff, relChar_succ_succ, Fin.succ_inj] using hcol
      have hhead : ∀ u : Fin (m + 2) → ℝ, (M *ᵥ u) 0 = M 0 0 * u 0 := fun u ↦ by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hM_top, zero_mul,
          Finset.sum_const_zero, add_zero]
      have htail_diff : (M *ᵥ x) 0 • Fin.tail (M *ᵥ y) - (M *ᵥ y) 0 • Fin.tail (M *ᵥ x) =
          M 0 0 • (R *ᵥ (x 0 • Fin.tail y - y 0 • Fin.tail x)) := by
        ext r; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.tail, hhead]
        rw [show (M *ᵥ y) r.succ = _ from Fin.sum_univ_succ _,
          show (M *ᵥ x) r.succ = _ from Fin.sum_univ_succ _]
        simp only [Matrix.mulVec, dotProduct, R, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, Fin.tail]
        have hsum_eq : M 0 0 * x 0 * (∑ j : Fin (m + 1), M r.succ j.succ * y j.succ) -
            M 0 0 * y 0 * (∑ j : Fin (m + 1), M r.succ j.succ * x j.succ) =
            M 0 0 * ∑ j : Fin (m + 1), M r.succ j.succ * (x 0 * y j.succ - y 0 * x j.succ) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      rw [hcross_eq (M *ᵥ x) (M *ᵥ y), hcross_eq x y, htail_diff, vecDot_smul_left,
        vecDot_smul_right, hR.vecDot_mulVec hk.tail, ← mul_assoc, ← sq, hM00_sq, one_mul]
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn; simp [vecCrossSq]

/-- Generalized orthogonal transformations preserve the Cayley–Klein cross product $x \otimes y$. -/
theorem IsGeneralizedOrthogonal.vecCross_mulVec {k : Fin n → ℝ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsGeneralizedOrthogonal k M) (hk : IsCharTuple k) (x y : Fin (n + 1) → ℝ) :
    vecCross k (M *ᵥ x) (M *ᵥ y) = vecCross k x y := by
  rw [vecCross, vecCross, hM.vecCrossSq_mulVec hk]

/-- Multiplication by a generalized orthogonal matrix is injective on $\mathbb{R}^{n+1}$. -/
theorem IsGeneralizedOrthogonal.mulVecLin_injective {k : Fin n → ℝ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsGeneralizedOrthogonal k M) (hk : IsCharTuple k) :
    Function.Injective M.mulVecLin := by
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr (hM.det_ne_zero hk)
  intro u v huv; have heq : M *ᵥ u = M *ᵥ v := huv
  calc u = (M⁻¹ * M) *ᵥ u := by rw [Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec]
    _ = M⁻¹ *ᵥ (M *ᵥ v) := by rw [← Matrix.mulVec_mulVec, heq]
    _ = v := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec]

/-- Projective maps induced by generalized orthogonal matrices preserve $\mathbb{B}^n$. -/
theorem IsGeneralizedOrthogonal.map_mem_unitBall {k : Fin n → ℝ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hM : IsGeneralizedOrthogonal k M) (hk : IsCharTuple k)
    {p : Projectivization ℝ (Fin (n + 1) → ℝ)} (hp : p ∈ unitBall k)
    (hf : Function.Injective M.mulVecLin := hM.mulVecLin_injective hk) :
    Projectivization.map M.mulVecLin hf p ∈ unitBall k := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [Projectivization.map_mk, mem_unitBall_mk_iff]; rw [mem_unitBall_mk_iff] at hp
    change 0 < vecDot k (M *ᵥ v) (M *ᵥ v); rwa [hM.vecDot_mulVec hk]

end Papers.arxiv_1011_0706

end

end
