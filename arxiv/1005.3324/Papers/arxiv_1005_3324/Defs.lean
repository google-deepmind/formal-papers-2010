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

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.WithBot
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multidimensional Knapsack: Definitions and Polyhedral LP Infrastructure

This module defines the packing and covering $k$-dimensional knapsack integer programs and their
naïve linear programming relaxations from Sections 1–2 of David Pritchard,
*An LP with Integrality Gap $1+\epsilon$ for Multidimensional Knapsack* (`arXiv:1005.3324`),
allowing arbitrary upper bounds `d : Fin n → WithTop ℕ` (covering bounded, 0-1, and unbounded
variables uniformly).

It also builds two foundational tools reused throughout the formalization:
1. Existence of optimal extreme points for any nonempty linear program in the nonnegative orthant
   `{x : Fin m → ℝ | 0 ≤ x}` (using `TauCeti.Analysis.Convex.Polyhedron.Extreme` and
   `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`), covering both bounded
   and unbounded polyhedra uniformly.
2. The elementary counting bound `(n + 1) ^ γ` on nonnegative integer vectors in `Fin n → ℕ`
   with $\ell_1$-norm at most `γ` (`arXiv:1005.3324`, Section 2, `main.tex:121`).

## Main definitions

- `Papers.arxiv_1005_3324.WithinUpperBound`: coordinatewise upper bound `x i ≤ d i` for
  `d : Fin n → WithTop ℕ`.
- `Papers.arxiv_1005_3324.IsIntegralVec`: predicate that every coordinate of `x : Fin n → ℝ`
  is an integer.
- `Papers.arxiv_1005_3324.PackingLP`, `Papers.arxiv_1005_3324.PackingIP`: naïve LP
  relaxation $\mathcal{K}(A, b, c, d)$ (`eq:kdimpacklp`) and integral feasible region $\mathcal{P}$
  (`eq:ilpknap`) of $k$-dimensional packing knapsack.
- `Papers.arxiv_1005_3324.CoveringLP`, `Papers.arxiv_1005_3324.CoveringIP`: naïve LP
  relaxation and integral feasible region of $k$-dimensional covering knapsack (`main.tex:64-66`).
- `Papers.arxiv_1005_3324.floorVec`, `Papers.arxiv_1005_3324.ceilVec`,
  `Papers.arxiv_1005_3324.cMax`, `Papers.arxiv_1005_3324.fracCoords`,
  `Papers.arxiv_1005_3324.l1NormNat`.

## Main results

- `Papers.arxiv_1005_3324.exists_mem_extremePoints_polyhedron_of_nonneg`: every nonempty
  polyhedron in the nonnegative orthant of `Fin m → ℝ` has an extreme point.
- `Papers.arxiv_1005_3324.exists_isGreatest_extremePoint_of_nonneg`: a linear objective bounded
  above on a nonempty polyhedron in `{x | 0 ≤ x}` attains its maximum at an extreme point.
- `Papers.arxiv_1005_3324.exists_isLeast_extremePoint_of_nonneg`: a nonnegative linear objective
  on a nonempty polyhedron in `{x | 0 ≤ x}` attains its minimum at an extreme point.
- `Papers.arxiv_1005_3324.card_l1NormNat_le_pow`: the number of vectors `g : Fin n → ℕ` with
  `∑ i, g i ≤ γ` is at most `(n + 1) ^ γ`.
-/

public section

namespace Papers.arxiv_1005_3324

open Matrix Set

section CoreDefs

variable {k n : ℕ}

/-- A real vector `x : Fin n → ℝ` satisfies the upper-bound vector `d : Fin n → WithTop ℕ` when
`x i ≤ m` for every coordinate `i` with finite upper bound `d i = (m : ℕ)`. Coordinates with
`d i = ⊤` are unbounded above. -/
def WithinUpperBound (d : Fin n → WithTop ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∀ m : ℕ, d i = (m : WithTop ℕ) → x i ≤ (m : ℝ)

/-- Every coordinate of `x : Fin n → ℝ` is an integer. -/
def IsIntegralVec (x : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∃ z : ℤ, x i = (z : ℝ)

/-- A natural-number vector `g : Fin n → ℕ` lies within the upper bounds `d : Fin n → WithTop ℕ`. -/
def NatWithinUpperBound (d : Fin n → WithTop ℕ) (g : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, (g i : WithTop ℕ) ≤ d i

/-- Componentwise real coercion of a natural-number vector `g : Fin n → ℕ`. -/
def natVecToReal (g : Fin n → ℕ) : Fin n → ℝ :=
  fun i ↦ (g i : ℝ)

/-- The $\ell_1$-norm `∑ i, g i` of a nonnegative integer vector `g : Fin n → ℕ`. -/
def l1NormNat (g : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, g i

/-- The finite set of coordinates at which `x : Fin n → ℝ` is fractional (non-integral). -/
noncomputable def fracCoords (x : Fin n → ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i ↦ ¬∃ z : ℤ, x i = (z : ℝ)

/-- Componentwise floor of a real vector `x : Fin n → ℝ`. -/
noncomputable def floorVec (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (⌊x i⌋ : ℝ)

/-- Componentwise ceiling of a real vector `x : Fin n → ℝ`. -/
noncomputable def ceilVec (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (⌈x i⌉ : ℝ)

/-- The maximum entry `c_max := max_i c_i` of `c : Fin n → ℝ` (returning `0` when `n = 0`). -/
def cMax (c : Fin n → ℝ) : ℝ :=
  if h : 0 < n then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ c else 0

/-- The naïve LP relaxation $\mathcal{K}(A, b, c, d)$ (`main.tex:107`, `eq:kdimpacklp`) of the
$k$-dimensional packing knapsack problem: `{x ∈ ℝ^n | 0 ≤ x ≤ d ∧ A x ≤ b}`. -/
def PackingLP (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ WithinUpperBound d x ∧ A *ᵥ x ≤ b}

/-- The integral feasible region $\mathcal{P}$ (`main.tex:61`, `eq:ilpknap`) of the
$k$-dimensional packing knapsack problem: `{x ∈ ℝ^n | x ∈ ℤ^n, 0 ≤ x ≤ d, A x ≤ b}`. -/
def PackingIP (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) : Set (Fin n → ℝ) :=
  {x | IsIntegralVec x ∧ x ∈ PackingLP A b d}

/-- The naïve LP relaxation of the $k$-dimensional covering knapsack problem (`main.tex:64-66`):
`{x ∈ ℝ^n | 0 ≤ x ≤ d ∧ b ≤ A x}`. -/
def CoveringLP (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ WithinUpperBound d x ∧ b ≤ A *ᵥ x}

/-- The integral feasible region of the $k$-dimensional covering knapsack problem
(`main.tex:64-66`): `{x ∈ ℝ^n | x ∈ ℤ^n, 0 ≤ x ≤ d, b ≤ A x}`. -/
def CoveringIP (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) : Set (Fin n → ℝ) :=
  {x | IsIntegralVec x ∧ x ∈ CoveringLP A b d}

/-- Upper-bound vector for the `0-1` knapsack problem (`d = 1`, `main.tex:62`). -/
def zeroOneBound (n : ℕ) : Fin n → WithTop ℕ :=
  fun _ ↦ (1 : ℕ)

/-- Upper-bound vector for the unbounded knapsack problem (`d = +∞`, `main.tex:62`). -/
def unboundedBound (n : ℕ) : Fin n → WithTop ℕ :=
  fun _ ↦ ⊤

@[simp]
theorem natVecToReal_apply (g : Fin n → ℕ) (i : Fin n) : natVecToReal g i = (g i : ℝ) := by
  rfl

@[simp]
theorem natVecToReal_zero : natVecToReal (0 : Fin n → ℕ) = 0 := by
  ext i; simp [natVecToReal]

@[simp]
theorem floorVec_apply (x : Fin n → ℝ) (i : Fin n) : floorVec x i = (⌊x i⌋ : ℝ) := by
  rfl

@[simp]
theorem floorVec_zero : floorVec (0 : Fin n → ℝ) = 0 := by
  ext i; simp [floorVec]

@[simp]
theorem ceilVec_apply (x : Fin n → ℝ) (i : Fin n) : ceilVec x i = (⌈x i⌉ : ℝ) := by
  rfl

@[simp]
theorem ceilVec_zero : ceilVec (0 : Fin n → ℝ) = 0 := by
  ext i; simp [ceilVec]

@[simp]
theorem zeroOneBound_apply (n : ℕ) (i : Fin n) : zeroOneBound n i = (1 : ℕ) := by
  rfl

theorem l1NormNat_eq_sum (g : Fin n → ℕ) : l1NormNat g = ∑ i : Fin n, g i := by
  rfl

theorem withinUpperBound_iff {d : Fin n → WithTop ℕ} {x : Fin n → ℝ} :
    WithinUpperBound d x ↔ ∀ i : Fin n, ∀ m : ℕ, d i = (m : WithTop ℕ) → x i ≤ (m : ℝ) := by
  rfl

theorem isIntegralVec_iff {x : Fin n → ℝ} :
    IsIntegralVec x ↔ ∀ i : Fin n, ∃ z : ℤ, x i = (z : ℝ) := by
  rfl

theorem natWithinUpperBound_iff {d : Fin n → WithTop ℕ} {g : Fin n → ℕ} :
    NatWithinUpperBound d g ↔ ∀ i : Fin n, (g i : WithTop ℕ) ≤ d i := by
  rfl

theorem natVecToReal_mono {g₁ g₂ : Fin n → ℕ} (h : ∀ i, g₁ i ≤ g₂ i) :
    natVecToReal g₁ ≤ natVecToReal g₂ := by
  intro i
  rw [natVecToReal_apply, natVecToReal_apply]
  exact Nat.cast_le.2 (h i)

theorem mem_fracCoords_iff {x : Fin n → ℝ} {i : Fin n} :
    i ∈ fracCoords x ↔ ¬∃ z : ℤ, x i = (z : ℝ) := by
  classical
  simp [fracCoords]

theorem isIntegralVec_natVecToReal (g : Fin n → ℕ) : IsIntegralVec (natVecToReal g) :=
  fun i ↦ ⟨(g i : ℤ), by simp [natVecToReal]⟩

theorem natVecToReal_nonneg (g : Fin n → ℕ) (i : Fin n) : 0 ≤ natVecToReal g i := by
  simp [natVecToReal]

theorem isIntegralVec_floorVec (x : Fin n → ℝ) : IsIntegralVec (floorVec x) :=
  fun i ↦ ⟨⌊x i⌋, by rfl⟩

theorem isIntegralVec_ceilVec (x : Fin n → ℝ) : IsIntegralVec (ceilVec x) :=
  fun i ↦ ⟨⌈x i⌉, by rfl⟩

theorem floorVec_le (x : Fin n → ℝ) : floorVec x ≤ x :=
  fun i ↦ by simpa [floorVec] using Int.floor_le (x i)

theorem le_ceilVec (x : Fin n → ℝ) : x ≤ ceilVec x :=
  fun i ↦ by simpa [ceilVec] using Int.le_ceil (x i)

theorem floorVec_nonneg {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin n) :
    0 ≤ floorVec x i := by
  simpa [floorVec] using Int.floor_nonneg.2 (hx i)

theorem ceilVec_nonneg {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (i : Fin n) :
    0 ≤ ceilVec x i :=
  le_trans (hx i) (le_ceilVec x i)

theorem withinUpperBound_floorVec {d : Fin n → WithTop ℕ} {x : Fin n → ℝ}
    (hx : WithinUpperBound d x) : WithinUpperBound d (floorVec x) :=
  fun i m hm ↦ le_trans (floorVec_le x i) (hx i m hm)

theorem withinUpperBound_ceilVec {d : Fin n → WithTop ℕ} {x : Fin n → ℝ}
    (hx : WithinUpperBound d x) : WithinUpperBound d (ceilVec x) := by
  intro i m hm
  have hle : x i ≤ ((m : ℤ) : ℝ) := by simpa using hx i m hm
  have hcl : ⌈x i⌉ ≤ (m : ℤ) := Int.ceil_le.2 hle
  rw [ceilVec_apply]
  exact_mod_cast hcl

theorem natWithinUpperBound_iff_withinUpperBound {d : Fin n → WithTop ℕ} {g : Fin n → ℕ} :
    NatWithinUpperBound d g ↔ WithinUpperBound d (natVecToReal g) := by
  constructor
  · intro hg i m hm
    have hle : g i ≤ m := WithTop.coe_le_coe.1 (by simpa [hm] using hg i)
    rw [natVecToReal_apply]
    exact_mod_cast hle
  · intro hg i
    cases hdi : d i with
    | top => exact le_top
    | coe m =>
      have hle : (g i : ℝ) ≤ (m : ℝ) := by simpa [natVecToReal_apply] using hg i m hdi
      exact WithTop.coe_le_coe.2 (Nat.cast_le.1 hle)

theorem exists_natVecToReal_eq_of_isIntegralVec_nonneg {x : Fin n → ℝ}
    (hint : IsIntegralVec x) (hnn : ∀ i, 0 ≤ x i) :
    ∃ g : Fin n → ℕ, natVecToReal g = x := by
  choose z hz using hint
  refine ⟨fun i ↦ (z i).toNat, funext fun i ↦ ?_⟩
  have hzi : 0 ≤ z i := by
    have : (0 : ℝ) ≤ (z i : ℝ) := hz i ▸ hnn i
    exact_mod_cast this
  rw [natVecToReal_apply, hz i]
  have hcast : ((z i).toNat : ℤ) = z i := Int.toNat_of_nonneg hzi
  exact_mod_cast hcast

theorem le_cMax {c : Fin n → ℝ} (i : Fin n) : c i ≤ cMax c := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  simp only [cMax, dite_eq_left, hn]
  exact Finset.le_sup' c (Finset.mem_univ i)

theorem cMax_le {c : Fin n → ℝ} {M : ℝ} (hn : 0 < n) (h : ∀ i, c i ≤ M) : cMax c ≤ M := by
  simp only [cMax, dite_eq_left, hn]
  exact Finset.sup'_le _ _ fun i _ ↦ h i

theorem cMax_nonneg {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) : 0 ≤ cMax c := by
  by_cases hn : 0 < n
  · exact le_trans (hc ⟨0, hn⟩) (le_cMax ⟨0, hn⟩)
  · simp [cMax, hn]

theorem mem_packingLP_iff {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} {x : Fin n → ℝ} :
    x ∈ PackingLP A b d ↔ (∀ i, 0 ≤ x i) ∧ WithinUpperBound d x ∧ A *ᵥ x ≤ b :=
  Iff.rfl

theorem mem_packingIP_iff {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} {x : Fin n → ℝ} :
    x ∈ PackingIP A b d ↔ IsIntegralVec x ∧ x ∈ PackingLP A b d :=
  Iff.rfl

theorem mem_coveringLP_iff {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} {x : Fin n → ℝ} :
    x ∈ CoveringLP A b d ↔ (∀ i, 0 ≤ x i) ∧ WithinUpperBound d x ∧ b ≤ A *ᵥ x :=
  Iff.rfl

theorem mem_coveringIP_iff {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} {x : Fin n → ℝ} :
    x ∈ CoveringIP A b d ↔ IsIntegralVec x ∧ x ∈ CoveringLP A b d :=
  Iff.rfl

theorem packingIP_subset_packingLP (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) : PackingIP A b d ⊆ PackingLP A b d :=
  fun _ hx ↦ hx.2

theorem coveringIP_subset_coveringLP (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (d : Fin n → WithTop ℕ) : CoveringIP A b d ⊆ CoveringLP A b d :=
  fun _ hx ↦ hx.2

theorem zero_mem_packingIP {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    (hb : ∀ r, 0 ≤ b r) (d : Fin n → WithTop ℕ) :
    (0 : Fin n → ℝ) ∈ PackingIP A b d := by
  refine ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ le_rfl, fun _ m _ ↦ Nat.cast_nonneg m, ?_⟩
  intro r
  simpa using hb r

theorem mulVec_mono_of_nonneg {A : Matrix (Fin k) (Fin n) ℝ} (hA : ∀ r i, 0 ≤ A r i)
    {x y : Fin n → ℝ} (hxy : x ≤ y) : A *ᵥ x ≤ A *ᵥ y := by
  intro r
  simp only [mulVec, dotProduct]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hxy i) (hA r i)

theorem floorVec_mem_packingIP {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} (hA : ∀ r i, 0 ≤ A r i) {x : Fin n → ℝ}
    (hx : x ∈ PackingLP A b d) : floorVec x ∈ PackingIP A b d :=
  ⟨isIntegralVec_floorVec x, floorVec_nonneg hx.1, withinUpperBound_floorVec hx.2.1,
    le_trans (mulVec_mono_of_nonneg hA (floorVec_le x)) hx.2.2⟩

theorem ceilVec_mem_coveringIP {A : Matrix (Fin k) (Fin n) ℝ} {b : Fin k → ℝ}
    {d : Fin n → WithTop ℕ} (hA : ∀ r i, 0 ≤ A r i) {x : Fin n → ℝ}
    (hx : x ∈ CoveringLP A b d) : ceilVec x ∈ CoveringIP A b d :=
  ⟨isIntegralVec_ceilVec x, ceilVec_nonneg hx.1, withinUpperBound_ceilVec hx.2.1,
    le_trans hx.2.2 (mulVec_mono_of_nonneg hA (le_ceilVec x))⟩

theorem packingIP_finite_of_ne_top (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    {d : Fin n → WithTop ℕ} (hd : ∀ i, d i ≠ ⊤) : (PackingIP A b d).Finite := by
  choose m hm using fun i ↦ WithTop.ne_top_iff_exists.1 (hd i)
  let B : Set (Fin n → ℕ) := Set.pi Set.univ fun i ↦ Set.Iic (m i)
  have hB : B.Finite := Set.Finite.pi fun i ↦ Set.finite_Iic (m i)
  refine (hB.image natVecToReal).subset fun x hx ↦ ?_
  obtain ⟨g, rfl⟩ := exists_natVecToReal_eq_of_isIntegralVec_nonneg hx.1 hx.2.1
  refine ⟨g, fun i _ ↦ ?_, rfl⟩
  have hle : (g i : ℝ) ≤ (m i : ℝ) := by
    simpa [natVecToReal_apply] using hx.2.2.1 i (m i) (hm i).symm
  exact_mod_cast hle

theorem packingLP_bddAbove_dotProduct_of_ne_top (A : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    {d : Fin n → WithTop ℕ} (hd : ∀ i, d i ≠ ⊤) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    BddAbove ((c ⬝ᵥ ·) '' PackingLP A b d) := by
  choose m hm using fun i ↦ WithTop.ne_top_iff_exists.1 (hd i)
  refine ⟨∑ i : Fin n, c i * (m i : ℝ), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simp only [dotProduct]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hx.2.1 i (m i) (hm i).symm) (hc i)

end CoreDefs

section PolyhedralLP

/-- The active-constraint kernel subspace `{w | ∀ j ∈ activeSet f rhs x, f j w = 0}` at `x`. -/
private def activeKer {m : ℕ} {ι : Type*} (f : ι → Module.Dual ℝ (Fin m → ℝ))
    (rhs : ι → ℝ) (x : Fin m → ℝ) : Submodule ℝ (Fin m → ℝ) where
  carrier := {w | ∀ j ∈ TauCeti.activeSet f rhs x, f j w = 0}
  add_mem' ha hb j hj := by rw [map_add, ha j hj, hb j hj, add_zero]
  zero_mem' j _ := map_zero (f j)
  smul_mem' a _ hx j hj := by rw [map_smul, hx j hj, smul_zero]

/-- Strong-induction worker: every point `x` in a nonempty polyhedron `P ⊆ {z | 0 ≤ z}` can be
pushed to an extreme point of `P`. -/
private theorem exists_mem_extremePoints_polyhedron_aux {m : ℕ} {ι : Type*} [Finite ι]
    (f : ι → Module.Dual ℝ (Fin m → ℝ)) (rhs : ι → ℝ)
    (hnn : ∀ x ∈ TauCeti.polyhedron f rhs, ∀ i : Fin m, 0 ≤ x i) :
    ∀ r : ℕ, ∀ x ∈ TauCeti.polyhedron f rhs,
      Module.finrank ℝ (activeKer f rhs x) ≤ r →
      ((TauCeti.polyhedron f rhs).extremePoints ℝ).Nonempty := by
  have := Fintype.ofFinite ι
  intro r
  induction r with
  | zero =>
    intro x hx hdim
    refine ⟨x, (TauCeti.mem_extremePoints_polyhedron_iff).2 ⟨hx, fun w hw ↦ ?_⟩⟩
    have hbot : activeKer f rhs x = ⊥ :=
      Submodule.finrank_eq_zero.1 (Nat.eq_zero_of_le_zero hdim)
    have hwmem : w ∈ activeKer f rhs x := hw
    rw [hbot] at hwmem
    exact hwmem
  | succ r ih =>
    intro x hx hdim
    by_cases hbot : activeKer f rhs x = ⊥
    · refine ⟨x, (TauCeti.mem_extremePoints_polyhedron_iff).2 ⟨hx, fun w hw ↦ ?_⟩⟩
      have hwmem : w ∈ activeKer f rhs x := hw
      rw [hbot] at hwmem
      exact hwmem
    · obtain ⟨w₀, hw₀mem, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hexcoord : ∃ i : Fin m, w₀ i ≠ 0 := by
        by_contra h
        push Not at h
        exact hw₀ne (funext h)
      obtain ⟨i₀, hi₀⟩ := hexcoord
      obtain ⟨w, hwmem, hwi₀⟩ : ∃ w ∈ activeKer f rhs x, w i₀ < 0 := by
        rcases lt_or_gt_of_ne hi₀ with hlt | hgt
        · exact ⟨w₀, hw₀mem, hlt⟩
        · exact ⟨-w₀, Submodule.neg_mem _ hw₀mem, by simpa using hgt⟩
      -- Since `x + t • w` leaves the nonnegative orthant for large `t`, some constraint decreases.
      classical
      let Jneg : Finset ι := Finset.univ.filter fun j ↦ f j w < 0
      have hJneg : Jneg.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hfw : ∀ j : ι, 0 ≤ f j w := by
          intro j
          by_contra hlt
          push Not at hlt
          have : j ∈ Jneg := Finset.mem_filter.2 ⟨Finset.mem_univ j, hlt⟩
          rw [hempty] at this
          exact Finset.notMem_empty j this
        let t : ℝ := (x i₀ + 1) / (-w i₀)
        have htpos : 0 < t := div_pos (by linarith [hnn x hx i₀]) (by linarith)
        have hmem : x + t • w ∈ TauCeti.polyhedron f rhs := by
          rw [TauCeti.mem_polyhedron]
          intro j
          simp only [map_add, map_smul, smul_eq_mul]
          have hxj := TauCeti.mem_polyhedron.1 hx j
          nlinarith [hfw j]
        have hcoord : (x + t • w) i₀ < 0 := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
          have hne : w i₀ ≠ 0 := ne_of_lt hwi₀
          have hcalc : (x i₀ + 1) / (-w i₀) * w i₀ = -(x i₀ + 1) := by
            field_simp [hne]
          linarith
        linarith [hnn _ hmem i₀]
      -- Choose the tightest step size `t₀ = min_{j ∈ Jneg} (f j x - rhs j) / (-f j w)`.
      let ratio : ι → ℝ := fun j ↦ (f j x - rhs j) / (-f j w)
      obtain ⟨j₀, hj₀mem, hj₀min⟩ := Finset.exists_min_image Jneg ratio hJneg
      have hj₀neg : f j₀ w < 0 := (Finset.mem_filter.1 hj₀mem).2
      have ht₀nonneg : 0 ≤ ratio j₀ :=
        div_nonneg (sub_nonneg.2 (TauCeti.mem_polyhedron.1 hx j₀)) (by linarith)
      let x' : Fin m → ℝ := x + ratio j₀ • w
      have hx' : x' ∈ TauCeti.polyhedron f rhs := by
        rw [TauCeti.mem_polyhedron]
        intro j
        simp only [x', map_add, map_smul, smul_eq_mul]
        by_cases hj : f j w < 0
        · have hjmem : j ∈ Jneg := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
          have hle : ratio j₀ ≤ ratio j := hj₀min j hjmem
          have hpos : 0 < -f j w := by linarith
          have hmul : ratio j₀ * (-f j w) ≤ f j x - rhs j :=
            (le_div_iff₀ hpos).1 hle
          linarith
        · push Not at hj
          have hxj := TauCeti.mem_polyhedron.1 hx j
          nlinarith
      have hact_sub : TauCeti.activeSet f rhs x ⊆ TauCeti.activeSet f rhs x' := by
        intro j hj
        have hfj : f j x = rhs j := TauCeti.mem_activeSet.1 hj
        rw [TauCeti.mem_activeSet]
        simp only [x', map_add, map_smul, smul_eq_mul]
        rw [hwmem j hj, mul_zero, add_zero, hfj]
      have hj₀_act : j₀ ∈ TauCeti.activeSet f rhs x' := by
        simp only [TauCeti.mem_activeSet, x', map_add, map_smul, smul_eq_mul, ratio]
        have hne : f j₀ w ≠ 0 := ne_of_lt hj₀neg
        field_simp [hne]
        ring
      have hker_lt : activeKer f rhs x' < activeKer f rhs x := by
        refine lt_of_le_of_ne (fun v hv j hj ↦ hv j (hact_sub hj)) fun heq ↦ ?_
        have hwin : w ∈ activeKer f rhs x' := heq.symm ▸ hwmem
        linarith [hwin j₀ hj₀_act]
      have hdim_lt : Module.finrank ℝ (activeKer f rhs x') <
          Module.finrank ℝ (activeKer f rhs x) :=
        Submodule.finrank_lt_finrank_of_lt hker_lt
      exact ih x' hx' (Nat.le_of_lt_succ (lt_of_lt_of_le hdim_lt hdim))

/-- Every nonempty polyhedron `TauCeti.polyhedron f rhs` contained in the nonnegative orthant
`{x : Fin m → ℝ | 0 ≤ x}` has an extreme point. -/
theorem exists_mem_extremePoints_polyhedron_of_nonneg {m : ℕ} {ι : Type*} [Finite ι]
    (f : ι → Module.Dual ℝ (Fin m → ℝ)) (rhs : ι → ℝ)
    (hne : (TauCeti.polyhedron f rhs).Nonempty)
    (hnn : ∀ x ∈ TauCeti.polyhedron f rhs, ∀ i : Fin m, 0 ≤ x i) :
    ((TauCeti.polyhedron f rhs).extremePoints ℝ).Nonempty := by
  have := Fintype.ofFinite ι
  obtain ⟨x, hx⟩ := hne
  exact exists_mem_extremePoints_polyhedron_aux f rhs hnn
    (Module.finrank ℝ (activeKer f rhs x)) x hx le_rfl

/-- Convert a matrix inequality system `{x | M *ᵥ x ≤ r}` into `TauCeti.polyhedron` form. -/
private def negRowDual {m : ℕ} {ι : Type*} (M : Matrix ι (Fin m) ℝ) (j : ι) :
    Module.Dual ℝ (Fin m → ℝ) where
  toFun x := -(M j ⬝ᵥ x)
  map_add' x y := by rw [dotProduct_add, neg_add]
  map_smul' a x := by rw [dotProduct_smul, smul_eq_mul, neg_mul_eq_mul_neg]; rfl

private theorem polyhedron_negRowDual_eq {m : ℕ} {ι : Type*} (M : Matrix ι (Fin m) ℝ)
    (r : ι → ℝ) :
    TauCeti.polyhedron (negRowDual M) (fun j ↦ -r j) = {x | M *ᵥ x ≤ r} := by
  ext x
  simp only [TauCeti.mem_polyhedron, negRowDual, LinearMap.coe_mk, AddHom.coe_mk,
    neg_le_neg_iff, Set.mem_ofPred_eq]
  rfl

/-- A linear objective `obj ⬝ᵥ ·` bounded above on a nonempty polyhedron `{x | M *ᵥ x ≤ r}`
contained in the nonnegative orthant `{x | 0 ≤ x}` attains its maximum at an extreme point. -/
theorem exists_isGreatest_extremePoint_of_nonneg {m : ℕ} {ι : Type*} [Finite ι]
    (M : Matrix ι (Fin m) ℝ) (r : ι → ℝ) (obj : Fin m → ℝ)
    (hne : ({x : Fin m → ℝ | M *ᵥ x ≤ r}).Nonempty)
    (hnn : ∀ x, M *ᵥ x ≤ r → ∀ i : Fin m, 0 ≤ x i)
    (hbdd : BddAbove ((obj ⬝ᵥ ·) '' {x : Fin m → ℝ | M *ᵥ x ≤ r})) :
    ∃ x ∈ ({x : Fin m → ℝ | M *ᵥ x ≤ r}).extremePoints ℝ,
      IsGreatest ((obj ⬝ᵥ ·) '' {x : Fin m → ℝ | M *ᵥ x ≤ r}) (obj ⬝ᵥ x) := by
  obtain ⟨x₀, hx₀, hmax⟩ := Matrix.exists_isGreatest_of_bddAbove M r obj hne hbdd
  let v : ℝ := obj ⬝ᵥ x₀
  let objDual : Module.Dual ℝ (Fin m → ℝ) :=
    { toFun := fun x ↦ obj ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add obj x y
      map_smul' := fun a x ↦ by simp [dotProduct_smul] }
  let f : Option ι → Module.Dual ℝ (Fin m → ℝ) := Option.elim' objDual (negRowDual M)
  let rhs : Option ι → ℝ := Option.elim' v (fun j ↦ -r j)
  have hface_eq : TauCeti.polyhedron f rhs =
      {x | M *ᵥ x ≤ r} ∩ {x | obj ⬝ᵥ x = v} := by
    ext x
    simp only [TauCeti.mem_polyhedron, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have hMx : M *ᵥ x ≤ r := fun j ↦ by
        have h := hx (some j)
        simp only [f, rhs, Option.elim'_some, negRowDual, LinearMap.coe_mk, AddHom.coe_mk,
          neg_le_neg_iff] at h
        exact h
      have hge : v ≤ obj ⬝ᵥ x := by simpa [f, rhs, objDual] using hx none
      have hle : obj ⬝ᵥ x ≤ v := hmax.2 ⟨x, hMx, rfl⟩
      exact ⟨hMx, le_antisymm hle hge⟩
    · rintro ⟨hMx, hEq⟩ o
      cases o with
      | none => simp [f, rhs, objDual, hEq]
      | some j =>
        have h := hMx j
        simp only [f, rhs, Option.elim'_some, negRowDual, LinearMap.coe_mk, AddHom.coe_mk,
          neg_le_neg_iff]
        exact h
  have hface_ne : (TauCeti.polyhedron f rhs).Nonempty := by
    rw [hface_eq]
    exact ⟨x₀, hx₀, rfl⟩
  have hface_nn : ∀ x ∈ TauCeti.polyhedron f rhs, ∀ i : Fin m, 0 ≤ x i := by
    intro x hx
    rw [hface_eq] at hx
    exact hnn x hx.1
  obtain ⟨xstar, hxstar⟩ := exists_mem_extremePoints_polyhedron_of_nonneg f rhs hface_ne hface_nn
  have hface_ext : IsExtreme ℝ {x : Fin m → ℝ | M *ᵥ x ≤ r} (TauCeti.polyhedron f rhs) := by
    rw [hface_eq]
    refine ⟨Set.inter_subset_left, fun x₁ hx₁ x₂ hx₂ x hx hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have h₁ : obj ⬝ᵥ x₁ ≤ v := hmax.2 ⟨x₁, hx₁, rfl⟩
    have h₂ : obj ⬝ᵥ x₂ ≤ v := hmax.2 ⟨x₂, hx₂, rfl⟩
    have hsum : a * (obj ⬝ᵥ x₁) + b * (obj ⬝ᵥ x₂) = v := by
      have hEq : obj ⬝ᵥ (a • x₁ + b • x₂) = v := hx.2
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hEq
      exact hEq
    have heq₁ : obj ⬝ᵥ x₁ = v := by
      by_contra hne₁
      have hlt₁ : obj ⬝ᵥ x₁ < v := lt_of_le_of_ne h₁ hne₁
      have hm₁ : a * (obj ⬝ᵥ x₁) < a * v := mul_lt_mul_of_pos_left hlt₁ ha
      have hm₂ : b * (obj ⬝ᵥ x₂) ≤ b * v := mul_le_mul_of_nonneg_left h₂ hb.le
      have hsum_lt : a * (obj ⬝ᵥ x₁) + b * (obj ⬝ᵥ x₂) < (a + b) * v := by linarith
      rw [hab, one_mul] at hsum_lt
      linarith
    exact ⟨hx₁, heq₁⟩
  have hxstar_ext : xstar ∈ ({x : Fin m → ℝ | M *ᵥ x ≤ r}).extremePoints ℝ :=
    (hface_ext.extremePoints_eq ▸ hxstar).2
  have hxstar_val : obj ⬝ᵥ xstar = v := by
    have hmem : xstar ∈ TauCeti.polyhedron f rhs := extremePoints_subset hxstar
    rw [hface_eq] at hmem
    exact hmem.2
  exact ⟨xstar, hxstar_ext, hxstar_val.symm ▸ hmax⟩

/-- A nonnegative linear objective `obj ⬝ᵥ ·` on a nonempty polyhedron `{x | M *ᵥ x ≤ r}`
contained in `{x | 0 ≤ x}` attains its minimum at an extreme point. -/
theorem exists_isLeast_extremePoint_of_nonneg {m : ℕ} {ι : Type*} [Finite ι]
    (M : Matrix ι (Fin m) ℝ) (r : ι → ℝ) (obj : Fin m → ℝ)
    (hne : ({x : Fin m → ℝ | M *ᵥ x ≤ r}).Nonempty)
    (hnn : ∀ x, M *ᵥ x ≤ r → ∀ i : Fin m, 0 ≤ x i)
    (hobj : ∀ i, 0 ≤ obj i) :
    ∃ x ∈ ({x : Fin m → ℝ | M *ᵥ x ≤ r}).extremePoints ℝ,
      IsLeast ((obj ⬝ᵥ ·) '' {x : Fin m → ℝ | M *ᵥ x ≤ r}) (obj ⬝ᵥ x) := by
  have hbdd : BddAbove (((-obj) ⬝ᵥ ·) '' {x : Fin m → ℝ | M *ᵥ x ≤ r}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [neg_dotProduct, neg_nonpos]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hobj i) (hnn x hx i)
  obtain ⟨xstar, hxstar, hmax⟩ :=
    exists_isGreatest_extremePoint_of_nonneg M r (-obj) hne hnn hbdd
  refine ⟨xstar, hxstar, ⟨xstar, extremePoints_subset hxstar, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hle : (-obj) ⬝ᵥ x ≤ (-obj) ⬝ᵥ xstar := hmax.2 ⟨x, hx, rfl⟩
  rw [neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hle
  exact hle

end PolyhedralLP

section GuessCounting

/-- The finite set of vectors `g : Fin n → Fin (γ + 1)` whose coordinate sum is at most `γ`.
This canonically encodes `{g : Fin n → ℕ | ‖g‖₁ ≤ γ}`. -/
def boundedL1Finset (n γ : ℕ) : Finset (Fin n → Fin (γ + 1)) :=
  Finset.univ.filter fun g ↦ (∑ i : Fin n, (g i : ℕ)) ≤ γ

/-- Elementary counting bound (`main.tex:121`): there are at most `(n + 1) ^ γ` nonnegative integer
vectors `g : Fin n → ℕ` with `‖g‖₁ ≤ γ`. -/
theorem card_boundedL1Finset_le (n γ : ℕ) :
    (boundedL1Finset n γ).card ≤ (n + 1) ^ γ := by
  induction γ with
  | zero =>
    have hsub : boundedL1Finset n 0 ⊆ {fun _ ↦ (0 : Fin 1)} := by
      intro g _
      simp only [Finset.mem_singleton]
      exact funext fun i ↦ Fin.ext (by omega)
    exact le_trans (Finset.card_le_card hsub) (by simp)
  | succ γ ih =>
    -- Map each vector `g` with `∑ g ≤ γ + 1` to either `(none, g')` (when `∑ g ≤ γ`) or
    -- `(some i, decrement g i)` (when `∑ g = γ + 1` and `g i > 0`).
    classical
    let step : (Option (Fin n) × (Fin n → Fin (γ + 1))) → (Fin n → Fin (γ + 2)) :=
      fun p ↦ match p.1 with
      | none => fun i ↦ (p.2 i).castSucc
      | some j => fun i ↦ if i = j then (p.2 i).succ else (p.2 i).castSucc
    have hcover : boundedL1Finset n (γ + 1) ⊆
        (Finset.univ ×ˢ boundedL1Finset n γ).image step := by
      intro g hg
      simp only [boundedL1Finset, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      by_cases hle : (∑ i : Fin n, (g i : ℕ)) ≤ γ
      · refine Finset.mem_image.2 ⟨(none, fun i ↦ ⟨(g i : ℕ), Nat.lt_succ_of_le (le_trans
            (Finset.single_le_sum (f := fun j ↦ (g j : ℕ)) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ i)) hle)⟩),
            Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [boundedL1Finset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hle
        · ext i
          rfl
      · push Not at hle
        have hpos : 0 < ∑ i : Fin n, (g i : ℕ) := lt_of_le_of_lt (Nat.zero_le γ) hle
        obtain ⟨j, _, hjpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
        have hgj : 1 ≤ (g j : ℕ) := Nat.pos_of_ne_zero hjpos
        let g' : Fin n → ℕ := fun i ↦ if i = j then (g i : ℕ) - 1 else (g i : ℕ)
        have hsum' : ∑ i : Fin n, g' i ≤ γ := by
          have hsplit : ∑ i : Fin n, g' i + 1 = ∑ i : Fin n, (g i : ℕ) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
                ← Finset.add_sum_erase _ (fun i ↦ (g i : ℕ)) (Finset.mem_univ j)]
            have hrest : ∑ i ∈ Finset.univ.erase j, g' i =
                ∑ i ∈ Finset.univ.erase j, (g i : ℕ) := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              simp [g', Finset.ne_of_mem_erase hi]
            rw [hrest]
            simp only [g', ↓reduceIte]
            omega
          omega
        let g'Fin : Fin n → Fin (γ + 1) := fun i ↦ ⟨g' i, Nat.lt_succ_of_le (le_trans
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hsum')⟩
        refine Finset.mem_image.2 ⟨(some j, g'Fin),
            Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simp only [boundedL1Finset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hsum'
        · ext i
          by_cases hij : i = j
          · subst hij
            simp only [step, g'Fin, g', ↓reduceIte, Fin.val_succ]
            omega
          · simp [step, g'Fin, g', hij]
    calc (boundedL1Finset n (γ + 1)).card
        ≤ ((Finset.univ ×ˢ boundedL1Finset n γ).image step).card := Finset.card_le_card hcover
      _ ≤ (Finset.univ ×ˢ boundedL1Finset n γ).card := Finset.card_image_le
      _ = (n + 1) * (boundedL1Finset n γ).card := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
      _ ≤ (n + 1) * (n + 1) ^ γ := Nat.mul_le_mul_left _ ih
      _ = (n + 1) ^ (γ + 1) := by rw [pow_succ']

/-- Convert a bounded-$\ell_1$ vector `g : Fin n → Fin (γ + 1)` to `Fin n → ℕ`. -/
def boundedL1ToNat {n γ : ℕ} (g : Fin n → Fin (γ + 1)) : Fin n → ℕ :=
  fun i ↦ (g i : ℕ)

theorem l1NormNat_boundedL1ToNat_le {n γ : ℕ} {g : Fin n → Fin (γ + 1)}
    (hg : g ∈ boundedL1Finset n γ) : l1NormNat (boundedL1ToNat g) ≤ γ := by
  simpa [boundedL1Finset, l1NormNat, boundedL1ToNat] using hg

theorem exists_boundedL1_eq {n γ : ℕ} {g : Fin n → ℕ} (hg : l1NormNat g ≤ γ) :
    ∃ g' ∈ boundedL1Finset n γ, boundedL1ToNat g' = g := by
  let g' : Fin n → Fin (γ + 1) := fun i ↦ ⟨g i, Nat.lt_succ_of_le (le_trans
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hg)⟩
  exact ⟨g', Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩, rfl⟩

end GuessCounting

end Papers.arxiv_1005_3324
