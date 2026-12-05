module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ahmad M. A. Alghamdi and Francesco G. Russo, "A generalization of the probability that the
commutator of two group elements is equal to a given element", arXiv:1004.0934 (v5),
https://arxiv.org/abs/1004.0934. Original paper copyright (c) 2010 Ahmad M. A. Alghamdi and
Francesco G. Russo, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.GroupTheory.Commutator.RelativeProbability

/-!
# Generalized Target-Element Commutativity Probability Definitions (`arXiv:1004.0934v5`)

Core definitions and elementary API for Alghamdi and Russo, *A generalization of the probability
that the commutator of two group elements is equal to a given element* (`arXiv:1004.0934v5`),
building on `PaperLib.GroupTheory.Commutator.RelativeProbability` and `Mathlib` inside
`namespace Papers.«arxiv-1004.0934»`.

## Main declarations

- **Right-extension and bipartite iterated commutators**:
  `iteratedCommRight`, `iteratedCommRight_zero`, `iteratedCommRight_one`,
  `iteratedCommRight_succ`, `iteratedCommRight_snoc`, `iteratedCommRight_one_left`,
  `map_iteratedCommRight`, `iteratedTupleComm`, `iteratedTupleComm_zero_zero`,
  `iteratedTupleComm_zero_succ`, `iteratedTupleComm_succ`, `iteratedTupleComm_succ_zero`,
  `iteratedTupleComm_one_one`, `iteratedTupleComm_one_right`, `iteratedTupleComm_succ_right`,
  `iteratedTupleComm_snoc_right`, `iteratedTupleComm_const_one`, `map_iteratedTupleComm`,
  `subgroupIteratedCommRight`, `subgroupIteratedCommRight_zero`,
  `subgroupIteratedCommRight_one`, `subgroupIteratedCommRight_succ`,
  `subgroupIteratedCommRight_bot_right`, `subgroupIteratedCommRight_bot_left`,
  `map_subgroupIteratedCommRight`, `bipartiteIteratedComm`, `bipartiteIteratedComm_zero_zero`,
  `bipartiteIteratedComm_zero_succ`, `bipartiteIteratedComm_succ`,
  `bipartiteIteratedComm_succ_zero`, `bipartiteIteratedComm_one_one`,
  `bipartiteIteratedComm_succ_one`, `bipartiteIteratedComm_succ_succ_right`,
  `bipartiteIteratedComm_bot_right`, `bipartiteIteratedComm_bot_left`,
  `map_bipartiteIteratedComm`, `iteratedCommRight_mem_subgroupIteratedCommRight`,
  `iteratedTupleComm_mem_bipartiteIteratedComm`.
- **Target-element commutator solution counts and probabilities**:
  `commutatorSolutionCount`, `commutatorSolutionCount_def`, `relCommProbAt`, `relCommProbAt_def`,
  `relCommProbAt_nonneg`, `relCommProbAt_pos_one`, `relCommProbAt_le_one`, `relCommProbAt_congr`,
  `relCommProbAt_one_one_right`, `relCommProbAt_one_one_one`, `relCommProbAt_one_top_top`,
  `sum_commutatorSolutionCount_eq`, `sum_relCommProbAt_eq_one`.
- **Commutator image set and vanishing/unit criteria**:
  `commutatorImageSet`, `mem_commutatorImageSet_iff`, `relCommProbAt_eq_zero_iff`,
  `relCommProbAt_one_eq_one_iff_forall`, `relCommProbAt_one_eq_one_of_bipartiteIteratedComm_eq_bot`,
  `relCommProbAt_one_one_right_eq_one_iff`, `relCommProbAt_one_one_two_eq_one_iff`.
- **`K`-conjugacy classes and trivial-centralizer tuples**:
  `kConjClass`, `kConjClass_def`, `mem_kConjClass_iff`, `mem_kConjClass_self`, `kConjClass_top`,
  `trivialCentralizerTuples`, `mem_trivialCentralizerTuples_zero_iff`,
  `mem_trivialCentralizerTuples_succ_iff`.

## Source correspondence

- `main.tex` (`arXiv:1004.0934v5`):
  - Eqs. (1.1), (1.3), (1.6), (1.7), (2.1), and (2.12) (solution count `\zeta^{(n,m)}(g)` and
    probability `\mathrm{p}_g^{(n,m)}(H, K)`): `commutatorSolutionCount`, `relCommProbAt`,
    `relCommProbAt_one_one_right`, `relCommProbAt_one_one_one`, `relCommProbAt_one_top_top`.
  - Remark 2.1: `commutatorImageSet`, `relCommProbAt_eq_zero_iff`,
    `relCommProbAt_one_eq_one_of_bipartiteIteratedComm_eq_bot`,
    `relCommProbAt_one_one_right_eq_one_iff`, `relCommProbAt_one_one_two_eq_one_iff`.
  - Remark 2.2 / Eq. (2.1) (`[0, 1]` bounds and probability distribution sum over `G`):
    `relCommProbAt_nonneg`, `relCommProbAt_pos_one`, `relCommProbAt_le_one`,
    `sum_commutatorSolutionCount_eq`, `sum_relCommProbAt_eq_one`.
  - `\mathrm{Cl}_K` (lines 190–192) and `Y_{H^n}` (in Theorem 3.3, line 515): `kConjClass`,
    `trivialCentralizerTuples`.

## Formalization notes

- Remark 2.1 states `\mathrm{p}_1^{(n,m)}(H, K) = 1` iff `[_n H, _m K] = 1` for all `n, m ≥ 1`;
  the reverse implication holds for all `(n, m)` and the equivalence holds for `m = 1` (`1 ≤ n`),
  `(n, m) = (1, 2)`, and `H = K` (`1 ≤ n + m`), whereas for `(n, m) = (1, 3)` the forward
  implication fails on `Equiv.Perm (Fin 8)` (see `Papers/arxiv-1004.0934/README.md`).
-/

public section

namespace Papers.arxiv_1004_0934
open Group

open scoped BigOperators commutatorElement

/-! ### Right-extension and bipartite iterated commutators -/

section IteratedCommutatorRight

variable {G : Type*} [Group G]

/-- Right-extension iterated element commutator starting from `u : G` and appending `y : Fin m → G`,
defined by `iteratedCommRight u 0 y = u` and
`iteratedCommRight u (m + 1) y = ⁅iteratedCommRight u m (Fin.init y), y (Fin.last m)⁆`. -/
@[expose]
def iteratedCommRight (u : G) : (m : ℕ) → (Fin m → G) → G
  | 0, _ => u
  | m + 1, y => ⁅iteratedCommRight u m (Fin.init y), y (Fin.last m)⁆

/-- Base case `m = 0` of `iteratedCommRight`. -/
@[simp]
theorem iteratedCommRight_zero (u : G) (y : Fin 0 → G) : iteratedCommRight u 0 y = u := rfl

/-- Length-`1` case `m = 1` of `iteratedCommRight`. -/
@[simp]
theorem iteratedCommRight_one (u : G) (y : Fin 1 → G) :
    iteratedCommRight u 1 y = ⁅u, y 0⁆ := rfl

/-- Recursive unfolding of `iteratedCommRight` at `m + 1`. -/
theorem iteratedCommRight_succ (u : G) (m : ℕ) (y : Fin (m + 1) → G) :
    iteratedCommRight u (m + 1) y = ⁅iteratedCommRight u m (Fin.init y), y (Fin.last m)⁆ := rfl

/-- Appending `z` via `Fin.snoc` extends `iteratedCommRight` on the right by `⁅·, z⁆`. -/
@[simp]
theorem iteratedCommRight_snoc (u : G) (m : ℕ) (y : Fin m → G) (z : G) :
    iteratedCommRight u (m + 1) (Fin.snoc y z) = ⁅iteratedCommRight u m y, z⁆ := by
  rw [iteratedCommRight_succ, Fin.init_snoc, Fin.snoc_last]

/-- Extending `1` on the right by any tuple yields `1`. -/
@[simp]
theorem iteratedCommRight_one_left :
    ∀ (m : ℕ) (y : Fin m → G), iteratedCommRight (1 : G) m y = 1
  | 0, _ => rfl
  | m + 1, y => by
      rw [iteratedCommRight_succ, iteratedCommRight_one_left m (Fin.init y),
        commutatorElement_one_left]

/-- Left-normed iterated element commutator `[x₀, ..., x_{n-1}, y₀, ..., y_{m-1}]` of tuples
`x : Fin n → G` and `y : Fin m → G`, equal to `1` at `(0, 0)`, `leftIteratedComm m y` at
`(0, m + 1)`, and `iteratedCommRight (leftIteratedComm n x) m y` at `(n + 1, m)`. -/
@[expose]
def iteratedTupleComm : (n m : ℕ) → (Fin n → G) → (Fin m → G) → G
  | 0, 0, _, _ => 1
  | 0, m + 1, _, y => leftIteratedComm m y
  | n + 1, m, x, y => iteratedCommRight (leftIteratedComm n x) m y

/-- Base case `(0, 0)` of `iteratedTupleComm`. -/
@[simp]
theorem iteratedTupleComm_zero_zero (x : Fin 0 → G) (y : Fin 0 → G) :
    iteratedTupleComm 0 0 x y = 1 := rfl

/-- Case `(0, m + 1)` of `iteratedTupleComm`. -/
@[simp]
theorem iteratedTupleComm_zero_succ (m : ℕ) (x : Fin 0 → G) (y : Fin (m + 1) → G) :
    iteratedTupleComm 0 (m + 1) x y = leftIteratedComm m y := rfl

/-- Unfolding of `iteratedTupleComm` at `(n + 1, m)`. -/
theorem iteratedTupleComm_succ (n m : ℕ) (x : Fin (n + 1) → G) (y : Fin m → G) :
    iteratedTupleComm (n + 1) m x y = iteratedCommRight (leftIteratedComm n x) m y := rfl

/-- Case `(n + 1, 0)` of `iteratedTupleComm`. -/
@[simp]
theorem iteratedTupleComm_succ_zero (n : ℕ) (x : Fin (n + 1) → G) (y : Fin 0 → G) :
    iteratedTupleComm (n + 1) 0 x y = leftIteratedComm n x := rfl

/-- Binary case `(1, 1)` of `iteratedTupleComm`. -/
theorem iteratedTupleComm_one_one (x : Fin 1 → G) (y : Fin 1 → G) :
    iteratedTupleComm 1 1 x y = ⁅x 0, y 0⁆ := rfl

/-- Length-`1` right slice `iteratedTupleComm n 1 x y` coincides with
`Group.iteratedElemCommutator n x (y 0)`. -/
@[simp]
theorem iteratedTupleComm_one_right (n : ℕ) (x : Fin n → G) (y : Fin 1 → G) :
    iteratedTupleComm n 1 x y = iteratedElemCommutator n x (y 0) := by
  cases n with
  | zero => rw [iteratedTupleComm_zero_succ, leftIteratedComm_zero, iteratedElemCommutator_zero]
  | succ n => rw [iteratedTupleComm_succ, iteratedCommRight_one, iteratedElemCommutator_succ]

/-- Right-step unfolding of `iteratedTupleComm` at `(n + 1, m + 1)`. -/
theorem iteratedTupleComm_succ_right (n m : ℕ) (x : Fin (n + 1) → G) (y : Fin (m + 1) → G) :
    iteratedTupleComm (n + 1) (m + 1) x y =
      ⁅iteratedTupleComm (n + 1) m x (Fin.init y), y (Fin.last m)⁆ := rfl

/-- Appending `z` to the right tuple via `Fin.snoc` extends `iteratedTupleComm (n + 1)` by
`⁅·, z⁆`. -/
@[simp]
theorem iteratedTupleComm_snoc_right (n m : ℕ) (x : Fin (n + 1) → G) (y : Fin m → G) (z : G) :
    iteratedTupleComm (n + 1) (m + 1) x (Fin.snoc y z) =
      ⁅iteratedTupleComm (n + 1) m x y, z⁆ := by
  rw [iteratedTupleComm_succ_right, Fin.init_snoc, Fin.snoc_last]

private lemma leftIteratedComm_const_one :
    ∀ (m : ℕ), leftIteratedComm m (fun _ ↦ (1 : G)) = 1
  | 0 => rfl
  | m + 1 => by
      rw [leftIteratedComm_succ]
      change ⁅leftIteratedComm m (fun _ ↦ (1 : G)), 1⁆ = 1
      rw [leftIteratedComm_const_one m, commutatorElement_one_left]

/-- Evaluating `iteratedTupleComm` on all-identity tuples yields `1`. -/
@[simp]
theorem iteratedTupleComm_const_one (n m : ℕ) :
    iteratedTupleComm n m (fun _ ↦ (1 : G)) (fun _ ↦ (1 : G)) = 1 := by
  cases n with
  | zero =>
      cases m with
      | zero => rfl
      | succ m => rw [iteratedTupleComm_zero_succ, leftIteratedComm_const_one]
  | succ n =>
      rw [iteratedTupleComm_succ, leftIteratedComm_const_one, iteratedCommRight_one_left]

open MonoidHom

/-- Monoid homomorphisms preserve `iteratedCommRight`. -/
@[simp]
theorem map_iteratedCommRight {H F : Type*} [Group H] [FunLike F G H] [MonoidHomClass F G H]
    (φ : F) (u : G) :
    ∀ (m : ℕ) (y : Fin m → G),
      φ (iteratedCommRight u m y) = iteratedCommRight (φ u) m (fun j ↦ φ (y j))
  | 0, _ => rfl
  | m + 1, y => by
      rw [iteratedCommRight_succ, map_commutatorElement,
        map_iteratedCommRight φ u m (Fin.init y), iteratedCommRight_succ]
      rfl

/-- Monoid homomorphisms preserve `iteratedTupleComm`. -/
@[simp]
theorem map_iteratedTupleComm {H F : Type*} [Group H] [FunLike F G H] [MonoidHomClass F G H]
    (φ : F) (n m : ℕ) (x : Fin n → G) (y : Fin m → G) :
    φ (iteratedTupleComm n m x y) =
      iteratedTupleComm n m (fun i ↦ φ (x i)) (fun j ↦ φ (y j)) := by
  cases n with
  | zero =>
      cases m with
      | zero => simp only [iteratedTupleComm_zero_zero, map_one]
      | succ m =>
          rw [iteratedTupleComm_zero_succ, map_leftIteratedComm,
            iteratedTupleComm_zero_succ]
  | succ n =>
      rw [iteratedTupleComm_succ, map_iteratedCommRight, map_leftIteratedComm,
        iteratedTupleComm_succ]

open Subgroup

/-- Right-extension iterated subgroup commutator `[L, K, ..., K]` with `m` copies of `K`,
defined by `subgroupIteratedCommRight L 0 K = L` and
`subgroupIteratedCommRight L (m + 1) K = ⁅subgroupIteratedCommRight L m K, K⁆`. -/
@[expose]
def subgroupIteratedCommRight (L : Subgroup G) : ℕ → Subgroup G → Subgroup G
  | 0, _ => L
  | m + 1, K => ⁅subgroupIteratedCommRight L m K, K⁆

/-- Base case `m = 0` of `subgroupIteratedCommRight`. -/
@[simp]
theorem subgroupIteratedCommRight_zero (L K : Subgroup G) :
    subgroupIteratedCommRight L 0 K = L := rfl

/-- Length-`1` case `m = 1` of `subgroupIteratedCommRight`. -/
@[simp]
theorem subgroupIteratedCommRight_one (L K : Subgroup G) :
    subgroupIteratedCommRight L 1 K = ⁅L, K⁆ := rfl

/-- Recursive unfolding of `subgroupIteratedCommRight` at `m + 1`. -/
theorem subgroupIteratedCommRight_succ (L : Subgroup G) (m : ℕ) (K : Subgroup G) :
    subgroupIteratedCommRight L (m + 1) K = ⁅subgroupIteratedCommRight L m K, K⁆ := rfl

/-- Extending any subgroup `L` on the right by `m + 1` copies of `⊥` yields `⊥`. -/
@[simp]
theorem subgroupIteratedCommRight_bot_right (L : Subgroup G) (m : ℕ) :
    subgroupIteratedCommRight L (m + 1) ⊥ = ⊥ := by
  rw [subgroupIteratedCommRight_succ, Subgroup.commutator_bot_right]

/-- Extending `⊥` on the right by any number of copies of `K` yields `⊥`. -/
@[simp]
theorem subgroupIteratedCommRight_bot_left :
    ∀ (m : ℕ) (K : Subgroup G), subgroupIteratedCommRight (⊥ : Subgroup G) m K = ⊥
  | 0, _ => rfl
  | m + 1, K => by
      rw [subgroupIteratedCommRight_succ, subgroupIteratedCommRight_bot_left m K,
        Subgroup.commutator_bot_left]

/-- Monoid homomorphisms commute with `subgroupIteratedCommRight` via `Subgroup.map`. -/
@[simp]
theorem map_subgroupIteratedCommRight {H : Type*} [Group H] (φ : G →* H) (L : Subgroup G) :
    ∀ (m : ℕ) (K : Subgroup G),
      (subgroupIteratedCommRight L m K).map φ = subgroupIteratedCommRight (L.map φ) m (K.map φ)
  | 0, _ => rfl
  | m + 1, K => by
      rw [subgroupIteratedCommRight_succ, Subgroup.map_commutator,
        map_subgroupIteratedCommRight φ L m K, subgroupIteratedCommRight_succ]

/-- Bipartite iterated subgroup commutator `[_n H, _m K]`, defined as `⊥` at `(0, 0)`,
`Subgroup.leftIteratedComm m (fun _ ↦ K)` at `(0, m + 1)`, and
`subgroupIteratedCommRight (Subgroup.leftIteratedComm n (fun _ ↦ H)) m K` at `(n + 1, m)`. -/
@[expose]
def bipartiteIteratedComm : (n m : ℕ) → Subgroup G → Subgroup G → Subgroup G
  | 0, 0, _, _ => ⊥
  | 0, m + 1, _, K => Subgroup.leftIteratedComm m (fun _ ↦ K)
  | n + 1, m, H, K => subgroupIteratedCommRight (Subgroup.leftIteratedComm n (fun _ ↦ H)) m K

/-- Base case `(0, 0)` of `bipartiteIteratedComm`. -/
@[simp]
theorem bipartiteIteratedComm_zero_zero (H K : Subgroup G) :
    bipartiteIteratedComm 0 0 H K = ⊥ := rfl

/-- Case `(0, m + 1)` of `bipartiteIteratedComm`. -/
@[simp]
theorem bipartiteIteratedComm_zero_succ (m : ℕ) (H K : Subgroup G) :
    bipartiteIteratedComm 0 (m + 1) H K = Subgroup.leftIteratedComm m (fun _ ↦ K) := rfl

/-- Unfolding of `bipartiteIteratedComm` at `(n + 1, m)`. -/
theorem bipartiteIteratedComm_succ (n m : ℕ) (H K : Subgroup G) :
    bipartiteIteratedComm (n + 1) m H K =
      subgroupIteratedCommRight (Subgroup.leftIteratedComm n (fun _ ↦ H)) m K := rfl

/-- Case `(n + 1, 0)` of `bipartiteIteratedComm`. -/
@[simp]
theorem bipartiteIteratedComm_succ_zero (n : ℕ) (H K : Subgroup G) :
    bipartiteIteratedComm (n + 1) 0 H K = Subgroup.leftIteratedComm n (fun _ ↦ H) := rfl

/-- Binary case `(1, 1)` of `bipartiteIteratedComm`. -/
theorem bipartiteIteratedComm_one_one (H K : Subgroup G) :
    bipartiteIteratedComm 1 1 H K = ⁅H, K⁆ := rfl

/-- Length-`1` right slice `bipartiteIteratedComm (n + 1) 1 H K` coincides with
`Subgroup.iteratedCommutator (n + 1) (fun _ ↦ H) K`. -/
@[simp]
theorem bipartiteIteratedComm_succ_one (n : ℕ) (H K : Subgroup G) :
    bipartiteIteratedComm (n + 1) 1 H K = Subgroup.iteratedCommutator (n + 1) (fun _ ↦ H) K := by
  rw [bipartiteIteratedComm_succ, subgroupIteratedCommRight_one, Subgroup.iteratedCommutator_succ]

/-- Right-step unfolding of `bipartiteIteratedComm` at `(n + 1, m + 1)`. -/
theorem bipartiteIteratedComm_succ_succ_right (n m : ℕ) (H K : Subgroup G) :
    bipartiteIteratedComm (n + 1) (m + 1) H K = ⁅bipartiteIteratedComm (n + 1) m H K, K⁆ := rfl

private lemma leftIteratedComm_const_bot :
    ∀ (m : ℕ), Subgroup.leftIteratedComm m (fun _ ↦ (⊥ : Subgroup G)) = ⊥
  | 0 => rfl
  | m + 1 => by
      rw [Subgroup.leftIteratedComm_succ]
      change ⁅Subgroup.leftIteratedComm m (fun _ ↦ (⊥ : Subgroup G)), (⊥ : Subgroup G)⁆ = ⊥
      rw [Subgroup.commutator_bot_right]

/-- Whenever `1 ≤ m`, `bipartiteIteratedComm n m H ⊥ = ⊥`. -/
@[simp]
theorem bipartiteIteratedComm_bot_right (n : ℕ) {m : ℕ} (hm : 1 ≤ m) (H : Subgroup G) :
    bipartiteIteratedComm n m H ⊥ = ⊥ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm
  rw [hk]
  cases n with
  | zero => rw [bipartiteIteratedComm_zero_succ, leftIteratedComm_const_bot]
  | succ n => rw [bipartiteIteratedComm_succ, subgroupIteratedCommRight_bot_right]

/-- Whenever `1 ≤ n`, `bipartiteIteratedComm n m ⊥ K = ⊥`. -/
@[simp]
theorem bipartiteIteratedComm_bot_left {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (K : Subgroup G) :
    bipartiteIteratedComm n m ⊥ K = ⊥ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn
  rw [hk, bipartiteIteratedComm_succ, leftIteratedComm_const_bot,
    subgroupIteratedCommRight_bot_left]

/-- Monoid homomorphisms commute with `bipartiteIteratedComm` via `Subgroup.map`. -/
@[simp]
theorem map_bipartiteIteratedComm {H' : Type*} [Group H'] (φ : G →* H')
    (n m : ℕ) (H K : Subgroup G) :
    (bipartiteIteratedComm n m H K).map φ =
      bipartiteIteratedComm n m (H.map φ) (K.map φ) := by
  cases n with
  | zero =>
      cases m with
      | zero => simp only [bipartiteIteratedComm_zero_zero, Subgroup.map_bot]
      | succ m =>
          rw [bipartiteIteratedComm_zero_succ, Subgroup.map_leftIteratedComm,
            bipartiteIteratedComm_zero_succ]
  | succ n =>
      rw [bipartiteIteratedComm_succ, map_subgroupIteratedCommRight, Subgroup.map_leftIteratedComm,
        bipartiteIteratedComm_succ]

/-- Every right-extension iterated element commutator starting in `L` with right entries in `K`
lies in `subgroupIteratedCommRight L m K`. -/
theorem iteratedCommRight_mem_subgroupIteratedCommRight {u : G} {L : Subgroup G} {K : Subgroup G}
    (hu : u ∈ L) :
    ∀ {m : ℕ} {y : Fin m → G}, (∀ j, y j ∈ K) →
      iteratedCommRight u m y ∈ subgroupIteratedCommRight L m K
  | 0, _, _ => hu
  | m + 1, _, hy =>
      Subgroup.commutator_mem_commutator
        (iteratedCommRight_mem_subgroupIteratedCommRight hu fun j ↦ hy j.castSucc)
        (hy (Fin.last m))

/-- Every iterated tuple commutator `iteratedTupleComm n m x y` with `x i ∈ H` and `y j ∈ K` lies
in `bipartiteIteratedComm n m H K`. -/
theorem iteratedTupleComm_mem_bipartiteIteratedComm {n m : ℕ} {H K : Subgroup G}
    {x : Fin n → G} {y : Fin m → G} (hx : ∀ i, x i ∈ H) (hy : ∀ j, y j ∈ K) :
    iteratedTupleComm n m x y ∈ bipartiteIteratedComm n m H K := by
  cases n with
  | zero =>
      cases m with
      | zero => exact Subgroup.one_mem _
      | succ m =>
          rw [iteratedTupleComm_zero_succ, bipartiteIteratedComm_zero_succ]
          exact leftIteratedComm_mem_leftIteratedComm hy
  | succ n =>
      rw [iteratedTupleComm_succ, bipartiteIteratedComm_succ]
      exact iteratedCommRight_mem_subgroupIteratedCommRight
        (leftIteratedComm_mem_leftIteratedComm hx) hy

end IteratedCommutatorRight

/-! ### Generalized target-element commutativity probability -/

section TargetCommutativityProbability

variable {G : Type*} [Group G]

/-- Number of solution tuples `(x, y) : (Fin n → H) × (Fin m → K)` satisfying
`iteratedTupleComm n m (fun i ↦ (x i : G)) (fun j ↦ (y j : G)) = g` (`0` if infinite). -/
@[expose]
noncomputable def commutatorSolutionCount (g : G) (n m : ℕ) (H K : Subgroup G) : ℕ :=
  Nat.card {p : (Fin n → H) × (Fin m → K) //
    iteratedTupleComm n m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g}

/-- Definitional unfolding of `commutatorSolutionCount`. -/
theorem commutatorSolutionCount_def (g : G) (n m : ℕ) (H K : Subgroup G) :
    commutatorSolutionCount g n m H K =
      Nat.card {p : (Fin n → H) × (Fin m → K) //
        iteratedTupleComm n m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g} := rfl

/-- Generalized target-element commutativity probability `p_g^{(n,m)}(H, K)`: the fraction of
tuples `(x, y) : (Fin n → H) × (Fin m → K)` with iterated commutator equal to `g` (`0` if
infinite). -/
@[expose]
noncomputable def relCommProbAt (g : G) (n m : ℕ) (H K : Subgroup G) : ℚ :=
  (commutatorSolutionCount g n m H K : ℚ) /
    ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m)

/-- Definitional unfolding of `relCommProbAt`. -/
theorem relCommProbAt_def (g : G) (n m : ℕ) (H K : Subgroup G) :
    relCommProbAt g n m H K =
      (commutatorSolutionCount g n m H K : ℚ) /
        ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m) := rfl

/-- The generalized target-element commutativity probability is nonnegative. -/
theorem relCommProbAt_nonneg (g : G) (n m : ℕ) (H K : Subgroup G) :
    0 ≤ relCommProbAt g n m H K :=
  div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) n) (pow_nonneg (Nat.cast_nonneg _) m))

/-- At target `1`, the generalized commutativity probability is strictly positive in any finite
group. -/
theorem relCommProbAt_pos_one [Finite G] (n m : ℕ) (H K : Subgroup G) :
    0 < relCommProbAt 1 n m H K := by
  rw [relCommProbAt_def, commutatorSolutionCount_def]
  refine div_pos (Nat.cast_pos.mpr (Finite.card_pos_iff.mpr ?_))
    (mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) n)
      (pow_pos (Nat.cast_pos.mpr Nat.card_pos) m))
  exact ⟨⟨(fun _ ↦ 1, fun _ ↦ 1), iteratedTupleComm_const_one n m⟩⟩

/-- The generalized target-element commutativity probability is at most `1` in any finite group. -/
theorem relCommProbAt_le_one [Finite G] (g : G) (n m : ℕ) (H K : Subgroup G) :
    relCommProbAt g n m H K ≤ 1 := by
  rw [relCommProbAt_def, commutatorSolutionCount_def]
  refine div_le_one_of_le₀ ?_
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) n) (pow_nonneg (Nat.cast_nonneg _) m))
  have hcard : Nat.card ((Fin n → H) × (Fin m → K)) = Nat.card H ^ n * Nat.card K ^ m := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin]
  norm_cast
  rw [← hcard]
  exact Finite.card_subtype_le fun p : (Fin n → H) × (Fin m → K) ↦
    iteratedTupleComm n m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g

/-- Group isomorphisms preserve `commutatorSolutionCount` via `Subgroup.map`. -/
theorem commutatorSolutionCount_congr {G' : Type*} [Group G'] (e : G ≃* G')
    (g : G) (n m : ℕ) (H K : Subgroup G) :
    commutatorSolutionCount (e g) n m (H.map (e : G →* G')) (K.map (e : G →* G')) =
      commutatorSolutionCount g n m H K := by
  let eH := e.subgroupMap H
  let eK := e.subgroupMap K
  rw [commutatorSolutionCount_def, commutatorSolutionCount_def]
  refine Nat.card_congr
    { toFun := fun q ↦ ⟨(fun i ↦ eH.symm (q.1.1 i), fun j ↦ eK.symm (q.1.2 j)), ?_⟩
      invFun := fun p ↦ ⟨(fun i ↦ eH (p.1.1 i), fun j ↦ eK (p.1.2 j)), ?_⟩
      left_inv := fun q ↦
        Subtype.ext (Prod.ext (funext fun i ↦ eH.apply_symm_apply _)
          (funext fun j ↦ eK.apply_symm_apply _))
      right_inv := fun p ↦
        Subtype.ext (Prod.ext (funext fun i ↦ eH.symm_apply_apply _)
          (funext fun j ↦ eK.symm_apply_apply _)) }
  · have hmap := congrArg (e.symm : G' →* G) q.2
    rw [map_iteratedTupleComm] at hmap
    simpa [eH, eK, MulEquiv.subgroupMap_symm_apply] using hmap
  · have hmap := congrArg (e : G →* G') p.2
    rw [map_iteratedTupleComm] at hmap
    simpa [eH, eK] using hmap

/-- Group isomorphisms preserve `relCommProbAt` via `Subgroup.map`. -/
theorem relCommProbAt_congr {G' : Type*} [Group G'] (e : G ≃* G')
    (g : G) (n m : ℕ) (H K : Subgroup G) :
    relCommProbAt (e g) n m (H.map (e : G →* G')) (K.map (e : G →* G')) =
      relCommProbAt g n m H K := by
  let eH := e.subgroupMap H
  let eK := e.subgroupMap K
  rw [relCommProbAt_def, relCommProbAt_def, commutatorSolutionCount_congr,
    Nat.card_congr eH.symm.toEquiv, Nat.card_congr eK.symm.toEquiv]

/-- At target `1` and right length `m = 1`, `relCommProbAt 1 n 1 H K` coincides with
`Group.multRelCommProb n H K`. -/
theorem relCommProbAt_one_one_right (n : ℕ) (H K : Subgroup G) :
    relCommProbAt 1 n 1 H K = multRelCommProb n H K := by
  have hnum : commutatorSolutionCount (1 : G) n 1 H K =
      Nat.card {p : (Fin n → H) × K //
        iteratedElemCommutator n (fun i ↦ (p.1 i : G)) (p.2 : G) = 1} := by
    rw [commutatorSolutionCount_def]
    refine Nat.card_congr
      { toFun := fun p ↦ ⟨(p.1.1, p.1.2 0), by simpa [iteratedTupleComm_one_right] using p.2⟩
        invFun := fun q ↦ ⟨(q.1.1, fun _ ↦ q.1.2), by
          simpa [iteratedTupleComm_one_right] using q.2⟩
        left_inv := fun p ↦
          Subtype.ext (Prod.ext rfl (funext fun j ↦ by rw [Fin.eq_zero j]))
        right_inv := fun _ ↦ rfl }
  rw [relCommProbAt_def, multRelCommProb_def, hnum, pow_one]

/-- At `(n, m) = (1, 1)` and target `1`, `relCommProbAt 1 1 1 H K` coincides with
`Group.relCommProb H K`. -/
theorem relCommProbAt_one_one_one (H K : Subgroup G) :
    relCommProbAt 1 1 1 H K = relCommProb H K := by
  rw [relCommProbAt_one_one_right, multRelCommProb_one_eq_relCommProb]

/-- At `(n, m) = (1, 1)`, target `1`, and subgroups `(⊤, ⊤)`, `relCommProbAt` coincides
with `commProb G`. -/
theorem relCommProbAt_one_top_top :
    relCommProbAt (1 : G) 1 1 ⊤ ⊤ = commProb G := by
  rw [relCommProbAt_one_one_one, relCommProb_top_top_eq_commProb]

/-- The target-element commutator solution counts partition `(Fin n → H) × (Fin m → K)`, so their
sum over `g : G` equals `Nat.card H ^ n * Nat.card K ^ m`. -/
theorem sum_commutatorSolutionCount_eq [Fintype G] (n m : ℕ) (H K : Subgroup G) :
    ∑ g : G, commutatorSolutionCount g n m H K = Nat.card H ^ n * Nat.card K ^ m := by
  have heqv : ((Fin n → H) × (Fin m → K)) ≃
      Σ g : G, {p : (Fin n → H) × (Fin m → K) //
        iteratedTupleComm n m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)) = g} :=
    { toFun := fun p ↦
        ⟨iteratedTupleComm n m (fun i ↦ (p.1 i : G)) (fun j ↦ (p.2 j : G)), ⟨p, rfl⟩⟩
      invFun := fun q ↦ q.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl }
  have hcard : Nat.card ((Fin n → H) × (Fin m → K)) = Nat.card H ^ n * Nat.card K ^ m := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin]
  rw [← hcard, Nat.card_congr heqv, Nat.card_sigma]
  rfl

/-- The generalized target-element commutativity probabilities sum to `1` over `g : G`. -/
theorem sum_relCommProbAt_eq_one [Fintype G] (n m : ℕ) (H K : Subgroup G) :
    ∑ g : G, relCommProbAt g n m H K = 1 := by
  have hden : (Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m ≠ 0 :=
    (mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) n)
      (pow_pos (Nat.cast_pos.mpr Nat.card_pos) m)).ne'
  simp only [relCommProbAt_def, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, sum_commutatorSolutionCount_eq, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_pow, mul_inv_cancel₀ hden]

/-- Set of elements of `G` realizable as iterated tuple commutators from `H^n × K^m`. -/
@[expose]
def commutatorImageSet (n m : ℕ) (H K : Subgroup G) : Set G :=
  {g : G | ∃ (x : Fin n → H) (y : Fin m → K),
    iteratedTupleComm n m (fun i ↦ (x i : G)) (fun j ↦ (y j : G)) = g}

/-- Membership characterization for `commutatorImageSet`. -/
@[simp]
theorem mem_commutatorImageSet_iff {g : G} {n m : ℕ} {H K : Subgroup G} :
    g ∈ commutatorImageSet n m H K ↔
      ∃ (x : Fin n → H) (y : Fin m → K),
        iteratedTupleComm n m (fun i ↦ (x i : G)) (fun j ↦ (y j : G)) = g := Iff.rfl

/-- In a finite group, `relCommProbAt g n m H K = 0` iff `g` does not lie in
`commutatorImageSet n m H K`. -/
theorem relCommProbAt_eq_zero_iff [Finite G] (g : G) (n m : ℕ) (H K : Subgroup G) :
    relCommProbAt g n m H K = 0 ↔ g ∉ commutatorImageSet n m H K := by
  have hden : (Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m ≠ 0 :=
    (mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) n)
      (pow_pos (Nat.cast_pos.mpr Nat.card_pos) m)).ne'
  rw [relCommProbAt_def, div_eq_zero_iff, or_iff_left hden, Nat.cast_eq_zero,
    commutatorSolutionCount_def, Nat.card_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ?_⟩
  · rcases h with h | h
    · rw [isEmpty_subtype] at h
      rintro ⟨x, y, hxy⟩
      exact h (x, y) hxy
    · exact (not_finite_iff_infinite.mpr h Subtype.finite).elim
  · rw [isEmpty_subtype]
    rintro ⟨x, y⟩ hxy
    exact h ⟨x, y, hxy⟩

private lemma natCard_subtype_eq_iff {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {x : α // P x} = Nat.card α ↔ ∀ x : α, P x := by
  classical
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨fun h x ↦ ?_, fun hall ↦ by simp [hall]⟩
  have huniv : Finset.univ.filter P = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge
  exact (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ x)).2

/-- In a finite group, `relCommProbAt 1 n m H K = 1` iff every tuple in `(Fin n → H) × (Fin m → K)`
has iterated commutator equal to `1`. -/
theorem relCommProbAt_one_eq_one_iff_forall [Finite G] (n m : ℕ) (H K : Subgroup G) :
    relCommProbAt 1 n m H K = 1 ↔
      ∀ (x : Fin n → H) (y : Fin m → K),
        iteratedTupleComm n m (fun i ↦ (x i : G)) (fun j ↦ (y j : G)) = 1 := by
  have hden : (Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ^ m ≠ 0 :=
    (mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) n)
      (pow_pos (Nat.cast_pos.mpr Nat.card_pos) m)).ne'
  have hcard : Nat.card ((Fin n → H) × (Fin m → K)) = Nat.card H ^ n * Nat.card K ^ m := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin]
  rw [relCommProbAt_def, div_eq_one_iff_eq hden, commutatorSolutionCount_def, ← Nat.cast_pow,
    ← Nat.cast_pow, ← Nat.cast_mul, ← hcard, Nat.cast_inj, natCard_subtype_eq_iff]
  exact ⟨fun h x y ↦ h (x, y), fun h ⟨x, y⟩ ↦ h x y⟩

/-- In a finite group, if `bipartiteIteratedComm n m H K = ⊥`, then
`relCommProbAt 1 n m H K = 1`. -/
theorem relCommProbAt_one_eq_one_of_bipartiteIteratedComm_eq_bot [Finite G]
    {n m : ℕ} {H K : Subgroup G} (h : bipartiteIteratedComm n m H K = ⊥) :
    relCommProbAt 1 n m H K = 1 := by
  rw [relCommProbAt_one_eq_one_iff_forall]
  intro x y
  have hmem := iteratedTupleComm_mem_bipartiteIteratedComm (H := H) (K := K)
    (fun i ↦ (x i).2) (fun j ↦ (y j).2)
  rwa [h, Subgroup.mem_bot] at hmem

/-- In a finite group, for `1 ≤ n`, `relCommProbAt 1 n 1 H K = 1` iff
`bipartiteIteratedComm n 1 H K = ⊥`. -/
theorem relCommProbAt_one_one_right_eq_one_iff [Finite G] {n : ℕ} (hn : 1 ≤ n)
    (H K : Subgroup G) :
    relCommProbAt 1 n 1 H K = 1 ↔ bipartiteIteratedComm n 1 H K = ⊥ := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn
  rw [hk, relCommProbAt_one_one_right, multRelCommProb_eq_one_iff,
    bipartiteIteratedComm_succ_one]

/-- In a finite group, `relCommProbAt 1 1 2 H K = 1` iff
`bipartiteIteratedComm 1 2 H K = ⊥`. -/
theorem relCommProbAt_one_one_two_eq_one_iff [Finite G] (H K : Subgroup G) :
    relCommProbAt 1 1 2 H K = 1 ↔ bipartiteIteratedComm 1 2 H K = ⊥ := by
  rw [relCommProbAt_one_eq_one_iff_forall, bipartiteIteratedComm_succ_succ_right,
    bipartiteIteratedComm_one_one, Subgroup.commutator_eq_bot_iff_le_centralizer,
    Subgroup.commutator_le]
  refine ⟨fun hall h hh k₁ hk₁ ↦ Subgroup.mem_centralizer_iff.mpr fun k₂ hk₂ ↦ ?_,
    fun hall x y ↦ ?_⟩
  · have h1 := hall (fun _ ↦ ⟨h, hh⟩) (fun j : Fin 2 ↦ if j = 0 then ⟨k₁, hk₁⟩ else ⟨k₂, hk₂⟩)
    rw [iteratedTupleComm_succ_right, iteratedTupleComm_one_one, Fin.init_def] at h1
    have h2 : ⁅⁅h, k₁⁆, k₂⁆ = 1 := by simpa using h1
    exact (commutatorElement_eq_one_iff_mul_comm.mp h2).symm
  · have hmem := Subgroup.mem_centralizer_iff.mp
      (hall (x 0 : G) (x 0).2 (y 0 : G) (y 0).2) (y 1 : G) (y 1).2
    have hcomm : ⁅⁅(x 0 : G), (y 0 : G)⁆, (y 1 : G)⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr hmem.symm
    rw [iteratedTupleComm_succ_right, iteratedTupleComm_one_one]
    exact hcomm

/-- `K`-conjugacy class `{k * u * k⁻¹ | k ∈ K}` of `u : G`. -/
@[expose]
def kConjClass (K : Subgroup G) (u : G) : Set G :=
  {v : G | ∃ k : K, (k : G) * u * (k : G)⁻¹ = v}

/-- Definitional unfolding of `kConjClass`. -/
theorem kConjClass_def (K : Subgroup G) (u : G) :
    kConjClass K u = {v : G | ∃ k : K, (k : G) * u * (k : G)⁻¹ = v} := rfl

/-- Membership characterization for `kConjClass`. -/
theorem mem_kConjClass_iff {K : Subgroup G} {u v : G} :
    v ∈ kConjClass K u ↔ ∃ k : K, (k : G) * u * (k : G)⁻¹ = v := Iff.rfl

/-- Every element `u : G` belongs to its own `K`-conjugacy class. -/
@[simp]
theorem mem_kConjClass_self {K : Subgroup G} {u : G} : u ∈ kConjClass K u :=
  ⟨1, by simp⟩

/-- The `⊤`-conjugacy class of `u : G` equals `(ConjClasses.mk u).carrier`. -/
theorem kConjClass_top (u : G) : kConjClass ⊤ u = (ConjClasses.mk u).carrier := by
  ext v
  rw [mem_kConjClass_iff, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
    isConj_comm, isConj_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨(k : G), hk⟩, fun ⟨g, hg⟩ ↦ ⟨⟨g, Subgroup.mem_top g⟩, hg⟩⟩

/-- Set of `n`-tuples `x : Fin n → H` whose left-normed iterated commutator has trivial
`K`-centralizer (`K = ⊥` when `n = 0`, and
`K ⊓ Subgroup.centralizer {leftIteratedComm n' (fun i ↦ (x i : G))} = ⊥` when `n = n' + 1`). -/
@[expose]
def trivialCentralizerTuples : (n : ℕ) → (H K : Subgroup G) → Set (Fin n → H)
  | 0, _, K => Set.ofPred fun _ ↦ K = ⊥
  | n + 1, _, K =>
      {x | K ⊓ Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))} = ⊥}

/-- Membership characterization for `trivialCentralizerTuples` at `0`. -/
@[simp]
theorem mem_trivialCentralizerTuples_zero_iff {H K : Subgroup G} {x : Fin 0 → H} :
    x ∈ trivialCentralizerTuples 0 H K ↔ K = ⊥ := Iff.rfl

/-- Membership characterization for `trivialCentralizerTuples` at `n + 1`. -/
@[simp]
theorem mem_trivialCentralizerTuples_succ_iff {n : ℕ} {H K : Subgroup G}
    {x : Fin (n + 1) → H} :
    x ∈ trivialCentralizerTuples (n + 1) H K ↔
      K ⊓ Subgroup.centralizer {leftIteratedComm n (fun i ↦ (x i : G))} = ⊥ := Iff.rfl

end TargetCommutativityProbability

end Papers.arxiv_1004_0934
