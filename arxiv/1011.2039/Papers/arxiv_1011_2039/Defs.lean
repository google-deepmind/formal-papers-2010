module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Xu, Yong Yao, "An algorithm for
   determining copositive matrices", arXiv:1011.2039, https://arxiv.org/abs/1011.2039. Original
   paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the COPOMATRIX Algorithm

Foundational definitions and basic API for Jia Xu and Yong Yao's simplex-subdivision algorithm
(`COPOMATRIX`) for determining copositivity of real symmetric matrices:

1. **Simplex vertices and midpoints**: canonical basis vertices `stdVertex i = eᵢ` and edge
   midpoints `edgeMidpoint i j = (eᵢ + eⱼ) / 2` in `ℝᵐ`.
2. **Polytope slices**: the negative half-space slice `negHalfspacePolytope α = T⁻`, the
   index-partitioned polytope `slicePolytope m a b = [[a₁,…,aₛ], [b₁,…,bₜ]]ₘ`, and the canonical
   prefix/suffix polytope `specialSlicePolytope m k = Lₖ⁻`.
3. **Matrix block decomposition and sign normalization**: principal block extractors (`topLeft`,
   `offDiagCol`, `trailingSubmatrix`), Schur-type matrix `schurComplementMat A = α₁₁ A₂ - α αᵀ`,
   and positive diagonal sign-normalization `normalizedBlockMat A = Â`.
4. **Simplicial subdivisions**: `IsSimplicialSubdivision P S` requiring vertices in `P`, full cover
   by closed simplices, and pairwise disjoint relative interiors.
5. **Copositivity and congruence**: copositivity (`IsCopositive`), strict copositivity
   (`IsStrictlyCopositive`), entrywise nonnegativity/positivity sufficient conditions, and
   positive diagonal congruence invariance (`isCopositive_diagonal_congr_iff`,
   `isStrictlyCopositive_diagonal_congr_iff`).

## Main declarations

- `Papers.arxiv_1011_2039.stdVertex`, `Papers.arxiv_1011_2039.edgeMidpoint`.
- `Papers.arxiv_1011_2039.negHalfspacePolytope`, `Papers.arxiv_1011_2039.ValidSliceLists`,
  `Papers.arxiv_1011_2039.slicePolytope`, `Papers.arxiv_1011_2039.specialSlicePolytope`.
- `Papers.arxiv_1011_2039.topLeft`, `Papers.arxiv_1011_2039.offDiagCol`,
  `Papers.arxiv_1011_2039.trailingSubmatrix`, `Papers.arxiv_1011_2039.schurComplementMat`,
  `Papers.arxiv_1011_2039.diagScaleVec`, `Papers.arxiv_1011_2039.signVec`,
  `Papers.arxiv_1011_2039.fullDiagScaleVec`, `Papers.arxiv_1011_2039.normalizedBlockMat`.
- `Papers.arxiv_1011_2039.IsSimplicialSubdivision`.
- `Papers.arxiv_1011_2039.IsCopositive`, `Papers.arxiv_1011_2039.IsStrictlyCopositive`,
  `Papers.arxiv_1011_2039.isCopositive_of_nonneg_entries`,
  `Papers.arxiv_1011_2039.isStrictlyCopositive_of_pos_entries`,
  `Papers.arxiv_1011_2039.isCopositive_diagonal_congr_iff`,
  `Papers.arxiv_1011_2039.isStrictlyCopositive_diagonal_congr_iff`.

## Source correspondence

Corresponds to `yaoyong.tex`:
- Section 1 (`yaoyong.tex:160-338`): `IsCopositive`, `IsStrictlyCopositive`, `stdVertex`,
  `negHalfspacePolytope`, `topLeft`, `offDiagCol`, `trailingSubmatrix`, `schurComplementMat`,
  `diagScaleVec`, `signVec`, `fullDiagScaleVec`, `normalizedBlockMat`,
  `IsSimplicialSubdivision`.
- Section 2.1 (`\label{def1}`, `yaoyong.tex:347-374`): `ValidSliceLists`, `slicePolytope`,
  `specialSlicePolytope`.
- Section 2.2 (`yaoyong.tex:383-385`): `edgeMidpoint`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_1011_2039

abbrev Convexity.StdSimplex (𝕜 ι : Type*) [Semiring 𝕜] [PartialOrder 𝕜] [Fintype ι] :
    Set (ι → 𝕜) :=
  {f | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1}

/-! ### Standard simplex vertices and edge midpoints -/

section Vertices

/-- The `i`-th canonical vertex `eᵢ = Pi.single i 1` of the standard simplex `Δₘ`. -/
def stdVertex {m : ℕ} (i : Fin m) : Fin m → ℝ :=
  Pi.single i (1 : ℝ)

/-- Definitional unfolding of `stdVertex`. -/
theorem stdVertex_def {m : ℕ} (i : Fin m) :
    stdVertex i = Pi.single i (1 : ℝ) :=
  rfl

/-- Coordinate evaluation of `stdVertex`. -/
@[simp]
theorem stdVertex_apply {m : ℕ} (i j : Fin m) :
    stdVertex i j = if j = i then 1 else 0 :=
  Pi.single_apply i (1 : ℝ) j

/-- Every coordinate of `stdVertex i` is nonnegative. -/
theorem stdVertex_nonneg {m : ℕ} (i j : Fin m) : 0 ≤ stdVertex i j := by
  simp only [stdVertex_apply]
  split_ifs <;> norm_num

/-- The coordinates of `stdVertex i` sum to `1`. -/
theorem sum_stdVertex {m : ℕ} (i : Fin m) : ∑ j : Fin m, stdVertex i j = 1 := by
  simp only [stdVertex_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem convex_stdSimplex_fin (m : ℕ) : Convex ℝ (Convexity.StdSimplex ℝ (Fin m)) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

/-- Every point of the standard simplex `Convexity.StdSimplex ℝ (Fin m)` is nonzero. -/
theorem ne_zero_of_mem_stdSimplex {m : ℕ} {y : Fin m → ℝ}
    (hy : y ∈ Convexity.StdSimplex ℝ (Fin m)) :
    y ≠ 0 := by
  intro h0
  have hsum := hy.2
  simp [h0] at hsum

/-- Every canonical vertex belongs to `Convexity.StdSimplex ℝ (Fin m)`. -/
theorem stdVertex_mem_stdSimplex {m : ℕ} (i : Fin m) :
    stdVertex i ∈ Convexity.StdSimplex ℝ (Fin m) :=
  ⟨stdVertex_nonneg i, sum_stdVertex i⟩

/-- The map `i ↦ stdVertex i` is injective. -/
theorem stdVertex_injective {m : ℕ} : Function.Injective (@stdVertex m) := by
  intro i j hij
  have h := congr_fun hij j
  simp only [stdVertex_apply, ↓reduceIte] at h
  split_ifs at h with hji
  · exact hji.symm
  · norm_num at h

/-- The edge midpoint `Mᵢⱼ = (eᵢ + eⱼ) / 2` between vertices `eᵢ` and `eⱼ`. -/
def edgeMidpoint {m : ℕ} (i j : Fin m) : Fin m → ℝ :=
  (1 / 2 : ℝ) • (stdVertex i + stdVertex j)

/-- Definitional unfolding of `edgeMidpoint`. -/
theorem edgeMidpoint_def {m : ℕ} (i j : Fin m) :
    edgeMidpoint i j = (1 / 2 : ℝ) • (stdVertex i + stdVertex j) :=
  rfl

/-- Coordinate evaluation of `edgeMidpoint`. -/
@[simp]
theorem edgeMidpoint_apply {m : ℕ} (i j k : Fin m) :
    edgeMidpoint i j k = ((if k = i then (1 : ℝ) else 0) + (if k = j then 1 else 0)) / 2 := by
  simp only [edgeMidpoint_def, Pi.smul_apply, Pi.add_apply, stdVertex_apply, smul_eq_mul]
  ring

/-- Symmetry of `edgeMidpoint` in its two vertex indices. -/
theorem edgeMidpoint_comm {m : ℕ} (i j : Fin m) :
    edgeMidpoint i j = edgeMidpoint j i := by
  simp only [edgeMidpoint_def, add_comm]

/-- Self-midpoint `Mᵢᵢ = eᵢ`. -/
@[simp]
theorem edgeMidpoint_self {m : ℕ} (i : Fin m) :
    edgeMidpoint i i = stdVertex i := by
  ext k
  simp only [edgeMidpoint_apply, stdVertex_apply]
  split_ifs <;> norm_num

/-- Every coordinate of `edgeMidpoint i j` is nonnegative. -/
theorem edgeMidpoint_nonneg {m : ℕ} (i j k : Fin m) : 0 ≤ edgeMidpoint i j k := by
  simp only [edgeMidpoint_apply]
  split_ifs <;> norm_num

/-- The coordinates of `edgeMidpoint i j` sum to `1`. -/
theorem sum_edgeMidpoint {m : ℕ} (i j : Fin m) : ∑ k : Fin m, edgeMidpoint i j k = 1 := by
  simp only [edgeMidpoint_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
    Finset.sum_add_distrib, sum_stdVertex]
  norm_num

/-- Every edge midpoint belongs to `Convexity.StdSimplex ℝ (Fin m)`. -/
theorem edgeMidpoint_mem_stdSimplex {m : ℕ} (i j : Fin m) :
    edgeMidpoint i j ∈ Convexity.StdSimplex ℝ (Fin m) :=
  ⟨fun k ↦ edgeMidpoint_nonneg i j k, sum_edgeMidpoint i j⟩

end Vertices

/-! ### Polytopes `T⁻`, `[[a₁,…,aₛ], [b₁,…,bₜ]]ₘ`, and `Lₖ⁻` -/

section Polytopes

/-- The convex polytope `T⁻ = {y ∈ Δₘ | αᵀ y ≤ 0}` cut from the standard simplex by `αᵀ y ≤ 0`. -/
def negHalfspacePolytope {m : ℕ} (α : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {y ∈ Convexity.StdSimplex ℝ (Fin m) | α ⬝ᵥ y ≤ 0}

/-- Definitional unfolding of `negHalfspacePolytope`. -/
theorem negHalfspacePolytope_def {m : ℕ} (α : Fin m → ℝ) :
    negHalfspacePolytope α = {y ∈ Convexity.StdSimplex ℝ (Fin m) | α ⬝ᵥ y ≤ 0} :=
  rfl

/-- Membership characterization for `negHalfspacePolytope`. -/
@[simp]
theorem mem_negHalfspacePolytope_iff {m : ℕ} {α y : Fin m → ℝ} :
    y ∈ negHalfspacePolytope α ↔ y ∈ Convexity.StdSimplex ℝ (Fin m) ∧ α ⬝ᵥ y ≤ 0 :=
  Iff.rfl

/-- `negHalfspacePolytope α` is convex. -/
theorem convex_negHalfspacePolytope {m : ℕ} (α : Fin m → ℝ) :
    Convex ℝ (negHalfspacePolytope α) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_stdSimplex_fin m hx.1 hy.1 ha hb hab, ?_⟩
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin m, α i * (a * x i + b * y i) =
      a * (∑ i : Fin m, α i * x i) + b * (∑ i : Fin m, α i * y i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx.2)
    (mul_nonpos_of_nonneg_of_nonpos hb hy.2)

/-- Validity condition on index lists `(a, b)` for `[[a₁,…,aₛ], [b₁,…,bₜ]]ₘ`:
both lists have pairwise distinct elements, are disjoint, and `b` is nonempty (`t ≥ 1`). -/
def ValidSliceLists (m : ℕ) (a b : List (Fin m)) : Prop :=
  a.Nodup ∧ b.Nodup ∧ List.Disjoint a b ∧ b ≠ []

/-- Definitional unfolding of `ValidSliceLists`. -/
theorem validSliceLists_def (m : ℕ) (a b : List (Fin m)) :
    ValidSliceLists m a b = (a.Nodup ∧ b.Nodup ∧ List.Disjoint a b ∧ b ≠ []) :=
  rfl

/-- Characterization of `ValidSliceLists`. -/
@[simp]
theorem validSliceLists_iff {m : ℕ} {a b : List (Fin m)} :
    ValidSliceLists m a b ↔ a.Nodup ∧ b.Nodup ∧ List.Disjoint a b ∧ b ≠ [] :=
  Iff.rfl

/-- The convex polytope `[[a₁,…,aₛ], [b₁,…,bₜ]]ₘ` in `Δₘ`: points `y ∈ Δₘ` supported on `a ∪ b`
satisfying `∑_{i ∈ a} yᵢ - ∑_{j ∈ b} yⱼ ≤ 0`. -/
def slicePolytope (m : ℕ) (a b : List (Fin m)) : Set (Fin m → ℝ) :=
  {y ∈ Convexity.StdSimplex ℝ (Fin m) |
    (∑ i ∈ a.toFinset, y i) - (∑ j ∈ b.toFinset, y j) ≤ 0 ∧
      ∀ k : Fin m, k ∉ a → k ∉ b → y k = 0}

/-- Definitional unfolding of `slicePolytope`. -/
theorem slicePolytope_def (m : ℕ) (a b : List (Fin m)) :
    slicePolytope m a b =
      {y ∈ Convexity.StdSimplex ℝ (Fin m) |
        (∑ i ∈ a.toFinset, y i) - (∑ j ∈ b.toFinset, y j) ≤ 0 ∧
          ∀ k : Fin m, k ∉ a → k ∉ b → y k = 0} :=
  rfl

/-- Membership characterization for `slicePolytope`. -/
@[simp]
theorem mem_slicePolytope_iff {m : ℕ} {a b : List (Fin m)} {y : Fin m → ℝ} :
    y ∈ slicePolytope m a b ↔
      y ∈ Convexity.StdSimplex ℝ (Fin m) ∧
        (∑ i ∈ a.toFinset, y i) - (∑ j ∈ b.toFinset, y j) ≤ 0 ∧
        ∀ k : Fin m, k ∉ a → k ∉ b → y k = 0 :=
  Iff.rfl

/-- `slicePolytope m a b` is convex. -/
theorem convex_slicePolytope (m : ℕ) (a b : List (Fin m)) :
    Convex ℝ (slicePolytope m a b) := by
  intro x hx y hy c d hc hd hcd
  refine ⟨convex_stdSimplex_fin m hx.1 hy.1 hc hd hcd, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hlin : (c * ∑ i ∈ a.toFinset, x i) + (d * ∑ i ∈ a.toFinset, y i) -
        ((c * ∑ j ∈ b.toFinset, x j) + (d * ∑ j ∈ b.toFinset, y j)) =
        c * ((∑ i ∈ a.toFinset, x i) - (∑ j ∈ b.toFinset, x j)) +
          d * ((∑ i ∈ a.toFinset, y i) - (∑ j ∈ b.toFinset, y j)) := by
      ring
    rw [hlin]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc hx.2.1)
      (mul_nonpos_of_nonneg_of_nonpos hd hy.2.1)
  · intro k hka hkb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2.2 k hka hkb, hy.2.2 k hka hkb,
      mul_zero, add_zero]

/-- Every canonical basis vector `eⱼ` with `j ∈ b` belongs to `slicePolytope m a b` when `a` and
`b` are disjoint. -/
theorem stdVertex_mem_slicePolytope {m : ℕ} {a b : List (Fin m)} (hdisj : List.Disjoint a b)
    {j : Fin m} (hj : j ∈ b) :
    stdVertex j ∈ slicePolytope m a b := by
  refine ⟨stdVertex_mem_stdSimplex j, ?_, ?_⟩
  · have hja : j ∉ a := fun hja ↦ hdisj hja hj
    have hsum_a : ∑ i ∈ a.toFinset, stdVertex j i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [stdVertex_apply, ite_eq_right_iff, one_ne_zero]
      rintro rfl
      exact hja (List.mem_toFinset.mp hi)
    have hsum_b : ∑ i ∈ b.toFinset, stdVertex j i = 1 := by
      simp only [stdVertex_apply, Finset.sum_ite_eq', List.mem_toFinset, hj, ↓reduceIte]
    linarith
  · intro k _ hkb
    simp only [stdVertex_apply, ite_eq_right_iff, one_ne_zero]
    rintro rfl
    exact hkb hj

/-- Every midpoint `Mᵢⱼ` with `i ∈ a` and `j ∈ b` belongs to `slicePolytope m a b` when `a` and
`b` are disjoint. -/
theorem edgeMidpoint_mem_slicePolytope {m : ℕ} {a b : List (Fin m)} (hdisj : List.Disjoint a b)
    {i j : Fin m} (hi : i ∈ a) (hj : j ∈ b) :
    edgeMidpoint i j ∈ slicePolytope m a b := by
  have hij : i ≠ j := by
    rintro rfl
    exact hdisj hi hj
  refine ⟨edgeMidpoint_mem_stdSimplex i j, ?_, ?_⟩
  · have hsum_a : ∑ u ∈ a.toFinset, edgeMidpoint i j u = 1 / 2 := by
      have hterm : ∀ u ∈ a.toFinset, edgeMidpoint i j u = if u = i then (1 / 2 : ℝ) else 0 := by
        intro u hu
        have huj : u ≠ j := by
          rintro rfl
          exact hdisj (List.mem_toFinset.mp hu) hj
        simp only [edgeMidpoint_apply, huj, ↓reduceIte, add_zero]
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hterm]
      simp [List.mem_toFinset.mpr hi]
    have hsum_b : ∑ u ∈ b.toFinset, edgeMidpoint i j u = 1 / 2 := by
      have hterm : ∀ u ∈ b.toFinset, edgeMidpoint i j u = if u = j then (1 / 2 : ℝ) else 0 := by
        intro u hu
        have hui : u ≠ i := by
          rintro rfl
          exact hdisj hi (List.mem_toFinset.mp hu)
        simp only [edgeMidpoint_apply, hui, ↓reduceIte, zero_add]
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hterm]
      simp [List.mem_toFinset.mpr hj]
    linarith
  · intro k hka hkb
    have hki : k ≠ i := fun h ↦ hka (h ▸ hi)
    have hkj : k ≠ j := fun h ↦ hkb (h ▸ hj)
    simp [edgeMidpoint_apply, hki, hkj]

/-- The special polytope `Lₖ⁻ = [[1,…,k], [k+1,…,m]]ₘ` (0-indexed: first `k` coordinates minus
the remaining `m - k` coordinates `≤ 0`). -/
def specialSlicePolytope (m k : ℕ) : Set (Fin m → ℝ) :=
  slicePolytope m ((List.finRange m).take k) ((List.finRange m).drop k)

/-- Definitional unfolding of `specialSlicePolytope`. -/
theorem specialSlicePolytope_def (m k : ℕ) :
    specialSlicePolytope m k =
      slicePolytope m ((List.finRange m).take k) ((List.finRange m).drop k) :=
  rfl

/-- Validity of the prefix/suffix index lists of `Lₖ⁻` whenever `k < m`. -/
theorem validSliceLists_specialSlice {m k : ℕ} (hk : k < m) :
    ValidSliceLists m ((List.finRange m).take k) ((List.finRange m).drop k) := by
  have hnodup : (List.finRange m).Nodup := List.nodup_finRange m
  have happ : (List.finRange m).take k ++ (List.finRange m).drop k = List.finRange m :=
    List.take_append_drop k (List.finRange m)
  rw [← happ] at hnodup
  rcases List.nodup_append.mp hnodup with ⟨ht, hd, hdisj⟩
  refine ⟨ht, hd, fun x hxt hxd ↦ hdisj x hxt x hxd rfl, ?_⟩
  intro hnil
  have hlen := congr_arg List.length hnil
  simp only [List.length_drop, List.length_finRange, List.length_nil] at hlen
  omega

/-- Membership characterization for `specialSlicePolytope m k` (`Lₖ⁻`). -/
theorem mem_specialSlicePolytope_iff {m k : ℕ} {y : Fin m → ℝ} :
    y ∈ specialSlicePolytope m k ↔
      y ∈ Convexity.StdSimplex ℝ (Fin m) ∧
        (∑ i : Fin m with i.val < k, y i) - (∑ j : Fin m with k ≤ j.val, y j) ≤ 0 := by
  simp only [specialSlicePolytope_def, mem_slicePolytope_iff]
  have htake :
      ((List.finRange m).take k).toFinset = Finset.univ.filter (fun i : Fin m ↦ i.val < k) := by
    ext i
    simp only [List.mem_toFinset, List.mem_take_iff_getElem, List.length_finRange,
      List.getElem_finRange, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      simp only [Fin.val_cast]
      omega
    · intro hik
      exact ⟨i.val, by omega, Fin.ext rfl⟩
  have hdrop :
      ((List.finRange m).drop k).toFinset = Finset.univ.filter (fun i : Fin m ↦ k ≤ i.val) := by
    ext i
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_drop_iff_getElem, List.length_finRange, List.getElem_finRange]
    constructor
    · rintro ⟨j, hj, rfl⟩
      simp
    · intro hik
      refine ⟨i.val - k, by omega, Fin.ext ?_⟩
      simp only [Fin.val_cast]
      omega
  rw [htake, hdrop]
  refine ⟨fun ⟨hy, hsum, _⟩ ↦ ⟨hy, hsum⟩, fun ⟨hy, hsum⟩ ↦ ⟨hy, hsum, ?_⟩⟩
  intro u hu1 hu2
  exfalso
  have hmem : u ∈ (List.finRange m).take k ++ (List.finRange m).drop k := by
    rw [List.take_append_drop]
    exact List.mem_finRange u
  rcases List.mem_append.mp hmem with h1 | h2
  · exact hu1 h1
  · exact hu2 h2

end Polytopes

/-! ### Block matrix decomposition and diagonal sign-normalization -/

section BlockMatrix

/-- Top-left entry `α₁₁ = A 0 0` of a block matrix `A ∈ ℝ^{(n+1)×(n+1)}`. -/
def topLeft {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  A 0 0

/-- Definitional unfolding of `topLeft`. -/
theorem topLeft_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    topLeft A = A 0 0 :=
  rfl

/-- First-column off-diagonal vector `α = (A_{1,0},…,A_{n,0})ᵀ` of `A ∈ ℝ^{(n+1)×(n+1)}`. -/
def offDiagCol {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun i ↦ A i.succ 0

/-- Definitional unfolding of `offDiagCol`. -/
theorem offDiagCol_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    offDiagCol A = fun i ↦ A i.succ 0 :=
  rfl

/-- Coordinate evaluation of `offDiagCol`. -/
@[simp]
theorem offDiagCol_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin n) :
    offDiagCol A i = A i.succ 0 :=
  rfl

/-- Trailing `n × n` principal submatrix `A₂` of `A ∈ ℝ^{(n+1)×(n+1)}`. -/
def trailingSubmatrix {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  A.submatrix Fin.succ Fin.succ

/-- Definitional unfolding of `trailingSubmatrix`. -/
theorem trailingSubmatrix_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    trailingSubmatrix A = A.submatrix Fin.succ Fin.succ :=
  rfl

/-- Entry evaluation of `trailingSubmatrix`. -/
@[simp]
theorem trailingSubmatrix_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin n) :
    trailingSubmatrix A i j = A i.succ j.succ :=
  rfl

/-- The Schur-type matrix `B = α₁₁ A₂ - α αᵀ`. -/
def schurComplementMat {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  topLeft A • trailingSubmatrix A - Matrix.vecMulVec (offDiagCol A) (offDiagCol A)

/-- Definitional unfolding of `schurComplementMat`. -/
theorem schurComplementMat_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    schurComplementMat A =
      topLeft A • trailingSubmatrix A - Matrix.vecMulVec (offDiagCol A) (offDiagCol A) :=
  rfl

/-- Entry evaluation of `schurComplementMat`. -/
@[simp]
theorem schurComplementMat_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i j : Fin n) :
    schurComplementMat A i j = A 0 0 * A i.succ j.succ - A i.succ 0 * A j.succ 0 :=
  rfl

/-- Positive diagonal scaling vector `d` with `dᵢ = 1` if `αᵢ = 0` and `|αᵢ|⁻¹` otherwise. -/
def diagScaleVec {n : ℕ} (α : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if α i = 0 then 1 else |α i|⁻¹

/-- Definitional unfolding of `diagScaleVec`. -/
theorem diagScaleVec_def {n : ℕ} (α : Fin n → ℝ) :
    diagScaleVec α = fun i ↦ if α i = 0 then 1 else |α i|⁻¹ :=
  rfl

/-- Coordinate evaluation of `diagScaleVec`. -/
@[simp]
theorem diagScaleVec_apply {n : ℕ} (α : Fin n → ℝ) (i : Fin n) :
    diagScaleVec α i = if α i = 0 then 1 else |α i|⁻¹ :=
  rfl

/-- Every entry of `diagScaleVec α` is strictly positive. -/
theorem diagScaleVec_pos {n : ℕ} (α : Fin n → ℝ) (i : Fin n) :
    0 < diagScaleVec α i := by
  simp only [diagScaleVec_apply]
  split_ifs with h
  · norm_num
  · exact inv_pos.mpr (abs_pos.mpr h)

/-- Real sign vector `βᵢ = sign(αᵢ) ∈ {-1, 0, 1}`. -/
def signVec {n : ℕ} (α : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if 0 < α i then 1 else if α i < 0 then -1 else 0

/-- Definitional unfolding of `signVec`. -/
theorem signVec_def {n : ℕ} (α : Fin n → ℝ) :
    signVec α = fun i ↦ if 0 < α i then 1 else if α i < 0 then -1 else 0 :=
  rfl

/-- Coordinate evaluation of `signVec`. -/
@[simp]
theorem signVec_apply {n : ℕ} (α : Fin n → ℝ) (i : Fin n) :
    signVec α i = if 0 < α i then 1 else if α i < 0 then -1 else 0 :=
  rfl

/-- Scaling `α i` by `diagScaleVec α i` yields `signVec α i`. -/
theorem signVec_eq_mul_diagScaleVec {n : ℕ} (α : Fin n → ℝ) (i : Fin n) :
    signVec α i = diagScaleVec α i * α i := by
  simp only [signVec_apply, diagScaleVec_apply]
  rcases lt_trichotomy (α i) 0 with hneg | hzero | hpos
  · have hne : α i ≠ 0 := hneg.ne
    have hnotpos : ¬ (0 < α i) := not_lt.mpr hneg.le
    simp only [hnotpos, ↓reduceIte, hneg, hne, abs_of_neg hneg]
    field_simp [hne]
  · simp [hzero]
  · have hne : α i ≠ 0 := hpos.ne'
    simp only [hpos, ↓reduceIte, hne, abs_of_pos hpos]
    field_simp [hne]

/-- Every entry of `signVec α` belongs to `{1, -1, 0}`. -/
theorem signVec_mem_trichotomy {n : ℕ} (α : Fin n → ℝ) (i : Fin n) :
    signVec α i = 1 ∨ signVec α i = -1 ∨ signVec α i = 0 := by
  simp only [signVec_apply]
  split_ifs <;> simp

/-- Full `(n + 1)`-dimensional positive diagonal scaling vector `(1, d)`. -/
def fullDiagScaleVec {n : ℕ} (α : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cases 1 (diagScaleVec α)

/-- Definitional unfolding of `fullDiagScaleVec`. -/
theorem fullDiagScaleVec_def {n : ℕ} (α : Fin n → ℝ) :
    fullDiagScaleVec α = Fin.cases 1 (diagScaleVec α) :=
  rfl

/-- Every entry of `fullDiagScaleVec α` is strictly positive. -/
theorem fullDiagScaleVec_pos {n : ℕ} (α : Fin n → ℝ) (i : Fin (n + 1)) :
    0 < fullDiagScaleVec α i := by
  refine Fin.cases ?_ ?_ i
  · norm_num [fullDiagScaleVec_def]
  · intro j
    simpa [fullDiagScaleVec_def] using diagScaleVec_pos α j

/-- Normalized block matrix `Â = diag(1, D) A diag(1, D)` with off-diagonal entries in
`{-1, 0, 1}`. -/
def normalizedBlockMat {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (fullDiagScaleVec (offDiagCol A)) * A *
    Matrix.diagonal (fullDiagScaleVec (offDiagCol A))

/-- Definitional unfolding of `normalizedBlockMat`. -/
theorem normalizedBlockMat_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    normalizedBlockMat A =
      Matrix.diagonal (fullDiagScaleVec (offDiagCol A)) * A *
        Matrix.diagonal (fullDiagScaleVec (offDiagCol A)) :=
  rfl

/-- Top-left entry of `normalizedBlockMat A` equals `topLeft A`. -/
@[simp]
theorem topLeft_normalizedBlockMat {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    topLeft (normalizedBlockMat A) = topLeft A := by
  simp [topLeft_def, normalizedBlockMat_def, fullDiagScaleVec_def]

/-- First-column off-diagonal vector of `normalizedBlockMat A` equals `signVec (offDiagCol A)`. -/
@[simp]
theorem offDiagCol_normalizedBlockMat {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    offDiagCol (normalizedBlockMat A) = signVec (offDiagCol A) := by
  ext i
  simp only [offDiagCol_apply, normalizedBlockMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
    fullDiagScaleVec_def, Fin.cases_succ, Fin.cases_zero, mul_one]
  exact (signVec_eq_mul_diagScaleVec (offDiagCol A) i).symm

/-- Trailing submatrix of `normalizedBlockMat A` equals `D * A₂ * D`. -/
@[simp]
theorem trailingSubmatrix_normalizedBlockMat {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    trailingSubmatrix (normalizedBlockMat A) =
      Matrix.diagonal (diagScaleVec (offDiagCol A)) * trailingSubmatrix A *
        Matrix.diagonal (diagScaleVec (offDiagCol A)) := by
  ext i j
  simp [trailingSubmatrix_def, normalizedBlockMat_def, fullDiagScaleVec_def]

/-- Symmetry of `A` is inherited by `trailingSubmatrix A`. -/
theorem isHermitian_trailingSubmatrix {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsHermitian) :
    (trailingSubmatrix A).IsHermitian := by
  ext i j
  simpa [trailingSubmatrix_def] using congr_fun (congr_fun hA i.succ) j.succ

/-- Symmetry of `A` is inherited by `schurComplementMat A`. -/
theorem isHermitian_schurComplementMat {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsHermitian) :
    (schurComplementMat A).IsHermitian := by
  ext i j
  have h2 := congr_fun (congr_fun hA i.succ) j.succ
  simp only [Matrix.conjTranspose_apply, star_trivial] at h2
  simp only [Matrix.conjTranspose_apply, star_trivial, schurComplementMat_apply, h2]
  ring

/-- Symmetry of `A` is inherited by `normalizedBlockMat A`. -/
theorem isHermitian_normalizedBlockMat {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsHermitian) :
    (normalizedBlockMat A).IsHermitian := by
  ext i j
  have hij := congr_fun (congr_fun hA i) j
  simp only [Matrix.conjTranspose_apply, star_trivial] at hij ⊢
  simp only [normalizedBlockMat_def, Matrix.diagonal_mul, Matrix.mul_diagonal, hij]
  ring

end BlockMatrix

/-! ### Simplicial subdivisions -/

section Subdivision

/-- A list `S` of `d`-simplices in `ℝᵐ` is a *simplicial subdivision* of `P` if every simplex's
vertices lie in `P`, `P` equals the union of their closed interiors, and distinct simplices in `S`
have disjoint relative interiors. -/
def IsSimplicialSubdivision {m d : ℕ} (P : Set (Fin m → ℝ))
    (S : List (Affine.Simplex ℝ (Fin m → ℝ) d)) : Prop :=
  (∀ σ ∈ S, Set.range σ.points ⊆ P) ∧
    P = ⋃ σ ∈ S, σ.closedInterior ∧
    S.Pairwise (fun σ₁ σ₂ ↦ Disjoint σ₁.interior σ₂.interior)

/-- Definitional unfolding of `IsSimplicialSubdivision`. -/
theorem isSimplicialSubdivision_def {m d : ℕ} (P : Set (Fin m → ℝ))
    (S : List (Affine.Simplex ℝ (Fin m → ℝ) d)) :
    IsSimplicialSubdivision P S =
      ((∀ σ ∈ S, Set.range σ.points ⊆ P) ∧
        P = ⋃ σ ∈ S, σ.closedInterior ∧
        S.Pairwise (fun σ₁ σ₂ ↦ Disjoint σ₁.interior σ₂.interior)) :=
  rfl

/-- Characterization of `IsSimplicialSubdivision`. -/
@[simp]
theorem isSimplicialSubdivision_iff {m d : ℕ} {P : Set (Fin m → ℝ)}
    {S : List (Affine.Simplex ℝ (Fin m → ℝ) d)} :
    IsSimplicialSubdivision P S ↔
      (∀ σ ∈ S, Set.range σ.points ⊆ P) ∧
        P = ⋃ σ ∈ S, σ.closedInterior ∧
        S.Pairwise (fun σ₁ σ₂ ↦ Disjoint σ₁.interior σ₂.interior) :=
  Iff.rfl

end Subdivision

/-! ### Copositivity and positive diagonal congruence invariance -/

section Copositivity

/-- A real `n × n` matrix `A` is *copositive* if `xᵀ A x ≥ 0` for all `x ∈ ℝⁿ` with `x ≥ 0`. -/
def IsCopositive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ x ⬝ᵥ (A *ᵥ x)

/-- Definitional unfolding of `IsCopositive`. -/
theorem isCopositive_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsCopositive A = ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ x ⬝ᵥ (A *ᵥ x) :=
  rfl

/-- A real `n × n` matrix `A` is *strictly copositive* if `xᵀ A x > 0` for all nonzero `x ∈ ℝⁿ`
with `x ≥ 0`. -/
def IsStrictlyCopositive {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x)

/-- Definitional unfolding of `IsStrictlyCopositive`. -/
theorem isStrictlyCopositive_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictlyCopositive A = ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → 0 < x ⬝ᵥ (A *ᵥ x) :=
  rfl

/-- A matrix with all nonnegative entries is copositive. -/
theorem isCopositive_of_nonneg_entries {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : IsCopositive A := by
  intro x hx
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hx i) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hx j))

/-- A matrix with all strictly positive entries is strictly copositive. -/
theorem isStrictlyCopositive_of_pos_entries {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 < A i j) : IsStrictlyCopositive A := by
  intro x hx hx0
  have hex : ∃ i₀, x i₀ ≠ 0 := by
    by_contra h
    apply hx0
    ext i
    by_contra hi
    exact h ⟨i, hi⟩
  rcases hex with ⟨i₀, hi₀⟩
  have hx₀ : 0 < x i₀ := lt_of_le_of_ne (hx i₀) (Ne.symm hi₀)
  simp only [dotProduct, Matrix.mulVec]
  have hrow_nn : ∀ i : Fin n, 0 ≤ x i * ∑ j : Fin n, A i j * x j := fun i ↦
    mul_nonneg (hx i) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j).le (hx j))
  have hinner_pos : 0 < ∑ j : Fin n, A i₀ j * x j := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ A i₀ j * x j)
      (Finset.mem_univ i₀)
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, A i₀ j * x j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i₀ j).le (hx j)
    have hdiag : 0 < A i₀ i₀ * x i₀ := mul_pos (hA i₀ i₀) hx₀
    linarith
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun i : Fin n ↦ x i * ∑ j : Fin n, A i j * x j) (Finset.mem_univ i₀)
  have hrest : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, x i * ∑ j : Fin n, A i j * x j :=
    Finset.sum_nonneg fun i _ ↦ hrow_nn i
  have hterm : 0 < x i₀ * ∑ j : Fin n, A i₀ j * x j := mul_pos hx₀ hinner_pos
  linarith

private theorem dotProduct_diagonal_mul_diagonal_mulVec {n : ℕ}
    (d : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((Matrix.diagonal d * A * Matrix.diagonal d) *ᵥ x) =
      (fun i ↦ d i * x i) ⬝ᵥ (A *ᵥ (fun i ↦ d i * x i)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Positive diagonal congruence preserves and reflects copositivity. -/
theorem isCopositive_diagonal_congr_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    IsCopositive (Matrix.diagonal d * A * Matrix.diagonal d) ↔ IsCopositive A := by
  constructor
  · intro hA x hx
    have hy : ∀ i, 0 ≤ (d i)⁻¹ * x i := fun i ↦ mul_nonneg (inv_nonneg.mpr (hd i).le) (hx i)
    have hq := hA (fun i ↦ (d i)⁻¹ * x i) hy
    rw [dotProduct_diagonal_mul_diagonal_mulVec] at hq
    have heq : (fun i ↦ d i * ((d i)⁻¹ * x i)) = x := by
      ext i
      rw [← mul_assoc, mul_inv_cancel₀ (hd i).ne', one_mul]
    rwa [heq] at hq
  · intro hA x hx
    rw [dotProduct_diagonal_mul_diagonal_mulVec]
    exact hA (fun i ↦ d i * x i) fun i ↦ mul_nonneg (hd i).le (hx i)

/-- Positive diagonal congruence preserves and reflects strict copositivity. -/
theorem isStrictlyCopositive_diagonal_congr_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    IsStrictlyCopositive (Matrix.diagonal d * A * Matrix.diagonal d) ↔ IsStrictlyCopositive A := by
  constructor
  · intro hA x hx hx0
    have hy : ∀ i, 0 ≤ (d i)⁻¹ * x i := fun i ↦ mul_nonneg (inv_nonneg.mpr (hd i).le) (hx i)
    have hy0 : (fun i ↦ (d i)⁻¹ * x i) ≠ 0 := by
      intro h0
      apply hx0
      ext i
      have hi := congr_fun h0 i
      simp only [Pi.zero_apply, mul_eq_zero, inv_eq_zero] at hi
      exact hi.resolve_left (hd i).ne'
    have hq := hA (fun i ↦ (d i)⁻¹ * x i) hy hy0
    rw [dotProduct_diagonal_mul_diagonal_mulVec] at hq
    have heq : (fun i ↦ d i * ((d i)⁻¹ * x i)) = x := by
      ext i
      rw [← mul_assoc, mul_inv_cancel₀ (hd i).ne', one_mul]
    rwa [heq] at hq
  · intro hA x hx hx0
    have hy0 : (fun i ↦ d i * x i) ≠ 0 := by
      intro h0
      apply hx0
      ext i
      have hi := congr_fun h0 i
      simp only [Pi.zero_apply, mul_eq_zero] at hi
      exact hi.resolve_left (hd i).ne'
    rw [dotProduct_diagonal_mul_diagonal_mulVec]
    exact hA (fun i ↦ d i * x i) (fun i ↦ mul_nonneg (hd i).le (hx i)) hy0

end Copositivity

end Papers.arxiv_1011_2039
