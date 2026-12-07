module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Adiprasito, "Characterization of
   polytopes via tilings with similar pieces", arXiv:1011.4651 (v4),
   https://arxiv.org/abs/1011.4651. Original paper copyright (c) 2010 Karim Adiprasito, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.DilationEquiv

import PaperLib.Analysis.PolyhedralBanach.Polytope
import PaperLib.Geometry.Convex.MinkowskiCaratheodory
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Convex.Polyhedron.Extreme

/-!
# Tilings by Convex Bodies, Similarities, and Interior Extreme Points

Foundational definitions and preliminary convex-geometric results for Karim Adiprasito,
*Characterization of polytopes via tilings with similar pieces* (`arXiv:1011.4651v4`).

## Main declarations

- `Papers.«arxiv-1011.4651».IsTiling`, `Papers.«arxiv-1011.4651».IsProperTiling`,
  `Papers.«arxiv-1011.4651».isTiling_singleton`,
  `Papers.«arxiv-1011.4651».IsProperTiling.ssubset_of_mem`,
  `Papers.«arxiv-1011.4651».IsProperTiling.nontrivial`: convex-body tilings, proper ($\ge 2$-tile)
  tilings, strict inclusion of proper tiles, and ambient nontriviality.
- `Papers.«arxiv-1011.4651».simRatio`, `Papers.«arxiv-1011.4651».simOrthogonal`,
  `Papers.«arxiv-1011.4651».dilationToAffineEquiv`, `Papers.«arxiv-1011.4651».IsSimilarSet`,
  `Papers.«arxiv-1011.4651».homothetyDilation`: Mazur–Ulam decomposition
  $f(x) = f(0) + \lambda M(x)$ of similarities $E \simeq^{\mathrm{d}} E$, similarity relation, and
  centered positive homotheties.
- `Papers.«arxiv-1011.4651».simRatio_lt_one_of_mem_isProperTiling`,
  `Papers.«arxiv-1011.4651».simFixedPoint`, `Papers.«arxiv-1011.4651».tipSimplex`: contraction
  ratio $\lambda < 1$ via Haar measure rigidity, fixed points, and tip simplices.
- `Papers.«arxiv-1011.4651».tilingIterate`,
  `Papers.«arxiv-1011.4651».exists_isProperTiling_pow_image_mem`,
  `Papers.«arxiv-1011.4651».tilingInter`,
  `Papers.«arxiv-1011.4651».isProperTiling_tilingInter_singleton`: tile substitution and
  intersection refinements.
- `Papers.«arxiv-1011.4651».exists_separating_halfspaces_of_mem_isTiling`,
  `Papers.«arxiv-1011.4651».finite_extremePoints_inter_interior_of_isTiling`,
  `Papers.«arxiv-1011.4651».isPolytope_of_simFixedPoint_mem_interior`: half-space presentation of
  tiles, finiteness of interior tile extreme points, and polytopality when a similarity fixed point
  lies in $\mathrm{int}(K)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1011.4651v4`):
- Lines 75–76: `IsTiling`, `IsProperTiling`, `IsSimilarSet`.
- Lines 87–89, 126–127: `simRatio`, `simOrthogonal`, `dilationToAffineEquiv`, `homothetyDilation`,
  `simRatio_lt_one_of_mem_isProperTiling`, `simFixedPoint`, `tipSimplex`.
- Lines 107–108: `exists_separating_halfspaces_of_mem_isTiling`,
  `finite_extremePoints_inter_interior_of_isTiling`, `isPolytope_of_simFixedPoint_mem_interior`.
- Lines 112–114: `tilingIterate`, `IsProperTiling.tilingIterate`,
  `exists_isProperTiling_pow_image_mem`, `tilingInter`, `IsTiling.tilingInter`,
  `isProperTiling_tilingInter_singleton`.

## Formalization notes

Note that `main.tex` line 114 writes $T_1 * T_2 := \{P \cap Q \mid P \in T_1,\, Q \in T_2\}$
informally while line 75 requires tiles to be convex bodies;
`Papers.«arxiv-1011.4651».tilingInter` retains the intersections $P \cap Q$ with nonempty interior
so that every element is a convex body while still covering $K_1 \cap K_2$ whenever
$\mathrm{int}(K_1 \cap K_2) \ne \emptyset$.
-/

@[expose] public section

open Convex Filter Function MeasureTheory Metric Set
open PaperLib.Convex
open scoped NNReal ENNReal Pointwise Topology

namespace Papers.arxiv_1011_4651

/-! ### 1. Tilings and proper tilings -/

section TilingsBasic
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A finite collection `T` of subsets of `E` is a **tiling** of `K` if `K` is a full-dimensional
convex body, `T` is finite, every tile `P ∈ T` is a full-dimensional convex body, `⋃₀ T = K`, and
distinct tiles in `T` have disjoint interiors. -/
def IsTiling (K : Set E) (T : Set (Set E)) : Prop :=
  IsConvexBody K ∧ T.Finite ∧ (∀ P ∈ T, IsConvexBody P) ∧ ⋃₀ T = K ∧
    T.Pairwise (fun P Q ↦ Disjoint (interior P) (interior Q))
theorem isTiling_def (K : Set E) (T : Set (Set E)) :
    IsTiling K T = (IsConvexBody K ∧ T.Finite ∧ (∀ P ∈ T, IsConvexBody P) ∧ ⋃₀ T = K ∧
      T.Pairwise (fun P Q ↦ Disjoint (interior P) (interior Q))) := rfl
@[simp, grind =] theorem isTiling_iff {K : Set E} {T : Set (Set E)} :
    IsTiling K T ↔ IsConvexBody K ∧ T.Finite ∧ (∀ P ∈ T, IsConvexBody P) ∧ ⋃₀ T = K ∧
      T.Pairwise (fun P Q ↦ Disjoint (interior P) (interior Q)) := Iff.rfl
theorem IsTiling.isConvexBody {K : Set E} {T : Set (Set E)} (h : IsTiling K T) :
    IsConvexBody K := h.1
theorem IsTiling.finite {K : Set E} {T : Set (Set E)} (h : IsTiling K T) : T.Finite := h.2.1
theorem IsTiling.isConvexBody_of_mem {K : Set E} {T : Set (Set E)} (h : IsTiling K T) {P : Set E}
    (hP : P ∈ T) : IsConvexBody P := h.2.2.1 P hP
theorem IsTiling.sUnion_eq {K : Set E} {T : Set (Set E)} (h : IsTiling K T) :
    ⋃₀ T = K := h.2.2.2.1
theorem IsTiling.pairwise_disjoint_interior {K : Set E} {T : Set (Set E)} (h : IsTiling K T) :
    T.Pairwise (fun P Q ↦ Disjoint (interior P) (interior Q)) := h.2.2.2.2
theorem IsTiling.subset_of_mem {K : Set E} {T : Set (Set E)} (h : IsTiling K T) {P : Set E}
    (hP : P ∈ T) : P ⊆ K := h.sUnion_eq ▸ subset_sUnion_of_mem hP
theorem IsTiling.nonempty {K : Set E} {T : Set (Set E)} (h : IsTiling K T) : T.Nonempty := by
  obtain ⟨x, hx⟩ := h.isConvexBody.nonempty
  obtain ⟨P, hP, -⟩ := mem_sUnion.mp (h.sUnion_eq ▸ hx); exact ⟨P, hP⟩
/-- The trivial one-piece tiling `{K}` of any full-dimensional convex body `K`. -/
theorem isTiling_singleton {K : Set E} (hK : IsConvexBody K) : IsTiling K {K} :=
  ⟨hK, finite_singleton K, fun _ hP ↦ (mem_singleton_iff.mp hP) ▸ hK, sUnion_singleton K,
    pairwise_singleton _ _⟩

/-- A tiling `T` of `K` is **proper** if it consists of at least two tiles (`2 ≤ T.ncard`). -/
def IsProperTiling (K : Set E) (T : Set (Set E)) : Prop := IsTiling K T ∧ 2 ≤ T.ncard
theorem isProperTiling_def (K : Set E) (T : Set (Set E)) :
    IsProperTiling K T = (IsTiling K T ∧ 2 ≤ T.ncard) := rfl
@[simp, grind =] theorem isProperTiling_iff {K : Set E} {T : Set (Set E)} :
    IsProperTiling K T ↔ IsTiling K T ∧ 2 ≤ T.ncard := Iff.rfl
theorem IsProperTiling.isTiling {K : Set E} {T : Set (Set E)} (h : IsProperTiling K T) :
    IsTiling K T := h.1
theorem IsProperTiling.two_le_ncard {K : Set E} {T : Set (Set E)} (h : IsProperTiling K T) :
    2 ≤ T.ncard := h.2
/-- Every tile `P` in a proper tiling `T` is accompanied by at least one distinct tile `Q ∈ T`. -/
theorem IsProperTiling.exists_ne_of_mem {K : Set E} {T : Set (Set E)} (h : IsProperTiling K T)
    {P : Set E} (hP : P ∈ T) : ∃ Q ∈ T, Q ≠ P := by
  by_contra! hall
  have heq : T = {P} := Subset.antisymm (fun Q hQ ↦ mem_singleton_iff.mpr (hall Q hQ))
    (singleton_subset_iff.mpr hP)
  have h2 := h.two_le_ncard; rw [heq, ncard_singleton] at h2; omega
/-- Any real topological vector space admitting a proper tiling is nontrivial. -/
theorem IsProperTiling.nontrivial {K : Set E} {T : Set (Set E)} (h : IsProperTiling K T) :
    Nontrivial E := by
  by_contra hnot; have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnot
  have hTsub : T ⊆ {Set.univ} := fun P hP ↦ by
    obtain ⟨x, hx⟩ := (h.isTiling.isConvexBody_of_mem hP).nonempty
    exact mem_singleton_iff.mpr (eq_univ_of_forall fun y ↦ by
      simpa [Subsingleton.elim y x] using hx)
  have hle := ncard_le_ncard hTsub (finite_singleton _)
  have h2 := h.two_le_ncard; rw [ncard_singleton] at hle; omega
end TilingsBasic

section TilingsNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma closure_interior_eq_self_of_isConvexBody {P : Set E} (hP : IsConvexBody P) :
    closure (interior P) = P := by
  rw [hP.convex.closure_interior_eq_closure_of_nonempty_interior hP.nonempty_interior,
    hP.isClosed.closure_eq]
private lemma disjoint_tile_interior_of_ne {K : Set E} {T : Set (Set E)} (hT : IsTiling K T)
    {P Q : Set E} (hP : P ∈ T) (hQ : Q ∈ T) (hne : P ≠ Q) : Disjoint P (interior Q) := by
  rw [← closure_interior_eq_self_of_isConvexBody (hT.isConvexBody_of_mem hP)]
  exact (hT.pairwise_disjoint_interior hP hQ hne).closure_left isOpen_interior
/-- In a real normed space, every tile `P` of a proper tiling `T` of `K` is a strict subset of
`K`. -/
theorem IsProperTiling.ssubset_of_mem {K : Set E} {T : Set (Set E)} (h : IsProperTiling K T)
    {P : Set E} (hP : P ∈ T) : P ⊂ K := by
  obtain ⟨Q, hQ, hQP⟩ := h.exists_ne_of_mem hP
  obtain ⟨y, hy⟩ := (h.isTiling.isConvexBody_of_mem hQ).nonempty_interior
  have hyP : y ∉ P :=
    disjoint_right.mp (disjoint_tile_interior_of_ne h.isTiling hP hQ hQP.symm) hy
  exact ssubset_iff_subset_ne.mpr ⟨h.isTiling.subset_of_mem hP,
    fun hPK ↦ hyP (hPK ▸ h.isTiling.subset_of_mem hQ (interior_subset hy))⟩
end TilingsNormed

/-! ### 2. Similarities, Mazur–Ulam decomposition, homotheties, and fixed points -/

section SimRatioAndSimilarSet
variable {E : Type*} [NormedAddCommGroup E]
/-- The positive real scaling ratio of a similarity equivalence `f : E ≃ᵈ E`. -/
noncomputable def simRatio (f : E ≃ᵈ E) : ℝ := (Dilation.ratio f : ℝ)
theorem simRatio_def (f : E ≃ᵈ E) : simRatio f = (Dilation.ratio f : ℝ) := rfl
/-- The similarity ratio of `f : E ≃ᵈ E` is strictly positive. -/
theorem simRatio_pos (f : E ≃ᵈ E) : 0 < simRatio f := NNReal.coe_pos.mpr (Dilation.ratio_pos f)
/-- The similarity ratio of `f : E ≃ᵈ E` is nonzero. -/
theorem simRatio_ne_zero (f : E ≃ᵈ E) : simRatio f ≠ 0 := (simRatio_pos f).ne'
/-- Distance scaling of a similarity equivalence `f : E ≃ᵈ E`. -/
theorem dist_dilationEquiv_apply (f : E ≃ᵈ E) (x y : E) :
    dist (f x) (f y) = simRatio f * dist x y := Dilation.dist_eq f x y
@[simp] theorem simRatio_refl : simRatio (DilationEquiv.refl E) = 1 := by simp [simRatio]
@[simp] theorem simRatio_one : simRatio (1 : E ≃ᵈ E) = 1 := simRatio_refl
@[simp] theorem simRatio_trans (f g : E ≃ᵈ E) : simRatio (f.trans g) = simRatio f * simRatio g := by
  simp [simRatio, DilationEquiv.ratio_trans]
@[simp] theorem simRatio_mul (f g : E ≃ᵈ E) : simRatio (f * g) = simRatio f * simRatio g := by
  rw [DilationEquiv.mul_def, simRatio_trans, mul_comm]
@[simp] theorem simRatio_pow (f : E ≃ᵈ E) (n : ℕ) : simRatio (f ^ n) = simRatio f ^ n := by
  simp [simRatio, DilationEquiv.ratio_pow]
@[simp] theorem simRatio_symm (f : E ≃ᵈ E) : simRatio f.symm = (simRatio f)⁻¹ := by
  simp [simRatio, DilationEquiv.ratio_symm]
@[simp] theorem simRatio_inv (f : E ≃ᵈ E) : simRatio f⁻¹ = (simRatio f)⁻¹ := simRatio_symm f
/-- Two subsets `K, L ⊆ E` are **similar** if `f '' K = L` for some similarity `f : E ≃ᵈ E`. -/
def IsSimilarSet (K L : Set E) : Prop := ∃ f : E ≃ᵈ E, f '' K = L
theorem isSimilarSet_def (K L : Set E) : IsSimilarSet K L = ∃ f : E ≃ᵈ E, f '' K = L := rfl
@[simp, grind =] theorem isSimilarSet_iff {K L : Set E} :
    IsSimilarSet K L ↔ ∃ f : E ≃ᵈ E, f '' K = L := Iff.rfl
/-- Every set is similar to itself. -/
theorem IsSimilarSet.refl (K : Set E) : IsSimilarSet K K := ⟨DilationEquiv.refl E, by simp⟩
/-- Symmetry of `IsSimilarSet`. -/
@[symm] theorem IsSimilarSet.symm {K L : Set E} (h : IsSimilarSet K L) : IsSimilarSet L K := by
  obtain ⟨f, rfl⟩ := h; exact ⟨f.symm, by ext x; simp⟩
/-- Transitivity of `IsSimilarSet`. -/
@[trans] theorem IsSimilarSet.trans {K L M : Set E} (hKL : IsSimilarSet K L)
    (hLM : IsSimilarSet L M) : IsSimilarSet K M := by
  obtain ⟨f, rfl⟩ := hKL; obtain ⟨g, rfl⟩ := hLM
  exact ⟨g * f, by rw [DilationEquiv.coe_mul, image_comp]⟩
end SimRatioAndSimilarSet

section Similarities
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The linear isometry part `M_f : E ≃ₗᵢ[ℝ] E` of a similarity `f : E ≃ᵈ E`, constructed via the
Mazur–Ulam theorem on the normalized map `x ↦ (simRatio f)⁻¹ • (f x - f 0)`. -/
noncomputable def simOrthogonal (f : E ≃ᵈ E) : E ≃ₗᵢ[ℝ] E :=
  IsometryEquiv.toRealLinearIsometryEquivOfMapZero
    { toFun := fun x ↦ (simRatio f)⁻¹ • (f x - f 0)
      invFun := fun y ↦ f.symm (f 0 + simRatio f • y)
      left_inv := fun x ↦ by
        change f.symm (f 0 + simRatio f • ((simRatio f)⁻¹ • (f x - f 0))) = x
        rw [smul_inv_smul₀ (simRatio_ne_zero f), add_sub_cancel, f.symm_apply_apply]
      right_inv := fun y ↦ by
        change (simRatio f)⁻¹ • (f (f.symm (f 0 + simRatio f • y)) - f 0) = y
        rw [f.apply_symm_apply, add_sub_cancel_left, inv_smul_smul₀ (simRatio_ne_zero f)]
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        change dist ((simRatio f)⁻¹ • (f x - f 0)) ((simRatio f)⁻¹ • (f y - f 0)) = dist x y
        calc dist ((simRatio f)⁻¹ • (f x - f 0)) ((simRatio f)⁻¹ • (f y - f 0))
            = ‖(simRatio f)⁻¹ • (f x - f y)‖ := by
              rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right]
          _ = (simRatio f)⁻¹ * dist (f x) (f y) := by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (simRatio_pos f).le), dist_eq_norm]
          _ = dist x y := by
              rw [dist_dilationEquiv_apply, inv_mul_cancel_left₀ (simRatio_ne_zero f)] }
    (by simp)
theorem simOrthogonal_apply (f : E ≃ᵈ E) (x : E) :
    simOrthogonal f x = (simRatio f)⁻¹ • (f x - f 0) := rfl
/-- Mazur–Ulam decomposition of a similarity `f : E ≃ᵈ E`. -/
theorem dilationEquiv_apply_eq (f : E ≃ᵈ E) (x : E) :
    f x = f 0 + simRatio f • simOrthogonal f x := by
  rw [simOrthogonal_apply, smul_inv_smul₀ (simRatio_ne_zero f), add_sub_cancel]
/-- Decomposition of a similarity `f : E ≃ᵈ E` around any fixed point `x₀`. -/
theorem dilationEquiv_apply_sub_fixedPoint {f : E ≃ᵈ E} {x₀ : E} (hx₀ : f x₀ = x₀) (x : E) :
    f x = x₀ + simRatio f • simOrthogonal f (x - x₀) := by
  have h0 := dilationEquiv_apply_eq f x₀; rw [hx₀] at h0
  rw [map_sub, smul_sub, dilationEquiv_apply_eq f x]; nth_rw 1 [h0]; abel
@[simp] theorem simOrthogonal_refl : simOrthogonal (DilationEquiv.refl E) =
    LinearIsometryEquiv.refl ℝ E := by ext x; simp [simOrthogonal_apply]
@[simp] theorem simOrthogonal_one : simOrthogonal (1 : E ≃ᵈ E) = 1 := simOrthogonal_refl
@[simp] theorem simOrthogonal_mul (f g : E ≃ᵈ E) :
    simOrthogonal (f * g) = simOrthogonal f * simOrthogonal g := by
  ext x
  have hfg : (f * g) x - (f * g) 0 =
      simRatio (f * g) • (simOrthogonal f (simOrthogonal g x)) := by
    change f (g x) - f (g 0) = _
    rw [dilationEquiv_apply_eq f (g x), dilationEquiv_apply_eq f (g 0), add_sub_add_left_eq_sub,
      ← smul_sub, ← map_sub, dilationEquiv_apply_eq g x, add_sub_cancel_left, map_smul, smul_smul,
      simRatio_mul]
  rw [simOrthogonal_apply, hfg, inv_smul_smul₀ (simRatio_ne_zero (f * g)),
    LinearIsometryEquiv.coe_mul, comp_apply]
@[simp] theorem simOrthogonal_pow (f : E ≃ᵈ E) (n : ℕ) :
    simOrthogonal (f ^ n) = simOrthogonal f ^ n := by
  induction n with | zero => simp | succ k ih => rw [_root_.pow_succ, _root_.pow_succ,
    simOrthogonal_mul, ih]
@[simp] theorem simOrthogonal_symm (f : E ≃ᵈ E) :
    simOrthogonal f.symm = (simOrthogonal f).symm := by
  have hmul : simOrthogonal f.symm * simOrthogonal f = 1 := by
    rw [← simOrthogonal_mul]; change simOrthogonal (f⁻¹ * f) = 1
    rw [inv_mul_cancel, simOrthogonal_one]
  exact mul_eq_one_iff_eq_inv.mp hmul
/-- Reinterpret a similarity equivalence `f : E ≃ᵈ E` as an `ℝ`-affine equivalence `E ≃ᵃ[ℝ] E`. -/
noncomputable def dilationToAffineEquiv (f : E ≃ᵈ E) : E ≃ᵃ[ℝ] E where
  toEquiv := f.toEquiv
  linear := (simOrthogonal f).toLinearEquiv.trans
    (LinearEquiv.smulOfNeZero ℝ E (simRatio f) (simRatio_ne_zero f))
  map_vadd' p v := by
    change f (v + p) = simRatio f • simOrthogonal f v + f p
    rw [dilationEquiv_apply_eq f (v + p), dilationEquiv_apply_eq f p, map_add, smul_add]; abel
@[simp, grind =] theorem dilationToAffineEquiv_apply (f : E ≃ᵈ E) (x : E) :
    dilationToAffineEquiv f x = f x := rfl
@[simp, grind =] theorem dilationToAffineEquiv_symm_apply (f : E ≃ᵈ E) (x : E) :
    (dilationToAffineEquiv f).symm x = f.symm x := rfl
/-- Similarities commute with taking extreme points. -/
theorem dilationEquiv_image_extremePoints (f : E ≃ᵈ E) (S : Set E) :
    f '' S.extremePoints ℝ = (f '' S).extremePoints ℝ := by
  let e := dilationToAffineEquiv f
  have hseg (a b : E) : f '' openSegment ℝ a b = openSegment ℝ (f a) (f b) :=
    image_openSegment ℝ e.toAffineMap a b
  ext y; obtain ⟨x, rfl⟩ := f.surjective y
  rw [f.injective.mem_set_image, mem_extremePoints, mem_extremePoints]
  refine and_congr f.injective.mem_set_image.symm ⟨fun h y₁ hy₁ y₂ hy₂ hxy ↦ ?_,
    fun h x₁ hx₁ x₂ hx₂ hxx ↦ ?_⟩
  · obtain ⟨x₁, rfl⟩ := f.surjective y₁; obtain ⟨x₂, rfl⟩ := f.surjective y₂
    rw [← hseg, f.injective.mem_set_image] at hxy
    have h12 := h x₁ (f.injective.mem_set_image.mp hy₁) x₂ (f.injective.mem_set_image.mp hy₂) hxy
    exact ⟨congrArg f h12.1, congrArg f h12.2⟩
  · have h12 := h (f x₁) (mem_image_of_mem f hx₁) (f x₂) (mem_image_of_mem f hx₂)
      (hseg x₁ x₂ ▸ mem_image_of_mem f hxx)
    exact ⟨f.injective h12.1, f.injective h12.2⟩
/-- Similarities preserve full-dimensional convex bodies. -/
theorem IsConvexBody.image_dilationEquiv {K : Set E} (hK : IsConvexBody K) (f : E ≃ᵈ E) :
    IsConvexBody (f '' K) := by
  refine ⟨hK.convex.affine_image (dilationToAffineEquiv f).toAffineMap,
    hK.isCompact.image (Dilation.toContinuous f), ?_⟩
  obtain ⟨p, hp⟩ := hK.nonempty_interior
  exact ⟨f p, f.toHomeomorph.image_interior K ▸ ⟨p, hp, rfl⟩⟩
/-- Similarities map tilings of `K` to tilings of `f '' K`. -/
theorem IsTiling.image_dilationEquiv {K : Set E} {T : Set (Set E)} (hT : IsTiling K T)
    (f : E ≃ᵈ E) : IsTiling (f '' K) ((Set.image f) '' T) := by
  refine ⟨IsConvexBody.image_dilationEquiv hT.isConvexBody f, hT.finite.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩; exact IsConvexBody.image_dilationEquiv (hT.isConvexBody_of_mem hP) f
  · rw [sUnion_image, ← image_iUnion₂, ← sUnion_eq_biUnion, hT.sUnion_eq]
  · rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
    have hPQ : P ≠ Q := fun h ↦ hne (congrArg (Set.image f) h)
    have hintP : interior (f '' P) = f '' interior P := (f.toHomeomorph.image_interior P).symm
    have hintQ : interior (f '' Q) = f '' interior Q := (f.toHomeomorph.image_interior Q).symm
    change Disjoint (interior (f '' P)) (interior (f '' Q))
    rw [hintP, hintQ]
    exact disjoint_image_of_injective f.injective (hT.pairwise_disjoint_interior hP hQ hPQ)
/-- Similarities map proper tilings of `K` to proper tilings of `f '' K`. -/
theorem IsProperTiling.image_dilationEquiv {K : Set E} {T : Set (Set E)} (hT : IsProperTiling K T)
    (f : E ≃ᵈ E) : IsProperTiling (f '' K) ((Set.image f) '' T) :=
  ⟨hT.isTiling.image_dilationEquiv f,
    by rw [ncard_image_of_injective T (image_injective.mpr f.injective)]; exact hT.two_le_ncard⟩
/-- Similarities preserve convex polytopes. -/
theorem IsPolytope.image_dilationEquiv {K : Set E} (hK : IsPolytope K) (f : E ≃ᵈ E) :
    IsPolytope (f '' K) := by
  classical
  obtain ⟨S, rfl⟩ := hK
  exact ⟨S.image f, by
    rw [Finset.coe_image]
    exact ((dilationToAffineEquiv f).toAffineMap.image_convexHull (S : Set E)).symm⟩
/-- Polytopality is invariant under similarity equivalences. -/
theorem isPolytope_image_dilationEquiv_iff (f : E ≃ᵈ E) (K : Set E) :
    IsPolytope (f '' K) ↔ IsPolytope K := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsPolytope.image_dilationEquiv h f⟩
  have himg : f.symm '' (f '' K) = K := by ext x; simp
  exact himg ▸ IsPolytope.image_dilationEquiv h f.symm
/-- Positive homothety centered at `c : E` with scaling factor `r > 0` as a `DilationEquiv`. -/
noncomputable def homothetyDilation (c : E) {r : ℝ} (hr : 0 < r) : E ≃ᵈ E where
  toEquiv :=
    { toFun := fun x ↦ c + r • (x - c)
      invFun := fun y ↦ c + r⁻¹ • (y - c)
      left_inv := fun x ↦ by
        dsimp only; rw [add_sub_cancel_left, inv_smul_smul₀ hr.ne', add_sub_cancel]
      right_inv := fun y ↦ by
        dsimp only; rw [add_sub_cancel_left, smul_inv_smul₀ hr.ne', add_sub_cancel] }
  edist_eq' := by
    refine ⟨⟨r, hr.le⟩, NNReal.coe_ne_zero.mp hr.ne', fun x y ↦ ?_⟩
    dsimp only; rw [edist_dist, edist_dist]
    have hd : dist (c + r • (x - c)) (c + r • (y - c)) = r * dist x y := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg hr.le, dist_eq_norm]
    rw [hd, ENNReal.ofReal_mul hr.le]; congr 1; exact ENNReal.ofReal_eq_coe_nnreal hr.le
theorem homothetyDilation_def (c : E) {r : ℝ} (hr : 0 < r) :
    (homothetyDilation c hr : E → E) = fun x ↦ c + r • (x - c) := rfl
@[simp, grind =] theorem homothetyDilation_apply (c : E) {r : ℝ} (hr : 0 < r) (x : E) :
    homothetyDilation c hr x = c + r • (x - c) := rfl
@[simp, grind =] theorem homothetyDilation_symm_apply (c : E) {r : ℝ} (hr : 0 < r) (y : E) :
    (homothetyDilation c hr).symm y = c + r⁻¹ • (y - c) := rfl
/-- Every positive homothety `homothetyDilation c hr` fixes its center `c`. -/
theorem homothetyDilation_self (c : E) {r : ℝ} (hr : 0 < r) :
    homothetyDilation c hr c = c := by simp
@[simp] theorem simRatio_homothetyDilation [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) :
    simRatio (homothetyDilation c hr) = r := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hd : dist (c + v) c ≠ 0 := by simpa [dist_eq_norm] using hv
  have heq : dist (homothetyDilation c hr (c + v)) (homothetyDilation c hr c) =
      (⟨r, hr.le⟩ : ℝ≥0) * dist (c + v) c := by
    simp [dist_eq_norm, norm_smul, Real.norm_of_nonneg hr.le]
  exact congrArg ((↑) : ℝ≥0 → ℝ) (Dilation.ratio_unique_of_dist_ne_zero hd heq).symm
@[simp] theorem simOrthogonal_homothetyDilation [Nontrivial E] (c : E) {r : ℝ} (hr : 0 < r) :
    simOrthogonal (homothetyDilation c hr) = LinearIsometryEquiv.refl ℝ E := by
  ext x
  rw [simOrthogonal_apply, simRatio_homothetyDilation, homothetyDilation_apply,
    homothetyDilation_apply]
  have hsub : c + r • (x - c) - (c + r • (0 - c)) = r • x := by
    rw [add_sub_add_left_eq_sub, ← smul_sub]; simp
  rw [hsub, inv_smul_smul₀ hr.ne']; rfl
/-- Pointwise set-operation formula `c +ᵥ r • ((-c) +ᵥ K)` for `homothetyDilation c hr '' K`. -/
theorem homothetyDilation_image_eq_vadd_smul_vadd (c : E) {r : ℝ} (hr : 0 < r) (K : Set E) :
    homothetyDilation c hr '' K = c +ᵥ r • ((-c) +ᵥ K) := by
  ext y; simp only [mem_image, homothetyDilation_apply, mem_vadd_set, mem_smul_set, vadd_eq_add]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨r • (-c + x), ⟨-c + x, ⟨x, hx, rfl⟩, rfl⟩,
      by rw [← hxy, sub_eq_add_neg, add_comm x (-c)]⟩,
    fun ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hxy⟩ ↦ ⟨x, hx,
      by rw [← hxy, sub_eq_add_neg, add_comm (-c) x]⟩⟩
/-- Every image under `homothetyDilation c hr` is positively homothetic to the source set. -/
theorem isHomotheticSet_image_homothetyDilation (K : Set E) (c : E) {r : ℝ} (hr : 0 < r) :
    IsHomotheticSet K (homothetyDilation c hr '' K) := by
  refine ⟨c - r • c, r, hr, ?_⟩
  ext y; simp only [mem_image, homothetyDilation_apply, mem_vadd_set, mem_smul_set, vadd_eq_add]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨r • x, ⟨x, hx, rfl⟩, by rw [← hxy, smul_sub]; abel⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, by rw [← hxy, smul_sub]; abel⟩⟩
/-- Every positive homothety `v +ᵥ r • K` with ratio `r ≠ 1` equals `homothetyDilation c hr '' K`
for center `c = (1 - r)⁻¹ • v`. -/
theorem vadd_smul_eq_image_homothetyDilation (v : E) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1)
    (K : Set E) : v +ᵥ r • K = homothetyDilation ((1 - r)⁻¹ • v) hr '' K := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  have hpt (x : E) : homothetyDilation ((1 - r)⁻¹ • v) hr x = v + r • x := by
    rw [homothetyDilation_apply, smul_sub]
    calc (1 - r)⁻¹ • v + (r • x - r • (1 - r)⁻¹ • v)
        = (1 - r) • (1 - r)⁻¹ • v + r • x := by rw [sub_smul, one_smul]; abel
      _ = v + r • x := by rw [smul_smul, mul_inv_cancel₀ h1r, one_smul]
  ext y; simp only [mem_vadd_set, mem_smul_set, vadd_eq_add, mem_image, hpt]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨r • x, ⟨x, hx, rfl⟩, hxy⟩⟩
end Similarities

/-! ### Contraction bound for tiles and similarity fixed points -/

section SimFixedPointMetric
variable {E : Type*} [NormedAddCommGroup E]
/-- A fixed point of `f : E ≃ᵈ E` if one exists, and `0` otherwise. When `simRatio f < 1` in a
complete space, `f` is a strict contraction and `simFixedPoint f` is its unique fixed point. -/
noncomputable def simFixedPoint (f : E ≃ᵈ E) : E :=
  @dite E (∃ x : E, f x = x) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)
theorem simFixedPoint_def (f : E ≃ᵈ E) : simFixedPoint f =
    @dite E (∃ x : E, f x = x) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := rfl
private lemma contractingWith_of_simRatio_lt_one {f : E ≃ᵈ E} (hf : simRatio f < 1) :
    ContractingWith (Dilation.ratio f) f := ⟨NNReal.coe_lt_one.mp hf, Dilation.lipschitzWith f⟩
/-- In a complete real normed group, if `simRatio f < 1`, then `simFixedPoint f` is a fixed point
of `f`. -/
theorem simFixedPoint_fixed_of_ratio_lt_one [CompleteSpace E] {f : E ≃ᵈ E} (hf : simRatio f < 1) :
    f (simFixedPoint f) = simFixedPoint f := by
  obtain ⟨y, hy, -, -⟩ :=
    (contractingWith_of_simRatio_lt_one hf).exists_fixedPoint 0 (edist_ne_top 0 (f 0))
  have hex : ∃ x : E, f x = x := ⟨y, hy⟩
  rw [show simFixedPoint f = hex.choose from dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec
/-- Uniqueness of the fixed point of a contracting similarity `f : E ≃ᵈ E` (`simRatio f < 1`). -/
theorem eq_simFixedPoint_of_ratio_lt_one {f : E ≃ᵈ E} (hf : simRatio f < 1) {x : E}
    (hx : f x = x) : x = simFixedPoint f := by
  have hex : ∃ y : E, f y = y := ⟨x, hx⟩
  have hdef : simFixedPoint f = hex.choose := dite_eq_left_of_eq_true (eq_true hex)
  have hfy : f (simFixedPoint f) = simFixedPoint f := hdef ▸ hex.choose_spec
  have hd : dist x (simFixedPoint f) = simRatio f * dist x (simFixedPoint f) := by
    calc dist x (simFixedPoint f) = dist (f x) (f (simFixedPoint f)) := by rw [hx, hfy]
      _ = simRatio f * dist x (simFixedPoint f) := dist_dilationEquiv_apply f x (simFixedPoint f)
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := x) (y := simFixedPoint f)])
/-- Iterating a contracting similarity `f` (`simRatio f < 1`) preserves `simFixedPoint`. -/
@[simp] theorem simFixedPoint_pow_of_ratio_lt_one [CompleteSpace E] {f : E ≃ᵈ E}
    (hf : simRatio f < 1) {d : ℕ} (hd : 1 ≤ d) : simFixedPoint (f ^ d) = simFixedPoint f := by
  have hfix : f (simFixedPoint f) = simFixedPoint f := simFixedPoint_fixed_of_ratio_lt_one hf
  have hpow_fix : (f ^ d) (simFixedPoint f) = simFixedPoint f := by
    rw [DilationEquiv.coe_pow]; exact Function.IsFixedPt.iterate hfix d
  have hpow_lt : simRatio (f ^ d) < 1 := by
    rw [simRatio_pow]; exact pow_lt_one₀ (simRatio_pos f).le hf (by omega)
  exact (eq_simFixedPoint_of_ratio_lt_one hpow_lt hpow_fix).symm
end SimFixedPointMetric

section ContractionAndFixedPoint
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Every positive homothety `homothetyDilation c hr` with `r ≠ 1` has `c` as its unique fixed
point, so `simFixedPoint (homothetyDilation c hr) = c`. -/
@[simp] theorem simFixedPoint_homothetyDilation (c : E) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    simFixedPoint (homothetyDilation c hr) = c := by
  have hex : ∃ x : E, homothetyDilation c hr x = x := ⟨c, homothetyDilation_self c hr⟩
  rw [show simFixedPoint (homothetyDilation c hr) = hex.choose from
    dite_eq_left_of_eq_true (eq_true hex)]
  have hsub : (r - 1) • (hex.choose - c) = 0 := by
    rw [sub_smul, one_smul, sub_eq_zero]
    simpa [homothetyDilation_apply] using congrArg (· - c) hex.choose_spec
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hr1))

private lemma diam_pos_of_isConvexBody [Nontrivial E] {K : Set E} (hK : IsConvexBody K) :
    0 < Metric.diam K := by
  obtain ⟨x₀, hx₀⟩ := hK.nonempty_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let y₀ : E := x₀ + (ε / (2 * ‖v‖)) • v
  have hdist : dist y₀ x₀ = ε / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  exact (show 0 < dist y₀ x₀ by linarith).trans_le (Metric.dist_le_diam_of_mem hK.isBounded
    (interior_subset (hball (by rw [mem_ball, hdist]; linarith))) (interior_subset hx₀))

/-- In a finite-dimensional real normed space, any similarity mapping a convex body `K` onto a tile
`L ∈ T` of a proper tiling `T` of `K` is a strict contraction (`simRatio f < 1`). -/
theorem simRatio_lt_one_of_mem_isProperTiling [FiniteDimensional ℝ E] {K L : Set E}
    {T : Set (Set E)} (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L) :
    simRatio f < 1 := by
  have : Nontrivial E := hT.nontrivial
  have hK : IsConvexBody K := hT.isTiling.isConvexBody
  have hL_body : IsConvexBody L := hT.isTiling.isConvexBody_of_mem hL
  have hdiam_le : simRatio f * Metric.diam K ≤ 1 * Metric.diam K := by
    rw [one_mul, simRatio_def, ← Dilation.diam_image f K, hf]
    exact Metric.diam_mono (hT.isTiling.subset_of_mem hL) hK.isBounded
  refine lt_of_le_of_ne (le_of_mul_le_mul_right hdiam_le (diam_pos_of_isConvexBody hK)) fun hr1 ↦ ?_
  let n := Module.finrank ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
    |>.trans (EuclideanSpace.equiv (Fin n) ℝ).symm
  let g : E ≃ₗᵢ[ℝ] E := simOrthogonal f
  let g' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.symm.trans (g.toContinuousLinearEquiv.trans e)
  have : Measure.IsAddHaarMeasure (volume.map g'.symm) :=
    Measure.MapLinearEquiv.isAddHaarMeasure volume g'.symm.toLinearEquiv
  let c : ℝ≥0 := Measure.addHaarScalarFactor (volume.map g'.symm) volume
  have hmap_eq : volume.map g'.symm = c • (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    Measure.isAddLeftInvariant_eq_smul (volume.map g'.symm) volume
  let B : Set E := Metric.closedBall 0 1; let B' : Set (EuclideanSpace ℝ (Fin n)) := e '' B
  have hmem_B' (z : EuclideanSpace ℝ (Fin n)) : z ∈ B' ↔ e.symm z ∈ B := by
    simp only [B', mem_image]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ hxz ▸ by simpa using hx, fun hz ↦ ⟨e.symm z, hz, by simp⟩⟩
  have hg'B' : g'.symm ⁻¹' B' = B' := by
    ext z; rw [mem_preimage, hmem_B', hmem_B']
    have heq : e.symm (g'.symm z) = g.symm (e.symm z) := by simp [g']
    rw [heq, mem_closedBall, mem_closedBall, dist_zero_right, dist_zero_right, g.symm.norm_map]
  have hB'_comp : IsCompact B' := (isCompact_closedBall 0 1).image e.continuous
  have hB'_int : (interior B').Nonempty := by
    have h0 : (0 : E) ∈ interior B :=
      mem_interior.mpr ⟨Metric.ball 0 1, ball_subset_closedBall, isOpen_ball, mem_ball_self one_pos⟩
    exact ⟨e 0, e.toHomeomorph.image_interior B ▸ ⟨0, h0, rfl⟩⟩
  have hB'_pos : 0 < volume B' :=
    (isOpen_interior.measure_pos volume hB'_int).trans_le (measure_mono interior_subset)
  have hc_one : c = 1 := by
    have hval := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) ↦ μ B') hmap_eq
    rw [Measure.map_apply g'.symm.continuous.measurable hB'_comp.isClosed.measurableSet, hg'B',
      smul_apply, ENNReal.smul_def] at hval
    exact NNReal.coe_injective ((ENNReal.coe_inj.mp
      ((ENNReal.mul_eq_right hB'_pos.ne' hB'_comp.measure_lt_top.ne).mp hval.symm)) ▸ rfl)
  let K' : Set (EuclideanSpace ℝ (Fin n)) := e '' K
  let L' : Set (EuclideanSpace ℝ (Fin n)) := e '' L
  have hK'_comp : IsCompact K' := hK.isCompact.image e.continuous
  have hpres_K' : volume (g' '' K') = volume K' := by
    have hpre : g'.symm ⁻¹' K' = g' '' K' := by
      ext z; exact ⟨fun hz ↦ ⟨g'.symm z, hz, by simp⟩, fun ⟨y, hy, hyz⟩ ↦ hyz ▸ by simpa using hy⟩
    rw [← hpre, ← Measure.map_apply g'.symm.continuous.measurable hK'_comp.isClosed.measurableSet,
      hmap_eq, hc_one, one_smul]
  have hL'_eq : L' = e (f 0) +ᵥ (g' '' K') := by
    dsimp only [K', L']; rw [← hf]; ext z
    simp only [g', ContinuousLinearEquiv.trans_apply, mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hzx⟩ ↦ ⟨e (g x), ⟨e x, ⟨x, hx, rfl⟩, by simp⟩, by
        rw [← hzx, dilationEquiv_apply_eq f x, hr1, one_smul, map_add]⟩,
      fun ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hzx⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, by
        rw [← hzx, dilationEquiv_apply_eq f x, hr1]; simp [g]⟩⟩
  have hvol_eq : volume L' = volume K' := by rw [hL'_eq, measure_vadd, hpres_K']
  have hL'_int : (interior L').Nonempty := by
    obtain ⟨p, hp⟩ := hL_body.nonempty_interior
    exact ⟨e p, e.toHomeomorph.image_interior L ▸ ⟨p, hp, rfl⟩⟩
  have heq' : L' = K' := eq_of_subset_of_measure_le (hL_body.isCompact.image e.continuous).isClosed
    (hK.convex.linear_image e.toLinearMap) hL'_int (image_mono (hT.isTiling.subset_of_mem hL))
    hK'_comp.measure_lt_top.ne hvol_eq.ge
  exact (hT.ssubset_of_mem hL).ne (image_injective.mpr e.injective heq')

/-- Every tile `L` of a proper tiling `T` of `K` in a finite-dimensional real normed space that is
positively homothetic to `K` has the form `homothetyDilation c hr '' K` with `0 < r < 1`. -/
theorem exists_homothetyDilation_of_isHomotheticSet_of_mem_isProperTiling [FiniteDimensional ℝ E]
    {K L : Set E} {T : Set (Set E)} (hT : IsProperTiling K T) (hL : L ∈ T)
    (hKL : IsHomotheticSet K L) :
    ∃ (c : E) (r : ℝ) (hr : 0 < r), r < 1 ∧ homothetyDilation c hr '' K = L := by
  have : Nontrivial E := hT.nontrivial
  obtain ⟨v, r, hr, hL_eq⟩ := hKL
  have hr1 : r ≠ 1 := by
    rintro rfl
    have hf : (IsometryEquiv.addLeft v).toDilationEquiv '' K = L := by
      rw [hL_eq, one_smul]; ext x
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ mem_vadd_set.mpr ⟨y, hy, hxy⟩,
        fun hx ↦ let ⟨y, hy, hxy⟩ := mem_vadd_set.mp hx; ⟨y, hy, hxy⟩⟩
    have hlt := simRatio_lt_one_of_mem_isProperTiling hT hL hf; simp [simRatio] at hlt
  let c : E := (1 - r)⁻¹ • v
  have hf : homothetyDilation c hr '' K = L := by
    rw [hL_eq, vadd_smul_eq_image_homothetyDilation v hr hr1 K]
  exact ⟨c, r, hr, by simpa [simRatio_homothetyDilation c hr] using
    simRatio_lt_one_of_mem_isProperTiling hT hL hf, hf⟩

/-- For a tile `L ∈ T` of a proper tiling `T` of `K` with `f '' K = L`, `simFixedPoint f` is fixed
by `f`. -/
theorem simFixedPoint_fixed_of_mem_isProperTiling [FiniteDimensional ℝ E] {K L : Set E}
    {T : Set (Set E)} (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L) :
    f (simFixedPoint f) = simFixedPoint f :=
  simFixedPoint_fixed_of_ratio_lt_one (simRatio_lt_one_of_mem_isProperTiling hT hL hf)

/-- For a tile `L ∈ T` of a proper tiling `T` of `K` with `f '' K = L`, `simFixedPoint f` belongs to
the tiled convex body `K`. -/
theorem simFixedPoint_mem_body [FiniteDimensional ℝ E] {K L : Set E} {T : Set (Set E)}
    (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L) :
    simFixedPoint f ∈ K := by
  have hr : simRatio f < 1 := simRatio_lt_one_of_mem_isProperTiling hT hL hf
  have hfix : f (simFixedPoint f) = simFixedPoint f := simFixedPoint_fixed_of_ratio_lt_one hr
  obtain ⟨x₀, hx₀⟩ := hT.isTiling.isConvexBody.nonempty
  have hmaps : MapsTo f K K := fun x hx ↦ hT.isTiling.subset_of_mem hL (hf ▸ mem_image_of_mem f hx)
  have hdist (n : ℕ) :
      dist (f^[n] x₀) (simFixedPoint f) = simRatio f ^ n * dist x₀ (simFixedPoint f) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← hfix, dist_dilationEquiv_apply, hfix, ih,
        _root_.pow_succ', mul_assoc]
  have htend : Tendsto (fun n ↦ f^[n] x₀) atTop (𝓝 (simFixedPoint f)) := by
    rw [tendsto_iff_dist_tendsto_zero]; simp_rw [hdist]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (simRatio_pos f).le hr).mul_const
      (dist x₀ (simFixedPoint f))
  exact hT.isTiling.isConvexBody.isClosed.mem_of_tendsto htend
    (Eventually.of_forall fun n ↦ hmaps.iterate n hx₀)

/-- For a tile `L ∈ T` of a proper tiling `T` of `K` with `f '' K = L`, `simFixedPoint f` belongs to
the tile `L`. -/
theorem simFixedPoint_mem_tile [FiniteDimensional ℝ E] {K L : Set E} {T : Set (Set E)}
    (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L) :
    simFixedPoint f ∈ L := by
  rw [← hf, ← simFixedPoint_fixed_of_mem_isProperTiling hT hL hf]
  exact mem_image_of_mem f (simFixedPoint_mem_body hT hL hf)

/-- The **tip simplex** of a family of similarities `f : ι → (E ≃ᵈ E)`: the convex hull of their
fixed points `simFixedPoint (f i)`. -/
noncomputable def tipSimplex {ι : Type*} (f : ι → (E ≃ᵈ E)) : Set E :=
  convexHull ℝ (Set.range (fun i ↦ simFixedPoint (f i)))
theorem tipSimplex_def {ι : Type*} (f : ι → (E ≃ᵈ E)) :
    tipSimplex f = convexHull ℝ (Set.range (fun i ↦ simFixedPoint (f i))) := rfl
/-- The tip simplex of any family of similarities is convex. -/
theorem convex_tipSimplex {ι : Type*} (f : ι → (E ≃ᵈ E)) : Convex ℝ (tipSimplex f) :=
  convex_convexHull ℝ _
/-- Each fixed point `simFixedPoint (f i)` belongs to `tipSimplex f`. -/
theorem simFixedPoint_mem_tipSimplex {ι : Type*} (f : ι → (E ≃ᵈ E)) (i : ι) :
    simFixedPoint (f i) ∈ tipSimplex f := subset_convexHull ℝ _ ⟨i, rfl⟩
/-- If each `f i` maps `K` onto a tile `L i ∈ T i` of a proper tiling `T i` of `K`, then
`tipSimplex f ⊆ K`. -/
theorem tipSimplex_subset_of_mem_isProperTiling [FiniteDimensional ℝ E] {ι : Type*} {K : Set E}
    {T : ι → Set (Set E)} {L : ι → Set E} {f : ι → (E ≃ᵈ E)}
    (hT : ∀ i, IsProperTiling K (T i)) (hL : ∀ i, L i ∈ T i) (hf : ∀ i, f i '' K = L i) :
    tipSimplex f ⊆ K := by
  rcases isEmpty_or_nonempty ι with hι | hne
  · rw [tipSimplex_def, range_eq_empty, convexHull_empty]; exact empty_subset K
  · obtain ⟨i₀⟩ := hne
    refine convexHull_min ?_ (hT i₀).isTiling.isConvexBody.convex
    rintro _ ⟨i, rfl⟩; exact simFixedPoint_mem_body (hT i) (hL i) (hf i)
end ContractionAndFixedPoint

/-! ### 3. Tiling refinement operations (`tilingIterate` and `tilingInter`) -/

section TilingIterateBasic
variable {E : Type*} [NormedAddCommGroup E]
/-- Refine a tiling `T` by replacing a tile `L` with the images `(Set.image f) '' T` under a
similarity `f : E ≃ᵈ E`. -/
def tilingIterate (T : Set (Set E)) (L : Set E) (f : E ≃ᵈ E) : Set (Set E) :=
  (T \ {L}) ∪ ((Set.image f) '' T)
theorem tilingIterate_def (T : Set (Set E)) (L : Set E) (f : E ≃ᵈ E) :
    tilingIterate T L f = (T \ {L}) ∪ ((Set.image f) '' T) := rfl
@[simp, grind =] theorem mem_tilingIterate_iff {T : Set (Set E)} {L : Set E} {f : E ≃ᵈ E}
    {P : Set E} : P ∈ tilingIterate T L f ↔ (P ∈ T ∧ P ≠ L) ∨ ∃ Q ∈ T, f '' Q = P := by
  simp [tilingIterate]
end TilingIterateBasic

section TilingInterBasic
variable {E : Type*} [TopologicalSpace E]
/-- The intersection refinement `T₁ * T₂` of two tilings, retaining all intersections `P ∩ Q`
(`P ∈ T₁`, `Q ∈ T₂`) that have nonempty interior. -/
def tilingInter (T₁ T₂ : Set (Set E)) : Set (Set E) :=
  {R | ∃ P ∈ T₁, ∃ Q ∈ T₂, R = P ∩ Q ∧ (interior R).Nonempty}
theorem tilingInter_def (T₁ T₂ : Set (Set E)) :
    tilingInter T₁ T₂ = {R | ∃ P ∈ T₁, ∃ Q ∈ T₂, R = P ∩ Q ∧ (interior R).Nonempty} := rfl
@[simp, grind =] theorem mem_tilingInter_iff {T₁ T₂ : Set (Set E)} {R : Set E} :
    R ∈ tilingInter T₁ T₂ ↔ ∃ P ∈ T₁, ∃ Q ∈ T₂, R = P ∩ Q ∧ (interior R).Nonempty := Iff.rfl

private lemma interior_union_eq_empty_of_isClosed {A B : Set E} (hA : IsClosed A)
    (hintA : interior A = ∅) (hintB : interior B = ∅) : interior (A ∪ B) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hsubB : interior (A ∪ B) \ A ⊆ interior B := interior_maximal
    (fun _ hy ↦ (interior_subset hy.1).resolve_left hy.2) (isOpen_interior.sdiff hA)
  rw [hintB, subset_empty_iff, sdiff_eq_empty] at hsubB
  have hsubA : interior (A ∪ B) ⊆ interior A := interior_maximal hsubB isOpen_interior
  rw [hintA] at hsubA; exact hsubA hx
private lemma interior_finset_biUnion_sdiff_interior_eq_empty (F : Finset (Set E))
    (hcl : ∀ P ∈ F, IsClosed P) : interior (⋃ P ∈ F, (P \ interior P)) = ∅ := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert P S _ ih =>
    rw [Finset.set_biUnion_insert]
    refine interior_union_eq_empty_of_isClosed ((hcl P (Finset.mem_insert_self P S)).sdiff
      isOpen_interior) ?_ (ih fun Q hQ ↦ hcl Q (Finset.mem_insert_of_mem hQ))
    exact eq_empty_iff_forall_notMem.mpr fun _ hx ↦
      (interior_subset hx).2 (interior_mono sdiff_subset hx)
private lemma interior_biUnion_sdiff_interior_eq_empty {T : Set (Set E)} (hfin : T.Finite)
    (hclosed : ∀ P ∈ T, IsClosed P) : interior (⋃ P ∈ T, (P \ interior P)) = ∅ := by
  have heq : (⋃ P ∈ hfin.toFinset, (P \ interior P)) = ⋃ P ∈ T, (P \ interior P) := by simp
  exact heq ▸ interior_finset_biUnion_sdiff_interior_eq_empty hfin.toFinset
    fun P hP ↦ hclosed P (hfin.mem_toFinset.mp hP)
end TilingInterBasic

section TilingOperationsNormed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Substituting a tile `L ∈ T₁` of a tiling `T₁` of `K` by the image under `f` (`f '' K = L`) of
any tiling `T₂` of `K` produces a tiling of `K`. -/
theorem IsTiling.sdiff_singleton_union_image {K L : Set E} {T₁ T₂ : Set (Set E)}
    (hT₁ : IsTiling K T₁) (hL : L ∈ T₁) (hT₂ : IsTiling K T₂) {f : E ≃ᵈ E} (hf : f '' K = L) :
    IsTiling K ((T₁ \ {L}) ∪ ((Set.image f) '' T₂)) := by
  have himg : IsTiling L ((Set.image f) '' T₂) := hf ▸ hT₂.image_dilationEquiv f
  refine ⟨hT₁.isConvexBody, hT₁.finite.sdiff.union himg.finite, ?_, ?_, ?_⟩
  · rintro R (hR | hR)
    · exact hT₁.isConvexBody_of_mem hR.1
    · exact himg.isConvexBody_of_mem hR
  · have hsplit : ⋃₀ (T₁ \ {L}) ∪ ⋃₀ {L} = K := by
      rw [← sUnion_union, sdiff_union_of_subset (singleton_subset_iff.mpr hL), hT₁.sUnion_eq]
    rw [sUnion_singleton] at hsplit; rw [sUnion_union, himg.sUnion_eq, hsplit]
  · rintro R₁ (hR₁ | hR₁) R₂ (hR₂ | hR₂) hne
    · exact hT₁.pairwise_disjoint_interior hR₁.1 hR₂.1 hne
    · exact (hT₁.pairwise_disjoint_interior hR₁.1 hL hR₁.2).mono_right
        (interior_mono (himg.subset_of_mem hR₂))
    · exact ((hT₁.pairwise_disjoint_interior hR₂.1 hL hR₂.2).mono_right
        (interior_mono (himg.subset_of_mem hR₁))).symm
    · exact himg.pairwise_disjoint_interior hR₁ hR₂ hne
/-- Substituting a tile `L ∈ T₁` of a tiling `T₁` of `K` by the image under `f` (`f '' K = L`) of
a proper tiling `T₂` of `K` produces a proper tiling of `K`. -/
theorem IsProperTiling.sdiff_singleton_union_image {K L : Set E} {T₁ T₂ : Set (Set E)}
    (hT₁ : IsTiling K T₁) (hL : L ∈ T₁) (hT₂ : IsProperTiling K T₂) {f : E ≃ᵈ E}
    (hf : f '' K = L) : IsProperTiling K ((T₁ \ {L}) ∪ ((Set.image f) '' T₂)) := by
  have htil := hT₁.sdiff_singleton_union_image hL hT₂.isTiling hf
  have hcard : ((Set.image f) '' T₂).ncard = T₂.ncard :=
    ncard_image_of_injective T₂ (image_injective.mpr f.injective)
  exact ⟨htil, hT₂.two_le_ncard.trans (hcard ▸ ncard_le_ncard subset_union_right htil.finite)⟩
/-- Iterating a tiling `T` along a tile `L ∈ T` with `f '' K = L` yields a tiling of `K`. -/
theorem IsTiling.tilingIterate {K L : Set E} {T : Set (Set E)} (hT : IsTiling K T) (hL : L ∈ T)
    {f : E ≃ᵈ E} (hf : f '' K = L) : IsTiling K (tilingIterate T L f) :=
  hT.sdiff_singleton_union_image hL hT hf
/-- Iterating a proper tiling `T` along a tile `L ∈ T` with `f '' K = L` yields a proper tiling of
`K`. -/
theorem IsProperTiling.tilingIterate {K L : Set E} {T : Set (Set E)} (hT : IsProperTiling K T)
    (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L) : IsProperTiling K (tilingIterate T L f) :=
  IsProperTiling.sdiff_singleton_union_image hT.isTiling hL hT hf
/-- For every `d ≥ 1`, repeated tile iteration produces a proper tiling `T_d` of `K` containing the
iterated image `(f ^ d) '' K`. -/
theorem exists_isProperTiling_pow_image_mem {K L : Set E} {T : Set (Set E)}
    (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L) {d : ℕ} (hd : 1 ≤ d) :
    ∃ T_d : Set (Set E), IsProperTiling K T_d ∧ (f ^ d) '' K ∈ T_d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction m with
  | zero => exact ⟨T, hT, by simpa using hf ▸ hL⟩
  | succ k ih =>
    obtain ⟨T', hT', hmem'⟩ := ih (Nat.le_add_left 1 k)
    refine ⟨(T \ {L}) ∪ ((Set.image f) '' T'),
      IsProperTiling.sdiff_singleton_union_image hT.isTiling hL hT' hf, Or.inr ⟨_, hmem', ?_⟩⟩
    rw [← image_comp, ← DilationEquiv.coe_mul, ← _root_.pow_succ']
/-- If `T₁` tiles `K₁`, `T₂` tiles `K₂`, and `K₁ ∩ K₂` has nonempty interior, then
`tilingInter T₁ T₂` tiles `K₁ ∩ K₂`. -/
theorem IsTiling.tilingInter {K₁ K₂ : Set E} {T₁ T₂ : Set (Set E)} (hT₁ : IsTiling K₁ T₁)
    (hT₂ : IsTiling K₂ T₂) (hint : (interior (K₁ ∩ K₂)).Nonempty) :
    IsTiling (K₁ ∩ K₂) (Papers.arxiv_1011_4651.tilingInter T₁ T₂) := by
  have hfin : (Papers.arxiv_1011_4651.tilingInter T₁ T₂).Finite := by
    refine ((hT₁.finite.prod hT₂.finite).image (fun p : Set E × Set E ↦ p.1 ∩ p.2)).subset ?_
    rintro R ⟨P, hP, Q, hQ, rfl, -⟩; exact ⟨(P, Q), ⟨hP, hQ⟩, rfl⟩
  have hbody : ∀ R ∈ Papers.arxiv_1011_4651.tilingInter T₁ T₂, IsConvexBody R := by
    rintro R ⟨P, hP, Q, hQ, rfl, hR⟩
    exact ⟨(hT₁.isConvexBody_of_mem hP).convex.inter (hT₂.isConvexBody_of_mem hQ).convex,
      (hT₁.isConvexBody_of_mem hP).isCompact.inter_right (hT₂.isConvexBody_of_mem hQ).isClosed, hR⟩
  refine ⟨⟨hT₁.isConvexBody.convex.inter hT₂.isConvexBody.convex,
    hT₁.isConvexBody.isCompact.inter_right hT₂.isConvexBody.isClosed, hint⟩, hfin, hbody, ?_, ?_⟩
  · have hU_sub : ⋃₀ Papers.arxiv_1011_4651.tilingInter T₁ T₂ ⊆ K₁ ∩ K₂ := by
      rintro x ⟨R, ⟨P, hP, Q, hQ, rfl, -⟩, hx⟩
      exact ⟨hT₁.subset_of_mem hP hx.1, hT₂.subset_of_mem hQ hx.2⟩
    have hU_closed : IsClosed (⋃₀ Papers.arxiv_1011_4651.tilingInter T₁ T₂) :=
      hfin.isClosed_sUnion fun R hR ↦ (hbody R hR).isClosed
    have hint_sub : interior (K₁ ∩ K₂) ⊆ ⋃₀ Papers.arxiv_1011_4651.tilingInter T₁ T₂ :=
      fun x hx ↦ by
      by_contra hxU
      let W : Set E := interior (K₁ ∩ K₂) \ ⋃₀ Papers.arxiv_1011_4651.tilingInter T₁ T₂
      let B₁ : Set E := ⋃ P ∈ T₁, (P \ interior P); let B₂ : Set E := ⋃ Q ∈ T₂, (Q \ interior Q)
      have hB_int : interior (B₁ ∪ B₂) = ∅ := interior_union_eq_empty_of_isClosed
        (hT₁.finite.isClosed_biUnion fun P hP ↦
          (hT₁.isConvexBody_of_mem hP).isClosed.sdiff isOpen_interior)
        (interior_biUnion_sdiff_interior_eq_empty hT₁.finite
          fun P hP ↦ (hT₁.isConvexBody_of_mem hP).isClosed)
        (interior_biUnion_sdiff_interior_eq_empty hT₂.finite
          fun Q hQ ↦ (hT₂.isConvexBody_of_mem hQ).isClosed)
      have hW_not_sub : ¬ W ⊆ B₁ ∪ B₂ := fun hsub ↦ by
        have hW_int : W ⊆ interior (B₁ ∪ B₂) :=
          interior_maximal hsub (isOpen_interior.sdiff hU_closed)
        rw [hB_int] at hW_int; exact hW_int ⟨hx, hxU⟩
      obtain ⟨w, hwW, hwB⟩ := not_subset.mp hW_not_sub
      obtain ⟨P, hP, hwP⟩ := mem_sUnion.mp (hT₁.sUnion_eq ▸ (interior_subset hwW.1).1)
      obtain ⟨Q, hQ, hwQ⟩ := mem_sUnion.mp (hT₂.sUnion_eq ▸ (interior_subset hwW.1).2)
      have hw_intP : w ∈ interior P :=
        by_contra fun hnot ↦ hwB (Or.inl (mem_biUnion hP ⟨hwP, hnot⟩))
      have hw_intQ : w ∈ interior Q :=
        by_contra fun hnot ↦ hwB (Or.inr (mem_biUnion hQ ⟨hwQ, hnot⟩))
      exact hwW.2 ⟨P ∩ Q, ⟨P, hP, Q, hQ, rfl,
        ⟨w, by rw [interior_inter]; exact ⟨hw_intP, hw_intQ⟩⟩⟩, hwP, hwQ⟩
    refine Subset.antisymm hU_sub (closure_minimal hint_sub hU_closed |>.trans_eq' ?_)
    rw [closure_interior_eq_self_of_isConvexBody ⟨hT₁.isConvexBody.convex.inter
      hT₂.isConvexBody.convex, hT₁.isConvexBody.isCompact.inter_right hT₂.isConvexBody.isClosed,
      hint⟩]
  · rintro R₁ ⟨P₁, hP₁, Q₁, hQ₁, rfl, -⟩ R₂ ⟨P₂, hP₂, Q₂, hQ₂, rfl, -⟩ hne
    by_cases hP : P₁ = P₂
    · exact (hT₂.pairwise_disjoint_interior hQ₁ hQ₂ (fun h ↦ hne (by rw [hP, h]))).mono
        (interior_mono inter_subset_right) (interior_mono inter_subset_right)
    · exact (hT₁.pairwise_disjoint_interior hP₁ hP₂ hP).mono
        (interior_mono inter_subset_left) (interior_mono inter_subset_left)
/-- Intersecting a tiling `T₁` of `K₁ ⊇ K` with `{K}` yields a proper tiling of `K` containing any
tile `L' ∈ T₁` strictly contained in `K`. -/
theorem isProperTiling_tilingInter_singleton {K₁ K L' : Set E} {T₁ : Set (Set E)}
    (hT₁ : IsTiling K₁ T₁) (hK : IsConvexBody K) (hKK₁ : K ⊆ K₁) (hL' : L' ∈ T₁)
    (hL'K : L' ⊂ K) : IsProperTiling K (tilingInter T₁ {K}) ∧ L' ∈ tilingInter T₁ {K} := by
  have hinter_eq : K₁ ∩ K = K := inter_eq_right.mpr hKK₁
  have htil : IsTiling K (tilingInter T₁ {K}) := by
    have h0 := hT₁.tilingInter (isTiling_singleton hK)
      (by rw [hinter_eq]; exact hK.nonempty_interior)
    rwa [hinter_eq] at h0
  have hmem : L' ∈ tilingInter T₁ {K} := ⟨L', hL', K, mem_singleton K,
    (inter_eq_left.mpr hL'K.subset).symm, (hT₁.isConvexBody_of_mem hL').nonempty_interior⟩
  obtain ⟨R, hR, hRL'⟩ : ∃ R ∈ tilingInter T₁ {K}, R ≠ L' := by
    by_contra! hall; refine hL'K.not_subset ?_
    rw [← htil.sUnion_eq]; rintro x ⟨R, hR, hx⟩; rwa [hall R hR] at hx
  have hle := ncard_le_ncard (show ({L', R} : Set (Set E)) ⊆ tilingInter T₁ {K} by
    rintro S (rfl | rfl) <;> assumption) htil.finite
  rw [ncard_pair hRL'.symm] at hle; exact ⟨⟨htil, hle⟩, hmem⟩
end TilingOperationsNormed

/-! ### 4. Separating hyperplanes and interior extreme points -/

section SeparatingAndExtreme
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Every tile `P ∈ T` of a tiling `T` of `K` equals the intersection of `K` with closed
half-spaces `{x | l Q x ≤ c Q}` separating `P` from every other tile `Q ∈ T \ {P}`. -/
theorem exists_separating_halfspaces_of_mem_isTiling {K P : Set E} {T : Set (Set E)}
    (hT : IsTiling K T) (hP : P ∈ T) :
    ∃ (l : ↑(T \ {P}) → StrongDual ℝ E) (c : ↑(T \ {P}) → ℝ),
      (∀ Q, l Q ≠ 0) ∧ (∀ Q, ∀ x ∈ P, l Q x ≤ c Q) ∧ (∀ Q, ∀ y ∈ Q.1, c Q ≤ l Q y) ∧
      P = K ∩ ⋂ Q : ↑(T \ {P}), {x | l Q x ≤ c Q} := by
  have hP_body : IsConvexBody P := hT.isConvexBody_of_mem hP
  have hex (Q : ↑(T \ {P})) : ∃ p : StrongDual ℝ E × ℝ,
      p.1 ≠ 0 ∧ (∀ x ∈ P, p.1 x ≤ p.2) ∧ (∀ y ∈ Q.1, p.2 ≤ p.1 y) := by
    have hQ_body : IsConvexBody Q.1 := hT.isConvexBody_of_mem Q.2.1
    obtain ⟨f, u, hlt, hge⟩ := _root_.geometric_hahn_banach_open hP_body.convex.interior
      isOpen_interior hQ_body.convex (disjoint_tile_interior_of_ne hT Q.2.1 hP Q.2.2).symm
    obtain ⟨a₀, ha₀⟩ := hP_body.nonempty_interior; obtain ⟨b₀, hb₀⟩ := hQ_body.nonempty
    have hf_ne : f ≠ 0 := by
      rintro rfl
      linarith [show (0 : ℝ) < u by simpa using hlt a₀ ha₀,
        show u ≤ 0 by simpa using hge b₀ hb₀]
    have hle : ∀ x ∈ P, f x ≤ u := by
      rw [← closure_interior_eq_self_of_isConvexBody hP_body]
      exact closure_minimal (fun a ha ↦ (hlt a ha).le) (isClosed_le f.continuous continuous_const)
    exact ⟨(f, u), hf_ne, hle, hge⟩
  choose p hp_ne hp_le hp_ge using hex
  let l : ↑(T \ {P}) → StrongDual ℝ E := fun Q ↦ (p Q).1; let c : ↑(T \ {P}) → ℝ := fun Q ↦ (p Q).2
  refine ⟨l, c, hp_ne, hp_le, hp_ge, Subset.antisymm
    (subset_inter (hT.subset_of_mem hP) (subset_iInter fun Q x hx ↦ hp_le Q x hx)) fun x hx ↦ ?_⟩
  let R : Set E := K ∩ ⋂ Q : ↑(T \ {P}), {w | l Q w ≤ c Q}
  have hR_conv : Convex ℝ R := hT.isConvexBody.convex.inter
    (convex_iInter fun Q ↦ (convex_Iic (c Q)).linear_preimage (l Q).toLinearMap)
  obtain ⟨p₀, hp₀⟩ := hP_body.nonempty_interior
  have hp₀R : p₀ ∈ interior R := interior_mono
    (subset_inter (hT.subset_of_mem hP) (subset_iInter fun Q w hw ↦ hp_le Q w hw)) hp₀
  have hseg_P (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) : x + t • (p₀ - x) ∈ P := by
    have hzR : x + t • (p₀ - x) ∈ interior R :=
      hR_conv.add_smul_sub_mem_interior hx hp₀R ⟨ht0, ht1.le⟩
    obtain ⟨M, hM, hzM⟩ := mem_sUnion.mp (hT.sUnion_eq ▸ (interior_subset hzR).1)
    by_cases hMP : M = P
    · exact hMP ▸ hzM
    · let Q : ↑(T \ {P}) := ⟨M, hM, hMP⟩
      have hzH : x + t • (p₀ - x) ∈ interior ((l Q).supportingHalfspace (c Q)) :=
        interior_mono (inter_subset_right.trans (iInter_subset _ Q)) hzR
      rw [ContinuousLinearMap.interior_supportingHalfspace (hp_ne Q) (c Q)] at hzH
      linarith [show l Q (x + t • (p₀ - x)) < c Q from hzH, hp_ge Q (x + t • (p₀ - x)) hzM]
  have htend : Tendsto (fun n : ℕ ↦ x + ((n : ℝ) + 2)⁻¹ • (p₀ - x)) atTop (𝓝 x) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add (hinv.smul_const (p₀ - x))
  exact hP_body.isClosed.mem_of_tendsto htend (Eventually.of_forall fun n ↦
    hseg_P ((n : ℝ) + 2)⁻¹ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)))
/-- For any tiling `T` of a convex body `K`, only finitely many extreme points of tiles in `T` lie
in the interior of `K`. -/
theorem finite_extremePoints_inter_interior_of_isTiling {K : Set E} {T : Set (Set E)}
    (hT : IsTiling K T) : ((⋃ P ∈ T, P.extremePoints ℝ) ∩ interior K).Finite := by
  have heq : (⋃ P ∈ T, P.extremePoints ℝ) ∩ interior K =
      ⋃ P ∈ T, (P.extremePoints ℝ ∩ interior K) := by
    ext x; simp only [mem_inter_iff, mem_iUnion]
    exact ⟨fun ⟨⟨P, hP, hxP⟩, hxK⟩ ↦ ⟨P, hP, hxP, hxK⟩,
      fun ⟨P, hP, hxP, hxK⟩ ↦ ⟨⟨P, hP, hxP⟩, hxK⟩⟩
  rw [heq]; refine hT.finite.biUnion fun P hP ↦ ?_
  obtain ⟨l, c, -, -, -, hP_eq⟩ := exists_separating_halfspaces_of_mem_isTiling hT hP
  have : Finite ↑(T \ {P}) := hT.finite.sdiff.to_subtype
  let f : ↑(T \ {P}) → Module.Dual ℝ E := fun Q ↦ -(l Q).toLinearMap
  let d : ↑(T \ {P}) → ℝ := fun Q ↦ -c Q
  have hpoly_eq : (⋂ Q : ↑(T \ {P}), {x | l Q x ≤ c Q}) = TauCeti.polyhedron f d := by
    ext x; simp [TauCeti.mem_polyhedron, f, d]
  have hsub_ext : P.extremePoints ℝ ∩ interior K ⊆ (TauCeti.polyhedron f d).extremePoints ℝ := by
    intro x ⟨hx_ext, hx_int⟩
    have hx_poly : x ∈ TauCeti.polyhedron f d := hpoly_eq ▸ (hP_eq ▸ extremePoints_subset hx_ext).2
    refine mem_extremePoints_iff_left.mpr ⟨hx_poly, fun y₁ hy₁ y₂ hy₂ hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, hx_comb⟩ := hseg
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
    let M : ℝ := ‖y₁ - x‖ + ‖y₂ - x‖ + 1; have hM_pos : 0 < M := by positivity
    let s : ℝ := min (1 / 2) (ε / (2 * M))
    have hs_pos : 0 < s := lt_min (by norm_num) (by positivity)
    have hsM : s * M < ε := calc
      s * M ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
    have hz_mem (y : E) (hy : y ∈ TauCeti.polyhedron f d) (hyn : ‖y - x‖ ≤ M) :
        (1 - s) • x + s • y ∈ P := by
      rw [hP_eq, hpoly_eq]
      refine ⟨interior_subset (hball ?_), TauCeti.convex_polyhedron hx_poly hy
        (by linarith [min_le_left (1 / 2 : ℝ) (ε / (2 * M))]) hs_pos.le (by linarith)⟩
      have hdiff : (1 - s) • x + s • y - x = s • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [mem_ball, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hs_pos.le]
      exact (mul_le_mul_of_nonneg_left hyn hs_pos.le).trans_lt hsM
    let z₁ : E := (1 - s) • x + s • y₁; let z₂ : E := (1 - s) • x + s • y₂
    have hz₁_P : z₁ ∈ P := hz_mem y₁ hy₁ (by dsimp [M]; linarith [norm_nonneg (y₂ - x)])
    have hz₂_P : z₂ ∈ P := hz_mem y₂ hy₂ (by dsimp [M]; linarith [norm_nonneg (y₁ - x)])
    have hx_open : x ∈ openSegment ℝ z₁ z₂ := ⟨a, b, ha, hb, hab, by
      calc a • ((1 - s) • x + s • y₁) + b • ((1 - s) • x + s • y₂)
          = (a + b) • ((1 - s) • x) + s • (a • y₁ + b • y₂) := by
            rw [smul_add, smul_add, add_smul, smul_add, smul_comm a s, smul_comm b s]; abel
        _ = x := by rw [hab, one_smul, hx_comb, sub_smul, one_smul, sub_add_cancel]⟩
    have hz₁_eq : z₁ = x := (mem_extremePoints_iff_left.mp hx_ext).2 z₁ hz₁_P z₂ hz₂_P hx_open
    have hdiff0 : s • (y₁ - x) = 0 := by
      calc s • (y₁ - x) = z₁ - x := by dsimp [z₁]; rw [sub_smul, one_smul, smul_sub]; abel
        _ = 0 := sub_eq_zero.mpr hz₁_eq
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff0).resolve_left hs_pos.ne')
  refine Set.Finite.subset (Set.finite_coe_iff.mp (Finite.of_injective
    (fun x : ↥((TauCeti.polyhedron f d).extremePoints ℝ) ↦ TauCeti.activeSet f d x.1)
    fun x y hxy ↦ ?_)) hsub_ext
  dsimp only at hxy; ext1
  refine sub_eq_zero.mp ((TauCeti.mem_extremePoints_polyhedron_iff.mp x.2).2 (x.1 - y.1)
    fun j hj ↦ ?_)
  have hjy : j ∈ TauCeti.activeSet f d y.1 := by rwa [← hxy]
  rw [map_sub, TauCeti.mem_activeSet.mp hj, TauCeti.mem_activeSet.mp hjy, sub_self]
/-- If a proper tiling `T` of a convex body `K` in a finite-dimensional real normed space contains a
tile `L = f '' K` whose similarity fixed point `simFixedPoint f` lies in `interior K`, then `K` is a
polytope. -/
theorem isPolytope_of_simFixedPoint_mem_interior [FiniteDimensional ℝ E] {K L : Set E}
    {T : Set (Set E)} (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L)
    (hx : simFixedPoint f ∈ interior K) : IsPolytope K := by
  classical
  let x₀ : E := simFixedPoint f
  have hr : simRatio f < 1 := simRatio_lt_one_of_mem_isProperTiling hT hL hf
  have hfix : f x₀ = x₀ := simFixedPoint_fixed_of_ratio_lt_one hr
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp
    hT.isTiling.isConvexBody.isBounded
  have htend : Tendsto (fun d : ℕ ↦ simRatio f ^ d * max R 1) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (simRatio_pos f).le hr).mul_const (max R 1)
  obtain ⟨d, hd1, hd_lt⟩ :=
    ((eventually_ge_atTop 1).and (htend.eventually (Iio_mem_nhds hε))).exists
  obtain ⟨T_d, hT_d, hmem_d⟩ := exists_isProperTiling_pow_image_mem hT hL hf hd1
  have hsub_int : (f ^ d) '' K ⊆ interior K := by
    rintro _ ⟨k, hk, rfl⟩; refine hball ?_
    have hpow_fix : (f ^ d) x₀ = x₀ := by
      rw [DilationEquiv.coe_pow]; exact Function.IsFixedPt.iterate hfix d
    rw [mem_ball, ← hpow_fix, dist_dilationEquiv_apply, simRatio_pow]
    have hk_le : dist k x₀ ≤ max R 1 := (mem_closedBall.mp (hR hk)).trans (le_max_left R 1)
    exact (mul_le_mul_of_nonneg_left hk_le (pow_nonneg (simRatio_pos f).le d)).trans_lt hd_lt
  have hfin_pow : (((f ^ d) '' K).extremePoints ℝ).Finite :=
    (finite_extremePoints_inter_interior_of_isTiling hT_d.isTiling).subset fun y hy ↦
      ⟨mem_biUnion hmem_d hy, hsub_int (extremePoints_subset hy)⟩
  rw [← dilationEquiv_image_extremePoints (f ^ d) K] at hfin_pow
  have hfin_K : (K.extremePoints ℝ).Finite := hfin_pow.of_finite_image (f ^ d).injective.injOn
  refine ⟨hfin_K.toFinset, ?_⟩; rw [Finite.coe_toFinset]
  exact hT.isTiling.isConvexBody.isCompact.convexHull_extremePoints
    hT.isTiling.isConvexBody.convex
end SeparatingAndExtreme
end Papers.arxiv_1011_4651
