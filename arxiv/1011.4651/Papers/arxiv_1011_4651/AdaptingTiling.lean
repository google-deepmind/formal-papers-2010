module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Adiprasito, "Characterization of
   polytopes via tilings with similar pieces", arXiv:1011.4651 (v1),
   https://arxiv.org/abs/1011.4651. Original paper copyright (c) 2010 Karim Adiprasito, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Papers.arxiv_1011_4651.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Adapting Tilings: Tangent Cones, Homothetic Pieces, Bases, and Tip-Simplex Deformation

Deformation theory for convex-body tilings with similar pieces, formalizing the section *Adapting a
tiling* of Karim Adiprasito, *Characterization of polytopes via tilings with similar pieces*
(`arXiv:1011.4651v1`, `main.tex` lines 109–152).

## Main declarations
- `Papers.«arxiv-1011.4651».solidTangentCone`,
  `Papers.«arxiv-1011.4651».convex_solidTangentCone`,
  `Papers.«arxiv-1011.4651».smul_mem_solidTangentCone`,
  `Papers.«arxiv-1011.4651».add_mem_solidTangentCone`: closed solid tangent cone at a base point
  and cone operations.
- `Papers.«arxiv-1011.4651».exists_pow_linearIsometryEquiv_sub_le`,
  `Papers.«arxiv-1011.4651».solidTangentCone_tile_eq`,
  `Papers.«arxiv-1011.4651».simOrthogonal_image_solidTangentCone_eq`,
  `Papers.«arxiv-1011.4651».solidTangentCone_pow_image_eq`,
  `Papers.«arxiv-1011.4651».eq_of_mem_tiling_of_simFixedPoint_mem`,
  `Papers.«arxiv-1011.4651».exists_ball_inter_eq_solidTangentCone`,
  `Papers.«arxiv-1011.4651».not_accPt_extremePoints_simFixedPoint`: orthogonal recurrence,
  tangent-cone invariance, uniqueness of the tile containing `simFixedPoint f`, local conicality,
  and non-accumulation of extreme points at `simFixedPoint f`.
- `Papers.«arxiv-1011.4651».exists_isProperTiling_homothetyDilation_of_ratio`,
  `Papers.«arxiv-1011.4651».exists_isProperTiling_isHomotheticSet_same_fixedPoint`: homothetic
  tile replacement for arbitrary contraction ratio `r ∈ (0, 1)` preserving `simFixedPoint`.
- `Papers.«arxiv-1011.4651».exists_truncated_solidTangentCone_eq`,
  `Papers.«arxiv-1011.4651».exists_base_convexHull_eq`: truncated solid-tangent-cone
  representation and codimension-one boundary base decomposition of `K`.
- `Papers.«arxiv-1011.4651».exists_isProperTiling_homothety_of_mem_tipSimplex`,
  `Papers.«arxiv-1011.4651».exists_isProperTiling_simFixedPoint_eq_of_mem_tipSimplex`: moving the
  similarity fixed point to any prescribed point `x₀ ∈ tipSimplex f`.

## Source correspondence
Corresponds to `main.tex` (`arXiv:1011.4651v1`):
- Lines 126–136: `solidTangentCone`, `exists_pow_linearIsometryEquiv_sub_le`,
  `solidTangentCone_tile_eq`, `simOrthogonal_image_solidTangentCone_eq`,
  `solidTangentCone_pow_image_eq`, `eq_of_mem_tiling_of_simFixedPoint_mem`,
  `exists_ball_inter_eq_solidTangentCone`, `not_accPt_extremePoints_simFixedPoint`.
- Lemma 5 (`main.tex`, lines 115–138): `exists_isProperTiling_homothetyDilation_of_ratio`,
  `exists_isProperTiling_isHomotheticSet_same_fixedPoint`.
- Lemma 6 (`main.tex`, lines 139–143): `exists_truncated_solidTangentCone_eq`,
  `exists_base_convexHull_eq`.
- Lemma 7 (`main.tex`, lines 145–152): `exists_isProperTiling_homothety_of_mem_tipSimplex`,
  `exists_isProperTiling_simFixedPoint_eq_of_mem_tipSimplex`.

## Formalization notes
In Lemma 6 (`main.tex`, line 142), the codimension-one base sets $B_i \subset \mathrm{bd}(K)$ are
described as $(n - 1)$-dimensional compact convex sets "with boundary" (nonempty relative
boundary). For $n = 1$, a $0$-dimensional compact convex set is a singleton with empty relative
boundary; for $n \ge 2$ (`2 ≤ Module.finrank ℝ E`), every nonempty $(n - 1)$-dimensional compact
convex set has nonempty `intrinsicFrontier`, matching the guard in `exists_base_convexHull_eq`.
See `Papers/arxiv-1011.4651/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Convex Filter Function Metric Set
open PaperLib.Convex
open scoped NNReal Pointwise Topology

namespace Papers.arxiv_1011_4651

/-! ### 1. Solid tangent cone -/

section SolidTangentCone
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- The **solid tangent cone** of `K` at `x₀`: the topological closure of the cone of directions
`{v | ∃ t > 0, x₀ + t • v ∈ K}` pointing from `x₀` into `K` (so the affine solid tangent cone based
at `x₀` is `x₀ +ᵥ solidTangentCone K x₀`). -/
def solidTangentCone (K : Set E) (x₀ : E) : Set E :=
  closure {v : E | ∃ t : ℝ, 0 < t ∧ x₀ + t • v ∈ K}
theorem solidTangentCone_def (K : Set E) (x₀ : E) :
    solidTangentCone K x₀ = closure {v : E | ∃ t : ℝ, 0 < t ∧ x₀ + t • v ∈ K} := rfl
/-- The solid tangent cone `solidTangentCone K x₀` is closed. -/
theorem isClosed_solidTangentCone (K : Set E) (x₀ : E) : IsClosed (solidTangentCone K x₀) :=
  isClosed_closure
/-- If `x₀ ∈ K`, then `0` belongs to `solidTangentCone K x₀`. -/
theorem zero_mem_solidTangentCone {K : Set E} {x₀ : E} (hx₀ : x₀ ∈ K) :
    (0 : E) ∈ solidTangentCone K x₀ := subset_closure ⟨1, one_pos, by simpa using hx₀⟩
/-- Monotonicity of `solidTangentCone` in the ambient set. -/
theorem solidTangentCone_mono {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) (x₀ : E) :
    solidTangentCone K₁ x₀ ⊆ solidTangentCone K₂ x₀ :=
  closure_mono fun _ ⟨t, ht, hmem⟩ ↦ ⟨t, ht, h hmem⟩
/-- For every `x ∈ K`, the displacement `x - x₀` belongs to `solidTangentCone K x₀`. -/
theorem sub_mem_solidTangentCone_of_mem {K : Set E} {x₀ x : E} (hx : x ∈ K) :
    x - x₀ ∈ solidTangentCone K x₀ := subset_closure ⟨1, one_pos, by simpa using hx⟩
/-- The solid tangent cone of a convex set `K` at any point `x₀` is convex. -/
theorem convex_solidTangentCone {K : Set E} (hK : Convex ℝ K) (x₀ : E) :
    Convex ℝ (solidTangentCone K x₀) := by
  refine Convex.closure fun v₁ ⟨t₁, ht₁, hv₁⟩ v₂ ⟨t₂, ht₂, hv₂⟩ a b ha hb hab ↦ ?_
  have hden : 0 < a / t₁ + b / t₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa using div_pos (by linarith : 0 < b) ht₂
    · exact add_pos_of_pos_of_nonneg (div_pos ha_pos ht₁) (div_nonneg hb ht₂.le)
  let T : ℝ := (a / t₁ + b / t₂)⁻¹; have hT : 0 < T := inv_pos.mpr hden
  let w₁ : ℝ := T * (a / t₁); let w₂ : ℝ := T * (b / t₂)
  have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂, T]; rw [← mul_add, inv_mul_cancel₀ hden.ne']
  have hcomb : w₁ • (x₀ + t₁ • v₁) + w₂ • (x₀ + t₂ • v₂) = x₀ + T • (a • v₁ + b • v₂) := by
    have h1 : w₁ * t₁ = T * a := by dsimp [w₁]; rw [mul_assoc, div_mul_cancel₀ _ ht₁.ne']
    have h2 : w₂ * t₂ = T * b := by dsimp [w₂]; rw [mul_assoc, div_mul_cancel₀ _ ht₂.ne']
    calc w₁ • (x₀ + t₁ • v₁) + w₂ • (x₀ + t₂ • v₂)
        = (w₁ + w₂) • x₀ + ((w₁ * t₁) • v₁ + (w₂ * t₂) • v₂) := by module
      _ = x₀ + T • (a • v₁ + b • v₂) := by rw [hw_sum, h1, h2]; module
  exact ⟨T, hT, hcomb ▸ hK hv₁ hv₂ (mul_nonneg hT.le (div_nonneg ha ht₁.le))
    (mul_nonneg hT.le (div_nonneg hb ht₂.le)) hw_sum⟩
/-- Nonnegative scalar multiplication preserves `solidTangentCone K x₀`. -/
theorem smul_mem_solidTangentCone {K : Set E} {x₀ v : E} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ solidTangentCone K x₀) : c • v ∈ solidTangentCone K x₀ := by
  let D : Set E := {u : E | ∃ t : ℝ, 0 < t ∧ x₀ + t • u ∈ K}
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul]
    obtain ⟨u, t₀, ht₀, hu⟩ : D.Nonempty := nonempty_iff_ne_empty.mpr fun hemp ↦ by
      rw [solidTangentCone_def, show {u : E | ∃ t : ℝ, 0 < t ∧ x₀ + t • u ∈ K} = D from rfl,
        hemp, closure_empty] at hv; exact hv
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine isClosed_closure.mem_of_tendsto (by simpa using hinv.smul_const u)
      (Eventually.of_forall fun n ↦ subset_closure ?_)
    have hn : 0 < (n : ℝ) + 1 := by positivity
    exact ⟨((n : ℝ) + 1) * t₀, mul_pos hn ht₀,
      by rwa [smul_smul, mul_right_comm, mul_inv_cancel₀ hn.ne', one_mul]⟩
  · have hmaps : MapsTo (fun u : E ↦ c • u) D D := fun u ⟨t, ht, hu⟩ ↦
      ⟨t / c, div_pos ht hc_pos, by rwa [smul_smul, div_mul_cancel₀ _ hc_pos.ne']⟩
    exact closure_minimal (hmaps.subset_preimage.trans (preimage_mono subset_closure))
      (isClosed_closure.preimage (continuous_const.smul continuous_id)) hv
/-- If `K` is convex, then `solidTangentCone K x₀` is closed under addition. -/
theorem add_mem_solidTangentCone {K : Set E} (hK : Convex ℝ K) {x₀ u v : E}
    (hu : u ∈ solidTangentCone K x₀) (hv : v ∈ solidTangentCone K x₀) :
    u + v ∈ solidTangentCone K x₀ := by
  have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v ∈ solidTangentCone K x₀ :=
    convex_solidTangentCone hK x₀ hu hv (by norm_num) (by norm_num) (by norm_num)
  simpa [smul_add, smul_smul] using smul_mem_solidTangentCone (show (0 : ℝ) ≤ 2 by norm_num) hmid
end SolidTangentCone

/-! ### 2. Orthogonal recurrence, tangent-cone equality, tile uniqueness, and local conicality -/

section LocalConicality
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma closure_interior_eq_self_of_body {P : Set E} (hP : IsConvexBody P) :
    closure (interior P) = P := by
  rw [hP.convex.closure_interior_eq_closure_of_nonempty_interior hP.nonempty_interior,
    hP.isClosed.closure_eq]
private lemma simOrthogonal_image_solidTangentCone {g : E ≃ᵈ E} {x₀ : E} (hg : g x₀ = x₀)
    (S : Set E) : (simOrthogonal g) '' solidTangentCone S x₀ = solidTangentCone (g '' S) x₀ := by
  have hdir (f : E ≃ᵈ E) (hf : f x₀ = x₀) (A : Set E) :
      (simOrthogonal f) '' {v : E | ∃ t : ℝ, 0 < t ∧ x₀ + t • v ∈ A} ⊆
        {v : E | ∃ t : ℝ, 0 < t ∧ x₀ + t • v ∈ f '' A} := by
    rintro _ ⟨v, ⟨t, ht, hv⟩, rfl⟩
    have heq : f (x₀ + t • v) = x₀ + (simRatio f * t) • simOrthogonal f v := by
      rw [dilationEquiv_apply_sub_fixedPoint hf (x₀ + t • v), add_sub_cancel_left, map_smul,
        smul_smul]
    exact ⟨simRatio f * t, mul_pos (simRatio_pos f) ht, heq ▸ mem_image_of_mem f hv⟩
  have hgsym : g.symm x₀ = x₀ := by nth_rw 1 [← hg]; exact g.symm_apply_apply x₀
  have hset_eq : (simOrthogonal g) '' {v : E | ∃ t : ℝ, 0 < t ∧ x₀ + t • v ∈ S} =
      {v : E | ∃ t : ℝ, 0 < t ∧ x₀ + t • v ∈ g '' S} := by
    refine Subset.antisymm (hdir g hg S) fun w hw ↦ ?_
    have hw' := hdir g.symm hgsym (g '' S) (mem_image_of_mem (simOrthogonal g.symm) hw)
    rw [show g.symm '' (g '' S) = S by ext; simp, simOrthogonal_symm] at hw'
    exact ⟨(simOrthogonal g).symm w, hw', (simOrthogonal g).apply_symm_apply w⟩
  rw [solidTangentCone_def, solidTangentCone_def, ← hset_eq]
  simpa using (simOrthogonal g).toHomeomorph.image_closure _
/-- In a finite-dimensional real normed space, the positive powers of any linear isometric
equivalence `M : E ≃ₗᵢ[ℝ] E` come arbitrarily close to the identity in operator norm. -/
theorem exists_pow_linearIsometryEquiv_sub_le [FiniteDimensional ℝ E] (M : E ≃ₗᵢ[ℝ] E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ v : E, ‖(M ^ d) v - v‖ ≤ δ * ‖v‖ := by
  let A : ℕ → (E →L[ℝ] E) := fun n ↦ (M ^ n).toContinuousLinearMap
  have hA_mem (n : ℕ) : A n ∈ Metric.closedBall (0 : E →L[ℝ] E) 1 :=
    mem_closedBall_zero_iff.mpr (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      rw [one_mul]; exact ((M ^ n).norm_map v).le)
  obtain ⟨B, -, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : E →L[ℝ] E) 1).tendsto_subseq hA_mem
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_tend (δ / 2) (half_pos hδ)
  have hlt : φ N < φ (N + 1) := hφ_mono (Nat.lt_succ_self N)
  let d : ℕ := φ (N + 1) - φ N; have hadd : φ N + d = φ (N + 1) := Nat.add_sub_of_le hlt.le
  have hdist : ‖A (φ (N + 1)) - A (φ N)‖ ≤ δ := by
    rw [← dist_eq_norm]
    have h1 : dist (A (φ (N + 1))) B < δ / 2 := hN (N + 1) (Nat.le_succ N)
    have h2 : dist (A (φ N)) B < δ / 2 := hN N le_rfl
    linarith [dist_triangle_right (A (φ (N + 1))) (A (φ N)) B]
  refine ⟨d, by omega, fun v ↦ ?_⟩
  have hpow_v : (M ^ φ N) ((M ^ d) v - v) = (M ^ φ (N + 1)) v - (M ^ φ N) v := by
    rw [map_sub, show (M ^ φ N) ((M ^ d) v) = (M ^ φ (N + 1)) v by rw [← hadd, pow_add]; rfl]
  calc ‖(M ^ d) v - v‖ = ‖(M ^ φ N) ((M ^ d) v - v)‖ := ((M ^ φ N).norm_map _).symm
    _ = ‖(A (φ (N + 1)) - A (φ N)) v‖ := by rw [hpow_v]; rfl
    _ ≤ ‖A (φ (N + 1)) - A (φ N)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
    _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg v)
private lemma pow_image_subset_tile {K L : Set E} {T : Set (Set E)} (hT : IsTiling K T)
    (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L) {d : ℕ} (hd : 1 ≤ d) :
    (f ^ d) '' K ⊆ L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction k with
  | zero => simp [hf]
  | succ m ih =>
    rw [_root_.pow_succ', DilationEquiv.coe_mul, image_comp]
    exact (image_mono ((ih (Nat.le_add_left 1 m)).trans (hT.subset_of_mem hL))).trans_eq hf
/-- For a tile `L = f '' K` in a proper tiling `T` of `K`, the solid tangent cone of `L` at
`simFixedPoint f` coincides with the solid tangent cone of `K` at `simFixedPoint f`. -/
theorem solidTangentCone_tile_eq [FiniteDimensional ℝ E] {K L : Set E} {T : Set (Set E)}
    (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L) :
    solidTangentCone L (simFixedPoint f) = solidTangentCone K (simFixedPoint f) := by
  let x₀ : E := simFixedPoint f
  have hfix : f x₀ = x₀ := simFixedPoint_fixed_of_mem_isProperTiling hT hL hf
  refine Subset.antisymm (solidTangentCone_mono (hT.isTiling.subset_of_mem hL) x₀) fun v hv ↦ ?_
  rw [← (isClosed_solidTangentCone L x₀).closure_eq, Metric.mem_closure_iff]; intro ε hε
  let δ : ℝ := ε / (‖v‖ + 1); have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨d, hd1, hd_bound⟩ := exists_pow_linearIsometryEquiv_sub_le (simOrthogonal f) hδ
  have hfix_d : (f ^ d) x₀ = x₀ := DilationEquiv.coe_pow f d ▸ Function.IsFixedPt.iterate hfix d
  have hw_mem : (simOrthogonal f ^ d) v ∈ solidTangentCone L x₀ := by
    have himg := simOrthogonal_image_solidTangentCone hfix_d K ▸
      mem_image_of_mem (simOrthogonal (f ^ d)) hv
    simpa [simOrthogonal_pow] using
      solidTangentCone_mono (pow_image_subset_tile hT.isTiling hL hf hd1) x₀ himg
  refine ⟨(simOrthogonal f ^ d) v, hw_mem, ?_⟩; rw [dist_comm, dist_eq_norm]
  calc ‖(simOrthogonal f ^ d) v - v‖ ≤ δ * ‖v‖ := hd_bound v
    _ < δ * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖v‖) hδ
    _ = ε := div_mul_cancel₀ ε (by positivity)
/-- The orthogonal component `simOrthogonal f` preserves `solidTangentCone K (simFixedPoint f)`. -/
theorem simOrthogonal_image_solidTangentCone_eq [FiniteDimensional ℝ E] {K L : Set E}
    {T : Set (Set E)} (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L) :
    (simOrthogonal f) '' solidTangentCone K (simFixedPoint f) =
      solidTangentCone K (simFixedPoint f) := by
  rw [simOrthogonal_image_solidTangentCone (simFixedPoint_fixed_of_mem_isProperTiling hT hL hf) K,
    hf, solidTangentCone_tile_eq hT hL hf]
/-- For every `i : ℕ`, the solid tangent cone of the iterated tile `(f ^ i) '' K` at
`simFixedPoint f` coincides with `solidTangentCone K (simFixedPoint f)`. -/
theorem solidTangentCone_pow_image_eq [FiniteDimensional ℝ E] {K L : Set E} {T : Set (Set E)}
    (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L) (i : ℕ) :
    solidTangentCone ((f ^ i) '' K) (simFixedPoint f) = solidTangentCone K (simFixedPoint f) := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ', DilationEquiv.coe_mul, image_comp,
      ← simOrthogonal_image_solidTangentCone (simFixedPoint_fixed_of_mem_isProperTiling hT hL hf)
        ((f ^ k) '' K), ih, simOrthogonal_image_solidTangentCone_eq hT hL hf]
/-- In a proper tiling `T` of `K` with `f '' K = L ∈ T`, `L` is the unique tile of `T` containing
`simFixedPoint f`. -/
theorem eq_of_mem_tiling_of_simFixedPoint_mem [FiniteDimensional ℝ E] {K L P : Set E}
    {T : Set (Set E)} (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L)
    (hP : P ∈ T) (hx₀P : simFixedPoint f ∈ P) : P = L := by
  by_contra hPL; let x₀ : E := simFixedPoint f
  have hP_body : IsConvexBody P := hT.isTiling.isConvexBody_of_mem hP
  have hL_body : IsConvexBody L := hT.isTiling.isConvexBody_of_mem hL
  have hdisj : Disjoint (interior P) (interior L) :=
    hT.isTiling.pairwise_disjoint_interior hP hL hPL
  obtain ⟨p, hp⟩ := hP_body.nonempty_interior
  have hp_cone : p - x₀ ∈ solidTangentCone L x₀ := solidTangentCone_tile_eq hT hL hf ▸
    solidTangentCone_mono (hT.isTiling.subset_of_mem hP) x₀
      (sub_mem_solidTangentCone_of_mem (interior_subset hp))
  obtain ⟨w, hw_int, s, hs_pos, hyL⟩ := mem_closure_iff.mp hp_cone
    ((fun w : E ↦ x₀ + w) ⁻¹' interior P)
    (isOpen_interior.preimage (continuous_const.add continuous_id)) (by simpa using hp)
  have hy_cl : x₀ + s • w ∈ closure (interior L) :=
    (closure_interior_eq_self_of_body hL_body).symm ▸ hyL
  let g : E → E := fun y ↦ x₀ + s⁻¹ • (y - x₀)
  have hg_open : IsOpen (g ⁻¹' interior P) := isOpen_interior.preimage
    (continuous_const.add (continuous_const.smul (continuous_id.sub continuous_const)))
  have hy_g : x₀ + s • w ∈ g ⁻¹' interior P := by
    change x₀ + s⁻¹ • (x₀ + s • w - x₀) ∈ interior P
    rwa [add_sub_cancel_left, inv_smul_smul₀ hs_pos.ne']
  obtain ⟨y', hzP, hy'L⟩ := mem_closure_iff.mp hy_cl _ hg_open hy_g; change g y' ∈ interior P at hzP
  rcases le_or_gt s 1 with hs_le | hs_gt
  · have hseg := hP_body.convex.add_smul_sub_mem_interior hx₀P hzP ⟨hs_pos, hs_le⟩
    rw [show x₀ + s • (g y' - x₀) = y' by
      dsimp [g]; rw [add_sub_cancel_left, smul_inv_smul₀ hs_pos.ne', add_sub_cancel]] at hseg
    exact disjoint_left.mp hdisj hseg hy'L
  · exact disjoint_left.mp hdisj hzP (hL_body.convex.add_smul_sub_mem_interior
      (simFixedPoint_mem_tile hT hL hf) hy'L ⟨inv_pos.mpr hs_pos, inv_le_one_of_one_le₀ hs_gt.le⟩)
/-- Local conicality at `simFixedPoint f`: there exists `ε > 0` such that inside
`Metric.ball (simFixedPoint f) ε`, the body `K`, the tile `L = f '' K`, and the affine solid tangent
cone `simFixedPoint f +ᵥ solidTangentCone K (simFixedPoint f)` all agree. -/
theorem exists_ball_inter_eq_solidTangentCone [FiniteDimensional ℝ E] {K L : Set E}
    {T : Set (Set E)} (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L) :
    ∃ ε > 0,
      Metric.ball (simFixedPoint f) ε ∩ K = Metric.ball (simFixedPoint f) ε ∩ L ∧
      Metric.ball (simFixedPoint f) ε ∩ K =
        Metric.ball (simFixedPoint f) ε ∩
          (simFixedPoint f +ᵥ solidTangentCone K (simFixedPoint f)) := by
  let x₀ : E := simFixedPoint f; have hK : IsConvexBody K := hT.isTiling.isConvexBody
  have hx₀K : x₀ ∈ K := simFixedPoint_mem_body hT hL hf
  have hfix : f x₀ = x₀ := simFixedPoint_fixed_of_mem_isProperTiling hT hL hf
  have hr_lt : simRatio f < 1 := simRatio_lt_one_of_mem_isProperTiling hT hL hf
  have hr_pos : 0 < simRatio f := simRatio_pos f
  have hU_closed : IsClosed (⋃ Q ∈ T \ {L}, Q) := hT.isTiling.finite.sdiff.isClosed_biUnion
    fun Q hQ ↦ (hT.isTiling.isConvexBody_of_mem hQ.1).isClosed
  have hx₀U : x₀ ∉ ⋃ Q ∈ T \ {L}, Q := fun ⟨_, ⟨Q, rfl⟩, _, ⟨hQ, rfl⟩, hx₀Q⟩ ↦
    hQ.2 (eq_of_mem_tiling_of_simFixedPoint_mem hT hL hf hQ.1 hx₀Q)
  obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU_closed.isOpen_compl x₀ hx₀U
  have hKL : Metric.ball x₀ ε ∩ K = Metric.ball x₀ ε ∩ L := by
    refine Subset.antisymm (fun z ⟨hz_ball, hzK⟩ ↦ ⟨hz_ball, ?_⟩)
      (inter_subset_inter_right _ (hT.isTiling.subset_of_mem hL))
    obtain ⟨Q, hQ, hzQ⟩ := mem_sUnion.mp (hT.isTiling.sUnion_eq ▸ hzK)
    exact if hQL : Q = L then hQL ▸ hzQ else
      False.elim (hballU hz_ball (mem_biUnion ⟨hQ, hQL⟩ hzQ))
  have hpow_ball (k : ℕ) : Metric.ball x₀ (simRatio f ^ k * ε) ∩ K ⊆ (f ^ (k + 1)) '' K := by
    induction k with
    | zero =>
      intro z hz; rw [pow_zero, one_mul] at hz; rw [pow_one, hf]
      exact (by rw [← hKL]; exact hz : z ∈ Metric.ball x₀ ε ∩ L).2
    | succ k ih =>
      rintro z ⟨hz_ball, hzK⟩
      have hpow_le : simRatio f ^ (k + 1) ≤ 1 := pow_le_one₀ hr_pos.le hr_lt.le
      have hz_ε : z ∈ Metric.ball x₀ ε :=
        mem_ball.mpr ((mem_ball.mp hz_ball).trans_le (by nlinarith))
      obtain ⟨w, hwK, rfl⟩ : z ∈ f '' K :=
        hf ▸ (by rw [← hKL]; exact ⟨hz_ε, hzK⟩ : z ∈ Metric.ball x₀ ε ∩ L).2
      have hdist_w : dist w x₀ < simRatio f ^ k * ε := by
        have h1 : dist (f w) x₀ < simRatio f ^ (k + 1) * ε := mem_ball.mp hz_ball
        rw [← hfix, dist_dilationEquiv_apply, _root_.pow_succ', mul_assoc] at h1
        exact lt_of_mul_lt_mul_left h1 hr_pos.le
      rw [_root_.pow_succ', DilationEquiv.coe_mul, image_comp]
      exact mem_image_of_mem f (ih ⟨mem_ball.mpr hdist_w, hwK⟩)
  have hpull (m : ℕ) (hm : 1 ≤ m) (y : E) (hy_norm : ‖y‖ < ε)
      (hy_img : x₀ + (simRatio f ^ m) • (simOrthogonal f ^ m) y ∈ K) : x₀ + y ∈ K := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hfix_m : (f ^ (k + 1)) x₀ = x₀ := by
      rw [DilationEquiv.coe_pow]; exact Function.IsFixedPt.iterate hfix (k + 1)
    have hfm_eq : (f ^ (k + 1)) (x₀ + y) =
        x₀ + (simRatio f ^ (k + 1)) • (simOrthogonal f ^ (k + 1)) y := by
      rw [dilationEquiv_apply_sub_fixedPoint hfix_m (x₀ + y), add_sub_cancel_left, simRatio_pow,
        simOrthogonal_pow]
    have hdist_m : dist ((f ^ (k + 1)) (x₀ + y)) x₀ < simRatio f ^ k * ε := by
      rw [← hfix_m, dist_dilationEquiv_apply, hfix_m, simRatio_pow, dist_eq_norm,
        add_sub_cancel_left, _root_.pow_succ']
      have hk_pos : 0 < simRatio f ^ k := pow_pos hr_pos k
      linarith [mul_lt_mul_of_pos_left hy_norm hk_pos,
        mul_le_mul_of_nonneg_right hr_lt.le (mul_nonneg hk_pos.le (norm_nonneg y))]
    exact (f ^ (k + 1)).injective.mem_set_image.mp
      (hpow_ball k ⟨mem_ball.mpr hdist_m, hfm_eq.symm ▸ hy_img⟩)
  have hdir_mem (w : E) (hw_norm : ‖w‖ < ε) (t : ℝ) (ht : 0 < t) (htw : x₀ + t • w ∈ K) :
      x₀ + w ∈ K := by
    have htend : Tendsto (fun m : ℕ ↦ simRatio f ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt
    obtain ⟨m₀, hm₀1, hm₀_lt⟩ :=
      ((eventually_ge_atTop 1).and (htend.eventually (Iio_mem_nhds ht))).exists
    change simRatio f ^ m₀ < t at hm₀_lt
    have hpre_closed : IsClosed ((fun y : E ↦ x₀ + y) ⁻¹' K) :=
      hK.isClosed.preimage (continuous_const.add continuous_id)
    suffices hw_pre : w ∈ closure ((fun y : E ↦ x₀ + y) ⁻¹' K) by
      rwa [hpre_closed.closure_eq] at hw_pre
    rw [Metric.mem_closure_iff]; intro η hη
    let δ : ℝ := η / (‖w‖ + 1); have hδ : 0 < δ := div_pos hη (by positivity)
    obtain ⟨j, hj1, hj_bound⟩ := exists_pow_linearIsometryEquiv_sub_le (simOrthogonal f ^ m₀) hδ
    let m : ℕ := m₀ * j; have hm_ge : m₀ ≤ m := Nat.le_mul_of_pos_right m₀ hj1
    let y : E := (simOrthogonal f ^ m).symm w
    have hα_le : simRatio f ^ m / t ≤ 1 :=
      (div_le_one ht).mpr ((pow_le_pow_of_le_one hr_pos.le hr_lt.le hm_ge).trans hm₀_lt.le)
    have hy_img : x₀ + (simRatio f ^ m) • (simOrthogonal f ^ m) y ∈ K := by
      rw [show (simOrthogonal f ^ m) y = w from (simOrthogonal f ^ m).apply_symm_apply w]
      let α : ℝ := simRatio f ^ m / t
      have hcomb : (1 - α) • x₀ + α • (x₀ + t • w) = x₀ + (simRatio f ^ m) • w := by
        calc (1 - α) • x₀ + α • (x₀ + t • w) = x₀ + (α * t) • w := by module
          _ = x₀ + (simRatio f ^ m) • w := by congr 2; exact div_mul_cancel₀ _ ht.ne'
      exact hcomb ▸ hK.convex hx₀K htw (sub_nonneg.mpr hα_le)
        (div_nonneg (pow_nonneg hr_pos.le m) ht.le) (sub_add_cancel 1 α)
    refine ⟨y, hpull m (Nat.mul_pos hm₀1 hj1) y (by simpa [y] using hw_norm) hy_img, ?_⟩
    have hiso : ‖w - y‖ = ‖((simOrthogonal f ^ m₀) ^ j) w - w‖ := by
      calc ‖w - y‖ = ‖(simOrthogonal f ^ m) (w - y)‖ := ((simOrthogonal f ^ m).norm_map _).symm
        _ = ‖(simOrthogonal f ^ m) w - w‖ := by
            rw [map_sub, (simOrthogonal f ^ m).apply_symm_apply, norm_sub_rev]
        _ = ‖((simOrthogonal f ^ m₀) ^ j) w - w‖ := by rw [← pow_mul]
    rw [dist_eq_norm, hiso]
    calc ‖((simOrthogonal f ^ m₀) ^ j) w - w‖ ≤ δ * ‖w‖ := hj_bound w
      _ < δ * (‖w‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖w‖) hδ
      _ = η := div_mul_cancel₀ η (by positivity)
  refine ⟨ε, hε, hKL, Subset.antisymm (fun z ⟨hz_ball, hzK⟩ ↦
    ⟨hz_ball, z - x₀, sub_mem_solidTangentCone_of_mem hzK, add_sub_cancel x₀ z⟩) ?_⟩
  rintro _ ⟨hz_ball, v, hv_cone, rfl⟩; refine ⟨hz_ball, ?_⟩
  have hv_norm : ‖v‖ < ε := by simpa [dist_eq_norm] using mem_ball.mp hz_ball
  let D : Set E := {w : E | ∃ t : ℝ, 0 < t ∧ x₀ + t • w ∈ K}
  have hv_cl : v ∈ closure (Metric.ball 0 ε ∩ D) := by
    rw [Metric.mem_closure_iff]; intro δ hδ
    obtain ⟨w, hwD, hvw⟩ := Metric.mem_closure_iff.mp hv_cone
      (min δ (ε - ‖v‖)) (lt_min hδ (sub_pos.mpr hv_norm))
    refine ⟨w, ⟨mem_ball_zero_iff.mpr ?_, hwD⟩, hvw.trans_le (min_le_left _ _)⟩
    have htri : ‖w‖ ≤ ‖v‖ + dist v w := by rw [dist_comm, dist_eq_norm]; exact norm_le_insert' w v
    linarith [hvw.trans_le (min_le_right δ (ε - ‖v‖))]
  have hsub_pre : Metric.ball 0 ε ∩ D ⊆ (fun w : E ↦ x₀ + w) ⁻¹' K := by
    rintro w ⟨hw_ball, t, ht, htw⟩; exact hdir_mem w (mem_ball_zero_iff.mp hw_ball) t ht htw
  exact closure_minimal hsub_pre (hK.isClosed.preimage (continuous_const.add continuous_id)) hv_cl
/-- For a tile `L = f '' K` in a proper tiling `T` of `K`, the fixed point `simFixedPoint f` is not
an accumulation point of `K.extremePoints ℝ`. -/
theorem not_accPt_extremePoints_simFixedPoint [FiniteDimensional ℝ E] {K L : Set E}
    {T : Set (Set E)} (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L) :
    ¬ AccPt (simFixedPoint f) (𝓟 (K.extremePoints ℝ)) := by
  let x₀ : E := simFixedPoint f
  obtain ⟨ε, hε, -, hcone⟩ := exists_ball_inter_eq_solidTangentCone hT hL hf; intro hacc
  obtain ⟨z, ⟨hz_ball, hz_ext⟩, hzx₀⟩ :=
    accPt_iff_nhds.mp hacc (Metric.ball x₀ (ε / 2)) (Metric.ball_mem_nhds x₀ (half_pos hε))
  let z' : E := x₀ + (2 : ℝ) • (z - x₀)
  have hz'_ball : z' ∈ Metric.ball x₀ ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [show ‖z - x₀‖ < ε / 2 by simpa [dist_eq_norm] using mem_ball.mp hz_ball]
  have hz'_cone : z' ∈ x₀ +ᵥ solidTangentCone K x₀ := ⟨(2 : ℝ) • (z - x₀),
    smul_mem_solidTangentCone (by norm_num)
      (sub_mem_solidTangentCone_of_mem (extremePoints_subset hz_ext)), rfl⟩
  have hz'K : z' ∈ K := (by rw [hcone]; exact ⟨hz'_ball, hz'_cone⟩ : z' ∈ Metric.ball x₀ ε ∩ K).2
  have hz_seg : z ∈ openSegment ℝ x₀ z' :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by dsimp [z']; module⟩
  exact hzx₀ ((mem_extremePoints_iff_left.mp hz_ext).2 x₀
    (simFixedPoint_mem_body hT hL hf) z' hz'K hz_seg).symm
end LocalConicality

/-! ### 3. Replacing a similar tile by a homothetic tile with the same fixed point -/

section HomothetyAdaptation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private noncomputable def centeredSimEquiv (x₀ : E) {t : ℝ} (ht : 0 < t) (M : E ≃ₗᵢ[ℝ] E) :
    E ≃ᵈ E where
  toEquiv :=
    { toFun := fun x ↦ x₀ + t • M (x - x₀)
      invFun := fun y ↦ x₀ + t⁻¹ • M.symm (y - x₀)
      left_inv := fun x ↦ by
        dsimp only; rw [add_sub_cancel_left, map_smul, M.symm_apply_apply, smul_smul,
          inv_mul_cancel₀ ht.ne', one_smul, add_sub_cancel]
      right_inv := fun y ↦ by
        dsimp only; rw [add_sub_cancel_left, map_smul, M.apply_symm_apply, smul_smul,
          mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel] }
  edist_eq' := by
    refine ⟨⟨t, ht.le⟩, NNReal.coe_ne_zero.mp ht.ne', fun x y ↦ ?_⟩
    dsimp only; rw [edist_dist, edist_dist]
    have hd : dist (x₀ + t • M (x - x₀)) (x₀ + t • M (y - x₀)) = t * dist x y := by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, sub_sub_sub_cancel_right,
        norm_smul, Real.norm_of_nonneg ht.le, M.norm_map, dist_eq_norm]
    rw [hd, ENNReal.ofReal_mul ht.le]; congr 1; exact ENNReal.ofReal_eq_coe_nnreal ht.le
private lemma homothetyDilation_ssubset_of_lt_one [Nontrivial E] {K : Set E} (hK : IsConvexBody K)
    {x₀ : E} (hx₀ : x₀ ∈ K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    homothetyDilation x₀ hr0 '' K ⊂ K := by
  have hsub : homothetyDilation x₀ hr0 '' K ⊆ K := by
    rintro _ ⟨x, hx, rfl⟩; rw [homothetyDilation_apply]
    exact (show (1 - r) • x₀ + r • x = x₀ + r • (x - x₀) by module) ▸
      hK.convex hx₀ hx (sub_nonneg.mpr hr1.le) hr0.le (sub_add_cancel 1 r)
  refine ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
  obtain ⟨p, hp⟩ := hK.nonempty_interior
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let q : E := p + (δ / (2 * ‖v‖)) • v
  have hqp : dist q p = δ / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hdiam_pos : 0 < Metric.diam K := (show 0 < dist q p by linarith).trans_le
    (Metric.dist_le_diam_of_mem hK.isBounded
      (interior_subset (hball (by rw [mem_ball, hqp]; linarith))) (interior_subset hp))
  have hdiam_eq : Metric.diam (homothetyDilation x₀ hr0 '' K) = r * Metric.diam K := by
    rw [Dilation.diam_image, ← simRatio_def, simRatio_homothetyDilation]
  rw [heq] at hdiam_eq; nlinarith
/-- If a proper tiling `T` of `K` contains a similar tile `L = f '' K`, then for **every**
contraction ratio `r ∈ (0, 1)` there exists a proper tiling `T'` of `K` containing the homothetic
tile `homothetyDilation (simFixedPoint f) hr0 '' K`. -/
theorem exists_isProperTiling_homothetyDilation_of_ratio [FiniteDimensional ℝ E] {K L : Set E}
    {T : Set (Set E)} (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ T', IsProperTiling K T' ∧ homothetyDilation (simFixedPoint f) hr0 '' K ∈ T' := by
  have : Nontrivial E := hT.nontrivial; let x₀ : E := simFixedPoint f
  have hK : IsConvexBody K := hT.isTiling.isConvexBody
  have hx₀K : x₀ ∈ K := simFixedPoint_mem_body hT hL hf
  have hfix : f x₀ = x₀ := simFixedPoint_fixed_of_mem_isProperTiling hT hL hf
  have hr_lt := simRatio_lt_one_of_mem_isProperTiling hT hL hf; have hr_pos := simRatio_pos f
  obtain ⟨ε, hε, -, hcone⟩ := exists_ball_inter_eq_solidTangentCone hT hL hf
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hK.isBounded
  let R : ℝ := max R₀ ε + 1
  have hR_pos : 0 < R := hε.trans (by dsimp [R]; linarith [le_max_right R₀ ε])
  have hK_ball (x : E) (hx : x ∈ K) : ‖x - x₀‖ < R := by
    rw [← dist_eq_norm]; dsimp [R]; linarith [mem_closedBall.mp (hR₀ hx), le_max_left R₀ ε]
  have htend : Tendsto (fun d : ℕ ↦ simRatio f ^ d) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt
  obtain ⟨d, hd1, hd_lt⟩ := ((eventually_ge_atTop 1).and
    (htend.eventually (Iio_mem_nhds (mul_pos hr0 (div_pos hε hR_pos))))).exists
  change simRatio f ^ d < r * (ε / R) at hd_lt
  have hpow_pos : 0 < simRatio f ^ d := pow_pos hr_pos d
  let t : ℝ := r / simRatio f ^ d; have ht : 0 < t := div_pos hr0 hpow_pos
  have ht_inv_lt : t⁻¹ < ε / R := by
    dsimp [t]; rw [inv_div, div_lt_iff₀ hr0]; linarith [mul_comm r (ε / R)]
  let g : E ≃ᵈ E := centeredSimEquiv x₀ ht (simOrthogonal f ^ d).symm
  have hfix_d : (f ^ d) x₀ = x₀ := DilationEquiv.coe_pow f d ▸ Function.IsFixedPt.iterate hfix d
  have hgf (x : E) : g ((f ^ d) x) = homothetyDilation x₀ hr0 x := by
    rw [dilationEquiv_apply_sub_fixedPoint hfix_d x, simRatio_pow, simOrthogonal_pow]
    change x₀ + t • (simOrthogonal f ^ d).symm
      (x₀ + (simRatio f ^ d) • (simOrthogonal f ^ d) (x - x₀) - x₀) = _
    rw [add_sub_cancel_left, map_smul, (simOrthogonal f ^ d).symm_apply_apply, smul_smul,
      div_mul_cancel₀ _ hpow_pos.ne', homothetyDilation_apply]
  have hg_pow : g '' ((f ^ d) '' K) = homothetyDilation x₀ hr0 '' K :=
    image_comp g (f ^ d) K ▸ image_congr fun x _ ↦ hgf x
  have hcone_pow : (simOrthogonal f ^ d) '' solidTangentCone K x₀ = solidTangentCone K x₀ := by
    rw [← simOrthogonal_pow, simOrthogonal_image_solidTangentCone hfix_d K,
      solidTangentCone_pow_image_eq hT hL hf d]
  have hK_sub : K ⊆ g '' K := by
    intro x hx; let w : E := t⁻¹ • (simOrthogonal f ^ d) (x - x₀)
    have hw_norm : ‖w‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), (simOrthogonal f ^ d).norm_map]
      calc t⁻¹ * ‖x - x₀‖ ≤ (ε / R) * ‖x - x₀‖ :=
            mul_le_mul_of_nonneg_right ht_inv_lt.le (norm_nonneg _)
        _ < (ε / R) * R := mul_lt_mul_of_pos_left (hK_ball x hx) (div_pos hε hR_pos)
        _ = ε := div_mul_cancel₀ ε hR_pos.ne'
    have hw_cone : w ∈ solidTangentCone K x₀ := smul_mem_solidTangentCone (inv_nonneg.mpr ht.le)
      (hcone_pow ▸ mem_image_of_mem _ (sub_mem_solidTangentCone_of_mem hx))
    have hxw_ball : x₀ + w ∈ Metric.ball x₀ ε := by
      rwa [mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hxw_K : x₀ + w ∈ K :=
      (by rw [hcone]; exact ⟨hxw_ball, w, hw_cone, rfl⟩ : x₀ + w ∈ Metric.ball x₀ ε ∩ K).2
    refine ⟨x₀ + w, hxw_K, ?_⟩
    change x₀ + t • (simOrthogonal f ^ d).symm (x₀ + w - x₀) = x
    dsimp [w]; rw [add_sub_cancel_left, map_smul, (simOrthogonal f ^ d).symm_apply_apply, smul_smul,
      mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
  obtain ⟨T_d, hT_d, hmem_d⟩ := exists_isProperTiling_pow_image_mem hT hL hf hd1
  exact ⟨tilingInter ((Set.image g) '' T_d) {K},
    isProperTiling_tilingInter_singleton (hT_d.isTiling.image_dilationEquiv g) hK hK_sub
      ⟨(f ^ d) '' K, hmem_d, hg_pow⟩ (homothetyDilation_ssubset_of_lt_one hK hx₀K hr0 hr1)⟩
/-- Replacing a similar tile `L = f '' K` in a proper tiling `T` of `K` by a positively homothetic
tile `L'` in a new proper tiling `T'` of `K` via a homothety `g` (`simOrthogonal g = 1`) whose
fixed point coincides with `simFixedPoint f`. -/
theorem exists_isProperTiling_isHomotheticSet_same_fixedPoint [FiniteDimensional ℝ E]
    {K L : Set E} {T : Set (Set E)} (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E}
    (hf : f '' K = L) :
    ∃ (T' : Set (Set E)) (L' : Set E) (g : E ≃ᵈ E),
      IsProperTiling K T' ∧ L' ∈ T' ∧ g '' K = L' ∧ simOrthogonal g = 1 ∧
        IsHomotheticSet K L' ∧ simFixedPoint g = simFixedPoint f := by
  have : Nontrivial E := hT.nontrivial
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨T', hT', hmem'⟩ := exists_isProperTiling_homothetyDilation_of_ratio hT hL hf hr0 hr1
  exact ⟨T', _, homothetyDilation (simFixedPoint f) hr0, hT', hmem', rfl,
    simOrthogonal_homothetyDilation (simFixedPoint f) hr0,
    isHomotheticSet_image_homothetyDilation K (simFixedPoint f) hr0,
    simFixedPoint_homothetyDilation (simFixedPoint f) hr0 hr1.ne⟩
end HomothetyAdaptation

/-! ### 4. Truncated-cone identity and codimension-one base decomposition -/

section TopHelpers
variable {E : Type*} [TopologicalSpace E]
private lemma interior_biUnion_eq_empty_of_finset {ι : Type*} (S : Finset ι) (C : ι → Set E)
    (hcl : ∀ i ∈ S, IsClosed (C i)) (hint : ∀ i ∈ S, interior (C i) = ∅) :
    interior (⋃ i ∈ S, C i) = ∅ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    have hA : IsClosed (C a) := hcl a (Finset.mem_insert_self a s)
    have hintA : interior (C a) = ∅ := hint a (Finset.mem_insert_self a s)
    have hintB : interior (⋃ i ∈ s, C i) = ∅ :=
      ih (fun i hi ↦ hcl i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have hsubB : interior (C a ∪ ⋃ i ∈ s, C i) \ C a ⊆ interior (⋃ i ∈ s, C i) :=
      interior_maximal (fun _ hy ↦ (interior_subset hy.1).resolve_left hy.2)
        (isOpen_interior.sdiff hA)
    rw [hintB, subset_empty_iff, sdiff_eq_empty] at hsubB
    have hsubA := interior_maximal hsubB isOpen_interior
    rw [hintA] at hsubA; exact hsubA hx
end TopHelpers
section BaseDecomposition
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma cone_inter_halfspaces_eq_tile {K L' : Set E} {x₀ : E} {ε : ℝ} (hε : 0 < ε)
    (hL'_closed : IsClosed L') (hx₀L' : x₀ ∈ L')
    (hL'_half : L' ⊆ Metric.closedBall x₀ (ε / 2))
    (hcone : Metric.ball x₀ ε ∩ K = Metric.ball x₀ ε ∩ (x₀ +ᵥ solidTangentCone K x₀))
    {m : ℕ} {l : Fin m → StrongDual ℝ E} {c' : Fin m → ℝ} (hc'_pos : ∀ i, 0 < c' i)
    (hL'_eq : L' = K ∩ ⋂ i : Fin m, {z | l i (z - x₀) ≤ c' i}) :
    L' = (x₀ +ᵥ solidTangentCone K x₀) ∩ ⋂ i : Fin m, {z | l i (z - x₀) ≤ c' i} := by
  refine Subset.antisymm (fun z hz ↦ ⟨⟨z - x₀, sub_mem_solidTangentCone_of_mem (hL'_eq ▸ hz).1,
    add_sub_cancel x₀ z⟩, (hL'_eq ▸ hz).2⟩) ?_
  rintro _ ⟨⟨v, hv_cone, rfl⟩, hz_inter⟩; change x₀ + v ∈ L'
  let S_t : Set ℝ := {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧ x₀ + t • v ∈ L'}
  have hS_ne : S_t.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using hx₀L'⟩
  have hS_bdd : BddAbove S_t := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hS_closed : IsClosed S_t := isClosed_Icc.inter
    (hL'_closed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  let t_max : ℝ := sSup S_t; have ht_mem : t_max ∈ S_t := hS_closed.csSup_mem hS_ne hS_bdd
  suffices ht_eq : t_max = 1 by simpa [ht_eq] using ht_mem.2
  refine le_antisymm ht_mem.1.2 ?_; by_contra! ht_lt
  have hdist_tmax : ‖t_max • v‖ ≤ ε / 2 := by
    simpa [dist_eq_norm] using mem_closedBall.mp (hL'_half ht_mem.2)
  let δ : ℝ := min (1 - t_max) (ε / (4 * (‖v‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ht_lt) (div_pos hε (by positivity))
  let t' : ℝ := t_max + δ
  have ht'_Icc : t' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht_mem.1.1],
    by dsimp [t']; linarith [min_le_left (1 - t_max) (ε / (4 * (‖v‖ + 1)))]⟩
  have ht'_ball : x₀ + t' • v ∈ Metric.ball x₀ ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hδv : ‖δ • v‖ < ε / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
      calc δ * ‖v‖ ≤ (ε / (4 * (‖v‖ + 1))) * (‖v‖ + 1) := mul_le_mul (min_le_right _ _)
            (le_add_of_nonneg_right zero_le_one) (norm_nonneg _) (div_nonneg hε.le (by positivity))
        _ = ε / 4 := by field_simp
        _ < ε / 2 := by linarith
    have htri : ‖t' • v‖ ≤ ‖t_max • v‖ + ‖δ • v‖ := by dsimp [t']; rw [add_smul]; apply norm_add_le
    linarith
  have ht'_K : x₀ + t' • v ∈ K := (by rw [hcone]; exact ⟨ht'_ball, t' • v,
    smul_mem_solidTangentCone ht'_Icc.1 hv_cone, rfl⟩ : x₀ + t' • v ∈ Metric.ball x₀ ε ∩ K).2
  have ht'_L' : x₀ + t' • v ∈ L' := by
    rw [hL'_eq]; refine ⟨ht'_K, mem_iInter.mpr fun i ↦ ?_⟩
    have h0 : l i (x₀ + v - x₀) ≤ c' i := mem_iInter.mp hz_inter i; rw [add_sub_cancel_left] at h0
    rw [mem_ofPred_eq, add_sub_cancel_left, map_smul, smul_eq_mul]
    linarith [mul_nonneg (sub_nonneg.mpr ht'_Icc.2) (hc'_pos i).le,
      mul_le_mul_of_nonneg_left h0 ht'_Icc.1]
  linarith [le_csSup hS_bdd ⟨ht'_Icc, ht'_L'⟩]
/-- Any convex body `K` admitting a proper tiling `T` with a similar tile `L = f '' K` equals the
intersection of its affine solid tangent cone at `simFixedPoint f` with finitely many closed
half-spaces `{x | l i (x - simFixedPoint f) ≤ d i}` with `l i ≠ 0` and `d i > 0`. -/
theorem exists_truncated_solidTangentCone_eq [FiniteDimensional ℝ E] {K L : Set E}
    {T : Set (Set E)} (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L) :
    ∃ (m : ℕ) (l : Fin m → StrongDual ℝ E) (d : Fin m → ℝ),
      (∀ i, l i ≠ 0) ∧ (∀ i, 0 < d i) ∧
      (∀ i, ∀ x ∈ K, l i (x - simFixedPoint f) ≤ d i) ∧
      K = (simFixedPoint f +ᵥ solidTangentCone K (simFixedPoint f)) ∩
        ⋂ i : Fin m, {x | l i (x - simFixedPoint f) ≤ d i} := by
  classical
  let x₀ : E := simFixedPoint f; have hK : IsConvexBody K := hT.isTiling.isConvexBody
  have hx₀K : x₀ ∈ K := simFixedPoint_mem_body hT hL hf
  obtain ⟨ε, hε, -, hcone⟩ := exists_ball_inter_eq_solidTangentCone hT hL hf
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hK.isBounded
  let R : ℝ := max R₀ ε + 1; have hR_gt : ε < R := by dsimp [R]; linarith [le_max_right R₀ ε]
  have hR_pos : 0 < R := hε.trans hR_gt; let μ : ℝ := ε / (2 * R)
  have hμ0 : 0 < μ := div_pos hε (by positivity)
  have hμ1 : μ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  let h_μ : E ≃ᵈ E := homothetyDilation x₀ hμ0; let L' : Set E := h_μ '' K
  obtain ⟨T', hT', hL'⟩ := exists_isProperTiling_homothetyDilation_of_ratio hT hL hf hμ0 hμ1
  change L' ∈ T' at hL'; have hx₀L' : x₀ ∈ L' := ⟨x₀, hx₀K, homothetyDilation_self x₀ hμ0⟩
  have hL'_half : L' ⊆ Metric.closedBall x₀ (ε / 2) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall, homothetyDilation_apply, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hμ0.le, ← dist_eq_norm]
    have hxR : dist x x₀ ≤ R := by
      dsimp [R]; linarith [mem_closedBall.mp (hR₀ hx), le_max_left R₀ ε]
    calc μ * dist x x₀ ≤ (ε / (2 * R)) * R := mul_le_mul_of_nonneg_left hxR hμ0.le
      _ = ε / 2 := by field_simp
  have hball_sub_L' : Metric.ball x₀ (μ * ε) ∩ K ⊆ L' := by
    rintro z ⟨hz_ball, hzK⟩; let w : E := h_μ.symm z
    have hw_ball : w ∈ Metric.ball x₀ ε := by
      rw [mem_ball, show w = x₀ + μ⁻¹ • (z - x₀) from rfl, dist_eq_norm, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ0.le), ← dist_eq_norm]
      exact (inv_mul_lt_iff₀ hμ0).mpr (mem_ball.mp hz_ball)
    have hw_cone : w ∈ x₀ +ᵥ solidTangentCone K x₀ := ⟨μ⁻¹ • (z - x₀),
      smul_mem_solidTangentCone (inv_nonneg.mpr hμ0.le) (sub_mem_solidTangentCone_of_mem hzK), rfl⟩
    exact ⟨w, (by rw [hcone]; exact ⟨hw_ball, hw_cone⟩ : w ∈ Metric.ball x₀ ε ∩ K).2,
      h_μ.apply_symm_apply z⟩
  obtain ⟨l₀, c₀, hl₀_ne, hl₀_le, hl₀_ge, hL'_eq₀⟩ :=
    exists_separating_halfspaces_of_mem_isTiling hT'.isTiling hL'
  have hfin_sdiff : (T' \ {L'}).Finite := hT'.isTiling.finite.sdiff
  let S_fin : Finset (Set E) := hfin_sdiff.toFinset
  let m : ℕ := S_fin.card; let e : Fin m ≃ S_fin := S_fin.equivFin.symm
  let Q_of (i : Fin m) : ↑(T' \ {L'}) := ⟨(e i).1, hfin_sdiff.mem_toFinset.mp (e i).2⟩
  let l (i : Fin m) : StrongDual ℝ E := l₀ (Q_of i); let c' (i : Fin m) : ℝ := c₀ (Q_of i) - l i x₀
  have hL'_eq : L' = K ∩ ⋂ i : Fin m, {z | l i (z - x₀) ≤ c' i} := by
    rw [hL'_eq₀]; ext z; refine and_congr_right fun _ ↦ ?_
    simp only [mem_iInter, mem_ofPred_eq, map_sub, c', l]
    refine ⟨fun h i ↦ by linarith [h (Q_of i)], fun h Q ↦ ?_⟩
    let qS : S_fin := ⟨Q.1, hfin_sdiff.mem_toFinset.mpr Q.2⟩
    have hQi : Q_of (e.symm qS) = Q := by
      ext1; dsimp [Q_of, qS]; exact congrArg Subtype.val (e.apply_symm_apply qS)
    linarith [hQi ▸ h (e.symm qS)]
  have hc'_pos (i : Fin m) : 0 < c' i := by
    have hc'_nn : 0 ≤ c' i := by have h0 := hl₀_le (Q_of i) x₀ hx₀L'; dsimp [c', l]; linarith
    refine lt_of_le_of_ne hc'_nn fun hc'_zero ↦ ?_
    obtain ⟨y₀, hy₀⟩ := (hT'.isTiling.isConvexBody_of_mem (Q_of i).2.1).nonempty_interior
    obtain ⟨y, hy_int, hy_gt⟩ : ∃ y ∈ interior (Q_of i).1, c₀ (Q_of i) < l i y := by
      by_contra! hall
      have hy₀_int := interior_maximal
        (fun y hy ↦ ContinuousLinearMap.mem_supportingHalfspace_iff.mpr (hall y hy))
        isOpen_interior hy₀
      rw [ContinuousLinearMap.interior_supportingHalfspace (hl₀_ne (Q_of i))
        (c₀ (Q_of i))] at hy₀_int
      linarith [show l i y₀ < c₀ (Q_of i) from hy₀_int, hl₀_ge (Q_of i) y₀ (interior_subset hy₀)]
    have hyK : y ∈ K := hT'.isTiling.subset_of_mem (Q_of i).2.1 (interior_subset hy_int)
    let s : ℝ := min 1 ((μ * ε) / (2 * (‖y - x₀‖ + 1)))
    have hs_pos : 0 < s := lt_min one_pos (div_pos (mul_pos hμ0 hε) (by positivity))
    let z : E := x₀ + s • (y - x₀)
    have hzK : z ∈ K := (show (1 - s) • x₀ + s • y = z by dsimp [z]; module) ▸
      hK.convex hx₀K hyK (sub_nonneg.mpr (min_le_left _ _)) hs_pos.le (sub_add_cancel 1 s)
    have hz_ball : z ∈ Metric.ball x₀ (μ * ε) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
      calc s * ‖y - x₀‖ ≤ ((μ * ε) / (2 * (‖y - x₀‖ + 1))) * (‖y - x₀‖ + 1) :=
            mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one)
              (norm_nonneg _) (div_nonneg (mul_pos hμ0 hε).le (by positivity))
        _ = (μ * ε) / 2 := by field_simp
        _ < μ * ε := half_lt_self (mul_pos hμ0 hε)
    have hz_le : l i (z - x₀) ≤ c' i := mem_iInter.mp (hL'_eq ▸ hball_sub_L' ⟨hz_ball, hzK⟩).2 i
    have hz_val : l i (z - x₀) = s * l i (y - x₀) := by
      dsimp [z]; rw [add_sub_cancel_left, map_smul, smul_eq_mul]
    have hy_pos : 0 < l i (y - x₀) := by rw [map_sub]; dsimp [c', l] at hc'_zero; linarith
    nlinarith [mul_pos hs_pos hy_pos]
  have hL'_cone_eq := cone_inter_halfspaces_eq_tile hε
    (hT'.isTiling.isConvexBody_of_mem hL').isClosed hx₀L' hL'_half hcone hc'_pos hL'_eq
  let d (i : Fin m) : ℝ := μ⁻¹ * c' i
  have hd_pos (i : Fin m) : 0 < d i := mul_pos (inv_pos.mpr hμ0) (hc'_pos i)
  have hK_eq : K = (x₀ +ᵥ solidTangentCone K x₀) ∩ ⋂ i : Fin m, {x | l i (x - x₀) ≤ d i} := by
    ext x; rw [h_μ.injective.mem_set_image.symm]; change h_μ x ∈ L' ↔ _
    rw [hL'_cone_eq, mem_inter_iff, mem_inter_iff, mem_iInter, mem_iInter]
    refine and_congr ?_ (forall_congr' fun i ↦ ?_)
    · simp only [h_μ, homothetyDilation_apply, mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨u, hu, hux⟩ ↦ ⟨μ⁻¹ • u, smul_mem_solidTangentCone (inv_nonneg.mpr hμ0.le) hu,
          by rw [add_left_cancel hux, inv_smul_smul₀ hμ0.ne', add_sub_cancel]⟩,
        fun ⟨w, hw, hwx⟩ ↦ ⟨μ • w, smul_mem_solidTangentCone hμ0.le hw,
          by rw [← hwx, add_sub_cancel_left]⟩⟩
    · simp only [h_μ, homothetyDilation_apply, mem_ofPred_eq, add_sub_cancel_left, map_smul,
        smul_eq_mul, d]
      exact ⟨fun h ↦ (le_inv_mul_iff₀ hμ0).mpr h, fun h ↦ (le_inv_mul_iff₀ hμ0).mp h⟩
  exact ⟨m, l, d, fun i ↦ hl₀_ne (Q_of i), hd_pos,
    fun i x hx ↦ mem_iInter.mp (hK_eq ▸ hx).2 i, hK_eq⟩
private lemma interior_eq_empty_of_affineDim_lt [FiniteDimensional ℝ E] {S : Set E}
    (hdim : affineDim S < Module.finrank ℝ E) : interior S = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hle := affineDim_mono ((Metric.closedBall_subset_ball (half_lt_self hr)).trans
    (hball.trans interior_subset))
  rw [affineDim_closedBall_eq_finrank p (half_pos hr)] at hle; omega
private lemma ray_hit_truncated_cone {K : Set E} (hK : IsConvexBody K) {x₀ : E} {m : ℕ}
    {l : Fin m → StrongDual ℝ E} {d : Fin m → ℝ}
    (hK_eq : K = (x₀ +ᵥ solidTangentCone K x₀) ∩ ⋂ j : Fin m, {x | l j (x - x₀) ≤ d j})
    {x : E} (hx : x ∈ K) (hne : x ≠ x₀) :
    ∃ j : Fin m, x ∈ convexHull ℝ ({x₀} ∪ {y ∈ K | l j (y - x₀) = d j}) := by
  obtain ⟨M_bd, hM_bd⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hK.isBounded
  let v : E := x - x₀; have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let R_t : Set ℝ := {t : ℝ | 1 ≤ t ∧ x₀ + t • v ∈ K}
  have hR_closed : IsClosed R_t := isClosed_Ici.inter
    (hK.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  have hR_bdd : BddAbove R_t := ⟨max M_bd 0 / ‖v‖, fun t ht ↦ (le_div_iff₀ hv_pos).mpr (by
    have h1 : ‖t • v‖ ≤ max M_bd 0 :=
      (by simpa [dist_eq_norm] using mem_closedBall.mp (hM_bd ht.2) : ‖t • v‖ ≤ M_bd).trans
        (le_max_left M_bd 0)
    rwa [norm_smul, Real.norm_of_nonneg (zero_le_one.trans ht.1)] at h1)⟩
  let t_max : ℝ := sSup R_t
  have ht_mem : t_max ∈ R_t := hR_closed.csSup_mem ⟨1, le_rfl, by simpa [v] using hx⟩ hR_bdd
  let y : E := x₀ + t_max • v
  obtain ⟨j, hj⟩ : ∃ j : Fin m, l j (y - x₀) = d j := by
    by_contra! hall
    have hlt_all (j : Fin m) : t_max * l j v < d j := by
      have hle : l j (y - x₀) ≤ d j := mem_iInter.mp (hK_eq ▸ ht_mem.2).2 j
      have hne_j := hall j; dsimp [y] at hle hne_j
      rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hle hne_j; exact lt_of_le_of_ne hle hne_j
    let O : Set ℝ := ⋂ j : Fin m, {t' : ℝ | t' * l j v < d j}
    have hO_open : IsOpen O := isOpen_iInter_of_finite
      fun j ↦ isOpen_lt (continuous_id.mul continuous_const) continuous_const
    obtain ⟨δ, hδ, hball_O⟩ := Metric.isOpen_iff.mp hO_open t_max (mem_iInter.mpr hlt_all)
    let t' : ℝ := t_max + δ / 2; have ht'_ge1 : 1 ≤ t' := by dsimp [t']; linarith [ht_mem.1]
    have ht'_O : t' ∈ O := hball_O (by
      rw [mem_ball, Real.dist_eq]; dsimp [t']
      rw [show t_max + δ / 2 - t_max = δ / 2 by ring, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    have ht'_K : x₀ + t' • v ∈ K := hK_eq ▸ ⟨⟨t' • v, smul_mem_solidTangentCone
      (zero_le_one.trans ht'_ge1) (sub_mem_solidTangentCone_of_mem hx), rfl⟩,
      mem_iInter.mpr fun j ↦ by
        rw [mem_ofPred_eq, add_sub_cancel_left, map_smul, smul_eq_mul]
        exact (mem_iInter.mp ht'_O j).le⟩
    have ht'_le := le_csSup hR_bdd ⟨ht'_ge1, ht'_K⟩; dsimp [t'] at ht'_le; linarith
  have ht_pos : 0 < t_max := zero_lt_one.trans_le ht_mem.1
  have hcomb : (1 - t_max⁻¹) • x₀ + t_max⁻¹ • y = x := by
    dsimp [y, v]; calc (1 - t_max⁻¹) • x₀ + t_max⁻¹ • (x₀ + t_max • (x - x₀))
        = x₀ + (t_max⁻¹ * t_max) • (x - x₀) := by module
      _ = x := by rw [inv_mul_cancel₀ ht_pos.ne', one_smul, add_sub_cancel]
  exact ⟨j, hcomb ▸ (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inl rfl))
    (subset_convexHull ℝ _ (Or.inr ⟨ht_mem.2, hj⟩))
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht_mem.1)) (inv_pos.mpr ht_pos).le
    (sub_add_cancel 1 t_max⁻¹)⟩
private lemma interior_convexHull_singleton_union_eq_empty [FiniteDimensional ℝ E] [Nontrivial E]
    {x₀ : E} {S : Set E} (hx₀ : x₀ ∉ S) (hdim : affineDim S ≤ Module.finrank ℝ E - 1)
    (hnot : ¬ (S.Nonempty ∧ affineDim S = Module.finrank ℝ E - 1)) :
    interior (convexHull ℝ ({x₀} ∪ S)) = ∅ := by
  refine interior_eq_empty_of_affineDim_lt ?_
  have hspan_hull : affineSpan ℝ (convexHull ℝ ({x₀} ∪ S)) = affineSpan ℝ ({x₀} ∪ S) :=
    le_antisymm (affineSpan_le.mpr (convexHull_subset_affineSpan _))
      (affineSpan_mono ℝ (subset_convexHull ℝ _))
  rw [affineDim_eq_finrank_direction_affineSpan, hspan_hull,
    ← affineDim_eq_finrank_direction_affineSpan]
  by_cases hneS : S.Nonempty
  · have hlt_dim := lt_of_le_of_ne hdim (not_and.mp hnot hneS); obtain ⟨y₀, hy₀⟩ := hneS
    have hspan_sub : vectorSpan ℝ ({x₀} ∪ S) ≤ vectorSpan ℝ S ⊔ Submodule.span ℝ {x₀ - y₀} := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      dsimp only; rw [SetLike.mem_coe, vsub_eq_sub]
      have hx₀y₀ : x₀ - y₀ ∈ vectorSpan ℝ S ⊔ Submodule.span ℝ {x₀ - y₀} :=
        Submodule.mem_sup_right (Submodule.subset_span (mem_singleton _))
      rcases ha with ha0 | haS <;> rcases hb with hb0 | hbS
      · rw [mem_singleton_iff.mp ha0, mem_singleton_iff.mp hb0, sub_self]; exact zero_mem _
      · rw [mem_singleton_iff.mp ha0, show x₀ - b = (y₀ - b) + (x₀ - y₀) by abel]
        exact add_mem (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hy₀ hbS)) hx₀y₀
      · rw [mem_singleton_iff.mp hb0, show a - x₀ = (a - y₀) - (x₀ - y₀) by abel]
        exact sub_mem (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ haS hy₀)) hx₀y₀
      · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ haS hbS)
    have hle1 := Submodule.finrank_mono hspan_sub
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ S)
      (Submodule.span ℝ ({x₀ - y₀} : Set E))
    have hle2 : Module.finrank ℝ (Submodule.span ℝ ({x₀ - y₀} : Set E)) = 1 :=
      finrank_span_singleton (sub_ne_zero.mpr fun h ↦ hx₀ (h ▸ hy₀))
    rw [affineDim_def] at hlt_dim ⊢; omega
  · simpa [not_nonempty_iff_eq_empty.mp hneS] using (Module.finrank_pos : 0 < Module.finrank ℝ E)
/-- Base decomposition of `K` around `simFixedPoint f`: `K` equals the convex hull of
`{simFixedPoint f} ∪ ⋃ i, B i` for finitely many nonempty compact convex subsets `B i ⊆ frontier K`
disjoint from `{simFixedPoint f}`, of affine dimension `Module.finrank ℝ E - 1`, and having nonempty
`intrinsicFrontier` whenever `2 ≤ Module.finrank ℝ E`. -/
theorem exists_base_convexHull_eq [FiniteDimensional ℝ E] {K L : Set E} {T : Set (Set E)}
    (hT : IsProperTiling K T) (hL : L ∈ T) {f : E ≃ᵈ E} (hf : f '' K = L) :
    ∃ (k : ℕ) (B : Fin k → Set E),
      K = convexHull ℝ ({simFixedPoint f} ∪ ⋃ i, B i) ∧
      ∀ i, B i ⊆ frontier K ∧ simFixedPoint f ∉ B i ∧ Convex ℝ (B i) ∧ IsCompact (B i) ∧
        (B i).Nonempty ∧ affineDim (B i) = Module.finrank ℝ E - 1 ∧
        (2 ≤ Module.finrank ℝ E → (intrinsicFrontier ℝ (B i)).Nonempty) := by
  classical
  have : Nontrivial E := hT.nontrivial; let x₀ : E := simFixedPoint f
  have hK : IsConvexBody K := hT.isTiling.isConvexBody
  have hx₀K : x₀ ∈ K := simFixedPoint_mem_body hT hL hf
  obtain ⟨m, l, d, hl_ne, hd_pos, hle_K, hK_eq⟩ := exists_truncated_solidTangentCone_eq hT hL hf
  let F (j : Fin m) : Set E := {x ∈ K | l j (x - x₀) = d j}
  have hF_conv (j : Fin m) : Convex ℝ (F j) := by
    have heq : F j = K ∩ {x : E | l j x = l j x₀ + d j} := by
      ext x; refine and_congr_right fun _ ↦ ?_
      simp only [mem_ofPred_eq, map_sub]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    exact heq ▸ hK.convex.inter
      ((convex_singleton (l j x₀ + d j)).linear_preimage (l j).toLinearMap)
  have hF_comp (j : Fin m) : IsCompact (F j) := hK.isCompact.inter_right
    (isClosed_eq ((l j).continuous.comp (continuous_id.sub continuous_const)) continuous_const)
  have hx₀_notMem (j : Fin m) : x₀ ∉ F j := by
    rintro ⟨-, h0⟩; rw [sub_self, map_zero] at h0; linarith [hd_pos j]
  have hF_fr (j : Fin m) : F j ⊆ frontier K := by
    rintro x ⟨hxK, hxd⟩; refine ⟨subset_closure hxK, fun hx_int ↦ ?_⟩
    have hx_half : x ∈ interior ((l j).supportingHalfspace (l j x₀ + d j)) := interior_mono
      (fun y hy ↦ ContinuousLinearMap.mem_supportingHalfspace_iff.mpr
        (by have h1 := hle_K j y hy; rw [map_sub] at h1; linarith)) hx_int
    rw [ContinuousLinearMap.interior_supportingHalfspace (hl_ne j) (l j x₀ + d j)] at hx_half
    have hlt : l j x < l j x₀ + d j := hx_half; rw [map_sub] at hxd; linarith
  have hF_dim_le (j : Fin m) : affineDim (F j) ≤ Module.finrank ℝ E - 1 := by
    have hspan_le : vectorSpan ℝ (F j) ≤ LinearMap.ker (l j).toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨u, hu, w, hw, rfl⟩
      dsimp only; rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, ContinuousLinearMap.coe_coe,
        show u - w = (u - x₀) - (w - x₀) by abel, map_sub, hu.2, hw.2, sub_self]
    have hker_lt := Submodule.finrank_lt (s := LinearMap.ker (l j).toLinearMap) fun htop ↦
      hl_ne j (ContinuousLinearMap.coe_inj.mp (LinearMap.ker_eq_top.mp htop))
    have hle := Submodule.finrank_mono hspan_le; rw [affineDim_def]; omega
  let J : Finset (Fin m) :=
    Finset.univ.filter (fun j ↦ (F j).Nonempty ∧ affineDim (F j) = Module.finrank ℝ E - 1)
  let C_good : Set E := convexHull ℝ ({x₀} ∪ ⋃ j ∈ J, F j)
  have hC_good_closed : IsClosed C_good :=
    ((isCompact_singleton.union
      (J.finite_toSet.isCompact_biUnion fun j _ ↦ hF_comp j)).convexHull).isClosed
  have hC_good_sub : C_good ⊆ K := convexHull_min (union_subset (singleton_subset_iff.mpr hx₀K)
    (iUnion₂_subset fun _ _ _ hx ↦ hx.1)) hK.convex
  have hint_sub_good : interior K ⊆ C_good := by
    intro z hz_int; by_contra hz_not
    let Bad : Set E := ⋃ j ∈ Finset.univ \ J, convexHull ℝ ({x₀} ∪ F j)
    have hBad_int : interior Bad = ∅ := interior_biUnion_eq_empty_of_finset (Finset.univ \ J)
      (fun j ↦ convexHull ℝ ({x₀} ∪ F j))
      (fun j _ ↦ ((isCompact_singleton.union (hF_comp j)).convexHull).isClosed)
      (fun j hj ↦ interior_convexHull_singleton_union_eq_empty (hx₀_notMem j) (hF_dim_le j)
        (by simpa [J] using (Finset.mem_sdiff.mp hj).2))
    have hW_not_sub : ¬ (interior K \ C_good) ⊆ Bad := fun hsub ↦ by
      have hW_int := interior_maximal hsub (isOpen_interior.sdiff hC_good_closed)
      rw [hBad_int] at hW_int; exact hW_int ⟨hz_int, hz_not⟩
    obtain ⟨w, ⟨hw_int, hw_not_good⟩, hw_not_bad⟩ := not_subset.mp hW_not_sub
    have hw_ne : w ≠ x₀ := fun hwx₀ ↦ hw_not_good (hwx₀ ▸ subset_convexHull ℝ _ (Or.inl rfl))
    obtain ⟨j, hw_Cj⟩ := ray_hit_truncated_cone hK hK_eq (interior_subset hw_int) hw_ne
    exact if hjJ : j ∈ J then hw_not_good (convexHull_mono
      (union_subset_union_right _ (subset_biUnion_of_mem hjJ)) hw_Cj)
    else hw_not_bad (mem_biUnion (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjJ⟩) hw_Cj)
  have hK_eq_good : K = C_good := Subset.antisymm
    (closure_interior_eq_self_of_body hK ▸ closure_minimal hint_sub_good hC_good_closed) hC_good_sub
  let eJ : Fin J.card ≃ J := J.equivFin.symm; let B (i : Fin J.card) : Set E := F (eJ i).1
  have hUnion_eq : (⋃ i : Fin J.card, B i) = ⋃ j ∈ J, F j := by
    ext x; simp only [B, mem_iUnion]
    exact ⟨fun ⟨i, hx⟩ ↦ ⟨(eJ i).1, (eJ i).2, hx⟩,
      fun ⟨j, hj, hx⟩ ↦ ⟨eJ.symm ⟨j, hj⟩, by simpa using hx⟩⟩
  refine ⟨J.card, B, hUnion_eq ▸ hK_eq_good, fun i ↦ ?_⟩
  have hiJ := (Finset.mem_filter.mp (eJ i).2).2
  refine ⟨hF_fr (eJ i).1, hx₀_notMem (eJ i).1, hF_conv (eJ i).1, hF_comp (eJ i).1, hiJ.1,
    hiJ.2, fun h2 ↦ ?_⟩
  have hnot_sub : ¬ (B i).Subsingleton := fun hsub ↦ by
    have h0 := affineDim_eq_zero_iff_subsingleton.mpr hsub; dsimp [B] at h0; omega
  obtain ⟨p, hp, q, hq, hpq⟩ := not_subsingleton_iff.mp hnot_sub
  obtain ⟨T_ray, -, hmem_fr⟩ :=
    (hF_comp (eJ i).1).exists_lineMap_mem_intrinsicFrontier hp hq hpq.symm
  exact ⟨AffineMap.lineMap p q T_ray, hmem_fr⟩
end BaseDecomposition

/-! ### 5. Moving the fixed point along the tip simplex -/
section TipSimplexDeformation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma convex_setOf_exists_homothety_tiling [FiniteDimensional ℝ E] (K : Set E) :
    Convex ℝ {y : E | ∀ ⦃r : ℝ⦄ (hr0 : 0 < r), r < 1 →
      ∃ T' : Set (Set E), IsProperTiling K T' ∧ homothetyDilation y hr0 '' K ∈ T'} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab r hr0 hr1
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_smul, zero_add, show b = 1 by linarith, one_smul]; exact hy₂ hr0 hr1
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [zero_smul, add_zero, show a = 1 by linarith, one_smul]; exact hy₁ hr0 hr1
  let y : E := a • y₁ + b • y₂; have h1b_pos : 0 < 1 + b := by positivity
  let r₁ : ℝ := 2 * b / (1 + b); have hr₁_pos : 0 < r₁ := div_pos (by positivity) h1b_pos
  have hr₁_lt1 : r₁ < 1 := (div_lt_one h1b_pos).mpr (by linarith)
  have hr₂_pos : (0 : ℝ) < 1 / 2 := by norm_num
  let r₃ : ℝ := r₁ * (1 / 2); have hr₃_pos : 0 < r₃ := mul_pos hr₁_pos hr₂_pos
  have hr₃_lt1 : r₃ < 1 := by dsimp [r₃]; linarith
  let g₁ : E ≃ᵈ E := homothetyDilation y₁ hr₁_pos; let g₂ : E ≃ᵈ E := homothetyDilation y₂ hr₂_pos
  have hg_comp : g₁ * g₂ = homothetyDilation y hr₃_pos := by
    ext z; rw [DilationEquiv.coe_mul, comp_apply, homothetyDilation_apply, homothetyDilation_apply,
      homothetyDilation_apply]
    have hc1 : 1 - r₁ = (1 - r₃) * a := by dsimp [r₁, r₃]; field_simp; linarith
    have hc2 : r₁ * (1 - (1 / 2 : ℝ)) = (1 - r₃) * b := by dsimp [r₁, r₃]; field_simp; ring
    calc y₁ + r₁ • (y₂ + (1 / 2 : ℝ) • (z - y₂) - y₁)
        = (1 - r₁) • y₁ + (r₁ * (1 - (1 / 2 : ℝ))) • y₂ + r₃ • z := by dsimp [r₃]; module
      _ = ((1 - r₃) * a) • y₁ + ((1 - r₃) * b) • y₂ + r₃ • z := by rw [hc1, hc2]
      _ = y + r₃ • (z - y) := by dsimp [y]; module
  obtain ⟨T₁, hT₁, hL₁⟩ := hy₁ hr₁_pos hr₁_lt1
  obtain ⟨T₂, hT₂, hL₂⟩ := hy₂ hr₂_pos (by norm_num)
  have hT₃ : IsProperTiling K ((T₁ \ {g₁ '' K}) ∪ ((Set.image g₁) '' T₂)) :=
    IsProperTiling.sdiff_singleton_union_image hT₁.isTiling hL₁ hT₂ rfl
  have hL₃_mem : homothetyDilation y hr₃_pos '' K ∈ (T₁ \ {g₁ '' K}) ∪ ((Set.image g₁) '' T₂) := by
    rw [← hg_comp, DilationEquiv.coe_mul, image_comp]; exact Or.inr ⟨g₂ '' K, hL₂, rfl⟩
  have hT_out := exists_isProperTiling_homothetyDilation_of_ratio hT₃ hL₃_mem
    (f := homothetyDilation y hr₃_pos) rfl hr0 hr1
  rwa [simFixedPoint_homothetyDilation y hr₃_pos hr₃_lt1.ne] at hT_out
/-- Given a family of proper tilings `T i` of `K` with similar tiles `L i = f i '' K`, for every
point `x₀ ∈ tipSimplex f` and every contraction ratio `r ∈ (0, 1)` there exists a proper tiling `T'`
of `K` containing `homothetyDilation x₀ hr0 '' K`. -/
theorem exists_isProperTiling_homothety_of_mem_tipSimplex [FiniteDimensional ℝ E] {ι : Type*}
    {K : Set E} {T : ι → Set (Set E)} {L : ι → Set E} {f : ι → (E ≃ᵈ E)}
    (hT : ∀ i, IsProperTiling K (T i)) (hL : ∀ i, L i ∈ T i) (hf : ∀ i, f i '' K = L i)
    {x₀ : E} (hx₀ : x₀ ∈ tipSimplex f) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ T' : Set (Set E), IsProperTiling K T' ∧ homothetyDilation x₀ hr0 '' K ∈ T' := by
  let S : Set E := {y : E | ∀ ⦃s : ℝ⦄ (hs0 : 0 < s), s < 1 →
    ∃ T' : Set (Set E), IsProperTiling K T' ∧ homothetyDilation y hs0 '' K ∈ T'}
  have hrange : Set.range (fun i ↦ simFixedPoint (f i)) ⊆ S := fun _ ⟨i, h⟩ s hs0 hs1 ↦
    h ▸ exists_isProperTiling_homothetyDilation_of_ratio (hT i) (hL i) (hf i) hs0 hs1
  exact (tipSimplex_def f ▸ convexHull_min hrange (convex_setOf_exists_homothety_tiling K)) hx₀
    hr0 hr1
/-- Given a family of proper tilings `T i` of `K` with similar tiles `L i = f i '' K`, for every
point `x₀ ∈ tipSimplex f` there exists a proper tiling `T'` of `K` containing a positively
homothetic tile `L' = g '' K` via a homothety `g` (`simOrthogonal g = 1`) whose similarity fixed
point `simFixedPoint g` equals `x₀`. -/
theorem exists_isProperTiling_simFixedPoint_eq_of_mem_tipSimplex [FiniteDimensional ℝ E]
    {ι : Type*} {K : Set E} {T : ι → Set (Set E)} {L : ι → Set E} {f : ι → (E ≃ᵈ E)}
    (hT : ∀ i, IsProperTiling K (T i)) (hL : ∀ i, L i ∈ T i) (hf : ∀ i, f i '' K = L i)
    {x₀ : E} (hx₀ : x₀ ∈ tipSimplex f) :
    ∃ (T' : Set (Set E)) (L' : Set E) (g : E ≃ᵈ E),
      IsProperTiling K T' ∧ L' ∈ T' ∧ g '' K = L' ∧ simOrthogonal g = 1 ∧
        IsHomotheticSet K L' ∧ simFixedPoint g = x₀ := by
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨T', hT', hmem'⟩ :=
    exists_isProperTiling_homothety_of_mem_tipSimplex hT hL hf hx₀ hr0 (by norm_num)
  have : Nontrivial E := hT'.nontrivial
  exact ⟨T', _, homothetyDilation x₀ hr0, hT', hmem', rfl,
    simOrthogonal_homothetyDilation x₀ hr0,
    isHomotheticSet_image_homothetyDilation K x₀ hr0,
    simFixedPoint_homothetyDilation x₀ hr0 (by norm_num)⟩
end TipSimplexDeformation
end Papers.arxiv_1011_4651
