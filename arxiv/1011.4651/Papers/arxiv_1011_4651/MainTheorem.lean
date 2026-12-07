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

public import Papers.arxiv_1011_4651.AdaptingTiling

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Polytope Characterization via Tilings with Similar Pieces

Main polytope characterization theorem, planar and three-dimensional corollaries, hyperplane-section
polytopality, and concrete intended-domain witnesses for Karim Adiprasito, *Characterization of
polytopes via tilings with similar pieces* (`arXiv:1011.4651v4`).

## Main declarations

- `Papers.«arxiv-1011.4651».isPolytope_of_isCompact_of_affineDim_le_one`,
  `Papers.«arxiv-1011.4651».isPolytope_of_isConvexBody_of_finrank_le_one`,
  `Papers.«arxiv-1011.4651».isPolytope_of_isProperTiling_of_finrank_eq_two`: one-dimensional
  compact convex sets and Laczkovich's planar proper-tiling characterization of polygons.
- `Papers.«arxiv-1011.4651».affineIndependent_simFixedPoint_iff_affineDim_tipSimplex`,
  `Papers.«arxiv-1011.4651».isPolytope_of_affineDim_tipSimplex_ge`,
  `Papers.«arxiv-1011.4651».isPolytope_of_isProperTiling_tipSimplex`,
  `Papers.«arxiv-1011.4651».isPolytope_of_isProperTiling_affineDim_tipSimplex`: equivalence between
  affine independence of the $n - 1$ fixed points and $(n - 2)$-dimensionality of the tip simplex,
  and the main polytope characterization in arbitrary finite dimension.
- `Papers.«arxiv-1011.4651».isPolytope_of_single_isProperTiling_tipSimplex`,
  `Papers.«arxiv-1011.4651».isPolytope_of_isProperTiling_ncard_similar_of_finrank_le_three`,
  `Papers.«arxiv-1011.4651».isPolytope_of_two_similarities_ne_simFixedPoint_of_finrank_eq_three`:
  single-tiling corollary, solution of Zamfirescu's three-dimensional two-similar-tile problem, and
  the three-dimensional single-tile two-similarity corollary.
- `Papers.«arxiv-1011.4651».IsPolytope.affineSubspace_inter`,
  `Papers.«arxiv-1011.4651».isPolytope_affineSubspace_inter_of_isProperTiling_tipSimplex`,
  `Papers.«arxiv-1011.4651».finite_hyperplanes_not_isPolytope_inter_of_tipSimplex`: polytopality of
  affine slices and hyperplane-section polytopality through relative interior points of the tip
  simplex.
- `Papers.«arxiv-1011.4651».exists_simplex_isProperTiling_tipSimplex`,
  `Papers.«arxiv-1011.4651».exists_box_three_two_similarities_ne_simFixedPoint`,
  `Papers.«arxiv-1011.4651».exists_fin_one_isProperTiling_intrinsicFrontier_empty`: intended-domain
  full-dimensional simplex and cube tiling witnesses for dimensions $n \ge 2$ and $n = 3$, and the
  one-dimensional base-boundary benchmark.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1011.4651v4`):
- Lines 77, 154: `isPolytope_of_isCompact_of_affineDim_le_one`,
  `isPolytope_of_isConvexBody_of_finrank_le_one`, `isPolytope_of_isProperTiling_of_finrank_eq_two`.
- Theorem 1 (`main.tex`, lines 82–89): `affineIndependent_simFixedPoint_iff_affineDim_tipSimplex`,
  `isPolytope_of_affineDim_tipSimplex_ge`, `isPolytope_of_isProperTiling_tipSimplex`,
  `isPolytope_of_isProperTiling_affineDim_tipSimplex`.
- Corollary 2 (`main.tex`, lines 91–94): `isPolytope_of_single_isProperTiling_tipSimplex`.
- Corollary 3 (`main.tex`, lines 79–80, 95–97):
  `isPolytope_of_isProperTiling_ncard_similar_of_finrank_le_three`.
- Corollary 4 (`main.tex`, lines 99–104):
  `isPolytope_of_two_similarities_ne_simFixedPoint_of_finrank_eq_three`.
- Proposition 8 (`main.tex`, lines 156–169): `IsPolytope.affineSubspace_inter`,
  `isPolytope_affineSubspace_inter_of_isProperTiling_tipSimplex`,
  `finite_hyperplanes_not_isPolytope_inter_of_tipSimplex`.
- Lemma 6 (`main.tex`, line 142, one-dimensional base-boundary benchmark):
  `exists_fin_one_isProperTiling_intrinsicFrontier_empty`.

## Formalization notes

See `Papers/arxiv-1011.4651/README.md` (`## Formalization Notes`) and `exists_base_convexHull_eq`
(`Papers.«arxiv-1011.4651».AdaptingTiling`): in dimension $n = 1$, a $0$-dimensional base set is a
singleton with empty `intrinsicFrontier`, witnessed on genuine one-dimensional tiling data by
`exists_fin_one_isProperTiling_intrinsicFrontier_empty`.
-/

@[expose] public section

open Convex Filter Function Metric Set
open scoped NNReal Pointwise Topology

namespace Papers.arxiv_1011_4651

/-! ### 1. One-dimensional compact convex sets and Laczkovich's planar theorem -/

section LowDimension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every compact convex subset `K` of a finite-dimensional real normed space with
`affineDim K ≤ 1` is a convex polytope (empty, a singleton, or a closed line segment). -/
theorem isPolytope_of_isCompact_of_affineDim_le_one {K : Set E} (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (hdim : affineDim K ≤ 1) : IsPolytope K := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp⟩
  by_cases hsub : K.Subsingleton
  · obtain ⟨x₀, hx₀⟩ := hne
    refine ⟨{x₀}, ?_⟩
    rw [Finset.coe_singleton, convexHull_singleton]
    exact Subset.antisymm (singleton_subset_iff.mpr hx₀)
      (fun x hx ↦ mem_singleton_iff.mpr (hsub hx hx₀))
  obtain ⟨p, hp, q, hq, hpq⟩ := not_subsingleton_iff.mp hsub
  let v : E := q - p
  have hv : v ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hfin_span : Module.finrank ℝ (Submodule.span ℝ ({v} : Set E)) = 1 :=
    finrank_span_singleton hv
  have hpos_vs : 0 < Module.finrank ℝ (vectorSpan ℝ K) := by
    rw [← affineDim_def]
    exact Nat.pos_of_ne_zero fun h0 ↦ hsub (affineDim_eq_zero_iff_subsingleton.mp h0)
  have hle_vs : Module.finrank ℝ (vectorSpan ℝ K) ≤ 1 := by rwa [← affineDim_def]
  have hspan_eq : Submodule.span ℝ ({v} : Set E) = vectorSpan ℝ K :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hq hp))) (by omega)
  let g : ℝ → E := fun t ↦ p + t • v
  have hg_emb : Topology.IsClosedEmbedding g := by
    have hg_eq : g = (· + p) ∘ fun t : ℝ ↦ t • v := by ext t; simp [g, add_comm]
    rw [hg_eq]
    exact (Homeomorph.addRight p).isClosedEmbedding.comp (isClosedEmbedding_smul_left hv)
  let I : Set ℝ := g ⁻¹' K
  have hI_comp : IsCompact I := hg_emb.isCompact_preimage hcomp
  have h0I : (0 : ℝ) ∈ I := by simpa [I, g] using hp
  have hI_ne : I.Nonempty := ⟨0, h0I⟩
  let a : ℝ := sInf I
  let b : ℝ := sSup I
  have haI : a ∈ I := hI_comp.isClosed.csInf_mem hI_ne hI_comp.bddBelow
  have hbI : b ∈ I := hI_comp.isClosed.csSup_mem hI_ne hI_comp.bddAbove
  refine ⟨{g a, g b}, Subset.antisymm ?_ (fun x hx ↦ ?_)⟩
  · refine convexHull_min ?_ hconv
    rintro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption
  · have hxv : x - p ∈ Submodule.span ℝ ({v} : Set E) := hspan_eq ▸ vsub_mem_vectorSpan ℝ hx hp
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hxv
    have hgt : g t = x := by dsimp [g]; rw [ht, add_sub_cancel]
    have htI : t ∈ I := by change g t ∈ K; rwa [hgt]
    have hat : a ≤ t := csInf_le hI_comp.bddBelow htI
    have htb : t ≤ b := le_csSup hI_comp.bddAbove htI
    have ha_mem : g a ∈ convexHull ℝ (({g a, g b} : Finset E) : Set E) :=
      subset_convexHull ℝ _ (by simp)
    have hb_mem : g b ∈ convexHull ℝ (({g a, g b} : Finset E) : Set E) :=
      subset_convexHull ℝ _ (by simp)
    rcases eq_or_lt_of_le (hat.trans htb) with hab_eq | hab_lt
    · have hta : t = a := le_antisymm (htb.trans_eq hab_eq.symm) hat
      rwa [← hgt, hta]
    · let θ : ℝ := (t - a) / (b - a)
      have hba_pos : 0 < b - a := sub_pos.mpr hab_lt
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hat) hba_pos.le
      have h1θ : 0 ≤ 1 - θ := by rw [sub_nonneg, div_le_one hba_pos]; linarith
      have hcomb : (1 - θ) • g a + θ • g b = x := by
        rw [← hgt]; dsimp [g]
        have hlin : (1 - θ) * a + θ * b = t := by dsimp [θ]; field_simp [hba_pos.ne']; ring
        calc (1 - θ) • (p + a • v) + θ • (p + b • v)
            = ((1 - θ) + θ) • p + ((1 - θ) * a + θ * b) • v := by module
          _ = p + t • v := by rw [sub_add_cancel, one_smul, hlin]
      exact hcomb ▸ (convex_convexHull ℝ _) ha_mem hb_mem h1θ hθ0 (sub_add_cancel 1 θ)

/-- Every full-dimensional convex body in a finite-dimensional real normed space of dimension at
most `1` is a convex polytope. -/
theorem isPolytope_of_isConvexBody_of_finrank_le_one {K : Set E} (hK : IsConvexBody K)
    (hdim : Module.finrank ℝ E ≤ 1) : IsPolytope K :=
  isPolytope_of_isCompact_of_affineDim_le_one hK.convex hK.isCompact
    ((Submodule.finrank_le (vectorSpan ℝ K)).trans hdim)

/-- **Laczkovich's planar tiling characterization**: if `K` is a convex body in a `2`-dimensional
real normed space admitting a proper tiling `T` with at least one tile `L ∈ T` similar to `K`, then
`K` is a convex polygon (`IsPolytope K`). -/
theorem isPolytope_of_isProperTiling_of_finrank_eq_two {K L : Set E} {T : Set (Set E)}
    (hdim : Module.finrank ℝ E = 2) (hT : IsProperTiling K T) (hL : L ∈ T)
    (hsim : IsSimilarSet K L) : IsPolytope K := by
  classical
  obtain ⟨f, hf⟩ := hsim
  obtain ⟨k, B, hK_eq, hB⟩ := exists_base_convexHull_eq hT hL hf
  have hB_poly (i : Fin k) : IsPolytope (B i) :=
    isPolytope_of_isCompact_of_affineDim_le_one (hB i).2.2.1 (hB i).2.2.2.1
      (by rw [(hB i).2.2.2.2.2.1, hdim])
  choose S hS using hB_poly
  let V : Finset E := insert (simFixedPoint f) (Finset.univ.biUnion S)
  refine ⟨V, ?_⟩
  have hset_eq : (V : Set E) = {simFixedPoint f} ∪ ⋃ i : Fin k, (S i : Set E) := by
    ext x; simp [V, mem_iUnion]
  rw [hK_eq, hset_eq]
  refine Subset.antisymm
    (convexHull_min (union_subset
      (fun x hx ↦ subset_convexHull ℝ ({simFixedPoint f} ∪ ⋃ i : Fin k, B i) (Or.inl hx))
      (iUnion_subset fun i x hx ↦ subset_convexHull ℝ ({simFixedPoint f} ∪ ⋃ i : Fin k, B i)
        (Or.inr (mem_iUnion.mpr ⟨i, hS i ▸ subset_convexHull ℝ (S i : Set E) hx⟩))))
      (convex_convexHull ℝ _))
    (convexHull_min (union_subset
      (fun x hx ↦ subset_convexHull ℝ ({simFixedPoint f} ∪ ⋃ i : Fin k, (S i : Set E))
        (Or.inl hx))
      (iUnion_subset fun i x hx ↦ ?_)) (convex_convexHull ℝ _))
  rw [← hS i] at hx
  exact convexHull_mono (fun y hy ↦ Or.inr (mem_iUnion.mpr ⟨i, hy⟩)) hx

end LowDimension

/-! ### 2. Closed convex cones in dimension at most two and tangent-cone polyhedrality -/

section ConeDimLeTwo

private lemma closed_convex_cone_eq_univ_of_neg_mem {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {D : Set U} (hconv : Convex ℝ D)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ D, c • u ∈ D) {p₀ : U} (hp₀ : p₀ ∈ interior D)
    (hneg : -p₀ ∈ D) : D = Set.univ := by
  have hadd : ∀ u ∈ D, ∀ v ∈ D, u + v ∈ D := fun u hu v hv ↦ by
    simpa [smul_add, smul_smul] using hcone 2 (by norm_num) _
      (hconv hu hv (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  refine eq_univ_of_forall fun u ↦ ?_
  let s : ℝ := δ / (2 * (‖u‖ + 1))
  have hs : 0 < s := div_pos hδ (by positivity)
  have hmem_ball : p₀ + s • u ∈ Metric.ball p₀ δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    calc s * ‖u‖ ≤ (δ / (2 * (‖u‖ + 1))) * (‖u‖ + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hs.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have hsu : s • u ∈ D := by
    simpa [add_neg_cancel_comm] using hadd _ (interior_subset (hball hmem_ball)) (-p₀) hneg
  simpa [inv_smul_smul₀ hs.ne'] using hcone s⁻¹ (inv_pos.mpr hs).le _ hsu

private lemma closed_convex_cone_fin_two_halfspaces {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hcl : IsClosed D) (hconv : Convex ℝ D)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ D, c • u ∈ D) {q₀ : EuclideanSpace ℝ (Fin 2)}
    (hq₀ : q₀ ∈ interior D) (hneg : -q₀ ∉ D) :
    ∃ φ₁ φ₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)),
      D = {u | φ₁ u ≤ 0} ∩ {u | φ₂ u ≤ 0} := by
  have hq₀_mem : q₀ ∈ D := interior_subset hq₀
  have h0D : (0 : EuclideanSpace ℝ (Fin 2)) ∈ D := by simpa using hcone 0 le_rfl q₀ hq₀_mem
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hneg (by simpa [h0] using h0D)
  have hadd : ∀ u ∈ D, ∀ v ∈ D, u + v ∈ D := fun u hu v hv ↦ by
    simpa [smul_add, smul_smul] using hcone 2 (by norm_num) _
      (hconv hu hv (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num))
  let x : ℝ := q₀ 0; let y : ℝ := q₀ 1; let N : ℝ := x ^ 2 + y ^ 2
  have hN_pos : 0 < N := by
    by_contra hle; push Not at hle
    have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact hq₀_ne (PiLp.ext fun i ↦ by fin_cases i <;> assumption)
  let q₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-y, x]
  have hq₁0 : q₁ 0 = -y := rfl; have hq₁1 : q₁ 1 = x := rfl
  let coordA : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    N⁻¹ • (x • EuclideanSpace.proj 0 + y • EuclideanSpace.proj 1)
  let coordB : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    N⁻¹ • ((-y) • EuclideanSpace.proj 0 + x • EuclideanSpace.proj 1)
  have hcoordA (u : EuclideanSpace ℝ (Fin 2)) : coordA u = (x * u 0 + y * u 1) / N := by
    change N⁻¹ * (x * u 0 + y * u 1) = (x * u 0 + y * u 1) / N
    rw [div_eq_inv_mul]
  have hcoordB (u : EuclideanSpace ℝ (Fin 2)) : coordB u = (-y * u 0 + x * u 1) / N := by
    change N⁻¹ * (-y * u 0 + x * u 1) = (-y * u 0 + x * u 1) / N
    rw [div_eq_inv_mul]
  have hdecomp (u : EuclideanSpace ℝ (Fin 2)) : u = coordA u • q₀ + coordB u • q₁ := by
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcoordA, hcoordB]
      change u 0 = (x * u 0 + y * u 1) / N * x + (-y * u 0 + x * u 1) / N * (-y)
      have hN_def : N = x ^ 2 + y ^ 2 := rfl
      field_simp [hN_pos.ne']; rw [hN_def]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcoordA, hcoordB]
      change u 1 = (x * u 0 + y * u 1) / N * y + (-y * u 0 + x * u 1) / N * x
      have hN_def : N = x ^ 2 + y ^ 2 := rfl
      field_simp [hN_pos.ne']; rw [hN_def]; ring
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q₀ hq₀
  have hray_bdd (w : EuclideanSpace ℝ (Fin 2)) :
      let I : Set ℝ := {t : ℝ | t • q₀ + w ∈ D}
      I.Nonempty ∧ IsClosed I ∧ (∀ t ∈ I, ∀ t', t ≤ t' → t' ∈ I) ∧ BddBelow I := by
    intro I
    have hne : I.Nonempty := by
      let s : ℝ := δ / (2 * (‖w‖ + 1))
      have hs : 0 < s := div_pos hδ (by positivity)
      have hmem : q₀ + s • w ∈ D := interior_subset (hball (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
        calc s * ‖w‖ ≤ (δ / (2 * (‖w‖ + 1))) * (‖w‖ + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hs.le
          _ = δ / 2 := by field_simp
          _ < δ := half_lt_self hδ))
      refine ⟨s⁻¹, ?_⟩
      simpa [I, smul_add, inv_smul_smul₀ hs.ne'] using hcone s⁻¹ (inv_pos.mpr hs).le _ hmem
    have hclI : IsClosed I :=
      hcl.preimage ((continuous_id.smul continuous_const).add continuous_const)
    have hup : ∀ t ∈ I, ∀ t', t ≤ t' → t' ∈ I := fun t ht t' htt' ↦ by
      change t' • q₀ + w ∈ D
      rw [show t' • q₀ + w = (t • q₀ + w) + (t' - t) • q₀ by module]
      exact hadd _ ht _ (hcone (t' - t) (sub_nonneg.mpr htt') q₀ hq₀_mem)
    have hbdd : BddBelow I := by
      by_contra hnot; rw [not_bddBelow_iff] at hnot
      have hseq (n : ℕ) : -q₀ + ((n : ℝ) + 1)⁻¹ • w ∈ D := by
        obtain ⟨t, htI, ht_lt⟩ := hnot (-((n : ℝ) + 1))
        have hn_mem : (-((n : ℝ) + 1)) ∈ I := hup t htI (-((n : ℝ) + 1)) ht_lt.le
        have hn_pos : 0 < (n : ℝ) + 1 := by positivity
        have hscaled := hcone ((n : ℝ) + 1)⁻¹ (inv_pos.mpr hn_pos).le _ hn_mem
        have heq_sc : ((n : ℝ) + 1)⁻¹ • ((-((n : ℝ) + 1)) • q₀ + w) =
            -q₀ + ((n : ℝ) + 1)⁻¹ • w := by
          rw [smul_add, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
        exact heq_sc ▸ hscaled
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have htend : Tendsto (fun n : ℕ ↦ -q₀ + ((n : ℝ) + 1)⁻¹ • w) atTop (𝓝 (-q₀)) := by
        simpa using tendsto_const_nhds.add (hinv.smul_const w)
      exact hneg (hcl.mem_of_tendsto htend (Eventually.of_forall hseq))
    exact ⟨hne, hclI, hup, hbdd⟩
  obtain ⟨hne_p, hcl_p, hup_p, hbdd_p⟩ := hray_bdd q₁
  obtain ⟨hne_m, hcl_m, hup_m, hbdd_m⟩ := hray_bdd (-q₁)
  let t_p : ℝ := sInf {t : ℝ | t • q₀ + q₁ ∈ D}
  let t_m : ℝ := sInf {t : ℝ | t • q₀ + (-q₁) ∈ D}
  have htp_mem : t_p • q₀ + q₁ ∈ D := hcl_p.csInf_mem hne_p hbdd_p
  have htm_mem : t_m • q₀ + (-q₁) ∈ D := hcl_m.csInf_mem hne_m hbdd_m
  have hsum_nonneg : 0 ≤ t_p + t_m := by
    by_contra hlt; push Not at hlt
    have hsum_D : (t_p + t_m) • q₀ ∈ D := by
      simpa [add_smul, add_assoc] using hadd _ htp_mem _ htm_mem
    have hpos : 0 < -(t_p + t_m) := neg_pos.mpr hlt
    have hneg_mem := hcone (-(t_p + t_m))⁻¹ (inv_pos.mpr hpos).le _ hsum_D
    have hsimp : (-(t_p + t_m))⁻¹ • ((t_p + t_m) • q₀) = -q₀ := by
      rw [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hlt.ne, neg_one_smul]
    exact hneg (hsimp ▸ hneg_mem)
  let φ₁ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := t_p • coordB - coordA
  let φ₂ : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := (-t_m) • coordB - coordA
  refine ⟨φ₁, φ₂, Subset.antisymm (fun u hu ↦ ?_) (fun u ⟨hu1, hu2⟩ ↦ ?_)⟩
  · let a : ℝ := coordA u; let b : ℝ := coordB u
    have hu_eq : a • q₀ + b • q₁ ∈ D := hdecomp u ▸ hu
    change t_p * b - a ≤ 0 ∧ (-t_m) * b - a ≤ 0
    rcases lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
    · have hnb : 0 < -b := neg_pos.mpr hb_neg
      have hm : (a / (-b)) • q₀ + (-q₁) ∈ D := by
        have hsc := hcone (-b)⁻¹ (inv_pos.mpr hnb).le _ hu_eq
        have h1 : (-b)⁻¹ • (a • q₀ + b • q₁) = (a / (-b)) • q₀ + (-q₁) := by
          rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul,
            show (-b)⁻¹ * b = -1 by rw [inv_neg, neg_mul, inv_mul_cancel₀ hb_neg.ne],
            neg_one_smul]
        exact h1 ▸ hsc
      have hle : t_m ≤ a / (-b) := csInf_le hbdd_m hm
      have h2 : (-t_m) * b ≤ a := by
        have hmul := mul_le_mul_of_nonneg_right hle hnb.le
        rw [div_mul_cancel₀ _ hnb.ne'] at hmul; linarith
      exact ⟨by nlinarith, by linarith⟩
    · rw [hb_zero, zero_smul, add_zero] at hu_eq
      have ha_nn : 0 ≤ a := by
        by_contra ha_lt; push Not at ha_lt
        have hna : 0 < -a := neg_pos.mpr ha_lt
        have hsc := hcone (-a)⁻¹ (inv_pos.mpr hna).le _ hu_eq
        have h1 : (-a)⁻¹ • (a • q₀) = -q₀ := by
          rw [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ ha_lt.ne, neg_one_smul]
        exact hneg (h1 ▸ hsc)
      simp [hb_zero, ha_nn]
    · have hp : (a / b) • q₀ + q₁ ∈ D := by
        have hsc := hcone b⁻¹ (inv_pos.mpr hb_pos).le _ hu_eq
        simpa [smul_add, smul_smul, div_eq_inv_mul, inv_mul_cancel₀ hb_pos.ne'] using hsc
      have h1 : t_p * b ≤ a := (le_div_iff₀ hb_pos).mp (csInf_le hbdd_p hp)
      exact ⟨by linarith, by nlinarith⟩
  · let a : ℝ := coordA u; let b : ℝ := coordB u
    have h1 : t_p * b - a ≤ 0 := hu1; have h2 : (-t_m) * b - a ≤ 0 := hu2
    rw [hdecomp u]; change a • q₀ + b • q₁ ∈ D
    rcases lt_trichotomy b 0 with hb_neg | hb_zero | hb_pos
    · have hnb : 0 < -b := neg_pos.mpr hb_neg
      have hm : (a / (-b)) • q₀ + (-q₁) ∈ D :=
        hup_m t_m htm_mem (a / (-b)) ((le_div_iff₀ hnb).mpr (by linarith))
      have hsc := hcone (-b) hnb.le _ hm
      have heq : (-b) • ((a / (-b)) • q₀ + (-q₁)) = a • q₀ + b • q₁ := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hnb.ne', smul_neg, neg_smul, neg_neg]
      exact heq ▸ hsc
    · rw [hb_zero, zero_smul, add_zero]
      exact hcone a (by simp [hb_zero] at h1; linarith) q₀ hq₀_mem
    · have hp : (a / b) • q₀ + q₁ ∈ D :=
        hup_p t_p htp_mem (a / b) ((le_div_iff₀ hb_pos).mpr (by linarith))
      simpa [smul_add, smul_smul, mul_div_cancel₀ _ hb_pos.ne'] using hcone b hb_pos.le _ hp

private lemma closed_convex_cone_eq_inter_halfspaces_of_finrank_le_two {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] {D : Set U}
    (hdim : Module.finrank ℝ U ≤ 2) (hcl : IsClosed D) (hconv : Convex ℝ D)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ D, c • u ∈ D) (hint : (interior D).Nonempty) :
    ∃ (r : ℕ) (φ : Fin r → StrongDual ℝ U), D = ⋂ a : Fin r, {u : U | φ a u ≤ 0} := by
  obtain ⟨p₀, hp₀⟩ := hint
  by_cases hneg : -p₀ ∈ D
  · refine ⟨0, Fin.elim0, ?_⟩
    rw [closed_convex_cone_eq_univ_of_neg_mem hconv hcone hp₀ hneg]; simp
  have hp₀_mem : p₀ ∈ D := interior_subset hp₀
  have h0D : (0 : U) ∈ D := by simpa using hcone 0 le_rfl p₀ hp₀_mem
  have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ hneg (by simpa [h0] using h0D)
  have hpos_dim : 1 ≤ Module.finrank ℝ U := by
    have : Nontrivial U := ⟨⟨p₀, 0, hp₀_ne⟩⟩
    exact Module.finrank_pos
  interval_cases hfin : Module.finrank ℝ U
  · let e : U ≃L[ℝ] ℝ :=
      (LinearEquiv.ofFinrankEq U ℝ (by simp [hfin])).toContinuousLinearEquiv
    have hep₀ : e p₀ ≠ 0 := fun h0 ↦ hp₀_ne (e.injective (by simpa using h0))
    have hu_eq (u : U) : u = (e u / e p₀) • p₀ := e.injective (by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hep₀])
    let φ₀ : StrongDual ℝ U := (-(e p₀)⁻¹) • e.toContinuousLinearMap
    refine ⟨1, fun _ ↦ φ₀, Subset.antisymm (fun u hu ↦ mem_iInter.mpr fun _ ↦ ?_) fun u hu ↦ ?_⟩
    · let r : ℝ := e u / e p₀
      have hnn : 0 ≤ r := by
        by_contra hlt; push Not at hlt
        have hpos : 0 < -r := neg_pos.mpr hlt
        have hsc := hcone (-r)⁻¹ (inv_pos.mpr hpos).le u hu
        have heq : (-r)⁻¹ • u = -p₀ := calc
          (-r)⁻¹ • u = (-r)⁻¹ • (r • p₀) := by rw [← hu_eq u]
          _ = -p₀ := by rw [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hlt.ne, neg_one_smul]
        exact hneg (heq ▸ hsc)
      change (-(e p₀)⁻¹) * e u ≤ 0
      change 0 ≤ e u / e p₀ at hnn
      rw [div_eq_mul_inv, mul_comm] at hnn; linarith
    · have hle : (-(e p₀)⁻¹) * e u ≤ 0 := mem_iInter.mp hu 0
      rw [hu_eq u]
      exact hcone (e u / e p₀) (by rw [div_eq_mul_inv, mul_comm]; linarith) p₀ hp₀_mem
  · let e : U ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := (LinearEquiv.ofFinrankEq U
      (EuclideanSpace ℝ (Fin 2)) (by rw [hfin, finrank_euclideanSpace_fin])).toContinuousLinearEquiv
    let D' : Set (EuclideanSpace ℝ (Fin 2)) := e '' D
    have hcl' : IsClosed D' := e.toHomeomorph.isClosed_image.mpr hcl
    have hconv' : Convex ℝ D' := hconv.linear_image e.toLinearMap
    have hcone' : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ D', c • v ∈ D' := by
      rintro c hc _ ⟨u, hu, rfl⟩; exact ⟨c • u, hcone c hc u hu, map_smul e c u⟩
    have hq₀' : e p₀ ∈ interior D' := e.toHomeomorph.image_interior D ▸ mem_image_of_mem e hp₀
    have hneg' : -(e p₀) ∉ D' := by
      rintro ⟨u, hu, hu_eq⟩; rw [← map_neg] at hu_eq; exact hneg (e.injective hu_eq ▸ hu)
    obtain ⟨ψ₁, ψ₂, hD'_eq⟩ := closed_convex_cone_fin_two_halfspaces hcl' hconv' hcone' hq₀' hneg'
    let φ : Fin 2 → StrongDual ℝ U := ![ψ₁.comp e.toContinuousLinearMap,
      ψ₂.comp e.toContinuousLinearMap]
    refine ⟨2, φ, ?_⟩
    ext u
    rw [e.injective.mem_set_image.symm, show e '' D = D' from rfl, hD'_eq, mem_inter_iff,
      mem_iInter, Fin.forall_fin_two]
    rfl

end ConeDimLeTwo

/-! ### 3. Main polytope characterization and corollaries -/

section TipSimplexGeneral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma direction_subset_solidTangentCone_of_mem_intrinsicInterior {K S : Set E}
    (hSK : S ⊆ K) {x₀ : E} (hx₀ : x₀ ∈ intrinsicInterior ℝ S)
    {w : E} (hw : w ∈ (affineSpan ℝ S).direction) : w ∈ solidTangentCone K x₀ := by
  obtain ⟨ε, hεS, hε_pos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx₀ hw).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact subset_closure ⟨ε, hε_pos, hSK hεS⟩

private lemma affineIndependent_pair_of_ne {x₀ x₁ : E} (hne : x₀ ≠ x₁) :
    AffineIndependent ℝ ![x₀, x₁] := by
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ _ (Fintype.card_fin 2)]
  have hrange : Set.range ![x₀, x₁] = {x₀, x₁} := by
    ext z; simp only [mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mem_insert_iff, mem_singleton_iff, eq_comm]
  have hspan : vectorSpan ℝ {x₀, x₁} = Submodule.span ℝ ({x₁ - x₀} : Set E) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (singleton_subset_iff.mpr
      (vsub_mem_vectorSpan ℝ (by simp) (by simp))))
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    dsimp only
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · simp
    · rw [vsub_eq_sub, show x₀ - x₁ = -(x₁ - x₀) by abel]
      exact Submodule.neg_mem _ (Submodule.subset_span (mem_singleton _))
    · exact Submodule.subset_span (mem_singleton _)
    · simp
  rw [hrange, hspan, finrank_span_singleton (sub_ne_zero.mpr hne.symm)]

/-- For `2 ≤ Module.finrank ℝ E` and a family `f : Fin (Module.finrank ℝ E - 1) → (E ≃ᵈ E)`, the
fixed points `simFixedPoint (f i)` are affinely independent if and only if `tipSimplex f` has affine
dimension `Module.finrank ℝ E - 2`. -/
theorem affineIndependent_simFixedPoint_iff_affineDim_tipSimplex
    (hdim : 2 ≤ Module.finrank ℝ E) (f : Fin (Module.finrank ℝ E - 1) → (E ≃ᵈ E)) :
    AffineIndependent ℝ (fun i ↦ simFixedPoint (f i)) ↔
      affineDim (tipSimplex f) = Module.finrank ℝ E - 2 := by
  rw [affineDim_eq_finrank_direction_affineSpan, tipSimplex_def, affineSpan_convexHull,
    direction_affineSpan]
  exact affineIndependent_iff_finrank_vectorSpan_eq ℝ (fun i ↦ simFixedPoint (f i)) (by
    rw [Fintype.card_fin]; omega)

end TipSimplexGeneral

section MainCharacterization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Polytope characterization via tip-simplex dimension**: if `K` is a convex body in a
finite-dimensional real normed space `E` admitting proper tilings `T i` with similar tiles
`L i = f i '' K` whose `tipSimplex f` is nonempty (whenever `2 ≤ Module.finrank ℝ E`) and has affine
dimension at least `Module.finrank ℝ E - 2`, then `K` is a convex polytope. -/
theorem isPolytope_of_affineDim_tipSimplex_ge {ι : Type*} {K : Set E} {T : ι → Set (Set E)}
    {L : ι → Set E} {f : ι → (E ≃ᵈ E)} (hK : IsConvexBody K)
    (hT : ∀ i, IsProperTiling K (T i)) (hL : ∀ i, L i ∈ T i) (hf : ∀ i, f i '' K = L i)
    (hne : 2 ≤ Module.finrank ℝ E → (tipSimplex f).Nonempty)
    (hdim : Module.finrank ℝ E - 2 ≤ affineDim (tipSimplex f)) : IsPolytope K := by
  by_cases hle1 : Module.finrank ℝ E ≤ 1
  · exact isPolytope_of_isConvexBody_of_finrank_le_one hK hle1
  have hge2 : 2 ≤ Module.finrank ℝ E := by omega
  let S : Set E := tipSimplex f
  obtain ⟨x₀, hx₀⟩ := (hne hge2).intrinsicInterior (convex_tipSimplex f)
  have hx₀S : x₀ ∈ S := intrinsicInterior_subset hx₀
  have hSK : S ⊆ K := tipSimplex_subset_of_mem_isProperTiling hT hL hf
  obtain ⟨T', L', g, hT', hL', hg, -, -, hgx₀⟩ :=
    exists_isProperTiling_simFixedPoint_eq_of_mem_tipSimplex hT hL hf hx₀S
  obtain ⟨m, l, d, -, -, -, hK_trunc⟩ := exists_truncated_solidTangentCone_eq hT' hL' hg
  rw [hgx₀] at hK_trunc
  let C : Set E := solidTangentCone K x₀
  let W : Submodule ℝ E := (affineSpan ℝ S).direction
  have hW_mem {w : E} (hw : w ∈ W) : w ∈ C ∧ -w ∈ C :=
    ⟨direction_subset_solidTangentCone_of_mem_intrinsicInterior hSK hx₀ hw,
     direction_subset_solidTangentCone_of_mem_intrinsicInterior hSK hx₀ (W.neg_mem hw)⟩
  have hC_shift (v : E) {w : E} (hw : w ∈ W) : v + w ∈ C ↔ v ∈ C :=
    ⟨fun hvw ↦ by simpa [add_neg_cancel_right] using
      add_mem_solidTangentCone hK.convex hvw (hW_mem hw).2,
     fun hv ↦ add_mem_solidTangentCone hK.convex hv (hW_mem hw).1⟩
  obtain ⟨U, hWU⟩ := W.exists_isCompl
  have hU_dim : Module.finrank ℝ U ≤ 2 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hWU
    have hW_dim : Module.finrank ℝ W = affineDim (tipSimplex f) :=
      (affineDim_eq_finrank_direction_affineSpan (tipSimplex f)).symm
    omega
  let Φ : (W × U) ≃L[ℝ] E := (W.prodEquivOfIsCompl U hWU).toContinuousLinearEquiv
  let π : E →L[ℝ] U := (ContinuousLinearMap.snd ℝ W U).comp Φ.symm.toContinuousLinearMap
  have hsub_mem_W (v : E) : v - (π v : E) ∈ W := by
    let p : W × U := Φ.symm v
    have hv_eq : v = (p.1 : E) + (p.2 : E) := by
      have hp : Φ p = v := Φ.apply_symm_apply v; rw [← hp]; rfl
    have hπ : (π v : E) = (p.2 : E) := rfl
    rw [hπ, show v - (p.2 : E) = (p.1 : E) by rw [hv_eq, add_sub_cancel_right]]
    exact p.1.2
  let D : Set U := {u : U | (u : E) ∈ C}
  have hC_pre : ∀ v : E, v ∈ C ↔ π v ∈ D := fun v ↦ by
    have hdecomp : v = (π v : E) + (v - (π v : E)) := by abel
    exact ⟨fun hv ↦ (hC_shift (π v : E) (hsub_mem_W v)).mp (hdecomp ▸ hv),
      fun hu ↦ hdecomp ▸ (hC_shift (π v : E) (hsub_mem_W v)).mpr hu⟩
  have hD_cl : IsClosed D := (isClosed_solidTangentCone K x₀).preimage U.subtypeL.continuous
  have hD_conv : Convex ℝ D := (convex_solidTangentCone hK.convex x₀).linear_preimage U.subtype
  have hD_cone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ D, c • u ∈ D := fun c hc u hu ↦ by
    change (↑(c • u) : E) ∈ C; rw [Submodule.coe_smul]; exact smul_mem_solidTangentCone hc hu
  have hD_int : (interior D).Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hK.nonempty_interior
    let v₀ : E := y₀ - x₀; let u₀ : U := π v₀; let w₀ : E := v₀ - (u₀ : E)
    have hw₀ : w₀ ∈ W := hsub_mem_W v₀
    let O : Set U := {u : U | x₀ + ((u : E) + w₀) ∈ interior K}
    have hO_open : IsOpen O := isOpen_interior.preimage
      (continuous_const.add (U.subtypeL.continuous.add continuous_const))
    have hu₀O : u₀ ∈ O := by
      change x₀ + ((u₀ : E) + (v₀ - (u₀ : E))) ∈ interior K; simpa [v₀] using hy₀
    have hO_sub : O ⊆ D := fun u hu ↦ by
      have h1 : (u : E) + w₀ ∈ C := by
        simpa using sub_mem_solidTangentCone_of_mem (x₀ := x₀) (interior_subset hu)
      change (u : E) ∈ C
      simpa [add_neg_cancel_right] using add_mem_solidTangentCone hK.convex h1 (hW_mem hw₀).2
    exact ⟨u₀, interior_maximal hO_sub hO_open hu₀O⟩
  obtain ⟨r, φ, hD_eq⟩ :=
    closed_convex_cone_eq_inter_halfspaces_of_finrank_le_two hU_dim hD_cl hD_conv hD_cone hD_int
  let ψ : Fin (r + m) → StrongDual ℝ E := Fin.addCases (fun a ↦ (φ a).comp π) l
  let b : Fin (r + m) → ℝ :=
    Fin.addCases (fun a ↦ ((φ a).comp π) x₀) (fun i ↦ l i x₀ + d i)
  have hK_poly : IsCompactPolyhedron K := by
    refine isCompactPolyhedron_iff_exists_halfspace.mpr ⟨hK.nonempty, hK.isCompact, r + m, ψ, b, ?_⟩
    rw [hK_trunc]; ext z
    simp only [mem_inter_iff, mem_vadd_set, vadd_eq_add, mem_iInter, mem_ofPred_eq,
      ContinuousLinearMap.mem_supportingHalfspace_iff, Fin.forall_fin_add]
    have hcone_iff : (∃ v ∈ C, x₀ + v = z) ↔ ∀ a : Fin r, ((φ a).comp π) z ≤ ((φ a).comp π) x₀ := by
      have hv_iff : (∃ v ∈ C, x₀ + v = z) ↔ z - x₀ ∈ C :=
        ⟨fun ⟨v, hv, hvz⟩ ↦ by rwa [← hvz, add_sub_cancel_left],
         fun hz ↦ ⟨z - x₀, hz, add_sub_cancel x₀ z⟩⟩
      rw [hv_iff, hC_pre, hD_eq, mem_iInter]
      exact forall_congr' fun a ↦ by
        simp only [mem_ofPred_eq, ContinuousLinearMap.comp_apply, map_sub, sub_nonpos]
    have htrunc_iff : (∀ i : Fin m, l i (z - x₀) ≤ d i) ↔ ∀ i : Fin m, l i z ≤ l i x₀ + d i :=
      forall_congr' fun i ↦ by rw [map_sub]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    simp only [ψ, b, Fin.addCases_left, Fin.addCases_right]
    exact and_congr hcone_iff htrunc_iff
  exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hK_poly).2

/-- **Adiprasito's polytope characterization theorem**: let `K` be a full-dimensional convex body in
an `n`-dimensional real normed space `E`, and let `T i` (`i : Fin (n - 1)`) be `n - 1` proper
tilings of `K`, each containing a tile `L i = f i '' K` similar to `K`. If the fixed points
`simFixedPoint (f i)` are affinely independent (so their convex hull forms a nondegenerate
`(n - 2)`-dimensional tip simplex), then `K` is a convex polytope. -/
theorem isPolytope_of_isProperTiling_tipSimplex {K : Set E}
    {T : Fin (Module.finrank ℝ E - 1) → Set (Set E)}
    {L : Fin (Module.finrank ℝ E - 1) → Set E}
    {f : Fin (Module.finrank ℝ E - 1) → (E ≃ᵈ E)}
    (hK : IsConvexBody K) (hT : ∀ i, IsProperTiling K (T i))
    (hL : ∀ i, L i ∈ T i) (hf : ∀ i, f i '' K = L i)
    (hS : AffineIndependent ℝ (fun i ↦ simFixedPoint (f i))) : IsPolytope K := by
  refine isPolytope_of_affineDim_tipSimplex_ge hK hT hL hf (fun hge2 ↦ ?_) ?_
  · exact ⟨simFixedPoint (f ⟨0, by omega⟩), simFixedPoint_mem_tipSimplex f ⟨0, by omega⟩⟩
  · by_cases hge2 : 2 ≤ Module.finrank ℝ E
    · exact ((affineIndependent_simFixedPoint_iff_affineDim_tipSimplex hge2 f).mp hS).ge
    · omega

/-- Equivalent formulation of the main polytope characterization in terms of
`affineDim (tipSimplex f) = Module.finrank ℝ E - 2`. -/
theorem isPolytope_of_isProperTiling_affineDim_tipSimplex {K : Set E}
    {T : Fin (Module.finrank ℝ E - 1) → Set (Set E)}
    {L : Fin (Module.finrank ℝ E - 1) → Set E}
    {f : Fin (Module.finrank ℝ E - 1) → (E ≃ᵈ E)}
    (hK : IsConvexBody K) (hT : ∀ i, IsProperTiling K (T i))
    (hL : ∀ i, L i ∈ T i) (hf : ∀ i, f i '' K = L i)
    (hS : affineDim (tipSimplex f) = Module.finrank ℝ E - 2) : IsPolytope K := by
  refine isPolytope_of_affineDim_tipSimplex_ge hK hT hL hf (fun hge2 ↦ ?_) hS.ge
  exact ⟨simFixedPoint (f ⟨0, by omega⟩), simFixedPoint_mem_tipSimplex f ⟨0, by omega⟩⟩

/-- **Single-tiling corollary**: if a proper tiling `T` of a convex body `K` in an `n`-dimensional
real normed space `E` contains `n - 1` tiles `L i = f i '' K` similar to `K` whose fixed points
`simFixedPoint (f i)` form an affinely independent `(n - 2)`-simplex, then `K` is a convex
polytope. -/
theorem isPolytope_of_single_isProperTiling_tipSimplex {K : Set E} {T : Set (Set E)}
    {L : Fin (Module.finrank ℝ E - 1) → Set E}
    {f : Fin (Module.finrank ℝ E - 1) → (E ≃ᵈ E)}
    (hT : IsProperTiling K T) (hL : ∀ i, L i ∈ T) (hf : ∀ i, f i '' K = L i)
    (hS : AffineIndependent ℝ (fun i ↦ simFixedPoint (f i))) : IsPolytope K :=
  isPolytope_of_isProperTiling_tipSimplex hT.isTiling.isConvexBody (fun _ ↦ hT) hL hf hS

/-- **Low-dimensional similar-tile count corollary** (recovering Laczkovich in dimension `2` and
answering Zamfirescu's question in dimension `3`): if `Module.finrank ℝ E ≤ 3` and `T` is a proper
tiling of `K` containing at least `Module.finrank ℝ E - 1` distinct tiles similar to `K`, then `K`
is a convex polytope. -/
theorem isPolytope_of_isProperTiling_ncard_similar_of_finrank_le_three {K : Set E}
    {T : Set (Set E)} (hdim : Module.finrank ℝ E ≤ 3) (hT : IsProperTiling K T)
    (hsim : Module.finrank ℝ E - 1 ≤ {P ∈ T | IsSimilarSet K P}.ncard) : IsPolytope K := by
  have hK : IsConvexBody K := hT.isTiling.isConvexBody
  interval_cases hn : Module.finrank ℝ E
  · exact isPolytope_of_isConvexBody_of_finrank_le_one hK (by omega)
  · exact isPolytope_of_isConvexBody_of_finrank_le_one hK (by omega)
  · have hne : {P ∈ T | IsSimilarSet K P}.Nonempty :=
      (ncard_pos (hT.isTiling.finite.sep _)).mp (by omega)
    obtain ⟨L, hLT, hKL⟩ := hne
    exact isPolytope_of_isProperTiling_of_finrank_eq_two hn hT hLT hKL
  · let S : Set (Set E) := {P ∈ T | IsSimilarSet K P}
    have hfin_sim : S.Finite := hT.isTiling.finite.sep _
    change 3 - 1 ≤ S.ncard at hsim
    obtain ⟨L₀, hL₀_mem⟩ := (ncard_pos hfin_sim).mp (by omega)
    have hdiff_ne : (S \ {L₀}).Nonempty := by
      by_contra hemp
      have hsub : S ⊆ {L₀} := sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hemp)
      have hle := ncard_le_ncard hsub (finite_singleton L₀)
      rw [ncard_singleton] at hle; omega
    obtain ⟨L₁, hL₁_mem, hL₁_ne⟩ := hdiff_ne
    have hL₀₁ : L₀ ≠ L₁ := Ne.symm (mem_singleton_iff.not.mp hL₁_ne)
    obtain ⟨f₀, hf₀⟩ := hL₀_mem.2
    obtain ⟨f₁, hf₁⟩ := hL₁_mem.2
    have hne_fix : simFixedPoint f₀ ≠ simFixedPoint f₁ := fun heq ↦ hL₀₁
      (eq_of_mem_tiling_of_simFixedPoint_mem hT hL₁_mem.1 hf₁ hL₀_mem.1
        (heq ▸ simFixedPoint_mem_tile hT hL₀_mem.1 hf₀))
    let L_fam : Fin 2 → Set E := ![L₀, L₁]
    let f_fam : Fin 2 → (E ≃ᵈ E) := ![f₀, f₁]
    have haff : AffineIndependent ℝ (fun i : Fin 2 ↦ simFixedPoint (f_fam i)) := by
      convert affineIndependent_pair_of_ne hne_fix using 1
      ext i; fin_cases i <;> rfl
    let castIdx : Fin (Module.finrank ℝ E - 1) ≃ Fin 2 := finCongr (by omega)
    refine isPolytope_of_single_isProperTiling_tipSimplex
      (L := L_fam ∘ castIdx) (f := f_fam ∘ castIdx) hT
      (fun i ↦ by cases h : castIdx i using Fin.cases with
        | zero => dsimp [L_fam]; rw [h]; exact hL₀_mem.1
        | succ j => dsimp [L_fam]; rw [h, Fin.eq_zero j]; exact hL₁_mem.1)
      (fun i ↦ by cases h : castIdx i using Fin.cases with
        | zero => dsimp [L_fam, f_fam]; rw [h]; exact hf₀
        | succ j => dsimp [L_fam, f_fam]; rw [h, Fin.eq_zero j]; exact hf₁)
      (haff.comp_embedding castIdx.toEmbedding)

/-- **Three-dimensional single-tile two-similarity corollary**: if `K` is a convex body in a
`3`-dimensional real normed space `E` admitting a proper tiling `T` with a tile `L ∈ T` and two
similarities `f₁, f₂ : E ≃ᵈ E` mapping `K` onto `L` with distinct fixed points
`simFixedPoint f₁ ≠ simFixedPoint f₂`, then `K` is a convex polytope. -/
theorem isPolytope_of_two_similarities_ne_simFixedPoint_of_finrank_eq_three {K L : Set E}
    {T : Set (Set E)} {f₁ f₂ : E ≃ᵈ E} (hdim : Module.finrank ℝ E = 3) (hT : IsProperTiling K T)
    (hL : L ∈ T) (hf₁ : f₁ '' K = L) (hf₂ : f₂ '' K = L)
    (hne : simFixedPoint f₁ ≠ simFixedPoint f₂) : IsPolytope K := by
  let f_fam : Fin 2 → (E ≃ᵈ E) := ![f₁, f₂]
  have haff : AffineIndependent ℝ (fun i : Fin 2 ↦ simFixedPoint (f_fam i)) := by
    convert affineIndependent_pair_of_ne hne using 1
    ext i; fin_cases i <;> rfl
  let castIdx : Fin (Module.finrank ℝ E - 1) ≃ Fin 2 := finCongr (by omega)
  refine isPolytope_of_single_isProperTiling_tipSimplex
    (L := fun _ ↦ L) (f := f_fam ∘ castIdx) hT (fun _ ↦ hL)
    (fun i ↦ by cases h : castIdx i using Fin.cases with
      | zero => dsimp [f_fam]; rw [h]; exact hf₁
      | succ j => dsimp [f_fam]; rw [h, Fin.eq_zero j]; exact hf₂)
    (haff.comp_embedding castIdx.toEmbedding)

end MainCharacterization

/-! ### 4. Affine-subspace and hyperplane-section polytopality -/

section HyperplaneSections
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isPolytope_affineSubspace_inter_of_mem {K : Set E} (hK : IsPolytope K)
    (A : AffineSubspace ℝ E) {p₀ : E} (hp₀A : p₀ ∈ A) (hp₀K : p₀ ∈ K) :
    IsPolytope ((A : Set E) ∩ K) := by
  obtain ⟨-, -, r, l, c, hK_eq⟩ :=
    isCompactPolyhedron_iff_exists_halfspace.mp
      (isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨⟨p₀, hp₀K⟩, hK⟩)
  let W : Submodule ℝ E := A.direction
  obtain ⟨U, hWU⟩ := W.exists_isCompl
  let Φ : (W × U) ≃L[ℝ] E := (W.prodEquivOfIsCompl U hWU).toContinuousLinearEquiv
  let π : E →L[ℝ] U := (ContinuousLinearMap.snd ℝ W U).comp Φ.symm.toContinuousLinearMap
  let k : ℕ := Module.finrank ℝ U
  let eU : U ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (LinearEquiv.ofFinrankEq U (EuclideanSpace ℝ (Fin k))
      finrank_euclideanSpace_fin.symm).toContinuousLinearEquiv
  let α : Fin k → StrongDual ℝ E := fun j ↦
    (EuclideanSpace.proj j).comp (eU.toContinuousLinearMap.comp π)
  have hmem_A (z : E) : z ∈ (A : Set E) ↔ ∀ j : Fin k, α j z ≤ α j p₀ ∧ (-α j) z ≤ (-α j) p₀ := by
    have hzA : z ∈ (A : Set E) ↔ z - p₀ ∈ W := by
      rw [← vsub_eq_sub]
      exact ⟨fun hz ↦ AffineSubspace.vsub_mem_direction hz hp₀A,
        fun hw ↦ by simpa using AffineSubspace.vadd_mem_of_mem_direction hw hp₀A⟩
    have hzW : z - p₀ ∈ W ↔ π (z - p₀) = 0 := by
      let q : W × U := Φ.symm (z - p₀)
      have hq : z - p₀ = (q.1 : E) + (q.2 : E) := by
        have h1 : Φ q = z - p₀ := Φ.apply_symm_apply (z - p₀); rw [← h1]; rfl
      have hπq : π (z - p₀) = q.2 := rfl
      rw [hπq]
      refine ⟨fun hm ↦ ?_, fun h0 ↦ by rw [hq, h0, Submodule.coe_zero, add_zero]; exact q.1.2⟩
      have huW : (q.2 : E) ∈ W := by
        rw [show (q.2 : E) = (z - p₀) - (q.1 : E) by rw [hq]; abel]
        exact W.sub_mem hm q.1.2
      exact Subtype.ext ((Submodule.mem_bot ℝ).mp (hWU.inf_eq_bot ▸ ⟨huW, q.2.2⟩))
    have hπ0 : π (z - p₀) = 0 ↔ ∀ j : Fin k, α j z ≤ α j p₀ ∧ (-α j) z ≤ (-α j) p₀ := by
      rw [← eU.map_eq_zero_iff]
      refine ⟨fun h0 j ↦ ?_, fun hall ↦ PiLp.ext fun j ↦ ?_⟩
      · have hj : α j (z - p₀) = 0 := by change (eU (π (z - p₀))) j = 0; rw [h0]; rfl
        rw [map_sub] at hj; change α j z ≤ α j p₀ ∧ -(α j z) ≤ -(α j p₀)
        exact ⟨by linarith, by linarith⟩
      · have hj : α j z ≤ α j p₀ ∧ -(α j z) ≤ -(α j p₀) := hall j
        exact (by rw [map_sub]; linarith : α j (z - p₀) = 0)
    exact hzA.trans (hzW.trans hπ0)
  let ψ : Fin (k + k + r) → StrongDual ℝ E :=
    Fin.addCases (Fin.addCases α (fun j ↦ -α j)) l
  let b : Fin (k + k + r) → ℝ :=
    Fin.addCases (Fin.addCases (fun j ↦ α j p₀) (fun j ↦ (-α j) p₀)) c
  have hcomp_AK : IsCompact ((A : Set E) ∩ K) :=
    hK.isCompact.inter_left A.isClosed_of_finiteDimensional
  have hpoly_AK : IsCompactPolyhedron ((A : Set E) ∩ K) := by
    refine isCompactPolyhedron_iff_exists_halfspace.mpr
      ⟨⟨p₀, hp₀A, hp₀K⟩, hcomp_AK, k + k + r, ψ, b, ?_⟩
    rw [hK_eq]; ext z
    simp only [mem_inter_iff, mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff,
      Fin.forall_fin_add, ψ, b, Fin.addCases_left, Fin.addCases_right]
    rw [hmem_A z, forall_and]
  exact (isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hpoly_AK).2

/-- In a finite-dimensional real normed space, the intersection of any convex polytope `K` with any
affine subspace `A : AffineSubspace ℝ E` is a convex polytope. -/
theorem IsPolytope.affineSubspace_inter {K : Set E} (hK : IsPolytope K)
    (A : AffineSubspace ℝ E) : IsPolytope ((A : Set E) ∩ K) := by
  rcases ((A : Set E) ∩ K).eq_empty_or_nonempty with hemp | ⟨p₀, hp₀A, hp₀K⟩
  · rw [hemp]; exact ⟨∅, by simp⟩
  · exact isPolytope_affineSubspace_inter_of_mem hK A hp₀A hp₀K

/-- Under the hypotheses of the main polytope characterization, every affine slice `(A : Set E) ∩ K`
is a convex polytope. -/
theorem isPolytope_affineSubspace_inter_of_isProperTiling_tipSimplex {K : Set E}
    {T : Fin (Module.finrank ℝ E - 1) → Set (Set E)}
    {L : Fin (Module.finrank ℝ E - 1) → Set E}
    {f : Fin (Module.finrank ℝ E - 1) → (E ≃ᵈ E)}
    (hK : IsConvexBody K) (hT : ∀ i, IsProperTiling K (T i))
    (hL : ∀ i, L i ∈ T i) (hf : ∀ i, f i '' K = L i)
    (hS : AffineIndependent ℝ (fun i ↦ simFixedPoint (f i))) (A : AffineSubspace ℝ E) :
    IsPolytope ((A : Set E) ∩ K) :=
  IsPolytope.affineSubspace_inter (isPolytope_of_isProperTiling_tipSimplex hK hT hL hf hS) A

/-- **Hyperplane-section polytopality through the tip simplex**: let `K` be a convex body in `E`
admitting `n - 1` proper tilings `T i` with similar tiles `L i = f i '' K` whose fixed points are
affinely independent, and let `x` lie in `intrinsicInterior ℝ (tipSimplex f)`. Then the set of
affine hyperplanes `H` of `E` containing `x` for which `(H : Set E) ∩ K` is not a polytope is finite
(in fact empty). -/
theorem finite_hyperplanes_not_isPolytope_inter_of_tipSimplex {K : Set E}
    {T : Fin (Module.finrank ℝ E - 1) → Set (Set E)}
    {L : Fin (Module.finrank ℝ E - 1) → Set E}
    {f : Fin (Module.finrank ℝ E - 1) → (E ≃ᵈ E)} {x : E}
    (hK : IsConvexBody K) (hT : ∀ i, IsProperTiling K (T i))
    (hL : ∀ i, L i ∈ T i) (hf : ∀ i, f i '' K = L i)
    (hS : AffineIndependent ℝ (fun i ↦ simFixedPoint (f i)))
    (hx : x ∈ intrinsicInterior ℝ (tipSimplex f)) :
    {H : AffineSubspace ℝ E |
      Module.finrank ℝ H.direction + 1 = Module.finrank ℝ E ∧
      x ∈ H ∧ ¬ IsPolytope ((H : Set E) ∩ K)}.Finite := by
  have hxK : x ∈ K := tipSimplex_subset_of_mem_isProperTiling hT hL hf (intrinsicInterior_subset hx)
  have hpoly : IsPolytope K := isPolytope_of_isProperTiling_tipSimplex hK hT hL hf hS
  exact Set.finite_empty.subset fun H hH ↦
    hH.2.2 (isPolytope_affineSubspace_inter_of_mem hpoly H hH.2.1 hxK)

end HyperplaneSections

/-! ### 5. Intended-domain non-vacuity and one-dimensional base-boundary benchmarks -/

section Benchmarks

private def stdSimplexBody (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

private lemma isConvexBody_stdSimplexBody {n : ℕ} (hn : 1 ≤ n) :
    IsConvexBody (stdSimplexBody n) := by
  have hconv : Convex ℝ (stdSimplexBody n) := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    calc ∑ i, (a • x + b • y) i = a * ∑ i, x i + b * ∑ i, y i := by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
          (mul_le_mul_of_nonneg_left hy.2 hb)
      _ = 1 := by linarith
  have hcont_sum : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i, x i) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i, x i) =
        ⇑(∑ i : Fin n, EuclideanSpace.proj i) := by ext x; simp
    exact heq ▸ ContinuousLinearMap.continuous _
  have hcl : IsClosed (stdSimplexBody n) := by
    have heq : stdSimplexBody n = (⋂ i : Fin n, {x | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1} := by
      ext x; simp [stdSimplexBody]
    exact heq ▸ (isClosed_iInter fun i ↦
      isClosed_le continuous_const (EuclideanSpace.proj i).continuous).inter
      (isClosed_le hcont_sum continuous_const)
  have hbdd : Bornology.IsBounded (stdSimplexBody n) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt n, fun x hx ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have hxi0 : 0 ≤ x i := hx.1 i
          have hxi1 : x i ≤ 1 := (Finset.single_le_sum (fun j _ ↦ hx.1 j)
            (Finset.mem_univ i)).trans hx.2
          rw [Real.norm_of_nonneg hxi0]; nlinarith
      _ = n := by simp
  let c : EuclideanSpace ℝ (Fin n) :=
    (WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ (1 : ℝ) / (2 * n))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let r : ℝ := 1 / (4 * n)
  have hr_pos : 0 < r := div_pos one_pos (by positivity)
  have hc_int : c ∈ interior (stdSimplexBody n) := mem_interior.mpr ⟨Metric.ball c r,
    fun z hz ↦ by
      have hcoord (i : Fin n) : |z i - c i| < r := by
        calc |z i - c i| = ‖(z - c) i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖z - c‖ := PiLp.norm_apply_le (z - c) i
          _ < r := by simpa [dist_eq_norm] using mem_ball.mp hz
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := (abs_lt.mp (hcoord i)).1
        change -(1 / (4 * (n : ℝ))) < z i - 1 / (2 * (n : ℝ)) at hi
        have hdiff : 1 / (2 * (n : ℝ)) - 1 / (4 * (n : ℝ)) = 1 / (4 * (n : ℝ)) := by
          field_simp [hn_pos.ne']; ring
        linarith [hr_pos]
      · calc ∑ i, z i ≤ ∑ _i : Fin n, (1 / (2 * (n : ℝ)) + 1 / (4 * (n : ℝ))) :=
              Finset.sum_le_sum fun i _ ↦ by
                have hi := (abs_lt.mp (hcoord i)).2
                change z i - 1 / (2 * (n : ℝ)) < 1 / (4 * (n : ℝ)) at hi; linarith
          _ = (n : ℝ) * (3 / (4 * (n : ℝ))) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              congr 1; field_simp [hn_pos.ne']; ring
          _ ≤ 1 := by field_simp [hn_pos.ne']; norm_num,
    isOpen_ball, mem_ball_self hr_pos⟩
  exact ⟨hconv, Metric.isCompact_of_isClosed_isBounded hcl hbdd, ⟨c, hc_int⟩⟩

/-- **Intended-domain non-vacuity witness (`n ≥ 2`)**: for every dimension `n ≥ 2`, the standard
`n`-simplex in `EuclideanSpace ℝ (Fin n)` admits a proper tiling `T` containing `n - 1` distinct
positively homothetic copies whose fixed points are affinely independent and span an
`(n - 2)`-dimensional tip simplex with nonempty `intrinsicInterior`, jointly inhabiting all
hypotheses of `isPolytope_of_isProperTiling_tipSimplex`,
`isPolytope_of_single_isProperTiling_tipSimplex`, and
`finite_hyperplanes_not_isPolytope_inter_of_tipSimplex`. -/
theorem exists_simplex_isProperTiling_tipSimplex {n : ℕ} (hn : 2 ≤ n) :
    ∃ (K : Set (EuclideanSpace ℝ (Fin n))) (T : Set (Set (EuclideanSpace ℝ (Fin n))))
      (L : Fin (n - 1) → Set (EuclideanSpace ℝ (Fin n)))
      (f : Fin (n - 1) → (EuclideanSpace ℝ (Fin n) ≃ᵈ EuclideanSpace ℝ (Fin n)))
      (x : EuclideanSpace ℝ (Fin n)),
      IsConvexBody K ∧ IsProperTiling K T ∧ Function.Injective L ∧
      (∀ i, L i ∈ T) ∧ (∀ i, f i '' K = L i) ∧
      AffineIndependent ℝ (fun i ↦ simFixedPoint (f i)) ∧
      affineDim (tipSimplex f) = n - 2 ∧ x ∈ intrinsicInterior ℝ (tipSimplex f) := by
  have hn1 : 1 ≤ n := Nat.le_trans (by decide : 1 ≤ 2) hn
  have hr_half : (0 : ℝ) < 1 / 2 := by norm_num
  let idx (i : Fin (n - 1)) : Fin n := ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
  let K : Set (EuclideanSpace ℝ (Fin n)) := stdSimplexBody n
  have hK : IsConvexBody K := isConvexBody_stdSimplexBody hn1
  let e_of (i : Fin (n - 1)) : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single (idx i) (1 : ℝ)
  let f (i : Fin (n - 1)) : EuclideanSpace ℝ (Fin n) ≃ᵈ EuclideanSpace ℝ (Fin n) :=
    homothetyDilation (e_of i) hr_half
  let L (i : Fin (n - 1)) : Set (EuclideanSpace ℝ (Fin n)) := f i '' K
  let R : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ K | ∀ i : Fin (n - 1), y (idx i) ≤ 1 / 2}
  let T : Set (Set (EuclideanSpace ℝ (Fin n))) := {R} ∪ Set.range L
  have he_sum (i : Fin (n - 1)) : ∑ j : Fin n, e_of i j = 1 := by
    rw [Finset.sum_eq_single (idx i)]
    · simp [e_of]
    · intro j _ hji; simp [e_of, hji]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have he_nn (i : Fin (n - 1)) (j : Fin n) : 0 ≤ e_of i j := by
    by_cases hj : j = idx i <;> simp [e_of, hj]
  have hL_char (i : Fin (n - 1)) (y : EuclideanSpace ℝ (Fin n)) :
      y ∈ L i ↔ y ∈ K ∧ 1 / 2 ≤ y (idx i) := by
    have hf_apply (z : EuclideanSpace ℝ (Fin n)) :
        f i z = (1 / 2 : ℝ) • e_of i + (1 / 2 : ℝ) • z := by
      change e_of i + (1 / 2 : ℝ) • (z - e_of i) = _; module
    refine ⟨?_, fun ⟨hyK, hyi⟩ ↦ ⟨(2 : ℝ) • y - e_of i, ?_, ?_⟩⟩
    · rintro ⟨z, hzK, rfl⟩
      rw [hf_apply]
      refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith [he_nn i j, hzK.1 j]
      · have hsum : ∑ j, ((1 / 2 : ℝ) • e_of i + (1 / 2 : ℝ) • z) j =
            (1 / 2) * (∑ j, e_of i j) + (1 / 2) * (∑ j, z j) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
        rw [hsum, he_sum i]; linarith [hzK.2]
      · have hidx : (e_of i) (idx i) = 1 := by simp [e_of]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linarith [hidx, hzK.1 (idx i)]
    · refine ⟨fun j ↦ ?_, ?_⟩
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        by_cases hj : j = idx i
        · subst hj; have h1 : (e_of i) (idx i) = 1 := by simp [e_of]
          linarith
        · have h0 : (e_of i) j = 0 := by simp [e_of, hj]
          linarith [hyK.1 j]
      · have hsum : ∑ j, ((2 : ℝ) • y - e_of i) j = 2 * (∑ j, y j) - ∑ j, e_of i j := by
          simp [Finset.sum_sub_distrib, Finset.mul_sum]
        rw [hsum, he_sum i]; linarith [hyK.2]
    · rw [hf_apply]; module
  have hR_body : IsConvexBody R := by
    let H_cap : Set (EuclideanSpace ℝ (Fin n)) := ⋂ i : Fin (n - 1),
      (EuclideanSpace.proj (idx i)).supportingHalfspace (1 / 2)
    have hR_eq : R = K ∩ H_cap := by ext y; simp [R, H_cap]
    have hconvR : Convex ℝ (K ∩ H_cap) := hK.convex.inter
      (convex_iInter fun i : Fin (n - 1) ↦ ContinuousLinearMap.convex_supportingHalfspace _ _)
    have hcompR : IsCompact (K ∩ H_cap) := hK.isCompact.inter_right
      (isClosed_iInter fun i : Fin (n - 1) ↦ ContinuousLinearMap.isClosed_supportingHalfspace _ _)
    let cR : EuclideanSpace ℝ (Fin n) :=
      (WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ ↦ (1 : ℝ) / (4 * n))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let rR : ℝ := 1 / (8 * n)
    have hrR_pos : 0 < rR := div_pos one_pos (by positivity)
    have hcR_int : cR ∈ interior (K ∩ H_cap) := mem_interior.mpr ⟨Metric.ball cR rR, fun z hz ↦ by
      have hcoord (j : Fin n) : |z j - cR j| < rR := by
        calc |z j - cR j| = ‖(z - cR) j‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖z - cR‖ := PiLp.norm_apply_le (z - cR) j
          _ < rR := by simpa [dist_eq_norm] using mem_ball.mp hz
      refine ⟨⟨fun j ↦ ?_, ?_⟩, mem_iInter.mpr fun i ↦ ?_⟩
      · have hj := (abs_lt.mp (hcoord j)).1
        change -(1 / (8 * (n : ℝ))) < z j - 1 / (4 * (n : ℝ)) at hj
        have hdiff : 1 / (4 * (n : ℝ)) - 1 / (8 * (n : ℝ)) = 1 / (8 * (n : ℝ)) := by
          field_simp [hn_pos.ne']; ring
        linarith [hrR_pos]
      · calc ∑ j, z j ≤ ∑ _j : Fin n, (1 / (4 * (n : ℝ)) + 1 / (8 * (n : ℝ))) :=
              Finset.sum_le_sum fun j _ ↦ by
                have hj := (abs_lt.mp (hcoord j)).2
                change z j - 1 / (4 * (n : ℝ)) < 1 / (8 * (n : ℝ)) at hj; linarith
          _ = (n : ℝ) * (3 / (8 * (n : ℝ))) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              congr 1; field_simp [hn_pos.ne']; ring
          _ ≤ 1 := by field_simp [hn_pos.ne']; norm_num
      · change z (idx i) ≤ 1 / 2
        have hi := (abs_lt.mp (hcoord (idx i))).2
        change z (idx i) - 1 / (4 * (n : ℝ)) < 1 / (8 * (n : ℝ)) at hi
        have hle_n : 3 / (8 * (n : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hn2_real : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
          linarith
        have hsum_frac : 1 / (4 * (n : ℝ)) + 1 / (8 * (n : ℝ)) = 3 / (8 * (n : ℝ)) := by
          field_simp [hn_pos.ne']; ring
        linarith, isOpen_ball, mem_ball_self hrR_pos⟩
    rw [hR_eq]
    exact ⟨hconvR, hcompR, ⟨cR, hcR_int⟩⟩
  have hint_L_gt (i : Fin (n - 1)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior (L i)) :
      1 / 2 < y (idx i) := by
    have hproj_ne : (-EuclideanSpace.proj (idx i) : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0 :=
      fun h0 ↦ by simpa using DFunLike.congr_fun h0 (EuclideanSpace.single (idx i) (1 : ℝ))
    have hy_half := interior_mono (s := L i)
      (t := (-EuclideanSpace.proj (idx i)).supportingHalfspace (-(1 / 2)))
      (fun z (hz : z ∈ L i) ↦ by
        have hz' := (hL_char i z).mp hz
        change -(z (idx i)) ≤ -(1 / 2); linarith [hz'.2]) hy
    rw [ContinuousLinearMap.interior_supportingHalfspace hproj_ne] at hy_half
    change -(y (idx i)) < -(1 / 2) at hy_half; linarith
  have hint_R_lt (i : Fin (n - 1)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior R) :
      y (idx i) < 1 / 2 := by
    have hproj_ne : (EuclideanSpace.proj (idx i) : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0 :=
      fun h0 ↦ by simpa using DFunLike.congr_fun h0 (EuclideanSpace.single (idx i) (1 : ℝ))
    have hy_half := interior_mono (s := R)
      (t := (EuclideanSpace.proj (idx i)).supportingHalfspace (1 / 2))
      (fun _z hz ↦ hz.2 i) hy
    rw [ContinuousLinearMap.interior_supportingHalfspace hproj_ne] at hy_half
    exact hy_half
  have hdisj_LR (i : Fin (n - 1)) : Disjoint (interior R) (interior (L i)) :=
    disjoint_left.mpr fun y hyR hyL ↦ by linarith [hint_R_lt i hyR, hint_L_gt i hyL]
  have hdisj_LL {i j : Fin (n - 1)} (hij : i ≠ j) :
      Disjoint (interior (L i)) (interior (L j)) := by
    refine disjoint_left.mpr fun y hyi hyj ↦ ?_
    have hij_fin : idx i ≠ idx j :=
      fun h ↦ hij (Fin.ext (by simpa [idx] using congrArg Fin.val h))
    have hyK : y ∈ K := ((hL_char i y).mp (interior_subset hyi)).1
    have h1 := hint_L_gt i hyi; have h2 := hint_L_gt j hyj
    have hpair : y (idx i) + y (idx j) ≤ ∑ k : Fin n, y k := by
      simpa [Finset.sum_pair hij_fin] using
        Finset.sum_le_sum_of_subset_of_nonneg (s := {idx i, idx j}) (Finset.subset_univ _)
          (fun k _ _ ↦ hyK.1 k)
    linarith [hyK.2]
  have hL_inj : Function.Injective L := fun i j heq ↦ by
    by_contra hij
    obtain ⟨y, hy⟩ := (IsConvexBody.image_dilationEquiv hK (f i)).nonempty_interior
    exact disjoint_left.mp (hdisj_LL hij) hy (heq ▸ hy)
  have hRL_ne (i : Fin (n - 1)) : R ≠ L i := fun heq ↦ by
    obtain ⟨y, hy⟩ := hR_body.nonempty_interior
    exact disjoint_left.mp (hdisj_LR i) hy (heq ▸ hy)
  have hT_fin : T.Finite := (finite_singleton R).union (finite_range L)
  have hT_til : IsTiling K T := by
    refine ⟨hK, hT_fin, ?_, Subset.antisymm ?_ ?_, ?_⟩
    · rintro P (rfl | ⟨i, rfl⟩)
      · exact hR_body
      · exact IsConvexBody.image_dilationEquiv hK (f i)
    · rintro y ⟨P, rfl | ⟨i, rfl⟩, hyP⟩
      · exact hyP.1
      · exact ((hL_char i y).mp hyP).1
    · intro y hyK
      by_cases hall : ∀ i : Fin (n - 1), y (idx i) ≤ 1 / 2
      · exact ⟨R, Or.inl rfl, hyK, hall⟩
      · push Not at hall; obtain ⟨i, hyi⟩ := hall
        exact ⟨L i, Or.inr ⟨i, rfl⟩, (hL_char i y).mpr ⟨hyK, hyi.le⟩⟩
    · rintro P (rfl | ⟨i, rfl⟩) Q (rfl | ⟨j, rfl⟩) hPQ
      · exact (hPQ rfl).elim
      · exact hdisj_LR j
      · exact (hdisj_LR i).symm
      · exact hdisj_LL (fun h ↦ hPQ (congrArg L h))
  let i₀ : Fin (n - 1) := ⟨0, Nat.sub_pos_of_lt hn⟩
  have hT_prop : IsProperTiling K T := by
    refine ⟨hT_til, ?_⟩
    have hsub : ({R, L i₀} : Set (Set (EuclideanSpace ℝ (Fin n)))) ⊆ T := by
      rintro P (rfl | hP)
      · exact Or.inl rfl
      · exact mem_singleton_iff.mp hP ▸ Or.inr ⟨i₀, rfl⟩
    have hle := ncard_le_ncard hsub hT_fin
    rwa [ncard_pair (hRL_ne i₀)] at hle
  have hfix_eq : (fun i : Fin (n - 1) ↦ simFixedPoint (f i)) = e_of := by
    ext i : 1; exact simFixedPoint_homothetyDilation (e_of i) hr_half (by norm_num)
  have haff : AffineIndependent ℝ (fun i : Fin (n - 1) ↦ simFixedPoint (f i)) := by
    rw [hfix_eq]
    exact ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).linearIndependent.comp
      idx (fun i j h ↦ Fin.ext (by simpa [idx] using congrArg Fin.val h))).affineIndependent
  have hdim_tip : affineDim (tipSimplex f) = n - 2 := by
    have hfin_E : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    let castIdx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) ≃ Fin (n - 1) :=
      finCongr (congrArg (· - 1) hfin_E)
    have htip_eq : tipSimplex (f ∘ castIdx) = tipSimplex f := by
      rw [tipSimplex_def, tipSimplex_def]; congr 1; ext z
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨castIdx k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨castIdx.symm i, by simpa using hi⟩⟩
    have hdim' := (affineIndependent_simFixedPoint_iff_affineDim_tipSimplex
      (hfin_E.symm ▸ hn) (f ∘ castIdx)).mp (haff.comp_embedding castIdx.toEmbedding)
    rwa [htip_eq, hfin_E] at hdim'
  have hne_tip : (tipSimplex f).Nonempty :=
    ⟨simFixedPoint (f i₀), simFixedPoint_mem_tipSimplex f i₀⟩
  obtain ⟨x, hx⟩ := hne_tip.intrinsicInterior (convex_tipSimplex f)
  exact ⟨K, T, L, f, x, hK, hT_prop, hL_inj, fun i ↦ Or.inr ⟨i, rfl⟩, fun _ ↦ rfl,
    haff, hdim_tip, hx⟩

private lemma isConvexBody_box {n : ℕ} (a b : Fin n → ℝ) (hab : ∀ i, a i < b i) :
    IsConvexBody {x : EuclideanSpace ℝ (Fin n) | ∀ i, a i ≤ x i ∧ x i ≤ b i} := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}
  have hconv : Convex ℝ B := fun x hx y hy u v hu hv huv i ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1a := mul_le_mul_of_nonneg_left (hx i).1 hu
    have h2a := mul_le_mul_of_nonneg_left (hy i).1 hv
    have h1b := mul_le_mul_of_nonneg_left (hx i).2 hu
    have h2b := mul_le_mul_of_nonneg_left (hy i).2 hv
    have hsum_a : u * a i + v * a i = a i := by rw [← add_mul, huv, one_mul]
    have hsum_b : u * b i + v * b i = b i := by rw [← add_mul, huv, one_mul]
    exact ⟨by linarith, by linarith⟩
  have hcl : IsClosed B := by
    have hB_eq : B = ⋂ i : Fin n, ({x | a i ≤ x i} ∩ {x | x i ≤ b i}) := by ext x; simp [B]
    rw [hB_eq]
    exact isClosed_iInter fun i ↦ (isClosed_le continuous_const
      (EuclideanSpace.proj i).continuous).inter
      (isClosed_le (EuclideanSpace.proj i).continuous continuous_const)
  have hbdd : Bornology.IsBounded B := by
    let M : ℝ := Real.sqrt (∑ i : Fin n, (|a i| + |b i|) ^ 2)
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M, fun x hx ↦ ?_⟩
    rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have hxi : ‖x i‖ ≤ |a i| + |b i| := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (a i), abs_nonneg (b i), (hx i).1],
             by linarith [abs_nonneg (a i), le_abs_self (b i), (hx i).2]⟩
    nlinarith [norm_nonneg (x i)]
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋂ i : Fin n, {x | a i < x i ∧ x i < b i}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
    (isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter
      (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const)
  let m : EuclideanSpace ℝ (Fin n) :=
    (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ (a i + b i) / 2)
  have hmU : m ∈ U := mem_iInter.mpr fun i ↦ by
    change a i < (a i + b i) / 2 ∧ (a i + b i) / 2 < b i
    exact ⟨by linarith [hab i], by linarith [hab i]⟩
  have hU_sub : U ⊆ B := fun x hx i ↦
    ⟨(mem_iInter.mp hx i).1.le, (mem_iInter.mp hx i).2.le⟩
  exact ⟨hconv, Metric.isCompact_of_isClosed_isBounded hcl hbdd,
    ⟨m, interior_maximal hU_sub hU_open hmU⟩⟩

/-- **Three-dimensional single-tile two-similarity witness**: the unit cube `[0, 1]³` in
`EuclideanSpace ℝ (Fin 3)` admits a `4`-tile proper tiling `T` containing a single subcube
`L = [0, 1/2]³ ∈ T` and two similarities `f₁, f₂` mapping `K` onto `L` with distinct fixed points
`(0, 0, 0) ≠ (1/3, 0, 0)`, jointly inhabiting all hypotheses of
`isPolytope_of_two_similarities_ne_simFixedPoint_of_finrank_eq_three`. -/
theorem exists_box_three_two_similarities_ne_simFixedPoint :
    ∃ (K L : Set (EuclideanSpace ℝ (Fin 3))) (T : Set (Set (EuclideanSpace ℝ (Fin 3))))
      (f₁ f₂ : EuclideanSpace ℝ (Fin 3) ≃ᵈ EuclideanSpace ℝ (Fin 3)),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 ∧ IsProperTiling K T ∧ L ∈ T ∧
      f₁ '' K = L ∧ f₂ '' K = L ∧ simFixedPoint f₁ ≠ simFixedPoint f₂ := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
  let L : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1 / 2}
  let B₁ : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | ∀ i, (![(1 / 2 : ℝ), 0, 0] i) ≤ x i ∧ x i ≤ (![1, 1, 1] i)}
  let B₂ : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | ∀ i, (![(0 : ℝ), 1 / 2, 0] i) ≤ x i ∧ x i ≤ (![1 / 2, 1, 1] i)}
  let B₃ : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | ∀ i, (![(0 : ℝ), 0, 1 / 2] i) ≤ x i ∧ x i ≤ (![1 / 2, 1 / 2, 1] i)}
  have hK : IsConvexBody K := isConvexBody_box (fun _ ↦ 0) (fun _ ↦ 1) (by norm_num)
  have hL : IsConvexBody L := isConvexBody_box (fun _ ↦ 0) (fun _ ↦ 1 / 2) (by norm_num)
  have hB₁ : IsConvexBody B₁ := isConvexBody_box ![(1 / 2 : ℝ), 0, 0] ![1, 1, 1]
    (fun i ↦ by fin_cases i <;> norm_num)
  have hB₂ : IsConvexBody B₂ := isConvexBody_box ![(0 : ℝ), 1 / 2, 0] ![1 / 2, 1, 1]
    (fun i ↦ by fin_cases i <;> norm_num)
  have hB₃ : IsConvexBody B₃ := isConvexBody_box ![(0 : ℝ), 0, 1 / 2] ![1 / 2, 1 / 2, 1]
    (fun i ↦ by fin_cases i <;> norm_num)
  let T : Set (Set (EuclideanSpace ℝ (Fin 3))) := {L, B₁, B₂, B₃}
  have hproj_ne (i : Fin 3) :
      (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) ≠ 0 :=
    fun h0 ↦ by simpa using DFunLike.congr_fun h0 (EuclideanSpace.single i (1 : ℝ))
  have hint_ub {S : Set (EuclideanSpace ℝ (Fin 3))} {y : EuclideanSpace ℝ (Fin 3)}
      (hy : y ∈ interior S) (i : Fin 3) (c : ℝ) (hsub : ∀ z ∈ S, z i ≤ c) : y i < c := by
    have h1 := interior_mono (t := (EuclideanSpace.proj i).supportingHalfspace c) hsub hy
    rwa [ContinuousLinearMap.interior_supportingHalfspace (hproj_ne i)] at h1
  have hint_lb {S : Set (EuclideanSpace ℝ (Fin 3))} {y : EuclideanSpace ℝ (Fin 3)}
      (hy : y ∈ interior S) (i : Fin 3) (c : ℝ) (hsub : ∀ z ∈ S, c ≤ z i) : c < y i := by
    have h1 := interior_mono (t := (-EuclideanSpace.proj i).supportingHalfspace (-c))
      (fun z hz ↦ by change -(z i) ≤ -c; linarith [hsub z hz]) hy
    rw [ContinuousLinearMap.interior_supportingHalfspace (neg_ne_zero.mpr (hproj_ne i))] at h1
    change -(y i) < -c at h1; linarith
  have hLB₁ : Disjoint (interior L) (interior B₁) := disjoint_left.mpr fun y hy1 hy2 ↦ by
    linarith [hint_ub hy1 0 (1 / 2) (fun z hz ↦ (hz 0).2),
      hint_lb hy2 0 (1 / 2) (fun z hz ↦ by simpa using (hz 0).1)]
  have hLB₂ : Disjoint (interior L) (interior B₂) := disjoint_left.mpr fun y hy1 hy2 ↦ by
    linarith [hint_ub hy1 1 (1 / 2) (fun z hz ↦ (hz 1).2),
      hint_lb hy2 1 (1 / 2) (fun z hz ↦ by simpa using (hz 1).1)]
  have hLB₃ : Disjoint (interior L) (interior B₃) := disjoint_left.mpr fun y hy1 hy2 ↦ by
    linarith [hint_ub hy1 2 (1 / 2) (fun z hz ↦ (hz 2).2),
      hint_lb hy2 2 (1 / 2) (fun z hz ↦ by simpa using (hz 2).1)]
  have hB₁B₂ : Disjoint (interior B₁) (interior B₂) := disjoint_left.mpr fun y hy1 hy2 ↦ by
    linarith [hint_lb hy1 0 (1 / 2) (fun z hz ↦ by simpa using (hz 0).1),
      hint_ub hy2 0 (1 / 2) (fun z hz ↦ by simpa using (hz 0).2)]
  have hB₁B₃ : Disjoint (interior B₁) (interior B₃) := disjoint_left.mpr fun y hy1 hy2 ↦ by
    linarith [hint_lb hy1 0 (1 / 2) (fun z hz ↦ by simpa using (hz 0).1),
      hint_ub hy2 0 (1 / 2) (fun z hz ↦ by simpa using (hz 0).2)]
  have hB₂B₃ : Disjoint (interior B₂) (interior B₃) := disjoint_left.mpr fun y hy1 hy2 ↦ by
    linarith [hint_lb hy1 1 (1 / 2) (fun z hz ↦ by simpa using (hz 1).1),
      hint_ub hy2 1 (1 / 2) (fun z hz ↦ by simpa using (hz 1).2)]
  have hT_fin : T.Finite := by simp [T]
  have hT_til : IsTiling K T := by
    refine ⟨hK, hT_fin, ?_, Subset.antisymm ?_ ?_, ?_⟩
    · rintro P (rfl | rfl | rfl | rfl) <;> assumption
    · rintro y ⟨P, (rfl | rfl | rfl | rfl), hyP⟩ i
      · exact ⟨(hyP i).1, (hyP i).2.trans (by norm_num)⟩
      · exact ⟨le_trans (by fin_cases i <;> norm_num) (hyP i).1,
          (hyP i).2.trans (by fin_cases i <;> norm_num)⟩
      · exact ⟨le_trans (by fin_cases i <;> norm_num) (hyP i).1,
          (hyP i).2.trans (by fin_cases i <;> norm_num)⟩
      · exact ⟨le_trans (by fin_cases i <;> norm_num) (hyP i).1,
          (hyP i).2.trans (by fin_cases i <;> norm_num)⟩
    · intro y hyK
      have hk0 := hyK 0; have hk1 := hyK 1; have hk2 := hyK 2
      rcases le_total (1 / 2 : ℝ) (y 0) with h0_ge | h0_le
      · refine ⟨B₁, by simp [T], fun i ↦ ?_⟩
        fin_cases i <;> dsimp <;> exact ⟨by linarith, by linarith⟩
      · rcases le_total (1 / 2 : ℝ) (y 1) with h1_ge | h1_le
        · refine ⟨B₂, by simp [T], fun i ↦ ?_⟩
          fin_cases i <;> dsimp <;> exact ⟨by linarith, by linarith⟩
        · rcases le_total (1 / 2 : ℝ) (y 2) with h2_ge | h2_le
          · refine ⟨B₃, by simp [T], fun i ↦ ?_⟩
            fin_cases i <;> dsimp <;> exact ⟨by linarith, by linarith⟩
          · refine ⟨L, by simp [T], fun i ↦ ?_⟩
            fin_cases i <;> exact ⟨(hyK _).1, by assumption⟩
    · rintro P (rfl | rfl | rfl | rfl) Q (rfl | rfl | rfl | rfl) hne
      all_goals first | exact (hne rfl).elim | assumption | exact Disjoint.symm ‹_›
  have hLB₁_ne : L ≠ B₁ := fun heq ↦ by
    obtain ⟨y, hy⟩ := hL.nonempty_interior
    exact disjoint_left.mp hLB₁ hy (heq ▸ hy)
  have hT_prop : IsProperTiling K T := ⟨hT_til, by
    have hle := ncard_le_ncard (show ({L, B₁} : Set _) ⊆ T by
      rintro P (rfl | hP); · simp [T]
      · rw [mem_singleton_iff.mp hP]; simp [T]) hT_fin
    rwa [ncard_pair hLB₁_ne] at hle⟩
  have hr_half : (0 : ℝ) < 1 / 2 := by norm_num
  let f₁ : EuclideanSpace ℝ (Fin 3) ≃ᵈ EuclideanSpace ℝ (Fin 3) :=
    homothetyDilation 0 hr_half
  let refl0 : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1 - x 0, x 1, x 2]
      invFun := fun x ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1 - x 0, x 1, x 2]
      left_inv := fun x ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
      right_inv := fun x ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1; simp only [Fin.sum_univ_three, PiLp.sub_apply]
        change |(1 - x 0) - (1 - y 0)| ^ 2 + |x 1 - y 1| ^ 2 + |x 2 - y 2| ^ 2 =
          |x 0 - y 0| ^ 2 + |x 1 - y 1| ^ 2 + |x 2 - y 2| ^ 2
        rw [show (1 - x 0) - (1 - y 0) = -(x 0 - y 0) by ring, abs_neg] }
  let f₂ : EuclideanSpace ℝ (Fin 3) ≃ᵈ EuclideanSpace ℝ (Fin 3) :=
    refl0.toDilationEquiv.trans f₁
  have hf₁K : f₁ '' K = L := by
    ext y; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩ i
      change 0 ≤ (0 + (1 / 2 : ℝ) • (x - 0)) i ∧ (0 + (1 / 2 : ℝ) • (x - 0)) i ≤ 1 / 2
      simp only [zero_add, sub_zero, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    · refine ⟨(2 : ℝ) • y, fun i ↦ ?_, PiLp.ext fun i ↦ ?_⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]
        exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
      · change (0 + (1 / 2 : ℝ) • ((2 : ℝ) • y - 0)) i = y i
        simp only [zero_add, sub_zero, PiLp.smul_apply, smul_eq_mul]; ring
  have hreflK : refl0 '' K = K := by
    ext y; refine ⟨?_, fun hy ↦ ⟨refl0 y, ?_, refl0.right_inv y⟩⟩
    · rintro ⟨x, hx, rfl⟩ i
      fin_cases i
      · change 0 ≤ 1 - x 0 ∧ 1 - x 0 ≤ 1; exact ⟨by linarith [(hx 0).2], by linarith [(hx 0).1]⟩
      · exact hx 1
      · exact hx 2
    · intro i; fin_cases i
      · change 0 ≤ 1 - y 0 ∧ 1 - y 0 ≤ 1; exact ⟨by linarith [(hy 0).2], by linarith [(hy 0).1]⟩
      · exact hy 1
      · exact hy 2
  have hf₂K : f₂ '' K = L := by
    change (f₁ ∘ refl0) '' K = L
    rw [image_comp, hreflK, hf₁K]
  have hfix₁ : simFixedPoint f₁ = 0 := simFixedPoint_homothetyDilation 0 hr_half (by norm_num)
  let p₂ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1 / 3, 0, 0]
  have hrefl_p₂ : refl0 p₂ = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![2 / 3, 0, 0] :=
    PiLp.ext fun i ↦ by
      change (![1 - p₂ 0, p₂ 1, p₂ 2] : Fin 3 → ℝ) i = ![2 / 3, 0, 0] i
      have hp0 : p₂ 0 = 1 / 3 := rfl
      have hp1 : p₂ 1 = 0 := rfl
      have hp2 : p₂ 2 = 0 := rfl
      rw [hp0, hp1, hp2]
      fin_cases i <;> norm_num
  have hf₂_p₂ : f₂ p₂ = p₂ := PiLp.ext fun i ↦ by
    have hcalc : f₂ p₂ = (1 / 2 : ℝ) • refl0 p₂ := by
      change 0 + (1 / 2 : ℝ) • (refl0 p₂ - 0) = _; simp
    rw [hcalc, hrefl_p₂, PiLp.smul_apply, smul_eq_mul]
    change (1 / 2 : ℝ) * (![2 / 3, 0, 0] : Fin 3 → ℝ) i = (![1 / 3, 0, 0] : Fin 3 → ℝ) i
    fin_cases i <;> norm_num
  have hfix₂ : simFixedPoint f₂ = p₂ :=
    eq_simFixedPoint_of_ratio_lt_one
      (simRatio_lt_one_of_mem_isProperTiling hT_prop (by simp [T]) hf₂K) hf₂_p₂ |>.symm
  have hne_fix : simFixedPoint f₁ ≠ simFixedPoint f₂ := by
    rw [hfix₁, hfix₂]; intro h0
    have hval : p₂ 0 = (0 : EuclideanSpace ℝ (Fin 3)) 0 := congrArg (fun z ↦ z 0) h0.symm
    change (1 / 3 : ℝ) = 0 at hval; norm_num at hval
  exact ⟨K, L, T, f₁, f₂, finrank_euclideanSpace_fin, hT_prop, by simp [T],
    hf₁K, hf₂K, hne_fix⟩

/-- **One-dimensional base-boundary benchmark (`n = 1`)**: in `EuclideanSpace ℝ (Fin 1)`, the closed
interval `[0, 2]` is a full-dimensional convex body admitting a proper tiling `{[0, 1], [1, 2]}`
with similar tile `[0, 1] = homothetyDilation 0 (1/2) '' [0, 2]`, while every codimension-one
(`0`-dimensional) subset `B ⊆ EuclideanSpace ℝ (Fin 1)` has empty `intrinsicFrontier`. This shows
why `2 ≤ Module.finrank ℝ E` is required for `(intrinsicFrontier ℝ (B i)).Nonempty` in
`exists_base_convexHull_eq`. -/
theorem exists_fin_one_isProperTiling_intrinsicFrontier_empty :
    ∃ (K L : Set (EuclideanSpace ℝ (Fin 1))) (T : Set (Set (EuclideanSpace ℝ (Fin 1))))
      (f : EuclideanSpace ℝ (Fin 1) ≃ᵈ EuclideanSpace ℝ (Fin 1)),
      IsConvexBody K ∧ IsProperTiling K T ∧ L ∈ T ∧ f '' K = L ∧
      ∀ B : Set (EuclideanSpace ℝ (Fin 1)),
        affineDim B = Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1 →
        intrinsicFrontier ℝ B = ∅ := by
  let seg (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x | ∀ i, (![a] i) ≤ x i ∧ x i ≤ (![b] i)}
  have hseg_eq (a b : ℝ) : seg a b = {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} := by
    ext x; simp [seg]
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 2}
  let L : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  let R : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 ≤ x 0 ∧ x 0 ≤ 2}
  have hK : IsConvexBody K := by
    change IsConvexBody {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 2}
    rw [← hseg_eq 0 2]; exact isConvexBody_box ![0] ![2] (by simp)
  have hL : IsConvexBody L := by
    change IsConvexBody {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1}
    rw [← hseg_eq 0 1]; exact isConvexBody_box ![0] ![1] (by simp)
  have hR : IsConvexBody R := by
    change IsConvexBody {x : EuclideanSpace ℝ (Fin 1) | 1 ≤ x 0 ∧ x 0 ≤ 2}
    rw [← hseg_eq 1 2]; exact isConvexBody_box ![1] ![2] (by simp)
  have hproj_ne : (EuclideanSpace.proj 0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) ≠ 0 :=
    fun h0 ↦ by simpa using DFunLike.congr_fun h0 (EuclideanSpace.single 0 (1 : ℝ))
  have hdisj : Disjoint (interior L) (interior R) := disjoint_left.mpr fun y hyL hyR ↦ by
    have h1 := interior_mono (s := L) (t := (EuclideanSpace.proj 0).supportingHalfspace 1)
      (fun z (hz : z ∈ L) ↦ hz.2) hyL
    rw [ContinuousLinearMap.interior_supportingHalfspace hproj_ne] at h1
    have h2 := interior_mono (s := R) (t := (-EuclideanSpace.proj 0).supportingHalfspace (-1))
      (fun z (hz : z ∈ R) ↦ by change -(z 0) ≤ -1; linarith [hz.1]) hyR
    rw [ContinuousLinearMap.interior_supportingHalfspace (neg_ne_zero.mpr hproj_ne)] at h2
    change y 0 < 1 at h1; change -(y 0) < -1 at h2; linarith
  have hLR_ne : L ≠ R := fun heq ↦ by
    obtain ⟨y, hy⟩ := hL.nonempty_interior; exact disjoint_left.mp hdisj hy (heq ▸ hy)
  let T : Set (Set (EuclideanSpace ℝ (Fin 1))) := {L, R}
  have hT_til : IsTiling K T := by
    refine ⟨hK, by simp [T], ?_, Subset.antisymm ?_ ?_, ?_⟩
    · rintro P (rfl | rfl) <;> assumption
    · rintro y ⟨P, (rfl | rfl), hyP⟩
      · exact ⟨hyP.1, hyP.2.trans (by norm_num)⟩
      · exact ⟨by linarith [hyP.1], hyP.2⟩
    · intro y hyK
      rcases le_total (y 0) 1 with hle | hge
      · exact ⟨L, by simp [T], hyK.1, hle⟩
      · exact ⟨R, by simp [T], hge, hyK.2⟩
    · rintro P (rfl | rfl) Q (rfl | rfl) hne
      all_goals first | exact (hne rfl).elim | exact hdisj | exact hdisj.symm
  have hT_prop : IsProperTiling K T := ⟨hT_til, by rw [ncard_pair hLR_ne]⟩
  have hr_half : (0 : ℝ) < 1 / 2 := by norm_num
  let f : EuclideanSpace ℝ (Fin 1) ≃ᵈ EuclideanSpace ℝ (Fin 1) := homothetyDilation 0 hr_half
  have hfK : f '' K = L := by
    ext y; refine ⟨?_, fun hy ↦ ⟨(2 : ℝ) • y, ?_, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      change 0 ≤ (0 + (1 / 2 : ℝ) • (x - 0)) 0 ∧ (0 + (1 / 2 : ℝ) • (x - 0)) 0 ≤ 1
      simp only [zero_add, sub_zero, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · change 0 ≤ ((2 : ℝ) • y) 0 ∧ ((2 : ℝ) • y) 0 ≤ 2
      simp only [PiLp.smul_apply, smul_eq_mul]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · refine PiLp.ext fun i ↦ ?_; rw [Fin.eq_zero i]
      change (0 + (1 / 2 : ℝ) • ((2 : ℝ) • y - 0)) 0 = y 0
      simp only [zero_add, sub_zero, PiLp.smul_apply, smul_eq_mul]; ring
  refine ⟨K, L, T, f, hK, hT_prop, by simp [T], hfK, fun B hdimB ↦ ?_⟩
  rw [finrank_euclideanSpace_fin] at hdimB
  have hsub : B.Subsingleton := affineDim_eq_zero_iff_subsingleton.mp hdimB
  rcases B.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · exact intrinsicFrontier_empty
  · have hBeq : B = {b} := Subset.antisymm (fun z hz ↦ mem_singleton_iff.mpr (hsub hz hb))
      (singleton_subset_iff.mpr hb)
    rw [hBeq]
    exact intrinsicFrontier_singleton b

end Benchmarks

end Papers.arxiv_1011_4651
