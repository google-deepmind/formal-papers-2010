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

public import Papers.arxiv_1011_2039.Defs
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polytope Vertices, Dimension, Simpliciality, and Facets

Formalization of the polyhedral geometry of the slice polytopes
`[[a₁,…,aₛ], [b₁,…,bₜ]]ₘ` (`slicePolytope`) and `Lₖ⁻` (`specialSlicePolytope`):

1. **Vertex sets**: `sliceVertices m a b` and `specialSliceVertices m k` consisting of
   `{e_{bⱼ}} ∪ {M_{aᵢ,bⱼ}}`.
2. **Vertex representation, extreme points, and vertex count**:
   `convexHull_sliceVertices_eq`, `extremePoints_slicePolytope`, `card_sliceVertices`,
   and their specializations `convexHull_specialSliceVertices_eq`,
   `extremePoints_specialSlicePolytope`, `card_specialSliceVertices`.
3. **Affine dimension and simpliciality**: `finrank_vectorSpan_slicePolytope` showing
   `dim([[a₁,…,aₛ], [b₁,…,bₜ]]ₘ) = s + t - 1`, `affineIndependent_sliceVertices_iff` showing
   simpliciality iff `s = 0 ∨ t = 1`, and `affineIndependent_specialSliceVertices_iff`
   showing `Lₖ⁻` is simplicial iff `k = 0 ∨ k = m - 1`.
4. **Facets and separation of `M_{a₁,b₁}`**: `isPolytope_slicePolytope`, `coordFacet`,
   `hyperplaneFacet`, `isFacet_coordFacet`, `isFacet_hyperplaneFacet`,
   `isFacet_slicePolytope_iff`, and `facets_not_mem_midpoint` classifying all `s + t + 1`
   facets (`Convex.IsFacet`) and proving that precisely the two facets deleting `a₁` or `b₁`
   omit `M_{a₁,b₁}`.

## Main declarations

- `Papers.arxiv_1011_2039.sliceVertices`, `Papers.arxiv_1011_2039.specialSliceVertices`.
- `Papers.arxiv_1011_2039.convexHull_sliceVertices_eq`,
  `Papers.arxiv_1011_2039.extremePoints_slicePolytope`,
  `Papers.arxiv_1011_2039.card_sliceVertices`.
- `Papers.arxiv_1011_2039.convexHull_specialSliceVertices_eq`,
  `Papers.arxiv_1011_2039.extremePoints_specialSlicePolytope`,
  `Papers.arxiv_1011_2039.card_specialSliceVertices`.
- `Papers.arxiv_1011_2039.finrank_vectorSpan_slicePolytope`,
  `Papers.arxiv_1011_2039.affineIndependent_sliceVertices_iff`,
  `Papers.arxiv_1011_2039.affineIndependent_specialSliceVertices_iff`.
- `Papers.arxiv_1011_2039.isPolytope_slicePolytope`,
  `Papers.arxiv_1011_2039.coordFacet`, `Papers.arxiv_1011_2039.hyperplaneFacet`,
  `Papers.arxiv_1011_2039.isFacet_coordFacet`,
  `Papers.arxiv_1011_2039.isFacet_hyperplaneFacet`,
  `Papers.arxiv_1011_2039.isFacet_slicePolytope_iff`,
  `Papers.arxiv_1011_2039.facet_list_nodup_and_length`,
  `Papers.arxiv_1011_2039.facets_not_mem_midpoint`.

## Source correspondence

Corresponds to `yaoyong.tex`, Section 2.2 (`yaoyong.tex:380-529`):
- Lemma 2.1 (`\label{lem2}`, `yaoyong.tex:391-395`): `convexHull_specialSliceVertices_eq`,
  `extremePoints_specialSlicePolytope`, `card_specialSliceVertices`.
- Lemma 2.2 (`\label{lem3}`, `yaoyong.tex:426-432`): `convexHull_sliceVertices_eq`,
  `extremePoints_slicePolytope`, `card_sliceVertices`.
- Lemma 2.3 (`\label{lem4}`, `yaoyong.tex:440-442`): `affineIndependent_specialSliceVertices_iff`.
- Lemma 2.4 (`\label{lem5}`, `yaoyong.tex:465-469`): `affineIndependent_sliceVertices_iff`.
- Lemma 2.5 (`\label{lem6}`, `yaoyong.tex:472-475`): `finrank_vectorSpan_slicePolytope`.
- Lemma 2.6 (`\label{lem7}`, `yaoyong.tex:481-491`): `isPolytope_slicePolytope`, `coordFacet`,
  `hyperplaneFacet`, `coordFacet_head_left`, `coordFacet_head_right`, `isFacet_coordFacet`,
  `isFacet_hyperplaneFacet`, `isFacet_slicePolytope_iff`, `facet_list_nodup_and_length`,
  `facets_not_mem_midpoint`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1011_2039

open Set

/-! ### Vertex sets of `slicePolytope` and `specialSlicePolytope` -/

section VertexSets

/-- The finite set of extreme vertices `{e_{bⱼ}} ∪ {M_{aᵢ,bⱼ}}` of `slicePolytope m a b`. -/
def sliceVertices (m : ℕ) (a b : List (Fin m)) : Finset (Fin m → ℝ) :=
  (b.toFinset.image stdVertex) ∪
    ((a.toFinset ×ˢ b.toFinset).image fun p ↦ edgeMidpoint p.1 p.2)

/-- Definitional unfolding of `sliceVertices`. -/
theorem sliceVertices_def (m : ℕ) (a b : List (Fin m)) :
    sliceVertices m a b =
      (b.toFinset.image stdVertex) ∪
        ((a.toFinset ×ˢ b.toFinset).image fun p ↦ edgeMidpoint p.1 p.2) :=
  rfl

/-- Membership characterization for `sliceVertices`. -/
@[simp]
theorem mem_sliceVertices_iff {m : ℕ} {a b : List (Fin m)} {v : Fin m → ℝ} :
    v ∈ sliceVertices m a b ↔
      (∃ j ∈ b, v = stdVertex j) ∨ (∃ i ∈ a, ∃ j ∈ b, v = edgeMidpoint i j) := by
  simp only [sliceVertices_def, Finset.mem_union, Finset.mem_image, Finset.mem_product,
    List.mem_toFinset, Prod.exists]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨i, j, ⟨hi, hj⟩, rfl⟩)
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨i, hi, j, hj, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr ⟨i, j, ⟨hi, hj⟩, rfl⟩

/-- Every element of `sliceVertices m a b` belongs to `slicePolytope m a b` when `a` and `b` are
disjoint. -/
theorem sliceVertices_subset_slicePolytope {m : ℕ} {a b : List (Fin m)}
    (hdisj : List.Disjoint a b) :
    (sliceVertices m a b : Set (Fin m → ℝ)) ⊆ slicePolytope m a b := by
  intro v hv
  rcases mem_sliceVertices_iff.mp hv with ⟨j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
  · exact stdVertex_mem_slicePolytope hdisj hj
  · exact edgeMidpoint_mem_slicePolytope hdisj hi hj

/-- The finite set of extreme vertices of `specialSlicePolytope m k` (`Lₖ⁻`). -/
def specialSliceVertices (m k : ℕ) : Finset (Fin m → ℝ) :=
  sliceVertices m ((List.finRange m).take k) ((List.finRange m).drop k)

/-- Definitional unfolding of `specialSliceVertices`. -/
theorem specialSliceVertices_def (m k : ℕ) :
    specialSliceVertices m k =
      sliceVertices m ((List.finRange m).take k) ((List.finRange m).drop k) :=
  rfl

end VertexSets

/-! ### Convex hull representation, extreme points, and vertex cardinality -/

section HullAndExtreme

private theorem coord_nonneg_of_mem_slicePolytope {m : ℕ} {a b : List (Fin m)}
    {y : Fin m → ℝ} (hy : y ∈ slicePolytope m a b) (u : Fin m) :
    0 ≤ y u :=
  hy.1.1 u

private theorem sum_eq_one_of_mem_slicePolytope {m : ℕ} {a b : List (Fin m)}
    {y : Fin m → ℝ} (hy : y ∈ slicePolytope m a b) :
    ∑ u : Fin m, y u = 1 :=
  hy.1.2

private theorem coord_le_one_of_mem_slicePolytope {m : ℕ} {a b : List (Fin m)}
    {y : Fin m → ℝ} (hy : y ∈ slicePolytope m a b) (u : Fin m) :
    y u ≤ 1 := by
  have hle : y u ≤ ∑ v : Fin m, y v :=
    Finset.single_le_sum (fun v _ ↦ coord_nonneg_of_mem_slicePolytope hy v) (Finset.mem_univ u)
  linarith [sum_eq_one_of_mem_slicePolytope hy]

private theorem sum_blocks_eq_one {m : ℕ} {a b : List (Fin m)}
    (hdisj : List.Disjoint a b) {y : Fin m → ℝ} (hy : y ∈ slicePolytope m a b) :
    (∑ i ∈ a.toFinset, y i) + (∑ j ∈ b.toFinset, y j) = 1 := by
  have hdisj' : Disjoint a.toFinset b.toFinset := by
    rw [Finset.disjoint_left]
    intro u hua hub
    exact hdisj (List.mem_toFinset.mp hua) (List.mem_toFinset.mp hub)
  rw [← Finset.sum_union hdisj']
  have huniv : ∑ u ∈ (Finset.univ : Finset (Fin m)), y u =
      ∑ u ∈ a.toFinset ∪ b.toFinset, y u := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro u _ hu
    simp only [Finset.mem_union, List.mem_toFinset, not_or] at hu
    exact hy.2.2 u hu.1 hu.2
  rw [← huniv]
  exact sum_eq_one_of_mem_slicePolytope hy

private theorem eq_stdVertex_of_coord_eq_one {m : ℕ} {a b : List (Fin m)}
    {y : Fin m → ℝ} (hy : y ∈ slicePolytope m a b) {j : Fin m} (hj : y j = 1) :
    y = stdVertex j := by
  have hsum0 : ∑ u ∈ Finset.univ.erase j, y u = 0 := by
    have h := Finset.add_sum_erase Finset.univ y (Finset.mem_univ j)
    linarith [sum_eq_one_of_mem_slicePolytope hy]
  have hzero : ∀ u ∈ Finset.univ.erase j, y u = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ coord_nonneg_of_mem_slicePolytope hy u).mp hsum0
  ext u
  by_cases huj : u = j
  · subst huj
    simp [hj]
  · simp [huj, hzero u (Finset.mem_erase.mpr ⟨huj, Finset.mem_univ u⟩)]

private theorem eq_edgeMidpoint_of_coords_eq_half {m : ℕ} {a b : List (Fin m)}
    {y : Fin m → ℝ} (hy : y ∈ slicePolytope m a b) {i j : Fin m} (hij : i ≠ j)
    (hi : y i = 1 / 2) (hj : y j = 1 / 2) :
    y = edgeMidpoint i j := by
  have hsum0 : ∑ u ∈ (Finset.univ.erase j).erase i, y u = 0 := by
    have h1 := Finset.add_sum_erase Finset.univ y (Finset.mem_univ j)
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase j) y hi_mem
    linarith [sum_eq_one_of_mem_slicePolytope hy]
  have hzero : ∀ u ∈ (Finset.univ.erase j).erase i, y u = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ coord_nonneg_of_mem_slicePolytope hy u).mp hsum0
  ext u
  by_cases hui : u = i
  · subst hui
    simp [hi, hij]
  · by_cases huj : u = j
    · subst huj
      simp [hj, hij.symm]
    · have humem : u ∈ (Finset.univ.erase j).erase i :=
        Finset.mem_erase.mpr ⟨hui, Finset.mem_erase.mpr ⟨huj, Finset.mem_univ u⟩⟩
      simp [hui, huj, hzero u humem]

/-- Every point of `slicePolytope m a b` is the convex hull of `sliceVertices m a b`. -/
theorem convexHull_sliceVertices_eq {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) :
    convexHull ℝ (sliceVertices m a b : Set (Fin m → ℝ)) = slicePolytope m a b := by
  refine Set.Subset.antisymm
    (convexHull_min (sliceVertices_subset_slicePolytope hval.2.2.1) (convex_slicePolytope m a b))
    ?_
  intro y hy
  set S_a : ℝ := ∑ i ∈ a.toFinset, y i
  set S_b : ℝ := ∑ j ∈ b.toFinset, y j
  have hsum1 : S_a + S_b = 1 := sum_blocks_eq_one hval.2.2.1 hy
  have hle : S_a ≤ S_b := sub_nonpos.mp hy.2.1
  have hSb_half : 1 / 2 ≤ S_b := by linarith
  have hSb_pos : 0 < S_b := by linarith
  have hSb_ne : S_b ≠ 0 := hSb_pos.ne'
  have hdiff_nonneg : 0 ≤ S_b - S_a := sub_nonneg.mpr hle
  let ι := (b.toFinset : Type _) ⊕ (a.toFinset ×ˢ b.toFinset : Type _)
  let w : ι → ℝ := Sum.elim
    (fun j ↦ y j.1 / S_b * (S_b - S_a))
    (fun p ↦ 2 * y p.1.1 * y p.1.2 / S_b)
  let z : ι → (Fin m → ℝ) := Sum.elim
    (fun j ↦ stdVertex j.1)
    (fun p ↦ edgeMidpoint p.1.1 p.1.2)
  have hw_nonneg : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ w k := by
    rintro (j | p) _
    · exact mul_nonneg (div_nonneg (coord_nonneg_of_mem_slicePolytope hy j.1) hSb_pos.le)
        hdiff_nonneg
    · refine div_nonneg ?_ hSb_pos.le
      exact mul_nonneg (mul_nonneg (by norm_num) (coord_nonneg_of_mem_slicePolytope hy p.1.1))
        (coord_nonneg_of_mem_slicePolytope hy p.1.2)
  have hw_sum : ∑ k : ι, w k = 1 := by
    rw [Fintype.sum_sum_type]
    have hs1 : ∑ j : b.toFinset, y j.1 / S_b * (S_b - S_a) = S_b - S_a := by
      rw [Finset.sum_coe_sort b.toFinset (fun j ↦ y j / S_b * (S_b - S_a)),
        ← Finset.sum_mul, ← Finset.sum_div]
      change S_b / S_b * (S_b - S_a) = S_b - S_a
      rw [div_self hSb_ne, one_mul]
    have hs2 : ∑ p : a.toFinset ×ˢ b.toFinset, 2 * y p.1.1 * y p.1.2 / S_b = 2 * S_a := by
      rw [Finset.sum_coe_sort (a.toFinset ×ˢ b.toFinset)
        (fun p ↦ 2 * y p.1 * y p.2 / S_b), Finset.sum_product]
      have hfactor : ∑ i ∈ a.toFinset, ∑ j ∈ b.toFinset, 2 * y i * y j / S_b =
          2 * S_a * S_b / S_b := by
        simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul]
        rw [← Finset.mul_sum]
      rw [hfactor, mul_div_cancel_right₀ _ hSb_ne]
    change (∑ j : b.toFinset, y j.1 / S_b * (S_b - S_a)) +
      (∑ p : a.toFinset ×ˢ b.toFinset, 2 * y p.1.1 * y p.1.2 / S_b) = 1
    rw [hs1, hs2]
    linarith
  have hz_mem : ∀ k ∈ (Finset.univ : Finset ι),
      z k ∈ convexHull ℝ (sliceVertices m a b : Set (Fin m → ℝ)) := by
    rintro (j | p) _
    · refine subset_convexHull ℝ _ ?_
      exact Finset.mem_coe.mpr (mem_sliceVertices_iff.mpr
        (Or.inl ⟨j.1, List.mem_toFinset.mp j.2, rfl⟩))
    · refine subset_convexHull ℝ _ ?_
      rcases Finset.mem_product.mp p.2 with ⟨hp1, hp2⟩
      exact Finset.mem_coe.mpr (mem_sliceVertices_iff.mpr
        (Or.inr ⟨p.1.1, List.mem_toFinset.mp hp1, p.1.2, List.mem_toFinset.mp hp2, rfl⟩))
  have hcomb : ∑ k : ι, w k • z k = y := by
    ext u
    rw [Finset.sum_apply, Fintype.sum_sum_type]
    have ht1 : ∑ j : b.toFinset, (w (Sum.inl j) • z (Sum.inl j)) u =
        if u ∈ b.toFinset then y u / S_b * (S_b - S_a) else 0 := by
      simp only [w, z, Sum.elim_inl, Pi.smul_apply, stdVertex_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_coe_sort b.toFinset
        (fun j ↦ if u = j then y j / S_b * (S_b - S_a) else 0)]
      simp only [Finset.sum_ite_eq]
    have ht2 : ∑ p : a.toFinset ×ˢ b.toFinset, (w (Sum.inr p) • z (Sum.inr p)) u =
        (if u ∈ a.toFinset then y u else 0) +
          S_a * (if u ∈ b.toFinset then y u else 0) / S_b := by
      simp only [w, z, Sum.elim_inr, Pi.smul_apply, edgeMidpoint_apply, smul_eq_mul]
      rw [Finset.sum_coe_sort (a.toFinset ×ˢ b.toFinset)
        (fun p ↦ (2 * y p.1 * y p.2 / S_b) *
          (((if u = p.1 then (1 : ℝ) else 0) + (if u = p.2 then 1 else 0)) / 2)),
        Finset.sum_product]
      have hsplit : ∀ i ∈ a.toFinset, ∀ j ∈ b.toFinset,
          (2 * y i * y j / S_b) *
              (((if u = i then (1 : ℝ) else 0) + (if u = j then 1 else 0)) / 2) =
            (if u = i then y i * y j / S_b else 0) +
              (if u = j then y i * y j / S_b else 0) := by
        intro i _ j _
        split_ifs <;> ring
      have hsum_eq : ∑ i ∈ a.toFinset, ∑ j ∈ b.toFinset,
          (2 * y i * y j / S_b) *
              (((if u = i then (1 : ℝ) else 0) + (if u = j then 1 else 0)) / 2) =
          (∑ i ∈ a.toFinset, ∑ j ∈ b.toFinset, if u = i then y i * y j / S_b else 0) +
            (∑ i ∈ a.toFinset, ∑ j ∈ b.toFinset, if u = j then y i * y j / S_b else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ hsplit i hi j hj
      rw [hsum_eq]
      have hp1 : (∑ i ∈ a.toFinset, ∑ j ∈ b.toFinset, if u = i then y i * y j / S_b else 0) =
          if u ∈ a.toFinset then y u else 0 := by
        by_cases hua : u ∈ a.toFinset
        · simp only [hua, ↓reduceIte]
          have hrow : ∀ i ∈ a.toFinset,
              (∑ j ∈ b.toFinset, if u = i then y i * y j / S_b else 0) =
                if i = u then y u else 0 := by
            intro i _
            by_cases hiu : i = u
            · subst hiu
              simp only [↓reduceIte, ← Finset.sum_div, ← Finset.mul_sum]
              change y i * S_b / S_b = y i
              rw [mul_div_cancel_right₀ _ hSb_ne]
            · simp [hiu, Ne.symm hiu]
          rw [Finset.sum_congr rfl hrow, Finset.sum_ite_eq' a.toFinset u,
            ite_eq_left_iff.mpr (fun h ↦ absurd hua h)]
        · simp only [hua, ↓reduceIte]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hui : u ≠ i := fun h ↦ hua (h ▸ hi)
          simp [hui]
      have hp2 : (∑ i ∈ a.toFinset, ∑ j ∈ b.toFinset, if u = j then y i * y j / S_b else 0) =
          S_a * (if u ∈ b.toFinset then y u else 0) / S_b := by
        have hcol : ∀ i ∈ a.toFinset,
            (∑ j ∈ b.toFinset, if u = j then y i * y j / S_b else 0) =
              y i * (if u ∈ b.toFinset then y u else 0) / S_b := by
          intro i _
          rw [Finset.sum_ite_eq]
          by_cases hub : u ∈ b.toFinset <;> simp [hub]
        rw [Finset.sum_congr rfl hcol, ← Finset.sum_div, ← Finset.sum_mul]
      rw [hp1, hp2]
    rw [ht1, ht2]
    by_cases hua : u ∈ a.toFinset
    · have hub : u ∉ b.toFinset := fun hub ↦
        hval.2.2.1 (List.mem_toFinset.mp hua) (List.mem_toFinset.mp hub)
      simp [hua, hub]
    · by_cases hub : u ∈ b.toFinset
      · simp only [hua, hub, ↓reduceIte, zero_add]
        have hcalc : y u / S_b * (S_b - S_a) + S_a * y u / S_b = y u * (S_b / S_b) := by ring
        rw [hcalc, div_self hSb_ne, mul_one]
      · simp only [List.mem_toFinset] at hua hub
        simp [hua, hub, hy.2.2 u hua hub]
  rw [← hcomb]
  exact (convex_convexHull ℝ _).sum_mem hw_nonneg hw_sum hz_mem

/-- The extreme points of `slicePolytope m a b` are precisely `sliceVertices m a b`. -/
theorem extremePoints_slicePolytope {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) :
    extremePoints ℝ (slicePolytope m a b) = (sliceVertices m a b : Set (Fin m → ℝ)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← convexHull_sliceVertices_eq hval]
    exact extremePoints_convexHull_subset
  · intro v hv
    rw [mem_extremePoints_iff_left]
    refine ⟨sliceVertices_subset_slicePolytope hval.2.2.1 hv, ?_⟩
    intro x₁ hx₁ x₂ hx₂ hvseg
    rw [openSegment_eq_image₂] at hvseg
    rcases hvseg with ⟨⟨c, d⟩, ⟨hc, hd, hcd⟩, hcomb⟩
    rcases mem_sliceVertices_iff.mp (Finset.mem_coe.mp hv) with
      ⟨j, _, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
    · have hj1 : x₁ j ≤ 1 := coord_le_one_of_mem_slicePolytope hx₁ j
      have hj2 : x₂ j ≤ 1 := coord_le_one_of_mem_slicePolytope hx₂ j
      have hcoord : c * x₁ j + d * x₂ j = 1 := by
        simpa [stdVertex_apply] using congr_fun hcomb j
      have hx1j : x₁ j = 1 := by nlinarith
      exact eq_stdVertex_of_coord_eq_one hx₁ hx1j
    · have hij : i ≠ j := fun h ↦ hval.2.2.1 (h ▸ hi) hj
      have hhalf_bound : ∀ y ∈ slicePolytope m a b, y i ≤ 1 / 2 := by
        intro y hy
        have h1 : y i ≤ ∑ u ∈ a.toFinset, y u :=
          Finset.single_le_sum (fun u _ ↦ coord_nonneg_of_mem_slicePolytope hy u)
            (List.mem_toFinset.mpr hi)
        have h2 := sum_blocks_eq_one hval.2.2.1 hy
        have h3 := hy.2.1
        linarith
      have hci : c * x₁ i + d * x₂ i = 1 / 2 := by
        simpa [edgeMidpoint_apply, hij] using congr_fun hcomb i
      have hx1i : x₁ i = 1 / 2 := by nlinarith [hhalf_bound x₁ hx₁, hhalf_bound x₂ hx₂]
      have hx2i : x₂ i = 1 / 2 := by nlinarith [hhalf_bound x₁ hx₁, hhalf_bound x₂ hx₂]
      have hhalf_bound_j : ∀ y ∈ slicePolytope m a b, y i = 1 / 2 → y j ≤ 1 / 2 := by
        intro y hy hyi
        have h1 : 1 / 2 ≤ ∑ u ∈ a.toFinset, y u := hyi ▸
          Finset.single_le_sum (fun u _ ↦ coord_nonneg_of_mem_slicePolytope hy u)
            (List.mem_toFinset.mpr hi)
        have h2 : y j ≤ ∑ u ∈ b.toFinset, y u :=
          Finset.single_le_sum (fun u _ ↦ coord_nonneg_of_mem_slicePolytope hy u)
            (List.mem_toFinset.mpr hj)
        have h3 := sum_blocks_eq_one hval.2.2.1 hy
        linarith
      have hcj : c * x₁ j + d * x₂ j = 1 / 2 := by
        simpa [edgeMidpoint_apply, hij.symm] using congr_fun hcomb j
      have hx1j : x₁ j = 1 / 2 := by
        nlinarith [hhalf_bound_j x₁ hx₁ hx1i, hhalf_bound_j x₂ hx₂ hx2i]
      exact eq_edgeMidpoint_of_coords_eq_half hx₁ hij hx1i hx1j

/-- The number of extreme vertices of `slicePolytope m a b` is `(s + 1) * t`. -/
theorem card_sliceVertices {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) :
    (sliceVertices m a b).card = (a.length + 1) * b.length := by
  have hdisj : Disjoint (b.toFinset.image stdVertex)
      ((a.toFinset ×ˢ b.toFinset).image fun p ↦ edgeMidpoint p.1 p.2) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨j₀, hj₀, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨⟨i, j⟩, hp, hEq⟩
    rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
    have hij : i ≠ j := fun h ↦
      hval.2.2.1 (h ▸ List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
    have hij₀ : i ≠ j₀ := fun h ↦
      hval.2.2.1 (h ▸ List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj₀)
    have hcoord := congr_fun hEq i
    simp only [edgeMidpoint_apply, ↓reduceIte, hij, stdVertex_apply, hij₀] at hcoord
    norm_num at hcoord
  have hinj_mid : Set.InjOn (fun p : Fin m × Fin m ↦ edgeMidpoint p.1 p.2)
      (a.toFinset ×ˢ b.toFinset : Finset (Fin m × Fin m)) := by
    rintro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ hEq
    rcases Finset.mem_coe.mp hp₁ |> Finset.mem_product.mp with ⟨hi₁, hj₁⟩
    rcases Finset.mem_coe.mp hp₂ |> Finset.mem_product.mp with ⟨hi₂, hj₂⟩
    have hij₁ : i₁ ≠ j₁ := fun h ↦
      hval.2.2.1 (h ▸ List.mem_toFinset.mp hi₁) (List.mem_toFinset.mp hj₁)
    have hi₁j₂ : i₁ ≠ j₂ := fun h ↦
      hval.2.2.1 (h ▸ List.mem_toFinset.mp hi₁) (List.mem_toFinset.mp hj₂)
    have hj₁i₂ : j₁ ≠ i₂ := fun h ↦
      hval.2.2.1 (List.mem_toFinset.mp hi₂) (h ▸ List.mem_toFinset.mp hj₁)
    have hci := congr_fun hEq i₁
    simp only [edgeMidpoint_apply, ↓reduceIte, hij₁, hi₁j₂, add_zero] at hci
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      simp [hne] at hci
    have hcj := congr_fun hEq j₁
    simp only [edgeMidpoint_apply, ↓reduceIte, hij₁.symm, hj₁i₂, zero_add] at hcj
    have hj_eq : j₁ = j₂ := by
      by_contra hne
      simp [hne] at hcj
    exact Prod.ext hi_eq hj_eq
  rw [sliceVertices_def, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ stdVertex_injective,
    Finset.card_image_of_injOn hinj_mid, Finset.card_product,
    List.toFinset_card_of_nodup hval.1, List.toFinset_card_of_nodup hval.2.1]
  ring

/-- `specialSlicePolytope m k` is the convex hull of `specialSliceVertices m k`. -/
theorem convexHull_specialSliceVertices_eq {m k : ℕ} (hk : k < m) :
    convexHull ℝ (specialSliceVertices m k : Set (Fin m → ℝ)) = specialSlicePolytope m k :=
  convexHull_sliceVertices_eq (validSliceLists_specialSlice hk)

/-- The extreme points of `specialSlicePolytope m k` are `specialSliceVertices m k`. -/
theorem extremePoints_specialSlicePolytope {m k : ℕ} (hk : k < m) :
    extremePoints ℝ (specialSlicePolytope m k) = (specialSliceVertices m k : Set (Fin m → ℝ)) :=
  extremePoints_slicePolytope (validSliceLists_specialSlice hk)

/-- The number of extreme vertices of `specialSlicePolytope m k` is `(k + 1) * (m - k)`. -/
theorem card_specialSliceVertices {m k : ℕ} (hk : k < m) :
    (specialSliceVertices m k).card = (k + 1) * (m - k) := by
  rw [specialSliceVertices_def, card_sliceVertices (validSliceLists_specialSlice hk),
    List.length_take, List.length_drop, List.length_finRange, Nat.min_eq_left hk.le]

end HullAndExtreme

/-! ### Dimension and simpliciality -/

section DimensionAndSimpliciality

private theorem vectorSpan_slicePolytope_eq_span_cons {m : ℕ} {a b' : List (Fin m)}
    {b₁ : Fin m} (hval : ValidSliceLists m a (b₁ :: b')) :
    vectorSpan ℝ (slicePolytope m a (b₁ :: b')) =
      Submodule.span ℝ ((fun u : Fin m ↦ stdVertex u - stdVertex b₁) ''
        ((a ++ b').toFinset : Set (Fin m))) := by
  have hvs : vectorSpan ℝ (slicePolytope m a (b₁ :: b')) =
      vectorSpan ℝ (sliceVertices m a (b₁ :: b') : Set (Fin m → ℝ)) := by
    rw [← convexHull_sliceVertices_eq hval, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan]
  rw [hvs]
  let S : Set (Fin m → ℝ) := (fun u : Fin m ↦ stdVertex u - stdVertex b₁) ''
    ((a ++ b').toFinset : Set (Fin m))
  have hgen_mem : ∀ u ∈ a ++ b',
      stdVertex u - stdVertex b₁ ∈
        vectorSpan ℝ (sliceVertices m a (b₁ :: b') : Set (Fin m → ℝ)) := by
    intro u hu
    have hb1_mem : stdVertex b₁ ∈ (sliceVertices m a (b₁ :: b') : Set (Fin m → ℝ)) :=
      Finset.mem_coe.mpr (mem_sliceVertices_iff.mpr (Or.inl ⟨b₁, List.mem_cons_self .., rfl⟩))
    rcases List.mem_append.mp hu with hua | hub'
    · have hmid_mem : edgeMidpoint u b₁ ∈ (sliceVertices m a (b₁ :: b') : Set (Fin m → ℝ)) :=
        Finset.mem_coe.mpr (mem_sliceVertices_iff.mpr
          (Or.inr ⟨u, hua, b₁, List.mem_cons_self .., rfl⟩))
      have hvsub : edgeMidpoint u b₁ - stdVertex b₁ ∈
          vectorSpan ℝ (sliceVertices m a (b₁ :: b') : Set (Fin m → ℝ)) :=
        vsub_mem_vectorSpan ℝ hmid_mem hb1_mem
      have hscale : (2 : ℝ) • (edgeMidpoint u b₁ - stdVertex b₁) = stdVertex u - stdVertex b₁ := by
        ext k
        simp only [Pi.smul_apply, Pi.sub_apply, edgeMidpoint_apply, stdVertex_apply, smul_eq_mul]
        ring
      rw [← hscale]
      exact Submodule.smul_mem _ (2 : ℝ) hvsub
    · have hu_mem : stdVertex u ∈ (sliceVertices m a (b₁ :: b') : Set (Fin m → ℝ)) :=
        Finset.mem_coe.mpr (mem_sliceVertices_iff.mpr
          (Or.inl ⟨u, List.mem_cons_of_mem b₁ hub', rfl⟩))
      exact vsub_mem_vectorSpan ℝ hu_mem hb1_mem
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    have hv_span : ∀ v ∈ sliceVertices m a (b₁ :: b'),
        v - stdVertex b₁ ∈ Submodule.span ℝ S := by
      intro v hv
      rcases mem_sliceVertices_iff.mp hv with ⟨j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
      · rcases List.mem_cons.mp hj with hjb1 | hjb'
        · rw [hjb1]
          simp
        · exact Submodule.subset_span ⟨j, Finset.mem_coe.mpr
            (List.mem_toFinset.mpr (List.mem_append_right a hjb')), rfl⟩
      · have hi_span : stdVertex i - stdVertex b₁ ∈ Submodule.span ℝ S :=
          Submodule.subset_span ⟨i, Finset.mem_coe.mpr
            (List.mem_toFinset.mpr (List.mem_append_left b' hi)), rfl⟩
        rcases List.mem_cons.mp hj with hjb1 | hjb'
        · have hmid : edgeMidpoint i b₁ - stdVertex b₁ =
              (1 / 2 : ℝ) • (stdVertex i - stdVertex b₁) := by
            ext k
            simp only [Pi.smul_apply, Pi.sub_apply, edgeMidpoint_apply, stdVertex_apply,
              smul_eq_mul]
            ring
          rw [hjb1, hmid]
          exact Submodule.smul_mem _ (1 / 2 : ℝ) hi_span
        · have hj_span : stdVertex j - stdVertex b₁ ∈ Submodule.span ℝ S :=
            Submodule.subset_span ⟨j, Finset.mem_coe.mpr
              (List.mem_toFinset.mpr (List.mem_append_right a hjb')), rfl⟩
          have hmid : edgeMidpoint i j - stdVertex b₁ =
              (1 / 2 : ℝ) • (stdVertex i - stdVertex b₁) +
                (1 / 2 : ℝ) • (stdVertex j - stdVertex b₁) := by
            ext k
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, edgeMidpoint_apply,
              stdVertex_apply, smul_eq_mul]
            ring
          rw [hmid]
          exact Submodule.add_mem _ (Submodule.smul_mem _ (1 / 2 : ℝ) hi_span)
            (Submodule.smul_mem _ (1 / 2 : ℝ) hj_span)
    have hdiff : v₁ -ᵥ v₂ = (v₁ - stdVertex b₁) - (v₂ - stdVertex b₁) := by
      simp [vsub_eq_sub]
    dsimp only
    rw [hdiff]
    exact Submodule.sub_mem _ (hv_span v₁ hv₁) (hv_span v₂ hv₂)
  · rintro _ ⟨u, hu, rfl⟩
    exact hgen_mem u (List.mem_toFinset.mp (Finset.mem_coe.mp hu))

/-- The affine dimension (`Module.finrank ℝ (vectorSpan ℝ _)`) of `slicePolytope m a b` is
`a.length + b.length - 1`. -/
theorem finrank_vectorSpan_slicePolytope {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) :
    Module.finrank ℝ (vectorSpan ℝ (slicePolytope m a b)) = a.length + b.length - 1 := by
  cases b with
  | nil => exact absurd rfl hval.2.2.2
  | cons b₁ b' =>
    have hnodup_ab' : (a ++ b').Nodup := by
      rw [List.nodup_append]
      exact ⟨hval.1, (List.nodup_cons.mp hval.2.1).2, fun x hxa y hxb' hxy ↦
        hval.2.2.1 (hxy ▸ hxa) (List.mem_cons_of_mem b₁ hxb')⟩
    have hb1_not_mem : b₁ ∉ a ++ b' := by
      rw [List.mem_append, not_or]
      exact ⟨fun h ↦ hval.2.2.1 h (List.mem_cons_self ..), (List.nodup_cons.mp hval.2.1).1⟩
    let f : Fin m → (Fin m → ℝ) := fun u ↦ stdVertex u - stdVertex b₁
    have hinj : Set.InjOn f ((a ++ b').toFinset : Set (Fin m)) := by
      intro u₁ hu₁ u₂ hu₂ hEq
      have hu₁b₁ : u₁ ≠ b₁ := fun h ↦ hb1_not_mem (h ▸ List.mem_toFinset.mp hu₁)
      have hc := congr_fun hEq u₁
      simp only [f, Pi.sub_apply, stdVertex_apply, ↓reduceIte, hu₁b₁] at hc
      by_contra hne
      simp [hne] at hc
    have hlin : LinearIndependent ℝ (fun u : (a ++ b').toFinset ↦ f u.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc u₀
      have hu₀b₁ : u₀.1 ≠ b₁ := fun h ↦ hb1_not_mem (h ▸ List.mem_toFinset.mp u₀.2)
      have heval := congr_fun hc u₀.1
      rw [Finset.sum_apply] at heval
      simp only [f, Pi.smul_apply, Pi.sub_apply, stdVertex_apply, hu₀b₁, ↓reduceIte, sub_zero,
        smul_eq_mul, mul_ite, mul_one, mul_zero, ← Subtype.ext_iff, Pi.zero_apply] at heval
      rw [Finset.sum_ite_eq Finset.univ u₀ c,
        ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ u₀) h)] at heval
      exact heval
    have hlin_set : LinearIndepOn ℝ id (f '' ((a ++ b').toFinset : Set (Fin m))) := by
      have hrange : Set.range (fun u : (a ++ b').toFinset ↦ f u.1) =
          f '' ((a ++ b').toFinset : Set (Fin m)) := by
        ext x
        simp
      rw [← hrange]
      exact hlin.linearIndepOn_id
    rw [vectorSpan_slicePolytope_eq_span_cons hval, finrank_span_set_eq_card hlin_set,
      Set.toFinset_image, Finset.toFinset_coe, Finset.card_image_of_injOn hinj,
      List.toFinset_card_of_nodup hnodup_ab', List.length_append, List.length_cons]
    omega

/-- `slicePolytope m a b` is a simplex (its vertices are affinely independent) if and only if
`a = []` (`s = 0`) or `b.length = 1` (`t = 1`). -/
theorem affineIndependent_sliceVertices_iff {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) :
    AffineIndependent ℝ (fun v : sliceVertices m a b ↦ (v : Fin m → ℝ)) ↔
      a = [] ∨ b.length = 1 := by
  let p : sliceVertices m a b → (Fin m → ℝ) := fun v ↦ (v : Fin m → ℝ)
  have hrange : Set.range p = (sliceVertices m a b : Set (Fin m → ℝ)) := Subtype.range_coe
  have hvs : vectorSpan ℝ (Set.range p) = vectorSpan ℝ (slicePolytope m a b) := by
    rw [hrange]
    symm
    rw [← convexHull_sliceVertices_eq hval, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan]
  have hb_pos : 1 ≤ b.length := List.length_pos_of_ne_nil hval.2.2.2
  have hcard : Fintype.card (sliceVertices m a b) = ((a.length + 1) * b.length - 1) + 1 := by
    rw [Fintype.card_coe, card_sliceVertices hval]
    have hpos : 1 ≤ (a.length + 1) * b.length := Nat.mul_pos (Nat.succ_pos _) hb_pos
    omega
  rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ p hcard, hvs,
    finrank_vectorSpan_slicePolytope hval]
  have hsum_pos : 1 ≤ a.length + b.length := by omega
  have hprod_pos : 1 ≤ (a.length + 1) * b.length := Nat.mul_pos (Nat.succ_pos _) hb_pos
  constructor
  · intro hEq
    have hmul : a.length + b.length = (a.length + 1) * b.length := by omega
    have hmul' : a.length * 1 = a.length * b.length := by
      have : (a.length + 1) * b.length = a.length * b.length + b.length := by ring
      omega
    by_cases ha0 : a.length = 0
    · exact Or.inl (List.eq_nil_of_length_eq_zero ha0)
    · exact Or.inr ((Nat.mul_right_inj ha0).mp hmul').symm
  · rintro (rfl | hb1)
    · simp
    · simp [hb1]

/-- `specialSlicePolytope m k` (`Lₖ⁻`) is a simplex if and only if `k = 0` or `k = m - 1`. -/
theorem affineIndependent_specialSliceVertices_iff {m k : ℕ} (hm : 2 ≤ m) (hk : k < m) :
    AffineIndependent ℝ (fun v : specialSliceVertices m k ↦ (v : Fin m → ℝ)) ↔
      k = 0 ∨ k = m - 1 := by
  rw [specialSliceVertices_def,
    affineIndependent_sliceVertices_iff (validSliceLists_specialSlice hk),
    ← List.length_eq_zero_iff, List.length_take, List.length_drop, List.length_finRange,
    Nat.min_eq_left hk.le]
  omega

end DimensionAndSimpliciality

/-! ### Facets of `slicePolytope` and separation of `M_{a₁,b₁}` -/

section Facets

/-- The coordinate facet `{y ∈ slicePolytope m a b | y u = 0}` corresponding to `u ∈ a ++ b`. -/
def coordFacet (m : ℕ) (a b : List (Fin m)) (u : Fin m) : Set (Fin m → ℝ) :=
  {y ∈ slicePolytope m a b | y u = 0}

/-- Definitional unfolding of `coordFacet`. -/
theorem coordFacet_def (m : ℕ) (a b : List (Fin m)) (u : Fin m) :
    coordFacet m a b u = {y ∈ slicePolytope m a b | y u = 0} :=
  rfl

/-- Membership characterization for `coordFacet`. -/
@[simp]
theorem mem_coordFacet_iff {m : ℕ} {a b : List (Fin m)} {u : Fin m} {y : Fin m → ℝ} :
    y ∈ coordFacet m a b u ↔ y ∈ slicePolytope m a b ∧ y u = 0 :=
  Iff.rfl

/-- The hyperplane facet `{y ∈ slicePolytope m a b | ∑_{i ∈ a} yᵢ - ∑_{j ∈ b} yⱼ = 0}` cut out
by equality in the defining half-space constraint. -/
def hyperplaneFacet (m : ℕ) (a b : List (Fin m)) : Set (Fin m → ℝ) :=
  {y ∈ slicePolytope m a b | (∑ i ∈ a.toFinset, y i) - (∑ j ∈ b.toFinset, y j) = 0}

/-- Definitional unfolding of `hyperplaneFacet`. -/
theorem hyperplaneFacet_def (m : ℕ) (a b : List (Fin m)) :
    hyperplaneFacet m a b =
      {y ∈ slicePolytope m a b | (∑ i ∈ a.toFinset, y i) - (∑ j ∈ b.toFinset, y j) = 0} :=
  rfl

/-- Membership characterization for `hyperplaneFacet`. -/
@[simp]
theorem mem_hyperplaneFacet_iff {m : ℕ} {a b : List (Fin m)} {y : Fin m → ℝ} :
    y ∈ hyperplaneFacet m a b ↔
      y ∈ slicePolytope m a b ∧ (∑ i ∈ a.toFinset, y i) - (∑ j ∈ b.toFinset, y j) = 0 :=
  Iff.rfl

/-- Deleting `a₁` from `(a₁ :: a', b₁ :: b')` identifies `coordFacet m (a₁ :: a') (b₁ :: b') a₁`
with `slicePolytope m a' (b₁ :: b')`. -/
theorem coordFacet_head_left {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) :
    coordFacet m (a₁ :: a') (b₁ :: b') a₁ = slicePolytope m a' (b₁ :: b') := by
  have ha1_not_a' : a₁ ∉ a' := (List.nodup_cons.mp hval.1).1
  have ha1_not_b : a₁ ∉ b₁ :: b' := fun h ↦ hval.2.2.1 (List.mem_cons_self ..) h
  have hsum_eq : ∀ y : Fin m → ℝ, y a₁ = 0 →
      (∑ i ∈ (a₁ :: a').toFinset, y i) = ∑ i ∈ a'.toFinset, y i := by
    intro y hya1
    rw [List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp ha1_not_a'), hya1, zero_add]
  ext y
  simp only [mem_coordFacet_iff, mem_slicePolytope_iff]
  constructor
  · rintro ⟨⟨hsimp, hle, hsupp⟩, hya1⟩
    refine ⟨hsimp, ?_, ?_⟩
    · rwa [← hsum_eq y hya1]
    · intro k hka' hkb
      by_cases hka1 : k = a₁
      · exact hka1 ▸ hya1
      · exact hsupp k (fun h ↦ (List.mem_cons.mp h).elim hka1 hka') hkb
  · rintro ⟨hsimp, hle, hsupp⟩
    have hya1 : y a₁ = 0 := hsupp a₁ ha1_not_a' ha1_not_b
    refine ⟨⟨hsimp, ?_, ?_⟩, hya1⟩
    · rwa [hsum_eq y hya1]
    · intro k hka hkb
      exact hsupp k (fun h ↦ hka (List.mem_cons_of_mem a₁ h)) hkb

/-- Deleting `b₁` from `(a₁ :: a', b₁ :: b')` identifies `coordFacet m (a₁ :: a') (b₁ :: b') b₁`
with `slicePolytope m (a₁ :: a') b'`. -/
theorem coordFacet_head_right {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) :
    coordFacet m (a₁ :: a') (b₁ :: b') b₁ = slicePolytope m (a₁ :: a') b' := by
  have hb1_not_b' : b₁ ∉ b' := (List.nodup_cons.mp hval.2.1).1
  have hb1_not_a : b₁ ∉ a₁ :: a' := fun h ↦ hval.2.2.1 h (List.mem_cons_self ..)
  have hsum_eq : ∀ y : Fin m → ℝ, y b₁ = 0 →
      (∑ j ∈ (b₁ :: b').toFinset, y j) = ∑ j ∈ b'.toFinset, y j := by
    intro y hyb1
    rw [List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp hb1_not_b'), hyb1, zero_add]
  ext y
  simp only [mem_coordFacet_iff, mem_slicePolytope_iff]
  constructor
  · rintro ⟨⟨hsimp, hle, hsupp⟩, hyb1⟩
    refine ⟨hsimp, ?_, ?_⟩
    · rwa [← hsum_eq y hyb1]
    · intro k hka hkb'
      by_cases hkb1 : k = b₁
      · exact hkb1 ▸ hyb1
      · exact hsupp k hka (fun h ↦ (List.mem_cons.mp h).elim hkb1 hkb')
  · rintro ⟨hsimp, hle, hsupp⟩
    have hyb1 : y b₁ = 0 := hsupp b₁ hb1_not_a hb1_not_b'
    refine ⟨⟨hsimp, ?_, ?_⟩, hyb1⟩
    · rwa [hsum_eq y hyb1]
    · intro k hka hkb
      exact hsupp k hka (fun h ↦ hkb (List.mem_cons_of_mem b₁ h))

/-- The midpoint `M_{a₁,b₁}` does not lie on `coordFacet m (a₁ :: a') (b₁ :: b') a₁`. -/
theorem edgeMidpoint_not_mem_coordFacet_head_left {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) :
    edgeMidpoint a₁ b₁ ∉ coordFacet m (a₁ :: a') (b₁ :: b') a₁ := by
  have hab : a₁ ≠ b₁ := fun h ↦
    hval.2.2.1 (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
  simp [mem_coordFacet_iff, edgeMidpoint_apply, hab]

/-- The midpoint `M_{a₁,b₁}` does not lie on `coordFacet m (a₁ :: a') (b₁ :: b') b₁`. -/
theorem edgeMidpoint_not_mem_coordFacet_head_right {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) :
    edgeMidpoint a₁ b₁ ∉ coordFacet m (a₁ :: a') (b₁ :: b') b₁ := by
  have hab : a₁ ≠ b₁ := fun h ↦
    hval.2.2.1 (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
  simp [mem_coordFacet_iff, edgeMidpoint_apply, hab.symm]

/-- For every `u ∈ a' ++ b'`, `M_{a₁,b₁}` lies on `coordFacet m (a₁ :: a') (b₁ :: b') u`. -/
theorem edgeMidpoint_mem_coordFacet_tail {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) {u : Fin m} (hu : u ∈ a' ++ b') :
    edgeMidpoint a₁ b₁ ∈ coordFacet m (a₁ :: a') (b₁ :: b') u := by
  refine ⟨edgeMidpoint_mem_slicePolytope hval.2.2.1 (List.mem_cons_self ..)
    (List.mem_cons_self ..), ?_⟩
  rcases List.mem_append.mp hu with hua' | hub'
  · have hua1 : u ≠ a₁ := fun h ↦ (List.nodup_cons.mp hval.1).1 (h ▸ hua')
    have hub1 : u ≠ b₁ := fun h ↦
      hval.2.2.1 (List.mem_cons_of_mem a₁ hua') (h ▸ List.mem_cons_self ..)
    simp [edgeMidpoint_apply, hua1, hub1]
  · have hub1 : u ≠ b₁ := fun h ↦ (List.nodup_cons.mp hval.2.1).1 (h ▸ hub')
    have hua1 : u ≠ a₁ := fun h ↦
      hval.2.2.1 (h ▸ List.mem_cons_self ..) (List.mem_cons_of_mem b₁ hub')
    simp [edgeMidpoint_apply, hua1, hub1]

/-- The midpoint `M_{a₁,b₁}` lies on the hyperplane facet `hyperplaneFacet m (a₁ :: a') (b₁ :: b')`.
-/
theorem edgeMidpoint_mem_hyperplaneFacet {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) :
    edgeMidpoint a₁ b₁ ∈ hyperplaneFacet m (a₁ :: a') (b₁ :: b') := by
  refine ⟨edgeMidpoint_mem_slicePolytope hval.2.2.1 (List.mem_cons_self ..)
    (List.mem_cons_self ..), ?_⟩
  have hsum_a : ∑ u ∈ (a₁ :: a').toFinset, edgeMidpoint a₁ b₁ u = 1 / 2 := by
    have hterm : ∀ u ∈ (a₁ :: a').toFinset,
        edgeMidpoint a₁ b₁ u = if u = a₁ then (1 / 2 : ℝ) else 0 := by
      intro u hu
      have hub1 : u ≠ b₁ := fun h ↦
        hval.2.2.1 (List.mem_toFinset.mp hu) (h ▸ List.mem_cons_self ..)
      simp only [edgeMidpoint_apply, hub1, ↓reduceIte, add_zero]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hterm]
    simp
  have hsum_b : ∑ u ∈ (b₁ :: b').toFinset, edgeMidpoint a₁ b₁ u = 1 / 2 := by
    have hterm : ∀ u ∈ (b₁ :: b').toFinset,
        edgeMidpoint a₁ b₁ u = if u = b₁ then (1 / 2 : ℝ) else 0 := by
      intro u hu
      have hua1 : u ≠ a₁ := fun h ↦
        hval.2.2.1 (h ▸ List.mem_cons_self ..) (List.mem_toFinset.mp hu)
      simp only [edgeMidpoint_apply, hua1, ↓reduceIte, zero_add]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hterm]
    simp
  rw [hsum_a, hsum_b, sub_self]

/-- Every valid slice polytope `slicePolytope m a b` is a convex polytope. -/
theorem isPolytope_slicePolytope {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) :
    Convex.IsPolytope (slicePolytope m a b) :=
  ⟨sliceVertices m a b, convexHull_sliceVertices_eq hval⟩

private theorem validSliceLists_erase_left {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) (u : Fin m) :
    ValidSliceLists m (a.erase u) b :=
  ⟨hval.1.erase u, hval.2.1,
    fun _ hx hb ↦ hval.2.2.1 (List.mem_of_mem_erase hx) hb, hval.2.2.2⟩

private theorem validSliceLists_erase_right {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) (hb2 : 2 ≤ b.length) {u : Fin m} (hu : u ∈ b) :
    ValidSliceLists m a (b.erase u) := by
  refine ⟨hval.1, hval.2.1.erase u,
    fun _ ha hb ↦ hval.2.2.1 ha (List.mem_of_mem_erase hb), ?_⟩
  intro hnil
  have hlen : (b.erase u).length = b.length - 1 := List.length_erase_of_mem hu
  rw [hnil, List.length_nil] at hlen
  omega

/-- For any `u ∈ a`, `coordFacet m a b u` coincides with `slicePolytope m (a.erase u) b`. -/
theorem coordFacet_mem_left_eq {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) {u : Fin m} (hu : u ∈ a) :
    coordFacet m a b u = slicePolytope m (a.erase u) b := by
  have hu_not_erase : u ∉ a.erase u := fun h ↦ ((hval.1.mem_erase_iff).mp h).1 rfl
  have hu_not_b : u ∉ b := fun h ↦ hval.2.2.1 hu h
  have hfin : a.toFinset = insert u (a.erase u).toFinset := by
    ext x
    simp only [Finset.mem_insert, List.mem_toFinset, hval.1.mem_erase_iff]
    exact ⟨fun hx ↦ by by_cases hxu : x = u <;> simp [hxu, hx],
      fun h ↦ h.elim (· ▸ hu) And.right⟩
  have hu_not_fin : u ∉ (a.erase u).toFinset := mt List.mem_toFinset.mp hu_not_erase
  have hsum_eq : ∀ y : Fin m → ℝ, y u = 0 →
      (∑ i ∈ a.toFinset, y i) = ∑ i ∈ (a.erase u).toFinset, y i := by
    intro y hyu
    rw [hfin, Finset.sum_insert hu_not_fin, hyu, zero_add]
  ext y
  simp only [mem_coordFacet_iff, mem_slicePolytope_iff]
  constructor
  · rintro ⟨⟨hsimp, hle, hsupp⟩, hyu⟩
    refine ⟨hsimp, ?_, fun k hka' hkb ↦ ?_⟩
    · rwa [← hsum_eq y hyu]
    · by_cases hku : k = u
      · exact hku ▸ hyu
      · exact hsupp k (fun hka ↦ hka' ((hval.1.mem_erase_iff).mpr ⟨hku, hka⟩)) hkb
  · rintro ⟨hsimp, hle, hsupp⟩
    have hyu : y u = 0 := hsupp u hu_not_erase hu_not_b
    refine ⟨⟨hsimp, ?_, fun k hka hkb ↦ ?_⟩, hyu⟩
    · rwa [hsum_eq y hyu]
    · exact hsupp k (fun h ↦ hka (List.mem_of_mem_erase h)) hkb

/-- For any `u ∈ b`, `coordFacet m a b u` coincides with `slicePolytope m a (b.erase u)`. -/
theorem coordFacet_mem_right_eq {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) {u : Fin m} (hu : u ∈ b) :
    coordFacet m a b u = slicePolytope m a (b.erase u) := by
  have hu_not_erase : u ∉ b.erase u := fun h ↦ ((hval.2.1.mem_erase_iff).mp h).1 rfl
  have hu_not_a : u ∉ a := fun h ↦ hval.2.2.1 h hu
  have hfin : b.toFinset = insert u (b.erase u).toFinset := by
    ext x
    simp only [Finset.mem_insert, List.mem_toFinset, hval.2.1.mem_erase_iff]
    exact ⟨fun hx ↦ by by_cases hxu : x = u <;> simp [hxu, hx],
      fun h ↦ h.elim (· ▸ hu) And.right⟩
  have hu_not_fin : u ∉ (b.erase u).toFinset := mt List.mem_toFinset.mp hu_not_erase
  have hsum_eq : ∀ y : Fin m → ℝ, y u = 0 →
      (∑ j ∈ b.toFinset, y j) = ∑ j ∈ (b.erase u).toFinset, y j := by
    intro y hyu
    rw [hfin, Finset.sum_insert hu_not_fin, hyu, zero_add]
  ext y
  simp only [mem_coordFacet_iff, mem_slicePolytope_iff]
  constructor
  · rintro ⟨⟨hsimp, hle, hsupp⟩, hyu⟩
    refine ⟨hsimp, ?_, fun k hka hkb' ↦ ?_⟩
    · rwa [← hsum_eq y hyu]
    · by_cases hku : k = u
      · exact hku ▸ hyu
      · exact hsupp k hka (fun hkb ↦ hkb' ((hval.2.1.mem_erase_iff).mpr ⟨hku, hkb⟩))
  · rintro ⟨hsimp, hle, hsupp⟩
    have hyu : y u = 0 := hsupp u hu_not_a hu_not_erase
    refine ⟨⟨hsimp, ?_, fun k hka hkb ↦ ?_⟩, hyu⟩
    · rwa [hsum_eq y hyu]
    · exact hsupp k hka (fun h ↦ hkb (List.mem_of_mem_erase h))

/-- Every `coordFacet m a b u` is a face (`Convex.IsFace`) of `slicePolytope m a b`. -/
theorem isFace_coordFacet (m : ℕ) (a b : List (Fin m)) (u : Fin m) :
    Convex.IsFace (slicePolytope m a b) (coordFacet m a b u) := by
  rw [Convex.isFace_iff]
  rintro ⟨z₀, hz₀P, hz₀u⟩
  refine ⟨-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) u, ?_⟩
  ext y
  simp only [mem_coordFacet_iff, Set.mem_ofPred_eq, neg_apply,
    ContinuousLinearMap.proj_apply, neg_le_neg_iff, and_congr_right_iff]
  intro hy
  refine ⟨fun hyu z hz ↦ hyu.symm ▸ coord_nonneg_of_mem_slicePolytope hz u, fun hmax ↦ ?_⟩
  exact le_antisymm (hz₀u ▸ hmax z₀ hz₀P) (coord_nonneg_of_mem_slicePolytope hy u)

/-- For any `u ∈ a`, `coordFacet m a b u` is a facet (`Convex.IsFacet`) of `slicePolytope m a b`.
-/
theorem isFacet_coordFacet_left {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) {u : Fin m} (hu : u ∈ a) :
    Convex.IsFacet (slicePolytope m a b) (coordFacet m a b u) := by
  obtain ⟨b₁, hb₁⟩ := List.exists_mem_of_ne_nil b hval.2.2.2
  have hval' := validSliceLists_erase_left hval u
  have hub₁ : u ≠ b₁ := fun h ↦ hval.2.2.1 hu (h ▸ hb₁)
  refine ⟨isFace_coordFacet m a b u, ?_, ?_, ?_⟩
  · refine ⟨stdVertex b₁, ?_⟩
    rw [coordFacet_mem_left_eq hval hu]
    exact stdVertex_mem_slicePolytope hval'.2.2.1 hb₁
  · intro hEq
    have hmem : edgeMidpoint u b₁ ∈ slicePolytope m a b :=
      edgeMidpoint_mem_slicePolytope hval.2.2.1 hu hb₁
    rw [← hEq, mem_coordFacet_iff] at hmem
    have hval0 := hmem.2
    simp [edgeMidpoint_apply, hub₁] at hval0
  · rw [Convex.affineDim_def, Convex.affineDim_def, coordFacet_mem_left_eq hval hu,
      finrank_vectorSpan_slicePolytope hval', finrank_vectorSpan_slicePolytope hval]
    have hlen : (a.erase u).length = a.length - 1 := List.length_erase_of_mem hu
    have ha_pos : 1 ≤ a.length := List.length_pos_of_mem hu
    have hb_pos : 1 ≤ b.length := List.length_pos_of_ne_nil hval.2.2.2
    omega

/-- For `2 ≤ b.length` and `u ∈ b`, `coordFacet m a b u` is a facet (`Convex.IsFacet`) of
`slicePolytope m a b`. -/
theorem isFacet_coordFacet_right {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) (hb2 : 2 ≤ b.length) {u : Fin m} (hu : u ∈ b) :
    Convex.IsFacet (slicePolytope m a b) (coordFacet m a b u) := by
  have hval' := validSliceLists_erase_right hval hb2 hu
  obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil (b.erase u) hval'.2.2.2
  refine ⟨isFace_coordFacet m a b u, ?_, ?_, ?_⟩
  · refine ⟨stdVertex j, ?_⟩
    rw [coordFacet_mem_right_eq hval hu]
    exact stdVertex_mem_slicePolytope hval'.2.2.1 hj
  · intro hEq
    have hmem : stdVertex u ∈ slicePolytope m a b :=
      stdVertex_mem_slicePolytope hval.2.2.1 hu
    rw [← hEq, mem_coordFacet_iff] at hmem
    have hval0 := hmem.2
    simp [stdVertex_apply] at hval0
  · rw [Convex.affineDim_def, Convex.affineDim_def, coordFacet_mem_right_eq hval hu,
      finrank_vectorSpan_slicePolytope hval', finrank_vectorSpan_slicePolytope hval]
    have hlen : (b.erase u).length = b.length - 1 := List.length_erase_of_mem hu
    omega

/-- For a non-simplicial slice polytope (`2 ≤ b.length`) and any `u ∈ a ++ b`,
`coordFacet m a b u` is a facet (`Convex.IsFacet`) of `slicePolytope m a b`. -/
theorem isFacet_coordFacet {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) (hb2 : 2 ≤ b.length) {u : Fin m} (hu : u ∈ a ++ b) :
    Convex.IsFacet (slicePolytope m a b) (coordFacet m a b u) :=
  (List.mem_append.mp hu).elim (isFacet_coordFacet_left hval)
    (isFacet_coordFacet_right hval hb2)

private def sliceHyperplaneDual {m : ℕ} (a b : List (Fin m)) :
    StrongDual ℝ (Fin m → ℝ) :=
  (∑ i ∈ a.toFinset, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) -
    (∑ j ∈ b.toFinset, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)

private theorem sliceHyperplaneDual_apply {m : ℕ} (a b : List (Fin m)) (y : Fin m → ℝ) :
    sliceHyperplaneDual a b y = (∑ i ∈ a.toFinset, y i) - (∑ j ∈ b.toFinset, y j) := by
  simp [sliceHyperplaneDual]

/-- Every `edgeMidpoint i j` with `i ∈ a` and `j ∈ b` lies on `hyperplaneFacet m a b`. -/
theorem edgeMidpoint_mem_hyperplaneFacet_of_mem {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) {i j : Fin m} (hi : i ∈ a) (hj : j ∈ b) :
    edgeMidpoint i j ∈ hyperplaneFacet m a b := by
  refine ⟨edgeMidpoint_mem_slicePolytope hval.2.2.1 hi hj, ?_⟩
  have hsum_a : ∑ u ∈ a.toFinset, edgeMidpoint i j u = 1 / 2 := by
    have hterm : ∀ u ∈ a.toFinset,
        edgeMidpoint i j u = if u = i then (1 / 2 : ℝ) else 0 := by
      intro u hu
      have huj : u ≠ j := fun h ↦ hval.2.2.1 (List.mem_toFinset.mp hu) (h ▸ hj)
      simp only [edgeMidpoint_apply, huj, ↓reduceIte, add_zero]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [List.mem_toFinset.mpr hi]
  have hsum_b : ∑ u ∈ b.toFinset, edgeMidpoint i j u = 1 / 2 := by
    have hterm : ∀ u ∈ b.toFinset,
        edgeMidpoint i j u = if u = j then (1 / 2 : ℝ) else 0 := by
      intro u hu
      have hui : u ≠ i := fun h ↦ hval.2.2.1 (h ▸ hi) (List.mem_toFinset.mp hu)
      simp only [edgeMidpoint_apply, hui, ↓reduceIte, zero_add]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [List.mem_toFinset.mpr hj]
  rw [hsum_a, hsum_b, sub_self]

private theorem sum_toFinset_stdVertex_of_not_mem {m : ℕ} {l : List (Fin m)} {j : Fin m}
    (hj : j ∉ l) : ∑ i ∈ l.toFinset, stdVertex j i = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hij : i ≠ j := fun h ↦ hj (h ▸ List.mem_toFinset.mp hi)
  simp [stdVertex_apply, hij]

private theorem sum_toFinset_stdVertex_of_mem {m : ℕ} {l : List (Fin m)} {j : Fin m}
    (hj : j ∈ l) : ∑ i ∈ l.toFinset, stdVertex j i = 1 := by
  have hterm : ∀ i ∈ l.toFinset, stdVertex j i = if i = j then (1 : ℝ) else 0 := fun i _ ↦ by
    simp [stdVertex_apply]
  have hjf : j ∈ l.toFinset := List.mem_toFinset.mpr hj
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [hjf]

/-- `hyperplaneFacet m a b` is a face (`Convex.IsFace`) of `slicePolytope m a b`. -/
theorem isFace_hyperplaneFacet (m : ℕ) (a b : List (Fin m)) :
    Convex.IsFace (slicePolytope m a b) (hyperplaneFacet m a b) := by
  rw [Convex.isFace_iff]
  rintro ⟨z₀, hz₀P, hz₀eq⟩
  refine ⟨sliceHyperplaneDual a b, ?_⟩
  ext y
  simp only [mem_hyperplaneFacet_iff, Set.mem_ofPred_eq, sliceHyperplaneDual_apply,
    and_congr_right_iff]
  intro hy
  refine ⟨fun hy0 z hz ↦ hy0.symm ▸ hz.2.1, fun hmax ↦ ?_⟩
  exact le_antisymm hy.2.1 (hz₀eq ▸ hmax z₀ hz₀P)

/-- When `a ≠ []`, `hyperplaneFacet m a b` is a facet (`Convex.IsFacet`) of `slicePolytope m a b`.
-/
theorem isFacet_hyperplaneFacet {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) (ha : a ≠ []) :
    Convex.IsFacet (slicePolytope m a b) (hyperplaneFacet m a b) := by
  cases a with
  | nil => exact absurd rfl ha
  | cons a₁ a' =>
    cases b with
    | nil => exact absurd rfl hval.2.2.2
    | cons b₁ b' =>
      let P := slicePolytope m (a₁ :: a') (b₁ :: b')
      let H := hyperplaneFacet m (a₁ :: a') (b₁ :: b')
      have hmid : edgeMidpoint a₁ b₁ ∈ H :=
        edgeMidpoint_mem_hyperplaneFacet_of_mem hval
          (List.mem_cons_self ..) (List.mem_cons_self ..)
      have hsum_std_a : ∑ i ∈ (a₁ :: a').toFinset, stdVertex b₁ i = 0 :=
        sum_toFinset_stdVertex_of_not_mem (fun h ↦ hval.2.2.1 h (List.mem_cons_self ..))
      have hsum_std_b : ∑ j ∈ (b₁ :: b').toFinset, stdVertex b₁ j = 1 :=
        sum_toFinset_stdVertex_of_mem (List.mem_cons_self ..)
      have hne : H ≠ P := by
        intro hEq
        have hmem : stdVertex b₁ ∈ P :=
          stdVertex_mem_slicePolytope hval.2.2.1 (List.mem_cons_self ..)
        rw [← hEq, mem_hyperplaneFacet_iff] at hmem
        linarith [hmem.2]
      have hdim_lt : Convex.affineDim H < Convex.affineDim P := by
        have hsub : vectorSpan ℝ H ≤ vectorSpan ℝ P := vectorSpan_mono ℝ fun _ h ↦ h.1
        have hdual_ker : ∀ v ∈ vectorSpan ℝ H,
            sliceHyperplaneDual (a₁ :: a') (b₁ :: b') v = 0 := by
          intro v hv
          rw [vectorSpan_def] at hv
          refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ h1 h2 ↦ by
            rw [map_add, h1, h2, add_zero]) (fun c _ _ h1 ↦ by
            rw [map_smul, h1, smul_zero]) hv
          rintro _ ⟨x, hx, y, hy, rfl⟩
          dsimp only
          rw [vsub_eq_sub, map_sub, sliceHyperplaneDual_apply, sliceHyperplaneDual_apply,
            hx.2, hy.2, sub_self]
        have hdiff_mem : stdVertex b₁ - edgeMidpoint a₁ b₁ ∈ vectorSpan ℝ P :=
          vsub_mem_vectorSpan ℝ (stdVertex_mem_slicePolytope hval.2.2.1 (List.mem_cons_self ..))
            (edgeMidpoint_mem_slicePolytope hval.2.2.1
              (List.mem_cons_self ..) (List.mem_cons_self ..))
        have hdiff_dual : sliceHyperplaneDual (a₁ :: a') (b₁ :: b')
            (stdVertex b₁ - edgeMidpoint a₁ b₁) = -1 := by
          rw [map_sub, sliceHyperplaneDual_apply, sliceHyperplaneDual_apply, hsum_std_a,
            hsum_std_b, hmid.2]
          ring
        have hstrict : vectorSpan ℝ H < vectorSpan ℝ P := by
          refine lt_of_le_of_ne hsub fun hEq ↦ ?_
          rw [← hEq] at hdiff_mem
          have h0 := hdual_ker _ hdiff_mem
          linarith
        exact Submodule.finrank_lt_finrank_of_lt hstrict
      let ι := (a'.toFinset : Type _) ⊕ (b'.toFinset : Type _)
      let v : ι → (Fin m → ℝ) := Sum.elim
        (fun i ↦ edgeMidpoint i.1 b₁ - edgeMidpoint a₁ b₁)
        (fun j ↦ edgeMidpoint a₁ j.1 - edgeMidpoint a₁ b₁)
      have hv_mem : ∀ k : ι, v k ∈ vectorSpan ℝ H := by
        rintro (i | j)
        · exact vsub_mem_vectorSpan ℝ (edgeMidpoint_mem_hyperplaneFacet_of_mem hval
            (List.mem_cons_of_mem a₁ (List.mem_toFinset.mp i.2)) (List.mem_cons_self ..)) hmid
        · exact vsub_mem_vectorSpan ℝ (edgeMidpoint_mem_hyperplaneFacet_of_mem hval
            (List.mem_cons_self ..) (List.mem_cons_of_mem b₁ (List.mem_toFinset.mp j.2))) hmid
      have hv_lin : LinearIndependent ℝ v := by
        rw [Fintype.linearIndependent_iff]
        have ha1_not_a' : a₁ ∉ a' := (List.nodup_cons.mp hval.1).1
        have hb1_not_b' : b₁ ∉ b' := (List.nodup_cons.mp hval.2.1).1
        intro c hc k
        cases k with
        | inl i₀ =>
          have hi₀a' : i₀.1 ∈ a' := List.mem_toFinset.mp i₀.2
          have hi₀a1 : i₀.1 ≠ a₁ := fun h ↦ ha1_not_a' (h ▸ hi₀a')
          have hi₀b1 : i₀.1 ≠ b₁ := fun h ↦
            hval.2.2.1 (List.mem_cons_of_mem a₁ hi₀a') (h ▸ List.mem_cons_self ..)
          have hev := congr_fun hc i₀.1
          rw [Finset.sum_apply, Fintype.sum_sum_type] at hev
          have hR : ∑ j : b'.toFinset, (c (Sum.inr j) • v (Sum.inr j)) i₀.1 = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hi₀j : i₀.1 ≠ j.1 := fun h ↦ hval.2.2.1 (List.mem_cons_of_mem a₁ hi₀a')
              (List.mem_cons_of_mem b₁ (h ▸ List.mem_toFinset.mp j.2))
            simp [v, edgeMidpoint_apply, hi₀a1, hi₀b1, hi₀j]
          have hL : ∑ i : a'.toFinset, (c (Sum.inl i) • v (Sum.inl i)) i₀.1 =
              c (Sum.inl i₀) * (1 / 2) := by
            rw [Finset.sum_eq_single i₀]
            · simp [v, edgeMidpoint_apply, hi₀a1, hi₀b1]
            · intro i _ hne_i
              have hi₀i : i₀.1 ≠ i.1 := fun h ↦ hne_i (Subtype.ext h.symm)
              simp [v, edgeMidpoint_apply, hi₀a1, hi₀b1, hi₀i]
            · intro h
              exact absurd (Finset.mem_univ i₀) h
          rw [hL, hR, add_zero] at hev
          simp only [Pi.zero_apply] at hev
          linarith
        | inr j₀ =>
          have hj₀b' : j₀.1 ∈ b' := List.mem_toFinset.mp j₀.2
          have hj₀b1 : j₀.1 ≠ b₁ := fun h ↦ hb1_not_b' (h ▸ hj₀b')
          have hj₀a1 : j₀.1 ≠ a₁ := fun h ↦
            hval.2.2.1 (h ▸ List.mem_cons_self ..) (List.mem_cons_of_mem b₁ hj₀b')
          have hev := congr_fun hc j₀.1
          rw [Finset.sum_apply, Fintype.sum_sum_type] at hev
          have hL : ∑ i : a'.toFinset, (c (Sum.inl i) • v (Sum.inl i)) j₀.1 = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hj₀i : j₀.1 ≠ i.1 := fun h ↦ hval.2.2.1
              (List.mem_cons_of_mem a₁ (h ▸ List.mem_toFinset.mp i.2))
              (List.mem_cons_of_mem b₁ hj₀b')
            simp [v, edgeMidpoint_apply, hj₀a1, hj₀b1, hj₀i]
          have hR : ∑ j : b'.toFinset, (c (Sum.inr j) • v (Sum.inr j)) j₀.1 =
              c (Sum.inr j₀) * (1 / 2) := by
            rw [Finset.sum_eq_single j₀]
            · simp [v, edgeMidpoint_apply, hj₀a1, hj₀b1]
            · intro j _ hne_j
              have hj₀j : j₀.1 ≠ j.1 := fun h ↦ hne_j (Subtype.ext h.symm)
              simp [v, edgeMidpoint_apply, hj₀a1, hj₀b1, hj₀j]
            · intro h
              exact absurd (Finset.mem_univ j₀) h
          rw [hL, hR, zero_add] at hev
          simp only [Pi.zero_apply] at hev
          linarith
      let v' : ι → vectorSpan ℝ H := fun k ↦ ⟨v k, hv_mem k⟩
      have hv'_lin : LinearIndependent ℝ v' :=
        LinearIndependent.of_comp (vectorSpan ℝ H).subtype hv_lin
      have hcard_le : Fintype.card ι ≤ Convex.affineDim H :=
        LinearIndependent.fintype_card_le_finrank hv'_lin
      have hcard_eq : Fintype.card ι = a'.length + b'.length := by
        simp only [ι, Fintype.card_sum, Fintype.card_coe,
          List.toFinset_card_of_nodup (List.nodup_cons.mp hval.1).2,
          List.toFinset_card_of_nodup (List.nodup_cons.mp hval.2.1).2]
      have hdim_ge : a'.length + b'.length ≤ Convex.affineDim H := hcard_eq ▸ hcard_le
      have hdimP : Convex.affineDim P = a'.length + b'.length + 1 := by
        rw [Convex.affineDim_def, finrank_vectorSpan_slicePolytope hval]
        simp only [List.length_cons]
        omega
      refine ⟨isFace_hyperplaneFacet m (a₁ :: a') (b₁ :: b'), ⟨edgeMidpoint a₁ b₁, hmid⟩, hne, ?_⟩
      dsimp only [H, P] at hdim_lt hdim_ge hdimP ⊢
      omega

private theorem isFace_subset_of_superset {m : ℕ} {P H F : Set (Fin m → ℝ)}
    (hF : Convex.IsFace P F) (hFH : F ⊆ H) (hHP : H ⊆ P) :
    Convex.IsFace H F := by
  rw [Convex.isFace_iff] at hF ⊢
  intro hFne
  obtain ⟨l, hl⟩ := hF hFne
  obtain ⟨z, hzF⟩ := hFne
  have hzP : z ∈ P ∧ ∀ y ∈ P, l y ≤ l z := by
    simpa only [hl, Set.mem_ofPred_eq] using hzF
  refine ⟨l, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hxP : x ∈ P ∧ ∀ y ∈ P, l y ≤ l x := by
      simpa only [hl, Set.mem_ofPred_eq] using hx
    exact ⟨hFH hx, fun y hyH ↦ hxP.2 y (hHP hyH)⟩
  · intro x ⟨hxH, hmax⟩
    rw [hl]
    exact ⟨hHP hxH, fun y hyP ↦ (hzP.2 y hyP).trans (hmax z (hFH hzF))⟩

private theorem isFacet_eq_of_subset {m : ℕ} {P F H : Set (Fin m → ℝ)}
    (hP : Convex.IsPolytope P) (hF : Convex.IsFacet P F) (hH : Convex.IsFacet P H)
    (hFH : F ⊆ H) : F = H := by
  by_contra hne
  have hHP : Convex.IsPolytope H := hP.of_isFace hH.1
  have hHF : Convex.IsFace H F := isFace_subset_of_superset hF.1 hFH hH.1.subset
  obtain ⟨G, hG, hFG⟩ := Convex.exists_isFacet_superset hHP hHF hF.2.1 hne
  have hle : Convex.affineDim F ≤ Convex.affineDim G := Convex.affineDim_mono hFG
  have hGdim := hG.2.2.2
  have hFdim := hF.2.2.2
  have hHdim := hH.2.2.2
  omega

private theorem proper_isFace_subset_facet {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    {F : Set (Fin m → ℝ)}
    (hF : Convex.IsFace (slicePolytope m (a₁ :: a') (b₁ :: b')) F)
    (hFP : F ≠ slicePolytope m (a₁ :: a') (b₁ :: b')) :
    F ⊆ hyperplaneFacet m (a₁ :: a') (b₁ :: b') ∨
      ∃ u ∈ (a₁ :: a') ++ (b₁ :: b'),
        F ⊆ coordFacet m (a₁ :: a') (b₁ :: b') u := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnot_hyp, hnot_coord⟩
  let a := a₁ :: a'
  let b := b₁ :: b'
  let P := slicePolytope m a b
  obtain ⟨xh, xhF, xh_not⟩ := Set.not_subset.mp hnot_hyp
  have xhP : xh ∈ P := hF.subset xhF
  have xh_lt : (∑ i ∈ a.toFinset, xh i) - (∑ j ∈ b.toFinset, xh j) < 0 :=
    lt_of_le_of_ne xhP.2.1 fun h0 ↦ xh_not ⟨xhP, h0⟩
  let U : Finset (Fin m) := (a ++ b).toFinset
  have hcoord_ex : ∀ u : U, ∃ x ∈ F, x ∉ coordFacet m a b u.1 := fun u ↦
    Set.not_subset.mp (hnot_coord u.1 (List.mem_toFinset.mp u.2))
  choose xc hcF hc_not using hcoord_ex
  let ι := Option U
  let pts : ι → (Fin m → ℝ) := Option.elim' xh xc
  have hptsF : ∀ k : ι, pts k ∈ F := by
    rintro (_ | u)
    · exact xhF
    · exact hcF u
  have hptsP : ∀ k : ι, pts k ∈ P := fun k ↦ hF.subset (hptsF k)
  let N : ℕ := Fintype.card ι
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr Fintype.card_pos
  let q : Fin m → ℝ := ∑ k : ι, (N : ℝ)⁻¹ • pts k
  have hqF : q ∈ F := by
    refine (hF.convex (convex_slicePolytope m a b)).sum_mem
      (fun _ _ ↦ by positivity) ?_ (fun k _ ↦ hptsF k)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN_pos.ne', N]
  have hqP : q ∈ P := hF.subset hqF
  have hq_pos : ∀ u ∈ U, 0 < q u := by
    intro u hu
    let u' : U := ⟨u, hu⟩
    have hcu_pos : 0 < xc u' u :=
      lt_of_le_of_ne (coord_nonneg_of_mem_slicePolytope (hF.subset (hcF u')) u)
        fun h0 ↦ hc_not u' ⟨hF.subset (hcF u'), h0.symm⟩
    have hterm_pos : 0 < ((N : ℝ)⁻¹ • pts (some u')) u := by
      simp only [Pi.smul_apply, smul_eq_mul, pts, Option.elim'_some]
      exact mul_pos (inv_pos.mpr hN_pos) hcu_pos
    have hterm_nonneg : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ ((N : ℝ)⁻¹ • pts k) u := by
      intro k _
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hN_pos.le) (coord_nonneg_of_mem_slicePolytope (hptsP k) u)
    rw [show q u = ∑ k : ι, ((N : ℝ)⁻¹ • pts k) u from Finset.sum_apply u Finset.univ _]
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hterm_nonneg (Finset.mem_univ (some u')))
  let φ : (Fin m → ℝ) → ℝ := fun y ↦ (∑ i ∈ a.toFinset, y i) - (∑ j ∈ b.toFinset, y j)
  have hφ_linear : ∀ (c : ℝ) (x : ι → Fin m → ℝ),
      φ (∑ k : ι, c • x k) = ∑ k : ι, c * φ (x k) := by
    intro c x
    simp only [φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := b.toFinset), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
  have hφq_lt : φ q < 0 := by
    change φ (∑ k : ι, (N : ℝ)⁻¹ • pts k) < 0
    rw [hφ_linear]
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset ι)
      (fun k ↦ (N : ℝ)⁻¹ * φ (pts k)) (Finset.mem_univ none)
    have hrest : ∑ k ∈ Finset.univ.erase none, (N : ℝ)⁻¹ * φ (pts k) ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hN_pos.le)
        (hptsP k).2.1
    have hnone : (N : ℝ)⁻¹ * φ (pts none) < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.mpr hN_pos) xh_lt
    linarith
  have hU_ne : U.Nonempty :=
    ⟨a₁, List.mem_toFinset.mpr (List.mem_append_left b (List.mem_cons_self ..))⟩
  let m_coord : ℝ := U.inf' hU_ne q
  have hm_pos : 0 < m_coord := (Finset.lt_inf'_iff hU_ne).mpr hq_pos
  let ε : ℝ := min (-φ q) m_coord
  have hε_pos : 0 < ε := lt_min (neg_pos.mpr hφq_lt) hm_pos
  have hε_hyp : ε ≤ -φ q := min_le_left ..
  have hε_coord : ∀ u ∈ U, ε ≤ q u := fun u hu ↦
    (min_le_right ..).trans (Finset.inf'_le q hu)
  have hP_sub_F : P ⊆ F := by
    intro v hv
    let z : Fin m → ℝ := (1 + ε) • q - ε • v
    have hzP : z ∈ P := by
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨fun u ↦ ?_, ?_⟩
        · by_cases hu : u ∈ U
          · have hv_le : v u ≤ 1 := coord_le_one_of_mem_slicePolytope hv u
            have hqu_ge : ε ≤ q u := hε_coord u hu
            have hqu_nonneg : 0 ≤ q u := coord_nonneg_of_mem_slicePolytope hqP u
            simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            nlinarith
          · have hu_not : u ∉ a ∧ u ∉ b := by
              simpa [U, List.mem_toFinset, List.mem_append, not_or] using hu
            simp [z, hqP.2.2 u hu_not.1 hu_not.2, hv.2.2 u hu_not.1 hu_not.2]
        · simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, sum_eq_one_of_mem_slicePolytope hqP,
            sum_eq_one_of_mem_slicePolytope hv]
          ring
      · have hφ_sub : φ z = (1 + ε) * φ q - ε * φ v := by
          simp only [φ, z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum]
          ring
        have hφv_ge : -1 ≤ φ v := by
          have ha_nn : 0 ≤ ∑ i ∈ a.toFinset, v i :=
            Finset.sum_nonneg fun i _ ↦ coord_nonneg_of_mem_slicePolytope hv i
          have hb_le : ∑ j ∈ b.toFinset, v j ≤ ∑ u : Fin m, v u :=
            Finset.sum_le_univ_sum_of_nonneg fun u ↦ coord_nonneg_of_mem_slicePolytope hv u
          linarith [sum_eq_one_of_mem_slicePolytope hv]
        change φ z ≤ 0
        rw [hφ_sub]
        nlinarith
      · intro k hka hkb
        simp [z, hqP.2.2 k hka hkb, hv.2.2 k hka hkb]
    let t : ℝ := ε / (1 + ε)
    have h1ε_pos : 0 < 1 + ε := by linarith
    have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨div_pos hε_pos h1ε_pos, (div_lt_one h1ε_pos).mpr (by linarith)⟩
    have hcombo : (1 - t) • z + t • v = q := by
      ext u
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, z, t, smul_eq_mul]
      field_simp [h1ε_pos.ne']
      ring
    exact hF.mem_right_of_open_combo hzP hv ht_mem (hcombo.symm ▸ hqF)
  exact hFP (Set.Subset.antisymm hF.subset hP_sub_F)

/-- **Complete facet classification (Lemma 2.6)**: when `b' ≠ []`, the facets (`Convex.IsFacet`)
of `slicePolytope m (a₁ :: a') (b₁ :: b')` are precisely `hyperplaneFacet` together with
`coordFacet m (a₁ :: a') (b₁ :: b') u` for `u ∈ (a₁ :: a') ++ (b₁ :: b')`. -/
theorem isFacet_slicePolytope_iff {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) (hb' : b' ≠ [])
    {F : Set (Fin m → ℝ)} :
    Convex.IsFacet (slicePolytope m (a₁ :: a') (b₁ :: b')) F ↔
      F = hyperplaneFacet m (a₁ :: a') (b₁ :: b') ∨
        ∃ u ∈ (a₁ :: a') ++ (b₁ :: b'),
          F = coordFacet m (a₁ :: a') (b₁ :: b') u := by
  have hb2 : 2 ≤ (b₁ :: b').length := by
    have := List.length_pos_of_ne_nil hb'
    simp only [List.length_cons]
    omega
  constructor
  · intro hF
    rcases proper_isFace_subset_facet hF.1 hF.2.2.1 with hsub | ⟨u, hu, hsub⟩
    · exact Or.inl (isFacet_eq_of_subset (isPolytope_slicePolytope hval) hF
        (isFacet_hyperplaneFacet hval (List.cons_ne_nil a₁ a')) hsub)
    · exact Or.inr ⟨u, hu, isFacet_eq_of_subset (isPolytope_slicePolytope hval) hF
        (isFacet_coordFacet hval hb2 hu) hsub⟩
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact isFacet_hyperplaneFacet hval (List.cons_ne_nil a₁ a')
    · exact isFacet_coordFacet hval hb2 hu

/-- Distinctness and exact count `s + t + 1` of all facets (`Convex.IsFacet`) of a
non-simplicial slice polytope `[[a₁, …, aₛ], [b₁, …, bₜ]]ₘ` (`s ≥ 1`, `t ≥ 2`). -/
theorem facet_list_nodup_and_length {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) (hb' : b' ≠ []) :
    let facets : List (Set (Fin m → ℝ)) :=
      hyperplaneFacet m (a₁ :: a') (b₁ :: b') ::
        ((a₁ :: a') ++ (b₁ :: b')).map (coordFacet m (a₁ :: a') (b₁ :: b'))
    facets.Nodup ∧
      facets.length = (a₁ :: a').length + (b₁ :: b').length + 1 ∧
      (∀ F : Set (Fin m → ℝ),
        Convex.IsFacet (slicePolytope m (a₁ :: a') (b₁ :: b')) F ↔ F ∈ facets) := by
  have hnodup_ab : ((a₁ :: a') ++ (b₁ :: b')).Nodup :=
    List.nodup_append.mpr ⟨hval.1, hval.2.1, fun x hxa y hxb hxy ↦
      hval.2.2.1 (hxy ▸ hxa) hxb⟩
  have hpick : ∀ u : Fin m, ∃ j ∈ b₁ :: b', j ≠ u := fun u ↦ by
    obtain ⟨j₀, hj₀⟩ := List.exists_mem_of_ne_nil b' hb'
    by_cases hu : u = b₁
    · exact ⟨j₀, List.mem_cons_of_mem b₁ hj₀,
        fun h0 ↦ (List.nodup_cons.mp hval.2.1).1 (hu ▸ h0 ▸ hj₀)⟩
    · exact ⟨b₁, List.mem_cons_self .., Ne.symm hu⟩
  have hhyp_ne : ∀ u ∈ (a₁ :: a') ++ (b₁ :: b'),
      hyperplaneFacet m (a₁ :: a') (b₁ :: b') ≠ coordFacet m (a₁ :: a') (b₁ :: b') u := by
    intro u hu hEq
    rcases List.mem_append.mp hu with hua | hub
    · have hmem : stdVertex b₁ ∈ coordFacet m (a₁ :: a') (b₁ :: b') u := by
        refine ⟨stdVertex_mem_slicePolytope hval.2.2.1 (List.mem_cons_self ..), ?_⟩
        have hub1 : u ≠ b₁ := fun h ↦ hval.2.2.1 hua (h ▸ List.mem_cons_self ..)
        simp [stdVertex_apply, hub1]
      rw [← hEq, mem_hyperplaneFacet_iff] at hmem
      have hb1_not_a : b₁ ∉ a₁ :: a' := fun h ↦ hval.2.2.1 h (List.mem_cons_self ..)
      rw [sum_toFinset_stdVertex_of_not_mem hb1_not_a,
        sum_toFinset_stdVertex_of_mem (List.mem_cons_self (a := b₁) (l := b'))] at hmem
      linarith [hmem.2]
    · obtain ⟨j, hj_mem, hju⟩ := hpick u
      have hmem : stdVertex j ∈ coordFacet m (a₁ :: a') (b₁ :: b') u := by
        refine ⟨stdVertex_mem_slicePolytope hval.2.2.1 hj_mem, ?_⟩
        simp [stdVertex_apply, hju.symm]
      rw [← hEq, mem_hyperplaneFacet_iff] at hmem
      have hj_not_a : j ∉ a₁ :: a' := fun h ↦ hval.2.2.1 h hj_mem
      rw [sum_toFinset_stdVertex_of_not_mem hj_not_a,
        sum_toFinset_stdVertex_of_mem hj_mem] at hmem
      linarith [hmem.2]
  have hcoord_inj : ∀ u ∈ (a₁ :: a') ++ (b₁ :: b'), ∀ v ∈ (a₁ :: a') ++ (b₁ :: b'),
      coordFacet m (a₁ :: a') (b₁ :: b') u = coordFacet m (a₁ :: a') (b₁ :: b') v → u = v := by
    intro u hu v hv hEq
    by_contra huv
    rcases List.mem_append.mp hv with hva | hvb
    · obtain ⟨j, hj_mem, hju⟩ := hpick u
      have hvj : v ≠ j := fun h ↦ hval.2.2.1 hva (h ▸ hj_mem)
      have hmem : edgeMidpoint v j ∈ coordFacet m (a₁ :: a') (b₁ :: b') u := by
        refine ⟨edgeMidpoint_mem_slicePolytope hval.2.2.1 hva hj_mem, ?_⟩
        simp [edgeMidpoint_apply, huv, hju.symm]
      rw [hEq, mem_coordFacet_iff] at hmem
      have hv0 := hmem.2
      simp [edgeMidpoint_apply, hvj] at hv0
    · have hmem : stdVertex v ∈ coordFacet m (a₁ :: a') (b₁ :: b') u := by
        refine ⟨stdVertex_mem_slicePolytope hval.2.2.1 hvb, ?_⟩
        simp [stdVertex_apply, huv]
      rw [hEq, mem_coordFacet_iff] at hmem
      have hv0 := hmem.2
      simp [stdVertex_apply] at hv0
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, hnodup_ab.map_on hcoord_inj⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨u, hu, hEq⟩
    exact hhyp_ne u hu hEq.symm
  · simp [List.length_cons, List.length_map, List.length_append]
    omega
  · intro F
    rw [isFacet_slicePolytope_iff hval hb', List.mem_cons, List.mem_map]
    exact ⟨fun h ↦ h.elim Or.inl fun ⟨u, hu, hEq⟩ ↦ Or.inr ⟨u, hu, hEq.symm⟩,
      fun h ↦ h.elim Or.inl fun ⟨u, hu, hEq⟩ ↦ Or.inr ⟨u, hu, hEq.symm⟩⟩

/-- **Lemma 2.6**: for a non-simplicial slice polytope
`[[a₁, a₂, …, aₛ], [b₁, b₂, …, bₜ]]ₘ` (`s ≥ 1`, `t ≥ 2`), there are precisely `s + t + 1`
facets (`Convex.IsFacet`), namely `coordFacet` for `u ∈ a ++ b` and `hyperplaneFacet`, and a
facet omits `M_{a₁,b₁}` if and only if it is `[[a₂, …, aₛ], [b₁, …, bₜ]]ₘ` or
`[[a₁, …, aₛ], [b₂, …, bₜ]]ₘ`. -/
theorem facets_not_mem_midpoint {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) (hb' : b' ≠ []) :
    ValidSliceLists m a' (b₁ :: b') ∧
      ValidSliceLists m (a₁ :: a') b' ∧
      coordFacet m (a₁ :: a') (b₁ :: b') a₁ = slicePolytope m a' (b₁ :: b') ∧
      coordFacet m (a₁ :: a') (b₁ :: b') b₁ = slicePolytope m (a₁ :: a') b' ∧
      edgeMidpoint a₁ b₁ ∉ coordFacet m (a₁ :: a') (b₁ :: b') a₁ ∧
      edgeMidpoint a₁ b₁ ∉ coordFacet m (a₁ :: a') (b₁ :: b') b₁ ∧
      (∀ u ∈ a' ++ b', edgeMidpoint a₁ b₁ ∈ coordFacet m (a₁ :: a') (b₁ :: b') u) ∧
      edgeMidpoint a₁ b₁ ∈ hyperplaneFacet m (a₁ :: a') (b₁ :: b') ∧
      (∀ F : Set (Fin m → ℝ),
        Convex.IsFacet (slicePolytope m (a₁ :: a') (b₁ :: b')) F →
          (edgeMidpoint a₁ b₁ ∉ F ↔
            F = slicePolytope m a' (b₁ :: b') ∨ F = slicePolytope m (a₁ :: a') b')) := by
  have hval_left : ValidSliceLists m a' (b₁ :: b') :=
    ⟨(List.nodup_cons.mp hval.1).2, hval.2.1,
      fun _ hxa' hxb ↦ hval.2.2.1 (List.mem_cons_of_mem a₁ hxa') hxb, hval.2.2.2⟩
  have hval_right : ValidSliceLists m (a₁ :: a') b' :=
    ⟨hval.1, (List.nodup_cons.mp hval.2.1).2,
      fun _ hxa hxb' ↦ hval.2.2.1 hxa (List.mem_cons_of_mem b₁ hxb'), hb'⟩
  have hnot_mem : ∀ F : Set (Fin m → ℝ),
      Convex.IsFacet (slicePolytope m (a₁ :: a') (b₁ :: b')) F →
        (edgeMidpoint a₁ b₁ ∉ F ↔
          F = slicePolytope m a' (b₁ :: b') ∨ F = slicePolytope m (a₁ :: a') b') := by
    intro F hF
    rw [isFacet_slicePolytope_iff hval hb'] at hF
    constructor
    · intro hnot
      rcases hF with rfl | ⟨u, hu, rfl⟩
      · exact absurd (edgeMidpoint_mem_hyperplaneFacet hval) hnot
      · rcases List.mem_append.mp hu with hua | hub
        · rcases List.mem_cons.mp hua with rfl | hua'
          · exact Or.inl (coordFacet_head_left hval)
          · exact absurd (edgeMidpoint_mem_coordFacet_tail hval (List.mem_append_left b' hua')) hnot
        · rcases List.mem_cons.mp hub with rfl | hub'
          · exact Or.inr (coordFacet_head_right hval)
          · exact absurd (edgeMidpoint_mem_coordFacet_tail hval
              (List.mem_append_right a' hub')) hnot
    · rintro (rfl | rfl)
      · rw [← coordFacet_head_left hval]
        exact edgeMidpoint_not_mem_coordFacet_head_left hval
      · rw [← coordFacet_head_right hval]
        exact edgeMidpoint_not_mem_coordFacet_head_right hval
  exact ⟨hval_left, hval_right, coordFacet_head_left hval, coordFacet_head_right hval,
    edgeMidpoint_not_mem_coordFacet_head_left hval,
    edgeMidpoint_not_mem_coordFacet_head_right hval,
    fun _ hu ↦ edgeMidpoint_mem_coordFacet_tail hval hu,
    edgeMidpoint_mem_hyperplaneFacet hval, hnot_mem⟩

end Facets

end Papers.arxiv_1011_2039
