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
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Join

/-!
# Simplicial Subdivision of the Polytope `S⁻` (`Vmatrix`)

Formalization of Section 2.3 of Jia Xu and Yong Yao's paper
(`yaoyong.tex`), constructing a simplicial subdivision of
`[[a₁,…,aₛ], [b₁,…,bₜ]]ₘ`:

1. **Decomposition Theorem (Theorem 2.1)**: `decomposition_theorem` decomposes a slice polytope
   `[[a₁,…,aₛ], [b₁,…,bₜ]]ₘ` (`s ≥ 1`, `t ≥ 1`) into the union of
   `conv({M_{a₁,b₁}} ∪ [[a₂,…,aₛ], [b₁,…,bₜ]]ₘ)` and
   `conv({M_{a₁,b₁}} ∪ [[a₁,…,aₛ], [b₂,…,bₜ]]ₘ)`, and `decomposition_interior_disjoint` proves
   hyperplane separation along `y a₁ = y b₁` and disjointness of relative interiors across the two
   pieces when `t ≥ 2`.
2. **Algorithm 1 (`Vmatrix`)**: `vmatrixVertices` and `vmatrixSimplices` recursively construct the
   `(s + t - 1)`-simplices subdividing `[[a₁,…,aₛ], [b₁,…,bₜ]]ₘ`, and
   `isSimplicialSubdivision_vmatrixSimplices` proves all three simplicial-subdivision axioms.
3. **Simplex Count and Example 1 (Lemma 2.7 & Example 1)**: `length_vmatrixVertices` and
   `length_vmatrixVertices_specialSlice` prove that `Vmatrix` subdivides `Lₖ⁻` into `C(m - 1, k)`
   simplices, specialized in `example_1_subdivision_count` and `example_1_subdivision` to `L₂⁻` in
   `Δ₅` (`6` four-dimensional simplices).

## Main declarations

- `Papers.arxiv_1011_2039.decomposition_theorem`,
  `Papers.arxiv_1011_2039.mem_left_decomposition_piece_le`,
  `Papers.arxiv_1011_2039.mem_right_decomposition_piece_le`,
  `Papers.arxiv_1011_2039.decomposition_interior_disjoint`.
- `Papers.arxiv_1011_2039.vmatrixVertices`,
  `Papers.arxiv_1011_2039.vmatrixVertices_affineIndependent`,
  `Papers.arxiv_1011_2039.vmatrixSimplices`,
  `Papers.arxiv_1011_2039.isSimplicialSubdivision_vmatrixSimplices`.
- `Papers.arxiv_1011_2039.length_vmatrixVertices`,
  `Papers.arxiv_1011_2039.length_vmatrixVertices_specialSlice`,
  `Papers.arxiv_1011_2039.example_1_subdivision_count`,
  `Papers.arxiv_1011_2039.example_1_subdivision`.

## Source correspondence

Corresponds to `yaoyong.tex`, Section 2.3 (`yaoyong.tex:531-695`):
- Theorem 2.1 (`\label{thm}`, `yaoyong.tex:534-549`): `decomposition_theorem`,
  `mem_left_decomposition_piece_le`, `mem_right_decomposition_piece_le`,
  `decomposition_interior_disjoint`.
- Example 1 (`\label{eg1}`, `yaoyong.tex:560-630`): `example_1_subdivision_count`,
  `example_1_subdivision`.
- Algorithm 1 (`Vmatrix`, `yaoyong.tex:636-672`): `vmatrixVertices`,
  `vmatrixVertices_affineIndependent`, `vmatrixSimplices`,
  `isSimplicialSubdivision_vmatrixSimplices`.
- Lemma 2.7 (`\label{lem8}`, `yaoyong.tex:678-694`): `length_vmatrixVertices`,
  `length_vmatrixVertices_specialSlice`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1011_2039

open Set

/-! ### Decomposition Theorem (Theorem 2.1) -/

section Decomposition

private theorem coord_nonneg_of_mem_slice {m : ℕ} {a b : List (Fin m)}
    {y : Fin m → ℝ} (hy : y ∈ slicePolytope m a b) (u : Fin m) :
    0 ≤ y u :=
  hy.1.1 u

private theorem sum_coords_eq_one_of_mem_slice {m : ℕ} {a b : List (Fin m)}
    {y : Fin m → ℝ} (hy : y ∈ slicePolytope m a b) :
    ∑ u : Fin m, y u = 1 :=
  hy.1.2

private theorem validSliceLists_tail_left {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) :
    ValidSliceLists m a' (b₁ :: b') :=
  ⟨(List.nodup_cons.mp hval.1).2, hval.2.1,
    fun _ hxa' hxb ↦ hval.2.2.1 (List.mem_cons_of_mem a₁ hxa') hxb, hval.2.2.2⟩

private theorem validSliceLists_tail_right {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) (hb' : b' ≠ []) :
    ValidSliceLists m (a₁ :: a') b' :=
  ⟨hval.1, (List.nodup_cons.mp hval.2.1).2,
    fun _ hxa hxb' ↦ hval.2.2.1 hxa (List.mem_cons_of_mem b₁ hxb'), hb'⟩

private theorem coord_head_left_eq_zero {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) {y : Fin m → ℝ}
    (hy : y ∈ slicePolytope m a' (b₁ :: b')) :
    y a₁ = 0 :=
  hy.2.2 a₁ (List.nodup_cons.mp hval.1).1
    (fun h ↦ hval.2.2.1 (List.mem_cons_self ..) h)

private theorem coord_head_right_eq_zero {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) {y : Fin m → ℝ}
    (hy : y ∈ slicePolytope m (a₁ :: a') b') :
    y b₁ = 0 :=
  hy.2.2 b₁ (fun h ↦ hval.2.2.1 h (List.mem_cons_self ..))
    (List.nodup_cons.mp hval.2.1).1

private theorem slicePolytope_tail_left_subset {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) :
    slicePolytope m a' (b₁ :: b') ⊆ slicePolytope m (a₁ :: a') (b₁ :: b') := by
  intro y hy
  have ha1_not_a' : a₁ ∉ a' := (List.nodup_cons.mp hval.1).1
  have hya1 : y a₁ = 0 := coord_head_left_eq_zero hval hy
  have hcons : (a₁ :: a').toFinset = insert a₁ a'.toFinset := List.toFinset_cons
  refine ⟨hy.1, ?_, ?_⟩
  · rw [hcons, Finset.sum_insert (mt List.mem_toFinset.mp ha1_not_a'), hya1, zero_add]
    exact hy.2.1
  · intro k hka hkb
    exact hy.2.2 k (fun h ↦ hka (List.mem_cons_of_mem a₁ h)) hkb

private theorem slicePolytope_tail_right_subset {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) :
    slicePolytope m (a₁ :: a') b' ⊆ slicePolytope m (a₁ :: a') (b₁ :: b') := by
  intro y hy
  have hb1_not_b' : b₁ ∉ b' := (List.nodup_cons.mp hval.2.1).1
  have hyb1 : y b₁ = 0 := coord_head_right_eq_zero hval hy
  have hcons : (b₁ :: b').toFinset = insert b₁ b'.toFinset := List.toFinset_cons
  refine ⟨hy.1, ?_, ?_⟩
  · rw [hcons, Finset.sum_insert (mt List.mem_toFinset.mp hb1_not_b'), hyb1, zero_add]
    exact hy.2.1
  · intro k hka hkb
    exact hy.2.2 k hka (fun h ↦ hkb (List.mem_cons_of_mem b₁ h))

private theorem eq_edgeMidpoint_of_halves {m : ℕ} {a b : List (Fin m)}
    {y : Fin m → ℝ} (hy : y ∈ slicePolytope m a b) {i j : Fin m} (hij : i ≠ j)
    (hi : y i = 1 / 2) (hj : y j = 1 / 2) :
    y = edgeMidpoint i j := by
  have hsum0 : ∑ u ∈ (Finset.univ.erase j).erase i, y u = 0 := by
    have h1 := Finset.add_sum_erase Finset.univ y (Finset.mem_univ j)
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase j) y hi_mem
    linarith [sum_coords_eq_one_of_mem_slice hy]
  have hzero : ∀ u ∈ (Finset.univ.erase j).erase i, y u = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ coord_nonneg_of_mem_slice hy u).mp hsum0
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

private theorem two_coords_sum_le_one {m : ℕ} {a b : List (Fin m)}
    {y : Fin m → ℝ} (hy : y ∈ slicePolytope m a b) {i j : Fin m} (hij : i ≠ j) :
    y i + y j ≤ 1 := by
  have h1 := Finset.add_sum_erase Finset.univ y (Finset.mem_univ j)
  have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have h2 := Finset.add_sum_erase (Finset.univ.erase j) y hi_mem
  have hrest : 0 ≤ ∑ u ∈ (Finset.univ.erase j).erase i, y u :=
    Finset.sum_nonneg fun u _ ↦ coord_nonneg_of_mem_slice hy u
  linarith [sum_coords_eq_one_of_mem_slice hy]

private theorem sum_midpoint_head_left {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) :
    ∑ i ∈ (a₁ :: a').toFinset, edgeMidpoint a₁ b₁ i = 1 / 2 := by
  have ha1_not_a' : a₁ ∉ a' := (List.nodup_cons.mp hval.1).1
  have hab : a₁ ≠ b₁ := fun h ↦
    hval.2.2.1 (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
  rw [List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp ha1_not_a')]
  have h0 : ∑ i ∈ a'.toFinset, edgeMidpoint a₁ b₁ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hia1 : i ≠ a₁ := fun h ↦ ha1_not_a' (h ▸ List.mem_toFinset.mp hi)
    have hib1 : i ≠ b₁ := fun h ↦
      hval.2.2.1 (List.mem_cons_of_mem a₁ (List.mem_toFinset.mp hi))
        (h ▸ List.mem_cons_self ..)
    simp [edgeMidpoint_apply, hia1, hib1]
  rw [h0]
  simp [edgeMidpoint_apply, hab]

private theorem sum_midpoint_head_right {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) :
    ∑ j ∈ (b₁ :: b').toFinset, edgeMidpoint a₁ b₁ j = 1 / 2 := by
  have hb1_not_b' : b₁ ∉ b' := (List.nodup_cons.mp hval.2.1).1
  have hab : a₁ ≠ b₁ := fun h ↦
    hval.2.2.1 (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
  rw [List.toFinset_cons, Finset.sum_insert (mt List.mem_toFinset.mp hb1_not_b')]
  have h0 : ∑ j ∈ b'.toFinset, edgeMidpoint a₁ b₁ j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjb1 : j ≠ b₁ := fun h ↦ hb1_not_b' (h ▸ List.mem_toFinset.mp hj)
    have hja1 : j ≠ a₁ := fun h ↦
      hval.2.2.1 (h ▸ List.mem_cons_self ..)
        (List.mem_cons_of_mem b₁ (List.mem_toFinset.mp hj))
    simp [edgeMidpoint_apply, hja1, hjb1]
  rw [h0]
  simp [edgeMidpoint_apply, hab.symm]

/-- **Theorem 2.1 (Decomposition Theorem)**: a polytope `[[a₁, a₂, …, aₛ], [b₁, b₂, …, bₜ]]ₘ`
(`s ≥ 1`, `t ≥ 1`; non-simplicial when `t ≥ 2`) decomposes as the union of
`conv({M_{a₁,b₁}} ∪ [[a₂, …, aₛ], [b₁, …, bₜ]]ₘ)` and
`conv({M_{a₁,b₁}} ∪ [[a₁, …, aₛ], [b₂, …, bₜ]]ₘ)`. -/
theorem decomposition_theorem {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) :
    slicePolytope m (a₁ :: a') (b₁ :: b') =
      convexHull ℝ (insert (edgeMidpoint a₁ b₁) (slicePolytope m a' (b₁ :: b'))) ∪
        convexHull ℝ (insert (edgeMidpoint a₁ b₁) (slicePolytope m (a₁ :: a') b')) := by
  have hmid_mem : edgeMidpoint a₁ b₁ ∈ slicePolytope m (a₁ :: a') (b₁ :: b') :=
    edgeMidpoint_mem_slicePolytope hval.2.2.1 (List.mem_cons_self ..) (List.mem_cons_self ..)
  refine Set.Subset.antisymm ?_ (Set.union_subset
    (convexHull_min (Set.insert_subset hmid_mem (slicePolytope_tail_left_subset hval))
      (convex_slicePolytope m (a₁ :: a') (b₁ :: b')))
    (convexHull_min (Set.insert_subset hmid_mem (slicePolytope_tail_right_subset hval))
      (convex_slicePolytope m (a₁ :: a') (b₁ :: b'))))
  intro y hy
  have hab : a₁ ≠ b₁ := fun h ↦
    hval.2.2.1 (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
  by_cases hymid : y = edgeMidpoint a₁ b₁
  · exact Or.inl (subset_convexHull ℝ _ (hymid ▸ Set.mem_insert _ _))
  have hnot_halves : ¬ (y a₁ = 1 / 2 ∧ y b₁ = 1 / 2) := fun ⟨h1, h2⟩ ↦
    hymid (eq_edgeMidpoint_of_halves hy hab h1 h2)
  have hsum_le : y a₁ + y b₁ ≤ 1 := two_coords_sum_le_one hy hab
  have ha1_nonneg : 0 ≤ y a₁ := coord_nonneg_of_mem_slice hy a₁
  have hb1_nonneg : 0 ≤ y b₁ := coord_nonneg_of_mem_slice hy b₁
  have ha1_not_a' : a₁ ∉ a' := (List.nodup_cons.mp hval.1).1
  have hb1_not_b' : b₁ ∉ b' := (List.nodup_cons.mp hval.2.1).1
  by_cases hle : y a₁ ≤ y b₁
  · left
    have ha1_lt : y a₁ < 1 / 2 := by
      by_contra hge
      push Not at hge
      exact hnot_halves ⟨by linarith, by linarith⟩
    set r : ℝ := 2 * y a₁
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_lt_one : r < 1 := by simp only [r]; linarith
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
    have h1r_ne : 1 - r ≠ 0 := h1r_pos.ne'
    let z : Fin m → ℝ := (1 - r)⁻¹ • (y - r • edgeMidpoint a₁ b₁)
    have hz_a1 : z a₁ = 0 := by
      simp only [z, r, Pi.smul_apply, Pi.sub_apply, edgeMidpoint_apply, ↓reduceIte, hab,
        smul_eq_mul]
      ring
    have hz_mem : z ∈ slicePolytope m a' (b₁ :: b') := by
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨fun u ↦ ?_, ?_⟩
        · by_cases hua1 : u = a₁
          · rw [hua1, hz_a1]
          · by_cases hub1 : u = b₁
            · subst hub1
              simp only [z, r, Pi.smul_apply, Pi.sub_apply, edgeMidpoint_apply, ↓reduceIte,
                hab.symm, smul_eq_mul]
              refine mul_nonneg (inv_nonneg.mpr h1r_pos.le) ?_
              linarith
            · simp only [z, Pi.smul_apply, Pi.sub_apply, edgeMidpoint_apply, hua1, hub1,
                ↓reduceIte, add_zero, zero_div, mul_zero, sub_zero, smul_eq_mul]
              exact mul_nonneg (inv_nonneg.mpr h1r_pos.le) (coord_nonneg_of_mem_slice hy u)
        · simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, sum_coords_eq_one_of_mem_slice hy, sum_edgeMidpoint]
          field_simp [h1r_ne]
      · have hsum_a : ∑ i ∈ a'.toFinset, z i =
            (1 - r)⁻¹ * ((∑ i ∈ (a₁ :: a').toFinset, y i) - r * (1 / 2)) := by
          rw [← zero_add (∑ i ∈ a'.toFinset, z i), ← hz_a1,
            ← Finset.sum_insert (mt List.mem_toFinset.mp ha1_not_a'), ← List.toFinset_cons]
          simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, sum_midpoint_head_left hval]
        have hsum_b : ∑ j ∈ (b₁ :: b').toFinset, z j =
            (1 - r)⁻¹ * ((∑ j ∈ (b₁ :: b').toFinset, y j) - r * (1 / 2)) := by
          simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, sum_midpoint_head_right hval]
        rw [hsum_a, hsum_b, ← mul_sub]
        refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr h1r_pos.le) ?_
        linarith [hy.2.1]
      · intro k hka' hkb
        by_cases hka1 : k = a₁
        · exact hka1 ▸ hz_a1
        · have hka : k ∉ a₁ :: a' := fun h ↦ (List.mem_cons.mp h).elim hka1 hka'
          have hkb1 : k ≠ b₁ := fun h ↦ hkb (h ▸ List.mem_cons_self ..)
          simp [z, hy.2.2 k hka hkb, edgeMidpoint_apply, hka1, hkb1]
    have hy_eq : (1 - r) • z + r • edgeMidpoint a₁ b₁ = y := by
      simp only [z, smul_smul, mul_inv_cancel₀ h1r_ne, one_smul, sub_add_cancel]
    rw [← hy_eq]
    exact convex_convexHull ℝ _
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hz_mem))
      (subset_convexHull ℝ _ (Set.mem_insert _ _))
      h1r_pos.le hr_nonneg (sub_add_cancel 1 r)
  · right
    push Not at hle
    have hb1_lt : y b₁ < 1 / 2 := by linarith
    set r : ℝ := 2 * y b₁
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_lt_one : r < 1 := by simp only [r]; linarith
    have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
    have h1r_ne : 1 - r ≠ 0 := h1r_pos.ne'
    let z : Fin m → ℝ := (1 - r)⁻¹ • (y - r • edgeMidpoint a₁ b₁)
    have hz_b1 : z b₁ = 0 := by
      simp only [z, r, Pi.smul_apply, Pi.sub_apply, edgeMidpoint_apply, ↓reduceIte, hab.symm,
        smul_eq_mul]
      ring
    have hz_mem : z ∈ slicePolytope m (a₁ :: a') b' := by
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨fun u ↦ ?_, ?_⟩
        · by_cases hub1 : u = b₁
          · rw [hub1, hz_b1]
          · by_cases hua1 : u = a₁
            · subst hua1
              simp only [z, r, Pi.smul_apply, Pi.sub_apply, edgeMidpoint_apply, ↓reduceIte, hab,
                smul_eq_mul]
              refine mul_nonneg (inv_nonneg.mpr h1r_pos.le) ?_
              linarith
            · simp only [z, Pi.smul_apply, Pi.sub_apply, edgeMidpoint_apply, hua1, hub1,
                ↓reduceIte, add_zero, zero_div, mul_zero, sub_zero, smul_eq_mul]
              exact mul_nonneg (inv_nonneg.mpr h1r_pos.le) (coord_nonneg_of_mem_slice hy u)
        · simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, sum_coords_eq_one_of_mem_slice hy, sum_edgeMidpoint]
          field_simp [h1r_ne]
      · have hsum_a : ∑ i ∈ (a₁ :: a').toFinset, z i =
            (1 - r)⁻¹ * ((∑ i ∈ (a₁ :: a').toFinset, y i) - r * (1 / 2)) := by
          simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, sum_midpoint_head_left hval]
        have hsum_b : ∑ j ∈ b'.toFinset, z j =
            (1 - r)⁻¹ * ((∑ j ∈ (b₁ :: b').toFinset, y j) - r * (1 / 2)) := by
          rw [← zero_add (∑ j ∈ b'.toFinset, z j), ← hz_b1,
            ← Finset.sum_insert (mt List.mem_toFinset.mp hb1_not_b'), ← List.toFinset_cons]
          simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, sum_midpoint_head_right hval]
        rw [hsum_a, hsum_b, ← mul_sub]
        refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr h1r_pos.le) ?_
        linarith [hy.2.1]
      · intro k hka hkb'
        by_cases hkb1 : k = b₁
        · exact hkb1 ▸ hz_b1
        · have hkb : k ∉ b₁ :: b' := fun h ↦ (List.mem_cons.mp h).elim hkb1 hkb'
          have hka1 : k ≠ a₁ := fun h ↦ hka (h ▸ List.mem_cons_self ..)
          simp [z, hy.2.2 k hka hkb, edgeMidpoint_apply, hka1, hkb1]
    have hy_eq : (1 - r) • z + r • edgeMidpoint a₁ b₁ = y := by
      simp only [z, smul_smul, mul_inv_cancel₀ h1r_ne, one_smul, sub_add_cancel]
    rw [← hy_eq]
    exact convex_convexHull ℝ _
      (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hz_mem))
      (subset_convexHull ℝ _ (Set.mem_insert _ _))
      h1r_pos.le hr_nonneg (sub_add_cancel 1 r)

/-- On the left decomposition piece `conv({M_{a₁,b₁}} ∪ [[a₂, …, aₛ], [b₁, …, bₜ]]ₘ)`, every
point satisfies `y a₁ ≤ y b₁`. -/
theorem mem_left_decomposition_piece_le {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) {y : Fin m → ℝ}
    (hy : y ∈ convexHull ℝ (insert (edgeMidpoint a₁ b₁) (slicePolytope m a' (b₁ :: b')))) :
    y a₁ ≤ y b₁ := by
  have hcvx : Convex ℝ {x : Fin m → ℝ | x a₁ ≤ x b₁} := fun x hx z hz c d hc hd _ ↦ by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hz ⊢; nlinarith
  refine convexHull_min ?_ hcvx hy
  rintro z (rfl | hz)
  · simp only [Set.mem_ofPred_eq, edgeMidpoint_apply, ↓reduceIte]
    by_cases h : a₁ = b₁
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp only [Set.mem_ofPred_eq, coord_head_left_eq_zero hval hz]
    exact coord_nonneg_of_mem_slice hz b₁

/-- On the right decomposition piece `conv({M_{a₁,b₁}} ∪ [[a₁, …, aₛ], [b₂, …, bₜ]]ₘ)`, every
point satisfies `y b₁ ≤ y a₁`. -/
theorem mem_right_decomposition_piece_le {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) {y : Fin m → ℝ}
    (hy : y ∈ convexHull ℝ (insert (edgeMidpoint a₁ b₁) (slicePolytope m (a₁ :: a') b'))) :
    y b₁ ≤ y a₁ := by
  have hcvx : Convex ℝ {x : Fin m → ℝ | x b₁ ≤ x a₁} := fun x hx z hz c d hc hd _ ↦ by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hz ⊢; nlinarith
  refine convexHull_min ?_ hcvx hy
  rintro z (rfl | hz)
  · simp only [Set.mem_ofPred_eq, edgeMidpoint_apply, ↓reduceIte]
    by_cases h : a₁ = b₁
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp only [Set.mem_ofPred_eq, coord_head_right_eq_zero hval hz]
    exact coord_nonneg_of_mem_slice hz a₁

private theorem slicePolytope_subset_affineSpan_stdVertex {m : ℕ} {a b : List (Fin m)}
    {y : Fin m → ℝ} (hy : y ∈ slicePolytope m a b) :
    y ∈ affineSpan ℝ (((a ++ b).toFinset.image stdVertex : Finset (Fin m → ℝ)) :
      Set (Fin m → ℝ)) := by
  let S : Finset (Fin m) := (a ++ b).toFinset
  have hsupp : ∀ u ∉ S, y u = 0 := fun u hu ↦ by
    simp only [S, List.mem_toFinset, List.mem_append, not_or] at hu
    exact hy.2.2 u hu.1 hu.2
  have hsum : ∑ u ∈ S, y u = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ S) (fun u _ hu ↦ hsupp u hu)]
    exact sum_coords_eq_one_of_mem_slice hy
  have hy_comb : Finset.univ.affineCombination ℝ (fun u : S ↦ stdVertex u.1) (fun u : S ↦ y u.1) =
      y := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ (by rwa [Finset.sum_coe_sort S y])]
    ext k
    rw [Finset.sum_apply, Finset.sum_coe_sort S (fun u ↦ (y u • stdVertex u) k)]
    simp only [Pi.smul_apply, stdVertex_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hkS : k ∈ S <;> simp [hkS, hsupp]
  rw [← hy_comb]
  refine Set.mem_of_mem_of_subset
    (affineCombination_mem_affineSpan (by rwa [Finset.sum_coe_sort S y]) _) (affineSpan_mono ℝ ?_)
  rintro _ ⟨u, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem stdVertex u.2)

private theorem finrank_vectorSpan_insert_stdVertex_le {m : ℕ} {a₁ b₁ : Fin m}
    {a' b' : List (Fin m)} (hb' : b' ≠ []) :
    Module.finrank ℝ (vectorSpan ℝ
      ((insert (edgeMidpoint a₁ b₁) ((a' ++ b').toFinset.image stdVertex) :
        Finset (Fin m → ℝ)) : Set (Fin m → ℝ))) ≤
      (a₁ :: a').length + (b₁ :: b').length - 2 := by
  let V : Finset (Fin m → ℝ) := insert (edgeMidpoint a₁ b₁) ((a' ++ b').toFinset.image stdVertex)
  have hb'_pos : 1 ≤ b'.length := List.length_pos_of_ne_nil hb'
  have hcard_V : V.card ≤ ((a₁ :: a').length + (b₁ :: b').length - 2) + 1 := by
    calc
      V.card ≤ ((a' ++ b').toFinset.image stdVertex).card + 1 := Finset.card_insert_le _ _
      _ ≤ (a' ++ b').toFinset.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ (a' ++ b').length + 1 := Nat.add_le_add_right (List.toFinset_card_le _) 1
      _ = ((a₁ :: a').length + (b₁ :: b').length - 2) + 1 := by
        simp only [List.length_append, List.length_cons]; omega
  rcases Nat.eq_zero_or_pos V.card with h0 | hpos
  · have hVempty : (V : Set (Fin m → ℝ)) = ∅ := Finset.coe_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    change Module.finrank ℝ (vectorSpan ℝ (V : Set (Fin m → ℝ))) ≤ _
    rw [hVempty, vectorSpan_empty]; simp
  · have hVcard : V.card = (V.card - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    have h1 := finrank_vectorSpan_range_le ℝ (fun x : V ↦ (x : Fin m → ℝ)) (by simpa using hVcard)
    have hrange : Set.range (fun x : V ↦ (x : Fin m → ℝ)) = (V : Set (Fin m → ℝ)) :=
      Subtype.range_coe
    rw [hrange] at h1
    change Module.finrank ℝ (vectorSpan ℝ (V : Set (Fin m → ℝ))) ≤ _
    omega

private theorem left_simplex_interior_strict_lt {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) (hb' : b' ≠ [])
    {σ₁ : Affine.Simplex ℝ (Fin m → ℝ) ((a₁ :: a').length + (b₁ :: b').length - 1)}
    (hσ₁ : Set.range σ₁.points ⊆
      insert (edgeMidpoint a₁ b₁) (slicePolytope m a' (b₁ :: b')))
    {y : Fin m → ℝ} (hy : y ∈ σ₁.interior) :
    y a₁ < y b₁ := by
  have hle : ∀ i, σ₁.points i a₁ ≤ σ₁.points i b₁ := fun i ↦ by
    rcases hσ₁ (Set.mem_range_self i) with hmid | hz
    · rw [hmid]; simp only [edgeMidpoint_apply, ↓reduceIte]
      by_cases h : a₁ = b₁
      · subst h; simp
      · simp [h, Ne.symm h]
    · rw [coord_head_left_eq_zero hval hz]; exact coord_nonneg_of_mem_slice hz b₁
  have hex : ∃ i₀, σ₁.points i₀ a₁ < σ₁.points i₀ b₁ := by
    by_contra hall
    push Not at hall
    let V : Finset (Fin m → ℝ) := insert (edgeMidpoint a₁ b₁) ((a' ++ b').toFinset.image stdVertex)
    have hsub_span : Set.range σ₁.points ⊆ affineSpan ℝ (V : Set (Fin m → ℝ)) := by
      rintro _ ⟨i, rfl⟩
      rcases hσ₁ (Set.mem_range_self i) with hmid | hz
      · rw [hmid]; exact subset_affineSpan ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      · have hza1 : σ₁.points i a₁ = 0 := coord_head_left_eq_zero hval hz
        have hzb1_nonneg : 0 ≤ σ₁.points i b₁ := coord_nonneg_of_mem_slice hz b₁
        have hzb1 : σ₁.points i b₁ = 0 := by linarith [hall i]
        have hz' : σ₁.points i ∈ slicePolytope m a' b' := by
          refine ⟨hz.1, ?_, fun k hka' hkb' ↦ ?_⟩
          · have hsum_b := hz.2.1
            rw [List.toFinset_cons,
              Finset.sum_insert (mt List.mem_toFinset.mp (List.nodup_cons.mp hval.2.1).1),
              hzb1, zero_add] at hsum_b
            exact hsum_b
          · by_cases hkb1 : k = b₁
            · exact hkb1 ▸ hzb1
            · exact hz.2.2 k hka' (fun h ↦ (List.mem_cons.mp h).elim hkb1 hkb')
        exact affineSpan_mono ℝ (Finset.coe_subset.mpr (Finset.subset_insert _ _))
          (slicePolytope_subset_affineSpan_stdVertex hz')
    have hvs_le : vectorSpan ℝ (Set.range σ₁.points) ≤ vectorSpan ℝ (V : Set (Fin m → ℝ)) := by
      rw [← direction_affineSpan (k := ℝ),
        ← direction_affineSpan (k := ℝ) (s := (V : Set (Fin m → ℝ)))]
      exact AffineSubspace.direction_le (affineSpan_le.mpr hsub_span)
    have hb'_pos : 1 ≤ b'.length := List.length_pos_of_ne_nil hb'
    exact (affineIndependent_iff_not_finrank_vectorSpan_le ℝ σ₁.points
      (n := (a₁ :: a').length + (b₁ :: b').length - 2)
      (by simp only [Fintype.card_fin, List.length_cons]; omega)).mp σ₁.independent
      ((Submodule.finrank_mono hvs_le).trans (finrank_vectorSpan_insert_stdVertex_le hb'))
  rcases hy with ⟨w, hw_sum, hw_mem, rfl⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hw_mem i).1.le)
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hw_mem i₀).1⟩

private theorem right_simplex_interior_strict_lt {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) (hb' : b' ≠ [])
    {σ₂ : Affine.Simplex ℝ (Fin m → ℝ) ((a₁ :: a').length + (b₁ :: b').length - 1)}
    (hσ₂ : Set.range σ₂.points ⊆
      insert (edgeMidpoint a₁ b₁) (slicePolytope m (a₁ :: a') b'))
    {y : Fin m → ℝ} (hy : y ∈ σ₂.interior) :
    y b₁ < y a₁ := by
  have hle : ∀ i, σ₂.points i b₁ ≤ σ₂.points i a₁ := fun i ↦ by
    rcases hσ₂ (Set.mem_range_self i) with hmid | hz
    · rw [hmid]; simp only [edgeMidpoint_apply, ↓reduceIte]
      by_cases h : a₁ = b₁
      · subst h; simp
      · simp [h, Ne.symm h]
    · rw [coord_head_right_eq_zero hval hz]; exact coord_nonneg_of_mem_slice hz a₁
  have hex : ∃ i₀, σ₂.points i₀ b₁ < σ₂.points i₀ a₁ := by
    by_contra hall
    push Not at hall
    let V : Finset (Fin m → ℝ) := insert (edgeMidpoint a₁ b₁) ((a' ++ b').toFinset.image stdVertex)
    have hsub_span : Set.range σ₂.points ⊆ affineSpan ℝ (V : Set (Fin m → ℝ)) := by
      rintro _ ⟨i, rfl⟩
      rcases hσ₂ (Set.mem_range_self i) with hmid | hz
      · rw [hmid]; exact subset_affineSpan ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      · have hzb1 : σ₂.points i b₁ = 0 := coord_head_right_eq_zero hval hz
        have hza1_nonneg : 0 ≤ σ₂.points i a₁ := coord_nonneg_of_mem_slice hz a₁
        have hza1 : σ₂.points i a₁ = 0 := by linarith [hall i]
        have hz' : σ₂.points i ∈ slicePolytope m a' b' := by
          refine ⟨hz.1, ?_, fun k hka' hkb' ↦ ?_⟩
          · have hsum_a := hz.2.1
            rw [List.toFinset_cons,
              Finset.sum_insert (mt List.mem_toFinset.mp (List.nodup_cons.mp hval.1).1),
              hza1, zero_add] at hsum_a
            exact hsum_a
          · by_cases hka1 : k = a₁
            · exact hka1 ▸ hza1
            · exact hz.2.2 k (fun h ↦ (List.mem_cons.mp h).elim hka1 hka') hkb'
        exact affineSpan_mono ℝ (Finset.coe_subset.mpr (Finset.subset_insert _ _))
          (slicePolytope_subset_affineSpan_stdVertex hz')
    have hvs_le : vectorSpan ℝ (Set.range σ₂.points) ≤ vectorSpan ℝ (V : Set (Fin m → ℝ)) := by
      rw [← direction_affineSpan (k := ℝ),
        ← direction_affineSpan (k := ℝ) (s := (V : Set (Fin m → ℝ)))]
      exact AffineSubspace.direction_le (affineSpan_le.mpr hsub_span)
    have hb'_pos : 1 ≤ b'.length := List.length_pos_of_ne_nil hb'
    exact (affineIndependent_iff_not_finrank_vectorSpan_le ℝ σ₂.points
      (n := (a₁ :: a').length + (b₁ :: b').length - 2)
      (by simp only [Fintype.card_fin, List.length_cons]; omega)).mp σ₂.independent
      ((Submodule.finrank_mono hvs_le).trans (finrank_vectorSpan_insert_stdVertex_le hb'))
  rcases hy with ⟨w, hw_sum, hw_mem, rfl⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hw_mem i).1.le)
    ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hw_mem i₀).1⟩

/-- The two pieces of Theorem 2.1 are separated by the hyperplane `y a₁ = y b₁`, so any two
full-dimensional simplices `σ₁` in the left piece and `σ₂` in the right piece have disjoint
relative interiors. -/
theorem decomposition_interior_disjoint {m : ℕ} {a₁ b₁ : Fin m} {a' b' : List (Fin m)}
    (hval : ValidSliceLists m (a₁ :: a') (b₁ :: b')) (hb' : b' ≠ [])
    {σ₁ σ₂ : Affine.Simplex ℝ (Fin m → ℝ) ((a₁ :: a').length + (b₁ :: b').length - 1)}
    (hσ₁ : Set.range σ₁.points ⊆
      insert (edgeMidpoint a₁ b₁) (slicePolytope m a' (b₁ :: b')))
    (hσ₂ : Set.range σ₂.points ⊆
      insert (edgeMidpoint a₁ b₁) (slicePolytope m (a₁ :: a') b')) :
    Disjoint σ₁.interior σ₂.interior := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  linarith [left_simplex_interior_strict_lt hval hb' hσ₁ hy₁,
    right_simplex_interior_strict_lt hval hb' hσ₂ hy₂]

end Decomposition

/-! ### Algorithm 1 (`Vmatrix`) -/

section Vmatrix

/-- Vertex tuples produced by **Algorithm 1 (`Vmatrix`)** recursively subdividing
`[[a₁, …, aₛ], [b₁, …, bₜ]]ₘ` into `(s + t - 1)`-simplices. -/
def vmatrixVertices {m : ℕ} (a b : List (Fin m)) :
    List (Fin (a.length + b.length) → (Fin m → ℝ)) :=
  match a, b with
  | [], b =>
    [fun j ↦ stdVertex (b.get (j.cast (Nat.zero_add b.length)))]
  | _ :: _, [] => []
  | a₁ :: a', [b₁] =>
    [Fin.cases (stdVertex b₁) (fun i ↦ edgeMidpoint ((a₁ :: a').get i) b₁)]
  | a₁ :: a', b₁ :: b₂ :: b'' =>
    let left := (vmatrixVertices a' (b₁ :: b₂ :: b'')).map fun pts ↦
      Fin.cases (edgeMidpoint a₁ b₁)
        (fun i ↦ pts (i.cast (by simp; omega)))
    let right := (vmatrixVertices (a₁ :: a') (b₂ :: b'')).map fun pts ↦
      Fin.cases (edgeMidpoint a₁ b₁) (fun i ↦ pts i)
    left ++ right
termination_by a.length + b.length

@[simp]
private theorem vmatrixVertices_nil {m : ℕ} (b : List (Fin m)) :
    vmatrixVertices [] b = [fun j ↦ stdVertex (b.get (j.cast (Nat.zero_add b.length)))] := by
  simp [vmatrixVertices]

@[simp]
private theorem vmatrixVertices_cons_singleton {m : ℕ} (a₁ : Fin m) (a' : List (Fin m))
    (b₁ : Fin m) :
    vmatrixVertices (a₁ :: a') [b₁] =
      [Fin.cases (stdVertex b₁) (fun i ↦ edgeMidpoint ((a₁ :: a').get i) b₁)] := by
  simp [vmatrixVertices]

private theorem vmatrixVertices_cons_cons_cons {m : ℕ} (a₁ b₁ b₂ : Fin m)
    (a' b'' : List (Fin m)) :
    vmatrixVertices (a₁ :: a') (b₁ :: b₂ :: b'') =
      ((vmatrixVertices a' (b₁ :: b₂ :: b'')).map fun pts ↦
        Fin.cases (edgeMidpoint a₁ b₁) (fun i ↦ pts (i.cast (by simp; omega)))) ++
      ((vmatrixVertices (a₁ :: a') (b₂ :: b'')).map fun pts ↦
        Fin.cases (edgeMidpoint a₁ b₁) (fun i ↦ pts i)) := by
  simp [vmatrixVertices]

private theorem affineIndependent_prependVertex {m d : ℕ} {p₀ : Fin m → ℝ}
    {pts : Fin (d + 1) → (Fin m → ℝ)} (hpts : AffineIndependent ℝ pts)
    (hp₀ : p₀ ∉ affineSpan ℝ (Set.range pts)) :
    AffineIndependent ℝ (Fin.cases p₀ pts : Fin (d + 2) → (Fin m → ℝ)) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_vsub
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ _ _ hw_sum
    (0 : Fin m → ℝ), Finset.weightedVSubOfPoint_apply] at hw_vsub
  rw [Fin.sum_univ_succ] at hw_vsub
  rw [Fin.sum_univ_succ] at hw_sum
  simp only [vsub_eq_sub, sub_zero, Fin.cases_zero, Fin.cases_succ] at hw_vsub
  have hw0 : w 0 = 0 := by
    by_contra hw0_ne
    let c : Fin (d + 1) → ℝ := fun i ↦ -(w i.succ / w 0)
    have hc_sum : ∑ i : Fin (d + 1), c i = 1 := by
      have hsub : ∑ i : Fin (d + 1), w i.succ = -w 0 := by linarith
      simp only [c, Finset.sum_neg_distrib, div_eq_mul_inv, ← Finset.sum_mul, hsub, neg_mul,
        neg_neg, mul_inv_cancel₀ hw0_ne]
    have hp₀_eq : Finset.univ.affineCombination ℝ pts c = p₀ := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hc_sum]
      ext k
      have hk := congr_fun hw_vsub k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hk ⊢
      have hsum_k : ∑ i : Fin (d + 1), w i.succ * pts i k = -(w 0 * p₀ k) := by linarith
      simp only [c, neg_mul, Finset.sum_neg_distrib, div_eq_mul_inv, mul_comm _ (w 0)⁻¹,
        mul_assoc, ← Finset.mul_sum, hsum_k]
      field_simp [hw0_ne]
    exact hp₀ (hp₀_eq ▸ affineCombination_mem_affineSpan hc_sum _)
  have hwi : ∀ i : Fin (d + 1), w i.succ = 0 := by
    have hw_sum' : ∑ i : Fin (d + 1), w i.succ = 0 := by linarith
    have hw_vsub' : Finset.univ.weightedVSub pts (fun i ↦ w i.succ) = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ _ _ hw_sum'
        (0 : Fin m → ℝ), Finset.weightedVSubOfPoint_apply]
      simpa [hw0] using hw_vsub
    exact (affineIndependent_iff_of_fintype ℝ pts).mp hpts _ hw_sum' hw_vsub'
  exact Fin.cases hw0 hwi

private theorem not_mem_affineSpan_of_coord_eq_zero {m : ℕ} {S : Set (Fin m → ℝ)} {u : Fin m}
    (hS : ∀ z ∈ S, z u = 0) {p₀ : Fin m → ℝ} (hp₀ : p₀ u ≠ 0) :
    p₀ ∉ affineSpan ℝ S := by
  intro hp₀_mem
  let K : AffineSubspace ℝ (Fin m → ℝ) := (LinearMap.ker (LinearMap.proj u)).toAffineSubspace
  exact hp₀ ((affineSpan_le.mpr fun z hz ↦ hS z hz : affineSpan ℝ S ≤ K) hp₀_mem)

private theorem vmatrixVertices_subset_slicePolytope {m : ℕ} (a b : List (Fin m))
    (hval : ValidSliceLists m a b) {pts : Fin (a.length + b.length) → (Fin m → ℝ)}
    (hpts : pts ∈ vmatrixVertices a b) :
    Set.range pts ⊆ slicePolytope m a b := by
  fun_induction vmatrixVertices a b with
  | case1 b =>
    simp only [List.mem_singleton] at hpts; subst hpts
    rintro _ ⟨j, rfl⟩
    exact stdVertex_mem_slicePolytope hval.2.2.1 (List.get_mem ..)
  | case2 _ _ => simp at hpts
  | case3 a₁ a' b₁ =>
    simp only [List.mem_singleton] at hpts; subst hpts
    rintro _ ⟨k, rfl⟩
    refine Fin.cases (stdVertex_mem_slicePolytope hval.2.2.1 (List.mem_cons_self ..)) ?_ k
    exact fun i ↦
      edgeMidpoint_mem_slicePolytope hval.2.2.1 (List.get_mem ..) (List.mem_cons_self ..)
  | case4 a₁ a' b₁ b₂ b'' _ _ ih_left ih_right =>
    change pts ∈ ((vmatrixVertices a' (b₁ :: b₂ :: b'')).map fun pts' ↦
        Fin.cases (edgeMidpoint a₁ b₁) (fun i ↦ pts' (i.cast (by simp; omega)))) ++
      ((vmatrixVertices (a₁ :: a') (b₂ :: b'')).map fun pts' ↦
        Fin.cases (edgeMidpoint a₁ b₁) (fun i ↦ pts' i)) at hpts
    simp only [List.mem_append, List.mem_map] at hpts
    have hmid : edgeMidpoint a₁ b₁ ∈ slicePolytope m (a₁ :: a') (b₁ :: b₂ :: b'') :=
      edgeMidpoint_mem_slicePolytope hval.2.2.1 (List.mem_cons_self ..) (List.mem_cons_self ..)
    rcases hpts with ⟨pts', hpts', rfl⟩ | ⟨pts', hpts', rfl⟩
    · have hsub := (ih_left (validSliceLists_tail_left hval) hpts').trans
        (slicePolytope_tail_left_subset hval)
      rintro _ ⟨k, rfl⟩
      exact Fin.cases hmid (fun i ↦ hsub (Set.mem_range_self _)) k
    · have hsub := (ih_right (validSliceLists_tail_right hval (List.cons_ne_nil _ _)) hpts').trans
        (slicePolytope_tail_right_subset hval)
      rintro _ ⟨k, rfl⟩
      exact Fin.cases hmid (fun i ↦ hsub (Set.mem_range_self _)) k

private theorem affineIndependent_comp_finCast {m n₁ n₂ : ℕ} (h : n₁ = n₂)
    {f : Fin n₂ → (Fin m → ℝ)} (hf : AffineIndependent ℝ f) :
    AffineIndependent ℝ (fun i : Fin n₁ ↦ f (i.cast h)) :=
  (affineIndependent_equiv (k := ℝ) (finCongr h)).2 hf

/-- Every vertex tuple returned by `vmatrixVertices a b` for valid slice lists `(a, b)` is
affinely independent. -/
theorem vmatrixVertices_affineIndependent {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) {pts : Fin (a.length + b.length) → (Fin m → ℝ)}
    (hpts : pts ∈ vmatrixVertices a b) :
    AffineIndependent ℝ pts := by
  fun_induction vmatrixVertices a b with
  | case1 b =>
    simp only [List.mem_singleton] at hpts
    subst hpts
    rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hw_vsub j₀
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ _ _ hw_sum
      (0 : Fin m → ℝ), Finset.weightedVSubOfPoint_apply] at hw_vsub
    have heval0 := congr_fun hw_vsub (b.get (j₀.cast (Nat.zero_add b.length)))
    simp only [Finset.sum_apply, Pi.smul_apply, vsub_eq_sub, sub_zero, stdVertex_apply,
      smul_eq_mul, Pi.zero_apply] at heval0
    have huniq : ∀ j : Fin ([].length + b.length),
        w j * (if b.get (j₀.cast (Nat.zero_add b.length)) =
          b.get (j.cast (Nat.zero_add b.length)) then (1 : ℝ) else 0) =
          if j = j₀ then w j₀ else 0 := by
      intro j
      by_cases hj : j = j₀
      · subst hj; simp
      · have hne : b.get (j₀.cast (Nat.zero_add b.length)) ≠
            b.get (j.cast (Nat.zero_add b.length)) := by
          intro heq
          have hfin := List.nodup_iff_injective_get.mp hval.2.1 heq
          have hval_eq : (j₀.cast (Nat.zero_add b.length)).val =
              (j.cast (Nat.zero_add b.length)).val := congr_arg Fin.val hfin
          simp only [Fin.val_cast] at hval_eq
          exact hj (Fin.ext hval_eq.symm)
        simp only [hj, ↓reduceIte, hne, mul_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ huniq j] at heval0
    simpa using heval0
  | case2 _ _ =>
    simp at hpts
  | case3 a₁ a' b₁ =>
    simp only [List.mem_singleton] at hpts
    subst hpts
    rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hw_vsub
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ _ _ hw_sum
      (0 : Fin m → ℝ), Finset.weightedVSubOfPoint_apply] at hw_vsub
    simp only [List.length_singleton] at hw_vsub hw_sum
    rw [Fin.sum_univ_succ] at hw_vsub
    rw [Fin.sum_univ_succ] at hw_sum
    have hwi : ∀ i : Fin (a₁ :: a').length, w i.succ = 0 := by
      intro i₀
      let u : Fin m := (a₁ :: a').get i₀
      have hub1 : u ≠ b₁ := fun h ↦
        hval.2.2.1 (List.get_mem (a₁ :: a') i₀) (h ▸ (List.mem_cons_self : b₁ ∈ b₁ :: []))
      have heval := congr_fun hw_vsub u
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, vsub_eq_sub, sub_zero,
        Fin.cases_zero, Fin.cases_succ, stdVertex_apply, edgeMidpoint_apply, hub1,
        ↓reduceIte, add_zero, smul_eq_mul, Pi.zero_apply] at heval
      have huniq : ∀ i : Fin (a₁ :: a').length,
          w i.succ * ((if u = (a₁ :: a').get i then (1 : ℝ) else 0) / 2) =
            if i = i₀ then w i₀.succ / 2 else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp [u, div_eq_mul_inv]
        · have hne : u ≠ (a₁ :: a').get i := fun heq ↦
            hi (List.nodup_iff_injective_get.mp hval.1 heq.symm)
          simp only [hi, ↓reduceIte, hne, zero_div, mul_zero]
      rw [Finset.sum_congr rfl fun i _ ↦ huniq i] at heval
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
      linarith
    intro k
    refine Fin.cases ?_ hwi k
    simp only [hwi, Finset.sum_const_zero, add_zero] at hw_sum
    exact hw_sum
  | case4 a₁ a' b₁ b₂ b'' _ _ ih_left ih_right =>
    have hab : a₁ ≠ b₁ := fun h ↦
      hval.2.2.1 (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
    change pts ∈ ((vmatrixVertices a' (b₁ :: b₂ :: b'')).map fun pts' ↦
        Fin.cases (edgeMidpoint a₁ b₁) (fun i ↦ pts' (i.cast (by simp; omega)))) ++
      ((vmatrixVertices (a₁ :: a') (b₂ :: b'')).map fun pts' ↦
        Fin.cases (edgeMidpoint a₁ b₁) (fun i ↦ pts' i)) at hpts
    simp only [List.mem_append, List.mem_map] at hpts
    rcases hpts with ⟨pts', hpts', rfl⟩ | ⟨pts', hpts', rfl⟩
    · have hval' := validSliceLists_tail_left hval
      have hlen : (a₁ :: a').length + (b₁ :: b₂ :: b'').length =
          ((a'.length + (b₁ :: b₂ :: b'').length - 1) + 1) + 1 := by
        simp only [List.length_cons]; omega
      let pts'' : Fin ((a'.length + (b₁ :: b₂ :: b'').length - 1) + 1) → (Fin m → ℝ) :=
        fun i ↦ pts' (i.cast (by simp only [List.length_cons]; omega))
      have hpts''_ind : AffineIndependent ℝ pts'' :=
        affineIndependent_comp_finCast _ (ih_left hval' hpts')
      have hp₀ : edgeMidpoint a₁ b₁ ∉ affineSpan ℝ (Set.range pts'') := by
        refine not_mem_affineSpan_of_coord_eq_zero (u := a₁) ?_ ?_
        · rintro _ ⟨i, rfl⟩
          exact coord_head_left_eq_zero hval
            (vmatrixVertices_subset_slicePolytope a' (b₁ :: b₂ :: b'') hval' hpts'
              (Set.mem_range_self _))
        · simp [edgeMidpoint_apply, hab]
      have hind := affineIndependent_prependVertex hpts''_ind hp₀
      have hind' := affineIndependent_comp_finCast hlen hind
      have hfun :
          (Fin.cases (edgeMidpoint a₁ b₁)
            (fun i ↦ pts' (i.cast (by simp; omega))) :
            Fin ((a₁ :: a').length + (b₁ :: b₂ :: b'').length) → (Fin m → ℝ)) =
          fun i ↦ Fin.cases (edgeMidpoint a₁ b₁) pts'' (i.cast hlen) := by
        ext ⟨_ | j, hj⟩ <;> simp [pts'']
      rwa [hfun]
    · have hval' := validSliceLists_tail_right hval (List.cons_ne_nil _ _)
      have hlen : (a₁ :: a').length + (b₁ :: b₂ :: b'').length =
          (((a₁ :: a').length + (b₂ :: b'').length - 1) + 1) + 1 := by
        simp only [List.length_cons]; omega
      let pts'' : Fin (((a₁ :: a').length + (b₂ :: b'').length - 1) + 1) → (Fin m → ℝ) :=
        fun i ↦ pts' (i.cast (by simp only [List.length_cons]; omega))
      have hpts''_ind : AffineIndependent ℝ pts'' :=
        affineIndependent_comp_finCast _ (ih_right hval' hpts')
      have hp₀ : edgeMidpoint a₁ b₁ ∉ affineSpan ℝ (Set.range pts'') := by
        refine not_mem_affineSpan_of_coord_eq_zero (u := b₁) ?_ ?_
        · rintro _ ⟨i, rfl⟩
          exact coord_head_right_eq_zero hval
            (vmatrixVertices_subset_slicePolytope (a₁ :: a') (b₂ :: b'') hval' hpts'
              (Set.mem_range_self _))
        · simp [edgeMidpoint_apply, hab.symm]
      have hind := affineIndependent_prependVertex hpts''_ind hp₀
      have hind' := affineIndependent_comp_finCast hlen hind
      have hfun :
          (Fin.cases (edgeMidpoint a₁ b₁) (fun i ↦ pts' i) :
            Fin ((a₁ :: a').length + (b₁ :: b₂ :: b'').length) → (Fin m → ℝ)) =
          fun i ↦ Fin.cases (edgeMidpoint a₁ b₁) pts'' (i.cast hlen) := by
        ext ⟨_ | j, hj⟩ <;> simp [pts'']
      rwa [hfun]

/-- Package a vertex tuple from `vmatrixVertices a b` as an `Affine.Simplex`. -/
def mkVmatrixSimplex {m : ℕ} (a b : List (Fin m)) (hval : ValidSliceLists m a b)
    (pts : Fin (a.length + b.length) → (Fin m → ℝ))
    (hpts : pts ∈ vmatrixVertices a b) :
    Affine.Simplex ℝ (Fin m → ℝ) (a.length + b.length - 1) where
  points i := pts (i.cast (Nat.sub_add_cancel
    (Nat.add_pos_right _ (List.length_pos_of_ne_nil hval.2.2.2))))
  independent := (affineIndependent_equiv (k := ℝ) (finCongr (Nat.sub_add_cancel
    (Nat.add_pos_right _ (List.length_pos_of_ne_nil hval.2.2.2))))).2
    (vmatrixVertices_affineIndependent hval hpts)

/-- The list of `(a.length + b.length - 1)`-simplices produced by **Algorithm 1 (`Vmatrix`)**
for valid slice lists `(a, b)`. -/
def vmatrixSimplices {m : ℕ} (a b : List (Fin m)) (hval : ValidSliceLists m a b) :
    List (Affine.Simplex ℝ (Fin m → ℝ) (a.length + b.length - 1)) :=
  (vmatrixVertices a b).attach.map fun ⟨pts, hpts⟩ ↦ mkVmatrixSimplex a b hval pts hpts

private def prependSimplex {m d : ℕ} (p₀ : Fin m → ℝ) (σ : Affine.Simplex ℝ (Fin m → ℝ) d)
    (hp₀ : p₀ ∉ affineSpan ℝ (Set.range σ.points)) :
    Affine.Simplex ℝ (Fin m → ℝ) (d + 1) where
  points := Fin.cases p₀ σ.points
  independent := affineIndependent_prependVertex σ.independent hp₀

private theorem closedInterior_prependSimplex {m d : ℕ} (p₀ : Fin m → ℝ)
    (σ : Affine.Simplex ℝ (Fin m → ℝ) d) (hp₀ : p₀ ∉ affineSpan ℝ (Set.range σ.points)) :
    (prependSimplex p₀ σ hp₀).closedInterior = convexHull ℝ (insert p₀ σ.closedInterior) := by
  rw [← Affine.Simplex.convexHull_eq_closedInterior, ← Affine.Simplex.convexHull_eq_closedInterior]
  have hrange : Set.range (prependSimplex p₀ σ hp₀).points = insert p₀ (Set.range σ.points) := by
    ext x
    simp only [prependSimplex, Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro ⟨k, rfl⟩
      refine Fin.cases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) k
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
  rw [hrange]
  refine Set.Subset.antisymm
    (convexHull_mono (Set.insert_subset_insert (subset_convexHull ℝ _)))
    (convexHull_min (Set.insert_subset (subset_convexHull ℝ _ (Set.mem_insert _ _))
      (convexHull_mono (Set.subset_insert _ _))) (convex_convexHull ℝ _))

private theorem iUnion_closedInterior_prependSimplex {m d : ℕ} (p₀ : Fin m → ℝ)
    (S : List (Affine.Simplex ℝ (Fin m → ℝ) d)) (hSne : S ≠ [])
    (hconv : Convex ℝ (⋃ σ ∈ S, σ.closedInterior))
    (hp₀ : ∀ σ ∈ S, p₀ ∉ affineSpan ℝ (Set.range σ.points)) :
    (⋃ σ ∈ S.attach, (prependSimplex p₀ σ.1 (hp₀ σ.1 σ.2)).closedInterior) =
      convexHull ℝ (insert p₀ (⋃ σ ∈ S, σ.closedInterior)) := by
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.iUnion₂_subset fun σ _ ↦ ?_
    rw [closedInterior_prependSimplex]
    have hsub : σ.1.closedInterior ⊆ ⋃ τ ∈ S, τ.closedInterior :=
      Set.subset_iUnion₂_of_subset σ.1 σ.2 (Set.Subset.refl _)
    exact convexHull_mono (Set.insert_subset_insert hsub)
  · intro y hy
    rcases TauCeti.mem_convexHull_insert.mp hy with rfl | ⟨z, hzC, hyz⟩
    · obtain ⟨σ, hσ⟩ := List.exists_mem_of_ne_nil S hSne
      refine Set.mem_iUnion₂.mpr ⟨⟨σ, hσ⟩, List.mem_attach S ⟨σ, hσ⟩, ?_⟩
      rw [closedInterior_prependSimplex]
      exact subset_convexHull ℝ _ (Set.mem_insert _ _)
    · rw [hconv.convexHull_eq] at hzC
      rcases Set.mem_iUnion₂.mp hzC with ⟨σ, hσ, hzσ⟩
      refine Set.mem_iUnion₂.mpr ⟨⟨σ, hσ⟩, List.mem_attach S ⟨σ, hσ⟩, ?_⟩
      rw [closedInterior_prependSimplex]
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Set.mem_insert _ _))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem _ hzσ)) hyz

private theorem disjoint_interior_prependSimplex {m d : ℕ} (hd : 1 ≤ d)
    (p₀ : Fin m → ℝ) (u : Fin m)
    (hp₀_u : p₀ u ≠ 0) {σ₁ σ₂ : Affine.Simplex ℝ (Fin m → ℝ) d}
    (hσ₁_u : ∀ x ∈ Set.range σ₁.points, x u = 0)
    (hσ₂_u : ∀ x ∈ Set.range σ₂.points, x u = 0)
    (hp₁ : p₀ ∉ affineSpan ℝ (Set.range σ₁.points))
    (hp₂ : p₀ ∉ affineSpan ℝ (Set.range σ₂.points))
    (hdisj : Disjoint σ₁.interior σ₂.interior) :
    Disjoint (prependSimplex p₀ σ₁ hp₁).interior (prependSimplex p₀ σ₂ hp₂).interior := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rcases hy₁ with ⟨w₁, hw₁_sum, hw₁_mem, hy₁_eq⟩
  rcases hy₂ with ⟨w₂, hw₂_sum, hw₂_mem, hy₂_eq⟩
  have split_pt : ∀ (σ : Affine.Simplex ℝ (Fin m → ℝ) d)
      (hp : p₀ ∉ affineSpan ℝ (Set.range σ.points))
      (w : Fin (d + 2) → ℝ) (hw_sum : ∑ k, w k = 1) (hw_mem : ∀ k, w k ∈ Set.Ioo (0 : ℝ) 1)
      (hy_eq : Finset.univ.affineCombination ℝ (prependSimplex p₀ σ hp).points w = y),
      ∃ z ∈ σ.interior, y = w 0 • p₀ + (1 - w 0) • z := by
    intro σ hp w hw_sum hw_mem hy_eq
    rw [Fin.sum_univ_succ] at hw_sum
    have hr_pos : 0 < 1 - w 0 := sub_pos.mpr (hw_mem 0).2
    have hr_eq : ∑ i : Fin (d + 1), w i.succ = 1 - w 0 := by linarith
    let c : Fin (d + 1) → ℝ := fun i ↦ w i.succ / (1 - w 0)
    have hc_sum : ∑ i : Fin (d + 1), c i = 1 := by
      simp only [c, div_eq_mul_inv, ← Finset.sum_mul, hr_eq, mul_inv_cancel₀ hr_pos.ne']
    have hc_mem : ∀ i : Fin (d + 1), c i ∈ Set.Ioo (0 : ℝ) 1 := by
      intro i
      refine ⟨div_pos (hw_mem i.succ).1 hr_pos, (div_lt_one hr_pos).mpr ?_⟩
      let j₁ : Fin (d + 1) := ⟨1, by omega⟩
      have hj₁ : j₁ ≠ 0 := by
        intro h
        have := congr_arg Fin.val h
        simp [j₁] at this
      by_cases hij : i = 0
      · subst hij
        have hsum_er := Finset.add_sum_erase Finset.univ (fun k : Fin (d + 1) ↦ w k.succ)
          (Finset.mem_univ (0 : Fin (d + 1)))
        have hle := Finset.single_le_sum (fun k _ ↦ (hw_mem k.succ).1.le)
          (Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ j₁⟩)
        linarith [(hw_mem j₁.succ).1]
      · have hsum_er := Finset.add_sum_erase Finset.univ (fun k : Fin (d + 1) ↦ w k.succ)
          (Finset.mem_univ (0 : Fin (d + 1)))
        have hle := Finset.single_le_sum (fun k _ ↦ (hw_mem k.succ).1.le)
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        linarith [(hw_mem (0 : Fin (d + 1)).succ).1]
    have hz_mem : Finset.univ.affineCombination ℝ σ.points c ∈ σ.interior := by
      refine ⟨c, hc_sum, hc_mem, ?_⟩
      rfl
    refine ⟨Finset.univ.affineCombination ℝ σ.points c, hz_mem, ?_⟩
    rw [← hy_eq, Finset.affineCombination_eq_linear_combination _ _ _
        (by rw [Fin.sum_univ_succ]; exact hw_sum),
      Fin.sum_univ_succ, Finset.affineCombination_eq_linear_combination _ _ _ hc_sum]
    simp only [prependSimplex, Fin.cases_zero, Fin.cases_succ, c, div_eq_mul_inv,
      Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : (1 - w 0) * (w i.succ * (1 - w 0)⁻¹) = w i.succ := by field_simp [hr_pos.ne']
    rw [this]
  obtain ⟨z₁, hz₁_int, hy₁_decomp⟩ := split_pt σ₁ hp₁ w₁ hw₁_sum hw₁_mem hy₁_eq
  obtain ⟨z₂, hz₂_int, hy₂_decomp⟩ := split_pt σ₂ hp₂ w₂ hw₂_sum hw₂_mem hy₂_eq
  have hz_coord_zero : ∀ {σ : Affine.Simplex ℝ (Fin m → ℝ) d} {z : Fin m → ℝ},
      (∀ x ∈ Set.range σ.points, x u = 0) → z ∈ σ.interior → z u = 0 := by
    intro σ z hσ_u ⟨c, hc_sum, _, hz_eq⟩
    rw [← hz_eq, Finset.affineCombination_eq_linear_combination _ _ _ hc_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hσ_u _ (Set.mem_range_self i), mul_zero]
  have hy_u1 := congr_fun hy₁_decomp u
  have hy_u2 := congr_fun hy₂_decomp u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz_coord_zero hσ₁_u hz₁_int,
    hz_coord_zero hσ₂_u hz₂_int, mul_zero, add_zero] at hy_u1 hy_u2
  have hw_eq : w₁ 0 = w₂ 0 := mul_right_cancel₀ hp₀_u (hy_u1.symm.trans hy_u2)
  have hr_pos : 0 < 1 - w₁ 0 := sub_pos.mpr (hw₁_mem 0).2
  have hz_eq : z₁ = z₂ := by
    have h1 : (1 - w₁ 0) • z₁ = (1 - w₁ 0) • z₂ := by
      have hdiff := hy₁_decomp.symm.trans hy₂_decomp
      rw [← hw_eq] at hdiff
      exact add_left_cancel hdiff
    exact smul_right_injective _ hr_pos.ne' h1
  exact Set.disjoint_left.mp hdisj hz₁_int (hz_eq ▸ hz₂_int)

private theorem pairwise_attach_map {α β : Type*} (l : List α)
    (f : {x : α // x ∈ l} → β) (R : β → β → Prop)
    (h : l.Pairwise (fun x y ↦ ∀ (hx : x ∈ l) (hy : y ∈ l), R (f ⟨x, hx⟩) (f ⟨y, hy⟩))) :
    (l.attach.map f).Pairwise R := by
  rw [List.pairwise_iff_getElem] at h ⊢
  intro i j hi hj hij
  have h' := h i j (by simpa using hi) (by simpa using hj) hij
  simpa using h' _ _

private theorem attach_map_eq_singleton {α β : Type*} {l : List α} {x : α} (hl : l = [x])
    (f : {y : α // y ∈ l} → β) :
    l.attach.map f = [f ⟨x, hl ▸ List.mem_singleton.mpr rfl⟩] := by
  subst hl
  rfl

private theorem isSimplicialSubdivision_vmatrixSimplices_nil {m : ℕ} (b : List (Fin m))
    (hval : ValidSliceLists m [] b) :
    IsSimplicialSubdivision (slicePolytope m [] b) (vmatrixSimplices [] b hval) := by
  have hlen : (([] : List (Fin m)).length + b.length - 1) + 1 =
      ([] : List (Fin m)).length + b.length :=
    Nat.sub_add_cancel (Nat.add_pos_right _ (List.length_pos_of_ne_nil hval.2.2.2))
  let σ : Affine.Simplex ℝ (Fin m → ℝ) (([] : List (Fin m)).length + b.length - 1) :=
    mkVmatrixSimplex [] b hval
      (fun j ↦ stdVertex (b.get (j.cast (Nat.zero_add b.length)))) (by simp)
  have hσ_list : vmatrixSimplices [] b hval = [σ] := by
    dsimp only [vmatrixSimplices]
    exact attach_map_eq_singleton (vmatrixVertices_nil b) _
  have hσ_pts : σ.points = fun i ↦ stdVertex (b.get ((i.cast hlen).cast (Nat.zero_add b.length))) :=
    rfl
  rw [hσ_list]
  have hverts : Set.range σ.points ⊆ slicePolytope m [] b := by
    rintro _ ⟨i, rfl⟩
    rw [hσ_pts]
    exact stdVertex_mem_slicePolytope hval.2.2.1 (List.get_mem ..)
  refine ⟨by simpa using hverts, ?_, List.pairwise_singleton _ _⟩
  simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left]
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  refine Set.Subset.antisymm ?_ (convexHull_min hverts (convex_slicePolytope m [] b))
  intro y hy
  let w : Fin ((([] : List (Fin m)).length + b.length - 1) + 1) → ℝ := fun i ↦
    y (b.get ((i.cast hlen).cast (Nat.zero_add b.length)))
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ coord_nonneg_of_mem_slice hy _
  have hw_sum : ∑ i, w i = 1 := by
    have hbij : ∑ i : Fin ((([] : List (Fin m)).length + b.length - 1) + 1), w i =
        ∑ u ∈ b.toFinset, y u := by
      refine Finset.sum_bij (fun i _ ↦ b.get ((i.cast hlen).cast (Nat.zero_add b.length)))
        (fun i _ ↦ List.mem_toFinset.mpr (List.get_mem ..))
        (fun i₁ _ i₂ _ heq ↦ by
          have hfin := List.nodup_iff_injective_get.mp hval.2.1 heq
          have hval_eq : (i₁.cast hlen).val = (i₂.cast hlen).val := by
            simpa using congr_arg Fin.val hfin
          simp only [Fin.val_cast] at hval_eq
          exact Fin.ext hval_eq)
        (fun u hu ↦ by
          obtain ⟨k, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hu)
          refine ⟨(k.cast (Nat.zero_add b.length).symm).cast hlen.symm, Finset.mem_univ _, ?_⟩
          simp)
        (fun _ _ ↦ rfl)
    rw [hbij, Finset.sum_subset (Finset.subset_univ _) (fun u _ hu ↦
      hy.2.2 u (by simp) (mt List.mem_toFinset.mpr hu))]
    exact sum_coords_eq_one_of_mem_slice hy
  have hw_le_one : ∀ i, w i ≤ 1 := fun i ↦ by
    rw [← hw_sum]
    exact Finset.single_le_sum (fun j _ ↦ hw_nonneg j) (Finset.mem_univ i)
  have hy_comb : Finset.univ.affineCombination ℝ σ.points w = y := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hσ_pts, stdVertex_apply, w]
    by_cases hkb : k ∈ b
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hkb
      let i₀ : Fin ((([] : List (Fin m)).length + b.length - 1) + 1) :=
        (j.cast (Nat.zero_add b.length).symm).cast hlen.symm
      have huniq : ∀ i : Fin ((([] : List (Fin m)).length + b.length - 1) + 1),
          y (b.get ((i.cast hlen).cast (Nat.zero_add b.length))) *
            (if b.get j = b.get ((i.cast hlen).cast (Nat.zero_add b.length))
            then (1 : ℝ) else 0) = if i = i₀ then y (b.get j) else 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi; simp [i₀]
        · have hne : b.get j ≠ b.get ((i.cast hlen).cast (Nat.zero_add b.length)) := by
            intro heq
            have hfin := List.nodup_iff_injective_get.mp hval.2.1 heq
            have hval_eq : j.val = ((i.cast hlen).cast (Nat.zero_add b.length)).val :=
              congr_arg Fin.val hfin
            simp only [Fin.val_cast] at hval_eq
            exact hi (Fin.ext (by simp [i₀, hval_eq]))
          simp only [hi, ↓reduceIte, hne, mul_zero]
      rw [Finset.sum_congr rfl fun i _ ↦ huniq i]
      simp [i₀]
    · have hzero : ∀ i : Fin ((([] : List (Fin m)).length + b.length - 1) + 1),
          y (b.get ((i.cast hlen).cast (Nat.zero_add b.length))) *
            (if k = b.get ((i.cast hlen).cast (Nat.zero_add b.length))
            then (1 : ℝ) else 0) = 0 := by
        intro i
        have hne : k ≠ b.get ((i.cast hlen).cast (Nat.zero_add b.length)) :=
          fun h ↦ hkb (h ▸ List.get_mem ..)
        simp only [hne, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl fun i _ ↦ hzero i]
      simp [hy.2.2 k (by simp) hkb]
  rw [Affine.Simplex.convexHull_eq_closedInterior]
  exact ⟨w, hw_sum, fun i ↦ ⟨hw_nonneg i, hw_le_one i⟩, hy_comb⟩

private theorem isSimplicialSubdivision_vmatrixSimplices_cons_singleton {m : ℕ}
    (a₁ : Fin m) (a' : List (Fin m)) (b₁ : Fin m)
    (hval : ValidSliceLists m (a₁ :: a') [b₁]) :
    IsSimplicialSubdivision (slicePolytope m (a₁ :: a') [b₁])
      (vmatrixSimplices (a₁ :: a') [b₁] hval) := by
  let a := a₁ :: a'
  have hlen : (a.length + [b₁].length - 1) + 1 = a.length + 1 := by simp
  let σ : Affine.Simplex ℝ (Fin m → ℝ) (a.length + [b₁].length - 1) :=
    mkVmatrixSimplex a [b₁] hval
      (Fin.cases (stdVertex b₁) (fun i ↦ edgeMidpoint (a.get i) b₁)) (by simp [a])
  have hσ_list : vmatrixSimplices a [b₁] hval = [σ] := by
    dsimp only [vmatrixSimplices, a]
    exact attach_map_eq_singleton (vmatrixVertices_cons_singleton a₁ a' b₁) _
  have hσ_pts : σ.points = fun i ↦
      Fin.cases (stdVertex b₁) (fun j ↦ edgeMidpoint (a.get j) b₁) (i.cast hlen) := rfl
  rw [hσ_list]
  have hverts : Set.range σ.points ⊆ slicePolytope m a [b₁] := by
    rintro _ ⟨i, rfl⟩
    rw [hσ_pts]
    have hmem_k : ∀ k : Fin (a.length + 1),
        Fin.cases (stdVertex b₁) (fun j ↦ edgeMidpoint (a.get j) b₁) k ∈
          slicePolytope m a [b₁] := by
      refine Fin.cases ?_ ?_
      · exact stdVertex_mem_slicePolytope hval.2.2.1 (List.mem_cons_self ..)
      · intro j
        exact edgeMidpoint_mem_slicePolytope hval.2.2.1 (List.get_mem ..) (List.mem_cons_self ..)
    exact hmem_k (i.cast hlen)
  refine ⟨by simpa using hverts, ?_, List.pairwise_singleton _ _⟩
  simp only [List.mem_singleton, Set.iUnion_iUnion_eq_left]
  rw [← Affine.Simplex.convexHull_eq_closedInterior]
  refine Set.Subset.antisymm ?_ (convexHull_min hverts (convex_slicePolytope m a [b₁]))
  intro y hy
  have hsum_a_eq : ∑ i : Fin a.length, y (a.get i) = ∑ u ∈ a.toFinset, y u := by
    refine Finset.sum_bij (fun i _ ↦ a.get i)
      (fun i _ ↦ List.mem_toFinset.mpr (List.get_mem ..))
      (fun i₁ _ i₂ _ heq ↦ List.nodup_iff_injective_get.mp hval.1 heq)
      (fun u hu ↦ by
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hu)
        exact ⟨i, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hy_ineq : ∑ i : Fin a.length, y (a.get i) ≤ y b₁ := by
    have hle' := hy.2.1
    simp only [List.toFinset_cons, List.toFinset_nil, Finset.sum_insert (Finset.notMem_empty b₁),
      Finset.sum_empty, add_zero] at hle'
    have hsum_a_eq' := hsum_a_eq
    simp only [a, List.toFinset_cons] at hsum_a_eq'
    linarith
  let w : Fin ((a.length + [b₁].length - 1) + 1) → ℝ := fun i ↦
    Fin.cases (y b₁ - ∑ j : Fin a.length, y (a.get j))
      (fun j ↦ 2 * y (a.get j)) (i.cast hlen)
  have hw_nonneg : ∀ i, 0 ≤ w i := by
    intro i
    have hnonneg_k : ∀ k : Fin (a.length + 1),
        (0 : ℝ) ≤ Fin.cases (y b₁ - ∑ j : Fin a.length, y (a.get j))
          (fun j ↦ 2 * y (a.get j)) k := by
      refine Fin.cases ?_ ?_
      · simp only [Fin.cases_zero]; linarith
      · intro j
        simp only [Fin.cases_succ]
        exact mul_nonneg (by norm_num) (coord_nonneg_of_mem_slice hy _)
    exact hnonneg_k (i.cast hlen)
  have hw_sum : ∑ i, w i = 1 := by
    have hreind : ∑ i : Fin ((a.length + [b₁].length - 1) + 1), w i =
        ∑ k : Fin (a.length + 1),
          Fin.cases (y b₁ - ∑ j : Fin a.length, y (a.get j))
            (fun j ↦ 2 * y (a.get j)) k :=
      Fintype.sum_equiv (finCongr hlen) _ _ (fun _ ↦ rfl)
    rw [hreind, @Fin.sum_univ_succ _ _ a.length]
    simp only [Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum]
    have hdisj_ab1 : Disjoint a.toFinset {b₁} := by
      rw [Finset.disjoint_singleton_right, List.mem_toFinset]
      exact fun h ↦ hval.2.2.1 h (List.mem_cons_self ..)
    have htot : (∑ u ∈ a.toFinset, y u) + y b₁ = 1 := by
      rw [← Finset.sum_singleton (f := y) b₁, ← Finset.sum_union hdisj_ab1,
        Finset.sum_subset (Finset.subset_univ _) (fun u _ hu ↦ by
          simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_singleton, not_or] at hu
          exact hy.2.2 u hu.1 (by simp [hu.2]))]
      exact sum_coords_eq_one_of_mem_slice hy
    linarith [hsum_a_eq]
  have hw_le_one : ∀ i, w i ≤ 1 := fun i ↦ by
    rw [← hw_sum]
    exact Finset.single_le_sum (fun j _ ↦ hw_nonneg j) (Finset.mem_univ i)
  have hy_comb : Finset.univ.affineCombination ℝ σ.points w = y := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum]
    ext u
    have hreind : (∑ i : Fin ((a.length + [b₁].length - 1) + 1), w i • σ.points i) u =
        ∑ k : Fin (a.length + 1),
          (Fin.cases (y b₁ - ∑ j : Fin a.length, y (a.get j))
            (fun j ↦ 2 * y (a.get j)) k) *
            (Fin.cases (stdVertex b₁) (fun j ↦ edgeMidpoint (a.get j) b₁) k u) := by
      rw [Finset.sum_apply]
      refine Fintype.sum_equiv (finCongr hlen) _ _ fun i ↦ ?_
      simp only [w, hσ_pts, finCongr_apply, Pi.smul_apply, smul_eq_mul]
    rw [hreind, @Fin.sum_univ_succ _ _ a.length]
    simp only [Fin.cases_zero, Fin.cases_succ, stdVertex_apply, edgeMidpoint_apply]
    by_cases hub1 : u = b₁
    · subst hub1
      have hne_a : ∀ j : Fin a.length, u ≠ a.get j := fun j heq ↦
        hval.2.2.1 (heq ▸ List.get_mem ..) (List.mem_cons_self ..)
      simp only [↓reduceIte, mul_one, hne_a, zero_add]
      have hhalf : ∑ j : Fin a.length, 2 * y (a.get j) * (1 / 2) =
          ∑ j : Fin a.length, y (a.get j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hhalf]
      ring
    · simp only [hub1, ↓reduceIte, mul_zero, add_zero, zero_add]
      by_cases hua : u ∈ a
      · obtain ⟨j₀, rfl⟩ := List.mem_iff_get.mp hua
        have huniq : ∀ j : Fin a.length,
            2 * y (a.get j) * ((if a.get j₀ = a.get j then (1 : ℝ) else 0) / 2) =
              if j = j₀ then y (a.get j₀) else 0 := by
          intro j
          by_cases hj : j = j₀
          · subst hj; simp; ring
          · have hne : a.get j₀ ≠ a.get j := fun heq ↦
              hj (List.nodup_iff_injective_get.mp hval.1 heq.symm)
            simp only [hj, ↓reduceIte, hne, zero_div, mul_zero]
        rw [Finset.sum_congr rfl fun j _ ↦ huniq j]
        simp
      · have hzero : ∀ j : Fin a.length,
            2 * y (a.get j) * ((if u = a.get j then (1 : ℝ) else 0) / 2) = 0 := by
          intro j
          have hne : u ≠ a.get j := fun heq ↦ hua (heq ▸ List.get_mem ..)
          simp only [hne, ↓reduceIte, zero_div, mul_zero]
        rw [Finset.sum_congr rfl fun j _ ↦ hzero j]
        simp [hy.2.2 u hua (by simp [hub1])]
  rw [Affine.Simplex.convexHull_eq_closedInterior]
  exact ⟨w, hw_sum, fun i ↦ ⟨hw_nonneg i, hw_le_one i⟩, hy_comb⟩

private theorem attach_map_append {α β : Type*} (l₁ l₂ : List α)
    (f : {x : α // x ∈ l₁ ++ l₂} → β) :
    (l₁ ++ l₂).attach.map f =
      (l₁.attach.map fun x ↦ f ⟨x.1, List.mem_append_left l₂ x.2⟩) ++
      (l₂.attach.map fun x ↦ f ⟨x.1, List.mem_append_right l₁ x.2⟩) := by
  apply List.ext_getElem
  · simp
  · intro n hn₁ hn₂
    simp only [List.getElem_map, List.getElem_attach, List.getElem_append, List.length_map,
      List.length_attach]
    split_ifs <;> simp

private theorem attach_map_eq_append {α β : Type*} {l l₁ l₂ : List α} (hl : l = l₁ ++ l₂)
    (f : {x : α // x ∈ l} → β) :
    l.attach.map f =
      (l₁.attach.map fun x ↦ f ⟨x.1, hl ▸ List.mem_append_left l₂ x.2⟩) ++
      (l₂.attach.map fun x ↦ f ⟨x.1, hl ▸ List.mem_append_right l₁ x.2⟩) := by
  subst hl
  exact attach_map_append l₁ l₂ f

private theorem attach_map_map {α β γ : Type*} (l : List α) (g : α → β)
    (f : {y : β // y ∈ l.map g} → γ) :
    (l.map g).attach.map f =
      l.attach.map fun x ↦ f ⟨g x.1, List.mem_map_of_mem x.2⟩ := by
  apply List.ext_getElem
  · simp
  · intro n hn₁ hn₂
    simp

/-- **Correctness of Algorithm 1 (`Vmatrix`)**: for valid slice lists `(a, b)`,
`vmatrixSimplices a b hval` is a simplicial subdivision of `slicePolytope m a b`. -/
theorem isSimplicialSubdivision_vmatrixSimplices {m : ℕ} {a b : List (Fin m)}
    (hval : ValidSliceLists m a b) :
    IsSimplicialSubdivision (slicePolytope m a b) (vmatrixSimplices a b hval) := by
  fun_induction vmatrixVertices a b with
  | case1 b => exact isSimplicialSubdivision_vmatrixSimplices_nil b hval
  | case2 _ _ => exact absurd rfl hval.2.2.2
  | case3 a₁ a' b₁ => exact isSimplicialSubdivision_vmatrixSimplices_cons_singleton a₁ a' b₁ hval
  | case4 a₁ a' b₁ b₂ b'' _ _ ih_left ih_right =>
    have hval_l := validSliceLists_tail_left hval
    have hval_r := validSliceLists_tail_right hval (List.cons_ne_nil _ _)
    obtain ⟨hverts_l, hunion_l, hpair_l⟩ := ih_left hval_l
    obtain ⟨hverts_r, hunion_r, hpair_r⟩ := ih_right hval_r
    have hab : a₁ ≠ b₁ := fun h ↦
      hval.2.2.1 (List.mem_cons_self ..) (h ▸ List.mem_cons_self ..)
    have hmid_mem : edgeMidpoint a₁ b₁ ∈ slicePolytope m (a₁ :: a') (b₁ :: b₂ :: b'') :=
      edgeMidpoint_mem_slicePolytope hval.2.2.1 (List.mem_cons_self ..) (List.mem_cons_self ..)
    have hp_l : ∀ σ ∈ vmatrixSimplices a' (b₁ :: b₂ :: b'') hval_l,
        edgeMidpoint a₁ b₁ ∉ affineSpan ℝ (Set.range σ.points) := by
      intro σ hσ
      refine not_mem_affineSpan_of_coord_eq_zero (u := a₁) ?_ ?_
      · intro x hx
        exact coord_head_left_eq_zero hval (hverts_l σ hσ hx)
      · simp [edgeMidpoint_apply, hab]
    have hp_r : ∀ σ ∈ vmatrixSimplices (a₁ :: a') (b₂ :: b'') hval_r,
        edgeMidpoint a₁ b₁ ∉ affineSpan ℝ (Set.range σ.points) := by
      intro σ hσ
      refine not_mem_affineSpan_of_coord_eq_zero (u := b₁) ?_ ?_
      · intro x hx
        exact coord_head_right_eq_zero hval (hverts_r σ hσ hx)
      · simp [edgeMidpoint_apply, hab.symm]
    have hd_l : ((a'.length + (b₁ :: b₂ :: b'').length - 1) + 1) + 1 =
        ((a₁ :: a').length + (b₁ :: b₂ :: b'').length - 1) + 1 := by
      simp only [List.length_cons]; omega
    have hd_r : (((a₁ :: a').length + (b₂ :: b'').length - 1) + 1) + 1 =
        ((a₁ :: a').length + (b₁ :: b₂ :: b'').length - 1) + 1 := by
      simp only [List.length_cons]; omega
    let leftSimp : List (Affine.Simplex ℝ (Fin m → ℝ)
        ((a₁ :: a').length + (b₁ :: b₂ :: b'').length - 1)) :=
      (vmatrixSimplices a' (b₁ :: b₂ :: b'') hval_l).attach.map fun ⟨σ, hσ⟩ ↦
        (prependSimplex (edgeMidpoint a₁ b₁) σ (hp_l σ hσ)).reindex (finCongr hd_l)
    let rightSimp : List (Affine.Simplex ℝ (Fin m → ℝ)
        ((a₁ :: a').length + (b₁ :: b₂ :: b'').length - 1)) :=
      (vmatrixSimplices (a₁ :: a') (b₂ :: b'') hval_r).attach.map fun ⟨σ, hσ⟩ ↦
        (prependSimplex (edgeMidpoint a₁ b₁) σ (hp_r σ hσ)).reindex (finCongr hd_r)
    have hsplit : vmatrixSimplices (a₁ :: a') (b₁ :: b₂ :: b'') hval = leftSimp ++ rightSimp := by
      dsimp only [vmatrixSimplices]
      rw [attach_map_eq_append (vmatrixVertices_cons_cons_cons a₁ b₁ b₂ a' b'') _,
        attach_map_map, attach_map_map]
      congr 1
      · dsimp only [leftSimp, vmatrixSimplices]
        rw [attach_map_map]
        apply List.ext_getElem
        · simp
        · intro n hn₁ hn₂
          ext ⟨_ | j, hj⟩ <;> simp [prependSimplex, mkVmatrixSimplex]
      · dsimp only [rightSimp, vmatrixSimplices]
        rw [attach_map_map]
        apply List.ext_getElem
        · simp
        · intro n hn₁ hn₂
          ext ⟨_ | j, hj⟩ <;> simp [prependSimplex, mkVmatrixSimplex]
    have hverts_leftSimp : ∀ σ ∈ leftSimp,
        Set.range σ.points ⊆ insert (edgeMidpoint a₁ b₁)
          (slicePolytope m a' (b₁ :: b₂ :: b'')) := by
      intro τ hτ
      simp only [leftSimp, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hτ
      obtain ⟨σ, hσ, rfl⟩ := hτ
      rw [Affine.Simplex.reindex_range_points]
      rintro _ ⟨k, rfl⟩
      refine Fin.cases (Set.mem_insert _ _) ?_ k
      intro i
      exact Set.mem_insert_of_mem _ (hverts_l σ hσ (Set.mem_range_self i))
    have hverts_rightSimp : ∀ σ ∈ rightSimp,
        Set.range σ.points ⊆ insert (edgeMidpoint a₁ b₁)
          (slicePolytope m (a₁ :: a') (b₂ :: b'')) := by
      intro τ hτ
      simp only [rightSimp, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hτ
      obtain ⟨σ, hσ, rfl⟩ := hτ
      rw [Affine.Simplex.reindex_range_points]
      rintro _ ⟨k, rfl⟩
      refine Fin.cases (Set.mem_insert _ _) ?_ k
      intro i
      exact Set.mem_insert_of_mem _ (hverts_r σ hσ (Set.mem_range_self i))
    rw [hsplit]
    refine ⟨?_, ?_, ?_⟩
    · intro σ hσ
      rcases List.mem_append.mp hσ with hσl | hσr
      · exact (hverts_leftSimp σ hσl).trans
          (Set.insert_subset hmid_mem (slicePolytope_tail_left_subset hval))
      · exact (hverts_rightSimp σ hσr).trans
          (Set.insert_subset hmid_mem (slicePolytope_tail_right_subset hval))
    · rw [decomposition_theorem hval]
      have hl_ne : vmatrixSimplices a' (b₁ :: b₂ :: b'') hval_l ≠ [] := by
        intro hnil
        have h := congr_arg (fun s : Set (Fin m → ℝ) ↦ s.Nonempty) hunion_l
        simp only [hnil, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty,
          Set.not_nonempty_empty] at h
        exact False.elim (h ▸ ⟨stdVertex b₁,
          stdVertex_mem_slicePolytope hval_l.2.2.1 (List.mem_cons_self ..)⟩)
      have hr_ne : vmatrixSimplices (a₁ :: a') (b₂ :: b'') hval_r ≠ [] := by
        intro hnil
        have h := congr_arg (fun s : Set (Fin m → ℝ) ↦ s.Nonempty) hunion_r
        simp only [hnil, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty,
          Set.not_nonempty_empty] at h
        exact False.elim (h ▸ ⟨stdVertex b₂,
          stdVertex_mem_slicePolytope hval_r.2.2.1 (List.mem_cons_self ..)⟩)
      have hunion_left : (⋃ σ ∈ leftSimp, σ.closedInterior) =
          convexHull ℝ (insert (edgeMidpoint a₁ b₁) (slicePolytope m a' (b₁ :: b₂ :: b''))) := by
        have h1 : (⋃ σ ∈ leftSimp, σ.closedInterior) =
            ⋃ σ ∈ (vmatrixSimplices a' (b₁ :: b₂ :: b'') hval_l).attach,
              (prependSimplex (edgeMidpoint a₁ b₁) σ.1 (hp_l σ.1 σ.2)).closedInterior := by
          ext x
          simp [leftSimp, Affine.Simplex.closedInterior_reindex]
        rw [h1, iUnion_closedInterior_prependSimplex _ _ hl_ne
          (hunion_l ▸ convex_slicePolytope m a' (b₁ :: b₂ :: b'')) hp_l, ← hunion_l]
      have hunion_right : (⋃ σ ∈ rightSimp, σ.closedInterior) =
          convexHull ℝ (insert (edgeMidpoint a₁ b₁) (slicePolytope m (a₁ :: a') (b₂ :: b''))) := by
        have h1 : (⋃ σ ∈ rightSimp, σ.closedInterior) =
            ⋃ σ ∈ (vmatrixSimplices (a₁ :: a') (b₂ :: b'') hval_r).attach,
              (prependSimplex (edgeMidpoint a₁ b₁) σ.1 (hp_r σ.1 σ.2)).closedInterior := by
          ext x
          simp [rightSimp]
        rw [h1, iUnion_closedInterior_prependSimplex _ _ hr_ne
          (hunion_r ▸ convex_slicePolytope m (a₁ :: a') (b₂ :: b'')) hp_r, ← hunion_r]
      rw [← hunion_left, ← hunion_right]
      ext x
      simp only [List.mem_append, Set.mem_union, Set.mem_iUnion, exists_prop]
      constructor
      · rintro (⟨σ, hσ, hx⟩ | ⟨σ, hσ, hx⟩)
        · exact ⟨σ, Or.inl hσ, hx⟩
        · exact ⟨σ, Or.inr hσ, hx⟩
      · rintro ⟨σ, hσl | hσr, hx⟩
        · exact Or.inl ⟨σ, hσl, hx⟩
        · exact Or.inr ⟨σ, hσr, hx⟩
    · rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · refine pairwise_attach_map _ _ _ (hpair_l.imp_of_mem fun {σ₁ σ₂} hσ₁ hσ₂ hdisj _ _ ↦ ?_)
        simp only [Affine.Simplex.interior_reindex]
        exact disjoint_interior_prependSimplex
          (by simp only [List.length_cons]; omega)
          (edgeMidpoint a₁ b₁) a₁
          (by simp [edgeMidpoint_apply, hab])
          (fun x hx ↦ coord_head_left_eq_zero hval (hverts_l σ₁ hσ₁ hx))
          (fun x hx ↦ coord_head_left_eq_zero hval (hverts_l σ₂ hσ₂ hx))
          (hp_l σ₁ hσ₁) (hp_l σ₂ hσ₂) hdisj
      · refine pairwise_attach_map _ _ _ (hpair_r.imp_of_mem fun {σ₁ σ₂} hσ₁ hσ₂ hdisj _ _ ↦ ?_)
        simp only [Affine.Simplex.interior_reindex]
        exact disjoint_interior_prependSimplex
          (by simp only [List.length_cons]; omega)
          (edgeMidpoint a₁ b₁) b₁
          (by simp [edgeMidpoint_apply, hab.symm])
          (fun x hx ↦ coord_head_right_eq_zero hval (hverts_r σ₁ hσ₁ hx))
          (fun x hx ↦ coord_head_right_eq_zero hval (hverts_r σ₂ hσ₂ hx))
          (hp_r σ₁ hσ₁) (hp_r σ₂ hσ₂) hdisj
      · intro σ₁ hσ₁ σ₂ hσ₂
        exact decomposition_interior_disjoint hval (List.cons_ne_nil _ _)
          (hverts_leftSimp σ₁ hσ₁) (hverts_rightSimp σ₂ hσ₂)

end Vmatrix

/-! ### Simplex Count (Lemma 2.7) and Example 1 -/

section CountAndExample

/-- **Lemma 2.7 (`\label{lem8}`, general slice count)**: for `b ≠ []`, **Algorithm 1 (`Vmatrix`)**
subdivides `[[a₁, …, aₛ], [b₁, …, bₜ]]ₘ` into `Nat.choose (s + t - 1) s` simplices. -/
theorem length_vmatrixVertices {m : ℕ} (a b : List (Fin m)) (hb : b ≠ []) :
    (vmatrixVertices a b).length = Nat.choose (a.length + b.length - 1) a.length := by
  fun_induction vmatrixVertices a b with
  | case1 b =>
    simp
  | case2 _ _ =>
    exact absurd rfl hb
  | case3 a₁ a' b₁ =>
    simp
  | case4 a₁ a' b₁ b₂ b'' left right ih_left ih_right =>
    have hl := ih_left (List.cons_ne_nil _ _)
    have hr := ih_right (List.cons_ne_nil _ _)
    simp only [left, right, List.length_append, List.length_map, List.length_cons] at hl hr ⊢
    have h1 : a'.length + (b''.length + 1 + 1) - 1 = a'.length + b''.length + 1 := by omega
    have h2 : a'.length + 1 + (b''.length + 1) - 1 = a'.length + b''.length + 1 := by omega
    have h3 : a'.length + 1 + (b''.length + 1 + 1) - 1 = (a'.length + b''.length + 1) + 1 := by
      omega
    rw [hl, hr, h1, h2, h3, ← Nat.choose_succ_succ]

/-- Number of simplices produced by `vmatrixSimplices a b hval`. -/
theorem length_vmatrixSimplices {m : ℕ} (a b : List (Fin m)) (hval : ValidSliceLists m a b) :
    (vmatrixSimplices a b hval).length = Nat.choose (a.length + b.length - 1) a.length := by
  simp [vmatrixSimplices, length_vmatrixVertices a b hval.2.2.2]

/-- **Lemma 2.7 (`\label{lem8}`, special slice count)**: for `2 ≤ m` and `0 ≤ k ≤ m - 1`,
**Algorithm 1 (`Vmatrix`)** subdivides `Lₖ⁻ = [[1, …, k], [k + 1, …, m]]ₘ` into
`Nat.choose (m - 1) k` simplices. -/
theorem length_vmatrixVertices_specialSlice {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ m - 1) :
    (vmatrixVertices ((List.finRange m).take k) ((List.finRange m).drop k)).length =
      Nat.choose (m - 1) k := by
  have hb : (List.finRange m).drop k ≠ [] := by
    intro hnil
    have hlen := congr_arg List.length hnil
    simp only [List.length_drop, List.length_finRange, List.length_nil] at hlen
    omega
  rw [length_vmatrixVertices _ _ hb]
  simp only [List.length_take, List.length_drop, List.length_finRange]
  have hmin : min k m = k := Nat.min_eq_left (by omega)
  rw [hmin]
  congr 1
  omega

/-- **Example 1 (`\label{eg1}`, simplex count)**: for `m = 5` and `k = 2`
(`L₂⁻ = [[0, 1], [2, 3, 4]]₅`), `Vmatrix` produces `6` four-dimensional simplices. -/
theorem example_1_subdivision_count :
    (vmatrixSimplices ((List.finRange 5).take 2) ((List.finRange 5).drop 2)
      (validSliceLists_specialSlice (m := 5) (k := 2) (by omega))).length = 6 := by
  rw [length_vmatrixSimplices]
  decide

/-- **Example 1 (`\label{eg1}`, simplicial subdivision)**: the `6` four-dimensional simplices
produced by `Vmatrix` form a simplicial subdivision of `L₂⁻` in `Δ₅`. -/
theorem example_1_subdivision :
    IsSimplicialSubdivision (specialSlicePolytope 5 2)
      (vmatrixSimplices ((List.finRange 5).take 2) ((List.finRange 5).drop 2)
        (validSliceLists_specialSlice (m := 5) (k := 2) (by omega))) :=
  isSimplicialSubdivision_vmatrixSimplices
    (validSliceLists_specialSlice (m := 5) (k := 2) (by omega))

end CountAndExample

end Papers.arxiv_1011_2039
