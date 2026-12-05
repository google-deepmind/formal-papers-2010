module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian Dong, Xiaoying Wang, Shugong Zhang,
   Peng Li, "Bivariate Quasi-Tower Sets and Their Associated Lagrange Interpolation Bases",
   arXiv:1003.2493 (v2), https://arxiv.org/abs/1003.2493v2. Original paper copyright (c) 2010 the
   author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1003_2493.InterpolationBases
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Point Slices, Cartesian Point Sets, and Tower Sets

This module formalizes horizontal/vertical slices, line coverings, Cartesian point sets (Section 2),
and tower point sets from Tian Dong, Xiaoying Wang, Shugong Zhang, and Peng Li, *Bivariate
Quasi-Tower Sets and Their Associated Lagrange Interpolation Bases* (`arXiv:1003.2493v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_1003_2493.ordinates`, `Papers.arxiv_1003_2493.abscissae`,
  `Papers.arxiv_1003_2493.horizSlice`, `Papers.arxiv_1003_2493.vertSlice`,
  `Papers.arxiv_1003_2493.lowerSetX`, `Papers.arxiv_1003_2493.lowerSetY`:
  horizontal/vertical projections, slices, and slice-profile lower sets `S_x(Ξ)`, `S_y(Ξ)`.
* `Papers.arxiv_1003_2493.HorizLineCover`, `Papers.arxiv_1003_2493.VertLineCover`,
  `Papers.arxiv_1003_2493.HorizPointIndexing`, `Papers.arxiv_1003_2493.VertPointIndexing`:
  ordered line coverings and explicit point enumerations of `Ξ`.
* `Papers.arxiv_1003_2493.IsCartesianSet`,
  `Papers.arxiv_1003_2493.isCartesianSet_iff_antitone_H`,
  `Papers.arxiv_1003_2493.isCartesianSet_iff_antitone_V`,
  `Papers.arxiv_1003_2493.isCartesianSet_iff_antitone_H_or_V`:
  Cartesian point sets and their characterization by nested horizontal/vertical slices.
* `Papers.arxiv_1003_2493.IsXTowerSet`, `Papers.arxiv_1003_2493.IsYTowerSet`:
  `x`-tower sets (`m_0 > m_1 > ⋯ > m_ν ≥ 0` and every horizontal slice contained in `H_0(Ξ)`)
  and dual `y`-tower sets.

## Source correspondence

* Section 2 (lines 250–320): `ordinates`, `abscissae`, `horizSlice`,
  `vertSlice`, `lowerSetX`, `lowerSetY`, `HorizLineCover`, `VertLineCover`, `HorizPointIndexing`,
  `VertPointIndexing`, `IsCartesianSet`, Proposition 1 (`isCartesianSet_iff_antitone_H`,
  `isCartesianSet_iff_antitone_V`, `isCartesianSet_iff_antitone_H_or_V`), and Definition 1
  (`IsXTowerSet`, `IsYTowerSet`, `isXTowerSet_iff`, `isYTowerSet_iff`,
  `isXTowerSet_iff_exists_cover`, `isYTowerSet_iff_exists_cover`).

## Formalization notes

* None in this module; see `Papers/arxiv_1003_2493/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1003_2493

section SlicesAndCartesian

variable {F : Type*}

/-- Ordinates (`y`-coordinates) of the points in `Ξ`. -/
noncomputable def ordinates (Ξ : Finset (Fin 2 → F)) : Finset F :=
  @Finset.image (Fin 2 → F) F (Classical.decEq F) (· 1) Ξ

/-- Abscissae (`x`-coordinates) of the points in `Ξ`. -/
noncomputable def abscissae (Ξ : Finset (Fin 2 → F)) : Finset F :=
  @Finset.image (Fin 2 → F) F (Classical.decEq F) (· 0) Ξ

/-- Horizontal slice `{x : (x, y) ∈ Ξ}` of `Ξ` at ordinate `y`. -/
noncomputable def horizSlice (Ξ : Finset (Fin 2 → F)) (y : F) : Finset F :=
  @Finset.image (Fin 2 → F) F (Classical.decEq F) (· 0)
    (@Finset.filter (Fin 2 → F) (fun p ↦ p 1 = y) (Classical.decPred _) Ξ)

/-- Vertical slice `{y : (x, y) ∈ Ξ}` of `Ξ` at abscissa `x`. -/
noncomputable def vertSlice (Ξ : Finset (Fin 2 → F)) (x : F) : Finset F :=
  @Finset.image (Fin 2 → F) F (Classical.decEq F) (· 1)
    (@Finset.filter (Fin 2 → F) (fun p ↦ p 0 = x) (Classical.decPred _) Ξ)

@[simp, grind =]
theorem mem_ordinates {Ξ : Finset (Fin 2 → F)} {y : F} :
    y ∈ ordinates Ξ ↔ ∃ p ∈ Ξ, p 1 = y := by
  classical simp [ordinates]

@[simp, grind =]
theorem mem_abscissae {Ξ : Finset (Fin 2 → F)} {x : F} :
    x ∈ abscissae Ξ ↔ ∃ p ∈ Ξ, p 0 = x := by
  classical simp [abscissae]

@[simp, grind =]
theorem mem_horizSlice {Ξ : Finset (Fin 2 → F)} {x y : F} :
    x ∈ horizSlice Ξ y ↔ mkPt x y ∈ Ξ := by
  classical
  simp only [horizSlice, @Finset.mem_image _ _ (Classical.decEq F),
    @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨p, ⟨hp, hp1⟩, hp0⟩ ↦ by rwa [← hp0, ← hp1, mkPt_eta],
    fun h ↦ ⟨mkPt x y, ⟨h, rfl⟩, rfl⟩⟩

@[simp, grind =]
theorem mem_vertSlice {Ξ : Finset (Fin 2 → F)} {x y : F} :
    y ∈ vertSlice Ξ x ↔ mkPt x y ∈ Ξ := by
  classical
  simp only [vertSlice, @Finset.mem_image _ _ (Classical.decEq F),
    @Finset.mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun ⟨p, ⟨hp, hp0⟩, hp1⟩ ↦ by rwa [← hp0, ← hp1, mkPt_eta],
    fun h ↦ ⟨mkPt x y, ⟨h, rfl⟩, rfl⟩⟩

theorem ordinates_eq_image [DecidableEq F] (Ξ : Finset (Fin 2 → F)) :
    ordinates Ξ = Ξ.image (· 1) := by ext y; simp

theorem abscissae_eq_image [DecidableEq F] (Ξ : Finset (Fin 2 → F)) :
    abscissae Ξ = Ξ.image (· 0) := by ext x; simp

@[simp] theorem ordinates_empty : ordinates (∅ : Finset (Fin 2 → F)) = ∅ := by ext y; simp
@[simp] theorem abscissae_empty : abscissae (∅ : Finset (Fin 2 → F)) = ∅ := by ext x; simp

@[simp]
theorem ordinates_nonempty_iff {Ξ : Finset (Fin 2 → F)} : (ordinates Ξ).Nonempty ↔ Ξ.Nonempty := by
  simp [Finset.Nonempty]

@[simp]
theorem abscissae_nonempty_iff {Ξ : Finset (Fin 2 → F)} : (abscissae Ξ).Nonempty ↔ Ξ.Nonempty := by
  simp [Finset.Nonempty]

@[simp]
theorem horizSlice_nonempty_iff {Ξ : Finset (Fin 2 → F)} {y : F} :
    (horizSlice Ξ y).Nonempty ↔ y ∈ ordinates Ξ := by
  simp only [Finset.Nonempty, mem_horizSlice, mem_ordinates]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨mkPt x y, hx, rfl⟩, fun ⟨p, hp, hy⟩ ↦ ⟨p 0, by rwa [← hy, mkPt_eta]⟩⟩

@[simp]
theorem vertSlice_nonempty_iff {Ξ : Finset (Fin 2 → F)} {x : F} :
    (vertSlice Ξ x).Nonempty ↔ x ∈ abscissae Ξ := by
  simp only [Finset.Nonempty, mem_vertSlice, mem_abscissae]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨mkPt x y, hy, rfl⟩, fun ⟨p, hp, hx⟩ ↦ ⟨p 1, by rwa [← hx, mkPt_eta]⟩⟩

theorem horizSlice_subset_abscissae (Ξ : Finset (Fin 2 → F)) (y : F) :
    horizSlice Ξ y ⊆ abscissae Ξ := fun x hx ↦
  mem_abscissae.mpr ⟨mkPt x y, mem_horizSlice.mp hx, rfl⟩

theorem vertSlice_subset_ordinates (Ξ : Finset (Fin 2 → F)) (x : F) :
    vertSlice Ξ x ⊆ ordinates Ξ := fun y hy ↦
  mem_ordinates.mpr ⟨mkPt x y, mem_vertSlice.mp hy, rfl⟩

@[simp]
theorem ordinates_swapFinset (Ξ : Finset (Fin 2 → F)) :
    ordinates (swapFinset Ξ) = abscissae Ξ := by
  ext x
  simp only [mem_ordinates, mem_swapFinset, mem_abscissae]
  exact ⟨fun ⟨p, hp, hx⟩ ↦ ⟨swapPt p, hp, hx.symm ▸ rfl⟩,
    fun ⟨p, hp, hx⟩ ↦ ⟨swapPt p, by simpa using hp, hx⟩⟩

@[simp]
theorem abscissae_swapFinset (Ξ : Finset (Fin 2 → F)) :
    abscissae (swapFinset Ξ) = ordinates Ξ := by
  rw [← ordinates_swapFinset, swapFinset_swapFinset]

@[simp]
theorem horizSlice_swapFinset (Ξ : Finset (Fin 2 → F)) (x : F) :
    horizSlice (swapFinset Ξ) x = vertSlice Ξ x := by
  ext y
  have h : swapPt (mkPt y x) = mkPt x y := by rw [← mkPt_eta (swapPt (mkPt y x))]; simp
  simp [h]

@[simp]
theorem vertSlice_swapFinset (Ξ : Finset (Fin 2 → F)) (y : F) :
    vertSlice (swapFinset Ξ) y = horizSlice Ξ y := by
  rw [← horizSlice_swapFinset, swapFinset_swapFinset]

private theorem sum_card_horizSlice (Ξ : Finset (Fin 2 → F)) :
    ∑ y ∈ ordinates Ξ, (horizSlice Ξ y).card = Ξ.card := by
  classical
  have hcard : ∀ y ∈ ordinates Ξ,
      (horizSlice Ξ y).card = (Ξ.filter (fun p ↦ p 1 = y)).card := by
    intro y _
    have heq : horizSlice Ξ y = (Ξ.filter (fun p ↦ p 1 = y)).image (· 0) := by
      ext x
      simp only [mem_horizSlice, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨mkPt x y, ⟨h, rfl⟩, rfl⟩,
        fun ⟨p, ⟨hp, hy⟩, hx⟩ ↦ by rwa [← hx, ← hy, mkPt_eta]⟩
    rw [heq]
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h0 ↦ ?_
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp₁ hp₂
    rw [← mkPt_eta p₁, ← mkPt_eta p₂, h0, hp₁.2, hp₂.2]
  rw [Finset.sum_congr rfl hcard, ordinates_eq_image, ← Finset.card_eq_sum_card_image]

private theorem sum_card_vertSlice (Ξ : Finset (Fin 2 → F)) :
    ∑ x ∈ abscissae Ξ, (vertSlice Ξ x).card = Ξ.card := by
  simpa using sum_card_horizSlice (swapFinset Ξ)

/-- Horizontal slice cardinalities of `Ξ` sorted in non-increasing order `(· ≥ ·)`. -/
noncomputable def rowCardList (Ξ : Finset (Fin 2 → F)) : List ℕ :=
  ((ordinates Ξ).val.map (fun y ↦ (horizSlice Ξ y).card)).sort (· ≥ ·)

/-- Vertical slice cardinalities of `Ξ` sorted in non-increasing order `(· ≥ ·)`. -/
noncomputable def colCardList (Ξ : Finset (Fin 2 → F)) : List ℕ :=
  ((abscissae Ξ).val.map (fun x ↦ (vertSlice Ξ x).card)).sort (· ≥ ·)

theorem rowCardList_def (Ξ : Finset (Fin 2 → F)) :
    rowCardList Ξ = ((ordinates Ξ).val.map (fun y ↦ (horizSlice Ξ y).card)).sort (· ≥ ·) := rfl

theorem colCardList_def (Ξ : Finset (Fin 2 → F)) :
    colCardList Ξ = ((abscissae Ξ).val.map (fun x ↦ (vertSlice Ξ x).card)).sort (· ≥ ·) := rfl

@[simp]
theorem length_rowCardList (Ξ : Finset (Fin 2 → F)) :
    (rowCardList Ξ).length = (ordinates Ξ).card := by
  rw [rowCardList_def, Multiset.length_sort, Multiset.card_map]; rfl

@[simp]
theorem length_colCardList (Ξ : Finset (Fin 2 → F)) :
    (colCardList Ξ).length = (abscissae Ξ).card := by
  rw [colCardList_def, Multiset.length_sort, Multiset.card_map]; rfl

theorem pairwise_ge_rowCardList (Ξ : Finset (Fin 2 → F)) :
    (rowCardList Ξ).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

theorem pairwise_ge_colCardList (Ξ : Finset (Fin 2 → F)) :
    (colCardList Ξ).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

theorem pos_of_mem_rowCardList {Ξ : Finset (Fin 2 → F)} {c : ℕ} (hc : c ∈ rowCardList Ξ) :
    0 < c := by
  rw [rowCardList, Multiset.mem_sort, Multiset.mem_map] at hc
  obtain ⟨y, hy, rfl⟩ := hc
  exact Finset.card_pos.mpr (horizSlice_nonempty_iff.mpr hy)

theorem pos_of_mem_colCardList {Ξ : Finset (Fin 2 → F)} {c : ℕ} (hc : c ∈ colCardList Ξ) :
    0 < c := by
  rw [colCardList, Multiset.mem_sort, Multiset.mem_map] at hc
  obtain ⟨x, hx, rfl⟩ := hc
  exact Finset.card_pos.mpr (vertSlice_nonempty_iff.mpr hx)

@[simp]
theorem rowCardList_swapFinset (Ξ : Finset (Fin 2 → F)) :
    rowCardList (swapFinset Ξ) = colCardList Ξ := by
  simp [rowCardList, colCardList]

@[simp]
theorem colCardList_swapFinset (Ξ : Finset (Fin 2 → F)) :
    colCardList (swapFinset Ξ) = rowCardList Ξ := by
  simp [rowCardList, colCardList]

/-- The horizontal lower set `S_x(Ξ) = L_x(m_0, ..., m_ν)` associated to `Ξ`. -/
noncomputable def lowerSetX (Ξ : Finset (Fin 2 → F)) : Finset (ℕ × ℕ) :=
  lowerSetLx ((rowCardList Ξ).map (· - 1))

/-- The vertical lower set `S_y(Ξ) = L_y(n_0, ..., n_λ)` associated to `Ξ`. -/
noncomputable def lowerSetY (Ξ : Finset (Fin 2 → F)) : Finset (ℕ × ℕ) :=
  lowerSetLy ((colCardList Ξ).map (· - 1))

theorem lowerSetX_def (Ξ : Finset (Fin 2 → F)) :
    lowerSetX Ξ = lowerSetLx ((rowCardList Ξ).map (· - 1)) := rfl

theorem lowerSetY_def (Ξ : Finset (Fin 2 → F)) :
    lowerSetY Ξ = lowerSetLy ((colCardList Ξ).map (· - 1)) := rfl

@[simp]
theorem map_swap_lowerSetX (Ξ : Finset (Fin 2 → F)) :
    (lowerSetX (swapFinset Ξ)).map ⟨Prod.swap, Prod.swap_injective⟩ = lowerSetY Ξ := by
  simp [lowerSetX, lowerSetY]

@[simp]
theorem map_swap_lowerSetY (Ξ : Finset (Fin 2 → F)) :
    (lowerSetY (swapFinset Ξ)).map ⟨Prod.swap, Prod.swap_injective⟩ = lowerSetX Ξ := by
  simp [lowerSetX, lowerSetY]

/-- `S_x(Ξ)` has the same cardinality as `Ξ`. -/
@[simp]
theorem card_lowerSetX (Ξ : Finset (Fin 2 → F)) : (lowerSetX Ξ).card = Ξ.card := by
  rw [lowerSetX_def, card_lowerSetLx, List.map_map]
  have hmap : List.map ((· + 1) ∘ (· - 1)) (rowCardList Ξ) = rowCardList Ξ := by
    rw [List.map_congr_left (g := id) ?_, List.map_id]
    intro c hc
    have hcpos := pos_of_mem_rowCardList hc
    simp only [Function.comp_apply, id_eq]
    omega
  rw [hmap, ← Multiset.sum_coe, rowCardList, Multiset.sort_eq]
  exact sum_card_horizSlice Ξ

/-- `S_y(Ξ)` has the same cardinality as `Ξ`. -/
@[simp]
theorem card_lowerSetY (Ξ : Finset (Fin 2 → F)) : (lowerSetY Ξ).card = Ξ.card := by
  rw [← map_swap_lowerSetX, Finset.card_map, card_lowerSetX, card_swapFinset]

/-- `S_x(Ξ)` is always a lower set in `ℕ × ℕ`. -/
theorem isLowerFinset_lowerSetX (Ξ : Finset (Fin 2 → F)) : IsLowerFinset (lowerSetX Ξ) := by
  rw [lowerSetX_def, isLowerFinset_lowerSetLx_iff, List.isChain_iff_pairwise]
  exact (pairwise_ge_rowCardList Ξ).map _ fun a b hab ↦ Nat.sub_le_sub_right hab 1

/-- `S_y(Ξ)` is always a lower set in `ℕ × ℕ`. -/
theorem isLowerFinset_lowerSetY (Ξ : Finset (Fin 2 → F)) : IsLowerFinset (lowerSetY Ξ) := by
  rw [lowerSetY_def, isLowerFinset_lowerSetLy_iff, List.isChain_iff_pairwise]
  exact (pairwise_ge_colCardList Ξ).map _ fun a b hab ↦ Nat.sub_le_sub_right hab 1

/-- A finite point set `Ξ` is Cartesian if `S_x(Ξ) = S_y(Ξ)`. -/
def IsCartesianSet (Ξ : Finset (Fin 2 → F)) : Prop :=
  lowerSetX Ξ = lowerSetY Ξ

@[simp, grind =]
theorem isCartesianSet_iff {Ξ : Finset (Fin 2 → F)} :
    IsCartesianSet Ξ ↔ lowerSetX Ξ = lowerSetY Ξ := Iff.rfl

theorem isCartesianSet_swapFinset_iff {Ξ : Finset (Fin 2 → F)} :
    IsCartesianSet (swapFinset Ξ) ↔ IsCartesianSet Ξ := by
  simp only [IsCartesianSet]
  constructor
  · intro h
    have hswap := congrArg (Finset.map ⟨Prod.swap, Prod.swap_injective⟩) h
    simpa using hswap.symm
  · intro h
    apply Finset.map_injective ⟨Prod.swap, Prod.swap_injective⟩
    simpa using h.symm

/-- Covering of `Ξ` by horizontal lines `Y = y j` ordered by non-increasing slice cardinality. -/
structure HorizLineCover (Ξ : Finset (Fin 2 → F)) where
  /-- Distinct ordinates covering `Ξ`. -/
  y : Fin (ordinates Ξ).card ↪ F
  /-- The image of `y` equals `ordinates Ξ`. -/
  map_y : Finset.univ.map y = ordinates Ξ
  /-- Slice cardinalities `|H_j(Ξ)|` are non-increasing in `j`. -/
  antitone_card : Antitone (fun j ↦ (horizSlice Ξ (y j)).card)

namespace HorizLineCover

variable {Ξ : Finset (Fin 2 → F)}

/-- The `j`-th horizontal slice `H_j(Ξ)` of abscissae on `Y = c.y j`. -/
noncomputable def H (c : HorizLineCover Ξ) (j : Fin (ordinates Ξ).card) : Finset F :=
  horizSlice Ξ (c.y j)

theorem H_def (c : HorizLineCover Ξ) (j : Fin (ordinates Ξ).card) :
    c.H j = horizSlice Ξ (c.y j) := rfl

/-- Degree bound `m_j = |H_j(Ξ)| - 1` on the `j`-th horizontal line. -/
noncomputable def m (c : HorizLineCover Ξ) (j : Fin (ordinates Ξ).card) : ℕ :=
  (c.H j).card - 1

theorem m_def (c : HorizLineCover Ξ) (j : Fin (ordinates Ξ).card) :
    c.m j = (c.H j).card - 1 := rfl

theorem y_mem_ordinates (c : HorizLineCover Ξ) (j : Fin (ordinates Ξ).card) :
    c.y j ∈ ordinates Ξ := by
  have hy := Finset.mem_map_of_mem c.y (Finset.mem_univ j)
  rwa [c.map_y] at hy

theorem H_nonempty (c : HorizLineCover Ξ) (j : Fin (ordinates Ξ).card) : (c.H j).Nonempty :=
  horizSlice_nonempty_iff.mpr (c.y_mem_ordinates j)

theorem card_H_pos (c : HorizLineCover Ξ) (j : Fin (ordinates Ξ).card) : 0 < (c.H j).card :=
  Finset.card_pos.mpr (c.H_nonempty j)

@[simp]
theorem m_add_one (c : HorizLineCover Ξ) (j : Fin (ordinates Ξ).card) :
    c.m j + 1 = (c.H j).card := by
  have hpos := c.card_H_pos j
  rw [m_def]; omega

theorem antitone_m (c : HorizLineCover Ξ) : Antitone c.m :=
  fun _ _ hij ↦ Nat.sub_le_sub_right (c.antitone_card hij) 1

theorem ofFn_card_H (c : HorizLineCover Ξ) :
    List.ofFn (fun j ↦ (c.H j).card) = rowCardList Ξ := by
  have hpair1 : (List.ofFn (fun j ↦ (c.H j).card)).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun i j hij ↦ c.antitone_card hij.le
  have hperm : List.Perm (List.ofFn (fun j ↦ (c.H j).card)) (rowCardList Ξ) := by
    rw [← Multiset.coe_eq_coe, rowCardList, Multiset.sort_eq]
    have hval : (ordinates Ξ).val = (Finset.univ.map c.y).val := by rw [c.map_y]
    rw [hval, Finset.map_val, Multiset.map_map, Fin.univ_val_map, Multiset.coe_eq_coe]
    exact List.Perm.refl _
  exact hperm.eq_of_pairwise' hpair1 (pairwise_ge_rowCardList Ξ)

theorem ofFn_m_eq (c : HorizLineCover Ξ) :
    List.ofFn c.m = (rowCardList Ξ).map (· - 1) := by
  rw [← c.ofFn_card_H, List.map_ofFn]; rfl

theorem lowerSetX_eq_lowerSetLx (c : HorizLineCover Ξ) :
    lowerSetX Ξ = lowerSetLx (List.ofFn c.m) := by
  rw [lowerSetX_def, c.ofFn_m_eq]

/-- The union `⋃_j H_j(Ξ)` of all horizontal slices equals `abscissae Ξ`. -/
@[simp]
theorem biUnion_H (c : HorizLineCover Ξ) :
    @Finset.biUnion _ _ (Classical.decEq F) Finset.univ c.H = abscissae Ξ := by
  classical
  ext x
  have hmem : x ∈ @Finset.biUnion _ _ (Classical.decEq F) Finset.univ c.H ↔
      ∃ j : Fin (ordinates Ξ).card, x ∈ c.H j := by
    change x ∈ Finset.univ.biUnion c.H ↔ _
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [hmem]
  simp only [H_def, mem_horizSlice, mem_abscissae]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨mkPt x (c.y j), hj, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hp1 : p 1 ∈ Finset.univ.map c.y := by
      rw [c.map_y]; exact mem_ordinates.mpr ⟨p, hp, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hp1
    exact ⟨j, by rwa [hj, mkPt_eta]⟩

theorem biUnion_H_eq [DecidableEq F] (c : HorizLineCover Ξ) :
    Finset.univ.biUnion c.H = abscissae Ξ := by
  ext x
  have h := Finset.ext_iff.mp c.biUnion_H x
  simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using
    (by convert h using 1; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and])

end HorizLineCover

/-- Every finite point set `Ξ` admits a horizontal line covering `HorizLineCover Ξ`. -/
instance instNonemptyHorizLineCover (Ξ : Finset (Fin 2 → F)) :
    Nonempty (HorizLineCover Ξ) := by
  classical
  let e₀ : Fin (ordinates Ξ).card ≃ ↥(ordinates Ξ) := (ordinates Ξ).equivFin.symm
  let f : Fin (ordinates Ξ).card → OrderDual ℕ :=
    fun j ↦ OrderDual.toDual (horizSlice Ξ (e₀ j).1).card
  let σ := Tuple.sort f
  let yEmb : Fin (ordinates Ξ).card ↪ F :=
    (σ.trans e₀).toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨⟨yEmb, ?_, ?_⟩⟩
  · ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, yEmb, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.trans_apply, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e₀ (σ j)).2,
      fun hz ↦ ⟨(σ.trans e₀).symm ⟨z, hz⟩, by simp⟩⟩
  · intro i j hij
    exact Tuple.monotone_sort f hij

/-- Covering of `Ξ` by vertical lines `X = x i` ordered by non-increasing slice cardinality. -/
structure VertLineCover (Ξ : Finset (Fin 2 → F)) where
  /-- Distinct abscissae covering `Ξ`. -/
  x : Fin (abscissae Ξ).card ↪ F
  /-- The image of `x` equals `abscissae Ξ`. -/
  map_x : Finset.univ.map x = abscissae Ξ
  /-- Slice cardinalities `|V_i(Ξ)|` are non-increasing in `i`. -/
  antitone_card : Antitone (fun i ↦ (vertSlice Ξ (x i)).card)

namespace VertLineCover

variable {Ξ : Finset (Fin 2 → F)}

/-- The `i`-th vertical slice `V_i(Ξ)` of ordinates on `X = c.x i`. -/
noncomputable def V (c : VertLineCover Ξ) (i : Fin (abscissae Ξ).card) : Finset F :=
  vertSlice Ξ (c.x i)

theorem V_def (c : VertLineCover Ξ) (i : Fin (abscissae Ξ).card) :
    c.V i = vertSlice Ξ (c.x i) := rfl

/-- Degree bound `n_i = |V_i(Ξ)| - 1` on the `i`-th vertical line. -/
noncomputable def n (c : VertLineCover Ξ) (i : Fin (abscissae Ξ).card) : ℕ :=
  (c.V i).card - 1

theorem n_def (c : VertLineCover Ξ) (i : Fin (abscissae Ξ).card) :
    c.n i = (c.V i).card - 1 := rfl

/-- View a vertical line cover of `Ξ` as a horizontal line cover of `swapFinset Ξ`. -/
noncomputable def toSwapHoriz (c : VertLineCover Ξ) :
    HorizLineCover (swapFinset Ξ) where
  y := (Fin.castOrderIso (congrArg Finset.card (ordinates_swapFinset Ξ))).toEquiv.toEmbedding.trans
    c.x
  map_y := by
    ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, OrderIso.coe_toEquiv, ordinates_swapFinset]
    have hx := Finset.ext_iff.mp c.map_x z
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hx
    rw [← hx]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨_, hj⟩,
      fun ⟨i, hi⟩ ↦ ⟨Fin.cast (congrArg Finset.card (ordinates_swapFinset Ξ)).symm i, by
        simpa using hi⟩⟩
  antitone_card := by
    intro i j hij
    dsimp only
    rw [Function.Embedding.trans_apply, Function.Embedding.trans_apply,
      horizSlice_swapFinset, horizSlice_swapFinset]
    exact c.antitone_card (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hij))

theorem x_mem_abscissae (c : VertLineCover Ξ) (i : Fin (abscissae Ξ).card) :
    c.x i ∈ abscissae Ξ := by
  have hx := Finset.mem_map_of_mem c.x (Finset.mem_univ i)
  rwa [c.map_x] at hx

theorem V_nonempty (c : VertLineCover Ξ) (i : Fin (abscissae Ξ).card) : (c.V i).Nonempty :=
  vertSlice_nonempty_iff.mpr (c.x_mem_abscissae i)

theorem card_V_pos (c : VertLineCover Ξ) (i : Fin (abscissae Ξ).card) : 0 < (c.V i).card :=
  Finset.card_pos.mpr (c.V_nonempty i)

@[simp]
theorem n_add_one (c : VertLineCover Ξ) (i : Fin (abscissae Ξ).card) :
    c.n i + 1 = (c.V i).card := by
  have hpos := c.card_V_pos i; rw [n_def]; omega

theorem antitone_n (c : VertLineCover Ξ) : Antitone c.n :=
  fun _ _ hij ↦ Nat.sub_le_sub_right (c.antitone_card hij) 1

theorem ofFn_card_V (c : VertLineCover Ξ) :
    List.ofFn (fun i ↦ (c.V i).card) = colCardList Ξ := by
  have hpair1 : (List.ofFn (fun i ↦ (c.V i).card)).Pairwise (· ≥ ·) :=
    List.pairwise_ofFn.mpr fun i j hij ↦ c.antitone_card hij.le
  have hperm : List.Perm (List.ofFn (fun i ↦ (c.V i).card)) (colCardList Ξ) := by
    rw [← Multiset.coe_eq_coe, colCardList, Multiset.sort_eq]
    have hval : (abscissae Ξ).val = (Finset.univ.map c.x).val := by rw [c.map_x]
    rw [hval, Finset.map_val, Multiset.map_map, Fin.univ_val_map, Multiset.coe_eq_coe]
    exact List.Perm.refl _
  exact hperm.eq_of_pairwise' hpair1 (pairwise_ge_colCardList Ξ)

theorem ofFn_n_eq (c : VertLineCover Ξ) :
    List.ofFn c.n = (colCardList Ξ).map (· - 1) := by
  rw [← c.ofFn_card_V, List.map_ofFn]; rfl

theorem lowerSetY_eq_lowerSetLy (c : VertLineCover Ξ) :
    lowerSetY Ξ = lowerSetLy (List.ofFn c.n) := by
  rw [lowerSetY_def, c.ofFn_n_eq]

/-- The union `⋃_i V_i(Ξ)` of all vertical slices equals `ordinates Ξ`. -/
@[simp]
theorem biUnion_V (c : VertLineCover Ξ) :
    @Finset.biUnion _ _ (Classical.decEq F) Finset.univ c.V = ordinates Ξ := by
  classical
  ext y
  have hmem : y ∈ @Finset.biUnion _ _ (Classical.decEq F) Finset.univ c.V ↔
      ∃ i : Fin (abscissae Ξ).card, y ∈ c.V i := by
    change y ∈ Finset.univ.biUnion c.V ↔ _
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [hmem]
  simp only [V_def, mem_vertSlice, mem_ordinates]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨mkPt (c.x i) y, hi, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    have hp0 : p 0 ∈ Finset.univ.map c.x := by
      rw [c.map_x]; exact mem_abscissae.mpr ⟨p, hp, rfl⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hp0
    exact ⟨i, by rwa [hi, mkPt_eta]⟩

theorem biUnion_V_eq [DecidableEq F] (c : VertLineCover Ξ) :
    Finset.univ.biUnion c.V = ordinates Ξ := by
  ext y
  have h := Finset.ext_iff.mp c.biUnion_V y
  simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using
    (by convert h using 1; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and])

end VertLineCover

/-- Every finite point set `Ξ` admits a vertical line covering `VertLineCover Ξ`. -/
instance instNonemptyVertLineCover (Ξ : Finset (Fin 2 → F)) :
    Nonempty (VertLineCover Ξ) := by
  obtain ⟨hc⟩ := instNonemptyHorizLineCover (swapFinset Ξ)
  have hcard : (ordinates (swapFinset Ξ)).card = (abscissae Ξ).card :=
    congrArg Finset.card (ordinates_swapFinset Ξ)
  refine ⟨⟨(Fin.castOrderIso hcard.symm).toEquiv.toEmbedding.trans hc.y, ?_, ?_⟩⟩
  · ext z
    have hy := Finset.ext_iff.mp hc.map_y z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, ordinates_swapFinset,
      Function.Embedding.trans_apply, Equiv.coe_toEmbedding, OrderIso.coe_toEquiv] at hy ⊢
    rw [← hy]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨j, hj⟩ ↦ ⟨Fin.cast hcard j, by simpa using hj⟩⟩
  · intro i j hij
    dsimp only
    rw [Function.Embedding.trans_apply, Function.Embedding.trans_apply,
      ← horizSlice_swapFinset Ξ _, ← horizSlice_swapFinset Ξ _]
    exact hc.antitone_card (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hij))

/-- Horizontal line covering of `Ξ` equipped with an explicit enumeration of abscissae on each
horizontal line. -/
structure HorizPointIndexing (Ξ : Finset (Fin 2 → F)) extends HorizLineCover Ξ where
  /-- Enumeration of the abscissae on `Y = y j`. -/
  x : ∀ j : Fin (ordinates Ξ).card, Fin (horizSlice Ξ (y j)).card ↪ F
  /-- The image of `x j` equals `horizSlice Ξ (y j)`. -/
  map_x : ∀ j : Fin (ordinates Ξ).card, Finset.univ.map (x j) = horizSlice Ξ (y j)

namespace HorizPointIndexing

variable {Ξ : Finset (Fin 2 → F)}

/-- The `(i, j)`-th point `(x_{ij}, y_j)` of `Ξ`. -/
def pt (idx : HorizPointIndexing Ξ) (j : Fin (ordinates Ξ).card)
    (i : Fin (horizSlice Ξ (idx.y j)).card) : Fin 2 → F :=
  mkPt (idx.x j i) (idx.y j)

theorem pt_def (idx : HorizPointIndexing Ξ) (j : Fin (ordinates Ξ).card)
    (i : Fin (horizSlice Ξ (idx.y j)).card) :
    idx.pt j i = mkPt (idx.x j i) (idx.y j) := rfl

@[simp]
theorem pt_mem (idx : HorizPointIndexing Ξ) (j : Fin (ordinates Ξ).card)
    (i : Fin (horizSlice Ξ (idx.y j)).card) : idx.pt j i ∈ Ξ := by
  rw [pt_def, ← mem_horizSlice]
  have hx := Finset.mem_map_of_mem (idx.x j) (Finset.mem_univ i)
  rwa [idx.map_x j] at hx

end HorizPointIndexing

/-- Every finite point set `Ξ` admits a horizontal point indexing `HorizPointIndexing Ξ`. -/
instance instNonemptyHorizPointIndexing (Ξ : Finset (Fin 2 → F)) :
    Nonempty (HorizPointIndexing Ξ) := by
  classical
  obtain ⟨hc⟩ := instNonemptyHorizLineCover Ξ
  let xEmb : ∀ j : Fin (ordinates Ξ).card, Fin (horizSlice Ξ (hc.y j)).card ↪ F :=
    fun j ↦ (horizSlice Ξ (hc.y j)).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨⟨hc, xEmb, fun j ↦ ?_⟩⟩
  ext z
  simp only [Finset.mem_map, Finset.mem_univ, true_and, xEmb, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((horizSlice Ξ (hc.y j)).equivFin.symm i).2,
    fun hz ↦ ⟨(horizSlice Ξ (hc.y j)).equivFin ⟨z, hz⟩, by simp⟩⟩

/-- Vertical line covering of `Ξ` equipped with an explicit enumeration of ordinates on each
vertical line. -/
structure VertPointIndexing (Ξ : Finset (Fin 2 → F)) extends VertLineCover Ξ where
  /-- Enumeration of the ordinates on `X = x i`. -/
  y : ∀ i : Fin (abscissae Ξ).card, Fin (vertSlice Ξ (x i)).card ↪ F
  /-- The image of `y i` equals `vertSlice Ξ (x i)`. -/
  map_y : ∀ i : Fin (abscissae Ξ).card, Finset.univ.map (y i) = vertSlice Ξ (x i)

namespace VertPointIndexing

variable {Ξ : Finset (Fin 2 → F)}

/-- The `(i, j)`-th point `(x_i, y_{ij})` of `Ξ`. -/
def pt (idx : VertPointIndexing Ξ) (i : Fin (abscissae Ξ).card)
    (j : Fin (vertSlice Ξ (idx.x i)).card) : Fin 2 → F :=
  mkPt (idx.x i) (idx.y i j)

theorem pt_def (idx : VertPointIndexing Ξ) (i : Fin (abscissae Ξ).card)
    (j : Fin (vertSlice Ξ (idx.x i)).card) :
    idx.pt i j = mkPt (idx.x i) (idx.y i j) := rfl

@[simp]
theorem pt_mem (idx : VertPointIndexing Ξ) (i : Fin (abscissae Ξ).card)
    (j : Fin (vertSlice Ξ (idx.x i)).card) : idx.pt i j ∈ Ξ := by
  rw [pt_def, ← mem_vertSlice]
  have hy := Finset.mem_map_of_mem (idx.y i) (Finset.mem_univ j)
  rwa [idx.map_y i] at hy

end VertPointIndexing

/-- Every finite point set `Ξ` admits a vertical point indexing `VertPointIndexing Ξ`. -/
instance instNonemptyVertPointIndexing (Ξ : Finset (Fin 2 → F)) :
    Nonempty (VertPointIndexing Ξ) := by
  classical
  obtain ⟨vc⟩ := instNonemptyVertLineCover Ξ
  let yEmb : ∀ i : Fin (abscissae Ξ).card, Fin (vertSlice Ξ (vc.x i)).card ↪ F :=
    fun i ↦ (vertSlice Ξ (vc.x i)).equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨⟨vc, yEmb, fun i ↦ ?_⟩⟩
  ext z
  simp only [Finset.mem_map, Finset.mem_univ, true_and, yEmb, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ ((vertSlice Ξ (vc.x i)).equivFin.symm j).2,
    fun hz ↦ ⟨(vertSlice Ξ (vc.x i)).equivFin ⟨z, hz⟩, by simp⟩⟩

private theorem card_row_lowerSetY_eq (Ξ : Finset (Fin 2 → F)) (j : ℕ) :
    ((lowerSetY Ξ).filter (·.2 = j)).card =
      (@Finset.filter F (fun x ↦ j + 1 ≤ (vertSlice Ξ x).card) (Classical.decPred _)
        (abscissae Ξ)).card := by
  classical
  obtain ⟨vc⟩ := instNonemptyVertLineCover Ξ
  have h1 : ((lowerSetY Ξ).filter (·.2 = j)) =
      ((Finset.univ.filter (fun i : Fin (abscissae Ξ).card ↦ j < (vc.V i).card)).map
        ⟨fun i ↦ (i.1, j), fun a b hab ↦ Fin.ext (Prod.mk.inj hab).1⟩) := by
    ext ⟨i, j'⟩
    rw [vc.lowerSetY_eq_lowerSetLy]
    simp only [Finset.mem_filter, mem_lowerSetLy, List.length_ofFn, List.getElem_ofFn,
      Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hi, hij⟩, rfl⟩
      refine ⟨⟨i, hi⟩, ?_, rfl⟩
      have hpos := vc.card_V_pos ⟨i, hi⟩
      rw [vc.n_def] at hij
      omega
    · rintro ⟨k, hk, heq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hlt : j < (vc.V k).card := hk
      have hpos := vc.card_V_pos k
      have hk_eq : (⟨k.1, k.2⟩ : Fin (abscissae Ξ).card) = k := Fin.eta k k.2
      refine ⟨⟨k.2, ?_⟩, rfl⟩
      rw [vc.n_def, hk_eq]
      omega
  rw [h1, Finset.card_map]
  have h2 : (@Finset.filter F (fun x ↦ j + 1 ≤ (vertSlice Ξ x).card) (Classical.decPred _)
      (abscissae Ξ)) =
      (Finset.univ.filter (fun i : Fin (abscissae Ξ).card ↦ j < (vc.V i).card)).map vc.x := by
    ext x
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_map]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hcard⟩
      rw [← vc.map_x] at hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨i, by rw [vc.V_def]; omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨vc.x_mem_abscissae i, by rw [vc.V_def] at hi; omega⟩
  rw [h2, Finset.card_map]

private theorem card_row_lowerSetX_eq {Ξ : Finset (Fin 2 → F)} (hc : HorizLineCover Ξ) (j : ℕ) :
    ((lowerSetX Ξ).filter (·.2 = j)).card =
      if hj : j < (ordinates Ξ).card then (hc.H ⟨j, hj⟩).card else 0 := by
  rw [hc.lowerSetX_eq_lowerSetLx]
  split_ifs with hj
  · have heq : ((lowerSetLx (List.ofFn hc.m)).filter (·.2 = j)) =
        (Finset.Iic (hc.m ⟨j, hj⟩)).map ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨i, j'⟩
      simp only [Finset.mem_filter, mem_lowerSetLx, List.length_ofFn, List.getElem_ofFn,
        Finset.mem_map, Finset.mem_Iic]
      constructor
      · rintro ⟨⟨_, hi⟩, rfl⟩; exact ⟨i, hi, rfl⟩
      · rintro ⟨i₀, hi₀, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨hj, hi₀⟩, rfl⟩
    rw [heq, Finset.card_map, Nat.card_Iic, hc.m_add_one]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨i, j'⟩ hmem rfl
    obtain ⟨hj', _⟩ := mem_lowerSetLx.mp hmem
    simp only [List.length_ofFn] at hj'
    exact hj hj'

private theorem eq_of_isLowerFinset_of_card_row_eq {A B : Finset (ℕ × ℕ)}
    (hA : IsLowerFinset A) (hB : IsLowerFinset B)
    (hrow : ∀ j : ℕ, (A.filter (·.2 = j)).card = (B.filter (·.2 = j)).card) : A = B := by
  have hslice (S : Finset (ℕ × ℕ)) (hS : IsLowerFinset S) (j : ℕ) :
      S.filter (·.2 = j) =
        (Finset.range (S.filter (·.2 = j)).card).map
          ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    let I := (S.filter (·.2 = j)).image Prod.fst
    have hmap : S.filter (·.2 = j) =
        I.map ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨i, j'⟩
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_image, I]
      constructor
      · rintro ⟨hs, rfl⟩; exact ⟨i, ⟨(i, j'), ⟨hs, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨⟨i₀, j₀⟩, ⟨hs, rfl⟩, rfl⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨hs, rfl⟩
    have hI : I = Finset.range I.card := by
      rcases I.eq_empty_or_nonempty with hempty | hne
      · simp [hempty]
      · let mx := I.max' hne
        have hIeq : I = Finset.Iic mx := by
          ext i
          simp only [Finset.mem_Iic]
          refine ⟨fun hi ↦ Finset.le_max' I i hi, fun hle ↦ ?_⟩
          obtain ⟨⟨i₀, j₀⟩, hflt, rfl⟩ := Finset.mem_image.mp (Finset.max'_mem I hne)
          obtain ⟨hs₀, hj₀⟩ := Finset.mem_filter.mp hflt
          exact Finset.mem_image.mpr ⟨(i, j₀), Finset.mem_filter.mpr
            ⟨hS.mem_of_le hs₀ hle le_rfl, hj₀⟩, rfl⟩
        rw [hIeq, Nat.card_Iic, Finset.range_add_one]
        ext i
        simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_range]
        omega
    have hcard : (S.filter (·.2 = j)).card = I.card := by rw [hmap, Finset.card_map]
    rw [hcard, hmap]
    exact congrArg (Finset.map ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩) hI
  ext ⟨i, j⟩
  have h := congrArg (fun T ↦ (i, j) ∈ T)
    ((hslice A hA j).trans (by rw [hrow j, ← hslice B hB j]))
  simpa using h

private theorem card_vertSlice_eq_card_H_mem {Ξ : Finset (Fin 2 → F)} (hc : HorizLineCover Ξ)
    (x : F) :
    (vertSlice Ξ x).card =
      (@Finset.filter (Fin (ordinates Ξ).card) (fun k ↦ x ∈ hc.H k) (Classical.decPred _)
        Finset.univ).card := by
  classical
  have heq : vertSlice Ξ x =
      (@Finset.filter (Fin (ordinates Ξ).card) (fun k ↦ x ∈ hc.H k) (Classical.decPred _)
        Finset.univ).map hc.y := by
    ext y
    rw [Finset.mem_map]
    constructor
    · intro hxy
      rw [mem_vertSlice] at hxy
      have hy : y ∈ Finset.univ.map hc.y := by
        rw [hc.map_y]; exact mem_ordinates.mpr ⟨mkPt x y, hxy, rfl⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hy
      refine ⟨k, ?_, rfl⟩
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      exact ⟨Finset.mem_univ k, by rw [hc.H_def, mem_horizSlice]; exact hxy⟩
    · rintro ⟨k, hk, rfl⟩
      rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hk
      rw [mem_vertSlice]
      simpa [hc.H_def, mem_horizSlice] using hk.2
  rw [heq, Finset.card_map]

/-- Characterization of Cartesian point sets by nested horizontal slices: `Ξ` is Cartesian if and
only if `H_0(Ξ) ⊇ H_1(Ξ) ⊇ ⋯ ⊇ H_ν(Ξ)`. -/
theorem isCartesianSet_iff_antitone_H {Ξ : Finset (Fin 2 → F)} (hc : HorizLineCover Ξ) :
    IsCartesianSet Ξ ↔ Antitone hc.H := by
  classical
  constructor
  · have aux : ∀ n : ℕ, ∀ {Ξ : Finset (Fin 2 → F)} (hc : HorizLineCover Ξ),
        (ordinates Ξ).card = n → IsCartesianSet Ξ → Antitone hc.H := by
      intro n
      induction n with
      | zero =>
        intro Ξ hc hn _ i
        exact Fin.elim0 (Fin.cast hn i)
      | succ m ih =>
        intro Ξ hc hn hcart
        have h0 : 0 < (ordinates Ξ).card := by omega
        let i0 : Fin (ordinates Ξ).card := ⟨0, h0⟩
        have hrow0 : ((lowerSetX Ξ).filter (·.2 = 0)).card =
            ((lowerSetY Ξ).filter (·.2 = 0)).card := by rw [hcart]
        rw [card_row_lowerSetX_eq hc 0, dite_eq_left h0, card_row_lowerSetY_eq Ξ 0] at hrow0
        have hfilt0 : (@Finset.filter F (fun x ↦ 1 ≤ (vertSlice Ξ x).card) (Classical.decPred _)
            (abscissae Ξ)) = abscissae Ξ := by
          ext x
          rw [@Finset.mem_filter _ _ (Classical.decPred _)]
          exact ⟨And.left, fun hx ↦ ⟨hx, Finset.card_pos.mpr (vertSlice_nonempty_iff.mpr hx)⟩⟩
        rw [hfilt0] at hrow0
        have hH0_eq : hc.H i0 = abscissae Ξ :=
          Finset.eq_of_subset_of_card_le (horizSlice_subset_abscissae Ξ (hc.y i0)) hrow0.ge
        let Ξ' := Ξ.filter (fun p ↦ p 1 ≠ hc.y i0)
        have hmem_Ξ' {x y : F} : mkPt x y ∈ Ξ' ↔ mkPt x y ∈ Ξ ∧ y ≠ hc.y i0 := by
          simp [Ξ']
        have hslice_Ξ' (y : F) :
            horizSlice Ξ' y = if y = hc.y i0 then ∅ else horizSlice Ξ y := by
          ext x; split_ifs with hy <;> simp [mem_horizSlice, hmem_Ξ', hy]
        have hord_Ξ' : ordinates Ξ' = (ordinates Ξ).erase (hc.y i0) := by
          ext y
          simp only [Finset.mem_erase, ne_eq, ← horizSlice_nonempty_iff, hslice_Ξ']
          split_ifs with hy <;> simp [hy]
        have hcard_ord' : (ordinates Ξ').card = m := by
          rw [hord_Ξ', Finset.card_erase_of_mem (hc.y_mem_ordinates i0)]; omega
        let y' : Fin (ordinates Ξ').card ↪ F :=
          (Fin.castOrderIso hcard_ord').toEquiv.toEmbedding.trans
            ((Fin.succEmb m).trans ((Fin.castOrderIso hn.symm).toEquiv.toEmbedding.trans hc.y))
        have hy'_apply (j : Fin (ordinates Ξ').card) :
            y' j = hc.y ⟨j.1 + 1, by omega⟩ := rfl
        have hy'_ne (j : Fin (ordinates Ξ').card) : y' j ≠ hc.y i0 := by
          rw [hy'_apply]
          exact fun heq ↦ by
            have := hc.y.injective heq
            simp [i0, Fin.ext_iff] at this
        let hc' : HorizLineCover Ξ' :=
          { y := y'
            map_y := by
              ext z
              rw [Finset.mem_map]
              simp only [Finset.mem_univ, true_and]
              constructor
              · rintro ⟨j, rfl⟩
                have hz_ord : y' j ∈ (ordinates Ξ).erase (hc.y i0) :=
                  Finset.mem_erase.mpr ⟨hy'_ne j, by rw [hy'_apply]; exact hc.y_mem_ordinates _⟩
                exact (Finset.ext_iff.mp hord_Ξ' (y' j)).mpr hz_ord
              · intro hz
                have hz' := (Finset.ext_iff.mp hord_Ξ' z).mp hz
                rw [Finset.mem_erase] at hz'
                obtain ⟨hne, hz_ord⟩ := hz'
                rw [← hc.map_y] at hz_ord
                obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hz_ord
                have hk0 : k.1 ≠ 0 := fun h ↦ hne (congrArg hc.y (Fin.ext h))
                refine ⟨⟨k.1 - 1, by omega⟩, ?_⟩
                rw [hy'_apply]
                exact congrArg hc.y (Fin.ext (by dsimp only; omega))
            antitone_card := by
              intro j₁ j₂ hj
              change (horizSlice Ξ' (y' j₂)).card ≤ (horizSlice Ξ' (y' j₁)).card
              rw [hslice_Ξ' (y' j₁), ite_eq_right_iff.mpr (fun h ↦ absurd h (hy'_ne j₁)),
                hslice_Ξ' (y' j₂), ite_eq_right_iff.mpr (fun h ↦ absurd h (hy'_ne j₂)),
                hy'_apply, hy'_apply]
              exact hc.antitone_card (Fin.le_iff_val_le_val.mpr (by
                have hle := Fin.le_iff_val_le_val.mp hj
                dsimp only; omega)) }
        have hvert_card (x : F) : (vertSlice Ξ' x).card = (vertSlice Ξ x).card - 1 := by
          by_cases hx : x ∈ abscissae Ξ
          · have hxH0 : x ∈ hc.H i0 := hH0_eq.symm ▸ hx
            have hy0_mem : hc.y i0 ∈ vertSlice Ξ x := mem_vertSlice.mpr (mem_horizSlice.mp hxH0)
            have hvert_eq : vertSlice Ξ' x = (vertSlice Ξ x).erase (hc.y i0) := by
              ext y; simp [mem_vertSlice, hmem_Ξ', Finset.mem_erase, and_comm]
            rw [hvert_eq, Finset.card_erase_of_mem hy0_mem]
          · have h0_v : vertSlice Ξ x = ∅ :=
              Finset.not_nonempty_iff_eq_empty.mp (mt vertSlice_nonempty_iff.mp hx)
            have h0_v' : vertSlice Ξ' x = ∅ := by
              ext y
              simp only [mem_vertSlice, hmem_Ξ', Finset.notMem_empty, iff_false, not_and]
              intro hmem
              exact absurd (mem_vertSlice.mpr hmem) (by simp [h0_v])
            simp [h0_v, h0_v']
        have hcart' : IsCartesianSet Ξ' := by
          rw [isCartesianSet_iff]
          refine eq_of_isLowerFinset_of_card_row_eq (isLowerFinset_lowerSetX Ξ')
            (isLowerFinset_lowerSetY Ξ') fun j ↦ ?_
          have hX : ((lowerSetX Ξ').filter (·.2 = j)).card =
              ((lowerSetX Ξ).filter (·.2 = j + 1)).card := by
            rw [card_row_lowerSetX_eq hc' j, card_row_lowerSetX_eq hc (j + 1)]
            by_cases hj : j < (ordinates Ξ').card
            · have hj1 : j + 1 < (ordinates Ξ).card := by omega
              rw [dite_eq_left hj, dite_eq_left hj1]
              have heqH : hc'.H ⟨j, hj⟩ = hc.H ⟨j + 1, hj1⟩ := by
                change horizSlice Ξ' (y' ⟨j, hj⟩) = horizSlice Ξ (hc.y ⟨j + 1, hj1⟩)
                rw [hslice_Ξ', ite_eq_right_iff.mpr (fun h ↦ absurd h (hy'_ne ⟨j, hj⟩)),
                  hy'_apply]
              rw [heqH]
            · have hj1 : ¬ (j + 1 < (ordinates Ξ).card) := by omega
              rw [dite_eq_right hj, dite_eq_right hj1]
          have hY : ((lowerSetY Ξ').filter (·.2 = j)).card =
              ((lowerSetY Ξ).filter (·.2 = j + 1)).card := by
            rw [card_row_lowerSetY_eq Ξ' j, card_row_lowerSetY_eq Ξ (j + 1)]
            congr 1
            ext x
            rw [@Finset.mem_filter _ _ (Classical.decPred _),
              @Finset.mem_filter _ _ (Classical.decPred _)]
            constructor
            · rintro ⟨hx', hle⟩
              have hx : x ∈ abscissae Ξ := by
                obtain ⟨p, hp, rfl⟩ := mem_abscissae.mp hx'
                exact mem_abscissae.mpr ⟨p, (Finset.mem_filter.mp hp).1, rfl⟩
              rw [hvert_card x] at hle
              exact ⟨hx, by omega⟩
            · rintro ⟨hx, hle⟩
              have hle' : j + 1 ≤ (vertSlice Ξ' x).card := by rw [hvert_card x]; omega
              have hne' : (vertSlice Ξ' x).Nonempty :=
                Finset.card_pos.mp (lt_of_lt_of_le (Nat.succ_pos j) hle')
              exact ⟨vertSlice_nonempty_iff.mp hne', hle'⟩
          rw [hX, hY, hcart]
        have hanti' := ih hc' hcard_ord' hcart'
        intro j₁ j₂ hj₁₂
        by_cases hj1_zero : j₁.1 = 0
        · have hj1_eq : j₁ = i0 := Fin.ext hj1_zero
          rw [hj1_eq, hH0_eq]
          exact horizSlice_subset_abscissae Ξ (hc.y j₂)
        · have hk₁_lt : j₁.1 - 1 < (ordinates Ξ').card := by omega
          have hk₂_lt : j₂.1 - 1 < (ordinates Ξ').card := by omega
          let k₁ : Fin (ordinates Ξ').card := ⟨j₁.1 - 1, hk₁_lt⟩
          let k₂ : Fin (ordinates Ξ').card := ⟨j₂.1 - 1, hk₂_lt⟩
          have hj2_pos : 0 < j₂.1 := by
            have := Fin.le_iff_val_le_val.mp hj₁₂
            omega
          have hk₁₂ : k₁ ≤ k₂ := by simp only [Fin.le_iff_val_le_val, k₁, k₂]; omega
          have hsub := hanti' hk₁₂
          have hk1_eq : hc'.H k₁ = hc.H j₁ := by
            change horizSlice Ξ' (y' k₁) = horizSlice Ξ (hc.y j₁)
            rw [hslice_Ξ', ite_eq_right_iff.mpr (fun h ↦ absurd h (hy'_ne k₁)), hy'_apply]
            congr 2; ext; simp [k₁]; omega
          have hk2_eq : hc'.H k₂ = hc.H j₂ := by
            change horizSlice Ξ' (y' k₂) = horizSlice Ξ (hc.y j₂)
            rw [hslice_Ξ', ite_eq_right_iff.mpr (fun h ↦ absurd h (hy'_ne k₂)), hy'_apply]
            congr 2; ext; simp [k₂]; omega
          rwa [hk1_eq, hk2_eq] at hsub
    exact aux (ordinates Ξ).card hc rfl
  · intro hanti
    rw [isCartesianSet_iff]
    refine eq_of_isLowerFinset_of_card_row_eq (isLowerFinset_lowerSetX Ξ)
      (isLowerFinset_lowerSetY Ξ) fun j ↦ ?_
    rw [card_row_lowerSetX_eq hc j, card_row_lowerSetY_eq Ξ j]
    split_ifs with hj
    · let j₀ : Fin (ordinates Ξ).card := ⟨j, hj⟩
      congr 1
      ext x
      rw [@Finset.mem_filter _ _ (Classical.decPred _)]
      constructor
      · intro hxH
        refine ⟨horizSlice_subset_abscissae Ξ (hc.y j₀) hxH, ?_⟩
        rw [card_vertSlice_eq_card_H_mem hc x]
        have hsub : Finset.Iic j₀ ⊆
            @Finset.filter (Fin (ordinates Ξ).card) (fun k ↦ x ∈ hc.H k) (Classical.decPred _)
              Finset.univ := by
          intro k hk
          rw [@Finset.mem_filter _ _ (Classical.decPred _)]
          exact ⟨Finset.mem_univ k, hanti (Finset.mem_Iic.mp hk) hxH⟩
        calc j + 1 = (Finset.Iic j₀).card := by simp [j₀]
          _ ≤ (@Finset.filter (Fin (ordinates Ξ).card) (fun k ↦ x ∈ hc.H k)
              (Classical.decPred _) Finset.univ).card := Finset.card_le_card hsub
      · rintro ⟨_, hcard⟩
        rw [card_vertSlice_eq_card_H_mem hc x] at hcard
        by_contra hxnot
        have hsub : @Finset.filter (Fin (ordinates Ξ).card) (fun k ↦ x ∈ hc.H k)
            (Classical.decPred _) Finset.univ ⊆ Finset.Iio j₀ := by
          intro k hk
          rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hk
          rw [Finset.mem_Iio]
          by_contra hnotlt
          exact hxnot (hanti (le_of_not_gt hnotlt) hk.2)
        have hlt : (@Finset.filter (Fin (ordinates Ξ).card) (fun k ↦ x ∈ hc.H k)
            (Classical.decPred _) Finset.univ).card ≤ j := by
          calc _ ≤ (Finset.Iio j₀).card := Finset.card_le_card hsub
            _ = j := by simp [j₀]
        omega
    · symm
      rw [@Finset.card_eq_zero, @Finset.filter_eq_empty_iff]
      intro x _ hle
      rw [card_vertSlice_eq_card_H_mem hc x] at hle
      have hmax : (@Finset.filter (Fin (ordinates Ξ).card) (fun k ↦ x ∈ hc.H k)
          (Classical.decPred _) Finset.univ).card ≤ (ordinates Ξ).card := by
        simpa using @Finset.card_filter_le (Fin (ordinates Ξ).card)
          (Finset.univ : Finset (Fin (ordinates Ξ).card)) (fun k ↦ x ∈ hc.H k)
          (Classical.decPred _)
      omega

/-- Characterization of Cartesian point sets by nested vertical slices: `Ξ` is Cartesian if and
only if `V_0(Ξ) ⊇ V_1(Ξ) ⊇ ⋯ ⊇ V_λ(Ξ)`. -/
theorem isCartesianSet_iff_antitone_V {Ξ : Finset (Fin 2 → F)} (vc : VertLineCover Ξ) :
    IsCartesianSet Ξ ↔ Antitone vc.V := by
  rw [← isCartesianSet_swapFinset_iff, isCartesianSet_iff_antitone_H vc.toSwapHoriz]
  have hcard : (ordinates (swapFinset Ξ)).card = (abscissae Ξ).card :=
    congrArg Finset.card (ordinates_swapFinset Ξ)
  constructor
  · intro h i j hij
    have hij' : Fin.cast hcard.symm i ≤ Fin.cast hcard.symm j :=
      Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hij)
    have hsub := h hij'
    have hEq (k : Fin (abscissae Ξ).card) :
        vc.toSwapHoriz.H (Fin.cast hcard.symm k) = vc.V k := by
      rw [HorizLineCover.H_def, VertLineCover.V_def]
      change horizSlice (swapFinset Ξ) (vc.x (Fin.cast hcard (Fin.cast hcard.symm k))) = _
      rw [horizSlice_swapFinset, Fin.cast_cast, Fin.cast_refl]
      rfl
    rwa [hEq i, hEq j] at hsub
  · intro h i j hij
    have hij' : Fin.cast hcard i ≤ Fin.cast hcard j :=
      Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hij)
    have hsub := h hij'
    have hEq (k : Fin (ordinates (swapFinset Ξ)).card) :
        vc.toSwapHoriz.H k = vc.V (Fin.cast hcard k) := by
      rw [HorizLineCover.H_def, VertLineCover.V_def]
      change horizSlice (swapFinset Ξ) (vc.x (Fin.cast hcard k)) = _
      rw [horizSlice_swapFinset]
    rwa [← hEq i, ← hEq j] at hsub

/-- Disjunctive characterization of Cartesian point sets: `Ξ` is Cartesian if and only if its
horizontal slices are nested (`Antitone hc.H`) or its vertical slices are nested
(`Antitone vc.V`). -/
theorem isCartesianSet_iff_antitone_H_or_V {Ξ : Finset (Fin 2 → F)} (hc : HorizLineCover Ξ)
    (vc : VertLineCover Ξ) :
    IsCartesianSet Ξ ↔ (Antitone hc.H ∨ Antitone vc.V) := by
  rw [← isCartesianSet_iff_antitone_H hc, ← isCartesianSet_iff_antitone_V vc, or_self]

/-! ### Tower Sets -/

/-- A nonempty finite point set `Ξ` is an `x`-tower set if horizontal slice cardinalities along a
horizontal line covering `c` are strictly decreasing (`m_0 > m_1 > ⋯ > m_ν ≥ 0`) and every
horizontal slice `c.H j` is contained in `c.H 0`. -/
def IsXTowerSet (Ξ : Finset (Fin 2 → F)) : Prop :=
  Ξ.Nonempty ∧ (rowCardList Ξ).IsChain (· > ·) ∧
    ∀ c : HorizLineCover Ξ, ∀ h0 : 0 < (ordinates Ξ).card, ∀ j : Fin (ordinates Ξ).card,
      c.H j ⊆ c.H ⟨0, h0⟩

/-- A nonempty finite point set `Ξ` is a `y`-tower set if vertical slice cardinalities along a
vertical line covering `c` are strictly decreasing (`n_0 > n_1 > ⋯ > n_λ ≥ 0`) and every
vertical slice `c.V i` is contained in `c.V 0`. -/
def IsYTowerSet (Ξ : Finset (Fin 2 → F)) : Prop :=
  Ξ.Nonempty ∧ (colCardList Ξ).IsChain (· > ·) ∧
    ∀ c : VertLineCover Ξ, ∀ h0 : 0 < (abscissae Ξ).card, ∀ i : Fin (abscissae Ξ).card,
      c.V i ⊆ c.V ⟨0, h0⟩

theorem isXTowerSet_iff {Ξ : Finset (Fin 2 → F)} :
    IsXTowerSet Ξ ↔
      Ξ.Nonempty ∧ (rowCardList Ξ).IsChain (· > ·) ∧
        ∀ c : HorizLineCover Ξ, ∀ h0 : 0 < (ordinates Ξ).card, ∀ j : Fin (ordinates Ξ).card,
          c.H j ⊆ c.H ⟨0, h0⟩ := Iff.rfl

theorem isYTowerSet_iff {Ξ : Finset (Fin 2 → F)} :
    IsYTowerSet Ξ ↔
      Ξ.Nonempty ∧ (colCardList Ξ).IsChain (· > ·) ∧
        ∀ c : VertLineCover Ξ, ∀ h0 : 0 < (abscissae Ξ).card, ∀ i : Fin (abscissae Ξ).card,
          c.V i ⊆ c.V ⟨0, h0⟩ := Iff.rfl

theorem isXTowerSet_iff_exists_cover {Ξ : Finset (Fin 2 → F)} :
    IsXTowerSet Ξ ↔
      Ξ.Nonempty ∧ ∃ c : HorizLineCover Ξ, ∃ h0 : 0 < (ordinates Ξ).card,
        StrictAnti (fun j ↦ (c.H j).card) ∧ ∀ j : Fin (ordinates Ξ).card, c.H j ⊆ c.H ⟨0, h0⟩ := by
  constructor
  · rintro ⟨hne, hchain, hsub⟩
    obtain ⟨c⟩ := instNonemptyHorizLineCover Ξ
    have h0 : 0 < (ordinates Ξ).card := Finset.card_pos.mpr (ordinates_nonempty_iff.mpr hne)
    have hstrict : StrictAnti (fun j ↦ (c.H j).card) := by
      rw [← c.ofFn_card_H, List.isChain_iff_pairwise, List.pairwise_ofFn] at hchain
      exact fun i j hij ↦ hchain hij
    exact ⟨hne, c, h0, hstrict, hsub c h0⟩
  · rintro ⟨hne, c, h0, hstrict, hsub⟩
    refine ⟨hne, ?_, ?_⟩
    · rw [← c.ofFn_card_H, List.isChain_iff_pairwise, List.pairwise_ofFn]
      exact fun i j hij ↦ hstrict hij
    · intro c' h0' j
      have hcard0 : (c'.H ⟨0, h0'⟩).card = (c.H ⟨0, h0⟩).card := by
        have h0eq : (List.ofFn (fun k ↦ (c'.H k).card))[0]? =
            (List.ofFn (fun k ↦ (c.H k).card))[0]? := by
          rw [c'.ofFn_card_H, c.ofFn_card_H]
        simpa [List.getElem?_ofFn, h0', h0] using h0eq
      have hy0 : c'.y ⟨0, h0'⟩ = c.y ⟨0, h0⟩ := by
        have hmem : c'.y ⟨0, h0'⟩ ∈ Finset.univ.map c.y := by
          rw [c.map_y]; exact c'.y_mem_ordinates ⟨0, h0'⟩
        obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hmem
        have hk0 : k = ⟨0, h0⟩ := by
          by_contra hkne
          have hpos : (⟨0, h0⟩ : Fin (ordinates Ξ).card) < k :=
            Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hz ↦ hkne (Fin.ext hz))
          have hlt := hstrict hpos
          have hceq : (c.H k).card = (c'.H ⟨0, h0'⟩).card := by
            rw [HorizLineCover.H_def, HorizLineCover.H_def, hk]
          dsimp only at hlt
          omega
        rw [← hk, hk0]
      have hH0 : c'.H ⟨0, h0'⟩ = c.H ⟨0, h0⟩ := by
        rw [HorizLineCover.H_def, HorizLineCover.H_def, hy0]
      have hmemj : c'.y j ∈ Finset.univ.map c.y := by
        rw [c.map_y]; exact c'.y_mem_ordinates j
      obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hmemj
      have hHj : c'.H j = c.H k := by
        rw [HorizLineCover.H_def, HorizLineCover.H_def, hk]
      rw [hH0, hHj]
      exact hsub k

/-- Coordinate swap sends `y`-tower sets to `x`-tower sets. -/
@[simp]
theorem isXTowerSet_swapFinset_iff {Ξ : Finset (Fin 2 → F)} :
    IsXTowerSet (swapFinset Ξ) ↔ IsYTowerSet Ξ := by
  simp only [IsXTowerSet, IsYTowerSet, swapFinset_nonempty, rowCardList_swapFinset]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h c h0 i
    have hcard : (ordinates (swapFinset Ξ)).card = (abscissae Ξ).card :=
      congrArg Finset.card (ordinates_swapFinset Ξ)
    have h0' : 0 < (ordinates (swapFinset Ξ)).card := by omega
    have hsub := h c.toSwapHoriz h0' (Fin.cast hcard.symm i)
    have hEq (k : Fin (abscissae Ξ).card) :
        c.toSwapHoriz.H (Fin.cast hcard.symm k) = c.V k := by
      rw [HorizLineCover.H_def, VertLineCover.V_def]
      change horizSlice (swapFinset Ξ) (c.x (Fin.cast hcard (Fin.cast hcard.symm k))) = _
      rw [horizSlice_swapFinset, Fin.cast_cast, Fin.cast_refl]; rfl
    have hEq0 : c.toSwapHoriz.H ⟨0, h0'⟩ = c.V ⟨0, h0⟩ := by
      have : (⟨0, h0'⟩ : Fin (ordinates (swapFinset Ξ)).card) = Fin.cast hcard.symm ⟨0, h0⟩ :=
        Fin.ext rfl
      rw [this, hEq ⟨0, h0⟩]
    rwa [hEq i, hEq0] at hsub
  · intro h c' h0' j
    have hcard : (ordinates (swapFinset Ξ)).card = (abscissae Ξ).card :=
      congrArg Finset.card (ordinates_swapFinset Ξ)
    have h0 : 0 < (abscissae Ξ).card := by omega
    let vc : VertLineCover Ξ :=
      { x := (Fin.castOrderIso hcard.symm).toEquiv.toEmbedding.trans c'.y
        map_x := by
          ext z
          have hy := Finset.ext_iff.mp c'.map_y z
          simp only [Finset.mem_map, Finset.mem_univ, true_and, ordinates_swapFinset] at hy ⊢
          rw [← hy]
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨k, hk⟩ ↦ ⟨Fin.cast hcard k, by simpa using hk⟩⟩
        antitone_card := by
          intro i₁ i₂ hij
          dsimp only
          rw [Function.Embedding.trans_apply, Function.Embedding.trans_apply,
            ← horizSlice_swapFinset Ξ _, ← horizSlice_swapFinset Ξ _]
          exact c'.antitone_card (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hij)) }
    have hsub := h vc h0 (Fin.cast hcard j)
    have hEq (k : Fin (ordinates (swapFinset Ξ)).card) :
        vc.V (Fin.cast hcard k) = c'.H k := by
      rw [VertLineCover.V_def, HorizLineCover.H_def]
      change vertSlice Ξ (c'.y (Fin.cast hcard.symm (Fin.cast hcard k))) = _
      rw [← horizSlice_swapFinset, Fin.cast_cast, Fin.cast_refl]; rfl
    have hEq0 : vc.V ⟨0, h0⟩ = c'.H ⟨0, h0'⟩ := by
      have : (⟨0, h0⟩ : Fin (abscissae Ξ).card) = Fin.cast hcard ⟨0, h0'⟩ := Fin.ext rfl
      rw [this, hEq ⟨0, h0'⟩]
    rwa [hEq j, hEq0] at hsub

@[simp]
theorem isYTowerSet_swapFinset_iff {Ξ : Finset (Fin 2 → F)} :
    IsYTowerSet (swapFinset Ξ) ↔ IsXTowerSet Ξ := by
  rw [← isXTowerSet_swapFinset_iff, swapFinset_swapFinset]

/-- Existential vertical-line-cover characterization of `y`-tower sets. -/
theorem isYTowerSet_iff_exists_cover {Ξ : Finset (Fin 2 → F)} :
    IsYTowerSet Ξ ↔
      Ξ.Nonempty ∧ ∃ c : VertLineCover Ξ, ∃ h0 : 0 < (abscissae Ξ).card,
        StrictAnti (fun i ↦ (c.V i).card) ∧ ∀ i : Fin (abscissae Ξ).card, c.V i ⊆ c.V ⟨0, h0⟩ := by
  constructor
  · rintro ⟨hne, hchain, hsub⟩
    obtain ⟨c⟩ := instNonemptyVertLineCover Ξ
    have h0 : 0 < (abscissae Ξ).card := Finset.card_pos.mpr (abscissae_nonempty_iff.mpr hne)
    have hstrict : StrictAnti (fun i ↦ (c.V i).card) := by
      rw [← c.ofFn_card_V, List.isChain_iff_pairwise, List.pairwise_ofFn] at hchain
      exact fun i j hij ↦ hchain hij
    exact ⟨hne, c, h0, hstrict, hsub c h0⟩
  · rintro ⟨hne, c, h0, hstrict, hsub⟩
    refine ⟨hne, ?_, ?_⟩
    · rw [← c.ofFn_card_V, List.isChain_iff_pairwise, List.pairwise_ofFn]
      exact fun i j hij ↦ hstrict hij
    · intro c' h0' i
      have hcard0 : (c'.V ⟨0, h0'⟩).card = (c.V ⟨0, h0⟩).card := by
        have h0eq : (List.ofFn (fun k ↦ (c'.V k).card))[0]? =
            (List.ofFn (fun k ↦ (c.V k).card))[0]? := by
          rw [c'.ofFn_card_V, c.ofFn_card_V]
        simpa [List.getElem?_ofFn, h0', h0] using h0eq
      have hx0 : c'.x ⟨0, h0'⟩ = c.x ⟨0, h0⟩ := by
        have hmem : c'.x ⟨0, h0'⟩ ∈ Finset.univ.map c.x := by
          rw [c.map_x]; exact c'.x_mem_abscissae ⟨0, h0'⟩
        obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hmem
        have hk0 : k = ⟨0, h0⟩ := by
          by_contra hkne
          have hpos : (⟨0, h0⟩ : Fin (abscissae Ξ).card) < k :=
            Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hz ↦ hkne (Fin.ext hz))
          have hlt := hstrict hpos
          have hceq : (c.V k).card = (c'.V ⟨0, h0'⟩).card := by
            rw [VertLineCover.V_def, VertLineCover.V_def, hk]
          dsimp only at hlt
          omega
        rw [← hk, hk0]
      have hV0 : c'.V ⟨0, h0'⟩ = c.V ⟨0, h0⟩ := by
        rw [VertLineCover.V_def, VertLineCover.V_def, hx0]
      have hmemi : c'.x i ∈ Finset.univ.map c.x := by
        rw [c.map_x]; exact c'.x_mem_abscissae i
      obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hmemi
      have hVi : c'.V i = c.V k := by
        rw [VertLineCover.V_def, VertLineCover.V_def, hk]
      rw [hV0, hVi]
      exact hsub k

/-- Every nonempty Cartesian set whose horizontal slice cardinalities are strictly decreasing is
an `x`-tower set. -/
theorem IsCartesianSet.isXTowerSet_of_strict {Ξ : Finset (Fin 2 → F)} (hne : Ξ.Nonempty)
    (hcart : IsCartesianSet Ξ) (hstrict : (rowCardList Ξ).IsChain (· > ·)) : IsXTowerSet Ξ := by
  refine ⟨hne, hstrict, fun c h0 j ↦ ?_⟩
  exact ((isCartesianSet_iff_antitone_H c).mp hcart) (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1))

end SlicesAndCartesian

end Papers.arxiv_1003_2493
