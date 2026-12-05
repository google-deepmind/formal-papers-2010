module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoying Wang, Shugong Zhang, Tian Dong, "A
   Bivariate Preprocessing Paradigm for Buchberger-Möller Algorithm", arXiv:1001.1186v1,
   https://arxiv.org/abs/1001.1186. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_1186.Defs

/-!
# Bivariate Lower Sets, Row/Column Tuples, and Horizontal/Vertical Slice Indexings

Formalizes the lower-set representation identities ($L_x / L_y$, $m_j / n_i$, $\nu = n_0$) and
horizontal/vertical slice indexing properties from Section 2 (`\label{pre}`, lines 255–365) of
Xiaoying Wang, Shugong Zhang, and Tian Dong, *"A Bivariate Preprocessing Paradigm for
Buchberger-Möller Algorithm"* (`arXiv:1001.1186v1`):

1. **Lower rectangles and $L_x / L_y$ tuples**: `mem_rectLower_iff_coords`, `card_rectLower`,
   `isLowerSet_rectLower`, `isLowerSet_coe_iff_rectLower_subset`,
   `isLowerSet_lowerSetOfRowWidths_iff`, `isLowerSet_lowerSetOfColHeights_iff`,
   `isGreatest_rowLengths_get`, `lowerSetOfRowWidths_rowLengths`, `antitone_rowLengths`,
   `isGreatest_colLengths_get`, `lowerSetOfColHeights_colLengths`, `antitone_colLengths`, and
   `length_rowLengths_and_colLengths_of_nonempty` ($\nu = n_0$).
2. **Slices, cardinalities, and lower sets $S_x(\Xi) / S_y(\Xi)$**: `rowSlice_eq_image_filter`,
   `colSlice_eq_image_filter`, `sum_card_rowSlice`, `sum_card_colSlice`,
   `isLowerSet_rowLowerSet`, `isLowerSet_colLowerSet`, `card_rowLowerSet`, `card_colLowerSet`.
3. **Inhabited line indexings**: `nonempty_horizontalIndexing`, `nonempty_verticalIndexing`,
   `HorizontalIndexing.slice`, `HorizontalIndexing.rowWidths`,
   `HorizontalIndexing.lowerSetOfRowWidths_eq`, `VerticalIndexing.slice`,
   `VerticalIndexing.colHeights`, and `VerticalIndexing.lowerSetOfColHeights_eq`.

## Main declarations

* `Papers.«arxiv-1001.1186».isLowerSet_lowerSetOfRowWidths_iff`,
  `Papers.«arxiv-1001.1186».isLowerSet_lowerSetOfColHeights_iff`,
  `Papers.«arxiv-1001.1186».isGreatest_rowLengths_get`,
  `Papers.«arxiv-1001.1186».lowerSetOfRowWidths_rowLengths`,
  `Papers.«arxiv-1001.1186».isGreatest_colLengths_get`,
  `Papers.«arxiv-1001.1186».lowerSetOfColHeights_colLengths`,
  `Papers.«arxiv-1001.1186».length_rowLengths_and_colLengths_of_nonempty`.
* `Papers.«arxiv-1001.1186».sum_card_rowSlice`,
  `Papers.«arxiv-1001.1186».sum_card_colSlice`,
  `Papers.«arxiv-1001.1186».isLowerSet_rowLowerSet`,
  `Papers.«arxiv-1001.1186».isLowerSet_colLowerSet`,
  `Papers.«arxiv-1001.1186».card_rowLowerSet`,
  `Papers.«arxiv-1001.1186».card_colLowerSet`.
* `Papers.«arxiv-1001.1186».nonempty_horizontalIndexing`,
  `Papers.«arxiv-1001.1186».nonempty_verticalIndexing`,
  `Papers.«arxiv-1001.1186».HorizontalIndexing.lowerSetOfRowWidths_eq`,
  `Papers.«arxiv-1001.1186».VerticalIndexing.lowerSetOfColHeights_eq`.

## Source correspondence

Corresponds to `WZD2009.tex` (`\label{pre}`, lines 255–365).
-/

public section

namespace Papers.arxiv_1001_1186

open MvPolynomial

/-! ### 1. Lower coordinate rectangles and $L_x / L_y$ tuples -/

private noncomputable def swapExpEmb : (Fin 2 →₀ ℕ) ↪ (Fin 2 →₀ ℕ) :=
  (Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1)).toEquiv.toEmbedding

@[simp]
private lemma swapExpEmb_zero (α : Fin 2 →₀ ℕ) : swapExpEmb α 0 = α 1 := by
  simp [swapExpEmb, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

@[simp]
private lemma swapExpEmb_one (α : Fin 2 →₀ ℕ) : swapExpEmb α 1 = α 0 := by
  simp [swapExpEmb, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

@[simp]
private lemma swapExpEmb_involutive (α : Fin 2 →₀ ℕ) : swapExpEmb (swapExpEmb α) = α :=
  ext_fin_two.2 ⟨by simp, by simp⟩

@[simp]
private lemma swapExpEmb_bivarExp (i j : ℕ) : swapExpEmb (bivarExp i j) = bivarExp j i :=
  ext_fin_two.2 ⟨by simp, by simp⟩

private lemma isLowerSet_map_swapExpEmb_iff {A : Finset (Fin 2 →₀ ℕ)} :
    IsLowerSet (A.map swapExpEmb : Set (Fin 2 →₀ ℕ)) ↔ IsLowerSet (A : Set (Fin 2 →₀ ℕ)) := by
  have hmono : ∀ {A : Finset (Fin 2 →₀ ℕ)},
      IsLowerSet (A : Set (Fin 2 →₀ ℕ)) → IsLowerSet (A.map swapExpEmb : Set (Fin 2 →₀ ℕ)) := by
    intro A hA α β hβα hα; rw [Finset.mem_coe, Finset.mem_map] at hα ⊢
    rcases hα with ⟨γ, hγ, rfl⟩
    obtain ⟨h0, h1⟩ := le_fin_two_iff.1 hβα
    exact ⟨swapExpEmb β, hA (le_fin_two_iff.2 ⟨by simpa using h1, by simpa using h0⟩) hγ,
      swapExpEmb_involutive β⟩
  refine ⟨fun h ↦ ?_, hmono⟩
  have h2 := hmono h; have hmap : (A.map swapExpEmb).map swapExpEmb = A := by ext α; simp
  rwa [hmap] at h2

/-- Coordinatewise characterization of membership in `rectLower α`. -/
theorem mem_rectLower_iff_coords {α β : Fin 2 →₀ ℕ} :
    β ∈ rectLower α ↔ β 0 ≤ α 0 ∧ β 1 ≤ α 1 := mem_rectLower.trans le_fin_two_iff

theorem self_mem_rectLower (α : Fin 2 →₀ ℕ) : α ∈ rectLower α := mem_rectLower.2 le_rfl

theorem zero_mem_rectLower (α : Fin 2 →₀ ℕ) : 0 ∈ rectLower α := mem_rectLower.2 bot_le

@[simp]
theorem card_rectLower (α : Fin 2 →₀ ℕ) : (rectLower α).card = (α 0 + 1) * (α 1 + 1) := by
  rw [rectLower_def, Finset.card_map, Finset.card_product, Nat.card_Iic, Nat.card_Iic]

/-- Every lower coordinate rectangle `rectLower α` is a lower set in `Fin 2 →₀ ℕ`. -/
theorem isLowerSet_rectLower (α : Fin 2 →₀ ℕ) :
    IsLowerSet (rectLower α : Set (Fin 2 →₀ ℕ)) := fun _ _ hγβ hβ ↦
  mem_rectLower.2 (hγβ.trans (mem_rectLower.1 hβ))

/-- Equivalence between `IsLowerSet (A : Set _)` and `∀ α ∈ A, rectLower α ⊆ A`. -/
theorem isLowerSet_coe_iff_rectLower_subset {A : Finset (Fin 2 →₀ ℕ)} :
    IsLowerSet (A : Set (Fin 2 →₀ ℕ)) ↔ ∀ α ∈ A, rectLower α ⊆ A :=
  ⟨fun hA _ hα _ hβ ↦ hA (mem_rectLower.1 hβ) hα, fun h α _ hβα hα ↦ h α hα (mem_rectLower.2 hβα)⟩

/-- Every nonempty lower set `A : Finset (Fin 2 →₀ ℕ)` contains `0`. -/
theorem zero_mem_of_isLowerSet {A : Finset (Fin 2 →₀ ℕ)}
    (hA : IsLowerSet (A : Set (Fin 2 →₀ ℕ))) (hne : A.Nonempty) : (0 : Fin 2 →₀ ℕ) ∈ A :=
  let ⟨_, hα⟩ := hne; hA bot_le hα

@[simp]
theorem lowerSetOfRowWidths_nil : lowerSetOfRowWidths [] = ∅ := by ext; simp

@[simp]
theorem card_lowerSetOfRowWidths (ms : List ℕ) :
    (lowerSetOfRowWidths ms).card = (ms.map (· + 1)).sum := by
  rw [lowerSetOfRowWidths_def, Finset.card_biUnion]
  · have hcard : ∀ j : Fin ms.length,
        ((Finset.Iic ms[j.1]).image fun i ↦ bivarExp i j.1).card = ms[j.1] + 1 := fun j ↦ by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (bivarExp_inj.1 h).1, Nat.card_Iic]
    simp_rw [hcard]; rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ext_get (by simp) (by intro n h1 h2; simp))
  · intro j₁ _ j₂ _ hne; refine Finset.disjoint_left.2 fun α hα₁ hα₂ ↦ ?_
    rcases Finset.mem_image.1 hα₁ with ⟨i₁, -, rfl⟩
    rcases Finset.mem_image.1 hα₂ with ⟨i₂, -, h_eq⟩
    exact hne (Fin.ext (bivarExp_inj.1 h_eq).2.symm)

/-- `lowerSetOfRowWidths ms` is a lower set iff `ms` is antitone ($m_0 \ge \cdots \ge m_\nu$). -/
theorem isLowerSet_lowerSetOfRowWidths_iff {ms : List ℕ} :
    IsLowerSet (lowerSetOfRowWidths ms : Set (Fin 2 →₀ ℕ)) ↔ Antitone ms.get := by
  refine ⟨fun hL a b hab ↦ ?_, fun hAnti α β hβα hα ↦ ?_⟩
  · have hmem : bivarExp ms[b.1] b.1 ∈ lowerSetOfRowWidths ms := by simp
    obtain ⟨_, h0⟩ := mem_lowerSetOfRowWidths.1 (hL (bivarExp_le_bivarExp.2 ⟨le_rfl, hab⟩) hmem)
    simpa using h0
  · rw [Finset.mem_coe, mem_lowerSetOfRowWidths] at hα ⊢
    obtain ⟨h1, h0⟩ := hα; obtain ⟨hle0, hle1⟩ := le_fin_two_iff.1 hβα
    exact ⟨Nat.lt_of_le_of_lt hle1 h1, hle0.trans (h0.trans (hAnti (Fin.mk_le_mk.2 hle1)))⟩

private lemma lowerSetOfColHeights_eq_map_swapExpEmb (ns : List ℕ) :
    lowerSetOfColHeights ns = (lowerSetOfRowWidths ns).map swapExpEmb := by
  ext α; rw [mem_lowerSetOfColHeights, Finset.mem_map]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨swapExpEmb α, mem_lowerSetOfRowWidths.2 ⟨by simpa, by simpa⟩,
      swapExpEmb_involutive α⟩,
    fun ⟨β, hβ, h_eq⟩ ↦ h_eq ▸ by
      obtain ⟨h1, h0⟩ := mem_lowerSetOfRowWidths.1 hβ; exact ⟨by simpa, by simpa⟩⟩

@[simp]
theorem lowerSetOfColHeights_nil : lowerSetOfColHeights [] = ∅ := by ext; simp

@[simp]
theorem card_lowerSetOfColHeights (ns : List ℕ) :
    (lowerSetOfColHeights ns).card = (ns.map (· + 1)).sum := by
  rw [lowerSetOfColHeights_eq_map_swapExpEmb, Finset.card_map, card_lowerSetOfRowWidths]

/-- `lowerSetOfColHeights ns` is a lower set iff `ns` is antitone. -/
theorem isLowerSet_lowerSetOfColHeights_iff {ns : List ℕ} :
    IsLowerSet (lowerSetOfColHeights ns : Set (Fin 2 →₀ ℕ)) ↔ Antitone ns.get := by
  rw [lowerSetOfColHeights_eq_map_swapExpEmb, isLowerSet_map_swapExpEmb_iff,
    isLowerSet_lowerSetOfRowWidths_iff]

private lemma colLengths_eq_rowLengths_map (A : Finset (Fin 2 →₀ ℕ)) :
    colLengths A = rowLengths (A.map swapExpEmb) := by
  have hfilt : ∀ c k, ((A.map swapExpEmb).filter fun α ↦ α c = k) =
      (A.filter fun α ↦ (swapExpEmb α) c = k).map swapExpEmb := fun c k ↦ by
    ext α; simp only [Finset.mem_filter, Finset.mem_map]
    exact ⟨fun ⟨⟨β, hβ, heq⟩, hc⟩ ↦ ⟨β, ⟨hβ, heq ▸ hc⟩, heq⟩,
      fun ⟨β, ⟨hβ, hc⟩, heq⟩ ↦ ⟨⟨β, hβ, heq⟩, heq ▸ hc⟩⟩
  rw [colLengths_def, rowLengths_def]
  have hne_iff : ((A.map swapExpEmb).filter fun α ↦ α 0 = 0).Nonempty ↔
      (A.filter fun α ↦ α 1 = 0).Nonempty := by simp [hfilt 0 0]
  by_cases hne : (A.filter fun α ↦ α 1 = 0).Nonempty
  · have hne' : ((A.map swapExpEmb).filter fun α ↦ α 0 = 0).Nonempty := hne_iff.2 hne
    simp only [hne, hne', ↓reduceIte]
    refine List.ext_getElem (by simp [hfilt 0 0, Finset.sup_map]; rfl) fun i h1 h2 ↦ ?_
    simp only [List.getElem_ofFn, hfilt 1 i, swapExpEmb_one, Finset.sup_map]; rfl
  · have hne' : ¬ ((A.map swapExpEmb).filter fun α ↦ α 0 = 0).Nonempty := mt hne_iff.1 hne
    simp [hne, hne']

@[simp]
theorem rowLengths_empty : rowLengths ∅ = [] := by simp [rowLengths_def]

@[simp]
theorem colLengths_empty : colLengths ∅ = [] := by simp [colLengths_def]

private lemma sup_nat_mem_of_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℕ) :
    ∃ x ∈ s, s.sup f = f x := by
  classical obtain ⟨x, hx, hfx⟩ := Finset.mem_image.1 (Finset.max'_mem _ (hs.image f))
  exact ⟨x, hx, le_antisymm
    (Finset.sup_le fun y hy ↦ hfx ▸ Finset.le_max' _ (f y) (Finset.mem_image_of_mem f hy))
    (Finset.le_sup (f := f) hx)⟩

/-- For a nonempty lower set `A`, `(rowLengths A)[j]` is the greatest abscissa $m_j$ satisfying
`(m_j, j) ∈ A`. -/
theorem isGreatest_rowLengths_get {A : Finset (Fin 2 →₀ ℕ)}
    (hA : IsLowerSet (A : Set (Fin 2 →₀ ℕ))) {j : ℕ} (hj : j < (rowLengths A).length) :
    IsGreatest {h : ℕ | bivarExp h j ∈ A} (rowLengths A)[j] := by
  have h0 : (0 : Fin 2 →₀ ℕ) ∈ A := by
    by_contra hnot
    have hemp : A.filter (fun α ↦ α 0 = 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun α hα _ ↦ hnot (hA bot_le hα)
    simp [rowLengths_def, hemp] at hj
  have hfilt0 : (A.filter fun α ↦ α 0 = 0).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, rfl⟩⟩
  obtain ⟨α_max, hα_max_mem, hν_eq⟩ := sup_nat_mem_of_nonempty hfilt0 (· 1)
  obtain ⟨hα_max_A, hα_max_0⟩ := Finset.mem_filter.1 hα_max_mem
  have hj_lt : j < (A.filter fun α ↦ α 0 = 0).sup (· 1) + 1 := by
    simpa [rowLengths_def, hfilt0] using hj
  have h0j_A : bivarExp 0 j ∈ A :=
    hA (le_fin_two_iff.2 ⟨by simp [hα_max_0], by simp; omega⟩) hα_max_A
  have hfiltj : (A.filter fun α ↦ α 1 = j).Nonempty :=
    ⟨bivarExp 0 j, Finset.mem_filter.2 ⟨h0j_A, bivarExp_one 0 j⟩⟩
  have hget : (rowLengths A)[j] = (A.filter fun α ↦ α 1 = j).sup (· 0) := by
    simp only [rowLengths_def, hfilt0, ↓reduceIte, List.getElem_ofFn]
  rw [hget]
  obtain ⟨β, hβ_mem, hsup_eq⟩ := sup_nat_mem_of_nonempty hfiltj (· 0)
  obtain ⟨hβ_A, hβ_1⟩ := Finset.mem_filter.1 hβ_mem
  refine ⟨by rw [Set.mem_ofPred_eq, hsup_eq, ← hβ_1, bivarExp_eta]; exact hβ_A, fun h hh ↦ ?_⟩
  have hmem : bivarExp h j ∈ A.filter fun α ↦ α 1 = j :=
    Finset.mem_filter.2 ⟨hh, bivarExp_one h j⟩
  simpa using Finset.le_sup (f := (· 0)) hmem

/-- Every lower set `A` satisfies `lowerSetOfRowWidths (rowLengths A) = A`. -/
theorem lowerSetOfRowWidths_rowLengths {A : Finset (Fin 2 →₀ ℕ)}
    (hA : IsLowerSet (A : Set (Fin 2 →₀ ℕ))) : lowerSetOfRowWidths (rowLengths A) = A := by
  ext α; rw [mem_lowerSetOfRowWidths]
  refine ⟨fun ⟨hj, h0⟩ ↦ hA (le_fin_two_iff.2 ⟨by simpa using h0, by simp⟩)
    (isGreatest_rowLengths_get hA hj).1, fun hα ↦ ?_⟩
  have hfilt0 : (A.filter fun β ↦ β 0 = 0).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨hA bot_le hα, rfl⟩⟩
  have h0α1 : bivarExp 0 (α 1) ∈ A := hA (le_fin_two_iff.2 ⟨by simp, by simp⟩) hα
  have hα1_le : α 1 ≤ (A.filter fun β ↦ β 0 = 0).sup (· 1) := by
    simpa using Finset.le_sup (f := (· 1)) (Finset.mem_filter.2 ⟨h0α1, bivarExp_zero 0 (α 1)⟩)
  have hj : α 1 < (rowLengths A).length := by
    simp only [rowLengths_def, hfilt0, ↓reduceIte, List.length_ofFn]; omega
  exact ⟨hj, (isGreatest_rowLengths_get hA hj).2 (by change bivarExp _ _ ∈ A; rwa [bivarExp_eta])⟩

/-- `rowLengths A` of any lower set `A` is antitone ($m_0 \ge \cdots \ge m_\nu$). -/
theorem antitone_rowLengths {A : Finset (Fin 2 →₀ ℕ)}
    (hA : IsLowerSet (A : Set (Fin 2 →₀ ℕ))) : Antitone (rowLengths A).get := by
  rw [← isLowerSet_lowerSetOfRowWidths_iff, lowerSetOfRowWidths_rowLengths hA]; exact hA

/-- For a nonempty lower set `A`, `(colLengths A)[i]` is the greatest ordinate $n_i$ with
`(i, n_i) ∈ A`. -/
theorem isGreatest_colLengths_get {A : Finset (Fin 2 →₀ ℕ)}
    (hA : IsLowerSet (A : Set (Fin 2 →₀ ℕ))) {i : ℕ} (hi : i < (colLengths A).length) :
    IsGreatest {k : ℕ | bivarExp i k ∈ A} (colLengths A)[i] := by
  have hi' : i < (rowLengths (A.map swapExpEmb)).length := (colLengths_eq_rowLengths_map A) ▸ hi
  have hG := isGreatest_rowLengths_get (isLowerSet_map_swapExpEmb_iff.2 hA) hi'
  have hset : {h : ℕ | bivarExp h i ∈ A.map swapExpEmb} = {k : ℕ | bivarExp i k ∈ A} := by
    ext k; simp only [Set.mem_ofPred_eq, Finset.mem_map]
    exact ⟨fun ⟨β, hβ, heq⟩ ↦ by rwa [← swapExpEmb_involutive β, heq, swapExpEmb_bivarExp] at hβ,
      fun hk ↦ ⟨bivarExp i k, hk, swapExpEmb_bivarExp i k⟩⟩
  simpa only [colLengths_eq_rowLengths_map, hset] using hG

/-- Every lower set `A` satisfies `lowerSetOfColHeights (colLengths A) = A`. -/
theorem lowerSetOfColHeights_colLengths {A : Finset (Fin 2 →₀ ℕ)}
    (hA : IsLowerSet (A : Set (Fin 2 →₀ ℕ))) : lowerSetOfColHeights (colLengths A) = A := by
  rw [colLengths_eq_rowLengths_map, lowerSetOfColHeights_eq_map_swapExpEmb,
    lowerSetOfRowWidths_rowLengths (isLowerSet_map_swapExpEmb_iff.2 hA)]; ext α; simp

/-- `colLengths A` of any lower set `A` is antitone ($n_0 \ge \cdots \ge n_{m_0}$). -/
theorem antitone_colLengths {A : Finset (Fin 2 →₀ ℕ)}
    (hA : IsLowerSet (A : Set (Fin 2 →₀ ℕ))) : Antitone (colLengths A).get := by
  rw [← isLowerSet_lowerSetOfColHeights_iff, lowerSetOfColHeights_colLengths hA]; exact hA

/-- For any nonempty lower set `A`, $\nu = n_0$ and $m_0$ match the column/row tuple lengths. -/
theorem length_rowLengths_and_colLengths_of_nonempty {A : Finset (Fin 2 →₀ ℕ)}
    (hA : IsLowerSet (A : Set (Fin 2 →₀ ℕ))) (hne : A.Nonempty) :
    ∃ (hrow : 0 < (rowLengths A).length) (hcol : 0 < (colLengths A).length),
      (rowLengths A).length = (colLengths A)[0] + 1 ∧
        (colLengths A).length = (rowLengths A)[0] + 1 := by
  have h0 : (0 : Fin 2 →₀ ℕ) ∈ A := zero_mem_of_isLowerSet hA hne
  have hf0 : (A.filter fun α ↦ α 0 = 0).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, rfl⟩⟩
  have hf1 : (A.filter fun α ↦ α 1 = 0).Nonempty := ⟨0, Finset.mem_filter.2 ⟨h0, rfl⟩⟩
  refine ⟨by simp [rowLengths_def, hf0], by simp [colLengths_def, hf1], ?_, ?_⟩ <;>
    simp only [rowLengths_def, colLengths_def, hf0, hf1, ↓reduceIte, List.length_ofFn,
      List.getElem_ofFn]

/-! ### 2. Slices, cardinalities, and lower sets $S_x(\Xi)$, $S_y(\Xi)$ -/

section Slices
variable {F : Type*}

private lemma ext_point_fin_two {p q : Fin 2 → F} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ funext fun k ↦ by fin_cases k <;> assumption⟩

private lemma eta_point_fin_two (p : Fin 2 → F) : ![p 0, p 1] = p :=
  ext_point_fin_two.2 ⟨rfl, rfl⟩

private def swapPointEmb (F : Type*) : (Fin 2 → F) ↪ (Fin 2 → F) where
  toFun p := ![p 1, p 0]
  inj' _ _ h := ext_point_fin_two.2 ⟨(ext_point_fin_two.1 h).2, (ext_point_fin_two.1 h).1⟩

@[simp]
private lemma swapPointEmb_zero (p : Fin 2 → F) : swapPointEmb F p 0 = p 1 := rfl

@[simp]
private lemma swapPointEmb_one (p : Fin 2 → F) : swapPointEmb F p 1 = p 0 := rfl

@[simp]
private lemma swapPointEmb_involutive (p : Fin 2 → F) :
    swapPointEmb F (swapPointEmb F p) = p := ext_point_fin_two.2 ⟨rfl, rfl⟩

private lemma mem_map_swapPointEmb {Ξ : Finset (Fin 2 → F)} {p : Fin 2 → F} :
    p ∈ Ξ.map (swapPointEmb F) ↔ ![p 1, p 0] ∈ Ξ :=
  Finset.mem_map.trans ⟨fun ⟨q, hq, heq⟩ ↦ heq ▸ by simpa [eta_point_fin_two] using hq,
    fun hp ↦ ⟨![p 1, p 0], hp, eta_point_fin_two p⟩⟩

private lemma xCoords_map_swapPointEmb (Ξ : Finset (Fin 2 → F)) :
    xCoords (Ξ.map (swapPointEmb F)) = yCoords Ξ := by
  ext y; simp only [mem_xCoords, mem_yCoords, mem_map_swapPointEmb]
  exact ⟨fun ⟨p, hp, h0⟩ ↦ ⟨![p 1, p 0], hp, h0⟩,
    fun ⟨q, hq, h1⟩ ↦ ⟨![q 1, q 0], by simpa [eta_point_fin_two] using hq, h1⟩⟩

private lemma yCoords_map_swapPointEmb (Ξ : Finset (Fin 2 → F)) :
    yCoords (Ξ.map (swapPointEmb F)) = xCoords Ξ := by
  ext x; simp only [mem_xCoords, mem_yCoords, mem_map_swapPointEmb]
  exact ⟨fun ⟨p, hp, h1⟩ ↦ ⟨![p 1, p 0], hp, h1⟩,
    fun ⟨q, hq, h0⟩ ↦ ⟨![q 1, q 0], by simpa [eta_point_fin_two] using hq, h0⟩⟩

/-- Equivalence of `rowSlice Ξ y₀` with projecting `{p ∈ Ξ | p 1 = y₀}` onto coordinate `0`. -/
theorem rowSlice_eq_image_filter [DecidableEq F] (Ξ : Finset (Fin 2 → F)) (y₀ : F) :
    rowSlice Ξ y₀ = (Ξ.filter fun p ↦ p 1 = y₀).image (· 0) := by
  ext x; simp only [mem_rowSlice, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨![x, y₀], ⟨h, rfl⟩, rfl⟩,
    fun ⟨p, ⟨hp, h1⟩, h0⟩ ↦ h0 ▸ h1 ▸ by rwa [eta_point_fin_two]⟩

theorem rowSlice_subset_xCoords (Ξ : Finset (Fin 2 → F)) (y₀ : F) :
    rowSlice Ξ y₀ ⊆ xCoords Ξ := fun x hx ↦ mem_xCoords.2 ⟨![x, y₀], mem_rowSlice.1 hx, rfl⟩

@[simp]
theorem rowSlice_nonempty_iff {Ξ : Finset (Fin 2 → F)} {y₀ : F} :
    (rowSlice Ξ y₀).Nonempty ↔ y₀ ∈ yCoords Ξ := by
  simp only [Finset.Nonempty, mem_rowSlice, mem_yCoords]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨![x, y₀], hx, rfl⟩,
    fun ⟨p, hp, h1⟩ ↦ ⟨p 0, h1 ▸ by rwa [eta_point_fin_two]⟩⟩

theorem card_rowSlice_pos_iff {Ξ : Finset (Fin 2 → F)} {y₀ : F} :
    0 < (rowSlice Ξ y₀).card ↔ y₀ ∈ yCoords Ξ := Finset.card_pos.trans rowSlice_nonempty_iff

private lemma rowSlice_map_swapPointEmb (Ξ : Finset (Fin 2 → F)) (x₀ : F) :
    rowSlice (Ξ.map (swapPointEmb F)) x₀ = colSlice Ξ x₀ := by
  ext y; simp only [mem_rowSlice, mem_colSlice, mem_map_swapPointEmb]; rfl

/-- Equivalence of `colSlice Ξ x₀` with projecting `{p ∈ Ξ | p 0 = x₀}` onto coordinate `1`. -/
theorem colSlice_eq_image_filter [DecidableEq F] (Ξ : Finset (Fin 2 → F)) (x₀ : F) :
    colSlice Ξ x₀ = (Ξ.filter fun p ↦ p 0 = x₀).image (· 1) := by
  ext y; simp only [mem_colSlice, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨![x₀, y], ⟨h, rfl⟩, rfl⟩,
    fun ⟨p, ⟨hp, h0⟩, h1⟩ ↦ h0 ▸ h1 ▸ by rwa [eta_point_fin_two]⟩

theorem colSlice_subset_yCoords (Ξ : Finset (Fin 2 → F)) (x₀ : F) :
    colSlice Ξ x₀ ⊆ yCoords Ξ := fun y hy ↦ mem_yCoords.2 ⟨![x₀, y], mem_colSlice.1 hy, rfl⟩

@[simp]
theorem colSlice_nonempty_iff {Ξ : Finset (Fin 2 → F)} {x₀ : F} :
    (colSlice Ξ x₀).Nonempty ↔ x₀ ∈ xCoords Ξ := by
  rw [← rowSlice_map_swapPointEmb, rowSlice_nonempty_iff, yCoords_map_swapPointEmb]

theorem card_colSlice_pos_iff {Ξ : Finset (Fin 2 → F)} {x₀ : F} :
    0 < (colSlice Ξ x₀).card ↔ x₀ ∈ xCoords Ξ := Finset.card_pos.trans colSlice_nonempty_iff

/-- Summing horizontal slice cardinalities over `yCoords Ξ` recovers `Ξ.card`. -/
theorem sum_card_rowSlice (Ξ : Finset (Fin 2 → F)) :
    ∑ y ∈ yCoords Ξ, (rowSlice Ξ y).card = Ξ.card := by
  classical
  have hpart : Ξ = (yCoords Ξ).biUnion fun y ↦ (rowSlice Ξ y).image fun x ↦ ![x, y] := by
    ext p; simp only [Finset.mem_biUnion, mem_yCoords, Finset.mem_image, mem_rowSlice]
    exact ⟨fun hp ↦ ⟨p 1, ⟨p, hp, rfl⟩, p 0, by rwa [eta_point_fin_two], eta_point_fin_two p⟩,
      fun ⟨_, _, _, hxy, hp⟩ ↦ hp ▸ hxy⟩
  conv_rhs => rw [hpart]
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun _ _ ↦
      (Finset.card_image_of_injective _ fun _ _ h ↦ (ext_point_fin_two.1 h).1).symm
  · intro y₁ _ y₂ _ hne; refine Finset.disjoint_left.2 fun p hp₁ hp₂ ↦ ?_
    rcases Finset.mem_image.1 hp₁ with ⟨x₁, -, rfl⟩
    rcases Finset.mem_image.1 hp₂ with ⟨x₂, -, h_eq⟩
    exact hne (ext_point_fin_two.1 h_eq).2.symm

/-- Summing vertical slice cardinalities over `xCoords Ξ` recovers `Ξ.card`. -/
theorem sum_card_colSlice (Ξ : Finset (Fin 2 → F)) :
    ∑ x ∈ xCoords Ξ, (colSlice Ξ x).card = Ξ.card := by
  simpa only [yCoords_map_swapPointEmb, rowSlice_map_swapPointEmb, Finset.card_map]
    using sum_card_rowSlice (Ξ.map (swapPointEmb F))

private lemma rowLowerSet_map_swapPointEmb (Ξ : Finset (Fin 2 → F)) :
    rowLowerSet (Ξ.map (swapPointEmb F)) = (colLowerSet Ξ).map swapExpEmb := by
  ext α; rw [mem_rowLowerSet, Finset.mem_map, yCoords_map_swapPointEmb]
  simp_rw [rowSlice_map_swapPointEmb]
  exact ⟨fun h1 ↦ ⟨swapExpEmb α, by simpa [mem_colLowerSet] using h1, swapExpEmb_involutive α⟩,
    fun ⟨β, hβ, heq⟩ ↦ heq ▸ by simpa using mem_colLowerSet.1 hβ⟩

@[simp]
theorem rowLowerSet_empty : rowLowerSet (∅ : Finset (Fin 2 → F)) = ∅ := by ext; simp

@[simp]
theorem colLowerSet_empty : colLowerSet (∅ : Finset (Fin 2 → F)) = ∅ := by ext; simp

/-- `rowLowerSet Ξ` is always a lower set in `Fin 2 →₀ ℕ`. -/
theorem isLowerSet_rowLowerSet (Ξ : Finset (Fin 2 → F)) :
    IsLowerSet (rowLowerSet Ξ : Set (Fin 2 →₀ ℕ)) := fun _ _ hβα hα ↦ by
  rw [Finset.mem_coe, mem_rowLowerSet] at hα ⊢; obtain ⟨hle0, hle1⟩ := le_fin_two_iff.1 hβα
  exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hα (Finset.card_le_card fun _ hy ↦
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1, lt_of_le_of_lt hle0
      (Finset.mem_filter.1 hy).2⟩))

/-- `colLowerSet Ξ` is always a lower set in `Fin 2 →₀ ℕ`. -/
theorem isLowerSet_colLowerSet (Ξ : Finset (Fin 2 → F)) :
    IsLowerSet (colLowerSet Ξ : Set (Fin 2 →₀ ℕ)) := by
  rw [← isLowerSet_map_swapExpEmb_iff, ← rowLowerSet_map_swapPointEmb]
  exact isLowerSet_rowLowerSet _

private lemma sum_filter_lt_eq_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) (M : ℕ)
    (hM : ∀ y ∈ s, f y ≤ M) :
    (∑ i ∈ Finset.range M, (s.filter fun y ↦ i < f y).card) = ∑ y ∈ s, f y := by
  calc
    (∑ i ∈ Finset.range M, (s.filter fun y ↦ i < f y).card)
      = ∑ i ∈ Finset.range M, ∑ y ∈ s, if i < f y then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
    _ = ∑ y ∈ s, ∑ i ∈ Finset.range M, if i < f y then 1 else 0 := Finset.sum_comm
    _ = ∑ y ∈ s, f y := Finset.sum_congr rfl fun y hy ↦ by
          rw [← Finset.card_filter]
          have hfilt : (Finset.range M).filter (fun i ↦ i < f y) = Finset.range (f y) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range]; have := hM y hy; omega
          rw [hfilt, Finset.card_range]

/-- The cardinality of `rowLowerSet Ξ` equals `Ξ.card`. -/
@[simp]
theorem card_rowLowerSet (Ξ : Finset (Fin 2 → F)) : (rowLowerSet Ξ).card = Ξ.card := by
  rw [rowLowerSet_def, Finset.card_biUnion]
  · have himg : ∀ i,
        ((Finset.range ((yCoords Ξ).filter fun y ↦ i < (rowSlice Ξ y).card).card).image fun j ↦
          bivarExp i j).card =
        ((yCoords Ξ).filter fun y ↦ i < (rowSlice Ξ y).card).card := fun i ↦ by
      rw [Finset.card_image_of_injective _ fun _ _ h ↦ (bivarExp_inj.1 h).2, Finset.card_range]
    simp_rw [himg]
    rw [sum_filter_lt_eq_sum (yCoords Ξ) (fun y ↦ (rowSlice Ξ y).card) (xCoords Ξ).card
      (fun y _ ↦ Finset.card_le_card (rowSlice_subset_xCoords Ξ y)), sum_card_rowSlice]
  · intro i₁ _ i₂ _ hne; refine Finset.disjoint_left.2 fun α hα₁ hα₂ ↦ ?_
    rcases Finset.mem_image.1 hα₁ with ⟨j₁, -, rfl⟩
    rcases Finset.mem_image.1 hα₂ with ⟨j₂, -, h_eq⟩
    exact hne (bivarExp_inj.1 h_eq).1.symm

/-- The cardinality of `colLowerSet Ξ` equals `Ξ.card`. -/
@[simp]
theorem card_colLowerSet (Ξ : Finset (Fin 2 → F)) : (colLowerSet Ξ).card = Ξ.card := by
  rw [← Finset.card_map swapExpEmb, ← rowLowerSet_map_swapPointEmb, card_rowLowerSet,
    Finset.card_map]

/-! ### 3. Inhabited horizontal and vertical indexings -/

private def VerticalIndexing.toHorizontal {Ξ : Finset (Fin 2 → F)} (V : VerticalIndexing Ξ) :
    HorizontalIndexing (Ξ.map (swapPointEmb F)) where
  rows := V.cols
  rows_nodup := V.cols_nodup
  mem_rows_iff x := by rw [V.mem_cols_iff, yCoords_map_swapPointEmb]
  antitone_card i j hij := by simpa only [rowSlice_map_swapPointEmb] using V.antitone_card hij
  rowPoints := V.colPoints
  rowPoints_nodup := V.colPoints_nodup
  mem_rowPoints_iff i y := by simpa only [rowSlice_map_swapPointEmb] using V.mem_colPoints_iff i y

private lemma exists_sorted_list_of_finset {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∃ l : List α, l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ s) ∧
      Antitone (fun i : Fin l.length ↦ f l[i.1]) := by
  classical
  let r : α → α → Prop := fun a b ↦ f b ≤ f a
  let l := s.toList.insertionSort r
  have hperm : l.Perm s.toList := List.perm_insertionSort r s.toList
  have : Std.Total r := ⟨fun a b ↦ Nat.le_total (f b) (f a)⟩
  have : IsTrans α r := ⟨fun _ _ _ h1 h2 ↦ le_trans h2 h1⟩
  have hpair : l.Pairwise r := List.pairwise_insertionSort r s.toList
  refine ⟨l, hperm.nodup_iff.2 s.nodup_toList, fun a ↦ hperm.mem_iff.trans Finset.mem_toList,
    fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt; exacts [le_rfl, List.pairwise_iff_get.1 hpair i j hlt]

/-- Every finite bivariate point set `Ξ : Finset (Fin 2 → F)` admits a `HorizontalIndexing`. -/
theorem nonempty_horizontalIndexing (Ξ : Finset (Fin 2 → F)) :
    Nonempty (HorizontalIndexing Ξ) := by
  classical
  obtain ⟨rows, hnodup, hmem, hanti⟩ :=
    exists_sorted_list_of_finset (yCoords Ξ) (fun y ↦ (rowSlice Ξ y).card)
  exact ⟨⟨rows, hnodup, hmem, hanti, fun j ↦ (rowSlice Ξ rows[j.1]).toList,
    fun _ ↦ Finset.nodup_toList _, fun _ _ ↦ Finset.mem_toList⟩⟩

/-- Every finite bivariate point set `Ξ : Finset (Fin 2 → F)` admits a `VerticalIndexing`. -/
theorem nonempty_verticalIndexing (Ξ : Finset (Fin 2 → F)) :
    Nonempty (VerticalIndexing Ξ) := by
  classical
  obtain ⟨cols, hnodup, hmem, hanti⟩ :=
    exists_sorted_list_of_finset (xCoords Ξ) (fun x ↦ (colSlice Ξ x).card)
  exact ⟨⟨cols, hnodup, hmem, hanti, fun i ↦ (colSlice Ξ cols[i.1]).toList,
    fun _ ↦ Finset.nodup_toList _, fun _ _ ↦ Finset.mem_toList⟩⟩

namespace HorizontalIndexing
variable {Ξ : Finset (Fin 2 → F)} (H : HorizontalIndexing Ξ)

/-- Horizontal abscissa set $H_j(\Xi)$ on the $j$-th horizontal line of `H`. -/
noncomputable def slice (j : Fin H.rows.length) : Finset F := rowSlice Ξ H.rows[j.1]

/-- Definitional formula for `HorizontalIndexing.slice`. -/
theorem slice_def (j : Fin H.rows.length) : H.slice j = rowSlice Ξ H.rows[j.1] := by
  unfold slice; rfl

@[simp, grind =]
theorem mem_slice_iff {j : Fin H.rows.length} {x : F} :
    x ∈ H.slice j ↔ ![x, H.rows[j.1]] ∈ Ξ := by
  rw [slice_def, mem_rowSlice]

theorem rows_toFinset [DecidableEq F] : H.rows.toFinset = yCoords Ξ := by
  ext y; rw [List.mem_toFinset, H.mem_rows_iff]

theorem rowPoints_toFinset [DecidableEq F] (j : Fin H.rows.length) :
    (H.rowPoints j).toFinset = H.slice j := by
  ext x; rw [List.mem_toFinset, H.mem_rowPoints_iff, slice_def]

@[simp]
theorem length_rows : H.rows.length = (yCoords Ξ).card := by
  classical rw [← H.rows_toFinset, List.toFinset_card_of_nodup H.rows_nodup]

@[simp]
theorem length_rowPoints (j : Fin H.rows.length) :
    (H.rowPoints j).length = (H.slice j).card := by
  classical rw [← H.rowPoints_toFinset j, List.toFinset_card_of_nodup (H.rowPoints_nodup j)]

theorem card_slice_pos (j : Fin H.rows.length) : 0 < (H.slice j).card :=
  card_rowSlice_pos_iff.2 ((H.mem_rows_iff _).1 (List.getElem_mem j.2))

/-- Tuple $(m_0, \ldots, m_\nu)$ of maximum abscissa indices along `H`. -/
noncomputable def rowWidths : List ℕ :=
  List.ofFn fun j : Fin H.rows.length ↦ (H.slice j).card - 1

/-- Definitional formula for `HorizontalIndexing.rowWidths`. -/
theorem rowWidths_def :
    H.rowWidths = List.ofFn fun j : Fin H.rows.length ↦ (H.slice j).card - 1 := by
  unfold rowWidths; rfl

@[simp]
theorem length_rowWidths : H.rowWidths.length = H.rows.length := by simp [rowWidths_def]

theorem getElem_rowWidths_add_one {j : ℕ} (hj : j < H.rowWidths.length) :
    H.rowWidths[j] + 1 = (H.slice ⟨j, by simpa using hj⟩).card := by
  have hpos := H.card_slice_pos ⟨j, by simpa using hj⟩
  simp only [rowWidths_def, List.getElem_ofFn]; omega

private lemma card_fin_antitone_gt {n : ℕ} (g : Fin n → ℕ) (hg : Antitone g) (i j : ℕ) :
    j < (Finset.univ.filter fun k : Fin n ↦ i < g k).card ↔
      ∃ hj : j < n, i < g ⟨j, hj⟩ := by
  set S := Finset.univ.filter fun k : Fin n ↦ i < g k
  refine ⟨fun hj_lt ↦ ?_, fun ⟨hj_n, hi_lt⟩ ↦ ?_⟩
  · have hj_n : j < n :=
      lt_of_lt_of_le hj_lt ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))
    refine ⟨hj_n, ?_⟩; by_contra hnot
    have hsub : S ⊆ Finset.Iio ⟨j, hj_n⟩ := fun k hk ↦ Finset.mem_Iio.2 <|
      lt_of_not_ge fun hge ↦ hnot (lt_of_lt_of_le (Finset.mem_filter.1 hk).2 (hg hge))
    have hle : S.card ≤ j := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio ⟨j, hj_n⟩); omega
  · have hsub : Finset.Iic ⟨j, hj_n⟩ ⊆ S := fun k hk ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ k, lt_of_lt_of_le hi_lt (hg (Finset.mem_Iic.1 hk))⟩
    have hge : j + 1 ≤ S.card :=
      (Fin.card_Iic ⟨j, hj_n⟩).symm.trans_le (Finset.card_le_card hsub); omega

/-- Membership in `rowLowerSet Ξ` along `H`. -/
theorem mem_rowLowerSet_iff {α : Fin 2 →₀ ℕ} :
    α ∈ rowLowerSet Ξ ↔ ∃ hj : α 1 < H.rows.length, α 0 < (H.slice ⟨α 1, hj⟩).card := by
  rw [mem_rowLowerSet]
  have hbij : ((yCoords Ξ).filter fun y ↦ α 0 < (rowSlice Ξ y).card).card =
      (Finset.univ.filter fun k : Fin H.rows.length ↦ α 0 < (H.slice k).card).card := by
    symm
    refine Finset.card_bij (fun k _ ↦ H.rows[k.1])
      (fun k hk ↦ Finset.mem_filter.2
        ⟨(H.mem_rows_iff _).1 (List.getElem_mem k.2), (Finset.mem_filter.1 hk).2⟩)
      (fun k₁ _ k₂ _ heq ↦ Fin.ext ((H.rows_nodup.getElem_inj_iff).1 heq))
      (fun y hy ↦ ?_)
    obtain ⟨k, hk_lt, rfl⟩ :=
      List.mem_iff_getElem.1 ((H.mem_rows_iff y).2 (Finset.mem_filter.1 hy).1)
    exact ⟨⟨k, hk_lt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hy).2⟩, rfl⟩
  rw [hbij]
  exact card_fin_antitone_gt (fun k ↦ (H.slice k).card) H.antitone_card (α 0) (α 1)

/-- For every `HorizontalIndexing H` of `Ξ`, `lowerSetOfRowWidths H.rowWidths = rowLowerSet Ξ`. -/
theorem lowerSetOfRowWidths_eq : lowerSetOfRowWidths H.rowWidths = rowLowerSet Ξ := by
  ext α; rw [mem_lowerSetOfRowWidths, H.mem_rowLowerSet_iff]
  refine ⟨fun ⟨hj, h0⟩ ↦ ?_, fun ⟨hj, h0⟩ ↦ ?_⟩
  · have hadd := H.getElem_rowWidths_add_one hj; exact ⟨by simpa using hj, by omega⟩
  · have hj' : α 1 < H.rowWidths.length := by simpa using hj
    have hadd := H.getElem_rowWidths_add_one hj'; exact ⟨hj', by omega⟩

end HorizontalIndexing

namespace VerticalIndexing
variable {Ξ : Finset (Fin 2 → F)} (V : VerticalIndexing Ξ)

/-- Vertical ordinate set $V_i(\Xi)$ on the $i$-th vertical line of `V`. -/
noncomputable def slice (i : Fin V.cols.length) : Finset F := colSlice Ξ V.cols[i.1]

/-- Definitional formula for `VerticalIndexing.slice`. -/
theorem slice_def (i : Fin V.cols.length) : V.slice i = colSlice Ξ V.cols[i.1] := by
  unfold slice; rfl

@[simp, grind =]
theorem mem_slice_iff {i : Fin V.cols.length} {y : F} :
    y ∈ V.slice i ↔ ![V.cols[i.1], y] ∈ Ξ := by
  rw [slice_def, mem_colSlice]

theorem cols_toFinset [DecidableEq F] : V.cols.toFinset = xCoords Ξ := by
  ext x; rw [List.mem_toFinset, V.mem_cols_iff]

theorem colPoints_toFinset [DecidableEq F] (i : Fin V.cols.length) :
    (V.colPoints i).toFinset = V.slice i := by
  ext y; rw [List.mem_toFinset, V.mem_colPoints_iff, slice_def]

@[simp]
theorem length_cols : V.cols.length = (xCoords Ξ).card := by
  classical rw [← V.cols_toFinset, List.toFinset_card_of_nodup V.cols_nodup]

@[simp]
theorem length_colPoints (i : Fin V.cols.length) :
    (V.colPoints i).length = (V.slice i).card := by
  classical rw [← V.colPoints_toFinset i, List.toFinset_card_of_nodup (V.colPoints_nodup i)]

theorem card_slice_pos (i : Fin V.cols.length) : 0 < (V.slice i).card :=
  card_colSlice_pos_iff.2 ((V.mem_cols_iff _).1 (List.getElem_mem i.2))

/-- Tuple $(n_0, \ldots, n_\lambda)$ of maximum ordinate indices along `V`. -/
noncomputable def colHeights : List ℕ :=
  List.ofFn fun i : Fin V.cols.length ↦ (V.slice i).card - 1

/-- Definitional formula for `VerticalIndexing.colHeights`. -/
theorem colHeights_def :
    V.colHeights = List.ofFn fun i : Fin V.cols.length ↦ (V.slice i).card - 1 := by
  unfold colHeights; rfl

@[simp]
theorem length_colHeights : V.colHeights.length = V.cols.length := by simp [colHeights_def]

theorem getElem_colHeights_add_one {i : ℕ} (hi : i < V.colHeights.length) :
    V.colHeights[i] + 1 = (V.slice ⟨i, by simpa using hi⟩).card := by
  have hpos := V.card_slice_pos ⟨i, by simpa using hi⟩
  simp only [colHeights_def, List.getElem_ofFn]; omega

/-- Membership in `colLowerSet Ξ` along `V`. -/
theorem mem_colLowerSet_iff {α : Fin 2 →₀ ℕ} :
    α ∈ colLowerSet Ξ ↔ ∃ hi : α 0 < V.cols.length, α 1 < (V.slice ⟨α 0, hi⟩).card := by
  have hmem := V.toHorizontal.mem_rowLowerSet_iff (α := swapExpEmb α)
  rw [rowLowerSet_map_swapPointEmb, Finset.mem_map' swapExpEmb, swapExpEmb_one,
    swapExpEmb_zero] at hmem
  exact hmem.trans ⟨fun ⟨hj, h0⟩ ↦ ⟨hj, by
      simpa only [HorizontalIndexing.slice_def, rowSlice_map_swapPointEmb, slice_def,
        VerticalIndexing.toHorizontal] using h0⟩,
    fun ⟨hi, h1⟩ ↦ ⟨hi, by
      simpa only [HorizontalIndexing.slice_def, rowSlice_map_swapPointEmb, slice_def,
        VerticalIndexing.toHorizontal] using h1⟩⟩

/-- For every `VerticalIndexing V` of `Ξ`, `lowerSetOfColHeights V.colHeights = colLowerSet Ξ`. -/
theorem lowerSetOfColHeights_eq : lowerSetOfColHeights V.colHeights = colLowerSet Ξ := by
  have hcol : V.colHeights = V.toHorizontal.rowWidths := by
    simp only [colHeights_def, HorizontalIndexing.rowWidths_def, HorizontalIndexing.slice_def,
      rowSlice_map_swapPointEmb, slice_def, VerticalIndexing.toHorizontal]
  rw [hcol, lowerSetOfColHeights_eq_map_swapExpEmb, V.toHorizontal.lowerSetOfRowWidths_eq,
    rowLowerSet_map_swapPointEmb]; ext α; simp

end VerticalIndexing
end Slices

end Papers.arxiv_1001_1186
