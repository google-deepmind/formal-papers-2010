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

public import Papers.arxiv_1001_1186.CartesianSets

/-!
# Maximal Cartesian Subsets and Non-Uniqueness

Formalizes the maximal Cartesian subset theory and examples from Section 4 (`\label{general}`,
lines 782–825) of Xiaoying Wang, Shugong Zhang, and Tian Dong, *"A Bivariate Preprocessing
Paradigm for Buchberger-Möller Algorithm"* (`arXiv:1001.1186v1`), under standard Lean axioms
inside `namespace Papers.«arxiv-1001.1186»`:

1. **Existence of nonempty Cartesian subsets (`\label{lowersub}`) & slice dominance**:
   `exists_nonempty_cartesian_subset`, `IsCartesian.rowSlice_subset_of_card_le`,
   `IsCartesian.rowSlice_subset_or_subset`, `IsCartesian.colSlice_subset_of_card_le`, and
   `IsCartesian.colSlice_subset_or_subset`.
2. **Maximal Cartesian subsets & maximal/widest row subsets**: `IsMaximalCartesianSubset`,
   `isMaximalCartesianSubset_iff_maximal`, `exists_isMaximalCartesianSubset_extending`,
   `exists_isMaximalCartesianSubset`, `rowPointSet`, `IsMaximalRowSubset`,
   `IsWidestRowSubset`, `exists_isWidestRowSubset`, and the discrepancy witness
   `properSubset_maximalCartesian_discrepancy_rat`.
3. **Non-uniqueness of maximal Cartesian subsets (`\label{eg111}`)**:
   `eg111AmbientPoints` together with the three pairwise distinct maximal Cartesian subsets
   `eg111MaxSub1` (`7` points), `eg111MaxSub2` (`7` points), and `eg111MaxSub3` (`4` points) over
   `ℚ²`.

## Source correspondence

Corresponds to `WZD2009.tex` (`arXiv:1001.1186v1`):
* `\label{lowersub}` (lines 782–790): `exists_nonempty_cartesian_subset`.
* Section 4 definitions (lines 793–799): `IsMaximalCartesianSubset`, `rowPointSet`,
  `IsMaximalRowSubset`, `IsWidestRowSubset`.
* `\label{eg111}` (lines 805–825): `eg111AmbientPoints`, `eg111MaxSub1`, `eg111MaxSub2`,
  `eg111MaxSub3`, `isMaximalCartesianSubset_eg111MaxSub1`,
  `isMaximalCartesianSubset_eg111MaxSub2`, `isMaximalCartesianSubset_eg111MaxSub3`.

## Formalization Notes

* **Section 4, Definition 3 (`WZD2009.tex`, line 795,
  `arXiv:1001.1186v1`)**: The prose states that $\Xi'$ is a maximal Cartesian subset of $\Xi$ if
  every Cartesian *proper* subset $\Xi'' \subsetneq \Xi$ containing $\Xi'$ satisfies
  $\Xi'' = \Xi'$. When $\Xi$ itself is Cartesian (for example
  $\Xi = \{(0, 0), (1, 0)\} \subset \mathbb{Q}^2$ and $\Xi' = \{(0, 0)\}$, witnessed by
  `properSubset_maximalCartesian_discrepancy_rat`), quantifying only over proper subsets
  $\Xi'' \subsetneq \Xi$ allows proper subsets of $\Xi$ to satisfy the clause vacuously, whereas
  Algorithm MCS (`MCS3`, line 890) returns $\Xi$ itself. `IsMaximalCartesianSubset` quantifies
  over all Cartesian subsets $\Xi'' \subseteq \Xi$.
-/

public section

namespace Papers.arxiv_1001_1186

open MvPolynomial

private lemma ext_point_fin_two {F : Type*} {p q : Fin 2 → F} :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ funext fun k ↦ by fin_cases k <;> assumption⟩

private lemma eta_point_fin_two {F : Type*} (p : Fin 2 → F) : ![p 0, p 1] = p :=
  ext_point_fin_two.2 ⟨rfl, rfl⟩

/-! ### 1. Existence of nonempty Cartesian subsets (`\label{lowersub}`) & slice dominance -/

section SliceDominance

/-- Every nonempty finite point set `Ξ : Finset (Fin 2 → F)` contains at least one nonempty
Cartesian subset. -/
theorem exists_nonempty_cartesian_subset {F : Type*} {Ξ : Finset (Fin 2 → F)}
    (hΞ : Ξ.Nonempty) :
    ∃ Ξ' ⊆ Ξ, Ξ'.Nonempty ∧ IsCartesian Ξ' :=
  let ⟨ξ, hξ⟩ := hΞ
  ⟨{ξ}, Finset.singleton_subset_iff.2 hξ, Finset.singleton_nonempty ξ, isCartesian_singleton ξ⟩

/-- In any Cartesian point set `Ξ`, horizontal slices ordered by cardinality are nested. -/
theorem IsCartesian.rowSlice_subset_of_card_le {F : Type*} {Ξ : Finset (Fin 2 → F)}
    (h : IsCartesian Ξ) {y₁ y₂ : F} (hle : (rowSlice Ξ y₁).card ≤ (rowSlice Ξ y₂).card) :
    rowSlice Ξ y₁ ⊆ rowSlice Ξ y₂ := by
  have : Nonempty F := ⟨y₁⟩
  exact (isCartesian_iff_slice_card_le_subset.1 h).1 y₁ y₂ hle

/-- In any Cartesian point set `Ξ`, any two horizontal slices are comparable under `⊆`. -/
theorem IsCartesian.rowSlice_subset_or_subset {F : Type*} {Ξ : Finset (Fin 2 → F)}
    (h : IsCartesian Ξ) (y₁ y₂ : F) :
    rowSlice Ξ y₁ ⊆ rowSlice Ξ y₂ ∨ rowSlice Ξ y₂ ⊆ rowSlice Ξ y₁ :=
  (le_total (rowSlice Ξ y₁).card (rowSlice Ξ y₂).card).imp
    h.rowSlice_subset_of_card_le h.rowSlice_subset_of_card_le

/-- In any Cartesian point set `Ξ`, vertical slices ordered by cardinality are nested. -/
theorem IsCartesian.colSlice_subset_of_card_le {F : Type*} {Ξ : Finset (Fin 2 → F)}
    (h : IsCartesian Ξ) {x₁ x₂ : F} (hle : (colSlice Ξ x₁).card ≤ (colSlice Ξ x₂).card) :
    colSlice Ξ x₁ ⊆ colSlice Ξ x₂ := by
  have : Nonempty F := ⟨x₁⟩
  exact (isCartesian_iff_slice_card_le_subset.1 h).2 x₁ x₂ hle

/-- In any Cartesian point set `Ξ`, any two vertical slices are comparable under `⊆`. -/
theorem IsCartesian.colSlice_subset_or_subset {F : Type*} {Ξ : Finset (Fin 2 → F)}
    (h : IsCartesian Ξ) (x₁ x₂ : F) :
    colSlice Ξ x₁ ⊆ colSlice Ξ x₂ ∨ colSlice Ξ x₂ ⊆ colSlice Ξ x₁ :=
  (le_total (colSlice Ξ x₁).card (colSlice Ξ x₂).card).imp
    h.colSlice_subset_of_card_le h.colSlice_subset_of_card_le

end SliceDominance

/-! ### 2. Maximal Cartesian subsets, row subsets, and discrepancy witness -/

section MaximalDefs

/-- `Ξ'` is a maximal Cartesian subset of `Ξ` if `Ξ' ⊆ Ξ`, `Ξ'` is Cartesian, and no strictly
larger Cartesian subset `Ξ'' ⊆ Ξ` contains `Ξ'`. -/
def IsMaximalCartesianSubset {F : Type*} (Ξ Ξ' : Finset (Fin 2 → F)) : Prop :=
  Ξ' ⊆ Ξ ∧ IsCartesian Ξ' ∧ ∀ Ξ'', Ξ'' ⊆ Ξ → IsCartesian Ξ'' → Ξ' ⊆ Ξ'' → Ξ'' = Ξ'

/-- Definitional characterization of `IsMaximalCartesianSubset`. -/
theorem isMaximalCartesianSubset_def {F : Type*} (Ξ Ξ' : Finset (Fin 2 → F)) :
    IsMaximalCartesianSubset Ξ Ξ' ↔
      Ξ' ⊆ Ξ ∧ IsCartesian Ξ' ∧ ∀ Ξ'', Ξ'' ⊆ Ξ → IsCartesian Ξ'' → Ξ' ⊆ Ξ'' → Ξ'' = Ξ' :=
  Iff.rfl

@[simp, grind =]
theorem isMaximalCartesianSubset_iff_maximal {F : Type*} {Ξ Ξ' : Finset (Fin 2 → F)} :
    IsMaximalCartesianSubset Ξ Ξ' ↔ Maximal (fun S ↦ S ⊆ Ξ ∧ IsCartesian S) Ξ' := by
  rw [isMaximalCartesianSubset_def, Maximal]
  exact ⟨fun ⟨hsub, hcart, hmax⟩ ↦
      ⟨⟨hsub, hcart⟩, fun Ξ'' ⟨hsub'', hcart''⟩ hle ↦ (hmax Ξ'' hsub'' hcart'' hle).subset⟩,
    fun ⟨⟨hsub, hcart⟩, hmax⟩ ↦
      ⟨hsub, hcart, fun Ξ'' hsub'' hcart'' hle ↦
        Finset.Subset.antisymm (hmax ⟨hsub'', hcart''⟩ hle) hle⟩⟩

/-- Every maximal Cartesian subset of `Ξ` is a subset of `Ξ`. -/
theorem IsMaximalCartesianSubset.subset {F : Type*} {Ξ Ξ' : Finset (Fin 2 → F)}
    (h : IsMaximalCartesianSubset Ξ Ξ') : Ξ' ⊆ Ξ :=
  ((isMaximalCartesianSubset_def _ _).1 h).1

/-- Every maximal Cartesian subset of `Ξ` is Cartesian. -/
theorem IsMaximalCartesianSubset.isCartesian {F : Type*} {Ξ Ξ' : Finset (Fin 2 → F)}
    (h : IsMaximalCartesianSubset Ξ Ξ') : IsCartesian Ξ' :=
  ((isMaximalCartesianSubset_def _ _).1 h).2.1

/-- Maximality elimination rule for `IsMaximalCartesianSubset`. -/
theorem IsMaximalCartesianSubset.eq_of_subset {F : Type*} {Ξ Ξ' Ξ'' : Finset (Fin 2 → F)}
    (h : IsMaximalCartesianSubset Ξ Ξ') (hsub : Ξ'' ⊆ Ξ) (hcart : IsCartesian Ξ'')
    (hle : Ξ' ⊆ Ξ'') : Ξ'' = Ξ' :=
  ((isMaximalCartesianSubset_def _ _).1 h).2.2 Ξ'' hsub hcart hle

/-- Every maximal Cartesian subset of a nonempty point set `Ξ` is nonempty. -/
theorem IsMaximalCartesianSubset.nonempty {F : Type*} {Ξ Ξ' : Finset (Fin 2 → F)}
    (h : IsMaximalCartesianSubset Ξ Ξ') (hΞ : Ξ.Nonempty) : Ξ'.Nonempty := by
  by_contra hnot
  have hemp : Ξ' = ∅ := Finset.not_nonempty_iff_eq_empty.1 hnot
  obtain ⟨ξ, hξ⟩ := hΞ
  have heq : ({ξ} : Finset (Fin 2 → F)) = Ξ' :=
    h.eq_of_subset (Finset.singleton_subset_iff.2 hξ) (isCartesian_singleton ξ)
      (hemp ▸ Finset.empty_subset _)
  exact (Finset.singleton_nonempty ξ).ne_empty (heq.trans hemp)

/-- Every Cartesian subset `Ξ₀ ⊆ Ξ` extends to a maximal Cartesian subset `Ξ'` of `Ξ`. -/
theorem exists_isMaximalCartesianSubset_extending {F : Type*} {Ξ Ξ₀ : Finset (Fin 2 → F)}
    (hsub : Ξ₀ ⊆ Ξ) (hcart : IsCartesian Ξ₀) :
    ∃ Ξ', Ξ₀ ⊆ Ξ' ∧ IsMaximalCartesianSubset Ξ Ξ' := by
  classical
  let cands := Ξ.powerset.filter fun S ↦ Ξ₀ ⊆ S ∧ IsCartesian S
  obtain ⟨Ξ', hΞ'_mem, hΞ'_max⟩ := Finset.exists_max_image cands Finset.card
    ⟨Ξ₀, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, le_rfl, hcart⟩⟩
  obtain ⟨hΞ'_pow, hΞ₀_sub, hΞ'_cart⟩ := Finset.mem_filter.1 hΞ'_mem
  refine ⟨Ξ', hΞ₀_sub, (isMaximalCartesianSubset_def _ _).2
    ⟨Finset.mem_powerset.1 hΞ'_pow, hΞ'_cart, fun Ξ'' hsub'' hcart'' hle ↦ ?_⟩⟩
  exact (Finset.eq_of_subset_of_card_le hle
    (hΞ'_max Ξ'' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub'', hΞ₀_sub.trans hle,
      hcart''⟩))).symm

/-- Every finite point set `Ξ : Finset (Fin 2 → F)` over a nonempty type `F` admits a maximal
Cartesian subset. -/
theorem exists_isMaximalCartesianSubset {F : Type*} [Nonempty F] (Ξ : Finset (Fin 2 → F)) :
    ∃ Ξ', IsMaximalCartesianSubset Ξ Ξ' :=
  let ⟨Ξ', _, hmax⟩ :=
    exists_isMaximalCartesianSubset_extending (Finset.empty_subset Ξ) isCartesian_empty
  ⟨Ξ', hmax⟩

/-- Subset of points `{p ∈ Ξ : p 1 = y₀}` lying on the horizontal line $y = y_0$. -/
noncomputable def rowPointSet {F : Type*} (Ξ : Finset (Fin 2 → F)) (y₀ : F) :
    Finset (Fin 2 → F) := by
  classical exact Ξ.filter fun p ↦ p 1 = y₀

/-- Explicit `Finset.filter` formula for `rowPointSet`. -/
theorem rowPointSet_def {F : Type*} [DecidableEq F] (Ξ : Finset (Fin 2 → F)) (y₀ : F) :
    rowPointSet Ξ y₀ = Ξ.filter fun p ↦ p 1 = y₀ := by
  unfold rowPointSet; convert rfl

@[simp, grind =]
theorem mem_rowPointSet {F : Type*} {Ξ : Finset (Fin 2 → F)} {y₀ : F} {p : Fin 2 → F} :
    p ∈ rowPointSet Ξ y₀ ↔ p ∈ Ξ ∧ p 1 = y₀ := by
  classical rw [rowPointSet_def, Finset.mem_filter]

@[simp]
theorem rowPointSet_empty {F : Type*} (y₀ : F) :
    rowPointSet (∅ : Finset (Fin 2 → F)) y₀ = ∅ := by
  ext p; simp

/-- `rowPointSet Ξ y₀` is always a subset of `Ξ`. -/
theorem rowPointSet_subset {F : Type*} (Ξ : Finset (Fin 2 → F)) (y₀ : F) :
    rowPointSet Ξ y₀ ⊆ Ξ :=
  fun _ hp ↦ (mem_rowPointSet.1 hp).1

@[simp]
theorem rowPointSet_nonempty_iff {F : Type*} {Ξ : Finset (Fin 2 → F)} {y₀ : F} :
    (rowPointSet Ξ y₀).Nonempty ↔ y₀ ∈ yCoords Ξ := by
  simp [Finset.Nonempty, mem_rowPointSet, mem_yCoords]

/-- The cardinality of `rowPointSet Ξ y₀` equals `(rowSlice Ξ y₀).card`. -/
@[simp]
theorem card_rowPointSet_eq_card_rowSlice {F : Type*} (Ξ : Finset (Fin 2 → F)) (y₀ : F) :
    (rowPointSet Ξ y₀).card = (rowSlice Ξ y₀).card := by
  classical
  have himg : rowSlice Ξ y₀ = (rowPointSet Ξ y₀).image (· 0) := by
    ext x; simp only [mem_rowSlice, Finset.mem_image, mem_rowPointSet]
    exact ⟨fun hx ↦ ⟨![x, y₀], ⟨hx, rfl⟩, rfl⟩,
      fun ⟨p, ⟨hp, hy⟩, hx⟩ ↦ hx ▸ hy ▸ eta_point_fin_two p ▸ hp⟩
  rw [himg, Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h0 ↦
    ext_point_fin_two.2 ⟨h0, (mem_rowPointSet.1 hp₁).2.trans (mem_rowPointSet.1 hp₂).2.symm⟩]

/-- `A` is a maximal row subset of `Ξ` if `A` is nonempty and equals the intersection of `Ξ` with
some horizontal line $y = y_0$. -/
def IsMaximalRowSubset {F : Type*} (Ξ A : Finset (Fin 2 → F)) : Prop :=
  A.Nonempty ∧ ∃ y₀ : F, A = rowPointSet Ξ y₀

/-- Definitional characterization of `IsMaximalRowSubset`. -/
theorem isMaximalRowSubset_def {F : Type*} (Ξ A : Finset (Fin 2 → F)) :
    IsMaximalRowSubset Ξ A ↔ A.Nonempty ∧ ∃ y₀ : F, A = rowPointSet Ξ y₀ :=
  Iff.rfl

/-- Every maximal row subset is nonempty. -/
theorem IsMaximalRowSubset.nonempty {F : Type*} {Ξ A : Finset (Fin 2 → F)}
    (h : IsMaximalRowSubset Ξ A) : A.Nonempty :=
  ((isMaximalRowSubset_def _ _).1 h).1

/-- Every maximal row subset of `Ξ` is a subset of `Ξ`. -/
theorem IsMaximalRowSubset.subset {F : Type*} {Ξ A : Finset (Fin 2 → F)}
    (h : IsMaximalRowSubset Ξ A) : A ⊆ Ξ := by
  obtain ⟨_, y₀, rfl⟩ := (isMaximalRowSubset_def _ _).1 h
  exact rowPointSet_subset Ξ y₀

@[simp]
theorem isMaximalRowSubset_rowPointSet_iff {F : Type*} {Ξ : Finset (Fin 2 → F)} {y₀ : F} :
    IsMaximalRowSubset Ξ (rowPointSet Ξ y₀) ↔ y₀ ∈ yCoords Ξ := by
  rw [isMaximalRowSubset_def]
  exact ⟨fun h ↦ rowPointSet_nonempty_iff.1 h.1,
    fun hy₀ ↦ ⟨rowPointSet_nonempty_iff.2 hy₀, y₀, rfl⟩⟩

/-- Every maximal row subset of `Ξ` is a Cartesian point set. -/
theorem IsMaximalRowSubset.isCartesian {F : Type*} {Ξ A : Finset (Fin 2 → F)}
    (h : IsMaximalRowSubset Ξ A) : IsCartesian A := by
  classical
  obtain ⟨⟨p₀, _⟩, y₀, rfl⟩ := (isMaximalRowSubset_def _ _).1 h
  let l := (rowSlice Ξ y₀).toList
  let L : Finset (Fin 2 →₀ ℕ) := (Finset.range l.length).image fun i ↦ bivarExp i 0
  let x : ℕ → F := fun i ↦ if hi : i < l.length then l[i] else p₀ 0
  refine (isCartesian_def _).2 ⟨L, (isCartesianWith_def _ _).2
    ⟨?_, x, fun _ ↦ y₀, ?_, ?_, fun p ↦ ?_⟩⟩
  · intro α β hβα hα
    rw [Finset.mem_coe, Finset.mem_image] at hα ⊢
    rcases hα with ⟨i, hi_r, rfl⟩
    rw [← bivarExp_eta β] at hβα ⊢
    obtain ⟨hle0, hle1⟩ := bivarExp_le_bivarExp.1 hβα
    exact ⟨β 0, Finset.mem_range.2 (lt_of_le_of_lt hle0 (Finset.mem_range.1 hi_r)),
      by simp [Nat.eq_zero_of_le_zero hle1]⟩
  · rintro i₁ ⟨α₁, hα₁, rfl⟩ i₂ ⟨α₂, hα₂, rfl⟩ heq
    rcases Finset.mem_image.1 hα₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.1 hα₂ with ⟨k₂, hk₂, rfl⟩
    have h1 : k₁ < l.length := Finset.mem_range.1 hk₁
    have h2 : k₂ < l.length := Finset.mem_range.1 hk₂
    simp only [bivarExp_zero, x, h1, h2, ↓reduceDIte] at heq ⊢
    exact ((Finset.nodup_toList _).getElem_inj_iff).1 heq
  · rintro j₁ ⟨α₁, hα₁, rfl⟩ j₂ ⟨α₂, hα₂, rfl⟩ _
    rcases Finset.mem_image.1 hα₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.1 hα₂ with ⟨_, _, rfl⟩
    simp
  · rw [mem_rowPointSet]
    refine ⟨fun ⟨hp, hy⟩ ↦ ?_, ?_⟩
    · have hx_mem : p 0 ∈ l :=
        Finset.mem_toList.2 (mem_rowSlice.2 (hy ▸ eta_point_fin_two p ▸ hp))
      obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.1 hx_mem
      exact ⟨bivarExp i 0, Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi_lt, rfl⟩,
        ext_point_fin_two.2 ⟨by simp [x, hi_lt, hi_eq], hy⟩⟩
    · rintro ⟨α, hα, rfl⟩
      rcases Finset.mem_image.1 hα with ⟨i, hi_r, rfl⟩
      have hi_lt : i < l.length := Finset.mem_range.1 hi_r
      have hx_in : l[i] ∈ rowSlice Ξ y₀ := Finset.mem_toList.1 (List.getElem_mem hi_lt)
      simpa [x, hi_lt] using mem_rowSlice.1 hx_in

/-- `A` is a widest row subset of `Ξ` if `A` is a maximal row subset of `Ξ` of maximum
cardinality among all maximal row subsets of `Ξ`. -/
def IsWidestRowSubset {F : Type*} (Ξ A : Finset (Fin 2 → F)) : Prop :=
  IsMaximalRowSubset Ξ A ∧ ∀ B, IsMaximalRowSubset Ξ B → B.card ≤ A.card

/-- Definitional characterization of `IsWidestRowSubset`. -/
theorem isWidestRowSubset_def {F : Type*} (Ξ A : Finset (Fin 2 → F)) :
    IsWidestRowSubset Ξ A ↔
      IsMaximalRowSubset Ξ A ∧ ∀ B, IsMaximalRowSubset Ξ B → B.card ≤ A.card :=
  Iff.rfl

/-- Every widest row subset is a maximal row subset. -/
theorem IsWidestRowSubset.isMaximalRowSubset {F : Type*} {Ξ A : Finset (Fin 2 → F)}
    (h : IsWidestRowSubset Ξ A) : IsMaximalRowSubset Ξ A :=
  ((isWidestRowSubset_def _ _).1 h).1

@[simp, grind =]
theorem isWidestRowSubset_rowPointSet_iff {F : Type*} {Ξ : Finset (Fin 2 → F)} {y₀ : F} :
    IsWidestRowSubset Ξ (rowPointSet Ξ y₀) ↔
      y₀ ∈ yCoords Ξ ∧ ∀ y ∈ yCoords Ξ, (rowSlice Ξ y).card ≤ (rowSlice Ξ y₀).card := by
  rw [isWidestRowSubset_def, isMaximalRowSubset_rowPointSet_iff]
  refine ⟨fun ⟨hy₀, hmax⟩ ↦ ⟨hy₀, fun y hy ↦ ?_⟩, fun ⟨hy₀, hmax⟩ ↦ ⟨hy₀, fun B hB ↦ ?_⟩⟩
  · simpa only [card_rowPointSet_eq_card_rowSlice] using
      hmax (rowPointSet Ξ y) (isMaximalRowSubset_rowPointSet_iff.2 hy)
  · obtain ⟨hB_ne, y, rfl⟩ := (isMaximalRowSubset_def _ _).1 hB
    simpa only [card_rowPointSet_eq_card_rowSlice] using hmax y (rowPointSet_nonempty_iff.1 hB_ne)

/-- Every nonempty finite bivariate point set `Ξ` admits a widest row subset. -/
theorem exists_isWidestRowSubset {F : Type*} {Ξ : Finset (Fin 2 → F)} (hΞ : Ξ.Nonempty) :
    ∃ A, IsWidestRowSubset Ξ A := by
  obtain ⟨p, hp⟩ := hΞ
  obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_max_image (yCoords Ξ)
    (fun y ↦ (rowSlice Ξ y).card) ⟨p 1, mem_yCoords.2 ⟨p, hp, rfl⟩⟩
  exact ⟨rowPointSet Ξ y₀, isWidestRowSubset_rowPointSet_iff.2 ⟨hy₀, hmax⟩⟩

/-- Discrepancy witness over `ℚ²`: for the Cartesian point set `Ξ = {(0, 0), (1, 0)}` and proper
subset `Ξ' = {(0, 0)}`, every Cartesian *proper* subset `Ξ'' ⊂ Ξ` containing `Ξ'` equals `Ξ'`, yet
`Ξ'` is not a maximal Cartesian subset of `Ξ` because `Ξ` itself is Cartesian. -/
theorem properSubset_maximalCartesian_discrepancy_rat :
    let Ξ : Finset (Fin 2 → ℚ) := {![0, 0], ![1, 0]}
    let Ξ' : Finset (Fin 2 → ℚ) := {![0, 0]}
    IsCartesian Ξ ∧ Ξ' ⊂ Ξ ∧ ¬ IsMaximalCartesianSubset Ξ Ξ' ∧
      (∀ Ξ'', Ξ'' ⊂ Ξ → IsCartesian Ξ'' → Ξ' ⊆ Ξ'' → Ξ'' = Ξ') := by
  intro Ξ Ξ'
  have hrow : IsMaximalRowSubset Ξ Ξ :=
    (isMaximalRowSubset_def _ _).2 ⟨⟨![0, 0], by simp [Ξ]⟩, 0, by
      ext p
      simp only [Ξ, Finset.mem_insert, Finset.mem_singleton, mem_rowPointSet, Fin.isValue,
        iff_self_and]
      rintro (rfl | rfl) <;> rfl⟩
  have hcart_Ξ : IsCartesian Ξ := hrow.isCartesian
  have hssub : Ξ' ⊂ Ξ := Finset.ssubset_iff_of_subset (by simp [Ξ, Ξ']) |>.2
    ⟨![1, 0], by simp [Ξ], by simp [Ξ']⟩
  have hnot_max : ¬ IsMaximalCartesianSubset Ξ Ξ' := fun hmax ↦
    hssub.ne (hmax.eq_of_subset Finset.Subset.rfl hcart_Ξ hssub.subset).symm
  refine ⟨hcart_Ξ, hssub, hnot_max, fun Ξ'' hssub'' _ hle ↦ ?_⟩
  refine Finset.Subset.antisymm (fun p hp ↦ ?_) hle
  rcases Finset.mem_insert.1 (hssub''.subset hp) with rfl | hp1
  · exact Finset.mem_singleton_self _
  · exfalso
    have h10 : (![1, 0] : Fin 2 → ℚ) ∈ Ξ'' := Finset.mem_singleton.1 hp1 ▸ hp
    have h00 : (![0, 0] : Fin 2 → ℚ) ∈ Ξ'' := hle (Finset.mem_singleton_self _)
    exact hssub''.not_subset fun q hq ↦ by
      rcases Finset.mem_insert.1 hq with rfl | hq1
      · exact h00
      · exact Finset.mem_singleton.1 hq1 ▸ h10

end MaximalDefs

/-! ### 3. Non-uniqueness of maximal Cartesian subsets (`\label{eg111}`) -/

section ExampleEg111

/-- Ambient 9-point configuration in `ℚ²` for the maximal Cartesian subset non-uniqueness
example: `{(0,0), (0,2), (0,3), (1,1), (5/2,0), (5/2,1), (5/2,2), (4,0), (4,2)}`. -/
def eg111AmbientPoints : Finset (Fin 2 → ℚ) :=
  {![0, 0], ![0, 2], ![0, 3], ![1, 1], ![5 / 2, 0], ![5 / 2, 1], ![5 / 2, 2], ![4, 0], ![4, 2]}

/-- Definitional formula for `eg111AmbientPoints`. -/
theorem eg111AmbientPoints_def :
    eg111AmbientPoints =
      {![0, 0], ![0, 2], ![0, 3], ![1, 1], ![5 / 2, 0], ![5 / 2, 1], ![5 / 2, 2], ![4, 0],
        ![4, 2]} := by
  unfold eg111AmbientPoints; rfl

/-- First maximal Cartesian subset $\Xi'_1$ of `eg111AmbientPoints` (7 points). -/
def eg111MaxSub1 : Finset (Fin 2 → ℚ) :=
  {![0, 0], ![0, 2], ![5 / 2, 0], ![5 / 2, 1], ![5 / 2, 2], ![4, 0], ![4, 2]}

/-- Definitional formula for `eg111MaxSub1`. -/
theorem eg111MaxSub1_def :
    eg111MaxSub1 =
      {![0, 0], ![0, 2], ![5 / 2, 0], ![5 / 2, 1], ![5 / 2, 2], ![4, 0], ![4, 2]} := by
  unfold eg111MaxSub1; rfl

/-- Second maximal Cartesian subset $\Xi'_2$ of `eg111AmbientPoints` (7 points). -/
def eg111MaxSub2 : Finset (Fin 2 → ℚ) :=
  {![0, 0], ![0, 2], ![0, 3], ![5 / 2, 0], ![5 / 2, 2], ![4, 0], ![4, 2]}

/-- Definitional formula for `eg111MaxSub2`. -/
theorem eg111MaxSub2_def :
    eg111MaxSub2 =
      {![0, 0], ![0, 2], ![0, 3], ![5 / 2, 0], ![5 / 2, 2], ![4, 0], ![4, 2]} := by
  unfold eg111MaxSub2; rfl

/-- Third maximal Cartesian subset $\Xi'_3$ of `eg111AmbientPoints` (4 points). -/
def eg111MaxSub3 : Finset (Fin 2 → ℚ) :=
  {![1, 1], ![5 / 2, 0], ![5 / 2, 1], ![5 / 2, 2]}

/-- Definitional formula for `eg111MaxSub3`. -/
theorem eg111MaxSub3_def :
    eg111MaxSub3 = {![1, 1], ![5 / 2, 0], ![5 / 2, 1], ![5 / 2, 2]} := by
  unfold eg111MaxSub3; rfl

/-- `eg111AmbientPoints` has cardinality `9`. -/
@[simp]
theorem card_eg111AmbientPoints : eg111AmbientPoints.card = 9 := by
  simp [eg111AmbientPoints_def]; norm_num

/-- `eg111MaxSub1` has cardinality `7`. -/
@[simp]
theorem card_eg111MaxSub1 : eg111MaxSub1.card = 7 := by
  simp [eg111MaxSub1_def]; norm_num

/-- `eg111MaxSub2` has cardinality `7`. -/
@[simp]
theorem card_eg111MaxSub2 : eg111MaxSub2.card = 7 := by
  simp [eg111MaxSub2_def]; norm_num

/-- `eg111MaxSub3` has cardinality `4`. -/
@[simp]
theorem card_eg111MaxSub3 : eg111MaxSub3.card = 4 := by
  simp [eg111MaxSub3_def]; norm_num

/-- `eg111MaxSub1` and `eg111MaxSub2` are distinct. -/
theorem eg111MaxSub1_ne_eg111MaxSub2 : eg111MaxSub1 ≠ eg111MaxSub2 := by
  intro h
  have hmem : (![0, 3] : Fin 2 → ℚ) ∈ eg111MaxSub1 := h ▸ by simp [eg111MaxSub2_def]
  simp [eg111MaxSub1_def] at hmem

/-- `eg111MaxSub1` and `eg111MaxSub3` are distinct. -/
theorem eg111MaxSub1_ne_eg111MaxSub3 : eg111MaxSub1 ≠ eg111MaxSub3 := by
  intro h; have hc := congrArg Finset.card h; simp at hc

/-- `eg111MaxSub2` and `eg111MaxSub3` are distinct. -/
theorem eg111MaxSub2_ne_eg111MaxSub3 : eg111MaxSub2 ≠ eg111MaxSub3 := by
  intro h; have hc := congrArg Finset.card h; simp at hc

private lemma isCartesian_of_param_widths {F : Type*} (Ξ : Finset (Fin 2 → F)) (ms : List ℕ)
    (hanti : Antitone ms.get) (xs ys : List F) (hx_nodup : xs.Nodup) (hy_nodup : ys.Nodup)
    (hlen_y : ms.length ≤ ys.length) (hlen_x : ∀ j : Fin ms.length, ms[j.1] < xs.length)
    (hmem : ∀ p : Fin 2 → F, p ∈ Ξ ↔ ∃ (j : Fin ms.length) (i : Fin (ms[j.1] + 1)),
      p = ![xs[i.1]'(Nat.lt_of_le_of_lt (Nat.lt_succ_iff.1 i.2) (hlen_x j)),
        ys[j.1]'(Nat.lt_of_lt_of_le j.2 hlen_y)]) (z : F) :
    IsCartesian Ξ := by
  let x : ℕ → F := fun i ↦ if hi : i < xs.length then xs[i] else z
  let y : ℕ → F := fun j ↦ if hj : j < ys.length then ys[j] else z
  refine (isCartesian_def _).2 ⟨lowerSetOfRowWidths ms, (isCartesianWith_def _ _).2
    ⟨isLowerSet_lowerSetOfRowWidths_iff.2 hanti, x, y, ?_, ?_, ?_⟩⟩
  · rintro i₁ ⟨α₁, hα₁, rfl⟩ i₂ ⟨α₂, hα₂, rfl⟩ heq
    obtain ⟨hj₁, h0₁⟩ := mem_lowerSetOfRowWidths.1 hα₁
    obtain ⟨hj₂, h0₂⟩ := mem_lowerSetOfRowWidths.1 hα₂
    have hx₁ : α₁ 0 < xs.length := Nat.lt_of_le_of_lt h0₁ (hlen_x ⟨α₁ 1, hj₁⟩)
    have hx₂ : α₂ 0 < xs.length := Nat.lt_of_le_of_lt h0₂ (hlen_x ⟨α₂ 1, hj₂⟩)
    simp only [x, hx₁, hx₂, ↓reduceDIte] at heq
    exact (hx_nodup.getElem_inj_iff).1 heq
  · rintro j₁ ⟨α₁, hα₁, rfl⟩ j₂ ⟨α₂, hα₂, rfl⟩ heq
    obtain ⟨hj₁, -⟩ := mem_lowerSetOfRowWidths.1 hα₁
    obtain ⟨hj₂, -⟩ := mem_lowerSetOfRowWidths.1 hα₂
    have hy₁ : α₁ 1 < ys.length := Nat.lt_of_lt_of_le hj₁ hlen_y
    have hy₂ : α₂ 1 < ys.length := Nat.lt_of_lt_of_le hj₂ hlen_y
    simp only [y, hy₁, hy₂, ↓reduceDIte] at heq
    exact (hy_nodup.getElem_inj_iff).1 heq
  · intro p; rw [hmem p]; refine ⟨?_, ?_⟩
    · rintro ⟨j, i, hp⟩
      have hi_le : i.1 ≤ ms[j.1] := Nat.lt_succ_iff.1 i.2
      have hx_lt : i.1 < xs.length := Nat.lt_of_le_of_lt hi_le (hlen_x j)
      have hy_lt : j.1 < ys.length := Nat.lt_of_lt_of_le j.2 hlen_y
      exact ⟨bivarExp i.1 j.1, mem_lowerSetOfRowWidths.2 ⟨by simp, by simp [hi_le]⟩,
        by simpa [x, y, hx_lt, hy_lt] using hp⟩
    · rintro ⟨α, hα, hp⟩
      obtain ⟨hj, hi_le⟩ := mem_lowerSetOfRowWidths.1 hα
      have hx_lt : α 0 < xs.length := Nat.lt_of_le_of_lt hi_le (hlen_x ⟨α 1, hj⟩)
      have hy_lt : α 1 < ys.length := Nat.lt_of_lt_of_le hj hlen_y
      exact ⟨⟨α 1, hj⟩, ⟨α 0, Nat.lt_succ_of_le hi_le⟩, by simpa [x, y, hx_lt, hy_lt] using hp⟩

private lemma not_incomparable_rowSlices {F : Type*} {Ξ : Finset (Fin 2 → F)} (h : IsCartesian Ξ)
    {y₁ y₂ x₁ x₂ : F} (h11 : ![x₁, y₁] ∈ Ξ) (h12 : ![x₁, y₂] ∉ Ξ)
    (h22 : ![x₂, y₂] ∈ Ξ) (h21 : ![x₂, y₁] ∉ Ξ) : False :=
  (h.rowSlice_subset_or_subset y₁ y₂).elim
    (fun hsub ↦ h12 (mem_rowSlice.1 (hsub (mem_rowSlice.2 h11))))
    (fun hsub ↦ h21 (mem_rowSlice.1 (hsub (mem_rowSlice.2 h22))))

private lemma not_incomparable_colSlices {F : Type*} {Ξ : Finset (Fin 2 → F)} (h : IsCartesian Ξ)
    {x₁ x₂ y₁ y₂ : F} (h11 : ![x₁, y₁] ∈ Ξ) (h12 : ![x₂, y₁] ∉ Ξ)
    (h22 : ![x₂, y₂] ∈ Ξ) (h21 : ![x₁, y₂] ∉ Ξ) : False :=
  (h.colSlice_subset_or_subset x₁ x₂).elim
    (fun hsub ↦ h12 (mem_colSlice.1 (hsub (mem_colSlice.2 h11))))
    (fun hsub ↦ h21 (mem_colSlice.1 (hsub (mem_colSlice.2 h22))))

private lemma mem_eg111AmbientPoints_iff {x y : ℚ} :
    (![x, y] : Fin 2 → ℚ) ∈ eg111AmbientPoints ↔
      (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 3) ∨ (x = 1 ∧ y = 1) ∨
      (x = 5 / 2 ∧ y = 0) ∨ (x = 5 / 2 ∧ y = 1) ∨ (x = 5 / 2 ∧ y = 2) ∨
      (x = 4 ∧ y = 0) ∨ (x = 4 ∧ y = 2) := by
  simp [eg111AmbientPoints_def]

private lemma not_mem_eg111_52_3 : (![5 / 2, 3] : Fin 2 → ℚ) ∉ eg111AmbientPoints := by
  norm_num [mem_eg111AmbientPoints_iff]

private lemma not_mem_eg111_0_1 : (![0, 1] : Fin 2 → ℚ) ∉ eg111AmbientPoints := by
  norm_num [mem_eg111AmbientPoints_iff]

private lemma not_mem_eg111_1_0 : (![1, 0] : Fin 2 → ℚ) ∉ eg111AmbientPoints := by
  norm_num [mem_eg111AmbientPoints_iff]

/-- `eg111MaxSub1` is a maximal Cartesian subset of `eg111AmbientPoints`. -/
theorem isMaximalCartesianSubset_eg111MaxSub1 :
    IsMaximalCartesianSubset eg111AmbientPoints eg111MaxSub1 := by
  have hsub : eg111MaxSub1 ⊆ eg111AmbientPoints := fun p hp ↦ by
    simp only [eg111MaxSub1_def, eg111AmbientPoints_def, Finset.mem_insert,
      Finset.mem_singleton] at hp ⊢; tauto
  have hcart : IsCartesian eg111MaxSub1 := by
    refine isCartesian_of_param_widths eg111MaxSub1 [2, 2, 0]
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
      [5 / 2, 0, 4] [0, 2, 1] (by simp; norm_num) (by simp) (by decide)
      (fun j ↦ by fin_cases j <;> decide) (fun p ↦ ?_) 0
    refine ⟨fun hp ↦ ?_, fun ⟨j, i, hp⟩ ↦ ?_⟩
    · simp only [eg111MaxSub1_def, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl⟩, ⟨⟨1, by decide⟩, ⟨1, by decide⟩, rfl⟩,
        ⟨⟨0, by decide⟩, ⟨0, by decide⟩, rfl⟩, ⟨⟨2, by decide⟩, ⟨0, by decide⟩, rfl⟩,
        ⟨⟨1, by decide⟩, ⟨0, by decide⟩, rfl⟩, ⟨⟨0, by decide⟩, ⟨2, by decide⟩, rfl⟩,
        ⟨⟨1, by decide⟩, ⟨2, by decide⟩, rfl⟩]
    · subst hp; fin_cases j <;> fin_cases i <;> simp [eg111MaxSub1_def]
  refine (isMaximalCartesianSubset_def _ _).2
    ⟨hsub, hcart, fun Ξ'' hsub'' hcart'' hle ↦ Finset.Subset.antisymm (fun p hp ↦ ?_) hle⟩
  have hp_amb := hsub'' hp
  simp only [eg111AmbientPoints_def, Finset.mem_insert, Finset.mem_singleton] at hp_amb
  rcases hp_amb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try (simp [eg111MaxSub1_def]; done)
  · exact (not_incomparable_rowSlices hcart''
      (hle (by simp [eg111MaxSub1_def] : (![5 / 2, 1] : Fin 2 → ℚ) ∈ eg111MaxSub1))
      (fun h ↦ not_mem_eg111_52_3 (hsub'' h)) hp
      (fun h ↦ not_mem_eg111_0_1 (hsub'' h))).elim
  · exact (not_incomparable_colSlices hcart''
      (hle (by simp [eg111MaxSub1_def] : (![0, 0] : Fin 2 → ℚ) ∈ eg111MaxSub1))
      (fun h ↦ not_mem_eg111_1_0 (hsub'' h)) hp
      (fun h ↦ not_mem_eg111_0_1 (hsub'' h))).elim

/-- `eg111MaxSub2` is a maximal Cartesian subset of `eg111AmbientPoints`. -/
theorem isMaximalCartesianSubset_eg111MaxSub2 :
    IsMaximalCartesianSubset eg111AmbientPoints eg111MaxSub2 := by
  have hsub : eg111MaxSub2 ⊆ eg111AmbientPoints := fun p hp ↦ by
    simp only [eg111MaxSub2_def, eg111AmbientPoints_def, Finset.mem_insert,
      Finset.mem_singleton] at hp ⊢; tauto
  have hcart : IsCartesian eg111MaxSub2 := by
    refine isCartesian_of_param_widths eg111MaxSub2 [2, 2, 0]
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
      [0, 5 / 2, 4] [0, 2, 3] (by simp; norm_num) (by simp) (by decide)
      (fun j ↦ by fin_cases j <;> decide) (fun p ↦ ?_) 0
    refine ⟨fun hp ↦ ?_, fun ⟨j, i, hp⟩ ↦ ?_⟩
    · simp only [eg111MaxSub2_def, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨⟨0, by decide⟩, ⟨0, by decide⟩, rfl⟩, ⟨⟨1, by decide⟩, ⟨0, by decide⟩, rfl⟩,
        ⟨⟨2, by decide⟩, ⟨0, by decide⟩, rfl⟩, ⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl⟩,
        ⟨⟨1, by decide⟩, ⟨1, by decide⟩, rfl⟩, ⟨⟨0, by decide⟩, ⟨2, by decide⟩, rfl⟩,
        ⟨⟨1, by decide⟩, ⟨2, by decide⟩, rfl⟩]
    · subst hp; fin_cases j <;> fin_cases i <;> simp [eg111MaxSub2_def]
  refine (isMaximalCartesianSubset_def _ _).2
    ⟨hsub, hcart, fun Ξ'' hsub'' hcart'' hle ↦ Finset.Subset.antisymm (fun p hp ↦ ?_) hle⟩
  have hp_amb := hsub'' hp
  simp only [eg111AmbientPoints_def, Finset.mem_insert, Finset.mem_singleton] at hp_amb
  rcases hp_amb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try (simp [eg111MaxSub2_def]; done)
  · exact (not_incomparable_colSlices hcart''
      (hle (by simp [eg111MaxSub2_def] : (![0, 0] : Fin 2 → ℚ) ∈ eg111MaxSub2))
      (fun h ↦ not_mem_eg111_1_0 (hsub'' h)) hp
      (fun h ↦ not_mem_eg111_0_1 (hsub'' h))).elim
  · exact (not_incomparable_rowSlices hcart''
      (hle (by simp [eg111MaxSub2_def] : (![0, 3] : Fin 2 → ℚ) ∈ eg111MaxSub2))
      (fun h ↦ not_mem_eg111_0_1 (hsub'' h)) hp
      (fun h ↦ not_mem_eg111_52_3 (hsub'' h))).elim

/-- `eg111MaxSub3` is a maximal Cartesian subset of `eg111AmbientPoints`. -/
theorem isMaximalCartesianSubset_eg111MaxSub3 :
    IsMaximalCartesianSubset eg111AmbientPoints eg111MaxSub3 := by
  have hsub : eg111MaxSub3 ⊆ eg111AmbientPoints := fun p hp ↦ by
    simp only [eg111MaxSub3_def, eg111AmbientPoints_def, Finset.mem_insert,
      Finset.mem_singleton] at hp ⊢; tauto
  have hcart : IsCartesian eg111MaxSub3 := by
    refine isCartesian_of_param_widths eg111MaxSub3 [1, 0, 0]
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
      [5 / 2, 1] [1, 0, 2] (by simp; norm_num) (by simp) (by decide)
      (fun j ↦ by fin_cases j <;> decide) (fun p ↦ ?_) 0
    refine ⟨fun hp ↦ ?_, fun ⟨j, i, hp⟩ ↦ ?_⟩
    · simp only [eg111MaxSub3_def, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [⟨⟨0, by decide⟩, ⟨1, by decide⟩, rfl⟩, ⟨⟨1, by decide⟩, ⟨0, by decide⟩, rfl⟩,
        ⟨⟨0, by decide⟩, ⟨0, by decide⟩, rfl⟩, ⟨⟨2, by decide⟩, ⟨0, by decide⟩, rfl⟩]
    · subst hp; fin_cases j <;> fin_cases i <;> simp [eg111MaxSub3_def]
  refine (isMaximalCartesianSubset_def _ _).2
    ⟨hsub, hcart, fun Ξ'' hsub'' hcart'' hle ↦ Finset.Subset.antisymm (fun p hp ↦ ?_) hle⟩
  have h11 : (![1, 1] : Fin 2 → ℚ) ∈ Ξ'' := hle (by simp [eg111MaxSub3_def])
  have hno_col : ∀ x y : ℚ, (![x, 1] : Fin 2 → ℚ) ∉ eg111AmbientPoints → y ≠ 1 →
      (![x, y] : Fin 2 → ℚ) ∉ Ξ'' := fun x y hx1 hy hxy ↦
    not_incomparable_colSlices hcart'' h11 (fun h ↦ hx1 (hsub'' h)) hxy fun h1y ↦ by
      have hmem := (mem_eg111AmbientPoints_iff).1 (hsub'' h1y)
      rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ <;> norm_num at h
      exact hy h
  have hp_amb := hsub'' hp
  simp only [eg111AmbientPoints_def, Finset.mem_insert, Finset.mem_singleton] at hp_amb
  rcases hp_amb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    try (simp [eg111MaxSub3_def]; done)
  · exact absurd hp (hno_col 0 0 not_mem_eg111_0_1 (by norm_num))
  · exact absurd hp (hno_col 0 2 not_mem_eg111_0_1 (by norm_num))
  · exact absurd hp (hno_col 0 3 not_mem_eg111_0_1 (by norm_num))
  · exact absurd hp (hno_col 4 0 (by norm_num [mem_eg111AmbientPoints_iff]) (by norm_num))
  · exact absurd hp (hno_col 4 2 (by norm_num [mem_eg111AmbientPoints_iff]) (by norm_num))

end ExampleEg111

end Papers.arxiv_1001_1186
