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

public import Papers.arxiv_1001_1186.LowerSets

import Mathlib.Algebra.Field.ZMod

/-!
# Cartesian Point Sets, Lower-Set Criteria, and Chain Characterizations

Formalizes Cartesian point-set characterizations from Section 2 (`\label{pre}`, lines 368–394)
of Xiaoying Wang, Shugong Zhang, and Tian Dong, *"A Bivariate Preprocessing Paradigm for
Buchberger-Möller Algorithm"* (`arXiv:1001.1186v1`), under standard Lean axioms inside
`namespace Papers.«arxiv-1001.1186»`:

* Lower-set uniqueness: `IsCartesianWith.rowLowerSet_eq`, `IsCartesianWith.colLowerSet_eq`,
  `IsCartesianWith.eq_of_isCartesianWith`, `isCartesian_empty`, `isCartesian_singleton`.
* Characterizations (`\label{Car}`, `\label{CDZ}`): `rowLowerSet_ne_colLowerSet_of_rowSlice_lt`,
  `isCartesian_iff_rowLowerSet_eq_colLowerSet`, `IsCartesian.antitone_horizontalSlice`,
  `IsCartesian.antitone_verticalSlice`, `isCartesian_iff_chain_horizontal_vertical`,
  `isCartesian_iff_slice_card_le_subset`.
* `ℚ` / `ZMod 7` witnesses: `lShapePoints`, `diagPoints`, `lShapeHorizontalIndexing`,
  `lShapeVerticalIndexing`, `isCartesian_lShape_rat`, `not_isCartesian_diag_rat`,
  `isCartesian_lShape_zmod7`, `not_isCartesian_diag_zmod7`.

Source: `WZD2009.tex` (`\label{Car}`, `\label{CDZ}`).
-/

public section

namespace Papers.arxiv_1001_1186

open MvPolynomial

private lemma ext_point_fin_two {F : Type*} {p q : Fin 2 → F} :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, h1⟩ ↦ funext fun k ↦ by fin_cases k <;> assumption⟩

private lemma eta_point_fin_two {F : Type*} (p : Fin 2 → F) : ![p 0, p 1] = p :=
  ext_point_fin_two.2 ⟨rfl, rfl⟩

/-! ### 1. Coordinate-swap symmetry helpers -/

private noncomputable def swapExpEmb : (Fin 2 →₀ ℕ) ↪ (Fin 2 →₀ ℕ) :=
  (Finsupp.domCongr (Equiv.swap (0 : Fin 2) 1)).toEquiv.toEmbedding

@[simp] private lemma swapExpEmb_zero (α : Fin 2 →₀ ℕ) : swapExpEmb α 0 = α 1 := by
  simp [swapExpEmb, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
@[simp] private lemma swapExpEmb_one (α : Fin 2 →₀ ℕ) : swapExpEmb α 1 = α 0 := by
  simp [swapExpEmb, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
@[simp] private lemma swapExpEmb_involutive (α : Fin 2 →₀ ℕ) :
    swapExpEmb (swapExpEmb α) = α := ext_fin_two.2 ⟨by simp, by simp⟩

private lemma isLowerSet_map_swapExpEmb {A : Finset (Fin 2 →₀ ℕ)}
    (hA : IsLowerSet (A : Set (Fin 2 →₀ ℕ))) :
    IsLowerSet (A.map swapExpEmb : Set (Fin 2 →₀ ℕ)) := by
  intro α β hβα hα; rw [Finset.mem_coe, Finset.mem_map] at hα ⊢
  rcases hα with ⟨γ, hγ, rfl⟩; obtain ⟨h0, h1⟩ := le_fin_two_iff.1 hβα
  exact ⟨swapExpEmb β, hA (le_fin_two_iff.2 ⟨by simpa using h1, by simpa using h0⟩) hγ,
    swapExpEmb_involutive β⟩

private def swapPointEmb (F : Type*) : (Fin 2 → F) ↪ (Fin 2 → F) where
  toFun p := ![p 1, p 0]
  inj' _ _ h := ext_point_fin_two.2 ⟨(ext_point_fin_two.1 h).2, (ext_point_fin_two.1 h).1⟩

private lemma mem_map_swapPointEmb {F : Type*} {Ξ : Finset (Fin 2 → F)} {p : Fin 2 → F} :
    p ∈ Ξ.map (swapPointEmb F) ↔ ![p 1, p 0] ∈ Ξ :=
  Finset.mem_map.trans ⟨fun ⟨q, hq, heq⟩ ↦ heq ▸ by rwa [show ![swapPointEmb F q 1,
    swapPointEmb F q 0] = q from ext_point_fin_two.2 ⟨rfl, rfl⟩],
    fun hp ↦ ⟨![p 1, p 0], hp, ext_point_fin_two.2 ⟨rfl, rfl⟩⟩⟩

private lemma yCoords_map_swapPointEmb {F : Type*} (Ξ : Finset (Fin 2 → F)) :
    yCoords (Ξ.map (swapPointEmb F)) = xCoords Ξ := by
  ext x; simp only [mem_xCoords, mem_yCoords, mem_map_swapPointEmb]
  exact ⟨fun ⟨p, hp, h1⟩ ↦ ⟨![p 1, p 0], hp, h1⟩,
    fun ⟨q, hq, h0⟩ ↦ ⟨![q 1, q 0], by simpa [eta_point_fin_two] using hq, h0⟩⟩

private lemma rowSlice_map_swapPointEmb {F : Type*} (Ξ : Finset (Fin 2 → F)) (x₀ : F) :
    rowSlice (Ξ.map (swapPointEmb F)) x₀ = colSlice Ξ x₀ := by
  ext y; simp only [mem_rowSlice, mem_colSlice, mem_map_swapPointEmb]; rfl

private lemma rowLowerSet_map_swapPointEmb {F : Type*} (Ξ : Finset (Fin 2 → F)) :
    rowLowerSet (Ξ.map (swapPointEmb F)) = (colLowerSet Ξ).map swapExpEmb := by
  ext α; rw [mem_rowLowerSet, Finset.mem_map, yCoords_map_swapPointEmb]
  simp_rw [rowSlice_map_swapPointEmb]
  exact ⟨fun h1 ↦ ⟨swapExpEmb α, by simpa [mem_colLowerSet] using h1, swapExpEmb_involutive α⟩,
    fun ⟨β, hβ, heq⟩ ↦ heq ▸ by simpa using mem_colLowerSet.1 hβ⟩

private def verticalToHorizontal {F : Type*} {Ξ : Finset (Fin 2 → F)} (V : VerticalIndexing Ξ) :
    HorizontalIndexing (Ξ.map (swapPointEmb F)) where
  rows := V.cols; rows_nodup := V.cols_nodup
  mem_rows_iff x := by rw [V.mem_cols_iff, yCoords_map_swapPointEmb]
  antitone_card i j hij := by simpa only [rowSlice_map_swapPointEmb] using V.antitone_card hij
  rowPoints := V.colPoints; rowPoints_nodup := V.colPoints_nodup
  mem_rowPoints_iff i y := by simpa only [rowSlice_map_swapPointEmb] using V.mem_colPoints_iff i y

/-! ### 2. Lower-set uniqueness and basic Cartesian sets -/

private lemma isCartesianWith_map_swapPointEmb {F : Type*} {Ξ : Finset (Fin 2 → F)}
    {A : Finset (Fin 2 →₀ ℕ)} (h : IsCartesianWith Ξ A) :
    IsCartesianWith (Ξ.map (swapPointEmb F)) (A.map swapExpEmb) := by
  obtain ⟨hA, x, y, hx, hy, hΞ⟩ := (isCartesianWith_def Ξ A).1 h
  refine (isCartesianWith_def _ _).2 ⟨isLowerSet_map_swapExpEmb hA, y, x, ?_, ?_, fun p ↦ ?_⟩
  · refine hy.mono fun j ⟨α, hα, hj⟩ ↦ ?_
    rcases Finset.mem_map.1 hα with ⟨β, hβ, rfl⟩; exact ⟨β, hβ, by simpa using hj⟩
  · refine hx.mono fun i ⟨α, hα, hi⟩ ↦ ?_
    rcases Finset.mem_map.1 hα with ⟨β, hβ, rfl⟩; exact ⟨β, hβ, by simpa using hi⟩
  · rw [mem_map_swapPointEmb, hΞ]; refine ⟨?_, ?_⟩
    · rintro ⟨β, hβ, hp⟩; obtain ⟨h1, h0⟩ := ext_point_fin_two.1 hp
      exact ⟨swapExpEmb β, Finset.mem_map_of_mem _ hβ, ext_point_fin_two.2 ⟨by simpa, by simpa⟩⟩
    · rintro ⟨α, hα, hp⟩; rcases Finset.mem_map.1 hα with ⟨β, hβ, rfl⟩
      obtain ⟨h0, h1⟩ := ext_point_fin_two.1 hp
      exact ⟨β, hβ, ext_point_fin_two.2 ⟨by simpa using h1, by simpa using h0⟩⟩

private lemma finset_nat_eq_range_card {S : Finset ℕ}
    (hlow : ∀ a b, a ≤ b → b ∈ S → a ∈ S) : S = Finset.range S.card := by
  ext k; rw [Finset.mem_range]; refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have hsub : Finset.range (k + 1) ⊆ S := fun m hm ↦
      hlow m k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) hk
    have := (Finset.card_range (k + 1)).symm.trans_le (Finset.card_le_card hsub); omega
  · by_contra hnot
    have hsub : S ⊆ Finset.range k := fun m hm ↦
      Finset.mem_range.2 (lt_of_not_ge fun hkm ↦ hnot (hlow k m hkm hm))
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_range k); omega

private lemma image_fst_filter_snd_eq_range {A : Finset (Fin 2 →₀ ℕ)}
    (hA : IsLowerSet (A : Set (Fin 2 →₀ ℕ))) (j : ℕ) :
    ((A.filter fun α ↦ α 1 = j).image (· 0)) =
      Finset.range ((A.filter fun α ↦ α 1 = j).image (· 0)).card :=
  finset_nat_eq_range_card fun a b hab hb ↦ by
    rcases Finset.mem_image.1 hb with ⟨β, hβ, rfl⟩; obtain ⟨hβA, rfl⟩ := Finset.mem_filter.1 hβ
    exact Finset.mem_image.2 ⟨bivarExp a (β 1), Finset.mem_filter.2
      ⟨hA (le_fin_two_iff.2 ⟨by simpa using hab, by simp⟩) hβA, bivarExp_one _ _⟩,
      bivarExp_zero _ _⟩

private lemma isCartesianWith_slice_image {F : Type*} [DecidableEq F] {Ξ : Finset (Fin 2 → F)}
    {A : Finset (Fin 2 →₀ ℕ)} (hA : IsLowerSet (A : Set (Fin 2 →₀ ℕ)))
    {x y : ℕ → F} (hx : Set.InjOn x {i | ∃ α ∈ A, α 0 = i})
    (hy : Set.InjOn y {j | ∃ α ∈ A, α 1 = j})
    (hΞ : ∀ p : Fin 2 → F, p ∈ Ξ ↔ ∃ α ∈ A, p = ![x (α 0), y (α 1)]) :
    yCoords Ξ = (A.image (· 1)).image y ∧ ∀ j ∈ A.image (· 1),
      rowSlice Ξ (y j) =
        (Finset.range ((A.filter fun α ↦ α 1 = j).image (· 0)).card).image x ∧
      (rowSlice Ξ (y j)).card = ((A.filter fun α ↦ α 1 = j).image (· 0)).card := by
  have hyC : yCoords Ξ = (A.image (· 1)).image y := by
    ext y₀; simp only [mem_yCoords, Finset.mem_image]
    exact ⟨fun ⟨p, hp, h1⟩ ↦ let ⟨α, hα, hp_eq⟩ := (hΞ p).1 hp
        ⟨α 1, ⟨α, hα, rfl⟩, (ext_point_fin_two.1 hp_eq).2.symm.trans h1⟩,
      fun ⟨j, ⟨α, hα, hj⟩, hy₀⟩ ↦
        ⟨![x (α 0), y (α 1)], (hΞ _).2 ⟨α, hα, rfl⟩, by simp [hj, hy₀]⟩⟩
  refine ⟨hyC, fun j hj ↦ ?_⟩; set Ij := (A.filter fun α ↦ α 1 = j).image (· 0)
  have hslice : rowSlice Ξ (y j) = Ij.image x := by
    ext x₀; rw [mem_rowSlice, hΞ, Finset.mem_image]
    refine ⟨fun ⟨α, hα, hp⟩ ↦ ?_, fun ⟨i, hi, hx₀⟩ ↦ ?_⟩
    · obtain ⟨hx₀, hy₀⟩ := ext_point_fin_two.1 hp
      rcases Finset.mem_image.1 hj with ⟨γ, hγ, rfl⟩
      exact ⟨α 0, Finset.mem_image.2 ⟨α, Finset.mem_filter.2
        ⟨hα, hy ⟨α, hα, rfl⟩ ⟨γ, hγ, rfl⟩ hy₀.symm⟩, rfl⟩, hx₀.symm⟩
    · rcases Finset.mem_image.1 hi with ⟨α, hα, rfl⟩
      obtain ⟨hαA, rfl⟩ := Finset.mem_filter.1 hα; exact ⟨α, hαA, hx₀ ▸ rfl⟩
  have hinj_Ij : Set.InjOn x Ij := hx.mono fun i hi ↦ by
    rcases Finset.mem_image.1 hi with ⟨α, hα, rfl⟩; exact ⟨α, (Finset.mem_filter.1 hα).1, rfl⟩
  rw [hslice, Finset.card_image_of_injOn hinj_Ij, ← image_fst_filter_snd_eq_range hA j]
  exact ⟨rfl, rfl⟩

/-- If `Ξ` is `A`-Cartesian, then `rowLowerSet Ξ = A` ($S_x(\Xi) = \mathcal{A}$). -/
theorem IsCartesianWith.rowLowerSet_eq {F : Type*} {Ξ : Finset (Fin 2 → F)}
    {A : Finset (Fin 2 →₀ ℕ)} (h : IsCartesianWith Ξ A) : rowLowerSet Ξ = A := by
  classical
  obtain ⟨hA, x, y, hx, hy, hΞ⟩ := (isCartesianWith_def Ξ A).1 h
  obtain ⟨hyC, hslice⟩ := isCartesianWith_slice_image hA hx hy hΞ
  ext α; rw [mem_rowLowerSet, hyC]; set J := A.image (· 1)
  have hinj_J : Set.InjOn y J := hy.mono fun j hj ↦ by
    rcases Finset.mem_image.1 hj with ⟨β, hβ, rfl⟩; exact ⟨β, hβ, rfl⟩
  have hcard_filt : ((J.image y).filter fun y₀ ↦ α 0 < (rowSlice Ξ y₀).card).card =
      (J.filter fun j ↦ α 0 < ((A.filter fun β ↦ β 1 = j).image (· 0)).card).card := by
    rw [Finset.filter_image, Finset.card_image_of_injOn
      (hinj_J.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
    exact congrArg Finset.card (Finset.filter_congr fun j hj ↦ by rw [(hslice j hj).2])
  set Ki := (A.filter fun β ↦ β 0 = α 0).image (· 1)
  have hKi_eq : (J.filter fun j ↦ α 0 < ((A.filter fun β ↦ β 1 = j).image (· 0)).card) = Ki := by
    ext j; simp only [Finset.mem_filter, Ki, Finset.mem_image]
    refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun ⟨β, ⟨hβA, hβ0⟩, hj_eq⟩ ↦ ?_⟩
    · have hmem : α 0 ∈ (A.filter fun β ↦ β 1 = j).image (· 0) := by
        rw [image_fst_filter_snd_eq_range hA j]; exact Finset.mem_range.2 hlt
      rcases Finset.mem_image.1 hmem with ⟨β, hβ, hβ0⟩
      obtain ⟨hβA, hβ1⟩ := Finset.mem_filter.1 hβ; exact ⟨β, ⟨hβA, hβ0⟩, hβ1⟩
    · subst hj_eq; refine ⟨Finset.mem_image.2 ⟨β, hβA, rfl⟩, ?_⟩
      have hsub : Finset.range (α 0 + 1) ⊆ (A.filter fun γ ↦ γ 1 = β 1).image (· 0) := fun m hm ↦
        Finset.mem_image.2 ⟨bivarExp m (β 1), Finset.mem_filter.2 ⟨hA (le_fin_two_iff.2
          ⟨by simpa using hβ0 ▸ Nat.lt_succ_iff.1 (Finset.mem_range.1 hm), by simp⟩) hβA,
          bivarExp_one _ _⟩, bivarExp_zero _ _⟩
      have := (Finset.card_range (α 0 + 1)).symm.trans_le (Finset.card_le_card hsub); omega
  have hKi_low : Ki = Finset.range Ki.card := finset_nat_eq_range_card fun a b hab hb ↦ by
    rcases Finset.mem_image.1 hb with ⟨β, hβ, rfl⟩; obtain ⟨hβA, hβ0⟩ := Finset.mem_filter.1 hβ
    exact Finset.mem_image.2 ⟨bivarExp (α 0) a, Finset.mem_filter.2
      ⟨hA (le_fin_two_iff.2 ⟨by simp [hβ0], by simpa using hab⟩) hβA, bivarExp_zero _ _⟩,
      bivarExp_one _ _⟩
  rw [hcard_filt, hKi_eq, ← Finset.mem_range, ← hKi_low]
  simp only [Ki, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨β, ⟨hβA, hβ0⟩, hβ1⟩ ↦ by rwa [ext_fin_two.2 ⟨hβ0.symm, hβ1.symm⟩],
    fun hα ↦ ⟨α, ⟨hα, rfl⟩, rfl⟩⟩

/-- If `Ξ` is `A`-Cartesian, then `colLowerSet Ξ = A` ($S_y(\Xi) = \mathcal{A}$). -/
theorem IsCartesianWith.colLowerSet_eq {F : Type*} {Ξ : Finset (Fin 2 → F)}
    {A : Finset (Fin 2 →₀ ℕ)} (h : IsCartesianWith Ξ A) : colLowerSet Ξ = A := by
  have hswap := (isCartesianWith_map_swapPointEmb h).rowLowerSet_eq
  rw [rowLowerSet_map_swapPointEmb] at hswap
  ext α; simpa using Finset.ext_iff.1 hswap (swapExpEmb α)

/-- If `Ξ` is both `A`-Cartesian and `B`-Cartesian, then `A = B`. -/
theorem IsCartesianWith.eq_of_isCartesianWith {F : Type*} {Ξ : Finset (Fin 2 → F)}
    {A B : Finset (Fin 2 →₀ ℕ)} (hA : IsCartesianWith Ξ A) (hB : IsCartesianWith Ξ B) :
    A = B :=
  hA.rowLowerSet_eq.symm.trans hB.rowLowerSet_eq

/-- The empty point set is Cartesian over any nonempty type `F`. -/
@[simp]
theorem isCartesian_empty {F : Type*} [Nonempty F] :
    IsCartesian (∅ : Finset (Fin 2 → F)) := by
  obtain ⟨z⟩ := ‹Nonempty F›
  exact (isCartesian_def _).2 ⟨∅, (isCartesianWith_def _ _).2 ⟨by simp [isLowerSet_empty],
    fun _ ↦ z, fun _ ↦ z, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, by simp⟩⟩

/-- Every singleton point set `{p}` is Cartesian. -/
@[simp]
theorem isCartesian_singleton {F : Type*} (p : Fin 2 → F) :
    IsCartesian ({p} : Finset (Fin 2 → F)) := by
  refine (isCartesian_def _).2 ⟨{0}, (isCartesianWith_def _ _).2
    ⟨fun _ _ hβα hα ↦ ?_, fun _ ↦ p 0, fun _ ↦ p 1, ?_, ?_,
      fun q ↦ by simp [eta_point_fin_two]⟩⟩
  · rw [Finset.mem_coe, Finset.mem_singleton] at hα ⊢; subst hα; exact le_bot_iff.1 hβα
  · rintro i₁ ⟨α₁, hα₁, rfl⟩ i₂ ⟨α₂, hα₂, rfl⟩ _
    rw [Finset.mem_singleton.1 hα₁, Finset.mem_singleton.1 hα₂]
  · rintro j₁ ⟨α₁, hα₁, rfl⟩ j₂ ⟨α₂, hα₂, rfl⟩ _
    rw [Finset.mem_singleton.1 hα₁, Finset.mem_singleton.1 hα₂]

/-! ### 3. Cartesian characterizations (`\label{Car}`, `\label{CDZ}`) -/

/-- If `Ξ` is nonempty and every horizontal slice has strictly fewer points than
`(xCoords Ξ).card`, then `rowLowerSet Ξ ≠ colLowerSet Ξ`. -/
theorem rowLowerSet_ne_colLowerSet_of_rowSlice_lt {F : Type*} {Ξ : Finset (Fin 2 → F)}
    (hne : Ξ.Nonempty) (hlt : ∀ y ∈ yCoords Ξ, (rowSlice Ξ y).card < (xCoords Ξ).card) :
    rowLowerSet Ξ ≠ colLowerSet Ξ := by
  intro hEq; obtain ⟨p, hp⟩ := hne
  have hK : 0 < (xCoords Ξ).card := Finset.card_pos.2 ⟨p 0, mem_xCoords.2 ⟨p, hp, rfl⟩⟩
  have hf_x : ((xCoords Ξ).filter fun x ↦ 0 < (colSlice Ξ x).card) = xCoords Ξ :=
    Finset.filter_eq_self.2 fun _ hx ↦ card_colSlice_pos_iff.2 hx
  have hcol : bivarExp ((xCoords Ξ).card - 1) 0 ∈ colLowerSet Ξ := by
    rw [mem_colLowerSet, bivarExp_zero, bivarExp_one, hf_x]; omega
  have hemp : ((yCoords Ξ).filter fun y ↦ (xCoords Ξ).card - 1 < (rowSlice Ξ y).card) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun y hy ↦ by have := hlt y hy; omega
  exact (by simp [mem_rowLowerSet, hemp] : bivarExp ((xCoords Ξ).card - 1) 0 ∉ rowLowerSet Ξ)
    (hEq.symm ▸ hcol)

private lemma peel_col_shifts {F : Type*} [DecidableEq F] {Ξ : Finset (Fin 2 → F)} {x₀ : F}
    (hx₀_mem : x₀ ∈ xCoords Ξ) (hcol_x₀ : colSlice Ξ x₀ = yCoords Ξ) :
    let Ξ' := Ξ.filter fun p ↦ p 0 ≠ x₀
    xCoords Ξ' = (xCoords Ξ).erase x₀ ∧ yCoords Ξ' ⊆ yCoords Ξ ∧
      (∀ i j, bivarExp i j ∈ rowLowerSet Ξ' ↔ bivarExp (i + 1) j ∈ rowLowerSet Ξ) ∧
      (∀ i j, bivarExp i j ∈ colLowerSet Ξ' ↔ bivarExp (i + 1) j ∈ colLowerSet Ξ) := by
  set Ξ' := Ξ.filter fun p ↦ p 0 ≠ x₀
  have hxC' : xCoords Ξ' = (xCoords Ξ).erase x₀ := by
    ext x; simp only [mem_xCoords, Ξ', Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨p, ⟨hp, hne⟩, hpx⟩ ↦ ⟨hpx ▸ hne, p, hp, hpx⟩,
      fun ⟨hne, p, hp, hpx⟩ ↦ ⟨p, ⟨hp, hpx.symm ▸ hne⟩, hpx⟩⟩
  have hyC'_sub : yCoords Ξ' ⊆ yCoords Ξ := fun y hy ↦
    let ⟨p, hp, h⟩ := mem_yCoords.1 hy; mem_yCoords.2 ⟨p, (Finset.mem_filter.1 hp).1, h⟩
  have hf_row : ∀ i, ((yCoords Ξ').filter fun y ↦ i < (rowSlice Ξ' y).card) =
      (yCoords Ξ).filter fun y ↦ i + 1 < (rowSlice Ξ y).card := fun i ↦ by
    have hx₀_row : ∀ y ∈ yCoords Ξ, x₀ ∈ rowSlice Ξ y := fun y hy ↦
      mem_rowSlice.2 (mem_colSlice.1 (hcol_x₀.symm ▸ hy))
    have hrow' : ∀ y, rowSlice Ξ' y = (rowSlice Ξ y).erase x₀ := fun y ↦ by
      ext x; simp [mem_rowSlice, Ξ', and_comm]
    ext y; simp only [Finset.mem_filter]; refine ⟨fun ⟨hy', hlt⟩ ↦ ?_, fun ⟨hy, hlt⟩ ↦ ?_⟩
    · have := hrow' y ▸ Finset.card_erase_add_one (hx₀_row y (hyC'_sub hy'))
      exact ⟨hyC'_sub hy', by omega⟩
    · have := hrow' y ▸ Finset.card_erase_add_one (hx₀_row y hy)
      exact ⟨card_rowSlice_pos_iff.1 (by omega), by omega⟩
  refine ⟨hxC', hyC'_sub, fun i j ↦ by simp [mem_rowLowerSet, hf_row i], fun i j ↦ ?_⟩
  rw [mem_colLowerSet, mem_colLowerSet]; simp only [bivarExp_zero, bivarExp_one]
  by_cases hj : j < (yCoords Ξ).card
  · have hcol' : ∀ x ≠ x₀, colSlice Ξ' x = colSlice Ξ x := fun x hne ↦ by
      ext y; simp [mem_colSlice, Ξ', hne]
    have hf_er : ((xCoords Ξ').filter fun x ↦ j < (colSlice Ξ' x).card) =
        ((xCoords Ξ).filter fun x ↦ j < (colSlice Ξ x).card).erase x₀ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase, hxC']
      exact ⟨fun ⟨⟨hne, hx⟩, hlt⟩ ↦ ⟨hne, hx, hcol' x hne ▸ hlt⟩,
        fun ⟨hne, hx, hlt⟩ ↦ ⟨⟨hne, hx⟩, (hcol' x hne).symm ▸ hlt⟩⟩
    have := hf_er ▸ Finset.card_erase_add_one
      (Finset.mem_filter.2 ⟨hx₀_mem, hcol_x₀ ▸ hj⟩); omega
  · have he : ∀ {S : Finset (Fin 2 → F)}, yCoords S ⊆ yCoords Ξ →
        ((xCoords S).filter fun x ↦ j < (colSlice S x).card) = ∅ := fun hsub ↦
      Finset.filter_eq_empty_iff.2 fun x _ hlt ↦ hj <|
        lt_of_lt_of_le hlt (Finset.card_le_card ((colSlice_subset_yCoords _ x).trans hsub))
    simp [he hyC'_sub, he Finset.Subset.rfl]

private lemma isCartesian_of_rowLowerSet_eq_colLowerSet_aux {F : Type*} [Nonempty F] :
    ∀ n : ℕ, ∀ Ξ : Finset (Fin 2 → F), (xCoords Ξ).card = n →
      rowLowerSet Ξ = colLowerSet Ξ → IsCartesian Ξ := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Ξ hcard hEq
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hΞ_empty : Ξ = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun p hp ↦
        Finset.notMem_empty _ (Finset.card_eq_zero.1 hcard ▸ mem_xCoords.2 ⟨p, hp, rfl⟩)
      exact hΞ_empty ▸ isCartesian_empty
    · obtain ⟨_, hx_any⟩ := Finset.card_pos.1 (hcard ▸ hn_pos)
      obtain ⟨p_any, hp_any, -⟩ := mem_xCoords.1 hx_any
      set M := (yCoords Ξ).card
      have hM_pos : 0 < M := Finset.card_pos.2 ⟨p_any 1, mem_yCoords.2 ⟨p_any, hp_any, rfl⟩⟩
      have hm0_all : ∀ (S : Finset (Fin 2 → F)) j,
          bivarExp 0 j ∈ rowLowerSet S ↔ j < (yCoords S).card := fun S j ↦ by
        rw [mem_rowLowerSet, bivarExp_zero, bivarExp_one,
          Finset.filter_eq_self.2 fun _ hy ↦ card_rowSlice_pos_iff.2 hy]
      have h0M_col : bivarExp 0 (M - 1) ∈ colLowerSet Ξ := hEq ▸ (hm0_all Ξ (M - 1)).2 (by omega)
      obtain ⟨x₀, hx₀_filt⟩ := Finset.card_pos.1 (by simpa [mem_colLowerSet] using h0M_col)
      obtain ⟨hx₀_mem, hx₀_gt⟩ := Finset.mem_filter.1 hx₀_filt
      have hcol_x₀ : colSlice Ξ x₀ = yCoords Ξ :=
        Finset.eq_of_subset_of_card_le (colSlice_subset_yCoords Ξ x₀) (by omega)
      set Ξ' := Ξ.filter fun p ↦ p 0 ≠ x₀
      obtain ⟨hxC', hyC'_sub, hrow_sh, hcol_sh⟩ := peel_col_shifts hx₀_mem hcol_x₀
      have hEq' : rowLowerSet Ξ' = colLowerSet Ξ' := by
        ext α; rw [← bivarExp_eta α, hrow_sh, hEq, ← hcol_sh]
      have hcard' : (xCoords Ξ').card < n := hxC' ▸ hcard ▸ Finset.card_erase_lt_of_mem hx₀_mem
      obtain ⟨A', hA'_cart⟩ := (isCartesian_def _).1 (ih (xCoords Ξ').card hcard' Ξ' rfl hEq')
      have hA'_rl := hA'_cart.rowLowerSet_eq; rw [← hA'_rl] at hA'_cart
      obtain ⟨_, x', y', hx', hy', hΞ'⟩ := (isCartesianWith_def _ _).1 hA'_cart
      set M' := (yCoords Ξ').card
      have hy'_mem : ∀ j < M', y' j ∈ yCoords Ξ' := fun j hj ↦ mem_yCoords.2
        ⟨![x' 0, y' j], (hΞ' _).2 ⟨bivarExp 0 j, (hm0_all Ξ' j).2 hj, by simp⟩, rfl⟩
      have hy'_inj : Set.InjOn y' {j | j < M'} := fun j₁ hj₁ j₂ hj₂ ↦
        hy' ⟨bivarExp 0 j₁, (hm0_all Ξ' j₁).2 hj₁, bivarExp_one 0 j₁⟩
          ⟨bivarExp 0 j₂, (hm0_all Ξ' j₂).2 hj₂, bivarExp_one 0 j₂⟩
      have hy'_img : (Finset.range M').image y' = yCoords Ξ' := Finset.eq_of_subset_of_card_le
        (fun _ hy₀ ↦
          let ⟨j, hj, h⟩ := Finset.mem_image.1 hy₀; h ▸ hy'_mem j (Finset.mem_range.1 hj))
        (by rw [Finset.card_image_of_injOn (hy'_inj.mono fun _ h ↦ Finset.mem_range.1 h),
          Finset.card_range])
      set rest := (yCoords Ξ \ yCoords Ξ').toList
      have hrest_len : M' + rest.length = M := by
        dsimp only [M', M, rest]; rw [Finset.length_toList, add_comm]
        exact Finset.card_sdiff_add_card_eq_card hyC'_sub
      obtain ⟨z_def⟩ := ‹Nonempty F›
      let x : ℕ → F := fun i ↦ match i with | 0 => x₀ | i' + 1 => x' i'
      let y : ℕ → F := fun j ↦
        if j < M' then y' j else if h : j - M' < rest.length then rest[j - M'] else z_def
      have hx'_mem : ∀ i, (∃ β ∈ rowLowerSet Ξ', β 0 = i) → x' i ∈ xCoords Ξ' :=
        fun _ ⟨β, hβ, hi⟩ ↦
          hi ▸ mem_xCoords.2 ⟨![x' (β 0), y' (β 1)], (hΞ' _).2 ⟨β, hβ, rfl⟩, rfl⟩
      refine (isCartesian_def _).2 ⟨rowLowerSet Ξ, (isCartesianWith_def _ _).2
        ⟨isLowerSet_rowLowerSet Ξ, x, y, ?_, ?_, fun p ↦ ?_⟩⟩
      · intro i₁ hi₁ i₂ hi₂ heq
        have lift_x : ∀ k, (∃ α ∈ rowLowerSet Ξ, α 0 = k + 1) →
            ∃ β ∈ rowLowerSet Ξ', β 0 = k := fun k ⟨α, hα, hk⟩ ↦
          ⟨bivarExp k (α 1), (hrow_sh k (α 1)).2 (by rwa [← hk, bivarExp_eta]), bivarExp_zero _ _⟩
        rcases i₁ with _ | i₁ <;> rcases i₂ with _ | i₂
        · rfl
        · exact absurd heq.symm (Finset.mem_erase.1 (hxC' ▸ hx'_mem i₂ (lift_x i₂ hi₂))).1
        · exact absurd heq (Finset.mem_erase.1 (hxC' ▸ hx'_mem i₁ (lift_x i₁ hi₁))).1
        · exact congrArg (· + 1) (hx' (lift_x i₁ hi₁) (lift_x i₂ hi₂) heq)
      · have hj_lt : ∀ j, (∃ α ∈ rowLowerSet Ξ, α 1 = j) → j < M := fun _ ⟨α, hα, hj⟩ ↦ hj ▸
          (hm0_all Ξ (α 1)).1 (isLowerSet_rowLowerSet Ξ (le_fin_two_iff.2 ⟨by simp, by simp⟩) hα)
        have hdisj : ∀ a b, a < M' → ¬ b < M' → b < M → y a ≠ y b := fun a b ha hb hbm heq ↦ by
          have hr : b - M' < rest.length := by omega
          have hmem : y b ∈ yCoords Ξ \ yCoords Ξ' :=
            (by simp [y, hb, hr] : y b = rest[b - M']) ▸ Finset.mem_toList.1 (List.getElem_mem hr)
          have hya : y a = y' a := by simp [y, ha]
          exact (Finset.mem_sdiff.1 (heq ▸ hmem)).2 (hya ▸ hy'_mem a ha)
        intro j₁ hj₁ j₂ hj₂ heq; have hj₁M := hj_lt j₁ hj₁; have hj₂M := hj_lt j₂ hj₂
        by_cases h1 : j₁ < M' <;> by_cases h2 : j₂ < M'
        · exact hy'_inj h1 h2 (by simpa [y, h1, h2] using heq)
        · exact absurd heq (hdisj j₁ j₂ h1 h2 hj₂M)
        · exact absurd heq.symm (hdisj j₂ j₁ h2 h1 hj₁M)
        · have hr1 : j₁ - M' < rest.length := by omega
          have hr2 : j₂ - M' < rest.length := by omega
          have := ((Finset.nodup_toList _).getElem_inj_iff).1
            (by simpa [y, h1, h2, hr1, hr2] using heq); omega
      · refine ⟨fun hp ↦ ?_, ?_⟩
        · by_cases hp0 : p 0 = x₀
          · have hp1 : p 1 ∈ yCoords Ξ := mem_yCoords.2 ⟨p, hp, rfl⟩
            by_cases hp1' : p 1 ∈ yCoords Ξ'
            · rcases Finset.mem_image.1 (hy'_img ▸ hp1') with ⟨j, hj_r, hp1_eq⟩
              exact ⟨bivarExp 0 j, (hm0_all Ξ j).2 (by have := Finset.mem_range.1 hj_r; omega),
                ext_point_fin_two.2 (by simp [x, y, Finset.mem_range.1 hj_r, hp0, hp1_eq])⟩
            · have hp1_rest : p 1 ∈ rest := Finset.mem_toList.2 (Finset.mem_sdiff.2 ⟨hp1, hp1'⟩)
              obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.1 hp1_rest
              have hy_mk : y (M' + k) = rest[k] := by
                simp [y, show ¬ M' + k < M' by omega, hk_lt]
              exact ⟨bivarExp 0 (M' + k), (hm0_all Ξ _).2 (by omega),
                ext_point_fin_two.2 ⟨by simp [x, hp0], by simp [hy_mk, hk_eq]⟩⟩
          · obtain ⟨β, hβ, hp_eq⟩ := (hΞ' p).1 (Finset.mem_filter.2 ⟨hp, hp0⟩)
            have hβ1 : β 1 < M' := (hm0_all Ξ' (β 1)).1
              (isLowerSet_rowLowerSet Ξ' (le_fin_two_iff.2 ⟨by simp, by simp⟩) hβ)
            exact ⟨bivarExp (β 0 + 1) (β 1), (hrow_sh _ _).1 (by rwa [bivarExp_eta]),
              by simpa [x, y, hβ1] using hp_eq⟩
        · rintro ⟨α, hα, rfl⟩; rcases hα0 : α 0 with _ | i
          · have hjM : α 1 < M := (hm0_all Ξ (α 1)).1 (by rwa [← hα0, bivarExp_eta])
            have hy_in : y (α 1) ∈ yCoords Ξ := by
              by_cases hlt : α 1 < M'
              · simpa [y, hlt] using hyC'_sub (hy'_mem (α 1) hlt)
              · have hr : α 1 - M' < rest.length := by omega
                exact (by simp [y, hlt, hr] : y (α 1) = rest[α 1 - M']) ▸
                  (Finset.mem_sdiff.1 (Finset.mem_toList.1 (List.getElem_mem hr))).1
            simpa [x, hα0] using mem_colSlice.1 (hcol_x₀.symm ▸ hy_in)
          · have hβ : bivarExp i (α 1) ∈ rowLowerSet Ξ' :=
              (hrow_sh i (α 1)).2 (by rwa [← hα0, bivarExp_eta])
            have hβ1 : α 1 < M' := (hm0_all Ξ' (α 1)).1
              (isLowerSet_rowLowerSet Ξ' (le_fin_two_iff.2 ⟨by simp, by simp⟩) hβ)
            have hp' : ![x' i, y' (α 1)] ∈ Ξ' := (hΞ' _).2 ⟨bivarExp i (α 1), hβ, by simp⟩
            simpa [x, y, hβ1] using (Finset.mem_filter.1 hp').1

/-- Horizontal/vertical lower-set equality criterion for Cartesian point sets (`\label{Car}`). -/
theorem isCartesian_iff_rowLowerSet_eq_colLowerSet {F : Type*} [Nonempty F]
    {Ξ : Finset (Fin 2 → F)} : IsCartesian Ξ ↔ rowLowerSet Ξ = colLowerSet Ξ :=
  ⟨fun h ↦ let ⟨_, hA⟩ := (isCartesian_def _).1 h; hA.rowLowerSet_eq.trans hA.colLowerSet_eq.symm,
    isCartesian_of_rowLowerSet_eq_colLowerSet_aux (xCoords Ξ).card Ξ rfl⟩

/-- Along any `HorizontalIndexing H` of a Cartesian point set `Ξ`, `Antitone H.slice` holds. -/
theorem IsCartesian.antitone_horizontalSlice {F : Type*} {Ξ : Finset (Fin 2 → F)}
    (h : IsCartesian Ξ) (H : HorizontalIndexing Ξ) : Antitone H.slice := by
  classical
  obtain ⟨A, hA⟩ := (isCartesian_def _).1 h
  obtain ⟨hA_low, x, y, hx, hy, hΞ⟩ := (isCartesianWith_def _ _).1 hA
  obtain ⟨hyC, hslice⟩ := isCartesianWith_slice_image hA_low hx hy hΞ; intro a b hab
  rcases Finset.mem_image.1 (hyC ▸ (H.mem_rows_iff _).1 (List.getElem_mem a.2)) with
    ⟨ja, hja, hya⟩
  rcases Finset.mem_image.1 (hyC ▸ (H.mem_rows_iff _).1 (List.getElem_mem b.2)) with
    ⟨jb, hjb, hyb⟩
  have hle_card : (H.slice b).card ≤ (H.slice a).card := by
    simpa only [HorizontalIndexing.slice_def] using H.antitone_card hab
  rw [HorizontalIndexing.slice_def, ← hyb, (hslice jb hjb).2,
    HorizontalIndexing.slice_def, ← hya, (hslice ja hja).2] at hle_card
  rw [HorizontalIndexing.slice_def, ← hyb, (hslice jb hjb).1,
    HorizontalIndexing.slice_def, ← hya, (hslice ja hja).1]
  exact Finset.image_subset_image (Finset.range_mono hle_card)

/-- Along any `VerticalIndexing V` of a Cartesian point set `Ξ`, `Antitone V.slice` holds. -/
theorem IsCartesian.antitone_verticalSlice {F : Type*} {Ξ : Finset (Fin 2 → F)}
    (h : IsCartesian Ξ) (V : VerticalIndexing Ξ) : Antitone V.slice := by
  obtain ⟨A, hA⟩ := (isCartesian_def _).1 h
  have hswap : IsCartesian (Ξ.map (swapPointEmb F)) :=
    (isCartesian_def _).2 ⟨_, isCartesianWith_map_swapPointEmb hA⟩
  intro a b hab; simpa only [HorizontalIndexing.slice_def, VerticalIndexing.slice_def,
    rowSlice_map_swapPointEmb, verticalToHorizontal] using
    hswap.antitone_horizontalSlice (verticalToHorizontal V) hab

private lemma rowLowerSet_eq_colLowerSet_of_antitone_horizontalSlice {F : Type*}
    {Ξ : Finset (Fin 2 → F)} (H : HorizontalIndexing Ξ) (hAnti : Antitone H.slice) :
    rowLowerSet Ξ = colLowerSet Ξ := by
  classical
  have hx_mem_iff : ∀ x₀ : F, ∀ k : Fin H.rows.length,
      x₀ ∈ H.slice k ↔ k.1 < (colSlice Ξ x₀).card := by
    intro x₀ k; set T := Finset.univ.filter fun m : Fin H.rows.length ↦ x₀ ∈ H.slice m
    have hT_card : T.card = (colSlice Ξ x₀).card := by
      refine Finset.card_bij (fun m _ ↦ H.rows[m.1])
        (fun m hm ↦ mem_colSlice.2 (H.mem_slice_iff.1 (Finset.mem_filter.1 hm).2))
        (fun m₁ _ m₂ _ heq ↦ Fin.ext ((H.rows_nodup.getElem_inj_iff).1 heq)) (fun y hy ↦ ?_)
      obtain ⟨m, hm_lt, rfl⟩ := List.mem_iff_getElem.1
        ((H.mem_rows_iff y).2 (colSlice_subset_yCoords Ξ x₀ hy))
      exact ⟨⟨m, hm_lt⟩, Finset.mem_filter.2
        ⟨Finset.mem_univ _, H.mem_slice_iff.2 (mem_colSlice.1 hy)⟩, rfl⟩
    rw [← hT_card]; refine ⟨fun hx_k ↦ ?_, fun hk_lt ↦ ?_⟩
    · have hsub : Finset.Iic k ⊆ T := fun m hm ↦
        Finset.mem_filter.2 ⟨Finset.mem_univ m, hAnti (Finset.mem_Iic.1 hm) hx_k⟩
      have := (Fin.card_Iic k).symm.trans_le (Finset.card_le_card hsub); omega
    · by_contra hnot
      have hsub : T ⊆ Finset.Iio k := fun m hm ↦ Finset.mem_Iio.2 <|
        lt_of_not_ge fun hge ↦ hnot (hAnti hge (Finset.mem_filter.1 hm).2)
      have := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio k); omega
  have hcard_eq : ∀ k : Fin H.rows.length,
      (H.slice k).card = ((xCoords Ξ).filter fun x₀ ↦ k.1 < (colSlice Ξ x₀).card).card := by
    intro k; refine congrArg Finset.card (Finset.ext fun x₀ ↦ ?_); rw [Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨mem_xCoords.2 ⟨![x₀, H.rows[k.1]], H.mem_slice_iff.1 hx, rfl⟩,
      (hx_mem_iff x₀ k).1 hx⟩, fun ⟨_, hlt⟩ ↦ (hx_mem_iff x₀ k).2 hlt⟩
  ext α; rw [H.mem_rowLowerSet_iff, mem_colLowerSet]
  by_cases hj : α 1 < H.rows.length
  · exact ⟨fun ⟨_, h0⟩ ↦ by rwa [← hcard_eq ⟨α 1, hj⟩],
      fun h0 ↦ ⟨hj, by rwa [hcard_eq ⟨α 1, hj⟩]⟩⟩
  · refine ⟨fun ⟨h, _⟩ ↦ absurd h hj, fun h0 ↦ absurd h0 ?_⟩
    have hemp : ((xCoords Ξ).filter fun x₀ ↦ α 1 < (colSlice Ξ x₀).card) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun x₀ _ hlt ↦ hj <| lt_of_lt_of_le hlt
        ((Finset.card_le_card (colSlice_subset_yCoords Ξ x₀)).trans_eq H.length_rows.symm)
    simp [hemp]

/-- Nested horizontal and vertical slice chain characterization of Cartesian sets (`\label{CDZ}`).
-/
theorem isCartesian_iff_chain_horizontal_vertical {F : Type*} [Nonempty F]
    {Ξ : Finset (Fin 2 → F)} (H : HorizontalIndexing Ξ) (V : VerticalIndexing Ξ) :
    IsCartesian Ξ ↔ Antitone H.slice ∧ Antitone V.slice :=
  ⟨fun h ↦ ⟨h.antitone_horizontalSlice H, h.antitone_verticalSlice V⟩,
    fun ⟨hH, _⟩ ↦ isCartesian_iff_rowLowerSet_eq_colLowerSet.2
      (rowLowerSet_eq_colLowerSet_of_antitone_horizontalSlice H hH)⟩

private lemma isCartesian_rowSlice_subset_of_card_le {F : Type*} {Ξ : Finset (Fin 2 → F)}
    (h : IsCartesian Ξ) {y₁ y₂ : F} (hle : (rowSlice Ξ y₁).card ≤ (rowSlice Ξ y₂).card) :
    rowSlice Ξ y₁ ⊆ rowSlice Ξ y₂ := by
  by_cases hy₁ : y₁ ∈ yCoords Ξ
  · have hy₂ : y₂ ∈ yCoords Ξ :=
      card_rowSlice_pos_iff.1 (lt_of_lt_of_le (card_rowSlice_pos_iff.2 hy₁) hle)
    obtain ⟨H⟩ := nonempty_horizontalIndexing Ξ
    obtain ⟨i₁, hi₁_lt, rfl⟩ := List.mem_iff_getElem.1 ((H.mem_rows_iff y₁).2 hy₁)
    obtain ⟨i₂, hi₂_lt, rfl⟩ := List.mem_iff_getElem.1 ((H.mem_rows_iff y₂).2 hy₂)
    rcases le_total (⟨i₂, hi₂_lt⟩ : Fin H.rows.length) ⟨i₁, hi₁_lt⟩ with h21 | h12
    · simpa only [HorizontalIndexing.slice_def] using h.antitone_horizontalSlice H h21
    · have hsub : rowSlice Ξ H.rows[i₂] ⊆ rowSlice Ξ H.rows[i₁] := by
        simpa only [HorizontalIndexing.slice_def] using h.antitone_horizontalSlice H h12
      exact (Finset.eq_of_subset_of_card_le hsub hle).symm.subset
  · rw [Finset.not_nonempty_iff_eq_empty.1 (mt rowSlice_nonempty_iff.1 hy₁)]
    exact Finset.empty_subset _

/-- Slice-nesting characterization of Cartesian point sets without choosing line indexings. -/
theorem isCartesian_iff_slice_card_le_subset {F : Type*} [Nonempty F]
    {Ξ : Finset (Fin 2 → F)} :
    IsCartesian Ξ ↔
      (∀ y₁ y₂, (rowSlice Ξ y₁).card ≤ (rowSlice Ξ y₂).card → rowSlice Ξ y₁ ⊆ rowSlice Ξ y₂) ∧
      (∀ x₁ x₂, (colSlice Ξ x₁).card ≤ (colSlice Ξ x₂).card → colSlice Ξ x₁ ⊆ colSlice Ξ x₂) := by
  refine ⟨fun h ↦ ⟨fun _ _ ↦ isCartesian_rowSlice_subset_of_card_le h, fun x₁ x₂ hle ↦ ?_⟩,
    fun ⟨hrow, hcol⟩ ↦ ?_⟩
  · obtain ⟨A, hA⟩ := (isCartesian_def _).1 h
    simpa only [rowSlice_map_swapPointEmb] using isCartesian_rowSlice_subset_of_card_le
      ((isCartesian_def _).2 ⟨_, isCartesianWith_map_swapPointEmb hA⟩)
      (by simpa only [rowSlice_map_swapPointEmb] using hle)
  · obtain ⟨H⟩ := nonempty_horizontalIndexing Ξ; obtain ⟨V⟩ := nonempty_verticalIndexing Ξ
    refine (isCartesian_iff_chain_horizontal_vertical H V).2 ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
    · simpa only [HorizontalIndexing.slice_def] using hrow _ _ (H.antitone_card hab)
    · simpa only [VerticalIndexing.slice_def] using hcol _ _ (V.antitone_card hab)

/-! ### 4. Concrete witnesses over `ℚ` and `ZMod 7` -/

/-- Non-degenerate 3-point L-shape `{(0, 0), (1, 0), (0, 1)}` over `F`. -/
noncomputable def lShapePoints (F : Type*) [Zero F] [One F] : Finset (Fin 2 → F) := by
  classical exact {![0, 0], ![1, 0], ![0, 1]}

/-- Definitional formula for `lShapePoints`. -/
theorem lShapePoints_def (F : Type*) [Zero F] [One F] :
    lShapePoints F = by classical exact {![0, 0], ![1, 0], ![0, 1]} := by
  unfold lShapePoints; rfl

@[simp, grind =]
theorem mem_lShapePoints {F : Type*} [Zero F] [One F] {p : Fin 2 → F} :
    p ∈ lShapePoints F ↔ p = ![0, 0] ∨ p = ![1, 0] ∨ p = ![0, 1] := by
  classical simp [lShapePoints_def]

/-- Diagonal pair `{(0, 0), (1, 1)}` over `F`. -/
noncomputable def diagPoints (F : Type*) [Zero F] [One F] : Finset (Fin 2 → F) := by
  classical exact {![0, 0], ![1, 1]}

/-- Definitional formula for `diagPoints`. -/
theorem diagPoints_def (F : Type*) [Zero F] [One F] :
    diagPoints F = by classical exact {![0, 0], ![1, 1]} := by
  unfold diagPoints; rfl

@[simp, grind =]
theorem mem_diagPoints {F : Type*} [Zero F] [One F] {p : Fin 2 → F} :
    p ∈ diagPoints F ↔ p = ![0, 0] ∨ p = ![1, 1] := by
  classical simp [diagPoints_def]

/-- Concrete non-degenerate `HorizontalIndexing` of `lShapePoints F` over any field `F`. -/
noncomputable def lShapeHorizontalIndexing (F : Type*) [Field F] :
    HorizontalIndexing (lShapePoints F) where
  rows := [0, 1]; rows_nodup := by simp [zero_ne_one]
  mem_rows_iff y := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_yCoords, mem_lShapePoints]
    exact ⟨fun h ↦ by rcases h with rfl | rfl; exacts [⟨![0, 0], Or.inl rfl, rfl⟩,
        ⟨![0, 1], Or.inr (Or.inr rfl), rfl⟩],
      fun ⟨_, h, hy⟩ ↦ by rcases h with rfl | rfl | rfl <;> simp [← hy]⟩
  antitone_card a b hab := by
    classical
    have hr0 : rowSlice (lShapePoints F) 0 = {0, 1} := by ext x; simp [mem_rowSlice]
    have hr1 : rowSlice (lShapePoints F) 1 = {0} := by
      ext x; simp [mem_rowSlice, zero_ne_one.symm]
    fin_cases a <;> fin_cases b <;> simp_all [Finset.card_pair (zero_ne_one (α := F))]
  rowPoints := ![[0, 1], [0]]; rowPoints_nodup j := by fin_cases j <;> simp [zero_ne_one]
  mem_rowPoints_iff j x := by fin_cases j <;> simp [mem_rowSlice, zero_ne_one.symm]

/-- Concrete non-degenerate `VerticalIndexing` of `lShapePoints F` over any field `F`. -/
noncomputable def lShapeVerticalIndexing (F : Type*) [Field F] :
    VerticalIndexing (lShapePoints F) where
  cols := [0, 1]; cols_nodup := by simp [zero_ne_one]
  mem_cols_iff x := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_xCoords, mem_lShapePoints]
    exact ⟨fun h ↦ by rcases h with rfl | rfl; exacts [⟨![0, 0], Or.inl rfl, rfl⟩,
        ⟨![1, 0], Or.inr (Or.inl rfl), rfl⟩],
      fun ⟨_, h, hx⟩ ↦ by rcases h with rfl | rfl | rfl <;> simp [← hx]⟩
  antitone_card a b hab := by
    classical
    have hc0 : colSlice (lShapePoints F) 0 = {0, 1} := by ext y; simp [mem_colSlice]
    have hc1 : colSlice (lShapePoints F) 1 = {0} := by
      ext y; simp [mem_colSlice, zero_ne_one.symm]
    fin_cases a <;> fin_cases b <;> simp_all [Finset.card_pair (zero_ne_one (α := F))]
  colPoints := ![[0, 1], [0]]; colPoints_nodup i := by fin_cases i <;> simp [zero_ne_one]
  mem_colPoints_iff i y := by fin_cases i <;> simp [mem_colSlice, zero_ne_one.symm]

/-- Concrete non-degenerate `HorizontalIndexing` of `lShapePoints ℚ` in `ℚ²`. -/
noncomputable def lShapeHorizontalIndexingRat : HorizontalIndexing (lShapePoints ℚ) :=
  lShapeHorizontalIndexing ℚ

/-- Concrete non-degenerate `VerticalIndexing` of `lShapePoints ℚ` in `ℚ²`. -/
noncomputable def lShapeVerticalIndexingRat : VerticalIndexing (lShapePoints ℚ) :=
  lShapeVerticalIndexing ℚ

/-- The 3-point L-shape `{(0, 0), (1, 0), (0, 1)}` is Cartesian over any field `F`. -/
theorem isCartesian_lShape {F : Type*} [Field F] : IsCartesian (lShapePoints F) := by
  refine isCartesian_iff_rowLowerSet_eq_colLowerSet.2
    (rowLowerSet_eq_colLowerSet_of_antitone_horizontalSlice (lShapeHorizontalIndexing F) ?_)
  intro a b hab x hx; fin_cases a <;> fin_cases b
  · exact hx
  · simp only [HorizontalIndexing.slice_def, lShapeHorizontalIndexing, mem_rowSlice,
      mem_lShapePoints] at hx ⊢
    rcases hx with h | h | h; exacts [absurd (ext_point_fin_two.1 h).2 one_ne_zero,
      absurd (ext_point_fin_two.1 h).2 one_ne_zero,
      Or.inl (ext_point_fin_two.2 ⟨(ext_point_fin_two.1 h).1, rfl⟩)]
  · simp [lShapeHorizontalIndexing] at hab
  · exact hx

/-- The diagonal pair `{(0, 0), (1, 1)}` is not Cartesian over any field `F`. -/
theorem not_isCartesian_diag {F : Type*} [Field F] : ¬ IsCartesian (diagPoints F) := by
  classical
  rw [isCartesian_iff_rowLowerSet_eq_colLowerSet]
  refine rowLowerSet_ne_colLowerSet_of_rowSlice_lt ⟨![0, 0], by simp⟩ fun y hy ↦ ?_
  have hxc : 1 < (xCoords (diagPoints F)).card := Finset.one_lt_card.2
    ⟨0, mem_xCoords.2 ⟨![0, 0], by simp, rfl⟩, 1, mem_xCoords.2 ⟨![1, 1], by simp, rfl⟩,
      zero_ne_one⟩
  obtain ⟨p, hp, rfl⟩ := mem_yCoords.1 hy
  rcases mem_diagPoints.1 hp with rfl | rfl
  · have hr0 : rowSlice (diagPoints F) 0 = {0} := by ext x; simp [mem_rowSlice, zero_ne_one]
    simp [hr0, hxc]
  · have hr1 : rowSlice (diagPoints F) 1 = {1} := by
      ext x; simp [mem_rowSlice, zero_ne_one.symm]
    simp [hr1, hxc]

/-- Positive Cartesian witness over `ℚ²`: `{(0, 0), (1, 0), (0, 1)}` is Cartesian. -/
theorem isCartesian_lShape_rat : IsCartesian (lShapePoints ℚ) := isCartesian_lShape

/-- Negative Cartesian witness over `ℚ²`: `{(0, 0), (1, 1)}` is not Cartesian. -/
theorem not_isCartesian_diag_rat : ¬ IsCartesian (diagPoints ℚ) := not_isCartesian_diag

/-- Positive Cartesian witness over `(ZMod 7)²`: `{(0, 0), (1, 0), (0, 1)}` is Cartesian. -/
theorem isCartesian_lShape_zmod7 : IsCartesian (lShapePoints (ZMod 7)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; exact isCartesian_lShape

/-- Negative Cartesian witness over `(ZMod 7)²`: `{(0, 0), (1, 1)}` is not Cartesian. -/
theorem not_isCartesian_diag_zmod7 : ¬ IsCartesian (diagPoints (ZMod 7)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩; exact not_isCartesian_diag

end Papers.arxiv_1001_1186
