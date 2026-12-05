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

public import Papers.arxiv_1003_2493.CartesianAndTowerSets
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Generalized Tower, Quasi-Tower, and Derived Tower Sets

This module formalizes Section 3 of Tian Dong, Xiaoying Wang, Shugong Zhang, and Peng Li,
*Bivariate Quasi-Tower Sets and Their Associated Lagrange Interpolation Bases*
(`arXiv:1003.2493v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1003_2493.IsGeneralizedXTowerSet`,
  `Papers.arxiv_1003_2493.IsGeneralizedYTowerSet`:
  generalized `x`-tower and `y`-tower point sets (Section 3, Definition 2).
* `Papers.arxiv_1003_2493.IsQuasiXTowerSet`, `Papers.arxiv_1003_2493.IsQuasiYTowerSet`,
  `Papers.arxiv_1003_2493.IsQuasiTowerSet`:
  quasi-`x`-tower (`IsGeneralizedXTowerSet Ξ ∧ ¬ IsXTowerSet Ξ`), quasi-`y`-tower, and
  quasi-tower sets (Section 3, Definition 3).
* `Papers.arxiv_1003_2493.IsDerivedXTowerBase`, `Papers.arxiv_1003_2493.IsDerivedYTowerBase`,
  `Papers.arxiv_1003_2493.isXTowerSet_union_of_isQuasiXTowerSet`,
  `Papers.arxiv_1003_2493.isYTowerSet_union_of_isQuasiYTowerSet`,
  `Papers.arxiv_1003_2493.exists_isDerivedXTowerBase_of_isQuasiXTowerSet`,
  `Papers.arxiv_1003_2493.exists_isDerivedYTowerBase_of_isQuasiYTowerSet`:
  Propositions 3 and 4 constructing derived tower sets by adjoining a horizontal or vertical base
  line `B`, and unconditional existence of at least one derived tower base over any carrier `F`.
* `Papers.arxiv_1003_2493.infinite_derivedXTowerSet_of_isQuasiXTowerSet`,
  `Papers.arxiv_1003_2493.infinite_derivedYTowerSet_of_isQuasiYTowerSet`:
  Corollary 5 over infinite fields `[Infinite F]` (repaired from the source statement over
  arbitrary fields; see `finiteFieldCounterexample` over `ZMod 3`).
* `Papers.arxiv_1003_2493.exampleXi`, `Papers.arxiv_1003_2493.exampleB`:
  the 21-point quasi-`x`-tower set and 13-point base set from Example 1.
* `Papers.arxiv_1003_2493.isQuasiXTowerSet_iff_not_subset_topHorizSlice`,
  `Papers.arxiv_1003_2493.IsQuasiTowerSet.not_isCartesianSet`:
  the relationship between quasi-tower sets and Cartesian sets (Proposition 6).

## Source correspondence

* Section 3 (lines 340–483):
  - Definition 2: `IsGeneralizedXTowerSet`, `IsGeneralizedYTowerSet`,
    `IsXTowerSet.isGeneralizedXTowerSet`, `IsYTowerSet.isGeneralizedYTowerSet`.
  - Definition 3: `IsQuasiXTowerSet`, `IsQuasiYTowerSet`, `IsQuasiTowerSet`,
    `isQuasiXTowerSet_swapFinset_iff`.
  - Propositions 3 & 4: `IsDerivedXTowerBase`, `IsDerivedYTowerBase`,
    `isXTowerSet_union_of_isQuasiXTowerSet`, `isXTowerSet_union_of_isQuasiXTowerSet_ssub`,
    `isYTowerSet_union_of_isQuasiYTowerSet`, `isYTowerSet_union_of_isQuasiYTowerSet_ssub`,
    `exists_isDerivedXTowerBase_of_isQuasiXTowerSet`,
    `exists_isDerivedYTowerBase_of_isQuasiYTowerSet`.
  - Corollary 5: `infinite_derivedXTowerSet_of_isQuasiXTowerSet`,
    `infinite_derivedYTowerSet_of_isQuasiYTowerSet`, `finiteFieldCounterexample`.
  - Example 1: `exampleXi`, `exampleB`, `isQuasiXTowerSet_exampleXi`,
    `isXTowerSet_exampleXi_union_B`.
  - Proposition 6 (lines 470–482): `isQuasiXTowerSet_iff_not_subset_topHorizSlice`,
    `IsQuasiTowerSet.not_isCartesianSet`, `IsCartesianSet.not_isQuasiTowerSet`.

## Formalization notes

* Corollary 5 (`DWZL2010.tex:434–437`; see `Papers/arxiv_1003_2493/README.md`,
  `## Formalization Notes`) states that every quasi-tower set admits infinitely many derived tower
  sets over an arbitrary field `𝔽`. Over `ZMod 3`, the quasi-`x`-tower set
  `finiteFieldCounterexample = {(0,0), (1,0), (2,1)}` already uses all three field elements in
  `abscissae`, so no disjoint horizontal base `B` can satisfy `abscissae Ξ ⊂ abscissae B`
  (`not_exists_strict_derivedXTowerBase_finiteFieldCounterexample`), and only finitely many derived
  tower sets exist (`finite_derivedXTowerSet_finiteFieldCounterexample`). The result holds over
  `[Infinite F]`.
-/

@[expose] public section

namespace Papers.arxiv_1003_2493

section QuasiTowerSets

variable {F : Type*}

/-! ### Generalized Tower and Quasi-Tower Sets (Definitions 2 and 3) -/

/-- A nonempty finite point set `Ξ` is a generalized `x`-tower set if its horizontal slice
cardinalities are strictly decreasing (`m_0 > m_1 > ⋯ > m_ν ≥ 0`). -/
def IsGeneralizedXTowerSet (Ξ : Finset (Fin 2 → F)) : Prop :=
  Ξ.Nonempty ∧ (rowCardList Ξ).IsChain (· > ·)

/-- A nonempty finite point set `Ξ` is a generalized `y`-tower set if its vertical slice
cardinalities are strictly decreasing (`n_0 > n_1 > ⋯ > n_λ ≥ 0`). -/
def IsGeneralizedYTowerSet (Ξ : Finset (Fin 2 → F)) : Prop :=
  Ξ.Nonempty ∧ (colCardList Ξ).IsChain (· > ·)

@[simp, grind =]
theorem isGeneralizedXTowerSet_iff {Ξ : Finset (Fin 2 → F)} :
    IsGeneralizedXTowerSet Ξ ↔ Ξ.Nonempty ∧ (rowCardList Ξ).IsChain (· > ·) := Iff.rfl

@[simp, grind =]
theorem isGeneralizedYTowerSet_iff {Ξ : Finset (Fin 2 → F)} :
    IsGeneralizedYTowerSet Ξ ↔ Ξ.Nonempty ∧ (colCardList Ξ).IsChain (· > ·) := Iff.rfl

theorem isGeneralizedXTowerSet_swapFinset_iff {Ξ : Finset (Fin 2 → F)} :
    IsGeneralizedXTowerSet (swapFinset Ξ) ↔ IsGeneralizedYTowerSet Ξ := by
  simp [IsGeneralizedXTowerSet, IsGeneralizedYTowerSet]

theorem isGeneralizedYTowerSet_swapFinset_iff {Ξ : Finset (Fin 2 → F)} :
    IsGeneralizedYTowerSet (swapFinset Ξ) ↔ IsGeneralizedXTowerSet Ξ := by
  rw [← isGeneralizedXTowerSet_swapFinset_iff, swapFinset_swapFinset]

theorem isGeneralizedXTowerSet_iff_strictAnti {Ξ : Finset (Fin 2 → F)} (hc : HorizLineCover Ξ) :
    IsGeneralizedXTowerSet Ξ ↔ Ξ.Nonempty ∧ StrictAnti (fun j ↦ (hc.H j).card) := by
  rw [isGeneralizedXTowerSet_iff, ← hc.ofFn_card_H, List.isChain_iff_pairwise, List.pairwise_ofFn]
  exact and_congr_right fun _ ↦ ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h hij⟩

theorem isGeneralizedYTowerSet_iff_strictAnti {Ξ : Finset (Fin 2 → F)} (vc : VertLineCover Ξ) :
    IsGeneralizedYTowerSet Ξ ↔ Ξ.Nonempty ∧ StrictAnti (fun i ↦ (vc.V i).card) := by
  rw [← isGeneralizedXTowerSet_swapFinset_iff,
    isGeneralizedXTowerSet_iff_strictAnti vc.toSwapHoriz, swapFinset_nonempty]
  refine and_congr_right fun _ ↦ ?_
  have hcard : (ordinates (swapFinset Ξ)).card = (abscissae Ξ).card :=
    congrArg Finset.card (ordinates_swapFinset Ξ)
  have hEq (k : Fin (abscissae Ξ).card) :
      vc.toSwapHoriz.H (Fin.cast hcard.symm k) = vc.V k := by
    rw [HorizLineCover.H_def, VertLineCover.V_def]
    change horizSlice (swapFinset Ξ) (vc.x (Fin.cast hcard (Fin.cast hcard.symm k))) = _
    rw [horizSlice_swapFinset, Fin.cast_cast, Fin.cast_refl]; rfl
  have hEq' (k : Fin (ordinates (swapFinset Ξ)).card) :
      vc.toSwapHoriz.H k = vc.V (Fin.cast hcard k) := by
    rw [HorizLineCover.H_def, VertLineCover.V_def]
    change horizSlice (swapFinset Ξ) (vc.x (Fin.cast hcard k)) = _
    rw [horizSlice_swapFinset]
  constructor
  · intro h i j hij
    have hij' : Fin.cast hcard.symm i < Fin.cast hcard.symm j := by
      rw [Fin.lt_def] at hij ⊢; simpa using hij
    have hlt := h hij'
    dsimp only at hlt ⊢
    rwa [hEq i, hEq j] at hlt
  · intro h i j hij
    have hij' : Fin.cast hcard i < Fin.cast hcard j := by
      rw [Fin.lt_def] at hij ⊢; simpa using hij
    have hlt := h hij'
    dsimp only at hlt ⊢
    rwa [← hEq' i, ← hEq' j] at hlt

theorem IsXTowerSet.isGeneralizedXTowerSet {Ξ : Finset (Fin 2 → F)} (h : IsXTowerSet Ξ) :
    IsGeneralizedXTowerSet Ξ :=
  ⟨h.1, h.2.1⟩

theorem IsYTowerSet.isGeneralizedYTowerSet {Ξ : Finset (Fin 2 → F)} (h : IsYTowerSet Ξ) :
    IsGeneralizedYTowerSet Ξ :=
  ⟨h.1, h.2.1⟩

/-- A point set `Ξ` is a quasi-`x`-tower set if it is a generalized `x`-tower set that is not an
`x`-tower set. -/
def IsQuasiXTowerSet (Ξ : Finset (Fin 2 → F)) : Prop :=
  IsGeneralizedXTowerSet Ξ ∧ ¬ IsXTowerSet Ξ

/-- A point set `Ξ` is a quasi-`y`-tower set if it is a generalized `y`-tower set that is not a
`y`-tower set. -/
def IsQuasiYTowerSet (Ξ : Finset (Fin 2 → F)) : Prop :=
  IsGeneralizedYTowerSet Ξ ∧ ¬ IsYTowerSet Ξ

/-- A point set `Ξ` is a quasi-tower set if it is a quasi-`x`-tower set or a quasi-`y`-tower
set. -/
def IsQuasiTowerSet (Ξ : Finset (Fin 2 → F)) : Prop :=
  IsQuasiXTowerSet Ξ ∨ IsQuasiYTowerSet Ξ

@[simp, grind =]
theorem isQuasiXTowerSet_iff {Ξ : Finset (Fin 2 → F)} :
    IsQuasiXTowerSet Ξ ↔ IsGeneralizedXTowerSet Ξ ∧ ¬ IsXTowerSet Ξ := Iff.rfl

@[simp, grind =]
theorem isQuasiYTowerSet_iff {Ξ : Finset (Fin 2 → F)} :
    IsQuasiYTowerSet Ξ ↔ IsGeneralizedYTowerSet Ξ ∧ ¬ IsYTowerSet Ξ := Iff.rfl

@[simp, grind =]
theorem isQuasiTowerSet_iff {Ξ : Finset (Fin 2 → F)} :
    IsQuasiTowerSet Ξ ↔ IsQuasiXTowerSet Ξ ∨ IsQuasiYTowerSet Ξ := Iff.rfl

theorem isQuasiXTowerSet_swapFinset_iff {Ξ : Finset (Fin 2 → F)} :
    IsQuasiXTowerSet (swapFinset Ξ) ↔ IsQuasiYTowerSet Ξ := by
  simp [IsQuasiXTowerSet, IsQuasiYTowerSet]

theorem isQuasiYTowerSet_swapFinset_iff {Ξ : Finset (Fin 2 → F)} :
    IsQuasiYTowerSet (swapFinset Ξ) ↔ IsQuasiXTowerSet Ξ := by
  rw [← isQuasiXTowerSet_swapFinset_iff, swapFinset_swapFinset]

theorem isQuasiTowerSet_swapFinset_iff {Ξ : Finset (Fin 2 → F)} :
    IsQuasiTowerSet (swapFinset Ξ) ↔ IsQuasiTowerSet Ξ := by
  simp [IsQuasiTowerSet, or_comm]

theorem IsQuasiXTowerSet.nonempty {Ξ : Finset (Fin 2 → F)} (h : IsQuasiXTowerSet Ξ) : Ξ.Nonempty :=
  h.1.1

theorem IsQuasiYTowerSet.nonempty {Ξ : Finset (Fin 2 → F)} (h : IsQuasiYTowerSet Ξ) : Ξ.Nonempty :=
  h.1.1

theorem IsQuasiTowerSet.nonempty {Ξ : Finset (Fin 2 → F)} (h : IsQuasiTowerSet Ξ) : Ξ.Nonempty :=
  h.elim IsQuasiXTowerSet.nonempty IsQuasiYTowerSet.nonempty

/-! ### Characterization via Top Slice Inclusion & Cartesian Disjointness -/

/-- `Ξ` is a quasi-`x`-tower set if and only if `Ξ` is a generalized `x`-tower set and there
exists a point `ξ ∈ Ξ` whose abscissa does not lie in `H_0(Ξ)`. -/
theorem isQuasiXTowerSet_iff_not_subset_topHorizSlice {Ξ : Finset (Fin 2 → F)} :
    IsQuasiXTowerSet Ξ ↔
      IsGeneralizedXTowerSet Ξ ∧
        ∃ c : HorizLineCover Ξ, ∃ h0 : 0 < (ordinates Ξ).card, ∃ p ∈ Ξ, p 0 ∉ c.H ⟨0, h0⟩ := by
  constructor
  · rintro ⟨hg, hnot⟩
    obtain ⟨c⟩ := instNonemptyHorizLineCover Ξ
    have h0 : 0 < (ordinates Ξ).card := Finset.card_pos.mpr (ordinates_nonempty_iff.mpr hg.1)
    have hnot_sub : ¬ ∀ j : Fin (ordinates Ξ).card, c.H j ⊆ c.H ⟨0, h0⟩ := by
      intro hall
      apply hnot
      rw [isXTowerSet_iff_exists_cover]
      exact ⟨hg.1, c, h0, (isGeneralizedXTowerSet_iff_strictAnti c).mp hg |>.2, hall⟩
    push Not at hnot_sub
    obtain ⟨j, hj⟩ := hnot_sub
    obtain ⟨x, hxH, hxn⟩ := Finset.not_subset.mp hj
    exact ⟨hg, c, h0, mkPt x (c.y j), mem_horizSlice.mp hxH, hxn⟩
  · rintro ⟨hg, c, h0, p, hp, hpnot⟩
    refine ⟨hg, fun htower ↦ ?_⟩
    have hp1 : p 1 ∈ Finset.univ.map c.y := by
      rw [c.map_y]; exact mem_ordinates.mpr ⟨p, hp, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hp1
    have hpH : p 0 ∈ c.H j := by
      rw [HorizLineCover.H_def, mem_horizSlice, hj, mkPt_eta]; exact hp
    exact hpnot (htower.2.2 c h0 j hpH)

/-- `Ξ` is a quasi-`y`-tower set if and only if `Ξ` is a generalized `y`-tower set and there
exists a point `ξ ∈ Ξ` whose ordinate does not lie in `V_0(Ξ)`. -/
theorem isQuasiYTowerSet_iff_not_subset_topVertSlice {Ξ : Finset (Fin 2 → F)} :
    IsQuasiYTowerSet Ξ ↔
      IsGeneralizedYTowerSet Ξ ∧
        ∃ c : VertLineCover Ξ, ∃ h0 : 0 < (abscissae Ξ).card, ∃ p ∈ Ξ, p 1 ∉ c.V ⟨0, h0⟩ := by
  rw [← isQuasiXTowerSet_swapFinset_iff, isQuasiXTowerSet_iff_not_subset_topHorizSlice,
    isGeneralizedXTowerSet_swapFinset_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨c, h0, p, hp, hpnot⟩
    have hcard : (ordinates (swapFinset Ξ)).card = (abscissae Ξ).card :=
      congrArg Finset.card (ordinates_swapFinset Ξ)
    have h0' : 0 < (abscissae Ξ).card := hcard ▸ h0
    let vc : VertLineCover Ξ :=
      { x := (Fin.castOrderIso hcard.symm).toEquiv.toEmbedding.trans c.y
        map_x := by
          ext z
          have hy := Finset.ext_iff.mp c.map_y z
          simp only [Finset.mem_map, Finset.mem_univ, true_and, ordinates_swapFinset] at hy ⊢
          rw [← hy]
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨k, hk⟩ ↦ ⟨Fin.cast hcard k, by simpa using hk⟩⟩
        antitone_card := by
          intro i₁ i₂ hij
          dsimp only
          rw [Function.Embedding.trans_apply, Function.Embedding.trans_apply,
            ← horizSlice_swapFinset Ξ _, ← horizSlice_swapFinset Ξ _]
          exact c.antitone_card (Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hij)) }
    have hV0 : vc.V ⟨0, h0'⟩ = c.H ⟨0, h0⟩ := by
      rw [VertLineCover.V_def, HorizLineCover.H_def, ← horizSlice_swapFinset]
      rfl
    refine ⟨vc, h0', swapPt p, mem_swapFinset.mp (by simpa using hp), ?_⟩
    simpa [hV0] using hpnot
  · rintro ⟨vc, h0, p, hp, hpnot⟩
    have hcard : (ordinates (swapFinset Ξ)).card = (abscissae Ξ).card :=
      congrArg Finset.card (ordinates_swapFinset Ξ)
    have h0' : 0 < (ordinates (swapFinset Ξ)).card := hcard.symm ▸ h0
    refine ⟨vc.toSwapHoriz, h0', swapPt p, mem_swapFinset.mpr (by simpa using hp), ?_⟩
    have hH0 : vc.toSwapHoriz.H ⟨0, h0'⟩ = vc.V ⟨0, h0⟩ := by
      rw [HorizLineCover.H_def, VertLineCover.V_def]
      change horizSlice (swapFinset Ξ) (vc.x (Fin.cast hcard ⟨0, h0'⟩)) = _
      rw [horizSlice_swapFinset]; rfl
    simpa [hH0] using hpnot

/-- Every quasi-tower set is disjoint from the class of Cartesian point sets. -/
theorem IsQuasiTowerSet.not_isCartesianSet {Ξ : Finset (Fin 2 → F)} (h : IsQuasiTowerSet Ξ) :
    ¬ IsCartesianSet Ξ := by
  intro hcart
  rcases h with hqx | hqy
  · obtain ⟨_, c, h0, p, hp, hpnot⟩ := isQuasiXTowerSet_iff_not_subset_topHorizSlice.mp hqx
    have hanti := (isCartesianSet_iff_antitone_H c).mp hcart
    have hp1 : p 1 ∈ Finset.univ.map c.y := by
      rw [c.map_y]; exact mem_ordinates.mpr ⟨p, hp, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hp1
    have hpH : p 0 ∈ c.H j := by
      rw [HorizLineCover.H_def, mem_horizSlice, hj, mkPt_eta]; exact hp
    exact hpnot (hanti (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1)) hpH)
  · rw [← isCartesianSet_swapFinset_iff] at hcart
    rw [← isQuasiXTowerSet_swapFinset_iff] at hqy
    obtain ⟨_, c, h0, p, hp, hpnot⟩ := isQuasiXTowerSet_iff_not_subset_topHorizSlice.mp hqy
    have hanti := (isCartesianSet_iff_antitone_H c).mp hcart
    have hp1 : p 1 ∈ Finset.univ.map c.y := by
      rw [c.map_y]; exact mem_ordinates.mpr ⟨p, hp, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hp1
    have hpH : p 0 ∈ c.H j := by
      rw [HorizLineCover.H_def, mem_horizSlice, hj, mkPt_eta]; exact hp
    exact hpnot (hanti (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1)) hpH)

/-- Conversely, no Cartesian set is a quasi-tower set. -/
theorem IsCartesianSet.not_isQuasiTowerSet {Ξ : Finset (Fin 2 → F)} (h : IsCartesianSet Ξ) :
    ¬ IsQuasiTowerSet Ξ :=
  fun hqt ↦ hqt.not_isCartesianSet h

/-! ### Derived Tower Sets (Propositions 3 and 4, Corollary 5) -/

/-- `B` is a horizontal derived-tower base set for `Ξ`: `B` is nonempty, disjoint from `Ξ`, lies
on a single horizontal line `Y = y_B` (`ordinates B = {y_B}`), and satisfies
`abscissae Ξ ⊆ abscissae B`. Note that for a quasi-`x`-tower set `Ξ`, `abscissae Ξ` strictly
contains `H_0(Ξ)` (so `abscissae Ξ ⊆ abscissae B` already forces `|H_0(B)| > |H_0(Ξ)|`). -/
def IsDerivedXTowerBase (Ξ B : Finset (Fin 2 → F)) : Prop :=
  B.Nonempty ∧ Disjoint Ξ B ∧ (∃ yB : F, ordinates B = {yB}) ∧ abscissae Ξ ⊆ abscissae B

/-- `B` is a vertical derived-tower base set for `Ξ`: `B` is nonempty, disjoint from `Ξ`, lies on
a single vertical line `X = x_B` (`abscissae B = {x_B}`), and satisfies
`ordinates Ξ ⊆ ordinates B`. -/
def IsDerivedYTowerBase (Ξ B : Finset (Fin 2 → F)) : Prop :=
  B.Nonempty ∧ Disjoint Ξ B ∧ (∃ xB : F, abscissae B = {xB}) ∧ ordinates Ξ ⊆ ordinates B

@[simp]
theorem isDerivedXTowerBase_swapFinset_iff {Ξ B : Finset (Fin 2 → F)} :
    IsDerivedXTowerBase (swapFinset Ξ) (swapFinset B) ↔ IsDerivedYTowerBase Ξ B := by
  simp only [IsDerivedXTowerBase, IsDerivedYTowerBase, swapFinset_nonempty, ordinates_swapFinset,
    abscissae_swapFinset]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h p hpΞ hpB
    have hpΞ' : swapPt p ∈ swapFinset Ξ := by simpa using hpΞ
    have hpB' : swapPt p ∈ swapFinset B := by simpa using hpB
    exact h hpΞ' hpB'
  · intro h p hpΞ hpB
    exact h (mem_swapFinset.mp hpΞ) (mem_swapFinset.mp hpB)

/-- If `Ξ` is a quasi-`x`-tower set and `B` is a horizontal derived-tower base for `Ξ`
(`Disjoint Ξ B`, `ordinates B = {yB}`, `abscissae Ξ ⊆ abscissae B`), then `Ξ ∪ B` is an
`x`-tower set. -/
theorem isXTowerSet_union_of_isQuasiXTowerSet [DecidableEq (Fin 2 → F)]
    {Ξ B : Finset (Fin 2 → F)} (hΞ : IsQuasiXTowerSet Ξ) (hB : IsDerivedXTowerBase Ξ B) :
    IsXTowerSet (Ξ ∪ B) := by
  classical
  obtain ⟨hBne, hdisj, ⟨yB, hordB⟩, hsub⟩ := hB
  obtain ⟨_, c₀, h0₀, p₀, hp₀, hp₀_not⟩ :=
    isQuasiXTowerSet_iff_not_subset_topHorizSlice.mp hΞ
  have hsub_top_strict : ∀ j : Fin (ordinates Ξ).card, c₀.H j ⊂ abscissae B := by
    intro j
    have hj_le : (c₀.H j).card ≤ (c₀.H ⟨0, h0₀⟩).card :=
      c₀.antitone_card (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1))
    have hH0_ss_abs : c₀.H ⟨0, h0₀⟩ ⊂ abscissae Ξ := by
      refine ⟨horizSlice_subset_abscissae Ξ (c₀.y ⟨0, h0₀⟩), fun hsup ↦ ?_⟩
      exact hp₀_not (hsup (mem_abscissae.mpr ⟨p₀, hp₀, rfl⟩))
    have hlt_abs : (c₀.H ⟨0, h0₀⟩).card < (abscissae Ξ).card := Finset.card_lt_card hH0_ss_abs
    have hle_B : (abscissae Ξ).card ≤ (abscissae B).card := Finset.card_le_card hsub
    have hsub_jB : c₀.H j ⊆ abscissae B :=
      (horizSlice_subset_abscissae Ξ (c₀.y j)).trans hsub
    exact Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub_jB, fun heq ↦ by rw [heq] at hj_le; omega⟩
  have hyB_notin : yB ∉ ordinates Ξ := by
    intro hyB
    obtain ⟨p, hpΞ, hp1⟩ := mem_ordinates.mp hyB
    have hxB : p 0 ∈ abscissae B := hsub (mem_abscissae.mpr ⟨p, hpΞ, rfl⟩)
    obtain ⟨q, hqB, hq0⟩ := mem_abscissae.mp hxB
    have hq1 : q 1 ∈ ordinates B := mem_ordinates.mpr ⟨q, hqB, rfl⟩
    rw [hordB, Finset.mem_singleton] at hq1
    have hpq : p = q := by rw [← mkPt_eta p, ← mkPt_eta q, hp1, hq1, hq0]
    exact Finset.disjoint_left.mp hdisj hpΞ (hpq ▸ hqB)
  have hord_union : ordinates (Ξ ∪ B) = insert yB (ordinates Ξ) := by
    ext y
    simp only [mem_ordinates, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨p, hpΞ | hpB, rfl⟩
      · exact Or.inr ⟨p, hpΞ, rfl⟩
      · left
        have hp1 : p 1 ∈ ordinates B := mem_ordinates.mpr ⟨p, hpB, rfl⟩
        rwa [hordB, Finset.mem_singleton] at hp1
    · rintro (rfl | ⟨p, hpΞ, rfl⟩)
      · have hyB : y ∈ ordinates B := hordB ▸ Finset.mem_singleton_self y
        obtain ⟨p, hpB, hp1⟩ := mem_ordinates.mp hyB
        exact ⟨p, Or.inr hpB, hp1⟩
      · exact ⟨p, Or.inl hpΞ, rfl⟩
  have hcard_union : (ordinates (Ξ ∪ B)).card = (ordinates Ξ).card + 1 := by
    rw [hord_union, Finset.card_insert_of_notMem hyB_notin]
  obtain ⟨cΞ⟩ := instNonemptyHorizLineCover Ξ
  have h0Ξ : 0 < (ordinates Ξ).card :=
    Finset.card_pos.mpr (ordinates_nonempty_iff.mpr hΞ.nonempty)
  have hstrictΞ : StrictAnti (fun j ↦ (cΞ.H j).card) :=
    ((isGeneralizedXTowerSet_iff_strictAnti cΞ).mp hΞ.1).2
  have hslice_yB : horizSlice (Ξ ∪ B) yB = abscissae B := by
    ext x
    simp only [mem_horizSlice, Finset.mem_union, mem_abscissae]
    constructor
    · rintro (hΞ' | hB')
      · exact absurd (mem_ordinates.mpr ⟨mkPt x yB, hΞ', rfl⟩) hyB_notin
      · exact ⟨mkPt x yB, hB', rfl⟩
    · rintro ⟨p, hpB, rfl⟩
      have hp1 : p 1 ∈ ordinates B := mem_ordinates.mpr ⟨p, hpB, rfl⟩
      rw [hordB, Finset.mem_singleton] at hp1
      exact Or.inr (by rwa [← hp1, mkPt_eta])
  have hslice_old (y : F) (hy : y ≠ yB) : horizSlice (Ξ ∪ B) y = horizSlice Ξ y := by
    ext x
    simp only [mem_horizSlice, Finset.mem_union]
    constructor
    · rintro (hΞ' | hB')
      · exact hΞ'
      · have hy1 : y ∈ ordinates B := mem_ordinates.mpr ⟨mkPt x y, hB', rfl⟩
        rw [hordB, Finset.mem_singleton] at hy1
        exact absurd hy1 hy
    · exact Or.inl
  have hyΞ_ne (j : Fin (ordinates Ξ).card) : cΞ.y j ≠ yB :=
    fun heq ↦ hyB_notin (heq ▸ cΞ.y_mem_ordinates j)
  let yFun : Fin ((ordinates Ξ).card + 1) ↪ F :=
    { toFun := Fin.cases yB cΞ.y
      inj' := by
        intro i j hij
        refine Fin.cases (fun j hij ↦ ?_) (fun i' j hij ↦ ?_) i j hij
        · refine Fin.cases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j hij
          exact absurd hij.symm (hyΞ_ne j')
        · refine Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j hij
          · exact absurd hij (hyΞ_ne i')
          · exact congrArg Fin.succ (cΞ.y.injective hij) }
  let yCover : Fin (ordinates (Ξ ∪ B)).card ↪ F :=
    (Fin.castOrderIso hcard_union).toEquiv.toEmbedding.trans yFun
  have hyCover_zero {k : Fin (ordinates (Ξ ∪ B)).card} (hk : k.1 = 0) :
      yCover k = yB := by
    have heq : (Fin.castOrderIso hcard_union).toEquiv k = 0 := Fin.ext hk
    change yFun ((Fin.castOrderIso hcard_union).toEquiv k) = yB
    rw [heq]; rfl
  have hyCover_succ {k : Fin (ordinates (Ξ ∪ B)).card} (hk : 0 < k.1) :
      yCover k = cΞ.y ⟨k.1 - 1, by omega⟩ := by
    have hk' : (Fin.castOrderIso hcard_union).toEquiv k = Fin.succ ⟨k.1 - 1, by omega⟩ :=
      Fin.ext (by change k.1 = (k.1 - 1) + 1; omega)
    change yFun ((Fin.castOrderIso hcard_union).toEquiv k) = cΞ.y ⟨k.1 - 1, by omega⟩
    rw [hk']; rfl
  have hcard_lt (j : Fin (ordinates Ξ).card) :
      (horizSlice (Ξ ∪ B) (cΞ.y j)).card < (horizSlice (Ξ ∪ B) yB).card := by
    rw [hslice_old (cΞ.y j) (hyΞ_ne j), hslice_yB]
    have hmemj : cΞ.y j ∈ Finset.univ.map c₀.y := by
      rw [c₀.map_y]; exact cΞ.y_mem_ordinates j
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hmemj
    have hss := hsub_top_strict k
    rw [HorizLineCover.H_def, hk] at hss
    exact Finset.card_lt_card hss
  let c : HorizLineCover (Ξ ∪ B) :=
    { y := yCover
      map_y := by
        ext z
        rw [Finset.mem_map]
        have hmem_iff := Finset.ext_iff.mp hord_union z
        rw [hmem_iff, Finset.mem_insert]
        simp only [Finset.mem_univ, true_and]
        constructor
        · rintro ⟨k, rfl⟩
          by_cases hk0 : k.1 = 0
          · rw [hyCover_zero hk0]; exact Or.inl rfl
          · rw [hyCover_succ (Nat.pos_of_ne_zero hk0)]
            exact Or.inr (cΞ.y_mem_ordinates _)
        · rintro (rfl | hz)
          · exact ⟨⟨0, by omega⟩, hyCover_zero rfl⟩
          · rw [← cΞ.map_y] at hz
            obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
            exact ⟨⟨j.1 + 1, by omega⟩, hyCover_succ (k := ⟨j.1 + 1, by omega⟩) (Nat.succ_pos _)⟩
      antitone_card := by
        intro i j hij
        change (horizSlice (Ξ ∪ B) (yCover j)).card ≤ (horizSlice (Ξ ∪ B) (yCover i)).card
        by_cases hi0 : i.1 = 0
        · rw [hyCover_zero hi0]
          by_cases hj0 : j.1 = 0
          · rw [hyCover_zero hj0]
          · rw [hyCover_succ (Nat.pos_of_ne_zero hj0)]
            exact (hcard_lt _).le
        · have hjpos : 0 < j.1 := by
            have := Fin.le_iff_val_le_val.mp hij; omega
          rw [hyCover_succ (Nat.pos_of_ne_zero hi0), hyCover_succ hjpos,
            hslice_old _ (hyΞ_ne _), hslice_old _ (hyΞ_ne _)]
          exact cΞ.antitone_card (Fin.le_iff_val_le_val.mpr (by change i.1 - 1 ≤ j.1 - 1; omega)) }
  have hstrict_c : StrictAnti (fun j ↦ (c.H j).card) := by
    intro i j hij
    change (horizSlice (Ξ ∪ B) (yCover j)).card < (horizSlice (Ξ ∪ B) (yCover i)).card
    have hjpos : 0 < j.1 := by rw [Fin.lt_def] at hij; change i.1 < j.1 at hij; omega
    by_cases hi0 : i.1 = 0
    · rw [hyCover_zero hi0, hyCover_succ hjpos]
      exact hcard_lt _
    · rw [hyCover_succ (Nat.pos_of_ne_zero hi0), hyCover_succ hjpos,
        hslice_old _ (hyΞ_ne _), hslice_old _ (hyΞ_ne _)]
      exact hstrictΞ (Fin.lt_def.mpr (by
        rw [Fin.lt_def] at hij
        change i.1 - 1 < j.1 - 1
        omega))
  rw [isXTowerSet_iff_exists_cover]
  refine ⟨Finset.Nonempty.inr hBne, c, by omega, hstrict_c, fun j ↦ ?_⟩
  change horizSlice (Ξ ∪ B) (yCover j) ⊆ horizSlice (Ξ ∪ B) (yCover ⟨0, by omega⟩)
  by_cases hj0 : j.1 = 0
  · rw [hyCover_zero hj0, hyCover_zero (k := ⟨0, by omega⟩) rfl]
  · rw [hyCover_zero (k := ⟨0, by omega⟩) rfl, hyCover_succ (Nat.pos_of_ne_zero hj0),
      hslice_yB, hslice_old _ (hyΞ_ne _)]
    exact (horizSlice_subset_abscissae Ξ _).trans hsub

/-- Adjoining a disjoint horizontal base `B` with strict abscissa inclusion
`abscissae Ξ ⊂ abscissae B` turns a quasi-`x`-tower set `Ξ` into an `x`-tower set. -/
theorem isXTowerSet_union_of_isQuasiXTowerSet_ssub [DecidableEq (Fin 2 → F)]
    {Ξ B : Finset (Fin 2 → F)} (hΞ : IsQuasiXTowerSet Ξ)
    (hBne : B.Nonempty) (hdisj : Disjoint Ξ B) (yB : F) (hordB : ordinates B = {yB})
    (hssub : abscissae Ξ ⊂ abscissae B) : IsXTowerSet (Ξ ∪ B) :=
  isXTowerSet_union_of_isQuasiXTowerSet hΞ ⟨hBne, hdisj, ⟨yB, hordB⟩, hssub.1⟩

/-- If `Ξ` is a quasi-`y`-tower set and `B` is a vertical derived-tower base for `Ξ`, then
`Ξ ∪ B` is a `y`-tower set. -/
theorem isYTowerSet_union_of_isQuasiYTowerSet [DecidableEq (Fin 2 → F)]
    {Ξ B : Finset (Fin 2 → F)} (hΞ : IsQuasiYTowerSet Ξ) (hB : IsDerivedYTowerBase Ξ B) :
    IsYTowerSet (Ξ ∪ B) := by
  rw [← isXTowerSet_swapFinset_iff]
  have hswap : swapFinset (Ξ ∪ B) = swapFinset Ξ ∪ swapFinset B := by
    ext p; simp [Finset.mem_union]
  rw [hswap]
  exact isXTowerSet_union_of_isQuasiXTowerSet (isQuasiXTowerSet_swapFinset_iff.mpr hΞ)
    (isDerivedXTowerBase_swapFinset_iff.mpr hB)

/-- Adjoining a disjoint vertical base `B` with strict ordinate inclusion
`ordinates Ξ ⊂ ordinates B` turns a quasi-`y`-tower set `Ξ` into a `y`-tower set. -/
theorem isYTowerSet_union_of_isQuasiYTowerSet_ssub [DecidableEq (Fin 2 → F)]
    {Ξ B : Finset (Fin 2 → F)} (hΞ : IsQuasiYTowerSet Ξ)
    (hBne : B.Nonempty) (hdisj : Disjoint Ξ B) (xB : F) (habsB : abscissae B = {xB})
    (hssub : ordinates Ξ ⊂ ordinates B) : IsYTowerSet (Ξ ∪ B) :=
  isYTowerSet_union_of_isQuasiYTowerSet hΞ ⟨hBne, hdisj, ⟨xB, habsB⟩, hssub.1⟩

/-- Every quasi-`x`-tower set `Ξ` over any carrier `F` (even finite) admits a horizontal
derived-tower base `B` with `abscissae B = abscissae Ξ`, since
`(ordinates Ξ).card ≤ |H_0(Ξ)| < (abscissae Ξ).card` guarantees an unused ordinate in
`abscissae Ξ \ ordinates Ξ`. -/
theorem exists_isDerivedXTowerBase_of_isQuasiXTowerSet {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsQuasiXTowerSet Ξ) :
    ∃ (B : Finset (Fin 2 → F)) (yB : F),
      IsDerivedXTowerBase Ξ B ∧ ordinates B = {yB} ∧ abscissae B = abscissae Ξ := by
  classical
  obtain ⟨hgen, c, h0, p₀, hp₀, hp₀not⟩ := isQuasiXTowerSet_iff_not_subset_topHorizSlice.mp hΞ
  have hstrict : StrictAnti (fun j ↦ (c.H j).card) :=
    ((isGeneralizedXTowerSet_iff_strictAnti c).mp hgen).2
  have hstep : ∀ (d : ℕ) (a b : Fin (ordinates Ξ).card),
      b.1 = a.1 + d → (c.H b).card + d ≤ (c.H a).card := by
    intro d
    induction d with
    | zero =>
      intro a b h0'
      have heq : a = b := Fin.ext (by omega)
      subst heq; omega
    | succ d ih =>
      intro a b h1
      let a1 : Fin (ordinates Ξ).card := ⟨a.1 + 1, by omega⟩
      have hg1 : (c.H a1).card + 1 ≤ (c.H a).card :=
        hstrict (Fin.lt_def.mpr (by simp [a1]))
      have hg2 : (c.H b).card + d ≤ (c.H a1).card := ih a1 b (by simp [a1]; omega)
      omega
  have hord_le_H0 : (ordinates Ξ).card ≤ (c.H ⟨0, h0⟩).card := by
    let last : Fin (ordinates Ξ).card := ⟨(ordinates Ξ).card - 1, Nat.sub_lt h0 Nat.one_pos⟩
    have hlast_pos : 0 < (c.H last).card := c.card_H_pos last
    have hd := hstep ((ordinates Ξ).card - 1) ⟨0, h0⟩ last (by simp [last])
    omega
  have hH0_lt_abs : (c.H ⟨0, h0⟩).card < (abscissae Ξ).card := by
    refine Finset.card_lt_card ⟨horizSlice_subset_abscissae Ξ _, fun hsub ↦ hp₀not ?_⟩
    exact hsub (mem_abscissae.mpr ⟨p₀, hp₀, rfl⟩)
  have hnot_sub : ¬ abscissae Ξ ⊆ ordinates Ξ := fun hsub ↦
    not_lt_of_ge (Finset.card_le_card hsub) (lt_of_le_of_lt hord_le_H0 hH0_lt_abs)
  obtain ⟨yB, hyB_abs, hyB_not_ord⟩ := Finset.not_subset.mp hnot_sub
  let B : Finset (Fin 2 → F) := (abscissae Ξ).image (fun x ↦ mkPt x yB)
  have habsB : abscissae B = abscissae Ξ := by
    ext x
    simp only [mem_abscissae, B, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨x', hx', rfl⟩, hx⟩ ↦ by simpa [← hx] using hx',
      fun hx ↦ ⟨mkPt x yB, ⟨x, hx, rfl⟩, rfl⟩⟩
  have hordB : ordinates B = {yB} := by
    ext z
    simp only [mem_ordinates, B, Finset.mem_image, Finset.mem_singleton]
    exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hz⟩ ↦ by simpa using hz.symm,
      fun hz ↦ ⟨mkPt yB yB, ⟨yB, hyB_abs, rfl⟩, by simp [hz]⟩⟩
  have hBne : B.Nonempty := ⟨mkPt yB yB, Finset.mem_image.mpr ⟨yB, hyB_abs, rfl⟩⟩
  have hdisj : Disjoint Ξ B := by
    rw [Finset.disjoint_left]
    intro q hqΞ hqB
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hqB
    exact hyB_not_ord (mem_ordinates.mpr ⟨mkPt x yB, hqΞ, rfl⟩)
  exact ⟨B, yB, ⟨hBne, hdisj, ⟨yB, hordB⟩, habsB.symm.subset⟩, hordB, habsB⟩

/-- Every quasi-`y`-tower set `Ξ` over any carrier `F` (even finite) admits a vertical
derived-tower base `B` with `ordinates B = ordinates Ξ`. -/
theorem exists_isDerivedYTowerBase_of_isQuasiYTowerSet {Ξ : Finset (Fin 2 → F)}
    (hΞ : IsQuasiYTowerSet Ξ) :
    ∃ (B : Finset (Fin 2 → F)) (xB : F),
      IsDerivedYTowerBase Ξ B ∧ abscissae B = {xB} ∧ ordinates B = ordinates Ξ := by
  obtain ⟨B', xB, hB', hord', habs'⟩ :=
    exists_isDerivedXTowerBase_of_isQuasiXTowerSet (isQuasiXTowerSet_swapFinset_iff.mpr hΞ)
  refine ⟨swapFinset B', xB,
    isDerivedXTowerBase_swapFinset_iff.mp (by simpa using hB'),
    by simpa using hord', by simpa using habs'⟩

/-- Over an infinite field `F`, every quasi-`x`-tower set admits infinitely many derived `x`-tower
sets `Ξ ∪ B` satisfying strict abscissa inclusion `abscissae Ξ ⊂ abscissae B`. -/
theorem infinite_derivedXTowerSet_of_isQuasiXTowerSet [Infinite F]
    {Ξ : Finset (Fin 2 → F)} (hΞ : IsQuasiXTowerSet Ξ) :
    Set.Infinite {T : Finset (Fin 2 → F) |
      IsXTowerSet T ∧ ∃ B, IsDerivedXTowerBase Ξ B ∧ abscissae Ξ ⊂ abscissae B ∧
        (T : Set (Fin 2 → F)) = (Ξ : Set (Fin 2 → F)) ∪ (B : Set (Fin 2 → F))} := by
  classical
  obtain ⟨xExtra, hxExtra⟩ := Infinite.exists_notMem_finset (abscissae Ξ)
  let baseAbsc : Finset F := insert xExtra (abscissae Ξ)
  let mkBase : F → Finset (Fin 2 → F) := fun y ↦ baseAbsc.image (fun x ↦ mkPt x y)
  have hxmem : xExtra ∈ baseAbsc := Finset.mem_insert_self xExtra (abscissae Ξ)
  have hinj : Set.InjOn (fun y ↦ Ξ ∪ mkBase y) (Set.univ \ (ordinates Ξ : Set F)) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hmem : mkPt xExtra y₁ ∈ Ξ ∪ mkBase y₂ := by
      have heq' : Ξ ∪ mkBase y₁ = Ξ ∪ mkBase y₂ := heq
      rw [← heq']
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨xExtra, hxmem, rfl⟩)
    rw [Finset.mem_union] at hmem
    rcases hmem with hΞ' | hB'
    · exact absurd (mem_abscissae.mpr ⟨mkPt xExtra y₁, hΞ', rfl⟩) hxExtra
    · obtain ⟨x', _, hx'⟩ := Finset.mem_image.mp hB'
      exact (mkPt_inj.mp hx').2.symm
  have hinf : (Set.univ \ (ordinates Ξ : Set F)).Infinite :=
    Set.infinite_univ.sdiff (ordinates Ξ).finite_toSet
  refine (hinf.image hinj).mono ?_
  rintro T ⟨y, hy, rfl⟩
  have hy' : y ∉ ordinates Ξ := by simpa using hy
  have hss : abscissae Ξ ⊂ abscissae (mkBase y) := by
    have habs : abscissae (mkBase y) = baseAbsc := by
      ext x
      simp only [mem_abscissae, mkBase, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨x', hx', heq⟩, hx⟩ ↦ by cases heq; simpa [← hx] using hx',
        fun hx ↦ ⟨mkPt x y, ⟨x, hx, rfl⟩, rfl⟩⟩
    rw [habs]
    exact Finset.ssubset_insert hxExtra
  have hB : IsDerivedXTowerBase Ξ (mkBase y) := by
    refine ⟨⟨mkPt xExtra y, Finset.mem_image.mpr ⟨xExtra, hxmem, rfl⟩⟩, ?_, ⟨y, ?_⟩, hss.1⟩
    · rw [Finset.disjoint_left]
      intro p hpΞ hpB
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hpB
      exact hy' (mem_ordinates.mpr ⟨mkPt x y, hpΞ, rfl⟩)
    · ext z
      simp only [mem_ordinates, mkBase, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨p, ⟨x, _, heq⟩, rfl⟩; rw [← heq]; rfl
      · intro hzy; rw [hzy]; exact ⟨mkPt xExtra y, ⟨xExtra, hxmem, rfl⟩, rfl⟩
  exact ⟨isXTowerSet_union_of_isQuasiXTowerSet hΞ hB, mkBase y, hB, hss,
    Finset.coe_union Ξ (mkBase y)⟩

/-- Over an infinite field `F`, every quasi-`y`-tower set admits infinitely many derived `y`-tower
sets `Ξ ∪ B` satisfying strict ordinate inclusion `ordinates Ξ ⊂ ordinates B`. -/
theorem infinite_derivedYTowerSet_of_isQuasiYTowerSet [Infinite F]
    {Ξ : Finset (Fin 2 → F)} (hΞ : IsQuasiYTowerSet Ξ) :
    Set.Infinite {T : Finset (Fin 2 → F) |
      IsYTowerSet T ∧ ∃ B, IsDerivedYTowerBase Ξ B ∧ ordinates Ξ ⊂ ordinates B ∧
        (T : Set (Fin 2 → F)) = (Ξ : Set (Fin 2 → F)) ∪ (B : Set (Fin 2 → F))} := by
  classical
  have hinf := infinite_derivedXTowerSet_of_isQuasiXTowerSet
    (isQuasiXTowerSet_swapFinset_iff.mpr hΞ)
  let swapF : Finset (Fin 2 → F) → Finset (Fin 2 → F) := swapFinset
  have hinj : Function.Injective swapF :=
    fun A B h ↦ by simpa [swapF] using congrArg swapFinset h
  refine (hinf.image (hinj.injOn)).mono ?_
  rintro T ⟨U, ⟨hUT, B', hB', hss', hUeq⟩, rfl⟩
  have hU : U = swapFinset Ξ ∪ B' :=
    Finset.coe_injective (by simpa [Finset.coe_union] using hUeq)
  subst hU
  refine ⟨?_, swapFinset B', isDerivedXTowerBase_swapFinset_iff.mp (by simpa using hB'),
    by simpa using hss', ?_⟩
  · change IsYTowerSet (swapFinset (swapFinset Ξ ∪ B'))
    rw [isYTowerSet_swapFinset_iff]
    exact hUT
  · ext p; simp [swapF, Finset.mem_union]

/-! ### Finite-Field Counterexample to Corollary 5 (`ZMod 3`) -/

/-- The 3-point quasi-`x`-tower set `{(0,0), (1,0), (2,1)}` over `ZMod 3`, whose abscissae exhaust
`ZMod 3` so that no strict derived-tower base `abscissae Ξ ⊂ abscissae B` exists and only finitely
many derived tower sets exist. -/
def finiteFieldCounterexample : Finset (Fin 2 → ZMod 3) :=
  {mkPt 0 0, mkPt 1 0, mkPt 2 1}

/-- The 3-point configuration `finiteFieldCounterexample` over `ZMod 3` is a quasi-`x`-tower set. -/
theorem isQuasiXTowerSet_finiteFieldCounterexample :
    IsQuasiXTowerSet finiteFieldCounterexample := by
  have hord : ordinates finiteFieldCounterexample = {0, 1} := by
    ext y
    simp only [mem_ordinates, finiteFieldCounterexample, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨mkPt 0 0, Or.inl rfl, rfl⟩
      · exact ⟨mkPt 2 1, Or.inr (Or.inr rfl), rfl⟩
  have hslice0 : horizSlice finiteFieldCounterexample 0 = {0, 1} := by
    ext x
    simp only [mem_horizSlice, finiteFieldCounterexample, Finset.mem_insert,
      Finset.mem_singleton, mkPt_inj]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩) <;> try exact absurd h (by decide)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, trivial⟩
      · exact Or.inr (Or.inl ⟨rfl, trivial⟩)
  have hslice1 : horizSlice finiteFieldCounterexample 1 = {2} := by
    ext x
    simp only [mem_horizSlice, finiteFieldCounterexample, Finset.mem_insert,
      Finset.mem_singleton, mkPt_inj]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩) <;> try exact absurd h (by decide)
      rfl
    · rintro rfl; exact Or.inr (Or.inr ⟨rfl, trivial⟩)
  have hrow : rowCardList finiteFieldCounterexample = [2, 1] := by
    rw [rowCardList_def, hord]
    have hcard01 : ((({0, 1} : Finset (ZMod 3))).val.map
        (fun y ↦ (horizSlice finiteFieldCounterexample y).card)) = {2, 1} := by
      have hne : (0 : ZMod 3) ≠ 1 := by decide
      rw [Finset.insert_val_of_notMem (by simp [hne]), Finset.singleton_val,
        Multiset.map_cons, Multiset.map_singleton, hslice0, hslice1]
      have hne2 : (0 : ZMod 3) ≠ 1 := by decide
      rw [Finset.card_pair hne2, Finset.card_singleton]
      rfl
    rw [hcard01]
    have hperm : List.Perm (({2, 1} : Multiset ℕ).sort (· ≥ ·)) [2, 1] := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      rfl
    exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (by decide)
  have hgen : IsGeneralizedXTowerSet finiteFieldCounterexample := by
    refine ⟨⟨mkPt 0 0, Finset.mem_insert_self _ _⟩, ?_⟩
    rw [hrow]; decide
  rw [isQuasiXTowerSet_iff_not_subset_topHorizSlice]
  obtain ⟨c⟩ := instNonemptyHorizLineCover finiteFieldCounterexample
  have h0 : 0 < (ordinates finiteFieldCounterexample).card := by
    have h2 : (ordinates finiteFieldCounterexample).card = 2 := by
      rw [hord]; exact Finset.card_pair (by decide)
    omega
  have hy0 : c.y ⟨0, h0⟩ = 0 := by
    have hmem : c.y ⟨0, h0⟩ ∈ ordinates finiteFieldCounterexample := c.y_mem_ordinates ⟨0, h0⟩
    have hmem' := (Finset.ext_iff.mp hord (c.y ⟨0, h0⟩)).mp hmem
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem'
    rcases hmem' with hy | hy
    · exact hy
    · exfalso
      have hcard0 : (c.H ⟨0, h0⟩).card = 2 := by
        have h0eq : (List.ofFn (fun k ↦ (c.H k).card))[0]? =
            (rowCardList finiteFieldCounterexample)[0]? := by rw [c.ofFn_card_H]
        rw [hrow] at h0eq
        simpa [List.getElem?_ofFn, h0] using h0eq
      rw [HorizLineCover.H_def, hy, hslice1] at hcard0
      simp at hcard0
  refine ⟨hgen, c, h0, mkPt 2 1, by simp [finiteFieldCounterexample], ?_⟩
  rw [HorizLineCover.H_def, hy0, hslice0]
  decide

/-- No horizontal base `B` over `ZMod 3` can strictly contain the abscissae of
`finiteFieldCounterexample`. -/
theorem not_exists_strict_derivedXTowerBase_finiteFieldCounterexample :
    ¬ ∃ B : Finset (Fin 2 → ZMod 3),
      IsDerivedXTowerBase finiteFieldCounterexample B ∧
        abscissae finiteFieldCounterexample ⊂ abscissae B := by
  rintro ⟨B, _, hss⟩
  have habs : abscissae finiteFieldCounterexample = Finset.univ := by
    ext x
    simp only [mem_abscissae, finiteFieldCounterexample, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_univ, iff_true]
    fin_cases x
    · exact ⟨mkPt 0 0, Or.inl rfl, rfl⟩
    · exact ⟨mkPt 1 0, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨mkPt 2 1, Or.inr (Or.inr rfl), rfl⟩
  rw [habs] at hss
  exact absurd (Finset.subset_univ (abscissae B)) hss.not_subset

/-- The set of derived `x`-tower sets obtained from `finiteFieldCounterexample` over `ZMod 3` is
finite. -/
theorem finite_derivedXTowerSet_finiteFieldCounterexample :
    Set.Finite {T : Finset (Fin 2 → ZMod 3) |
      IsXTowerSet T ∧ ∃ B, IsDerivedXTowerBase finiteFieldCounterexample B ∧
        T = finiteFieldCounterexample ∪ B} :=
  Set.toFinite _

/-! ### Example 1 -/

/-- The 21-point rational quasi-`x`-tower set `Ξ ⊂ ℚ^2` distributed across five horizontal lines
with slice cardinalities `7, 5, 4, 3, 2`. -/
def exampleXi : Finset (Fin 2 → ℚ) :=
  { mkPt (1 / 5) (2 / 5), mkPt (2 / 5) (2 / 5), mkPt (4 / 5) (2 / 5), mkPt 1 (2 / 5),
    mkPt (6 / 5) (2 / 5), mkPt (8 / 5) (2 / 5), mkPt 2 (2 / 5),
    mkPt 0 (3 / 5), mkPt (3 / 5) (3 / 5), mkPt (7 / 5) (3 / 5), mkPt (9 / 5) (3 / 5),
    mkPt (11 / 5) (3 / 5),
    mkPt (3 / 5) (11 / 10), mkPt 1 (11 / 10), mkPt (6 / 5) (11 / 10), mkPt (9 / 5) (11 / 10),
    mkPt (6 / 5) (29 / 20), mkPt (9 / 5) (29 / 20), mkPt (12 / 5) (29 / 20),
    mkPt (1 / 5) (9 / 5), mkPt (7 / 5) (9 / 5) }

/-- The 13-point rational horizontal base set `B ⊂ ℚ^2` on the line `Y = 0` collecting all
abscissae of `exampleXi`. -/
def exampleB : Finset (Fin 2 → ℚ) :=
  { mkPt 0 0, mkPt (1 / 5) 0, mkPt (2 / 5) 0, mkPt (3 / 5) 0, mkPt (4 / 5) 0, mkPt 1 0,
    mkPt (6 / 5) 0, mkPt (7 / 5) 0, mkPt (8 / 5) 0, mkPt (9 / 5) 0, mkPt 2 0, mkPt (11 / 5) 0,
    mkPt (12 / 5) 0 }

theorem exampleXi_ordinates_eq :
    ordinates exampleXi = {2 / 5, 3 / 5, 11 / 10, 29 / 20, 9 / 5} := by
  ext y
  simp only [mem_ordinates, exampleXi, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨mkPt (1 / 5) (2 / 5), Or.inl rfl, rfl⟩
    · exact ⟨mkPt 0 (3 / 5), by simp, rfl⟩
    · exact ⟨mkPt (3 / 5) (11 / 10), by simp, rfl⟩
    · exact ⟨mkPt (6 / 5) (29 / 20), by simp, rfl⟩
    · exact ⟨mkPt (1 / 5) (9 / 5), by simp, rfl⟩

theorem exampleXi_horizSlice_0 :
    horizSlice exampleXi (2 / 5) = {1 / 5, 2 / 5, 4 / 5, 1, 6 / 5, 8 / 5, 2} := by
  ext x
  simp only [mem_horizSlice, exampleXi, Finset.mem_insert, Finset.mem_singleton, mkPt_inj]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (norm_num at h) | norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

theorem exampleXi_horizSlice_1 :
    horizSlice exampleXi (3 / 5) = {0, 3 / 5, 7 / 5, 9 / 5, 11 / 5} := by
  ext x
  simp only [mem_horizSlice, exampleXi, Finset.mem_insert, Finset.mem_singleton, mkPt_inj]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (norm_num at h) | norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> simp

theorem exampleXi_horizSlice_2 :
    horizSlice exampleXi (11 / 10) = {3 / 5, 1, 6 / 5, 9 / 5} := by
  ext x
  simp only [mem_horizSlice, exampleXi, Finset.mem_insert, Finset.mem_singleton, mkPt_inj]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (norm_num at h) | norm_num
  · rintro (rfl | rfl | rfl | rfl) <;> simp

theorem exampleXi_horizSlice_3 :
    horizSlice exampleXi (29 / 20) = {6 / 5, 9 / 5, 12 / 5} := by
  ext x
  simp only [mem_horizSlice, exampleXi, Finset.mem_insert, Finset.mem_singleton, mkPt_inj]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
      first | (norm_num at h) | norm_num
  · rintro (rfl | rfl | rfl) <;> simp

theorem exampleXi_horizSlice_4 :
    horizSlice exampleXi (9 / 5) = {1 / 5, 7 / 5} := by
  ext x
  simp only [mem_horizSlice, exampleXi, Finset.mem_insert, Finset.mem_singleton, mkPt_inj]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
      ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;>
      first | (norm_num at h) | norm_num
  · rintro (rfl | rfl) <;> simp

theorem exampleXi_rowCardList_eq : rowCardList exampleXi = [7, 5, 4, 3, 2] := by
  rw [rowCardList_def, exampleXi_ordinates_eq]
  have h1 : (2 / 5 : ℚ) ∉ ({3 / 5, 11 / 10, 29 / 20, 9 / 5} : Finset ℚ) := by simp; norm_num
  have h2 : (3 / 5 : ℚ) ∉ ({11 / 10, 29 / 20, 9 / 5} : Finset ℚ) := by simp; norm_num
  have h3 : (11 / 10 : ℚ) ∉ ({29 / 20, 9 / 5} : Finset ℚ) := by simp; norm_num
  have h4 : (29 / 20 : ℚ) ∉ ({9 / 5} : Finset ℚ) := by simp; norm_num
  have hc0 : ({1 / 5, 2 / 5, 4 / 5, 1, 6 / 5, 8 / 5, 2} : Finset ℚ).card = 7 := by
    rw [Finset.card_insert_of_notMem (by simp; norm_num),
      Finset.card_insert_of_notMem (by simp; norm_num),
      Finset.card_insert_of_notMem (by simp; norm_num),
      Finset.card_insert_of_notMem (by simp; norm_num),
      Finset.card_insert_of_notMem (by simp; norm_num),
      Finset.card_insert_of_notMem (by simp; norm_num),
      Finset.card_singleton]
  have hc1 : ({0, 3 / 5, 7 / 5, 9 / 5, 11 / 5} : Finset ℚ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp; norm_num),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  have hc2 : ({3 / 5, 1, 6 / 5, 9 / 5} : Finset ℚ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp; norm_num),
      Finset.card_insert_of_notMem (by simp; norm_num),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  have hc3 : ({6 / 5, 9 / 5, 12 / 5} : Finset ℚ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  have hc4 : ({1 / 5, 7 / 5} : Finset ℚ).card = 2 :=
    Finset.card_pair (by norm_num)
  have hmem :
      ((({2 / 5, 3 / 5, 11 / 10, 29 / 20, 9 / 5} : Finset ℚ)).val.map
        (fun y ↦ (horizSlice exampleXi y).card)) = ({7, 5, 4, 3, 2} : Multiset ℕ) := by
    rw [Finset.insert_val_of_notMem h1, Finset.insert_val_of_notMem h2,
      Finset.insert_val_of_notMem h3, Finset.insert_val_of_notMem h4, Finset.singleton_val]
    simp only [Multiset.map_cons, Multiset.map_singleton, exampleXi_horizSlice_0,
      exampleXi_horizSlice_1, exampleXi_horizSlice_2, exampleXi_horizSlice_3,
      exampleXi_horizSlice_4, hc0, hc1, hc2, hc3, hc4]
    rfl
  rw [hmem]
  have hperm : List.Perm (({7, 5, 4, 3, 2} : Multiset ℕ).sort (· ≥ ·)) [7, 5, 4, 3, 2] := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    rfl
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (by decide)

/-- The 21-point configuration `exampleXi` in `ℚ^2` is a quasi-`x`-tower set. -/
theorem isQuasiXTowerSet_exampleXi : IsQuasiXTowerSet exampleXi := by
  have hgen : IsGeneralizedXTowerSet exampleXi := by
    refine ⟨⟨mkPt (1 / 5) (2 / 5), Finset.mem_insert_self _ _⟩, ?_⟩
    rw [exampleXi_rowCardList_eq]; decide
  rw [isQuasiXTowerSet_iff_not_subset_topHorizSlice]
  obtain ⟨c⟩ := instNonemptyHorizLineCover exampleXi
  have h0 : 0 < (ordinates exampleXi).card := by
    rw [exampleXi_ordinates_eq, Finset.card_insert_of_notMem (by simp; norm_num)]
    omega
  have hcard0 : (c.H ⟨0, h0⟩).card = 7 := by
    have h0eq : (List.ofFn (fun k ↦ (c.H k).card))[0]? =
        (rowCardList exampleXi)[0]? := by rw [c.ofFn_card_H]
    rw [exampleXi_rowCardList_eq] at h0eq
    simpa [List.getElem?_ofFn, h0] using h0eq
  have hy0 : c.y ⟨0, h0⟩ = 2 / 5 := by
    have hmem : c.y ⟨0, h0⟩ ∈ ordinates exampleXi := c.y_mem_ordinates ⟨0, h0⟩
    have hmem' := (Finset.ext_iff.mp exampleXi_ordinates_eq (c.y ⟨0, h0⟩)).mp hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem'
    rcases hmem' with hy | hy | hy | hy | hy
    · exact hy
    · exfalso; rw [HorizLineCover.H_def, hy, exampleXi_horizSlice_1] at hcard0
      have h5 : ({0, 3 / 5, 7 / 5, 9 / 5, 11 / 5} : Finset ℚ).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp; norm_num),
          Finset.card_insert_of_notMem (by simp),
          Finset.card_insert_of_notMem (by simp),
          Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
      omega
    · exfalso; rw [HorizLineCover.H_def, hy, exampleXi_horizSlice_2] at hcard0
      have h4 : ({3 / 5, 1, 6 / 5, 9 / 5} : Finset ℚ).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp; norm_num),
          Finset.card_insert_of_notMem (by simp; norm_num),
          Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
      omega
    · exfalso; rw [HorizLineCover.H_def, hy, exampleXi_horizSlice_3] at hcard0
      have h3 : ({6 / 5, 9 / 5, 12 / 5} : Finset ℚ).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp),
          Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
      omega
    · exfalso; rw [HorizLineCover.H_def, hy, exampleXi_horizSlice_4] at hcard0
      have h2 : ({1 / 5, 7 / 5} : Finset ℚ).card = 2 := Finset.card_pair (by norm_num)
      omega
  refine ⟨hgen, c, h0, mkPt 0 (3 / 5), by simp [exampleXi], ?_⟩
  rw [HorizLineCover.H_def, hy0, exampleXi_horizSlice_0]
  simp only [Finset.mem_insert, Finset.mem_singleton, mkPt_zero]
  norm_num

/-- The abscissae of `exampleXi` coincide with the abscissae of the horizontal base `exampleB`. -/
theorem abscissae_exampleXi_eq_abscissae_exampleB :
    abscissae exampleXi = abscissae exampleB := by
  ext x
  simp only [mem_abscissae, exampleXi, exampleB, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨mkPt _ 0, by simp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨mkPt 0 (3 / 5), by simp, rfl⟩
    · exact ⟨mkPt (1 / 5) (2 / 5), by simp, rfl⟩
    · exact ⟨mkPt (2 / 5) (2 / 5), by simp, rfl⟩
    · exact ⟨mkPt (3 / 5) (3 / 5), by simp, rfl⟩
    · exact ⟨mkPt (4 / 5) (2 / 5), by simp, rfl⟩
    · exact ⟨mkPt 1 (2 / 5), by simp, rfl⟩
    · exact ⟨mkPt (6 / 5) (2 / 5), by simp, rfl⟩
    · exact ⟨mkPt (7 / 5) (3 / 5), by simp, rfl⟩
    · exact ⟨mkPt (8 / 5) (2 / 5), by simp, rfl⟩
    · exact ⟨mkPt (9 / 5) (3 / 5), by simp, rfl⟩
    · exact ⟨mkPt 2 (2 / 5), by simp, rfl⟩
    · exact ⟨mkPt (11 / 5) (3 / 5), by simp, rfl⟩
    · exact ⟨mkPt (12 / 5) (29 / 20), by simp, rfl⟩

/-- The 13-point set `exampleB` on `Y = 0` is a horizontal derived-tower base for `exampleXi`. -/
theorem isDerivedXTowerBase_exampleB : IsDerivedXTowerBase exampleXi exampleB := by
  refine ⟨⟨mkPt 0 0, Finset.mem_insert_self _ _⟩, ?_, ⟨0, ?_⟩,
    abscissae_exampleXi_eq_abscissae_exampleB.subset⟩
  · rw [Finset.disjoint_left]
    intro p hpXi hpB
    have hp1 : p 1 ∈ ordinates exampleXi := mem_ordinates.mpr ⟨p, hpXi, rfl⟩
    have hp1' : p 1 = 0 := by
      simp only [exampleB, Finset.mem_insert, Finset.mem_singleton] at hpB
      rcases hpB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> rfl
    rw [exampleXi_ordinates_eq, hp1'] at hp1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
    norm_num at hp1
  · ext y
    simp only [mem_ordinates, exampleB, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> rfl
    · rintro rfl; exact ⟨mkPt 0 0, Or.inl rfl, rfl⟩

/-- Adjoining `exampleB` to `exampleXi` produces a 34-point `x`-tower set in `ℚ^2`. -/
theorem isXTowerSet_exampleXi_union_B : IsXTowerSet (exampleXi ∪ exampleB) :=
  isXTowerSet_union_of_isQuasiXTowerSet isQuasiXTowerSet_exampleXi isDerivedXTowerBase_exampleB

end QuasiTowerSets

end Papers.arxiv_1003_2493
