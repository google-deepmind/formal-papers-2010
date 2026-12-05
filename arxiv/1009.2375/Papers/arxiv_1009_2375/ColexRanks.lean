module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Multidimensional
   Kruskal-Katona theorem", arXiv:1009.2375 (v2), https://arxiv.org/abs/1009.2375. Public domain
   dedication under CC Public Domain (https://creativecommons.org/licenses/publicdomain/),
   provided without warranties. Modifications: formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1009_2375.TupleFamilies
public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Interval

import Mathlib.Data.Finset.Sort

/-!
# Colexicographic Ranks, Monotone Closure, and the Kruskal–Katona Function

This module develops the $1$-dimensional colexicographic initial-segment and rank machinery in
`ℕ+`, coordinatewise colexicographic monotonicity (`IsTupleColexMonotone`), downward-closed sets
in `(ℕ+)^d` (`IsPnatMonotone`, `pnatExtr`, `pnatMclos`), and the Kruskal–Katona shadow functions
`kruskalKatonaNat` and `kruskalKatonaPNat` for Boris Bukh's multidimensional Kruskal–Katona
theorem (`arXiv:1009.2375v2`).

## Main declarations

- `colexInitSeg`, `colexInitSeg_choose_eq_powersetCard`: colexicographic initial segments of
  $r$-subsets of `Fin n`, including their cardinality and prefix powerset formula.
- `colexRankPNat`, `tupleColexRanks`: $1$-based colexicographic indexing `ind_r` in `ℕ+` and its
  coordinatewise extension to $d$-dimensional families.
- `IsPnatMonotone`, `pnatExtr`, `pnatMclos`, `pnatMclos_pnatExtr_eq`: monotone subsets of
  `(ℕ+)^d`, extreme points `\extr`, and monotone closures `\mclos`.
- `IsTupleColexMonotone`, `isTupleColexMonotone_of_zero`, `isTupleColexMonotone_empty`:
  colexicographically monotone $d$-dimensional families on `Fin n`.
- `kruskalKatonaNat`, `kruskalKatonaPNat`, `kruskalKatonaNat_le_card_shadow`: the $1$-dimensional
  Kruskal–Katona shadow operator `KK_r` on `ℕ` and `ℕ+`.

## Source correspondence

From `kkmultidim.tex` (`arXiv:1009.2375v2`):

- Proof setup (`\label{prodorder}`, `\ind_r`, `\extr`, `\mclos`, `KK_r`): `colexRankPNat`,
  `tupleColexRanks`, `IsPnatMonotone`, `pnatExtr`, `pnatMclos`, `IsTupleColexMonotone`,
  `kruskalKatonaNat`, `kruskalKatonaPNat`.
-/

public section

namespace Papers.arxiv_1009_2375

open Finset
open scoped FinsetFamily

section ColexRanks

/-- The initial segment of length `m` in the colexicographic ordering on `r`-element subsets of
`Fin n`. -/
def colexInitSeg (n r m : ℕ) : Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard r).filter fun A ↦
    #{B ∈ (univ : Finset (Fin n)).powersetCard r | toColex B < toColex A} < m

/-- Definitional unfolding of `colexInitSeg`. -/
theorem colexInitSeg_def (n r m : ℕ) :
    colexInitSeg n r m =
      ((univ : Finset (Fin n)).powersetCard r).filter fun A ↦
        #{B ∈ (univ : Finset (Fin n)).powersetCard r | toColex B < toColex A} < m := by
  rfl

/-- Membership characterization for `colexInitSeg n r m`. -/
@[simp, grind =]
theorem mem_colexInitSeg {n r m : ℕ} {A : Finset (Fin n)} :
    A ∈ colexInitSeg n r m ↔
      #A = r ∧ #{B ∈ (univ : Finset (Fin n)).powersetCard r | toColex B < toColex A} < m := by
  simp [colexInitSeg]

/-- Every set in `colexInitSeg n r m` has cardinality `r`. -/
theorem sized_colexInitSeg (n r m : ℕ) :
    (colexInitSeg n r m : Set (Finset (Fin n))).Sized r :=
  fun _ hA ↦ (mem_colexInitSeg.mp hA).1

/-- Monotonicity of `colexInitSeg n r m` with respect to length `m`. -/
theorem colexInitSeg_mono {n r m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    colexInitSeg n r m₁ ⊆ colexInitSeg n r m₂ := fun _ hA ↦
  mem_colexInitSeg.mpr ⟨(mem_colexInitSeg.mp hA).1, (mem_colexInitSeg.mp hA).2.trans_le h⟩

/-- Every `colexInitSeg n r m` is a colexicographic initial segment of `r`-element subsets. -/
theorem isInitSeg_colexInitSeg (n r m : ℕ) : Colex.IsInitSeg (colexInitSeg n r m) r := by
  refine ⟨sized_colexInitSeg n r m, fun A B hA ⟨hBA, hBcard⟩ ↦ ?_⟩
  rw [mem_colexInitSeg] at hA ⊢
  refine ⟨hBcard, (card_le_card fun C hC ↦ mem_filter.mpr ?_).trans_lt hA.2⟩
  exact ⟨(mem_filter.mp hC).1, lt_trans (mem_filter.mp hC).2 hBA⟩

/-- Cardinality of `colexInitSeg n r m` equals `min m (n.choose r)`. -/
@[simp]
theorem card_colexInitSeg (n r m : ℕ) : #(colexInitSeg n r m) = min m (n.choose r) := by
  set U : Finset (Colex (Finset (Fin n))) :=
    ((univ : Finset (Fin n)).powersetCard r).image toColex
  have hU_card : #U = n.choose r := by
    rw [card_image_of_injective _ fun _ _ h ↦ toColex_inj.mp h,
      card_powersetCard, card_univ, Fintype.card_fin]
  let f : Fin (n.choose r) ↪o Colex (Finset (Fin n)) := U.orderEmbOfFin hU_card
  have hf_mem : ∀ i : Fin (n.choose r), f i ∈ U := U.orderEmbOfFin_mem hU_card
  have hf_surj : ∀ u ∈ U, ∃ i : Fin (n.choose r), f i = u := fun u hu ↦ by
    have hu' : u ∈ (U : Set (Colex (Finset (Fin n)))) := hu
    rwa [← U.range_orderEmbOfFin hU_card] at hu'
  have hrank : ∀ i : Fin (n.choose r),
      #{B ∈ (univ : Finset (Fin n)).powersetCard r |
          toColex B < toColex (ofColex (f i))} = i.val := fun i ↦ by
    have heq_set :
        {B ∈ (univ : Finset (Fin n)).powersetCard r |
            toColex B < toColex (ofColex (f i))} =
          ((range (n.choose r)).filter (· < i.val)).image fun j ↦
            if hj : j < n.choose r then ofColex (f ⟨j, hj⟩) else ∅ := by
      ext B
      simp only [mem_filter, mem_powersetCard_univ, mem_image, mem_range]
      constructor
      · rintro ⟨hBr, hlt⟩
        obtain ⟨j, hj⟩ := hf_surj _ (mem_image_of_mem _ (mem_powersetCard_univ.mpr hBr))
        refine ⟨j.val, ⟨j.isLt, ?_⟩, ?_⟩
        · have hlt' : f j < f i := by simpa [hj] using hlt
          exact f.lt_iff_lt.mp hlt'
        · simp [j.isLt, hj]
      · rintro ⟨j, ⟨hjn, hji⟩, rfl⟩
        simp only [hjn, ↓reduceDIte]
        rcases mem_image.mp (hf_mem ⟨j, hjn⟩) with ⟨C, hCr, hCeq⟩
        have hC : ofColex (f ⟨j, hjn⟩) = C := by rw [← hCeq, ofColex_toColex]
        rw [hC]
        refine ⟨mem_powersetCard_univ.mp hCr, ?_⟩
        rw [toColex_ofColex, hCeq]
        exact f.lt_iff_lt.mpr hji
    rw [heq_set, card_image_of_injOn]
    · have hsub : (range (n.choose r)).filter (· < i.val) = range i.val := by
        ext k; simp only [mem_filter, mem_range]; exact ⟨And.right, fun h ↦ ⟨h.trans i.isLt, h⟩⟩
      rw [hsub, card_range]
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj₁ hj₂
      simp only [hj₁.1, ↓reduceDIte, hj₂.1] at heq
      have hf_eq := congrArg toColex heq
      simp only [toColex_ofColex] at hf_eq
      exact congrArg Fin.val (f.injective hf_eq)
  have himg : colexInitSeg n r m =
      ((range (n.choose r)).filter (· < m)).image fun j ↦
        if hj : j < n.choose r then ofColex (f ⟨j, hj⟩) else ∅ := by
    ext A
    simp only [mem_colexInitSeg, mem_image, mem_filter, mem_range]
    constructor
    · rintro ⟨hAr, hlt⟩
      obtain ⟨i, hi⟩ := hf_surj _ (mem_image_of_mem _ (mem_powersetCard_univ.mpr hAr))
      have hAeq : ofColex (f i) = A := by rw [hi, ofColex_toColex]
      refine ⟨i.val, ⟨i.isLt, ?_⟩, by simp [i.isLt, hAeq]⟩
      have hr := hrank i
      rw [hAeq] at hr
      rwa [← hr]
    · rintro ⟨j, ⟨hjn, hjm⟩, rfl⟩
      simp only [hjn, ↓reduceDIte]
      rcases mem_image.mp (hf_mem ⟨j, hjn⟩) with ⟨C, hCr, hCeq⟩
      refine ⟨?_, (hrank ⟨j, hjn⟩).trans_lt hjm⟩
      rw [← hCeq, ofColex_toColex]
      exact mem_powersetCard_univ.mp hCr
  rw [himg, card_image_of_injOn]
  · have hsub : (range (n.choose r)).filter (· < m) = range (min m (n.choose r)) := by
      ext k; simp only [mem_filter, mem_range, lt_min_iff]; tauto
    rw [hsub, card_range]
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hj₁ hj₂
    simp only [hj₁.1, ↓reduceDIte, hj₂.1] at heq
    have hf_eq := congrArg toColex heq
    simp only [toColex_ofColex] at hf_eq
    exact congrArg Fin.val (f.injective hf_eq)

/-- When `m ≤ n.choose r`, `colexInitSeg n r m` has cardinality `m`. -/
theorem card_colexInitSeg_of_le {n r m : ℕ} (hm : m ≤ n.choose r) :
    #(colexInitSeg n r m) = m := by
  rw [card_colexInitSeg, min_eq_left hm]

/-- A finite family of `r`-element subsets of `Fin n` is a colexicographic initial segment if and
only if it equals `colexInitSeg n r #𝒜`. -/
theorem isInitSeg_iff_eq_colexInitSeg {n r : ℕ} {𝒜 : Finset (Finset (Fin n))} :
    Colex.IsInitSeg 𝒜 r ↔ 𝒜 = colexInitSeg n r #𝒜 := by
  refine ⟨fun h𝒜 ↦ ?_, fun heq ↦ heq ▸ isInitSeg_colexInitSeg n r #𝒜⟩
  have hle : #𝒜 ≤ n.choose r := by
    have hsub : 𝒜 ⊆ (univ : Finset (Fin n)).powersetCard r := fun A hA ↦
      mem_powersetCard_univ.mpr (h𝒜.1 hA)
    simpa [card_powersetCard] using card_le_card hsub
  obtain h1 | h2 := h𝒜.total (isInitSeg_colexInitSeg n r #𝒜)
  · exact eq_of_subset_of_card_le h1 (card_colexInitSeg_of_le hle).le
  · exact (eq_of_subset_of_card_le h2 (card_colexInitSeg_of_le hle).ge).symm

/-- For `t ≤ n`, the colexicographic initial segment of length `t.choose r` consists of all
`r`-element subsets of the first `t` elements of `Fin n`. -/
theorem colexInitSeg_choose_eq_powersetCard {n r t : ℕ} (htn : t ≤ n) :
    colexInitSeg n r (t.choose r) =
      (Finset.univ.filter fun i : Fin n ↦ i.val < t).powersetCard r := by
  let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < t
  let 𝒜 : Finset (Finset (Fin n)) := T.powersetCard r
  have hT_eq : T = (univ : Finset (Fin t)).image (Fin.castLE htn) := by
    ext i
    simp only [T, mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  have hT_card : #T = t := by
    rw [hT_eq, card_image_of_injective _ (Fin.castLE_injective htn), card_univ, Fintype.card_fin]
  have h𝒜_card : #𝒜 = t.choose r := by
    rw [card_powersetCard, hT_card]
  have h𝒜_is : Colex.IsInitSeg 𝒜 r := by
    refine ⟨fun A hA ↦ (mem_powersetCard.mp hA).2, fun A B hA ⟨hBA, hBcard⟩ ↦ ?_⟩
    refine mem_powersetCard.mpr ⟨fun x hxB ↦ ?_, hBcard⟩
    by_cases hxA : x ∈ A
    · exact (mem_powersetCard.mp hA).1 hxA
    · obtain ⟨y, hyA, -, hxy⟩ := Colex.toColex_le_toColex.mp hBA.le hxB hxA
      have hyT : y.val < t := (mem_filter.mp ((mem_powersetCard.mp hA).1 hyA)).2
      exact mem_filter.mpr ⟨mem_univ x, lt_of_le_of_lt hxy hyT⟩
  exact ((isInitSeg_iff_eq_colexInitSeg.mp h𝒜_is).trans (by rw [h𝒜_card])).symm

/-- The 1-based colexicographic index `ind_r(S) ∈ ℕ+` of an `r`-element subset `S` of `Fin n`. -/
def colexRankPNat (n r : ℕ) (S : Finset (Fin n)) : ℕ+ :=
  ⟨#{T ∈ (univ : Finset (Fin n)).powersetCard r | toColex T < toColex S} + 1,
    Nat.succ_pos _⟩

/-- Underlying natural-number formula for `colexRankPNat n r S`. -/
theorem colexRankPNat_coe (n r : ℕ) (S : Finset (Fin n)) :
    (colexRankPNat n r S : ℕ) =
      #{T ∈ (univ : Finset (Fin n)).powersetCard r | toColex T < toColex S} + 1 := by
  rfl

/-- Every `r`-element subset of `Fin n` has colexicographic rank at most `n.choose r`. -/
theorem colexRankPNat_le_choose {n r : ℕ} {S : Finset (Fin n)} (hS : #S = r) :
    (colexRankPNat n r S : ℕ) ≤ n.choose r := by
  rw [colexRankPNat_coe]
  have hssub : {T ∈ (univ : Finset (Fin n)).powersetCard r | toColex T < toColex S} ⊂
      (univ : Finset (Fin n)).powersetCard r :=
    (ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨S, mem_powersetCard_univ.mpr hS, fun h ↦ lt_irrefl _ (mem_filter.mp h).2⟩
  have hlt := card_lt_card hssub
  rw [card_powersetCard, card_univ, Fintype.card_fin] at hlt
  omega

/-- Strict order equivalence between `colexRankPNat n r` and colexicographic order on `r`-sets.
-/
theorem colexRankPNat_lt_iff {n r : ℕ} {S T : Finset (Fin n)} (hS : #S = r) :
    colexRankPNat n r S < colexRankPNat n r T ↔ toColex S < toColex T := by
  change (colexRankPNat n r S : ℕ) < (colexRankPNat n r T : ℕ) ↔ toColex S < toColex T
  rw [colexRankPNat_coe, colexRankPNat_coe, Nat.add_lt_add_iff_right]
  constructor
  · intro hlt
    by_contra! hTS
    have hsub : {U ∈ (univ : Finset (Fin n)).powersetCard r | toColex U < toColex T} ⊆
        {U ∈ (univ : Finset (Fin n)).powersetCard r | toColex U < toColex S} :=
      fun U hU ↦ mem_filter.mpr ⟨(mem_filter.mp hU).1, (mem_filter.mp hU).2.trans_le hTS⟩
    exact hlt.not_ge (card_le_card hsub)
  · intro hST
    have hssub :
        {U ∈ (univ : Finset (Fin n)).powersetCard r | toColex U < toColex S} ⊂
          {U ∈ (univ : Finset (Fin n)).powersetCard r | toColex U < toColex T} := by
      refine (ssubset_iff_of_subset fun U hU ↦ mem_filter.mpr
        ⟨(mem_filter.mp hU).1, (mem_filter.mp hU).2.trans hST⟩).mpr ?_
      exact ⟨S, mem_filter.mpr ⟨mem_powersetCard_univ.mpr hS, hST⟩,
        fun h ↦ lt_irrefl _ (mem_filter.mp h).2⟩
    exact card_lt_card hssub

/-- Order equivalence between `colexRankPNat n r` and colexicographic order on `r`-sets. -/
theorem colexRankPNat_le_iff {n r : ℕ} {S T : Finset (Fin n)} (hS : #S = r) (hT : #T = r) :
    colexRankPNat n r S ≤ colexRankPNat n r T ↔ toColex S ≤ toColex T := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, colexRankPNat_lt_iff hS]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · have hnot1 : ¬ colexRankPNat n r S < colexRankPNat n r T := by
        rw [h]; exact lt_irrefl _
      have hnot2 : ¬ colexRankPNat n r T < colexRankPNat n r S := by
        rw [h]; exact lt_irrefl _
      rw [colexRankPNat_lt_iff hS] at hnot1
      rw [colexRankPNat_lt_iff hT] at hnot2
      exact Or.inr (le_antisymm (not_lt.mp hnot2) (not_lt.mp hnot1))
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (by rw [toColex_inj.mp h])

/-- `colexRankPNat n r` is injective on `r`-element subsets of `Fin n`. -/
theorem colexRankPNat_injOn (n r : ℕ) :
    Set.InjOn (colexRankPNat n r) {S : Finset (Fin n) | #S = r} := by
  intro S hS T hT heq
  have h1 : toColex S ≤ toColex T := (colexRankPNat_le_iff hS hT).mp heq.le
  have h2 : toColex T ≤ toColex S := (colexRankPNat_le_iff hT hS).mp heq.ge
  exact toColex_inj.mp (le_antisymm h1 h2)

/-- An `r`-element subset `S` has rank at most `m` iff it lies in `colexInitSeg n r m`. -/
theorem colexRankPNat_le_iff_mem_colexInitSeg {n r m : ℕ} {S : Finset (Fin n)} (hS : #S = r) :
    (colexRankPNat n r S : ℕ) ≤ m ↔ S ∈ colexInitSeg n r m := by
  rw [colexRankPNat_coe, mem_colexInitSeg]
  exact ⟨fun h ↦ ⟨hS, by omega⟩, fun h ↦ by omega⟩

/-- Every positive integer `k ≤ n.choose r` is the `colexRankPNat` of some `r`-subset of
`Fin n`. -/
theorem exists_colexRankPNat_eq {n r : ℕ} {k : ℕ+} (hk : (k : ℕ) ≤ n.choose r) :
    ∃ S : Finset (Fin n), #S = r ∧ colexRankPNat n r S = k := by
  have hk_pos : 0 < (k : ℕ) := k.pos
  have hcard1 : #(colexInitSeg n r k) = (k : ℕ) := card_colexInitSeg_of_le hk
  have hcard0 : #(colexInitSeg n r ((k : ℕ) - 1)) = (k : ℕ) - 1 :=
    card_colexInitSeg_of_le ((Nat.sub_le _ _).trans hk)
  have hsub : colexInitSeg n r ((k : ℕ) - 1) ⊆ colexInitSeg n r k :=
    colexInitSeg_mono (Nat.sub_le _ _)
  have hne : (colexInitSeg n r k \ colexInitSeg n r ((k : ℕ) - 1)).Nonempty :=
    card_pos.mp (by rw [card_sdiff_of_subset hsub, hcard1, hcard0]; omega)
  obtain ⟨S, hS⟩ := hne
  rw [mem_sdiff] at hS
  have hSr : #S = r := (mem_colexInitSeg.mp hS.1).1
  refine ⟨S, hSr, ?_⟩
  have hle : (colexRankPNat n r S : ℕ) ≤ k :=
    (colexRankPNat_le_iff_mem_colexInitSeg hSr).mpr hS.1
  have hnot : ¬ (colexRankPNat n r S : ℕ) ≤ (k : ℕ) - 1 := fun h ↦
    hS.2 ((colexRankPNat_le_iff_mem_colexInitSeg hSr).mp h)
  exact PNat.coe_inj.mp (by omega)

/-- The image `ind_r(ℱ) ⊆ (ℕ+)^d` of a $d$-dimensional family `ℱ` under coordinatewise
colexicographic indexing. -/
def tupleColexRanks (n r : ℕ) {d : ℕ} (ℱ : Finset (Fin d → Finset (Fin n))) :
    Finset (Fin d → ℕ+) :=
  ℱ.image fun S i ↦ colexRankPNat n r (S i)

/-- Definitional unfolding of `tupleColexRanks`. -/
theorem tupleColexRanks_def (n r : ℕ) {d : ℕ} (ℱ : Finset (Fin d → Finset (Fin n))) :
    tupleColexRanks n r ℱ = ℱ.image fun S i ↦ colexRankPNat n r (S i) := by
  rfl

/-- Membership characterization for `tupleColexRanks n r ℱ`. -/
@[simp]
theorem mem_tupleColexRanks {n r d : ℕ} {ℱ : Finset (Fin d → Finset (Fin n))} {a : Fin d → ℕ+} :
    a ∈ tupleColexRanks n r ℱ ↔ ∃ S ∈ ℱ, (fun i ↦ colexRankPNat n r (S i)) = a := by
  simp [tupleColexRanks]

/-- For an `r`-uniform family `ℱ`, `tupleColexRanks n r ℱ` has the same cardinality as `ℱ`. -/
theorem card_tupleColexRanks {n r d : ℕ} {ℱ : Finset (Fin d → Finset (Fin n))}
    (hℱ : IsTupleSized ℱ r) : #(tupleColexRanks n r ℱ) = #ℱ := by
  refine card_image_of_injOn fun S hS T hT heq ↦ ?_
  ext i x
  have hi := congrArg (fun f ↦ f i) heq
  rw [colexRankPNat_injOn n r (isTupleSized_iff.mp hℱ hS i)
    (isTupleSized_iff.mp hℱ hT i) hi]

/-- A finite subset `L ⊆ (ℕ+)^d` is monotone (downward closed under the coordinatewise partial
order) if whenever `y ∈ L` and `x ≤ y`, we have `x ∈ L`. -/
def IsPnatMonotone {d : ℕ} (L : Finset (Fin d → ℕ+)) : Prop :=
  ∀ ⦃x y : Fin d → ℕ+⦄, y ∈ L → x ≤ y → x ∈ L

/-- Definitional unfolding of `IsPnatMonotone`. -/
theorem isPnatMonotone_def {d : ℕ} (L : Finset (Fin d → ℕ+)) :
    IsPnatMonotone L = (∀ ⦃x y : Fin d → ℕ+⦄, y ∈ L → x ≤ y → x ∈ L) := by
  rfl

/-- The set `extr L` of extreme points of `L ⊆ (ℕ+)^d` (points maximal in `L`). -/
def pnatExtr {d : ℕ} (L : Finset (Fin d → ℕ+)) : Finset (Fin d → ℕ+) :=
  L.filter fun x ↦ ∀ y ∈ L, x ≤ y → y = x

/-- Definitional unfolding of `pnatExtr`. -/
theorem pnatExtr_def {d : ℕ} (L : Finset (Fin d → ℕ+)) :
    pnatExtr L = L.filter fun x ↦ ∀ y ∈ L, x ≤ y → y = x := by
  rfl

/-- Membership characterization for `pnatExtr L`. -/
@[simp, grind =]
theorem mem_pnatExtr {d : ℕ} {L : Finset (Fin d → ℕ+)} {x : Fin d → ℕ+} :
    x ∈ pnatExtr L ↔ x ∈ L ∧ ∀ y ∈ L, x ≤ y → y = x := by
  simp [pnatExtr]

/-- The monotone closure `mclos L = {x ∈ (ℕ+)^d | ∃ y ∈ L, x ≤ y}`. -/
def pnatMclos {d : ℕ} (L : Finset (Fin d → ℕ+)) : Finset (Fin d → ℕ+) :=
  L.biUnion fun y ↦ Fintype.piFinset fun i ↦ Finset.Iic (y i)

/-- Definitional unfolding of `pnatMclos`. -/
theorem pnatMclos_def {d : ℕ} (L : Finset (Fin d → ℕ+)) :
    pnatMclos L = L.biUnion fun y ↦ Fintype.piFinset fun i ↦ Finset.Iic (y i) := by
  rfl

/-- Membership characterization for `pnatMclos L`. -/
@[simp, grind =]
theorem mem_pnatMclos {d : ℕ} {L : Finset (Fin d → ℕ+)} {x : Fin d → ℕ+} :
    x ∈ pnatMclos L ↔ ∃ y ∈ L, x ≤ y := by
  simp [pnatMclos, Pi.le_def]

/-- The monotone closure `pnatMclos L` is always downward closed (`IsPnatMonotone`). -/
theorem isPnatMonotone_pnatMclos {d : ℕ} (L : Finset (Fin d → ℕ+)) :
    IsPnatMonotone (pnatMclos L) := by
  intro x y hy hxy
  obtain ⟨z, hz, hyz⟩ := mem_pnatMclos.mp hy
  exact mem_pnatMclos.mpr ⟨z, hz, hxy.trans hyz⟩

/-- Every monotone finite subset `L ⊆ (ℕ+)^d` is the monotone closure of its extreme points. -/
theorem pnatMclos_pnatExtr_eq {d : ℕ} {L : Finset (Fin d → ℕ+)} (hL : IsPnatMonotone L) :
    pnatMclos (pnatExtr L) = L := by
  ext x
  rw [mem_pnatMclos]
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact hL (mem_pnatExtr.mp hy).1 hxy
  · intro hx
    let upper : Finset (Fin d → ℕ+) := L.filter (x ≤ ·)
    have hne : upper.Nonempty := ⟨x, mem_filter.mpr ⟨hx, le_rfl⟩⟩
    obtain ⟨y, hyu, hym⟩ := exists_max_image upper (fun z ↦ ∑ i : Fin d, (z i : ℕ)) hne
    rw [mem_filter] at hyu
    refine ⟨y, mem_pnatExtr.mpr ⟨hyu.1, fun z hz hyz ↦ ?_⟩, hyu.2⟩
    have hzu : z ∈ upper := mem_filter.mpr ⟨hz, hyu.2.trans hyz⟩
    have hsum := hym z hzu
    by_contra hne_zy
    have hlt_coord : ∃ i : Fin d, y i < z i := by
      by_contra! hle
      exact hne_zy (le_antisymm (fun i ↦ hle i) hyz)
    obtain ⟨i₀, hi₀⟩ := hlt_coord
    have hsum_lt : (∑ i : Fin d, (y i : ℕ)) < ∑ i : Fin d, (z i : ℕ) :=
      Finset.sum_lt_sum (fun i _ ↦ show (y i : ℕ) ≤ (z i : ℕ) from hyz i)
        ⟨i₀, mem_univ i₀, show (y i₀ : ℕ) < (z i₀ : ℕ) from hi₀⟩
    exact hsum_lt.not_ge hsum

/-- A family `ℱ` on `Fin n` is colexicographically monotone if every $1$-dimensional section of
`ℱ` is an initial segment of `Colex` on `r`-subsets of `Fin n`. -/
def IsTupleColexMonotone {n d : ℕ} (ℱ : Finset (Fin d → Finset (Fin n))) (r : ℕ) : Prop :=
  ∀ i : Fin d, ∀ S : Fin d → Finset (Fin n), Colex.IsInitSeg (coordSection ℱ i S) r

/-- Definitional unfolding of `IsTupleColexMonotone`. -/
theorem isTupleColexMonotone_def {n d : ℕ} (ℱ : Finset (Fin d → Finset (Fin n))) (r : ℕ) :
    IsTupleColexMonotone ℱ r =
      (∀ i : Fin d, ∀ S : Fin d → Finset (Fin n), Colex.IsInitSeg (coordSection ℱ i S) r) := by
  rfl

/-- Every colexicographically monotone family of parameter `r` is `r`-uniform. -/
theorem IsTupleColexMonotone.sized {n d r : ℕ} {ℱ : Finset (Fin d → Finset (Fin n))}
    (hℱ : IsTupleColexMonotone ℱ r) : IsTupleSized ℱ r := by
  rw [isTupleSized_iff]
  intro S hS i
  have hmem : S i ∈ coordSection ℱ i S := by
    rw [mem_coordSection, Function.update_eq_self]
    exact hS
  exact (hℱ i S).1 hmem

/-- The rank image `tupleColexRanks n r ℱ` of a colexicographically monotone family is
`IsPnatMonotone`. -/
theorem IsTupleColexMonotone.isPnatMonotone_tupleColexRanks {n d r : ℕ}
    {ℱ : Finset (Fin d → Finset (Fin n))} (hℱ : IsTupleColexMonotone ℱ r) :
    IsPnatMonotone (tupleColexRanks n r ℱ) := by
  intro x y hy hxy
  obtain ⟨S, hS, rfl⟩ := mem_tupleColexRanks.mp hy
  have hmem_of_step : ∀ (k : ℕ) (hk : k ≤ d),
      ∃ T ∈ ℱ, (∀ i : Fin d, i.val < k → colexRankPNat n r (T i) = x i) ∧
        (∀ i : Fin d, k ≤ i.val → T i = S i) := by
    intro k hk
    induction k with
    | zero => exact ⟨S, hS, fun i hi ↦ (Nat.not_lt_zero _ hi).elim, fun _ _ ↦ rfl⟩
    | succ k ih =>
      obtain ⟨T, hT, hlt, hge⟩ := ih (Nat.le_of_succ_le hk)
      let i₀ : Fin d := ⟨k, hk⟩
      have hTi₀ : #(T i₀) = r := isTupleSized_iff.mp hℱ.sized hT i₀
      have hxi₀ : (x i₀ : ℕ) ≤ n.choose r :=
        le_trans (hxy i₀) (colexRankPNat_le_choose (isTupleSized_iff.mp hℱ.sized hS i₀))
      obtain ⟨A, hAr, hArank⟩ := exists_colexRankPNat_eq hxi₀
      have hle_Ti₀ : colexRankPNat n r A ≤ colexRankPNat n r (T i₀) := by
        rw [hArank, hge i₀ le_rfl]
        exact hxy i₀
      have hcolex_le : toColex A ≤ toColex (T i₀) :=
        (colexRankPNat_le_iff hAr hTi₀).mp hle_Ti₀
      have hA_sec : A ∈ coordSection ℱ i₀ T := by
        rcases hcolex_le.eq_or_lt with heq | hlt_c
        · rw [toColex_inj.mp heq, mem_coordSection, Function.update_eq_self]; exact hT
        · exact (hℱ i₀ T).2 (by rw [mem_coordSection, Function.update_eq_self]; exact hT)
            ⟨hlt_c, hAr⟩
      refine ⟨Function.update T i₀ A, mem_coordSection.mp hA_sec, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | hi_eq
        · rw [Function.update_of_ne (Fin.ne_of_val_ne hi_lt.ne)]; exact hlt i hi_lt
        · have hii₀ : i = i₀ := Fin.ext hi_eq
          subst hii₀; simpa using hArank
      · have hne : i ≠ i₀ := Fin.ne_of_val_ne (by change (i : ℕ) ≠ k; omega)
        rw [Function.update_of_ne hne]; exact hge i (Nat.le_of_succ_le hi)
  obtain ⟨T, hT, hT_eq, _⟩ := hmem_of_step d le_rfl
  exact mem_tupleColexRanks.mpr ⟨T, hT, funext fun i ↦ hT_eq i i.isLt⟩

/-- Every $0$-uniform family on `Fin n` is automatically colexicographically monotone. -/
theorem isTupleColexMonotone_of_zero {n d : ℕ} {ℱ : Finset (Fin d → Finset (Fin n))}
    (hℱ : IsTupleSized ℱ 0) : IsTupleColexMonotone ℱ 0 := by
  intro i S
  refine ⟨fun A hA ↦ ?_, fun A B hA ⟨_, hBcard⟩ ↦ ?_⟩
  · simpa using isTupleSized_iff.mp hℱ (mem_coordSection.mp hA) i
  · have hA0 : #A = 0 := by simpa using isTupleSized_iff.mp hℱ (mem_coordSection.mp hA) i
    rwa [card_eq_zero.mp hBcard, ← card_eq_zero.mp hA0]

/-- The empty family is colexicographically monotone for every uniformity `r`. -/
theorem isTupleColexMonotone_empty (n d r : ℕ) :
    IsTupleColexMonotone (∅ : Finset (Fin d → Finset (Fin n))) r := by
  intro i S
  have hsec : coordSection (∅ : Finset (Fin d → Finset (Fin n))) i S = ∅ := by
    ext A; simp
  rw [hsec]
  exact Colex.isInitSeg_empty

/-- The Kruskal–Katona function `KK_r(m)`: cardinality of the shadow of the colexicographic
initial segment of length `m` in `Fin n`. -/
def kruskalKatonaNat (n r m : ℕ) : ℕ :=
  #(∂ (colexInitSeg n r m))

/-- Definitional unfolding of `kruskalKatonaNat`. -/
theorem kruskalKatonaNat_def (n r m : ℕ) :
    kruskalKatonaNat n r m = #(∂ (colexInitSeg n r m)) := by
  rfl

/-- Monotonicity of `kruskalKatonaNat n r m` in `m`. -/
theorem kruskalKatonaNat_mono {n r m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    kruskalKatonaNat n r m₁ ≤ kruskalKatonaNat n r m₂ :=
  card_le_card (shadow_mono (colexInitSeg_mono h))

/-- Positivity of `kruskalKatonaNat n r m` when `1 ≤ r ≤ n` and `1 ≤ m`. -/
theorem kruskalKatonaNat_pos {n r m : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (hm : 1 ≤ m) :
    1 ≤ kruskalKatonaNat n r m := by
  have hch : 1 ≤ n.choose r := Nat.choose_pos hrn
  obtain ⟨A, hA⟩ := card_pos.mp
    (by rw [card_colexInitSeg]; exact lt_min (by omega) (by omega) : 0 < #(colexInitSeg n r m))
  obtain ⟨x, hx⟩ := card_pos.mp (by rw [sized_colexInitSeg n r m hA]; omega : 0 < #A)
  exact card_pos.mpr ⟨A.erase x, mem_shadow_iff.mpr ⟨A, hA, x, hx, rfl⟩⟩

/-- Kruskal–Katona inequality: every `r`-uniform family `𝒜` on `Fin n` has shadow at least
`kruskalKatonaNat n r #𝒜`. -/
theorem kruskalKatonaNat_le_card_shadow {n r : ℕ} {𝒜 : Finset (Finset (Fin n))}
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized r) :
    kruskalKatonaNat n r #𝒜 ≤ #(∂ 𝒜) := by
  have hle : #𝒜 ≤ n.choose r := by
    have hsub : 𝒜 ⊆ (univ : Finset (Fin n)).powersetCard r := fun A hA ↦
      mem_powersetCard_univ.mpr (h𝒜 hA)
    simpa [card_powersetCard] using card_le_card hsub
  exact kruskal_katona h𝒜 (card_colexInitSeg_of_le hle).le (isInitSeg_colexInitSeg n r #𝒜)

/-- The shadow of a colexicographic initial segment of `r`-sets (`1 ≤ r`) is the colexicographic
initial segment of `(r - 1)`-sets of size `kruskalKatonaNat n r m`. -/
theorem shadow_colexInitSeg_eq {n r m : ℕ} (hr : 1 ≤ r) :
    ∂ (colexInitSeg n r m) = colexInitSeg n (r - 1) (kruskalKatonaNat n r m) := by
  have his : Colex.IsInitSeg (∂ (colexInitSeg n r m)) (r - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
    simpa [Nat.add_sub_cancel] using (isInitSeg_colexInitSeg n (k + 1) m).shadow
  rw [isInitSeg_iff_eq_colexInitSeg.mp his, kruskalKatonaNat_def]

/-- `ℕ+`-valued Kruskal–Katona function `KK_r : ℕ+ → ℕ+`. -/
def kruskalKatonaPNat (n r : ℕ) (m : ℕ+) : ℕ+ :=
  ⟨max 1 (kruskalKatonaNat n r m), by omega⟩

/-- When `1 ≤ r ≤ n`, the underlying natural number of `kruskalKatonaPNat n r m` is
`kruskalKatonaNat n r m`. -/
theorem kruskalKatonaPNat_coe {n r : ℕ} {m : ℕ+} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (kruskalKatonaPNat n r m : ℕ) = kruskalKatonaNat n r m :=
  max_eq_right (kruskalKatonaNat_pos hr hrn m.pos)

/-- Monotonicity of `kruskalKatonaPNat n r m` in `m : ℕ+`. -/
theorem kruskalKatonaPNat_mono {n r : ℕ} {m₁ m₂ : ℕ+} (h : m₁ ≤ m₂) :
    kruskalKatonaPNat n r m₁ ≤ kruskalKatonaPNat n r m₂ :=
  show (kruskalKatonaPNat n r m₁ : ℕ) ≤ kruskalKatonaPNat n r m₂ from
    max_le_max le_rfl (kruskalKatonaNat_mono h)

end ColexRanks

end Papers.arxiv_1009_2375
