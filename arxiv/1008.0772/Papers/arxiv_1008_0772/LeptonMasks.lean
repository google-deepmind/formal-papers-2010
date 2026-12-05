module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akbar Dehghan Nezhad, Mehdi Nadjafikhah,
   Seyed Mohammad Moosavi Nejad, "The algebraic hyperstructure of elementary particles in
   physical theory", arXiv:1008.0772 (v1), https://arxiv.org/abs/1008.0772v1, DOI:
   https://doi.org/10.1007/s12648-012-0151-x. Original paper copyright (c) 2010 the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1008_0772.Leptons

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# 12-Bit Mask Isomorphism and Hyperoperation Bridge (`arXiv:1008.0772v1`)

This module establishes the canonical bijection `maskEquivFinset : Fin 4096 ≃ Finset Lepton`,
exact `12 × 12` bitmask lookup tables `tableMaskFast` and `consMaskFast` for `leptonTableOp` and
`leptonConservationOp`, bitwise characterizations of iterated hyperproducts, weak associativity,
reproduction, closed and reproductive $H_v$-subgroups, and finite domain splitting lemmas.

## Main declarations
- `Papers.arxiv_1008_0772.maskOfBoolPred`, `Papers.arxiv_1008_0772.finsetToMask`,
  `Papers.arxiv_1008_0772.maskToFinset`, `Papers.arxiv_1008_0772.maskEquivFinset`:
  12-bit mask encoding and bijection `Fin 4096 ≃ Finset Lepton`.
- `Papers.arxiv_1008_0772.HopMaskSpec`, `Papers.arxiv_1008_0772.tableMaskFast`,
  `Papers.arxiv_1008_0772.consMaskFast`: verified `12 × 12` bitmask tables for `leptonTableOp`
  and `leptonConservationOp`.
- `Papers.arxiv_1008_0772.hopLeft_subset_hopRight_iff_mask`,
  `Papers.arxiv_1008_0772.hopRight_subset_hopLeft_iff_mask`,
  `Papers.arxiv_1008_0772.hopRight_eq_hopLeft_iff_mask`,
  `Papers.arxiv_1008_0772.hopInter_nonempty_iff_mask`,
  `Papers.arxiv_1008_0772.reprod_left_iff_mask`,
  `Papers.arxiv_1008_0772.reprod_right_iff_mask`: bitmask equivalences for associativity,
  weak associativity, and reproduction.
- `Papers.arxiv_1008_0772.isHvSubgroup_maskToFinset_iff`,
  `Papers.arxiv_1008_0772.isReproductiveHvSubgroup_maskToFinset_iff`,
  `Papers.arxiv_1008_0772.card_maskToFinset_eq_popCount12`: bitmask equivalences for closed and
  reproductive $H_v$-subgroups and subgroup cardinality.
- `Papers.arxiv_1008_0772.forall_fin4096_iff`,
  `Papers.arxiv_1008_0772.forall_fin4096_chunk32_iff`,
  `Papers.arxiv_1008_0772.exists_fin4096_iff`,
  `Papers.arxiv_1008_0772.forall_fin75_pair_iff`: bounded-size domain decomposition lemmas.

## Source correspondence
- Computational bitmask bridge supporting Sections 4–5 of `arXiv:1008.0772v1`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_1008_0772

private lemma testBit_one_shiftLeft (a b : Nat) :
    (1 <<< a).testBit b = decide (a = b) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hab : a = b
  · subst hab
    simp
  · by_cases hle : a ≤ b
    · cases hsub : b - a with
      | zero => omega
      | succ n => simp [hle, Nat.testBit_succ, hab]
    · simp [hle, hab]

private lemma one_shiftLeft_lt_4096 (i : Fin 12) : 1 <<< i.val < 4096 := by
  fin_cases i <;> decide

private lemma lt_two_pow_of_lt_4096_of_le {x k : Nat} (hx : x < 4096) (hk : 12 ≤ k) :
    x < 2 ^ k := by
  have h2 : (4096 : Nat) ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
  exact lt_of_lt_of_le hx h2

private lemma foldr_or_lt_4096 {α : Type*} (f : α → Nat) (hf : ∀ x, f x < 4096)
    (l : List α) : l.foldr (fun x acc ↦ f x ||| acc) 0 < 4096 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    change f x ||| xs.foldr (fun y acc ↦ f y ||| acc) 0 < 2 ^ 12
    exact Nat.or_lt_two_pow (hf x) ih

private lemma testBit_foldr_or {α : Type*} (f : α → Nat) (l : List α) (k : Nat) :
    (l.foldr (fun x acc ↦ f x ||| acc) 0).testBit k = l.any fun x ↦ (f x).testBit k := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [Nat.testBit_or, ih]

/-- Fast 12-bit mask encoding of a Boolean predicate `p : Lepton → Bool`. -/
def maskOfBoolPred (p : Lepton → Bool) : Nat :=
  allLeptons.foldr (fun x acc ↦ (if p x then 1 <<< (Lepton.toFin x).val else 0) ||| acc) 0

/-- `maskOfBoolPred p` is strictly less than `4096`. -/
theorem maskOfBoolPred_lt_4096 (p : Lepton → Bool) : maskOfBoolPred p < 4096 := by
  refine foldr_or_lt_4096 _ (fun x ↦ ?_) allLeptons
  split_ifs
  · exact one_shiftLeft_lt_4096 (Lepton.toFin x)
  · decide

/-- Bit-test characterization of `maskOfBoolPred`. -/
@[simp] theorem testBit_maskOfBoolPred (p : Lepton → Bool) (z : Lepton) :
    (maskOfBoolPred p).testBit (Lepton.toFin z).val = p z := by
  rw [maskOfBoolPred, testBit_foldr_or]
  have hterm : ∀ x : Lepton,
      (if p x then 1 <<< (Lepton.toFin x).val else 0).testBit (Lepton.toFin z).val =
        (p x && (x == z)) := fun x ↦ by
    cases hpx : p x
    · simp
    · simp only [↓reduceIte, testBit_one_shiftLeft, Bool.true_and]
      by_cases hxz : x = z
      · subst hxz
        simp
      · have hne : (Lepton.toFin x).val ≠ (Lepton.toFin z).val := fun h ↦
          hxz (Lepton.toFin_injective (Fin.ext h))
        simp [hne, beq_eq_false_iff_ne.mpr hxz]
  simp only [hterm]
  cases hpz : p z
  · rw [Bool.eq_false_iff]
    intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨x, _, hx⟩
    rw [Bool.and_eq_true, beq_iff_eq] at hx
    rw [hx.2] at hx
    exact Bool.false_ne_true (hpz ▸ hx.1)
  · rw [List.any_eq_true]
    exact ⟨z, mem_allLeptons z, by simp [hpz]⟩

/-- Encodes a `Finset Lepton` as a 12-bit mask in `Fin 4096`. -/
def finsetToMask (S : Finset Lepton) : Fin 4096 :=
  ⟨maskOfBoolPred (fun x ↦ decide (x ∈ S)), maskOfBoolPred_lt_4096 _⟩

/-- Decodes a 12-bit mask `m : Fin 4096` to a `Finset Lepton`. -/
def maskToFinset (m : Fin 4096) : Finset Lepton :=
  Finset.univ.filter fun x ↦ m.val.testBit (Lepton.toFin x).val

/-- Membership characterization for `maskToFinset`. -/
@[simp] theorem mem_maskToFinset_iff (m : Fin 4096) (x : Lepton) :
    x ∈ maskToFinset m ↔ m.val.testBit (Lepton.toFin x).val = true := by
  simp [maskToFinset]

/-- Bit-test characterization of `finsetToMask`. -/
@[simp] theorem testBit_finsetToMask (S : Finset Lepton) (z : Lepton) :
    (finsetToMask S).val.testBit (Lepton.toFin z).val = decide (z ∈ S) :=
  testBit_maskOfBoolPred (fun x ↦ decide (x ∈ S)) z

/-- Round-trip `maskToFinset (finsetToMask S) = S`. -/
@[simp] theorem maskToFinset_finsetToMask (S : Finset Lepton) :
    maskToFinset (finsetToMask S) = S := by
  ext x
  simp

/-- Round-trip `finsetToMask (maskToFinset m) = m`. -/
@[simp] theorem finsetToMask_maskToFinset (m : Fin 4096) :
    finsetToMask (maskToFinset m) = m := by
  ext
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  by_cases hk : k < 12
  · have h1 := testBit_finsetToMask (maskToFinset m) (Lepton.ofFin ⟨k, hk⟩)
    simpa [mem_maskToFinset_iff] using h1
  · have hge : 12 ≤ k := by omega
    have hl1 := lt_two_pow_of_lt_4096_of_le (finsetToMask (maskToFinset m)).isLt hge
    have hl2 := lt_two_pow_of_lt_4096_of_le m.isLt hge
    rw [Nat.testBit_lt_two_pow hl1, Nat.testBit_lt_two_pow hl2]

/-- Bijection `Fin 4096 ≃ Finset Lepton`. -/
def maskEquivFinset : Fin 4096 ≃ Finset Lepton where
  toFun := maskToFinset
  invFun := finsetToMask
  left_inv := finsetToMask_maskToFinset
  right_inv := maskToFinset_finsetToMask

/-- Forward evaluation of `maskEquivFinset`. -/
@[simp] theorem maskEquivFinset_apply (m : Fin 4096) :
    maskEquivFinset m = maskToFinset m := rfl

/-- Inverse evaluation of `maskEquivFinset`. -/
@[simp] theorem maskEquivFinset_symm_apply (S : Finset Lepton) :
    maskEquivFinset.symm S = finsetToMask S := rfl

/-- Every subset `K : Set Lepton` is the coercion of `maskToFinset m` for some `m : Fin 4096`. -/
theorem exists_maskToFinset_coe_eq (K : Set Lepton) :
    ∃ m : Fin 4096, (maskToFinset m : Set Lepton) = K := by
  classical
  refine ⟨finsetToMask (Finset.univ.filter fun x ↦ x ∈ K), ?_⟩
  ext x
  simp

/-- 12-bit mask of cell `(i, j)` in the printed interaction hyperoperation. -/
def tableMask (i j : Fin 12) : Nat :=
  maskOfBoolPred (inTableBool (Lepton.ofFin i) (Lepton.ofFin j))

/-- `tableMask i j < 4096`. -/
theorem tableMask_lt_4096 (i j : Fin 12) : tableMask i j < 4096 :=
  maskOfBoolPred_lt_4096 _

/-- Bit-test characterization of membership in `leptonTableOp`. -/
theorem mem_leptonTableOp_iff_testBit (a b z : Lepton) :
    z ∈ leptonTableOp a b ↔
      (tableMask (Lepton.toFin a) (Lepton.toFin b)).testBit (Lepton.toFin z).val = true := by
  rw [mem_leptonTableOp_iff_bool, tableMask, testBit_maskOfBoolPred,
    Lepton.ofFin_toFin, Lepton.ofFin_toFin]

/-- 12-bit mask of cell `(i, j)` in the physical conservation-law hyperoperation. -/
def consMask (i j : Fin 12) : Nat :=
  maskOfBoolPred (inConsBool (Lepton.ofFin i) (Lepton.ofFin j))

/-- `consMask i j < 4096`. -/
theorem consMask_lt_4096 (i j : Fin 12) : consMask i j < 4096 :=
  maskOfBoolPred_lt_4096 _

/-- Bit-test characterization of membership in `leptonConservationOp`. -/
theorem mem_leptonConservationOp_iff_testBit (a b z : Lepton) :
    z ∈ leptonConservationOp a b ↔
      (consMask (Lepton.toFin a) (Lepton.toFin b)).testBit (Lepton.toFin z).val = true := by
  rw [mem_leptonConservationOp_iff_bool, consMask, testBit_maskOfBoolPred,
    Lepton.ofFin_toFin, Lepton.ofFin_toFin]

/-- Specification that a `12 × 12` bitmask table `M` encodes a binary hyperoperation on `Lepton`. -/
def HopMaskSpec (hop : Lepton → Lepton → Set Lepton) (M : Fin 12 → Fin 12 → Nat) : Prop :=
  (∀ a b z : Lepton, z ∈ hop a b ↔ (M a.toFin b.toFin).testBit z.toFin.val = true) ∧
  (∀ i j : Fin 12, M i j < 4096)

/-- `tableMask` faithfully encodes `leptonTableOp`. -/
theorem hopMaskSpec_leptonTableOp : HopMaskSpec leptonTableOp tableMask :=
  ⟨mem_leptonTableOp_iff_testBit, tableMask_lt_4096⟩

/-- `consMask` faithfully encodes `leptonConservationOp`. -/
theorem hopMaskSpec_leptonConservationOp : HopMaskSpec leptonConservationOp consMask :=
  ⟨mem_leptonConservationOp_iff_testBit, consMask_lt_4096⟩

/-- Precomputed 12-row table of 12-bit masks for `leptonTableOp`. -/
def tableRowList : Fin 12 → List Nat
  | ⟨0, _⟩ => [1, 3, 4095, 2457, 17, 51, 195, 129, 257, 771, 3075, 2049]
  | ⟨1, _⟩ => [3, 2, 1638, 4095, 51, 34, 66, 195, 771, 514, 1026, 3075]
  | ⟨2, _⟩ => [4095, 1638, 4, 12, 60, 36, 68, 204, 780, 516, 1028, 3084]
  | ⟨3, _⟩ => [2457, 4095, 132, 8, 24, 60, 204, 136, 264, 780, 3084, 2056]
  | ⟨4, _⟩ => [17, 51, 60, 24, 16, 48, 4095, 2457, 272, 816, 3120, 2064]
  | ⟨5, _⟩ => [51, 34, 36, 60, 48, 32, 1638, 4095, 816, 544, 1056, 3120]
  | ⟨6, _⟩ => [195, 66, 68, 204, 4095, 1638, 64, 192, 960, 576, 1088, 3264]
  | ⟨7, _⟩ => [129, 195, 204, 136, 2457, 4095, 192, 128, 384, 960, 3264, 2176]
  | ⟨8, _⟩ => [257, 771, 780, 264, 272, 816, 960, 384, 256, 768, 4095, 2457]
  | ⟨9, _⟩ => [771, 514, 516, 780, 816, 544, 576, 960, 768, 512, 1638, 4095]
  | ⟨10, _⟩ => [3075, 1026, 1028, 3084, 3120, 1056, 1088, 3264, 4095, 1638, 1024, 3072]
  | ⟨11, _⟩ => [2049, 3075, 3084, 2056, 2064, 3120, 3264, 2176, 2457, 4095, 3072, 2048]

/-- Precomputed `12 × 12` bitmask lookup table for `leptonTableOp`. -/
def tableMaskFast (i j : Fin 12) : Nat :=
  (tableRowList i).getD j.val 0

/-- Precomputed `12 × 12` bitmask lookup table for `leptonConservationOp`. -/
def consMaskFast (i j : Fin 12) : Nat :=
  if i == 3 && j == 2 then 12 else (tableRowList i).getD j.val 0

private lemma tableMaskFast_row_eq (i : Fin 12) :
    ∀ j : Fin 12, tableMaskFast i j = tableMask i j := by
  fin_cases i <;> decide

/-- Agreement between `tableMaskFast` and `tableMask`. -/
@[simp] theorem tableMaskFast_eq (i j : Fin 12) : tableMaskFast i j = tableMask i j :=
  tableMaskFast_row_eq i j

private lemma consMaskFast_row_eq (i : Fin 12) :
    ∀ j : Fin 12, consMaskFast i j = consMask i j := by
  fin_cases i <;> decide

/-- Agreement between `consMaskFast` and `consMask`. -/
@[simp] theorem consMaskFast_eq (i j : Fin 12) : consMaskFast i j = consMask i j :=
  consMaskFast_row_eq i j

/-- `tableMaskFast` faithfully encodes `leptonTableOp`. -/
theorem hopMaskSpec_leptonTableOp_fast : HopMaskSpec leptonTableOp tableMaskFast :=
  ⟨fun a b z ↦ by simpa only [tableMaskFast_eq] using hopMaskSpec_leptonTableOp.1 a b z,
    fun i j ↦ by rw [tableMaskFast_eq]; exact hopMaskSpec_leptonTableOp.2 i j⟩

/-- `consMaskFast` faithfully encodes `leptonConservationOp`. -/
theorem hopMaskSpec_leptonConservationOp_fast : HopMaskSpec leptonConservationOp consMaskFast :=
  ⟨fun a b z ↦ by simpa only [consMaskFast_eq] using hopMaskSpec_leptonConservationOp.1 a b z,
    fun i j ↦ by rw [consMaskFast_eq]; exact hopMaskSpec_leptonConservationOp.2 i j⟩

/-- Bitwise left lifting `a ⊗ B` on 12-bit masks for a mask table `M`. -/
def maskHopLeft (M : Fin 12 → Fin 12 → Nat) (i : Fin 12) (m : Nat) : Nat :=
  fin12List.foldr (fun j acc ↦ (if m.testBit j.val then M i j else 0) ||| acc) 0

/-- Bitwise right lifting `A ⊗ c` on 12-bit masks for a mask table `M`. -/
def maskHopRight (M : Fin 12 → Fin 12 → Nat) (m : Nat) (k : Fin 12) : Nat :=
  fin12List.foldr (fun j acc ↦ (if m.testBit j.val then M j k else 0) ||| acc) 0

/-- Upper bound `maskHopLeft M i m < 4096` when all entries of `M` are `< 4096`. -/
theorem maskHopLeft_lt_4096 {M : Fin 12 → Fin 12 → Nat} (hM : ∀ i j, M i j < 4096)
    (i : Fin 12) (m : Nat) : maskHopLeft M i m < 4096 := by
  refine foldr_or_lt_4096 _ (fun j ↦ ?_) fin12List
  split_ifs
  · exact hM i j
  · decide

/-- Upper bound `maskHopRight M m k < 4096` when all entries of `M` are `< 4096`. -/
theorem maskHopRight_lt_4096 {M : Fin 12 → Fin 12 → Nat} (hM : ∀ i j, M i j < 4096)
    (m : Nat) (k : Fin 12) : maskHopRight M m k < 4096 := by
  refine foldr_or_lt_4096 _ (fun j ↦ ?_) fin12List
  split_ifs
  · exact hM j k
  · decide

/-- Bit-test characterization of `maskHopLeft`. -/
theorem testBit_maskHopLeft (M : Fin 12 → Fin 12 → Nat) (i : Fin 12) (m : Nat) (z : Lepton) :
    (maskHopLeft M i m).testBit z.toFin.val = true ↔
      ∃ j : Fin 12, m.testBit j.val = true ∧ (M i j).testBit z.toFin.val = true := by
  rw [maskHopLeft, testBit_foldr_or, List.any_eq_true]
  constructor
  · rintro ⟨j, _, hj⟩
    by_cases hm : m.testBit j.val = true
    · simp only [hm, ↓reduceIte] at hj
      exact ⟨j, hm, hj⟩
    · simp [hm] at hj
  · rintro ⟨j, hm, hj⟩
    exact ⟨j, mem_fin12List j, by simp [hm, hj]⟩

/-- Bit-test characterization of `maskHopRight`. -/
theorem testBit_maskHopRight (M : Fin 12 → Fin 12 → Nat) (m : Nat) (k : Fin 12) (z : Lepton) :
    (maskHopRight M m k).testBit z.toFin.val = true ↔
      ∃ j : Fin 12, m.testBit j.val = true ∧ (M j k).testBit z.toFin.val = true := by
  rw [maskHopRight, testBit_foldr_or, List.any_eq_true]
  constructor
  · rintro ⟨j, _, hj⟩
    by_cases hm : m.testBit j.val = true
    · simp only [hm, ↓reduceIte] at hj
      exact ⟨j, hm, hj⟩
    · simp [hm] at hj
  · rintro ⟨j, hm, hj⟩
    exact ⟨j, mem_fin12List j, by simp [hm, hj]⟩

/-- Bit-test characterization of `Hyperop.hopLeft hop a (hop b c)`. -/
theorem mem_hopLeft_hop_iff_testBit {hop : Lepton → Lepton → Set Lepton}
    {M : Fin 12 → Fin 12 → Nat} (hM : HopMaskSpec hop M) (a b c z : Lepton) :
    z ∈ Hyperop.hopLeft hop a (hop b c) ↔
      (maskHopLeft M a.toFin (M b.toFin c.toFin)).testBit z.toFin.val = true := by
  rw [Hyperop.mem_hopLeft_iff, testBit_maskHopLeft]
  constructor
  · rintro ⟨u, hu, hzu⟩
    exact ⟨u.toFin, (hM.1 b c u).mp hu,
      by simpa only [Lepton.ofFin_toFin] using (hM.1 a u z).mp hzu⟩
  · rintro ⟨j, hj, hzj⟩
    refine ⟨Lepton.ofFin j, (hM.1 b c (Lepton.ofFin j)).mpr (by simpa using hj), ?_⟩
    rw [hM.1]
    simpa only [Lepton.toFin_ofFin] using hzj

/-- Bit-test characterization of `Hyperop.hopRight hop (hop a b) c`. -/
theorem mem_hopRight_hop_iff_testBit {hop : Lepton → Lepton → Set Lepton}
    {M : Fin 12 → Fin 12 → Nat} (hM : HopMaskSpec hop M) (a b c z : Lepton) :
    z ∈ Hyperop.hopRight hop (hop a b) c ↔
      (maskHopRight M (M a.toFin b.toFin) c.toFin).testBit z.toFin.val = true := by
  rw [Hyperop.mem_hopRight_iff, testBit_maskHopRight]
  constructor
  · rintro ⟨u, hu, hzu⟩
    exact ⟨u.toFin, (hM.1 a b u).mp hu,
      by simpa only [Lepton.ofFin_toFin] using (hM.1 u c z).mp hzu⟩
  · rintro ⟨j, hj, hzj⟩
    refine ⟨Lepton.ofFin j, (hM.1 a b (Lepton.ofFin j)).mpr (by simpa using hj), ?_⟩
    rw [hM.1]
    simpa only [Lepton.toFin_ofFin] using hzj

/-- Bitwise subset equivalence for two numbers strictly below `4096`. -/
theorem bit_subset_iff_or_eq {x y : Nat} (hx : x < 4096) (hy : y < 4096) :
    (∀ z : Lepton, x.testBit z.toFin.val = true → y.testBit z.toFin.val = true) ↔
      ((x ||| y) == y) = true := by
  rw [beq_iff_eq]
  constructor
  · intro hsub
    refine Nat.eq_of_testBit_eq fun k ↦ ?_
    rw [Nat.testBit_or]
    by_cases hk : k < 12
    · have hk' := hsub (Lepton.ofFin ⟨k, hk⟩)
      simp only [Lepton.toFin_ofFin] at hk'
      cases h1 : x.testBit k
      · simp
      · simp [hk' h1]
    · have hge : 12 ≤ k := by omega
      rw [Nat.testBit_lt_two_pow (lt_two_pow_of_lt_4096_of_le hx hge),
        Nat.testBit_lt_two_pow (lt_two_pow_of_lt_4096_of_le hy hge)]
      simp
  · intro hor z hz
    have hbit := congrArg (fun n ↦ n.testBit z.toFin.val) hor
    rw [Nat.testBit_or, hz, Bool.true_or] at hbit
    exact hbit.symm

/-- Bitwise equality equivalence for two numbers strictly below `4096`. -/
theorem bit_eq_iff_beq {x y : Nat} (hx : x < 4096) (hy : y < 4096) :
    (∀ z : Lepton, x.testBit z.toFin.val = true ↔ y.testBit z.toFin.val = true) ↔
      (x == y) = true := by
  rw [beq_iff_eq]
  constructor
  · intro hiff
    refine Nat.eq_of_testBit_eq fun k ↦ ?_
    by_cases hk : k < 12
    · have hk' := hiff (Lepton.ofFin ⟨k, hk⟩)
      simp only [Lepton.toFin_ofFin, Bool.coe_iff_coe] at hk'
      exact hk'
    · have hge : 12 ≤ k := by omega
      rw [Nat.testBit_lt_two_pow (lt_two_pow_of_lt_4096_of_le hx hge),
        Nat.testBit_lt_two_pow (lt_two_pow_of_lt_4096_of_le hy hge)]
  · intro hxy z
    rw [hxy]

/-- Bitmask characterization of `hopLeft hop a (hop b c) ⊆ hopRight hop (hop a b) c`. -/
theorem hopLeft_subset_hopRight_iff_mask {hop : Lepton → Lepton → Set Lepton}
    {M : Fin 12 → Fin 12 → Nat} (hM : HopMaskSpec hop M) (a b c : Lepton) :
    Hyperop.hopLeft hop a (hop b c) ⊆ Hyperop.hopRight hop (hop a b) c ↔
      ((maskHopLeft M a.toFin (M b.toFin c.toFin) |||
        maskHopRight M (M a.toFin b.toFin) c.toFin) ==
        maskHopRight M (M a.toFin b.toFin) c.toFin) = true := by
  simp only [Set.subset_def, mem_hopLeft_hop_iff_testBit hM, mem_hopRight_hop_iff_testBit hM]
  exact bit_subset_iff_or_eq (maskHopLeft_lt_4096 hM.2 _ _) (maskHopRight_lt_4096 hM.2 _ _)

/-- Bitmask characterization of `hopRight hop (hop a b) c ⊆ hopLeft hop a (hop b c)`. -/
theorem hopRight_subset_hopLeft_iff_mask {hop : Lepton → Lepton → Set Lepton}
    {M : Fin 12 → Fin 12 → Nat} (hM : HopMaskSpec hop M) (a b c : Lepton) :
    Hyperop.hopRight hop (hop a b) c ⊆ Hyperop.hopLeft hop a (hop b c) ↔
      ((maskHopRight M (M a.toFin b.toFin) c.toFin |||
        maskHopLeft M a.toFin (M b.toFin c.toFin)) ==
        maskHopLeft M a.toFin (M b.toFin c.toFin)) = true := by
  simp only [Set.subset_def, mem_hopLeft_hop_iff_testBit hM, mem_hopRight_hop_iff_testBit hM]
  exact bit_subset_iff_or_eq (maskHopRight_lt_4096 hM.2 _ _) (maskHopLeft_lt_4096 hM.2 _ _)

/-- Bitmask characterization of `hopRight hop (hop a b) c = hopLeft hop a (hop b c)`. -/
theorem hopRight_eq_hopLeft_iff_mask {hop : Lepton → Lepton → Set Lepton}
    {M : Fin 12 → Fin 12 → Nat} (hM : HopMaskSpec hop M) (a b c : Lepton) :
    Hyperop.hopRight hop (hop a b) c = Hyperop.hopLeft hop a (hop b c) ↔
      (maskHopRight M (M a.toFin b.toFin) c.toFin ==
        maskHopLeft M a.toFin (M b.toFin c.toFin)) = true := by
  simp only [Set.ext_iff, mem_hopLeft_hop_iff_testBit hM, mem_hopRight_hop_iff_testBit hM]
  exact bit_eq_iff_beq (maskHopRight_lt_4096 hM.2 _ _) (maskHopLeft_lt_4096 hM.2 _ _)

/-- Bitmask characterization of `(hopLeft hop a (hop b c) ∩ hopRight hop (hop a b) c).Nonempty`. -/
theorem hopInter_nonempty_iff_mask {hop : Lepton → Lepton → Set Lepton}
    {M : Fin 12 → Fin 12 → Nat} (hM : HopMaskSpec hop M) (a b c : Lepton) :
    (Hyperop.hopLeft hop a (hop b c) ∩ Hyperop.hopRight hop (hop a b) c).Nonempty ↔
      ((maskHopLeft M a.toFin (M b.toFin c.toFin) &&&
        maskHopRight M (M a.toFin b.toFin) c.toFin) != 0) = true := by
  let l := maskHopLeft M a.toFin (M b.toFin c.toFin)
  let r := maskHopRight M (M a.toFin b.toFin) c.toFin
  have hl : l < 4096 := maskHopLeft_lt_4096 hM.2 _ _
  simp only [Set.nonempty_def, Set.mem_inter_iff, mem_hopLeft_hop_iff_testBit hM,
    mem_hopRight_hop_iff_testBit hM, bne_iff_ne, ne_eq]
  change (∃ z : Lepton, l.testBit z.toFin.val = true ∧ r.testBit z.toFin.val = true) ↔
    (l &&& r) ≠ 0
  constructor
  · rintro ⟨z, hzl, hzr⟩ hzero
    have hbit := congrArg (fun n ↦ n.testBit z.toFin.val) hzero
    rw [Nat.testBit_and, hzl, hzr] at hbit
    simp at hbit
  · intro hne
    by_contra hnone
    push Not at hnone
    apply hne
    refine Nat.eq_of_testBit_eq fun k ↦ ?_
    rw [Nat.zero_testBit, Nat.testBit_and]
    by_cases hk : k < 12
    · have hk' := hnone (Lepton.ofFin ⟨k, hk⟩)
      simp only [Lepton.toFin_ofFin] at hk'
      cases h1 : l.testBit k
      · simp
      · have h2 : r.testBit k ≠ true := hk' h1
        simp [Bool.eq_false_iff.mpr h2]
    · have hge : 12 ≤ k := by omega
      rw [Nat.testBit_lt_two_pow (lt_two_pow_of_lt_4096_of_le hl hge)]
      simp

/-- Bitmask characterization of `(hop a b).Nonempty`. -/
theorem hop_nonempty_iff_mask {hop : Lepton → Lepton → Set Lepton}
    {M : Fin 12 → Fin 12 → Nat} (hM : HopMaskSpec hop M) (a b : Lepton) :
    (hop a b).Nonempty ↔ (M a.toFin b.toFin != 0) = true := by
  simp only [Set.nonempty_def, hM.1, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨z, hz⟩ hzero
    rw [hzero] at hz
    simp at hz
  · intro hne
    by_contra hnone
    push Not at hnone
    apply hne
    refine Nat.eq_of_testBit_eq fun k ↦ ?_
    rw [Nat.zero_testBit]
    by_cases hk : k < 12
    · have hk' := hnone (Lepton.ofFin ⟨k, hk⟩)
      simp only [Lepton.toFin_ofFin] at hk'
      exact Bool.eq_false_iff.mpr hk'
    · have hge : 12 ≤ k := by omega
      exact Nat.testBit_lt_two_pow (lt_two_pow_of_lt_4096_of_le (hM.2 a.toFin b.toFin) hge)

private lemma testBit_4095 (i : Fin 12) : (4095 : Nat).testBit i.val = true := by
  fin_cases i <;> decide

/-- Bitmask characterization of `Hyperop.hopLeft hop a Set.univ = Set.univ`. -/
theorem reprod_left_iff_mask {hop : Lepton → Lepton → Set Lepton}
    {M : Fin 12 → Fin 12 → Nat} (hM : HopMaskSpec hop M) (a : Lepton) :
    Hyperop.hopLeft hop a Set.univ = Set.univ ↔
      (maskHopLeft M a.toFin 4095 == 4095) = true := by
  have h1 : ∀ z : Lepton,
      (z ∈ Hyperop.hopLeft hop a Set.univ) ↔
        (maskHopLeft M a.toFin 4095).testBit z.toFin.val = true := fun z ↦ by
    rw [Hyperop.mem_hopLeft_iff, testBit_maskHopLeft]
    constructor
    · rintro ⟨u, _, hzu⟩
      exact ⟨u.toFin, testBit_4095 u.toFin,
        by simpa only [Lepton.ofFin_toFin] using (hM.1 a u z).mp hzu⟩
    · rintro ⟨j, _, hzj⟩
      exact ⟨Lepton.ofFin j, Set.mem_univ _,
        (hM.1 a (Lepton.ofFin j) z).mpr (by simpa only [Lepton.toFin_ofFin] using hzj)⟩
  simp only [Set.ext_iff, Set.mem_univ, iff_true, h1]
  rw [← bit_eq_iff_beq (maskHopLeft_lt_4096 hM.2 a.toFin 4095) (by decide)]
  exact ⟨fun h z ↦ ⟨fun _ ↦ testBit_4095 z.toFin, fun _ ↦ h z⟩,
    fun h z ↦ (h z).mpr (testBit_4095 z.toFin)⟩

/-- Bitmask characterization of `Hyperop.hopRight hop Set.univ a = Set.univ`. -/
theorem reprod_right_iff_mask {hop : Lepton → Lepton → Set Lepton}
    {M : Fin 12 → Fin 12 → Nat} (hM : HopMaskSpec hop M) (a : Lepton) :
    Hyperop.hopRight hop Set.univ a = Set.univ ↔
      (maskHopRight M 4095 a.toFin == 4095) = true := by
  have h1 : ∀ z : Lepton,
      (z ∈ Hyperop.hopRight hop Set.univ a) ↔
        (maskHopRight M 4095 a.toFin).testBit z.toFin.val = true := fun z ↦ by
    rw [Hyperop.mem_hopRight_iff, testBit_maskHopRight]
    constructor
    · rintro ⟨u, _, hzu⟩
      exact ⟨u.toFin, testBit_4095 u.toFin,
        by simpa only [Lepton.ofFin_toFin] using (hM.1 u a z).mp hzu⟩
    · rintro ⟨j, _, hzj⟩
      exact ⟨Lepton.ofFin j, Set.mem_univ _,
        (hM.1 (Lepton.ofFin j) a z).mpr (by simpa only [Lepton.toFin_ofFin] using hzj)⟩
  simp only [Set.ext_iff, Set.mem_univ, iff_true, h1]
  rw [← bit_eq_iff_beq (maskHopRight_lt_4096 hM.2 4095 a.toFin) (by decide)]
  exact ⟨fun h z ↦ ⟨fun _ ↦ testBit_4095 z.toFin, fun _ ↦ h z⟩,
    fun h z ↦ (h z).mpr (testBit_4095 z.toFin)⟩

/-- Bitwise subset check `(m₁ ||| m₂) == m₂` for 12-bit masks. -/
theorem maskToFinset_subset_iff (m₁ m₂ : Fin 4096) :
    maskToFinset m₁ ⊆ maskToFinset m₂ ↔ ((m₁.val ||| m₂.val) == m₂.val) = true := by
  rw [Finset.subset_iff]
  simp only [mem_maskToFinset_iff]
  exact bit_subset_iff_or_eq m₁.isLt m₂.isLt

/-- Bitwise proper-subset check on `(maskToFinset m : Set Lepton)`. -/
theorem maskToFinset_coe_ssubset_iff (m₁ m₂ : Fin 4096) :
    (maskToFinset m₁ : Set Lepton) ⊂ (maskToFinset m₂ : Set Lepton) ↔
      (((m₁.val ||| m₂.val) == m₂.val) && (m₁.val != m₂.val)) = true := by
  have hinj : (maskToFinset m₁ : Set Lepton) = (maskToFinset m₂ : Set Lepton) ↔
      m₁.val = m₂.val := by
    constructor
    · intro h
      have h1 : maskToFinset m₁ = maskToFinset m₂ := Finset.coe_injective h
      have h2 := congrArg finsetToMask h1
      simp only [finsetToMask_maskToFinset] at h2
      exact congrArg Fin.val h2
    · intro h
      have h1 : m₁ = m₂ := Fin.ext h
      subst h1
      rfl
  rw [Set.ssubset_iff_subset_ne, Finset.coe_subset, maskToFinset_subset_iff,
    Bool.and_eq_true, bne_iff_ne, ne_eq, hinj]

/-- Nonemptiness of `(maskToFinset m : Set Lepton)` in terms of `m.val != 0`. -/
theorem maskToFinset_coe_nonempty_iff (m : Fin 4096) :
    (maskToFinset m : Set Lepton).Nonempty ↔ (m.val != 0) = true := by
  simp only [Set.nonempty_def, Finset.mem_coe, mem_maskToFinset_iff, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨x, hx⟩ h0
    rw [h0] at hx
    simp at hx
  · intro hne
    by_contra hnone
    push Not at hnone
    apply hne
    refine Nat.eq_of_testBit_eq fun k ↦ ?_
    rw [Nat.zero_testBit]
    by_cases hk : k < 12
    · have hk' := hnone (Lepton.ofFin ⟨k, hk⟩)
      simp only [Lepton.toFin_ofFin] at hk'
      exact Bool.eq_false_iff.mpr hk'
    · have hge : 12 ≤ k := by omega
      exact Nat.testBit_lt_two_pow (lt_two_pow_of_lt_4096_of_le m.isLt hge)

/-- Boolean check that a 12-bit mask `m` represents an $H_v$-subgroup under mask table `M`. -/
def isHvSubgroupMask (M : Fin 12 → Fin 12 → Nat) (m : Nat) : Bool :=
  (m != 0) &&
    fin12List.all fun i ↦
      !m.testBit i.val ||
        fin12List.all fun j ↦
          !m.testBit j.val || ((M i j ||| m) == m)

private lemma forall_mem_maskToFinset_iff (m : Fin 4096) (P : Lepton → Prop) :
    (∀ x ∈ (maskToFinset m : Set Lepton), P x) ↔
      ∀ i : Fin 12, m.val.testBit i.val = true → P (Lepton.ofFin i) := by
  rw [Lepton.forall_iff_fin12]
  simp [mem_maskToFinset_iff]

/-- Equivalence between `Hyperop.IsHvSubgroup hop (maskToFinset m : Set Lepton)` and
`isHvSubgroupMask M m.val = true`. -/
theorem isHvSubgroup_maskToFinset_iff {hop : Lepton → Lepton → Set Lepton}
    {M : Fin 12 → Fin 12 → Nat} (hM : HopMaskSpec hop M) (m : Fin 4096) :
    Hyperop.IsHvSubgroup hop (maskToFinset m : Set Lepton) ↔
      isHvSubgroupMask M m.val = true := by
  rw [Hyperop.isHvSubgroup_iff, maskToFinset_coe_nonempty_iff]
  simp only [isHvSubgroupMask, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', mem_fin12List, forall_const]
  refine and_congr_right fun _ ↦ ?_
  rw [forall_mem_maskToFinset_iff]
  refine forall_congr' fun i ↦ ?_
  rw [forall_mem_maskToFinset_iff]
  by_cases hi : m.val.testBit i.val = true
  · simp only [hi, true_implies, Bool.true_eq_false, false_or]
    refine forall_congr' fun j ↦ ?_
    by_cases hj : m.val.testBit j.val = true
    · simp only [hj, true_implies, Bool.true_eq_false, false_or, Set.subset_def,
        Finset.mem_coe, mem_maskToFinset_iff, hM.1, Lepton.toFin_ofFin]
      exact bit_subset_iff_or_eq (hM.2 i j) m.isLt
    · simp [hj]
  · simp [hi]

/-- Boolean check that a 12-bit mask `m` represents a reproductive $H_v$-subgroup under `M`. -/
def isReprodHvSubgroupMask (M : Fin 12 → Fin 12 → Nat) (m : Nat) : Bool :=
  isHvSubgroupMask M m &&
    fin12List.all fun i ↦
      !m.testBit i.val || ((maskHopLeft M i m == m) && (maskHopRight M m i == m))

private lemma mem_hopLeft_mask_iff_testBit {hop : Lepton → Lepton → Set Lepton}
    {M : Fin 12 → Fin 12 → Nat} (hM : HopMaskSpec hop M) (a : Lepton) (m : Fin 4096)
    (z : Lepton) :
    z ∈ Hyperop.hopLeft hop a (maskToFinset m : Set Lepton) ↔
      (maskHopLeft M a.toFin m.val).testBit z.toFin.val = true := by
  rw [Hyperop.mem_hopLeft_iff, testBit_maskHopLeft]
  simp only [Finset.mem_coe, mem_maskToFinset_iff]
  constructor
  · rintro ⟨u, hu, hzu⟩
    exact ⟨u.toFin, hu, by simpa only [Lepton.ofFin_toFin] using (hM.1 a u z).mp hzu⟩
  · rintro ⟨j, hj, hzj⟩
    exact ⟨Lepton.ofFin j, by simpa using hj,
      (hM.1 a (Lepton.ofFin j) z).mpr (by simpa only [Lepton.toFin_ofFin] using hzj)⟩

private lemma mem_hopRight_mask_iff_testBit {hop : Lepton → Lepton → Set Lepton}
    {M : Fin 12 → Fin 12 → Nat} (hM : HopMaskSpec hop M) (m : Fin 4096) (a : Lepton)
    (z : Lepton) :
    z ∈ Hyperop.hopRight hop (maskToFinset m : Set Lepton) a ↔
      (maskHopRight M m.val a.toFin).testBit z.toFin.val = true := by
  rw [Hyperop.mem_hopRight_iff, testBit_maskHopRight]
  simp only [Finset.mem_coe, mem_maskToFinset_iff]
  constructor
  · rintro ⟨u, hu, hzu⟩
    exact ⟨u.toFin, hu, by simpa only [Lepton.ofFin_toFin] using (hM.1 u a z).mp hzu⟩
  · rintro ⟨j, hj, hzj⟩
    exact ⟨Lepton.ofFin j, by simpa using hj,
      (hM.1 (Lepton.ofFin j) a z).mpr (by simpa only [Lepton.toFin_ofFin] using hzj)⟩

/-- Equivalence between `Hyperop.IsReproductiveHvSubgroup hop (maskToFinset m : Set Lepton)` and
`isReprodHvSubgroupMask M m.val = true`. -/
theorem isReproductiveHvSubgroup_maskToFinset_iff {hop : Lepton → Lepton → Set Lepton}
    {M : Fin 12 → Fin 12 → Nat} (hM : HopMaskSpec hop M) (m : Fin 4096) :
    Hyperop.IsReproductiveHvSubgroup hop (maskToFinset m : Set Lepton) ↔
      isReprodHvSubgroupMask M m.val = true := by
  rw [Hyperop.isReproductiveHvSubgroup_iff, isHvSubgroup_maskToFinset_iff hM m]
  simp only [isReprodHvSubgroupMask, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', mem_fin12List, forall_const]
  refine and_congr_right fun _ ↦ ?_
  rw [Lepton.forall_iff_fin12]
  refine forall_congr' fun i ↦ ?_
  have hL : Hyperop.hopLeft hop (Lepton.ofFin i) (maskToFinset m : Set Lepton) =
      (maskToFinset m : Set Lepton) ↔
      (maskHopLeft M i m.val == m.val) = true := by
    simp only [Set.ext_iff, mem_hopLeft_mask_iff_testBit hM, Finset.mem_coe, mem_maskToFinset_iff,
      Lepton.toFin_ofFin]
    exact bit_eq_iff_beq (maskHopLeft_lt_4096 hM.2 i m.val) m.isLt
  have hR : Hyperop.hopRight hop (maskToFinset m : Set Lepton) (Lepton.ofFin i) =
      (maskToFinset m : Set Lepton) ↔
      (maskHopRight M m.val i == m.val) = true := by
    simp only [Set.ext_iff, mem_hopRight_mask_iff_testBit hM, Finset.mem_coe, mem_maskToFinset_iff,
      Lepton.toFin_ofFin]
    exact bit_eq_iff_beq (maskHopRight_lt_4096 hM.2 m.val i) m.isLt
  simp only [Finset.mem_coe, mem_maskToFinset_iff, Lepton.toFin_ofFin, hL, hR]
  by_cases hi : m.val.testBit i.val = true
  · simp [hi]
  · have hif : m.val.testBit i.val = false := Bool.eq_false_iff.mpr hi
    simp [hif]

/-- Number of set bits among the lowest 12 bits of `m`. -/
def popCount12 (m : Nat) : Nat :=
  fin12List.countP fun i ↦ m.testBit i.val

/-- Cardinality of `maskToFinset m` equals `popCount12 m.val`. -/
theorem card_maskToFinset_eq_popCount12 (m : Fin 4096) :
    (maskToFinset m).card = popCount12 m.val := by
  have hbij : (maskToFinset m).card =
      (Finset.univ.filter fun i : Fin 12 ↦ m.val.testBit i.val).card := by
    refine Finset.card_bij (fun x _ ↦ x.toFin)
      (fun x hx ↦ by simpa [mem_maskToFinset_iff] using hx)
      (fun a _ b _ h ↦ Lepton.toFin_injective h)
      (fun i hi ↦ ⟨Lepton.ofFin i, by simpa [mem_maskToFinset_iff] using hi⟩)
  have hfilt : (Finset.univ.filter fun i : Fin 12 ↦ m.val.testBit i.val) =
      (fin12List.filter fun i ↦ m.val.testBit i.val).toFinset := by
    ext i
    simp
  rw [hbij, hfilt, List.toFinset_card_of_nodup (fin12List_nodup.filter _),
    ← List.countP_eq_length_filter, popCount12]

/-- Splitting `∀ m : Fin 4096, P m` into `32 × 128` chunks so each `decide` call checks
`128 ≤ 250` cases. -/
theorem forall_fin4096_iff (P : Fin 4096 → Prop) :
    (∀ m : Fin 4096, P m) ↔
      ∀ hi : Fin 32, ∀ lo : Fin 128, P ⟨hi.val * 128 + lo.val, by omega⟩ := by
  constructor
  · intro h hi lo
    exact h _
  · intro h m
    have hdiv : m.val / 128 < 32 := by omega
    have hmod : m.val % 128 < 128 := Nat.mod_lt _ (by decide)
    have heq : (⟨(⟨m.val / 128, hdiv⟩ : Fin 32).val * 128 +
        (⟨m.val % 128, hmod⟩ : Fin 128).val, by omega⟩ : Fin 4096) = m := by
      ext
      dsimp
      omega
    exact heq ▸ h ⟨m.val / 128, hdiv⟩ ⟨m.val % 128, hmod⟩

/-- Splitting `∀ m : Fin 4096, P m` into `128 × 32` chunks so each `decide` call checks
`32 ≤ 250` cases. -/
theorem forall_fin4096_chunk32_iff (P : Fin 4096 → Prop) :
    (∀ m : Fin 4096, P m) ↔
      ∀ hi : Fin 128, ∀ lo : Fin 32, P ⟨hi.val * 32 + lo.val, by omega⟩ := by
  constructor
  · intro h hi lo
    exact h _
  · intro h m
    have hdiv : m.val / 32 < 128 := by omega
    have hmod : m.val % 32 < 32 := Nat.mod_lt _ (by decide)
    have heq : (⟨(⟨m.val / 32, hdiv⟩ : Fin 128).val * 32 +
        (⟨m.val % 32, hmod⟩ : Fin 32).val, by omega⟩ : Fin 4096) = m := by
      ext
      dsimp
      omega
    exact heq ▸ h ⟨m.val / 32, hdiv⟩ ⟨m.val % 32, hmod⟩

/-- Splitting `∃ m : Fin 4096, P m` into `32 × 128` chunks so each `decide` call checks
`128 ≤ 250` cases. -/
theorem exists_fin4096_iff (P : Fin 4096 → Prop) :
    (∃ m : Fin 4096, P m) ↔
      ∃ hi : Fin 32, ∃ lo : Fin 128, P ⟨hi.val * 128 + lo.val, by omega⟩ := by
  constructor
  · rintro ⟨m, hm⟩
    have hdiv : m.val / 128 < 32 := by omega
    have hmod : m.val % 128 < 128 := Nat.mod_lt _ (by decide)
    have heq : (⟨(⟨m.val / 128, hdiv⟩ : Fin 32).val * 128 +
        (⟨m.val % 128, hmod⟩ : Fin 128).val, by omega⟩ : Fin 4096) = m := by
      ext
      dsimp
      omega
    exact ⟨⟨m.val / 128, hdiv⟩, ⟨m.val % 128, hmod⟩, heq.symm ▸ hm⟩
  · rintro ⟨hi, lo, h⟩
    exact ⟨_, h⟩

/-- Splitting `∀ i j : Fin 75, P i j` into `5 × 5` blocks of `15 × 15 = 225 ≤ 250` pairs. -/
theorem forall_fin75_pair_iff (P : Fin 75 → Fin 75 → Prop) :
    (∀ i j : Fin 75, P i j) ↔
      ∀ i₁ j₁ : Fin 5, ∀ i₂ j₂ : Fin 15,
        P ⟨i₁.val * 15 + i₂.val, by omega⟩ ⟨j₁.val * 15 + j₂.val, by omega⟩ := by
  constructor
  · intro h i₁ j₁ i₂ j₂
    exact h _ _
  · intro h i j
    have hi1 : i.val / 15 < 5 := by omega
    have hi2 : i.val % 15 < 15 := Nat.mod_lt _ (by decide)
    have hj1 : j.val / 15 < 5 := by omega
    have hj2 : j.val % 15 < 15 := Nat.mod_lt _ (by decide)
    have hei : (⟨(⟨i.val / 15, hi1⟩ : Fin 5).val * 15 +
        (⟨i.val % 15, hi2⟩ : Fin 15).val, by omega⟩ : Fin 75) = i := by
      ext; dsimp; omega
    have hej : (⟨(⟨j.val / 15, hj1⟩ : Fin 5).val * 15 +
        (⟨j.val % 15, hj2⟩ : Fin 15).val, by omega⟩ : Fin 75) = j := by
      ext; dsimp; omega
    exact hei ▸ hej ▸ h ⟨i.val / 15, hi1⟩ ⟨j.val / 15, hj1⟩ ⟨i.val % 15, hi2⟩ ⟨j.val % 15, hj2⟩

end Papers.arxiv_1008_0772

end
