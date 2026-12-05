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

public import Papers.arxiv_1008_0772.Associativity

import Mathlib.Tactic.FinCases

/-!
# Classification of $H_v$-Subgroups of Leptons (`arXiv:1008.0772v1`)

This module formalizes the classification of all $H_v$-subgroups of `(Lepton, leptonTableOp)`
stated in `Theorem 5.6` of `arXiv:1008.0772v1`, establishes that all 75 $H_v$-subgroups are
reproductive (hence form $H_v$-groups under restriction), documents the printed `L^3_8` closure
discrepancy, and compares against the 81 $H_v$-subgroups of `leptonConservationOp`.

## Main declarations
- `Papers.arxiv_1008_0772.L1_1` .. `Papers.arxiv_1008_0772.L12`: all 75 $H_v$-subgroups of
  `(Lepton, leptonTableOp)` across orders 1 (12), 2 (29), 3 (16), 4 (9), 6 (8), and 12 (1).
- `Papers.arxiv_1008_0772.printedL3_8Set_not_isHvSubgroup`: counterexample showing the printed
  3-element set `{e^+, \nu_\mu, \nu_e}` is not closed under `leptonTableOp`
  (`.muPos ∈ leptonTableOp .ePos .nu_e`), whereas `L3_8 = {e^+, \nu_\mu, \nu_\tau}` is closed.
- `Papers.arxiv_1008_0772.hvSubgroupEquivFin75`,
  `Papers.arxiv_1008_0772.card_hvSubgroup_eq`: bijection `HvSubgroup Lepton ≃ Fin 75` and proof
  that there are exactly 75 $H_v$-subgroups.
- `Papers.arxiv_1008_0772.hvSubgroup_card_not_forbidden`: Theorem 5.6(1) (no $H_v$-subgroups of
  order 5, 7, 8, 9, 10, or 11).
- `Papers.arxiv_1008_0772.hvSubgroup_card_eq_one_iff`,
  `Papers.arxiv_1008_0772.hvSubgroup_card_eq_two_iff`,
  `Papers.arxiv_1008_0772.hvSubgroup_card_eq_three_iff`,
  `Papers.arxiv_1008_0772.hvSubgroup_card_eq_four_iff`,
  `Papers.arxiv_1008_0772.hvSubgroup_card_eq_six_iff`,
  `Papers.arxiv_1008_0772.hvSubgroup_card_eq_twelve_iff`: exact classification of all
  $H_v$-subgroups of orders 1, 2, 3, 4, 6, and 12 (Theorem 5.6(2)–(6)).
- `Papers.arxiv_1008_0772.hvSubgroup_isReproductive`,
  `Papers.arxiv_1008_0772.hvSubgroup_restrict_isHvGroup`,
  `Papers.arxiv_1008_0772.hvSubgroupToHvGroup`: every $H_v$-subgroup of
  `(Lepton, leptonTableOp)` is reproductive and forms an $H_v$-group under restriction.
- `Papers.arxiv_1008_0772.isHvSubgroup_leptonConservationOp_iff`: classification of all 81
  $H_v$-subgroups of `(Lepton, leptonConservationOp)`.

## Source correspondence
- `arXiv:1008.0772v1`, Section 5, Theorem 5.6(1)–(6).

## Formalization Notes
- In Theorem 5.6(4), `L^3_8` is printed as `{e^+, \nu_\mu, \nu_e}`, which is not closed under
  `leptonTableOp` because `e^+ ⊗ \nu_e = {e^+, \mu^+, \tau^+, \nu_e, \nu_\mu, \nu_\tau}`
  contains `\mu^+`, `\tau^+`, and `\nu_\tau`. Replacing `\nu_e` by `\nu_\tau` yields
  `{e^+, \nu_\mu, \nu_\tau}`, which is closed under `leptonTableOp`, brings the order-3 count
  to 16 (75 total), and satisfies all inclusions of Conclusion 5.7.
- Under `leptonConservationOp`, there are 81 $H_v$-subgroups: the 75 above together with the 6
  subsets containing `{e^+, \bar\nu_e}`.
-/

@[expose] public section

namespace Papers.arxiv_1008_0772

open Hyperop

/-! ### Section 1: 12-Bit Mask Table and Indexing of All 75 $H_v$-Subgroups -/

/-- Canonical list of all 75 $H_v$-subgroup 12-bit masks in `Fin 4096`. -/
def hvSubgroupMaskList4096 : List (Fin 4096) := [
  ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨16, by decide⟩, ⟨64, by decide⟩, ⟨256, by decide⟩,
  ⟨1024, by decide⟩, ⟨8, by decide⟩, ⟨128, by decide⟩, ⟨2048, by decide⟩, ⟨2, by decide⟩,
  ⟨32, by decide⟩, ⟨512, by decide⟩, ⟨17, by decide⟩, ⟨257, by decide⟩, ⟨129, by decide⟩,
  ⟨2049, by decide⟩, ⟨3, by decide⟩, ⟨68, by decide⟩, ⟨1028, by decide⟩, ⟨36, by decide⟩,
  ⟨516, by decide⟩, ⟨272, by decide⟩, ⟨24, by decide⟩, ⟨2064, by decide⟩, ⟨48, by decide⟩,
  ⟨1088, by decide⟩, ⟨192, by decide⟩, ⟨66, by decide⟩, ⟨576, by decide⟩, ⟨264, by decide⟩,
  ⟨384, by decide⟩, ⟨768, by decide⟩, ⟨3072, by decide⟩, ⟨1026, by decide⟩, ⟨1056, by decide⟩,
  ⟨136, by decide⟩, ⟨2056, by decide⟩, ⟨2176, by decide⟩, ⟨34, by decide⟩, ⟨514, by decide⟩,
  ⟨544, by decide⟩, ⟨273, by decide⟩, ⟨2065, by decide⟩, ⟨385, by decide⟩, ⟨2177, by decide⟩,
  ⟨1092, by decide⟩, ⟨580, by decide⟩, ⟨1060, by decide⟩, ⟨548, by decide⟩, ⟨280, by decide⟩,
  ⟨2072, by decide⟩, ⟨1090, by decide⟩, ⟨578, by decide⟩, ⟨392, by decide⟩, ⟨1058, by decide⟩,
  ⟨2184, by decide⟩, ⟨546, by decide⟩, ⟨51, by decide⟩, ⟨195, by decide⟩, ⟨771, by decide⟩,
  ⟨3075, by decide⟩, ⟨204, by decide⟩, ⟨816, by decide⟩, ⟨3120, by decide⟩, ⟨960, by decide⟩,
  ⟨3264, by decide⟩, ⟨2457, by decide⟩, ⟨819, by decide⟩, ⟨3123, by decide⟩, ⟨963, by decide⟩,
  ⟨3267, by decide⟩, ⟨972, by decide⟩, ⟨3276, by decide⟩, ⟨1638, by decide⟩, ⟨4095, by decide⟩
]

/-- 12-bit mask of the `i`-th $H_v$-subgroup in canonical order (`0 ≤ i < 75`). -/
def hvSubgroupMaskAt (i : Fin 75) : Fin 4096 :=
  hvSubgroupMaskList4096.getD i.val ⟨1, by decide⟩

/-- List of all 75 canonical $H_v$-subgroup 12-bit masks. -/
def hvSubgroupMaskList : List Nat :=
  (List.finRange 75).map fun i ↦ (hvSubgroupMaskAt i).val

/-- Every mask in `hvSubgroupMaskList4096` passes `isHvSubgroupMask tableMaskFast`. -/
theorem hvSubgroupMaskAt_valid (i : Fin 75) :
    isHvSubgroupMask tableMaskFast (hvSubgroupMaskAt i).val = true := by
  fin_cases i <;> decide

/-- Lookup index in `Fin 75` for a 12-bit mask `m : Fin 4096`. -/
def indexOfMask (m : Fin 4096) : Fin 75 :=
  ((List.finRange 75).find? fun i ↦ hvSubgroupMaskAt i == m).getD 0

@[simp] private lemma indexOfMask_hvSubgroupMaskAt (i : Fin 75) :
    indexOfMask (hvSubgroupMaskAt i) = i := by
  fin_cases i <;> decide

/-- `hvSubgroupMaskAt : Fin 75 → Fin 4096` is injective. -/
theorem hvSubgroupMaskAt_injective : Function.Injective hvSubgroupMaskAt :=
  Function.LeftInverse.injective indexOfMask_hvSubgroupMaskAt

/-- Construct a bundled `HvSubgroup Lepton` from a 12-bit mask `m : Fin 4096` passing
`isHvSubgroupMask tableMaskFast`. -/
def mkHvSubgroupOfMask (m : Fin 4096)
    (hcl : isHvSubgroupMask tableMaskFast m.val = true) : HvSubgroup Lepton :=
  have hsub := (isHvSubgroup_maskToFinset_iff hopMaskSpec_leptonTableOp_fast m).mpr hcl
  { carrier := (maskToFinset m : Set Lepton)
    nonempty' := hsub.1
    hop_subset' := fun {a b} ha hb ↦ hsub.2 a ha b hb }

/-- Canonical `i`-th bundled $H_v$-subgroup of `(Lepton, leptonTableOp)` for `i : Fin 75`. -/
def hvSubgroupAt (i : Fin 75) : HvSubgroup Lepton :=
  mkHvSubgroupOfMask (hvSubgroupMaskAt i) (hvSubgroupMaskAt_valid i)

/-- Underlying carrier set of `hvSubgroupAt i`. -/
@[simp] theorem coe_hvSubgroupAt (i : Fin 75) :
    (hvSubgroupAt i : Set Lepton) = (maskToFinset (hvSubgroupMaskAt i) : Set Lepton) := rfl

/-- `hvSubgroupAt : Fin 75 → HvSubgroup Lepton` is injective. -/
theorem hvSubgroupAt_injective : Function.Injective hvSubgroupAt := by
  intro i j hij
  have hcoe : (hvSubgroupAt i : Set Lepton) = (hvSubgroupAt j : Set Lepton) :=
    congrArg (fun K : HvSubgroup Lepton ↦ (K : Set Lepton)) hij
  rw [coe_hvSubgroupAt, coe_hvSubgroupAt] at hcoe
  exact hvSubgroupMaskAt_injective (maskEquivFinset.injective (Finset.coe_injective hcoe))

/-- Boolean check for strict inclusion `hvSubgroupAt i < hvSubgroupAt j`. -/
def isSubgroupSsubsetBool (i j : Fin 75) : Bool :=
  (((hvSubgroupMaskAt i).val ||| (hvSubgroupMaskAt j).val) == (hvSubgroupMaskAt j).val) &&
    ((hvSubgroupMaskAt i).val != (hvSubgroupMaskAt j).val)

/-- Order-theoretic strict inclusion `hvSubgroupAt i < hvSubgroupAt j` expressed via bitmasks. -/
theorem hvSubgroupAt_lt_iff_mask (i j : Fin 75) :
    hvSubgroupAt i < hvSubgroupAt j ↔
      ((((hvSubgroupMaskAt i).val ||| (hvSubgroupMaskAt j).val) ==
        (hvSubgroupMaskAt j).val) &&
        ((hvSubgroupMaskAt i).val != (hvSubgroupMaskAt j).val)) = true := by
  change (hvSubgroupAt i : Set Lepton) ⊂ (hvSubgroupAt j : Set Lepton) ↔ _
  rw [coe_hvSubgroupAt, coe_hvSubgroupAt, maskToFinset_coe_ssubset_iff]

/-- Strict inclusion `hvSubgroupAt i < hvSubgroupAt j` expressed via `isSubgroupSsubsetBool`. -/
@[simp] theorem hvSubgroupAt_lt_iff_bool (i j : Fin 75) :
    hvSubgroupAt i < hvSubgroupAt j ↔ isSubgroupSsubsetBool i j = true :=
  hvSubgroupAt_lt_iff_mask i j

/-! ### Section 2: Named $H_v$-Subgroups (`L1_1` .. `L12`) -/

/-- Order-1 $H_v$-subgroup `L1_1` (`.e`). -/
def L1_1 : HvSubgroup Lepton := hvSubgroupAt 0

/-- Order-1 $H_v$-subgroup `L1_2` (`.ePos`). -/
def L1_2 : HvSubgroup Lepton := hvSubgroupAt 1

/-- Order-1 $H_v$-subgroup `L1_3` (`.mu`). -/
def L1_3 : HvSubgroup Lepton := hvSubgroupAt 2

/-- Order-1 $H_v$-subgroup `L1_4` (`.muPos`). -/
def L1_4 : HvSubgroup Lepton := hvSubgroupAt 3

/-- Order-1 $H_v$-subgroup `L1_5` (`.tau`). -/
def L1_5 : HvSubgroup Lepton := hvSubgroupAt 4

/-- Order-1 $H_v$-subgroup `L1_6` (`.tauPos`). -/
def L1_6 : HvSubgroup Lepton := hvSubgroupAt 5

/-- Order-1 $H_v$-subgroup `L1_7` (`.nubar_e`). -/
def L1_7 : HvSubgroup Lepton := hvSubgroupAt 6

/-- Order-1 $H_v$-subgroup `L1_8` (`.nubar_mu`). -/
def L1_8 : HvSubgroup Lepton := hvSubgroupAt 7

/-- Order-1 $H_v$-subgroup `L1_9` (`.nubar_tau`). -/
def L1_9 : HvSubgroup Lepton := hvSubgroupAt 8

/-- Order-1 $H_v$-subgroup `L1_10` (`.nu_e`). -/
def L1_10 : HvSubgroup Lepton := hvSubgroupAt 9

/-- Order-1 $H_v$-subgroup `L1_11` (`.nu_mu`). -/
def L1_11 : HvSubgroup Lepton := hvSubgroupAt 10

/-- Order-1 $H_v$-subgroup `L1_12` (`.nu_tau`). -/
def L1_12 : HvSubgroup Lepton := hvSubgroupAt 11

/-- Order-2 $H_v$-subgroup `L2_1` (`.e, .mu`). -/
def L2_1 : HvSubgroup Lepton := hvSubgroupAt 12

/-- Order-2 $H_v$-subgroup `L2_2` (`.e, .tau`). -/
def L2_2 : HvSubgroup Lepton := hvSubgroupAt 13

/-- Order-2 $H_v$-subgroup `L2_3` (`.e, .nubar_mu`). -/
def L2_3 : HvSubgroup Lepton := hvSubgroupAt 14

/-- Order-2 $H_v$-subgroup `L2_4` (`.e, .nubar_tau`). -/
def L2_4 : HvSubgroup Lepton := hvSubgroupAt 15

/-- Order-2 $H_v$-subgroup `L2_5` (`.e, .nu_e`). -/
def L2_5 : HvSubgroup Lepton := hvSubgroupAt 16

/-- Order-2 $H_v$-subgroup `L2_6` (`.ePos, .muPos`). -/
def L2_6 : HvSubgroup Lepton := hvSubgroupAt 17

/-- Order-2 $H_v$-subgroup `L2_7` (`.ePos, .tauPos`). -/
def L2_7 : HvSubgroup Lepton := hvSubgroupAt 18

/-- Order-2 $H_v$-subgroup `L2_8` (`.ePos, .nu_mu`). -/
def L2_8 : HvSubgroup Lepton := hvSubgroupAt 19

/-- Order-2 $H_v$-subgroup `L2_9` (`.ePos, .nu_tau`). -/
def L2_9 : HvSubgroup Lepton := hvSubgroupAt 20

/-- Order-2 $H_v$-subgroup `L2_10` (`.mu, .tau`). -/
def L2_10 : HvSubgroup Lepton := hvSubgroupAt 21

/-- Order-2 $H_v$-subgroup `L2_11` (`.mu, .nubar_e`). -/
def L2_11 : HvSubgroup Lepton := hvSubgroupAt 22

/-- Order-2 $H_v$-subgroup `L2_12` (`.mu, .nubar_tau`). -/
def L2_12 : HvSubgroup Lepton := hvSubgroupAt 23

/-- Order-2 $H_v$-subgroup `L2_13` (`.mu, .nu_mu`). -/
def L2_13 : HvSubgroup Lepton := hvSubgroupAt 24

/-- Order-2 $H_v$-subgroup `L2_14` (`.muPos, .tauPos`). -/
def L2_14 : HvSubgroup Lepton := hvSubgroupAt 25

/-- Order-2 $H_v$-subgroup `L2_15` (`.muPos, .nubar_mu`). -/
def L2_15 : HvSubgroup Lepton := hvSubgroupAt 26

/-- Order-2 $H_v$-subgroup `L2_16` (`.muPos, .nu_e`). -/
def L2_16 : HvSubgroup Lepton := hvSubgroupAt 27

/-- Order-2 $H_v$-subgroup `L2_17` (`.muPos, .nu_tau`). -/
def L2_17 : HvSubgroup Lepton := hvSubgroupAt 28

/-- Order-2 $H_v$-subgroup `L2_18` (`.tau, .nubar_e`). -/
def L2_18 : HvSubgroup Lepton := hvSubgroupAt 29

/-- Order-2 $H_v$-subgroup `L2_19` (`.tau, .nubar_mu`). -/
def L2_19 : HvSubgroup Lepton := hvSubgroupAt 30

/-- Order-2 $H_v$-subgroup `L2_20` (`.tau, .nu_tau`). -/
def L2_20 : HvSubgroup Lepton := hvSubgroupAt 31

/-- Order-2 $H_v$-subgroup `L2_21` (`.tauPos, .nubar_tau`). -/
def L2_21 : HvSubgroup Lepton := hvSubgroupAt 32

/-- Order-2 $H_v$-subgroup `L2_22` (`.tauPos, .nu_e`). -/
def L2_22 : HvSubgroup Lepton := hvSubgroupAt 33

/-- Order-2 $H_v$-subgroup `L2_23` (`.tauPos, .nu_mu`). -/
def L2_23 : HvSubgroup Lepton := hvSubgroupAt 34

/-- Order-2 $H_v$-subgroup `L2_24` (`.nubar_e, .nubar_mu`). -/
def L2_24 : HvSubgroup Lepton := hvSubgroupAt 35

/-- Order-2 $H_v$-subgroup `L2_25` (`.nubar_e, .nubar_tau`). -/
def L2_25 : HvSubgroup Lepton := hvSubgroupAt 36

/-- Order-2 $H_v$-subgroup `L2_26` (`.nubar_mu, .nubar_tau`). -/
def L2_26 : HvSubgroup Lepton := hvSubgroupAt 37

/-- Order-2 $H_v$-subgroup `L2_27` (`.nu_e, .nu_mu`). -/
def L2_27 : HvSubgroup Lepton := hvSubgroupAt 38

/-- Order-2 $H_v$-subgroup `L2_28` (`.nu_e, .nu_tau`). -/
def L2_28 : HvSubgroup Lepton := hvSubgroupAt 39

/-- Order-2 $H_v$-subgroup `L2_29` (`.nu_mu, .nu_tau`). -/
def L2_29 : HvSubgroup Lepton := hvSubgroupAt 40

/-- Order-3 $H_v$-subgroup `L3_1` (`.e, .mu, .tau`). -/
def L3_1 : HvSubgroup Lepton := hvSubgroupAt 41

/-- Order-3 $H_v$-subgroup `L3_2` (`.e, .mu, .nubar_tau`). -/
def L3_2 : HvSubgroup Lepton := hvSubgroupAt 42

/-- Order-3 $H_v$-subgroup `L3_3` (`.e, .tau, .nubar_mu`). -/
def L3_3 : HvSubgroup Lepton := hvSubgroupAt 43

/-- Order-3 $H_v$-subgroup `L3_4` (`.e, .nubar_mu, .nubar_tau`). -/
def L3_4 : HvSubgroup Lepton := hvSubgroupAt 44

/-- Order-3 $H_v$-subgroup `L3_5` (`.ePos, .muPos, .tauPos`). -/
def L3_5 : HvSubgroup Lepton := hvSubgroupAt 45

/-- Order-3 $H_v$-subgroup `L3_6` (`.ePos, .muPos, .nu_tau`). -/
def L3_6 : HvSubgroup Lepton := hvSubgroupAt 46

/-- Order-3 $H_v$-subgroup `L3_7` (`.ePos, .tauPos, .nu_mu`). -/
def L3_7 : HvSubgroup Lepton := hvSubgroupAt 47

/-- Order-3 $H_v$-subgroup `L3_8` (`.ePos, .nu_mu, .nu_tau`). -/
def L3_8 : HvSubgroup Lepton := hvSubgroupAt 48

/-- Order-3 $H_v$-subgroup `L3_9` (`.mu, .tau, .nubar_e`). -/
def L3_9 : HvSubgroup Lepton := hvSubgroupAt 49

/-- Order-3 $H_v$-subgroup `L3_10` (`.mu, .nubar_e, .nubar_tau`). -/
def L3_10 : HvSubgroup Lepton := hvSubgroupAt 50

/-- Order-3 $H_v$-subgroup `L3_11` (`.muPos, .tauPos, .nu_e`). -/
def L3_11 : HvSubgroup Lepton := hvSubgroupAt 51

/-- Order-3 $H_v$-subgroup `L3_12` (`.muPos, .nu_e, .nu_tau`). -/
def L3_12 : HvSubgroup Lepton := hvSubgroupAt 52

/-- Order-3 $H_v$-subgroup `L3_13` (`.tau, .nubar_e, .nubar_mu`). -/
def L3_13 : HvSubgroup Lepton := hvSubgroupAt 53

/-- Order-3 $H_v$-subgroup `L3_14` (`.tauPos, .nu_e, .nu_mu`). -/
def L3_14 : HvSubgroup Lepton := hvSubgroupAt 54

/-- Order-3 $H_v$-subgroup `L3_15` (`.nubar_e, .nubar_mu, .nubar_tau`). -/
def L3_15 : HvSubgroup Lepton := hvSubgroupAt 55

/-- Order-3 $H_v$-subgroup `L3_16` (`.nu_e, .nu_mu, .nu_tau`). -/
def L3_16 : HvSubgroup Lepton := hvSubgroupAt 56

/-- Order-4 $H_v$-subgroup `L4_1` (`.e, .mu, .nu_e, .nu_mu`). -/
def L4_1 : HvSubgroup Lepton := hvSubgroupAt 57

/-- Order-4 $H_v$-subgroup `L4_2` (`.e, .muPos, .nubar_mu, .nu_e`). -/
def L4_2 : HvSubgroup Lepton := hvSubgroupAt 58

/-- Order-4 $H_v$-subgroup `L4_3` (`.e, .tau, .nu_e, .nu_tau`). -/
def L4_3 : HvSubgroup Lepton := hvSubgroupAt 59

/-- Order-4 $H_v$-subgroup `L4_4` (`.e, .tauPos, .nubar_tau, .nu_e`). -/
def L4_4 : HvSubgroup Lepton := hvSubgroupAt 60

/-- Order-4 $H_v$-subgroup `L4_5` (`.ePos, .muPos, .nubar_e, .nubar_mu`). -/
def L4_5 : HvSubgroup Lepton := hvSubgroupAt 61

/-- Order-4 $H_v$-subgroup `L4_6` (`.mu, .tau, .nu_mu, .nu_tau`). -/
def L4_6 : HvSubgroup Lepton := hvSubgroupAt 62

/-- Order-4 $H_v$-subgroup `L4_7` (`.mu, .tauPos, .nubar_tau, .nu_mu`). -/
def L4_7 : HvSubgroup Lepton := hvSubgroupAt 63

/-- Order-4 $H_v$-subgroup `L4_8` (`.muPos, .tau, .nubar_mu, .nu_tau`). -/
def L4_8 : HvSubgroup Lepton := hvSubgroupAt 64

/-- Order-4 $H_v$-subgroup `L4_9` (`.muPos, .tauPos, .nubar_mu, .nubar_tau`). -/
def L4_9 : HvSubgroup Lepton := hvSubgroupAt 65

/-- Order-6 $H_v$-subgroup `L6_1` (`.e, .mu, .tau, .nubar_e, .nubar_mu, .nubar_tau`). -/
def L6_1 : HvSubgroup Lepton := hvSubgroupAt 66

/-- Order-6 $H_v$-subgroup `L6_2` (`.e, .mu, .tau, .nu_e, .nu_mu, .nu_tau`). -/
def L6_2 : HvSubgroup Lepton := hvSubgroupAt 67

/-- Order-6 $H_v$-subgroup `L6_3` (`.e, .mu, .tauPos, .nubar_tau, .nu_e, .nu_mu`). -/
def L6_3 : HvSubgroup Lepton := hvSubgroupAt 68

/-- Order-6 $H_v$-subgroup `L6_4` (`.e, .muPos, .tau, .nubar_mu, .nu_e, .nu_tau`). -/
def L6_4 : HvSubgroup Lepton := hvSubgroupAt 69

/-- Order-6 $H_v$-subgroup `L6_5` (`.e, .muPos, .tauPos, .nubar_mu, .nubar_tau, .nu_e`). -/
def L6_5 : HvSubgroup Lepton := hvSubgroupAt 70

/-- Order-6 $H_v$-subgroup `L6_6` (`.ePos, .muPos, .tau, .nubar_e, .nubar_mu, .nu_tau`). -/
def L6_6 : HvSubgroup Lepton := hvSubgroupAt 71

/-- Order-6 $H_v$-subgroup `L6_7` (`.ePos, .muPos, .tauPos, .nubar_e, .nubar_mu, .nubar_tau`). -/
def L6_7 : HvSubgroup Lepton := hvSubgroupAt 72

/-- Order-6 $H_v$-subgroup `L6_8` (`.ePos, .muPos, .tauPos, .nu_e, .nu_mu, .nu_tau`). -/
def L6_8 : HvSubgroup Lepton := hvSubgroupAt 73

/-- Order-12 $H_v$-subgroup `L12` comprising all 12 leptons (`Set.univ`). -/
def L12 : HvSubgroup Lepton := hvSubgroupAt 74

/-- Carrier characterization helper: if `finsetToMask S = hvSubgroupMaskAt i`, then
`(hvSubgroupAt i : Set Lepton) = (S : Set Lepton)`. -/
theorem coe_hvSubgroupAt_eq_of_finsetToMask {i : Fin 75} {S : Finset Lepton}
    (h : finsetToMask S = hvSubgroupMaskAt i) :
    (hvSubgroupAt i : Set Lepton) = (S : Set Lepton) := by
  rw [coe_hvSubgroupAt, ← h, maskToFinset_finsetToMask]

/-- `L12` equals the full carrier `Set.univ`. -/
@[simp] theorem coe_L12 : (L12 : Set Lepton) = Set.univ := by
  have h : finsetToMask (Finset.univ : Finset Lepton) = hvSubgroupMaskAt 74 := by decide
  rw [L12, coe_hvSubgroupAt_eq_of_finsetToMask h, Finset.coe_univ]

/-- Every $H_v$-subgroup `K` satisfies `K ≤ L12`. -/
theorem hvSubgroup_le_L12 (K : HvSubgroup Lepton) : K ≤ L12 := by
  intro x _
  change x ∈ (L12 : Set Lepton)
  rw [coe_L12]
  exact Set.mem_univ x

/-- Printed 3-element set `{e⁺, ν_μ, ν_e}` that fails closure under `leptonTableOp`. -/
def printedL3_8Set : Set Lepton := {.ePos, .nu_mu, .nu_e}

/-- Definitional unfolding of `printedL3_8Set`. -/
lemma printedL3_8Set_def : printedL3_8Set = {.ePos, .nu_mu, .nu_e} := rfl

/-- Membership characterization for `printedL3_8Set`. -/
@[simp] theorem mem_printedL3_8Set_iff (x : Lepton) :
    x ∈ printedL3_8Set ↔ x = .ePos ∨ x = .nu_mu ∨ x = .nu_e := by
  simp [printedL3_8Set]

/-- Counterexample showing `{e⁺, ν_μ, ν_e}` is not an $H_v$-subgroup under `leptonTableOp`:
`.ePos` and `.nu_e` belong to `printedL3_8Set`, `.muPos ∈ leptonTableOp .ePos .nu_e`, and
`.muPos ∉ printedL3_8Set`. -/
theorem printedL3_8Set_not_isHvSubgroup : ¬ IsHvSubgroup leptonTableOp printedL3_8Set := by
  intro h
  have he : Lepton.ePos ∈ printedL3_8Set := by simp
  have hnu : Lepton.nu_e ∈ printedL3_8Set := by simp
  have hmem : Lepton.muPos ∈ leptonTableOp .ePos .nu_e := by
    rw [mem_leptonTableOp_iff_bool]
    decide
  have hsub : Lepton.muPos ∈ printedL3_8Set := h.2 .ePos he .nu_e hnu hmem
  simp at hsub

/-- Carrier of the repaired order-3 $H_v$-subgroup `L3_8`: `{e⁺, ν_μ, ν_τ}`. -/
@[simp] theorem coe_L3_8 : (L3_8 : Set Lepton) = {.ePos, .nu_mu, .nu_tau} := by
  have h : finsetToMask ({.ePos, .nu_mu, .nu_tau} : Finset Lepton) = hvSubgroupMaskAt 48 := by
    decide
  rw [L3_8, coe_hvSubgroupAt_eq_of_finsetToMask h]
  ext x
  simp

/-- Boolean membership check for a natural number in a list. -/
def inNatListBool (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || inNatListBool x ys

@[simp] private lemma inNatListBool_eq_true (x : Nat) :
    ∀ l : List Nat, inNatListBool x l = true ↔ x ∈ l
  | [] => by simp [inNatListBool]
  | y :: ys => by
    simp only [inNatListBool, Bool.or_eq_true, beq_iff_eq, List.mem_cons,
      inNatListBool_eq_true x ys]

/-- Boolean membership check for an index `i : Fin 75` in a list. -/
def inFinListBool (i : Fin 75) : List (Fin 75) → Bool
  | [] => false
  | j :: js => (i == j) || inFinListBool i js

@[simp] private lemma inFinListBool_eq_true {i : Fin 75} :
    ∀ l : List (Fin 75), inFinListBool i l = true ↔ i ∈ l
  | [] => by simp [inFinListBool]
  | j :: js => by
    simp only [inFinListBool, Bool.or_eq_true, beq_iff_eq, List.mem_cons,
      inFinListBool_eq_true js]

/-! ### Section 3: Exhaustive Completeness Over All `4096` Subsets of `Lepton` -/

/-- Boolean membership check for a 12-bit mask `m : Fin 4096` in `hvSubgroupMaskAt`. -/
def hasSubgroupMaskBool (m : Fin 4096) : Bool :=
  (List.finRange 75).any fun i ↦ hvSubgroupMaskAt i == m

private lemma exists_fin75_mask_eq_of_bool {m : Fin 4096}
    (h : hasSubgroupMaskBool m = true) :
    ∃ i : Fin 75, hvSubgroupMaskAt i = m := by
  rw [hasSubgroupMaskBool, List.any_eq_true] at h
  rcases h with ⟨i, _, hi⟩
  exact ⟨i, beq_iff_eq.mp hi⟩

private lemma hvSubgroupMask_implies_hasSubgroupMaskBool (m : Fin 4096)
    (hcl : isHvSubgroupMask tableMaskFast m.val = true) :
    hasSubgroupMaskBool m = true := by
  have himp : ∀ x : Fin 4096,
      (!isHvSubgroupMask tableMaskFast x.val || hasSubgroupMaskBool x) = true := by
    rw [forall_fin4096_chunk32_iff]
    intro hi
    fin_cases hi <;> decide
  have hx := himp m
  rw [hcl, Bool.not_true, Bool.false_or] at hx
  exact hx

/-- Every `m : Fin 4096` passing `isHvSubgroupMask tableMaskFast` equals `hvSubgroupMaskAt i`
for a unique `i : Fin 75`. -/
theorem exists_fin75_mask_eq_of_valid {m : Fin 4096}
    (hcl : isHvSubgroupMask tableMaskFast m.val = true) :
    ∃ i : Fin 75, hvSubgroupMaskAt i = m :=
  exists_fin75_mask_eq_of_bool (hvSubgroupMask_implies_hasSubgroupMaskBool m hcl)

/-- Every bundled `K : HvSubgroup Lepton` equals `hvSubgroupAt i` for some `i : Fin 75`. -/
theorem exists_hvSubgroupAt_eq (K : HvSubgroup Lepton) :
    ∃ i : Fin 75, hvSubgroupAt i = K := by
  obtain ⟨m, hm⟩ := exists_maskToFinset_coe_eq (K : Set Lepton)
  have hsub : IsHvSubgroup leptonTableOp (maskToFinset m : Set Lepton) :=
    hm ▸ K.isHvSubgroup
  have hcl := (isHvSubgroup_maskToFinset_iff hopMaskSpec_leptonTableOp_fast m).mp hsub
  obtain ⟨i, hi⟩ := exists_fin75_mask_eq_of_valid hcl
  refine ⟨i, SetLike.coe_injective ?_⟩
  rw [coe_hvSubgroupAt, hi, hm]

/-- Set-level classification: a subset `K : Set Lepton` is an $H_v$-subgroup of
`(Lepton, leptonTableOp)` iff `K = (hvSubgroupAt i : Set Lepton)` for some `i : Fin 75`. -/
theorem isHvSubgroup_leptonTableOp_iff_exists_fin75 (K : Set Lepton) :
    IsHvSubgroup leptonTableOp K ↔ ∃ i : Fin 75, (hvSubgroupAt i : Set Lepton) = K := by
  constructor
  · intro hK
    let Ksub := HvSubgroup.ofIsHvSubgroup K hK
    obtain ⟨i, hi⟩ := exists_hvSubgroupAt_eq Ksub
    exact ⟨i, congrArg SetLike.coe hi⟩
  · rintro ⟨i, rfl⟩
    exact (hvSubgroupAt i).isHvSubgroup

/-- Finite set of leptons belonging to a bundled `K : HvSubgroup Lepton`. -/
noncomputable def hvSubgroupFinset (K : HvSubgroup Lepton) : Finset Lepton := by
  classical
  exact Finset.univ.filter fun x ↦ x ∈ K

/-- Coercion of `hvSubgroupFinset K` to `Set Lepton` equals `(K : Set Lepton)`. -/
@[simp] theorem coe_hvSubgroupFinset (K : HvSubgroup Lepton) :
    (hvSubgroupFinset K : Set Lepton) = (K : Set Lepton) := by
  classical
  ext x
  simp [hvSubgroupFinset]

@[simp] private lemma hvSubgroupFinset_hvSubgroupAt (i : Fin 75) :
    hvSubgroupFinset (hvSubgroupAt i) = maskToFinset (hvSubgroupMaskAt i) := by
  apply Finset.coe_injective
  rw [coe_hvSubgroupFinset, coe_hvSubgroupAt]

/-- Cardinality of `hvSubgroupFinset (hvSubgroupAt i)` equals `popCount12` of its mask. -/
theorem card_hvSubgroupFinset_hvSubgroupAt (i : Fin 75) :
    (hvSubgroupFinset (hvSubgroupAt i)).card = popCount12 (hvSubgroupMaskAt i).val := by
  rw [hvSubgroupFinset_hvSubgroupAt, card_maskToFinset_eq_popCount12]

/-- Canonical equivalence `HvSubgroup Lepton ≃ Fin 75`. -/
noncomputable def hvSubgroupEquivFin75 : HvSubgroup Lepton ≃ Fin 75 where
  toFun K := indexOfMask (finsetToMask (hvSubgroupFinset K))
  invFun := hvSubgroupAt
  left_inv K := by
    obtain ⟨i, rfl⟩ := exists_hvSubgroupAt_eq K
    dsimp
    rw [hvSubgroupFinset_hvSubgroupAt, finsetToMask_maskToFinset, indexOfMask_hvSubgroupMaskAt]
  right_inv i := by
    dsimp
    rw [hvSubgroupFinset_hvSubgroupAt, finsetToMask_maskToFinset, indexOfMask_hvSubgroupMaskAt]

/-- Evaluation of `hvSubgroupEquivFin75` on `hvSubgroupAt i`. -/
@[simp] theorem hvSubgroupEquivFin75_hvSubgroupAt (i : Fin 75) :
    hvSubgroupEquivFin75 (hvSubgroupAt i) = i :=
  hvSubgroupEquivFin75.right_inv i

/-- Evaluation of `hvSubgroupEquivFin75.symm` on `i : Fin 75`. -/
@[simp] theorem hvSubgroupEquivFin75_symm_apply (i : Fin 75) :
    hvSubgroupEquivFin75.symm i = hvSubgroupAt i := rfl

/-- Canonical `Fintype` instance on `HvSubgroup Lepton` of cardinality `75`. -/
noncomputable instance instFintypeHvSubgroupLepton : Fintype (HvSubgroup Lepton) :=
  Fintype.ofEquiv (Fin 75) hvSubgroupEquivFin75.symm

/-- `(Lepton, leptonTableOp)` has exactly 75 $H_v$-subgroups. -/
theorem card_hvSubgroup_eq : Fintype.card (HvSubgroup Lepton) = 75 :=
  Fintype.card_congr hvSubgroupEquivFin75

/-! ### Section 4: Order-by-Order Classification (Theorem 5.6(1)–(6)) -/

/-- List of all 12 order-1 $H_v$-subgroups `[L1_1, ..., L1_12]`. -/
def order1HvSubgroups : List (HvSubgroup Lepton) :=
  [L1_1, L1_2, L1_3, L1_4, L1_5, L1_6, L1_7, L1_8, L1_9, L1_10, L1_11, L1_12]

/-- List of all 29 order-2 $H_v$-subgroups `[L2_1, ..., L2_29]`. -/
def order2HvSubgroups : List (HvSubgroup Lepton) :=
  [ L2_1, L2_2, L2_3, L2_4, L2_5, L2_6, L2_7, L2_8, L2_9, L2_10,
    L2_11, L2_12, L2_13, L2_14, L2_15, L2_16, L2_17, L2_18, L2_19, L2_20,
    L2_21, L2_22, L2_23, L2_24, L2_25, L2_26, L2_27, L2_28, L2_29 ]

/-- List of all 16 order-3 $H_v$-subgroups `[L3_1, ..., L3_16]`. -/
def order3HvSubgroups : List (HvSubgroup Lepton) :=
  [ L3_1, L3_2, L3_3, L3_4, L3_5, L3_6, L3_7, L3_8,
    L3_9, L3_10, L3_11, L3_12, L3_13, L3_14, L3_15, L3_16 ]

/-- List of all 9 order-4 $H_v$-subgroups `[L4_1, ..., L4_9]`. -/
def order4HvSubgroups : List (HvSubgroup Lepton) :=
  [L4_1, L4_2, L4_3, L4_4, L4_5, L4_6, L4_7, L4_8, L4_9]

/-- List of all 8 order-6 $H_v$-subgroups `[L6_1, ..., L6_8]`. -/
def order6HvSubgroups : List (HvSubgroup Lepton) :=
  [L6_1, L6_2, L6_3, L6_4, L6_5, L6_6, L6_7, L6_8]

/-- Complete list of all 75 $H_v$-subgroups in canonical order. -/
def allHvSubgroups : List (HvSubgroup Lepton) :=
  (List.finRange 75).map hvSubgroupAt

/-- `allHvSubgroups` has length 75 and contains no duplicates. -/
theorem allHvSubgroups_length_and_nodup :
    allHvSubgroups.length = 75 ∧ allHvSubgroups.Nodup :=
  ⟨by simp [allHvSubgroups],
    (List.nodup_map_iff hvSubgroupAt_injective).mpr (List.nodup_finRange 75)⟩

/-- Exact lengths of the order-1, order-2, order-3, order-4, and order-6 lists. -/
theorem orderLists_length :
    order1HvSubgroups.length = 12 ∧
    order2HvSubgroups.length = 29 ∧
    order3HvSubgroups.length = 16 ∧
    order4HvSubgroups.length = 9 ∧
    order6HvSubgroups.length = 8 := by
  simp [order1HvSubgroups, order2HvSubgroups, order3HvSubgroups, order4HvSubgroups,
    order6HvSubgroups]

/-- Every $H_v$-subgroup of `(Lepton, leptonTableOp)` has order in `{1, 2, 3, 4, 6, 12}` and
in particular never has order `5, 7, 8, 9, 10, 11` (Theorem 5.6(1)). -/
theorem hvSubgroup_card_not_forbidden (K : HvSubgroup Lepton) :
    (hvSubgroupFinset K).card ∈ ([1, 2, 3, 4, 6, 12] : List Nat) ∧
      (hvSubgroupFinset K).card ∉ ([5, 7, 8, 9, 10, 11] : List Nat) := by
  obtain ⟨i, rfl⟩ := exists_hvSubgroupAt_eq K
  rw [card_hvSubgroupFinset_hvSubgroupAt]
  have h1 : ∀ i : Fin 75,
      inNatListBool (popCount12 (hvSubgroupMaskAt i).val) [1, 2, 3, 4, 6, 12] = true := by
    decide
  have h2 : ∀ i : Fin 75,
      inNatListBool (popCount12 (hvSubgroupMaskAt i).val) [5, 7, 8, 9, 10, 11] = false := by
    decide
  exact ⟨(inNatListBool_eq_true _ _).mp (h1 i),
    fun hm ↦ Bool.false_ne_true ((h2 i).symm.trans ((inNatListBool_eq_true _ _).mpr hm))⟩

private lemma mem_map_hvSubgroupAt_iff (indices : List (Fin 75)) (i : Fin 75) :
    hvSubgroupAt i ∈ indices.map hvSubgroupAt ↔ i ∈ indices := by
  simp [hvSubgroupAt_injective.eq_iff]

private lemma hvSubgroup_card_eq_iff_mem_map (K : HvSubgroup Lepton) (n : Nat)
    (idxs : List (Fin 75))
    (hbool : ∀ i : Fin 75,
      ((popCount12 (hvSubgroupMaskAt i).val == n) == inFinListBool i idxs) = true) :
    (hvSubgroupFinset K).card = n ↔ K ∈ idxs.map hvSubgroupAt := by
  obtain ⟨i, rfl⟩ := exists_hvSubgroupAt_eq K
  rw [card_hvSubgroupFinset_hvSubgroupAt, mem_map_hvSubgroupAt_iff, ← inFinListBool_eq_true]
  simpa using congrArg (· = true) (beq_iff_eq.mp (hbool i))

/-- Exact characterization of the 12 order-1 $H_v$-subgroups (Theorem 5.6(2)). -/
theorem hvSubgroup_card_eq_one_iff (K : HvSubgroup Lepton) :
    (hvSubgroupFinset K).card = 1 ↔ K ∈ order1HvSubgroups :=
  hvSubgroup_card_eq_iff_mem_map K 1 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] (by decide)

/-- Exact characterization of the 29 order-2 $H_v$-subgroups (Theorem 5.6(3)). -/
theorem hvSubgroup_card_eq_two_iff (K : HvSubgroup Lepton) :
    (hvSubgroupFinset K).card = 2 ↔ K ∈ order2HvSubgroups :=
  hvSubgroup_card_eq_iff_mem_map K 2
    [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33,
      34, 35, 36, 37, 38, 39, 40] (by decide)

/-- Exact characterization of the 16 order-3 $H_v$-subgroups (Theorem 5.6(4)). -/
theorem hvSubgroup_card_eq_three_iff (K : HvSubgroup Lepton) :
    (hvSubgroupFinset K).card = 3 ↔ K ∈ order3HvSubgroups :=
  hvSubgroup_card_eq_iff_mem_map K 3
    [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] (by decide)

/-- Exact characterization of the 9 order-4 $H_v$-subgroups (Theorem 5.6(5)). -/
theorem hvSubgroup_card_eq_four_iff (K : HvSubgroup Lepton) :
    (hvSubgroupFinset K).card = 4 ↔ K ∈ order4HvSubgroups :=
  hvSubgroup_card_eq_iff_mem_map K 4 [57, 58, 59, 60, 61, 62, 63, 64, 65] (by decide)

/-- Exact characterization of the 8 order-6 $H_v$-subgroups (Theorem 5.6(6)). -/
theorem hvSubgroup_card_eq_six_iff (K : HvSubgroup Lepton) :
    (hvSubgroupFinset K).card = 6 ↔ K ∈ order6HvSubgroups :=
  hvSubgroup_card_eq_iff_mem_map K 6 [66, 67, 68, 69, 70, 71, 72, 73] (by decide)

/-- Exact characterization of the unique order-12 $H_v$-subgroup `L12`. -/
theorem hvSubgroup_card_eq_twelve_iff (K : HvSubgroup Lepton) :
    (hvSubgroupFinset K).card = 12 ↔ K = L12 := by
  obtain ⟨i, rfl⟩ := exists_hvSubgroupAt_eq K
  rw [card_hvSubgroupFinset_hvSubgroupAt, L12, hvSubgroupAt_injective.eq_iff]
  have hbool : ∀ i : Fin 75,
      ((popCount12 (hvSubgroupMaskAt i).val == 12) == (i == 74)) = true := by decide
  simpa using congrArg (· = true) (beq_iff_eq.mp (hbool i))

/-! ### Section 5: Reproductivity and Conservation-Law $H_v$-Subgroups -/

/-- Every $H_v$-subgroup of `(Lepton, leptonTableOp)` is reproductive. -/
theorem hvSubgroup_isReproductive (K : HvSubgroup Lepton) :
    IsReproductiveHvSubgroup leptonTableOp (K : Set Lepton) := by
  obtain ⟨i, rfl⟩ := exists_hvSubgroupAt_eq K
  rw [coe_hvSubgroupAt, isReproductiveHvSubgroup_maskToFinset_iff hopMaskSpec_leptonTableOp_fast]
  have hrep : ∀ i : Fin 75,
      isReprodHvSubgroupMask tableMaskFast (hvSubgroupMaskAt i).val = true := by decide
  exact hrep i

/-- Every $H_v$-subgroup `K` of `(Lepton, leptonTableOp)` forms an $H_v$-group on `↥K`
under the restricted hyperoperation `Hyperop.restrictHop leptonTableOp K`. -/
theorem hvSubgroup_restrict_isHvGroup (K : HvSubgroup Lepton) :
    IsHvGroup (restrictHop leptonTableOp (K : Set Lepton)) :=
  (hvSubgroup_isReproductive K).isHvGroup_restrict leptonTableOp_isTotal leptonTableOp_isWeakAssoc

/-- Bundled `HvGroup K` structure on every closed $H_v$-subgroup `K : HvSubgroup Lepton` via
`HvSubgroup.toHvGroup`. -/
@[instance_reducible] def hvSubgroupToHvGroup (K : HvSubgroup Lepton) : HvGroup K :=
  K.toHvGroup (hvSubgroup_isReproductive K)

/-- The 6 additional 12-bit subgroup masks under `leptonConservationOp` containing
`{e⁺, ν̄_e}` (`{2, 3}`, `{2, 3, 4, 5}`, `{2, 3, 8, 9}`, `{2, 3, 4, 5, 8, 9}`,
`{2, 3, 10, 11}`, `{2, 3, 4, 5, 10, 11}`). -/
def consExtraSubgroupMasks : List Nat :=
  [12, 60, 780, 828, 3084, 3132]

/-- Complete list of all 81 $H_v$-subgroup 12-bit masks under `leptonConservationOp`. -/
def consSubgroupMasks : List Nat :=
  hvSubgroupMaskList ++ consExtraSubgroupMasks

/-- `(Lepton, leptonConservationOp)` has 81 distinct $H_v$-subgroup masks. -/
theorem consSubgroupMasks_length_and_nodup :
    consSubgroupMasks.length = 81 ∧ consSubgroupMasks.Nodup := by
  decide

private lemma cons_subgroup_check_lo (hi : Fin 128) (lo : Fin 16) :
    (isHvSubgroupMask consMaskFast (hi.val * 16 + lo.val) ==
      inNatListBool (hi.val * 16 + lo.val) consSubgroupMasks) = true := by
  revert lo
  fin_cases hi <;> decide

private lemma cons_subgroup_check_hi (hi : Fin 128) (lo : Fin 16) :
    (isHvSubgroupMask consMaskFast (2048 + hi.val * 16 + lo.val) ==
      inNatListBool (2048 + hi.val * 16 + lo.val) consSubgroupMasks) = true := by
  revert lo
  fin_cases hi <;> decide

/-- Classification of all 81 $H_v$-subgroups of `(Lepton, leptonConservationOp)`. -/
theorem isHvSubgroup_leptonConservationOp_iff (m : Fin 4096) :
    IsHvSubgroup leptonConservationOp (maskToFinset m : Set Lepton) ↔
      m.val ∈ consSubgroupMasks := by
  rw [isHvSubgroup_maskToFinset_iff hopMaskSpec_leptonConservationOp_fast m,
    ← inNatListBool_eq_true]
  have hm : (isHvSubgroupMask consMaskFast m.val ==
      inNatListBool m.val consSubgroupMasks) = true := by
    by_cases hlt : m.val < 2048
    · have h1 : m.val / 16 < 128 := by omega
      have h2 : m.val % 16 < 16 := Nat.mod_lt _ (by decide)
      have hdiv : (⟨m.val / 16, h1⟩ : Fin 128).val * 16 +
          (⟨m.val % 16, h2⟩ : Fin 16).val = m.val := by
        dsimp
        omega
      rw [← hdiv]
      exact cons_subgroup_check_lo ⟨m.val / 16, h1⟩ ⟨m.val % 16, h2⟩
    · have h1 : (m.val - 2048) / 16 < 128 := by omega
      have h2 : (m.val - 2048) % 16 < 16 := Nat.mod_lt _ (by decide)
      have hdiv : 2048 + (⟨(m.val - 2048) / 16, h1⟩ : Fin 128).val * 16 +
          (⟨(m.val - 2048) % 16, h2⟩ : Fin 16).val = m.val := by
        dsimp
        omega
      rw [← hdiv]
      exact cons_subgroup_check_hi ⟨(m.val - 2048) / 16, h1⟩ ⟨(m.val - 2048) % 16, h2⟩
  simpa using congrArg (· = true) (beq_iff_eq.mp hm)

end Papers.arxiv_1008_0772

end
