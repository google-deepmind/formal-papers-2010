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

public import Papers.arxiv_1008_0772.LeptonMasks

import Mathlib.Tactic.FinCases

/-!
# $H_v$-Group Structure and Associativity Analysis on Leptons (`arXiv:1008.0772v1`)

This module formalizes Section 5's algebraic hyperstructure analysis on the 12-lepton carrier
`Lepton` (`Theorem 5.1`, `Lemma 5.2`, `Lemma 5.3`, `Lemma 5.4`, and `Remark 5.5` of
`arXiv:1008.0772v1`), both for the literal printed interaction table `leptonTableOp` and for the
physical conservation-law hyperoperation `leptonConservationOp`.

## Main declarations
- `Papers.arxiv_1008_0772.leptonTableOp_isHvGroup`,
  `Papers.arxiv_1008_0772.instHvGroupLepton`: `(Lepton, leptonTableOp)` is an $H_v$-group.
- `Papers.arxiv_1008_0772.leptonTableOp_not_isComm`,
  `Papers.arxiv_1008_0772.leptonTableOp_not_isCommHvGroup`: `leptonTableOp` is not commutative
  because `leptonTableOp .ePos .nubar_e ≠ leptonTableOp .nubar_e .ePos`, refuting the abelian
  claim of Theorem 5.1 on the literal Table 2 entry.
- `Papers.arxiv_1008_0772.lemma5_2_printed_counterexample`,
  `Papers.arxiv_1008_0772.lemma5_3_printed_counterexample`: counterexamples showing that
  Lemma 5.2 and Lemma 5.3 have swapped inclusion directions in `arXiv:1008.0772v1`.
- `Papers.arxiv_1008_0772.not_hopRight_subset_hopLeft_iff_lemma5_2Triples`: repaired Lemma 5.2
  classifying all 15 triples with `¬ ((a ⊗ b) ⊗ c ⊆ a ⊗ (b ⊗ c))`.
- `Papers.arxiv_1008_0772.not_hopLeft_subset_hopRight_iff_lemma5_3Triples`: repaired Lemma 5.3
  classifying all 16 triples with `¬ (a ⊗ (b ⊗ c) ⊆ (a ⊗ b) ⊗ c)`.
- `Papers.arxiv_1008_0772.hopRight_ne_hopLeft_iff_lemma5_4Triples`: Lemma 5.4 classifying all 27
  non-associative triples `(a ⊗ b) ⊗ c ≠ a ⊗ (b ⊗ c)`.
- `Papers.arxiv_1008_0772.leptonTableOp_not_isAssoc`: Remark 5.5
  (`¬ Hyperop.IsAssoc leptonTableOp`).
- `Papers.arxiv_1008_0772.leptonConservationOp_isAssoc`,
  `Papers.arxiv_1008_0772.leptonConservationOp_isCommHvGroup`,
  `Papers.arxiv_1008_0772.leptonConservationOp_isMartyHypergroup`,
  `Papers.arxiv_1008_0772.conservationCommHvGroup`,
  `Papers.arxiv_1008_0772.conservationMartyHypergroup`: under the conservation-law
  hyperoperation `leptonConservationOp`, `(Lepton, leptonConservationOp)` is strictly associative,
  abelian, and hence both an abelian $H_v$-group and a commutative Marty hypergroup.

## Source correspondence
- `arXiv:1008.0772v1`, Section 5, Theorem 5.1.
- `arXiv:1008.0772v1`, Section 5, Lemma 5.2, Lemma 5.3, Lemma 5.4, Remark 5.5.

## Formalization Notes
- **Theorem 5.1**: `(Lepton, leptonTableOp)` is an $H_v$-group, but not abelian, because
  `leptonTableOp .ePos .nubar_e = {.ePos, .nubar_e}` differs from
  `leptonTableOp .nubar_e .ePos = {.ePos, .nubar_mu}`.
  With the symmetric conservation-law entry `{.ePos, .nubar_e}`, `(Lepton, leptonConservationOp)` is
  an abelian $H_v$-group (and a commutative Marty hypergroup).
- **Lemmas 5.2 & 5.3**: The inclusion symbols `⊈` between `[A, [B, C]]` and `[[A, B], C]` are
  interchanged in `arXiv:1008.0772v1`: the 15 triples in Lemma 5.2 satisfy
  `[[A, B], C] ⊈ [A, [B, C]]`, while the 16 triples in Lemma 5.3 satisfy
  `[A, [B, C]] ⊈ [[A, B], C]`.
- **Lemma 5.4**: Triple 8 is printed as `[t, e^+, e^+]` in `arXiv:1008.0772v1`, a typographical
  misprint for `[\tau, e^+, e^+]`.
- **Conservation-law associativity**: Under `leptonConservationOp`, all 1,728 triples satisfy
  `[[A, B], C] = [A, [B, C]]` (associativity fails on 27 triples solely due to the Table 2 entry at
  `(\bar\nu_e, e^+)`).
-/

@[expose] public section

namespace Papers.arxiv_1008_0772

open Hyperop

/-! ### Section 1: $H_v$-Group Verification and Non-Commutativity of `leptonTableOp` -/

/-- Every binary hyperproduct `leptonTableOp a b` is nonempty. -/
theorem leptonTableOp_isTotal : IsTotal leptonTableOp :=
  isTotal_iff.mpr leptonTableOp_nonempty

/-- Weak associativity `a ⊗ (b ⊗ c) ∩ (a ⊗ b) ⊗ c ≠ ∅` holds for all `a, b, c : Lepton`
under `leptonTableOp`. -/
theorem leptonTableOp_isWeakAssoc : IsWeakAssoc leptonTableOp := by
  rw [isWeakAssoc_iff]
  intro a
  simp only [hopInter_nonempty_iff_mask hopMaskSpec_leptonTableOp_fast]
  rw [Lepton.forall_pair_iff_fin144]
  cases a <;> decide

/-- Two-sided reproduction `a ⊗ L = L` and `L ⊗ a = L` holds for all `a : Lepton`
under `leptonTableOp`. -/
theorem leptonTableOp_isReproductive : IsReproductive leptonTableOp := by
  rw [isReproductive_iff]
  intro a
  rw [reprod_left_iff_mask hopMaskSpec_leptonTableOp_fast,
    reprod_right_iff_mask hopMaskSpec_leptonTableOp_fast]
  cases a <;> decide

/-- `(Lepton, leptonTableOp)` is an $H_v$-group. -/
theorem leptonTableOp_isHvGroup : IsHvGroup leptonTableOp :=
  ⟨leptonTableOp_isTotal, leptonTableOp_isWeakAssoc, leptonTableOp_isReproductive⟩

/-- Canonical `HvGroup Lepton` instance for the printed lepton interaction table. -/
instance instHvGroupLepton : HvGroup Lepton where
  hop_weak_assoc := leptonTableOp_isWeakAssoc
  reprod_left a := (leptonTableOp_isReproductive a).1
  reprod_right a := (leptonTableOp_isReproductive a).2

/-- Counterexample showing `leptonTableOp` is not commutative:
`leptonTableOp .ePos .nubar_e ≠ leptonTableOp .nubar_e .ePos`. -/
theorem leptonTableOp_nubar_e_comm_counterexample :
    leptonTableOp .ePos .nubar_e ≠ leptonTableOp .nubar_e .ePos := by
  rw [leptonTableOp_ePos_nubar_e, leptonTableOp_nubar_e_ePos, ne_eq, Set.ext_iff]
  intro h
  have hmem : Lepton.nubar_mu ∈ ({.ePos, .nubar_mu} : Set Lepton) := by simp
  have hmem' := (h .nubar_mu).mpr hmem
  simp at hmem'

/-- `leptonTableOp` is not commutative. -/
theorem leptonTableOp_not_isComm : ¬ IsComm leptonTableOp := by
  rw [isComm_iff]
  intro h
  exact leptonTableOp_nubar_e_comm_counterexample (h .ePos .nubar_e)

/-- `(Lepton, leptonTableOp)` is not an abelian $H_v$-group. -/
theorem leptonTableOp_not_isCommHvGroup : ¬ IsCommHvGroup leptonTableOp := by
  rw [isCommHvGroup_iff]
  exact fun h ↦ leptonTableOp_not_isComm h.2

/-! ### Section 2: Associativity Inclusion Lists and Non-Associativity -/

/-- The 15 lepton triples `(A, B, C)` satisfying `¬ ((A ⊗ B) ⊗ C ⊆ A ⊗ (B ⊗ C))` under
`leptonTableOp`. -/
def lemma5_2Triples : List (Lepton × Lepton × Lepton) :=
  [ (.ePos, .mu, .ePos),
    (.ePos, .tau, .ePos),
    (.ePos, .nubar_tau, .ePos),
    (.mu, .ePos, .ePos),
    (.muPos, .nubar_e, .ePos),
    (.tau, .ePos, .ePos),
    (.tauPos, .nubar_e, .ePos),
    (.nubar_e, .ePos, .ePos),
    (.nubar_e, .ePos, .mu),
    (.nubar_e, .ePos, .tauPos),
    (.nubar_e, .ePos, .nu_mu),
    (.nubar_e, .ePos, .nu_tau),
    (.nubar_tau, .ePos, .ePos),
    (.nu_e, .nubar_e, .ePos),
    (.nu_tau, .nubar_e, .ePos) ]

/-- The 16 lepton triples `(A, B, C)` satisfying `¬ (A ⊗ (B ⊗ C) ⊆ (A ⊗ B) ⊗ C)` under
`leptonTableOp`. -/
def lemma5_3Triples : List (Lepton × Lepton × Lepton) :=
  [ (.ePos, .nubar_e, .ePos),
    (.mu, .nubar_e, .ePos),
    (.tauPos, .nubar_e, .ePos),
    (.nubar_e, .ePos, .muPos),
    (.nubar_e, .ePos, .tauPos),
    (.nubar_e, .ePos, .nu_e),
    (.nubar_e, .ePos, .nu_tau),
    (.nubar_e, .tauPos, .nubar_e),
    (.nubar_e, .nubar_e, .ePos),
    (.nubar_e, .nubar_e, .tauPos),
    (.nubar_e, .nubar_e, .nu_mu),
    (.nubar_e, .nubar_e, .nu_tau),
    (.nubar_e, .nu_mu, .nubar_e),
    (.nubar_e, .nu_tau, .nubar_e),
    (.nu_mu, .nubar_e, .ePos),
    (.nu_tau, .nubar_e, .ePos) ]

/-- The 27 lepton triples `(A, B, C)` satisfying `(A ⊗ B) ⊗ C ≠ A ⊗ (B ⊗ C)` under
`leptonTableOp` (with the misprinted `[t, e^+, e^+]` resolved to `(.tau, .ePos, .ePos)`). -/
def lemma5_4Triples : List (Lepton × Lepton × Lepton) :=
  [ (.ePos, .mu, .ePos),
    (.ePos, .tau, .ePos),
    (.ePos, .nubar_e, .ePos),
    (.ePos, .nubar_tau, .ePos),
    (.mu, .ePos, .ePos),
    (.mu, .nubar_e, .ePos),
    (.muPos, .nubar_e, .ePos),
    (.tau, .ePos, .ePos),
    (.tauPos, .nubar_e, .ePos),
    (.nubar_e, .ePos, .ePos),
    (.nubar_e, .ePos, .mu),
    (.nubar_e, .ePos, .muPos),
    (.nubar_e, .ePos, .tauPos),
    (.nubar_e, .ePos, .nu_e),
    (.nubar_e, .ePos, .nu_mu),
    (.nubar_e, .ePos, .nu_tau),
    (.nubar_e, .tauPos, .nubar_e),
    (.nubar_e, .nubar_e, .ePos),
    (.nubar_e, .nubar_e, .tauPos),
    (.nubar_e, .nubar_e, .nu_mu),
    (.nubar_e, .nubar_e, .nu_tau),
    (.nubar_e, .nu_mu, .nubar_e),
    (.nubar_e, .nu_tau, .nubar_e),
    (.nubar_tau, .ePos, .ePos),
    (.nu_e, .nubar_e, .ePos),
    (.nu_mu, .nubar_e, .ePos),
    (.nu_tau, .nubar_e, .ePos) ]

/-- Boolean equality for lepton triples. -/
def tripleEq (x y : Lepton × Lepton × Lepton) : Bool :=
  (x.1 == y.1) && (x.2.1 == y.2.1) && (x.2.2 == y.2.2)

@[simp] private lemma tripleEq_eq_true (x y : Lepton × Lepton × Lepton) :
    tripleEq x y = true ↔ x = y := by
  rcases x with ⟨a, b, c⟩
  rcases y with ⟨a', b', c'⟩
  simp [tripleEq, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- Boolean membership check in a list of lepton triples. -/
def inTripleListBool (x : Lepton × Lepton × Lepton) :
    List (Lepton × Lepton × Lepton) → Bool
  | [] => false
  | y :: ys => tripleEq x y || inTripleListBool x ys

@[simp] private lemma inTripleListBool_eq_true (x : Lepton × Lepton × Lepton) :
    ∀ l : List (Lepton × Lepton × Lepton), inTripleListBool x l = true ↔ x ∈ l
  | [] => by simp [inTripleListBool]
  | y :: ys => by
    simp only [inTripleListBool, Bool.or_eq_true, tripleEq_eq_true, List.mem_cons,
      inTripleListBool_eq_true x ys]

/-- `lemma5_2Triples` has 15 distinct entries. -/
theorem lemma5_2Triples_length_and_nodup :
    lemma5_2Triples.length = 15 ∧ lemma5_2Triples.Nodup := by
  decide

/-- `lemma5_3Triples` has 16 distinct entries. -/
theorem lemma5_3Triples_length_and_nodup :
    lemma5_3Triples.length = 16 ∧ lemma5_3Triples.Nodup := by
  decide

/-- `lemma5_4Triples` has 27 distinct entries. -/
theorem lemma5_4Triples_length_and_nodup :
    lemma5_4Triples.length = 27 ∧ lemma5_4Triples.Nodup := by
  decide

/-- Counterexample showing that the literal inclusion direction `¬ (A ⊗ (B ⊗ C) ⊆ (A ⊗ B) ⊗ C)`
does not characterize `lemma5_2Triples`: `(.ePos, .mu, .ePos) ∈ lemma5_2Triples` satisfies
`A ⊗ (B ⊗ C) ⊆ (A ⊗ B) ⊗ C`, whereas `(.ePos, .nubar_e, .ePos) ∉ lemma5_2Triples` satisfies
`¬ (A ⊗ (B ⊗ C) ⊆ (A ⊗ B) ⊗ C)`. -/
theorem lemma5_2_printed_counterexample :
    ((.ePos, .mu, .ePos) ∈ lemma5_2Triples ∧
      hopLeft leptonTableOp .ePos (leptonTableOp .mu .ePos) ⊆
        hopRight leptonTableOp (leptonTableOp .ePos .mu) .ePos) ∧
    ((.ePos, .nubar_e, .ePos) ∉ lemma5_2Triples ∧
      ¬ (hopLeft leptonTableOp .ePos (leptonTableOp .nubar_e .ePos) ⊆
        hopRight leptonTableOp (leptonTableOp .ePos .nubar_e) .ePos)) := by
  rw [← inTripleListBool_eq_true, ← inTripleListBool_eq_true,
    hopLeft_subset_hopRight_iff_mask hopMaskSpec_leptonTableOp_fast,
    hopLeft_subset_hopRight_iff_mask hopMaskSpec_leptonTableOp_fast]
  decide

/-- Counterexample showing that the literal inclusion direction `¬ ((A ⊗ B) ⊗ C ⊆ A ⊗ (B ⊗ C))`
does not characterize `lemma5_3Triples`: `(.ePos, .nubar_e, .ePos) ∈ lemma5_3Triples` satisfies
`(A ⊗ B) ⊗ C ⊆ A ⊗ (B ⊗ C)`, whereas `(.ePos, .mu, .ePos) ∉ lemma5_3Triples` satisfies
`¬ ((A ⊗ B) ⊗ C ⊆ A ⊗ (B ⊗ C))`. -/
theorem lemma5_3_printed_counterexample :
    ((.ePos, .nubar_e, .ePos) ∈ lemma5_3Triples ∧
      hopRight leptonTableOp (leptonTableOp .ePos .nubar_e) .ePos ⊆
        hopLeft leptonTableOp .ePos (leptonTableOp .nubar_e .ePos)) ∧
    ((.ePos, .mu, .ePos) ∉ lemma5_3Triples ∧
      ¬ (hopRight leptonTableOp (leptonTableOp .ePos .mu) .ePos ⊆
        hopLeft leptonTableOp .ePos (leptonTableOp .mu .ePos))) := by
  rw [← inTripleListBool_eq_true, ← inTripleListBool_eq_true,
    hopRight_subset_hopLeft_iff_mask hopMaskSpec_leptonTableOp_fast,
    hopRight_subset_hopLeft_iff_mask hopMaskSpec_leptonTableOp_fast]
  decide

private lemma iff_of_bool_neg_eq {b₁ b₂ : Bool} (h : ((!b₁) == b₂) = true) :
    ¬ (b₁ = true) ↔ b₂ = true := by
  cases b₁ <;> cases b₂ <;> simp_all

/-- Exact characterization of all 15 triples `(a, b, c)` where `(a ⊗ b) ⊗ c` is not a subset of
`a ⊗ (b ⊗ c)` under `leptonTableOp`. -/
theorem not_hopRight_subset_hopLeft_iff_lemma5_2Triples (a b c : Lepton) :
    ¬ (hopRight leptonTableOp (leptonTableOp a b) c ⊆
      hopLeft leptonTableOp a (leptonTableOp b c)) ↔
      (a, b, c) ∈ lemma5_2Triples := by
  rw [hopRight_subset_hopLeft_iff_mask hopMaskSpec_leptonTableOp_fast, ← inTripleListBool_eq_true]
  refine iff_of_bool_neg_eq ?_
  revert b c
  rw [Lepton.forall_pair_iff_fin144]
  cases a <;> decide

/-- Exact characterization of all 16 triples `(a, b, c)` where `a ⊗ (b ⊗ c)` is not a subset of
`(a ⊗ b) ⊗ c` under `leptonTableOp`. -/
theorem not_hopLeft_subset_hopRight_iff_lemma5_3Triples (a b c : Lepton) :
    ¬ (hopLeft leptonTableOp a (leptonTableOp b c) ⊆
      hopRight leptonTableOp (leptonTableOp a b) c) ↔
      (a, b, c) ∈ lemma5_3Triples := by
  rw [hopLeft_subset_hopRight_iff_mask hopMaskSpec_leptonTableOp_fast, ← inTripleListBool_eq_true]
  refine iff_of_bool_neg_eq ?_
  revert b c
  rw [Lepton.forall_pair_iff_fin144]
  cases a <;> decide

/-- Exact characterization of all 27 triples `(a, b, c)` where `(a ⊗ b) ⊗ c ≠ a ⊗ (b ⊗ c)`
under `leptonTableOp`. -/
theorem hopRight_ne_hopLeft_iff_lemma5_4Triples (a b c : Lepton) :
    hopRight leptonTableOp (leptonTableOp a b) c ≠
      hopLeft leptonTableOp a (leptonTableOp b c) ↔
      (a, b, c) ∈ lemma5_4Triples := by
  rw [ne_eq, hopRight_eq_hopLeft_iff_mask hopMaskSpec_leptonTableOp_fast,
    ← inTripleListBool_eq_true]
  refine iff_of_bool_neg_eq ?_
  revert b c
  rw [Lepton.forall_pair_iff_fin144]
  cases a <;> decide

/-- `lemma5_4Triples` is the exact union of `lemma5_2Triples` and `lemma5_3Triples`. -/
theorem mem_lemma5_4Triples_iff_mem_union (a b c : Lepton) :
    (a, b, c) ∈ lemma5_4Triples ↔
      (a, b, c) ∈ lemma5_2Triples ∨ (a, b, c) ∈ lemma5_3Triples := by
  rw [← not_hopRight_subset_hopLeft_iff_lemma5_2Triples,
    ← not_hopLeft_subset_hopRight_iff_lemma5_3Triples,
    ← hopRight_ne_hopLeft_iff_lemma5_4Triples, ne_eq, Set.Subset.antisymm_iff]
  tauto

/-- `leptonTableOp` is not associative. -/
theorem leptonTableOp_not_isAssoc : ¬ IsAssoc leptonTableOp := by
  rw [isAssoc_iff]
  intro hass
  exact (hopRight_ne_hopLeft_iff_lemma5_4Triples .ePos .mu .ePos).mpr
    (by decide) (hass .ePos .mu .ePos)

/-! ### Section 3: Associativity and Commutativity of `leptonConservationOp` -/

/-- Every binary hyperproduct `leptonConservationOp a b` is nonempty. -/
theorem leptonConservationOp_isTotal : IsTotal leptonConservationOp := by
  rw [isTotal_iff]
  intro a b
  rw [hop_nonempty_iff_mask hopMaskSpec_leptonConservationOp_fast]
  cases a <;> cases b <;> decide

/-- The physical conservation-law hyperoperation `leptonConservationOp` is strictly associative
across all `12 × 12 × 12 = 1728` lepton triples. -/
theorem leptonConservationOp_isAssoc : IsAssoc leptonConservationOp := by
  rw [isAssoc_iff]
  intro a b c
  rw [hopRight_eq_hopLeft_iff_mask hopMaskSpec_leptonConservationOp_fast]
  revert b c
  rw [Lepton.forall_pair_iff_fin144]
  cases a <;> decide

/-- `leptonConservationOp` is commutative for all `a, b : Lepton`. -/
theorem leptonConservationOp_isComm : IsComm leptonConservationOp := by
  rw [isComm_iff]
  intro a b
  ext z
  simp only [mem_leptonConservationOp_iff_bool]
  cases a <;> cases b <;> cases z <;> decide

/-- Two-sided reproduction holds for `leptonConservationOp`. -/
theorem leptonConservationOp_isReproductive : IsReproductive leptonConservationOp := by
  rw [isReproductive_iff]
  intro a
  rw [reprod_left_iff_mask hopMaskSpec_leptonConservationOp_fast,
    reprod_right_iff_mask hopMaskSpec_leptonConservationOp_fast]
  cases a <;> decide

/-- `(Lepton, leptonConservationOp)` is a semihypergroup. -/
theorem leptonConservationOp_isSemihypergroup : IsSemihypergroup leptonConservationOp :=
  ⟨leptonConservationOp_isTotal, leptonConservationOp_isAssoc⟩

/-- `(Lepton, leptonConservationOp)` is a Marty hypergroup. -/
theorem leptonConservationOp_isMartyHypergroup : IsMartyHypergroup leptonConservationOp :=
  ⟨leptonConservationOp_isTotal, leptonConservationOp_isAssoc, leptonConservationOp_isReproductive⟩

/-- `(Lepton, leptonConservationOp)` is an abelian $H_v$-group. -/
theorem leptonConservationOp_isCommHvGroup : IsCommHvGroup leptonConservationOp :=
  ⟨leptonConservationOp_isMartyHypergroup.isHvGroup, leptonConservationOp_isComm⟩

/-- Bundled `Hypergroupoid` structure on `Lepton` equipped with `leptonConservationOp`. -/
@[instance_reducible] def conservationHypergroupoid : Hypergroupoid Lepton where
  hop := leptonConservationOp
  hop_nonempty := leptonConservationOp_isTotal

/-- Bundled `Semihypergroup` structure on `Lepton` equipped with `leptonConservationOp`. -/
@[instance_reducible] def conservationSemihypergroup : Semihypergroup Lepton where
  toHypergroupoid := conservationHypergroupoid
  hop_assoc := leptonConservationOp_isAssoc

/-- Bundled `MartyHypergroup` structure on `Lepton` equipped with `leptonConservationOp`. -/
@[instance_reducible] def conservationMartyHypergroup : MartyHypergroup Lepton where
  toSemihypergroup := conservationSemihypergroup
  hopLeft_univ a := (leptonConservationOp_isReproductive a).1
  hopRight_univ a := (leptonConservationOp_isReproductive a).2

/-- Bundled `CommHvGroup` structure on `Lepton` equipped with `leptonConservationOp`. -/
@[instance_reducible] def conservationCommHvGroup : CommHvGroup Lepton where
  toHvGroup := @Hyperop.instHvGroupOfMartyHypergroup Lepton conservationMartyHypergroup
  hop_comm := leptonConservationOp_isComm

end Papers.arxiv_1008_0772

end
