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

public import PaperLib.Algebra.Hyperstructure.NAryHyperop
public import PaperLib.Algebra.Hyperstructure.ClosedHvSubgroup

/-!
# General $n$-ary Hyperstructures and Algebraic Hyperstructures (`arXiv:1008.0772v1`)

This module formalizes the foundational definitions and structural equivalences of general $n$-ary
hyperstructures, heterogeneous binary hyperoperations, hypergroupoids, semihypergroups,
Marty hypergroups, $H_v$-groups, and $H_v$-subgroups presented in Sections 2 and 3 of
Dehghan Nezhad, Nadjafikhah, and Moosavi Nejad (`arXiv:1008.0772v1`), connecting them directly to
`PaperLib.Algebra.Hyperstructure.NAryHyperop` and
`PaperLib.Algebra.Hyperstructure.ClosedHvSubgroup`.

## Main declarations
- `Papers.arxiv_1008_0772.generalNAryHyperop_iff_nonempty_ne`: nonempty-subset characterization
  of general $n$-ary hyperoperations `f : H₁ × ... × Hₙ → P*(⋃ i, Hᵢ)`.
- `Papers.arxiv_1008_0772.nAryHopSet_nonempty_and_subset`: setwise extension of a general
  $n$-ary hyperoperation maps nonempty coordinate subsets to nonempty subsets of `⋃ i, Hᵢ`.
- `Papers.arxiv_1008_0772.homogeneousNAry_iff_generalNAry`,
  `Papers.arxiv_1008_0772.nAryHomogHopSet_eq_nAryHopSet`: identification of homogeneous $n$-ary
  hyperoperations of order `n` on `H` with general $n$-ary hyperoperations on `Hⁿ`.
- `Papers.arxiv_1008_0772.generalBinaryHop_setwise_laws`,
  `Papers.arxiv_1008_0772.generalBinaryHop_of_setwise`,
  `Papers.arxiv_1008_0772.binaryHyperop_specialization`: bidirectional correspondence between
  general binary hyperoperations `* : X × Y → P*(X ⊕ Y)` and setwise liftings `A ⊗ B`, plus
  specialization `X = Y = H` to homogeneous hyperoperations.
- `Papers.arxiv_1008_0772.hypergroupoid_setwise_laws`,
  `Papers.arxiv_1008_0772.semihypergroup_iff_iUnion_assoc`,
  `Papers.arxiv_1008_0772.semihypergroup_iUnion_assoc`: setwise lifting, indexed-union
  associativity, and `Semihypergroup` identity.
- `Papers.arxiv_1008_0772.hvGroup_iff_weakAssoc_reprod`,
  `Papers.arxiv_1008_0772.martyHypergroup_to_hvGroup`,
  `Papers.arxiv_1008_0772.martyHypergroupToHvGroupClass`: weak associativity and two-sided
  reproduction characterizations of $H_v$-groups and bridge from `MartyHypergroup`.
- `Papers.arxiv_1008_0772.hvSubgroup_iff_closed`,
  `Papers.arxiv_1008_0772.hvSubgroup_carrier_iff`: equivalence between the nonempty-subset
  condition `a ⊕ b ∈ P*(K)` and closure under the ambient $H_v$-group hyperoperation.

## Source correspondence
- `arXiv:1008.0772v1`, Section 2, Definition 2.1, Remark 2.2, Remark 2.3.
- `arXiv:1008.0772v1`, Section 3, Definition 3.1, Definition 3.2.

## Formalization Notes
None in Sections 2–3.
-/

@[expose] public section

namespace Papers.arxiv_1008_0772

open Hyperop

/-! ### Section 1: General $n$-ary Hyperstructures (Section 2) -/

/-- Characterization of a general $n$-ary hyperoperation `f : H₁ × ... × Hₙ → P*(⋃ i, Hᵢ)`
in terms of subset inclusion in `⋃ i, Hᵢ` and nonemptiness (`f x ≠ ∅`). -/
theorem generalNAryHyperop_iff_nonempty_ne {U : Type*} {n : ℕ} (H : Fin n → Set U)
    (f : (∀ i : Fin n, H i) → Set U) :
    IsGeneralNAryHyperop H f ↔ ∀ x : ∀ i : Fin n, H i, f x ⊆ (⋃ i : Fin n, H i) ∧ f x ≠ ∅ := by
  simp only [isGeneralNAryHyperop_iff, Set.nonempty_iff_ne_empty, and_comm]

/-- For a general $n$-ary hyperoperation `f` on `H : Fin n → Set U`, the setwise image
`nAryHopSet f A` of nonempty subsets `A i ⊆ H i` is nonempty and contained in `⋃ i, Hᵢ`. -/
theorem nAryHopSet_nonempty_and_subset {U : Type*} {n : ℕ} {H : Fin n → Set U}
    {f : (∀ i : Fin n, H i) → Set U} (hf : IsGeneralNAryHyperop H f) {A : Fin n → Set U}
    (hA_sub : ∀ i : Fin n, A i ⊆ H i) (hA_ne : ∀ i : Fin n, (A i).Nonempty) :
    (nAryHopSet f A).Nonempty ∧ nAryHopSet f A ⊆ ⋃ i : Fin n, H i :=
  ⟨hf.nAryHopSet_nonempty hA_sub hA_ne, hf.nAryHopSet_subset A⟩

/-- Viewing a homogeneous $n$-ary hyperoperation `f : (Fin n → H) → Set H` as a general $n$-ary
hyperoperation on the constant family `fun _ : Fin n ↦ (Set.univ : Set H)` identifies totality
`IsTotalNAry f` with `IsGeneralNAryHyperop`. -/
theorem homogeneousNAry_iff_generalNAry {H : Type*} {n : ℕ} [NeZero n]
    (f : (Fin n → H) → Set H) :
    IsTotalNAry f ↔
      IsGeneralNAryHyperop (fun _ : Fin n ↦ (Set.univ : Set H))
        (fun x ↦ f (fun i ↦ (x i).1)) :=
  isTotalNAry_iff_isGeneralNAryHyperop f

/-- Setwise evaluation of a homogeneous $n$-ary hyperoperation agrees with `nAryHopSet` on the
constant family `fun _ : Fin n ↦ (Set.univ : Set H)`. -/
theorem nAryHomogHopSet_eq_nAryHopSet {H : Type*} {n : ℕ} (f : (Fin n → H) → Set H)
    (A : Fin n → Set H) :
    nAryHomogHopSet f A =
      nAryHopSet (S := fun _ : Fin n ↦ (Set.univ : Set H))
        (fun x ↦ f (fun i ↦ (x i).1)) A :=
  Hyperop.nAryHomogHopSet_eq_nAryHopSet f A

/-- General binary hyperoperation `* : X × Y → P*(X ⊕ Y)`: its setwise extension
`A ⊗ B = heteroHopSet op A B` maps nonempty subsets `A ⊆ X`, `B ⊆ Y` to nonempty subsets of
`X ⊕ Y`, satisfies `A * y = A ⊗ {y}` and `x * B = {x} ⊗ B`, and recovers `{x} ⊗ {y} = x * y`. -/
theorem generalBinaryHop_setwise_laws {X Y : Type*} (op : X → Y → Set (X ⊕ Y))
    (htot : ∀ x y, (op x y).Nonempty) (A : Set X) (B : Set Y) (x : X) (y : Y) :
    (heteroHopSet op {x} {y} = op x y) ∧
    (heteroHopRight op A y = heteroHopSet op A {y}) ∧
    (heteroHopLeft op x B = heteroHopSet op {x} B) ∧
    (A.Nonempty → B.Nonempty → (heteroHopSet op A B).Nonempty) := by
  refine ⟨heteroHopSet_singleton_singleton op x y,
    (heteroHopSet_singleton_right op A y).symm,
    (heteroHopSet_singleton_left op x B).symm, ?_⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨z, hz⟩ := htot a b
  exact ⟨z, mem_heteroHopSet_iff.mpr ⟨a, ha, b, hb, hz⟩⟩

/-- Converse construction of Remark 2.2: a binary set operation `mul : Set X → Set Y → Set (X ⊕ Y)`
generated by singletons (`mul A B = ⋃ a ∈ A, ⋃ b ∈ B, mul {a} {b}`) and preserving nonemptiness
on singletons induces a total heterogeneous binary hyperoperation `x * y = mul {x} {y}` whose
setwise lifting recovers `mul A B`. -/
theorem generalBinaryHop_of_setwise {X Y : Type*} (mul : Set X → Set Y → Set (X ⊕ Y))
    (hun : ∀ A : Set X, ∀ B : Set Y, mul A B = ⋃ a ∈ A, ⋃ b ∈ B, mul {a} {b})
    (hne : ∀ x : X, ∀ y : Y, (mul {x} {y}).Nonempty) (A : Set X) (B : Set Y) :
    (∀ x y, (mul {x} {y}).Nonempty) ∧
    heteroHopSet (fun x y ↦ mul {x} {y}) A B = mul A B := by
  refine ⟨hne, ?_⟩
  rw [hun A B, heteroHopSet_def]

/-- Specialization of a general binary hyperoperation to `X = Y = Z = H` recovers the
homogeneous setwise, left, and right hyperoperation liftings. -/
theorem binaryHyperop_specialization {H : Type*} (hop : H → H → Set H) (A B : Set H) (x y : H) :
    heteroHopSet hop A B = hopSet hop A B ∧
    heteroHopLeft hop x B = hopLeft hop x B ∧
    heteroHopRight hop A y = hopRight hop A y :=
  ⟨heteroHopSet_eq_hopSet hop A B, rfl, rfl⟩

/-! ### Section 2: Hypergroupoids, Semihypergroups, $H_v$-Groups, and $H_v$-Subgroups (Section 3) -/

/-- Setwise and element-subset lifting identities in any canonical `Hypergroupoid H`. -/
theorem hypergroupoid_setwise_laws (H : Type*) [Hypergroupoid H] (A B : Set H) (x y : H) :
    (hopLeft Hypergroupoid.hop x B = hopSet Hypergroupoid.hop {x} B) ∧
    (hopRight Hypergroupoid.hop A y = hopSet Hypergroupoid.hop A {y}) ∧
    (A.Nonempty → B.Nonempty → (hopSet Hypergroupoid.hop A B).Nonempty) := by
  refine ⟨(hopSet_singleton_left Hypergroupoid.hop x B).symm,
    (hopSet_singleton_right Hypergroupoid.hop A y).symm, ?_⟩
  intro hA hB
  exact (Hypergroupoid.isTotal H).hopSet_nonempty hA hB

/-- Indexed-union characterization of semihypergroups: a total binary hyperoperation `hop` is a
semihypergroup iff `(⋃ u ∈ hop x y, hop u z) = (⋃ v ∈ hop y z, hop x v)` for all `x, y, z`. -/
theorem semihypergroup_iff_iUnion_assoc {H : Type*} (hop : H → H → Set H) :
    IsSemihypergroup hop ↔
      (∀ x y : H, (hop x y).Nonempty) ∧
      (∀ x y z : H, (⋃ u ∈ hop x y, hop u z) = ⋃ v ∈ hop y z, hop x v) := by
  simp only [isSemihypergroup_iff, isTotal_iff, isAssoc_iff, hopRight_def, hopLeft_def]

/-- Indexed-union associativity identity in any canonical `Semihypergroup H`. -/
theorem semihypergroup_iUnion_assoc (H : Type*) [Semihypergroup H] (x y z : H) :
    (⋃ u ∈ Hypergroupoid.hop x y, Hypergroupoid.hop u z) =
      ⋃ v ∈ Hypergroupoid.hop y z, Hypergroupoid.hop x v := by
  simpa only [hopRight_def, hopLeft_def] using Semihypergroup.hop_assoc x y z

/-- Characterization of $H_v$-groups via totality, weak associativity
`(x ⊗ (y ⊗ z)) ∩ ((x ⊗ y) ⊗ z) ≠ ∅`, and two-sided reproduction `x ⊗ H = H ⊗ x = H`. -/
theorem hvGroup_iff_weakAssoc_reprod {H : Type*} (hop : H → H → Set H) :
    IsHvGroup hop ↔
      (∀ x y : H, (hop x y).Nonempty) ∧
      (∀ x y z : H, (hopLeft hop x (hop y z) ∩ hopRight hop (hop x y) z).Nonempty) ∧
      (∀ x : H, hopLeft hop x Set.univ = Set.univ ∧ hopRight hop Set.univ x = Set.univ) := by
  simp only [isHvGroup_iff, isTotal_iff, isWeakAssoc_iff, isReproductive_iff]

/-- Every Marty hypergroup is an $H_v$-group (predicate and bundled typeclass forms). -/
theorem martyHypergroup_to_hvGroup {H : Type*} (hop : H → H → Set H)
    (h : IsMartyHypergroup hop) : IsHvGroup hop :=
  h.isHvGroup

/-- Every canonical `MartyHypergroup H` yields a canonical `HvGroup H`. -/
@[instance_reducible] def martyHypergroupToHvGroupClass (H : Type*) [MartyHypergroup H] :
    HvGroup H :=
  inferInstance

/-- Equivalence between the nonempty-hyperproduct condition `a ⊕ b ∈ P*(K)` and closure under `⊕`:
in an $H_v$-group `(L, hop)`, a nonempty subset `K ⊆ L` satisfies
`∀ a ∈ K, ∀ b ∈ K, (hop a b).Nonempty ∧ hop a b ⊆ K` iff `IsHvSubgroup hop K`
(`∀ a ∈ K, ∀ b ∈ K, hop a b ⊆ K`). -/
theorem hvSubgroup_iff_closed {L : Type*} {hop : L → L → Set L} (hL : IsHvGroup hop)
    {K : Set L} (hK : K.Nonempty) :
    (∀ a ∈ K, ∀ b ∈ K, (hop a b).Nonempty ∧ hop a b ⊆ K) ↔ IsHvSubgroup hop K := by
  rw [isHvSubgroup_iff_nonempty_subset hL.1]
  exact ⟨fun h ↦ ⟨hK, h⟩, fun h ↦ h.2⟩

/-- Bundled `HvSubgroup L` characterization: a subset `K : Set L` of a `Hypergroupoid L` is the
carrier of an `HvSubgroup L` iff `K.Nonempty ∧ ∀ a ∈ K, ∀ b ∈ K, Hypergroupoid.hop a b ⊆ K`. -/
theorem hvSubgroup_carrier_iff (L : Type*) [Hypergroupoid L] (K : Set L) :
    (∃ S : HvSubgroup L, (S : Set L) = K) ↔
      K.Nonempty ∧ ∀ a ∈ K, ∀ b ∈ K, Hypergroupoid.hop a b ⊆ K := by
  constructor
  · rintro ⟨S, rfl⟩
    exact S.isHvSubgroup
  · intro hK
    exact ⟨HvSubgroup.ofIsHvSubgroup K hK, rfl⟩

end Papers.arxiv_1008_0772

end
