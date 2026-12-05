module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Radon partitions in convexity
   spaces", arXiv:1009.2384 (v1), https://arxiv.org/abs/1009.2384. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.AbstractConvexity.Radon

import Mathlib.Data.Finset.Card

/-!
# Definitions for Radon Partitions and Nerves (`arXiv:1009.2384v1`, Section 1)

Defines `nerve C P` on `Convex.ClosureSpace X`, upward closures (`hatFamily`, `hatFamilyOn`),
point families (`pointFamily`, `pointFamilyOn`), nerve properties `(N1)`–`(N5)` and
`IsNerveProper`, and `pullbackNerve`, following Section 1 and Proposition 6 (`eckhoff.tex:216-250`)
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1009_2384

open Set
open scoped Function

section Nerve

variable {X : Type*}

/-- The nerve of `P ⊆ X` in `C : Convex.ClosureSpace X`: families of subsets of `P` whose
`C`-hulls have nonempty common intersection. -/
def nerve (C : Convex.ClosureSpace X) (P : Set X) : Set (Set (Set X)) :=
  {F | (∀ S ∈ F, S ⊆ P) ∧ (⋂ S ∈ F, C.hull S).Nonempty}
theorem nerve_def (C : Convex.ClosureSpace X) (P : Set X) :
    nerve C P = {F | (∀ S ∈ F, S ⊆ P) ∧ (⋂ S ∈ F, C.hull S).Nonempty} := by rfl
@[simp]
theorem mem_nerve_iff (C : Convex.ClosureSpace X) (P : Set X) (F : Set (Set X)) :
    F ∈ nerve C P ↔ (∀ S ∈ F, S ⊆ P) ∧ (⋂ S ∈ F, C.hull S).Nonempty := by exact Iff.rfl

/-- No family in `nerve C P` contains `∅`. -/
theorem not_empty_mem_of_mem_nerve {C : Convex.ClosureSpace X} {P : Set X} {F : Set (Set X)}
    (hF : F ∈ nerve C P) : ∅ ∉ F := fun hmem ↦ by
  obtain ⟨_, hx⟩ := hF.2
  have hx0 := Set.mem_iInter₂.mp hx ∅ hmem
  rwa [C.hull_empty] at hx0

/-- Monotonicity of `nerve C` under subset inclusion. -/
@[mono, gcongr]
theorem nerve_mono (C : Convex.ClosureSpace X) {P Q : Set X} (hPQ : P ⊆ Q) :
    nerve C P ⊆ nerve C Q := fun _ hF ↦ ⟨fun S hS ↦ (hF.1 S hS).trans hPQ, hF.2⟩

/-- Subfamilies of a family in `nerve C P` belong to `nerve C P`. -/
theorem mem_nerve_of_subset {C : Convex.ClosureSpace X} {P : Set X} {F F' : Set (Set X)}
    (hF : F ∈ nerve C P) (hF' : F' ⊆ F) : F' ∈ nerve C P :=
  let ⟨x, hx⟩ := hF.2
  ⟨fun S hS ↦ hF.1 S (hF' hS), x, Set.mem_iInter₂.mpr fun S hS ↦ Set.mem_iInter₂.mp hx S (hF' hS)⟩

/-- On a nonempty space `X`, the empty family belongs to `nerve C P`. -/
theorem empty_mem_nerve [Nonempty X] (C : Convex.ClosureSpace X) (P : Set X) : ∅ ∈ nerve C P :=
  ⟨fun _ h ↦ False.elim h, ‹Nonempty X›.elim fun x ↦ ⟨x, by simp⟩⟩

end Nerve

section Families

variable {α : Type*}

/-- Upward closure `hatFamily F`: all subsets containing some member of `F`. -/
def hatFamily (F : Set (Set α)) : Set (Set α) := {S' | ∃ S ∈ F, S ⊆ S'}
theorem hatFamily_def (F : Set (Set α)) : hatFamily F = {S' | ∃ S ∈ F, S ⊆ S'} := by rfl
@[simp]
theorem mem_hatFamily_iff (F : Set (Set α)) (S' : Set α) :
    S' ∈ hatFamily F ↔ ∃ S ∈ F, S ⊆ S' := by exact Iff.rfl
theorem subset_hatFamily (F : Set (Set α)) : F ⊆ hatFamily F := fun S hS ↦ ⟨S, hS, Subset.rfl⟩
@[mono, gcongr]
theorem hatFamily_mono {F₁ F₂ : Set (Set α)} (h : F₁ ⊆ F₂) : hatFamily F₁ ⊆ hatFamily F₂ :=
  fun _ ⟨S, hS, hSS'⟩ ↦ ⟨S, h hS, hSS'⟩
@[simp]
theorem hatFamily_idem (F : Set (Set α)) : hatFamily (hatFamily F) = hatFamily F :=
  Subset.antisymm (fun _ ⟨_, ⟨S, hS, hSS'⟩, hS'S''⟩ ↦ ⟨S, hS, hSS'.trans hS'S''⟩)
    (subset_hatFamily (hatFamily F))
theorem not_empty_mem_hatFamily {F : Set (Set α)} (hF : ∅ ∉ F) : ∅ ∉ hatFamily F :=
  fun ⟨_, hS, hS0⟩ ↦ hF (Set.subset_empty_iff.mp hS0 ▸ hS)

/-- Relative upward closure within `P`: all `S' ⊆ P` containing some member of `F`. -/
def hatFamilyOn (P : Set α) (F : Set (Set α)) : Set (Set α) :=
  {S' | S' ⊆ P ∧ ∃ S ∈ F, S ⊆ S'}
theorem hatFamilyOn_def (P : Set α) (F : Set (Set α)) :
    hatFamilyOn P F = {S' | S' ⊆ P ∧ ∃ S ∈ F, S ⊆ S'} := by rfl
@[simp]
theorem mem_hatFamilyOn_iff (P : Set α) (F : Set (Set α)) (S' : Set α) :
    S' ∈ hatFamilyOn P F ↔ S' ⊆ P ∧ ∃ S ∈ F, S ⊆ S' := by exact Iff.rfl
@[simp]
theorem hatFamilyOn_univ (F : Set (Set α)) : hatFamilyOn Set.univ F = hatFamily F := by
  ext S'; simp
theorem subset_hatFamilyOn {P : Set α} {F : Set (Set α)} (hFP : ∀ S ∈ F, S ⊆ P) :
    F ⊆ hatFamilyOn P F := fun S hS ↦ ⟨hFP S hS, S, hS, Subset.rfl⟩
@[mono, gcongr]
theorem hatFamilyOn_mono (P : Set α) {F₁ F₂ : Set (Set α)} (h : F₁ ⊆ F₂) :
    hatFamilyOn P F₁ ⊆ hatFamilyOn P F₂ :=
  fun _ ⟨hS'P, S, hS, hSS'⟩ ↦ ⟨hS'P, S, h hS, hSS'⟩
@[simp]
theorem hatFamilyOn_idem (P : Set α) (F : Set (Set α)) :
    hatFamilyOn P (hatFamilyOn P F) = hatFamilyOn P F :=
  Subset.antisymm
    (fun _ ⟨hS''P, _, ⟨_, S, hS, hSS'⟩, hS'S''⟩ ↦ ⟨hS''P, S, hS, hSS'.trans hS'S''⟩)
    (subset_hatFamilyOn fun _ h ↦ h.1)
theorem not_empty_mem_hatFamilyOn (P : Set α) {F : Set (Set α)} (hF : ∅ ∉ F) :
    ∅ ∉ hatFamilyOn P F := fun ⟨_, _, hS, hS0⟩ ↦ hF (Set.subset_empty_iff.mp hS0 ▸ hS)

/-- The point family `F(p)` on `α`: all subsets containing `p`. -/
def pointFamily (p : α) : Set (Set α) := {S | p ∈ S}
theorem pointFamily_def (p : α) : pointFamily p = {S | p ∈ S} := by rfl
@[simp]
theorem mem_pointFamily_iff (p : α) (S : Set α) : S ∈ pointFamily p ↔ p ∈ S := by exact Iff.rfl
theorem pointFamily_injective : Function.Injective (pointFamily (α := α)) := fun p q hpq ↦ by
  have hmem : ({p} : Set α) ∈ pointFamily q := hpq ▸ (rfl : p ∈ ({p} : Set α))
  exact (Set.mem_singleton_iff.mp hmem).symm
@[simp]
theorem pointFamily_eq_iff {p q : α} : pointFamily p = pointFamily q ↔ p = q :=
  pointFamily_injective.eq_iff

/-- Relative point family `F(p)` within `P`: all `S ⊆ P` containing `p`. -/
def pointFamilyOn (P : Set α) (p : α) : Set (Set α) := {S | S ⊆ P ∧ p ∈ S}
theorem pointFamilyOn_def (P : Set α) (p : α) :
    pointFamilyOn P p = {S | S ⊆ P ∧ p ∈ S} := by rfl
@[simp]
theorem mem_pointFamilyOn_iff (P : Set α) (p : α) (S : Set α) :
    S ∈ pointFamilyOn P p ↔ S ⊆ P ∧ p ∈ S := by exact Iff.rfl
@[simp]
theorem pointFamilyOn_univ (p : α) : pointFamilyOn Set.univ p = pointFamily p := by
  ext S; simp
theorem pointFamilyOn_eq_iff {P : Set α} {p q : α} (hp : p ∈ P) :
    pointFamilyOn P p = pointFamilyOn P q ↔ p = q :=
  ⟨fun hpq ↦ by
    have hmem : ({p} : Set α) ∈ pointFamilyOn P q :=
      hpq ▸ ⟨Set.singleton_subset_iff.mpr hp, Set.mem_singleton p⟩
    exact (Set.mem_singleton_iff.mp hmem.2).symm, fun h ↦ h ▸ rfl⟩
theorem pointFamilyOn_injOn (P : Set α) : Set.InjOn (pointFamilyOn P) P :=
  fun _ hp _ _ hpq ↦ (pointFamilyOn_eq_iff hp).mp hpq

end Families

section NerveProperties

variable {α : Type*}

/-- Properness of a nerve `𝒩`: no family in `𝒩` contains `∅`. -/
def IsNerveProper (𝒩 : Set (Set (Set α))) : Prop := ∀ F ∈ 𝒩, ∅ ∉ F
theorem isNerveProper_def (𝒩 : Set (Set (Set α))) :
    IsNerveProper 𝒩 = ∀ F ∈ 𝒩, ∅ ∉ F := by rfl
theorem isNerveProper_iff {𝒩 : Set (Set (Set α))} :
    IsNerveProper 𝒩 ↔ ∀ F ∈ 𝒩, ∅ ∉ F := by exact Iff.rfl
theorem isNerveProper_nerve {X : Type*} (C : Convex.ClosureSpace X) (P : Set X) :
    IsNerveProper (nerve C P) := fun _ hF ↦ not_empty_mem_of_mem_nerve hF

/-- Nerve axiom `(N1)`: `𝒩` is closed under subfamilies. -/
def IsNerveDownset (𝒩 : Set (Set (Set α))) : Prop :=
  ∀ ⦃F F' : Set (Set α)⦄, F ∈ 𝒩 → F' ⊆ F → F' ∈ 𝒩
theorem isNerveDownset_def (𝒩 : Set (Set (Set α))) :
    IsNerveDownset 𝒩 = ∀ ⦃F F' : Set (Set α)⦄, F ∈ 𝒩 → F' ⊆ F → F' ∈ 𝒩 := by rfl
theorem isNerveDownset_iff {𝒩 : Set (Set (Set α))} :
    IsNerveDownset 𝒩 ↔ ∀ ⦃F F' : Set (Set α)⦄, F ∈ 𝒩 → F' ⊆ F → F' ∈ 𝒩 := by exact Iff.rfl
theorem IsNerveDownset.empty_mem {𝒩 : Set (Set (Set α))} (h : IsNerveDownset 𝒩)
    (hne : 𝒩.Nonempty) : ∅ ∈ 𝒩 := let ⟨F, hF⟩ := hne; h hF (Set.empty_subset F)
theorem isNerveDownset_nerve {X : Type*} (C : Convex.ClosureSpace X) (P : Set X) :
    IsNerveDownset (nerve C P) := fun _ _ hF hF' ↦ mem_nerve_of_subset hF hF'

/-- Relative nerve axiom `(N2)` on `P`: `𝒩` is closed under `hatFamilyOn P`. -/
def IsNerveUpwardClosedOn (P : Set α) (𝒩 : Set (Set (Set α))) : Prop :=
  ∀ ⦃F : Set (Set α)⦄, F ∈ 𝒩 → hatFamilyOn P F ∈ 𝒩
theorem isNerveUpwardClosedOn_def (P : Set α) (𝒩 : Set (Set (Set α))) :
    IsNerveUpwardClosedOn P 𝒩 = ∀ ⦃F : Set (Set α)⦄, F ∈ 𝒩 → hatFamilyOn P F ∈ 𝒩 := by rfl
theorem isNerveUpwardClosedOn_iff {P : Set α} {𝒩 : Set (Set (Set α))} :
    IsNerveUpwardClosedOn P 𝒩 ↔ ∀ ⦃F : Set (Set α)⦄, F ∈ 𝒩 → hatFamilyOn P F ∈ 𝒩 := by
  exact Iff.rfl

/-- Nerve axiom `(N2)` on `α`: `𝒩` is closed under `hatFamily`. -/
abbrev IsNerveUpwardClosed (𝒩 : Set (Set (Set α))) : Prop := IsNerveUpwardClosedOn Set.univ 𝒩
theorem isNerveUpwardClosed_def (𝒩 : Set (Set (Set α))) :
    IsNerveUpwardClosed 𝒩 = IsNerveUpwardClosedOn Set.univ 𝒩 := by rfl
theorem isNerveUpwardClosed_iff {𝒩 : Set (Set (Set α))} :
    IsNerveUpwardClosed 𝒩 ↔ ∀ ⦃F : Set (Set α)⦄, F ∈ 𝒩 → hatFamily F ∈ 𝒩 := by
  simp [IsNerveUpwardClosed, isNerveUpwardClosedOn_iff]
theorem isNerveUpwardClosedOn_nerve {X : Type*} (C : Convex.ClosureSpace X) (P : Set X) :
    IsNerveUpwardClosedOn P (nerve C P) := fun _ hF ↦
  ⟨fun _ hS' ↦ hS'.1, hF.2.elim fun x hx ↦ ⟨x, Set.mem_iInter₂.mpr fun _ ⟨_, S, hS, hSS'⟩ ↦
    C.hull_mono hSS' (Set.mem_iInter₂.mp hx S hS)⟩⟩

/-- Relative nerve axiom `(N3)` on `P`: every `p ∈ P` has `pointFamilyOn P p ∈ 𝒩`. -/
def IsNervePointOn (P : Set α) (𝒩 : Set (Set (Set α))) : Prop :=
  ∀ p ∈ P, pointFamilyOn P p ∈ 𝒩
theorem isNervePointOn_def (P : Set α) (𝒩 : Set (Set (Set α))) :
    IsNervePointOn P 𝒩 = ∀ p ∈ P, pointFamilyOn P p ∈ 𝒩 := by rfl
theorem isNervePointOn_iff {P : Set α} {𝒩 : Set (Set (Set α))} :
    IsNervePointOn P 𝒩 ↔ ∀ p ∈ P, pointFamilyOn P p ∈ 𝒩 := by exact Iff.rfl

/-- Nerve axiom `(N3)` on `α`: every `p : α` has `pointFamily p ∈ 𝒩`. -/
abbrev IsNervePoint (𝒩 : Set (Set (Set α))) : Prop := IsNervePointOn Set.univ 𝒩
theorem isNervePoint_def (𝒩 : Set (Set (Set α))) :
    IsNervePoint 𝒩 = IsNervePointOn Set.univ 𝒩 := by rfl
theorem isNervePoint_iff {𝒩 : Set (Set (Set α))} :
    IsNervePoint 𝒩 ↔ ∀ p : α, pointFamily p ∈ 𝒩 := by
  simp [IsNervePoint, isNervePointOn_iff]
theorem isNervePointOn_nerve {X : Type*} (C : Convex.ClosureSpace X) (P : Set X) :
    IsNervePointOn P (nerve C P) := fun p _ ↦
  ⟨fun _ hS ↦ hS.1, ⟨p, Set.mem_iInter₂.mpr fun S hS ↦ C.subset_hull S hS.2⟩⟩

/-- Disjoint-family property (RHS of `(N4)`): `𝒩` contains `k` pairwise disjoint sets. -/
def IsNerveDisjoint (𝒩 : Set (Set (Set α))) (k : ℕ) : Prop :=
  ∃ F ∈ 𝒩, F.encard = (k : ℕ∞) ∧ F.PairwiseDisjoint id
theorem isNerveDisjoint_def (𝒩 : Set (Set (Set α))) (k : ℕ) :
    IsNerveDisjoint 𝒩 k = ∃ F ∈ 𝒩, F.encard = (k : ℕ∞) ∧ F.PairwiseDisjoint id := by rfl
theorem isNerveDisjoint_iff {𝒩 : Set (Set (Set α))} {k : ℕ} :
    IsNerveDisjoint 𝒩 k ↔ ∃ F ∈ 𝒩, F.encard = (k : ℕ∞) ∧ F.PairwiseDisjoint id := by
  exact Iff.rfl
theorem isNerveDisjoint_finset_iff {𝒩 : Set (Set (Set α))} {k : ℕ} :
    IsNerveDisjoint 𝒩 k ↔ ∃ F : Finset (Set α),
      (F : Set (Set α)) ∈ 𝒩 ∧ F.card = k ∧ (F : Set (Set α)).PairwiseDisjoint id := by
  classical
  refine ⟨fun ⟨F, hF, hcard, hdisj⟩ ↦ let hfin := Set.finite_of_encard_eq_coe hcard
    ⟨hfin.toFinset, by simpa [hfin.coe_toFinset] using hF,
      Nat.cast_injective (hfin.encard_eq_coe_toFinset_card.symm.trans hcard),
      by simpa [hfin.coe_toFinset] using hdisj⟩,
    fun ⟨F, hF, hcard, hdisj⟩ ↦
      ⟨(F : Set (Set α)), hF, by simp [Set.encard_coe_eq_coe_finsetCard, hcard], hdisj⟩⟩

/-- Partition property (LHS of `(N4)`): `P` partitions into `k` parts whose range is in `𝒩`. -/
def IsNervePartition (P : Set α) (𝒩 : Set (Set (Set α))) (k : ℕ) : Prop :=
  ∃ parts : Fin k → Set α,
    Pairwise (Disjoint on parts) ∧ (⋃ i, parts i) = P ∧ Set.range parts ∈ 𝒩
theorem isNervePartition_def (P : Set α) (𝒩 : Set (Set (Set α))) (k : ℕ) :
    IsNervePartition P 𝒩 k = ∃ parts : Fin k → Set α,
      Pairwise (Disjoint on parts) ∧ (⋃ i, parts i) = P ∧ Set.range parts ∈ 𝒩 := by rfl
theorem isNervePartition_iff {P : Set α} {𝒩 : Set (Set (Set α))} {k : ℕ} :
    IsNervePartition P 𝒩 k ↔ ∃ parts : Fin k → Set α,
      Pairwise (Disjoint on parts) ∧ (⋃ i, parts i) = P ∧ Set.range parts ∈ 𝒩 := by
  exact Iff.rfl

/-- Equivalence between `IsNervePartition P 𝒩 k` and `IsNerveDisjoint 𝒩 k` for `1 ≤ k`. -/
theorem isNervePartition_iff_isNerveDisjoint {P : Set α} {𝒩 : Set (Set (Set α))}
    (hdown : IsNerveDownset 𝒩) (hup : IsNerveUpwardClosedOn P 𝒩) (hprop : IsNerveProper 𝒩)
    (hsub : ∀ F ∈ 𝒩, ∀ S ∈ F, S ⊆ P) {k : ℕ} (hk : 1 ≤ k) :
    IsNervePartition P 𝒩 k ↔ IsNerveDisjoint 𝒩 k := by
  classical
  constructor
  · rintro ⟨parts, hdisj, -, hrange⟩
    have hinj : Function.Injective parts := fun i j hij ↦ by_contra fun hne ↦ by
      have hd : Disjoint (parts i) (parts j) := hdisj hne
      rw [hij, disjoint_self, Set.bot_eq_empty] at hd
      exact hprop _ hrange (hd ▸ Set.mem_range_self j)
    refine ⟨Set.range parts, hrange, ?_, fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ hne ↦
      hi ▸ hj ▸ hdisj fun hij ↦ hne (hi ▸ hj ▸ hij ▸ rfl)⟩
    rw [← Set.image_univ, hinj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]
  · rintro ⟨F, hF, hcard, hdisj⟩
    have hfin := Set.finite_of_encard_eq_coe hcard
    have ht : hfin.toFinset.card = k :=
      Nat.cast_injective (hfin.encard_eq_coe_toFinset_card.symm.trans hcard)
    let e := (hfin.toFinset.equivFinOfCardEq ht).symm
    let p₀ : Fin k → Set α := fun i ↦ (e i : Set α)
    have hmem₀ : ∀ i, p₀ i ∈ F := fun i ↦ hfin.mem_toFinset.mp (e i).2
    have hsub₀ : ∀ i, p₀ i ⊆ P := fun i ↦ hsub F hF _ (hmem₀ i)
    have hdisj₀ : Pairwise (Disjoint on p₀) := fun i j hij ↦
      hdisj (hmem₀ i) (hmem₀ j) fun heq ↦ hij (e.injective (Subtype.ext heq))
    let i₀ : Fin k := ⟨0, hk⟩
    let parts : Fin k → Set α := fun i ↦ if i = i₀ then p₀ i ∪ (P \ ⋃ j, p₀ j) else p₀ i
    refine ⟨parts, fun i j hij ↦ ?_, ?_, hdown (hup hF) ?_⟩
    · dsimp only [Function.onFun, parts]; split_ifs with hi hj
      · exact (hij (hi.trans hj.symm)).elim
      · exact (hdisj₀ hij).union_left
          (disjoint_sdiff_self_left.mono_right (Set.subset_iUnion _ _))
      · exact (hdisj₀ hij).union_right
          (disjoint_sdiff_self_right.mono_left (Set.subset_iUnion _ _))
      · exact hdisj₀ hij
    · ext x; simp only [Set.mem_iUnion, parts]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hxP ↦ ?_⟩
      · split_ifs at hi
        · exact hi.elim (fun h ↦ hsub₀ i h) And.left
        · exact hsub₀ i hi
      · by_cases hmem : x ∈ ⋃ j, p₀ j
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
          exact ⟨i, by split_ifs <;> [exact Or.inl hi; exact hi]⟩
        · exact ⟨i₀, by simp only [↓reduceIte]; exact Or.inr ⟨hxP, hmem⟩⟩
    · rintro S ⟨i, rfl⟩; dsimp only [parts]; split_ifs
      · exact ⟨Set.union_subset (hsub₀ i) Set.sdiff_subset, p₀ i, hmem₀ i, Set.subset_union_left⟩
      · exact ⟨hsub₀ i, p₀ i, hmem₀ i, Subset.rfl⟩

/-- Specialization of `isNervePartition_iff_isNerveDisjoint` to `P = Set.univ`. -/
theorem isNervePartition_univ_iff_isNerveDisjoint {𝒩 : Set (Set (Set α))}
    (hdown : IsNerveDownset 𝒩) (hup : IsNerveUpwardClosed 𝒩) (hprop : IsNerveProper 𝒩)
    {k : ℕ} (hk : 1 ≤ k) : IsNervePartition Set.univ 𝒩 k ↔ IsNerveDisjoint 𝒩 k :=
  isNervePartition_iff_isNerveDisjoint hdown hup hprop (fun _ _ _ _ ↦ Set.subset_univ _) hk

/-- `C.HasRadonPartition k P` is equivalent to `IsNervePartition P (nerve C P) k`. -/
theorem hasRadonPartition_iff_isNervePartition {X : Type*} (C : Convex.ClosureSpace X)
    (k : ℕ) (P : Set X) : C.HasRadonPartition k P ↔ IsNervePartition P (nerve C P) k := by
  rw [C.hasRadonPartition_iff, isNervePartition_iff]
  refine exists_congr fun parts ↦ and_congr_right fun _ ↦ and_congr_right fun hunion ↦ ?_
  rw [mem_nerve_iff]
  exact ⟨fun h ↦ ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ hunion ▸ Set.subset_iUnion parts i,
    by simpa [Set.biInter_range] using h⟩, fun h ↦ by simpa [Set.biInter_range] using h.2⟩

/-- For `1 ≤ k`, `C.HasRadonPartition k P` is equivalent to `IsNerveDisjoint (nerve C P) k`. -/
theorem hasRadonPartition_iff_isNerveDisjoint {X : Type*} (C : Convex.ClosureSpace X)
    {k : ℕ} (hk : 1 ≤ k) (P : Set X) :
    C.HasRadonPartition k P ↔ IsNerveDisjoint (nerve C P) k :=
  (hasRadonPartition_iff_isNervePartition C k P).trans <|
    isNervePartition_iff_isNerveDisjoint (isNerveDownset_nerve C P)
      (isNerveUpwardClosedOn_nerve C P) (isNerveProper_nerve C P) (fun _ hF _ hS ↦ hF.1 _ hS) hk

/-- Nerve axiom `(N5)` for `(t, r)`: every `r`-element `𝔉 ⊆ 𝒩` partitions into `t` nonempty
parts `parts i` with `⋃ i, ⋂₀ parts i ∈ 𝒩`. -/
def IsNerveInterUnion (𝒩 : Set (Set (Set α))) (t r : ℕ) : Prop :=
  ∀ 𝔉 : Finset (Set (Set α)), 𝔉.card = r → (𝔉 : Set (Set (Set α))) ⊆ 𝒩 →
    ∃ parts : Fin t → Set (Set (Set α)), Pairwise (Disjoint on parts) ∧
      (⋃ i, parts i) = (𝔉 : Set (Set (Set α))) ∧ (∀ i, (parts i).Nonempty) ∧
        (⋃ i, ⋂₀ parts i) ∈ 𝒩
theorem isNerveInterUnion_def (𝒩 : Set (Set (Set α))) (t r : ℕ) :
    IsNerveInterUnion 𝒩 t r = ∀ 𝔉 : Finset (Set (Set α)), 𝔉.card = r →
      (𝔉 : Set (Set (Set α))) ⊆ 𝒩 → ∃ parts : Fin t → Set (Set (Set α)),
        Pairwise (Disjoint on parts) ∧ (⋃ i, parts i) = (𝔉 : Set (Set (Set α))) ∧
          (∀ i, (parts i).Nonempty) ∧ (⋃ i, ⋂₀ parts i) ∈ 𝒩 := by rfl
theorem isNerveInterUnion_iff {𝒩 : Set (Set (Set α))} {t r : ℕ} :
    IsNerveInterUnion 𝒩 t r ↔ ∀ 𝔉 : Finset (Set (Set α)), 𝔉.card = r →
      (𝔉 : Set (Set (Set α))) ⊆ 𝒩 → ∃ parts : Fin t → Set (Set (Set α)),
        Pairwise (Disjoint on parts) ∧ (⋃ i, parts i) = (𝔉 : Set (Set (Set α))) ∧
          (∀ i, (parts i).Nonempty) ∧ (⋃ i, ⋂₀ parts i) ∈ 𝒩 := by exact Iff.rfl

/-- Under `IsNerveProper 𝒩`, part nonemptiness in `IsNerveInterUnion` is automatic. -/
theorem isNerveInterUnion_iff_without_nonempty {𝒩 : Set (Set (Set α))}
    (hprop : IsNerveProper 𝒩) (t r : ℕ) :
    IsNerveInterUnion 𝒩 t r ↔
      ∀ 𝔉 : Finset (Set (Set α)), 𝔉.card = r → (𝔉 : Set (Set (Set α))) ⊆ 𝒩 →
        ∃ parts : Fin t → Set (Set (Set α)), Pairwise (Disjoint on parts) ∧
          (⋃ i, parts i) = (𝔉 : Set (Set (Set α))) ∧ (⋃ i, ⋂₀ parts i) ∈ 𝒩 := by
  refine ⟨fun h 𝔉 hc hs ↦ let ⟨p, hd, hu, _, hm⟩ := h 𝔉 hc hs; ⟨p, hd, hu, hm⟩,
    fun h 𝔉 hc hs ↦ ?_⟩
  obtain ⟨parts, hdisj, hunion, hmem⟩ := h 𝔉 hc hs
  refine ⟨parts, hdisj, hunion, fun i ↦ by_contra fun hne ↦ ?_, hmem⟩
  rw [Set.not_nonempty_iff_eq_empty] at hne
  exact hprop _ hmem (Set.mem_iUnion.mpr ⟨i, by rw [hne, Set.sInter_empty]; exact Set.mem_univ _⟩)

end NerveProperties

section Pullback

private lemma image_image_preimage {P X : Type*} (φ : P → X) {G : Set (Set X)}
    (hG : ∀ T ∈ G, T ⊆ Set.range φ) : Set.image (Set.image φ) (Set.preimage φ '' G) = G := by
  ext T
  refine ⟨fun ⟨_, ⟨T', hT', h1⟩, h2⟩ ↦ ?_,
    fun hT ↦ ⟨φ ⁻¹' T, ⟨T, hT, rfl⟩, Set.image_preimage_eq_iff.mpr (hG T hT)⟩⟩
  rw [← h2, ← h1, Set.image_preimage_eq_iff.mpr (hG T' hT')]
  exact hT'

/-- Pullback of a nerve `𝒩X` on `X` along a map `φ : P → X`. -/
def pullbackNerve {P X : Type*} (φ : P → X) (𝒩X : Set (Set (Set X))) : Set (Set (Set P)) :=
  {F | Set.image (Set.image φ) F ∈ 𝒩X}
theorem pullbackNerve_def {P X : Type*} (φ : P → X) (𝒩X : Set (Set (Set X))) :
    pullbackNerve φ 𝒩X = {F | Set.image (Set.image φ) F ∈ 𝒩X} := by rfl
@[simp]
theorem mem_pullbackNerve_iff {P X : Type*} (φ : P → X) (𝒩X : Set (Set (Set X)))
    (F : Set (Set P)) : F ∈ pullbackNerve φ 𝒩X ↔ Set.image (Set.image φ) F ∈ 𝒩X := by
  exact Iff.rfl

/-- Characterization of `pullbackNerve φ (nerve C (Set.range φ))`. -/
theorem pullbackNerve_nerve_eq {P X : Type*} (C : Convex.ClosureSpace X) (φ : P → X) :
    pullbackNerve φ (nerve C (Set.range φ)) =
      {F : Set (Set P) | (⋂ S ∈ F, C.hull (φ '' S)).Nonempty} := by
  ext F
  rw [mem_pullbackNerve_iff, mem_nerve_iff, Set.mem_ofPred_eq, Set.biInter_image]
  exact and_iff_right fun _ ⟨S, _, hEq⟩ ↦ hEq ▸ Set.image_subset_range φ S

/-- `nerve C (Set.range φ)` is the forward image of `pullbackNerve φ (nerve C (Set.range φ))`. -/
theorem nerve_range_eq_image_pullbackNerve {P X : Type*} (C : Convex.ClosureSpace X) (φ : P → X) :
    nerve C (Set.range φ) =
      Set.image (Set.image φ) '' pullbackNerve φ (nerve C (Set.range φ)) := by
  ext G
  refine ⟨fun hG ↦ ⟨Set.preimage φ '' G, ?_, image_image_preimage φ hG.1⟩,
    fun ⟨_, hF, h⟩ ↦ h ▸ hF⟩
  rwa [mem_pullbackNerve_iff, image_image_preimage φ hG.1]

/-- Along an embedding `φ : P ↪ X`, `pullbackNerve` cancels forward image. -/
theorem pullbackNerve_image_eq {P X : Type*} (φ : P ↪ X) (𝒩 : Set (Set (Set P))) :
    pullbackNerve φ (Set.image (Set.image φ) '' 𝒩) = 𝒩 := by
  ext F; simp [mem_pullbackNerve_iff,
    (Set.image_injective.mpr (Set.image_injective.mpr φ.injective)).mem_set_image]

/-- Along `φ : P ↪ X`, `nerve C (Set.range φ) = (Set.image (Set.image φ)) '' 𝒩` iff
`pullbackNerve φ (nerve C (Set.range φ)) = 𝒩`. -/
theorem nerve_range_eq_image_iff {P X : Type*} (C : Convex.ClosureSpace X) (φ : P ↪ X)
    (𝒩 : Set (Set (Set P))) :
    nerve C (Set.range φ) = Set.image (Set.image φ) '' 𝒩 ↔
      pullbackNerve φ (nerve C (Set.range φ)) = 𝒩 :=
  ⟨fun h ↦ by rw [h, pullbackNerve_image_eq],
    fun h ↦ by rw [← h]; exact nerve_range_eq_image_pullbackNerve C φ⟩

theorem isNerveProper_pullbackNerve {P X : Type*} (φ : P → X) {𝒩X : Set (Set (Set X))}
    (hprop : IsNerveProper 𝒩X) : IsNerveProper (pullbackNerve φ 𝒩X) :=
  fun _ hF h0 ↦ hprop _ hF ⟨∅, h0, Set.image_empty φ⟩
theorem isNerveDownset_pullbackNerve {P X : Type*} (φ : P → X) {𝒩X : Set (Set (Set X))}
    (hdown : IsNerveDownset 𝒩X) : IsNerveDownset (pullbackNerve φ 𝒩X) :=
  fun _ _ hF hF' ↦ hdown hF (Set.image_mono hF')
theorem isNerveUpwardClosed_pullbackNerve {P X : Type*} (φ : P → X) {𝒩X : Set (Set (Set X))}
    (hdown : IsNerveDownset 𝒩X) (hup : IsNerveUpwardClosedOn (Set.range φ) 𝒩X) :
    IsNerveUpwardClosed (pullbackNerve φ 𝒩X) := fun _ hF ↦
  hdown (hup hF) fun _ ⟨S', ⟨_, S, hS, hSS'⟩, hEq⟩ ↦
    hEq ▸ ⟨Set.image_subset_range φ S', φ '' S, ⟨S, hS, rfl⟩, Set.image_mono hSS'⟩
theorem isNervePoint_pullbackNerve {P X : Type*} (φ : P → X) {𝒩X : Set (Set (Set X))}
    (hdown : IsNerveDownset 𝒩X) (hpt : IsNervePointOn (Set.range φ) 𝒩X) :
    IsNervePoint (pullbackNerve φ 𝒩X) := fun p _ ↦
  hdown (hpt (φ p) (Set.mem_range_self p)) fun _ ⟨S, hS, hEq⟩ ↦
    hEq ▸ ⟨Set.image_subset_range φ S, Set.mem_image_of_mem φ hS.2⟩

/-- Equivalence of `IsNerveDisjoint` under pullback along an embedding `φ : P ↪ X`. -/
theorem isNerveDisjoint_pullbackNerve_iff {P X : Type*} (φ : P ↪ X) {𝒩X : Set (Set (Set X))}
    (hsub : ∀ G ∈ 𝒩X, ∀ T ∈ G, T ⊆ Set.range φ) (k : ℕ) :
    IsNerveDisjoint (pullbackNerve φ 𝒩X) k ↔ IsNerveDisjoint 𝒩X k := by
  have himg_inj : Function.Injective (Set.image φ) := Set.image_injective.mpr φ.injective
  refine ⟨fun ⟨F, hF, hcard, hdisj⟩ ↦ ⟨Set.image φ '' F, hF, himg_inj.encard_image F ▸ hcard,
    fun _ ⟨_, hS₁, h1⟩ _ ⟨_, hS₂, h2⟩ hne ↦ h1 ▸ h2 ▸
      (Set.disjoint_image_iff φ.injective).mpr (hdisj hS₁ hS₂ fun h ↦ hne (h1 ▸ h2 ▸ h ▸ rfl))⟩,
    fun ⟨G, hG, hcard, hdisj⟩ ↦ ⟨Set.preimage φ '' G, ?_, ?_, fun _ ⟨_, hT₁, h1⟩ _ ⟨_, hT₂, h2⟩
      hne ↦ h1 ▸ h2 ▸ (hdisj hT₁ hT₂ fun h ↦ hne (h1 ▸ h2 ▸ h ▸ rfl)).preimage φ⟩⟩
  · rwa [mem_pullbackNerve_iff, image_image_preimage φ (hsub G hG)]
  · exact (Set.InjOn.encard_image fun _ h₁ _ h₂ heq ↦ by
      rw [← Set.image_preimage_eq_iff.mpr (hsub G hG _ h₁),
        ← Set.image_preimage_eq_iff.mpr (hsub G hG _ h₂), heq]).trans hcard

/-- Equivalence between `HasRadonPartition` on `Set.range φ` and `IsNerveDisjoint` of the
pullback nerve along an embedding `φ : P ↪ X` (for `1 ≤ k`). -/
theorem hasRadonPartition_range_iff_isNerveDisjoint {P X : Type*} (C : Convex.ClosureSpace X)
    (φ : P ↪ X) {k : ℕ} (hk : 1 ≤ k) :
    C.HasRadonPartition k (Set.range φ) ↔
      IsNerveDisjoint (pullbackNerve φ (nerve C (Set.range φ))) k :=
  (hasRadonPartition_iff_isNerveDisjoint C hk _).trans
    ((isNerveDisjoint_pullbackNerve_iff φ (fun _ hG _ hT ↦
      ((mem_nerve_iff C _ _).mp hG).1 _ hT) k).symm)

end Pullback

end Papers.arxiv_1009_2384
