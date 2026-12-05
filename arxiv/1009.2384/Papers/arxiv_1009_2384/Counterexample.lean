module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Radon partitions in convexity
   spaces", arXiv:1009.2384 (v1), https://arxiv.org/abs/1009.2384. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1009_2384.Nerves

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Counterexample to Eckhoff's Conjecture (`arXiv:1009.2384v1`, Section 2)

Formalizes Theorem 2 (`eckhoff.tex:137-140, 304-390`) of Boris Bukh, *Radon partitions in convexity
spaces*: for every `k ≥ 3`, setting `n := 3 * (k - 1) + 1`, the families `familyA`, `familyB`,
`familyC` generate a proper nerve `counterNerve k` on `Fin n` satisfying `(N1)`–`(N3)`, containing
no `k` pairwise disjoint nonempty subsets (`not_isNerveDisjoint_counterNerve`), and satisfying
`IsNerveInterUnion (counterNerve k) 2 4` (with the repaired single-`hatA` subcase at
`eckhoff.tex:368-370`). Via `nerveToSpace`, this yields a convexity space `(X, C)` with
`C.radonNumber 2 = 4` and `((3 * (k - 1) + 2 : ℕ) : ℕ∞) ≤ C.radonNumber k`
(`counterexample_eckhoff_conjecture`), all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1009_2384

open Set
open scoped Function

section CounterFamilies

variable {P : Type*}

/-- Type-`A` generating family `A[x] = {{x}} ∪ binom(P, 4)` (`eckhoff.tex:309`). -/
def familyA (x : P) : Set (Set P) := {{x}} ∪ {S : Set P | S.encard = 4}

/-- Definitional unfolding of `familyA`. -/
theorem familyA_def (x : P) : familyA x = {{x}} ∪ {S : Set P | S.encard = 4} := by rfl

/-- Membership characterization for `familyA`. -/
@[simp] theorem mem_familyA_iff (x : P) (S : Set P) :
    S ∈ familyA x ↔ S = {x} ∨ S.encard = 4 := by exact Iff.rfl

/-- Type-`B` generating family `B[xy:zw]` (`eckhoff.tex:310`). -/
def familyB (x y z w : P) : Set (Set P) :=
  {{x, y}, {z, w}} ∪ {S : Set P | S.encard = 3 ∧ (S ∩ {x, y, z, w}).Nonempty} ∪
    {S : Set P | S.encard = 4}

/-- Definitional unfolding of `familyB`. -/
theorem familyB_def (x y z w : P) : familyB x y z w = {{x, y}, {z, w}} ∪
    {S : Set P | S.encard = 3 ∧ (S ∩ {x, y, z, w}).Nonempty} ∪
    {S : Set P | S.encard = 4} := by rfl

/-- Membership characterization for `familyB`. -/
@[simp] theorem mem_familyB_iff (x y z w : P) (S : Set P) : S ∈ familyB x y z w ↔
    S = {x, y} ∨ S = {z, w} ∨ (S.encard = 3 ∧ (S ∩ {x, y, z, w}).Nonempty) ∨ S.encard = 4 := by
  simp only [familyB_def, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, or_assoc]

/-- Type-`C` generating family `C[xy] = {{x, y}} ∪ binom(P, 3)` (`eckhoff.tex:311`). -/
def familyC (x y : P) : Set (Set P) := {{x, y}} ∪ {S : Set P | S.encard = 3}

/-- Definitional unfolding of `familyC`. -/
theorem familyC_def (x y : P) : familyC x y = {{x, y}} ∪ {S : Set P | S.encard = 3} := by rfl

/-- Membership characterization for `familyC`. -/
@[simp] theorem mem_familyC_iff (x y : P) (S : Set P) :
    S ∈ familyC x y ↔ S = {x, y} ∨ S.encard = 3 := by exact Iff.rfl

/-- Upward-closure membership characterization for `hatFamily (familyA x)`. -/
theorem mem_hatFamily_familyA_iff (x : P) (S : Set P) :
    S ∈ hatFamily (familyA x) ↔ x ∈ S ∨ 4 ≤ S.encard := by
  rw [mem_hatFamily_iff]; exact ⟨fun ⟨_, hT, h⟩ ↦ ((mem_familyA_iff x _).mp hT).elim
    (fun e ↦ Or.inl (h (e ▸ rfl))) fun h4 ↦ Or.inr (h4 ▸ Set.encard_le_encard h),
    fun h ↦ h.elim (fun hx ↦ ⟨{x}, (mem_familyA_iff ..).mpr (Or.inl rfl), by simpa⟩) fun h4 ↦
      let ⟨T, h, hT4⟩ := Set.exists_subset_encard_eq h4
      ⟨T, (mem_familyA_iff ..).mpr (Or.inr hT4), h⟩⟩

/-- Upward-closure membership characterization for `hatFamily (familyC x y)`. -/
theorem mem_hatFamily_familyC_iff (x y : P) (S : Set P) :
    S ∈ hatFamily (familyC x y) ↔ ({x, y} : Set P) ⊆ S ∨ 3 ≤ S.encard := by
  rw [mem_hatFamily_iff]; exact ⟨fun ⟨_, hT, h⟩ ↦ ((mem_familyC_iff x y _).mp hT).elim
    (fun e ↦ Or.inl (e ▸ h)) fun h3 ↦ Or.inr (h3 ▸ Set.encard_le_encard h),
    fun h ↦ h.elim (fun hxy ↦ ⟨{x, y}, (mem_familyC_iff ..).mpr (Or.inl rfl), hxy⟩) fun h3 ↦
      let ⟨T, h, hT3⟩ := Set.exists_subset_encard_eq h3
      ⟨T, (mem_familyC_iff ..).mpr (Or.inr hT3), h⟩⟩

private lemma exists_subset_encard_three_mem {p : P} {S : Set P} (hp : p ∈ S)
    (h3 : 3 ≤ S.encard) : ∃ T ⊆ S, p ∈ T ∧ T.encard = 3 := by
  rw [← Set.encard_sdiff_singleton_add_one hp, show (3 : ℕ∞) = 2 + 1 by rfl] at h3
  obtain ⟨T', hT', h2'⟩ := Set.exists_subset_encard_eq
    ((WithTop.add_le_add_iff_right (by decide : (1 : ℕ∞) ≠ ⊤)).mp h3)
  exact ⟨insert p T', Set.insert_subset hp (hT'.trans Set.sdiff_subset), Set.mem_insert _ _,
    by rw [Set.encard_insert_of_notMem fun h ↦ (hT' h).2 rfl, h2']; rfl⟩

/-- Upward-closure membership characterization for `hatFamily (familyB x y z w)`. -/
theorem mem_hatFamily_familyB_iff (x y z w : P) (S : Set P) :
    S ∈ hatFamily (familyB x y z w) ↔ ({x, y} : Set P) ⊆ S ∨ ({z, w} : Set P) ⊆ S ∨
      (3 ≤ S.encard ∧ (S ∩ {x, y, z, w}).Nonempty) ∨ 4 ≤ S.encard := by
  rw [mem_hatFamily_iff]; refine ⟨fun ⟨_, hT, hTS⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases (mem_familyB_iff x y z w _).mp hT with rfl | rfl | ⟨h3, hne⟩ | h4
    exacts [Or.inl hTS, Or.inr (Or.inl hTS), Or.inr (Or.inr (Or.inl
      ⟨h3 ▸ Set.encard_le_encard hTS, hne.mono (Set.inter_subset_inter_left _ hTS)⟩)),
      Or.inr (Or.inr (Or.inr (h4 ▸ Set.encard_le_encard hTS)))]
  · rcases h with hxy | hzw | ⟨h3, p, hpS, hpQ⟩ | h4
    exacts [⟨{x, y}, (mem_familyB_iff ..).mpr (Or.inl rfl), hxy⟩,
      ⟨{z, w}, (mem_familyB_iff ..).mpr (Or.inr (Or.inl rfl)), hzw⟩,
      let ⟨T, hTS, hpT, hT3⟩ := exists_subset_encard_three_mem hpS h3
      ⟨T, (mem_familyB_iff ..).mpr (Or.inr (Or.inr (Or.inl ⟨hT3, p, hpT, hpQ⟩))), hTS⟩,
      let ⟨T, hTS, hT4⟩ := Set.exists_subset_encard_eq h4
      ⟨T, (mem_familyB_iff ..).mpr (Or.inr (Or.inr (Or.inr hT4))), hTS⟩]

end CounterFamilies

-- ## Counterexample nerve

/-- The maximal families `𝒩₀` of the counterexample nerve on `Fin (3 * (k - 1) + 1)`
(`eckhoff.tex:314-318`). -/
def counterNerve₀ (k : ℕ) : Set (Set (Set (Fin (3 * (k - 1) + 1)))) :=
  {F | (∃ x, F = hatFamily (familyA x)) ∨
    (∃ x y z w, x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      F = hatFamily (familyB x y z w)) ∨ (∃ x y, x ≠ y ∧ F = hatFamily (familyC x y))}

/-- Definitional unfolding of `counterNerve₀`. -/
theorem counterNerve₀_def (k : ℕ) : counterNerve₀ k = {F | (∃ x, F = hatFamily (familyA x)) ∨
    (∃ x y z w, x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
      F = hatFamily (familyB x y z w)) ∨ (∃ x y, x ≠ y ∧ F = hatFamily (familyC x y))} := by rfl

/-- Membership characterization for `counterNerve₀`. -/
@[simp] theorem mem_counterNerve₀_iff (k : ℕ) (F : Set (Set (Fin (3 * (k - 1) + 1)))) :
    F ∈ counterNerve₀ k ↔ (∃ x, F = hatFamily (familyA x)) ∨
      (∃ x y z w, x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w ∧
        F = hatFamily (familyB x y z w)) ∨ (∃ x y, x ≠ y ∧ F = hatFamily (familyC x y)) :=
  Iff.rfl

/-- The counterexample nerve `𝒩` on `Fin (3 * (k - 1) + 1)`: all subfamilies of maximal
families in `counterNerve₀ k` (`eckhoff.tex:316-318`). -/
def counterNerve (k : ℕ) : Set (Set (Set (Fin (3 * (k - 1) + 1)))) :=
  {F | ∃ F₀ ∈ counterNerve₀ k, F ⊆ F₀}

/-- Definitional unfolding of `counterNerve`. -/
theorem counterNerve_def (k : ℕ) :
    counterNerve k = {F | ∃ F₀ ∈ counterNerve₀ k, F ⊆ F₀} := by rfl

/-- Membership characterization for `counterNerve`. -/
@[simp] theorem mem_counterNerve_iff (k : ℕ) (F : Set (Set (Fin (3 * (k - 1) + 1)))) :
    F ∈ counterNerve k ↔ ∃ F₀ ∈ counterNerve₀ k, F ⊆ F₀ := Iff.rfl

/-- `(N1)` for `counterNerve k`: closed under taking subfamilies. -/
theorem isNerveDownset_counterNerve (k : ℕ) : IsNerveDownset (counterNerve k) :=
  isNerveDownset_iff.mpr fun _ _ ⟨F₀, hF₀, hsub⟩ hF' ↦ ⟨F₀, hF₀, hF'.trans hsub⟩

/-- `(N2)` for `counterNerve k`: closed under upward closure `hatFamily`. -/
theorem isNerveUpwardClosed_counterNerve (k : ℕ) : IsNerveUpwardClosed (counterNerve k) :=
  isNerveUpwardClosed_iff.mpr fun _ ⟨F₀, hF₀, hsub⟩ ↦ ⟨F₀, hF₀, by
    rcases (mem_counterNerve₀_iff k F₀).mp hF₀ with
      ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      simpa [hatFamily_idem] using hatFamily_mono hsub⟩

/-- `(N3)` for `counterNerve k`: every point family lies in `hatFamily (familyA p)`. -/
theorem isNervePoint_counterNerve (k : ℕ) : IsNervePoint (counterNerve k) :=
  isNervePoint_iff.mpr fun p ↦ ⟨hatFamily (familyA p),
    (mem_counterNerve₀_iff k _).mpr (Or.inl ⟨p, rfl⟩),
    fun S hS ↦ (mem_hatFamily_familyA_iff p S).mpr (Or.inl ((mem_pointFamily_iff p S).mp hS))⟩

private lemma not_empty_mem_counterNerve₀ (k : ℕ) {F₀ : Set (Set (Fin (3 * (k - 1) + 1)))}
    (hF₀ : F₀ ∈ counterNerve₀ k) : ∅ ∉ F₀ := by
  rcases (mem_counterNerve₀_iff k F₀).mp hF₀ with
    ⟨x, rfl⟩ | ⟨x, y, z, w, _, _, _, _, _, _, rfl⟩ | ⟨x, y, _, rfl⟩
  exacts [by rw [mem_hatFamily_familyA_iff]; simp,
    by rw [mem_hatFamily_familyB_iff]; simp [-Set.subset_empty_iff, Set.insert_subset_iff],
    by rw [mem_hatFamily_familyC_iff]; simp [-Set.subset_empty_iff, Set.insert_subset_iff]]

/-- Properness of `counterNerve k`: no family in `counterNerve k` contains `∅`. -/
theorem isNerveProper_counterNerve (k : ℕ) : IsNerveProper (counterNerve k) :=
  isNerveProper_iff.mpr fun _ ⟨_, hF₀, hsub⟩ h0 ↦ not_empty_mem_counterNerve₀ k hF₀ (hsub h0)

-- ## Disjoint obstruction

/-- No family in `counterNerve k` contains `k` pairwise disjoint nonempty subsets when `3 ≤ k`
(`eckhoff.tex:322-324`). -/
theorem not_isNerveDisjoint_counterNerve {k : ℕ} (hk : 3 ≤ k) :
    ¬ IsNerveDisjoint (counterNerve k) k := by
  classical
  rw [isNerveDisjoint_finset_iff]; rintro ⟨F, ⟨F₀, hF₀, hsub⟩, hcard, hdisj⟩
  let card (S : Set (Fin (3 * (k - 1) + 1))) : ℕ := (Set.toFinite S).toFinset.card
  have le_card : ∀ {m : ℕ} {S}, (m : ℕ∞) ≤ S.encard → m ≤ card S := fun h ↦
    Nat.cast_le.mp (h.trans_eq (Set.toFinite _).encard_eq_coe_toFinset_card)
  have pair2 : ∀ {a b S}, a ≠ b → ({a, b} : Set _) ⊆ S → 2 ≤ card S ∧ a ∈ S ∧ b ∈ S :=
    fun hab h ↦ ⟨le_card (m := 2) (by simpa [Set.encard_pair hab] using Set.encard_le_encard h),
      h (Set.mem_insert _ _), h (Set.mem_insert_of_mem _ rfl)⟩
  have htotal : ∑ S ∈ F, card S ≤ 3 * (k - 1) + 1 := by
    rw [← Finset.card_biUnion fun _ h₁ _ h₂ hne ↦ by
      change Disjoint _ _; rw [← Finset.disjoint_coe, Set.Finite.coe_toFinset,
        Set.Finite.coe_toFinset]; exact hdisj h₁ h₂ hne]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have sum_ind : ∀ p : Fin (3 * (k - 1) + 1), ∑ S ∈ F, (if p ∈ S then 1 else 0) ≤ 1 := fun p ↦
    Finset.card_filter (fun S ↦ p ∈ S) F ▸ Finset.card_le_one.mpr fun S₁ h₁ S₂ h₂ ↦ by_contra
      fun hne ↦ Set.disjoint_left.mp (hdisj (Finset.mem_filter.mp h₁).1
        (Finset.mem_filter.mp h₂).1 hne) (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  have finish : ∀ m (b : Set (Fin (3 * (k - 1) + 1)) → ℕ), (∀ S ∈ F, m ≤ card S + b S) →
      ∑ S ∈ F, b S + 3 * (k - 1) + 1 < k * m → False := fun m b hS ↦ by
    have : k * m ≤ ∑ S ∈ F, card S + ∑ S ∈ F, b S := by
      simpa [hcard, Finset.sum_add_distrib] using Finset.sum_le_sum hS
    omega
  rcases (mem_counterNerve₀_iff k F₀).mp hF₀ with
    ⟨x, rfl⟩ | ⟨x, y, z, w, hxy, _, _, _, _, hzw, rfl⟩ | ⟨x, y, hxy, rfl⟩
  · refine finish 4 (fun S ↦ 3 * if x ∈ S then 1 else 0) (fun S hS ↦ by
      rcases (mem_hatFamily_familyA_iff x S).mp (hsub hS) with hx | h4
      · have := le_card (m := 1) (Set.one_le_encard_iff_nonempty.mpr ⟨x, hx⟩); simp [hx]; omega
      · have := le_card (m := 4) h4; omega) (by have := sum_ind x; rw [← Finset.mul_sum]; omega)
  · let ind (S : Set (Fin (3 * (k - 1) + 1))) := (if x ∈ S then 1 else 0) +
      (if y ∈ S then 1 else 0) + (if z ∈ S then 1 else 0) + (if w ∈ S then 1 else 0)
    refine finish 4 ind (fun S hS ↦ ?_) <| by
      have := sum_ind x; have := sum_ind y; have := sum_ind z; have := sum_ind w
      simp only [ind, Finset.sum_add_distrib]; omega
    rcases (mem_hatFamily_familyB_iff x y z w S).mp (hsub hS) with
      hxyS | hzwS | ⟨h3, _, hpS, hpQ⟩ | h4
    · obtain ⟨_, hx, hy⟩ := pair2 hxy hxyS; simp only [ind, hx, hy, ↓reduceIte]; omega
    · obtain ⟨_, hz, hw⟩ := pair2 hzw hzwS; simp only [ind, hz, hw, ↓reduceIte]; omega
    · have := le_card (m := 3) h3
      rcases hpQ with rfl | rfl | rfl | rfl <;> simp only [ind, hpS, ↓reduceIte] <;> omega
    · have := le_card (m := 4) h4; omega
  · refine finish 3 (fun S ↦ if x ∈ S then 1 else 0) (fun S hS ↦
      ((mem_hatFamily_familyC_iff x y S).mp (hsub hS)).elim
        (fun hxyS ↦ by obtain ⟨_, hx, _⟩ := pair2 hxy hxyS; simp [hx]; omega)
        fun h3 ↦ by have := le_card (m := 3) h3; omega) (by have := sum_ind x; omega)

section EdgePairStructure

variable {P : Type*}

/-- The 2-element edge set `e(F) = F ∩ binom(P, 2)` associated with a family `F`
(`eckhoff.tex:335`). -/
def edgePair (F : Set (Set P)) : Set (Set P) := {S ∈ F | S.encard = 2}

/-- Definitional unfolding of `edgePair`. -/
theorem edgePair_def (F : Set (Set P)) : edgePair F = {S ∈ F | S.encard = 2} := by rfl

/-- Membership characterization for `edgePair`. -/
@[simp] theorem mem_edgePair_iff (F : Set (Set P)) (S : Set P) :
    S ∈ edgePair F ↔ S ∈ F ∧ S.encard = 2 := by exact Iff.rfl

/-- `edgePair` distributes over binary intersections (`eckhoff.tex:343`). -/
theorem edgePair_inter (F₁ F₂ : Set (Set P)) :
    edgePair (F₁ ∩ F₂) = edgePair F₁ ∩ edgePair F₂ := by
  ext S; simp only [mem_edgePair_iff, Set.mem_inter_iff]; tauto

/-- Characterization of `edgePair (hatFamily (familyA x))` (`eckhoff.tex:339`). -/
theorem mem_edgePair_hatA_iff (x : P) (S : Set P) :
    S ∈ edgePair (hatFamily (familyA x)) ↔ S.encard = 2 ∧ x ∈ S := by
  rw [mem_edgePair_iff, mem_hatFamily_familyA_iff]
  exact ⟨fun ⟨hx4, h2⟩ ↦ ⟨h2, hx4.resolve_right fun h4 ↦ absurd (h2 ▸ h4) (by decide)⟩,
    fun ⟨h2, hx⟩ ↦ ⟨Or.inl hx, h2⟩⟩

private lemma eq_pair_of_subset_encard_two {x y : P} (hxy : x ≠ y) {S : Set P}
    (hsub : ({x, y} : Set P) ⊆ S) (h2 : S.encard = 2) : S = {x, y} :=
  ((Set.finite_of_encard_eq_coe h2).eq_of_subset_of_encard_le' hsub
    (by rw [h2, Set.encard_pair hxy])).symm

private lemma pair_eq_of_mem_mem_ne {α : Type*} {a b x y : α} (hx : x ∈ ({a, b} : Set α))
    (hy : y ∈ ({a, b} : Set α)) (hxy : x ≠ y) : ({a, b} : Set α) = {x, y} := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact absurd rfl hxy | rfl | exact Set.pair_comm _ _

private lemma three_distinct_not_mem_pair {α : Type*} {x₀ x₁ x₂ a b : α} (h01 : x₀ ≠ x₁)
    (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) (h0 : x₀ ∈ ({a, b} : Set α)) (h1 : x₁ ∈ ({a, b} : Set α))
    (h2 : x₂ ∈ ({a, b} : Set α)) : False := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    contradiction

private lemma disjoint_pair_of_ne {α : Type*} {a b c d : α} (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : Disjoint ({a, b} : Set α) {c, d} := Set.disjoint_left.mpr
  fun _ h₁ h₂ ↦ by rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> contradiction

/-- Characterization of `edgePair (hatFamily (familyC x y))` (`eckhoff.tex:341`). -/
theorem edgePair_hatC {x y : P} (hxy : x ≠ y) :
    edgePair (hatFamily (familyC x y)) = {{x, y}} := by
  ext S; rw [mem_edgePair_iff, mem_hatFamily_familyC_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h, h2⟩ ↦ h.elim (eq_pair_of_subset_encard_two hxy · h2)
    fun h3 ↦ absurd (h2 ▸ h3) (by decide),
    fun h ↦ by subst h; exact ⟨Or.inl Subset.rfl, Set.encard_pair hxy⟩⟩

/-- Characterization of `edgePair (hatFamily (familyB x y z w))` (`eckhoff.tex:340`). -/
theorem edgePair_hatB {x y z w : P} (hxy : x ≠ y) (hzw : z ≠ w) :
    edgePair (hatFamily (familyB x y z w)) = {{x, y}, {z, w}} := by
  ext S; rw [mem_edgePair_iff, mem_hatFamily_familyB_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨h, h2⟩ ↦ ?_, fun h ↦ h.elim
    (fun h ↦ by subst h; exact ⟨Or.inl Subset.rfl, Set.encard_pair hxy⟩)
    (fun h ↦ by subst h; exact ⟨Or.inr (Or.inl Subset.rfl), Set.encard_pair hzw⟩)⟩
  rcases h with hxyS | hzwS | ⟨h3, _⟩ | h4
  exacts [Or.inl (eq_pair_of_subset_encard_two hxy hxyS h2),
    Or.inr (eq_pair_of_subset_encard_two hzw hzwS h2),
    absurd (h2 ▸ h3) (by decide), absurd (h2 ▸ h4) (by decide)]

private lemma mem_hatB_iff_edgePair {x y z w : P} (hxy : x ≠ y) (hzw : z ≠ w) (S : Set P) :
    S ∈ hatFamily (familyB x y z w) ↔
      (∃ E ∈ edgePair (hatFamily (familyB x y z w)), E ⊆ S) ∨
        (3 ≤ S.encard ∧ (S ∩ ⋃₀ edgePair (hatFamily (familyB x y z w))).Nonempty) ∨
        4 ≤ S.encard := by
  rw [mem_hatFamily_familyB_iff, edgePair_hatB hxy hzw,
    show ⋃₀ ({{x, y}, {z, w}} : Set (Set P)) = {x, y, z, w} by ext a; simp; tauto]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    or_assoc]

private lemma encard_cases (S : Set P) :
    S = ∅ ∨ S.encard = 1 ∨ S.encard = 2 ∨ S.encard = 3 ∨ 4 ≤ S.encard := by
  rcases h : S.encard with _ | m
  · exact Or.inr (Or.inr (Or.inr (Or.inr le_top)))
  · rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | rfl | rfl | h4
    exacts [Or.inl (Set.encard_eq_zero.mp h), Or.inr (Or.inl rfl),
      Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
      Or.inr (Or.inr (Or.inr (Or.inr (Nat.cast_le.mpr h4))))]

private lemma pair_subset_singleton_absurd {u v p : P} (huv : u ≠ v)
    (hsub : ({u, v} : Set P) ⊆ {p}) : False :=
  huv ((hsub (Set.mem_insert u _)).trans
    (Set.mem_singleton_iff.mp (hsub (Set.mem_insert_of_mem _ rfl))).symm)

private lemma singleton_mem_counterNerve₀_iff {k : ℕ} {F₀ : Set (Set (Fin (3 * (k - 1) + 1)))}
    (hF₀ : F₀ ∈ counterNerve₀ k) {p : Fin (3 * (k - 1) + 1)} (hp : ({p} : Set _) ∈ F₀) :
    F₀ = hatFamily (familyA p) := by
  rcases (mem_counterNerve₀_iff k F₀).mp hF₀ with
    ⟨x, rfl⟩ | ⟨x, y, z, w, hxy, _, _, _, _, hzw, rfl⟩ | ⟨x, y, hxy, rfl⟩ <;>
    simp only [mem_hatFamily_familyA_iff, mem_hatFamily_familyB_iff, mem_hatFamily_familyC_iff,
      Set.encard_singleton, Set.mem_singleton_iff] at hp
  · rw [hp.resolve_right (by decide)]
  · rcases hp with h | h | ⟨h, _⟩ | h <;> first | exact absurd h (by decide) |
      exact (pair_subset_singleton_absurd hxy h).elim |
      exact (pair_subset_singleton_absurd hzw h).elim
  · exact hp.elim (fun h ↦ (pair_subset_singleton_absurd hxy h).elim) (absurd · (by decide))

private lemma hatB_not_hatA {x y z w : P} (hxy : x ≠ y) (hzw : z ≠ w) :
    ¬ ∃ a, hatFamily (familyB x y z w) = hatFamily (familyA a) := fun ⟨a, ha⟩ ↦ by
  rcases (mem_hatFamily_familyB_iff x y z w {a}).mp
      (ha ▸ (mem_hatFamily_familyA_iff a {a}).mpr (Or.inl rfl)) with h | h | ⟨h, _⟩ | h <;>
    first | exact pair_subset_singleton_absurd hxy h | exact pair_subset_singleton_absurd hzw h |
      exact absurd (Set.encard_singleton a ▸ h) (by decide)

private lemma not_hatA_edgePair_ne {k : ℕ} {F₁ F₂ : Set (Set (Fin (3 * (k - 1) + 1)))}
    (hF₁ : F₁ ∈ counterNerve₀ k) (hF₂ : F₂ ∈ counterNerve₀ k)
    (hn₁ : ¬ ∃ x, F₁ = hatFamily (familyA x)) (hn₂ : ¬ ∃ x, F₂ = hatFamily (familyA x))
    (hne : F₁ ≠ F₂) : edgePair F₁ ≠ edgePair F₂ := by
  have hatBC : ∀ {x₁ y₁ z₁ w₁ x₂ y₂ : Fin (3 * (k - 1) + 1)}, x₁ ≠ y₁ → x₁ ≠ z₁ → x₁ ≠ w₁ →
      z₁ ≠ w₁ → x₂ ≠ y₂ → edgePair (hatFamily (familyB x₁ y₁ z₁ w₁)) ≠
        edgePair (hatFamily (familyC x₂ y₂)) := fun hxy₁ hxz₁ hxw₁ hzw₁ hxy₂ heq ↦ by
    rw [edgePair_hatB hxy₁ hzw₁, edgePair_hatC hxy₂] at heq
    have h1 : ({_, _} : Set _) = {_, _} := (Set.mem_singleton_iff.mp (heq ▸ Set.mem_insert _ _))
      |>.trans (Set.mem_singleton_iff.mp (heq ▸ Set.mem_insert_of_mem _ rfl)).symm
    rcases (h1 ▸ Set.mem_insert _ _ : _ ∈ ({_, _} : Set _)) with rfl | rfl <;> contradiction
  intro heq
  rcases (mem_counterNerve₀_iff k F₁).mp hF₁ with
    ⟨_, rfl⟩ | ⟨x₁, y₁, z₁, w₁, hxy₁, hxz₁, hxw₁, _, _, hzw₁, rfl⟩ | ⟨x₁, y₁, hxy₁, rfl⟩ <;>
  try exact absurd ⟨_, rfl⟩ hn₁
  all_goals rcases (mem_counterNerve₀_iff k F₂).mp hF₂ with
    ⟨_, rfl⟩ | ⟨x₂, y₂, z₂, w₂, hxy₂, hxz₂, hxw₂, _, _, hzw₂, rfl⟩ | ⟨x₂, y₂, hxy₂, rfl⟩ <;>
  first | exact absurd ⟨_, rfl⟩ hn₂ | exact hatBC hxy₁ hxz₁ hxw₁ hzw₁ hxy₂ heq |
    exact hatBC hxy₂ hxz₂ hxw₂ hzw₂ hxy₁ heq.symm |
    exact hne (by ext S; rw [mem_hatB_iff_edgePair hxy₁ hzw₁,
      mem_hatB_iff_edgePair hxy₂ hzw₂, heq]) |
    (rw [edgePair_hatC hxy₁, edgePair_hatC hxy₂, Set.singleton_eq_singleton_iff] at heq
     exact hne (by ext S; simp only [mem_hatFamily_familyC_iff, heq]))

private lemma edgePair_inter_subsingleton {k : ℕ} {F₁ F₂ : Set (Set (Fin (3 * (k - 1) + 1)))}
    (hF₁ : F₁ ∈ counterNerve₀ k) (hF₂ : F₂ ∈ counterNerve₀ k) (hne : F₁ ≠ F₂) :
    (edgePair F₁ ∩ edgePair F₂).Subsingleton := by
  have subC : ∀ {A B : Set (Set (Fin (3 * (k - 1) + 1)))}, (∃ e, edgePair A = {e}) →
      (edgePair A ∩ edgePair B).Subsingleton := fun ⟨e, he⟩ _ ⟨h₁, _⟩ _ ⟨h₂, _⟩ ↦
    (Set.mem_singleton_iff.mp (he ▸ h₁)).trans (Set.mem_singleton_iff.mp (he ▸ h₂)).symm
  have subAB : ∀ {x a b c d : Fin (3 * (k - 1) + 1)}, a ≠ b → a ≠ c → a ≠ d → b ≠ c →
      b ≠ d → c ≠ d → (edgePair (hatFamily (familyA x)) ∩
        edgePair (hatFamily (familyB a b c d))).Subsingleton :=
    fun {x _ _ _ _} hab hac had hbc hbd hcd _ ⟨h₁A, h₁B⟩ _ ⟨h₂A, h₂B⟩ ↦ by
    have memA : ∀ {E}, E ∈ edgePair (hatFamily (familyA x)) → x ∈ E :=
      fun h ↦ ((mem_edgePair_hatA_iff x _).mp h).2
    have hdisj := disjoint_pair_of_ne hac had hbc hbd
    rw [edgePair_hatB hab hcd] at h₁B h₂B; rcases h₁B with rfl | rfl <;> rcases h₂B with rfl | rfl
    exacts [rfl, absurd (memA h₂A) (Set.disjoint_left.mp hdisj (memA h₁A)),
      absurd (memA h₁A) (Set.disjoint_left.mp hdisj (memA h₂A)), rfl]
  rcases (mem_counterNerve₀_iff k F₁).mp hF₁ with ⟨x₁, rfl⟩ |
    ⟨x₁, y₁, z₁, w₁, hxy₁, hxz₁, hxw₁, hyz₁, hyw₁, hzw₁, rfl⟩ | ⟨x₁, y₁, hxy₁, rfl⟩ <;>
  rcases (mem_counterNerve₀_iff k F₂).mp hF₂ with ⟨x₂, rfl⟩ |
    ⟨x₂, y₂, z₂, w₂, hxy₂, hxz₂, hxw₂, hyz₂, hyw₂, hzw₂, rfl⟩ | ⟨x₂, y₂, hxy₂, rfl⟩ <;>
  first | exact subC ⟨{x₁, y₁}, edgePair_hatC hxy₁⟩ |
    (rw [Set.inter_comm]; exact subC ⟨{x₂, y₂}, edgePair_hatC hxy₂⟩) |
    exact subAB hxy₂ hxz₂ hxw₂ hyz₂ hyw₂ hzw₂ |
    (rw [Set.inter_comm]; exact subAB hxy₁ hxz₁ hxw₁ hyz₁ hyw₁ hzw₁) |
    (have eqE : ∀ E ∈ edgePair (hatFamily (familyA x₁)) ∩ edgePair (hatFamily (familyA x₂)),
          E = {x₁, x₂} := fun E ⟨h₁, h₂⟩ ↦ eq_pair_of_subset_encard_two
        (fun h : x₁ = x₂ ↦ hne (h ▸ rfl)) (fun _ ha ↦ ha.elim
          (· ▸ ((mem_edgePair_hatA_iff x₁ E).mp h₁).2)
          (· ▸ ((mem_edgePair_hatA_iff x₂ E).mp h₂).2)) ((mem_edgePair_hatA_iff x₁ E).mp h₁).1
     exact fun E₁ h₁ E₂ h₂ ↦ (eqE E₁ h₁).trans (eqE E₂ h₂).symm) |
    (intro E₁ ⟨hE₁₁, hE₁₂⟩ E₂ ⟨hE₂₁, hE₂₂⟩; by_contra hEne
     have heq := not_hatA_edgePair_ne hF₁ hF₂
       (hatB_not_hatA hxy₁ hzw₁) (hatB_not_hatA hxy₂ hzw₂) hne
     rw [edgePair_hatB hxy₁ hzw₁] at hE₁₁ hE₂₁ heq; rw [edgePair_hatB hxy₂ hzw₂] at hE₁₂ hE₂₂ heq
     exact heq ((pair_eq_of_mem_mem_ne hE₁₁ hE₂₁ hEne).trans
       (pair_eq_of_mem_mem_ne hE₁₂ hE₂₂ hEne).symm))

private lemma inter_subset_of_encard_two {k : ℕ} {F₁ F₂ : Set (Set (Fin (3 * (k - 1) + 1)))}
    (hF₁ : F₁ ∈ counterNerve₀ k) (hF₂ : F₂ ∈ counterNerve₀ k) (hne : F₁ ≠ F₂)
    {S : Set (Fin (3 * (k - 1) + 1))} (hS₁ : S ∈ F₁) (hS₂ : S ∈ F₂) :
    S ∈ edgePair F₁ ∩ edgePair F₂ ∨ 3 ≤ S.encard := by
  rcases encard_cases S with rfl | h1 | h2 | h3 | h4
  · exact absurd hS₁ (not_empty_mem_counterNerve₀ k hF₁)
  · obtain ⟨p, rfl⟩ := Set.encard_eq_one.mp h1
    exact absurd ((singleton_mem_counterNerve₀_iff hF₁ hS₁).trans
      (singleton_mem_counterNerve₀_iff hF₂ hS₂).symm) hne
  exacts [Or.inl ⟨⟨hS₁, h2⟩, ⟨hS₂, h2⟩⟩, Or.inr h3.ge, Or.inr (le_trans (by decide) h4)]

private lemma inter_subset_hatC_of_mem_edgePair {k : ℕ}
    {F₁ F₂ : Set (Set (Fin (3 * (k - 1) + 1)))} (hF₁ : F₁ ∈ counterNerve₀ k)
    (hF₂ : F₂ ∈ counterNerve₀ k) (hne : F₁ ≠ F₂) {u v : Fin (3 * (k - 1) + 1)}
    (hE : ({u, v} : Set _) ∈ edgePair F₁ ∩ edgePair F₂) : F₁ ∩ F₂ ⊆ hatFamily (familyC u v) :=
  fun _ ⟨h₁, h₂⟩ ↦ (mem_hatFamily_familyC_iff u v _).mpr <|
    (inter_subset_of_encard_two hF₁ hF₂ hne h₁ h₂).imp
      (fun h ↦ (edgePair_inter_subsingleton hF₁ hF₂ hne h hE).symm.subset) id

end EdgePairStructure

-- ## Nerve (2, 4)-intersection-union property

private lemma fin4_nodup_pairs {a b c d : Fin 4} (h : ([a, b, c, d] : List (Fin 4)).Nodup) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h; tauto

private lemma fin4_univ_eq {i₀ i₁ i₂ i₃ : Fin 4} (hnd : ([i₀, i₁, i₂, i₃] : List (Fin 4)).Nodup) :
    ({i₀, i₁, i₂, i₃} : Set (Fin 4)) = Set.univ := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  revert i₀ i₁ i₂ i₃ x hnd; decide

private lemma four_set_inter_nonempty_of_pair_or_singleton {α : Type*} (E : Fin 4 → Set α)
    (hshape : ∀ i, (∃ e, E i = {e}) ∨ (∃ e₁ e₂, e₁ ≠ e₂ ∧ E i = {e₁, e₂}))
    (hdist : Pairwise fun i j ↦ E i ≠ E j) (hmeet : ∀ i j, i ≠ j → (E i ∩ E j).Nonempty) :
    (E 0 ∩ E 1 ∩ E 2 ∩ E 3).Nonempty := by
  if hs : ∃ i e, E i = {e} then
    let ⟨i, e, hi⟩ := hs
    have h : ∀ j : Fin 4, e ∈ E j := fun j ↦ (eq_or_ne j i).elim (· ▸ hi ▸ rfl)
      fun h ↦ let ⟨_, ha₁, ha₂⟩ := hmeet i j h.symm; Set.mem_singleton_iff.mp (hi ▸ ha₁) ▸ ha₂
    exact ⟨e, ⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩
  else
  have hpair : ∀ i, ∃ a b, a ≠ b ∧ E i = {a, b} :=
    fun i ↦ (hshape i).resolve_left fun ⟨e, he⟩ ↦ hs ⟨i, e, he⟩
  obtain ⟨u, v, _, hE₀⟩ := hpair 0; have hE₀' := hE₀.trans (Set.pair_comm _ _)
  have go : ∀ (w w' : α) (i j k : Fin 4), ([0, i, j, k] : List (Fin 4)).Nodup →
      E 0 = {w, w'} → w ∈ E i → w ∈ E j → (E 0 ∩ E 1 ∩ E 2 ∩ E 3).Nonempty := by
    intro w w' i j k hnd h0 hwi hwj
    have hwk : w ∈ E k := by_contra fun hwk ↦ by
      obtain ⟨hi0, hj0, hk0, hij, hik, hjk⟩ := fin4_nodup_pairs hnd
      have other : ∀ m, m ≠ 0 → w ∈ E m → ∃ y, y ≠ w' ∧ E m = {w, y} := fun m hm0 hwm ↦
        let ⟨a, b, _, hEm⟩ := hpair m
        let ⟨y, hEm'⟩ : ∃ y, E m = {w, y} := (hEm ▸ hwm).elim (⟨b, · ▸ hEm⟩)
          fun h ↦ ⟨a, by rw [hEm, Set.mem_singleton_iff.mp h, Set.pair_comm]⟩
        ⟨y, fun h ↦ hdist hm0.symm (by rw [hEm', h0, h]), hEm'⟩
      have meet_ne : ∀ m z, E m = {w, z} → (E m ∩ E k).Nonempty → z ∈ E k :=
        fun _ _ hEm ⟨_, hpm, hpk⟩ ↦ (hEm ▸ hpm).elim (fun h ↦ absurd (h ▸ hpk) hwk)
          (Set.mem_singleton_iff.mp · ▸ hpk)
      obtain ⟨yᵢ, hyᵢw', hEi'⟩ := other i hi0.symm hwi
      obtain ⟨yⱼ, hyⱼw', hEj'⟩ := other j hj0.symm hwj; obtain ⟨_, _, _, hEk⟩ := hpair k
      exact three_distinct_not_mem_pair hyᵢw'.symm hyⱼw'.symm
        (fun h ↦ hdist hij (by rw [hEi', hEj', h])) (hEk ▸ meet_ne 0 w' h0 (hmeet 0 k hk0))
        (hEk ▸ meet_ne i yᵢ hEi' (hmeet i k hik)) (hEk ▸ meet_ne j yⱼ hEj' (hmeet j k hjk))
    have hw : ∀ m : Fin 4, w ∈ E m := fun m ↦ by rcases fin4_univ_eq hnd ▸ Set.mem_univ m with
      rfl | rfl | rfl | rfl <;> first | exact h0 ▸ Set.mem_insert _ _ | assumption
    exact ⟨w, ⟨⟨hw 0, hw 1⟩, hw 2⟩, hw 3⟩
  have hmem0 : ∀ m : Fin 4, m ≠ 0 → u ∈ E m ∨ v ∈ E m := fun m hm ↦
    let ⟨_, hp₀, hpm⟩ := hmeet 0 m hm.symm
    (hE₀ ▸ hp₀).elim (fun h ↦ Or.inl (h ▸ hpm)) fun h ↦ Or.inr (Set.mem_singleton_iff.mp h ▸ hpm)
  rcases hmem0 1 (by decide) with hu₁ | hv₁ <;> rcases hmem0 2 (by decide) with hu₂ | hv₂
  exacts [go u v 1 2 3 (by decide) hE₀ hu₁ hu₂, (hmem0 3 (by decide)).elim
      (go u v 1 3 2 (by decide) hE₀ hu₁) (go v u 2 3 1 (by decide) hE₀' hv₂),
    (hmem0 3 (by decide)).elim (go u v 2 3 1 (by decide) hE₀ hu₂)
      (go v u 1 3 2 (by decide) hE₀' hv₁), go v u 1 2 3 (by decide) hE₀' hv₁ hv₂]

private lemma three_hatB_or_hatC_inter_nonempty {k : ℕ} {x : Fin (3 * (k - 1) + 1)}
    {G₁ G₂ G₃ : Set (Set (Fin (3 * (k - 1) + 1)))} (hG₁ : G₁ ∈ counterNerve₀ k)
    (hG₂ : G₂ ∈ counterNerve₀ k) (hG₃ : G₃ ∈ counterNerve₀ k)
    (hn₁ : ¬ ∃ a, G₁ = hatFamily (familyA a)) (hn₂ : ¬ ∃ a, G₂ = hatFamily (familyA a))
    (hn₃ : ¬ ∃ a, G₃ = hatFamily (familyA a)) (hm12 : (edgePair G₁ ∩ edgePair G₂).Nonempty)
    (hm13 : (edgePair G₁ ∩ edgePair G₃).Nonempty) (hm23 : (edgePair G₂ ∩ edgePair G₃).Nonempty)
    (hm01 : (edgePair (hatFamily (familyA x)) ∩ edgePair G₁).Nonempty)
    (hm02 : (edgePair (hatFamily (familyA x)) ∩ edgePair G₂).Nonempty)
    (hm03 : (edgePair (hatFamily (familyA x)) ∩ edgePair G₃).Nonempty) :
    (edgePair G₁ ∩ edgePair G₂ ∩ edgePair G₃).Nonempty := by
  have getEdges : ∀ {G}, G ∈ counterNerve₀ k → (¬ ∃ a, G = hatFamily (familyA a)) →
      (edgePair (hatFamily (familyA x)) ∩ edgePair G).Nonempty →
      (∃ e, edgePair G = {e}) ∨ ∃ a b, edgePair G = {a, b} ∧ x ∈ a ∧ x ∉ b := by
    rintro G hG hn ⟨E, hEA, hEG⟩; rcases (mem_counterNerve₀_iff k G).mp hG with
      ⟨_, rfl⟩ | ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ | ⟨a, b, hab, rfl⟩
    · exact absurd ⟨_, rfl⟩ hn
    · have hxE := ((mem_edgePair_hatA_iff x E).mp hEA).2
      have hdisj := disjoint_pair_of_ne hac had hbc hbd; rw [edgePair_hatB hab hcd] at hEG ⊢
      exact hEG.elim (fun h ↦ Or.inr ⟨{a, b}, {c, d}, rfl, h ▸ hxE,
        Set.disjoint_left.mp hdisj (h ▸ hxE)⟩) fun h ↦ Or.inr ⟨{c, d}, {a, b},
        Set.pair_comm _ _, Set.mem_singleton_iff.mp h ▸ hxE,
        Set.disjoint_right.mp hdisj (Set.mem_singleton_iff.mp h ▸ hxE)⟩
    · exact Or.inl ⟨{a, b}, edgePair_hatC hab⟩
  have sing : ∀ {A B C : Set (Set (Fin (3 * (k - 1) + 1)))} {e}, A = {e} → (A ∩ B).Nonempty →
      (A ∩ C).Nonempty → e ∈ B ∧ e ∈ C := fun h ⟨_, ha₁, ha₂⟩ ⟨_, hb₁, hb₃⟩ ↦
    ⟨Set.mem_singleton_iff.mp (h ▸ ha₁) ▸ ha₂, Set.mem_singleton_iff.mp (h ▸ hb₁) ▸ hb₃⟩
  rcases getEdges hG₁ hn₁ hm01 with ⟨e, he⟩ | ⟨a₁, b₁, hE₁, hxa₁, hxb₁⟩
  · obtain ⟨h₂, h₃⟩ := sing he hm12 hm13; exact ⟨e, ⟨he ▸ rfl, h₂⟩, h₃⟩
  rcases getEdges hG₂ hn₂ hm02 with ⟨e, he⟩ | ⟨a₂, b₂, hE₂, hxa₂, hxb₂⟩
  · obtain ⟨h₁, h₃⟩ := sing he (Set.inter_comm _ _ ▸ hm12) hm23; exact ⟨e, ⟨h₁, he ▸ rfl⟩, h₃⟩
  rcases getEdges hG₃ hn₃ hm03 with ⟨e, he⟩ | ⟨a₃, b₃, hE₃, hxa₃, hxb₃⟩
  · obtain ⟨h₁, h₂⟩ := sing he (Set.inter_comm _ _ ▸ hm13) (Set.inter_comm _ _ ▸ hm23)
    exact ⟨e, ⟨h₁, h₂⟩, he ▸ rfl⟩
  obtain ⟨u, hu₁, hu₂⟩ := hm12; rw [hE₁] at hu₁; rw [hE₂] at hu₂
  if hu₃ : u ∈ edgePair G₃ then exact ⟨u, ⟨hE₁ ▸ hu₁, hE₂ ▸ hu₂⟩, hu₃⟩ else
  have solve : ∀ (Q : Set (Fin (3 * (k - 1) + 1)) → Prop) {c₁ d₁ c₂ d₂ c₃ d₃ : Set _},
      edgePair G₁ = {c₁, d₁} → edgePair G₂ = {c₂, d₂} → edgePair G₃ = {c₃, d₃} →
      Q c₁ → ¬ Q d₁ → Q c₂ → ¬ Q d₂ → Q c₃ → ¬ Q d₃ → u ∈ ({c₁, d₁} : Set _) →
      u ∈ ({c₂, d₂} : Set _) → Q u → (edgePair G₁ ∩ edgePair G₂ ∩ edgePair G₃).Nonempty := by
    intro Q c₁ d₁ c₂ d₂ c₃ d₃ he₁ he₂ he₃ hc₁ hd₁ hc₂ hd₂ hc₃ hd₃ huc₁ huc₂ hQu
    have step : ∀ {G' c d}, edgePair G' = {c, d} → Q c → ¬ Q d → u ∈ ({c, d} : Set _) →
        (edgePair G' ∩ edgePair G₃).Nonempty → d = d₃ := fun {G' c d} he hc hd huc ⟨v, hv, hv₃⟩ ↦
      let hv' : v = d := (he ▸ hv).elim (fun h ↦ absurd (huc.elim id (fun h' ↦ absurd
        (Set.mem_singleton_iff.mp h' ▸ hQu) hd) ▸ h ▸ hv₃) hu₃) Set.mem_singleton_iff.mp
      (he₃ ▸ hv' ▸ hv₃).elim (fun h ↦ absurd (h ▸ hc₃) hd) Set.mem_singleton_iff.mp
    exact ⟨d₃, ⟨he₁ ▸ step he₁ hc₁ hd₁ huc₁ hm13 ▸ Or.inr rfl,
      he₂ ▸ step he₂ hc₂ hd₂ huc₂ hm23 ▸ Or.inr rfl⟩, he₃ ▸ Or.inr rfl⟩
  exact (em (x ∈ u)).elim
    (solve (x ∈ ·) hE₁ hE₂ hE₃ hxa₁ hxb₁ hxa₂ hxb₂ hxa₃ hxb₃ hu₁ hu₂)
    (solve (x ∉ ·) (hE₁.trans (Set.pair_comm _ _)) (hE₂.trans (Set.pair_comm _ _))
      (hE₃.trans (Set.pair_comm _ _)) hxb₁ (not_not.mpr hxa₁) hxb₂ (not_not.mpr hxa₂)
      hxb₃ (not_not.mpr hxa₃) (Set.pair_comm a₁ b₁ ▸ hu₁) (Set.pair_comm a₂ b₂ ▸ hu₂))

private lemma mem_quad_of_hatA_meet_hatB {P : Type*} {x a b c d : P} (hab : a ≠ b) (hcd : c ≠ d)
    (hm : (edgePair (hatFamily (familyA x)) ∩ edgePair (hatFamily (familyB a b c d))).Nonempty) :
    x ∈ ({a, b, c, d} : Set P) := by
  obtain ⟨E, hEA, hEB⟩ := hm; have hxE := ((mem_edgePair_hatA_iff x E).mp hEA).2
  rw [edgePair_hatB hab hcd] at hEB
  rcases hEB with rfl | rfl <;> rcases hxE with rfl | rfl <;> simp

private lemma hatA_subset_hatB_of_encard_two {k : ℕ}
    {x a b c d : Fin (3 * (k - 1) + 1)} {T : Set (Set (Fin (3 * (k - 1) + 1)))}
    (hxQ : x ∈ ({a, b, c, d} : Set _)) (hT : T ⊆ hatFamily (familyA x))
    (hnot1 : ({x} : Set _) ∉ T) (h2 : ∀ S ∈ T, S.encard = 2 → S ∈ hatFamily (familyB a b c d)) :
    T ⊆ hatFamily (familyB a b c d) := fun S hS ↦ by
  have hSA := hT hS; rcases encard_cases S with rfl | h1 | h2c | h3 | h4
  · simp at hSA
  · obtain ⟨p, rfl⟩ := Set.encard_eq_one.mp h1
    simp only [mem_hatFamily_familyA_iff, Set.mem_singleton_iff, Set.encard_singleton] at hSA
    exact absurd ((hSA.resolve_right (by decide)) ▸ hS) hnot1
  exacts [h2 S hS h2c, (mem_hatFamily_familyB_iff a b c d S).mpr (Or.inr <| Or.inr <| Or.inl
    ⟨h3.ge, x, ((mem_hatFamily_familyA_iff x S).mp hSA).resolve_right (by rw [h3]; decide), hxQ⟩),
    (mem_hatFamily_familyB_iff a b c d S).mpr (Or.inr <| Or.inr <| Or.inr h4)]

private lemma hatB_of_edgePair_not_mem {k : ℕ} {p u v : Fin (3 * (k - 1) + 1)}
    {G : Set (Set (Fin (3 * (k - 1) + 1)))} (hG : G ∈ counterNerve₀ k)
    (hn : ¬ ∃ a, G = hatFamily (familyA a)) (huv : ({u, v} : Set _) ∈ edgePair G)
    (hpnot : p ∉ ({u, v} : Set _))
    (hm : (edgePair (hatFamily (familyA p)) ∩ edgePair G).Nonempty) :
    ∃ a b c d E, G = hatFamily (familyB a b c d) ∧ Disjoint ({u, v} : Set _) E ∧
      edgePair G = {{u, v}, E} ∧ p ∈ E ∧ ({u, v} : Set _) ⊆ {a, b, c, d} := by
  obtain ⟨E₁, hE₁p, hE₁G⟩ := hm; have hpE₁ := ((mem_edgePair_hatA_iff p E₁).mp hE₁p).2
  rcases (mem_counterNerve₀_iff k G).mp hG with
    ⟨a, ha⟩ | ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ | ⟨a, b, hab, rfl⟩
  · exact absurd ⟨a, ha⟩ hn
  · have hdisj := disjoint_pair_of_ne hac had hbc hbd; rw [edgePair_hatB hab hcd] at huv hE₁G
    rcases huv with h0 | h0
    · exact ⟨a, b, c, d, {c, d}, rfl, h0 ▸ hdisj, by rw [edgePair_hatB hab hcd, h0],
        hE₁G.elim (fun h ↦ absurd (h0 ▸ h ▸ hpE₁) hpnot) (Set.mem_singleton_iff.mp · ▸ hpE₁),
        fun _ hz ↦ by rcases h0 ▸ hz with rfl | rfl <;> simp⟩
    · have h0' := Set.mem_singleton_iff.mp h0
      exact ⟨a, b, c, d, {a, b}, rfl, h0' ▸ hdisj.symm,
        by rw [edgePair_hatB hab hcd, h0', Set.pair_comm],
        hE₁G.elim (· ▸ hpE₁) (fun h ↦ absurd (h0' ▸ Set.mem_singleton_iff.mp h ▸ hpE₁) hpnot),
        fun _ hz ↦ by rcases h0' ▸ hz with rfl | rfl <;> simp⟩
  · rw [edgePair_hatC hab] at huv hE₁G
    exact absurd (Set.mem_singleton_iff.mp huv ▸ Set.mem_singleton_iff.mp hE₁G ▸ hpE₁) hpnot

private lemma two_hatA_asymm_helper {k : ℕ} {p q : Fin (3 * (k - 1) + 1)} (hpq : p ≠ q)
    {G₂ G₃ : Set (Set (Fin (3 * (k - 1) + 1)))} (hG₂ : G₂ ∈ counterNerve₀ k)
    (hG₃ : G₃ ∈ counterNerve₀ k) (hn₂ : ¬ ∃ a, G₂ = hatFamily (familyA a))
    (hn₃ : ¬ ∃ a, G₃ = hatFamily (familyA a)) (h23 : G₂ ≠ G₃) {u v : Fin (3 * (k - 1) + 1)}
    (hE₀₂ : ({u, v} : Set _) ∈ edgePair G₂) (hE₀₃ : ({u, v} : Set _) ∈ edgePair G₃)
    (hpnot : p ∉ ({u, v} : Set _))
    (hm02 : (edgePair (hatFamily (familyA p)) ∩ edgePair G₂).Nonempty)
    (hm03 : (edgePair (hatFamily (familyA p)) ∩ edgePair G₃).Nonempty)
    (hm12 : (edgePair (hatFamily (familyA q)) ∩ edgePair G₂).Nonempty)
    (hm13 : (edgePair (hatFamily (familyA q)) ∩ edgePair G₃).Nonempty) :
    (hatFamily (familyA p) ∩ G₂) ∪ (hatFamily (familyA q) ∩ G₃) ⊆ G₂ := by
  obtain ⟨_, _, _, _, E₂, rfl, _, hE₂_eq, hpE₂, huv₂⟩ :=
    hatB_of_edgePair_not_mem hG₂ hn₂ hE₀₂ hpnot hm02
  obtain ⟨_, _, _, _, E₃, rfl, hdisj₃, hE₃_eq, hpE₃, _⟩ :=
    hatB_of_edgePair_not_mem hG₃ hn₃ hE₀₃ hpnot hm03
  have hq_mem : q ∈ ({u, v} : Set _) := by_contra fun hqnot ↦
    have mkE : ∀ {G' E'}, edgePair G' = {{u, v}, E'} → p ∈ E' →
        (edgePair (hatFamily (familyA q)) ∩ edgePair G').Nonempty → E' = {p, q} :=
      fun {G' E'} hEG hpE ⟨_, hFq, hFG⟩ ↦
      let ⟨hFc, hqF⟩ := (mem_edgePair_hatA_iff q _).mp hFq
      let hFE : _ = E' := (hEG ▸ hFG).elim
        (fun h ↦ absurd (h ▸ hqF) hqnot) Set.mem_singleton_iff.mp
      eq_pair_of_subset_encard_two hpq (fun _ hz ↦ hz.elim (· ▸ hpE) (· ▸ hFE ▸ hqF)) (hFE ▸ hFc)
    not_hatA_edgePair_ne hG₂ hG₃ hn₂ hn₃ h23
      (by rw [hE₂_eq, hE₃_eq, mkE hE₂_eq hpE₂ hm12, mkE hE₃_eq hpE₃ hm13])
  refine Set.union_subset (fun _ h ↦ h.2) <| hatA_subset_hatB_of_encard_two (huv₂ hq_mem)
    (fun _ h ↦ h.1) (fun ⟨_, hq₃⟩ ↦ hn₃ ⟨q, singleton_mem_counterNerve₀_iff hG₃ hq₃⟩)
    fun _ ⟨hSq, hS₃⟩ h2 ↦ (((hE₃_eq ▸ ⟨hS₃, h2⟩ : _ ∈ ({{u, v}, E₃} : Set (Set _))).elim id
      fun hSE ↦ absurd ((Set.mem_singleton_iff.mp hSE) ▸ ((mem_edgePair_hatA_iff q _).mp
        ⟨hSq, h2⟩).2) (Set.disjoint_left.mp hdisj₃ hq_mem)) ▸ hE₀₂.1)

private lemma fin2_inter_union_mem {β : Type*} {𝒩 : Set (Set β)} {P : Set (Set β)}
    {A₀ A₁ : Set (Set β)} (hdisj : Disjoint A₀ A₁) (hunion : A₀ ∪ A₁ = P)
    (hne₀ : A₀.Nonempty) (hne₁ : A₁.Nonempty) (hmem : (⋂₀ A₀) ∪ (⋂₀ A₁) ∈ 𝒩) :
    ∃ parts : Fin 2 → Set (Set β), Pairwise (Disjoint on parts) ∧
      (⋃ i, parts i) = P ∧ (∀ i, (parts i).Nonempty) ∧ (⋃ i, ⋂₀ parts i) ∈ 𝒩 :=
  ⟨![A₀, A₁], fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hdisj | exact hdisj.symm,
    by rw [← hunion]; ext X; simp [Fin.exists_fin_two], fun i ↦ by fin_cases i <;> assumption,
    by convert hmem using 1; ext S; simp [Fin.exists_fin_two]⟩

private lemma four_distinct_inter_union {k : ℕ} (hk : 3 ≤ k)
    (G : Fin 4 → Set (Set (Fin (3 * (k - 1) + 1))))
    (hG : ∀ i, G i ∈ counterNerve₀ k) (hdist : Pairwise fun i j ↦ G i ≠ G j) :
    ∃ p₀ p₁ : Set (Fin 4), Disjoint p₀ p₁ ∧ p₀ ∪ p₁ = Set.univ ∧
      p₀.Nonempty ∧ p₁.Nonempty ∧ (⋂ i ∈ p₀, G i) ∪ (⋂ i ∈ p₁, G i) ∈ counterNerve k := by
  classical
  let Goal : Prop := ∃ p₀ p₁ : Set (Fin 4), Disjoint p₀ p₁ ∧ p₀ ∪ p₁ = Set.univ ∧
    p₀.Nonempty ∧ p₁.Nonempty ∧ (⋂ i ∈ p₀, G i) ∪ (⋂ i ∈ p₁, G i) ∈ counterNerve k
  let isA : Set (Set (Fin (3 * (k - 1) + 1))) → Prop := fun F ↦ ∃ x, F = hatFamily (familyA x)
  have makeTwo : ∀ (i₀ i₁ j₀ j₁ : Fin 4), ([i₀, i₁, j₀, j₁] : List (Fin 4)).Nodup →
      ∀ F₀ ∈ counterNerve₀ k, (G i₀ ∩ G i₁) ∪ (G j₀ ∩ G j₁) ⊆ F₀ → Goal :=
    fun i₀ i₁ j₀ j₁ hnd F₀ hF₀ hsub ↦ let ⟨_, h02, h03, h12, h13, _⟩ := fin4_nodup_pairs hnd
    ⟨{i₀, i₁}, {j₀, j₁}, disjoint_pair_of_ne h02 h03 h12 h13,
      by rw [← fin4_univ_eq hnd]; ext; simp; tauto, ⟨i₀, by simp⟩, ⟨j₀, by simp⟩, F₀, hF₀,
      fun _ hS ↦ hsub (by simpa [Set.mem_iInter] using hS)⟩
  have makeOneThree : ∀ (i₀ j₀ j₁ j₂ : Fin 4), ([i₀, j₀, j₁, j₂] : List (Fin 4)).Nodup →
      ∀ F₀ ∈ counterNerve₀ k, (G j₀ ∩ G j₁ ∩ G j₂) ∪ G i₀ ⊆ F₀ → Goal :=
    fun i₀ j₀ j₁ j₂ hnd F₀ hF₀ hsub ↦ let ⟨h01, h02, h03, _⟩ := fin4_nodup_pairs hnd
    ⟨{i₀}, {j₀, j₁, j₂}, Set.disjoint_singleton_left.mpr (by simp [h01, h02, h03]),
      by rw [← fin4_univ_eq hnd]; ext; simp; tauto, ⟨i₀, rfl⟩, ⟨j₀, by simp⟩, F₀, hF₀,
      fun _ hS ↦ hsub (by simpa [Set.mem_iInter, or_comm, and_assoc] using hS)⟩
  by_cases hemp : ∃ i j : Fin 4, i ≠ j ∧ edgePair (G i) ∩ edgePair (G j) = ∅
  · obtain ⟨i, j, hij, hdisj⟩ := hemp
    obtain ⟨a, b, hab, hnd⟩ := (by decide : ∀ i j : Fin 4, i ≠ j →
      ∃ a b : Fin 4, a ≠ b ∧ ([i, j, a, b] : List (Fin 4)).Nodup) i j hij
    have subE : ∀ {p q u v}, p ≠ q → edgePair (G p) ∩ edgePair (G q) = ∅ →
        G p ∩ G q ⊆ hatFamily (familyC u v) := fun hpq h0 _ ⟨h₁, h₂⟩ ↦
      (mem_hatFamily_familyC_iff _ _ _).mpr (Or.inr ((inter_subset_of_encard_two (hG _) (hG _)
        (hdist hpq) h₁ h₂).resolve_left fun h ↦ Set.notMem_empty _ (h0 ▸ h)))
    obtain ⟨u, v, huv, hsub_ab⟩ : ∃ u v, u ≠ v ∧ G a ∩ G b ⊆ hatFamily (familyC u v) :=
      if hep : (edgePair (G a) ∩ edgePair (G b)).Nonempty then
        let ⟨_, hE⟩ := hep; let ⟨u, v, huv, huvE⟩ := Set.encard_eq_two.mp hE.1.2
        ⟨u, v, huv, inter_subset_hatC_of_mem_edgePair (hG a) (hG b) (hdist hab) (huvE ▸ hE)⟩
      else ⟨0, 1, by simp [Fin.ext_iff]; omega, subE hab (Set.not_nonempty_iff_eq_empty.mp hep)⟩
    exact makeTwo i j a b hnd (hatFamily (familyC u v)) ((mem_counterNerve₀_iff k _).mpr
      (Or.inr (Or.inr ⟨u, v, huv, rfl⟩))) (Set.union_subset (subE hij hdisj) hsub_ab)
  push Not at hemp; have hmeet := hemp
  have makeC2 : ∀ i₀ i₁ j₀ j₁ : Fin 4, ([i₀, i₁, j₀, j₁] : List (Fin 4)).Nodup → ∀ {E},
      E ∈ edgePair (G i₀) → E ∈ edgePair (G i₁) → E ∈ edgePair (G j₀) → E ∈ edgePair (G j₁) →
      Goal := fun i₀ i₁ j₀ j₁ hnd {E} h0 h1 h2 h3 ↦
    let ⟨u, v, huv, hE⟩ := Set.encard_eq_two.mp h0.2
    let ⟨h01, _, _, _, _, h23⟩ := fin4_nodup_pairs hnd
    makeTwo i₀ i₁ j₀ j₁ hnd (hatFamily (familyC u v)) ((mem_counterNerve₀_iff k _).mpr
      (Or.inr (Or.inr ⟨u, v, huv, rfl⟩))) (Set.union_subset (inter_subset_hatC_of_mem_edgePair
      (hG i₀) (hG i₁) (hdist h01) ⟨hE ▸ h0, hE ▸ h1⟩) (inter_subset_hatC_of_mem_edgePair
      (hG j₀) (hG j₁) (hdist h23) ⟨hE ▸ h2, hE ▸ h3⟩))
  have hnx : ∀ {i j : Fin 4} {x y : Fin (3 * (k - 1) + 1)}, i ≠ j →
      G i = hatFamily (familyA x) → G j = hatFamily (familyA y) → x ≠ y :=
    fun hij hi hj h ↦ hdist hij (by rw [hi, hj, h])
  have hcase0 : ¬ isA (G 0) → ¬ isA (G 1) → ¬ isA (G 2) → ¬ isA (G 3) → Goal := by
    intro hn₀ hn₁ hn₂ hn₃; have hn a : ¬ isA (G a) := by fin_cases a <;> assumption
    obtain ⟨E₀, ⟨⟨hE₀₀, hE₀₁⟩, hE₀₂⟩, hE₀₃⟩ := four_set_inter_nonempty_of_pair_or_singleton
      (fun a ↦ edgePair (G a)) (fun a ↦ match (mem_counterNerve₀_iff k (G a)).mp (hG a) with
        | Or.inl ⟨x, hx⟩ => (hn a ⟨x, hx⟩).elim
        | Or.inr (Or.inl ⟨x, y, z, w, hxy, hxz, hxw, _, _, hzw, hB⟩) => Or.inr ⟨{x, y}, {z, w},
            fun h ↦ hxz ((h ▸ Set.mem_insert x _).elim id
              fun h' ↦ absurd (Set.mem_singleton_iff.mp h') hxw), hB ▸ edgePair_hatB hxy hzw⟩
        | Or.inr (Or.inr ⟨x, y, hxy, hC⟩) => Or.inl ⟨{x, y}, hC ▸ edgePair_hatC hxy⟩)
      (fun a b hab ↦ not_hatA_edgePair_ne (hG a) (hG b) (hn a) (hn b) (hdist hab)) hmeet
    exact makeC2 0 1 2 3 (by decide) hE₀₀ hE₀₁ hE₀₂ hE₀₃
  have hcase1 : ∀ i₀ i₁ i₂ i₃ : Fin 4, ([i₀, i₁, i₂, i₃] : List (Fin 4)).Nodup →
      isA (G i₀) → ¬ isA (G i₁) → ¬ isA (G i₂) → ¬ isA (G i₃) → Goal := by
    intro i₀ i₁ i₂ i₃ hnd ⟨x, hx⟩ hn₁ hn₂ hn₃
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := fin4_nodup_pairs hnd
    obtain ⟨E₀, ⟨hE₀₁, hE₀₂⟩, hE₀₃⟩ := three_hatB_or_hatC_inter_nonempty
      (hG i₁) (hG i₂) (hG i₃) hn₁ hn₂ hn₃ (hmeet i₁ i₂ h12) (hmeet i₁ i₃ h13)
      (hmeet i₂ i₃ h23) (hx ▸ hmeet i₀ i₁ h01) (hx ▸ hmeet i₀ i₂ h02) (hx ▸ hmeet i₀ i₃ h03)
    if hE₀₀ : E₀ ∈ edgePair (G i₀) then exact makeC2 i₀ i₁ i₂ i₃ hnd hE₀₀ hE₀₁ hE₀₂ hE₀₃ else
    have tryB : ∀ {j₁ j₂ j₃ : Fin 4} {a b c d}, ([i₀, j₁, j₂, j₃] : List (Fin 4)).Nodup →
        E₀ ∈ edgePair (G j₂) → E₀ ∈ edgePair (G j₃) → a ≠ b → c ≠ d →
        G j₁ = hatFamily (familyB a b c d) → Goal :=
      fun {j₁ j₂ j₃ a b c d} hnd' hE₂ hE₃ hab hcd hB ↦ by
      obtain ⟨k01, k02, k03, k12, k13, k23⟩ := fin4_nodup_pairs hnd'
      refine makeOneThree j₁ i₀ j₂ j₃ (by simp [k01.symm, k12, k13, k02, k03, k23]) (G j₁)
        (hG j₁) (Set.union_subset ?_ Subset.rfl)
      rw [hx, hB]; exact hatA_subset_hatB_of_encard_two
        (mem_quad_of_hatA_meet_hatB hab hcd (hx ▸ hB ▸ hmeet i₀ j₁ k01)) (fun _ h ↦ h.1.1)
        (fun ⟨⟨_, hx₂⟩, _⟩ ↦
          hdist k02 (hx.trans (singleton_mem_counterNerve₀_iff (hG j₂) hx₂).symm))
        fun _ ⟨⟨hS₀, hS₂⟩, hS₃⟩ h2 ↦ absurd (edgePair_inter_subsingleton (hG j₂) (hG j₃)
          (hdist k23) ⟨⟨hS₂, h2⟩, ⟨hS₃, h2⟩⟩ ⟨hE₂, hE₃⟩ ▸ ⟨hS₀, h2⟩) (hx ▸ hE₀₀)
    exact match (mem_counterNerve₀_iff k (G i₁)).mp (hG i₁),
        (mem_counterNerve₀_iff k (G i₂)).mp (hG i₂) with
      | Or.inl ⟨_, ha⟩, _ => absurd ⟨_, ha⟩ hn₁
      | _, Or.inl ⟨_, ha⟩ => absurd ⟨_, ha⟩ hn₂
      | Or.inr (Or.inl ⟨_, _, _, _, hab, _, _, _, _, hcd, hB⟩), _ => tryB hnd hE₀₂ hE₀₃ hab hcd hB
      | _, Or.inr (Or.inl ⟨_, _, _, _, hab, _, _, _, _, hcd, hB⟩) =>
          tryB (by simp [h02, h01, h03, h12.symm, h23, h13]) hE₀₁ hE₀₃ hab hcd hB
      | Or.inr (Or.inr ⟨a₁, b₁, hab₁, hC₁⟩), Or.inr (Or.inr ⟨a₂, b₂, hab₂, hC₂⟩) =>
          (not_hatA_edgePair_ne (hG i₁) (hG i₂) hn₁ hn₂ (hdist h12) (by
            rw [hC₁, edgePair_hatC hab₁] at hE₀₁; rw [hC₂, edgePair_hatC hab₂] at hE₀₂
            rw [hC₁, hC₂, edgePair_hatC hab₁, edgePair_hatC hab₂,
              ← Set.mem_singleton_iff.mp hE₀₁, Set.mem_singleton_iff.mp hE₀₂])).elim
  have hcase2 : ∀ i₀ i₁ i₂ i₃ : Fin 4, ([i₀, i₁, i₂, i₃] : List (Fin 4)).Nodup →
      isA (G i₀) → isA (G i₁) → ¬ isA (G i₂) → ¬ isA (G i₃) → Goal := by
    intro i₀ i₁ i₂ i₃ hnd ⟨p, hp⟩ ⟨q, hq⟩ hn₂ hn₃
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := fin4_nodup_pairs hnd
    obtain ⟨E₀, hE₀₂, hE₀₃⟩ := hmeet i₂ i₃ h23
    obtain ⟨u, v, huv, rfl⟩ := Set.encard_eq_two.mp hE₀₂.2
    have asymm : ∀ {j₀ j₁ : Fin 4} {x y : Fin (3 * (k - 1) + 1)},
        ([j₀, j₁, i₂, i₃] : List (Fin 4)).Nodup → x ≠ y → G j₀ = hatFamily (familyA x) →
        G j₁ = hatFamily (familyA y) → x ∉ ({u, v} : Set _) → Goal :=
      fun {j₀ j₁ x y} hnd' hxy hj₀ hj₁ hxnot ↦
      let ⟨l01, l02, l03, l12, l13, l23⟩ := fin4_nodup_pairs hnd'
      makeTwo j₀ i₂ j₁ i₃ (by simp [l02, l01, l03, l12.symm, l23, l13]) (G i₂) (hG i₂)
        (hj₀ ▸ hj₁ ▸ two_hatA_asymm_helper hxy (hG i₂) (hG i₃) hn₂ hn₃ (hdist l23)
          hE₀₂ hE₀₃ hxnot (hj₀ ▸ hmeet j₀ i₂ l02) (hj₀ ▸ hmeet j₀ i₃ l03)
          (hj₁ ▸ hmeet j₁ i₂ l12) (hj₁ ▸ hmeet j₁ i₃ l13))
    exact if hp_mem : p ∈ ({u, v} : Set _) then
      if hq_mem : q ∈ ({u, v} : Set _) then makeC2 i₀ i₁ i₂ i₃ hnd
        (hp ▸ (mem_edgePair_hatA_iff p {u, v}).mpr ⟨Set.encard_pair huv, hp_mem⟩)
        (hq ▸ (mem_edgePair_hatA_iff q {u, v}).mpr ⟨Set.encard_pair huv, hq_mem⟩) hE₀₂ hE₀₃
      else asymm (by simp [h01.symm, h12, h13, h02, h03, h23]) (hnx h01.symm hq hp) hq hp hq_mem
    else asymm hnd (hnx h01 hp hq) hp hq hp_mem
  have hcase3 : ∀ i₀ i₁ i₂ i₃ : Fin 4, ([i₀, i₁, i₂, i₃] : List (Fin 4)).Nodup →
      isA (G i₀) → isA (G i₁) → isA (G i₂) → ¬ isA (G i₃) → Goal := by
    intro i₀ i₁ i₂ i₃ hnd ⟨x₀, hx₀⟩ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hn₃
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := fin4_nodup_pairs hnd
    have hx01 := hnx h01 hx₀ hx₁; have hx02 := hnx h02 hx₀ hx₂; have hx12 := hnx h12 hx₁ hx₂
    rcases (mem_counterNerve₀_iff k (G i₃)).mp (hG i₃) with
      ⟨_, ha⟩ | ⟨a, b, c, d, hab, _, _, _, _, hcd, hB⟩ | ⟨a, b, hab, hC⟩
    · exact absurd ⟨_, ha⟩ hn₃
    · refine makeOneThree i₃ i₀ i₁ i₂ (by simp [h03.symm, h13.symm, h23.symm, h01, h02, h12])
        (G i₃) (hG i₃) (Set.union_subset ?_ Subset.rfl)
      rw [hB]; refine hatA_subset_hatB_of_encard_two
        (mem_quad_of_hatA_meet_hatB hab hcd (hx₀ ▸ hB ▸ hmeet i₀ i₃ h03)) (fun _ h ↦ hx₀ ▸ h.1.1)
        (fun ⟨⟨_, hS₁⟩, _⟩ ↦
          hdist h01 (hx₀.trans (singleton_mem_counterNerve₀_iff (hG i₁) hS₁).symm))
        fun S ⟨⟨hS₀, hS₁⟩, hS₂⟩ h2 ↦ let ⟨_, _, _, hS⟩ := Set.encard_eq_two.mp h2
        (three_distinct_not_mem_pair hx01 hx02 hx12 (hS ▸ ((mem_edgePair_hatA_iff x₀ _).mp
          ⟨hx₀ ▸ hS₀, h2⟩).2) (hS ▸ ((mem_edgePair_hatA_iff x₁ _).mp ⟨hx₁ ▸ hS₁, h2⟩).2)
          (hS ▸ ((mem_edgePair_hatA_iff x₂ _).mp ⟨hx₂ ▸ hS₂, h2⟩).2)).elim
    · have memC : ∀ {i x}, G i = hatFamily (familyA x) → i ≠ i₃ → x ∈ ({a, b} : Set _) :=
        fun hx hi ↦ let ⟨E, hA, hC'⟩ := hmeet _ i₃ hi
        Set.mem_singleton_iff.mp (edgePair_hatC hab ▸ hC ▸ hC') ▸
          ((mem_edgePair_hatA_iff _ E).mp (hx ▸ hA)).2
      exact (three_distinct_not_mem_pair hx01 hx02 hx12
        (memC hx₀ h03) (memC hx₁ h13) (memC hx₂ h23)).elim
  have hcase4 : isA (G 0) → isA (G 1) → isA (G 2) → isA (G 3) → Goal := by
    rintro ⟨x₀, hx₀⟩ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ⟨x₃, hx₃⟩
    have interA : ∀ (x y : Fin (3 * (k - 1) + 1)) (S : Set _), S ∈ hatFamily (familyA x) ∩
        hatFamily (familyA y) → ({x, y} : Set _) ⊆ S ∨ 4 ≤ S.encard := fun x y S ⟨h₁, h₂⟩ ↦
      ((mem_hatFamily_familyA_iff x S).mp h₁).elim (fun hx ↦ ((mem_hatFamily_familyA_iff y S).mp
        h₂).imp (fun hy _ hz ↦ hz.elim (· ▸ hx) (· ▸ hy)) id) Or.inr
    exact makeTwo 0 1 2 3 (by decide) (hatFamily (familyB x₀ x₁ x₂ x₃))
      ((mem_counterNerve₀_iff k _).mpr (Or.inr <| Or.inl ⟨x₀, x₁, x₂, x₃,
        hnx (by decide) hx₀ hx₁, hnx (by decide) hx₀ hx₂, hnx (by decide) hx₀ hx₃,
        hnx (by decide) hx₁ hx₂, hnx (by decide) hx₁ hx₃, hnx (by decide) hx₂ hx₃, rfl⟩))
      (Set.union_subset (fun S hS ↦ (mem_hatFamily_familyB_iff x₀ x₁ x₂ x₃ S).mpr ((interA x₀ x₁
        S (hx₀ ▸ hx₁ ▸ hS)).elim Or.inl (Or.inr ∘ Or.inr ∘ Or.inr)))
        (fun S hS ↦ (mem_hatFamily_familyB_iff x₀ x₁ x₂ x₃ S).mpr ((interA x₂ x₃ S
          (hx₂ ▸ hx₃ ▸ hS)).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))))
  by_cases h0 : isA (G 0) <;> by_cases h1 : isA (G 1) <;>
    by_cases h2 : isA (G 2) <;> by_cases h3 : isA (G 3)
  exacts [hcase4 h0 h1 h2 h3, hcase3 0 1 2 3 (by decide) h0 h1 h2 h3,
    hcase3 0 1 3 2 (by decide) h0 h1 h3 h2, hcase2 0 1 2 3 (by decide) h0 h1 h2 h3,
    hcase3 0 2 3 1 (by decide) h0 h2 h3 h1, hcase2 0 2 1 3 (by decide) h0 h2 h1 h3,
    hcase2 0 3 1 2 (by decide) h0 h3 h1 h2, hcase1 0 1 2 3 (by decide) h0 h1 h2 h3,
    hcase3 1 2 3 0 (by decide) h1 h2 h3 h0, hcase2 1 2 0 3 (by decide) h1 h2 h0 h3,
    hcase2 1 3 0 2 (by decide) h1 h3 h0 h2, hcase1 1 0 2 3 (by decide) h1 h0 h2 h3,
    hcase2 2 3 0 1 (by decide) h2 h3 h0 h1, hcase1 2 0 1 3 (by decide) h2 h0 h1 h3,
    hcase1 3 0 1 2 (by decide) h3 h0 h1 h2, hcase0 h0 h1 h2 h3]

/-- Nerve axiom `(N5)` for `(2, 4)` on `counterNerve k` when `3 ≤ k` (`eckhoff.tex:325-390`). -/
theorem isNerveInterUnion_counterNerve {k : ℕ} (hk : 3 ≤ k) :
    IsNerveInterUnion (counterNerve k) 2 4 := by
  classical
  rw [isNerveInterUnion_iff]; intro 𝔉 hcard hsub
  let e := (𝔉.equivFinOfCardEq hcard).symm
  let G : Fin 4 → Set (Set (Fin (3 * (k - 1) + 1))) := fun i ↦ (e i : Set _)
  have hG_inj : Function.Injective G := fun _ _ h ↦ e.injective (Subtype.ext h)
  choose F hF_spec using fun i : Fin 4 ↦
    (mem_counterNerve_iff k (G i)).mp (hsub (Finset.mem_coe.mpr (e i).2))
  if hF_inj : Pairwise fun i j ↦ F i ≠ F j then
    obtain ⟨p₀, p₁, hpdisj, hpunion, hp₀, hp₁, hFmem⟩ :=
      four_distinct_inter_union hk F (fun i ↦ (hF_spec i).1) hF_inj
    let lift := fun {p : Set (Fin 4)} {S} (h : S ∈ ⋂ i ∈ p, G i) ↦
      Set.mem_iInter₂.mpr fun i hi ↦ (hF_spec i).2 (Set.mem_iInter₂.mp h i hi)
    exact fin2_inter_union_mem (A₀ := G '' p₀) (A₁ := G '' p₁)
      (Set.disjoint_left.mpr fun _ ⟨i, hi, h1⟩ ⟨j, hj, h2⟩ ↦
        Set.disjoint_left.mp hpdisj hi (hG_inj (h1.trans h2.symm) ▸ hj))
      (by rw [← Set.image_union, hpunion, Set.image_univ]; exact Set.ext fun X ↦
        ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hX ↦ ⟨e.symm ⟨X, hX⟩, by simp [G]⟩⟩)
      (hp₀.image G) (hp₁.image G) (isNerveDownset_iff.mp (isNerveDownset_counterNerve k) hFmem
        fun S hS ↦ by rw [Set.sInter_image, Set.sInter_image] at hS; exact hS.imp lift lift)
  else
    simp only [Pairwise] at hF_inj; push Not at hF_inj; obtain ⟨i₀, j₀, hij, hFeq⟩ := hF_inj
    have hj₀ : G j₀ ∈ (𝔉 : Set _) \ {G i₀} :=
      ⟨(e j₀).2, fun h ↦ hij (hG_inj (Set.mem_singleton_iff.mp h).symm)⟩
    refine fin2_inter_union_mem (A₀ := {G i₀}) (A₁ := (𝔉 : Set _) \ {G i₀})
      (Set.disjoint_singleton_left.mpr fun h ↦ h.2 rfl) (by ext X; exact ⟨fun h ↦
        h.elim (· ▸ (e i₀).2) And.left, fun hX ↦ (eq_or_ne X (G i₀)).imp id fun h ↦ ⟨hX, h⟩⟩)
      ⟨G i₀, Set.mem_singleton _⟩ ⟨G j₀, hj₀⟩ ⟨F i₀, (hF_spec i₀).1, fun S hS ↦ hS.elim
        (fun h ↦ (hF_spec i₀).2 (h (G i₀) (Set.mem_singleton _)))
        fun h ↦ hFeq ▸ (hF_spec j₀).2 (h (G j₀) hj₀)⟩

-- ## Main theorems

/-- The second Radon number of `nerveToSpace (isNerveProper_counterNerve k)` equals `4` for
every `k ≥ 3` (`eckhoff.tex:138-139, 325-326`). -/
theorem radonNumber_counterNerve_two {k : ℕ} (hk : 3 ≤ k) :
    (nerveToSpace (isNerveProper_counterNerve k)).radonNumber 2 = 4 := by
  classical
  let hProp := isNerveProper_counterNerve k; let hN3 := isNervePoint_counterNerve k
  let C := nerveToSpace hProp; let φ := nerveToSpaceEmbed hN3
  refine le_antisymm (radonNumber_nerveToSpace_le_of_isNerveInterUnion
    hProp (by decide : 1 ≤ 2) (isNerveInterUnion_counterNerve hk)) ?_
  let p : Fin 3 → Fin (3 * (k - 1) + 1) := fun i ↦ ⟨i, by omega⟩
  have hp_inj : Function.Injective p := fun i j h ↦ Fin.ext (by simpa [p] using h)
  have hP₃_enc : (Set.range p).encard = 3 := by
    rw [← Set.image_univ, hp_inj.encard_image]; simp
  refine C.le_radonNumber_of_witness ((φ.injective.encard_image (Set.range p)).trans hP₃_enc) ?_
  rw [C.hasRadonPartition_two_iff]; rintro ⟨A', B', hunion, hdisj, F, hFA, hFB⟩
  let A : Set (Fin (3 * (k - 1) + 1)) := {q ∈ Set.range p | φ q ∈ A'}
  let B : Set (Fin (3 * (k - 1) + 1)) := {q ∈ Set.range p | φ q ∈ B'}
  have lift_ok : ∀ X' ⊆ φ '' Set.range p, F ∈ C.hull X' →
      {q ∈ Set.range p | φ q ∈ X'}.Nonempty ∧ {q ∈ Set.range p | φ q ∈ X'} ∈ F.1 :=
    fun X' hsubQ hFX' ↦ by
    obtain ⟨_, hx⟩ : X'.Nonempty := by_contra fun h ↦
      by rw [Set.not_nonempty_iff_eq_empty.mp h, C.hull_empty] at hFX'; exact hFX'
    obtain ⟨q, hqP, hqx⟩ := hsubQ hx
    refine ⟨⟨q, hqP, hqx ▸ hx⟩, (mem_nerveToSpace_hull_iff hProp X' F).mp hFX' <|
      Set.mem_iInter₂.mpr fun x hx' ↦ ?_⟩
    obtain ⟨r, hrP, rfl⟩ := hsubQ hx'
    rw [nerveToSpaceEmbed_apply, mem_pointFamily_iff]; exact ⟨hrP, hx'⟩
  obtain ⟨hA_ne, hA_mem⟩ := lift_ok A' (Set.subset_union_left.trans hunion.subset) hFA
  obtain ⟨hB_ne, hB_mem⟩ := lift_ok B' (Set.subset_union_right.trans hunion.subset) hFB
  have hAB_union : A ∪ B = Set.range p := Set.ext fun q ↦ ⟨fun h ↦ h.elim And.left And.left,
    fun hqP ↦ (hunion.symm ▸ Set.mem_image_of_mem φ hqP).imp (⟨hqP, ·⟩) (⟨hqP, ·⟩)⟩
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ hA hB ↦ hdisj.le_bot ⟨hA.2, hB.2⟩
  obtain ⟨F₀, hF₀, hsub⟩ := (mem_counterNerve_iff k F.1).mp F.2
  have hsum : A.encard + B.encard = 3 :=
    (Set.encard_union_eq hAB_disj).symm.trans (hAB_union ▸ hP₃_enc)
  have sub_eq : ∀ {m r : ℕ}, m + r = 3 → A.encard = (m : ℕ∞) → B.encard = (r : ℕ∞) :=
    fun {m r} hm hAm ↦ WithTop.add_left_cancel (WithTop.coe_ne_top (a := m))
      ((hAm ▸ hsum).trans ((congrArg (Nat.cast : ℕ → ℕ∞) hm.symm).trans (Nat.cast_add m r)))
  have one_two : ∀ X Y : Set (Fin (3 * (k - 1) + 1)), Disjoint X Y → X.encard = 1 →
      Y.encard = 2 → X ∈ F₀ → Y ∈ F₀ → False := fun X Y hXY hX1 hY2 hXF hYF ↦ by
    obtain ⟨i, rfl⟩ := Set.encard_eq_one.mp hX1
    obtain ⟨j, l, hjl, rfl⟩ := Set.encard_eq_two.mp hY2
    rw [singleton_mem_counterNerve₀_iff hF₀ hXF, mem_hatFamily_familyA_iff] at hYF
    exact hYF.elim (Set.disjoint_left.mp hXY (Set.mem_singleton i))
      fun h4 ↦ absurd (Set.encard_pair hjl ▸ h4) (by decide)
  rcases encard_cases A with hA0 | hA1 | hA2 | hA3 | hA4
  · exact hA_ne.ne_empty hA0
  · exact one_two A B hAB_disj hA1 (sub_eq rfl hA1) (hsub hA_mem) (hsub hB_mem)
  · exact one_two B A hAB_disj.symm (sub_eq rfl hA2) hA2 (hsub hB_mem) (hsub hA_mem)
  · exact absurd (Set.encard_eq_zero.mp (sub_eq rfl hA3)) hB_ne.ne_empty
  · exact absurd (hA4.trans (le_self_add.trans_eq hsum)) (by decide)

/-- Lower bound `3 * (k - 1) + 2 ≤ C.radonNumber k` for
`nerveToSpace (isNerveProper_counterNerve k)` when `3 ≤ k` (`eckhoff.tex:139, 322-324`). -/
theorem le_radonNumber_counterNerve {k : ℕ} (hk : 3 ≤ k) : ((3 * (k - 1) + 2 : ℕ) : ℕ∞) ≤
    (nerveToSpace (isNerveProper_counterNerve k)).radonNumber k := by
  let φ := nerveToSpaceEmbed (isNervePoint_counterNerve k)
  have hP_enc : (Set.range φ).encard = ((3 * (k - 1) + 1 : ℕ) : ℕ∞) := by
    rw [← Set.image_univ, φ.injective.encard_image]; simp
  simpa [show (3 * (k - 1) + 1) + 1 = 3 * (k - 1) + 2 by omega] using
    (nerveToSpace (isNerveProper_counterNerve k)).le_radonNumber_of_witness hP_enc
      (mt (hasRadonPartition_nerveToSpace_range_iff (isNerveDownset_counterNerve k)
        (isNerveUpwardClosed_counterNerve k) (isNervePoint_counterNerve k)
        (isNerveProper_counterNerve k) (by omega : 1 ≤ k)).mp
        (not_isNerveDisjoint_counterNerve hk))

/-- **Theorem 2 (`eckhoff.tex:137-140`)**: for every `k ≥ 3`, there exists a convexity space
`(X, C)` with `C.radonNumber 2 = 4` and `3 * (k - 1) + 2 ≤ C.radonNumber k`. -/
theorem counterexample_eckhoff_conjecture : ∀ {k : ℕ}, 3 ≤ k →
    ∃ (X : Type) (C : Convex.ClosureSpace X),
      C.radonNumber 2 = 4 ∧ ((3 * (k - 1) + 2 : ℕ) : ℕ∞) ≤ C.radonNumber k := fun hk ↦
  ⟨nerveSpaceType (counterNerve _), nerveToSpace (isNerveProper_counterNerve _),
    radonNumber_counterNerve_two hk, le_radonNumber_counterNerve hk⟩

end Papers.arxiv_1009_2384
