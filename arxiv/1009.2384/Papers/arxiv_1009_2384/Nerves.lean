module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Bukh, "Radon partitions in convexity
   spaces", arXiv:1009.2384 (v1), https://arxiv.org/abs/1009.2384. Public domain dedication under CC
   Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_1009_2384.Defs

import Mathlib.Data.Fin.VecNotation

/-!
# Nerve Characterization and Nerve-to-Space Correspondence (`arXiv:1009.2384v1`, Section 1)

Formalizes Proposition 6 (`(N1)`–`(N5)`) and Lemma 7 (`eckhoff.tex:230-302`) together with two
verified statement discrepancies and their sharp repairs, all under standard Lean axioms:

1. **Proposition 6 (`(N1)`–`(N4)`)**: `nerve_isNerveDownset`, `nerve_isNerveUpwardClosedOn`,
   `nerve_isNervePointOn`, `nerve_hasRadonPartition_iff`, `nerve_isNerveDisjoint_iff`, and
   `nerve_hasRadonPartition_iff_exists_disjoint`.
2. **Proposition 6, property `(N5)` for `t ≥ 3`**: `not_isNerveInterUnion_three_counterexample`
   constructs a closure space `C` on `Fin 6` with `C.radonNumber 2 = 5`, `C.radonNumber 3 = 6`, and
   six distinct families in `nerve C Set.univ` violating `IsNerveInterUnion (nerve C Set.univ) 3 6`.
   Sharp repairs hold unconditionally for `t = 2` (`nerve_isNerveInterUnion_two`, even when witness
   points collide) and for general `t ≥ 1` under injective witnesses
   (`nerve_isNerveInterUnion_of_injective`).
3. **Lemma 7 properness guard and sharp repair**: `not_nervetospace_without_empty_guard` refutes
   the unguarded lemma on `Unit` with `𝒩 = Set.univ`, while `nerveToSpace`, `nerveToSpaceEmbed`,
   `nerveToSpace_hull_eq`, `pullbackNerve_nerveToSpace`, and `nerve_range_nerveToSpace` establish
   the full correspondence under `IsNerveProper 𝒩`, along with the Sections 2–4 bridges
   `radonNumber_nerveToSpace_le_of_isNerveInterUnion` and
   `hasRadonPartition_nerveToSpace_range_iff`.
-/

public section

namespace Papers.arxiv_1009_2384

open Set
open scoped Function

section NerveCharacterization

variable {X : Type*}

/-- `(N1)` for `nerve C P`: `nerve C P` is closed under taking subfamilies. -/
theorem nerve_isNerveDownset (C : Convex.ClosureSpace X) (P : Set X) :
    IsNerveDownset (nerve C P) :=
  isNerveDownset_nerve C P

/-- Relative `(N2)` for `nerve C P`: `nerve C P` is closed under `hatFamilyOn P`. -/
theorem nerve_isNerveUpwardClosedOn (C : Convex.ClosureSpace X) (P : Set X) :
    IsNerveUpwardClosedOn P (nerve C P) :=
  isNerveUpwardClosedOn_nerve C P

/-- Global `(N2)` for `nerve C Set.univ`: `nerve C Set.univ` is upward closed. -/
theorem nerve_isNerveUpwardClosed (C : Convex.ClosureSpace X) :
    IsNerveUpwardClosed (nerve C Set.univ) :=
  isNerveUpwardClosedOn_nerve C Set.univ

/-- Relative `(N3)` for `nerve C P`: every `p ∈ P` has `pointFamilyOn P p ∈ nerve C P`. -/
theorem nerve_isNervePointOn (C : Convex.ClosureSpace X) (P : Set X) :
    IsNervePointOn P (nerve C P) :=
  isNervePointOn_nerve C P

/-- Global `(N3)` for `nerve C Set.univ`: every `p : X` has `pointFamily p ∈ nerve C Set.univ`. -/
theorem nerve_isNervePoint (C : Convex.ClosureSpace X) :
    IsNervePoint (nerve C Set.univ) :=
  isNervePoint_iff.mpr fun p ↦ by
    simpa using isNervePointOn_iff.mp (isNervePointOn_nerve C Set.univ) p (Set.mem_univ p)

/-- `(N4)` partition characterization:
`C.HasRadonPartition k P ↔ IsNervePartition P (nerve C P) k`. -/
theorem nerve_hasRadonPartition_iff (C : Convex.ClosureSpace X) (k : ℕ) (P : Set X) :
    C.HasRadonPartition k P ↔ IsNervePartition P (nerve C P) k :=
  hasRadonPartition_iff_isNervePartition C k P

/-- `(N4)` disjoint-family characterization (for `1 ≤ k`):
`C.HasRadonPartition k P ↔ IsNerveDisjoint (nerve C P) k`. -/
theorem nerve_isNerveDisjoint_iff (C : Convex.ClosureSpace X) {k : ℕ} (hk : 1 ≤ k) (P : Set X) :
    C.HasRadonPartition k P ↔ IsNerveDisjoint (nerve C P) k :=
  hasRadonPartition_iff_isNerveDisjoint C hk P

/-- `(N4)` explicit `{P₁, ..., P_k} ∈ nerve C P` characterization (for `1 ≤ k`): `P` admits a
Radon `k`-partition if and only if there exist `k` pairwise disjoint nonempty subsets of `P`
forming a family in `nerve C P`. -/
theorem nerve_hasRadonPartition_iff_exists_disjoint (C : Convex.ClosureSpace X) {k : ℕ}
    (hk : 1 ≤ k) (P : Set X) :
    C.HasRadonPartition k P ↔
      ∃ parts : Fin k → Set X,
        Pairwise (Disjoint on parts) ∧ (∀ i, (parts i).Nonempty) ∧
          Set.range parts ∈ nerve C P := by
  rw [nerve_isNerveDisjoint_iff C hk P, isNerveDisjoint_iff]
  constructor
  · rintro ⟨F, hF, hcard, hdisj⟩
    have hfin := Set.finite_of_encard_eq_coe hcard
    have ht : hfin.toFinset.card = k :=
      Nat.cast_injective (hfin.encard_eq_coe_toFinset_card.symm.trans hcard)
    let e := (hfin.toFinset.equivFinOfCardEq ht).symm
    let parts : Fin k → Set X := fun i ↦ (e i : Set X)
    have hmem : ∀ i, parts i ∈ F := fun i ↦ hfin.mem_toFinset.mp (e i).2
    refine ⟨parts, fun i j hij ↦
      hdisj (hmem i) (hmem j) (fun heq ↦ hij (e.injective (Subtype.ext heq))),
      fun i ↦ ?_, mem_nerve_of_subset hF fun _ ⟨i, hi⟩ ↦ hi ▸ hmem i⟩
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact not_empty_mem_of_mem_nerve hF (hne ▸ hmem i)
  · rintro ⟨parts, hdisj, hne, hrange⟩
    have hinj : Function.Injective parts := fun i j hij ↦ by_contra fun hne_ij ↦ by
      obtain ⟨x, hx⟩ := hne i
      exact Set.disjoint_left.mp (hdisj hne_ij) hx (hij ▸ hx)
    refine ⟨Set.range parts, hrange, ?_, fun _ ⟨i, hi⟩ _ ⟨j, hj⟩ hneq ↦
      hi ▸ hj ▸ hdisj fun hij ↦ hneq (hi ▸ hj ▸ hij ▸ rfl)⟩
    rw [← Set.image_univ, hinj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin]

end NerveCharacterization

section Erratum1Counterexample

private def erratum1Sets : Set (Set (Fin 6)) :=
  {S | (2 ∈ S ∧ 3 ∈ S → 0 ∈ S) ∧ (4 ∈ S ∧ 5 ∈ S → 0 ∈ S) ∧
    (1 ∈ S → S.encard ≤ 3 ∨ S = Set.univ)}

private def erratum1Space : Convex.ClosureSpace (Fin 6) where
  sets := erratum1Sets
  empty_mem := by simp [erratum1Sets]
  univ_mem := by simp [erratum1Sets]
  sInter_mem := by
    intro D hD
    refine ⟨fun ⟨h2, h3⟩ S hSD ↦ (hD hSD).1 ⟨h2 S hSD, h3 S hSD⟩,
      fun ⟨h4, h5⟩ S hSD ↦ (hD hSD).2.1 ⟨h4 S hSD, h5 S hSD⟩, fun h1 ↦ ?_⟩
    by_cases hU : ⋂₀ D = Set.univ
    · exact Or.inr hU
    · have hex : ∃ x : Fin 6, x ∉ ⋂₀ D := by
        by_contra h
        push Not at h
        exact hU (Set.eq_univ_iff_forall.mpr h)
      obtain ⟨x, hx⟩ := hex
      rw [Set.mem_sInter] at hx
      push Not at hx
      obtain ⟨S, hSD, hxS⟩ := hx
      have hSne : S ≠ Set.univ := fun h ↦ hxS (h ▸ Set.mem_univ x)
      have hSle : S.encard ≤ 3 := ((hD hSD).2.2 (h1 S hSD)).resolve_right hSne
      exact Or.inl ((Set.encard_mono (Set.sInter_subset_of_mem hSD)).trans hSle)

private lemma erratum1_mem_sets_of_one_notMem {S : Set (Fin 6)} (h1 : 1 ∉ S) :
    insert 0 S ∈ erratum1Space.sets := by
  refine ⟨fun _ ↦ Set.mem_insert 0 S, fun _ ↦ Set.mem_insert 0 S, fun h ↦ ?_⟩
  rcases h with h01 | h1S
  · exact absurd h01 (by decide)
  · exact absurd h1S h1

private lemma erratum1_hull_subset_insert_zero {S : Set (Fin 6)} (h1 : 1 ∉ S) :
    erratum1Space.hull S ⊆ insert 0 S :=
  erratum1Space.hull_min (Set.subset_insert 0 S) (erratum1_mem_sets_of_one_notMem h1)

private lemma erratum1_singleton_mem (x : Fin 6) : ({x} : Set (Fin 6)) ∈ erratum1Space.sets := by
  refine ⟨fun ⟨h2, h3⟩ ↦ ?_, fun ⟨h4, h5⟩ ↦ ?_, fun _ ↦ Or.inl ?_⟩
  · exfalso; rw [Set.mem_singleton_iff] at h2 h3; exact absurd (h2.trans h3.symm) (by decide)
  · exfalso; rw [Set.mem_singleton_iff] at h4 h5; exact absurd (h4.trans h5.symm) (by decide)
  · rw [Set.encard_singleton]; decide

private lemma erratum1_pair_one_mem (a : Fin 6) :
    ({1, a} : Set (Fin 6)) ∈ erratum1Space.sets := by
  refine ⟨fun ⟨h2, h3⟩ ↦ ?_, fun ⟨h4, h5⟩ ↦ ?_, fun _ ↦ Or.inl ?_⟩
  · exfalso
    rcases h2 with (h12 : (2 : Fin 6) = 1) | (ha2 : (2 : Fin 6) ∈ ({a} : Set (Fin 6))) <;>
      rcases h3 with (h13 : (3 : Fin 6) = 1) | (ha3 : (3 : Fin 6) ∈ ({a} : Set (Fin 6)))
    · exact absurd h12 (by decide)
    · exact absurd h12 (by decide)
    · exact absurd h13 (by decide)
    · rw [Set.mem_singleton_iff] at ha2 ha3
      exact absurd (ha2.trans ha3.symm) (by decide)
  · exfalso
    rcases h4 with (h14 : (4 : Fin 6) = 1) | (ha4 : (4 : Fin 6) ∈ ({a} : Set (Fin 6))) <;>
      rcases h5 with (h15 : (5 : Fin 6) = 1) | (ha5 : (5 : Fin 6) ∈ ({a} : Set (Fin 6)))
    · exact absurd h14 (by decide)
    · exact absurd h14 (by decide)
    · exact absurd h15 (by decide)
    · rw [Set.mem_singleton_iff] at ha4 ha5
      exact absurd (ha4.trans ha5.symm) (by decide)
  · exact (Set.encard_insert_le ({a} : Set (Fin 6)) (1 : Fin 6)).trans
      (by rw [Set.encard_singleton]; decide)

private lemma erratum1_zero_mem_hull_two_three :
    (0 : Fin 6) ∈ erratum1Space.hull ({2, 3} : Set (Fin 6)) := by
  rw [erratum1Space.mem_hull_iff]
  intro A hA hsub
  exact hA.1 ⟨hsub (by simp), hsub (by simp)⟩

private lemma erratum1_zero_mem_hull_four_five :
    (0 : Fin 6) ∈ erratum1Space.hull ({4, 5} : Set (Fin 6)) := by
  rw [erratum1Space.mem_hull_iff]
  intro A hA hsub
  exact hA.2.1 ⟨hsub (by simp), hsub (by simp)⟩

private lemma erratum1_hull_eq_univ_of_one_mem {S : Set (Fin 6)} (h1 : 1 ∈ S)
    (hcard : 4 ≤ S.encard) : erratum1Space.hull S = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  rw [erratum1Space.mem_hull_iff]
  intro A hA hSA
  have h1A : 1 ∈ A := hSA h1
  have hle : 4 ≤ A.encard := hcard.trans (Set.encard_mono hSA)
  have hAuniv : A = Set.univ := (hA.2.2 h1A).resolve_left fun hle3 ↦ by
    have h43 : (4 : ℕ∞) ≤ 3 := hle.trans hle3
    exact absurd h43 (by decide)
  exact hAuniv ▸ Set.mem_univ x

private lemma erratum1_avoid_one_mem :
    ({0, 2, 3, 4, 5} : Set (Fin 6)) ∈ erratum1Space.sets := by
  refine ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun h1 ↦ ?_⟩
  exfalso; revert h1; decide

private lemma erratum1_radonTwo : erratum1Space.radonNumber 2 = 5 := by
  rw [show (5 : ℕ∞) = ((5 : ℕ) : ℕ∞) from rfl,
    erratum1Space.radonNumber_eq_coe_iff (by decide : 1 ≤ 2) (by decide : 1 ≤ 5)]
  refine ⟨fun P hP ↦ ?_, ⟨{0, 1, 2, 4}, by decide, ?_⟩⟩
  · rw [erratum1Space.hasRadonPartition_two_iff]
    by_cases h1 : (1 : Fin 6) ∈ P
    · have hcard2 : 1 < P.card := by omega
      obtain ⟨x, hxP, hx1⟩ := Finset.exists_mem_ne hcard2 1
      refine ⟨{x}, ((P.erase x : Finset (Fin 6)) : Set (Fin 6)), ?_, ?_, x, ?_, ?_⟩
      · ext y
        simp only [Set.mem_union, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_erase]
        exact ⟨fun h ↦ h.elim (fun hy ↦ hy ▸ hxP) And.right,
          fun hy ↦ (eq_or_ne y x).imp id (fun hne ↦ ⟨hne, hy⟩)⟩
      · rw [Set.disjoint_singleton_left]; simp
      · exact erratum1Space.subset_hull {x} rfl
      · have h1B : (1 : Fin 6) ∈ ((P.erase x : Finset (Fin 6)) : Set (Fin 6)) := by
          simp [hx1.symm, h1]
        have hBcard : ((P.erase x : Finset (Fin 6)) : Set (Fin 6)).encard = 4 := by
          rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem hxP, hP]
          decide
        rw [erratum1_hull_eq_univ_of_one_mem h1B hBcard.ge]
        exact Set.mem_univ x
    · have hsub : P ⊆ ({0, 2, 3, 4, 5} : Finset (Fin 6)) := fun x hx ↦ by
        have hx1 : x ≠ 1 := fun heq ↦ h1 (heq ▸ hx)
        fin_cases x <;> simp_all
      have hPeq : P = ({0, 2, 3, 4, 5} : Finset (Fin 6)) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hP]; decide)
      refine ⟨{0}, {2, 3, 4, 5}, ?_, Set.disjoint_singleton_left.mpr (by decide), 0,
        erratum1Space.subset_hull {0} rfl, ?_⟩
      · rw [hPeq]; ext y; fin_cases y <;> simp
      · refine erratum1Space.hull_mono (fun y hy ↦ ?_) erratum1_zero_mem_hull_two_three
        rcases hy with rfl | rfl <;> simp
  · rw [erratum1Space.hasRadonPartition_two_iff]
    rintro ⟨A, B, hunion, hdisj, x, hxA, hxB⟩
    have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
      rw [h, erratum1Space.hull_empty] at hxA; exact hxA
    have hBne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
      rw [h, erratum1Space.hull_empty] at hxB; exact hxB
    have hclosed : ∀ S : Set (Fin 6), S ⊂ (({0, 1, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) →
        S ∈ erratum1Space.sets := fun S hS ↦ by
      have hsub := hS.1
      have hlt : S.encard < (({0, 1, 2, 4} : Finset (Fin 6)) : Set (Fin 6)).encard :=
        ((Finset.finite_toSet _).subset hsub).encard_lt_encard hS
      rw [Set.encard_coe_eq_coe_finsetCard,
        show ({0, 1, 2, 4} : Finset (Fin 6)).card = 4 by decide] at hlt
      have h3not : (3 : Fin 6) ∉ S := fun h3 ↦ by
        have := hsub h3; revert this; decide
      have h5not : (5 : Fin 6) ∉ S := fun h5 ↦ by
        have := hsub h5; revert this; decide
      refine ⟨fun ⟨_, h3⟩ ↦ absurd h3 h3not, fun ⟨_, h5⟩ ↦ absurd h5 h5not, fun _ ↦ Or.inl ?_⟩
      exact Order.le_of_lt_add_one hlt
    have hAsub : A ⊂ (({0, 1, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
      refine ssubset_iff_subset_ne.mpr ⟨hunion ▸ Set.subset_union_left, fun hAe ↦ ?_⟩
      obtain ⟨b, hb⟩ := hBne
      exact Set.disjoint_right.mp hdisj hb (hAe ▸ (hunion ▸ Or.inr hb))
    have hBsub : B ⊂ (({0, 1, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) := by
      refine ssubset_iff_subset_ne.mpr ⟨hunion ▸ Set.subset_union_right, fun hBe ↦ ?_⟩
      obtain ⟨a, ha⟩ := hAne
      exact Set.disjoint_left.mp hdisj ha (hBe ▸ (hunion ▸ Or.inl ha))
    rw [erratum1Space.hull_eq_self_iff.mpr (hclosed A hAsub)] at hxA
    rw [erratum1Space.hull_eq_self_iff.mpr (hclosed B hBsub)] at hxB
    exact Set.disjoint_left.mp hdisj hxA hxB

private lemma erratum1_radonThree : erratum1Space.radonNumber 3 = 6 := by
  rw [show (6 : ℕ∞) = ((6 : ℕ) : ℕ∞) from rfl,
    erratum1Space.radonNumber_eq_coe_iff (by decide : 1 ≤ 3) (by decide : 1 ≤ 6)]
  refine ⟨fun P hP ↦ ?_, ⟨{1, 2, 3, 4, 5}, by decide, ?_⟩⟩
  · rw [erratum1Space.hasRadonPartition_iff]
    have hPun : (P : Set (Fin 6)) = Set.univ := by
      have : P = Finset.univ := Finset.eq_univ_of_card P (by simpa using hP)
      simp [this]
    let parts : Fin 3 → Set (Fin 6) := ![{0, 1}, {2, 3}, {4, 5}]
    refine ⟨parts, ?_, ?_, 0, Set.mem_iInter.mpr fun i ↦ ?_⟩
    · intro i j hij
      dsimp only [Function.onFun, parts]
      fin_cases i <;> fin_cases j <;> simp_all
    · rw [hPun]; ext x; fin_cases x <;> simp [parts, Fin.exists_fin_succ]
    · fin_cases i
      · exact erratum1Space.subset_hull {0, 1} (by simp)
      · exact erratum1_zero_mem_hull_two_three
      · exact erratum1_zero_mem_hull_four_five
  · rw [erratum1Space.hasRadonPartition_iff]
    rintro ⟨parts, hdisj, hunion, hinter⟩
    obtain ⟨x, hx⟩ := hinter
    have hne : ∀ i : Fin 3, (parts i).Nonempty :=
      fun i ↦ Convex.ClosureSpace.HasRadonPartition.nonempty_part ⟨x, hx⟩ i
    have h0not : ∀ i : Fin 3, (0 : Fin 6) ∉ parts i := fun i h0 ↦ by
      have h0mem : (0 : Fin 6) ∈ (({1, 2, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) :=
        hunion ▸ Set.mem_iUnion.mpr ⟨i, h0⟩
      revert h0mem; decide
    have hx_eq0 : x = 0 := by
      have hex : ∃ i₁ i₂ : Fin 3, i₁ ≠ i₂ ∧ (1 : Fin 6) ∉ parts i₁ ∧ (1 : Fin 6) ∉ parts i₂ := by
        by_cases h0 : (1 : Fin 6) ∈ parts 0
        · refine ⟨1, 2, by decide, fun h1 ↦ Set.disjoint_left.mp (hdisj (by decide)) h0 h1,
            fun h2 ↦ Set.disjoint_left.mp (hdisj (by decide)) h0 h2⟩
        · by_cases h1 : (1 : Fin 6) ∈ parts 1
          · exact ⟨0, 2, by decide, h0, fun h2 ↦ Set.disjoint_left.mp (hdisj (by decide)) h1 h2⟩
          · exact ⟨0, 1, by decide, h0, h1⟩
      obtain ⟨i₁, i₂, hi, h1_1, h1_2⟩ := hex
      have hx1 : x ∈ insert (0 : Fin 6) (parts i₁) :=
        erratum1_hull_subset_insert_zero h1_1 (Set.mem_iInter.mp hx i₁)
      have hx2 : x ∈ insert (0 : Fin 6) (parts i₂) :=
        erratum1_hull_subset_insert_zero h1_2 (Set.mem_iInter.mp hx i₂)
      rcases hx1 with rfl | hxi₁
      · rfl
      · rcases hx2 with rfl | hxi₂
        · rfl
        · exact absurd hxi₂ (Set.disjoint_left.mp (hdisj hi) hxi₁)
    subst hx_eq0
    have hcard_le : ∀ i : Fin 3, (parts i).encard ≤ 3 := fun i ↦ by
      have hsub_all : ∀ j : Fin 3, parts j ⊆ (({1, 2, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) :=
        fun j ↦ hunion ▸ Set.subset_iUnion parts j
      have hfin : ∀ j : Fin 3, (parts j).Finite :=
        fun j ↦ (Finset.finite_toSet _).subset (hsub_all j)
      have hsum :
          (hfin 0).toFinset.card + (hfin 1).toFinset.card + (hfin 2).toFinset.card ≤ 5 := by
        have hdisj01 : Disjoint (hfin 0).toFinset (hfin 1).toFinset := by
          rw [← Finset.disjoint_coe]; simp [hdisj (by decide : (0 : Fin 3) ≠ 1)]
        have hdisj012 : Disjoint ((hfin 0).toFinset ∪ (hfin 1).toFinset) (hfin 2).toFinset := by
          rw [← Finset.disjoint_coe, Finset.coe_union, Set.Finite.coe_toFinset,
            Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
          exact Disjoint.union_left (hdisj (by decide)) (hdisj (by decide))
        have hsubU : (hfin 0).toFinset ∪ (hfin 1).toFinset ∪ (hfin 2).toFinset ⊆
            ({1, 2, 3, 4, 5} : Finset (Fin 6)) := by
          rw [← Finset.coe_subset, Finset.coe_union, Finset.coe_union,
            Set.Finite.coe_toFinset, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset]
          exact Set.union_subset (Set.union_subset (hsub_all 0) (hsub_all 1)) (hsub_all 2)
        have hcardU := Finset.card_le_card hsubU
        rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
          show ({1, 2, 3, 4, 5} : Finset (Fin 6)).card = 5 by decide] at hcardU
        exact hcardU
      have hpos : ∀ j : Fin 3, 1 ≤ (hfin j).toFinset.card := fun j ↦
        let ⟨y, hy⟩ := hne j
        Finset.card_pos.mpr ⟨y, (hfin j).mem_toFinset.mpr hy⟩
      have hc0 := hpos 0; have hc1 := hpos 1; have hc2 := hpos 2
      rw [(hfin i).encard_eq_coe_toFinset_card, show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl,
        Nat.cast_le]
      fin_cases i <;> omega
    have hnot_closed : ∀ i : Fin 3,
        (2 ∈ parts i ∧ 3 ∈ parts i) ∨ (4 ∈ parts i ∧ 5 ∈ parts i) := fun i ↦ by
      by_contra hnot
      push Not at hnot
      have hmem : parts i ∈ erratum1Space.sets :=
        ⟨fun h23 ↦ absurd h23.2 (hnot.1 h23.1),
          fun h45 ↦ absurd h45.2 (hnot.2 h45.1), fun _ ↦ Or.inl (hcard_le i)⟩
      have h0hull : (0 : Fin 6) ∈ erratum1Space.hull (parts i) := Set.mem_iInter.mp hx i
      rw [erratum1Space.hull_eq_self_iff.mpr hmem] at h0hull
      exact h0not i h0hull
    rcases hnot_closed 0 with ⟨h02, _⟩ | ⟨h04, _⟩ <;>
      rcases hnot_closed 1 with ⟨h12, _⟩ | ⟨h14, _⟩ <;>
      rcases hnot_closed 2 with ⟨h22, _⟩ | ⟨h24, _⟩
    · exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1)) h02 h12
    · exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1)) h02 h12
    · exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 2)) h02 h22
    · exact Set.disjoint_left.mp (hdisj (by decide : (1 : Fin 3) ≠ 2)) h14 h24
    · exact Set.disjoint_left.mp (hdisj (by decide : (1 : Fin 3) ≠ 2)) h12 h22
    · exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 2)) h04 h24
    · exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1)) h04 h14
    · exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 3) ≠ 1)) h04 h14

/-- **Counterexample to Proposition 6, property `(N5)` for `t = 3`**: there is an explicit closure
space `C` on `Fin 6` with `C.radonNumber 2 = 5` and `C.radonNumber 3 = 6` whose nerve violates
`IsNerveInterUnion (nerve C Set.univ) 3 6`. -/
theorem not_isNerveInterUnion_three_counterexample :
    ∃ (C : Convex.ClosureSpace (Fin 6)),
      C.radonNumber 2 = 5 ∧ C.radonNumber 3 = 6 ∧
        ¬ IsNerveInterUnion (nerve C Set.univ) 3 6 := by
  classical
  refine ⟨erratum1Space, erratum1_radonTwo, erratum1_radonThree, fun hN5 ↦ ?_⟩
  let F₀ : Set (Set (Fin 6)) := pointFamily 1 \ {{1}}
  let Fs : Fin 6 → Set (Set (Fin 6)) := fun i ↦ if i = 0 then F₀ else pointFamily i
  have hFs_inj : Function.Injective Fs := by
    intro i j hij
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · exact hi0.trans hj0.symm
    · exfalso
      by_cases hj1 : j = 1
      · subst hj1
        have hmem : ({1} : Set (Fin 6)) ∈ Fs 1 := by simp [Fs, mem_pointFamily_iff]
        rw [← hij] at hmem
        simp only [Fs, hi0, ↓reduceIte, F₀, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
        exact hmem.2 trivial
      · have hmem : ({j} : Set (Fin 6)) ∈ Fs j := by simp [Fs, hj0, mem_pointFamily_iff]
        rw [← hij] at hmem
        simp only [Fs, hi0, ↓reduceIte, Set.mem_sdiff, F₀, mem_pointFamily_iff,
          Set.mem_singleton_iff] at hmem
        exact hj1 hmem.1.symm
    · exfalso
      by_cases hi1 : i = 1
      · subst hi1
        have hmem : ({1} : Set (Fin 6)) ∈ Fs 1 := by simp [Fs, mem_pointFamily_iff]
        rw [hij] at hmem
        simp only [Fs, hj0, ↓reduceIte, F₀, Set.mem_sdiff, Set.mem_singleton_iff] at hmem
        exact hmem.2 trivial
      · have hmem : ({i} : Set (Fin 6)) ∈ Fs i := by simp [Fs, hi0, mem_pointFamily_iff]
        rw [hij] at hmem
        simp only [Fs, hj0, ↓reduceIte, Set.mem_sdiff, F₀, mem_pointFamily_iff,
          Set.mem_singleton_iff] at hmem
        exact hi1 hmem.1.symm
    · simp only [Fs, hi0, hj0, ↓reduceIte] at hij
      exact pointFamily_injective hij
  let 𝔉 : Finset (Set (Set (Fin 6))) := Finset.univ.image Fs
  have h𝔉_card : 𝔉.card = 6 := by
    rw [Finset.card_image_of_injective _ hFs_inj, Finset.card_fin]
  have h𝔉_sub : (𝔉 : Set (Set (Set (Fin 6)))) ⊆ nerve erratum1Space Set.univ := by
    rintro F hF
    rw [Finset.mem_coe, Finset.mem_image] at hF
    obtain ⟨i, -, rfl⟩ := hF
    by_cases hi : i = 0
    · subst hi
      exact mem_nerve_of_subset (isNervePoint_iff.mp (nerve_isNervePoint erratum1Space) 1)
        (fun S hS ↦ hS.1)
    · simpa [Fs, hi] using isNervePoint_iff.mp (nerve_isNervePoint erratum1Space) i
  obtain ⟨parts, hdisj, hunion, hne, hmem⟩ := isNerveInterUnion_iff.mp hN5 𝔉 h𝔉_card h𝔉_sub
  obtain ⟨x, hx⟩ := ((mem_nerve_iff _ _ _).mp hmem).2
  let I : Fin 3 → Finset (Fin 6) := fun j ↦ Finset.univ.filter fun i ↦ Fs i ∈ parts j
  have hI_disj : Pairwise (Disjoint on I) := by
    intro a b hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hia hib
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hia hib
    exact Set.disjoint_left.mp (hdisj hab) hia hib
  have hI_cover : ∀ i : Fin 6, ∃ j : Fin 3, i ∈ I j := fun i ↦ by
    have hi𝔉 : Fs i ∈ (𝔉 : Set (Set (Set (Fin 6)))) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem Fs (Finset.mem_univ i))
    rw [← hunion, Set.mem_iUnion] at hi𝔉
    obtain ⟨j, hj⟩ := hi𝔉
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩⟩
  have hI_ne : ∀ j : Fin 3, (I j).Nonempty := fun j ↦ by
    obtain ⟨F, hFj⟩ := hne j
    have hF𝔉 : F ∈ (𝔉 : Set (Set (Set (Fin 6)))) := hunion ▸ Set.mem_iUnion.mpr ⟨j, hFj⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF𝔉)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hFj⟩⟩
  have hx_ne1 : x ≠ 1 := by
    obtain ⟨j₀, hj₀⟩ := hI_cover 0
    obtain ⟨j₁, hj₁⟩ := hI_cover 1
    have hex_j : ∃ j₂ : Fin 3, j₂ ≠ j₀ ∧ j₂ ≠ j₁ := by
      fin_cases j₀ <;> fin_cases j₁ <;>
        first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ |
          exact ⟨2, by decide, by decide⟩
    obtain ⟨j₂, hj20, hj21⟩ := hex_j
    have h0not : (0 : Fin 6) ∉ I j₂ :=
      fun h0 ↦ Finset.disjoint_left.mp (hI_disj hj20) h0 hj₀
    have h1not : (1 : Fin 6) ∉ I j₂ :=
      fun h1 ↦ Finset.disjoint_left.mp (hI_disj hj21) h1 hj₁
    let Q₂ : Set (Fin 6) := (I j₂ : Set (Fin 6))
    have hQ₂_mem : Q₂ ∈ ⋂₀ parts j₂ := by
      intro F hF
      have hF𝔉 : F ∈ (𝔉 : Set (Set (Set (Fin 6)))) := hunion ▸ Set.mem_iUnion.mpr ⟨j₂, hF⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF𝔉)
      have hi_mem : i ∈ I j₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hF⟩
      have hi0 : i ≠ 0 := fun h ↦ h0not (h ▸ hi_mem)
      simp only [Fs, hi0, ↓reduceIte, mem_pointFamily_iff]
      exact Finset.mem_coe.mpr hi_mem
    have hQ₂_sub : Q₂ ⊆ ({0, 2, 3, 4, 5} : Set (Fin 6)) := fun i hi ↦ by
      have hi1 : i ≠ 1 := fun h ↦ h1not (h ▸ hi)
      fin_cases i <;> simp_all
    have hxQ₂ := Set.mem_iInter₂.mp hx Q₂ (Set.mem_iUnion.mpr ⟨j₂, hQ₂_mem⟩)
    have hsub_avoid : erratum1Space.hull Q₂ ⊆ ({0, 2, 3, 4, 5} : Set (Fin 6)) :=
      erratum1Space.hull_min hQ₂_sub erratum1_avoid_one_mem
    intro h1
    have h1mem := h1 ▸ hsub_avoid hxQ₂
    revert h1mem; decide
  have hI_has_ge2 : ∀ j : Fin 3, ∃ i ∈ I j, 2 ≤ i.1 := fun j ↦ by
    by_contra hnot
    push Not at hnot
    have hI_sub01 : ∀ i ∈ I j, i = 0 ∨ i = 1 := fun i hi ↦ by
      have hlt := hnot i hi
      fin_cases i <;> omega
    by_cases h0mem : (0 : Fin 6) ∈ I j
    · have hmem1k : ∀ k : Fin 6, k ≠ 1 → ({1, k} : Set (Fin 6)) ∈ ⋂₀ parts j :=
        fun k hk F hF ↦ by
          have hF𝔉 : F ∈ (𝔉 : Set (Set (Set (Fin 6)))) := hunion ▸ Set.mem_iUnion.mpr ⟨j, hF⟩
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF𝔉)
          rcases hI_sub01 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hF⟩) with rfl | rfl
          · refine ⟨by simp [mem_pointFamily_iff], fun h1k ↦ hk ?_⟩
            exact Set.mem_singleton_iff.mp (h1k ▸ Set.mem_insert_of_mem 1 rfl)
          · simp [Fs, mem_pointFamily_iff]
      have hx12 := Set.mem_iInter₂.mp hx {1, 2} (Set.mem_iUnion.mpr ⟨j, hmem1k 2 (by decide)⟩)
      have hx13 := Set.mem_iInter₂.mp hx {1, 3} (Set.mem_iUnion.mpr ⟨j, hmem1k 3 (by decide)⟩)
      rw [erratum1Space.hull_eq_self_iff.mpr (erratum1_pair_one_mem 2)] at hx12
      rw [erratum1Space.hull_eq_self_iff.mpr (erratum1_pair_one_mem 3)] at hx13
      rcases hx12 with hx1 | hx2
      · exact hx_ne1 hx1
      · rcases hx13 with hx1 | hx3
        · exact hx_ne1 hx1
        · rw [hx2] at hx3; revert hx3; decide
    · obtain ⟨i₀, hi₀⟩ := hI_ne j
      have hi₀_eq : i₀ = 1 := (hI_sub01 i₀ hi₀).resolve_left (fun h ↦ h0mem (h ▸ hi₀))
      have h1mem_I : (1 : Fin 6) ∈ I j := hi₀_eq ▸ hi₀
      have h1_parts : Fs 1 ∈ parts j := (Finset.mem_filter.mp h1mem_I).2
      have hmem1 : ({1} : Set (Fin 6)) ∈ ⋂₀ parts j := by
        intro F hF
        have hF𝔉 : F ∈ (𝔉 : Set (Set (Set (Fin 6)))) := hunion ▸ Set.mem_iUnion.mpr ⟨j, hF⟩
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF𝔉)
        have hi_mem : i ∈ I j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hF⟩
        have hi1 : i = 1 := (hI_sub01 i hi_mem).resolve_left (fun h ↦ h0mem (h ▸ hi_mem))
        subst hi1; simp [Fs, mem_pointFamily_iff]
      have hx1 := Set.mem_iInter₂.mp hx {1} (Set.mem_iUnion.mpr ⟨j, hmem1⟩)
      rw [erratum1Space.hull_eq_self_iff.mpr (erratum1_singleton_mem 1)] at hx1
      exact hx_ne1 hx1
  let K : Fin 3 → Finset (Fin 6) := fun j ↦ I j ∩ ({2, 3, 4, 5} : Finset (Fin 6))
  have hK_pos : ∀ j : Fin 3, 1 ≤ (K j).card := fun j ↦ by
    obtain ⟨i, hi, hi2⟩ := hI_has_ge2 j
    refine Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hi, ?_⟩⟩
    fin_cases i <;> simp_all
  have hK_disj : Pairwise (Disjoint on K) :=
    fun a b hab ↦ (hI_disj hab).mono Finset.inter_subset_left Finset.inter_subset_left
  have hK_sum : (K 0).card + (K 1).card + (K 2).card ≤ 4 := by
    have hdisj012 : Disjoint (K 0 ∪ K 1) (K 2) := Finset.disjoint_union_left.mpr
      ⟨hK_disj (by decide : (0 : Fin 3) ≠ 2), hK_disj (by decide : (1 : Fin 3) ≠ 2)⟩
    have hsub : K 0 ∪ K 1 ∪ K 2 ⊆ ({2, 3, 4, 5} : Finset (Fin 6)) :=
      Finset.union_subset
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        Finset.inter_subset_right
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj012,
      Finset.card_union_of_disjoint (hK_disj (by decide : (0 : Fin 3) ≠ 1)),
      show ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 by decide] at hle
    exact hle
  have hex_two : ∃ j₀ j₁ : Fin 3, j₀ ≠ j₁ ∧ (K j₀).card = 1 ∧ (K j₁).card = 1 := by
    have h0 := hK_pos 0; have h1 := hK_pos 1; have h2 := hK_pos 2
    by_cases hc0 : (K 0).card = 1
    · by_cases hc1 : (K 1).card = 1
      · exact ⟨0, 1, by decide, hc0, hc1⟩
      · exact ⟨0, 2, by decide, hc0, by omega⟩
    · exact ⟨1, 2, by decide, by omega, by omega⟩
  obtain ⟨j₀, j₁, hj01, hK0, hK1⟩ := hex_two
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hK0
  obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp hK1
  have ha_ne : a₀ ≠ a₁ := fun heq ↦ by
    have h0 : a₀ ∈ K j₀ := ha₀ ▸ Finset.mem_singleton_self a₀
    have h1 : a₀ ∈ K j₁ := heq ▸ ha₁ ▸ Finset.mem_singleton_self a₁
    exact Finset.disjoint_left.mp (hK_disj hj01) h0 h1
  have hmem_pair : ∀ j : Fin 3, ∀ a : Fin 6, K j = {a} →
      ({1, a} : Set (Fin 6)) ∈ ⋂₀ parts j := fun j a ha F hF ↦ by
    have hF𝔉 : F ∈ (𝔉 : Set (Set (Set (Fin 6)))) := hunion ▸ Set.mem_iUnion.mpr ⟨j, hF⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF𝔉)
    have hi_mem : i ∈ I j := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hF⟩
    have ha_mem : a ∈ K j := ha ▸ Finset.mem_singleton_self a
    have ha_ge2 : a ≠ 1 := by
      have := (Finset.mem_inter.mp ha_mem).2
      intro h1; rw [h1] at this; revert this; decide
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨by simp [mem_pointFamily_iff], fun h1a ↦ ?_⟩
      have ha1 : a ∈ ({1} : Set (Fin 6)) := h1a ▸ Set.mem_insert_of_mem 1 rfl
      exact ha_ge2 (Set.mem_singleton_iff.mp ha1)
    · by_cases hi1 : i = 1
      · subst hi1; simp [Fs, mem_pointFamily_iff]
      · have hiK : i ∈ K j := Finset.mem_inter.mpr ⟨hi_mem, by fin_cases i <;> simp_all⟩
        rw [ha, Finset.mem_singleton] at hiK
        subst hiK
        simp [Fs, hi0, mem_pointFamily_iff]
  have hx_a0 := Set.mem_iInter₂.mp hx {1, a₀} (Set.mem_iUnion.mpr ⟨j₀, hmem_pair j₀ a₀ ha₀⟩)
  have hx_a1 := Set.mem_iInter₂.mp hx {1, a₁} (Set.mem_iUnion.mpr ⟨j₁, hmem_pair j₁ a₁ ha₁⟩)
  rw [erratum1Space.hull_eq_self_iff.mpr (erratum1_pair_one_mem a₀)] at hx_a0
  rw [erratum1Space.hull_eq_self_iff.mpr (erratum1_pair_one_mem a₁)] at hx_a1
  rcases hx_a0 with hx1 | hxa0
  · exact hx_ne1 hx1
  · rcases hx_a1 with hx1 | hxa1
    · exact hx_ne1 hx1
    · exact ha_ne (hxa0.symm.trans hxa1)

end Erratum1Counterexample

section Erratum1Repairs

/-- **Proposition 6, property `(N5)` sharp repair (general `t ≥ 1`, injective witnesses)**:
whenever a finite family `𝔉 ⊆ nerve C P` of cardinality `r` admits an injective witness map
`q : Set (Set X) → X` with `q F ∈ ⋂ S ∈ F, C.hull S` for all `F ∈ 𝔉`, and `C.radonNumber t ≤ r`,
`(N5)` holds for `𝔉`. -/
theorem nerve_isNerveInterUnion_of_injective {X : Type*} (C : Convex.ClosureSpace X)
    (P : Set X) {t r : ℕ} (ht : 1 ≤ t) (hr : C.radonNumber t ≤ (r : ℕ∞))
    (𝔉 : Finset (Set (Set X))) (hcard : 𝔉.card = r)
    (hsub : (𝔉 : Set (Set (Set X))) ⊆ nerve C P)
    (q : Set (Set X) → X) (hq_inj : Set.InjOn q (𝔉 : Set (Set (Set X))))
    (hq_mem : ∀ F ∈ 𝔉, q F ∈ ⋂ S ∈ F, C.hull S) :
    ∃ parts : Fin t → Set (Set (Set X)), Pairwise (Disjoint on parts) ∧
      (⋃ i, parts i) = (𝔉 : Set (Set (Set X))) ∧ (∀ i, (parts i).Nonempty) ∧
        (⋃ i, ⋂₀ parts i) ∈ nerve C P := by
  classical
  let Q : Finset X := 𝔉.image q
  have hQcard : Q.card = r := (Finset.card_image_of_injOn hq_inj).trans hcard
  have hRad : C.HasRadonPartition t (Q : Set X) :=
    (C.radonNumber_le_iff_finset ht).mp hr Q hQcard.ge
  obtain ⟨qparts, hqdisj, hqunion, p, hp⟩ := C.hasRadonPartition_iff.mp hRad
  let parts : Fin t → Set (Set (Set X)) := fun i ↦ {F ∈ (𝔉 : Set (Set (Set X))) | q F ∈ qparts i}
  refine ⟨parts, fun i j hij ↦ Set.disjoint_left.mpr fun F hFi hFj ↦
    Set.disjoint_left.mp (hqdisj hij) hFi.2 hFj.2, ?_, fun i ↦ ?_, ?_⟩
  · ext F
    simp only [parts, Set.mem_iUnion, Finset.mem_coe]
    refine ⟨fun ⟨_, hF, _⟩ ↦ hF, fun hF ↦ ?_⟩
    have hqF : q F ∈ (Q : Set X) := Finset.mem_coe.mpr (Finset.mem_image_of_mem q hF)
    rw [← hqunion, Set.mem_iUnion] at hqF
    obtain ⟨i, hi⟩ := hqF
    exact ⟨i, hF, hi⟩
  · obtain ⟨y, hy⟩ := Convex.ClosureSpace.HasRadonPartition.nonempty_part ⟨p, hp⟩ i
    have hyQ : y ∈ (Q : Set X) := hqunion ▸ Set.mem_iUnion.mpr ⟨i, hy⟩
    obtain ⟨F, hF, hqF⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyQ)
    exact ⟨F, hF, hqF.symm ▸ hy⟩
  · rw [mem_nerve_iff]
    refine ⟨fun S hS ↦ ?_, p, Set.mem_iInter₂.mpr fun S hS ↦ ?_⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hS
      obtain ⟨y, hy⟩ := Convex.ClosureSpace.HasRadonPartition.nonempty_part ⟨p, hp⟩ i
      have hyQ : y ∈ (Q : Set X) := hqunion ▸ Set.mem_iUnion.mpr ⟨i, hy⟩
      obtain ⟨F, hF, hqF⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyQ)
      exact ((mem_nerve_iff C P F).mp (hsub hF)).1 S (hi F ⟨hF, hqF.symm ▸ hy⟩)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hS
      have hq_sub : qparts i ⊆ C.hull S := fun y hy ↦ by
        have hyQ : y ∈ (Q : Set X) := hqunion ▸ Set.mem_iUnion.mpr ⟨i, hy⟩
        obtain ⟨F, hF, hqF⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hyQ)
        have hSF : S ∈ F := hi F ⟨hF, hqF.symm ▸ hy⟩
        exact hqF ▸ Set.mem_iInter₂.mp (hq_mem F hF) S hSF
      exact C.hull_min hq_sub (C.hull_mem S) (Set.mem_iInter.mp hp i)

/-- **Proposition 6, property `(N5)` sharp repair (`t = 2`, unconditional)**: whenever
`C.radonNumber 2 ≤ r`, `IsNerveInterUnion (nerve C P) 2 r` holds unconditionally, even when witness
points collide. -/
theorem nerve_isNerveInterUnion_two {X : Type*} (C : Convex.ClosureSpace X) (P : Set X) {r : ℕ}
    (hr : C.radonNumber 2 ≤ (r : ℕ∞)) : IsNerveInterUnion (nerve C P) 2 r := by
  classical
  rw [isNerveInterUnion_iff]
  intro 𝔉 hcard hsub
  have hr1 : 1 ≤ r := by
    have h1 := (C.one_le_radonNumber (by decide : 1 ≤ 2)).trans hr
    exact Nat.cast_le.mp h1
  have h𝔉_ne : 𝔉.Nonempty := Finset.card_pos.mp (by omega)
  let q : Set (Set X) → X := fun F ↦
    if hF : F ∈ 𝔉 then ((mem_nerve_iff C P F).mp (hsub hF)).2.some
    else ((mem_nerve_iff C P h𝔉_ne.choose).mp (hsub h𝔉_ne.choose_spec)).2.some
  have hq_mem : ∀ F ∈ 𝔉, q F ∈ ⋂ S ∈ F, C.hull S := fun F hF ↦ by
    simp only [q, hF, ↓reduceDIte]
    exact ((mem_nerve_iff C P F).mp (hsub hF)).2.some_mem
  by_cases hinj : Set.InjOn q (𝔉 : Set (Set (Set X)))
  · exact nerve_isNerveInterUnion_of_injective C P (by decide : 1 ≤ 2) hr 𝔉 hcard hsub q hinj
      hq_mem
  · simp only [Set.InjOn] at hinj
    push Not at hinj
    obtain ⟨F₁, hF₁, F₂, hF₂, hqeq, hFne⟩ := hinj
    let parts : Fin 2 → Set (Set (Set X)) :=
      fun i ↦ if i = 0 then {F₁} else (𝔉 : Set (Set (Set X))) \ {F₁}
    refine ⟨parts, fun i j hij ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact Set.disjoint_singleton_left.mpr fun h ↦ h.2 rfl
      · exact Set.disjoint_singleton_right.mpr fun h ↦ h.2 rfl
      · exact absurd rfl hij
    · ext F
      simp only [parts, Set.mem_iUnion, Fin.exists_fin_two, ite_true,
        show (1 : Fin 2) ≠ 0 by decide, ite_false, Set.mem_singleton_iff, Set.mem_sdiff,
        Finset.mem_coe]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ hF₁) And.left,
        fun hF ↦ (eq_or_ne F F₁).imp id (fun hne ↦ ⟨hF, hne⟩)⟩
    · fin_cases i
      · exact ⟨F₁, by simp [parts]⟩
      · exact ⟨F₂, by simp [parts, Finset.mem_coe.mpr hF₂, hFne.symm]⟩
    · rw [mem_nerve_iff]
      refine ⟨fun S hS ↦ ?_, q F₁, Set.mem_iInter₂.mpr fun S hS ↦ ?_⟩
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hS
        fin_cases i
        · exact ((mem_nerve_iff C P F₁).mp (hsub hF₁)).1 S (hi F₁ (by simp [parts]))
        · exact ((mem_nerve_iff C P F₂).mp (hsub hF₂)).1 S
            (hi F₂ (by simp [parts, Finset.mem_coe.mpr hF₂, hFne.symm]))
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hS
        fin_cases i
        · exact Set.mem_iInter₂.mp (hq_mem F₁ hF₁) S (hi F₁ (by simp [parts]))
        · rw [hqeq]
          exact Set.mem_iInter₂.mp (hq_mem F₂ hF₂) S
            (hi F₂ (by simp [parts, Finset.mem_coe.mpr hF₂, hFne.symm]))

end Erratum1Repairs

section NerveToSpace

/-- **Lemma 7 auxiliary**: no pullback of a closure space nerve can equal `Set.univ`,
because `{∅}` belongs to `Set.univ` whereas every `nerve C P` is proper. -/
theorem not_pullbackNerve_eq_univ {P : Type*} {X : Type*} (C : Convex.ClosureSpace X)
    (φ : P → X) : pullbackNerve φ (nerve C (Set.range φ)) ≠ Set.univ := fun heq ↦ by
  have hmem : ({∅} : Set (Set P)) ∈ pullbackNerve φ (nerve C (Set.range φ)) := by
    rw [heq]; exact Set.mem_univ _
  exact isNerveProper_iff.mp (isNerveProper_pullbackNerve φ (isNerveProper_nerve C (Set.range φ)))
    _ hmem rfl

/-- **Counterexample to unguarded Lemma 7 (`eckhoff.tex:270-274`)**: Lemma 7 fails without the
properness hypothesis `IsNerveProper 𝒩`: on `P = Unit`, `𝒩 = Set.univ` satisfies `(N1)`, `(N2)`,
and `(N3)`, yet no closure space `(X, C)` and embedding `φ : Unit ↪ X` realize `𝒩`. -/
theorem not_nervetospace_without_empty_guard :
    let 𝒩 : Set (Set (Set Unit)) := Set.univ
    IsNerveDownset 𝒩 ∧ IsNerveUpwardClosed 𝒩 ∧ IsNervePoint 𝒩 ∧
      ¬ ∃ (X : Type*) (C : Convex.ClosureSpace X) (φ : Unit ↪ X),
        pullbackNerve φ (nerve C (Set.range φ)) = 𝒩 := by
  refine ⟨isNerveDownset_iff.mpr fun _ _ _ _ ↦ Set.mem_univ _,
    isNerveUpwardClosed_iff.mpr fun _ _ ↦ Set.mem_univ _,
    isNervePoint_iff.mpr fun _ ↦ Set.mem_univ _, ?_⟩
  rintro ⟨X, C, φ, h⟩
  exact not_pullbackNerve_eq_univ C φ h

/-- Ground type for the nerve-to-space construction (`eckhoff.tex:275-302`): families `F ∈ 𝒩`. -/
abbrev nerveSpaceType {P : Type*} (𝒩 : Set (Set (Set P))) : Type _ :=
  {F : Set (Set P) // F ∈ 𝒩}

/-- When `𝒩` satisfies `(N2)` but fails `IsNerveProper 𝒩`, `Set.univ ∈ 𝒩` so the naive family
`C(F) = {F' ∈ 𝒩 | F ⊆ F'}` fails `∅ ∈ sets`. -/
theorem not_empty_mem_nerveToSpaceSets_of_not_proper {P : Type*} {𝒩 : Set (Set (Set P))}
    (hN2 : IsNerveUpwardClosed 𝒩) (hnot : ¬ IsNerveProper 𝒩) :
    ∅ ∉ Set.range (fun F : Set (Set P) ↦ {F' : nerveSpaceType 𝒩 | F ⊆ F'.1}) := by
  rw [isNerveProper_iff] at hnot
  push Not at hnot
  obtain ⟨F₀, hF₀, h0⟩ := hnot
  have huniv : (Set.univ : Set (Set P)) ∈ 𝒩 := by
    have hhat : hatFamily F₀ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun S ↦ (mem_hatFamily_iff F₀ S).mpr ⟨∅, h0, Set.empty_subset S⟩
    exact hhat ▸ (isNerveUpwardClosed_iff.mp hN2 hF₀)
  rintro ⟨F, hF⟩
  exact show (⟨Set.univ, huniv⟩ : nerveSpaceType 𝒩) ∈ (∅ : Set (nerveSpaceType 𝒩)) from
    hF ▸ Set.subset_univ F

/-- **Lemma 7 sharp repair**: under `IsNerveProper 𝒩`, the sets
`C(F) = {F' ∈ 𝒩 | F ⊆ F'}` form a `Convex.ClosureSpace` on `nerveSpaceType 𝒩`. -/
def nerveToSpace {P : Type*} {𝒩 : Set (Set (Set P))} (hProp : IsNerveProper 𝒩) :
    Convex.ClosureSpace (nerveSpaceType 𝒩) where
  sets := Set.range (fun F : Set (Set P) ↦ {F' : nerveSpaceType 𝒩 | F ⊆ F'.1})
  empty_mem := ⟨Set.univ, Set.eq_empty_iff_forall_notMem.mpr fun F' hsub ↦
    isNerveProper_iff.mp hProp F'.1 F'.2 (hsub (Set.mem_univ ∅))⟩
  univ_mem := ⟨∅, Set.eq_univ_iff_forall.mpr fun _ ↦ Set.empty_subset _⟩
  sInter_mem := fun D hD ↦ by
    refine ⟨⋃₀ {F : Set (Set P) | {F' : nerveSpaceType 𝒩 | F ⊆ F'.1} ∈ D}, ?_⟩
    ext F'
    refine ⟨fun hsub A hA ↦ ?_, fun hF' S ⟨F, hFD, hSF⟩ ↦ hF' _ hFD hSF⟩
    obtain ⟨F, rfl⟩ := hD hA
    exact fun S hS ↦ hsub (Set.mem_sUnion.mpr ⟨F, hA, hS⟩)

theorem nerveToSpace_sets_def {P : Type*} {𝒩 : Set (Set (Set P))} (hProp : IsNerveProper 𝒩) :
    (nerveToSpace hProp).sets =
      Set.range (fun F : Set (Set P) ↦ {F' : nerveSpaceType 𝒩 | F ⊆ F'.1}) := by rfl

@[simp]
theorem mem_nerveToSpace_sets_iff {P : Type*} {𝒩 : Set (Set (Set P))} (hProp : IsNerveProper 𝒩)
    (A : Set (nerveSpaceType 𝒩)) :
    A ∈ (nerveToSpace hProp).sets ↔
      ∃ F : Set (Set P), {F' : nerveSpaceType 𝒩 | F ⊆ F'.1} = A := by
  exact Iff.rfl

/-- Canonical embedding `p ↦ ⟨pointFamily p, hN3 p⟩` into `nerveSpaceType 𝒩`. -/
def nerveToSpaceEmbed {P : Type*} {𝒩 : Set (Set (Set P))} (hN3 : IsNervePoint 𝒩) :
    P ↪ nerveSpaceType 𝒩 where
  toFun p := ⟨pointFamily p, isNervePoint_iff.mp hN3 p⟩
  inj' _ _ hpq := pointFamily_injective (congrArg Subtype.val hpq)

@[simp]
theorem nerveToSpaceEmbed_apply {P : Type*} {𝒩 : Set (Set (Set P))} (hN3 : IsNervePoint 𝒩)
    (p : P) : (nerveToSpaceEmbed hN3 p).1 = pointFamily p := by rfl

/-- Exact hull formula in `nerveToSpace hProp`: for any `Q : Set (nerveSpaceType 𝒩)`,
`hull Q = {F' | (⋂ F ∈ Q, F.1) ⊆ F'.1}` (`eckhoff.tex:289-293`). -/
theorem nerveToSpace_hull_eq {P : Type*} {𝒩 : Set (Set (Set P))} (hProp : IsNerveProper 𝒩)
    (Q : Set (nerveSpaceType 𝒩)) :
    (nerveToSpace hProp).hull Q = {F' : nerveSpaceType 𝒩 | (⋂ F ∈ Q, F.1) ⊆ F'.1} := by
  refine Subset.antisymm ?_ ?_
  · refine (nerveToSpace hProp).hull_min (fun F hF _ hS ↦ Set.mem_iInter₂.mp hS F hF) ?_
    rw [mem_nerveToSpace_sets_iff]
    exact ⟨⋂ F ∈ Q, F.1, rfl⟩
  · intro F' hF'
    have hsub : (⋂ F ∈ Q, F.1) ⊆ F'.1 := hF'
    rw [(nerveToSpace hProp).mem_hull_iff]
    intro B hB hQB
    rw [mem_nerveToSpace_sets_iff] at hB
    obtain ⟨G, rfl⟩ := hB
    exact fun S hS ↦ hsub (Set.mem_iInter₂.mpr fun H hH ↦ hQB hH hS)

@[simp]
theorem mem_nerveToSpace_hull_iff {P : Type*} {𝒩 : Set (Set (Set P))} (hProp : IsNerveProper 𝒩)
    (Q : Set (nerveSpaceType 𝒩)) (F' : nerveSpaceType 𝒩) :
    F' ∈ (nerveToSpace hProp).hull Q ↔ (⋂ F ∈ Q, F.1) ⊆ F'.1 := by
  rw [nerveToSpace_hull_eq]; exact Iff.rfl

/-- Pullback identity for Lemma 7: under `(N1)`, `(N2)`, `(N3)`, and `IsNerveProper 𝒩`,
the pullback nerve of `nerveToSpace hProp` along `nerveToSpaceEmbed hN3` equals `𝒩`. -/
theorem pullbackNerve_nerveToSpace {P : Type*} {𝒩 : Set (Set (Set P))}
    (hN1 : IsNerveDownset 𝒩) (hN2 : IsNerveUpwardClosed 𝒩) (hN3 : IsNervePoint 𝒩)
    (hProp : IsNerveProper 𝒩) :
    pullbackNerve (nerveToSpaceEmbed hN3)
      (nerve (nerveToSpace hProp) (Set.range (nerveToSpaceEmbed hN3))) = 𝒩 := by
  rw [pullbackNerve_nerve_eq]
  ext F
  simp only [Set.mem_ofPred_eq]
  have hhull_eq : ∀ S : Set P, S.Nonempty →
      (nerveToSpace hProp).hull (nerveToSpaceEmbed hN3 '' S) =
        {F' : nerveSpaceType 𝒩 | {T : Set P | S ⊆ T} ⊆ F'.1} := fun S _ ↦ by
    rw [nerveToSpace_hull_eq]
    ext F'
    simp only [Set.mem_ofPred_eq, Set.biInter_image, nerveToSpaceEmbed_apply]
    constructor
    · intro hsub T hST
      exact hsub (Set.mem_iInter₂.mpr fun p hp ↦ (mem_pointFamily_iff p T).mpr (hST hp))
    · intro hsub T hT
      exact hsub (fun p hp ↦ (mem_pointFamily_iff p T).mp (Set.mem_iInter₂.mp hT p hp))
  constructor
  · rintro ⟨F', hF'⟩
    have h0 : ∅ ∉ F := fun h0 ↦ by
      have hmem0 := Set.mem_iInter₂.mp hF' ∅ h0
      rw [Set.image_empty, (nerveToSpace hProp).hull_empty] at hmem0
      exact hmem0
    have hhat : hatFamily F ⊆ F'.1 := fun T hT ↦ by
      rw [mem_hatFamily_iff] at hT
      obtain ⟨S, hS, hST⟩ := hT
      have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦ h0 (he ▸ hS)
      have hmemS := Set.mem_iInter₂.mp hF' S hS
      rw [hhull_eq S hSne] at hmemS
      exact hmemS hST
    exact isNerveDownset_iff.mp hN1 F'.2 ((subset_hatFamily F).trans hhat)
  · intro hF
    have h0 : ∅ ∉ F := isNerveProper_iff.mp hProp F hF
    refine ⟨⟨hatFamily F, isNerveUpwardClosed_iff.mp hN2 hF⟩, Set.mem_iInter₂.mpr fun S hS ↦ ?_⟩
    have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦ h0 (he ▸ hS)
    rw [hhull_eq S hSne]
    exact fun T hST ↦ (mem_hatFamily_iff F T).mpr ⟨S, hS, hST⟩

/-- Forward-image formulation of Lemma 7:
`nerve (nerveToSpace hProp) (Set.range (nerveToSpaceEmbed hN3))` equals the image of `𝒩`. -/
theorem nerve_range_nerveToSpace {P : Type*} {𝒩 : Set (Set (Set P))}
    (hN1 : IsNerveDownset 𝒩) (hN2 : IsNerveUpwardClosed 𝒩) (hN3 : IsNervePoint 𝒩)
    (hProp : IsNerveProper 𝒩) :
    nerve (nerveToSpace hProp) (Set.range (nerveToSpaceEmbed hN3)) =
      Set.image (Set.image (nerveToSpaceEmbed hN3)) '' 𝒩 :=
  (nerve_range_eq_image_iff (nerveToSpace hProp) (nerveToSpaceEmbed hN3) 𝒩).mpr
    (pullbackNerve_nerveToSpace hN1 hN2 hN3 hProp)

/-- **Sections 2–4 Bridge 1**: if `𝒩` satisfies `IsNerveProper 𝒩` and `IsNerveInterUnion 𝒩 t r`
for `1 ≤ t`, then `(nerveToSpace hProp).radonNumber t ≤ r`. -/
theorem radonNumber_nerveToSpace_le_of_isNerveInterUnion {P : Type*} {𝒩 : Set (Set (Set P))}
    (hProp : IsNerveProper 𝒩) {t r : ℕ} (ht : 1 ≤ t) (hN5 : IsNerveInterUnion 𝒩 t r) :
    (nerveToSpace hProp).radonNumber t ≤ (r : ℕ∞) := by
  classical
  rw [(nerveToSpace hProp).radonNumber_le_iff_finset_eq ht]
  intro Q hQcard
  let 𝔉 : Finset (Set (Set P)) := Q.image Subtype.val
  have h𝔉_card : 𝔉.card = r :=
    (Finset.card_image_of_injective Q Subtype.val_injective).trans hQcard
  have h𝔉_sub : (𝔉 : Set (Set (Set P))) ⊆ 𝒩 := fun F hF ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF)
    exact x.2
  obtain ⟨fparts, hfdisj, hfunion, _, hFmem⟩ := isNerveInterUnion_iff.mp hN5 𝔉 h𝔉_card h𝔉_sub
  let qparts : Fin t → Set (nerveSpaceType 𝒩) :=
    fun i ↦ {x ∈ (Q : Set (nerveSpaceType 𝒩)) | x.1 ∈ fparts i}
  rw [(nerveToSpace hProp).hasRadonPartition_iff]
  refine ⟨qparts, fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦
    Set.disjoint_left.mp (hfdisj hij) hxi.2 hxj.2, ?_, ⟨⋃ i, ⋂₀ fparts i, hFmem⟩, ?_⟩
  · ext x
    simp only [qparts, Set.mem_iUnion, Finset.mem_coe]
    refine ⟨fun ⟨_, hxQ, _⟩ ↦ hxQ, fun hxQ ↦ ?_⟩
    have hx𝔉 : x.1 ∈ (𝔉 : Set (Set (Set P))) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hxQ)
    rw [← hfunion, Set.mem_iUnion] at hx𝔉
    obtain ⟨i, hi⟩ := hx𝔉
    exact ⟨i, hxQ, hi⟩
  · rw [Set.mem_iInter]
    intro i
    rw [mem_nerveToSpace_hull_iff]
    intro S hS
    refine Set.mem_iUnion.mpr ⟨i, fun F hF ↦ ?_⟩
    have hF𝔉 : F ∈ (𝔉 : Set (Set (Set P))) := hfunion ▸ Set.mem_iUnion.mpr ⟨i, hF⟩
    obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hF𝔉)
    exact Set.mem_iInter₂.mp hS x ⟨hxQ, hF⟩

/-- **Sections 2–4 Bridge 2**: for `1 ≤ k`, the embedded image
`Set.range (nerveToSpaceEmbed hN3)` admits a Radon `k`-partition in `nerveToSpace hProp` if and
only if `IsNerveDisjoint 𝒩 k`. -/
theorem hasRadonPartition_nerveToSpace_range_iff {P : Type*} {𝒩 : Set (Set (Set P))}
    (hN1 : IsNerveDownset 𝒩) (hN2 : IsNerveUpwardClosed 𝒩) (hN3 : IsNervePoint 𝒩)
    (hProp : IsNerveProper 𝒩) {k : ℕ} (hk : 1 ≤ k) :
    (nerveToSpace hProp).HasRadonPartition k (Set.range (nerveToSpaceEmbed hN3)) ↔
      IsNerveDisjoint 𝒩 k := by
  rw [hasRadonPartition_range_iff_isNerveDisjoint (nerveToSpace hProp) (nerveToSpaceEmbed hN3) hk,
    pullbackNerve_nerveToSpace hN1 hN2 hN3 hProp]

end NerveToSpace

end Papers.arxiv_1009_2384
