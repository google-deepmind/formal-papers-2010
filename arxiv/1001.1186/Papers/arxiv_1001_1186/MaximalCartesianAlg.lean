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

public import Papers.arxiv_1001_1186.MaximalCartesian

/-!
# Maximal Cartesian Subset Construction Algorithm (`\label{MaxSubset}`)

Formalizes Algorithm MCS (`\label{MaxSubset}`, `MCS1`–`MCS4`) and its termination and maximal
Cartesian subset correctness theorem from Section 4 (lines 882–986) of Xiaoying Wang, Shugong
Zhang, and Tian Dong, *"A Bivariate Preprocessing Paradigm for Buchberger-Möller Algorithm"*
(`arXiv:1001.1186v1`), under standard Lean axioms inside `namespace Papers.«arxiv-1001.1186»`:

1. **Pruning step (`MCS4`)**: `mcsPrune`, `disjoint_rowPointSet_mcsPrune`, `card_mcsPrune_lt`, and
   `card_yCoords_mcsPrune_lt`.
2. **Nondeterministic relational specification**: `MCSProduces`, `MCSProduces.step_union`,
   `MCSProduces.subset`, `MCSProduces.nonempty_iff`, `MCSProduces.nonempty`, and
   `MCSProduces.isMaximalCartesianSubset`.
3. **Imperative loop state & transition relation (`MCS1`–`MCS4`)**: `MCSState`, `mcsInit`,
   `MCSStepRel`, `not_mcsStepRel_of_halted`, `exists_mcsStepRel_of_not_halted`,
   `wellFounded_flip_mcsStepRel`, `mcsStepRel_trace_length_le`,
   `isCartesian_acc_of_reflTransGen_mcsStepRel`, and
   `reflTransGen_mcsStepRel_halted_iff_mcsProduces`.
4. **Canonical well-founded implementation**: `maxCartesianSubset`,
   `maxCartesianSubset_empty`, `maxCartesianSubset_of_rowLowerSet_eq_colLowerSet`,
   `mcsProduces_maxCartesianSubset`, `isMaximalCartesianSubset_maxCartesianSubset`, and
   `maxCartesianSubset_nonempty`.

## Source correspondence

Corresponds to `WZD2009.tex` (`arXiv:1001.1186v1`, lines 882–986):
* Algorithm 3 (`\label{MaxSubset}`, `MCS1`–`MCS4`, lines 882–897): `mcsPrune`, `MCSProduces`,
  `MCSState`, `mcsInit`, `MCSStepRel`, and `maxCartesianSubset`.
* Theorem 10 (termination & maximality, lines 902–986): `wellFounded_flip_mcsStepRel`,
  `mcsStepRel_trace_length_le`, `isCartesian_acc_of_reflTransGen_mcsStepRel`,
  `MCSProduces.isMaximalCartesianSubset`, and `isMaximalCartesianSubset_maxCartesianSubset`.
-/

public section

namespace Papers.arxiv_1001_1186

open MvPolynomial

private lemma eta_point_fin_two {F : Type*} (p : Fin 2 → F) : ![p 0, p 1] = p :=
  funext fun k ↦ by fin_cases k <;> rfl

/-! ### 1. Pruning step (`MCS4`) -/

section Pruning

/-- Pruning step of Algorithm MCS (`MCS4`): removes from `Ξ` all points on the horizontal line
$y = y_0$ together with all points whose abscissa lies outside `rowSlice Ξ y₀`. -/
noncomputable def mcsPrune {F : Type*} (Ξ : Finset (Fin 2 → F)) (y₀ : F) :
    Finset (Fin 2 → F) := by
  classical exact Ξ.filter fun p ↦ p 1 ≠ y₀ ∧ p 0 ∈ rowSlice Ξ y₀

/-- Explicit `Finset.filter` formula for `mcsPrune`. -/
theorem mcsPrune_def {F : Type*} [DecidableEq F] (Ξ : Finset (Fin 2 → F)) (y₀ : F) :
    mcsPrune Ξ y₀ = Ξ.filter fun p ↦ p 1 ≠ y₀ ∧ p 0 ∈ rowSlice Ξ y₀ := by
  unfold mcsPrune; convert rfl

@[simp, grind =]
theorem mem_mcsPrune {F : Type*} {Ξ : Finset (Fin 2 → F)} {y₀ : F} {p : Fin 2 → F} :
    p ∈ mcsPrune Ξ y₀ ↔ p ∈ Ξ ∧ p 1 ≠ y₀ ∧ p 0 ∈ rowSlice Ξ y₀ := by
  classical rw [mcsPrune_def, Finset.mem_filter]

@[simp]
theorem mcsPrune_empty {F : Type*} (y₀ : F) :
    mcsPrune (∅ : Finset (Fin 2 → F)) y₀ = ∅ := by
  ext p; simp

/-- `mcsPrune Ξ y₀` is a subset of `Ξ`. -/
theorem mcsPrune_subset {F : Type*} (Ξ : Finset (Fin 2 → F)) (y₀ : F) :
    mcsPrune Ξ y₀ ⊆ Ξ :=
  fun _ hp ↦ (mem_mcsPrune.1 hp).1

/-- `rowPointSet Ξ y₀` and `mcsPrune Ξ y₀` are disjoint. -/
theorem disjoint_rowPointSet_mcsPrune {F : Type*} (Ξ : Finset (Fin 2 → F)) (y₀ : F) :
    Disjoint (rowPointSet Ξ y₀) (mcsPrune Ξ y₀) :=
  Finset.disjoint_left.2 fun _ hp₁ hp₂ ↦ (mem_mcsPrune.1 hp₂).2.1 (mem_rowPointSet.1 hp₁).2

/-- When `y₀ ∈ yCoords Ξ`, pruning `Ξ` along `y₀` strictly decreases point cardinality. -/
theorem card_mcsPrune_lt {F : Type*} {Ξ : Finset (Fin 2 → F)} {y₀ : F} (hy₀ : y₀ ∈ yCoords Ξ) :
    (mcsPrune Ξ y₀).card < Ξ.card := by
  classical
  obtain ⟨p, hp, rfl⟩ := mem_yCoords.1 hy₀
  exact Finset.card_lt_card
    (Finset.ssubset_iff_of_subset (mcsPrune_subset Ξ (p 1)) |>.2
      ⟨p, hp, fun hmem ↦ (mem_mcsPrune.1 hmem).2.1 rfl⟩)

/-- When `y₀ ∈ yCoords Ξ`, pruning `Ξ` along `y₀` strictly decreases the number of active
ordinates. -/
theorem card_yCoords_mcsPrune_lt {F : Type*} {Ξ : Finset (Fin 2 → F)} {y₀ : F}
    (hy₀ : y₀ ∈ yCoords Ξ) : (yCoords (mcsPrune Ξ y₀)).card < (yCoords Ξ).card := by
  classical
  have hsub : yCoords (mcsPrune Ξ y₀) ⊆ (yCoords Ξ).erase y₀ := fun y hy ↦ by
    obtain ⟨p, hp, rfl⟩ := mem_yCoords.1 hy
    obtain ⟨hpΞ, hne, -⟩ := mem_mcsPrune.1 hp
    exact Finset.mem_erase.2 ⟨hne, mem_yCoords.2 ⟨p, hpΞ, rfl⟩⟩
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hy₀)

end Pruning

/-! ### 2. Nondeterministic relational specification `MCSProduces` & maximality -/

section RelationalMCS

/-- Nondeterministic relational specification of Algorithm MCS covering every valid choice of a
widest row subset in `MCS4`. -/
inductive MCSProduces {F : Type*} : Finset (Fin 2 → F) → Finset (Fin 2 → F) → Prop where
  /-- `MCS2` stop rule on the empty point set. -/
  | empty : MCSProduces ∅ ∅
  /-- `MCS3` stop rule when `Ξ` is nonempty and Cartesian (`rowLowerSet Ξ = colLowerSet Ξ`). -/
  | cartesian {Ξ : Finset (Fin 2 → F)} :
      Ξ.Nonempty → rowLowerSet Ξ = colLowerSet Ξ → MCSProduces Ξ Ξ
  /-- `MCS4` recursive loop choosing a widest row `y₀ ∈ yCoords Ξ`, pruning `Ξ` via
  `mcsPrune Ξ y₀`, and taking the union of `rowPointSet Ξ y₀` with the recursive result. -/
  | step {Ξ Ξ'_rest Ξ' : Finset (Fin 2 → F)} {y₀ : F} :
      rowLowerSet Ξ ≠ colLowerSet Ξ →
      y₀ ∈ yCoords Ξ →
      (∀ y ∈ yCoords Ξ, (rowSlice Ξ y).card ≤ (rowSlice Ξ y₀).card) →
      MCSProduces (mcsPrune Ξ y₀) Ξ'_rest →
      (∀ p, p ∈ Ξ' ↔ p ∈ rowPointSet Ξ y₀ ∨ p ∈ Ξ'_rest) →
      MCSProduces Ξ Ξ'

/-- Convenience constructor for `MCSProduces.step` writing the output directly as
`rowPointSet Ξ y₀ ∪ Ξ'_rest`. -/
theorem MCSProduces.step_union {F : Type*} [DecidableEq F] {Ξ Ξ'_rest : Finset (Fin 2 → F)}
    {y₀ : F} (hne_low : rowLowerSet Ξ ≠ colLowerSet Ξ) (hy₀ : y₀ ∈ yCoords Ξ)
    (hmax : ∀ y ∈ yCoords Ξ, (rowSlice Ξ y).card ≤ (rowSlice Ξ y₀).card)
    (hrest : MCSProduces (mcsPrune Ξ y₀) Ξ'_rest) :
    MCSProduces Ξ (rowPointSet Ξ y₀ ∪ Ξ'_rest) :=
  MCSProduces.step hne_low hy₀ hmax hrest fun _ ↦ Finset.mem_union

/-- Every output `Ξ'` of `MCSProduces Ξ Ξ'` is a subset of `Ξ`. -/
theorem MCSProduces.subset {F : Type*} {Ξ Ξ' : Finset (Fin 2 → F)} (h : MCSProduces Ξ Ξ') :
    Ξ' ⊆ Ξ := by
  induction h with
  | empty => exact Finset.Subset.rfl
  | cartesian _ _ => exact Finset.Subset.rfl
  | step _ _ _ _ hunion ih =>
    exact fun p hp ↦ ((hunion p).1 hp).elim (rowPointSet_subset _ _ ·) (mcsPrune_subset _ _ <| ih ·)

/-- `MCSProduces Ξ Ξ'` preserves nonemptiness (`Ξ'.Nonempty ↔ Ξ.Nonempty`). -/
theorem MCSProduces.nonempty_iff {F : Type*} {Ξ Ξ' : Finset (Fin 2 → F)} (h : MCSProduces Ξ Ξ') :
    Ξ'.Nonempty ↔ Ξ.Nonempty := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p, h.subset hp⟩, fun hΞ ↦ ?_⟩
  induction h with
  | empty => exact absurd hΞ Finset.not_nonempty_empty
  | cartesian hne _ => exact hne
  | step _ hy₀ _ _ hunion _ =>
    obtain ⟨p, hp⟩ := rowPointSet_nonempty_iff.2 hy₀
    exact ⟨p, (hunion p).2 (Or.inl hp)⟩

/-- If `MCSProduces Ξ Ξ'` and `Ξ` is nonempty, then `Ξ'` is nonempty. -/
theorem MCSProduces.nonempty {F : Type*} {Ξ Ξ' : Finset (Fin 2 → F)} (h : MCSProduces Ξ Ξ')
    (hΞ : Ξ.Nonempty) : Ξ'.Nonempty :=
  h.nonempty_iff.2 hΞ

private lemma isCartesian_union_rowPointSet_of_subset_mcsPrune {F : Type*} [Nonempty F]
    {Ξ S U : Finset (Fin 2 → F)} {y₀ : F} (hsub : S ⊆ mcsPrune Ξ y₀) (hcart : IsCartesian S)
    (hU : ∀ p, p ∈ U ↔ p ∈ rowPointSet Ξ y₀ ∨ p ∈ S) :
    IsCartesian U := by
  have hrow_y₀ : rowSlice U y₀ = rowSlice Ξ y₀ := by
    ext x; rw [mem_rowSlice, hU, mem_rowPointSet, mem_rowSlice]
    exact ⟨fun h ↦ h.elim And.left fun hS ↦ absurd rfl (mem_mcsPrune.1 (hsub hS)).2.1,
      fun hx ↦ Or.inl ⟨hx, rfl⟩⟩
  have hrow_ne : ∀ y ≠ y₀, rowSlice U y = rowSlice S y := fun y hne ↦ by
    ext x; rw [mem_rowSlice, hU, mem_rowPointSet, mem_rowSlice]
    exact ⟨fun h ↦ h.resolve_left fun ⟨_, hy⟩ ↦ hne hy, Or.inr⟩
  have hS_xsub : ∀ y, rowSlice S y ⊆ rowSlice Ξ y₀ := fun _ _ hx ↦
    (mem_mcsPrune.1 (hsub (mem_rowSlice.1 hx))).2.2
  have hcol_out : ∀ x ∉ rowSlice Ξ y₀, colSlice U x = ∅ := fun x hx ↦
    Finset.eq_empty_iff_forall_notMem.2 fun y hy ↦ hx <| by
      rcases (hU ![x, y]).1 (mem_colSlice.1 hy) with hA | hS
      · obtain ⟨hΞ, rfl⟩ := mem_rowPointSet.1 hA; exact mem_rowSlice.2 hΞ
      · exact (mem_mcsPrune.1 (hsub hS)).2.2
  have hcol_in : ∀ x ∈ rowSlice Ξ y₀, ∀ y, y ∈ colSlice U x ↔ y = y₀ ∨ y ∈ colSlice S x :=
    fun x hx y ↦ by
      rw [mem_colSlice, hU, mem_rowPointSet, mem_colSlice]
      exact ⟨fun h ↦ h.elim (fun ⟨_, hy⟩ ↦ Or.inl hy) Or.inr,
        fun h ↦ h.elim (fun hy ↦ Or.inl ⟨hy ▸ mem_rowSlice.1 hx, hy⟩) Or.inr⟩
  have hcol_card : ∀ x ∈ rowSlice Ξ y₀, (colSlice U x).card = (colSlice S x).card + 1 := by
    classical
    intro x hx
    have heq : colSlice U x = insert y₀ (colSlice S x) := by ext y; simp [hcol_in x hx y]
    have hnot : y₀ ∉ colSlice S x := fun hy ↦ (mem_mcsPrune.1 (hsub (mem_colSlice.1 hy))).2.1 rfl
    rw [heq, Finset.card_insert_of_notMem hnot]
  refine isCartesian_iff_slice_card_le_subset.2 ⟨fun y₁ y₂ hle ↦ ?_, fun x₁ x₂ hle ↦ ?_⟩
  · by_cases h2 : y₂ = y₀
    · subst h2
      by_cases h1 : y₁ = y₂
      · subst h1; exact Finset.Subset.rfl
      · rw [hrow_ne y₁ h1, hrow_y₀]; exact hS_xsub y₁
    · by_cases h1 : y₁ = y₀
      · subst h1; rw [hrow_y₀, hrow_ne y₂ h2] at hle ⊢
        exact (Finset.eq_of_subset_of_card_le (hS_xsub y₂) hle).symm.subset
      · rw [hrow_ne y₁ h1, hrow_ne y₂ h2] at hle ⊢
        exact hcart.rowSlice_subset_of_card_le hle
  · by_cases hx₁ : x₁ ∈ rowSlice Ξ y₀
    · have hpos₁ : 0 < (colSlice U x₁).card := by rw [hcol_card x₁ hx₁]; omega
      have hx₂ : x₂ ∈ rowSlice Ξ y₀ := by
        by_contra hx₂_not
        have hc0 : (colSlice U x₂).card = 0 := by simp [hcol_out x₂ hx₂_not]
        omega
      have hle_S : (colSlice S x₁).card ≤ (colSlice S x₂).card := by
        have hc1 := hcol_card x₁ hx₁; have hc2 := hcol_card x₂ hx₂; omega
      have hsub_S := hcart.colSlice_subset_of_card_le hle_S
      exact fun y hy ↦ (hcol_in x₂ hx₂ y).2 <|
        ((hcol_in x₁ hx₁ y).1 hy).elim Or.inl fun hyS ↦ Or.inr (hsub_S hyS)
    · rw [hcol_out x₁ hx₁]; exact Finset.empty_subset _

private lemma isCartesian_filter_ne_row {F : Type*} [Nonempty F] [DecidableEq F]
    {S : Finset (Fin 2 → F)} (hcart : IsCartesian S) (y₀ : F) :
    IsCartesian (S.filter fun p ↦ p 1 ≠ y₀) := by
  set R := S.filter fun p ↦ p 1 ≠ y₀
  have hrow_y₀ : rowSlice R y₀ = ∅ := by ext x; simp [R, mem_rowSlice]
  have hrow_ne : ∀ y ≠ y₀, rowSlice R y = rowSlice S y := fun y hne ↦ by
    ext x; simp [R, mem_rowSlice, hne]
  have hcol : ∀ x, colSlice R x = (colSlice S x).erase y₀ := fun x ↦ by
    ext y; simp [R, mem_colSlice, and_comm]
  refine isCartesian_iff_slice_card_le_subset.2 ⟨fun y₁ y₂ hle ↦ ?_, fun x₁ x₂ hle ↦ ?_⟩
  · by_cases h1 : y₁ = y₀
    · subst h1; rw [hrow_y₀]; exact Finset.empty_subset _
    · by_cases h2 : y₂ = y₀
      · subst h2
        rw [hrow_ne y₁ h1, hrow_y₀, Finset.card_empty] at hle
        rw [hrow_ne y₁ h1, Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hle)]
        exact Finset.empty_subset _
      · rw [hrow_ne y₁ h1, hrow_ne y₂ h2] at hle ⊢
        exact hcart.rowSlice_subset_of_card_le hle
  · rcases hcart.colSlice_subset_or_subset x₁ x₂ with h12 | h21
    · rw [hcol x₁, hcol x₂]; exact Finset.erase_subset_erase y₀ h12
    · have her : colSlice R x₂ ⊆ colSlice R x₁ := by
        rw [hcol x₁, hcol x₂]; exact Finset.erase_subset_erase y₀ h21
      exact (Finset.eq_of_subset_of_card_le her hle).symm.subset

/-- Every point set `Ξ'` produced by Algorithm MCS (`MCSProduces Ξ Ξ'`) over a nonempty type `F`
is a maximal Cartesian subset of `Ξ`. -/
theorem MCSProduces.isMaximalCartesianSubset {F : Type*} [Nonempty F] {Ξ Ξ' : Finset (Fin 2 → F)}
    (h : MCSProduces Ξ Ξ') : IsMaximalCartesianSubset Ξ Ξ' := by
  classical
  induction h with
  | empty =>
    exact (isMaximalCartesianSubset_def _ _).2
      ⟨Finset.Subset.rfl, isCartesian_empty, fun _ hsub _ _ ↦ Finset.subset_empty.1 hsub⟩
  | cartesian _ hEq =>
    exact (isMaximalCartesianSubset_def _ _).2
      ⟨Finset.Subset.rfl, isCartesian_iff_rowLowerSet_eq_colLowerSet.2 hEq,
        fun _ hsub _ hle ↦ Finset.Subset.antisymm hsub hle⟩
  | @step Ξ Ξ'_rest U y₀ _ _ hmax _ hunion ih =>
    have hU_sub : U ⊆ Ξ := fun p hp ↦
      ((hunion p).1 hp).elim (rowPointSet_subset Ξ y₀ ·) (mcsPrune_subset Ξ y₀ <| ih.subset ·)
    have hU_cart : IsCartesian U :=
      isCartesian_union_rowPointSet_of_subset_mcsPrune ih.subset ih.isCartesian hunion
    refine (isMaximalCartesianSubset_def _ _).2
      ⟨hU_sub, hU_cart, fun Ξ'' hsub'' hcart'' hle ↦
        Finset.Subset.antisymm (fun p hp ↦ ?_) hle⟩
    have hrow_eq : rowSlice Ξ'' y₀ = rowSlice Ξ y₀ :=
      Finset.Subset.antisymm (fun _ hx ↦ mem_rowSlice.2 (hsub'' (mem_rowSlice.1 hx))) fun x hx ↦
        mem_rowSlice.2 (hle ((hunion ![x, y₀]).2 (Or.inl (mem_rowPointSet.2
          ⟨mem_rowSlice.1 hx, rfl⟩))))
    have hp0_mem : ∀ q ∈ Ξ'', q 0 ∈ rowSlice Ξ y₀ := fun q hq ↦ by
      have hq1_Ξ : q 1 ∈ yCoords Ξ := mem_yCoords.2 ⟨q, hsub'' hq, rfl⟩
      have hcard_le : (rowSlice Ξ'' (q 1)).card ≤ (rowSlice Ξ'' y₀).card := by
        rw [hrow_eq]
        exact (Finset.card_le_card fun _ hx ↦
          mem_rowSlice.2 (hsub'' (mem_rowSlice.1 hx))).trans (hmax (q 1) hq1_Ξ)
      have hsub_row := hcart''.rowSlice_subset_of_card_le hcard_le
      rw [hrow_eq] at hsub_row
      exact hsub_row (mem_rowSlice.2 (eta_point_fin_two q ▸ hq))
    let Ξ''_rest := Ξ''.filter fun q ↦ q 1 ≠ y₀
    have hrest_sub : Ξ''_rest ⊆ mcsPrune Ξ y₀ := fun q hq ↦ by
      obtain ⟨hq'', hne⟩ := Finset.mem_filter.1 hq
      exact mem_mcsPrune.2 ⟨hsub'' hq'', hne, hp0_mem q hq''⟩
    have hrest_le : Ξ'_rest ⊆ Ξ''_rest := fun q hq ↦
      Finset.mem_filter.2 ⟨hle ((hunion q).2 (Or.inr hq)), (mem_mcsPrune.1 (ih.subset hq)).2.1⟩
    have hrest_eq : Ξ''_rest = Ξ'_rest :=
      ih.eq_of_subset hrest_sub (isCartesian_filter_ne_row hcart'' y₀) hrest_le
    by_cases hp1 : p 1 = y₀
    · exact (hunion p).2 (Or.inl (mem_rowPointSet.2 ⟨hsub'' hp, hp1⟩))
    · exact (hunion p).2 (Or.inr (hrest_eq ▸ Finset.mem_filter.2 ⟨hp, hp1⟩))

end RelationalMCS

/-! ### 3. Imperative loop state & transition relation (`MCS1`–`MCS4`) -/

section ImperativeMCS

/-- Imperative loop state `(remaining, acc, halted)` for the forward accumulator execution of
Algorithm MCS (`MCS1`–`MCS4`). -/
@[ext]
structure MCSState (F : Type*) where
  /-- Current working point set $\Xi$. -/
  remaining : Finset (Fin 2 → F)
  /-- Accumulated Cartesian point set $\Xi'$. -/
  acc : Finset (Fin 2 → F)
  /-- Flag recording whether `MCS2` or `MCS3` has returned `acc` and halted. -/
  halted : Bool

/-- Initial imperative state `(Ξ, ∅, false)` of `MCS1`. -/
def mcsInit {F : Type*} (Ξ : Finset (Fin 2 → F)) : MCSState F := ⟨Ξ, ∅, false⟩

/-- Definitional formula for `mcsInit`. -/
theorem mcsInit_def {F : Type*} (Ξ : Finset (Fin 2 → F)) : mcsInit Ξ = ⟨Ξ, ∅, false⟩ := by
  unfold mcsInit; rfl

@[simp]
theorem mcsInit_remaining {F : Type*} (Ξ : Finset (Fin 2 → F)) :
    (mcsInit Ξ).remaining = Ξ := by
  rw [mcsInit_def]

@[simp]
theorem mcsInit_acc {F : Type*} (Ξ : Finset (Fin 2 → F)) :
    (mcsInit Ξ).acc = ∅ := by
  rw [mcsInit_def]

@[simp]
theorem mcsInit_halted {F : Type*} (Ξ : Finset (Fin 2 → F)) :
    (mcsInit Ξ).halted = false := by
  rw [mcsInit_def]

/-- Single-step forward transition relation of Algorithm MCS (`MCS2`–`MCS4`) on `MCSState F`. -/
inductive MCSStepRel {F : Type*} : MCSState F → MCSState F → Prop where
  /-- `MCS2` stop transition when `remaining = ∅`. -/
  | stopEmpty (acc : Finset (Fin 2 → F)) : MCSStepRel ⟨∅, acc, false⟩ ⟨∅, acc, true⟩
  /-- `MCS3` stop transition when `remaining` is nonempty and Cartesian: replaces `acc` by
  `acc ∪ remaining` and halts. -/
  | stopCartesian {rem acc acc' : Finset (Fin 2 → F)} :
      rem.Nonempty → rowLowerSet rem = colLowerSet rem →
      (∀ p, p ∈ acc' ↔ p ∈ acc ∨ p ∈ rem) → MCSStepRel ⟨rem, acc, false⟩ ⟨∅, acc', true⟩
  /-- `MCS4` loop transition choosing a widest row `y₀ ∈ yCoords rem`, pruning `rem`, and
  appending `rowPointSet rem y₀` onto `acc`. -/
  | loopRow {rem acc acc' : Finset (Fin 2 → F)} {y₀ : F} :
      rowLowerSet rem ≠ colLowerSet rem → y₀ ∈ yCoords rem →
      (∀ y ∈ yCoords rem, (rowSlice rem y).card ≤ (rowSlice rem y₀).card) →
      (∀ p, p ∈ acc' ↔ p ∈ acc ∨ p ∈ rowPointSet rem y₀) →
      MCSStepRel ⟨rem, acc, false⟩ ⟨mcsPrune rem y₀, acc', false⟩

/-- No `MCSStepRel` transition can leave a halted state. -/
theorem not_mcsStepRel_of_halted {F : Type*} {s s' : MCSState F} (h : s.halted = true) :
    ¬ MCSStepRel s s' := fun hstep ↦ by cases hstep <;> simp at h

private lemma eq_of_reflTransGen_halted {F : Type*} {s t : MCSState F} (h : s.halted = true)
    (hrt : Relation.ReflTransGen MCSStepRel s t) : t = s := by
  induction hrt with
  | refl => rfl
  | tail _ hstep ih => subst ih; exact absurd hstep (not_mcsStepRel_of_halted h)

/-- Every non-halted `MCSState` can take at least one `MCSStepRel` step. -/
theorem exists_mcsStepRel_of_not_halted {F : Type*} (s : MCSState F) (h : s.halted = false) :
    ∃ s', MCSStepRel s s' := by
  classical
  rcases s with ⟨rem, acc, halted⟩
  simp only at h; subst h
  by_cases hrem : rem.Nonempty
  · by_cases hEq : rowLowerSet rem = colLowerSet rem
    · exact ⟨⟨∅, acc ∪ rem, true⟩, MCSStepRel.stopCartesian hrem hEq fun _ ↦ Finset.mem_union⟩
    · obtain ⟨p, hp⟩ := hrem
      obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_max_image (yCoords rem)
        (fun y ↦ (rowSlice rem y).card) ⟨p 1, mem_yCoords.2 ⟨p, hp, rfl⟩⟩
      exact ⟨⟨mcsPrune rem y₀, acc ∪ rowPointSet rem y₀, false⟩,
        MCSStepRel.loopRow hEq hy₀ hmax fun _ ↦ Finset.mem_union⟩
  · rw [Finset.not_nonempty_iff_eq_empty.1 hrem]
    exact ⟨⟨∅, acc, true⟩, MCSStepRel.stopEmpty acc⟩

private noncomputable def mcsRowPotential {F : Type*} (s : MCSState F) : ℕ :=
  if s.halted then 0 else (yCoords s.remaining).card + 1

private def mcsCardPotential {F : Type*} (s : MCSState F) : ℕ :=
  if s.halted then 0 else s.remaining.card + 1

private lemma mcsPotential_lt_of_step {F : Type*} {s s' : MCSState F} (h : MCSStepRel s s') :
    mcsRowPotential s' < mcsRowPotential s ∧ mcsCardPotential s' < mcsCardPotential s := by
  cases h with
  | stopEmpty _ => simp [mcsRowPotential, mcsCardPotential]
  | stopCartesian _ _ _ => simp [mcsRowPotential, mcsCardPotential]
  | loopRow _ hy₀ _ _ =>
    have hy := card_yCoords_mcsPrune_lt hy₀
    have hc := card_mcsPrune_lt hy₀
    simp only [mcsRowPotential, mcsCardPotential, Bool.false_eq_true, ↓reduceIte]; omega

/-- Reverse `MCSStepRel` is well-founded: every `MCSStepRel` execution sequence terminates in
finitely many steps. -/
theorem wellFounded_flip_mcsStepRel {F : Type*} : WellFounded (flip (@MCSStepRel F)) :=
  Subrelation.wf (fun {_ _} h ↦ (mcsPotential_lt_of_step h).2)
    (InvImage.wf mcsCardPotential wellFounded_lt)

/-- Every `n`-step `MCSStepRel` trace starting at `mcsInit Ξ` has length
`n ≤ (yCoords Ξ).card + 1` and `n ≤ Ξ.card + 1`. -/
theorem mcsStepRel_trace_length_le {F : Type*} {Ξ : Finset (Fin 2 → F)} {n : ℕ}
    (trace : Fin (n + 1) → MCSState F) (h0 : trace 0 = mcsInit Ξ)
    (hstep : ∀ k : Fin n, MCSStepRel (trace k.castSucc) (trace k.succ)) :
    n ≤ (yCoords Ξ).card + 1 ∧ n ≤ Ξ.card + 1 := by
  have hbound : ∀ m (hm : m ≤ n),
      m + mcsRowPotential (trace ⟨m, Nat.lt_succ_of_le hm⟩) ≤ mcsRowPotential (trace 0) ∧
      m + mcsCardPotential (trace ⟨m, Nat.lt_succ_of_le hm⟩) ≤ mcsCardPotential (trace 0) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < n := Nat.lt_of_succ_le hm
      obtain ⟨ih_r, ih_c⟩ := ih (Nat.le_of_lt hm_lt)
      obtain ⟨hlt_r, hlt_c⟩ := mcsPotential_lt_of_step (hstep ⟨m, hm_lt⟩)
      simp only [Fin.castSucc_mk, Fin.succ_mk] at hlt_r hlt_c; omega
  obtain ⟨hr, hc⟩ := hbound n le_rfl
  simp only [h0, mcsInit_def, mcsRowPotential, mcsCardPotential, Bool.false_eq_true,
    ↓reduceIte] at hr hc
  omega

private lemma mcsStepRel_shift_iff {F : Type*} [DecidableEq F]
    {rem acc rem' acc' : Finset (Fin 2 → F)} {h' : Bool} :
    MCSStepRel ⟨rem, acc, false⟩ ⟨rem', acc', h'⟩ ↔
      ∃ S : Finset (Fin 2 → F), MCSStepRel ⟨rem, ∅, false⟩ ⟨rem', S, h'⟩ ∧ acc' = acc ∪ S := by
  refine ⟨fun hstep ↦ ?_, ?_⟩
  · cases hstep with
    | stopEmpty _ => exact ⟨∅, MCSStepRel.stopEmpty ∅, by simp⟩
    | stopCartesian hne hEq hunion =>
      exact ⟨rem, MCSStepRel.stopCartesian hne hEq (by simp), by ext p; simp [hunion p]⟩
    | @loopRow _ _ _ y₀ hne_low hy₀ hmax hunion =>
      exact ⟨rowPointSet rem y₀, MCSStepRel.loopRow hne_low hy₀ hmax (by simp),
        by ext p; simp [hunion p]⟩
  · rintro ⟨S, hstep0, rfl⟩
    cases hstep0 with
    | stopEmpty => simpa using MCSStepRel.stopEmpty acc
    | stopCartesian hne hEq hunion0 =>
      exact MCSStepRel.stopCartesian hne hEq fun p ↦ by simp [hunion0 p]
    | loopRow hne_low hy₀ hmax hunion0 =>
      exact MCSStepRel.loopRow hne_low hy₀ hmax fun p ↦ by simp [hunion0 p]

private lemma reflTransGen_mcsStepRel_add_acc {F : Type*} [DecidableEq F] {s₀ s₁ : MCSState F}
    (hrt : Relation.ReflTransGen MCSStepRel s₀ s₁) (hfalse : s₀.halted = false)
    (acc : Finset (Fin 2 → F)) :
    Relation.ReflTransGen MCSStepRel ⟨s₀.remaining, acc ∪ s₀.acc, false⟩
      ⟨s₁.remaining, acc ∪ s₁.acc, s₁.halted⟩ := by
  induction hrt with
  | refl =>
    rcases s₀ with ⟨rem, acc₀, halted₀⟩; simp only at hfalse; subst hfalse
    exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    rcases b with ⟨rem_b, acc_b, hb⟩; rcases c with ⟨rem_c, acc_c, hc⟩
    cases hb
    · obtain ⟨S, hbc0, rfl⟩ := mcsStepRel_shift_iff.1 hbc
      have hstep : MCSStepRel ⟨rem_b, acc ∪ acc_b, false⟩ ⟨rem_c, (acc ∪ acc_b) ∪ S, hc⟩ :=
        mcsStepRel_shift_iff.2 ⟨S, hbc0, rfl⟩
      rw [← Finset.union_assoc]
      exact Relation.ReflTransGen.tail ih hstep
    · exact absurd hbc (not_mcsStepRel_of_halted rfl)

private lemma reflTransGen_mcsStepRel_shift_iff {F : Type*} [DecidableEq F]
    {rem acc rem' acc' : Finset (Fin 2 → F)} {h' : Bool} :
    Relation.ReflTransGen MCSStepRel ⟨rem, acc, false⟩ ⟨rem', acc', h'⟩ ↔
      ∃ S : Finset (Fin 2 → F),
        Relation.ReflTransGen MCSStepRel ⟨rem, ∅, false⟩ ⟨rem', S, h'⟩ ∧ acc' = acc ∪ S := by
  constructor
  · intro hrt
    suffices ∀ s₀ s₁ : MCSState F, Relation.ReflTransGen MCSStepRel s₀ s₁ →
        ∀ r₀ a₀, s₀ = ⟨r₀, a₀, false⟩ →
        ∃ S, Relation.ReflTransGen MCSStepRel ⟨r₀, ∅, false⟩ ⟨s₁.remaining, S, s₁.halted⟩ ∧
          s₁.acc = a₀ ∪ S from
      this _ _ hrt rem acc rfl
    intro s₀ s₁ hrt'
    induction hrt' using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro r₀ a₀ hs; subst hs
      exact ⟨∅, Relation.ReflTransGen.refl, by simp⟩
    | @head a b hab hbc ih =>
      intro r₀ a₀ ha; subst ha
      rcases b with ⟨rem_b, acc_b, hb⟩
      obtain ⟨S₁, hab0, rfl⟩ := mcsStepRel_shift_iff.1 hab
      cases hb
      · obtain ⟨S₂, hbc0, hacc₁⟩ := ih rem_b (a₀ ∪ S₁) rfl
        have htail : Relation.ReflTransGen MCSStepRel ⟨rem_b, S₁, false⟩
            ⟨s₁.remaining, S₁ ∪ S₂, s₁.halted⟩ := by
          simpa using reflTransGen_mcsStepRel_add_acc hbc0 rfl S₁
        exact ⟨S₁ ∪ S₂, Relation.ReflTransGen.head hab0 htail, by rw [hacc₁, Finset.union_assoc]⟩
      · rw [eq_of_reflTransGen_halted rfl hbc]
        exact ⟨S₁, Relation.ReflTransGen.single hab0, rfl⟩
  · rintro ⟨S, hrt0, rfl⟩
    simpa using reflTransGen_mcsStepRel_add_acc hrt0 rfl acc

private lemma reflTransGen_mcsInit_props {F : Type*} [Nonempty F] :
    ∀ n : ℕ, ∀ Ξ : Finset (Fin 2 → F), Ξ.card = n → ∀ s : MCSState F,
      Relation.ReflTransGen MCSStepRel (mcsInit Ξ) s →
      s.acc ⊆ Ξ ∧ s.remaining ⊆ Ξ ∧ IsCartesian s.acc := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Ξ hcard s hrt
    cases hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨Finset.empty_subset _, Finset.Subset.rfl, isCartesian_empty⟩
    | head hstep htail =>
      cases hstep with
      | stopEmpty =>
        rw [eq_of_reflTransGen_halted rfl htail]
        exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, isCartesian_empty⟩
      | @stopCartesian _ _ acc' hne hEq hunion =>
        rw [eq_of_reflTransGen_halted rfl htail]
        have hacc_eq : acc' = Ξ := by ext p; simp [hunion p]
        rw [hacc_eq]
        exact ⟨Finset.Subset.rfl, Finset.empty_subset _,
          isCartesian_iff_rowLowerSet_eq_colLowerSet.2 hEq⟩
      | @loopRow _ _ acc₁ y₀ _ hy₀ _ hunion₁ =>
        have hacc₁ : acc₁ = rowPointSet Ξ y₀ := by ext p; simp [hunion₁ p]
        rw [hacc₁] at htail
        rcases s with ⟨rem_s, acc_s, hs⟩
        obtain ⟨S, htail0, rfl⟩ := reflTransGen_mcsStepRel_shift_iff.1 htail
        have hlt : (mcsPrune Ξ y₀).card < n := hcard ▸ card_mcsPrune_lt hy₀
        obtain ⟨hS_sub, hrem_sub, hS_cart⟩ :=
          ih (mcsPrune Ξ y₀).card hlt (mcsPrune Ξ y₀) rfl ⟨rem_s, S, hs⟩ htail0
        exact ⟨Finset.union_subset (rowPointSet_subset Ξ y₀)
            (hS_sub.trans (mcsPrune_subset Ξ y₀)),
          hrem_sub.trans (mcsPrune_subset Ξ y₀),
          isCartesian_union_rowPointSet_of_subset_mcsPrune hS_sub hS_cart
            fun _ ↦ Finset.mem_union⟩

/-- Loop invariant of Algorithm MCS: at every intermediate or halted state `s` reachable from
`mcsInit Ξ` via `MCSStepRel`, the accumulator `s.acc` is a Cartesian subset of `Ξ` and
`s.remaining ⊆ Ξ`. -/
theorem isCartesian_acc_of_reflTransGen_mcsStepRel {F : Type*} [Nonempty F]
    {Ξ : Finset (Fin 2 → F)} {s : MCSState F}
    (h : Relation.ReflTransGen MCSStepRel (mcsInit Ξ) s) :
    s.acc ⊆ Ξ ∧ s.remaining ⊆ Ξ ∧ IsCartesian s.acc :=
  reflTransGen_mcsInit_props Ξ.card Ξ rfl s h

/-- Forward `MCSStepRel` execution from `mcsInit Ξ` reaches a halted state with accumulator `Ξ'`
if and only if `MCSProduces Ξ Ξ'`. -/
theorem reflTransGen_mcsStepRel_halted_iff_mcsProduces {F : Type*}
    {Ξ Ξ' : Finset (Fin 2 → F)} :
    (∃ s : MCSState F,
      Relation.ReflTransGen MCSStepRel (mcsInit Ξ) s ∧ s.halted = true ∧ s.acc = Ξ') ↔
      MCSProduces Ξ Ξ' := by
  classical
  refine ⟨fun ⟨s, hrt, hhalt, hacc⟩ ↦ ?_, fun hmcs ↦ ?_⟩
  · subst hacc
    suffices ∀ n : ℕ, ∀ Ξ₀ : Finset (Fin 2 → F), Ξ₀.card = n → ∀ t : MCSState F,
        Relation.ReflTransGen MCSStepRel (mcsInit Ξ₀) t → t.halted = true →
        MCSProduces Ξ₀ t.acc from this Ξ.card Ξ rfl s hrt hhalt
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Ξ₀ hcard t hrt₀ ht_halt
      cases hrt₀ using Relation.ReflTransGen.head_induction_on with
      | refl => simp [mcsInit_def] at ht_halt
      | head hstep htail =>
        cases hstep with
        | stopEmpty =>
          rw [eq_of_reflTransGen_halted rfl htail]; exact MCSProduces.empty
        | @stopCartesian _ _ acc' hne hEq hunion =>
          rw [eq_of_reflTransGen_halted rfl htail]
          have hacc_eq : acc' = Ξ₀ := by ext p; simp [hunion p]
          simpa only [hacc_eq] using MCSProduces.cartesian hne hEq
        | @loopRow _ _ acc₁ y₀ hne_low hy₀ hmax hunion₁ =>
          have hacc₁ : acc₁ = rowPointSet Ξ₀ y₀ := by ext p; simp [hunion₁ p]
          rw [hacc₁] at htail
          rcases t with ⟨rem_t, acc_t, ht_b⟩
          obtain ⟨S, htail0, rfl⟩ := reflTransGen_mcsStepRel_shift_iff.1 htail
          have hlt : (mcsPrune Ξ₀ y₀).card < n := hcard ▸ card_mcsPrune_lt hy₀
          exact MCSProduces.step_union hne_low hy₀ hmax
            (ih (mcsPrune Ξ₀ y₀).card hlt (mcsPrune Ξ₀ y₀) rfl ⟨rem_t, S, ht_b⟩ htail0 ht_halt)
  · refine ⟨⟨∅, Ξ', true⟩, ?_, rfl, rfl⟩
    induction hmcs with
    | empty => exact Relation.ReflTransGen.single (MCSStepRel.stopEmpty ∅)
    | cartesian hne hEq =>
      exact Relation.ReflTransGen.single (MCSStepRel.stopCartesian hne hEq (by simp))
    | @step Ξ₀ Ξ'_rest U y₀ hne_low hy₀ hmax _ hunion ih =>
      have hU_eq : U = rowPointSet Ξ₀ y₀ ∪ Ξ'_rest := by ext p; simp [hunion p]
      rw [hU_eq]
      exact Relation.ReflTransGen.head (MCSStepRel.loopRow hne_low hy₀ hmax (by simp))
        (reflTransGen_mcsStepRel_shift_iff.2 ⟨Ξ'_rest, ih, rfl⟩)

end ImperativeMCS

/-! ### 4. Canonical well-founded implementation `maxCartesianSubset` -/

section CanonicalImpl

/-- Canonical deterministic implementation of Algorithm MCS via well-founded recursion on
`Ξ.card`. -/
noncomputable def maxCartesianSubset {F : Type*} (Ξ : Finset (Fin 2 → F)) :
    Finset (Fin 2 → F) := by
  classical
  exact
    if hΞ : Ξ.Nonempty then
      if rowLowerSet Ξ = colLowerSet Ξ then
        Ξ
      else
        let hy_ne : (yCoords Ξ).Nonempty :=
          let ⟨p, hp⟩ := hΞ; ⟨p 1, mem_yCoords.2 ⟨p, hp, rfl⟩⟩
        let y₀ :=
          (Finset.exists_max_image (yCoords Ξ) (fun y ↦ (rowSlice Ξ y).card) hy_ne).choose
        rowPointSet Ξ y₀ ∪ maxCartesianSubset (mcsPrune Ξ y₀)
    else
      ∅
termination_by Ξ.card
decreasing_by
  exact card_mcsPrune_lt
    (Finset.exists_max_image (yCoords Ξ) (fun y ↦ (rowSlice Ξ y).card) hy_ne).choose_spec.1

@[simp]
theorem maxCartesianSubset_empty {F : Type*} :
    maxCartesianSubset (∅ : Finset (Fin 2 → F)) = ∅ := by
  unfold maxCartesianSubset; simp

/-- When `rowLowerSet Ξ = colLowerSet Ξ`, `maxCartesianSubset Ξ` returns `Ξ` unchanged. -/
theorem maxCartesianSubset_of_rowLowerSet_eq_colLowerSet {F : Type*} {Ξ : Finset (Fin 2 → F)}
    (hEq : rowLowerSet Ξ = colLowerSet Ξ) : maxCartesianSubset Ξ = Ξ := by
  unfold maxCartesianSubset
  by_cases hΞ : Ξ.Nonempty
  · simp [hΞ, hEq]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hΞ]; simp

/-- `maxCartesianSubset Ξ` is always a valid execution outcome of `MCSProduces Ξ`. -/
theorem mcsProduces_maxCartesianSubset {F : Type*} (Ξ : Finset (Fin 2 → F)) :
    MCSProduces Ξ (maxCartesianSubset Ξ) := by
  classical
  induction hcard : Ξ.card using Nat.strong_induction_on generalizing Ξ with
  | ind n ih =>
    unfold maxCartesianSubset
    by_cases hΞ : Ξ.Nonempty
    · by_cases hEq : rowLowerSet Ξ = colLowerSet Ξ
      · simp only [hΞ, hEq, ↓reduceDIte, ↓reduceIte]
        exact MCSProduces.cartesian hΞ hEq
      · simp only [hΞ, hEq, ↓reduceDIte, ↓reduceIte]
        set hy_ne : (yCoords Ξ).Nonempty :=
          let ⟨p, hp⟩ := hΞ; ⟨p 1, mem_yCoords.2 ⟨p, hp, rfl⟩⟩
        set hex := Finset.exists_max_image (yCoords Ξ) (fun y ↦ (rowSlice Ξ y).card) hy_ne
        obtain ⟨hy₀, hmax⟩ := hex.choose_spec
        have hlt : (mcsPrune Ξ hex.choose).card < n := hcard ▸ card_mcsPrune_lt hy₀
        convert MCSProduces.step_union hEq hy₀ hmax
          (ih (mcsPrune Ξ hex.choose).card hlt (mcsPrune Ξ hex.choose) rfl)
    · simp only [hΞ, ↓reduceDIte]
      rw [Finset.not_nonempty_iff_eq_empty.1 hΞ]
      exact MCSProduces.empty

/-- Over any nonempty type `F`, `maxCartesianSubset Ξ` is a maximal Cartesian subset of `Ξ`. -/
theorem isMaximalCartesianSubset_maxCartesianSubset {F : Type*} [Nonempty F]
    (Ξ : Finset (Fin 2 → F)) : IsMaximalCartesianSubset Ξ (maxCartesianSubset Ξ) :=
  (mcsProduces_maxCartesianSubset Ξ).isMaximalCartesianSubset

/-- `maxCartesianSubset Ξ` is nonempty whenever `Ξ` is nonempty. -/
theorem maxCartesianSubset_nonempty {F : Type*} {Ξ : Finset (Fin 2 → F)} (hΞ : Ξ.Nonempty) :
    (maxCartesianSubset Ξ).Nonempty :=
  (mcsProduces_maxCartesianSubset Ξ).nonempty hΞ

end CanonicalImpl

end Papers.arxiv_1001_1186
