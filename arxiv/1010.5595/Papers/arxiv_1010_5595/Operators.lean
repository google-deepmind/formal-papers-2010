module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof R. Apt, Jonathan A. Zvesper, "The
   Role of Monotonicity in the Epistemic Analysis of Strategic Games", arXiv:1010.5595 (v2),
   https://arxiv.org/abs/1010.5595, DOI: https://doi.org/10.3390/g1040381. Original paper
   copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.FixedPoints
public import Mathlib.Order.TransfiniteIteration
public import Mathlib.SetTheory.Ordinal.FixedPointApproximants

/-!
# Transfinite Operators on Complete Lattices

Formalizes the lattice-theoretic operator theory from Section 2.4 of `arXiv:1010.5595v2` (Apt and
Zvesper, "The Role of Monotonicity in the Epistemic Analysis of Strategic Games") under standard
Lean axioms: Note 1, Tarski's Fixpoint Theorem, Lemma 1, and Equation (3).

## Main declarations

- `Papers.arxiv_1010_5595.IsContracting`, `Papers.arxiv_1010_5595.IsPostFixpoint`:
  contracting operators (`∀ x, T x ≤ x`) and post-fixpoints (`x ≤ T x`), with `_def` and `_iff`
  characterizations.
- `Papers.arxiv_1010_5595.downIterate`: downward transfinite iteration starting from `⊤`
  (`downIterate_zero`, `downIterate_succ`, `downIterate_limit`), bridged to Mathlib's
  `OrdinalApprox.gfpApprox` via `downIterate_eq_gfpApprox`.
- `Papers.arxiv_1010_5595.HasOutcome`, `Papers.arxiv_1010_5595.closureOrdinal`,
  `Papers.arxiv_1010_5595.outcome`: stabilization predicate, closure ordinal, and outcome of an
  operator, with `isFixedPt_outcome`, `downIterate_eq_outcome_of_le`, and
  `outcome_eq_downIterate_of_isFixedPt`.
- `Papers.arxiv_1010_5595.hasOutcome_of_contracting`,
  `Papers.arxiv_1010_5595.isFixedPt_outcome_of_contracting`: Note 1 (label: `note:con`,
  `az10-final.tex:479-483`), existence of the outcome and fixpoint property for every contracting
  operator.
- `Papers.arxiv_1010_5595.hasOutcome_of_monotone`,
  `Papers.arxiv_1010_5595.outcome_eq_gfp`,
  `Papers.arxiv_1010_5595.outcome_eq_sSup_postFixpoints`,
  `Papers.arxiv_1010_5595.le_outcome_of_isPostFixpoint`,
  `Papers.arxiv_1010_5595.isGreatest_outcome_fixpoints`: Tarski's fixpoint theorem
  (`az10-final.tex:466-473`) identifying the downward outcome of a monotone operator with its
  greatest fixpoint and the supremum of its post-fixpoints.
- `Papers.arxiv_1010_5595.downIterate_le_downIterate`,
  `Papers.arxiv_1010_5595.outcome_le_of_le_of_monotone_of_contracting`: Equation (3)
  (label: `equ:inc`, `az10-final.tex:502-505`) and Lemma 1 (label: `lem:inc`,
  `az10-final.tex:489-499`), pointwise order preservation from a monotone operator to a
  contracting majorant.
- `Papers.arxiv_1010_5595.witnessMonotoneOp`,
  `Papers.arxiv_1010_5595.witnessContractingOp`: concrete `Set Bool` witnesses illustrating
  strict outcome comparison, non-monotonicity of contracting operators, and absence of a
  greatest fixpoint for contracting operators.
-/

public section

namespace Papers.arxiv_1010_5595

universe u

section OperatorDefinitions

/-- An operator `T : D → D` is contracting when `T x ≤ x` holds for every `x : D`. -/
@[expose] def IsContracting {D : Type u} [LE D] (T : D → D) : Prop :=
  ∀ x : D, T x ≤ x

/-- Definitional equality for `IsContracting`. -/
theorem isContracting_def {D : Type u} [LE D] (T : D → D) :
    IsContracting T = ∀ x : D, T x ≤ x :=
  rfl

/-- Logical characterization of a contracting operator. -/
@[simp, grind =]
theorem isContracting_iff {D : Type u} [LE D] {T : D → D} :
    IsContracting T ↔ ∀ x : D, T x ≤ x :=
  Iff.rfl

/-- An element `x : D` is a post-fixpoint of `T : D → D` when `x ≤ T x`. -/
@[expose] def IsPostFixpoint {D : Type u} [LE D] (T : D → D) (x : D) : Prop :=
  x ≤ T x

/-- Definitional equality for `IsPostFixpoint`. -/
theorem isPostFixpoint_def {D : Type u} [LE D] (T : D → D) (x : D) :
    IsPostFixpoint T x = (x ≤ T x) :=
  rfl

/-- Logical characterization of a post-fixpoint. -/
@[simp, grind =]
theorem isPostFixpoint_iff {D : Type u} [LE D] {T : D → D} {x : D} :
    IsPostFixpoint T x ↔ x ≤ T x :=
  Iff.rfl

end OperatorDefinitions

section TransfiniteDownwardIteration

variable {D : Type u} [CompleteLattice D]

/-- Downward transfinite iteration of `T : D → D` starting at `⊤`, taking `T` at successor
ordinals and infima over predecessors at limit ordinals. -/
@[expose] noncomputable def downIterate (T : D → D) (α : Ordinal.{u}) : D :=
  infTransfiniteIterate T α ⊤

/-- Definitional equality for `downIterate`. -/
theorem downIterate_def (T : D → D) (α : Ordinal.{u}) :
    downIterate T α = infTransfiniteIterate T α ⊤ :=
  rfl

/-- The zeroth downward iterate of `T` is `⊤`. -/
@[simp]
theorem downIterate_zero (T : D → D) : downIterate T 0 = ⊤ := by
  rw [downIterate_def, ← Ordinal.bot_eq_zero, infTransfiniteIterate_bot]

/-- Each successor downward iterate applies `T` to the previous iterate. -/
theorem downIterate_succ (T : D → D) (α : Ordinal.{u}) :
    downIterate T (α + 1) = T (downIterate T α) := by
  rw [downIterate_def, ← Order.succ_eq_add_one, infTransfiniteIterate_succ]
  rfl

/-- At a limit ordinal `β`, the downward iterate is the infimum of all earlier iterates. -/
theorem downIterate_limit (T : D → D) {β : Ordinal.{u}} (hβ : Order.IsSuccLimit β) :
    downIterate T β = ⨅ α : Set.Iio β, downIterate T α.1 := by
  rw [downIterate_def, infTransfiniteIterate_limit _ _ hβ]
  rfl

/-- For a monotone endomorphism `T : D →o D`, `downIterate T` coincides with
`OrdinalApprox.gfpApprox T ⊤`. -/
theorem downIterate_eq_gfpApprox (T : D →o D) (α : Ordinal.{u}) :
    downIterate T α = OrdinalApprox.gfpApprox T ⊤ α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [downIterate_zero, OrdinalApprox.gfpApprox_zero]
  | add_one α ih =>
    rw [downIterate_succ, OrdinalApprox.gfpApprox_add_one T le_top, ih]
  | limit β hβ ih =>
    rw [downIterate_limit T hβ, OrdinalApprox.gfpApprox_of_isSuccLimit T hβ]
    exact iInf_congr fun α ↦ ih α.1 α.2

/-- Predicate asserting that downward iteration of `T` stabilizes at some ordinal. -/
@[expose] def HasOutcome (T : D → D) : Prop :=
  ∃ α : Ordinal.{u}, downIterate T (α + 1) = downIterate T α

/-- Definitional equality for `HasOutcome`. -/
theorem hasOutcome_def (T : D → D) :
    HasOutcome T = ∃ α : Ordinal.{u}, downIterate T (α + 1) = downIterate T α :=
  rfl

/-- Characterization of `HasOutcome` via existence of a stabilizing ordinal step. -/
@[simp, grind =]
theorem hasOutcome_iff {T : D → D} :
    HasOutcome T ↔ ∃ α : Ordinal.{u}, downIterate T (α + 1) = downIterate T α :=
  Iff.rfl

/-- The closure ordinal of `T`: the least ordinal `α` where `downIterate T (α + 1)` equals
`downIterate T α` (meaningful when `HasOutcome T` holds). -/
@[expose] noncomputable def closureOrdinal (T : D → D) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | downIterate T (α + 1) = downIterate T α}

/-- Definitional equality for `closureOrdinal`. -/
theorem closureOrdinal_def (T : D → D) :
    closureOrdinal T = sInf {α : Ordinal.{u} | downIterate T (α + 1) = downIterate T α} :=
  rfl

/-- The outcome of downward transfinite iteration of `T`, evaluated at `closureOrdinal T`. -/
@[expose] noncomputable def outcome (T : D → D) : D :=
  downIterate T (closureOrdinal T)

/-- Definitional equality for `outcome`. -/
theorem outcome_def (T : D → D) : outcome T = downIterate T (closureOrdinal T) :=
  rfl

/-- When `T` has an outcome, downward iteration stabilizes at `closureOrdinal T`. -/
theorem downIterate_closureOrdinal_succ {T : D → D} (h : HasOutcome T) :
    downIterate T (closureOrdinal T + 1) = downIterate T (closureOrdinal T) :=
  csInf_mem (show {α : Ordinal.{u} | downIterate T (α + 1) = downIterate T α}.Nonempty from h)

/-- Any ordinal at which downward iteration stabilizes bounds `closureOrdinal T` from above. -/
theorem closureOrdinal_le {T : D → D} {α : Ordinal.{u}}
    (hα : downIterate T (α + 1) = downIterate T α) :
    closureOrdinal T ≤ α :=
  csInf_le (OrderBot.bddBelow _) hα

/-- When `T` has an outcome, `outcome T` is a fixpoint of `T`. -/
theorem isFixedPt_outcome {T : D → D} (h : HasOutcome T) : Function.IsFixedPt T (outcome T) := by
  rw [Function.IsFixedPt, outcome_def, ← downIterate_succ T (closureOrdinal T)]
  exact downIterate_closureOrdinal_succ h

/-- Any operator whose downward iteration is antitone reaches a stabilizing ordinal. -/
theorem hasOutcome_of_antitone {T : D → D} (hanti : Antitone (downIterate T)) :
    HasOutcome T := by
  have hninj := Cardinal.not_injective_limitation_set (downIterate T)
  rw [Set.injOn_iff_injective, Function.not_injective_iff] at hninj
  obtain ⟨a, b, hab, hne⟩ := hninj
  have hab' : downIterate T a.1 = downIterate T b.1 := hab
  have hne' : a.1 ≠ b.1 := fun h ↦ hne (Subtype.ext h)
  rcases lt_or_gt_of_ne hne' with hltab | hltba
  · refine ⟨a.1, le_antisymm (hanti (lt_add_one a.1).le) ?_⟩
    exact hab' ▸ hanti (Order.add_one_le_iff.mpr hltab)
  · refine ⟨b.1, le_antisymm (hanti (lt_add_one b.1).le) ?_⟩
    exact hab'.symm ▸ hanti (Order.add_one_le_iff.mpr hltba)

/-- If `downIterate T` is antitone, then every iterate at or above `closureOrdinal T` equals
`outcome T`. -/
theorem downIterate_eq_outcome_of_le {T : D → D} (hanti : Antitone (downIterate T))
    {α : Ordinal.{u}} (hα : closureOrdinal T ≤ α) :
    downIterate T α = outcome T := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    have hc : closureOrdinal T = 0 := le_zero_iff.mp hα
    rw [outcome_def, hc]
  | add_one β ih =>
    rcases eq_or_lt_of_le hα with heq | hlt
    · rw [outcome_def, heq]
    · have hβ : closureOrdinal T ≤ β := Order.lt_add_one_iff.mp hlt
      rw [downIterate_succ, ih hβ, isFixedPt_outcome (hasOutcome_of_antitone hanti)]
  | limit β hβ ih =>
    rcases eq_or_lt_of_le hα with heq | hlt
    · rw [outcome_def, heq]
    · rw [downIterate_limit T hβ]
      refine le_antisymm ?_ ?_
      · exact iInf_le (fun γ : Set.Iio β ↦ downIterate T γ.1) ⟨closureOrdinal T, hlt⟩
      · refine le_iInf fun γ ↦ ?_
        rcases le_or_gt γ.1 (closureOrdinal T) with hle | hgt
        · exact (hanti hle).trans_eq' (outcome_def T)
        · exact (ih γ.1 γ.2 hgt.le).ge

/-- If `downIterate T` is antitone and stabilizes at `α`, then `outcome T = downIterate T α`. -/
theorem outcome_eq_downIterate_of_isFixedPt {T : D → D} (hanti : Antitone (downIterate T))
    {α : Ordinal.{u}} (hα : downIterate T (α + 1) = downIterate T α) :
    outcome T = downIterate T α :=
  (downIterate_eq_outcome_of_le hanti (closureOrdinal_le hα)).symm

end TransfiniteDownwardIteration

section OutcomesAndFixpoints

variable {D : Type u} [CompleteLattice D]

/-- Downward iteration of a contracting operator is antitone across ordinals. -/
theorem antitone_downIterate_of_contracting {T : D → D} (hT : IsContracting T) :
    Antitone (downIterate T) :=
  infTransfiniteIterate_antitone ⊤ hT

/-- Downward iteration of a monotone operator is antitone across ordinals. -/
theorem antitone_downIterate_of_monotone {T : D → D} (hT : Monotone T) :
    Antitone (downIterate T) := by
  intro α β hαβ
  have hα := downIterate_eq_gfpApprox (⟨T, hT⟩ : D →o D) α
  have hβ := downIterate_eq_gfpApprox (⟨T, hT⟩ : D →o D) β
  dsimp at hα hβ
  rw [hα, hβ]
  exact OrdinalApprox.gfpApprox_anti_right (f := (⟨T, hT⟩ : D →o D)) (x := (⊤ : D)) hαβ

/-- **Note 1** (label: `note:con`, `az10-final.tex:479-483`): every contracting operator on a
complete lattice has an outcome. -/
theorem hasOutcome_of_contracting {T : D → D} (hT : IsContracting T) : HasOutcome T :=
  hasOutcome_of_antitone (antitone_downIterate_of_contracting hT)

/-- The outcome of a contracting operator is a fixpoint of that operator. -/
theorem isFixedPt_outcome_of_contracting {T : D → D} (hT : IsContracting T) :
    Function.IsFixedPt T (outcome T) :=
  isFixedPt_outcome (hasOutcome_of_contracting hT)

/-- Every monotone operator on a complete lattice has an outcome. -/
theorem hasOutcome_of_monotone {T : D → D} (hT : Monotone T) : HasOutcome T :=
  hasOutcome_of_antitone (antitone_downIterate_of_monotone hT)

/-- The outcome of a monotone operator is a fixpoint of that operator. -/
theorem isFixedPt_outcome_of_monotone {T : D → D} (hT : Monotone T) :
    Function.IsFixedPt T (outcome T) :=
  isFixedPt_outcome (hasOutcome_of_monotone hT)

/-- The downward outcome of a bundled monotone operator `T : D →o D` equals `T.gfp`. -/
theorem outcome_eq_gfp (T : D →o D) : outcome T = T.gfp := by
  let o : Ordinal.{u} := Cardinal.ord (Order.succ (Cardinal.mk D))
  have hdo : downIterate T o = T.gfp :=
    (downIterate_eq_gfpApprox T o).trans (OrdinalApprox.gfpApprox_ord_eq_gfp T)
  have hfix : downIterate T (o + 1) = downIterate T o := by
    rw [downIterate_succ, hdo, T.map_gfp]
  exact (outcome_eq_downIterate_of_isFixedPt
    (antitone_downIterate_of_monotone T.monotone) hfix).trans hdo

/-- The downward outcome of a monotone operator equals the supremum of all its post-fixpoints. -/
theorem outcome_eq_sSup_postFixpoints {T : D → D} (hT : Monotone T) :
    outcome T = sSup {x : D | x ≤ T x} :=
  outcome_eq_gfp ⟨T, hT⟩

/-- Every post-fixpoint of a monotone operator lies below its downward outcome. -/
theorem le_outcome_of_isPostFixpoint {T : D → D} (hT : Monotone T) {x : D} (hx : x ≤ T x) :
    x ≤ outcome T := by
  have h := outcome_eq_gfp ⟨T, hT⟩
  change outcome T = (⟨T, hT⟩ : D →o D).gfp at h
  rw [h]
  exact OrderHom.le_gfp ⟨T, hT⟩ hx

/-- The downward outcome of a monotone operator is the greatest element of its fixpoint set. -/
theorem isGreatest_outcome_fixpoints {T : D → D} (hT : Monotone T) :
    IsGreatest (Function.fixedPoints T) (outcome T) := by
  have h := outcome_eq_gfp ⟨T, hT⟩
  change outcome T = (⟨T, hT⟩ : D →o D).gfp at h
  rw [h]
  exact (⟨T, hT⟩ : D →o D).isGreatest_gfp

/-- The downward outcome of a monotone operator is the greatest element of its post-fixpoint
set. -/
theorem isGreatest_outcome_postFixpoints {T : D → D} (hT : Monotone T) :
    IsGreatest {x : D | x ≤ T x} (outcome T) := by
  have h := outcome_eq_gfp ⟨T, hT⟩
  change outcome T = (⟨T, hT⟩ : D →o D).gfp at h
  rw [h]
  exact (⟨T, hT⟩ : D →o D).isGreatest_gfp_le

/-- **Equation (3)** (label: `equ:inc`, `az10-final.tex:502-505`): if `T₁ ≤ T₂` pointwise and
`T₁` is monotone, then every downward iterate of `T₁` lies below the corresponding downward
iterate of `T₂`. -/
theorem downIterate_le_downIterate {T₁ T₂ : D → D} (hle : ∀ x, T₁ x ≤ T₂ x) (h₁ : Monotone T₁)
    (α : Ordinal.{u}) :
    downIterate T₁ α ≤ downIterate T₂ α := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [downIterate_zero, downIterate_zero]
  | add_one α ih =>
    rw [downIterate_succ, downIterate_succ]
    exact (h₁ ih).trans (hle (downIterate T₂ α))
  | limit β hβ ih =>
    rw [downIterate_limit T₁ hβ, downIterate_limit T₂ hβ]
    exact iInf_mono fun α ↦ ih α.1 α.2

/-- **Lemma 1** (label: `lem:inc`, `az10-final.tex:489-499`): if `T₁ ≤ T₂` pointwise with `T₁`
monotone and `T₂` contracting, then the outcome of `T₁` lies below the outcome of `T₂`. -/
theorem outcome_le_of_le_of_monotone_of_contracting {T₁ T₂ : D → D} (hle : ∀ x, T₁ x ≤ T₂ x)
    (h₁ : Monotone T₁) (h₂ : IsContracting T₂) :
    outcome T₁ ≤ outcome T₂ := by
  let α : Ordinal.{u} := max (closureOrdinal T₁) (closureOrdinal T₂)
  have h1 : downIterate T₁ α = outcome T₁ :=
    downIterate_eq_outcome_of_le (antitone_downIterate_of_monotone h₁) (le_max_left _ _)
  have h2 : downIterate T₂ α = outcome T₂ :=
    downIterate_eq_outcome_of_le (antitone_downIterate_of_contracting h₂) (le_max_right _ _)
  calc
    outcome T₁ = downIterate T₁ α := h1.symm
    _ ≤ downIterate T₂ α := downIterate_le_downIterate hle h₁ α
    _ = outcome T₂ := h2

end OutcomesAndFixpoints

section OperatorWitnesses

/-- A monotone operator on `Set Bool` reaching `∅` in two downward steps (`⊤ ↦ {true} ↦ ∅`). -/
@[expose] def witnessMonotoneOp (S : Set Bool) : Set Bool :=
  {b | b = true ∧ false ∈ S ∧ true ∈ S}

/-- A contracting, non-monotone operator on `Set Bool` above `witnessMonotoneOp` whose downward
iteration stabilizes at `{true}` while leaving `{false}` as an incomparable fixpoint. -/
@[expose] def witnessContractingOp (S : Set Bool) : Set Bool :=
  {b | (b = true ∧ true ∈ S) ∨ (b = false ∧ false ∈ S ∧ true ∉ S)}

/-- `witnessMonotoneOp` is monotone. -/
theorem monotone_witnessMonotoneOp : Monotone witnessMonotoneOp := by
  intro S₁ S₂ h b ⟨hb, hf, ht⟩
  exact ⟨hb, h hf, h ht⟩

/-- `witnessContractingOp` is contracting. -/
theorem isContracting_witnessContractingOp : IsContracting witnessContractingOp := by
  intro S b hb
  rcases hb with ⟨rfl, ht⟩ | ⟨rfl, hf, _⟩ <;> assumption

/-- `witnessContractingOp` is not monotone (`{false} ⊆ Set.univ`, yet `false` is kept in
`witnessContractingOp {false}` and removed in `witnessContractingOp Set.univ`). -/
theorem not_monotone_witnessContractingOp : ¬ Monotone witnessContractingOp := by
  intro hmono
  have hsub : witnessContractingOp {false} ⊆ witnessContractingOp Set.univ :=
    hmono (Set.subset_univ _)
  have hmem : false ∈ witnessContractingOp {false} := Or.inr ⟨rfl, rfl, by simp⟩
  have hbad := hsub hmem
  simp [witnessContractingOp] at hbad

/-- `witnessMonotoneOp` lies pointwise below `witnessContractingOp`. -/
theorem witnessMonotoneOp_le_witnessContractingOp (S : Set Bool) :
    witnessMonotoneOp S ≤ witnessContractingOp S := by
  intro b ⟨hb, _, ht⟩
  exact Or.inl ⟨hb, ht⟩

/-- The downward outcome of `witnessMonotoneOp` is `∅`. -/
theorem outcome_witnessMonotoneOp : outcome witnessMonotoneOp = ∅ := by
  have h1 : downIterate witnessMonotoneOp 1 = {true} := by
    rw [← zero_add (1 : Ordinal), downIterate_succ, downIterate_zero]
    ext b
    cases b <;> simp [witnessMonotoneOp]
  have h2 : downIterate witnessMonotoneOp 2 = ∅ := by
    have h12 : (2 : Ordinal) = 1 + 1 := one_add_one_eq_two.symm
    rw [h12, downIterate_succ, h1]
    ext b
    cases b <;> simp [witnessMonotoneOp]
  have h3 : downIterate witnessMonotoneOp (2 + 1) = downIterate witnessMonotoneOp 2 := by
    rw [downIterate_succ, h2]
    ext b
    cases b <;> simp [witnessMonotoneOp]
  exact (outcome_eq_downIterate_of_isFixedPt
    (antitone_downIterate_of_monotone monotone_witnessMonotoneOp) h3).trans h2

/-- The downward outcome of `witnessContractingOp` is `{true}`. -/
theorem outcome_witnessContractingOp : outcome witnessContractingOp = {true} := by
  have h1 : downIterate witnessContractingOp 1 = {true} := by
    rw [← zero_add (1 : Ordinal), downIterate_succ, downIterate_zero]
    ext b
    cases b <;> simp [witnessContractingOp]
  have h2 : downIterate witnessContractingOp (1 + 1) = downIterate witnessContractingOp 1 := by
    rw [downIterate_succ, h1]
    ext b
    cases b <;> simp [witnessContractingOp]
  exact (outcome_eq_downIterate_of_isFixedPt
    (antitone_downIterate_of_contracting isContracting_witnessContractingOp) h2).trans h1

/-- Strict outcome inequality for the witness pair: `outcome witnessMonotoneOp < outcome
witnessContractingOp`. -/
theorem outcome_witnessMonotoneOp_lt_witnessContractingOp :
    outcome witnessMonotoneOp < outcome witnessContractingOp := by
  rw [outcome_witnessMonotoneOp, outcome_witnessContractingOp]
  exact Set.empty_ssubset.mpr ⟨true, Set.mem_singleton true⟩

/-- Unlike monotone operators, `witnessContractingOp` has no greatest fixpoint: both `{false}`
and `{true}` are fixpoints, while `Set.univ` is not. -/
theorem not_exists_isGreatest_fixedPoints_witnessContractingOp :
    ¬ ∃ m, IsGreatest (Function.fixedPoints witnessContractingOp) m := by
  rintro ⟨m, hmfix, hmmax⟩
  have hf : ({false} : Set Bool) ∈ Function.fixedPoints witnessContractingOp := by
    ext b
    cases b <;> simp [witnessContractingOp]
  have ht : ({true} : Set Bool) ∈ Function.fixedPoints witnessContractingOp := by
    ext b
    cases b <;> simp [witnessContractingOp]
  have huniv : m = Set.univ := by
    ext b
    cases b
    · exact iff_of_true (hmmax hf rfl) trivial
    · exact iff_of_true (hmmax ht rfl) trivial
  have hfix : witnessContractingOp Set.univ = Set.univ := huniv ▸ hmfix
  have hfalse : false ∈ witnessContractingOp Set.univ := by
    rw [hfix]
    trivial
  simp [witnessContractingOp] at hfalse

end OperatorWitnesses

end Papers.arxiv_1010_5595
