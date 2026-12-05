module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. Philip Dawid and Vanessa Didelez,
"Identifying the consequences of dynamic treatment strategies: A decision-theoretic overview",
Statistics Surveys 4 (2010), 184-231, DOI: 10.1214/10-SS081, arXiv:1010.3425 (v1),
https://arxiv.org/abs/1010.3425. Original paper copyright (c) 2010 A. Philip Dawid and
Vanessa Didelez, licensed under Creative Commons Attribution 3.0 Unported (CC BY 3.0)
(https://creativecommons.org/licenses/by/3.0/), provided without warranties (see Sections 5-6
of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1010_3425.SequentialModel

/-!
# Active Partial-History Sets, Step-Wise Action Positivity, and Bridge Sequences

Formalization of the action-kernel specification, active partial-history indicator `γ` and support
set `Γ`, step-wise action positivity (`Condition 8.1`), and interpolating bridge-distribution
sequences (`IsBridgeDistSeq`) from Section 8.1 of `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`),
proved under standard Lean axioms.

## Main declarations

- **Action-kernel specifications and active history set `Γ`**: `IsActionKernelSpec`,
  `isActionKernelSpec_actStepCondProb`,
  `isActionKernelSpec_actionKernel`, `inGammaAfterAct`, `inGammaBeforeAct`, `gammaAfterAct`,
  `inGammaAfterAct_subset_obs`, `inGammaAfterAct_zero`, `inGammaAfterAct_anti`,
  `gammaAfterAct_eq_zero_mono`.
- **Step-wise action positivity and bridge sequences (`\label{eq:0=e}`–
  `\label{eq:y}`)**: `HasStepActionPositivity`, `HasStepActionPositivity.inGammaAfterAct_succ`,
  `IsBridgeDistSeq`, `IsBridgeDistSeq.inGammaAfterAct_iff_and_pos`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:grec}`, `\label{eq:y}`:
  `IsActionKernelSpec`, `inGammaAfterAct`, `inGammaBeforeAct`, `gammaAfterAct`,
  `HasStepActionPositivity`, `IsBridgeDistSeq`, `IsBridgeDistSeq.inGammaAfterAct_iff_and_pos`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph ProbabilityTheory
open scoped BigOperators

section BridgeSequence
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
/-- A family `πe` of stage-wise interventional action kernels is well-specified if each `πe j` is
pointwise nonnegative and depends only on `histAfterAct N (j.1 + 1)`. -/
def IsActionKernelSpec (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) : Prop :=
  (∀ (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v), 0 ≤ πe j x) ∧
    ∀ j : Fin N, DependsOn (πe j) (histAfterAct N (j.1 + 1))
/-- Definitional unfolding of `IsActionKernelSpec`. -/
lemma isActionKernelSpec_def (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) :
    IsActionKernelSpec πe =
      ((∀ (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v), 0 ≤ πe j x) ∧
        ∀ j : Fin N, DependsOn (πe j) (histAfterAct N (j.1 + 1))) := rfl
@[simp, grind =] lemma isActionKernelSpec_iff
    {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ} :
    IsActionKernelSpec πe ↔
      (∀ (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v), 0 ≤ πe j x) ∧
        ∀ j : Fin N, DependsOn (πe j) (histAfterAct N (j.1 + 1)) := Iff.rfl
/-- Pointwise nonnegativity projection for `IsActionKernelSpec`. -/
lemma IsActionKernelSpec.nonneg {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hπ : IsActionKernelSpec πe) (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v) :
    0 ≤ πe j x := hπ.1 j x
/-- Prefix-dependence projection for `IsActionKernelSpec`. -/
lemma IsActionKernelSpec.dependsOn {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hπ : IsActionKernelSpec πe) (j : Fin N) :
    DependsOn (πe j) (histAfterAct N (j.1 + 1)) := hπ.2 j
/-- The empirical action-step conditional probabilities `actStepCondProb pe` of any pointwise
nonnegative joint function `pe` satisfy `IsActionKernelSpec`. -/
theorem isActionKernelSpec_actStepCondProb [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
    {pe : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hpe : ∀ x, 0 ≤ pe x) :
    IsActionKernelSpec (actStepCondProb pe) :=
  ⟨fun j x ↦ actStepCondProb_nonneg hpe j x, fun j ↦ dependsOn_actStepCondProb pe j⟩
/-- The `{0, 1}` action kernel `g.actionKernel` of any non-randomized `DynamicStrategy` satisfies
`IsActionKernelSpec`. -/
theorem isActionKernelSpec_actionKernel (g : DynamicStrategy L A) :
    IsActionKernelSpec g.actionKernel := ⟨g.actionKernel_nonneg, g.dependsOn_actionKernel⟩
/-- Under `IsActionKernelSpec πe`, the prefix action-kernel product up to stage `m` is strictly
positive iff every factor `πe j x` with `j.1 < m` is strictly positive. -/
theorem IsActionKernelSpec.prod_pos_iff {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hπ : IsActionKernelSpec πe) (m : ℕ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    0 < (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), πe j x) ↔
      ∀ j : Fin N, j.1 < m → 0 < πe j x := by
  refine ⟨fun hpos j hj ↦ ?_, fun hall ↦
    Finset.prod_pos fun j hj ↦ hall j (Finset.mem_filter.mp hj).2⟩
  by_contra! hle
  exact hpos.ne' (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    (le_antisymm hle (hπ.nonneg j x)))
section WithFiniteCoords
variable [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
/-- Membership of the post-action history `(l̄_m, ā_m)` of `x` in `Γ`: both the observational
marginal on `histAfterAct N m` and the prefix action-kernel product over `j.1 < m` are positive. -/
def inGammaAfterAct (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) (m : ℕ)
    (x : ∀ v : SeqVar N, seqSpace L A v) : Prop :=
  0 < cylinderMarginal po (histAfterAct N m) x ∧
    0 < ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), πe j x
/-- Definitional unfolding of `inGammaAfterAct`. -/
lemma inGammaAfterAct_def (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) (m : ℕ)
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    inGammaAfterAct po πe m x = (0 < cylinderMarginal po (histAfterAct N m) x ∧
      0 < ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), πe j x) := rfl
@[simp, grind =] lemma inGammaAfterAct_iff {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ} {m : ℕ}
    {x : ∀ v : SeqVar N, seqSpace L A v} :
    inGammaAfterAct po πe m x ↔ 0 < cylinderMarginal po (histAfterAct N m) x ∧
      0 < ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), πe j x := Iff.rfl
/-- Membership of the pre-action history `(l̄_{m+1}, ā_m)` of `x` in `Γ`: both the observational
marginal on `histBeforeAct N m` and the prefix action-kernel product over `j.1 < m` are positive. -/
def inGammaBeforeAct (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) (m : ℕ)
    (x : ∀ v : SeqVar N, seqSpace L A v) : Prop :=
  0 < cylinderMarginal po (histBeforeAct N m) x ∧
    0 < ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), πe j x
/-- Definitional unfolding of `inGammaBeforeAct`. -/
lemma inGammaBeforeAct_def (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) (m : ℕ)
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    inGammaBeforeAct po πe m x = (0 < cylinderMarginal po (histBeforeAct N m) x ∧
      0 < ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), πe j x) := rfl
@[simp, grind =] lemma inGammaBeforeAct_iff {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ} {m : ℕ}
    {x : ∀ v : SeqVar N, seqSpace L A v} :
    inGammaBeforeAct po πe m x ↔ 0 < cylinderMarginal po (histBeforeAct N m) x ∧
      0 < ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), πe j x := Iff.rfl
/-- Indicator function `γ(l̄_m, ā_m) ∈ {0, 1}` of `inGammaAfterAct po πe m`. -/
noncomputable def gammaAfterAct (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) (m : ℕ)
    (x : ∀ v : SeqVar N, seqSpace L A v) : ℝ := by
  classical exact if inGammaAfterAct po πe m x then 1 else 0
/-- Definitional unfolding of `gammaAfterAct`. -/
lemma gammaAfterAct_def (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) (m : ℕ) :
    gammaAfterAct po πe m = fun x ↦ by
      classical exact if inGammaAfterAct po πe m x then 1 else 0 := rfl
section GammaProperties
variable {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
  {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ}
lemma gammaAfterAct_of_inGammaAfterAct {m : ℕ} {x : ∀ v : SeqVar N, seqSpace L A v}
    (h : inGammaAfterAct po πe m x) : gammaAfterAct po πe m x = 1 := by
  dsimp only [gammaAfterAct]; exact ite_eq_left h
lemma gammaAfterAct_of_not_inGammaAfterAct {m : ℕ} {x : ∀ v : SeqVar N, seqSpace L A v}
    (h : ¬ inGammaAfterAct po πe m x) : gammaAfterAct po πe m x = 0 := by
  dsimp only [gammaAfterAct]; exact ite_eq_right h
@[simp, grind =] lemma gammaAfterAct_eq_one_iff {m : ℕ} {x : ∀ v : SeqVar N, seqSpace L A v} :
    gammaAfterAct po πe m x = 1 ↔ inGammaAfterAct po πe m x := by
  by_cases h : inGammaAfterAct po πe m x
  · rw [gammaAfterAct_of_inGammaAfterAct h]; exact iff_of_true rfl h
  · rw [gammaAfterAct_of_not_inGammaAfterAct h]; exact iff_of_false zero_ne_one h
@[simp, grind =] lemma gammaAfterAct_eq_zero_iff {m : ℕ} {x : ∀ v : SeqVar N, seqSpace L A v} :
    gammaAfterAct po πe m x = 0 ↔ ¬ inGammaAfterAct po πe m x := by
  by_cases h : inGammaAfterAct po πe m x
  · rw [gammaAfterAct_of_inGammaAfterAct h]; exact iff_of_false one_ne_zero (not_not.mpr h)
  · rw [gammaAfterAct_of_not_inGammaAfterAct h]; exact iff_of_true rfl h
/-- Inclusion `Γ ⊆ O`: every active post-action history in `inGammaAfterAct` has strictly positive
observational marginal. -/
theorem inGammaAfterAct_subset_obs {m : ℕ} {x : ∀ v : SeqVar N, seqSpace L A v}
    (h : inGammaAfterAct po πe m x) : 0 < cylinderMarginal po (histAfterAct N m) x := h.1
/-- Under any probability distribution `po`, the empty initial history at stage `0` lies in
`inGammaAfterAct po πe 0`. -/
theorem inGammaAfterAct_zero (hpo : IsProbDist po)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (x : ∀ v : SeqVar N, seqSpace L A v) : inGammaAfterAct po πe 0 x := by
  rw [inGammaAfterAct_iff, histAfterAct_zero, cylinderMarginal_empty, hpo.sum_eq_one]
  have hemp : Finset.univ.filter (fun j : Fin N ↦ j.1 < 0) = ∅ := by ext j; simp
  rw [hemp, Finset.prod_empty]; exact ⟨zero_lt_one, zero_lt_one⟩
/-- Coordinate invariance of `inGammaAfterAct po πe m` across trajectories agreeing on
`histAfterAct N m`. -/
theorem IsActionKernelSpec.inGammaAfterAct_congr (hπ : IsActionKernelSpec πe) {m : ℕ}
    {x₁ x₂ : ∀ v : SeqVar N, seqSpace L A v} (hxy : ∀ v ∈ histAfterAct N m, x₁ v = x₂ v) :
    inGammaAfterAct po πe m x₁ ↔ inGammaAfterAct po πe m x₂ := by
  rw [inGammaAfterAct_iff, inGammaAfterAct_iff,
    dependsOn_cylinderMarginal po (histAfterAct N m) hxy]
  have hprod : (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), πe j x₁) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), πe j x₂ :=
    Finset.prod_congr rfl fun j hj ↦
      hπ.dependsOn j fun v hv ↦ hxy v (histAfterAct_mono (Finset.mem_filter.mp hj).2 hv)
  rw [hprod]
/-- Under `IsActionKernelSpec πe`, `gammaAfterAct po πe m` depends only on `histAfterAct N m`. -/
theorem IsActionKernelSpec.dependsOn_gammaAfterAct
    (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (hπ : IsActionKernelSpec πe) (m : ℕ) :
    DependsOn (gammaAfterAct po πe m) (histAfterAct N m) := fun x₁ x₂ hxy ↦ by
  by_cases h₁ : inGammaAfterAct po πe m x₁
  · rw [gammaAfterAct_of_inGammaAfterAct h₁,
      gammaAfterAct_of_inGammaAfterAct ((hπ.inGammaAfterAct_congr hxy).mp h₁)]
  · rw [gammaAfterAct_of_not_inGammaAfterAct h₁,
      gammaAfterAct_of_not_inGammaAfterAct (mt (hπ.inGammaAfterAct_congr hxy).mpr h₁)]
/-- Coordinate invariance of `inGammaBeforeAct po πe m` across trajectories agreeing on
`histBeforeAct N m`. -/
theorem IsActionKernelSpec.inGammaBeforeAct_congr (hπ : IsActionKernelSpec πe) {m : ℕ}
    {x₁ x₂ : ∀ v : SeqVar N, seqSpace L A v} (hxy : ∀ v ∈ histBeforeAct N m, x₁ v = x₂ v) :
    inGammaBeforeAct po πe m x₁ ↔ inGammaBeforeAct po πe m x₂ := by
  rw [inGammaBeforeAct_iff, inGammaBeforeAct_iff,
    dependsOn_cylinderMarginal po (histBeforeAct N m) hxy]
  have hprod : (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), πe j x₁) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), πe j x₂ :=
    Finset.prod_congr rfl fun j hj ↦ hπ.dependsOn j fun v hv ↦
      hxy v (histAfterAct_subset_histBeforeAct N m
        (histAfterAct_mono (Finset.mem_filter.mp hj).2 hv))
  rw [hprod]
/-- Downward prefix closure of `inGammaAfterAct`: if `m₁ ≤ m₂` and `(l̄_{m₂}, ā_{m₂}) ∈ Γ`, then
`(l̄_{m₁}, ā_{m₁}) ∈ Γ`. -/
theorem inGammaAfterAct_anti (hpo : ∀ z, 0 ≤ po z) (hπ : IsActionKernelSpec πe)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {x : ∀ v : SeqVar N, seqSpace L A v}
    (h : inGammaAfterAct po πe m₂ x) : inGammaAfterAct po πe m₁ x :=
  ⟨h.1.trans_le (cylinderMarginal_mono_subset hpo (histAfterAct_mono hm) x),
    (hπ.prod_pos_iff m₁ x).mpr fun j hj ↦
      (hπ.prod_pos_iff m₂ x).mp h.2 j (lt_of_lt_of_le hj hm)⟩
/-- Contrapositive prefix propagation of `¬ inGammaAfterAct`: once an initial segment leaves `Γ`,
every longer extension also lies outside `Γ`. -/
theorem not_inGammaAfterAct_mono (hpo : ∀ z, 0 ≤ po z) (hπ : IsActionKernelSpec πe)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {x : ∀ v : SeqVar N, seqSpace L A v}
    (h : ¬ inGammaAfterAct po πe m₁ x) : ¬ inGammaAfterAct po πe m₂ x :=
  mt (inGammaAfterAct_anti hpo hπ hm) h
/-- Prefix propagation of `gammaAfterAct = 0`: if `gammaAfterAct po πe m₁ x = 0` and `m₁ ≤ m₂`, then
`gammaAfterAct po πe m₂ x = 0`. -/
theorem gammaAfterAct_eq_zero_mono (hpo : ∀ z, 0 ≤ po z) (hπ : IsActionKernelSpec πe)
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {x : ∀ v : SeqVar N, seqSpace L A v}
    (h : gammaAfterAct po πe m₁ x = 0) : gammaAfterAct po πe m₂ x = 0 :=
  gammaAfterAct_eq_zero_iff.mpr
    (not_inGammaAfterAct_mono hpo hπ hm (gammaAfterAct_eq_zero_iff.mp h))
end GammaProperties
/-- Step-wise interventional action positivity: from any active pre-action history
`inGammaBeforeAct po πe j.1 x`, any action with `0 < πe j x` can also arise observationally
(`0 < cylinderMarginal po (histAfterAct N (j.1 + 1)) x`). -/
def HasStepActionPositivity (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) : Prop :=
  ∀ (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v),
    inGammaBeforeAct po πe j.1 x → 0 < πe j x → 0 < cylinderMarginal po (histAfterAct N (j.1 + 1)) x
/-- Definitional unfolding of `HasStepActionPositivity`. -/
lemma hasStepActionPositivity_def (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) :
    HasStepActionPositivity po πe = ∀ (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v),
      inGammaBeforeAct po πe j.1 x → 0 < πe j x →
        0 < cylinderMarginal po (histAfterAct N (j.1 + 1)) x := rfl
@[simp, grind =] lemma hasStepActionPositivity_iff {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ} :
    HasStepActionPositivity po πe ↔ ∀ (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v),
      inGammaBeforeAct po πe j.1 x → 0 < πe j x →
        0 < cylinderMarginal po (histAfterAct N (j.1 + 1)) x := Iff.rfl
/-- Under `IsActionKernelSpec πe` and `HasStepActionPositivity po πe`, extending an active
pre-action history `inGammaBeforeAct po πe j.1 x` by an action with `0 < πe j x` yields an active
post-action history `inGammaAfterAct po πe (j.1 + 1) x`. -/
theorem HasStepActionPositivity.inGammaAfterAct_succ
    {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hpos : HasStepActionPositivity po πe) (hπ : IsActionKernelSpec πe)
    {j : Fin N} {x : ∀ v : SeqVar N, seqSpace L A v}
    (hb : inGammaBeforeAct po πe j.1 x) (ha : 0 < πe j x) :
    inGammaAfterAct po πe (j.1 + 1) x := by
  refine ⟨hpos j x hb ha, (hπ.prod_pos_iff (j.1 + 1) x).mpr fun j' hj' ↦ ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
  · exact (hπ.prod_pos_iff j.1 x).mp hb.2 j' hlt
  · exact Fin.ext heq ▸ ha
/-- Bridge-distribution sequence `pSeq : Fin (N + 1) → (∀ v, seqSpace L A v) → ℝ` interpolating
between the target interventional outcome distribution `pyE` at stage `0` and the observational
distribution `po` across stages `0, ..., N`. -/
def IsBridgeDistSeq (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) (pyE : L (Fin.last N) → ℝ)
    (pSeq : Fin (N + 1) → (∀ v : SeqVar N, seqSpace L A v) → ℝ) : Prop :=
  (∀ m, IsProbDist (pSeq m)) ∧
    mapDist (fun x : ∀ v : SeqVar N, seqSpace L A v ↦ x (Sum.inl (Fin.last N))) (pSeq 0) = pyE ∧
    (∀ m x, 0 < cylinderMarginal (pSeq m) (histAfterAct N m.1) x ↔
      0 < cylinderMarginal po (histAfterAct N m.1) x) ∧
    (∀ i x, inGammaAfterAct po πe i.1 x → obsStepCondProb (pSeq i) i x = obsStepCondProb po i x) ∧
    (∀ (j : Fin N) x, inGammaBeforeAct po πe j.1 x →
      0 < cylinderMarginal (pSeq j.castSucc) (histBeforeAct N j.1) x →
        actStepCondProb (pSeq j.castSucc) j x = πe j x) ∧
    ∀ (j : Fin N) x, inGammaAfterAct po πe (j.1 + 1) x →
      0 < cylinderMarginal (pSeq j.castSucc) (histAfterAct N (j.1 + 1)) x →
        cylinderMarginal (pSeq j.castSucc)
          (insert (Sum.inl (Fin.last N)) (histAfterAct N (j.1 + 1))) x /
          cylinderMarginal (pSeq j.castSucc) (histAfterAct N (j.1 + 1)) x =
        cylinderMarginal (pSeq j.succ)
          (insert (Sum.inl (Fin.last N)) (histAfterAct N (j.1 + 1))) x /
          cylinderMarginal (pSeq j.succ) (histAfterAct N (j.1 + 1)) x
/-- Definitional unfolding of `IsBridgeDistSeq`. -/
lemma isBridgeDistSeq_def (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) (pyE : L (Fin.last N) → ℝ)
    (pSeq : Fin (N + 1) → (∀ v : SeqVar N, seqSpace L A v) → ℝ) :
    IsBridgeDistSeq po πe pyE pSeq = ((∀ m, IsProbDist (pSeq m)) ∧
      mapDist (fun x : ∀ v : SeqVar N, seqSpace L A v ↦ x (Sum.inl (Fin.last N))) (pSeq 0) = pyE ∧
      (∀ m x, 0 < cylinderMarginal (pSeq m) (histAfterAct N m.1) x ↔
        0 < cylinderMarginal po (histAfterAct N m.1) x) ∧
      (∀ i x, inGammaAfterAct po πe i.1 x → obsStepCondProb (pSeq i) i x = obsStepCondProb po i x) ∧
      (∀ (j : Fin N) x, inGammaBeforeAct po πe j.1 x →
        0 < cylinderMarginal (pSeq j.castSucc) (histBeforeAct N j.1) x →
          actStepCondProb (pSeq j.castSucc) j x = πe j x) ∧
      ∀ (j : Fin N) x, inGammaAfterAct po πe (j.1 + 1) x →
        0 < cylinderMarginal (pSeq j.castSucc) (histAfterAct N (j.1 + 1)) x →
          cylinderMarginal (pSeq j.castSucc)
            (insert (Sum.inl (Fin.last N)) (histAfterAct N (j.1 + 1))) x /
            cylinderMarginal (pSeq j.castSucc) (histAfterAct N (j.1 + 1)) x =
          cylinderMarginal (pSeq j.succ)
            (insert (Sum.inl (Fin.last N)) (histAfterAct N (j.1 + 1))) x /
            cylinderMarginal (pSeq j.succ) (histAfterAct N (j.1 + 1)) x) := rfl
@[simp, grind =] lemma isBridgeDistSeq_iff {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ} {pyE : L (Fin.last N) → ℝ}
    {pSeq : Fin (N + 1) → (∀ v : SeqVar N, seqSpace L A v) → ℝ} :
    IsBridgeDistSeq po πe pyE pSeq ↔ (∀ m, IsProbDist (pSeq m)) ∧
      mapDist (fun x : ∀ v : SeqVar N, seqSpace L A v ↦ x (Sum.inl (Fin.last N))) (pSeq 0) = pyE ∧
      (∀ m x, 0 < cylinderMarginal (pSeq m) (histAfterAct N m.1) x ↔
        0 < cylinderMarginal po (histAfterAct N m.1) x) ∧
      (∀ i x, inGammaAfterAct po πe i.1 x → obsStepCondProb (pSeq i) i x = obsStepCondProb po i x) ∧
      (∀ (j : Fin N) x, inGammaBeforeAct po πe j.1 x →
        0 < cylinderMarginal (pSeq j.castSucc) (histBeforeAct N j.1) x →
          actStepCondProb (pSeq j.castSucc) j x = πe j x) ∧
      ∀ (j : Fin N) x, inGammaAfterAct po πe (j.1 + 1) x →
        0 < cylinderMarginal (pSeq j.castSucc) (histAfterAct N (j.1 + 1)) x →
          cylinderMarginal (pSeq j.castSucc)
            (insert (Sum.inl (Fin.last N)) (histAfterAct N (j.1 + 1))) x /
            cylinderMarginal (pSeq j.castSucc) (histAfterAct N (j.1 + 1)) x =
          cylinderMarginal (pSeq j.succ)
            (insert (Sum.inl (Fin.last N)) (histAfterAct N (j.1 + 1))) x /
            cylinderMarginal (pSeq j.succ) (histAfterAct N (j.1 + 1)) x := Iff.rfl
section BridgeProjections
variable {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
  {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ} {pyE : L (Fin.last N) → ℝ}
  {pSeq : Fin (N + 1) → (∀ v : SeqVar N, seqSpace L A v) → ℝ}
/-- Each element `pSeq m` of a bridge-distribution sequence is a probability distribution. -/
lemma IsBridgeDistSeq.isProbDist (hB : IsBridgeDistSeq po πe pyE pSeq) (m : Fin (N + 1)) :
    IsProbDist (pSeq m) := hB.1 m
/-- Stage-`0` response marginal identity for `IsBridgeDistSeq`. -/
lemma IsBridgeDistSeq.mapDist_zero (hB : IsBridgeDistSeq po πe pyE pSeq) :
    mapDist (fun x : ∀ v : SeqVar N, seqSpace L A v ↦ x (Sum.inl (Fin.last N))) (pSeq 0) = pyE :=
  hB.2.1
/-- Stage-`m` post-action support equivalence between `pSeq m` and `po`. -/
lemma IsBridgeDistSeq.pos_histAfterAct_iff (hB : IsBridgeDistSeq po πe pyE pSeq)
    (m : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v) :
    0 < cylinderMarginal (pSeq m) (histAfterAct N m.1) x ↔
      0 < cylinderMarginal po (histAfterAct N m.1) x := hB.2.2.1 m x
/-- Observation-transition matching between `pSeq i` and `po` on `inGammaAfterAct po πe i.1`. -/
lemma IsBridgeDistSeq.obsStepCondProb_eq (hB : IsBridgeDistSeq po πe pyE pSeq) (i : Fin (N + 1))
    {x : ∀ v : SeqVar N, seqSpace L A v} (hx : inGammaAfterAct po πe i.1 x) :
    obsStepCondProb (pSeq i) i x = obsStepCondProb po i x := hB.2.2.2.1 i x hx
/-- Action-transition matching between `pSeq j.castSucc` and `πe j` on `Γ_{j}`. -/
lemma IsBridgeDistSeq.actStepCondProb_eq (hB : IsBridgeDistSeq po πe pyE pSeq) (j : Fin N)
    {x : ∀ v : SeqVar N, seqSpace L A v} (hx : inGammaBeforeAct po πe j.1 x)
    (hp : 0 < cylinderMarginal (pSeq j.castSucc) (histBeforeAct N j.1) x) :
    actStepCondProb (pSeq j.castSucc) j x = πe j x := hB.2.2.2.2.1 j x hx hp
/-- Terminal-response conditional probability matching between `pSeq j.castSucc` and `pSeq j.succ`
given `histAfterAct N (j.1 + 1)`. -/
lemma IsBridgeDistSeq.response_condProb_eq (hB : IsBridgeDistSeq po πe pyE pSeq) (j : Fin N)
    {x : ∀ v : SeqVar N, seqSpace L A v} (hx : inGammaAfterAct po πe (j.1 + 1) x)
    (hp : 0 < cylinderMarginal (pSeq j.castSucc) (histAfterAct N (j.1 + 1)) x) :
    cylinderMarginal (pSeq j.castSucc)
        (insert (Sum.inl (Fin.last N)) (histAfterAct N (j.1 + 1))) x /
      cylinderMarginal (pSeq j.castSucc) (histAfterAct N (j.1 + 1)) x =
    cylinderMarginal (pSeq j.succ)
        (insert (Sum.inl (Fin.last N)) (histAfterAct N (j.1 + 1))) x /
      cylinderMarginal (pSeq j.succ) (histAfterAct N (j.1 + 1)) x := hB.2.2.2.2.2 j x hx hp
/-- Equivalence `(l̄_m, ā_m) ∈ Γ ↔ (l̄_m, ā_m) ∈ Γ_m` under `IsBridgeDistSeq`: every active
post-action history at stage `m` automatically has strictly positive marginal under `pSeq m`. -/
theorem IsBridgeDistSeq.inGammaAfterAct_iff_and_pos (hB : IsBridgeDistSeq po πe pyE pSeq)
    (m : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v) :
    inGammaAfterAct po πe m.1 x ↔
      inGammaAfterAct po πe m.1 x ∧ 0 < cylinderMarginal (pSeq m) (histAfterAct N m.1) x :=
  ⟨fun h ↦ ⟨h, (hB.pos_histAfterAct_iff m x).mpr h.1⟩, And.left⟩
end BridgeProjections
end WithFiniteCoords
end BridgeSequence

end Papers.arxiv_1010_3425
