module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_1005_5569.FreeGroupCommuting
public import Papers.arxiv_1005_5569.FreeGroupNonCommuting
public import Papers.arxiv_1005_5569.OptimalFamilies

public import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.GroupTheory.FreeGroup.Centralizer

/-!
# Optimal and Quasi-Optimal Generating Families for Finitely Generated Free Groups

This module formalizes Example 24 of Andreas Lochmann's *"Shared Rough
and Quasi-Isometries of Groups"* (`arXiv:1005.5569v1`, `main.tex`, lines 1028–1047) under standard
Lean axioms, using a two-sided power construction `x ^ M_a * a * x ^ M_a` (defined in
`Papers.«arxiv-1005.5569».FreeGroupCommuting`) that repairs a cancellation issue in the paper's
one-sided formula `(P + 1)^j * s_j`.

## Main declarations

- `Papers.«arxiv-1005.5569».delayedExponent`: exponential separation schedule `M(a) = N * B ^ e(a)`.
- `Papers.«arxiv-1005.5569».freeGroupSepSet`: explicit separating generating set `S(g, h, R)` on
  `FreeGroup α` for `2 ≤ Fintype.card α`.
- `Papers.«arxiv-1005.5569».freeGroupOptimalFamily`: optimal generating family on `FreeGroup α`.
- `Papers.«arxiv-1005.5569».hasOptimalSeparation_freeGroup`,
  `Papers.«arxiv-1005.5569».isQuasiOptimal_freeGroup`,
  `Papers.«arxiv-1005.5569».isOptimal_freeGroup`,
  `Papers.«arxiv-1005.5569».exists_hasOptimalSeparation_freeGroup`,
  `Papers.«arxiv-1005.5569».exists_isQuasiOptimal_freeGroup`,
  `Papers.«arxiv-1005.5569».exists_isOptimal_freeGroup`.

## Source correspondence

- Example 24 (`main.tex`, lines 1028–1047): `delayedExponent`, `freeGroupSepSet`,
  `freeGroupOptimalFamily`, `hasOptimalSeparation_freeGroup`, `isQuasiOptimal_freeGroup`,
  `isOptimal_freeGroup`, `exists_hasOptimalSeparation_freeGroup`,
  `exists_isQuasiOptimal_freeGroup`, `exists_isOptimal_freeGroup`.
-/

public section

namespace Papers.arxiv_1005_5569

open Group Metric

/-! ### Separating Family and Optimality Theorems for `FreeGroup α` (Example 24) -/

section MainTheorems

/-- Exponential separation schedule `M(a) = N * B ^ e(a)` used in `freeGroupSepSet`. -/
noncomputable def delayedExponent {α : Type*} [Fintype α] (x h : FreeGroup α) (R : ℕ)
    (a : α) : ℕ :=
  let _ : DecidableEq α := Classical.decEq α
  let B : ℕ := 2 * R + 3
  let N : ℕ := 16 * R * x.toWord.length + 6 * R + h.toWord.length + 12
  N * B ^ (Fintype.equivFin α a : ℕ)

/-- Explicit separating generating set `S(g, h, R)` on `FreeGroup α`
(Example 24). -/
noncomputable def freeGroupSepSet {α : Type*} [Fintype α] (g h : FreeGroup α) (R : ℕ) :
    Set (FreeGroup α) :=
  @dite _ (∀ k : ℤ, h ≠ g ^ k) (Classical.propDecidable _)
    (fun _ ↦
      @dite _ (g = 1) (Classical.propDecidable _)
        (fun _ ↦
          @dite _ (∃ a₀ : α, ∀ k : ℤ, h ≠ FreeGroup.of a₀ ^ k) (Classical.propDecidable _)
            (fun hex ↦
              let x := FreeGroup.of (Classical.choose hex)
              delayedGenSet g x (delayedExponent x h R))
            (fun _ ↦ freeGroupStdGenSet α))
        (fun _ ↦ delayedGenSet g g (delayedExponent g h R)))
    (fun _ ↦
      @dite _ (h = 1) (Classical.propDecidable _)
        (fun _ ↦
          @dite _ (∃ a₀ : α, ∀ k : ℤ, g ≠ FreeGroup.of a₀ ^ k) (Classical.propDecidable _)
            (fun hex ↦
              let x := FreeGroup.of (Classical.choose hex)
              delayedGenSet h x (delayedExponent x g R))
            (fun _ ↦ freeGroupStdGenSet α))
        (fun _ ↦ delayedGenSet h h (delayedExponent h g R)))

/-- Optimal generating family on `FreeGroup α` (Example 24). -/
def freeGroupOptimalFamily (α : Type*) [Fintype α] : GeneratingFamily (FreeGroup α) :=
  {freeGroupStdGenSet α} ∪
    {S : Set (FreeGroup α) | ∃ (g h : FreeGroup α) (R : ℕ),
      g ≠ h ∧ g ≠ h⁻¹ ∧ 1 ≤ R ∧ S = freeGroupSepSet g h R}

private lemma delayedGenSet_wordLength_ge {α : Type*} [Fintype α]
    {g x h : FreeGroup α} {R : ℕ} (hR : 1 ≤ R)
    (hx_ne : x ≠ 1) (hnot : ∀ k : ℤ, h ≠ x ^ k)
    (hg_case : g = 1 ∨ g = x) :
    R ≤ wordLength (delayedGenSet g x (delayedExponent x h R)) h := by
  let _ : DecidableEq α := Classical.decEq α
  by_contra! hlt
  have hcl : h ∈ Submonoid.closure (symmUnit (delayedGenSet g x (delayedExponent x h R))) := by
    rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure,
      delayedGenSet_closure_eq_top]
    trivial
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
  have hw_len : w.length < R := by rw [hlen]; exact hlt
  let B : ℕ := 2 * R + 3
  let N : ℕ := 16 * R * x.toWord.length + 6 * R + h.toWord.length + 12
  let M := delayedExponent x h R
  have hM_def : ∀ a : α, M a = N * B ^ (Fintype.equivFin α a : ℕ) := fun a ↦ by
    dsimp only [M, delayedExponent, B, N]
  have he_inj : Function.Injective (fun a : α ↦ (Fintype.equivFin α a : ℕ)) :=
    Fin.val_injective.comp (Fintype.equivFin α).injective
  by_cases hcomm_a : ∃ a₀ : α, Commute (FreeGroup.of a₀) x
  · obtain ⟨a₀, ha₀⟩ := hcomm_a
    obtain ⟨m₀, hm₀_eq⟩ :=
      Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute ha₀.symm)
    have hm₀_ne : m₀ ≠ 0 := by
      rintro rfl; simp at hm₀_eq; exact hx_ne hm₀_eq.symm
    have hg_zpow : ∃ mg : ℤ, g = FreeGroup.of a₀ ^ mg ∧ (mg = 0 ∨ mg = m₀) := by
      rcases hg_case with rfl | rfl
      · exact ⟨0, by simp, Or.inl rfl⟩
      · exact ⟨m₀, hm₀_eq.symm, Or.inr rfl⟩
    obtain ⟨c₀, d₀, segs, hprod, hsegs_len, hne_a₀, hbud⟩ :=
      word_to_commEvalSegs a₀ m₀ M hg_zpow hm₀_eq.symm w hw.1
    have hB_ge : (2 * R + 3 : ℤ) ≤ (B : ℤ) := by dsimp [B]; omega
    have hN_ge : 3 * R + h.toWord.length + 2 ≤ N := by dsimp [N]; omega
    exact commEvalSegs_not_eq_of_lt_budget hm₀_ne hm₀_eq.symm hnot hB_ge hN_ge
      (fun a ↦ (Fintype.equivFin α a : ℕ)) he_inj M hM_def w.length c₀ d₀ segs
      hsegs_len hne_a₀ (by omega) (hprod.symm.trans hw.2)
  · push Not at hcomm_a
    exact not_word_prod_eq_of_not_commute hR hx_ne hnot hg_case hcomm_a M hM_def
      w hw.1 hw_len hw.2

/-- Example 24: for `2 ≤ Fintype.card α`, `freeGroupOptimalFamily α`
satisfies `HasOptimalSeparation` on `FreeGroup α`. -/
theorem hasOptimalSeparation_freeGroup {α : Type*} [Fintype α] (hα : 2 ≤ Fintype.card α) :
    HasOptimalSeparation (FreeGroup α) (freeGroupOptimalFamily α) := by
  classical
  refine hasOptimalSeparation_iff.mpr ⟨⟨freeGroupStdGenSet α, Or.inl rfl⟩, ?_, ?_⟩
  · rintro S (rfl | ⟨g, h, R, _, _, _, rfl⟩)
    · exact ⟨freeGroupStdGenSet_closure_eq_top α, freeGroupStdGenSet_finite α⟩
    · dsimp only [freeGroupSepSet]
      split_ifs
      · exact ⟨delayedGenSet_closure_eq_top _ _ _, delayedGenSet_finite _ _ _⟩
      · exact ⟨freeGroupStdGenSet_closure_eq_top α, freeGroupStdGenSet_finite α⟩
      · exact ⟨delayedGenSet_closure_eq_top _ _ _, delayedGenSet_finite _ _ _⟩
      · exact ⟨delayedGenSet_closure_eq_top _ _ _, delayedGenSet_finite _ _ _⟩
      · exact ⟨freeGroupStdGenSet_closure_eq_top α, freeGroupStdGenSet_finite α⟩
      · exact ⟨delayedGenSet_closure_eq_top _ _ _, delayedGenSet_finite _ _ _⟩
  · intro g h hgh hghinv R hR
    refine ⟨freeGroupSepSet g h R, Or.inr ⟨g, h, R, hgh, hghinv, hR, rfl⟩, ?_⟩
    dsimp only [freeGroupSepSet]
    split_ifs with hnot1 hg1 hex1 hh1 hex2
    · exact Or.inl ⟨mem_delayedGenSet_self _ _ _,
        delayedGenSet_wordLength_ge hR (FreeGroup.of_ne_one _)
          (Classical.choose_spec hex1) (Or.inl hg1)⟩
    · exfalso
      have hh_ne : h ≠ 1 := fun hh ↦ hgh (hg1.trans hh.symm)
      exact hex1 (exists_non_zpow_of_card_ge_two hα hh_ne)
    · exact Or.inl ⟨mem_delayedGenSet_self _ _ _,
        delayedGenSet_wordLength_ge hR hg1 hnot1 (Or.inr rfl)⟩
    · exact Or.inr ⟨mem_delayedGenSet_self _ _ _,
        delayedGenSet_wordLength_ge hR (FreeGroup.of_ne_one _)
          (Classical.choose_spec hex2) (Or.inl hh1)⟩
    · exfalso
      have hg_ne : g ≠ 1 := fun hg ↦ hgh (hg.trans hh1.symm)
      exact hex2 (exists_non_zpow_of_card_ge_two hα hg_ne)
    · have hnot2 : ∀ k : ℤ, g ≠ h ^ k :=
        (not_zpow_or_symm_freeGroup hgh hghinv).resolve_left hnot1
      exact Or.inr ⟨mem_delayedGenSet_self _ _ _,
        delayedGenSet_wordLength_ge hR hh1 hnot2 (Or.inr rfl)⟩

/-- Example 24: for `2 ≤ Fintype.card α`, `freeGroupOptimalFamily α`
is quasi-optimal (`IsQuasiOptimal`) on `FreeGroup α`. -/
theorem isQuasiOptimal_freeGroup {α : Type*} [Fintype α] (hα : 2 ≤ Fintype.card α) :
    IsQuasiOptimal (FreeGroup α) (freeGroupOptimalFamily α) := by
  have h1 : 1 < Fintype.card α := by omega
  obtain ⟨a₁, a₂, hne⟩ := Fintype.exists_pair_of_one_lt_card h1
  refine isQuasiOptimal_of_hasOptimalSeparation freeGroup_conj_inv_eq_self
    (hasOptimalSeparation_freeGroup hα) (Or.inl ⟨FreeGroup.of a₁, FreeGroup.of a₂, fun hc ↦ ?_⟩)
  exact hne (FreeGroup.eq_of_commute_of_of hc)

/-- Example 24: for `2 ≤ Fintype.card α`, `freeGroupOptimalFamily α`
is optimal (`IsOptimal`) on `FreeGroup α`. -/
theorem isOptimal_freeGroup {α : Type*} [Fintype α] (hα : 2 ≤ Fintype.card α) :
    IsOptimal (FreeGroup α) (freeGroupOptimalFamily α) :=
  (isQuasiOptimal_freeGroup hα).isOptimal

/-- Existence of a generating family with `HasOptimalSeparation` on any finitely generated free
group of rank at least `2` (Example 24). -/
theorem exists_hasOptimalSeparation_freeGroup {α : Type*} [Fintype α] (hα : 2 ≤ Fintype.card α) :
    ∃ 𝔖 : GeneratingFamily (FreeGroup α), HasOptimalSeparation (FreeGroup α) 𝔖 :=
  ⟨freeGroupOptimalFamily α, hasOptimalSeparation_freeGroup hα⟩

/-- Existence of a quasi-optimal generating family on any finitely generated free group of rank
at least `2` (Example 24). -/
theorem exists_isQuasiOptimal_freeGroup {α : Type*} [Fintype α] (hα : 2 ≤ Fintype.card α) :
    ∃ 𝔖 : GeneratingFamily (FreeGroup α), IsQuasiOptimal (FreeGroup α) 𝔖 :=
  ⟨freeGroupOptimalFamily α, isQuasiOptimal_freeGroup hα⟩

/-- Existence of an optimal generating family on any finitely generated free group of rank
at least `2` (Example 24). -/
theorem exists_isOptimal_freeGroup {α : Type*} [Fintype α] (hα : 2 ≤ Fintype.card α) :
    ∃ 𝔖 : GeneratingFamily (FreeGroup α), IsOptimal (FreeGroup α) 𝔖 :=
  ⟨freeGroupOptimalFamily α, isOptimal_freeGroup hα⟩

end MainTheorems

end Papers.arxiv_1005_5569
