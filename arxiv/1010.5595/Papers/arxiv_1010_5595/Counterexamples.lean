module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof R. Apt, Jonathan A. Zvesper, "The
   Role of Monotonicity in the Epistemic Analysis of Strategic Games", arXiv:1010.5595 (v1),
   https://arxiv.org/abs/1010.5595, DOI: https://doi.org/10.3390/g1040381. Original paper
   copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1010_5595.DominanceBestResponse

/-!
# Counterexamples, Non-Monotonicity, and Boundary Witnesses

This module formalizes all counterexamples and negative results of Sections 4 and 5 of Apt and
Zvesper (*The Role of Monotonicity in the Epistemic Analysis of Strategic Games*,
`arXiv:1010.5595v1`), together with compiling counterexamples to the unguarded statement of
Theorem 1(iii), under standard Lean axioms:

## Main declarations

- `Papers.arxiv_1010_5595.weakDomFailurePayoff`: the $2 \times 2$ game from Section 4
  demonstrating non-monotonicity of pure and mixed weak dominance
  (`not_isMonotonicProp_weakDomProp`, `not_isMonotonicProp_mixedWeakDomProp`) and failure of
  Theorem 1 for $wd$ and $mwd$ via Theorem 2 (`weakDom_fails_theorem1`,
  `mixedWeakDom_fails_theorem1`).
- `Papers.arxiv_1010_5595.not_monotone_localElimOp`,
  `Papers.arxiv_1010_5595.not_monotone_localElimOp_strictDom_prisonersDilemma`,
  `Papers.arxiv_1010_5595.not_monotone_localElimOp_bestRespPoint_prisonersDilemma`:
  non-monotonicity of the local elimination operator $U_\phi$ for any non-trivial optimality
  property $\phi$ satisfied on singleton restrictions, instantiated on Prisoner's Dilemma.
- `Papers.arxiv_1010_5595.weakDomCorollaryFailurePayoff`: the $2 \times 2$ game from Section 5
  demonstrating that common knowledge of best-response rationality does not imply survival under
  iterated elimination of weakly dominated strategies (`weakDom_fails_corollary1`).
- `Papers.arxiv_1010_5595.erratumMonotonicPhi`,
  `Papers.arxiv_1010_5595.erratumInfinitePayoff`,
  `Papers.arxiv_1010_5595.theorem1_iii_counterexample_monotonic`,
  `Papers.arxiv_1010_5595.theorem1_iii_counterexample_weakDom`: counterexamples to the
  unguarded statement of Theorem 1(iii) when $T_\phi^\infty$ has both nonempty and empty
  components.

## Source correspondence

- Section 4 $2 \times 2$ game (`az10-final.tex:938-976`): `weakDomFailurePayoff`,
  `not_isMonotonicProp_weakDomProp`, `not_isMonotonicProp_mixedWeakDomProp`,
  `weakDom_fails_theorem1`, `mixedWeakDom_fails_theorem1`.
- Section 5 non-monotonicity of $U_\phi$ (`az10-final.tex:1050-1060`): `not_monotone_localElimOp`,
  `not_monotone_localElimOp_strictDom_prisonersDilemma`,
  `not_monotone_localElimOp_bestRespPoint_prisonersDilemma`.
- Section 5 $2 \times 2$ game (`az10-final.tex:1193-1213`): `weakDomCorollaryFailurePayoff`,
  `weakDom_fails_corollary1`.
- Section 3, Theorem 1(iii) (`az10-final.tex:646-649, 711-713`): `erratumMonotonicPhi`,
  `erratumInfinitePayoff`, `theorem1_iii_counterexample_monotonic`,
  `theorem1_iii_counterexample_weakDom`.

## Formalization notes

Documents and disproves the unguarded statement of Theorem 1(iii) (Section 3,
`az10-final.tex:646-649, 711-713`): whenever each $\phi_i$ is monotonic and $T_\phi^\infty$ has
at least one nonempty component and at least one empty component, Theorem 1(ii) forces
$K^* \mathbf{RAT}(\phi) = \emptyset$ and hence
$G_{K^* \mathbf{RAT}(\phi)} = G_\emptyset = (\emptyset, \dots, \emptyset)$ in every knowledge
model (formalized in `theorem1_iii_counterexample_monotonic`, alongside an analogous failure for
pure weak dominance on an infinite game in `theorem1_iii_counterexample_weakDom`).
-/

public section

namespace Papers.arxiv_1010_5595

section Section4WeakDominanceCounterexample

/-- Two-player payoff function from Section 4 (`true` = $U/L$, `false` = $D/R$):
$(U,L) \mapsto (1,1)$, $(U,R) \mapsto (0,1)$, $(D,L) \mapsto (1,0)$, $(D,R) \mapsto (1,1)$. -/
def weakDomFailurePayoff (i : Fin 2) (s : Fin 2 → Bool) : ℝ :=
  if i = 0 then
    if s 0 then (if s 1 then 1 else 0) else 1
  else
    if s 1 then (if s 0 then 1 else 0) else 1

/-- Player 0's payoff under `weakDomFailurePayoff` is always at most `1`. -/
lemma weakDomFailurePayoff_zero_le_one (s : Fin 2 → Bool) :
    weakDomFailurePayoff 0 s ≤ 1 := by
  simp only [weakDomFailurePayoff, ↓reduceIte]
  split_ifs <;> norm_num

/-- Player 1's payoff under `weakDomFailurePayoff` is always at most `1`. -/
lemma weakDomFailurePayoff_one_le_one (s : Fin 2 → Bool) :
    weakDomFailurePayoff 1 s ≤ 1 := by
  simp only [weakDomFailurePayoff]
  split_ifs <;> norm_num

/-- In `weakDomFailurePayoff`, strategy `false` ($D$) is globally `weakDomProp`-optimal for
player 0 against any opponent set. -/
theorem weakDomProp_weakDomFailurePayoff_zero_false
    (B : Set (OppStrategies (fun _ : Fin 2 ↦ Bool) 0)) :
    weakDomProp weakDomFailurePayoff 0 false Set.univ B := by
  rintro ⟨s', -, -, sOpp, -, hgt⟩
  have hle : weakDomFailurePayoff 0 (joinStrategy 0 s' sOpp) ≤ 1 :=
    weakDomFailurePayoff_zero_le_one _
  have heq : weakDomFailurePayoff 0 (joinStrategy 0 false sOpp) = 1 := by
    simp [weakDomFailurePayoff]
  linarith

/-- In `weakDomFailurePayoff`, strategy `false` ($D$) is globally `mixedWeakDomProp`-optimal for
player 0 against any opponent set. -/
theorem mixedWeakDomProp_weakDomFailurePayoff_zero_false
    (B : Set (OppStrategies (fun _ : Fin 2 ↦ Bool) 0)) :
    mixedWeakDomProp weakDomFailurePayoff 0 false Set.univ B := by
  rintro ⟨m', -, sOpp, -, hgt⟩
  rw [mixedPureExpPayoff_def, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hgt
  have hle : (∑ a : (Set.univ : Set Bool),
      m'.weights a * weakDomFailurePayoff 0 (joinStrategy 0 a.1 sOpp)) ≤ 1 := by
    have htot : (∑ a : (Set.univ : Set Bool), m'.weights a) = 1 := by
      rw [← Finsupp.sum_fintype m'.weights (fun _ r ↦ r) (fun _ ↦ rfl)]
      exact m'.total
    calc
      (∑ a : (Set.univ : Set Bool),
          m'.weights a * weakDomFailurePayoff 0 (joinStrategy 0 a.1 sOpp))
          ≤ ∑ a : (Set.univ : Set Bool), m'.weights a * 1 :=
            Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (weakDomFailurePayoff_zero_le_one _) (m'.nonneg a)
      _ = ∑ a : (Set.univ : Set Bool), m'.weights a := by simp only [mul_one]
      _ = 1 := htot
  have heq : weakDomFailurePayoff 0 (joinStrategy 0 false sOpp) = 1 := by
    simp [weakDomFailurePayoff]
  linarith

/-- In `weakDomFailurePayoff`, strategy `false` ($R$) is globally `weakDomProp`-optimal for
player 1 against any opponent set. -/
theorem weakDomProp_weakDomFailurePayoff_one_false
    (B : Set (OppStrategies (fun _ : Fin 2 ↦ Bool) 1)) :
    weakDomProp weakDomFailurePayoff 1 false Set.univ B := by
  rintro ⟨s', -, -, sOpp, -, hgt⟩
  have hle : weakDomFailurePayoff 1 (joinStrategy 1 s' sOpp) ≤ 1 :=
    weakDomFailurePayoff_one_le_one _
  have heq : weakDomFailurePayoff 1 (joinStrategy 1 false sOpp) = 1 := by
    simp [weakDomFailurePayoff]
  linarith

/-- In `weakDomFailurePayoff`, strategy `false` ($R$) is globally `mixedWeakDomProp`-optimal for
player 1 against any opponent set. -/
theorem mixedWeakDomProp_weakDomFailurePayoff_one_false
    (B : Set (OppStrategies (fun _ : Fin 2 ↦ Bool) 1)) :
    mixedWeakDomProp weakDomFailurePayoff 1 false Set.univ B := by
  rintro ⟨m', -, sOpp, -, hgt⟩
  rw [mixedPureExpPayoff_def, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hgt
  have hle : (∑ a : (Set.univ : Set Bool),
      m'.weights a * weakDomFailurePayoff 1 (joinStrategy 1 a.1 sOpp)) ≤ 1 := by
    have htot : (∑ a : (Set.univ : Set Bool), m'.weights a) = 1 := by
      rw [← Finsupp.sum_fintype m'.weights (fun _ r ↦ r) (fun _ ↦ rfl)]
      exact m'.total
    calc
      (∑ a : (Set.univ : Set Bool),
          m'.weights a * weakDomFailurePayoff 1 (joinStrategy 1 a.1 sOpp))
          ≤ ∑ a : (Set.univ : Set Bool), m'.weights a * 1 :=
            Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (weakDomFailurePayoff_one_le_one _) (m'.nonneg a)
      _ = ∑ a : (Set.univ : Set Bool), m'.weights a := by simp only [mul_one]
      _ = 1 := htot
  have heq : weakDomFailurePayoff 1 (joinStrategy 1 false sOpp) = 1 := by
    simp [weakDomFailurePayoff]
  linarith

/-- In `weakDomFailurePayoff`, `true` ($U$) is not `weakDomProp`-optimal on `Set.univ`. -/
theorem not_weakDomProp_weakDomFailurePayoff_zero_true :
    ¬ weakDomProp weakDomFailurePayoff 0 true Set.univ Set.univ := by
  intro hwd
  refine hwd ⟨false, Set.mem_univ _, fun sOpp _ ↦ ?_, ⟨fun _ ↦ false, Set.mem_univ _, ?_⟩⟩
  · cases h : sOpp ⟨1, by decide⟩ <;> simp [weakDomFailurePayoff, h]
  · simp [weakDomFailurePayoff]

/-- In `weakDomFailurePayoff`, `true` ($U$) is not `mixedWeakDomProp`-optimal on `Set.univ`. -/
theorem not_mixedWeakDomProp_weakDomFailurePayoff_zero_true :
    ¬ mixedWeakDomProp weakDomFailurePayoff 0 true Set.univ Set.univ := by
  intro hmwd
  refine hmwd ⟨Convexity.StdSimplex.single ⟨false, Set.mem_univ _⟩, fun sOpp _ ↦ ?_,
    ⟨fun _ ↦ false, Set.mem_univ _, ?_⟩⟩
  · rw [mixedPureExpPayoff_single]
    cases h : sOpp ⟨1, by decide⟩ <;> simp [weakDomFailurePayoff, h]
  · rw [mixedPureExpPayoff_single]
    simp [weakDomFailurePayoff]

/-- In `weakDomFailurePayoff`, `true` ($L$) is not `weakDomProp`-optimal on `Set.univ`. -/
theorem not_weakDomProp_weakDomFailurePayoff_one_true :
    ¬ weakDomProp weakDomFailurePayoff 1 true Set.univ Set.univ := by
  intro hwd
  refine hwd ⟨false, Set.mem_univ _, fun sOpp _ ↦ ?_, ⟨fun _ ↦ false, Set.mem_univ _, ?_⟩⟩
  · cases h : sOpp ⟨0, by decide⟩ <;> simp [weakDomFailurePayoff, h]
  · simp [weakDomFailurePayoff]

/-- In `weakDomFailurePayoff`, `true` ($L$) is not `mixedWeakDomProp`-optimal on `Set.univ`. -/
theorem not_mixedWeakDomProp_weakDomFailurePayoff_one_true :
    ¬ mixedWeakDomProp weakDomFailurePayoff 1 true Set.univ Set.univ := by
  intro hmwd
  refine hmwd ⟨Convexity.StdSimplex.single ⟨false, Set.mem_univ _⟩, fun sOpp _ ↦ ?_,
    ⟨fun _ ↦ false, Set.mem_univ _, ?_⟩⟩
  · rw [mixedPureExpPayoff_single]
    cases h : sOpp ⟨0, by decide⟩ <;> simp [weakDomFailurePayoff, h]
  · rw [mixedPureExpPayoff_single]
    simp [weakDomFailurePayoff]

/-- At $(U, L) = (\text{true}, \text{true})$, `weakDomProp` holds for both players against the
singleton opponent belief. -/
theorem weakDomProp_weakDomFailurePayoff_singleton_true (i : Fin 2) :
    weakDomProp weakDomFailurePayoff i true Set.univ
      (singletonOppSet i (fun _ : Fin 2 ↦ true)) := by
  fin_cases i
  · simp only [Fin.zero_eta]
    rintro ⟨s', -, -, sOpp, hsOpp, hgt⟩
    rw [singletonOppSet_eq_singleton, Set.mem_singleton_iff] at hsOpp
    subst hsOpp
    have hle :
        weakDomFailurePayoff 0 (joinStrategy 0 s' (oppProj 0 fun _ : Fin 2 ↦ true)) ≤ 1 :=
      weakDomFailurePayoff_zero_le_one _
    have heq :
        weakDomFailurePayoff 0 (joinStrategy 0 true (oppProj 0 fun _ : Fin 2 ↦ true)) = 1 := by
      simp [weakDomFailurePayoff]
    linarith
  · simp only [Fin.mk_one]
    rintro ⟨s', -, -, sOpp, hsOpp, hgt⟩
    rw [singletonOppSet_eq_singleton, Set.mem_singleton_iff] at hsOpp
    subst hsOpp
    have hle :
        weakDomFailurePayoff 1 (joinStrategy 1 s' (oppProj 1 fun _ : Fin 2 ↦ true)) ≤ 1 :=
      weakDomFailurePayoff_one_le_one _
    have heq :
        weakDomFailurePayoff 1 (joinStrategy 1 true (oppProj 1 fun _ : Fin 2 ↦ true)) = 1 := by
      simp [weakDomFailurePayoff]
    linarith

/-- At $(U, L) = (\text{true}, \text{true})$, `mixedWeakDomProp` holds for both players against
the singleton opponent belief. -/
theorem mixedWeakDomProp_weakDomFailurePayoff_singleton_true (i : Fin 2) :
    mixedWeakDomProp weakDomFailurePayoff i true Set.univ
      (singletonOppSet i (fun _ : Fin 2 ↦ true)) := by
  fin_cases i
  · simp only [Fin.zero_eta]
    rintro ⟨m', -, sOpp, hsOpp, hgt⟩
    rw [singletonOppSet_eq_singleton, Set.mem_singleton_iff] at hsOpp
    subst hsOpp
    rw [mixedPureExpPayoff_def, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hgt
    have hle : (∑ a : (Set.univ : Set Bool), m'.weights a *
        weakDomFailurePayoff 0 (joinStrategy 0 a.1 (oppProj 0 fun _ : Fin 2 ↦ true))) ≤ 1 := by
      have htot : (∑ a : (Set.univ : Set Bool), m'.weights a) = 1 := by
        rw [← Finsupp.sum_fintype m'.weights (fun _ r ↦ r) (fun _ ↦ rfl)]
        exact m'.total
      calc
        (∑ a : (Set.univ : Set Bool), m'.weights a *
            weakDomFailurePayoff 0 (joinStrategy 0 a.1 (oppProj 0 fun _ : Fin 2 ↦ true)))
            ≤ ∑ a : (Set.univ : Set Bool), m'.weights a * 1 :=
              Finset.sum_le_sum fun a _ ↦
                mul_le_mul_of_nonneg_left (weakDomFailurePayoff_zero_le_one _) (m'.nonneg a)
        _ = 1 := by simp only [mul_one, htot]
    have heq :
        weakDomFailurePayoff 0 (joinStrategy 0 true (oppProj 0 fun _ : Fin 2 ↦ true)) = 1 := by
      simp [weakDomFailurePayoff]
    linarith
  · simp only [Fin.mk_one]
    rintro ⟨m', -, sOpp, hsOpp, hgt⟩
    rw [singletonOppSet_eq_singleton, Set.mem_singleton_iff] at hsOpp
    subst hsOpp
    rw [mixedPureExpPayoff_def, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hgt
    have hle : (∑ a : (Set.univ : Set Bool), m'.weights a *
        weakDomFailurePayoff 1 (joinStrategy 1 a.1 (oppProj 1 fun _ : Fin 2 ↦ true))) ≤ 1 := by
      have htot : (∑ a : (Set.univ : Set Bool), m'.weights a) = 1 := by
        rw [← Finsupp.sum_fintype m'.weights (fun _ r ↦ r) (fun _ ↦ rfl)]
        exact m'.total
      calc
        (∑ a : (Set.univ : Set Bool), m'.weights a *
            weakDomFailurePayoff 1 (joinStrategy 1 a.1 (oppProj 1 fun _ : Fin 2 ↦ true)))
            ≤ ∑ a : (Set.univ : Set Bool), m'.weights a * 1 :=
              Finset.sum_le_sum fun a _ ↦
                mul_le_mul_of_nonneg_left (weakDomFailurePayoff_one_le_one _) (m'.nonneg a)
        _ = 1 := by simp only [mul_one, htot]
    have heq :
        weakDomFailurePayoff 1 (joinStrategy 1 true (oppProj 1 fun _ : Fin 2 ↦ true)) = 1 := by
      simp [weakDomFailurePayoff]
    linarith

/-- Pure weak dominance `weakDomProp` is **not** monotonic (Section 4). -/
theorem not_isMonotonicProp_weakDomProp :
    ¬ IsMonotonicProp (X := fun _ : Fin 2 ↦ Bool) (weakDomProp weakDomFailurePayoff 0) := by
  intro hmono
  exact not_weakDomProp_weakDomFailurePayoff_zero_true
    (hmono.mono (Set.subset_univ _) (weakDomProp_weakDomFailurePayoff_singleton_true 0))

/-- Mixed weak dominance `mixedWeakDomProp` is **not** monotonic (Section 4). -/
theorem not_isMonotonicProp_mixedWeakDomProp :
    ¬ IsMonotonicProp (X := fun _ : Fin 2 ↦ Bool) (mixedWeakDomProp weakDomFailurePayoff 0) := by
  intro hmono
  exact not_mixedWeakDomProp_weakDomFailurePayoff_zero_true
    (hmono.mono (Set.subset_univ _) (mixedWeakDomProp_weakDomFailurePayoff_singleton_true 0))

/-- Outcome of global weak-dominance elimination on `weakDomFailurePayoff` is $(\{D\}, \{R\})$. -/
theorem outcome_globalElimOp_weakDomFailurePayoff :
    outcome (globalElimOp (weakDomProp weakDomFailurePayoff)) = fun _ ↦ {false} := by
  have h1 : downIterate (globalElimOp (weakDomProp weakDomFailurePayoff)) 1 = fun _ ↦ {false} := by
    rw [← zero_add (1 : Ordinal), downIterate_succ, downIterate_zero]
    funext i
    ext b
    fin_cases i <;> cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, mem_globalElimOp_iff,
        Set.mem_singleton_iff, Bool.true_eq_false, iff_false, iff_true]
    · exact ⟨trivial, weakDomProp_weakDomFailurePayoff_zero_false _⟩
    · intro h
      exact not_weakDomProp_weakDomFailurePayoff_zero_true (by simpa using h.2)
    · exact ⟨trivial, weakDomProp_weakDomFailurePayoff_one_false _⟩
    · intro h
      exact not_weakDomProp_weakDomFailurePayoff_one_true (by simpa using h.2)
  have h2 : downIterate (globalElimOp (weakDomProp weakDomFailurePayoff)) (1 + 1) =
      downIterate (globalElimOp (weakDomProp weakDomFailurePayoff)) 1 := by
    rw [downIterate_succ, h1]
    funext i
    ext b
    fin_cases i <;> cases b <;> simp only [Fin.zero_eta, Fin.mk_one, mem_globalElimOp_iff,
      Set.mem_singleton_iff, Bool.true_eq_false, false_and, true_and, iff_true]
    · exact weakDomProp_weakDomFailurePayoff_zero_false _
    · exact weakDomProp_weakDomFailurePayoff_one_false _
  exact (outcome_eq_downIterate_of_isFixedPt
    (antitone_downIterate_of_contracting (globalElimOp_le _)) h2).trans h1

/-- Outcome of global mixed-weak-dominance elimination on `weakDomFailurePayoff` is
$(\{D\}, \{R\})$. -/
theorem outcome_globalElimOp_mixedWeakDomFailurePayoff :
    outcome (globalElimOp (mixedWeakDomProp weakDomFailurePayoff)) = fun _ ↦ {false} := by
  have h1 : downIterate (globalElimOp (mixedWeakDomProp weakDomFailurePayoff)) 1 =
      fun _ ↦ {false} := by
    rw [← zero_add (1 : Ordinal), downIterate_succ, downIterate_zero]
    funext i
    ext b
    fin_cases i <;> cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, mem_globalElimOp_iff,
        Set.mem_singleton_iff, Bool.true_eq_false, iff_false, iff_true]
    · exact ⟨trivial, mixedWeakDomProp_weakDomFailurePayoff_zero_false _⟩
    · intro h
      exact not_mixedWeakDomProp_weakDomFailurePayoff_zero_true (by simpa using h.2)
    · exact ⟨trivial, mixedWeakDomProp_weakDomFailurePayoff_one_false _⟩
    · intro h
      exact not_mixedWeakDomProp_weakDomFailurePayoff_one_true (by simpa using h.2)
  have h2 : downIterate (globalElimOp (mixedWeakDomProp weakDomFailurePayoff)) (1 + 1) =
      downIterate (globalElimOp (mixedWeakDomProp weakDomFailurePayoff)) 1 := by
    rw [downIterate_succ, h1]
    funext i
    ext b
    fin_cases i <;> cases b <;> simp only [Fin.zero_eta, Fin.mk_one, mem_globalElimOp_iff,
      Set.mem_singleton_iff, Bool.true_eq_false, false_and, true_and, iff_true]
    · exact mixedWeakDomProp_weakDomFailurePayoff_zero_false _
    · exact mixedWeakDomProp_weakDomFailurePayoff_one_false _
  exact (outcome_eq_downIterate_of_isFixedPt
    (antitone_downIterate_of_contracting (globalElimOp_le _)) h2).trans h1

/-- **Section 4 negative result**: Theorem 1 fails for pure weak dominance `weakDomProp` in the
singleton-partition standard knowledge model on `weakDomFailurePayoff`. -/
theorem weakDom_fails_theorem1 :
    ∃ (P : Fin 2 → (Fin 2 → Bool) → Set (Fin 2 → Bool))
      (hP : ∀ i, IsPossibilityKnowledge (P i)),
      ¬ (restrictionOfEvent (standardKnowledgeSpace (fun _ : Fin 2 ↦ Bool) P hP).toPossibilitySpace
          (commonModal (standardKnowledgeSpace (fun _ : Fin 2 ↦ Bool) P hP).poss
            (ratEvent (standardKnowledgeSpace (fun _ : Fin 2 ↦ Bool) P hP).toPossibilitySpace
              (weakDomProp weakDomFailurePayoff))) ≤
        outcome (globalElimOp (weakDomProp weakDomFailurePayoff))) := by
  refine not_restrictionOfEvent_commonModal_ratEvent_le_outcome (fun _ : Fin 2 ↦ Bool)
    (weakDomProp weakDomFailurePayoff) ⟨fun _ ↦ true, ⟨0, ?_⟩, ?_⟩
  · rw [outcome_globalElimOp_weakDomFailurePayoff]
    simp
  · exact weakDomProp_weakDomFailurePayoff_singleton_true

/-- **Section 4 negative result**: Theorem 1 fails for mixed weak dominance `mixedWeakDomProp` in
the singleton-partition standard knowledge model on `weakDomFailurePayoff`. -/
theorem mixedWeakDom_fails_theorem1 :
    ∃ (P : Fin 2 → (Fin 2 → Bool) → Set (Fin 2 → Bool))
      (hP : ∀ i, IsPossibilityKnowledge (P i)),
      ¬ (restrictionOfEvent (standardKnowledgeSpace (fun _ : Fin 2 ↦ Bool) P hP).toPossibilitySpace
          (commonModal (standardKnowledgeSpace (fun _ : Fin 2 ↦ Bool) P hP).poss
            (ratEvent (standardKnowledgeSpace (fun _ : Fin 2 ↦ Bool) P hP).toPossibilitySpace
              (mixedWeakDomProp weakDomFailurePayoff))) ≤
        outcome (globalElimOp (mixedWeakDomProp weakDomFailurePayoff))) := by
  refine not_restrictionOfEvent_commonModal_ratEvent_le_outcome (fun _ : Fin 2 ↦ Bool)
    (mixedWeakDomProp weakDomFailurePayoff) ⟨fun _ ↦ true, ⟨0, ?_⟩, ?_⟩
  · rw [outcome_globalElimOp_mixedWeakDomFailurePayoff]
    simp
  · exact mixedWeakDomProp_weakDomFailurePayoff_singleton_true

end Section4WeakDominanceCounterexample

section Section5NonMonotonicityAndWeakDomFailure

universe u v

/-- **Section 5 non-monotonicity of $U_\phi$** (`az10-final.tex:1050-1060`): whenever every strategy
profile $s$ satisfies $\phi_i(s_i, \{s_i\}, (\{s_j\}_{j \neq i}))$ for all $i$ and
$U_\phi(H) \neq H$, the local elimination operator $U_\phi$ is not monotonic. -/
theorem not_monotone_localElimOp {ι : Type u} {X : ι → Type v}
    (φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop)
    (hsingle : ∀ (s : ∀ j, X j) (i : ι), φ i (s i) {s i} (singletonOppSet i s))
    (hnontriv : ∃ (s : ∀ j, X j) (i : ι), s i ∉ localElimOp φ (fun _ ↦ Set.univ) i) :
    ¬ Monotone (localElimOp φ) := by
  intro hmono
  obtain ⟨s, i₀, hnotmem⟩ := hnontriv
  let Gs : ∀ j, Set (X j) := fun j ↦ {s j}
  have hle : Gs ≤ fun _ ↦ Set.univ := fun _ _ _ ↦ Set.mem_univ _
  have hGs : s i₀ ∈ localElimOp φ Gs i₀ := by
    refine ⟨Set.mem_singleton (s i₀), ?_⟩
    have hopp : oppRestriction Gs i₀ = singletonOppSet i₀ s := rfl
    rw [hopp]
    exact hsingle s i₀
  exact hnotmem (hmono hle i₀ hGs)

/-- Instantiation of `not_monotone_localElimOp` for pure strict dominance on Prisoner's Dilemma:
$U_{\mathit{sd}}$ is not monotonic. -/
theorem not_monotone_localElimOp_strictDom_prisonersDilemma :
    ¬ Monotone (localElimOp (strictDomProp GameTheory.prisonersDilemmaPayoff)) := by
  refine not_monotone_localElimOp (strictDomProp GameTheory.prisonersDilemmaPayoff)
    (fun s i ⟨s', hs', _⟩ ↦ ?_) ⟨fun _ ↦ 0, 0, ?_⟩
  · rw [Set.mem_singleton_iff] at hs'
    subst hs'
    rename_i hdom
    exact lt_irrefl _ (hdom (oppProj i s) (by simp))
  · intro hmem
    exact ((strictDomProp_iff_not_exists_strictlyDominatesOn
      (G := fun _ : Fin 2 ↦ Set.univ) (Set.mem_univ (0 : Fin 2))).mp hmem.2)
      ⟨1, GameTheory.strictlyDominatesOn_prisonersDilemma 0⟩

/-- Instantiation of `not_monotone_localElimOp` for point-belief best response on Prisoner's
Dilemma: $U_{\mathit{brp}}$ is not monotonic. -/
theorem not_monotone_localElimOp_bestRespPoint_prisonersDilemma :
    ¬ Monotone (localElimOp (bestRespPointProp GameTheory.prisonersDilemmaPayoff)) := by
  refine not_monotone_localElimOp (bestRespPointProp GameTheory.prisonersDilemmaPayoff)
    (fun s i ↦ ⟨oppProj i s, by simp, fun s' hs' ↦ ?_⟩) ⟨fun _ ↦ 0, 0, ?_⟩
  · rw [Set.mem_singleton_iff] at hs'
    subst hs'
    exact le_rfl
  · intro hmem
    have hbr : bestRespPointProp GameTheory.prisonersDilemmaPayoff 0 0 Set.univ Set.univ := by
      have h2 := hmem.2
      change bestRespPointProp GameTheory.prisonersDilemmaPayoff 0 0 Set.univ
        (oppRestriction (fun _ ↦ Set.univ) 0) at h2
      rwa [oppRestriction_univ] at h2
    obtain ⟨sOpp, -, hmax⟩ := hbr
    have hbrOn : GameTheory.IsBestResponseOn (fun _ ↦ Set.univ)
        GameTheory.prisonersDilemmaPayoff 0 (joinStrategy 0 0 sOpp) 0 := by
      rw [GameTheory.isBestResponseOn_iff]
      refine ⟨trivial, fun y _ ↦ ?_⟩
      simpa only [joinStrategy_update_self] using hmax y trivial
    exact GameTheory.not_isBestResponseOn_prisonersDilemma 0 (joinStrategy 0 0 sOpp) hbrOn

/-- Two-player payoff function from Section 5 (`true` = $U/L$, `false` = $D/R$):
$(U,L) \mapsto (1,0)$, $(U,R) \mapsto (1,0)$, $(D,L) \mapsto (1,0)$, $(D,R) \mapsto (0,0)$. -/
def weakDomCorollaryFailurePayoff (i : Fin 2) (s : Fin 2 → Bool) : ℝ :=
  if i = 0 then
    if s 0 then 1 else (if s 1 then 1 else 0)
  else
    0

/-- Every strategy in `weakDomCorollaryFailurePayoff` is a point-belief best response on
`Set.univ`. -/
theorem bestRespPointProp_weakDomCorollaryFailurePayoff (i : Fin 2) (sᵢ : Bool) :
    bestRespPointProp weakDomCorollaryFailurePayoff i sᵢ Set.univ Set.univ := by
  fin_cases i
  · refine ⟨fun _ ↦ true, Set.mem_univ _, fun s' _ ↦ ?_⟩
    cases sᵢ <;> cases s' <;> simp [weakDomCorollaryFailurePayoff]
  · refine ⟨fun _ ↦ true, Set.mem_univ _, fun s' _ ↦ ?_⟩
    simp [weakDomCorollaryFailurePayoff]

/-- On `weakDomCorollaryFailurePayoff`, $T_{\mathit{brp}}^\infty = \top$ (`fun _ ↦ Set.univ`). -/
theorem outcome_globalElimOp_bestRespPoint_weakDomCorollaryFailure :
    outcome (globalElimOp (bestRespPointProp weakDomCorollaryFailurePayoff)) =
      fun _ ↦ Set.univ := by
  have h1 : downIterate (globalElimOp (bestRespPointProp weakDomCorollaryFailurePayoff)) 1 =
      fun _ ↦ Set.univ := by
    rw [← zero_add (1 : Ordinal), downIterate_succ, downIterate_zero]
    funext i
    ext b
    simp only [mem_globalElimOp_iff, Set.mem_univ, iff_true]
    refine ⟨trivial, ?_⟩
    change bestRespPointProp weakDomCorollaryFailurePayoff i b Set.univ
      (oppRestriction (fun _ ↦ Set.univ) i)
    rw [oppRestriction_univ]
    exact bestRespPointProp_weakDomCorollaryFailurePayoff i b
  have h2 : downIterate (globalElimOp (bestRespPointProp weakDomCorollaryFailurePayoff)) (1 + 1) =
      downIterate (globalElimOp (bestRespPointProp weakDomCorollaryFailurePayoff)) 1 := by
    rw [downIterate_succ, h1]
    funext i
    ext b
    simp only [mem_globalElimOp_iff, Set.mem_univ, true_and, oppRestriction_univ, iff_true]
    exact bestRespPointProp_weakDomCorollaryFailurePayoff i b
  exact (outcome_eq_downIterate_of_isFixedPt
    (antitone_downIterate_of_contracting (globalElimOp_le _)) h2).trans h1

/-- On `weakDomCorollaryFailurePayoff`, `false` ($D$) is eliminated at step 1 of $U_{\mathit{wd}}$
and $U_{\mathit{mwd}}$, so `false ∉ U_wd^∞ 0` and `false ∉ U_mwd^∞ 0`. -/
theorem false_notMem_outcome_localElimOp_weakDomCorollaryFailure :
    false ∉ outcome (localElimOp (weakDomProp weakDomCorollaryFailurePayoff)) 0 ∧
      false ∉ outcome (localElimOp (mixedWeakDomProp weakDomCorollaryFailurePayoff)) 0 := by
  have hwd1 :
      false ∉ downIterate (localElimOp (weakDomProp weakDomCorollaryFailurePayoff)) 1 0 := by
    rw [← zero_add (1 : Ordinal), downIterate_succ, downIterate_zero]
    intro hmem
    refine hmem.2 ⟨true, Set.mem_univ _, fun sOpp _ ↦ ?_,
      ⟨fun _ ↦ false, mem_oppRestriction_iff.mpr fun _ ↦ trivial, ?_⟩⟩
    · cases h : sOpp ⟨1, by decide⟩ <;> simp [weakDomCorollaryFailurePayoff, h]
    · simp [weakDomCorollaryFailurePayoff]
  have hmwd1 : false ∉
      downIterate (localElimOp (mixedWeakDomProp weakDomCorollaryFailurePayoff)) 1 0 := by
    rw [← zero_add (1 : Ordinal), downIterate_succ, downIterate_zero]
    intro hmem
    refine hmem.2 ⟨Convexity.StdSimplex.single ⟨true, Set.mem_univ _⟩, fun sOpp _ ↦ ?_,
      ⟨fun _ ↦ false, mem_oppRestriction_iff.mpr fun _ ↦ trivial, ?_⟩⟩
    · rw [mixedPureExpPayoff_single]
      cases h : sOpp ⟨1, by decide⟩ <;> simp [weakDomCorollaryFailurePayoff, h]
    · rw [mixedPureExpPayoff_single]
      simp [weakDomCorollaryFailurePayoff]
  have hle1_wd : outcome (localElimOp (weakDomProp weakDomCorollaryFailurePayoff)) 0 ⊆
      downIterate (localElimOp (weakDomProp weakDomCorollaryFailurePayoff)) 1 0 := by
    rcases le_total (1 : Ordinal)
        (closureOrdinal (localElimOp (weakDomProp weakDomCorollaryFailurePayoff))) with h1le | hle1
    · exact antitone_downIterate_of_contracting (localElimOp_le _) h1le 0
    · rw [outcome_def, downIterate_eq_outcome_of_le
        (antitone_downIterate_of_contracting (localElimOp_le _)) hle1]
      exact Set.Subset.rfl
  have hle1_mwd : outcome (localElimOp (mixedWeakDomProp weakDomCorollaryFailurePayoff)) 0 ⊆
      downIterate (localElimOp (mixedWeakDomProp weakDomCorollaryFailurePayoff)) 1 0 := by
    rcases le_total (1 : Ordinal)
        (closureOrdinal (localElimOp (mixedWeakDomProp weakDomCorollaryFailurePayoff))) with
        h1le | hle1
    · exact antitone_downIterate_of_contracting (localElimOp_le _) h1le 0
    · rw [outcome_def, downIterate_eq_outcome_of_le
        (antitone_downIterate_of_contracting (localElimOp_le _)) hle1]
      exact Set.Subset.rfl
  exact ⟨fun hf ↦ hwd1 (hle1_wd hf), fun hf ↦ hmwd1 (hle1_mwd hf)⟩

/-- **Section 5 negative result**: Corollary 1 fails when $U_{\mathit{sd}}^\infty$ is replaced by
$U_{\mathit{wd}}^\infty$ or $U_{\mathit{mwd}}^\infty$. -/
theorem weakDom_fails_corollary1 :
    ∃ (P : Fin 2 → (Fin 2 → Bool) → Set (Fin 2 → Bool))
      (hP : ∀ i, IsPossibilityKnowledge (P i)),
      let M := standardKnowledgeSpace (fun _ : Fin 2 ↦ Bool) P hP
      ¬ (restrictionOfEvent M.toPossibilitySpace
          (commonModal M.poss (ratEvent M.toPossibilitySpace
            (bestRespPointProp weakDomCorollaryFailurePayoff))) ≤
        outcome (localElimOp (weakDomProp weakDomCorollaryFailurePayoff))) ∧
      ¬ (restrictionOfEvent M.toPossibilitySpace
          (commonModal M.poss (ratEvent M.toPossibilitySpace
            (bestRespPointProp weakDomCorollaryFailurePayoff))) ≤
        outcome (localElimOp (mixedWeakDomProp weakDomCorollaryFailurePayoff))) := by
  have hunif :
      (∀ i, (outcome (globalElimOp (bestRespPointProp weakDomCorollaryFailurePayoff)) i).Nonempty) ∨
        (∀ i, outcome (globalElimOp (bestRespPointProp weakDomCorollaryFailurePayoff)) i = ∅) := by
    refine Or.inl fun i ↦ ?_
    rw [outcome_globalElimOp_bestRespPoint_weakDomCorollaryFailure]
    exact Set.univ_nonempty
  obtain ⟨P, hP, hle⟩ := outcome_le_restrictionOfEvent_commonModal_ratEvent
    (fun _ : Fin 2 ↦ Bool) (bestRespPointProp weakDomCorollaryFailurePayoff) hunif
  refine ⟨P, hP, ?_⟩
  dsimp only
  have hmem0 : false ∈
      restrictionOfEvent (standardKnowledgeSpace (fun _ : Fin 2 ↦ Bool) P hP).toPossibilitySpace
        (commonModal (standardKnowledgeSpace (fun _ : Fin 2 ↦ Bool) P hP).poss
          (ratEvent (standardKnowledgeSpace (fun _ : Fin 2 ↦ Bool) P hP).toPossibilitySpace
            (bestRespPointProp weakDomCorollaryFailurePayoff))) 0 := by
    apply hle 0
    rw [outcome_globalElimOp_bestRespPoint_weakDomCorollaryFailure]
    exact Set.mem_univ false
  obtain ⟨hnotwd, hnotmwd⟩ := false_notMem_outcome_localElimOp_weakDomCorollaryFailure
  exact ⟨fun hsub ↦ hnotwd (hsub 0 hmem0), fun hsub ↦ hnotmwd (hsub 0 hmem0)⟩

end Section5NonMonotonicityAndWeakDomFailure

section ErratumCounterexamples

/-- Monotonic optimality family on `Fin 2 → Bool` where player 0 accepts all strategies (`True`)
and player 1 rejects all strategies (`False`). -/
def erratumMonotonicPhi (i : Fin 2) (_ : Bool) (_ : Set Bool)
    (_ : Set (OppStrategies (fun _ : Fin 2 ↦ Bool) i)) : Prop :=
  i = 0

/-- `erratumMonotonicPhi` is monotonic for every player. -/
theorem isMonotonicProp_erratumMonotonicPhi (i : Fin 2) :
    IsMonotonicProp (X := fun _ : Fin 2 ↦ Bool) (erratumMonotonicPhi i) :=
  fun _ _ _ _ h ↦ h

/-- The global elimination outcome of `erratumMonotonicPhi` is `(Set.univ, ∅)`. -/
theorem outcome_globalElimOp_erratumMonotonicPhi :
    outcome (globalElimOp erratumMonotonicPhi) = fun i : Fin 2 ↦ if i = 0 then Set.univ else ∅ := by
  have h1 : downIterate (globalElimOp erratumMonotonicPhi) 1 =
      fun i : Fin 2 ↦ if i = 0 then Set.univ else ∅ := by
    rw [← zero_add (1 : Ordinal), downIterate_succ, downIterate_zero]
    funext i
    ext b
    fin_cases i <;> simp [erratumMonotonicPhi, mem_globalElimOp_iff]
  have h2 : downIterate (globalElimOp erratumMonotonicPhi) (1 + 1) =
      downIterate (globalElimOp erratumMonotonicPhi) 1 := by
    rw [downIterate_succ, h1]
    funext i
    ext b
    fin_cases i <;> simp [erratumMonotonicPhi, mem_globalElimOp_iff]
  exact (outcome_eq_downIterate_of_isFixedPt
    (antitone_downIterate_of_contracting (globalElimOp_le _)) h2).trans h1

/-- **Erratum counterexample (monotonic optimality properties)**: for `erratumMonotonicPhi`,
no knowledge model (standard or otherwise) satisfies
$T_\phi^\infty \le G_{K^* \mathbf{RAT}(\phi)}$. -/
theorem theorem1_iii_counterexample_monotonic :
    ¬ ∃ (M : KnowledgeSpace.{0, 0, 0} (fun _ : Fin 2 ↦ Bool) (fun _ ↦ Set.univ)),
      outcome (globalElimOp erratumMonotonicPhi) ≤
        restrictionOfEvent M.toPossibilitySpace
          (commonModal M.poss (ratEvent M.toPossibilitySpace erratumMonotonicPhi)) := by
  rw [exists_knowledgeSpace_outcome_le_iff _ isMonotonicProp_erratumMonotonicPhi,
    outcome_globalElimOp_erratumMonotonicPhi]
  rintro (hne | hemp)
  · obtain ⟨b, hb⟩ := hne 1
    simp at hb
  · have h0 := hemp 0
    simp only [↓reduceIte, Set.univ_eq_empty_iff] at h0
    exact h0.false false

/-- Two-player strategic game over $\mathbb{N}$ where player 0 has constant payoff `0` and
player 1 receives payoff equal to their own chosen natural number $s_1$. -/
def erratumInfinitePayoff (i : Fin 2) (s : Fin 2 → ℕ) : ℝ :=
  if i = 0 then 0 else (s 1 : ℝ)

/-- Every natural number is `weakDomProp`-optimal for player 0 in `erratumInfinitePayoff`. -/
theorem weakDomProp_erratumInfinitePayoff_zero (n : ℕ)
    (B : Set (OppStrategies (fun _ : Fin 2 ↦ ℕ) 0)) :
    weakDomProp erratumInfinitePayoff 0 n Set.univ B := by
  rintro ⟨_, -, -, sOpp, -, hgt⟩
  simp [erratumInfinitePayoff] at hgt

/-- No natural number is `weakDomProp`-optimal for player 1 on `Set.univ` in
`erratumInfinitePayoff` (since $n + 1$ strictly dominates $n$). -/
theorem not_weakDomProp_erratumInfinitePayoff_one (n : ℕ) :
    ¬ weakDomProp erratumInfinitePayoff 1 n Set.univ Set.univ := by
  intro hwd
  refine hwd ⟨n + 1, Set.mem_univ _, fun sOpp _ ↦ ?_, ⟨fun _ ↦ 0, Set.mem_univ _, ?_⟩⟩
  · simp only [erratumInfinitePayoff, one_ne_zero, ↓reduceIte, joinStrategy_self, Nat.cast_add,
      Nat.cast_one, ge_iff_le]
    linarith
  · simp only [erratumInfinitePayoff, one_ne_zero, ↓reduceIte, joinStrategy_self, Nat.cast_add,
      Nat.cast_one, gt_iff_lt]
    linarith

/-- On `erratumInfinitePayoff`, `outcome (globalElimOp (weakDomProp erratumInfinitePayoff))` has
component 0 equal to `Set.univ` and component 1 equal to `∅`. -/
theorem outcome_globalElimOp_erratumInfinitePayoff :
    outcome (globalElimOp (weakDomProp erratumInfinitePayoff)) =
      fun i : Fin 2 ↦ if i = 0 then Set.univ else ∅ := by
  have h1 : downIterate (globalElimOp (weakDomProp erratumInfinitePayoff)) 1 =
      fun i : Fin 2 ↦ if i = 0 then Set.univ else ∅ := by
    rw [← zero_add (1 : Ordinal), downIterate_succ, downIterate_zero]
    funext i
    ext n
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, mem_globalElimOp_iff]
      exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨trivial, weakDomProp_erratumInfinitePayoff_zero n _⟩⟩
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, mem_globalElimOp_iff,
        Set.mem_empty_iff_false, iff_false]
      intro h
      exact not_weakDomProp_erratumInfinitePayoff_one n (by simpa using h.2)
  have h2 : downIterate (globalElimOp (weakDomProp erratumInfinitePayoff)) (1 + 1) =
      downIterate (globalElimOp (weakDomProp erratumInfinitePayoff)) 1 := by
    rw [downIterate_succ, h1]
    funext i
    ext n
    fin_cases i
    · simp only [Fin.zero_eta, ↓reduceIte, mem_globalElimOp_iff, Set.mem_univ, true_and, iff_true]
      exact weakDomProp_erratumInfinitePayoff_zero n _
    · simp [mem_globalElimOp_iff]
  exact (outcome_eq_downIterate_of_isFixedPt
    (antitone_downIterate_of_contracting (globalElimOp_le _)) h2).trans h1

/-- **Erratum counterexample (concrete weak-dominance game)**: on `erratumInfinitePayoff`, no
knowledge model $M$ satisfies
$T_{\mathit{wd}}^\infty \le G_{K^* \mathbf{RAT}(\mathit{wd})}$. -/
theorem theorem1_iii_counterexample_weakDom :
    ¬ ∃ (M : KnowledgeSpace.{0, 0, 0} (fun _ : Fin 2 ↦ ℕ) (fun _ ↦ Set.univ)),
      outcome (globalElimOp (weakDomProp erratumInfinitePayoff)) ≤
        restrictionOfEvent M.toPossibilitySpace
          (commonModal M.poss (ratEvent M.toPossibilitySpace
            (weakDomProp erratumInfinitePayoff))) := by
  rintro ⟨M, hle⟩
  have h0 : (0 : ℕ) ∈ outcome (globalElimOp (weakDomProp erratumInfinitePayoff)) 0 := by
    rw [outcome_globalElimOp_erratumInfinitePayoff]
    simp
  obtain ⟨ω, hωE, -⟩ := hle 0 h0
  have hrat : ω ∈ ratEvent M.toPossibilitySpace (weakDomProp erratumInfinitePayoff) :=
    commonModal_subset_self (fun j ω' ↦ (M.isKnowledge j).mem_self ω') _ 0 hωE
  have hrat1 : IsRationalAt M.toPossibilitySpace (weakDomProp erratumInfinitePayoff) ω 1 :=
    mem_ratEvent_iff.mp hrat 1
  rw [isRationalAt_iff] at hrat1
  let sOpp : OppStrategies (fun _ : Fin 2 ↦ ℕ) 1 :=
    oppProj 1 (fun j : Fin 2 ↦ M.strategy j ω)
  have hsOpp : sOpp ∈ oppRestriction (restrictionOfEvent M.toPossibilitySpace (M.poss 1 ω)) 1 :=
    mem_oppRestriction_iff.mpr fun j ↦ ⟨ω, (M.isKnowledge 1).mem_self ω, rfl⟩
  refine hrat1 ⟨M.strategy 1 ω + 1, Set.mem_univ _, fun sOpp' _ ↦ ?_, ⟨sOpp, hsOpp, ?_⟩⟩
  · simp only [erratumInfinitePayoff, one_ne_zero, ↓reduceIte, joinStrategy_self, Nat.cast_add,
      Nat.cast_one, ge_iff_le]
    linarith
  · simp only [erratumInfinitePayoff, one_ne_zero, ↓reduceIte, joinStrategy_self, Nat.cast_add,
      Nat.cast_one, gt_iff_lt]
    linarith

end ErratumCounterexamples

end Papers.arxiv_1010_5595
