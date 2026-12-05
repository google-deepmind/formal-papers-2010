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

public import Papers.arxiv_1010_3425.GeneralGRecursion

/-!
# Sequential Chain-Rule Factorization, Backward Induction, and `G`-Computation

Formalization of the sequential chain-rule factorization of joint trajectory densities, the
extensive-form step-down backward recursion for general trajectory payoffs `Y*` and terminal
consequences `k(Y)`, deterministic and static treatment-strategy specializations, and Robins's
closed-form `G`-computation rollout from Sections 4 and 5.3 of `arXiv:1010.3425v1`
(`apd_vd_reformatted.tex`), proved under standard Lean axioms.

## Main declarations

- **Chain-rule factorization**:
  `cylinderMarginal_histBeforeAct_eq_mul_obsStepCondProb`,
  `cylinderMarginal_histAfterAct_succ_eq_mul_actStepCondProb`,
  `cylinderMarginal_histAfterAct_eq_prod`, `cylinderMarginal_histBeforeAct_eq_prod`,
  `seqJointDist_eq_prod_stepCondProb`, `expectedConsequence_eq_sum_prod_stepCondProb`.
- **Extensive-form backward recursion**: `backwardActStep`, `backwardObsStep`, `backwardEval`,
  `dependsOn_backwardEval`, `backwardEval_of_marginal_eq_zero`, `backwardEval_eq_condConsequence`,
  `backwardEval_zero_eq_sum`, `backwardEval_zero_eq_expectedConsequence`.
- **Deterministic and static recursion**:
  `DynamicStrategy.traj_update_last`, `determBackwardStep`, `determBackwardEval`,
  `determBackwardEval_congr_prefix`, `determBackwardEval_eq_determGRecValue`,
  `determBackwardEval_eq_backwardEval`, `determBackwardEval_eq_condConsequence`,
  `determBackwardEval_zero_eq_sum`, `determBackwardEval_zero_eq_expectedConsequence`,
  `determBackwardEval_static_zero_eq_sum`, `determBackwardEval_static_zero_eq_expectedConsequence`.
- **Robins's `G`-computation formula**: `gComputationFormula`,
  `determGRecValue_eq_sum_prod_obsStepCondProb`, `determGRecValue_zero_eq_gComputationFormula`,
  `gRecValue_actionKernel_zero_eq_gComputationFormula`,
  `expectedConsequence_eq_gComputationFormula_of_isDeterministicRegime`,
  `determGRecValue_static_zero_eq_gComputationFormula`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:estimation}`, `\label{eq:factor0}`: `cylinderMarginal_histAfterAct_eq_prod`,
  `cylinderMarginal_histBeforeAct_eq_prod`, `seqJointDist_eq_prod_stepCondProb`,
  `expectedConsequence_eq_sum_prod_stepCondProb`.
- `\label{eq:fi0}`, `\label{eq:mainrecurl}`: `backwardActStep`,
  `backwardObsStep`, `backwardEval`, `backwardEval_of_marginal_eq_zero`,
  `backwardEval_eq_condConsequence`, `backwardEval_zero_eq_sum`,
  `backwardEval_zero_eq_expectedConsequence`.
- `\label{eq:determrecur}`: `determBackwardStep`, `determBackwardEval`,
  `determBackwardEval_eq_backwardEval`, `determBackwardEval_zero_eq_sum`,
  `determBackwardEval_zero_eq_expectedConsequence`, `determBackwardEval_static_zero_eq_sum`.
- `\label{sec:grec0}`, `\label{eq:determstandrecur}`: `gComputationFormula`,
  `determGRecValue_zero_eq_gComputationFormula`,
  `expectedConsequence_eq_gComputationFormula_of_isDeterministicRegime`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph ProbabilityTheory
open scoped BigOperators

/-! ### 1. Sequential Chain-Rule Factorization -/
section ChainRuleFactorization
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
  [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
/-- Single observation-step multiplicative chain rule: for pointwise nonnegative `q`, the
pre-action marginal on `histBeforeAct N i.1` equals the post-action marginal on `histAfterAct N i.1`
multiplied by `obsStepCondProb q i x`. -/
theorem cylinderMarginal_histBeforeAct_eq_mul_obsStepCondProb
    {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hq : ∀ z, 0 ≤ q z) (i : Fin (N + 1))
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    cylinderMarginal q (histBeforeAct N i.1) x =
      cylinderMarginal q (histAfterAct N i.1) x * obsStepCondProb q i x := by
  rw [obsStepCondProb_apply]
  by_cases h0 : cylinderMarginal q (histAfterAct N i.1) x = 0
  · have hle := cylinderMarginal_mono_subset hq (histAfterAct_subset_histBeforeAct N i.1) x
    rw [h0] at hle ⊢
    rw [le_antisymm hle (cylinderMarginal_nonneg hq (histBeforeAct N i.1) x), zero_mul]
  · exact (mul_div_cancel₀ _ h0).symm
/-- Single action-step multiplicative chain rule: for pointwise nonnegative `q`, the post-action
marginal on `histAfterAct N (j.1 + 1)` equals the pre-action marginal on `histBeforeAct N j.1`
multiplied by `actStepCondProb q j x`. -/
theorem cylinderMarginal_histAfterAct_succ_eq_mul_actStepCondProb
    {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hq : ∀ z, 0 ≤ q z) (j : Fin N)
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    cylinderMarginal q (histAfterAct N (j.1 + 1)) x =
      cylinderMarginal q (histBeforeAct N j.1) x * actStepCondProb q j x := by
  rw [actStepCondProb_apply]
  by_cases h0 : cylinderMarginal q (histBeforeAct N j.1) x = 0
  · have hle := cylinderMarginal_mono_subset hq (histBeforeAct_subset_histAfterAct_succ N j.1) x
    rw [h0] at hle ⊢
    rw [le_antisymm hle (cylinderMarginal_nonneg hq (histAfterAct N (j.1 + 1)) x), zero_mul]
  · exact (mul_div_cancel₀ _ h0).symm
private lemma filter_obs_le_eq_insert (m : Fin (N + 1)) :
    Finset.univ.filter (fun i : Fin (N + 1) ↦ i.1 ≤ m.1) =
      insert m (Finset.univ.filter (fun i : Fin (N + 1) ↦ i.1 < m.1)) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega
private lemma filter_obs_lt_succ_eq_le (j : Fin N) :
    Finset.univ.filter (fun i : Fin (N + 1) ↦ i.1 < j.1 + 1) =
      Finset.univ.filter (fun i : Fin (N + 1) ↦ i.1 ≤ j.1) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
private lemma filter_act_lt_succ_eq_insert (j : Fin N) :
    Finset.univ.filter (fun r : Fin N ↦ r.1 < j.1 + 1) =
      insert j (Finset.univ.filter (fun r : Fin N ↦ r.1 < j.1)) := by
  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega
/-- Prefix chain-rule factorization on post-action histories `histAfterAct N m.1` for any
probability distribution `q` on sequential trajectories, holding unconditionally for all `x`. -/
theorem cylinderMarginal_histAfterAct_eq_prod {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : IsProbDist q) (m : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v) :
    cylinderMarginal q (histAfterAct N m.1) x =
      (∏ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ i.1 < m.1), obsStepCondProb q i x) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m.1), actStepCondProb q j x := by
  induction m using Fin.induction with
  | zero =>
    have hobs0 : Finset.univ.filter (fun i : Fin (N + 1) ↦ i.1 < 0) = ∅ := by ext i; simp
    have hact0 : Finset.univ.filter (fun j : Fin N ↦ j.1 < 0) = ∅ := by ext j; simp
    rw [Fin.val_zero, histAfterAct_zero, cylinderMarginal_empty, hq.sum_eq_one, hobs0, hact0,
      Finset.prod_empty, Finset.prod_empty, mul_one]
  | succ j ih =>
    rw [Fin.val_succ, cylinderMarginal_histAfterAct_succ_eq_mul_actStepCondProb hq.nonneg j x]
    have hcast : cylinderMarginal q (histBeforeAct N j.1) x =
        cylinderMarginal q (histAfterAct N j.castSucc.1) x * obsStepCondProb q j.castSucc x := by
      simpa [Fin.val_castSucc] using
        cylinderMarginal_histBeforeAct_eq_mul_obsStepCondProb hq.nonneg j.castSucc x
    rw [hcast, ih, Fin.val_castSucc, filter_obs_lt_succ_eq_le j,
      show Finset.univ.filter (fun i : Fin (N + 1) ↦ i.1 ≤ j.1) =
        insert j.castSucc (Finset.univ.filter (fun i : Fin (N + 1) ↦ i.1 < j.1)) by
        simpa [Fin.val_castSucc] using filter_obs_le_eq_insert j.castSucc,
      filter_act_lt_succ_eq_insert j,
      Finset.prod_insert (by simp [Fin.val_castSucc]), Finset.prod_insert (by simp)]
    ring
/-- Prefix chain-rule factorization on pre-action histories `histBeforeAct N m.1` for any
probability distribution `q` on sequential trajectories, holding unconditionally for all `x`. -/
theorem cylinderMarginal_histBeforeAct_eq_prod {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : IsProbDist q) (m : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v) :
    cylinderMarginal q (histBeforeAct N m.1) x =
      (∏ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ i.1 ≤ m.1), obsStepCondProb q i x) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m.1), actStepCondProb q j x := by
  rw [cylinderMarginal_histBeforeAct_eq_mul_obsStepCondProb hq.nonneg m x,
    cylinderMarginal_histAfterAct_eq_prod hq m x, filter_obs_le_eq_insert m,
    Finset.prod_insert (by simp)]
  ring
/-- Full sequential trajectory factorization: for any probability distribution `q` on `SeqVar N`,
`q x` equals the product of all `N + 1` observation conditional probabilities multiplied by the
product of all `N` action conditional probabilities. -/
theorem seqJointDist_eq_prod_stepCondProb {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : IsProbDist q) (x : ∀ v : SeqVar N, seqSpace L A v) :
    q x = (∏ i : Fin (N + 1), obsStepCondProb q i x) * ∏ j : Fin N, actStepCondProb q j x := by
  have hlast := cylinderMarginal_histBeforeAct_eq_prod hq (Fin.last N) x
  have hobs : Finset.univ.filter (fun i : Fin (N + 1) ↦ i.1 ≤ N) = Finset.univ := by
    ext i; simp [Nat.le_of_lt_succ i.2]
  have hact : Finset.univ.filter (fun j : Fin N ↦ j.1 < N) = Finset.univ := by ext j; simp
  simpa [Fin.val_last, histBeforeAct_last, cylinderMarginal_univ, hobs, hact] using hlast
/-- Expresses `expectedConsequence q k` directly by summing the sequential chain-rule product
against `k(Y)` over all trajectories. -/
theorem expectedConsequence_eq_sum_prod_stepCondProb {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : IsProbDist q) (k : L (Fin.last N) → ℝ) :
    expectedConsequence q k =
      ∑ x : ∀ v : SeqVar N, seqSpace L A v,
        ((∏ i : Fin (N + 1), obsStepCondProb q i x) * ∏ j : Fin N, actStepCondProb q j x) *
          k (x (Sum.inl (Fin.last N))) := by
  rw [expectedConsequence_apply]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← seqJointDist_eq_prod_stepCondProb hq x]
end ChainRuleFactorization

/-! ### 2. Extensive-Form Step-Down Backward Recursion -/
section BackwardRecursion
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
private lemma update_congr_insert [DecidableEq (SeqVar N)] {H : Set (SeqVar N)} {v₀ : SeqVar N}
    {x₁ x₂ : ∀ v : SeqVar N, seqSpace L A v} (hxy : ∀ v ∈ H, x₁ v = x₂ v)
    (val : seqSpace L A v₀) :
    ∀ v ∈ insert v₀ H, Function.update x₁ v₀ val v = Function.update x₂ v₀ val v := fun v hv ↦ by
  by_cases heq : v = v₀
  · subst heq; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne heq, Function.update_of_ne heq]
    exact hxy v ((Set.mem_insert_iff.mp hv).resolve_left heq)
variable [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
/-- Single action-step backward expectation operator stepping from `histAfterAct N (j.1 + 1)` down
to `histBeforeAct N j.1` under `q`. -/
noncomputable def backwardActStep (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (j : Fin N)
    (fAfter : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) : ℝ :=
  ∑ a : A j, actStepCondProb q j (Function.update x (Sum.inr j) a) *
    fAfter (Function.update x (Sum.inr j) a)
lemma backwardActStep_def (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (j : Fin N)
    (fAfter : (∀ v : SeqVar N, seqSpace L A v) → ℝ) : backwardActStep q j fAfter = fun x ↦
      ∑ a : A j, actStepCondProb q j (Function.update x (Sum.inr j) a) *
        fAfter (Function.update x (Sum.inr j) a) := rfl
@[simp, grind =] lemma backwardActStep_apply (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (j : Fin N) (fAfter : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (x : ∀ v : SeqVar N, seqSpace L A v) : backwardActStep q j fAfter x =
      ∑ a : A j, actStepCondProb q j (Function.update x (Sum.inr j) a) *
        fAfter (Function.update x (Sum.inr j) a) := rfl
/-- If `fAfter` depends only on `histAfterAct N (j.1 + 1)`, then `backwardActStep q j fAfter`
depends only on `histBeforeAct N j.1`. -/
theorem dependsOn_backwardActStep (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (j : Fin N)
    {fAfter : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hf : DependsOn fAfter (histAfterAct N (j.1 + 1))) :
    DependsOn (backwardActStep q j fAfter) (histBeforeAct N j.1) := fun x₁ x₂ hxy ↦ by
  rw [backwardActStep_apply, backwardActStep_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  let va : seqSpace L A (Sum.inr j) := a
  have haft : ∀ v ∈ histAfterAct N (j.1 + 1),
      Function.update x₁ (Sum.inr j) va v = Function.update x₂ (Sum.inr j) va v := by
    rw [← insert_inr_histBeforeAct j]; exact update_congr_insert hxy va
  change actStepCondProb q j (Function.update x₁ (Sum.inr j) va) *
      fAfter (Function.update x₁ (Sum.inr j) va) =
    actStepCondProb q j (Function.update x₂ (Sum.inr j) va) *
      fAfter (Function.update x₂ (Sum.inr j) va)
  rw [dependsOn_actStepCondProb q j haft, hf haft]
/-- Null-history zero preservation for `backwardActStep` when `histBeforeAct N j.1` has zero
marginal under `q`. -/
theorem backwardActStep_of_marginal_eq_zero {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (j : Fin N) (fAfter : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    {x : ∀ v : SeqVar N, seqSpace L A v} (h0 : cylinderMarginal q (histBeforeAct N j.1) x = 0) :
    backwardActStep q j fAfter x = 0 := by
  rw [backwardActStep_apply]; refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [actStepCondProb_apply, dependsOn_cylinderMarginal q (histBeforeAct N j.1)
    (update_eq_on_of_notMem (inr_notMem_histBeforeAct j) x a), h0, div_zero, zero_mul]
/-- Single observation-step backward expectation operator stepping from `histBeforeAct N i.1` down
to `histAfterAct N i.1` under `q`. -/
noncomputable def backwardObsStep (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (i : Fin (N + 1))
    (fBefore : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) : ℝ :=
  ∑ l : L i, obsStepCondProb q i (Function.update x (Sum.inl i) l) *
    fBefore (Function.update x (Sum.inl i) l)
lemma backwardObsStep_def (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (i : Fin (N + 1))
    (fBefore : (∀ v : SeqVar N, seqSpace L A v) → ℝ) : backwardObsStep q i fBefore = fun x ↦
      ∑ l : L i, obsStepCondProb q i (Function.update x (Sum.inl i) l) *
        fBefore (Function.update x (Sum.inl i) l) := rfl
@[simp, grind =] lemma backwardObsStep_apply (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (i : Fin (N + 1)) (fBefore : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (x : ∀ v : SeqVar N, seqSpace L A v) : backwardObsStep q i fBefore x =
      ∑ l : L i, obsStepCondProb q i (Function.update x (Sum.inl i) l) *
        fBefore (Function.update x (Sum.inl i) l) := rfl
/-- If `fBefore` depends only on `histBeforeAct N i.1`, then `backwardObsStep q i fBefore`
depends only on `histAfterAct N i.1`. -/
theorem dependsOn_backwardObsStep (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (i : Fin (N + 1))
    {fBefore : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hf : DependsOn fBefore (histBeforeAct N i.1)) :
    DependsOn (backwardObsStep q i fBefore) (histAfterAct N i.1) := fun x₁ x₂ hxy ↦ by
  rw [backwardObsStep_apply, backwardObsStep_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  let vl : seqSpace L A (Sum.inl i) := l
  have hbef : ∀ v ∈ histBeforeAct N i.1,
      Function.update x₁ (Sum.inl i) vl v = Function.update x₂ (Sum.inl i) vl v := by
    rw [← insert_inl_histAfterAct i]; exact update_congr_insert hxy vl
  change obsStepCondProb q i (Function.update x₁ (Sum.inl i) vl) *
      fBefore (Function.update x₁ (Sum.inl i) vl) =
    obsStepCondProb q i (Function.update x₂ (Sum.inl i) vl) *
      fBefore (Function.update x₂ (Sum.inl i) vl)
  rw [dependsOn_obsStepCondProb q i hbef, hf hbef]
/-- Null-history zero preservation for `backwardObsStep` when `histAfterAct N i.1` has zero
marginal under `q`. -/
theorem backwardObsStep_of_marginal_eq_zero {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (i : Fin (N + 1)) (fBefore : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    {x : ∀ v : SeqVar N, seqSpace L A v} (h0 : cylinderMarginal q (histAfterAct N i.1) x = 0) :
    backwardObsStep q i fBefore x = 0 := by
  rw [backwardObsStep_apply]; refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [obsStepCondProb_apply, dependsOn_cylinderMarginal q (histAfterAct N i.1)
    (update_eq_on_of_notMem (inl_notMem_histAfterAct i) x l), h0, div_zero, zero_mul]
/-- Extensive-form step-down backward evaluation of a full-trajectory payoff `Ystar` under `q`,
starting at `Fin.last N` via `backwardObsStep` and alternating `backwardActStep` and
`backwardObsStep` down to stage `0`. -/
noncomputable def backwardEval (q Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (m : Fin (N + 1)) : (∀ v : SeqVar N, seqSpace L A v) → ℝ :=
  Fin.reverseInduction (backwardObsStep q (Fin.last N) Ystar)
    (fun j fNext ↦ backwardObsStep q j.castSucc (backwardActStep q j fNext)) m
lemma backwardEval_def (q Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (m : Fin (N + 1)) :
    backwardEval q Ystar m = Fin.reverseInduction (backwardObsStep q (Fin.last N) Ystar)
      (fun j fNext ↦ backwardObsStep q j.castSucc (backwardActStep q j fNext)) m := rfl
@[simp, grind =] theorem backwardEval_last (q Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) :
    backwardEval q Ystar (Fin.last N) = backwardObsStep q (Fin.last N) Ystar := by
  dsimp only [backwardEval]; exact Fin.reverseInduction_last
@[simp, grind =] theorem backwardEval_castSucc (q Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (j : Fin N) : backwardEval q Ystar j.castSucc =
      backwardObsStep q j.castSucc (backwardActStep q j (backwardEval q Ystar j.succ)) := by
  dsimp only [backwardEval]; exact Fin.reverseInduction_castSucc j
/-- At every stage `m : Fin (N + 1)`, `backwardEval q Ystar m` depends only on coordinates in
`histAfterAct N m.1`. -/
theorem dependsOn_backwardEval (q Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (m : Fin (N + 1)) : DependsOn (backwardEval q Ystar m) (histAfterAct N m.1) := by
  induction m using Fin.reverseInduction with
  | last =>
    rw [backwardEval_last]; refine dependsOn_backwardObsStep q (Fin.last N) fun x₁ x₂ hxy ↦ ?_
    rw [Fin.val_last, histBeforeAct_last] at hxy
    exact congrArg Ystar (funext fun v ↦ hxy v trivial)
  | cast j ih =>
    rw [backwardEval_castSucc]
    exact dependsOn_backwardObsStep q j.castSucc
      (by simpa [Fin.val_castSucc] using
        dependsOn_backwardActStep q j (by simpa [Fin.val_succ] using ih))
/-- Null-history zero preservation for `backwardEval`: whenever `histAfterAct N m.1` has zero
marginal under `q`, `backwardEval q Ystar m x = 0`. -/
theorem backwardEval_of_marginal_eq_zero {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (m : Fin (N + 1))
    {x : ∀ v : SeqVar N, seqSpace L A v} (h0 : cylinderMarginal q (histAfterAct N m.1) x = 0) :
    backwardEval q Ystar m x = 0 := by
  cases m using Fin.lastCases with
  | last => rw [backwardEval_last]; exact backwardObsStep_of_marginal_eq_zero (Fin.last N) Ystar h0
  | cast j => rw [backwardEval_castSucc]; exact backwardObsStep_of_marginal_eq_zero j.castSucc _ h0
/-- Exact equivalence between extensive-form step-down `backwardEval` and conditional expectation
`condConsequence` on `histAfterAct N m.1` for every pointwise nonnegative `q` and trajectory `x`. -/
theorem backwardEval_eq_condConsequence {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : ∀ z, 0 ≤ q z) (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (m : Fin (N + 1))
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    backwardEval q Ystar m x = condConsequence q Ystar (histAfterAct N m.1) x := by
  induction m using Fin.reverseInduction generalizing x with
  | last =>
    rw [backwardEval_last, backwardObsStep_apply,
      condConsequence_histAfterAct_eq_sum_obs hq Ystar (Fin.last N) x]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    set xy := Function.update x (Sum.inl (Fin.last N)) y
    by_cases hqxy : q xy = 0
    · have hobs0 : obsStepCondProb q (Fin.last N) xy = 0 := by
        rw [obsStepCondProb_apply, Fin.val_last, histBeforeAct_last, cylinderMarginal_univ,
          hqxy, zero_div]
      rw [hobs0, zero_mul, zero_mul]
    · have hpos : 0 < q xy := lt_of_le_of_ne (hq xy) (Ne.symm hqxy)
      rw [Fin.val_last, histBeforeAct_last, condConsequence_univ_of_pos Ystar hpos]
  | cast j ih =>
    have hact : backwardActStep q j (backwardEval q Ystar j.succ) =
        condConsequence q Ystar (histBeforeAct N j.1) := funext fun z ↦ by
      rw [backwardActStep_apply, condConsequence_histBeforeAct_eq_sum_act hq Ystar j z]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ih (Function.update z (Sum.inr j) a), Fin.val_succ]
    rw [backwardEval_castSucc, hact, backwardObsStep_apply,
      condConsequence_histAfterAct_eq_sum_obs hq Ystar j.castSucc x]
    rfl
/-- Under any probability distribution `q`, stage-`0` extensive-form `backwardEval` evaluates to
the full-trajectory expectation `∑ z, q z * Ystar z`. -/
theorem backwardEval_zero_eq_sum {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hq : IsProbDist q)
    (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    backwardEval q Ystar 0 x = ∑ z, q z * Ystar z := by
  rw [backwardEval_eq_condConsequence hq.nonneg Ystar 0 x, Fin.val_zero, histAfterAct_zero,
    condConsequence_empty_eq_sum hq Ystar x]
/-- Under any probability distribution `q`, stage-`0` extensive-form `backwardEval` applied to a
terminal payoff `z ↦ k (z (Sum.inl (Fin.last N)))` recovers `expectedConsequence q k`. -/
theorem backwardEval_zero_eq_expectedConsequence {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : IsProbDist q) (k : L (Fin.last N) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    backwardEval q (fun z ↦ k (z (Sum.inl (Fin.last N)))) 0 x = expectedConsequence q k :=
  backwardEval_zero_eq_sum hq _ x
end BackwardRecursion

/-! ### 3. Deterministic Extensive-Form Recursion and Static Specialization -/
section DeterministicBackwardRecursion
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
private lemma forall_lt_update_iff [DecidableEq (Fin (N + 1))] (l l' : ∀ i : Fin (N + 1), L i)
    (m : Fin (N + 1)) :
    (∀ i : Fin (N + 1), i.1 < m.1 + 1 → l' i = Function.update l m (l' m) i) ↔
      ∀ i : Fin (N + 1), i.1 < m.1 → l' i = l i := by
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have him : i ≠ m := fun heq ↦ by subst heq; exact lt_irrefl _ hi
    have h1 := h i (Nat.lt_succ_of_lt hi); rwa [Function.update_of_ne him] at h1
  · by_cases him : i = m
    · subst him; exact (Function.update_self i _ l).symm
    · rw [Function.update_of_ne him]
      have hne_val : i.1 ≠ m.1 := fun heq ↦ him (Fin.ext heq)
      exact h i (by omega)
/-- Updating an observation trajectory `l` at `Fin.last N` commutes with `g.traj`, since
non-anticipative actions only depend on indices `< N`. -/
theorem DynamicStrategy.traj_update_last (g : DynamicStrategy L A)
    (l : ∀ i : Fin (N + 1), L i) (y : L (Fin.last N)) :
    g.traj (Function.update l (Fin.last N) y) =
      Function.update (g.traj l) (Sum.inl (Fin.last N))
        (show seqSpace L A (Sum.inl (Fin.last N)) from y) := by
  classical
  funext v; cases v with
  | inl i =>
    by_cases hi : i = Fin.last N
    · subst hi
      exact (DynamicStrategy.traj_inl g _ _).trans ((Function.update_self (Fin.last N) y l).trans
        (Function.update_self (Sum.inl (Fin.last N)) _ (g.traj l)).symm)
    · have hne : (Sum.inl i : SeqVar N) ≠ Sum.inl (Fin.last N) := fun h ↦ hi (Sum.inl.inj h)
      exact (DynamicStrategy.traj_inl g _ i).trans
        ((Function.update_of_ne hi y l).trans (Function.update_of_ne hne _ (g.traj l)).symm)
  | inr j =>
    rw [DynamicStrategy.traj_inr, Function.update_of_ne Sum.inr_ne_inl, DynamicStrategy.traj_inr]
    refine g.dependsOn_prefix j fun i hi ↦ Function.update_of_ne (fun h ↦ ?_) y l
    have hjN := j.2; subst h; simp only [Fin.val_last] at hi; omega
section WithFiniteCoords
variable [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
/-- Single backward observation step along a non-randomized strategy `g` under distribution `q`. -/
noncomputable def determBackwardStep (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (j : Fin N) (fNext : (∀ i : Fin (N + 1), L i) → ℝ)
    (l : ∀ i : Fin (N + 1), L i) : ℝ :=
  ∑ l' : L j.castSucc,
    obsStepCondProb q j.castSucc (g.traj (Function.update l j.castSucc l')) *
      fNext (Function.update l j.castSucc l')
lemma determBackwardStep_def (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (j : Fin N) (fNext : (∀ i : Fin (N + 1), L i) → ℝ) :
    determBackwardStep q g j fNext = fun l ↦ ∑ l' : L j.castSucc,
      obsStepCondProb q j.castSucc (g.traj (Function.update l j.castSucc l')) *
        fNext (Function.update l j.castSucc l') := rfl
@[simp, grind =] lemma determBackwardStep_apply (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (j : Fin N) (fNext : (∀ i : Fin (N + 1), L i) → ℝ)
    (l : ∀ i : Fin (N + 1), L i) : determBackwardStep q g j fNext l = ∑ l' : L j.castSucc,
      obsStepCondProb q j.castSucc (g.traj (Function.update l j.castSucc l')) *
        fNext (Function.update l j.castSucc l') := rfl
/-- `determBackwardStep` has the same operator form as `determGRecStep`. -/
theorem determBackwardStep_eq_determGRecStep (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (j : Fin N) (fNext : (∀ i : Fin (N + 1), L i) → ℝ) :
    determBackwardStep q g j fNext = determGRecStep q g j fNext := rfl
/-- Deterministic extensive-form backward evaluation of a trajectory payoff `Ystar` along `g`. -/
noncomputable def determBackwardEval (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (m : Fin (N + 1)) : (∀ i : Fin (N + 1), L i) → ℝ :=
  Fin.reverseInduction
    (fun l ↦ ∑ y : L (Fin.last N),
      obsStepCondProb q (Fin.last N) (g.traj (Function.update l (Fin.last N) y)) *
        Ystar (g.traj (Function.update l (Fin.last N) y)))
    (fun j fNext ↦ determBackwardStep q g j fNext) m
lemma determBackwardEval_def (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (m : Fin (N + 1)) :
    determBackwardEval q g Ystar m = Fin.reverseInduction
      (fun l ↦ ∑ y : L (Fin.last N),
        obsStepCondProb q (Fin.last N) (g.traj (Function.update l (Fin.last N) y)) *
          Ystar (g.traj (Function.update l (Fin.last N) y)))
      (fun j fNext ↦ determBackwardStep q g j fNext) m := rfl
@[simp, grind =] theorem determBackwardEval_last (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) :
    determBackwardEval q g Ystar (Fin.last N) = fun l ↦ ∑ y : L (Fin.last N),
      obsStepCondProb q (Fin.last N) (g.traj (Function.update l (Fin.last N) y)) *
        Ystar (g.traj (Function.update l (Fin.last N) y)) := by
  dsimp only [determBackwardEval]; exact Fin.reverseInduction_last
@[simp, grind =] theorem determBackwardEval_castSucc (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (j : Fin N) :
    determBackwardEval q g Ystar j.castSucc =
      determBackwardStep q g j (determBackwardEval q g Ystar j.succ) := by
  dsimp only [determBackwardEval]; exact Fin.reverseInduction_castSucc j
/-- Prefix congruence of `determBackwardEval`: at stage `m`, `determBackwardEval q g Ystar m l`
depends only on observations `l i` with `i.1 < m.1`. -/
theorem determBackwardEval_congr_prefix (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (m : Fin (N + 1)) {l₁ l₂ : ∀ i : Fin (N + 1), L i}
    (hl : ∀ i : Fin (N + 1), i.1 < m.1 → l₁ i = l₂ i) :
    determBackwardEval q g Ystar m l₁ = determBackwardEval q g Ystar m l₂ := by
  induction m using Fin.reverseInduction generalizing l₁ l₂ with
  | last =>
    classical
    rw [determBackwardEval_last]; dsimp only; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hup : Function.update l₁ (Fin.last N) y = Function.update l₂ (Fin.last N) y := by
      funext i; by_cases hi : i = Fin.last N
      · subst hi; simp
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        have hi_lt := i.2; have hne_val : i.1 ≠ N := fun h ↦ hi (Fin.ext h)
        exact hl i (by rw [Fin.val_last]; omega)
    rw [hup]
  | cast j ih =>
    classical
    rw [determBackwardEval_castSucc, determBackwardStep_apply, determBackwardStep_apply]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    have hlu : ∀ i : Fin (N + 1), i.1 < j.succ.1 →
        Function.update l₁ j.castSucc l' i = Function.update l₂ j.castSucc l' i := fun i hi ↦ by
      by_cases hij : i = j.castSucc
      · subst hij; simp
      · rw [Function.update_of_ne hij, Function.update_of_ne hij]
        have hne_val : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        rw [Fin.val_succ] at hi; exact hl i (by rw [Fin.val_castSucc]; omega)
    have hobs : obsStepCondProb q j.castSucc (g.traj (Function.update l₁ j.castSucc l')) =
        obsStepCondProb q j.castSucc (g.traj (Function.update l₂ j.castSucc l')) :=
      dependsOn_obsStepCondProb q j.castSucc fun v hv ↦
        g.traj_eq_on_histAfterAct (fun i hi ↦ hlu i (by simpa [Fin.val_succ] using hi)) v
          (histBeforeAct_subset_histAfterAct_succ N j.1 (by simpa [Fin.val_castSucc] using hv))
    rw [hobs, ih hlu]
/-- For terminal payoffs `z ↦ k (z (Sum.inl (Fin.last N)))` and pointwise nonnegative `q`,
`determBackwardEval` coincides with `determGRecValue q g k` at every stage `m`. -/
theorem determBackwardEval_eq_determGRecValue {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : ∀ z, 0 ≤ q z) (g : DynamicStrategy L A) (k : L (Fin.last N) → ℝ) (m : Fin (N + 1)) :
    determBackwardEval q g (fun z ↦ k (z (Sum.inl (Fin.last N)))) m =
      determGRecValue q g k m := by
  induction m using Fin.reverseInduction with
  | last =>
    funext l; rw [determBackwardEval_last, determGRecValue_last]; dsimp only
    have hcond := backwardEval_eq_condConsequence hq
      (fun z ↦ k (z (Sum.inl (Fin.last N)))) (Fin.last N) (g.traj l)
    rw [Fin.val_last] at hcond; rw [← hcond, backwardEval_last, backwardObsStep_apply]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [g.traj_update_last l y]
  | cast j ih =>
    rw [determBackwardEval_castSucc, determGRecValue_castSucc,
      determBackwardStep_eq_determGRecStep, ih]
/-- Under `hq : ∀ z, 0 ≤ q z` and `IsDeterministicRegime q g`, `determBackwardEval` agrees with
extensive-form `backwardEval` along `g.traj l` at every stage `m` and observation sequence `l`. -/
theorem determBackwardEval_eq_backwardEval {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : ∀ z, 0 ≤ q z) {g : DynamicStrategy L A} (hdet : IsDeterministicRegime q g)
    (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (m : Fin (N + 1))
    (l : ∀ i : Fin (N + 1), L i) :
    determBackwardEval q g Ystar m l = backwardEval q Ystar m (g.traj l) := by
  induction m using Fin.reverseInduction generalizing l with
  | last =>
    rw [determBackwardEval_last, backwardEval_last, backwardObsStep_apply]; dsimp only
    exact Finset.sum_congr rfl fun y _ ↦ by rw [g.traj_update_last l y]
  | cast j ih =>
    classical
    rw [determBackwardEval_castSucc, determBackwardStep_apply, backwardEval_castSucc,
      backwardObsStep_apply]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    set lu := Function.update l j.castSucc l'
    let vl' : seqSpace L A (Sum.inl j.castSucc) := l'
    set xl := Function.update (g.traj l) (Sum.inl j.castSucc) vl'
    have hxl_bef : ∀ v ∈ histBeforeAct N j.1, xl v = g.traj lu v := fun v hv ↦ by
      cases v with
      | inl i =>
        by_cases hi : i = j.castSucc
        · subst hi; exact (Function.update_self (Sum.inl j.castSucc) vl' (g.traj l)).trans
            (Function.update_self j.castSucc l' l).symm
        · exact (Function.update_of_ne (fun h ↦ hi (Sum.inl.inj h)) vl' (g.traj l)).trans
            (Function.update_of_ne hi l' l).symm
      | inr r =>
        have hr : r.1 < j.1 := inr_mem_histBeforeAct_iff.mp hv
        rw [show xl (Sum.inr r) = g.traj l (Sum.inr r) from
          Function.update_of_ne Sum.inr_ne_inl vl' _]
        refine g.dependsOn_prefix r fun i hi ↦ (Function.update_of_ne (fun h ↦ ?_) l' l).symm
        subst h; simp at hi; omega
    have hobs : obsStepCondProb q j.castSucc (g.traj lu) = obsStepCondProb q j.castSucc xl :=
      dependsOn_obsStepCondProb q j.castSucc fun v hv ↦
        (hxl_bef v (by simpa [Fin.val_castSucc] using hv)).symm
    change obsStepCondProb q j.castSucc (g.traj lu) * determBackwardEval q g Ystar j.succ lu =
      obsStepCondProb q j.castSucc xl * backwardActStep q j (backwardEval q Ystar j.succ) xl
    by_cases hbef0 : cylinderMarginal q (histBeforeAct N j.1) xl = 0
    · rw [hobs, obsStepCondProb_apply, Fin.val_castSucc, hbef0, zero_div, zero_mul, zero_mul]
    · have hbef_pos : 0 < cylinderMarginal q (histBeforeAct N j.1) xl :=
        lt_of_le_of_ne (cylinderMarginal_nonneg hq _ xl) (Ne.symm hbef0)
      rw [hobs, backwardActStep_apply]; congr 1
      let a₀ : A j := g.act j lu
      let va₀ : seqSpace L A (Sum.inr j) := a₀
      have hxla_act : ∀ a : A j, g.act j (fun i ↦ Function.update xl (Sum.inr j)
          (show seqSpace L A (Sum.inr j) from a) (Sum.inl i)) = a₀ := fun a ↦
        g.dependsOn_prefix j fun i hi ↦ (Function.update_of_ne Sum.inl_ne_inr _ xl).trans
          (hxl_bef (Sum.inl i) (inl_mem_histBeforeAct_iff.mpr hi))
      have hxla_pos : ∀ a : A j, 0 < cylinderMarginal q (histBeforeAct N j.1)
          (Function.update xl (Sum.inr j) (show seqSpace L A (Sum.inr j) from a)) := fun a ↦ by
        rwa [dependsOn_cylinderMarginal q (histBeforeAct N j.1)
          (update_eq_on_of_notMem (inr_notMem_histBeforeAct j) xl a)]
      rw [Finset.sum_eq_single a₀]
      · have hker : actStepCondProb q j (Function.update xl (Sum.inr j) va₀) = 1 := by
          rw [hdet j _ (hxla_pos a₀), DynamicStrategy.actionKernel_apply, hxla_act a₀]
          exact ite_eq_left_iff.mpr fun h ↦
            (h (Function.update_self (Sum.inr j) va₀ xl).symm).elim
        have hxla_aft : ∀ v ∈ histAfterAct N (j.1 + 1),
            Function.update xl (Sum.inr j) va₀ v = g.traj lu v := fun v hv ↦ by
          by_cases heq : v = Sum.inr j
          · subst heq; exact Function.update_self (Sum.inr j) va₀ xl
          · rw [Function.update_of_ne heq]
            have hv' : v ∈ insert (Sum.inr j) (histBeforeAct N j.1) := by
              rwa [insert_inr_histBeforeAct]
            exact hxl_bef v ((Set.mem_insert_iff.mp hv').resolve_left heq)
        have hval : backwardEval q Ystar j.succ (Function.update xl (Sum.inr j) va₀) =
            backwardEval q Ystar j.succ (g.traj lu) :=
          dependsOn_backwardEval q Ystar j.succ (by simpa [Fin.val_succ] using hxla_aft)
        change determBackwardEval q g Ystar j.succ lu =
          actStepCondProb q j (Function.update xl (Sum.inr j) va₀) *
            backwardEval q Ystar j.succ (Function.update xl (Sum.inr j) va₀)
        rw [hker, one_mul, hval, ih lu]
      · intro a _ hne
        let va : seqSpace L A (Sum.inr j) := a
        have hker0 : actStepCondProb q j (Function.update xl (Sum.inr j) va) = 0 := by
          rw [hdet j _ (hxla_pos a), DynamicStrategy.actionKernel_apply, hxla_act a]
          exact ite_eq_right_iff.mpr fun h ↦
            (hne ((Function.update_self (Sum.inr j) va xl).symm.trans h.symm)).elim
        change actStepCondProb q j (Function.update xl (Sum.inr j) va) * _ = 0
        rw [hker0, zero_mul]
      · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
/-- Under `hq : ∀ z, 0 ≤ q z` and `IsDeterministicRegime q g`, `determBackwardEval` equals
`condConsequence q Ystar (histAfterAct N m.1) (g.traj l)` at every stage `m`. -/
theorem determBackwardEval_eq_condConsequence {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : ∀ z, 0 ≤ q z) {g : DynamicStrategy L A} (hdet : IsDeterministicRegime q g)
    (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (m : Fin (N + 1))
    (l : ∀ i : Fin (N + 1), L i) : determBackwardEval q g Ystar m l =
      condConsequence q Ystar (histAfterAct N m.1) (g.traj l) :=
  (determBackwardEval_eq_backwardEval hq hdet Ystar m l).trans
    (backwardEval_eq_condConsequence hq Ystar m (g.traj l))
/-- Under a probability distribution `q` implementing non-randomized strategy `g`, evaluating
`determBackwardEval q g Ystar` at stage `0` recovers `∑ z, q z * Ystar z`. -/
theorem determBackwardEval_zero_eq_sum {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : IsProbDist q) {g : DynamicStrategy L A} (hdet : IsDeterministicRegime q g)
    (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (l : ∀ i : Fin (N + 1), L i) :
    determBackwardEval q g Ystar 0 l = ∑ z, q z * Ystar z :=
  (determBackwardEval_eq_backwardEval hq.nonneg hdet Ystar 0 l).trans
    (backwardEval_zero_eq_sum hq Ystar (g.traj l))
/-- Under a probability distribution `q` implementing non-randomized strategy `g`, evaluating
`determBackwardEval` on `z ↦ k (z (Sum.inl (Fin.last N)))` at stage `0` yields
`expectedConsequence q k`. -/
theorem determBackwardEval_zero_eq_expectedConsequence {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : IsProbDist q) {g : DynamicStrategy L A} (hdet : IsDeterministicRegime q g)
    (k : L (Fin.last N) → ℝ) (l : ∀ i : Fin (N + 1), L i) :
    determBackwardEval q g (fun z ↦ k (z (Sum.inl (Fin.last N)))) 0 l =
      expectedConsequence q k := determBackwardEval_zero_eq_sum hq hdet _ l
/-- Static-strategy specialization of `determBackwardEval_zero_eq_sum` for `a₀`. -/
theorem determBackwardEval_static_zero_eq_sum {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : IsProbDist q) {a₀ : ∀ j : Fin N, A j}
    (hdet : IsDeterministicRegime q (DynamicStrategy.static a₀))
    (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (l : ∀ i : Fin (N + 1), L i) :
    determBackwardEval q (DynamicStrategy.static a₀) Ystar 0 l = ∑ z, q z * Ystar z :=
  determBackwardEval_zero_eq_sum hq hdet Ystar l
/-- Static-strategy specialization of `determBackwardEval_zero_eq_expectedConsequence` for `a₀`. -/
theorem determBackwardEval_static_zero_eq_expectedConsequence
    {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hq : IsProbDist q) {a₀ : ∀ j : Fin N, A j}
    (hdet : IsDeterministicRegime q (DynamicStrategy.static a₀))
    (k : L (Fin.last N) → ℝ) (l : ∀ i : Fin (N + 1), L i) :
    determBackwardEval q (DynamicStrategy.static a₀)
        (fun z ↦ k (z (Sum.inl (Fin.last N)))) 0 l = expectedConsequence q k :=
  determBackwardEval_zero_eq_expectedConsequence hq hdet k l
end WithFiniteCoords
end DeterministicBackwardRecursion

/-! ### 4. Robins's Closed-Form `G`-Computation Formula -/
section GComputationFormula
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
  [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
/-- Robins's closed-form `G`-computation formula for a non-randomized dynamic strategy `g`:
the sum over all observation trajectories `l` of the product of observational one-step transition
probabilities evaluated along `g.traj l`, weighted by `k (l (Fin.last N))`. -/
noncomputable def gComputationFormula (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (k : L (Fin.last N) → ℝ) : ℝ :=
  ∑ l : ∀ i : Fin (N + 1), L i,
    (∏ i : Fin (N + 1), obsStepCondProb po i (g.traj l)) * k (l (Fin.last N))
lemma gComputationFormula_def (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (k : L (Fin.last N) → ℝ) :
    gComputationFormula po g k = ∑ l : ∀ i : Fin (N + 1), L i,
      (∏ i : Fin (N + 1), obsStepCondProb po i (g.traj l)) * k (l (Fin.last N)) := rfl
@[simp, grind =] lemma gComputationFormula_apply (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (k : L (Fin.last N) → ℝ) :
    gComputationFormula po g k = ∑ l : ∀ i : Fin (N + 1), L i,
      (∏ i : Fin (N + 1), obsStepCondProb po i (g.traj l)) * k (l (Fin.last N)) := rfl
/-- Stage-`m` explicit rollout identity for `determGRecValue`: for pointwise nonnegative `po`,
`determGRecValue po g k m l` equals the sum over all observation continuations `l'` agreeing with
`l` on indices `< m.1` of the suffix observation-kernel product weighted by `k (l' (Fin.last N))`.
-/
theorem determGRecValue_eq_sum_prod_obsStepCondProb
    {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hpo : ∀ z, 0 ≤ po z)
    (g : DynamicStrategy L A) (k : L (Fin.last N) → ℝ) (m : Fin (N + 1))
    (l : ∀ i : Fin (N + 1), L i) : determGRecValue po g k m l =
      ∑ l' : ∀ i : Fin (N + 1), L i,
        ({l' : ∀ i : Fin (N + 1), L i | ∀ i : Fin (N + 1), i.1 < m.1 → l' i = l i}).indicator
          (fun l' ↦ (∏ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ m.1 ≤ i.1),
            obsStepCondProb po i (g.traj l')) * k (l' (Fin.last N))) l' := by
  classical
  induction m using Fin.reverseInduction generalizing l with
  | last =>
    rw [← determBackwardEval_eq_determGRecValue hpo g k (Fin.last N), determBackwardEval_last]
    dsimp only
    have hfilt_last : Finset.univ.filter (fun i : Fin (N + 1) ↦ (Fin.last N).1 ≤ i.1) =
        {Fin.last N} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_last]; have hi := i.2; omega
    simp_rw [hfilt_last, Finset.prod_singleton]
    have hlhs : (∑ y : L (Fin.last N),
        obsStepCondProb po (Fin.last N) (g.traj (Function.update l (Fin.last N) y)) *
          k (g.traj (Function.update l (Fin.last N) y) (Sum.inl (Fin.last N)))) =
        ∑ y : L (Fin.last N), ∑ l' : ∀ i : Fin (N + 1), L i,
          if Function.update l (Fin.last N) y = l' then
            obsStepCondProb po (Fin.last N) (g.traj l') * k (l' (Fin.last N)) else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_ite_eq, DynamicStrategy.traj_inl]; simp
    rw [hlhs, Finset.sum_comm]; refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [Finset.sum_eq_single (l' (Fin.last N))]
    · have hiff : Function.update l (Fin.last N) (l' (Fin.last N)) = l' ↔
          ∀ i : Fin (N + 1), i.1 < (Fin.last N).1 → l' i = l i :=
        ⟨fun hup ↦ (forall_lt_update_iff l l' (Fin.last N)).mp fun i _ ↦ congrFun hup.symm i,
          fun hpre ↦ funext fun i ↦
            ((forall_lt_update_iff l l' (Fin.last N)).mpr hpre i (by simp [i.2])).symm⟩
      by_cases hpre : ∀ i : Fin (N + 1), i.1 < (Fin.last N).1 → l' i = l i
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (hiff.mpr hpre)).elim, Set.indicator_of_mem hpre]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hpre (hiff.mp h)).elim, Set.indicator_of_notMem hpre]
    · intro y _ hne; refine ite_eq_right_iff.mpr fun hup ↦ (hne ?_).elim
      have hy := congrFun hup (Fin.last N); rwa [Function.update_self] at hy
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  | cast j ih =>
    rw [determGRecValue_castSucc, determGRecStep_apply]
    have hexp : (∑ u : L j.castSucc,
        obsStepCondProb po j.castSucc (g.traj (Function.update l j.castSucc u)) *
          determGRecValue po g k j.succ (Function.update l j.castSucc u)) =
        ∑ u : L j.castSucc, ∑ l' : ∀ i : Fin (N + 1), L i,
          obsStepCondProb po j.castSucc (g.traj (Function.update l j.castSucc u)) *
            ({l' : ∀ i : Fin (N + 1), L i | ∀ i : Fin (N + 1), i.1 < j.succ.1 →
              l' i = Function.update l j.castSucc u i}).indicator
              (fun l' ↦ (∏ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ j.succ.1 ≤ i.1),
                obsStepCondProb po i (g.traj l')) * k (l' (Fin.last N))) l' :=
      Finset.sum_congr rfl fun u _ ↦ by rw [ih (Function.update l j.castSucc u), Finset.mul_sum]
    rw [hexp, Finset.sum_comm]; refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [Finset.sum_eq_single (l' j.castSucc)]
    · have hcond := forall_lt_update_iff l l' j.castSucc
      rw [show j.castSucc.1 + 1 = j.succ.1 by simp] at hcond
      by_cases hpre : ∀ i : Fin (N + 1), i.1 < j.castSucc.1 → l' i = l i
      · have hpre_succ := hcond.mpr hpre
        rw [Set.indicator_of_mem hpre_succ, Set.indicator_of_mem hpre]
        have hobs : obsStepCondProb po j.castSucc
            (g.traj (Function.update l j.castSucc (l' j.castSucc))) =
            obsStepCondProb po j.castSucc (g.traj l') :=
          dependsOn_obsStepCondProb po j.castSucc fun v hv ↦
            (g.traj_eq_on_histAfterAct
              (fun i hi ↦ hpre_succ i (by simpa [Fin.val_succ] using hi)) v
              (histBeforeAct_subset_histAfterAct_succ N j.1
                (by simpa [Fin.val_castSucc] using hv))).symm
        have hfilt : Finset.univ.filter (fun i : Fin (N + 1) ↦ j.castSucc.1 ≤ i.1) =
            insert j.castSucc (Finset.univ.filter (fun i : Fin (N + 1) ↦ j.succ.1 ≤ i.1)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]; omega
        rw [hobs, hfilt, Finset.prod_insert (by simp [Fin.val_castSucc, Fin.val_succ]), mul_assoc]
      · rw [Set.indicator_of_notMem (mt hcond.mp hpre), Set.indicator_of_notMem hpre, mul_zero]
    · intro u _ hne
      have hnot : l' ∉ {l' : ∀ i : Fin (N + 1), L i |
          ∀ i : Fin (N + 1), i.1 < j.succ.1 → l' i = Function.update l j.castSucc u i} :=
        fun h ↦ hne <| by
          have hj := h j.castSucc (by simp [Fin.val_castSucc, Fin.val_succ])
          rwa [Function.update_self, eq_comm] at hj
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
/-- Robins's `G`-computation rollout theorem: for pointwise nonnegative `po`, evaluating
`determGRecValue po g k` at stage `0` yields `gComputationFormula po g k`. -/
theorem determGRecValue_zero_eq_gComputationFormula
    {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hpo : ∀ z, 0 ≤ po z)
    (g : DynamicStrategy L A) (k : L (Fin.last N) → ℝ) (l₀ : ∀ i : Fin (N + 1), L i) :
    determGRecValue po g k 0 l₀ = gComputationFormula po g k := by
  rw [determGRecValue_eq_sum_prod_obsStepCondProb hpo g k 0 l₀, gComputationFormula_apply]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  have hvac : l' ∈ {l' : ∀ i : Fin (N + 1), L i |
      ∀ i : Fin (N + 1), i.1 < (0 : Fin (N + 1)).1 → l' i = l₀ i} := fun _ hi ↦ by simp at hi
  have hfilt : Finset.univ.filter (fun i : Fin (N + 1) ↦ (0 : Fin (N + 1)).1 ≤ i.1) =
      Finset.univ := by ext i; simp
  rw [Set.indicator_of_mem hvac, hfilt]
/-- Stage-`0` `G`-recursion for `g.actionKernel` equals Robins's `gComputationFormula po g k`. -/
theorem gRecValue_actionKernel_zero_eq_gComputationFormula
    {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hpo : ∀ z, 0 ≤ po z)
    (g : DynamicStrategy L A) (k : L (Fin.last N) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    gRecValue po g.actionKernel k 0 x = gComputationFormula po g k := by
  let l₀ : ∀ i : Fin (N + 1), L i := fun i ↦ x (Sum.inl i)
  rw [← determGRecValue_zero_eq_gRecValue_zero hpo g k l₀ x,
    determGRecValue_zero_eq_gComputationFormula hpo g k l₀]
/-- For any probability distribution `q` implementing non-randomized strategy `g`,
`expectedConsequence q k` equals `gComputationFormula q g k`. -/
theorem expectedConsequence_eq_gComputationFormula_of_isDeterministicRegime
    {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hq : IsProbDist q) {g : DynamicStrategy L A}
    (hdet : IsDeterministicRegime q g) (k : L (Fin.last N) → ℝ) :
    expectedConsequence q k = gComputationFormula q g k := by
  let x₀ := hq.nonempty.some
  let l₀ : ∀ i : Fin (N + 1), L i := fun i ↦ x₀ (Sum.inl i)
  exact (determBackwardEval_zero_eq_expectedConsequence hq hdet k l₀).symm.trans
    ((congrFun (determBackwardEval_eq_determGRecValue hq.nonneg g k 0) l₀).trans
      (determGRecValue_zero_eq_gComputationFormula hq.nonneg g k l₀))
/-- Static-strategy specialization of `determGRecValue_zero_eq_gComputationFormula`. -/
theorem determGRecValue_static_zero_eq_gComputationFormula
    {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hpo : ∀ z, 0 ≤ po z)
    (a₀ : ∀ j : Fin N, A j) (k : L (Fin.last N) → ℝ) (l₀ : ∀ i : Fin (N + 1), L i) :
    determGRecValue po (DynamicStrategy.static a₀) k 0 l₀ =
      gComputationFormula po (DynamicStrategy.static a₀) k :=
  determGRecValue_zero_eq_gComputationFormula hpo (DynamicStrategy.static a₀) k l₀
end GComputationFormula

end Papers.arxiv_1010_3425
