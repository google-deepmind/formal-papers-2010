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

import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Data.List.CommonPrefix
import TauCeti.GroupTheory.FreeGroup.CSA
import TauCeti.GroupTheory.FreeGroup.Conjugacy.Basic
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.GroupTheory.FreeGroup.TwoGenerator

/-!
# Non-Commuting Generator Word Bounds for Delayed-Generation Sets in Free Groups

This module establishes the reduced-word length lower bound `not_word_prod_eq_of_not_commute`
for `delayedGenSet g x M` when no free generator commutes with `x`, via cyclic reduction,
alternating-run cancellation (`collapseStep`), and small-cancellation / ping-pong growth along
cyclically reduced powers (`pingPong_blocks_norm_gt`).

## Main declarations

- `Papers.«arxiv-1005.5569».not_word_prod_eq_of_not_commute`: word-length separation bound when
  no free generator `FreeGroup.of a₀` commutes with `x`.

## Source correspondence

- Example 24 (`main.tex`, lines 1028–1047): supporting non-commuting case for
  `Papers.«arxiv-1005.5569».OptimalFreeGroup`.
-/

public section

namespace Papers.arxiv_1005_5569

open Group Metric

/-! ### Case 2: No Free Generator Commutes with `x` -/

section NonCommutingCase

private def evalAltWord0 (sgn : Bool) : List ℤ → FreeGroup (Fin 2)
  | [] => FreeGroup.of (0 : Fin 2) ^ sgnVal sgn
  | d :: ds => FreeGroup.of (0 : Fin 2) ^ sgnVal sgn *
      FreeGroup.of (1 : Fin 2) ^ d * evalAltWord0 (!sgn) ds

private def evalAltWord {α : Type*} (b c : FreeGroup α) (sgn : Bool) : List ℤ → FreeGroup α
  | [] => b ^ sgnVal sgn
  | d :: ds => b ^ sgnVal sgn * c ^ d * evalAltWord b c (!sgn) ds

private lemma lift_evalAltWord0 {α : Type*} (b c : FreeGroup α) (sgn : Bool) (ds : List ℤ) :
    FreeGroup.lift ![b, c] (evalAltWord0 sgn ds) = evalAltWord b c sgn ds := by
  induction ds generalizing sgn with
  | nil => simp [evalAltWord0, evalAltWord, FreeGroup.lift_apply_of]
  | cons d ds ih =>
    simp [evalAltWord0, evalAltWord, FreeGroup.lift_apply_of, ih (!sgn)]

private lemma norm_evalAltWord_le {α : Type*} [DecidableEq α] (b c : FreeGroup α)
    (sgn : Bool) (ds : List ℤ) :
    FreeGroup.norm (evalAltWord b c sgn ds) ≤
      (ds.length + 1) * FreeGroup.norm b + (ds.map Int.natAbs).sum * FreeGroup.norm c := by
  induction ds generalizing sgn with
  | nil =>
    simp only [evalAltWord, List.length_nil, zero_add, one_mul, List.map_nil, List.sum_nil,
      zero_mul, add_zero]
    rcases sgnVal_eq_one_or_neg_one sgn with h | h <;> rw [h] <;> simp
  | cons d ds ih =>
    simp only [evalAltWord, List.length_cons, List.map_cons, List.sum_cons]
    have h1 := FreeGroup.norm_mul_le (b ^ sgnVal sgn * c ^ d) (evalAltWord b c (!sgn) ds)
    have h2 := FreeGroup.norm_mul_le (b ^ sgnVal sgn) (c ^ d)
    have hb : FreeGroup.norm (b ^ sgnVal sgn) = FreeGroup.norm b := by
      rcases sgnVal_eq_one_or_neg_one sgn with h | h <;> rw [h] <;> simp
    have hd := norm_zpow_le c d
    have ih' := ih (!sgn)
    have hmul : (ds.length + 1 + 1) * FreeGroup.norm b =
        (ds.length + 1) * FreeGroup.norm b + FreeGroup.norm b := by ring
    have hmul2 : (d.natAbs + (ds.map Int.natAbs).sum) * FreeGroup.norm c =
        d.natAbs * FreeGroup.norm c + (ds.map Int.natAbs).sum * FreeGroup.norm c := by ring
    omega

private lemma not_commute_evalAltWord_of_forall_ne_zpow {α : Type*} {b c : FreeGroup α}
    (hbc : ¬ Commute b c) {sgn : Bool} {ds : List ℤ}
    (hne : ∀ q : ℤ, evalAltWord0 sgn ds ≠ FreeGroup.of (1 : Fin 2) ^ q) :
    ¬ Commute (evalAltWord b c sgn ds) c := by
  intro hcomm
  have hinj : Function.Injective (FreeGroup.lift ![b, c]) :=
    IsFreeGroup.injective_lift_of_not_commute hbc
  have hcomm0 : Commute (evalAltWord0 sgn ds) (FreeGroup.of (1 : Fin 2)) := by
    apply hinj
    simp only [map_mul, lift_evalAltWord0, FreeGroup.lift_apply_of]
    exact hcomm
  obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.mp (FreeGroup.mem_zpowers_of_of_commute hcomm0)
  exact hne q hq.symm

private lemma eq_zpow_evalAltWord0_props {sgn : Bool} {ds : List ℤ} {q : ℤ}
    (hq : evalAltWord0 sgn ds = FreeGroup.of (1 : Fin 2) ^ q) :
    ¬ Even ds.length ∧ q = ds.sum := by
  let degX : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift ![Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (0 : ℤ)]
  let degC : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift ![Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (1 : ℤ)]
  have hdegX : ∀ (s : Bool) (l : List ℤ),
      degX (evalAltWord0 s l) = Multiplicative.ofAdd (if Even l.length then sgnVal s else 0) := by
    intro s l
    induction l generalizing s with
    | nil =>
      simp only [evalAltWord0, degX, map_zpow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        ← ofAdd_zsmul, smul_eq_mul, mul_one, List.length_nil, Even.zero, ↓reduceIte]
    | cons d l ih =>
      simp only [evalAltWord0, degX, map_mul, map_zpow, FreeGroup.lift_apply_of,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ih (!s), ← ofAdd_zsmul,
        ← ofAdd_add, smul_eq_mul, mul_one, mul_zero, add_zero, List.length_cons]
      congr 1
      by_cases hev : Even l.length
      · have hnot : ¬ Even (l.length + 1) := Nat.even_add_one.not.mpr (not_not.mpr hev)
        simp [hev, hnot, sgnVal_not]
      · have hev' : Even (l.length + 1) := Nat.even_add_one.mpr hev
        simp [hev, hev']
  have hdegC : ∀ (s : Bool) (l : List ℤ),
      degC (evalAltWord0 s l) = Multiplicative.ofAdd l.sum := by
    intro s l
    induction l generalizing s with
    | nil =>
      simp only [evalAltWord0, degC, map_zpow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        ← ofAdd_zsmul, smul_eq_mul, mul_zero, List.sum_nil]
    | cons d l ih =>
      simp only [evalAltWord0, degC, map_mul, map_zpow, FreeGroup.lift_apply_of,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ih (!s), ← ofAdd_zsmul,
        ← ofAdd_add, smul_eq_mul, mul_zero, mul_one, zero_add, List.sum_cons]
  have hx := congrArg degX hq
  rw [hdegX] at hx
  simp only [degX, map_zpow, FreeGroup.lift_apply_of, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← ofAdd_zsmul, smul_eq_mul, mul_zero] at hx
  have hx_val : (if Even ds.length then sgnVal sgn else 0) = 0 := Multiplicative.ofAdd.injective hx
  have hnot_even : ¬ Even ds.length := by
    intro hev
    split_ifs at hx_val
    rcases sgnVal_eq_one_or_neg_one sgn with h | h <;> rw [h] at hx_val <;> omega
  have hc := congrArg degC hq
  rw [hdegC] at hc
  simp only [degC, map_zpow, FreeGroup.lift_apply_of, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ← ofAdd_zsmul, smul_eq_mul, mul_one] at hc
  exact ⟨hnot_even, (Multiplicative.ofAdd.injective hc).symm⟩

private def ncEvalStep {α : Type*} (b : α → FreeGroup α) (c : FreeGroup α) (M : α → ℕ)
    (t : α × Bool × ℤ) : FreeGroup α :=
  (c ^ (sgnVal t.2.1 * (M t.1 : ℤ)) * b t.1 ^ sgnVal t.2.1 *
    c ^ (sgnVal t.2.1 * (M t.1 : ℤ))) * c ^ t.2.2

private def ncEvalSteps {α : Type*} (b : α → FreeGroup α) (c : FreeGroup α) (M : α → ℕ)
    (l : List (α × Bool × ℤ)) : FreeGroup α :=
  (l.map (ncEvalStep b c M)).prod

private def ncSumAbs {α : Type*} (l : List (α × Bool × ℤ)) : ℕ :=
  (l.map fun t ↦ t.2.2.natAbs).sum

private def takeAltRun {α : Type*} [DecidableEq α] (a : α) (sgn : Bool) (d : ℤ) :
    List (α × Bool × ℤ) → List ℤ × ℤ × Bool × List (α × Bool × ℤ)
  | [] => ([], d, sgn, [])
  | (a', sgn', d') :: rest =>
    if a' = a ∧ sgn' = !sgn then
      let res := takeAltRun a sgn' d' rest
      (d :: res.1, res.2.1, res.2.2.1, res.2.2.2)
    else
      ([], d, sgn, (a', sgn', d') :: rest)

private def replaceRunTail {α : Type*} [DecidableEq α] (a : α) (sgn : Bool) (d : ℤ)
    (rest : List (α × Bool × ℤ)) (d_new : ℤ) (rem_new : List (α × Bool × ℤ)) :
    List (α × Bool × ℤ) :=
  match rest with
  | [] => (a, sgn, d_new) :: rem_new
  | (a', sgn', d') :: rest' =>
    if a' = a ∧ sgn' = !sgn then
      (a, sgn, d) :: replaceRunTail a sgn' d' rest' d_new rem_new
    else
      (a, sgn, d_new) :: rem_new

private lemma takeAltRun_props {α : Type*} [DecidableEq α] (b : α → FreeGroup α)
    (c : FreeGroup α) (M : α → ℕ) (a : α) (sgn : Bool) (d : ℤ)
    (rest : List (α × Bool × ℤ)) :
    let res := takeAltRun a sgn d rest
    ncEvalSteps b c M ((a, sgn, d) :: rest) =
      (c ^ (sgnVal sgn * (M a : ℤ)) * evalAltWord (b a) c sgn res.1 *
        c ^ (sgnVal res.2.2.1 * (M a : ℤ))) * c ^ res.2.1 * ncEvalSteps b c M res.2.2.2 ∧
    res.1.length + 1 + res.2.2.2.length = 1 + rest.length ∧
    (res.1.map Int.natAbs).sum + res.2.1.natAbs + ncSumAbs res.2.2.2 =
      d.natAbs + ncSumAbs rest ∧
    (res.2.2.1 = if Even res.1.length then sgn else !sgn) ∧
    (∀ head ∈ res.2.2.2.head?, ¬ (head.1 = a ∧ head.2.1 = !res.2.2.1)) := by
  induction rest generalizing sgn d with
  | nil =>
    refine ⟨?_, by simp [takeAltRun], by simp [takeAltRun, ncSumAbs],
      by simp [takeAltRun], by simp [takeAltRun]⟩
    simp [takeAltRun, ncEvalSteps, ncEvalStep, evalAltWord, mul_assoc]
  | cons t rest ih =>
    rcases t with ⟨a', sgn', d'⟩
    rw [takeAltRun]
    split_ifs with hcond
    · rcases hcond with ⟨ha_eq, rfl⟩
      subst a'
      obtain ⟨heval, hlen, hsum, hpar, hhead⟩ := ih (!sgn) d'
      refine ⟨?_, by simp; omega, ?_, ?_, hhead⟩
      · simp only [ncEvalSteps, List.map_cons, List.prod_cons] at heval ⊢
        rw [heval]
        simp only [ncEvalStep, evalAltWord, sgnVal_not]
        have hcancel : c ^ (sgnVal sgn * (M a : ℤ)) * c ^ d * c ^ (-sgnVal sgn * (M a : ℤ)) =
            c ^ d := by
          rw [← zpow_add, ← zpow_add]
          congr 1; ring
        have hcancel' (X : FreeGroup α) :
            c ^ (sgnVal sgn * (M a : ℤ)) * (c ^ d * (c ^ (-sgnVal sgn * (M a : ℤ)) * X)) =
              c ^ d * X := by
          rw [← mul_assoc, ← mul_assoc, hcancel]
        simp only [mul_assoc]
        rw [hcancel']
      · simp only [List.map_cons, List.sum_cons, ncSumAbs] at hsum ⊢
        omega
      · simp only [List.length_cons]
        rw [hpar]
        by_cases hev : Even (takeAltRun a (!sgn) d' rest).1.length
        · have hnot : ¬ Even ((takeAltRun a (!sgn) d' rest).1.length + 1) :=
            Nat.even_add_one.not.mpr (not_not.mpr hev)
          simp [hev, hnot]
        · have hev' : Even ((takeAltRun a (!sgn) d' rest).1.length + 1) :=
            Nat.even_add_one.mpr hev
          simp [hev, hev']
    · refine ⟨?_, by simp, by simp, by simp, ?_⟩
      · simp [ncEvalSteps, ncEvalStep, evalAltWord, mul_assoc]
      · intro head hh
        simp only [Option.mem_def] at hh
        injection hh with hh
        subst head
        exact hcond

private lemma replaceRunTail_props {α : Type*} [DecidableEq α] (b : α → FreeGroup α)
    (c : FreeGroup α) (M : α → ℕ) (a : α) (sgn : Bool) (d : ℤ)
    (rest : List (α × Bool × ℤ)) (d_new : ℤ) (rem_new : List (α × Bool × ℤ)) :
    let res := takeAltRun a sgn d rest
    let rep := replaceRunTail a sgn d rest d_new rem_new
    ncEvalSteps b c M rep =
      (c ^ (sgnVal sgn * (M a : ℤ)) * evalAltWord (b a) c sgn res.1 *
        c ^ (sgnVal res.2.2.1 * (M a : ℤ))) * c ^ d_new * ncEvalSteps b c M rem_new ∧
    rep.length = res.1.length + 1 + rem_new.length ∧
    ncSumAbs rep = (res.1.map Int.natAbs).sum + d_new.natAbs + ncSumAbs rem_new := by
  induction rest generalizing sgn d with
  | nil =>
    refine ⟨?_, by simp [takeAltRun, replaceRunTail]; omega,
      by simp [takeAltRun, replaceRunTail, ncSumAbs]⟩
    simp [takeAltRun, replaceRunTail, ncEvalSteps, ncEvalStep, evalAltWord, mul_assoc]
  | cons t rest ih =>
    rcases t with ⟨a', sgn', d'⟩
    rw [takeAltRun, replaceRunTail]
    split_ifs with hcond
    · rcases hcond with ⟨ha_eq, rfl⟩
      subst a'
      obtain ⟨heval, hlen, hsum⟩ := ih (!sgn) d'
      refine ⟨?_, by simp [hlen]; omega, ?_⟩
      · simp only [ncEvalSteps, List.map_cons, List.prod_cons] at heval ⊢
        rw [heval]
        simp only [ncEvalStep, evalAltWord, sgnVal_not]
        have hcancel : c ^ (sgnVal sgn * (M a : ℤ)) * c ^ d * c ^ (-sgnVal sgn * (M a : ℤ)) =
            c ^ d := by
          rw [← zpow_add, ← zpow_add]
          congr 1; ring
        have hcancel' (X : FreeGroup α) :
            c ^ (sgnVal sgn * (M a : ℤ)) * (c ^ d * (c ^ (-sgnVal sgn * (M a : ℤ)) * X)) =
              c ^ d * X := by
          rw [← mul_assoc, ← mul_assoc, hcancel]
        simp only [mul_assoc]
        rw [hcancel']
      · simp only [List.map_cons, List.sum_cons, ncSumAbs] at hsum ⊢
        omega
    · refine ⟨?_, by simp; omega, by simp [ncSumAbs]⟩
      simp [ncEvalSteps, ncEvalStep, evalAltWord, mul_assoc]

private noncomputable def collapseStep {α : Type*} [DecidableEq α] (d₀ : ℤ) :
    List (α × Bool × ℤ) → Option (ℤ × List (α × Bool × ℤ))
  | [] => none
  | (a, sgn, d) :: rest =>
    let res := takeAltRun a sgn d rest
    @dite _ (∃ q : ℤ, evalAltWord0 sgn res.1 = FreeGroup.of (1 : Fin 2) ^ q)
      (Classical.propDecidable _)
      (fun hq ↦ some (d₀ + Classical.choose hq + res.2.1, res.2.2.2))
      (fun _ ↦
        match collapseStep res.2.1 res.2.2.2 with
        | none => none
        | some (d_new, rem_new) => some (d₀, replaceRunTail a sgn d rest d_new rem_new))
termination_by l => l.length
decreasing_by
  have hlen := (takeAltRun_props (fun _ ↦ (1 : FreeGroup α)) 1 (fun _ ↦ 0) a sgn d rest).2.1
  simp only [List.length_cons]
  omega

private lemma collapseStep_some {α : Type*} [DecidableEq α] (b : α → FreeGroup α)
    (c : FreeGroup α) (M : α → ℕ) (d₀ : ℤ) (steps : List (α × Bool × ℤ))
    {d'₀ : ℤ} {steps' : List (α × Bool × ℤ)}
    (h : collapseStep d₀ steps = some (d'₀, steps')) :
    c ^ d'₀ * ncEvalSteps b c M steps' = c ^ d₀ * ncEvalSteps b c M steps ∧
    steps'.length < steps.length ∧
    steps'.length + d'₀.natAbs + ncSumAbs steps' ≤
      steps.length + d₀.natAbs + ncSumAbs steps := by
  induction hn : steps.length using Nat.strong_induction_on generalizing d₀ steps d'₀ steps' with
  | ind n ih =>
    cases steps with
    | nil =>
      rw [collapseStep] at h
      simp at h
    | cons t rest =>
      rcases t with ⟨a, sgn, d⟩
      rw [collapseStep] at h
      split_ifs at h with hq
      · set q := Classical.choose hq
        obtain ⟨rfl, rfl⟩ :
            d₀ + q + (takeAltRun a sgn d rest).2.1 = d'₀ ∧
              (takeAltRun a sgn d rest).2.2.2 = steps' := by
          simpa using h
        have hq_eq :
            evalAltWord0 sgn (takeAltRun a sgn d rest).1 = FreeGroup.of (1 : Fin 2) ^ q :=
          Classical.choose_spec hq
        obtain ⟨hnot_ev, hq_sum⟩ := eq_zpow_evalAltWord0_props hq_eq
        obtain ⟨heval, hlen, hsum, hpar, _⟩ := takeAltRun_props b c M a sgn d rest
        have hsgn_last : (takeAltRun a sgn d rest).2.2.1 = !sgn := by
          rw [hpar, ite_eq_right_iff]; intro hnot; exact absurd hnot hnot_ev
        have hW_eq : evalAltWord (b a) c sgn (takeAltRun a sgn d rest).1 = c ^ q := by
          rw [← lift_evalAltWord0, hq_eq, map_zpow, FreeGroup.lift_apply_of]
          simp
        refine ⟨?_, by simp at hn; omega, ?_⟩
        · rw [heval, hW_eq, hsgn_last, sgnVal_not]
          have hcancel : c ^ (sgnVal sgn * (M a : ℤ)) * c ^ q * c ^ (-sgnVal sgn * (M a : ℤ)) =
              c ^ q := by
            rw [← zpow_add, ← zpow_add]
            congr 1; ring
          rw [hcancel, ← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add]
        · have hq_abs : q.natAbs ≤ ((takeAltRun a sgn d rest).1.map Int.natAbs).sum := by
            rw [hq_sum]; exact natAbs_list_sum_le _
          have hd_abs : (d₀ + q + (takeAltRun a sgn d rest).2.1).natAbs ≤
              d₀.natAbs + q.natAbs + (takeAltRun a sgn d rest).2.1.natAbs := by
            have t1 := Int.natAbs_add_le (d₀ + q) (takeAltRun a sgn d rest).2.1
            have t2 := Int.natAbs_add_le d₀ q
            omega
          simp only [List.length_cons, List.map_cons, List.sum_cons, ncSumAbs] at hn hlen hsum ⊢
          omega
      · cases hrec : collapseStep (takeAltRun a sgn d rest).2.1 (takeAltRun a sgn d rest).2.2.2 with
        | none => rw [hrec] at h; simp at h
        | some res =>
          rw [hrec] at h
          rcases res with ⟨d_new, rem_new⟩
          dsimp only at h
          obtain ⟨rfl, rfl⟩ :
              d₀ = d'₀ ∧ replaceRunTail a sgn d rest d_new rem_new = steps' := by
            simpa using h
          obtain ⟨heval_t, hlen_t, hsum_t, _, _⟩ := takeAltRun_props b c M a sgn d rest
          obtain ⟨heval_r, hlen_r, hsum_r⟩ :=
            replaceRunTail_props b c M a sgn d rest d_new rem_new
          obtain ⟨heval_rec, hlen_rec, hsum_rec⟩ :=
            ih (takeAltRun a sgn d rest).2.2.2.length (by simp at hn; omega)
              (takeAltRun a sgn d rest).2.1 (takeAltRun a sgn d rest).2.2.2 hrec rfl
          simp only [List.length_cons] at hn
          refine ⟨?_, ?_, ?_⟩
          · rw [heval_r, heval_t]
            simp only [mul_assoc]
            rw [heval_rec]
          · omega
          · simp only [List.map_cons, List.sum_cons, ncSumAbs] at hsum_t hsum_r hsum_rec ⊢
            omega

private def ncNoCollapse {α : Type*} [DecidableEq α] : List (α × Bool × ℤ) → Prop
  | [] => True
  | (a, sgn, d) :: rest =>
    let res := takeAltRun a sgn d rest
    (∀ q : ℤ, evalAltWord0 sgn res.1 ≠ FreeGroup.of (1 : Fin 2) ^ q) ∧ ncNoCollapse res.2.2.2
termination_by l => l.length
decreasing_by
  have hlen := (takeAltRun_props (fun _ ↦ (1 : FreeGroup α)) 1 (fun _ ↦ 0) a sgn d rest).2.1
  simp only [List.length_cons]
  omega

private lemma collapseStep_none {α : Type*} [DecidableEq α] (d₀ : ℤ)
    (steps : List (α × Bool × ℤ)) (h : collapseStep d₀ steps = none) :
    ncNoCollapse steps := by
  induction hn : steps.length using Nat.strong_induction_on generalizing d₀ steps with
  | ind n ih =>
    cases steps with
    | nil =>
      rw [ncNoCollapse]; trivial
    | cons t rest =>
      rcases t with ⟨a, sgn, d⟩
      rw [collapseStep] at h
      split_ifs at h with hq
      · cases hrec : collapseStep (takeAltRun a sgn d rest).2.1 (takeAltRun a sgn d rest).2.2.2 with
        | none =>
          rw [ncNoCollapse]
          refine ⟨by push Not at hq; exact hq,
            ih (takeAltRun a sgn d rest).2.2.2.length ?_ _ _ hrec rfl⟩
          have hlen :=
            (takeAltRun_props (fun _ ↦ (1 : FreeGroup α)) 1 (fun _ ↦ 0) a sgn d rest).2.1
          simp only [List.length_cons] at hn
          omega
        | some _ => rw [hrec] at h; simp at h

private def buildBlocks {α : Type*} [DecidableEq α] (b : α → FreeGroup α) (c : FreeGroup α) :
    List (α × Bool × ℤ) → List (α × ℤ × FreeGroup α × ℤ × ℤ)
  | [] => []
  | (a, sgn, d) :: rest =>
    let res := takeAltRun a sgn d rest
    (a, sgnVal sgn, evalAltWord (b a) c sgn res.1, sgnVal res.2.2.1, res.2.1) ::
      buildBlocks b c res.2.2.2
termination_by l => l.length
decreasing_by
  have hlen := (takeAltRun_props (fun _ ↦ (1 : FreeGroup α)) 1 (fun _ ↦ 0) a sgn d rest).2.1
  simp only [List.length_cons]
  omega

private def ncEvalBlocks {α : Type*} (c : FreeGroup α) (M : α → ℕ)
    (blocks : List (α × ℤ × FreeGroup α × ℤ × ℤ)) : FreeGroup α :=
  (blocks.map fun bl ↦
    (c ^ (bl.2.1 * (M bl.1 : ℤ)) * bl.2.2.1 * c ^ (bl.2.2.2.1 * (M bl.1 : ℤ))) *
      c ^ bl.2.2.2.2).prod

private def ncBlocksAdjOk {α : Type*} : List (α × ℤ × FreeGroup α × ℤ × ℤ) → Prop
  | [] => True
  | [_] => True
  | bl₁ :: bl₂ :: rest =>
    ¬ (bl₂.1 = bl₁.1 ∧ bl₂.2.1 = -bl₁.2.2.2.1) ∧ ncBlocksAdjOk (bl₂ :: rest)

private lemma buildBlocks_props {α : Type*} [DecidableEq α] {b : α → FreeGroup α}
    {c : FreeGroup α} (hbc : ∀ a : α, ¬ Commute (b a) c)
    (M : α → ℕ) (B₀ : ℕ)
    (steps : List (α × Bool × ℤ)) (hno : ncNoCollapse steps)
    (hbound : ∀ (a : α) (sgn : Bool) (ds : List ℤ),
      ds.length + 1 + (ds.map Int.natAbs).sum ≤ steps.length + ncSumAbs steps →
      FreeGroup.norm (evalAltWord (b a) c sgn ds) ≤ B₀) :
    let blocks := buildBlocks b c steps
    ncEvalBlocks c M blocks = ncEvalSteps b c M steps ∧
    blocks.length + (blocks.map fun bl ↦ bl.2.2.2.2.natAbs).sum ≤
      steps.length + ncSumAbs steps ∧
    (∀ bl ∈ blocks,
      (bl.2.1 = 1 ∨ bl.2.1 = -1) ∧
      (bl.2.2.2.1 = 1 ∨ bl.2.2.2.1 = -1) ∧
      ¬ Commute bl.2.2.1 c ∧
      FreeGroup.norm bl.2.2.1 ≤ B₀) ∧
    ncBlocksAdjOk blocks := by
  induction hn : steps.length using Nat.strong_induction_on generalizing steps with
  | ind n ih =>
    cases steps with
    | nil =>
      rw [buildBlocks]
      exact ⟨by simp [ncEvalBlocks, ncEvalSteps], by simp [ncSumAbs], by simp, trivial⟩
    | cons t rest =>
      rcases t with ⟨a, sgn, d⟩
      rw [ncNoCollapse] at hno
      obtain ⟨hne_q, hno_rem⟩ := hno
      rw [buildBlocks]
      obtain ⟨heval_t, hlen_t, hsum_t, _, hhead_t⟩ := takeAltRun_props b c M a sgn d rest
      have hrem_lt : (takeAltRun a sgn d rest).2.2.2.length < n := by
        simp only [List.length_cons] at hn; omega
      have hrem_le : (takeAltRun a sgn d rest).2.2.2.length +
          ncSumAbs (takeAltRun a sgn d rest).2.2.2 ≤
          ((a, sgn, d) :: rest).length + ncSumAbs ((a, sgn, d) :: rest) := by
        simp only [List.length_cons, List.map_cons, List.sum_cons, ncSumAbs]
          at hlen_t hsum_t ⊢
        omega
      obtain ⟨heval_ih, hlen_ih, hbl_ih, hadj_ih⟩ :=
        ih (takeAltRun a sgn d rest).2.2.2.length hrem_lt (takeAltRun a sgn d rest).2.2.2
          hno_rem (fun a' sgn' ds hds ↦ hbound a' sgn' ds (hds.trans hrem_le)) rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [ncEvalBlocks, List.map_cons, List.prod_cons] at heval_ih ⊢
        rw [heval_ih, heval_t]
      · simp only [List.length_cons, List.map_cons, List.sum_cons, ncSumAbs]
          at hlen_t hsum_t hlen_ih ⊢
        omega
      · intro bl hbl
        rcases List.mem_cons.mp hbl with rfl | hbl'
        · refine ⟨sgnVal_eq_one_or_neg_one sgn,
            sgnVal_eq_one_or_neg_one (takeAltRun a sgn d rest).2.2.1,
            not_commute_evalAltWord_of_forall_ne_zpow (hbc a) hne_q,
            hbound a sgn _ ?_⟩
          simp only [List.length_cons, List.map_cons, List.sum_cons, ncSumAbs]
            at hlen_t hsum_t ⊢
          omega
        · exact hbl_ih bl hbl'
      · cases hrem : (takeAltRun a sgn d rest).2.2.2 with
        | nil =>
          rw [buildBlocks]; trivial
        | cons t' rest' =>
          rcases t' with ⟨a', sgn', d'⟩
          rw [hrem] at hadj_ih
          rw [buildBlocks.eq_def] at hadj_ih ⊢
          dsimp only at hadj_ih ⊢
          rw [ncBlocksAdjOk]
          refine ⟨?_, hadj_ih⟩
          rintro ⟨ha_eq, hsgn_eq⟩
          dsimp only at ha_eq hsgn_eq
          rcases ha_eq.symm with rfl
          have hh := hhead_t (a, sgn', d') (by simp [hrem])
          apply hh
          refine ⟨rfl, ?_⟩
          cases sgn' <;> cases hs : (takeAltRun a sgn d rest).2.2.1 <;>
            simp [hs] at hsgn_eq ⊢

private lemma word_to_ncEvalSteps {α : Type*} (u c : FreeGroup α) (M : α → ℕ)
    {g x : FreeGroup α} (hg : g = 1 ∨ g = x) (hx : u⁻¹ * x * u = c)
    (w : List (FreeGroup α)) (hw : ∀ s ∈ w, s ∈ symmUnit (delayedGenSet g x M)) :
    ∃ (d₀ : ℤ) (steps : List (α × Bool × ℤ)),
      u⁻¹ * w.prod * u = c ^ d₀ * ncEvalSteps (fun a ↦ u⁻¹ * FreeGroup.of a * u) c M steps ∧
      steps.length + d₀.natAbs + ncSumAbs steps ≤ w.length := by
  induction w with
  | nil =>
    exact ⟨0, [], by simp [ncEvalSteps], by simp [ncSumAbs]⟩
  | cons s w ih =>
    obtain ⟨d₂, steps₂, hprod₂, hbud₂⟩ := ih (fun y hy ↦ hw y (List.mem_cons_of_mem s hy))
    have hconj_s : ∃ (d₁ : ℤ) (steps₁ : List (α × Bool × ℤ)),
        u⁻¹ * s * u = c ^ d₁ * ncEvalSteps (fun a ↦ u⁻¹ * FreeGroup.of a * u) c M steps₁ ∧
        steps₁.length + d₁.natAbs + ncSumAbs steps₁ ≤ 1 := by
      rcases mem_symmUnit_iff.mp (hw s List.mem_cons_self) with hs | hinv | rfl
      · rw [mem_delayedGenSet_iff] at hs
        rcases hs with rfl | rfl | ⟨a, rfl⟩
        · rcases hg with rfl | rfl
          · exact ⟨0, [], by simp [ncEvalSteps], by simp [ncSumAbs]⟩
          · exact ⟨1, [], by simp [ncEvalSteps, hx], by simp [ncSumAbs]⟩
        · exact ⟨1, [], by simp [ncEvalSteps, hx], by simp [ncSumAbs]⟩
        · refine ⟨0, [(a, true, 0)], ?_, by simp [ncSumAbs]⟩
          have hx_pow : u⁻¹ * x ^ (M a : ℤ) * u = c ^ (M a : ℤ) := by
            have hux_inv : x = u * c * u⁻¹ := by rw [← hx]; group
            rw [hux_inv, conj_zpow]
            group
          simp only [zpow_zero, one_mul, ncEvalSteps, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one, ncEvalStep, sgnVal_true, one_mul, zpow_one]
          calc u⁻¹ * (x ^ (M a : ℤ) * FreeGroup.of a * x ^ (M a : ℤ)) * u
              = (u⁻¹ * x ^ (M a : ℤ) * u) * (u⁻¹ * FreeGroup.of a * u) *
                (u⁻¹ * x ^ (M a : ℤ) * u) := by group
            _ = _ := by rw [hx_pow]
      · rw [mem_delayedGenSet_iff] at hinv
        have hs_eq : s = s⁻¹⁻¹ := (inv_inv s).symm
        rw [hs_eq]
        rcases hinv with h1 | h1 | ⟨a, h1⟩
        · rw [h1]
          rcases hg with rfl | rfl
          · exact ⟨0, [], by simp [ncEvalSteps], by simp [ncSumAbs]⟩
          · refine ⟨-1, [], ?_, by simp [ncSumAbs]⟩
            simp only [ncEvalSteps, List.map_nil, List.prod_nil, mul_one,
              zpow_neg, zpow_one, ← hx]
            group
        · rw [h1]
          refine ⟨-1, [], ?_, by simp [ncSumAbs]⟩
          simp only [ncEvalSteps, List.map_nil, List.prod_nil, mul_one,
            zpow_neg, zpow_one, ← hx]
          group
        · rw [← h1]
          refine ⟨0, [(a, false, 0)], ?_, by simp [ncSumAbs]⟩
          have hx_pow : u⁻¹ * (x ^ (M a : ℤ))⁻¹ * u = c ^ (-(M a : ℤ)) := by
            have hux_inv : x = u * c * u⁻¹ := by rw [← hx]; group
            rw [hux_inv, conj_zpow, zpow_neg]
            group
          simp only [zpow_zero, one_mul, ncEvalSteps, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one, ncEvalStep, sgnVal_false, neg_mul, one_mul]
          calc u⁻¹ * (x ^ (M a : ℤ) * FreeGroup.of a * x ^ (M a : ℤ))⁻¹ * u
              = (u⁻¹ * (x ^ (M a : ℤ))⁻¹ * u) * (u⁻¹ * (FreeGroup.of a)⁻¹ * u) *
                (u⁻¹ * (x ^ (M a : ℤ))⁻¹ * u) := by
                simp only [mul_inv_rev, mul_assoc]
                group
            _ = c ^ (-(M a : ℤ)) * (u⁻¹ * FreeGroup.of a * u)⁻¹ * c ^ (-(M a : ℤ)) := by
                rw [hx_pow]
                congr 1; congr 1
                group
            _ = _ := by rw [zpow_neg_one]
      · exact ⟨0, [], by simp [ncEvalSteps], by simp [ncSumAbs]⟩
    obtain ⟨d₁, steps₁, hprod₁, hbud₁⟩ := hconj_s
    cases steps₁ with
    | nil =>
      simp only [ncEvalSteps, List.map_nil, List.prod_nil, mul_one] at hprod₁
      refine ⟨d₁ + d₂, steps₂, ?_, ?_⟩
      · calc u⁻¹ * (s * w.prod) * u
            = (u⁻¹ * s * u) * (u⁻¹ * w.prod * u) := by group
          _ = c ^ d₁ * (c ^ d₂ * ncEvalSteps _ c M steps₂) := by rw [hprod₁, hprod₂]
          _ = c ^ (d₁ + d₂) * ncEvalSteps _ c M steps₂ := by rw [← mul_assoc, ← zpow_add]
      · have hd := Int.natAbs_add_le d₁ d₂
        simp only [List.length_nil, zero_add] at hbud₁
        simp only [List.length_cons]
        omega
    | cons t₁ rest₁ =>
      have hrest : rest₁ = [] := by
        simp only [List.length_cons] at hbud₁
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hd1_zero : d₁ = 0 := by
        simp only [List.length_cons] at hbud₁
        exact Int.natAbs_eq_zero.mp (by omega)
      subst hrest hd1_zero
      rcases t₁ with ⟨a₁, sgn₁, e₁⟩
      refine ⟨0, (a₁, sgn₁, e₁ + d₂) :: steps₂, ?_, ?_⟩
      · simp only [zpow_zero, one_mul, ncEvalSteps, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, ncEvalStep] at hprod₁ ⊢
        calc u⁻¹ * (s * w.prod) * u
            = (u⁻¹ * s * u) * (u⁻¹ * w.prod * u) := by group
          _ = ((c ^ (sgnVal sgn₁ * (M a₁ : ℤ)) * (u⁻¹ * FreeGroup.of a₁ * u) ^ sgnVal sgn₁ *
              c ^ (sgnVal sgn₁ * (M a₁ : ℤ))) * c ^ e₁) *
              (c ^ d₂ * ncEvalSteps _ c M steps₂) := by rw [hprod₁, hprod₂]
          _ = (c ^ (sgnVal sgn₁ * (M a₁ : ℤ)) * (u⁻¹ * FreeGroup.of a₁ * u) ^ sgnVal sgn₁ *
              c ^ (sgnVal sgn₁ * (M a₁ : ℤ))) * c ^ (e₁ + d₂) *
              ncEvalSteps _ c M steps₂ := by
              rw [mul_assoc _ (c ^ e₁), ← mul_assoc (c ^ e₁), ← zpow_add, ← mul_assoc]
      · simp only [List.length_cons, Int.natAbs_zero, ncSumAbs, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hbud₁ ⊢
        simp only [ncSumAbs] at hbud₂
        have he := Int.natAbs_add_le e₁ d₂
        omega

private lemma isCyclicallyReduced_invRev {α : Type*} {L : List (α × Bool)}
    (h : FreeGroup.IsCyclicallyReduced L) : FreeGroup.IsCyclicallyReduced (FreeGroup.invRev L) := by
  refine ⟨h.1.invRev, fun a ha b hb hab ↦ ?_⟩
  simp only [FreeGroup.invRev, List.getLast?_reverse, List.head?_map, Option.mem_def,
    Option.map_eq_some_iff] at ha
  simp only [FreeGroup.invRev, List.head?_reverse, List.getLast?_map, Option.mem_def,
    Option.map_eq_some_iff] at hb
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  have heq2 : b'.2 = a'.2 := h.2 b' hb' a' ha' hab.symm
  simp [heq2]

private lemma toWord_pow_of_isCyclicallyReduced {α : Type*} [DecidableEq α] {s : FreeGroup α}
    (hs : FreeGroup.IsCyclicallyReduced s.toWord) (n : ℕ) :
    (s ^ n).toWord = (List.replicate n s.toWord).flatten := by
  have hmk : FreeGroup.mk (List.replicate n s.toWord).flatten = s ^ n := by
    induction n with
    | zero => simp [FreeGroup.one_eq_mk]
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, ← FreeGroup.mul_mk, FreeGroup.mk_toWord,
        ih, pow_succ']
  rw [← hmk, FreeGroup.toWord_mk, (hs.flatten_replicate n).isReduced.reduce_eq]

private lemma invRev_flatten_replicate {α : Type*} (L : List (α × Bool)) (n : ℕ) :
    FreeGroup.invRev (List.replicate n L).flatten =
      (List.replicate n (FreeGroup.invRev L)).flatten := by
  induction n with
  | zero => simp [FreeGroup.invRev]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, FreeGroup.invRev_append, ih,
      List.replicate_succ', List.flatten_concat]

private lemma toWord_mul_commonPrefixLength {α : Type*} [DecidableEq α] (A B : FreeGroup α) :
    let k := List.commonPrefixLength A⁻¹.toWord B.toWord
    (A * B).toWord = FreeGroup.invRev (A⁻¹.toWord.drop k) ++ B.toWord.drop k := by
  intro k
  set u := A⁻¹.toWord
  set v := B.toWord
  set pref := u.take k
  have hk_le_u : k ≤ u.length := List.commonPrefixLength_le_length_left u v
  have hk_le_v : k ≤ v.length := List.commonPrefixLength_le_length_right u v
  have hv_take : v.take k = pref := (List.take_commonPrefixLength_eq u v).symm
  have hu_eq : u = pref ++ u.drop k := (List.take_append_drop k u).symm
  have hv_eq : v = pref ++ v.drop k := by rw [← hv_take, List.take_append_drop]
  have hA : A = (FreeGroup.mk u)⁻¹ := by
    have h : FreeGroup.mk u = A⁻¹ := FreeGroup.mk_toWord
    rw [h, inv_inv]
  have hB : B = FreeGroup.mk v := (FreeGroup.mk_toWord (x := B)).symm
  have hmul : A * B = FreeGroup.mk (FreeGroup.invRev (u.drop k) ++ v.drop k) := by
    conv_lhs =>
      rw [hA, hB, hu_eq, hv_eq, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
        mul_inv_rev, FreeGroup.inv_mk]
    calc (FreeGroup.mk (FreeGroup.invRev (u.drop k)) * (FreeGroup.mk pref)⁻¹) *
          (FreeGroup.mk pref * FreeGroup.mk (v.drop k))
        = FreeGroup.mk (FreeGroup.invRev (u.drop k)) *
          ((FreeGroup.mk pref)⁻¹ * FreeGroup.mk pref) * FreeGroup.mk (v.drop k) := by group
      _ = FreeGroup.mk (FreeGroup.invRev (u.drop k) ++ v.drop k) := by
          rw [inv_mul_cancel, mul_one, ← FreeGroup.mul_mk]
  have hu' : FreeGroup.IsReduced (u.drop k) :=
    (FreeGroup.isReduced_toWord (x := A⁻¹)).infix ⟨pref, [], by rw [List.append_nil, ← hu_eq]⟩
  have hv' : FreeGroup.IsReduced (v.drop k) :=
    (FreeGroup.isReduced_toWord (x := B)).infix ⟨pref, [], by rw [List.append_nil, ← hv_eq]⟩
  have hred : FreeGroup.IsReduced (FreeGroup.invRev (u.drop k) ++ v.drop k) := by
    refine List.isChain_append.mpr ⟨hu'.invRev, hv', fun x hx y hy hxy ↦ ?_⟩
    cases hu_drop : u.drop k with
    | nil =>
      rw [hu_drop] at hx
      simp [FreeGroup.invRev] at hx
    | cons a u'' =>
      cases hv_drop : v.drop k with
      | nil =>
        rw [hv_drop] at hy
        simp at hy
      | cons b v'' =>
        rw [hu_drop] at hx
        rw [hv_drop] at hy
        simp only [FreeGroup.invRev, List.map_cons, List.reverse_cons, List.getLast?_append,
          List.getLast?_singleton, Option.some_or, Option.mem_def, Option.some.injEq] at hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx hy
        obtain ⟨a₁, a₂⟩ := a
        obtain ⟨b₁, b₂⟩ := b
        dsimp only at hxy ⊢
        by_cases ha2 : a₂ = b₂
        · rcases hxy with rfl
          rcases ha2 with rfl
          have hpref_len : pref.length = k := List.length_take_of_le hk_le_u
          have hk_succ : k + 1 ≤ k := by
            refine List.le_commonPrefixLength_iff.mpr ⟨?_, ?_, ?_⟩
            · change k + 1 ≤ u.length
              rw [hu_eq, hu_drop, List.length_append, List.length_cons, hpref_len]; omega
            · change k + 1 ≤ v.length
              rw [hv_eq, hv_drop, List.length_append, List.length_cons, hpref_len]; omega
            · change u.take (k + 1) = v.take (k + 1)
              rw [hu_eq, hu_drop, hv_eq, hv_drop, ← hpref_len]
              rw [List.take_add, List.take_left' rfl, List.drop_left,
                List.take_add, List.take_left' rfl, List.drop_left]
              rfl
          omega
        · cases a₂ <;> cases b₂
          · exact absurd rfl ha2
          · rfl
          · rfl
          · exact absurd rfl ha2
  rw [hmul, FreeGroup.toWord_mk, hred.reduce_eq]

private lemma take_flatten_replicate {β : Type*} (L : List β) (m q r : ℕ)
    (hq : q < m) (hr : r ≤ L.length) :
    (List.replicate m L).flatten.take (q * L.length + r) =
      (List.replicate q L).flatten ++ L.take r := by
  have hm : m = q + (1 + (m - q - 1)) := by omega
  rw [hm, List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append,
    List.replicate_one, List.flatten_singleton, ← List.append_assoc]
  have hlen : (List.replicate q L).flatten.length = q * L.length := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have hle : q * L.length + r ≤ ((List.replicate q L).flatten ++ L).length := by
    rw [List.length_append, hlen]; omega
  rw [List.take_append_of_le_length hle]
  have htake : ((List.replicate q L).flatten ++ L).take (q * L.length + r) =
      ((List.replicate q L).flatten ++ L).take ((List.replicate q L).flatten.length + r) := by
    rw [hlen]
  rw [htake, List.take_add, List.take_left' rfl, List.drop_left]

private lemma take_drop_flatten_replicate {β : Type*} (L : List β) (m q r : ℕ)
    (hq : q + 2 ≤ m) (hr : r < L.length) :
    ((List.replicate m L).flatten.drop (q * L.length + r)).take L.length = L.rotate r := by
  have hm : m = q + (1 + (1 + (m - q - 2))) := by omega
  rw [hm, List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append,
    List.replicate_add, List.flatten_append, List.replicate_one, List.flatten_singleton]
  have hlen : (List.replicate q L).flatten.length = q * L.length := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
  rw [← hlen, ← List.drop_drop, List.drop_left,
    List.drop_append_of_le_length hr.le, ← List.append_assoc]
  have hle : L.length ≤ (L.drop r ++ L).length := by
    rw [List.length_append, List.length_drop]; omega
  rw [List.take_append_of_le_length hle]
  have hsplit : L.length = (L.drop r).length + r := by
    rw [List.length_drop]; omega
  have htake : (L.drop r ++ L).take L.length = (L.drop r ++ L).take ((L.drop r).length + r) := by
    rw [← hsplit]
  rw [htake, List.take_add, List.take_left' rfl, List.drop_left,
    List.rotate_eq_drop_append_take_mod, Nat.mod_eq_of_lt hr]

private lemma pingPong_step {α : Type*} [DecidableEq α] {c U W s₁ s₂ : FreeGroup α}
    {B₀ p n : ℕ} {pre : List (α × Bool)}
    (hc_ne : c ≠ 1) (hp_eq : c.toWord.length = p) (hp_pos : 1 ≤ p)
    (hs₁_mem : s₁ = c ∨ s₁ = c⁻¹) (hs₂_mem : s₂ = c ∨ s₂ = c⁻¹)
    (hs₂_cyc : FreeGroup.IsCyclicallyReduced s₂.toWord)
    (hW_comm : ¬ Commute W c) (hW_norm : FreeGroup.norm W ≤ B₀)
    (hU_suf : U.toWord = pre ++ (List.replicate (B₀ + 3) s₁.toWord).flatten)
    (hn : 4 * B₀ + 8 ≤ n) :
    ∃ pre' : List (α × Bool),
      (U * (W * s₂ ^ n)).toWord = pre' ++ (List.replicate (B₀ + 3) s₂.toWord).flatten ∧
      n * p - 2 * B₀ - 2 * p ≤ FreeGroup.norm (U * (W * s₂ ^ n)) := by
  have hs₂_ne : s₂ ≠ 1 := by
    rcases hs₂_mem with rfl | rfl
    · exact hc_ne
    · exact inv_ne_one.mpr hc_ne
  have hs₂_len : s₂.toWord.length = p := by
    rcases hs₂_mem with rfl | rfl
    · exact hp_eq
    · rw [FreeGroup.toWord_inv, FreeGroup.invRev_length, hp_eq]
  have hs₁_inv_len : s₁⁻¹.toWord.length = p := by
    rcases hs₁_mem with rfl | rfl
    · rw [FreeGroup.toWord_inv, FreeGroup.invRev_length, hp_eq]
    · rw [inv_inv, hp_eq]
  let Y := W * s₂ ^ n
  let k₁ := List.commonPrefixLength W⁻¹.toWord (s₂ ^ n).toWord
  have hk₁_le_W : k₁ ≤ FreeGroup.norm W := by
    have h := List.commonPrefixLength_le_length_left W⁻¹.toWord (s₂ ^ n).toWord
    have hlen : W⁻¹.toWord.length = FreeGroup.norm W := by
      rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]; rfl
    exact h.trans_eq hlen
  have hk₁_le_B₀ : k₁ ≤ B₀ := hk₁_le_W.trans hW_norm
  have hY_word : Y.toWord =
      FreeGroup.invRev (W⁻¹.toWord.drop k₁) ++ (List.replicate n s₂.toWord).flatten.drop k₁ := by
    have h := toWord_mul_commonPrefixLength W (s₂ ^ n)
    change Y.toWord = FreeGroup.invRev (W⁻¹.toWord.drop k₁) ++ (s₂ ^ n).toWord.drop k₁ at h
    rwa [toWord_pow_of_isCyclicallyReduced hs₂_cyc n] at h
  have hU_inv_word : U⁻¹.toWord =
      (List.replicate (B₀ + 3) s₁⁻¹.toWord).flatten ++ FreeGroup.invRev pre := by
    rw [FreeGroup.toWord_inv, hU_suf, FreeGroup.invRev_append, invRev_flatten_replicate,
      ← FreeGroup.toWord_inv]
  let len₁ := FreeGroup.norm W - k₁
  have hlen₁_eq : (FreeGroup.invRev (W⁻¹.toWord.drop k₁)).length = len₁ := by
    rw [FreeGroup.invRev_length, List.length_drop, FreeGroup.toWord_inv, FreeGroup.invRev_length]
    rfl
  have hlen₁_le : len₁ ≤ B₀ := by omega
  let k₂ := List.commonPrefixLength U⁻¹.toWord Y.toWord
  have hk₂_le : k₂ ≤ B₀ + 2 * p := by
    by_contra! hk₂_gt
    have htake_eq : U⁻¹.toWord.take (len₁ + p) = Y.toWord.take (len₁ + p) :=
      (List.le_commonPrefixLength_iff.mp (by omega : len₁ + p ≤ k₂)).2.2
    have hdrop_take : (U⁻¹.toWord.drop len₁).take p = (Y.toWord.drop len₁).take p := by
      have h1 := congrArg (List.drop len₁) htake_eq
      simpa [List.drop_take] using h1
    let q₁ := len₁ / p
    let r₁ := len₁ % p
    have hdiv₁ : q₁ * p + r₁ = len₁ := by rw [Nat.mul_comm]; exact Nat.div_add_mod len₁ p
    have hr₁_lt : r₁ < p := Nat.mod_lt len₁ hp_pos
    have hq₁_le : q₁ ≤ B₀ := by
      have : q₁ * p ≤ B₀ := by omega
      exact le_trans (Nat.le_mul_of_pos_right q₁ hp_pos) this
    have hLHS : (U⁻¹.toWord.drop len₁).take p = s₁⁻¹.toWord.rotate r₁ := by
      rw [hU_inv_word, ← hdiv₁]
      have hrep_len : (List.replicate (B₀ + 3) s₁⁻¹.toWord).flatten.length = (B₀ + 3) * p := by
        rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hs₁_inv_len]
      have hle_rep : q₁ * p + r₁ + p ≤ (List.replicate (B₀ + 3) s₁⁻¹.toWord).flatten.length := by
        rw [hrep_len]
        have : (q₁ + 2) * p ≤ (B₀ + 3) * p := Nat.mul_le_mul_right p (by omega)
        have hmul : (q₁ + 2) * p = q₁ * p + p + p := by ring
        omega
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      have htd := take_drop_flatten_replicate s₁⁻¹.toWord (B₀ + 3) q₁ r₁
        (by omega) (by rw [hs₁_inv_len]; exact hr₁_lt)
      rwa [hs₁_inv_len] at htd
    let q₂ := k₁ / p
    let r₂ := k₁ % p
    have hdiv₂ : q₂ * p + r₂ = k₁ := by rw [Nat.mul_comm]; exact Nat.div_add_mod k₁ p
    have hr₂_lt : r₂ < p := Nat.mod_lt k₁ hp_pos
    have hq₂_le : q₂ ≤ B₀ := by
      have : q₂ * p ≤ B₀ := by omega
      exact le_trans (Nat.le_mul_of_pos_right q₂ hp_pos) this
    have hRHS : (Y.toWord.drop len₁).take p = s₂.toWord.rotate r₂ := by
      rw [hY_word, ← hlen₁_eq, List.drop_left, ← hdiv₂]
      have htd := take_drop_flatten_replicate s₂.toWord n q₂ r₂
        (by omega) (by rw [hs₂_len]; exact hr₂_lt)
      rwa [hs₂_len] at htd
    have hrot_eq : s₁⁻¹.toWord.rotate r₁ = s₂.toWord.rotate r₂ :=
      hLHS.symm.trans (hdrop_take.trans hRHS)
    by_cases hs_eq : s₁ = s₂
    · subst hs_eq
      have hconj1 : IsConj (FreeGroup.mk (s₁⁻¹.toWord.rotate r₁)) s₁⁻¹ := by
        have hcr := FreeGroup.conj_mk_rotate s₁⁻¹.toWord r₁
        rw [hs₁_inv_len, Nat.mod_eq_of_lt hr₁_lt, FreeGroup.mk_toWord] at hcr
        exact isConj_iff.mpr ⟨FreeGroup.mk (s₁⁻¹.toWord.take r₁), by rw [← hcr]; group⟩
      have hconj2 : IsConj (FreeGroup.mk (s₁.toWord.rotate r₂)) s₁ := by
        have hcr := FreeGroup.conj_mk_rotate s₁.toWord r₂
        rw [hs₂_len, Nat.mod_eq_of_lt hr₂_lt, FreeGroup.mk_toWord] at hcr
        exact isConj_iff.mpr ⟨FreeGroup.mk (s₁.toWord.take r₂), by rw [← hcr]; group⟩
      have hconj_tot : IsConj s₁ s₁⁻¹ :=
        hconj2.symm.trans ((congrArg FreeGroup.mk hrot_eq) ▸ hconj1)
      exact IsFreeGroup.isCommTransitive.not_isConj_inv hs₂_ne hconj_tot
    · have hs_inv : s₁⁻¹ = s₂ := by
        rcases hs₁_mem with rfl | rfl <;> rcases hs₂_mem with rfl | rfl
        · exact absurd rfl hs_eq
        · rfl
        · rw [inv_inv]
        · exact absurd rfl hs_eq
      rw [hs_inv] at hrot_eq
      have hcr1 := FreeGroup.conj_mk_rotate s₂.toWord r₁
      have hcr2 := FreeGroup.conj_mk_rotate s₂.toWord r₂
      rw [hs₂_len, Nat.mod_eq_of_lt hr₁_lt, FreeGroup.mk_toWord] at hcr1
      rw [hs₂_len, Nat.mod_eq_of_lt hr₂_lt, FreeGroup.mk_toWord] at hcr2
      have hconj_eq : (FreeGroup.mk (s₂.toWord.take r₁))⁻¹ * s₂ *
          FreeGroup.mk (s₂.toWord.take r₁) =
          (FreeGroup.mk (s₂.toWord.take r₂))⁻¹ * s₂ *
          FreeGroup.mk (s₂.toWord.take r₂) := by
        rw [hcr1, hcr2, hrot_eq]
      let z := FreeGroup.mk (s₂.toWord.take r₂) * (FreeGroup.mk (s₂.toWord.take r₁))⁻¹
      have hz_comm : Commute z s₂ := by
        rw [Commute, SemiconjBy]
        calc FreeGroup.mk (s₂.toWord.take r₂) * (FreeGroup.mk (s₂.toWord.take r₁))⁻¹ * s₂
            = FreeGroup.mk (s₂.toWord.take r₂) *
              ((FreeGroup.mk (s₂.toWord.take r₁))⁻¹ * s₂ * FreeGroup.mk (s₂.toWord.take r₁)) *
              (FreeGroup.mk (s₂.toWord.take r₁))⁻¹ := by group
          _ = FreeGroup.mk (s₂.toWord.take r₂) *
              ((FreeGroup.mk (s₂.toWord.take r₂))⁻¹ * s₂ * FreeGroup.mk (s₂.toWord.take r₂)) *
              (FreeGroup.mk (s₂.toWord.take r₁))⁻¹ := by rw [hconj_eq]
          _ = s₂ * (FreeGroup.mk (s₂.toWord.take r₂) * (FreeGroup.mk (s₂.toWord.take r₁))⁻¹) := by
              group
      have hpref_W : W⁻¹.toWord.take k₁ =
          (List.replicate q₂ s₂.toWord).flatten ++ s₂.toWord.take r₂ := by
        have htk := List.take_commonPrefixLength_eq W⁻¹.toWord (s₂ ^ n).toWord
        change W⁻¹.toWord.take k₁ = (s₂ ^ n).toWord.take k₁ at htk
        rw [toWord_pow_of_isCyclicallyReduced hs₂_cyc n] at htk
        change W⁻¹.toWord.take k₁ = (List.replicate n s₂.toWord).flatten.take k₁ at htk
        rw [htk, ← hdiv₂]
        have htr := take_flatten_replicate s₂.toWord n q₂ r₂
          (by omega) (by rw [hs₂_len]; exact hr₂_lt.le)
        rwa [hs₂_len] at htr
      have hsuf_W_inv : FreeGroup.invRev (W⁻¹.toWord.drop k₁) =
          (List.replicate q₁ s₂.toWord).flatten ++ s₂.toWord.take r₁ := by
        have htake_len1 : U⁻¹.toWord.take len₁ = Y.toWord.take len₁ := by
          have := congrArg (List.take len₁) htake_eq
          simpa [List.take_take, Nat.min_eq_left (by omega : len₁ ≤ len₁ + p)] using this
        have hY_len1 : Y.toWord.take len₁ = FreeGroup.invRev (W⁻¹.toWord.drop k₁) := by
          rw [hY_word, ← hlen₁_eq, List.take_left]
        rw [← hY_len1, ← htake_len1, hU_inv_word, hs_inv]
        have hrep_len : (List.replicate (B₀ + 3) s₂.toWord).flatten.length = (B₀ + 3) * p := by
          rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hs₂_len]
        have hle_len1 : len₁ ≤ (List.replicate (B₀ + 3) s₂.toWord).flatten.length := by
          rw [hrep_len]
          have : q₁ * p + r₁ < (q₁ + 1) * p := by
            have : (q₁ + 1) * p = q₁ * p + p := by ring
            omega
          have : (q₁ + 1) * p ≤ (B₀ + 3) * p := Nat.mul_le_mul_right p (by omega)
          omega
        rw [List.take_append_of_le_length hle_len1, ← hdiv₁]
        have htr := take_flatten_replicate s₂.toWord (B₀ + 3) q₁ r₁
          (by omega) (by rw [hs₂_len]; exact hr₁_lt.le)
        rwa [hs₂_len] at htr
      have hsuf_W : W⁻¹.toWord.drop k₁ =
          FreeGroup.invRev ((List.replicate q₁ s₂.toWord).flatten ++ s₂.toWord.take r₁) := by
        rw [← hsuf_W_inv, FreeGroup.invRev_invRev]
      have hWinv_word : W⁻¹.toWord =
          ((List.replicate q₂ s₂.toWord).flatten ++ s₂.toWord.take r₂) ++
          FreeGroup.invRev ((List.replicate q₁ s₂.toWord).flatten ++ s₂.toWord.take r₁) := by
        rw [← List.take_append_drop k₁ W⁻¹.toWord, hpref_W, hsuf_W]
      have hmk_rep : ∀ m : ℕ, FreeGroup.mk (List.replicate m s₂.toWord).flatten = s₂ ^ m := by
        intro m
        rw [← toWord_pow_of_isCyclicallyReduced hs₂_cyc m, FreeGroup.mk_toWord]
      have hWinv_eq : W⁻¹ = s₂ ^ (q₂ : ℤ) * z * s₂ ^ (-(q₁ : ℤ)) := by
        have hmk := congrArg FreeGroup.mk hWinv_word
        rw [FreeGroup.mk_toWord, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk,
          ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hmk_rep q₂, hmk_rep q₁,
          mul_inv_rev, ← zpow_natCast s₂ q₂, ← zpow_natCast s₂ q₁, ← zpow_neg] at hmk
        dsimp only [z]
        rw [hmk]
        group
      have hWinv_comm : Commute W⁻¹ s₂ := by
        rw [hWinv_eq]
        exact ((Commute.zpow_left rfl q₂).mul_left hz_comm).mul_left (Commute.zpow_left rfl _)
      have hW_comm_s₂ : Commute W s₂ := by
        simpa using hWinv_comm.inv_left
      apply hW_comm
      rcases hs₂_mem with rfl | rfl
      · exact hW_comm_s₂
      · exact by simpa using hW_comm_s₂.inv_right
  have hn_split : n = (n - (B₀ + 3)) + (B₀ + 3) := by omega
  have hrep_split : (List.replicate n s₂.toWord).flatten =
      (List.replicate (n - (B₀ + 3)) s₂.toWord).flatten ++
      (List.replicate (B₀ + 3) s₂.toWord).flatten := by
    conv_lhs => rw [hn_split]
    rw [List.replicate_add, List.flatten_append]
  have hrep1_len : (List.replicate (n - (B₀ + 3)) s₂.toWord).flatten.length =
      (n - (B₀ + 3)) * p := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hs₂_len]
  have hk₁_le_rep1 : k₁ ≤ (List.replicate (n - (B₀ + 3)) s₂.toWord).flatten.length := by
    rw [hrep1_len]
    have : B₀ * 1 ≤ (n - (B₀ + 3)) * p := Nat.mul_le_mul (by omega) hp_pos
    omega
  let front := FreeGroup.invRev (W⁻¹.toWord.drop k₁) ++
    (List.replicate (n - (B₀ + 3)) s₂.toWord).flatten.drop k₁
  have hY_split : Y.toWord = front ++ (List.replicate (B₀ + 3) s₂.toWord).flatten := by
    rw [hY_word, hrep_split, List.drop_append_of_le_length hk₁_le_rep1, ← List.append_assoc]
  have hfront_len : front.length = len₁ + (n - (B₀ + 3)) * p - k₁ := by
    rw [List.length_append, hlen₁_eq, List.length_drop, hrep1_len]
    omega
  have hk₂_le_front : k₂ ≤ front.length := by
    rw [hfront_len]
    have hmul : (3 * B₀ + 5) * p ≤ (n - (B₀ + 3)) * p := Nat.mul_le_mul_right p (by omega)
    have hmul2 : B₀ + 2 * p ≤ (3 * B₀ + 5) * p - 2 * B₀ := by
      have : 3 * B₀ * 1 ≤ 3 * B₀ * p := Nat.mul_le_mul_left (3 * B₀) hp_pos
      have : 5 * 1 ≤ 5 * p := Nat.mul_le_mul_left 5 hp_pos
      have hdist : (3 * B₀ + 5) * p = 3 * B₀ * p + 5 * p := by ring
      omega
    omega
  have hUY_word : (U * Y).toWord =
      (FreeGroup.invRev (U⁻¹.toWord.drop k₂) ++ front.drop k₂) ++
      (List.replicate (B₀ + 3) s₂.toWord).flatten := by
    have hmul_w := toWord_mul_commonPrefixLength U Y
    change (U * Y).toWord =
      FreeGroup.invRev (U⁻¹.toWord.drop k₂) ++ Y.toWord.drop k₂ at hmul_w
    rw [hmul_w, hY_split, List.drop_append_of_le_length hk₂_le_front, ← List.append_assoc]
  refine ⟨FreeGroup.invRev (U⁻¹.toWord.drop k₂) ++ front.drop k₂, hUY_word, ?_⟩
  rw [FreeGroup.norm, hUY_word, List.length_append, List.length_append, List.length_drop,
    hfront_len]
  have hrep2_len : (List.replicate (B₀ + 3) s₂.toWord).flatten.length = (B₀ + 3) * p := by
    rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul, hs₂_len]
  rw [hrep2_len]
  have hW_ge_k₁ : k₁ ≤ FreeGroup.norm W := hk₁_le_W
  have hdist : (n - (B₀ + 3)) * p + (B₀ + 3) * p = n * p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  omega

private def evalAfterFirst {α : Type*} (c : FreeGroup α) (M : α → ℕ) :
    FreeGroup α → List (α × ℤ × FreeGroup α × ℤ × ℤ) → FreeGroup α
  | U, [] => U
  | U, [bl] => U * (bl.2.2.1 * c ^ (bl.2.2.2.1 * (M bl.1 : ℤ) + bl.2.2.2.2))
  | U, bl₁ :: bl₂ :: rest =>
    evalAfterFirst c M
      (U * (bl₁.2.2.1 *
        c ^ (bl₁.2.2.2.1 * (M bl₁.1 : ℤ) + bl₁.2.2.2.2 + bl₂.2.1 * (M bl₂.1 : ℤ))))
      (bl₂ :: rest)

private lemma pingPong_blocks_norm_gt {α : Type*} [DecidableEq α] {c : FreeGroup α}
    {M : α → ℕ} {B₀ N R target : ℕ}
    (hc_ne : c ≠ 1) (hc_cyc : FreeGroup.IsCyclicallyReduced c.toWord)
    (hN : 4 * B₀ + target + 10 ≤ N - R)
    (hM_ge : ∀ a : α, N ≤ M a)
    (hM_diff : ∀ {a₁ a₂ : α} {ε₁ ε₂ : ℤ},
      (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      ¬ (a₂ = a₁ ∧ ε₂ = -ε₁) →
      2 * (N : ℤ) ≤ |ε₁ * (M a₁ : ℤ) + ε₂ * (M a₂ : ℤ)|)
    (d₀ : ℤ) (blocks : List (α × ℤ × FreeGroup α × ℤ × ℤ))
    (hbl_props : ∀ bl ∈ blocks,
      (bl.2.1 = 1 ∨ bl.2.1 = -1) ∧
      (bl.2.2.2.1 = 1 ∨ bl.2.2.2.1 = -1) ∧
      ¬ Commute bl.2.2.1 c ∧
      FreeGroup.norm bl.2.2.1 ≤ B₀)
    (hadj : ncBlocksAdjOk blocks)
    (hbud : blocks.length + d₀.natAbs + (blocks.map fun bl ↦ bl.2.2.2.2.natAbs).sum < R)
    (hne_nil : blocks ≠ []) :
    target < FreeGroup.norm (c ^ d₀ * ncEvalBlocks c M blocks) := by
  let p := c.toWord.length
  have hp_pos : 1 ≤ p := List.length_pos_iff.mpr (mt FreeGroup.toWord_eq_nil_iff.mp hc_ne)
  have hcinv_cyc : FreeGroup.IsCyclicallyReduced c⁻¹.toWord := by
    rw [FreeGroup.toWord_inv]; exact isCyclicallyReduced_invRev hc_cyc
  have hzpow_rep : ∀ E : ℤ,
      let s := if 0 ≤ E then c else c⁻¹
      c ^ E = s ^ E.natAbs ∧
      (s = c ∨ s = c⁻¹) ∧
      FreeGroup.IsCyclicallyReduced s.toWord ∧
      (c ^ E).toWord = (List.replicate E.natAbs s.toWord).flatten := by
    intro E
    dsimp only
    split_ifs with hE
    · refine ⟨?_, Or.inl rfl, hc_cyc, ?_⟩
      · lift E to ℕ using hE; simp
      · have h1 : c ^ E = c ^ E.natAbs := by lift E to ℕ using hE; simp
        rw [h1, toWord_pow_of_isCyclicallyReduced hc_cyc E.natAbs]
    · have hk : E = -(E.natAbs : ℤ) := by omega
      have h1 : c ^ E = c⁻¹ ^ E.natAbs := by
        conv_lhs => rw [hk, zpow_neg, zpow_natCast, ← inv_pow]
      exact ⟨h1, Or.inr rfl, hcinv_cyc,
        h1 ▸ toWord_pow_of_isCyclicallyReduced hcinv_cyc E.natAbs⟩
  have hgen_eval : ∀ (l : List (α × ℤ × FreeGroup α × ℤ × ℤ)) (U : FreeGroup α),
      l ≠ [] →
      evalAfterFirst c M U l =
        match l with
        | [] => U
        | bl :: rest =>
          U * (bl.2.2.1 * c ^ (bl.2.2.2.1 * (M bl.1 : ℤ)) * c ^ bl.2.2.2.2 *
            ncEvalBlocks c M rest) := by
    intro l
    induction l with
    | nil => intro _ hne; exact absurd rfl hne
    | cons bl₁ rest ih =>
      intro U _
      cases rest with
      | nil =>
        simp only [evalAfterFirst, ncEvalBlocks, List.map_nil, List.prod_nil, mul_one, zpow_add]
        simp only [mul_assoc]
      | cons bl₂ rest' =>
        simp only [evalAfterFirst]
        rw [ih _ (by simp)]
        simp only [ncEvalBlocks, List.map_cons, List.prod_cons, zpow_add]
        simp only [mul_assoc]
  have heval_eq : ∀ (bs : List (α × ℤ × FreeGroup α × ℤ × ℤ)) (d_init : ℤ),
      bs ≠ [] →
      c ^ d_init * ncEvalBlocks c M bs =
        match bs with
        | [] => c ^ d_init
        | bl₁ :: rest =>
          evalAfterFirst c M (c ^ (d_init + bl₁.2.1 * (M bl₁.1 : ℤ))) (bl₁ :: rest) := by
    intro bs d_init hbs
    cases bs with
    | nil => exact absurd rfl hbs
    | cons bl₁ rest =>
      dsimp only
      rw [hgen_eval (bl₁ :: rest) _ (by simp)]
      simp only [ncEvalBlocks, List.map_cons, List.prod_cons, zpow_add]
      simp only [mul_assoc]
  have hrun : ∀ (bs : List (α × ℤ × FreeGroup α × ℤ × ℤ)) (U : FreeGroup α)
      (s_prev : FreeGroup α) (pre : List (α × Bool)),
      bs ≠ [] →
      (s_prev = c ∨ s_prev = c⁻¹) →
      U.toWord = pre ++ (List.replicate (B₀ + 3) s_prev.toWord).flatten →
      (∀ bl ∈ bs,
        (bl.2.1 = 1 ∨ bl.2.1 = -1) ∧
        (bl.2.2.2.1 = 1 ∨ bl.2.2.2.1 = -1) ∧
        ¬ Commute bl.2.2.1 c ∧
        FreeGroup.norm bl.2.2.1 ≤ B₀) →
      ncBlocksAdjOk bs →
      (bs.map fun bl ↦ bl.2.2.2.2.natAbs).sum < R →
      target < FreeGroup.norm (evalAfterFirst c M U bs) := by
    intro bs
    induction bs with
    | nil => intro _ _ _ hne; exact absurd rfl hne
    | cons bl₁ rest ih =>
      intro U s_prev pre _ hs_prev hU_suf hbl hadj hsum
      obtain ⟨_, hεR, hW_comm, hW_norm⟩ := hbl bl₁ List.mem_cons_self
      cases rest with
      | nil =>
        simp only [evalAfterFirst]
        let E_last := bl₁.2.2.2.1 * (M bl₁.1 : ℤ) + bl₁.2.2.2.2
        have hM1 : (N : ℤ) ≤ (M bl₁.1 : ℤ) := Int.ofNat_le.mpr (hM_ge bl₁.1)
        have hd1_lt : bl₁.2.2.2.2.natAbs < R := by simpa using hsum
        have hd1_abs : |bl₁.2.2.2.2| < R := by
          rw [← Int.natCast_natAbs]; exact Nat.cast_lt.mpr hd1_lt
        have htri : |E_last| ≥ |bl₁.2.2.2.1 * (M bl₁.1 : ℤ)| - |bl₁.2.2.2.2| :=
          abs_sub_abs_le_abs_add _ _
        have habs_M : |bl₁.2.2.2.1 * (M bl₁.1 : ℤ)| = (M bl₁.1 : ℤ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (M bl₁.1) : (0 : ℤ) ≤ (M bl₁.1 : ℤ))]
          rcases hεR with h | h <;> rw [h] <;> simp
        have hE_abs : (N : ℤ) - R + 1 ≤ |E_last| := by linarith
        have hE_nat : N - R + 1 ≤ E_last.natAbs := by
          rw [← Int.natCast_natAbs] at hE_abs; omega
        obtain ⟨hpow_eq, hs_mem, hs_cyc, _⟩ := hzpow_rep E_last
        set s_last := if 0 ≤ E_last then c else c⁻¹
        rw [hpow_eq]
        obtain ⟨_, _, hnorm_ge⟩ := pingPong_step hc_ne rfl hp_pos hs_prev hs_mem hs_cyc
          hW_comm hW_norm hU_suf (by omega : 4 * B₀ + 8 ≤ E_last.natAbs)
        have hlt_arith : target < E_last.natAbs * p - 2 * B₀ - 2 * p := by
          have hp_ge : 4 * B₀ + target + 10 ≤ E_last.natAbs := by omega
          have hmul_p : E_last.natAbs - 2 ≤ (E_last.natAbs - 2) * p := by
            simpa using Nat.mul_le_mul_left (E_last.natAbs - 2) hp_pos
          have hdist : E_last.natAbs * p = (E_last.natAbs - 2) * p + 2 * p := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          omega
        exact lt_of_lt_of_le hlt_arith hnorm_ge
      | cons bl₂ rest' =>
        simp only [evalAfterFirst]
        let E₁ := bl₁.2.2.2.1 * (M bl₁.1 : ℤ) + bl₁.2.2.2.2 + bl₂.2.1 * (M bl₂.1 : ℤ)
        obtain ⟨hεL2, _, _, _⟩ := hbl bl₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨hnot_adj, hadj'⟩ := hadj
        have hdiff := hM_diff hεR hεL2 hnot_adj
        have hd1_lt : bl₁.2.2.2.2.natAbs < R := by simp at hsum; omega
        have hd1_abs : |bl₁.2.2.2.2| < R := by
          rw [← Int.natCast_natAbs]; exact Nat.cast_lt.mpr hd1_lt
        have hrearr : E₁ = (bl₁.2.2.2.1 * (M bl₁.1 : ℤ) + bl₂.2.1 * (M bl₂.1 : ℤ)) +
            bl₁.2.2.2.2 := by dsimp only [E₁]; ring
        have htri : |E₁| ≥ |bl₁.2.2.2.1 * (M bl₁.1 : ℤ) + bl₂.2.1 * (M bl₂.1 : ℤ)| -
            |bl₁.2.2.2.2| := by
          rw [hrearr]; exact abs_sub_abs_le_abs_add _ _
        have hE1_abs : 2 * (N : ℤ) - R + 1 ≤ |E₁| := by linarith
        have hE1_nat : 2 * N - R + 1 ≤ E₁.natAbs := by
          rw [← Int.natCast_natAbs] at hE1_abs; omega
        obtain ⟨hpow_eq, hs_mem, hs_cyc, _⟩ := hzpow_rep E₁
        set s₁ := if 0 ≤ E₁ then c else c⁻¹
        rw [hpow_eq]
        obtain ⟨pre', hU'_suf, _⟩ := pingPong_step hc_ne rfl hp_pos hs_prev hs_mem hs_cyc
          hW_comm hW_norm hU_suf (by omega : 4 * B₀ + 8 ≤ E₁.natAbs)
        refine ih _ s₁ pre' (by simp) hs_mem hU'_suf
          (fun bl hbl' ↦ hbl bl (List.mem_cons_of_mem _ hbl')) hadj' ?_
        simp only [List.map_cons, List.sum_cons] at hsum ⊢
        omega
  revert hbl_props hadj hbud hne_nil
  cases blocks with
  | nil => intro _ _ _ hne; exact absurd rfl hne
  | cons bl₁ rest =>
    intro hbl_props hadj hbud _
    have hev := heval_eq (bl₁ :: rest) d₀ (by simp)
    dsimp only at hev
    rw [hev]
    let E₀ := d₀ + bl₁.2.1 * (M bl₁.1 : ℤ)
    obtain ⟨hεL1, _, _, _⟩ := hbl_props bl₁ List.mem_cons_self
    have hM1 : (N : ℤ) ≤ (M bl₁.1 : ℤ) := Int.ofNat_le.mpr (hM_ge bl₁.1)
    have hd0_lt : d₀.natAbs < R := by simp at hbud; omega
    have hd0_abs : |d₀| < R := by
      rw [← Int.natCast_natAbs]; exact Nat.cast_lt.mpr hd0_lt
    have htri : |E₀| ≥ |bl₁.2.1 * (M bl₁.1 : ℤ)| - |d₀| := by
      dsimp only [E₀]; rw [add_comm]; exact abs_sub_abs_le_abs_add _ _
    have habs_M : |bl₁.2.1 * (M bl₁.1 : ℤ)| = (M bl₁.1 : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (M bl₁.1) : (0 : ℤ) ≤ (M bl₁.1 : ℤ))]
      rcases hεL1 with h | h <;> rw [h] <;> simp
    have hE0_abs : (N : ℤ) - R + 1 ≤ |E₀| := by linarith
    have hE0_nat : N - R + 1 ≤ E₀.natAbs := by
      rw [← Int.natCast_natAbs] at hE0_abs; omega
    obtain ⟨_, hs₀_mem, _, hE0_word⟩ := hzpow_rep E₀
    set s₀ := if 0 ≤ E₀ then c else c⁻¹
    have hsplit_E0 : E₀.natAbs = (E₀.natAbs - (B₀ + 3)) + (B₀ + 3) := by omega
    have hU0_suf : (c ^ E₀).toWord =
        (List.replicate (E₀.natAbs - (B₀ + 3)) s₀.toWord).flatten ++
        (List.replicate (B₀ + 3) s₀.toWord).flatten := by
      rw [hE0_word]
      conv_lhs => rw [hsplit_E0]
      rw [List.replicate_add, List.flatten_append]
    refine hrun (bl₁ :: rest) (c ^ E₀) s₀ _ (by simp) hs₀_mem hU0_suf hbl_props hadj ?_
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hbud ⊢
    omega

theorem not_word_prod_eq_of_not_commute {α : Type*} [Fintype α] [DecidableEq α]
    {g x h : FreeGroup α} {R : ℕ} (hR : 1 ≤ R)
    (hx_ne : x ≠ 1) (hnot : ∀ k : ℤ, h ≠ x ^ k)
    (hg_case : g = 1 ∨ g = x)
    (hcomm_a : ∀ a₀ : α, ¬ Commute (FreeGroup.of a₀) x)
    (M : α → ℕ)
    (hM_def : ∀ a : α, M a = (16 * R * x.toWord.length + 6 * R + h.toWord.length + 12) *
      (2 * R + 3) ^ (Fintype.equivFin α a : ℕ))
    (w : List (FreeGroup α)) (hw : ∀ s ∈ w, s ∈ symmUnit (delayedGenSet g x M))
    (hw_len : w.length < R) :
    w.prod ≠ h := by
  intro hw_prod
  let B : ℕ := 2 * R + 3
  let N : ℕ := 16 * R * x.toWord.length + 6 * R + h.toWord.length + 12
  have he_inj : Function.Injective (fun a : α ↦ (Fintype.equivFin α a : ℕ)) :=
    Fin.val_injective.comp (Fintype.equivFin α).injective
  let u_list := FreeGroup.reduceCyclically.conjugator x.toWord
  let L_c := FreeGroup.reduceCyclically x.toWord
  let u := FreeGroup.mk u_list
  let c := FreeGroup.mk L_c
  have hconj_list := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically x.toWord
  have hlen_x : u_list.length + L_c.length + u_list.length = x.toWord.length := by
    have := congrArg List.length hconj_list
    simpa [u_list, L_c, FreeGroup.invRev_length, add_assoc] using this
  have hu_len : u_list.length ≤ x.toWord.length := by omega
  have hLc_len : L_c.length ≤ x.toWord.length := by omega
  have hux : u⁻¹ * x * u = c := by
    have hmk := congrArg FreeGroup.mk hconj_list
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord] at hmk
    calc u⁻¹ * x * u = u⁻¹ * (u * c * u⁻¹) * u := by rw [← hmk]
      _ = c := by group
  have hLc_cyc : FreeGroup.IsCyclicallyReduced L_c :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hc_word : c.toWord = L_c := by
    rw [FreeGroup.toWord_mk, hLc_cyc.isReduced.reduce_eq]
  have hc_cyc : FreeGroup.IsCyclicallyReduced c.toWord := hc_word ▸ hLc_cyc
  have hLc_ne : L_c ≠ [] := mt FreeGroup.reduceCyclically_toWord_eq_nil_iff.mp hx_ne
  have hc_ne : c ≠ 1 := fun hc1 ↦ hLc_ne (by rw [← hc_word, hc1, FreeGroup.toWord_one])
  have hbc : ∀ a : α, ¬ Commute (u⁻¹ * FreeGroup.of a * u) c := by
    intro a hcomm
    apply hcomm_a a
    have hx_eq : x = u * c * u⁻¹ := by
      rw [← hux]; group
    rw [Commute, SemiconjBy, hx_eq]
    calc FreeGroup.of a * (u * c * u⁻¹)
        = u * ((u⁻¹ * FreeGroup.of a * u) * c) * u⁻¹ := by group
      _ = u * (c * (u⁻¹ * FreeGroup.of a * u)) * u⁻¹ := by rw [hcomm.eq]
      _ = u * c * u⁻¹ * FreeGroup.of a := by group
  have hu_norm : FreeGroup.norm u ≤ u_list.length := FreeGroup.norm_mk_le
  have hb_norm : ∀ a : α, FreeGroup.norm (u⁻¹ * FreeGroup.of a * u) ≤ 2 * u_list.length + 1 := by
    intro a
    have h1 := FreeGroup.norm_mul_le (u⁻¹ * FreeGroup.of a) u
    have h2 := FreeGroup.norm_mul_le u⁻¹ (FreeGroup.of a)
    rw [FreeGroup.norm_inv_eq, FreeGroup.norm_of] at h2
    omega
  obtain ⟨d₀, steps, hnc_prod, hnc_bud⟩ := word_to_ncEvalSteps u c M hg_case hux w hw
  have hcollapse : ∀ (k : ℕ) (d : ℤ) (st : List (α × Bool × ℤ)),
      st.length ≤ k →
      c ^ d * ncEvalSteps (fun a ↦ u⁻¹ * FreeGroup.of a * u) c M st = u⁻¹ * w.prod * u →
      st.length + d.natAbs + ncSumAbs st < R →
      ∃ (d' : ℤ) (st' : List (α × Bool × ℤ)),
        c ^ d' * ncEvalSteps (fun a ↦ u⁻¹ * FreeGroup.of a * u) c M st' = u⁻¹ * w.prod * u ∧
        st'.length + d'.natAbs + ncSumAbs st' < R ∧
        collapseStep d' st' = none := by
    intro k
    induction k with
    | zero =>
      intro d st hlen hev hbud
      have hnil : st = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact ⟨d, [], hev, hbud, by rw [collapseStep]⟩
    | succ k ih =>
      intro d st hlen hev hbud
      cases hcol : collapseStep d st with
      | none => exact ⟨d, st, hev, hbud, hcol⟩
      | some res =>
        rcases res with ⟨d', st'⟩
        obtain ⟨hev', hlen', hbud'⟩ :=
          collapseStep_some (fun a ↦ u⁻¹ * FreeGroup.of a * u) c M d st hcol
        exact ih d' st' (by omega) (hev'.trans hev) (by omega)
  obtain ⟨d', st', hev', hbud', hnone⟩ :=
    hcollapse w.length d₀ steps (by omega) hnc_prod.symm (by omega)
  cases st' with
  | nil =>
    simp only [ncEvalSteps, List.map_nil, List.prod_nil, mul_one] at hev'
    have hx_pow : x ^ d' = h := by
      have hx_eq : x = u * c * u⁻¹ := by rw [← hux]; group
      calc x ^ d' = u * c ^ d' * u⁻¹ := by rw [hx_eq, conj_zpow]
        _ = u * (u⁻¹ * w.prod * u) * u⁻¹ := by rw [hev']
        _ = w.prod := by group
        _ = h := hw_prod
    exact hnot d' hx_pow.symm
  | cons t₁ rest' =>
    have hno := collapseStep_none d' (t₁ :: rest') hnone
    let B₀ := R * (2 * u_list.length + 1) + R * L_c.length
    have hbound : ∀ (a : α) (sgn : Bool) (ds : List ℤ),
        ds.length + 1 + (ds.map Int.natAbs).sum ≤
          (t₁ :: rest').length + ncSumAbs (t₁ :: rest') →
        FreeGroup.norm (evalAltWord (u⁻¹ * FreeGroup.of a * u) c sgn ds) ≤ B₀ := by
      intro a sgn ds hds
      have h1 := norm_evalAltWord_le (u⁻¹ * FreeGroup.of a * u) c sgn ds
      have hc_norm : FreeGroup.norm c = L_c.length := by rw [FreeGroup.norm, hc_word]
      have hmul1 : (ds.length + 1) * FreeGroup.norm (u⁻¹ * FreeGroup.of a * u) ≤
          R * (2 * u_list.length + 1) :=
        Nat.mul_le_mul (by omega) (hb_norm a)
      have hmul2 : (ds.map Int.natAbs).sum * FreeGroup.norm c ≤ R * L_c.length := by
        rw [hc_norm]; exact Nat.mul_le_mul_right L_c.length (by omega)
      dsimp only [B₀]
      omega
    obtain ⟨heval_bl, hlen_bl, hbl_p, hadj_bl⟩ :=
      buildBlocks_props hbc M B₀ (t₁ :: rest') hno hbound
    let blocks := buildBlocks (fun a ↦ u⁻¹ * FreeGroup.of a * u) c (t₁ :: rest')
    have hblocks_ne : blocks ≠ [] := by
      dsimp only [blocks]; rw [buildBlocks]; exact List.cons_ne_nil _ _
    have hM_ge : ∀ a : α, N ≤ M a := fun a ↦ by
      rw [hM_def a]; exact Nat.le_mul_of_pos_right N (Nat.one_le_pow _ B (by omega))
    have hM_diff : ∀ {a₁ a₂ : α} {ε₁ ε₂ : ℤ},
        (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
        ¬ (a₂ = a₁ ∧ ε₂ = -ε₁) →
        2 * (N : ℤ) ≤ |ε₁ * (M a₁ : ℤ) + ε₂ * (M a₂ : ℤ)| := by
      intro a₁ a₂ ε₁ ε₂ hε1 hε2 hnot_adj
      have he10 : (Fintype.equivFin α a₁ : ℕ) ≠ Fintype.card α := (Fintype.equivFin α a₁).2.ne
      have he20 : (Fintype.equivFin α a₂ : ℕ) ≠ Fintype.card α := (Fintype.equivFin α a₂).2.ne
      have hnot_e :
          ¬ ((Fintype.equivFin α a₁ : ℕ) = (Fintype.equivFin α a₂ : ℕ) ∧ ε₂ = -ε₁) := by
        rintro ⟨heq, hsgn⟩
        exact hnot_adj ⟨(he_inj heq).symm, hsgn⟩
      have hcomb := base_comb_bound (by dsimp [B]; omega : (2 * R + 3 : ℤ) ≤ (B : ℤ))
        he10 he20 hnot_e hε1 hε2 0 (by simp; omega)
      simp only [zero_mul, Int.reduceMul, add_zero] at hcomb
      have hcomb_abs : (2 : ℤ) ≤ |ε₁ * (B : ℤ) ^ (Fintype.equivFin α a₁ : ℕ) +
          ε₂ * (B : ℤ) ^ (Fintype.equivFin α a₂ : ℕ)| := by
        rw [← Int.natCast_natAbs]; exact Nat.cast_le.mpr hcomb
      have hrearr : ε₁ * (M a₁ : ℤ) + ε₂ * (M a₂ : ℤ) =
          (N : ℤ) * (ε₁ * (B : ℤ) ^ (Fintype.equivFin α a₁ : ℕ) +
            ε₂ * (B : ℤ) ^ (Fintype.equivFin α a₂ : ℕ)) := by
        rw [hM_def a₁, hM_def a₂]; dsimp only [B, N]; push_cast; ring
      rw [hrearr, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      nlinarith
    have hB₀_le : B₀ ≤ 3 * R * x.toWord.length + R := by
      dsimp only [B₀]
      have : R * (2 * u_list.length + 1) ≤ 2 * R * x.toWord.length + R := by
        have : R * (2 * u_list.length) ≤ R * (2 * x.toWord.length) :=
          Nat.mul_le_mul_left R (by omega)
        have hdist : R * (2 * u_list.length + 1) = R * (2 * u_list.length) + R := by ring
        have hdist2 : R * (2 * x.toWord.length) = 2 * R * x.toWord.length := by ring
        omega
      have : R * L_c.length ≤ R * x.toWord.length := Nat.mul_le_mul_left R hLc_len
      have hdist3 : 3 * R * x.toWord.length =
          2 * R * x.toWord.length + R * x.toWord.length := by ring
      omega
    have hN_bound : 4 * B₀ + (2 * u_list.length + h.toWord.length) + 10 ≤ N - R := by
      dsimp only [N]
      have : 2 * u_list.length ≤ 2 * R * x.toWord.length := by
        have : 1 * (2 * u_list.length) ≤ R * (2 * u_list.length) := Nat.mul_le_mul_right _ hR
        have : R * (2 * u_list.length) ≤ R * (2 * x.toWord.length) :=
          Nat.mul_le_mul_left R (by omega)
        have hdist : R * (2 * x.toWord.length) = 2 * R * x.toWord.length := by ring
        omega
      have h4B : 4 * B₀ ≤ 12 * R * x.toWord.length + 4 * R := by linarith
      have h16 : 16 * R * x.toWord.length =
          12 * R * x.toWord.length + 2 * R * x.toWord.length + 2 * R * x.toWord.length := by
        ring
      omega
    have hping := pingPong_blocks_norm_gt hc_ne hc_cyc hN_bound hM_ge hM_diff d' blocks
      hbl_p hadj_bl
      (by
        change blocks.length + (blocks.map fun bl ↦ bl.2.2.2.2.natAbs).sum ≤ _ at hlen_bl
        omega)
      hblocks_ne
    rw [heval_bl, hev', hw_prod] at hping
    have hconj_bound := norm_conj_le u h
    change FreeGroup.norm (u⁻¹ * h * u) ≤
      2 * FreeGroup.norm u + h.toWord.length at hconj_bound
    omega

end NonCommutingCase

end Papers.arxiv_1005_5569
