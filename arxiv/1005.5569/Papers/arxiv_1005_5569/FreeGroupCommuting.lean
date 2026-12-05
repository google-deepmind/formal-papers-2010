module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_1005_5569.OptimalFamilies

import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.GroupTheory.FreeGroup.CSA
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Delayed-Generation Sets and Commuting-Case Word Bounds in Free Groups

This module provides the delayed-generation sets `delayedGenSet` and reduced-word lower bounds in
the commuting generator case (`commEvalSegs_not_eq_of_lt_budget`) used to establish optimal
generator separation on finitely generated free groups (Example 24 in
`Papers.«arxiv-1005.5569».OptimalFreeGroup`).

## Main declarations

- `Papers.«arxiv-1005.5569».freeGroupStdGenSet`: standard free basis generating set `Set.range of`.
- `Papers.«arxiv-1005.5569».delayedGenSet`: delayed-generation set
  `{g, x} ∪ {x ^ M_a * of a * x ^ M_a | a : α}`.
- `Papers.«arxiv-1005.5569».commEvalSegs_not_eq_of_lt_budget`: word-length separation bound when
  the auxiliary element `x` commutes with a free generator `FreeGroup.of a₀`.

## Source correspondence

- Example 24 (`main.tex`, lines 1028–1047): supporting definitions and commuting
  case for `Papers.«arxiv-1005.5569».OptimalFreeGroup`.
-/

public section

namespace Papers.arxiv_1005_5569

open Group Metric

/-! ### Delayed-Generation Sets and Free-Group Preliminaries -/

section DelayedGenSet

/-- Standard free-basis generating set `{FreeGroup.of a | a : α}` of `FreeGroup α`. -/
def freeGroupStdGenSet (α : Type*) : Set (FreeGroup α) :=
  Set.range FreeGroup.of

/-- Delayed-generation set `{g, x} ∪ {x ^ (M a : ℤ) * FreeGroup.of a * x ^ (M a : ℤ) | a : α}`
on `FreeGroup α`. -/
def delayedGenSet {α : Type*} (g x : FreeGroup α) (M : α → ℕ) : Set (FreeGroup α) :=
  insert g ({x} ∪ Set.range (fun a ↦ x ^ (M a : ℤ) * FreeGroup.of a * x ^ (M a : ℤ)))

@[simp] theorem mem_delayedGenSet_iff {α : Type*} (y g x : FreeGroup α) (M : α → ℕ) :
    y ∈ delayedGenSet g x M ↔
      y = g ∨ y = x ∨ ∃ a : α, x ^ (M a : ℤ) * FreeGroup.of a * x ^ (M a : ℤ) = y := by
  simp only [delayedGenSet, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_range]

theorem freeGroupStdGenSet_finite (α : Type*) [Finite α] :
    (freeGroupStdGenSet α).Finite :=
  Set.finite_range _

theorem freeGroupStdGenSet_closure_eq_top (α : Type*) :
    Subgroup.closure (freeGroupStdGenSet α) = ⊤ := by
  have hmem : ∀ z : FreeGroup α, z ∈ Subgroup.closure (freeGroupStdGenSet α) := by
    intro z
    induction z using FreeGroup.induction_on with
    | one => exact Subgroup.one_mem _
    | of a => exact Subgroup.subset_closure ⟨a, rfl⟩
    | inv_of a => exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨a, rfl⟩)
    | mul u v hu hv => exact Subgroup.mul_mem _ hu hv
  exact eq_top_iff.mpr fun z _ ↦ hmem z

theorem delayedGenSet_finite {α : Type*} [Finite α] (g x : FreeGroup α) (M : α → ℕ) :
    (delayedGenSet g x M).Finite :=
  ((Set.finite_singleton _).union (Set.finite_range _)).insert _

theorem delayedGenSet_closure_eq_top {α : Type*} (g x : FreeGroup α) (M : α → ℕ) :
    Subgroup.closure (delayedGenSet g x M) = ⊤ := by
  have hx : x ∈ Subgroup.closure (delayedGenSet g x M) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Or.inl rfl))
  rw [eq_top_iff, ← freeGroupStdGenSet_closure_eq_top α, Subgroup.closure_le]
  rintro _ ⟨a, rfl⟩
  have hgen : x ^ (M a : ℤ) * FreeGroup.of a * x ^ (M a : ℤ) ∈
      Subgroup.closure (delayedGenSet g x M) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Or.inr ⟨a, rfl⟩))
  have hpow : x ^ (M a : ℤ) ∈ Subgroup.closure (delayedGenSet g x M) :=
    Subgroup.zpow_mem _ hx (M a : ℤ)
  have heq : (x ^ (M a : ℤ))⁻¹ * (x ^ (M a : ℤ) * FreeGroup.of a * x ^ (M a : ℤ)) *
      (x ^ (M a : ℤ))⁻¹ = FreeGroup.of a := by
    group
  exact heq ▸ Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hpow) hgen)
    (Subgroup.inv_mem _ hpow)

theorem mem_delayedGenSet_self {α : Type*} (g x : FreeGroup α) (M : α → ℕ) :
    g ∈ delayedGenSet g x M :=
  Set.mem_insert g _

theorem freeGroup_conj_inv_eq_self {α : Type*} (x y : FreeGroup α)
    (h : y⁻¹ * x * y = x⁻¹) : x = x⁻¹ := by
  by_cases hx : x = 1
  · simp [hx]
  · exfalso
    exact IsFreeGroup.isCommTransitive.not_isConj_inv hx
      (isConj_iff.mpr ⟨y⁻¹, by simpa using h⟩)

theorem freeGroup_zpow_eq_one_iff {α : Type*} {x : FreeGroup α} {k : ℤ} :
    x ^ k = 1 ↔ x = 1 ∨ k = 0 := by
  constructor
  · intro hk
    by_cases hx : x = 1
    · exact Or.inl hx
    · right
      by_contra hk0
      have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
      have hpow : x ^ k.natAbs = 1 ^ k.natAbs := by
        rw [one_pow]
        rcases le_or_gt 0 k with hnonneg | hneg
        · lift k to ℕ using hnonneg
          simpa using hk
        · have hk_eq : k = -(k.natAbs : ℤ) := by omega
          rw [hk_eq, zpow_neg, zpow_natCast, inv_eq_one] at hk
          exact hk
      exact hx (pow_left_injective hpos.ne' hpow)
  · rintro (rfl | rfl) <;> simp

theorem not_zpow_or_symm_freeGroup {α : Type*} {g h : FreeGroup α}
    (hgh : g ≠ h) (hghinv : g ≠ h⁻¹) :
    (∀ k : ℤ, h ≠ g ^ k) ∨ (∀ k : ℤ, g ≠ h ^ k) := by
  by_contra! hboth
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := hboth
  by_cases hg1 : g = 1
  · subst hg1; simp at hk₁; exact hgh hk₁.symm
  · have hpow : g ^ (k₁ * k₂ - 1) = 1 := by
      rw [zpow_sub, zpow_one, zpow_mul, ← hk₁, ← hk₂, mul_inv_cancel]
    have hexp : k₁ * k₂ - 1 = 0 := (freeGroup_zpow_eq_one_iff.mp hpow).resolve_left hg1
    have hprod : k₂ * k₁ = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hprod with rfl | rfl
    · have hk1 : k₁ = 1 := by linarith
      rw [hk1, zpow_one] at hk₁; exact hgh hk₁.symm
    · have hk1 : k₁ = -1 := by linarith
      rw [hk1, zpow_neg_one] at hk₁
      exact hghinv (by rw [hk₁]; exact (inv_inv g).symm)

theorem exists_non_zpow_of_card_ge_two {α : Type*} [Fintype α] (hα : 2 ≤ Fintype.card α)
    {h : FreeGroup α} (hh : h ≠ 1) :
    ∃ a₀ : α, ∀ k : ℤ, h ≠ FreeGroup.of a₀ ^ k := by
  have h1 : 1 < Fintype.card α := by omega
  obtain ⟨a₁, a₂, hne⟩ := Fintype.exists_pair_of_one_lt_card h1
  by_cases ha1 : ∀ k : ℤ, h ≠ FreeGroup.of a₁ ^ k
  · exact ⟨a₁, ha1⟩
  · push Not at ha1
    obtain ⟨k₁, hk₁⟩ := ha1
    refine ⟨a₂, fun k₂ hk₂ ↦ ?_⟩
    have heq : FreeGroup.of a₁ ^ k₁ = FreeGroup.of a₂ ^ k₂ := hk₁.symm.trans hk₂
    have hk1_zero : k₁ = 0 := (FreeGroup.eq_of_of_zpow_eq_of_zpow hne heq).1
    rw [hk1_zero, zpow_zero] at hk₁
    exact hh hk₁

/-- Sign value `1 : ℤ` for `true` and `-1 : ℤ` for `false`. -/
def sgnVal (b : Bool) : ℤ :=
  if b then 1 else -1

@[simp] theorem sgnVal_true : sgnVal true = 1 := by rfl
@[simp] theorem sgnVal_false : sgnVal false = -1 := by rfl
@[simp] theorem sgnVal_not (b : Bool) : sgnVal (!b) = -sgnVal b := by
  cases b <;> simp [sgnVal]
@[simp] theorem natAbs_sgnVal (b : Bool) : (sgnVal b).natAbs = 1 := by
  cases b <;> simp [sgnVal]

theorem sgnVal_eq_one_or_neg_one (b : Bool) : sgnVal b = 1 ∨ sgnVal b = -1 := by
  cases b <;> simp [sgnVal]

theorem norm_pow_le {α : Type*} [DecidableEq α] (x : FreeGroup α) (n : ℕ) :
    FreeGroup.norm (x ^ n) ≤ n * FreeGroup.norm x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hmul := FreeGroup.norm_mul_le (x ^ n) x
    linarith

theorem norm_zpow_le {α : Type*} [DecidableEq α] (x : FreeGroup α) (k : ℤ) :
    FreeGroup.norm (x ^ k) ≤ k.natAbs * FreeGroup.norm x := by
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk
    simpa using norm_pow_le x k
  · have hk_eq : k = -(k.natAbs : ℤ) := by omega
    rw [hk_eq, zpow_neg, zpow_natCast, FreeGroup.norm_inv_eq, Int.natAbs_neg, Int.natAbs_natCast]
    exact norm_pow_le x k.natAbs

theorem norm_conj_le {α : Type*} [DecidableEq α] (u h : FreeGroup α) :
    FreeGroup.norm (u⁻¹ * h * u) ≤ 2 * FreeGroup.norm u + FreeGroup.norm h := by
  have h1 := FreeGroup.norm_mul_le (u⁻¹ * h) u
  have h2 := FreeGroup.norm_mul_le u⁻¹ h
  rw [FreeGroup.norm_inv_eq] at h2
  omega

theorem natAbs_list_sum_le (l : List ℤ) :
    l.sum.natAbs ≤ (l.map Int.natAbs).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    have h := Int.natAbs_add_le a l.sum
    omega

end DelayedGenSet

/-! ### Case 1: `x` Commutes with Some Free Generator `FreeGroup.of a₀` -/

section CommutingCase

private lemma reduce_replicate_append_of_head_ne {α : Type*} [DecidableEq α] (a₀ : α)
    (b : Bool) (n : ℕ) {L : List (α × Bool)}
    (hL : FreeGroup.reduce L = L)
    (hhead : ∀ p ∈ L.head?, p.1 ≠ a₀) :
    FreeGroup.reduce (List.replicate n (a₀, b) ++ L) = List.replicate n (a₀, b) ++ L := by
  induction n with
  | zero => simpa using hL
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, FreeGroup.reduce.cons, ih]
    cases n with
    | zero =>
      cases L with
      | nil => simp
      | cons p L' =>
        have hp : p.1 ≠ a₀ := hhead p rfl
        simp [Ne.symm hp]
    | succ n =>
      simp [List.replicate_succ]

private def altGenWord {α : Type*} [DecidableEq α] (a₀ : α) (E₀ : ℤ)
    (segs : List (α × Bool × ℤ)) : List (α × Bool) :=
  (FreeGroup.of a₀ ^ E₀).toWord ++
    segs.flatMap (fun t ↦ (t.1, t.2.1) :: (FreeGroup.of a₀ ^ t.2.2).toWord)

private lemma mk_altGenWord {α : Type*} [DecidableEq α] (a₀ : α) (E₀ : ℤ)
    (segs : List (α × Bool × ℤ)) :
    FreeGroup.mk (altGenWord a₀ E₀ segs) =
      (FreeGroup.of a₀ ^ E₀) *
        (segs.map (fun t ↦ FreeGroup.mk [(t.1, t.2.1)] * FreeGroup.of a₀ ^ t.2.2)).prod := by
  induction segs generalizing E₀ with
  | nil => simp only [altGenWord, List.flatMap_nil, List.append_nil, List.map_nil,
      List.prod_nil, mul_one, FreeGroup.mk_toWord]
  | cons t segs ih =>
    rcases t with ⟨a, sgn, E₁⟩
    simp only [altGenWord, List.flatMap_cons, List.map_cons, List.prod_cons]
    rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord]
    have hcons : FreeGroup.mk ((a, sgn) :: (FreeGroup.of a₀ ^ E₁).toWord ++
        segs.flatMap (fun t ↦ (t.1, t.2.1) :: (FreeGroup.of a₀ ^ t.2.2).toWord)) =
        FreeGroup.mk [(a, sgn)] * FreeGroup.mk (altGenWord a₀ E₁ segs) := by
      rw [← FreeGroup.mul_mk]
      rfl
    rw [hcons, ih E₁]
    simp only [mul_assoc]

private lemma reduce_altGenWord {α : Type*} [DecidableEq α] (a₀ : α) (E₀ : ℤ)
    (segs : List (α × Bool × ℤ))
    (hne_a : ∀ t ∈ segs, t.1 ≠ a₀)
    (hne_E : ∀ t ∈ segs.dropLast, t.2.2 ≠ 0) :
    FreeGroup.reduce (altGenWord a₀ E₀ segs) = altGenWord a₀ E₀ segs := by
  induction segs generalizing E₀ with
  | nil =>
    simp only [altGenWord, List.flatMap_nil, List.append_nil, FreeGroup.reduce_toWord]
  | cons t segs ih =>
    rcases t with ⟨a, sgn, E₁⟩
    have ha : a ≠ a₀ := hne_a (a, sgn, E₁) List.mem_cons_self
    have hE0 : (FreeGroup.of a₀ ^ E₀).toWord = List.replicate E₀.natAbs (a₀, decide (0 ≤ E₀)) :=
      FreeGroup.toWord_of_zpow a₀ E₀
    cases segs with
    | nil =>
      have h1 : FreeGroup.reduce ((a, sgn) :: (FreeGroup.of a₀ ^ E₁).toWord) =
          (a, sgn) :: (FreeGroup.of a₀ ^ E₁).toWord := by
        rw [FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
        cases hE1 : (FreeGroup.of a₀ ^ E₁).toWord with
        | nil => rfl
        | cons p tl =>
          have hp0 : p ∈ (FreeGroup.of a₀ ^ E₁).toWord := hE1 ▸ List.mem_cons_self
          rw [FreeGroup.toWord_of_zpow, List.mem_replicate] at hp0
          have hp_eq : p.1 = a₀ := congrArg Prod.fst hp0.2
          simp [hp_eq, ha]
      simp only [altGenWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, hE0]
      exact reduce_replicate_append_of_head_ne a₀ (decide (0 ≤ E₀)) E₀.natAbs h1
        (fun p hp ↦ by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
          subst hp; exact ha)
    | cons t₂ segs' =>
      have hE₁ : E₁ ≠ 0 := hne_E (a, sgn, E₁) List.mem_cons_self
      have hne_a' : ∀ u ∈ t₂ :: segs', u.1 ≠ a₀ :=
        fun u hu ↦ hne_a u (List.mem_cons_of_mem _ hu)
      have hne_E' : ∀ u ∈ (t₂ :: segs').dropLast, u.2.2 ≠ 0 :=
        fun u hu ↦ hne_E u (List.mem_cons_of_mem _ hu)
      have ih_eq := ih E₁ hne_a' hne_E'
      have htail_head : ∀ p ∈ (altGenWord a₀ E₁ (t₂ :: segs')).head?, p.1 = a₀ := by
        intro p hp
        have hpos : 0 < E₁.natAbs := Int.natAbs_pos.mpr hE₁
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        simp only [altGenWord, FreeGroup.toWord_of_zpow, hk, List.replicate_succ,
          List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hp
        subst hp; rfl
      have hstep : FreeGroup.reduce ((a, sgn) :: altGenWord a₀ E₁ (t₂ :: segs')) =
          (a, sgn) :: altGenWord a₀ E₁ (t₂ :: segs') := by
        rw [FreeGroup.reduce.cons, ih_eq]
        cases hW : altGenWord a₀ E₁ (t₂ :: segs') with
        | nil => rfl
        | cons p tl =>
          have hp0 : p.1 = a₀ := htail_head p (by simp [hW])
          simp [hp0, ha]
      simp only [altGenWord, List.flatMap_cons]
      rw [hE0]
      exact reduce_replicate_append_of_head_ne a₀ (decide (0 ≤ E₀)) E₀.natAbs hstep
        (fun p hp ↦ by
          simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hp
          subst hp; exact ha)

private lemma norm_mk_altGenWord_ge {α : Type*} [DecidableEq α] (a₀ : α) (E₀ : ℤ)
    (segs : List (α × Bool × ℤ))
    (hne_a : ∀ t ∈ segs, t.1 ≠ a₀)
    (hne_E : ∀ t ∈ segs.dropLast, t.2.2 ≠ 0) :
    E₀.natAbs ≤ FreeGroup.norm (FreeGroup.mk (altGenWord a₀ E₀ segs)) := by
  rw [FreeGroup.norm, FreeGroup.toWord_mk, reduce_altGenWord a₀ E₀ segs hne_a hne_E]
  simp [altGenWord]

/-- Product in `FreeGroup α` evaluated from a list of commuting-case word segments. -/
def commEvalSegs {α : Type*} (a₀ : α) (m₀ : ℤ) (M : α → ℕ)
    (c₀ d₀ : ℤ) (segs : List (α × Bool × ℤ × ℤ)) : FreeGroup α :=
  (FreeGroup.of a₀ ^ (c₀ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₀ * m₀)) *
    (segs.map fun t ↦
      (FreeGroup.of a₀ ^ (sgnVal t.2.1 * m₀ * (M t.1 : ℤ)) *
        FreeGroup.mk [(t.1, t.2.1)] *
        FreeGroup.of a₀ ^ (sgnVal t.2.1 * m₀ * (M t.1 : ℤ))) *
      FreeGroup.of a₀ ^ (t.2.2.1 * (2 * m₀ * (M a₀ : ℤ) + 1) + t.2.2.2 * m₀)).prod

/-- Total generator-word budget consumed by a list of commuting-case segments. -/
def commBudget {α : Type*} (c₀ d₀ : ℤ) (segs : List (α × Bool × ℤ × ℤ)) : ℕ :=
  c₀.natAbs + d₀.natAbs + (segs.map fun t ↦ t.2.2.1.natAbs + t.2.2.2.natAbs).sum

private lemma commEvalSegs_append {α : Type*} (a₀ : α) (m₀ : ℤ) (M : α → ℕ)
    (c₁ d₁ : ℤ) (segs₁ : List (α × Bool × ℤ × ℤ))
    (c₂ d₂ : ℤ) (segs₂ : List (α × Bool × ℤ × ℤ)) :
    ∃ (segs : List (α × Bool × ℤ × ℤ)),
      commEvalSegs a₀ m₀ M c₁ d₁ segs₁ * commEvalSegs a₀ m₀ M c₂ d₂ segs₂ =
        commEvalSegs a₀ m₀ M (if segs₁ = [] then c₁ + c₂ else c₁)
          (if segs₁ = [] then d₁ + d₂ else d₁) segs ∧
      segs.length = segs₁.length + segs₂.length ∧
      ((∀ t ∈ segs, t.1 ≠ a₀) ↔ (∀ t ∈ segs₁, t.1 ≠ a₀) ∧ (∀ t ∈ segs₂, t.1 ≠ a₀)) ∧
      commBudget (if segs₁ = [] then c₁ + c₂ else c₁)
        (if segs₁ = [] then d₁ + d₂ else d₁) segs ≤
        commBudget c₁ d₁ segs₁ + commBudget c₂ d₂ segs₂ := by
  induction segs₁ using List.reverseRecOn with
  | nil =>
    refine ⟨segs₂, ?_, by simp, by simp, ?_⟩
    · simp only [commEvalSegs, List.map_nil, List.prod_nil, mul_one, ↓reduceIte]
      rw [← mul_assoc, ← zpow_add]
      congr 2; ring
    · simp only [↓reduceIte, commBudget, List.map_nil, List.sum_nil, add_zero]
      have hc : (c₁ + c₂).natAbs ≤ c₁.natAbs + c₂.natAbs := Int.natAbs_add_le c₁ c₂
      have hd : (d₁ + d₂).natAbs ≤ d₁.natAbs + d₂.natAbs := Int.natAbs_add_le d₁ d₂
      omega
  | append_singleton segs₁ last ih =>
    rcases last with ⟨a, sgn, c, d⟩
    let last' : α × Bool × ℤ × ℤ := (a, sgn, c + c₂, d + d₂)
    refine ⟨segs₁ ++ (last' :: segs₂), ?_, by simp [last']; omega, ?_, ?_⟩
    · have hne : segs₁ ++ [(a, sgn, c, d)] ≠ [] := by simp
      have hmid :
          FreeGroup.of a₀ ^ (c * (2 * m₀ * (M a₀ : ℤ) + 1) + d * m₀) *
            FreeGroup.of a₀ ^ (c₂ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₂ * m₀) =
          FreeGroup.of a₀ ^ ((c + c₂) * (2 * m₀ * (M a₀ : ℤ) + 1) + (d + d₂) * m₀) := by
        rw [← zpow_add]; congr 1; ring
      simp only [hne, ↓reduceIte, commEvalSegs, List.map_append, List.prod_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, last']
      calc _ = (FreeGroup.of a₀ ^ (c₁ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₁ * m₀) *
            (segs₁.map fun t ↦
              (FreeGroup.of a₀ ^ (sgnVal t.2.1 * m₀ * (M t.1 : ℤ)) *
                FreeGroup.mk [(t.1, t.2.1)] *
                FreeGroup.of a₀ ^ (sgnVal t.2.1 * m₀ * (M t.1 : ℤ))) *
              FreeGroup.of a₀ ^ (t.2.2.1 * (2 * m₀ * (M a₀ : ℤ) + 1) + t.2.2.2 * m₀)).prod) *
            ((FreeGroup.of a₀ ^ (sgnVal sgn * m₀ * (M a : ℤ)) * FreeGroup.mk [(a, sgn)] *
              FreeGroup.of a₀ ^ (sgnVal sgn * m₀ * (M a : ℤ))) *
              (FreeGroup.of a₀ ^ (c * (2 * m₀ * (M a₀ : ℤ) + 1) + d * m₀) *
                FreeGroup.of a₀ ^ (c₂ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₂ * m₀)) *
              (segs₂.map fun t ↦
                (FreeGroup.of a₀ ^ (sgnVal t.2.1 * m₀ * (M t.1 : ℤ)) *
                  FreeGroup.mk [(t.1, t.2.1)] *
                  FreeGroup.of a₀ ^ (sgnVal t.2.1 * m₀ * (M t.1 : ℤ))) *
                FreeGroup.of a₀ ^ (t.2.2.1 * (2 * m₀ * (M a₀ : ℤ) + 1) + t.2.2.2 * m₀)).prod) := by
              simp only [mul_assoc]
        _ = _ := by rw [hmid]; simp only [mul_assoc]
    · simp only [last', List.mem_append, List.mem_cons, List.mem_nil_iff, or_false]
      constructor
      · intro h
        refine ⟨?_, fun t ht ↦ h t (Or.inr (Or.inr ht))⟩
        rintro t (ht | rfl)
        · exact h t (Or.inl ht)
        · exact h (a, sgn, c + c₂, d + d₂) (Or.inr (Or.inl rfl))
      · rintro ⟨h1, h2⟩ t (ht | rfl | ht)
        · exact h1 t (Or.inl ht)
        · exact h1 (a, sgn, c, d) (Or.inr rfl)
        · exact h2 t ht
    · have hne : segs₁ ++ [(a, sgn, c, d)] ≠ [] := by simp
      simp only [hne, ↓reduceIte, commBudget, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, last']
      have hc : (c + c₂).natAbs ≤ c.natAbs + c₂.natAbs := Int.natAbs_add_le c c₂
      have hd : (d + d₂).natAbs ≤ d.natAbs + d₂.natAbs := Int.natAbs_add_le d d₂
      omega

theorem word_to_commEvalSegs {α : Type*} (a₀ : α) (m₀ : ℤ) (M : α → ℕ)
    {g x : FreeGroup α} (hg : ∃ mg : ℤ, g = FreeGroup.of a₀ ^ mg ∧ (mg = 0 ∨ mg = m₀))
    (hx : x = FreeGroup.of a₀ ^ m₀)
    (w : List (FreeGroup α)) (hw : ∀ s ∈ w, s ∈ symmUnit (delayedGenSet g x M)) :
    ∃ (c₀ d₀ : ℤ) (segs : List (α × Bool × ℤ × ℤ)),
      w.prod = commEvalSegs a₀ m₀ M c₀ d₀ segs ∧
      segs.length ≤ w.length ∧
      (∀ t ∈ segs, t.1 ≠ a₀) ∧
      commBudget c₀ d₀ segs ≤ w.length := by
  induction w with
  | nil =>
    exact ⟨0, 0, [], by simp [commEvalSegs], by simp, by simp, by simp [commBudget]⟩
  | cons s w ih =>
    obtain ⟨c₂, d₂, segs₂, hprod₂, hlen₂, hne₂, hbud₂⟩ :=
      ih (fun y hy ↦ hw y (List.mem_cons_of_mem s hy))
    have hstep : ∃ (c₁ d₁ : ℤ) (segs₁ : List (α × Bool × ℤ × ℤ)),
        s = commEvalSegs a₀ m₀ M c₁ d₁ segs₁ ∧
        segs₁.length ≤ 1 ∧
        (∀ t ∈ segs₁, t.1 ≠ a₀) ∧
        commBudget c₁ d₁ segs₁ ≤ 1 := by
      rcases mem_symmUnit_iff.mp (hw s List.mem_cons_self) with hs | hinv | rfl
      · simp only [delayedGenSet, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_range] at hs
        rcases hs with rfl | rfl | ⟨a, rfl⟩
        · obtain ⟨mg, rfl, hmg⟩ := hg
          rcases hmg with rfl | rfl
          · exact ⟨0, 0, [], by simp [commEvalSegs], by simp, by simp, by simp [commBudget]⟩
          · refine ⟨0, 1, [], ?_, by simp, by simp, by simp [commBudget]⟩
            simp [commEvalSegs]
        · refine ⟨0, 1, [], ?_, by simp, by simp, by simp [commBudget]⟩
          simp [commEvalSegs, hx]
        · by_cases ha : a = a₀
          · subst ha
            refine ⟨1, 0, [], ?_, by simp, by simp, by simp [commBudget]⟩
            simp only [commEvalSegs, List.map_nil, List.prod_nil, mul_one, hx, ← zpow_mul]
            calc FreeGroup.of a ^ (m₀ * (M a : ℤ)) * FreeGroup.of a *
                  FreeGroup.of a ^ (m₀ * (M a : ℤ))
                = FreeGroup.of a ^ (m₀ * (M a : ℤ)) * FreeGroup.of a ^ (1 : ℤ) *
                    FreeGroup.of a ^ (m₀ * (M a : ℤ)) := by rw [zpow_one]
              _ = FreeGroup.of a ^ (1 * (2 * m₀ * (M a : ℤ) + 1) + 0 * m₀) := by
                    rw [← zpow_add, ← zpow_add]; congr 1; ring
          · refine ⟨0, 0, [(a, true, 0, 0)], ?_, by simp, by simpa using ha,
              by simp [commBudget]⟩
            simp only [commEvalSegs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
              mul_one, zpow_zero, one_mul, sgnVal_true, zero_mul, add_zero, hx, ← zpow_mul]
            rfl
      · simp only [delayedGenSet, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_range] at hinv
        have hs_eq : s = s⁻¹⁻¹ := (inv_inv s).symm
        rw [hs_eq]
        rcases hinv with h1 | h1 | ⟨a, h1⟩
        · rw [h1]
          obtain ⟨mg, rfl, hmg⟩ := hg
          rcases hmg with rfl | rfl
          · exact ⟨0, 0, [], by simp [commEvalSegs], by simp, by simp, by simp [commBudget]⟩
          · refine ⟨0, -1, [], ?_, by simp, by simp, by simp [commBudget]⟩
            simp [commEvalSegs, zpow_neg]
        · rw [h1]
          refine ⟨0, -1, [], ?_, by simp, by simp, by simp [commBudget]⟩
          simp [commEvalSegs, hx, zpow_neg]
        · rw [← h1]
          by_cases ha : a = a₀
          · subst ha
            refine ⟨-1, 0, [], ?_, by simp, by simp, by simp [commBudget]⟩
            simp only [commEvalSegs, List.map_nil, List.prod_nil, mul_one, hx, ← zpow_mul]
            calc (FreeGroup.of a ^ (m₀ * (M a : ℤ)) * FreeGroup.of a *
                  FreeGroup.of a ^ (m₀ * (M a : ℤ)))⁻¹
                = (FreeGroup.of a ^ (m₀ * (M a : ℤ)))⁻¹ * (FreeGroup.of a)⁻¹ *
                    (FreeGroup.of a ^ (m₀ * (M a : ℤ)))⁻¹ := by
                    simp only [mul_inv_rev, mul_assoc]
              _ = FreeGroup.of a ^ (-(m₀ * (M a : ℤ))) * FreeGroup.of a ^ (-1 : ℤ) *
                    FreeGroup.of a ^ (-(m₀ * (M a : ℤ))) := by rw [← zpow_neg, zpow_neg_one]
              _ = FreeGroup.of a ^ (-1 * (2 * m₀ * (M a : ℤ) + 1) + 0 * m₀) := by
                    rw [← zpow_add, ← zpow_add]; congr 1; ring
          · refine ⟨0, 0, [(a, false, 0, 0)], ?_, by simp, by simpa using ha,
              by simp [commBudget]⟩
            have hinv_a : (FreeGroup.of a)⁻¹ = FreeGroup.mk [(a, false)] :=
              FreeGroup.inv_mk_singleton (a, true)
            simp only [commEvalSegs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
              mul_one, zpow_zero, one_mul, sgnVal_false, neg_one_mul, zero_mul, add_zero, hx,
              mul_inv_rev, ← zpow_mul, ← zpow_neg, mul_assoc]
            rw [hinv_a]
      · exact ⟨0, 0, [], by simp [commEvalSegs], by simp, by simp, by simp [commBudget]⟩
    obtain ⟨c₁, d₁, segs₁, hprod₁, hlen₁, hne₁, hbud₁⟩ := hstep
    obtain ⟨segs, hmerge, hlen_m, hne_iff, hbud_m⟩ :=
      commEvalSegs_append a₀ m₀ M c₁ d₁ segs₁ c₂ d₂ segs₂
    refine ⟨if segs₁ = [] then c₁ + c₂ else c₁, if segs₁ = [] then d₁ + d₂ else d₁, segs,
      ?_, ?_, hne_iff.mpr ⟨hne₁, hne₂⟩, ?_⟩
    · rw [List.prod_cons, hprod₁, hprod₂, hmerge]
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]; omega

private lemma pow_dom_bound {B : ℤ} {m : ℕ} (hB : 1 ≤ B) {x y : ℤ} {ex ey : ℕ}
    (hx : ex < m) (hy : ey < m) :
    |x * B ^ ex + y * B ^ ey| ≤ (|x| + |y|) * B ^ (m - 1) := by
  have h1 : B ^ ex ≤ B ^ (m - 1) := pow_le_pow_right₀ hB (by omega)
  have h2 : B ^ ey ≤ B ^ (m - 1) := pow_le_pow_right₀ hB (by omega)
  have t := abs_add_le (x * B ^ ex) (y * B ^ ey)
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (by linarith : (0 : ℤ) ≤ B) ex),
    abs_of_nonneg (pow_nonneg (by linarith : (0 : ℤ) ≤ B) ey)] at t
  have hx' : |x| * B ^ ex ≤ |x| * B ^ (m - 1) := mul_le_mul_of_nonneg_left h1 (abs_nonneg x)
  have hy' : |y| * B ^ ey ≤ |y| * B ^ (m - 1) := mul_le_mul_of_nonneg_left h2 (abs_nonneg y)
  linarith

private lemma pow_lead_ge {B : ℤ} {m : ℕ} (hB : 1 ≤ B) (hm : 1 ≤ m) (c : ℤ) :
    |c| * B * B ^ (m - 1) ≤ |c * B ^ m| := by
  have hpow : B ^ m = B * B ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith : (0 : ℤ) ≤ B) m), hpow, mul_assoc]

theorem base_comb_bound {B R c d : ℤ} {e₁ e₂ e₀ : ℕ}
    (hB : 2 * R + 3 ≤ B)
    (he10 : e₁ ≠ e₀) (he20 : e₂ ≠ e₀)
    (hnot_cancel : ¬ (e₁ = e₂ ∧ d = -c))
    (hc_sgn : c = 1 ∨ c = -1) (hd_sgn : d = 1 ∨ d = -1) :
    ∀ k : ℤ, k.natAbs < R →
      2 ≤ (c * B ^ e₁ + d * B ^ e₂ + 2 * k * B ^ e₀).natAbs := by
  intro k hk
  have hk_abs : |k| < R := by rwa [← Int.natCast_natAbs]
  have hR_pos : (1 : ℤ) ≤ R := by linarith [Int.natCast_nonneg k.natAbs]
  have hB1 : (1 : ℤ) ≤ B := by omega
  have hc1 : |c| = 1 := by rcases hc_sgn with rfl | rfl <;> simp
  have hd1 : |d| = 1 := by rcases hd_sgn with rfl | rfl <;> simp
  by_cases he12 : e₁ = e₂
  · subst he12
    have hcd : d = c := by
      rcases hc_sgn with rfl | rfl <;> rcases hd_sgn with rfl | rfl <;> simp_all
    rw [hcd]
    have heq : c * B ^ e₁ + c * B ^ e₁ + 2 * k * B ^ e₀ = 2 * (c * B ^ e₁ + k * B ^ e₀) := by ring
    rw [heq, Int.natAbs_mul]
    suffices h1 : 1 ≤ (c * B ^ e₁ + k * B ^ e₀).natAbs by
      change 2 ≤ 2 * (c * B ^ e₁ + k * B ^ e₀).natAbs
      omega
    by_cases hgt : e₀ < e₁
    · have hdom : |k * B ^ e₀| ≤ |k| * B ^ (e₁ - 1) := by
        simpa only [zero_mul, add_zero, abs_zero] using
          pow_dom_bound hB1 hgt (by omega : 0 < e₁) (x := k) (y := 0)
      have hlead : B * B ^ (e₁ - 1) ≤ |c * B ^ e₁| := by
        simpa [hc1] using pow_lead_ge hB1 (by omega : 1 ≤ e₁) c
      have htri := abs_sub_abs_le_abs_add (c * B ^ e₁) (k * B ^ e₀)
      have hBm : (1 : ℤ) ≤ B ^ (e₁ - 1) := one_le_pow₀ hB1
      have hmul : (|k| + 1) * B ^ (e₁ - 1) ≤ B * B ^ (e₁ - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hge1 : (1 : ℤ) ≤ |c * B ^ e₁ + k * B ^ e₀| := by linarith
      rw [← Int.natCast_natAbs] at hge1; exact Int.ofNat_le.mp hge1
    · have hlt : e₁ < e₀ := lt_of_le_of_ne (not_lt.mp hgt) he10
      by_cases hk0 : k = 0
      · subst hk0; simp only [zero_mul, add_zero, Int.natAbs_mul, Int.natAbs_pow]
        rcases hc_sgn with rfl | rfl <;>
          simp only [Int.natAbs_one, Int.reduceNeg, Int.natAbs_neg, one_mul] <;>
          exact Nat.one_le_pow e₁ B.natAbs (Int.natAbs_pos.mpr (by omega))
      · have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
        have hdom : |c * B ^ e₁| ≤ 1 * B ^ (e₀ - 1) := by
          simpa only [zero_mul, add_zero, abs_zero, hc1] using
            pow_dom_bound hB1 hlt (by omega : 0 < e₀) (x := c) (y := 0)
        have hlead := pow_lead_ge hB1 (by omega : 1 ≤ e₀) k
        have htri := abs_sub_abs_le_abs_add (k * B ^ e₀) (c * B ^ e₁)
        have hBm : (1 : ℤ) ≤ B ^ (e₀ - 1) := one_le_pow₀ hB1
        have hkB : 1 * B ≤ |k| * B := mul_le_mul_of_nonneg_right hk1 (by linarith)
        have hmul : (1 + 1) * B ^ (e₀ - 1) ≤ |k| * B * B ^ (e₀ - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have hge1 : (1 : ℤ) ≤ |c * B ^ e₁ + k * B ^ e₀| := by rw [add_comm]; linarith
        rw [← Int.natCast_natAbs] at hge1; exact Int.ofNat_le.mp hge1
  · let m := max e₁ (max e₂ e₀)
    by_cases hm1 : m = e₁
    · have he2 : e₂ < e₁ :=
        lt_of_le_of_ne (hm1 ▸ le_trans (le_max_left _ _) (le_max_right _ _)) (Ne.symm he12)
      have he0 : e₀ < e₁ :=
        lt_of_le_of_ne (hm1 ▸ le_trans (le_max_right _ _) (le_max_right _ _)) he10.symm
      have hdom := pow_dom_bound hB1 he2 he0 (x := d) (y := 2 * k)
      have hlead : B * B ^ (e₁ - 1) ≤ |c * B ^ e₁| := by
        simpa [hc1] using pow_lead_ge hB1 (by omega : 1 ≤ e₁) c
      have htri : |c * B ^ e₁ + d * B ^ e₂ + 2 * k * B ^ e₀| ≥
          |c * B ^ e₁| - |d * B ^ e₂ + 2 * k * B ^ e₀| := by
        rw [add_assoc]; exact abs_sub_abs_le_abs_add _ _
      have hk2 : |2 * k| = 2 * |k| := by rw [abs_mul, abs_of_pos (by omega)]
      have hBm : (1 : ℤ) ≤ B ^ (e₁ - 1) := one_le_pow₀ hB1
      have hmul : (|d| + |2 * k| + 2) * B ^ (e₁ - 1) ≤ B * B ^ (e₁ - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hge2 : (2 : ℤ) ≤ |c * B ^ e₁ + d * B ^ e₂ + 2 * k * B ^ e₀| := by linarith
      rw [← Int.natCast_natAbs] at hge2; exact Int.ofNat_le.mp hge2
    · by_cases hm2 : m = e₂
      · have he1 : e₁ < e₂ := lt_of_le_of_ne (hm2 ▸ le_max_left _ _) he12
        have he0 : e₀ < e₂ :=
          lt_of_le_of_ne (hm2 ▸ le_trans (le_max_right _ _) (le_max_right _ _)) he20.symm
        have hdom := pow_dom_bound hB1 he1 he0 (x := c) (y := 2 * k)
        have hlead : B * B ^ (e₂ - 1) ≤ |d * B ^ e₂| := by
          simpa [hd1] using pow_lead_ge hB1 (by omega : 1 ≤ e₂) d
        have htri : |c * B ^ e₁ + d * B ^ e₂ + 2 * k * B ^ e₀| ≥
            |d * B ^ e₂| - |c * B ^ e₁ + 2 * k * B ^ e₀| := by
          have : c * B ^ e₁ + d * B ^ e₂ + 2 * k * B ^ e₀ =
              d * B ^ e₂ + (c * B ^ e₁ + 2 * k * B ^ e₀) := by ring
          rw [this]; exact abs_sub_abs_le_abs_add _ _
        have hk2 : |2 * k| = 2 * |k| := by rw [abs_mul, abs_of_pos (by omega)]
        have hBm : (1 : ℤ) ≤ B ^ (e₂ - 1) := one_le_pow₀ hB1
        have hmul : (|c| + |2 * k| + 2) * B ^ (e₂ - 1) ≤ B * B ^ (e₂ - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have hge2 : (2 : ℤ) ≤ |c * B ^ e₁ + d * B ^ e₂ + 2 * k * B ^ e₀| := by linarith
        rw [← Int.natCast_natAbs] at hge2; exact Int.ofNat_le.mp hge2
      · have hm0 : m = e₀ := by
          rcases max_choice e₁ (max e₂ e₀) with h | h
          · exact absurd h hm1
          · rcases max_choice e₂ e₀ with h2 | h0
            · exact absurd (h.trans h2) hm2
            · exact h.trans h0
        have he1 : e₁ < e₀ := lt_of_le_of_ne (hm0 ▸ le_max_left _ _) he10
        have he2 : e₂ < e₀ :=
          lt_of_le_of_ne (hm0 ▸ le_trans (le_max_left _ _) (le_max_right _ _)) he20
        by_cases hk0 : k = 0
        · subst hk0; simp only [mul_zero, zero_mul, add_zero]
          by_cases h12 : e₂ < e₁
          · have hdom : |d * B ^ e₂| ≤ 1 * B ^ (e₁ - 1) := by
              simpa only [zero_mul, add_zero, abs_zero, hd1] using
                pow_dom_bound hB1 h12 (by omega : 0 < e₁) (x := d) (y := 0)
            have hlead : B * B ^ (e₁ - 1) ≤ |c * B ^ e₁| := by
              simpa [hc1] using pow_lead_ge hB1 (by omega : 1 ≤ e₁) c
            have htri := abs_sub_abs_le_abs_add (c * B ^ e₁) (d * B ^ e₂)
            have hBm : (1 : ℤ) ≤ B ^ (e₁ - 1) := one_le_pow₀ hB1
            have hmul : (1 + 2) * B ^ (e₁ - 1) ≤ B * B ^ (e₁ - 1) :=
              mul_le_mul_of_nonneg_right (by linarith) (by linarith)
            have hge2 : (2 : ℤ) ≤ |c * B ^ e₁ + d * B ^ e₂| := by linarith
            rw [← Int.natCast_natAbs] at hge2; exact Int.ofNat_le.mp hge2
          · have h21 : e₁ < e₂ := lt_of_le_of_ne (not_lt.mp h12) he12
            have hdom : |c * B ^ e₁| ≤ 1 * B ^ (e₂ - 1) := by
              simpa only [zero_mul, add_zero, abs_zero, hc1] using
                pow_dom_bound hB1 h21 (by omega : 0 < e₂) (x := c) (y := 0)
            have hlead : B * B ^ (e₂ - 1) ≤ |d * B ^ e₂| := by
              simpa [hd1] using pow_lead_ge hB1 (by omega : 1 ≤ e₂) d
            have htri := abs_sub_abs_le_abs_add (d * B ^ e₂) (c * B ^ e₁)
            have hBm : (1 : ℤ) ≤ B ^ (e₂ - 1) := one_le_pow₀ hB1
            have hmul : (1 + 2) * B ^ (e₂ - 1) ≤ B * B ^ (e₂ - 1) :=
              mul_le_mul_of_nonneg_right (by linarith) (by linarith)
            have hge2 : (2 : ℤ) ≤ |c * B ^ e₁ + d * B ^ e₂| := by rw [add_comm]; linarith
            rw [← Int.natCast_natAbs] at hge2; exact Int.ofNat_le.mp hge2
        · have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
          have hdom := pow_dom_bound hB1 he1 he2 (x := c) (y := d)
          have hk2 : |2 * k| = 2 * |k| := by rw [abs_mul, abs_of_pos (by omega)]
          have hlead : 2 * (|k| * B) * B ^ (e₀ - 1) ≤ |2 * k * B ^ e₀| := by
            have h := pow_lead_ge hB1 (by omega : 1 ≤ e₀) (2 * k)
            rw [hk2] at h
            simpa only [mul_assoc] using h
          have htri := abs_sub_abs_le_abs_add (2 * k * B ^ e₀) (c * B ^ e₁ + d * B ^ e₂)
          have hBm : (1 : ℤ) ≤ B ^ (e₀ - 1) := one_le_pow₀ hB1
          have hkB : 1 * B ≤ |k| * B := mul_le_mul_of_nonneg_right hk1 (by linarith)
          have hmul : (|c| + |d| + 2) * B ^ (e₀ - 1) ≤ 2 * (|k| * B) * B ^ (e₀ - 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          have hge2 : (2 : ℤ) ≤ |c * B ^ e₁ + d * B ^ e₂ + 2 * k * B ^ e₀| := by
            rw [add_comm (c * B ^ e₁ + d * B ^ e₂)]; linarith
          rw [← Int.natCast_natAbs] at hge2; exact Int.ofNat_le.mp hge2

private lemma base_comb_single_bound {B R c : ℤ} {e₁ e₀ : ℕ}
    (hB : 2 * R + 3 ≤ B) (he10 : e₁ ≠ e₀)
    (hc_sgn : c = 1 ∨ c = -1) :
    ∀ k : ℤ, k.natAbs < R → 1 ≤ (c * B ^ e₁ + 2 * k * B ^ e₀).natAbs := by
  intro k hk
  have hk_abs : |k| < R := by rwa [← Int.natCast_natAbs]
  have hR_pos : (1 : ℤ) ≤ R := by linarith [Int.natCast_nonneg k.natAbs]
  have hB1 : (1 : ℤ) ≤ B := by omega
  have hc1 : |c| = 1 := by rcases hc_sgn with rfl | rfl <;> simp
  by_cases hgt : e₀ < e₁
  · have hdom : |2 * k * B ^ e₀| ≤ |2 * k| * B ^ (e₁ - 1) := by
      simpa only [zero_mul, add_zero, abs_zero] using
        pow_dom_bound hB1 hgt (by omega : 0 < e₁) (x := 2 * k) (y := 0)
    have hlead : B * B ^ (e₁ - 1) ≤ |c * B ^ e₁| := by
      simpa [hc1] using pow_lead_ge hB1 (by omega : 1 ≤ e₁) c
    have htri := abs_sub_abs_le_abs_add (c * B ^ e₁) (2 * k * B ^ e₀)
    have hk2 : |2 * k| = 2 * |k| := by rw [abs_mul, abs_of_pos (by omega)]
    have hBm : (1 : ℤ) ≤ B ^ (e₁ - 1) := one_le_pow₀ hB1
    have hmul : (|2 * k| + 1) * B ^ (e₁ - 1) ≤ B * B ^ (e₁ - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hge1 : (1 : ℤ) ≤ |c * B ^ e₁ + 2 * k * B ^ e₀| := by linarith
    rw [← Int.natCast_natAbs] at hge1; exact Int.ofNat_le.mp hge1
  · have hlt : e₁ < e₀ := lt_of_le_of_ne (not_lt.mp hgt) he10
    by_cases hk0 : k = 0
    · subst hk0; simp only [mul_zero, zero_mul, add_zero, Int.natAbs_mul, Int.natAbs_pow]
      rcases hc_sgn with rfl | rfl <;>
        simp only [Int.natAbs_one, Int.reduceNeg, Int.natAbs_neg, one_mul] <;>
        exact Nat.one_le_pow e₁ B.natAbs (Int.natAbs_pos.mpr (by omega))
    · have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      have hdom : |c * B ^ e₁| ≤ 1 * B ^ (e₀ - 1) := by
        simpa only [zero_mul, add_zero, abs_zero, hc1] using
          pow_dom_bound hB1 hlt (by omega : 0 < e₀) (x := c) (y := 0)
      have hk2 : |2 * k| = 2 * |k| := by rw [abs_mul, abs_of_pos (by omega)]
      have hlead : 2 * (|k| * B) * B ^ (e₀ - 1) ≤ |2 * k * B ^ e₀| := by
        have h := pow_lead_ge hB1 (by omega : 1 ≤ e₀) (2 * k)
        rw [hk2] at h
        simpa only [mul_assoc] using h
      have htri := abs_sub_abs_le_abs_add (2 * k * B ^ e₀) (c * B ^ e₁)
      have hBm : (1 : ℤ) ≤ B ^ (e₀ - 1) := one_le_pow₀ hB1
      have hkB : 1 * B ≤ |k| * B := mul_le_mul_of_nonneg_right hk1 (by linarith)
      have hmul : (1 + 1) * B ^ (e₀ - 1) ≤ 2 * (|k| * B) * B ^ (e₀ - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hge1 : (1 : ℤ) ≤ |c * B ^ e₁ + 2 * k * B ^ e₀| := by rw [add_comm]; linarith
      rw [← Int.natCast_natAbs] at hge1; exact Int.ofNat_le.mp hge1

private def commCollapseStep {α : Type*} [DecidableEq α] (a₀ : α) (m₀ : ℤ) (M : α → ℕ)
    (c₀ d₀ : ℤ) : List (α × Bool × ℤ × ℤ) → Option (ℤ × ℤ × List (α × Bool × ℤ × ℤ))
  | [] => none
  | [_] => none
  | (a₁, sgn₁, c₁, d₁) :: (a₂, sgn₂, c₂, d₂) :: rest =>
    let E₁ := sgnVal sgn₁ * m₀ * (M a₁ : ℤ) +
      (c₁ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₁ * m₀) + sgnVal sgn₂ * m₀ * (M a₂ : ℤ)
    if a₂ = a₁ ∧ sgn₂ = !sgn₁ ∧ E₁ = 0 then
      some (c₀ + c₂, d₀ + d₂, rest)
    else
      match commCollapseStep a₀ m₀ M c₁ d₁ ((a₂, sgn₂, c₂, d₂) :: rest) with
      | none => none
      | some (c'₁, d'₁, rest') => some (c₀, d₀, (a₁, sgn₁, c'₁, d'₁) :: rest')

private lemma commCollapseStep_some {α : Type*} [DecidableEq α] (a₀ : α) (m₀ : ℤ) (M : α → ℕ)
    (c₀ d₀ : ℤ) (segs : List (α × Bool × ℤ × ℤ))
    {c'₀ d'₀ : ℤ} {segs' : List (α × Bool × ℤ × ℤ)}
    (h : commCollapseStep a₀ m₀ M c₀ d₀ segs = some (c'₀, d'₀, segs')) :
    commEvalSegs a₀ m₀ M c'₀ d'₀ segs' = commEvalSegs a₀ m₀ M c₀ d₀ segs ∧
    segs'.length < segs.length ∧
    ((∀ t ∈ segs, t.1 ≠ a₀) → (∀ t ∈ segs', t.1 ≠ a₀)) ∧
    commBudget c'₀ d'₀ segs' ≤ commBudget c₀ d₀ segs := by
  induction segs generalizing c₀ d₀ c'₀ d'₀ segs' with
  | nil => simp [commCollapseStep] at h
  | cons t₁ segs ih =>
    cases segs with
    | nil => simp [commCollapseStep] at h
    | cons t₂ rest =>
      rcases t₁ with ⟨a₁, sgn₁, c₁, d₁⟩
      rcases t₂ with ⟨a₂, sgn₂, c₂, d₂⟩
      dsimp only [commCollapseStep] at h
      split_ifs at h with hcond
      · rcases hcond with ⟨rfl, rfl, hE⟩
        obtain ⟨rfl, rfl, rfl⟩ : c₀ + c₂ = c'₀ ∧ d₀ + d₂ = d'₀ ∧ rest = segs' := by
          simpa using h
        refine ⟨?_, by simp,
          fun hne t ht ↦ hne t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)), ?_⟩
        · simp only [commEvalSegs, List.map_cons, List.prod_cons]
          have hpair :
              ((FreeGroup.of a₀ ^ (sgnVal sgn₁ * m₀ * (M a₂ : ℤ)) * FreeGroup.mk [(a₂, sgn₁)] *
                FreeGroup.of a₀ ^ (sgnVal sgn₁ * m₀ * (M a₂ : ℤ))) *
                FreeGroup.of a₀ ^ (c₁ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₁ * m₀)) *
              ((FreeGroup.of a₀ ^ (sgnVal (!sgn₁) * m₀ * (M a₂ : ℤ)) * FreeGroup.mk [(a₂, !sgn₁)] *
                FreeGroup.of a₀ ^ (sgnVal (!sgn₁) * m₀ * (M a₂ : ℤ))) *
                FreeGroup.of a₀ ^ (c₂ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₂ * m₀)) =
              FreeGroup.of a₀ ^ (c₂ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₂ * m₀) := by
            have hmid :
                FreeGroup.of a₀ ^ (sgnVal sgn₁ * m₀ * (M a₂ : ℤ)) *
                FreeGroup.of a₀ ^ (c₁ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₁ * m₀) *
                FreeGroup.of a₀ ^ (sgnVal (!sgn₁) * m₀ * (M a₂ : ℤ)) = 1 := by
              rw [← zpow_add, ← zpow_add, hE, zpow_zero]
            have hmk : FreeGroup.mk [(a₂, sgn₁)] * FreeGroup.mk [(a₂, !sgn₁)] = 1 := by
              rw [← FreeGroup.inv_mk_singleton (a₂, sgn₁), mul_inv_cancel]
            have houter :
                FreeGroup.of a₀ ^ (sgnVal sgn₁ * m₀ * (M a₂ : ℤ)) *
                FreeGroup.of a₀ ^ (sgnVal (!sgn₁) * m₀ * (M a₂ : ℤ)) = 1 := by
              rw [← zpow_add, sgnVal_not]
              have hz : sgnVal sgn₁ * m₀ * (M a₂ : ℤ) + -sgnVal sgn₁ * m₀ * (M a₂ : ℤ) = 0 := by
                ring
              rw [hz, zpow_zero]
            calc _ = FreeGroup.of a₀ ^ (sgnVal sgn₁ * m₀ * (M a₂ : ℤ)) *
                  (FreeGroup.mk [(a₂, sgn₁)] *
                    (FreeGroup.of a₀ ^ (sgnVal sgn₁ * m₀ * (M a₂ : ℤ)) *
                      FreeGroup.of a₀ ^ (c₁ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₁ * m₀) *
                      FreeGroup.of a₀ ^ (sgnVal (!sgn₁) * m₀ * (M a₂ : ℤ))) *
                    FreeGroup.mk [(a₂, !sgn₁)]) *
                  FreeGroup.of a₀ ^ (sgnVal (!sgn₁) * m₀ * (M a₂ : ℤ)) *
                  FreeGroup.of a₀ ^ (c₂ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₂ * m₀) := by
                    simp only [mul_assoc]
              _ = (FreeGroup.of a₀ ^ (sgnVal sgn₁ * m₀ * (M a₂ : ℤ)) *
                  FreeGroup.of a₀ ^ (sgnVal (!sgn₁) * m₀ * (M a₂ : ℤ))) *
                  FreeGroup.of a₀ ^ (c₂ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₂ * m₀) := by
                    rw [hmid, mul_one, hmk, mul_one]
              _ = _ := by rw [houter, one_mul]
          calc FreeGroup.of a₀ ^ ((c₀ + c₂) * (2 * m₀ * (M a₀ : ℤ) + 1) + (d₀ + d₂) * m₀) * _
              = FreeGroup.of a₀ ^ (c₀ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₀ * m₀) *
                  FreeGroup.of a₀ ^ (c₂ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₂ * m₀) * _ := by
                rw [← zpow_add]; congr 2; ring
            _ = FreeGroup.of a₀ ^ (c₀ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₀ * m₀) *
                  (((FreeGroup.of a₀ ^ (sgnVal sgn₁ * m₀ * (M a₂ : ℤ)) * FreeGroup.mk [(a₂, sgn₁)] *
                    FreeGroup.of a₀ ^ (sgnVal sgn₁ * m₀ * (M a₂ : ℤ))) *
                    FreeGroup.of a₀ ^ (c₁ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₁ * m₀)) *
                  ((FreeGroup.of a₀ ^ (sgnVal (!sgn₁) * m₀ * (M a₂ : ℤ)) *
                    FreeGroup.mk [(a₂, !sgn₁)] *
                    FreeGroup.of a₀ ^ (sgnVal (!sgn₁) * m₀ * (M a₂ : ℤ))) *
                    FreeGroup.of a₀ ^ (c₂ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₂ * m₀))) * _ := by
                rw [hpair]
            _ = _ := by simp only [mul_assoc]
        · simp only [commBudget, List.map_cons, List.sum_cons]
          have hc : (c₀ + c₂).natAbs ≤ c₀.natAbs + c₂.natAbs := Int.natAbs_add_le c₀ c₂
          have hd : (d₀ + d₂).natAbs ≤ d₀.natAbs + d₂.natAbs := Int.natAbs_add_le d₀ d₂
          omega
      · cases hrec : commCollapseStep a₀ m₀ M c₁ d₁ ((a₂, sgn₂, c₂, d₂) :: rest) with
        | none => rw [hrec] at h; simp at h
        | some res =>
          rw [hrec] at h
          dsimp only at h
          rcases res with ⟨c'₁, d'₁, rest'⟩
          obtain ⟨rfl, rfl, rfl⟩ :
              c₀ = c'₀ ∧ d₀ = d'₀ ∧ (a₁, sgn₁, c'₁, d'₁) :: rest' = segs' := by
            simpa using h
          obtain ⟨heval, hlen, hne_imp, hbud⟩ := ih c₁ d₁ hrec
          refine ⟨?_, ?_, ?_, ?_⟩
          · have hsplit : ∀ (x₁ y₁ : ℤ) (l : List (α × Bool × ℤ × ℤ)),
                commEvalSegs a₀ m₀ M c₀ d₀ ((a₁, sgn₁, x₁, y₁) :: l) =
                (FreeGroup.of a₀ ^ (c₀ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₀ * m₀) *
                  (FreeGroup.of a₀ ^ (sgnVal sgn₁ * m₀ * (M a₁ : ℤ)) * FreeGroup.mk [(a₁, sgn₁)] *
                    FreeGroup.of a₀ ^ (sgnVal sgn₁ * m₀ * (M a₁ : ℤ)))) *
                commEvalSegs a₀ m₀ M x₁ y₁ l := fun x₁ y₁ l ↦ by
              simp [commEvalSegs, mul_assoc]
            rw [hsplit c'₁ d'₁ rest', hsplit c₁ d₁ ((a₂, sgn₂, c₂, d₂) :: rest), heval]
          · simp only [List.length_cons] at hlen ⊢
            omega
          · intro hne t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hne (a₁, sgn₁, c₁, d₁) List.mem_cons_self
            · exact hne_imp (fun u hu ↦ hne u (List.mem_cons_of_mem _ hu)) t ht'
          · simp only [commBudget, List.map_cons, List.sum_cons] at hbud ⊢
            omega

private def commNoCollapse {α : Type*} (a₀ : α) (m₀ : ℤ) (M : α → ℕ) :
    List (α × Bool × ℤ × ℤ) → Prop
  | [] => True
  | [_] => True
  | (a₁, sgn₁, c₁, d₁) :: (a₂, sgn₂, c₂, d₂) :: rest =>
    ¬ (a₂ = a₁ ∧ sgn₂ = !sgn₁ ∧
      sgnVal sgn₁ * m₀ * (M a₁ : ℤ) + (c₁ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₁ * m₀) +
        sgnVal sgn₂ * m₀ * (M a₂ : ℤ) = 0) ∧
      commNoCollapse a₀ m₀ M ((a₂, sgn₂, c₂, d₂) :: rest)

private lemma commCollapseStep_none {α : Type*} [DecidableEq α] (a₀ : α) (m₀ : ℤ) (M : α → ℕ)
    (c₀ d₀ : ℤ) (segs : List (α × Bool × ℤ × ℤ))
    (h : commCollapseStep a₀ m₀ M c₀ d₀ segs = none) :
    commNoCollapse a₀ m₀ M segs := by
  induction segs generalizing c₀ d₀ with
  | nil => trivial
  | cons t₁ segs ih =>
    cases segs with
    | nil => trivial
    | cons t₂ rest =>
      rcases t₁ with ⟨a₁, sgn₁, c₁, d₁⟩
      rcases t₂ with ⟨a₂, sgn₂, c₂, d₂⟩
      dsimp only [commCollapseStep] at h
      split_ifs at h with hcond
      · cases hrec : commCollapseStep a₀ m₀ M c₁ d₁ ((a₂, sgn₂, c₂, d₂) :: rest) with
        | none => exact ⟨hcond, ih c₁ d₁ hrec⟩
        | some _ => rw [hrec] at h; simp at h

private def segsToAlt {α : Type*} (a₀ : α) (m₀ : ℤ) (M : α → ℕ) :
    List (α × Bool × ℤ × ℤ) → List (α × Bool × ℤ)
  | [] => []
  | [(a₁, sgn₁, c₁, d₁)] =>
    [(a₁, sgn₁, sgnVal sgn₁ * m₀ * (M a₁ : ℤ) + (c₁ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₁ * m₀))]
  | (a₁, sgn₁, c₁, d₁) :: (a₂, sgn₂, c₂, d₂) :: rest =>
    (a₁, sgn₁, sgnVal sgn₁ * m₀ * (M a₁ : ℤ) + (c₁ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₁ * m₀) +
      sgnVal sgn₂ * m₀ * (M a₂ : ℤ)) :: segsToAlt a₀ m₀ M ((a₂, sgn₂, c₂, d₂) :: rest)

private lemma commEvalSegs_eq_mk_altGenWord {α : Type*} [DecidableEq α] (a₀ : α) (m₀ : ℤ)
    (M : α → ℕ) (c₀ d₀ : ℤ) (t₁ : α × Bool × ℤ × ℤ) (rest : List (α × Bool × ℤ × ℤ)) :
    commEvalSegs a₀ m₀ M c₀ d₀ (t₁ :: rest) =
      FreeGroup.mk (altGenWord a₀
        ((c₀ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₀ * m₀) + sgnVal t₁.2.1 * m₀ * (M t₁.1 : ℤ))
        (segsToAlt a₀ m₀ M (t₁ :: rest))) := by
  induction rest generalizing c₀ d₀ t₁ with
  | nil =>
    rcases t₁ with ⟨a₁, sgn₁, c₁, d₁⟩
    rw [mk_altGenWord]
    simp only [segsToAlt, commEvalSegs, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, zpow_add, mul_assoc]
  | cons t₂ rest ih =>
    rcases t₁ with ⟨a₁, sgn₁, c₁, d₁⟩
    rcases t₂ with ⟨a₂, sgn₂, c₂, d₂⟩
    rw [mk_altGenWord]
    simp only [segsToAlt, List.map_cons, List.prod_cons]
    have ih' := ih c₁ d₁ (a₂, sgn₂, c₂, d₂)
    rw [mk_altGenWord] at ih'
    have hsplit : commEvalSegs a₀ m₀ M c₀ d₀ ((a₁, sgn₁, c₁, d₁) :: (a₂, sgn₂, c₂, d₂) :: rest) =
        (FreeGroup.of a₀ ^ (c₀ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₀ * m₀) *
          (FreeGroup.of a₀ ^ (sgnVal sgn₁ * m₀ * (M a₁ : ℤ)) * FreeGroup.mk [(a₁, sgn₁)] *
            FreeGroup.of a₀ ^ (sgnVal sgn₁ * m₀ * (M a₁ : ℤ)))) *
        commEvalSegs a₀ m₀ M c₁ d₁ ((a₂, sgn₂, c₂, d₂) :: rest) := by
      simp [commEvalSegs, mul_assoc]
    rw [hsplit, ih']
    simp only [zpow_add, mul_assoc]

private lemma segsToAlt_mem_ne {α : Type*} (a₀ : α) (m₀ : ℤ) (M : α → ℕ)
    (segs : List (α × Bool × ℤ × ℤ)) (hne : ∀ t ∈ segs, t.1 ≠ a₀) :
    ∀ u ∈ segsToAlt a₀ m₀ M segs, u.1 ≠ a₀ := by
  induction segs with
  | nil => simp [segsToAlt]
  | cons t₁ segs ih =>
    cases segs with
    | nil =>
      rcases t₁ with ⟨a₁, sgn₁, c₁, d₁⟩
      simpa [segsToAlt] using hne
    | cons t₂ rest =>
      rcases t₁ with ⟨a₁, sgn₁, c₁, d₁⟩
      rcases t₂ with ⟨a₂, sgn₂, c₂, d₂⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hne _ List.mem_cons_self
      · exact ih (fun t ht ↦ hne t (List.mem_cons_of_mem _ ht)) u hu'

private lemma abs_m_mul_linear_ge {m₀ N : ℤ} (S : ℤ) {d c R : ℤ} (hm : 1 ≤ |m₀|) (hN : 0 ≤ N)
    (hd : |d| < R) (hc : |c| < R) :
    N * |S| - 2 * R + 2 ≤ |m₀ * (N * S + d) + c| := by
  have t1 := abs_sub_abs_le_abs_add (m₀ * (N * S + d)) c
  have t2 := abs_sub_abs_le_abs_add (N * S) d
  rw [abs_mul, abs_of_nonneg hN] at t2
  rw [abs_mul] at t1
  have hinner : N * |S| - (R - 1) ≤ |N * S + d| := by linarith
  have hmul : 1 * |N * S + d| ≤ |m₀| * |N * S + d| :=
    mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  linarith

theorem commEvalSegs_not_eq_of_lt_budget {α : Type*} [DecidableEq α]
    {a₀ : α} {m₀ : ℤ} {R N B : ℕ} {x h : FreeGroup α}
    (hm₀ : m₀ ≠ 0) (hx : x = FreeGroup.of a₀ ^ m₀) (hnot : ∀ k : ℤ, h ≠ x ^ k)
    (hB : 2 * R + 3 ≤ (B : ℤ))
    (hN : 3 * R + h.toWord.length + 2 ≤ N)
    (e : α → ℕ) (he_inj : Function.Injective e)
    (M : α → ℕ) (hM : ∀ a : α, M a = N * B ^ e a) :
    ∀ (n : ℕ) (c₀ d₀ : ℤ) (segs : List (α × Bool × ℤ × ℤ)),
      segs.length ≤ n → (∀ t ∈ segs, t.1 ≠ a₀) → commBudget c₀ d₀ segs < R →
      commEvalSegs a₀ m₀ M c₀ d₀ segs ≠ h := by
  intro n
  have hm_abs : (1 : ℤ) ≤ |m₀| := Int.one_le_abs hm₀
  induction n with
  | zero =>
    intro c₀ d₀ segs hlen _ hbud heq
    have hnil : segs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp only [commEvalSegs, List.map_nil, List.prod_nil, mul_one] at heq
    by_cases hc0 : c₀ = 0
    · subst hc0
      simp only [zero_mul, zero_add] at heq
      exact hnot d₀ (heq.symm.trans (by rw [hx, ← zpow_mul, mul_comm]))
    · have hc_abs : (1 : ℤ) ≤ |c₀| := Int.one_le_abs hc0
      simp only [commBudget, List.map_nil, List.sum_nil, add_zero] at hbud
      have hd_lt : |d₀| < R := by
        rw [← Int.natCast_natAbs]; exact Nat.cast_lt.mpr (by omega)
      have hc_lt : |c₀| < R := by
        rw [← Int.natCast_natAbs]; exact Nat.cast_lt.mpr (by omega)
      have hrearr : c₀ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₀ * m₀ =
          m₀ * ((M a₀ : ℤ) * (2 * c₀) + d₀) + c₀ := by ring
      have hMa0 : (N : ℤ) ≤ (M a₀ : ℤ) := by
        rw [hM a₀]
        exact Int.ofNat_le.mpr (Nat.le_mul_of_pos_right N (Nat.one_le_pow _ B (by omega)))
      have h2c : (2 : ℤ) ≤ |2 * c₀| := by rw [abs_mul, abs_of_pos (by omega)]; linarith
      have hlin := abs_m_mul_linear_ge (2 * c₀)
        hm_abs (by positivity : (0 : ℤ) ≤ M a₀) hd_lt hc_lt
      have hprod : 2 * (N : ℤ) ≤ (M a₀ : ℤ) * |2 * c₀| := by nlinarith
      have htot_ge : (h.toWord.length : ℤ) + 1 ≤ |c₀ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₀ * m₀| := by
        rw [hrearr]; linarith
      have hnorm : FreeGroup.norm (FreeGroup.of a₀ ^ (c₀ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₀ * m₀)) =
          (c₀ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₀ * m₀).natAbs := FreeGroup.norm_of_zpow _ _
      rw [heq] at hnorm
      change h.toWord.length = _ at hnorm
      have hnorm_z : (h.toWord.length : ℤ) = |c₀ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₀ * m₀| := by
        rw [← Int.natCast_natAbs, ← hnorm]
      omega
  | succ n ih =>
    intro c₀ d₀ segs hlen hne hbud heq
    cases hcol : commCollapseStep a₀ m₀ M c₀ d₀ segs with
    | some res =>
      rcases res with ⟨c'₀, d'₀, segs'⟩
      obtain ⟨heval', hlen', hne', hbud'⟩ := commCollapseStep_some a₀ m₀ M c₀ d₀ segs hcol
      exact ih c'₀ d'₀ segs' (by omega) (hne' hne) (by omega) (heval'.trans heq)
    | none =>
      have hno := commCollapseStep_none a₀ m₀ M c₀ d₀ segs hcol
      cases segs with
      | nil => exact ih c₀ d₀ [] (by simp) hne hbud heq
      | cons t₁ rest =>
        rw [commEvalSegs_eq_mk_altGenWord] at heq
        let E₀ := (c₀ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₀ * m₀) + sgnVal t₁.2.1 * m₀ * (M t₁.1 : ℤ)
        have hne_alt := segsToAlt_mem_ne a₀ m₀ M (t₁ :: rest) hne
        have hne_drop : ∀ u ∈ (segsToAlt a₀ m₀ M (t₁ :: rest)).dropLast, u.2.2 ≠ 0 := by
          suffices hgen : ∀ l : List (α × Bool × ℤ × ℤ),
              (∀ t ∈ l, t.1 ≠ a₀) → commNoCollapse a₀ m₀ M l → commBudget 0 0 l < R →
              ∀ u ∈ (segsToAlt a₀ m₀ M l).dropLast, u.2.2 ≠ 0 by
            refine hgen (t₁ :: rest) hne hno ?_
            simp only [commBudget, Int.natAbs_zero, zero_add] at hbud ⊢; omega
          intro l hne_l hno_l hbud_l
          induction l with
          | nil => simp [segsToAlt]
          | cons s₁ l ih_l =>
            cases l with
            | nil => simp [segsToAlt]
            | cons s₂ rest_l =>
              rcases s₁ with ⟨a₁, sgn₁, c₁, d₁⟩
              rcases s₂ with ⟨a₂, sgn₂, c₂, d₂⟩
              have hne_nil : segsToAlt a₀ m₀ M ((a₂, sgn₂, c₂, d₂) :: rest_l) ≠ [] := by
                cases rest_l <;> simp [segsToAlt]
              simp only [segsToAlt, List.dropLast_cons_of_ne_nil hne_nil, List.mem_cons]
              rintro u (hu | hu)
              · subst hu
                obtain ⟨hnot_c, _⟩ := hno_l
                by_cases hpair : a₂ = a₁ ∧ sgn₂ = !sgn₁
                · intro hE0; exact hnot_c ⟨hpair.1, hpair.2, hE0⟩
                · intro hE0
                  have he10 : e a₁ ≠ e a₀ := fun h ↦ hne_l _ List.mem_cons_self (he_inj h)
                  have he20 : e a₂ ≠ e a₀ :=
                    fun h ↦ hne_l _ (List.mem_cons_of_mem _ List.mem_cons_self) (he_inj h)
                  have hnot_e : ¬ (e a₁ = e a₂ ∧ sgnVal sgn₂ = -sgnVal sgn₁) := by
                    rintro ⟨he12, hsgn12⟩
                    apply hpair
                    refine ⟨(he_inj he12).symm, ?_⟩
                    cases sgn₁ <;> cases sgn₂ <;> simp at hsgn12 ⊢
                  have hc1_lt : c₁.natAbs < R := by
                    simp only [commBudget, List.map_cons, List.sum_cons] at hbud_l; omega
                  have hd1_lt : d₁.natAbs < R := by
                    simp only [commBudget, List.map_cons, List.sum_cons] at hbud_l; omega
                  have hcomb := base_comb_bound hB he10 he20 hnot_e
                    (sgnVal_eq_one_or_neg_one sgn₁) (sgnVal_eq_one_or_neg_one sgn₂) c₁
                    (Nat.cast_lt.mpr hc1_lt)
                  let S := sgnVal sgn₁ * (B : ℤ) ^ e a₁ +
                    sgnVal sgn₂ * (B : ℤ) ^ e a₂ + 2 * c₁ * (B : ℤ) ^ e a₀
                  have hrearr : sgnVal sgn₁ * m₀ * (M a₁ : ℤ) +
                      (c₁ * (2 * m₀ * (M a₀ : ℤ) + 1) + d₁ * m₀) +
                      sgnVal sgn₂ * m₀ * (M a₂ : ℤ) = m₀ * ((N : ℤ) * S + d₁) + c₁ := by
                    dsimp only [S]; rw [hM a₁, hM a₂, hM a₀]; push_cast; ring
                  rw [hrearr] at hE0
                  have hS_abs : (2 : ℤ) ≤ |S| := by
                    rw [← Int.natCast_natAbs]; exact Nat.cast_le.mpr hcomb
                  have hlin := abs_m_mul_linear_ge S hm_abs (by positivity : (0 : ℤ) ≤ N)
                    (by rw [← Int.natCast_natAbs]; exact Nat.cast_lt.mpr hd1_lt)
                    (by rw [← Int.natCast_natAbs]; exact Nat.cast_lt.mpr hc1_lt)
                  have hNS : 2 * (N : ℤ) ≤ (N : ℤ) * |S| := by nlinarith
                  dsimp only at hE0
                  rw [hE0, abs_zero] at hlin
                  omega
              · refine ih_l (fun t ht ↦ hne_l t (List.mem_cons_of_mem _ ht)) hno_l.2 ?_ u hu
                simp only [commBudget, List.map_cons, List.sum_cons] at hbud_l ⊢; omega
        have hnorm_ge :=
          norm_mk_altGenWord_ge a₀ E₀ (segsToAlt a₀ m₀ M (t₁ :: rest)) hne_alt hne_drop
        rw [heq] at hnorm_ge
        change E₀.natAbs ≤ h.toWord.length at hnorm_ge
        have he10 : e t₁.1 ≠ e a₀ := fun h ↦ hne t₁ List.mem_cons_self (he_inj h)
        have hc0_lt : c₀.natAbs < R := by
          simp only [commBudget, List.map_cons, List.sum_cons] at hbud; omega
        have hd0_lt : d₀.natAbs < R := by
          simp only [commBudget, List.map_cons, List.sum_cons] at hbud; omega
        have hcomb := base_comb_single_bound hB he10
          (sgnVal_eq_one_or_neg_one t₁.2.1) c₀ (Nat.cast_lt.mpr hc0_lt)
        let S₀ := sgnVal t₁.2.1 * (B : ℤ) ^ e t₁.1 + 2 * c₀ * (B : ℤ) ^ e a₀
        have hrearr : E₀ = m₀ * ((N : ℤ) * S₀ + d₀) + c₀ := by
          dsimp only [E₀, S₀]; rw [hM t₁.1, hM a₀]; push_cast; ring
        have hS0_abs : (1 : ℤ) ≤ |S₀| := by
          rw [← Int.natCast_natAbs]; exact Nat.cast_le.mpr hcomb
        have hlin := abs_m_mul_linear_ge S₀ hm_abs (by positivity : (0 : ℤ) ≤ N)
          (by rw [← Int.natCast_natAbs]; exact Nat.cast_lt.mpr hd0_lt)
          (by rw [← Int.natCast_natAbs]; exact Nat.cast_lt.mpr hc0_lt)
        have hNS : (N : ℤ) ≤ (N : ℤ) * |S₀| := by nlinarith
        have hE0_abs : (N : ℤ) - 2 * R + 2 ≤ |E₀| := by rw [hrearr]; linarith
        rw [← Int.natCast_natAbs] at hE0_abs
        omega

end CommutingCase

end Papers.arxiv_1005_5569

end
