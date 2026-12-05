module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_1005_5569.ExponentialGrowth
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Papers.arxiv_1005_5569.FreeGroupTreeBijection
import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.Data.List.CommonPrefix

/-!
# Rough Isometry Between Cayley Graphs of `F₂` and `F₄`

This module formalizes the positive rough-isometry existence claim in Example 10 of Andreas
Lochmann's *"Shared Rough and Quasi-Isometries of Groups"* (`arXiv:1005.5569v1`, `main.tex`,
lines 409–416) under standard Lean axioms.

Equipping `FreeGroup (Fin 2)` with the finite generating set
`finTwoCubeGenFinset = {a^{±1}, a^{±2}, a^{±3}, b^{±1}, b^{±2}, b^{±3}}` and `FreeGroup (Fin 4)`
with its standard generating set `FreeGroup.stdGenFinset (Fin 4)`, we prove that the resulting
word-metric Cayley graphs are roughly isometric:

1. Decomposing reduced words of `FreeGroup (Fin 2)` into maximal monochromatic runs shows that
   `Group.wordLength (finTwoCubeGenFinset : Set _) g` equals the sum of `⌈L / 3⌉` over runs.
2. Words that are either `1` or whose final run has length divisible by `3` are `1`-dense in
   `(FreeGroup (Fin 2), finTwoCubeGenFinset)` and correspond to the `(4, 7)`-regular rooted tree
   `Tree47 = Option (Fin 4 × List (Fin 7))` with additive metric distortion at most `2`.
3. Composing with the `1`-distorting bijection `tree47EquivFreeGroupFinFour : Tree47 ≃ FreeGroup 4`
   from `Papers.«arxiv-1005.5569».FreeGroupTreeBijection` yields an explicit `5`-isometry between
   the two Cayley word-metric spaces.

## Main declarations

- `Papers.«arxiv-1005.5569».finTwoCubeGenFinset`,
  `Papers.«arxiv-1005.5569».finTwoCubeGenFinset_closure_eq_top`: the `12`-element symmetric
  generating set `{a^{±1}, a^{±2}, a^{±3}, b^{±1}, b^{±2}, b^{±3}}` of `FreeGroup (Fin 2)`.
- `Papers.«arxiv-1005.5569».exists_isRoughIsometry_freeGroup_finTwo_finFour`: explicit rough
  isometry between `WithWordDist finTwoCubeGenFinset` and
  `WithWordDist (FreeGroup.stdGenFinset (Fin 4))`.
- `Papers.«arxiv-1005.5569».exists_isRoughlyIsometric_freeGroup_finTwo_finFour`: existence of
  finite generating sets of `FreeGroup (Fin 2)` and `FreeGroup (Fin 4)` whose word-metric Cayley
  graphs are roughly isometric.

## Source correspondence

- Example 10 (`main.tex`, lines 409–416):
  `finTwoCubeGenFinset`, `finTwoCubeGenFinset_closure_eq_top`,
  `exists_isRoughIsometry_freeGroup_finTwo_finFour`,
  `exists_isRoughlyIsometric_freeGroup_finTwo_finFour`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1005_5569

open Metric

/-! ### Generating Set `{a^{±1}, a^{±2}, a^{±3}, b^{±1}, b^{±2}, b^{±3}}` of `F₂` -/

/-- The `12`-element symmetric generating set `{a^{±1}, a^{±2}, a^{±3}, b^{±1}, b^{±2}, b^{±3}}`
of `FreeGroup (Fin 2)`, represented as nonempty monochromatic words of length `1`, `2`, or `3`. -/
def finTwoCubeGenFinset : Finset (FreeGroup (Fin 2)) :=
  Finset.univ.image fun p : (Fin 2 × Bool) × Fin 3 ↦
    FreeGroup.mk (List.replicate (p.2.1 + 1) p.1)

lemma finTwoCubeGenFinset_def :
    finTwoCubeGenFinset =
      Finset.univ.image (fun p : (Fin 2 × Bool) × Fin 3 ↦
        FreeGroup.mk (List.replicate (p.2.1 + 1) p.1)) := by rfl

@[simp, grind =] lemma mem_finTwoCubeGenFinset_iff {g : FreeGroup (Fin 2)} :
    g ∈ finTwoCubeGenFinset ↔
      ∃ (d : Fin 2 × Bool) (r : Fin 3), FreeGroup.mk (List.replicate (r.1 + 1) d) = g := by
  simp [finTwoCubeGenFinset_def]

/-- `finTwoCubeGenFinset` generates `FreeGroup (Fin 2)`. -/
theorem finTwoCubeGenFinset_closure_eq_top :
    Subgroup.closure (finTwoCubeGenFinset : Set (FreeGroup (Fin 2))) = ⊤ := by
  rw [eq_top_iff, ← FreeGroup.closure_stdGenFinset_eq_top (Fin 2)]
  refine Subgroup.closure_mono fun g hg ↦ ?_
  obtain ⟨i, rfl⟩ := FreeGroup.mem_stdGenFinset_iff.mp (Finset.mem_coe.mp hg)
  exact Finset.mem_coe.mpr (mem_finTwoCubeGenFinset_iff.mpr ⟨(i, true), ⟨0, by decide⟩, rfl⟩)

/-! ### Maximal Monochromatic Runs and Exact Word Length -/

section MonochromaticRuns

private abbrev Run2 := (Fin 2 × Bool) × ℕ

private def consRun (d : Fin 2 × Bool) : List Run2 → List Run2
  | [] => [(d, 0)]
  | (d', k) :: rs => if d = d' then (d', k + 1) :: rs else (d, 0) :: (d', k) :: rs

private def toRuns : List (Fin 2 × Bool) → List Run2
  | [] => []
  | d :: w => consRun d (toRuns w)

private def ofRuns (rs : List Run2) : List (Fin 2 × Bool) :=
  rs.flatMap fun p ↦ List.replicate (p.2 + 1) p.1

private def runsCost (rs : List Run2) : ℕ :=
  (rs.map fun p ↦ p.2 / 3 + 1).sum

private def IsDistinctRuns (rs : List Run2) : Prop :=
  List.IsChain (fun p q : Run2 ↦ p.1 ≠ q.1) rs

private def IsAltRuns (rs : List Run2) : Prop :=
  List.IsChain (fun p q : Run2 ↦ p.1.1 ≠ q.1.1) rs

private lemma isDistinctRuns_of_isAltRuns {rs : List Run2} (h : IsAltRuns rs) :
    IsDistinctRuns rs :=
  h.imp fun _ _ hne heq ↦ hne (congrArg Prod.fst heq)

private lemma isDistinctRuns_replace_count {d : Fin 2 × Bool} {k k' : ℕ} {rs : List Run2}
    (h : IsDistinctRuns ((d, k) :: rs)) : IsDistinctRuns ((d, k') :: rs) := by
  cases rs with
  | nil => exact List.isChain_singleton _
  | cons q rs' =>
    exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp h).1, List.IsChain.tail h⟩

private lemma isAltRuns_replace_head {d d' : Fin 2 × Bool} {k k' : ℕ} {rs : List Run2}
    (hd : d'.1 = d.1) (h : IsAltRuns ((d, k) :: rs)) : IsAltRuns ((d', k') :: rs) := by
  cases rs with
  | nil => exact List.isChain_singleton _
  | cons q rs' =>
    exact List.isChain_cons_cons.mpr ⟨hd ▸ (List.isChain_cons_cons.mp h).1, List.IsChain.tail h⟩

private lemma ofRuns_cons (d : Fin 2 × Bool) (k : ℕ) (rs : List Run2) :
    ofRuns ((d, k) :: rs) = List.replicate (k + 1) d ++ ofRuns rs := rfl

private lemma runsCost_nil : runsCost [] = 0 := rfl

private lemma runsCost_cons (d : Fin 2 × Bool) (k : ℕ) (rs : List Run2) :
    runsCost ((d, k) :: rs) = k / 3 + 1 + runsCost rs := rfl

private lemma ofRuns_consRun (d : Fin 2 × Bool) (rs : List Run2) :
    ofRuns (consRun d rs) = d :: ofRuns rs := by
  cases rs with
  | nil => rfl
  | cons p rs =>
    rcases p with ⟨d', k⟩
    by_cases h : d = d'
    · subst h; simp [consRun, ofRuns_cons, List.replicate_succ]
    · simp [consRun, h, ofRuns_cons]

private lemma ofRuns_toRuns (w : List (Fin 2 × Bool)) : ofRuns (toRuns w) = w := by
  induction w with
  | nil => rfl
  | cons d w ih => rw [toRuns, ofRuns_consRun, ih]

private lemma isDistinctRuns_toRuns (w : List (Fin 2 × Bool)) : IsDistinctRuns (toRuns w) := by
  induction w with
  | nil => exact List.isChain_nil
  | cons d w ih =>
    rw [toRuns]
    cases h : toRuns w with
    | nil => exact List.isChain_singleton _
    | cons p rs =>
      rcases p with ⟨d', k⟩
      rw [h] at ih
      by_cases heq : d = d'
      · subst heq; simp only [consRun, ↓reduceIte]; exact isDistinctRuns_replace_count ih
      · simpa [consRun, heq, IsDistinctRuns] using And.intro heq ih

private lemma head?_ofRuns (rs : List Run2) : (ofRuns rs).head? = rs.head?.map Prod.fst := by
  cases rs with
  | nil => rfl
  | cons p rs => rcases p with ⟨d, k⟩; simp [ofRuns_cons, List.replicate_succ]

private lemma toRuns_replicate_append (d : Fin 2 × Bool) (k : ℕ) (w : List (Fin 2 × Bool))
    (hhead : w.head? ≠ some d) :
    toRuns (List.replicate (k + 1) d ++ w) = (d, k) :: toRuns w := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, List.replicate_one, List.singleton_append, toRuns]
    cases hw : toRuns w with
    | nil => rfl
    | cons p rs =>
      rcases p with ⟨d', k'⟩
      have hne : d ≠ d' := fun heq ↦
        hhead (by rw [← ofRuns_toRuns w, hw, head?_ofRuns]; simp [heq])
      simp [consRun, hne]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, toRuns, ih]; simp [consRun]

private lemma toRuns_ofRuns {rs : List Run2} (h : IsDistinctRuns rs) : toRuns (ofRuns rs) = rs := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨d, k⟩
    have hhead : (ofRuns rs).head? ≠ some d := by
      cases rs with
      | nil => simp [ofRuns]
      | cons q rs' =>
        rw [head?_ofRuns]
        have hne : d ≠ q.1 := (List.isChain_cons_cons.mp h).1
        simp [hne.symm]
    rw [ofRuns_cons, toRuns_replicate_append d k (ofRuns rs) hhead, ih (List.IsChain.tail h)]

private lemma isReduced_replicate (d : Fin 2 × Bool) (n : ℕ) :
    FreeGroup.IsReduced (List.replicate n d) := by
  induction n with
  | zero => exact List.isChain_nil
  | succ n ih =>
    cases n with
    | zero => exact List.isChain_singleton _
    | succ n =>
      rw [List.replicate_succ, List.replicate_succ]
      exact List.isChain_cons_cons.mpr ⟨by simp, ih⟩

private lemma isReduced_ofRuns {rs : List Run2} (h : IsAltRuns rs) :
    FreeGroup.IsReduced (ofRuns rs) := by
  induction rs with
  | nil => exact List.isChain_nil
  | cons p rs ih =>
    rcases p with ⟨d, k⟩
    rw [ofRuns_cons]
    refine List.isChain_append.mpr ⟨isReduced_replicate d (k + 1), ih (List.IsChain.tail h), ?_⟩
    intro x hx y hy hxy
    have hxd : x = d := List.eq_of_mem_replicate (List.mem_of_getLast? (Option.mem_def.mp hx))
    cases rs with
    | nil => simp [ofRuns] at hy
    | cons q rs' =>
      rw [head?_ofRuns] at hy
      have hyq : q.1 = y := by simpa using hy
      have hne : d.1 ≠ q.1.1 := (List.isChain_cons_cons.mp h).1
      exact (hne (by simpa [hxd, ← hyq] using hxy)).elim

private lemma isAltRuns_toRuns {w : List (Fin 2 × Bool)} (hw : FreeGroup.IsReduced w) :
    IsAltRuns (toRuns w) := by
  induction w with
  | nil => exact List.isChain_nil
  | cons d w ih =>
    have ih' := ih (List.IsChain.tail hw)
    rw [toRuns]
    cases htr : toRuns w with
    | nil => exact List.isChain_singleton _
    | cons p rs =>
      rcases p with ⟨d', k'⟩
      rw [htr] at ih'
      by_cases heq : d = d'
      · subst heq; simp only [consRun, ↓reduceIte]; exact isAltRuns_replace_head rfl ih'
      · have hw_head : w.head? = some d' := by rw [← ofRuns_toRuns w, htr, head?_ofRuns]; rfl
        cases w with
        | nil => simp at hw_head
        | cons d'' w' =>
          have hd'' : d'' = d' := by simpa using hw_head
          subst hd''
          have hred_step := (List.isChain_cons_cons.mp hw).1
          have hne1 : d.1 ≠ d''.1 := fun h1 ↦ heq (Prod.ext h1 (hred_step h1))
          simpa [consRun, heq, IsAltRuns] using And.intro hne1 ih'

private lemma ofRuns_reverse (rs : List Run2) : ofRuns rs.reverse = (ofRuns rs).reverse := by
  simp only [ofRuns, List.reverse_flatMap, Function.comp_def, List.reverse_replicate]

private lemma toRuns_reverse (w : List (Fin 2 × Bool)) : toRuns w.reverse = (toRuns w).reverse := by
  have hd : IsDistinctRuns (toRuns w).reverse := by
    rw [IsDistinctRuns, List.isChain_reverse]
    exact (isDistinctRuns_toRuns w).imp fun _ _ h ↦ h.symm
  calc toRuns w.reverse
      = toRuns (ofRuns (toRuns w)).reverse := by rw [ofRuns_toRuns]
    _ = toRuns (ofRuns (toRuns w).reverse) := by rw [ofRuns_reverse]
    _ = (toRuns w).reverse := toRuns_ofRuns hd

private lemma toRuns_map_inv (w : List (Fin 2 × Bool)) :
    toRuns (w.map fun d ↦ (d.1, !d.2)) =
      (toRuns w).map fun p ↦ ((p.1.1, !p.1.2), p.2) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [List.map_cons, toRuns, ih, toRuns]
    cases toRuns w with
    | nil => rfl
    | cons p rs =>
      rcases p with ⟨d', k⟩
      have hiff : (d.1, !d.2) = (d'.1, !d'.2) ↔ d = d' := by cases d; cases d'; simp
      by_cases h : d = d'
      · subst h; simp [consRun]
      · have h' : (d.1, !d.2) ≠ (d'.1, !d'.2) := fun hc ↦ h (hiff.mp hc)
        simp [consRun, h, h']

private lemma runsCost_toRuns_invRev (w : List (Fin 2 × Bool)) :
    runsCost (toRuns (FreeGroup.invRev w)) = runsCost (toRuns w) := by
  rw [FreeGroup.invRev, toRuns_reverse, toRuns_map_inv]
  simp [runsCost, List.map_reverse, List.sum_reverse, Function.comp_def]

private def appendRuns : List Run2 → List Run2 → List Run2
  | [], rs₂ => rs₂
  | [p], [] => [p]
  | [(d₁, k₁)], (d₂, k₂) :: rs₂ =>
      if d₁ = d₂ then (d₁, k₁ + k₂ + 1) :: rs₂ else (d₁, k₁) :: (d₂, k₂) :: rs₂
  | p :: q :: rs₁, rs₂ => p :: appendRuns (q :: rs₁) rs₂

private lemma appendRuns_ind (P : List Run2 → List Run2 → Prop)
    (hnil : ∀ rs₂, P [] rs₂)
    (hsingle_nil : ∀ d₁ k₁, P [(d₁, k₁)] [])
    (hsingle_eq : ∀ d₁ k₁ k₂ rs₂, P [(d₁, k₁)] ((d₁, k₂) :: rs₂))
    (hsingle_ne : ∀ d₁ k₁ d₂ k₂ rs₂, d₁ ≠ d₂ → P [(d₁, k₁)] ((d₂, k₂) :: rs₂))
    (hcons : ∀ p q rs₁ rs₂, P (q :: rs₁) rs₂ → P (p :: q :: rs₁) rs₂)
    (rs₁ rs₂ : List Run2) : P rs₁ rs₂ := by
  induction rs₁ with
  | nil => exact hnil rs₂
  | cons p rs₁ ih =>
    cases rs₁ with
    | nil =>
      rcases p with ⟨d₁, k₁⟩
      cases rs₂ with
      | nil => exact hsingle_nil d₁ k₁
      | cons q rs₂ =>
        rcases q with ⟨d₂, k₂⟩
        by_cases h : d₁ = d₂
        · subst h; exact hsingle_eq d₁ k₁ k₂ rs₂
        · exact hsingle_ne d₁ k₁ d₂ k₂ rs₂ h
    | cons q rs₁' => exact hcons p q rs₁' rs₂ ih

private lemma ofRuns_appendRuns (rs₁ rs₂ : List Run2) :
    ofRuns (appendRuns rs₁ rs₂) = ofRuns rs₁ ++ ofRuns rs₂ := by
  refine appendRuns_ind
    (fun a b ↦ ofRuns (appendRuns a b) = ofRuns a ++ ofRuns b) ?_ ?_ ?_ ?_ ?_ rs₁ rs₂
  · intro _; rfl
  · intro d₁ k₁; simp [appendRuns, ofRuns]
  · intro d₁ k₁ k₂ rs₂
    have h1 : ofRuns [(d₁, k₁)] = List.replicate (k₁ + 1) d₁ := by simp [ofRuns]
    rw [appendRuns, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim, h1, ofRuns_cons, ofRuns_cons,
      ← List.append_assoc, ← List.replicate_add]
    congr 2; omega
  · intro d₁ k₁ d₂ k₂ rs₂ h; simp [appendRuns, h, ofRuns]
  · intro p q rs₁ rs₂ ih
    rcases p with ⟨d₁, k₁⟩
    simp only [appendRuns, ofRuns_cons, ih, List.append_assoc]

private lemma isDistinctRuns_appendRuns {rs₁ rs₂ : List Run2}
    (h₁ : IsDistinctRuns rs₁) (h₂ : IsDistinctRuns rs₂) :
    IsDistinctRuns (appendRuns rs₁ rs₂) := by
  refine appendRuns_ind
    (fun a b ↦ IsDistinctRuns a → IsDistinctRuns b → IsDistinctRuns (appendRuns a b))
    ?_ ?_ ?_ ?_ ?_ rs₁ rs₂ h₁ h₂
  · intro _ _ hb; exact hb
  · intro _ _ ha _; exact ha
  · intro d₁ k₁ k₂ rs₂ _ hb
    simp only [appendRuns, ↓reduceIte]; exact isDistinctRuns_replace_count hb
  · intro d₁ k₁ d₂ k₂ rs₂ h _ hb
    simpa [appendRuns, h, IsDistinctRuns] using And.intro h hb
  · intro p q rs₁' rs₂ ih ha hb
    have htail := ih (List.IsChain.tail ha) hb
    have hpq : p.1 ≠ q.1 := (List.isChain_cons_cons.mp ha).1
    rw [appendRuns]
    cases hq : appendRuns (q :: rs₁') rs₂ with
    | nil =>
      have hlen := congrArg List.length (ofRuns_appendRuns (q :: rs₁') rs₂)
      rw [hq] at hlen
      simp [ofRuns] at hlen
      omega
    | cons r rest =>
      have hhead : r.1 = q.1 := by
        have hhd := congrArg List.head? (ofRuns_appendRuns (q :: rs₁') rs₂)
        rw [hq, head?_ofRuns, ofRuns_cons, List.append_assoc, List.replicate_succ] at hhd
        simpa using hhd
      rw [hq] at htail
      exact List.isChain_cons_cons.mpr ⟨hhead ▸ hpq, htail⟩

private lemma toRuns_append (u v : List (Fin 2 × Bool)) :
    toRuns (u ++ v) = appendRuns (toRuns u) (toRuns v) := by
  have hd := isDistinctRuns_appendRuns (isDistinctRuns_toRuns u) (isDistinctRuns_toRuns v)
  calc toRuns (u ++ v)
      = toRuns (ofRuns (toRuns u) ++ ofRuns (toRuns v)) := by rw [ofRuns_toRuns, ofRuns_toRuns]
    _ = toRuns (ofRuns (appendRuns (toRuns u) (toRuns v))) := by rw [ofRuns_appendRuns]
    _ = appendRuns (toRuns u) (toRuns v) := toRuns_ofRuns hd

private lemma runsCost_appendRuns_bounds (rs₁ rs₂ : List Run2) :
    runsCost (appendRuns rs₁ rs₂) ≤ runsCost rs₁ + runsCost rs₂ ∧
      runsCost rs₁ + runsCost rs₂ ≤ runsCost (appendRuns rs₁ rs₂) + 1 := by
  refine appendRuns_ind
    (fun a b ↦ runsCost (appendRuns a b) ≤ runsCost a + runsCost b ∧
      runsCost a + runsCost b ≤ runsCost (appendRuns a b) + 1) ?_ ?_ ?_ ?_ ?_ rs₁ rs₂
  · intro _; simp [appendRuns, runsCost]
  · intro _ _; simp [appendRuns, runsCost]
  · intro d₁ k₁ k₂ rs₂
    rw [appendRuns, ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim, runsCost_cons, runsCost_cons,
      runsCost_cons, runsCost_nil]
    omega
  · intro d₁ k₁ d₂ k₂ rs₂ h
    rw [appendRuns, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, runsCost_cons, runsCost_cons,
      runsCost_cons, runsCost_nil]
    omega
  · intro p q rs₁' rs₂ ih
    rcases p with ⟨d₁, k₁⟩
    simp only [appendRuns, runsCost_cons]
    omega

private def runCount (g : FreeGroup (Fin 2)) : ℕ :=
  runsCost (toRuns g.toWord)

private lemma runCount_mk_ofRuns {rs : List Run2} (h : IsAltRuns rs) :
    runCount (FreeGroup.mk (ofRuns rs)) = runsCost rs := by
  have hred : FreeGroup.IsReduced (ofRuns rs) := isReduced_ofRuns h
  rw [runCount, FreeGroup.toWord_mk, hred.reduce_eq, toRuns_ofRuns (isDistinctRuns_of_isAltRuns h)]

private lemma inv_mk_replicate (d : Fin 2 × Bool) (n : ℕ) :
    (FreeGroup.mk (List.replicate n d))⁻¹ = FreeGroup.mk (List.replicate n (d.1, !d.2)) := by
  rw [FreeGroup.inv_mk, FreeGroup.invRev, List.map_replicate, List.reverse_replicate]

private lemma mem_symmUnit_finTwoCube_iff {s : FreeGroup (Fin 2)} :
    s ∈ Group.symmUnit (finTwoCubeGenFinset : Set (FreeGroup (Fin 2))) ↔
      s = 1 ∨ ∃ (d : Fin 2 × Bool) (r : Fin 3),
        FreeGroup.mk (List.replicate (r.1 + 1) d) = s := by
  rw [Group.mem_symmUnit_iff]
  constructor
  · rintro (hs | hsinv | rfl)
    · exact Or.inr (mem_finTwoCubeGenFinset_iff.mp (Finset.mem_coe.mp hs))
    · obtain ⟨d, r, hdr⟩ := mem_finTwoCubeGenFinset_iff.mp (Finset.mem_coe.mp hsinv)
      refine Or.inr ⟨(d.1, !d.2), r, ?_⟩
      rw [← inv_mk_replicate, hdr, inv_inv]
    · exact Or.inl rfl
  · rintro (rfl | ⟨d, r, rfl⟩)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Finset.mem_coe.mpr (mem_finTwoCubeGenFinset_iff.mpr ⟨d, r, rfl⟩))

private lemma wordLength_mk_replicate_le (d : Fin 2 × Bool) (k : ℕ) :
    Group.wordLength (finTwoCubeGenFinset : Set (FreeGroup (Fin 2)))
      (FreeGroup.mk (List.replicate (k + 1) d)) ≤ k / 3 + 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < 3
    · have h1 := Group.wordLength_le_one_of_mem
        (Finset.mem_coe.mpr (mem_finTwoCubeGenFinset_iff.mpr ⟨d, ⟨k, hk⟩, rfl⟩))
      change Group.wordLength (finTwoCubeGenFinset : Set (FreeGroup (Fin 2)))
        (FreeGroup.mk (List.replicate (k + 1) d)) ≤ 1 at h1
      omega
    · have hsplit : List.replicate (k + 1) d =
          List.replicate 3 d ++ List.replicate ((k - 3) + 1) d := by
        rw [← List.replicate_add]; congr 1; omega
      rw [hsplit, ← FreeGroup.mul_mk]
      have hle1 := Group.wordLength_le_one_of_mem
        (Finset.mem_coe.mpr (mem_finTwoCubeGenFinset_iff.mpr ⟨d, ⟨2, by decide⟩, rfl⟩))
      change Group.wordLength (finTwoCubeGenFinset : Set (FreeGroup (Fin 2)))
        (FreeGroup.mk (List.replicate 3 d)) ≤ 1 at hle1
      have hle2 := ih (k - 3) (by omega)
      have hmul := Group.wordLength_mul_le finTwoCubeGenFinset_closure_eq_top
        (FreeGroup.mk (List.replicate 3 d)) (FreeGroup.mk (List.replicate ((k - 3) + 1) d))
      omega

private lemma wordLength_finTwoCube_le_runCount (g : FreeGroup (Fin 2)) :
    Group.wordLength (finTwoCubeGenFinset : Set (FreeGroup (Fin 2))) g ≤ runCount g := by
  have haux : ∀ rs : List Run2,
      Group.wordLength (finTwoCubeGenFinset : Set (FreeGroup (Fin 2)))
        (FreeGroup.mk (ofRuns rs)) ≤ runsCost rs := by
    intro rs
    induction rs with
    | nil => rw [show FreeGroup.mk (ofRuns []) = (1 : FreeGroup (Fin 2)) from rfl]; simp [runsCost]
    | cons p rs ih =>
      rcases p with ⟨d, k⟩
      rw [ofRuns_cons, ← FreeGroup.mul_mk, runsCost_cons]
      have hmul := Group.wordLength_mul_le finTwoCubeGenFinset_closure_eq_top
        (FreeGroup.mk (List.replicate (k + 1) d)) (FreeGroup.mk (ofRuns rs))
      have h1 := wordLength_mk_replicate_le d k
      omega
  have hg : FreeGroup.mk (ofRuns (toRuns g.toWord)) = g := by
    rw [ofRuns_toRuns, FreeGroup.mk_toWord]
  simpa [hg, runCount] using haux (toRuns g.toWord)

private lemma runCount_mul_step_le (d : Fin 2 × Bool) (r : Fin 3) (g : FreeGroup (Fin 2)) :
    runCount (FreeGroup.mk (List.replicate (r.1 + 1) d) * g) ≤ runCount g + 1 := by
  have hrs_alt : IsAltRuns (toRuns g.toWord) :=
    isAltRuns_toRuns (FreeGroup.isReduced_toWord (x := g))
  have hg : g = FreeGroup.mk (ofRuns (toRuns g.toWord)) := by
    rw [ofRuns_toRuns, FreeGroup.mk_toWord]
  rw [hg, runCount_mk_ofRuns hrs_alt]
  cases hrs : toRuns g.toWord with
  | nil =>
    have h1 : FreeGroup.mk (List.replicate (r.1 + 1) d) * FreeGroup.mk (ofRuns []) =
        FreeGroup.mk (ofRuns [(d, r.1)]) := by simp [ofRuns]
    rw [h1, runCount_mk_ofRuns (List.isChain_singleton _), runsCost_cons, runsCost_nil]
    omega
  | cons p rs' =>
    rw [hrs] at hrs_alt
    rcases p with ⟨d', k⟩
    by_cases h1 : d'.1 ≠ d.1
    · have halt : IsAltRuns ((d, r.1) :: (d', k) :: rs') :=
        List.isChain_cons_cons.mpr ⟨h1.symm, hrs_alt⟩
      have heq : FreeGroup.mk (List.replicate (r.1 + 1) d) *
          FreeGroup.mk (ofRuns ((d', k) :: rs')) =
          FreeGroup.mk (ofRuns ((d, r.1) :: (d', k) :: rs')) := by
        rw [FreeGroup.mul_mk, ← ofRuns_cons]
      rw [heq, runCount_mk_ofRuns halt, runsCost_cons]; omega
    · have hd1 : d'.1 = d.1 := not_ne_iff.mp h1
      by_cases h2 : d'.2 = d.2
      · have hdd : d' = d := Prod.ext hd1 h2
        subst hdd
        have halt := isAltRuns_replace_head (k' := k + (r.1 + 1)) rfl hrs_alt
        have heq : FreeGroup.mk (List.replicate (r.1 + 1) d') *
            FreeGroup.mk (ofRuns ((d', k) :: rs')) =
            FreeGroup.mk (ofRuns ((d', k + (r.1 + 1)) :: rs')) := by
          rw [ofRuns_cons, ofRuns_cons, FreeGroup.mul_mk, ← List.append_assoc, ← List.replicate_add,
            show r.1 + 1 + (k + 1) = k + (r.1 + 1) + 1 by omega]
        rw [heq, runCount_mk_ofRuns halt, runsCost_cons, runsCost_cons]; omega
      · have hdd : d' = (d.1, !d.2) := by
          rcases d with ⟨i, b⟩; rcases d' with ⟨i', b'⟩; cases b <;> cases b' <;> simp_all
        subst hdd
        rw [ofRuns_cons, ← FreeGroup.mul_mk, ← mul_assoc]
        rcases lt_trichotomy (r.1 + 1) (k + 1) with hlt | heq | hgt
        · have hsub : List.replicate (k + 1) (d.1, !d.2) =
              List.replicate (r.1 + 1) (d.1, !d.2) ++
                List.replicate ((k - r.1 - 1) + 1) (d.1, !d.2) := by
            rw [← List.replicate_add]; congr 1; omega
          rw [hsub, ← FreeGroup.mul_mk, ← inv_mk_replicate, ← mul_assoc, mul_inv_cancel, one_mul,
            FreeGroup.mul_mk, ← ofRuns_cons,
            runCount_mk_ofRuns (isAltRuns_replace_head rfl hrs_alt), runsCost_cons, runsCost_cons]
          omega
        · have htail : IsAltRuns rs' := List.IsChain.tail hrs_alt
          rw [heq, ← inv_mk_replicate, mul_inv_cancel, one_mul,
            runCount_mk_ofRuns htail, runsCost_cons]
          omega
        · have hsub : List.replicate (r.1 + 1) d =
              List.replicate ((r.1 - k - 1) + 1) d ++ List.replicate (k + 1) d := by
            rw [← List.replicate_add]; congr 1; omega
          rw [hsub, ← FreeGroup.mul_mk, ← inv_mk_replicate, mul_assoc, mul_assoc,
            mul_inv_cancel_left, FreeGroup.mul_mk, ← ofRuns_cons,
            runCount_mk_ofRuns (isAltRuns_replace_head (d := (d.1, !d.2)) (d' := d) rfl hrs_alt),
            runsCost_cons, runsCost_cons]
          omega

private lemma wordLength_finTwoCube_eq_runCount (g : FreeGroup (Fin 2)) :
    Group.wordLength (finTwoCubeGenFinset : Set (FreeGroup (Fin 2))) g = runCount g := by
  refine le_antisymm (wordLength_finTwoCube_le_runCount g) ?_
  have hmem : g ∈ Submonoid.closure
      (Group.symmUnit (finTwoCubeGenFinset : Set (FreeGroup (Fin 2)))) := by
    rw [← SetLike.mem_coe, Group.submonoid_closure_symmUnit_eq_subgroup_closure,
      finTwoCubeGenFinset_closure_eq_top]
    trivial
  obtain ⟨w, hw, hwlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmem
  rw [Group.wordLength_def, ← hwlen, ← hw.2]
  have haux : ∀ w : List (FreeGroup (Fin 2)),
      (∀ s ∈ w, s ∈ Group.symmUnit (finTwoCubeGenFinset : Set (FreeGroup (Fin 2)))) →
      runCount w.prod ≤ w.length := by
    intro w
    induction w with
    | nil => intro _; simp [runCount, FreeGroup.toWord_one, toRuns, runsCost]
    | cons s w ih =>
      intro hs
      rw [List.prod_cons, List.length_cons]
      have hw' := ih fun a ha ↦ hs a (List.mem_cons_of_mem s ha)
      rcases mem_symmUnit_finTwoCube_iff.mp (hs s List.mem_cons_self) with rfl | ⟨d, r, rfl⟩
      · rw [one_mul]; omega
      · have hstep := runCount_mul_step_le d r w.prod; omega
  exact haux w hw.1

private lemma toWord_inv_mk_mul_mk {u v : List (Fin 2 × Bool)}
    (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v) :
    ((FreeGroup.mk u)⁻¹ * FreeGroup.mk v).toWord =
      FreeGroup.invRev (u.drop (List.commonPrefixLength u v)) ++
        v.drop (List.commonPrefixLength u v) := by
  induction u generalizing v with
  | nil =>
    simp [hv.reduce_eq, List.commonPrefixLength_nil_left, FreeGroup.invRev]
  | cons a u ih =>
    cases v with
    | nil =>
      simp [FreeGroup.inv_mk, hu.invRev.reduce_eq, List.commonPrefixLength_nil_right]
    | cons b v =>
      by_cases hab : a = b
      · subst hab
        have hmul : (FreeGroup.mk (a :: u))⁻¹ * FreeGroup.mk (a :: v) =
            (FreeGroup.mk u)⁻¹ * FreeGroup.mk v := by
          simp only [← List.singleton_append (l := u), ← List.singleton_append (l := v),
            ← FreeGroup.mul_mk, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        rw [hmul, List.commonPrefixLength_cons_cons, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          List.drop_succ_cons, List.drop_succ_cons]
        exact ih (List.IsChain.tail hu) (List.IsChain.tail hv)
      · have hred : FreeGroup.IsReduced (FreeGroup.invRev (a :: u) ++ b :: v) := by
          refine List.isChain_append.mpr ⟨hu.invRev, hv, fun x hx y hy hxy ↦ ?_⟩
          simp only [FreeGroup.invRev, List.map_cons, List.reverse_cons, List.getLast?_append,
            List.getLast?_singleton, Option.some_or, Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hx hy
          rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
          simp only at hxy ⊢; subst hxy
          cases a₂ <;> cases b₂ <;> simp_all
        rw [List.commonPrefixLength_cons_cons, ite_eq_right_iff.mpr fun h ↦ (hab h).elim,
          List.drop_zero, List.drop_zero, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.toWord_mk,
          hred.reduce_eq]

private lemma runsCost_add_le_two_mul_prefix_add_runCount {u v : List (Fin 2 × Bool)}
    (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v) :
    runsCost (toRuns u) + runsCost (toRuns v) ≤
      2 * runsCost (toRuns (u.take (List.commonPrefixLength u v))) +
        runCount ((FreeGroup.mk u)⁻¹ * FreeGroup.mk v) + 1 := by
  have h1 : runsCost (toRuns u) ≤
      runsCost (toRuns (u.take (List.commonPrefixLength u v))) +
        runsCost (toRuns (u.drop (List.commonPrefixLength u v))) := by
    conv_lhs => rw [← List.take_append_drop (List.commonPrefixLength u v) u]
    rw [toRuns_append]; exact (runsCost_appendRuns_bounds _ _).1
  have h2 : runsCost (toRuns v) ≤
      runsCost (toRuns (u.take (List.commonPrefixLength u v))) +
        runsCost (toRuns (v.drop (List.commonPrefixLength u v))) := by
    conv_lhs =>
      rw [← List.take_append_drop (List.commonPrefixLength u v) v,
        ← List.take_commonPrefixLength_eq u v]
    rw [toRuns_append]; exact (runsCost_appendRuns_bounds _ _).1
  have h3 : runsCost (toRuns (u.drop (List.commonPrefixLength u v))) +
      runsCost (toRuns (v.drop (List.commonPrefixLength u v))) ≤
      runCount ((FreeGroup.mk u)⁻¹ * FreeGroup.mk v) + 1 := by
    rw [runCount, toWord_inv_mk_mul_mk hu hv, toRuns_append]
    have hinv := runsCost_toRuns_invRev (u.drop (List.commonPrefixLength u v))
    have happ := (runsCost_appendRuns_bounds
      (toRuns (FreeGroup.invRev (u.drop (List.commonPrefixLength u v))))
      (toRuns (v.drop (List.commonPrefixLength u v)))).2
    omega
  omega

private lemma runsCost_toRuns_replicate_le_one (d : Fin 2 × Bool) {m : ℕ} (hm : m ≤ 3) :
    runsCost (toRuns (List.replicate m d)) ≤ 1 := by
  cases m with
  | zero => simp [toRuns, runsCost]
  | succ m =>
    have hrep : List.replicate (m + 1) d = ofRuns [(d, m)] := by simp [ofRuns]
    rw [hrep, toRuns_ofRuns (List.isChain_singleton _), runsCost_cons, runsCost_nil]
    omega

end MonochromaticRuns

/-! ### `(4, 7)`-Tree Encoding of `(F₂, finTwoCubeGenFinset)` -/

section Tree47Encoding

private def dir2Equiv : Fin 2 × Bool ≃ Fin 4 where
  toFun p := ⟨2 * p.1.1 + if p.2 then 1 else 0, by split_ifs <;> omega⟩
  invFun x := (⟨x.1 / 2, by omega⟩, decide (x.1 % 2 = 1))
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, b⟩
    cases b
    · refine Prod.ext (Fin.ext ?_) ?_
      · simp
      · simp
    · refine Prod.ext (Fin.ext ?_) ?_
      · simp; omega
      · simp
  right_inv x := by
    rcases x with ⟨x, hx⟩
    ext
    by_cases h : x % 2 = 1
    · simp [h]; omega
    · simp [h]; omega

private def orthDir (d : Fin 2 × Bool) (b : Bool) : Fin 2 × Bool :=
  (⟨1 - d.1.1, by omega⟩, b)

private lemma orthDir_fst_ne (d : Fin 2 × Bool) (b : Bool) : (orthDir d b).1 ≠ d.1 := by
  intro h; have := congrArg Fin.val h; simp [orthDir] at this; omega

private lemma orthDir_eq_of_fst_ne {d d' : Fin 2 × Bool} (h : d'.1 ≠ d.1) :
    orthDir d d'.2 = d' := by
  rcases d with ⟨⟨i, hi⟩, b⟩; rcases d' with ⟨⟨i', hi'⟩, b'⟩
  have hval : i' ≠ i := fun heq ↦ h (Fin.ext heq)
  ext
  · simp [orthDir]; omega
  · rfl

private def switchRem (c : Fin 7) : ℕ := (c.1 - 1) % 3

private def switchBool (c : Fin 7) : Bool := decide (3 ≤ c.1 - 1)

private def mkSwitch (rem : ℕ) (b : Bool) (hrem : rem < 3) : Fin 7 :=
  ⟨1 + rem + if b then 3 else 0, by split_ifs <;> omega⟩

private lemma mkSwitch_ne_zero (rem : ℕ) (b : Bool) (hrem : rem < 3) :
    mkSwitch rem b hrem ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [mkSwitch] at this

private lemma switchRem_mkSwitch (rem : ℕ) (b : Bool) (hrem : rem < 3) :
    switchRem (mkSwitch rem b hrem) = rem := by
  cases b
  · simp [switchRem, mkSwitch]; omega
  · simp [switchRem, mkSwitch]; omega

private lemma switchBool_mkSwitch (rem : ℕ) (b : Bool) (hrem : rem < 3) :
    switchBool (mkSwitch rem b hrem) = b := by
  cases b
  · simp [switchBool, mkSwitch]; omega
  · simp [switchBool, mkSwitch]

private lemma switch_inj {c₁ c₂ : Fin 7} (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    (hr : switchRem c₁ = switchRem c₂) (hb : switchBool c₁ = switchBool c₂) : c₁ = c₂ := by
  have hc₁ : 1 ≤ c₁.1 := by by_contra h; exact h₁ (Fin.ext (by omega))
  have hc₂ : 1 ≤ c₂.1 := by by_contra h; exact h₂ (Fin.ext (by omega))
  simp only [switchRem, switchBool, decide_eq_decide] at hr hb
  ext; omega

private def tailRuns (d : Fin 2 × Bool) : List (Fin 7) → List Run2
  | [] => [(d, 2)]
  | c :: cs =>
      if c = 0 then
        match tailRuns d cs with
        | [] => [(d, 2)]
        | (d', k) :: rs => (d', k + 3) :: rs
      else
        (d, switchRem c) :: tailRuns (orthDir d (switchBool c)) cs

private lemma tailRuns_head (d : Fin 2 × Bool) (l : List (Fin 7)) :
    ∃ k rs, tailRuns d l = (d, k) :: rs ∧ IsAltRuns ((d, k) :: rs) ∧
      runsCost ((d, k) :: rs) = l.length + 1 := by
  induction l generalizing d with
  | nil => exact ⟨2, [], rfl, List.isChain_singleton _, by simp [runsCost]⟩
  | cons c cs ih =>
    by_cases hc : c = 0
    · obtain ⟨k, rs, htr, halt, hcost⟩ := ih d
      refine ⟨k + 3, rs, by simp [tailRuns, hc, htr], isAltRuns_replace_head rfl halt, ?_⟩
      rw [runsCost_cons] at hcost ⊢; simp only [List.length_cons]; omega
    · obtain ⟨k, rs, htr, halt, hcost⟩ := ih (orthDir d (switchBool c))
      refine ⟨switchRem c, (orthDir d (switchBool c), k) :: rs, by simp [tailRuns, hc, htr],
        List.isChain_cons_cons.mpr ⟨(orthDir_fst_ne d (switchBool c)).symm, halt⟩, ?_⟩
      rw [runsCost_cons, hcost]
      have hsr : switchRem c < 3 := Nat.mod_lt _ (by decide)
      simp only [List.length_cons]; omega

private lemma tailRuns_isAltRuns (d : Fin 2 × Bool) (l : List (Fin 7)) :
    IsAltRuns (tailRuns d l) := by
  obtain ⟨_, _, htr, halt, _⟩ := tailRuns_head d l; rwa [htr]

private lemma runsCost_tailRuns (d : Fin 2 × Bool) (l : List (Fin 7)) :
    runsCost (tailRuns d l) = l.length + 1 := by
  obtain ⟨_, _, htr, _, hcost⟩ := tailRuns_head d l; rwa [htr]

private def prefixWord (d : Fin 2 × Bool) : List (Fin 7) → List (Fin 2 × Bool) × (Fin 2 × Bool)
  | [] => ([], d)
  | c :: cs =>
      if c = 0 then
        let res := prefixWord d cs
        (List.replicate 3 d ++ res.1, res.2)
      else
        let res := prefixWord (orthDir d (switchBool c)) cs
        (List.replicate (switchRem c + 1) d ++ res.1, res.2)

private lemma ofRuns_tailRuns_append (d : Fin 2 × Bool) (p t : List (Fin 7)) :
    ofRuns (tailRuns d (p ++ t)) =
      (prefixWord d p).1 ++ ofRuns (tailRuns (prefixWord d p).2 t) := by
  induction p generalizing d with
  | nil => simp [prefixWord]
  | cons c ps ih =>
    rw [List.cons_append]
    by_cases hc : c = 0
    · obtain ⟨k, rs, htr, _, _⟩ := tailRuns_head d (ps ++ t)
      have hlhs : ofRuns (tailRuns d (c :: (ps ++ t))) =
          List.replicate 3 d ++ ofRuns (tailRuns d (ps ++ t)) := by
        simp only [tailRuns, hc, ↓reduceIte, htr, ofRuns_cons, ← List.append_assoc,
          ← List.replicate_add]
        congr 2; omega
      rw [hlhs, ih d]; simp [prefixWord, hc]
    · simp only [tailRuns, hc, ↓reduceIte, ofRuns_cons, prefixWord, List.append_assoc]
      rw [ih (orthDir d (switchBool c))]

private lemma head?_ofRuns_tailRuns (d : Fin 2 × Bool) (l : List (Fin 7)) :
    (ofRuns (tailRuns d l)).head? = some d := by
  obtain ⟨k, rs, htr, _, _⟩ := tailRuns_head d l; rw [htr, head?_ofRuns]; rfl

private lemma ofRuns_tailRuns_cons_zero (d : Fin 2 × Bool) (l : List (Fin 7)) :
    ∃ rest, ofRuns (tailRuns d (0 :: l)) = List.replicate 4 d ++ rest := by
  obtain ⟨k, rs, htr, _, _⟩ := tailRuns_head d l
  refine ⟨List.replicate k d ++ ofRuns rs, ?_⟩
  simp only [tailRuns, ↓reduceIte, htr, ofRuns_cons, ← List.append_assoc, ← List.replicate_add]
  congr 2; omega

private lemma ofRuns_tailRuns_cons_ne (d : Fin 2 × Bool) {c : Fin 7} (hc : c ≠ 0)
    (l : List (Fin 7)) :
    ∃ rest, ofRuns (tailRuns d (c :: l)) =
      List.replicate (switchRem c + 1) d ++ orthDir d (switchBool c) :: rest := by
  obtain ⟨k, rs, htr, _, _⟩ := tailRuns_head (orthDir d (switchBool c)) l
  refine ⟨List.replicate k (orthDir d (switchBool c)) ++ ofRuns rs, ?_⟩
  simp [tailRuns, hc, htr, ofRuns_cons, List.replicate_succ]

private lemma take_commonPrefixLength_replicate_le {α : Type*} [DecidableEq α]
    {a x y : α} {m₁ m₂ : ℕ} {r₁ r₂ : List α} (hm : m₁ ≤ m₂) (hxa : x ≠ a)
    (hxy : m₁ = m₂ → x ≠ y) :
    (List.replicate m₁ a ++ x :: r₁).take
      (List.commonPrefixLength (List.replicate m₁ a ++ x :: r₁)
        (List.replicate m₂ a ++ y :: r₂)) = List.replicate m₁ a := by
  have hcp : List.commonPrefixLength (List.replicate m₁ a ++ x :: r₁)
      (List.replicate m₂ a ++ y :: r₂) = m₁ := by
    induction m₁ generalizing m₂ with
    | zero =>
      cases m₂ with
      | zero => simp [List.commonPrefixLength_cons_cons, hxy rfl]
      | succ m₂ => simp [List.replicate_succ, List.commonPrefixLength_cons_cons, hxa]
    | succ m₁ ih =>
      cases m₂ with
      | zero => omega
      | succ m₂ =>
        simp only [List.replicate_succ, List.cons_append, List.commonPrefixLength_cons_cons,
          ↓reduceIte]
        rw [ih (by omega) (fun h ↦ hxy (by omega))]
  rw [hcp, List.take_append_of_le_length (by simp), List.take_replicate, Nat.min_self]

private lemma take_commonPrefixLength_tailRuns (d : Fin 2 × Bool) (t₁ t₂ : List (Fin 7))
    (hdiv : List.commonPrefixLength t₁ t₂ = 0) :
    ∃ m ≤ 3,
      (ofRuns (tailRuns d t₁)).take
        (List.commonPrefixLength (ofRuns (tailRuns d t₁)) (ofRuns (tailRuns d t₂))) =
        List.replicate m d := by
  have hswap : ∀ {u v : List (Fin 2 × Bool)} {m : ℕ},
      v.take (List.commonPrefixLength v u) = List.replicate m d →
      u.take (List.commonPrefixLength u v) = List.replicate m d := by
    intro u v m hv
    rw [List.take_commonPrefixLength_eq, List.commonPrefixLength_comm]
    exact hv
  cases t₁ with
  | nil =>
    have hnil : ofRuns (tailRuns d []) = List.replicate 3 d := by simp [tailRuns, ofRuns]
    have hle : List.commonPrefixLength (ofRuns (tailRuns d [])) (ofRuns (tailRuns d t₂)) ≤ 3 := by
      simpa [hnil] using List.commonPrefixLength_le_length_left (ofRuns (tailRuns d []))
        (ofRuns (tailRuns d t₂))
    refine ⟨_, hle, ?_⟩
    rw [hnil, List.take_replicate, Nat.min_eq_left (by simpa [hnil] using hle)]
  | cons c₁ r₁ =>
    cases t₂ with
    | nil =>
      have hnil : ofRuns (tailRuns d []) = List.replicate 3 d := by simp [tailRuns, ofRuns]
      have hle : List.commonPrefixLength (ofRuns (tailRuns d (c₁ :: r₁)))
          (ofRuns (tailRuns d [])) ≤ 3 := by
        simpa [hnil] using List.commonPrefixLength_le_length_right
          (ofRuns (tailRuns d (c₁ :: r₁))) (ofRuns (tailRuns d []))
      refine ⟨_, hle, hswap ?_⟩
      rw [hnil, List.take_replicate,
        Nat.min_eq_left (by simpa [hnil, List.commonPrefixLength_comm] using hle),
        List.commonPrefixLength_comm]
    | cons c₂ r₂ =>
      have hne : c₁ ≠ c₂ := fun heq ↦ by
        rw [heq, List.commonPrefixLength_cons_cons,
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hdiv
        omega
      by_cases hc₁ : c₁ = 0
      · subst hc₁
        obtain ⟨u₁, hu₁⟩ := ofRuns_tailRuns_cons_zero d r₁
        obtain ⟨u₂, hu₂⟩ := ofRuns_tailRuns_cons_ne d hne.symm r₂
        have hsr : switchRem c₂ < 3 := Nat.mod_lt _ (by decide)
        have h4 : List.replicate 4 d ++ u₁ = List.replicate 3 d ++ d :: u₁ := by
          rw [show (4 : ℕ) = 3 + 1 by decide, List.replicate_add, List.replicate_one,
            List.append_assoc, List.singleton_append]
        refine ⟨switchRem c₂ + 1, by omega, hswap ?_⟩
        rw [hu₁, hu₂, h4]
        exact take_commonPrefixLength_replicate_le (by omega)
          (fun h ↦ orthDir_fst_ne d (switchBool c₂) (congrArg Prod.fst h))
          (fun _ h ↦ orthDir_fst_ne d (switchBool c₂) (congrArg Prod.fst h))
      · by_cases hc₂ : c₂ = 0
        · subst hc₂
          obtain ⟨u₁, hu₁⟩ := ofRuns_tailRuns_cons_ne d hc₁ r₁
          obtain ⟨u₂, hu₂⟩ := ofRuns_tailRuns_cons_zero d r₂
          have hsr : switchRem c₁ < 3 := Nat.mod_lt _ (by decide)
          have h4 : List.replicate 4 d ++ u₂ = List.replicate 3 d ++ d :: u₂ := by
            rw [show (4 : ℕ) = 3 + 1 by decide, List.replicate_add, List.replicate_one,
              List.append_assoc, List.singleton_append]
          refine ⟨switchRem c₁ + 1, by omega, ?_⟩
          rw [hu₁, hu₂, h4]
          exact take_commonPrefixLength_replicate_le (by omega)
            (fun h ↦ orthDir_fst_ne d (switchBool c₁) (congrArg Prod.fst h))
            (fun _ h ↦ orthDir_fst_ne d (switchBool c₁) (congrArg Prod.fst h))
        · obtain ⟨u₁, hu₁⟩ := ofRuns_tailRuns_cons_ne d hc₁ r₁
          obtain ⟨u₂, hu₂⟩ := ofRuns_tailRuns_cons_ne d hc₂ r₂
          have hsr₁ : switchRem c₁ < 3 := Nat.mod_lt _ (by decide)
          have hsr₂ : switchRem c₂ < 3 := Nat.mod_lt _ (by decide)
          by_cases hle : switchRem c₁ ≤ switchRem c₂
          · refine ⟨switchRem c₁ + 1, by omega, ?_⟩
            rw [hu₁, hu₂]
            exact take_commonPrefixLength_replicate_le (by omega)
              (fun h ↦ orthDir_fst_ne d (switchBool c₁) (congrArg Prod.fst h))
              (fun h hdir ↦ hne (switch_inj hc₁ hc₂ (by omega) (congrArg Prod.snd hdir)))
          · refine ⟨switchRem c₂ + 1, by omega, hswap ?_⟩
            rw [hu₁, hu₂]
            exact take_commonPrefixLength_replicate_le (by omega)
              (fun h ↦ orthDir_fst_ne d (switchBool c₂) (congrArg Prod.fst h))
              (fun h hdir ↦ hne (switch_inj hc₁ hc₂ (by omega) (congrArg Prod.snd hdir).symm))

private def decode47 : Tree47 → FreeGroup (Fin 2)
  | none => 1
  | some (a, l) => FreeGroup.mk (ofRuns (tailRuns (dir2Equiv.symm a) l))

private lemma commonPrefixLength_drop_eq_zero {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    List.commonPrefixLength (l₁.drop (List.commonPrefixLength l₁ l₂))
      (l₂.drop (List.commonPrefixLength l₁ l₂)) = 0 := by
  induction l₁ generalizing l₂ with
  | nil => simp [List.commonPrefixLength_nil_left]
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp [List.commonPrefixLength_nil_right]
    | cons b l₂ =>
      by_cases hab : a = b
      · subst hab
        rw [List.commonPrefixLength_cons_cons, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          List.drop_succ_cons, List.drop_succ_cons]
        exact ih l₂
      · rw [List.commonPrefixLength_cons_cons, ite_eq_right_iff.mpr fun h ↦ (hab h).elim,
          List.drop_zero, List.drop_zero, List.commonPrefixLength_cons_cons,
          ite_eq_right_iff.mpr fun h ↦ (hab h).elim]

private lemma decode47_dist_bounds (x y : Tree47) :
    treeDist x y ≤
      Group.wordLength (finTwoCubeGenFinset : Set (FreeGroup (Fin 2)))
        ((decode47 x)⁻¹ * decode47 y) + 1 ∧
    Group.wordLength (finTwoCubeGenFinset : Set (FreeGroup (Fin 2)))
        ((decode47 x)⁻¹ * decode47 y) ≤ treeDist x y + 2 := by
  rw [wordLength_finTwoCube_eq_runCount]
  cases x with
  | none =>
    cases y with
    | none => simp [decode47, runCount, FreeGroup.toWord_one, toRuns, runsCost]
    | some q =>
      rcases q with ⟨a, l⟩
      simp only [decode47, inv_one, one_mul, treeDist_none_some]
      rw [runCount_mk_ofRuns (tailRuns_isAltRuns _ _), runsCost_tailRuns]; omega
  | some p =>
    rcases p with ⟨a₁, l₁⟩
    cases y with
    | none =>
      simp only [decode47, mul_one, treeDist_some_none]
      rw [← wordLength_finTwoCube_eq_runCount, Group.wordLength_inv,
        wordLength_finTwoCube_eq_runCount, runCount_mk_ofRuns (tailRuns_isAltRuns _ _),
        runsCost_tailRuns]
      omega
    | some q =>
      rcases q with ⟨a₂, l₂⟩
      simp only [decode47, treeDist_some_some]
      by_cases ha : a₁ = a₂
      · subst ha
        simp only [↓reduceIte]
        set c := List.commonPrefixLength l₁ l₂
        set p := l₁.take c
        set t₁ := l₁.drop c
        set t₂ := l₂.drop c
        have hl₁ : l₁ = p ++ t₁ := (List.take_append_drop c l₁).symm
        have hl₂ : l₂ = p ++ t₂ := by
          have hp2 : l₂.take c = p := (List.take_commonPrefixLength_eq l₁ l₂).symm
          rw [← hp2, List.take_append_drop]
        have hld : listDist l₁ l₂ = t₁.length + t₂.length := by
          have hc1 := List.commonPrefixLength_le_length_left l₁ l₂
          have hc2 := List.commonPrefixLength_le_length_right l₁ l₂
          simp only [listDist_def, t₁, t₂, List.length_drop]; omega
        rw [hld]
        set d' := (prefixWord (dir2Equiv.symm a₁) p).2
        set w₁ := ofRuns (tailRuns d' t₁)
        set w₂ := ofRuns (tailRuns d' t₂)
        have hcancel :
            (FreeGroup.mk (ofRuns (tailRuns (dir2Equiv.symm a₁) l₁)))⁻¹ *
              FreeGroup.mk (ofRuns (tailRuns (dir2Equiv.symm a₁) l₂)) =
            (FreeGroup.mk w₁)⁻¹ * FreeGroup.mk w₂ := by
          conv_lhs => rw [hl₁, hl₂]
          rw [ofRuns_tailRuns_append, ofRuns_tailRuns_append, ← FreeGroup.mul_mk,
            ← FreeGroup.mul_mk, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        rw [hcancel]
        have hu : FreeGroup.IsReduced w₁ := isReduced_ofRuns (tailRuns_isAltRuns d' t₁)
        have hv : FreeGroup.IsReduced w₂ := isReduced_ofRuns (tailRuns_isAltRuns d' t₂)
        have hcost₁ : runsCost (toRuns w₁) = t₁.length + 1 := by
          rw [toRuns_ofRuns (isDistinctRuns_of_isAltRuns (tailRuns_isAltRuns d' t₁)),
            runsCost_tailRuns]
        have hcost₂ : runsCost (toRuns w₂) = t₂.length + 1 := by
          rw [toRuns_ofRuns (isDistinctRuns_of_isAltRuns (tailRuns_isAltRuns d' t₂)),
            runsCost_tailRuns]
        constructor
        · obtain ⟨m, hm, htake⟩ :=
            take_commonPrefixLength_tailRuns d' t₁ t₂ (commonPrefixLength_drop_eq_zero l₁ l₂)
          have hpref : runsCost (toRuns (w₁.take (List.commonPrefixLength w₁ w₂))) ≤ 1 := by
            rw [htake]; exact runsCost_toRuns_replicate_le_one d' hm
          have hlo := runsCost_add_le_two_mul_prefix_add_runCount hu hv
          omega
        · have htri := Group.wordLength_mul_le finTwoCubeGenFinset_closure_eq_top
            (FreeGroup.mk w₁)⁻¹ (FreeGroup.mk w₂)
          simp only [Group.wordLength_inv, wordLength_finTwoCube_eq_runCount] at htri
          have hrc1 : runCount (FreeGroup.mk w₁) = t₁.length + 1 := by
            rw [runCount_mk_ofRuns (tailRuns_isAltRuns d' t₁), runsCost_tailRuns]
          have hrc2 : runCount (FreeGroup.mk w₂) = t₂.length + 1 := by
            rw [runCount_mk_ofRuns (tailRuns_isAltRuns d' t₂), runsCost_tailRuns]
          omega
      · simp only [ha, ↓reduceIte]
        set w₁ := ofRuns (tailRuns (dir2Equiv.symm a₁) l₁)
        set w₂ := ofRuns (tailRuns (dir2Equiv.symm a₂) l₂)
        have hu : FreeGroup.IsReduced w₁ := isReduced_ofRuns (tailRuns_isAltRuns _ _)
        have hv : FreeGroup.IsReduced w₂ := isReduced_ofRuns (tailRuns_isAltRuns _ _)
        have hcost₁ : runsCost (toRuns w₁) = l₁.length + 1 := by
          rw [toRuns_ofRuns (isDistinctRuns_of_isAltRuns (tailRuns_isAltRuns _ _)),
            runsCost_tailRuns]
        have hcost₂ : runsCost (toRuns w₂) = l₂.length + 1 := by
          rw [toRuns_ofRuns (isDistinctRuns_of_isAltRuns (tailRuns_isAltRuns _ _)),
            runsCost_tailRuns]
        have hcp0 : List.commonPrefixLength w₁ w₂ = 0 := by
          have hh₁ : w₁.head? = some (dir2Equiv.symm a₁) := head?_ofRuns_tailRuns _ _
          have hh₂ : w₂.head? = some (dir2Equiv.symm a₂) := head?_ofRuns_tailRuns _ _
          cases hw₁ : w₁ with
          | nil => rw [hw₁] at hh₁; simp at hh₁
          | cons x₁ r₁ =>
            cases hw₂ : w₂ with
            | nil => rw [hw₂] at hh₂; simp at hh₂
            | cons x₂ r₂ =>
              rw [hw₁] at hh₁; rw [hw₂] at hh₂
              have hx₁ : x₁ = dir2Equiv.symm a₁ := by simpa using hh₁
              have hx₂ : x₂ = dir2Equiv.symm a₂ := by simpa using hh₂
              have hne : x₁ ≠ x₂ := fun heq ↦
                ha (dir2Equiv.symm.injective (by rwa [← hx₁, ← hx₂]))
              simp [List.commonPrefixLength_cons_cons, hne]
        constructor
        · have hlo := runsCost_add_le_two_mul_prefix_add_runCount hu hv
          rw [hcp0, List.take_zero, show toRuns [] = [] from rfl, runsCost_nil] at hlo
          omega
        · have htri := Group.wordLength_mul_le finTwoCubeGenFinset_closure_eq_top
            (FreeGroup.mk w₁)⁻¹ (FreeGroup.mk w₂)
          simp only [Group.wordLength_inv, wordLength_finTwoCube_eq_runCount] at htri
          have hrc1 : runCount (FreeGroup.mk w₁) = l₁.length + 1 := by
            rw [runCount_mk_ofRuns (tailRuns_isAltRuns _ _), runsCost_tailRuns]
          have hrc2 : runCount (FreeGroup.mk w₂) = l₂.length + 1 := by
            rw [runCount_mk_ofRuns (tailRuns_isAltRuns _ _), runsCost_tailRuns]
          omega

private def encodeTailRuns (k : ℕ) : List Run2 → List (Fin 7)
  | [] => List.replicate (k / 3) 0
  | (d', k') :: rest =>
      List.replicate (k / 3) (0 : Fin 7) ++
        mkSwitch (k % 3) d'.2 (Nat.mod_lt k (by decide)) :: encodeTailRuns k' rest

private def encode47 (g : FreeGroup (Fin 2)) : Tree47 :=
  match toRuns g.toWord with
  | [] => none
  | (d, k) :: rest => some (dir2Equiv d, encodeTailRuns k rest)

private lemma tailRuns_replicate_zero_append (d : Fin 2 × Bool) (m : ℕ) (l : List (Fin 7)) :
    ofRuns (tailRuns d (List.replicate m 0 ++ l)) =
      List.replicate (3 * m) d ++ ofRuns (tailRuns d l) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    obtain ⟨k, rs, htr, _, _⟩ := tailRuns_head d (List.replicate m 0 ++ l)
    have hstep : ofRuns (tailRuns d (0 :: (List.replicate m 0 ++ l))) =
        List.replicate 3 d ++ ofRuns (tailRuns d (List.replicate m 0 ++ l)) := by
      simp only [tailRuns, ↓reduceIte, htr, ofRuns_cons, ← List.append_assoc,
        ← List.replicate_add]
      congr 2; omega
    rw [hstep, ih, ← List.append_assoc, ← List.replicate_add]; congr 2; omega

private lemma ofRuns_tailRuns_encodeTailRuns (d : Fin 2 × Bool) (k : ℕ) (rest : List Run2)
    (halt : IsAltRuns ((d, k) :: rest)) :
    ∃ (dLast : Fin 2 × Bool) (r : ℕ), r ≤ 2 ∧
      ofRuns (tailRuns d (encodeTailRuns k rest)) =
        ofRuns ((d, k) :: rest) ++ List.replicate r dLast := by
  induction rest generalizing d k with
  | nil =>
    refine ⟨d, 2 - k % 3, by omega, ?_⟩
    rw [encodeTailRuns, ← List.append_nil (List.replicate (k / 3) 0),
      tailRuns_replicate_zero_append]
    have hnil : ofRuns (tailRuns d []) = List.replicate 3 d := by simp [tailRuns, ofRuns]
    have hsing : ofRuns [(d, k)] = List.replicate (k + 1) d := by simp [ofRuns]
    rw [hnil, hsing, ← List.replicate_add, ← List.replicate_add]
    congr 1; omega
  | cons q rest' ih =>
    rcases q with ⟨d', k'⟩
    have hne : d.1 ≠ d'.1 := (List.isChain_cons_cons.mp halt).1
    have horth : orthDir d d'.2 = d' := orthDir_eq_of_fst_ne hne.symm
    obtain ⟨dLast, r, hr, hih⟩ := ih d' k' (List.IsChain.tail halt)
    refine ⟨dLast, r, hr, ?_⟩
    rw [encodeTailRuns, tailRuns_replicate_zero_append]
    have hsw_ne : mkSwitch (k % 3) d'.2 (Nat.mod_lt k (by decide)) ≠ 0 := mkSwitch_ne_zero _ _ _
    simp only [tailRuns, hsw_ne, ↓reduceIte, switchRem_mkSwitch, switchBool_mkSwitch, horth,
      ofRuns_cons, ← List.append_assoc, ← List.replicate_add]
    rw [hih, show 3 * (k / 3) + (k % 3 + 1) = k + 1 by omega]
    simp [ofRuns_cons, List.append_assoc]

private lemma wordLength_inv_mul_decode47_encode47_le_one (g : FreeGroup (Fin 2)) :
    Group.wordLength (finTwoCubeGenFinset : Set (FreeGroup (Fin 2)))
      (g⁻¹ * decode47 (encode47 g)) ≤ 1 := by
  have hg : g = FreeGroup.mk (ofRuns (toRuns g.toWord)) := by
    rw [ofRuns_toRuns, FreeGroup.mk_toWord]
  have halt : IsAltRuns (toRuns g.toWord) :=
    isAltRuns_toRuns (FreeGroup.isReduced_toWord (x := g))
  unfold encode47
  cases htr : toRuns g.toWord with
  | nil =>
    have hg1 : g = 1 := by rw [hg, htr]; rfl
    simp [hg1, decode47]
  | cons p rest =>
    rcases p with ⟨d, k⟩
    rw [htr] at hg halt
    simp only [decode47, Equiv.symm_apply_apply]
    obtain ⟨dLast, r, hr, heq⟩ := ofRuns_tailRuns_encodeTailRuns d k rest halt
    rw [heq, hg, ← FreeGroup.mul_mk, inv_mul_cancel_left]
    cases r with
    | zero =>
      rw [show FreeGroup.mk (List.replicate 0 dLast) = (1 : FreeGroup (Fin 2)) from rfl]
      simp
    | succ r =>
      exact Group.wordLength_le_one_of_mem
        (Finset.mem_coe.mpr (mem_finTwoCubeGenFinset_iff.mpr ⟨dLast, ⟨r, by omega⟩, rfl⟩))

end Tree47Encoding

/-! ### Rough Isometry Between Cayley Graphs of `F₂` and `F₄` -/

section MainTheorems

private lemma abs_sub_natCast_le {a b k : ℕ} (h1 : a ≤ b + k) (h2 : b ≤ a + k) :
    |(a : ℝ) - (b : ℝ)| ≤ (k : ℝ) := by
  have h1R : (a : ℝ) ≤ (b : ℝ) + (k : ℝ) := by exact_mod_cast h1
  have h2R : (b : ℝ) ≤ (a : ℝ) + (k : ℝ) := by exact_mod_cast h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Explicit rough isometry (with additive error `5`) between the Cayley graph of
`FreeGroup (Fin 2)` with respect to `finTwoCubeGenFinset` and the standard Cayley graph of
`FreeGroup (Fin 4)` with respect to `FreeGroup.stdGenFinset (Fin 4)`. -/
theorem exists_isRoughIsometry_freeGroup_finTwo_finFour :
    ∃ (ε : ℝ)
      (η : Group.WithWordDist (finTwoCubeGenFinset : Set (FreeGroup (Fin 2))) →
        Group.WithWordDist (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4)))),
      @IsRoughIsometry
        (Group.WithWordDist (finTwoCubeGenFinset : Set (FreeGroup (Fin 2))))
        (Group.WithWordDist (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4))))
        (Group.metricSpaceWithWordDist finTwoCubeGenFinset_closure_eq_top).toPseudoMetricSpace
        (Group.metricSpaceWithWordDist
          (FreeGroup.closure_stdGenFinset_eq_top (Fin 4))).toPseudoMetricSpace ε η := by
  have : Fact (Subgroup.closure (finTwoCubeGenFinset : Set (FreeGroup (Fin 2))) = ⊤) :=
    ⟨finTwoCubeGenFinset_closure_eq_top⟩
  have : Fact (Subgroup.closure
      (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4))) = ⊤) :=
    ⟨FreeGroup.closure_stdGenFinset_eq_top (Fin 4)⟩
  let η : Group.WithWordDist (finTwoCubeGenFinset : Set (FreeGroup (Fin 2))) →
      Group.WithWordDist (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4))) :=
    fun x ↦ Group.WithWordDist.ofGroup (tree47EquivFreeGroupFinFour (encode47 x.toGroup))
  let η' : Group.WithWordDist (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4))) →
      Group.WithWordDist (finTwoCubeGenFinset : Set (FreeGroup (Fin 2))) :=
    fun y ↦ Group.WithWordDist.ofGroup (decode47 (tree47EquivFreeGroupFinFour.symm y.toGroup))
  refine ⟨5, η, isRoughIsometry_iff.mpr ⟨η', isQuasiIsometricPair_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩⟩
  · refine isRoughIsometricEmbedding_iff.mp (isRoughIsometricEmbedding_iff_abs_dist.mpr
      ⟨by norm_num, fun x₁ x₂ ↦ ?_⟩)
    rw [Group.dist_withWordDist, Group.dist_withWordDist, Group.wordDist_def, Group.wordDist_def]
    simp only [η]
    set g₁ := x₁.toGroup; set g₂ := x₂.toGroup
    have hd1 := wordLength_inv_mul_decode47_encode47_le_one g₁
    have hd2 := wordLength_inv_mul_decode47_encode47_le_one g₂
    have hdec := decode47_dist_bounds (encode47 g₁) (encode47 g₂)
    have he := tree47EquivFreeGroupFinFour_dist_bounds (encode47 g₁) (encode47 g₂)
    have htri1 : Group.wordLength (finTwoCubeGenFinset : Set _) (g₁⁻¹ * g₂) ≤
        Group.wordLength (finTwoCubeGenFinset : Set _)
          ((decode47 (encode47 g₁))⁻¹ * decode47 (encode47 g₂)) + 2 := by
      have hmul : g₁⁻¹ * g₂ =
          (g₁⁻¹ * decode47 (encode47 g₁)) *
            (((decode47 (encode47 g₁))⁻¹ * decode47 (encode47 g₂)) *
              (g₂⁻¹ * decode47 (encode47 g₂))⁻¹) := by group
      rw [hmul]
      have h1 := Group.wordLength_mul_le finTwoCubeGenFinset_closure_eq_top
        (g₁⁻¹ * decode47 (encode47 g₁))
        (((decode47 (encode47 g₁))⁻¹ * decode47 (encode47 g₂)) *
          (g₂⁻¹ * decode47 (encode47 g₂))⁻¹)
      have h2 := Group.wordLength_mul_le finTwoCubeGenFinset_closure_eq_top
        ((decode47 (encode47 g₁))⁻¹ * decode47 (encode47 g₂))
        (g₂⁻¹ * decode47 (encode47 g₂))⁻¹
      rw [Group.wordLength_inv] at h2; omega
    have htri2 : Group.wordLength (finTwoCubeGenFinset : Set _)
        ((decode47 (encode47 g₁))⁻¹ * decode47 (encode47 g₂)) ≤
        Group.wordLength (finTwoCubeGenFinset : Set _) (g₁⁻¹ * g₂) + 2 := by
      have hmul : (decode47 (encode47 g₁))⁻¹ * decode47 (encode47 g₂) =
          (g₁⁻¹ * decode47 (encode47 g₁))⁻¹ *
            ((g₁⁻¹ * g₂) * (g₂⁻¹ * decode47 (encode47 g₂))) := by group
      rw [hmul]
      have h1 := Group.wordLength_mul_le finTwoCubeGenFinset_closure_eq_top
        (g₁⁻¹ * decode47 (encode47 g₁))⁻¹ ((g₁⁻¹ * g₂) * (g₂⁻¹ * decode47 (encode47 g₂)))
      have h2 := Group.wordLength_mul_le finTwoCubeGenFinset_closure_eq_top
        (g₁⁻¹ * g₂) (g₂⁻¹ * decode47 (encode47 g₂))
      rw [Group.wordLength_inv] at h1; omega
    exact abs_sub_natCast_le (k := 5) (by omega) (by omega)
  · refine isRoughIsometricEmbedding_iff.mp (isRoughIsometricEmbedding_iff_abs_dist.mpr
      ⟨by norm_num, fun y₁ y₂ ↦ ?_⟩)
    rw [Group.dist_withWordDist, Group.dist_withWordDist, Group.wordDist_def, Group.wordDist_def]
    simp only [η']
    have he := tree47EquivFreeGroupFinFour_dist_bounds
      (tree47EquivFreeGroupFinFour.symm y₁.toGroup) (tree47EquivFreeGroupFinFour.symm y₂.toGroup)
    simp only [Equiv.apply_symm_apply] at he
    have hdec := decode47_dist_bounds
      (tree47EquivFreeGroupFinFour.symm y₁.toGroup) (tree47EquivFreeGroupFinFour.symm y₂.toGroup)
    exact abs_sub_natCast_le (k := 5) (by omega) (by omega)
  · refine areNear_iff.mpr ⟨by norm_num, fun y ↦ ?_⟩
    simp only [Function.comp_apply, id_eq]
    rw [Group.dist_withWordDist, Group.wordDist_def]
    simp only [η, η']
    set t := tree47EquivFreeGroupFinFour.symm y.toGroup
    have hnear := wordLength_inv_mul_decode47_encode47_le_one (decode47 t)
    have hdec := decode47_dist_bounds t (encode47 (decode47 t))
    have he := tree47EquivFreeGroupFinFour_dist_bounds (encode47 (decode47 t)) t
    have hy : tree47EquivFreeGroupFinFour t = y.toGroup :=
      tree47EquivFreeGroupFinFour.apply_symm_apply y.toGroup
    rw [hy, treeDist_comm (encode47 (decode47 t)) t] at he
    have hle : Group.wordLength (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4)))
        ((tree47EquivFreeGroupFinFour (encode47 (decode47 t)))⁻¹ * y.toGroup) ≤ 5 := by omega
    exact_mod_cast hle
  · refine areNear_iff.mpr ⟨by norm_num, fun x ↦ ?_⟩
    simp only [Function.comp_apply, id_eq]
    rw [Group.dist_withWordDist, Group.wordDist_def]
    simp only [η, η', Equiv.symm_apply_apply]
    rw [← Group.wordDist_def, Group.wordDist_comm, Group.wordDist_def]
    have hle : Group.wordLength (finTwoCubeGenFinset : Set (FreeGroup (Fin 2)))
        (x.toGroup⁻¹ * decode47 (encode47 x.toGroup)) ≤ 5 :=
      (wordLength_inv_mul_decode47_encode47_le_one x.toGroup).trans (by decide)
    exact_mod_cast hle

/-- Example 10 (`main.tex`, lines 409–416): there exist
finite generating sets of `FreeGroup (Fin 2)` and `FreeGroup (Fin 4)` (namely `finTwoCubeGenFinset`
and `FreeGroup.stdGenFinset (Fin 4)`) whose word-metric Cayley graphs are roughly isometric. -/
theorem exists_isRoughlyIsometric_freeGroup_finTwo_finFour :
    ∃ (S₂ : Finset (FreeGroup (Fin 2)))
      (hS₂ : Subgroup.closure (S₂ : Set (FreeGroup (Fin 2))) = ⊤)
      (S₄ : Finset (FreeGroup (Fin 4)))
      (hS₄ : Subgroup.closure (S₄ : Set (FreeGroup (Fin 4))) = ⊤),
      @IsRoughlyIsometric
        (Group.WithWordDist (S₂ : Set (FreeGroup (Fin 2))))
        (Group.WithWordDist (S₄ : Set (FreeGroup (Fin 4))))
        (Group.metricSpaceWithWordDist hS₂).toPseudoMetricSpace
        (Group.metricSpaceWithWordDist hS₄).toPseudoMetricSpace := by
  have : Fact (Subgroup.closure (finTwoCubeGenFinset : Set (FreeGroup (Fin 2))) = ⊤) :=
    ⟨finTwoCubeGenFinset_closure_eq_top⟩
  have : Fact (Subgroup.closure
      (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4))) = ⊤) :=
    ⟨FreeGroup.closure_stdGenFinset_eq_top (Fin 4)⟩
  obtain ⟨ε, η, hη⟩ := exists_isRoughIsometry_freeGroup_finTwo_finFour
  exact ⟨finTwoCubeGenFinset, finTwoCubeGenFinset_closure_eq_top,
    FreeGroup.stdGenFinset (Fin 4), FreeGroup.closure_stdGenFinset_eq_top (Fin 4),
    isRoughlyIsometric_iff.mpr ⟨ε, η, hη⟩⟩

end MainTheorems

end Papers.arxiv_1005_5569

end
