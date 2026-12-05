module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Lochmann,
   "Shared Rough and Quasi-Isometries of Groups", arXiv:1005.5569 (arXiv:1005.5569v1),
   https://arxiv.org/abs/1005.5569. Original paper copyright (c) 2010 Andreas Lochmann, licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.GroupTheory.Growth.Exponential
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import TauCeti.Data.List.CommonPrefix
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Regular Tree Bijection Between `T_{4,7}` and `F₄`

This auxiliary module for Example 10 of Andreas
Lochmann's *"Shared Rough and Quasi-Isometries of Groups"* (`arXiv:1005.5569v1`, `main.tex`,
lines 409–416) constructs, under standard Lean axioms:

1. A unified combinatorial tree distance `treeDist` on `Option (Fin k × List (Fin 7))` (the rooted
   tree with root valence `k` and non-root branching `7`).
2. A structural bijection `Tree47 ≃ Tree87` (between `k = 4` and `k = 8`) via the explicit
   recursions `betaFun : Fin 3 × List (Fin 7) ≃ Fin 7 × List (Fin 7)` and
   `alphaFun : List (Fin 7) ≃ Fin 5 × List (Fin 7)`, distorting `treeDist` by at most `1`.
3. An exact isometric bijection `Tree87 ≃ FreeGroup (Fin 4)` with respect to the standard
   generating set `FreeGroup.stdGenFinset (Fin 4)`.
4. Their composite equivalence `tree47EquivFreeGroupFinFour : Tree47 ≃ FreeGroup (Fin 4)` with
   additive metric distortion at most `1`.

## Main declarations

- `Papers.«arxiv-1005.5569».Tree47`, `Papers.«arxiv-1005.5569».listDist`,
  `Papers.«arxiv-1005.5569».treeDist`, `Papers.«arxiv-1005.5569».treeDist_comm`: the `(4, 7)`-tree
  carrier and its combinatorial graph distance.
- `Papers.«arxiv-1005.5569».tree47EquivFreeGroupFinFour`,
  `Papers.«arxiv-1005.5569».tree47EquivFreeGroupFinFour_dist_bounds`: explicit bijection between
  `Tree47` and `FreeGroup (Fin 4)` distorting distance by at most `1`.

## Source correspondence

- Supporting tree bijection for Example 10 (`main.tex`,
  lines 409–416).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1005_5569

/-! ### Combinatorial Tree Metrics -/

section TreeMetrics

/-- Rooted tree with root valence `4` and non-root forward branching `7`. -/
abbrev Tree47 := Option (Fin 4 × List (Fin 7))

private abbrev Tree87 := Option (Fin 8 × List (Fin 7))

/-- Tree distance between two paths in a rooted tree represented as lists of child labels. -/
def listDist {α : Type*} [DecidableEq α] (l₁ l₂ : List α) : ℕ :=
  l₁.length + l₂.length - 2 * List.commonPrefixLength l₁ l₂

lemma listDist_def {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    listDist l₁ l₂ = l₁.length + l₂.length - 2 * List.commonPrefixLength l₁ l₂ := by rfl

lemma listDist_comm {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    listDist l₁ l₂ = listDist l₂ l₁ := by
  simp only [listDist_def, List.commonPrefixLength_comm, add_comm]

@[simp] lemma listDist_nil_left {α : Type*} [DecidableEq α] (l : List α) :
    listDist [] l = l.length := by
  simp [listDist_def, List.commonPrefixLength_nil_left]

@[simp] lemma listDist_nil_right {α : Type*} [DecidableEq α] (l : List α) :
    listDist l [] = l.length := by
  simp [listDist_def, List.commonPrefixLength_nil_right]

lemma listDist_cons_cons {α : Type*} [DecidableEq α] (a b : α) (l₁ l₂ : List α) :
    listDist (a :: l₁) (b :: l₂) =
      if a = b then listDist l₁ l₂ else l₁.length + l₂.length + 2 := by
  simp only [listDist_def, List.length_cons, List.commonPrefixLength_cons_cons]
  split_ifs
  · have h1 := List.commonPrefixLength_le_length_left l₁ l₂
    have h2 := List.commonPrefixLength_le_length_right l₁ l₂
    omega
  · omega

private def forestDist {m : ℕ} (p q : Fin m × List (Fin 7)) : ℕ :=
  if p.1 = q.1 then listDist p.2 q.2 else p.2.length + q.2.length + 2

private lemma forestDist_comm {m : ℕ} (p q : Fin m × List (Fin 7)) :
    forestDist p q = forestDist q p := by
  simp only [forestDist, eq_comm, listDist_comm, add_comm]

private lemma listDist_cons_eq_forestDist (p q : Fin 7 × List (Fin 7)) :
    listDist (p.1 :: p.2) (q.1 :: q.2) = forestDist p q :=
  listDist_cons_cons p.1 q.1 p.2 q.2

/-- Graph distance in the rooted tree `Option (Fin k × List (Fin 7))`. -/
def treeDist {k : ℕ} : Option (Fin k × List (Fin 7)) → Option (Fin k × List (Fin 7)) → ℕ
  | none, none => 0
  | none, some (_, l) => l.length + 1
  | some (_, l), none => l.length + 1
  | some p, some q => forestDist p q

@[simp] lemma treeDist_none_none {k : ℕ} :
    treeDist (none : Option (Fin k × List (Fin 7))) none = 0 := by rfl

@[simp] lemma treeDist_none_some {k : ℕ} (a : Fin k) (l : List (Fin 7)) :
    treeDist (none : Option (Fin k × List (Fin 7))) (some (a, l)) = l.length + 1 := by rfl

@[simp] lemma treeDist_some_none {k : ℕ} (a : Fin k) (l : List (Fin 7)) :
    treeDist (some (a, l) : Option (Fin k × List (Fin 7))) none = l.length + 1 := by rfl

@[simp] lemma treeDist_some_some {k : ℕ} (a₁ a₂ : Fin k) (l₁ l₂ : List (Fin 7)) :
    treeDist (some (a₁, l₁) : Option (Fin k × List (Fin 7))) (some (a₂, l₂)) =
      if a₁ = a₂ then listDist l₁ l₂ else l₁.length + l₂.length + 2 := by rfl

lemma treeDist_comm {k : ℕ} (x y : Option (Fin k × List (Fin 7))) :
    treeDist x y = treeDist y x := by
  cases x <;> cases y <;> simp [treeDist, forestDist_comm]

end TreeMetrics

/-! ### Structural Bijection `Tree47 ≃ Tree87` with Distortion at Most `1` -/

section TreeBijection

private def betaFun : List (Fin 7) → Fin 3 → Fin 7 × List (Fin 7)
  | [], i =>
      if hi : i.1 = 0 then (⟨6, by decide⟩, []) else (⟨i.1 + 3, by omega⟩, [])
  | a :: t, i =>
      if hi : i.1 = 0 then
        if ha : a.1 < 4 then (⟨a.1, by omega⟩, t)
        else
          let p := betaFun t ⟨a.1 - 4, by omega⟩
          (⟨6, by decide⟩, p.1 :: p.2)
      else
        (⟨i.1 + 3, by omega⟩, a :: t)

private def betaInv : List (Fin 7) → Fin 7 → Fin 3 × List (Fin 7)
  | [], j =>
      if hj : j.1 < 4 then (0, [⟨j.1, by omega⟩])
      else if hj6 : j.1 < 6 then (⟨j.1 - 3, by omega⟩, [])
      else (0, [])
  | b :: t, j =>
      if hj : j.1 < 4 then (0, ⟨j.1, by omega⟩ :: b :: t)
      else if hj6 : j.1 < 6 then (⟨j.1 - 3, by omega⟩, b :: t)
      else
        let q := betaInv t b
        (0, ⟨q.1.1 + 4, by omega⟩ :: q.2)

private lemma betaFun_zero_nil : betaFun [] 0 = (⟨6, by decide⟩, []) := rfl

private lemma betaFun_zero_cons_lt {a : Fin 7} (ha : a.1 < 4) (t : List (Fin 7)) :
    betaFun (a :: t) 0 = (⟨a.1, by omega⟩, t) := by
  simp [betaFun, ha]

private lemma betaFun_zero_cons_ge {a : Fin 7} (ha : ¬ a.1 < 4) (t : List (Fin 7)) :
    betaFun (a :: t) 0 =
      (⟨6, by decide⟩, (betaFun t ⟨a.1 - 4, by omega⟩).1 ::
        (betaFun t ⟨a.1 - 4, by omega⟩).2) := by
  simp [betaFun, ha]

private lemma betaFun_of_ne_zero {i : Fin 3} (hi : i.1 ≠ 0) (l : List (Fin 7)) :
    betaFun l i = (⟨i.1 + 3, by omega⟩, l) := by
  cases l <;> simp [betaFun, hi]

private lemma betaInv_lt {j : Fin 7} (hj : j.1 < 4) (l : List (Fin 7)) :
    betaInv l j = (0, ⟨j.1, by omega⟩ :: l) := by
  cases l <;> simp [betaInv, hj]

private lemma betaInv_mid {j : Fin 7} (hj : ¬ j.1 < 4) (hj6 : j.1 < 6) (l : List (Fin 7)) :
    betaInv l j = (⟨j.1 - 3, by omega⟩, l) := by
  cases l <;> simp [betaInv, hj, hj6]

private lemma betaInv_six_nil : betaInv [] ⟨6, by decide⟩ = (0, []) := rfl

private lemma betaInv_six_cons (b : Fin 7) (t : List (Fin 7)) :
    betaInv (b :: t) ⟨6, by decide⟩ =
      (0, ⟨(betaInv t b).1.1 + 4, by omega⟩ :: (betaInv t b).2) := rfl

private lemma betaInv_betaFun (i : Fin 3) (l : List (Fin 7)) :
    betaInv (betaFun l i).2 (betaFun l i).1 = (i, l) := by
  induction l generalizing i with
  | nil =>
    by_cases hi : i.1 = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0; rfl
    · rw [betaFun_of_ne_zero hi, betaInv_mid (by simp; omega) (by simp; omega)]
      refine Prod.ext (Fin.ext ?_) rfl
      change i.1 + 3 - 3 = i.1; omega
  | cons a t ih =>
    by_cases hi : i.1 = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      by_cases ha : a.1 < 4
      · rw [betaFun_zero_cons_lt ha, betaInv_lt (by simpa using ha)]
      · rw [betaFun_zero_cons_ge ha, betaInv_six_cons]
        simp only [ih ⟨a.1 - 4, by omega⟩]
        refine Prod.ext rfl (congrArg (· :: t) (Fin.ext ?_))
        change a.1 - 4 + 4 = a.1; omega
    · rw [betaFun_of_ne_zero hi, betaInv_mid (by simp; omega) (by simp; omega)]
      refine Prod.ext (Fin.ext ?_) rfl
      change i.1 + 3 - 3 = i.1; omega

private lemma betaFun_betaInv (j : Fin 7) (l : List (Fin 7)) :
    betaFun (betaInv l j).2 (betaInv l j).1 = (j, l) := by
  induction l generalizing j with
  | nil =>
    by_cases hj : j.1 < 4
    · rw [betaInv_lt hj, betaFun_zero_cons_lt (by simpa using hj)]
    · by_cases hj6 : j.1 < 6
      · rw [betaInv_mid hj hj6, betaFun_of_ne_zero (by simp; omega)]
        refine Prod.ext (Fin.ext ?_) rfl
        change j.1 - 3 + 3 = j.1; omega
      · have hj' : j = ⟨6, by decide⟩ := Fin.ext (show j.1 = 6 by have := j.2; omega)
        subst hj'; rfl
  | cons b t ih =>
    by_cases hj : j.1 < 4
    · rw [betaInv_lt hj, betaFun_zero_cons_lt (by simpa using hj)]
    · by_cases hj6 : j.1 < 6
      · rw [betaInv_mid hj hj6, betaFun_of_ne_zero (by simp; omega)]
        refine Prod.ext (Fin.ext ?_) rfl
        change j.1 - 3 + 3 = j.1; omega
      · have hj' : j = ⟨6, by decide⟩ := Fin.ext (show j.1 = 6 by have := j.2; omega)
        subst hj'
        rw [betaInv_six_cons, betaFun_zero_cons_ge (by simp)]
        have hsub : (⟨(betaInv t b).1.1 + 4 - 4, by omega⟩ : Fin 3) = (betaInv t b).1 := by
          ext; change (betaInv t b).1.1 + 4 - 4 = _; omega
        rw [hsub, ih b]

private lemma betaFun_length_bounds (i : Fin 3) (l : List (Fin 7)) :
    l.length ≤ (betaFun l i).2.length + 1 ∧ (betaFun l i).2.length ≤ l.length := by
  induction l generalizing i with
  | nil =>
    by_cases hi : i.1 = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0; simp [betaFun_zero_nil]
    · simp [betaFun_of_ne_zero hi]
  | cons a t ih =>
    by_cases hi : i.1 = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      by_cases ha : a.1 < 4
      · simp only [betaFun_zero_cons_lt ha, List.length_cons]; omega
      · have hih := ih ⟨a.1 - 4, by omega⟩
        simp only [betaFun_zero_cons_ge ha, List.length_cons]; omega
    · simp [betaFun_of_ne_zero hi]

private lemma betaFun_zero_fst_not_mem (l : List (Fin 7)) :
    (betaFun l 0).1.1 < 4 ∨ (betaFun l 0).1.1 = 6 := by
  cases l with
  | nil => right; rfl
  | cons a t =>
    by_cases ha : a.1 < 4
    · left; rw [betaFun_zero_cons_lt ha]; exact ha
    · right; rw [betaFun_zero_cons_ge ha]

private lemma betaFun_dist_bounds (i₁ i₂ : Fin 3) (l₁ l₂ : List (Fin 7)) :
    forestDist (i₁, l₁) (i₂, l₂) ≤ forestDist (betaFun l₁ i₁) (betaFun l₂ i₂) + 1 ∧
      forestDist (betaFun l₁ i₁) (betaFun l₂ i₂) ≤ forestDist (i₁, l₁) (i₂, l₂) + 1 := by
  have hzero_nz : ∀ (l₁ l₂ : List (Fin 7)) (i₂ : Fin 3), i₂.1 ≠ 0 →
      forestDist (0, l₁) (i₂, l₂) ≤
        forestDist (betaFun l₁ 0) (betaFun l₂ i₂) + 1 ∧
      forestDist (betaFun l₁ 0) (betaFun l₂ i₂) ≤
        forestDist (0, l₁) (i₂, l₂) + 1 := by
    intro l₁ l₂ i₂ hi₂
    have hne0 : (0 : Fin 3) ≠ i₂ := fun h ↦ hi₂ (congrArg Fin.val h.symm)
    have hne_b : (betaFun l₁ 0).1 ≠ (betaFun l₂ i₂).1 := by
      intro heq
      have hval : (betaFun l₁ 0).1.1 = i₂.1 + 3 := by
        have hv := congrArg Fin.val heq
        rw [betaFun_of_ne_zero hi₂] at hv
        exact hv
      rcases betaFun_zero_fst_not_mem l₁ with h | h <;> omega
    have hlen := betaFun_length_bounds 0 l₁
    rw [forestDist, ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim,
      forestDist, ite_eq_right_iff.mpr fun h ↦ (hne_b h).elim, betaFun_of_ne_zero hi₂]
    dsimp only; omega
  have hnz_nz : ∀ (i₁ i₂ : Fin 3) (l₁ l₂ : List (Fin 7)), i₁.1 ≠ 0 → i₂.1 ≠ 0 →
      forestDist (betaFun l₁ i₁) (betaFun l₂ i₂) = forestDist (i₁, l₁) (i₂, l₂) := by
    intro i₁ i₂ l₁ l₂ hi₁ hi₂
    have hiff : (⟨i₁.1 + 3, by omega⟩ : Fin 7) = ⟨i₂.1 + 3, by omega⟩ ↔ i₁ = i₂ := by
      simp only [Fin.ext_iff]; omega
    rw [betaFun_of_ne_zero hi₁, betaFun_of_ne_zero hi₂]
    simp only [forestDist, hiff]
  induction l₁ generalizing i₁ i₂ l₂ with
  | nil =>
    by_cases hi₁ : i₁.1 = 0
    · have hi10 : i₁ = 0 := Fin.ext hi₁; subst hi10
      by_cases hi₂ : i₂.1 = 0
      · have hi20 : i₂ = 0 := Fin.ext hi₂; subst hi20
        cases l₂ with
        | nil => simp [betaFun_zero_nil, forestDist]
        | cons a₂ t₂ =>
          by_cases ha₂ : a₂.1 < 4
          · have hne : (⟨6, by decide⟩ : Fin 7) ≠ ⟨a₂.1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            rw [betaFun_zero_nil, betaFun_zero_cons_lt ha₂]
            simp only [forestDist, ↓reduceIte, hne, listDist_nil_left, List.length_nil,
              List.length_cons]
            omega
          · have hlen := betaFun_length_bounds ⟨a₂.1 - 4, by omega⟩ t₂
            rw [betaFun_zero_nil, betaFun_zero_cons_ge ha₂]
            simp only [forestDist, ↓reduceIte, listDist_nil_left, List.length_cons]
            omega
      · exact hzero_nz [] l₂ i₂ hi₂
    · by_cases hi₂ : i₂.1 = 0
      · have hi20 : i₂ = 0 := Fin.ext hi₂; subst hi20
        simpa [forestDist_comm] using hzero_nz l₂ [] i₁ hi₁
      · rw [hnz_nz i₁ i₂ [] l₂ hi₁ hi₂]; omega
  | cons a₁ t₁ ih =>
    by_cases hi₁ : i₁.1 = 0
    · have hi10 : i₁ = 0 := Fin.ext hi₁; subst hi10
      by_cases hi₂ : i₂.1 = 0
      · have hi20 : i₂ = 0 := Fin.ext hi₂; subst hi20
        cases l₂ with
        | nil =>
          by_cases ha₁ : a₁.1 < 4
          · have hne : (⟨a₁.1, by omega⟩ : Fin 7) ≠ ⟨6, by decide⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            rw [betaFun_zero_cons_lt ha₁, betaFun_zero_nil]
            simp only [forestDist, ↓reduceIte, hne, listDist_nil_right, List.length_nil,
              List.length_cons]
            omega
          · have hlen := betaFun_length_bounds ⟨a₁.1 - 4, by omega⟩ t₁
            rw [betaFun_zero_cons_ge ha₁, betaFun_zero_nil]
            simp only [forestDist, ↓reduceIte, listDist_nil_right, List.length_cons]
            omega
        | cons a₂ t₂ =>
          by_cases ha₁ : a₁.1 < 4 <;> by_cases ha₂ : a₂.1 < 4
          · have hiff : (⟨a₁.1, by omega⟩ : Fin 7) = ⟨a₂.1, by omega⟩ ↔ a₁ = a₂ := by
              simp [Fin.ext_iff]
            rw [betaFun_zero_cons_lt ha₁, betaFun_zero_cons_lt ha₂]
            simp only [forestDist, ↓reduceIte, listDist_cons_cons, hiff]; omega
          · have hlen := betaFun_length_bounds ⟨a₂.1 - 4, by omega⟩ t₂
            have hne_a : a₁ ≠ a₂ := fun h ↦ ha₂ (h ▸ ha₁)
            have hne_j : (⟨a₁.1, by omega⟩ : Fin 7) ≠ ⟨6, by decide⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            rw [betaFun_zero_cons_lt ha₁, betaFun_zero_cons_ge ha₂]
            simp only [forestDist, ↓reduceIte, listDist_cons_cons, hne_a, hne_j, List.length_cons]
            omega
          · have hlen := betaFun_length_bounds ⟨a₁.1 - 4, by omega⟩ t₁
            have hne_a : a₁ ≠ a₂ := fun h ↦ ha₁ (h ▸ ha₂)
            have hne_j : (⟨6, by decide⟩ : Fin 7) ≠ ⟨a₂.1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            rw [betaFun_zero_cons_ge ha₁, betaFun_zero_cons_lt ha₂]
            simp only [forestDist, ↓reduceIte, listDist_cons_cons, hne_a, hne_j, List.length_cons]
            omega
          · have hiff : a₁ = a₂ ↔ (⟨a₁.1 - 4, by omega⟩ : Fin 3) = ⟨a₂.1 - 4, by omega⟩ := by
              simp only [Fin.ext_iff]; omega
            have hlhs : forestDist ((0 : Fin 3), a₁ :: t₁) (0, a₂ :: t₂) =
                forestDist ((⟨a₁.1 - 4, by omega⟩ : Fin 3), t₁) (⟨a₂.1 - 4, by omega⟩, t₂) := by
              simp only [forestDist, ↓reduceIte, listDist_cons_cons, hiff]
            have hrhs : forestDist (betaFun (a₁ :: t₁) 0) (betaFun (a₂ :: t₂) 0) =
                forestDist (betaFun t₁ ⟨a₁.1 - 4, by omega⟩)
                  (betaFun t₂ ⟨a₂.1 - 4, by omega⟩) := by
              rw [betaFun_zero_cons_ge ha₁, betaFun_zero_cons_ge ha₂]
              simp only [forestDist, ↓reduceIte, listDist_cons_eq_forestDist]
            rw [hlhs, hrhs]
            exact ih ⟨a₁.1 - 4, by omega⟩ ⟨a₂.1 - 4, by omega⟩ t₂
      · exact hzero_nz (a₁ :: t₁) l₂ i₂ hi₂
    · by_cases hi₂ : i₂.1 = 0
      · have hi20 : i₂ = 0 := Fin.ext hi₂; subst hi20
        simpa [forestDist_comm] using hzero_nz l₂ (a₁ :: t₁) i₁ hi₁
      · rw [hnz_nz i₁ i₂ (a₁ :: t₁) l₂ hi₁ hi₂]; omega

private def alphaFun (l : List (Fin 7)) : Fin 5 × List (Fin 7) :=
  let p := betaFun l 0
  (if h : p.1.1 < 4 then ⟨p.1.1, by omega⟩ else ⟨4, by decide⟩, p.2)

private def alphaInv (y : Fin 5 × List (Fin 7)) : List (Fin 7) :=
  (betaInv y.2 (if h : y.1.1 < 4 then ⟨y.1.1, by omega⟩ else ⟨6, by decide⟩)).2

private lemma alphaInv_alphaFun (l : List (Fin 7)) : alphaInv (alphaFun l) = l := by
  unfold alphaFun alphaInv
  rcases betaFun_zero_fst_not_mem l with h | h
  · have hj : (⟨(betaFun l 0).1.1, by omega⟩ : Fin 7) = (betaFun l 0).1 := Fin.ext rfl
    simp only [h, ↓reduceDIte, hj, betaInv_betaFun]
  · have h4 : ¬ (betaFun l 0).1.1 < 4 := by omega
    have hj : (⟨6, by decide⟩ : Fin 7) = (betaFun l 0).1 := Fin.ext h.symm
    simp only [h4, ↓reduceDIte, show ¬ (4 : ℕ) < 4 by decide, hj, betaInv_betaFun]

private lemma alphaFun_alphaInv (y : Fin 5 × List (Fin 7)) : alphaFun (alphaInv y) = y := by
  rcases y with ⟨j, l⟩
  set j7 : Fin 7 := if h : j.1 < 4 then ⟨j.1, by omega⟩ else ⟨6, by decide⟩
  have hfst0 : (betaInv l j7).1 = 0 := by
    by_cases hj : j.1 < 4
    · have hj7 : j7 = ⟨j.1, by omega⟩ := by simp [j7, hj]
      rw [hj7, betaInv_lt (by simpa using hj)]
    · have hj7 : j7 = ⟨6, by decide⟩ := by simp [j7, hj]
      rw [hj7]
      cases l with
      | nil => rfl
      | cons b t => rfl
  have hbeta : betaFun (betaInv l j7).2 0 = (j7, l) := by
    rw [← hfst0]; exact betaFun_betaInv j7 l
  have h1 : (betaFun (alphaInv (j, l)) 0).1 = j7 := congrArg Prod.fst hbeta
  have h2 : (betaFun (alphaInv (j, l)) 0).2 = l := congrArg Prod.snd hbeta
  refine Prod.ext ?_ h2
  change (if h : (betaFun (alphaInv (j, l)) 0).1.1 < 4 then
      ⟨(betaFun (alphaInv (j, l)) 0).1.1, by omega⟩ else ⟨4, by decide⟩) = j
  by_cases hj : j.1 < 4
  · have hlt : (betaFun (alphaInv (j, l)) 0).1.1 < 4 := by simp [h1, j7, hj]
    simp only [hlt, ↓reduceDIte]
    ext; simp [h1, j7, hj]
  · have hge : ¬ (betaFun (alphaInv (j, l)) 0).1.1 < 4 := by simp [h1, j7, hj]
    simp only [hge, ↓reduceDIte]
    exact Fin.ext (show (4 : ℕ) = j.1 by have := j.2; omega)

private lemma alphaFun_length_bounds (l : List (Fin 7)) :
    l.length ≤ (alphaFun l).2.length + 1 ∧ (alphaFun l).2.length ≤ l.length :=
  betaFun_length_bounds 0 l

private lemma alphaFun_dist_bounds (l₁ l₂ : List (Fin 7)) :
    listDist l₁ l₂ ≤ forestDist (alphaFun l₁) (alphaFun l₂) + 1 ∧
      forestDist (alphaFun l₁) (alphaFun l₂) ≤ listDist l₁ l₂ + 1 := by
  have hiff : (alphaFun l₁).1 = (alphaFun l₂).1 ↔ (betaFun l₁ 0).1 = (betaFun l₂ 0).1 := by
    unfold alphaFun
    rcases betaFun_zero_fst_not_mem l₁ with h₁ | h₁ <;>
      rcases betaFun_zero_fst_not_mem l₂ with h₂ | h₂
    · simp only [h₁, h₂, ↓reduceDIte, Fin.ext_iff]
    · simp only [h₁, show ¬ (betaFun l₂ 0).1.1 < 4 by omega, ↓reduceDIte, Fin.ext_iff]; omega
    · simp only [show ¬ (betaFun l₁ 0).1.1 < 4 by omega, h₂, ↓reduceDIte, Fin.ext_iff]; omega
    · simp [Fin.ext_iff, h₁, h₂]
  have hfeq : forestDist (alphaFun l₁) (alphaFun l₂) =
      forestDist (betaFun l₁ 0) (betaFun l₂ 0) := by
    simp only [forestDist, hiff]; rfl
  have hleq : listDist l₁ l₂ = forestDist ((0 : Fin 3), l₁) ((0 : Fin 3), l₂) := by
    simp [forestDist]
  rw [hfeq, hleq]
  exact betaFun_dist_bounds 0 0 l₁ l₂

private def tree47Equiv87 : Tree47 ≃ Tree87 where
  toFun
    | none => none
    | some (a, l) =>
        if h : a.1 < 3 then some (⟨a.1, by omega⟩, l)
        else let p := alphaFun l; some (⟨p.1.1 + 3, by omega⟩, p.2)
  invFun
    | none => none
    | some (b, l) =>
        if h : b.1 < 3 then some (⟨b.1, by omega⟩, l)
        else some (⟨3, by decide⟩, alphaInv (⟨b.1 - 3, by omega⟩, l))
  left_inv x := by
    cases x with
    | none => rfl
    | some p =>
      rcases p with ⟨a, l⟩
      by_cases ha : a.1 < 3
      · simp [ha]
      · have ha3 : a = ⟨3, by decide⟩ := Fin.ext (show a.1 = 3 by have := a.2; omega)
        subst ha3
        simp only [show ¬ (3 : ℕ) < 3 by decide, ↓reduceDIte,
          show ¬ ((alphaFun l).1.1 + 3 < 3) by omega]
        congr 2
        have hsub : (⟨(alphaFun l).1.1 + 3 - 3, by omega⟩ : Fin 5) = (alphaFun l).1 := by
          ext; change (alphaFun l).1.1 + 3 - 3 = _; omega
        rw [hsub, alphaInv_alphaFun]
  right_inv y := by
    cases y with
    | none => rfl
    | some q =>
      rcases q with ⟨b, l⟩
      by_cases hb : b.1 < 3
      · simp [hb]
      · simp only [hb, ↓reduceDIte, show ¬ (3 : ℕ) < 3 by decide, alphaFun_alphaInv]
        congr 2; ext; change b.1 - 3 + 3 = _; omega

private lemma tree47Equiv87_dist_bounds (x y : Tree47) :
    treeDist x y ≤ treeDist (tree47Equiv87 x) (tree47Equiv87 y) + 1 ∧
      treeDist (tree47Equiv87 x) (tree47Equiv87 y) ≤ treeDist x y + 1 := by
  have hnone : ∀ q : Fin 4 × List (Fin 7),
      treeDist none (some q) ≤ treeDist none (tree47Equiv87 (some q)) + 1 ∧
        treeDist none (tree47Equiv87 (some q)) ≤ treeDist none (some q) + 1 := by
    rintro ⟨a, l⟩
    by_cases ha : a.1 < 3
    · simp [tree47Equiv87, ha, treeDist]
    · have hlen := alphaFun_length_bounds l
      simp only [tree47Equiv87, Equiv.coe_fn_mk, ha, ↓reduceDIte, treeDist]; omega
  cases x with
  | none =>
    cases y with
    | none => simp [tree47Equiv87, treeDist]
    | some q => exact hnone q
  | some p =>
    cases y with
    | none => simpa [treeDist_comm, tree47Equiv87] using hnone p
    | some q =>
      rcases p with ⟨a₁, l₁⟩; rcases q with ⟨a₂, l₂⟩
      by_cases ha₁ : a₁.1 < 3 <;> by_cases ha₂ : a₂.1 < 3
      · have hiff : (⟨a₁.1, by omega⟩ : Fin 8) = ⟨a₂.1, by omega⟩ ↔ a₁ = a₂ := by
          simp [Fin.ext_iff]
        simp only [tree47Equiv87, Equiv.coe_fn_mk, ha₁, ha₂, ↓reduceDIte, treeDist, forestDist,
          hiff]; omega
      · have hlen := alphaFun_length_bounds l₂
        have hne_a : a₁ ≠ a₂ := fun h ↦ ha₂ (h ▸ ha₁)
        have hne_b : (⟨a₁.1, by omega⟩ : Fin 8) ≠ ⟨(alphaFun l₂).1.1 + 3, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [tree47Equiv87, Equiv.coe_fn_mk, ha₁, ha₂, ↓reduceDIte, treeDist, forestDist,
          hne_a, hne_b, ↓reduceIte]; omega
      · have hlen := alphaFun_length_bounds l₁
        have hne_a : a₁ ≠ a₂ := fun h ↦ ha₁ (h ▸ ha₂)
        have hne_b : (⟨(alphaFun l₁).1.1 + 3, by omega⟩ : Fin 8) ≠ ⟨a₂.1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp only [tree47Equiv87, Equiv.coe_fn_mk, ha₁, ha₂, ↓reduceDIte, treeDist, forestDist,
          hne_a, hne_b, ↓reduceIte]; omega
      · have ha13 : a₁ = ⟨3, by decide⟩ := Fin.ext (show a₁.1 = 3 by have := a₁.2; omega)
        have ha23 : a₂ = ⟨3, by decide⟩ := Fin.ext (show a₂.1 = 3 by have := a₂.2; omega)
        subst ha13 ha23
        have hiff : (⟨(alphaFun l₁).1.1 + 3, by omega⟩ : Fin 8) =
            ⟨(alphaFun l₂).1.1 + 3, by omega⟩ ↔ (alphaFun l₁).1 = (alphaFun l₂).1 := by
          simp only [Fin.ext_iff]; omega
        simp only [tree47Equiv87, Equiv.coe_fn_mk, ha₁, ↓reduceDIte, treeDist, forestDist,
          ↓reduceIte, hiff]
        exact alphaFun_dist_bounds l₁ l₂

end TreeBijection

/-! ### Exact Isometry `Tree87 ≃ FreeGroup (Fin 4)` -/

section Tree87Isometry

private def dir4Equiv : Fin 4 × Bool ≃ Fin 8 where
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

private def invDir4 (x : Fin 8) : Fin 8 :=
  dir4Equiv ((dir4Equiv.symm x).1, !(dir4Equiv.symm x).2)

private def predAboveFin (p x : Fin 8) : Fin 7 :=
  if hx : x.1 < p.1 then ⟨x.1, by omega⟩ else ⟨x.1 - 1, by omega⟩

private lemma succAbove_predAboveFin (p x : Fin 8) (h : x ≠ p) :
    p.succAbove (predAboveFin p x) = x := by
  unfold predAboveFin
  by_cases hx : x.1 < p.1
  · simp only [hx, ↓reduceDIte]
    rw [Fin.succAbove_of_castSucc_lt]; · rfl
    · exact hx
  · have hne : x.1 ≠ p.1 := fun heq ↦ h (Fin.ext heq)
    simp only [hx, ↓reduceDIte]
    rw [Fin.succAbove_of_le_castSucc]
    · ext; simp; omega
    · simp only [Fin.le_iff_val_le_val, Fin.val_castSucc]; omega

private lemma predAboveFin_succAbove (p : Fin 8) (c : Fin 7) :
    predAboveFin p (p.succAbove c) = c :=
  p.succAbove_right_injective (succAbove_predAboveFin p (p.succAbove c) (p.succAbove_ne c))

private def go87 (a : Fin 8) : List (Fin 7) → List (Fin 4 × Bool)
  | [] => [dir4Equiv.symm a]
  | c :: cs => dir4Equiv.symm a :: go87 ((invDir4 a).succAbove c) cs

private lemma go87_length (a : Fin 8) (l : List (Fin 7)) :
    (go87 a l).length = l.length + 1 := by
  induction l generalizing a with
  | nil => rfl
  | cons c cs ih => simp [go87, ih]

private lemma isReduced_go87 (a : Fin 8) (l : List (Fin 7)) :
    FreeGroup.IsReduced (go87 a l) := by
  induction l generalizing a with
  | nil => exact List.isChain_singleton _
  | cons c cs ih =>
    have hstep : (dir4Equiv.symm a).1 = (dir4Equiv.symm ((invDir4 a).succAbove c)).1 →
        (dir4Equiv.symm a).2 = (dir4Equiv.symm ((invDir4 a).succAbove c)).2 := by
      intro h1
      by_contra h2
      apply (invDir4 a).succAbove_ne c
      apply dir4Equiv.symm.injective
      have hinv : dir4Equiv.symm (invDir4 a) = ((dir4Equiv.symm a).1, !(dir4Equiv.symm a).2) := by
        simp [invDir4]
      rw [hinv]
      refine Prod.ext h1.symm ?_
      cases hb1 : (dir4Equiv.symm a).2 <;>
        cases hb2 : (dir4Equiv.symm ((invDir4 a).succAbove c)).2 <;> simp_all
    have hcons : ∃ rest, go87 ((invDir4 a).succAbove c) cs =
        dir4Equiv.symm ((invDir4 a).succAbove c) :: rest := by cases cs <;> exact ⟨_, rfl⟩
    obtain ⟨rest, hrest⟩ := hcons
    have hih : FreeGroup.IsReduced (dir4Equiv.symm ((invDir4 a).succAbove c) :: rest) := by
      rw [← hrest]; exact ih ((invDir4 a).succAbove c)
    rw [go87, hrest]
    exact List.isChain_cons_cons.mpr ⟨hstep, hih⟩

private lemma commonPrefixLength_go87 (a₁ a₂ : Fin 8) (l₁ l₂ : List (Fin 7)) :
    List.commonPrefixLength (go87 a₁ l₁) (go87 a₂ l₂) =
      if a₁ = a₂ then List.commonPrefixLength l₁ l₂ + 1 else 0 := by
  induction l₁ generalizing a₁ a₂ l₂ with
  | nil =>
    have hcons : ∃ rest, go87 a₂ l₂ = dir4Equiv.symm a₂ :: rest := by cases l₂ <;> exact ⟨_, rfl⟩
    obtain ⟨rest, hrest⟩ := hcons
    rw [go87, hrest, List.commonPrefixLength_cons_cons]
    by_cases ha : a₁ = a₂
    · subst ha; simp [List.commonPrefixLength_nil_left]
    · have hne : dir4Equiv.symm a₁ ≠ dir4Equiv.symm a₂ := fun h ↦ ha (dir4Equiv.symm.injective h)
      simp [ha, hne]
  | cons c₁ r₁ ih =>
    cases l₂ with
    | nil =>
      by_cases ha : a₁ = a₂
      · subst ha; simp [go87, List.commonPrefixLength_cons_cons, List.commonPrefixLength_nil_right]
      · have hne : dir4Equiv.symm a₁ ≠ dir4Equiv.symm a₂ := fun h ↦ ha (dir4Equiv.symm.injective h)
        simp [go87, List.commonPrefixLength_cons_cons, hne, ha]
    | cons c₂ r₂ =>
      by_cases ha : a₁ = a₂
      · subst ha
        rw [go87, go87, List.commonPrefixLength_cons_cons,
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ih]
        have hinj : (invDir4 a₁).succAbove c₁ = (invDir4 a₁).succAbove c₂ ↔ c₁ = c₂ :=
          (invDir4 a₁).succAbove_right_injective.eq_iff
        simp only [↓reduceIte, hinj, List.commonPrefixLength_cons_cons]
      · have hne : dir4Equiv.symm a₁ ≠ dir4Equiv.symm a₂ := fun h ↦ ha (dir4Equiv.symm.injective h)
        simp [go87, List.commonPrefixLength_cons_cons, hne, ha]

private def decode87List : Tree87 → List (Fin 4 × Bool)
  | none => []
  | some (a, l) => go87 a l

private lemma isReduced_decode87List (x : Tree87) : FreeGroup.IsReduced (decode87List x) := by
  cases x with
  | none => exact List.isChain_nil
  | some p => exact isReduced_go87 p.1 p.2

private def encode87Tail : List (Fin 4 × Bool) → Fin 8 → List (Fin 7)
  | [], _ => []
  | d' :: rest, a => predAboveFin (invDir4 a) (dir4Equiv d') :: encode87Tail rest (dir4Equiv d')

private lemma go87_encode87Tail (a : Fin 8) (w : List (Fin 4 × Bool))
    (hred : FreeGroup.IsReduced (dir4Equiv.symm a :: w)) :
    go87 a (encode87Tail w a) = dir4Equiv.symm a :: w := by
  induction w generalizing a with
  | nil => rfl
  | cons d' rest ih =>
    have hne : dir4Equiv d' ≠ invDir4 a := fun heq ↦ by
      have hd' : d' = ((dir4Equiv.symm a).1, !(dir4Equiv.symm a).2) := by
        simpa [invDir4] using congrArg dir4Equiv.symm heq
      have hstep := (List.isChain_cons_cons.mp hred).1
      rw [hd'] at hstep
      have hbad := hstep rfl
      cases hb : (dir4Equiv.symm a).2 <;> simp [hb] at hbad
    rw [encode87Tail, go87, succAbove_predAboveFin _ _ hne]
    congr 1
    have htail : FreeGroup.IsReduced (dir4Equiv.symm (dir4Equiv d') :: rest) := by
      rw [Equiv.symm_apply_apply]; exact List.IsChain.tail hred
    simpa [Equiv.symm_apply_apply] using ih (dir4Equiv d') htail

private lemma encode87Tail_go87 (a : Fin 8) (l : List (Fin 7)) :
    encode87Tail (go87 a l).tail a = l := by
  induction l generalizing a with
  | nil => rfl
  | cons c cs ih =>
    have hcons : ∃ rest, go87 ((invDir4 a).succAbove c) cs =
        dir4Equiv.symm ((invDir4 a).succAbove c) :: rest ∧
        rest = (go87 ((invDir4 a).succAbove c) cs).tail := by cases cs <;> exact ⟨_, rfl, rfl⟩
    obtain ⟨rest, hgo, hrest⟩ := hcons
    rw [go87, List.tail_cons, hgo, encode87Tail, Equiv.apply_symm_apply, predAboveFin_succAbove]
    congr 1
    rw [hrest]
    exact ih ((invDir4 a).succAbove c)

private def tree87EquivFreeGroup : Tree87 ≃ FreeGroup (Fin 4) where
  toFun x := FreeGroup.mk (decode87List x)
  invFun g :=
    match g.toWord with
    | [] => none
    | d :: rest => some (dir4Equiv d, encode87Tail rest (dir4Equiv d))
  left_inv x := by
    cases x with
    | none =>
      dsimp only
      rw [decode87List, show FreeGroup.mk ([] : List (Fin 4 × Bool)) = 1 from rfl,
        FreeGroup.toWord_one]
    | some p =>
      rcases p with ⟨a, l⟩
      have htw : (FreeGroup.mk (go87 a l)).toWord = go87 a l := by
        rw [FreeGroup.toWord_mk, (isReduced_go87 a l).reduce_eq]
      have hcons : ∃ rest, go87 a l = dir4Equiv.symm a :: rest ∧ rest = (go87 a l).tail := by
        cases l <;> exact ⟨_, rfl, rfl⟩
      obtain ⟨rest, hgo, hrest⟩ := hcons
      dsimp only
      rw [decode87List, htw, hgo]
      dsimp only
      rw [Equiv.apply_symm_apply, hrest, encode87Tail_go87]
  right_inv g := by
    dsimp only
    cases hw : g.toWord with
    | nil =>
      rw [← FreeGroup.mk_toWord (x := g), hw]; rfl
    | cons d rest =>
      dsimp only [decode87List]
      have hred : FreeGroup.IsReduced (dir4Equiv.symm (dir4Equiv d) :: rest) := by
        rw [Equiv.symm_apply_apply, ← hw]; exact FreeGroup.isReduced_toWord (x := g)
      rw [go87_encode87Tail (dir4Equiv d) rest hred, Equiv.symm_apply_apply, ← hw,
        FreeGroup.mk_toWord]

private lemma wordLength_stdGenFinset_tree87Equiv (x y : Tree87) :
    Group.wordLength (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4)))
      ((tree87EquivFreeGroup x)⁻¹ * tree87EquivFreeGroup y) = treeDist x y := by
  rw [FreeGroup.wordLength_stdGenFinset]
  have hlen := FreeGroup.length_toWord_inv_mk_mul_mk
    (isReduced_decode87List x) (isReduced_decode87List y)
  change ((FreeGroup.mk (decode87List x))⁻¹ * FreeGroup.mk (decode87List y)).toWord.length =
    treeDist x y
  cases x with
  | none =>
    cases y with
    | none =>
      simp only [decode87List, List.length_nil, List.commonPrefixLength_nil_left, treeDist]
        at hlen ⊢
      omega
    | some q =>
      rcases q with ⟨a, l⟩
      simp only [decode87List, go87_length, List.length_nil, List.commonPrefixLength_nil_left,
        treeDist] at hlen ⊢
      omega
  | some p =>
    rcases p with ⟨a₁, l₁⟩
    cases y with
    | none =>
      simp only [decode87List, go87_length, List.length_nil, List.commonPrefixLength_nil_right,
        treeDist] at hlen ⊢
      omega
    | some q =>
      rcases q with ⟨a₂, l₂⟩
      simp only [decode87List, go87_length, commonPrefixLength_go87, treeDist, forestDist]
        at hlen ⊢
      by_cases ha : a₁ = a₂
      · simp only [ha, ↓reduceIte, listDist_def] at hlen ⊢
        have hc := List.commonPrefixLength_le_length_left l₁ l₂; omega
      · simp only [ha, ↓reduceIte] at hlen ⊢; omega

/-- Explicit bijection `Tree47 ≃ FreeGroup (Fin 4)` obtained by composing the `1`-distorting tree
bijection `Tree47 ≃ Tree87` with the isometric bijection `Tree87 ≃ FreeGroup (Fin 4)`. -/
def tree47EquivFreeGroupFinFour : Tree47 ≃ FreeGroup (Fin 4) :=
  tree47Equiv87.trans tree87EquivFreeGroup

/-- The bijection `tree47EquivFreeGroupFinFour : Tree47 ≃ FreeGroup (Fin 4)` distorts distance by
at most `1` with respect to `treeDist` and `FreeGroup.stdGenFinset (Fin 4)`. -/
theorem tree47EquivFreeGroupFinFour_dist_bounds (x y : Tree47) :
    treeDist x y ≤
      Group.wordLength (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4)))
        ((tree47EquivFreeGroupFinFour x)⁻¹ * tree47EquivFreeGroupFinFour y) + 1 ∧
    Group.wordLength (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4)))
        ((tree47EquivFreeGroupFinFour x)⁻¹ * tree47EquivFreeGroupFinFour y) ≤ treeDist x y + 1 := by
  change treeDist x y ≤
      Group.wordLength (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4)))
        ((tree87EquivFreeGroup (tree47Equiv87 x))⁻¹ *
          tree87EquivFreeGroup (tree47Equiv87 y)) + 1 ∧
    Group.wordLength (FreeGroup.stdGenFinset (Fin 4) : Set (FreeGroup (Fin 4)))
        ((tree87EquivFreeGroup (tree47Equiv87 x))⁻¹ *
          tree87EquivFreeGroup (tree47Equiv87 y)) ≤ treeDist x y + 1
  simp only [wordLength_stdGenFinset_tree87Equiv]
  exact tree47Equiv87_dist_bounds x y

end Tree87Isometry

end Papers.arxiv_1005_5569

end
