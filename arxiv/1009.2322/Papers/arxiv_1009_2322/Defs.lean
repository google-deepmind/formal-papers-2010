module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Wun-Tat Chan, Francis Y. L. Chin,
   Xin Han, Ka-Cheong Lam, Hing-Fung Ting, Yong Zhang, "Deterministic Online Call Control in
   Cellular Networks and Triangle-Free Cellular Networks", arXiv:1009.2322,
   https://arxiv.org/abs/1009.2322. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Count
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith

/-!
# Online Call Control in Cellular and Triangle-Free Cellular Networks: Core Definitions

Core mathematical definitions and structural lemmas for the formalization of
*Deterministic Online Call Control in Cellular Networks and Triangle-Free Cellular Networks*
(`arXiv:1009.2322`, Sections 1–3).

## Main definitions

- `IsValidAssignment`, `acceptedCount`, `cellAcceptedCount`, `cellUsedFreqs`, `optCount`:
  interference-free frequency assignments and the optimal offline call-control objective.
- `OnlineAlg`, `OnlineAlg.ofStateful`: deterministic online call-control algorithms with
  prefix-consistent irrevocable frequency assignments.
- `ratioAt`, `asymptoticCompetitiveRatio`: the asymptotic competitive ratio
  `R_A^∞ = limsup_{n → ∞} sup_{O(σ) = n} O(σ) / A(σ)` valued in `ℝ≥0∞`.
- `CellColor`, `triGrid`, `triNeighbors`, `triColor`: the cellular network modeled as the
  triangular lattice on `ℤ × ℤ` (dual of the hexagonal tiling) together with its canonical
  3-coloring and cyclic color order `R → G → B → R`.
- `NeighborConfig`, `neighborConfig`: neighborhood classification for triangle-free induced
  subgraphs of `triGrid` (isolated, monochromatic Structure A, and bichromatic Structure B).

## Main results

- `triGrid_indep_neighbors_card_le_three`: any independent subset of a cell's neighbors in
  `triGrid` has cardinality at most `3`.
- `triangleFree_bichromatic_unique_next`, `triangleFree_bichromatic_unique_prev`: in a
  triangle-free induced subgraph of `triGrid`, every cell with neighbors of both remaining colors
  has exactly one neighbor of each color (degree `2`).
-/

public section

namespace Papers.arxiv_1009_2322

open scoped BigOperators ENNReal

section CallControl

variable {V : Type*}

/-- A frequency assignment `f` to a finite sequence of call requests `σ` in network `G` with
bandwidth `ω` is valid (interference-free) if no two distinct requests in the same cell or in
adjacent cells receive the same frequency (Section 1, Problem Statement). -/
def IsValidAssignment (G : SimpleGraph V) (ω : ℕ) (σ : List V)
    (f : Fin σ.length → Option (Fin ω)) : Prop :=
  ∀ (i j : Fin σ.length) (c : Fin ω),
    f i = some c → f j = some c → (σ[i] = σ[j] ∨ G.Adj σ[i] σ[j]) → i = j

/-- The total number of accepted requests in an assignment `f`. -/
def acceptedCount {ω : ℕ} {σ : List V} (f : Fin σ.length → Option (Fin ω)) : ℕ :=
  ((Finset.univ : Finset (Fin σ.length)).filter fun i ↦ (f i).isSome).card

/-- The number of requests accepted at cell `v` by an assignment `f`. -/
def cellAcceptedCount [DecidableEq V] {ω : ℕ} (σ : List V)
    (f : Fin σ.length → Option (Fin ω)) (v : V) : ℕ :=
  ((Finset.univ : Finset (Fin σ.length)).filter fun i ↦ σ[i] = v ∧ (f i).isSome).card

/-- The finset of frequencies assigned to requests at cell `v` by an assignment `f`. -/
def cellUsedFreqs [DecidableEq V] {ω : ℕ} (σ : List V)
    (f : Fin σ.length → Option (Fin ω)) (v : V) : Finset (Fin ω) :=
  Finset.univ.filter fun c ↦ ∃ i : Fin σ.length, σ[i] = v ∧ f i = some c

/-- The optimal offline objective `O(σ)`: the maximum number of requests in `σ` that can be
accepted by a valid frequency assignment on `G` with `ω` frequencies. -/
noncomputable def optCount (G : SimpleGraph V) (ω : ℕ) (σ : List V) : ℕ :=
  @Nat.findGreatest
    (fun k ↦ ∃ f : Fin σ.length → Option (Fin ω),
      IsValidAssignment G ω σ f ∧ acceptedCount f = k)
    (Classical.decPred _)
    σ.length

/-- Characterization of `IsValidAssignment`. -/
theorem isValidAssignment_iff {G : SimpleGraph V} {ω : ℕ} {σ : List V}
    {f : Fin σ.length → Option (Fin ω)} :
    IsValidAssignment G ω σ f ↔
      ∀ (i j : Fin σ.length) (c : Fin ω),
        f i = some c → f j = some c → (σ[i] = σ[j] ∨ G.Adj σ[i] σ[j]) → i = j :=
  Iff.rfl

/-- Explicit cardinality characterization of `acceptedCount`. -/
theorem acceptedCount_eq_card {ω : ℕ} {σ : List V} (f : Fin σ.length → Option (Fin ω)) :
    acceptedCount f = ((Finset.univ : Finset (Fin σ.length)).filter fun i ↦ (f i).isSome).card := by
  unfold acceptedCount
  rfl

/-- Rejecting every request is always a valid assignment. -/
theorem isValidAssignment_none (G : SimpleGraph V) (ω : ℕ) (σ : List V) :
    IsValidAssignment G ω σ (fun _ ↦ none) := by
  intro _ _ _ h
  simp at h

/-- The total accepted count never exceeds the number of requests. -/
theorem acceptedCount_le_length {ω : ℕ} {σ : List V} (f : Fin σ.length → Option (Fin ω)) :
    acceptedCount f ≤ σ.length := by
  unfold acceptedCount
  calc
    ((Finset.univ : Finset (Fin σ.length)).filter fun i ↦ (f i).isSome).card
        ≤ (Finset.univ : Finset (Fin σ.length)).card := Finset.card_filter_le _ _
    _ = σ.length := by simp

/-- The all-`none` assignment accepts zero requests. -/
@[simp]
theorem acceptedCount_none {ω : ℕ} {σ : List V} :
    acceptedCount (fun _ : Fin σ.length ↦ (none : Option (Fin ω))) = 0 := by
  simp [acceptedCount]

/-- There exists a valid assignment achieving `optCount G ω σ`. -/
theorem exists_opt_assignment (G : SimpleGraph V) (ω : ℕ) (σ : List V) :
    ∃ f : Fin σ.length → Option (Fin ω),
      IsValidAssignment G ω σ f ∧ acceptedCount f = optCount G ω σ := by
  unfold optCount
  let P : ℕ → Prop := fun k ↦
    ∃ f : Fin σ.length → Option (Fin ω), IsValidAssignment G ω σ f ∧ acceptedCount f = k
  have h0 : P 0 := ⟨fun _ ↦ none, isValidAssignment_none G ω σ, acceptedCount_none⟩
  exact @Nat.findGreatest_spec 0 P (Classical.decPred P) σ.length (Nat.zero_le σ.length) h0

/-- Any valid assignment accepts at most `optCount G ω σ` requests. -/
theorem acceptedCount_le_optCount {G : SimpleGraph V} {ω : ℕ} {σ : List V}
    {f : Fin σ.length → Option (Fin ω)} (hf : IsValidAssignment G ω σ f) :
    acceptedCount f ≤ optCount G ω σ := by
  unfold optCount
  let P : ℕ → Prop := fun k ↦
    ∃ g : Fin σ.length → Option (Fin ω), IsValidAssignment G ω σ g ∧ acceptedCount g = k
  exact @Nat.le_findGreatest (acceptedCount f) P (Classical.decPred P) σ.length
    (acceptedCount_le_length f) ⟨f, hf, rfl⟩

/-- `optCount G ω σ` is bounded above by the sequence length. -/
theorem optCount_le_length (G : SimpleGraph V) (ω : ℕ) (σ : List V) :
    optCount G ω σ ≤ σ.length := by
  unfold optCount
  exact @Nat.findGreatest_le
    (fun k ↦ ∃ f : Fin σ.length → Option (Fin ω),
      IsValidAssignment G ω σ f ∧ acceptedCount f = k)
    (Classical.decPred _) σ.length

/-- The optimal offline count on the empty request sequence is zero. -/
@[simp]
theorem optCount_nil (G : SimpleGraph V) (ω : ℕ) : optCount G ω [] = 0 :=
  Nat.eq_zero_of_le_zero (optCount_le_length G ω [])

/-- Membership characterization for `cellUsedFreqs`. -/
theorem mem_cellUsedFreqs_iff [DecidableEq V] {ω : ℕ} {σ : List V}
    {f : Fin σ.length → Option (Fin ω)} {v : V} {c : Fin ω} :
    c ∈ cellUsedFreqs σ f v ↔ ∃ i : Fin σ.length, σ[i] = v ∧ f i = some c := by
  simp [cellUsedFreqs]

/-- On a valid assignment, the number of frequencies used at `v` equals `cellAcceptedCount`. -/
theorem card_cellUsedFreqs_eq_cellAcceptedCount [DecidableEq V] {G : SimpleGraph V} {ω : ℕ}
    {σ : List V} {f : Fin σ.length → Option (Fin ω)} (hf : IsValidAssignment G ω σ f) (v : V) :
    (cellUsedFreqs σ f v).card = cellAcceptedCount σ f v := by
  classical
  let s : Finset (Fin σ.length) := Finset.univ.filter fun i ↦ σ[i] = v ∧ (f i).isSome
  have hs : cellAcceptedCount σ f v = s.card := rfl
  rw [hs]
  symm
  refine Finset.card_bij (fun i hi ↦ (f i).get (Finset.mem_filter.mp hi).2.2) ?_ ?_ ?_
  · intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    rw [mem_cellUsedFreqs_iff]
    exact ⟨i, hi'.1, (Option.some_get hi'.2).symm⟩
  · intro i hi j hj hij
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hfi : f i = some ((f i).get hi'.2) := (Option.some_get hi'.2).symm
    have hfj : f j = some ((f i).get hi'.2) := by
      rw [hij]
      exact (Option.some_get hj'.2).symm
    exact hf i j _ hfi hfj (Or.inl (hi'.1.trans hj'.1.symm))
  · intro c hc
    rw [mem_cellUsedFreqs_iff] at hc
    rcases hc with ⟨i, hvi, hfi⟩
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi, by simp [hfi]⟩, ?_⟩
    simp [hfi]

/-- Number of requests arriving at cell `v` in sequence `σ` (`R_v`), defined directly via
`DecidableEq` without `BEq` instance diamonds on subtypes. -/
def cellRequestCount [DecidableEq V] (σ : List V) (v : V) : ℕ :=
  ((Finset.univ : Finset (Fin σ.length)).filter fun i ↦ σ[i] = v).card

/-- `cellRequestCount` on the empty sequence is zero. -/
@[simp]
theorem cellRequestCount_nil [DecidableEq V] (v : V) : cellRequestCount [] v = 0 := by
  simp [cellRequestCount]

/-- `cellRequestCount` on a cons list. -/
theorem cellRequestCount_cons [DecidableEq V] (a : V) (l : List V) (v : V) :
    cellRequestCount (a :: l) v = (if a = v then 1 else 0) + cellRequestCount l v := by
  unfold cellRequestCount
  rw [Finset.card_filter, Finset.card_filter]
  exact (Fin.sum_univ_succ
    (f := fun i : Fin (l.length + 1) ↦ if (a :: l)[i] = v then 1 else 0)).trans rfl

/-- `cellRequestCount` is additive under list concatenation. -/
theorem cellRequestCount_append [DecidableEq V] (σ₁ σ₂ : List V) (v : V) :
    cellRequestCount (σ₁ ++ σ₂) v = cellRequestCount σ₁ v + cellRequestCount σ₂ v := by
  induction σ₁ with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, cellRequestCount_cons, cellRequestCount_cons, ih]
    omega

/-- `cellRequestCount` on a singleton list. -/
theorem cellRequestCount_singleton [DecidableEq V] (a v : V) :
    cellRequestCount [a] v = if a = v then 1 else 0 := by
  rw [cellRequestCount_cons, cellRequestCount_nil, Nat.add_zero]

/-- `cellRequestCount` on a replicated list. -/
theorem cellRequestCount_replicate [DecidableEq V] (n : ℕ) (a v : V) :
    cellRequestCount (List.replicate n a) v = if a = v then n else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, cellRequestCount_cons, ih]
    by_cases h : a = v <;> simp [h, Nat.add_comm]

/-- `cellRequestCount` agrees with `List.count` for any lawful `BEq` instance. -/
theorem cellRequestCount_eq_count [DecidableEq V] [BEq V] [LawfulBEq V] (σ : List V) (v : V) :
    cellRequestCount σ v = σ.count v := by
  induction σ with
  | nil => simp
  | cons a l ih =>
    rw [cellRequestCount_cons, List.count_cons, ih]
    by_cases h : a = v <;> simp [h, Nat.add_comm]

/-- A cell not occurring in `σ` has zero arrivals. -/
theorem cellRequestCount_eq_zero_of_notMem [DecidableEq V] {σ : List V} {v : V} (hv : v ∉ σ) :
    cellRequestCount σ v = 0 := by
  induction σ with
  | nil => simp
  | cons a l ih =>
    rw [cellRequestCount_cons]
    have hne : a ≠ v := fun h ↦ hv (h ▸ List.mem_cons_self)
    have hnl : v ∉ l := fun h ↦ hv (List.mem_cons_of_mem a h)
    simp [hne, ih hnl]

/-- The number of accepted requests at cell `v` never exceeds the number of arrivals `R_v`. -/
theorem cellAcceptedCount_le_requestCount [DecidableEq V] {ω : ℕ} (σ : List V)
    (f : Fin σ.length → Option (Fin ω)) (v : V) :
    cellAcceptedCount σ f v ≤ cellRequestCount σ v := by
  unfold cellAcceptedCount cellRequestCount
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.1

/-- The number of accepted requests at cell `v` never exceeds `σ.count v`. -/
theorem cellAcceptedCount_le_count [DecidableEq V] [BEq V] [LawfulBEq V] {ω : ℕ} (σ : List V)
    (f : Fin σ.length → Option (Fin ω)) (v : V) :
    cellAcceptedCount σ f v ≤ σ.count v := by
  rw [← cellRequestCount_eq_count]
  exact cellAcceptedCount_le_requestCount σ f v

/-- A cell receiving no requests in `σ` has zero accepted requests. -/
theorem cellAcceptedCount_eq_zero_of_notMem [DecidableEq V] {ω : ℕ} {σ : List V}
    {f : Fin σ.length → Option (Fin ω)} {v : V} (hv : v ∉ σ) :
    cellAcceptedCount σ f v = 0 := by
  have hle := cellAcceptedCount_le_requestCount σ f v
  have h0 := cellRequestCount_eq_zero_of_notMem hv
  omega

/-- Summing `cellAcceptedCount` over any finset covering `σ` yields `acceptedCount`. -/
theorem sum_cellAcceptedCount [DecidableEq V] {ω : ℕ} (σ : List V)
    (f : Fin σ.length → Option (Fin ω)) (s : Finset V) (hs : ∀ v ∈ σ, v ∈ s) :
    ∑ v ∈ s, cellAcceptedCount σ f v = acceptedCount f := by
  unfold cellAcceptedCount acceptedCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, _, hsome⟩
      exact hsome
    · intro hsome
      exact ⟨σ[i], hs σ[i] (List.getElem_mem i.isLt), rfl, hsome⟩
  · intro u _ v _ huv
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hu hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact huv (hu.1.symm.trans hv.1)

/-- In a valid assignment, each cell uses at most `ω` frequencies. -/
theorem cellAcceptedCount_le_bandwidth [DecidableEq V] {G : SimpleGraph V} {ω : ℕ} {σ : List V}
    {f : Fin σ.length → Option (Fin ω)} (hf : IsValidAssignment G ω σ f) (v : V) :
    cellAcceptedCount σ f v ≤ ω := by
  rw [← card_cellUsedFreqs_eq_cellAcceptedCount hf v]
  calc
    (cellUsedFreqs σ f v).card ≤ (Finset.univ : Finset (Fin ω)).card :=
      Finset.card_le_univ _
    _ = ω := by simp

/-- In a valid assignment, adjacent cells use disjoint sets of frequencies. -/
theorem disjoint_cellUsedFreqs_of_adj [DecidableEq V] {G : SimpleGraph V} {ω : ℕ} {σ : List V}
    {f : Fin σ.length → Option (Fin ω)} (hf : IsValidAssignment G ω σ f) {u v : V}
    (huv : G.Adj u v) :
    Disjoint (cellUsedFreqs σ f u) (cellUsedFreqs σ f v) := by
  rw [Finset.disjoint_left]
  intro c hcu hcv
  rw [mem_cellUsedFreqs_iff] at hcu hcv
  rcases hcu with ⟨i, hui, hfi⟩
  rcases hcv with ⟨j, hvj, hfj⟩
  have hadj : G.Adj σ[i] σ[j] := hui.symm ▸ hvj.symm ▸ huv
  have hij : i = j := hf i j c hfi hfj (Or.inr hadj)
  subst hij
  exact G.loopless.irrefl _ hadj

/-- In a valid assignment, two adjacent cells together accept at most `ω` requests. -/
theorem cellAcceptedCount_add_le_bandwidth_of_adj [DecidableEq V] {G : SimpleGraph V} {ω : ℕ}
    {σ : List V} {f : Fin σ.length → Option (Fin ω)} (hf : IsValidAssignment G ω σ f) {u v : V}
    (huv : G.Adj u v) :
    cellAcceptedCount σ f u + cellAcceptedCount σ f v ≤ ω := by
  rw [← card_cellUsedFreqs_eq_cellAcceptedCount hf u,
    ← card_cellUsedFreqs_eq_cellAcceptedCount hf v,
    ← Finset.card_union_of_disjoint (disjoint_cellUsedFreqs_of_adj hf huv)]
  calc
    (cellUsedFreqs σ f u ∪ cellUsedFreqs σ f v).card ≤ (Finset.univ : Finset (Fin ω)).card :=
      Finset.card_le_univ _
    _ = ω := by simp

/-- A deterministic online call control algorithm on graph `G` with `ω` frequencies.
Each arriving request at `v` is decided deterministically from the prefix of previous requests
`hist`, producing an irrevocable interference-free assignment on every finite sequence. -/
@[ext]
structure OnlineAlg (G : SimpleGraph V) (ω : ℕ) where
  /-- Decision on an arriving request at cell `v` given the prior request prefix `hist`. -/
  decide : List V → V → Option (Fin ω)
  /-- Every finite execution yields an interference-free assignment. -/
  valid : ∀ σ : List V, IsValidAssignment G ω σ (fun i ↦ decide (σ.take i.val) σ[i])

/-- The assignment produced by running online algorithm `A` on request sequence `σ`. -/
def OnlineAlg.run {G : SimpleGraph V} {ω : ℕ} (A : OnlineAlg G ω) (σ : List V) :
    Fin σ.length → Option (Fin ω) :=
  fun i ↦ A.decide (σ.take i.val) σ[i]

/-- Running an online algorithm always produces a valid assignment. -/
theorem OnlineAlg.valid_run {G : SimpleGraph V} {ω : ℕ} (A : OnlineAlg G ω) (σ : List V) :
    IsValidAssignment G ω σ (A.run σ) :=
  A.valid σ

/-- Total number of requests accepted by online algorithm `A` on sequence `σ`. -/
def OnlineAlg.accepted {G : SimpleGraph V} {ω : ℕ} (A : OnlineAlg G ω) (σ : List V) : ℕ :=
  acceptedCount (A.run σ)

/-- Number of requests accepted by `A` at cell `v` on sequence `σ`. -/
def OnlineAlg.cellAccepted [DecidableEq V] {G : SimpleGraph V} {ω : ℕ}
    (A : OnlineAlg G ω) (σ : List V) (v : V) : ℕ :=
  cellAcceptedCount σ (A.run σ) v

/-- Frequencies assigned by `A` at cell `v` on sequence `σ`. -/
def OnlineAlg.cellFreqs [DecidableEq V] {G : SimpleGraph V} {ω : ℕ}
    (A : OnlineAlg G ω) (σ : List V) (v : V) : Finset (Fin ω) :=
  cellUsedFreqs σ (A.run σ) v

/-- The trivial always-reject online algorithm witnesses inhabitation of `OnlineAlg`. -/
instance instInhabitedOnlineAlg (G : SimpleGraph V) (ω : ℕ) : Inhabited (OnlineAlg G ω) where
  default := ⟨fun _ _ ↦ none, fun σ ↦ isValidAssignment_none G ω σ⟩

/-- Online causality (prefix consistency): appending future requests never alters past
decisions. -/
theorem OnlineAlg.run_append_left {G : SimpleGraph V} {ω : ℕ} (A : OnlineAlg G ω)
    (σ₁ σ₂ : List V) (i : Fin σ₁.length) :
    A.run (σ₁ ++ σ₂) ⟨i.val, by simp [Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)]⟩ =
      A.run σ₁ i := by
  unfold OnlineAlg.run
  have htake : (σ₁ ++ σ₂).take i.val = σ₁.take i.val :=
    List.take_append_of_le_length (Nat.le_of_lt i.isLt)
  have hget : (σ₁ ++ σ₂)[i.val]'(by simp [Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)]) =
      σ₁[i.val] :=
    List.getElem_append_left i.isLt
  simp [htake, hget]

/-- Frequencies already assigned at cell `v` remain assigned after further requests arrive. -/
theorem OnlineAlg.cellFreqs_subset_append [DecidableEq V] {G : SimpleGraph V} {ω : ℕ}
    (A : OnlineAlg G ω) (σ₁ σ₂ : List V) (v : V) :
    A.cellFreqs σ₁ v ⊆ A.cellFreqs (σ₁ ++ σ₂) v := by
  intro c hc
  rw [OnlineAlg.cellFreqs, mem_cellUsedFreqs_iff] at hc ⊢
  rcases hc with ⟨i, hvi, hfi⟩
  refine ⟨⟨i.val, by simp [Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)]⟩, ?_, ?_⟩
  · simpa [List.getElem_append_left i.isLt] using hvi
  · rw [A.run_append_left σ₁ σ₂ i]
    exact hfi

/-- The number of accepted calls at `v` is monotone under extending the request sequence. -/
theorem OnlineAlg.cellAccepted_le_append [DecidableEq V] {G : SimpleGraph V} {ω : ℕ}
    (A : OnlineAlg G ω) (σ₁ σ₂ : List V) (v : V) :
    A.cellAccepted σ₁ v ≤ A.cellAccepted (σ₁ ++ σ₂) v := by
  unfold OnlineAlg.cellAccepted
  rw [← card_cellUsedFreqs_eq_cellAcceptedCount (A.valid_run σ₁) v,
    ← card_cellUsedFreqs_eq_cellAcceptedCount (A.valid_run (σ₁ ++ σ₂)) v]
  exact Finset.card_le_card (A.cellFreqs_subset_append σ₁ σ₂ v)

/-- Any online algorithm accepts at most `optCount G ω σ` requests. -/
theorem OnlineAlg.accepted_le_optCount {G : SimpleGraph V} {ω : ℕ}
    (A : OnlineAlg G ω) (σ : List V) :
    A.accepted σ ≤ optCount G ω σ :=
  acceptedCount_le_optCount (A.valid_run σ)

/-- The number of frequencies assigned by `A` at `v` equals `A.cellAccepted σ v`. -/
theorem OnlineAlg.card_cellFreqs_eq_cellAccepted [DecidableEq V] {G : SimpleGraph V} {ω : ℕ}
    (A : OnlineAlg G ω) (σ : List V) (v : V) :
    (A.cellFreqs σ v).card = A.cellAccepted σ v :=
  card_cellUsedFreqs_eq_cellAcceptedCount (A.valid_run σ) v

/-- `A.cellAccepted σ v` never exceeds the number of arrivals `cellRequestCount σ v`. -/
theorem OnlineAlg.cellAccepted_le_requestCount [DecidableEq V] {G : SimpleGraph V} {ω : ℕ}
    (A : OnlineAlg G ω) (σ : List V) (v : V) :
    A.cellAccepted σ v ≤ cellRequestCount σ v :=
  cellAcceptedCount_le_requestCount σ (A.run σ) v

/-- A cell receiving no requests in `σ` has zero accepted requests under `A`. -/
theorem OnlineAlg.cellAccepted_eq_zero_of_notMem [DecidableEq V] {G : SimpleGraph V} {ω : ℕ}
    (A : OnlineAlg G ω) {σ : List V} {v : V} (hv : v ∉ σ) :
    A.cellAccepted σ v = 0 :=
  cellAcceptedCount_eq_zero_of_notMem hv

/-- Summing `A.cellAccepted σ v` over any finset covering `σ` yields `A.accepted σ`. -/
theorem OnlineAlg.sum_cellAccepted [DecidableEq V] {G : SimpleGraph V} {ω : ℕ}
    (A : OnlineAlg G ω) (σ : List V) (s : Finset V) (hs : ∀ v ∈ σ, v ∈ s) :
    ∑ v ∈ s, A.cellAccepted σ v = A.accepted σ :=
  sum_cellAcceptedCount σ (A.run σ) s hs

/-- Adjacent cells hold disjoint sets of frequencies under `A`. -/
theorem OnlineAlg.disjoint_cellFreqs_of_adj [DecidableEq V] {G : SimpleGraph V} {ω : ℕ}
    (A : OnlineAlg G ω) (σ : List V) {u v : V} (huv : G.Adj u v) :
    Disjoint (A.cellFreqs σ u) (A.cellFreqs σ v) :=
  disjoint_cellUsedFreqs_of_adj (A.valid_run σ) huv

/-- Adjacent cells together accept at most `ω` requests under `A`. -/
theorem OnlineAlg.cellAccepted_add_le_bandwidth_of_adj [DecidableEq V] {G : SimpleGraph V} {ω : ℕ}
    (A : OnlineAlg G ω) (σ : List V) {u v : V} (huv : G.Adj u v) :
    A.cellAccepted σ u + A.cellAccepted σ v ≤ ω :=
  cellAcceptedCount_add_le_bandwidth_of_adj (A.valid_run σ) huv

/-- If `A.cellAccepted σ v < cellRequestCount σ v`, then some request at `v` was rejected. -/
theorem OnlineAlg.exists_none_of_cellAccepted_lt_requestCount [DecidableEq V]
    {G : SimpleGraph V} {ω : ℕ} (A : OnlineAlg G ω) (σ : List V) (v : V)
    (hlt : A.cellAccepted σ v < cellRequestCount σ v) :
    ∃ i : Fin σ.length, σ[i] = v ∧ A.run σ i = none := by
  by_contra hno
  push Not at hno
  have hge : cellRequestCount σ v ≤ A.cellAccepted σ v := by
    unfold cellRequestCount OnlineAlg.cellAccepted cellAcceptedCount
    refine Finset.card_le_card ?_
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi, Option.isSome_iff_ne_none.mpr (hno i hi)⟩
  omega

/-- Availability predicate for stateful online call-control algorithms: frequency `c` is
available at cell `v` given accepted `(cell, freq)` history `st` if neither `v` nor any
neighbor of `v` already holds `c`. -/
def isAvailable (G : SimpleGraph V) {ω : ℕ} (st : List (V × Fin ω)) (v : V) (c : Fin ω) : Prop :=
  ∀ p ∈ st, (p.1 = v ∨ G.Adj p.1 v) → p.2 ≠ c

/-- Characterization of `isAvailable`. -/
theorem isAvailable_iff {G : SimpleGraph V} {ω : ℕ} {st : List (V × Fin ω)} {v : V} {c : Fin ω} :
    isAvailable G st v c ↔ ∀ p ∈ st, (p.1 = v ∨ G.Adj p.1 v) → p.2 ≠ c :=
  Iff.rfl

instance instDecidableIsAvailable [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ω : ℕ} (st : List (V × Fin ω)) (v : V) (c : Fin ω) :
    Decidable (isAvailable G st v c) :=
  inferInstanceAs (Decidable (∀ p ∈ st, (p.1 = v ∨ G.Adj p.1 v) → p.2 ≠ c))

/-- Execute a stateful step function over a request prefix, recording all accepted
`(cell, frequency)` pairs. -/
def runState {ω : ℕ} (step : List (V × Fin ω) → V → Option (Fin ω)) :
    List V → List (V × Fin ω) :=
  List.foldl (fun st v ↦
    match step st v with
    | none => st
    | some c => (v, c) :: st) []

/-- `runState` on the empty sequence is empty. -/
@[simp]
theorem runState_nil {ω : ℕ} (step : List (V × Fin ω) → V → Option (Fin ω)) :
    runState step [] = [] := by
  unfold runState
  rfl

/-- Appending a single request updates `runState` by one step. -/
theorem runState_append_singleton {ω : ℕ} (step : List (V × Fin ω) → V → Option (Fin ω))
    (σ : List V) (v : V) :
    runState step (σ ++ [v]) =
      match step (runState step σ) v with
      | none => runState step σ
      | some c => (v, c) :: runState step σ := by
  unfold runState
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- Membership in `runState` is monotone under appending a single request. -/
theorem mem_runState_append_singleton_of_mem {ω : ℕ}
    {step : List (V × Fin ω) → V → Option (Fin ω)} {σ : List V} {v : V} {p : V × Fin ω}
    (hp : p ∈ runState step σ) :
    p ∈ runState step (σ ++ [v]) := by
  rw [runState_append_singleton]
  cases step (runState step σ) v with
  | none => exact hp
  | some c => exact List.mem_cons_of_mem (v, c) hp

/-- Membership in `runState` is monotone under appending any suffix. -/
theorem mem_runState_append_of_mem {ω : ℕ}
    {step : List (V × Fin ω) → V → Option (Fin ω)} {σ₁ σ₂ : List V} {p : V × Fin ω}
    (hp : p ∈ runState step σ₁) :
    p ∈ runState step (σ₁ ++ σ₂) := by
  induction σ₂ using List.reverseRecOn with
  | nil => simpa using hp
  | append_singleton l a ih =>
    rw [← List.append_assoc]
    exact mem_runState_append_singleton_of_mem ih

/-- Exact characterization of pairs stored in `runState`: a pair `(v, c)` belongs to
`runState step σ` iff some request index `i` at cell `v` was assigned `c`. -/
theorem mem_runState_iff {ω : ℕ} (step : List (V × Fin ω) → V → Option (Fin ω))
    (σ : List V) (p : V × Fin ω) :
    p ∈ runState step σ ↔
      ∃ i : Fin σ.length, σ[i] = p.1 ∧ step (runState step (σ.take i.val)) σ[i] = some p.2 := by
  induction σ using List.reverseRecOn with
  | nil =>
    simp [runState]
  | append_singleton l a ih =>
    rw [runState_append_singleton]
    constructor
    · intro hp
      cases hstep : step (runState step l) a with
      | none =>
        rw [hstep] at hp
        rcases (ih.mp hp) with ⟨i, hpi, hsi⟩
        refine ⟨⟨i.val, by simp [Nat.lt_succ_of_lt i.isLt]⟩, ?_, ?_⟩
        · simpa [List.getElem_append_left i.isLt] using hpi
        · rw [List.take_append_of_le_length (Nat.le_of_lt i.isLt)]
          simpa [List.getElem_append_left i.isLt] using hsi
      | some c =>
        rw [hstep] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · refine ⟨⟨l.length, by simp⟩, by simp, ?_⟩
          simpa [List.take_append_of_le_length (le_refl l.length)] using hstep
        · rcases (ih.mp hp') with ⟨i, hpi, hsi⟩
          refine ⟨⟨i.val, by simp [Nat.lt_succ_of_lt i.isLt]⟩, ?_, ?_⟩
          · simpa [List.getElem_append_left i.isLt] using hpi
          · rw [List.take_append_of_le_length (Nat.le_of_lt i.isLt)]
            simpa [List.getElem_append_left i.isLt] using hsi
    · rintro ⟨i, hpi, hsi⟩
      by_cases hilt : i.val < l.length
      · have hpi' : l[i.val] = p.1 := by
          simpa [List.getElem_append_left hilt] using hpi
        have hsi' : step (runState step (l.take i.val)) l[i.val] = some p.2 := by
          rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hsi
          simpa [List.getElem_append_left hilt] using hsi
        have hp' : p ∈ runState step l := ih.mpr ⟨⟨i.val, hilt⟩, hpi', hsi'⟩
        cases step (runState step l) a with
        | none => exact hp'
        | some c => exact List.mem_cons_of_mem _ hp'
      · have hieq : i.val = l.length := by
          have := i.isLt
          simp only [List.length_append, List.length_singleton] at this
          omega
        have ha : a = p.1 := by
          simpa [hieq] using hpi
        have hstep : step (runState step l) a = some p.2 := by
          have htake : (l ++ [a]).take i.val = l := by
            simp [hieq]
          simpa [htake, hieq] using hsi
        rw [hstep]
        rcases p with ⟨p1, p2⟩
        simp only at ha
        subst ha
        exact List.mem_cons_self

/-- Construct a valid `OnlineAlg G ω` from any availability-respecting stateful step function. -/
def OnlineAlg.ofStateful (G : SimpleGraph V) (ω : ℕ)
    (step : List (V × Fin ω) → V → Option (Fin ω))
    (hstep : ∀ st v c, step st v = some c → isAvailable G st v c) :
    OnlineAlg G ω where
  decide hist v := step (runState step hist) v
  valid σ := by
    intro i j c hfi hfj hrel
    by_contra hij
    wlog hlt : i.val < j.val generalizing i j
    · have hgt : j.val < i.val := by
        have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        omega
      have hrel' : σ[j] = σ[i] ∨ G.Adj σ[j] σ[i] :=
        hrel.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)
      exact this j i hfj hfi hrel' (Ne.symm hij) hgt
    have hmem : (σ[i], c) ∈ runState step (σ.take j.val) := by
      rw [mem_runState_iff]
      have hlen : (σ.take j.val).length = j.val := List.length_take_of_le (Nat.le_of_lt j.isLt)
      refine ⟨⟨i.val, by omega⟩, ?_, ?_⟩
      · simp [List.getElem_take]
      · have htake : (σ.take j.val).take i.val = σ.take i.val := by
          rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
        simpa [htake, List.getElem_take] using hfi
    have havail := hstep (runState step (σ.take j.val)) σ[j] c hfj
    exact havail (σ[i], c) hmem hrel rfl

/-- Decision of a stateful online algorithm at step `i`. -/
theorem OnlineAlg.run_ofStateful {G : SimpleGraph V} {ω : ℕ}
    (step : List (V × Fin ω) → V → Option (Fin ω))
    (hstep : ∀ st v c, step st v = some c → isAvailable G st v c)
    (σ : List V) (i : Fin σ.length) :
    (OnlineAlg.ofStateful G ω step hstep).run σ i = step (runState step (σ.take i.val)) σ[i] := by
  unfold OnlineAlg.run OnlineAlg.ofStateful
  rfl

/-- Frequencies assigned by a stateful algorithm at cell `v` are precisely those recorded in
`runState`. -/
theorem OnlineAlg.mem_cellFreqs_ofStateful_iff [DecidableEq V] {G : SimpleGraph V} {ω : ℕ}
    (step : List (V × Fin ω) → V → Option (Fin ω))
    (hstep : ∀ st v c, step st v = some c → isAvailable G st v c)
    (σ : List V) (v : V) (c : Fin ω) :
    c ∈ (OnlineAlg.ofStateful G ω step hstep).cellFreqs σ v ↔ (v, c) ∈ runState step σ := by
  rw [OnlineAlg.cellFreqs, mem_cellUsedFreqs_iff, mem_runState_iff]
  rfl

/-- On any list of pairwise distinct, pairwise non-adjacent cells receiving `ω` requests each,
there exists a valid assignment accepting all `cells.length * ω` requests. -/
theorem exists_valid_on_indep_cells (G : SimpleGraph V) (ω : ℕ)
    (cells : List V) (hnd : cells.Nodup) (hind : ∀ u ∈ cells, ∀ v ∈ cells, ¬ G.Adj u v) :
    let σ := cells.flatMap fun v ↦ List.replicate ω v
    ∃ f : Fin σ.length → Option (Fin ω),
      IsValidAssignment G ω σ f ∧ acceptedCount f = cells.length * ω := by
  intro σ
  have hlen : σ.length = cells.length * ω := by
    simp [σ, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
  by_cases hω : 0 < ω
  · let f : Fin σ.length → Option (Fin ω) := fun i ↦ some ⟨i.val % ω, Nat.mod_lt i.val hω⟩
    have hcell_get :
        ∀ (l : List V) (k : ℕ) (hk : k < (l.flatMap fun v ↦ List.replicate ω v).length),
          (l.flatMap fun v ↦ List.replicate ω v)[k] =
            l[k / ω]'(by
              have hll : (l.flatMap fun v ↦ List.replicate ω v).length = l.length * ω := by
                simp [List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul]
              rw [hll] at hk
              exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) := by
      intro l
      induction l with
      | nil => intro k hk; simp at hk
      | cons a t iht =>
        intro k hk
        simp only [List.flatMap_cons] at hk ⊢
        by_cases hkw : k < ω
        · rw [List.getElem_append_left (by simpa using hkw), List.getElem_replicate]
          have hdiv0 : k / ω = 0 := Nat.div_eq_of_lt hkw
          simp [hdiv0]
        · have hge : ω ≤ k := Nat.le_of_not_lt hkw
          rw [List.getElem_append_right (by simpa using hge)]
          simp only [List.length_replicate]
          rw [iht (k - ω) (by
            simpa using Nat.sub_lt_left_of_lt_add hge (by simpa [Nat.add_comm] using hk))]
          have hdiv_succ : k / ω = (k - ω) / ω + 1 := by
            have := Nat.div_eq_sub_div hω hge
            omega
          simp [hdiv_succ]
    refine ⟨f, ?_, ?_⟩
    · intro i j c hi hj hrel
      have hmod : i.val % ω = j.val % ω := by
        have := Option.some.inj (hi.trans hj.symm)
        exact congrArg Fin.val this
      have hi_cell : σ[i] = cells[i.val / ω]'(Nat.div_lt_of_lt_mul
          (by rw [Nat.mul_comm, ← hlen]; exact i.isLt)) := hcell_get cells i.val i.isLt
      have hj_cell : σ[j] = cells[j.val / ω]'(Nat.div_lt_of_lt_mul
          (by rw [Nat.mul_comm, ← hlen]; exact j.isLt)) := hcell_get cells j.val j.isLt
      have hi_lt : i.val / ω < cells.length :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hlen]; exact i.isLt)
      have hj_lt : j.val / ω < cells.length :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hlen]; exact j.isLt)
      rcases hrel with heq | hadj
      · rw [hi_cell, hj_cell] at heq
        have hdiv : i.val / ω = j.val / ω := (List.Nodup.getElem_inj_iff hnd).mp heq
        exact Fin.ext (by rw [← Nat.div_add_mod i.val ω, ← Nat.div_add_mod j.val ω, hdiv, hmod])
      · rw [hi_cell, hj_cell] at hadj
        exact False.elim (hind _ (List.getElem_mem hi_lt) _ (List.getElem_mem hj_lt) hadj)
    · unfold acceptedCount
      have hfilt : ((Finset.univ : Finset (Fin σ.length)).filter fun i ↦ (f i).isSome) =
          Finset.univ := by
        ext i
        simp [f]
      rw [hfilt, Finset.card_univ, Fintype.card_fin, hlen]
  · have hω0 : ω = 0 := Nat.eq_zero_of_not_pos hω
    subst hω0
    refine ⟨fun _ ↦ none, isValidAssignment_none G 0 σ, ?_⟩
    simp

/-- Worst-case ratio `O(σ) / A(σ)` over all request sequences `σ` with `O(σ) = n`, valued in
`ℝ≥0∞`. If `A(σ) = 0` while `O(σ) = n > 0`, the ratio is `⊤`; if no sequence achieves
`O(σ) = n`, the supremum is `0`. -/
noncomputable def ratioAt (G : SimpleGraph V) (ω : ℕ) (A : OnlineAlg G ω) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (σ : List V) (_ : optCount G ω σ = n),
    (optCount G ω σ : ℝ≥0∞) / (A.accepted σ : ℝ≥0∞)

/-- The asymptotic competitive ratio
`R_A^∞ = limsup_{n → ∞} sup_{O(σ) = n} O(σ) / A(σ)` (Section 1, Performance Measure). -/
noncomputable def asymptoticCompetitiveRatio (G : SimpleGraph V) (ω : ℕ)
    (A : OnlineAlg G ω) : ℝ≥0∞ :=
  Filter.limsup (ratioAt G ω A) Filter.atTop

/-- A universal multiplicative bound `p * O(σ) ≤ q * A(σ)` implies `R_A^∞ ≤ q / p`. -/
theorem asymptoticCompetitiveRatio_le_of_mul_le {G : SimpleGraph V} {ω : ℕ}
    {A : OnlineAlg G ω} {p q : ℕ} (hp : 0 < p)
    (hbound : ∀ σ : List V, p * optCount G ω σ ≤ q * A.accepted σ) :
    asymptoticCompetitiveRatio G ω A ≤ (q : ℝ≥0∞) / (p : ℝ≥0∞) := by
  unfold asymptoticCompetitiveRatio
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  refine Filter.Eventually.of_forall fun n ↦ ?_
  unfold ratioAt
  refine iSup_le fun σ ↦ iSup_le fun _ ↦ ?_
  by_cases hopt0 : optCount G ω σ = 0
  · simp [hopt0]
  · have hopt_pos : 0 < optCount G ω σ := Nat.pos_of_ne_zero hopt0
    have hmul := hbound σ
    have halg_pos : 0 < A.accepted σ := by
      by_contra h0
      have halg0 : A.accepted σ = 0 := Nat.eq_zero_of_not_pos h0
      rw [halg0, Nat.mul_zero] at hmul
      have : 0 < p * optCount G ω σ := Nat.mul_pos hp hopt_pos
      omega
    have hp_ne : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    have hp_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
    have ha_ne : (A.accepted σ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt halg_pos)
    have ha_top : (A.accepted σ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.div_le_iff_le_mul (Or.inl ha_ne) (Or.inl ha_top),
      div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl hp_ne) (Or.inl hp_top)]
    have hcast : ((p * optCount G ω σ : ℕ) : ℝ≥0∞) ≤ ((q * A.accepted σ : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr hmul
    simpa [Nat.cast_mul, mul_comm] using hcast

/-- Unboundedly large instances achieving `q * A(σ) ≤ p * O(σ)` imply `q / p ≤ R_A^∞`. -/
theorem le_asymptoticCompetitiveRatio_of_unbounded {G : SimpleGraph V} {ω : ℕ}
    {A : OnlineAlg G ω} {p q : ℕ} (hp : 0 < p)
    (hlb : ∀ N : ℕ, ∃ σ : List V,
      N ≤ optCount G ω σ ∧ 0 < optCount G ω σ ∧ q * A.accepted σ ≤ p * optCount G ω σ) :
    (q : ℝ≥0∞) / (p : ℝ≥0∞) ≤ asymptoticCompetitiveRatio G ω A := by
  unfold asymptoticCompetitiveRatio
  refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [Filter.frequently_atTop]
  intro N
  rcases hlb N with ⟨σ, hN, hopt_pos, hmul⟩
  refine ⟨optCount G ω σ, hN, ?_⟩
  unfold ratioAt
  refine le_trans ?_ (le_iSup₂_of_le σ rfl le_rfl)
  by_cases halg0 : A.accepted σ = 0
  · have hopt_ne : (optCount G ω σ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hopt_pos)
    simp [halg0, ENNReal.div_zero hopt_ne]
  · have hp_ne : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
    have hp_top : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
    have ha_ne : (A.accepted σ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr halg0
    have ha_top : (A.accepted σ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.div_le_iff_le_mul (Or.inl hp_ne) (Or.inl hp_top),
      div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl ha_ne) (Or.inl ha_top)]
    have hcast : ((q * A.accepted σ : ℕ) : ℝ≥0∞) ≤ ((p * optCount G ω σ : ℕ) : ℝ≥0∞) :=
      Nat.cast_le.mpr hmul
    simpa [Nat.cast_mul, mul_comm] using hcast

end CallControl

section CellularNetwork

/-- The three base colors `{R, G, B}` of a cellular network, equipped with the cyclic order
`R → G → B → R` (Sections 2 and 3). -/
inductive CellColor : Type
  | R
  | G
  | B
  deriving DecidableEq, Repr

instance instFintypeCellColor : Fintype CellColor where
  elems := {.R, .G, .B}
  complete c := by cases c <;> simp

/-- Cyclic successor in the order `R → G → B → R`. -/
def CellColor.next : CellColor → CellColor
  | .R => .G
  | .G => .B
  | .B => .R

/-- Cyclic predecessor in the order `R → G → B → R`. -/
def CellColor.prev : CellColor → CellColor
  | .R => .B
  | .G => .R
  | .B => .G

/-- Successor is distinct from the color itself. -/
theorem CellColor.next_ne (c : CellColor) : c.next ≠ c := by
  cases c <;> decide

/-- Predecessor is distinct from the color itself. -/
theorem CellColor.prev_ne (c : CellColor) : c.prev ≠ c := by
  cases c <;> decide

/-- Successor and predecessor are distinct. -/
theorem CellColor.next_ne_prev (c : CellColor) : c.next ≠ c.prev := by
  cases c <;> decide

/-- `prev` is a left inverse to `next`. -/
@[simp]
theorem CellColor.prev_next (c : CellColor) : c.next.prev = c := by
  cases c <;> rfl

/-- `next` is a left inverse to `prev`. -/
@[simp]
theorem CellColor.next_prev (c : CellColor) : c.prev.next = c := by
  cases c <;> rfl

/-- Applying `next` twice equals `prev`. -/
@[simp]
theorem CellColor.next_next (c : CellColor) : c.next.next = c.prev := by
  cases c <;> rfl

/-- Applying `prev` twice equals `next`. -/
@[simp]
theorem CellColor.prev_prev (c : CellColor) : c.prev.prev = c.next := by
  cases c <;> rfl

/-- Every color other than `c` is either `c.next` or `c.prev`. -/
theorem CellColor.eq_next_or_prev_of_ne {c d : CellColor} (h : d ≠ c) :
    d = c.next ∨ d = c.prev := by
  cases c <;> cases d <;> simp_all [CellColor.next, CellColor.prev]

/-- Adjacency relation of the cellular network (triangular lattice on `ℤ × ℤ`, dual to the
hexagonal cell tiling): each cell `(x, y)` has the six neighbors
`(x ± 1, y)`, `(x, y ± 1)`, `(x + 1, y - 1)`, and `(x - 1, y + 1)`. -/
def triAdj (u v : ℤ × ℤ) : Prop :=
  (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨
  (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) ∨
  (v.1 - u.1 = -1 ∧ v.2 - u.2 = 1) ∨
  (v.1 - u.1 = -1 ∧ v.2 - u.2 = 0) ∨
  (v.1 - u.1 = 0 ∧ v.2 - u.2 = -1) ∨
  (v.1 - u.1 = 1 ∧ v.2 - u.2 = -1)

/-- Explicit coordinate characterization of `triAdj`. -/
theorem triAdj_iff (u v : ℤ × ℤ) :
    triAdj u v ↔
      (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨
      (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) ∨
      (v.1 - u.1 = -1 ∧ v.2 - u.2 = 1) ∨
      (v.1 - u.1 = -1 ∧ v.2 - u.2 = 0) ∨
      (v.1 - u.1 = 0 ∧ v.2 - u.2 = -1) ∨
      (v.1 - u.1 = 1 ∧ v.2 - u.2 = -1) := by
  unfold triAdj
  rfl

instance instDecidableRelTriAdj : DecidableRel triAdj :=
  fun u v ↦ decidable_of_iff' _ (triAdj_iff u v)

/-- The cellular network graph (infinite triangular lattice on `ℤ × ℤ`). -/
def triGrid : SimpleGraph (ℤ × ℤ) where
  Adj := triAdj
  symm := ⟨fun u v h ↦ by
    rw [triAdj_iff] at h ⊢
    omega⟩
  loopless := ⟨fun u h ↦ by
    rw [triAdj_iff] at h
    omega⟩

/-- Adjacency in `triGrid` coincides with `triAdj`. -/
theorem triGrid_adj_iff (u v : ℤ × ℤ) : triGrid.Adj u v ↔ triAdj u v := by
  unfold triGrid
  rfl

instance instDecidableRelTriGridAdj : DecidableRel triGrid.Adj :=
  fun u v ↦ decidable_of_iff' _ (triGrid_adj_iff u v)

/-- Explicit list of the six neighbors of `u = (x, y)` in cyclic order around `u`. -/
def triNeighborList (u : ℤ × ℤ) : List (ℤ × ℤ) :=
  [(u.1 + 1, u.2), (u.1, u.2 + 1), (u.1 - 1, u.2 + 1),
   (u.1 - 1, u.2), (u.1, u.2 - 1), (u.1 + 1, u.2 - 1)]

/-- The finset of the six neighbors of cell `u` in `triGrid`. -/
def triNeighbors (u : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (triNeighborList u).toFinset

/-- Membership in `triNeighbors u` is equivalent to adjacency in `triGrid`. -/
theorem mem_triNeighbors_iff (u v : ℤ × ℤ) : v ∈ triNeighbors u ↔ triGrid.Adj u v := by
  rw [triGrid_adj_iff, triAdj_iff]
  simp only [triNeighbors, triNeighborList, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false]
  rcases u with ⟨ux, uy⟩
  rcases v with ⟨vx, vy⟩
  simp only [Prod.mk.injEq]
  omega

/-- Every cell in the cellular network has exactly 6 neighbors. -/
theorem card_triNeighbors (u : ℤ × ℤ) : (triNeighbors u).card = 6 := by
  rcases u with ⟨x, y⟩
  unfold triNeighbors triNeighborList
  rw [List.toFinset_card_of_nodup]
  · rfl
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
      List.nodup_nil, not_or, not_and, not_false_eq_true, and_true]
    repeat (first | apply And.intro | omega)

/-- Color assignment `(x - y) mod 3` for the cellular network. -/
def triColorFun (u : ℤ × ℤ) : CellColor :=
  match (u.1 - u.2) % 3 with
  | 0 => .R
  | 1 => .G
  | _ => .B

/-- `triColorFun` assigns distinct colors to adjacent cells. -/
theorem triColorFun_adj_ne {u v : ℤ × ℤ} (h : triGrid.Adj u v) :
    triColorFun u ≠ triColorFun v := by
  rw [triGrid_adj_iff, triAdj_iff] at h
  unfold triColorFun
  have hmod : (v.1 - v.2) % 3 = (u.1 - u.2 + 1) % 3 ∨
      (v.1 - v.2) % 3 = (u.1 - u.2 + 2) % 3 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; omega
    · right; omega
    · left; omega
    · right; omega
    · left; omega
    · right; omega
  have hu : (u.1 - u.2) % 3 = 0 ∨ (u.1 - u.2) % 3 = 1 ∨ (u.1 - u.2) % 3 = 2 := by omega
  rcases hu with hu0 | hu1 | hu2 <;> rcases hmod with hm | hm
  · have hv : (v.1 - v.2) % 3 = 1 := by omega
    simp [hu0, hv]
  · have hv : (v.1 - v.2) % 3 = 2 := by omega
    simp [hu0, hv]
  · have hv : (v.1 - v.2) % 3 = 2 := by omega
    simp [hu1, hv]
  · have hv : (v.1 - v.2) % 3 = 0 := by omega
    simp [hu1, hv]
  · have hv : (v.1 - v.2) % 3 = 0 := by omega
    simp [hu2, hv]
  · have hv : (v.1 - v.2) % 3 = 1 := by omega
    simp [hu2, hv]

/-- The canonical proper 3-coloring of `triGrid`. -/
def triColor : triGrid.Coloring CellColor :=
  SimpleGraph.Coloring.mk triColorFun (fun h ↦ triColorFun_adj_ne h)

/-- Evaluating `triColor` equals `triColorFun`. -/
@[simp]
theorem triColor_apply (u : ℤ × ℤ) : triColor u = triColorFun u := by
  unfold triColor
  rfl

/-- Explicit colors of the six neighbors of `u`: alternating `next` and `prev`. -/
theorem triColor_neighbors (u : ℤ × ℤ) :
    triColor (u.1 + 1, u.2) = (triColor u).next ∧
    triColor (u.1, u.2 + 1) = (triColor u).prev ∧
    triColor (u.1 - 1, u.2 + 1) = (triColor u).next ∧
    triColor (u.1 - 1, u.2) = (triColor u).prev ∧
    triColor (u.1, u.2 - 1) = (triColor u).next ∧
    triColor (u.1 + 1, u.2 - 1) = (triColor u).prev := by
  simp only [triColor_apply, triColorFun]
  have hu : (u.1 - u.2) % 3 = 0 ∨ (u.1 - u.2) % 3 = 1 ∨ (u.1 - u.2) % 3 = 2 := by omega
  rcases hu with h | h | h
  · have h1 : (u.1 + 1 - u.2) % 3 = 1 := by omega
    have h2 : (u.1 - (u.2 + 1)) % 3 = 2 := by omega
    have h3 : (u.1 - 1 - (u.2 + 1)) % 3 = 1 := by omega
    have h4 : (u.1 - 1 - u.2) % 3 = 2 := by omega
    have h5 : (u.1 - (u.2 - 1)) % 3 = 1 := by omega
    have h6 : (u.1 + 1 - (u.2 - 1)) % 3 = 2 := by omega
    simp [h, h1, h2, h3, h4, h5, h6, CellColor.next, CellColor.prev]
  · have h1 : (u.1 + 1 - u.2) % 3 = 2 := by omega
    have h2 : (u.1 - (u.2 + 1)) % 3 = 0 := by omega
    have h3 : (u.1 - 1 - (u.2 + 1)) % 3 = 2 := by omega
    have h4 : (u.1 - 1 - u.2) % 3 = 0 := by omega
    have h5 : (u.1 - (u.2 - 1)) % 3 = 2 := by omega
    have h6 : (u.1 + 1 - (u.2 - 1)) % 3 = 0 := by omega
    simp [h, h1, h2, h3, h4, h5, h6, CellColor.next, CellColor.prev]
  · have h1 : (u.1 + 1 - u.2) % 3 = 0 := by omega
    have h2 : (u.1 - (u.2 + 1)) % 3 = 1 := by omega
    have h3 : (u.1 - 1 - (u.2 + 1)) % 3 = 0 := by omega
    have h4 : (u.1 - 1 - u.2) % 3 = 1 := by omega
    have h5 : (u.1 - (u.2 - 1)) % 3 = 0 := by omega
    have h6 : (u.1 + 1 - (u.2 - 1)) % 3 = 1 := by omega
    simp [h, h1, h2, h3, h4, h5, h6, CellColor.next, CellColor.prev]

/-- Any independent set inside the 6-neighborhood of a cell in `triGrid` has size at most 3
(underlies Fact 3 / `fact:safe` in Section 2). -/
theorem triGrid_indep_neighbors_card_le_three (u : ℤ × ℤ) (T : Finset (ℤ × ℤ))
    (hsub : T ⊆ triNeighbors u) (hind : ∀ a ∈ T, ∀ b ∈ T, ¬ triGrid.Adj a b) :
    T.card ≤ 3 := by
  let p₁ : Finset (ℤ × ℤ) := {(u.1 + 1, u.2), (u.1, u.2 + 1)}
  let p₂ : Finset (ℤ × ℤ) := {(u.1 - 1, u.2 + 1), (u.1 - 1, u.2)}
  let p₃ : Finset (ℤ × ℤ) := {(u.1, u.2 - 1), (u.1 + 1, u.2 - 1)}
  have hcov : T ⊆ (T ∩ p₁) ∪ (T ∩ p₂) ∪ (T ∩ p₃) := by
    intro v hv
    have hmem := hsub hv
    rw [mem_triNeighbors_iff, triGrid_adj_iff, triAdj_iff] at hmem
    simp only [Finset.mem_union, Finset.mem_inter, p₁, p₂, p₃, Finset.mem_insert,
      Finset.mem_singleton]
    rcases v with ⟨vx, vy⟩
    simp only [Prod.mk.injEq]
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; left; exact ⟨hv, Or.inl ⟨by omega, by omega⟩⟩
    · left; left; exact ⟨hv, Or.inr ⟨by omega, by omega⟩⟩
    · left; right; exact ⟨hv, Or.inl ⟨by omega, by omega⟩⟩
    · left; right; exact ⟨hv, Or.inr ⟨by omega, by omega⟩⟩
    · right; exact ⟨hv, Or.inl ⟨by omega, by omega⟩⟩
    · right; exact ⟨hv, Or.inr ⟨by omega, by omega⟩⟩
  have hpair : ∀ (a b : ℤ × ℤ), triGrid.Adj a b → (T ∩ {a, b}).card ≤ 1 := by
    intro a b hab
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
    · rfl
    · exact False.elim (hind _ hx.1 _ hy.1 hab)
    · exact False.elim (hind _ hx.1 _ hy.1 hab.symm)
    · rfl
  have hc1 : (T ∩ p₁).card ≤ 1 := hpair _ _ (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega)
  have hc2 : (T ∩ p₂).card ≤ 1 := hpair _ _ (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega)
  have hc3 : (T ∩ p₃).card ≤ 1 := hpair _ _ (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega)
  calc
    T.card ≤ ((T ∩ p₁) ∪ (T ∩ p₂) ∪ (T ∩ p₃)).card := Finset.card_le_card hcov
    _ ≤ ((T ∩ p₁) ∪ (T ∩ p₂)).card + (T ∩ p₃).card := Finset.card_union_le _ _
    _ ≤ (T ∩ p₁).card + (T ∩ p₂).card + (T ∩ p₃).card :=
      Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 1 + 1 + 1 := by omega
    _ = 3 := rfl

/-- The finset of neighbors of cell `u` inside an induced subgraph `triGrid.induce S`. -/
noncomputable def inducedNeighbors (S : Set (ℤ × ℤ)) (u : S) : Finset S :=
  let _ := Classical.decPred (· ∈ S)
  ((triNeighbors u.1).filter (· ∈ S)).attach.map
    ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, by
      intro x y h
      exact Subtype.ext (congrArg (Subtype.val : S → ℤ × ℤ) h)⟩

/-- Membership in `inducedNeighbors S u` is equivalent to adjacency in `triGrid.induce S`. -/
theorem mem_inducedNeighbors_iff (S : Set (ℤ × ℤ)) (u v : S) :
    v ∈ inducedNeighbors S u ↔ (triGrid.induce S).Adj u v := by
  classical
  unfold inducedNeighbors
  simp only [Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨⟨w, hw⟩, hvw⟩
    have hmem : w ∈ triNeighbors u.1 := (Finset.mem_filter.mp hw).1
    rw [mem_triNeighbors_iff] at hmem
    have hval : w = v.1 := congrArg (Subtype.val : S → ℤ × ℤ) hvw
    change triGrid.Adj u.1 v.1
    rw [← hval]
    exact hmem
  · intro hadj
    have hmem : v.1 ∈ triNeighbors u.1 := (mem_triNeighbors_iff u.1 v.1).mpr hadj
    refine ⟨⟨v.1, Finset.mem_filter.mpr ⟨hmem, v.2⟩⟩, Subtype.ext rfl⟩

/-- Every independent subset of `inducedNeighbors S u` has cardinality at most 3. -/
theorem induced_indep_neighbors_card_le_three (S : Set (ℤ × ℤ)) (u : S) (T : Finset S)
    (hsub : T ⊆ inducedNeighbors S u)
    (hind : ∀ a ∈ T, ∀ b ∈ T, ¬ (triGrid.induce S).Adj a b) :
    T.card ≤ 3 := by
  let emb : S ↪ ℤ × ℤ := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← Finset.card_map emb]
  refine triGrid_indep_neighbors_card_le_three u.1 (T.map emb) ?_ ?_
  · intro w hw
    rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact (mem_triNeighbors_iff u.1 v.1).mpr ((mem_inducedNeighbors_iff S u v).mp (hsub hv))
  · intro a ha b hb
    rcases Finset.mem_map.mp ha with ⟨va, hva, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨vb, hvb, rfl⟩
    exact hind va hva vb hvb

/-- The induced 3-coloring of any induced subgraph `triGrid.induce S`. -/
def inducedColor (S : Set (ℤ × ℤ)) : (triGrid.induce S).Coloring CellColor :=
  SimpleGraph.Coloring.mk (fun v : S ↦ triColor v.1) (fun h ↦ triColor.valid h)

/-- Evaluating `inducedColor` returns the underlying `triColor`. -/
@[simp]
theorem inducedColor_apply (S : Set (ℤ × ℤ)) (v : S) : inducedColor S v = triColor v.1 := by
  unfold inducedColor
  rfl

/-- Predicate: `u` has at least one neighbor in `S` of color `(triColor u).next`. -/
def HasNextNeighbor (S : Set (ℤ × ℤ)) (u : S) : Prop :=
  ∃ v : S, (triGrid.induce S).Adj u v ∧ triColor v.1 = (triColor u.1).next

/-- Predicate: `u` has at least one neighbor in `S` of color `(triColor u).prev`. -/
def HasPrevNeighbor (S : Set (ℤ × ℤ)) (u : S) : Prop :=
  ∃ v : S, (triGrid.induce S).Adj u v ∧ triColor v.1 = (triColor u.1).prev

/-- Characterization of `HasNextNeighbor`. -/
theorem hasNextNeighbor_iff (S : Set (ℤ × ℤ)) (u : S) :
    HasNextNeighbor S u ↔
      ∃ v : S, (triGrid.induce S).Adj u v ∧ triColor v.1 = (triColor u.1).next := by
  unfold HasNextNeighbor
  rfl

/-- Characterization of `HasPrevNeighbor`. -/
theorem hasPrevNeighbor_iff (S : Set (ℤ × ℤ)) (u : S) :
    HasPrevNeighbor S u ↔
      ∃ v : S, (triGrid.induce S).Adj u v ∧ triColor v.1 = (triColor u.1).prev := by
  unfold HasPrevNeighbor
  rfl

/-- Local neighborhood configuration of a cell in a triangle-free cellular network (Section 3,
Figure 3 and Algorithm CACO2):
- `isolated`: no neighbors;
- `structureANext`: non-empty neighborhood, all neighbors have color `X.next`
  (Structure A, `X → Y`);
- `structureAPrev`: non-empty neighborhood, all neighbors have color `X.prev`
  (Structure A, `Y → X`);
- `structureB`: neighbors of both colors `X.next` and `X.prev` (Structure B). -/
inductive NeighborConfig : Type
  | isolated
  | structureANext
  | structureAPrev
  | structureB
  deriving DecidableEq, Repr

/-- Classify a cell `u` in `triGrid.induce S` into its `NeighborConfig`. -/
noncomputable def neighborConfig (S : Set (ℤ × ℤ)) (u : S) : NeighborConfig :=
  match Classical.propDecidable (HasNextNeighbor S u),
        Classical.propDecidable (HasPrevNeighbor S u) with
  | isFalse _, isFalse _ => .isolated
  | isTrue _,  isFalse _ => .structureANext
  | isFalse _, isTrue _  => .structureAPrev
  | isTrue _,  isTrue _  => .structureB

/-- Characterization of `neighborConfig = .isolated`. -/
theorem neighborConfig_eq_isolated_iff (S : Set (ℤ × ℤ)) (u : S) :
    neighborConfig S u = .isolated ↔ ¬ HasNextNeighbor S u ∧ ¬ HasPrevNeighbor S u := by
  unfold neighborConfig
  cases Classical.propDecidable (HasNextNeighbor S u) <;>
    cases Classical.propDecidable (HasPrevNeighbor S u) <;> simp_all

/-- Characterization of `neighborConfig = .structureANext`. -/
theorem neighborConfig_eq_structureANext_iff (S : Set (ℤ × ℤ)) (u : S) :
    neighborConfig S u = .structureANext ↔ HasNextNeighbor S u ∧ ¬ HasPrevNeighbor S u := by
  unfold neighborConfig
  cases Classical.propDecidable (HasNextNeighbor S u) <;>
    cases Classical.propDecidable (HasPrevNeighbor S u) <;> simp_all

/-- Characterization of `neighborConfig = .structureAPrev`. -/
theorem neighborConfig_eq_structureAPrev_iff (S : Set (ℤ × ℤ)) (u : S) :
    neighborConfig S u = .structureAPrev ↔ ¬ HasNextNeighbor S u ∧ HasPrevNeighbor S u := by
  unfold neighborConfig
  cases Classical.propDecidable (HasNextNeighbor S u) <;>
    cases Classical.propDecidable (HasPrevNeighbor S u) <;> simp_all

/-- Characterization of `neighborConfig = .structureB`. -/
theorem neighborConfig_eq_structureB_iff (S : Set (ℤ × ℤ)) (u : S) :
    neighborConfig S u = .structureB ↔ HasNextNeighbor S u ∧ HasPrevNeighbor S u := by
  unfold neighborConfig
  cases Classical.propDecidable (HasNextNeighbor S u) <;>
    cases Classical.propDecidable (HasPrevNeighbor S u) <;> simp_all

/-- An isolated cell has no neighbors in `triGrid.induce S`. -/
theorem not_adj_of_neighborConfig_isolated {S : Set (ℤ × ℤ)} {u v : S}
    (hiso : neighborConfig S u = .isolated) : ¬ (triGrid.induce S).Adj u v := by
  intro hadj
  rw [neighborConfig_eq_isolated_iff] at hiso
  rcases CellColor.eq_next_or_prev_of_ne (triColor.valid hadj).symm with hnext | hprev
  · exact hiso.1 ⟨v, hadj, hnext⟩
  · exact hiso.2 ⟨v, hadj, hprev⟩

/-- Every neighbor of a `structureANext` cell has color `next`. -/
theorem color_of_adj_structureANext {S : Set (ℤ × ℤ)} {u v : S}
    (hcfg : neighborConfig S u = .structureANext) (hadj : (triGrid.induce S).Adj u v) :
    triColor v.1 = (triColor u.1).next := by
  rw [neighborConfig_eq_structureANext_iff] at hcfg
  rcases CellColor.eq_next_or_prev_of_ne (triColor.valid hadj).symm with hnext | hprev
  · exact hnext
  · exact False.elim (hcfg.2 ⟨v, hadj, hprev⟩)

/-- Every neighbor of a `structureAPrev` cell has color `prev`. -/
theorem color_of_adj_structureAPrev {S : Set (ℤ × ℤ)} {u v : S}
    (hcfg : neighborConfig S u = .structureAPrev) (hadj : (triGrid.induce S).Adj u v) :
    triColor v.1 = (triColor u.1).prev := by
  rw [neighborConfig_eq_structureAPrev_iff] at hcfg
  rcases CellColor.eq_next_or_prev_of_ne (triColor.valid hadj).symm with hnext | hprev
  · exact False.elim (hcfg.1 ⟨v, hadj, hnext⟩)
  · exact hprev

/-- Every cell in a triangle-free induced subgraph of `triGrid` has degree at most 3. -/
theorem triangleFree_card_inducedNeighbors_le_three {S : Set (ℤ × ℤ)}
    (hTF : (triGrid.induce S).CliqueFree 3) (u : S) :
    (inducedNeighbors S u).card ≤ 3 := by
  refine induced_indep_neighbors_card_le_three S u (inducedNeighbors S u) Finset.Subset.rfl ?_
  intro a ha b hb hab
  have hua : (triGrid.induce S).Adj u a := (mem_inducedNeighbors_iff S u a).mp ha
  have hub : (triGrid.induce S).Adj u b := (mem_inducedNeighbors_iff S u b).mp hb
  exact (triGrid.induce S).isIndepSet_neighborSet_of_triangleFree hTF u hua hub
    ((triGrid.induce S).ne_of_adj hab) hab

/-- In a triangle-free induced subgraph of `triGrid`, if cell `u` has neighbors of both colors
`next` and `prev`, then those two neighbors are opposite in the 6-neighborhood of `u`; in
particular, the neighbor of color `next` is unique. -/
theorem triangleFree_bichromatic_unique_next {S : Set (ℤ × ℤ)}
    (hTF : (triGrid.induce S).CliqueFree 3) {u v₁ v₂ w : S}
    (hv₁ : (triGrid.induce S).Adj u v₁) (hv₂ : (triGrid.induce S).Adj u v₂)
    (hw : (triGrid.induce S).Adj u w)
    (hcv₁ : triColor v₁.1 = (triColor u.1).next)
    (hcv₂ : triColor v₂.1 = (triColor u.1).next)
    (hcw : triColor w.1 = (triColor u.1).prev) :
    v₁ = v₂ := by
  have hind : ∀ a b : S, (triGrid.induce S).Adj u a → (triGrid.induce S).Adj u b →
      ¬ triGrid.Adj a.1 b.1 := by
    intro a b ha hb hab
    exact (triGrid.induce S).isIndepSet_neighborSet_of_triangleFree hTF u ha hb
      ((triGrid.induce S).ne_of_adj hab) hab
  have h1 := hind v₁ w hv₁ hw
  have h2 := hind v₂ w hv₂ hw
  have hcn := triColor_neighbors u.1
  have hne : (triColor u.1).next ≠ (triColor u.1).prev := CellColor.next_ne_prev _
  have hmem₁ : v₁.1 ∈ triNeighbors u.1 := (mem_triNeighbors_iff u.1 v₁.1).mpr hv₁
  have hmem₂ : v₂.1 ∈ triNeighbors u.1 := (mem_triNeighbors_iff u.1 v₂.1).mpr hv₂
  have hmemw : w.1 ∈ triNeighbors u.1 := (mem_triNeighbors_iff u.1 w.1).mpr hw
  simp only [triNeighbors, triNeighborList, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false] at hmem₁ hmem₂ hmemw
  apply Subtype.ext
  rcases hmem₁ with h | h | h | h | h | h <;> rw [h] at hcv₁ h1
  · rcases hmemw with hw' | hw' | hw' | hw' | hw' | hw' <;> rw [hw'] at hcw h1 h2
    · exact False.elim (hne (hcn.1.symm.trans hcw))
    · exact False.elim (h1 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
    · exact False.elim (hne (hcn.2.2.1.symm.trans hcw))
    · rcases hmem₂ with h' | h' | h' | h' | h' | h' <;> rw [h'] at hcv₂ h2
      · rw [h, h']
      · exact False.elim (hne (hcv₂.symm.trans hcn.2.1))
      · exact False.elim (h2 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
      · exact False.elim (hne (hcv₂.symm.trans hcn.2.2.2.1))
      · exact False.elim (h2 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
      · exact False.elim (hne (hcv₂.symm.trans hcn.2.2.2.2.2))
    · exact False.elim (hne (hcn.2.2.2.2.1.symm.trans hcw))
    · exact False.elim (h1 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
  · exact False.elim (hne (hcv₁.symm.trans hcn.2.1))
  · rcases hmemw with hw' | hw' | hw' | hw' | hw' | hw' <;> rw [hw'] at hcw h1 h2
    · exact False.elim (hne (hcn.1.symm.trans hcw))
    · exact False.elim (h1 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
    · exact False.elim (hne (hcn.2.2.1.symm.trans hcw))
    · exact False.elim (h1 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
    · exact False.elim (hne (hcn.2.2.2.2.1.symm.trans hcw))
    · rcases hmem₂ with h' | h' | h' | h' | h' | h' <;> rw [h'] at hcv₂ h2
      · exact False.elim (h2 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
      · exact False.elim (hne (hcv₂.symm.trans hcn.2.1))
      · rw [h, h']
      · exact False.elim (hne (hcv₂.symm.trans hcn.2.2.2.1))
      · exact False.elim (h2 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
      · exact False.elim (hne (hcv₂.symm.trans hcn.2.2.2.2.2))
  · exact False.elim (hne (hcv₁.symm.trans hcn.2.2.2.1))
  · rcases hmemw with hw' | hw' | hw' | hw' | hw' | hw' <;> rw [hw'] at hcw h1 h2
    · exact False.elim (hne (hcn.1.symm.trans hcw))
    · rcases hmem₂ with h' | h' | h' | h' | h' | h' <;> rw [h'] at hcv₂ h2
      · exact False.elim (h2 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
      · exact False.elim (hne (hcv₂.symm.trans hcn.2.1))
      · exact False.elim (h2 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
      · exact False.elim (hne (hcv₂.symm.trans hcn.2.2.2.1))
      · rw [h, h']
      · exact False.elim (hne (hcv₂.symm.trans hcn.2.2.2.2.2))
    · exact False.elim (hne (hcn.2.2.1.symm.trans hcw))
    · exact False.elim (h1 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
    · exact False.elim (hne (hcn.2.2.2.2.1.symm.trans hcw))
    · exact False.elim (h1 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
  · exact False.elim (hne (hcv₁.symm.trans hcn.2.2.2.2.2))

/-- Symmetric uniqueness: in a triangle-free induced subgraph of `triGrid`, if cell `u` has
neighbors of both colors `next` and `prev`, then the neighbor of color `prev` is unique. -/
theorem triangleFree_bichromatic_unique_prev {S : Set (ℤ × ℤ)}
    (hTF : (triGrid.induce S).CliqueFree 3) {u v w₁ w₂ : S}
    (hv : (triGrid.induce S).Adj u v)
    (hw₁ : (triGrid.induce S).Adj u w₁) (hw₂ : (triGrid.induce S).Adj u w₂)
    (hcv : triColor v.1 = (triColor u.1).next)
    (hcw₁ : triColor w₁.1 = (triColor u.1).prev)
    (hcw₂ : triColor w₂.1 = (triColor u.1).prev) :
    w₁ = w₂ := by
  have hind : ∀ a b : S, (triGrid.induce S).Adj u a → (triGrid.induce S).Adj u b →
      ¬ triGrid.Adj a.1 b.1 := by
    intro a b ha hb hab
    exact (triGrid.induce S).isIndepSet_neighborSet_of_triangleFree hTF u ha hb
      ((triGrid.induce S).ne_of_adj hab) hab
  have h1 := hind v w₁ hv hw₁
  have h2 := hind v w₂ hv hw₂
  have hcn := triColor_neighbors u.1
  have hne : (triColor u.1).next ≠ (triColor u.1).prev := CellColor.next_ne_prev _
  have hmemv : v.1 ∈ triNeighbors u.1 := (mem_triNeighbors_iff u.1 v.1).mpr hv
  have hmem₁ : w₁.1 ∈ triNeighbors u.1 := (mem_triNeighbors_iff u.1 w₁.1).mpr hw₁
  have hmem₂ : w₂.1 ∈ triNeighbors u.1 := (mem_triNeighbors_iff u.1 w₂.1).mpr hw₂
  simp only [triNeighbors, triNeighborList, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false] at hmemv hmem₁ hmem₂
  apply Subtype.ext
  rcases hmemv with hv' | hv' | hv' | hv' | hv' | hv' <;> rw [hv'] at hcv h1 h2
  · rcases hmem₁ with h₁ | h₁ | h₁ | h₁ | h₁ | h₁ <;> rw [h₁] at hcw₁ h1
    · exact False.elim (hne (hcn.1.symm.trans hcw₁))
    · exact False.elim (h1 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
    · exact False.elim (hne (hcn.2.2.1.symm.trans hcw₁))
    · rcases hmem₂ with h₂ | h₂ | h₂ | h₂ | h₂ | h₂ <;> rw [h₂] at hcw₂ h2
      · exact False.elim (hne (hcn.1.symm.trans hcw₂))
      · exact False.elim (h2 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
      · exact False.elim (hne (hcn.2.2.1.symm.trans hcw₂))
      · rw [h₁, h₂]
      · exact False.elim (hne (hcn.2.2.2.2.1.symm.trans hcw₂))
      · exact False.elim (h2 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
    · exact False.elim (hne (hcn.2.2.2.2.1.symm.trans hcw₁))
    · exact False.elim (h1 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
  · exact False.elim (hne (hcv.symm.trans hcn.2.1))
  · rcases hmem₁ with h₁ | h₁ | h₁ | h₁ | h₁ | h₁ <;> rw [h₁] at hcw₁ h1
    · exact False.elim (hne (hcn.1.symm.trans hcw₁))
    · exact False.elim (h1 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
    · exact False.elim (hne (hcn.2.2.1.symm.trans hcw₁))
    · exact False.elim (h1 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
    · exact False.elim (hne (hcn.2.2.2.2.1.symm.trans hcw₁))
    · rcases hmem₂ with h₂ | h₂ | h₂ | h₂ | h₂ | h₂ <;> rw [h₂] at hcw₂ h2
      · exact False.elim (hne (hcn.1.symm.trans hcw₂))
      · exact False.elim (h2 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
      · exact False.elim (hne (hcn.2.2.1.symm.trans hcw₂))
      · exact False.elim (h2 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
      · exact False.elim (hne (hcn.2.2.2.2.1.symm.trans hcw₂))
      · rw [h₁, h₂]
  · exact False.elim (hne (hcv.symm.trans hcn.2.2.2.1))
  · rcases hmem₁ with h₁ | h₁ | h₁ | h₁ | h₁ | h₁ <;> rw [h₁] at hcw₁ h1
    · exact False.elim (hne (hcn.1.symm.trans hcw₁))
    · rcases hmem₂ with h₂ | h₂ | h₂ | h₂ | h₂ | h₂ <;> rw [h₂] at hcw₂ h2
      · exact False.elim (hne (hcn.1.symm.trans hcw₂))
      · rw [h₁, h₂]
      · exact False.elim (hne (hcn.2.2.1.symm.trans hcw₂))
      · exact False.elim (h2 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
      · exact False.elim (hne (hcn.2.2.2.2.1.symm.trans hcw₂))
      · exact False.elim (h2 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
    · exact False.elim (hne (hcn.2.2.1.symm.trans hcw₁))
    · exact False.elim (h1 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
    · exact False.elim (hne (hcn.2.2.2.2.1.symm.trans hcw₁))
    · exact False.elim (h1 (by rw [triGrid_adj_iff, triAdj_iff]; dsimp; omega))
  · exact False.elim (hne (hcv.symm.trans hcn.2.2.2.2.2))

/-- In a triangle-free induced subgraph of `triGrid`, every `structureB` cell has degree 2:
it has exactly one neighbor of color `next` and one neighbor of color `prev`. -/
theorem triangleFree_structureB_card_two {S : Set (ℤ × ℤ)}
    (hTF : (triGrid.induce S).CliqueFree 3) {u : S}
    (hcfg : neighborConfig S u = .structureB) :
    ∃ v w : S,
      (triGrid.induce S).Adj u v ∧ (triGrid.induce S).Adj u w ∧
      triColor v.1 = (triColor u.1).next ∧ triColor w.1 = (triColor u.1).prev ∧
      v ≠ w ∧ inducedNeighbors S u = {v, w} := by
  rw [neighborConfig_eq_structureB_iff] at hcfg
  rcases hcfg.1 with ⟨v, hv, hcv⟩
  rcases hcfg.2 with ⟨w, hw, hcw⟩
  have hne : v ≠ w := by
    intro h
    subst h
    exact CellColor.next_ne_prev (triColor u.1) (hcv.symm.trans hcw)
  refine ⟨v, w, hv, hw, hcv, hcw, hne, ?_⟩
  ext x
  simp only [mem_inducedNeighbors_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    rcases CellColor.eq_next_or_prev_of_ne (triColor.valid hx).symm with hcx | hcx
    · exact Or.inl (triangleFree_bichromatic_unique_next hTF hx hv hw hcx hcv hcw)
    · exact Or.inr (triangleFree_bichromatic_unique_prev hTF hv hx hw hcv hcx hcw)
  · rintro (rfl | rfl)
    · exact hv
    · exact hw

end CellularNetwork

end Papers.arxiv_1009_2322

end
