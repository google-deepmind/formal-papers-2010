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
# Extended Stability, Unobserved Confounders, and Sequential Randomization

Formalization of Sections 6.1 and 6.2.1 of `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`),
introducing extended information bases with unobserved sequential confounders, extended stability,
extended positivity, observable control strategies, and regaining simple stability under sequential
randomization under standard Lean axioms.

## Main declarations

- **Extended sequential carriers and filtrations**: `ExtSeqVar`, `extSeqSpace`, `extSeqPiEquiv`,
  `obsSeqEmbedding`, `extObsProj`, `extObsMarginalDist`, `confounderPrefix`, `extObsHistAfterAct`,
  `extObsHistBeforeAct`, `extHistAfterAct`, `extActSet`, `isSimpleStable_extObsMarginalDist_iff`.
- **Extended stability, positivity, and control strategies**: `IsExtendedStable`,
  `HasExtObsStability`, `IsExtendedStable.hasExtObsStability`, `HasExtendedPositivity`,
  `HasExtendedPositivity.isDiscreteAbsCont_extObsMarginalDist`, `IsExtControlStrategy`,
  `isExtControlStrategy_of_isDeterministicRegime`.
- **Sequential randomization**: `HasSeqRandomization`,
  `hasSeqRandomization_iff_forall_isExtControlStrategy`,
  `crossRegimeIndep_obs_confounderPrefix_of_hasSeqRandomization`,
  `isSimpleStable_extObsMarginalDist_of_hasSeqRandomization`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:ext}`, `\label{eq:controlpar}`: `ExtSeqVar`,
  `extSeqSpace`, `extObsMarginalDist`, `IsExtendedStable`, `HasExtObsStability`,
  `HasExtendedPositivity`, `IsExtControlStrategy`, `isExtControlStrategy_of_isDeterministicRegime`.
- `\label{cond:pa1}`, `\label{eq:sr3}`: `HasSeqRandomization`,
  `crossRegimeIndep_obs_confounderPrefix_of_hasSeqRandomization`,
  `isSimpleStable_extObsMarginalDist_of_hasSeqRandomization`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph Function ProbabilityTheory Relation
open scoped BigOperators

/-! ### 1. Extended Sequential Information Base, Stability, Positivity, and Control Strategies -/

section ExtendedCarriers
universe u

/-- Extended sequential variable index `SeqVar N ⊕ Fin (N + 1)` on an `N`-stage horizon:
`Sum.inl v` indexes observable domain variables `v : SeqVar N` (`Sum.inl (Sum.inl i)` for `L_{i+1}`
with `Y ≡ L_{N+1}` at `Fin.last N`, and `Sum.inl (Sum.inr j)` for `A_{j+1}`), while `Sum.inr i`
(`i : Fin (N + 1)`) indexes unobserved sequential confounder `U_{i+1}` (with `PUnit` modeling an
empty confounder slot such as `U_{N+1} = ∅`). -/
abbrev ExtSeqVar (N : ℕ) : Type := SeqVar N ⊕ Fin (N + 1)

/-- Coordinate state space on `ExtSeqVar N` assigning `seqSpace L A v` to `Sum.inl v` and `U i` to
`Sum.inr i`. -/
def extSeqSpace {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (U : Fin (N + 1) → Type u) : ExtSeqVar N → Type u
  | Sum.inl v => seqSpace L A v
  | Sum.inr i => U i

/-- Definitional unfolding of `extSeqSpace`. -/
lemma extSeqSpace_def {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (U : Fin (N + 1) → Type u) :
    extSeqSpace L A U = fun | Sum.inl v => seqSpace L A v | Sum.inr i => U i := rfl

@[simp, grind =] lemma extSeqSpace_inl {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (U : Fin (N + 1) → Type u) (v : SeqVar N) :
    extSeqSpace L A U (Sum.inl v) = seqSpace L A v := rfl

@[simp, grind =] lemma extSeqSpace_inr {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (U : Fin (N + 1) → Type u) (i : Fin (N + 1)) :
    extSeqSpace L A U (Sum.inr i) = U i := rfl

/-- Finite state-space instance on `extSeqSpace L A U w` when all `L i`, `A j`, and `U i` are
finite. -/
instance instFintypeExtSeqSpace {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {U : Fin (N + 1) → Type u} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)] :
    ∀ w : ExtSeqVar N, Fintype (extSeqSpace L A U w)
  | Sum.inl v => inferInstanceAs (Fintype (seqSpace L A v))
  | Sum.inr i => inferInstanceAs (Fintype (U i))

/-- Nonemptiness instance on `extSeqSpace L A U w` when all `L i`, `A j`, and `U i` are
nonempty. -/
instance instNonemptyExtSeqSpace {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {U : Fin (N + 1) → Type u} [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)] [∀ i, Nonempty (U i)] :
    ∀ w : ExtSeqVar N, Nonempty (extSeqSpace L A U w)
  | Sum.inl v => inferInstanceAs (Nonempty (seqSpace L A v))
  | Sum.inr i => inferInstanceAs (Nonempty (U i))

/-- Decidable equality on `extSeqSpace L A U (Sum.inl v)` from `DecidableEq (seqSpace L A v)`. -/
instance instDecidableEqExtSeqSpaceInl {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {U : Fin (N + 1) → Type u} {v : SeqVar N} [DecidableEq (seqSpace L A v)] :
    DecidableEq (extSeqSpace L A U (Sum.inl v)) :=
  inferInstanceAs (DecidableEq (seqSpace L A v))

/-- Decidable equality on `extSeqSpace L A U (Sum.inr i)` from `DecidableEq (U i)`. -/
instance instDecidableEqExtSeqSpaceInr {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {U : Fin (N + 1) → Type u} {i : Fin (N + 1)} [DecidableEq (U i)] :
    DecidableEq (extSeqSpace L A U (Sum.inr i)) :=
  inferInstanceAs (DecidableEq (U i))

/-- Decidable equality on `extSeqSpace L A U w` when all `L i`, `A j`, and `U i` have decidable
equality. -/
instance instDecidableEqExtSeqSpace {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {U : Fin (N + 1) → Type u} [∀ i, DecidableEq (L i)] [∀ j, DecidableEq (A j)]
    [∀ i, DecidableEq (U i)] : ∀ w : ExtSeqVar N, DecidableEq (extSeqSpace L A U w)
  | Sum.inl v => inferInstanceAs (DecidableEq (seqSpace L A v))
  | Sum.inr i => inferInstanceAs (DecidableEq (U i))

/-- Canonical equivalence splitting an extended sequential trajectory on `ExtSeqVar N` into its
observable trajectory `∀ v : SeqVar N, seqSpace L A v` and confounder trajectory
`∀ i : Fin (N + 1), U i`. -/
def extSeqPiEquiv {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (U : Fin (N + 1) → Type u) :
    (∀ w : ExtSeqVar N, extSeqSpace L A U w) ≃
      (∀ v : SeqVar N, seqSpace L A v) × (∀ i : Fin (N + 1), U i) where
  toFun x := (fun v ↦ x (Sum.inl v), fun i ↦ x (Sum.inr i))
  invFun q | Sum.inl v => q.1 v | Sum.inr i => q.2 i
  left_inv x := funext fun w ↦ by cases w <;> rfl
  right_inv _ := rfl

/-- Definitional unfolding of `extSeqPiEquiv`. -/
lemma extSeqPiEquiv_def {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (U : Fin (N + 1) → Type u) (x : ∀ w : ExtSeqVar N, extSeqSpace L A U w) :
    extSeqPiEquiv L A U x = (fun v ↦ x (Sum.inl v), fun i ↦ x (Sum.inr i)) := rfl

@[simp, grind =] lemma extSeqPiEquiv_apply {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (U : Fin (N + 1) → Type u) (x : ∀ w : ExtSeqVar N, extSeqSpace L A U w) :
    extSeqPiEquiv L A U x = (fun v ↦ x (Sum.inl v), fun i ↦ x (Sum.inr i)) := rfl

@[simp, grind =] lemma extSeqPiEquiv_symm_inl {N : ℕ} (L : Fin (N + 1) → Type u)
    (A : Fin N → Type u) (U : Fin (N + 1) → Type u)
    (q : (∀ v : SeqVar N, seqSpace L A v) × (∀ i : Fin (N + 1), U i)) (v : SeqVar N) :
    (extSeqPiEquiv L A U).symm q (Sum.inl v) = q.1 v := rfl

@[simp, grind =] lemma extSeqPiEquiv_symm_inr {N : ℕ} (L : Fin (N + 1) → Type u)
    (A : Fin N → Type u) (U : Fin (N + 1) → Type u)
    (q : (∀ v : SeqVar N, seqSpace L A v) × (∀ i : Fin (N + 1), U i)) (i : Fin (N + 1)) :
    (extSeqPiEquiv L A U).symm q (Sum.inr i) = q.2 i := rfl

/-- Canonical embedding `Sum.inl` of observable sequential indices `SeqVar N` into `ExtSeqVar N`. -/
def obsSeqEmbedding (N : ℕ) : SeqVar N ↪ ExtSeqVar N := ⟨Sum.inl, Sum.inl_injective⟩

/-- Definitional unfolding of `obsSeqEmbedding`. -/
lemma obsSeqEmbedding_def (N : ℕ) :
    obsSeqEmbedding N = ⟨Sum.inl, Sum.inl_injective⟩ := rfl

@[simp, grind =] lemma obsSeqEmbedding_apply {N : ℕ} (v : SeqVar N) :
    obsSeqEmbedding N v = Sum.inl v := rfl

/-- Coordinate projection from an extended trajectory `∀ w : ExtSeqVar N, extSeqSpace L A U w` onto
its observable sub-trajectory `∀ v : SeqVar N, seqSpace L A v`. -/
def extObsProj {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u} {U : Fin (N + 1) → Type u}
    (x : ∀ w : ExtSeqVar N, extSeqSpace L A U w) (v : SeqVar N) : seqSpace L A v :=
  x (obsSeqEmbedding N v)

/-- Definitional unfolding of `extObsProj`. -/
lemma extObsProj_def {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {U : Fin (N + 1) → Type u} :
    (extObsProj (L := L) (A := A) (U := U)) = fun x v ↦ x (obsSeqEmbedding N v) := rfl

@[simp, grind =] lemma extObsProj_apply {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {U : Fin (N + 1) → Type u} (x : ∀ w : ExtSeqVar N, extSeqSpace L A U w) (v : SeqVar N) :
    extObsProj x v = x (Sum.inl v) := rfl

/-- Observable marginal regime family `s ↦ mapDist extObsProj (p s)` obtained by marginalizing out
all unobserved confounders `U` from an extended regime family `p`. -/
noncomputable def extObsMarginalDist {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {U : Fin (N + 1) → Type u} {S : Type*} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
    [∀ i, Fintype (U i)] (p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ) (s : S) :
    (∀ v : SeqVar N, seqSpace L A v) → ℝ :=
  mapDist extObsProj (p s)

/-- Definitional unfolding of `extObsMarginalDist`. -/
lemma extObsMarginalDist_def {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {U : Fin (N + 1) → Type u} {S : Type*} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
    [∀ i, Fintype (U i)] (p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ) (s : S) :
    extObsMarginalDist p s = mapDist extObsProj (p s) := rfl

@[simp, grind =] lemma extObsMarginalDist_apply {N : ℕ} {L : Fin (N + 1) → Type u}
    {A : Fin N → Type u} {U : Fin (N + 1) → Type u} {S : Type*} [∀ i, Fintype (L i)]
    [∀ j, Fintype (A j)] [∀ i, Fintype (U i)] [∀ i, DecidableEq (L i)] [∀ j, DecidableEq (A j)]
    (p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ) (s : S)
    (y : ∀ v : SeqVar N, seqSpace L A v) :
    extObsMarginalDist p s y = ∑ x, if extObsProj x = y then p s x else 0 :=
  mapDist_apply extObsProj (p s) y

/-- When each extended distribution `p s` is a probability distribution, its observable marginal
`extObsMarginalDist p s` is a probability distribution on `∀ v : SeqVar N, seqSpace L A v`. -/
theorem isProbDist_extObsMarginalDist {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {U : Fin (N + 1) → Type u} {S : Type*} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
    [∀ i, Fintype (U i)] {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) (s : S) :
    IsProbDist (extObsMarginalDist p s) :=
  isProbDist_mapDist extObsProj (hp s)

@[simp, grind =] theorem cylinderMarginal_extObsMarginalDist {N : ℕ} {L : Fin (N + 1) → Type u}
    {A : Fin N → Type u} {U : Fin (N + 1) → Type u} {S : Type*} [∀ i, Fintype (L i)]
    [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]
    (p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ) (s : S) (T : Set (SeqVar N))
    (x : ∀ w : ExtSeqVar N, extSeqSpace L A U w) :
    cylinderMarginal (extObsMarginalDist p s) T (extObsProj x) =
      cylinderMarginal (p s) (Sum.inl '' T) x :=
  cylinderMarginal_mapDist_pi (obsSeqEmbedding N) (p s) T x

end ExtendedCarriers

section ExtendedPrefixes

/-- Unobserved confounder prefix `Ū_m = {Sum.inr k | k.1 < m}` in `ExtSeqVar N`. -/
def confounderPrefix (N m : ℕ) : Set (ExtSeqVar N) :=
  {w | ∃ k : Fin (N + 1), k.1 < m ∧ w = Sum.inr k}

/-- Definitional unfolding of `confounderPrefix`. -/
lemma confounderPrefix_def (N m : ℕ) :
    confounderPrefix N m = {w | ∃ k : Fin (N + 1), k.1 < m ∧ w = Sum.inr k} := rfl

/-- Membership characterization for `confounderPrefix N m`. -/
lemma mem_confounderPrefix_iff {N m : ℕ} {w : ExtSeqVar N} :
    w ∈ confounderPrefix N m ↔ ∃ k : Fin (N + 1), k.1 < m ∧ w = Sum.inr k := Iff.rfl

@[simp, grind =] lemma inr_mem_confounderPrefix_iff {N m : ℕ} {k : Fin (N + 1)} :
    Sum.inr k ∈ confounderPrefix N m ↔ k.1 < m := by
  simp [confounderPrefix_def]

@[simp] lemma inl_notMem_confounderPrefix {N m : ℕ} {v : SeqVar N} :
    Sum.inl v ∉ confounderPrefix N m := by
  simp [confounderPrefix_def]

@[simp, grind =] lemma confounderPrefix_zero (N : ℕ) : confounderPrefix N 0 = ∅ := by
  ext w; cases w <;> simp

/-- Monotonicity of `confounderPrefix N m` in the stage bound `m`. -/
theorem confounderPrefix_mono {N m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    confounderPrefix N m₁ ⊆ confounderPrefix N m₂ :=
  fun _ ⟨k, hk, hw⟩ ↦ ⟨k, lt_of_lt_of_le hk hm, hw⟩

/-- Adjoining `Sum.inr i` to `confounderPrefix N i.1` yields `confounderPrefix N (i.1 + 1)`. -/
theorem insert_inr_confounderPrefix {N : ℕ} (i : Fin (N + 1)) :
    insert (Sum.inr i : ExtSeqVar N) (confounderPrefix N i.1) = confounderPrefix N (i.1 + 1) := by
  ext w; cases w with
  | inl v => simp
  | inr k =>
    simp only [Set.mem_insert_iff, Sum.inr.injEq, inr_mem_confounderPrefix_iff, Fin.ext_iff]
    omega

/-- Observable partial history `(L̄_m, Ā_m)` embedded in `ExtSeqVar N` as
`Sum.inl '' histAfterAct N m`. -/
def extObsHistAfterAct (N m : ℕ) : Set (ExtSeqVar N) := Sum.inl '' histAfterAct N m

/-- Definitional unfolding of `extObsHistAfterAct`. -/
lemma extObsHistAfterAct_def (N m : ℕ) :
    extObsHistAfterAct N m = Sum.inl '' histAfterAct N m := rfl

@[simp, grind =] lemma inl_mem_extObsHistAfterAct_iff {N m : ℕ} {v : SeqVar N} :
    Sum.inl v ∈ extObsHistAfterAct N m ↔ v ∈ histAfterAct N m := by
  simp [extObsHistAfterAct_def]

@[simp] lemma inr_notMem_extObsHistAfterAct {N m : ℕ} {k : Fin (N + 1)} :
    Sum.inr k ∉ extObsHistAfterAct N m := by
  simp [extObsHistAfterAct_def]

@[simp, grind =] lemma extObsHistAfterAct_zero (N : ℕ) : extObsHistAfterAct N 0 = ∅ := by
  simp [extObsHistAfterAct_def]

/-- Monotonicity of `extObsHistAfterAct N m` in the stage bound `m`. -/
theorem extObsHistAfterAct_mono {N m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    extObsHistAfterAct N m₁ ⊆ extObsHistAfterAct N m₂ :=
  Set.image_mono (histAfterAct_mono hm)

/-- Observable pre-action partial history `(L̄_{m+1}, Ā_m)` embedded in `ExtSeqVar N` as
`Sum.inl '' histBeforeAct N m`. -/
def extObsHistBeforeAct (N m : ℕ) : Set (ExtSeqVar N) := Sum.inl '' histBeforeAct N m

/-- Definitional unfolding of `extObsHistBeforeAct`. -/
lemma extObsHistBeforeAct_def (N m : ℕ) :
    extObsHistBeforeAct N m = Sum.inl '' histBeforeAct N m := rfl

@[simp, grind =] lemma inl_mem_extObsHistBeforeAct_iff {N m : ℕ} {v : SeqVar N} :
    Sum.inl v ∈ extObsHistBeforeAct N m ↔ v ∈ histBeforeAct N m := by
  simp [extObsHistBeforeAct_def]

@[simp] lemma inr_notMem_extObsHistBeforeAct {N m : ℕ} {k : Fin (N + 1)} :
    Sum.inr k ∉ extObsHistBeforeAct N m := by
  simp [extObsHistBeforeAct_def]

/-- Monotonicity of `extObsHistBeforeAct N m` in the stage bound `m`. -/
theorem extObsHistBeforeAct_mono {N m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    extObsHistBeforeAct N m₁ ⊆ extObsHistBeforeAct N m₂ :=
  Set.image_mono (histBeforeAct_mono hm)

/-- Inclusion `extObsHistAfterAct N m ⊆ extObsHistBeforeAct N m`. -/
theorem extObsHistAfterAct_subset_extObsHistBeforeAct (N m : ℕ) :
    extObsHistAfterAct N m ⊆ extObsHistBeforeAct N m :=
  Set.image_mono (histAfterAct_subset_histBeforeAct N m)

/-- Inclusion `extObsHistBeforeAct N m ⊆ extObsHistAfterAct N (m + 1)`. -/
theorem extObsHistBeforeAct_subset_extObsHistAfterAct_succ (N m : ℕ) :
    extObsHistBeforeAct N m ⊆ extObsHistAfterAct N (m + 1) :=
  Set.image_mono (histBeforeAct_subset_histAfterAct_succ N m)

/-- Adjoining `Sum.inl (Sum.inl i)` (`L_{i+1}`) to `extObsHistAfterAct N i.1` yields
`extObsHistBeforeAct N i.1`. -/
theorem insert_inl_inl_extObsHistAfterAct {N : ℕ} (i : Fin (N + 1)) :
    insert (Sum.inl (Sum.inl i)) (extObsHistAfterAct N i.1) = extObsHistBeforeAct N i.1 := by
  rw [extObsHistAfterAct_def, extObsHistBeforeAct_def, ← Set.image_insert_eq,
    insert_inl_histAfterAct]

/-- Adjoining `Sum.inl (Sum.inr j)` (`A_{j+1}`) to `extObsHistBeforeAct N j.1` yields
`extObsHistAfterAct N (j.1 + 1)`. -/
theorem insert_inl_inr_extObsHistBeforeAct {N : ℕ} (j : Fin N) :
    insert (Sum.inl (Sum.inr j)) (extObsHistBeforeAct N j.1) =
      extObsHistAfterAct N (j.1 + 1) := by
  rw [extObsHistBeforeAct_def, extObsHistAfterAct_def, ← Set.image_insert_eq,
    insert_inr_histBeforeAct]

/-- Extended partial history `(L̄_m, Ā_m, Ū_m) = extObsHistAfterAct N m ∪ confounderPrefix N m` in
`ExtSeqVar N`. -/
def extHistAfterAct (N m : ℕ) : Set (ExtSeqVar N) :=
  extObsHistAfterAct N m ∪ confounderPrefix N m

/-- Definitional unfolding of `extHistAfterAct`. -/
lemma extHistAfterAct_def (N m : ℕ) :
    extHistAfterAct N m = extObsHistAfterAct N m ∪ confounderPrefix N m := rfl

/-- Membership characterization for `extHistAfterAct N m`. -/
lemma mem_extHistAfterAct_iff {N m : ℕ} {w : ExtSeqVar N} :
    w ∈ extHistAfterAct N m ↔ w ∈ extObsHistAfterAct N m ∨ w ∈ confounderPrefix N m := Iff.rfl

@[simp, grind =] lemma inl_mem_extHistAfterAct_iff {N m : ℕ} {v : SeqVar N} :
    Sum.inl v ∈ extHistAfterAct N m ↔ v ∈ histAfterAct N m := by
  simp [extHistAfterAct_def]

@[simp, grind =] lemma inr_mem_extHistAfterAct_iff {N m : ℕ} {k : Fin (N + 1)} :
    Sum.inr k ∈ extHistAfterAct N m ↔ k.1 < m := by
  simp [extHistAfterAct_def]

@[simp, grind =] lemma extHistAfterAct_zero (N : ℕ) : extHistAfterAct N 0 = ∅ := by
  simp [extHistAfterAct_def]

/-- Monotonicity of `extHistAfterAct N m` in the stage bound `m`. -/
theorem extHistAfterAct_mono {N m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    extHistAfterAct N m₁ ⊆ extHistAfterAct N m₂ :=
  Set.union_subset_union (extObsHistAfterAct_mono hm) (confounderPrefix_mono hm)

/-- Set of action domain variables `𝒜 = Set.range (Sum.inl ∘ Sum.inr)` inside `ExtSeqVar N`. -/
def extActSet (N : ℕ) : Set (ExtSeqVar N) := Set.range (Sum.inl ∘ Sum.inr)

/-- Definitional unfolding of `extActSet`. -/
lemma extActSet_def (N : ℕ) : extActSet N = Set.range (Sum.inl ∘ Sum.inr) := rfl

@[simp, grind =] lemma mem_extActSet_iff {N : ℕ} {w : ExtSeqVar N} :
    w ∈ extActSet N ↔ ∃ j : Fin N, Sum.inl (Sum.inr j) = w := Iff.rfl

end ExtendedPrefixes

section ExtendedStabilityAndPositivity
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u} {U : Fin (N + 1) → Type u}
  {S : Type*} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]

/-- Simple stability of `extObsMarginalDist p` holds iff `{Sum.inl (Sum.inl i)}` is conditionally
independent of the regime given `extObsHistAfterAct N i.1` under `p` for every `i : Fin (N + 1)`. -/
theorem isSimpleStable_extObsMarginalDist_iff
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} (hp : ∀ s, IsProbDist (p s)) :
    IsSimpleStable (extObsMarginalDist p) ↔
      ∀ i : Fin (N + 1), CrossRegimeIndep p {Sum.inl (Sum.inl i)} (extObsHistAfterAct N i.1) := by
  rw [isSimpleStable_iff]
  refine forall_congr' fun i ↦ ?_
  have hemb := crossRegimeIndep_mapDist_embedding_iff (e := obsSeqEmbedding N)
    (A := {Sum.inl i}) (C := histAfterAct N i.1) hp
  exact hemb.trans (by
    simp only [obsSeqEmbedding_apply, Set.image_singleton, extObsHistAfterAct_def]
    rfl)

/-- Extended stability across a regime family `p` on `ExtSeqVar N`: at every stage
`i : Fin (N + 1)`, `(L_{i+1}, U_{i+1}) = {Sum.inl (Sum.inl i), Sum.inr i}` is conditionally
independent of the regime given `extHistAfterAct N i.1 = (L̄_i, Ā_i, Ū_i)`. -/
def IsExtendedStable (p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ) : Prop :=
  ∀ i : Fin (N + 1), CrossRegimeIndep p {Sum.inl (Sum.inl i), Sum.inr i} (extHistAfterAct N i.1)

/-- Definitional unfolding of `IsExtendedStable`. -/
lemma isExtendedStable_def (p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ) :
    IsExtendedStable p = ∀ i : Fin (N + 1),
      CrossRegimeIndep p {Sum.inl (Sum.inl i), Sum.inr i} (extHistAfterAct N i.1) := rfl

@[simp, grind =] lemma isExtendedStable_iff
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} :
    IsExtendedStable p ↔ ∀ i : Fin (N + 1),
      CrossRegimeIndep p {Sum.inl (Sum.inl i), Sum.inr i} (extHistAfterAct N i.1) := Iff.rfl

/-- Observable-component extended stability weakening: at every stage `i : Fin (N + 1)`,
`L_{i+1} = {Sum.inl (Sum.inl i)}` is conditionally independent of the regime given
`extHistAfterAct N i.1 = (L̄_i, Ā_i, Ū_i)`. -/
def HasExtObsStability (p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ) : Prop :=
  ∀ i : Fin (N + 1), CrossRegimeIndep p {Sum.inl (Sum.inl i)} (extHistAfterAct N i.1)

/-- Definitional unfolding of `HasExtObsStability`. -/
lemma hasExtObsStability_def (p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ) :
    HasExtObsStability p = ∀ i : Fin (N + 1),
      CrossRegimeIndep p {Sum.inl (Sum.inl i)} (extHistAfterAct N i.1) := rfl

@[simp, grind =] lemma hasExtObsStability_iff
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} :
    HasExtObsStability p ↔ ∀ i : Fin (N + 1),
      CrossRegimeIndep p {Sum.inl (Sum.inl i)} (extHistAfterAct N i.1) := Iff.rfl

/-- Extended stability implies its observable-only weakening `HasExtObsStability` by left
decomposition of cross-regime conditional independence. -/
theorem IsExtendedStable.hasExtObsStability
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} (hp : ∀ s, IsProbDist (p s))
    (h : IsExtendedStable p) : HasExtObsStability p :=
  fun i ↦ (h i).mono_left (hp := hp) (by simp)

/-- Extended positivity from regime `e` to observational regime `o`: discrete absolute continuity
`P_e ≪ P_o` over the full extended trajectory space `∀ w : ExtSeqVar N, extSeqSpace L A U w`. -/
def HasExtendedPositivity (p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ) (e o : S) :
    Prop :=
  IsDiscreteAbsCont (p e) (p o)

/-- Definitional unfolding of `HasExtendedPositivity`. -/
lemma hasExtendedPositivity_def (p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ) (e o : S) :
    HasExtendedPositivity p e o = IsDiscreteAbsCont (p e) (p o) := rfl

@[simp, grind =] lemma hasExtendedPositivity_iff
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} {e o : S} :
    HasExtendedPositivity p e o ↔ IsDiscreteAbsCont (p e) (p o) := Iff.rfl

/-- Reflexivity of `HasExtendedPositivity` at any single regime `s`. -/
@[refl] theorem HasExtendedPositivity.refl (p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ)
    (s : S) : HasExtendedPositivity p s s :=
  IsDiscreteAbsCont.refl (p s)

/-- Transitivity of `HasExtendedPositivity`. -/
theorem HasExtendedPositivity.trans {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ}
    {s₁ s₂ s₃ : S} (h₁₂ : HasExtendedPositivity p s₁ s₂) (h₂₃ : HasExtendedPositivity p s₂ s₃) :
    HasExtendedPositivity p s₁ s₃ :=
  IsDiscreteAbsCont.trans h₁₂ h₂₃

/-- Extended positivity `HasExtendedPositivity p e o` implies observable positivity
`IsDiscreteAbsCont (extObsMarginalDist p e) (extObsMarginalDist p o)`. -/
theorem HasExtendedPositivity.isDiscreteAbsCont_extObsMarginalDist
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} {e o : S}
    (h : HasExtendedPositivity p e o) :
    IsDiscreteAbsCont (extObsMarginalDist p e) (extObsMarginalDist p o) :=
  IsDiscreteAbsCont.mapDist h extObsProj

/-- Observable control-strategy condition at regime `e` on an extended information base: at every
action stage `j : Fin N`, `A_{j+1}` is conditionally independent of `Ū_{j+1}` given
`(L̄_{j+1}, Ā_j)` under `p e`. -/
def IsExtControlStrategy {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) (e : S) : Prop :=
  ∀ j : Fin N, WithinRegimeCondIndep hp e {Sum.inl (Sum.inr j)}
    (confounderPrefix N (j.1 + 1)) (extObsHistBeforeAct N j.1)

/-- Definitional unfolding of `IsExtControlStrategy`. -/
lemma isExtControlStrategy_def {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) (e : S) :
    IsExtControlStrategy hp e = ∀ j : Fin N, WithinRegimeCondIndep hp e {Sum.inl (Sum.inr j)}
      (confounderPrefix N (j.1 + 1)) (extObsHistBeforeAct N j.1) := rfl

@[simp, grind =] lemma isExtControlStrategy_iff
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} {hp : ∀ s, IsProbDist (p s)} {e : S} :
    IsExtControlStrategy hp e ↔ ∀ j : Fin N, WithinRegimeCondIndep hp e {Sum.inl (Sum.inr j)}
      (confounderPrefix N (j.1 + 1)) (extObsHistBeforeAct N j.1) := Iff.rfl

/-- Whenever the observable marginal `extObsMarginalDist p e` implements a non-randomized dynamic
strategy `g : DynamicStrategy L A`, regime `e` satisfies `IsExtControlStrategy hp e` on the full
extended information base. -/
theorem isExtControlStrategy_of_isDeterministicRegime
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} (hp : ∀ s, IsProbDist (p s)) {e : S}
    {g : DynamicStrategy L A} (hdet : IsDeterministicRegime (extObsMarginalDist p e) g) :
    IsExtControlStrategy hp e := by
  classical
  intro j
  have hdisj : Disjoint ({Sum.inl (Sum.inr j)} : Set (ExtSeqVar N))
      (confounderPrefix N (j.1 + 1)) := by simp
  rw [withinRegimeCondIndep_iff, configCondIndep_iff_cylinderMarginal_of_disjoint (hp e) hdisj]
  have ha_eq : ∀ y : ∀ w : ExtSeqVar N, extSeqSpace L A U w,
      0 < p e y → g.act j (fun i ↦ y (Sum.inl (Sum.inl i))) =
        (show A j from y (Sum.inl (Sum.inr j))) := by
    intro y hy
    have hpre_pos : 0 < cylinderMarginal (extObsMarginalDist p e) (histBeforeAct N j.1)
        (extObsProj y) := by
      rw [cylinderMarginal_extObsMarginalDist]
      exact hy.trans_le (cylinderMarginal_univ (p e) y ▸
        cylinderMarginal_mono_subset (hp e).nonneg (Set.subset_univ _) y)
    have hpost_pos : 0 < cylinderMarginal (extObsMarginalDist p e) (histAfterAct N (j.1 + 1))
        (extObsProj y) := by
      rw [cylinderMarginal_extObsMarginalDist]
      exact hy.trans_le (cylinderMarginal_univ (p e) y ▸
        cylinderMarginal_mono_subset (hp e).nonneg (Set.subset_univ _) y)
    have hker := isDeterministicRegime_iff.mp hdet j (extObsProj y) hpre_pos
    rw [actStepCondProb_apply, DynamicStrategy.actionKernel_apply] at hker
    have hdiv_pos : 0 < cylinderMarginal (extObsMarginalDist p e) (histAfterAct N (j.1 + 1))
        (extObsProj y) /
        cylinderMarginal (extObsMarginalDist p e) (histBeforeAct N j.1) (extObsProj y) :=
      div_pos hpost_pos hpre_pos
    rw [hker] at hdiv_pos
    by_contra hne
    simp [hne] at hdiv_pos
  intro x
  set A₀ : Set (ExtSeqVar N) := {Sum.inl (Sum.inr j)}
  set B₀ : Set (ExtSeqVar N) := confounderPrefix N (j.1 + 1)
  set C₀ : Set (ExtSeqVar N) := extObsHistBeforeAct N j.1
  have hact_on_C : ∀ y : ∀ w : ExtSeqVar N, extSeqSpace L A U w,
      (∀ w ∈ C₀, y w = x w) →
      g.act j (fun i ↦ y (Sum.inl (Sum.inl i))) = g.act j (fun i ↦ x (Sum.inl (Sum.inl i))) :=
    fun y hyC ↦ g.dependsOn_prefix j fun i hi ↦
      hyC (Sum.inl (Sum.inl i)) (inl_mem_extObsHistBeforeAct_iff.mpr
        (inl_mem_histBeforeAct_iff.mpr hi))
  by_cases hx_match :
      g.act j (fun i ↦ x (Sum.inl (Sum.inl i))) = (show A j from x (Sum.inl (Sum.inr j)))
  · have hdrop : ∀ D : Set (ExtSeqVar N), C₀ ⊆ D →
        cylinderMarginal (p e) (A₀ ∪ D) x = cylinderMarginal (p e) D x := fun D hCD ↦ by
      rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy0 : p e y = 0
      · simp [hy0]
      · have hy_pos : 0 < p e y := lt_of_le_of_ne ((hp e).nonneg y) (Ne.symm hy0)
        refine ite_congr (propext ⟨fun h w hw ↦ h w (.inr hw), fun h w hw ↦ ?_⟩)
          (fun _ ↦ rfl) (fun _ ↦ rfl)
        rcases hw with rfl | hwD
        · have h1 := ha_eq y hy_pos
          have h2 := hact_on_C y fun u hu ↦ h u (hCD hu)
          exact (h1.symm.trans h2).trans hx_match
        · exact h w hwD
    rw [Set.union_assoc, hdrop (B₀ ∪ C₀) Set.subset_union_right, hdrop C₀ Set.Subset.rfl, mul_comm]
  · have hzero : ∀ D : Set (ExtSeqVar N), C₀ ⊆ D →
        cylinderMarginal (p e) (A₀ ∪ D) x = 0 := fun D hCD ↦ by
      rw [cylinderMarginal_eq_sum]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs with hy
      · by_contra hy0
        have hy_pos : 0 < p e y := lt_of_le_of_ne ((hp e).nonneg y) (Ne.symm hy0)
        have h1 := ha_eq y hy_pos
        have h2 := hact_on_C y fun u hu ↦ hy u (.inr (hCD hu))
        have h3 : (show A j from y (Sum.inl (Sum.inr j))) = x (Sum.inl (Sum.inr j)) :=
          hy (Sum.inl (Sum.inr j)) (.inl rfl)
        exact hx_match (h2.symm.trans (h1.trans h3))
      · rfl
    rw [Set.union_assoc, hzero (B₀ ∪ C₀) Set.subset_union_right, hzero C₀ Set.Subset.rfl,
      zero_mul, zero_mul]

end ExtendedStabilityAndPositivity

/-! ### 2. Sequential Randomization and Regaining Simple Stability -/

section SequentialRandomization
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u} {U : Fin (N + 1) → Type u}
  {S : Type*} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]

/-- Sequential randomization condition across all regimes: at every action stage `j : Fin N`,
`A_{j+1}` is conditionally independent of `Ū_{j+1}` given `(L̄_{j+1}, Ā_j)` in every regime `s`. -/
def HasSeqRandomization {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) : Prop :=
  ∀ j : Fin N, AllRegimesCondIndep hp {Sum.inl (Sum.inr j)}
    (confounderPrefix N (j.1 + 1)) (extObsHistBeforeAct N j.1)

/-- Definitional unfolding of `HasSeqRandomization`. -/
lemma hasSeqRandomization_def {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ}
    (hp : ∀ s, IsProbDist (p s)) :
    HasSeqRandomization hp = ∀ j : Fin N, AllRegimesCondIndep hp {Sum.inl (Sum.inr j)}
      (confounderPrefix N (j.1 + 1)) (extObsHistBeforeAct N j.1) := rfl

@[simp, grind =] lemma hasSeqRandomization_iff
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} {hp : ∀ s, IsProbDist (p s)} :
    HasSeqRandomization hp ↔ ∀ j : Fin N, AllRegimesCondIndep hp {Sum.inl (Sum.inr j)}
      (confounderPrefix N (j.1 + 1)) (extObsHistBeforeAct N j.1) := Iff.rfl

/-- `HasSeqRandomization hp` holds if and only if every regime `s : S` satisfies the observable
control-strategy condition `IsExtControlStrategy hp s`. -/
theorem hasSeqRandomization_iff_forall_isExtControlStrategy
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} {hp : ∀ s, IsProbDist (p s)} :
    HasSeqRandomization hp ↔ ∀ s : S, IsExtControlStrategy hp s := by
  simp only [hasSeqRandomization_iff, isExtControlStrategy_iff, allRegimesCondIndep_iff,
    withinRegimeCondIndep_iff]
  exact forall_comm

/-- Inductive invariant $H_i$ of sequential randomization: under `IsExtendedStable p` and
`HasSeqRandomization hp`, `(L_{i+1}, Ū_{i+1})` is conditionally independent of the regime given
`(L̄_i, Ā_i) = extObsHistAfterAct N i.1` at every stage `i : Fin (N + 1)`. -/
theorem crossRegimeIndep_obs_confounderPrefix_of_hasSeqRandomization
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} (hp : ∀ s, IsProbDist (p s))
    (hES : IsExtendedStable p) (hSR : HasSeqRandomization hp) (i : Fin (N + 1)) :
    CrossRegimeIndep p ({Sum.inl (Sum.inl i)} ∪ confounderPrefix N (i.1 + 1))
      (extObsHistAfterAct N i.1) := by
  suffices h : ∀ (n : ℕ) (hn : n < N + 1),
      CrossRegimeIndep p ({Sum.inl (Sum.inl ⟨n, hn⟩)} ∪ confounderPrefix N (n + 1))
        (extObsHistAfterAct N n) from h i.1 i.2
  intro n
  induction n with
  | zero =>
    intro h0
    let i₀ : Fin (N + 1) := ⟨0, h0⟩
    have hE0 := hES i₀
    have hi₀ : i₀.1 = 0 := rfl
    rw [hi₀, extHistAfterAct_zero] at hE0
    have hu : ({Sum.inl (Sum.inl i₀)} : Set (ExtSeqVar N)) ∪ confounderPrefix N 1 =
        {Sum.inl (Sum.inl i₀), Sum.inr i₀} := by
      ext w; cases w with
      | inl v => simp
      | inr k =>
        simp only [Set.mem_union, Set.mem_singleton_iff, reduceCtorEq, inr_mem_confounderPrefix_iff,
          false_or, Set.mem_insert_iff, Sum.inr.injEq, Fin.ext_iff, hi₀]
        omega
    rw [hu, extObsHistAfterAct_zero]
    exact hE0
  | succ k ih =>
    intro hk1
    let i_prev : Fin (N + 1) := ⟨k, Nat.lt_of_succ_lt hk1⟩
    let j : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk1⟩
    let i_next : Fin (N + 1) := ⟨k + 1, hk1⟩
    have hHk := ih (Nat.lt_of_succ_lt hk1)
    have hsr1 : CrossRegimeIndep p (confounderPrefix N (k + 1)) (extObsHistBeforeAct N k) := by
      have hw := CrossRegimeIndep.weak_union (hp := hp)
        (Set.union_comm ({Sum.inl (Sum.inl i_prev)} : Set (ExtSeqVar N)) _ ▸ hHk)
      rwa [Set.union_comm, Set.singleton_union, insert_inl_inl_extObsHistAfterAct i_prev] at hw
    have hjoint : JointRegimeCondIndep p (confounderPrefix N (k + 1))
        {Sum.inl (Sum.inr j)} (extObsHistBeforeAct N k) :=
      hsr1.joint_of_allRegimesCondIndep (hSR j)
    have hsr2 : CrossRegimeIndep p (confounderPrefix N (k + 1))
        (extObsHistAfterAct N (k + 1)) := by
      have hw := hjoint.weak_union_regime
      rwa [Set.singleton_union, insert_inl_inr_extObsHistBeforeAct j] at hw
    have hsr3 : CrossRegimeIndep p {Sum.inl (Sum.inl i_next), Sum.inr i_next}
        (confounderPrefix N (k + 1) ∪ extObsHistAfterAct N (k + 1)) := by
      simpa only [extHistAfterAct_def, Set.union_comm] using hES i_next
    have hc := hsr2.contraction (hp := hp) hsr3
    have hset : confounderPrefix N (k + 1) ∪ {Sum.inl (Sum.inl i_next), Sum.inr i_next} =
        {Sum.inl (Sum.inl i_next)} ∪ confounderPrefix N (k + 1 + 1) := by
      rw [← insert_inr_confounderPrefix i_next]
      ext w; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset] at hc

/-- **Sequential randomization regains simple stability**: if an extended sequential model `p`
satisfies `IsExtendedStable p` and `HasSeqRandomization hp`, then its observable marginal family
`extObsMarginalDist p` satisfies `IsSimpleStable (extObsMarginalDist p)`. -/
theorem isSimpleStable_extObsMarginalDist_of_hasSeqRandomization
    {p : S → (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ} (hp : ∀ s, IsProbDist (p s))
    (hES : IsExtendedStable p) (hSR : HasSeqRandomization hp) :
    IsSimpleStable (extObsMarginalDist p) :=
  (isSimpleStable_extObsMarginalDist_iff hp).mpr fun i ↦
    (crossRegimeIndep_obs_confounderPrefix_of_hasSeqRandomization hp hES hSR i).mono_left
      (hp := hp) Set.subset_union_left

end SequentialRandomization

end Papers.arxiv_1010_3425
