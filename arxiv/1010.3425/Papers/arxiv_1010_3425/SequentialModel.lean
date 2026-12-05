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

public import Papers.arxiv_1010_3425.InfluenceDiagram

/-!
# Sequential Decision Trajectories, Simple Stability, and Positivity

Formalization of the multistage observable information base, partial-history filtrations,
sequential transition probabilities, consequence evaluation, non-randomized dynamic and static
treatment strategies, simple stability, and influence-diagram parent-child positivity from
`arXiv:1010.3425v1` (Sections 2–5 and 7.2.4), proved under standard Lean axioms.

## Main declarations

- **Sequential carriers and prefix filtrations**: `SeqVar`, `seqSpace`, `seqPiEquiv`, `obsPrefix`,
  `actPrefix`, `histAfterAct`, `histBeforeAct`.
- **Sequential transitions, consequences, and dynamic strategies**: `obsStepCondProb`,
  `actStepCondProb`, `expectedConsequence`, `condConsequence`,
  `condConsequence_histAfterAct_eq_sum_obs`, `condConsequence_histBeforeAct_eq_sum_act`,
  `DynamicStrategy`, `DynamicStrategy.inducedActions`, `DynamicStrategy.static`,
  `DynamicStrategy.actionKernel`, `IsDeterministicRegime`.
- **Simple stability and parent-child positivity**: `IsSimpleStable`,
  `isSimpleStable_iff_exists_common_kernel`, `IsSimpleStable.obsStepCondProb_eq_of_pos`,
  `IsSimpleStable.obsStepCondProb_eq_of_isDiscreteAbsCont`, `HasParentChildPositivity`,
  `isDiscreteAbsCont_idRegimeDist_of_hasParentChildPositivity`,
  `isDiscreteAbsCont_mapDist_idRegimeDist_of_hasParentChildPositivity`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:multi}`,
  `\label{eq:mainrecurl}`: `SeqVar`, `seqSpace`, `obsStepCondProb`, `actStepCondProb`,
  `expectedConsequence`, `condConsequence`, `DynamicStrategy`, `IsDeterministicRegime`.
- `\label{sec:simple}`,
  `\label{eq:eo}`: `IsSimpleStable`, `isSimpleStable_iff_exists_common_kernel`,
  `IsDiscreteAbsCont.cylinderMarginal_pos_of_pos`,
  `IsSimpleStable.obsStepCondProb_eq_of_isDiscreteAbsCont`.
- `\label{sec:grecgen}`, `\label{cond:pos}`: `HasParentChildPositivity`,
  `isDiscreteAbsCont_idRegimeDist_of_hasParentChildPositivity`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph ProbabilityTheory
open scoped BigOperators

/-! ### 1. Multistage Observable Information Base, Prefix Histories, and Dynamic Strategies -/
section SequentialCarriers
universe u
/-- Index type `Fin (N + 1) ⊕ Fin N` for an `N`-stage sequential decision problem: `Sum.inl i`
(`i : Fin (N + 1)`) represents observation `L_{i+1}` (with `Sum.inl (Fin.last N)` representing the
terminal response `Y ≡ L_{N+1}`), and `Sum.inr j` (`j : Fin N`) represents action `A_{j+1}`. -/
abbrev SeqVar (N : ℕ) : Type := Fin (N + 1) ⊕ Fin N
/-- Coordinate state space on `SeqVar N` assigning `L i` to `Sum.inl i` and `A j` to `Sum.inr j`. -/
def seqSpace {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u) : SeqVar N → Type u
  | Sum.inl i => L i
  | Sum.inr j => A j
/-- Definitional unfolding of `seqSpace`. -/
lemma seqSpace_def {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u) :
    seqSpace L A = fun | Sum.inl i => L i | Sum.inr j => A j := rfl
@[simp, grind =] lemma seqSpace_inl {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (i : Fin (N + 1)) : seqSpace L A (Sum.inl i) = L i := rfl
@[simp, grind =] lemma seqSpace_inr {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (j : Fin N) : seqSpace L A (Sum.inr j) = A j := rfl
/-- Finite state-space instance on `seqSpace L A v` when all `L i` and `A j` are finite. -/
instance instFintypeSeqSpace {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] : ∀ v : SeqVar N, Fintype (seqSpace L A v)
  | Sum.inl i => inferInstanceAs (Fintype (L i))
  | Sum.inr j => inferInstanceAs (Fintype (A j))
/-- Nonemptiness instance on `seqSpace L A v` when all `L i` and `A j` are nonempty. -/
instance instNonemptySeqSpace {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)] : ∀ v : SeqVar N, Nonempty (seqSpace L A v)
  | Sum.inl i => inferInstanceAs (Nonempty (L i))
  | Sum.inr j => inferInstanceAs (Nonempty (A j))
/-- Decidable equality on `seqSpace L A (Sum.inl i)` from `DecidableEq (L i)`. -/
instance instDecidableEqSeqSpaceInl {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {i : Fin (N + 1)} [DecidableEq (L i)] : DecidableEq (seqSpace L A (Sum.inl i)) :=
  inferInstanceAs (DecidableEq (L i))
/-- Decidable equality on `seqSpace L A (Sum.inr j)` from `DecidableEq (A j)`. -/
instance instDecidableEqSeqSpaceInr {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {j : Fin N} [DecidableEq (A j)] : DecidableEq (seqSpace L A (Sum.inr j)) :=
  inferInstanceAs (DecidableEq (A j))
/-- Decidable equality on `seqSpace L A v` when all `L i` and `A j` have decidable equality. -/
instance instDecidableEqSeqSpace {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    [∀ i, DecidableEq (L i)] [∀ j, DecidableEq (A j)] :
    ∀ v : SeqVar N, DecidableEq (seqSpace L A v)
  | Sum.inl i => inferInstanceAs (DecidableEq (L i))
  | Sum.inr j => inferInstanceAs (DecidableEq (A j))
/-- Canonical equivalence splitting a full sequential trajectory on `SeqVar N` into its observation
trajectory `∀ i : Fin (N + 1), L i` and its action trajectory `∀ j : Fin N, A j`. -/
def seqPiEquiv {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u) :
    (∀ v : SeqVar N, seqSpace L A v) ≃ (∀ i : Fin (N + 1), L i) × (∀ j : Fin N, A j) where
  toFun x := (fun i ↦ x (Sum.inl i), fun j ↦ x (Sum.inr j))
  invFun p | Sum.inl i => p.1 i | Sum.inr j => p.2 j
  left_inv x := funext fun v ↦ by cases v <;> rfl
  right_inv _ := rfl
/-- Definitional unfolding of `seqPiEquiv` on trajectories. -/
lemma seqPiEquiv_def {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    seqPiEquiv L A x = (fun i ↦ x (Sum.inl i), fun j ↦ x (Sum.inr j)) := rfl
@[simp, grind =] lemma seqPiEquiv_apply {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    seqPiEquiv L A x = (fun i ↦ x (Sum.inl i), fun j ↦ x (Sum.inr j)) := rfl
@[simp, grind =] lemma seqPiEquiv_symm_inl {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (p : (∀ i : Fin (N + 1), L i) × (∀ j : Fin N, A j)) (i : Fin (N + 1)) :
    (seqPiEquiv L A).symm p (Sum.inl i) = p.1 i := rfl
@[simp, grind =] lemma seqPiEquiv_symm_inr {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (p : (∀ i : Fin (N + 1), L i) × (∀ j : Fin N, A j)) (j : Fin N) :
    (seqPiEquiv L A).symm p (Sum.inr j) = p.2 j := rfl
end SequentialCarriers
section PrefixHistories
/-- Observation prefix coordinate set `L̄_k = {Sum.inl i | i.1 < k}` in `SeqVar N`. -/
def obsPrefix (N k : ℕ) : Set (SeqVar N) := {v | ∃ i : Fin (N + 1), i.1 < k ∧ v = Sum.inl i}
/-- Definitional unfolding of `obsPrefix`. -/
lemma obsPrefix_def (N k : ℕ) :
    obsPrefix N k = {v | ∃ i : Fin (N + 1), i.1 < k ∧ v = Sum.inl i} := rfl
/-- Membership characterization for `obsPrefix N k`. -/
lemma mem_obsPrefix_iff {N k : ℕ} {v : SeqVar N} :
    v ∈ obsPrefix N k ↔ ∃ i : Fin (N + 1), i.1 < k ∧ v = Sum.inl i := Iff.rfl
@[simp, grind =] lemma inl_mem_obsPrefix_iff {N k : ℕ} {i : Fin (N + 1)} :
    Sum.inl i ∈ obsPrefix N k ↔ i.1 < k := by simp [obsPrefix_def]
@[simp] lemma inr_notMem_obsPrefix {N k : ℕ} {j : Fin N} : Sum.inr j ∉ obsPrefix N k := by
  simp [obsPrefix_def]
@[simp, grind =] lemma obsPrefix_zero (N : ℕ) : obsPrefix N 0 = ∅ := by ext v; cases v <;> simp
/-- Monotonicity of `obsPrefix N k` in the stage bound `k`. -/
theorem obsPrefix_mono {N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : obsPrefix N k₁ ⊆ obsPrefix N k₂ :=
  fun _ ⟨i, hi, hv⟩ ↦ ⟨i, lt_of_lt_of_le hi hk, hv⟩
/-- Action prefix coordinate set `Ā_k = {Sum.inr j | j.1 < k}` in `SeqVar N`. -/
def actPrefix (N k : ℕ) : Set (SeqVar N) := {v | ∃ j : Fin N, j.1 < k ∧ v = Sum.inr j}
/-- Definitional unfolding of `actPrefix`. -/
lemma actPrefix_def (N k : ℕ) : actPrefix N k = {v | ∃ j : Fin N, j.1 < k ∧ v = Sum.inr j} := rfl
/-- Membership characterization for `actPrefix N k`. -/
lemma mem_actPrefix_iff {N k : ℕ} {v : SeqVar N} :
    v ∈ actPrefix N k ↔ ∃ j : Fin N, j.1 < k ∧ v = Sum.inr j := Iff.rfl
@[simp, grind =] lemma inr_mem_actPrefix_iff {N k : ℕ} {j : Fin N} :
    Sum.inr j ∈ actPrefix N k ↔ j.1 < k := by simp [actPrefix_def]
@[simp] lemma inl_notMem_actPrefix {N k : ℕ} {i : Fin (N + 1)} : Sum.inl i ∉ actPrefix N k := by
  simp [actPrefix_def]
@[simp, grind =] lemma actPrefix_zero (N : ℕ) : actPrefix N 0 = ∅ := by ext v; cases v <;> simp
/-- Monotonicity of `actPrefix N k` in the stage bound `k`. -/
theorem actPrefix_mono {N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : actPrefix N k₁ ⊆ actPrefix N k₂ :=
  fun _ ⟨j, hj, hv⟩ ↦ ⟨j, lt_of_lt_of_le hj hk, hv⟩
/-- Partial history `(L̄_k, Ā_k) = obsPrefix N k ∪ actPrefix N k` recorded immediately after the
first `k` observation-action pairs. -/
def histAfterAct (N k : ℕ) : Set (SeqVar N) := obsPrefix N k ∪ actPrefix N k
/-- Definitional unfolding of `histAfterAct`. -/
lemma histAfterAct_def (N k : ℕ) : histAfterAct N k = obsPrefix N k ∪ actPrefix N k := rfl
/-- Membership characterization for `histAfterAct N k`. -/
lemma mem_histAfterAct_iff {N k : ℕ} {v : SeqVar N} :
    v ∈ histAfterAct N k ↔ v ∈ obsPrefix N k ∨ v ∈ actPrefix N k := Iff.rfl
@[simp, grind =] lemma inl_mem_histAfterAct_iff {N k : ℕ} {i : Fin (N + 1)} :
    Sum.inl i ∈ histAfterAct N k ↔ i.1 < k := by simp [histAfterAct_def]
@[simp, grind =] lemma inr_mem_histAfterAct_iff {N k : ℕ} {j : Fin N} :
    Sum.inr j ∈ histAfterAct N k ↔ j.1 < k := by simp [histAfterAct_def]
@[simp, grind =] lemma histAfterAct_zero (N : ℕ) : histAfterAct N 0 = ∅ := by
  simp [histAfterAct_def]
/-- Monotonicity of `histAfterAct N k` in the stage bound `k`. -/
theorem histAfterAct_mono {N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : histAfterAct N k₁ ⊆ histAfterAct N k₂ :=
  Set.union_subset_union (obsPrefix_mono hk) (actPrefix_mono hk)
/-- Observation coordinate `Sum.inl i` lies outside the preceding history `histAfterAct N i.1`. -/
theorem inl_notMem_histAfterAct {N : ℕ} (i : Fin (N + 1)) : Sum.inl i ∉ histAfterAct N i.1 := by
  simp
/-- Partial history `(L̄_{k+1}, Ā_k) = obsPrefix N (k + 1) ∪ actPrefix N k` recorded after observing
`L_{k+1}` and before selecting action `A_{k+1}`. -/
def histBeforeAct (N k : ℕ) : Set (SeqVar N) := obsPrefix N (k + 1) ∪ actPrefix N k
/-- Definitional unfolding of `histBeforeAct`. -/
lemma histBeforeAct_def (N k : ℕ) : histBeforeAct N k = obsPrefix N (k + 1) ∪ actPrefix N k := rfl
/-- Membership characterization for `histBeforeAct N k`. -/
lemma mem_histBeforeAct_iff {N k : ℕ} {v : SeqVar N} :
    v ∈ histBeforeAct N k ↔ v ∈ obsPrefix N (k + 1) ∨ v ∈ actPrefix N k := Iff.rfl
@[simp, grind =] lemma inl_mem_histBeforeAct_iff {N k : ℕ} {i : Fin (N + 1)} :
    Sum.inl i ∈ histBeforeAct N k ↔ i.1 ≤ k := by simp [histBeforeAct_def]
@[simp, grind =] lemma inr_mem_histBeforeAct_iff {N k : ℕ} {j : Fin N} :
    Sum.inr j ∈ histBeforeAct N k ↔ j.1 < k := by simp [histBeforeAct_def]
/-- Monotonicity of `histBeforeAct N k` in the stage bound `k`. -/
theorem histBeforeAct_mono {N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    histBeforeAct N k₁ ⊆ histBeforeAct N k₂ :=
  Set.union_subset_union (obsPrefix_mono (Nat.add_le_add_right hk 1)) (actPrefix_mono hk)
/-- Inclusion `histAfterAct N k ⊆ histBeforeAct N k`. -/
theorem histAfterAct_subset_histBeforeAct (N k : ℕ) : histAfterAct N k ⊆ histBeforeAct N k :=
  Set.union_subset_union_left _ (obsPrefix_mono (Nat.le_succ k))
/-- Inclusion `histBeforeAct N k ⊆ histAfterAct N (k + 1)`. -/
theorem histBeforeAct_subset_histAfterAct_succ (N k : ℕ) :
    histBeforeAct N k ⊆ histAfterAct N (k + 1) :=
  Set.union_subset_union_right _ (actPrefix_mono (Nat.le_succ k))
/-- Action coordinate `Sum.inr j` lies outside the pre-action history `histBeforeAct N j.1`. -/
theorem inr_notMem_histBeforeAct {N : ℕ} (j : Fin N) : Sum.inr j ∉ histBeforeAct N j.1 := by simp
/-- Adjoining `Sum.inl i` to `histAfterAct N i.1` yields `histBeforeAct N i.1`. -/
theorem insert_inl_histAfterAct {N : ℕ} (i : Fin (N + 1)) :
    insert (Sum.inl i) (histAfterAct N i.1) = histBeforeAct N i.1 := by
  ext v; cases v with
  | inl i' =>
    simp only [Set.mem_insert_iff, Sum.inl.injEq, inl_mem_histAfterAct_iff,
      inl_mem_histBeforeAct_iff, Fin.ext_iff]; omega
  | inr j => simp
/-- Adjoining `Sum.inr j` to `histBeforeAct N j.1` yields `histAfterAct N (j.1 + 1)`. -/
theorem insert_inr_histBeforeAct {N : ℕ} (j : Fin N) :
    insert (Sum.inr j) (histBeforeAct N j.1) = histAfterAct N (j.1 + 1) := by
  ext v; cases v with
  | inl i =>
    simp only [Set.mem_insert_iff, reduceCtorEq, inl_mem_histBeforeAct_iff,
      inl_mem_histAfterAct_iff, false_or]; omega
  | inr j' =>
    simp only [Set.mem_insert_iff, Sum.inr.injEq, inr_mem_histBeforeAct_iff,
      inr_mem_histAfterAct_iff, Fin.ext_iff]; omega
/-- At the terminal index `N`, `histBeforeAct N N` exhausts all sequential variables `Set.univ`. -/
@[simp, grind =] theorem histBeforeAct_last (N : ℕ) : histBeforeAct N N = Set.univ := by
  ext v; cases v with
  | inl i => simp [Nat.le_of_lt_succ i.2]
  | inr j => simp [j.2]
/-- Adjoining the terminal response `Sum.inl (Fin.last N)` to `histAfterAct N N` yields
`Set.univ`. -/
theorem insert_last_histAfterAct (N : ℕ) :
    insert (Sum.inl (Fin.last N)) (histAfterAct N N) = Set.univ := by
  simpa [Fin.val_last] using (insert_inl_histAfterAct (Fin.last N)).trans (histBeforeAct_last N)
end PrefixHistories
section TransitionsAndConsequences
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
/-- Updating a trajectory at a coordinate `v₀ ∉ H` leaves all coordinates in `H` unchanged. -/
lemma update_eq_on_of_notMem {H : Set (SeqVar N)} {v₀ : SeqVar N} (hv₀ : v₀ ∉ H)
    (x : ∀ v : SeqVar N, seqSpace L A v) (val : seqSpace L A v₀) :
    ∀ v ∈ H, Function.update x v₀ val v = x v := fun v hv ↦
  Function.update_of_ne (fun h : v = v₀ ↦ hv₀ (h ▸ hv)) val x
variable [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
/-- One-step observation conditional probability `p(l_{i+1} | l̄_i, ā_i)` of `Sum.inl i` given
`histAfterAct N i.1` under joint distribution `q`. -/
noncomputable def obsStepCondProb (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (i : Fin (N + 1))
    (x : ∀ v : SeqVar N, seqSpace L A v) : ℝ :=
  cylinderMarginal q (histBeforeAct N i.1) x / cylinderMarginal q (histAfterAct N i.1) x
/-- Definitional unfolding of `obsStepCondProb`. -/
lemma obsStepCondProb_def (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (i : Fin (N + 1)) :
    obsStepCondProb q i = fun x ↦
      cylinderMarginal q (histBeforeAct N i.1) x / cylinderMarginal q (histAfterAct N i.1) x := rfl
@[simp, grind =] lemma obsStepCondProb_apply (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (i : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v) :
    obsStepCondProb q i x =
      cylinderMarginal q (histBeforeAct N i.1) x / cylinderMarginal q (histAfterAct N i.1) x := rfl
/-- `obsStepCondProb q i` depends only on coordinates in `histBeforeAct N i.1`. -/
theorem dependsOn_obsStepCondProb (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (i : Fin (N + 1)) :
    DependsOn (obsStepCondProb q i) (histBeforeAct N i.1) := fun _ _ hxy ↦ by
  simp only [obsStepCondProb_apply, dependsOn_cylinderMarginal q (histBeforeAct N i.1) hxy,
    dependsOn_cylinderMarginal q (histAfterAct N i.1)
      (fun v hv ↦ hxy v (histAfterAct_subset_histBeforeAct N i.1 hv))]
/-- Nonnegativity of `obsStepCondProb q i x` when `q` is pointwise nonnegative. -/
theorem obsStepCondProb_nonneg {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hq : ∀ z, 0 ≤ q z)
    (i : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v) : 0 ≤ obsStepCondProb q i x :=
  div_nonneg (cylinderMarginal_nonneg hq _ x) (cylinderMarginal_nonneg hq _ x)
/-- One-step action conditional probability `p(a_{j+1} | l̄_{j+1}, ā_j)` of `Sum.inr j` given
`histBeforeAct N j.1` under joint distribution `q`. -/
noncomputable def actStepCondProb (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (j : Fin N)
    (x : ∀ v : SeqVar N, seqSpace L A v) : ℝ :=
  cylinderMarginal q (histAfterAct N (j.1 + 1)) x / cylinderMarginal q (histBeforeAct N j.1) x
/-- Definitional unfolding of `actStepCondProb`. -/
lemma actStepCondProb_def (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (j : Fin N) :
    actStepCondProb q j = fun x ↦
      cylinderMarginal q (histAfterAct N (j.1 + 1)) x /
        cylinderMarginal q (histBeforeAct N j.1) x := rfl
@[simp, grind =] lemma actStepCondProb_apply (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v) :
    actStepCondProb q j x =
      cylinderMarginal q (histAfterAct N (j.1 + 1)) x /
        cylinderMarginal q (histBeforeAct N j.1) x := rfl
/-- `actStepCondProb q j` depends only on coordinates in `histAfterAct N (j.1 + 1)`. -/
theorem dependsOn_actStepCondProb (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (j : Fin N) :
    DependsOn (actStepCondProb q j) (histAfterAct N (j.1 + 1)) := fun _ _ hxy ↦ by
  simp only [actStepCondProb_apply, dependsOn_cylinderMarginal q (histAfterAct N (j.1 + 1)) hxy,
    dependsOn_cylinderMarginal q (histBeforeAct N j.1)
      (fun v hv ↦ hxy v (histBeforeAct_subset_histAfterAct_succ N j.1 hv))]
/-- Nonnegativity of `actStepCondProb q j x` when `q` is pointwise nonnegative. -/
theorem actStepCondProb_nonneg {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hq : ∀ z, 0 ≤ q z)
    (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v) : 0 ≤ actStepCondProb q j x :=
  div_nonneg (cylinderMarginal_nonneg hq _ x) (cylinderMarginal_nonneg hq _ x)
/-- Expected terminal outcome consequence `∑ x, q x * k (x (Sum.inl (Fin.last N)))` of `k(Y)` under
joint distribution `q`. -/
noncomputable def expectedConsequence (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (k : L (Fin.last N) → ℝ) : ℝ :=
  ∑ x : ∀ v : SeqVar N, seqSpace L A v, q x * k (x (Sum.inl (Fin.last N)))
/-- Definitional unfolding of `expectedConsequence`. -/
lemma expectedConsequence_def (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (k : L (Fin.last N) → ℝ) :
    expectedConsequence q k =
      ∑ x : ∀ v : SeqVar N, seqSpace L A v, q x * k (x (Sum.inl (Fin.last N))) := rfl
@[simp, grind =] lemma expectedConsequence_apply (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (k : L (Fin.last N) → ℝ) :
    expectedConsequence q k =
      ∑ x : ∀ v : SeqVar N, seqSpace L A v, q x * k (x (Sum.inl (Fin.last N))) := rfl
/-- `expectedConsequence q k` factors through the marginal pushforward `mapDist` onto the terminal
outcome `Sum.inl (Fin.last N)`. -/
theorem expectedConsequence_eq_sum_mapDist (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (k : L (Fin.last N) → ℝ) :
    expectedConsequence q k = ∑ y : L (Fin.last N),
      mapDist (fun x : ∀ v : SeqVar N, seqSpace L A v ↦ x (Sum.inl (Fin.last N))) q y * k y := by
  classical
  rw [expectedConsequence_apply]
  have hrhs : (∑ y : L (Fin.last N),
      mapDist (fun x : ∀ v : SeqVar N, seqSpace L A v ↦ x (Sum.inl (Fin.last N))) q y * k y) =
      ∑ y : L (Fin.last N), ∑ x : ∀ v : SeqVar N, seqSpace L A v,
        (if (x (Sum.inl (Fin.last N)) : L (Fin.last N)) = y then q x else 0) * k y :=
    Finset.sum_congr rfl fun y _ ↦
      (congrArg (· * k y) (mapDist_apply (Y := L (Fin.last N)) _ q y)).trans
        (Finset.sum_mul _ _ _)
  rw [hrhs, Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  let y₀ : L (Fin.last N) := x (Sum.inl (Fin.last N))
  rw [Finset.sum_eq_single y₀]
  · change q x * k y₀ = (if y₀ = y₀ then q x else 0) * k y₀; rw [ite_eq_left rfl]
  · exact fun y _ hne ↦ by
      change (if y₀ = y then q x else 0) * k y = 0; rw [ite_eq_right (Ne.symm hne), zero_mul]
  · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
/-- Conditional expectation `E_q{Y* | H}(x)` of a trajectory payoff `Ystar` given coordinate subset
`H ⊆ SeqVar N` under `q`, defaulting to `0` when `cylinderMarginal q H x = 0`. -/
noncomputable def condConsequence (q Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (H : Set (SeqVar N)) (x : ∀ v : SeqVar N, seqSpace L A v) : ℝ :=
  cylinderMarginal (fun z ↦ q z * Ystar z) H x / cylinderMarginal q H x
/-- Definitional unfolding of `condConsequence`. -/
lemma condConsequence_def (q Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (H : Set (SeqVar N)) :
    condConsequence q Ystar H =
      fun x ↦ cylinderMarginal (fun z ↦ q z * Ystar z) H x / cylinderMarginal q H x := rfl
@[simp, grind =] lemma condConsequence_apply (q Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (H : Set (SeqVar N)) (x : ∀ v : SeqVar N, seqSpace L A v) :
    condConsequence q Ystar H x =
      cylinderMarginal (fun z ↦ q z * Ystar z) H x / cylinderMarginal q H x := rfl
/-- `condConsequence q Ystar H` depends only on the conditioning coordinate set `H`. -/
theorem dependsOn_condConsequence (q Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (H : Set (SeqVar N)) : DependsOn (condConsequence q Ystar H) H := fun _ _ hxy ↦ by
  simp only [condConsequence_apply, dependsOn_cylinderMarginal _ H hxy]
/-- When the conditioning marginal `cylinderMarginal q H x` vanishes, `condConsequence` evaluates
to `0`. -/
theorem condConsequence_of_marginal_eq_zero {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) {H : Set (SeqVar N)}
    {x : ∀ v : SeqVar N, seqSpace L A v} (h0 : cylinderMarginal q H x = 0) :
    condConsequence q Ystar H x = 0 := by rw [condConsequence_apply, h0, div_zero]
/-- Over the empty history `∅`, `condConsequence q Ystar ∅ x` under a probability distribution `q`
equals the unconditional expectation `∑ z, q z * Ystar z`. -/
theorem condConsequence_empty_eq_sum {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hq : IsProbDist q)
    (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    condConsequence q Ystar ∅ x = ∑ z, q z * Ystar z := by
  rw [condConsequence_apply, cylinderMarginal_empty, cylinderMarginal_empty, hq.sum_eq_one, div_one]
/-- Over the empty history `∅`, `condConsequence` of `z ↦ k (z (Sum.inl (Fin.last N)))` under a
probability distribution `q` equals `expectedConsequence q k`. -/
theorem condConsequence_empty_eq_expectedConsequence {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : IsProbDist q) (k : L (Fin.last N) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    condConsequence q (fun z ↦ k (z (Sum.inl (Fin.last N)))) ∅ x = expectedConsequence q k :=
  condConsequence_empty_eq_sum hq _ x
/-- Over the full variable set `Set.univ`, `condConsequence q Ystar Set.univ x = Ystar x` whenever
`0 < q x`. -/
theorem condConsequence_univ_of_pos {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) {x : ∀ v : SeqVar N, seqSpace L A v}
    (hqx : 0 < q x) : condConsequence q Ystar Set.univ x = Ystar x := by
  rw [condConsequence_apply, cylinderMarginal_univ, cylinderMarginal_univ,
    mul_div_cancel_left₀ _ hqx.ne']
/-- Summing `cylinderMarginal f (insert v₀ H)` over `val : seqSpace L A v₀` (`v₀ ∉ H`) recovers
`cylinderMarginal f H`. -/
theorem sum_update_cylinderMarginal_insert (f : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    {H : Set (SeqVar N)} {v₀ : SeqVar N} (hv₀ : v₀ ∉ H) (x : ∀ v : SeqVar N, seqSpace L A v) :
    (∑ val : seqSpace L A v₀, cylinderMarginal f (insert v₀ H) (Function.update x v₀ val)) =
      cylinderMarginal f H x := by
  classical
  simp_rw [cylinderMarginal_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_eq_single (z v₀)]
  · refine ite_congr (propext ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
    · rw [← update_eq_on_of_notMem hv₀ x (z v₀) v hv]
      exact h v (Set.mem_insert_of_mem v₀ hv)
    · rcases Set.mem_insert_iff.mp hv with rfl | hvH
      · simp
      · rw [update_eq_on_of_notMem hv₀ x (z v₀) v hvH]; exact h v hvH
  · intro val _ hne; refine ite_eq_right fun hall ↦ hne ?_
    simpa using (hall v₀ (Set.mem_insert v₀ H)).symm
  · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
private lemma cylinderMarginal_mul_eq_zero_of_eq_zero {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : ∀ z, 0 ≤ q z) (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) {U : Set (SeqVar N)}
    {x : ∀ v : SeqVar N, seqSpace L A v} (h0 : cylinderMarginal q U x = 0) :
    cylinderMarginal (fun z ↦ q z * Ystar z) U x = 0 := by
  classical
  rw [cylinderMarginal_eq_sum] at h0 ⊢
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ by
    split_ifs; exacts [hq z, le_rfl]).mp h0
  refine Finset.sum_eq_zero fun z hz ↦ ?_
  have hz0 := hall z hz; split_ifs at hz0 ⊢; exacts [by rw [hz0, zero_mul], rfl]
/-- Single-coordinate tower-law decomposition for `condConsequence`: conditioning on `H` expands as
the conditional-probability-weighted sum over `val : seqSpace L A v₀` (`v₀ ∉ H`) of
`condConsequence` conditioned on `insert v₀ H`. -/
theorem condConsequence_step {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hq : ∀ z, 0 ≤ q z)
    (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) {H : Set (SeqVar N)} {v₀ : SeqVar N}
    (hv₀ : v₀ ∉ H) (x : ∀ v : SeqVar N, seqSpace L A v) :
    condConsequence q Ystar H x =
      ∑ val : seqSpace L A v₀,
        (cylinderMarginal q (insert v₀ H) (Function.update x v₀ val) / cylinderMarginal q H x) *
          condConsequence q Ystar (insert v₀ H) (Function.update x v₀ val) := by
  rw [condConsequence_apply, ← sum_update_cylinderMarginal_insert _ hv₀ x, Finset.sum_div]
  refine Finset.sum_congr rfl fun val _ ↦ ?_
  rw [condConsequence_apply]
  set x' := Function.update x v₀ val
  by_cases hm : cylinderMarginal q (insert v₀ H) x' = 0
  · rw [hm, cylinderMarginal_mul_eq_zero_of_eq_zero hq Ystar hm, zero_div, zero_mul]
  · by_cases hc : cylinderMarginal q H x = 0
    · simp [hc]
    · field_simp [hm, hc]
/-- Observation-step backward recursion for `condConsequence` from `histBeforeAct N i.1` down to
`histAfterAct N i.1`. -/
theorem condConsequence_histAfterAct_eq_sum_obs {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : ∀ z, 0 ≤ q z) (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (i : Fin (N + 1))
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    condConsequence q Ystar (histAfterAct N i.1) x =
      ∑ l : L i, obsStepCondProb q i (Function.update x (Sum.inl i) l) *
        condConsequence q Ystar (histBeforeAct N i.1) (Function.update x (Sum.inl i) l) := by
  rw [condConsequence_step hq Ystar (inl_notMem_histAfterAct i) x]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [insert_inl_histAfterAct i, obsStepCondProb_apply,
    dependsOn_cylinderMarginal q (histAfterAct N i.1)
      (update_eq_on_of_notMem (inl_notMem_histAfterAct i) x l)]
/-- Action-step backward recursion for `condConsequence` from `histAfterAct N (j.1 + 1)` down to
`histBeforeAct N j.1`. -/
theorem condConsequence_histBeforeAct_eq_sum_act {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hq : ∀ z, 0 ≤ q z) (Ystar : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (j : Fin N)
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    condConsequence q Ystar (histBeforeAct N j.1) x =
      ∑ a : A j, actStepCondProb q j (Function.update x (Sum.inr j) a) *
        condConsequence q Ystar (histAfterAct N (j.1 + 1)) (Function.update x (Sum.inr j) a) := by
  rw [condConsequence_step hq Ystar (inr_notMem_histBeforeAct j) x]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [insert_inr_histBeforeAct j, actStepCondProb_apply,
    dependsOn_cylinderMarginal q (histBeforeAct N j.1)
      (update_eq_on_of_notMem (inr_notMem_histBeforeAct j) x a)]
end TransitionsAndConsequences
section DynamicStrategies
universe u
/-- A non-randomized dynamic treatment strategy on an `N`-stage horizon assigns at each stage
`j : Fin N` an action `act j l : A j` depending only on observations `l i` with `i.1 ≤ j.1`. -/
@[ext] structure DynamicStrategy {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u) where
  /-- Stage-`j` decision rule mapping an observation trajectory `l` to an action in `A j`. -/
  act : ∀ (j : Fin N), (∀ i : Fin (N + 1), L i) → A j
  /-- Non-anticipativity: `act j` depends only on observations up to stage `j.1`. -/
  dependsOn_prefix : ∀ (j : Fin N) ⦃l₁ l₂ : ∀ i : Fin (N + 1), L i⦄,
    (∀ i : Fin (N + 1), i.1 ≤ j.1 → l₁ i = l₂ i) → act j l₁ = act j l₂
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
/-- Full action sequence `∀ j : Fin N, A j` induced by a `DynamicStrategy` along `l`. -/
def DynamicStrategy.inducedActions (g : DynamicStrategy L A) (l : ∀ i : Fin (N + 1), L i) :
    ∀ j : Fin N, A j := fun j ↦ g.act j l
/-- Definitional unfolding of `DynamicStrategy.inducedActions`. -/
lemma DynamicStrategy.inducedActions_def (g : DynamicStrategy L A) (l : ∀ i : Fin (N + 1), L i) :
    g.inducedActions l = fun j ↦ g.act j l := rfl
@[simp, grind =] lemma DynamicStrategy.inducedActions_apply (g : DynamicStrategy L A)
    (l : ∀ i : Fin (N + 1), L i) (j : Fin N) : g.inducedActions l j = g.act j l := rfl
/-- Prefix invariance of `DynamicStrategy.inducedActions`: if `l₁` and `l₂` agree up to stage `m`,
then `g.inducedActions l₁ j = g.inducedActions l₂ j` for every `j` with `j.1 ≤ m`. -/
theorem DynamicStrategy.inducedActions_eq_of_prefix_eq (g : DynamicStrategy L A)
    {l₁ l₂ : ∀ i : Fin (N + 1), L i} {m : ℕ} (hl : ∀ i : Fin (N + 1), i.1 ≤ m → l₁ i = l₂ i)
    {j : Fin N} (hj : j.1 ≤ m) : g.inducedActions l₁ j = g.inducedActions l₂ j :=
  g.dependsOn_prefix j fun i hi ↦ hl i (hi.trans hj)
/-- Static treatment strategy prescribing a fixed action tuple `a₀ : ∀ j : Fin N, A j`. -/
def DynamicStrategy.static (a₀ : ∀ j : Fin N, A j) : DynamicStrategy L A where
  act j _ := a₀ j
  dependsOn_prefix _ _ _ _ := rfl
/-- Definitional unfolding of `DynamicStrategy.static`. -/
lemma DynamicStrategy.static_def (a₀ : ∀ j : Fin N, A j) :
    (DynamicStrategy.static a₀ : DynamicStrategy L A) = ⟨fun j _ ↦ a₀ j, fun _ _ _ _ ↦ rfl⟩ := rfl
@[simp, grind =] lemma DynamicStrategy.static_act (a₀ : ∀ j : Fin N, A j) (j : Fin N)
    (l : ∀ i : Fin (N + 1), L i) :
    (DynamicStrategy.static a₀ : DynamicStrategy L A).act j l = a₀ j := rfl
/-- Degenerate `{0, 1}` action kernel associated with a non-randomized strategy `g` at stage `j`,
evaluating to `1` iff `g.act j (fun i ↦ x (Sum.inl i)) = (show A j from x (Sum.inr j))`. -/
noncomputable def DynamicStrategy.actionKernel (g : DynamicStrategy L A) (j : Fin N)
    (x : ∀ v : SeqVar N, seqSpace L A v) : ℝ := by
  classical exact if g.act j (fun i ↦ x (Sum.inl i)) = (show A j from x (Sum.inr j)) then 1 else 0
/-- Definitional unfolding of `DynamicStrategy.actionKernel`. -/
lemma DynamicStrategy.actionKernel_def (g : DynamicStrategy L A) (j : Fin N) :
    g.actionKernel j = fun x ↦ by
      classical
      exact if g.act j (fun i ↦ x (Sum.inl i)) = (show A j from x (Sum.inr j)) then 1 else 0 := rfl
@[simp, grind =] lemma DynamicStrategy.actionKernel_apply (g : DynamicStrategy L A) (j : Fin N)
    [DecidableEq (A j)] (x : ∀ v : SeqVar N, seqSpace L A v) :
    g.actionKernel j x =
      if g.act j (fun i ↦ x (Sum.inl i)) = (show A j from x (Sum.inr j)) then 1 else 0 := by
  dsimp only [DynamicStrategy.actionKernel]; split_ifs <;> rfl
/-- Nonnegativity of `DynamicStrategy.actionKernel`. -/
theorem DynamicStrategy.actionKernel_nonneg (g : DynamicStrategy L A) (j : Fin N)
    (x : ∀ v : SeqVar N, seqSpace L A v) : 0 ≤ g.actionKernel j x := by
  classical rw [DynamicStrategy.actionKernel_apply]; split_ifs <;> norm_num
/-- `g.actionKernel j` depends only on coordinates in `histAfterAct N (j.1 + 1)`. -/
theorem DynamicStrategy.dependsOn_actionKernel (g : DynamicStrategy L A) (j : Fin N) :
    DependsOn (g.actionKernel j) (histAfterAct N (j.1 + 1)) := fun x₁ x₂ hxy ↦ by
  classical
  rw [DynamicStrategy.actionKernel_apply, DynamicStrategy.actionKernel_apply]
  have ha : (show A j from x₁ (Sum.inr j)) = x₂ (Sum.inr j) :=
    hxy (Sum.inr j) (inr_mem_histAfterAct_iff.mpr (Nat.lt_succ_self j.1))
  have hl : g.act j (fun i ↦ x₁ (Sum.inl i)) = g.act j (fun i ↦ x₂ (Sum.inl i)) :=
    g.dependsOn_prefix j fun i hi ↦
      hxy (Sum.inl i) (inl_mem_histAfterAct_iff.mpr (Nat.lt_succ_of_le hi))
  rw [ha, hl]
/-- Predicate asserting that joint distribution `q` implements the non-randomized dynamic strategy
`g`, i.e., `actStepCondProb q j x = g.actionKernel j x` whenever `histBeforeAct N j.1` has positive
probability under `q`. -/
def IsDeterministicRegime [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
    (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (g : DynamicStrategy L A) : Prop :=
  ∀ (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v),
    0 < cylinderMarginal q (histBeforeAct N j.1) x → actStepCondProb q j x = g.actionKernel j x
/-- Definitional unfolding of `IsDeterministicRegime`. -/
lemma isDeterministicRegime_def [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
    (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (g : DynamicStrategy L A) :
    IsDeterministicRegime q g = ∀ (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v),
      0 < cylinderMarginal q (histBeforeAct N j.1) x →
        actStepCondProb q j x = g.actionKernel j x := rfl
@[simp, grind =] lemma isDeterministicRegime_iff [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
    {q : (∀ v : SeqVar N, seqSpace L A v) → ℝ} {g : DynamicStrategy L A} :
    IsDeterministicRegime q g ↔ ∀ (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v),
      0 < cylinderMarginal q (histBeforeAct N j.1) x →
        actStepCondProb q j x = g.actionKernel j x := Iff.rfl
end DynamicStrategies
/-! ### 2. Simple Stability and Partial-History Positivity -/
section SimpleStabilityAndPositivity
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u} {S : Type*}
  [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
/-- Simple stability across a regime family `p`: at every observation stage `i : Fin (N + 1)`
(including `Y` at `Fin.last N`), `{Sum.inl i}` is conditionally independent of the regime given the
preceding observable history `histAfterAct N i.1`. -/
def IsSimpleStable (p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ) : Prop :=
  ∀ i : Fin (N + 1), CrossRegimeIndep p {Sum.inl i} (histAfterAct N i.1)
/-- Definitional unfolding of `IsSimpleStable`. -/
lemma isSimpleStable_def (p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ) :
    IsSimpleStable p = ∀ i : Fin (N + 1), CrossRegimeIndep p {Sum.inl i} (histAfterAct N i.1) := rfl
@[simp, grind =] lemma isSimpleStable_iff {p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ} :
    IsSimpleStable p ↔ ∀ i : Fin (N + 1), CrossRegimeIndep p {Sum.inl i} (histAfterAct N i.1) :=
  Iff.rfl
/-- Density characterization of `IsSimpleStable`: for every stage `i : Fin (N + 1)`, there exists a
regime-free kernel `q` depending only on `histBeforeAct N i.1` matching `obsStepCondProb (p s) i x`
whenever `0 < cylinderMarginal (p s) (histAfterAct N i.1) x`. -/
theorem isSimpleStable_iff_exists_common_kernel {p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ} :
    IsSimpleStable p ↔ ∀ i : Fin (N + 1), ∃ q : (∀ v : SeqVar N, seqSpace L A v) → ℝ,
      DependsOn q (histBeforeAct N i.1) ∧ ∀ (s : S) (x : ∀ v : SeqVar N, seqSpace L A v),
        0 < cylinderMarginal (p s) (histAfterAct N i.1) x → obsStepCondProb (p s) i x = q x := by
  rw [isSimpleStable_iff]; refine forall_congr' fun i ↦ ?_
  have hu : ({Sum.inl i} : Set (SeqVar N)) ∪ histAfterAct N i.1 = histBeforeAct N i.1 := by
    rw [Set.singleton_union, insert_inl_histAfterAct]
  rw [crossRegimeIndep_iff, hu]; rfl
/-- Under `IsSimpleStable p`, one-step observation conditional probabilities agree across any pair
of regimes `s₀, s₁` on histories with strictly positive probability under both regimes. -/
theorem IsSimpleStable.obsStepCondProb_eq_of_pos {p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (h : IsSimpleStable p) (i : Fin (N + 1)) {s₀ s₁ : S} {x : ∀ v : SeqVar N, seqSpace L A v}
    (h₀ : 0 < cylinderMarginal (p s₀) (histAfterAct N i.1) x)
    (h₁ : 0 < cylinderMarginal (p s₁) (histAfterAct N i.1) x) :
    obsStepCondProb (p s₀) i x = obsStepCondProb (p s₁) i x := by
  obtain ⟨q, -, hq⟩ := isSimpleStable_iff_exists_common_kernel.mp h i
  exact (hq s₀ x h₀).trans (hq s₁ x h₁).symm
/-- Partial-history support inclusion (`E ⊆ O`) for sequential probability distributions: under
`IsDiscreteAbsCont pe po`, any partial history `H ⊆ SeqVar N` with strictly positive marginal under
`pe` also has strictly positive marginal under `po`. -/
theorem IsDiscreteAbsCont.cylinderMarginal_pos_of_pos
    {pe po : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (h : IsDiscreteAbsCont pe po) (hpe : IsProbDist pe) (hpo : IsProbDist po)
    (H : Set (SeqVar N)) {x : ∀ v : SeqVar N, seqSpace L A v}
    (hx : 0 < cylinderMarginal pe H x) : 0 < cylinderMarginal po H x :=
  (isDiscreteAbsCont_iff_cylinderMarginal hpe hpo).mp h H x hx
/-- Combining `IsSimpleStable p` with positivity `IsDiscreteAbsCont (p e) (p o)` identifies every
interventional observation transition `obsStepCondProb (p e) i x` on `{p e > 0}` with its
observational counterpart `obsStepCondProb (p o) i x`. -/
theorem IsSimpleStable.obsStepCondProb_eq_of_isDiscreteAbsCont
    {p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hstab : IsSimpleStable p)
    {e o : S} (habs : IsDiscreteAbsCont (p e) (p o))
    (hpe : IsProbDist (p e)) (hpo : IsProbDist (p o))
    (i : Fin (N + 1)) {x : ∀ v : SeqVar N, seqSpace L A v}
    (hx : 0 < cylinderMarginal (p e) (histAfterAct N i.1) x) :
    0 < cylinderMarginal (p o) (histAfterAct N i.1) x ∧
      obsStepCondProb (p e) i x = obsStepCondProb (p o) i x := by
  have hxo := habs.cylinderMarginal_pos_of_pos hpe hpo (histAfterAct N i.1) hx
  exact ⟨hxo, hstab.obsStepCondProb_eq_of_pos i hx hxo⟩
end SimpleStabilityAndPositivity
/-! ### 3. Influence-Diagram Parent-Child Positivity -/
section ParentChildPositivity
universe u
variable {V : Type*} {α : V → Type u} {S : Type*}
/-- Parent-child positivity for a regime-indexed CPT family `K` on domain digraph `D₀` and action
node set `actSet`: for every action node `v ∈ actSet`, parent configuration `pa`, and action value
`a : α v`, `0 < K e v pa a` implies `0 < K o v pa a`. -/
def HasParentChildPositivity (D₀ : Digraph V) (actSet : Set V)
    (K : S → ∀ v : V, (∀ w : D₀.inNeighborSet v, α w.1) → α v → ℝ) (e o : S) : Prop :=
  ∀ v ∈ actSet, ∀ (pa : ∀ w : D₀.inNeighborSet v, α w.1) (a : α v),
    0 < K e v pa a → 0 < K o v pa a
/-- Definitional unfolding of `HasParentChildPositivity`. -/
lemma hasParentChildPositivity_def (D₀ : Digraph V) (actSet : Set V)
    (K : S → ∀ v : V, (∀ w : D₀.inNeighborSet v, α w.1) → α v → ℝ) (e o : S) :
    HasParentChildPositivity D₀ actSet K e o =
      ∀ v ∈ actSet, ∀ (pa : ∀ w : D₀.inNeighborSet v, α w.1) (a : α v),
        0 < K e v pa a → 0 < K o v pa a := rfl
@[simp, grind =] lemma hasParentChildPositivity_iff {D₀ : Digraph V} {actSet : Set V}
    {K : S → ∀ v : V, (∀ w : D₀.inNeighborSet v, α w.1) → α v → ℝ} {e o : S} :
    HasParentChildPositivity D₀ actSet K e o ↔
      ∀ v ∈ actSet, ∀ (pa : ∀ w : D₀.inNeighborSet v, α w.1) (a : α v),
        0 < K e v pa a → 0 < K o v pa a := Iff.rfl
/-- On any finite acyclic influence diagram `D : Digraph (Option V)` whose direct regime children
lie in `actSet`, `HasParentChildPositivity` implies discrete absolute continuity
`IsDiscreteAbsCont (idRegimeDist D K e) (idRegimeDist D K o)`. -/
theorem isDiscreteAbsCont_idRegimeDist_of_hasParentChildPositivity
    [Fintype V] [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)] [Fintype (∀ v, α v)]
    {D : Digraph (Option V)} (hD : D.IsAcyclic) {actSet : Set V}
    {K : S → ∀ v : V, (∀ w : (domainDigraph D).inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsRegimeCPTFamily D K) (hch : ∀ v : V, D.Adj none (some v) → v ∈ actSet)
    {e o : S} (hpos : HasParentChildPositivity (domainDigraph D) actSet K e o) :
    IsDiscreteAbsCont (idRegimeDist D K e) (idRegimeDist D K o) := by
  rw [isDiscreteAbsCont_iff_pointwise (isProbDist_idRegimeDist hD hK e)
    (isProbDist_idRegimeDist hD hK o)]
  obtain ⟨hCPT, hinv⟩ := isRegimeCPTFamily_iff.mp hK
  intro x hxe; rw [idRegimeDist_apply] at hxe ⊢
  refine Finset.prod_pos fun v _ ↦ ?_
  have hv_pos : 0 < K e v (fun w ↦ x w.1) (x v) := by
    by_contra! hle
    exact hxe.ne' (Finset.prod_eq_zero (Finset.mem_univ v)
      (le_antisymm hle ((hCPT e).nonneg v (fun w ↦ x w.1) (x v))))
  by_cases hadj : D.Adj none (some v)
  · exact hasParentChildPositivity_iff.mp hpos v (hch v hadj) (fun w ↦ x w.1) (x v) hv_pos
  · rwa [← hinv v hadj e o]
/-- Observable-projection absolute continuity induced by `HasParentChildPositivity` along any map
`φ : (∀ v, α v) → Y` into a finite codomain `Y`. -/
theorem isDiscreteAbsCont_mapDist_idRegimeDist_of_hasParentChildPositivity
    {Y : Type*} [Fintype V] [Fintype Y] [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    [Fintype (∀ v, α v)] {D : Digraph (Option V)} (hD : D.IsAcyclic) {actSet : Set V}
    {K : S → ∀ v : V, (∀ w : (domainDigraph D).inNeighborSet v, α w.1) → α v → ℝ}
    (hK : IsRegimeCPTFamily D K) (hch : ∀ v : V, D.Adj none (some v) → v ∈ actSet)
    {e o : S} (hpos : HasParentChildPositivity (domainDigraph D) actSet K e o)
    (φ : (∀ v, α v) → Y) :
    IsDiscreteAbsCont (mapDist φ (idRegimeDist D K e)) (mapDist φ (idRegimeDist D K o)) :=
  (isDiscreteAbsCont_idRegimeDist_of_hasParentChildPositivity hD hK hch hpos).mapDist φ
end ParentChildPositivity

end Papers.arxiv_1010_3425
