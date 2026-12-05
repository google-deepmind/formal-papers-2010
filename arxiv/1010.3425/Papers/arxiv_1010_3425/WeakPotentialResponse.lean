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

public import Papers.arxiv_1010_3425.PotentialResponseIdentification

/-!
# Weak Potential-Response Models Without Stability (Section 10.2)

Formalization of the first half of Section 10.2 of
`arXiv:1010.3425v1` (`apd_vd_reformatted.tex`) under standard Lean axioms:
- Weak potential-response space `WeakPotRespVar N` modeling `(L̄_{o,N}, Ā_{o,N}, Y_o, Y_e)`;
- Pointwise consistency, response-only sequential ignorability, distributional consistency, and
  evaluability;
- Fictitious bridge distributions and the sharp bridge
  theorem (Theorem 10.3, equations (35)–(40) including equation (36)).

For response-marginal absolute continuity $\mathrm{Law}(Y_e) \ll \mathrm{Law}(Y_o)$, deterministic
`G`-recursion Corollary 10.4, and the Section 10.2.1 Theorem 10.3 counterexample, see
`Papers/arxiv_1010_3425/WeakPRIdentification.lean`.

## Main declarations

- **Weak potential-response carriers and conditions**: `WeakPotRespVar`, `weakPotRespSpace`,
  `weakPotRespEquiv`, `weakObsConfig`, `weakObsDist`, `weakExpRespDist`,
  `HasWeakPRPointwiseConsistency`, `HasWeakPRSeqIgnorability`, `HasWeakPRDistConsistency`,
  `HasWeakPRPointwiseConsistency.hasWeakPRDistConsistency`, `IsEvaluableStrategy`,
  `isEvaluableStrategy_iff_hasStepActionPositivity`, `HasObsStrategyPositivity.isEvaluableStrategy`.
- **Fictitious bridge sequence (sharp Theorem 10.3)**: `fictitiousProj`, `fictitiousDist`,
  `fictitiousDist_eq_ite`, `isBridgeDistSeq_fictitiousDist`,
  `isBridgeDistSeq_fictitiousDist_of_hasObsStrategyPositivity`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:judith}`, `\label{cond:eval}`: `WeakPotRespVar`, `weakPotRespSpace`,
  `HasWeakPRPointwiseConsistency`, `HasWeakPRSeqIgnorability`, `HasWeakPRDistConsistency`,
  `IsEvaluableStrategy`.
- `\label{sec:conn1}`, `\label{eq:fict}`: `fictitiousProj`, `fictitiousDist`,
  `fictitiousDist_eq_ite`, `isBridgeDistSeq_fictitiousDist`,
  `isBridgeDistSeq_fictitiousDist_of_hasObsStrategyPositivity`.

## Formalization notes

See `Papers/arxiv_1010_3425/README.md` (`## Formalization Notes` §1; `apd_vd_reformatted.tex`,
lines 2712–2717): `isBridgeDistSeq_fictitiousDist` establishes the sharp valid form of Theorem 10.3
(equations (35)–(40), equation (36), and Condition 8.1); for the counterexample showing why
full-trajectory `Definition 5.2` positivity fails, see
`Papers/arxiv_1010_3425/WeakPRIdentification.lean`.
-/

public section

namespace Papers.arxiv_1010_3425

open Digraph ProbabilityTheory
open scoped BigOperators

/-! ### 1. Weak Potential-Response Carriers and Conditions (Section 10.2) -/

section WeakPotRespCarriers
universe u

/-- Index type for weak potential-response models: `some v` represents an
observational coordinate in `(L̄_{o,N}, Ā_{o,N}, Y_o)` and `none` represents `Y_e`. -/
abbrev WeakPotRespVar (N : ℕ) : Type := Option (SeqVar N)

/-- State space on `WeakPotRespVar N`: `L (Fin.last N)` at `none` (`Y_e`) and `seqSpace L A v` at
`some v`. -/
abbrev weakPotRespSpace {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u) :
    WeakPotRespVar N → Type u
  | none => L (Fin.last N)
  | some v => seqSpace L A v

lemma weakPotRespSpace_none {N : ℕ} (L : Fin (N + 1) → Type u)
    (A : Fin N → Type u) : weakPotRespSpace L A none = L (Fin.last N) := rfl

lemma weakPotRespSpace_some {N : ℕ} (L : Fin (N + 1) → Type u)
    (A : Fin N → Type u) (v : SeqVar N) :
    weakPotRespSpace L A (some v) = seqSpace L A v := rfl

instance instFintypeWeakPotRespSpace {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] :
    ∀ q : WeakPotRespVar N, Fintype (weakPotRespSpace L A q)
  | none => inferInstanceAs (Fintype (L (Fin.last N)))
  | some v => inferInstanceAs (Fintype (seqSpace L A v))

instance instNonemptyWeakPotRespSpace {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)] :
    ∀ q : WeakPotRespVar N, Nonempty (weakPotRespSpace L A q)
  | none => inferInstanceAs (Nonempty (L (Fin.last N)))
  | some v => inferInstanceAs (Nonempty (seqSpace L A v))

instance instDecidableEqWeakPotRespSpace {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    [∀ i, DecidableEq (L i)] [∀ j, DecidableEq (A j)] :
    ∀ q : WeakPotRespVar N, DecidableEq (weakPotRespSpace L A q)
  | none => inferInstanceAs (DecidableEq (L (Fin.last N)))
  | some v => inferInstanceAs (DecidableEq (seqSpace L A v))

/-- Equivalence splitting `∀ q : WeakPotRespVar N, weakPotRespSpace L A q` into `(L̄_o, Ā_o, Y_o)`
and `Y_e`. -/
@[expose] def weakPotRespEquiv {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u) :
    (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) ≃
      (∀ v : SeqVar N, seqSpace L A v) × L (Fin.last N) where
  toFun ω := (fun v ↦ ω (some v), ω none)
  invFun pair | none => pair.2 | some v => pair.1 v
  left_inv ω := funext fun q ↦ by cases q <;> rfl
  right_inv _ := rfl

/-- Builds a `WeakPotRespVar N` configuration from an observational trajectory `x` and `Y_e = y`. -/
@[expose] def weakObsConfig {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    (x : ∀ v : SeqVar N, seqSpace L A v) (y : L (Fin.last N)) :
    ∀ q : WeakPotRespVar N, weakPotRespSpace L A q
  | none => y
  | some v => x v

@[simp, grind =] lemma weakObsConfig_none {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    (x : ∀ v : SeqVar N, seqSpace L A v) (y : L (Fin.last N)) :
    weakObsConfig x y none = y := rfl

@[simp, grind =] lemma weakObsConfig_some {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    (x : ∀ v : SeqVar N, seqSpace L A v) (y : L (Fin.last N)) (v : SeqVar N) :
    weakObsConfig x y (some v) = x v := rfl

variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
  [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]

/-- Observational marginal distribution on `(L̄_{o,N}, Ā_{o,N}, Y_o)` induced from `p`. -/
@[expose] noncomputable def weakObsDist
    (p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ) :
    (∀ v : SeqVar N, seqSpace L A v) → ℝ :=
  mapDist (fun ω v ↦ ω (some v)) p

lemma weakObsDist_def (p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ) :
    weakObsDist p = mapDist (fun ω v ↦ ω (some v)) p := rfl

/-- Marginal distribution of the interventional potential response `Y_e` under `p`. -/
@[expose] noncomputable def weakExpRespDist
    (p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ) : L (Fin.last N) → ℝ :=
  mapDist (fun ω ↦ ω none) p

theorem weakObsDist_nonneg {p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (x : ∀ v : SeqVar N, seqSpace L A v) : 0 ≤ weakObsDist p x := by
  classical rw [weakObsDist, mapDist_apply]
  exact Finset.sum_nonneg fun ω _ ↦ by split_ifs; exacts [hp ω, le_rfl]

theorem isProbDist_weakObsDist {p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ}
    (hp : IsProbDist p) : IsProbDist (weakObsDist p) := isProbDist_mapDist _ hp

theorem weakExpRespDist_nonneg {p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (y : L (Fin.last N)) : 0 ≤ weakExpRespDist p y := by
  classical rw [weakExpRespDist, mapDist_apply]
  exact Finset.sum_nonneg fun ω _ ↦ by split_ifs; exacts [hp ω, le_rfl]

theorem isProbDist_weakExpRespDist {p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ}
    (hp : IsProbDist p) : IsProbDist (weakExpRespDist p) := isProbDist_mapDist _ hp

theorem cylinderMarginal_weakObsDist
    (p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ) (S : Set (SeqVar N))
    (x : ∀ v : SeqVar N, seqSpace L A v) (y : L (Fin.last N)) :
    cylinderMarginal (weakObsDist p) S x =
      cylinderMarginal p (Option.some '' S) (weakObsConfig x y) := by
  simpa [weakObsDist] using cylinderMarginal_mapDist_pi Option.some p S (weakObsConfig x y)

/-- Pointwise consistency (Condition 10.4): on `{p > 0}`,
`Ā_{o,N} = ḡ(L̄_{o,N})` implies `Y_o = Y_e`. -/
@[expose] def HasWeakPRPointwiseConsistency
    (p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ) (g : DynamicStrategy L A) : Prop :=
  ∀ ω : ∀ q : WeakPotRespVar N, weakPotRespSpace L A q, 0 < p ω →
    (∀ j : Fin N,
      (show A j from ω (some (Sum.inr j))) = g.act j (fun i ↦ ω (some (Sum.inl i)))) →
    (show L (Fin.last N) from ω (some (Sum.inl (Fin.last N)))) = ω none

omit [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] in
lemma hasWeakPRPointwiseConsistency_def
    (p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ) (g : DynamicStrategy L A) :
    HasWeakPRPointwiseConsistency p g = ∀ ω, 0 < p ω →
      (∀ j : Fin N,
        (show A j from ω (some (Sum.inr j))) = g.act j (fun i ↦ ω (some (Sum.inl i)))) →
      (show L (Fin.last N) from ω (some (Sum.inl (Fin.last N)))) = ω none := rfl

omit [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] in
@[simp, grind =] lemma hasWeakPRPointwiseConsistency_iff
    {p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ} {g : DynamicStrategy L A} :
    HasWeakPRPointwiseConsistency p g ↔ ∀ ω, 0 < p ω →
      (∀ j : Fin N,
        (show A j from ω (some (Sum.inr j))) = g.act j (fun i ↦ ω (some (Sum.inl i)))) →
      (show L (Fin.last N) from ω (some (Sum.inl (Fin.last N)))) = ω none := Iff.rfl

/-- Response-only sequential ignorability (Condition 10.5): for every
stage `j : Fin N` and `l`, `A_{o,j+1} ⊥ Y_e | (L̄_{o,j+1} = l̄_{j+1}, Ā_{o,j} = ḡ(l̄_j))`. -/
@[expose] def HasWeakPRSeqIgnorability
    (p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ) (g : DynamicStrategy L A) : Prop :=
  ∀ (j : Fin N) (l : ∀ i : Fin (N + 1), L i),
    PointCondIndep p {(some (Sum.inr j))} {none} (Option.some '' histBeforeAct N j.1)
      (weakObsConfig (g.traj l) (l (Fin.last N)))

lemma hasWeakPRSeqIgnorability_def
    (p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ) (g : DynamicStrategy L A) :
    HasWeakPRSeqIgnorability p g = ∀ (j : Fin N) (l : ∀ i : Fin (N + 1), L i),
      PointCondIndep p {(some (Sum.inr j))} {none} (Option.some '' histBeforeAct N j.1)
        (weakObsConfig (g.traj l) (l (Fin.last N))) := rfl

@[simp, grind =] lemma hasWeakPRSeqIgnorability_iff
    {p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ} {g : DynamicStrategy L A} :
    HasWeakPRSeqIgnorability p g ↔ ∀ (j : Fin N) (l : ∀ i : Fin (N + 1), L i),
      PointCondIndep p {(some (Sum.inr j))} {none} (Option.some '' histBeforeAct N j.1)
        (weakObsConfig (g.traj l) (l (Fin.last N))) := Iff.rfl

/-- Distributional response consistency (Condition 10.6): given
`L̄_{o,N} = l̄_N, Ā_{o,N} = ḡ(l̄_N)` with positive probability, `Y_o` and `Y_e` have the same
conditional distribution. -/
@[expose] def HasWeakPRDistConsistency
    (p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ) (g : DynamicStrategy L A) : Prop :=
  ∀ l : ∀ i : Fin (N + 1), L i,
    0 < cylinderMarginal (weakObsDist p) (histAfterAct N N) (g.traj l) →
      cylinderMarginal p (Option.some '' histBeforeAct N N)
          (weakObsConfig (g.traj l) (l (Fin.last N))) /
        cylinderMarginal (weakObsDist p) (histAfterAct N N) (g.traj l) =
      cylinderMarginal p (insert none (Option.some '' histAfterAct N N))
          (weakObsConfig (g.traj l) (l (Fin.last N))) /
        cylinderMarginal (weakObsDist p) (histAfterAct N N) (g.traj l)

lemma hasWeakPRDistConsistency_def
    (p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ) (g : DynamicStrategy L A) :
    HasWeakPRDistConsistency p g = ∀ l : ∀ i : Fin (N + 1), L i,
      0 < cylinderMarginal (weakObsDist p) (histAfterAct N N) (g.traj l) →
        cylinderMarginal p (Option.some '' histBeforeAct N N)
            (weakObsConfig (g.traj l) (l (Fin.last N))) /
          cylinderMarginal (weakObsDist p) (histAfterAct N N) (g.traj l) =
        cylinderMarginal p (insert none (Option.some '' histAfterAct N N))
            (weakObsConfig (g.traj l) (l (Fin.last N))) /
          cylinderMarginal (weakObsDist p) (histAfterAct N N) (g.traj l) := rfl

@[simp, grind =] lemma hasWeakPRDistConsistency_iff
    {p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ} {g : DynamicStrategy L A} :
    HasWeakPRDistConsistency p g ↔ ∀ l : ∀ i : Fin (N + 1), L i,
      0 < cylinderMarginal (weakObsDist p) (histAfterAct N N) (g.traj l) →
        cylinderMarginal p (Option.some '' histBeforeAct N N)
            (weakObsConfig (g.traj l) (l (Fin.last N))) /
          cylinderMarginal (weakObsDist p) (histAfterAct N N) (g.traj l) =
        cylinderMarginal p (insert none (Option.some '' histAfterAct N N))
            (weakObsConfig (g.traj l) (l (Fin.last N))) /
          cylinderMarginal (weakObsDist p) (histAfterAct N N) (g.traj l) := Iff.rfl

theorem HasWeakPRDistConsistency.marginal_eq
    {p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ} {g : DynamicStrategy L A}
    (hcons : HasWeakPRDistConsistency p g) (l : ∀ i : Fin (N + 1), L i)
    (hpos : 0 < cylinderMarginal (weakObsDist p) (histAfterAct N N) (g.traj l)) :
    cylinderMarginal p (insert none (Option.some '' histAfterAct N N))
        (weakObsConfig (g.traj l) (l (Fin.last N))) =
      cylinderMarginal p (Option.some '' histBeforeAct N N)
        (weakObsConfig (g.traj l) (l (Fin.last N))) :=
  (div_left_inj₀ hpos.ne').mp (hcons l hpos).symm

/-- Condition 10.4 (`HasWeakPRPointwiseConsistency`) implies Condition 10.6
(`HasWeakPRDistConsistency`). -/
theorem HasWeakPRPointwiseConsistency.hasWeakPRDistConsistency
    {p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {g : DynamicStrategy L A} (hpc : HasWeakPRPointwiseConsistency p g) :
    HasWeakPRDistConsistency p g := by
  intro l _
  congr 1
  rw [cylinderMarginal_eq_eventProb, cylinderMarginal_eq_eventProb]
  refine eventProb_congr_pos (fun ω hω ↦ ?_) hp
  simp only [Set.mem_ofPred_eq]
  have heq_act : (∀ q ∈ Option.some '' histAfterAct N N,
      ω q = weakObsConfig (g.traj l) (l (Fin.last N)) q) →
      (show L (Fin.last N) from ω (some (Sum.inl (Fin.last N)))) = ω none := fun hall ↦ by
    refine hpc ω hω fun j ↦ ?_
    have hj : (show A j from ω (some (Sum.inr j))) = g.act j l :=
      hall (some (Sum.inr j)) ⟨Sum.inr j, inr_mem_histAfterAct_iff.mpr j.2, rfl⟩
    refine hj.trans (g.dependsOn_prefix j fun i hi ↦ ?_)
    exact (hall (some (Sum.inl i))
      ⟨Sum.inl i, inl_mem_histAfterAct_iff.mpr (lt_of_le_of_lt hi j.2), rfl⟩).symm
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · have ha : ∀ q ∈ Option.some '' histAfterAct N N,
        ω q = weakObsConfig (g.traj l) (l (Fin.last N)) q := fun r hr ↦ by
      obtain ⟨v, hv, rfl⟩ := hr
      exact h (some v) ⟨v, histAfterAct_subset_histBeforeAct N N hv, rfl⟩
    rcases Set.mem_insert_iff.mp hq with rfl | hq'
    · exact (heq_act ha).symm.trans (h (some (Sum.inl (Fin.last N)))
        ⟨Sum.inl (Fin.last N), by simp, rfl⟩)
    · exact ha q hq'
  · obtain ⟨v, hv, rfl⟩ := hq
    have hv' : v ∈ insert (Sum.inl (Fin.last N)) (histAfterAct N N) := by
      have h_ins := insert_inl_histAfterAct (Fin.last N)
      rw [Fin.val_last] at h_ins
      exact h_ins ▸ hv
    rcases Set.mem_insert_iff.mp hv' with rfl | hv''
    · exact (heq_act fun r hr ↦ h r (.inr hr)).trans (h none (.inl rfl))
    · exact h (some v) (.inr ⟨v, hv'', rfl⟩)

/-- Evaluability of deterministic strategy `g` (Condition 10.7). -/
@[expose] def IsEvaluableStrategy (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) : Prop :=
  ∀ (j : Fin N) (l : ∀ i : Fin (N + 1), L i),
    0 < cylinderMarginal po (histBeforeAct N j.1) (g.traj l) →
      0 < cylinderMarginal po (histAfterAct N (j.1 + 1)) (g.traj l)

lemma isEvaluableStrategy_def (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) :
    IsEvaluableStrategy po g = ∀ (j : Fin N) (l : ∀ i : Fin (N + 1), L i),
      0 < cylinderMarginal po (histBeforeAct N j.1) (g.traj l) →
        0 < cylinderMarginal po (histAfterAct N (j.1 + 1)) (g.traj l) := rfl

@[simp, grind =] lemma isEvaluableStrategy_iff
    {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ} {g : DynamicStrategy L A} :
    IsEvaluableStrategy po g ↔ ∀ (j : Fin N) (l : ∀ i : Fin (N + 1), L i),
      0 < cylinderMarginal po (histBeforeAct N j.1) (g.traj l) →
        0 < cylinderMarginal po (histAfterAct N (j.1 + 1)) (g.traj l) := Iff.rfl

/-- Equivalence between `IsEvaluableStrategy po g` and
`HasStepActionPositivity po g.actionKernel`. -/
theorem isEvaluableStrategy_iff_hasStepActionPositivity
    {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (g : DynamicStrategy L A) :
    IsEvaluableStrategy po g ↔ HasStepActionPositivity po g.actionKernel := by
  have hπ := isActionKernelSpec_actionKernel g
  refine ⟨fun heval j x hb ha ↦ ?_, fun hpos j l hb ↦ ?_⟩
  · let l : ∀ i : Fin (N + 1), L i := fun i ↦ x (Sum.inl i)
    have hact : ∀ r : Fin N, r.1 ≤ j.1 →
        (show A r from x (Sum.inr r)) = g.act r l := fun r hr ↦ by
      have hker : 0 < g.actionKernel r x := by
        rcases lt_or_eq_of_le hr with hlt | heq
        · exact (hπ.prod_pos_iff j.1 x).mp hb.2 r hlt
        · exact Fin.ext heq ▸ ha
      exact ((pos_actionKernel_iff g r x).mp hker).symm
    have hag : ∀ v ∈ histAfterAct N (j.1 + 1), g.traj l v = x v := fun v hv ↦ by
      cases v with
      | inl i => rfl
      | inr r => exact (hact r (Nat.lt_succ_iff.mp (inr_mem_histAfterAct_iff.mp hv))).symm
    have hbef : ∀ v ∈ histBeforeAct N j.1, g.traj l v = x v :=
      fun v hv ↦ hag v (histBeforeAct_subset_histAfterAct_succ N j.1 hv)
    rw [dependsOn_cylinderMarginal po (histAfterAct N (j.1 + 1)) (fun v hv ↦ (hag v hv).symm)]
    exact heval j l (by rw [dependsOn_cylinderMarginal po (histBeforeAct N j.1) hbef]; exact hb.1)
  · refine hpos j (g.traj l) ⟨hb, (hπ.prod_pos_iff j.1 (g.traj l)).mpr fun r _ ↦ ?_⟩ ?_
    · rw [DynamicStrategy.actionKernel_traj]; exact zero_lt_one
    · rw [DynamicStrategy.actionKernel_traj]; exact zero_lt_one

/-- Condition 10.1 (`HasObsStrategyPositivity po g`) implies evaluability (Condition 10.7). -/
theorem HasObsStrategyPositivity.isEvaluableStrategy
    {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hpo : ∀ x, 0 ≤ po x)
    {g : DynamicStrategy L A} (hpos : HasObsStrategyPositivity po g) :
    IsEvaluableStrategy po g :=
  (isEvaluableStrategy_iff_hasStepActionPositivity g).mpr (hpos.hasStepActionPositivity hpo)

end WeakPotRespCarriers

/-! ### 2. Fictitious Bridge Distributions and Sharp Theorem 10.3 -/

section FictitiousBridge
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}

/-- Stage-`m` fictitious projection: observational `(L̄_{o,m}, Ā_{o,m})`,
observational covariates `L_{o,i}` with strategy-assigned actions `g(L̄_o)` from stage `m` onward,
and `Y_e` at `Sum.inl (Fin.last N)`. -/
@[expose] def fictitiousProj (g : DynamicStrategy L A) (m : Fin (N + 1))
    (ω : ∀ q : WeakPotRespVar N, weakPotRespSpace L A q) : ∀ v : SeqVar N, seqSpace L A v
  | Sum.inl i =>
    if h : i = Fin.last N then cast (congrArg L h.symm) (ω none) else ω (some (Sum.inl i))
  | Sum.inr j =>
    if j.1 < m.1 then ω (some (Sum.inr j)) else g.act j (fun i ↦ ω (some (Sum.inl i)))

@[simp, grind =] lemma fictitiousProj_inl_last (g : DynamicStrategy L A) (m : Fin (N + 1))
    (ω : ∀ q : WeakPotRespVar N, weakPotRespSpace L A q) :
    fictitiousProj g m ω (Sum.inl (Fin.last N)) = ω none := by
  dsimp only [fictitiousProj]; exact dite_eq_left rfl

@[simp] lemma fictitiousProj_inl_of_lt (g : DynamicStrategy L A) (m : Fin (N + 1))
    (ω : ∀ q : WeakPotRespVar N, weakPotRespSpace L A q) {i : Fin (N + 1)} (hi : i.1 < N) :
    fictitiousProj g m ω (Sum.inl i) = ω (some (Sum.inl i)) := by
  dsimp only [fictitiousProj]
  exact dite_eq_right fun h ↦ absurd (congrArg Fin.val h) (Nat.ne_of_lt hi)

@[simp] lemma fictitiousProj_inr_of_lt (g : DynamicStrategy L A) (m : Fin (N + 1))
    (ω : ∀ q : WeakPotRespVar N, weakPotRespSpace L A q) {j : Fin N} (hj : j.1 < m.1) :
    fictitiousProj g m ω (Sum.inr j) = ω (some (Sum.inr j)) := by
  dsimp only [fictitiousProj]; exact ite_eq_left hj

@[simp] lemma fictitiousProj_inr_of_le (g : DynamicStrategy L A) (m : Fin (N + 1))
    (ω : ∀ q : WeakPotRespVar N, weakPotRespSpace L A q) {j : Fin N} (hj : m.1 ≤ j.1) :
    fictitiousProj g m ω (Sum.inr j) = g.act j (fun i ↦ ω (some (Sum.inl i))) := by
  dsimp only [fictitiousProj]; exact ite_eq_right (Nat.not_lt.mpr hj)

variable [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]

/-- Stage-`m` fictitious bridge distribution. -/
@[expose] noncomputable def fictitiousDist
    (p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ)
    (g : DynamicStrategy L A) (m : Fin (N + 1)) :
    (∀ v : SeqVar N, seqSpace L A v) → ℝ :=
  mapDist (fictitiousProj g m) p

lemma fictitiousDist_def (p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ)
    (g : DynamicStrategy L A) (m : Fin (N + 1)) :
    fictitiousDist p g m = mapDist (fictitiousProj g m) p := rfl

/-- Explicit closed-form evaluation of `fictitiousDist p g m` matching `\label{eq:fict}`. -/
theorem fictitiousDist_eq_ite
    (p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ)
    (g : DynamicStrategy L A) (m : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v) :
    fictitiousDist p g m x = (by
      classical
      exact if ∀ j : Fin N, m.1 ≤ j.1 →
          (show A j from x (Sum.inr j)) = g.act j (fun i ↦ x (Sum.inl i)) then
        cylinderMarginal p (Option.some '' (obsPrefix N N ∪ actPrefix N m.1) ∪ {none})
          (weakObsConfig x (x (Sum.inl (Fin.last N))))
      else 0) := by
  classical
  rw [fictitiousDist, mapDist_apply, cylinderMarginal_eq_sum]
  by_cases hact : ∀ j : Fin N, m.1 ≤ j.1 →
      (show A j from x (Sum.inr j)) = g.act j (fun i ↦ x (Sum.inl i))
  · rw [ite_eq_left hact]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
    refine ite_congr (propext ⟨fun h q hq ↦ ?_, fun h ↦ funext fun v ↦ ?_⟩)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    · rcases hq with ⟨v, hv, rfl⟩ | rfl
      · rcases hv with hv | hv
        · obtain ⟨i, hi, rfl⟩ := mem_obsPrefix_iff.mp hv
          exact (fictitiousProj_inl_of_lt g m ω hi).symm.trans (congrFun h (Sum.inl i))
        · obtain ⟨j, hj, rfl⟩ := mem_actPrefix_iff.mp hv
          exact (fictitiousProj_inr_of_lt g m ω hj).symm.trans (congrFun h (Sum.inr j))
      · exact (fictitiousProj_inl_last g m ω).symm.trans (congrFun h (Sum.inl (Fin.last N)))
    · cases v with
      | inl i =>
        by_cases hi : i = Fin.last N
        · subst hi; rw [fictitiousProj_inl_last]; exact h none (.inr rfl)
        · have hlt : i.1 < N := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) (fun hv ↦ hi (Fin.ext hv))
          rw [fictitiousProj_inl_of_lt g m ω hlt]
          exact h (some (Sum.inl i)) (.inl ⟨Sum.inl i, .inl (inl_mem_obsPrefix_iff.mpr hlt), rfl⟩)
      | inr j =>
        by_cases hj : j.1 < m.1
        · rw [fictitiousProj_inr_of_lt g m ω hj]
          exact h (some (Sum.inr j)) (.inl ⟨Sum.inr j, .inr (inr_mem_actPrefix_iff.mpr hj), rfl⟩)
        · have hm : m.1 ≤ j.1 := Nat.not_lt.mp hj
          rw [fictitiousProj_inr_of_le g m ω hm]
          refine (g.dependsOn_prefix j fun i hij ↦ ?_).trans (hact j hm).symm
          exact h (some (Sum.inl i))
            (.inl ⟨Sum.inl i, .inl (inl_mem_obsPrefix_iff.mpr (lt_of_le_of_lt hij j.2)), rfl⟩)
  · rw [ite_eq_right hact]
    refine Finset.sum_eq_zero fun ω _ ↦ ite_eq_right fun h ↦ hact fun j hm ↦ ?_
    have hlt : ∀ i : Fin (N + 1), i.1 ≤ j.1 → ω (some (Sum.inl i)) = x (Sum.inl i) :=
      fun i hi ↦ by
        have hiN : i.1 < N := lt_of_le_of_lt hi j.2
        simpa [fictitiousProj_inl_of_lt g m ω hiN] using congrFun h (Sum.inl i)
    have hxr := congrFun h (Sum.inr j)
    rw [fictitiousProj_inr_of_le g m ω hm] at hxr
    exact hxr.symm.trans (g.dependsOn_prefix j hlt)

private lemma cylinderMarginal_fictitiousDist_eq_of_subset
    (p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ) (g : DynamicStrategy L A)
    (m : Fin (N + 1)) {H : Set (SeqVar N)} (hH : H ⊆ obsPrefix N N ∪ actPrefix N m.1)
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    cylinderMarginal (fictitiousDist p g m) H x = cylinderMarginal (weakObsDist p) H x := by
  classical
  have hy : L (Fin.last N) := x (Sum.inl (Fin.last N))
  rw [cylinderMarginal_weakObsDist p H x hy, cylinderMarginal_eq_eventProb, fictitiousDist,
    eventProb_mapDist, cylinderMarginal_eq_eventProb]
  congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine ⟨fun h q hq ↦ ?_, fun h v hv ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hq
    rcases hH hv with hvo | hva
    · obtain ⟨i, hi, rfl⟩ := mem_obsPrefix_iff.mp hvo
      simpa [fictitiousProj_inl_of_lt g m ω hi] using h (Sum.inl i) hv
    · obtain ⟨j, hj, rfl⟩ := mem_actPrefix_iff.mp hva
      simpa [fictitiousProj_inr_of_lt g m ω hj] using h (Sum.inr j) hv
  · rcases hH hv with hvo | hva
    · obtain ⟨i, hi, rfl⟩ := mem_obsPrefix_iff.mp hvo
      simpa [fictitiousProj_inl_of_lt g m ω hi] using h (some (Sum.inl i)) ⟨Sum.inl i, hv, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_actPrefix_iff.mp hva
      simpa [fictitiousProj_inr_of_lt g m ω hj] using h (some (Sum.inr j)) ⟨Sum.inr j, hv, rfl⟩

/-- **Sharp Theorem 10.3**: under `IsProbDist p`, `HasWeakPRDistConsistency`,
`HasWeakPRSeqIgnorability`, and `IsEvaluableStrategy` (Conditions 10.6, 10.5, 10.7), the fictitious
family `fictitiousDist p g` satisfies `IsBridgeDistSeq (weakObsDist p) g.actionKernel
(weakExpRespDist p)` (equations (35)–(40), including equation (36)) and
`HasStepActionPositivity (weakObsDist p) g.actionKernel` (Condition 8.1). -/
theorem isBridgeDistSeq_fictitiousDist
    {p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ} (hp : IsProbDist p)
    {g : DynamicStrategy L A} (hcons : HasWeakPRDistConsistency p g)
    (hign : HasWeakPRSeqIgnorability p g) (heval : IsEvaluableStrategy (weakObsDist p) g) :
    IsBridgeDistSeq (weakObsDist p) g.actionKernel (weakExpRespDist p) (fictitiousDist p g) ∧
      HasStepActionPositivity (weakObsDist p) g.actionKernel := by
  classical
  have hpos81 := (isEvaluableStrategy_iff_hasStepActionPositivity g).mp heval
  have hπ := isActionKernelSpec_actionKernel g
  refine ⟨⟨fun m ↦ isProbDist_mapDist _ hp, ?_, fun m x ↦ ?_, fun i x hga ↦ ?_,
      fun j x hgb hq_bef ↦ ?_, fun j x hga hq ↦ ?_⟩, hpos81⟩
  · rw [fictitiousDist, mapDist_comp]
    have hfn : ((fun x ↦ x (Sum.inl (Fin.last N))) ∘ fictitiousProj g 0) = fun ω ↦ ω none :=
      funext fun ω ↦ fictitiousProj_inl_last g 0 ω
    rw [hfn]; rfl
  · have hsub : histAfterAct N m.1 ⊆ obsPrefix N N ∪ actPrefix N m.1 :=
      Set.union_subset_union (obsPrefix_mono (Nat.le_of_lt_succ m.2)) Set.Subset.rfl
    rw [cylinderMarginal_fictitiousDist_eq_of_subset p g m hsub x]
  · have hsub_aft : histAfterAct N i.1 ⊆ obsPrefix N N ∪ actPrefix N i.1 :=
      Set.union_subset_union (obsPrefix_mono (Nat.le_of_lt_succ i.2)) Set.Subset.rfl
    rw [obsStepCondProb_apply, obsStepCondProb_apply,
      cylinderMarginal_fictitiousDist_eq_of_subset p g i hsub_aft x]
    cases i using Fin.lastCases with
    | cast j =>
      have hsub_bef : histBeforeAct N j.castSucc.1 ⊆ obsPrefix N N ∪ actPrefix N j.castSucc.1 :=
        Set.union_subset_union (obsPrefix_mono j.2) Set.Subset.rfl
      rw [cylinderMarginal_fictitiousDist_eq_of_subset p g j.castSucc hsub_bef x]
    | last =>
      let l : ∀ r : Fin (N + 1), L r := fun r ↦ x (Sum.inl r)
      have hact : ∀ j : Fin N, (show A j from x (Sum.inr j)) = g.act j l := fun j ↦
        ((pos_actionKernel_iff g j x).mp
          ((hπ.prod_pos_iff N x).mp (by simpa [Fin.val_last] using hga.2) j j.2)).symm
      have hx_eq : g.traj l = x := funext fun v ↦ by
        cases v with | inl _ => rfl | inr j => exact (hact j).symm
      have hpos_aft : 0 < cylinderMarginal (weakObsDist p) (histAfterAct N N) (g.traj l) := by
        simpa [hx_eq, Fin.val_last] using hga.1
      have hnum : cylinderMarginal (fictitiousDist p g (Fin.last N)) (histBeforeAct N N) x =
          cylinderMarginal (weakObsDist p) (histBeforeAct N N) x := by
        rw [histBeforeAct_last, cylinderMarginal_univ, cylinderMarginal_univ,
          fictitiousDist_eq_ite p g (Fin.last N) x,
          ite_eq_left fun j hm ↦
            absurd (by simpa only [Fin.val_last] using hm) (not_le_of_gt j.2)]
        have hc := hcons.marginal_eq l hpos_aft
        have hcfg_eq : weakObsConfig x (x (Sum.inl (Fin.last N))) =
            weakObsConfig (g.traj l) (l (Fin.last N)) :=
          funext fun q ↦ by cases q <;> [rfl; exact (congrFun hx_eq _).symm]
        rw [hcfg_eq, Fin.val_last, ← histAfterAct_def, Set.union_singleton, hc,
          ← cylinderMarginal_weakObsDist p (histBeforeAct N N) (g.traj l) (l (Fin.last N)),
          histBeforeAct_last, cylinderMarginal_univ, hx_eq]
      rw [Fin.val_last, hnum]
  · rw [actStepCondProb_apply, DynamicStrategy.actionKernel_apply,
      cylinderMarginal_eq_eventProb, cylinderMarginal_eq_eventProb,
      fictitiousDist, eventProb_mapDist, eventProb_mapDist]
    have hact_dep : ∀ ω : ∀ q : WeakPotRespVar N, weakPotRespSpace L A q,
        (∀ v ∈ histBeforeAct N j.1, fictitiousProj g j.castSucc ω v = x v) →
        g.act j (fun i ↦ ω (some (Sum.inl i))) = g.act j (fun i ↦ x (Sum.inl i)) := fun ω hω ↦
      g.dependsOn_prefix j fun i hi ↦ by
        have hv := hω (Sum.inl i) (inl_mem_histBeforeAct_iff.mpr hi)
        rwa [fictitiousProj_inl_of_lt g j.castSucc ω (lt_of_le_of_lt hi j.2)] at hv
    by_cases hmatch : g.act j (fun i ↦ x (Sum.inl i)) = (show A j from x (Sum.inr j))
    · rw [ite_eq_left hmatch]
      have heq_set :
          fictitiousProj g j.castSucc ⁻¹' {z | ∀ v ∈ histAfterAct N (j.1 + 1), z v = x v} =
          fictitiousProj g j.castSucc ⁻¹' {z | ∀ v ∈ histBeforeAct N j.1, z v = x v} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        refine ⟨fun h v hv ↦ h v (histBeforeAct_subset_histAfterAct_succ N j.1 hv), fun h v hv ↦ ?_⟩
        rw [← insert_inr_histBeforeAct j] at hv
        rcases Set.mem_insert_iff.mp hv with rfl | hv'
        · rw [fictitiousProj_inr_of_le g j.castSucc ω (by simp [Fin.val_castSucc])]
          exact (hact_dep ω h).trans hmatch
        · exact h v hv'
      rw [heq_set]
      refine div_self ?_
      rw [fictitiousDist, cylinderMarginal_eq_eventProb, eventProb_mapDist] at hq_bef
      exact hq_bef.ne'
    · rw [ite_eq_right hmatch]
      have hemp : fictitiousProj g j.castSucc ⁻¹' {z | ∀ v ∈ histAfterAct N (j.1 + 1), z v = x v} =
          ∅ := by
        ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have hbef : ∀ v ∈ histBeforeAct N j.1, fictitiousProj g j.castSucc ω v = x v :=
          fun v hv ↦ h v (histBeforeAct_subset_histAfterAct_succ N j.1 hv)
        have hj := h (Sum.inr j) (inr_mem_histAfterAct_iff.mpr (Nat.lt_succ_self j.1))
        rw [fictitiousProj_inr_of_le g j.castSucc ω (by simp [Fin.val_castSucc])] at hj
        exact hmatch ((hact_dep ω hbef).symm.trans hj)
      rw [hemp, eventProb_empty, zero_div]
  · let l : ∀ r : Fin (N + 1), L r := fun r ↦ x (Sum.inl r)
    let cfg := weakObsConfig (g.traj l) (l (Fin.last N))
    have hact : ∀ r : Fin N, r.1 < j.1 + 1 → (show A r from x (Sum.inr r)) = g.act r l :=
      fun r hr ↦
        ((pos_actionKernel_iff g r x).mp ((hπ.prod_pos_iff (j.1 + 1) x).mp hga.2 r hr)).symm
    have hbef_x : ∀ v ∈ histBeforeAct N j.1, cfg (some v) = x v := fun v hv ↦ by
      cases v with
      | inl _ => rfl
      | inr r => exact (hact r (Nat.lt_succ_of_lt (inr_mem_histBeforeAct_iff.mp hv))).symm
    have hj_eq : (show A j from x (Sum.inr j)) = g.act j l := hact j (Nat.lt_succ_self j.1)
    have hcfg_none : cfg none = x (Sum.inl (Fin.last N)) := rfl
    have hcfg_j : cfg (some (Sum.inr j)) = x (Sum.inr j) := hj_eq.symm
    have hrj : j.1 < j.succ.1 := by simp [Fin.val_succ]
    have hev_cast_num : cylinderMarginal (fictitiousDist p g j.castSucc)
          (insert (Sum.inl (Fin.last N)) (histAfterAct N (j.1 + 1))) x =
        eventProb p {ω | (∀ q ∈ ({none} : Set (WeakPotRespVar N)), ω q = cfg q) ∧
          ∀ q ∈ Option.some '' histBeforeAct N j.1, ω q = cfg q} := by
      rw [cylinderMarginal_eq_eventProb, fictitiousDist, eventProb_mapDist]
      congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        forall_eq, hcfg_none]
      refine ⟨fun h ↦ ⟨by simpa [fictitiousProj_inl_last] using h _ (.inl rfl), fun q hq ↦ ?_⟩,
          fun ⟨hn, hc⟩ v hv ↦ ?_⟩
      · obtain ⟨v, hv, rfl⟩ := hq
        have hv' : v ∈ histAfterAct N (j.1 + 1) := histBeforeAct_subset_histAfterAct_succ N j.1 hv
        rw [hbef_x v hv]; have hmv := h v (.inr hv')
        cases v with
        | inl i =>
          have hiN : i.1 < N := lt_of_le_of_lt (inl_mem_histBeforeAct_iff.mp hv) j.2
          simpa [fictitiousProj_inl_of_lt g j.castSucc ω hiN] using hmv
        | inr r =>
          have hr : r.1 < (j.castSucc).1 := inr_mem_histBeforeAct_iff.mp hv
          simpa [fictitiousProj_inr_of_lt g j.castSucc ω hr] using hmv
      · rcases Set.mem_insert_iff.mp hv with rfl | hv'
        · simpa [fictitiousProj_inl_last] using hn
        · rw [← insert_inr_histBeforeAct j] at hv'
          rcases Set.mem_insert_iff.mp hv' with rfl | hvb
          · rw [fictitiousProj_inr_of_le g j.castSucc ω (by simp [Fin.val_castSucc])]
            refine (g.dependsOn_prefix j fun i hi ↦ ?_).trans hj_eq.symm
            simpa [cfg, weakObsConfig_some] using hc (some (Sum.inl i))
              ⟨Sum.inl i, inl_mem_histBeforeAct_iff.mpr hi, rfl⟩
          · rw [← hbef_x v hvb]
            have hcv := hc (some v) ⟨v, hvb, rfl⟩
            cases v with
            | inl i =>
              have hiN : i.1 < N := lt_of_le_of_lt (inl_mem_histBeforeAct_iff.mp hvb) j.2
              simpa [fictitiousProj_inl_of_lt g j.castSucc ω hiN] using hcv
            | inr r =>
              have hr : r.1 < (j.castSucc).1 := inr_mem_histBeforeAct_iff.mp hvb
              simpa [fictitiousProj_inr_of_lt g j.castSucc ω hr] using hcv
    have hev_cast_den : cylinderMarginal (fictitiousDist p g j.castSucc)
          (histAfterAct N (j.1 + 1)) x =
        eventProb p {ω | ∀ q ∈ Option.some '' histBeforeAct N j.1, ω q = cfg q} := by
      rw [cylinderMarginal_eq_eventProb, fictitiousDist, eventProb_mapDist]
      congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      refine ⟨fun h q hq ↦ ?_, fun hc v hv ↦ ?_⟩
      · obtain ⟨v, hv, rfl⟩ := hq
        rw [hbef_x v hv]; have hmv := h v (histBeforeAct_subset_histAfterAct_succ N j.1 hv)
        cases v with
        | inl i =>
          have hiN : i.1 < N := lt_of_le_of_lt (inl_mem_histBeforeAct_iff.mp hv) j.2
          simpa [fictitiousProj_inl_of_lt g j.castSucc ω hiN] using hmv
        | inr r =>
          have hr : r.1 < (j.castSucc).1 := inr_mem_histBeforeAct_iff.mp hv
          simpa [fictitiousProj_inr_of_lt g j.castSucc ω hr] using hmv
      · rw [← insert_inr_histBeforeAct j] at hv
        rcases Set.mem_insert_iff.mp hv with rfl | hvb
        · rw [fictitiousProj_inr_of_le g j.castSucc ω (by simp [Fin.val_castSucc])]
          refine (g.dependsOn_prefix j fun i hi ↦ ?_).trans hj_eq.symm
          simpa [cfg, weakObsConfig_some] using hc (some (Sum.inl i))
            ⟨Sum.inl i, inl_mem_histBeforeAct_iff.mpr hi, rfl⟩
        · rw [← hbef_x v hvb]
          have hcv := hc (some v) ⟨v, hvb, rfl⟩
          cases v with
          | inl i =>
            have hiN : i.1 < N := lt_of_le_of_lt (inl_mem_histBeforeAct_iff.mp hvb) j.2
            simpa [fictitiousProj_inl_of_lt g j.castSucc ω hiN] using hcv
          | inr r =>
            have hr : r.1 < (j.castSucc).1 := inr_mem_histBeforeAct_iff.mp hvb
            simpa [fictitiousProj_inr_of_lt g j.castSucc ω hr] using hcv
    have hev_succ_num : cylinderMarginal (fictitiousDist p g j.succ)
          (insert (Sum.inl (Fin.last N)) (histAfterAct N (j.1 + 1))) x =
        eventProb p {ω | (∀ q ∈ ({some (Sum.inr j)} : Set (WeakPotRespVar N)), ω q = cfg q) ∧
          (∀ q ∈ ({none} : Set (WeakPotRespVar N)), ω q = cfg q) ∧
          ∀ q ∈ Option.some '' histBeforeAct N j.1, ω q = cfg q} := by
      rw [cylinderMarginal_eq_eventProb, fictitiousDist, eventProb_mapDist]
      congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        forall_eq, hcfg_none, hcfg_j]
      refine ⟨fun h ↦ ⟨?_, ?_, fun q hq ↦ ?_⟩, fun ⟨hjω, hn, hc⟩ v hv ↦ ?_⟩
      · simpa [fictitiousProj_inr_of_lt g j.succ ω hrj] using
          h (Sum.inr j) (.inr (inr_mem_histAfterAct_iff.mpr (Nat.lt_succ_self j.1)))
      · simpa [fictitiousProj_inl_last] using h _ (.inl rfl)
      · obtain ⟨v, hv, rfl⟩ := hq
        rw [hbef_x v hv]
        have hmv := h v (.inr (histBeforeAct_subset_histAfterAct_succ N j.1 hv))
        cases v with
        | inl i =>
          have hiN : i.1 < N := lt_of_le_of_lt (inl_mem_histBeforeAct_iff.mp hv) j.2
          simpa [fictitiousProj_inl_of_lt g j.succ ω hiN] using hmv
        | inr r =>
          have hr : r.1 < j.succ.1 :=
            lt_trans (inr_mem_histBeforeAct_iff.mp hv) (Nat.lt_succ_self _)
          simpa [fictitiousProj_inr_of_lt g j.succ ω hr] using hmv
      · rcases Set.mem_insert_iff.mp hv with rfl | hv'
        · simpa [fictitiousProj_inl_last] using hn
        · rw [← insert_inr_histBeforeAct j] at hv'
          rcases Set.mem_insert_iff.mp hv' with rfl | hvb
          · simpa [fictitiousProj_inr_of_lt g j.succ ω hrj] using hjω
          · rw [← hbef_x v hvb]
            have hcv := hc (some v) ⟨v, hvb, rfl⟩
            cases v with
            | inl i =>
              have hiN : i.1 < N := lt_of_le_of_lt (inl_mem_histBeforeAct_iff.mp hvb) j.2
              simpa [fictitiousProj_inl_of_lt g j.succ ω hiN] using hcv
            | inr r =>
              have hr : r.1 < j.succ.1 :=
                lt_trans (inr_mem_histBeforeAct_iff.mp hvb) (Nat.lt_succ_self _)
              simpa [fictitiousProj_inr_of_lt g j.succ ω hr] using hcv
    have hev_succ_den : cylinderMarginal (fictitiousDist p g j.succ) (histAfterAct N (j.1 + 1)) x =
        eventProb p {ω | (∀ q ∈ ({some (Sum.inr j)} : Set (WeakPotRespVar N)), ω q = cfg q) ∧
          ∀ q ∈ Option.some '' histBeforeAct N j.1, ω q = cfg q} := by
      rw [cylinderMarginal_eq_eventProb, fictitiousDist, eventProb_mapDist]
      congr 1; ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        forall_eq, hcfg_j]
      refine ⟨fun h ↦ ⟨?_, fun q hq ↦ ?_⟩, fun ⟨hjω, hc⟩ v hv ↦ ?_⟩
      · simpa [fictitiousProj_inr_of_lt g j.succ ω hrj] using
          h (Sum.inr j) (inr_mem_histAfterAct_iff.mpr (Nat.lt_succ_self j.1))
      · obtain ⟨v, hv, rfl⟩ := hq
        rw [hbef_x v hv]
        have hmv := h v (histBeforeAct_subset_histAfterAct_succ N j.1 hv)
        cases v with
        | inl i =>
          have hiN : i.1 < N := lt_of_le_of_lt (inl_mem_histBeforeAct_iff.mp hv) j.2
          simpa [fictitiousProj_inl_of_lt g j.succ ω hiN] using hmv
        | inr r =>
          have hr : r.1 < j.succ.1 :=
            lt_trans (inr_mem_histBeforeAct_iff.mp hv) (Nat.lt_succ_self _)
          simpa [fictitiousProj_inr_of_lt g j.succ ω hr] using hmv
      · rw [← insert_inr_histBeforeAct j] at hv
        rcases Set.mem_insert_iff.mp hv with rfl | hvb
        · simpa [fictitiousProj_inr_of_lt g j.succ ω hrj] using hjω
        · rw [← hbef_x v hvb]
          have hcv := hc (some v) ⟨v, hvb, rfl⟩
          cases v with
          | inl i =>
            have hiN : i.1 < N := lt_of_le_of_lt (inl_mem_histBeforeAct_iff.mp hvb) j.2
            simpa [fictitiousProj_inl_of_lt g j.succ ω hiN] using hcv
          | inr r =>
            have hr : r.1 < j.succ.1 :=
              lt_trans (inr_mem_histBeforeAct_iff.mp hvb) (Nat.lt_succ_self _)
            simpa [fictitiousProj_inr_of_lt g j.succ ω hr] using hcv
    have hsucc_pos :
        0 < cylinderMarginal (fictitiousDist p g j.succ) (histAfterAct N (j.1 + 1)) x := by
      have hsub : histAfterAct N (j.1 + 1) ⊆ obsPrefix N N ∪ actPrefix N j.succ.1 := by
        rw [Fin.val_succ]
        exact Set.union_subset_union (obsPrefix_mono j.2) Set.Subset.rfl
      rw [cylinderMarginal_fictitiousDist_eq_of_subset p g j.succ hsub x]
      exact hga.1
    rw [hev_cast_num, hev_cast_den, hev_succ_num, hev_succ_den]
    rw [hev_cast_den] at hq
    rw [hev_succ_den] at hsucc_pos
    exact (div_eq_div_iff hq.ne' hsucc_pos.ne').mpr ((mul_comm _ _).trans (hign j l cfg cfg).symm)

/-- Specialization of `isBridgeDistSeq_fictitiousDist` under Condition 10.1
(`HasObsStrategyPositivity (weakObsDist p) g`). -/
theorem isBridgeDistSeq_fictitiousDist_of_hasObsStrategyPositivity
    {p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ} (hp : IsProbDist p)
    {g : DynamicStrategy L A} (hpos : HasObsStrategyPositivity (weakObsDist p) g)
    (hcons : HasWeakPRDistConsistency p g) (hign : HasWeakPRSeqIgnorability p g) :
    IsBridgeDistSeq (weakObsDist p) g.actionKernel (weakExpRespDist p) (fictitiousDist p g) ∧
      HasStepActionPositivity (weakObsDist p) g.actionKernel :=
  isBridgeDistSeq_fictitiousDist hp hcons hign
    (hpos.isEvaluableStrategy (weakObsDist_nonneg hp.nonneg))

end FictitiousBridge

end Papers.arxiv_1010_3425
