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

public import Papers.arxiv_1010_3425.ManipulatedDiagram

/-!
# Constructing Admissible and Stagewise-Minimal Covariate Sequences

Formalization of Section 9 of `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`), constructing canonical
and stagewise inclusion-minimal admissible covariate sequences on manipulated influence diagrams
under standard Lean axioms.

## Main declarations

- **Conditions and maximal admissible prefixes**:
  `HasObsSupersetParents`, `domainDigraph_manipulatedID_mono`,
  `some_mem_ancestorSet_manipulatedID_mono`, `HasAllActionsAncestral`,
  `ancestorSet_manipulatedID_singleton_mono`, `nonAction_nonDescendants_manipulatedID_zero_iff`,
  `maxAdmissiblePrefix`, `maxAdmissiblePrefix_mono`, `yNode_notMem_maxAdmissiblePrefix`.
- **Canonical and stagewise-minimal admissible sequences**:
  `canonicalAdmissibleSeq`, `pairwise_disjoint_canonicalAdmissibleSeq`,
  `biUnion_le_canonicalAdmissibleSeq_eq`, `IsStageAdmissible`, `IsAdmissibleCovSeq`,
  `exists_isAdmissibleCovSeq_iff`, `isAdmissibleCovSeq_canonical_of_exists`,
  `isAdmissibleCovSeq_of_subset_maxAdmissiblePrefix_sdiff`,
  `IsStagewiseMinimalAdmissibleCovSeq`, `exists_isStagewiseMinimalAdmissibleCovSeq`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:vdproof}`, `\label{thm:vd}`: `HasObsSupersetParents`,
  `HasAllActionsAncestral`, `maxAdmissiblePrefix`, `canonicalAdmissibleSeq`, `IsStageAdmissible`,
  `IsAdmissibleCovSeq`, `exists_isAdmissibleCovSeq_iff`, `isAdmissibleCovSeq_canonical_of_exists`.
- `\label{sec:min}`: `isAdmissibleCovSeq_of_subset_maxAdmissiblePrefix_sdiff`,
  `IsStagewiseMinimalAdmissibleCovSeq`, `exists_isStagewiseMinimalAdmissibleCovSeq`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph Function Relation

/-! ### 4. Constructing an Admissible Sequence -/
section AdmissibleSequence
variable {V : Type*}
/-- Interventional action-parent inclusion condition: `paE j ⊆ paO j` for every stage `j`. -/
def HasObsSupersetParents {N : ℕ} (paO paE : Fin N → Set V) : Prop := ∀ j : Fin N, paE j ⊆ paO j
lemma hasObsSupersetParents_def {N : ℕ} (paO paE : Fin N → Set V) :
    HasObsSupersetParents paO paE = ∀ j : Fin N, paE j ⊆ paO j := rfl
@[simp, grind =] theorem hasObsSupersetParents_iff {N : ℕ} {paO paE : Fin N → Set V} :
    HasObsSupersetParents paO paE ↔ ∀ j : Fin N, paE j ⊆ paO j := .rfl
/-- Domain subdigraph monotonicity across stages `i ≤ i'`. -/
theorem domainDigraph_manipulatedID_mono {N : ℕ} {D₀ : Digraph V} {actNode : Fin N → V}
    {paO paE : Fin N → Set V} (hpa : HasObsSupersetParents paO paE)
    (hpaO : ∀ j, paO j = D₀.inNeighborSet (actNode j)) {i i' : ℕ} (hii' : i ≤ i') :
    (domainDigraph (manipulatedID D₀ actNode paO paE i)) ≤
      (domainDigraph (manipulatedID D₀ actNode paO paE i')) := by
  intro u v huv; rw [domainDigraph_adj, manipulatedID_adj_some_some] at huv ⊢
  rcases huv with hnon | ⟨j, rfl, hcase⟩
  · exact .inl hnon
  · refine .inr ⟨j, rfl, ?_⟩
    have huO : u ∈ paO j := by
      rcases hcase with ⟨_, huO⟩ | ⟨_, huv⟩ | ⟨_, huE⟩
      exacts [huO, hpaO j ▸ mem_inNeighborSet_iff.mpr huv, hpa j huE]
    rcases lt_trichotomy (j.1 + 1) i' with hlt | heq | hgt
    · exact .inl ⟨hlt, huO⟩
    · exact .inr (.inl ⟨heq, mem_inNeighborSet_iff.mp (hpaO j ▸ huO)⟩)
    · rcases hcase with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, huE⟩
      exacts [by omega, by omega, .inr (.inr ⟨hgt, huE⟩)]
/-- Domain-vertex ancestral monotonicity across stages `i ≤ i'`. -/
theorem some_mem_ancestorSet_manipulatedID_mono {N : ℕ} {D₀ : Digraph V} {actNode : Fin N → V}
    {paO paE : Fin N → Set V} (hpa : HasObsSupersetParents paO paE)
    (hpaO : ∀ j, paO j = D₀.inNeighborSet (actNode j)) {i i' : ℕ} (hii' : i ≤ i')
    {S : Set (Option V)} {u : V}
    (hu : some u ∈ (manipulatedID D₀ actNode paO paE i).ancestorSet S) :
    some u ∈ (manipulatedID D₀ actNode paO paE i').ancestorSet S := by
  rw [mem_ancestorSet_iff] at hu ⊢; obtain ⟨w, hwS, huw⟩ := hu
  obtain ⟨v, rfl, huv⟩ := reflTransGen_some_of_founder
    (not_manipulatedID_adj_none D₀ actNode paO paE i) huw
  exact ⟨some v, hwS, reflTransGen_some_lift (ReflTransGen.mono
    (domainDigraph_manipulatedID_mono hpa hpaO hii') u v huv)⟩
/-- Action-to-response ancestrality condition: every action `actNode j` is an ancestor of
`yNode` in $\mathcal{D}_0 = \mathcal{D}_e$. -/
def HasAllActionsAncestral {N : ℕ} (D₀ : Digraph V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (yNode : V) : Prop := ∀ j : Fin N, Option.some (actNode j) ∈
    (manipulatedID D₀ actNode paO paE 0).ancestorSet {Option.some yNode}
lemma hasAllActionsAncestral_def {N : ℕ} (D₀ : Digraph V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (yNode : V) :
    HasAllActionsAncestral D₀ actNode paO paE yNode = (∀ j : Fin N, Option.some (actNode j) ∈
      (manipulatedID D₀ actNode paO paE 0).ancestorSet {Option.some yNode}) := rfl
@[simp, grind =] theorem hasAllActionsAncestral_iff {N : ℕ} {D₀ : Digraph V}
    {actNode : Fin N → V} {paO paE : Fin N → Set V} {yNode : V} :
    HasAllActionsAncestral D₀ actNode paO paE yNode ↔ ∀ j : Fin N, Option.some (actNode j) ∈
      (manipulatedID D₀ actNode paO paE 0).ancestorSet {Option.some yNode} := .rfl
/-- Every action node `some (actNode j)` is an ancestor of `some yNode` at every stage `i`. -/
theorem HasAllActionsAncestral.mem_ancestorSet_manipulatedID {N : ℕ} {D₀ : Digraph V}
    {actNode : Fin N → V} {paO paE : Fin N → Set V} {yNode : V}
    (hact : HasAllActionsAncestral D₀ actNode paO paE yNode) (hpa : HasObsSupersetParents paO paE)
    (hpaO : ∀ j, paO j = D₀.inNeighborSet (actNode j)) (i : ℕ) (j : Fin N) :
    Option.some (actNode j) ∈
      (manipulatedID D₀ actNode paO paE i).ancestorSet {Option.some yNode} :=
  some_mem_ancestorSet_manipulatedID_mono hpa hpaO (Nat.zero_le i) (hact j)
/-- Ancestral monotonicity for `{some yNode}` across `i < N`. -/
theorem ancestorSet_manipulatedID_singleton_mono {N : ℕ} {D₀ : Digraph V} {actNode : Fin N → V}
    {paO paE : Fin N → Set V} {yNode : V}
    (hpa : HasObsSupersetParents paO paE) (hact : HasAllActionsAncestral D₀ actNode paO paE yNode)
    (hpaO : ∀ j, paO j = D₀.inNeighborSet (actNode j)) {i : ℕ} (hi : i < N) :
    (manipulatedID D₀ actNode paO paE i).ancestorSet {Option.some yNode} ⊆
      (manipulatedID D₀ actNode paO paE (i + 1)).ancestorSet {Option.some yNode} := by
  rintro (_ | u) hu
  · obtain ⟨w, hw, hkw⟩ := mem_ancestorSet_iff.mp
      (hact.mem_ancestorSet_manipulatedID hpa hpaO (i + 1) ⟨i, hi⟩)
    have hnone_k : (manipulatedID D₀ actNode paO paE (i + 1)).Adj none (some (actNode ⟨i, hi⟩)) :=
      ⟨⟨i, hi⟩, rfl, rfl⟩
    exact mem_ancestorSet_iff.mpr ⟨w, hw, .head hnone_k hkw⟩
  · exact some_mem_ancestorSet_manipulatedID_mono hpa hpaO (Nat.le_succ i) hu
private lemma reflTransGen_last_action {N : ℕ} {D₀ : Digraph V} {actNode : Fin N → V}
    {paO paE : Fin N → Set V} {u v : V} (hu : u ∈ Set.range actNode)
    (hv : v ∉ Set.range actNode) (huv : ReflTransGen D₀.Adj u v) :
    ∃ m : Fin N, ReflTransGen D₀.Adj u (actNode m) ∧
      ReflTransGen (domainDigraph (manipulatedID D₀ actNode paO paE 0)).Adj (actNode m) v := by
  induction huv with
  | refl => exact (hv hu).elim
  | @tail a b hua hab ih =>
    by_cases ha : a ∈ Set.range actNode
    · obtain ⟨m, rfl⟩ := ha; exact ⟨m, hua, .single (.inl ⟨hv, hab⟩)⟩
    · obtain ⟨m, hum, hma⟩ := ih ha; exact ⟨m, hum, hma.tail (.inl ⟨hv, hab⟩)⟩
/-- **Invariance of non-action non-descendants under interventional surgery**: when `actNode` has
no backward reachability across `k` in `D₀` and `paE j ⊆ D₀.inNeighborSet (actNode j)`, a
non-action vertex `v ∉ Set.range actNode` is a non-descendant of `{actNode j | k ≤ j}` in `D₀` iff
it is so in `(domainDigraph (manipulatedID D₀ actNode paO paE 0))`. -/
theorem nonAction_nonDescendants_manipulatedID_zero_iff {N : ℕ} {D₀ : Digraph V}
    {actNode : Fin N → V} {paO paE : Fin N → Set V}
    (hpaE : ∀ j, paE j ⊆ D₀.inNeighborSet (actNode j)) {k : Fin N}
    (hnobwd : ∀ j m : Fin N, k ≤ j → m < k → ¬ ReflTransGen D₀.Adj (actNode j) (actNode m))
    {v : V} (hv : v ∉ Set.range actNode) : (∀ j : Fin N, k ≤ j →
        v ∈ (domainDigraph (manipulatedID D₀ actNode paO paE 0)).nonDescendants (actNode j)) ↔
      ∀ j : Fin N, k ≤ j → v ∈ D₀.nonDescendants (actNode j) := by
  have hle0 : (domainDigraph (manipulatedID D₀ actNode paO paE 0)) ≤ D₀ := by
    intro a b hab; rw [domainDigraph_adj, manipulatedID_adj_some_some] at hab
    rcases hab with ⟨_, hab⟩ | ⟨j, rfl, ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨_, haE⟩⟩
    exacts [hab, by omega, by omega, mem_inNeighborSet_iff.mp (hpaE j haE)]
  refine ⟨fun hDe j hkj hv_reach ↦ ?_, fun hD₀ j hkj hmv ↦
      mem_nonDescendants_iff.mp (hD₀ j hkj) (ReflTransGen.mono hle0 _ _ hmv)⟩
  obtain ⟨m, hjm, hmv⟩ := reflTransGen_last_action (paO := paO) (paE := paE) ⟨j, rfl⟩ hv hv_reach
  exact mem_nonDescendants_iff.mp (hDe m (le_of_not_gt fun hmk ↦ hnobwd j m hkj hmk hjm)) hmv
/-- Maximal stage-`k` admissible prefix $M_k = \mathcal{L} \cap \mathrm{nd}_e(A_k, \ldots, A_N)
\cap \mathrm{an}_k(Y)$. -/
def maxAdmissiblePrefix {N : ℕ} (D₀ : Digraph V) (obsSet : Set V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (yNode : V) (k : Fin N) : Set V := {v ∈ obsSet | (∀ j : Fin N, k ≤ j →
      v ∈ (domainDigraph (manipulatedID D₀ actNode paO paE 0)).nonDescendants (actNode j)) ∧
    Option.some v ∈ (manipulatedID D₀ actNode paO paE (k.1 + 1)).ancestorSet {Option.some yNode}}
lemma maxAdmissiblePrefix_def {N : ℕ} (D₀ : Digraph V) (obsSet : Set V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (yNode : V) (k : Fin N) :
    maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k = {v ∈ obsSet | (∀ j : Fin N, k ≤ j →
        v ∈ (domainDigraph (manipulatedID D₀ actNode paO paE 0)).nonDescendants (actNode j)) ∧
      Option.some v ∈
        (manipulatedID D₀ actNode paO paE (k.1 + 1)).ancestorSet {Option.some yNode}} := rfl
@[simp, grind =] theorem mem_maxAdmissiblePrefix_iff {N : ℕ} {D₀ : Digraph V} {obsSet : Set V}
    {actNode : Fin N → V} {paO paE : Fin N → Set V} {yNode : V} {k : Fin N} {v : V} :
    v ∈ maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k ↔ v ∈ obsSet ∧ (∀ j : Fin N, k ≤ j →
        v ∈ (domainDigraph (manipulatedID D₀ actNode paO paE 0)).nonDescendants (actNode j)) ∧
      Option.some v ∈
        (manipulatedID D₀ actNode paO paE (k.1 + 1)).ancestorSet {Option.some yNode} := .rfl
/-- Stagewise monotonicity of `maxAdmissiblePrefix`: $M_{k_1} \subseteq M_{k_2}$ for `k₁ ≤ k₂`. -/
theorem maxAdmissiblePrefix_mono {N : ℕ} {D₀ : Digraph V} {obsSet : Set V} {actNode : Fin N → V}
    {paO paE : Fin N → Set V} {yNode : V} (hpa : HasObsSupersetParents paO paE)
    (hpaO : ∀ j, paO j = D₀.inNeighborSet (actNode j)) {k₁ k₂ : Fin N} (hk : k₁ ≤ k₂) :
    maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k₁ ⊆
      maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k₂ := fun _ ⟨hvO, hvnd, hvan⟩ ↦
  ⟨hvO, fun j hkj ↦ hvnd j (hk.trans hkj),
    some_mem_ancestorSet_manipulatedID_mono hpa hpaO (Nat.succ_le_succ hk) hvan⟩
/-- Under `HasAllActionsAncestral`, `yNode ∉ maxAdmissiblePrefix ... k`. -/
theorem yNode_notMem_maxAdmissiblePrefix {N : ℕ} {D₀ : Digraph V} {obsSet : Set V}
    {actNode : Fin N → V} {paO paE : Fin N → Set V} {yNode : V}
    (hact : HasAllActionsAncestral D₀ actNode paO paE yNode) (k : Fin N) :
    yNode ∉ maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k := by
  rintro ⟨_, hvnd, _⟩; obtain ⟨w, hw, hkw⟩ := mem_ancestorSet_iff.mp (hact k)
  obtain ⟨v, heq, hkv⟩ := reflTransGen_some_of_founder
    (not_manipulatedID_adj_none D₀ actNode paO paE 0) hkw
  have hvy : v = yNode := Option.some.inj ((Set.mem_singleton_iff.mp hw).symm.trans heq).symm
  exact mem_nonDescendants_iff.mp (hvnd k le_rfl) (hvy ▸ hkv)
/-- Canonical candidate covariate sequence $L_k^* := M_k \setminus \bigcup_{j < k} M_j$. -/
def canonicalAdmissibleSeq {N : ℕ} (D₀ : Digraph V) (obsSet : Set V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (yNode : V) (k : Fin N) : Set V :=
  maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k \
    ⋃ (j : Fin N) (_ : j < k), maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode j
lemma canonicalAdmissibleSeq_def {N : ℕ} (D₀ : Digraph V) (obsSet : Set V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (yNode : V) (k : Fin N) :
    canonicalAdmissibleSeq D₀ obsSet actNode paO paE yNode k =
      maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k \
        ⋃ (j : Fin N) (_ : j < k), maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode j := rfl
@[simp, grind =] theorem mem_canonicalAdmissibleSeq_iff {N : ℕ} {D₀ : Digraph V} {obsSet : Set V}
    {actNode : Fin N → V} {paO paE : Fin N → Set V} {yNode : V} {k : Fin N} {v : V} :
    v ∈ canonicalAdmissibleSeq D₀ obsSet actNode paO paE yNode k ↔
      v ∈ maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k ∧
        ∀ j : Fin N, j < k → v ∉ maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode j := by
  simp only [canonicalAdmissibleSeq_def, Set.mem_sdiff, Set.mem_iUnion, not_exists]
/-- At `k.1 = 0`, `canonicalAdmissibleSeq` equals `maxAdmissiblePrefix`. -/
theorem canonicalAdmissibleSeq_of_val_eq_zero {N : ℕ} (D₀ : Digraph V) (obsSet : Set V)
    (actNode : Fin N → V) (paO paE : Fin N → Set V) (yNode : V) {k : Fin N} (hk : k.1 = 0) :
    canonicalAdmissibleSeq D₀ obsSet actNode paO paE yNode k =
      maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k := by
  ext v; simp only [mem_canonicalAdmissibleSeq_iff, and_iff_left_iff_imp]
  intro _ j hjk; exact absurd (lt_of_lt_of_eq (Fin.lt_def.mp hjk) hk) (Nat.not_lt_zero _)
/-- At `k.1 = k'.1 + 1`, $L_k^* = M_k \setminus M_{k'}$. -/
theorem canonicalAdmissibleSeq_of_val_eq_succ {N : ℕ} {D₀ : Digraph V} (obsSet : Set V)
    {actNode : Fin N → V} {paO paE : Fin N → Set V} (yNode : V)
    (hpa : HasObsSupersetParents paO paE)
    (hpaO : ∀ j, paO j = D₀.inNeighborSet (actNode j)) {k' k : Fin N} (hk : k.1 = k'.1 + 1) :
    canonicalAdmissibleSeq D₀ obsSet actNode paO paE yNode k =
      maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k \
        maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k' := by
  ext v; simp only [mem_canonicalAdmissibleSeq_iff, Set.mem_sdiff]
  refine ⟨fun ⟨hv, hall⟩ ↦ ⟨hv, hall k' (Fin.lt_def.mpr (by omega))⟩,
    fun ⟨hv, hvk'⟩ ↦ ⟨hv, fun j hjk hvj ↦ hvk' (maxAdmissiblePrefix_mono hpa hpaO
      (Fin.le_def.mpr (by have := Fin.lt_def.mp hjk; omega)) hvj)⟩⟩
/-- The sets `canonicalAdmissibleSeq ... k` are pairwise disjoint across `k : Fin N`. -/
theorem pairwise_disjoint_canonicalAdmissibleSeq {N : ℕ} (D₀ : Digraph V) (obsSet : Set V)
    (actNode : Fin N → V) (paO paE : Fin N → Set V) (yNode : V) :
    Pairwise (Disjoint on canonicalAdmissibleSeq D₀ obsSet actNode paO paE yNode) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro v hvi hvj
  rw [mem_canonicalAdmissibleSeq_iff] at hvi hvj
  exact (lt_or_gt_of_ne hij).elim (fun h ↦ hvj.2 i h hvi.1) (fun h ↦ hvi.2 j h hvj.1)
/-- Cumulative union $\bigcup_{j \le k} L_j^* = M_k$. -/
theorem biUnion_le_canonicalAdmissibleSeq_eq {N : ℕ} {D₀ : Digraph V} (obsSet : Set V)
    {actNode : Fin N → V} {paO paE : Fin N → Set V} (yNode : V)
    (hpa : HasObsSupersetParents paO paE)
    (hpaO : ∀ j, paO j = D₀.inNeighborSet (actNode j)) (k : Fin N) :
    (⋃ (j : Fin N) (_ : j ≤ k), canonicalAdmissibleSeq D₀ obsSet actNode paO paE yNode j) =
      maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k := by
  classical
  ext v; simp only [Set.mem_iUnion, mem_canonicalAdmissibleSeq_iff]; constructor
  · rintro ⟨j, hjk, hvj, _⟩; exact maxAdmissiblePrefix_mono hpa hpaO hjk hvj
  · intro hvk
    have hex : ∃ n : ℕ, ∃ (hn : n < N), n ≤ k.1 ∧
        v ∈ maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode ⟨n, hn⟩ := ⟨k.1, k.2, le_rfl, hvk⟩
    obtain ⟨hn₀, hn₀k, hvn₀⟩ := Nat.find_spec hex
    exact ⟨⟨Nat.find hex, hn₀⟩, Fin.le_def.mpr hn₀k, hvn₀, fun j hjn₀ hvj ↦
      Nat.find_min hex (Fin.lt_def.mp hjn₀) ⟨j.2, (Fin.lt_def.mp hjn₀).le.trans hn₀k, hvj⟩⟩
/-- Stage-`k` admissibility: $M_k \cup \overline{A}_k$ morally separates `{some yNode}` from
`{none}` in `manipulatedID D₀ actNode paO paE (k.1 + 1)`. -/
def IsStageAdmissible {N : ℕ} (D₀ : Digraph V) (obsSet : Set V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (yNode : V) (k : Fin N) : Prop :=
  (manipulatedID D₀ actNode paO paE (k.1 + 1)).IsMoralSeparated (Option.some '' {yNode}) {none}
    (Option.some '' (maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k ∪
      {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v}))
lemma isStageAdmissible_def {N : ℕ} (D₀ : Digraph V) (obsSet : Set V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (yNode : V) (k : Fin N) :
    IsStageAdmissible D₀ obsSet actNode paO paE yNode k =
      (manipulatedID D₀ actNode paO paE (k.1 + 1)).IsMoralSeparated (Option.some '' {yNode}) {none}
        (Option.some '' (maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k ∪
          {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v})) := rfl
@[simp, grind =] theorem isStageAdmissible_iff {N : ℕ} {D₀ : Digraph V} {obsSet : Set V}
    {actNode : Fin N → V} {paO paE : Fin N → Set V} {yNode : V} {k : Fin N} :
    IsStageAdmissible D₀ obsSet actNode paO paE yNode k ↔
      (manipulatedID D₀ actNode paO paE (k.1 + 1)).IsMoralSeparated (Option.some '' {yNode}) {none}
        (Option.some '' (maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k ∪
          {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v})) := .rfl
/-- An admissible covariate sequence `L : Fin N → Set V` relative to
`(D₀, obsSet, actNode, paO, paE, yNode)`. -/
def IsAdmissibleCovSeq {N : ℕ} (D₀ : Digraph V) (obsSet : Set V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (yNode : V) (L : Fin N → Set V) : Prop :=
  (∀ k : Fin N, L k ⊆ obsSet) ∧ Pairwise (Disjoint on L) ∧
    (∀ k j : Fin N, k ≤ j → ∀ v ∈ (⋃ (m : Fin N) (_ : m ≤ k), L m),
      v ∈ (domainDigraph (manipulatedID D₀ actNode paO paE 0)).nonDescendants (actNode j)) ∧
    ∀ k : Fin N, (manipulatedID D₀ actNode paO paE (k.1 + 1)).IsMoralSeparated
      (Option.some '' {yNode}) {none} (Option.some '' ((⋃ (m : Fin N) (_ : m ≤ k), L m) ∪
        {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v}))
lemma isAdmissibleCovSeq_def {N : ℕ} (D₀ : Digraph V) (obsSet : Set V) (actNode : Fin N → V)
    (paO paE : Fin N → Set V) (yNode : V) (L : Fin N → Set V) :
    IsAdmissibleCovSeq D₀ obsSet actNode paO paE yNode L =
      ((∀ k : Fin N, L k ⊆ obsSet) ∧ Pairwise (Disjoint on L) ∧
        (∀ k j : Fin N, k ≤ j → ∀ v ∈ (⋃ (m : Fin N) (_ : m ≤ k), L m),
          v ∈ (domainDigraph (manipulatedID D₀ actNode paO paE 0)).nonDescendants (actNode j)) ∧
        ∀ k : Fin N, (manipulatedID D₀ actNode paO paE (k.1 + 1)).IsMoralSeparated
          (Option.some '' {yNode}) {none} (Option.some '' ((⋃ (m : Fin N) (_ : m ≤ k), L m) ∪
            {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v}))) := rfl
@[simp, grind =] theorem isAdmissibleCovSeq_iff {N : ℕ} {D₀ : Digraph V} {obsSet : Set V}
    {actNode : Fin N → V} {paO paE : Fin N → Set V} {yNode : V} {L : Fin N → Set V} :
    IsAdmissibleCovSeq D₀ obsSet actNode paO paE yNode L ↔
      (∀ k : Fin N, L k ⊆ obsSet) ∧ Pairwise (Disjoint on L) ∧
        (∀ k j : Fin N, k ≤ j → ∀ v ∈ (⋃ (m : Fin N) (_ : m ≤ k), L m),
          v ∈ (domainDigraph (manipulatedID D₀ actNode paO paE 0)).nonDescendants (actNode j)) ∧
        ∀ k : Fin N, (manipulatedID D₀ actNode paO paE (k.1 + 1)).IsMoralSeparated
          (Option.some '' {yNode}) {none} (Option.some '' ((⋃ (m : Fin N) (_ : m ≤ k), L m) ∪
            {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v})) := .rfl
/-- If every stage `k` satisfies `IsStageAdmissible`, `canonicalAdmissibleSeq` is admissible. -/
theorem isAdmissibleCovSeq_canonicalAdmissibleSeq {N : ℕ} {D₀ : Digraph V} {obsSet : Set V}
    {actNode : Fin N → V} {paO paE : Fin N → Set V} {yNode : V}
    (hpa : HasObsSupersetParents paO paE) (hpaO : ∀ j, paO j = D₀.inNeighborSet (actNode j))
    (hstage : ∀ k : Fin N, IsStageAdmissible D₀ obsSet actNode paO paE yNode k) :
    IsAdmissibleCovSeq D₀ obsSet actNode paO paE yNode
      (canonicalAdmissibleSeq D₀ obsSet actNode paO paE yNode) := by
  refine ⟨fun k v hv ↦ (mem_canonicalAdmissibleSeq_iff.mp hv).1.1,
    pairwise_disjoint_canonicalAdmissibleSeq D₀ obsSet actNode paO paE yNode, fun k j hkj v hv ↦ ?_,
    fun k ↦ ?_⟩
  · rw [biUnion_le_canonicalAdmissibleSeq_eq obsSet yNode hpa hpaO k] at hv; exact hv.2.1 j hkj
  · rw [biUnion_le_canonicalAdmissibleSeq_eq obsSet yNode hpa hpaO k]; exact hstage k
/-- **Necessity of stage admissibility**: any admissible sequence `L` implies `IsStageAdmissible`
at every stage `k : Fin N`. -/
theorem IsAdmissibleCovSeq.isStageAdmissible {N : ℕ} {D₀ : Digraph V} {obsSet : Set V}
    {actNode : Fin N → V} {paO paE : Fin N → Set V} {yNode : V} {L : Fin N → Set V}
    (hL : IsAdmissibleCovSeq D₀ obsSet actNode paO paE yNode L)
    (hpa : HasObsSupersetParents paO paE) (hact : HasAllActionsAncestral D₀ actNode paO paE yNode)
    (hpaO : ∀ j, paO j = D₀.inNeighborSet (actNode j)) (k : Fin N) :
    IsStageAdmissible D₀ obsSet actNode paO paE yNode k := by
  let Dk := manipulatedID D₀ actNode paO paE (k.1 + 1)
  let Lbar : Set V := ⋃ (m : Fin N) (_ : m ≤ k), L m
  let Abar : Set V := {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v}
  let A : Set (Option V) := Dk.ancestorSet ({none} ∪ Option.some '' {yNode})
  have hsep_bb := isMoralSeparated_inter_isAncestralSet (hL.2.2.2 k)
    (Dk.isAncestralSet_ancestorSet _)
    (Dk.subset_ancestorSet _)
  have hsome_mem_A : ∀ v : V, some v ∈ A ↔ some v ∈ Dk.ancestorSet {Option.some yNode} := by
    intro v; dsimp only [A]; rw [Dk.ancestorSet_union, Set.image_singleton, Set.mem_union]
    refine ⟨fun h ↦ h.resolve_left fun hnone ↦ ?_, .inr⟩
    obtain ⟨w, hw, hvw⟩ := mem_ancestorSet_iff.mp hnone
    obtain ⟨u, heq, _⟩ := reflTransGen_some_of_founder
      (not_manipulatedID_adj_none D₀ actNode paO paE (k.1 + 1)) hvw
    exact Option.some_ne_none u ((Set.mem_singleton_iff.mp hw).symm.trans heq).symm
  have hZ_sub : Option.some '' (Lbar ∪ Abar) ∩ A ⊆
      Option.some '' (maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k ∪ Abar) := by
    rintro _ ⟨⟨v, hvLA, rfl⟩, hvA⟩; rcases hvLA with hvL | hvAbar
    · obtain ⟨m, _, hvm⟩ := Set.mem_iUnion₂.mp hvL
      exact ⟨v, .inl ⟨hL.1 m hvm, fun j hkj ↦ hL.2.2.1 k j hkj v hvL, (hsome_mem_A v).mp hvA⟩, rfl⟩
    · exact ⟨v, .inr hvAbar, rfl⟩
  have hZ'_an : Option.some '' (maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k ∪ Abar) ⊆
      Dk.ancestorSet ({none} ∪ Option.some '' {yNode} ∪ (Option.some '' (Lbar ∪ Abar) ∩ A)) := by
    rintro _ ⟨v, hvMA, rfl⟩
    have hv_y : some v ∈ Dk.ancestorSet {Option.some yNode} := hvMA.elim (fun h ↦ h.2.2)
      fun ⟨j, _, hj_eq⟩ ↦ hj_eq ▸ hact.mem_ancestorSet_manipulatedID hpa hpaO (k.1 + 1) j
    exact Dk.ancestorSet_mono (Set.Subset.trans Set.subset_union_right Set.subset_union_left)
      (by simpa only [Set.image_singleton] using hv_y)
  exact isMoralSeparated_of_subset_ancestorSet hsep_bb hZ_sub hZ'_an
/-- **Dawid–Didelez Admissible Sequence Theorem**: under `HasObsSupersetParents`,
`HasAllActionsAncestral`, and `paO j = D₀.inNeighborSet (actNode j)`, an admissible sequence
exists iff every stage `k : Fin N` satisfies `IsStageAdmissible`, in which case
`canonicalAdmissibleSeq` is admissible. -/
theorem exists_isAdmissibleCovSeq_iff {N : ℕ} {D₀ : Digraph V} {obsSet : Set V}
    {actNode : Fin N → V} {paO paE : Fin N → Set V} {yNode : V}
    (hpa : HasObsSupersetParents paO paE) (hact : HasAllActionsAncestral D₀ actNode paO paE yNode)
    (hpaO : ∀ j, paO j = D₀.inNeighborSet (actNode j)) :
    (∃ L : Fin N → Set V, IsAdmissibleCovSeq D₀ obsSet actNode paO paE yNode L) ↔
      ∀ k : Fin N, IsStageAdmissible D₀ obsSet actNode paO paE yNode k :=
  ⟨fun ⟨_, hL⟩ k ↦ hL.isStageAdmissible hpa hact hpaO k,
    fun hstage ↦ ⟨canonicalAdmissibleSeq D₀ obsSet actNode paO paE yNode,
      isAdmissibleCovSeq_canonicalAdmissibleSeq hpa hpaO hstage⟩⟩
/-- If any admissible sequence exists, then `canonicalAdmissibleSeq` is admissible. -/
theorem isAdmissibleCovSeq_canonical_of_exists {N : ℕ} {D₀ : Digraph V} {obsSet : Set V}
    {actNode : Fin N → V} {paO paE : Fin N → Set V} {yNode : V}
    (hpa : HasObsSupersetParents paO paE) (hact : HasAllActionsAncestral D₀ actNode paO paE yNode)
    (hpaO : ∀ j, paO j = D₀.inNeighborSet (actNode j))
    (hex : ∃ L : Fin N → Set V, IsAdmissibleCovSeq D₀ obsSet actNode paO paE yNode L) :
    IsAdmissibleCovSeq D₀ obsSet actNode paO paE yNode
      (canonicalAdmissibleSeq D₀ obsSet actNode paO paE yNode) :=
  isAdmissibleCovSeq_canonicalAdmissibleSeq hpa hpaO
    ((exists_isAdmissibleCovSeq_iff hpa hact hpaO).mp hex)
/-- **Sequential subset refinement**: any stagewise choice `L k ⊆ M_k \ (⋃ j < k, L j)` passing the
stage-`k` separation check yields an admissible sequence with cumulative prefixes in $M_k$. -/
theorem isAdmissibleCovSeq_of_subset_maxAdmissiblePrefix_sdiff {N : ℕ} {D₀ : Digraph V}
    {obsSet : Set V} {actNode : Fin N → V} {paO paE : Fin N → Set V} {yNode : V}
    (hpa : HasObsSupersetParents paO paE) (hpaO : ∀ j, paO j = D₀.inNeighborSet (actNode j))
    {L : Fin N → Set V} (hsub : ∀ k : Fin N, L k ⊆
      maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k \ ⋃ (j : Fin N) (_ : j < k), L j)
    (hsep : ∀ k : Fin N, (manipulatedID D₀ actNode paO paE (k.1 + 1)).IsMoralSeparated
      (Option.some '' {yNode}) {none} (Option.some '' ((⋃ (m : Fin N) (_ : m ≤ k), L m) ∪
        {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v}))) :
    IsAdmissibleCovSeq D₀ obsSet actNode paO paE yNode L ∧
      ∀ k : Fin N, (⋃ (m : Fin N) (_ : m ≤ k), L m) ⊆
        maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k := by
  have hpref : ∀ k : Fin N, (⋃ (m : Fin N) (_ : m ≤ k), L m) ⊆
      maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k := by
    intro k v hv; obtain ⟨m, hmk, hvm⟩ := Set.mem_iUnion₂.mp hv
    exact maxAdmissiblePrefix_mono hpa hpaO hmk (hsub m hvm).1
  refine ⟨⟨fun k v hv ↦ (hsub k hv).1.1, fun i j hij ↦ ?_,
    fun k j hkj v hv ↦ (hpref k hv).2.1 j hkj, hsep⟩, hpref⟩
  rw [Function.onFun, Set.disjoint_left]; intro v hvi hvj
  exact (lt_or_gt_of_ne hij).elim (fun h ↦ (hsub j hvj).2 (Set.mem_iUnion₂.mpr ⟨i, h, hvi⟩))
    fun h ↦ (hsub i hvi).2 (Set.mem_iUnion₂.mpr ⟨j, h, hvj⟩)
/-- A stagewise inclusion-minimal admissible covariate sequence `L`. -/
def IsStagewiseMinimalAdmissibleCovSeq {N : ℕ} (D₀ : Digraph V) (obsSet : Set V)
    (actNode : Fin N → V) (paO paE : Fin N → Set V) (yNode : V) (L : Fin N → Set V) : Prop :=
  IsAdmissibleCovSeq D₀ obsSet actNode paO paE yNode L ∧
    (∀ k : Fin N, (⋃ (m : Fin N) (_ : m ≤ k), L m) ⊆
      maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k) ∧ ∀ (k : Fin N) (S : Set V), S ⊂ L k →
      ¬ (manipulatedID D₀ actNode paO paE (k.1 + 1)).IsMoralSeparated
        (Option.some '' {yNode}) {none} (Option.some '' (((⋃ (m : Fin N) (_ : m < k), L m) ∪ S) ∪
          {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v}))
lemma isStagewiseMinimalAdmissibleCovSeq_def {N : ℕ} (D₀ : Digraph V) (obsSet : Set V)
    (actNode : Fin N → V) (paO paE : Fin N → Set V) (yNode : V) (L : Fin N → Set V) :
    IsStagewiseMinimalAdmissibleCovSeq D₀ obsSet actNode paO paE yNode L =
      (IsAdmissibleCovSeq D₀ obsSet actNode paO paE yNode L ∧
        (∀ k : Fin N, (⋃ (m : Fin N) (_ : m ≤ k), L m) ⊆
          maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k) ∧
        ∀ (k : Fin N) (S : Set V), S ⊂ L k →
          ¬ (manipulatedID D₀ actNode paO paE (k.1 + 1)).IsMoralSeparated
            (Option.some '' {yNode}) {none}
            (Option.some '' (((⋃ (m : Fin N) (_ : m < k), L m) ∪ S) ∪
              {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v}))) := rfl
@[simp, grind =] theorem isStagewiseMinimalAdmissibleCovSeq_iff {N : ℕ} {D₀ : Digraph V}
    {obsSet : Set V} {actNode : Fin N → V} {paO paE : Fin N → Set V} {yNode : V}
    {L : Fin N → Set V} : IsStagewiseMinimalAdmissibleCovSeq D₀ obsSet actNode paO paE yNode L ↔
      IsAdmissibleCovSeq D₀ obsSet actNode paO paE yNode L ∧
        (∀ k : Fin N, (⋃ (m : Fin N) (_ : m ≤ k), L m) ⊆
          maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k) ∧
        ∀ (k : Fin N) (S : Set V), S ⊂ L k →
          ¬ (manipulatedID D₀ actNode paO paE (k.1 + 1)).IsMoralSeparated
            (Option.some '' {yNode}) {none}
            (Option.some '' (((⋃ (m : Fin N) (_ : m < k), L m) ∪ S) ∪
              {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v})) := .rfl
/-- **Existence of a stagewise inclusion-minimal admissible sequence on finite domains**. -/
theorem exists_isStagewiseMinimalAdmissibleCovSeq [Finite V] {N : ℕ} {D₀ : Digraph V}
    {obsSet : Set V} {actNode : Fin N → V} {paO paE : Fin N → Set V} {yNode : V}
    (hpa : HasObsSupersetParents paO paE) (hact : HasAllActionsAncestral D₀ actNode paO paE yNode)
    (hpaO : ∀ j, paO j = D₀.inNeighborSet (actNode j))
    (hex : ∃ L : Fin N → Set V, IsAdmissibleCovSeq D₀ obsSet actNode paO paE yNode L) :
    ∃ L : Fin N → Set V, IsStagewiseMinimalAdmissibleCovSeq D₀ obsSet actNode paO paE yNode L := by
  classical
  have hstage := (exists_isAdmissibleCovSeq_iff hpa hact hpaO).mp hex
  have hwf : WellFounded ((· < ·) : Set V → Set V → Prop) := wellFounded_lt
  suffices ∀ n : ℕ, n ≤ N → ∃ L : Fin N → Set V,
      (∀ k : Fin N, k.1 < n → L k ⊆ maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k \
          (⋃ (m : Fin N) (_ : m < k), L m) ∧
        (manipulatedID D₀ actNode paO paE (k.1 + 1)).IsMoralSeparated
          (Option.some '' {yNode}) {none}
          (Option.some '' (((⋃ (m : Fin N) (_ : m < k), L m) ∪ L k) ∪
            {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v})) ∧ ∀ S : Set V, S ⊂ L k →
          ¬ (manipulatedID D₀ actNode paO paE (k.1 + 1)).IsMoralSeparated
            (Option.some '' {yNode}) {none}
            (Option.some '' (((⋃ (m : Fin N) (_ : m < k), L m) ∪ S) ∪
              {v | ∃ j : Fin N, j ≤ k ∧ actNode j = v}))) by
    obtain ⟨L, hL⟩ := this N le_rfl
    have hsplit : ∀ k : Fin N, (⋃ (m : Fin N) (_ : m ≤ k), L m) =
        (⋃ (m : Fin N) (_ : m < k), L m) ∪ L k := by
      intro k; ext v; simp only [Set.mem_iUnion, Set.mem_union]
      exact ⟨fun ⟨m, hmk, hv⟩ ↦ (lt_or_eq_of_le hmk).elim (fun h ↦ .inl ⟨m, h, hv⟩)
        (fun h ↦ .inr (h ▸ hv)),
        fun h ↦ h.elim (fun ⟨m, hmk, hv⟩ ↦ ⟨m, hmk.le, hv⟩) (fun hv ↦ ⟨k, le_rfl, hv⟩)⟩
    obtain ⟨hadm, hpref⟩ := isAdmissibleCovSeq_of_subset_maxAdmissiblePrefix_sdiff hpa hpaO
      (fun k ↦ (hL k k.2).1) (fun k ↦ by rw [hsplit k]; exact (hL k k.2).2.1)
    exact ⟨L, hadm, hpref, fun k S hS ↦ (hL k k.2).2.2 S hS⟩
  intro n; induction n with
  | zero => exact fun _ ↦ ⟨fun _ ↦ ∅, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  | succ n ih =>
    intro hnN; obtain ⟨L₀, hL₀⟩ := ih (Nat.le_of_succ_le hnN)
    let k₀ : Fin N := ⟨n, hnN⟩
    let prev : Set V := ⋃ (m : Fin N) (_ : m < k₀), L₀ m
    let Mk₀ := maxAdmissiblePrefix D₀ obsSet actNode paO paE yNode k₀
    have hprev_sub : prev ⊆ Mk₀ := fun v hv ↦ by
      obtain ⟨m, hmk₀, hvm⟩ := Set.mem_iUnion₂.mp hv
      exact maxAdmissiblePrefix_mono hpa hpaO hmk₀.le ((hL₀ m (Fin.lt_def.mp hmk₀)).1 hvm).1
    let cand : Set (Set V) := {S : Set V | S ⊆ Mk₀ \ prev ∧
      (manipulatedID D₀ actNode paO paE (k₀.1 + 1)).IsMoralSeparated (Option.some '' {yNode}) {none}
        (Option.some '' ((prev ∪ S) ∪ {v | ∃ j : Fin N, j ≤ k₀ ∧ actNode j = v}))}
    have hcand_ne : cand.Nonempty := ⟨Mk₀ \ prev, Set.Subset.rfl, by
      rw [Set.union_sdiff_cancel hprev_sub]; exact hstage k₀⟩
    obtain ⟨S_min, hS_mem, hS_min⟩ := hwf.has_min cand hcand_ne
    let L₁ : Fin N → Set V := fun j ↦ if j = k₀ then S_min else L₀ j
    have hprev_eq : ∀ {j : Fin N}, j ≤ k₀ →
        (⋃ (m : Fin N) (_ : m < j), L₁ m) = ⋃ (m : Fin N) (_ : m < j), L₀ m := fun hjk₀ ↦
      Set.iUnion₂_congr fun m hmj ↦ by simp [L₁, (lt_of_lt_of_le hmj hjk₀).ne]
    refine ⟨L₁, fun k hkn1 ↦ ?_⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hkn1) with hkn | hkeq
    · have hk_lt : k < k₀ := Fin.lt_def.mpr hkn
      have hLk : L₁ k = L₀ k := by simp [L₁, hk_lt.ne]
      rw [hLk, hprev_eq hk_lt.le]; exact hL₀ k hkn
    · obtain rfl : k = k₀ := Fin.ext hkeq
      have hLk₀ : L₁ k₀ = S_min := by simp [L₁]
      rw [hLk₀, hprev_eq le_rfl]
      exact ⟨hS_mem.1, hS_mem.2, fun S hS hsepS ↦ hS_min S ⟨hS.1.trans hS_mem.1, hsepS⟩ hS⟩
end AdmissibleSequence

end Papers.arxiv_1010_3425
