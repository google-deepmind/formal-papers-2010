module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunxuan Ye, Prakash Narayan, "Secret Key
   and Private Key Constructions for Simple Multiterminal Source Models", arXiv:1008.2122 (v1),
   https://arxiv.org/abs/1008.2122. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1008_2122.Defs
public import PaperLib.InformationTheory.Coding.CosetLeaderMonotonicity
public import PaperLib.Probability.GraphicalModel.MarkovRandomField
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.InformationTheory.Coding.RandomLinearBSC
import PaperLib.InformationTheory.Entropy.MarkovChain

/-!
# Model 3: Tree-Structured Binary Markov Source Models, Proposition 2, and Theorem 3

Model 3, Proposition 2, and Theorem 3 of Ye and Narayan (2010): tree-structured binary symmetric
Markov chains, exact edge-product PMF factorization, root-difference independence, successive ML
path estimation along tree paths, standard-array keys with zero leakage, and strong SK rate
achieving $1 - h(p_{\max})$.

## Main declarations

- `treeBranch`, `IsTreeMarkovChain`, `IsModelThreeSource`, `edgeBSCWeight`,
  `modelThree_pmf_eq_prod`, `exists_modelThreeSource`, `indepFun_root_diffTuple`: tree Markov
  chains, edge-product PMF, non-vacuity for every tree on $d \ge 2$ vertices, and root-diff ind.
- `maxEdgeProb`, `bitMutualInfoRV_modelThree_edge`, `bitMutualInfoRV_modelThree_maxEdge`,
  `syndromeCosetLeader`, `walkEstimate`, `pathEstimate`,
  `prop2_successive_ml_error_lt`, `prop2_all_terminals_agree_gt`: single-letter capacity,
  successive ML estimation, and Proposition 2.
- `treeCodewordEnum`, `treeArrayEquiv`, `treeArrayCol`, `modelThreeKey`, `theorem_3`,
  `isStronglyAchievableSKRate_modelThree_zero`,
  `stronglyAchievableSKRate_witness_modelThree`,
  `isStronglyAchievableSKRate_modelThree`: Theorem 3 and strong SK achievability.

## Source correspondence (`paper-final.tex`, `arXiv:1008.2122v1`)
Model 3 & capacity (`704-744`), eqs. `(20)`–`(21)`, displays (`762-767`), App. B (`1639-1660`),
Thm 3 (`795-827, 1088-1120`).
-/

public section
noncomputable section
namespace Papers.arxiv_1008_2122

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset Function Matrix MeasureTheory ProbabilityTheory Set SimpleGraph
open TauCeti InformationTheory

/-! ### 1. Tree Branches, Tree Markov Chains, and Model 3 Sources -/
section TreeMarkovDefs
/-- The branch $B(i \leftarrow j)$ of vertices connected to `j` in `T` by a path via `i`. -/
def treeBranch {V : Type*} (T : SimpleGraph V) (i j : V) : Set V :=
  {l : V | ∃ p : T.Walk j l, p.IsPath ∧ i ∈ p.support}
/-- Definitional unfolding of `treeBranch`. -/
lemma treeBranch_def {V : Type*} (T : SimpleGraph V) (i j : V) :
    treeBranch T i j = {l : V | ∃ p : T.Walk j l, p.IsPath ∧ i ∈ p.support} := by rw [treeBranch]
/-- Membership characterization of `treeBranch`. -/
@[simp] theorem mem_treeBranch_iff {V : Type*} {T : SimpleGraph V} {i j l : V} :
    l ∈ treeBranch T i j ↔ ∃ p : T.Walk j l, p.IsPath ∧ i ∈ p.support := by
  rw [treeBranch_def]; rfl
/-- `X` is a *Markov chain on `T`* if for each edge `(i, j)`, `X_j` is conditionally independent
of `{X_l | l ∈ B(i ← j) \ {i}}` given `X_i`. -/
def IsTreeMarkovChain {V : Type*} (T : SimpleGraph V) (P : PMF (V → ZMod 2)) : Prop :=
  ∀ ⦃i j : V⦄, T.Adj i j → SubsigmaCondIndep
    (MeasurableSpace.comap (fun x : V → ZMod 2 ↦ x i) inferInstance)
    (MeasurableSpace.comap (fun x : V → ZMod 2 ↦ x j) inferInstance)
    (MeasurableSpace.comap (fun (x : V → ZMod 2)
      (l : {l : V // l ∈ treeBranch T i j ∧ l ≠ i}) ↦ x l.1) inferInstance) P.toMeasure
/-- Characterization of `IsTreeMarkovChain`. -/
@[simp] theorem isTreeMarkovChain_iff {V : Type*} {T : SimpleGraph V} {P : PMF (V → ZMod 2)} :
    IsTreeMarkovChain T P ↔ ∀ ⦃i j : V⦄, T.Adj i j → SubsigmaCondIndep
      (MeasurableSpace.comap (fun x : V → ZMod 2 ↦ x i) inferInstance)
      (MeasurableSpace.comap (fun x : V → ZMod 2 ↦ x j) inferInstance)
      (MeasurableSpace.comap (fun (x : V → ZMod 2)
        (l : {l : V // l ∈ treeBranch T i j ∧ l ≠ i}) ↦ x l.1) inferInstance) P.toMeasure := by
  rw [IsTreeMarkovChain]
/-- **Model 3 source specification**: tree `T`, tree Markov chain `P` on `T`, and symmetric
BSC-pair edge marginals `(X_i, X_j)` with crossover probability `pEdge i j ∈ (0, 1/2)`. -/
def IsModelThreeSource {d : ℕ} (T : SimpleGraph (Fin d))
    (pEdge : Fin d → Fin d → ℝ) (P : PMF (Fin d → ZMod 2)) : Prop :=
  T.IsTree ∧ IsTreeMarkovChain T P ∧ ∀ ⦃i j : Fin d⦄, T.Adj i j →
    0 < pEdge i j ∧ pEdge i j < 1 / 2 ∧ pEdge i j = pEdge j i ∧
      ∀ a b : ZMod 2, P.map (fun x ↦ (x i, x j)) (a, b) =
        ENNReal.ofReal (if a = b then (1 - pEdge i j) / 2 else pEdge i j / 2)
/-- Characterization of `IsModelThreeSource`. -/
@[simp] theorem isModelThreeSource_iff {d : ℕ} {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P : PMF (Fin d → ZMod 2)} :
    IsModelThreeSource T pEdge P ↔ T.IsTree ∧ IsTreeMarkovChain T P ∧
      ∀ ⦃i j : Fin d⦄, T.Adj i j →
        0 < pEdge i j ∧ pEdge i j < 1 / 2 ∧ pEdge i j = pEdge j i ∧
          ∀ a b : ZMod 2, P.map (fun x ↦ (x i, x j)) (a, b) =
            ENNReal.ofReal (if a = b then (1 - pEdge i j) / 2 else pEdge i j / 2) := by
  rw [IsModelThreeSource]
/-- Any `IsModelThreeSource T pEdge P` guarantees that `T` is a tree. -/
theorem isTree_of_modelThreeSource {d : ℕ} {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P) : T.IsTree := (isModelThreeSource_iff.mp hM).1
/-- Symmetrized BSC transition weight on an undirected edge `e : Sym2 V` evaluated at `x`. -/
def edgeBSCWeight {V : Type*} (pEdge : V → V → ℝ) (x : V → ZMod 2) (e : Sym2 V) : ℝ≥0∞ :=
  ENNReal.ofReal (Sym2.lift ⟨fun u v ↦ if x u = x v then 1 - (pEdge u v + pEdge v u) / 2
    else (pEdge u v + pEdge v u) / 2, fun _ _ ↦ by simp [eq_comm, add_comm]⟩ e)
/-- Definitional unfolding of `edgeBSCWeight`. -/
lemma edgeBSCWeight_def {V : Type*} (pEdge : V → V → ℝ) (x : V → ZMod 2) (e : Sym2 V) :
    edgeBSCWeight pEdge x e = ENNReal.ofReal (Sym2.lift ⟨fun u v ↦
      if x u = x v then 1 - (pEdge u v + pEdge v u) / 2 else (pEdge u v + pEdge v u) / 2,
      fun _ _ ↦ by simp [eq_comm, add_comm]⟩ e) := by rw [edgeBSCWeight]
/-- Evaluation of `edgeBSCWeight` on an explicit edge `s(u, v)`. -/
@[simp] theorem edgeBSCWeight_mk {V : Type*} (pEdge : V → V → ℝ) (x : V → ZMod 2) (u v : V) :
    edgeBSCWeight pEdge x s(u, v) = ENNReal.ofReal (if x u = x v then
      1 - (pEdge u v + pEdge v u) / 2 else (pEdge u v + pEdge v u) / 2) := by
  rw [edgeBSCWeight_def, Sym2.lift_mk]
/-- Simplified evaluation of `edgeBSCWeight` on `s(u, v)` when `pEdge u v = pEdge v u`. -/
theorem edgeBSCWeight_mk_of_symm {V : Type*} {pEdge : V → V → ℝ} {u v : V}
    (hsymm : pEdge u v = pEdge v u) (x : V → ZMod 2) : edgeBSCWeight pEdge x s(u, v) =
      ENNReal.ofReal (if x u = x v then 1 - pEdge u v else pEdge u v) := by
  rw [edgeBSCWeight_mk, ← hsymm, add_self_div_two]
end TreeMarkovDefs

/-! ### 2. Tree Combinatorics and Edge-Product Splittings -/
section TreeCombinatorics
private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma zmod2_sum {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
private lemma half_eq_ofReal : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
/-- Canonical unique path from `u` to `v` in a tree `T`. -/
def treePath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).exists.choose
/-- `treePath hT u v` is a path in `T`. -/
theorem treePath_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (treePath hT u v).IsPath := (hT.existsUnique_path u v).exists.choose_spec
/-- Any path `p : T.Walk u v` in a tree `T` equals `treePath hT u v`. -/
theorem eq_treePath_of_isPath {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    {p : T.Walk u v} (hp : p.IsPath) : p = treePath hT u v :=
  (hT.existsUnique_path u v).unique hp (treePath_isPath hT u v)
/-- The canonical path from `u` to `u` in a tree is `.nil`. -/
@[simp] theorem treePath_self {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) (u : V) :
    treePath hT u u = .nil := (eq_treePath_of_isPath hT Walk.IsPath.nil).symm
private lemma mem_treeBranch_self_of_adj {V : Type*} {T : SimpleGraph V} {i j : V}
    (hadj : T.Adj i j) : i ∈ treeBranch T i j := mem_treeBranch_iff.mpr
  ⟨Walk.cons hadj.symm .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.symm.ne]), by simp⟩
private lemma notMem_treeBranch_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {i j : V} (hadj : T.Adj i j) : j ∉ treeBranch T i j := by
  rintro ⟨p, hp, hi⟩; rw [eq_treePath_of_isPath hT hp, treePath_self] at hi; simp [hadj.ne] at hi
private lemma treeBranch_sdiff_of_degree_eq_one {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} [Fintype ↑(T.neighborSet v)] (hdeg : T.degree v = 1) (hadj : T.Adj u v) :
    treeBranch T u v \ {u} = {l : V | l ≠ u ∧ l ≠ v} := by
  classical
  have hq : ∀ w, T.Adj v w → w = u := let ⟨_, _, h⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
    fun w hw ↦ (h w hw).trans (h u hadj.symm).symm
  ext l; simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hl, hlu⟩ ↦ ⟨hlu, fun h ↦ notMem_treeBranch_of_adj hT hadj (h ▸ hl)⟩,
    fun ⟨hlu, hlv⟩ ↦ ⟨mem_treeBranch_iff.mpr ⟨treePath hT v l, treePath_isPath hT v l, by
      cases hp : treePath hT v l
      with | nil => exact absurd rfl hlv | @cons _ w _ hw _ => obtain rfl := hq w hw; simp⟩, hlu⟩⟩
private lemma isTree_induce_of {V : Type*} {T : SimpleGraph V} (hT : T.IsTree) {S : Set V}
    {r : V} (hr : r ∈ S) (hp : ∀ l ∈ S, ∀ z ∈ (treePath hT r l).support, z ∈ S) :
    (T.induce S).IsTree := by
  classical
  have : Nonempty ↥S := ⟨⟨r, hr⟩⟩
  have hreach : ∀ z, (T.induce S).Reachable ⟨r, hr⟩ z :=
    fun ⟨l, hl⟩ ↦ ⟨(Walk.induce _ (treePath hT r l) (hp l hl)).copy rfl rfl⟩
  exact ⟨⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩, hT.isAcyclic.induce _⟩
private lemma isTree_induce_treeBranch {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {i j : V} (hadj : T.Adj i j) : (T.induce (treeBranch T i j)).IsTree := by
  classical
  exact isTree_induce_of hT (mem_treeBranch_self_of_adj hadj) fun l hl z hz ↦ by
    obtain ⟨p, hp, hip⟩ := mem_treeBranch_iff.mp hl
    have hz' : z ∈ (p.dropUntil i hip).support :=
      (eq_treePath_of_isPath hT (hp.dropUntil hip)).symm ▸ hz
    let p₁₂ := (p.takeUntil i hip).append ((p.dropUntil i hip).takeUntil z hz')
    have hw : p₁₂.append ((p.dropUntil i hip).dropUntil z hz') = p := by
      dsimp only [p₁₂]; rw [← Walk.append_assoc, Walk.take_spec, Walk.take_spec]
    exact mem_treeBranch_iff.mpr ⟨p₁₂, Walk.IsPath.mk' (hp.support_nodup.sublist
      (hw ▸ ((Walk.support_append p₁₂ _).symm ▸ (List.prefix_append _ _).sublist))), by
        rw [Walk.support_append]
        exact List.mem_append_left _ (p.takeUntil i hip).end_mem_support⟩
private lemma isTree_induce_compl_treeBranch {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {i j : V} (hadj : T.Adj i j) : (T.induce (treeBranch T i j)ᶜ).IsTree := by
  classical
  exact isTree_induce_of hT (notMem_treeBranch_of_adj hT hadj) fun l hl z hz hzB ↦ by
    obtain ⟨q, hq, hiq⟩ := mem_treeBranch_iff.mp hzB
    exact hl (mem_treeBranch_iff.mpr ⟨treePath hT j l, treePath_isPath hT j l,
      (treePath hT j l).support_takeUntil_subset_support hz (((eq_treePath_of_isPath hT
        ((treePath_isPath hT j l).takeUntil hz)).trans
          (eq_treePath_of_isPath hT hq).symm) ▸ hiq)⟩)
private lemma edge_mem_treeBranch_or_compl {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {i j a b : V} (hij : T.Adj i j) (hab : T.Adj a b) (hne : s(a, b) ≠ s(i, j)) :
    (a ∈ treeBranch T i j ∧ b ∈ treeBranch T i j) ∨
      (a ∈ (treeBranch T i j)ᶜ ∧ b ∈ (treeBranch T i j)ᶜ) := by
  classical
  have hstep {u v : V} (huv : T.Adj u v) (hne_uv : s(u, v) ≠ s(i, j))
      (hu : u ∈ treeBranch T i j) : v ∈ treeBranch T i j := by
    by_contra hv; obtain ⟨pu, hpu, hiu⟩ := mem_treeBranch_iff.mp hu
    let pv := treePath hT j v; have hpv := treePath_isPath hT j v
    have hi_nv : i ∉ pv.support := fun hi ↦ hv (mem_treeBranch_iff.mpr ⟨pv, hpv, hi⟩)
    have hu_nv : u ∉ pv.support := fun hm ↦ hi_nv (pv.support_takeUntil_subset_support hm
      ((eq_treePath_of_isPath hT (hpv.takeUntil hm)).trans
        (eq_treePath_of_isPath hT hpu).symm ▸ hiu))
    have hiu' : i ∈ (pv.concat huv.symm).support := (eq_treePath_of_isPath hT
      (hpv.concat hu_nv huv.symm)).trans (eq_treePath_of_isPath hT hpu).symm ▸ hiu
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hiu'
    obtain rfl := (hiu'.resolve_left hi_nv).symm
    by_cases hvj : v = j
    · exact absurd (hvj ▸ rfl) hne_uv
    · exact hv (mem_treeBranch_iff.mpr ⟨Walk.cons hij.symm (Walk.cons huv .nil),
        Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [huv.ne]))
          (by simp [hij.symm.ne, Ne.symm hvj]), by simp⟩)
  by_cases ha : a ∈ treeBranch T i j
  · exact Or.inl ⟨ha, hstep hab hne ha⟩
  · by_cases hb : b ∈ treeBranch T i j
    · exact absurd (hstep hab.symm (by rwa [Sym2.eq_swap]) hb) ha
    · exact Or.inr ⟨ha, hb⟩
private lemma prod_induce_eq_prod_filter {V : Type*} (T : SimpleGraph V) [Fintype T.edgeSet]
    (S : Set V) [Fintype (T.induce S).edgeSet] (f : Sym2 V → ℝ≥0∞) (P : Sym2 V → Prop)
    [DecidablePred P] (hiff : ∀ a b : V, T.Adj a b → (P s(a, b) ↔ a ∈ S ∧ b ∈ S)) :
    (∏ e ∈ (T.induce S).edgeFinset, f (Sym2.map Subtype.val e)) =
      ∏ e ∈ T.edgeFinset.filter P, f e := by
  classical
  refine Finset.prod_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.coe_injective h) (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  · induction e using Sym2.ind with | _ a b =>
      have hadj : T.Adj a.1 b.1 := (T.induce S).mem_edgeSet.mp (mem_edgeFinset.mp he)
      exact Finset.mem_filter.mpr
        ⟨mem_edgeFinset.mpr (T.mem_edgeSet.mpr hadj), (hiff a.1 b.1 hadj).mpr ⟨a.2, b.2⟩⟩
  · obtain ⟨heT, hPe⟩ := Finset.mem_filter.mp he; induction e using Sym2.ind with | _ a b =>
      have hadj : T.Adj a b := T.mem_edgeSet.mp (mem_edgeFinset.mp heT)
      obtain ⟨ha, hb⟩ := (hiff a b hadj).mp hPe
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), mem_edgeFinset.mpr ((T.induce S).mem_edgeSet.mpr hadj), rfl⟩
private lemma leaf_peel_prod_split {V : Type*} {T : SimpleGraph V} {u v : V}
    [Fintype T.edgeSet] [Fintype (T.induce ({v}ᶜ : Set V)).edgeSet]
    (hadj : T.Adj u v) (huniq : ∀ w : V, T.Adj v w → w = u) (g : Sym2 V → ℝ≥0∞) :
    (∏ e ∈ T.edgeFinset, g e) = g s(u, v) *
      ∏ e' ∈ (T.induce ({v}ᶜ : Set V)).edgeFinset, g (Sym2.map Subtype.val e') := by
  classical
  rw [← Finset.mul_prod_erase T.edgeFinset g (mem_edgeFinset.mpr (T.mem_edgeSet.mpr hadj)),
    ← Finset.filter_ne' T.edgeFinset s(u, v)]
  exact congrArg _ (prod_induce_eq_prod_filter T {v}ᶜ g (· ≠ s(u, v)) fun a b hab ↦
    ⟨fun hne ↦ ⟨fun ha ↦ hne (by subst ha; rw [huniq b hab, Sym2.eq_swap]),
        fun hb ↦ hne (by subst hb; rw [huniq a hab.symm])⟩, fun ⟨ha, hb⟩ heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩).symm
private def treeBranchEquiv {V : Type*} (A : Set V) :
    (V → ZMod 2) ≃ (↥A → ZMod 2) × (↥Aᶜ → ZMod 2) := by
  classical
  exact ⟨fun x ↦ (fun a ↦ x a.1, fun c ↦ x c.1),
    fun p v ↦ if hv : v ∈ A then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩,
    fun _ ↦ funext fun v ↦ by by_cases hv : v ∈ A <;> simp [hv], fun _ ↦ Prod.ext
      (funext fun ⟨_, hv⟩ ↦ dite_eq_left hv) (funext fun ⟨_, hv⟩ ↦ dite_eq_right hv)⟩
private lemma treeBranch_prod_split {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    [Fintype T.edgeSet] {i j : V} (hij : T.Adj i j)
    [Fintype (T.induce (treeBranch T i j)).edgeSet]
    [Fintype (T.induce (treeBranch T i j)ᶜ).edgeSet] {pEdge : V → V → ℝ}
    (hsymm : pEdge i j = pEdge j i)
    (xA : ↥(treeBranch T i j) → ZMod 2) (xC : ↥(treeBranch T i j)ᶜ → ZMod 2) :
    (∏ e ∈ T.edgeFinset,
        edgeBSCWeight pEdge ((treeBranchEquiv (treeBranch T i j)).symm (xA, xC)) e) =
      ENNReal.ofReal (if xA ⟨i, mem_treeBranch_self_of_adj hij⟩ =
          xC ⟨j, notMem_treeBranch_of_adj hT hij⟩ then 1 - pEdge i j else pEdge i j) *
        (∏ eA ∈ (T.induce (treeBranch T i j)).edgeFinset,
          edgeBSCWeight (fun u v ↦ pEdge u.1 v.1) xA eA) *
        (∏ eC ∈ (T.induce (treeBranch T i j)ᶜ).edgeFinset,
          edgeBSCWeight (fun u v ↦ pEdge u.1 v.1) xC eC) := by
  classical
  let A := treeBranch T i j; have hiA := mem_treeBranch_self_of_adj hij
  have hjC := notMem_treeBranch_of_adj hT hij
  have hxA (a : ↥A) : (treeBranchEquiv A).symm (xA, xC) a.1 = xA a := dite_eq_left a.2
  have hxC (c : ↥Aᶜ) : (treeBranchEquiv A).symm (xA, xC) c.1 = xC c := dite_eq_right c.2
  rw [← Finset.mul_prod_erase T.edgeFinset _ (mem_edgeFinset.mpr (T.mem_edgeSet.mpr hij)),
    ← Finset.prod_filter_mul_prod_filter_not (T.edgeFinset.erase s(i, j))
      (fun e ↦ ∀ v ∈ e, v ∈ A),
    ← Finset.filter_ne' T.edgeFinset s(i, j), Finset.filter_filter, Finset.filter_filter,
    edgeBSCWeight_mk_of_symm hsymm, hxA ⟨i, hiA⟩, hxC ⟨j, hjC⟩, mul_assoc]
  congr 1
  rw [← prod_induce_eq_prod_filter T A _ (fun e ↦ e ≠ s(i, j) ∧ ∀ v ∈ e, v ∈ A) fun a b _ ↦
      ⟨fun ⟨_, h⟩ ↦ ⟨h a (by simp), h b (by simp)⟩, fun ⟨ha, hb⟩ ↦ ⟨fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hjC ‹_›,
        fun _ hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption⟩⟩,
    ← prod_induce_eq_prod_filter T Aᶜ _ (fun e ↦ e ≠ s(i, j) ∧ ¬∀ v ∈ e, v ∈ A) fun a b hab ↦
      ⟨fun ⟨hne, hn⟩ ↦ (edge_mem_treeBranch_or_compl hT hij hab hne).resolve_left fun ⟨ha, hb⟩ ↦
          hn fun _ hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption,
       fun ⟨ha, _⟩ ↦ ⟨fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ‹_ ∈ Aᶜ› hiA,
        fun h ↦ ha (h a (by simp))⟩⟩]
  dsimp only [A] at hxA hxC
  congr 1 <;> exact Finset.prod_congr rfl fun e _ ↦ by
    induction e using Sym2.ind; simp [hxA, hxC]
end TreeCombinatorics

/-! ### 3. Rooted Tree Normalization, Product Factorization, and Existence Witness -/
section ProductFactorization
private lemma half_mul_bscWeight {p : ℝ} (a b : ZMod 2) :
    ENNReal.ofReal (if a = b then (1 - p) / 2 else p / 2) =
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (if a = b then 1 - p else p) := by
  rw [half_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; split_ifs <;> ring
private lemma pmf_real_preimage {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (P : PMF α) (f : α → β) (b : β) :
    P.toMeasure.real (f ⁻¹' {b}) = (P.map f b).toReal := by
  rw [Measure.real, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    PMF.toMeasure_map f P Measurable.of_discrete,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
private lemma pmf_map_fst_apply_zmod2 {α : Type*} [Finite α] (Q : PMF (α × ZMod 2)) (a : α) :
    (Q.map Prod.fst) a = Q (a, 0) + Q (a, 1) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single a
    (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h.symm])
    (fun ha ↦ absurd (Finset.mem_univ _) ha)]; simp [zmod2_sum]
private lemma subsigmaCondIndep_pmf_iff {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Finite X] [Finite Y] [Finite Z] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (P : PMF Ω) {U : Ω → X} {V : Ω → Y}
    {W : Ω → Z} : SubsigmaCondIndep (MeasurableSpace.comap W inferInstance)
      (MeasurableSpace.comap U inferInstance) (MeasurableSpace.comap V inferInstance)
      P.toMeasure ↔ ∀ x y z, P.toMeasure.real (U ⁻¹' {x} ∩ (V ⁻¹' {y} ∩ W ⁻¹' {z})) *
        P.toMeasure.real (W ⁻¹' {z}) =
        P.toMeasure.real (U ⁻¹' {x} ∩ W ⁻¹' {z}) * P.toMeasure.real (V ⁻¹' {y} ∩ W ⁻¹' {z}) := by
  have : IsProbabilityMeasure P.toMeasure := PMF.toMeasure.isProbabilityMeasure P
  have : Fintype X := Fintype.ofFinite X; have : Fintype Y := Fintype.ofFinite Y
  have : Fintype Z := Fintype.ofFinite Z
  rw [subsigmaCondIndep_comap_iff_condMutualInfoRVReal_eq_zero Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete, condMutualInfoRVReal_eq_zero_iff
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable]
private lemma card_compl_singleton {V : Type*} [Fintype V] (v : V) [Fintype ↥({v}ᶜ : Set V)] :
    Fintype.card ↥({v}ᶜ : Set V) + 1 = Fintype.card V := by
  classical
  have hpos := Fintype.card_pos_iff.mpr ⟨v⟩
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff),
    Fintype.card_subtype_compl (fun x : V ↦ x = v), Fintype.card_subtype_eq]; omega
private lemma sum_zmod2_bsc_weight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : ZMod 2) :
    ENNReal.ofReal (if a = 0 then 1 - p else p) +
      ENNReal.ofReal (if a = 1 then 1 - p else p) = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp only [show (0 : ZMod 2) ≠ 1 by decide,
    show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte] <;>
    [rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel];
     rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel]] <;>
    exact ENNReal.ofReal_one
private lemma prod_induce_edgeBSCWeight {V : Type*} (T : SimpleGraph V) (S : Set V)
    [Fintype (T.induce S).edgeSet] (pEdge : V → V → ℝ) (y : V → ZMod 2) :
    (∏ e' ∈ (T.induce S).edgeFinset, edgeBSCWeight pEdge y (Sym2.map Subtype.val e')) =
      ∏ e' ∈ (T.induce S).edgeFinset,
        edgeBSCWeight (fun a b ↦ pEdge a.1 b.1) (fun s ↦ y s.1) e' :=
  Finset.prod_congr rfl fun e' _ ↦ by induction e' using Sym2.ind; simp
private lemma sum_prod_edgeBSCWeight_aux :
    ∀ (k : ℕ) (V : Type*) [Fintype V] [DecidableEq V], Fintype.card V = k →
      ∀ (T : SimpleGraph V), T.IsTree → [Fintype T.edgeSet] → ∀ (pEdge : V → V → ℝ),
        (∀ ⦃a b⦄, T.Adj a b → 0 ≤ pEdge a b ∧ pEdge a b ≤ 1 ∧ pEdge a b = pEdge b a) →
        ∀ (r : V) (c : ZMod 2), (∑ y : V → ZMod 2, if y r = c then
          ∏ e ∈ T.edgeFinset, edgeBSCWeight pEdge y e else 0) = 1
  | 0, V, _, _, _, _, _, _, _, _, r, _ => absurd (Fintype.card_pos_iff.mpr ⟨r⟩) (by omega)
  | 1, V, _, _, hcard, T, _, _, _, _, r, c => by
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    have hedge0 : T.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e he ↦ by
      induction e using Sym2.ind; exact T.ne_of_adj (mem_edgeFinset.mp he) (Subsingleton.elim _ _)
    simp only [hedge0, Finset.prod_empty]; rw [Finset.sum_eq_single (fun _ ↦ c) (fun y _ hy ↦ by
      simp [show y r ≠ c from fun h ↦ hy (funext fun w ↦ by rw [Subsingleton.elim w r, h])])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  | k + 2, V, _, _, hcard, T, hT, _, pEdge, hpe, r, c => by
    classical
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v₁, v₂, hvne, hdeg₁, hdeg₂⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨v, hvr, hdeg⟩ : ∃ v : V, v ≠ r ∧ T.degree v = 1 :=
      if h1 : v₁ = r then ⟨v₂, h1 ▸ hvne.symm, hdeg₂⟩ else ⟨v₁, h1, hdeg₁⟩
    obtain ⟨u, hadj_vu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
    have hadj_uv := hadj_vu.symm; let S : Set V := {v}ᶜ; let T' : SimpleGraph ↥S := T.induce S
    have hT' : T'.IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce S⟩
    have hcardS : Fintype.card ↥S = k + 1 := by have := card_compl_singleton v; dsimp [S]; omega
    let eqv : (V → ZMod 2) ≃ (↥S → ZMod 2) × ZMod 2 :=
      ⟨fun y ↦ (fun s ↦ y s.1, y v), fun ⟨yS, b⟩ w ↦ if hw : w = v then b else yS ⟨w, hw⟩,
       fun _ ↦ funext fun w ↦ by by_cases hw : w = v <;> simp [hw],
       fun ⟨_, _⟩ ↦ Prod.ext (funext fun ⟨_, hw⟩ ↦ dite_eq_right hw) (dite_eq_left rfl)⟩
    obtain ⟨hp0, hp1, hsymm_uv⟩ := hpe hadj_uv
    rw [← eqv.symm.sum_comp, Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun yS _ ↦ ?_).trans (sum_prod_edgeBSCWeight_aux (k + 1) ↥S
      hcardS T' hT' (fun a d ↦ pEdge a.1 d.1) (fun _ _ hab ↦ hpe hab) ⟨r, hvr.symm⟩ c)
    have hsum_b : (∑ b : ZMod 2, edgeBSCWeight pEdge (eqv.symm (yS, b)) s(u, v)) = 1 := by
      rw [zmod2_sum, edgeBSCWeight_mk_of_symm hsymm_uv, edgeBSCWeight_mk_of_symm hsymm_uv]
      simp only [eqv, Equiv.coe_fn_symm_mk, dite_eq_right hadj_uv.ne, dite_eq_left]
      exact sum_zmod2_bsc_weight hp0 hp1 (yS ⟨u, hadj_uv.ne⟩)
    have hprod (b : ZMod 2) : (∏ e ∈ T.edgeFinset, edgeBSCWeight pEdge (eqv.symm (yS, b)) e) =
        edgeBSCWeight pEdge (eqv.symm (yS, b)) s(u, v) *
          ∏ e' ∈ T'.edgeFinset, edgeBSCWeight (fun a d ↦ pEdge a.1 d.1) yS e' := by
      rw [leaf_peel_prod_split hadj_uv huniq, prod_induce_edgeBSCWeight]
      congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by
        congr 1; exact funext fun s ↦ dite_eq_right s.2
    simp_rw [show ∀ b, eqv.symm (yS, b) r = yS ⟨r, hvr.symm⟩ from fun _ ↦ dite_eq_right hvr.symm,
      hprod]
    by_cases hy : yS ⟨r, hvr.symm⟩ = c
    · simp only [hy, ↓reduceIte, ← Finset.sum_mul, hsum_b, one_mul]
    · simp [hy]
private lemma isTreeMarkovChain_induce_compl {V : Type*} [Finite V]
    {T : SimpleGraph V} {P : PMF (V → ZMod 2)} (hMC : IsTreeMarkovChain T P) (v : V) :
    IsTreeMarkovChain (T.induce ({v}ᶜ : Set V)) (P.map fun x (s : ↥({v}ᶜ : Set V)) ↦ x s.1) := by
  classical
  have : Fintype V := Fintype.ofFinite V; intro a b hab
  let B' := {l : ↥({v}ᶜ : Set V) // l ∈ treeBranch (T.induce {v}ᶜ) a b ∧ l ≠ a}
  let B := {l : V // l ∈ treeBranch T a.1 b.1 ∧ l ≠ a.1}
  let emb : B' → B := fun l ↦ ⟨l.1.1, by
    obtain ⟨p', hp', hap⟩ := mem_treeBranch_iff.mp l.2.1
    exact ⟨mem_treeBranch_iff.mpr ⟨p'.map ⟨Subtype.val, id⟩,
      by
        rw [Walk.isPath_def, Walk.support_map]
        exact hp'.support_nodup.map Subtype.val_injective,
      by rw [Walk.support_map]; exact List.mem_map.mpr ⟨a, hap, rfl⟩⟩,
      fun h ↦ l.2.2 (Subtype.ext h)⟩⟩
  have hCI := (hMC hab).mono_right (show MeasurableSpace.comap (fun (x : V → ZMod 2) (l : B') ↦
      x l.1.1) inferInstance ≤ MeasurableSpace.comap (fun (x : V → ZMod 2) (l : B) ↦ x l.1)
      inferInstance from by
    rw [show (fun (x : V → ZMod 2) (l : B') ↦ x l.1.1) =
        (fun (f : B → ZMod 2) (l : B') ↦ f (emb l)) ∘ (fun x (l : B) ↦ x l.1) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le)
  rw [subsigmaCondIndep_pmf_iff] at hCI ⊢; intro x y w
  simp only [Measure.real, ← PMF.toMeasure_map _ P Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, Set.preimage_inter]
  exact hCI x y w
private lemma bsc_pair_fst_real {V : Type*} [Finite V] (P : PMF (V → ZMod 2)) {i j : V}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hP : ∀ a b : ZMod 2, P.map (fun x ↦ (x i, x j)) (a, b) =
      ENNReal.ofReal (if a = b then (1 - p) / 2 else p / 2)) (a : ZMod 2) :
    P.toMeasure.real ((fun x ↦ x i) ⁻¹' {a}) = 1 / 2 := by
  classical
  rw [pmf_real_preimage, show P.map (fun x ↦ x i) = (P.map fun x ↦ (x i, x j)).map Prod.fst by
    rw [PMF.map_comp]; rfl, pmf_map_fst_apply_zmod2, hP a 0, hP a 1]
  rcases zmod2_cases a with rfl | rfl <;> simp only [↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide,
    show (1 : ZMod 2) ≠ 0 by decide] <;>
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), ENNReal.toReal_ofReal (by linarith)] <;>
    ring
private lemma bsc_pair_inter_real {V : Type*} [Finite V] (P : PMF (V → ZMod 2)) {i j : V}
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hP : ∀ a b : ZMod 2, P.map (fun x ↦ (x i, x j)) (a, b) =
      ENNReal.ofReal (if a = b then (1 - p) / 2 else p / 2)) (a b : ZMod 2) :
    P.toMeasure.real ((fun x ↦ x j) ⁻¹' {b} ∩ (fun x ↦ x i) ⁻¹' {a}) =
      (if a = b then (1 - p) / 2 else p / 2) := by
  classical
  rw [show (fun x : V → ZMod 2 ↦ x j) ⁻¹' {b} ∩ (fun x ↦ x i) ⁻¹' {a} =
      (fun x : V → ZMod 2 ↦ (x i, x j)) ⁻¹' {(a, b)} by ext x; simp [Prod.ext_iff, and_comm],
    pmf_real_preimage, hP, ENNReal.toReal_ofReal (by split_ifs <;> linarith)]
private lemma modelThree_pmf_eq_prod_aux :
    ∀ (k : ℕ) (V : Type*) [Fintype V], Fintype.card V = k → 2 ≤ k →
      ∀ (T : SimpleGraph V), T.IsTree → [Fintype T.edgeSet] →
        ∀ (pEdge : V → V → ℝ) (P : PMF (V → ZMod 2)), IsTreeMarkovChain T P →
          (∀ ⦃i j : V⦄, T.Adj i j → 0 < pEdge i j ∧ pEdge i j < 1 / 2 ∧ pEdge i j = pEdge j i ∧
            ∀ a b : ZMod 2, P.map (fun x ↦ (x i, x j)) (a, b) =
              ENNReal.ofReal (if a = b then (1 - pEdge i j) / 2 else pEdge i j / 2)) →
          ∀ x : V → ZMod 2, P x = (2 : ℝ≥0∞)⁻¹ * ∏ e ∈ T.edgeFinset, edgeBSCWeight pEdge x e
  | 0, _, _, _, hk, _, _, _, _, _, _, _, _ | 1, _, _, _, hk, _, _, _, _, _, _, _, _ => by omega
  | 2, V, _, hcard, _, T, hT, _, pEdge, P, _, hp, x => by
    have hce : T.edgeFinset.card = 1 := by have := hT.card_edgeFinset; omega
    obtain ⟨e₀, hedge_eq⟩ := Finset.card_eq_one.mp hce; classical
    induction e₀ using Sym2.ind with | _ u v =>
    have hadj : T.Adj u v :=
      T.mem_edgeSet.mp (mem_edgeFinset.mp (hedge_eq ▸ Finset.mem_singleton_self _))
    have huniv (w : V) : w = u ∨ w = v := (Finset.mem_insert.mp ((Finset.eq_univ_of_card
      ({u, v} : Finset V) (by rw [Finset.card_pair hadj.ne, hcard])).symm ▸
      Finset.mem_univ w)).imp id Finset.mem_singleton.mp
    obtain ⟨_, _, hsymm, hpair⟩ := hp hadj
    have hmap : P.map (fun y ↦ (y u, y v)) (x u, x v) = P x := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single x (fun y _ hyx ↦ by
        split_ifs with heq
        · exact absurd (funext fun w ↦ by rcases huniv w with rfl | rfl <;>
            [exact (Prod.ext_iff.mp heq).1.symm; exact (Prod.ext_iff.mp heq).2.symm]) hyx
        · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    rw [← hmap, hpair (x u) (x v), hedge_eq, Finset.prod_singleton,
      edgeBSCWeight_mk_of_symm hsymm, half_mul_bscWeight]
  | k + 3, V, _, hcard, _, T, hT, _, pEdge, P, hMC, hp, x => by
    classical
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v, _, _, hdeg, _⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨u, hadj_vu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
    have hadj_uv := hadj_vu.symm; let S : Set V := {v}ᶜ; let T' : SimpleGraph ↥S := T.induce S
    have hT' : T'.IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce S⟩
    have hcardS : Fintype.card ↥S = k + 2 := by have := card_compl_singleton v; dsimp [S]; omega
    let π : (V → ZMod 2) → (↥S → ZMod 2) := fun y s ↦ y s.1; let P' := P.map π
    have hIH := modelThree_pmf_eq_prod_aux (k + 2) ↥S hcardS (by omega) T' hT'
      (fun a b ↦ pEdge a.1 b.1) P' (isTreeMarkovChain_induce_compl hMC v)
      (fun i j hij ↦ let ⟨h1, h2, h3, h4⟩ := hp hij
        ⟨h1, h2, h3, fun a b ↦ by change (P.map π).map _ _ = _; rw [PMF.map_comp]; exact h4 a b⟩)
      (π x)
    let B := {l : V // l ∈ treeBranch T u v ∧ l ≠ u}; let U : (V → ZMod 2) → ZMod 2 := (· v)
    let VB : (V → ZMod 2) → (B → ZMod 2) := fun y l ↦ y l.1
    let W : (V → ZMod 2) → ZMod 2 := (· u)
    have hCI_eq := (subsigmaCondIndep_pmf_iff P).mp (hMC hadj_uv) (x v) (VB x) (x u)
    have hB_eq := treeBranch_sdiff_of_degree_eq_one hT hdeg hadj_uv
    have hlB {l} (hlu : l ≠ u) (hlv : l ≠ v) : l ∈ treeBranch T u v ∧ l ≠ u :=
      show l ∈ treeBranch T u v \ {u} from hB_eq ▸ ⟨hlu, hlv⟩
    have hset1 : U ⁻¹' {x v} ∩ (VB ⁻¹' {VB x} ∩ W ⁻¹' {x u}) = id ⁻¹' {x} := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, id_eq]
      refine ⟨fun ⟨hyv, hyB, hyu⟩ ↦ funext fun l ↦ ?_, fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩⟩
      by_cases hlv : l = v; · exact hlv ▸ hyv
      · by_cases hlu : l = u <;> [exact hlu ▸ hyu; exact congrFun hyB ⟨l, hlB hlu hlv⟩]
    have hset2 : VB ⁻¹' {VB x} ∩ W ⁻¹' {x u} = π ⁻¹' {π x} := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, VB, W, π]
      refine ⟨fun ⟨hyB, hyu⟩ ↦ funext fun ⟨l, hl⟩ ↦ ?_,
        fun hyS ↦ ⟨funext fun ⟨l, hl⟩ ↦ ?_, congrFun hyS ⟨u, hadj_uv.ne⟩⟩⟩
      · by_cases hlu : l = u <;> [exact hlu ▸ hyu; exact congrFun hyB ⟨l, hlB hlu hl⟩]
      · have hl' : l ∈ treeBranch T u v \ {u} := hl
        rw [hB_eq] at hl'; exact congrFun hyS ⟨l, hl'.2⟩
    obtain ⟨hp0, hp1, hsymm_uv, hpair_uv⟩ := hp hadj_uv
    rw [hset1, hset2, pmf_real_preimage P id x, PMF.map_id,
      bsc_pair_fst_real P hp0.le (by linarith) hpair_uv (x u),
      bsc_pair_inter_real P hp0.le (by linarith) hpair_uv (x u) (x v),
      pmf_real_preimage P π (π x)] at hCI_eq
    have hreal_eq : (P x).toReal =
        (if x u = x v then 1 - pEdge u v else pEdge u v) * (P' (π x)).toReal := by
      by_cases hxu : x u = x v <;> simp only [hxu, ↓reduceIte] at hCI_eq ⊢ <;> linarith
    have hP_eq : P x = edgeBSCWeight pEdge x s(u, v) * P' (π x) := by
      rw [← ENNReal.ofReal_toReal (P.apply_ne_top x), ← ENNReal.ofReal_toReal (P'.apply_ne_top _),
        hreal_eq, edgeBSCWeight_mk_of_symm hsymm_uv,
        ENNReal.ofReal_mul (by split_ifs <;> linarith)]
    rw [hP_eq, hIH, leaf_peel_prod_split hadj_uv huniq, prod_induce_edgeBSCWeight]; ring

/-- **Exact joint PMF factorization for Model 3**: for any tree `T` on `Fin d` (`2 ≤ d`) and any
Model 3 source `P`, `P x = 2⁻¹ * ∏ e ∈ T.edgeFinset, edgeBSCWeight pEdge x e`. -/
theorem modelThree_pmf_eq_prod {d : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)} [Fintype T.edgeSet]
    {pEdge : Fin d → Fin d → ℝ} {P : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P) (x : Fin d → ZMod 2) :
    P x = (2 : ℝ≥0∞)⁻¹ * ∏ e ∈ T.edgeFinset, edgeBSCWeight pEdge x e :=
  let ⟨hT, hMC, hpe⟩ := isModelThreeSource_iff.mp hM
  modelThree_pmf_eq_prod_aux d (Fin d) (Fintype.card_fin d) hd T hT pEdge P hMC hpe x

/-- **Non-vacuity existence theorem for Model 3**: for every `d ≥ 2`, every tree `T` on `Fin d`,
and every symmetric edge crossover function `pEdge` taking values in `(0, 1 / 2)` on edges of `T`,
there exists a PMF `P` satisfying `IsModelThreeSource T pEdge P`. -/
theorem exists_modelThreeSource {d : ℕ} (hd : 2 ≤ d)
    (T : SimpleGraph (Fin d)) (hT : T.IsTree) (pEdge : Fin d → Fin d → ℝ)
    (hp : ∀ ⦃i j : Fin d⦄, T.Adj i j →
      0 < pEdge i j ∧ pEdge i j < 1 / 2 ∧ pEdge i j = pEdge j i) :
    ∃ P : PMF (Fin d → ZMod 2), IsModelThreeSource T pEdge P := by
  classical
  let w (x : Fin d → ZMod 2) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ * ∏ e ∈ T.edgeFinset, edgeBSCWeight pEdge x e
  have hp_cond : ∀ ⦃u v : Fin d⦄, T.Adj u v →
      0 ≤ pEdge u v ∧ pEdge u v ≤ 1 ∧ pEdge u v = pEdge v u :=
    fun u v huv ↦ ⟨(hp huv).1.le, (hp huv).2.1.le.trans (by norm_num), (hp huv).2.2⟩
  have hsum_w : ∑ x : Fin d → ZMod 2, w x = 1 := by
    have hr := sum_prod_edgeBSCWeight_aux d (Fin d) (Fintype.card_fin d)
      T hT pEdge hp_cond ⟨0, by omega⟩
    have hsplit : (∑ x : Fin d → ZMod 2, ∏ e ∈ T.edgeFinset, edgeBSCWeight pEdge x e) =
        (1 : ℝ≥0∞) + 1 := by
      calc (∑ x : Fin d → ZMod 2, ∏ e ∈ T.edgeFinset, edgeBSCWeight pEdge x e)
        _ = (∑ x : Fin d → ZMod 2,
              if x ⟨0, by omega⟩ = 0 then ∏ e ∈ T.edgeFinset, edgeBSCWeight pEdge x e else 0) +
            (∑ x : Fin d → ZMod 2,
              if x ⟨0, by omega⟩ = 1 then
                ∏ e ∈ T.edgeFinset, edgeBSCWeight pEdge x e else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rcases zmod2_cases (x ⟨0, by omega⟩) with hx | hx <;>
            simp [hx, show (0 : ZMod 2) ≠ 1 by decide]
        _ = 1 + 1 := congr_arg₂ (· + ·) (hr 0) (hr 1)
    simp only [w, ← Finset.mul_sum, hsplit]; rw [one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  let P : PMF (Fin d → ZMod 2) := PMF.ofFintype w hsum_w
  let wA {i j : Fin d} (xA : ↥(treeBranch T i j) → ZMod 2) : ℝ≥0∞ :=
    ∏ eA ∈ (T.induce (treeBranch T i j)).edgeFinset, edgeBSCWeight (fun u v ↦ pEdge u.1 v.1) xA eA
  let wE (i j : Fin d) (a b : ZMod 2) : ℝ≥0∞ :=
    ENNReal.ofReal (if a = b then 1 - pEdge i j else pEdge i j)
  have hbranch_law : ∀ ⦃i j : Fin d⦄ (hij : T.Adj i j)
      (xA : ↥(treeBranch T i j) → ZMod 2) (b : ZMod 2),
      (P.map (fun x : Fin d → ZMod 2 ↦ (fun a : ↥(treeBranch T i j) ↦ x a.1, x j))) (xA, b) =
        (2 : ℝ≥0∞)⁻¹ * wE i j (xA ⟨i, mem_treeBranch_self_of_adj hij⟩) b * wA xA := by
    intro i j hij xA b; let A := treeBranch T i j
    let hiA := mem_treeBranch_self_of_adj hij; let hjC := notMem_treeBranch_of_adj hT hij
    have hsum_C := sum_prod_edgeBSCWeight_aux (Fintype.card ↥Aᶜ) ↥Aᶜ rfl (T.induce Aᶜ)
      (isTree_induce_compl_treeBranch hT hij) (fun u v ↦ pEdge u.1 v.1)
      (fun _ _ huv ↦ hp_cond huv) ⟨j, hjC⟩ b
    rw [PMF.map_apply, tsum_fintype, ← (treeBranchEquiv A).symm.sum_comp, Fintype.sum_prod_type,
      Finset.sum_eq_single xA (fun yA _ hyA ↦ Finset.sum_eq_zero fun yC _ ↦ by
        rw [show (fun a : ↥A ↦ (treeBranchEquiv A).symm (yA, yC) a.1) = yA from
          funext fun a ↦ dite_eq_left a.2]
        simp [hyA.symm]) (fun h ↦ absurd (Finset.mem_univ _) h),
      ← mul_one ((2 : ℝ≥0∞)⁻¹ * wE i j (xA ⟨i, hiA⟩) b * wA xA), ← hsum_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun yC _ ↦ ?_
    rw [show (fun a : ↥A ↦ (treeBranchEquiv A).symm (xA, yC) a.1) = xA from
        funext fun a ↦ dite_eq_left a.2,
      show (treeBranchEquiv A).symm (xA, yC) j = yC ⟨j, hjC⟩ from dite_eq_right hjC]
    by_cases hC : yC ⟨j, hjC⟩ = b
    · simp only [hC, ↓reduceIte, P, PMF.ofFintype_apply, w]
      rw [treeBranch_prod_split hT hij (hp hij).2.2 xA yC, hC]; dsimp only [wE, wA, A, hiA]; ring
    · simp [hC, Ne.symm hC]
  have hpair_ij : ∀ ⦃i j : Fin d⦄, T.Adj i j → 0 < pEdge i j ∧ pEdge i j < 1 / 2 ∧
      pEdge i j = pEdge j i ∧ ∀ a b : ZMod 2, P.map (fun x ↦ (x i, x j)) (a, b) =
        ENNReal.ofReal (if a = b then (1 - pEdge i j) / 2 else pEdge i j / 2) := by
    intro i j hij; obtain ⟨hp0, hp1, hsymm⟩ := hp hij; refine ⟨hp0, hp1, hsymm, fun a b ↦ ?_⟩
    let A := treeBranch T i j; let hiA := mem_treeBranch_self_of_adj hij
    have hsum_A := sum_prod_edgeBSCWeight_aux (Fintype.card ↥A) ↥A rfl (T.induce A)
      (isTree_induce_treeBranch hT hij) (fun u v ↦ pEdge u.1 v.1)
      (fun _ _ huv ↦ hp_cond huv) ⟨i, hiA⟩ a
    rw [show P.map (fun x : Fin d → ZMod 2 ↦ (x i, x j)) =
        (P.map (fun x : Fin d → ZMod 2 ↦ (fun a : ↥A ↦ x a.1, x j))).map
          (fun p ↦ (p.1 ⟨i, hiA⟩, p.2)) by rw [PMF.map_comp]; rfl,
      PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, half_mul_bscWeight,
      ← mul_one ((2 : ℝ≥0∞)⁻¹ * wE i j a b), ← hsum_A, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xA _ ↦ ?_
    by_cases hx : xA ⟨i, hiA⟩ = a
    · rw [Finset.sum_eq_single b (fun _ _ hc ↦ by simp [hc.symm])
        (fun hb ↦ absurd (Finset.mem_univ _) hb)]
      simp only [hx, ↓reduceIte]; rw [hbranch_law hij xA b, hx]
    · rw [Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hx]]; simp [hx]
  refine ⟨P, hT, fun i j hij ↦ ?_, hpair_ij⟩
  let A := treeBranch T i j; let hiA := mem_treeBranch_self_of_adj hij
  let B := {l : Fin d // l ∈ A ∧ l ≠ i}
  let πA : (Fin d → ZMod 2) → (↥A → ZMod 2) × ZMod 2 := fun x ↦ (fun a ↦ x a.1, x j)
  rw [subsigmaCondIndep_pmf_iff]; intro b yB a
  let yA : ↥A → ZMod 2 := fun l ↦ if hl : l.1 = i then a else yB ⟨l.1, l.2, hl⟩
  have hyA_i : yA ⟨i, hiA⟩ = a := dite_eq_left rfl
  have hyA_iff (xA : ↥A → ZMod 2) :
      (xA ⟨i, hiA⟩ = a ∧ (fun l : B ↦ xA ⟨l.1, l.2.1⟩) = yB) ↔ xA = yA :=
    ⟨fun ⟨hi, hB⟩ ↦ funext fun ⟨l, hl⟩ ↦ by
      by_cases hli : l = i; · subst hli; exact hi.trans hyA_i.symm
      · simpa [yA, dite_eq_right hli] using congrFun hB ⟨l, hl, hli⟩,
    fun h ↦ h ▸ ⟨hyA_i, funext fun l ↦ dite_eq_right l.2.2⟩⟩
  have hm1 : P.toMeasure.real ((fun x ↦ x j) ⁻¹' {b} ∩ ((fun x (l : B) ↦ x l.1) ⁻¹' {yB} ∩
      (fun x ↦ x i) ⁻¹' {a})) = ((2 : ℝ≥0∞)⁻¹ * wE i j a b * wA yA).toReal := by
    rw [show (fun x ↦ x j) ⁻¹' {b} ∩ ((fun x (l : B) ↦ x l.1) ⁻¹' {yB} ∩ (fun x ↦ x i) ⁻¹' {a}) =
        πA ⁻¹' {(yA, b)} by ext x; simp only [Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff, Prod.ext_iff, πA]; rw [← hyA_iff (fun s ↦ x s.1)]; tauto,
      pmf_real_preimage]; dsimp only [πA]; rw [hbranch_law hij yA b, hyA_i]
  have hm2 : P.toMeasure.real ((fun x (l : B) ↦ x l.1) ⁻¹' {yB} ∩ (fun x ↦ x i) ⁻¹' {a}) =
      ((2 : ℝ≥0∞)⁻¹ * wA yA).toReal := by
    rw [show (fun x (l : B) ↦ x l.1) ⁻¹' {yB} ∩ (fun x ↦ x i) ⁻¹' {a} =
        (Prod.fst ∘ πA) ⁻¹' {yA} by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Function.comp_apply, πA]
          rw [← hyA_iff (fun s ↦ x s.1), and_comm],
      pmf_real_preimage, ← PMF.map_comp, pmf_map_fst_apply_zmod2]
    dsimp only [πA]; rw [hbranch_law hij yA 0, hbranch_law hij yA 1, hyA_i,
      show (2 : ℝ≥0∞)⁻¹ * wE i j a 0 * wA yA + (2 : ℝ≥0∞)⁻¹ * wE i j a 1 * wA yA =
        (2 : ℝ≥0∞)⁻¹ * (wE i j a 0 + wE i j a 1) * wA yA by ring,
      sum_zmod2_bsc_weight (hp_cond hij).1 (hp_cond hij).2.1 a, mul_one]
  obtain ⟨hp0, hp1, _, hpair_uv⟩ := hpair_ij hij
  have hm3 : P.toMeasure.real ((fun x ↦ x j) ⁻¹' {b} ∩ (fun x ↦ x i) ⁻¹' {a}) =
      ((2 : ℝ≥0∞)⁻¹ * wE i j a b).toReal := by
    rw [bsc_pair_inter_real P hp0.le (by linarith) hpair_uv a b,
      ← ENNReal.toReal_ofReal (show 0 ≤ if a = b then (1 - pEdge i j) / 2 else pEdge i j / 2 by
        split_ifs <;> linarith),
      half_mul_bscWeight]
  have hm4 : P.toMeasure.real ((fun x ↦ x i) ⁻¹' {a}) = ((2 : ℝ≥0∞)⁻¹).toReal := by
    rw [bsc_pair_fst_real P hp0.le (by linarith) hpair_uv a]; norm_num
  rw [hm1, hm2, hm3, hm4, ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]; congr 1; ring
end ProductFactorization

/-! ### 4. Root-Difference Independence and Edge Difference Laws -/
section RootDiffAndEdge
private lemma pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    (p.map e) b = p (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun _ ha ↦ by simp [← e.symm_apply_eq, ha.symm]]
  simp
private lemma pmf_prod_map_fst {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.fst = p := by
  classical
  ext a; rw [PMF.map_apply, tsum_prod', tsum_eq_single a (fun _ hx ↦ by simp [Ne.symm hx])]
  simp [PMF.prod_apply, ENNReal.tsum_mul_left, q.tsum_coe]
private lemma pmf_prod_map_snd {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.snd = q := by
  have hc : (p.prod q).map Prod.swap = q.prod p := by
    ext ⟨_, _⟩; change ((p.prod q).map (Equiv.prodComm _ _)) _ = _
    rw [pmf_map_equiv_apply, PMF.prod_apply, PMF.prod_apply, mul_comm]; rfl
  rw [show (p.prod q).map Prod.snd = ((p.prod q).map Prod.swap).map Prod.fst by
    rw [PMF.map_comp]; rfl, hc, pmf_prod_map_fst]
private lemma indepFun_of_map_prod_eq_pmf_prod {Ω α β : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → α}
    {V : Ω → β} (hU : Measurable U) (hV : Measurable V) {p : PMF α} {q : PMF β}
    (hUV : P.map (fun ω ↦ (U ω, V ω)) = (p.prod q).toMeasure) : U ⟂ᵢ[P] V := by
  rw [← mutualInfoRV_eq_zero_iff_indepFun hU.aemeasurable hV.aemeasurable, mutualInfoRV_def,
    mutualInfo_eq_zero_iff, show (P.map (fun ω ↦ (U ω, V ω))).fst = p.toMeasure by
      rw [hUV, Measure.fst, PMF.toMeasure_map _ _ measurable_fst, pmf_prod_map_fst],
    show (P.map (fun ω ↦ (U ω, V ω))).snd = q.toMeasure by
      rw [hUV, Measure.snd, PMF.toMeasure_map _ _ measurable_snd, pmf_prod_map_snd], hUV]
  refine Measure.ext_of_singleton fun ⟨_, _⟩ ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.prod_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
private lemma pmf_pi_map_comp {ι A B : Type*} [Fintype ι] [Finite A] (p : ι → PMF A)
    (f : A → B) : (PMF.pi p).map (fun ω t ↦ f (ω t)) = PMF.pi fun t ↦ (p t).map f := by
  classical
  have _ := Fintype.ofFinite A; ext w; rw [PMF.map_apply, tsum_fintype]
  trans ∑ ω : ι → A, ∏ t : ι, (if w t = f (ω t) then p t (ω t) else 0)
  · refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hw : w = fun t ↦ f (ω t)
    · subst hw; simp [PMF.pi_apply]
    · obtain ⟨t, ht⟩ := Function.ne_iff.mp hw; simp only [hw, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])).symm
  · rw [← Fintype.prod_sum fun t a ↦ if w t = f a then p t a else 0, PMF.pi_apply]
    exact Finset.prod_congr rfl fun t _ ↦ by rw [PMF.map_apply, tsum_fintype]
private lemma pmf_pi_uniformFintype {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] : (PMF.pi fun _ : ι ↦ PMF.uniformFintype α) = PMF.uniformFintype (ι → α) := by
  ext x; simp [PMF.pi_apply, PMF.uniformFintype_apply, ENNReal.inv_pow]
/-- Bijection separating `x iStar` from `(x i - x iStar)_{i ≠ iStar}`. -/
def rootDiffEquiv {d : ℕ} (iStar : Fin d) :
    (Fin d → ZMod 2) ≃ ZMod 2 × ({i : Fin d // i ≠ iStar} → ZMod 2) where
  toFun x := (x iStar, fun i ↦ x i.1 - x iStar)
  invFun p i := if hi : i = iStar then p.1 else p.1 + p.2 ⟨i, hi⟩
  left_inv x := funext fun i ↦ by by_cases hi : i = iStar <;> simp [hi]
  right_inv p := Prod.ext (dite_eq_left rfl) (funext fun ⟨_, hi⟩ ↦ by simp [dite_eq_right hi])
/-- Forward evaluation of `rootDiffEquiv`. -/
@[simp] theorem rootDiffEquiv_apply {d : ℕ} (iStar : Fin d) (x : Fin d → ZMod 2) :
    rootDiffEquiv iStar x = (x iStar, fun i ↦ x i.1 - x iStar) := by rw [rootDiffEquiv]; rfl
/-- Inverse evaluation of `rootDiffEquiv`. -/
@[simp] theorem rootDiffEquiv_symm_apply {d : ℕ} (iStar : Fin d)
    (p : ZMod 2 × ({i : Fin d // i ≠ iStar} → ZMod 2)) (i : Fin d) :
    (rootDiffEquiv iStar).symm p i = if hi : i = iStar then p.1 else p.1 + p.2 ⟨i, hi⟩ := by
  rw [rootDiffEquiv]; rfl
/-- Under any Model 3 source `P`, `X_{i*}` is uniformly distributed and independent of the
tuple of differences `(X_i - X_{i*})_{i ≠ i*}`. -/
theorem map_rootDiffEquiv_modelThree {d : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P) (iStar : Fin d) :
    P.map (rootDiffEquiv iStar) =
      (PMF.uniformFintype (ZMod 2)).prod ((P.map (rootDiffEquiv iStar)).map Prod.snd) := by
  classical
  let R := P.map (rootDiffEquiv iStar)
  have hshift (a : ZMod 2) (v : {i : Fin d // i ≠ iStar} → ZMod 2) : R (a, v) = R (0, v) := by
    simp only [R, pmf_map_equiv_apply, modelThree_pmf_eq_prod hd hM]
    refine congrArg _ (Finset.prod_congr rfl fun e _ ↦ ?_)
    induction e using Sym2.ind with | _ u w =>
      simp only [edgeBSCWeight_mk, rootDiffEquiv_symm_apply]
      by_cases hu : u = iStar <;> by_cases hw : w = iStar <;> simp [hu, hw, eq_comm]
  ext ⟨a, v⟩; rw [PMF.prod_apply, PMF.uniformFintype_apply, ZMod.card, Nat.cast_ofNat]
  have hsnd : (R.map Prod.snd) v = 2 * R (0, v) := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    trans ∑ b : ZMod 2, R (b, v)
    · exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_eq_single v
        (fun _ _ h ↦ by simp [h.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    · rw [zmod2_sum, hshift 0 v, hshift 1 v, two_mul]
  rw [hsnd, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, hshift a v]
private lemma map_iidSourceLaw_rootDiff {d n : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P) (iStar : Fin d) :
    (iidSourceLaw P n).map (fun ω ↦ (termObs iStar ω, fun t (i : {i : Fin d // i ≠ iStar}) ↦
        ω t i.1 - ω t iStar)) =
      (PMF.uniformFintype (Fin n → ZMod 2)).prod
        (PMF.pi fun _ : Fin n ↦ (P.map (rootDiffEquiv iStar)).map Prod.snd) := by
  let eqv : (Fin n → Fin d → ZMod 2) ≃
      (Fin n → ZMod 2) × (Fin n → {i : Fin d // i ≠ iStar} → ZMod 2) :=
    ⟨fun ω ↦ (termObs iStar ω, fun t i ↦ ω t i.1 - ω t iStar),
     fun p t ↦ (rootDiffEquiv iStar).symm (p.1 t, p.2 t),
     fun _ ↦ funext fun t ↦ by simp only [termObs_apply]; exact (rootDiffEquiv iStar).left_inv _,
     fun _ ↦ Prod.ext (funext fun t ↦ by simp [termObs_apply])
       (funext fun t ↦ funext fun ⟨_, hi⟩ ↦ by simp [dite_eq_right hi])⟩
  change (iidSourceLaw P n).map eqv = _; ext ⟨xR, v⟩
  rw [pmf_map_equiv_apply, iidSourceLaw_apply, PMF.prod_apply, ← pmf_pi_uniformFintype,
    PMF.pi_apply, PMF.pi_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have h1 := congrArg (fun q : PMF (ZMod 2 × ({i : Fin d // i ≠ iStar} → ZMod 2)) ↦
    q (xR t, v t)) (map_rootDiffEquiv_modelThree hd hM iStar)
  rwa [pmf_map_equiv_apply, PMF.prod_apply] at h1
/-- Under the `n`-fold i.i.d. Model 3 source law, `termObs iStar` is uniform. -/
theorem map_termObs_root_iidSourceLaw {d n : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P) (iStar : Fin d) :
    (iidSourceLaw P n).map (termObs iStar) = PMF.uniformFintype (Fin n → ZMod 2) := by
  have h := congrArg (fun q ↦ q.map Prod.fst) (map_iidSourceLaw_rootDiff (n := n) hd hM iStar)
  rwa [PMF.map_comp, pmf_prod_map_fst] at h
/-- **Root-difference independence**: under `(iidSourceLaw P n).toMeasure`, the root block
`termObs iStar` is independent of `(termObs i - termObs iStar)_{i ≠ i*}`. -/
theorem indepFun_root_diffTuple {d n : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P) (iStar : Fin d) :
    termObs iStar ⟂ᵢ[(iidSourceLaw P n).toMeasure]
      (fun (ω : Fin n → Fin d → ZMod 2) (i : {i : Fin d // i ≠ iStar}) ↦
        termObs i.1 ω - termObs iStar ω) := by
  have h1 := indepFun_of_map_prod_eq_pmf_prod (U := termObs (X := fun _ ↦ ZMod 2) iStar)
    (V := fun (ω : Fin n → Fin d → ZMod 2) t (i : {i : Fin d // i ≠ iStar}) ↦ ω t i.1 - ω t iStar)
    Measurable.of_discrete Measurable.of_discrete (by
      rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
      exact congrArg PMF.toMeasure (map_iidSourceLaw_rootDiff (n := n) hd hM iStar))
  rw [show (fun (ω : Fin n → Fin d → ZMod 2) (i : {i : Fin d // i ≠ iStar}) ↦
      termObs i.1 ω - termObs iStar ω) =
      (fun (g : Fin n → {i : Fin d // i ≠ iStar} → ZMod 2) i t ↦ g t i) ∘
        (fun ω t i ↦ ω t i.1 - ω t iStar) from by ext ω i t; simp [termObs_apply]]
  exact h1.comp measurable_id Measurable.of_discrete
/-- Along any edge `(u, v)` of `T`, `termObs v - termObs u` follows `bscNoiseProb`. -/
theorem map_sub_iidSourceLaw_eq_bscNoiseProb {d n : ℕ} {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P) {u v : Fin d} (hadj : T.Adj u v)
    (w : Fin n → ZMod 2) :
    ((iidSourceLaw P n).map (fun ω : Fin n → Fin d → ZMod 2 ↦
      termObs v ω - termObs u ω)) w =
      ENNReal.ofReal (bscNoiseProb (Fin n) (pEdge u v) w) := by
  classical
  obtain ⟨hp0, hp1, _, hpair⟩ := (isModelThreeSource_iff.mp hM).2.2 hadj
  have hsingle (a : ZMod 2) : (P.map fun x ↦ x v - x u) a =
      ENNReal.ofReal (if a = 0 then 1 - pEdge u v else pEdge u v) := by
    rw [show P.map (fun x : Fin d → ZMod 2 ↦ x v - x u) =
        (P.map fun x ↦ (x u, x v)).map fun q : ZMod 2 × ZMod 2 ↦ q.2 - q.1 by
      rw [PMF.map_comp]; rfl, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have h0m1 : (0 : ZMod 2) - 1 = 1 := by decide
    have h1m0 : (1 : ZMod 2) - 0 = 1 := by decide
    rcases zmod2_cases a with rfl | rfl <;>
      simp only [zmod2_sum, hpair, sub_self, h0m1, h1m0, ↓reduceIte, h01, h01.symm,
        add_zero, zero_add] <;> rw [← ENNReal.ofReal_add (by linarith) (by linarith)] <;>
      [congr 1; congr 1] <;> ring
  rw [iidSourceLaw_def, show (fun ω : Fin n → Fin d → ZMod 2 ↦ termObs v ω - termObs u ω) =
      fun ω t ↦ (fun x : Fin d → ZMod 2 ↦ x v - x u) (ω t) from by ext ω t; simp [termObs_apply],
    pmf_pi_map_comp (fun _ : Fin n ↦ P) (fun x : Fin d → ZMod 2 ↦ x v - x u), PMF.pi_apply]
  simp_rw [hsingle]
  rw [← ENNReal.ofReal_prod_of_nonneg fun t _ ↦ by split_ifs <;> linarith, bscNoiseProb_eq_prod]
end RootDiffAndEdge

/-! ### 5. Successive Maximum-Likelihood Path Estimation and Proposition 2 -/
section SuccessiveML
/-- Maximum crossover probability $\max_{(i,j) \in E(T)} p_{(i,j)}$ over the edges of `T`. -/
def maxEdgeProb {d : ℕ} (T : SimpleGraph (Fin d)) (pEdge : Fin d → Fin d → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ i j : Fin d, T.Adj i j ∧ r = pEdge i j}
private lemma edgeProbSet_finite_nonempty {d : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)}
    (hT : T.IsTree) (pEdge : Fin d → Fin d → ℝ) :
    {r : ℝ | ∃ i j : Fin d, T.Adj i j ∧ r = pEdge i j}.Finite ∧
      {r : ℝ | ∃ i j : Fin d, T.Adj i j ∧ r = pEdge i j}.Nonempty := by
  refine ⟨(Set.finite_univ.image fun p : Fin d × Fin d ↦ pEdge p.1 p.2).subset
    fun _ ⟨i, j, _, h⟩ ↦ ⟨(i, j), Set.mem_univ _, h.symm⟩, ?_⟩
  obtain ⟨p⟩ := hT.connected ⟨0, by omega⟩ ⟨1, by omega⟩
  cases p with | @cons _ w _ hadj _ => exact ⟨pEdge ⟨0, by omega⟩ w, ⟨0, by omega⟩, w, hadj, rfl⟩
/-- Every edge probability `pEdge i j` on an edge of `T` is at most `maxEdgeProb`. -/
theorem le_maxEdgeProb {d : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)} (hT : T.IsTree)
    {pEdge : Fin d → Fin d → ℝ} {i j : Fin d} (hadj : T.Adj i j) :
    pEdge i j ≤ maxEdgeProb T pEdge :=
  le_csSup (edgeProbSet_finite_nonempty hd hT pEdge).1.bddAbove ⟨i, j, hadj, rfl⟩
/-- `maxEdgeProb` is attained at some directed edge `(i, j)` of `T`. -/
theorem exists_edge_eq_maxEdgeProb {d : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)}
    (hT : T.IsTree) (pEdge : Fin d → Fin d → ℝ) :
    ∃ i j : Fin d, T.Adj i j ∧ pEdge i j = maxEdgeProb T pEdge := by
  obtain ⟨hfin, hne⟩ := edgeProbSet_finite_nonempty hd hT pEdge
  obtain ⟨i, j, hadj, hmem⟩ := hfin.isCompact.sSup_mem hne; exact ⟨i, j, hadj, hmem.symm⟩
/-- Under edge probabilities in `(0, 1 / 2)`, `maxEdgeProb` lies in `(0, 1 / 2)`. -/
theorem maxEdgeProb_mem_Ioo {d : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)} (hT : T.IsTree)
    {pEdge : Fin d → Fin d → ℝ}
    (hp : ∀ ⦃i j : Fin d⦄, T.Adj i j → 0 < pEdge i j ∧ pEdge i j < 1 / 2) :
    0 < maxEdgeProb T pEdge ∧ maxEdgeProb T pEdge < 1 / 2 :=
  let ⟨_, _, hadj, heq⟩ := exists_edge_eq_maxEdgeProb hd hT pEdge; heq ▸ hp hadj
private lemma map_coord_modelThree {d : ℕ} {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P) {i j : Fin d} (hadj : T.Adj i j) :
    P.map (fun x : Fin d → ZMod 2 ↦ x i) = PMF.uniformFintype (ZMod 2) := by
  obtain ⟨hp0, hp1, _, hpair⟩ := (isModelThreeSource_iff.mp hM).2.2 hadj
  ext a
  rw [show P.map (fun x : Fin d → ZMod 2 ↦ x i) =
      (P.map fun x ↦ (x i, x j)).map Prod.fst by rw [PMF.map_comp]; rfl,
    pmf_map_fst_apply_zmod2, hpair a 0, hpair a 1, PMF.uniformFintype_apply, ZMod.card,
    Nat.cast_ofNat, half_eq_ofReal]
  rcases zmod2_cases a with rfl | rfl <;> simp only [↓reduceIte,
    show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide] <;>
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)] <;> congr 1 <;> ring
/-- **Single-letter edge mutual information**: along any edge `(i, j)` of a Model 3 source `P`,
$I_2(X_i \wedge X_j) = 1 - h(p_{(i,j)})$. -/
theorem bitMutualInfoRV_modelThree_edge {d : ℕ} {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P) {i j : Fin d} (hadj : T.Adj i j) :
    bitMutualInfoRV (fun x ↦ x i) (fun x ↦ x j) P.toMeasure =
      1 - bitBinaryEntropy (pEdge i j) := by
  obtain ⟨hp0, hp1, _, hpair⟩ := (isModelThreeSource_iff.mp hM).2.2 hadj
  have htr (a b : ZMod 2) : ((P.map fun x : Fin d → ZMod 2 ↦ (x i, x j)) (a, b)).toReal =
      if a = b then (2⁻¹ : ℝ) * (1 - pEdge i j) else (2⁻¹ : ℝ) * pEdge i j := by
    rw [hpair a b, ENNReal.toReal_ofReal (by split_ifs <;> linarith)]
    split_ifs <;> ring
  have hjoint : bitEntropyRV (fun x : Fin d → ZMod 2 ↦ (x i, x j)) P.toMeasure =
      1 + bitBinaryEntropy (pEdge i j) := by
    rw [bitEntropyRV_pmf_map _ Measurable.of_discrete, pmfBitEntropy_eq_div_log_two,
      pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    simp only [zmod2_sum, htr, ↓reduceIte, show (0 : ZMod 2) ≠ 1 by decide,
      show (1 : ZMod 2) ≠ 0 by decide, Real.negMulLog_mul (2⁻¹ : ℝ) (1 - pEdge i j),
      Real.negMulLog_mul (2⁻¹ : ℝ) (pEdge i j),
      show Real.negMulLog (2⁻¹ : ℝ) = 2⁻¹ * Real.log 2 by rw [Real.negMulLog, Real.log_inv]; ring,
      bitBinaryEntropy_def, Real.qaryEntropyBase_def, Real.qaryEntropy_two, Nat.cast_ofNat,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    field_simp [(Real.log_pos one_lt_two).ne']; ring
  rw [bitMutualInfoRV_eq_add_sub_joint Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable,
    bitEntropyRV_pmf_map _ Measurable.of_discrete, map_coord_modelThree hM hadj,
    pmfBitEntropy_uniformFintype,
    bitEntropyRV_pmf_map _ Measurable.of_discrete, map_coord_modelThree hM hadj.symm,
    pmfBitEntropy_uniformFintype, hjoint, ZMod.card, Nat.cast_ofNat,
    Real.logb_self_eq_one (by norm_num)]
  ring
/-- **Single-letter SK capacity of Model 3 (`paper-final.tex:734-740`)**: there exists an edge
`(iStar, jStar)` attaining `pEdge iStar jStar = maxEdgeProb T pEdge` and
$I_2(X_{i^*} \wedge X_{j^*}) = 1 - h(p_{\max})$. -/
theorem bitMutualInfoRV_modelThree_maxEdge {d : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P) :
    ∃ iStar jStar : Fin d, T.Adj iStar jStar ∧ pEdge iStar jStar = maxEdgeProb T pEdge ∧
      bitMutualInfoRV (fun x ↦ x iStar) (fun x ↦ x jStar) P.toMeasure =
        1 - bitBinaryEntropy (maxEdgeProb T pEdge) := by
  obtain ⟨iStar, jStar, hadj, hp⟩ :=
    exists_edge_eq_maxEdgeProb hd (isTree_of_modelThreeSource hM) pEdge
  exact ⟨iStar, jStar, hadj, hp, (bitMutualInfoRV_modelThree_edge hM hadj).trans (by rw [hp])⟩
/-- Canonical minimum-weight coset-leader decoder $f_{\mathbf{P}}(s)$ selecting the
weight-then-lexicographic coset leader of `{v | P *ᵥ v = s}`. -/
def syndromeCosetLeader {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2))
    (s : Fin m → ZMod 2) : Fin n → ZMod 2 := by
  classical
  exact if hs : s ∈ LinearMap.range P.mulVecLin then lexCosetLeader P.checkedBy
    (P.isParityCheckMatrix_checkedBy.syndromeQuotientEquiv.symm ⟨s, hs⟩) else 0
/-- Evaluation of `syndromeCosetLeader` on a realized syndrome `P *ᵥ v`. -/
@[simp] theorem syndromeCosetLeader_mulVec {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) :
    syndromeCosetLeader P (P *ᵥ v) = lexCosetLeader P.checkedBy (Submodule.Quotient.mk v) := by
  classical
  simp only [syndromeCosetLeader, show P *ᵥ v ∈ LinearMap.range P.mulVecLin from ⟨v, rfl⟩,
    ↓reduceDIte]; congr 1
  apply P.isParityCheckMatrix_checkedBy.syndromeQuotientEquiv.injective; apply Subtype.ext
  rw [LinearEquiv.apply_symm_apply, LinearCode.IsParityCheckMatrix.coe_syndromeQuotientEquiv_mk]
private lemma range_mulVecLin_eq_top {m n : ℕ} {P : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hP : P.rank = m) : LinearMap.range P.mulVecLin = ⊤ :=
  Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi, Fintype.card_fin, ← Matrix.rank, hP])
/-- For full-rank `P`, `syndromeCosetLeader P s` has exact syndrome `s`. -/
@[simp] theorem mulVec_syndromeCosetLeader {m n : ℕ} {P : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hP : P.rank = m) (s : Fin m → ZMod 2) : P *ᵥ syndromeCosetLeader P s = s := by
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp (range_mulVecLin_eq_top hP ▸ Submodule.mem_top : s ∈ _)
  change P *ᵥ v = s at hv; subst hv; rw [syndromeCosetLeader_mulVec]
  simpa [Matrix.mulVec_sub, sub_eq_zero] using Matrix.mem_checkedBy_iff.mp
    ((Submodule.Quotient.eq P.checkedBy).mp (mk_lexCosetLeader P.checkedBy _))
/-- For full-rank `P`, `syndromeCosetLeader P s` is a coset leader of `P.checkedBy`. -/
theorem isCosetLeader_syndromeCosetLeader {m n : ℕ} {P : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hP : P.rank = m) (s : Fin m → ZMod 2) :
    P.checkedBy.IsCosetLeader (syndromeCosetLeader P s) := by
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp (range_mulVecLin_eq_top hP ▸ Submodule.mem_top : s ∈ _)
  change P *ᵥ v = s at hv; subst hv; rw [syndromeCosetLeader_mulVec]
  exact isCosetLeader_lexCosetLeader _ _
/-- Successive ML estimator along a walk `p : T.Walk u v` using broadcast syndromes `syn`. -/
def walkEstimate {V σ ι : Type*} {T : SimpleGraph V} [Fintype ι]
    (dec : (σ → ZMod 2) → (ι → ZMod 2)) (syn : V → (σ → ZMod 2)) :
    ∀ {u v : V}, T.Walk u v → (ι → ZMod 2) → (ι → ZMod 2)
  | _, _, .nil, x => x
  | u, _, .cons (v := w) _ q, x => walkEstimate dec syn q (x + dec (syn w - syn u))
/-- Base case of `walkEstimate` on `.nil`. -/
@[simp] theorem walkEstimate_nil {V σ ι : Type*} {T : SimpleGraph V} [Fintype ι]
    (dec : (σ → ZMod 2) → (ι → ZMod 2)) (syn : V → (σ → ZMod 2)) (u : V) (x : ι → ZMod 2) :
    walkEstimate dec syn (.nil : T.Walk u u) x = x := by rw [walkEstimate]
/-- Step case of `walkEstimate` on `.cons`. -/
@[simp] theorem walkEstimate_cons {V σ ι : Type*} {T : SimpleGraph V} [Fintype ι]
    (dec : (σ → ZMod 2) → (ι → ZMod 2)) (syn : V → (σ → ZMod 2)) {u w v : V}
    (hadj : T.Adj u w) (q : T.Walk w v) (x : ι → ZMod 2) :
    walkEstimate dec syn (.cons hadj q) x = walkEstimate dec syn q (x + dec (syn w - syn u)) := by
  rw [walkEstimate]
/-- Successive ML path estimator along `treePath hT i j`, starting from `x` at terminal `i`. -/
def pathEstimate {V σ ι : Type*} {T : SimpleGraph V} (hT : T.IsTree) [Fintype ι]
    (dec : (σ → ZMod 2) → (ι → ZMod 2)) (syn : V → (σ → ZMod 2)) (i j : V)
    (x : ι → ZMod 2) : ι → ZMod 2 := walkEstimate dec syn (treePath hT i j) x
/-- Definitional unfolding of `pathEstimate`. -/
lemma pathEstimate_def {V σ ι : Type*} {T : SimpleGraph V} (hT : T.IsTree) [Fintype ι]
    (dec : (σ → ZMod 2) → (ι → ZMod 2)) (syn : V → (σ → ZMod 2)) (i j : V) :
    pathEstimate hT dec syn i j = walkEstimate dec syn (treePath hT i j) := by
  funext _; rw [pathEstimate]
/-- At `j = i`, `pathEstimate` returns the input vector `x` unchanged. -/
@[simp] theorem pathEstimate_self {V σ ι : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    [Fintype ι] (dec : (σ → ZMod 2) → (ι → ZMod 2)) (syn : V → (σ → ZMod 2)) (i : V)
    (x : ι → ZMod 2) : pathEstimate hT dec syn i i x = x := by
  rw [pathEstimate_def, treePath_self, walkEstimate_nil]
private lemma walkEstimate_eq_of_forall_darts {V σ ι : Type*} {T : SimpleGraph V} [Fintype ι]
    (dec : (σ → ZMod 2) → (ι → ZMod 2)) (syn : V → (σ → ZMod 2)) (X : V → (ι → ZMod 2)) :
    ∀ {u v : V} (p : T.Walk u v),
      (∀ d0 ∈ p.darts, dec (syn d0.snd - syn d0.fst) = X d0.snd - X d0.fst) →
      walkEstimate dec syn p (X u) = X v
  | _, _, .nil, _ => by rw [walkEstimate_nil]
  | u, _, .cons (v := w) hadj q, h => by
    rw [walkEstimate_cons, h ⟨(u, w), hadj⟩ (by simp), add_sub_cancel]
    exact walkEstimate_eq_of_forall_darts dec syn X q fun d0 hd0' ↦ h d0 (by simp [hd0'])
private lemma edge_cosetLeader_error_lt {d m n : ℕ} {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P₀ : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P₀) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2))
    {pMax η : ℝ} (hpMax_le : pMax ≤ 1) (hle_max : ∀ ⦃u v : Fin d⦄, T.Adj u v → pEdge u v ≤ pMax)
    (hdec : ∀ dec : ((Fin n → ZMod 2) ⧸ Pmat.checkedBy) → (Fin n → ZMod 2),
      (∀ u, Submodule.Quotient.mk (dec u) = u ∧ Pmat.checkedBy.IsCosetLeader (dec u)) →
        ∑ v : Fin n → ZMod 2, (if dec (Submodule.Quotient.mk v) ≠ v then
          pMax ^ hammingNorm v * (1 - pMax) ^ (n - hammingNorm v) else 0) <
          (2 : ℝ) ^ (-(n : ℝ) * η)) {u v : Fin d} (hadj : T.Adj u v) :
    (iidSourceLaw P₀ n).toMeasure.real {ω : Fin n → Fin d → ZMod 2 |
      syndromeCosetLeader Pmat (Pmat *ᵥ termObs v ω - Pmat *ᵥ termObs u ω) ≠
        termObs v ω - termObs u ω} < (2 : ℝ) ^ (-(n : ℝ) * η) := by
  classical
  have ⟨hp0, hp1, _⟩ := (isModelThreeSource_iff.mp hM).2.2 hadj
  let dec := lexCosetLeader Pmat.checkedBy
  let V : (Fin n → Fin d → ZMod 2) → (Fin n → ZMod 2) := fun ω ↦ termObs v ω - termObs u ω
  let S : Set (Fin n → ZMod 2) := {e | dec (Submodule.Quotient.mk e) ≠ e}
  let hsec : ∀ c, Submodule.Quotient.mk (dec c) = c ∧ Pmat.checkedBy.IsCosetLeader (dec c) :=
    fun c ↦ ⟨mk_lexCosetLeader _ c, isCosetLeader_lexCosetLeader _ c⟩
  rw [show {ω : Fin n → Fin d → ZMod 2 | syndromeCosetLeader Pmat
      (Pmat *ᵥ termObs v ω - Pmat *ᵥ termObs u ω) ≠ termObs v ω - termObs u ω} = V ⁻¹' S by
      ext ω; simp [S, dec, V, ← Matrix.mulVec_sub],
    Measure.real_def, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    PMF.toMeasure_map V _ Measurable.of_discrete, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun a _ ↦
      ne_top_of_le_ne_top (PMF.apply_ne_top _ a) (Set.indicator_le_self _ _ a)]
  have hsum : ∑ e : Fin n → ZMod 2, (S.indicator (⇑((iidSourceLaw P₀ n).map V)) e).toReal =
      ∑ e : Fin n → ZMod 2, if dec (Submodule.Quotient.mk e) ≠ e then
        bscNoiseProb (Fin n) (pEdge u v) e else 0 := Finset.sum_congr rfl fun e _ ↦ by
    by_cases he : e ∈ S <;> split_ifs with h
    · rw [Set.indicator_of_mem he, map_sub_iidSourceLaw_eq_bscNoiseProb hM hadj e,
        ENNReal.toReal_ofReal (bscNoiseProb_nonneg ⟨hp0.le, by linarith⟩ e)]
    · exact absurd he h
    · exact absurd h he
    · simp [he]
  rw [hsum, bscCosetDecodingError_eq_sum_of_section Pmat.checkedBy (pEdge u v) dec hsec]
  have hcoset := bscCosetDecodingError_eq_sum_of_section Pmat.checkedBy pMax dec hsec
  simp_rw [bscNoiseProb_def, Fintype.card_fin] at hcoset
  linarith [bscCosetDecodingError_mono Pmat.checkedBy hp0.le hpMax_le (hle_max hadj),
    hdec dec hsec]
/-- **Proposition 2 (Ye–Narayan, eq. 21)**: for any `ε > 0`, there exist `η > 0` and `N₀` such
that for every `n ≥ N₀`, there is a full-rank parity-check matrix `Pmat ∈ F₂^{m × n}` with
`m < n * (h(p_max) + ε)` whose successive coset-leader path estimator along the unique path
from `i` to `iStar` achieves `Pr{xhat_i(iStar) ≠ X_{iStar}} < d * 2^(-n * η)`. -/
theorem prop2_successive_ml_error_lt {d : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P₀ : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (m : ℕ) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)), m < n ∧ Pmat.rank = m ∧
        (m : ℝ) < (n : ℝ) * (bitBinaryEntropy (maxEdgeProb T pEdge) + ε) ∧
        ∀ (i iStar : Fin d),
          let Pₙ := (iidSourceLaw P₀ n).toMeasure
          Pₙ.real {ω : Fin n → Fin d → ZMod 2 |
            pathEstimate (isTree_of_modelThreeSource hM) (syndromeCosetLeader Pmat)
              (fun j ↦ Pmat *ᵥ termObs j ω) i iStar (termObs i ω) ≠ termObs iStar ω} <
              (d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * η) ∧
          1 - (d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * η) <
            Pₙ.real {ω : Fin n → Fin d → ZMod 2 |
              pathEstimate (isTree_of_modelThreeSource hM) (syndromeCosetLeader Pmat)
                (fun j ↦ Pmat *ᵥ termObs j ω) i iStar (termObs i ω) = termObs iStar ω} := by
  classical
  have hT := isTree_of_modelThreeSource hM; have hpe := (isModelThreeSource_iff.mp hM).2.2
  obtain ⟨hp0, hp1⟩ := maxEdgeProb_mem_Ioo hd hT fun _ _ h ↦ ⟨(hpe h).1, (hpe h).2.1⟩
  obtain ⟨η, hη_pos, N₀, hN₀⟩ := exists_parityCheckMatrix_bscCosetLeader_error_lt hp0 hp1 hε
  refine ⟨η, hη_pos, N₀, fun n hn ↦ ?_⟩
  obtain ⟨m, Pmat, hm_lt, hrank, hm_rate, hdec⟩ := hN₀ n hn
  rw [← bitBinaryEntropy_def] at hm_rate
  refine ⟨m, Pmat, hm_lt, hrank, hm_rate, fun i iStar ↦ ?_⟩
  let Pₙ := (iidSourceLaw P₀ n).toMeasure
  have _ : IsProbabilityMeasure Pₙ := PMF.toMeasure.isProbabilityMeasure _
  let p := treePath hT i iStar; let est ω := pathEstimate hT (syndromeCosetLeader Pmat)
    (fun j ↦ Pmat *ᵥ termObs j ω) i iStar (termObs i ω)
  let errSet : Set (Fin n → Fin d → ZMod 2) := {ω | est ω ≠ termObs iStar ω}
  have hsub : errSet ⊆ ⋃ d0 ∈ p.darts.toFinset, {ω : Fin n → Fin d → ZMod 2 |
      syndromeCosetLeader Pmat (Pmat *ᵥ termObs d0.snd ω - Pmat *ᵥ termObs d0.fst ω) ≠
        termObs d0.snd ω - termObs d0.fst ω} := fun ω hne ↦ by
    by_contra hmem; simp only [Set.mem_iUnion, List.mem_toFinset, Set.mem_ofPred_eq,
      ne_eq, not_exists, not_not] at hmem
    exact hne (walkEstimate_eq_of_forall_darts _ _ (fun v ↦ termObs v ω) p hmem)
  have hdart_lt : p.darts.toFinset.card < d := by
    have := List.toFinset_card_le p.darts; have := p.length_darts; have := p.length_support
    have h4 : p.support.length ≤ Fintype.card (Fin d) :=
      (treePath_isPath hT i iStar).support_nodup.length_le_card
    rw [Fintype.card_fin] at h4; omega
  have herr_lt : Pₙ.real errSet < (d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * η) :=
    ((measureReal_mono hsub (measure_ne_top Pₙ _)).trans
      (MeasureTheory.measureReal_biUnion_finset_le p.darts.toFinset _)).trans_lt <|
      ((by simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul p.darts.toFinset _ _ fun d0 _ ↦
        (edge_cosetLeader_error_lt hM Pmat (by linarith) (fun _ _ h ↦ le_maxEdgeProb hd hT h)
          hdec d0.adj).le :
        _ ≤ (p.darts.toFinset.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * η))).trans_lt
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hdart_lt) (by positivity))
  refine ⟨herr_lt, ?_⟩
  rw [show {ω | est ω = termObs iStar ω} = errSetᶜ by ext _; simp [errSet],
    measureReal_compl MeasurableSet.of_discrete, probReal_univ]; linarith
/-- Joint agreement across all `d` terminals: `Pr{∀ i, xhat_i(iStar) = X_{iStar}} > 1 - 2^(-n*η')`
for `η' = η / 2` and all sufficiently large `n`. -/
theorem prop2_all_terminals_agree_gt {d : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P₀ : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ η' > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (m : ℕ) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)), m < n ∧ Pmat.rank = m ∧
        (m : ℝ) < (n : ℝ) * (bitBinaryEntropy (maxEdgeProb T pEdge) + ε) ∧
        ∀ iStar : Fin d,
          let Pₙ := (iidSourceLaw P₀ n).toMeasure
          1 - (2 : ℝ) ^ (-(n : ℝ) * η') <
            Pₙ.real {ω : Fin n → Fin d → ZMod 2 | ∀ i : Fin d,
              pathEstimate (isTree_of_modelThreeSource hM) (syndromeCosetLeader Pmat)
                (fun j ↦ Pmat *ᵥ termObs j ω) i iStar (termObs i ω) = termObs iStar ω} := by
  classical
  obtain ⟨η, hη_pos, N₀, hN₀⟩ := prop2_successive_ml_error_lt hd hM hε
  obtain ⟨N₁, hN₁⟩ := (tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num)
    (by linarith) : (1 : ℝ) < (2 : ℝ) ^ (η / 2))).eventually_ge_atTop
    ((d : ℝ) ^ 2) |>.exists_forall_of_atTop
  refine ⟨η / 2, by linarith, max N₀ N₁, fun n hn ↦ ?_⟩
  obtain ⟨m, Pmat, hm_lt, hrank, hm_rate, hbound⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
  refine ⟨m, Pmat, hm_lt, hrank, hm_rate, fun iStar ↦ ?_⟩
  intro Pₙ; have _ : IsProbabilityMeasure Pₙ := PMF.toMeasure.isProbabilityMeasure _
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let est (i : Fin d) ω := pathEstimate (isTree_of_modelThreeSource hM) (syndromeCosetLeader Pmat)
    (fun j ↦ Pmat *ᵥ termObs j ω) i iStar (termObs i ω)
  let bad : Set (Fin n → Fin d → ZMod 2) := {ω | ¬ ∀ i : Fin d, est i ω = termObs iStar ω}
  have hd2_le : (d : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((n : ℝ) * (η / 2)) := by
    have hpow := hN₁ n (le_trans (le_max_right _ _) hn)
    rwa [← Real.rpow_natCast ((2 : ℝ) ^ (η / 2)), ← Real.rpow_mul (by norm_num),
      mul_comm (η / 2)] at hpow
  have herr_all : Pₙ.real bad < (2 : ℝ) ^ (-(n : ℝ) * (η / 2)) := calc
    Pₙ.real bad ≤ ∑ i : Fin d, Pₙ.real {ω | est i ω ≠ termObs iStar ω} :=
      (measureReal_mono (fun ω hω ↦ let ⟨i, hi⟩ := not_forall.mp hω
        Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩) (measure_ne_top Pₙ _)).trans
        (MeasureTheory.measureReal_biUnion_finset_le Finset.univ _)
    _ < ∑ _i : Fin d, (d : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * η) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ (hbound i iStar).1
    _ = (d : ℝ) ^ 2 * (2 : ℝ) ^ (-(n : ℝ) * η) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * (η / 2)) * (2 : ℝ) ^ (-(n : ℝ) * η) :=
      mul_le_mul_of_nonneg_right hd2_le (by positivity)
    _ = (2 : ℝ) ^ (-(n : ℝ) * (η / 2)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  rw [show {ω | ∀ i : Fin d, est i ω = termObs iStar ω} = badᶜ by ext _; simp [bad],
    measureReal_compl MeasurableSet.of_discrete, probReal_univ]; linarith
end SuccessiveML

/-! ### 6. Standard Array Keys, Theorem 3, and Strong SK Achievability -/
section Theorem3AndAchievability
private lemma logb_card_fin_pow (k : ℕ) : Real.logb 2 (Fintype.card (Fin (2 ^ k))) = k := by
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one]
/-- Codeword enumeration `P.checkedBy ≃ Fin (2 ^ (n - m))` for full-rank `P`. -/
def treeCodewordEnum {m n : ℕ} (P : Matrix (Fin m) (Fin n) (ZMod 2)) (hP : P.rank = m) :
    P.checkedBy ≃ Fin (2 ^ (n - m)) := by
  classical
  have _ := Fintype.ofFinite P.checkedBy
  exact Fintype.equivFinOfCardEq (by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := P.checkedBy), ZMod.card,
      Matrix.finrank_checkedBy, Fintype.card_fin, hP])
/-- Standard-array bijection `(s, j) ↦ syndromeCosetLeader P s + (enumC.symm j : Fin n → ZMod 2)`
for full-rank `P`. -/
def treeArrayEquiv {m n : ℕ} {P : Matrix (Fin m) (Fin n) (ZMod 2)} (hP : P.rank = m)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) :
    (Fin m → ZMod 2) × Fin (2 ^ (n - m)) ≃ (Fin n → ZMod 2) where
  toFun p := syndromeCosetLeader P p.1 + (enumC.symm p.2 : Fin n → ZMod 2)
  invFun x := (P *ᵥ x, enumC ⟨x - syndromeCosetLeader P (P *ᵥ x), Matrix.mem_checkedBy_iff.mpr
    (by rw [Matrix.mulVec_sub, mulVec_syndromeCosetLeader hP, sub_self])⟩)
  left_inv p := by
    have hm : P *ᵥ (syndromeCosetLeader P p.1 + (enumC.symm p.2 : Fin n → ZMod 2)) = p.1 := by
      rw [Matrix.mulVec_add, mulVec_syndromeCosetLeader hP,
        Matrix.mem_checkedBy_iff.mp (enumC.symm p.2).2, add_zero]
    exact Prod.ext hm (enumC.eq_symm_apply.mp (Subtype.ext (by
      dsimp only; rw [hm, add_sub_cancel_left])))
  right_inv x := by simp
/-- Forward evaluation of `treeArrayEquiv`. -/
@[simp] theorem treeArrayEquiv_apply {m n : ℕ} {P : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hP : P.rank = m) (enumC : P.checkedBy ≃ Fin (2 ^ (n - m)))
    (p : (Fin m → ZMod 2) × Fin (2 ^ (n - m))) :
    treeArrayEquiv hP enumC p =
      syndromeCosetLeader P p.1 + (enumC.symm p.2 : Fin n → ZMod 2) := by
  rw [treeArrayEquiv]; rfl
/-- First coordinate of `(treeArrayEquiv hP enumC).symm x` equals the syndrome `P *ᵥ x`. -/
@[simp] theorem fst_treeArrayEquiv_symm {m n : ℕ} {P : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hP : P.rank = m) (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) (x : Fin n → ZMod 2) :
    ((treeArrayEquiv hP enumC).symm x).1 = P *ᵥ x := by rw [treeArrayEquiv]; rfl
/-- Standard-array column index assigned to `x : Fin n → ZMod 2`. -/
def treeArrayCol {m n : ℕ} {P : Matrix (Fin m) (Fin n) (ZMod 2)} (hP : P.rank = m)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) (x : Fin n → ZMod 2) : Fin (2 ^ (n - m)) :=
  ((treeArrayEquiv hP enumC).symm x).2
/-- Definitional unfolding of `treeArrayCol`. -/
lemma treeArrayCol_def {m n : ℕ} {P : Matrix (Fin m) (Fin n) (ZMod 2)} (hP : P.rank = m)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) :
    treeArrayCol hP enumC = fun x ↦ ((treeArrayEquiv hP enumC).symm x).2 := by
  funext _; rw [treeArrayCol]
/-- Pointwise evaluation of `treeArrayCol`. -/
@[simp] theorem treeArrayCol_apply {m n : ℕ} {P : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hP : P.rank = m) (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) (x : Fin n → ZMod 2) :
    treeArrayCol hP enumC x = ((treeArrayEquiv hP enumC).symm x).2 := by rw [treeArrayCol]
/-- Terminal `i`'s secret key `K_i` in Model 3: standard-array column index of its successive
ML path estimate `pathEstimate` of `X_{iStar}`. -/
def modelThreeKey {d m n : ℕ} {T : SimpleGraph (Fin d)} (hT : T.IsTree)
    {P : Matrix (Fin m) (Fin n) (ZMod 2)} (hP : P.rank = m)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) (iStar i : Fin d)
    (ω : Fin n → Fin d → ZMod 2) : Fin (2 ^ (n - m)) :=
  treeArrayCol hP enumC (pathEstimate hT (syndromeCosetLeader P)
    (fun j ↦ P *ᵥ termObs j ω) i iStar (termObs i ω))
/-- Definitional unfolding of `modelThreeKey`. -/
lemma modelThreeKey_def {d m n : ℕ} {T : SimpleGraph (Fin d)} (hT : T.IsTree)
    {P : Matrix (Fin m) (Fin n) (ZMod 2)} (hP : P.rank = m)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) (iStar i : Fin d) :
    modelThreeKey hT hP enumC iStar i = fun ω ↦ treeArrayCol hP enumC
      (pathEstimate hT (syndromeCosetLeader P) (fun j ↦ P *ᵥ termObs j ω)
        i iStar (termObs i ω)) := by funext _; rw [modelThreeKey]
/-- Pointwise evaluation of `modelThreeKey`. -/
@[simp] theorem modelThreeKey_apply {d m n : ℕ} {T : SimpleGraph (Fin d)} (hT : T.IsTree)
    {P : Matrix (Fin m) (Fin n) (ZMod 2)} (hP : P.rank = m)
    (enumC : P.checkedBy ≃ Fin (2 ^ (n - m))) (iStar i : Fin d)
    (ω : Fin n → Fin d → ZMod 2) :
    modelThreeKey hT hP enumC iStar i ω = treeArrayCol hP enumC
      (pathEstimate hT (syndromeCosetLeader P) (fun j ↦ P *ᵥ termObs j ω)
        i iStar (termObs i ω)) := by rw [modelThreeKey]
private lemma map_equiv_uniformFintype {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    [Nonempty β] (e : α ≃ β) : (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b; rw [pmf_map_equiv_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    Fintype.card_congr e]
private lemma uniformFintype_prod {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    [Nonempty β] : PMF.uniformFintype (α × β) = (PMF.uniformFintype α).prod
      (PMF.uniformFintype β) := by
  ext ⟨_, _⟩; simp only [PMF.uniformFintype_apply, PMF.prod_apply, Fintype.card_prod,
    Nat.cast_mul]; rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]
private lemma modelThreeKey_stats {d m n : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P₀ : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P₀) {Pmat : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hP : Pmat.rank = m) (enumC : Pmat.checkedBy ≃ Fin (2 ^ (n - m))) (iStar : Fin d) :
    let pₙ := iidSourceLaw P₀ n
    let K := modelThreeKey (isTree_of_modelThreeSource hM) hP enumC iStar iStar
    pₙ.map K = PMF.uniformFintype (Fin (2 ^ (n - m))) ∧
      bitEntropyRV K pₙ.toMeasure = Real.logb 2 (Fintype.card (Fin (2 ^ (n - m)))) ∧
      bitMutualInfoRV K (fun ω (j : Fin d) ↦ Pmat *ᵥ termObs j ω) pₙ.toMeasure = 0 := by
  intro pₙ K; let Pₙ := pₙ.toMeasure
  let V : (Fin n → Fin d → ZMod 2) → (Fin m → ZMod 2) := fun ω ↦ Pmat *ᵥ termObs iStar ω
  let W : (Fin n → Fin d → ZMod 2) → ({i : Fin d // i ≠ iStar} → Fin m → ZMod 2) :=
    fun ω i ↦ Pmat *ᵥ (termObs i.1 ω - termObs iStar ω)
  let F : (Fin n → Fin d → ZMod 2) → (Fin d → Fin m → ZMod 2) := fun ω j ↦ Pmat *ᵥ termObs j ω
  have hK_eq : K = treeArrayCol hP enumC ∘ termObs iStar := by
    ext ω; simp [K, modelThreeKey_apply, pathEstimate_self]
  have hjoint : pₙ.map (fun ω ↦ (V ω, K ω)) = (PMF.uniformFintype (Fin m → ZMod 2)).prod
      (PMF.uniformFintype (Fin (2 ^ (n - m)))) := by
    rw [show (fun ω ↦ (V ω, K ω)) = ⇑(treeArrayEquiv hP enumC).symm ∘ termObs iStar by
      ext ω <;> simp [V, hK_eq, treeArrayCol_apply, fst_treeArrayEquiv_symm], ← PMF.map_comp,
      map_termObs_root_iidSourceLaw hd hM iStar, map_equiv_uniformFintype, uniformFintype_prod]
  have hK : pₙ.map K = PMF.uniformFintype (Fin (2 ^ (n - m))) := by
    have h := congrArg (fun q ↦ q.map Prod.snd) hjoint; rwa [PMF.map_comp, pmf_prod_map_snd] at h
  have hKV_ind : K ⟂ᵢ[Pₙ] V := (indepFun_of_map_prod_eq_pmf_prod Measurable.of_discrete
    Measurable.of_discrete (by
      rw [PMF.toMeasure_map _ _ Measurable.of_discrete]
      exact congrArg PMF.toMeasure hjoint)).symm
  have hKVW_ind : (fun ω ↦ (K ω, V ω)) ⟂ᵢ[Pₙ] W := by
    rw [hK_eq]; exact (indepFun_root_diffTuple (n := n) hd hM iStar).comp
      (Measurable.of_discrete : Measurable fun x : Fin n → ZMod 2 ↦
        (treeArrayCol hP enumC x, Pmat *ᵥ x))
      (Measurable.of_discrete : Measurable fun (dT : {i : Fin d // i ≠ iStar} → Fin n → ZMod 2)
        i ↦ Pmat *ᵥ dT i)
  have hF_eq : F = (fun p j ↦ if hj : j = iStar then p.1 else p.1 + p.2 ⟨j, hj⟩) ∘
      fun ω ↦ (V ω, W ω) := by
    ext ω j; by_cases hj : j = iStar
    · subst hj; simp [F, V]
    · simp [F, V, W, dite_eq_right hj, ← Matrix.mulVec_add]
  have hle1 : bitMutualInfoRV K F Pₙ ≤ bitMutualInfoRV K (fun ω ↦ (V ω, W ω)) Pₙ := by
    rw [hF_eq]; exact bitMutualInfoRV_comp_le (f := id) Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable measurable_id Measurable.of_discrete
  have hle2 := bitMutualInfoRV_prod_right_le_add (P := Pₙ) (U := K) (V := V) (W := W)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hKV0 := (bitMutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).mpr hKV_ind
  have hKW0 := (bitMutualInfoRV_eq_zero_iff_indepFun Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable).mpr hKVW_ind
  refine ⟨hK, by rw [bitEntropyRV_pmf_map _ Measurable.of_discrete, hK,
    pmfBitEntropy_uniformFintype], by linarith [bitMutualInfoRV_nonneg K F Pₙ]⟩
/-- **Theorem 3 (Ye–Narayan, eqs. 22–25)**: for every `ε > 0`, there exist `η' > 0` and `N₀`
such that for all `n ≥ N₀`, the standard-array keys `(K_i)_{i ∈ Fin d}` from successive ML
path estimation achieve exponential agreement `Pr{∀ i j, K_i = K_j} > 1 - 2^(-n * η')`,
zero secrecy leakage `I_2(K_{iStar} ∧ F) = 0`, exact uniformity `H_2(K_{iStar}) = log₂ |K|`,
and rate `(1 / n) H_2(K_{iStar}) > 1 - h(p_max) - ε`. -/
theorem theorem_3 {d : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P₀ : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P₀) (iStar : Fin d) {ε : ℝ} (hε : 0 < ε) :
    ∃ η' > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (m : ℕ) (Pmat : Matrix (Fin m) (Fin n) (ZMod 2)) (hP : Pmat.rank = m), m < n ∧
        let enumC := treeCodewordEnum Pmat hP; let Pₙ := (iidSourceLaw P₀ n).toMeasure
        let K := fun i ↦ modelThreeKey (isTree_of_modelThreeSource hM) hP enumC iStar i
        let F : (Fin n → Fin d → ZMod 2) → (Fin d → Fin m → ZMod 2) :=
          fun ω j ↦ Pmat *ᵥ termObs j ω
        1 - (2 : ℝ) ^ (-(n : ℝ) * η') < Pₙ.real {ω | ∀ i j : Fin d, K i ω = K j ω} ∧
          bitMutualInfoRV (K iStar) F Pₙ = 0 ∧
          bitEntropyRV (K iStar) Pₙ = Real.logb 2 (Fintype.card (Fin (2 ^ (n - m)))) ∧
          1 - bitBinaryEntropy (maxEdgeProb T pEdge) - ε <
            bitEntropyRV (K iStar) Pₙ / (n : ℝ) := by
  obtain ⟨η', hη'_pos, N₀, hN₀⟩ := prop2_all_terminals_agree_gt hd hM hε
  refine ⟨η', hη'_pos, N₀, fun n hn ↦ ?_⟩
  obtain ⟨m, Pmat, hm_lt, hrank, _, hagree⟩ := hN₀ n hn
  have hst := modelThreeKey_stats hd hM hrank (treeCodewordEnum Pmat hrank) iStar
  refine ⟨m, Pmat, hrank, hm_lt, ?_, hst.2.2, hst.2.1, ?_⟩
  · let Pₙ := (iidSourceLaw P₀ n).toMeasure
    have _ : IsProbabilityMeasure Pₙ := PMF.toMeasure.isProbabilityMeasure _
    refine (hagree iStar).trans_le (measureReal_mono (fun ω hω i j ↦ ?_) (measure_ne_top Pₙ _))
    simp only [modelThreeKey_apply, hω i, hω j]
  · rw [hst.2.1, logb_card_fin_pow, Nat.cast_sub hm_lt.le,
      lt_div_iff₀ (Nat.cast_pos.mpr (by omega))]; linarith
private def truncateKey {k₁ k₀ : ℕ} (hk : k₁ ≤ k₀) (j : Fin (2 ^ k₀)) : Fin (2 ^ k₁) :=
  (((finProdFinEquiv (m := 2 ^ k₁) (n := 2 ^ (k₀ - k₁))).trans
    (Fin.castOrderIso (by rw [← pow_add, Nat.add_sub_of_le hk])).toEquiv).symm j).1
private lemma iIndepFun_termObs_punit {d n : ℕ} {χ : Fin d → Type*}
    [∀ i, MeasurableSpace (χ i)] (P : Measure (Fin n → ∀ i, χ i)) [IsProbabilityMeasure P] :
    @iIndepFun (Fin n → ∀ i, χ i) (Option (Fin d)) _ (Option.rec (Fin n → ∀ i, χ i)
      fun _ ↦ PUnit) (Option.rec inferInstance fun _ ↦ inferInstance)
      (@Option.rec (Fin d) (fun k ↦ (Fin n → ∀ i, χ i) → Option.rec (Fin n → ∀ i, χ i)
        (fun _ ↦ PUnit) k) (fun ω t i ↦ termObs i ω t) (fun _ _ ↦ PUnit.unit)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
  let f := @Option.rec (Fin d) (fun k ↦ (Fin n → ∀ i, χ i) → Option.rec (Fin n → ∀ i, χ i)
    (fun _ ↦ PUnit) k) (fun ω t i ↦ termObs i ω t) (fun _ _ ↦ PUnit.unit)
  by_cases hemp : ∃ i : Fin d, some i ∈ S ∧ PUnit.unit ∉ sets (some i)
  · obtain ⟨i, hiS, hi0⟩ := hemp
    have he : f (some i) ⁻¹' sets (some i) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ↦ hi0
    rw [Set.eq_empty_of_subset_empty (s := ⋂ k ∈ S, f k ⁻¹' sets k) fun _ h ↦ he ▸
      Set.mem_iInter₂.mp h (some i) hiS, measure_empty, Finset.prod_eq_zero hiS (by simp [he])]
  · push Not at hemp
    have hs {k} (hk : k ∈ S) (hne : k ≠ none) : f k ⁻¹' sets k = Set.univ := match k, hne with
      | some i, _ => Set.eq_univ_iff_forall.mpr fun _ ↦ hemp i hk
    by_cases hn : none ∈ S
    · rw [show (⋂ k ∈ S, f k ⁻¹' sets k) = f none ⁻¹' sets none from Set.Subset.antisymm
          (fun _ h ↦ Set.mem_iInter₂.mp h none hn) fun _ h ↦ Set.mem_iInter₂.mpr fun k hk ↦
            if hne : k = none then hne ▸ h else (hs hk hne).symm ▸ trivial,
        Finset.prod_eq_single_of_mem none hn fun k hk hne ↦ by rw [hs hk hne, measure_univ]]
    · rw [show (⋂ k ∈ S, f k ⁻¹' sets k) = Set.univ from Set.eq_univ_iff_forall.mpr fun _ ↦
          Set.mem_iInter₂.mpr fun k hk ↦ (hs hk fun h ↦ hn (h ▸ hk)).symm ▸ trivial,
        measure_univ, Finset.prod_eq_one fun k hk ↦ by
          rw [hs hk fun h ↦ hn (h ▸ hk), measure_univ]]
private lemma exists_trunc_protocol_of_thm3 {d : ℕ} (hd : 2 ≤ d) {T : SimpleGraph (Fin d)}
    {pEdge : Fin d → Fin d → ℝ} {P₀ : PMF (Fin d → ZMod 2)}
    (hM : IsModelThreeSource T pEdge P₀) (iStar : Fin d) {R η : ℝ} (hR0 : 0 ≤ R)
    {m n : ℕ} (hm : m < n) {Pmat : Matrix (Fin m) (Fin n) (ZMod 2)} (hrank : Pmat.rank = m)
    (enumC : Pmat.checkedBy ≃ Fin (2 ^ (n - m)))
    (hagree : 1 - (2 : ℝ) ^ (-(n : ℝ) * η) ≤ (iidSourceLaw P₀ n).toMeasure.real
      {ω | ∀ i j : Fin d, modelThreeKey (isTree_of_modelThreeSource hM) hrank enumC iStar i ω =
        modelThreeKey (isTree_of_modelThreeSource hM) hrank enumC iStar j ω})
    (hrate : R < bitEntropyRV
      (modelThreeKey (isTree_of_modelThreeSource hM) hrank enumC iStar iStar)
      (iidSourceLaw P₀ n).toMeasure / (n : ℝ)) :
    ∃ KS : (Fin n → Fin d → ZMod 2) → Fin (2 ^ ⌊R * (n : ℝ)⌋₊),
      IsRealizableEpsSK P₀ n ((2 : ℝ) ^ (-(n : ℝ) * η)) (iidSourceLaw P₀ n).toMeasure KS ∧
      bitEntropyRV KS (iidSourceLaw P₀ n).toMeasure = ((⌊R * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
  let hT := isTree_of_modelThreeSource hM; let Pₙ := (iidSourceLaw P₀ n).toMeasure
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hst := modelThreeKey_stats hd hM hrank enumC iStar
  have hkn : ⌊R * (n : ℝ)⌋₊ ≤ n - m := by
    rw [hst.2.1, logb_card_fin_pow, lt_div_iff₀ hn_pos] at hrate
    exact_mod_cast ((Nat.floor_le (mul_nonneg hR0 hn_pos.le)).trans_lt hrate).le
  let eqv := ((finProdFinEquiv (m := 2 ^ ⌊R * (n : ℝ)⌋₊)
    (n := 2 ^ (n - m - ⌊R * (n : ℝ)⌋₊))).trans
    (Fin.castOrderIso (by rw [← pow_add, Nat.add_sub_of_le hkn])).toEquiv).symm
  let KS := truncateKey hkn ∘ modelThreeKey hT hrank enumC iStar iStar
  have hent_KS : bitEntropyRV KS Pₙ = ((⌊R * (n : ℝ)⌋₊ : ℕ) : ℝ) := by
    rw [bitEntropyRV_pmf_map _ Measurable.of_discrete, ← PMF.map_comp, hst.1,
      show truncateKey hkn = Prod.fst ∘ ⇑eqv from rfl, ← PMF.map_comp,
      map_equiv_uniformFintype eqv, uniformFintype_prod, pmf_prod_map_fst,
      pmfBitEntropy_uniformFintype, logb_card_fin_pow]
  let Φ : Fin 1 → Fin d → Type := fun _ _ ↦ (Fin m → ZMod 2)
  let F_tr : (Fin n → Fin d → ZMod 2) → ∀ (t : Fin 1) (i : Fin d), Φ t i :=
    fun ω _ j ↦ Pmat *ᵥ termObs j ω
  refine ⟨KS, ?_, hent_KS⟩; rw [isRealizableEpsSK_def]
  refine ⟨inferInstance, hn1, fun i ↦ termObs i, fun _ ↦ PUnit, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ _ ↦ PUnit.unit, 1,
    Φ, fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance, fun _ _ ↦ inferInstance, F_tr,
    fun i arg ↦ truncateKey hkn (treeArrayCol hrank enumC (pathEstimate hT
      (syndromeCosetLeader Pmat) (fun j ↦ arg.2.2 0 j) i iStar arg.1)),
    Measurable.of_discrete, fun _ ↦ Measurable.of_discrete, Measurable.of_discrete,
    ?_, iIndepFun_termObs_punit Pₙ, ?_, Measurable.of_discrete, ?_⟩
  · rw [show (fun (ω : Fin n → Fin d → ZMod 2) (t : Fin n) (i : Fin d) ↦ termObs i ω t) = id
      from funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ termObs_apply _ _ _, Measure.map_id]
  · rw [isInteractiveTranscript_iff]; exact ⟨fun _ _ arg ↦ Pmat *ᵥ arg.1, fun _ _ _ ↦ rfl⟩
  · rw [isEpsSecretKey_iff]
    refine ⟨inferInstance, hn1, Measurable.of_discrete, Measurable.of_discrete,
      fun _ ↦ Measurable.of_discrete, hagree.trans (measureReal_mono (fun ω hω i ↦ ?_)
        (measure_ne_top _ _)), ?_, ?_⟩
    · simpa only [KS, Function.comp_apply, F_tr, modelThreeKey_apply] using
        congrArg (truncateKey hkn) (hω i iStar)
    · have hle := bitMutualInfoRV_comp_le (P := Pₙ) (f := truncateKey hkn)
        (g := fun (s : Fin d → Fin m → ZMod 2) (_ : Fin 1) j ↦ s j)
        (U := modelThreeKey hT hrank enumC iStar iStar) (V := fun ω j ↦ Pmat *ᵥ termObs j ω)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        Measurable.of_discrete Measurable.of_discrete
      rw [hst.2.2] at hle
      have h0 : bitMutualInfoRV KS F_tr Pₙ = 0 := le_antisymm hle (bitMutualInfoRV_nonneg _ _ _)
      change (1 / (n : ℝ)) * bitMutualInfoRV KS F_tr Pₙ ≤ _; rw [h0, mul_zero]; positivity
    · rw [hent_KS, logb_card_fin_pow]
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * η) by positivity]
/-- Rate `0` is strongly achievable for any Model 3 source `P₀`. -/
theorem isStronglyAchievableSKRate_modelThree_zero {d : ℕ} {P₀ : PMF (Fin d → ZMod 2)} :
    IsStronglyAchievableSKRate P₀ 0 := isStronglyAchievableSKRate_zero P₀
/-- **Strong SK achievability witness for Model 3**: for any Model 3 source `P₀` and any
`0 ≤ R < 1 - h(p_max)`, there exists an explicit 1-round `εₙ`-SK family achieving rate `R`
with exponentially decaying `εₙ ≤ 2 ^ (-n * η)`. -/
theorem stronglyAchievableSKRate_witness_modelThree {d : ℕ} (hd : 2 ≤ d)
    {T : SimpleGraph (Fin d)} {pEdge : Fin d → Fin d → ℝ}
    {P₀ : PMF (Fin d → ZMod 2)} (hM : IsModelThreeSource T pEdge P₀)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1 - bitBinaryEntropy (maxEdgeProb T pEdge)) :
    0 ≤ R ∧
      ∃ (ε : ℕ → ℝ) (η : ℝ) (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n))
        (P : ∀ n, @Measure (Ω n) (mΩ n)) (_ : ∀ n, @IsProbabilityMeasure (Ω n) (mΩ n) (P n))
        (κ : ℕ → Type) (_ : ∀ n, Fintype (κ n)) (_ : ∀ n, Nonempty (κ n))
        (mκ : ∀ n, MeasurableSpace (κ n)) (_ : ∀ n, @DiscreteMeasurableSpace (κ n) (mκ n))
        (KS : ∀ n, Ω n → κ n), 0 < η ∧
        (∀ᶠ n in atTop, @IsRealizableEpsSK d (fun _ ↦ ZMod 2) _ P₀ n (ε n) (Ω n) (κ n)
          (mΩ n) (P n) _ (mκ n) (KS n)) ∧
        (∀ᶠ n in atTop, ε n ≤ (2 : ℝ) ^ (-(n : ℝ) * η)) ∧ Tendsto ε atTop (nhds 0) ∧
        Tendsto (fun n : ℕ ↦ @bitEntropyRV (Ω n) (κ n) (mΩ n) _ (mκ n) (KS n) (P n) / (n : ℝ))
          atTop (nhds R) := by
  let iStar : Fin d := ⟨0, by omega⟩; let Pₙ (n : ℕ) := (iidSourceLaw P₀ n).toMeasure
  obtain ⟨η, hη_pos, N₀, hN₀⟩ := theorem_3 hd hM iStar
    (by linarith : 0 < (1 - bitBinaryEntropy (maxEdgeProb T pEdge) - R) / 2)
  have hex (n : ℕ) (hnN : N₀ ≤ n) : ∃ KS : (Fin n → Fin d → ZMod 2) → Fin (2 ^ ⌊R * (n : ℝ)⌋₊),
      IsRealizableEpsSK P₀ n ((2 : ℝ) ^ (-(n : ℝ) * η)) (Pₙ n) KS ∧
      bitEntropyRV KS (Pₙ n) = ((⌊R * (n : ℝ)⌋₊ : ℕ) : ℝ) :=
    let ⟨_, Pmat, hrank, hm_lt, h1, _, _, h4⟩ := hN₀ n hnN
    exists_trunc_protocol_of_thm3 hd hM iStar hR0 hm_lt hrank (treeCodewordEnum Pmat hrank) h1.le
      (by linarith)
  let KS n := if h : N₀ ≤ n then Classical.choose (hex n h) else fun _ ↦ 0
  have hev : ∀ᶠ n in atTop, IsRealizableEpsSK P₀ n ((2 : ℝ) ^ (-(n : ℝ) * η)) (Pₙ n) (KS n) ∧
      bitEntropyRV (KS n) (Pₙ n) = ((⌊R * (n : ℝ)⌋₊ : ℕ) : ℝ) :=
    (eventually_ge_atTop N₀).mono fun n hn ↦ by
      simpa [KS, hn] using Classical.choose_spec (hex n hn)
  have hinv : Tendsto (fun n : ℕ ↦ R - (1 : ℝ) / (n : ℝ)) atTop (nhds R) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨hR0, fun n ↦ (2 : ℝ) ^ (-(n : ℝ) * η), η, fun n ↦ Fin n → Fin d → ZMod 2,
    fun _ ↦ inferInstance, Pₙ, fun _ ↦ inferInstance, fun n ↦ Fin (2 ^ ⌊R * (n : ℝ)⌋₊),
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    KS, hη_pos, hev.mono fun _ h ↦ h.1, Filter.Eventually.of_forall fun _ ↦ le_rfl,
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg
      (by norm_num) (by linarith) : (2 : ℝ) ^ (-η) < 1)).congr fun n ↦ by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-η)), ← Real.rpow_mul (by norm_num)]; ring_nf, ?_⟩
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun n hn ↦ by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (Nat.cast_pos.mpr hn)]
      linarith [Nat.lt_floor_add_one (R * (n : ℝ))])
    ((eventually_ge_atTop 1).mono fun n hn ↦ (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr
      (Nat.floor_le (by positivity)))).congr' (hev.mono fun n h ↦ by simp [h.2])
/-- Every rate `0 ≤ R < 1 - h(p_max)` is strongly achievable for a Model 3 source `P₀`. -/
theorem isStronglyAchievableSKRate_modelThree {d : ℕ} (hd : 2 ≤ d)
    {T : SimpleGraph (Fin d)} {pEdge : Fin d → Fin d → ℝ}
    {P₀ : PMF (Fin d → ZMod 2)} (hM : IsModelThreeSource T pEdge P₀)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R < 1 - bitBinaryEntropy (maxEdgeProb T pEdge)) :
    IsStronglyAchievableSKRate P₀ R := by
  rw [isStronglyAchievableSKRate_def]
  exact stronglyAchievableSKRate_witness_modelThree hd hM hR0 hR
end Theorem3AndAchievability

end Papers.arxiv_1008_2122
end
