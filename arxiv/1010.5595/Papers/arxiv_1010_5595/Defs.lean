module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof R. Apt, Jonathan A. Zvesper, "The
   Role of Monotonicity in the Epistemic Analysis of Strategic Games", arXiv:1010.5595 (v1),
   https://arxiv.org/abs/1010.5595, DOI: https://doi.org/10.3390/g1040381. Original paper
   copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Correspondence
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Setoid.Partition

import Mathlib.Order.Monotone.Defs

/-!
# Strategic-Game Restrictions, Possibility Correspondences, and Epistemic Game Spaces

This module formalizes the foundational definitions and basic structural properties of
Sections 2.1–2.3, 2.5, 3, and 5 of Apt and Zvesper (*The Role of Monotonicity in the Epistemic
Analysis of Strategic Games*, `arXiv:1010.5595v1`):

- **Opponent profiles, restrictions, and elimination operators**: opponent strategy spaces
  `OppStrategies`, profile assembly `joinStrategy` and projection `oppProj`, rectangular opponent
  restrictions `oppRestriction`, singleton opponent restrictions `singletonOppSet`, monotonicity
  `IsMonotonicProp` of optimality properties, and the global and local strategy-elimination
  operators `globalElimOp` ($T_\phi$) and `localElimOp` ($U_\phi$).
- **Possibility, belief, and knowledge correspondences**: `IsPossibilityBelief` and
  `IsPossibilityKnowledge`, bridges via `toSetRel` to relational modal logic (`SetRel.IsSerial`,
  `SetRel.IsTrans`, `SetRel.IsEuclidean`, `SetRel.IsRefl`, `SetRel.IsSymm`) and equivalence-class
  partitions (`Set.PairwiseDisjoint`, `Setoid.IsPartition`), together with modal necessity
  `modalBox`, common modality `commonModal`, and evident events `IsEvident`.
- **Epistemic game spaces and rationality**: `PossibilitySpace`, `BeliefSpace`, and
  `KnowledgeSpace`, standard epistemic models (`standardPossibilitySpace`, `standardBeliefSpace`,
  `standardKnowledgeSpace`), restrictions to events (`restrictionOfEvents`, `restrictionOfEvent`),
  and the rationality predicate `IsRationalAt` and event `ratEvent` ($\mathbf{RAT}(\phi)$).
-/

public section

namespace Papers.arxiv_1010_5595

section StrategicGameRestrictions

universe u v

variable {ι : Type u} {X : ι → Type v}

/-- Opponent strategy profiles $\prod_{j \neq i} X_j$ for player $i$. -/
abbrev OppStrategies {ι : Type u} (X : ι → Type v) (i : ι) : Type (max u v) :=
  ∀ j : {j // j ≠ i}, X j.1

/-- Joint strategy profile $(s_i, s_{-i}) \in \prod_j X_j$ obtained by combining player $i$'s
strategy $s_i$ with an opponent profile $s_{-i}$. -/
@[expose] def joinStrategy [DecidableEq ι] {X : ι → Type v} (i : ι) (sᵢ : X i)
    (sOpp : OppStrategies X i) : ∀ j, X j :=
  fun j ↦ if h : j = i then h ▸ sᵢ else sOpp ⟨j, h⟩

/-- Definitional expansion of `joinStrategy`. -/
lemma joinStrategy_def [DecidableEq ι] (i : ι) (sᵢ : X i) (sOpp : OppStrategies X i) :
    joinStrategy i sᵢ sOpp = fun j ↦ if h : j = i then h ▸ sᵢ else sOpp ⟨j, h⟩ :=
  rfl

/-- Pointwise evaluation of `joinStrategy` at player index $j$. -/
theorem joinStrategy_apply [DecidableEq ι] (i : ι) (sᵢ : X i) (sOpp : OppStrategies X i)
    (j : ι) :
    joinStrategy i sᵢ sOpp j = if h : j = i then h ▸ sᵢ else sOpp ⟨j, h⟩ :=
  rfl

/-- Coordinate $i$ of `joinStrategy i sᵢ sOpp` equals $s_i$. -/
@[simp]
theorem joinStrategy_self [DecidableEq ι] (i : ι) (sᵢ : X i) (sOpp : OppStrategies X i) :
    joinStrategy i sᵢ sOpp i = sᵢ := by
  rw [joinStrategy_apply]
  exact dite_eq_left rfl

/-- At any opponent index $j \neq i$, `joinStrategy i sᵢ sOpp` returns $s_{-i}(j)$. -/
@[simp]
theorem joinStrategy_ne [DecidableEq ι] {i j : ι} (sᵢ : X i) (sOpp : OppStrategies X i)
    (h : j ≠ i) : joinStrategy i sᵢ sOpp j = sOpp ⟨j, h⟩ := by
  rw [joinStrategy_apply]
  exact dite_eq_right h

/-- Unilateral update of `joinStrategy i sᵢ sOpp` at coordinate $i$ replaces $s_i$ with $s_i'$. -/
@[simp]
theorem joinStrategy_update_self [DecidableEq ι] (i : ι) (sᵢ sᵢ' : X i)
    (sOpp : OppStrategies X i) :
    Function.update (joinStrategy i sᵢ sOpp) i sᵢ' = joinStrategy i sᵢ' sOpp := by
  ext j
  by_cases h : j = i
  · subst h
    simp only [Function.update_self, joinStrategy_self]
  · simp only [Function.update_of_ne h, joinStrategy_ne _ _ h]

/-- Projection $s \mapsto s_{-i}$ of a joint strategy profile onto player $i$'s opponents. -/
@[expose] def oppProj {X : ι → Type v} (i : ι) (s : ∀ j, X j) : OppStrategies X i :=
  fun j ↦ s j.1

/-- Definitional expansion of `oppProj`. -/
lemma oppProj_def (i : ι) (s : ∀ j, X j) :
    oppProj i s = fun (j : {j // j ≠ i}) ↦ s j.1 :=
  rfl

/-- Evaluation of `oppProj i s` at an opponent index $j \neq i$. -/
@[simp, grind =]
theorem oppProj_apply (i : ι) (s : ∀ j, X j) (j : {j // j ≠ i}) :
    oppProj i s j = s j.1 :=
  rfl

/-- Projecting `joinStrategy i sᵢ sOpp` onto opponents recovers $s_{-i}$. -/
@[simp, grind =]
theorem oppProj_joinStrategy [DecidableEq ι] (i : ι) (sᵢ : X i) (sOpp : OppStrategies X i) :
    oppProj i (joinStrategy i sᵢ sOpp) = sOpp := by
  ext j
  simp only [oppProj_apply, joinStrategy_ne _ _ j.2]

/-- Recombining `s i` with `oppProj i s` recovers the joint profile $s$. -/
@[simp, grind =]
theorem joinStrategy_oppProj [DecidableEq ι] (i : ι) (s : ∀ j, X j) :
    joinStrategy i (s i) (oppProj i s) = s := by
  ext j
  by_cases h : j = i
  · subst h
    simp only [joinStrategy_self]
  · simp only [joinStrategy_ne _ _ h, oppProj_apply]

/-- Combining $s_i$ with `oppProj i s` equals `Function.update s i sᵢ`. -/
theorem joinStrategy_oppProj_eq_update [DecidableEq ι] (i : ι) (sᵢ : X i) (s : ∀ j, X j) :
    joinStrategy i sᵢ (oppProj i s) = Function.update s i sᵢ := by
  ext j
  by_cases h : j = i
  · subst h
    simp only [joinStrategy_self, Function.update_self]
  · simp only [joinStrategy_ne _ _ h, oppProj_apply, Function.update_of_ne h]

/-- Unilateral update at player $i$ leaves `oppProj i s` unchanged. -/
@[simp]
theorem oppProj_update [DecidableEq ι] (i : ι) (s : ∀ j, X j) (sᵢ : X i) :
    oppProj i (Function.update s i sᵢ) = oppProj i s := by
  ext j
  simp only [oppProj_apply, Function.update_of_ne j.2]

/-- Rectangular opponent restriction $G_{-i} = \prod_{j \neq i} G_j \subseteq S_{-i}$. -/
@[expose] def oppRestriction {X : ι → Type v} (G : ∀ j, Set (X j)) (i : ι) :
    Set (OppStrategies X i) :=
  Set.pi Set.univ fun j ↦ G j.1

/-- Definitional expansion of `oppRestriction`. -/
lemma oppRestriction_def (G : ∀ j, Set (X j)) (i : ι) :
    oppRestriction G i = Set.pi Set.univ fun (j : {j // j ≠ i}) ↦ G j.1 :=
  rfl

/-- Membership characterization for `oppRestriction G i`. -/
@[simp, grind =]
theorem mem_oppRestriction_iff {G : ∀ j, Set (X j)} {i : ι} {sOpp : OppStrategies X i} :
    sOpp ∈ oppRestriction G i ↔ ∀ j : {j // j ≠ i}, sOpp j ∈ G j.1 := by
  simp only [oppRestriction_def, Set.mem_pi, Set.mem_univ, forall_const]

/-- `oppRestriction` is monotone with respect to componentwise inclusion $G_1 \le G_2$. -/
theorem oppRestriction_mono {G₁ G₂ : ∀ j, Set (X j)} (h : G₁ ≤ G₂) (i : ι) :
    oppRestriction G₁ i ⊆ oppRestriction G₂ i := by
  intro sOpp hsOpp
  rw [mem_oppRestriction_iff] at hsOpp ⊢
  exact fun j ↦ h j.1 (hsOpp j)

/-- The opponent restriction of the full strategy sets `Set.univ` is `Set.univ`. -/
@[simp]
theorem oppRestriction_univ (i : ι) :
    oppRestriction (fun j ↦ (Set.univ : Set (X j))) i = Set.univ := by
  ext sOpp
  simp only [mem_oppRestriction_iff, Set.mem_univ, implies_true]

/-- Projecting a profile from $\prod_j G_j$ yields a member of `oppRestriction G i`. -/
theorem oppProj_mem_oppRestriction {G : ∀ j, Set (X j)} {s : ∀ j, X j}
    (hs : s ∈ Set.pi Set.univ G) (i : ι) : oppProj i s ∈ oppRestriction G i :=
  mem_oppRestriction_iff.mpr fun j ↦ hs j.1 (Set.mem_univ _)

/-- A joined strategy `joinStrategy i sᵢ sOpp` lies in $\prod_j G_j$ iff $s_i \in G_i$ and
$s_{-i} \in G_{-i}$. -/
theorem joinStrategy_mem_pi_iff [DecidableEq ι] {G : ∀ j, Set (X j)} {i : ι} {sᵢ : X i}
    {sOpp : OppStrategies X i} :
    joinStrategy i sᵢ sOpp ∈ Set.pi Set.univ G ↔ sᵢ ∈ G i ∧ sOpp ∈ oppRestriction G i := by
  constructor
  · intro h
    refine ⟨?_, mem_oppRestriction_iff.mpr fun j ↦ ?_⟩
    · simpa only [joinStrategy_self] using h i (Set.mem_univ _)
    · simpa only [joinStrategy_ne _ _ j.2] using h j.1 (Set.mem_univ _)
  · rintro ⟨hsᵢ, hsOpp⟩ j _
    by_cases h : j = i
    · subst h
      simpa only [joinStrategy_self] using hsᵢ
    · simp only [joinStrategy_ne _ _ h]
      exact mem_oppRestriction_iff.mp hsOpp ⟨j, h⟩

/-- Singleton opponent restriction $(\{s_j\})_{j \neq i}$. -/
@[expose] def singletonOppSet {X : ι → Type*} (i : ι) (s : ∀ j, X j) : Set (OppStrategies X i) :=
  oppRestriction (fun j ↦ {s j}) i

/-- Definitional expansion of `singletonOppSet`. -/
lemma singletonOppSet_def (i : ι) (s : ∀ j, X j) :
    singletonOppSet i s = oppRestriction (fun j ↦ {s j}) i :=
  rfl

/-- The singleton opponent restriction `singletonOppSet i s` equals `{oppProj i s}`. -/
@[simp, grind =]
theorem singletonOppSet_eq_singleton (i : ι) (s : ∀ j, X j) :
    singletonOppSet i s = {oppProj i s} := by
  ext sOpp
  simp only [singletonOppSet_def, mem_oppRestriction_iff, Set.mem_singleton_iff,
    funext_iff, oppProj_apply]

/-- Monotonicity of a player optimality property $\phi_i$: whenever $G_{-i} \subseteq G'_{-i}$,
$\phi_i(s_i, H_i, G_{-i})$ implies $\phi_i(s_i, H_i, G'_{-i})$, with $H_i$ represented as
`Set.univ`. -/
@[expose] def IsMonotonicProp {ι : Type*} {X : ι → Type*} {i : ι}
    (φ : X i → Set (X i) → Set (OppStrategies X i) → Prop) : Prop :=
  ∀ ⦃G₁ G₂ : Set (OppStrategies X i)⦄ ⦃sᵢ : X i⦄,
    G₁ ⊆ G₂ → φ sᵢ Set.univ G₁ → φ sᵢ Set.univ G₂

/-- Definitional expansion of `IsMonotonicProp`. -/
lemma isMonotonicProp_def {i : ι}
    (φ : X i → Set (X i) → Set (OppStrategies X i) → Prop) :
    IsMonotonicProp φ =
      (∀ ⦃G₁ G₂ : Set (OppStrategies X i)⦄ ⦃sᵢ : X i⦄,
        G₁ ⊆ G₂ → φ sᵢ Set.univ G₁ → φ sᵢ Set.univ G₂) :=
  rfl

/-- Logical characterization of `IsMonotonicProp`. -/
@[simp, grind =]
theorem isMonotonicProp_iff {i : ι}
    {φ : X i → Set (X i) → Set (OppStrategies X i) → Prop} :
    IsMonotonicProp φ ↔
      ∀ ⦃G₁ G₂ : Set (OppStrategies X i)⦄ ⦃sᵢ : X i⦄,
        G₁ ⊆ G₂ → φ sᵢ Set.univ G₁ → φ sᵢ Set.univ G₂ :=
  Iff.rfl

/-- Applying monotonicity of $\phi_i$ along an inclusion $G_1 \subseteq G_2$. -/
theorem IsMonotonicProp.mono {i : ι}
    {φ : X i → Set (X i) → Set (OppStrategies X i) → Prop} (hφ : IsMonotonicProp φ)
    {G₁ G₂ : Set (OppStrategies X i)} {sᵢ : X i} (hsub : G₁ ⊆ G₂)
    (hs : φ sᵢ Set.univ G₁) : φ sᵢ Set.univ G₂ :=
  hφ hsub hs

/-- Global elimination operator $T_\phi$: retains $s_i \in G_i$ satisfying
$\phi_i(s_i, H_i, G_{-i})$. -/
@[expose] def globalElimOp {ι : Type*} {X : ι → Type*}
    (φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop)
    (G : ∀ i, Set (X i)) (i : ι) : Set (X i) :=
  {sᵢ ∈ G i | φ i sᵢ Set.univ (oppRestriction G i)}

/-- Definitional expansion of `globalElimOp`. -/
lemma globalElimOp_def
    (φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop)
    (G : ∀ i, Set (X i)) (i : ι) :
    globalElimOp φ G i = {sᵢ ∈ G i | φ i sᵢ Set.univ (oppRestriction G i)} :=
  rfl

/-- Membership characterization for `globalElimOp`. -/
@[simp, grind =]
theorem mem_globalElimOp_iff
    {φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop}
    {G : ∀ i, Set (X i)} {i : ι} {sᵢ : X i} :
    sᵢ ∈ globalElimOp φ G i ↔ sᵢ ∈ G i ∧ φ i sᵢ Set.univ (oppRestriction G i) :=
  Iff.rfl

/-- `globalElimOp φ` is contracting: $T_\phi(G) \le G$. -/
theorem globalElimOp_le
    (φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop) (G : ∀ i, Set (X i)) :
    globalElimOp φ G ≤ G :=
  fun _ _ h ↦ h.1

/-- If each $\phi_i$ is monotonic, then `globalElimOp φ` is a monotone operator. -/
theorem globalElimOp_mono
    {φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop}
    (hφ : ∀ i, IsMonotonicProp (φ i)) : Monotone (globalElimOp φ) := by
  intro G₁ G₂ hG i sᵢ hsᵢ
  exact ⟨hG i hsᵢ.1, (hφ i).mono (oppRestriction_mono hG i) hsᵢ.2⟩

/-- Post-fixpoint characterization of `globalElimOp φ`. -/
theorem le_globalElimOp_iff
    {φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop}
    {G : ∀ i, Set (X i)} :
    G ≤ globalElimOp φ G ↔ ∀ i, ∀ sᵢ ∈ G i, φ i sᵢ Set.univ (oppRestriction G i) :=
  ⟨fun h i _ hsᵢ ↦ (h i hsᵢ).2, fun h i sᵢ hsᵢ ↦ ⟨hsᵢ, h i sᵢ hsᵢ⟩⟩

/-- Fixpoint characterization of `globalElimOp φ`. -/
theorem globalElimOp_eq_self_iff
    {φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop}
    {G : ∀ i, Set (X i)} :
    globalElimOp φ G = G ↔ ∀ i, ∀ sᵢ ∈ G i, φ i sᵢ Set.univ (oppRestriction G i) := by
  constructor
  · intro heq i sᵢ hsᵢ
    have hmem : sᵢ ∈ globalElimOp φ G i := heq.symm ▸ hsᵢ
    exact hmem.2
  · intro h
    exact le_antisymm (globalElimOp_le φ G) (le_globalElimOp_iff.mpr h)

/-- Local elimination operator $U_\phi$: retains $s_i \in G_i$ satisfying
$\phi_i(s_i, G_i, G_{-i})$. -/
@[expose] def localElimOp {ι : Type*} {X : ι → Type*}
    (φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop)
    (G : ∀ i, Set (X i)) (i : ι) : Set (X i) :=
  {sᵢ ∈ G i | φ i sᵢ (G i) (oppRestriction G i)}

/-- Definitional expansion of `localElimOp`. -/
lemma localElimOp_def
    (φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop)
    (G : ∀ i, Set (X i)) (i : ι) :
    localElimOp φ G i = {sᵢ ∈ G i | φ i sᵢ (G i) (oppRestriction G i)} :=
  rfl

/-- Membership characterization for `localElimOp`. -/
@[simp, grind =]
theorem mem_localElimOp_iff
    {φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop}
    {G : ∀ i, Set (X i)} {i : ι} {sᵢ : X i} :
    sᵢ ∈ localElimOp φ G i ↔ sᵢ ∈ G i ∧ φ i sᵢ (G i) (oppRestriction G i) :=
  Iff.rfl

/-- `localElimOp φ` is contracting: $U_\phi(G) \le G$. -/
theorem localElimOp_le
    (φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop) (G : ∀ i, Set (X i)) :
    localElimOp φ G ≤ G :=
  fun _ _ h ↦ h.1

/-- Fixpoint characterization of `localElimOp φ`. -/
theorem localElimOp_eq_self_iff
    {φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop}
    {G : ∀ i, Set (X i)} :
    localElimOp φ G = G ↔ ∀ i, ∀ sᵢ ∈ G i, φ i sᵢ (G i) (oppRestriction G i) := by
  constructor
  · intro heq i sᵢ hsᵢ
    have hmem : sᵢ ∈ localElimOp φ G i := heq.symm ▸ hsᵢ
    exact hmem.2
  · intro h
    exact le_antisymm (localElimOp_le φ G) (fun i sᵢ hsᵢ ↦ ⟨hsᵢ, h i sᵢ hsᵢ⟩)

end StrategicGameRestrictions

section PossibilityCorrespondences

/-- A possibility correspondence $P : \Omega \to \mathcal{P}(\Omega)$ is a **belief
correspondence** if $P(\omega) \neq \emptyset$ for all $\omega$ and $\omega' \in P(\omega)$
implies $P(\omega') = P(\omega)$. -/
@[expose] def IsPossibilityBelief {Ω : Type*} (P : Ω → Set Ω) : Prop :=
  (∀ ω, (P ω).Nonempty) ∧ ∀ ω ω', ω' ∈ P ω → P ω' = P ω

/-- Definitional expansion of `IsPossibilityBelief`. -/
lemma isPossibilityBelief_def {Ω : Type*} (P : Ω → Set Ω) :
    IsPossibilityBelief P = ((∀ ω, (P ω).Nonempty) ∧ ∀ ω ω', ω' ∈ P ω → P ω' = P ω) :=
  rfl

/-- Logical characterization of `IsPossibilityBelief`. -/
@[simp, grind =]
theorem isPossibilityBelief_iff {Ω : Type*} {P : Ω → Set Ω} :
    IsPossibilityBelief P ↔ (∀ ω, (P ω).Nonempty) ∧ ∀ ω ω', ω' ∈ P ω → P ω' = P ω :=
  Iff.rfl

/-- Every possibility set under a belief correspondence is nonempty. -/
theorem IsPossibilityBelief.nonempty {Ω : Type*} {P : Ω → Set Ω}
    (hP : IsPossibilityBelief P) (ω : Ω) : (P ω).Nonempty :=
  hP.1 ω

/-- Under a belief correspondence, $\omega' \in P(\omega)$ implies $P(\omega') = P(\omega)$. -/
theorem IsPossibilityBelief.eq_of_mem {Ω : Type*} {P : Ω → Set Ω}
    (hP : IsPossibilityBelief P) {ω ω' : Ω} (h : ω' ∈ P ω) : P ω' = P ω :=
  hP.2 ω ω' h

/-- A possibility correspondence $P : \Omega \to \mathcal{P}(\Omega)$ is a **knowledge
correspondence** if it is a belief correspondence and $\omega \in P(\omega)$ for all $\omega$. -/
@[expose] def IsPossibilityKnowledge {Ω : Type*} (P : Ω → Set Ω) : Prop :=
  IsPossibilityBelief P ∧ ∀ ω, ω ∈ P ω

/-- Definitional expansion of `IsPossibilityKnowledge`. -/
lemma isPossibilityKnowledge_def {Ω : Type*} (P : Ω → Set Ω) :
    IsPossibilityKnowledge P = (IsPossibilityBelief P ∧ ∀ ω, ω ∈ P ω) :=
  rfl

/-- Logical characterization of `IsPossibilityKnowledge`. -/
@[simp, grind =]
theorem isPossibilityKnowledge_iff {Ω : Type*} {P : Ω → Set Ω} :
    IsPossibilityKnowledge P ↔ IsPossibilityBelief P ∧ ∀ ω, ω ∈ P ω :=
  Iff.rfl

/-- Every knowledge correspondence is in particular a belief correspondence. -/
theorem IsPossibilityKnowledge.isPossibilityBelief {Ω : Type*} {P : Ω → Set Ω}
    (hP : IsPossibilityKnowledge P) : IsPossibilityBelief P :=
  hP.1

/-- Under a knowledge correspondence, every state lies in its own possibility set. -/
theorem IsPossibilityKnowledge.mem_self {Ω : Type*} {P : Ω → Set Ω}
    (hP : IsPossibilityKnowledge P) (ω : Ω) : ω ∈ P ω :=
  hP.2 ω

/-- Under a knowledge correspondence, $\omega' \in P(\omega)$ implies $P(\omega') = P(\omega)$. -/
theorem IsPossibilityKnowledge.eq_of_mem {Ω : Type*} {P : Ω → Set Ω}
    (hP : IsPossibilityKnowledge P) {ω ω' : Ω} (h : ω' ∈ P ω) : P ω' = P ω :=
  hP.isPossibilityBelief.eq_of_mem h

/-- Equivalent characterization of `IsPossibilityKnowledge` without redundant nonemptiness. -/
theorem isPossibilityKnowledge_iff_mem_self_and_eq {Ω : Type*} {P : Ω → Set Ω} :
    IsPossibilityKnowledge P ↔ (∀ ω, ω ∈ P ω) ∧ ∀ ω ω', ω' ∈ P ω → P ω' = P ω :=
  ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨fun ω ↦ ⟨ω, h.1 ω⟩, h.2⟩, h.1⟩⟩

/-- Relational Kripke frame `SetRel Ω Ω` associated with a possibility correspondence
$P : \Omega \to \mathcal{P}(\Omega)$. -/
@[expose] def toSetRel {Ω : Type*} (P : Ω → Set Ω) : SetRel Ω Ω :=
  {p : Ω × Ω | p.2 ∈ P p.1}

/-- Definitional expansion of `toSetRel`. -/
lemma toSetRel_def {Ω : Type*} (P : Ω → Set Ω) :
    toSetRel P = {p : Ω × Ω | p.2 ∈ P p.1} :=
  rfl

/-- Membership characterization for `toSetRel P`. -/
@[simp, grind =]
theorem mem_toSetRel_iff {Ω : Type*} {P : Ω → Set Ω} {ω ω' : Ω} :
    (ω, ω') ∈ toSetRel P ↔ ω' ∈ P ω :=
  Iff.rfl

/-- The successor function `(toSetRel P).succ` coincides with `P`. -/
@[simp]
theorem toSetRel_succ_eq {Ω : Type*} (P : Ω → Set Ω) : (toSetRel P).succ = P := by
  ext ω ω'
  simp only [SetRel.mem_succ_iff, mem_toSetRel_iff]

/-- Belief correspondences correspond exactly to serial, transitive, and Euclidean frames
($\mathrm{KD45}$ frames). -/
theorem isPossibilityBelief_iff_setRel {Ω : Type*} {P : Ω → Set Ω} :
    IsPossibilityBelief P ↔
      (toSetRel P).IsSerial ∧ (toSetRel P).IsTrans ∧ (toSetRel P).IsEuclidean := by
  constructor
  · intro hP
    refine ⟨fun ω ↦ ?_, ⟨fun ω₁ ω₂ ω₃ h₁₂ h₂₃ ↦ ?_⟩, fun ω₁ ω₂ ω₃ h₁₂ h₁₃ ↦ ?_⟩
    · obtain ⟨ω', hω'⟩ := hP.nonempty ω
      exact ⟨ω', hω'⟩
    · rw [mem_toSetRel_iff] at h₁₂ h₂₃ ⊢
      rwa [← hP.eq_of_mem h₁₂]
    · rw [mem_toSetRel_iff] at h₁₂ h₁₃ ⊢
      rwa [hP.eq_of_mem h₁₂]
  · rintro ⟨hser, htrans, heuc⟩
    refine ⟨fun ω ↦ ?_, fun ω ω' hω' ↦ ?_⟩
    · obtain ⟨v, hv⟩ := hser ω
      exact ⟨v, hv⟩
    · ext u
      exact ⟨fun hu ↦ htrans.trans ω ω' u hω' hu, fun hu ↦ heuc hω' hu⟩

/-- Knowledge correspondences correspond exactly to reflexive, symmetric, and transitive frames
($\mathrm{S5}$ equivalence frames). -/
theorem isPossibilityKnowledge_iff_setRel {Ω : Type*} {P : Ω → Set Ω} :
    IsPossibilityKnowledge P ↔
      (toSetRel P).IsRefl ∧ (toSetRel P).IsSymm ∧ (toSetRel P).IsTrans := by
  constructor
  · intro hP
    have hbel := isPossibilityBelief_iff_setRel.mp hP.isPossibilityBelief
    refine ⟨⟨fun ω ↦ hP.mem_self ω⟩, ⟨fun ω ω' h ↦ ?_⟩, hbel.2.1⟩
    rw [mem_toSetRel_iff] at h ⊢
    rw [hP.eq_of_mem h]
    exact hP.mem_self ω
  · rintro ⟨hrefl, hsymm, htrans⟩
    have hser : (toSetRel P).IsSerial := SetRel.isSerial_of_isRefl (toSetRel P)
    have heuc : (toSetRel P).IsEuclidean :=
      SetRel.isEuclidean_of_isSymm_of_isTrans (toSetRel P)
    exact ⟨isPossibilityBelief_iff_setRel.mpr ⟨hser, htrans, heuc⟩, fun ω ↦ hrefl.refl ω⟩

/-- The distinct possibility sets $\{P(\omega) \mid \omega \in \Omega\}$ of a knowledge
correspondence are pairwise disjoint. -/
theorem IsPossibilityKnowledge.pairwiseDisjoint_range {Ω : Type*} {P : Ω → Set Ω}
    (hP : IsPossibilityKnowledge P) : (Set.range P).PairwiseDisjoint id := by
  rintro _ ⟨ω₁, rfl⟩ _ ⟨ω₂, rfl⟩ hne
  refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
  calc
    P ω₁ = P ω := (hP.eq_of_mem h₁).symm
    _ = P ω₂ := hP.eq_of_mem h₂

/-- The possibility sets $\{P(\omega) \mid \omega \in \Omega\}$ of a knowledge correspondence
cover $\Omega$. -/
theorem IsPossibilityKnowledge.sUnion_range {Ω : Type*} {P : Ω → Set Ω}
    (hP : IsPossibilityKnowledge P) : ⋃₀ Set.range P = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun ω ↦ Set.mem_sUnion.mpr ⟨P ω, ⟨ω, rfl⟩, hP.mem_self ω⟩

/-- The range $\{P(\omega) \mid \omega \in \Omega\}$ of a knowledge correspondence forms a
`Setoid.IsPartition` of $\Omega$. -/
theorem IsPossibilityKnowledge.isPartition_range {Ω : Type*} {P : Ω → Set Ω}
    (hP : IsPossibilityKnowledge P) : Setoid.IsPartition (Set.range P) := by
  refine hP.pairwiseDisjoint_range.isPartition_of_exists_of_ne_empty
    (fun ω ↦ ⟨P ω, ⟨ω, rfl⟩, hP.mem_self ω⟩) ?_
  rintro ⟨ω, hω⟩
  have hmem : ω ∈ (∅ : Set Ω) := hω ▸ hP.mem_self ω
  exact hmem

/-- Partition characterization of a knowledge correspondence. -/
theorem isPossibilityKnowledge_iff_partition {Ω : Type*} {P : Ω → Set Ω} :
    IsPossibilityKnowledge P ↔
      (∀ ω, ω ∈ P ω) ∧ (Set.range P).PairwiseDisjoint id ∧ ⋃₀ Set.range P = Set.univ := by
  refine ⟨fun hP ↦ ⟨hP.mem_self, hP.pairwiseDisjoint_range, hP.sUnion_range⟩, ?_⟩
  rintro ⟨hrefl, hdisj, -⟩
  refine isPossibilityKnowledge_iff_mem_self_and_eq.mpr ⟨hrefl, fun ω ω' hmem ↦ ?_⟩
  refine hdisj.elim ⟨ω', rfl⟩ ⟨ω, rfl⟩ ?_
  exact Set.not_disjoint_iff.mpr ⟨ω', hrefl ω', hmem⟩

/-- Joint necessity modality $\square E := \{\omega \mid \forall i,\, P_i(\omega) \subseteq E\}$. -/
@[expose] def modalBox {ι Ω : Type*} (P : ι → Ω → Set Ω) (E : Set Ω) : Set Ω :=
  {ω | ∀ i, P i ω ⊆ E}

/-- Definitional expansion of `modalBox`. -/
lemma modalBox_def {ι Ω : Type*} (P : ι → Ω → Set Ω) (E : Set Ω) :
    modalBox P E = {ω | ∀ i, P i ω ⊆ E} :=
  rfl

/-- Membership characterization for `modalBox`. -/
@[simp, grind =]
theorem mem_modalBox_iff {ι Ω : Type*} {P : ι → Ω → Set Ω} {E : Set Ω} {ω : Ω} :
    ω ∈ modalBox P E ↔ ∀ i, P i ω ⊆ E :=
  Iff.rfl

/-- `modalBox P` is monotone in the event $E$. -/
theorem modalBox_mono {ι Ω : Type*} (P : ι → Ω → Set Ω) {E₁ E₂ : Set Ω} (h : E₁ ⊆ E₂) :
    modalBox P E₁ ⊆ modalBox P E₂ :=
  fun _ hω i ↦ (hω i).trans h

/-- If every $P_i$ is reflexive, then $\square E \subseteq E$. -/
theorem modalBox_subset_self {ι Ω : Type*} {P : ι → Ω → Set Ω}
    (hrefl : ∀ i ω, ω ∈ P i ω) (E : Set Ω) (i : ι) :
    modalBox P E ⊆ E :=
  fun ω hω ↦ hω i (hrefl i ω)

/-- Common modality $\square^* E := \bigcap_{k \ge 1} \square^k E$ (representing common belief
$B^* E$ or common knowledge $K^* E$). -/
@[expose] def commonModal {ι Ω : Type*} (P : ι → Ω → Set Ω) (E : Set Ω) : Set Ω :=
  ⋂ k : ℕ, (modalBox P)^[k + 1] E

/-- Definitional expansion of `commonModal`. -/
lemma commonModal_def {ι Ω : Type*} (P : ι → Ω → Set Ω) (E : Set Ω) :
    commonModal P E = ⋂ k : ℕ, (modalBox P)^[k + 1] E :=
  rfl

/-- Membership characterization for `commonModal`. -/
@[simp, grind =]
theorem mem_commonModal_iff {ι Ω : Type*} {P : ι → Ω → Set Ω} {E : Set Ω} {ω : Ω} :
    ω ∈ commonModal P E ↔ ∀ k : ℕ, ω ∈ (modalBox P)^[k + 1] E := by
  simp only [commonModal_def, Set.mem_iInter]

/-- `commonModal P` is monotone in the event $E$. -/
theorem commonModal_mono {ι Ω : Type*} (P : ι → Ω → Set Ω) {E₁ E₂ : Set Ω} (h : E₁ ⊆ E₂) :
    commonModal P E₁ ⊆ commonModal P E₂ := by
  intro ω hω
  rw [mem_commonModal_iff] at hω ⊢
  intro k
  exact Monotone.iterate (fun _ _ hsub ↦ modalBox_mono P hsub) (k + 1) h (hω k)

/-- Common modality implies first-order necessity: $\square^* E \subseteq \square E$. -/
theorem commonModal_subset_modalBox {ι Ω : Type*} (P : ι → Ω → Set Ω) (E : Set Ω) :
    commonModal P E ⊆ modalBox P E :=
  fun _ hω ↦ mem_commonModal_iff.mp hω 0

/-- If every $P_i$ is reflexive, then common knowledge is veridical: $K^* E \subseteq E$. -/
theorem commonModal_subset_self {ι Ω : Type*} {P : ι → Ω → Set Ω}
    (hrefl : ∀ i ω, ω ∈ P i ω) (E : Set Ω) (i : ι) :
    commonModal P E ⊆ E :=
  (commonModal_subset_modalBox P E).trans (modalBox_subset_self hrefl E i)

/-- An event $F \subseteq \Omega$ is **evident** under $P$ if $F \subseteq \square F$. -/
@[expose] def IsEvident {ι Ω : Type*} (P : ι → Ω → Set Ω) (F : Set Ω) : Prop :=
  F ⊆ modalBox P F

/-- Definitional expansion of `IsEvident`. -/
lemma isEvident_def {ι Ω : Type*} (P : ι → Ω → Set Ω) (F : Set Ω) :
    IsEvident P F = (F ⊆ modalBox P F) :=
  rfl

/-- Pointwise characterization of an evident event: $\forall \omega \in F,\, \forall i,\,
P_i(\omega) \subseteq F$. -/
@[simp, grind =]
theorem isEvident_iff {ι Ω : Type*} {P : ι → Ω → Set Ω} {F : Set Ω} :
    IsEvident P F ↔ ∀ ω ∈ F, ∀ i, P i ω ⊆ F :=
  Iff.rfl

/-- Extraction of $F \subseteq \square F$ from `IsEvident P F`. -/
theorem IsEvident.subset_modalBox {ι Ω : Type*} {P : ι → Ω → Set Ω} {F : Set Ω}
    (hF : IsEvident P F) : F ⊆ modalBox P F :=
  hF

/-- Extraction of $P_i(\omega) \subseteq F$ for $\omega \in F$ when $F$ is evident. -/
theorem IsEvident.poss_subset {ι Ω : Type*} {P : ι → Ω → Set Ω} {F : Set Ω}
    (hF : IsEvident P F) {ω : Ω} (hω : ω ∈ F) (i : ι) : P i ω ⊆ F :=
  hF hω i

end PossibilityCorrespondences

section EpistemicGameSpaces

universe u v w

/-- Epistemic possibility model $(\Omega, (\overline{s_i}), (P_i))$ for a restriction $G$ of a
strategic game over strategy types `X : ι → Type v`. -/
structure PossibilitySpace {ι : Type u} (X : ι → Type v) (G : ∀ i, Set (X i)) :
    Type (max u v (w + 1)) where
  /-- Nonempty state space $\Omega$. -/
  Ω : Type w
  /-- Witness that $\Omega$ is nonempty. -/
  nonempty_states : Nonempty Ω
  /-- Strategy choice map $\overline{s_i} : \Omega \to X_i$ for each player $i$. -/
  strategy : ∀ i, Ω → X i
  /-- Each chosen strategy lies in the game restriction $G_i$. -/
  mem_restriction : ∀ i ω, strategy i ω ∈ G i
  /-- Possibility correspondence $P_i : \Omega \to \mathcal{P}(\Omega)$ for each player $i$. -/
  poss : ι → Ω → Set Ω

/-- Belief model for a restriction $G$: a possibility model whose correspondences $P_i$ are belief
correspondences. -/
structure BeliefSpace {ι : Type u} (X : ι → Type v) (G : ∀ i, Set (X i)) extends
    PossibilitySpace.{u, v, w} X G where
  /-- Each player's correspondence satisfies the belief axioms (serial and transitive/Euclidean). -/
  isBelief : ∀ i, IsPossibilityBelief (poss i)

/-- Knowledge model for a restriction $G$: a possibility model whose correspondences $P_i$ are
knowledge correspondences. -/
structure KnowledgeSpace {ι : Type u} (X : ι → Type v) (G : ∀ i, Set (X i)) extends
    PossibilitySpace.{u, v, w} X G where
  /-- Each player's correspondence satisfies the knowledge axioms (partition / S5). -/
  isKnowledge : ∀ i, IsPossibilityKnowledge (poss i)

/-- Every knowledge model induces an underlying belief model on the same possibility space. -/
@[expose] def KnowledgeSpace.toBeliefSpace {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : KnowledgeSpace.{u, v, w} X G) : BeliefSpace.{u, v, w} X G where
  toPossibilitySpace := M.toPossibilitySpace
  isBelief i := (M.isKnowledge i).isPossibilityBelief

/-- The underlying `PossibilitySpace` of `M.toBeliefSpace` equals `M.toPossibilitySpace`. -/
@[simp]
theorem KnowledgeSpace.toBeliefSpace_toPossibilitySpace {ι : Type u} {X : ι → Type v}
    {G : ∀ i, Set (X i)} (M : KnowledgeSpace.{u, v, w} X G) :
    M.toBeliefSpace.toPossibilitySpace = M.toPossibilitySpace :=
  rfl

/-- Game restriction $G_{\overline{E}} = (\overline{s_1}(E_1), \dots, \overline{s_n}(E_n))$
induced by an $n$-tuple of events $\overline{E} : \iota \to \mathcal{P}(\Omega)$. -/
@[expose] def restrictionOfEvents {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G) (E : ι → Set M.Ω) : ∀ i, Set (X i) :=
  fun i ↦ M.strategy i '' E i

/-- Definitional expansion of `restrictionOfEvents`. -/
lemma restrictionOfEvents_def {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G) (E : ι → Set M.Ω) :
    restrictionOfEvents M E = fun i ↦ M.strategy i '' E i :=
  rfl

/-- Componentwise evaluation of `restrictionOfEvents`. -/
@[simp, grind =]
theorem restrictionOfEvents_apply {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G) (E : ι → Set M.Ω) (i : ι) :
    restrictionOfEvents M E i = M.strategy i '' E i :=
  rfl

/-- Membership characterization for `restrictionOfEvents`. -/
theorem mem_restrictionOfEvents_iff {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    {M : PossibilitySpace.{u, v, w} X G} {E : ι → Set M.Ω} {i : ι} {sᵢ : X i} :
    sᵢ ∈ restrictionOfEvents M E i ↔ ∃ ω ∈ E i, M.strategy i ω = sᵢ :=
  Iff.rfl

/-- `restrictionOfEvents M` is monotone in the event tuple $E$. -/
theorem restrictionOfEvents_mono {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G) {E₁ E₂ : ι → Set M.Ω} (h : E₁ ≤ E₂) :
    restrictionOfEvents M E₁ ≤ restrictionOfEvents M E₂ := fun i ↦ by
  rw [restrictionOfEvents_apply M, restrictionOfEvents_apply M]
  exact Set.image_mono (h i)

/-- Any event-tuple restriction lies within the ambient game restriction $G$. -/
theorem restrictionOfEvents_le {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G) (E : ι → Set M.Ω) :
    restrictionOfEvents M E ≤ G := by
  rintro i _ ⟨ω, -, rfl⟩
  exact M.mem_restriction i ω

/-- Game restriction $G_E = (\overline{s_1}(E), \dots, \overline{s_n}(E))$ induced by a single
event $E \subseteq \Omega$. -/
@[expose] def restrictionOfEvent {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G) (E : Set M.Ω) : ∀ i, Set (X i) :=
  fun i ↦ M.strategy i '' E

/-- Definitional expansion of `restrictionOfEvent`. -/
lemma restrictionOfEvent_def {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G) (E : Set M.Ω) :
    restrictionOfEvent M E = fun i ↦ M.strategy i '' E :=
  rfl

/-- Componentwise evaluation of `restrictionOfEvent`. -/
@[simp, grind =]
theorem restrictionOfEvent_apply {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G) (E : Set M.Ω) (i : ι) :
    restrictionOfEvent M E i = M.strategy i '' E :=
  rfl

/-- Membership characterization for `restrictionOfEvent`. -/
theorem mem_restrictionOfEvent_iff {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    {M : PossibilitySpace.{u, v, w} X G} {E : Set M.Ω} {i : ι} {sᵢ : X i} :
    sᵢ ∈ restrictionOfEvent M E i ↔ ∃ ω ∈ E, M.strategy i ω = sᵢ :=
  Iff.rfl

/-- `restrictionOfEvent M E` is the constant-tuple special case of `restrictionOfEvents`. -/
theorem restrictionOfEvent_eq_restrictionOfEvents {ι : Type u} {X : ι → Type v}
    {G : ∀ i, Set (X i)} (M : PossibilitySpace.{u, v, w} X G) (E : Set M.Ω) :
    restrictionOfEvent M E = restrictionOfEvents M (fun _ ↦ E) :=
  rfl

/-- `restrictionOfEvent M` is monotone in the event $E$. -/
theorem restrictionOfEvent_mono {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G) {E₁ E₂ : Set M.Ω} (h : E₁ ⊆ E₂) :
    restrictionOfEvent M E₁ ≤ restrictionOfEvent M E₂ := fun i ↦ by
  rw [restrictionOfEvent_apply M, restrictionOfEvent_apply M]
  exact Set.image_mono h

/-- Any single-event restriction lies within the ambient game restriction $G$. -/
theorem restrictionOfEvent_le {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G) (E : Set M.Ω) :
    restrictionOfEvent M E ≤ G :=
  restrictionOfEvents_le M (fun _ ↦ E)

/-- The restriction of a model to the empty event has empty components. -/
@[simp]
theorem restrictionOfEvent_empty {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G) :
    restrictionOfEvent M ∅ = fun _ ↦ ∅ := by
  funext i
  simp only [restrictionOfEvent_apply M, Set.image_empty]

/-- The restriction of a model to a singleton event $\{\omega\}$ has component
$\{\overline{s_i}(\omega)\}$. -/
@[simp]
theorem restrictionOfEvent_singleton {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G) (ω : M.Ω) :
    restrictionOfEvent M {ω} = fun i ↦ {M.strategy i ω} := by
  funext i
  simp only [restrictionOfEvent_apply M, Set.image_singleton]

/-- Standard possibility model for the initial game $(X_i)_{i \in \iota}$ (with full strategy
sets `fun _ ↦ Set.univ`), state space $\Omega = \prod_j X_j$, and coordinate projections. -/
@[expose] def standardPossibilitySpace {ι : Type u} (X : ι → Type v) [∀ i, Nonempty (X i)]
    (P : ι → (∀ j, X j) → Set (∀ j, X j)) :
    PossibilitySpace.{u, v, max u v} X (fun _ ↦ Set.univ) where
  Ω := ∀ j, X j
  nonempty_states := inferInstance
  strategy i ω := ω i
  mem_restriction _ _ := Set.mem_univ _
  poss := P

/-- Strategy projection in `standardPossibilitySpace` evaluates coordinate $i$ of the state. -/
@[simp]
theorem standardPossibilitySpace_strategy {ι : Type u} (X : ι → Type v) [∀ i, Nonempty (X i)]
    (P : ι → (∀ j, X j) → Set (∀ j, X j)) (i : ι) (ω : ∀ j, X j) :
    (standardPossibilitySpace X P).strategy i ω = ω i :=
  rfl

/-- Possibility correspondence in `standardPossibilitySpace` is $P$. -/
@[simp]
theorem standardPossibilitySpace_poss {ι : Type u} (X : ι → Type v) [∀ i, Nonempty (X i)]
    (P : ι → (∀ j, X j) → Set (∀ j, X j)) (i : ι) (ω : ∀ j, X j) :
    (standardPossibilitySpace X P).poss i ω = P i ω :=
  rfl

/-- Standard belief model for the initial game with belief correspondences $P_i$. -/
@[expose] def standardBeliefSpace {ι : Type u} (X : ι → Type v) [∀ i, Nonempty (X i)]
    (P : ι → (∀ j, X j) → Set (∀ j, X j)) (hP : ∀ i, IsPossibilityBelief (P i)) :
    BeliefSpace.{u, v, max u v} X (fun _ ↦ Set.univ) where
  toPossibilitySpace := standardPossibilitySpace X P
  isBelief := hP

/-- The underlying `PossibilitySpace` of `standardBeliefSpace` is `standardPossibilitySpace`. -/
@[simp]
theorem standardBeliefSpace_toPossibilitySpace {ι : Type u} (X : ι → Type v)
    [∀ i, Nonempty (X i)] (P : ι → (∀ j, X j) → Set (∀ j, X j))
    (hP : ∀ i, IsPossibilityBelief (P i)) :
    (standardBeliefSpace X P hP).toPossibilitySpace = standardPossibilitySpace X P :=
  rfl

/-- Standard knowledge model for the initial game with knowledge correspondences $P_i$. -/
@[expose] def standardKnowledgeSpace {ι : Type u} (X : ι → Type v) [∀ i, Nonempty (X i)]
    (P : ι → (∀ j, X j) → Set (∀ j, X j)) (hP : ∀ i, IsPossibilityKnowledge (P i)) :
    KnowledgeSpace.{u, v, max u v} X (fun _ ↦ Set.univ) where
  toPossibilitySpace := standardPossibilitySpace X P
  isKnowledge := hP

/-- The underlying `PossibilitySpace` of `standardKnowledgeSpace` is
`standardPossibilitySpace`. -/
@[simp]
theorem standardKnowledgeSpace_toPossibilitySpace {ι : Type u} (X : ι → Type v)
    [∀ i, Nonempty (X i)] (P : ι → (∀ j, X j) → Set (∀ j, X j))
    (hP : ∀ i, IsPossibilityKnowledge (P i)) :
    (standardKnowledgeSpace X P hP).toPossibilitySpace = standardPossibilitySpace X P :=
  rfl

/-- Player $i$ is $\phi_i$-rational in state $\omega$ if $\phi_i(\overline{s_i}(\omega), H_i,
(G_{P_i(\omega)})_{-i})$ holds. -/
@[expose] def IsRationalAt {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G)
    (φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop) (ω : M.Ω) (i : ι) : Prop :=
  φ i (M.strategy i ω) Set.univ (oppRestriction (restrictionOfEvent M (M.poss i ω)) i)

/-- Definitional expansion of `IsRationalAt`. -/
lemma isRationalAt_def {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G)
    (φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop) (ω : M.Ω) (i : ι) :
    IsRationalAt M φ ω i =
      φ i (M.strategy i ω) Set.univ (oppRestriction (restrictionOfEvent M (M.poss i ω)) i) :=
  rfl

/-- Logical characterization of `IsRationalAt`. -/
@[simp, grind =]
theorem isRationalAt_iff {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    {M : PossibilitySpace.{u, v, w} X G}
    {φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop} {ω : M.Ω} {i : ι} :
    IsRationalAt M φ ω i ↔
      φ i (M.strategy i ω) Set.univ (oppRestriction (restrictionOfEvent M (M.poss i ω)) i) :=
  Iff.rfl

/-- The rationality event $\mathbf{RAT}(\phi) := \{\omega \in \Omega \mid \forall i,\,
\text{player } i \text{ is } \phi_i\text{-rational in } \omega\}$. -/
@[expose] def ratEvent {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G)
    (φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop) : Set M.Ω :=
  {ω | ∀ i, IsRationalAt M φ ω i}

/-- Definitional expansion of `ratEvent`. -/
lemma ratEvent_def {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    (M : PossibilitySpace.{u, v, w} X G)
    (φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop) :
    ratEvent M φ = {ω | ∀ i, IsRationalAt M φ ω i} :=
  rfl

/-- Membership characterization for `ratEvent`. -/
@[simp, grind =]
theorem mem_ratEvent_iff {ι : Type u} {X : ι → Type v} {G : ∀ i, Set (X i)}
    {M : PossibilitySpace.{u, v, w} X G}
    {φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop} {ω : M.Ω} :
    ω ∈ ratEvent M φ ↔ ∀ i, IsRationalAt M φ ω i :=
  Iff.rfl

end EpistemicGameSpaces

end Papers.arxiv_1010_5595
