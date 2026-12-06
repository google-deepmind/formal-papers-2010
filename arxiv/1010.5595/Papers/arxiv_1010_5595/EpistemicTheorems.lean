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

public import Papers.arxiv_1010_5595.Defs
public import Papers.arxiv_1010_5595.Operators

/-!
# Epistemic Characterization Theorems for Monotonic Rationality

This module formalizes the modal evident-event characterizations and the two main epistemic
theorems of Section 2.2 and Section 3 of Apt and Zvesper (*The Role of Monotonicity in the
Epistemic Analysis of Strategic Games*, `arXiv:1010.5595v1`) under standard Lean axioms:

## Main declarations

- `Papers.arxiv_1010_5595.isEvident_commonModal`,
  `Papers.arxiv_1010_5595.mem_commonModal_iff_exists_isEvident`,
  `Papers.arxiv_1010_5595.mem_commonModal_iff_exists_isEvident_of_refl`: evident-event
  characterizations of common belief and common knowledge.
- `Papers.arxiv_1010_5595.restrictionOfEvent_le_globalElimOp_of_isEvident`: post-fixpoint
  property $G_F \le T_\phi(G_F)$ for an evident subset $F \subseteq \mathbf{RAT}(\phi)$ under
  monotonic optimality properties.
- `Papers.arxiv_1010_5595.restrictionOfEvent_ratEvent_inter_commonModal_le_outcome`:
  Theorem 1(i) (label: `thm:epist1`), soundness of true common belief of monotonic rationality
  across all belief models.
- `Papers.arxiv_1010_5595.restrictionOfEvent_commonModal_ratEvent_le_outcome`:
  Theorem 1(ii) (label: `thm:epist1`), soundness of common knowledge of monotonic rationality
  across all knowledge models.
- `Papers.arxiv_1010_5595.outcome_le_restrictionOfEvent_commonModal_ratEvent`,
  `Papers.arxiv_1010_5595.outcome_eq_restrictionOfEvent_commonModal_ratEvent`,
  `Papers.arxiv_1010_5595.exists_knowledgeSpace_outcome_le_iff`: Theorem 1(iii)
  (label: `thm:epist1`, repaired), completeness of common knowledge of rationality in a standard
  knowledge model under the uniform nonemptiness or emptiness condition on $T_\phi^\infty$, together
  with necessity for monotonic $\phi$.
- `Papers.arxiv_1010_5595.not_restrictionOfEvent_commonModal_ratEvent_le_outcome`: Theorem 2
  (label: `thm:epist`), failure of epistemic soundness in a singleton-partition standard knowledge
  model whenever some joint strategy outside $T_\phi^\infty$ is locally rational against singleton
  opponent beliefs.

## Source correspondence

- Section 2.2, Equation (1) (label: `equ:cb`, `az10-final.tex:362-367`):
  `mem_commonModal_iff_exists_isEvident`.
- Section 2.2, Equation (2) (label: `equ:ck`, `az10-final.tex:370-374`):
  `mem_commonModal_iff_exists_isEvident_of_refl`.
- Section 3, Theorem 1 (label: `thm:epist1`, `az10-final.tex:633-651`):
  - `(i)`: `restrictionOfEvent_ratEvent_inter_commonModal_le_outcome`.
  - `(ii)`: `restrictionOfEvent_commonModal_ratEvent_le_outcome`.
  - `(iii)` (repaired): `outcome_le_restrictionOfEvent_commonModal_ratEvent`,
    `outcome_eq_restrictionOfEvent_commonModal_ratEvent`,
    `exists_knowledgeSpace_outcome_le_iff`.
- Section 3, Theorem 2 (label: `thm:epist`, `az10-final.tex:803-814`):
  `not_restrictionOfEvent_commonModal_ratEvent_le_outcome`.

## Formalization notes

In Theorem 1(iii) (Section 3, `az10-final.tex:646-649`), the source states unconditionally that for
some standard knowledge model for $H$, $T_\phi^\infty \subseteq G_{K^* \mathbf{RAT}(\phi)}$,
asserting in the proof (`az10-final.tex:711-713`) that
$G_{G_1 \times \dots \times G_n} = (G_1, \dots, G_n)$ for $T_\phi^\infty = (G_1, \dots, G_n)$.
When at least one component $G_i$ is nonempty and another component $G_j$ is empty, the Cartesian
product $F = \prod_k G_k$ is empty, so $G_F = G_\emptyset = (\emptyset, \dots, \emptyset) \neq
T_\phi^\infty$. Moreover, whenever each $\phi_i$ is monotonic, Theorem 1(ii) forces
$K^* \mathbf{RAT}(\phi) = \emptyset$ and hence $G_{K^* \mathbf{RAT}(\phi)} = G_\emptyset =
(\emptyset, \dots, \emptyset)$ in every knowledge model, so the inclusion
$T_\phi^\infty \subseteq G_{K^* \mathbf{RAT}(\phi)}$ fails. Requiring
`(∀ i, (outcome (globalElimOp φ) i).Nonempty) ∨ (∀ i, outcome (globalElimOp φ) i = ∅)` repairs
the statement and is both sufficient (for arbitrary $\phi$) and necessary (for monotonic $\phi$).
-/

public section

namespace Papers.arxiv_1010_5595

section CommonModalityEvident

universe u v

/-- If `F` is evident under `P` and `F ⊆ E`, then `F ⊆ (modalBox P)^[k + 1] E` for every `k : ℕ`. -/
theorem subset_modalBox_iterate_of_isEvident {ι : Type u} {Ω : Type v} {P : ι → Ω → Set Ω}
    {F E : Set Ω} (hF : IsEvident P F) (hFE : F ⊆ E) :
    ∀ k : ℕ, F ⊆ (modalBox P)^[k + 1] E
  | 0 => hF.trans (modalBox_mono P hFE)
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact hF.trans (modalBox_mono P (subset_modalBox_iterate_of_isEvident hF hFE k))

/-- For any event `E`, the common-modality event `commonModal P E` is evident under `P`. -/
theorem isEvident_commonModal {ι : Type u} {Ω : Type v} (P : ι → Ω → Set Ω) (E : Set Ω) :
    IsEvident P (commonModal P E) := by
  intro ω hω i ω' hω'
  rw [mem_commonModal_iff] at hω ⊢
  intro k
  have hk := hω (k + 1)
  rw [Function.iterate_succ_apply'] at hk
  exact hk i hω'

/-- **Equation (1)** (label: `equ:cb`, `az10-final.tex:362-367`): evident-event
characterization of common modality: `ω ∈ □^* E` iff there exists an evident event `F` with
`ω ∈ F` and `F ⊆ □ E`. -/
theorem mem_commonModal_iff_exists_isEvident {ι : Type u} {Ω : Type v} {P : ι → Ω → Set Ω}
    {E : Set Ω} {ω : Ω} :
    ω ∈ commonModal P E ↔ ∃ F, IsEvident P F ∧ ω ∈ F ∧ F ⊆ modalBox P E := by
  constructor
  · intro hω
    exact ⟨commonModal P E, isEvident_commonModal P E, hω, commonModal_subset_modalBox P E⟩
  · rintro ⟨F, hF, hωF, hFE⟩
    rw [mem_commonModal_iff]
    intro k
    cases k with
    | zero => exact hFE hωF
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact subset_modalBox_iterate_of_isEvident hF hFE k hωF

/-- **Equation (2)** (label: `equ:ck`, `az10-final.tex:370-374`): evident-event
characterization of common knowledge: when `ι` is nonempty and every correspondence `P i` is
reflexive, `ω ∈ K^* E` iff there exists an evident event `F` with `ω ∈ F` and `F ⊆ E`. -/
theorem mem_commonModal_iff_exists_isEvident_of_refl {ι : Type u} {Ω : Type v} [Nonempty ι]
    {P : ι → Ω → Set Ω} (hrefl : ∀ i ω, ω ∈ P i ω) {E : Set Ω} {ω : Ω} :
    ω ∈ commonModal P E ↔ ∃ F, IsEvident P F ∧ ω ∈ F ∧ F ⊆ E := by
  rw [mem_commonModal_iff_exists_isEvident]
  constructor
  · rintro ⟨F, hF, hωF, hFbox⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨F, hF, hωF, hFbox.trans (modalBox_subset_self hrefl E i)⟩
  · rintro ⟨F, hF, hωF, hFE⟩
    exact ⟨F, hF, hωF, hF.trans (modalBox_mono P hFE)⟩

/-- When every `P i` is reflexive, common knowledge implies truth: `K^* E ⊆ E ∩ K^* E`. -/
theorem commonModal_subset_inter_commonModal_of_refl {ι : Type u} {Ω : Type v}
    {P : ι → Ω → Set Ω} (hrefl : ∀ i ω, ω ∈ P i ω) (E : Set Ω) (i : ι) :
    commonModal P E ⊆ E ∩ commonModal P E :=
  fun _ hω ↦ ⟨commonModal_subset_self hrefl E i hω, hω⟩

end CommonModalityEvident

section EpistemicTheorems

universe u v w

/-- If each $\phi_i$ is monotonic, $F$ is evident under $M.\mathrm{poss}$, and
$F \subseteq \mathbf{RAT}(\phi)$, then $G_F$ is a post-fixpoint of $T_\phi$. -/
theorem restrictionOfEvent_le_globalElimOp_of_isEvident {ι : Type u} {X : ι → Type v}
    {G : ∀ i, Set (X i)} (M : PossibilitySpace.{u, v, w} X G)
    {φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop}
    (hφ : ∀ i, IsMonotonicProp (φ i))
    {F : Set M.Ω} (hF : IsEvident M.poss F) (hFrat : F ⊆ ratEvent M φ) :
    restrictionOfEvent M F ≤ globalElimOp φ (restrictionOfEvent M F) := by
  rintro i _ ⟨ω, hωF, rfl⟩
  refine ⟨⟨ω, hωF, rfl⟩, ?_⟩
  have hrat : IsRationalAt M φ ω i := mem_ratEvent_iff.mp (hFrat hωF) i
  rw [isRationalAt_iff] at hrat
  have hsub : oppRestriction (restrictionOfEvent M (M.poss i ω)) i ⊆
      oppRestriction (restrictionOfEvent M F) i :=
    oppRestriction_mono (restrictionOfEvent_mono M (hF.poss_subset hωF i)) i
  exact (hφ i).mono hsub hrat

/-- Projecting a nonempty Cartesian product $\prod_i G_i$ in `standardPossibilitySpace` recovers
each component $G_i$. -/
theorem restrictionOfEvent_pi_eq_of_nonempty {ι : Type u} (X : ι → Type v)
    [∀ i, Nonempty (X i)] (P : ι → (∀ j, X j) → Set (∀ j, X j))
    {G : ∀ i, Set (X i)} (hne : ∀ i, (G i).Nonempty) :
    restrictionOfEvent (standardPossibilitySpace X P) (Set.pi Set.univ G) = G := by
  funext i
  ext sᵢ
  constructor
  · rintro ⟨ω, hω, rfl⟩
    exact hω i (Set.mem_univ i)
  · intro hsᵢ
    classical
    obtain ⟨s₀, hs₀⟩ := Classical.axiomOfChoice hne
    refine ⟨Function.update s₀ i sᵢ, fun j _ ↦ ?_, Function.update_self i sᵢ s₀⟩
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      exact hsᵢ
    · rw [Function.update_of_ne hji]
      exact hs₀ j

/-- **Theorem 1(i)** (label: `thm:epist1`, `az10-final.tex:633-639`): if each optimality property
$\phi_i$ is monotonic, then in every belief model for $H$, true common belief of $\phi$-rationality
implies that players only choose strategies surviving $T_\phi^\infty$:
$$G_{\mathbf{RAT}(\phi) \cap B^* \mathbf{RAT}(\phi)} \le T_\phi^\infty.$$ -/
theorem restrictionOfEvent_ratEvent_inter_commonModal_le_outcome {ι : Type u} {X : ι → Type v}
    (M : BeliefSpace.{u, v, w} X (fun _ ↦ Set.univ))
    {φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop}
    (hφ : ∀ i, IsMonotonicProp (φ i)) :
    restrictionOfEvent M.toPossibilitySpace
        (ratEvent M.toPossibilitySpace φ ∩ commonModal M.poss (ratEvent M.toPossibilitySpace φ)) ≤
      outcome (globalElimOp φ) := by
  let M₀ := M.toPossibilitySpace
  let R := ratEvent M₀ φ
  rintro i _ ⟨ω, ⟨hωR, hωB⟩, rfl⟩
  obtain ⟨F, hFev, hωF, hFbox⟩ := mem_commonModal_iff_exists_isEvident.mp hωB
  let F' : Set M₀.Ω := F ∩ R
  have hF'ev : IsEvident M₀.poss F' := by
    intro ω' ⟨hω'F, _⟩ j
    exact Set.subset_inter (hFev.poss_subset hω'F j) (hFbox hω'F j)
  have hpostfix : restrictionOfEvent M₀ F' ≤ globalElimOp φ (restrictionOfEvent M₀ F') :=
    restrictionOfEvent_le_globalElimOp_of_isEvident M₀ hφ hF'ev Set.inter_subset_right
  have hle : restrictionOfEvent M₀ F' ≤ outcome (globalElimOp φ) :=
    le_outcome_of_isPostFixpoint (globalElimOp_mono hφ) hpostfix
  exact hle i ⟨ω, ⟨hωF, hωR⟩, rfl⟩

/-- **Theorem 1(ii)** (label: `thm:epist1`, `az10-final.tex:641-644`): if each optimality property
$\phi_i$ is monotonic, then in every knowledge model for $H$, common knowledge of $\phi$-rationality
implies that players only choose strategies surviving $T_\phi^\infty$:
$$G_{K^* \mathbf{RAT}(\phi)} \le T_\phi^\infty.$$ -/
theorem restrictionOfEvent_commonModal_ratEvent_le_outcome {ι : Type u} {X : ι → Type v}
    (M : KnowledgeSpace.{u, v, w} X (fun _ ↦ Set.univ))
    {φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop}
    (hφ : ∀ i, IsMonotonicProp (φ i)) :
    restrictionOfEvent M.toPossibilitySpace
        (commonModal M.poss (ratEvent M.toPossibilitySpace φ)) ≤
      outcome (globalElimOp φ) := by
  intro i sᵢ hsᵢ
  have hsub := commonModal_subset_inter_commonModal_of_refl
    (fun j ω ↦ (M.isKnowledge j).mem_self ω) (ratEvent M.toPossibilitySpace φ) i
  have hsᵢ' : sᵢ ∈ restrictionOfEvent M.toBeliefSpace.toPossibilitySpace
      (ratEvent M.toBeliefSpace.toPossibilitySpace φ ∩
        commonModal M.toBeliefSpace.poss (ratEvent M.toBeliefSpace.toPossibilitySpace φ)) i :=
    restrictionOfEvent_mono M.toPossibilitySpace hsub i hsᵢ
  exact restrictionOfEvent_ratEvent_inter_commonModal_le_outcome M.toBeliefSpace hφ i hsᵢ'

/-- **Theorem 1(iii)** (label: `thm:epist1`, repaired; `az10-final.tex:646-649`): whenever
$T_\phi^\infty$ has either all components nonempty or all components empty, there exists a standard
knowledge model for $H$ (defined via the two-cell partition $\{F, \Omega \setminus F\}$ for
$F = \prod_i (T_\phi^\infty)_i$) such that
$$T_\phi^\infty \le G_{K^* \mathbf{RAT}(\phi)}.$$
Note that monotonicity of $\phi$ is not required for this direction. -/
theorem outcome_le_restrictionOfEvent_commonModal_ratEvent {ι : Type u} (X : ι → Type v)
    [∀ i, Nonempty (X i)]
    (φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop)
    (hunif : (∀ i, (outcome (globalElimOp φ) i).Nonempty) ∨
      (∀ i, outcome (globalElimOp φ) i = ∅)) :
    ∃ (P : ι → (∀ j, X j) → Set (∀ j, X j)) (hP : ∀ i, IsPossibilityKnowledge (P i)),
      outcome (globalElimOp φ) ≤
        restrictionOfEvent (standardKnowledgeSpace X P hP).toPossibilitySpace
          (commonModal (standardKnowledgeSpace X P hP).poss
            (ratEvent (standardKnowledgeSpace X P hP).toPossibilitySpace φ)) := by
  classical
  let G := outcome (globalElimOp φ)
  let F : Set (∀ j, X j) := Set.pi Set.univ G
  let P : ι → (∀ j, X j) → Set (∀ j, X j) := fun _ ω ↦ if ω ∈ F then F else Fᶜ
  have hP : ∀ i, IsPossibilityKnowledge (P i) := by
    intro i
    refine isPossibilityKnowledge_iff_mem_self_and_eq.mpr ⟨fun ω ↦ ?_, fun ω ω' hmem ↦ ?_⟩
    · by_cases hωF : ω ∈ F <;> simp [P, hωF]
    · by_cases hωF : ω ∈ F <;> by_cases hω'F : ω' ∈ F <;> simp_all [P]
  refine ⟨P, hP, ?_⟩
  rcases hunif with hnonempty | hemp
  · have hGF : restrictionOfEvent (standardPossibilitySpace X P) F = G :=
      restrictionOfEvent_pi_eq_of_nonempty X P hnonempty
    let F' : Set (standardKnowledgeSpace X P hP).Ω := F
    have hFev : IsEvident (standardKnowledgeSpace X P hP).poss F' := by
      intro ω hωF i
      have hPi : (standardKnowledgeSpace X P hP).poss i ω = F' := by
        change (if ω ∈ F then F else Fᶜ) = F
        split_ifs with hωF'
        · rfl
        · exact False.elim (hωF' hωF)
      rw [hPi]
    have hfix : Function.IsFixedPt (globalElimOp φ) G :=
      isFixedPt_outcome_of_contracting (globalElimOp_le φ)
    have hFrat : F' ⊆ ratEvent (standardKnowledgeSpace X P hP).toPossibilitySpace φ := by
      intro ω hωF
      rw [mem_ratEvent_iff]
      intro i
      rw [isRationalAt_iff]
      have hPi : (standardKnowledgeSpace X P hP).toPossibilitySpace.poss i ω = F' := by
        change (if ω ∈ F then F else Fᶜ) = F
        split_ifs with hωF'
        · rfl
        · exact False.elim (hωF' hωF)
      rw [hPi]
      have hGF' : restrictionOfEvent (standardKnowledgeSpace X P hP).toPossibilitySpace F' = G :=
        hGF
      rw [hGF']
      have hmemGi : ω i ∈ G i := hωF i (Set.mem_univ i)
      have hmemFix : ω i ∈ globalElimOp φ G i := hfix.symm ▸ hmemGi
      exact (mem_globalElimOp_iff.mp hmemFix).2
    have hFcommon :
        F' ⊆ commonModal (standardKnowledgeSpace X P hP).poss
          (ratEvent (standardKnowledgeSpace X P hP).toPossibilitySpace φ) := by
      intro ω hωF
      rw [mem_commonModal_iff]
      intro k
      exact subset_modalBox_iterate_of_isEvident hFev hFrat k hωF
    have hGF' : restrictionOfEvent (standardKnowledgeSpace X P hP).toPossibilitySpace F' = G := hGF
    calc
      outcome (globalElimOp φ) =
          restrictionOfEvent (standardKnowledgeSpace X P hP).toPossibilitySpace F' := hGF'.symm
      _ ≤ restrictionOfEvent (standardKnowledgeSpace X P hP).toPossibilitySpace
            (commonModal (standardKnowledgeSpace X P hP).poss
              (ratEvent (standardKnowledgeSpace X P hP).toPossibilitySpace φ)) :=
          restrictionOfEvent_mono (standardKnowledgeSpace X P hP).toPossibilitySpace hFcommon
  · intro i sᵢ hsᵢ
    rw [hemp i] at hsᵢ
    exact False.elim hsᵢ

/-- **Theorem 1(iii)** (label: `thm:epist1`, equality; `az10-final.tex:646-649`): exact equality
$G_{K^* \mathbf{RAT}(\phi)} = T_\phi^\infty$ in the two-cell standard knowledge model when each
$\phi_i$ is monotonic and $T_\phi^\infty$ has either all components nonempty or all components
empty. -/
theorem outcome_eq_restrictionOfEvent_commonModal_ratEvent {ι : Type u} (X : ι → Type v)
    [∀ i, Nonempty (X i)]
    {φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop}
    (hφ : ∀ i, IsMonotonicProp (φ i))
    (hunif : (∀ i, (outcome (globalElimOp φ) i).Nonempty) ∨
      (∀ i, outcome (globalElimOp φ) i = ∅)) :
    ∃ (P : ι → (∀ j, X j) → Set (∀ j, X j)) (hP : ∀ i, IsPossibilityKnowledge (P i)),
      restrictionOfEvent (standardKnowledgeSpace X P hP).toPossibilitySpace
          (commonModal (standardKnowledgeSpace X P hP).poss
            (ratEvent (standardKnowledgeSpace X P hP).toPossibilitySpace φ)) =
        outcome (globalElimOp φ) := by
  obtain ⟨P, hP, hle⟩ := outcome_le_restrictionOfEvent_commonModal_ratEvent X φ hunif
  refine ⟨P, hP, le_antisymm ?_ hle⟩
  exact restrictionOfEvent_commonModal_ratEvent_le_outcome (standardKnowledgeSpace X P hP) hφ

/-- **Theorem 1(iii)** (label: `thm:epist1`, necessity and sufficiency; `az10-final.tex:646-649`):
for monotonic optimality properties, there exists a knowledge model $M$ with
$T_\phi^\infty \le G_{K^* \mathbf{RAT}(\phi)}$ if and only if $T_\phi^\infty$ has either all
components nonempty or all components empty. -/
theorem exists_knowledgeSpace_outcome_le_iff {ι : Type u} (X : ι → Type v)
    [∀ i, Nonempty (X i)]
    {φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop}
    (hφ : ∀ i, IsMonotonicProp (φ i)) :
    (∃ (M : KnowledgeSpace.{u, v, max u v} X (fun _ ↦ Set.univ)),
      outcome (globalElimOp φ) ≤
        restrictionOfEvent M.toPossibilitySpace
          (commonModal M.poss (ratEvent M.toPossibilitySpace φ))) ↔
      (∀ i, (outcome (globalElimOp φ) i).Nonempty) ∨
        (∀ i, outcome (globalElimOp φ) i = ∅) := by
  constructor
  · rintro ⟨M, hle⟩
    let E := commonModal M.poss (ratEvent M.toPossibilitySpace φ)
    have hsound : restrictionOfEvent M.toPossibilitySpace E ≤ outcome (globalElimOp φ) :=
      restrictionOfEvent_commonModal_ratEvent_le_outcome M hφ
    by_cases hE : E.Nonempty
    · obtain ⟨ω, hωE⟩ := hE
      exact Or.inl fun i ↦ ⟨M.strategy i ω, hsound i ⟨ω, hωE, rfl⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hE
      refine Or.inr fun i ↦ ?_
      have hi : outcome (globalElimOp φ) i ⊆ ∅ := by
        calc
          outcome (globalElimOp φ) i ⊆ restrictionOfEvent M.toPossibilitySpace E i := hle i
          _ = ∅ := by simp only [E, hE, restrictionOfEvent_empty]
      exact Set.subset_empty_iff.mp hi
  · intro hunif
    obtain ⟨P, hP, hle⟩ := outcome_le_restrictionOfEvent_commonModal_ratEvent X φ hunif
    exact ⟨standardKnowledgeSpace X P hP, hle⟩

/-- **Theorem 2** (label: `thm:epist`, `az10-final.tex:803-814`): if there exists a joint strategy
$s \notin T_\phi^\infty$ such that $\phi_i(s_i, H_i, (\{s_j\}_{j \neq i}))$ holds for every player
$i$, then in the singleton-partition standard knowledge model ($P_i(\omega) = \{\omega\}$), the
inclusion $G_{K^* \mathbf{RAT}(\phi)} \le T_\phi^\infty$ fails. -/
theorem not_restrictionOfEvent_commonModal_ratEvent_le_outcome {ι : Type u} (X : ι → Type v)
    [∀ i, Nonempty (X i)]
    (φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop)
    (hs : ∃ s : ∀ j, X j,
      (∃ i, s i ∉ outcome (globalElimOp φ) i) ∧
        ∀ i, φ i (s i) Set.univ (singletonOppSet i s)) :
    ∃ (P : ι → (∀ j, X j) → Set (∀ j, X j)) (hP : ∀ i, IsPossibilityKnowledge (P i)),
      ¬ (restrictionOfEvent (standardKnowledgeSpace X P hP).toPossibilitySpace
          (commonModal (standardKnowledgeSpace X P hP).poss
            (ratEvent (standardKnowledgeSpace X P hP).toPossibilitySpace φ)) ≤
        outcome (globalElimOp φ)) := by
  let P : ι → (∀ j, X j) → Set (∀ j, X j) := fun _ ω ↦ {ω}
  have hP : ∀ i, IsPossibilityKnowledge (P i) := by
    intro i
    refine isPossibilityKnowledge_iff_mem_self_and_eq.mpr ⟨fun ω ↦ Set.mem_singleton ω, ?_⟩
    intro ω ω' hmem
    rw [Set.mem_singleton_iff] at hmem
    subst hmem
    rfl
  refine ⟨P, hP, ?_⟩
  obtain ⟨s, ⟨i₀, hsi₀⟩, hrat_s⟩ := hs
  let s' : (standardKnowledgeSpace X P hP).Ω := s
  have hs_rat : s' ∈ ratEvent (standardKnowledgeSpace X P hP).toPossibilitySpace φ := by
    rw [mem_ratEvent_iff]
    intro i
    rw [isRationalAt_iff]
    have hPi : (standardKnowledgeSpace X P hP).toPossibilitySpace.poss i s' = {s'} := rfl
    have hGPi : restrictionOfEvent (standardKnowledgeSpace X P hP).toPossibilitySpace
        ((standardKnowledgeSpace X P hP).toPossibilitySpace.poss i s') = fun j ↦ {s j} := by
      rw [hPi, restrictionOfEvent_singleton]
      rfl
    rw [hGPi]
    exact hrat_s i
  have hev_s : IsEvident (standardKnowledgeSpace X P hP).poss {s'} := by
    intro ω hω i
    rw [Set.mem_singleton_iff] at hω
    subst hω
    exact Set.Subset.rfl
  have hs_common : s' ∈ commonModal (standardKnowledgeSpace X P hP).poss
      (ratEvent (standardKnowledgeSpace X P hP).toPossibilitySpace φ) := by
    rw [mem_commonModal_iff]
    intro k
    exact subset_modalBox_iterate_of_isEvident hev_s (Set.singleton_subset_iff.mpr hs_rat) k
      (Set.mem_singleton s')
  intro hle
  exact hsi₀ (hle i₀ ⟨s', hs_common, rfl⟩)

end EpistemicTheorems

end Papers.arxiv_1010_5595
