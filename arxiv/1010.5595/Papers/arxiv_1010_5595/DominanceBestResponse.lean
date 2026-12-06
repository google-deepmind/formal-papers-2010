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

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.NashEquilibrium
public import Papers.arxiv_1010_5595.EpistemicTheorems

import PaperLib.Optimization.GameTheory.ZeroSum

/-!
# Dominance, Best Responses, and Epistemic Consequences

This module formalizes the game-theoretic optimality properties of Section 4 and the epistemic
consequences for iterated elimination of strictly dominated strategies in Section 5 of Apt and
Zvesper (*The Role of Monotonicity in the Epistemic Analysis of Strategic Games*,
`arXiv:1010.5595v1`) under standard Lean axioms:

## Main declarations

- `Papers.arxiv_1010_5595.strictDomProp`, `Papers.arxiv_1010_5595.weakDomProp`,
  `Papers.arxiv_1010_5595.mixedStrictDomProp`, `Papers.arxiv_1010_5595.mixedWeakDomProp`:
  pure and mixed strict and weak dominance optimality properties ($sd_i, wd_i, msd_i, mwd_i$),
  with `strictDomProp_iff_not_exists_strictlyDominatesOn` bridging to
  `GameTheory.StrictlyDominatesOn`.
- `Papers.arxiv_1010_5595.bestRespPointProp`, `Papers.arxiv_1010_5595.bestRespIndepProp`,
  `Papers.arxiv_1010_5595.bestRespCorrProp`: point-belief, independent-belief, and
  correlated-belief best-response properties ($brp_i, bri_i, brc_i$) over `Convexity.StdSimplex`,
  with `bestRespPointProp_iff_exists_isBestResponseOn` bridging to `GameTheory.IsBestResponseOn`.
- `Papers.arxiv_1010_5595.isMonotonicProp_strictDomProp`,
  `Papers.arxiv_1010_5595.isMonotonicProp_mixedStrictDomProp`,
  `Papers.arxiv_1010_5595.isMonotonicProp_bestRespPointProp`,
  `Papers.arxiv_1010_5595.isMonotonicProp_bestRespIndepProp`,
  `Papers.arxiv_1010_5595.isMonotonicProp_bestRespCorrProp`: Lemma 2 (label: `lem:mono`),
  monotonicity of $sd_i, msd_i$, and all three flavours of $br_i$.
- `Papers.arxiv_1010_5595.bestRespCorrProp_iff_mixedStrictDomProp`,
  `Papers.arxiv_1010_5595.localElimOp_bestRespCorr_eq_mixedStrictDom`: equivalence between
  best responses to correlated beliefs and non-strictly-dominated strategies under mixed
  strategies in finite games (Pearce 1984 / Osborne–Rubinstein 1994), proved unconditionally from
  von Neumann's minimax theorem (`GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff`).
- `Papers.arxiv_1010_5595.corollary1_belief`, `Papers.arxiv_1010_5595.corollary1_knowledge`:
  Corollary 1 (label: `thm:just`), true common belief and common knowledge of point-belief
  best-response rationality imply survival under customary local iterated elimination of strictly
  dominated strategies ($U_{\mathit{sd}}^\infty$) in arbitrary strategic games.
- `Papers.arxiv_1010_5595.corollary2_belief_point`,
  `Papers.arxiv_1010_5595.corollary2_belief_indep`,
  `Papers.arxiv_1010_5595.corollary2_belief_corr`,
  `Papers.arxiv_1010_5595.corollary2_knowledge_point`,
  `Papers.arxiv_1010_5595.corollary2_knowledge_indep`,
  `Papers.arxiv_1010_5595.corollary2_knowledge_corr`: Corollary 2 (label: `thm:just1`), true
  common belief and common knowledge of point-, independent-, or correlated-belief best-response
  rationality in finite games imply survival under customary local iterated elimination of
  strategies strictly dominated by mixed strategies ($U_{\mathit{msd}}^\infty$).

## Source correspondence

- Section 4 definitions (`az10-final.tex:842-909`): `strictDomProp`, `weakDomProp`,
  `mixedPureExpPayoff`, `mixedStrictDomProp`, `mixedWeakDomProp`, `corrExpPayoff`,
  `indepExpPayoff`, `bestRespPointProp`, `bestRespIndepProp`, `bestRespCorrProp`.
- Section 4, Lemma 2 (label: `lem:mono`, `az10-final.tex:927-931`):
  `isMonotonicProp_strictDomProp`, `isMonotonicProp_mixedStrictDomProp`,
  `isMonotonicProp_bestRespPointProp`, `isMonotonicProp_bestRespIndepProp`,
  `isMonotonicProp_bestRespCorrProp`.
- Section 5, Corollary 1 (label: `thm:just`, `az10-final.tex:1069-1093`):
  `corollary1_belief`, `corollary1_knowledge`.
- Section 5, Corollary 2 (label: `thm:just1`, `az10-final.tex:1141-1156`):
  `corollary2_belief_point`, `corollary2_belief_indep`, `corollary2_belief_corr`,
  `corollary2_knowledge_point`, `corollary2_knowledge_indep`, `corollary2_knowledge_corr`.
-/

public section

namespace Papers.arxiv_1010_5595

section SimplexPushforward

/-- Push forward a distribution on `α` along an injective map `f : α → β`. -/
@[expose] noncomputable def mapStdSimplex {α β : Type*} (f : α → β) (m : Convexity.StdSimplex ℝ α) :
    Convexity.StdSimplex ℝ β where
  weights := m.weights.mapDomain f
  nonneg _ := Finsupp.mapDomain_nonneg m.nonneg _
  total := by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact m.total

/-- Integrating a function against `mapStdSimplex f m` pulls back to integrating `g ∘ f` against
`m`. -/
theorem sum_mapStdSimplex_weights {α β : Type*} (f : α → β) (m : Convexity.StdSimplex ℝ α)
    (g : β → ℝ) :
    (mapStdSimplex f m).weights.sum (fun b r ↦ r * g b) =
      m.weights.sum (fun a r ↦ r * g (f a)) := by
  unfold mapStdSimplex
  exact Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Integrating against the point-mass distribution `Convexity.StdSimplex.single a` evaluates at
`a`. -/
private lemma sum_single_weights {α : Type*} (a : α) (g : α → ℝ) :
    (Convexity.StdSimplex.single a).weights.sum (fun x r ↦ r * g x) = g a := by
  rw [Convexity.StdSimplex.single, Finsupp.sum_single_index (zero_mul (g a)), one_mul]

end SimplexPushforward

section DominanceAndBestResponseDefs

universe u v

variable {ι : Type u} {X : ι → Type v} [DecidableEq ι]

/-- Pure-strategy strict dominance optimality property $sd_i(s_i, A_i, B)$: no strategy
$s'_i \in A_i$ strictly dominates $s_i$ across all opponent profiles $s_{-i} \in B$. -/
@[expose] def strictDomProp (p : ι → (∀ j, X j) → ℝ) (i : ι) (sᵢ : X i) (Aᵢ : Set (X i))
    (B : Set (OppStrategies X i)) : Prop :=
  ¬ ∃ s'ᵢ ∈ Aᵢ, ∀ sOpp ∈ B, p i (joinStrategy i s'ᵢ sOpp) > p i (joinStrategy i sᵢ sOpp)

/-- Definitional expansion of `strictDomProp`. -/
lemma strictDomProp_def (p : ι → (∀ j, X j) → ℝ) (i : ι) (sᵢ : X i) (Aᵢ : Set (X i))
    (B : Set (OppStrategies X i)) :
    strictDomProp p i sᵢ Aᵢ B =
      (¬ ∃ s'ᵢ ∈ Aᵢ, ∀ sOpp ∈ B, p i (joinStrategy i s'ᵢ sOpp) > p i (joinStrategy i sᵢ sOpp)) :=
  rfl

/-- Logical characterization of `strictDomProp`. -/
@[simp, grind =]
theorem strictDomProp_iff {p : ι → (∀ j, X j) → ℝ} {i : ι} {sᵢ : X i} {Aᵢ : Set (X i)}
    {B : Set (OppStrategies X i)} :
    strictDomProp p i sᵢ Aᵢ B ↔
      ¬ ∃ s'ᵢ ∈ Aᵢ, ∀ sOpp ∈ B, p i (joinStrategy i s'ᵢ sOpp) > p i (joinStrategy i sᵢ sOpp) :=
  Iff.rfl

/-- Bridge between `strictDomProp` on a game restriction $G$ and `GameTheory.StrictlyDominatesOn`
when $s_i \in G_i$. -/
theorem strictDomProp_iff_not_exists_strictlyDominatesOn {p : ι → (∀ j, X j) → ℝ}
    {G : ∀ j, Set (X j)} {i : ι} {sᵢ : X i} (hsᵢ : sᵢ ∈ G i) :
    strictDomProp p i sᵢ (G i) (oppRestriction G i) ↔
      ¬ ∃ s'ᵢ : X i, GameTheory.StrictlyDominatesOn G p i s'ᵢ sᵢ := by
  rw [strictDomProp_iff]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨s'ᵢ, hs'ᵢ, hdom⟩
    refine ⟨s'ᵢ, hs'ᵢ, hsᵢ, fun x hx ↦ ?_⟩
    rw [← joinStrategy_oppProj_eq_update i sᵢ x, ← joinStrategy_oppProj_eq_update i s'ᵢ x]
    exact hdom (oppProj i x) (oppProj_mem_oppRestriction hx i)
  · rintro ⟨s'ᵢ, hs'ᵢ, -, hdom⟩
    refine ⟨s'ᵢ, hs'ᵢ, fun sOpp hsOpp ↦ ?_⟩
    have hmem : joinStrategy i sᵢ sOpp ∈ Set.pi Set.univ G :=
      joinStrategy_mem_pi_iff.mpr ⟨hsᵢ, hsOpp⟩
    have hlt := hdom (joinStrategy i sᵢ sOpp) hmem
    simp only [joinStrategy_update_self] at hlt
    exact hlt

/-- Pure-strategy weak dominance optimality property $wd_i(s_i, A_i, B)$: no strategy
$s'_i \in A_i$ weakly dominates $s_i$ on $B$. -/
@[expose] def weakDomProp (p : ι → (∀ j, X j) → ℝ) (i : ι) (sᵢ : X i) (Aᵢ : Set (X i))
    (B : Set (OppStrategies X i)) : Prop :=
  ¬ ∃ s'ᵢ ∈ Aᵢ,
    (∀ sOpp ∈ B, p i (joinStrategy i s'ᵢ sOpp) ≥ p i (joinStrategy i sᵢ sOpp)) ∧
      ∃ sOpp ∈ B, p i (joinStrategy i s'ᵢ sOpp) > p i (joinStrategy i sᵢ sOpp)

/-- Definitional expansion of `weakDomProp`. -/
lemma weakDomProp_def (p : ι → (∀ j, X j) → ℝ) (i : ι) (sᵢ : X i) (Aᵢ : Set (X i))
    (B : Set (OppStrategies X i)) :
    weakDomProp p i sᵢ Aᵢ B =
      (¬ ∃ s'ᵢ ∈ Aᵢ,
        (∀ sOpp ∈ B, p i (joinStrategy i s'ᵢ sOpp) ≥ p i (joinStrategy i sᵢ sOpp)) ∧
          ∃ sOpp ∈ B, p i (joinStrategy i s'ᵢ sOpp) > p i (joinStrategy i sᵢ sOpp)) :=
  rfl

/-- Logical characterization of `weakDomProp`. -/
@[simp, grind =]
theorem weakDomProp_iff {p : ι → (∀ j, X j) → ℝ} {i : ι} {sᵢ : X i} {Aᵢ : Set (X i)}
    {B : Set (OppStrategies X i)} :
    weakDomProp p i sᵢ Aᵢ B ↔
      ¬ ∃ s'ᵢ ∈ Aᵢ,
        (∀ sOpp ∈ B, p i (joinStrategy i s'ᵢ sOpp) ≥ p i (joinStrategy i sᵢ sOpp)) ∧
          ∃ sOpp ∈ B, p i (joinStrategy i s'ᵢ sOpp) > p i (joinStrategy i sᵢ sOpp) :=
  Iff.rfl

/-- Expected payoff $p_i(m'_i, s_{-i})$ of a mixed strategy $m'_i \in \Delta A_i$ against an
opponent profile $s_{-i}$. -/
@[expose] noncomputable def mixedPureExpPayoff (p : ι → (∀ j, X j) → ℝ) (i : ι) {Aᵢ : Set (X i)}
    (m'ᵢ : Convexity.StdSimplex ℝ Aᵢ) (sOpp : OppStrategies X i) : ℝ :=
  m'ᵢ.weights.sum (fun a r ↦ r * p i (joinStrategy i a.1 sOpp))

/-- Definitional expansion of `mixedPureExpPayoff`. -/
lemma mixedPureExpPayoff_def (p : ι → (∀ j, X j) → ℝ) (i : ι) {Aᵢ : Set (X i)}
    (m'ᵢ : Convexity.StdSimplex ℝ Aᵢ) (sOpp : OppStrategies X i) :
    mixedPureExpPayoff p i m'ᵢ sOpp =
      m'ᵢ.weights.sum (fun a r ↦ r * p i (joinStrategy i a.1 sOpp)) :=
  rfl

/-- Evaluating `mixedPureExpPayoff` at a pure vertex `StdSimplex.single ⟨s'ᵢ, hs'ᵢ⟩` recovers
$p_i(s'_i, s_{-i})$. -/
@[simp]
theorem mixedPureExpPayoff_single (p : ι → (∀ j, X j) → ℝ) (i : ι) {Aᵢ : Set (X i)}
    {s'ᵢ : X i} (hs'ᵢ : s'ᵢ ∈ Aᵢ) (sOpp : OppStrategies X i) :
    mixedPureExpPayoff p i (Convexity.StdSimplex.single ⟨s'ᵢ, hs'ᵢ⟩) sOpp =
      p i (joinStrategy i s'ᵢ sOpp) := by
  unfold mixedPureExpPayoff
  exact sum_single_weights (⟨s'ᵢ, hs'ᵢ⟩ : Aᵢ) (fun a : Aᵢ ↦ p i (joinStrategy i a.1 sOpp))

/-- Mixed-strategy strict dominance optimality property $msd_i(s_i, A_i, B)$: no mixed strategy
$m'_i \in \Delta A_i$ strictly dominates $s_i$ across all $s_{-i} \in B$. -/
@[expose] def mixedStrictDomProp (p : ι → (∀ j, X j) → ℝ) (i : ι) (sᵢ : X i) (Aᵢ : Set (X i))
    (B : Set (OppStrategies X i)) : Prop :=
  ¬ ∃ m'ᵢ : Convexity.StdSimplex ℝ Aᵢ,
    ∀ sOpp ∈ B, mixedPureExpPayoff p i m'ᵢ sOpp > p i (joinStrategy i sᵢ sOpp)

/-- Definitional expansion of `mixedStrictDomProp`. -/
lemma mixedStrictDomProp_def (p : ι → (∀ j, X j) → ℝ) (i : ι) (sᵢ : X i) (Aᵢ : Set (X i))
    (B : Set (OppStrategies X i)) :
    mixedStrictDomProp p i sᵢ Aᵢ B =
      (¬ ∃ m'ᵢ : Convexity.StdSimplex ℝ Aᵢ,
        ∀ sOpp ∈ B, mixedPureExpPayoff p i m'ᵢ sOpp > p i (joinStrategy i sᵢ sOpp)) :=
  rfl

/-- Logical characterization of `mixedStrictDomProp`. -/
@[simp, grind =]
theorem mixedStrictDomProp_iff {p : ι → (∀ j, X j) → ℝ} {i : ι} {sᵢ : X i} {Aᵢ : Set (X i)}
    {B : Set (OppStrategies X i)} :
    mixedStrictDomProp p i sᵢ Aᵢ B ↔
      ¬ ∃ m'ᵢ : Convexity.StdSimplex ℝ Aᵢ,
        ∀ sOpp ∈ B, mixedPureExpPayoff p i m'ᵢ sOpp > p i (joinStrategy i sᵢ sOpp) :=
  Iff.rfl

/-- Mixed-strategy weak dominance optimality property $mwd_i(s_i, A_i, B)$: no mixed strategy
$m'_i \in \Delta A_i$ weakly dominates $s_i$ on $B$. -/
@[expose] def mixedWeakDomProp (p : ι → (∀ j, X j) → ℝ) (i : ι) (sᵢ : X i) (Aᵢ : Set (X i))
    (B : Set (OppStrategies X i)) : Prop :=
  ¬ ∃ m'ᵢ : Convexity.StdSimplex ℝ Aᵢ,
    (∀ sOpp ∈ B, mixedPureExpPayoff p i m'ᵢ sOpp ≥ p i (joinStrategy i sᵢ sOpp)) ∧
      ∃ sOpp ∈ B, mixedPureExpPayoff p i m'ᵢ sOpp > p i (joinStrategy i sᵢ sOpp)

/-- Definitional expansion of `mixedWeakDomProp`. -/
lemma mixedWeakDomProp_def (p : ι → (∀ j, X j) → ℝ) (i : ι) (sᵢ : X i) (Aᵢ : Set (X i))
    (B : Set (OppStrategies X i)) :
    mixedWeakDomProp p i sᵢ Aᵢ B =
      (¬ ∃ m'ᵢ : Convexity.StdSimplex ℝ Aᵢ,
        (∀ sOpp ∈ B, mixedPureExpPayoff p i m'ᵢ sOpp ≥ p i (joinStrategy i sᵢ sOpp)) ∧
          ∃ sOpp ∈ B, mixedPureExpPayoff p i m'ᵢ sOpp > p i (joinStrategy i sᵢ sOpp)) :=
  rfl

/-- Logical characterization of `mixedWeakDomProp`. -/
@[simp, grind =]
theorem mixedWeakDomProp_iff {p : ι → (∀ j, X j) → ℝ} {i : ι} {sᵢ : X i} {Aᵢ : Set (X i)}
    {B : Set (OppStrategies X i)} :
    mixedWeakDomProp p i sᵢ Aᵢ B ↔
      ¬ ∃ m'ᵢ : Convexity.StdSimplex ℝ Aᵢ,
        (∀ sOpp ∈ B, mixedPureExpPayoff p i m'ᵢ sOpp ≥ p i (joinStrategy i sᵢ sOpp)) ∧
          ∃ sOpp ∈ B, mixedPureExpPayoff p i m'ᵢ sOpp > p i (joinStrategy i sᵢ sOpp) :=
  Iff.rfl

/-- Expected payoff $p_i(s'_i, \mu_i)$ against a correlated belief $\mu_i \in \Delta B$. -/
@[expose] noncomputable def corrExpPayoff (p : ι → (∀ j, X j) → ℝ) (i : ι) (s'ᵢ : X i)
    {B : Set (OppStrategies X i)} (μᵢ : Convexity.StdSimplex ℝ B) : ℝ :=
  μᵢ.weights.sum (fun b r ↦ r * p i (joinStrategy i s'ᵢ b.1))

/-- Definitional expansion of `corrExpPayoff`. -/
lemma corrExpPayoff_def (p : ι → (∀ j, X j) → ℝ) (i : ι) (s'ᵢ : X i)
    {B : Set (OppStrategies X i)} (μᵢ : Convexity.StdSimplex ℝ B) :
    corrExpPayoff p i s'ᵢ μᵢ = μᵢ.weights.sum (fun b r ↦ r * p i (joinStrategy i s'ᵢ b.1)) :=
  rfl

/-- Evaluating `corrExpPayoff` at a point-mass belief `StdSimplex.single ⟨sOpp, hsOpp⟩` recovers
$p_i(s'_i, s_{-i})$. -/
@[simp]
theorem corrExpPayoff_single (p : ι → (∀ j, X j) → ℝ) (i : ι) (s'ᵢ : X i)
    {B : Set (OppStrategies X i)} {sOpp : OppStrategies X i} (hsOpp : sOpp ∈ B) :
    corrExpPayoff p i s'ᵢ (Convexity.StdSimplex.single ⟨sOpp, hsOpp⟩) =
      p i (joinStrategy i s'ᵢ sOpp) := by
  unfold corrExpPayoff
  exact sum_single_weights (⟨sOpp, hsOpp⟩ : B) (fun b : B ↦ p i (joinStrategy i s'ᵢ b.1))

/-- Point-belief best-response property $brp_i(s_i, A_i, B)$: there exists an opponent profile
$s_{-i} \in B$ against which $s_i$ maximizes player $i$'s payoff over $A_i$. -/
@[expose] def bestRespPointProp (p : ι → (∀ j, X j) → ℝ) (i : ι) (sᵢ : X i) (Aᵢ : Set (X i))
    (B : Set (OppStrategies X i)) : Prop :=
  ∃ sOpp ∈ B, ∀ s'ᵢ ∈ Aᵢ, p i (joinStrategy i sᵢ sOpp) ≥ p i (joinStrategy i s'ᵢ sOpp)

/-- Definitional expansion of `bestRespPointProp`. -/
lemma bestRespPointProp_def (p : ι → (∀ j, X j) → ℝ) (i : ι) (sᵢ : X i) (Aᵢ : Set (X i))
    (B : Set (OppStrategies X i)) :
    bestRespPointProp p i sᵢ Aᵢ B =
      (∃ sOpp ∈ B, ∀ s'ᵢ ∈ Aᵢ, p i (joinStrategy i sᵢ sOpp) ≥ p i (joinStrategy i s'ᵢ sOpp)) :=
  rfl

/-- Logical characterization of `bestRespPointProp`. -/
@[simp, grind =]
theorem bestRespPointProp_iff {p : ι → (∀ j, X j) → ℝ} {i : ι} {sᵢ : X i} {Aᵢ : Set (X i)}
    {B : Set (OppStrategies X i)} :
    bestRespPointProp p i sᵢ Aᵢ B ↔
      ∃ sOpp ∈ B, ∀ s'ᵢ ∈ Aᵢ, p i (joinStrategy i sᵢ sOpp) ≥ p i (joinStrategy i s'ᵢ sOpp) :=
  Iff.rfl

/-- Bridge between `bestRespPointProp` on a game restriction $G$ and `GameTheory.IsBestResponseOn`
when $s_i \in G_i$. -/
theorem bestRespPointProp_iff_exists_isBestResponseOn {p : ι → (∀ j, X j) → ℝ}
    {G : ∀ j, Set (X j)} {i : ι} {sᵢ : X i} (hsᵢ : sᵢ ∈ G i) :
    bestRespPointProp p i sᵢ (G i) (oppRestriction G i) ↔
      ∃ x ∈ Set.pi Set.univ G, x i = sᵢ ∧ GameTheory.IsBestResponseOn G p i x sᵢ := by
  constructor
  · rintro ⟨sOpp, hsOpp, hbr⟩
    refine ⟨joinStrategy i sᵢ sOpp, joinStrategy_mem_pi_iff.mpr ⟨hsᵢ, hsOpp⟩,
      joinStrategy_self i sᵢ sOpp, hsᵢ, fun z hz ↦ ?_⟩
    simp only [joinStrategy_update_self]
    exact hbr z hz
  · rintro ⟨x, hx, rfl, -, hbr⟩
    refine ⟨oppProj i x, oppProj_mem_oppRestriction hx i, fun z hz ↦ ?_⟩
    have hle := hbr z hz
    simp only [Function.update_eq_self] at hle
    rw [joinStrategy_oppProj]
    exact hle

/-- Correlated-belief best-response property $brc_i(s_i, A_i, B)$: there exists a correlated belief
$\mu_i \in \Delta B$ against which $s_i$ maximizes expected payoff over $A_i$. -/
@[expose] def bestRespCorrProp (p : ι → (∀ j, X j) → ℝ) (i : ι) (sᵢ : X i) (Aᵢ : Set (X i))
    (B : Set (OppStrategies X i)) : Prop :=
  ∃ μᵢ : Convexity.StdSimplex ℝ B,
    ∀ s'ᵢ ∈ Aᵢ, corrExpPayoff p i sᵢ μᵢ ≥ corrExpPayoff p i s'ᵢ μᵢ

/-- Definitional expansion of `bestRespCorrProp`. -/
lemma bestRespCorrProp_def (p : ι → (∀ j, X j) → ℝ) (i : ι) (sᵢ : X i) (Aᵢ : Set (X i))
    (B : Set (OppStrategies X i)) :
    bestRespCorrProp p i sᵢ Aᵢ B =
      (∃ μᵢ : Convexity.StdSimplex ℝ B,
        ∀ s'ᵢ ∈ Aᵢ, corrExpPayoff p i sᵢ μᵢ ≥ corrExpPayoff p i s'ᵢ μᵢ) :=
  rfl

/-- Logical characterization of `bestRespCorrProp`. -/
@[simp, grind =]
theorem bestRespCorrProp_iff {p : ι → (∀ j, X j) → ℝ} {i : ι} {sᵢ : X i} {Aᵢ : Set (X i)}
    {B : Set (OppStrategies X i)} :
    bestRespCorrProp p i sᵢ Aᵢ B ↔
      ∃ μᵢ : Convexity.StdSimplex ℝ B,
        ∀ s'ᵢ ∈ Aᵢ, corrExpPayoff p i sᵢ μᵢ ≥ corrExpPayoff p i s'ᵢ μᵢ :=
  Iff.rfl

/-- Expected payoff $p_i(s'_i, (m_j)_{j \neq i})$ against an independent mixed strategy profile
of player $i$'s opponents in a finite game. -/
@[expose] noncomputable def indepExpPayoff [Fintype ι] [∀ j, Fintype (X j)] (p : ι → (∀ j, X j) → ℝ)
    (i : ι) (s'ᵢ : X i) (mOpp : ∀ j : {j // j ≠ i}, Convexity.StdSimplex ℝ (X j.1)) : ℝ :=
  ∑ sOpp : OppStrategies X i,
    (∏ j : {j // j ≠ i}, (mOpp j).weights (sOpp j)) * p i (joinStrategy i s'ᵢ sOpp)

/-- Definitional expansion of `indepExpPayoff`. -/
lemma indepExpPayoff_def [Fintype ι] [∀ j, Fintype (X j)] (p : ι → (∀ j, X j) → ℝ)
    (i : ι) (s'ᵢ : X i) (mOpp : ∀ j : {j // j ≠ i}, Convexity.StdSimplex ℝ (X j.1)) :
    indepExpPayoff p i s'ᵢ mOpp =
      ∑ sOpp : OppStrategies X i,
        (∏ j : {j // j ≠ i}, (mOpp j).weights (sOpp j)) * p i (joinStrategy i s'ᵢ sOpp) :=
  rfl

/-- Evaluating `indepExpPayoff` at a tuple of pure point-mass distributions recovers
$p_i(s'_i, s_{-i})$. -/
@[simp]
theorem indepExpPayoff_single [Fintype ι] [∀ j, Fintype (X j)] (p : ι → (∀ j, X j) → ℝ)
    (i : ι) (s'ᵢ : X i) (sOpp : OppStrategies X i) :
    indepExpPayoff p i s'ᵢ (fun j ↦ Convexity.StdSimplex.single (sOpp j)) =
      p i (joinStrategy i s'ᵢ sOpp) := by
  rw [indepExpPayoff_def, Finset.sum_eq_single sOpp]
  · have hprod :
        (∏ j : {j // j ≠ i}, (Convexity.StdSimplex.single (R := ℝ) (sOpp j)).weights (sOpp j)) =
          1 :=
      Finset.prod_eq_one fun j _ ↦ by
        simp only [Convexity.StdSimplex.single, Finsupp.single_eq_same]
    rw [hprod, one_mul]
  · intro t _ hne
    have hex : ∃ j : {j // j ≠ i}, t j ≠ sOpp j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex
    have hzero :
        (∏ j : {j // j ≠ i}, (Convexity.StdSimplex.single (R := ℝ) (sOpp j)).weights (t j)) =
          0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (by
        simp only [Convexity.StdSimplex.single, Finsupp.single_eq_of_ne hj₀])
    rw [hzero, zero_mul]
  · intro hsOpp
    exact False.elim (hsOpp (Finset.mem_univ sOpp))

/-- Product support of an independent mixed opponent profile `mOpp` lies in `B`. -/
@[expose] def IsSupportedInOppSet {i : ι}
    (mOpp : ∀ j : {j // j ≠ i}, Convexity.StdSimplex ℝ (X j.1))
    (B : Set (OppStrategies X i)) : Prop :=
  ∀ sOpp : OppStrategies X i, (∀ j : {j // j ≠ i}, 0 < (mOpp j).weights (sOpp j)) → sOpp ∈ B

/-- Independent-belief best-response property $bri_i(s_i, A_i, B)$: there exists an independent
mixed profile $(m_j)_{j \neq i}$ supported in $B$ against which $s_i$ maximizes expected payoff
over $A_i$. -/
@[expose] def bestRespIndepProp [Fintype ι] [∀ j, Fintype (X j)] (p : ι → (∀ j, X j) → ℝ)
    (i : ι) (sᵢ : X i) (Aᵢ : Set (X i)) (B : Set (OppStrategies X i)) : Prop :=
  ∃ mOpp : ∀ j : {j // j ≠ i}, Convexity.StdSimplex ℝ (X j.1),
    IsSupportedInOppSet mOpp B ∧
      ∀ s'ᵢ ∈ Aᵢ, indepExpPayoff p i sᵢ mOpp ≥ indepExpPayoff p i s'ᵢ mOpp

/-- Definitional expansion of `bestRespIndepProp`. -/
lemma bestRespIndepProp_def [Fintype ι] [∀ j, Fintype (X j)] (p : ι → (∀ j, X j) → ℝ)
    (i : ι) (sᵢ : X i) (Aᵢ : Set (X i)) (B : Set (OppStrategies X i)) :
    bestRespIndepProp p i sᵢ Aᵢ B =
      (∃ mOpp : ∀ j : {j // j ≠ i}, Convexity.StdSimplex ℝ (X j.1),
        IsSupportedInOppSet mOpp B ∧
          ∀ s'ᵢ ∈ Aᵢ, indepExpPayoff p i sᵢ mOpp ≥ indepExpPayoff p i s'ᵢ mOpp) :=
  rfl

/-- Logical characterization of `bestRespIndepProp`. -/
@[simp, grind =]
theorem bestRespIndepProp_iff [Fintype ι] [∀ j, Fintype (X j)] {p : ι → (∀ j, X j) → ℝ}
    {i : ι} {sᵢ : X i} {Aᵢ : Set (X i)} {B : Set (OppStrategies X i)} :
    bestRespIndepProp p i sᵢ Aᵢ B ↔
      ∃ mOpp : ∀ j : {j // j ≠ i}, Convexity.StdSimplex ℝ (X j.1),
        IsSupportedInOppSet mOpp B ∧
          ∀ s'ᵢ ∈ Aᵢ, indepExpPayoff p i sᵢ mOpp ≥ indepExpPayoff p i s'ᵢ mOpp :=
  Iff.rfl

end DominanceAndBestResponseDefs

section Lemma2Monotonicity

universe u v

variable {ι : Type u} {X : ι → Type v} [DecidableEq ι]

/-- **Lemma 2** (label: `lem:mono`, `az10-final.tex:927-931`): pure strict dominance $sd_i$ is
monotonic. -/
theorem isMonotonicProp_strictDomProp (p : ι → (∀ j, X j) → ℝ) (i : ι) :
    IsMonotonicProp (strictDomProp p i) := by
  intro B₁ B₂ sᵢ hsub hsd ⟨s'ᵢ, hs'ᵢ, hdom⟩
  exact hsd ⟨s'ᵢ, hs'ᵢ, fun sOpp hsOpp ↦ hdom sOpp (hsub hsOpp)⟩

/-- **Lemma 2** (label: `lem:mono`, `az10-final.tex:927-931`): mixed strict dominance $msd_i$ is
monotonic. -/
theorem isMonotonicProp_mixedStrictDomProp (p : ι → (∀ j, X j) → ℝ) (i : ι) :
    IsMonotonicProp (mixedStrictDomProp p i) := by
  intro B₁ B₂ sᵢ hsub hmsd ⟨m'ᵢ, hdom⟩
  exact hmsd ⟨m'ᵢ, fun sOpp hsOpp ↦ hdom sOpp (hsub hsOpp)⟩

/-- **Lemma 2** (label: `lem:mono`, `az10-final.tex:927-931`): point-belief best response $brp_i$
is monotonic. -/
theorem isMonotonicProp_bestRespPointProp (p : ι → (∀ j, X j) → ℝ) (i : ι) :
    IsMonotonicProp (bestRespPointProp p i) := by
  rintro B₁ B₂ sᵢ hsub ⟨sOpp, hsOpp, hbr⟩
  exact ⟨sOpp, hsub hsOpp, hbr⟩

/-- **Lemma 2** (label: `lem:mono`, `az10-final.tex:927-931`): independent-belief best response
$bri_i$ is monotonic. -/
theorem isMonotonicProp_bestRespIndepProp [Fintype ι] [∀ j, Fintype (X j)]
    (p : ι → (∀ j, X j) → ℝ) (i : ι) :
    IsMonotonicProp (bestRespIndepProp p i) := by
  rintro B₁ B₂ sᵢ hsub ⟨mOpp, hsupp, hbr⟩
  exact ⟨mOpp, fun sOpp hs ↦ hsub (hsupp sOpp hs), hbr⟩

/-- **Lemma 2** (label: `lem:mono`, `az10-final.tex:927-931`): correlated-belief best response
$brc_i$ is monotonic. -/
theorem isMonotonicProp_bestRespCorrProp (p : ι → (∀ j, X j) → ℝ) (i : ι) :
    IsMonotonicProp (bestRespCorrProp p i) := by
  rintro B₁ B₂ sᵢ hsub ⟨μ₁, hbr⟩
  refine ⟨mapStdSimplex (Set.inclusion hsub) μ₁, fun s'ᵢ hs'ᵢ ↦ ?_⟩
  rw [corrExpPayoff_def, corrExpPayoff_def,
    sum_mapStdSimplex_weights (Set.inclusion hsub) μ₁ (fun b ↦ p i (joinStrategy i sᵢ b.1)),
    sum_mapStdSimplex_weights (Set.inclusion hsub) μ₁ (fun b ↦ p i (joinStrategy i s'ᵢ b.1))]
  exact hbr s'ᵢ hs'ᵢ

end Lemma2Monotonicity

section GeneralOperatorInclusion

universe u v

/-- Whenever $\phi_i$ is antitonic in its second (competitor-strategy set) argument, the global
elimination operator is bounded above by the local elimination operator:
$T_\phi(G) \le U_\phi(G)$. -/
theorem globalElimOp_le_localElimOp_of_anti_second {ι : Type u} {X : ι → Type v}
    {φ : ∀ i, X i → Set (X i) → Set (OppStrategies X i) → Prop}
    (hanti : ∀ i sᵢ A₁ A₂ B, A₁ ⊆ A₂ → φ i sᵢ A₂ B → φ i sᵢ A₁ B)
    (G : ∀ i, Set (X i)) :
    globalElimOp φ G ≤ localElimOp φ G :=
  fun i sᵢ hs ↦ ⟨hs.1, hanti i sᵢ (G i) Set.univ (oppRestriction G i) (Set.subset_univ _) hs.2⟩

end GeneralOperatorInclusion

section ComparisonAndPearce

universe u v

variable {ι : Type u} {X : ι → Type v} [DecidableEq ι]

/-- Every point-belief best response is not strictly dominated: $brp_i \implies sd_i$. -/
theorem bestRespPointProp_imp_strictDomProp {p : ι → (∀ j, X j) → ℝ} {i : ι} {sᵢ : X i}
    {Aᵢ : Set (X i)} {B : Set (OppStrategies X i)}
    (hbr : bestRespPointProp p i sᵢ Aᵢ B) : strictDomProp p i sᵢ Aᵢ B := by
  obtain ⟨sOpp, hsOpp, hmax⟩ := hbr
  rintro ⟨s'ᵢ, hs'ᵢ, hdom⟩
  exact not_lt_of_ge (hmax s'ᵢ hs'ᵢ) (hdom sOpp hsOpp)

/-- Pointwise operator inclusion $T_{\mathit{brp}}(G) \le T_{\mathit{sd}}(G)$. -/
theorem globalElimOp_bestRespPoint_le_strictDom (p : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    globalElimOp (bestRespPointProp p) G ≤ globalElimOp (strictDomProp p) G :=
  fun _ _ hs ↦ ⟨hs.1, bestRespPointProp_imp_strictDomProp hs.2⟩

/-- $T_{\mathit{sd}}(G) \le U_{\mathit{sd}}(G)$ for every game restriction $G$. -/
theorem globalElimOp_strictDom_le_localElimOp (p : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    globalElimOp (strictDomProp p) G ≤ localElimOp (strictDomProp p) G :=
  globalElimOp_le_localElimOp_of_anti_second
    (fun _ _ _ _ _ hsub hsd ⟨s'ᵢ, hs'ᵢ, hdom⟩ ↦ hsd ⟨s'ᵢ, hsub hs'ᵢ, hdom⟩) G

/-- $T_{\mathit{brp}}(G) \le U_{\mathit{brp}}(G)$ for every game restriction $G$. -/
theorem globalElimOp_bestRespPoint_le_localElimOp (p : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    globalElimOp (bestRespPointProp p) G ≤ localElimOp (bestRespPointProp p) G :=
  globalElimOp_le_localElimOp_of_anti_second
    (fun _ _ _ _ _ hsub ⟨sOpp, hsOpp, hbr⟩ ↦ ⟨sOpp, hsOpp, fun s'ᵢ hs'ᵢ ↦ hbr s'ᵢ (hsub hs'ᵢ)⟩) G

/-- $T_{\mathit{bri}}(G) \le U_{\mathit{bri}}(G)$ for every game restriction $G$. -/
theorem globalElimOp_bestRespIndep_le_localElimOp [Fintype ι] [∀ j, Fintype (X j)]
    (p : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    globalElimOp (bestRespIndepProp p) G ≤ localElimOp (bestRespIndepProp p) G :=
  globalElimOp_le_localElimOp_of_anti_second
    (fun _ _ _ _ _ hsub ⟨mOpp, hsupp, hbr⟩ ↦
      ⟨mOpp, hsupp, fun s'ᵢ hs'ᵢ ↦ hbr s'ᵢ (hsub hs'ᵢ)⟩) G

/-- $T_{\mathit{brc}}(G) \le U_{\mathit{brc}}(G)$ for every game restriction $G$. -/
theorem globalElimOp_bestRespCorr_le_localElimOp (p : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    globalElimOp (bestRespCorrProp p) G ≤ localElimOp (bestRespCorrProp p) G :=
  globalElimOp_le_localElimOp_of_anti_second
    (fun _ _ _ _ _ hsub ⟨μᵢ, hbr⟩ ↦ ⟨μᵢ, fun s'ᵢ hs'ᵢ ↦ hbr s'ᵢ (hsub hs'ᵢ)⟩) G

/-- Point-belief best responses embed into independent-belief best responses:
$brp_i \implies bri_i$. -/
theorem bestRespPointProp_imp_bestRespIndepProp [Fintype ι] [∀ j, Fintype (X j)]
    {p : ι → (∀ j, X j) → ℝ} {i : ι} {sᵢ : X i} {Aᵢ : Set (X i)} {B : Set (OppStrategies X i)}
    (hbr : bestRespPointProp p i sᵢ Aᵢ B) : bestRespIndepProp p i sᵢ Aᵢ B := by
  obtain ⟨sOpp, hsOpp, hmax⟩ := hbr
  refine ⟨fun j ↦ Convexity.StdSimplex.single (sOpp j), fun t ht ↦ ?_, fun s'ᵢ hs'ᵢ ↦ ?_⟩
  · have heq : t = sOpp := by
      ext j
      by_contra hne
      have hpos := ht j
      simp only [Convexity.StdSimplex.single, Finsupp.single_eq_of_ne hne] at hpos
      exact lt_irrefl 0 hpos
    subst heq
    exact hsOpp
  · rw [indepExpPayoff_single, indepExpPayoff_single]
    exact hmax s'ᵢ hs'ᵢ

/-- Product correlated distribution induced by an independent mixed opponent profile `mOpp`
supported in `B`. -/
@[expose] noncomputable def indepToCorrBelief [Fintype ι] [∀ j, Fintype (X j)] {i : ι}
    {B : Set (OppStrategies X i)}
    (mOpp : ∀ j : {j // j ≠ i}, Convexity.StdSimplex ℝ (X j.1))
    (hsupp : IsSupportedInOppSet mOpp B) : Convexity.StdSimplex ℝ B := by
  classical
  exact
    { weights := Finsupp.equivFunOnFinite.symm fun b : B ↦
        ∏ j : {j // j ≠ i}, (mOpp j).weights (b.1 j)
      nonneg := fun b ↦ Finset.prod_nonneg fun j _ ↦ (mOpp j).nonneg (b.1 j)
      total := by
        rw [Finsupp.sum_fintype _ (fun _ r ↦ r) (fun _ ↦ rfl)]
        have hwt : ∀ b : B,
            (Finsupp.equivFunOnFinite.symm
              (fun b' : B ↦ ∏ j : {j // j ≠ i}, (mOpp j).weights (b'.1 j))) b =
            ∏ j : {j // j ≠ i}, (mOpp j).weights (b.1 j) :=
          fun _ ↦ rfl
        simp_rw [hwt]
        have hsub_eq :
            (∑ b : B, ∏ j : {j // j ≠ i}, (mOpp j).weights (b.1 j)) =
              ∑ sOpp ∈ Finset.univ.filter (· ∈ B),
                ∏ j : {j // j ≠ i}, (mOpp j).weights (sOpp j) :=
          (Finset.sum_subtype (Finset.univ.filter (· ∈ B))
            (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
            (fun sOpp ↦ ∏ j : {j // j ≠ i}, (mOpp j).weights (sOpp j))).symm
        have hsum_subtype :
            (∑ b : B, ∏ j : {j // j ≠ i}, (mOpp j).weights (b.1 j)) =
              ∑ sOpp : OppStrategies X i, ∏ j : {j // j ≠ i}, (mOpp j).weights (sOpp j) := by
          rw [hsub_eq]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun sOpp _ hnot ↦ ?_
          have hnotB : sOpp ∉ B := by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hnot
          have hnotall : ¬ ∀ j : {j // j ≠ i}, 0 < (mOpp j).weights (sOpp j) :=
            fun hall ↦ hnotB (hsupp sOpp hall)
          push Not at hnotall
          obtain ⟨j₀, hj₀⟩ := hnotall
          have hzero : (mOpp j₀).weights (sOpp j₀) = 0 :=
            le_antisymm hj₀ ((mOpp j₀).nonneg (sOpp j₀))
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) hzero
        rw [hsum_subtype, ← Fintype.prod_sum]
        exact Finset.prod_eq_one fun j _ ↦ by
          rw [← Finsupp.sum_fintype (mOpp j).weights (fun _ r ↦ r) (fun _ ↦ rfl)]
          exact (mOpp j).total }

/-- Expected payoff against `indepToCorrBelief mOpp hsupp` equals `indepExpPayoff`. -/
theorem corrExpPayoff_indepToCorrBelief [Fintype ι] [∀ j, Fintype (X j)]
    (p : ι → (∀ j, X j) → ℝ) (i : ι) (s'ᵢ : X i) {B : Set (OppStrategies X i)}
    (mOpp : ∀ j : {j // j ≠ i}, Convexity.StdSimplex ℝ (X j.1))
    (hsupp : IsSupportedInOppSet mOpp B) :
    corrExpPayoff p i s'ᵢ (indepToCorrBelief mOpp hsupp) = indepExpPayoff p i s'ᵢ mOpp := by
  classical
  rw [corrExpPayoff_def, indepExpPayoff_def, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  have hwt : ∀ b : B, (indepToCorrBelief mOpp hsupp).weights b =
      ∏ j : {j // j ≠ i}, (mOpp j).weights (b.1 j) :=
    fun _ ↦ rfl
  simp_rw [hwt]
  have hsub_eq :
      (∑ b : B, (∏ j : {j // j ≠ i}, (mOpp j).weights (b.1 j)) * p i (joinStrategy i s'ᵢ b.1)) =
        ∑ sOpp ∈ Finset.univ.filter (· ∈ B),
          (∏ j : {j // j ≠ i}, (mOpp j).weights (sOpp j)) * p i (joinStrategy i s'ᵢ sOpp) :=
    (Finset.sum_subtype (Finset.univ.filter (· ∈ B))
      (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun sOpp ↦
        (∏ j : {j // j ≠ i}, (mOpp j).weights (sOpp j)) * p i (joinStrategy i s'ᵢ sOpp))).symm
  rw [hsub_eq]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun sOpp _ hnot ↦ ?_
  have hnotB : sOpp ∉ B := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hnot
  have hnotall : ¬ ∀ j : {j // j ≠ i}, 0 < (mOpp j).weights (sOpp j) :=
    fun hall ↦ hnotB (hsupp sOpp hall)
  push Not at hnotall
  obtain ⟨j₀, hj₀⟩ := hnotall
  have hzero : (mOpp j₀).weights (sOpp j₀) = 0 :=
    le_antisymm hj₀ ((mOpp j₀).nonneg (sOpp j₀))
  rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero, zero_mul]

/-- Independent-belief best responses embed into correlated-belief best responses:
$bri_i \implies brc_i$. -/
theorem bestRespIndepProp_imp_bestRespCorrProp [Fintype ι] [∀ j, Fintype (X j)]
    {p : ι → (∀ j, X j) → ℝ} {i : ι} {sᵢ : X i} {Aᵢ : Set (X i)} {B : Set (OppStrategies X i)}
    (hbr : bestRespIndepProp p i sᵢ Aᵢ B) : bestRespCorrProp p i sᵢ Aᵢ B := by
  obtain ⟨mOpp, hsupp, hmax⟩ := hbr
  refine ⟨indepToCorrBelief mOpp hsupp, fun s'ᵢ hs'ᵢ ↦ ?_⟩
  rw [corrExpPayoff_indepToCorrBelief, corrExpPayoff_indepToCorrBelief]
  exact hmax s'ᵢ hs'ᵢ

/-- $U_{\mathit{brp}}(G) \le U_{\mathit{bri}}(G)$ for every finite-game restriction $G$. -/
theorem localElimOp_bestRespPoint_le_indep [Fintype ι] [∀ j, Fintype (X j)]
    (p : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    localElimOp (bestRespPointProp p) G ≤ localElimOp (bestRespIndepProp p) G :=
  fun _ _ hs ↦ ⟨hs.1, bestRespPointProp_imp_bestRespIndepProp hs.2⟩

/-- $U_{\mathit{bri}}(G) \le U_{\mathit{brc}}(G)$ for every finite-game restriction $G$. -/
theorem localElimOp_bestRespIndep_le_corr [Fintype ι] [∀ j, Fintype (X j)]
    (p : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    localElimOp (bestRespIndepProp p) G ≤ localElimOp (bestRespCorrProp p) G :=
  fun _ _ hs ↦ ⟨hs.1, bestRespIndepProp_imp_bestRespCorrProp hs.2⟩

/-- **Pearce (1984) / Osborne–Rubinstein (1994, p. 60)**: in a finite game, for any strategy
$s_i \in A_i$, $s_i$ is a best response over $A_i$ to some correlated belief $\mu_i \in \Delta B$
if and only if no mixed strategy $m'_i \in \Delta A_i$ strictly dominates $s_i$ on $B$. -/
theorem bestRespCorrProp_iff_mixedStrictDomProp [Finite ι] [∀ j, Finite (X j)]
    (p : ι → (∀ j, X j) → ℝ) (i : ι) {sᵢ : X i} {Aᵢ : Set (X i)} (hsᵢ : sᵢ ∈ Aᵢ)
    (B : Set (OppStrategies X i)) :
    bestRespCorrProp p i sᵢ Aᵢ B ↔ mixedStrictDomProp p i sᵢ Aᵢ B := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ j, Fintype (X j) := fun j ↦ Fintype.ofFinite (X j)
  have hAne : Nonempty Aᵢ := ⟨⟨sᵢ, hsᵢ⟩⟩
  by_cases hB : B.Nonempty
  · have hBne : Nonempty B := hB.to_subtype
    let M : Aᵢ → B → ℝ := fun a b ↦ p i (joinStrategy i sᵢ b.1) - p i (joinStrategy i a.1 b.1)
    have hbilin (m' : Convexity.StdSimplex ℝ Aᵢ) (μ : Convexity.StdSimplex ℝ B) :
        GameTheory.matrixBilinearPayoff M m' μ =
          corrExpPayoff p i sᵢ μ - ∑ b : B, μ.weights b * mixedPureExpPayoff p i m' b.1 := by
      rw [GameTheory.matrixBilinearPayoff_apply, corrExpPayoff_def,
        Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
      have h1 : (∑ b : B, μ.weights b * p i (joinStrategy i sᵢ b.1)) =
          ∑ a : Aᵢ, ∑ b : B, m'.weights a * p i (joinStrategy i sᵢ b.1) * μ.weights b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have htot : (∑ a : Aᵢ, m'.weights a) = 1 := by
          rw [← Finsupp.sum_fintype m'.weights (fun _ r ↦ r) (fun _ ↦ rfl)]
          exact m'.total
        calc
          μ.weights b * p i (joinStrategy i sᵢ b.1)
              = (∑ a : Aᵢ, m'.weights a) * (μ.weights b * p i (joinStrategy i sᵢ b.1)) := by
                rw [htot, one_mul]
          _ = ∑ a : Aᵢ, m'.weights a * p i (joinStrategy i sᵢ b.1) * μ.weights b := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                ring
      have h2 : (∑ b : B, μ.weights b * mixedPureExpPayoff p i m' b.1) =
          ∑ a : Aᵢ, ∑ b : B, m'.weights a * p i (joinStrategy i a.1 b.1) * μ.weights b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [mixedPureExpPayoff_def, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _), Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [M]
      ring
    obtain ⟨mStar, μStar, hsaddle⟩ := GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff M
    let v : ℝ := GameTheory.matrixBilinearPayoff M mStar μStar
    have hcorr_iff : bestRespCorrProp p i sᵢ Aᵢ B ↔ 0 ≤ v := by
      constructor
      · rintro ⟨μ, hbr⟩
        have hsum : 0 ≤ GameTheory.matrixBilinearPayoff M mStar μ := by
          rw [GameTheory.matrixBilinearPayoff_apply]
          refine Finset.sum_nonneg fun a _ ↦ ?_
          have hrow : 0 ≤ ∑ b : B, M a b * μ.weights b := by
            have ha := hbr a.1 a.2
            rw [corrExpPayoff_def, corrExpPayoff_def,
              Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
              Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at ha
            have hdiff : 0 ≤ (∑ b : B, μ.weights b * p i (joinStrategy i sᵢ b.1)) -
                ∑ b : B, μ.weights b * p i (joinStrategy i a.1 b.1) := sub_nonneg.mpr ha
            rw [← Finset.sum_sub_distrib] at hdiff
            refine hdiff.trans_eq (Finset.sum_congr rfl fun b _ ↦ ?_)
            dsimp only [M]
            ring
          calc
            0 = mStar.weights a * 0 := (mul_zero _).symm
            _ ≤ mStar.weights a * ∑ b : B, M a b * μ.weights b :=
              mul_le_mul_of_nonneg_left hrow (mStar.nonneg a)
            _ = ∑ b : B, mStar.weights a * M a b * μ.weights b := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              ring
        exact hsum.trans (hsaddle mStar (Set.mem_univ mStar) μ (Set.mem_univ μ))
      · intro hv
        refine ⟨μStar, fun s'ᵢ hs'ᵢ ↦ ?_⟩
        have hle := hv.trans (hsaddle (Convexity.StdSimplex.single ⟨s'ᵢ, hs'ᵢ⟩)
          (Set.mem_univ _) μStar (Set.mem_univ μStar))
        rw [hbilin] at hle
        have hsingle : (∑ b : B, μStar.weights b *
            mixedPureExpPayoff p i (Convexity.StdSimplex.single ⟨s'ᵢ, hs'ᵢ⟩) b.1) =
            corrExpPayoff p i s'ᵢ μStar := by
          rw [corrExpPayoff_def, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [mixedPureExpPayoff_single]
        rw [hsingle] at hle
        exact sub_nonneg.mp hle
    have hmsd_iff : mixedStrictDomProp p i sᵢ Aᵢ B ↔ 0 ≤ v := by
      rw [mixedStrictDomProp_iff, ← not_lt]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨m', hdom⟩
        let d : B → ℝ := fun b ↦ p i (joinStrategy i sᵢ b.1) - mixedPureExpPayoff p i m' b.1
        have hd_neg : ∀ b : B, d b < 0 := fun b ↦ sub_neg.mpr (hdom b.1 b.2)
        let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty d
        have hMmax_neg : Mmax < 0 :=
          (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun b _ ↦ hd_neg b
        have hbilin_le : GameTheory.matrixBilinearPayoff M m' μStar ≤ Mmax := by
          rw [hbilin, corrExpPayoff_def, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
            ← Finset.sum_sub_distrib]
          have htot : (∑ b : B, μStar.weights b) = 1 := by
            rw [← Finsupp.sum_fintype μStar.weights (fun _ r ↦ r) (fun _ ↦ rfl)]
            exact μStar.total
          calc
            (∑ b : B, (μStar.weights b * p i (joinStrategy i sᵢ b.1) -
                μStar.weights b * mixedPureExpPayoff p i m' b.1))
                = ∑ b : B, μStar.weights b * d b :=
                  Finset.sum_congr rfl fun b _ ↦ by dsimp only [d]; ring
            _ ≤ ∑ b : B, μStar.weights b * Mmax :=
                  Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
                    (Finset.le_sup' d (Finset.mem_univ b)) (μStar.nonneg b)
            _ = (∑ b : B, μStar.weights b) * Mmax := (Finset.sum_mul _ _ _).symm
            _ = Mmax := by rw [htot, one_mul]
        exact (hsaddle m' (Set.mem_univ m') μStar (Set.mem_univ μStar)).trans_lt
          (hbilin_le.trans_lt hMmax_neg)
      · intro hv
        refine ⟨mStar, fun sOpp hsOpp ↦ ?_⟩
        let b : B := ⟨sOpp, hsOpp⟩
        have hle := (hsaddle mStar (Set.mem_univ mStar) (Convexity.StdSimplex.single b)
          (Set.mem_univ _)).trans_lt hv
        rw [hbilin, corrExpPayoff_single] at hle
        have hsingle : (∑ b' : B, (Convexity.StdSimplex.single b).weights b' *
            mixedPureExpPayoff p i mStar b'.1) = mixedPureExpPayoff p i mStar sOpp := by
          rw [← Finsupp.sum_fintype (Convexity.StdSimplex.single b).weights
            (fun b' r ↦ r * mixedPureExpPayoff p i mStar b'.1) (fun _ ↦ zero_mul _)]
          exact sum_single_weights b (fun b' ↦ mixedPureExpPayoff p i mStar b'.1)
        rw [hsingle] at hle
        exact sub_neg.mp hle
    exact hcorr_iff.trans hmsd_iff.symm
  · rw [Set.not_nonempty_iff_eq_empty] at hB
    subst hB
    constructor
    · rintro ⟨μᵢ, -⟩
      have htot := μᵢ.total
      rw [Finsupp.sum_fintype μᵢ.weights (fun _ r ↦ r) (fun _ ↦ rfl),
        Finset.univ_eq_empty, Finset.sum_empty] at htot
      exact False.elim (zero_ne_one htot)
    · intro hmsd
      exfalso
      refine hmsd ⟨Convexity.StdSimplex.single ⟨sᵢ, hsᵢ⟩, fun sOpp hsOpp ↦ ?_⟩
      exact False.elim hsOpp

/-- In a finite game, the local correlated-belief best-response operator coincides with the local
mixed-strategy strict-dominance operator: $U_{\mathit{brc}}(G) = U_{\mathit{msd}}(G)$. -/
theorem localElimOp_bestRespCorr_eq_mixedStrictDom [Finite ι] [∀ j, Finite (X j)]
    (p : ι → (∀ j, X j) → ℝ) (G : ∀ i, Set (X i)) :
    localElimOp (bestRespCorrProp p) G = localElimOp (mixedStrictDomProp p) G := by
  funext i
  ext sᵢ
  simp only [mem_localElimOp_iff]
  exact and_congr_right fun hsᵢ ↦
    bestRespCorrProp_iff_mixedStrictDomProp p i hsᵢ (oppRestriction G i)

/-- In a finite game, $U_{\mathit{brc}}^\infty = U_{\mathit{msd}}^\infty$. -/
theorem outcome_localElimOp_bestRespCorr_eq_mixedStrictDom [Finite ι] [∀ j, Finite (X j)]
    (p : ι → (∀ j, X j) → ℝ) :
    outcome (localElimOp (bestRespCorrProp p)) = outcome (localElimOp (mixedStrictDomProp p)) := by
  have hop : localElimOp (bestRespCorrProp p) = localElimOp (mixedStrictDomProp p) :=
    funext fun G ↦ localElimOp_bestRespCorr_eq_mixedStrictDom p G
  rw [hop]

end ComparisonAndPearce

section Corollaries1And2

universe u v w

variable {ι : Type u} {X : ι → Type v} [DecidableEq ι]

/-- **Corollary 1(i)** (label: `thm:just`, `az10-final.tex:1069-1093`): in an arbitrary strategic
game, for every belief model, true common belief of point-belief best-response rationality implies
that players only choose strategies surviving customary local iterated elimination of strictly
dominated strategies:
$$G_{\mathbf{RAT}(\mathit{brp}) \cap B^* \mathbf{RAT}(\mathit{brp})} \le U_{\mathit{sd}}^\infty.$$
-/
theorem corollary1_belief (p : ι → (∀ j, X j) → ℝ)
    (M : BeliefSpace.{u, v, w} X (fun _ ↦ Set.univ)) :
    restrictionOfEvent M.toPossibilitySpace
        (ratEvent M.toPossibilitySpace (bestRespPointProp p) ∩
          commonModal M.poss (ratEvent M.toPossibilitySpace (bestRespPointProp p))) ≤
      outcome (localElimOp (strictDomProp p)) := by
  have h1 := restrictionOfEvent_ratEvent_inter_commonModal_le_outcome M
    (isMonotonicProp_bestRespPointProp p)
  have h2 : outcome (globalElimOp (bestRespPointProp p)) ≤
      outcome (localElimOp (strictDomProp p)) :=
    outcome_le_of_le_of_monotone_of_contracting
      (fun G ↦ (globalElimOp_bestRespPoint_le_strictDom p G).trans
        (globalElimOp_strictDom_le_localElimOp p G))
      (globalElimOp_mono (isMonotonicProp_bestRespPointProp p))
      (localElimOp_le (strictDomProp p))
  exact h1.trans h2

/-- **Corollary 1(ii)** (label: `thm:just`, `az10-final.tex:1069-1093`): in an arbitrary strategic
game, for every knowledge model, common knowledge of point-belief best-response rationality implies
that players only choose strategies surviving customary local iterated elimination of strictly
dominated strategies:
$$G_{K^* \mathbf{RAT}(\mathit{brp})} \le U_{\mathit{sd}}^\infty.$$ -/
theorem corollary1_knowledge (p : ι → (∀ j, X j) → ℝ)
    (M : KnowledgeSpace.{u, v, w} X (fun _ ↦ Set.univ)) :
    restrictionOfEvent M.toPossibilitySpace
        (commonModal M.poss (ratEvent M.toPossibilitySpace (bestRespPointProp p))) ≤
      outcome (localElimOp (strictDomProp p)) := by
  have h1 := restrictionOfEvent_commonModal_ratEvent_le_outcome M
    (isMonotonicProp_bestRespPointProp p)
  have h2 : outcome (globalElimOp (bestRespPointProp p)) ≤
      outcome (localElimOp (strictDomProp p)) :=
    outcome_le_of_le_of_monotone_of_contracting
      (fun G ↦ (globalElimOp_bestRespPoint_le_strictDom p G).trans
        (globalElimOp_strictDom_le_localElimOp p G))
      (globalElimOp_mono (isMonotonicProp_bestRespPointProp p))
      (localElimOp_le (strictDomProp p))
  exact h1.trans h2

/-- **Corollary 2(i)** (label: `thm:just1`, `az10-final.tex:1141-1156`; point beliefs): in a
finite game, true common belief of point-belief best-response rationality implies survival under
$U_{\mathit{msd}}^\infty$. -/
theorem corollary2_belief_point [Finite ι] [∀ j, Finite (X j)] (p : ι → (∀ j, X j) → ℝ)
    (M : BeliefSpace.{u, v, w} X (fun _ ↦ Set.univ)) :
    restrictionOfEvent M.toPossibilitySpace
        (ratEvent M.toPossibilitySpace (bestRespPointProp p) ∩
          commonModal M.poss (ratEvent M.toPossibilitySpace (bestRespPointProp p))) ≤
      outcome (localElimOp (mixedStrictDomProp p)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ j, Fintype (X j) := fun j ↦ Fintype.ofFinite (X j)
  have h1 := restrictionOfEvent_ratEvent_inter_commonModal_le_outcome M
    (isMonotonicProp_bestRespPointProp p)
  have h2 : outcome (globalElimOp (bestRespPointProp p)) ≤
      outcome (localElimOp (bestRespCorrProp p)) :=
    outcome_le_of_le_of_monotone_of_contracting
      (fun G ↦ ((globalElimOp_bestRespPoint_le_localElimOp p G).trans
        (localElimOp_bestRespPoint_le_indep p G)).trans
        (localElimOp_bestRespIndep_le_corr p G))
      (globalElimOp_mono (isMonotonicProp_bestRespPointProp p))
      (localElimOp_le (bestRespCorrProp p))
  rw [← outcome_localElimOp_bestRespCorr_eq_mixedStrictDom]
  exact h1.trans h2

/-- **Corollary 2(i)** (label: `thm:just1`, `az10-final.tex:1141-1156`; independent beliefs): in a
finite game, true common belief of independent-belief best-response rationality implies survival
under $U_{\mathit{msd}}^\infty$. -/
theorem corollary2_belief_indep [Fintype ι] [∀ j, Fintype (X j)] (p : ι → (∀ j, X j) → ℝ)
    (M : BeliefSpace.{u, v, w} X (fun _ ↦ Set.univ)) :
    restrictionOfEvent M.toPossibilitySpace
        (ratEvent M.toPossibilitySpace (bestRespIndepProp p) ∩
          commonModal M.poss (ratEvent M.toPossibilitySpace (bestRespIndepProp p))) ≤
      outcome (localElimOp (mixedStrictDomProp p)) := by
  have h1 := restrictionOfEvent_ratEvent_inter_commonModal_le_outcome M
    (isMonotonicProp_bestRespIndepProp p)
  have h2 : outcome (globalElimOp (bestRespIndepProp p)) ≤
      outcome (localElimOp (bestRespCorrProp p)) :=
    outcome_le_of_le_of_monotone_of_contracting
      (fun G ↦ (globalElimOp_bestRespIndep_le_localElimOp p G).trans
        (localElimOp_bestRespIndep_le_corr p G))
      (globalElimOp_mono (isMonotonicProp_bestRespIndepProp p))
      (localElimOp_le (bestRespCorrProp p))
  rw [← outcome_localElimOp_bestRespCorr_eq_mixedStrictDom]
  exact h1.trans h2

/-- **Corollary 2(i)** (label: `thm:just1`, `az10-final.tex:1141-1156`; correlated beliefs): in a
finite game, true common belief of correlated-belief best-response rationality implies survival
under $U_{\mathit{msd}}^\infty$. -/
theorem corollary2_belief_corr [Finite ι] [∀ j, Finite (X j)] (p : ι → (∀ j, X j) → ℝ)
    (M : BeliefSpace.{u, v, w} X (fun _ ↦ Set.univ)) :
    restrictionOfEvent M.toPossibilitySpace
        (ratEvent M.toPossibilitySpace (bestRespCorrProp p) ∩
          commonModal M.poss (ratEvent M.toPossibilitySpace (bestRespCorrProp p))) ≤
      outcome (localElimOp (mixedStrictDomProp p)) := by
  have h1 := restrictionOfEvent_ratEvent_inter_commonModal_le_outcome M
    (isMonotonicProp_bestRespCorrProp p)
  have h2 : outcome (globalElimOp (bestRespCorrProp p)) ≤
      outcome (localElimOp (bestRespCorrProp p)) :=
    outcome_le_of_le_of_monotone_of_contracting
      (globalElimOp_bestRespCorr_le_localElimOp p)
      (globalElimOp_mono (isMonotonicProp_bestRespCorrProp p))
      (localElimOp_le (bestRespCorrProp p))
  rw [← outcome_localElimOp_bestRespCorr_eq_mixedStrictDom]
  exact h1.trans h2

/-- **Corollary 2(ii)** (label: `thm:just1`, `az10-final.tex:1141-1156`; point beliefs): in a
finite game, common knowledge of point-belief best-response rationality implies survival under
$U_{\mathit{msd}}^\infty$. -/
theorem corollary2_knowledge_point [Finite ι] [∀ j, Finite (X j)] (p : ι → (∀ j, X j) → ℝ)
    (M : KnowledgeSpace.{u, v, w} X (fun _ ↦ Set.univ)) :
    restrictionOfEvent M.toPossibilitySpace
        (commonModal M.poss (ratEvent M.toPossibilitySpace (bestRespPointProp p))) ≤
      outcome (localElimOp (mixedStrictDomProp p)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : ∀ j, Fintype (X j) := fun j ↦ Fintype.ofFinite (X j)
  have h1 := restrictionOfEvent_commonModal_ratEvent_le_outcome M
    (isMonotonicProp_bestRespPointProp p)
  have h2 : outcome (globalElimOp (bestRespPointProp p)) ≤
      outcome (localElimOp (bestRespCorrProp p)) :=
    outcome_le_of_le_of_monotone_of_contracting
      (fun G ↦ ((globalElimOp_bestRespPoint_le_localElimOp p G).trans
        (localElimOp_bestRespPoint_le_indep p G)).trans
        (localElimOp_bestRespIndep_le_corr p G))
      (globalElimOp_mono (isMonotonicProp_bestRespPointProp p))
      (localElimOp_le (bestRespCorrProp p))
  rw [← outcome_localElimOp_bestRespCorr_eq_mixedStrictDom]
  exact h1.trans h2

/-- **Corollary 2(ii)** (label: `thm:just1`, `az10-final.tex:1141-1156`; independent beliefs): in
a finite game, common knowledge of independent-belief best-response rationality implies survival
under $U_{\mathit{msd}}^\infty$. -/
theorem corollary2_knowledge_indep [Fintype ι] [∀ j, Fintype (X j)] (p : ι → (∀ j, X j) → ℝ)
    (M : KnowledgeSpace.{u, v, w} X (fun _ ↦ Set.univ)) :
    restrictionOfEvent M.toPossibilitySpace
        (commonModal M.poss (ratEvent M.toPossibilitySpace (bestRespIndepProp p))) ≤
      outcome (localElimOp (mixedStrictDomProp p)) := by
  have h1 := restrictionOfEvent_commonModal_ratEvent_le_outcome M
    (isMonotonicProp_bestRespIndepProp p)
  have h2 : outcome (globalElimOp (bestRespIndepProp p)) ≤
      outcome (localElimOp (bestRespCorrProp p)) :=
    outcome_le_of_le_of_monotone_of_contracting
      (fun G ↦ (globalElimOp_bestRespIndep_le_localElimOp p G).trans
        (localElimOp_bestRespIndep_le_corr p G))
      (globalElimOp_mono (isMonotonicProp_bestRespIndepProp p))
      (localElimOp_le (bestRespCorrProp p))
  rw [← outcome_localElimOp_bestRespCorr_eq_mixedStrictDom]
  exact h1.trans h2

/-- **Corollary 2(ii)** (label: `thm:just1`, `az10-final.tex:1141-1156`; correlated beliefs): in a
finite game, common knowledge of correlated-belief best-response rationality implies survival under
$U_{\mathit{msd}}^\infty$. -/
theorem corollary2_knowledge_corr [Finite ι] [∀ j, Finite (X j)] (p : ι → (∀ j, X j) → ℝ)
    (M : KnowledgeSpace.{u, v, w} X (fun _ ↦ Set.univ)) :
    restrictionOfEvent M.toPossibilitySpace
        (commonModal M.poss (ratEvent M.toPossibilitySpace (bestRespCorrProp p))) ≤
      outcome (localElimOp (mixedStrictDomProp p)) := by
  have h1 := restrictionOfEvent_commonModal_ratEvent_le_outcome M
    (isMonotonicProp_bestRespCorrProp p)
  have h2 : outcome (globalElimOp (bestRespCorrProp p)) ≤
      outcome (localElimOp (bestRespCorrProp p)) :=
    outcome_le_of_le_of_monotone_of_contracting
      (globalElimOp_bestRespCorr_le_localElimOp p)
      (globalElimOp_mono (isMonotonicProp_bestRespCorrProp p))
      (localElimOp_le (bestRespCorrProp p))
  rw [← outcome_localElimOp_bestRespCorr_eq_mixedStrictDom]
  exact h1.trans h2

end Corollaries1And2

end Papers.arxiv_1010_5595
