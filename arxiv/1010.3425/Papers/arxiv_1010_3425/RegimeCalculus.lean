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

public import Papers.arxiv_1010_3425.RegimeCondIndep

/-!
# Regime Conditional Independence Calculus, Pushforwards, and Positivity

Formalization of the algebraic semi-graphoid calculus for cross-regime and joint variable-and-regime
conditional independence, discrete marginal pushforwards, and discrete absolute continuity
(positivity) from `arXiv:1010.3425v1` (Sections 3, 5.2, and 6.2), proved under standard Lean axioms.

## Main declarations

- **Joint and cross-regime conditional independence calculus**:
  `dawidCondIndep_joint_iff_cross_and_allRegimes`, `jointRegimeCondIndep_iff_dawidCondIndep`,
  `jointRegimeCondIndep_iff_cross_and_allRegimes`, `CrossRegimeIndep.empty_left`,
  `CrossRegimeIndep.of_subset_right`, `CrossRegimeIndep.mono_left`, `CrossRegimeIndep.weak_union`,
  `CrossRegimeIndep.contraction`, `CrossRegimeIndep.joint_of_allRegimesCondIndep`,
  `JointRegimeCondIndep.crossRegimeIndep`, `JointRegimeCondIndep.allRegimesCondIndep`,
  `JointRegimeCondIndep.weak_union_regime`.
- **Discrete pushforwards, event probabilities, and positivity**:
  `mapDist`, `isProbDist_mapDist`, `eventProb`, `eventProb_univ_of_isProbDist`, `mapDist_comp`,
  `IsDiscreteAbsCont`, `isDiscreteAbsCont_iff_pointwise`, `isDiscreteAbsCont_iff_cylinderMarginal`,
  `IsDiscreteAbsCont.mapDist`, `cylinderMarginal_mapDist_pi`,
  `crossRegimeIndep_mapDist_embedding_iff`, `withinRegimeCondIndep_mapDist_embedding_iff`,
  `allRegimesCondIndep_mapDist_embedding_iff`, `jointRegimeCondIndep_mapDist_embedding_iff`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{def:positive}`, `\label{eq:eo}`: `eventProb`, `IsDiscreteAbsCont`,
  `isDiscreteAbsCont_iff_pointwise`, `isDiscreteAbsCont_iff_cylinderMarginal`,
  `IsDiscreteAbsCont.mapDist`.
- `\label{cond:pa1}`, `\label{eq:stab0}`: `dawidCondIndep_joint_iff_cross_and_allRegimes`,
  `jointRegimeCondIndep_iff_dawidCondIndep`, `jointRegimeCondIndep_iff_cross_and_allRegimes`,
  `CrossRegimeIndep.weak_union`, `CrossRegimeIndep.contraction`,
  `CrossRegimeIndep.joint_of_allRegimesCondIndep`, `JointRegimeCondIndep.weak_union_regime`,
  `crossRegimeIndep_mapDist_embedding_iff`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph ProbabilityTheory
open scoped BigOperators

section RegimeCalculus
section PatchHelpers
variable {V : Type*} {α : V → Type*}
private noncomputable def patchSubConfig {D : Set V} (z : ∀ v : D, α v.1)
    (x : ∀ v, α v) (v : V) : α v := by
  classical
  exact if hv : v ∈ D then z ⟨v, hv⟩ else x v
private lemma patchSubConfig_of_mem {D : Set V} (z : ∀ v : D, α v.1) (x : ∀ v, α v)
    {v : V} (hv : v ∈ D) : patchSubConfig z x v = z ⟨v, hv⟩ := by
  classical
  dsimp only [patchSubConfig]; exact dite_eq_left hv
private lemma patchSubConfig_of_notMem {D : Set V} (z : ∀ v : D, α v.1) (x : ∀ v, α v)
    {v : V} (hv : v ∉ D) : patchSubConfig z x v = x v := by
  classical
  dsimp only [patchSubConfig]; exact dite_eq_right hv
end PatchHelpers
private lemma inter_indicator_one_apply {X : Type*} (E F : Set X) (x : X) :
    (E ∩ F).indicator (fun _ ↦ (1 : ℝ)) x =
      E.indicator (fun _ ↦ (1 : ℝ)) x * F.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hE : x ∈ E <;> by_cases hF : x ∈ F <;> simp [hE, hF]

section WithFintypeDomain
variable {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)] {S : Type*}
/-- Unconditional semi-graphoid equivalence between Dawid's joint independence
`dawidCondIndep hp (Option.some '' A) ({none} ∪ Option.some '' B) (Option.some '' C)` and
`CrossRegimeIndep p A C ∧ AllRegimesCondIndep hp A B C`. -/
theorem dawidCondIndep_joint_iff_cross_and_allRegimes [Fintype (∀ v, α v)]
    {p : S → (∀ v, α v) → ℝ} {A B C : Set V} (hp : ∀ s, IsProbDist (p s)) :
    dawidCondIndep hp (Option.some '' A) ({none} ∪ Option.some '' B) (Option.some '' C) ↔
      CrossRegimeIndep p A C ∧ AllRegimesCondIndep hp A B C := by
  rw [crossRegimeIndep_iff_dawidCondIndep hp, allRegimesCondIndep_iff_dawidCondIndep hp]
  have hsemi := isSemiGraphoid_dawidCondIndep hp
  refine ⟨fun h ↦ ⟨hsemi.decomp h, ?_⟩, fun ⟨h₁, h₂⟩ ↦ hsemi.contraction h₁ h₂⟩
  rw [Set.union_comm]; exact hsemi.weak_union (Set.union_comm ({none} : Set (Option V)) _ ▸ h)
/-- Combining cross-regime independence $A \perp \sigma \mid C$ with uniform within-regime
conditional independence $B \perp A \mid (C ; \sigma)$ yields joint independence
$A \perp (B, \sigma) \mid C$. -/
theorem CrossRegimeIndep.joint_of_allRegimesCondIndep [Fintype (∀ v, α v)]
    {p : S → (∀ v, α v) → ℝ} {hp : ∀ s, IsProbDist (p s)} {A B C : Set V}
    (hCross : CrossRegimeIndep p A C) (hAll : AllRegimesCondIndep hp B A C) :
    JointRegimeCondIndep p A B C := by
  obtain ⟨q, hq_dep, hq⟩ := hCross; have hAB : AllRegimesCondIndep hp A B C := hAll.symm
  refine ⟨q, hq_dep, fun s x hBC_pos ↦ ?_⟩
  have hC_pos : 0 < cylinderMarginal (p s) C x :=
    hBC_pos.trans_le (cylinderMarginal_mono_subset (hp s).nonneg Set.subset_union_right x)
  rw [← hq s x hC_pos, div_eq_div_iff hBC_pos.ne' hC_pos.ne']
  have ht : ∀ U : Set V,
      DependsOn (({y : ∀ v, α v | ∀ v ∈ U, y v = x v}).indicator fun _ ↦ (1 : ℝ)) U :=
    fun U z₁ z₂ hz ↦ by
      have hm : (∀ v ∈ U, z₁ v = x v) ↔ ∀ v ∈ U, z₂ v = x v :=
        forall₂_congr fun v hv ↦ by rw [hz v hv]
      by_cases h : ∀ v ∈ U, z₁ v = x v
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hm.mp h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hm.mpr h)]
  have hfib : ∀ U : Set V,
      cylinderMarginal
        (fun y ↦ p s y * ({y : ∀ v, α v | ∀ v ∈ U, y v = x v}).indicator (fun _ ↦ (1 : ℝ)) y)
        C x = cylinderMarginal (p s) (U ∪ C) x := fun U ↦ by
    classical
    rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hU : ∀ v ∈ U, y v = x v
    · rw [Set.indicator_of_mem (hU : y ∈ {y | ∀ v ∈ U, y v = x v}), mul_one]
      exact ite_congr (propext ⟨fun hC v hv ↦ hv.elim (hU v) (hC v),
        fun hUC v hv ↦ hUC v (.inr hv)⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
    · rw [Set.indicator_of_notMem (hU : y ∉ {y | ∀ v ∈ U, y v = x v}), mul_zero, ite_self]
      exact (ite_eq_right fun hUC ↦ hU fun v hv ↦ hUC v (.inl hv)).symm
  have hinter : ({y : ∀ v, α v | ∀ v ∈ A, y v = x v} ∩ {y | ∀ v ∈ B, y v = x v}) =
      {y | ∀ v ∈ A ∪ B, y v = x v} := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun ⟨ha, hb⟩ v hv ↦ hv.elim (ha v) (hb v),
      fun h ↦ ⟨fun v hv ↦ h v (.inl hv), fun v hv ↦ h v (.inr hv)⟩⟩
  have hmul := (configCondIndep_iff_indicator_cylinderMarginal (hp s) A B C).mp
    (hAB s) _ _ (ht A) (ht B) x
  rwa [hinter, hfib (A ∪ B), hfib A, hfib B] at hmul

private lemma sum_cylinderMarginal_disjoint_ext (p : (∀ v, α v) → ℝ) {U D : Set V}
    [Fintype (∀ v : D, α v.1)] (hUD : Disjoint U D) (x : ∀ v, α v) :
    (∑ z : ∀ v : D, α v.1, cylinderMarginal p (U ∪ D) (patchSubConfig z x)) =
      cylinderMarginal p U x := by
  classical
  simp_rw [cylinderMarginal_eq_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_eq_single (fun v : D ↦ y v.1)]
  · refine ite_congr (propext ⟨fun h v hvU ↦ ?_, fun h v hv ↦ ?_⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
    · simpa [patchSubConfig_of_notMem _ _ (Set.disjoint_left.mp hUD hvU)] using h v (.inl hvU)
    · rcases hv with hvU | hvD
      · rw [patchSubConfig_of_notMem _ _ (Set.disjoint_left.mp hUD hvU), h v hvU]
      · rw [patchSubConfig_of_mem _ _ hvD]
  · intro z _ hne; refine ite_eq_right fun hall ↦ hne (funext fun ⟨v, hvD⟩ ↦ ?_)
    have hv := hall v (.inr hvD); rw [patchSubConfig_of_mem _ _ hvD] at hv; exact hv.symm
  · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
/-- Equivalence between `JointRegimeCondIndep p A B C` and
`CrossRegimeIndep p A C ∧ AllRegimesCondIndep hp A B C` when `A \ C` and `B \ C` are disjoint. -/
theorem jointRegimeCondIndep_iff_cross_and_allRegimes [Fintype (∀ v, α v)]
    {p : S → (∀ v, α v) → ℝ} (hp : ∀ s, IsProbDist (p s)) {A B C : Set V}
    (hdisj : Disjoint (A \ C) (B \ C)) :
    JointRegimeCondIndep p A B C ↔ CrossRegimeIndep p A C ∧ AllRegimesCondIndep hp A B C := by
  refine ⟨fun ⟨q, hq_dep, hq⟩ ↦ ?_, fun ⟨hC, hA⟩ ↦ hC.joint_of_allRegimesCondIndep hA.symm⟩
  classical
  let B' : Set V := B \ C
  have hAC_disj : Disjoint (A ∪ C) B' := by
    rw [Set.disjoint_left]; rintro v (hvA | hvC) ⟨hvB, hvnC⟩
    exacts [Set.disjoint_left.mp hdisj ⟨hvA, hvnC⟩ ⟨hvB, hvnC⟩, hvnC hvC]
  have hC_disj : Disjoint C B' := Set.disjoint_sdiff_right
  have huBC : C ∪ B' = B ∪ C := by rw [Set.union_comm, Set.sdiff_union_self]
  have huABC : (A ∪ C) ∪ B' = A ∪ B ∪ C := by
    ext v; simp only [B', Set.mem_union, Set.mem_sdiff]; tauto
  have hpoint : ∀ (s : S) (y : ∀ v, α v),
      cylinderMarginal (p s) (A ∪ B ∪ C) y = q y * cylinderMarginal (p s) (B ∪ C) y := fun s y ↦ by
    by_cases h0 : cylinderMarginal (p s) (B ∪ C) y = 0
    · rw [h0, le_antisymm ((cylinderMarginal_mono_subset (hp s).nonneg
        (by intro v hv; simp only [Set.mem_union] at hv ⊢; tauto) y).trans_eq h0)
        (cylinderMarginal_nonneg (hp s).nonneg _ _), mul_zero]
    · exact (div_eq_iff h0).mp (hq s y
        (lt_of_le_of_ne (cylinderMarginal_nonneg (hp s).nonneg _ _) (Ne.symm h0)))
  have hAC_eq : ∀ (s : S) (x : ∀ v, α v),
      cylinderMarginal (p s) (A ∪ C) x = q x * cylinderMarginal (p s) C x := fun s x ↦ by
    rw [← sum_cylinderMarginal_disjoint_ext (p s) hAC_disj x,
      ← sum_cylinderMarginal_disjoint_ext (p s) hC_disj x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hqy : q (patchSubConfig z x) = q x :=
      hq_dep fun v hv ↦ patchSubConfig_of_notMem z x (Set.disjoint_left.mp hAC_disj hv)
    rw [huABC, huBC, hpoint s (patchSubConfig z x), hqy]
  refine ⟨⟨q, hq_dep, fun s x hpos ↦ (div_eq_iff hpos.ne').mpr (hAC_eq s x)⟩, fun s ↦ ?_⟩
  rw [configCondIndep_iff_cylinderMarginal (hp s) hdisj]; intro x
  rw [Set.sdiff_union_self, Set.sdiff_union_self,
    show (A \ C) ∪ (B \ C) ∪ C = A ∪ B ∪ C by ext; simp only [Set.mem_union, Set.mem_sdiff]; tauto,
    hpoint s x, hAC_eq s x]; ring
/-- Left triviality of cross-regime independence: $\emptyset \perp \sigma \mid C$. -/
theorem CrossRegimeIndep.empty_left (p : S → (∀ v, α v) → ℝ) (C : Set V) :
    CrossRegimeIndep p ∅ C :=
  ⟨fun _ ↦ 1, fun _ _ _ ↦ rfl, fun _ _ hpos ↦ by rw [Set.empty_union, div_self hpos.ne']⟩
/-- Subset reflexivity of cross-regime independence: $A \subseteq C$ implies
$A \perp \sigma \mid C$. -/
theorem CrossRegimeIndep.of_subset_right {p : S → (∀ v, α v) → ℝ} {A C : Set V} (hAC : A ⊆ C) :
    CrossRegimeIndep p A C :=
  ⟨fun _ ↦ 1, fun _ _ _ ↦ rfl, fun _ _ hpos ↦ by
    rw [Set.union_eq_self_of_subset_left hAC, div_self hpos.ne']⟩
/-- Weak union of `JointRegimeCondIndep` onto cross-regime independence conditioning on `B ∪ C`. -/
theorem JointRegimeCondIndep.weak_union_regime {p : S → (∀ v, α v) → ℝ} {A B C : Set V}
    (h : JointRegimeCondIndep p A B C) : CrossRegimeIndep p A (B ∪ C) := by
  obtain ⟨q, hq_dep, hq⟩ := h
  refine ⟨q, hq_dep.mono (by intro v hv; simp only [Set.mem_union] at hv ⊢; tauto), fun s x hs ↦ ?_⟩
  rw [← Set.union_assoc]; exact hq s x hs
section WithPiFintype
variable [Fintype (∀ v, α v)] {p : S → (∀ v, α v) → ℝ}
/-- Simplified equivalence between `JointRegimeCondIndep p A B C` and
`CrossRegimeIndep p A C ∧ AllRegimesCondIndep hp A B C` for disjoint `A` and `B`. -/
theorem jointRegimeCondIndep_iff_cross_and_allRegimes_of_disjoint (hp : ∀ s, IsProbDist (p s))
    {A B C : Set V} (hAB : Disjoint A B) :
    JointRegimeCondIndep p A B C ↔ CrossRegimeIndep p A C ∧ AllRegimesCondIndep hp A B C :=
  jointRegimeCondIndep_iff_cross_and_allRegimes hp (hAB.mono Set.sdiff_subset Set.sdiff_subset)
/-- Bridge from `JointRegimeCondIndep p A B C` ($A \perp (B, \sigma) \mid C$) to Dawid's
two-regime conditional independence when `A \ C` and `B \ C` are disjoint. -/
theorem jointRegimeCondIndep_iff_dawidCondIndep (hp : ∀ s, IsProbDist (p s)) {A B C : Set V}
    (hdisj : Disjoint (A \ C) (B \ C)) :
    JointRegimeCondIndep p A B C ↔
      dawidCondIndep hp (Option.some '' A) ({none} ∪ Option.some '' B) (Option.some '' C) :=
  (jointRegimeCondIndep_iff_cross_and_allRegimes hp hdisj).trans
    (dawidCondIndep_joint_iff_cross_and_allRegimes hp).symm
/-- Simplified bridge from `JointRegimeCondIndep` to `dawidCondIndep` for disjoint `A` and `B`. -/
theorem jointRegimeCondIndep_iff_dawidCondIndep_of_disjoint (hp : ∀ s, IsProbDist (p s))
    {A B C : Set V} (hAB : Disjoint A B) :
    JointRegimeCondIndep p A B C ↔
      dawidCondIndep hp (Option.some '' A) ({none} ∪ Option.some '' B) (Option.some '' C) :=
  jointRegimeCondIndep_iff_dawidCondIndep hp (hAB.mono Set.sdiff_subset Set.sdiff_subset)
/-- Left subset monotonicity of cross-regime independence. -/
theorem CrossRegimeIndep.mono_left {hp : ∀ s, IsProbDist (p s)} {A A' C : Set V} (hA : A' ⊆ A)
    (h : CrossRegimeIndep p A C) : CrossRegimeIndep p A' C :=
  (crossRegimeIndep_iff_dawidCondIndep hp).mpr <|
    (isSemiGraphoid_dawidCondIndep hp).mono_left (Set.image_mono hA)
      ((crossRegimeIndep_iff_dawidCondIndep hp).mp h)
/-- Weak union for cross-regime independence: $(A \cup D) \perp \sigma \mid C$ implies
$A \perp \sigma \mid (C \cup D)$. -/
theorem CrossRegimeIndep.weak_union {hp : ∀ s, IsProbDist (p s)} {A D C : Set V}
    (h : CrossRegimeIndep p (A ∪ D) C) : CrossRegimeIndep p A (C ∪ D) := by
  have hsemi := isSemiGraphoid_dawidCondIndep hp
  have hd := (crossRegimeIndep_iff_dawidCondIndep hp).mp h; rw [Set.image_union] at hd
  have hw := hsemi.symm (hsemi.weak_union (hsemi.symm hd)); rw [← Set.image_union] at hw
  exact (crossRegimeIndep_iff_dawidCondIndep hp).mpr hw
/-- Contraction for cross-regime independence: $A \perp \sigma \mid C$ and
$D \perp \sigma \mid (A \cup C)$ imply $(A \cup D) \perp \sigma \mid C$. -/
theorem CrossRegimeIndep.contraction {hp : ∀ s, IsProbDist (p s)} {A D C : Set V}
    (h₁ : CrossRegimeIndep p A C) (h₂ : CrossRegimeIndep p D (A ∪ C)) :
    CrossRegimeIndep p (A ∪ D) C := by
  have hsemi := isSemiGraphoid_dawidCondIndep hp
  have hd₁ := hsemi.symm ((crossRegimeIndep_iff_dawidCondIndep hp).mp h₁)
  have hd₂ := hsemi.symm ((crossRegimeIndep_iff_dawidCondIndep hp).mp h₂)
  rw [Set.image_union] at hd₂
  have hc := hsemi.symm (hsemi.contraction hd₁ hd₂); rw [← Set.image_union] at hc
  exact (crossRegimeIndep_iff_dawidCondIndep hp).mpr hc
/-- Decomposition of `JointRegimeCondIndep` onto `CrossRegimeIndep` when `A \ C` and `B \ C` are
disjoint. -/
theorem JointRegimeCondIndep.crossRegimeIndep {A B C : Set V} (hp : ∀ s, IsProbDist (p s))
    (hdisj : Disjoint (A \ C) (B \ C)) (h : JointRegimeCondIndep p A B C) :
    CrossRegimeIndep p A C := ((jointRegimeCondIndep_iff_cross_and_allRegimes hp hdisj).mp h).1
/-- Decomposition of `JointRegimeCondIndep` onto `CrossRegimeIndep` for disjoint `A` and `B`. -/
theorem JointRegimeCondIndep.crossRegimeIndep_of_disjoint {A B C : Set V}
    (hp : ∀ s, IsProbDist (p s)) (hAB : Disjoint A B) (h : JointRegimeCondIndep p A B C) :
    CrossRegimeIndep p A C := h.crossRegimeIndep hp (hAB.mono Set.sdiff_subset Set.sdiff_subset)
/-- Weak union of `JointRegimeCondIndep` onto `AllRegimesCondIndep` when `A \ C` and `B \ C` are
disjoint. -/
theorem JointRegimeCondIndep.allRegimesCondIndep {A B C : Set V} (hp : ∀ s, IsProbDist (p s))
    (hdisj : Disjoint (A \ C) (B \ C)) (h : JointRegimeCondIndep p A B C) :
    AllRegimesCondIndep hp A B C :=
  ((jointRegimeCondIndep_iff_cross_and_allRegimes hp hdisj).mp h).2
/-- Weak union of `JointRegimeCondIndep` onto `AllRegimesCondIndep` for disjoint `A` and `B`. -/
theorem JointRegimeCondIndep.allRegimesCondIndep_of_disjoint {A B C : Set V}
    (hp : ∀ s, IsProbDist (p s)) (hAB : Disjoint A B) (h : JointRegimeCondIndep p A B C) :
    AllRegimesCondIndep hp A B C :=
  h.allRegimesCondIndep hp (hAB.mono Set.sdiff_subset Set.sdiff_subset)
end WithPiFintype
end WithFintypeDomain
end RegimeCalculus

/-! ### 3. Discrete Pushforwards, Event Probabilities, and Absolute Continuity -/
section PushforwardAndAbsCont
section GeneralPushforward
variable {X Y Z : Type*} [Fintype X]
/-- Discrete pushforward (marginalization) of `p : X → ℝ` along `φ : X → Y` on finite `X`. -/
noncomputable def mapDist (φ : X → Y) (p : X → ℝ) (y : Y) : ℝ := by
  classical
  exact ∑ x : X, if φ x = y then p x else 0
/-- Definitional unfolding of `mapDist`. -/
lemma mapDist_def (φ : X → Y) (p : X → ℝ) :
    mapDist φ p = fun y ↦ by classical exact ∑ x : X, if φ x = y then p x else 0 := rfl
/-- Pointwise evaluation of `mapDist` under decidable equality on `Y`. -/
@[simp, grind =] lemma mapDist_apply [DecidableEq Y] (φ : X → Y) (p : X → ℝ) (y : Y) :
    mapDist φ p y = ∑ x : X, if φ x = y then p x else 0 := by
  dsimp only [mapDist]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
/-- Pushing forward along `id` returns `p` unchanged. -/
@[simp] theorem mapDist_id (p : X → ℝ) : mapDist id p = p := by
  classical
  funext y; rw [mapDist_apply]
  simp only [id_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Pushing forward a finite probability distribution along `φ : X → Y` yields a probability
distribution on `Y`. -/
theorem isProbDist_mapDist [Fintype Y] (φ : X → Y) {p : X → ℝ} (hp : IsProbDist p) :
    IsProbDist (mapDist φ p) := by
  classical
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ Finset.sum_nonneg fun x _ ↦ by split_ifs; exacts [hp.nonneg x, le_rfl], ?_⟩
  simp_rw [mapDist_apply]; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hp.sum_eq_one]
/-- Discrete event probability $\sum_{x \in E} p(x)$ of `E : Set X` under `p : X → ℝ`. -/
noncomputable def eventProb (p : X → ℝ) (E : Set X) : ℝ := by
  classical
  exact ∑ x : X, if x ∈ E then p x else 0
/-- Definitional unfolding of `eventProb`. -/
lemma eventProb_def (p : X → ℝ) (E : Set X) :
    eventProb p E = (by classical exact ∑ x : X, if x ∈ E then p x else 0) := rfl
/-- Decidable-membership evaluation formula for `eventProb p E`. -/
@[simp, grind =] lemma eventProb_apply (p : X → ℝ) (E : Set X) [DecidablePred (· ∈ E)] :
    eventProb p E = ∑ x : X, if x ∈ E then p x else 0 := by
  dsimp only [eventProb]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
/-- The empty event has `eventProb` equal to `0`. -/
@[simp high] theorem eventProb_empty (p : X → ℝ) : eventProb p ∅ = 0 := by
  rw [eventProb_apply]; simp
/-- The full event `Set.univ` has `eventProb` equal to `∑ x, p x`. -/
@[simp high] theorem eventProb_univ (p : X → ℝ) : eventProb p Set.univ = ∑ x : X, p x := by
  rw [eventProb_apply]; simp
/-- Under any finite probability distribution `p`, `eventProb p Set.univ = 1`. -/
theorem eventProb_univ_of_isProbDist {p : X → ℝ} (hp : IsProbDist p) :
    eventProb p Set.univ = 1 := by rw [eventProb_univ, hp.sum_eq_one]
/-- The singleton event `{x}` has `eventProb p {x} = p x`. -/
@[simp] theorem eventProb_singleton (p : X → ℝ) (x : X) : eventProb p {x} = p x := by
  classical
  rw [eventProb_apply]
  simp only [Set.mem_singleton_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- If `p` is pointwise nonnegative, then `eventProb p E ≥ 0` for every event `E`. -/
theorem eventProb_nonneg {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (E : Set X) : 0 ≤ eventProb p E := by
  classical
  rw [eventProb_apply]; exact Finset.sum_nonneg fun x _ ↦ by split_ifs; exacts [hp x, le_rfl]
/-- Event probability of a pushforward equals preimage event probability. -/
theorem eventProb_mapDist [Fintype Y] (φ : X → Y) (p : X → ℝ) (E : Set Y) :
    eventProb (mapDist φ p) E = eventProb p (φ ⁻¹' E) := by
  classical
  rw [eventProb_apply, eventProb_apply]; simp_rw [mapDist_apply]
  have hinner : ∀ y : Y, (if y ∈ E then ∑ x : X, if φ x = y then p x else 0 else 0) =
      ∑ x : X, if y ∈ E ∧ φ x = y then p x else 0 := fun y ↦ by
    split_ifs with hy
    · exact Finset.sum_congr rfl fun _ _ ↦ ite_congr (propext ⟨fun h ↦ ⟨hy, h⟩, fun h ↦ h.2⟩)
        (fun _ ↦ rfl) (fun _ ↦ rfl)
    · symm; exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h ↦ hy h.1
  simp_rw [hinner]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (φ x)]
  exacts [by simp only [and_true, Set.mem_preimage],
    fun _ _ hne ↦ ite_eq_right fun h ↦ hne h.2.symm, fun hm ↦ (hm (Finset.mem_univ _)).elim]
/-- Expresses `mapDist φ p y` as `eventProb p (φ ⁻¹' {y})`. -/
theorem mapDist_eq_eventProb (φ : X → Y) (p : X → ℝ) (y : Y) :
    mapDist φ p y = eventProb p (φ ⁻¹' {y}) := by
  classical
  rw [mapDist_apply, eventProb_apply]; simp only [Set.mem_preimage, Set.mem_singleton_iff]
/-- Functoriality of discrete pushforwards: `mapDist ψ (mapDist φ p) = mapDist (ψ ∘ φ) p`. -/
theorem mapDist_comp [Fintype Y] (ψ : Y → Z) (φ : X → Y) (p : X → ℝ) :
    mapDist ψ (mapDist φ p) = mapDist (ψ ∘ φ) p :=
  funext fun z ↦ by rw [mapDist_eq_eventProb, eventProb_mapDist, mapDist_eq_eventProb]; rfl
/-- Discrete absolute continuity (positivity) $P_e \ll P_o$: every event `E : Set X` with strictly
positive probability under `pe` also has strictly positive probability under `po`. -/
def IsDiscreteAbsCont (pe po : X → ℝ) : Prop := ∀ E : Set X, 0 < eventProb pe E → 0 < eventProb po E
/-- Definitional unfolding of `IsDiscreteAbsCont`. -/
lemma isDiscreteAbsCont_def (pe po : X → ℝ) :
    IsDiscreteAbsCont pe po = ∀ E : Set X, 0 < eventProb pe E → 0 < eventProb po E := rfl
/-- Event-level characterization of `IsDiscreteAbsCont`. -/
@[simp, grind =] lemma isDiscreteAbsCont_iff {pe po : X → ℝ} :
    IsDiscreteAbsCont pe po ↔ ∀ E : Set X, 0 < eventProb pe E → 0 < eventProb po E := Iff.rfl
/-- Reflexivity of discrete absolute continuity. -/
@[refl] theorem IsDiscreteAbsCont.refl (p : X → ℝ) : IsDiscreteAbsCont p p := fun _ h ↦ h
/-- Transitivity of discrete absolute continuity. -/
theorem IsDiscreteAbsCont.trans {p₁ p₂ p₃ : X → ℝ}
    (h₁₂ : IsDiscreteAbsCont p₁ p₂) (h₂₃ : IsDiscreteAbsCont p₂ p₃) :
    IsDiscreteAbsCont p₁ p₃ := fun E hE ↦ h₂₃ E (h₁₂ E hE)
/-- For finite probability distributions `pe` and `po`, `IsDiscreteAbsCont pe po` holds iff
`0 < pe x → 0 < po x` for every point `x : X`. -/
theorem isDiscreteAbsCont_iff_pointwise {pe po : X → ℝ}
    (hpe : IsProbDist pe) (hpo : IsProbDist po) :
    IsDiscreteAbsCont pe po ↔ ∀ x : X, 0 < pe x → 0 < po x := by
  refine ⟨fun h x hx ↦ ?_, fun h E hE ↦ ?_⟩
  · have hs := h {x} (by rwa [eventProb_singleton]); rwa [eventProb_singleton] at hs
  · classical
    rw [eventProb_apply] at hE ⊢
    obtain ⟨x₀, hx₀E, hx₀_pos⟩ : ∃ x₀ ∈ E, 0 < pe x₀ := by
      by_contra! hall
      have hzero : (∑ x : X, if x ∈ E then pe x else 0) = 0 := Finset.sum_eq_zero fun x _ ↦ by
        split_ifs with hx; exacts [le_antisymm (hall x hx) (hpe.nonneg x), rfl]
      linarith
    have hle : (if x₀ ∈ E then po x₀ else 0) ≤ ∑ x : X, if x ∈ E then po x else 0 :=
      Finset.single_le_sum (f := fun x ↦ if x ∈ E then po x else 0)
        (fun x _ ↦ by split_ifs; exacts [hpo.nonneg x, le_rfl]) (Finset.mem_univ x₀)
    rw [ite_eq_left hx₀E] at hle; exact (h x₀ hx₀_pos).trans_le hle
/-- Discrete absolute continuity is preserved under pushforward along any map `φ : X → Y`. -/
theorem IsDiscreteAbsCont.mapDist [Fintype Y] {pe po : X → ℝ}
    (h : IsDiscreteAbsCont pe po) (φ : X → Y) :
    IsDiscreteAbsCont (mapDist φ pe) (mapDist φ po) := by
  intro E hE; rw [eventProb_mapDist] at hE ⊢; exact h (φ ⁻¹' E) hE
end GeneralPushforward
/-- Expresses `cylinderMarginal p T x` as `eventProb p {y | ∀ v ∈ T, y v = x v}`. -/
theorem cylinderMarginal_eq_eventProb {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] (p : (∀ v, α v) → ℝ) (T : Set V)
    (x : ∀ v, α v) : cylinderMarginal p T x = eventProb p {y | ∀ v ∈ T, y v = x v} := by
  classical
  rw [cylinderMarginal_eq_sum, eventProb_apply]
  exact (congrArg (fun i : Fintype (∀ v, α v) ↦ @Finset.sum _ ℝ _ (@Finset.univ _ i) _)
    (Subsingleton.elim Pi.instFintype _)).trans (Finset.sum_congr rfl fun _ _ ↦ by simp)
/-- Marginal-projection bridge: pushing `p : (∀ v : V, α v) → ℝ` forward along coordinate
restriction `y ↦ fun v' ↦ y (f v')` evaluates on cylinder `T ⊆ V'` to
`cylinderMarginal p (f '' T) x`. -/
theorem cylinderMarginal_mapDist_pi {V V' : Type*} [Fintype V] [Fintype V'] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] (f : V' → V) (p : (∀ v, α v) → ℝ)
    (T : Set V') (x : ∀ v, α v) :
    cylinderMarginal (mapDist (fun (y : ∀ v, α v) (v' : V') ↦ y (f v')) p)
        T (fun v' ↦ x (f v')) = cylinderMarginal p (f '' T) x := by
  classical
  rw [cylinderMarginal_eq_eventProb, eventProb_mapDist, cylinderMarginal_eq_eventProb]
  congr 1; ext y; simp
/-- For finite product probability distributions `pe` and `po`, `IsDiscreteAbsCont pe po` holds iff
`0 < cylinderMarginal pe T x → 0 < cylinderMarginal po T x` for all `T ⊆ V` and `x`. -/
theorem isDiscreteAbsCont_iff_cylinderMarginal {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {pe po : (∀ v, α v) → ℝ}
    (hpe : IsProbDist pe) (hpo : IsProbDist po) :
    IsDiscreteAbsCont pe po ↔
      ∀ (T : Set V) (x : ∀ v, α v), 0 < cylinderMarginal pe T x → 0 < cylinderMarginal po T x := by
  refine ⟨fun h T x hx ↦ ?_, fun h ↦ (isDiscreteAbsCont_iff_pointwise hpe hpo).mpr fun x hx ↦ ?_⟩
  · rw [cylinderMarginal_eq_eventProb] at hx ⊢; exact h _ hx
  · have hu := h Set.univ x (by rwa [cylinderMarginal_univ]); rwa [cylinderMarginal_univ] at hu

private noncomputable def liftEmbeddingConfig {V V' : Type*} {α : V → Type*} (e : V' ↪ V)
    (x₀ : ∀ v, α v) (z : ∀ v', α (e v')) (v : V) : α v := by
  classical
  exact if h : ∃ v', e v' = v then h.choose_spec ▸ z h.choose else x₀ v
private lemma liftEmbeddingConfig_apply {V V' : Type*} {α : V → Type*} (e : V' ↪ V)
    (x₀ : ∀ v, α v) (z : ∀ v', α (e v')) (v' : V') :
    liftEmbeddingConfig e x₀ z (e v') = z v' := by
  classical
  dsimp only [liftEmbeddingConfig]; have hex : ∃ w', e w' = e v' := ⟨v', rfl⟩
  rw [dite_eq_left hex]
  have hw : ∀ (w' : V') (h : e w' = e v'), h ▸ z w' = z v' := fun w' h ↦ by
    cases e.injective h; rfl
  exact hw hex.choose hex.choose_spec
/-- Marginal-projection invariance of `CrossRegimeIndep` along `e : V' ↪ V`. -/
theorem crossRegimeIndep_mapDist_embedding_iff {V V' S : Type*} [Fintype V] [Fintype V']
    {α : V → Type*} [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {e : V' ↪ V}
    {p : S → (∀ v, α v) → ℝ} {A C : Set V'} (hp : ∀ s, IsProbDist (p s)) :
    CrossRegimeIndep (fun s ↦ mapDist (fun (y : ∀ v, α v) (v' : V') ↦ y (e v')) (p s)) A C ↔
      CrossRegimeIndep p (e '' A) (e '' C) := by
  classical
  have hp_map : ∀ s, IsProbDist (mapDist (fun (y : ∀ v, α v) (v' : V') ↦ y (e v')) (p s)) :=
    fun s ↦ isProbDist_mapDist _ (hp s)
  rw [crossRegimeIndep_iff_mul_eq hp_map, crossRegimeIndep_iff_mul_eq hp]
  refine ⟨fun h s₀ s₁ x ↦ ?_, fun h s₀ s₁ z ↦ ?_⟩
  · have hz := h s₀ s₁ (fun v' ↦ x (e v'))
    rwa [cylinderMarginal_mapDist_pi, cylinderMarginal_mapDist_pi, cylinderMarginal_mapDist_pi,
      cylinderMarginal_mapDist_pi, Set.image_union] at hz
  · let x := liftEmbeddingConfig e (hp s₀).nonempty.some z
    have hx : (fun v' ↦ x (e v')) = z := funext (liftEmbeddingConfig_apply e _ z)
    rw [← hx, cylinderMarginal_mapDist_pi, cylinderMarginal_mapDist_pi,
      cylinderMarginal_mapDist_pi, cylinderMarginal_mapDist_pi, Set.image_union]
    exact h s₀ s₁ x
/-- Marginal-projection invariance of `WithinRegimeCondIndep` along `e : V' ↪ V`. -/
theorem withinRegimeCondIndep_mapDist_embedding_iff {V V' S : Type*} [Finite V] [Finite V']
    {α : V → Type*} [∀ v, Finite (α v)] [Fintype (∀ v, α v)] {e : V' ↪ V}
    [Fintype (∀ v', α (e v'))] {p : S → (∀ v, α v) → ℝ} {A B C : Set V'}
    (hp : ∀ s, IsProbDist (p s)) (s : S) :
    WithinRegimeCondIndep
        (fun s' ↦ isProbDist_mapDist (fun (y : ∀ v, α v) (v' : V') ↦ y (e v')) (hp s'))
        s A B C ↔ WithinRegimeCondIndep hp s (e '' A) (e '' B) (e '' C) := by
  let _ : Fintype V := Fintype.ofFinite V; let _ : Fintype V' := Fintype.ofFinite V'
  let _ : ∀ v, Fintype (α v) := fun v ↦ Fintype.ofFinite (α v)
  rw [withinRegimeCondIndep_iff, withinRegimeCondIndep_iff,
    configCondIndep_iff_indicator_cylinderMarginal,
    configCondIndep_iff_indicator_cylinderMarginal]
  set proj : (∀ v, α v) → (∀ v', α (e v')) := fun y v' ↦ y (e v')
  have hweight : ∀ (t : Set (∀ v', α (e v'))) (x : ∀ v, α v),
      cylinderMarginal (fun z ↦ mapDist proj (p s) z * t.indicator (fun _ ↦ (1 : ℝ)) z)
          C (proj x) =
        cylinderMarginal (fun y ↦ p s y * (proj ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) y)
          (e '' C) x := fun t x ↦ by
    have hmap : (fun z ↦ mapDist proj (p s) z * t.indicator (fun _ ↦ (1 : ℝ)) z) =
        mapDist proj (fun y ↦ p s y * (proj ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) y) := by
      classical
      funext z; rw [mapDist_apply, mapDist_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hy; exacts [by subst hy; rfl, zero_mul _]
    rw [hmap, cylinderMarginal_mapDist_pi]
  refine ⟨fun h t₁ t₂ ht₁ ht₂ x ↦ ?_, fun h t₁' t₂' ht₁' ht₂' z ↦ ?_⟩
  · let x₀ := (hp s).nonempty.some
    let t₁' : Set (∀ v', α (e v')) := {z | liftEmbeddingConfig e x₀ z ∈ t₁}
    let t₂' : Set (∀ v', α (e v')) := {z | liftEmbeddingConfig e x₀ z ∈ t₂}
    have hpre₁ : (proj ⁻¹' t₁').indicator (fun _ ↦ (1 : ℝ)) = t₁.indicator (fun _ ↦ (1 : ℝ)) :=
      funext fun y ↦ ht₁ fun v ⟨v', _, hv⟩ ↦ by
        subst hv; exact liftEmbeddingConfig_apply e x₀ (proj y) v'
    have hpre₂ : (proj ⁻¹' t₂').indicator (fun _ ↦ (1 : ℝ)) = t₂.indicator (fun _ ↦ (1 : ℝ)) :=
      funext fun y ↦ ht₂ fun v ⟨v', _, hv⟩ ↦ by
        subst hv; exact liftEmbeddingConfig_apply e x₀ (proj y) v'
    have hpre₁₂ : (proj ⁻¹' (t₁' ∩ t₂')).indicator (fun _ ↦ (1 : ℝ)) =
        (t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) := funext fun y ↦ by
      rw [Set.preimage_inter, inter_indicator_one_apply, inter_indicator_one_apply,
        congrFun hpre₁ y, congrFun hpre₂ y]
    have hm := h t₁' t₂'
      (fun _ _ hz ↦ ht₁ fun v ⟨v', hv', hv⟩ ↦ by
        subst hv; rw [liftEmbeddingConfig_apply, liftEmbeddingConfig_apply]; exact hz v' hv')
      (fun _ _ hz ↦ ht₂ fun v ⟨v', hv', hv⟩ ↦ by
        subst hv; rw [liftEmbeddingConfig_apply, liftEmbeddingConfig_apply]; exact hz v' hv')
      (proj x)
    rwa [hweight (t₁' ∩ t₂') x, hweight t₁' x, hweight t₂' x, cylinderMarginal_mapDist_pi,
      hpre₁₂, hpre₁, hpre₂] at hm
  · let x := liftEmbeddingConfig e (hp s).nonempty.some z
    have hx : proj x = z := funext (liftEmbeddingConfig_apply e _ z)
    rw [← hx, hweight (t₁' ∩ t₂') x, hweight t₁' x, hweight t₂' x, cylinderMarginal_mapDist_pi]
    exact h (proj ⁻¹' t₁') (proj ⁻¹' t₂')
      (fun _ _ hy ↦ ht₁' fun v' hv' ↦ hy (e v') ⟨v', hv', rfl⟩)
      (fun _ _ hy ↦ ht₂' fun v' hv' ↦ hy (e v') ⟨v', hv', rfl⟩) x
/-- Marginal-projection invariance of `AllRegimesCondIndep` along `e : V' ↪ V`. -/
theorem allRegimesCondIndep_mapDist_embedding_iff {V V' S : Type*} [Finite V] [Finite V']
    {α : V → Type*} [∀ v, Finite (α v)] [Fintype (∀ v, α v)] {e : V' ↪ V}
    [Fintype (∀ v', α (e v'))] {p : S → (∀ v, α v) → ℝ} {A B C : Set V'}
    (hp : ∀ s, IsProbDist (p s)) :
    AllRegimesCondIndep
        (fun s ↦ isProbDist_mapDist (fun (y : ∀ v, α v) (v' : V') ↦ y (e v')) (hp s)) A B C ↔
      AllRegimesCondIndep hp (e '' A) (e '' B) (e '' C) :=
  forall_congr' fun s ↦ withinRegimeCondIndep_mapDist_embedding_iff hp s
/-- Marginal-projection invariance of `JointRegimeCondIndep` along `e : V' ↪ V`. -/
theorem jointRegimeCondIndep_mapDist_embedding_iff {V V' S : Type*} [Fintype V] [Fintype V']
    {α : V → Type*} [∀ v, Fintype (α v)] [Fintype (∀ v, α v)] {e : V' ↪ V}
    {p : S → (∀ v, α v) → ℝ} {A B C : Set V'} (hp : ∀ s, IsProbDist (p s)) :
    JointRegimeCondIndep (fun s ↦ mapDist (fun (y : ∀ v, α v) (v' : V') ↦ y (e v')) (p s))
        A B C ↔ JointRegimeCondIndep p (e '' A) (e '' B) (e '' C) := by
  set proj : (∀ v, α v) → (∀ v', α (e v')) := fun y v' ↦ y (e v')
  refine ⟨fun ⟨q', hq'_dep, hq'⟩ ↦ ?_, fun ⟨q, hq_dep, hq⟩ ↦ ?_⟩
  · refine ⟨fun x ↦ q' (proj x), fun x₁ x₂ h ↦ hq'_dep fun v' hv' ↦ ?_, fun s x hpos ↦ ?_⟩
    · exact hv'.elim (fun hvA ↦ h (e v') (.inl ⟨v', hvA, rfl⟩))
        (fun hvC ↦ h (e v') (.inr ⟨v', hvC, rfl⟩))
    · have huBC : e '' B ∪ e '' C = e '' (B ∪ C) := (Set.image_union e B C).symm
      have huABC : e '' A ∪ e '' B ∪ e '' C = e '' (A ∪ B ∪ C) := by
        rw [Set.union_assoc, huBC, ← Set.image_union, Set.union_assoc]
      rw [huBC] at hpos ⊢
      rw [huABC, ← cylinderMarginal_mapDist_pi e (p s) (A ∪ B ∪ C) x,
        ← cylinderMarginal_mapDist_pi e (p s) (B ∪ C) x]
      exact hq' s (proj x) (by rwa [cylinderMarginal_mapDist_pi])
  · rcases isEmpty_or_nonempty S with _ | hneS
    · exact ⟨fun _ ↦ 0, fun _ _ _ ↦ rfl, fun s ↦ isEmptyElim s⟩
    · let x₀ := (hp hneS.some).nonempty.some
      refine ⟨fun z ↦ q (liftEmbeddingConfig e x₀ z), fun z₁ z₂ hz ↦ hq_dep fun v hv ↦ ?_,
        fun s z hpos ↦ ?_⟩
      · rcases hv with ⟨v', hv', rfl⟩ | ⟨v', hv', rfl⟩ <;>
          rw [liftEmbeddingConfig_apply, liftEmbeddingConfig_apply]
        exacts [hz v' (.inl hv'), hz v' (.inr hv')]
      · let x := liftEmbeddingConfig e x₀ z
        have hx : proj x = z := funext (liftEmbeddingConfig_apply e x₀ z)
        have huBC : e '' (B ∪ C) = e '' B ∪ e '' C := Set.image_union e B C
        have huABC : e '' (A ∪ B ∪ C) = e '' A ∪ e '' B ∪ e '' C := by
          rw [Set.image_union, Set.image_union]
        have hpos_x : 0 < cylinderMarginal (p s) (e '' B ∪ e '' C) x := by
          rwa [← hx, cylinderMarginal_mapDist_pi, huBC] at hpos
        conv_lhs => rw [← hx]
        rw [cylinderMarginal_mapDist_pi, cylinderMarginal_mapDist_pi, huABC, huBC]
        exact hq s x hpos_x
end PushforwardAndAbsCont

end Papers.arxiv_1010_3425
