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


public import Papers.arxiv_1010_3425.GeneralGRecursion

/-!
# Point-Event Conditional Independence and Potential-Response Carriers

Formalization of point-event conditional independence (`PointCondIndep`) and the simultaneous
potential-response carrier, strategy constraint, positivity,
consistency, and sequential ignorability
conditions from Section 10.1 of `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`), under standard Lean
axioms.

## Main declarations

- **Point-event conditional independence**: `PointCondIndep`, `PointCondIndep.symm`,
  `pointCondIndep_of_cylinderMarginal_eq_zero`, `PointCondIndep.congr_cond`,
  `PointCondIndep.mono_right`, `pointCondIndep_iff_cylinderMarginal_of_disjoint`,
  `eventProb_uniform_finset`, `pointCondIndep_uniform`, `obsSuffix`.
- **Simultaneous potential-response carrier and conditions**: `PotRespVar`, `potRespSpace`,
  `potRespEquiv`, `inRegime`, `potRegimeDist`, `potStrategyConfig`, `HasObsStrategyPositivity`,
  `HasObsStrategyPositivity.hasStepActionPositivity`, `HasStrategyConstraint`,
  `HasStrategyConstraint.isDeterministicRegime`, `HasPRPositivity`, `HasPRConsistency`,
  `HasPRSeqIgnorability`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:potresp}`, `\label{cond:ignore}`: `PointCondIndep`, `obsSuffix`, `PotRespVar`,
  `potRespSpace`, `potRegimeDist`, `HasObsStrategyPositivity`, `HasStrategyConstraint`,
  `HasStrategyConstraint.isDeterministicRegime`, `HasPRPositivity`, `HasPRConsistency`,
  `HasPRSeqIgnorability`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph ProbabilityTheory
open scoped BigOperators

/-! ### 1. Point-Event Conditional Independence -/

section PointCondIndep

variable {V : Type*} {α : V → Type*} [Fintype (∀ v, α v)]

/-- Point-event conditional independence of coordinate blocks `A` and `B` given the point cylinder
`{ω | ∀ v ∈ C, ω v = x v}` under `p : (∀ v, α v) → ℝ`, in multiplicative `eventProb` form. -/
def PointCondIndep (p : (∀ v, α v) → ℝ) (A B C : Set V) (x : ∀ v, α v) : Prop :=
  ∀ z₁ z₂ : ∀ v, α v,
    eventProb p {ω | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ B, ω v = z₂ v) ∧ (∀ v ∈ C, ω v = x v)} *
        eventProb p {ω | ∀ v ∈ C, ω v = x v} =
      eventProb p {ω | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ C, ω v = x v)} *
        eventProb p {ω | (∀ v ∈ B, ω v = z₂ v) ∧ (∀ v ∈ C, ω v = x v)}

@[simp, grind =] lemma pointCondIndep_iff {p : (∀ v, α v) → ℝ} {A B C : Set V} {x : ∀ v, α v} :
    PointCondIndep p A B C x ↔ ∀ z₁ z₂ : ∀ v, α v,
      eventProb p {ω | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ B, ω v = z₂ v) ∧ (∀ v ∈ C, ω v = x v)} *
          eventProb p {ω | ∀ v ∈ C, ω v = x v} =
        eventProb p {ω | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ C, ω v = x v)} *
          eventProb p {ω | (∀ v ∈ B, ω v = z₂ v) ∧ (∀ v ∈ C, ω v = x v)} := Iff.rfl

/-- Symmetry of `PointCondIndep` in its first two coordinate-block arguments. -/
@[symm] theorem PointCondIndep.symm {p : (∀ v, α v) → ℝ} {A B C : Set V} {x : ∀ v, α v}
    (h : PointCondIndep p A B C x) : PointCondIndep p B A C x := fun z₁ z₂ ↦ by
  have heq : {ω : ∀ v, α v | (∀ v ∈ B, ω v = z₁ v) ∧ (∀ v ∈ A, ω v = z₂ v) ∧
      (∀ v ∈ C, ω v = x v)} =
      {ω | (∀ v ∈ A, ω v = z₂ v) ∧ (∀ v ∈ B, ω v = z₁ v) ∧ (∀ v ∈ C, ω v = x v)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; tauto
  rw [heq, h z₂ z₁, mul_comm]

/-- Agreement of two events on `{x | 0 < p x}` implies equality of `eventProb`. -/
lemma eventProb_congr_pos {X : Type*} [Fintype X] {p : X → ℝ} {E₁ E₂ : Set X}
    (h : ∀ x, 0 < p x → (x ∈ E₁ ↔ x ∈ E₂)) (hp : ∀ x, 0 ≤ p x) :
    eventProb p E₁ = eventProb p E₂ := by
  classical
  rw [eventProb_apply, eventProb_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · exact ite_congr (propext (h x (lt_of_le_of_ne (hp x) (Ne.symm hpx)))) (fun _ ↦ rfl) fun _ ↦ rfl

/-- Monotonicity of `eventProb p` for nonnegative `p`. -/
lemma eventProb_mono {X : Type*} [Fintype X] {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {E₁ E₂ : Set X} (hsub : E₁ ⊆ E₂) : eventProb p E₁ ≤ eventProb p E₂ := by
  classical
  rw [eventProb_apply, eventProb_apply]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx₁ : x ∈ E₁
  · rw [ite_eq_left hx₁, ite_eq_left (hsub hx₁)]
  · rw [ite_eq_right hx₁]; split_ifs; exacts [hp x, le_rfl]

/-- Conditioning-event congruence for `PointCondIndep` when conditioning cylinders agree on
`{ω | 0 < p ω}`. -/
theorem PointCondIndep.congr_cond {p : (∀ v, α v) → ℝ} (hp : ∀ ω, 0 ≤ p ω) (A B : Set V)
    {C₁ C₂ : Set V} {x₁ x₂ : ∀ v, α v}
    (hC : ∀ ω, 0 < p ω → ((∀ v ∈ C₁, ω v = x₁ v) ↔ (∀ v ∈ C₂, ω v = x₂ v))) :
    PointCondIndep p A B C₁ x₁ ↔ PointCondIndep p A B C₂ x₂ := by
  refine forall₂_congr fun z₁ z₂ ↦ ?_
  have h1 := eventProb_congr_pos
    (E₁ := {ω | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ B, ω v = z₂ v) ∧ (∀ v ∈ C₁, ω v = x₁ v)})
    (E₂ := {ω | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ B, ω v = z₂ v) ∧ (∀ v ∈ C₂, ω v = x₂ v)})
    (fun ω hω ↦ by simpa only [Set.mem_ofPred_eq] using
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ hC ω hω) hp
  have h2 := eventProb_congr_pos
    (E₁ := {ω | ∀ v ∈ C₁, ω v = x₁ v}) (E₂ := {ω | ∀ v ∈ C₂, ω v = x₂ v})
    (fun ω hω ↦ by simpa only [Set.mem_ofPred_eq] using hC ω hω) hp
  have h3 := eventProb_congr_pos
    (E₁ := {ω | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ C₁, ω v = x₁ v)})
    (E₂ := {ω | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ C₂, ω v = x₂ v)})
    (fun ω hω ↦ by simpa only [Set.mem_ofPred_eq] using and_congr_right fun _ ↦ hC ω hω) hp
  have h4 := eventProb_congr_pos
    (E₁ := {ω | (∀ v ∈ B, ω v = z₂ v) ∧ (∀ v ∈ C₁, ω v = x₁ v)})
    (E₂ := {ω | (∀ v ∈ B, ω v = z₂ v) ∧ (∀ v ∈ C₂, ω v = x₂ v)})
    (fun ω hω ↦ by simpa only [Set.mem_ofPred_eq] using and_congr_right fun _ ↦ hC ω hω) hp
  rw [h1, h2, h3, h4]

/-- Right subset monotonicity of `PointCondIndep`: `B' ⊆ B` preserves independence. -/
theorem PointCondIndep.mono_right [Finite V] [∀ v, Finite (α v)]
    {p : (∀ v, α v) → ℝ} {A B B' C : Set V} {x : ∀ v, α v}
    (hB : B' ⊆ B) (h : PointCondIndep p A B C x) : PointCondIndep p A B' C x := fun z₁ z₂ ↦ by
  classical
  let D : Set V := B \ B'
  let _ : Fintype (∀ v : D, α v.1) := Fintype.ofFinite _
  let lift : (∀ v : D, α v.1) → ∀ v, α v := fun u v ↦ if hv : v ∈ D then u ⟨v, hv⟩ else z₂ v
  have hpart : ∀ P : (∀ v, α v) → Prop,
      (∑ u : ∀ v : D, α v.1, eventProb p {ω | P ω ∧ ∀ v ∈ B, ω v = lift u v}) =
        eventProb p {ω | P ω ∧ ∀ v ∈ B', ω v = z₂ v} := fun P ↦ by
    simp_rw [eventProb_apply]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    let u₀ : ∀ v : D, α v.1 := fun v ↦ ω v.1
    rw [Finset.sum_eq_single u₀]
    · refine ite_congr (propext ?_) (fun _ ↦ rfl) fun _ ↦ rfl
      simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun _ ↦ ⟨fun hall v hv' ↦ ?_, fun h' v hvB ↦ ?_⟩
      · simpa [lift, show v ∉ D from fun hd ↦ hd.2 hv'] using hall v (hB hv')
      · by_cases hv' : v ∈ B'
        · simp [lift, show v ∉ D from fun hd ↦ hd.2 hv', h' v hv']
        · simp [lift, show v ∈ D from ⟨hvB, hv'⟩, u₀]
    · intro u _ hne; refine ite_eq_right fun hm ↦ hne (funext fun ⟨v, hvD⟩ ↦ ?_)
      simp only [Set.mem_ofPred_eq] at hm; simpa [lift, hvD, u₀] using (hm.2 v hvD.1).symm
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  have h1 := hpart (fun ω ↦ (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ C, ω v = x v))
  have h2 := hpart (fun ω ↦ ∀ v ∈ C, ω v = x v)
  have h1' : ∀ u, {ω : ∀ v, α v | ((∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ C, ω v = x v)) ∧
      ∀ v ∈ B, ω v = lift u v} =
      {ω | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ B, ω v = lift u v) ∧ (∀ v ∈ C, ω v = x v)} :=
    fun _ ↦ by ext ω; simp only [Set.mem_ofPred_eq]; tauto
  have h2' : ∀ u, {ω : ∀ v, α v | (∀ v ∈ C, ω v = x v) ∧ ∀ v ∈ B, ω v = lift u v} =
      {ω | (∀ v ∈ B, ω v = lift u v) ∧ (∀ v ∈ C, ω v = x v)} :=
    fun _ ↦ by ext ω; simp only [Set.mem_ofPred_eq, and_comm]
  have h1'' : {ω : ∀ v, α v | ((∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ C, ω v = x v)) ∧
      ∀ v ∈ B', ω v = z₂ v} =
      {ω | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ B', ω v = z₂ v) ∧ (∀ v ∈ C, ω v = x v)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; tauto
  have h2'' : {ω : ∀ v, α v | (∀ v ∈ C, ω v = x v) ∧ ∀ v ∈ B', ω v = z₂ v} =
      {ω | (∀ v ∈ B', ω v = z₂ v) ∧ (∀ v ∈ C, ω v = x v)} := by
    ext ω; simp only [Set.mem_ofPred_eq, and_comm]
  simp_rw [h1'] at h1; simp_rw [h2'] at h2; rw [h1''] at h1; rw [h2''] at h2
  rw [← h1, Finset.sum_mul]
  calc (∑ u : ∀ v : D, α v.1,
        eventProb p {ω | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ B, ω v = lift u v) ∧
          (∀ v ∈ C, ω v = x v)} * eventProb p {ω | ∀ v ∈ C, ω v = x v})
      = ∑ u : ∀ v : D, α v.1, eventProb p {ω | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ C, ω v = x v)} *
          eventProb p {ω | (∀ v ∈ B, ω v = lift u v) ∧ (∀ v ∈ C, ω v = x v)} :=
      Finset.sum_congr rfl fun u _ ↦ h z₁ (lift u)
    _ = _ := by rw [← Finset.mul_sum, h2]

section WithFintypeCoords
variable [Fintype V] [∀ v, Fintype (α v)]

/-- When `cylinderMarginal p C x = 0` for nonnegative `p`, `PointCondIndep p A B C x` holds. -/
theorem pointCondIndep_of_cylinderMarginal_eq_zero {p : (∀ v, α v) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (A B : Set V) {C : Set V} {x : ∀ v, α v} (h0 : cylinderMarginal p C x = 0) :
    PointCondIndep p A B C x := fun z₁ _ ↦ by
  rw [cylinderMarginal_eq_eventProb] at h0
  have hA0 : eventProb p {ω | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ C, ω v = x v)} = 0 :=
    le_antisymm ((eventProb_mono hp fun ω hω ↦ (Set.mem_ofPred_eq.mp hω).2).trans_eq h0)
      (eventProb_nonneg hp _)
  rw [h0, hA0, mul_zero, zero_mul]

/-- Single-configuration `cylinderMarginal` characterization of `PointCondIndep p A B C x` for
pairwise disjoint `A`, `B`, and `C`. -/
theorem pointCondIndep_iff_cylinderMarginal_of_disjoint {p : (∀ v, α v) → ℝ}
    {A B C : Set V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) (x : ∀ v, α v) :
    PointCondIndep p A B C x ↔ ∀ z : ∀ v, α v, (∀ v ∈ C, z v = x v) →
      cylinderMarginal p (A ∪ B ∪ C) z * cylinderMarginal p C x =
        cylinderMarginal p (A ∪ C) z * cylinderMarginal p (B ∪ C) z := by
  have hunion₂ : ∀ (U : Set V) (z : ∀ v, α v), (∀ v ∈ C, z v = x v) →
      {ω : ∀ v, α v | (∀ v ∈ U, ω v = z v) ∧ (∀ v ∈ C, ω v = x v)} =
        {ω | ∀ v ∈ U ∪ C, ω v = z v} := fun U z hz ↦ by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]
    exact ⟨fun ⟨hU, hC⟩ v hv ↦ hv.elim (hU v) fun hvC ↦ (hC v hvC).trans (hz v hvC).symm,
      fun h ↦ ⟨fun v hv ↦ h v (.inl hv), fun v hv ↦ (h v (.inr hv)).trans (hz v hv)⟩⟩
  refine ⟨fun h z hz ↦ ?_, fun h z₁ z₂ ↦ ?_⟩
  · have hz' := h z z
    have h3 : {ω : ∀ v, α v | (∀ v ∈ A, ω v = z v) ∧ (∀ v ∈ B, ω v = z v) ∧
        (∀ v ∈ C, ω v = x v)} = {ω | ∀ v ∈ A ∪ B ∪ C, ω v = z v} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]
      refine ⟨fun ⟨hA, hB, hC⟩ v hv ↦ ?_, fun hall ↦ ⟨fun v hv ↦ hall v (.inl (.inl hv)),
        fun v hv ↦ hall v (.inl (.inr hv)), fun v hv ↦ (hall v (.inr hv)).trans (hz v hv)⟩⟩
      rcases hv with (hvA | hvB) | hvC
      exacts [hA v hvA, hB v hvB, (hC v hvC).trans (hz v hvC).symm]
    rw [h3, hunion₂ A z hz, hunion₂ B z hz] at hz'
    simpa only [cylinderMarginal_eq_eventProb] using hz'
  · let z := patchConfig A z₁ (patchConfig B z₂ x)
    have hzA : ∀ v ∈ A, z v = z₁ v := fun v hv ↦ patchConfig_of_mem _ _ hv
    have hzB : ∀ v ∈ B, z v = z₂ v := fun v hv ↦ by
      dsimp only [z]
      rw [patchConfig_of_notMem _ _ (Set.disjoint_right.mp hAB hv), patchConfig_of_mem _ _ hv]
    have hzC : ∀ v ∈ C, z v = x v := fun v hv ↦ by
      dsimp only [z]
      rw [patchConfig_of_notMem _ _ (Set.disjoint_right.mp hAC hv),
        patchConfig_of_notMem _ _ (Set.disjoint_right.mp hBC hv)]
    have heq₃ : {ω : ∀ v, α v | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ B, ω v = z₂ v) ∧
        (∀ v ∈ C, ω v = x v)} = {ω | ∀ v ∈ A ∪ B ∪ C, ω v = z v} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]
      refine ⟨fun ⟨hA, hB, hC⟩ v hv ↦ ?_, fun hall ↦
        ⟨fun v hv ↦ (hall v (.inl (.inl hv))).trans (hzA v hv),
          fun v hv ↦ (hall v (.inl (.inr hv))).trans (hzB v hv),
          fun v hv ↦ (hall v (.inr hv)).trans (hzC v hv)⟩⟩
      rcases hv with (hvA | hvB) | hvC
      exacts [(hA v hvA).trans (hzA v hvA).symm, (hB v hvB).trans (hzB v hvB).symm,
        (hC v hvC).trans (hzC v hvC).symm]
    have heqA : {ω : ∀ v, α v | (∀ v ∈ A, ω v = z₁ v) ∧ (∀ v ∈ C, ω v = x v)} =
        {ω | ∀ v ∈ A ∪ C, ω v = z v} := by
      rw [← hunion₂ A z hzC]; ext ω; simp only [Set.mem_ofPred_eq]
      exact and_congr_left fun _ ↦ forall₂_congr fun v hv ↦ by rw [hzA v hv]
    have heqB : {ω : ∀ v, α v | (∀ v ∈ B, ω v = z₂ v) ∧ (∀ v ∈ C, ω v = x v)} =
        {ω | ∀ v ∈ B ∪ C, ω v = z v} := by
      rw [← hunion₂ B z hzC]; ext ω; simp only [Set.mem_ofPred_eq]
      exact and_congr_left fun _ ↦ forall₂_congr fun v hv ↦ by rw [hzB v hv]
    rw [heq₃, heqA, heqB]; simpa only [cylinderMarginal_eq_eventProb] using h z hzC

end WithFintypeCoords

end PointCondIndep

section UniformPointCondIndep

/-- Closed-form event probability on a finite product space under a constant weight `c` for
cylinder events fixing coordinates on `S : Finset V`. -/
theorem eventProb_uniform_finset {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] [Fintype (∀ v, α v)]
    (c : ℝ) (S : Finset V) (z : ∀ v, α v) :
    eventProb (fun _ : ∀ v, α v ↦ c) {u | ∀ v ∈ S, u v = z v} =
      (∏ v ∈ Finset.univ \ S, (Fintype.card (α v) : ℝ)) * c := by
  classical
  let φ : (∀ v : {v : V // v ∉ S}, α v.1) → ∀ v, α v :=
    fun t v ↦ if hv : v ∈ S then z v else t ⟨v, hv⟩
  rw [eventProb_apply]
  have hsum : (∑ u : ∀ v, α v, if u ∈ {u | ∀ v ∈ S, u v = z v} then c else 0) =
      ∑ _ : ∀ v : {v : V // v ∉ S}, α v.1, c := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun u _ v ↦ u v.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun u₁ hu₁ u₂ hu₂ heq ↦ funext fun v ↦ by
        have h₁ : ∀ v ∈ S, u₁ v = z v := (Finset.mem_filter.mp hu₁).2
        have h₂ : ∀ v ∈ S, u₂ v = z v := (Finset.mem_filter.mp hu₂).2
        by_cases hv : v ∈ S
        · exact (h₁ v hv).trans (h₂ v hv).symm
        · exact congrFun heq ⟨v, hv⟩)
      (fun t _ ↦ ⟨φ t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ dite_eq_left hv⟩,
        funext fun ⟨v, hv⟩ ↦ dite_eq_right hv⟩)
      (fun _ _ ↦ rfl)
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
  have hprod : (∏ v : {v : V // v ∉ S}, Fintype.card (α v.1)) =
      ∏ v ∈ Finset.univ \ S, Fintype.card (α v) := by
    rw [← Finset.prod_coe_sort (Finset.univ \ S)]
    let e : {v : V // v ∉ S} ≃ ↥(Finset.univ \ S) :=
      { toFun := fun v ↦ ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩⟩
        invFun := fun v ↦ ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
  rw [hprod, Nat.cast_prod]

/-- Under any uniform distribution `(fun _ ↦ c)` on a finite product space, any three pairwise
disjoint coordinate sets `A`, `B`, `C` satisfy `PointCondIndep` at any `x`. -/
theorem pointCondIndep_uniform {V : Type*} [Finite V] {α : V → Type*} [∀ v, Finite (α v)]
    [Fintype (∀ v, α v)] (c : ℝ) {A B C : Set V} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (x : ∀ v, α v) :
    PointCondIndep (fun _ : ∀ v, α v ↦ c) A B C x := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : ∀ v, Fintype (α v) := fun v ↦ Fintype.ofFinite (α v)
  let S (T : Set V) : Finset V := Finset.univ.filter (· ∈ T)
  rw [pointCondIndep_iff_cylinderMarginal_of_disjoint hAB hAC hBC x]
  intro z _
  have hto_fin : ∀ (T : Set V) (w : ∀ v, α v),
      cylinderMarginal (fun _ : ∀ v, α v ↦ c) T w =
        (∏ v ∈ Finset.univ \ S T, (Fintype.card (α v) : ℝ)) * c := fun T w ↦ by
    rw [cylinderMarginal_eq_eventProb]
    convert eventProb_uniform_finset c (S T) w using 2
    ext u; simp [S]
  rw [hto_fin (A ∪ B ∪ C) z, hto_fin C x, hto_fin (A ∪ C) z, hto_fin (B ∪ C) z]
  have hsplit₁ : Finset.univ \ S (A ∪ C) = (Finset.univ \ S (A ∪ B ∪ C)) ∪ S B := by
    ext v
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, Finset.mem_union,
      Set.mem_union, true_and]
    constructor
    · intro hnot; by_cases hvB : v ∈ B <;> tauto
    · rintro (h | hvB)
      · tauto
      · exact fun hAC' ↦ hAC'.elim (fun hA ↦ Set.disjoint_right.mp hAB hvB hA)
          (fun hC ↦ Set.disjoint_left.mp hBC hvB hC)
  have hdisj₁ : Disjoint (Finset.univ \ S (A ∪ B ∪ C)) (S B) :=
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, Set.mem_union,
        true_and] at hv₁ hv₂
      exact hv₁ (.inl (.inr hv₂))
  have hsplit₂ : Finset.univ \ S C = (Finset.univ \ S (B ∪ C)) ∪ S B := by
    ext v
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, Finset.mem_union,
      Set.mem_union, true_and]
    constructor
    · intro hnot; by_cases hvB : v ∈ B <;> tauto
    · rintro (h | hvB)
      · tauto
      · exact Set.disjoint_left.mp hBC hvB
  have hdisj₂ : Disjoint (Finset.univ \ S (B ∪ C)) (S B) :=
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, Set.mem_union,
        true_and] at hv₁ hv₂
      exact hv₁ (.inl hv₂)
  rw [hsplit₁, hsplit₂, Finset.prod_union hdisj₁, Finset.prod_union hdisj₂]
  ring

end UniformPointCondIndep

/-! ### 2. Simultaneous Potential-Response Carrier and Conditions -/

section PotRespCarriers

universe u

/-- Observation suffix coordinate set `L̄^{k+1} = {Sum.inl i | k ≤ i.1}` in `SeqVar N`. -/
def obsSuffix (N k : ℕ) : Set (SeqVar N) := {v | ∃ i : Fin (N + 1), k ≤ i.1 ∧ v = Sum.inl i}

@[simp, grind =] lemma inl_mem_obsSuffix_iff {N k : ℕ} {i : Fin (N + 1)} :
    Sum.inl i ∈ obsSuffix N k ↔ k ≤ i.1 := by simp [obsSuffix]

@[simp] lemma inr_notMem_obsSuffix {N k : ℕ} {j : Fin N} : Sum.inr j ∉ obsSuffix N k := by
  simp [obsSuffix]

lemma obsPrefix_union_obsSuffix {N k : ℕ} :
    obsPrefix N k ∪ obsSuffix N k = obsPrefix N (N + 1) := by
  ext v; cases v with
  | inl i => simp only [Set.mem_union, inl_mem_obsPrefix_iff, inl_mem_obsSuffix_iff]; omega
  | inr j => simp

lemma disjoint_obsPrefix_obsSuffix (N k : ℕ) : Disjoint (obsPrefix N k) (obsSuffix N k) :=
  Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    cases v with
    | inl i => rw [inl_mem_obsPrefix_iff] at hv₁; rw [inl_mem_obsSuffix_iff] at hv₂; omega
    | inr j => exact inr_notMem_obsSuffix hv₂

/-- Simultaneous potential-variable index type `Bool × SeqVar N` across observational (`false`)
and interventional (`true`) regimes. -/
abbrev PotRespVar (N : ℕ) : Type := Bool × SeqVar N

/-- Coordinate state space on `PotRespVar N` assigning `seqSpace L A q.2` to `q`. -/
abbrev potRespSpace {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (q : PotRespVar N) : Type u := seqSpace L A q.2

/-- Canonical equivalence splitting a simultaneous configuration into observational (`false`) and
interventional (`true`) trajectories. -/
def potRespEquiv {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u) :
    (∀ q : PotRespVar N, potRespSpace L A q) ≃
      (∀ v : SeqVar N, seqSpace L A v) × (∀ v : SeqVar N, seqSpace L A v) where
  toFun ω := (fun v ↦ ω (false, v), fun v ↦ ω (true, v))
  invFun pair q := match q.1 with | false => pair.1 q.2 | true => pair.2 q.2
  left_inv ω := funext fun ⟨b, _⟩ ↦ by cases b <;> rfl
  right_inv _ := rfl

@[simp, grind =] lemma potRespEquiv_apply {N : ℕ} (L : Fin (N + 1) → Type u) (A : Fin N → Type u)
    (ω : ∀ q : PotRespVar N, potRespSpace L A q) :
    potRespEquiv L A ω = (fun v ↦ ω (false, v), fun v ↦ ω (true, v)) := rfl

/-- Embeds a sequential coordinate subset `S : Set (SeqVar N)` into regime `b : Bool`. -/
def inRegime {N : ℕ} (b : Bool) (S : Set (SeqVar N)) : Set (PotRespVar N) := Prod.mk b '' S

lemma inRegime_def {N : ℕ} (b : Bool) (S : Set (SeqVar N)) :
    inRegime b S = Prod.mk b '' S := rfl

@[simp, grind =] lemma inRegime_empty {N : ℕ} (b : Bool) :
    inRegime b (∅ : Set (SeqVar N)) = ∅ := Set.image_empty _

@[simp, grind =] lemma mem_inRegime_iff {N : ℕ} {b : Bool} {S : Set (SeqVar N)}
    {q : PotRespVar N} : q ∈ inRegime b S ↔ q.1 = b ∧ q.2 ∈ S :=
  ⟨fun ⟨_, hv, hq⟩ ↦ by subst hq; exact ⟨rfl, hv⟩, fun ⟨hb, hv⟩ ↦ ⟨q.2, hv, Prod.ext hb.symm rfl⟩⟩

/-- Distributivity of `inRegime b` over set union. -/
lemma inRegime_union {N : ℕ} {b : Bool} {U V : Set (SeqVar N)} :
    inRegime b (U ∪ V) = inRegime b U ∪ inRegime b V := Set.image_union _ U V

/-- Simultaneous potential-response configuration repeating `g.traj l` across both regimes. -/
def potStrategyConfig {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    (g : DynamicStrategy L A) (l : ∀ i : Fin (N + 1), L i) :
    ∀ q : PotRespVar N, potRespSpace L A q := fun q ↦ g.traj l q.2

@[simp, grind =] lemma potStrategyConfig_apply {N : ℕ} {L : Fin (N + 1) → Type u}
    {A : Fin N → Type u} (g : DynamicStrategy L A) (l : ∀ i : Fin (N + 1), L i)
    (q : PotRespVar N) : potStrategyConfig g l q = g.traj l q.2 := rfl

/-- Interventional functional strategy constraint: on `{p > 0}`, every
interventional action `A_{e,j}` equals `g.act j L̄_e`. -/
def HasStrategyConstraint {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    (p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ) (g : DynamicStrategy L A) : Prop :=
  ∀ ω : ∀ q : PotRespVar N, potRespSpace L A q, 0 < p ω →
    ∀ j : Fin N, (show A j from ω (true, Sum.inr j)) = g.act j (fun i ↦ ω (true, Sum.inl i))

@[simp, grind =] lemma hasStrategyConstraint_iff {N : ℕ} {L : Fin (N + 1) → Type u}
    {A : Fin N → Type u} {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ}
    {g : DynamicStrategy L A} :
    HasStrategyConstraint p g ↔ ∀ ω : ∀ q : PotRespVar N, potRespSpace L A q, 0 < p ω →
      ∀ j : Fin N, (show A j from ω (true, Sum.inr j)) =
        g.act j (fun i ↦ ω (true, Sum.inl i)) := Iff.rfl

/-- Simultaneous potential-response consistency: on `{p > 0}`, if all
preceding observational actions `A_{o,j}` (`j.1 < i.1`) follow `g` on `L̄_o`, then
`L_{o,i+1} = L_{e,i+1}`. -/
def HasPRConsistency {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    (p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ) (g : DynamicStrategy L A) : Prop :=
  ∀ ω : ∀ q : PotRespVar N, potRespSpace L A q, 0 < p ω → ∀ i : Fin (N + 1),
    (∀ j : Fin N, j.1 < i.1 →
      (show A j from ω (false, Sum.inr j)) = g.act j (fun r ↦ ω (false, Sum.inl r))) →
      ω (false, Sum.inl i) = ω (true, Sum.inl i)

@[simp, grind =] lemma hasPRConsistency_iff {N : ℕ} {L : Fin (N + 1) → Type u}
    {A : Fin N → Type u} {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ}
    {g : DynamicStrategy L A} :
    HasPRConsistency p g ↔ ∀ ω : ∀ q : PotRespVar N, potRespSpace L A q, 0 < p ω →
      ∀ i : Fin (N + 1), (∀ j : Fin N, j.1 < i.1 →
        (show A j from ω (false, Sum.inr j)) = g.act j (fun r ↦ ω (false, Sum.inl r))) →
        ω (false, Sum.inl i) = ω (true, Sum.inl i) := Iff.rfl

/-- Baseline pre-treatment consistency: `L_{o,1} = L_{e,1}` on `{p > 0}`. -/
theorem HasPRConsistency.baseline_eq {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} {g : DynamicStrategy L A}
    (hcons : HasPRConsistency p g) {ω : ∀ q : PotRespVar N, potRespSpace L A q} (hω : 0 < p ω) :
    ω (false, Sum.inl 0) = ω (true, Sum.inl 0) :=
  hcons ω hω 0 fun _ hj ↦ (Nat.not_lt_zero _ hj).elim

section WithFinitePotSpace
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
  [Fintype (∀ q : PotRespVar N, potRespSpace L A q)]

/-- Regime-indexed sequential distribution pushed forward onto coordinate slice `b : Bool`. -/
noncomputable def potRegimeDist (p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ) (b : Bool) :
    (∀ v : SeqVar N, seqSpace L A v) → ℝ :=
  mapDist (fun ω v ↦ ω (b, v)) p

lemma potRegimeDist_def (p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ) (b : Bool) :
    potRegimeDist p b = mapDist (fun ω v ↦ ω (b, v)) p := rfl

/-- Nonnegativity of `potRegimeDist p b` when `p` is pointwise nonnegative. -/
theorem potRegimeDist_nonneg {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (b : Bool) (z : ∀ v : SeqVar N, seqSpace L A v) :
    0 ≤ potRegimeDist p b z := by
  classical
  rw [potRegimeDist, mapDist_apply]
  exact Finset.sum_nonneg fun ω _ ↦ by split_ifs; exacts [hp ω, le_rfl]

/-- When `p` is a probability distribution, `potRegimeDist p b` is a probability distribution. -/
theorem isProbDist_potRegimeDist [Fintype (∀ v : SeqVar N, seqSpace L A v)]
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (hp : IsProbDist p) (b : Bool) :
    IsProbDist (potRegimeDist p b) :=
  isProbDist_mapDist _ hp

end WithFinitePotSpace

/-- Positivity of `g.actionKernel j x` holds iff `x (Sum.inr j)` equals
`g.act j (fun i ↦ x (Sum.inl i))`. -/
lemma pos_actionKernel_iff {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    (g : DynamicStrategy L A) (j : Fin N)
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    0 < g.actionKernel j x ↔ g.act j (fun i ↦ x (Sum.inl i)) = (x (Sum.inr j) : A j) := by
  classical
  rw [DynamicStrategy.actionKernel_apply]
  split_ifs with h
  · exact iff_of_true zero_lt_one h
  · exact iff_of_false (lt_irrefl 0) h

section WithFiniteCoords
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
  [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]

/-- Observational strategy positivity on `SeqVar N`: whenever `(l_1, ..., l_N)` has positive
marginal under `po`, `(l̄_N, ḡ(l̄_N))` also has positive marginal under `po`. -/
def HasObsStrategyPositivity (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) : Prop :=
  ∀ l : ∀ i : Fin (N + 1), L i,
    0 < cylinderMarginal po (obsPrefix N N) (g.traj l) →
      0 < cylinderMarginal po (histAfterAct N N) (g.traj l)

@[simp, grind =] lemma hasObsStrategyPositivity_iff {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    {g : DynamicStrategy L A} :
    HasObsStrategyPositivity po g ↔ ∀ l : ∀ i : Fin (N + 1), L i,
      0 < cylinderMarginal po (obsPrefix N N) (g.traj l) →
        0 < cylinderMarginal po (histAfterAct N N) (g.traj l) := Iff.rfl


/-- Observational strategy positivity propagates prefix positivity to `histAfterAct`. -/
lemma pos_of_cylinderMarginal_obsPrefix {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hpo : ∀ z, 0 ≤ po z) {m : ℕ} (hm : m ≤ N) {g : DynamicStrategy L A}
    (hpos : HasObsStrategyPositivity po g) {x : ∀ v : SeqVar N, seqSpace L A v}
    (hobs : 0 < cylinderMarginal po (obsPrefix N m) x)
    (hact : ∀ r : Fin N, r.1 < m →
      (show A r from x (Sum.inr r)) = g.act r (fun i ↦ x (Sum.inl i))) :
    0 < cylinderMarginal po (histAfterAct N m) x := by
  classical
  rw [cylinderMarginal_eq_sum] at hobs
  obtain ⟨z, -, hz⟩ : ∃ z ∈ Finset.univ,
      0 < (if ∀ v ∈ obsPrefix N m, z v = x v then po z else 0) := by
    by_contra! hall
    exact hobs.ne' (Finset.sum_eq_zero fun z h ↦
      le_antisymm (hall z h) (by split_ifs; exacts [hpo z, le_rfl]))
  have hz_eq : ∀ v ∈ obsPrefix N m, z v = x v := by
    by_contra hne; rw [ite_eq_right hne] at hz; exact lt_irrefl 0 hz
  rw [ite_eq_left hz_eq] at hz
  let l : ∀ i : Fin (N + 1), L i := fun i ↦ z (Sum.inl i)
  have hl_obs : 0 < cylinderMarginal po (obsPrefix N N) (g.traj l) := by
    have hle : (if ∀ v ∈ obsPrefix N N, z v = g.traj l v then po z else 0) ≤
        cylinderMarginal po (obsPrefix N N) (g.traj l) := by
      rw [cylinderMarginal_eq_sum]
      exact Finset.single_le_sum (f := fun w ↦ if ∀ v ∈ obsPrefix N N, w v = g.traj l v then po w
        else 0) (fun w _ ↦ by split_ifs; exacts [hpo w, le_rfl]) (Finset.mem_univ z)
    rw [ite_eq_left fun v hv ↦ by cases v with | inl _ => rfl | inr _ => simp at hv] at hle
    exact hz.trans_le hle
  have hm_pos : 0 < cylinderMarginal po (histAfterAct N m) (g.traj l) :=
    (hpos l hl_obs).trans_le (cylinderMarginal_mono_subset hpo (histAfterAct_mono hm) _)
  have hag : ∀ v ∈ histAfterAct N m, g.traj l v = x v := fun v hv ↦ by
    cases v with
    | inl i => exact hz_eq _ (inl_mem_obsPrefix_iff.mpr (inl_mem_histAfterAct_iff.mp hv))
    | inr r =>
      have hr : r.1 < m := inr_mem_histAfterAct_iff.mp hv
      exact (g.dependsOn_prefix r fun i hi ↦
        hz_eq _ (inl_mem_obsPrefix_iff.mpr (lt_of_le_of_lt hi hr))).trans (hact r hr).symm
  rwa [dependsOn_cylinderMarginal po (histAfterAct N m) hag] at hm_pos

/-- Under nonnegative `po`, `HasObsStrategyPositivity po g` implies `HasStepActionPositivity`. -/
theorem HasObsStrategyPositivity.hasStepActionPositivity
    {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hpo : ∀ z, 0 ≤ po z)
    {g : DynamicStrategy L A} (hpos : HasObsStrategyPositivity po g) :
    HasStepActionPositivity po g.actionKernel := by
  intro j x hb ha
  have hobs : 0 < cylinderMarginal po (obsPrefix N (j.1 + 1)) x :=
    hb.1.trans_le (cylinderMarginal_mono_subset hpo Set.subset_union_left x)
  refine pos_of_cylinderMarginal_obsPrefix hpo j.2 hpos hobs fun r hr ↦ ?_
  have hker : 0 < g.actionKernel r x := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · exact (isActionKernelSpec_actionKernel g |>.prod_pos_iff j.1 x).mp hb.2 r hlt
    · exact Fin.ext heq ▸ ha
  exact ((pos_actionKernel_iff g r x).mp hker).symm

variable [Fintype (∀ q : PotRespVar N, potRespSpace L A q)]

/-- Cylinder-marginal bridge for `potRegimeDist`. -/
theorem cylinderMarginal_potRegimeDist (p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ)
    (b : Bool) (S : Set (SeqVar N)) (ω : ∀ q : PotRespVar N, potRespSpace L A q) :
    cylinderMarginal (potRegimeDist p b) S (fun v ↦ ω (b, v)) =
      cylinderMarginal p (inRegime b S) ω :=
  cylinderMarginal_mapDist_pi (Prod.mk b) p S ω

/-- Along `g.traj l`, `cylinderMarginal (potRegimeDist p b) S (g.traj l)` equals
`cylinderMarginal p (inRegime b S) (potStrategyConfig g l)`. -/
theorem cylinderMarginal_potRegimeDist_traj (p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ)
    (b : Bool) (S : Set (SeqVar N)) (g : DynamicStrategy L A) (l : ∀ i : Fin (N + 1), L i) :
    cylinderMarginal (potRegimeDist p b) S (g.traj l) =
      cylinderMarginal p (inRegime b S) (potStrategyConfig g l) :=
  cylinderMarginal_potRegimeDist p b S (potStrategyConfig g l)

/-- Under `HasStrategyConstraint p g` for nonnegative `p`, `potRegimeDist p true` implements `g`. -/
theorem HasStrategyConstraint.isDeterministicRegime
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {g : DynamicStrategy L A} (hds : HasStrategyConstraint p g) :
    IsDeterministicRegime (potRegimeDist p true) g := by
  classical
  intro j x hpos
  let ωx : ∀ q : PotRespVar N, potRespSpace L A q := fun q ↦ x q.2
  rw [actStepCondProb_apply, cylinderMarginal_potRegimeDist p true _ ωx,
    cylinderMarginal_potRegimeDist p true _ ωx, DynamicStrategy.actionKernel_apply]
  rw [cylinderMarginal_potRegimeDist p true _ ωx] at hpos
  by_cases hmatch : g.act j (fun i ↦ x (Sum.inl i)) = (show A j from x (Sum.inr j))
  · rw [ite_eq_left hmatch]
    have heq : cylinderMarginal p (inRegime true (histAfterAct N (j.1 + 1))) ωx =
        cylinderMarginal p (inRegime true (histBeforeAct N j.1)) ωx := by
      rw [cylinderMarginal_eq_eventProb, cylinderMarginal_eq_eventProb]
      refine eventProb_congr_pos (fun ω hω ↦ ?_) hp
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hall v hv ↦ hall v
          (Set.image_mono (histBeforeAct_subset_histAfterAct_succ N j.1) hv),
        fun hall ⟨b, w⟩ hv ↦ ?_⟩
      obtain ⟨rfl, hw⟩ := mem_inRegime_iff.mp hv
      rw [← insert_inr_histBeforeAct j] at hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · have hpref : g.act j (fun i ↦ ω (true, Sum.inl i)) = g.act j (fun i ↦ x (Sum.inl i)) :=
          g.dependsOn_prefix j fun i hi ↦
            hall (true, Sum.inl i) (mem_inRegime_iff.mpr ⟨rfl, inl_mem_histBeforeAct_iff.mpr hi⟩)
        exact (hds ω hω j).trans (hpref.trans hmatch)
      · exact hall (true, _) (mem_inRegime_iff.mpr ⟨rfl, hw'⟩)
    rw [heq, div_self hpos.ne']
  · rw [ite_eq_right hmatch]
    have hzero : cylinderMarginal p (inRegime true (histAfterAct N (j.1 + 1))) ωx = 0 := by
      rw [cylinderMarginal_eq_eventProb, eventProb_apply]
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      by_cases hp0 : p ω = 0
      · simp [hp0]
      · refine ite_eq_right fun hall ↦ hmatch ?_
        simp only [Set.mem_ofPred_eq] at hall
        have hpref : g.act j (fun i ↦ x (Sum.inl i)) = g.act j (fun i ↦ ω (true, Sum.inl i)) :=
          g.dependsOn_prefix j fun i hi ↦ (hall (true, Sum.inl i) (mem_inRegime_iff.mpr
            ⟨rfl, inl_mem_histAfterAct_iff.mpr (Nat.lt_succ_of_le hi)⟩)).symm
        have hj_eq : (show A j from ω (true, Sum.inr j)) = x (Sum.inr j) :=
          hall (true, Sum.inr j) (mem_inRegime_iff.mpr
            ⟨rfl, inr_mem_histAfterAct_iff.mpr (Nat.lt_succ_self j.1)⟩)
        exact hpref.trans ((hds ω (lt_of_le_of_ne (hp ω) (Ne.symm hp0)) j).symm.trans hj_eq)
    rw [hzero, zero_div]

/-- Simultaneous potential-response positivity. -/
def HasPRPositivity (p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ)
    (g : DynamicStrategy L A) : Prop :=
  HasObsStrategyPositivity (potRegimeDist p false) g

@[simp, grind =] lemma hasPRPositivity_iff
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} {g : DynamicStrategy L A} :
    HasPRPositivity p g ↔ ∀ l : ∀ i : Fin (N + 1), L i,
      0 < cylinderMarginal (potRegimeDist p false) (obsPrefix N N) (g.traj l) →
        0 < cylinderMarginal (potRegimeDist p false) (histAfterAct N N) (g.traj l) := Iff.rfl

/-- Simultaneous potential-response sequential ignorability: for each
`j : Fin N` and `l`, whenever `0 < p(L̄_{o,j+1} = l̄_{j+1})`, `A_{o,j+1}` is conditionally
independent of `L̄_e^{j+2}` given `(L̄_{o,j+1} = l̄_{j+1}, Ā_{o,j} = ḡ(l̄_j))`. -/
def HasPRSeqIgnorability (p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ)
    (g : DynamicStrategy L A) : Prop :=
  ∀ (j : Fin N) (l : ∀ i : Fin (N + 1), L i),
    0 < cylinderMarginal (potRegimeDist p false) (obsPrefix N (j.1 + 1)) (g.traj l) →
      PointCondIndep p {(false, Sum.inr j)} (inRegime true (obsSuffix N (j.1 + 1)))
        (inRegime false (histBeforeAct N j.1)) (potStrategyConfig g l)

@[simp, grind =] lemma hasPRSeqIgnorability_iff
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} {g : DynamicStrategy L A} :
    HasPRSeqIgnorability p g ↔ ∀ (j : Fin N) (l : ∀ i : Fin (N + 1), L i),
      0 < cylinderMarginal (potRegimeDist p false) (obsPrefix N (j.1 + 1)) (g.traj l) →
        PointCondIndep p {(false, Sum.inr j)} (inRegime true (obsSuffix N (j.1 + 1)))
          (inRegime false (histBeforeAct N j.1)) (potStrategyConfig g l) := Iff.rfl

/-- For nonnegative `p`, `HasPRSeqIgnorability p g` yields unconditional `PointCondIndep`. -/
theorem HasPRSeqIgnorability.pointCondIndep
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    {g : DynamicStrategy L A} (hign : HasPRSeqIgnorability p g)
    (j : Fin N) (l : ∀ i : Fin (N + 1), L i) :
    PointCondIndep p {(false, Sum.inr j)} (inRegime true (obsSuffix N (j.1 + 1)))
      (inRegime false (histBeforeAct N j.1)) (potStrategyConfig g l) := by
  by_cases hpos : 0 < cylinderMarginal (potRegimeDist p false) (obsPrefix N (j.1 + 1)) (g.traj l)
  · exact hign j l hpos
  · refine pointCondIndep_of_cylinderMarginal_eq_zero hp _ _ ?_
    rw [← cylinderMarginal_potRegimeDist_traj]
    have hnn := potRegimeDist_nonneg hp false
    have h0 := le_antisymm (le_of_not_gt hpos) (cylinderMarginal_nonneg hnn _ _)
    exact le_antisymm ((cylinderMarginal_mono_subset hnn Set.subset_union_left _).trans_eq h0)
      (cylinderMarginal_nonneg hnn _ _)

end WithFiniteCoords
end PotRespCarriers

end Papers.arxiv_1010_3425
