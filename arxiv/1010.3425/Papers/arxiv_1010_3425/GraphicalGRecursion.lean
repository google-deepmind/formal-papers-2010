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
public import Papers.arxiv_1010_3425.BackDoorStability

/-!
# Graphical Action Kernels, Hybrid Bridge Distributions, and Manipulated IDs

Formalization of Sections 8.2 and 8.2.1 of `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`),
constructing observable
control action kernels, extended hybrid domain CPT families and interpolating bridge distributions
`p_0, ..., p_N`, and the manipulated influence-diagram CPT bridge to Robins's variant under
standard Lean axioms.

## Main declarations

- **Action-parent specifications and observable control kernels**:
  `HasActionParentSpec`, `HasObsControlParents`,
  `hasObsControlParents_iff_subset_extObsHistBeforeAct`, `idObsActionKernel`,
  `idObsActionKernel_extObsProj`, `idObsActionKernel_eq_of_confounder`,
  `isActionKernelSpec_idObsActionKernel`, `sum_update_idObsActionKernel`,
  `actStepCondProb_extObsMarginalDist_idRegimeDist_eq`.
- **Hybrid domain CPTs, bridge distributions, and manipulated IDs**: `extHybridCPT`,
  `isCondProbTableFamily_extHybridCPT`, `extBridgeDist`,
  `obsBridgeDist`, `extBridgeDist_zero`, `obsBridgeDist_zero`, `extBridgeDist_last`,
  `obsBridgeDist_last`, `manipulatedCPT`, `isRegimeCPTFamily_manipulatedCPT`,
  `idRegimeDist_manipulatedCPT_false_eq`, `idRegimeDist_manipulatedCPT_true_eq`,
  `isMoralSeparated_extManipulatedID_iff_robinsVariantDigraph`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:extstab}`, `\label{cond:contdag}`: `HasActionParentSpec`,
  `HasObsControlParents`, `hasObsControlParents_iff_subset_extObsHistBeforeAct`,
  `idObsActionKernel`, `extHybridCPT`, `extBridgeDist`, `obsBridgeDist`, `manipulatedCPT`,
  `idRegimeDist_manipulatedCPT_false_eq`, `idRegimeDist_manipulatedCPT_true_eq`,
  `isMoralSeparated_extManipulatedID_iff_robinsVariantDigraph`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph Function ProbabilityTheory Relation
open scoped BigOperators

section GraphicalGRecursionAll
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u} {U : Fin (N + 1) → Type u}
  {S : Type*}

/-! ### 1. Action-Parent Specifications, Observable Control Parents, and Induced Action Kernels -/
section ActionParentSpecs
variable {D₀ : Digraph (ExtSeqVar N)} {paO paE : Fin N → Set (ExtSeqVar N)}
  {K : S → ∀ w : ExtSeqVar N,
    (∀ z : D₀.inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
  {o e : S}
/-- Regime-specific action-parent specification on `D₀ : Digraph (ExtSeqVar N)`. -/
def HasActionParentSpec (D₀ : Digraph (ExtSeqVar N)) (paO paE : Fin N → Set (ExtSeqVar N))
    (K : S → ∀ w : ExtSeqVar N,
      (∀ z : D₀.inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ)
    (o e : S) : Prop :=
  (∀ j : Fin N, paO j ⊆ D₀.inNeighborSet (Sum.inl (Sum.inr j))) ∧
  (∀ j : Fin N, paE j ⊆ D₀.inNeighborSet (Sum.inl (Sum.inr j))) ∧
  (∀ (j : Fin N) ⦃pa₁ pa₂ : ∀ z : D₀.inNeighborSet (Sum.inl (Sum.inr j)), extSeqSpace L A U z.1⦄,
    (∀ z, z.1 ∈ paO j → pa₁ z = pa₂ z) →
      K o (Sum.inl (Sum.inr j)) pa₁ = K o (Sum.inl (Sum.inr j)) pa₂) ∧
  ∀ (j : Fin N) ⦃pa₁ pa₂ : ∀ z : D₀.inNeighborSet (Sum.inl (Sum.inr j)), extSeqSpace L A U z.1⦄,
    (∀ z, z.1 ∈ paE j → pa₁ z = pa₂ z) →
      K e (Sum.inl (Sum.inr j)) pa₁ = K e (Sum.inl (Sum.inr j)) pa₂
lemma hasActionParentSpec_def : HasActionParentSpec D₀ paO paE K o e =
    ((∀ j : Fin N, paO j ⊆ D₀.inNeighborSet (Sum.inl (Sum.inr j))) ∧
    (∀ j : Fin N, paE j ⊆ D₀.inNeighborSet (Sum.inl (Sum.inr j))) ∧
    (∀ (j : Fin N) ⦃pa₁ pa₂ : ∀ z : D₀.inNeighborSet (Sum.inl (Sum.inr j)),
      extSeqSpace L A U z.1⦄, (∀ z, z.1 ∈ paO j → pa₁ z = pa₂ z) →
      K o (Sum.inl (Sum.inr j)) pa₁ = K o (Sum.inl (Sum.inr j)) pa₂) ∧
    ∀ (j : Fin N) ⦃pa₁ pa₂ : ∀ z : D₀.inNeighborSet (Sum.inl (Sum.inr j)),
      extSeqSpace L A U z.1⦄, (∀ z, z.1 ∈ paE j → pa₁ z = pa₂ z) →
      K e (Sum.inl (Sum.inr j)) pa₁ = K e (Sum.inl (Sum.inr j)) pa₂) := rfl
@[simp, grind =] lemma hasActionParentSpec_iff : HasActionParentSpec D₀ paO paE K o e ↔
    (∀ j : Fin N, paO j ⊆ D₀.inNeighborSet (Sum.inl (Sum.inr j))) ∧
    (∀ j : Fin N, paE j ⊆ D₀.inNeighborSet (Sum.inl (Sum.inr j))) ∧
    (∀ (j : Fin N) ⦃pa₁ pa₂ : ∀ z : D₀.inNeighborSet (Sum.inl (Sum.inr j)),
      extSeqSpace L A U z.1⦄, (∀ z, z.1 ∈ paO j → pa₁ z = pa₂ z) →
      K o (Sum.inl (Sum.inr j)) pa₁ = K o (Sum.inl (Sum.inr j)) pa₂) ∧
    ∀ (j : Fin N) ⦃pa₁ pa₂ : ∀ z : D₀.inNeighborSet (Sum.inl (Sum.inr j)),
      extSeqSpace L A U z.1⦄, (∀ z, z.1 ∈ paE j → pa₁ z = pa₂ z) →
      K e (Sum.inl (Sum.inr j)) pa₁ = K e (Sum.inl (Sum.inr j)) pa₂ := .rfl
/-- Graphical observable control-parent condition requiring `paE j ⊆ ℒ ∪ 𝒜`. -/
def HasObsControlParents (paE : Fin N → Set (ExtSeqVar N)) : Prop :=
  ∀ j : Fin N, paE j ⊆ Set.range (obsSeqEmbedding N)
lemma hasObsControlParents_def (paE : Fin N → Set (ExtSeqVar N)) :
    HasObsControlParents paE = ∀ j : Fin N, paE j ⊆ Set.range (obsSeqEmbedding N) := rfl
@[simp, grind =] theorem hasObsControlParents_iff :
    HasObsControlParents paE ↔ ∀ j : Fin N, paE j ⊆ Set.range (obsSeqEmbedding N) := .rfl
/-- Under `IsExtStageCompatible D₀` and `paE j ⊆ D₀.inNeighborSet (A_{j+1})`,
`HasObsControlParents paE` holds iff every `paE j` lies inside `extObsHistBeforeAct N j.1`. -/
theorem hasObsControlParents_iff_subset_extObsHistBeforeAct (hcomp : IsExtStageCompatible D₀)
    (hpaE : ∀ j : Fin N, paE j ⊆ D₀.inNeighborSet (Sum.inl (Sum.inr j))) :
    HasObsControlParents paE ↔ ∀ j : Fin N, paE j ⊆ extObsHistBeforeAct N j.1 := by
  refine ⟨fun hobs j w hw ↦ ?_, fun hbef j _ hw ↦ let ⟨v, _, hv⟩ := hbef j hw; hv ▸ ⟨v, rfl⟩⟩
  obtain ⟨v, hv⟩ := hobs j hw; rw [obsSeqEmbedding_apply] at hv; subst hv
  have hadj : D₀.Adj (Sum.inl v) (Sum.inl (Sum.inr j)) := mem_inNeighborSet_iff.mp (hpaE j hw)
  have hle := hcomp.2 hadj
  have hne : (Sum.inl v : ExtSeqVar N) ≠ Sum.inl (Sum.inr j) := hcomp.1.isLoopless.ne_of_adj hadj
  rcases v with i | j'
  · simp only [extStageRank_inl_inl, extStageRank_inl_inr] at hle
    exact inl_mem_extObsHistBeforeAct_iff.mpr (inl_mem_histBeforeAct_iff.mpr (by omega))
  · simp only [extStageRank_inl_inr] at hle
    have hjj' : j'.1 ≠ j.1 := fun h ↦ hne (congrArg (Sum.inl ∘ Sum.inr) (Fin.ext h))
    exact inl_mem_extObsHistBeforeAct_iff.mpr (inr_mem_histBeforeAct_iff.mpr (by omega))
/-- Observable interventional action kernel on `SeqVar N` induced by `K e (Sum.inl (Sum.inr j))`.
-/
noncomputable def idObsActionKernel [∀ i, Nonempty (U i)] (D₀ : Digraph (ExtSeqVar N))
    (K : S → ∀ w : ExtSeqVar N,
      (∀ z : D₀.inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ)
    (e : S) (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v) : ℝ :=
  K e (Sum.inl (Sum.inr j))
    (fun z ↦ (extSeqPiEquiv L A U).symm (x, fun i ↦ (inferInstance : Nonempty (U i)).some) z.1)
    (x (Sum.inr j))
lemma idObsActionKernel_def [∀ i, Nonempty (U i)] (D₀ : Digraph (ExtSeqVar N))
    (K : S → ∀ w : ExtSeqVar N,
      (∀ z : D₀.inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ)
    (e : S) (j : Fin N) : idObsActionKernel D₀ K e j = fun x ↦ K e (Sum.inl (Sum.inr j))
      (fun z ↦ (extSeqPiEquiv L A U).symm (x, fun i ↦ (inferInstance : Nonempty (U i)).some) z.1)
      (x (Sum.inr j)) := rfl
@[simp, grind =] lemma idObsActionKernel_apply [∀ i, Nonempty (U i)] (D₀ : Digraph (ExtSeqVar N))
    (K : S → ∀ w : ExtSeqVar N,
      (∀ z : D₀.inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ)
    (e : S) (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v) :
    idObsActionKernel D₀ K e j x = K e (Sum.inl (Sum.inr j))
      (fun z ↦ (extSeqPiEquiv L A U).symm (x, fun i ↦ (inferInstance : Nonempty (U i)).some) z.1)
      (x (Sum.inr j)) := rfl
/-- Under `HasActionParentSpec` and `HasObsControlParents`, `idObsActionKernel` evaluated on
`extObsProj z` equals `K e (Sum.inl (Sum.inr j)) (fun w ↦ z w.1) (z (Sum.inl (Sum.inr j)))`. -/
theorem idObsActionKernel_extObsProj [∀ i, Nonempty (U i)]
    (hspec : HasActionParentSpec D₀ paO paE K o e) (hobs : HasObsControlParents paE)
    (j : Fin N) (z : ∀ w : ExtSeqVar N, extSeqSpace L A U w) :
    idObsActionKernel D₀ K e j (extObsProj z) =
      K e (Sum.inl (Sum.inr j)) (fun w ↦ z w.1) (z (Sum.inl (Sum.inr j))) := by
  rw [idObsActionKernel_apply]
  refine congrFun (hspec.2.2.2 j fun w hw ↦ ?_) (z (Sum.inl (Sum.inr j)))
  obtain ⟨v, hv⟩ := hobs j hw; rcases w with ⟨_, _⟩; rw [obsSeqEmbedding_apply] at hv; subst hv; rfl
/-- Unobserved-confounder invariance of `idObsActionKernel`. -/
theorem idObsActionKernel_eq_of_confounder [∀ i, Nonempty (U i)]
    (hspec : HasActionParentSpec D₀ paO paE K o e) (hobs : HasObsControlParents paE)
    (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v) (u : ∀ i : Fin (N + 1), U i) :
    idObsActionKernel D₀ K e j x =
      K e (Sum.inl (Sum.inr j)) (fun z ↦ (extSeqPiEquiv L A U).symm (x, u) z.1) (x (Sum.inr j)) :=
  idObsActionKernel_extObsProj hspec hobs j ((extSeqPiEquiv L A U).symm (x, u))
/-- Under `IsExtStageCompatible`, `IsCondProbTableFamily D₀ (K e)`, `HasActionParentSpec`, and
`HasObsControlParents`, `idObsActionKernel D₀ K e` satisfies `IsActionKernelSpec`. -/
theorem isActionKernelSpec_idObsActionKernel [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
    [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (hcomp : IsExtStageCompatible D₀)
    (hKe : IsCondProbTableFamily D₀ (K e)) (hspec : HasActionParentSpec D₀ paO paE K o e)
    (hobs : HasObsControlParents paE) : IsActionKernelSpec (idObsActionKernel D₀ K e) := by
  have hbef := (hasObsControlParents_iff_subset_extObsHistBeforeAct hcomp hspec.2.1).mp hobs
  refine ⟨fun j x ↦ hKe.nonneg (Sum.inl (Sum.inr j)) _ (x (Sum.inr j)), fun j x₁ x₂ hxy ↦ ?_⟩
  rw [idObsActionKernel_apply, idObsActionKernel_apply]
  have ha : x₁ (Sum.inr j) = x₂ (Sum.inr j) :=
    hxy (Sum.inr j) (inr_mem_histAfterAct_iff.mpr (Nat.lt_succ_self j.1))
  have hpa := hspec.2.2.2 j
    (pa₁ := fun z ↦
      (extSeqPiEquiv L A U).symm (x₁, fun i ↦ (inferInstance : Nonempty (U i)).some) z.1)
    (pa₂ := fun z ↦
      (extSeqPiEquiv L A U).symm (x₂, fun i ↦ (inferInstance : Nonempty (U i)).some) z.1)
    fun z hz ↦ by
      obtain ⟨v, hv, hzv⟩ := extObsHistBeforeAct_subset_extObsHistAfterAct_succ N j.1 (hbef j hz)
      rcases z with ⟨_, _⟩; subst hzv; exact hxy v hv
  exact congrArg₂ (fun f a ↦ f a) hpa ha
/-- Row-wise normalization of `idObsActionKernel`: summing over `a : A j` at `Sum.inr j` gives `1`.
-/
theorem sum_update_idObsActionKernel [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
    [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (hD₀ : D₀.IsAcyclic)
    (hKe : IsCondProbTableFamily D₀ (K e)) (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v) :
    (∑ a : A j, idObsActionKernel D₀ K e j (Function.update x (Sum.inr j) a)) = 1 := by
  classical
  let u₀ : ∀ i : Fin (N + 1), U i := fun i ↦ (inferInstance : Nonempty (U i)).some
  let pa₀ : ∀ z : D₀.inNeighborSet (Sum.inl (Sum.inr j)), extSeqSpace L A U z.1 :=
    fun z ↦ (extSeqPiEquiv L A U).symm (x, u₀) z.1
  have hterm : ∀ a : A j,
      idObsActionKernel D₀ K e j (Function.update x (Sum.inr j) (a : seqSpace L A (Sum.inr j))) =
        K e (Sum.inl (Sum.inr j)) pa₀ a := fun a ↦ by
    let va : seqSpace L A (Sum.inr j) := a; rw [idObsActionKernel_apply]
    have hpa : (fun z : D₀.inNeighborSet (Sum.inl (Sum.inr j)) ↦
        (extSeqPiEquiv L A U).symm (Function.update x (Sum.inr j) va, u₀) z.1) = pa₀ := by
      funext ⟨w, hw⟩; have hne : w ≠ Sum.inl (Sum.inr j) := hD₀.isLoopless.ne_of_adj
        (mem_inNeighborSet_iff.mp hw)
      cases w with
      | inl v => exact Function.update_of_ne (fun h ↦ hne (congrArg Sum.inl h)) va x
      | inr _ => rfl
    change K e (Sum.inl (Sum.inr j)) _ (Function.update x (Sum.inr j) va (Sum.inr j)) = _
    rw [hpa, Function.update_self (Sum.inr j) va x]
  simp_rw [hterm]; exact hKe.sum_eq_one (Sum.inl (Sum.inr j)) pa₀
end ActionParentSpecs

/-- Patches a coordinate configuration `z` on a subset `C : Set V`. -/
noncomputable def patchSetConfig {V : Type*} {α : V → Type*} {C : Set V}
    (c : ∀ w : C, α w.1) (z : ∀ v, α v) (v : V) : α v := by
  classical exact if hv : v ∈ C then c ⟨v, hv⟩ else z v
/-- Decomposes `cylinderMarginal f T z` by summing over disjoint extension coordinates `C`. -/
lemma cylinderMarginal_eq_sum_union_of_disjoint {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] (f : (∀ v, α v) → ℝ) {T C : Set V} (hTC : Disjoint T C)
    [Fintype (∀ w : C, α w.1)] (z : ∀ v, α v) :
    cylinderMarginal f T z =
      ∑ c : (∀ w : C, α w.1), cylinderMarginal f (T ∪ C) (patchSetConfig c z) := by
  classical
  simp_rw [cylinderMarginal_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_eq_single (fun w : C ↦ y w.1)]
  · refine ite_congr (propext ⟨fun hy v hv ↦ ?_, fun hy v hvT ↦ ?_⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
    · rcases hv with hvT | hvC
      · rw [show patchSetConfig (fun w : C ↦ y w.1) z v = z v from
          dite_eq_right (Set.disjoint_left.mp hTC hvT)]; exact hy v hvT
      · exact (show patchSetConfig (fun w : C ↦ y w.1) z v = y v from dite_eq_left hvC).symm
    · exact (hy v (.inl hvT)).trans (dite_eq_right (Set.disjoint_left.mp hTC hvT))
  · intro c _ hne; refine ite_eq_right fun hall ↦ hne (funext fun ⟨w, hw⟩ ↦ ?_)
    exact (show patchSetConfig c z w = c ⟨w, hw⟩ from dite_eq_left hw).symm.trans
      (hall w (.inr hw)).symm
  · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
/-- Witness extension of a positive marginal onto disjoint extra coordinates `C`. -/
lemma exists_patchSetConfig_pos [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
    [∀ i, Fintype (U i)] {D₀ : Digraph (ExtSeqVar N)}
    {K' : ∀ w : ExtSeqVar N,
      (∀ z : D₀.inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
    (hK' : IsCondProbTableFamily D₀ K') {T C : Set (ExtSeqVar N)} (hTC : Disjoint T C)
    {z : ∀ w : ExtSeqVar N, extSeqSpace L A U w}
    (hpos : 0 < cylinderMarginal (bayesianJointDist D₀ K') T z) :
    ∃ c₀ : (∀ w : C, extSeqSpace L A U w.1),
      0 < cylinderMarginal (bayesianJointDist D₀ K') (T ∪ C) (patchSetConfig c₀ z) := by
  classical
  rw [cylinderMarginal_eq_sum_union_of_disjoint _ hTC z] at hpos
  by_contra! hall
  exact hpos.ne' (Finset.sum_eq_zero fun c _ ↦
    le_antisymm (hall c) (cylinderMarginal_nonneg (bayesianJointDist_nonneg hK') _ _))
/-- `extStageRank ≤ B` is ancestral in any stage-compatible digraph `D₀`. -/
lemma isAncestral_extStageRank_le {D₀ : Digraph (ExtSeqVar N)}
    (hcomp : IsExtStageCompatible D₀) (B : ℕ) : D₀.IsAncestral {w | extStageRank w ≤ B} :=
  isAncestral_iff.mpr fun _ _ huv hv ↦ (hcomp.2 huv).trans hv
/-- Union characterization of `extObsHistBeforeAct N m ∪ confounderPrefix N (m + 1)`. -/
lemma extObsHistBeforeAct_union_confounderPrefix (m : ℕ) :
    extObsHistBeforeAct N m ∪ confounderPrefix N (m + 1) = {w | extStageRank w ≤ 2 * m} := by
  ext w; rcases w with (i | j) | k <;> simp
private lemma extObsHistAfterAct_succ_union_confounderPrefix (j : Fin N) :
    extObsHistAfterAct N (j.1 + 1) ∪ confounderPrefix N (j.1 + 1) =
      insert (Sum.inl (Sum.inr j)) {w | extStageRank w ≤ 2 * j.1} := by
  ext w; rcases w with (i | j') | k
  · simp
  · suffices j'.1 < j.1 + 1 ↔ j'.1 = j.1 ∨ 2 * j'.1 + 1 ≤ 2 * j.1 by
      simpa [Fin.ext_iff] using this
    omega
  · simp
/-- Stage-`j` action-factor peeling identity on `extObsHistAfterAct N (j.1 + 1)`. -/
lemma cylinderMarginal_bayesianJointDist_insert_act
    [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]
    {D₀ : Digraph (ExtSeqVar N)} (hcomp : IsExtStageCompatible D₀)
    {K' : ∀ w : ExtSeqVar N,
      (∀ z : D₀.inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
    (hK' : IsCondProbTableFamily D₀ K') (j : Fin N) (z : ∀ w : ExtSeqVar N, extSeqSpace L A U w) :
    cylinderMarginal (bayesianJointDist D₀ K')
        (extObsHistAfterAct N (j.1 + 1) ∪ confounderPrefix N (j.1 + 1)) z =
      K' (Sum.inl (Sum.inr j)) (fun w ↦ z w.1) (z (Sum.inl (Sum.inr j))) *
        cylinderMarginal (bayesianJointDist D₀ K')
          (extObsHistBeforeAct N j.1 ∪ confounderPrefix N (j.1 + 1)) z := by
  classical
  let W₀ : Set (ExtSeqVar N) := {w | extStageRank w ≤ 2 * j.1}
  let W₁ : Set (ExtSeqVar N) := {w | extStageRank w ≤ 2 * j.1 + 1}
  have hW₁_eq : extObsHistAfterAct N (j.1 + 1) ∪ confounderPrefix N (j.1 + 1) = W₁ := by
    ext w; rcases w with (i | j') | k
    · simp [W₁]; omega
    · simp [W₁]
    · simp [W₁]; omega
  have hnot : (Sum.inl (Sum.inr j) : ExtSeqVar N) ∉ W₀.toFinset := by simp [W₀]
  have hfin : W₁.toFinset = insert (Sum.inl (Sum.inr j)) W₀.toFinset := by
    ext w; simp only [Set.mem_toFinset, Finset.mem_insert]
    rw [← hW₁_eq, extObsHistAfterAct_succ_union_confounderPrefix]; rfl
  rw [hW₁_eq, extObsHistBeforeAct_union_confounderPrefix]
  change cylinderMarginal (bayesianJointDist D₀ K') W₁ z =
    K' (Sum.inl (Sum.inr j)) (fun w ↦ z w.1) (z (Sum.inl (Sum.inr j))) *
      cylinderMarginal (bayesianJointDist D₀ K') W₀ z
  rw [← Set.coe_toFinset W₁, ← Set.coe_toFinset W₀,
    cylinderMarginal_bayesianJointDist_finset_of_isAncestral hcomp.1 hK'
      ((Set.coe_toFinset W₁).symm ▸ isAncestral_extStageRank_le hcomp (2 * j.1 + 1)) z,
    cylinderMarginal_bayesianJointDist_finset_of_isAncestral hcomp.1 hK'
      ((Set.coe_toFinset W₀).symm ▸ isAncestral_extStageRank_le hcomp (2 * j.1)) z,
    hfin, Finset.prod_insert hnot]
/-- Observable projection action-factor peeling identity for `mapDist extObsProj`. -/
lemma cylinderMarginal_mapDist_extObsProj_histAfterAct_succ
    [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]
    {D₀ : Digraph (ExtSeqVar N)} (hcomp : IsExtStageCompatible D₀)
    {paO paE : Fin N → Set (ExtSeqVar N)} {K : S → ∀ w : ExtSeqVar N,
      (∀ z : D₀.inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
    {o e : S} (hspec : HasActionParentSpec D₀ paO paE K o e) (hobs : HasObsControlParents paE)
    {K' : ∀ w : ExtSeqVar N,
      (∀ z : D₀.inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
    (hK' : IsCondProbTableFamily D₀ K') (j : Fin N)
    (hjK : K' (Sum.inl (Sum.inr j)) = K e (Sum.inl (Sum.inr j)))
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    cylinderMarginal (mapDist extObsProj (bayesianJointDist D₀ K')) (histAfterAct N (j.1 + 1)) x =
      idObsActionKernel D₀ K e j x *
        cylinderMarginal (mapDist extObsProj (bayesianJointDist D₀ K')) (histBeforeAct N j.1) x :=
  by
  classical
  let z : ∀ w : ExtSeqVar N, extSeqSpace L A U w :=
    (extSeqPiEquiv L A U).symm (x, fun i ↦ (inferInstance : Nonempty (U i)).some)
  have hproj : extObsProj z = x := rfl
  have hdisj₁ : Disjoint (extObsHistAfterAct N (j.1 + 1)) (confounderPrefix N (j.1 + 1)) := by
    rw [Set.disjoint_left]; intro w hw hc; rcases w with _ | k
    exacts [inl_notMem_confounderPrefix hc, inr_notMem_extObsHistAfterAct hw]
  have hdisj₀ : Disjoint (extObsHistBeforeAct N j.1) (confounderPrefix N (j.1 + 1)) := by
    rw [Set.disjoint_left]; intro w hw hc; rcases w with _ | k
    exacts [inl_notMem_confounderPrefix hc, inr_notMem_extObsHistBeforeAct hw]
  have hmap : mapDist extObsProj (bayesianJointDist D₀ K') =
      extObsMarginalDist (fun (_ : Unit) ↦ bayesianJointDist D₀ K') () := rfl
  conv_lhs => rw [hmap, ← hproj, cylinderMarginal_extObsMarginalDist]
  conv_rhs => rw [hmap, ← hproj, cylinderMarginal_extObsMarginalDist]
  rw [← extObsHistAfterAct_def, ← extObsHistBeforeAct_def,
    cylinderMarginal_eq_sum_union_of_disjoint _ hdisj₁ z,
    cylinderMarginal_eq_sum_union_of_disjoint _ hdisj₀ z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [cylinderMarginal_bayesianJointDist_insert_act hcomp hK' j (patchSetConfig c z), hjK]
  have hzc_proj : extObsProj (patchSetConfig c z) = x := funext fun _ ↦
    dite_eq_right inl_notMem_confounderPrefix
  rw [← idObsActionKernel_extObsProj hspec hobs j (patchSetConfig c z), hzc_proj, hproj]
/-- `actStepCondProb (extObsMarginalDist (idRegimeDist D K) e) j x` equals `idObsActionKernel`
whenever `0 < cylinderMarginal (extObsMarginalDist (idRegimeDist D K) e) (histBeforeAct N j.1) x`.
-/
theorem actStepCondProb_extObsMarginalDist_idRegimeDist_eq
    [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)]
    {D : Digraph (Option (ExtSeqVar N))} (hcomp : IsExtStageCompatible (domainDigraph D))
    {paO paE : Fin N → Set (ExtSeqVar N)} {K : S → ∀ w : ExtSeqVar N,
      (∀ z : (domainDigraph D).inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
    {o e : S} (hK : IsRegimeCPTFamily D K)
    (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e) (hobs : HasObsControlParents paE)
    (j : Fin N) {x : ∀ v : SeqVar N, seqSpace L A v}
    (hx : 0 < cylinderMarginal (extObsMarginalDist (idRegimeDist D K) e) (histBeforeAct N j.1) x) :
    actStepCondProb (extObsMarginalDist (idRegimeDist D K) e) j x =
      idObsActionKernel (domainDigraph D) K e j x := by
  rw [actStepCondProb_apply, extObsMarginalDist_def, idRegimeDist_def,
    cylinderMarginal_mapDist_extObsProj_histAfterAct_succ hcomp hspec hobs (hK.1 e) j rfl x]
  exact mul_div_cancel_right₀ _ (by simpa [extObsMarginalDist_def, idRegimeDist_def] using hx.ne')

/-! ### 2. Hybrid Domain CPTs, Interpolating Bridge Distributions, and Manipulated IDs -/
section HybridBridgeIDs
variable {D : Digraph (Option (ExtSeqVar N))} {paO paE : Fin N → Set (ExtSeqVar N)}
  {K : S → ∀ w : ExtSeqVar N,
    (∀ z : (domainDigraph D).inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
  {o e : S}
/-- Stage-`m` (`m : Fin (N + 1)`) hybrid domain CPT family on `domainDigraph D`. -/
def extHybridCPT (D : Digraph (Option (ExtSeqVar N))) (K : S → ∀ w : ExtSeqVar N,
    (∀ z : (domainDigraph D).inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ)
    (o e : S) (m : Fin (N + 1)) : ∀ w : ExtSeqVar N,
    (∀ z : (domainDigraph D).inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ
  | Sum.inl (Sum.inl i) => K o (Sum.inl (Sum.inl i))
  | Sum.inl (Sum.inr j) =>
      if j.1 < m.1 then K o (Sum.inl (Sum.inr j)) else K e (Sum.inl (Sum.inr j))
  | Sum.inr i => K o (Sum.inr i)
lemma extHybridCPT_def (m : Fin (N + 1)) : extHybridCPT D K o e m = fun
    | Sum.inl (Sum.inl i) => K o (Sum.inl (Sum.inl i))
    | Sum.inl (Sum.inr j) =>
        if j.1 < m.1 then K o (Sum.inl (Sum.inr j)) else K e (Sum.inl (Sum.inr j))
    | Sum.inr i => K o (Sum.inr i) := rfl
@[simp, grind =] lemma extHybridCPT_inl_inl (m : Fin (N + 1)) (i : Fin (N + 1)) :
    extHybridCPT D K o e m (Sum.inl (Sum.inl i)) = K o (Sum.inl (Sum.inl i)) := rfl
@[simp, grind =] lemma extHybridCPT_inl_inr (m : Fin (N + 1)) (j : Fin N) :
    extHybridCPT D K o e m (Sum.inl (Sum.inr j)) =
      if j.1 < m.1 then K o (Sum.inl (Sum.inr j)) else K e (Sum.inl (Sum.inr j)) := rfl
@[simp, grind =] lemma extHybridCPT_inr (m : Fin (N + 1)) (i : Fin (N + 1)) :
    extHybridCPT D K o e m (Sum.inr i) = K o (Sum.inr i) := rfl
/-- `extHybridCPT D K o e m` is a valid CPT family on `domainDigraph D`. -/
theorem isCondProbTableFamily_extHybridCPT [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
    [∀ i, Fintype (U i)] (hKo : IsCondProbTableFamily (domainDigraph D) (K o))
    (hKe : IsCondProbTableFamily (domainDigraph D) (K e)) (m : Fin (N + 1)) :
    IsCondProbTableFamily (domainDigraph D) (extHybridCPT D K o e m) := by
  intro w pa; rcases w with (i | j) | k
  exacts [hKo _ pa, by dsimp only [extHybridCPT]; split_ifs <;> [exact hKo _ pa; exact hKe _ pa],
    hKo _ pa]
/-- Extended domain bridge distribution `p_m` (`m : Fin (N + 1)`). -/
def extBridgeDist (D : Digraph (Option (ExtSeqVar N))) (K : S → ∀ w : ExtSeqVar N,
    (∀ z : (domainDigraph D).inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ)
    (o e : S) (m : Fin (N + 1)) : (∀ w : ExtSeqVar N, extSeqSpace L A U w) → ℝ :=
  bayesianJointDist (domainDigraph D) (extHybridCPT D K o e m)
lemma extBridgeDist_def (m : Fin (N + 1)) :
    extBridgeDist D K o e m = bayesianJointDist (domainDigraph D) (extHybridCPT D K o e m) := rfl
@[simp, grind =] lemma extBridgeDist_apply (m : Fin (N + 1))
    (z : ∀ w : ExtSeqVar N, extSeqSpace L A U w) :
    extBridgeDist D K o e m z =
      ∏ w : ExtSeqVar N, extHybridCPT D K o e m w (fun u ↦ z u.1) (z w) := rfl
/-- Observable marginal bridge distribution `obsBridgeDist D K o e m` on `SeqVar N`. -/
noncomputable def obsBridgeDist [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]
    (D : Digraph (Option (ExtSeqVar N))) (K : S → ∀ w : ExtSeqVar N,
      (∀ z : (domainDigraph D).inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ)
    (o e : S) (m : Fin (N + 1)) : (∀ v : SeqVar N, seqSpace L A v) → ℝ :=
  extObsMarginalDist (extBridgeDist D K o e) m
lemma obsBridgeDist_def [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]
    (m : Fin (N + 1)) :
    obsBridgeDist D K o e m = extObsMarginalDist (extBridgeDist D K o e) m := rfl
/-- On an acyclic influence diagram `D`, each `extBridgeDist D K o e m` is a probability
distribution. -/
theorem isProbDist_extBridgeDist [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]
    [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)] [∀ i, Nonempty (U i)] (hD : D.IsAcyclic)
    (hK : IsRegimeCPTFamily D K) (m : Fin (N + 1)) :
    IsProbDist (extBridgeDist D K o e m) :=
  isProbDist_bayesianJointDist (isAcyclic_domainDigraph hD)
    (isCondProbTableFamily_extHybridCPT (hK.1 o) (hK.1 e) m)
/-- Under `HasSigmaOnlyIntoActions D (extActSet N)` and `IsRegimeCPTFamily D K`,
`extBridgeDist D K o e 0 = idRegimeDist D K e`. -/
theorem extBridgeDist_zero [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]
    (hsig : HasSigmaOnlyIntoActions D (extActSet N)) (hK : IsRegimeCPTFamily D K) :
    extBridgeDist D K o e 0 = idRegimeDist D K e := by
  have hCPT : extHybridCPT D K o e 0 = K e := by
    funext w; rcases w with (i | j) | k
    · exact hK.2 _ (fun h ↦ by
        obtain ⟨_, hj⟩ := hsig.mem_of_adj_none_some h; cases Sum.inl.inj hj) o e
    · dsimp only [extHybridCPT]; rw [Fin.val_zero, ite_eq_right (Nat.not_lt_zero j.1)]
    · exact hK.2 _ (fun h ↦ by obtain ⟨_, hj⟩ := hsig.mem_of_adj_none_some h; cases hj) o e
  rw [extBridgeDist_def, idRegimeDist_def, hCPT]
/-- Observable marginal form of `extBridgeDist_zero`. -/
theorem obsBridgeDist_zero [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]
    (hsig : HasSigmaOnlyIntoActions D (extActSet N)) (hK : IsRegimeCPTFamily D K) :
    obsBridgeDist D K o e 0 = extObsMarginalDist (idRegimeDist D K) e := by
  rw [obsBridgeDist_def, extObsMarginalDist_def, extObsMarginalDist_def, extBridgeDist_zero hsig hK]
/-- At `Fin.last N`, `extBridgeDist D K o e (Fin.last N)` equals `idRegimeDist D K o`. -/
@[simp, grind =] theorem extBridgeDist_last :
    extBridgeDist D K o e (Fin.last N) = idRegimeDist D K o := by
  have hCPT : extHybridCPT D K o e (Fin.last N) = K o := by
    funext w; rcases w with (i | j) | k
    exacts [rfl, by dsimp only [extHybridCPT]; rw [Fin.val_last, ite_eq_left j.2], rfl]
  rw [extBridgeDist_def, idRegimeDist_def, hCPT]
/-- Observable marginal form of `extBridgeDist_last`. -/
@[simp, grind =] theorem obsBridgeDist_last
    [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)] :
    obsBridgeDist D K o e (Fin.last N) = extObsMarginalDist (idRegimeDist D K) o := by
  rw [obsBridgeDist_def, extObsMarginalDist_def, extObsMarginalDist_def, extBridgeDist_last]
/-- Padding helper lifting parent tuples from the stage-`(k.1 + 1)` manipulated ID back to
`domainDigraph D`. -/
noncomputable def extendManipulatedParents [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)]
    [∀ i, Nonempty (U i)] (D : Digraph (Option (ExtSeqVar N))) (paO paE : Fin N → Set (ExtSeqVar N))
    (k : Fin N) (w : ExtSeqVar N)
    (pa : ∀ z : (domainDigraph (manipulatedID (domainDigraph D)
      (fun j ↦ Sum.inl (Sum.inr j)) paO paE (k.1 + 1))).inNeighborSet w, extSeqSpace L A U z.1)
    (z : (domainDigraph D).inNeighborSet w) : extSeqSpace L A U z.1 := by
  classical
  exact if hz : z.1 ∈ (domainDigraph (manipulatedID (domainDigraph D)
      (fun j ↦ Sum.inl (Sum.inr j)) paO paE (k.1 + 1))).inNeighborSet w
    then pa ⟨z.1, hz⟩ else (inferInstance : Nonempty (extSeqSpace L A U z.1)).some
/-- Binary regime CPT family on the stage-`(k.1 + 1)` manipulated ID interpolating between
`extBridgeDist D K o e k.castSucc` (`false`) and `extBridgeDist D K o e k.succ` (`true`). -/
noncomputable def manipulatedCPT [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)] [∀ i, Nonempty (U i)]
    (D : Digraph (Option (ExtSeqVar N))) (paO paE : Fin N → Set (ExtSeqVar N))
    (K : S → ∀ w : ExtSeqVar N,
      (∀ z : (domainDigraph D).inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ)
    (o e : S) (k : Fin N) (s : Bool) : ∀ w : ExtSeqVar N,
    (∀ z : (domainDigraph (manipulatedID (domainDigraph D)
      (fun j ↦ Sum.inl (Sum.inr j)) paO paE (k.1 + 1))).inNeighborSet w, extSeqSpace L A U z.1) →
    extSeqSpace L A U w → ℝ
  | Sum.inl (Sum.inl i), pa =>
      K o (Sum.inl (Sum.inl i)) (extendManipulatedParents D paO paE k (Sum.inl (Sum.inl i)) pa)
  | Sum.inl (Sum.inr j), pa =>
      let pa' := extendManipulatedParents D paO paE k (Sum.inl (Sum.inr j)) pa
      if j.1 < k.1 then K o (Sum.inl (Sum.inr j)) pa'
      else if j = k then K (if s then o else e) (Sum.inl (Sum.inr j)) pa'
      else K e (Sum.inl (Sum.inr j)) pa'
  | Sum.inr i, pa => K o (Sum.inr i) (extendManipulatedParents D paO paE k (Sum.inr i) pa)
/-- `manipulatedCPT` is a valid `IsRegimeCPTFamily` on the stage-`(k.1 + 1)` manipulated ID. -/
theorem isRegimeCPTFamily_manipulatedCPT [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
    [∀ i, Fintype (U i)] [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)] [∀ i, Nonempty (U i)]
    (paO paE : Fin N → Set (ExtSeqVar N)) (hKo : IsCondProbTableFamily (domainDigraph D) (K o))
    (hKe : IsCondProbTableFamily (domainDigraph D) (K e)) (k : Fin N) :
    IsRegimeCPTFamily
      (manipulatedID (domainDigraph D) (fun j ↦ Sum.inl (Sum.inr j)) paO paE (k.1 + 1))
      (manipulatedCPT D paO paE K o e k) := by
  refine ⟨fun s w pa ↦ ?_, fun w hn _ _ ↦ ?_⟩
  · rcases w with (i | j) | i'
    · exact hKo _ _
    · dsimp only [manipulatedCPT]
      split_ifs <;> [exact hKo _ _; exact hKo _ _; exact hKe _ _; exact hKe _ _]
    · exact hKo _ _
  · rcases w with (i | j) | i'
    · rfl
    · by_cases hjk : j = k
      · subst hjk; exact (hn ⟨j, rfl, rfl⟩).elim
      · funext pa a; dsimp only [manipulatedCPT]; simp [hjk]
    · rfl
private lemma idRegimeDist_manipulatedCPT_eq_aux [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)]
    [∀ i, Nonempty (U i)] (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e)
    (k : Fin N) (s : Bool) :
    idRegimeDist (manipulatedID (domainDigraph D) (fun j ↦ Sum.inl (Sum.inr j)) paO paE (k.1 + 1))
        (manipulatedCPT D paO paE K o e k) s =
      extBridgeDist D K o e (if s then k.succ else k.castSucc) := by
  classical
  let act : Fin N → ExtSeqVar N := fun j ↦ Sum.inl (Sum.inr j)
  let Mk := manipulatedID (domainDigraph D) act paO paE (k.1 + 1)
  funext x; rw [idRegimeDist_apply, extBridgeDist_apply]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hnonAct : w ∉ Set.range act → ∀ z : (domainDigraph D).inNeighborSet w,
      z.1 ∈ (domainDigraph Mk).inNeighborSet w := fun hna ⟨u, hu⟩ ↦
    mem_inNeighborSet_iff.mpr (.inl ⟨hna, mem_inNeighborSet_iff.mp hu⟩)
  rcases w with (i | j) | i'
  · have hna : (Sum.inl (Sum.inl i) : ExtSeqVar N) ∉ Set.range act := by
      rintro ⟨_, hj⟩; cases Sum.inl.inj hj
    dsimp only [manipulatedCPT, extendManipulatedParents, extHybridCPT]
    exact congrFun (congrArg (K o _) (funext fun z ↦ dite_eq_left (hnonAct hna z))) _
  · dsimp only [manipulatedCPT, extendManipulatedParents, extHybridCPT]
    rcases lt_trichotomy j.1 k.1 with hlt | heq_val | hgt
    · have hlt_m : j.1 < (if s then k.succ else k.castSucc).1 := by cases s <;> simp <;> omega
      rw [ite_eq_left hlt, ite_eq_left hlt_m]
      exact congrFun (hspec.2.2.1 j fun z hz ↦ dite_eq_left
        (mem_inNeighborSet_iff.mpr (Or.inr ⟨j, rfl, Or.inl ⟨Nat.succ_lt_succ hlt, hz⟩⟩))) _
    · have hjk : j = k := Fin.ext heq_val; subst hjk
      rw [ite_eq_right (lt_irrefl j.1), ite_eq_left rfl]
      have hall : ∀ z : (domainDigraph D).inNeighborSet (act j),
          z.1 ∈ (domainDigraph Mk).inNeighborSet (act j) := fun ⟨u, hu⟩ ↦
        mem_inNeighborSet_iff.mpr
          (Or.inr ⟨j, rfl, Or.inr (Or.inl ⟨rfl, mem_inNeighborSet_iff.mp hu⟩)⟩)
      cases s <;> simp only [↓reduceIte, Bool.false_eq_true, Fin.val_succ, Fin.val_castSucc,
        lt_irrefl, Nat.lt_succ_self]
      exacts [congrFun (congrArg (K e _) (funext fun z ↦ dite_eq_left (hall z))) _,
        congrFun (congrArg (K o _) (funext fun z ↦ dite_eq_left (hall z))) _]
    · have hnot_lt : ¬ j.1 < k.1 := not_lt_of_gt hgt
      have hne : j ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hgt
      have hnot_m : ¬ j.1 < (if s then k.succ else k.castSucc).1 := by cases s <;> simp <;> omega
      rw [ite_eq_right hnot_lt, ite_eq_right hne, ite_eq_right hnot_m]
      exact congrFun (hspec.2.2.2 j fun z hz ↦ dite_eq_left
        (mem_inNeighborSet_iff.mpr
          (Or.inr ⟨j, rfl, Or.inr (Or.inr ⟨Nat.succ_lt_succ hgt, hz⟩)⟩))) _
  · have hna : (Sum.inr i' : ExtSeqVar N) ∉ Set.range act := by rintro ⟨_, hj⟩; cases hj
    dsimp only [manipulatedCPT, extendManipulatedParents, extHybridCPT]
    exact congrFun (congrArg (K o _) (funext fun z ↦ dite_eq_left (hnonAct hna z))) _
/-- `idRegimeDist` on the stage-`(k.1 + 1)` manipulated ID at `false` equals
`extBridgeDist D K o e k.castSucc`. -/
theorem idRegimeDist_manipulatedCPT_false_eq [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)]
    [∀ i, Nonempty (U i)] (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e)
    (k : Fin N) :
    idRegimeDist (manipulatedID (domainDigraph D) (fun j ↦ Sum.inl (Sum.inr j)) paO paE (k.1 + 1))
        (manipulatedCPT D paO paE K o e k) false = extBridgeDist D K o e k.castSucc :=
  idRegimeDist_manipulatedCPT_eq_aux hspec k false
/-- `idRegimeDist` on the stage-`(k.1 + 1)` manipulated ID at `true` equals
`extBridgeDist D K o e k.succ`. -/
theorem idRegimeDist_manipulatedCPT_true_eq [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)]
    [∀ i, Nonempty (U i)] (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e)
    (k : Fin N) :
    idRegimeDist (manipulatedID (domainDigraph D) (fun j ↦ Sum.inl (Sum.inr j)) paO paE (k.1 + 1))
        (manipulatedCPT D paO paE K o e k) true = extBridgeDist D K o e k.succ :=
  idRegimeDist_manipulatedCPT_eq_aux hspec k true
end HybridBridgeIDs

/-- **Robins's variant equivalence on `ExtSeqVar N`**: at stage `k : Fin N`, ancestral moral
separation of `{some Y}` and `{none}` given `Option.some '' extObsHistAfterAct N (k.1 + 1)` in
`manipulatedID` holds iff `{A_{k+1}}` and `{Y}` are separated given `extObsHistBeforeAct N k.1` in
`robinsVariantDigraph`. -/
theorem isMoralSeparated_extManipulatedID_iff_robinsVariantDigraph
    (D₀ : Digraph (ExtSeqVar N)) (paO paE : Fin N → Set (ExtSeqVar N)) (k : Fin N) :
    (manipulatedID D₀ (fun j ↦ Sum.inl (Sum.inr j)) paO paE (k.1 + 1)).IsMoralSeparated
        {some (Sum.inl (Sum.inl (Fin.last N)))} {none}
        (Option.some '' extObsHistAfterAct N (k.1 + 1)) ↔
      (robinsVariantDigraph D₀ (fun j ↦ Sum.inl (Sum.inr j)) paO paE k).IsMoralSeparated
        {Sum.inl (Sum.inr k)} {Sum.inl (Sum.inl (Fin.last N))} (extObsHistBeforeAct N k.1) := by
  let act : Fin N → ExtSeqVar N := fun j ↦ Sum.inl (Sum.inr j)
  let Lbar : Set (ExtSeqVar N) := Sum.inl '' obsPrefix N (k.1 + 1)
  have hinj : Injective act := fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)
  have hy : (Sum.inl (Sum.inl (Fin.last N)) : ExtSeqVar N) ≠ act k :=
    fun h ↦ nomatch Sum.inl.inj h
  have hkL : act k ∉ Lbar := by
    rintro ⟨_, hv, heq⟩; cases Sum.inl.inj heq; exact inr_notMem_obsPrefix hv
  have ha_le : {v | ∃ j : Fin N, j ≤ k ∧ act j = v} = Sum.inl '' actPrefix N (k.1 + 1) := by
    ext w; simp only [Set.mem_ofPred, Set.mem_image, mem_actPrefix_iff, act, Fin.le_def]
    exact ⟨fun ⟨j, hj, hw⟩ ↦ ⟨Sum.inr j, ⟨j, Nat.lt_succ_of_le hj, rfl⟩, hw⟩,
      fun ⟨_, ⟨j, hj, rfl⟩, hw⟩ ↦ ⟨j, Nat.le_of_lt_succ hj, hw⟩⟩
  have ha_lt : {v | ∃ j : Fin N, j < k ∧ act j = v} = Sum.inl '' actPrefix N k.1 := by
    ext w; simp only [Set.mem_ofPred, Set.mem_image, mem_actPrefix_iff, act, Fin.lt_def]
    exact ⟨fun ⟨j, hj, hw⟩ ↦ ⟨Sum.inr j, ⟨j, hj, rfl⟩, hw⟩, fun ⟨_, ⟨j, hj, rfl⟩, hw⟩ ↦ ⟨j, hj, hw⟩⟩
  have hu₁ : Lbar ∪ {v | ∃ j : Fin N, j ≤ k ∧ act j = v} = extObsHistAfterAct N (k.1 + 1) := by
    rw [ha_le, ← Set.image_union, ← histAfterAct_def, extObsHistAfterAct_def]
  have hu₀ : Lbar ∪ {v | ∃ j : Fin N, j < k ∧ act j = v} = extObsHistBeforeAct N k.1 := by
    rw [ha_lt, ← Set.image_union, ← histBeforeAct_def, extObsHistBeforeAct_def]
  simpa only [Set.image_singleton, hu₁, hu₀] using
    isMoralSeparated_manipulatedID_iff_robinsVariantDigraph D₀ hinj paO paE k hy hkL

end GraphicalGRecursionAll

end Papers.arxiv_1010_3425
