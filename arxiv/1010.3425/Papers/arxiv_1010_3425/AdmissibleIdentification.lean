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


public import Papers.arxiv_1010_3425.GraphicalGRecursion

/-!
# Graphical `G`-Recursion Identification and Admissible Covariate Sequences

Formalization of Sections 8.2.1 and 9 of `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`),
verifying that observable bridge distributions form an `IsBridgeDistSeq`, establishing graphical
`G`-recursion identification on manipulated influence diagrams and Robins's variants (Theorem 8.2),
and linking admissible covariate sequences end-to-end to interventional outcome identification under
standard Lean axioms.

## Main declarations

- **Graphical `G`-recursion identification**:
  `cylinderMarginal_extBridgeDist_eq_idRegimeDist`, `hasStepActionPositivity_idObsActionKernel`,
  `inGammaAfterAct_idObsActionKernel_iff`, `inGammaBeforeAct_idObsActionKernel_iff`,
  `isBridgeDistSeq_obsBridgeDist`, `gRecValue_idObsActionKernel_zero_eq_expectedConsequence`,
  `gRecValue_idObsActionKernel_zero_indicator`,
  `gRecValue_idObsActionKernel_zero_eq_of_robinsVariant`,
  `gRecValue_actStepCondProb_zero_eq_expectedConsequence`,
  `determGRecValue_zero_eq_expectedConsequence_of_manipulatedID`.
- **Section 9 admissible-sequence bridge**:
  `extNonResponseObsSet`, `stageCovariateSeq`, `isAdmissibleCovSeq_stageCovariateSeq_iff`,
  `gRecValue_idObsActionKernel_zero_eq_of_isAdmissibleCovSeq`,
  `gRecValue_idObsActionKernel_zero_eq_of_exists_isAdmissibleCovSeq`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{eq:graphsep}`, `\label{thm:extstabg}`:
  `cylinderMarginal_extBridgeDist_eq_idRegimeDist`, `hasStepActionPositivity_idObsActionKernel`,
  `inGammaAfterAct_idObsActionKernel_iff`, `isBridgeDistSeq_obsBridgeDist`,
  `gRecValue_idObsActionKernel_zero_eq_expectedConsequence`,
  `gRecValue_idObsActionKernel_zero_eq_of_robinsVariant`,
  `gRecValue_actStepCondProb_zero_eq_expectedConsequence`.
- `\label{sec:vdproof}`, `\label{thm:vd}`: `extNonResponseObsSet`, `stageCovariateSeq`,
  `isAdmissibleCovSeq_stageCovariateSeq_iff`,
  `gRecValue_idObsActionKernel_zero_eq_of_isAdmissibleCovSeq`,
  `gRecValue_idObsActionKernel_zero_eq_of_exists_isAdmissibleCovSeq`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph Function ProbabilityTheory Relation
open scoped BigOperators

section AdmissibleIdentificationAll
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u} {U : Fin (N + 1) → Type u}
  {S : Type*}

/-! ### 3. Graphical `G`-Recursion Identification and Section 9 Admissible-Sequence Bridge -/
section GraphicalIdentification
variable [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]
  {D : Digraph (Option (ExtSeqVar N))} {paO paE : Fin N → Set (ExtSeqVar N)}
  {K : S → ∀ w : ExtSeqVar N,
    (∀ z : (domainDigraph D).inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
  {o e : S}
/-- Prefix marginal invariance: `extBridgeDist D K o e m` and `idRegimeDist D K o` agree on every
cylinder subset `T ⊆ {w | extStageRank w ≤ 2 * m.1}`. -/
theorem cylinderMarginal_extBridgeDist_eq_idRegimeDist
    (hcomp : IsExtStageCompatible (domainDigraph D))
    (hKo : IsCondProbTableFamily (domainDigraph D) (K o))
    (hKe : IsCondProbTableFamily (domainDigraph D) (K e))
    (m : Fin (N + 1)) {T : Set (ExtSeqVar N)} (hT : T ⊆ {w | extStageRank w ≤ 2 * m.1})
    (z : ∀ w : ExtSeqVar N, extSeqSpace L A U w) :
    cylinderMarginal (extBridgeDist D K o e m) T z = cylinderMarginal (idRegimeDist D K o) T z := by
  classical
  let W : Set (ExtSeqVar N) := {w | extStageRank w ≤ 2 * m.1}
  have hdisj : Disjoint T (W \ T) := disjoint_sdiff_self_right
  have hW_eq : ∀ y : ∀ w : ExtSeqVar N, extSeqSpace L A U w,
      cylinderMarginal (extBridgeDist D K o e m) W y =
        cylinderMarginal (idRegimeDist D K o) W y := fun y ↦ by
    rw [extBridgeDist_def, idRegimeDist_def, ← Set.coe_toFinset W,
      cylinderMarginal_bayesianJointDist_finset_of_isAncestral hcomp.1
        (isCondProbTableFamily_extHybridCPT hKo hKe m)
        ((Set.coe_toFinset W).symm ▸ isAncestral_extStageRank_le hcomp (2 * m.1)) y,
      cylinderMarginal_bayesianJointDist_finset_of_isAncestral hcomp.1 hKo
        ((Set.coe_toFinset W).symm ▸ isAncestral_extStageRank_le hcomp (2 * m.1)) y]
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    have hle : extStageRank w ≤ 2 * m.1 := Set.mem_toFinset.mp hw
    rcases w with (i | j) | k
    exacts [rfl, by simp only [extStageRank_inl_inr] at hle; simp [show j.1 < m.1 by omega], rfl]
  rw [cylinderMarginal_eq_sum_union_of_disjoint _ hdisj z,
    cylinderMarginal_eq_sum_union_of_disjoint _ hdisj z]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [Set.union_sdiff_cancel hT, hW_eq]
section WithNonemptyConf
variable [∀ i, Nonempty (U i)]
private lemma cylinderMarginal_obsBridgeDist_eq_of_subset
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K) (m : Fin (N + 1))
    {H : Set (SeqVar N)} (hH : Sum.inl '' H ⊆ {w : ExtSeqVar N | extStageRank w ≤ 2 * m.1})
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    cylinderMarginal (obsBridgeDist D K o e m) H x =
      cylinderMarginal (extObsMarginalDist (idRegimeDist D K) o) H x := by
  let z : ∀ w : ExtSeqVar N, extSeqSpace L A U w :=
    (extSeqPiEquiv L A U).symm (x, fun i ↦ (inferInstance : Nonempty (U i)).some)
  have hproj : extObsProj z = x := rfl
  rw [obsBridgeDist_def, ← hproj, cylinderMarginal_extObsMarginalDist,
    cylinderMarginal_extObsMarginalDist]
  exact cylinderMarginal_extBridgeDist_eq_idRegimeDist hcomp (hK.1 o) (hK.1 e) m hH z
/-- At every stage `m`, `obsBridgeDist D K o e m` and `extObsMarginalDist (idRegimeDist D K) o`
agree on `histAfterAct N m.1`. -/
theorem cylinderMarginal_obsBridgeDist_histAfterAct_eq
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K)
    (m : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v) :
    cylinderMarginal (obsBridgeDist D K o e m) (histAfterAct N m.1) x =
      cylinderMarginal (extObsMarginalDist (idRegimeDist D K) o) (histAfterAct N m.1) x :=
  cylinderMarginal_obsBridgeDist_eq_of_subset hcomp hK m
    (by rintro _ ⟨v, hv, rfl⟩; rcases v with i | j <;> simp at hv ⊢ <;> omega) x
/-- At every stage `m`, `obsBridgeDist D K o e m` and `extObsMarginalDist (idRegimeDist D K) o`
agree on `histBeforeAct N m.1`. -/
theorem cylinderMarginal_obsBridgeDist_histBeforeAct_eq
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K)
    (m : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v) :
    cylinderMarginal (obsBridgeDist D K o e m) (histBeforeAct N m.1) x =
      cylinderMarginal (extObsMarginalDist (idRegimeDist D K) o) (histBeforeAct N m.1) x :=
  cylinderMarginal_obsBridgeDist_eq_of_subset hcomp hK m
    (by rintro _ ⟨v, hv, rfl⟩; rcases v with i | j <;> simp at hv ⊢ <;> omega) x
/-- Unconditional observation-transition matching: for every `m : Fin (N + 1)`,
`obsStepCondProb (obsBridgeDist D K o e m) m` equals its observational counterpart. -/
theorem obsStepCondProb_obsBridgeDist_eq
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K)
    (m : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v) :
    obsStepCondProb (obsBridgeDist D K o e m) m x =
      obsStepCondProb (extObsMarginalDist (idRegimeDist D K) o) m x := by
  rw [obsStepCondProb_apply, obsStepCondProb_apply,
    cylinderMarginal_obsBridgeDist_histBeforeAct_eq hcomp hK m x,
    cylinderMarginal_obsBridgeDist_histAfterAct_eq hcomp hK m x]
/-- **Graphical step-wise action positivity** for `idObsActionKernel`. -/
theorem hasStepActionPositivity_idObsActionKernel
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K)
    (hpos : HasParentChildPositivity (domainDigraph D) (extActSet N) K e o)
    (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e)
    (hobs : HasObsControlParents paE) :
    HasStepActionPositivity (extObsMarginalDist (idRegimeDist D K) o)
      (idObsActionKernel (domainDigraph D) K e) := by
  classical
  intro j x hb ha
  let z : ∀ w : ExtSeqVar N, extSeqSpace L A U w :=
    (extSeqPiEquiv L A U).symm (x, fun i ↦ (inferInstance : Nonempty (U i)).some)
  have hproj : extObsProj z = x := rfl
  have hdisj₀ : Disjoint (extObsHistBeforeAct N j.1) (confounderPrefix N (j.1 + 1)) := by
    rw [Set.disjoint_left]; intro w hw hc; rcases w with _ | k
    exacts [inl_notMem_confounderPrefix hc, inr_notMem_extObsHistBeforeAct hw]
  have hpo_bef : 0 < cylinderMarginal (idRegimeDist D K o) (extObsHistBeforeAct N j.1) z := by
    rw [extObsHistBeforeAct_def, ← cylinderMarginal_extObsMarginalDist, hproj]; exact hb.1
  obtain ⟨c₀, hc₀_pos⟩ := exists_patchSetConfig_pos (hK.1 o) hdisj₀ hpo_bef
  set z₀ := patchSetConfig c₀ z
  have hz₀_proj : extObsProj z₀ = x := funext fun _ ↦ dite_eq_right inl_notMem_confounderPrefix
  have hKe_pos : 0 < K e (Sum.inl (Sum.inr j)) (fun w ↦ z₀ w.1) (z₀ (Sum.inl (Sum.inr j))) := by
    rwa [← idObsActionKernel_extObsProj hspec hobs j z₀, hz₀_proj]
  have hafter_pos : 0 < cylinderMarginal (idRegimeDist D K o)
      (extObsHistAfterAct N (j.1 + 1) ∪ confounderPrefix N (j.1 + 1)) z₀ := by
    rw [idRegimeDist_def, cylinderMarginal_bayesianJointDist_insert_act hcomp (hK.1 o) j z₀]
    exact mul_pos (hpos _ ⟨j, rfl⟩ _ _ hKe_pos) hc₀_pos
  have hle := cylinderMarginal_mono_subset (bayesianJointDist_nonneg (hK.1 o))
    (S := extObsHistAfterAct N (j.1 + 1))
    (T := extObsHistAfterAct N (j.1 + 1) ∪ confounderPrefix N (j.1 + 1)) Set.subset_union_left z₀
  rw [← hz₀_proj, cylinderMarginal_extObsMarginalDist, ← extObsHistAfterAct_def]
  exact hafter_pos.trans_le (by simpa only [idRegimeDist_def] using hle)
end WithNonemptyConf
variable [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)] [∀ i, Nonempty (U i)]
private lemma prod_le_one_of_unit {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) : (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]; have hfa := hf a (Finset.mem_insert_self a s)
    exact (mul_le_mul_of_nonneg_left (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      hfa.1).trans ((mul_one (f a)).trans_le hfa.2)
private lemma active_history_iff_pos_interventional
    (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K)
    (hpos : HasParentChildPositivity (domainDigraph D) (extActSet N) K e o)
    (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e) (hobs : HasObsControlParents paE)
    {H : Set (SeqVar N)} {C : Set (ExtSeqVar N)} (m : ℕ)
    (hW_anc : (domainDigraph D).IsAncestral ((Sum.inl '' H) ∪ C)) (hC : C ⊆ Set.range Sum.inr)
    (hW_act : ∀ j : Fin N, Sum.inl (Sum.inr j) ∈ (Sum.inl '' H) ∪ C ↔ j.1 < m)
    (hH_act : ∀ j : Fin N, j.1 < m → histAfterAct N (j.1 + 1) ⊆ H)
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    (0 < cylinderMarginal (extObsMarginalDist (idRegimeDist D K) o) H x ∧
      0 < ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m),
        idObsActionKernel (domainDigraph D) K e j x) ↔
      0 < cylinderMarginal (extObsMarginalDist (idRegimeDist D K) e) H x := by
  classical
  have hD := hsig.isFounderNone.isAcyclic_of_domainDigraph hcomp.1
  have hπ := isActionKernelSpec_idObsActionKernel hcomp (hK.1 e) hspec hobs
  have habs := isDiscreteAbsCont_mapDist_idRegimeDist_of_hasParentChildPositivity hD hK
    (fun _ h ↦ hsig.mem_of_adj_none_some h) hpos extObsProj
  have hpe_prob := isProbDist_extObsMarginalDist (fun s ↦ isProbDist_idRegimeDist hD hK s) e
  have hpo_prob := isProbDist_extObsMarginalDist (fun s ↦ isProbDist_idRegimeDist hD hK s) o
  refine ⟨fun ⟨hpo_m, hprod⟩ ↦ ?_, fun hpe_m ↦ ?_⟩
  · let z : ∀ w : ExtSeqVar N, extSeqSpace L A U w :=
      (extSeqPiEquiv L A U).symm (x, fun i ↦ (inferInstance : Nonempty (U i)).some)
    have hproj : extObsProj z = x := rfl
    have hdisj : Disjoint (Sum.inl '' H) C := by
      rw [Set.disjoint_left]; rintro _ ⟨v, _, rfl⟩ hwC; obtain ⟨_, hk⟩ := hC hwC; cases hk
    have hpo_ext : 0 < cylinderMarginal (idRegimeDist D K o) (Sum.inl '' H) z := by
      rw [← cylinderMarginal_extObsMarginalDist, hproj]; exact hpo_m
    let W : Set (ExtSeqVar N) := (Sum.inl '' H) ∪ C
    obtain ⟨c₀, hc₀_pos⟩ := exists_patchSetConfig_pos (hK.1 o) hdisj hpo_ext
    set z₀ := patchSetConfig c₀ z
    have hz₀_proj : extObsProj z₀ = x := funext fun _ ↦
      dite_eq_right fun hc ↦ by obtain ⟨_, hk⟩ := hC hc; cases hk
    have hsplit : ∀ r : S, (∏ w ∈ W.toFinset, K r w (fun u ↦ z₀ u.1) (z₀ w)) =
        (∏ w ∈ W.toFinset.filter (· ∈ extActSet N), K r w (fun u ↦ z₀ u.1) (z₀ w)) *
        ∏ w ∈ W.toFinset.filter (· ∉ extActSet N), K r w (fun u ↦ z₀ u.1) (z₀ w) :=
      fun r ↦ (Finset.prod_filter_mul_prod_filter_not W.toFinset (· ∈ extActSet N) _).symm
    have hnon_eq : (∏ w ∈ W.toFinset.filter (· ∉ extActSet N), K e w (fun u ↦ z₀ u.1) (z₀ w)) =
        ∏ w ∈ W.toFinset.filter (· ∉ extActSet N), K o w (fun u ↦ z₀ u.1) (z₀ w) :=
      Finset.prod_congr rfl fun w hw ↦ congrFun (congrFun (hK.2 w
        (fun hadj ↦ (Finset.mem_filter.mp hw).2 (hsig.mem_of_adj_none_some hadj)) e o) _) _
    have himg : W.toFinset.filter (· ∈ extActSet N) =
        (Finset.univ.filter (fun j : Fin N ↦ j.1 < m)).image (fun j ↦ Sum.inl (Sum.inr j)) := by
      ext w; simp only [Finset.mem_filter, Set.mem_toFinset, mem_extActSet_iff, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨hwW, j, hj⟩ ↦ ⟨j, (hW_act j).mp (hj ▸ hwW), hj⟩,
        fun ⟨j, hjm, hj⟩ ↦ hj ▸ ⟨(hW_act j).mpr hjm, j, rfl⟩⟩
    have hact_e : (∏ w ∈ W.toFinset.filter (· ∈ extActSet N), K e w (fun u ↦ z₀ u.1) (z₀ w)) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m),
          idObsActionKernel (domainDigraph D) K e j x := by
      rw [himg, Finset.prod_image fun _ _ _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [← hz₀_proj, idObsActionKernel_extObsProj hspec hobs j z₀]
    have ho_le : cylinderMarginal (idRegimeDist D K o) W z₀ ≤
        ∏ w ∈ W.toFinset.filter (· ∉ extActSet N), K o w (fun u ↦ z₀ u.1) (z₀ w) := by
      conv_lhs => rw [idRegimeDist_def, ← Set.coe_toFinset W]
      rw [cylinderMarginal_bayesianJointDist_finset_of_isAncestral hcomp.1 (hK.1 o)
        ((Set.coe_toFinset W).symm ▸ hW_anc) z₀, hsplit o]
      exact mul_le_of_le_one_left (Finset.prod_nonneg fun w _ ↦ (hK.1 o).nonneg w _ _)
        (prod_le_one_of_unit _ fun w _ ↦ ⟨(hK.1 o).nonneg w _ _, (Finset.single_le_sum
          (fun a _ ↦ (hK.1 o).nonneg w _ a) (Finset.mem_univ (z₀ w))).trans_eq
          ((hK.1 o).sum_eq_one w _)⟩)
    have hpe_W : 0 < cylinderMarginal (idRegimeDist D K e) W z₀ := by
      conv_rhs => rw [idRegimeDist_def, ← Set.coe_toFinset W]
      rw [cylinderMarginal_bayesianJointDist_finset_of_isAncestral hcomp.1 (hK.1 e)
        ((Set.coe_toFinset W).symm ▸ hW_anc) z₀, hsplit e, hact_e, hnon_eq]
      exact mul_pos hprod (hc₀_pos.trans_le ho_le)
    rw [← hz₀_proj, cylinderMarginal_extObsMarginalDist]
    exact hpe_W.trans_le
      (cylinderMarginal_mono_subset (bayesianJointDist_nonneg (hK.1 e)) Set.subset_union_left z₀)
  · refine ⟨habs.cylinderMarginal_pos_of_pos hpe_prob hpo_prob _ hpe_m,
      (hπ.prod_pos_iff m x).mpr fun j hj ↦ ?_⟩
    have hj1 : 0 < cylinderMarginal (extObsMarginalDist (idRegimeDist D K) e)
        (histAfterAct N (j.1 + 1)) x :=
      hpe_m.trans_le (cylinderMarginal_mono_subset hpe_prob.nonneg (hH_act j hj) x)
    rw [extObsMarginalDist_def, idRegimeDist_def,
      cylinderMarginal_mapDist_extObsProj_histAfterAct_succ hcomp hspec hobs (hK.1 e) j rfl x]
      at hj1
    by_contra! hle; exact hj1.ne' (by rw [le_antisymm hle (hπ.nonneg j x), zero_mul])
/-- **Active-history identity (`Γ = E`)** on post-action histories `histAfterAct N m`. -/
theorem inGammaAfterAct_idObsActionKernel_iff
    (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K)
    (hpos : HasParentChildPositivity (domainDigraph D) (extActSet N) K e o)
    (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e) (hobs : HasObsControlParents paE)
    (m : ℕ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    inGammaAfterAct (extObsMarginalDist (idRegimeDist D K) o)
        (idObsActionKernel (domainDigraph D) K e) m x ↔
      0 < cylinderMarginal (extObsMarginalDist (idRegimeDist D K) e) (histAfterAct N m) x :=
  active_history_iff_pos_interventional hsig hcomp hK hpos hspec hobs (C := confounderPrefix N m) m
    (isAncestral_iff.mpr fun _ _ huv hv ↦ extStageRank_lt_two_mul_iff.mp
      (lt_of_le_of_lt (hcomp.2 huv) (extStageRank_lt_two_mul_iff.mpr hv)))
    (fun _ ⟨k, _, hw⟩ ↦ hw ▸ ⟨k, rfl⟩)
    (fun j ↦ by simp [← extObsHistAfterAct_def, ← extHistAfterAct_def])
    (fun _ hj ↦ histAfterAct_mono hj) x
/-- Pre-action active-history identity (`Γ_m = E_m`) on `histBeforeAct N m`. -/
theorem inGammaBeforeAct_idObsActionKernel_iff
    (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K)
    (hpos : HasParentChildPositivity (domainDigraph D) (extActSet N) K e o)
    (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e) (hobs : HasObsControlParents paE)
    (m : ℕ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    inGammaBeforeAct (extObsMarginalDist (idRegimeDist D K) o)
        (idObsActionKernel (domainDigraph D) K e) m x ↔
      0 < cylinderMarginal (extObsMarginalDist (idRegimeDist D K) e) (histBeforeAct N m) x :=
  active_history_iff_pos_interventional hsig hcomp hK hpos hspec hobs
    (C := confounderPrefix N (m + 1)) m
    (by rw [← extObsHistBeforeAct_def, extObsHistBeforeAct_union_confounderPrefix]
        exact isAncestral_extStageRank_le hcomp (2 * m))
    (fun _ ⟨k, _, hw⟩ ↦ hw ▸ ⟨k, rfl⟩) (fun j ↦ by simp)
    (fun _ hj ↦ (histAfterAct_mono hj).trans (histAfterAct_subset_histBeforeAct N m)) x
/-- **Graphical bridge-sequence theorem**: under extended-stability influence-diagram hypotheses,
`HasActionParentSpec`, `HasObsControlParents`, and stagewise `manipulatedID` moral separation at
every `k : Fin N`, `obsBridgeDist D K o e` satisfies `IsBridgeDistSeq`. -/
theorem isBridgeDistSeq_obsBridgeDist
    (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K)
    (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e) (hobs : HasObsControlParents paE)
    (hsep : ∀ k : Fin N,
      (manipulatedID (domainDigraph D) (fun j ↦ Sum.inl (Sum.inr j))
        paO paE (k.1 + 1)).IsMoralSeparated {some (Sum.inl (Sum.inl (Fin.last N)))} {none}
        (Option.some '' extObsHistAfterAct N (k.1 + 1))) :
    IsBridgeDistSeq (extObsMarginalDist (idRegimeDist D K) o)
      (idObsActionKernel (domainDigraph D) K e)
      (mapDist (fun z : ∀ v : SeqVar N, seqSpace L A v ↦ z (Sum.inl (Fin.last N)))
        (extObsMarginalDist (idRegimeDist D K) e))
      (obsBridgeDist D K o e) := by
  have hD := hsig.isFounderNone.isAcyclic_of_domainDigraph hcomp.1
  refine ⟨fun m ↦ isProbDist_extObsMarginalDist (isProbDist_extBridgeDist hD hK) m,
    by rw [obsBridgeDist_zero hsig hK]; congr 1,
    fun m x ↦ by rw [cylinderMarginal_obsBridgeDist_histAfterAct_eq hcomp hK m x],
    fun i x _ ↦ obsStepCondProb_obsBridgeDist_eq hcomp hK i x,
    fun j x _ hp ↦ ?_, fun j x _ hp ↦ ?_⟩
  · have hjK : extHybridCPT D K o e j.castSucc (Sum.inl (Sum.inr j)) =
        K e (Sum.inl (Sum.inr j)) := by
      rw [extHybridCPT_inl_inr, Fin.val_castSucc, ite_eq_right (lt_irrefl j.1)]
    rw [actStepCondProb_apply, obsBridgeDist_def, extObsMarginalDist_def, extBridgeDist_def,
      cylinderMarginal_mapDist_extObsProj_histAfterAct_succ hcomp hspec hobs
        (isCondProbTableFamily_extHybridCPT (hK.1 o) (hK.1 e) j.castSucc) j hjK x]
    exact mul_div_cancel_right₀ _
      (by simpa [obsBridgeDist_def, extObsMarginalDist_def, extBridgeDist_def] using hp.ne')
  · let Mk := manipulatedID (domainDigraph D) (fun j' ↦ Sum.inl (Sum.inr j')) paO paE (j.1 + 1)
    let Kk := manipulatedCPT D paO paE K o e j
    have hMk_acyc : Mk.IsAcyclic := isAcyclic_manipulatedID hcomp.1 hspec.1 hspec.2.1 (j.1 + 1)
    have hKk := isRegimeCPTFamily_manipulatedCPT paO paE (hK.1 o) (hK.1 e) j
    have hsep' : Mk.IsMoralSeparated (Option.some '' {Sum.inl (Sum.inl (Fin.last N))}) {none}
        (Option.some '' extObsHistAfterAct N (j.1 + 1)) := by
      simpa only [Set.image_singleton] using hsep j
    have himg_obs : (obsSeqEmbedding N) '' histAfterAct N (j.1 + 1) =
        extObsHistAfterAct N (j.1 + 1) := by ext w; simp [extObsHistAfterAct_def]
    have hcross_obs : CrossRegimeIndep (extObsMarginalDist (idRegimeDist Mk Kk))
        {Sum.inl (Fin.last N)} (histAfterAct N (j.1 + 1)) :=
      (crossRegimeIndep_mapDist_embedding_iff (e := obsSeqEmbedding N)
        (fun s ↦ isProbDist_idRegimeDist hMk_acyc hKk s)).mpr (by
        rw [Set.image_singleton, obsSeqEmbedding_apply, himg_obs]
        exact crossRegimeIndep_idRegimeDist_of_isMoralSeparated hMk_acyc hKk hsep')
    have hfalse : extObsMarginalDist (idRegimeDist Mk Kk) false =
        obsBridgeDist D K o e j.castSucc := by
      rw [obsBridgeDist_def, extObsMarginalDist_def, extObsMarginalDist_def,
        idRegimeDist_manipulatedCPT_false_eq hspec j]
    have htrue : extObsMarginalDist (idRegimeDist Mk Kk) true =
        obsBridgeDist D K o e j.succ := by
      rw [obsBridgeDist_def, extObsMarginalDist_def, extObsMarginalDist_def,
        idRegimeDist_manipulatedCPT_true_eq hspec j]
    have hp_succ : 0 < cylinderMarginal (obsBridgeDist D K o e j.succ)
        (histAfterAct N (j.1 + 1)) x := by
      have heq := cylinderMarginal_obsBridgeDist_histAfterAct_eq (o := o) (e := e) hcomp hK j.succ x
      rw [Fin.val_succ] at heq; exact ‹inGammaAfterAct _ _ _ _›.1.trans_eq heq.symm
    have hratio := crossRegimeIndep_iff_eq_of_pos.mp hcross_obs false true x
      (by rwa [hfalse]) (by rwa [htrue])
    simpa only [hfalse, htrue, Set.singleton_union] using hratio
/-- **Graphical `G`-recursion identification theorem (manipulated ID form)**: under
`HasSigmaOnlyIntoActions`, `IsExtStageCompatible`, `IsRegimeCPTFamily`, `HasParentChildPositivity`,
`HasActionParentSpec`, `HasObsControlParents`, and stagewise `manipulatedID` moral separation,
`gRecValue` at stage `0` identifies `expectedConsequence`. -/
theorem gRecValue_idObsActionKernel_zero_eq_expectedConsequence
    (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K)
    (hpos : HasParentChildPositivity (domainDigraph D) (extActSet N) K e o)
    (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e) (hobs : HasObsControlParents paE)
    (hsep : ∀ j : Fin N,
      (manipulatedID (domainDigraph D) (fun r ↦ Sum.inl (Sum.inr r))
        paO paE (j.1 + 1)).IsMoralSeparated {some (Sum.inl (Sum.inl (Fin.last N)))} {none}
        (Option.some '' extObsHistAfterAct N (j.1 + 1)))
    (k : L (Fin.last N) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    gRecValue (extObsMarginalDist (idRegimeDist D K) o)
        (idObsActionKernel (domainDigraph D) K e) k 0 x =
      expectedConsequence (extObsMarginalDist (idRegimeDist D K) e) k :=
  gRecValue_zero_eq_expectedConsequence
    (isProbDist_extObsMarginalDist (fun s ↦ isProbDist_idRegimeDist
      (hsig.isFounderNone.isAcyclic_of_domainDigraph hcomp.1) hK s) o)
    (isActionKernelSpec_idObsActionKernel hcomp (hK.1 e) hspec hobs)
    (hasStepActionPositivity_idObsActionKernel hcomp hK hpos hspec hobs)
    (isBridgeDistSeq_obsBridgeDist hsig hcomp hK hspec hobs hsep) k x
/-- Point-mass indicator corollary recovering `p(y₀ ; e)` directly at stage `0`. -/
theorem gRecValue_idObsActionKernel_zero_indicator [DecidableEq (L (Fin.last N))]
    (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K)
    (hpos : HasParentChildPositivity (domainDigraph D) (extActSet N) K e o)
    (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e) (hobs : HasObsControlParents paE)
    (hsep : ∀ j : Fin N,
      (manipulatedID (domainDigraph D) (fun r ↦ Sum.inl (Sum.inr r))
        paO paE (j.1 + 1)).IsMoralSeparated {some (Sum.inl (Sum.inl (Fin.last N)))} {none}
        (Option.some '' extObsHistAfterAct N (j.1 + 1)))
    (y₀ : L (Fin.last N)) (x : ∀ v : SeqVar N, seqSpace L A v) :
    gRecValue (extObsMarginalDist (idRegimeDist D K) o) (idObsActionKernel (domainDigraph D) K e)
        (fun y ↦ if y = y₀ then (1 : ℝ) else 0) 0 x =
      mapDist (fun z : ∀ v : SeqVar N, seqSpace L A v ↦ z (Sum.inl (Fin.last N)))
        (extObsMarginalDist (idRegimeDist D K) e) y₀ :=
  gRecValue_zero_indicator
    (isProbDist_extObsMarginalDist (fun s ↦ isProbDist_idRegimeDist
      (hsig.isFounderNone.isAcyclic_of_domainDigraph hcomp.1) hK s) o)
    (isActionKernelSpec_idObsActionKernel hcomp (hK.1 e) hspec hobs)
    (hasStepActionPositivity_idObsActionKernel hcomp hK hpos hspec hobs)
    (isBridgeDistSeq_obsBridgeDist hsig hcomp hK hspec hobs hsep) y₀ x
/-- **Graphical `G`-recursion identification theorem (Robins's variant form)**. -/
theorem gRecValue_idObsActionKernel_zero_eq_of_robinsVariant
    (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K)
    (hpos : HasParentChildPositivity (domainDigraph D) (extActSet N) K e o)
    (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e) (hobs : HasObsControlParents paE)
    (hrob : ∀ j : Fin N,
      (robinsVariantDigraph (domainDigraph D) (fun r ↦ Sum.inl (Sum.inr r))
        paO paE j).IsMoralSeparated {Sum.inl (Sum.inr j)} {Sum.inl (Sum.inl (Fin.last N))}
        (extObsHistBeforeAct N j.1))
    (k : L (Fin.last N) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    gRecValue (extObsMarginalDist (idRegimeDist D K) o)
        (idObsActionKernel (domainDigraph D) K e) k 0 x =
      expectedConsequence (extObsMarginalDist (idRegimeDist D K) e) k :=
  gRecValue_idObsActionKernel_zero_eq_expectedConsequence hsig hcomp hK hpos hspec hobs
    (fun j ↦ (isMoralSeparated_extManipulatedID_iff_robinsVariantDigraph _ paO paE j).mpr (hrob j))
    k x
/-- **Graphical `G`-recursion identification with `actStepCondProb`**. -/
theorem gRecValue_actStepCondProb_zero_eq_expectedConsequence
    (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K)
    (hpos : HasParentChildPositivity (domainDigraph D) (extActSet N) K e o)
    (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e) (hobs : HasObsControlParents paE)
    (hsep : ∀ j : Fin N,
      (manipulatedID (domainDigraph D) (fun r ↦ Sum.inl (Sum.inr r))
        paO paE (j.1 + 1)).IsMoralSeparated {some (Sum.inl (Sum.inl (Fin.last N)))} {none}
        (Option.some '' extObsHistAfterAct N (j.1 + 1)))
    (k : L (Fin.last N) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    gRecValue (extObsMarginalDist (idRegimeDist D K) o)
        (actStepCondProb (extObsMarginalDist (idRegimeDist D K) e)) k 0 x =
      expectedConsequence (extObsMarginalDist (idRegimeDist D K) e) k := by
  have hD := hsig.isFounderNone.isAcyclic_of_domainDigraph hcomp.1
  let po := extObsMarginalDist (idRegimeDist D K) o
  let pe := extObsMarginalDist (idRegimeDist D K) e
  have hpo := isProbDist_extObsMarginalDist (fun s ↦ isProbDist_idRegimeDist hD hK s) o
  have hpe := isProbDist_extObsMarginalDist (fun s ↦ isProbDist_idRegimeDist hD hK s) e
  have habs := isDiscreteAbsCont_mapDist_idRegimeDist_of_hasParentChildPositivity hD hK
    (fun _ h ↦ hsig.mem_of_adj_none_some h) hpos extObsProj
  have hπ' := isActionKernelSpec_actStepCondProb (L := L) (A := A) hpe.nonneg
  have hpos_act : ∀ (j : Fin N) (z : ∀ v : SeqVar N, seqSpace L A v), 0 < actStepCondProb pe j z →
      0 < cylinderMarginal pe (histBeforeAct N j.1) z ∧
        0 < cylinderMarginal pe (histAfterAct N (j.1 + 1)) z := fun j z hz ↦ by
    have hbef : 0 < cylinderMarginal pe (histBeforeAct N j.1) z := by
      by_contra! hle
      rw [actStepCondProb_apply, le_antisymm hle (cylinderMarginal_nonneg hpe.nonneg _ _), div_zero]
        at hz
      exact lt_irrefl 0 hz
    exact ⟨hbef, ((div_pos_iff.mp (by simpa [actStepCondProb_apply] using hz)).resolve_right
      fun h ↦ absurd h.2 (not_lt_of_gt hbef)).1⟩
  have hB₀ := isBridgeDistSeq_obsBridgeDist hsig hcomp hK hspec hobs hsep
  have hgam : ∀ (m : ℕ) (z : ∀ v : SeqVar N, seqSpace L A v),
      0 < ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m), actStepCondProb pe j z →
      0 < ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m),
        idObsActionKernel (domainDigraph D) K e j z := fun m z hm ↦
    ((isActionKernelSpec_idObsActionKernel hcomp (hK.1 e) hspec hobs).prod_pos_iff m z).mpr
      fun j hj ↦ by
        have ha := (hπ'.prod_pos_iff m z).mp hm j hj
        rwa [← actStepCondProb_extObsMarginalDist_idRegimeDist_eq hcomp hK hspec hobs j
          (hpos_act j z ha).1]
  refine gRecValue_zero_eq_expectedConsequence hpo hπ'
    (fun j z _ ha ↦ habs.cylinderMarginal_pos_of_pos hpe hpo _ (hpos_act j z ha).2)
    ⟨hB₀.1, hB₀.2.1, hB₀.2.2.1, fun i z _ ↦ obsStepCondProb_obsBridgeDist_eq hcomp hK i z,
      fun j z hbz hpz ↦ ?_,
      fun j z hgz hpz ↦ hB₀.response_condProb_eq j ⟨hgz.1, hgam _ z hgz.2⟩ hpz⟩ k x
  have hbef_id : inGammaBeforeAct po (idObsActionKernel (domainDigraph D) K e) j.1 z :=
    ⟨hbz.1, hgam j.1 z hbz.2⟩
  rw [hB₀.actStepCondProb_eq j hbef_id hpz,
    actStepCondProb_extObsMarginalDist_idRegimeDist_eq hcomp hK hspec hobs j
      ((inGammaBeforeAct_idObsActionKernel_iff hsig hcomp hK hpos hspec hobs j.1 z).mp hbef_id)]
/-- Deterministic dynamic-strategy corollary for `determGRecValue`. -/
theorem determGRecValue_zero_eq_expectedConsequence_of_manipulatedID
    (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K)
    (hpos : HasParentChildPositivity (domainDigraph D) (extActSet N) K e o)
    (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e) (hobs : HasObsControlParents paE)
    {g : DynamicStrategy L A} (hker : idObsActionKernel (domainDigraph D) K e = g.actionKernel)
    (hsep : ∀ j : Fin N,
      (manipulatedID (domainDigraph D) (fun r ↦ Sum.inl (Sum.inr r))
        paO paE (j.1 + 1)).IsMoralSeparated {some (Sum.inl (Sum.inl (Fin.last N)))} {none}
        (Option.some '' extObsHistAfterAct N (j.1 + 1)))
    (k : L (Fin.last N) → ℝ) (l : ∀ i : Fin (N + 1), L i) :
    determGRecValue (extObsMarginalDist (idRegimeDist D K) o) g k 0 l =
      expectedConsequence (extObsMarginalDist (idRegimeDist D K) e) k := by
  have hD := hsig.isFounderNone.isAcyclic_of_domainDigraph hcomp.1
  have hpo := isProbDist_extObsMarginalDist (fun s ↦ isProbDist_idRegimeDist hD hK s) o
  rw [determGRecValue_zero_eq_gRecValue_zero hpo.nonneg g k l (g.traj l), ← hker]
  exact gRecValue_idObsActionKernel_zero_eq_expectedConsequence hsig hcomp hK hpos hspec hobs hsep
    k (g.traj l)
end GraphicalIdentification

/-! ### 4. Section 9 End-to-End Identification via Admissible Covariate Sequences -/
/-- Non-response observable covariates `{Sum.inl (Sum.inl i.castSucc) | i : Fin N}` (`ℒ`). -/
def extNonResponseObsSet (N : ℕ) : Set (ExtSeqVar N) :=
  {w | ∃ i : Fin N, Sum.inl (Sum.inl i.castSucc) = w}
lemma extNonResponseObsSet_def (N : ℕ) :
    extNonResponseObsSet N = {w | ∃ i : Fin N, Sum.inl (Sum.inl i.castSucc) = w} := rfl
@[simp, grind =] lemma mem_extNonResponseObsSet_iff {N : ℕ} {w : ExtSeqVar N} :
    w ∈ extNonResponseObsSet N ↔ ∃ i : Fin N, Sum.inl (Sum.inl i.castSucc) = w := .rfl
/-- Canonical sequential covariate partition `k ↦ {Sum.inl (Sum.inl k.castSucc)}` (`L_{k+1}`). -/
def stageCovariateSeq (N : ℕ) (k : Fin N) : Set (ExtSeqVar N) := {Sum.inl (Sum.inl k.castSucc)}
lemma stageCovariateSeq_def (N : ℕ) (k : Fin N) :
    stageCovariateSeq N k = {Sum.inl (Sum.inl k.castSucc)} := rfl
@[simp, grind =] lemma mem_stageCovariateSeq_iff {N : ℕ} {k : Fin N} {w : ExtSeqVar N} :
    w ∈ stageCovariateSeq N k ↔ w = Sum.inl (Sum.inl k.castSucc) := .rfl
private lemma biUnion_le_stageCovariateSeq_union_act {N : ℕ} (k : Fin N) :
    (⋃ (m : Fin N) (_ : m ≤ k), stageCovariateSeq N m) ∪
        {v | ∃ j : Fin N, j ≤ k ∧ (Sum.inl (Sum.inr j) : ExtSeqVar N) = v} =
      extObsHistAfterAct N (k.1 + 1) := by
  ext w; rcases w with (i | j) | _
  · simp only [Set.mem_union, Set.mem_iUnion, mem_stageCovariateSeq_iff, Set.mem_ofPred,
      Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false,
      inl_mem_extObsHistAfterAct_iff, inl_mem_histAfterAct_iff, Fin.le_def, Fin.ext_iff,
      Fin.val_castSucc]
    exact ⟨fun ⟨_, _, _⟩ ↦ by omega,
      fun hi ↦ ⟨⟨i.1, lt_of_lt_of_le hi k.2⟩, Nat.le_of_lt_succ hi, rfl⟩⟩
  · simp only [Set.mem_union, Set.mem_iUnion, mem_stageCovariateSeq_iff, Set.mem_ofPred,
      Sum.inl.injEq, reduceCtorEq, exists_false, false_or, Sum.inr.injEq, exists_eq_right,
      inl_mem_extObsHistAfterAct_iff, inr_mem_histAfterAct_iff, Fin.le_def]; omega
  · simp
/-- Equivalence between `IsAdmissibleCovSeq` for `stageCovariateSeq N` and stagewise
`manipulatedID` moral separation. -/
theorem isAdmissibleCovSeq_stageCovariateSeq_iff {N : ℕ} {D₀ : Digraph (ExtSeqVar N)}
    (hcomp : IsExtStageCompatible D₀) {paO paE : Fin N → Set (ExtSeqVar N)}
    (hpaE : ∀ j : Fin N, paE j ⊆ D₀.inNeighborSet (Sum.inl (Sum.inr j))) :
    IsAdmissibleCovSeq D₀ (extNonResponseObsSet N) (fun j ↦ Sum.inl (Sum.inr j)) paO paE
        (Sum.inl (Sum.inl (Fin.last N))) (stageCovariateSeq N) ↔
      ∀ k : Fin N,
        (manipulatedID D₀ (fun j ↦ Sum.inl (Sum.inr j)) paO paE (k.1 + 1)).IsMoralSeparated
          {some (Sum.inl (Sum.inl (Fin.last N)))} {none}
          (Option.some '' extObsHistAfterAct N (k.1 + 1)) := by
  rw [isAdmissibleCovSeq_iff]
  have hsub : ∀ k : Fin N, stageCovariateSeq N k ⊆ extNonResponseObsSet N := fun k _ hw ↦ by
    rw [mem_stageCovariateSeq_iff.mp hw]; exact ⟨k, rfl⟩
  have hdisj : Pairwise (Disjoint on stageCovariateSeq N) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro w hwi hwj
    rw [mem_stageCovariateSeq_iff] at hwi hwj
    exact hij (Fin.castSucc_injective N (Sum.inl.inj (Sum.inl.inj (hwi.symm.trans hwj))))
  have hnd : ∀ k j : Fin N, k ≤ j → ∀ v ∈ (⋃ (m : Fin N) (_ : m ≤ k), stageCovariateSeq N m),
      v ∈ (domainDigraph (manipulatedID D₀ (fun r ↦ Sum.inl (Sum.inr r)) paO paE 0)).nonDescendants
        (Sum.inl (Sum.inr j)) := by
    intro k j hkj v hv hreach
    obtain ⟨m, hmk, hvm⟩ := Set.mem_iUnion₂.mp hv; rw [mem_stageCovariateSeq_iff.mp hvm] at hreach
    have hle0 : domainDigraph (manipulatedID D₀ (fun r ↦ Sum.inl (Sum.inr r)) paO paE 0) ≤ D₀ := by
      intro a b hab; rw [domainDigraph_adj, manipulatedID_adj_some_some] at hab
      rcases hab with ⟨_, hab⟩ | ⟨r, rfl, ⟨hlt, _⟩ | ⟨heq, _⟩ | ⟨_, haE⟩⟩
      exacts [hab, by omega, by omega, mem_inNeighborSet_iff.mp (hpaE r haE)]
    have hrk := extStageRank_le_of_reflTransGen hcomp (ReflTransGen.mono hle0 _ _ hreach)
    simp only [extStageRank_inl_inr, extStageRank_inl_inl, Fin.val_castSucc] at hrk
    have := Fin.le_def.mp (hmk.trans hkj); omega
  refine ⟨fun ⟨_, _, _, hsep⟩ k ↦ ?_, fun hsep ↦ ⟨hsub, hdisj, hnd, fun k ↦ ?_⟩⟩
  · simpa only [Set.image_singleton, biUnion_le_stageCovariateSeq_union_act k] using hsep k
  · simpa only [Set.image_singleton, biUnion_le_stageCovariateSeq_union_act k] using hsep k
section AdmissibleIdentification
variable [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [∀ i, Fintype (U i)]
  [∀ i, Nonempty (L i)] [∀ j, Nonempty (A j)] [∀ i, Nonempty (U i)]
  {D : Digraph (Option (ExtSeqVar N))} {paO paE : Fin N → Set (ExtSeqVar N)}
  {K : S → ∀ w : ExtSeqVar N,
    (∀ z : (domainDigraph D).inNeighborSet w, extSeqSpace L A U z.1) → extSeqSpace L A U w → ℝ}
  {o e : S}
/-- **End-to-end admissible-sequence `G`-recursion identification**. -/
theorem gRecValue_idObsActionKernel_zero_eq_of_isAdmissibleCovSeq
    (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hK : IsRegimeCPTFamily D K)
    (hpos : HasParentChildPositivity (domainDigraph D) (extActSet N) K e o)
    (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e) (hobs : HasObsControlParents paE)
    (hadm : IsAdmissibleCovSeq (domainDigraph D) (extNonResponseObsSet N)
      (fun j ↦ Sum.inl (Sum.inr j)) paO paE (Sum.inl (Sum.inl (Fin.last N))) (stageCovariateSeq N))
    (k : L (Fin.last N) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    gRecValue (extObsMarginalDist (idRegimeDist D K) o)
        (idObsActionKernel (domainDigraph D) K e) k 0 x =
      expectedConsequence (extObsMarginalDist (idRegimeDist D K) e) k :=
  gRecValue_idObsActionKernel_zero_eq_expectedConsequence hsig hcomp hK hpos hspec hobs
    ((isAdmissibleCovSeq_stageCovariateSeq_iff hcomp hspec.2.1).mp hadm) k x
/-- **Canonical-admissible-sequence identification bridge**. -/
theorem gRecValue_idObsActionKernel_zero_eq_of_exists_isAdmissibleCovSeq
    (hsig : HasSigmaOnlyIntoActions D (extActSet N))
    (hcomp : IsExtStageCompatible (domainDigraph D)) (hpa : HasObsSupersetParents paO paE)
    (hact : HasAllActionsAncestral (domainDigraph D) (fun j ↦ Sum.inl (Sum.inr j)) paO paE
      (Sum.inl (Sum.inl (Fin.last N))))
    (hpaO : ∀ j : Fin N, paO j = (domainDigraph D).inNeighborSet (Sum.inl (Sum.inr j)))
    (hK : IsRegimeCPTFamily D K)
    (hpos : HasParentChildPositivity (domainDigraph D) (extActSet N) K e o)
    (hspec : HasActionParentSpec (domainDigraph D) paO paE K o e) (hobs : HasObsControlParents paE)
    (hex : ∃ Lseq : Fin N → Set (ExtSeqVar N),
      IsAdmissibleCovSeq (domainDigraph D) (extNonResponseObsSet N)
        (fun j ↦ Sum.inl (Sum.inr j)) paO paE (Sum.inl (Sum.inl (Fin.last N))) Lseq)
    (hcan : canonicalAdmissibleSeq (domainDigraph D) (extNonResponseObsSet N)
      (fun j ↦ Sum.inl (Sum.inr j)) paO paE (Sum.inl (Sum.inl (Fin.last N))) =
        stageCovariateSeq N)
    (k : L (Fin.last N) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    gRecValue (extObsMarginalDist (idRegimeDist D K) o)
        (idObsActionKernel (domainDigraph D) K e) k 0 x =
      expectedConsequence (extObsMarginalDist (idRegimeDist D K) e) k :=
  gRecValue_idObsActionKernel_zero_eq_of_isAdmissibleCovSeq hsig hcomp hK hpos hspec hobs
    (hcan ▸ isAdmissibleCovSeq_canonical_of_exists hpa hact hpaO hex) k x
end AdmissibleIdentification
end AdmissibleIdentificationAll

end Papers.arxiv_1010_3425
