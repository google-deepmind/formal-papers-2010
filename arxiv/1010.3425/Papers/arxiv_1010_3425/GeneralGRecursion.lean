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

public import Papers.arxiv_1010_3425.BridgeSequence

/-!
# General Bridge-Distribution `G`-Recursion and Deterministic `G`-Recursion

Formalization of the downward `G`-recursion value operator (`gRecValue`), Lemma 8.1, outcome
identification via bridge sequences, and deterministic
`G`-recursion (`determGRecValue`) from Sections 5.3 and 8.1 of
`arXiv:1010.3425v1` (`apd_vd_reformatted.tex`), proved under standard Lean axioms.

## Main declarations

- **Bridge value recursion and identification**: `bridgeCondValue`,
  `gRecStep`, `gRecValue`, `bridgeCondValue_last`, `bridgeCondValue_zero`,
  `bridgeCondValue_castSucc_eq_gRecStep`, `gRecValue_eq_bridgeCondValue`, `gRecValue_zero_eq`,
  `gRecValue_zero_indicator`, `gRecValue_zero_eq_expectedConsequence`,
  `IsActionKernelSpec.dependsOn_gRecStep`, `IsActionKernelSpec.dependsOn_gRecValue`.
- **Strategy-consistent trajectories and deterministic `G`-recursion**: `DynamicStrategy.traj`,
  `inGammaAfterAct_actionKernel_traj_iff`, `determGRecStep`, `determGRecValue`,
  `determGRecValue_eq_gRecValue`, `determGRecValue_zero_eq_gRecValue_zero`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:moregen}`, `\label{lem:induction}`: `bridgeCondValue`, `gRecStep`,
  `gRecValue`, `bridgeCondValue_castSucc_eq_gRecStep`, `gRecValue_eq_bridgeCondValue`,
  `gRecValue_zero_eq`, `gRecValue_zero_eq_expectedConsequence`.
- `\label{eq:determstandrecur}`: `DynamicStrategy.traj`, `determGRecStep`, `determGRecValue`,
  `determGRecValue_eq_gRecValue`, `determGRecValue_zero_eq_gRecValue_zero`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph ProbabilityTheory
open scoped BigOperators

section GeneralGRecursion
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
section WithFiniteCoords
variable [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
private lemma condConsequence_last_eq_sum_insert
    (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (k : L (Fin.last N) → ℝ)
    {H : Set (SeqVar N)} (hH : Sum.inl (Fin.last N) ∉ H)
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    condConsequence q (fun z ↦ k (z (Sum.inl (Fin.last N)))) H x =
      ∑ y : L (Fin.last N),
        (cylinderMarginal q (insert (Sum.inl (Fin.last N)) H)
            (Function.update x (Sum.inl (Fin.last N)) y) /
          cylinderMarginal q H (Function.update x (Sum.inl (Fin.last N)) y)) * k y := by
  classical
  rw [condConsequence_apply, ← sum_update_cylinderMarginal_insert _ hH x, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  set xy := Function.update x (Sum.inl (Fin.last N)) y
  have hden : cylinderMarginal q H x = cylinderMarginal q H xy :=
    (dependsOn_cylinderMarginal q H (update_eq_on_of_notMem hH x y)).symm
  have hnum : cylinderMarginal (fun z ↦ q z * k (z (Sum.inl (Fin.last N))))
      (insert (Sum.inl (Fin.last N)) H) xy =
      cylinderMarginal q (insert (Sum.inl (Fin.last N)) H) xy * k y := by
    rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with hz
    · have hzy : z (Sum.inl (Fin.last N)) = y := by
        simpa [xy] using hz (Sum.inl (Fin.last N)) (Set.mem_insert _ _)
      rw [hzy]
    · simp
  rw [hden, hnum, mul_div_right_comm]
/-- Intermediate bridge conditional value function
`f(l̄_m, ā_m) = γ(l̄_m, ā_m) * E_{pSeq m}{k(Y) | (l̄_m, ā_m)}`. -/
noncomputable def bridgeCondValue (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (pSeq : Fin (N + 1) → (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (k : L (Fin.last N) → ℝ) (m : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v) : ℝ :=
  gammaAfterAct po πe m.1 x *
    condConsequence (pSeq m) (fun z ↦ k (z (Sum.inl (Fin.last N)))) (histAfterAct N m.1) x
/-- Definitional unfolding of `bridgeCondValue`. -/
lemma bridgeCondValue_def (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (pSeq : Fin (N + 1) → (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (k : L (Fin.last N) → ℝ) (m : Fin (N + 1)) :
    bridgeCondValue po πe pSeq k m = fun x ↦ gammaAfterAct po πe m.1 x *
      condConsequence (pSeq m) (fun z ↦ k (z (Sum.inl (Fin.last N)))) (histAfterAct N m.1) x := rfl
@[simp, grind =] lemma bridgeCondValue_apply (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (pSeq : Fin (N + 1) → (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (k : L (Fin.last N) → ℝ) (m : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v) :
    bridgeCondValue po πe pSeq k m x = gammaAfterAct po πe m.1 x *
      condConsequence (pSeq m) (fun z ↦ k (z (Sum.inl (Fin.last N)))) (histAfterAct N m.1) x := rfl
/-- Single backward `G`-recursion operator combining the observational covariate kernel
`obsStepCondProb po j.castSucc` and the interventional action kernel `πe j`. -/
noncomputable def gRecStep (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (j : Fin N) (fNext : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (x : ∀ v : SeqVar N, seqSpace L A v) : ℝ :=
  ∑ l : L j.castSucc, ∑ a : A j,
    obsStepCondProb po j.castSucc (Function.update x (Sum.inl j.castSucc) l) *
      πe j (Function.update (Function.update x (Sum.inl j.castSucc) l) (Sum.inr j) a) *
      fNext (Function.update (Function.update x (Sum.inl j.castSucc) l) (Sum.inr j) a)
/-- Definitional unfolding of `gRecStep`. -/
lemma gRecStep_def (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (j : Fin N) (fNext : (∀ v : SeqVar N, seqSpace L A v) → ℝ) :
    gRecStep po πe j fNext = fun x ↦ ∑ l : L j.castSucc, ∑ a : A j,
      obsStepCondProb po j.castSucc (Function.update x (Sum.inl j.castSucc) l) *
        πe j (Function.update (Function.update x (Sum.inl j.castSucc) l) (Sum.inr j) a) *
        fNext (Function.update (Function.update x (Sum.inl j.castSucc) l) (Sum.inr j) a) := rfl
@[simp, grind =] lemma gRecStep_apply (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (j : Fin N) (fNext : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    gRecStep po πe j fNext x = ∑ l : L j.castSucc, ∑ a : A j,
      obsStepCondProb po j.castSucc (Function.update x (Sum.inl j.castSucc) l) *
        πe j (Function.update (Function.update x (Sum.inl j.castSucc) l) (Sum.inr j) a) *
        fNext (Function.update (Function.update x (Sum.inl j.castSucc) l) (Sum.inr j) a) := rfl
/-- Observable `G`-recursion value function defined downward from `Fin.last N` (where it equals the
observational conditional consequence gated by `gammaAfterAct po πe N`) via `gRecStep po πe`. -/
noncomputable def gRecValue (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (k : L (Fin.last N) → ℝ) (m : Fin (N + 1)) : (∀ v : SeqVar N, seqSpace L A v) → ℝ :=
  Fin.reverseInduction
    (fun x ↦ gammaAfterAct po πe N x *
      condConsequence po (fun z ↦ k (z (Sum.inl (Fin.last N)))) (histAfterAct N N) x)
    (fun j fNext ↦ gRecStep po πe j fNext) m
/-- Definitional unfolding of `gRecValue`. -/
lemma gRecValue_def (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (k : L (Fin.last N) → ℝ) (m : Fin (N + 1)) :
    gRecValue po πe k m = Fin.reverseInduction
      (fun x ↦ gammaAfterAct po πe N x *
        condConsequence po (fun z ↦ k (z (Sum.inl (Fin.last N)))) (histAfterAct N N) x)
      (fun j fNext ↦ gRecStep po πe j fNext) m := rfl
@[simp, grind =] theorem gRecValue_last (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) (k : L (Fin.last N) → ℝ) :
    gRecValue po πe k (Fin.last N) = fun x ↦ gammaAfterAct po πe N x *
      condConsequence po (fun z ↦ k (z (Sum.inl (Fin.last N)))) (histAfterAct N N) x := by
  dsimp only [gRecValue]; exact Fin.reverseInduction_last
@[simp, grind =] theorem gRecValue_castSucc (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) (k : L (Fin.last N) → ℝ) (j : Fin N) :
    gRecValue po πe k j.castSucc = gRecStep po πe j (gRecValue po πe k j.succ) := by
  dsimp only [gRecValue]; exact Fin.reverseInduction_castSucc j
private lemma pos_num_of_div_pos {a b : ℝ} (hab : 0 < a / b) (hb : 0 < b) : 0 < a :=
  ((div_pos_iff.mp hab).resolve_right fun h ↦ absurd h.2 (not_lt_of_gt hb)).1
section BridgeIdentification
variable {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
  {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ}
  {pyE : L (Fin.last N) → ℝ}
  {pSeq : Fin (N + 1) → (∀ v : SeqVar N, seqSpace L A v) → ℝ}
/-- Terminal stage boundary identity: `bridgeCondValue` at `Fin.last N` coincides with the
observational conditional consequence gated by `gammaAfterAct po πe N`. -/
theorem bridgeCondValue_last (hπ : IsActionKernelSpec πe) (hB : IsBridgeDistSeq po πe pyE pSeq)
    (k : L (Fin.last N) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    bridgeCondValue po πe pSeq k (Fin.last N) x =
      gammaAfterAct po πe N x *
        condConsequence po (fun z ↦ k (z (Sum.inl (Fin.last N)))) (histAfterAct N N) x := by
  rw [bridgeCondValue_apply, Fin.val_last]
  by_cases hγ : inGammaAfterAct po πe N x
  · have hlast_not : Sum.inl (Fin.last N) ∉ histAfterAct N N := by simp
    rw [gammaAfterAct_of_inGammaAfterAct hγ, one_mul, one_mul,
      condConsequence_last_eq_sum_insert _ k hlast_not x,
      condConsequence_last_eq_sum_insert _ k hlast_not x]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    set xy := Function.update x (Sum.inl (Fin.last N)) y
    have hγy : inGammaAfterAct po πe (Fin.last N).1 xy := by
      rw [Fin.val_last]
      exact (hπ.inGammaAfterAct_congr (update_eq_on_of_notMem hlast_not x y)).mpr hγ
    have hins : insert (Sum.inl (Fin.last N)) (histAfterAct N N) = histBeforeAct N N := by
      simpa [Fin.val_last] using insert_inl_histAfterAct (Fin.last N)
    have hobs := hB.obsStepCondProb_eq (Fin.last N) hγy
    simp only [obsStepCondProb_apply, Fin.val_last] at hobs
    rw [hins, hobs]
  · rw [gammaAfterAct_of_not_inGammaAfterAct hγ, zero_mul, zero_mul]
/-- Initial stage boundary identity: `bridgeCondValue` at stage `0` equals the expectation
`∑ y, pyE y * k y` under the target interventional outcome distribution `pyE`. -/
theorem bridgeCondValue_zero (hpo : IsProbDist po) (hB : IsBridgeDistSeq po πe pyE pSeq)
    (k : L (Fin.last N) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    bridgeCondValue po πe pSeq k 0 x = ∑ y : L (Fin.last N), pyE y * k y := by
  rw [bridgeCondValue_apply, Fin.val_zero,
    gammaAfterAct_of_inGammaAfterAct (inGammaAfterAct_zero hpo πe x), one_mul, histAfterAct_zero,
    condConsequence_empty_eq_expectedConsequence (hB.isProbDist 0) k x,
    expectedConsequence_eq_sum_mapDist, hB.mapDist_zero]
/-- **General `G`-recursion induction step**: under `IsProbDist po`, `IsActionKernelSpec πe`,
`HasStepActionPositivity po πe`, and `IsBridgeDistSeq po πe pyE pSeq`, `bridgeCondValue` satisfies
`bridgeCondValue po πe pSeq k j.castSucc = gRecStep po πe j (bridgeCondValue po πe pSeq k j.succ)`.
-/
theorem bridgeCondValue_castSucc_eq_gRecStep (hpo : IsProbDist po) (hπ : IsActionKernelSpec πe)
    (hpos : HasStepActionPositivity po πe) (hB : IsBridgeDistSeq po πe pyE pSeq)
    (k : L (Fin.last N) → ℝ) (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v) :
    bridgeCondValue po πe pSeq k j.castSucc x =
      gRecStep po πe j (bridgeCondValue po πe pSeq k j.succ) x := by
  by_cases hγ : inGammaAfterAct po πe j.1 x
  · rw [bridgeCondValue_apply, Fin.val_castSucc, gammaAfterAct_of_inGammaAfterAct hγ, one_mul]
    have hq_nn := (hB.isProbDist j.castSucc).nonneg
    have hobs_step := condConsequence_histAfterAct_eq_sum_obs hq_nn
      (fun z ↦ k (z (Sum.inl (Fin.last N)))) j.castSucc x
    rw [Fin.val_castSucc] at hobs_step
    rw [hobs_step, gRecStep_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    set xl := Function.update x (Sum.inl j.castSucc) l
    rw [condConsequence_histBeforeAct_eq_sum_act hq_nn
      (fun z ↦ k (z (Sum.inl (Fin.last N)))) j xl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    set xla := Function.update xl (Sum.inr j) a
    rw [← mul_assoc]
    have hnot_inl : Sum.inl j.castSucc ∉ histAfterAct N j.1 := by simp
    have hγ_xl : inGammaAfterAct po πe j.1 xl :=
      (hπ.inGammaAfterAct_congr (update_eq_on_of_notMem hnot_inl x l)).mpr hγ
    have hTl : obsStepCondProb (pSeq j.castSucc) j.castSucc xl = obsStepCondProb po j.castSucc xl :=
      hB.obsStepCondProb_eq j.castSucc (by simpa [Fin.val_castSucc] using hγ_xl)
    rw [hTl]
    by_cases hTl0 : obsStepCondProb po j.castSucc xl = 0
    · rw [hTl0, zero_mul, zero_mul, zero_mul, zero_mul]
    · have hTl_pos : 0 < obsStepCondProb po j.castSucc xl :=
        lt_of_le_of_ne (obsStepCondProb_nonneg hpo.nonneg j.castSucc xl) (Ne.symm hTl0)
      have hxla_bef := update_eq_on_of_notMem (inr_notMem_histBeforeAct j) xl a
      have hpo_bef_pos : 0 < cylinderMarginal po (histBeforeAct N j.1) xl :=
        pos_num_of_div_pos (by simpa [obsStepCondProb_apply, Fin.val_castSucc] using hTl_pos)
          hγ_xl.1
      have hb_xla : inGammaBeforeAct po πe j.1 xla :=
        (hπ.inGammaBeforeAct_congr hxla_bef).mpr ⟨hpo_bef_pos, hγ_xl.2⟩
      have hpq_after_pos : 0 < cylinderMarginal (pSeq j.castSucc) (histAfterAct N j.1) xl := by
        simpa [Fin.val_castSucc] using (hB.pos_histAfterAct_iff j.castSucc xl).mpr hγ_xl.1
      have hq_pos : 0 < obsStepCondProb (pSeq j.castSucc) j.castSucc xl := by rwa [hTl]
      have hpq_bef_xl : 0 < cylinderMarginal (pSeq j.castSucc) (histBeforeAct N j.1) xl :=
        pos_num_of_div_pos (by simpa [obsStepCondProb_apply, Fin.val_castSucc] using hq_pos)
          hpq_after_pos
      have hpq_bef_xla : 0 < cylinderMarginal (pSeq j.castSucc) (histBeforeAct N j.1) xla := by
        rwa [dependsOn_cylinderMarginal (pSeq j.castSucc) (histBeforeAct N j.1) hxla_bef]
      have hTa : actStepCondProb (pSeq j.castSucc) j xla = πe j xla :=
        hB.actStepCondProb_eq j hb_xla hpq_bef_xla
      rw [hTa]
      by_cases hTa0 : πe j xla = 0
      · rw [hTa0, mul_zero, zero_mul, zero_mul]
      · have hTa_pos : 0 < πe j xla := lt_of_le_of_ne (hπ.nonneg j xla) (Ne.symm hTa0)
        have hγ_succ : inGammaAfterAct po πe (j.1 + 1) xla :=
          hpos.inGammaAfterAct_succ hπ hb_xla hTa_pos
        have ha_pos : 0 < actStepCondProb (pSeq j.castSucc) j xla := by rwa [hTa]
        have hpq_succ : 0 < cylinderMarginal (pSeq j.castSucc) (histAfterAct N (j.1 + 1)) xla :=
          pos_num_of_div_pos (by simpa [actStepCondProb_apply] using ha_pos) hpq_bef_xla
        have hlast_not : Sum.inl (Fin.last N) ∉ histAfterAct N (j.1 + 1) := by
          simp only [inl_mem_histAfterAct_iff, Fin.val_last]; omega
        have hTy : condConsequence (pSeq j.castSucc)
              (fun z ↦ k (z (Sum.inl (Fin.last N)))) (histAfterAct N (j.1 + 1)) xla =
            condConsequence (pSeq j.succ)
              (fun z ↦ k (z (Sum.inl (Fin.last N)))) (histAfterAct N (j.1 + 1)) xla := by
          rw [condConsequence_last_eq_sum_insert _ k hlast_not xla,
            condConsequence_last_eq_sum_insert _ k hlast_not xla]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hxy_ag := update_eq_on_of_notMem hlast_not xla y
          have hγ_y : inGammaAfterAct po πe (j.1 + 1)
              (Function.update xla (Sum.inl (Fin.last N)) y) :=
            (hπ.inGammaAfterAct_congr hxy_ag).mpr hγ_succ
          have hpq_y : 0 < cylinderMarginal (pSeq j.castSucc) (histAfterAct N (j.1 + 1))
              (Function.update xla (Sum.inl (Fin.last N)) y) := by
            rwa [dependsOn_cylinderMarginal _ _ hxy_ag]
          rw [hB.response_condProb_eq j hγ_y hpq_y]
        rw [hTy, bridgeCondValue_apply, Fin.val_succ, gammaAfterAct_of_inGammaAfterAct hγ_succ,
          one_mul]
  · rw [bridgeCondValue_apply, Fin.val_castSucc, gammaAfterAct_of_not_inGammaAfterAct hγ,
      zero_mul, gRecStep_apply]
    symm; refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    set xla := Function.update (Function.update x (Sum.inl j.castSucc) l) (Sum.inr j) a
    have hxla_ag : ∀ v ∈ histAfterAct N j.1, xla v = x v := fun v hv ↦
      (update_eq_on_of_notMem (by simp : Sum.inr j ∉ histAfterAct N j.1) _ a v hv).trans
        (update_eq_on_of_notMem (by simp : Sum.inl j.castSucc ∉ histAfterAct N j.1) x l v hv)
    have hnot_j : ¬ inGammaAfterAct po πe j.1 xla :=
      mt (hπ.inGammaAfterAct_congr hxla_ag).mp hγ
    have hnot_succ : ¬ inGammaAfterAct po πe (j.1 + 1) xla :=
      not_inGammaAfterAct_mono hpo.nonneg hπ (Nat.le_succ j.1) hnot_j
    rw [bridgeCondValue_apply, Fin.val_succ, gammaAfterAct_of_not_inGammaAfterAct hnot_succ,
      zero_mul, mul_zero]
/-- Global `G`-recursion bridge equivalence: at every stage `m : Fin (N + 1)`, the observable
`G`-recursion value function `gRecValue po πe k m` equals `bridgeCondValue po πe pSeq k m`. -/
theorem gRecValue_eq_bridgeCondValue (hpo : IsProbDist po) (hπ : IsActionKernelSpec πe)
    (hpos : HasStepActionPositivity po πe) (hB : IsBridgeDistSeq po πe pyE pSeq)
    (k : L (Fin.last N) → ℝ) (m : Fin (N + 1)) :
    gRecValue po πe k m = bridgeCondValue po πe pSeq k m := by
  induction m using Fin.reverseInduction with
  | last => funext x; rw [gRecValue_last, bridgeCondValue_last hπ hB k x]
  | cast j ih =>
    funext x
    rw [gRecValue_castSucc, ih, bridgeCondValue_castSucc_eq_gRecStep hpo hπ hpos hB k j x]
/-- **Main `G`-recursion identification theorem**: under `IsProbDist po`, `IsActionKernelSpec πe`,
`HasStepActionPositivity po πe`, and `IsBridgeDistSeq po πe pyE pSeq`, evaluating
`gRecValue po πe k` at stage `0` identifies `∑ y, pyE y * k y` from `po` and `πe`. -/
theorem gRecValue_zero_eq (hpo : IsProbDist po) (hπ : IsActionKernelSpec πe)
    (hpos : HasStepActionPositivity po πe) (hB : IsBridgeDistSeq po πe pyE pSeq)
    (k : L (Fin.last N) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    gRecValue po πe k 0 x = ∑ y : L (Fin.last N), pyE y * k y := by
  rw [gRecValue_eq_bridgeCondValue hpo hπ hpos hB k 0, bridgeCondValue_zero hpo hB k x]
/-- Point-mass indicator specialization of `gRecValue_zero_eq`: choosing `k` to be the indicator of
`y₀ : L (Fin.last N)` recovers the interventional outcome probability `pyE y₀`. -/
theorem gRecValue_zero_indicator [DecidableEq (L (Fin.last N))]
    (hpo : IsProbDist po) (hπ : IsActionKernelSpec πe)
    (hpos : HasStepActionPositivity po πe) (hB : IsBridgeDistSeq po πe pyE pSeq)
    (y₀ : L (Fin.last N)) (x : ∀ v : SeqVar N, seqSpace L A v) :
    gRecValue po πe (fun y ↦ if y = y₀ then (1 : ℝ) else 0) 0 x = pyE y₀ := by
  rw [gRecValue_zero_eq hpo hπ hpos hB _ x]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
end BridgeIdentification
/-- Specialization of `gRecValue_zero_eq` when `pyE` is the terminal outcome marginal of an
interventional regime distribution `pe`: `gRecValue po πe k 0 x = expectedConsequence pe k`. -/
theorem gRecValue_zero_eq_expectedConsequence
    {po pe : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    {pSeq : Fin (N + 1) → (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hpo : IsProbDist po) (hπ : IsActionKernelSpec πe)
    (hpos : HasStepActionPositivity po πe)
    (hB : IsBridgeDistSeq po πe
      (mapDist (fun z : ∀ v : SeqVar N, seqSpace L A v ↦ z (Sum.inl (Fin.last N))) pe) pSeq)
    (k : L (Fin.last N) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    gRecValue po πe k 0 x = expectedConsequence pe k :=
  (gRecValue_zero_eq hpo hπ hpos hB k x).trans (expectedConsequence_eq_sum_mapDist pe k).symm

/-- Prefix-dependence of `gRecStep po πe j fNext` on `histAfterAct N j.1` when `πe` satisfies
`IsActionKernelSpec` and `fNext` depends only on `histAfterAct N (j.1 + 1)`. -/
theorem IsActionKernelSpec.dependsOn_gRecStep (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hπ : IsActionKernelSpec πe) (j : Fin N)
    {fNext : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hf : DependsOn fNext (histAfterAct N (j.1 + 1))) :
    DependsOn (gRecStep po πe j fNext) (histAfterAct N j.1) := fun x₁ x₂ hxy ↦ by
  rw [gRecStep_apply, gRecStep_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  let vl : seqSpace L A (Sum.inl j.castSucc) := l
  let va : seqSpace L A (Sum.inr j) := a
  have hbef : ∀ v ∈ histBeforeAct N j.1,
      Function.update x₁ (Sum.inl j.castSucc) vl v =
        Function.update x₂ (Sum.inl j.castSucc) vl v := fun v hv ↦ by
    by_cases heq : v = Sum.inl j.castSucc
    · subst heq; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne heq, Function.update_of_ne heq]
      have hv' : v ∈ insert (Sum.inl j.castSucc) (histAfterAct N j.castSucc.1) := by
        rwa [insert_inl_histAfterAct, Fin.val_castSucc]
      exact hxy v ((Set.mem_insert_iff.mp hv').resolve_left heq)
  have haft : ∀ v ∈ histAfterAct N (j.1 + 1),
      Function.update (Function.update x₁ (Sum.inl j.castSucc) vl) (Sum.inr j) va v =
        Function.update (Function.update x₂ (Sum.inl j.castSucc) vl) (Sum.inr j) va v :=
    fun v hv ↦ by
      by_cases heq : v = Sum.inr j
      · subst heq; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne heq, Function.update_of_ne heq]
        have hv' : v ∈ insert (Sum.inr j) (histBeforeAct N j.1) := by
          rwa [insert_inr_histBeforeAct]
        exact hbef v ((Set.mem_insert_iff.mp hv').resolve_left heq)
  have hobs := dependsOn_obsStepCondProb po j.castSucc
    (show ∀ v ∈ histBeforeAct N j.castSucc.1,
      Function.update x₁ (Sum.inl j.castSucc) vl v =
        Function.update x₂ (Sum.inl j.castSucc) vl v by simpa [Fin.val_castSucc] using hbef)
  change obsStepCondProb po j.castSucc (Function.update x₁ (Sum.inl j.castSucc) vl) *
      πe j (Function.update (Function.update x₁ (Sum.inl j.castSucc) vl) (Sum.inr j) va) *
      fNext (Function.update (Function.update x₁ (Sum.inl j.castSucc) vl) (Sum.inr j) va) =
    obsStepCondProb po j.castSucc (Function.update x₂ (Sum.inl j.castSucc) vl) *
      πe j (Function.update (Function.update x₂ (Sum.inl j.castSucc) vl) (Sum.inr j) va) *
      fNext (Function.update (Function.update x₂ (Sum.inl j.castSucc) vl) (Sum.inr j) va)
  rw [hobs, hπ.dependsOn j haft, hf haft]
/-- Under `IsActionKernelSpec πe`, the stage-`m` observable `G`-recursion value function
`gRecValue po πe k m` depends only on coordinates in `histAfterAct N m.1`. -/
theorem IsActionKernelSpec.dependsOn_gRecValue (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hπ : IsActionKernelSpec πe)
    (k : L (Fin.last N) → ℝ) (m : Fin (N + 1)) :
    DependsOn (gRecValue po πe k m) (histAfterAct N m.1) := by
  induction m using Fin.reverseInduction with
  | last =>
    intro x₁ x₂ hxy; rw [Fin.val_last] at hxy; rw [gRecValue_last]; dsimp only
    rw [hπ.dependsOn_gammaAfterAct po N hxy,
      dependsOn_condConsequence po (fun z ↦ k (z (Sum.inl (Fin.last N)))) (histAfterAct N N) hxy]
  | cast j ih =>
    rw [gRecValue_castSucc, Fin.val_castSucc]
    exact hπ.dependsOn_gRecStep po j (by simpa [Fin.val_succ] using ih)
end WithFiniteCoords
/-! ### 5. Strategy-Consistent Trajectories and Deterministic `G`-Recursion -/
/-- Full sequential trajectory on `SeqVar N` induced by an observation sequence `l` and a
non-randomized strategy `g : DynamicStrategy L A`, pairing `l` with `g.inducedActions l`. -/
def DynamicStrategy.traj (g : DynamicStrategy L A) (l : ∀ i : Fin (N + 1), L i) :
    ∀ v : SeqVar N, seqSpace L A v := (seqPiEquiv L A).symm (l, g.inducedActions l)
lemma DynamicStrategy.traj_def (g : DynamicStrategy L A) (l : ∀ i : Fin (N + 1), L i) :
    g.traj l = (seqPiEquiv L A).symm (l, g.inducedActions l) := rfl
@[simp, grind =] lemma DynamicStrategy.traj_inl (g : DynamicStrategy L A)
    (l : ∀ i : Fin (N + 1), L i) (i : Fin (N + 1)) : g.traj l (Sum.inl i) = l i := rfl
@[simp, grind =] lemma DynamicStrategy.traj_inr (g : DynamicStrategy L A)
    (l : ∀ i : Fin (N + 1), L i) (j : Fin N) : g.traj l (Sum.inr j) = g.act j l := rfl
/-- Along `g.traj l`, the degenerate action kernel `g.actionKernel j` evaluates to `1`. -/
@[simp, grind =] theorem DynamicStrategy.actionKernel_traj (g : DynamicStrategy L A)
    (l : ∀ i : Fin (N + 1), L i) (j : Fin N) : g.actionKernel j (g.traj l) = 1 := by
  classical simp [DynamicStrategy.actionKernel_apply]
/-- Prefix congruence of `DynamicStrategy.traj` on `histAfterAct N m`. -/
theorem DynamicStrategy.traj_eq_on_histAfterAct (g : DynamicStrategy L A)
    {l₁ l₂ : ∀ i : Fin (N + 1), L i} {m : ℕ}
    (hl : ∀ i : Fin (N + 1), i.1 < m → l₁ i = l₂ i) :
    ∀ v ∈ histAfterAct N m, g.traj l₁ v = g.traj l₂ v := fun v hv ↦ by
  cases v with
  | inl i => exact hl i (inl_mem_histAfterAct_iff.mp hv)
  | inr j =>
    exact g.dependsOn_prefix j fun i hi ↦ hl i (lt_of_le_of_lt hi (inr_mem_histAfterAct_iff.mp hv))
section DeterministicGRecursion
variable [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
/-- Along `g.traj l`, `inGammaAfterAct po g.actionKernel m` holds iff the observational marginal on
`histAfterAct N m` is strictly positive. -/
theorem inGammaAfterAct_actionKernel_traj_iff
    (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (g : DynamicStrategy L A) (m : ℕ)
    (l : ∀ i : Fin (N + 1), L i) :
    inGammaAfterAct po g.actionKernel m (g.traj l) ↔
      0 < cylinderMarginal po (histAfterAct N m) (g.traj l) := by simp [inGammaAfterAct_iff]
/-- Single backward step of deterministic `G`-recursion on
observation histories `l`. -/
noncomputable def determGRecStep (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (j : Fin N) (fNext : (∀ i : Fin (N + 1), L i) → ℝ)
    (l : ∀ i : Fin (N + 1), L i) : ℝ :=
  ∑ l' : L j.castSucc,
    obsStepCondProb po j.castSucc (g.traj (Function.update l j.castSucc l')) *
      fNext (Function.update l j.castSucc l')
lemma determGRecStep_def (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (j : Fin N) (fNext : (∀ i : Fin (N + 1), L i) → ℝ) :
    determGRecStep po g j fNext = fun l ↦ ∑ l' : L j.castSucc,
      obsStepCondProb po j.castSucc (g.traj (Function.update l j.castSucc l')) *
        fNext (Function.update l j.castSucc l') := rfl
@[simp, grind =] lemma determGRecStep_apply (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (j : Fin N) (fNext : (∀ i : Fin (N + 1), L i) → ℝ)
    (l : ∀ i : Fin (N + 1), L i) :
    determGRecStep po g j fNext l = ∑ l' : L j.castSucc,
      obsStepCondProb po j.castSucc (g.traj (Function.update l j.castSucc l')) *
        fNext (Function.update l j.castSucc l') := rfl
/-- Deterministic `G`-recursion value function defined on
observation trajectories `l : ∀ i : Fin (N + 1), L i` downward from `Fin.last N`. -/
noncomputable def determGRecValue (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (k : L (Fin.last N) → ℝ) (m : Fin (N + 1)) :
    (∀ i : Fin (N + 1), L i) → ℝ :=
  Fin.reverseInduction
    (fun l ↦ condConsequence po (fun z ↦ k (z (Sum.inl (Fin.last N))))
      (histAfterAct N N) (g.traj l))
    (fun j fNext ↦ determGRecStep po g j fNext) m
lemma determGRecValue_def (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (k : L (Fin.last N) → ℝ) (m : Fin (N + 1)) :
    determGRecValue po g k m = Fin.reverseInduction
      (fun l ↦ condConsequence po (fun z ↦ k (z (Sum.inl (Fin.last N))))
        (histAfterAct N N) (g.traj l))
      (fun j fNext ↦ determGRecStep po g j fNext) m := rfl
@[simp, grind =] theorem determGRecValue_last (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (k : L (Fin.last N) → ℝ) :
    determGRecValue po g k (Fin.last N) = fun l ↦
      condConsequence po (fun z ↦ k (z (Sum.inl (Fin.last N))))
        (histAfterAct N N) (g.traj l) := by
  dsimp only [determGRecValue]; exact Fin.reverseInduction_last
@[simp, grind =] theorem determGRecValue_castSucc (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (g : DynamicStrategy L A) (k : L (Fin.last N) → ℝ) (j : Fin N) :
    determGRecValue po g k j.castSucc =
      determGRecStep po g j (determGRecValue po g k j.succ) := by
  dsimp only [determGRecValue]; exact Fin.reverseInduction_castSucc j
/-- Stage-wise equivalence between `determGRecValue po g k m l` and the general `G`-recursion value
`gRecValue po g.actionKernel k m (g.traj l)` for any pointwise nonnegative `po`. -/
theorem determGRecValue_eq_gRecValue {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hpo : ∀ z, 0 ≤ po z) (g : DynamicStrategy L A) (k : L (Fin.last N) → ℝ)
    (m : Fin (N + 1)) (l : ∀ i : Fin (N + 1), L i) :
    determGRecValue po g k m l = gRecValue po g.actionKernel k m (g.traj l) := by
  induction m using Fin.reverseInduction generalizing l with
  | last =>
    rw [determGRecValue_last, gRecValue_last]; dsimp only
    by_cases hpos : 0 < cylinderMarginal po (histAfterAct N N) (g.traj l)
    · rw [gammaAfterAct_of_inGammaAfterAct
        ((inGammaAfterAct_actionKernel_traj_iff po g N l).mpr hpos), one_mul]
    · rw [condConsequence_of_marginal_eq_zero _
        (le_antisymm (le_of_not_gt hpos) (cylinderMarginal_nonneg hpo _ _)), mul_zero]
  | cast j ih =>
    classical
    rw [determGRecValue_castSucc, determGRecStep_apply, gRecValue_castSucc, gRecStep_apply]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    set lu := Function.update l j.castSucc l'
    let vl' : seqSpace L A (Sum.inl j.castSucc) := l'
    set xl := Function.update (g.traj l) (Sum.inl j.castSucc) vl'
    let a₀ : A j := g.act j lu
    let va₀ : seqSpace L A (Sum.inr j) := a₀
    have hxl_bef : ∀ v ∈ histBeforeAct N j.1, xl v = g.traj lu v := fun v hv ↦ by
      cases v with
      | inl i =>
        by_cases hi : i = j.castSucc
        · subst hi
          exact (Function.update_self (Sum.inl j.castSucc) vl' (g.traj l)).trans
            (Function.update_self j.castSucc l' l).symm
        · have hne : (Sum.inl i : SeqVar N) ≠ Sum.inl j.castSucc := fun h ↦ hi (Sum.inl.inj h)
          exact (Function.update_of_ne hne vl' (g.traj l)).trans
            (Function.update_of_ne hi l' l).symm
      | inr r =>
        have hr : r.1 < j.1 := inr_mem_histBeforeAct_iff.mp hv
        have hne : (Sum.inr r : SeqVar N) ≠ Sum.inl j.castSucc := Sum.inr_ne_inl
        rw [show xl (Sum.inr r) = g.traj l (Sum.inr r) from Function.update_of_ne hne vl' _]
        refine g.dependsOn_prefix r fun i hi ↦ ?_
        have hij : i ≠ j.castSucc := fun h ↦ by subst h; simp at hi; omega
        exact (Function.update_of_ne hij l' l).symm
    have hobs : obsStepCondProb po j.castSucc (g.traj lu) = obsStepCondProb po j.castSucc xl :=
      dependsOn_obsStepCondProb po j.castSucc fun v hv ↦
        (hxl_bef v (by simpa [Fin.val_castSucc] using hv)).symm
    have hxla_act : ∀ a : A j,
        g.act j (fun i ↦ Function.update xl (Sum.inr j) (show seqSpace L A (Sum.inr j) from a)
          (Sum.inl i)) = a₀ := fun a ↦
      g.dependsOn_prefix j fun i hi ↦
        (Function.update_of_ne Sum.inl_ne_inr _ xl).trans
          (hxl_bef (Sum.inl i) (inl_mem_histBeforeAct_iff.mpr hi))
    rw [Finset.sum_eq_single a₀]
    · have hker : g.actionKernel j (Function.update xl (Sum.inr j) va₀) = 1 := by
        rw [DynamicStrategy.actionKernel_apply, hxla_act a₀]
        exact ite_eq_left ((Function.update_self (Sum.inr j) va₀ xl).symm)
      have hxla_aft : ∀ v ∈ histAfterAct N (j.1 + 1),
          Function.update xl (Sum.inr j) va₀ v = g.traj lu v := fun v hv ↦ by
        by_cases heq : v = Sum.inr j
        · subst heq; exact Function.update_self (Sum.inr j) va₀ xl
        · rw [Function.update_of_ne heq]
          have hv' : v ∈ insert (Sum.inr j) (histBeforeAct N j.1) := by
            rwa [insert_inr_histBeforeAct]
          exact hxl_bef v ((Set.mem_insert_iff.mp hv').resolve_left heq)
      have hval_eq : gRecValue po g.actionKernel k j.succ (Function.update xl (Sum.inr j) va₀) =
          gRecValue po g.actionKernel k j.succ (g.traj lu) :=
        (isActionKernelSpec_actionKernel g).dependsOn_gRecValue po k j.succ
          (by simpa [Fin.val_succ] using hxla_aft)
      change obsStepCondProb po j.castSucc (g.traj lu) * determGRecValue po g k j.succ lu =
        obsStepCondProb po j.castSucc xl *
          g.actionKernel j (Function.update xl (Sum.inr j) va₀) *
          gRecValue po g.actionKernel k j.succ (Function.update xl (Sum.inr j) va₀)
      rw [hobs, hker, mul_one, hval_eq, ih lu]
    · intro a _ hne
      let va : seqSpace L A (Sum.inr j) := a
      have hker0 : g.actionKernel j (Function.update xl (Sum.inr j) va) = 0 := by
        rw [DynamicStrategy.actionKernel_apply, hxla_act a]
        exact ite_eq_right fun h ↦ hne ((Function.update_self (Sum.inr j) va xl).symm.trans h.symm)
      change obsStepCondProb po j.castSucc xl *
          g.actionKernel j (Function.update xl (Sum.inr j) va) * _ = 0
      rw [hker0, mul_zero, zero_mul]
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
/-- At stage `0`, `determGRecValue po g k 0 l` agrees with `gRecValue po g.actionKernel k 0 x`
for any trajectory `x` and observation sequence `l`. -/
theorem determGRecValue_zero_eq_gRecValue_zero {po : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hpo : ∀ z, 0 ≤ po z) (g : DynamicStrategy L A) (k : L (Fin.last N) → ℝ)
    (l : ∀ i : Fin (N + 1), L i) (x : ∀ v : SeqVar N, seqSpace L A v) :
    determGRecValue po g k 0 l = gRecValue po g.actionKernel k 0 x := by
  rw [determGRecValue_eq_gRecValue hpo g k 0 l]
  exact (isActionKernelSpec_actionKernel g).dependsOn_gRecValue po k 0 fun v hv ↦ by simp at hv
end DeterministicGRecursion
end GeneralGRecursion

end Papers.arxiv_1010_3425

