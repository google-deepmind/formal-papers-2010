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


public import Papers.arxiv_1010_3425.BackwardInduction

/-!
# Simple Stability, Hybrid Bridge Distributions, and Functional Loss Invariance

Formalization of simple-stability `G`-recursion, hybrid bridge-distribution
constructions (`simpleBridgeDist`), and functional transformation invariance for `Y*` from
Section 5.3 of `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`), proved under standard Lean axioms.

## Main declarations

- **Two-step simple-stability `G`-recursion and hybrid bridge**:
  `simpleGRecActStep`, `simpleGRecObsStep`, `simpleGRecObsStep_simpleGRecActStep_eq_gRecStep`,
  `simpleBridgeDist`, `cylinderMarginal_simpleBridgeDist_prefix`, `isProbDist_simpleBridgeDist`,
  `simpleBridgeDist_zero`, `hasStepActionPositivity_of_isSimpleStable`,
  `isBridgeDistSeq_simpleBridgeDist`, `gRecValue_zero_eq_of_isSimpleStable`,
  `determGRecValue_zero_eq_of_isSimpleStable`, `gComputationFormula_eq_of_isSimpleStable`.
- **Functional transformation invariance for `Y*`**: `replaceTerminal`, `transformTerminal`,
  `isDiscreteAbsCont_mapDist_transformTerminal`, `isSimpleStable_mapDist_transformTerminal`,
  `gRecValue_transformTerminal_zero_eq`, `gRecValue_transformTerminal_loss_zero_eq`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:grec0}`,
  `\label{eq:determstandrecur}`: `simpleGRecActStep`, `simpleGRecObsStep`, `simpleBridgeDist`,
  `isBridgeDistSeq_simpleBridgeDist`, `gRecValue_zero_eq_of_isSimpleStable`,
  `determGRecValue_zero_eq_of_isSimpleStable`, `gComputationFormula_eq_of_isSimpleStable`.
- Section 5.3 (`Y^*` functional invariance): `replaceTerminal`, `transformTerminal`,
  `isDiscreteAbsCont_mapDist_transformTerminal`, `isSimpleStable_mapDist_transformTerminal`,
  `gRecValue_transformTerminal_zero_eq`, `gRecValue_transformTerminal_loss_zero_eq`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph Function ProbabilityTheory
open scoped BigOperators

/-! ### 1. Simple-Stability `G`-Recursion and Explicit Hybrid Bridge Distributions -/
section SimpleStabilityGRecursion
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
section StepOperators
variable [∀ j, Fintype (A j)]
/-- Interventional action step of simple-stability `G`-recursion. -/
noncomputable def simpleGRecActStep (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (j : Fin N) (fAfter : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (x : ∀ v : SeqVar N, seqSpace L A v) : ℝ :=
  ∑ a : A j, πe j (Function.update x (Sum.inr j) a) * fAfter (Function.update x (Sum.inr j) a)
lemma simpleGRecActStep_def (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) (j : Fin N)
    (fAfter : (∀ v : SeqVar N, seqSpace L A v) → ℝ) : simpleGRecActStep πe j fAfter = fun x ↦
      ∑ a : A j, πe j (Function.update x (Sum.inr j) a) *
        fAfter (Function.update x (Sum.inr j) a) := rfl
@[simp, grind =] lemma simpleGRecActStep_apply
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ) (j : Fin N)
    (fAfter : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    simpleGRecActStep πe j fAfter x = ∑ a : A j,
      πe j (Function.update x (Sum.inr j) a) * fAfter (Function.update x (Sum.inr j) a) := rfl
end StepOperators
variable [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
/-- Observational covariate step of simple-stability `G`-recursion. -/
noncomputable def simpleGRecObsStep (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (i : Fin (N + 1)) (fBefore : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (x : ∀ v : SeqVar N, seqSpace L A v) : ℝ :=
  ∑ l : L i, obsStepCondProb po i (Function.update x (Sum.inl i) l) *
    fBefore (Function.update x (Sum.inl i) l)
lemma simpleGRecObsStep_def (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (i : Fin (N + 1))
    (fBefore : (∀ v : SeqVar N, seqSpace L A v) → ℝ) : simpleGRecObsStep po i fBefore = fun x ↦
      ∑ l : L i, obsStepCondProb po i (Function.update x (Sum.inl i) l) *
        fBefore (Function.update x (Sum.inl i) l) := rfl
@[simp, grind =] lemma simpleGRecObsStep_apply (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (i : Fin (N + 1)) (fBefore : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (x : ∀ v : SeqVar N, seqSpace L A v) : simpleGRecObsStep po i fBefore x = ∑ l : L i,
      obsStepCondProb po i (Function.update x (Sum.inl i) l) *
        fBefore (Function.update x (Sum.inl i) l) := rfl
/-- Composing `simpleGRecObsStep po j.castSucc` with `simpleGRecActStep πe j` yields
`gRecStep po πe j`. -/
theorem simpleGRecObsStep_simpleGRecActStep_eq_gRecStep
    (po : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (j : Fin N) (fNext : (∀ v : SeqVar N, seqSpace L A v) → ℝ) :
    simpleGRecObsStep po j.castSucc (simpleGRecActStep πe j fNext) = gRecStep po πe j fNext := by
  funext x; rw [simpleGRecObsStep_apply, gRecStep_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [simpleGRecActStep_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ (mul_assoc _ _ _).symm
/-- Explicit stage-`m` hybrid sequential bridge distribution combining the `po`-prefix distribution
on `histAfterAct N m.1` with the `pe`-conditional continuation distribution on the suffix. -/
noncomputable def simpleBridgeDist (po pe : (∀ v : SeqVar N, seqSpace L A v) → ℝ)
    (m : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v) : ℝ := by
  classical
  exact if 0 < cylinderMarginal pe (histAfterAct N m.1) x then
    cylinderMarginal po (histAfterAct N m.1) x * (pe x / cylinderMarginal pe (histAfterAct N m.1) x)
  else po x
lemma simpleBridgeDist_def (po pe : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (m : Fin (N + 1)) :
    simpleBridgeDist po pe m = fun x ↦ by
      classical
      exact if 0 < cylinderMarginal pe (histAfterAct N m.1) x then
        cylinderMarginal po (histAfterAct N m.1) x *
          (pe x / cylinderMarginal pe (histAfterAct N m.1) x)
      else po x := rfl
private lemma simpleBridgeDist_of_pos {po pe : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    {m : Fin (N + 1)} {x : ∀ v : SeqVar N, seqSpace L A v}
    (hx : 0 < cylinderMarginal pe (histAfterAct N m.1) x) :
    simpleBridgeDist po pe m x = cylinderMarginal po (histAfterAct N m.1) x *
      (pe x / cylinderMarginal pe (histAfterAct N m.1) x) := by
  dsimp only [simpleBridgeDist]; exact ite_eq_left hx
private lemma simpleBridgeDist_of_not_pos {po pe : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    {m : Fin (N + 1)} {x : ∀ v : SeqVar N, seqSpace L A v}
    (hx : ¬ 0 < cylinderMarginal pe (histAfterAct N m.1) x) :
    simpleBridgeDist po pe m x = po x := by
  dsimp only [simpleBridgeDist]; exact ite_eq_right hx
/-- Pointwise nonnegativity of `simpleBridgeDist po pe m` under nonnegative `po` and `pe`. -/
theorem simpleBridgeDist_nonneg {po pe : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hpo : ∀ z, 0 ≤ po z) (hpe : ∀ z, 0 ≤ pe z) (m : Fin (N + 1))
    (x : ∀ v : SeqVar N, seqSpace L A v) : 0 ≤ simpleBridgeDist po pe m x := by
  by_cases hx : 0 < cylinderMarginal pe (histAfterAct N m.1) x
  · rw [simpleBridgeDist_of_pos hx]
    exact mul_nonneg (cylinderMarginal_nonneg hpo _ x) (div_nonneg (hpe x) hx.le)
  · rw [simpleBridgeDist_of_not_pos hx]; exact hpo x
/-- Scaling identity for cylinder marginals of `simpleBridgeDist po pe m` on any coordinate set
`U` containing `histAfterAct N m.1` when `0 < cylinderMarginal pe (histAfterAct N m.1) x`. -/
theorem cylinderMarginal_simpleBridgeDist_of_subset
    {po pe : (∀ v : SeqVar N, seqSpace L A v) → ℝ} {m : Fin (N + 1)} {U : Set (SeqVar N)}
    (hsub : histAfterAct N m.1 ⊆ U) {x : ∀ v : SeqVar N, seqSpace L A v}
    (hx : 0 < cylinderMarginal pe (histAfterAct N m.1) x) :
    cylinderMarginal (simpleBridgeDist po pe m) U x =
      (cylinderMarginal po (histAfterAct N m.1) x / cylinderMarginal pe (histAfterAct N m.1) x) *
        cylinderMarginal pe U x := by
  classical
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum pe U x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hz
  · have hm : ∀ v ∈ histAfterAct N m.1, z v = x v := fun v hv ↦ hz v (hsub hv)
    have hzx : 0 < cylinderMarginal pe (histAfterAct N m.1) z := by
      rwa [dependsOn_cylinderMarginal pe (histAfterAct N m.1) hm]
    rw [simpleBridgeDist_of_pos hzx, dependsOn_cylinderMarginal po (histAfterAct N m.1) hm,
      dependsOn_cylinderMarginal pe (histAfterAct N m.1) hm]; ring
  · rw [mul_zero]
/-- Prefix marginal identity: `simpleBridgeDist po pe m` has the exact same marginal on
`histAfterAct N m.1` as `po` whenever `pe` is pointwise nonnegative. -/
theorem cylinderMarginal_simpleBridgeDist_prefix
    {po pe : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hpe : ∀ z, 0 ≤ pe z)
    (m : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v) :
    cylinderMarginal (simpleBridgeDist po pe m) (histAfterAct N m.1) x =
      cylinderMarginal po (histAfterAct N m.1) x := by
  classical
  by_cases hpos : 0 < cylinderMarginal pe (histAfterAct N m.1) x
  · rw [cylinderMarginal_simpleBridgeDist_of_subset Set.Subset.rfl hpos,
      div_mul_cancel₀ _ hpos.ne']
  · have hpe0 : cylinderMarginal pe (histAfterAct N m.1) x = 0 :=
      le_antisymm (le_of_not_gt hpos) (cylinderMarginal_nonneg hpe _ x)
    rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with hz
    · exact simpleBridgeDist_of_not_pos <| by
        rw [dependsOn_cylinderMarginal pe (histAfterAct N m.1) hz, hpe0]; exact lt_irrefl 0
    · rfl
/-- `simpleBridgeDist po pe m` is a probability distribution whenever `IsProbDist po` and `pe` is
pointwise nonnegative. -/
theorem isProbDist_simpleBridgeDist {po pe : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hpo : IsProbDist po) (hpe : ∀ z, 0 ≤ pe z) (m : Fin (N + 1)) :
    IsProbDist (simpleBridgeDist po pe m) := by
  classical
  rw [isProbDist_iff]; refine ⟨simpleBridgeDist_nonneg hpo.nonneg hpe m, ?_⟩
  have hsum_part : ∀ (r : (∀ v : SeqVar N, seqSpace L A v) → ℝ),
      (∑ x : ∀ v : SeqVar N, seqSpace L A v, r x) =
        ∑ y : ∀ v : histAfterAct N m.1, seqSpace L A v.1,
          cylinderMarginal r (histAfterAct N m.1) (fun v ↦ if hv : v ∈ histAfterAct N m.1 then
            y ⟨v, hv⟩ else hpo.nonempty.some v) := fun r ↦ by
    simp_rw [cylinderMarginal_eq_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_eq_single (fun v : histAfterAct N m.1 ↦ z v.1)]
    · rw [ite_eq_left fun v hv ↦ by simp [hv]]
    · intro y _ hne; refine ite_eq_right fun hall ↦ hne (funext fun ⟨v, hv⟩ ↦ ?_)
      have hv' := hall v hv; simpa [hv] using hv'.symm
    · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
  rw [hsum_part (simpleBridgeDist po pe m), ← hpo.sum_eq_one, hsum_part po]
  exact Finset.sum_congr rfl fun y _ ↦ cylinderMarginal_simpleBridgeDist_prefix hpe m _
/-- At stage `0`, `simpleBridgeDist po pe 0 = pe` for any probability distributions `po`, `pe`. -/
theorem simpleBridgeDist_zero {po pe : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hpo : IsProbDist po) (hpe : IsProbDist pe) : simpleBridgeDist po pe 0 = pe := by
  funext x
  have h1 : cylinderMarginal pe (histAfterAct N (0 : Fin (N + 1)).1) x = 1 := by
    rw [Fin.val_zero, histAfterAct_zero, cylinderMarginal_empty, hpe.sum_eq_one]
  have h0 : cylinderMarginal po (histAfterAct N (0 : Fin (N + 1)).1) x = 1 := by
    rw [Fin.val_zero, histAfterAct_zero, cylinderMarginal_empty, hpo.sum_eq_one]
  rw [simpleBridgeDist_of_pos (by rw [h1]; exact zero_lt_one), h0, h1, div_one, one_mul]
private lemma prod_filter_split {ι : Type*} [Fintype ι] (p : ι → Prop)
    [DecidablePred p] (f : ι → ℝ) :
    (∏ k : ι, f k) = (∏ k ∈ Finset.univ.filter p, f k) *
      (∏ k ∈ Finset.univ.filter (fun k ↦ ¬ p k), f k) := by
  classical
  have hdisj : Disjoint (Finset.univ.filter p) (Finset.univ.filter fun k ↦ ¬ p k) :=
    Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp
  have hunion : Finset.univ.filter p ∪ Finset.univ.filter (fun k ↦ ¬ p k) = Finset.univ := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (p k)
  rw [← Finset.prod_union hdisj, hunion]
/-- On `0 < cylinderMarginal pe (histAfterAct N m.1) x`, `simpleBridgeDist po pe m x` factors as
the observational prefix kernels for indices `< m` multiplied by the interventional suffix kernels
for indices `≥ m`. -/
theorem simpleBridgeDist_eq_prod_of_pos {po pe : (∀ v : SeqVar N, seqSpace L A v) → ℝ}
    (hpo : IsProbDist po) (hpe : IsProbDist pe) {m : Fin (N + 1)}
    {x : ∀ v : SeqVar N, seqSpace L A v} (hx : 0 < cylinderMarginal pe (histAfterAct N m.1) x) :
    simpleBridgeDist po pe m x =
      (∏ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ i.1 < m.1), obsStepCondProb po i x) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m.1), actStepCondProb po j x) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ m.1 ≤ i.1), obsStepCondProb pe i x) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ m.1 ≤ j.1), actStepCondProb pe j x) := by
  have hobs_part :=
    prod_filter_split (fun i : Fin (N + 1) ↦ i.1 < m.1) (fun i ↦ obsStepCondProb pe i x)
  have hact_part := prod_filter_split (fun j : Fin N ↦ j.1 < m.1) (fun j ↦ actStepCondProb pe j x)
  simp_rw [not_lt] at hobs_part hact_part
  rw [simpleBridgeDist_of_pos hx, cylinderMarginal_histAfterAct_eq_prod hpo m x,
    seqJointDist_eq_prod_stepCondProb hpe x, cylinderMarginal_histAfterAct_eq_prod hpe m x,
    hobs_part, hact_part]
  set A₁ := ∏ i ∈ Finset.univ.filter (fun i : Fin (N + 1) ↦ i.1 < m.1), obsStepCondProb pe i x
  set A₂ := ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < m.1), actStepCondProb pe j x
  have hA₁₂ : A₁ * A₂ ≠ 0 := by rw [← cylinderMarginal_histAfterAct_eq_prod hpe m x]; exact hx.ne'
  field_simp [left_ne_zero_of_mul hA₁₂, right_ne_zero_of_mul hA₁₂]
/-- Under `IsSimpleStable p` and positivity `IsDiscreteAbsCont (p e) (p o)`, any well-specified
action kernel `πe` agreeing with `actStepCondProb (p e)` on `{0 < cylinderMarginal (p e) ...}`
satisfies `inGammaAfterAct (p o) πe m x → 0 < cylinderMarginal (p e) (histAfterAct N m) x` and
`HasStepActionPositivity (p o) πe`. -/
theorem hasStepActionPositivity_of_isSimpleStable {S : Type*}
    {p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ} {e o : S}
    (hstab : IsSimpleStable p) (hpe : IsProbDist (p e)) (hpo : IsProbDist (p o))
    (habs : IsDiscreteAbsCont (p e) (p o))
    {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hπ : IsActionKernelSpec πe)
    (hagree : ∀ (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v),
      0 < cylinderMarginal (p e) (histBeforeAct N j.1) x → actStepCondProb (p e) j x = πe j x) :
    HasStepActionPositivity (p o) πe ∧
      ∀ (m : ℕ) (x : ∀ v : SeqVar N, seqSpace L A v),
        inGammaAfterAct (p o) πe m x → 0 < cylinderMarginal (p e) (histAfterAct N m) x := by
  have hbef_of : ∀ (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v),
      inGammaBeforeAct (p o) πe j.1 x → 0 < cylinderMarginal (p e) (histAfterAct N j.1) x →
      0 < cylinderMarginal (p e) (histBeforeAct N j.1) x := fun j x hb hja ↦ by
    have hobs := (hstab.obsStepCondProb_eq_of_isDiscreteAbsCont habs hpe hpo j.castSucc hja).2
    have hpo_a := habs.cylinderMarginal_pos_of_pos hpe hpo _ hja
    have hobs_pos : 0 < obsStepCondProb (p e) j.castSucc x := by
      rw [hobs, obsStepCondProb_apply, Fin.val_castSucc]; exact div_pos hb.1 hpo_a
    rw [obsStepCondProb_apply, Fin.val_castSucc] at hobs_pos
    exact ((div_pos_iff.mp hobs_pos).resolve_right fun h ↦ absurd h.2 (not_lt_of_gt hja)).1
  have hafter : ∀ (m : ℕ) (x : ∀ v : SeqVar N, seqSpace L A v),
      m ≤ N → inGammaAfterAct (p o) πe m x → 0 < cylinderMarginal (p e) (histAfterAct N m) x := by
    intro m; induction m with
    | zero =>
      intro x _ _; rw [histAfterAct_zero, cylinderMarginal_empty, hpe.sum_eq_one]; exact zero_lt_one
    | succ m ih =>
      intro x hm_le hga; let j : Fin N := ⟨m, hm_le⟩
      have hbef_o : inGammaBeforeAct (p o) πe j.1 x :=
        ⟨hga.1.trans_le (cylinderMarginal_mono_subset hpo.nonneg
          (histBeforeAct_subset_histAfterAct_succ N m) x), (hπ.prod_pos_iff j.1 x).mpr
          fun j' hj' ↦ (hπ.prod_pos_iff (m + 1) x).mp hga.2 j' (Nat.lt_succ_of_lt hj')⟩
      have hbef_e := hbef_of j x hbef_o
        (ih x (Nat.le_of_lt hm_le) (inGammaAfterAct_anti hpo.nonneg hπ (Nat.le_succ m) hga))
      have hact_pos : 0 < actStepCondProb (p e) j x := by
        rw [hagree j x hbef_e]; exact (hπ.prod_pos_iff (m + 1) x).mp hga.2 j (Nat.lt_succ_self m)
      rw [actStepCondProb_apply] at hact_pos
      exact ((div_pos_iff.mp hact_pos).resolve_right fun h ↦ absurd h.2 (not_lt_of_gt hbef_e)).1
  have hafter_all : ∀ (m : ℕ) (x : ∀ v : SeqVar N, seqSpace L A v),
      inGammaAfterAct (p o) πe m x → 0 < cylinderMarginal (p e) (histAfterAct N m) x :=
    fun m x hga ↦ by
      by_cases hmN : m ≤ N
      · exact hafter m x hmN hga
      · have hge : N + 1 ≤ m := by omega
        have hsub : histAfterAct N m = Set.univ := by
          ext v; cases v with
          | inl i =>
            have hi := i.2; simp only [inl_mem_histAfterAct_iff, Set.mem_univ, iff_true]; omega
          | inr j =>
            have hj := j.2; simp only [inr_mem_histAfterAct_iff, Set.mem_univ, iff_true]; omega
        have hN := hafter N x le_rfl (inGammaAfterAct_anti hpo.nonneg hπ (by omega : N ≤ m) hga)
        have hobs := (hstab.obsStepCondProb_eq_of_isDiscreteAbsCont habs hpe hpo (Fin.last N) hN).2
        have hobs_pos : 0 < obsStepCondProb (p e) (Fin.last N) x := by
          rw [hobs, obsStepCondProb_apply, Fin.val_last]
          exact div_pos (by simpa [histBeforeAct_last, hsub] using hga.1)
            (habs.cylinderMarginal_pos_of_pos hpe hpo _ hN)
        rw [obsStepCondProb_apply, Fin.val_last, histBeforeAct_last, cylinderMarginal_univ]
          at hobs_pos
        rw [hsub, cylinderMarginal_univ]
        exact ((div_pos_iff.mp hobs_pos).resolve_right fun h ↦ absurd h.2 (not_lt_of_gt hN)).1
  refine ⟨fun j x hb hpi ↦ ?_, hafter_all⟩
  have hbef_e := hbef_of j x hb (hafter j.1 x j.2.le
    ⟨hb.1.trans_le (cylinderMarginal_mono_subset hpo.nonneg
      (histAfterAct_subset_histBeforeAct N j.1) x), hb.2⟩)
  have hact_pos : 0 < actStepCondProb (p e) j x := by rwa [hagree j x hbef_e]
  rw [actStepCondProb_apply] at hact_pos
  exact habs.cylinderMarginal_pos_of_pos hpe hpo _
    ((div_pos_iff.mp hact_pos).resolve_right fun h ↦ absurd h.2 (not_lt_of_gt hbef_e)).1
/-- Specialization of `hasStepActionPositivity_of_isSimpleStable` to `πe = actStepCondProb (p e)`.
-/
theorem hasStepActionPositivity_actStepCondProb_of_isSimpleStable {S : Type*}
    {p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ} {e o : S}
    (hstab : IsSimpleStable p) (hpe : IsProbDist (p e)) (hpo : IsProbDist (p o))
    (habs : IsDiscreteAbsCont (p e) (p o)) :
    HasStepActionPositivity (p o) (actStepCondProb (p e)) :=
  (hasStepActionPositivity_of_isSimpleStable hstab hpe hpo habs
    (isActionKernelSpec_actStepCondProb hpe.nonneg) (fun _ _ _ ↦ rfl)).1
/-- Under `IsSimpleStable p` and positivity `IsDiscreteAbsCont (p e) (p o)`, the explicit family
`simpleBridgeDist (p o) (p e)` forms a valid `IsBridgeDistSeq` for `πe` and target outcome
distribution `mapDist (fun z ↦ z (Sum.inl (Fin.last N))) (p e)`. -/
theorem isBridgeDistSeq_simpleBridgeDist {S : Type*}
    {p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ} {e o : S}
    (hstab : IsSimpleStable p) (hpe : IsProbDist (p e)) (hpo : IsProbDist (p o))
    (habs : IsDiscreteAbsCont (p e) (p o))
    {πe : Fin N → (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hπ : IsActionKernelSpec πe)
    (hagree : ∀ (j : Fin N) (x : ∀ v : SeqVar N, seqSpace L A v),
      0 < cylinderMarginal (p e) (histBeforeAct N j.1) x → actStepCondProb (p e) j x = πe j x) :
    IsBridgeDistSeq (p o) πe (mapDist (fun z ↦ z (Sum.inl (Fin.last N))) (p e))
      (simpleBridgeDist (p o) (p e)) := by
  have hpos_e := hasStepActionPositivity_of_isSimpleStable hstab hpe hpo habs hπ hagree
  rw [isBridgeDistSeq_iff]
  refine ⟨fun m ↦ isProbDist_simpleBridgeDist hpo hpe.nonneg m,
    congrArg (mapDist _) (simpleBridgeDist_zero hpo hpe), fun m x ↦ by
      rw [cylinderMarginal_simpleBridgeDist_prefix hpe.nonneg m x], ?_, ?_, ?_⟩
  · intro i x hga
    have hpe_a := hpos_e.2 i.1 x hga
    rw [obsStepCondProb_apply, cylinderMarginal_simpleBridgeDist_prefix hpe.nonneg i x,
      cylinderMarginal_simpleBridgeDist_of_subset (histAfterAct_subset_histBeforeAct N i.1) hpe_a]
    have hobs_e := (hstab.obsStepCondProb_eq_of_isDiscreteAbsCont habs hpe hpo i hpe_a).2
    rw [obsStepCondProb_apply, obsStepCondProb_apply] at hobs_e
    rw [obsStepCondProb_apply]; field_simp [hga.1.ne', hpe_a.ne']
    rw [div_eq_div_iff hpe_a.ne' hga.1.ne'] at hobs_e; linear_combination hobs_e
  · intro j x hgb hq_bef
    have hpo_a : 0 < cylinderMarginal (p o) (histAfterAct N j.castSucc.1) x :=
      hgb.1.trans_le (cylinderMarginal_mono_subset hpo.nonneg
        (histAfterAct_subset_histBeforeAct N j.1) x)
    have hpe_a := hpos_e.2 _ x ⟨hpo_a, hgb.2⟩
    have hsub_bef : histAfterAct N j.castSucc.1 ⊆ histBeforeAct N j.1 := by
      simpa [Fin.val_castSucc] using histAfterAct_subset_histBeforeAct N j.1
    have hsub_aft : histAfterAct N j.castSucc.1 ⊆ histAfterAct N (j.1 + 1) := by
      simpa [Fin.val_castSucc] using histAfterAct_mono (Nat.le_succ j.1) (N := N)
    rw [actStepCondProb_apply, cylinderMarginal_simpleBridgeDist_of_subset hsub_aft hpe_a,
      cylinderMarginal_simpleBridgeDist_of_subset hsub_bef hpe_a]
    have hpe_bef : 0 < cylinderMarginal (p e) (histBeforeAct N j.1) x := by
      by_contra! hle
      rw [cylinderMarginal_simpleBridgeDist_of_subset hsub_bef hpe_a,
        le_antisymm hle (cylinderMarginal_nonneg hpe.nonneg _ x), mul_zero] at hq_bef
      exact lt_irrefl 0 hq_bef
    rw [mul_div_mul_left _ _ (div_pos hpo_a hpe_a).ne']; exact hagree j x hpe_bef
  · intro j x hga_succ _
    have hga_cast : inGammaAfterAct (p o) πe j.castSucc.1 x :=
      inGammaAfterAct_anti hpo.nonneg hπ (Nat.le_succ j.1) hga_succ
    have hpe_cast : 0 < cylinderMarginal (p e) (histAfterAct N j.castSucc.1) x :=
      hpos_e.2 _ x hga_cast
    have hpe_succ : 0 < cylinderMarginal (p e) (histAfterAct N j.succ.1) x :=
      hpos_e.2 _ x (by simpa [Fin.val_succ] using hga_succ)
    have hsub_j1 : histAfterAct N j.castSucc.1 ⊆ histAfterAct N (j.1 + 1) := by
      simpa [Fin.val_castSucc] using histAfterAct_mono (Nat.le_succ j.1) (N := N)
    have hsub_s : histAfterAct N j.succ.1 ⊆ histAfterAct N (j.1 + 1) := by simp [Fin.val_succ]
    rw [cylinderMarginal_simpleBridgeDist_of_subset
        (hsub_j1.trans (Set.subset_insert _ _)) hpe_cast,
      cylinderMarginal_simpleBridgeDist_of_subset hsub_j1 hpe_cast,
      mul_div_mul_left _ _ (div_pos hga_cast.1 hpe_cast).ne',
      cylinderMarginal_simpleBridgeDist_of_subset (hsub_s.trans (Set.subset_insert _ _)) hpe_succ,
      cylinderMarginal_simpleBridgeDist_of_subset hsub_s hpe_succ,
      mul_div_mul_left _ _ (div_pos (by simpa [Fin.val_succ] using hga_succ.1) hpe_succ).ne']
/-- **Main simple-stability `G`-recursion theorem**: under `IsSimpleStable p` and positivity
`IsDiscreteAbsCont (p e) (p o)`, stage-`0` `G`-recursion using observational covariates
`obsStepCondProb (p o)` and interventional actions `actStepCondProb (p e)` equals
`expectedConsequence (p e) k`. -/
theorem gRecValue_zero_eq_of_isSimpleStable {S : Type*}
    {p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ} {e o : S}
    (hstab : IsSimpleStable p) (hpe : IsProbDist (p e)) (hpo : IsProbDist (p o))
    (habs : IsDiscreteAbsCont (p e) (p o)) (k : L (Fin.last N) → ℝ)
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    gRecValue (p o) (actStepCondProb (p e)) k 0 x = expectedConsequence (p e) k :=
  gRecValue_zero_eq_expectedConsequence hpo (isActionKernelSpec_actStepCondProb hpe.nonneg)
    (hasStepActionPositivity_actStepCondProb_of_isSimpleStable hstab hpe hpo habs)
    (isBridgeDistSeq_simpleBridgeDist hstab hpe hpo habs
      (isActionKernelSpec_actStepCondProb hpe.nonneg) (fun _ _ _ ↦ rfl)) k x
/-- Under `IsSimpleStable p`, positivity `IsDiscreteAbsCont (p e) (p o)`, and a deterministic
interventional strategy `g` (`IsDeterministicRegime (p e) g`), deterministic `G`-recursion
`determGRecValue (p o) g k 0 l` identifies `expectedConsequence (p e) k`. -/
theorem determGRecValue_zero_eq_of_isSimpleStable {S : Type*}
    {p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ} {e o : S}
    (hstab : IsSimpleStable p) (hpe : IsProbDist (p e)) (hpo : IsProbDist (p o))
    (habs : IsDiscreteAbsCont (p e) (p o)) {g : DynamicStrategy L A}
    (hdet : IsDeterministicRegime (p e) g) (k : L (Fin.last N) → ℝ)
    (l : ∀ i : Fin (N + 1), L i) :
    determGRecValue (p o) g k 0 l = expectedConsequence (p e) k := by
  have hpos := (hasStepActionPositivity_of_isSimpleStable hstab hpe hpo habs
    (isActionKernelSpec_actionKernel g) hdet).1
  have hB := isBridgeDistSeq_simpleBridgeDist hstab hpe hpo habs
    (isActionKernelSpec_actionKernel g) hdet
  let x₀ := hpe.nonempty.some
  rw [determGRecValue_zero_eq_gRecValue_zero hpo.nonneg g k l x₀]
  exact gRecValue_zero_eq_expectedConsequence hpo (isActionKernelSpec_actionKernel g) hpos hB k x₀
/-- Robins's closed-form `G`-computation identification under simple stability, positivity, and
`IsDeterministicRegime (p e) g`. -/
theorem gComputationFormula_eq_of_isSimpleStable {S : Type*}
    {p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ} {e o : S}
    (hstab : IsSimpleStable p) (hpe : IsProbDist (p e)) (hpo : IsProbDist (p o))
    (habs : IsDiscreteAbsCont (p e) (p o)) {g : DynamicStrategy L A}
    (hdet : IsDeterministicRegime (p e) g) (k : L (Fin.last N) → ℝ) :
    gComputationFormula (p o) g k = expectedConsequence (p e) k := by
  let l₀ : ∀ i : Fin (N + 1), L i := fun i ↦ hpe.nonempty.some (Sum.inl i)
  rw [← determGRecValue_zero_eq_gComputationFormula hpo.nonneg g k l₀]
  exact determGRecValue_zero_eq_of_isSimpleStable hstab hpe hpo habs hdet k l₀
end SimpleStabilityGRecursion

/-! ### 2. Functional Transformation Invariance for `Y*` -/
section TerminalTransformInvariance
universe u
variable {N : ℕ}
/-- Replaces only the terminal response coordinate type `L (Fin.last N)` by `Y'` while leaving all
earlier observation types `L j.castSucc` unchanged. -/
def replaceTerminal (L : Fin (N + 1) → Type u) (Y' : Type u) (i : Fin (N + 1)) : Type u :=
  if _ : i.1 = N then Y' else L i
@[simp, grind =] lemma replaceTerminal_last (L : Fin (N + 1) → Type u) (Y' : Type u) :
    replaceTerminal L Y' (Fin.last N) = Y' := by simp [replaceTerminal]
@[simp, grind =] lemma replaceTerminal_of_lt (L : Fin (N + 1) → Type u) (Y' : Type u)
    {i : Fin (N + 1)} (hi : i.1 < N) : replaceTerminal L Y' i = L i := by
  simp [replaceTerminal, hi.ne]
instance instFintypeReplaceTerminal {L : Fin (N + 1) → Type u} {Y' : Type u}
    [∀ i, Fintype (L i)] [Fintype Y'] : ∀ i : Fin (N + 1), Fintype (replaceTerminal L Y' i) :=
  fun i ↦ by dsimp only [replaceTerminal]; split_ifs <;> infer_instance
instance instNonemptyReplaceTerminal {L : Fin (N + 1) → Type u} {Y' : Type u}
    [∀ i, Nonempty (L i)] [Nonempty Y'] : ∀ i : Fin (N + 1), Nonempty (replaceTerminal L Y' i) :=
  fun i ↦ by dsimp only [replaceTerminal]; split_ifs <;> infer_instance
/-- Replaces the terminal outcome `x (Sum.inl (Fin.last N))` by any full-trajectory functional
`Y* = φ x` while keeping all earlier observations and actions unchanged. -/
def transformTerminal {L : Fin (N + 1) → Type u} {A : Fin N → Type u} {Y' : Type u}
    (φ : (∀ v : SeqVar N, seqSpace L A v) → Y') (x : ∀ v : SeqVar N, seqSpace L A v) :
    ∀ v : SeqVar N, seqSpace (replaceTerminal L Y') A v
  | Sum.inl i => by
    change replaceTerminal L Y' i; dsimp only [replaceTerminal]
    split_ifs
    · exact φ x
    · exact x (Sum.inl i)
  | Sum.inr j => x (Sum.inr j)
private lemma cast_mpr_eq_self {α β : Type u} (h : β = α) (x : α) :
    cast h (cast h.symm x) = x := by subst h; rfl
private lemma eq_of_cast_eq {α β : Type u} {h : α = β} {x₁ x₂ : α}
    (hc : cast h x₁ = cast h x₂) : x₁ = x₂ := by subst h; exact hc
private lemma transformTerminal_inl_last_cast {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {Y' : Type u} (φ : (∀ v : SeqVar N, seqSpace L A v) → Y')
    (x : ∀ v : SeqVar N, seqSpace L A v) :
    cast (replaceTerminal_last L Y') (transformTerminal φ x (Sum.inl (Fin.last N))) = φ x := by
  dsimp only [transformTerminal]; simp only [Fin.val_last, ↓reduceDIte]
  exact cast_mpr_eq_self _ (φ x)
private lemma transformTerminal_inl_lt {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {Y' : Type u} (φ : (∀ v : SeqVar N, seqSpace L A v) → Y')
    (x : ∀ v : SeqVar N, seqSpace L A v) {i : Fin (N + 1)} (hi : i.1 < N) :
    cast (replaceTerminal_of_lt L Y' hi) (transformTerminal φ x (Sum.inl i)) = x (Sum.inl i) := by
  dsimp only [transformTerminal]; simp only [hi.ne, ↓reduceDIte]
  exact cast_mpr_eq_self _ (x (Sum.inl i))
@[simp, grind =] lemma transformTerminal_inr {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {Y' : Type u} (φ : (∀ v : SeqVar N, seqSpace L A v) → Y')
    (x : ∀ v : SeqVar N, seqSpace L A v) (j : Fin N) :
    transformTerminal φ x (Sum.inr j) = x (Sum.inr j) := rfl
private def liftTermCfg {L : Fin (N + 1) → Type u} {A : Fin N → Type u} {Y' : Type u}
    (y : L (Fin.last N)) (w : ∀ v : SeqVar N, seqSpace (replaceTerminal L Y') A v) :
    ∀ v : SeqVar N, seqSpace L A v
  | Sum.inl i => by
    change L i
    exact if h : i.1 = N then cast (congrArg L (Fin.ext h).symm) y else
      cast (replaceTerminal_of_lt L Y' (lt_of_le_of_ne (Nat.le_of_lt_succ i.2) h)) (w (Sum.inl i))
  | Sum.inr j => w (Sum.inr j)
private lemma liftTermCfg_inl_last {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {Y' : Type u} (y : L (Fin.last N))
    (w : ∀ v : SeqVar N, seqSpace (replaceTerminal L Y') A v) :
    liftTermCfg y w (Sum.inl (Fin.last N)) = y := by dsimp only [liftTermCfg]; simp
private lemma liftTermCfg_inl_lt {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {Y' : Type u} (y : L (Fin.last N))
    (w : ∀ v : SeqVar N, seqSpace (replaceTerminal L Y') A v) {i : Fin (N + 1)} (hi : i.1 < N) :
    liftTermCfg y w (Sum.inl i) = cast (replaceTerminal_of_lt L Y' hi) (w (Sum.inl i)) := by
  dsimp only [liftTermCfg]; simp [hi.ne]
private lemma transformTerminal_liftTermCfg_eq_on_hist {L : Fin (N + 1) → Type u}
    {A : Fin N → Type u} {Y' : Type u} (φ : (∀ v : SeqVar N, seqSpace L A v) → Y')
    (y : L (Fin.last N)) (w : ∀ v : SeqVar N, seqSpace (replaceTerminal L Y') A v)
    {U : Set (SeqVar N)} (hU : U ⊆ histAfterAct N N) :
    ∀ v ∈ U, transformTerminal φ (liftTermCfg y w) v = w v := fun v hv ↦ by
  cases v with
  | inl i =>
    have hi : i.1 < N := inl_mem_histAfterAct_iff.mp (hU hv)
    have h1 := transformTerminal_inl_lt φ (liftTermCfg y w) hi
    rw [liftTermCfg_inl_lt y w hi] at h1; exact eq_of_cast_eq h1
  | inr j => rfl
/-- Positivity preservation for `transformTerminal φ`: `IsDiscreteAbsCont pe po` implies
`IsDiscreteAbsCont (mapDist (transformTerminal φ) pe) (mapDist (transformTerminal φ) po)`. -/
theorem isDiscreteAbsCont_mapDist_transformTerminal {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    {Y' : Type u} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [Fintype Y']
    {pe po : (∀ v : SeqVar N, seqSpace L A v) → ℝ} (habs : IsDiscreteAbsCont pe po)
    (φ : (∀ v : SeqVar N, seqSpace L A v) → Y') :
    IsDiscreteAbsCont (mapDist (transformTerminal φ) pe) (mapDist (transformTerminal φ) po) :=
  habs.mapDist (transformTerminal φ)
private lemma cylinderMarginal_mapDist_transformTerminal_subset {L : Fin (N + 1) → Type u}
    {A : Fin N → Type u} {Y' : Type u} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [Fintype Y']
    (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (φ : (∀ v : SeqVar N, seqSpace L A v) → Y')
    {U : Set (SeqVar N)} (hU : U ⊆ histAfterAct N N) (y₀ : L (Fin.last N))
    (w : ∀ v : SeqVar N, seqSpace (replaceTerminal L Y') A v) :
    cylinderMarginal (mapDist (transformTerminal φ) q) U w =
      cylinderMarginal q U (liftTermCfg y₀ w) := by
  classical
  rw [dependsOn_cylinderMarginal _ U fun v hv ↦
    (transformTerminal_liftTermCfg_eq_on_hist φ y₀ w hU v hv).symm,
    cylinderMarginal_eq_eventProb, eventProb_mapDist, cylinderMarginal_eq_eventProb]
  congr 1; ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine forall₂_congr fun v hv ↦ ?_
  cases v with
  | inl i =>
    have hi : i.1 < N := inl_mem_histAfterAct_iff.mp (hU hv)
    exact ⟨fun h ↦ by
      have hc := congrArg (cast (replaceTerminal_of_lt L Y' hi)) h
      rwa [transformTerminal_inl_lt φ x hi, transformTerminal_inl_lt φ _ hi] at hc,
      fun h ↦ eq_of_cast_eq (h := replaceTerminal_of_lt L Y' hi)
        (by rw [transformTerminal_inl_lt φ x hi, transformTerminal_inl_lt φ _ hi, h])⟩
  | inr j => rfl
private lemma sum_eq_cylinderMarginal_transformTerminal {L : Fin (N + 1) → Type u}
    {A : Fin N → Type u} {Y' : Type u} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [Fintype Y']
    (q : (∀ v : SeqVar N, seqSpace L A v) → ℝ) (φ : (∀ v : SeqVar N, seqSpace L A v) → Y')
    (w : ∀ v : SeqVar N, seqSpace (replaceTerminal L Y') A v) :
    cylinderMarginal (mapDist (transformTerminal φ) q)
        ({Sum.inl (Fin.last N)} ∪ histAfterAct N N) w =
      ∑ y : L (Fin.last N), by
        classical
        exact if φ (liftTermCfg y w) = cast (replaceTerminal_last L Y') (w (Sum.inl (Fin.last N)))
          then cylinderMarginal q ({Sum.inl (Fin.last N)} ∪ histAfterAct N N) (liftTermCfg y w)
          else 0 := by
  classical
  have huniv : ({Sum.inl (Fin.last N)} ∪ histAfterAct N N : Set (SeqVar N)) = Set.univ := by
    rw [Set.singleton_union, insert_last_histAfterAct]
  simp_rw [show ∀ y : L (Fin.last N),
      (if φ (liftTermCfg y w) = cast (replaceTerminal_last L Y') (w (Sum.inl (Fin.last N)))
        then cylinderMarginal q ({Sum.inl (Fin.last N)} ∪ histAfterAct N N) (liftTermCfg y w)
        else 0) = if φ (liftTermCfg y w) =
          cast (replaceTerminal_last L Y') (w (Sum.inl (Fin.last N)))
        then q (liftTermCfg y w) else 0 from fun y ↦ by rw [huniv, cylinderMarginal_univ]]
  rw [huniv, cylinderMarginal_univ, mapDist_apply]
  have hlhs : (∑ x : ∀ v : SeqVar N, seqSpace L A v, if transformTerminal φ x = w then q x else 0) =
      ∑ y : L (Fin.last N), ∑ x : ∀ v : SeqVar N, seqSpace L A v,
        if transformTerminal φ x = w ∧ x (Sum.inl (Fin.last N)) = y then q x else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    let yx : L (Fin.last N) := x (Sum.inl (Fin.last N))
    have hsum1 : (∑ y : L (Fin.last N),
        if transformTerminal φ x = w ∧
          (x (Sum.inl (Fin.last N)) : L (Fin.last N)) = y then q x else 0) =
        if transformTerminal φ x = w ∧ yx = yx then q x else 0 :=
      Finset.sum_eq_single yx (fun y _ hne ↦ ite_eq_right fun h ↦ hne h.2.symm)
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)
    rw [hsum1]
    exact ite_congr (propext ⟨fun h ↦ ⟨h, rfl⟩, fun h ↦ h.1⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [hlhs]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  have htr_iff : ∀ x : ∀ v : SeqVar N, seqSpace L A v,
      (transformTerminal φ x = w ∧ x (Sum.inl (Fin.last N)) = y) ↔
      (x = liftTermCfg y w ∧ φ (liftTermCfg y w) =
        cast (replaceTerminal_last L Y') (w (Sum.inl (Fin.last N)))) := fun x ↦ by
    constructor
    · rintro ⟨htr, hxy⟩
      have hx_eq : x = liftTermCfg y w := funext fun v ↦ by
        cases v with
        | inl i =>
          by_cases hi : i.1 = N
          · have hi_eq : i = Fin.last N := Fin.ext hi
            subst hi_eq; rw [liftTermCfg_inl_last]; exact hxy
          · have hlt : i.1 < N := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) hi
            have hc := congrArg (cast (replaceTerminal_of_lt L Y' hlt)) (congrFun htr (Sum.inl i))
            rw [transformTerminal_inl_lt φ x hlt] at hc; rw [liftTermCfg_inl_lt y w hlt, hc]
        | inr j => exact congrFun htr (Sum.inr j)
      refine ⟨hx_eq, ?_⟩
      have hc := congrArg (cast (replaceTerminal_last L Y')) (congrFun htr (Sum.inl (Fin.last N)))
      rw [transformTerminal_inl_last_cast] at hc; rwa [← hx_eq]
    · rintro ⟨rfl, hφ⟩
      refine ⟨funext fun v ↦ ?_, liftTermCfg_inl_last y w⟩
      cases v with
      | inl i =>
        by_cases hi : i.1 = N
        · have hi_eq : i = Fin.last N := Fin.ext hi; subst hi_eq
          exact eq_of_cast_eq (h := replaceTerminal_last L Y')
            (by rw [transformTerminal_inl_last_cast, hφ])
        · have hlt : i.1 < N := lt_of_le_of_ne (Nat.le_of_lt_succ i.2) hi
          exact eq_of_cast_eq (h := replaceTerminal_of_lt L Y' hlt)
            (by rw [transformTerminal_inl_lt φ _ hlt, liftTermCfg_inl_lt y w hlt])
      | inr j => rfl
  by_cases hφ : φ (liftTermCfg y w) = cast (replaceTerminal_last L Y') (w (Sum.inl (Fin.last N)))
  · rw [ite_eq_left hφ, show (∑ x : ∀ v : SeqVar N, seqSpace L A v,
        if transformTerminal φ x = w ∧ x (Sum.inl (Fin.last N)) = y then q x else 0) =
        ∑ x : ∀ v : SeqVar N, seqSpace L A v, if x = liftTermCfg y w then q x else 0 from
      Finset.sum_congr rfl fun x _ ↦
        ite_congr (propext ((htr_iff x).trans (and_iff_left hφ))) (fun _ ↦ rfl) (fun _ ↦ rfl),
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  · rw [ite_eq_right hφ]
    exact Finset.sum_eq_zero fun x _ ↦ ite_eq_right fun h ↦ (hφ ((htr_iff x).mp h).2).elim
/-- **Simple stability invariance under functional outcome transformation `Y* = φ(L̄_N, Ā_N, Y)`**:
if `p` satisfies `IsSimpleStable p` and each `p s` is a probability distribution, then the
transformed family `fun s ↦ mapDist (transformTerminal φ) (p s)` also satisfies `IsSimpleStable`.
-/
theorem isSimpleStable_mapDist_transformTerminal {S : Type*} {L : Fin (N + 1) → Type u}
    {A : Fin N → Type u} {Y' : Type u} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [Fintype Y']
    {p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ} (hp : ∀ s, IsProbDist (p s))
    (hstab : IsSimpleStable p) (φ : (∀ v : SeqVar N, seqSpace L A v) → Y') :
    IsSimpleStable (fun s ↦ mapDist (transformTerminal φ) (p s)) := by
  classical
  have hp_map := fun s ↦ isProbDist_mapDist (transformTerminal φ) (hp s)
  intro i; rw [crossRegimeIndep_iff_mul_eq hp_map]; intro s₀ s₁ w
  have hy₀ : L (Fin.last N) := (hp s₀).nonempty.some (Sum.inl (Fin.last N))
  cases i using Fin.lastCases with
  | cast j =>
    have hcr := (crossRegimeIndep_iff_mul_eq hp).mp (hstab j.castSucc)
    have hsub1 : ({Sum.inl j.castSucc} ∪ histAfterAct N j.castSucc.1 : Set (SeqVar N)) ⊆
        histAfterAct N N := by
      rw [Set.singleton_union, insert_inl_histAfterAct, Fin.val_castSucc]
      exact (histBeforeAct_subset_histAfterAct_succ N j.1).trans
        (histAfterAct_mono (Nat.succ_le_of_lt j.2))
    have hsub2 : histAfterAct N j.castSucc.1 ⊆ histAfterAct N N :=
      histAfterAct_mono (Nat.le_of_lt j.2)
    rw [cylinderMarginal_mapDist_transformTerminal_subset (p s₀) φ hsub1 hy₀ w,
      cylinderMarginal_mapDist_transformTerminal_subset (p s₁) φ hsub2 hy₀ w,
      cylinderMarginal_mapDist_transformTerminal_subset (p s₁) φ hsub1 hy₀ w,
      cylinderMarginal_mapDist_transformTerminal_subset (p s₀) φ hsub2 hy₀ w]
    exact hcr s₀ s₁ _
  | last =>
    have hcr := (crossRegimeIndep_iff_mul_eq hp).mp (hstab (Fin.last N))
    have hcongr_pre : ∀ s y, cylinderMarginal (p s) (histAfterAct N N) (liftTermCfg y w) =
        cylinderMarginal (p s) (histAfterAct N N) (liftTermCfg hy₀ w) := fun s y ↦
      dependsOn_cylinderMarginal (p s) (histAfterAct N N) fun v hv ↦ by
        cases v with
        | inl i' =>
          have hi' := inl_mem_histAfterAct_iff.mp hv
          rw [liftTermCfg_inl_lt y w hi', liftTermCfg_inl_lt hy₀ w hi']
        | inr j => rfl
    rw [Fin.val_last, sum_eq_cylinderMarginal_transformTerminal (p s₀) φ w,
      sum_eq_cylinderMarginal_transformTerminal (p s₁) φ w,
      cylinderMarginal_mapDist_transformTerminal_subset (p s₁) φ Set.Subset.rfl hy₀ w,
      cylinderMarginal_mapDist_transformTerminal_subset (p s₀) φ Set.Subset.rfl hy₀ w,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hφ
    · change cylinderMarginal (p s₀) ({Sum.inl (Fin.last N)} ∪ histAfterAct N N)
          (liftTermCfg y w) * cylinderMarginal (p s₁) (histAfterAct N N) (liftTermCfg hy₀ w) =
        cylinderMarginal (p s₁) ({Sum.inl (Fin.last N)} ∪ histAfterAct N N)
          (liftTermCfg y w) * cylinderMarginal (p s₀) (histAfterAct N N) (liftTermCfg hy₀ w)
      rw [← hcongr_pre s₁ y, ← hcongr_pre s₀ y]
      simpa [Fin.val_last] using hcr s₀ s₁ (liftTermCfg y w)
    · rw [zero_mul, zero_mul]
/-- Under `IsSimpleStable p` and `IsDiscreteAbsCont (p e) (p o)`, stage-`0` `G`-recursion on the
transformed process identifies `∑ x, p e x * k (φ x)`. -/
theorem gRecValue_transformTerminal_zero_eq {S : Type*} {L : Fin (N + 1) → Type u}
    {A : Fin N → Type u} {Y' : Type u} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)] [Fintype Y']
    {p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ} {e o : S}
    (hp : ∀ s, IsProbDist (p s)) (hstab : IsSimpleStable p)
    (habs : IsDiscreteAbsCont (p e) (p o)) (φ : (∀ v : SeqVar N, seqSpace L A v) → Y')
    (k : Y' → ℝ) (w : ∀ v : SeqVar N, seqSpace (replaceTerminal L Y') A v) :
    gRecValue (mapDist (transformTerminal φ) (p o))
        (actStepCondProb (mapDist (transformTerminal φ) (p e)))
        (fun y ↦ k (cast (replaceTerminal_last L Y') y)) 0 w =
      ∑ x : ∀ v : SeqVar N, seqSpace L A v, p e x * k (φ x) := by
  have hst' := isSimpleStable_mapDist_transformTerminal hp hstab φ
  have hpe' := isProbDist_mapDist (transformTerminal φ) (hp e)
  have hpo' := isProbDist_mapDist (transformTerminal φ) (hp o)
  have habs' := isDiscreteAbsCont_mapDist_transformTerminal habs φ
  rw [gRecValue_zero_eq_of_isSimpleStable hst' hpe' hpo' habs' _ w, expectedConsequence_apply]
  classical
  simp_rw [mapDist_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (transformTerminal φ x)]
  · rw [ite_eq_left rfl, transformTerminal_inl_last_cast]
  · intro z _ hne; rw [ite_eq_right (Ne.symm hne), zero_mul]
  · exact fun hm ↦ (hm (Finset.mem_univ _)).elim
/-- Full-trajectory expected-loss identification under `IsSimpleStable p` and
`IsDiscreteAbsCont (p e) (p o)` for any trajectory-dependent real loss function `loss`. -/
theorem gRecValue_transformTerminal_loss_zero_eq {S : Type*} {L : Fin (N + 1) → Type u}
    {A : Fin N → Type u} [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]
    {p : S → (∀ v : SeqVar N, seqSpace L A v) → ℝ} {e o : S}
    (hp : ∀ s, IsProbDist (p s)) (hstab : IsSimpleStable p)
    (habs : IsDiscreteAbsCont (p e) (p o))
    (loss : (∀ v : SeqVar N, seqSpace L A v) → ℝ) :
    let Y' := ULift.{u} {r : ℝ // ∃ z, loss z = r}
    let φ : (∀ v : SeqVar N, seqSpace L A v) → Y' := fun z ↦ ⟨⟨loss z, z, rfl⟩⟩
    let _ : Fintype Y' := Fintype.ofEquiv (Finset.image loss Finset.univ)
      { toFun := fun r ↦ ⟨⟨r.1, let ⟨z, _, hz⟩ := Finset.mem_image.mp r.2; ⟨z, hz⟩⟩⟩
        invFun := fun y ↦ ⟨y.down.1, Finset.mem_image.mpr
          (let ⟨z, hz⟩ := y.down.2; ⟨z, Finset.mem_univ z, hz⟩)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    ∀ w : ∀ v : SeqVar N, seqSpace (replaceTerminal L Y') A v,
      @gRecValue N (replaceTerminal L Y') A _ _ (mapDist (transformTerminal φ) (p o))
          (actStepCondProb (mapDist (transformTerminal φ) (p e)))
          (fun y ↦ (cast (replaceTerminal_last L Y') y).down.1) 0 w =
        ∑ x : ∀ v : SeqVar N, seqSpace L A v, p e x * loss x := by
  intro Y' φ _ w
  exact gRecValue_transformTerminal_zero_eq hp hstab habs φ (fun y ↦ y.down.1) w
end TerminalTransformInvariance

end Papers.arxiv_1010_3425
