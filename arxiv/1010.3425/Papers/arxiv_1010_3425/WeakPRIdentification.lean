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

public import Papers.arxiv_1010_3425.WeakPotentialResponse

/-!
# Weak Potential-Response Identification (Corollary 10.4) and Section 10.2.1 Counterexample

Continuation of `WeakPotentialResponse` completing Section 10.2 of
`arXiv:1010.3425v1` (`apd_vd_reformatted.tex`) under standard Lean axioms:
- Response-marginal absolute continuity $\mathrm{Law}(Y_e) \ll \mathrm{Law}(Y_o)$ under
  Conditions 10.5, 10.6, and 10.7 (`isDiscreteAbsCont_weakExpRespDist`);
- Deterministic and general `G`-recursion Corollary 10.4 (`determGRecValue_zero_eq_weakExpRespDist`,
  `gRecValue_zero_eq_weakExpRespDist`);
- An explicit `N = 2` binary joint counterexample to the full-trajectory positivity conjunct of
  Theorem 10.3, jointly satisfying Conditions 10.1, 10.4, 10.5, 10.6, and 10.7 while refuting
  full-trajectory `IsDiscreteAbsCont` in both `potRegimeDist` and `fictitiousDist ... 0`.

## Main declarations

- **Response-marginal absolute continuity and Corollary 10.4**: `isDiscreteAbsCont_weakExpRespDist`,
  `determGRecValue_zero_eq_weakExpRespDist`, `gRecValue_zero_eq_weakExpRespDist`.
- **Section 10.2.1 Theorem 10.3 counterexample**: `potToWeakProj`, `weakErrataStrategy`,
  `weakErrataParam`, `weakErrataDist`, `weakErrataMarginalDist`, `weakErrataDist_counterexample`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:conn1}` (Theorem 10.3 and Corollary 10.4): `isDiscreteAbsCont_weakExpRespDist`,
  `determGRecValue_zero_eq_weakExpRespDist`, `gRecValue_zero_eq_weakExpRespDist`.

## Formalization notes

See `Papers/arxiv_1010_3425/README.md` (`## Formalization Notes` §1; `apd_vd_reformatted.tex`,
lines 2712–2717): `weakErrataDist_counterexample` exhibits a binary `N = 2` model satisfying
Conditions 10.1, 10.4, 10.5, 10.6, and 10.7 where `Definition 5.2` (`IsDiscreteAbsCont` over full
trajectories, claimed in Theorem 10.3) fails both for `potRegimeDist` and for
`fictitiousDist ... 0`, whereas `isBridgeDistSeq_fictitiousDist` and
`isDiscreteAbsCont_weakExpRespDist` hold sharply.
-/

public section

namespace Papers.arxiv_1010_3425

open Digraph ProbabilityTheory
open scoped BigOperators

/-! ### 1. Response-Marginal Absolute Continuity and Corollary 10.4 -/

section WeakPRIdentification
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
  [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]

/-- **Response-marginal absolute continuity ($\mathrm{Law}(Y_e) \ll \mathrm{Law}(Y_o)$)** under the
weak potential-response conditions (Conditions 10.5, 10.6, and 10.7). -/
theorem isDiscreteAbsCont_weakExpRespDist
    {p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ} (hp : IsProbDist p)
    {g : DynamicStrategy L A} (hcons : HasWeakPRDistConsistency p g)
    (hign : HasWeakPRSeqIgnorability p g) (heval : IsEvaluableStrategy (weakObsDist p) g) :
    IsDiscreteAbsCont (weakExpRespDist p)
      (mapDist (fun z : ∀ v : SeqVar N, seqSpace L A v ↦ z (Sum.inl (Fin.last N)))
        (weakObsDist p)) := by
  classical
  have hpo := isProbDist_weakObsDist hp
  have hpe := isProbDist_weakExpRespDist hp
  let proj : (∀ v : SeqVar N, seqSpace L A v) → L (Fin.last N) :=
    fun z ↦ z (Sum.inl (Fin.last N))
  have hm : IsProbDist (mapDist proj (weakObsDist p)) := isProbDist_mapDist _ hpo
  change IsDiscreteAbsCont (weakExpRespDist p) (mapDist proj (weakObsDist p))
  rw [isDiscreteAbsCont_iff_pointwise hpe hm]
  intro y₀ hy₀
  let y₀s : seqSpace L A (Sum.inl (Fin.last N)) := y₀
  obtain ⟨hB, hpos81⟩ := isBridgeDistSeq_fictitiousDist hp hcons hign heval
  let k : L (Fin.last N) → ℝ := fun y ↦ if y = y₀ then 1 else 0
  have hpos_m : ∀ (m : Fin (N + 1)) (x : ∀ v : SeqVar N, seqSpace L A v),
      0 < gRecValue (weakObsDist p) g.actionKernel k m x →
      0 < cylinderMarginal (weakObsDist p)
        (histAfterAct N m.1 ∪ {Sum.inl (Fin.last N)})
        (Function.update x (Sum.inl (Fin.last N)) y₀s) := by
    intro m; induction m using Fin.reverseInduction with
    | last =>
      intro x hx
      rw [gRecValue_last] at hx
      dsimp only at hx
      by_cases hγ : inGammaAfterAct (weakObsDist p) g.actionKernel N x
      · rw [gammaAfterAct_of_inGammaAfterAct hγ, one_mul] at hx
        have hnot : Sum.inl (Fin.last N) ∉ histAfterAct N N := by simp
        rw [condConsequence_step hpo.nonneg _ hnot x] at hx
        have hk_single : ∀ y : seqSpace L A (Sum.inl (Fin.last N)),
            (cylinderMarginal (weakObsDist p) (insert (Sum.inl (Fin.last N)) (histAfterAct N N))
                (Function.update x (Sum.inl (Fin.last N)) y) /
              cylinderMarginal (weakObsDist p) (histAfterAct N N) x) *
            condConsequence (weakObsDist p) (fun z ↦ k (z (Sum.inl (Fin.last N))))
              (insert (Sum.inl (Fin.last N)) (histAfterAct N N))
              (Function.update x (Sum.inl (Fin.last N)) y) =
            if y = y₀s then
              cylinderMarginal (weakObsDist p) (insert (Sum.inl (Fin.last N)) (histAfterAct N N))
                  (Function.update x (Sum.inl (Fin.last N)) y₀s) /
                cylinderMarginal (weakObsDist p) (histAfterAct N N) x else 0 := fun y ↦ by
          by_cases hy : y = y₀s
          · rw [ite_eq_left hy, hy]
            have hky :
                k ((Function.update x (Sum.inl (Fin.last N)) y₀s) (Sum.inl (Fin.last N))) = 1 := by
              rw [Function.update_self]
              change (if y₀ = y₀ then (1 : ℝ) else 0) = 1
              exact ite_eq_left rfl
            have hcc : condConsequence (weakObsDist p) (fun z ↦ k (z (Sum.inl (Fin.last N))))
                (insert (Sum.inl (Fin.last N)) (histAfterAct N N))
                (Function.update x (Sum.inl (Fin.last N)) y₀s) =
                if cylinderMarginal (weakObsDist p)
                    (insert (Sum.inl (Fin.last N)) (histAfterAct N N))
                    (Function.update x (Sum.inl (Fin.last N)) y₀s) = 0 then 0 else 1 := by
              rw [condConsequence_apply, insert_last_histAfterAct, cylinderMarginal_univ,
                cylinderMarginal_univ, hky, mul_one]
              split_ifs with h0
              · rw [h0, div_zero]
              · exact div_self h0
            split_ifs at hcc with h0
            · rw [h0, zero_div]; exact zero_mul _
            · rw [hcc, mul_one]
          · rw [ite_eq_right hy]
            have hky :
                k ((Function.update x (Sum.inl (Fin.last N)) y) (Sum.inl (Fin.last N))) = 0 := by
              rw [Function.update_self]
              exact ite_eq_right (show (y : L (Fin.last N)) ≠ y₀ from hy)
            have hcc0 : condConsequence (weakObsDist p) (fun z ↦ k (z (Sum.inl (Fin.last N))))
                (insert (Sum.inl (Fin.last N)) (histAfterAct N N))
                (Function.update x (Sum.inl (Fin.last N)) y) = 0 := by
              rw [condConsequence_apply, insert_last_histAfterAct, cylinderMarginal_univ,
                cylinderMarginal_univ, hky, mul_zero, zero_div]
            rw [hcc0, mul_zero]
        simp_rw [hk_single] at hx
        rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ y₀s)] at hx
        have hnum_pos : 0 < cylinderMarginal (weakObsDist p)
            (insert (Sum.inl (Fin.last N)) (histAfterAct N N))
            (Function.update x (Sum.inl (Fin.last N)) y₀s) := by
          by_contra! hle
          rw [le_antisymm hle (cylinderMarginal_nonneg hpo.nonneg _ _), zero_div] at hx
          exact lt_irrefl 0 hx
        rwa [Fin.val_last, Set.union_comm, Set.singleton_union]
      · rw [gammaAfterAct_of_not_inGammaAfterAct hγ, zero_mul] at hx
        exact (lt_irrefl 0 hx).elim
    | cast j ih =>
      intro x hx
      rw [gRecValue_castSucc] at hx
      obtain ⟨l, -, a, -, hterm⟩ : ∃ l ∈ (Finset.univ : Finset (L j.castSucc)),
          ∃ a ∈ (Finset.univ : Finset (A j)),
            0 < obsStepCondProb (weakObsDist p) j.castSucc
                  (Function.update x (Sum.inl j.castSucc) l) *
              g.actionKernel j
                (Function.update (Function.update x (Sum.inl j.castSucc) l) (Sum.inr j) a) *
              gRecValue (weakObsDist p) g.actionKernel k j.succ
                (Function.update (Function.update x (Sum.inl j.castSucc) l) (Sum.inr j) a) := by
        by_contra! hall
        have hle : gRecStep (weakObsDist p) g.actionKernel j
            (gRecValue (weakObsDist p) g.actionKernel k j.succ) x ≤ 0 := by
          rw [gRecStep_apply]
          exact Finset.sum_nonpos fun l hl ↦ Finset.sum_nonpos fun a ha ↦ hall l hl a ha
        exact absurd hx (not_lt_of_ge hle)
      let ls : seqSpace L A (Sum.inl j.castSucc) := l
      let as : seqSpace L A (Sum.inr j) := a
      set xla := Function.update (Function.update x (Sum.inl j.castSucc) ls) (Sum.inr j) as
      have hrec_pos : 0 < gRecValue (weakObsDist p) g.actionKernel k j.succ xla := by
        by_contra! hle
        have h12 : 0 ≤ obsStepCondProb (weakObsDist p) j.castSucc
            (Function.update x (Sum.inl j.castSucc) ls) * g.actionKernel j xla :=
          mul_nonneg (obsStepCondProb_nonneg hpo.nonneg j.castSucc _)
            (g.actionKernel_nonneg j xla)
        exact absurd (mul_nonpos_of_nonneg_of_nonpos h12 hle) (not_le_of_gt hterm)
      have ih_pos := ih xla hrec_pos
      have hsub : histAfterAct N j.castSucc.1 ∪ {Sum.inl (Fin.last N)} ⊆
          histAfterAct N j.succ.1 ∪ {Sum.inl (Fin.last N)} :=
        Set.union_subset_union_left _ (histAfterAct_mono (by simp [Fin.val_castSucc, Fin.val_succ]))
      have hpos_j := ih_pos.trans_le (cylinderMarginal_mono_subset hpo.nonneg hsub _)
      have hag : ∀ v ∈ histAfterAct N j.castSucc.1 ∪ {Sum.inl (Fin.last N)},
          Function.update xla (Sum.inl (Fin.last N)) y₀s v =
          Function.update x (Sum.inl (Fin.last N)) y₀s v := fun v hv ↦ by
        rcases hv with hv | rfl
        · have hv_ne : v ≠ Sum.inl (Fin.last N) := fun h ↦ by
            subst h; simp only [inl_mem_histAfterAct_iff, Fin.val_last] at hv; omega
          have hv_l : v ≠ Sum.inl j.castSucc := fun h ↦ by
            subst h; simp at hv
          have hv_a : v ≠ Sum.inr j := fun h ↦ by
            subst h; simp at hv
          rw [Function.update_of_ne hv_ne, Function.update_of_ne hv_ne]
          exact (Function.update_of_ne hv_a _ _).trans (Function.update_of_ne hv_l _ _)
        · rw [Function.update_self, Function.update_self]
      rwa [dependsOn_cylinderMarginal _ _ hag] at hpos_j
  let x₀ := hpo.nonempty.some
  have hg_pos : 0 < gRecValue (weakObsDist p) g.actionKernel k 0 x₀ := by
    rwa [gRecValue_zero_indicator hpo (isActionKernelSpec_actionKernel g) hpos81 hB y₀ x₀]
  have hm0 := hpos_m 0 x₀ hg_pos
  rw [Fin.val_zero, histAfterAct_zero, Set.empty_union] at hm0
  have hset : proj ⁻¹' {y₀} = {z | ∀ v ∈ ({Sum.inl (Fin.last N)} : Set (SeqVar N)),
      z v = Function.update x₀ (Sum.inl (Fin.last N)) y₀s v} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, forall_eq]
    rw [Function.update_self]
    exact Iff.rfl
  rw [mapDist_eq_eventProb, hset, ← cylinderMarginal_eq_eventProb]
  exact hm0

/-- **Corollary 10.4**: under `IsProbDist p`, `HasWeakPRDistConsistency`,
`HasWeakPRSeqIgnorability`, and `IsEvaluableStrategy` (Conditions 10.5–10.7), deterministic
`G`-recursion `determGRecValue (weakObsDist p) g k 0 l` identifies `E{k(Y_e)}`. -/
theorem determGRecValue_zero_eq_weakExpRespDist
    {p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ} (hp : IsProbDist p)
    {g : DynamicStrategy L A} (hcons : HasWeakPRDistConsistency p g)
    (hign : HasWeakPRSeqIgnorability p g) (heval : IsEvaluableStrategy (weakObsDist p) g)
    (k : L (Fin.last N) → ℝ) (l : ∀ i : Fin (N + 1), L i) :
    determGRecValue (weakObsDist p) g k 0 l = ∑ y : L (Fin.last N), weakExpRespDist p y * k y := by
  obtain ⟨hB, hpos⟩ := isBridgeDistSeq_fictitiousDist hp hcons hign heval
  let x₀ := (isProbDist_weakObsDist hp).nonempty.some
  rw [determGRecValue_zero_eq_gRecValue_zero (weakObsDist_nonneg hp.nonneg) g k l x₀]
  exact gRecValue_zero_eq (isProbDist_weakObsDist hp) (isActionKernelSpec_actionKernel g) hpos hB k
    x₀

/-- Observable `G`-recursion form of Corollary 10.4 using `gRecValue`. -/
theorem gRecValue_zero_eq_weakExpRespDist
    {p : (∀ q : WeakPotRespVar N, weakPotRespSpace L A q) → ℝ} (hp : IsProbDist p)
    {g : DynamicStrategy L A} (hcons : HasWeakPRDistConsistency p g)
    (hign : HasWeakPRSeqIgnorability p g) (heval : IsEvaluableStrategy (weakObsDist p) g)
    (k : L (Fin.last N) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    gRecValue (weakObsDist p) g.actionKernel k 0 x =
      ∑ y : L (Fin.last N), weakExpRespDist p y * k y := by
  obtain ⟨hB, hpos⟩ := isBridgeDistSeq_fictitiousDist hp hcons hign heval
  exact gRecValue_zero_eq (isProbDist_weakObsDist hp) (isActionKernelSpec_actionKernel g)
    hpos hB k x

end WeakPRIdentification

/-! ### 2. Section 10.2.1 Theorem 10.3 Counterexample -/

section WeakPRErrataCounterexample
universe u

/-- Projects a full `PotRespVar N` configuration onto `(L̄_{o,N}, Ā_{o,N}, Y_o, Y_e)` of
`WeakPotRespVar N`. -/
@[expose] def potToWeakProj {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    (ω : ∀ q : PotRespVar N, potRespSpace L A q) :
    ∀ q : WeakPotRespVar N, weakPotRespSpace L A q
  | none => ω (true, Sum.inl (Fin.last N))
  | some v => ω (false, v)

@[simp, grind =] lemma potToWeakProj_none {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    (ω : ∀ q : PotRespVar N, potRespSpace L A q) :
    potToWeakProj ω none = ω (true, Sum.inl (Fin.last N)) := rfl

@[simp, grind =] lemma potToWeakProj_some {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
    (ω : ∀ q : PotRespVar N, potRespSpace L A q) (v : SeqVar N) :
    potToWeakProj ω (some v) = ω (false, v) := rfl

/-- Constant static strategy `g₁ = g₂ = false` used in the Section 10.2 counterexample. -/
@[expose] def weakErrataStrategy : DynamicStrategy (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) :=
  DynamicStrategy.static (fun _ ↦ false)

/-- Parameterization of the `16` support points `(l₁, a₁, y, a₂) : Fin 4 → Bool` into
`PotRespVar 2` with `L_{o,1} = L_{e,1} = l₁`, `A_{o,1} = a₁`, `L_{o,2} = L_{e,2} = (a₁ == y)`,
`A_{o,2} = a₂`, `Y_o = Y_e = y`, and `A_{e,1} = A_{e,2} = false`. -/
@[expose] def weakErrataParam (t : Fin 4 → Bool) :
    ∀ q : PotRespVar 2, potRespSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) q
  | (false, Sum.inl 0) => t 0
  | (false, Sum.inr 0) => t 1
  | (false, Sum.inl 1) => (t 1 == t 2)
  | (false, Sum.inr 1) => t 3
  | (false, Sum.inl 2) => t 2
  | (true, Sum.inl 0) => t 0
  | (true, Sum.inr 0) => false
  | (true, Sum.inl 1) => (t 1 == t 2)
  | (true, Sum.inr 1) => false
  | (true, Sum.inl 2) => t 2

/-- Explicit `N = 2` joint binary potential-response distribution weighting the `16` configurations
`weakErrataParam t` uniformly at `1 / 16` (see `Papers/arxiv_1010_3425/README.md`,
`## Formalization Notes` §1). -/
@[expose] noncomputable def weakErrataDist :
    (∀ q : PotRespVar 2, potRespSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) q) → ℝ :=
  mapDist weakErrataParam (fun _ : Fin 4 → Bool ↦ (1 / 16 : ℝ))

/-- Induced weak potential-response distribution on `WeakPotRespVar 2` from `weakErrataDist`. -/
@[expose] noncomputable def weakErrataMarginalDist :
    (∀ q : WeakPotRespVar 2, weakPotRespSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) q) →
      ℝ :=
  mapDist potToWeakProj weakErrataDist

private lemma isProbDist_unif4 : IsProbDist (fun _ : Fin 4 → Bool ↦ (1 / 16 : ℝ)) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  have hc : Fintype.card (Fin 4 → Bool) = 16 := by decide
  rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]; norm_num

private lemma mem_support_weakErrataDist {ω} (hω : 0 < weakErrataDist ω) :
    ∃ t : Fin 4 → Bool, weakErrataParam t = ω := by
  classical
  by_contra! hne
  rw [weakErrataDist, mapDist_apply] at hω
  have h0 : (∑ t : Fin 4 → Bool, if weakErrataParam t = ω then (1 / 16 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ ite_eq_right (hne t)
  linarith

private lemma mem_support_weakErrataMarginal {ω} (hω : 0 < weakErrataMarginalDist ω) :
    ∃ t : Fin 4 → Bool, potToWeakProj (weakErrataParam t) = ω := by
  classical
  rw [weakErrataMarginalDist, weakErrataDist, mapDist_comp] at hω
  by_contra! hne
  rw [mapDist_apply] at hω
  simp only [Function.comp_apply] at hω
  have h0 : (∑ t : Fin 4 → Bool, if potToWeakProj (weakErrataParam t) = ω then
      (1 / 16 : ℝ) else 0) = 0 := Finset.sum_eq_zero fun t _ ↦ ite_eq_right (hne t)
  linarith

/-- **Section 10.2.1 Theorem 10.3 counterexample**: `weakErrataDist` and its weak projection
`weakErrataMarginalDist` jointly satisfy `HasStrategyConstraint` (equation (53)), `HasPRPositivity`
(Condition 10.1), `HasWeakPRPointwiseConsistency` (Condition 10.4), `HasWeakPRSeqIgnorability`
(Condition 10.5), `HasWeakPRDistConsistency` (Condition 10.6), and `IsEvaluableStrategy`
(Condition 10.7), and satisfy response-marginal `IsDiscreteAbsCont`, while full-trajectory
`IsDiscreteAbsCont` (`Definition 5.2`) fails both for `potRegimeDist` and for
`fictitiousDist ... 0`. -/
theorem weakErrataDist_counterexample :
    IsProbDist weakErrataDist ∧
      HasStrategyConstraint weakErrataDist weakErrataStrategy ∧
      HasPRPositivity weakErrataDist weakErrataStrategy ∧
      IsProbDist weakErrataMarginalDist ∧
      HasWeakPRPointwiseConsistency weakErrataMarginalDist weakErrataStrategy ∧
      HasWeakPRSeqIgnorability weakErrataMarginalDist weakErrataStrategy ∧
      HasWeakPRDistConsistency weakErrataMarginalDist weakErrataStrategy ∧
      IsEvaluableStrategy (weakObsDist weakErrataMarginalDist) weakErrataStrategy ∧
      IsDiscreteAbsCont (weakExpRespDist weakErrataMarginalDist)
        (mapDist (fun z : ∀ v : SeqVar 2,
          seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v ↦ z (Sum.inl (Fin.last 2)))
          (weakObsDist weakErrataMarginalDist)) ∧
      ¬ IsDiscreteAbsCont (potRegimeDist weakErrataDist true)
          (potRegimeDist weakErrataDist false) ∧
      ¬ IsDiscreteAbsCont (fictitiousDist weakErrataMarginalDist weakErrataStrategy 0)
          (weakObsDist weakErrataMarginalDist) := by
  classical
  have hp : IsProbDist weakErrataDist := isProbDist_mapDist _ isProbDist_unif4
  have hpm : IsProbDist weakErrataMarginalDist := isProbDist_mapDist _ hp
  have hds : HasStrategyConstraint weakErrataDist weakErrataStrategy := fun ω hω j ↦ by
    obtain ⟨t, rfl⟩ := mem_support_weakErrataDist hω
    fin_cases j <;> rfl
  have hpos : HasPRPositivity weakErrataDist weakErrataStrategy := fun l _ ↦ by
    let t : Fin 4 → Bool := ![l 0, false, !(l 1), false]
    have hmatch : ∀ v ∈ histAfterAct 2 2,
        weakErrataParam t (false, v) = weakErrataStrategy.traj l v := fun v hv ↦ by
      rcases v with i | j
      · have hi := inl_mem_histAfterAct_iff.mp hv
        fin_cases i
        · rfl
        · simp [t, weakErrataParam]; cases (l 1) <;> rfl
        · dsimp only at hi; omega
      · fin_cases j <;> rfl
    rw [cylinderMarginal_potRegimeDist_traj, cylinderMarginal_eq_eventProb,
      weakErrataDist, eventProb_mapDist, eventProb_apply]
    have hle : (1 / 16 : ℝ) ≤ ∑ s : Fin 4 → Bool,
        if s ∈ weakErrataParam ⁻¹' {ω | ∀ q ∈ inRegime false (histAfterAct 2 2),
            ω q = potStrategyConfig weakErrataStrategy l q}
        then (1 / 16 : ℝ) else 0 := by
      refine (Finset.single_le_sum
        (f := fun s : Fin 4 → Bool ↦ if s ∈ weakErrataParam ⁻¹'
          {ω | ∀ q ∈ inRegime false (histAfterAct 2 2),
            ω q = potStrategyConfig weakErrataStrategy l q}
          then (1 / 16 : ℝ) else 0)
        (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ t)).trans_eq' ?_
      rw [ite_eq_left]
      rintro ⟨b, v⟩ hq
      obtain ⟨rfl, hv⟩ := mem_inRegime_iff.mp hq
      exact hmatch v hv
    exact lt_of_lt_of_le (by norm_num) hle
  have hpc : HasWeakPRPointwiseConsistency weakErrataMarginalDist weakErrataStrategy :=
    fun ω hω _ ↦ by
      obtain ⟨t, rfl⟩ := mem_support_weakErrataMarginal hω
      rfl
  have hcons := hpc.hasWeakPRDistConsistency hpm.nonneg
  have heval : IsEvaluableStrategy (weakObsDist weakErrataMarginalDist) weakErrataStrategy := by
    intro j l _
    let t : Fin 4 → Bool := ![l 0, false, !(l 1), false]
    have hmatch : ∀ v ∈ histAfterAct 2 (j.1 + 1),
        potToWeakProj (weakErrataParam t) (some v) = weakErrataStrategy.traj l v := fun v hv ↦ by
      rcases v with i | r
      · have hi : i.1 < 2 := lt_of_lt_of_le (inl_mem_histAfterAct_iff.mp hv) j.2
        fin_cases i
        · rfl
        · simp [t, weakErrataParam]
        · dsimp only at hi; omega
      · fin_cases r <;> rfl
    rw [weakObsDist_def, cylinderMarginal_eq_eventProb, eventProb_mapDist, weakErrataMarginalDist,
      weakErrataDist, mapDist_comp, eventProb_mapDist, eventProb_apply]
    have hle : (1 / 16 : ℝ) ≤ ∑ s : Fin 4 → Bool,
        if s ∈ ((fun ω v ↦ ω (some v)) ∘ (potToWeakProj ∘ weakErrataParam)) ⁻¹'
          {x | ∀ v ∈ histAfterAct 2 (j.1 + 1), x v = weakErrataStrategy.traj l v}
        then (1 / 16 : ℝ) else 0 := by
      refine (Finset.single_le_sum
        (f := fun s : Fin 4 → Bool ↦
          if s ∈ ((fun ω v ↦ ω (some v)) ∘ (potToWeakProj ∘ weakErrataParam)) ⁻¹'
            {x | ∀ v ∈ histAfterAct 2 (j.1 + 1), x v = weakErrataStrategy.traj l v}
          then (1 / 16 : ℝ) else 0)
        (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ t)).trans_eq' ?_
      rw [ite_eq_left]; exact hmatch
    exact lt_of_lt_of_le (by norm_num) hle
  have hign : HasWeakPRSeqIgnorability weakErrataMarginalDist weakErrataStrategy := by
    intro j l z₁ z₂
    let φ := potToWeakProj ∘ weakErrataParam
    have hm : weakErrataMarginalDist = mapDist φ (fun _ : Fin 4 → Bool ↦ (1 / 16 : ℝ)) := by
      rw [weakErrataMarginalDist, weakErrataDist, mapDist_comp]
    rw [hm, eventProb_mapDist, eventProb_mapDist, eventProb_mapDist, eventProb_mapDist]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [Fin.val_zero]
      let u : Fin 4 → Bool := ![l 0, z₁ (some (Sum.inr 0)), z₂ none, false]
      have huni := pointCondIndep_uniform (V := Fin 4) (α := fun _ ↦ Bool) (1 / 16 : ℝ)
        (A := {1}) (B := {2}) (C := {0})
        (Set.disjoint_singleton.mpr (by norm_num [Fin.ext_iff]))
        (Set.disjoint_singleton.mpr (by norm_num [Fin.ext_iff]))
        (Set.disjoint_singleton.mpr (by norm_num [Fin.ext_iff])) u u u
      have hC_eq : ∀ s : Fin 4 → Bool,
          (∀ q ∈ Option.some '' histBeforeAct 2 0,
            φ s q = weakObsConfig (weakErrataStrategy.traj l) (l (Fin.last 2)) q) ↔
          (∀ r ∈ ({0} : Set (Fin 4)), s r = u r) := fun s ↦ by
        refine ⟨fun h r hr ↦ ?_, fun h q hq ↦ ?_⟩
        · rw [Set.mem_singleton_iff.mp hr]
          exact h (some (Sum.inl 0)) ⟨Sum.inl 0, by simp, rfl⟩
        · obtain ⟨v, hv, rfl⟩ := hq
          rcases v with i | r
          · have hi0 : i = 0 := Fin.ext (by simpa using inl_mem_histBeforeAct_iff.mp hv)
            subst hi0; exact h 0 rfl
          · exact absurd (inr_mem_histBeforeAct_iff.mp hv) (by simp)
      have hA_eq : ∀ s : Fin 4 → Bool,
          (∀ q ∈ ({some (Sum.inr 0)} : Set (WeakPotRespVar 2)), φ s q = z₁ q) ↔
          (∀ r ∈ ({1} : Set (Fin 4)), s r = u r) := fun s ↦ by
        simp only [Set.mem_singleton_iff, forall_eq]; exact Iff.rfl
      have hB_eq : ∀ s : Fin 4 → Bool,
          (∀ q ∈ ({none} : Set (WeakPotRespVar 2)), φ s q = z₂ q) ↔
          (∀ r ∈ ({2} : Set (Fin 4)), s r = u r) := fun s ↦ by
        simp only [Set.mem_singleton_iff, forall_eq]; exact Iff.rfl
      have hpre1 : φ ⁻¹' {ω | (∀ q ∈ ({some (Sum.inr 0)} : Set (WeakPotRespVar 2)), ω q = z₁ q) ∧
            (∀ q ∈ ({none} : Set (WeakPotRespVar 2)), ω q = z₂ q) ∧
            (∀ q ∈ Option.some '' histBeforeAct 2 0,
              ω q = weakObsConfig (weakErrataStrategy.traj l) (l (Fin.last 2)) q)} =
          {s | (∀ r ∈ ({1} : Set (Fin 4)), s r = u r) ∧ (∀ r ∈ ({2} : Set (Fin 4)), s r = u r) ∧
            ∀ r ∈ ({0} : Set (Fin 4)), s r = u r} := by
        ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hA_eq, hB_eq, hC_eq]
      have hpre2 : φ ⁻¹' {ω | ∀ q ∈ Option.some '' histBeforeAct 2 0,
            ω q = weakObsConfig (weakErrataStrategy.traj l) (l (Fin.last 2)) q} =
          {s | ∀ r ∈ ({0} : Set (Fin 4)), s r = u r} := by
        ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hC_eq]
      have hpre3 : φ ⁻¹' {ω | (∀ q ∈ ({some (Sum.inr 0)} : Set (WeakPotRespVar 2)), ω q = z₁ q) ∧
            ∀ q ∈ Option.some '' histBeforeAct 2 0,
              ω q = weakObsConfig (weakErrataStrategy.traj l) (l (Fin.last 2)) q} =
          {s | (∀ r ∈ ({1} : Set (Fin 4)), s r = u r) ∧ ∀ r ∈ ({0} : Set (Fin 4)), s r = u r} := by
        ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hA_eq, hC_eq]
      have hpre4 : φ ⁻¹' {ω | (∀ q ∈ ({none} : Set (WeakPotRespVar 2)), ω q = z₂ q) ∧
            ∀ q ∈ Option.some '' histBeforeAct 2 0,
              ω q = weakObsConfig (weakErrataStrategy.traj l) (l (Fin.last 2)) q} =
          {s | (∀ r ∈ ({2} : Set (Fin 4)), s r = u r) ∧ ∀ r ∈ ({0} : Set (Fin 4)), s r = u r} := by
        ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hB_eq, hC_eq]
      rw [hpre1, hpre2, hpre3, hpre4]; exact huni
    · simp only [Fin.val_one]
      by_cases hy : (false == z₂ none) = l 1
      · have hB_of_C : ∀ s : Fin 4 → Bool,
            (∀ q ∈ Option.some '' histBeforeAct 2 1,
              φ s q = weakObsConfig (weakErrataStrategy.traj l) (l (Fin.last 2)) q) →
            φ s none = z₂ none := fun s hC ↦ by
          have hs1 : s 1 = false := hC (some (Sum.inr 0)) ⟨Sum.inr 0, by simp, rfl⟩
          have hsl₂ : (s 1 == s 2) = l 1 := hC (some (Sum.inl 1)) ⟨Sum.inl 1, by simp, rfl⟩
          change s 2 = z₂ none
          rw [hs1] at hsl₂
          cases h2 : s 2 <;> cases hz : z₂ none <;> simp_all
        have hBC : φ ⁻¹' {ω | (∀ q ∈ ({none} : Set (WeakPotRespVar 2)), ω q = z₂ q) ∧
              ∀ q ∈ Option.some '' histBeforeAct 2 1,
                ω q = weakObsConfig (weakErrataStrategy.traj l) (l (Fin.last 2)) q} =
            φ ⁻¹' {ω | ∀ q ∈ Option.some '' histBeforeAct 2 1,
              ω q = weakObsConfig (weakErrataStrategy.traj l) (l (Fin.last 2)) q} := by
          ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
          exact ⟨And.right, fun h ↦ ⟨hB_of_C s h, h⟩⟩
        have hABC : φ ⁻¹' {ω | (∀ q ∈ ({some (Sum.inr 1)} : Set (WeakPotRespVar 2)), ω q = z₁ q) ∧
              (∀ q ∈ ({none} : Set (WeakPotRespVar 2)), ω q = z₂ q) ∧
              ∀ q ∈ Option.some '' histBeforeAct 2 1,
                ω q = weakObsConfig (weakErrataStrategy.traj l) (l (Fin.last 2)) q} =
            φ ⁻¹' {ω | (∀ q ∈ ({some (Sum.inr 1)} : Set (WeakPotRespVar 2)), ω q = z₁ q) ∧
              ∀ q ∈ Option.some '' histBeforeAct 2 1,
                ω q = weakObsConfig (weakErrataStrategy.traj l) (l (Fin.last 2)) q} := by
          ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq]
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hB_of_C s h3, h3⟩⟩
        rw [hABC, hBC]
      · have hBC0 : φ ⁻¹' {ω | (∀ q ∈ ({none} : Set (WeakPotRespVar 2)), ω q = z₂ q) ∧
              ∀ q ∈ Option.some '' histBeforeAct 2 1,
                ω q = weakObsConfig (weakErrataStrategy.traj l) (l (Fin.last 2)) q} = ∅ := by
          ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hB, hC⟩
          have hs1 : s 1 = false := hC (some (Sum.inr 0)) ⟨Sum.inr 0, by simp, rfl⟩
          have hsl₂ : (s 1 == s 2) = l 1 := hC (some (Sum.inl 1)) ⟨Sum.inl 1, by simp, rfl⟩
          have hs2 : s 2 = z₂ none := hB
          rw [hs1, hs2] at hsl₂; exact hy hsl₂
        have hABC0 : φ ⁻¹' {ω | (∀ q ∈ ({some (Sum.inr 1)} : Set (WeakPotRespVar 2)), ω q = z₁ q) ∧
              (∀ q ∈ ({none} : Set (WeakPotRespVar 2)), ω q = z₂ q) ∧
              ∀ q ∈ Option.some '' histBeforeAct 2 1,
                ω q = weakObsConfig (weakErrataStrategy.traj l) (l (Fin.last 2)) q} = ∅ := by
          ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, forall_eq,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hB, hC⟩
          have hmem : s ∈ φ ⁻¹' {ω | (∀ q ∈ ({none} : Set (WeakPotRespVar 2)), ω q = z₂ q) ∧
              ∀ q ∈ Option.some '' histBeforeAct 2 1,
                ω q = weakObsConfig (weakErrataStrategy.traj l) (l (Fin.last 2)) q} :=
            ⟨fun _ hq ↦ by cases hq; exact hB, hC⟩
          rw [hBC0] at hmem; exact hmem
        rw [hABC0, hBC0, eventProb_empty, zero_mul, mul_zero]
  let x₀ : ∀ v : SeqVar 2, seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v :=
    fun | Sum.inl 0 => false | Sum.inl 1 => true | Sum.inl 2 => true | Sum.inr _ => false
  let t₀ : Fin 4 → Bool := ![false, true, true, false]
  have hpo0 : potRegimeDist weakErrataDist false x₀ = 0 := by
    rw [potRegimeDist_def, mapDist_apply]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    by_cases hω : 0 < weakErrataDist ω
    · obtain ⟨t, rfl⟩ := mem_support_weakErrataDist hω
      refine ite_eq_right fun hproj ↦ ?_
      have ha₁ : t 1 = false := congrFun hproj (Sum.inr 0)
      have hy : t 2 = true := congrFun hproj (Sum.inl 2)
      have hl₂ : (t 1 == t 2) = true := congrFun hproj (Sum.inl 1)
      rw [ha₁, hy] at hl₂; cases hl₂
    · have h0 : weakErrataDist ω = 0 :=
        le_antisymm (le_of_not_gt hω)
          (by rw [weakErrataDist, mapDist_apply]
              exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
      simp [h0]
  have hpe_pos : 0 < potRegimeDist weakErrataDist true x₀ := by
    rw [potRegimeDist_def, mapDist_apply]
    have hle : weakErrataDist (weakErrataParam t₀) ≤
        ∑ ω, if (fun v ↦ ω (true, v)) = x₀ then weakErrataDist ω else 0 := by
      refine (Finset.single_le_sum (f := fun ω ↦ if (fun v ↦ ω (true, v)) = x₀ then
          weakErrataDist ω else 0)
        (fun ω _ ↦ by
          split_ifs
          · rw [weakErrataDist, mapDist_apply]
            exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
          · exact le_rfl)
        (Finset.mem_univ (weakErrataParam t₀))).trans_eq' (by
          rw [ite_eq_left (funext fun v ↦ by
            rcases v with i | j <;> [fin_cases i; fin_cases j] <;> rfl)])
    have hwt : 0 < weakErrataDist (weakErrataParam t₀) := by
      rw [weakErrataDist, mapDist_apply]
      have hle2 : (1 / 16 : ℝ) ≤ ∑ s : Fin 4 → Bool,
          if weakErrataParam s = weakErrataParam t₀ then (1 / 16 : ℝ) else 0 :=
        (Finset.single_le_sum (f := fun s : Fin 4 → Bool ↦
            if weakErrataParam s = weakErrataParam t₀ then (1 / 16 : ℝ) else 0)
          (fun _ _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ t₀)).trans_eq' (by simp)
      exact lt_of_lt_of_le (by norm_num) hle2
    exact lt_of_lt_of_le hwt hle
  have hfict_pos : 0 < fictitiousDist weakErrataMarginalDist weakErrataStrategy 0 x₀ := by
    rw [fictitiousDist_def, mapDist_apply, weakErrataMarginalDist, weakErrataDist, mapDist_comp]
    have hproj_eq : fictitiousProj weakErrataStrategy 0 (potToWeakProj (weakErrataParam t₀)) = x₀ :=
      funext fun v ↦ by rcases v with i | j <;> [fin_cases i; fin_cases j] <;> rfl
    have hle : mapDist (potToWeakProj ∘ weakErrataParam) (fun _ : Fin 4 → Bool ↦ (1 / 16 : ℝ))
          (potToWeakProj (weakErrataParam t₀)) ≤
        ∑ ω, if fictitiousProj weakErrataStrategy 0 ω = x₀ then
          mapDist (potToWeakProj ∘ weakErrataParam)
            (fun _ : Fin 4 → Bool ↦ (1 / 16 : ℝ)) ω else 0 :=
      (Finset.single_le_sum (f := fun ω ↦ if fictitiousProj weakErrataStrategy 0 ω = x₀ then
          mapDist (potToWeakProj ∘ weakErrataParam)
            (fun _ : Fin 4 → Bool ↦ (1 / 16 : ℝ)) ω else 0)
        (fun ω _ ↦ by
          split_ifs
          · rw [mapDist_apply]
            exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
          · exact le_rfl)
        (Finset.mem_univ (potToWeakProj (weakErrataParam t₀)))).trans_eq'
        (by rw [ite_eq_left hproj_eq])
    have hwt : 0 < mapDist (potToWeakProj ∘ weakErrataParam)
        (fun _ : Fin 4 → Bool ↦ (1 / 16 : ℝ)) (potToWeakProj (weakErrataParam t₀)) := by
      rw [mapDist_apply]
      have hle2 : (1 / 16 : ℝ) ≤ ∑ s : Fin 4 → Bool,
          if (potToWeakProj ∘ weakErrataParam) s = potToWeakProj (weakErrataParam t₀) then
            (1 / 16 : ℝ) else 0 :=
        (Finset.single_le_sum (f := fun s : Fin 4 → Bool ↦
          if (potToWeakProj ∘ weakErrataParam) s = potToWeakProj (weakErrataParam t₀) then
            (1 / 16 : ℝ) else 0) (fun _ _ ↦ by split_ifs <;> norm_num)
          (Finset.mem_univ t₀)).trans_eq' (by simp)
      exact lt_of_lt_of_le (by norm_num) hle2
    exact lt_of_lt_of_le hwt hle
  have hobs_eq : weakObsDist weakErrataMarginalDist = potRegimeDist weakErrataDist false := by
    rw [weakObsDist_def, weakErrataMarginalDist, mapDist_comp, potRegimeDist_def]; rfl
  refine ⟨hp, hds, hpos, hpm, hpc, hign, hcons, heval,
    isDiscreteAbsCont_weakExpRespDist hpm hcons hign heval, ?_, ?_⟩
  · intro habs
    have h0 := (isDiscreteAbsCont_iff_pointwise (isProbDist_potRegimeDist hp true)
      (isProbDist_potRegimeDist hp false)).mp habs x₀ hpe_pos
    rw [hpo0] at h0; exact lt_irrefl 0 h0
  · intro habs
    have h0 := (isDiscreteAbsCont_iff_pointwise
      (isProbDist_mapDist _ hpm) (isProbDist_weakObsDist hpm)).mp habs x₀ hfict_pos
    rw [hobs_eq, hpo0] at h0; exact lt_irrefl 0 h0

end WeakPRErrataCounterexample

end Papers.arxiv_1010_3425
