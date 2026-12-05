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


public import Papers.arxiv_1010_3425.PotentialResponse
public import Papers.arxiv_1010_3425.SimpleStabilityBridge

/-!
# Potential-Response `G`-Recursion Identification and Non-Static Binary Witness

Formalization of `G`-recursion and deterministic `G`-recursion outcome identification for
simultaneous potential-response models together with an explicit non-static `N = 2` binary
witness jointly
satisfying functional strategy determinism, positivity, consistency, sequential ignorability, and
`G`-recursion identification under standard Lean axioms.

## Main declarations

- **Outcome identification**: `determGRecValue_zero_eq_potRegimeDist`,
  `gRecValue_zero_eq_potRegimeDist`.
- **Non-static `N = 2` witness**: `potMatchStrategy`, `potMatchDist`,
  `exists_nonStatic_potResp_stability_witness`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:stablerobins}`, `\label{eq:determstandrecur}`:
  `determGRecValue_zero_eq_potRegimeDist`, `gRecValue_zero_eq_potRegimeDist`,
  `exists_nonStatic_potResp_stability_witness`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph ProbabilityTheory
open scoped BigOperators

section PotRespIdentification
universe u
variable {N : ℕ} {L : Fin (N + 1) → Type u} {A : Fin N → Type u}
  [∀ i, Fintype (L i)] [∀ j, Fintype (A j)]

/-- Deterministic `G`-recursion outcome identification for
simultaneous potential-response models. -/
theorem determGRecValue_zero_eq_potRegimeDist
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (hp : IsProbDist p)
    {g : DynamicStrategy L A} (hds : HasStrategyConstraint p g) (hpos : HasPRPositivity p g)
    (hcons : HasPRConsistency p g) (hign : HasPRSeqIgnorability p g)
    (k : L (Fin.last N) → ℝ) (l : ∀ i : Fin (N + 1), L i) :
    determGRecValue (potRegimeDist p false) g k 0 l =
      expectedConsequence (potRegimeDist p true) k :=
  determGRecValue_zero_eq_of_isSimpleStable
    (isSimpleStable_potRegimeDist hp hds hcons hign)
    (isProbDist_potRegimeDist hp true) (isProbDist_potRegimeDist hp false)
    (isDiscreteAbsCont_potRegimeDist hp hds hpos hcons hign)
    (hds.isDeterministicRegime hp.nonneg) k l

/-- `G`-recursion outcome identification for simultaneous potential-response models. -/
theorem gRecValue_zero_eq_potRegimeDist
    {p : (∀ q : PotRespVar N, potRespSpace L A q) → ℝ} (hp : IsProbDist p)
    {g : DynamicStrategy L A} (hds : HasStrategyConstraint p g) (hpos : HasPRPositivity p g)
    (hcons : HasPRConsistency p g) (hign : HasPRSeqIgnorability p g)
    (k : L (Fin.last N) → ℝ) (x : ∀ v : SeqVar N, seqSpace L A v) :
    gRecValue (potRegimeDist p false) g.actionKernel k 0 x =
      expectedConsequence (potRegimeDist p true) k := by
  let l : ∀ i : Fin (N + 1), L i := fun i ↦ x (Sum.inl i)
  rw [← determGRecValue_zero_eq_gRecValue_zero (isProbDist_potRegimeDist hp false).nonneg g k l x]
  exact determGRecValue_zero_eq_potRegimeDist hp hds hpos hcons hign k l


/-! #### Non-Static `N = 2` Potential-Response Stability Witness -/

/-- Non-static `N = 2` binary strategy `g₁(l₁) = l₁`, `g₂(l₁, l₂) = l₁ != l₂`. -/
def potMatchStrategy : DynamicStrategy (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) where
  act j l := match j with | 0 => l 0 | 1 => xor (l 0) (l 1)
  dependsOn_prefix j _ _ hl := by
    fin_cases j
    · exact hl 0 (by decide)
    · exact congrArg₂ xor (hl 0 (by decide)) (hl 1 (by decide))

/-- Explicit `N = 2` simultaneous binary potential-response distribution (`L_{o,i} = L_{e,i}`,
`A_{o,1}, A_{o,2} ~ Unif{false,true}`, and `A_{e,j} = g_j(L̄_e)`). -/
noncomputable def potMatchDist
    (ω : ∀ q : PotRespVar 2, potRespSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) q) :
    ℝ := by
  classical
  exact if (∀ i : Fin 3, ω (false, Sum.inl i) = ω (true, Sum.inl i)) ∧
      (∀ j : Fin 2, (ω (true, Sum.inr j) : Bool) =
        potMatchStrategy.act j (fun i ↦ ω (true, Sum.inl i))) then
    (1 / 32 : ℝ)
  else 0

private lemma exists_lift_potMatch (u : ∀ v : SeqVar 2, seqSpace (fun _ : Fin 3 ↦ Bool)
    (fun _ : Fin 2 ↦ Bool) v) :
    ∃! ω : ∀ q : PotRespVar 2, potRespSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) q,
      (∀ v, ω (false, v) = u v) ∧
      (∀ i : Fin 3, ω (false, Sum.inl i) = ω (true, Sum.inl i)) ∧
      (∀ j : Fin 2, (ω (true, Sum.inr j) : Bool) =
        potMatchStrategy.act j (fun i ↦ ω (true, Sum.inl i))) := by
  let ω₀ : ∀ q : PotRespVar 2, potRespSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) q
    | (false, v) => u v
    | (true, Sum.inl i) => u (Sum.inl i)
    | (true, Sum.inr j) => potMatchStrategy.act j (fun i ↦ u (Sum.inl i))
  refine ⟨ω₀, ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun ω ⟨hfo, hL, hA⟩ ↦ ?_⟩
  funext ⟨b, w⟩
  cases b with
  | false => exact hfo w
  | true =>
    cases w with
    | inl i => exact (hL i).symm.trans (hfo (Sum.inl i))
    | inr j => exact (hA j).trans (congrArg (potMatchStrategy.act j)
        (funext fun i ↦ (hL i).symm.trans (hfo (Sum.inl i))))

private lemma potRegimeDist_potMatchDist_false :
    potRegimeDist potMatchDist false = fun _ ↦ (1 / 32 : ℝ) := by
  classical
  funext u; rw [potRegimeDist_def, mapDist_apply]
  obtain ⟨ω₀, hω₀, huniq⟩ := exists_lift_potMatch u
  rw [Finset.sum_eq_single ω₀]
  · have hfo : (fun v ↦ ω₀ (false, v)) = u := funext hω₀.1
    rw [ite_eq_left hfo]
    dsimp only [potMatchDist]
    exact ite_eq_left hω₀.2
  · intro ω _ hne
    by_cases hfo : (fun v ↦ ω (false, v)) = u
    · rw [ite_eq_left hfo]
      by_cases hsupp :
          (∀ i : Fin 3, ω (false, Sum.inl i) = ω (true, Sum.inl i)) ∧
          (∀ j : Fin 2, (ω (true, Sum.inr j) : Bool) =
            potMatchStrategy.act j (fun i ↦ ω (true, Sum.inl i)))
      · exact (hne (huniq ω ⟨congrFun hfo, hsupp⟩)).elim
      · dsimp only [potMatchDist]; exact ite_eq_right hsupp
    · exact ite_eq_right hfo
  · exact fun hm ↦ (hm (Finset.mem_univ _)).elim

/-- Joint non-vacuity witness for Section 10.1: `potMatchStrategy` is non-static, `potMatchDist`
is a probability distribution jointly satisfying `HasStrategyConstraint`, `HasPRPositivity`,
`HasPRConsistency`, `HasPRSeqIgnorability`, and `determGRecValue` = `expectedConsequence`. -/
theorem exists_nonStatic_potResp_stability_witness :
    (¬ ∃ a₀ : ∀ _ : Fin 2, Bool, potMatchStrategy = DynamicStrategy.static a₀) ∧
      IsProbDist potMatchDist ∧
      HasStrategyConstraint potMatchDist potMatchStrategy ∧
      HasPRPositivity potMatchDist potMatchStrategy ∧
      HasPRConsistency potMatchDist potMatchStrategy ∧
      HasPRSeqIgnorability potMatchDist potMatchStrategy ∧
      ∀ (k : Bool → ℝ) (l : Fin 3 → Bool),
        determGRecValue (potRegimeDist potMatchDist false) potMatchStrategy k 0 l =
          expectedConsequence (potRegimeDist potMatchDist true) k := by
  classical
  have hp : IsProbDist potMatchDist := by
    rw [isProbDist_iff]
    refine ⟨fun ω ↦ by dsimp only [potMatchDist]; split_ifs <;> norm_num, ?_⟩
    have hs : (∑ u : ∀ v : SeqVar 2, seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v,
        potRegimeDist potMatchDist false u) = ∑ ω, potMatchDist ω := by
      rw [potRegimeDist_def]; simp_rw [mapDist_apply]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Finset.sum_ite_eq]; simp
    have hs32 : (∑ _ : ∀ v : SeqVar 2,
        seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v, (1 / 32 : ℝ)) = 1 := by
      have hcard : Fintype.card (∀ v : SeqVar 2,
          seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v) = 32 := by
        rw [Fintype.card_pi]; decide
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; norm_num
    rw [← hs, potRegimeDist_potMatchDist_false, hs32]
  have hds : HasStrategyConstraint potMatchDist potMatchStrategy := fun ω hω j ↦ by
    by_contra hne
    have h0 : potMatchDist ω = 0 := by
      dsimp only [potMatchDist]; exact ite_eq_right fun h ↦ hne (h.2 j)
    linarith
  have hcons : HasPRConsistency potMatchDist potMatchStrategy := fun ω hω i _ ↦ by
    by_contra hne
    have h0 : potMatchDist ω = 0 := by
      dsimp only [potMatchDist]; exact ite_eq_right fun h ↦ hne (h.1 i)
    linarith
  have hpos : HasPRPositivity potMatchDist potMatchStrategy := fun l _ ↦ by
    rw [cylinderMarginal_eq_sum]
    have hle : potRegimeDist potMatchDist false (potMatchStrategy.traj l) ≤
        ∑ z, if ∀ v ∈ histAfterAct 2 2, z v = potMatchStrategy.traj l v then
          potRegimeDist potMatchDist false z else 0 :=
      (Finset.single_le_sum (f := fun z ↦ if ∀ v ∈ histAfterAct 2 2,
          z v = potMatchStrategy.traj l v then potRegimeDist potMatchDist false z else 0)
        (fun z _ ↦ by split_ifs; exacts [potRegimeDist_nonneg hp.nonneg false z, le_rfl])
        (Finset.mem_univ (potMatchStrategy.traj l))).trans_eq'
        (by rw [ite_eq_left fun _ _ ↦ rfl])
    rw [potRegimeDist_potMatchDist_false] at hle ⊢
    exact lt_of_lt_of_le (by norm_num) hle
  have hign : HasPRSeqIgnorability potMatchDist potMatchStrategy := by
    intro j l _ z₁ z₂
    let u₁ : ∀ v : SeqVar 2, seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v :=
      fun v ↦ z₁ (false, v)
    let u₂ : ∀ v : SeqVar 2, seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v := fun
      | Sum.inl i => z₂ (true, Sum.inl i)
      | Sum.inr r => z₂ (false, Sum.inr r)
    have hdisjAB : Disjoint ({Sum.inr j} : Set (SeqVar 2)) (obsSuffix 2 (j.1 + 1)) := by
      rw [Set.disjoint_left]; intro _ hv₁ hv₂
      rw [Set.mem_singleton_iff] at hv₁; subst hv₁; exact inr_notMem_obsSuffix hv₂
    have hdisjAC : Disjoint ({Sum.inr j} : Set (SeqVar 2)) (histBeforeAct 2 j.1) := by simp
    have hdisjBC : Disjoint (obsSuffix 2 (j.1 + 1)) (histBeforeAct 2 j.1) := by
      rw [Set.disjoint_left]; intro v hvB hvC
      cases v with
      | inl i =>
        rw [inl_mem_obsSuffix_iff] at hvB
        rw [inl_mem_histBeforeAct_iff] at hvC
        omega
      | inr r => exact inr_notMem_obsSuffix hvB
    have huni := pointCondIndep_uniform (V := SeqVar 2)
      (α := seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool)) (1 / 32 : ℝ)
      hdisjAB hdisjAC hdisjBC (potMatchStrategy.traj l) u₁ u₂
    have hmatch_eq : ∀ ω, 0 < potMatchDist ω → ∀ i : Fin 3,
        ω (true, Sum.inl i) = ω (false, Sum.inl i) := fun ω hω i ↦ by
      by_contra hne
      have h0 : potMatchDist ω = 0 := by
        dsimp only [potMatchDist]; exact ite_eq_right fun h ↦ hne (h.1 i).symm
      linarith
    have h_suf_iff : ∀ ω, 0 < potMatchDist ω →
        ((∀ q ∈ inRegime true (obsSuffix 2 (j.1 + 1)), ω q = z₂ q) ↔
          (∀ v ∈ obsSuffix 2 (j.1 + 1), ω (false, v) = u₂ v)) := fun ω hω ↦ by
      refine ⟨fun h v hv ↦ ?_, fun h q hq ↦ ?_⟩
      · obtain ⟨i, hi, rfl⟩ := hv
        exact (hmatch_eq ω hω i).symm.trans
          (h (true, Sum.inl i) (mem_inRegime_iff.mpr ⟨rfl, inl_mem_obsSuffix_iff.mpr hi⟩))
      · rcases q with ⟨b, w⟩
        obtain ⟨rfl, hw⟩ := mem_inRegime_iff.mp hq
        obtain ⟨i, hi, rfl⟩ := hw
        exact (hmatch_eq ω hω i).trans (h (Sum.inl i) (inl_mem_obsSuffix_iff.mpr hi))
    have hev1 : eventProb potMatchDist
          {ω | (∀ q ∈ ({(false, Sum.inr j)} : Set (PotRespVar 2)), ω q = z₁ q) ∧
            (∀ q ∈ inRegime true (obsSuffix 2 (j.1 + 1)), ω q = z₂ q) ∧
            (∀ q ∈ inRegime false (histBeforeAct 2 j.1),
              ω q = potStrategyConfig potMatchStrategy l q)} =
        eventProb (fun _ : ∀ v : SeqVar 2,
            seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v ↦ (1 / 32 : ℝ))
          {u | (∀ v ∈ ({Sum.inr j} : Set (SeqVar 2)), u v = u₁ v) ∧
            (∀ v ∈ obsSuffix 2 (j.1 + 1), u v = u₂ v) ∧
            (∀ v ∈ histBeforeAct 2 j.1, u v = potMatchStrategy.traj l v)} := by
      have h1 := eventProb_congr_pos
        (E₁ := {ω | (∀ q ∈ ({(false, Sum.inr j)} : Set (PotRespVar 2)), ω q = z₁ q) ∧
          (∀ q ∈ inRegime true (obsSuffix 2 (j.1 + 1)), ω q = z₂ q) ∧
          (∀ q ∈ inRegime false (histBeforeAct 2 j.1),
            ω q = potStrategyConfig potMatchStrategy l q)})
        (E₂ := (fun ω v ↦ ω (false, v)) ⁻¹'
          {u | (∀ v ∈ ({Sum.inr j} : Set (SeqVar 2)), u v = u₁ v) ∧
            (∀ v ∈ obsSuffix 2 (j.1 + 1), u v = u₂ v) ∧
            (∀ v ∈ histBeforeAct 2 j.1, u v = potMatchStrategy.traj l v)})
        (fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, forall_eq]
          refine and_congr_right fun _ ↦ and_congr (h_suf_iff ω hω)
            ⟨fun h v hv ↦ h (false, v) (mem_inRegime_iff.mpr ⟨rfl, hv⟩),
              fun h ⟨b, v⟩ hq ↦ by
                obtain ⟨rfl, hv⟩ := mem_inRegime_iff.mp hq; exact h v hv⟩)
        hp.nonneg
      rw [h1, ← eventProb_mapDist]; change eventProb (potRegimeDist potMatchDist false) _ = _
      rw [potRegimeDist_potMatchDist_false]
    have hev2 : eventProb potMatchDist
          {ω | ∀ q ∈ inRegime false (histBeforeAct 2 j.1),
            ω q = potStrategyConfig potMatchStrategy l q} =
        eventProb (fun _ : ∀ v : SeqVar 2,
            seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v ↦ (1 / 32 : ℝ))
          {u | ∀ v ∈ histBeforeAct 2 j.1, u v = potMatchStrategy.traj l v} := by
      have heq : {ω : ∀ q : PotRespVar 2,
            potRespSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) q |
            ∀ q ∈ inRegime false (histBeforeAct 2 j.1),
              ω q = potStrategyConfig potMatchStrategy l q} =
          (fun ω v ↦ ω (false, v)) ⁻¹'
            {u | ∀ v ∈ histBeforeAct 2 j.1, u v = potMatchStrategy.traj l v} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_inRegime_iff,
          potStrategyConfig_apply]
        exact ⟨fun h v hv ↦ h (false, v) ⟨rfl, hv⟩,
          fun h ⟨_, v⟩ ⟨hb, hv⟩ ↦ by subst hb; exact h v hv⟩
      rw [heq, ← eventProb_mapDist]; change eventProb (potRegimeDist potMatchDist false) _ = _
      rw [potRegimeDist_potMatchDist_false]
    have hev3 : eventProb potMatchDist
          {ω | (∀ q ∈ ({(false, Sum.inr j)} : Set (PotRespVar 2)), ω q = z₁ q) ∧
            (∀ q ∈ inRegime false (histBeforeAct 2 j.1),
              ω q = potStrategyConfig potMatchStrategy l q)} =
        eventProb (fun _ : ∀ v : SeqVar 2,
            seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v ↦ (1 / 32 : ℝ))
          {u | (∀ v ∈ ({Sum.inr j} : Set (SeqVar 2)), u v = u₁ v) ∧
            (∀ v ∈ histBeforeAct 2 j.1, u v = potMatchStrategy.traj l v)} := by
      have heq : {ω : ∀ q : PotRespVar 2,
            potRespSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) q |
            (∀ q ∈ ({(false, Sum.inr j)} : Set (PotRespVar 2)), ω q = z₁ q) ∧
            (∀ q ∈ inRegime false (histBeforeAct 2 j.1),
              ω q = potStrategyConfig potMatchStrategy l q)} =
          (fun ω v ↦ ω (false, v)) ⁻¹'
            {u | (∀ v ∈ ({Sum.inr j} : Set (SeqVar 2)), u v = u₁ v) ∧
              (∀ v ∈ histBeforeAct 2 j.1, u v = potMatchStrategy.traj l v)} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, forall_eq,
          mem_inRegime_iff, potStrategyConfig_apply]
        exact and_congr_right fun _ ↦ ⟨fun h v hv ↦ h (false, v) ⟨rfl, hv⟩,
          fun h ⟨_, v⟩ ⟨hb, hv⟩ ↦ by subst hb; exact h v hv⟩
      rw [heq, ← eventProb_mapDist]; change eventProb (potRegimeDist potMatchDist false) _ = _
      rw [potRegimeDist_potMatchDist_false]
    have hev4 : eventProb potMatchDist
          {ω | (∀ q ∈ inRegime true (obsSuffix 2 (j.1 + 1)), ω q = z₂ q) ∧
            (∀ q ∈ inRegime false (histBeforeAct 2 j.1),
              ω q = potStrategyConfig potMatchStrategy l q)} =
        eventProb (fun _ : ∀ v : SeqVar 2,
            seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v ↦ (1 / 32 : ℝ))
          {u | (∀ v ∈ obsSuffix 2 (j.1 + 1), u v = u₂ v) ∧
            (∀ v ∈ histBeforeAct 2 j.1, u v = potMatchStrategy.traj l v)} := by
      have h4 := eventProb_congr_pos
        (E₁ := {ω | (∀ q ∈ inRegime true (obsSuffix 2 (j.1 + 1)), ω q = z₂ q) ∧
          (∀ q ∈ inRegime false (histBeforeAct 2 j.1),
            ω q = potStrategyConfig potMatchStrategy l q)})
        (E₂ := (fun ω v ↦ ω (false, v)) ⁻¹'
          {u | (∀ v ∈ obsSuffix 2 (j.1 + 1), u v = u₂ v) ∧
            (∀ v ∈ histBeforeAct 2 j.1, u v = potMatchStrategy.traj l v)})
        (fun ω hω ↦ by
          simp only [Set.mem_ofPred_eq, Set.mem_preimage]
          exact and_congr (h_suf_iff ω hω)
            ⟨fun h v hv ↦ h (false, v) (mem_inRegime_iff.mpr ⟨rfl, hv⟩),
              fun h ⟨b, v⟩ hq ↦ by
                obtain ⟨rfl, hv⟩ := mem_inRegime_iff.mp hq; exact h v hv⟩)
        hp.nonneg
      rw [h4, ← eventProb_mapDist]; change eventProb (potRegimeDist potMatchDist false) _ = _
      rw [potRegimeDist_potMatchDist_false]
    rw [hev1, hev2, hev3, hev4]
    exact huni
  refine ⟨?_, hp, hds, hpos, hcons, hign, fun k l ↦
    determGRecValue_zero_eq_potRegimeDist hp hds hpos hcons hign k l⟩
  rintro ⟨a₀, ha₀⟩
  have h0 := congrArg (fun g : DynamicStrategy (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) ↦
    g.act 0 (fun _ ↦ false)) ha₀
  have h1 := congrArg (fun g : DynamicStrategy (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) ↦
    g.act 0 (fun _ ↦ true)) ha₀
  change false = a₀ 0 at h0
  change true = a₀ 0 at h1
  exact Bool.false_ne_true (h0.trans h1.symm)

end PotRespIdentification

end Papers.arxiv_1010_3425
