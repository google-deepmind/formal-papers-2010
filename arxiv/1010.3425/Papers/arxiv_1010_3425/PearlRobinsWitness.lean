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

public import Papers.arxiv_1010_3425.PearlRobinsExample

/-!
# Section 8.3.2 Pearl–Robins Non-Stable Concrete Binary Witness (`Example 8.1`)

Concrete binary regime CPT family (`pearlRobinsCPT`) on the Pearl–Robins two-stage influence
diagram (`pearlRobinsDomainDigraph`) from Section 8.3.2 of `arXiv:1010.3425v1`
(`apd_vd_reformatted.tex`), proving joint
satisfaction of `HasActionParentSpec`, `HasObsControlParents`, and `HasParentChildPositivity`,
explicit failure of `IsSimpleStable` on the observable marginal distribution, and interventional
`G`-recursion identification under standard Lean axioms.

## Main declarations

- **Concrete binary CPT witness**: `pearlRobinsCPT`,
  `isRegimeCPTFamily_pearlRobinsCPT`, `pearlRobins_not_isSimpleStable_and_gRecValue_eq`.

## Source correspondence

Source: `arXiv:1010.3425v1` (`apd_vd_reformatted.tex`):
- `\label{sec:without}`, `\label{fig:pearlrobins}`: `pearlRobinsCPT`,
  `isRegimeCPTFamily_pearlRobinsCPT`, `pearlRobins_not_isSimpleStable_and_gRecValue_eq`.
-/

@[expose] public section

namespace Papers.arxiv_1010_3425

open Digraph Function ProbabilityTheory Relation
open scoped BigOperators

section PearlRobinsWitness

/-! ### Concrete Binary CPT Witness -/

/-- Concrete binary regime CPT family on
`influenceDiagram pearlRobinsDomainDigraph (extActSet 2)` (`false` = observational `o`, `true` =
interventional `e`): `U₁, U₂ ~ Unif{false,true}`, `L₁ = U₃ = false`, under `o` (`false`)
`A₁` depends on `U₁` (`3/4` vs `1/4`) and `A₂` depends on `(A₁, L₂)` (`4/5` vs `1/5`), whereas
under `e` (`true`) `A₁ ~ Bern(1/3)` (`pa_e(A₁) = ∅`) and `A₂ = A₁` (`pa_e(A₂) = {A₁}`). -/
noncomputable def pearlRobinsCPT (s : Bool) :
    ∀ w : ExtSeqVar 2,
      (∀ z : (domainDigraph (influenceDiagram pearlRobinsDomainDigraph
          (extActSet 2))).inNeighborSet w,
        extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) z.1) →
      extSeqSpace (fun _ ↦ Bool) (fun _ ↦ Bool) (fun _ ↦ Bool) w → ℝ
  | Sum.inr 0, _, _ => 1 / 2
  | Sum.inr 1, _, _ => 1 / 2
  | Sum.inr 2, _, b => let b' : Bool := b; if b' = false then 1 else 0
  | Sum.inl (Sum.inl 0), _, b => let b' : Bool := b; if b' = false then 1 else 0
  | Sum.inl (Sum.inr 0), pa, b =>
      let b' : Bool := b
      let u₁ : Bool := pa ⟨Sum.inr 0, Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
      if s then (if b' then 1 / 3 else 2 / 3) else (if b' = u₁ then 3 / 4 else 1 / 4)
  | Sum.inl (Sum.inl 1), pa, b =>
      let b' : Bool := b
      let u₁ : Bool := pa ⟨Sum.inr 0, Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
      let a₁ : Bool := pa ⟨Sum.inl (Sum.inr 0), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
      let u₂ : Bool := pa ⟨Sum.inr 1, Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
      let pTrue : ℝ := if u₁ then (if a₁ then 4 / 5 else 3 / 5) else (if u₂ then 2 / 5 else 1 / 5)
      if b' then pTrue else 1 - pTrue
  | Sum.inl (Sum.inr 1), pa, b =>
      let b' : Bool := b
      let a₁ : Bool := pa ⟨Sum.inl (Sum.inr 0), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
      let l₂ : Bool := pa ⟨Sum.inl (Sum.inl 1), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
      if s then (if b' = a₁ then 1 else 0) else (if b' = l₂ then 4 / 5 else 1 / 5)
  | Sum.inl (Sum.inl 2), pa, b =>
      let b' : Bool := b
      let a₂ : Bool := pa ⟨Sum.inl (Sum.inr 1), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
      let u₂ : Bool := pa ⟨Sum.inr 1, Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
      if b' = (a₂ ^^ u₂) then 4 / 5 else 1 / 5

private lemma isProbDist_bool_bern {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbDist (fun b : Bool ↦ if b then p else 1 - p) := by
  rw [isProbDist_iff]
  refine ⟨fun b ↦ by cases b <;> [exact sub_nonneg.mpr h1; exact h0], ?_⟩
  rw [Fintype.sum_bool]; simp

private lemma isProbDist_bool_eq (c : Bool) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p + q = 1) : IsProbDist (fun b : Bool ↦ if b = c then p else q) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ by split_ifs <;> assumption, ?_⟩
  rw [Fintype.sum_bool]; cases c <;> simp <;> linarith

/-- `pearlRobinsCPT` is a valid `IsRegimeCPTFamily` on
`influenceDiagram pearlRobinsDomainDigraph (extActSet 2)`. -/
theorem isRegimeCPTFamily_pearlRobinsCPT :
    IsRegimeCPTFamily (influenceDiagram pearlRobinsDomainDigraph (extActSet 2))
      pearlRobinsCPT := by
  refine ⟨fun s w pa ↦ ?_, fun w hn _ _ ↦ ?_⟩
  · rcases w with (i | j) | k
    · fin_cases i <;> dsimp only [pearlRobinsCPT]
      · change IsProbDist (fun b : Bool ↦ if b = false then 1 else 0)
        exact isProbDist_bool_eq false (by norm_num) (by norm_num) (by norm_num)
      · change IsProbDist (fun b : Bool ↦ if b then _ else 1 - _)
        exact isProbDist_bool_bern (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      · change IsProbDist (fun b : Bool ↦ if b = _ then 4 / 5 else 1 / 5)
        exact isProbDist_bool_eq _ (by norm_num) (by norm_num) (by norm_num)
    · fin_cases j <;> dsimp only [pearlRobinsCPT]
      · cases s
        · change IsProbDist (fun b : Bool ↦ if b = _ then 3 / 4 else 1 / 4)
          exact isProbDist_bool_eq _ (by norm_num) (by norm_num) (by norm_num)
        · change IsProbDist (fun b : Bool ↦ if b then (1 / 3 : ℝ) else 2 / 3)
          rw [isProbDist_iff]
          exact ⟨fun b ↦ by cases b <;> norm_num, by rw [Fintype.sum_bool]; norm_num⟩
      · cases s
        · change IsProbDist (fun b : Bool ↦ if b = _ then 4 / 5 else 1 / 5)
          exact isProbDist_bool_eq _ (by norm_num) (by norm_num) (by norm_num)
        · change IsProbDist (fun b : Bool ↦ if b = _ then 1 else 0)
          exact isProbDist_bool_eq _ (by norm_num) (by norm_num) (by norm_num)
    · fin_cases k <;> dsimp only [pearlRobinsCPT]
      · change IsProbDist (fun _ : Bool ↦ (1 / 2 : ℝ))
        rw [isProbDist_iff]; refine ⟨fun _ ↦ by norm_num, by rw [Fintype.sum_bool]; norm_num⟩
      · change IsProbDist (fun _ : Bool ↦ (1 / 2 : ℝ))
        rw [isProbDist_iff]; refine ⟨fun _ ↦ by norm_num, by rw [Fintype.sum_bool]; norm_num⟩
      · change IsProbDist (fun b : Bool ↦ if b = false then 1 else 0)
        exact isProbDist_bool_eq false (by norm_num) (by norm_num) (by norm_num)
  · rcases w with (i | j) | k
    · fin_cases i <;> rfl
    · exact (hn ⟨j, rfl⟩).elim
    · fin_cases k <;> rfl

private lemma cylinderMarginal_pearlRobins_stage0 (s : Bool) :
    let D := influenceDiagram pearlRobinsDomainDigraph (extActSet 2)
    let x₀ : ∀ v : SeqVar 2, seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v :=
      fun | Sum.inl 1 => true | Sum.inl _ => false | Sum.inr _ => false
    cylinderMarginal (extObsMarginalDist (idRegimeDist D pearlRobinsCPT) s)
        (histAfterAct 2 1) x₀ =
      if s then 2 / 3 else 1 / 2 := by
  classical
  intro D x₀
  let z₀ : ∀ w : ExtSeqVar 2,
      extSeqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) (fun _ : Fin 3 ↦ Bool) w :=
    fun | Sum.inl v => x₀ v | Sum.inr _ => false
  have hz₀_proj : extObsProj z₀ = x₀ := rfl
  have hdisj : Disjoint (extObsHistAfterAct 2 1) ({Sum.inr 0} : Set (ExtSeqVar 2)) := by
    rw [Set.disjoint_left]; intro w hw hc
    rw [Set.mem_singleton_iff] at hc; subst hc; simp at hw
  have hanc : pearlRobinsDomainDigraph.IsAncestral
      (extObsHistAfterAct 2 1 ∪ {Sum.inr 0}) := by
    intro u v huv hv
    rcases hv with hv | rfl
    · obtain ⟨w, hw, rfl⟩ := hv
      rcases w with i | j
      · have hi := inl_mem_histAfterAct_iff.mp hw
        have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
        subst hi0
        rcases huv with ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      · have hj := inr_mem_histAfterAct_iff.mp hw
        have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
        subst hj0
        rcases huv with ⟨rfl, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact .inr rfl
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
    · rcases huv with ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rw [← hz₀_proj, cylinderMarginal_extObsMarginalDist, ← extObsHistAfterAct_def,
    cylinderMarginal_eq_sum_union_of_disjoint _ hdisj z₀]
  have hD_acyc : (domainDigraph D).IsAcyclic := by
    rw [domainDigraph_influenceDiagram]; exact isAcyclic_pearlRobinsDomainDigraph
  have hD_anc : (domainDigraph D).IsAncestral (extObsHistAfterAct 2 1 ∪ {Sum.inr 0}) := by
    rw [domainDigraph_influenceDiagram]; exact hanc
  let e : (∀ w : ({Sum.inr 0} : Set (ExtSeqVar 2)),
      extSeqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) (fun _ : Fin 3 ↦ Bool) w.1) ≃
      Bool :=
    { toFun := fun c ↦ c ⟨Sum.inr 0, rfl⟩
      invFun := fun b w ↦ cast (by rw [w.2]; rfl) b
      left_inv := fun c ↦ funext fun ⟨w, hw⟩ ↦ by cases hw; rfl
      right_inv := fun _ ↦ rfl }
  have heq_f : ∀ c : (∀ w : ({Sum.inr 0} : Set (ExtSeqVar 2)),
        extSeqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) (fun _ : Fin 3 ↦ Bool) w.1),
      cylinderMarginal (idRegimeDist D pearlRobinsCPT s) (extObsHistAfterAct 2 1 ∪ {Sum.inr 0})
          (patchSetConfig c z₀) =
        (if s then (2 / 3 : ℝ) else if e c = false then 3 / 4 else 1 / 4) * (1 / 2) := by
    intro c
    have hT : extObsHistAfterAct 2 1 ∪ ({Sum.inr 0} : Set (ExtSeqVar 2)) =
        ({Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 0), Sum.inr 0} : Finset (ExtSeqVar 2)) := by
      ext w; rcases w with (i | j) | k
      · fin_cases i <;> simp
      · fin_cases j <;> simp
      · fin_cases k <;> simp
    rw [idRegimeDist_def, hT,
      cylinderMarginal_bayesianJointDist_finset_of_isAncestral hD_acyc
        (isRegimeCPTFamily_pearlRobinsCPT.1 s) (by rw [← hT]; exact hD_anc)]
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
    have hL₀ : patchSetConfig c z₀ (Sum.inl (Sum.inl 0)) = z₀ (Sum.inl (Sum.inl 0)) :=
      dite_eq_right (by simp)
    have hA₀ : patchSetConfig c z₀ (Sum.inl (Sum.inr 0)) = z₀ (Sum.inl (Sum.inr 0)) :=
      dite_eq_right (by simp)
    rw [hL₀, hA₀]
    let u₁ : Bool := patchSetConfig c z₀ (Sum.inr 0)
    have hu₁ : u₁ = e c := dite_eq_left rfl
    change (if (false : Bool) = false then (1 : ℝ) else 0) *
        ((if s then (if (false : Bool) then (1 / 3 : ℝ) else 2 / 3)
          else (if (false : Bool) = u₁ then 3 / 4 else 1 / 4)) * (1 / 2)) =
      (if s then (2 / 3 : ℝ) else if e c = false then 3 / 4 else 1 / 4) * (1 / 2)
    simp only [hu₁]
    cases s <;> cases e c <;> simp
  simp_rw [heq_f]
  rw [Fintype.sum_equiv e _ (fun b ↦
    (if s then (2 / 3 : ℝ) else if b = false then 3 / 4 else 1 / 4) * (1 / 2))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_bool]
  cases s <;> norm_num

private lemma cylinderMarginal_pearlRobins_stage1 (s : Bool) :
    let D := influenceDiagram pearlRobinsDomainDigraph (extActSet 2)
    let x₀ : ∀ v : SeqVar 2, seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v :=
      fun | Sum.inl 1 => true | Sum.inl _ => false | Sum.inr _ => false
    cylinderMarginal (extObsMarginalDist (idRegimeDist D pearlRobinsCPT) s)
        (histBeforeAct 2 1) x₀ =
      if s then 3 / 10 else 3 / 16 := by
  classical
  intro D x₀
  let z₀ : ∀ w : ExtSeqVar 2,
      extSeqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) (fun _ : Fin 3 ↦ Bool) w :=
    fun | Sum.inl v => x₀ v | Sum.inr _ => false
  have hz₀_proj : extObsProj z₀ = x₀ := rfl
  let C : Set (ExtSeqVar 2) := {Sum.inr 0, Sum.inr 1}
  have hdisj : Disjoint (extObsHistBeforeAct 2 1) C := by
    rw [Set.disjoint_left]; intro w hw hc
    rcases hc with rfl | rfl <;> simp at hw
  have hanc : pearlRobinsDomainDigraph.IsAncestral (extObsHistBeforeAct 2 1 ∪ C) := by
    intro u v huv hv
    rcases hv with ⟨w, hw, rfl⟩ | (rfl | rfl)
    · rcases w with i | j
      · have hi := inl_mem_histBeforeAct_iff.mp hw
        fin_cases i
        · rcases huv with ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
        · rcases huv with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact .inr (.inl rfl)
          · exact .inr (.inl rfl)
          · exact .inl ⟨Sum.inr 0, inr_mem_histBeforeAct_iff.mpr (by decide), rfl⟩
          · exact .inl ⟨Sum.inr 0, inr_mem_histBeforeAct_iff.mpr (by decide), rfl⟩
          · exact .inr (.inr rfl)
          · exact .inr (.inr rfl)
          · cases h
          · cases h
        · exact absurd hi (by decide)
      · have hj := inr_mem_histBeforeAct_iff.mp hw
        have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
        subst hj0
        rcases huv with ⟨rfl, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
          first | exact .inr (.inl rfl) | cases h
    · rcases huv with ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · rcases huv with ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rw [← hz₀_proj, cylinderMarginal_extObsMarginalDist, ← extObsHistBeforeAct_def,
    cylinderMarginal_eq_sum_union_of_disjoint _ hdisj z₀]
  have hD_acyc : (domainDigraph D).IsAcyclic := by
    rw [domainDigraph_influenceDiagram]; exact isAcyclic_pearlRobinsDomainDigraph
  have hD_anc : (domainDigraph D).IsAncestral (extObsHistBeforeAct 2 1 ∪ C) := by
    rw [domainDigraph_influenceDiagram]; exact hanc
  have hT : extObsHistBeforeAct 2 1 ∪ C =
      ({Sum.inl (Sum.inl 0), Sum.inl (Sum.inr 0), Sum.inl (Sum.inl 1),
        Sum.inr 0, Sum.inr 1} : Finset (ExtSeqVar 2)) := by
    ext w; rcases w with (i | j) | k
    · fin_cases i <;> simp [C]
    · fin_cases j <;> simp [C]
    · fin_cases k <;> simp [C]
  let e : (∀ w : C,
      extSeqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) (fun _ : Fin 3 ↦ Bool) w.1) ≃
      Bool × Bool :=
    { toFun := fun c ↦ (c ⟨Sum.inr 0, .inl rfl⟩, c ⟨Sum.inr 1, .inr rfl⟩)
      invFun := fun p w ↦
        if h : w.1 = Sum.inr 0 then cast (by rw [h]; rfl) p.1
        else cast (by have h1 : w.1 = Sum.inr 1 := w.2.resolve_left h; rw [h1]; rfl) p.2
      left_inv := fun c ↦ funext fun ⟨w, hw⟩ ↦ by rcases hw with rfl | rfl <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have heq_f : ∀ c : (∀ w : C,
        extSeqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) (fun _ : Fin 3 ↦ Bool) w.1),
      cylinderMarginal (idRegimeDist D pearlRobinsCPT s) (extObsHistBeforeAct 2 1 ∪ C)
          (patchSetConfig c z₀) =
        (if s then (2 / 3 : ℝ) else if (e c).1 = false then 3 / 4 else 1 / 4) *
          (if (e c).1 then 3 / 5 else if (e c).2 then 2 / 5 else 1 / 5) * (1 / 4) :=
    fun c ↦ by
      rw [idRegimeDist_def, hT,
        cylinderMarginal_bayesianJointDist_finset_of_isAncestral hD_acyc
          (isRegimeCPTFamily_pearlRobinsCPT.1 s) (by rw [← hT]; exact hD_anc)]
      rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp),
        Finset.prod_insert (by simp), Finset.prod_singleton]
      have hL₀ : patchSetConfig c z₀ (Sum.inl (Sum.inl 0)) = z₀ (Sum.inl (Sum.inl 0)) :=
        dite_eq_right (by simp [C])
      have hA₀ : patchSetConfig c z₀ (Sum.inl (Sum.inr 0)) = z₀ (Sum.inl (Sum.inr 0)) :=
        dite_eq_right (by simp [C])
      have hL₁ : patchSetConfig c z₀ (Sum.inl (Sum.inl 1)) = z₀ (Sum.inl (Sum.inl 1)) :=
        dite_eq_right (by simp [C])
      rw [hL₀, hA₀, hL₁]
      let u₁ : Bool := patchSetConfig c z₀ (Sum.inr 0)
      let a₁ : Bool := patchSetConfig c z₀ (Sum.inl (Sum.inr 0))
      let u₂ : Bool := patchSetConfig c z₀ (Sum.inr 1)
      have hu₁ : u₁ = (e c).1 := dite_eq_left (.inl rfl)
      have ha₁ : a₁ = false := (dite_eq_right (by simp [C])).trans rfl
      have hu₂ : u₂ = (e c).2 := dite_eq_left (.inr rfl)
      change (if (false : Bool) = false then (1 : ℝ) else 0) *
          ((if s then (if (false : Bool) then (1 / 3 : ℝ) else 2 / 3)
            else (if (false : Bool) = u₁ then 3 / 4 else 1 / 4)) *
          ((if (true : Bool) then (if u₁ then (if a₁ then 4 / 5 else 3 / 5)
              else (if u₂ then 2 / 5 else 1 / 5))
            else 1 - (if u₁ then (if a₁ then 4 / 5 else 3 / 5)
              else (if u₂ then 2 / 5 else 1 / 5))) * ((1 / 2) * (1 / 2)))) =
        (if s then (2 / 3 : ℝ) else if (e c).1 = false then 3 / 4 else 1 / 4) *
          (if (e c).1 then 3 / 5 else if (e c).2 then 2 / 5 else 1 / 5) * (1 / 4)
      simp only [hu₁, ha₁, hu₂]
      cases s <;> cases (e c).1 <;> cases (e c).2 <;> simp <;> norm_num
  simp_rw [heq_f]
  rw [Fintype.sum_equiv e _ (fun p ↦
    (if s then (2 / 3 : ℝ) else if p.1 = false then 3 / 4 else 1 / 4) *
      (if p.1 then 3 / 5 else if p.2 then 2 / 5 else 1 / 5) * (1 / 4))
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  cases s <;> norm_num

/-- **Distributional Example 8.1 witness (`\label{ex:p+r}`, Theorem 8.2)**: for
`pearlRobinsCPT` on `influenceDiagram pearlRobinsDomainDigraph (extActSet 2)`:
(a) `HasActionParentSpec`, `HasObsControlParents`, and `HasParentChildPositivity` hold;
(b) simple stability FAILS on the observable marginal distribution (`P_e(L₂=true|L₁=false,A₁=false)
= 9/20 ≠ 3/8 = P_o(L₂=true|L₁=false,A₁=false)`); and
(c) graphical `G`-recursion (`gRecValue`) still identifies `expectedConsequence` under `true`. -/
theorem pearlRobins_not_isSimpleStable_and_gRecValue_eq :
    let D := influenceDiagram pearlRobinsDomainDigraph (extActSet 2)
    let p := extObsMarginalDist (idRegimeDist D pearlRobinsCPT)
    IsRegimeCPTFamily D pearlRobinsCPT ∧
      HasActionParentSpec pearlRobinsDomainDigraph pearlRobinsPaO pearlRobinsPaE
        pearlRobinsCPT false true ∧
      HasObsControlParents pearlRobinsPaE ∧
      HasParentChildPositivity pearlRobinsDomainDigraph (extActSet 2) pearlRobinsCPT true false ∧
      ¬ IsSimpleStable p ∧
      ∀ (k : Bool → ℝ)
        (x : ∀ v : SeqVar 2, seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v),
        gRecValue (p false) (idObsActionKernel pearlRobinsDomainDigraph pearlRobinsCPT true) k 0 x =
          expectedConsequence (p true) k := by
  intro D p
  have hK := isRegimeCPTFamily_pearlRobinsCPT
  have hspec : HasActionParentSpec pearlRobinsDomainDigraph pearlRobinsPaO pearlRobinsPaE
      pearlRobinsCPT false true := by
    refine ⟨fun j ↦ (pearlRobinsPaO_eq_inNeighborSet j).le,
      pearlRobinsPaE_subset_inNeighborSet, fun j pa₁ pa₂ hpa ↦ ?_, fun j pa₁ pa₂ hpa ↦ ?_⟩
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · funext a
        let b : Bool := a
        let u₁₁ : Bool := pa₁ ⟨Sum.inr 0, Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
        let u₁₂ : Bool := pa₂ ⟨Sum.inr 0, Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
        have hu₁ : u₁₁ = u₁₂ := hpa ⟨Sum.inr 0, Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩ rfl
        change (if (false : Bool) = true then (if b then (1 / 3 : ℝ) else 2 / 3)
            else (if b = u₁₁ then 3 / 4 else 1 / 4)) =
          (if (false : Bool) = true then (if b then (1 / 3 : ℝ) else 2 / 3)
            else (if b = u₁₂ then 3 / 4 else 1 / 4))
        rw [hu₁]
      · funext a
        let b : Bool := a
        let a₁₁ : Bool := pa₁ ⟨Sum.inl (Sum.inr 0), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
        let a₁₂ : Bool := pa₂ ⟨Sum.inl (Sum.inr 0), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
        let l₂₁ : Bool := pa₁ ⟨Sum.inl (Sum.inl 1), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
        let l₂₂ : Bool := pa₂ ⟨Sum.inl (Sum.inl 1), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
        have ha₁ : a₁₁ = a₁₂ :=
          hpa ⟨Sum.inl (Sum.inr 0), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩ (.inl rfl)
        have hl₂ : l₂₁ = l₂₂ :=
          hpa ⟨Sum.inl (Sum.inl 1), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩ (.inr rfl)
        change (if (false : Bool) = true then (if b = a₁₁ then (1 : ℝ) else 0)
            else (if b = l₂₁ then 4 / 5 else 1 / 5)) =
          (if (false : Bool) = true then (if b = a₁₂ then (1 : ℝ) else 0)
            else (if b = l₂₂ then 4 / 5 else 1 / 5))
        rw [ha₁, hl₂]
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · rfl
      · funext a
        let b : Bool := a
        let a₁₁ : Bool := pa₁ ⟨Sum.inl (Sum.inr 0), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
        let a₁₂ : Bool := pa₂ ⟨Sum.inl (Sum.inr 0), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
        let l₂₁ : Bool := pa₁ ⟨Sum.inl (Sum.inl 1), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
        let l₂₂ : Bool := pa₂ ⟨Sum.inl (Sum.inl 1), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩
        have ha₁ : a₁₁ = a₁₂ :=
          hpa ⟨Sum.inl (Sum.inr 0), Digraph.mem_inNeighborSet_iff.mpr (by simp)⟩ rfl
        change (if (true : Bool) = true then (if b = a₁₁ then (1 : ℝ) else 0)
            else (if b = l₂₁ then 4 / 5 else 1 / 5)) =
          (if (true : Bool) = true then (if b = a₁₂ then (1 : ℝ) else 0)
            else (if b = l₂₂ then 4 / 5 else 1 / 5))
        rw [ite_eq_left rfl, ite_eq_left rfl, ha₁]
  have hpos : HasParentChildPositivity pearlRobinsDomainDigraph (extActSet 2)
      pearlRobinsCPT true false := fun v hv pa a hpos_a ↦ by
    obtain ⟨j, rfl⟩ := mem_extActSet_iff.mp hv
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      dsimp only [pearlRobinsCPT] at hpos_a ⊢ <;> split_ifs at * <;> norm_num at *
  have hnot_stab : ¬ IsSimpleStable p := by
    intro hstab
    let x₀ : ∀ v : SeqVar 2, seqSpace (fun _ : Fin 3 ↦ Bool) (fun _ : Fin 2 ↦ Bool) v :=
      fun | Sum.inl 1 => true | Sum.inl _ => false | Sum.inr _ => false
    have h0 : cylinderMarginal (p true) (histAfterAct 2 1) x₀ = 2 / 3 := by
      simpa [p, D] using cylinderMarginal_pearlRobins_stage0 true
    have h1 : cylinderMarginal (p false) (histAfterAct 2 1) x₀ = 1 / 2 := by
      simpa [p, D] using cylinderMarginal_pearlRobins_stage0 false
    have hb0 : cylinderMarginal (p true) (histBeforeAct 2 1) x₀ = 3 / 10 := by
      simpa [p, D] using cylinderMarginal_pearlRobins_stage1 true
    have hb1 : cylinderMarginal (p false) (histBeforeAct 2 1) x₀ = 3 / 16 := by
      simpa [p, D] using cylinderMarginal_pearlRobins_stage1 false
    have heq := hstab.obsStepCondProb_eq_of_pos (1 : Fin 3)
      (s₀ := true) (s₁ := false) (x := x₀) (by simp only [Fin.val_one, h0]; norm_num)
      (by simp only [Fin.val_one, h1]; norm_num)
    rw [obsStepCondProb_apply, obsStepCondProb_apply] at heq
    change cylinderMarginal (p true) (histBeforeAct 2 1) x₀ /
        cylinderMarginal (p true) (histAfterAct 2 1) x₀ =
      cylinderMarginal (p false) (histBeforeAct 2 1) x₀ /
        cylinderMarginal (p false) (histAfterAct 2 1) x₀ at heq
    rw [h0, h1, hb0, hb1] at heq
    norm_num at heq
  have hsep : ∀ j : Fin 2,
      (manipulatedID pearlRobinsDomainDigraph (fun r ↦ Sum.inl (Sum.inr r))
        pearlRobinsPaO pearlRobinsPaE (j.1 + 1)).IsMoralSeparated
        {some (Sum.inl (Sum.inl (Fin.last 2)))} {none}
        (Option.some '' extObsHistAfterAct 2 (j.1 + 1)) :=
    fun j ↦ by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact isMoralSeparated_pearlRobins_stage1
      · exact isMoralSeparated_pearlRobins_stage2
  exact ⟨hK, hspec, hasObsControlParents_pearlRobinsPaE, hpos, hnot_stab, fun k x ↦
    gRecValue_idObsActionKernel_zero_eq_expectedConsequence
      (paO := pearlRobinsPaO) (paE := pearlRobinsPaE)
      (hasSigmaOnlyIntoActions_influenceDiagram pearlRobinsDomainDigraph (extActSet 2))
      isExtStageCompatible_pearlRobinsDomainDigraph hK hpos hspec
      hasObsControlParents_pearlRobinsPaE hsep k x⟩

end PearlRobinsWitness

end Papers.arxiv_1010_3425
