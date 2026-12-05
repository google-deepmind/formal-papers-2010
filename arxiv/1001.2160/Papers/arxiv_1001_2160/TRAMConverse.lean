module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Grigorieff, Pierre Valarcher,
   "Evolving MultiAlgebras unify all usual sequential computation models", arXiv:1001.2160,
   https://arxiv.org/abs/1001.2160. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1001_2160.TRAMRep
import Mathlib.Data.Fintype.Pi

/-!
# Converse TRAM Representation Theorem and Bounded Nondeterminism Extension

This module proves the converse representation theorem for `𝒞^{(n)}_{TRAM}` (`thm:RAM`, repaired):
every EMA in `𝒞^{(n)}_{TRAM}` corresponds literally on total configurations to a `PartialGenTRAM`,
and every total-on-`go` EMA corresponds literally to a total clash-free `GenTRAM`. It also proves
the Section 6 uniformly bounded nondeterminism extension for `𝒞^{(n)}_{TRAM}`.

## Main definitions

* `Papers.arxiv_1001_2160.BoundedNondetGenTRAM`: uniformly bounded nondeterministic generalized
  `n`-TRAM (Section 6).
* `Papers.arxiv_1001_2160.BoundedNondetTRAMEMA`: uniformly bounded nondeterministic EMA in
  `𝒞^{(n)}_{TRAM}` (Section 6).

## Main results

* `tramEMA_to_partialGenTRAM`, `tramEMA_to_genTRAM`: converse representation theorem from
  `𝒞^{(n)}_{TRAM}` to `PartialGenTRAM` and `GenTRAM`.
* `boundedNondet_tram_forward`, `boundedNondet_tram_converse`: Section 6 bidirectional
  representation theorem for bounded nondeterministic TRAMs.
-/

public section

namespace Papers.arxiv_1001_2160

universe u

private theorem part_get_eq' {α : Type*} {p : Part α} {a : α}
    (hd : p.Dom) (h : p = Part.some a) : p.get hd = a := by
  subst h; rfl

/-- Extract the memory-term pair from a `TestPair` of sort `ℕ` or `ℕ^addr`, or `none` for
sorts `Q` and `𝔖`. -/
private def testPairMemTerms {n : ℕ} {ops : RamOps} {Q : Type u} :
    TestPair (tramFullSig n ops Q) → Option (RamMemTerm n ops × RamMemTerm n ops)
  | ⟨⟨0, _⟩, lhs, rhs⟩ => some (tramNatTermToMemTerm lhs, tramNatTermToMemTerm rhs)
  | ⟨⟨1, _⟩, lhs, rhs⟩ => some (tramAddrTermToMemTerm lhs, tramAddrTermToMemTerm rhs)
  | ⟨⟨2, _⟩, _, _⟩ => none
  | ⟨⟨3, _⟩, _, _⟩ => none

/-- Converse representation theorem for arbitrary EMAs in `𝒞^{(n)}_{TRAM}` (`thm:RAM`, repaired):
every EMA in `𝒞^{(n)}_{TRAM}` corresponds literally on total configurations to some
`PartialGenTRAM`. -/
theorem tramEMA_to_partialGenTRAM {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (A : TRAMEMA n ops Q) :
    ∃ M : PartialGenTRAM n ops Q,
      M.initState = A.initState ∧
      ∀ cfg : TRAMConfig Q,
        A.toDetEMA.step (tramConfigToState cfg) =
          (M.step cfg).map tramConfigToState := by
  classical
  obtain ⟨pres, hpres⟩ := A.stepFun_semialgebraic
  let Pm := pres (Sum.inl TRAMDynInSym.mem)
  let Pq := pres (Sum.inr TRAMDynSym.state)
  let Ps := pres (Sum.inr TRAMDynSym.status)
  let Uall := Finset.univ.biUnion (fun bv : Fin Pm.numTests → Bool ↦ Pm.updates bv)
  let testsOfPres : ∀ {m : tramSvar.{u}.Sym},
      SemialgebraicPresentation (tramSsta n ops Q) tramSvar.{u} m →
      List (RamMemTerm n ops × RamMemTerm n ops) := fun P ↦
    (List.finRange P.numTests).filterMap (fun i ↦ testPairMemTerms (P.tests i))
  let memAddrPairs : List (RamMemTerm n ops × RamMemTerm n ops) :=
    Uall.toList.flatMap fun e₁ ↦
      Uall.toList.map fun e₂ ↦
        (tramAddrTermToMemTerm (e₁.args 0), tramAddrTermToMemTerm (e₂.args 0))
  let allMemTests : List (RamMemTerm n ops × RamMemTerm n ops) :=
    testsOfPres Pm ++ testsOfPres Pq ++ testsOfPres Ps ++ memAddrPairs
  let K := allMemTests.length
  let lookupEq : (Fin K → Bool) → RamMemTerm n ops × RamMemTerm n ops → Bool := fun b pr ↦
    match (List.finRange K).find? (fun i ↦ decide (allMemTests[i.val] = pr)) with
    | some i => b i
    | none => false
  let evalTest : Q → (Fin K → Bool) → TestPair (tramFullSig n ops Q) → Bool := fun q b p ↦
    match p with
    | ⟨⟨0, _⟩, lhs, rhs⟩ => lookupEq b (tramNatTermToMemTerm lhs, tramNatTermToMemTerm rhs)
    | ⟨⟨1, _⟩, lhs, rhs⟩ => lookupEq b (tramAddrTermToMemTerm lhs, tramAddrTermToMemTerm rhs)
    | ⟨⟨2, _⟩, lhs, rhs⟩ => decide ((tramStateTermVal lhs).getD q = (tramStateTermVal rhs).getD q)
    | ⟨⟨3, _⟩, lhs, rhs⟩ =>
        decide ((tramStatusTermVal lhs).getD Status.go = (tramStatusTermVal rhs).getD Status.go)
  let bmOf : Q → (Fin K → Bool) → Fin Pm.numTests → Bool :=
    fun q b i ↦ evalTest q b (Pm.tests i)
  let bqOf : Q → (Fin K → Bool) → Fin Pq.numTests → Bool :=
    fun q b i ↦ evalTest q b (Pq.tests i)
  let bsOf : Q → (Fin K → Bool) → Fin Ps.numTests → Bool :=
    fun q b i ↦ evalTest q b (Ps.tests i)
  let memAddrDistinct : (Fin K → Bool) →
      Finset (UpdateEntry (tramFullSig n ops Q)
        (tramSvar.{u}.typeOf (Sum.inr (Sum.inl TRAMDynInSym.mem)))) → Bool := fun b U ↦
    U.toList.all fun e₁ ↦ U.toList.all fun e₂ ↦
      decide (e₁ = e₂) || !lookupEq b (tramAddrTermToMemTerm (e₁.args 0),
        tramAddrTermToMemTerm (e₂.args 0))
  let M : PartialGenTRAM n ops Q :=
    { initState := A.initState
      numTests := K
      tests := fun i ↦ allMemTests[i.val]
      transition := fun ⟨q, b⟩ ↦
        let Um := Pm.updates (bmOf q b)
        let Uq := Pq.updates (bqOf q b)
        let Us := Ps.updates (bsOf q b)
        if Uq.card ≤ 1 ∧ Us.card ≤ 1 ∧ memAddrDistinct b Um = true then
          let s' : Status :=
            match Us.toList with
            | [] => Status.go
            | e :: _ => (tramStatusTermVal e.val).getD Status.go
          let q' : Q :=
            match Uq.toList with
            | [] => q
            | e :: _ => (tramStateTermVal e.val).getD q
          let ws : List (RamMemTerm n ops × RamMemTerm n ops) :=
            Um.toList.map fun e ↦ (tramAddrTermToMemTerm (e.args 0), tramNatTermToMemTerm e.val)
          some (s', q', ws)
        else
          none }
  refine ⟨M, rfl, fun cfg ↦ ?_⟩
  by_cases hgo : cfg.status = Status.go
  · have hgo' : getStatusVal (dataDom := tramDataDom Q) (SstaIn := tramSstaIn)
        (SdynAll := tramSdynAll) (Sum.inr TRAMDynSym.status) rfl (tramConfigToState cfg) =
        Part.some (ULift.up Status.go) := by
      rw [getStatusVal_tramConfigToState, hgo]
    have hstepEq : A.stepFun (tramConfigToState cfg) =
        evalPresentationFamily (tramMsta n ops Q) Sum.inr (fun _ ↦ rfl) pres
          (tramConfigToState cfg) := hpres (tramConfigToState cfg) hgo'
    have hlookup : ∀ pr ∈ allMemTests,
        lookupEq (M.testVec cfg.mem) pr = decide (pr.1.eval cfg.mem = pr.2.eval cfg.mem) := by
      intro pr hpr
      obtain ⟨i₀, hi₀lt, hi₀⟩ := List.mem_iff_getElem.mp hpr
      dsimp only [lookupEq]
      cases hfind : (List.finRange K).find? (fun i ↦ decide (allMemTests[i.val] = pr)) with
      | none =>
        have hall := List.find?_eq_none.mp hfind ⟨i₀, hi₀lt⟩ (List.mem_finRange _)
        simp [hi₀] at hall
      | some j =>
        have hj : allMemTests[j.val] = pr := by
          have hs := List.find?_some hfind
          simpa using hs
        dsimp only
        rw [PartialGenTRAM.testVec_apply]
        simp [M, hj]
    have hevalTest : ∀ p : TestPair (tramFullSig n ops Q),
        (∀ pr, testPairMemTerms p = some pr → pr ∈ allMemTests) →
        evalTest cfg.state (M.testVec cfg.mem) p =
          decide ((GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg)) p.lhs).get
              (eval_tramTerm_dom cfg p.lhs) =
            (GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg)) p.rhs).get
              (eval_tramTerm_dom cfg p.rhs)) := by
      intro p hp
      rcases p with ⟨⟨ℓ, hℓ⟩, lhs, rhs⟩
      rcases ℓ with _ | _ | _ | _ | k
      · have hmem := hp _ rfl
        dsimp only [evalTest]
        rw [hlookup _ hmem,
          part_get_eq' _ (eval_tramNatTerm cfg lhs), part_get_eq' _ (eval_tramNatTerm cfg rhs)]
        simp only [decide_eq_decide]
        exact (tramNatEquiv Q).symm.injective.eq_iff.symm
      · have hmem := hp _ rfl
        dsimp only [evalTest]
        rw [hlookup _ hmem,
          part_get_eq' _ (eval_tramAddrTerm cfg lhs), part_get_eq' _ (eval_tramAddrTerm cfg rhs)]
        simp only [decide_eq_decide]
        exact (tramAddrEquiv Q).symm.injective.eq_iff.symm
      · dsimp only [evalTest]
        rw [part_get_eq' _ (eval_tramStateTerm cfg lhs),
            part_get_eq' _ (eval_tramStateTerm cfg rhs)]
        simp only [decide_eq_decide]
        exact (tramStateEquiv Q).symm.injective.eq_iff.symm
      · dsimp only [evalTest]
        rw [part_get_eq' _ (eval_tramStatusTerm cfg lhs),
            part_get_eq' _ (eval_tramStatusTerm cfg rhs), hgo]
        simp only [decide_eq_decide]
        exact (tramStatusEquiv Q).symm.injective.eq_iff.symm
      · omega
    have htestsIn : ∀ {m : tramSvar.{u}.Sym}
        (P : SemialgebraicPresentation (tramSsta n ops Q) tramSvar.{u} m),
        (∀ pr ∈ testsOfPres P, pr ∈ allMemTests) →
        ∀ (ha : P.TestsDefined (tramMsta n ops Q) (tramConfigToState cfg)) (i : Fin P.numTests),
          evalTest cfg.state (M.testVec cfg.mem) (P.tests i) =
            P.testVec (tramMsta n ops Q) (tramConfigToState cfg) ha i := by
      intro m P hsub ha i
      rw [hevalTest (P.tests i)]
      · rfl
      · intro pr hpr
        apply hsub
        simp only [testsOfPres, List.mem_filterMap]
        exact ⟨i, List.mem_finRange _, hpr⟩
    have haM : Pm.TestsDefined (tramMsta n ops Q) (tramConfigToState cfg) :=
      fun _ ↦ ⟨eval_tramTerm_dom cfg _, eval_tramTerm_dom cfg _⟩
    have haQ : Pq.TestsDefined (tramMsta n ops Q) (tramConfigToState cfg) :=
      fun _ ↦ ⟨eval_tramTerm_dom cfg _, eval_tramTerm_dom cfg _⟩
    have haS : Ps.TestsDefined (tramMsta n ops Q) (tramConfigToState cfg) :=
      fun _ ↦ ⟨eval_tramTerm_dom cfg _, eval_tramTerm_dom cfg _⟩
    have hbm : bmOf cfg.state (M.testVec cfg.mem) =
        Pm.testVec (tramMsta n ops Q) (tramConfigToState cfg) haM := by
      funext i
      exact htestsIn Pm (fun pr hpr ↦ by simp [allMemTests, hpr]) haM i
    have hbq : bqOf cfg.state (M.testVec cfg.mem) =
        Pq.testVec (tramMsta n ops Q) (tramConfigToState cfg) haQ := by
      funext i
      exact htestsIn Pq (fun pr hpr ↦ by simp [allMemTests, hpr]) haQ i
    have hbs : bsOf cfg.state (M.testVec cfg.mem) =
        Ps.testVec (tramMsta n ops Q) (tramConfigToState cfg) haS := by
      funext i
      exact htestsIn Ps (fun pr hpr ↦ by simp [allMemTests, hpr]) haS i
    have hbM : Pm.ArgsDefined (tramMsta n ops Q) (tramConfigToState cfg) haM :=
      fun e _ j ↦ eval_tramTerm_dom cfg (e.args j)
    have hbQ : Pq.ArgsDefined (tramMsta n ops Q) (tramConfigToState cfg) haQ :=
      fun _ _ j ↦ Fin.elim0 j
    have hbS : Ps.ArgsDefined (tramMsta n ops Q) (tramConfigToState cfg) haS :=
      fun _ _ j ↦ Fin.elim0 j
    have hMemSub : ∀ e ∈ Pm.updates (bmOf cfg.state (M.testVec cfg.mem)), e ∈ Uall := by
      intro e he
      rw [Finset.mem_biUnion]
      exact ⟨bmOf cfg.state (M.testVec cfg.mem), Finset.mem_univ _, he⟩
    have hAddrPairIn : ∀ e₁ ∈ Pm.updates (bmOf cfg.state (M.testVec cfg.mem)),
        ∀ e₂ ∈ Pm.updates (bmOf cfg.state (M.testVec cfg.mem)),
        (tramAddrTermToMemTerm (e₁.args 0), tramAddrTermToMemTerm (e₂.args 0)) ∈ allMemTests := by
      intro e₁ he₁ e₂ he₂
      have h1 : e₁ ∈ Uall.toList := Finset.mem_toList.mpr (hMemSub e₁ he₁)
      have h2 : e₂ ∈ Uall.toList := Finset.mem_toList.mpr (hMemSub e₂ he₂)
      simp only [allMemTests, List.mem_append]
      right
      simp only [memAddrPairs, List.mem_flatMap, List.mem_map]
      exact ⟨e₁, h1, e₂, h2, rfl⟩
    have hcM_iff : memAddrDistinct (M.testVec cfg.mem)
        (Pm.updates (bmOf cfg.state (M.testVec cfg.mem))) = true ↔
        Pm.ArgsInjective (tramMsta n ops Q) (tramConfigToState cfg) haM hbM := by
      simp only [memAddrDistinct, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Finset.mem_toList]
      constructor
      · intro h e₁ he₁ e₂ he₂ hne
        rw [SemialgebraicPresentation.activeUpdates_eq_updates, ← hbm] at he₁ he₂
        have h12 := h e₁ he₁ e₂ he₂
        rw [hlookup _ (hAddrPairIn e₁ he₁ e₂ he₂)] at h12
        rcases h12 with heq | hneAddr
        · exact absurd (of_decide_eq_true heq) hne
        · refine ⟨0, ?_⟩
          rw [part_get_eq' _ (eval_tramAddrTerm cfg (e₁.args 0)),
              part_get_eq' _ (eval_tramAddrTerm cfg (e₂.args 0))]
          intro heq'
          have hval := (tramAddrEquiv Q).symm.injective heq'
          exact absurd (decide_eq_true hval) (by simp [hneAddr])
      · intro hc e₁ he₁ e₂ he₂
        rw [hlookup _ (hAddrPairIn e₁ he₁ e₂ he₂)]
        by_cases heq : e₁ = e₂
        · exact Or.inl (decide_eq_true heq)
        · right
          have he₁' : e₁ ∈ Pm.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) haM := by
            rwa [SemialgebraicPresentation.activeUpdates_eq_updates, ← hbm]
          have he₂' : e₂ ∈ Pm.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) haM := by
            rwa [SemialgebraicPresentation.activeUpdates_eq_updates, ← hbm]
          obtain ⟨j, hj⟩ := hc e₁ he₁' e₂ he₂' heq
          have hj0 : j = 0 := Fin.eq_zero j
          subst hj0
          rw [part_get_eq' _ (eval_tramAddrTerm cfg (e₁.args 0)),
              part_get_eq' _ (eval_tramAddrTerm cfg (e₂.args 0))] at hj
          exact decide_eq_false (fun hv ↦ hj (by rw [hv]))
    have hcQ_iff : (Pq.updates (bqOf cfg.state (M.testVec cfg.mem))).card ≤ 1 ↔
        Pq.ArgsInjective (tramMsta n ops Q) (tramConfigToState cfg) haQ hbQ := by
      rw [Pq.argsInjective_of_arity_zero rfl (tramMsta n ops Q) (tramConfigToState cfg) haQ hbQ,
        SemialgebraicPresentation.activeUpdates_eq_updates, ← hbq, Finset.card_le_one]
    have hcS_iff : (Ps.updates (bsOf cfg.state (M.testVec cfg.mem))).card ≤ 1 ↔
        Ps.ArgsInjective (tramMsta n ops Q) (tramConfigToState cfg) haS hbS := by
      rw [Ps.argsInjective_of_arity_zero rfl (tramMsta n ops Q) (tramConfigToState cfg) haS hbS,
        SemialgebraicPresentation.activeUpdates_eq_updates, ← hbs, Finset.card_le_one]
    by_cases hcond :
        (Pq.updates (bqOf cfg.state (M.testVec cfg.mem))).card ≤ 1 ∧
        (Ps.updates (bsOf cfg.state (M.testVec cfg.mem))).card ≤ 1 ∧
        memAddrDistinct (M.testVec cfg.mem)
          (Pm.updates (bmOf cfg.state (M.testVec cfg.mem))) = true
    · obtain ⟨hQcard, hScard, hMdist⟩ := hcond
      have hcQ := hcQ_iff.mp hQcard
      have hcS := hcS_iff.mp hScard
      have hcM := hcM_iff.mp hMdist
      set Um := Pm.updates (bmOf cfg.state (M.testVec cfg.mem))
      set Uq := Pq.updates (bqOf cfg.state (M.testVec cfg.mem))
      set Us := Ps.updates (bsOf cfg.state (M.testVec cfg.mem))
      let s' : Status :=
        match Us.toList with
        | [] => Status.go
        | e :: _ => (tramStatusTermVal e.val).getD Status.go
      let q' : Q :=
        match Uq.toList with
        | [] => cfg.state
        | e :: _ => (tramStateTermVal e.val).getD cfg.state
      let ws : List (RamMemTerm n ops × RamMemTerm n ops) :=
        Um.toList.map fun e ↦ (tramAddrTermToMemTerm (e.args 0), tramNatTermToMemTerm e.val)
      have hcf : IsClashFreeWrites cfg.mem ws := by
        intro p₁ hp₁ p₂ hp₂ haeq
        rw [List.mem_map] at hp₁ hp₂
        obtain ⟨e₁, he₁, rfl⟩ := hp₁
        obtain ⟨e₂, he₂, rfl⟩ := hp₂
        rw [Finset.mem_toList] at he₁ he₂
        have heq : e₁ = e₂ := by
          by_contra hne
          have h1 : e₁ ∈ Pm.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) haM := by
            rwa [SemialgebraicPresentation.activeUpdates_eq_updates, ← hbm]
          have h2 : e₂ ∈ Pm.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) haM := by
            rwa [SemialgebraicPresentation.activeUpdates_eq_updates, ← hbm]
          obtain ⟨j, hj⟩ := hcM e₁ h1 e₂ h2 hne
          have hj0 : j = 0 := Fin.eq_zero j
          subst hj0
          rw [part_get_eq' _ (eval_tramAddrTerm cfg (e₁.args 0)),
              part_get_eq' _ (eval_tramAddrTerm cfg (e₂.args 0))] at hj
          exact hj (by rw [haeq])
        rw [heq]
      let nextCfg : TRAMConfig Q := ⟨s', q', applyMemWrites cfg.mem ws⟩
      have hMstep : M.step cfg = Part.some nextCfg := by
        rw [PartialGenTRAM.step_of_go M hgo]
        change (match (if Uq.card ≤ 1 ∧ Us.card ≤ 1 ∧ memAddrDistinct (M.testVec cfg.mem) Um = true
          then some (s', q', ws) else none) with
          | none => Part.none
          | some (s'', q'', ws'') =>
              ⟨IsClashFreeWrites cfg.mem ws'', fun _ ↦ ⟨s'', q'', applyMemWrites cfg.mem ws''⟩⟩) =
          Part.some nextCfg
        simp only [hQcard, hScard, hMdist, and_self, ↓reduceIte]
        apply Part.ext'
        · simp [hcf]
        · intro _ _; rfl
      rw [hMstep, Part.map_some]
      have hevFam : evalPresentationFamily (tramMsta n ops Q) Sum.inr (fun _ ↦ rfl)
          pres (tramConfigToState cfg) = Part.some (tramConfigToDyn nextCfg) := by
        rw [Part.eq_some_iff, mem_evalPresentationFamily_iff]
        intro m
        cases m with
        | inl m' =>
          cases m' with
          | mem =>
            have heq := Pm.eval_eq_some (tramMsta n ops Q) (tramConfigToState cfg) haM hbM hcM
            refine ⟨by rw [heq]; trivial, ?_⟩
            rw [part_get_eq' _ heq]
            dsimp only
            funext x
            set a := tramAddrEquiv Q (x 0)
            by_cases hex : ∃ e ∈ Um, (tramAddrTermToMemTerm (e.args 0)).eval cfg.mem = a
            · obtain ⟨e, heUm, hea⟩ := hex
              have heAct : e ∈ Pm.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) haM := by
                rwa [SemialgebraicPresentation.activeUpdates_eq_updates, ← hbm]
              have hxeq : Pm.evalArgs (tramMsta n ops Q) (tramConfigToState cfg) haM hbM e heAct =
                  x := by
                funext j
                rw [Fin.eq_zero j]
                rw [SemialgebraicPresentation.evalArgs_apply]
                rw [part_get_eq' _ (eval_tramAddrTerm cfg (e.args 0)), hea]
                exact (tramAddrEquiv Q).symm_apply_apply (x 0)
              have hxZ : x ∈ Pm.overrideSet (tramMsta n ops Q) (tramConfigToState cfg) haM hbM :=
                ⟨e, heAct, hxeq⟩
              rw [pfunOverride_apply_of_mem _ _ hxZ, ← hxeq,
                Pm.overrideGraph_evalArgs _ _ haM hbM hcM e heAct, eval_tramNatTerm]
              change Part.some ((tramNatEquiv Q).symm ((tramNatTermToMemTerm e.val).eval cfg.mem)) =
                Part.some ((tramNatEquiv Q).symm (applyMemWrites cfg.mem ws (tramAddrEquiv Q
                  (Pm.evalArgs (tramMsta n ops Q) (tramConfigToState cfg) haM hbM e heAct 0))))
              have hpws : (tramAddrTermToMemTerm (e.args 0), tramNatTermToMemTerm e.val) ∈ ws :=
                List.mem_map.mpr ⟨e, Finset.mem_toList.mpr heUm, rfl⟩
              have hxa : tramAddrEquiv Q (Pm.evalArgs (tramMsta n ops Q) (tramConfigToState cfg)
                  haM hbM e heAct 0) = (tramAddrTermToMemTerm (e.args 0)).eval cfg.mem := by
                rw [hxeq]; exact hea.symm
              rw [hxa, applyMemWrites_of_mem cfg.mem ws hcf hpws]
            · push Not at hex
              have hxZ : x ∉ Pm.overrideSet (tramMsta n ops Q) (tramConfigToState cfg) haM hbM := by
                rintro ⟨e, he, hxe⟩
                have heUm : e ∈ Um := by
                  rw [SemialgebraicPresentation.activeUpdates_eq_updates, ← hbm] at he
                  exact he
                have h0 := congrFun hxe 0
                rw [SemialgebraicPresentation.evalArgs_apply] at h0
                rw [part_get_eq' _ (eval_tramAddrTerm cfg (e.args 0))] at h0
                have hea : (tramAddrTermToMemTerm (e.args 0)).eval cfg.mem = a := by
                  have := congrArg (tramAddrEquiv Q) h0
                  simpa [a] using this
                exact hex e heUm hea
              rw [pfunOverride_apply_of_notMem _ _ hxZ]
              change Part.some ((tramNatEquiv Q).symm (cfg.mem a)) =
                Part.some ((tramNatEquiv Q).symm (applyMemWrites cfg.mem ws a))
              have hno : ∀ p ∈ ws, p.1.eval cfg.mem ≠ a := by
                intro p hp
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
                exact hex e (Finset.mem_toList.mp he)
              rw [applyMemWrites_of_not_mem cfg.mem ws a hno]
        | inr ds =>
          cases ds with
          | state =>
            cases hUql : Uq.toList with
            | nil =>
              have hemp : Pq.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) haQ = ∅ := by
                rw [SemialgebraicPresentation.activeUpdates_eq_updates, ← hbq]
                exact Finset.toList_eq_nil.mp hUql
              have heq := Pq.eval_eq_self_of_activeUpdates_empty (tramMsta n ops Q)
                (tramConfigToState cfg) haQ hemp
              refine ⟨by rw [heq]; trivial, ?_⟩
              rw [part_get_eq' _ heq]
              dsimp only
              funext x
              change Part.some ((tramStateEquiv Q).symm cfg.state) =
                Part.some ((tramStateEquiv Q).symm q')
              simp [q', hUql]
            | cons e rest =>
              have heUq : e ∈ Uq := Finset.mem_toList.mp (by rw [hUql]; exact List.mem_cons_self)
              have hsing : Pq.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) haQ =
                  {e} := by
                rw [SemialgebraicPresentation.activeUpdates_eq_updates, ← hbq]
                ext x
                simp only [Finset.mem_singleton]
                exact ⟨fun hx ↦ Finset.card_le_one.mp hQcard x hx e heUq, fun hx ↦ hx ▸ heUq⟩
              have heq := Pq.eval_eq_const_of_activeUpdates_singleton rfl (tramMsta n ops Q)
                (tramConfigToState cfg) haQ e hsing
              refine ⟨by rw [heq]; trivial, ?_⟩
              rw [part_get_eq' _ heq]
              dsimp only
              funext x
              rw [eval_tramStateTerm]
              change Part.some ((tramStateEquiv Q).symm ((tramStateTermVal e.val).getD cfg.state)) =
                Part.some ((tramStateEquiv Q).symm q')
              simp [q', hUql]
          | status =>
            cases hUsl : Us.toList with
            | nil =>
              have hemp : Ps.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) haS = ∅ := by
                rw [SemialgebraicPresentation.activeUpdates_eq_updates, ← hbs]
                exact Finset.toList_eq_nil.mp hUsl
              have heq := Ps.eval_eq_self_of_activeUpdates_empty (tramMsta n ops Q)
                (tramConfigToState cfg) haS hemp
              refine ⟨by rw [heq]; trivial, ?_⟩
              rw [part_get_eq' _ heq]
              dsimp only
              funext x
              change Part.some ((tramStatusEquiv Q).symm cfg.status) =
                Part.some ((tramStatusEquiv Q).symm s')
              simp [s', hUsl, hgo]
            | cons e rest =>
              have heUs : e ∈ Us := Finset.mem_toList.mp (by rw [hUsl]; exact List.mem_cons_self)
              have hsing : Ps.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) haS =
                  {e} := by
                rw [SemialgebraicPresentation.activeUpdates_eq_updates, ← hbs]
                ext x
                simp only [Finset.mem_singleton]
                exact ⟨fun hx ↦ Finset.card_le_one.mp hScard x hx e heUs, fun hx ↦ hx ▸ heUs⟩
              have heq := Ps.eval_eq_const_of_activeUpdates_singleton rfl (tramMsta n ops Q)
                (tramConfigToState cfg) haS e hsing
              refine ⟨by rw [heq]; trivial, ?_⟩
              rw [part_get_eq' _ heq]
              dsimp only
              funext x
              rw [eval_tramStatusTerm]
              change Part.some
                ((tramStatusEquiv Q).symm ((tramStatusTermVal e.val).getD cfg.status)) =
                Part.some ((tramStatusEquiv Q).symm s')
              simp [s', hUsl, hgo]
      exact A.toDetEMA_step_eq cfg nextCfg (hstepEq.trans hevFam)
    · have hMnone : M.step cfg = Part.none := by
        rw [PartialGenTRAM.step_of_go M hgo]
        have htr : M.transition (M.localCfg cfg) = none := by
          change (if (Pq.updates (bqOf cfg.state (M.testVec cfg.mem))).card ≤ 1 ∧
              (Ps.updates (bsOf cfg.state (M.testVec cfg.mem))).card ≤ 1 ∧
              memAddrDistinct (M.testVec cfg.mem)
                (Pm.updates (bmOf cfg.state (M.testVec cfg.mem))) = true
            then _ else none) = none
          exact ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)
        rw [htr]
      rw [hMnone, Part.map_none]
      apply Part.eq_none_iff'.mpr
      intro hdom
      have hdom' : (evalPresentationFamily (tramMsta n ops Q) Sum.inr (fun _ ↦ rfl) pres
          (tramConfigToState cfg)).Dom := by
        rwa [← hstepEq]
      have hQ : (Pq.updates (bqOf cfg.state (M.testVec cfg.mem))).card ≤ 1 :=
        hcQ_iff.mpr (hdom' (Sum.inr .state)).2.2
      have hS : (Ps.updates (bsOf cfg.state (M.testVec cfg.mem))).card ≤ 1 :=
        hcS_iff.mpr (hdom' (Sum.inr .status)).2.2
      have hM : memAddrDistinct (M.testVec cfg.mem)
          (Pm.updates (bmOf cfg.state (M.testVec cfg.mem))) = true :=
        hcM_iff.mpr (hdom' (Sum.inl .mem)).2.2
      exact hcond ⟨hQ, hS, hM⟩
  · have hMnone : M.step cfg = Part.none := PartialGenTRAM.step_of_ne_go M hgo
    rw [hMnone, Part.map_none]
    apply Part.eq_none_iff'.mpr
    intro hdom
    have hst := A.stepFun_dom_status (tramConfigToState cfg) hdom
    rw [getStatusVal_tramConfigToState] at hst
    exact hgo (congrArg ULift.down (Part.some_injective hst))

/-- Converse representation theorem for total-on-`go` EMAs in `𝒞^{(n)}_{TRAM}` (`thm:RAM`,
repaired): every EMA in `𝒞^{(n)}_{TRAM}` whose functional is defined on all total configurations
with `𝔰 = go` corresponds literally to some total `GenTRAM`. -/
theorem tramEMA_to_genTRAM {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (A : TRAMEMA n ops Q)
    (hTot : ∀ cfg : TRAMConfig Q, cfg.status = Status.go →
      (A.stepFun (tramConfigToState cfg)).Dom) :
    ∃ M : GenTRAM n ops Q,
      M.initState = A.initState ∧
      ∀ cfg : TRAMConfig Q,
        A.toDetEMA.step (tramConfigToState cfg) =
          (M.step cfg).map tramConfigToState := by
  obtain ⟨P, hinit, hstep⟩ := tramEMA_to_partialGenTRAM A
  have hPdef : ∀ (q : Q) (c : ℕ → ℕ),
      ∃ s' q' ws,
        P.transition (q, P.testVec c) = some (s', q', ws) ∧ IsClashFreeWrites c ws := by
    intro q c
    let cfg : TRAMConfig Q := ⟨Status.go, q, c⟩
    have hdomA : (A.toDetEMA.step (tramConfigToState cfg)).Dom := hTot cfg rfl
    have hdomP : (P.step cfg).Dom := by
      have := congrArg Part.Dom (hstep cfg)
      exact this.mp hdomA
    rw [PartialGenTRAM.step_of_go P rfl] at hdomP
    have hloc : P.localCfg cfg = (q, P.testVec c) := rfl
    rw [hloc] at hdomP
    cases htr : P.transition (q, P.testVec c) with
    | none => rw [htr] at hdomP; exact False.elim hdomP
    | some tr =>
      rcases tr with ⟨s', q', ws⟩
      rw [htr] at hdomP
      exact ⟨s', q', ws, rfl, hdomP⟩
  let M : GenTRAM n ops Q :=
    { initState := P.initState
      numTests := P.numTests
      tests := P.tests
      acceptLocal := { lc | ∃ q' ws, P.transition lc = some (Status.acc, q', ws) }
      rejectLocal := { lc | ∃ q' ws, P.transition lc = some (Status.rej, q', ws) }
      disjoint_final := by
        rw [Set.disjoint_left]
        rintro lc ⟨q₁, ws₁, h1⟩ ⟨q₂, ws₂, h2⟩
        rw [h1] at h2
        exact Status.noConfusion (Prod.mk.inj (Option.some.inj h2)).1
      delta := fun lc ↦
        match P.transition lc with
        | some (_, q', _) => q'
        | none => lc.1
      writes := fun lc ↦
        match P.transition lc with
        | some (_, _, ws) => ws
        | none => []
      clash_free := fun q c ↦ by
        obtain ⟨s', q', ws, htr, hcf⟩ := hPdef q c
        change IsClashFreeWrites c
          (match P.transition (q, P.testVec c) with | some (_, _, ws') => ws' | none => [])
        rw [htr]
        exact hcf }
  refine ⟨M, hinit, fun cfg ↦ ?_⟩
  rw [hstep cfg]
  congr 1
  by_cases hgo : cfg.status = Status.go
  · obtain ⟨s', q', ws, htr, hcf⟩ := hPdef cfg.state cfg.mem
    have hst : M.nextStatus (cfg.state, P.testVec cfg.mem) = s' := by
      cases s' with
      | go =>
        have h1 : (cfg.state, P.testVec cfg.mem) ∉ M.acceptLocal := by
          rintro ⟨_, _, h⟩; rw [htr] at h
          exact Status.noConfusion (Prod.mk.inj (Option.some.inj h)).1
        have h2 : (cfg.state, P.testVec cfg.mem) ∉ M.rejectLocal := by
          rintro ⟨_, _, h⟩; rw [htr] at h
          exact Status.noConfusion (Prod.mk.inj (Option.some.inj h)).1
        exact M.nextStatus_of_go h1 h2
      | acc =>
        exact M.nextStatus_of_acc ⟨q', ws, htr⟩
      | rej =>
        have h1 : (cfg.state, P.testVec cfg.mem) ∉ M.acceptLocal := by
          rintro ⟨_, _, h⟩; rw [htr] at h
          exact Status.noConfusion (Prod.mk.inj (Option.some.inj h)).1
        exact M.nextStatus_of_rej h1 ⟨q', ws, htr⟩
    rw [PartialGenTRAM.step_of_go P hgo, GenTRAM.step_of_go M hgo]
    have hloc : P.localCfg cfg = (cfg.state, P.testVec cfg.mem) := rfl
    rw [hloc, htr]
    apply Part.ext'
    · simp [hcf]
    · intro _ _
      change TRAMConfig.mk s' q' (applyMemWrites cfg.mem ws) =
        TRAMConfig.mk (M.nextStatus (cfg.state, P.testVec cfg.mem))
          (M.delta (cfg.state, P.testVec cfg.mem))
          (applyMemWrites cfg.mem (M.writes (cfg.state, P.testVec cfg.mem)))
      simp [hst, M, htr]
  · rw [PartialGenTRAM.step_of_ne_go P hgo, GenTRAM.step_of_ne_go M hgo]

/-! ### Section 6: Uniformly bounded nondeterministic TRAMs in `𝒞^{(n)}_{TRAM}` -/

/-- A uniformly bounded nondeterministic generalized `n`-TRAM (Section 6). -/
structure BoundedNondetGenTRAM (n : ℕ) (ops : RamOps) (Q : Type u) : Type u where
  /-- Common initial control state `q_0 ∈ Q`. -/
  initState : Q
  /-- Finite list of deterministic `PartialGenTRAM` branches. -/
  branches : List (PartialGenTRAM n ops Q)
  /-- Every branch shares `initState`. -/
  branches_init : ∀ B ∈ branches, B.initState = initState

/-- One-step nondeterministic transition relation of a `BoundedNondetGenTRAM`. -/
@[expose] def BoundedNondetGenTRAM.Step {n : ℕ} {ops : RamOps} {Q : Type u}
    (M : BoundedNondetGenTRAM n ops Q) (cfg cfg' : TRAMConfig Q) : Prop :=
  ∃ B ∈ M.branches, cfg' ∈ B.step cfg

/-- A uniformly bounded nondeterministic EMA in `𝒞^{(n)}_{TRAM}` (Section 6). -/
structure BoundedNondetTRAMEMA (n : ℕ) (ops : RamOps) (Q : Type u) [Fintype Q] : Type (u + 1) where
  /-- Initial control state `q_0 ∈ Q`. -/
  initState : Q
  /-- Finite list of transition functionals `Φ_1, ..., Φ_k`. -/
  stepFuns : List (Assignment (tramDom Q) tramSvar.{u} →. Assignment (tramDom Q) tramSdynAll.{u})
  /-- Every functional is only defined when `𝔰 = go`. -/
  stepFuns_dom_status : ∀ Φ ∈ stepFuns, ∀ F, (Φ F).Dom →
    getStatusVal (dataDom := tramDataDom Q) (SstaIn := tramSstaIn) (SdynAll := tramSdynAll)
      (Sum.inr TRAMDynSym.status) rfl F = Part.some (ULift.up Status.go)
  /-- Every functional is `(S, M_sta)`-semialgebraic on `𝔰 = go`. -/
  stepFuns_semialgebraic : ∀ Φ ∈ stepFuns,
    IsSemialgebraicOn (tramMsta n ops Q) Sum.inr (fun _ ↦ rfl)
      (fun F ↦ getStatusVal (dataDom := tramDataDom Q) (SstaIn := tramSstaIn)
        (SdynAll := tramSdynAll) (Sum.inr TRAMDynSym.status) rfl F =
        Part.some (ULift.up Status.go))
      Φ

/-- Realize a `BoundedNondetTRAMEMA` as a `BoundedNondetEMA`. -/
@[expose] def BoundedNondetTRAMEMA.toEMA {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (A : BoundedNondetTRAMEMA n ops Q) : BoundedNondetEMA.{u, u} where
  numDataSorts := 3
  dataDom := tramDataDom Q
  dataNonempty := fun i ↦
    match i with
    | ⟨0, _⟩ => ⟨ULift.up 0⟩
    | ⟨1, _⟩ => ⟨ULift.up 0⟩
    | ⟨2, _⟩ => ⟨A.initState⟩
  Ssta := tramSsta n ops Q
  SstaIn := tramSstaIn
  SdynIn := tramSdynIn
  Sdyn := tramSdyn
  finSsta := inferInstance
  finSstaIn := inferInstanceAs (Fintype PEmpty)
  finSdynIn := inferInstance
  finSdyn := inferInstance
  statusSym := Sum.inr TRAMDynSym.status
  statusSym_type := rfl
  Msta := tramMsta n ops Q
  Mini := tramMini A.initState
  stepFuns := A.stepFuns
  stepFuns_dom_status := A.stepFuns_dom_status
  stepFuns_semialgebraic := A.stepFuns_semialgebraic

/-- Section 6 forward extension for TRAMs: every `BoundedNondetGenTRAM` corresponds literally
to a `BoundedNondetTRAMEMA` in `𝒞^{(n)}_{TRAM}`. -/
theorem boundedNondet_tram_forward {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (M : BoundedNondetGenTRAM n ops Q) :
    ∃ A : BoundedNondetTRAMEMA n ops Q,
      A.initState = M.initState ∧
      ∀ cfg cfg' : TRAMConfig Q,
        A.toEMA.Step (tramConfigToState cfg) (tramConfigToState cfg') ↔ M.Step cfg cfg' := by
  classical
  have hbranch : ∀ B : PartialGenTRAM n ops Q,
      ∃ A : TRAMEMA n ops Q,
        A.initState = B.initState ∧
        ∀ cfg, A.toDetEMA.step (tramConfigToState cfg) = (B.step cfg).map tramConfigToState :=
    fun B ↦ partialGenTRAM_to_tramEMA B
  let toEMA : PartialGenTRAM n ops Q → TRAMEMA n ops Q := fun B ↦ (hbranch B).choose
  let A : BoundedNondetTRAMEMA n ops Q :=
    { initState := M.initState
      stepFuns := M.branches.map (fun B ↦ (toEMA B).stepFun)
      stepFuns_dom_status := by
        intro Φ hΦ F hdom
        obtain ⟨B, _, rfl⟩ := List.mem_map.mp hΦ
        exact (toEMA B).stepFun_dom_status F hdom
      stepFuns_semialgebraic := by
        intro Φ hΦ
        obtain ⟨B, _, rfl⟩ := List.mem_map.mp hΦ
        exact (toEMA B).stepFun_semialgebraic }
  refine ⟨A, rfl, fun cfg cfg' ↦ ?_⟩
  change ((∀ φ : PEmpty, tramConfigToState cfg' (Sum.inl φ) = tramConfigToState cfg (Sum.inl φ)) ∧
    ∃ Φ ∈ M.branches.map (fun B ↦ (toEMA B).stepFun),
      tramConfigToDyn cfg' ∈ Φ (tramConfigToState cfg)) ↔
    ∃ B ∈ M.branches, cfg' ∈ B.step cfg
  constructor
  · rintro ⟨_, Φ, hΦ, hmem⟩
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hΦ
    refine ⟨B, hB, ?_⟩
    have hst := (hbranch B).choose_spec.2 cfg
    have hmemA : tramConfigToState cfg' ∈
        (toEMA B).toDetEMA.step (tramConfigToState cfg) := by
      rcases hmem with ⟨hdom, heq⟩
      refine ⟨hdom, ?_⟩
      funext φ
      cases φ with
      | inl ψ => exact PEmpty.elim ψ
      | inr ψ => exact congrFun heq ψ
    rw [hst] at hmemA
    obtain ⟨c, hc, heq⟩ := (Part.mem_map_iff tramConfigToState).mp hmemA
    rwa [tramConfigToState_injective heq] at hc
  · rintro ⟨B, hB, hc⟩
    refine ⟨fun φ ↦ PEmpty.elim φ, (toEMA B).stepFun, List.mem_map_of_mem hB, ?_⟩
    have hst := (hbranch B).choose_spec.2 cfg
    have hmemA : tramConfigToState cfg' ∈
        (toEMA B).toDetEMA.step (tramConfigToState cfg) := by
      rw [hst]; exact Part.mem_map tramConfigToState hc
    rcases hmemA with ⟨hdom, heq⟩
    refine ⟨hdom, ?_⟩
    funext φ
    exact congrFun heq (Sum.inr φ)

/-- Section 6 converse extension for TRAMs: every `BoundedNondetTRAMEMA` in `𝒞^{(n)}_{TRAM}`
corresponds literally to a `BoundedNondetGenTRAM`. -/
theorem boundedNondet_tram_converse {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (A : BoundedNondetTRAMEMA n ops Q) :
    ∃ M : BoundedNondetGenTRAM n ops Q,
      M.initState = A.initState ∧
      ∀ cfg cfg' : TRAMConfig Q,
        A.toEMA.Step (tramConfigToState cfg) (tramConfigToState cfg') ↔ M.Step cfg cfg' := by
  classical
  have hlist : ∀ (L : List (Assignment (tramDom Q) tramSvar.{u} →.
        Assignment (tramDom Q) tramSdynAll.{u})),
      (∀ Φ ∈ L, Φ ∈ A.stepFuns) →
      ∃ Bs : List (PartialGenTRAM n ops Q),
        (∀ B ∈ Bs, B.initState = A.initState) ∧
        ∀ cfg cfg', (∃ Φ ∈ L, tramConfigToDyn cfg' ∈ Φ (tramConfigToState cfg)) ↔
          ∃ B ∈ Bs, cfg' ∈ B.step cfg := by
    intro L
    induction L with
    | nil => intro _; exact ⟨[], by simp, by simp⟩
    | cons Φ tl ih =>
      intro hL
      have hΦ := hL Φ List.mem_cons_self
      let AΦ : TRAMEMA n ops Q :=
        ⟨A.initState, Φ, A.stepFuns_dom_status Φ hΦ, A.stepFuns_semialgebraic Φ hΦ⟩
      obtain ⟨B₁, hinit₁, hstep₁⟩ := tramEMA_to_partialGenTRAM AΦ
      obtain ⟨Bs, hinitBs, hBs⟩ := ih (fun Ψ hΨ ↦ hL Ψ (List.mem_cons_of_mem Φ hΨ))
      refine ⟨B₁ :: Bs, ?_, fun cfg cfg' ↦ ?_⟩
      · intro B hB
        rcases List.mem_cons.mp hB with rfl | hB'
        · exact hinit₁
        · exact hinitBs B hB'
      · simp only [List.mem_cons, exists_eq_or_imp]
        rw [hBs cfg cfg']
        have h1 : tramConfigToDyn cfg' ∈ Φ (tramConfigToState cfg) ↔ cfg' ∈ B₁.step cfg := by
          have hst := hstep₁ cfg
          constructor
          · intro hmem
            have hmemA : tramConfigToState cfg' ∈
                AΦ.toDetEMA.step (tramConfigToState cfg) := by
              rcases hmem with ⟨hdom, heq⟩
              refine ⟨hdom, ?_⟩
              funext φ
              cases φ with
              | inl ψ => exact PEmpty.elim ψ
              | inr ψ => exact congrFun heq ψ
            rw [hst] at hmemA
            obtain ⟨c, hc, heq⟩ := (Part.mem_map_iff tramConfigToState).mp hmemA
            rwa [tramConfigToState_injective heq] at hc
          · intro hc
            have hmemA : tramConfigToState cfg' ∈
                AΦ.toDetEMA.step (tramConfigToState cfg) := by
              rw [hst]; exact Part.mem_map tramConfigToState hc
            rcases hmemA with ⟨hdom, heq⟩
            refine ⟨hdom, ?_⟩
            funext φ
            exact congrFun heq (Sum.inr φ)
        rw [h1]
  obtain ⟨Bs, hinit, hstep⟩ := hlist A.stepFuns (fun _ h ↦ h)
  refine ⟨⟨A.initState, Bs, hinit⟩, rfl, fun cfg cfg' ↦ ?_⟩
  change ((∀ φ : PEmpty, tramConfigToState cfg' (Sum.inl φ) = tramConfigToState cfg (Sum.inl φ)) ∧
    ∃ Φ ∈ A.stepFuns, tramConfigToDyn cfg' ∈ Φ (tramConfigToState cfg)) ↔
    ∃ B ∈ Bs, cfg' ∈ B.step cfg
  constructor
  · rintro ⟨_, h⟩; exact (hstep cfg cfg').mp h
  · intro h; exact ⟨fun φ ↦ PEmpty.elim φ, (hstep cfg cfg').mpr h⟩

end Papers.arxiv_1001_2160
