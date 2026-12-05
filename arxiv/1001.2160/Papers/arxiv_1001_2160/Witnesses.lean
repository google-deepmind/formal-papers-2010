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

public import Papers.arxiv_1001_2160.TuringConverse
public import Papers.arxiv_1001_2160.TRAMConverse
public import Papers.arxiv_1001_2160.GrammarRep
import Mathlib.Data.Fintype.Card

/-!
# Section 5 SMM Fresh-Vertex Choice and Non-Degenerate Domain Witnesses

This module provides:
1. A formalization of the fresh-vertex allocator `new : 𝒫_fin(X) → X × 𝒫_fin(X)` used in
   Section 5 (Schönhage Storage Modification Machines, `main.tex:1174-1194`) over any infinite
   vertex universe `X`.
2. Concrete, non-degenerate joint-satisfiability witnesses for all headline machine/EMA models
   in `Papers.arxiv_1001_2160` (using nontrivial parameters `n = 2`, `Q = Bool`, `Γ = Bool`,
   nonempty disjoint accept/reject sets, and explicit transition witnesses):
   * `witness_windowTM_and_turingEMA` (Section 3),
   * `witness_boundedNondetWindowTM_and_ema` (Section 6, Turing machines),
   * `witness_genTRAM_and_tramEMA` and `witness_literalTRAM_with_zero` (Section 4),
   * `witness_boundedNondetGenTRAM_and_ema` (Section 6, TRAMs),
   * `witness_grammar_and_emas` (Section 7, bridging `Cslib.PostCorrespondence.Rewrites`,
     `TotalGrammarEMA`, and `PartialGrammarEMA`).

## Main results

* `smm_exists_fresh_choice`: existence of a fresh-vertex allocator `new` on `Finset X` for every
  `[Infinite X]` (Section 5, `main.tex:1174-1194`).
* `witness_windowTM_and_turingEMA`: non-degenerate 2-tape 1-window `WindowTM` and `TuringEMA`
  witness with `go`, `acc`, and `rej` transitions.
* `witness_boundedNondetWindowTM_and_ema`: non-degenerate 2-branch `BoundedNondetWindowTM` and
  `BoundedNondetTuringEMA` witness with genuinely distinct successors from a common state.
* `witness_genTRAM_and_tramEMA`: non-degenerate 2-register `GenTRAM` and `TRAMEMA` witness.
* `witness_literalTRAM_with_zero`: non-degenerate clash-free `LiteralTRAM` witness embedded into
  both `GenTRAM` and `TRAMEMA` via `literalTRAM_to_genTRAM_of_zero`.
* `witness_boundedNondetGenTRAM_and_ema`: non-degenerate 2-branch `BoundedNondetGenTRAM` and
  `BoundedNondetTRAMEMA` witness.
* `witness_grammar_and_emas`: non-degenerate 2-rule `Grammar Bool` witness simultaneously
  realized via `Cslib.PostCorrespondence.Rewrites`, `TotalGrammarEMA`, and `PartialGrammarEMA`.
-/

public section

namespace Papers.arxiv_1001_2160

/-! ### Section 5: Schönhage Storage Modification Machine fresh-vertex allocator -/

/-- Section 5 (`main.tex:1174-1194`): over any infinite universe `X` of vertices, there exists a
fresh-vertex choice function `new : Finset X → X × Finset X` allocating a vertex `(new A).1 ∉ A`
together with the strictly larger finite vertex set `(new A).2 = Finset.cons (new A).1 A _`. -/
theorem smm_exists_fresh_choice (X : Type*) [Infinite X] :
    ∃ new : Finset X → X × Finset X,
      ∀ A : Finset X,
        (new A).1 ∉ A ∧
        (∀ y : X, y ∈ (new A).2 ↔ y = (new A).1 ∨ y ∈ A) ∧
        A.card < (new A).2.card := by
  refine ⟨fun A ↦
    let h := Infinite.exists_notMem_finset A
    (Classical.choose h, Finset.cons (Classical.choose h) A (Classical.choose_spec h)), fun A ↦ ?_⟩
  have hx : Classical.choose (Infinite.exists_notMem_finset A) ∉ A :=
    Classical.choose_spec (Infinite.exists_notMem_finset A)
  refine ⟨hx, fun y ↦ by simp, ?_⟩
  rw [Finset.card_cons]
  exact Nat.lt_succ_self A.card

private lemma disjoint_true_false_slice {α : Type*} (p : α → Bool) :
    Disjoint { lc : Bool × α | lc.1 = true ∧ p lc.2 = true }
      { lc : Bool × α | lc.1 = true ∧ p lc.2 = false } := by
  rw [Set.disjoint_left]
  rintro lc ⟨_, h1⟩ ⟨_, h2⟩
  rw [h1] at h2
  exact Bool.noConfusion h2

/-! ### Section 3 & Section 6: Non-degenerate `WindowTM` and `TuringEMA` witnesses -/

/-- Non-degenerate 2-tape (`n = 2`), 1-window (`k = 1`), `Q = Bool`, `Γ = Bool` witness for
`WindowTM` and `TuringEMA` (`windowTM_to_turingEMA_step`), exhibiting nonempty disjoint
`acceptLocal` and `rejectLocal`, nontrivial tape flips and opposite head moves (`+1`, `-1`),
and concrete `go`, `acc`, and `rej` steps. -/
theorem witness_windowTM_and_turingEMA :
    ∃ (M : WindowTM 2 1 Bool Bool) (A : TuringEMA 2 Bool Bool),
      M.acceptLocal.Nonempty ∧
      M.rejectLocal.Nonempty ∧
      A.initState = M.initState ∧
      (∀ cfg : WindowTMConfig 2 Bool Bool,
        A.toDetEMA.step (turingConfigToState cfg) = (M.step cfg).map turingConfigToState) ∧
      (∃ cfg cfg' : WindowTMConfig 2 Bool Bool,
        turingConfigToState cfg' ∈ A.toDetEMA.step (turingConfigToState cfg) ∧
        cfg'.status = Status.go ∧ cfg'.state = true ∧ cfg'.head 0 = 1 ∧ cfg'.head 1 = -1 ∧
        cfg'.tape 0 0 = true ∧ cfg'.tape 1 0 = true) ∧
      (∃ cfg cfg' : WindowTMConfig 2 Bool Bool,
        turingConfigToState cfg' ∈ A.toDetEMA.step (turingConfigToState cfg) ∧
        cfg'.status = Status.acc) ∧
      (∃ cfg cfg' : WindowTMConfig 2 Bool Bool,
        turingConfigToState cfg' ∈ A.toDetEMA.step (turingConfigToState cfg) ∧
        cfg'.status = Status.rej) := by
  let off0 : WindowOffset 1 := WindowOffset.zero 1
  let offP : WindowOffset 1 := WindowOffset.ofNatAbsLe 1 (by omega)
  let offM : WindowOffset 1 := WindowOffset.ofNatAbsLe (-1) (by omega)
  let M : WindowTM 2 1 Bool Bool :=
    { initState := false
      acceptLocal := { lc | lc.1 = true ∧ lc.2 0 off0 = true }
      rejectLocal := { lc | lc.1 = true ∧ lc.2 0 off0 = false }
      disjoint_final :=
        disjoint_true_false_slice (fun w : Fin 2 → WindowOffset 1 → Bool ↦ w 0 off0)
      delta := fun lc ↦ !lc.1
      write := fun i lc d ↦ if d = off0 then !(lc.2 i d) else lc.2 i d
      move := fun i _ ↦ if i = 0 then offP else offM }
  let A : TuringEMA 2 Bool Bool := M.toPartial.toTuringEMA
  have hstep : ∀ cfg : WindowTMConfig 2 Bool Bool,
      A.toDetEMA.step (turingConfigToState cfg) = (M.step cfg).map turingConfigToState :=
    windowTM_to_turingEMA_step M
  refine ⟨M, A, ?_, ?_, rfl, hstep, ?_, ?_, ?_⟩
  · exact ⟨(true, fun _ _ ↦ true), rfl, rfl⟩
  · exact ⟨(true, fun _ _ ↦ false), rfl, rfl⟩
  · let cfg0 : WindowTMConfig 2 Bool Bool :=
      ⟨Status.go, false, fun _ ↦ 0, fun _ _ ↦ false⟩
    let cfg1 : WindowTMConfig 2 Bool Bool :=
      applyWindowAction cfg0 (M.nextStatus (cfg0.localCfg 1))
        (M.delta (cfg0.localCfg 1)) (fun i ↦ M.write i (cfg0.localCfg 1))
        (fun i ↦ M.move i (cfg0.localCfg 1))
    refine ⟨cfg0, cfg1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep cfg0, WindowTM.step_of_go M rfl]
      exact Part.mem_map turingConfigToState (Part.mem_some _)
    · rw [applyWindowAction_status]
      exact M.nextStatus_of_go (by simp [M, cfg0]) (by simp [M, cfg0])
    · simp [cfg1, M, cfg0]
    · simp [cfg1, M, cfg0, offP]
    · simp [cfg1, M, cfg0, offM]
    · dsimp only [cfg1]
      rw [applyWindowAction_tape, updateWindowTape_of_mem]
      · simp [M, cfg0, off0]; rfl
      · simp [cfg0]
    · dsimp only [cfg1]
      rw [applyWindowAction_tape, updateWindowTape_of_mem]
      · simp [M, cfg0, off0]; rfl
      · simp [cfg0]
  · let cfgAcc : WindowTMConfig 2 Bool Bool :=
      ⟨Status.go, true, fun _ ↦ 0, fun _ _ ↦ true⟩
    let cfgAcc' : WindowTMConfig 2 Bool Bool :=
      applyWindowAction cfgAcc (M.nextStatus (cfgAcc.localCfg 1))
        (M.delta (cfgAcc.localCfg 1)) (fun i ↦ M.write i (cfgAcc.localCfg 1))
        (fun i ↦ M.move i (cfgAcc.localCfg 1))
    refine ⟨cfgAcc, cfgAcc', ?_, ?_⟩
    · rw [hstep cfgAcc, WindowTM.step_of_go M rfl]
      exact Part.mem_map turingConfigToState (Part.mem_some _)
    · rw [applyWindowAction_status]
      exact M.nextStatus_of_acc (by simp [M, cfgAcc])
  · let cfgRej : WindowTMConfig 2 Bool Bool :=
      ⟨Status.go, true, fun _ ↦ 0, fun _ _ ↦ false⟩
    let cfgRej' : WindowTMConfig 2 Bool Bool :=
      applyWindowAction cfgRej (M.nextStatus (cfgRej.localCfg 1))
        (M.delta (cfgRej.localCfg 1)) (fun i ↦ M.write i (cfgRej.localCfg 1))
        (fun i ↦ M.move i (cfgRej.localCfg 1))
    refine ⟨cfgRej, cfgRej', ?_, ?_⟩
    · rw [hstep cfgRej, WindowTM.step_of_go M rfl]
      exact Part.mem_map turingConfigToState (Part.mem_some _)
    · rw [applyWindowAction_status]
      exact M.nextStatus_of_rej (by simp [M, cfgRej]) (by simp [M, cfgRej])

/-- Non-degenerate 2-branch `BoundedNondetWindowTM` and `BoundedNondetTuringEMA` witness
(Section 6, `boundedNondet_turing_forward`) with two genuinely distinct successors from the same
configuration. -/
theorem witness_boundedNondetWindowTM_and_ema :
    ∃ (M : BoundedNondetWindowTM 2 1 Bool Bool) (A : BoundedNondetTuringEMA 2 Bool Bool),
      A.initState = M.initState ∧
      (∀ cfg cfg',
        A.toEMA.Step (turingConfigToState cfg) (turingConfigToState cfg') ↔ M.Step cfg cfg') ∧
      (∃ cfg cfg₁ cfg₂ : WindowTMConfig 2 Bool Bool,
        A.toEMA.Step (turingConfigToState cfg) (turingConfigToState cfg₁) ∧
        A.toEMA.Step (turingConfigToState cfg) (turingConfigToState cfg₂) ∧ cfg₁ ≠ cfg₂) := by
  let offP : WindowOffset 1 := WindowOffset.ofNatAbsLe 1 (by omega)
  let offM : WindowOffset 1 := WindowOffset.ofNatAbsLe (-1) (by omega)
  let B₁ : PartialWindowTM 2 1 Bool Bool :=
    { initState := false
      trans := fun lc ↦ some (Status.go, true, lc.2, fun _ ↦ offP) }
  let B₂ : PartialWindowTM 2 1 Bool Bool :=
    { initState := false
      trans := fun lc ↦ some (Status.acc, false, lc.2, fun _ ↦ offM) }
  let M : BoundedNondetWindowTM 2 1 Bool Bool :=
    { initState := false
      branches := [B₁, B₂]
      branches_init := by intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
                          rcases hB with rfl | rfl <;> rfl }
  obtain ⟨A, hinit, hstep⟩ := boundedNondet_turing_forward M
  let cfg : WindowTMConfig 2 Bool Bool := ⟨Status.go, false, fun _ ↦ 0, fun _ _ ↦ false⟩
  let cfg₁ : WindowTMConfig 2 Bool Bool :=
    applyWindowAction cfg Status.go true (cfg.localCfg 1).2 (fun _ ↦ offP)
  let cfg₂ : WindowTMConfig 2 Bool Bool :=
    applyWindowAction cfg Status.acc false (cfg.localCfg 1).2 (fun _ ↦ offM)
  refine ⟨M, A, hinit, hstep, cfg, cfg₁, cfg₂, ?_, ?_, ?_⟩
  · rw [hstep]
    refine ⟨B₁, by simp [M], ?_⟩
    rw [PartialWindowTM.step_of_go B₁ rfl]
    exact Part.mem_some _
  · rw [hstep]
    refine ⟨B₂, by simp [M], ?_⟩
    rw [PartialWindowTM.step_of_go B₂ rfl]
    exact Part.mem_some _
  · intro heq
    have hs := congrArg WindowTMConfig.status heq
    simp [cfg₁, cfg₂] at hs

/-! ### Section 4 & Section 6: Non-degenerate `GenTRAM`, `LiteralTRAM`, and `TRAMEMA` witnesses -/

/-- The family `{0, succ}` of two RAM operations (`f_0() = 0`, `f_1(x) = x + 1`). -/
@[expose] def RamOps.zeroSucc : RamOps where
  numOps := 2
  arity := fun i ↦ if i.val = 0 then 0 else 1
  eval := fun i x ↦
    if h : i.val = 0 then 0
    else x ⟨0, by simp [h]⟩ + 1

/-- Non-degenerate 2-register (`n = 2`), `ops = RamOps.succ`, `Q = Bool` witness for `GenTRAM`
and `TRAMEMA` (`genTRAM_to_tramEMA`), with a nontrivial register-equality test, nonempty disjoint
`acceptLocal` and `rejectLocal`, clash-free simultaneous writes to registers `1` and `2`, and
concrete transitions. -/
theorem witness_genTRAM_and_tramEMA :
    ∃ (M : GenTRAM 2 RamOps.succ Bool) (A : TRAMEMA 2 RamOps.succ Bool),
      M.acceptLocal.Nonempty ∧
      M.rejectLocal.Nonempty ∧
      A.initState = M.initState ∧
      (∀ cfg : TRAMConfig Bool,
        A.toDetEMA.step (tramConfigToState cfg) = (M.step cfg).map tramConfigToState) ∧
      (∃ cfg cfg' : TRAMConfig Bool,
        tramConfigToState cfg' ∈ A.toDetEMA.step (tramConfigToState cfg) ∧
        cfg'.status = Status.go ∧ cfg'.state = true ∧ cfg'.mem 1 = 1 ∧ cfg'.mem 2 = 3) ∧
      (∃ cfg cfg' : TRAMConfig Bool,
        tramConfigToState cfg' ∈ A.toDetEMA.step (tramConfigToState cfg) ∧
        cfg'.status = Status.acc) := by
  let opSucc : Fin RamOps.succ.numOps := ⟨0, Nat.zero_lt_one⟩
  let r1 : RamMemTerm 2 RamOps.succ := .regConst ⟨0, Nat.zero_lt_two⟩
  let r2 : RamMemTerm 2 RamOps.succ := .regConst ⟨1, Nat.one_lt_two⟩
  let val1 : RamMemTerm 2 RamOps.succ := .op opSucc (fun _ ↦ .deref r1)
  let val2 : RamMemTerm 2 RamOps.succ := .op opSucc (fun _ ↦ .op opSucc (fun _ ↦ .deref r2))
  let M : GenTRAM 2 RamOps.succ Bool :=
    { initState := false
      numTests := 1
      tests := fun _ ↦ (.deref r1, .deref r2)
      acceptLocal := { lc | lc.1 = true ∧ lc.2 0 = true }
      rejectLocal := { lc | lc.1 = true ∧ lc.2 0 = false }
      disjoint_final := disjoint_true_false_slice (fun b : Fin 1 → Bool ↦ b 0)
      delta := fun lc ↦ !lc.1
      writes := fun _ ↦ [(r1, val1), (r2, val2)]
      clash_free := fun _ c ↦ by
        intro p₁ hp₁ p₂ hp₂ haeq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp₁ hp₂
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
        · rfl
        · simp [r1, r2] at haeq
        · simp [r1, r2] at haeq
        · rfl }
  obtain ⟨A, hinit, _, hstep⟩ := genTRAM_to_tramEMA M
  refine ⟨M, A, ?_, ?_, hinit, hstep, ?_, ?_⟩
  · exact ⟨(true, fun _ ↦ true), rfl, rfl⟩
  · exact ⟨(true, fun _ ↦ false), rfl, rfl⟩
  · let cfg0 : TRAMConfig Bool := ⟨Status.go, false, fun a ↦ if a = 2 then 1 else 0⟩
    let cfg1 : TRAMConfig Bool :=
      ⟨M.nextStatus (M.toPartial.localCfg cfg0), M.delta (M.toPartial.localCfg cfg0),
        applyMemWrites cfg0.mem (M.writes (M.toPartial.localCfg cfg0))⟩
    refine ⟨cfg0, cfg1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hstep cfg0, GenTRAM.step_of_go M rfl]
      exact Part.mem_map tramConfigToState (Part.mem_some _)
    · exact M.nextStatus_of_go (fun h ↦ Bool.noConfusion h.1) (fun h ↦ Bool.noConfusion h.1)
    · simp [cfg1, M, cfg0]
    · have hmem1 : (r1, val1) ∈ M.writes (M.toPartial.localCfg cfg0) := by simp [M]
      have happ := applyMemWrites_of_mem cfg0.mem _ (M.clash_free cfg0.state cfg0.mem) hmem1
      simpa [cfg1, r1, val1, opSucc, cfg0] using happ
    · have hmem2 : (r2, val2) ∈ M.writes (M.toPartial.localCfg cfg0) := by simp [M]
      have happ := applyMemWrites_of_mem cfg0.mem _ (M.clash_free cfg0.state cfg0.mem) hmem2
      simpa [cfg1, r2, val2, opSucc, cfg0] using happ
  · let cfgAcc : TRAMConfig Bool := ⟨Status.go, true, fun _ ↦ 5⟩
    let cfgAcc' : TRAMConfig Bool :=
      ⟨M.nextStatus (M.toPartial.localCfg cfgAcc), M.delta (M.toPartial.localCfg cfgAcc),
        applyMemWrites cfgAcc.mem (M.writes (M.toPartial.localCfg cfgAcc))⟩
    refine ⟨cfgAcc, cfgAcc', ?_, ?_⟩
    · rw [hstep cfgAcc, GenTRAM.step_of_go M rfl]
      exact Part.mem_map tramConfigToState (Part.mem_some _)
    · exact M.nextStatus_of_acc ⟨rfl, rfl⟩

/-- Non-degenerate clash-free `LiteralTRAM 2 1 RamOps.zeroSucc Bool` witness, embedded into both
`GenTRAM` and `TRAMEMA` via `literalTRAM_to_genTRAM_of_zero`. -/
theorem witness_literalTRAM_with_zero :
    ∃ (M : LiteralTRAM 2 1 RamOps.zeroSucc Bool)
      (G : GenTRAM 2 RamOps.zeroSucc Bool)
      (A : TRAMEMA 2 RamOps.zeroSucc Bool),
      M.acceptLocal.Nonempty ∧
      M.rejectLocal.Nonempty ∧
      (∀ cfg : TRAMConfig Bool, M.IsClashFreeAt cfg) ∧
      (∀ cfg : TRAMConfig Bool,
        A.toDetEMA.step (tramConfigToState cfg) = (M.step cfg).map tramConfigToState ∧
        G.step cfg = M.step cfg) ∧
      (∃ cfg cfg' : TRAMConfig Bool,
        tramConfigToState cfg' ∈ A.toDetEMA.step (tramConfigToState cfg) ∧
        cfg'.status = Status.go ∧ cfg'.mem 1 = 0) := by
  let opZero : Fin RamOps.zeroSucc.numOps := ⟨0, Nat.zero_lt_two⟩
  let h0arity : RamOps.zeroSucc.arity opZero = 0 := rfl
  let h0eval : ∀ x, RamOps.zeroSucc.eval opZero x = 0 := fun _ ↦ rfl
  let zeroLit : LiteralTerm 2 1 RamOps.zeroSucc :=
    .op opZero (fun j ↦ Fin.elim0 j)
  let M : LiteralTRAM 2 1 RamOps.zeroSucc Bool :=
    { initState := false
      acceptLocal := { lc | lc.1 = true ∧ lc.2 (Sum.inl (⟨0, Nat.zero_lt_two⟩, 0)) = true }
      rejectLocal := { lc | lc.1 = true ∧ lc.2 (Sum.inl (⟨0, Nat.zero_lt_two⟩, 0)) = false }
      disjoint_final :=
        disjoint_true_false_slice (fun b : LiteralTestIdx 2 1 → Bool ↦
          b (Sum.inl (⟨0, Nat.zero_lt_two⟩, 0)))
      delta := fun lc ↦ !lc.1
      write := fun _ _ _ ↦ zeroLit }
  have hcf : ∀ cfg : TRAMConfig Bool, M.IsClashFreeAt cfg := fun _ _ _ _ _ _ ↦ rfl
  obtain ⟨G, A, _, _, hGstep, hAstep⟩ :=
    literalTRAM_to_genTRAM_of_zero M hcf opZero h0arity h0eval
  refine ⟨M, G, A, ?_, ?_, hcf, fun cfg ↦ ⟨hAstep cfg, hGstep cfg⟩, ?_⟩
  · exact ⟨(true, fun _ ↦ true), rfl, rfl⟩
  · exact ⟨(true, fun _ ↦ false), rfl, rfl⟩
  · let cfg0 : TRAMConfig Bool := ⟨Status.go, false, fun _ ↦ 7⟩
    let cfg1 : TRAMConfig Bool :=
      ⟨M.nextStatus (literalLocalCfg 2 1 cfg0), M.delta (literalLocalCfg 2 1 cfg0),
        M.nextMem cfg0⟩
    refine ⟨cfg0, cfg1, ?_, ?_, ?_⟩
    · rw [hAstep cfg0]
      exact Part.mem_map tramConfigToState ⟨⟨rfl, hcf cfg0⟩, rfl⟩
    · exact M.nextStatus_of_go (by simp [M, cfg0]) (by simp [M, cfg0])
    · have h1 := M.nextMem_of_addressed cfg0 (hcf cfg0) ⟨0, Nat.zero_lt_two⟩ 0
      simpa [cfg1, M, zeroLit, opZero, RamOps.zeroSucc] using h1

/-- Non-degenerate 2-branch `BoundedNondetGenTRAM` and `BoundedNondetTRAMEMA` witness
(Section 6, `boundedNondet_tram_forward`) with two genuinely distinct successors. -/
theorem witness_boundedNondetGenTRAM_and_ema :
    ∃ (M : BoundedNondetGenTRAM 2 RamOps.succ Bool) (A : BoundedNondetTRAMEMA 2 RamOps.succ Bool),
      A.initState = M.initState ∧
      (∀ cfg cfg',
        A.toEMA.Step (tramConfigToState cfg) (tramConfigToState cfg') ↔ M.Step cfg cfg') ∧
      (∃ cfg cfg₁ cfg₂ : TRAMConfig Bool,
        A.toEMA.Step (tramConfigToState cfg) (tramConfigToState cfg₁) ∧
        A.toEMA.Step (tramConfigToState cfg) (tramConfigToState cfg₂) ∧ cfg₁ ≠ cfg₂) := by
  let B₁ : PartialGenTRAM 2 RamOps.succ Bool :=
    { initState := false
      numTests := 0
      tests := Fin.elim0
      transition := fun _ ↦ some (Status.go, true, []) }
  let B₂ : PartialGenTRAM 2 RamOps.succ Bool :=
    { initState := false
      numTests := 0
      tests := Fin.elim0
      transition := fun _ ↦ some (Status.acc, false, []) }
  let M : BoundedNondetGenTRAM 2 RamOps.succ Bool :=
    { initState := false
      branches := [B₁, B₂]
      branches_init := by intro B hB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
                          rcases hB with rfl | rfl <;> rfl }
  obtain ⟨A, hinit, hstep⟩ := boundedNondet_tram_forward M
  let cfg : TRAMConfig Bool := ⟨Status.go, false, fun _ ↦ 0⟩
  let cfg₁ : TRAMConfig Bool := ⟨Status.go, true, cfg.mem⟩
  let cfg₂ : TRAMConfig Bool := ⟨Status.acc, false, cfg.mem⟩
  have hnil : applyMemWrites cfg.mem ([] : List (RamMemTerm 2 RamOps.succ × _)) = cfg.mem :=
    funext fun a ↦ applyMemWrites_of_not_mem cfg.mem [] a (by simp)
  refine ⟨M, A, hinit, hstep, cfg, cfg₁, cfg₂, ?_, ?_, ?_⟩
  · rw [hstep]
    refine ⟨B₁, by simp [M], ?_⟩
    rw [PartialGenTRAM.step_of_go B₁ rfl]
    exact ⟨isClashFreeWrites_nil cfg.mem, by simp [B₁, cfg₁, hnil]⟩
  · rw [hstep]
    refine ⟨B₂, by simp [M], ?_⟩
    rw [PartialGenTRAM.step_of_go B₂ rfl]
    exact ⟨isClashFreeWrites_nil cfg.mem, by simp [B₂, cfg₂, hnil]⟩
  · intro heq
    have hs := congrArg TRAMConfig.status heq
    simp [cfg₁, cfg₂] at hs

/-! ### Section 7: Non-degenerate `Grammar`, `TotalGrammarEMA`, and `PartialGrammarEMA` witness -/

/-- Non-degenerate 2-rule `Grammar Bool` witness simultaneously realized via
`Cslib.PostCorrespondence.Rewrites`, `TotalGrammarEMA` (`grammar_to_totalGrammarEMA`), and
`PartialGrammarEMA` (`grammar_to_partialGrammarEMA`), with an explicit multi-step derivation. -/
theorem witness_grammar_and_emas :
    ∃ (G : Grammar Bool) (Atot : TotalGrammarEMA Bool) (Apart : PartialGrammarEMA Bool),
      G.rules.length = 2 ∧
      (∀ U V, Atot.WordReaches U V ↔ G.Reaches U V) ∧
      (∀ U V, Apart.WordStep U V ↔ G.Step U V) ∧
      (∀ U V, Apart.WordReaches U V ↔ G.Reaches U V) ∧
      G.Step [true, false, false] [false, true, false] ∧
      Cslib.PostCorrespondence.Rewrites G.toDominoPred [true, false, false] [false, true, false] ∧
      Apart.WordStep [true, false, false] [false, true, false] ∧
      Apart.WordReaches [true, false, false] [true, false] ∧
      Atot.WordReaches [true, false, false] [true, false] := by
  let r₁ : GrammarRule Bool := ⟨[true, false], [false, true]⟩
  let r₂ : GrammarRule Bool := ⟨[false, true, false], [true, false]⟩
  let G : Grammar Bool := ⟨[r₁, r₂]⟩
  obtain ⟨Atot, _, hTotR⟩ := grammar_to_totalGrammarEMA G
  obtain ⟨Apart, hPartS, hPartR⟩ := grammar_to_partialGrammarEMA G
  have hs1 : G.Step [true, false, false] [false, true, false] :=
    ⟨r₁, by simp [G], [], [false], rfl, rfl⟩
  have hs2 : G.Step [false, true, false] [true, false] :=
    ⟨r₂, by simp [G], [], [], rfl, rfl⟩
  have hr12 : G.Reaches [true, false, false] [true, false] :=
    Relation.ReflTransGen.tail (Relation.ReflTransGen.single hs1) hs2
  refine ⟨G, Atot, Apart, rfl, hTotR, hPartS, hPartR, hs1,
    (grammar_step_iff_cslib_rewrites G _ _).mp hs1,
    (hPartS _ _).mpr hs1,
    (hPartR _ _).mpr hr12,
    (hTotR _ _).mpr hr12⟩

end Papers.arxiv_1001_2160
