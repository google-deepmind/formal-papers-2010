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

public import Papers.arxiv_1001_2160.TRAM
import Mathlib.Data.Fintype.Pi

/-!
# Generalized Transition RAMs (`GenTRAM`) and Forward Representation Theorem

This module defines the repaired generalized term-addressing `n`-TRAM models (`PartialGenTRAM`
and `GenTRAM`, matching `main.tex:1022-1030` and `def:C_RAM`) and proves the forward EMA
representation theorem (`partialGenTRAM_to_tramEMA`, `genTRAM_to_tramEMA`), run-level equivalence
(`tram_isRun_iff_of_step_eq`), and the forward embedding of clash-free `LiteralTRAM`s when a
0-ary constant `0` is supplied in `ops` (`literalTRAM_to_genTRAM_of_zero`). The converse direction
and Section 6 bounded nondeterminism extension are proved in `TRAMConverse.lean`.

## Main definitions

* `Papers.arxiv_1001_2160.IsClashFreeWrites`, `applyMemWrites`: semantics of simultaneous
  computed-address register writes.
* `Papers.arxiv_1001_2160.PartialGenTRAM`: partial generalized term-addressing `n`-TRAM.
* `Papers.arxiv_1001_2160.GenTRAM`: total clash-free generalized term-addressing `n`-TRAM.

## Main results

* `partialGenTRAM_to_tramEMA`, `genTRAM_to_tramEMA`: forward representation theorem into
  `𝒞^{(n)}_{TRAM}`.
* `tram_isRun_iff_of_step_eq`: run-level correspondence with `DetEMA.IsRun`.
* `literalTRAM_to_genTRAM_of_zero`: embedding of clash-free `LiteralTRAM`s when `0` is in `ops`.
-/

public section

namespace Papers.arxiv_1001_2160

universe u

/-! ### Simultaneous memory writes and deduplication -/

/-- Clash-freedom of a finite list of simultaneous register writes `(addr, val)` on memory `c`. -/
@[expose] def IsClashFreeWrites {n : ℕ} {ops : RamOps}
    (c : ℕ → ℕ) (ws : List (RamMemTerm n ops × RamMemTerm n ops)) : Prop :=
  ∀ p₁ ∈ ws, ∀ p₂ ∈ ws, p₁.1.eval c = p₂.1.eval c → p₁.2.eval c = p₂.2.eval c

@[simp] theorem isClashFreeWrites_nil {n : ℕ} {ops : RamOps} (c : ℕ → ℕ) :
    IsClashFreeWrites (n := n) (ops := ops) c [] := fun _ h ↦ by simp at h

/-- Apply a list of simultaneous register writes `(addr, val)` to memory `c` (using the first
matching write for each address; independent of list order when `IsClashFreeWrites c ws`). -/
@[expose] def applyMemWrites {n : ℕ} {ops : RamOps}
    (c : ℕ → ℕ) (ws : List (RamMemTerm n ops × RamMemTerm n ops)) : ℕ → ℕ :=
  fun a ↦
    match ws.find? (fun p ↦ decide (p.1.eval c = a)) with
    | some p => p.2.eval c
    | none => c a

theorem applyMemWrites_of_mem {n : ℕ} {ops : RamOps}
    (c : ℕ → ℕ) (ws : List (RamMemTerm n ops × RamMemTerm n ops))
    (hcf : IsClashFreeWrites c ws) {p : RamMemTerm n ops × RamMemTerm n ops} (hp : p ∈ ws) :
    applyMemWrites c ws (p.1.eval c) = p.2.eval c := by
  unfold applyMemWrites
  cases hfind : ws.find? (fun q ↦ decide (q.1.eval c = p.1.eval c)) with
  | none =>
    have hall := List.find?_eq_none.mp hfind p hp
    simp at hall
  | some q =>
    have hqmem : q ∈ ws := List.mem_of_find?_eq_some hfind
    have hqeq : q.1.eval c = p.1.eval c := by
      have := List.find?_some hfind
      simpa using this
    exact hcf q hqmem p hp hqeq

theorem applyMemWrites_of_not_mem {n : ℕ} {ops : RamOps}
    (c : ℕ → ℕ) (ws : List (RamMemTerm n ops × RamMemTerm n ops)) (a : ℕ)
    (hno : ∀ p ∈ ws, p.1.eval c ≠ a) :
    applyMemWrites c ws a = c a := by
  unfold applyMemWrites
  have hfind : ws.find? (fun q ↦ decide (q.1.eval c = a)) = none := by
    rw [List.find?_eq_none]
    intro q hq
    simp [hno q hq]
  rw [hfind]

/-- Deduplicate a list of writes keeping one entry per address equivalence class according to
Boolean relation `eqAddr`. -/
@[expose] def dedupWrites {n : ℕ} {ops : RamOps}
    (eqAddr : RamMemTerm n ops → RamMemTerm n ops → Bool) :
    List (RamMemTerm n ops × RamMemTerm n ops) → List (RamMemTerm n ops × RamMemTerm n ops)
  | [] => []
  | p :: rest => p :: (dedupWrites eqAddr rest).filter (fun q ↦ !eqAddr p.1 q.1)

private theorem dedupWrites_subset {n : ℕ} {ops : RamOps}
    (eqAddr : RamMemTerm n ops → RamMemTerm n ops → Bool) :
    ∀ ws : List (RamMemTerm n ops × RamMemTerm n ops),
      ∀ p ∈ dedupWrites eqAddr ws, p ∈ ws
  | [], _, h => by simp [dedupWrites] at h
  | a :: rest, p, h => by
      simp only [dedupWrites, List.mem_cons, List.mem_filter] at h
      rcases h with rfl | ⟨hmem, _⟩
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (dedupWrites_subset eqAddr rest p hmem)

private theorem dedupWrites_pairwise {n : ℕ} {ops : RamOps}
    (c : ℕ → ℕ) (eqAddr : RamMemTerm n ops → RamMemTerm n ops → Bool) :
    ∀ ws : List (RamMemTerm n ops × RamMemTerm n ops),
      (∀ p₁ ∈ ws, ∀ p₂ ∈ ws, eqAddr p₁.1 p₂.1 = decide (p₁.1.eval c = p₂.1.eval c)) →
      (dedupWrites eqAddr ws).Pairwise (fun p₁ p₂ ↦ p₁.1.eval c ≠ p₂.1.eval c)
  | [], _ => List.Pairwise.nil
  | a :: rest, heq => by
      rw [dedupWrites, List.pairwise_cons]
      refine ⟨?_, ?_⟩
      · intro q hq
        rw [List.mem_filter] at hq
        have hqmem : q ∈ rest := dedupWrites_subset eqAddr rest q hq.1
        have hrel := heq a List.mem_cons_self q (List.mem_cons_of_mem a hqmem)
        have hfalse : eqAddr a.1 q.1 = false := by simpa using hq.2
        rw [hfalse] at hrel
        simpa using hrel.symm
      · exact List.Pairwise.filter _ (dedupWrites_pairwise c eqAddr rest
          (fun p₁ hp₁ p₂ hp₂ ↦ heq p₁ (List.mem_cons_of_mem a hp₁) p₂ (List.mem_cons_of_mem a hp₂)))

private theorem dedupWrites_cover {n : ℕ} {ops : RamOps}
    (c : ℕ → ℕ) (eqAddr : RamMemTerm n ops → RamMemTerm n ops → Bool) :
    ∀ ws : List (RamMemTerm n ops × RamMemTerm n ops),
      (∀ p₁ ∈ ws, ∀ p₂ ∈ ws, eqAddr p₁.1 p₂.1 = decide (p₁.1.eval c = p₂.1.eval c)) →
      ∀ p ∈ ws, ∃ q ∈ dedupWrites eqAddr ws, q.1.eval c = p.1.eval c
  | [], _, _, h => by simp at h
  | a :: rest, heq, p, hp => by
      rcases List.mem_cons.mp hp with rfl | hprest
      · exact ⟨p, List.mem_cons_self, rfl⟩
      · obtain ⟨q, hqmem, hqval⟩ := dedupWrites_cover c eqAddr rest
          (fun p₁ hp₁ p₂ hp₂ ↦ heq p₁ (List.mem_cons_of_mem a hp₁) p₂ (List.mem_cons_of_mem a hp₂))
          p hprest
        have hqrest : q ∈ rest := dedupWrites_subset eqAddr rest q hqmem
        have hrel := heq a List.mem_cons_self q (List.mem_cons_of_mem a hqrest)
        cases hcmp : eqAddr a.1 q.1 with
        | true =>
          rw [hcmp] at hrel
          have haq : a.1.eval c = q.1.eval c := by simpa using hrel.symm
          exact ⟨a, List.mem_cons_self, haq.trans hqval⟩
        | false =>
          refine ⟨q, List.mem_cons_of_mem a ?_, hqval⟩
          rw [List.mem_filter]
          exact ⟨hqmem, by simp [hcmp]⟩

/-! ### Generalized term-addressing `n`-TRAMs (`PartialGenTRAM` and `GenTRAM`) -/

/-- Partial generalized term-addressing `n`-TRAM matching `def:C_RAM` and `main.tex:1022-1030`. -/
structure PartialGenTRAM (n : ℕ) (ops : RamOps) (Q : Type u) : Type u where
  /-- Initial control state `q_0 ∈ Q`. -/
  initState : Q
  /-- Number of ground memory-term equality tests. -/
  numTests : ℕ
  /-- Finite family of equality tests `(t_i, t'_i)` among `RamMemTerm n ops`. -/
  tests : Fin numTests → RamMemTerm n ops × RamMemTerm n ops
  /-- Local transition table: `none` denotes a stuck configuration; `some (s', q', ws)` gives
  the next status, next control state, and finite list of simultaneous register writes. -/
  transition : Q × (Fin numTests → Bool) →
    Option (Status × Q × List (RamMemTerm n ops × RamMemTerm n ops))

/-- Boolean test vector evaluated by a `PartialGenTRAM` on memory `c`. -/
@[expose] def PartialGenTRAM.testVec {n : ℕ} {ops : RamOps} {Q : Type u}
    (M : PartialGenTRAM n ops Q) (c : ℕ → ℕ) : Fin M.numTests → Bool :=
  fun i ↦ decide ((M.tests i).1.eval c = (M.tests i).2.eval c)

theorem PartialGenTRAM.testVec_apply {n : ℕ} {ops : RamOps} {Q : Type u}
    (M : PartialGenTRAM n ops Q) (c : ℕ → ℕ) (i : Fin M.numTests) :
    M.testVec c i = decide ((M.tests i).1.eval c = (M.tests i).2.eval c) := rfl

/-- Local configuration `(q, testVec c)` seen by a `PartialGenTRAM`. -/
@[simps, expose] def PartialGenTRAM.localCfg {n : ℕ} {ops : RamOps} {Q : Type u}
    (M : PartialGenTRAM n ops Q) (cfg : TRAMConfig Q) : Q × (Fin M.numTests → Bool) :=
  (cfg.state, M.testVec cfg.mem)

/-- One-step partial transition of a `PartialGenTRAM`: defined when `cfg.status = go`,
`M.transition (M.localCfg cfg) = some (s', q', ws)`, and `ws` is clash-free on `cfg.mem`. -/
@[expose] def PartialGenTRAM.step {n : ℕ} {ops : RamOps} {Q : Type u}
    (M : PartialGenTRAM n ops Q) (cfg : TRAMConfig Q) : Part (TRAMConfig Q) :=
  if cfg.status = Status.go then
    match M.transition (M.localCfg cfg) with
    | none => Part.none
    | some (s', q', ws) =>
        ⟨IsClashFreeWrites cfg.mem ws, fun _ ↦ ⟨s', q', applyMemWrites cfg.mem ws⟩⟩
  else
    Part.none

theorem PartialGenTRAM.step_of_go {n : ℕ} {ops : RamOps} {Q : Type u}
    (M : PartialGenTRAM n ops Q) {cfg : TRAMConfig Q} (hgo : cfg.status = Status.go) :
    M.step cfg = match M.transition (M.localCfg cfg) with
      | none => Part.none
      | some (s', q', ws) =>
          ⟨IsClashFreeWrites cfg.mem ws, fun _ ↦ ⟨s', q', applyMemWrites cfg.mem ws⟩⟩ := by
  simp [PartialGenTRAM.step, hgo]

theorem PartialGenTRAM.step_of_ne_go {n : ℕ} {ops : RamOps} {Q : Type u}
    (M : PartialGenTRAM n ops Q) {cfg : TRAMConfig Q} (hgo : cfg.status ≠ Status.go) :
    M.step cfg = Part.none := by simp [PartialGenTRAM.step, hgo]

/-- A run of a `PartialGenTRAM` on an initial segment `I ⊆ ℕ` (Section 2.2 / Section 4). -/
structure PartialGenTRAM.IsRun {n : ℕ} {ops : RamOps} {Q : Type u}
    (M : PartialGenTRAM n ops Q) (I : Set ℕ) (cfg : ∀ t : ℕ, t ∈ I → TRAMConfig Q) : Prop where
  /-- `0 ∈ I`. -/
  zero_mem : 0 ∈ I
  /-- `I` is downward closed. -/
  down_closed : ∀ t, t + 1 ∈ I → t ∈ I
  /-- Initial status is `Status.go`. -/
  init_status : (cfg 0 zero_mem).status = Status.go
  /-- Initial control state is `M.initState`. -/
  init_state : (cfg 0 zero_mem).state = M.initState
  /-- `t + 1 ∈ I` iff the one-step transition is defined at `cfg t`. -/
  step_mem_iff : ∀ t (ht : t ∈ I), t + 1 ∈ I ↔ (M.step (cfg t ht)).Dom
  /-- Each step matches `M.step`. -/
  step_eq : ∀ t (ht1 : t + 1 ∈ I),
    cfg (t + 1) ht1 = (M.step (cfg t (down_closed t ht1))).get
      ((step_mem_iff t (down_closed t ht1)).mp ht1)

/-- Total clash-free generalized term-addressing `n`-TRAM (sharp repair of Section 4). -/
structure GenTRAM (n : ℕ) (ops : RamOps) (Q : Type u) : Type u where
  /-- Initial control state `q_0 ∈ Q`. -/
  initState : Q
  /-- Number of ground memory-term equality tests. -/
  numTests : ℕ
  /-- Finite family of equality tests `(t_i, t'_i)` among `RamMemTerm n ops`. -/
  tests : Fin numTests → RamMemTerm n ops × RamMemTerm n ops
  /-- Accepting final local configurations `F^+`. -/
  acceptLocal : Set (Q × (Fin numTests → Bool))
  /-- Rejecting final local configurations `F^-`. -/
  rejectLocal : Set (Q × (Fin numTests → Bool))
  /-- Disjointness of `F^+` and `F^-`. -/
  disjoint_final : Disjoint acceptLocal rejectLocal
  /-- State transition function `δ`. -/
  delta : Q × (Fin numTests → Bool) → Q
  /-- Simultaneous register writes `(addr, val)` per local configuration. -/
  writes : Q × (Fin numTests → Bool) → List (RamMemTerm n ops × RamMemTerm n ops)
  /-- Clash-freedom of simultaneous writes on every memory `c`. -/
  clash_free : ∀ (q : Q) (c : ℕ → ℕ),
    IsClashFreeWrites c (writes (q, fun i ↦ decide ((tests i).1.eval c = (tests i).2.eval c)))

/-- Next status determined by `F^+` and `F^-`. -/
@[expose] noncomputable def GenTRAM.nextStatus {n : ℕ} {ops : RamOps} {Q : Type u}
    (M : GenTRAM n ops Q) (lc : Q × (Fin M.numTests → Bool)) : Status := by
  classical
  exact if lc ∈ M.acceptLocal then Status.acc
    else if lc ∈ M.rejectLocal then Status.rej
    else Status.go

theorem GenTRAM.nextStatus_of_acc {n : ℕ} {ops : RamOps} {Q : Type u} (M : GenTRAM n ops Q) {lc}
    (h : lc ∈ M.acceptLocal) : M.nextStatus lc = Status.acc := by
  classical simp [GenTRAM.nextStatus, h]

theorem GenTRAM.nextStatus_of_rej {n : ℕ} {ops : RamOps} {Q : Type u} (M : GenTRAM n ops Q) {lc}
    (ha : lc ∉ M.acceptLocal) (hr : lc ∈ M.rejectLocal) : M.nextStatus lc = Status.rej := by
  classical simp [GenTRAM.nextStatus, ha, hr]

theorem GenTRAM.nextStatus_of_go {n : ℕ} {ops : RamOps} {Q : Type u} (M : GenTRAM n ops Q) {lc}
    (ha : lc ∉ M.acceptLocal) (hr : lc ∉ M.rejectLocal) : M.nextStatus lc = Status.go := by
  classical simp [GenTRAM.nextStatus, ha, hr]

/-- Embed a total `GenTRAM` into `PartialGenTRAM`. -/
@[simps, expose] noncomputable def GenTRAM.toPartial {n : ℕ} {ops : RamOps} {Q : Type u}
    (M : GenTRAM n ops Q) : PartialGenTRAM n ops Q where
  initState := M.initState
  numTests := M.numTests
  tests := M.tests
  transition := fun lc ↦ some (M.nextStatus lc, M.delta lc, M.writes lc)

/-- One-step transition of a total `GenTRAM` (defined iff `cfg.status = Status.go`). -/
@[expose] noncomputable def GenTRAM.step {n : ℕ} {ops : RamOps} {Q : Type u}
    (M : GenTRAM n ops Q) (cfg : TRAMConfig Q) : Part (TRAMConfig Q) :=
  if cfg.status = Status.go then
    let lc : Q × (Fin M.numTests → Bool) :=
      (cfg.state, fun i ↦ decide ((M.tests i).1.eval cfg.mem = (M.tests i).2.eval cfg.mem))
    Part.some ⟨M.nextStatus lc, M.delta lc, applyMemWrites cfg.mem (M.writes lc)⟩
  else
    Part.none

theorem GenTRAM.step_of_go {n : ℕ} {ops : RamOps} {Q : Type u} (M : GenTRAM n ops Q)
    {cfg : TRAMConfig Q} (hgo : cfg.status = Status.go) :
    M.step cfg =
      let lc := (cfg.state,
        fun i ↦ decide ((M.tests i).1.eval cfg.mem = (M.tests i).2.eval cfg.mem))
      Part.some ⟨M.nextStatus lc, M.delta lc, applyMemWrites cfg.mem (M.writes lc)⟩ := by
  simp [GenTRAM.step, hgo]

theorem GenTRAM.step_of_ne_go {n : ℕ} {ops : RamOps} {Q : Type u} (M : GenTRAM n ops Q)
    {cfg : TRAMConfig Q} (hgo : cfg.status ≠ Status.go) :
    M.step cfg = Part.none := by simp [GenTRAM.step, hgo]

theorem GenTRAM.toPartial_step {n : ℕ} {ops : RamOps} {Q : Type u}
    (M : GenTRAM n ops Q) (cfg : TRAMConfig Q) :
    M.toPartial.step cfg = M.step cfg := by
  unfold PartialGenTRAM.step GenTRAM.step GenTRAM.toPartial PartialGenTRAM.localCfg
    PartialGenTRAM.testVec
  by_cases hgo : cfg.status = Status.go
  · simp only [hgo, ↓reduceIte]
    apply Part.ext'
    · simp [M.clash_free cfg.state cfg.mem]
    · intro _ _; rfl
  · simp [hgo]

/-! ### Forward compilation: `PartialGenTRAM` and `GenTRAM` to `𝒞^{(n)}_{TRAM}` -/

private theorem part_get_eq {α : Type*} {p : Part α} {a : α}
    (hd : p.Dom) (h : p = Part.some a) : p.get hd = a := by
  subst h; rfl

private def tramStateDynTerm {n : ℕ} {ops : RamOps} {Q : Type u} :
    GroundTerm (tramFullSig n ops Q) tramStateSort :=
  GroundTerm.app (S := tramFullSig n ops Q)
    (Sum.inr (Sum.inr (Sum.inr TRAMDynSym.state))) (fun j ↦ Fin.elim0 j)

private def tramStateConstTerm {n : ℕ} {ops : RamOps} {Q : Type u} (q : Q) :
    GroundTerm (tramFullSig n ops Q) tramStateSort :=
  GroundTerm.app (S := tramFullSig n ops Q)
    (Sum.inl (TRAMStaSym.stateConst q)) (fun j ↦ Fin.elim0 j)

private def tramStatusConstTerm {n : ℕ} {ops : RamOps} {Q : Type u} (s : Status) :
    GroundTerm (tramFullSig n ops Q) tramStatusSort :=
  GroundTerm.app (S := tramFullSig n ops Q)
    (Sum.inl (TRAMStaSym.statusConst s)) (fun j ↦ Fin.elim0 j)

/-- Forward representation theorem for partial generalized `n`-TRAMs (`thm:RAM`, repaired):
every `PartialGenTRAM` compiles to an EMA in `𝒞^{(n)}_{TRAM}` with identical one-step
transitions on all total configurations. -/
theorem partialGenTRAM_to_tramEMA {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (M : PartialGenTRAM n ops Q) :
    ∃ A : TRAMEMA n ops Q,
      A.initState = M.initState ∧
      ∀ cfg : TRAMConfig Q,
        A.toDetEMA.step (tramConfigToState cfg) =
          (M.step cfg).map tramConfigToState := by
  classical
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let LC := Q × (Fin M.numTests → Bool)
  let eLC : LC ≃ Fin (Fintype.card LC) := Fintype.equivFin LC
  let allTerms : List (RamMemTerm n ops) :=
    (List.finRange (Fintype.card LC)).flatMap fun k ↦
      match M.transition (eLC.symm k) with
      | none => []
      | some (_, _, ws) => ws.flatMap (fun p ↦ [p.1, p.2])
  let L := allTerms.length
  let TIdx := Fin (Fintype.card Q) ⊕ Fin M.numTests ⊕ (Fin L × Fin L)
  let eT : TIdx ≃ Fin (Fintype.card TIdx) := Fintype.equivFin TIdx
  let testOfIdx : TIdx → TestPair (tramFullSig n ops Q)
    | .inl k => ⟨tramStateSort, tramStateDynTerm, tramStateConstTerm (eQ.symm k)⟩
    | .inr (.inl i) =>
        ⟨tramNatSort, memTermToNatTerm (M.tests i).1, memTermToNatTerm (M.tests i).2⟩
    | .inr (.inr (i, j)) =>
        ⟨tramNatSort, memTermToNatTerm allTerms[i.val], memTermToNatTerm allTerms[j.val]⟩
  let allTests : Fin (Fintype.card TIdx) → TestPair (tramFullSig n ops Q) :=
    fun idx ↦ testOfIdx (eT.symm idx)
  have htest_eq : ∀ x : TIdx, allTests (eT x) = testOfIdx x := fun x ↦ by
    dsimp only [allTests]; rw [Equiv.symm_apply_apply]
  let decodeState : (Fin (Fintype.card TIdx) → Bool) → Q := fun bv ↦
    match (List.finRange (Fintype.card Q)).find? (fun k ↦ bv (eT (Sum.inl k))) with
    | some k => eQ.symm k
    | none => M.initState
  let decodeTests : (Fin (Fintype.card TIdx) → Bool) → Fin M.numTests → Bool := fun bv i ↦
    bv (eT (Sum.inr (Sum.inl i)))
  let eqTerm : (Fin (Fintype.card TIdx) → Bool) → RamMemTerm n ops → RamMemTerm n ops → Bool :=
    fun bv t₁ t₂ ↦
      match (List.finRange L).find? (fun i ↦ decide (allTerms[i.val] = t₁)),
            (List.finRange L).find? (fun j ↦ decide (allTerms[j.val] = t₂)) with
      | some i, some j => bv (eT (Sum.inr (Sum.inr (i, j))))
      | _, _ => false
  let branchClashFree : (Fin (Fintype.card TIdx) → Bool) →
      List (RamMemTerm n ops × RamMemTerm n ops) → Bool := fun bv ws ↦
    ws.all (fun p₁ ↦ ws.all (fun p₂ ↦ !eqTerm bv p₁.1 p₂.1 || eqTerm bv p₁.2 p₂.2))
  let stuckStatus : Finset (UpdateEntry (tramFullSig n ops Q)
      (tramSvar.{u}.typeOf (Sum.inr (Sum.inr TRAMDynSym.status)))) :=
    {⟨fun j ↦ Fin.elim0 j, tramStatusConstTerm Status.acc⟩,
     ⟨fun j ↦ Fin.elim0 j, tramStatusConstTerm Status.rej⟩}
  let pres : PresentationFamily (tramSsta n ops Q) tramSvar.{u} tramSdynAll.{u}
      Sum.inr (fun _ ↦ rfl) := fun φ ↦
    { numTests := Fintype.card TIdx
      tests := allTests
      updates := fun bv ↦
        match φ with
        | .inl .mem =>
          match M.transition (decodeState bv, decodeTests bv) with
          | none => ∅
          | some (_, _, ws) =>
              if branchClashFree bv ws then
                ((dedupWrites (eqTerm bv) ws).map (fun p ↦
                  ⟨fun _ ↦ memTermToAddrTerm p.1, memTermToNatTerm p.2⟩)).toFinset
              else ∅
        | .inr .state =>
          match M.transition (decodeState bv, decodeTests bv) with
          | none => ∅
          | some (_, q', ws) =>
              if branchClashFree bv ws then
                {⟨fun j ↦ Fin.elim0 j, tramStateConstTerm q'⟩}
              else ∅
        | .inr .status =>
          match M.transition (decodeState bv, decodeTests bv) with
          | none => stuckStatus
          | some (s', _, ws) =>
              if branchClashFree bv ws then
                {⟨fun j ↦ Fin.elim0 j, tramStatusConstTerm s'⟩}
              else stuckStatus }
  let A : TRAMEMA n ops Q := tramEMAOfPres M.initState pres
  refine ⟨A, rfl, fun cfg ↦ ?_⟩
  have hTestsDef : ∀ φ, (pres φ).TestsDefined (tramMsta n ops Q) (tramConfigToState cfg) :=
    fun _ _ ↦ ⟨eval_tramTerm_dom cfg _, eval_tramTerm_dom cfg _⟩
  let bv0 : Fin (Fintype.card TIdx) → Bool :=
    fun idx ↦ decide
      (GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg)) (allTests idx).lhs =
       GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg)) (allTests idx).rhs)
  have htv_eq : ∀ (φ : tramSdynAll.{u}.Sym)
      (ha : (pres φ).TestsDefined (tramMsta n ops Q) (tramConfigToState cfg)),
      (pres φ).testVec (tramMsta n ops Q) (tramConfigToState cfg) ha = bv0 := by
    intro φ ha
    funext idx
    rw [SemialgebraicPresentation.testVec_apply]
    dsimp only [bv0]
    rw [decide_eq_decide]
    have hdomL := (ha idx).1
    have hdomR := (ha idx).2
    constructor
    · intro h
      apply Part.ext'
      · exact iff_of_true hdomL hdomR
      · intro _ _; exact h
    · intro h
      have hge : ∀ {α : Type u} {p q : Part α} (hp : p.Dom) (hq : q.Dom),
          p = q → p.get hp = q.get hq := fun _ _ heq ↦ by subst heq; rfl
      exact hge hdomL hdomR h
  have hact_eq : ∀ (φ : tramSdynAll.{u}.Sym)
      (ha : (pres φ).TestsDefined (tramMsta n ops Q) (tramConfigToState cfg)),
      (pres φ).activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) ha =
        (pres φ).updates bv0 := fun φ ha ↦ by
    rw [SemialgebraicPresentation.activeUpdates_eq_updates]
    exact congrArg (pres φ).updates (htv_eq φ ha)
  have hbv_state : ∀ k : Fin (Fintype.card Q),
      bv0 (eT (Sum.inl k)) = decide (cfg.state = eQ.symm k) := by
    intro k
    dsimp only [bv0]
    rw [htest_eq (Sum.inl k)]
    simp only [testOfIdx, eval_tramStateTerm, decide_eq_decide]
    change Part.some ((tramStateEquiv Q).symm cfg.state) =
        Part.some ((tramStateEquiv Q).symm (eQ.symm k)) ↔ cfg.state = eQ.symm k
    constructor
    · intro h; exact (tramStateEquiv Q).symm.injective (Part.some_injective h)
    · intro h; rw [h]
  have hdecState : decodeState bv0 = cfg.state := by
    dsimp only [decodeState]
    cases hfind : (List.finRange (Fintype.card Q)).find? (fun k ↦ bv0 (eT (Sum.inl k))) with
    | none =>
      have hall := List.find?_eq_none.mp hfind (eQ cfg.state) (List.mem_finRange _)
      rw [hbv_state, Equiv.symm_apply_apply] at hall
      simp at hall
    | some k =>
      have hk := List.find?_some hfind
      rw [hbv_state] at hk
      exact (of_decide_eq_true hk).symm
  have hdecTests : decodeTests bv0 = M.testVec cfg.mem := by
    funext i
    dsimp only [decodeTests, bv0, PartialGenTRAM.testVec]
    rw [htest_eq (Sum.inr (Sum.inl i))]
    simp only [testOfIdx, eval_memTermToNatTerm, decide_eq_decide]
    constructor
    · intro h; exact (tramNatEquiv Q).symm.injective (Part.some_injective h)
    · intro h; rw [h]
  have hmem_allTerms : ∀ {s' q' ws}, M.transition (M.localCfg cfg) = some (s', q', ws) →
      ∀ p ∈ ws, p.1 ∈ allTerms ∧ p.2 ∈ allTerms := by
    intro s' q' ws htr p hp
    have hkin : eLC (M.localCfg cfg) ∈ List.finRange (Fintype.card LC) := List.mem_finRange _
    constructor <;>
    · simp only [allTerms, List.mem_flatMap]
      refine ⟨eLC (M.localCfg cfg), hkin, ?_⟩
      rw [Equiv.symm_apply_apply, htr]
      simp only [List.mem_flatMap]
      exact ⟨p, hp, by simp⟩
  have heqTerm_spec : ∀ {t₁ t₂}, t₁ ∈ allTerms → t₂ ∈ allTerms →
      eqTerm bv0 t₁ t₂ = decide (t₁.eval cfg.mem = t₂.eval cfg.mem) := by
    intro t₁ t₂ h₁ h₂
    dsimp only [eqTerm]
    obtain ⟨i₁, hi₁lt, hi₁⟩ := List.mem_iff_getElem.mp h₁
    obtain ⟨i₂, hi₂lt, hi₂⟩ := List.mem_iff_getElem.mp h₂
    cases hf₁ : (List.finRange L).find? (fun i ↦ decide (allTerms[i.val] = t₁)) with
    | none =>
      have hall := List.find?_eq_none.mp hf₁ ⟨i₁, hi₁lt⟩ (List.mem_finRange _)
      simp [hi₁] at hall
    | some j₁ =>
      cases hf₂ : (List.finRange L).find? (fun j ↦ decide (allTerms[j.val] = t₂)) with
      | none =>
        have hall := List.find?_eq_none.mp hf₂ ⟨i₂, hi₂lt⟩ (List.mem_finRange _)
        simp [hi₂] at hall
      | some j₂ =>
        have hj₁ : allTerms[j₁.val] = t₁ := by
          have hs := List.find?_some hf₁
          simpa using hs
        have hj₂ : allTerms[j₂.val] = t₂ := by
          have hs := List.find?_some hf₂
          simpa using hs
        dsimp only [bv0]
        rw [htest_eq (Sum.inr (Sum.inr (j₁, j₂)))]
        simp only [testOfIdx, hj₁, hj₂, eval_memTermToNatTerm, decide_eq_decide]
        constructor
        · intro h; exact (tramNatEquiv Q).symm.injective (Part.some_injective h)
        · intro h; rw [h]
  have hstuck_not_inj : ∀ ha hb,
      (pres (Sum.inr .status)).activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) ha =
        stuckStatus →
      ¬ (pres (Sum.inr .status)).ArgsInjective (tramMsta n ops Q)
          (tramConfigToState cfg) ha hb := by
    intro ha hb hact hinj
    have hsub := ((pres (Sum.inr .status)).argsInjective_of_arity_zero rfl (tramMsta n ops Q)
      (tramConfigToState cfg) ha hb).mp hinj
    let eAcc : UpdateEntry (tramFullSig n ops Q)
        (tramSvar.{u}.typeOf (Sum.inr (Sum.inr TRAMDynSym.status))) :=
      ⟨fun j ↦ Fin.elim0 j, tramStatusConstTerm Status.acc⟩
    let eRej : UpdateEntry (tramFullSig n ops Q)
        (tramSvar.{u}.typeOf (Sum.inr (Sum.inr TRAMDynSym.status))) :=
      ⟨fun j ↦ Fin.elim0 j, tramStatusConstTerm Status.rej⟩
    have heq : eAcc = eRej := hsub eAcc (by rw [hact]; simp [stuckStatus, eAcc])
      eRej (by rw [hact]; simp [stuckStatus, eRej])
    have hv := congrArg (fun e ↦ tramStatusTermVal e.val) heq
    exact Status.noConfusion (Option.some.inj (hv : some Status.acc = some Status.rej))
  by_cases hgo : cfg.status = Status.go
  · have hgo' : getStatusVal (dataDom := tramDataDom Q) (SstaIn := tramSstaIn)
        (SdynAll := tramSdynAll) (Sum.inr TRAMDynSym.status) rfl (tramConfigToState cfg) =
        Part.some (ULift.up Status.go) := by
      rw [getStatusVal_tramConfigToState, hgo]
    cases htr : M.transition (M.localCfg cfg) with
    | none =>
      have hdomA : ¬ (A.stepFun (tramConfigToState cfg)).Dom := by
        intro hdom
        obtain ⟨ha, hb, hc⟩ := hdom.2 (Sum.inr TRAMDynSym.status)
        have hact : (pres (Sum.inr .status)).activeUpdates (tramMsta n ops Q)
            (tramConfigToState cfg) ha = stuckStatus := by
          refine (hact_eq (Sum.inr .status) ha).trans ?_
          dsimp only [pres]
          rw [hdecState, hdecTests,
            show (cfg.state, M.testVec cfg.mem) = M.localCfg cfg from rfl, htr]
        exact hstuck_not_inj ha hb hact hc
      have hMnone : M.step cfg = Part.none := by simp [PartialGenTRAM.step, hgo, htr]
      rw [hMnone, Part.map_none]
      exact Part.eq_none_iff'.mpr hdomA
    | some triple =>
      rcases triple with ⟨s', q', ws⟩
      have hcf_iff : branchClashFree bv0 ws = true ↔ IsClashFreeWrites cfg.mem ws := by
        simp only [branchClashFree, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
        constructor
        · intro h p₁ hp₁ p₂ hp₂ haeq
          have h12 := h p₁ hp₁ p₂ hp₂
          rw [heqTerm_spec (hmem_allTerms htr p₁ hp₁).1 (hmem_allTerms htr p₂ hp₂).1,
              heqTerm_spec (hmem_allTerms htr p₁ hp₁).2 (hmem_allTerms htr p₂ hp₂).2] at h12
          rcases h12 with hne | hveq
          · exact absurd (decide_eq_true haeq) (by simp [hne])
          · exact of_decide_eq_true hveq
        · intro hcf p₁ hp₁ p₂ hp₂
          rw [heqTerm_spec (hmem_allTerms htr p₁ hp₁).1 (hmem_allTerms htr p₂ hp₂).1,
              heqTerm_spec (hmem_allTerms htr p₁ hp₁).2 (hmem_allTerms htr p₂ hp₂).2]
          by_cases haeq : p₁.1.eval cfg.mem = p₂.1.eval cfg.mem
          · exact Or.inr (decide_eq_true (hcf p₁ hp₁ p₂ hp₂ haeq))
          · exact Or.inl (decide_eq_false haeq)
      by_cases hcf : IsClashFreeWrites cfg.mem ws
      · have hcfBool : branchClashFree bv0 ws = true := hcf_iff.mpr hcf
        let nextCfg : TRAMConfig Q := ⟨s', q', applyMemWrites cfg.mem ws⟩
        have hMstep : M.step cfg = Part.some nextCfg := by
          simp only [PartialGenTRAM.step, hgo, ↓reduceIte, htr]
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
              let P := pres (Sum.inl .mem)
              have ha := hTestsDef (Sum.inl .mem)
              have hact : P.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) ha =
                  ((dedupWrites (eqTerm bv0) ws).map (fun p ↦
                    ⟨fun _ ↦ memTermToAddrTerm p.1, memTermToNatTerm p.2⟩)).toFinset := by
                refine (hact_eq (Sum.inl .mem) ha).trans ?_
                dsimp only [pres]
                rw [hdecState, hdecTests,
                  show (cfg.state, M.testVec cfg.mem) = M.localCfg cfg from rfl, htr]
                simp [hcfBool]
              have hb : P.ArgsDefined (tramMsta n ops Q) (tramConfigToState cfg) ha :=
                fun e _ j ↦ eval_tramTerm_dom cfg (e.args j)
              have heqAddr : ∀ p₁ ∈ ws, ∀ p₂ ∈ ws,
                  eqTerm bv0 p₁.1 p₂.1 = decide (p₁.1.eval cfg.mem = p₂.1.eval cfg.mem) :=
                fun p₁ hp₁ p₂ hp₂ ↦
                  heqTerm_spec (hmem_allTerms htr p₁ hp₁).1 (hmem_allTerms htr p₂ hp₂).1
              have hpw := dedupWrites_pairwise cfg.mem (eqTerm bv0) ws heqAddr
              have hc : P.ArgsInjective (tramMsta n ops Q) (tramConfigToState cfg) ha hb := by
                intro e₁ he₁ e₂ he₂ hne
                rw [hact, List.mem_toFinset, List.mem_map] at he₁ he₂
                obtain ⟨p₁, hp₁, rfl⟩ := he₁
                obtain ⟨p₂, hp₂, rfl⟩ := he₂
                have hpne : p₁ ≠ p₂ := fun h ↦ hne (by rw [h])
                have hane : p₁.1.eval cfg.mem ≠ p₂.1.eval cfg.mem := by
                  let : Std.Symm (fun a b : RamMemTerm n ops × RamMemTerm n ops ↦
                      a.1.eval cfg.mem ≠ b.1.eval cfg.mem) := ⟨fun _ _ h ↦ Ne.symm h⟩
                  exact hpw.forall hp₁ hp₂ hpne
                refine ⟨0, ?_⟩
                rw [part_get_eq _ (eval_memTermToAddrTerm cfg p₁.1),
                    part_get_eq _ (eval_memTermToAddrTerm cfg p₂.1)]
                intro h
                exact hane ((tramAddrEquiv Q).symm.injective h)
              have heq := P.eval_eq_some (tramMsta n ops Q) (tramConfigToState cfg) ha hb hc
              refine ⟨by rw [heq]; trivial, ?_⟩
              rw [part_get_eq _ heq]
              dsimp only
              funext x
              set a := tramAddrEquiv Q (x 0)
              by_cases hex : ∃ p ∈ ws, p.1.eval cfg.mem = a
              · obtain ⟨p, hpws, hpa⟩ := hex
                obtain ⟨q, hqdedup, hqa⟩ := dedupWrites_cover cfg.mem (eqTerm bv0) ws heqAddr p hpws
                let e0 : UpdateEntry (tramFullSig n ops Q)
                    (tramSvar.{u}.typeOf (Sum.inr (Sum.inl TRAMDynInSym.mem))) :=
                  ⟨fun _ ↦ memTermToAddrTerm q.1, memTermToNatTerm q.2⟩
                have he0 : e0 ∈ P.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) ha := by
                  rw [hact, List.mem_toFinset, List.mem_map]
                  exact ⟨q, hqdedup, rfl⟩
                have hxeq : P.evalArgs (tramMsta n ops Q) (tramConfigToState cfg) ha hb e0 he0 =
                    x := by
                  funext j
                  rw [Fin.eq_zero j]
                  rw [SemialgebraicPresentation.evalArgs_apply]
                  dsimp only [e0]
                  rw [part_get_eq _ (eval_memTermToAddrTerm cfg q.1), hqa, hpa]
                  exact (tramAddrEquiv Q).symm_apply_apply (x 0)
                have hxZ : x ∈ P.overrideSet (tramMsta n ops Q) (tramConfigToState cfg) ha hb :=
                  ⟨e0, he0, hxeq⟩
                rw [pfunOverride_apply_of_mem _ _ hxZ, ← hxeq,
                  P.overrideGraph_evalArgs _ _ ha hb hc e0 he0]
                simp only [e0, eval_memTermToNatTerm]
                change Part.some ((tramNatEquiv Q).symm (q.2.eval cfg.mem)) =
                  Part.some ((tramNatEquiv Q).symm (applyMemWrites cfg.mem ws (tramAddrEquiv Q
                    (P.evalArgs (tramMsta n ops Q) (tramConfigToState cfg) ha hb e0 he0 0))))
                have hqws : q ∈ ws := dedupWrites_subset (eqTerm bv0) ws q hqdedup
                have hxa : tramAddrEquiv Q (P.evalArgs (tramMsta n ops Q) (tramConfigToState cfg)
                    ha hb e0 he0 0) = q.1.eval cfg.mem := by
                  rw [hxeq]; exact (hqa.trans hpa).symm
                rw [hxa, applyMemWrites_of_mem cfg.mem ws hcf hqws]
              · push Not at hex
                have hxZ : x ∉ P.overrideSet (tramMsta n ops Q) (tramConfigToState cfg) ha hb := by
                  rintro ⟨e, he, hxe⟩
                  rw [hact, List.mem_toFinset, List.mem_map] at he
                  obtain ⟨q, hqdedup, rfl⟩ := he
                  have h0 := congrFun hxe 0
                  rw [SemialgebraicPresentation.evalArgs_apply] at h0
                  rw [part_get_eq _ (eval_memTermToAddrTerm cfg q.1)] at h0
                  have hqa : q.1.eval cfg.mem = a := by
                    have := congrArg (tramAddrEquiv Q) h0
                    simpa [a] using this
                  exact hex q (dedupWrites_subset (eqTerm bv0) ws q hqdedup) hqa
                rw [pfunOverride_apply_of_notMem _ _ hxZ]
                change Part.some ((tramNatEquiv Q).symm (cfg.mem a)) =
                  Part.some ((tramNatEquiv Q).symm (applyMemWrites cfg.mem ws a))
                rw [applyMemWrites_of_not_mem cfg.mem ws a hex]
          | inr ds =>
            cases ds with
            | state =>
              let P := pres (Sum.inr .state)
              have ha := hTestsDef (Sum.inr .state)
              let e0 : UpdateEntry (tramFullSig n ops Q)
                  (tramSvar.{u}.typeOf (Sum.inr (Sum.inr TRAMDynSym.state))) :=
                ⟨fun j ↦ Fin.elim0 j, tramStateConstTerm q'⟩
              have hsing : P.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) ha =
                  {e0} := by
                refine (hact_eq (Sum.inr .state) ha).trans ?_
                dsimp only [pres]
                rw [hdecState, hdecTests,
                  show (cfg.state, M.testVec cfg.mem) = M.localCfg cfg from rfl, htr]
                simp [hcfBool, e0]
              have heq := P.eval_eq_const_of_activeUpdates_singleton rfl (tramMsta n ops Q)
                (tramConfigToState cfg) ha e0 hsing
              refine ⟨by rw [heq]; trivial, ?_⟩
              rw [part_get_eq _ heq]
              dsimp only
              funext x
              rw [eval_tramStateTerm]
              rfl
            | status =>
              let P := pres (Sum.inr .status)
              have ha := hTestsDef (Sum.inr .status)
              let e0 : UpdateEntry (tramFullSig n ops Q)
                  (tramSvar.{u}.typeOf (Sum.inr (Sum.inr TRAMDynSym.status))) :=
                ⟨fun j ↦ Fin.elim0 j, tramStatusConstTerm s'⟩
              have hsing : P.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) ha =
                  {e0} := by
                refine (hact_eq (Sum.inr .status) ha).trans ?_
                dsimp only [pres]
                rw [hdecState, hdecTests,
                  show (cfg.state, M.testVec cfg.mem) = M.localCfg cfg from rfl, htr]
                simp [hcfBool, e0]
              have heq := P.eval_eq_const_of_activeUpdates_singleton rfl (tramMsta n ops Q)
                (tramConfigToState cfg) ha e0 hsing
              refine ⟨by rw [heq]; trivial, ?_⟩
              rw [part_get_eq _ heq]
              dsimp only
              funext x
              rw [eval_tramStatusTerm]
              rfl
        have hstepA : A.stepFun (tramConfigToState cfg) =
            Part.some (tramConfigToDyn nextCfg) := by
          rw [show A = tramEMAOfPres M.initState pres from rfl,
            tramEMAOfPres_stepFun_of_go M.initState pres cfg hgo, hevFam]
        exact A.toDetEMA_step_eq cfg nextCfg hstepA
      · have hcfFalse : branchClashFree bv0 ws = false := by
          cases hb : branchClashFree bv0 ws with
          | false => rfl
          | true => exact absurd (hcf_iff.mp hb) hcf
        have hdomA : ¬ (A.stepFun (tramConfigToState cfg)).Dom := by
          intro hdom
          obtain ⟨ha, hb, hc⟩ := hdom.2 (Sum.inr TRAMDynSym.status)
          have hact : (pres (Sum.inr .status)).activeUpdates (tramMsta n ops Q)
              (tramConfigToState cfg) ha = stuckStatus := by
            refine (hact_eq (Sum.inr .status) ha).trans ?_
            dsimp only [pres]
            rw [hdecState, hdecTests,
              show (cfg.state, M.testVec cfg.mem) = M.localCfg cfg from rfl, htr]
            simp [hcfFalse]
          exact hstuck_not_inj ha hb hact hc
        have hMnone : M.step cfg = Part.none := by
          simp only [PartialGenTRAM.step, hgo, ↓reduceIte, htr]
          exact Part.eq_none_iff'.mpr hcf
        rw [hMnone, Part.map_none]
        exact Part.eq_none_iff'.mpr hdomA
  · have hMnone : M.step cfg = Part.none := by simp [PartialGenTRAM.step, hgo]
    rw [hMnone, Part.map_none]
    apply Part.eq_none_iff'.mpr
    intro hdom
    have hst := A.stepFun_dom_status (tramConfigToState cfg) hdom
    rw [getStatusVal_tramConfigToState] at hst
    exact hgo (congrArg ULift.down (Part.some_injective hst))

/-- Forward representation theorem for total `GenTRAM`s (`thm:RAM`, repaired). -/
theorem genTRAM_to_tramEMA {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (M : GenTRAM n ops Q) :
    ∃ A : TRAMEMA n ops Q,
      A.initState = M.initState ∧
      (∀ cfg : TRAMConfig Q, cfg.status = Status.go →
        (A.stepFun (tramConfigToState cfg)).Dom) ∧
      ∀ cfg : TRAMConfig Q,
        A.toDetEMA.step (tramConfigToState cfg) =
          (M.step cfg).map tramConfigToState := by
  obtain ⟨A, hinit, hstep⟩ := partialGenTRAM_to_tramEMA M.toPartial
  refine ⟨A, hinit, fun cfg hgo ↦ ?_, fun cfg ↦ ?_⟩
  · have h := hstep cfg
    rw [M.toPartial_step] at h
    have hdomM : (M.step cfg).Dom := by simp [GenTRAM.step, hgo]
    have hdomA : (A.toDetEMA.step (tramConfigToState cfg)).Dom := by
      rw [h]; exact hdomM
    exact hdomA
  · rw [hstep cfg, M.toPartial_step]

/-! ### Run-level equivalence with `DetEMA.IsRun` -/

/-- Run-level correspondence whenever a `PartialGenTRAM` and a `TRAMEMA` agree on one-step
transitions of total configurations and share `initState`. -/
theorem tram_isRun_iff_of_step_eq {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (M : PartialGenTRAM n ops Q) (A : TRAMEMA n ops Q)
    (hinit : A.initState = M.initState)
    (hstep : ∀ cfg, A.toDetEMA.step (tramConfigToState cfg) =
      (M.step cfg).map tramConfigToState)
    (I : Set ℕ) (cfg : ∀ t : ℕ, t ∈ I → TRAMConfig Q) :
    M.IsRun I cfg ↔
      A.toDetEMA.IsRun I (fun t ht ↦ tramConfigToState (cfg t ht)) := by
  have hstep_dom : ∀ c, (M.step c).Dom ↔
      (A.toDetEMA.stateStatus (tramConfigToState c) = Part.some (ULift.up Status.go) ∧
        (A.toDetEMA.stepFun (tramConfigToState c)).Dom) := by
    intro c
    have hd : (A.toDetEMA.step (tramConfigToState c)).Dom ↔ (M.step c).Dom := by
      rw [hstep c]; rfl
    rw [← hd]
    constructor
    · intro h
      have hdom : (A.stepFun (tramConfigToState c)).Dom := h
      exact ⟨A.stepFun_dom_status _ hdom, hdom⟩
    · intro h; exact h.2
  constructor
  · intro hM
    refine ⟨hM.zero_mem, hM.down_closed, ?_, ?_, ?_, ?_⟩
    · intro θ
      cases θ with
      | state =>
        funext _; change Part.some _ = Part.some _; rw [hM.init_state, hinit]
      | status =>
        funext _; change Part.some _ = Part.some _; rw [hM.init_status]
    · intro _ _ θ; exact PEmpty.elim θ
    · intro t ht
      rw [hM.step_mem_iff t ht, hstep_dom]
    · intro t ht1
      have hst := hstep (cfg t (hM.down_closed t ht1))
      have hmemM : cfg (t + 1) ht1 ∈ M.step (cfg t (hM.down_closed t ht1)) := by
        rw [hM.step_eq t ht1]
        exact Part.get_mem _
      have hmemA : tramConfigToState (cfg (t + 1) ht1) ∈
          A.toDetEMA.step (tramConfigToState (cfg t (hM.down_closed t ht1))) := by
        rw [hst]
        exact Part.mem_map tramConfigToState hmemM
      rcases hmemA with ⟨_, heq⟩
      funext θ
      exact (congrFun heq (Sum.inr θ)).symm
  · intro hA
    refine ⟨hA.zero_mem, hA.down_closed, ?_, ?_, ?_, ?_⟩
    · have hs : Part.some ((tramStatusEquiv Q).symm (cfg 0 hA.zero_mem).status) =
          Part.some ((tramStatusEquiv Q).symm Status.go) :=
        congrFun (hA.init_dyn .status) nilArg
      exact (tramStatusEquiv Q).symm.injective (Part.some_injective hs)
    · have hq : Part.some ((tramStateEquiv Q).symm (cfg 0 hA.zero_mem).state) =
          Part.some ((tramStateEquiv Q).symm A.initState) :=
        congrFun (hA.init_dyn .state) nilArg
      exact ((tramStateEquiv Q).symm.injective (Part.some_injective hq)).trans hinit
    · intro t ht
      rw [hA.step_mem_iff t ht, ← hstep_dom]
    · intro t ht1
      have hdomM : (M.step (cfg t (hA.down_closed t ht1))).Dom :=
        (hstep_dom _).mpr ((hA.step_mem_iff t (hA.down_closed t ht1)).mp ht1)
      have hst := hstep (cfg t (hA.down_closed t ht1))
      have hmemA : tramConfigToState (cfg (t + 1) ht1) ∈
          A.toDetEMA.step (tramConfigToState (cfg t (hA.down_closed t ht1))) := by
        refine ⟨((hA.step_mem_iff t (hA.down_closed t ht1)).mp ht1).2, ?_⟩
        funext φ
        cases φ with
        | inl ψ => exact PEmpty.elim ψ
        | inr ψ => exact (congrFun (hA.step_eq t ht1) ψ).symm
      rw [hst] at hmemA
      have hmem2 : tramConfigToState ((M.step (cfg t (hA.down_closed t ht1))).get hdomM) ∈
          (M.step (cfg t (hA.down_closed t ht1))).map tramConfigToState :=
        Part.mem_map tramConfigToState (Part.get_mem hdomM)
      exact tramConfigToState_injective (Part.mem_unique hmemA hmem2)

/-! ### Forward embedding of clash-free `LiteralTRAM`s when `0` is available in `ops` -/

/-- `RamMemTerm` representing the iterated address `iterAddr c i j`. -/
@[expose] def iterAddrMemTerm {n : ℕ} {ops : RamOps} (i : Fin n) : ℕ → RamMemTerm n ops
  | 0 => .regConst i
  | j + 1 => .deref (iterAddrMemTerm i j)

theorem eval_iterAddrMemTerm {n : ℕ} {ops : RamOps} (c : ℕ → ℕ) (i : Fin n) :
    ∀ j : ℕ, (iterAddrMemTerm (ops := ops) i j).eval c = iterAddr c i j
  | 0 => rfl
  | j + 1 => by
      simp only [iterAddrMemTerm, RamMemTerm.eval_deref, iterAddr_succ]
      rw [eval_iterAddrMemTerm c i j]

/-- Translate a `LiteralTerm` into a `RamMemTerm`. -/
@[expose] def literalTermToMemTerm {n k : ℕ} {ops : RamOps} :
    LiteralTerm n k ops → RamMemTerm n ops
  | .addrVal i j => .deref (iterAddrMemTerm i j.val)
  | .op idx args => .op idx (fun m ↦ literalTermToMemTerm (args m))

theorem eval_literalTermToMemTerm {n k : ℕ} {ops : RamOps} (c : ℕ → ℕ) :
    ∀ t : LiteralTerm n k ops, (literalTermToMemTerm t).eval c = t.eval c
  | .addrVal i j => by
      simp only [literalTermToMemTerm, RamMemTerm.eval_deref, LiteralTerm.eval_addrVal, iterVal_eq]
      rw [eval_iterAddrMemTerm]
  | .op idx args => by
      simp only [literalTermToMemTerm, RamMemTerm.eval_op, LiteralTerm.eval_op]
      congr 1; funext m; exact eval_literalTermToMemTerm c (args m)

/-- Every clash-free `LiteralTRAM` embeds into `GenTRAM` (and hence into `𝒞^{(n)}_{TRAM}`)
whenever a 0-ary constant `0` is included among `ops`. -/
theorem literalTRAM_to_genTRAM_of_zero {n k : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (M : LiteralTRAM n k ops Q)
    (hcf : ∀ cfg : TRAMConfig Q, M.IsClashFreeAt cfg)
    (zeroIdx : Fin ops.numOps) (hz : ops.arity zeroIdx = 0)
    (hzero : ∀ x, ops.eval zeroIdx x = 0) :
    ∃ (G : GenTRAM n ops Q) (A : TRAMEMA n ops Q),
      G.initState = M.initState ∧
      A.initState = M.initState ∧
      (∀ cfg : TRAMConfig Q, G.step cfg = M.step cfg) ∧
      (∀ cfg : TRAMConfig Q,
        A.toDetEMA.step (tramConfigToState cfg) = (M.step cfg).map tramConfigToState) := by
  let zeroTerm : RamMemTerm n ops := .op zeroIdx (fun j ↦ Fin.elim0 (hz ▸ j))
  have hzeroEval : ∀ c, zeroTerm.eval c = 0 := fun c ↦ hzero _
  let eIdx : LiteralTestIdx n k ≃ Fin (Fintype.card (LiteralTestIdx n k)) :=
    Fintype.equivFin (LiteralTestIdx n k)
  let testOf : LiteralTestIdx n k → RamMemTerm n ops × RamMemTerm n ops
    | .inl (i, j) => (.deref (iterAddrMemTerm i j.val), zeroTerm)
    | .inr ((i₁, j₁), (i₂, j₂)) =>
        (.deref (iterAddrMemTerm i₁ j₁.val), .deref (iterAddrMemTerm i₂ j₂.val))
  let allPairs : List (Fin n × Fin (k + 1)) :=
    (List.finRange n).flatMap fun i ↦ (List.finRange (k + 1)).map fun j ↦ (i, j)
  have hmemPairs : ∀ p : Fin n × Fin (k + 1), p ∈ allPairs := by
    rintro ⟨i, j⟩
    simp [allPairs]
  let decVec : (Fin (Fintype.card (LiteralTestIdx n k)) → Bool) → LiteralTestIdx n k → Bool :=
    fun b idx ↦ b (eIdx idx)
  have hdecVec : ∀ c : ℕ → ℕ,
      decVec (fun i ↦ decide ((testOf (eIdx.symm i)).1.eval c = (testOf (eIdx.symm i)).2.eval c)) =
        literalTestVec n k c := by
    intro c
    funext idx
    simp only [decVec, Equiv.symm_apply_apply]
    cases idx with
    | inl p =>
      rcases p with ⟨i, j⟩
      dsimp only [testOf]
      rw [literalTestVec_inl, decide_eq_decide]
      simp [RamMemTerm.eval_deref, eval_iterAddrMemTerm, iterVal_eq, hzeroEval]
    | inr p =>
      rcases p with ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
      dsimp only [testOf]
      rw [literalTestVec_inr, decide_eq_decide]
      simp [RamMemTerm.eval_deref, eval_iterAddrMemTerm, iterVal_eq]
  let G : GenTRAM n ops Q :=
    { initState := M.initState
      numTests := Fintype.card (LiteralTestIdx n k)
      tests := fun i ↦ testOf (eIdx.symm i)
      acceptLocal := { lc | (lc.1, decVec lc.2) ∈ M.acceptLocal }
      rejectLocal := { lc | (lc.1, decVec lc.2) ∈ M.rejectLocal }
      disjoint_final := by
        rw [Set.disjoint_left]
        intro lc h1 h2
        exact Set.disjoint_left.mp M.disjoint_final h1 h2
      delta := fun lc ↦ M.delta (lc.1, decVec lc.2)
      writes := fun lc ↦
        allPairs.map fun p ↦
          (iterAddrMemTerm p.1 p.2.val, literalTermToMemTerm (M.write p.1 p.2 (lc.1, decVec lc.2)))
      clash_free := fun q c ↦ by
        intro p₁ hp₁ p₂ hp₂ haeq
        rw [List.mem_map] at hp₁ hp₂
        obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := hp₁
        obtain ⟨⟨i₂, j₂⟩, _, rfl⟩ := hp₂
        simp only [eval_iterAddrMemTerm, eval_literalTermToMemTerm, hdecVec] at haeq ⊢
        exact hcf ⟨Status.go, q, c⟩ i₁ i₂ j₁ j₂ haeq }
  have hGstep : ∀ cfg : TRAMConfig Q, G.step cfg = M.step cfg := by
    intro cfg
    by_cases hgo : cfg.status = Status.go
    · rw [GenTRAM.step_of_go G hgo, LiteralTRAM.step_of_go_clashFree M hgo (hcf cfg)]
      dsimp only
      congr 1
      ext a
      · have hacc : (cfg.state, fun i ↦ decide ((G.tests i).1.eval cfg.mem =
            (G.tests i).2.eval cfg.mem)) ∈ G.acceptLocal ↔
            literalLocalCfg n k cfg ∈ M.acceptLocal := by
          change (cfg.state, decVec _) ∈ M.acceptLocal ↔ (cfg.state, literalTestVec n k cfg.mem) ∈ _
          rw [hdecVec]
        have hrej : (cfg.state, fun i ↦ decide ((G.tests i).1.eval cfg.mem =
            (G.tests i).2.eval cfg.mem)) ∈ G.rejectLocal ↔
            literalLocalCfg n k cfg ∈ M.rejectLocal := by
          change (cfg.state, decVec _) ∈ M.rejectLocal ↔ (cfg.state, literalTestVec n k cfg.mem) ∈ _
          rw [hdecVec]
        by_cases ha : literalLocalCfg n k cfg ∈ M.acceptLocal
        · rw [G.nextStatus_of_acc (hacc.mpr ha), M.nextStatus_of_acc ha]
        · by_cases hr : literalLocalCfg n k cfg ∈ M.rejectLocal
          · rw [G.nextStatus_of_rej (mt hacc.mp ha) (hrej.mpr hr), M.nextStatus_of_rej ha hr]
          · rw [G.nextStatus_of_go (mt hacc.mp ha) (mt hrej.mp hr), M.nextStatus_of_go ha hr]
      · change M.delta (cfg.state, decVec _) = M.delta (cfg.state, literalTestVec n k cfg.mem)
        rw [hdecVec]
      · change applyMemWrites cfg.mem _ a = M.nextMem cfg a
        by_cases hex : ∃ p : Fin n × Fin (k + 1), iterAddr cfg.mem p.1 p.2.val = a
        · obtain ⟨⟨i, j⟩, rfl⟩ := hex
          rw [M.nextMem_of_addressed cfg (hcf cfg) i j]
          have hmem : (iterAddrMemTerm (ops := ops) i j.val,
              literalTermToMemTerm (M.write i j (literalLocalCfg n k cfg))) ∈
              G.writes (cfg.state,
                fun idx ↦ decide
                  ((G.tests idx).1.eval cfg.mem = (G.tests idx).2.eval cfg.mem)) := by
            simp only [G, List.mem_map, hdecVec]
            exact ⟨(i, j), hmemPairs (i, j), rfl⟩
          have hcfG := G.clash_free cfg.state cfg.mem
          have happ := applyMemWrites_of_mem cfg.mem _ hcfG hmem
          simpa [eval_iterAddrMemTerm, eval_literalTermToMemTerm] using happ
        · push Not at hex
          rw [M.nextMem_of_not_addressed cfg a (fun i j ↦ hex (i, j))]
          apply applyMemWrites_of_not_mem
          intro p hp
          simp only [G, List.mem_map] at hp
          obtain ⟨⟨i, j⟩, _, rfl⟩ := hp
          simpa [eval_iterAddrMemTerm] using hex (i, j)
    · rw [GenTRAM.step_of_ne_go G hgo, LiteralTRAM.step_of_ne_go M hgo]
  obtain ⟨A, hinitA, _, hstepA⟩ := genTRAM_to_tramEMA G
  refine ⟨G, A, rfl, hinitA, hGstep, fun cfg ↦ ?_⟩
  rw [hstepA cfg, hGstep cfg]

end Papers.arxiv_1001_2160
