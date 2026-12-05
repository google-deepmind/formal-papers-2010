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

public import Papers.arxiv_1001_2160.EMA
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-!
# EMA Representation Theorem and Counterexamples for Transition RAMs (TRAMs)

This module formalizes Section 4 (`Definition ($n$-transition RAMs)`, `def:C_RAM`, `thm:RAM`)
of Serge Grigorieff and Pierre Valarcher, *"Evolving MultiAlgebras unify all usual sequential
computation models"* (`arXiv:1001.2160`).

## Formalization findings

Inspecting the literal definitions in `main.tex:1033-1137` reveals three genuine discrepancies
between the literal `$n$-TRAM` definition (`main.tex:1033-1079`) and the EMA class
`𝒞^{(n)}_{TRAM}` (`def:C_RAM`, `main.tex:1082-1137`):

1. **Converse fails (computed addresses)**: because `cast : ℕ → ℕ^addr` applies to any term of
   sort `ℕ`, an EMA in `𝒞^{(n)}_{TRAM}` with `f_1(x) = x + 1` can write to computed addresses
   such as `cast(f_1(1))` (register `2`), whereas a literal `1`-TRAM only modifies registers in
   `{1, c(1), ..., c^k(1)}`. On `c ≡ 0`, this set is `{0, 1}`, so no literal `1`-TRAM can
   modify register `2` (`tram_converse_counterexample_computed_write`).
2. **Converse fails (equality tests with constants / operations)**: even with zero operations
   (`p = 0`) and zero memory writes, an EMA in `𝒞^{(1)}_{TRAM}` can test `c(cast(1)) = 1`
   (distinguishing `c ≡ 1` from `c ≡ 2`), whereas a literal `1`-TRAM tests only equalities among
   addressed registers and equality to `0`, which agree on `c ≡ 1` and `c ≡ 2`
   (`tram_converse_counterexample_constant_test`).
3. **Forward fails (missing `0` constant)**: with `p = 0` operations, `def:C_RAM` includes only
   constants `1, ..., n` (not `0`), so swapping `0 ↔ 2` is an automorphism of `(ℕ, 1)` fixing
   all static symbols; no EMA in `𝒞^{(1)}_{TRAM}` can test `c(1) = 0`
   (`tram_forward_counterexample_zero_test`).

We also formalize the **sharp repair**: generalized term-addressing `n`-TRAMs (`GenTRAM`), which
match the paper's informal specification (`main.tex:1022-1030`) and satisfy a full bidirectional
representation theorem with `𝒞^{(n)}_{TRAM}` (`genTRAM_to_tramEMA`, `tramEMA_to_genTRAM`),
plus a forward embedding of clash-free literal `n`-TRAMs whenever `0` is available in `ops`.

## Main definitions

* `Papers.arxiv_1001_2160.RamOps`: finite family of total operations `f_1, ..., f_p` on `ℕ`.
* `Papers.arxiv_1001_2160.TRAMConfig`: configuration `(status, state, mem : ℕ → ℕ)`.
* `Papers.arxiv_1001_2160.TRAMEMA`: the EMA class `𝒞^{(n)}_{TRAM}` (`def:C_RAM`).
* `Papers.arxiv_1001_2160.LiteralTRAM`: literal `n`-TRAM (`main.tex:1033-1079`).
* `Papers.arxiv_1001_2160.RamMemTerm`, `GenTRAM`: repaired term-addressing `n`-TRAM.

## Main results

* `tram_converse_counterexample_computed_write`, `tram_converse_counterexample_constant_test`,
  `tram_forward_counterexample_zero_test`: public `0`-sorry counterexamples to literal `thm:RAM`.
* `genTRAM_to_tramEMA`, `tramEMA_to_genTRAM`: exact bidirectional representation theorem
  between `GenTRAM` and `𝒞^{(n)}_{TRAM}` (one-step transitions and runs).
* `literalTRAM_to_genTRAM_of_zero`: forward embedding of clash-free literal `n`-TRAMs when
  `0` is supplied as a 0-ary operation.
-/

public section

namespace Papers.arxiv_1001_2160

universe u

/-! ### RAM operations and configurations -/

/-- A finite family of operations `f_1, ..., f_p` on `ℕ` (`def:C_RAM`, `main.tex:1034,1083`). -/
structure RamOps : Type where
  /-- Number of operations `p`. -/
  numOps : ℕ
  /-- Arity `k_i` of operation `f_i`. -/
  arity : Fin numOps → ℕ
  /-- Semantics of `f_i : ℕ^{k_i} → ℕ`. -/
  eval : ∀ i : Fin numOps, (Fin (arity i) → ℕ) → ℕ

/-- The empty family of RAM operations (`p = 0`). -/
@[expose] def RamOps.empty : RamOps where
  numOps := 0
  arity := Fin.elim0
  eval := fun i ↦ Fin.elim0 i

/-- The single unary successor operation `f_1(x) = x + 1` on `ℕ`. -/
@[expose] def RamOps.succ : RamOps where
  numOps := 1
  arity := fun _ ↦ 1
  eval := fun _ x ↦ x 0 + 1

@[simp] theorem RamOps.succ_eval (i : Fin RamOps.succ.numOps) (x : Fin (RamOps.succ.arity i) → ℕ) :
    RamOps.succ.eval i x = x ⟨0, Nat.zero_lt_one⟩ + 1 := rfl

/-- Configuration `(status, state, mem)` of an `n`-TRAM or `𝒞^{(n)}_{TRAM}` EMA. -/
@[ext]
structure TRAMConfig (Q : Type u) : Type u where
  /-- Current status `go`, `acc`, or `rej`. -/
  status : Status
  /-- Current control state `q ∈ Q`. -/
  state : Q
  /-- Current register contents `c : ℕ → ℕ`. -/
  mem : ℕ → ℕ

/-! ### The EMA class `𝒞^{(n)}_{TRAM}` (`def:C_RAM`) -/

/-- Sort index `0`: `ℕ` (register contents). -/
abbrev tramNatSort : Fin 4 := 0

/-- Sort index `1`: `ℕ^addr` (register addresses). -/
abbrev tramAddrSort : Fin 4 := 1

/-- Sort index `2`: `Q` (control states). -/
abbrev tramStateSort : Fin 4 := 2

/-- Sort index `3`: `𝔖` (status). -/
abbrev tramStatusSort : Fin 4 := Fin.last 3

/-- Data multidomain `(ℕ, ℕ^addr, Q)` of `𝒞^{(n)}_{TRAM}` (`def:C_RAM` (1)). -/
@[expose] def tramDataDom (Q : Type u) (i : Fin 3) : Type u :=
  match i with
  | ⟨0, _⟩ => ULift.{u} ℕ
  | ⟨1, _⟩ => ULift.{u} ℕ
  | ⟨2, _⟩ => Q

/-- Full 4-sort multidomain `(ℕ, ℕ^addr, Q, 𝔖)` of `𝒞^{(n)}_{TRAM}`. -/
abbrev tramDom (Q : Type u) : Fin 4 → Type u :=
  Fin.snoc (α := fun _ ↦ Type u) (tramDataDom Q) (ULift.{u} Status)

theorem tramDom_nat (Q : Type u) : tramDom Q tramNatSort = ULift.{u} ℕ := by
  change Fin.snoc (α := fun _ ↦ Type u) (tramDataDom Q) (ULift.{u} Status) (Fin.castSucc 0) = _
  rw [Fin.snoc_castSucc]; rfl

theorem tramDom_addr (Q : Type u) : tramDom Q tramAddrSort = ULift.{u} ℕ := by
  change Fin.snoc (α := fun _ ↦ Type u) (tramDataDom Q) (ULift.{u} Status) (Fin.castSucc 1) = _
  rw [Fin.snoc_castSucc]; rfl

theorem tramDom_state (Q : Type u) : tramDom Q tramStateSort = Q := by
  change Fin.snoc (α := fun _ ↦ Type u) (tramDataDom Q) (ULift.{u} Status) (Fin.castSucc 2) = _
  rw [Fin.snoc_castSucc]; rfl

theorem tramDom_status (Q : Type u) : tramDom Q tramStatusSort = ULift.{u} Status := by
  rw [tramDom, tramStatusSort, Fin.snoc_last]

/-- Equivalence identifying sort `ℕ` of `tramDom` with `ℕ`. -/
@[expose] def tramNatEquiv (Q : Type u) : tramDom Q tramNatSort ≃ ℕ :=
  (Equiv.cast (tramDom_nat Q)).trans Equiv.ulift

/-- Equivalence identifying sort `ℕ^addr` of `tramDom` with `ℕ`. -/
@[expose] def tramAddrEquiv (Q : Type u) : tramDom Q tramAddrSort ≃ ℕ :=
  (Equiv.cast (tramDom_addr Q)).trans Equiv.ulift

/-- Equivalence identifying sort `Q` of `tramDom` with `Q`. -/
@[expose] def tramStateEquiv (Q : Type u) : tramDom Q tramStateSort ≃ Q :=
  Equiv.cast (tramDom_state Q)

/-- Equivalence identifying sort `𝔖` of `tramDom` with `Status`. -/
@[expose] def tramStatusEquiv (Q : Type u) : tramDom Q tramStatusSort ≃ Status :=
  (Equiv.cast (tramDom_status Q)).trans Equiv.ulift

/-- Static framework symbols `S_sta` of `𝒞^{(n)}_{TRAM}` (`def:C_RAM` (2)). -/
inductive TRAMStaSym (n : ℕ) (ops : RamOps) (Q : Type u) : Type u
  | regConst (i : Fin n)
  | stateConst (q : Q)
  | statusConst (s : Status)
  | castSym
  | opSym (idx : Fin ops.numOps)
  deriving DecidableEq

/-- `Fintype` instance for `TRAMStaSym`. -/
instance instFintypeTRAMStaSym {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q] :
    Fintype (TRAMStaSym n ops Q) :=
  Fintype.ofEquiv (Fin n ⊕ Q ⊕ Status ⊕ Unit ⊕ Fin ops.numOps)
    { toFun
        | .inl i => .regConst i
        | .inr (.inl q) => .stateConst q
        | .inr (.inr (.inl s)) => .statusConst s
        | .inr (.inr (.inr (.inl ()))) => .castSym
        | .inr (.inr (.inr (.inr idx))) => .opSym idx
      invFun
        | .regConst i => .inl i
        | .stateConst q => .inr (.inl q)
        | .statusConst s => .inr (.inr (.inl s))
        | .castSym => .inr (.inr (.inr (.inl ())))
        | .opSym idx => .inr (.inr (.inr (.inr idx)))
      left_inv := by rintro (i | q | s | ⟨⟩ | idx) <;> rfl
      right_inv := by rintro (i | q | s | _ | idx) <;> rfl }

/-- Static signature `S_sta` of `𝒞^{(n)}_{TRAM}` (`def:C_RAM` (2)). -/
abbrev tramSsta (n : ℕ) (ops : RamOps) (Q : Type u) : TypedSignature.{u} 4 where
  Sym := TRAMStaSym n ops Q
  typeOf
    | .regConst _ => SortType.const tramNatSort
    | .stateConst _ => SortType.const tramStateSort
    | .statusConst _ => SortType.const tramStatusSort
    | .castSym => SortType.unary tramNatSort tramAddrSort
    | .opSym idx => ⟨ops.arity idx, fun _ ↦ tramNatSort, tramNatSort⟩

/-- Empty static-input signature `S_sta^input` of `𝒞^{(n)}_{TRAM}` (`def:C_RAM` (3)). -/
abbrev tramSstaIn : TypedSignature.{u} 4 where
  Sym := PEmpty
  typeOf := PEmpty.elim

/-- Dynamic non-input symbols `S_dyn` of `𝒞^{(n)}_{TRAM}` (`def:C_RAM` (4)): `q` and `𝔰`. -/
inductive TRAMDynSym : Type u
  | state
  | status
  deriving DecidableEq

/-- `Fintype` instance for `TRAMDynSym`. -/
instance instFintypeTRAMDynSym : Fintype TRAMDynSym.{u} :=
  Fintype.ofEquiv Bool
    { toFun := fun | false => .state | true => .status
      invFun := fun | .state => false | .status => true
      left_inv := by intro b; cases b <;> rfl
      right_inv := by intro x; cases x <;> rfl }

/-- Dynamic non-input signature `S_dyn` of `𝒞^{(n)}_{TRAM}` (`def:C_RAM` (4)). -/
abbrev tramSdyn : TypedSignature.{u} 4 where
  Sym := TRAMDynSym.{u}
  typeOf
    | .state => SortType.const tramStateSort
    | .status => SortType.const tramStatusSort

/-- Dynamic input symbol `S_dyn^input` of `𝒞^{(n)}_{TRAM}` (`def:C_RAM` (5)): `c : ℕ^addr → ℕ`. -/
inductive TRAMDynInSym : Type u
  | mem
  deriving DecidableEq

/-- `Fintype` instance for `TRAMDynInSym`. -/
instance instFintypeTRAMDynInSym : Fintype TRAMDynInSym.{u} :=
  Fintype.ofEquiv Unit
    { toFun := fun () ↦ .mem
      invFun := fun .mem ↦ ()
      left_inv := fun () ↦ rfl
      right_inv := fun .mem ↦ rfl }

/-- Dynamic input signature `S_dyn^input` of `𝒞^{(n)}_{TRAM}` (`def:C_RAM` (5)). -/
abbrev tramSdynIn : TypedSignature.{u} 4 where
  Sym := TRAMDynInSym.{u}
  typeOf
    | .mem => SortType.unary tramAddrSort tramNatSort

/-- Combined dynamic signature `S_dyn^input ∪ S_dyn` of `𝒞^{(n)}_{TRAM}`. -/
abbrev tramSdynAll : TypedSignature.{u} 4 :=
  tramSdynIn.{u}.disjUnion tramSdyn.{u}

/-- Combined non-static signature `S_sta^input ∪ S_dyn^input ∪ S_dyn` of `𝒞^{(n)}_{TRAM}`. -/
abbrev tramSvar : TypedSignature.{u} 4 :=
  tramSstaIn.{u}.disjUnion tramSdynAll.{u}

/-- Full signature `S` of `𝒞^{(n)}_{TRAM}`. -/
abbrev tramFullSig (n : ℕ) (ops : RamOps) (Q : Type u) : TypedSignature.{u} 4 :=
  (tramSsta n ops Q).disjUnion tramSvar.{u}

/-- Static multialgebra `M_sta` of `𝒞^{(n)}_{TRAM}` (`def:C_RAM` (2)):
constants `1, ..., n`, `q_a`, `go`, `acc`, `rej`, identity `cast`, and `f_i`. -/
@[expose] def tramMsta (n : ℕ) (ops : RamOps) (Q : Type u) :
    MultiAlgebra (tramDom Q) (tramSsta n ops Q) where
  interp
    | .regConst i => constDType ((tramNatEquiv Q).symm (i.val + 1))
    | .stateConst q => constDType ((tramStateEquiv Q).symm q)
    | .statusConst s => constDType ((tramStatusEquiv Q).symm s)
    | .castSym => fun x ↦ Part.some ((tramAddrEquiv Q).symm (tramNatEquiv Q (x 0)))
    | .opSym idx => fun x ↦
        Part.some ((tramNatEquiv Q).symm (ops.eval idx (fun j ↦ tramNatEquiv Q (x j))))

/-- Initial dynamic assignment `M_ini` of `𝒞^{(n)}_{TRAM}` (`def:C_RAM` (4)): `q = q_0, 𝔰 = go`. -/
@[expose] def tramMini {Q : Type u} (q₀ : Q) : Assignment (tramDom Q) tramSdyn.{u}
  | .state => constDType ((tramStateEquiv Q).symm q₀)
  | .status => constDType ((tramStatusEquiv Q).symm Status.go)

@[simp] theorem tramMini_state {Q : Type u} (q₀ : Q) (x) :
    tramMini q₀ .state x = Part.some ((tramStateEquiv Q).symm q₀) := rfl

@[simp] theorem tramMini_status {Q : Type u} (q₀ : Q) (x) :
    tramMini q₀ .status x = Part.some ((tramStatusEquiv Q).symm Status.go) := rfl

/-- Encode a `TRAMConfig Q` as a total EMA state in `𝒞^{(n)}_{TRAM}`. -/
@[expose] def tramConfigToState {Q : Type u} (cfg : TRAMConfig Q) :
    Assignment (tramDom Q) tramSvar.{u}
  | .inl φ => PEmpty.elim φ
  | .inr (.inl .mem) => fun x ↦ Part.some ((tramNatEquiv Q).symm (cfg.mem (tramAddrEquiv Q (x 0))))
  | .inr (.inr .state) => constDType ((tramStateEquiv Q).symm cfg.state)
  | .inr (.inr .status) => constDType ((tramStatusEquiv Q).symm cfg.status)

@[simp] theorem tramConfigToState_mem {Q : Type u} (cfg : TRAMConfig Q) (x) :
    tramConfigToState cfg (Sum.inr (Sum.inl .mem)) x =
      Part.some ((tramNatEquiv Q).symm (cfg.mem (tramAddrEquiv Q (x 0)))) := rfl

@[simp] theorem tramConfigToState_state {Q : Type u} (cfg : TRAMConfig Q) (x) :
    tramConfigToState cfg (Sum.inr (Sum.inr .state)) x =
      Part.some ((tramStateEquiv Q).symm cfg.state) := rfl

@[simp] theorem tramConfigToState_status {Q : Type u} (cfg : TRAMConfig Q) (x) :
    tramConfigToState cfg (Sum.inr (Sum.inr .status)) x =
      Part.some ((tramStatusEquiv Q).symm cfg.status) := rfl

/-- Dynamic-only assignment corresponding to `cfg`. -/
@[expose] def tramConfigToDyn {Q : Type u} (cfg : TRAMConfig Q) :
    Assignment (tramDom Q) tramSdynAll.{u} :=
  fun φ ↦ tramConfigToState cfg (Sum.inr φ)

@[simp] theorem tramConfigToDyn_mem {Q : Type u} (cfg : TRAMConfig Q) (x) :
    tramConfigToDyn cfg (Sum.inl .mem) x =
      Part.some ((tramNatEquiv Q).symm (cfg.mem (tramAddrEquiv Q (x 0)))) := rfl

@[simp] theorem tramConfigToDyn_state {Q : Type u} (cfg : TRAMConfig Q) (x) :
    tramConfigToDyn cfg (Sum.inr .state) x =
      Part.some ((tramStateEquiv Q).symm cfg.state) := rfl

@[simp] theorem tramConfigToDyn_status {Q : Type u} (cfg : TRAMConfig Q) (x) :
    tramConfigToDyn cfg (Sum.inr .status) x =
      Part.some ((tramStatusEquiv Q).symm cfg.status) := rfl

theorem tramConfigToState_injective {Q : Type u} :
    Function.Injective (tramConfigToState (Q := Q)) := by
  intro c₁ c₂ h
  ext a
  · have hs := congrFun (congrFun h (Sum.inr (Sum.inr .status))) nilArg
    exact (tramStatusEquiv Q).symm.injective (Part.some_injective hs)
  · have hq := congrFun (congrFun h (Sum.inr (Sum.inr .state))) nilArg
    exact (tramStateEquiv Q).symm.injective (Part.some_injective hq)
  · have hm := congrFun (congrFun h (Sum.inr (Sum.inl .mem)))
      (fun _ ↦ (tramAddrEquiv Q).symm a)
    simp only [tramConfigToState, Equiv.apply_symm_apply] at hm
    exact (tramNatEquiv Q).symm.injective (Part.some_injective hm)

theorem getStatusVal_tramConfigToState {Q : Type u} (cfg : TRAMConfig Q) :
    getStatusVal (dataDom := tramDataDom Q) (SstaIn := tramSstaIn) (SdynAll := tramSdynAll)
      (Sum.inr TRAMDynSym.status) rfl (tramConfigToState cfg) =
      Part.some (ULift.up cfg.status) :=
  eqRec_part_some_equivCast_symm
    (Fin.snoc_last (α := fun _ ↦ Type u) (ULift.{u} Status) (tramDataDom Q))
    (ULift.up cfg.status)

/-- An EMA in the class `𝒞^{(n)}_{TRAM}` (`def:C_RAM`). -/
structure TRAMEMA (n : ℕ) (ops : RamOps) (Q : Type u) [Fintype Q] : Type (u + 1) where
  /-- Initial control state `q_0 ∈ Q`. -/
  initState : Q
  /-- Transition partial functional `Φ` of the EMA. -/
  stepFun : Assignment (tramDom Q) tramSvar.{u} →. Assignment (tramDom Q) tramSdynAll.{u}
  /-- `Φ` is only defined when `𝔰 = go`. -/
  stepFun_dom_status : ∀ F, (stepFun F).Dom →
    getStatusVal (dataDom := tramDataDom Q) (SstaIn := tramSstaIn) (SdynAll := tramSdynAll)
      (Sum.inr TRAMDynSym.status) rfl F = Part.some (ULift.up Status.go)
  /-- `Φ` is `(S, M_sta)`-semialgebraic on states with `𝔰 = go`. -/
  stepFun_semialgebraic :
    IsSemialgebraicOn (tramMsta n ops Q) Sum.inr (fun _ ↦ rfl)
      (fun F ↦ getStatusVal (dataDom := tramDataDom Q) (SstaIn := tramSstaIn)
        (SdynAll := tramSdynAll) (Sum.inr TRAMDynSym.status) rfl F =
        Part.some (ULift.up Status.go))
      stepFun

/-- Realize every `A : TRAMEMA` as a `DetEMA` (`def:C_RAM`). -/
@[expose] def TRAMEMA.toDetEMA {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (A : TRAMEMA n ops Q) : DetEMA.{u, u} where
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
  stepFun := A.stepFun
  stepFun_dom_status := A.stepFun_dom_status
  stepFun_semialgebraic := A.stepFun_semialgebraic

theorem TRAMEMA.toDetEMA_step_eq {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (A : TRAMEMA n ops Q) (cfg nextCfg : TRAMConfig Q)
    (h : A.stepFun (tramConfigToState cfg) = Part.some (tramConfigToDyn nextCfg)) :
    A.toDetEMA.step (tramConfigToState cfg) = Part.some (tramConfigToState nextCfg) :=
  (DetEMA.step_eq_map A.toDetEMA (tramConfigToState cfg)).trans
    ((congrArg (Part.map _) h).trans
      ((Part.map_some _ _).trans
        (congrArg Part.some (funext fun φ ↦
          match φ with | Sum.inl e => PEmpty.elim e | Sum.inr _ => rfl))))

/-! ### Memory terms (`RamMemTerm`) and normal forms of `𝒞^{(n)}_{TRAM}` ground terms -/

/-- Single-sorted RAM memory expressions built from constants `1, ..., n`, operations
`f_1, ..., f_p`, and indirect register dereferencing `c(·)`. -/
inductive RamMemTerm (n : ℕ) (ops : RamOps) : Type
  | regConst (i : Fin n)
  | op (idx : Fin ops.numOps) (args : Fin (ops.arity idx) → RamMemTerm n ops)
  | deref (addr : RamMemTerm n ops)

/-- Evaluate a `RamMemTerm` against a register memory `mem : ℕ → ℕ`. -/
@[expose] def RamMemTerm.eval {n : ℕ} {ops : RamOps} (mem : ℕ → ℕ) : RamMemTerm n ops → ℕ
  | .regConst i => i.val + 1
  | .op idx args => ops.eval idx (fun j ↦ (args j).eval mem)
  | .deref addr => mem (addr.eval mem)

@[simp] theorem RamMemTerm.eval_regConst {n : ℕ} {ops : RamOps} (mem : ℕ → ℕ) (i : Fin n) :
    (RamMemTerm.regConst (ops := ops) i).eval mem = i.val + 1 := rfl

@[simp] theorem RamMemTerm.eval_op {n : ℕ} {ops : RamOps} (mem : ℕ → ℕ) (idx : Fin ops.numOps)
    (args : Fin (ops.arity idx) → RamMemTerm n ops) :
    (RamMemTerm.op idx args).eval mem = ops.eval idx (fun j ↦ (args j).eval mem) := rfl

@[simp] theorem RamMemTerm.eval_deref {n : ℕ} {ops : RamOps} (mem : ℕ → ℕ)
    (addr : RamMemTerm n ops) :
    (RamMemTerm.deref addr).eval mem = mem (addr.eval mem) := rfl

/-- Construct a `TRAMEMA` directly from a `PresentationFamily` on `𝔰 = go`. -/
@[expose] noncomputable def tramEMAOfPres {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (q₀ : Q)
    (pres : PresentationFamily (tramSsta n ops Q) tramSvar.{u} tramSdynAll.{u}
      Sum.inr (fun _ ↦ rfl)) : TRAMEMA n ops Q where
  initState := q₀
  stepFun := fun F ↦
    ⟨getStatusVal (dataDom := tramDataDom Q) (SstaIn := tramSstaIn)
        (SdynAll := tramSdynAll) (Sum.inr TRAMDynSym.status) rfl F =
        Part.some (ULift.up Status.go) ∧
      (evalPresentationFamily (tramMsta n ops Q) Sum.inr (fun _ ↦ rfl) pres F).Dom,
     fun h ↦ (evalPresentationFamily (tramMsta n ops Q) Sum.inr (fun _ ↦ rfl) pres F).get h.2⟩
  stepFun_dom_status := fun _ h ↦ h.1
  stepFun_semialgebraic := ⟨pres, fun F hgo ↦ by
    apply Part.ext'
    · simp [hgo]
    · intro _ _; rfl⟩

theorem tramEMAOfPres_stepFun_of_go {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (q₀ : Q)
    (pres : PresentationFamily (tramSsta n ops Q) tramSvar.{u} tramSdynAll.{u}
      Sum.inr (fun _ ↦ rfl)) (cfg : TRAMConfig Q) (hgo : cfg.status = Status.go) :
    (tramEMAOfPres q₀ pres).stepFun (tramConfigToState cfg) =
      evalPresentationFamily (tramMsta n ops Q) Sum.inr (fun _ ↦ rfl) pres
        (tramConfigToState cfg) := by
  have hst : getStatusVal (dataDom := tramDataDom Q) (SstaIn := tramSstaIn)
      (SdynAll := tramSdynAll) (Sum.inr TRAMDynSym.status) rfl (tramConfigToState cfg) =
      Part.some (ULift.up Status.go) := by rw [getStatusVal_tramConfigToState, hgo]
  apply Part.ext'
  · simp [tramEMAOfPres, hst]
  · intro _ _; rfl

theorem tramEMAOfPres_stepFun_of_ne_go {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (q₀ : Q)
    (pres : PresentationFamily (tramSsta n ops Q) tramSvar.{u} tramSdynAll.{u}
      Sum.inr (fun _ ↦ rfl)) (cfg : TRAMConfig Q) (hgo : cfg.status ≠ Status.go) :
    (tramEMAOfPres q₀ pres).stepFun (tramConfigToState cfg) = Part.none := by
  apply Part.eq_none_iff'.mpr
  intro hdom
  have hst := (tramEMAOfPres q₀ pres).stepFun_dom_status _ hdom
  rw [getStatusVal_tramConfigToState, Part.some_inj] at hst
  exact hgo (congrArg ULift.down hst)

/-- Sort-indexed normal form of a ground term in `tramFullSig n ops Q`:
* sorts `ℕ` and `ℕ^addr`: a `RamMemTerm n ops`;
* sort `Q`: `none` (dynamic `q`) or `some q'` (static `stateConst q'`);
* sort `𝔖`: `none` (dynamic `𝔰`) or `some s` (static `statusConst s`). -/
@[expose] def TRAMTermNF (n : ℕ) (ops : RamOps) (Q : Type u) : Fin 4 → Type u
  | ⟨0, _⟩ => ULift.{u} (RamMemTerm n ops)
  | ⟨1, _⟩ => ULift.{u} (RamMemTerm n ops)
  | ⟨2, _⟩ => Option Q
  | ⟨3, _⟩ => ULift.{u} (Option Status)

/-- Compute the exact normal form of any ground term in `tramFullSig n ops Q`. -/
@[expose] def tramTermNF {n : ℕ} {ops : RamOps} {Q : Type u} :
    ∀ {ℓ : Fin 4}, GroundTerm (tramFullSig n ops Q) ℓ → TRAMTermNF n ops Q ℓ
  | _, .app φ args =>
    match φ with
    | Sum.inl (TRAMStaSym.regConst i) => ULift.up (.regConst i)
    | Sum.inl (TRAMStaSym.stateConst q) => some q
    | Sum.inl (TRAMStaSym.statusConst s) => ULift.up (some s)
    | Sum.inl TRAMStaSym.castSym => ULift.up (tramTermNF (args 0)).down
    | Sum.inl (TRAMStaSym.opSym idx) =>
        ULift.up (.op idx (fun j ↦ (tramTermNF (args j)).down))
    | Sum.inr (Sum.inl e) => PEmpty.elim e
    | Sum.inr (Sum.inr (Sum.inl TRAMDynInSym.mem)) =>
        ULift.up (.deref (tramTermNF (args 0)).down)
    | Sum.inr (Sum.inr (Sum.inr TRAMDynSym.state)) => none
    | Sum.inr (Sum.inr (Sum.inr TRAMDynSym.status)) => ULift.up none

/-- Evaluate a `TRAMTermNF` directly in `tramDom Q` at configuration `cfg`. -/
@[expose] def evalTRAMTermNF {n : ℕ} {ops : RamOps} {Q : Type u} (cfg : TRAMConfig Q) :
    ∀ {ℓ : Fin 4}, TRAMTermNF n ops Q ℓ → tramDom Q ℓ
  | ⟨0, _⟩, t => (tramNatEquiv Q).symm (t.down.eval cfg.mem)
  | ⟨1, _⟩, t => (tramAddrEquiv Q).symm (t.down.eval cfg.mem)
  | ⟨2, _⟩, o => (tramStateEquiv Q).symm (o.getD cfg.state)
  | ⟨3, _⟩, o => (tramStatusEquiv Q).symm (o.down.getD cfg.status)

/-- Translate a sort-`ℕ` ground term to a `RamMemTerm`. -/
@[expose] def tramNatTermToMemTerm {n : ℕ} {ops : RamOps} {Q : Type u}
    (t : GroundTerm (tramFullSig n ops Q) tramNatSort) : RamMemTerm n ops :=
  (tramTermNF t).down

/-- Translate a sort-`ℕ^addr` ground term to a `RamMemTerm`. -/
@[expose] def tramAddrTermToMemTerm {n : ℕ} {ops : RamOps} {Q : Type u}
    (t : GroundTerm (tramFullSig n ops Q) tramAddrSort) : RamMemTerm n ops :=
  (tramTermNF t).down

/-- Normal form for ground terms of sort `Q`: `none` is dynamic `q`, `some q'` is static `q'`. -/
@[expose] def tramStateTermVal {n : ℕ} {ops : RamOps} {Q : Type u}
    (t : GroundTerm (tramFullSig n ops Q) tramStateSort) : Option Q :=
  tramTermNF t

@[simp] theorem tramStateTermVal_stateConst {n : ℕ} {ops : RamOps} {Q : Type u} (q : Q) :
    tramStateTermVal (n := n) (ops := ops)
      (GroundTerm.app (S := tramFullSig n ops Q) (Sum.inl (TRAMStaSym.stateConst q))
        (fun j ↦ Fin.elim0 j)) = some q := rfl

/-- Normal form for ground terms of sort `𝔖`: `none` is dynamic `𝔰`, `some s` is static `s`. -/
@[expose] def tramStatusTermVal {n : ℕ} {ops : RamOps} {Q : Type u}
    (t : GroundTerm (tramFullSig n ops Q) tramStatusSort) : Option Status :=
  (tramTermNF t).down

@[simp] theorem tramStatusTermVal_statusConst {n : ℕ} {ops : RamOps} {Q : Type u} (s : Status) :
    tramStatusTermVal (n := n) (ops := ops) (Q := Q)
      (GroundTerm.app (S := tramFullSig n ops Q) (Sum.inl (TRAMStaSym.statusConst s))
        (fun j ↦ Fin.elim0 j)) = some s := rfl

/-- Embed a `RamMemTerm` as a ground term of sort `ℕ` in `tramFullSig`. -/
@[expose] def memTermToNatTerm {n : ℕ} {ops : RamOps} {Q : Type u} :
    RamMemTerm n ops → GroundTerm (tramFullSig n ops Q) tramNatSort
  | .regConst i =>
      GroundTerm.app (S := tramFullSig n ops Q)
        (Sum.inl (TRAMStaSym.regConst i)) (fun j ↦ Fin.elim0 j)
  | .op idx args =>
      GroundTerm.app (S := tramFullSig n ops Q)
        (Sum.inl (TRAMStaSym.opSym idx)) (fun j ↦ memTermToNatTerm (args j))
  | .deref addr =>
      GroundTerm.app (S := tramFullSig n ops Q)
        (Sum.inr (Sum.inr (Sum.inl TRAMDynInSym.mem)))
        (fun _ ↦ GroundTerm.app (S := tramFullSig n ops Q)
          (Sum.inl TRAMStaSym.castSym) (fun _ ↦ memTermToNatTerm addr))

/-- Embed a `RamMemTerm` as a ground term of sort `ℕ^addr` in `tramFullSig`. -/
@[expose] def memTermToAddrTerm {n : ℕ} {ops : RamOps} {Q : Type u}
    (t : RamMemTerm n ops) : GroundTerm (tramFullSig n ops Q) tramAddrSort :=
  GroundTerm.app (S := tramFullSig n ops Q)
    (Sum.inl TRAMStaSym.castSym) (fun _ ↦ memTermToNatTerm t)

theorem tramNatTermToMemTerm_memTermToNatTerm {n : ℕ} {ops : RamOps} {Q : Type u} :
    ∀ t : RamMemTerm n ops,
      tramNatTermToMemTerm (Q := Q) (memTermToNatTerm t) = t
  | .regConst _ => rfl
  | .op idx args => by
      change RamMemTerm.op idx (fun j ↦ tramNatTermToMemTerm (Q := Q) (memTermToNatTerm (args j)))
        = RamMemTerm.op idx args
      congr 1; funext j; exact tramNatTermToMemTerm_memTermToNatTerm (args j)
  | .deref addr => by
      change RamMemTerm.deref (tramNatTermToMemTerm (Q := Q) (memTermToNatTerm addr)) =
        RamMemTerm.deref addr
      congr 1; exact tramNatTermToMemTerm_memTermToNatTerm addr

theorem tramAddrTermToMemTerm_memTermToAddrTerm {n : ℕ} {ops : RamOps} {Q : Type u}
    (t : RamMemTerm n ops) :
    tramAddrTermToMemTerm (Q := Q) (memTermToAddrTerm t) = t :=
  tramNatTermToMemTerm_memTermToNatTerm t

theorem eval_tramTermNF {n : ℕ} {ops : RamOps} {Q : Type u} (cfg : TRAMConfig Q)
    {ℓ : Fin 4} (t : GroundTerm (tramFullSig n ops Q) ℓ) :
    GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg)) t =
      Part.some (evalTRAMTermNF cfg (tramTermNF t)) := by
  induction t with
  | app φ args ih =>
      cases φ with
      | inl s =>
        cases s with
        | regConst i =>
          rw [GroundTerm.eval_const _ _ _ rfl]
          rfl
        | stateConst q =>
          rw [GroundTerm.eval_const _ _ _ rfl]
          rfl
        | statusConst s' =>
          rw [GroundTerm.eval_const _ _ _ rfl]
          rfl
        | castSym =>
          rw [GroundTerm.eval_expand_inl_of_eq_some _ _ _ _
            (fun _ ↦ evalTRAMTermNF cfg (tramTermNF (args 0)))
            (fun j ↦ by rw [Fin.eq_zero j]; exact ih 0)]
          simp [tramMsta, evalTRAMTermNF, tramTermNF, Equiv.apply_symm_apply]
        | opSym idx =>
          rw [GroundTerm.eval_expand_inl_of_eq_some (tramMsta n ops Q) (tramConfigToState cfg)
            (TRAMStaSym.opSym idx) args
            (fun j ↦ evalTRAMTermNF cfg (tramTermNF (args j))) ih]
          simp [tramMsta, evalTRAMTermNF, tramTermNF, Equiv.apply_symm_apply]
      | inr v =>
        cases v with
        | inl e => exact PEmpty.elim e
        | inr d =>
          cases d with
          | inl m =>
            cases m with
            | mem =>
              rw [GroundTerm.eval_expand_inr_of_eq_some _ _ _ _
                (fun _ ↦ evalTRAMTermNF cfg (tramTermNF (args 0)))
                (fun j ↦ by rw [Fin.eq_zero j]; exact ih 0)]
              simp [tramConfigToState, evalTRAMTermNF, tramTermNF, Equiv.apply_symm_apply]
          | inr ds =>
            cases ds with
            | state =>
              rw [GroundTerm.eval_const _ _ _ rfl]
              rfl
            | status =>
              rw [GroundTerm.eval_const _ _ _ rfl]
              rfl

theorem eval_tramNatTerm {n : ℕ} {ops : RamOps} {Q : Type u}
    (cfg : TRAMConfig Q) (t : GroundTerm (tramFullSig n ops Q) tramNatSort) :
    GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg)) t =
      Part.some ((tramNatEquiv Q).symm ((tramNatTermToMemTerm t).eval cfg.mem)) :=
  eval_tramTermNF cfg t

theorem eval_tramAddrTerm {n : ℕ} {ops : RamOps} {Q : Type u}
    (cfg : TRAMConfig Q) (t : GroundTerm (tramFullSig n ops Q) tramAddrSort) :
    GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg)) t =
      Part.some ((tramAddrEquiv Q).symm ((tramAddrTermToMemTerm t).eval cfg.mem)) :=
  eval_tramTermNF cfg t

theorem eval_memTermToNatTerm {n : ℕ} {ops : RamOps} {Q : Type u}
    (cfg : TRAMConfig Q) (t : RamMemTerm n ops) :
    GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg))
        (memTermToNatTerm (Q := Q) t) =
      Part.some ((tramNatEquiv Q).symm (t.eval cfg.mem)) := by
  rw [eval_tramNatTerm, tramNatTermToMemTerm_memTermToNatTerm]

theorem eval_memTermToAddrTerm {n : ℕ} {ops : RamOps} {Q : Type u}
    (cfg : TRAMConfig Q) (t : RamMemTerm n ops) :
    GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg))
        (memTermToAddrTerm (Q := Q) t) =
      Part.some ((tramAddrEquiv Q).symm (t.eval cfg.mem)) := by
  rw [eval_tramAddrTerm, tramAddrTermToMemTerm_memTermToAddrTerm]

theorem eval_tramStateTerm {n : ℕ} {ops : RamOps} {Q : Type u}
    (cfg : TRAMConfig Q) (t : GroundTerm (tramFullSig n ops Q) tramStateSort) :
    GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg)) t =
      Part.some ((tramStateEquiv Q).symm ((tramStateTermVal t).getD cfg.state)) :=
  eval_tramTermNF cfg t

theorem eval_tramStatusTerm {n : ℕ} {ops : RamOps} {Q : Type u}
    (cfg : TRAMConfig Q) (t : GroundTerm (tramFullSig n ops Q) tramStatusSort) :
    GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg)) t =
      Part.some ((tramStatusEquiv Q).symm ((tramStatusTermVal t).getD cfg.status)) :=
  eval_tramTermNF cfg t

theorem eval_tramTerm_dom {n : ℕ} {ops : RamOps} {Q : Type u}
    (cfg : TRAMConfig Q) {ℓ : Fin 4} (t : GroundTerm (tramFullSig n ops Q) ℓ) :
    (GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg)) t).Dom := by
  rw [eval_tramTermNF]; trivial

private theorem part_get_of_eq_some {α : Type*} {p : Part α} {a : α}
    (hd : p.Dom) (h : p = Part.some a) : p.get hd = a := by
  subst h; rfl

private theorem part_get_eq_of_eq {α : Type*} {p q : Part α}
    (hp : p.Dom) (hq : q.Dom) (h : p = q) : p.get hp = q.get hq := by
  subst h; rfl

/-! ### Automorphism invariance of `𝒞^{(n)}_{TRAM}` -/

/-- Conjugate register memory `c` by a bijection `e : ℕ ≃ ℕ`. -/
@[expose] def conjMem (e : ℕ ≃ ℕ) (c : ℕ → ℕ) : ℕ → ℕ :=
  fun a ↦ e (c (e.symm a))

/-- Conjugate a `TRAMConfig` by a bijection `e : ℕ ≃ ℕ` on register addresses and values. -/
@[expose] def conjConfig {Q : Type u} (e : ℕ ≃ ℕ) (cfg : TRAMConfig Q) : TRAMConfig Q where
  status := cfg.status
  state := cfg.state
  mem := conjMem e cfg.mem

theorem ramMemTerm_eval_conjMem {n : ℕ} {ops : RamOps} (e : ℕ ≃ ℕ)
    (hconst : ∀ i : Fin n, e (i.val + 1) = i.val + 1)
    (hop : ∀ (idx : Fin ops.numOps) (x : Fin (ops.arity idx) → ℕ),
      e (ops.eval idx x) = ops.eval idx (fun j ↦ e (x j)))
    (c : ℕ → ℕ) :
    ∀ t : RamMemTerm n ops, t.eval (conjMem e c) = e (t.eval c)
  | .regConst i => (hconst i).symm
  | .op idx args => by
      simp only [RamMemTerm.eval]
      rw [hop]
      congr 1
      funext j
      exact ramMemTerm_eval_conjMem e hconst hop c (args j)
  | .deref addr => by
      simp only [RamMemTerm.eval, conjMem]
      rw [ramMemTerm_eval_conjMem e hconst hop c addr, Equiv.symm_apply_apply]

theorem tram_test_eq_conjConfig {n : ℕ} {ops : RamOps} {Q : Type u}
    (e : ℕ ≃ ℕ)
    (hconst : ∀ i : Fin n, e (i.val + 1) = i.val + 1)
    (hop : ∀ (idx : Fin ops.numOps) (x : Fin (ops.arity idx) → ℕ),
      e (ops.eval idx x) = ops.eval idx (fun j ↦ e (x j)))
    (cfg : TRAMConfig Q) (p : TestPair (tramFullSig n ops Q)) :
    (GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState (conjConfig e cfg))) p.lhs =
      GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState (conjConfig e cfg))) p.rhs) ↔
    (GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg)) p.lhs =
      GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg)) p.rhs) := by
  rcases p with ⟨⟨ℓ, hℓ⟩, lhs, rhs⟩
  rcases ℓ with _ | _ | _ | _ | k
  · simp only [eval_tramNatTerm, conjConfig, ramMemTerm_eval_conjMem e hconst hop]
    constructor <;> intro h
    · exact congrArg (fun k ↦ Part.some ((tramNatEquiv Q).symm k))
        (e.injective ((tramNatEquiv Q).symm.injective (Part.some_injective h)))
    · exact congrArg (fun k ↦ Part.some ((tramNatEquiv Q).symm (e k)))
        ((tramNatEquiv Q).symm.injective (Part.some_injective h))
  · simp only [eval_tramAddrTerm, conjConfig, ramMemTerm_eval_conjMem e hconst hop]
    constructor <;> intro h
    · exact congrArg (fun k ↦ Part.some ((tramAddrEquiv Q).symm k))
        (e.injective ((tramAddrEquiv Q).symm.injective (Part.some_injective h)))
    · exact congrArg (fun k ↦ Part.some ((tramAddrEquiv Q).symm (e k)))
        ((tramAddrEquiv Q).symm.injective (Part.some_injective h))
  · simp only [eval_tramStateTerm, conjConfig]
  · simp only [eval_tramStatusTerm, conjConfig]
  · omega

theorem tramEMA_status_conjConfig {n : ℕ} {ops : RamOps} {Q : Type u} [Fintype Q]
    (A : TRAMEMA n ops Q) (e : ℕ ≃ ℕ)
    (hconst : ∀ i : Fin n, e (i.val + 1) = i.val + 1)
    (hop : ∀ (idx : Fin ops.numOps) (x : Fin (ops.arity idx) → ℕ),
      e (ops.eval idx x) = ops.eval idx (fun j ↦ e (x j)))
    (cfg next₁ next₂ : TRAMConfig Q) (hgo : cfg.status = Status.go)
    (h₁ : A.stepFun (tramConfigToState cfg) = Part.some (tramConfigToDyn next₁))
    (h₂ : A.stepFun (tramConfigToState (conjConfig e cfg)) = Part.some (tramConfigToDyn next₂)) :
    next₁.status = next₂.status := by
  obtain ⟨pres, hpres⟩ := A.stepFun_semialgebraic
  have hgo₁ : getStatusVal (dataDom := tramDataDom Q) (SstaIn := tramSstaIn)
      (SdynAll := tramSdynAll) (Sum.inr TRAMDynSym.status) rfl (tramConfigToState cfg) =
      Part.some (ULift.up Status.go) := by
    rw [getStatusVal_tramConfigToState, hgo]
  have hgo₂ : getStatusVal (dataDom := tramDataDom Q) (SstaIn := tramSstaIn)
      (SdynAll := tramSdynAll) (Sum.inr TRAMDynSym.status) rfl
      (tramConfigToState (conjConfig e cfg)) = Part.some (ULift.up Status.go) := by
    rw [getStatusVal_tramConfigToState, conjConfig, hgo]
  have hev₁ := hpres (tramConfigToState cfg) hgo₁
  have hev₂ := hpres (tramConfigToState (conjConfig e cfg)) hgo₂
  rw [h₁] at hev₁
  rw [h₂] at hev₂
  have hm₁ := (mem_evalPresentationFamily_iff (tramMsta n ops Q) Sum.inr (fun _ ↦ rfl) pres
    (tramConfigToState cfg) (tramConfigToDyn next₁)).mp
    (by rw [← hev₁]; exact Part.mem_some _)
    (Sum.inr TRAMDynSym.status)
  have hm₂ := (mem_evalPresentationFamily_iff (tramMsta n ops Q) Sum.inr (fun _ ↦ rfl) pres
    (tramConfigToState (conjConfig e cfg)) (tramConfigToDyn next₂)).mp
    (by rw [← hev₂]; exact Part.mem_some _)
    (Sum.inr TRAMDynSym.status)
  obtain ⟨hd₁, hval₁⟩ := hm₁
  obtain ⟨hd₂, hval₂⟩ := hm₂
  set P := pres (Sum.inr TRAMDynSym.status)
  have ha₁ : P.TestsDefined (tramMsta n ops Q) (tramConfigToState cfg) :=
    fun i ↦ ⟨eval_tramTerm_dom cfg _, eval_tramTerm_dom cfg _⟩
  have ha₂ : P.TestsDefined (tramMsta n ops Q) (tramConfigToState (conjConfig e cfg)) :=
    fun i ↦ ⟨eval_tramTerm_dom (conjConfig e cfg) _, eval_tramTerm_dom (conjConfig e cfg) _⟩
  have htv : P.testVec (tramMsta n ops Q) (tramConfigToState (conjConfig e cfg)) ha₂ =
      P.testVec (tramMsta n ops Q) (tramConfigToState cfg) ha₁ := by
    funext i
    classical
    rw [SemialgebraicPresentation.testVec_apply, SemialgebraicPresentation.testVec_apply]
    apply decide_eq_decide.mpr
    have hiff := tram_test_eq_conjConfig e hconst hop cfg (P.tests i)
    constructor <;> intro h
    · have hl : GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState (conjConfig e cfg)))
          (P.tests i).lhs =
          GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState (conjConfig e cfg)))
            (P.tests i).rhs := by
        apply Part.ext'
        · simp [(ha₂ i).1, (ha₂ i).2]
        · intro _ _; exact h
      exact part_get_eq_of_eq (ha₁ i).1 (ha₁ i).2 (hiff.mp hl)
    · have hr : GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg))
          (P.tests i).lhs =
          GroundTerm.eval ((tramMsta n ops Q).expand (tramConfigToState cfg))
            (P.tests i).rhs := by
        apply Part.ext'
        · simp [(ha₁ i).1, (ha₁ i).2]
        · intro _ _; exact h
      exact part_get_eq_of_eq (ha₂ i).1 (ha₂ i).2 (hiff.mpr hr)
  have hact : P.activeUpdates (tramMsta n ops Q) (tramConfigToState (conjConfig e cfg)) ha₂ =
      P.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) ha₁ := by
    simp only [SemialgebraicPresentation.activeUpdates_eq_updates, htv]
  have hsub := (P.argsInjective_of_arity_zero rfl (tramMsta n ops Q)
    (tramConfigToState cfg) ha₁ (fun _ _ j ↦ Fin.elim0 j)).mp hd₁.2.2
  by_cases hempty : P.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) ha₁ = ∅
  · have he₁ := P.eval_eq_self_of_activeUpdates_empty (tramMsta n ops Q)
      (tramConfigToState cfg) ha₁ hempty
    have he₂ := P.eval_eq_self_of_activeUpdates_empty (tramMsta n ops Q)
      (tramConfigToState (conjConfig e cfg)) ha₂ (by rw [hact, hempty])
    have hg₁ := part_get_of_eq_some hd₁ he₁
    have hg₂ := part_get_of_eq_some hd₂ he₂
    rw [hg₁] at hval₁
    rw [hg₂] at hval₂
    have hs₁ := congrFun hval₁ nilArg
    have hs₂ := congrFun hval₂ nilArg
    simp only [tramConfigToDyn, tramConfigToState, constDType_apply, conjConfig] at hs₁ hs₂
    exact (tramStatusEquiv Q).symm.injective (Part.some_injective (hs₁.symm.trans hs₂))
  · obtain ⟨entry, hentry⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hsing : P.activeUpdates (tramMsta n ops Q) (tramConfigToState cfg) ha₁ = {entry} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ hsub x hx entry hentry, fun hx ↦ hx ▸ hentry⟩
    have he₁ := P.eval_eq_const_of_activeUpdates_singleton rfl (tramMsta n ops Q)
      (tramConfigToState cfg) ha₁ entry hsing
    have he₂ := P.eval_eq_const_of_activeUpdates_singleton rfl (tramMsta n ops Q)
      (tramConfigToState (conjConfig e cfg)) ha₂ entry (by rw [hact, hsing])
    have hg₁ := part_get_of_eq_some hd₁ he₁
    have hg₂ := part_get_of_eq_some hd₂ he₂
    rw [hg₁] at hval₁
    rw [hg₂] at hval₂
    have hs₁ := congrFun hval₁ nilArg
    have hs₂ := congrFun hval₂ nilArg
    simp only [tramConfigToDyn, tramConfigToState, constDType_apply, eval_tramStatusTerm,
      conjConfig] at hs₁ hs₂
    exact (tramStatusEquiv Q).symm.injective (Part.some_injective (hs₁.symm.trans hs₂))

/-! ### Literal `n`-TRAMs (`main.tex:1033-1079`) -/

/-- Register address reached by `j` iterations of addressing starting from distinguished
register `i + 1`: `iterAddr c i 0 = i + 1` and `iterAddr c i (j + 1) = c (iterAddr c i j)`. -/
@[expose] def iterAddr {n : ℕ} (c : ℕ → ℕ) (i : Fin n) : ℕ → ℕ
  | 0 => i.val + 1
  | j + 1 => c (iterAddr c i j)

@[simp] theorem iterAddr_zero {n : ℕ} (c : ℕ → ℕ) (i : Fin n) :
    iterAddr c i 0 = i.val + 1 := rfl

@[simp] theorem iterAddr_succ {n : ℕ} (c : ℕ → ℕ) (i : Fin n) (j : ℕ) :
    iterAddr c i (j + 1) = c (iterAddr c i j) := rfl

/-- Content of the register addressed by `j` iterations starting from register `i + 1`. -/
@[expose] def iterVal {n : ℕ} (c : ℕ → ℕ) (i : Fin n) (j : ℕ) : ℕ :=
  c (iterAddr c i j)

theorem iterVal_eq {n : ℕ} (c : ℕ → ℕ) (i : Fin n) (j : ℕ) :
    iterVal c i j = c (iterAddr c i j) := rfl

/-- Terms `T` of a literal `n`-TRAM (`main.tex:1058-1059`): built from `f_1, ..., f_p` and
`n(1 + k)` constants representing the contents of the addressed registers. -/
inductive LiteralTerm (n k : ℕ) (ops : RamOps) : Type
  | addrVal (i : Fin n) (j : Fin (k + 1))
  | op (idx : Fin ops.numOps) (args : Fin (ops.arity idx) → LiteralTerm n k ops)

/-- Evaluate a `LiteralTerm` on memory `c : ℕ → ℕ`. -/
@[expose] def LiteralTerm.eval {n k : ℕ} {ops : RamOps} (c : ℕ → ℕ) :
    LiteralTerm n k ops → ℕ
  | .addrVal i j => iterVal c i j.val
  | .op idx args => ops.eval idx (fun m ↦ (args m).eval c)

@[simp] theorem LiteralTerm.eval_addrVal {n k : ℕ} {ops : RamOps} (c : ℕ → ℕ)
    (i : Fin n) (j : Fin (k + 1)) :
    (LiteralTerm.addrVal (k := k) (ops := ops) i j).eval c = iterVal c i j.val := rfl

@[simp] theorem LiteralTerm.eval_op {n k : ℕ} {ops : RamOps} (c : ℕ → ℕ) (idx : Fin ops.numOps)
    (args : Fin (ops.arity idx) → LiteralTerm n k ops) :
    (LiteralTerm.op idx args).eval c = ops.eval idx (fun m ↦ (args m).eval c) := rfl

/-- Index type for the Boolean tests of a literal `n`-TRAM (`main.tex:1069-1072`):
equality to `0` (`inl r`) and pairwise equality (`inr (r₁, r₂)`) among the `n(1 + k)`
addressed register contents. -/
abbrev LiteralTestIdx (n k : ℕ) : Type :=
  (Fin n × Fin (k + 1)) ⊕ ((Fin n × Fin (k + 1)) × (Fin n × Fin (k + 1)))

/-- Boolean test vector evaluated by a literal `n`-TRAM on memory `c`. -/
@[expose] def literalTestVec (n k : ℕ) (c : ℕ → ℕ) : LiteralTestIdx n k → Bool
  | .inl (i, j) => decide (iterVal c i j.val = 0)
  | .inr ((i₁, j₁), (i₂, j₂)) => decide (iterVal c i₁ j₁.val = iterVal c i₂ j₂.val)

@[simp] theorem literalTestVec_inl (n k : ℕ) (c : ℕ → ℕ) (i : Fin n) (j : Fin (k + 1)) :
    literalTestVec n k c (Sum.inl (i, j)) = decide (iterVal c i j.val = 0) := rfl

@[simp] theorem literalTestVec_inr (n k : ℕ) (c : ℕ → ℕ) (p₁ p₂ : Fin n × Fin (k + 1)) :
    literalTestVec n k c (Sum.inr (p₁, p₂)) =
      decide (iterVal c p₁.1 p₁.2.val = iterVal c p₂.1 p₂.2.val) := rfl

/-- Literal `n`-transition RAM (`main.tex:1033-1079`). -/
structure LiteralTRAM (n k : ℕ) (ops : RamOps) (Q : Type u) : Type u where
  /-- Initial control state `q_0 ∈ Q`. -/
  initState : Q
  /-- Accepting final local configurations `F^+`. -/
  acceptLocal : Set (Q × (LiteralTestIdx n k → Bool))
  /-- Rejecting final local configurations `F^-`. -/
  rejectLocal : Set (Q × (LiteralTestIdx n k → Bool))
  /-- Disjointness of `F^+` and `F^-`. -/
  disjoint_final : Disjoint acceptLocal rejectLocal
  /-- State transition function `δ`. -/
  delta : Q × (LiteralTestIdx n k → Bool) → Q
  /-- Register modification terms `ρ_i` (`j = 0`) and `τ_{i,j}` (`1 ≤ j ≤ k`). -/
  write : Fin n → Fin (k + 1) → Q × (LiteralTestIdx n k → Bool) → LiteralTerm n k ops

/-- Local configuration `(q, testVec)` seen by a `LiteralTRAM`. -/
@[simps, expose] def literalLocalCfg (n k : ℕ) {Q : Type u}
    (cfg : TRAMConfig Q) : Q × (LiteralTestIdx n k → Bool) :=
  (cfg.state, literalTestVec n k cfg.mem)

/-- Next status determined by `F^+` and `F^-`. -/
@[expose] noncomputable def LiteralTRAM.nextStatus {n k : ℕ} {ops : RamOps} {Q : Type u}
    (M : LiteralTRAM n k ops Q) (lc : Q × (LiteralTestIdx n k → Bool)) : Status := by
  classical
  exact if lc ∈ M.acceptLocal then Status.acc
    else if lc ∈ M.rejectLocal then Status.rej
    else Status.go

theorem LiteralTRAM.nextStatus_of_acc {n k : ℕ} {ops : RamOps} {Q : Type u}
    (M : LiteralTRAM n k ops Q) {lc} (h : lc ∈ M.acceptLocal) :
    M.nextStatus lc = Status.acc := by classical simp [LiteralTRAM.nextStatus, h]

theorem LiteralTRAM.nextStatus_of_rej {n k : ℕ} {ops : RamOps} {Q : Type u}
    (M : LiteralTRAM n k ops Q) {lc} (ha : lc ∉ M.acceptLocal) (hr : lc ∈ M.rejectLocal) :
    M.nextStatus lc = Status.rej := by classical simp [LiteralTRAM.nextStatus, ha, hr]

theorem LiteralTRAM.nextStatus_of_go {n k : ℕ} {ops : RamOps} {Q : Type u}
    (M : LiteralTRAM n k ops Q) {lc} (ha : lc ∉ M.acceptLocal) (hr : lc ∉ M.rejectLocal) :
    M.nextStatus lc = Status.go := by classical simp [LiteralTRAM.nextStatus, ha, hr]

/-- Clash-freedom of the simultaneous register writes of a `LiteralTRAM` at `cfg`. -/
@[expose] def LiteralTRAM.IsClashFreeAt {n k : ℕ} {ops : RamOps} {Q : Type u}
    (M : LiteralTRAM n k ops Q) (cfg : TRAMConfig Q) : Prop :=
  ∀ (i₁ i₂ : Fin n) (j₁ j₂ : Fin (k + 1)),
    iterAddr cfg.mem i₁ j₁.val = iterAddr cfg.mem i₂ j₂.val →
    (M.write i₁ j₁ (literalLocalCfg n k cfg)).eval cfg.mem =
      (M.write i₂ j₂ (literalLocalCfg n k cfg)).eval cfg.mem

/-- Updated memory produced by a clash-free `LiteralTRAM` step at `cfg`. -/
@[expose] noncomputable def LiteralTRAM.nextMem {n k : ℕ} {ops : RamOps} {Q : Type u}
    (M : LiteralTRAM n k ops Q) (cfg : TRAMConfig Q) : ℕ → ℕ :=
  fun a ↦ by
    classical
    exact if h : ∃ p : Fin n × Fin (k + 1), iterAddr cfg.mem p.1 p.2.val = a then
      let p := Classical.choose h
      (M.write p.1 p.2 (literalLocalCfg n k cfg)).eval cfg.mem
    else
      cfg.mem a

theorem LiteralTRAM.nextMem_of_not_addressed {n k : ℕ} {ops : RamOps} {Q : Type u}
    (M : LiteralTRAM n k ops Q) (cfg : TRAMConfig Q) (a : ℕ)
    (ha : ∀ (i : Fin n) (j : Fin (k + 1)), iterAddr cfg.mem i j.val ≠ a) :
    M.nextMem cfg a = cfg.mem a := by
  unfold LiteralTRAM.nextMem
  have hno : ¬ ∃ p : Fin n × Fin (k + 1), iterAddr cfg.mem p.1 p.2.val = a := by
    rintro ⟨⟨i, j⟩, h⟩; exact ha i j h
  simp [hno]

theorem LiteralTRAM.nextMem_of_addressed {n k : ℕ} {ops : RamOps} {Q : Type u}
    (M : LiteralTRAM n k ops Q) (cfg : TRAMConfig Q) (hcf : M.IsClashFreeAt cfg)
    (i : Fin n) (j : Fin (k + 1)) :
    M.nextMem cfg (iterAddr cfg.mem i j.val) =
      (M.write i j (literalLocalCfg n k cfg)).eval cfg.mem := by
  unfold LiteralTRAM.nextMem
  have hex : ∃ p : Fin n × Fin (k + 1), iterAddr cfg.mem p.1 p.2.val = iterAddr cfg.mem i j.val :=
    ⟨(i, j), rfl⟩
  simp only [hex, ↓reduceDIte]
  exact hcf _ _ _ _ (Classical.choose_spec hex)

/-- One-step partial transition of a `LiteralTRAM`: defined when `cfg.status = go` and the
simultaneous addressed register writes are clash-free. -/
@[expose] noncomputable def LiteralTRAM.step {n k : ℕ} {ops : RamOps} {Q : Type u}
    (M : LiteralTRAM n k ops Q) (cfg : TRAMConfig Q) : Part (TRAMConfig Q) :=
  ⟨cfg.status = Status.go ∧ M.IsClashFreeAt cfg, fun _ ↦
    let lc := literalLocalCfg n k cfg
    ⟨M.nextStatus lc, M.delta lc, M.nextMem cfg⟩⟩

theorem LiteralTRAM.step_of_go_clashFree {n k : ℕ} {ops : RamOps} {Q : Type u}
    (M : LiteralTRAM n k ops Q) {cfg : TRAMConfig Q}
    (hgo : cfg.status = Status.go) (hcf : M.IsClashFreeAt cfg) :
    M.step cfg = Part.some
      ⟨M.nextStatus (literalLocalCfg n k cfg), M.delta (literalLocalCfg n k cfg),
        M.nextMem cfg⟩ := by
  apply Part.ext'
  · simp [LiteralTRAM.step, hgo, hcf]
  · intro _ _; rfl

theorem LiteralTRAM.step_of_ne_go {n k : ℕ} {ops : RamOps} {Q : Type u}
    (M : LiteralTRAM n k ops Q) {cfg : TRAMConfig Q} (hgo : cfg.status ≠ Status.go) :
    M.step cfg = Part.none :=
  Part.eq_none_iff'.mpr fun h ↦ hgo h.1

/-! ### Public counterexamples refuting the literal statement of `thm:RAM` -/

private abbrev succOpIdx : Fin RamOps.succ.numOps := ⟨0, Nat.zero_lt_one⟩

/-- Helper presentation family for Counterexample 1: updates `c(cast(f_1(1))) := f_1(1)`
and sets `𝔰 := acc` unconditionally on `𝔰 = go`. -/
private def ce1Pres :
    PresentationFamily (tramSsta 1 RamOps.succ Bool) tramSvar.{0} tramSdynAll.{0}
      Sum.inr (fun _ ↦ rfl)
  | .inl .mem =>
      let t2 : GroundTerm (tramFullSig 1 RamOps.succ Bool) tramNatSort :=
        memTermToNatTerm (.op succOpIdx (fun _ ↦ .regConst 0))
      let a2 : GroundTerm (tramFullSig 1 RamOps.succ Bool) tramAddrSort :=
        memTermToAddrTerm (.op succOpIdx (fun _ ↦ .regConst 0))
      { numTests := 0
        tests := Fin.elim0
        updates := fun _ ↦ {⟨fun _ ↦ a2, t2⟩} }
  | .inr .state =>
      { numTests := 0
        tests := Fin.elim0
        updates := fun _ ↦ ∅ }
  | .inr .status =>
      { numTests := 0
        tests := Fin.elim0
        updates := fun _ ↦
          {⟨fun j ↦ Fin.elim0 j, GroundTerm.app (S := tramFullSig 1 RamOps.succ Bool)
              (Sum.inl (TRAMStaSym.statusConst Status.acc)) (fun j ↦ Fin.elim0 j)⟩} }

/-- Explicit total `TRAMEMA` for Counterexample 1: on `𝔰 = go`, writes `2` to register `2`
and sets `𝔰 := acc`. -/
noncomputable def tramCE1EMA : TRAMEMA 1 RamOps.succ Bool :=
  tramEMAOfPres false ce1Pres

/-- **Counterexample 1 to literal `thm:RAM` (converse fails via computed addresses)**:
With `n = 1` and `ops = {x ↦ x + 1}`, `tramCE1EMA ∈ 𝒞^{(1)}_{TRAM}` is total on total
configurations with `𝔰 = go` and modifies register `2` on `c ≡ 0` (`cfg.mem 2 = 2`), whereas
for every `k : ℕ`, every literal `1`-TRAM only addresses registers in `{0, 1}` on `c ≡ 0` and
cannot match `tramCE1EMA`'s one-step transition on `⟨go, false, fun _ ↦ 0⟩`. -/
theorem tram_converse_counterexample_computed_write :
    (∀ cfg : TRAMConfig Bool, cfg.status = Status.go →
      (tramCE1EMA.stepFun (tramConfigToState cfg)).Dom) ∧
    ∀ (k : ℕ) (M : LiteralTRAM 1 k RamOps.succ Bool),
      ¬ (∀ cfg next : TRAMConfig Bool,
        tramCE1EMA.stepFun (tramConfigToState cfg) = Part.some (tramConfigToDyn next) ↔
        M.step cfg = Part.some next) := by
  have hstep : ∀ cfg : TRAMConfig Bool, cfg.status = Status.go →
      tramCE1EMA.stepFun (tramConfigToState cfg) =
        Part.some (tramConfigToDyn
          ⟨Status.acc, cfg.state, fun a ↦ if a = 2 then 2 else cfg.mem a⟩) := by
    intro cfg hgo
    have hgo' : getStatusVal (dataDom := tramDataDom Bool) (SstaIn := tramSstaIn)
        (SdynAll := tramSdynAll) (Sum.inr TRAMDynSym.status) rfl (tramConfigToState cfg) =
        Part.some (ULift.up Status.go) := by
      rw [getStatusVal_tramConfigToState, hgo]
    rw [tramCE1EMA, tramEMAOfPres]
    have hev : evalPresentationFamily (tramMsta 1 RamOps.succ Bool) Sum.inr (fun _ ↦ rfl)
        ce1Pres (tramConfigToState cfg) =
        Part.some (tramConfigToDyn
          ⟨Status.acc, cfg.state, fun a ↦ if a = 2 then 2 else cfg.mem a⟩) := by
      rw [Part.eq_some_iff, mem_evalPresentationFamily_iff]
      intro m
      cases m with
      | inl m' =>
        cases m' with
        | mem =>
          let t2 : GroundTerm (tramFullSig 1 RamOps.succ Bool) tramNatSort :=
            memTermToNatTerm (.op succOpIdx (fun _ ↦ .regConst 0))
          let a2 : GroundTerm (tramFullSig 1 RamOps.succ Bool) tramAddrSort :=
            memTermToAddrTerm (.op succOpIdx (fun _ ↦ .regConst 0))
          have ha : (ce1Pres (Sum.inl .mem)).TestsDefined (tramMsta 1 RamOps.succ Bool)
              (tramConfigToState cfg) := fun i ↦ Fin.elim0 i
          have hb : (ce1Pres (Sum.inl .mem)).ArgsDefined (tramMsta 1 RamOps.succ Bool)
              (tramConfigToState cfg) ha := fun e _ j ↦ eval_tramTerm_dom cfg (e.args j)
          have hc : (ce1Pres (Sum.inl .mem)).ArgsInjective (tramMsta 1 RamOps.succ Bool)
              (tramConfigToState cfg) ha hb := by
            intro e₁ he₁ e₂ he₂ hne
            simp only [SemialgebraicPresentation.activeUpdates_eq_updates, ce1Pres,
              Finset.mem_singleton] at he₁ he₂
            exact absurd (he₁.trans he₂.symm) hne
          have heq := (ce1Pres (Sum.inl .mem)).eval_eq_some (tramMsta 1 RamOps.succ Bool)
            (tramConfigToState cfg) ha hb hc
          refine ⟨by rw [heq]; trivial, ?_⟩
          rw [part_get_of_eq_some _ heq]
          dsimp only
          funext x
          have ha2 : GroundTerm.eval ((tramMsta 1 RamOps.succ Bool).expand (tramConfigToState cfg))
              a2 = Part.some ((tramAddrEquiv Bool).symm 2) := by
            simpa [a2, RamMemTerm.eval, RamOps.succ] using eval_memTermToAddrTerm cfg
              (n := 1) (ops := RamOps.succ) (.op succOpIdx (fun _ ↦ .regConst 0))
          have ht2 : GroundTerm.eval ((tramMsta 1 RamOps.succ Bool).expand (tramConfigToState cfg))
              t2 = Part.some ((tramNatEquiv Bool).symm 2) := by
            simpa [t2, RamMemTerm.eval, RamOps.succ] using eval_memTermToNatTerm cfg
              (n := 1) (ops := RamOps.succ) (.op succOpIdx (fun _ ↦ .regConst 0))
          let e0 : UpdateEntry (tramFullSig 1 RamOps.succ Bool)
              (tramSvar.{0}.typeOf (Sum.inr (Sum.inl TRAMDynInSym.mem))) := ⟨fun _ ↦ a2, t2⟩
          have he0 : e0 ∈ (ce1Pres (Sum.inl .mem)).activeUpdates (tramMsta 1 RamOps.succ Bool)
              (tramConfigToState cfg) ha := by
            simp [SemialgebraicPresentation.activeUpdates_eq_updates, ce1Pres, e0, a2, t2]
          have heval0 : (ce1Pres (Sum.inl .mem)).evalArgs (tramMsta 1 RamOps.succ Bool)
              (tramConfigToState cfg) ha hb e0 he0 = fun _ ↦ (tramAddrEquiv Bool).symm 2 := by
            funext j
            exact part_get_of_eq_some _ ha2
          by_cases hx : tramAddrEquiv Bool (x 0) = 2
          · have hxeq : x = (ce1Pres (Sum.inl .mem)).evalArgs (tramMsta 1 RamOps.succ Bool)
                (tramConfigToState cfg) ha hb e0 he0 := by
              rw [heval0]
              funext j
              rw [Fin.eq_zero j]
              exact (tramAddrEquiv Bool).injective (by simp [hx])
            have hxZ : x ∈ (ce1Pres (Sum.inl .mem)).overrideSet (tramMsta 1 RamOps.succ Bool)
                (tramConfigToState cfg) ha hb := ⟨e0, he0, hxeq.symm⟩
            rw [pfunOverride_apply_of_mem _ _ hxZ, hxeq,
              (ce1Pres (Sum.inl .mem)).overrideGraph_evalArgs _ _ ha hb hc e0 he0]
            rw [heval0]
            simpa [e0, tramConfigToDyn, tramConfigToState, Equiv.apply_symm_apply] using ht2
          · have hxZ : x ∉ (ce1Pres (Sum.inl .mem)).overrideSet (tramMsta 1 RamOps.succ Bool)
                (tramConfigToState cfg) ha hb := by
              rintro ⟨e, he, hxe⟩
              simp only [SemialgebraicPresentation.activeUpdates_eq_updates, ce1Pres,
                Finset.mem_singleton] at he
              have he' : e = e0 := he
              subst he'
              have h0 := congrFun hxe 0
              rw [heval0] at h0
              exact hx (by rw [← h0, Equiv.apply_symm_apply])
            rw [pfunOverride_apply_of_notMem _ _ hxZ]
            simp [tramConfigToDyn, tramConfigToState, hx]
      | inr ds =>
        cases ds with
        | state =>
          have ha : (ce1Pres (Sum.inr .state)).TestsDefined (tramMsta 1 RamOps.succ Bool)
              (tramConfigToState cfg) := fun i ↦ Fin.elim0 i
          have heq := (ce1Pres (Sum.inr .state)).eval_eq_self_of_activeUpdates_empty
            (tramMsta 1 RamOps.succ Bool) (tramConfigToState cfg) ha rfl
          refine ⟨by rw [heq]; trivial, ?_⟩
          rw [part_get_of_eq_some _ heq]
          rfl
        | status =>
          have ha : (ce1Pres (Sum.inr .status)).TestsDefined (tramMsta 1 RamOps.succ Bool)
              (tramConfigToState cfg) := fun i ↦ Fin.elim0 i
          let e0 : UpdateEntry (tramFullSig 1 RamOps.succ Bool)
              (tramSvar.{0}.typeOf (Sum.inr (Sum.inr TRAMDynSym.status))) :=
            ⟨fun j ↦ Fin.elim0 j, GroundTerm.app (S := tramFullSig 1 RamOps.succ Bool)
              (Sum.inl (TRAMStaSym.statusConst Status.acc)) (fun j ↦ Fin.elim0 j)⟩
          have heq := (ce1Pres (Sum.inr .status)).eval_eq_const_of_activeUpdates_singleton rfl
            (tramMsta 1 RamOps.succ Bool) (tramConfigToState cfg) ha e0 rfl
          refine ⟨by rw [heq]; trivial, ?_⟩
          rw [part_get_of_eq_some _ heq]
          dsimp only
          funext x
          rw [eval_tramStatusTerm]
          rfl
    apply Part.ext'
    · simp [hgo', hev]
    · intro h1 h2
      exact part_get_of_eq_some h1.2 hev
  refine ⟨fun cfg hgo ↦ by rw [hstep cfg hgo]; trivial, fun k M hEq ↦ ?_⟩
  let cfg₀ : TRAMConfig Bool := ⟨Status.go, false, fun _ ↦ 0⟩
  let next₀ : TRAMConfig Bool := ⟨Status.acc, false, fun a ↦ if a = 2 then 2 else 0⟩
  have hA : tramCE1EMA.stepFun (tramConfigToState cfg₀) = Part.some (tramConfigToDyn next₀) :=
    hstep cfg₀ rfl
  have hM := (hEq cfg₀ next₀).mp hA
  have hdomM : (M.step cfg₀).Dom := by rw [hM]; trivial
  have hgetM : (M.step cfg₀).get hdomM = next₀ := part_get_of_eq_some hdomM hM
  have hmem2 : (M.nextMem cfg₀) 2 = 2 := by
    have := congrFun (congrArg TRAMConfig.mem hgetM) 2
    simpa [LiteralTRAM.step, next₀] using this
  have hnotAddr : ∀ (i : Fin 1) (j : Fin (k + 1)), iterAddr cfg₀.mem i j.val ≠ 2 := by
    intro i j
    rw [Fin.eq_zero i]
    cases hj : j.val with
    | zero => simp [iterAddr]
    | succ m => simp [iterAddr, cfg₀]
  rw [M.nextMem_of_not_addressed cfg₀ 2 hnotAddr] at hmem2
  simp [cfg₀] at hmem2

/-- Helper presentation family for Counterexample 2: tests `c(cast(1)) = 1` with zero operations
(`p = 0`) and zero memory writes; accepts if true, rejects if false. -/
private def ce2Pres :
    PresentationFamily (tramSsta 1 RamOps.empty Bool) tramSvar.{0} tramSdynAll.{0}
      Sum.inr (fun _ ↦ rfl)
  | .inl .mem =>
      { numTests := 0
        tests := Fin.elim0
        updates := fun _ ↦ ∅ }
  | .inr .state =>
      { numTests := 0
        tests := Fin.elim0
        updates := fun _ ↦ ∅ }
  | .inr .status =>
      let t1 : GroundTerm (tramFullSig 1 RamOps.empty Bool) tramNatSort :=
        memTermToNatTerm (.regConst 0)
      let tc1 : GroundTerm (tramFullSig 1 RamOps.empty Bool) tramNatSort :=
        memTermToNatTerm (.deref (.regConst 0))
      { numTests := 1
        tests := fun _ ↦ ⟨tramNatSort, tc1, t1⟩
        updates := fun b ↦
          if b 0 then
            {⟨fun j ↦ Fin.elim0 j, GroundTerm.app (S := tramFullSig 1 RamOps.empty Bool)
                (Sum.inl (TRAMStaSym.statusConst Status.acc)) (fun j ↦ Fin.elim0 j)⟩}
          else
            {⟨fun j ↦ Fin.elim0 j, GroundTerm.app (S := tramFullSig 1 RamOps.empty Bool)
                (Sum.inl (TRAMStaSym.statusConst Status.rej)) (fun j ↦ Fin.elim0 j)⟩} }

/-- Explicit total `TRAMEMA` for Counterexample 2: with `p = 0` operations and no memory writes,
accepts when `c(1) = 1` and rejects otherwise. -/
noncomputable def tramCE2EMA : TRAMEMA 1 RamOps.empty Bool :=
  tramEMAOfPres false ce2Pres

/-- **Counterexample 2 to literal `thm:RAM` (converse fails via constant equality tests)**:
Even with `p = 0` operations (`RamOps.empty`) and zero memory writes, `tramCE2EMA ∈ 𝒞^{(1)}_{TRAM}`
is total on `𝔰 = go` and tests `c(1) = 1` (accepting `c ≡ 1` and rejecting `c ≡ 2`), whereas
for every `k : ℕ`, every literal `1`-TRAM evaluates identical Boolean test vectors on `c ≡ 1`
and `c ≡ 2`. -/
theorem tram_converse_counterexample_constant_test :
    (∀ cfg : TRAMConfig Bool, cfg.status = Status.go →
      (tramCE2EMA.stepFun (tramConfigToState cfg)).Dom) ∧
    ∀ (k : ℕ) (M : LiteralTRAM 1 k RamOps.empty Bool),
      ¬ (∀ cfg next : TRAMConfig Bool,
        tramCE2EMA.stepFun (tramConfigToState cfg) = Part.some (tramConfigToDyn next) ↔
        M.step cfg = Part.some next) := by
  have hstep : ∀ cfg : TRAMConfig Bool, cfg.status = Status.go →
      tramCE2EMA.stepFun (tramConfigToState cfg) =
        Part.some (tramConfigToDyn
          ⟨if cfg.mem 1 = 1 then Status.acc else Status.rej, cfg.state, cfg.mem⟩) := by
    intro cfg hgo
    have hgo' : getStatusVal (dataDom := tramDataDom Bool) (SstaIn := tramSstaIn)
        (SdynAll := tramSdynAll) (Sum.inr TRAMDynSym.status) rfl (tramConfigToState cfg) =
        Part.some (ULift.up Status.go) := by
      rw [getStatusVal_tramConfigToState, hgo]
    rw [tramCE2EMA, tramEMAOfPres]
    have hev : evalPresentationFamily (tramMsta 1 RamOps.empty Bool) Sum.inr (fun _ ↦ rfl)
        ce2Pres (tramConfigToState cfg) =
        Part.some (tramConfigToDyn
          ⟨if cfg.mem 1 = 1 then Status.acc else Status.rej, cfg.state, cfg.mem⟩) := by
      rw [Part.eq_some_iff, mem_evalPresentationFamily_iff]
      intro m
      cases m with
      | inl m' =>
        cases m' with
        | mem =>
          have ha : (ce2Pres (Sum.inl .mem)).TestsDefined (tramMsta 1 RamOps.empty Bool)
              (tramConfigToState cfg) := fun i ↦ Fin.elim0 i
          have heq := (ce2Pres (Sum.inl .mem)).eval_eq_self_of_activeUpdates_empty
            (tramMsta 1 RamOps.empty Bool) (tramConfigToState cfg) ha rfl
          refine ⟨by rw [heq]; trivial, ?_⟩
          rw [part_get_of_eq_some _ heq]; rfl
      | inr ds =>
        cases ds with
        | state =>
          have ha : (ce2Pres (Sum.inr .state)).TestsDefined (tramMsta 1 RamOps.empty Bool)
              (tramConfigToState cfg) := fun i ↦ Fin.elim0 i
          have heq := (ce2Pres (Sum.inr .state)).eval_eq_self_of_activeUpdates_empty
            (tramMsta 1 RamOps.empty Bool) (tramConfigToState cfg) ha rfl
          refine ⟨by rw [heq]; trivial, ?_⟩
          rw [part_get_of_eq_some _ heq]; rfl
        | status =>
          have ha : (ce2Pres (Sum.inr .status)).TestsDefined (tramMsta 1 RamOps.empty Bool)
              (tramConfigToState cfg) := fun i ↦
            ⟨eval_tramTerm_dom cfg _, eval_tramTerm_dom cfg _⟩
          have hbit : (ce2Pres (Sum.inr .status)).testVec (tramMsta 1 RamOps.empty Bool)
              (tramConfigToState cfg) ha ⟨0, Nat.zero_lt_one⟩ = decide (cfg.mem 1 = 1) := by
            classical
            rw [SemialgebraicPresentation.testVec_apply]
            apply decide_eq_decide.mpr
            have hl := eval_memTermToNatTerm cfg (n := 1) (ops := RamOps.empty)
              (.deref (.regConst 0))
            have hr := eval_memTermToNatTerm cfg (n := 1) (ops := RamOps.empty)
              (.regConst 0)
            have hgl := part_get_of_eq_some (ha ⟨0, Nat.zero_lt_one⟩).1
              (by simpa [ce2Pres] using hl)
            have hgr := part_get_of_eq_some (ha ⟨0, Nat.zero_lt_one⟩).2
              (by simpa [ce2Pres] using hr)
            rw [hgl, hgr]
            exact (tramNatEquiv Bool).symm.injective.eq_iff
          by_cases hc1 : cfg.mem 1 = 1
          · let e0 : UpdateEntry (tramFullSig 1 RamOps.empty Bool)
                (tramSvar.{0}.typeOf (Sum.inr (Sum.inr TRAMDynSym.status))) :=
              ⟨fun j ↦ Fin.elim0 j, GroundTerm.app (S := tramFullSig 1 RamOps.empty Bool)
                (Sum.inl (TRAMStaSym.statusConst Status.acc)) (fun j ↦ Fin.elim0 j)⟩
            have hsing : (ce2Pres (Sum.inr .status)).activeUpdates (tramMsta 1 RamOps.empty Bool)
                (tramConfigToState cfg) ha = {e0} := by
              rw [SemialgebraicPresentation.activeUpdates_eq_updates]
              change (if (ce2Pres (Sum.inr .status)).testVec (tramMsta 1 RamOps.empty Bool)
                (tramConfigToState cfg) ha ⟨0, Nat.zero_lt_one⟩ then {e0} else _) = {e0}
              rw [hbit]
              simp [hc1]
            have heq := (ce2Pres (Sum.inr .status)).eval_eq_const_of_activeUpdates_singleton rfl
              (tramMsta 1 RamOps.empty Bool) (tramConfigToState cfg) ha e0 hsing
            refine ⟨by rw [heq]; trivial, ?_⟩
            rw [part_get_of_eq_some _ heq]
            dsimp only
            funext x
            rw [eval_tramStatusTerm]
            simp [tramConfigToDyn, tramConfigToState, constDType_apply, hc1, e0, tramStatusTermVal,
              tramTermNF]
          · let e0 : UpdateEntry (tramFullSig 1 RamOps.empty Bool)
                (tramSvar.{0}.typeOf (Sum.inr (Sum.inr TRAMDynSym.status))) :=
              ⟨fun j ↦ Fin.elim0 j, GroundTerm.app (S := tramFullSig 1 RamOps.empty Bool)
                (Sum.inl (TRAMStaSym.statusConst Status.rej)) (fun j ↦ Fin.elim0 j)⟩
            have hsing : (ce2Pres (Sum.inr .status)).activeUpdates (tramMsta 1 RamOps.empty Bool)
                (tramConfigToState cfg) ha = {e0} := by
              rw [SemialgebraicPresentation.activeUpdates_eq_updates]
              change (if (ce2Pres (Sum.inr .status)).testVec (tramMsta 1 RamOps.empty Bool)
                (tramConfigToState cfg) ha ⟨0, Nat.zero_lt_one⟩ then _ else {e0}) = {e0}
              rw [hbit]
              simp [hc1]
            have heq := (ce2Pres (Sum.inr .status)).eval_eq_const_of_activeUpdates_singleton rfl
              (tramMsta 1 RamOps.empty Bool) (tramConfigToState cfg) ha e0 hsing
            refine ⟨by rw [heq]; trivial, ?_⟩
            rw [part_get_of_eq_some _ heq]
            dsimp only
            funext x
            rw [eval_tramStatusTerm]
            simp [tramConfigToDyn, tramConfigToState, constDType_apply, hc1, e0, tramStatusTermVal,
              tramTermNF]
    apply Part.ext'
    · simp [hgo', hev]
    · intro h1 h2
      exact part_get_of_eq_some h1.2 hev
  refine ⟨fun cfg hgo ↦ by rw [hstep cfg hgo]; trivial, fun k M hEq ↦ ?_⟩
  let cfg₁ : TRAMConfig Bool := ⟨Status.go, false, fun _ ↦ 1⟩
  let cfg₂ : TRAMConfig Bool := ⟨Status.go, false, fun _ ↦ 2⟩
  let next₁ : TRAMConfig Bool := ⟨Status.acc, false, fun _ ↦ 1⟩
  let next₂ : TRAMConfig Bool := ⟨Status.rej, false, fun _ ↦ 2⟩
  have hA₁ : tramCE2EMA.stepFun (tramConfigToState cfg₁) = Part.some (tramConfigToDyn next₁) := by
    simpa [cfg₁, next₁] using hstep cfg₁ rfl
  have hA₂ : tramCE2EMA.stepFun (tramConfigToState cfg₂) = Part.some (tramConfigToDyn next₂) := by
    simpa [cfg₂, next₂] using hstep cfg₂ rfl
  have hM₁ := (hEq cfg₁ next₁).mp hA₁
  have hM₂ := (hEq cfg₂ next₂).mp hA₂
  have hdom₁ : (M.step cfg₁).Dom := by rw [hM₁]; trivial
  have hdom₂ : (M.step cfg₂).Dom := by rw [hM₂]; trivial
  have hs₁ : M.nextStatus (literalLocalCfg 1 k cfg₁) = Status.acc := by
    have := congrArg TRAMConfig.status (part_get_of_eq_some hdom₁ hM₁)
    simpa [LiteralTRAM.step, next₁] using this
  have hs₂ : M.nextStatus (literalLocalCfg 1 k cfg₂) = Status.rej := by
    have := congrArg TRAMConfig.status (part_get_of_eq_some hdom₂ hM₂)
    simpa [LiteralTRAM.step, next₂] using this
  have hlc : literalLocalCfg 1 k cfg₁ = literalLocalCfg 1 k cfg₂ := by
    ext
    · rfl
    · rename_i idx
      cases idx with
      | inl p => simp [literalLocalCfg, literalTestVec, iterVal, cfg₁, cfg₂]
      | inr p => simp [literalLocalCfg, literalTestVec, iterVal, cfg₁, cfg₂]
  rw [hlc, hs₂] at hs₁
  exact Status.noConfusion hs₁

/-- Explicit literal `1`-TRAM (`k = 0`, `p = 0`) that accepts iff `c(1) = 0` and rejects
otherwise without modifying memory. -/
@[expose] def tramCE3Literal : LiteralTRAM 1 0 RamOps.empty Bool where
  initState := false
  acceptLocal := { lc | lc.2 (Sum.inl (⟨0, by decide⟩, ⟨0, by decide⟩)) = true }
  rejectLocal := { lc | lc.2 (Sum.inl (⟨0, by decide⟩, ⟨0, by decide⟩)) = false }
  disjoint_final := by
    rw [Set.disjoint_left]
    intro lc h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  delta := fun lc ↦ lc.1
  write := fun i j _ ↦ LiteralTerm.addrVal i j

/-- Involution on `ℕ` swapping `0` and `2` while fixing `1` and all `n ≥ 3`. -/
private def swap02 : ℕ ≃ ℕ where
  toFun := fun | 0 => 2 | 2 => 0 | x => x
  invFun := fun | 0 => 2 | 2 => 0 | x => x
  left_inv := by intro x; rcases x with _ | _ | _ | x <;> rfl
  right_inv := by intro x; rcases x with _ | _ | _ | x <;> rfl

/-- **Counterexample 3 to literal `thm:RAM` (forward fails via missing `0` constant)**:
With `n = 1, k = 0, p = 0`, `tramCE3Literal` is a clash-free total literal `1`-TRAM that
tests `c(1) = 0` (accepting `c ≡ 0` and rejecting `c ≡ 2`), whereas `def:C_RAM` provides only
the static constant `1` (no `0`), so the automorphism `0 ↔ 2` of `(ℕ, 1)` forces every
`A : TRAMEMA 1 RamOps.empty Bool` to agree in status on `c ≡ 0` and `c ≡ 2`. -/
theorem tram_forward_counterexample_zero_test :
    (∀ cfg : TRAMConfig Bool, cfg.status = Status.go → (tramCE3Literal.step cfg).Dom) ∧
    ∀ A : TRAMEMA 1 RamOps.empty Bool,
      ¬ (∀ cfg next : TRAMConfig Bool,
        A.stepFun (tramConfigToState cfg) = Part.some (tramConfigToDyn next) ↔
        tramCE3Literal.step cfg = Part.some next) := by
  refine ⟨fun cfg hgo ↦ ⟨hgo, fun i₁ i₂ j₁ j₂ _ ↦ ?_⟩, fun A hEq ↦ ?_⟩
  · rw [Fin.eq_zero i₁, Fin.eq_zero i₂, Fin.eq_zero j₁, Fin.eq_zero j₂]
  · let cfg₀ : TRAMConfig Bool := ⟨Status.go, false, fun _ ↦ 0⟩
    let cfg₂ : TRAMConfig Bool := ⟨Status.go, false, fun _ ↦ 2⟩
    let next₀ : TRAMConfig Bool := ⟨Status.acc, false, fun _ ↦ 0⟩
    let next₂ : TRAMConfig Bool := ⟨Status.rej, false, fun _ ↦ 2⟩
    have hM₀ : tramCE3Literal.step cfg₀ = Part.some next₀ := by
      have hdom : (tramCE3Literal.step cfg₀).Dom :=
        ⟨rfl, fun i₁ i₂ j₁ j₂ _ ↦ by
          rw [Fin.eq_zero i₁, Fin.eq_zero i₂, Fin.eq_zero j₁, Fin.eq_zero j₂]⟩
      apply Part.ext'
      · simpa using hdom
      · intro h1 h2
        ext a
        · simp [LiteralTRAM.step, LiteralTRAM.nextStatus, tramCE3Literal,
            literalLocalCfg, literalTestVec, iterVal, cfg₀, next₀]
        · rfl
        · by_cases ha : a = 1
          · subst ha
            simpa [LiteralTRAM.step, tramCE3Literal, LiteralTerm.eval, iterVal, iterAddr,
              cfg₀, next₀] using tramCE3Literal.nextMem_of_addressed cfg₀ hdom.2 0 0
          · have hno : ∀ (i : Fin 1) (j : Fin 1), iterAddr cfg₀.mem i j.val ≠ a := by
              intro i j
              rw [Fin.eq_zero i, Fin.eq_zero j]
              simp [iterAddr, Ne.symm ha]
            simpa [LiteralTRAM.step, cfg₀, next₀] using
              tramCE3Literal.nextMem_of_not_addressed cfg₀ a hno
    have hM₂ : tramCE3Literal.step cfg₂ = Part.some next₂ := by
      have hdom : (tramCE3Literal.step cfg₂).Dom :=
        ⟨rfl, fun i₁ i₂ j₁ j₂ _ ↦ by
          rw [Fin.eq_zero i₁, Fin.eq_zero i₂, Fin.eq_zero j₁, Fin.eq_zero j₂]⟩
      apply Part.ext'
      · simpa using hdom
      · intro h1 h2
        ext a
        · simp [LiteralTRAM.step, LiteralTRAM.nextStatus, tramCE3Literal,
            literalLocalCfg, literalTestVec, iterVal, cfg₂, next₂]
        · rfl
        · by_cases ha : a = 1
          · subst ha
            simpa [LiteralTRAM.step, tramCE3Literal, LiteralTerm.eval, iterVal, iterAddr,
              cfg₂, next₂] using tramCE3Literal.nextMem_of_addressed cfg₂ hdom.2 0 0
          · have hno : ∀ (i : Fin 1) (j : Fin 1), iterAddr cfg₂.mem i j.val ≠ a := by
              intro i j
              rw [Fin.eq_zero i, Fin.eq_zero j]
              simp [iterAddr, Ne.symm ha]
            simpa [LiteralTRAM.step, cfg₂, next₂] using
              tramCE3Literal.nextMem_of_not_addressed cfg₂ a hno
    have hA₀ := (hEq cfg₀ next₀).mpr hM₀
    have hA₂ := (hEq cfg₂ next₂).mpr hM₂
    have hconj : conjConfig swap02 cfg₀ = cfg₂ := by
      ext a <;> rfl
    rw [← hconj] at hA₂
    have hst := tramEMA_status_conjConfig A swap02
      (fun i ↦ by rw [Fin.eq_zero i]; rfl)
      (fun idx ↦ (show Fin 0 from idx).elim0)
      cfg₀ next₀ next₂ rfl hA₀ hA₂
    exact Status.noConfusion hst

end Papers.arxiv_1001_2160
