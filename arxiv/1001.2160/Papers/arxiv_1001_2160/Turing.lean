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
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
# EMA Representation Theorem for Window Turing Machines

This module formalizes Section 3 (`def:Turing`, `def:C_T`, `thm:TuringABRIDGED`, and the
static-`0` remark) and the Section 6 uniformly bounded nondeterminism extension for
`k`-window `n`-tape Turing machines from Serge Grigorieff and Pierre Valarcher,
*"Evolving MultiAlgebras unify all usual sequential computation models"* (`arXiv:1001.2160`).

## Main definitions

* `Papers.arxiv_1001_2160.WindowOffset`: the relative cell offset window `{-k, ..., k}`.
* `Papers.arxiv_1001_2160.WindowTM`: deterministic `k`-window `n`-tape Turing machine
  (`def:Turing`, with write codomain `Σ^{2k+1}` per tape as described in `main.tex:770-773`).
* `Papers.arxiv_1001_2160.PartialWindowTM`: partial deterministic `k`-window `n`-tape
  Turing machine (allowing stuck local configurations, matching partial semialgebraic functionals).
* `Papers.arxiv_1001_2160.TuringEMA`: the class `𝒞^{(n)}_{wT}` of EMAs (`def:C_T`).
* `Papers.arxiv_1001_2160.BoundedNondetTuringEMA`, `BoundedNondetWindowTM`: Section 6
  uniformly bounded nondeterministic extension.

## Main results

* `windowTM_to_turingEMA`: every deterministic `k`-window `n`-tape Turing machine is
  literally identical (via `turingConfigToState`) to a total-on-total-configurations EMA in
  `𝒞^{(n)}_{wT}`, preserving one-step transitions and runs (`thm:TuringABRIDGED`, forward).
* `turingEMA_to_windowTM`: every EMA in `𝒞^{(n)}_{wT}` whose functional is total on total
  configurations with `𝔰 = go` is literally identical to some deterministic `k`-window
  `n`-tape Turing machine (`thm:TuringABRIDGED`, converse).
* `partialWindowTM_to_turingEMA`, `turingEMA_to_partialWindowTM`: exact bidirectional
  representation for arbitrary (possibly partial) EMAs in `𝒞^{(n)}_{wT}`.
* `turingEMA_partial_counterexample`: exhibits a strictly partial EMA in `𝒞^{(n)}_{wT}`
  (stuck via Condition (c)) that cannot match any strictly total `WindowTM`.
* `turing_step_bijection`: exact bijection (`thm:main` instance) between total-on-total-configs
  `𝒞^{(n)}_{wT}` transition step functions and transition-equivalence classes of `WindowTM`s.
* `turing_with_zero_can_jump_to_zero`: formalization of the remark (`main.tex:997-1003`)
  that adding a static constant `0` allows head jumps to cell `0`.
* `boundedNondet_turing_forward`, `boundedNondet_turing_converse`: Section 6 extension.
-/

public section

namespace Papers.arxiv_1001_2160

universe u

/-! ### Window offsets and `k`-window `n`-tape Turing machines (`def:Turing`) -/

/-- Relative tape cell offsets in `{-k, ..., k}` (`def:Turing`). -/
abbrev WindowOffset (k : ℕ) : Type :=
  { d : ℤ // d ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) }

/-- The zero offset `0 ∈ {-k, ..., k}`. -/
@[simps, expose] def WindowOffset.zero (k : ℕ) : WindowOffset k :=
  ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- Construct a `WindowOffset k` from an integer `d` with `d.natAbs ≤ k`. -/
@[simps, expose] def WindowOffset.ofNatAbsLe {k : ℕ} (d : ℤ) (h : d.natAbs ≤ k) :
    WindowOffset k :=
  ⟨d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- A full configuration of an `n`-tape Turing machine (status, state, `n` head positions,
and `n` bi-infinite tapes). -/
@[ext]
structure WindowTMConfig (n : ℕ) (Q : Type u) (Γ : Type u) : Type u where
  /-- Current status `go`, `acc`, or `rej`. -/
  status : Status
  /-- Current control state `q ∈ Q`. -/
  state : Q
  /-- Current head positions `pos^{(1)}, ..., pos^{(n)} ∈ ℤ`. -/
  head : Fin n → ℤ
  /-- Current contents `c^{(1)}, ..., c^{(n)} : ℤ → Σ` of the `n` bi-infinite tapes. -/
  tape : Fin n → ℤ → Γ

/-- The local `k`-window configuration `(q, (c^{(i)}(pos^{(i)} + d))_{i, d})` scanned at `cfg`. -/
@[simps, expose] def WindowTMConfig.localCfg {n : ℕ} {Q Γ : Type u}
    (k : ℕ) (cfg : WindowTMConfig n Q Γ) : Q × (Fin n → WindowOffset k → Γ) :=
  (cfg.state, fun i d ↦ cfg.tape i (cfg.head i + d.val))

/-- Update tape `i` on the `k`-window centered at `pos` according to `w`. -/
@[expose] def updateWindowTape {k : ℕ} {Γ : Type u}
    (tape : ℤ → Γ) (pos : ℤ) (w : WindowOffset k → Γ) : ℤ → Γ :=
  fun z ↦
    if h : z - pos ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) then w ⟨z - pos, h⟩ else tape z

theorem updateWindowTape_of_mem {k : ℕ} {Γ : Type u} (tape : ℤ → Γ) (pos z : ℤ)
    (w : WindowOffset k → Γ) (h : z - pos ∈ Finset.Icc (-(k : ℤ)) (k : ℤ)) :
    updateWindowTape tape pos w z = w ⟨z - pos, h⟩ := by simp [updateWindowTape, h]

theorem updateWindowTape_of_notMem {k : ℕ} {Γ : Type u} (tape : ℤ → Γ) (pos z : ℤ)
    (w : WindowOffset k → Γ) (h : z - pos ∉ Finset.Icc (-(k : ℤ)) (k : ℤ)) :
    updateWindowTape tape pos w z = tape z := by simp [updateWindowTape, h]

/-- Apply a local transition `(s', q', w', m')` to a configuration `cfg`. -/
@[simps, expose] def applyWindowAction {n k : ℕ} {Q Γ : Type u}
    (cfg : WindowTMConfig n Q Γ)
    (s' : Status) (q' : Q)
    (w' : Fin n → WindowOffset k → Γ) (m' : Fin n → WindowOffset k) :
    WindowTMConfig n Q Γ where
  status := s'
  state := q'
  head := fun i ↦ cfg.head i + (m' i).val
  tape := fun i ↦ updateWindowTape (cfg.tape i) (cfg.head i) (w' i)

/-- Deterministic `k`-window `n`-tape (bi-infinite tapes) Turing machine (`def:Turing`). -/
@[ext]
structure WindowTM (n k : ℕ) (Q : Type u) (Γ : Type u) : Type u where
  /-- Initial control state `q_0 ∈ Q`. -/
  initState : Q
  /-- Accepting final local configurations `F^+ ⊆ Q × Σ^{n(2k+1)}`. -/
  acceptLocal : Set (Q × (Fin n → WindowOffset k → Γ))
  /-- Rejecting final local configurations `F^- ⊆ Q × Σ^{n(2k+1)}`. -/
  rejectLocal : Set (Q × (Fin n → WindowOffset k → Γ))
  /-- Disjointness of accepting and rejecting local configurations. -/
  disjoint_final : Disjoint acceptLocal rejectLocal
  /-- State transition function `δ : Q × Σ^{n(2k+1)} → Q`. -/
  delta : Q × (Fin n → WindowOffset k → Γ) → Q
  /-- Read/write function `ω_i : Q × Σ^{n(2k+1)} → Σ^{2k+1}` on tape `i`. -/
  write : Fin n → Q × (Fin n → WindowOffset k → Γ) → WindowOffset k → Γ
  /-- Head move function `μ_i : Q × Σ^{n(2k+1)} → {-k, ..., k}` on tape `i`. -/
  move : Fin n → Q × (Fin n → WindowOffset k → Γ) → WindowOffset k

/-- Next status determined by `F^+` and `F^-`. -/
@[expose] noncomputable def WindowTM.nextStatus {n k : ℕ} {Q Γ : Type u}
    (M : WindowTM n k Q Γ) (lc : Q × (Fin n → WindowOffset k → Γ)) : Status := by
  classical
  exact if lc ∈ M.acceptLocal then Status.acc
    else if lc ∈ M.rejectLocal then Status.rej
    else Status.go

theorem WindowTM.nextStatus_of_acc {n k : ℕ} {Q Γ : Type u} (M : WindowTM n k Q Γ) {lc}
    (h : lc ∈ M.acceptLocal) : M.nextStatus lc = Status.acc := by
  classical simp [WindowTM.nextStatus, h]

theorem WindowTM.nextStatus_of_rej {n k : ℕ} {Q Γ : Type u} (M : WindowTM n k Q Γ) {lc}
    (ha : lc ∉ M.acceptLocal) (hr : lc ∈ M.rejectLocal) : M.nextStatus lc = Status.rej := by
  classical simp [WindowTM.nextStatus, ha, hr]

theorem WindowTM.nextStatus_of_go {n k : ℕ} {Q Γ : Type u} (M : WindowTM n k Q Γ) {lc}
    (ha : lc ∉ M.acceptLocal) (hr : lc ∉ M.rejectLocal) : M.nextStatus lc = Status.go := by
  classical simp [WindowTM.nextStatus, ha, hr]

/-- Initial configuration of a `WindowTM` on initial tapes `initTape`. -/
@[expose] def WindowTM.initConfig {n k : ℕ} {Q Γ : Type u}
    (M : WindowTM n k Q Γ) (initTape : Fin n → ℤ → Γ) : WindowTMConfig n Q Γ where
  status := Status.go
  state := M.initState
  head := fun _ ↦ 0
  tape := initTape

/-- One-step partial transition of a deterministic `WindowTM` (defined iff `status = go`). -/
@[expose] noncomputable def WindowTM.step {n k : ℕ} {Q Γ : Type u}
    (M : WindowTM n k Q Γ) (cfg : WindowTMConfig n Q Γ) : Part (WindowTMConfig n Q Γ) :=
  if cfg.status = Status.go then
    let lc := cfg.localCfg k
    Part.some (applyWindowAction cfg (M.nextStatus lc) (M.delta lc)
      (fun i ↦ M.write i lc) (fun i ↦ M.move i lc))
  else Part.none

theorem WindowTM.step_of_go {n k : ℕ} {Q Γ : Type u} (M : WindowTM n k Q Γ)
    {cfg : WindowTMConfig n Q Γ} (h : cfg.status = Status.go) :
    M.step cfg = Part.some (applyWindowAction cfg (M.nextStatus (cfg.localCfg k))
      (M.delta (cfg.localCfg k)) (fun i ↦ M.write i (cfg.localCfg k))
      (fun i ↦ M.move i (cfg.localCfg k))) := by simp [WindowTM.step, h]

theorem WindowTM.step_of_ne_go {n k : ℕ} {Q Γ : Type u} (M : WindowTM n k Q Γ)
    {cfg : WindowTMConfig n Q Γ} (h : cfg.status ≠ Status.go) :
    M.step cfg = Part.none := by simp [WindowTM.step, h]

/-- Partial deterministic `k`-window `n`-tape Turing machine, allowing stuck local configurations
(`trans lc = none`), matching arbitrary partial semialgebraic functionals in `𝒞^{(n)}_{wT}`. -/
@[ext]
structure PartialWindowTM (n k : ℕ) (Q : Type u) (Γ : Type u) : Type u where
  /-- Initial control state `q_0 ∈ Q`. -/
  initState : Q
  /-- Partial local transition returning `(status', state', write', move')`, or `none` (stuck). -/
  trans : Q × (Fin n → WindowOffset k → Γ) →
    Option (Status × Q × (Fin n → WindowOffset k → Γ) × (Fin n → WindowOffset k))

/-- Embed a total `WindowTM` into `PartialWindowTM`. -/
@[expose] noncomputable def WindowTM.toPartial {n k : ℕ} {Q Γ : Type u}
    (M : WindowTM n k Q Γ) : PartialWindowTM n k Q Γ where
  initState := M.initState
  trans lc := some (M.nextStatus lc, M.delta lc, fun i ↦ M.write i lc, fun i ↦ M.move i lc)

/-- One-step partial transition of a `PartialWindowTM`. -/
@[expose] def PartialWindowTM.step {n k : ℕ} {Q Γ : Type u}
    (M : PartialWindowTM n k Q Γ) (cfg : WindowTMConfig n Q Γ) : Part (WindowTMConfig n Q Γ) :=
  if cfg.status = Status.go then
    match M.trans (cfg.localCfg k) with
    | none => Part.none
    | some (s', q', w', m') => Part.some (applyWindowAction cfg s' q' w' m')
  else Part.none

theorem PartialWindowTM.step_of_go {n k : ℕ} {Q Γ : Type u} (M : PartialWindowTM n k Q Γ)
    {cfg : WindowTMConfig n Q Γ} (h : cfg.status = Status.go) :
    M.step cfg = match M.trans (cfg.localCfg k) with
      | none => Part.none
      | some (s', q', w', m') => Part.some (applyWindowAction cfg s' q' w' m') := by
  simp [PartialWindowTM.step, h]

theorem PartialWindowTM.step_of_ne_go {n k : ℕ} {Q Γ : Type u} (M : PartialWindowTM n k Q Γ)
    {cfg : WindowTMConfig n Q Γ} (h : cfg.status ≠ Status.go) :
    M.step cfg = Part.none := by simp [PartialWindowTM.step, h]

theorem WindowTM.toPartial_step {n k : ℕ} {Q Γ : Type u}
    (M : WindowTM n k Q Γ) (cfg : WindowTMConfig n Q Γ) :
    M.toPartial.step cfg = M.step cfg := by
  simp only [PartialWindowTM.step, WindowTM.step, WindowTM.toPartial]

/-- Extract a total `WindowTM` from a `PartialWindowTM` whose `trans` is everywhere defined. -/
@[expose] def PartialWindowTM.toTotal {n k : ℕ} {Q Γ : Type u}
    (M : PartialWindowTM n k Q Γ) (htot : ∀ lc, (M.trans lc).isSome) : WindowTM n k Q Γ where
  initState := M.initState
  acceptLocal := { lc | ((M.trans lc).get (htot lc)).1 = Status.acc }
  rejectLocal := { lc | ((M.trans lc).get (htot lc)).1 = Status.rej }
  disjoint_final := by
    rw [Set.disjoint_left]
    intro lc h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    cases h2
  delta lc := ((M.trans lc).get (htot lc)).2.1
  write i lc := ((M.trans lc).get (htot lc)).2.2.1 i
  move i lc := ((M.trans lc).get (htot lc)).2.2.2 i

theorem PartialWindowTM.toTotal_step {n k : ℕ} {Q Γ : Type u}
    (M : PartialWindowTM n k Q Γ) (htot : ∀ lc, (M.trans lc).isSome)
    (cfg : WindowTMConfig n Q Γ) :
    (M.toTotal htot).step cfg = M.step cfg := by
  classical
  by_cases hgo : cfg.status = Status.go
  · simp only [WindowTM.step, PartialWindowTM.step, hgo, ↓reduceIte]
    generalize htr : M.trans (cfg.localCfg k) = r
    cases r with
    | none =>
      have := htot (cfg.localCfg k)
      rw [htr] at this
      simp at this
    | some act =>
      rcases act with ⟨s', q', w', m'⟩
      have hget : (M.trans (cfg.localCfg k)).get (htot (cfg.localCfg k)) = (s', q', w', m') := by
        simp [htr]
      have hns : (M.toTotal htot).nextStatus (cfg.localCfg k) = s' := by
        simp only [WindowTM.nextStatus, PartialWindowTM.toTotal, Set.mem_ofPred_eq, hget]
        cases s' <;> simp
      have hd : (M.toTotal htot).delta (cfg.localCfg k) = q' := by
        simp [PartialWindowTM.toTotal, hget]
      have hw : (fun i ↦ (M.toTotal htot).write i (cfg.localCfg k)) = w' := by
        funext i; simp [PartialWindowTM.toTotal, hget]
      have hm : (fun i ↦ (M.toTotal htot).move i (cfg.localCfg k)) = m' := by
        funext i; simp [PartialWindowTM.toTotal, hget]
      simp [hns, hd, hw, hm]
  · simp [WindowTM.step, PartialWindowTM.step, hgo]

/-- A run `(cfg_t)_{t ∈ I}` of a `PartialWindowTM` (or `WindowTM` via `toPartial`). -/
structure PartialWindowTM.IsRun {n k : ℕ} {Q Γ : Type u}
    (M : PartialWindowTM n k Q Γ) (I : Set ℕ)
    (cfg : ∀ t : ℕ, t ∈ I → WindowTMConfig n Q Γ) : Prop where
  /-- `0 ∈ I`. -/
  zero_mem : 0 ∈ I
  /-- Downward closure of `I`. -/
  down_closed : ∀ t, t + 1 ∈ I → t ∈ I
  /-- Initial status is `go`, initial state is `q_0`, initial heads are at `0`. -/
  init_status : (cfg 0 zero_mem).status = Status.go
  /-- Initial state matches `M.initState`. -/
  init_state : (cfg 0 zero_mem).state = M.initState
  /-- Initial head positions are all `0`. -/
  init_head : ∀ i, (cfg 0 zero_mem).head i = 0
  /-- Continuation criterion: `t + 1 ∈ I ↔ (M.step (cfg t)).Dom`. -/
  step_mem_iff : ∀ t (ht : t ∈ I), t + 1 ∈ I ↔ (M.step (cfg t ht)).Dom
  /-- Transition equation at every step `t + 1 ∈ I`. -/
  step_eq : ∀ t (ht1 : t + 1 ∈ I),
    cfg (t + 1) ht1 =
      (M.step (cfg t (down_closed t ht1))).get
        ((step_mem_iff t (down_closed t ht1)).mp ht1)

/-! ### The class `𝒞^{(n)}_{wT}` of EMAs (`def:C_T`) -/

/-- Tape sort index `ℤ^{(i)}` (`i ∈ Fin n`) among the `n + 3` sorts of `𝒞^{(n)}_{wT}`. -/
@[expose] def turingTapeSort (n : ℕ) (i : Fin n) : Fin (n + 3) :=
  ⟨i.val, by omega⟩

/-- State sort index `Q` among the `n + 3` sorts of `𝒞^{(n)}_{wT}`. -/
@[expose] def turingStateSort (n : ℕ) : Fin (n + 3) :=
  ⟨n, by omega⟩

/-- Alphabet sort index `Σ` among the `n + 3` sorts of `𝒞^{(n)}_{wT}`. -/
@[expose] def turingSymSort (n : ℕ) : Fin (n + 3) :=
  ⟨n + 1, by omega⟩

/-- Status sort index `𝔖` (the last sort) among the `n + 3` sorts of `𝒞^{(n)}_{wT}`. -/
@[expose] def turingStatusSort (n : ℕ) : Fin (n + 3) :=
  Fin.last (n + 2)

/-- Data multidomain `(ℤ^{(1)}, ..., ℤ^{(n)}, Q, Σ)` of `𝒞^{(n)}_{wT}` (`def:C_T` (1)). -/
@[expose] def turingDataDom (n : ℕ) (Q : Type u) (Γ : Type u) (i : Fin (n + 2)) : Type u :=
  if i.val < n then ULift.{u} ℤ
  else if i.val = n then Q
  else Γ

/-- Full `n + 3`-multidomain `(ℤ^{(1)}, ..., ℤ^{(n)}, Q, Σ, 𝔖)` of `𝒞^{(n)}_{wT}`. -/
abbrev turingDom (n : ℕ) (Q : Type u) (Γ : Type u) : Fin (n + 3) → Type u :=
  Fin.snoc (α := fun _ ↦ Type u) (turingDataDom n Q Γ) (ULift.{u} Status)

theorem turingDom_tape (n : ℕ) (Q Γ : Type u) (i : Fin n) :
    turingDom n Q Γ (turingTapeSort n i) = ULift.{u} ℤ := by
  have hlt : i.val < n + 2 := by omega
  have hcast : turingTapeSort n i = Fin.castSucc ⟨i.val, hlt⟩ := rfl
  rw [turingDom, hcast, Fin.snoc_castSucc]
  simp [turingDataDom, i.isLt]

theorem turingDom_state (n : ℕ) (Q Γ : Type u) :
    turingDom n Q Γ (turingStateSort n) = Q := by
  have hlt : n < n + 2 := by omega
  have hcast : turingStateSort n = Fin.castSucc ⟨n, hlt⟩ := rfl
  rw [turingDom, hcast, Fin.snoc_castSucc]
  simp [turingDataDom]

theorem turingDom_sym (n : ℕ) (Q Γ : Type u) :
    turingDom n Q Γ (turingSymSort n) = Γ := by
  have hlt : n + 1 < n + 2 := by omega
  have hcast : turingSymSort n = Fin.castSucc ⟨n + 1, hlt⟩ := rfl
  rw [turingDom, hcast, Fin.snoc_castSucc]
  simp [turingDataDom]

theorem turingDom_status (n : ℕ) (Q Γ : Type u) :
    turingDom n Q Γ (turingStatusSort n) = ULift.{u} Status := by
  rw [turingDom, turingStatusSort, Fin.snoc_last]

/-- Equivalence identifying sort `ℤ^{(i)}` of `turingDom` with `ℤ`. -/
@[expose] def turingTapeEquiv (n : ℕ) (Q Γ : Type u) (i : Fin n) :
    turingDom n Q Γ (turingTapeSort n i) ≃ ℤ :=
  (Equiv.cast (turingDom_tape n Q Γ i)).trans Equiv.ulift

/-- Equivalence identifying sort `Q` of `turingDom` with `Q`. -/
@[expose] def turingStateEquiv (n : ℕ) (Q Γ : Type u) :
    turingDom n Q Γ (turingStateSort n) ≃ Q :=
  Equiv.cast (turingDom_state n Q Γ)

/-- Equivalence identifying sort `Σ` of `turingDom` with `Σ`. -/
@[expose] def turingSymEquiv (n : ℕ) (Q Γ : Type u) :
    turingDom n Q Γ (turingSymSort n) ≃ Γ :=
  Equiv.cast (turingDom_sym n Q Γ)

/-- Equivalence identifying sort `𝔖` of `turingDom` with `Status`. -/
@[expose] def turingStatusEquiv (n : ℕ) (Q Γ : Type u) :
    turingDom n Q Γ (turingStatusSort n) ≃ Status :=
  (Equiv.cast (turingDom_status n Q Γ)).trans Equiv.ulift

/-- Static signature symbols `S_sta` of `𝒞^{(n)}_{wT}` (`def:C_T` (2)). -/
inductive TuringStaSym (n : ℕ) (Q : Type u) (Γ : Type u) : Type u
  | stateConst (q : Q)
  | symConst (a : Γ)
  | statusConst (s : Status)
  | succ (i : Fin n)
  | pred (i : Fin n)
  deriving DecidableEq

/-- `Fintype` instance for `TuringStaSym`. -/
instance instFintypeTuringStaSym {n : ℕ} {Q Γ : Type u} [Fintype Q] [Fintype Γ] :
    Fintype (TuringStaSym n Q Γ) :=
  Fintype.ofEquiv (Q ⊕ Γ ⊕ Status ⊕ Fin n ⊕ Fin n)
    { toFun
        | .inl q => .stateConst q
        | .inr (.inl a) => .symConst a
        | .inr (.inr (.inl s)) => .statusConst s
        | .inr (.inr (.inr (.inl i))) => .succ i
        | .inr (.inr (.inr (.inr i))) => .pred i
      invFun
        | .stateConst q => .inl q
        | .symConst a => .inr (.inl a)
        | .statusConst s => .inr (.inr (.inl s))
        | .succ i => .inr (.inr (.inr (.inl i)))
        | .pred i => .inr (.inr (.inr (.inr i)))
      left_inv := by rintro (q | a | s | i | i) <;> rfl
      right_inv := by rintro (q | a | s | i | i) <;> rfl }

/-- Static signature `S_sta` of `𝒞^{(n)}_{wT}` (`def:C_T` (2)). -/
abbrev turingSsta (n : ℕ) (Q Γ : Type u) : TypedSignature.{u} (n + 3) where
  Sym := TuringStaSym n Q Γ
  typeOf
    | .stateConst _ => SortType.const (turingStateSort n)
    | .symConst _ => SortType.const (turingSymSort n)
    | .statusConst _ => SortType.const (turingStatusSort n)
    | .succ i => SortType.unary (turingTapeSort n i) (turingTapeSort n i)
    | .pred i => SortType.unary (turingTapeSort n i) (turingTapeSort n i)

/-- Empty static-input signature `S_sta^input` of `𝒞^{(n)}_{wT}` (`def:C_T` (3)). -/
abbrev turingSstaIn (n : ℕ) : TypedSignature.{u} (n + 3) where
  Sym := PEmpty
  typeOf := PEmpty.elim

/-- Dynamic non-input signature symbols `S_dyn` of `𝒞^{(n)}_{wT}` (`def:C_T` (4)). -/
inductive TuringDynSym (n : ℕ) : Type u
  | pos (i : Fin n)
  | state
  | status
  deriving DecidableEq

/-- `Fintype` instance for `TuringDynSym`. -/
instance instFintypeTuringDynSym {n : ℕ} : Fintype (TuringDynSym.{u} n) :=
  Fintype.ofEquiv (Fin n ⊕ Unit ⊕ Unit)
    { toFun
        | .inl i => .pos i
        | .inr (.inl ()) => .state
        | .inr (.inr ()) => .status
      invFun
        | .pos i => .inl i
        | .state => .inr (.inl ())
        | .status => .inr (.inr ())
      left_inv := by rintro (i | ⟨⟩ | ⟨⟩) <;> rfl
      right_inv := by rintro (i | _ | _) <;> rfl }

/-- Dynamic non-input signature `S_dyn` of `𝒞^{(n)}_{wT}` (`def:C_T` (4)). -/
abbrev turingSdyn (n : ℕ) : TypedSignature.{u} (n + 3) where
  Sym := TuringDynSym.{u} n
  typeOf
    | .pos i => SortType.const (turingTapeSort n i)
    | .state => SortType.const (turingStateSort n)
    | .status => SortType.const (turingStatusSort n)

/-- Dynamic input signature symbols `S_dyn^input` of `𝒞^{(n)}_{wT}` (`def:C_T` (5)). -/
inductive TuringDynInSym (n : ℕ) : Type u
  | cell (i : Fin n)
  deriving DecidableEq

/-- `Fintype` instance for `TuringDynInSym`. -/
instance instFintypeTuringDynInSym {n : ℕ} : Fintype (TuringDynInSym.{u} n) :=
  Fintype.ofEquiv (Fin n)
    { toFun := .cell
      invFun := fun | .cell i => i
      left_inv := fun _ ↦ rfl
      right_inv := fun | .cell _ => rfl }

/-- Dynamic input signature `S_dyn^input` of `𝒞^{(n)}_{wT}` (`def:C_T` (5)). -/
abbrev turingSdynIn (n : ℕ) : TypedSignature.{u} (n + 3) where
  Sym := TuringDynInSym.{u} n
  typeOf
    | .cell i => SortType.unary (turingTapeSort n i) (turingSymSort n)

/-- Combined dynamic signature `S_dyn^input ∪ S_dyn` of `𝒞^{(n)}_{wT}`. -/
abbrev turingSdynAll (n : ℕ) : TypedSignature.{u} (n + 3) :=
  (turingSdynIn.{u} n).disjUnion (turingSdyn.{u} n)

/-- Combined non-static signature `S_sta^input ∪ S_dyn^input ∪ S_dyn` of `𝒞^{(n)}_{wT}`. -/
abbrev turingSvar (n : ℕ) : TypedSignature.{u} (n + 3) :=
  (turingSstaIn.{u} n).disjUnion (turingSdynAll.{u} n)

/-- Full signature `S` of `𝒞^{(n)}_{wT}`. -/
abbrev turingFullSig (n : ℕ) (Q Γ : Type u) : TypedSignature.{u} (n + 3) :=
  (turingSsta n Q Γ).disjUnion (turingSvar.{u} n)

/-- Static multialgebra `M_sta` of `𝒞^{(n)}_{wT}` (`def:C_T` (2)). -/
@[expose] def turingMsta (n : ℕ) (Q Γ : Type u) :
    MultiAlgebra (turingDom n Q Γ) (turingSsta n Q Γ) where
  interp
    | .stateConst q => constDType ((turingStateEquiv n Q Γ).symm q)
    | .symConst a => constDType ((turingSymEquiv n Q Γ).symm a)
    | .statusConst s => constDType ((turingStatusEquiv n Q Γ).symm s)
    | .succ i => fun x ↦ Part.some ((turingTapeEquiv n Q Γ i).symm
        (turingTapeEquiv n Q Γ i (x 0) + 1))
    | .pred i => fun x ↦ Part.some ((turingTapeEquiv n Q Γ i).symm
        (turingTapeEquiv n Q Γ i (x 0) - 1))

/-- Initial dynamic assignment `M_ini` of `𝒞^{(n)}_{wT}` (`def:C_T` (4)):
`pos^{(i)} = 0`, `q = q_0`, `𝔰 = go`. -/
@[expose] def turingMini (n : ℕ) {Q Γ : Type u} (q₀ : Q) :
    Assignment (turingDom n Q Γ) (turingSdyn.{u} n)
  | .pos i => constDType ((turingTapeEquiv n Q Γ i).symm 0)
  | .state => constDType ((turingStateEquiv n Q Γ).symm q₀)
  | .status => constDType ((turingStatusEquiv n Q Γ).symm Status.go)

@[simp] theorem turingMini_pos (n : ℕ) {Q Γ : Type u} (q₀ : Q) (i : Fin n) :
    turingMini (Γ := Γ) n q₀ (.pos i) = constDType ((turingTapeEquiv n Q Γ i).symm 0) := rfl

@[simp] theorem turingMini_state (n : ℕ) {Q Γ : Type u} (q₀ : Q) :
    turingMini (Γ := Γ) n q₀ .state = constDType ((turingStateEquiv n Q Γ).symm q₀) := rfl

@[simp] theorem turingMini_status (n : ℕ) {Q Γ : Type u} (q₀ : Q) :
    turingMini (Γ := Γ) n q₀ .status = constDType ((turingStatusEquiv n Q Γ).symm Status.go) := rfl

/-- Convert a `WindowTMConfig` into the corresponding total EMA state in `𝒞^{(n)}_{wT}`. -/
@[expose] def turingConfigToState {n : ℕ} {Q Γ : Type u}
    (cfg : WindowTMConfig n Q Γ) : Assignment (turingDom n Q Γ) (turingSvar.{u} n)
  | .inl φ => PEmpty.elim φ
  | .inr (.inl (.cell i)) => fun x ↦
      Part.some ((turingSymEquiv n Q Γ).symm (cfg.tape i (turingTapeEquiv n Q Γ i (x 0))))
  | .inr (.inr (.pos i)) => constDType ((turingTapeEquiv n Q Γ i).symm (cfg.head i))
  | .inr (.inr .state) => constDType ((turingStateEquiv n Q Γ).symm cfg.state)
  | .inr (.inr .status) => constDType ((turingStatusEquiv n Q Γ).symm cfg.status)

@[simp] theorem turingConfigToState_cell {n : ℕ} {Q Γ : Type u} (cfg : WindowTMConfig n Q Γ)
    (i : Fin n) (x) :
    turingConfigToState cfg (Sum.inr (Sum.inl (.cell i))) x =
      Part.some ((turingSymEquiv n Q Γ).symm (cfg.tape i (turingTapeEquiv n Q Γ i (x 0)))) := rfl

@[simp] theorem turingConfigToState_pos {n : ℕ} {Q Γ : Type u} (cfg : WindowTMConfig n Q Γ)
    (i : Fin n) (x) : turingConfigToState cfg (Sum.inr (Sum.inr (.pos i))) x =
      Part.some ((turingTapeEquiv n Q Γ i).symm (cfg.head i)) := rfl

@[simp] theorem turingConfigToState_state {n : ℕ} {Q Γ : Type u} (cfg : WindowTMConfig n Q Γ) (x) :
    turingConfigToState cfg (Sum.inr (Sum.inr .state)) x =
      Part.some ((turingStateEquiv n Q Γ).symm cfg.state) := rfl

@[simp] theorem turingConfigToState_status {n : ℕ} {Q Γ : Type u} (cfg : WindowTMConfig n Q Γ) (x) :
    turingConfigToState cfg (Sum.inr (Sum.inr .status)) x =
      Part.some ((turingStatusEquiv n Q Γ).symm cfg.status) := rfl

/-- Dynamic-only assignment corresponding to `cfg`. -/
@[expose] def turingConfigToDyn {n : ℕ} {Q Γ : Type u}
    (cfg : WindowTMConfig n Q Γ) : Assignment (turingDom n Q Γ) (turingSdynAll.{u} n) :=
  fun φ ↦ turingConfigToState cfg (Sum.inr φ)

theorem turingConfigToState_injective {n : ℕ} {Q Γ : Type u} :
    Function.Injective (turingConfigToState (n := n) (Q := Q) (Γ := Γ)) := by
  intro c₁ c₂ h
  ext i z
  · have hs := congrFun (congrFun h (Sum.inr (Sum.inr .status))) nilArg
    exact (turingStatusEquiv n Q Γ).symm.injective (Part.some_injective hs)
  · have hq := congrFun (congrFun h (Sum.inr (Sum.inr .state))) nilArg
    exact (turingStateEquiv n Q Γ).symm.injective (Part.some_injective hq)
  · have hp := congrFun (congrFun h (Sum.inr (Sum.inr (.pos i)))) nilArg
    exact (turingTapeEquiv n Q Γ i).symm.injective (Part.some_injective hp)
  · have hc := congrFun (congrFun h (Sum.inr (Sum.inl (.cell i))))
      (fun _ ↦ (turingTapeEquiv n Q Γ i).symm z)
    simp only [turingConfigToState, Equiv.apply_symm_apply] at hc
    exact (turingSymEquiv n Q Γ).symm.injective (Part.some_injective hc)

theorem turingConfigToDyn_injective {n : ℕ} {Q Γ : Type u} :
    Function.Injective (turingConfigToDyn (n := n) (Q := Q) (Γ := Γ)) := by
  intro c₁ c₂ h
  apply turingConfigToState_injective
  funext φ
  cases φ with
  | inl ψ => exact PEmpty.elim ψ
  | inr ψ => exact congrFun h ψ

private theorem castStatusPart_turingStatusEquiv {n : ℕ} {Q Γ : Type u} (s : Status) :
    castStatusPart (dataDom := turingDataDom n Q Γ)
      (Part.some ((turingStatusEquiv n Q Γ).symm s)) = Part.some (ULift.up s) := by
  exact eqRec_part_some_equivCast_symm
    (Fin.snoc_last (α := fun _ ↦ Type u) (ULift.{u} Status) (turingDataDom n Q Γ))
    (ULift.up s)

theorem getStatusVal_turingConfigToState {n : ℕ} {Q Γ : Type u} (cfg : WindowTMConfig n Q Γ) :
    getStatusVal (dataDom := turingDataDom n Q Γ)
      (SstaIn := turingSstaIn n) (SdynAll := turingSdynAll n)
      (Sum.inr TuringDynSym.status) rfl (turingConfigToState cfg) =
      Part.some (ULift.up cfg.status) :=
  castStatusPart_turingStatusEquiv (n := n) (Q := Q) (Γ := Γ) cfg.status

/-- An EMA in the class `𝒞^{(n)}_{wT}` (`def:C_T`). -/
structure TuringEMA (n : ℕ) (Q : Type u) (Γ : Type u)
    [Fintype Q] [Fintype Γ] [Nonempty Γ] : Type (u + 1) where
  /-- Initial control state `q_0 ∈ Q` (`def:C_T` (4)). -/
  initState : Q
  /-- Transition partial functional `Φ` of the EMA. -/
  stepFun : Assignment (turingDom n Q Γ) (turingSvar.{u} n) →.
    Assignment (turingDom n Q Γ) (turingSdynAll.{u} n)
  /-- `Φ` is only defined when `𝔰 = go`. -/
  stepFun_dom_status : ∀ F, (stepFun F).Dom →
    getStatusVal (dataDom := turingDataDom n Q Γ)
      (SstaIn := turingSstaIn n) (SdynAll := turingSdynAll n)
      (Sum.inr TuringDynSym.status) rfl F = Part.some (ULift.up Status.go)
  /-- `Φ` is `(S, M_sta)`-semialgebraic on states with `𝔰 = go`. -/
  stepFun_semialgebraic :
    IsSemialgebraicOn (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl)
      (fun F ↦ getStatusVal (dataDom := turingDataDom n Q Γ)
        (SstaIn := turingSstaIn n) (SdynAll := turingSdynAll n)
        (Sum.inr TuringDynSym.status) rfl F = Part.some (ULift.up Status.go))
      stepFun

theorem turingDataDom_nonempty {n : ℕ} {Q Γ : Type u} [Nonempty Γ] (q₀ : Q)
    (i : Fin (n + 2)) : Nonempty (turingDataDom n Q Γ i) := by
  unfold turingDataDom; split_ifs
  · exact ⟨ULift.up 0⟩
  · exact ⟨q₀⟩
  · assumption

/-- Forgetful map realizing every `A : TuringEMA` as a `DetEMA` (`def:C_T`). -/
@[expose] def TuringEMA.toDetEMA {n : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ] [Nonempty Γ]
    (A : TuringEMA n Q Γ) : DetEMA.{u, u} where
  numDataSorts := n + 2
  dataDom := turingDataDom n Q Γ
  dataNonempty := turingDataDom_nonempty A.initState
  Ssta := turingSsta n Q Γ
  SstaIn := turingSstaIn n
  SdynIn := turingSdynIn n
  Sdyn := turingSdyn n
  finSsta := inferInstance
  finSstaIn := inferInstanceAs (Fintype PEmpty)
  finSdynIn := inferInstance
  finSdyn := inferInstance
  statusSym := Sum.inr TuringDynSym.status
  statusSym_type := rfl
  Msta := turingMsta n Q Γ
  Mini := turingMini n A.initState
  stepFun := A.stepFun
  stepFun_dom_status := A.stepFun_dom_status
  stepFun_semialgebraic := A.stepFun_semialgebraic

@[simp] theorem TuringEMA.toDetEMA_Mini {n : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ] [Nonempty Γ] (A : TuringEMA n Q Γ) :
    A.toDetEMA.Mini = turingMini n A.initState := rfl

theorem TuringEMA.toDetEMA_step_eq {n : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ] [Nonempty Γ] (A : TuringEMA n Q Γ) (F) :
    A.toDetEMA.step F = (A.stepFun F).map fun Fdyn' ↦
      A.toDetEMA.mkState (fun φ ↦ F (Sum.inl φ)) Fdyn' := rfl

/-! ### Ground-term normal forms in `𝒞^{(n)}_{wT}` (`main.tex:920-970`) -/

/-- Exact integer offset of a ground term of tape sort `ℤ^{(i)}` relative to `pos^{(i)}`. -/
@[expose] def turingTapeTermOffset {n : ℕ} {Q Γ : Type u} :
    ∀ {ℓ : Fin (n + 3)}, GroundTerm (turingFullSig n Q Γ) ℓ → ℤ
  | _, .app φ args =>
    match φ with
    | Sum.inl (TuringStaSym.succ _) => turingTapeTermOffset (args 0) + 1
    | Sum.inl (TuringStaSym.pred _) => turingTapeTermOffset (args 0) - 1
    | Sum.inl (TuringStaSym.stateConst _) => 0
    | Sum.inl (TuringStaSym.symConst _) => 0
    | Sum.inl (TuringStaSym.statusConst _) => 0
    | Sum.inr _ => 0

/-- Normal form of a ground term of sort `Q`: either `q` (`none`) or a static `q_a` (`some q_a`). -/
@[expose] def turingStateTermNF {n : ℕ} {Q Γ : Type u} :
    ∀ {ℓ : Fin (n + 3)}, GroundTerm (turingFullSig n Q Γ) ℓ → Option Q
  | _, .app φ _ =>
    match φ with
    | Sum.inl (TuringStaSym.stateConst q) => some q
    | _ => none

/-- Normal form of a ground term of sort `𝔖`: either `𝔰` (`none`) or a static status. -/
@[expose] def turingStatusTermNF {n : ℕ} {Q Γ : Type u} :
    ∀ {ℓ : Fin (n + 3)}, GroundTerm (turingFullSig n Q Γ) ℓ → Option Status
  | _, .app φ _ =>
    match φ with
    | Sum.inl (TuringStaSym.statusConst s) => some s
    | _ => none

/-- Normal form of a ground term of sort `Σ`: either a static constant `σ_a` (`inl a`),
or `c^{(i)}(pos^{(i)} + d)` (`inr (i, d)`). -/
@[expose] noncomputable def turingSymTermNF {n : ℕ} {Q Γ : Type u} [Nonempty Γ] :
    ∀ {ℓ : Fin (n + 3)}, GroundTerm (turingFullSig n Q Γ) ℓ → Γ ⊕ (Fin n × ℤ)
  | _, .app φ args =>
    match φ with
    | Sum.inl (TuringStaSym.symConst a) => Sum.inl a
    | Sum.inr (Sum.inr (Sum.inl (TuringDynInSym.cell i))) =>
        Sum.inr (i, turingTapeTermOffset (args 0))
    | _ => Sum.inl (Classical.arbitrary Γ)

/-- Window radius required by any ground term in `turingFullSig`. -/
@[expose] def turingTermRadius {n : ℕ} {Q Γ : Type u} :
    ∀ {ℓ : Fin (n + 3)}, GroundTerm (turingFullSig n Q Γ) ℓ → ℕ
  | _, .app φ args =>
    match φ with
    | Sum.inl (TuringStaSym.succ _) => (turingTapeTermOffset (args 0) + 1).natAbs
    | Sum.inl (TuringStaSym.pred _) => (turingTapeTermOffset (args 0) - 1).natAbs
    | Sum.inr (Sum.inr (Sum.inl (TuringDynInSym.cell _))) =>
        (turingTapeTermOffset (args 0)).natAbs
    | _ => 0

private theorem turingTapeSort_ne_state {n : ℕ} (i : Fin n) :
    turingTapeSort n i ≠ turingStateSort n := by
  intro h; have := congrArg Fin.val h; simp [turingTapeSort, turingStateSort] at this; omega

private theorem turingTapeSort_ne_sym {n : ℕ} (i : Fin n) :
    turingTapeSort n i ≠ turingSymSort n := by
  intro h; have := congrArg Fin.val h; simp [turingTapeSort, turingSymSort] at this; omega

private theorem turingTapeSort_ne_status {n : ℕ} (i : Fin n) :
    turingTapeSort n i ≠ turingStatusSort n := by
  intro h; have := congrArg Fin.val h; simp [turingTapeSort, turingStatusSort] at this; omega

private theorem turingStateSort_ne_sym (n : ℕ) :
    turingStateSort n ≠ turingSymSort n := by
  intro h; have := congrArg Fin.val h; simp [turingStateSort, turingSymSort] at this

private theorem turingStateSort_ne_status (n : ℕ) :
    turingStateSort n ≠ turingStatusSort n := by
  intro h; have := congrArg Fin.val h; simp [turingStateSort, turingStatusSort] at this

private theorem turingSymSort_ne_status (n : ℕ) :
    turingSymSort n ≠ turingStatusSort n := by
  intro h; have := congrArg Fin.val h; simp [turingSymSort, turingStatusSort] at this

private theorem turingTapeSort_inj {n : ℕ} {i j : Fin n}
    (h : turingTapeSort n i = turingTapeSort n j) : i = j := by
  apply Fin.ext
  have := congrArg Fin.val h
  simpa [turingTapeSort] using this

/-- Every ground term of sort `ℤ^{(i)}` evaluates on a total configuration `cfg` to
`pos^{(i)} + offset` (`main.tex:920-922`). -/
theorem eval_turingTapeTerm {n : ℕ} {Q Γ : Type u}
    (cfg : WindowTMConfig n Q Γ) :
    ∀ {ℓ : Fin (n + 3)} (t : GroundTerm (turingFullSig n Q Γ) ℓ) (i : Fin n)
      (hℓ : ℓ = turingTapeSort n i),
      GroundTerm.eval ((turingMsta n Q Γ).expand (turingConfigToState cfg)) t =
        Part.some (hℓ ▸ (turingTapeEquiv n Q Γ i).symm (cfg.head i + turingTapeTermOffset t)) := by
  intro ℓ t
  induction t with
  | app φ args ih =>
    intro i hℓ
    rcases φ with (φ | φ)
    · cases φ with
      | stateConst q => exact False.elim ((turingTapeSort_ne_state i).symm hℓ)
      | symConst a => exact False.elim ((turingTapeSort_ne_sym i).symm hℓ)
      | statusConst s => exact False.elim ((turingTapeSort_ne_status i).symm hℓ)
      | succ j =>
        have hji : j = i := turingTapeSort_inj hℓ
        subst hji
        have harg := ih 0 j rfl
        rw [GroundTerm.eval_expand_inl_of_eq_some _ _ _ _ (fun _ ↦ (turingTapeEquiv n Q Γ j).symm
          (cfg.head j + turingTapeTermOffset (args 0))) (fun idx ↦ by
            rw [Fin.eq_zero idx]; exact harg)]
        simp [turingMsta, turingTapeTermOffset, add_assoc]
      | pred j =>
        have hji : j = i := turingTapeSort_inj hℓ
        subst hji
        have harg := ih 0 j rfl
        rw [GroundTerm.eval_expand_inl_of_eq_some _ _ _ _ (fun _ ↦ (turingTapeEquiv n Q Γ j).symm
          (cfg.head j + turingTapeTermOffset (args 0))) (fun idx ↦ by
            rw [Fin.eq_zero idx]; exact harg)]
        simp [turingMsta, turingTapeTermOffset, sub_eq_add_neg, add_assoc]
    · rcases φ with (φ | φ)
      · exact PEmpty.elim φ
      · rcases φ with (φ | φ)
        · cases φ with
          | cell j => exact False.elim ((turingTapeSort_ne_sym i).symm hℓ)
        · cases φ with
          | pos j =>
            have hji : j = i := turingTapeSort_inj hℓ
            subst hji
            rw [GroundTerm.eval_expand_inr_of_eq_some _ _ _ _ nilArg (fun idx ↦ Fin.elim0 idx)]
            simp [turingConfigToState, constDType_apply, turingTapeTermOffset]
          | state => exact False.elim ((turingTapeSort_ne_state i).symm hℓ)
          | status => exact False.elim ((turingTapeSort_ne_status i).symm hℓ)

/-- Every ground term of sort `Q` evaluates to either `cfg.state` or a static constant `q_a`
(`main.tex:947-948`). -/
theorem eval_turingStateTerm {n : ℕ} {Q Γ : Type u}
    (cfg : WindowTMConfig n Q Γ) {ℓ : Fin (n + 3)}
    (t : GroundTerm (turingFullSig n Q Γ) ℓ) (hℓ : ℓ = turingStateSort n) :
    GroundTerm.eval ((turingMsta n Q Γ).expand (turingConfigToState cfg)) t =
      Part.some (hℓ ▸ (turingStateEquiv n Q Γ).symm
        ((turingStateTermNF t).getD cfg.state)) := by
  cases t with
  | app φ args =>
    rcases φ with (φ | φ)
    · cases φ with
      | stateConst q =>
        rw [GroundTerm.eval_expand_inl_of_eq_some _ _ _ _ nilArg (fun idx ↦ Fin.elim0 idx)]
        simp [turingMsta, constDType_apply, turingStateTermNF]
      | symConst a => exact False.elim ((turingStateSort_ne_sym n).symm hℓ)
      | statusConst s => exact False.elim ((turingStateSort_ne_status n).symm hℓ)
      | succ j => exact False.elim (turingTapeSort_ne_state j hℓ)
      | pred j => exact False.elim (turingTapeSort_ne_state j hℓ)
    · rcases φ with (φ | φ)
      · exact PEmpty.elim φ
      · rcases φ with (φ | φ)
        · cases φ with
          | cell j => exact False.elim ((turingStateSort_ne_sym n).symm hℓ)
        · cases φ with
          | pos j => exact False.elim (turingTapeSort_ne_state j hℓ)
          | state =>
            rw [GroundTerm.eval_expand_inr_of_eq_some _ _ _ _ nilArg (fun idx ↦ Fin.elim0 idx)]
            simp [turingConfigToState, constDType_apply, turingStateTermNF]
          | status => exact False.elim ((turingStateSort_ne_status n).symm hℓ)

/-- Every ground term of sort `𝔖` evaluates to either `cfg.status` or a static status constant
(`main.tex:938-939`). -/
theorem eval_turingStatusTerm {n : ℕ} {Q Γ : Type u}
    (cfg : WindowTMConfig n Q Γ) {ℓ : Fin (n + 3)}
    (t : GroundTerm (turingFullSig n Q Γ) ℓ) (hℓ : ℓ = turingStatusSort n) :
    GroundTerm.eval ((turingMsta n Q Γ).expand (turingConfigToState cfg)) t =
      Part.some (hℓ ▸ (turingStatusEquiv n Q Γ).symm
        ((turingStatusTermNF t).getD cfg.status)) := by
  cases t with
  | app φ args =>
    rcases φ with (φ | φ)
    · cases φ with
      | stateConst q => exact False.elim (turingStateSort_ne_status n hℓ)
      | symConst a => exact False.elim (turingSymSort_ne_status n hℓ)
      | statusConst s =>
        rw [GroundTerm.eval_expand_inl_of_eq_some _ _ _ _ nilArg (fun idx ↦ Fin.elim0 idx)]
        simp [turingMsta, constDType_apply, turingStatusTermNF]
      | succ j => exact False.elim (turingTapeSort_ne_status j hℓ)
      | pred j => exact False.elim (turingTapeSort_ne_status j hℓ)
    · rcases φ with (φ | φ)
      · exact PEmpty.elim φ
      · rcases φ with (φ | φ)
        · cases φ with
          | cell j => exact False.elim (turingSymSort_ne_status n hℓ)
        · cases φ with
          | pos j => exact False.elim (turingTapeSort_ne_status j hℓ)
          | state => exact False.elim (turingStateSort_ne_status n hℓ)
          | status =>
            rw [GroundTerm.eval_expand_inr_of_eq_some _ _ _ _ nilArg (fun idx ↦ Fin.elim0 idx)]
            simp [turingConfigToState, constDType_apply, turingStatusTermNF]

/-- Every ground term of sort `Σ` evaluates to either a static constant `σ_a` or
`c^{(i)}(pos^{(i)} + d)` (`main.tex:954-960`). -/
theorem eval_turingSymTerm {n : ℕ} {Q Γ : Type u} [Nonempty Γ]
    (cfg : WindowTMConfig n Q Γ) {ℓ : Fin (n + 3)}
    (t : GroundTerm (turingFullSig n Q Γ) ℓ) (hℓ : ℓ = turingSymSort n) :
    GroundTerm.eval ((turingMsta n Q Γ).expand (turingConfigToState cfg)) t =
      Part.some (hℓ ▸ (turingSymEquiv n Q Γ).symm
        (match turingSymTermNF t with
         | .inl a => a
         | .inr (i, d) => cfg.tape i (cfg.head i + d))) := by
  cases t with
  | app φ args =>
    rcases φ with (φ | φ)
    · cases φ with
      | stateConst q => exact False.elim (turingStateSort_ne_sym n hℓ)
      | symConst a =>
        rw [GroundTerm.eval_expand_inl_of_eq_some _ _ _ _ nilArg (fun idx ↦ Fin.elim0 idx)]
        simp [turingMsta, constDType_apply, turingSymTermNF]
      | statusConst s => exact False.elim ((turingSymSort_ne_status n).symm hℓ)
      | succ j => exact False.elim (turingTapeSort_ne_sym j hℓ)
      | pred j => exact False.elim (turingTapeSort_ne_sym j hℓ)
    · rcases φ with (φ | φ)
      · exact PEmpty.elim φ
      · rcases φ with (φ | φ)
        · cases φ with
          | cell j =>
            have harg := eval_turingTapeTerm cfg (args 0) j rfl
            rw [GroundTerm.eval_expand_inr_of_eq_some _ _ _ _
              (fun _ ↦ (turingTapeEquiv n Q Γ j).symm
                (cfg.head j + turingTapeTermOffset (args 0)))
              (fun idx ↦ by rw [Fin.eq_zero idx]; exact harg)]
            simp [turingConfigToState, turingSymTermNF]
        · cases φ with
          | pos j => exact False.elim (turingTapeSort_ne_sym j hℓ)
          | state => exact False.elim (turingStateSort_ne_sym n hℓ)
          | status => exact False.elim ((turingSymSort_ne_status n).symm hℓ)

/-- Every ground term of ANY sort in `turingFullSig` is defined on every total configuration. -/
theorem eval_turingTerm_dom {n : ℕ} {Q Γ : Type u} [Nonempty Γ]
    (cfg : WindowTMConfig n Q Γ) {ℓ : Fin (n + 3)}
    (t : GroundTerm (turingFullSig n Q Γ) ℓ) :
    (GroundTerm.eval ((turingMsta n Q Γ).expand (turingConfigToState cfg)) t).Dom := by
  by_cases h1 : ℓ.val < n
  · have hℓ : ℓ = turingTapeSort n ⟨ℓ.val, h1⟩ := Fin.ext rfl
    rw [eval_turingTapeTerm cfg t ⟨ℓ.val, h1⟩ hℓ]; trivial
  · by_cases h2 : ℓ.val = n
    · have hℓ : ℓ = turingStateSort n := Fin.ext h2
      rw [eval_turingStateTerm cfg t hℓ]; trivial
    · by_cases h3 : ℓ.val = n + 1
      · have hℓ : ℓ = turingSymSort n := Fin.ext h3
        rw [eval_turingSymTerm cfg t hℓ]; trivial
      · have hℓ : ℓ = turingStatusSort n := Fin.ext (by
          change ℓ.val = n + 2; have := ℓ.isLt; omega)
        rw [eval_turingStatusTerm cfg t hℓ]; trivial

theorem turingTapeTermOffset_le_radius {n : ℕ} {Q Γ : Type u}
    {ℓ : Fin (n + 3)} (t : GroundTerm (turingFullSig n Q Γ) ℓ) :
    (turingTapeTermOffset t).natAbs ≤ turingTermRadius t := by
  cases t with
  | app φ args =>
    rcases φ with (φ | φ)
    · cases φ <;> simp [turingTapeTermOffset, turingTermRadius]
    · rcases φ with (φ | φ)
      · exact PEmpty.elim φ
      · rcases φ with (φ | φ)
        · cases φ; simp [turingTapeTermOffset, turingTermRadius]
        · cases φ <;> simp [turingTapeTermOffset, turingTermRadius]

theorem turingSymTermNF_offset_le_radius {n : ℕ} {Q Γ : Type u} [Nonempty Γ]
    {ℓ : Fin (n + 3)} (t : GroundTerm (turingFullSig n Q Γ) ℓ)
    {i : Fin n} {d : ℤ} (h : turingSymTermNF t = Sum.inr (i, d)) :
    d.natAbs ≤ turingTermRadius t := by
  cases t with
  | app φ args =>
    rcases φ with (φ | φ)
    · cases φ <;> simp [turingSymTermNF] at h
    · rcases φ with (φ | φ)
      · exact PEmpty.elim φ
      · rcases φ with (φ | φ)
        · cases φ with
          | cell j =>
            simp only [turingSymTermNF, Sum.inr.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp [turingTermRadius]
        · cases φ <;> simp [turingSymTermNF] at h

/-- Locality of ground-term equality tests: if `cfg₁` and `cfg₂` both have status `go` and
agree on their `k`-windows (and state), then any equality test `t = t'` of radius `≤ k`
has the same truth value on `cfg₁` and `cfg₂` (`main.tex:928-970`). -/
theorem turing_test_eq_of_localCfg_eq {n k : ℕ} {Q Γ : Type u} [Nonempty Γ]
    {cfg₁ cfg₂ : WindowTMConfig n Q Γ}
    (hgo₁ : cfg₁.status = Status.go) (hgo₂ : cfg₂.status = Status.go)
    (hloc : cfg₁.localCfg k = cfg₂.localCfg k)
    {ℓ : Fin (n + 3)} (t₁ t₂ : GroundTerm (turingFullSig n Q Γ) ℓ)
    (hr₁ : turingTermRadius t₁ ≤ k) (hr₂ : turingTermRadius t₂ ≤ k) :
    ((GroundTerm.eval ((turingMsta n Q Γ).expand (turingConfigToState cfg₁)) t₁).get
        (eval_turingTerm_dom cfg₁ t₁) =
     (GroundTerm.eval ((turingMsta n Q Γ).expand (turingConfigToState cfg₁)) t₂).get
        (eval_turingTerm_dom cfg₁ t₂)) ↔
    ((GroundTerm.eval ((turingMsta n Q Γ).expand (turingConfigToState cfg₂)) t₁).get
        (eval_turingTerm_dom cfg₂ t₁) =
     (GroundTerm.eval ((turingMsta n Q Γ).expand (turingConfigToState cfg₂)) t₂).get
        (eval_turingTerm_dom cfg₂ t₂)) := by
  have hq : cfg₁.state = cfg₂.state := congrArg Prod.fst hloc
  have hwin : ∀ (i : Fin n) (d : WindowOffset k),
      cfg₁.tape i (cfg₁.head i + d.val) = cfg₂.tape i (cfg₂.head i + d.val) :=
    fun i d ↦ congrFun (congrFun (congrArg Prod.snd hloc) i) d
  by_cases h1 : ℓ.val < n
  · have hℓ : ℓ = turingTapeSort n ⟨ℓ.val, h1⟩ := Fin.ext rfl
    generalize hj : (⟨ℓ.val, h1⟩ : Fin n) = j at hℓ
    subst hℓ
    simp only [eval_turingTapeTerm _ _ j rfl, Part.get_some, Equiv.apply_eq_iff_eq,
      add_right_inj]
  · by_cases h2 : ℓ.val = n
    · have hℓ : ℓ = turingStateSort n := Fin.ext h2
      subst hℓ
      simp only [eval_turingStateTerm _ _ rfl, Part.get_some, Equiv.apply_eq_iff_eq, hq]
    · by_cases h3 : ℓ.val = n + 1
      · have hℓ : ℓ = turingSymSort n := Fin.ext h3
        subst hℓ
        have hval : ∀ t : GroundTerm (turingFullSig n Q Γ) (turingSymSort n),
            turingTermRadius t ≤ k →
            (match turingSymTermNF t with
             | .inl a => a
             | .inr (i, d) => cfg₁.tape i (cfg₁.head i + d)) =
            (match turingSymTermNF t with
             | .inl a => a
             | .inr (i, d) => cfg₂.tape i (cfg₂.head i + d)) := by
          intro t hr
          cases hnf : turingSymTermNF t with
          | inl a => rfl
          | inr p =>
            rcases p with ⟨i, d⟩
            have hd : d.natAbs ≤ k := (turingSymTermNF_offset_le_radius t hnf).trans hr
            exact hwin i (WindowOffset.ofNatAbsLe d hd)
        simp only [eval_turingSymTerm _ _ rfl, Part.get_some, Equiv.apply_eq_iff_eq,
          hval t₁ hr₁, hval t₂ hr₂]
      · have hℓ : ℓ = turingStatusSort n := Fin.ext (by
          change ℓ.val = n + 2; have := ℓ.isLt; omega)
        subst hℓ
        simp only [eval_turingStatusTerm _ _ rfl, Part.get_some, Equiv.apply_eq_iff_eq, hgo₁, hgo₂]

/-! ### Forward direction: `PartialWindowTM` / `WindowTM` → `TuringEMA` -/

/-- Iterate `succ^{(i)}` `m` times on `pos^{(i)}`. -/
@[expose] def shiftPosNat (n : ℕ) (Q Γ : Type u) (i : Fin n) :
    ℕ → GroundTerm (turingFullSig n Q Γ) (turingTapeSort n i)
  | 0 => GroundTerm.app (S := turingFullSig n Q Γ)
      (Sum.inr (Sum.inr (Sum.inr (TuringDynSym.pos i)))) (fun j ↦ Fin.elim0 j)
  | m + 1 => GroundTerm.app (S := turingFullSig n Q Γ)
      (Sum.inl (TuringStaSym.succ i)) (fun _ ↦ shiftPosNat n Q Γ i m)

/-- Iterate `pred^{(i)}` `m` times on `pos^{(i)}`. -/
@[expose] def shiftNegNat (n : ℕ) (Q Γ : Type u) (i : Fin n) :
    ℕ → GroundTerm (turingFullSig n Q Γ) (turingTapeSort n i)
  | 0 => GroundTerm.app (S := turingFullSig n Q Γ)
      (Sum.inr (Sum.inr (Sum.inr (TuringDynSym.pos i)))) (fun j ↦ Fin.elim0 j)
  | m + 1 => GroundTerm.app (S := turingFullSig n Q Γ)
      (Sum.inl (TuringStaSym.pred i)) (fun _ ↦ shiftNegNat n Q Γ i m)

/-- Build the ground term `succ^d(pos^{(i)})` or `pred^{|d|}(pos^{(i)})` of sort `ℤ^{(i)}`. -/
@[expose] def shiftPosTerm (n : ℕ) (Q Γ : Type u) (i : Fin n) :
    ℤ → GroundTerm (turingFullSig n Q Γ) (turingTapeSort n i)
  | .ofNat m => shiftPosNat n Q Γ i m
  | .negSucc m => shiftNegNat n Q Γ i (m + 1)

private theorem turingTapeTermOffset_shiftPosNat (n : ℕ) (Q Γ : Type u) (i : Fin n) (m : ℕ) :
    turingTapeTermOffset (shiftPosNat n Q Γ i m) = (m : ℤ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [shiftPosNat, turingTapeTermOffset, ih]
    omega

private theorem turingTapeTermOffset_shiftNegNat (n : ℕ) (Q Γ : Type u) (i : Fin n) (m : ℕ) :
    turingTapeTermOffset (shiftNegNat n Q Γ i m) = -(m : ℤ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [shiftNegNat, turingTapeTermOffset, ih]
    omega

theorem turingTapeTermOffset_shiftPosTerm (n : ℕ) (Q Γ : Type u) (i : Fin n) (d : ℤ) :
    turingTapeTermOffset (shiftPosTerm n Q Γ i d) = d := by
  cases d with
  | ofNat m => exact turingTapeTermOffset_shiftPosNat n Q Γ i m
  | negSucc m =>
    rw [shiftPosTerm, turingTapeTermOffset_shiftNegNat]
    omega

theorem shiftPosTerm_injective (n : ℕ) (Q Γ : Type u) (i : Fin n) :
    Function.Injective (shiftPosTerm n Q Γ i) := by
  intro d₁ d₂ h
  have := congrArg turingTapeTermOffset h
  simpa only [turingTapeTermOffset_shiftPosTerm] using this

/-- Finite test index set for encoding a `k`-window `n`-tape machine:
state tests `q = q_a` and window cell tests `c^{(i)}(pos^{(i)} + d) = σ_b`. -/
abbrev TuringTestIdx (n k : ℕ) (Q Γ : Type u) : Type u :=
  Q ⊕ (Fin n × WindowOffset k × Γ)

/-- Test pair corresponding to each index in `TuringTestIdx`. -/
@[expose] def turingTestPair (n k : ℕ) (Q Γ : Type u) :
    TuringTestIdx n k Q Γ → TestPair (turingFullSig n Q Γ)
  | .inl q =>
      ⟨turingStateSort n,
       GroundTerm.app (S := turingFullSig n Q Γ)
         (Sum.inr (Sum.inr (Sum.inr TuringDynSym.state))) (fun j ↦ Fin.elim0 j),
       GroundTerm.app (S := turingFullSig n Q Γ)
         (Sum.inl (TuringStaSym.stateConst q)) (fun j ↦ Fin.elim0 j)⟩
  | .inr (i, d, a) =>
      ⟨turingSymSort n,
       GroundTerm.app (S := turingFullSig n Q Γ)
         (Sum.inr (Sum.inr (Sum.inl (TuringDynInSym.cell i))))
         (fun _ ↦ shiftPosTerm n Q Γ i d.val),
       GroundTerm.app (S := turingFullSig n Q Γ)
         (Sum.inl (TuringStaSym.symConst a)) (fun j ↦ Fin.elim0 j)⟩

/-- Construct the `TestPair` family indexed by `Fin (Fintype.card (TuringTestIdx n k Q Σ))`. -/
@[expose] noncomputable def turingTestPairs (n k : ℕ) (Q Γ : Type u) [Fintype Q] [Fintype Γ] :
    Fin (Fintype.card (TuringTestIdx n k Q Γ)) → TestPair (turingFullSig n Q Γ) :=
  fun idx ↦ turingTestPair n k Q Γ ((Fintype.equivFin (TuringTestIdx n k Q Γ)).symm idx)

/-- Decode a local configuration `(q, win)` from a Boolean test vector `b` on `TuringTestIdx`. -/
@[expose] noncomputable def decodeLocalCfg {n k : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ]
    (b : Fin (Fintype.card (TuringTestIdx n k Q Γ)) → Bool) :
    Option (Q × (Fin n → WindowOffset k → Γ)) := by
  classical
  let e := Fintype.equivFin (TuringTestIdx n k Q Γ)
  exact if hq : ∃ q : Q, b (e (Sum.inl q)) = true then
    if hw : ∀ (i : Fin n) (d : WindowOffset k), ∃ a : Γ, b (e (Sum.inr (i, d, a))) = true then
      some (hq.choose, fun i d ↦ (hw i d).choose)
    else none
  else none

private theorem decodeLocalCfg_eq_localCfg {n k : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ] [Nonempty Γ]
    (cfg : WindowTMConfig n Q Γ)
    (b : Fin (Fintype.card (TuringTestIdx n k Q Γ)) → Bool)
    (hb : ∀ idx, b idx =
      (by
        classical
        exact decide
          ((GroundTerm.eval ((turingMsta n Q Γ).expand (turingConfigToState cfg))
              (turingTestPairs n k Q Γ idx).lhs).get
              (eval_turingTerm_dom cfg (turingTestPairs n k Q Γ idx).lhs) =
           (GroundTerm.eval ((turingMsta n Q Γ).expand (turingConfigToState cfg))
              (turingTestPairs n k Q Γ idx).rhs).get
              (eval_turingTerm_dom cfg (turingTestPairs n k Q Γ idx).rhs)))) :
    decodeLocalCfg b = some (cfg.localCfg k) := by
  classical
  have htp : ∀ idx, turingTestPairs n k Q Γ ((Fintype.equivFin (TuringTestIdx n k Q Γ)) idx) =
      turingTestPair n k Q Γ idx := fun idx ↦ by
    simp only [turingTestPairs, Equiv.symm_apply_apply]
  have hbPair : ∀ idx, b idx = true ↔
      (GroundTerm.eval ((turingMsta n Q Γ).expand (turingConfigToState cfg))
          (turingTestPairs n k Q Γ idx).lhs).get
          (eval_turingTerm_dom cfg (turingTestPairs n k Q Γ idx).lhs) =
      (GroundTerm.eval ((turingMsta n Q Γ).expand (turingConfigToState cfg))
          (turingTestPairs n k Q Γ idx).rhs).get
          (eval_turingTerm_dom cfg (turingTestPairs n k Q Γ idx).rhs) := by
    intro idx
    rw [hb idx]
    simp only [decide_eq_true_eq]
  have hbQ : ∀ q : Q, b (Fintype.equivFin (TuringTestIdx n k Q Γ) (Sum.inl q)) = true ↔
      cfg.state = q := by
    intro q
    rw [hbPair]
    generalize hp :
      turingTestPairs n k Q Γ (Fintype.equivFin (TuringTestIdx n k Q Γ) (Sum.inl q)) = p
    have hp' : p = turingTestPair n k Q Γ (Sum.inl q) := hp.symm.trans (htp (Sum.inl q))
    subst hp'
    simp only [turingTestPair, eval_turingStateTerm cfg _ rfl, Part.get_some,
      Equiv.apply_eq_iff_eq, turingStateTermNF, Option.getD_none, Option.getD_some]
  have hbW : ∀ (i : Fin n) (d : WindowOffset k) (a : Γ),
      b (Fintype.equivFin (TuringTestIdx n k Q Γ) (Sum.inr (i, d, a))) = true ↔
        cfg.tape i (cfg.head i + d.val) = a := by
    intro i d a
    rw [hbPair]
    generalize hp :
      turingTestPairs n k Q Γ (Fintype.equivFin (TuringTestIdx n k Q Γ) (Sum.inr (i, d, a))) = p
    have hp' : p = turingTestPair n k Q Γ (Sum.inr (i, d, a)) :=
      hp.symm.trans (htp (Sum.inr (i, d, a)))
    subst hp'
    simp only [turingTestPair, eval_turingSymTerm cfg _ rfl, Part.get_some,
      Equiv.apply_eq_iff_eq, turingSymTermNF, turingTapeTermOffset_shiftPosTerm]
  have hq : ∃ q : Q, b (Fintype.equivFin (TuringTestIdx n k Q Γ) (Sum.inl q)) = true :=
    ⟨cfg.state, (hbQ cfg.state).mpr rfl⟩
  have hw : ∀ (i : Fin n) (d : WindowOffset k),
      ∃ a : Γ, b (Fintype.equivFin (TuringTestIdx n k Q Γ) (Sum.inr (i, d, a))) = true :=
    fun i d ↦ ⟨cfg.tape i (cfg.head i + d.val), (hbW i d _).mpr rfl⟩
  unfold decodeLocalCfg
  dsimp only
  split_ifs
  congr 1
  apply Prod.ext
  · exact ((hbQ hq.choose).mp hq.choose_spec).symm
  · funext i d
    exact ((hbW i d (hw i d).choose).mp (hw i d).choose_spec).symm

/-- Update table for each dynamic symbol in the EMA presentation of a `PartialWindowTM`. -/
@[expose] noncomputable def partialWindowTMUpdates {n k : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ]
    (M : PartialWindowTM n k Q Γ) :
    ∀ φ : (turingSdynAll.{u} n).Sym,
      (Fin (Fintype.card (TuringTestIdx n k Q Γ)) → Bool) →
      Finset (UpdateEntry (turingFullSig n Q Γ) ((turingSvar.{u} n).typeOf (Sum.inr φ)))
  | Sum.inl (TuringDynInSym.cell i), b =>
      match decodeLocalCfg b with
      | none => ∅
      | some lc =>
        match M.trans lc with
        | none => ∅
        | some (_, _, w', _) =>
          @Finset.image (WindowOffset k)
            (UpdateEntry (turingFullSig n Q Γ)
              (SortType.unary (turingTapeSort n i) (turingSymSort n)))
            (Classical.decEq _)
            (fun d ↦ ⟨fun _ ↦ shiftPosTerm n Q Γ i d.val,
              GroundTerm.app (S := turingFullSig n Q Γ)
                (Sum.inl (TuringStaSym.symConst (w' i d))) (fun j ↦ Fin.elim0 j)⟩)
            Finset.univ
  | Sum.inr (TuringDynSym.pos i), b =>
      match decodeLocalCfg b with
      | none => ∅
      | some lc =>
        match M.trans lc with
        | none => ∅
        | some (_, _, _, m') =>
          {⟨fun j ↦ Fin.elim0 j, shiftPosTerm n Q Γ i (m' i).val⟩}
  | Sum.inr TuringDynSym.state, b =>
      match decodeLocalCfg b with
      | none => ∅
      | some lc =>
        match M.trans lc with
        | none => ∅
        | some (_, q', _, _) =>
          {⟨fun j ↦ Fin.elim0 j,
            GroundTerm.app (S := turingFullSig n Q Γ)
              (Sum.inl (TuringStaSym.stateConst q')) (fun j ↦ Fin.elim0 j)⟩}
  | Sum.inr TuringDynSym.status, b =>
      match decodeLocalCfg b with
      | none => ∅
      | some lc =>
        match M.trans lc with
        | none =>
          @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _))
            ⟨fun j ↦ Fin.elim0 j,
              GroundTerm.app (S := turingFullSig n Q Γ)
                (Sum.inl (TuringStaSym.statusConst Status.go)) (fun j ↦ Fin.elim0 j)⟩
            {⟨fun j ↦ Fin.elim0 j,
              GroundTerm.app (S := turingFullSig n Q Γ)
                (Sum.inl (TuringStaSym.statusConst Status.acc)) (fun j ↦ Fin.elim0 j)⟩}
        | some (s', _, _, _) =>
          {⟨fun j ↦ Fin.elim0 j,
            GroundTerm.app (S := turingFullSig n Q Γ)
              (Sum.inl (TuringStaSym.statusConst s')) (fun j ↦ Fin.elim0 j)⟩}

/-- Build the `SemialgebraicPresentation` family for a `PartialWindowTM`. -/
@[expose] noncomputable def partialWindowTMPresentation {n k : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ]
    (M : PartialWindowTM n k Q Γ) :
    PresentationFamily (turingSsta n Q Γ) (turingSvar.{u} n) (turingSdynAll.{u} n)
      Sum.inr (fun _ ↦ rfl) :=
  fun φ ↦ ⟨Fintype.card (TuringTestIdx n k Q Γ), turingTestPairs n k Q Γ,
    partialWindowTMUpdates M φ⟩

private theorem status_clash_entries_ne {n : ℕ} {Q Γ : Type u} :
    (⟨fun j ↦ Fin.elim0 j,
      GroundTerm.app (S := turingFullSig n Q Γ)
        (Sum.inl (TuringStaSym.statusConst Status.go)) (fun j ↦ Fin.elim0 j)⟩ :
      UpdateEntry (turingFullSig n Q Γ) (SortType.const (turingStatusSort n))) ≠
    ⟨fun j ↦ Fin.elim0 j,
      GroundTerm.app (S := turingFullSig n Q Γ)
        (Sum.inl (TuringStaSym.statusConst Status.acc)) (fun j ↦ Fin.elim0 j)⟩ := by
  intro h
  have hv := congrArg UpdateEntry.val h
  cases hv

/-- Forward EMA construction associated with any `PartialWindowTM`. -/
@[expose] noncomputable def PartialWindowTM.toTuringEMA {n k : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ] [Nonempty Γ]
    (M : PartialWindowTM n k Q Γ) : TuringEMA n Q Γ where
  initState := M.initState
  stepFun F :=
    by
      classical
      exact if getStatusVal (dataDom := turingDataDom n Q Γ)
          (SstaIn := turingSstaIn n) (SdynAll := turingSdynAll n)
          (Sum.inr TuringDynSym.status) rfl F = Part.some (ULift.up Status.go) then
        evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl)
          (partialWindowTMPresentation M) F
      else Part.none
  stepFun_dom_status F hdom := by
    classical
    by_contra hne
    simp [hne] at hdom
  stepFun_semialgebraic := by
    refine ⟨partialWindowTMPresentation M, fun F hgo ↦ ?_⟩
    classical
    simp [hgo]

/-- Exact one-step agreement between a `PartialWindowTM` and its EMA in `𝒞^{(n)}_{wT}`
(`thm:TuringABRIDGED`, forward direction for partial/general window TMs). -/
theorem partialWindowTM_to_turingEMA_step {n k : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ] [Nonempty Γ]
    (M : PartialWindowTM n k Q Γ) (cfg : WindowTMConfig n Q Γ) :
    M.toTuringEMA.toDetEMA.step (turingConfigToState cfg) =
      (M.step cfg).map turingConfigToState := by
  classical
  by_cases hgo : cfg.status = Status.go
  · have hst : getStatusVal (dataDom := turingDataDom n Q Γ)
        (SstaIn := turingSstaIn n) (SdynAll := turingSdynAll n)
        (Sum.inr TuringDynSym.status) rfl (turingConfigToState cfg) =
        Part.some (ULift.up Status.go) := by
      rw [getStatusVal_turingConfigToState, hgo]
    have htests : ∀ φ, (partialWindowTMPresentation M φ).TestsDefined
        (turingMsta n Q Γ) (turingConfigToState cfg) :=
      fun φ i ↦ ⟨eval_turingTerm_dom cfg _, eval_turingTerm_dom cfg _⟩
    have hdec : ∀ φ, decodeLocalCfg
        ((partialWindowTMPresentation M φ).testVec
          (turingMsta n Q Γ) (turingConfigToState cfg) (htests φ)) =
        some (cfg.localCfg k) := by
      intro φ
      exact decodeLocalCfg_eq_localCfg cfg _ (fun idx ↦ rfl)
    cases htr : M.trans (cfg.localCfg k) with
    | none =>
      simp only [PartialWindowTM.step, hgo, ↓reduceIte, htr, Part.map_none,
        DetEMA.step_eq_map, TuringEMA.toDetEMA, PartialWindowTM.toTuringEMA, hst]
      apply Part.eq_none_iff'.mpr
      intro hdom
      have hstat := hdom (Sum.inr TuringDynSym.status)
      obtain ⟨ha, hb, hc⟩ := hstat
      have hact : (partialWindowTMPresentation M (Sum.inr TuringDynSym.status)).activeUpdates
          (turingMsta n Q Γ) (turingConfigToState cfg) ha =
          @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _))
            ⟨fun j ↦ Fin.elim0 j,
              GroundTerm.app (S := turingFullSig n Q Γ)
                (Sum.inl (TuringStaSym.statusConst Status.go)) (fun j ↦ Fin.elim0 j)⟩
            {⟨fun j ↦ Fin.elim0 j,
              GroundTerm.app (S := turingFullSig n Q Γ)
                (Sum.inl (TuringStaSym.statusConst Status.acc)) (fun j ↦ Fin.elim0 j)⟩} := by
        change partialWindowTMUpdates M (Sum.inr TuringDynSym.status) _ = _
        simp only [partialWindowTMUpdates, hdec (Sum.inr TuringDynSym.status), htr]
      have hsub := ((partialWindowTMPresentation M
        (Sum.inr TuringDynSym.status)).argsInjective_of_arity_zero
        rfl (turingMsta n Q Γ) (turingConfigToState cfg) ha hb).mp hc
      have hmem1 : (⟨fun j ↦ Fin.elim0 j,
            GroundTerm.app (S := turingFullSig n Q Γ)
              (Sum.inl (TuringStaSym.statusConst Status.go)) (fun j ↦ Fin.elim0 j)⟩ :
          UpdateEntry (turingFullSig n Q Γ) (SortType.const (turingStatusSort n))) ∈
          (partialWindowTMPresentation M (Sum.inr TuringDynSym.status)).activeUpdates
            (turingMsta n Q Γ) (turingConfigToState cfg) ha := by
        rw [hact]; exact Finset.mem_insert_self _ _
      have hmem2 : (⟨fun j ↦ Fin.elim0 j,
            GroundTerm.app (S := turingFullSig n Q Γ)
              (Sum.inl (TuringStaSym.statusConst Status.acc)) (fun j ↦ Fin.elim0 j)⟩ :
          UpdateEntry (turingFullSig n Q Γ) (SortType.const (turingStatusSort n))) ∈
          (partialWindowTMPresentation M (Sum.inr TuringDynSym.status)).activeUpdates
            (turingMsta n Q Γ) (turingConfigToState cfg) ha := by
        rw [hact]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact status_clash_entries_ne (hsub _ hmem1 _ hmem2)
    | some act =>
      rcases act with ⟨s', q', w', m'⟩
      set cfg' := applyWindowAction cfg s' q' w' m'
      simp only [PartialWindowTM.step, hgo, ↓reduceIte, htr, Part.map_some]
      have heval : evalPresentationFamily (turingMsta n Q Γ) Sum.inr (fun _ ↦ rfl)
          (partialWindowTMPresentation M) (turingConfigToState cfg) =
          Part.some (turingConfigToDyn cfg') := by
        apply Part.ext
        intro G
        rw [mem_evalPresentationFamily_iff, Part.mem_some_iff]
        have hcomp : ∀ φ : (turingSdynAll.{u} n).Sym,
            ((partialWindowTMPresentation M φ).eval (turingMsta n Q Γ)
              (turingConfigToState cfg)) = Part.some (turingConfigToDyn cfg' φ) := by
          intro φ
          cases φ with
          | inl ψ =>
            cases ψ with
            | cell i =>
              set P := partialWindowTMPresentation M (Sum.inl (.cell i))
              have ha := htests (Sum.inl (.cell i))
              have hact : P.activeUpdates (turingMsta n Q Γ) (turingConfigToState cfg) ha =
                  @Finset.image (WindowOffset k)
                    (UpdateEntry (turingFullSig n Q Γ)
                      (SortType.unary (turingTapeSort n i) (turingSymSort n)))
                    (Classical.decEq _)
                    (fun d ↦ ⟨fun _ ↦ shiftPosTerm n Q Γ i d.val,
                      GroundTerm.app (S := turingFullSig n Q Γ)
                        (Sum.inl (TuringStaSym.symConst (w' i d))) (fun j ↦ Fin.elim0 j)⟩)
                    Finset.univ := by
                change partialWindowTMUpdates M (Sum.inl (.cell i)) _ = _
                simp only [partialWindowTMUpdates, P, hdec (Sum.inl (.cell i)), htr]
              have hb : P.ArgsDefined (turingMsta n Q Γ) (turingConfigToState cfg) ha :=
                fun e _ j ↦ eval_turingTerm_dom cfg (e.args j)
              have hc : P.ArgsInjective (turingMsta n Q Γ) (turingConfigToState cfg) ha hb := by
                intro e₁ he₁ e₂ he₂ hne
                rw [hact, Finset.mem_image] at he₁ he₂
                obtain ⟨d₁, _, rfl⟩ := he₁
                obtain ⟨d₂, _, rfl⟩ := he₂
                refine ⟨0, ?_⟩
                simp only [eval_turingTapeTerm cfg _ i rfl, Part.get_some,
                  turingTapeTermOffset_shiftPosTerm]
                intro heq
                have hd : d₁ = d₂ := Subtype.ext (by
                  have := (turingTapeEquiv n Q Γ i).symm.injective heq
                  omega)
                exact hne (by subst hd; rfl)
              rw [P.eval_eq_some (turingMsta n Q Γ) (turingConfigToState cfg) ha hb hc]
              congr 1
              funext x
              set z := turingTapeEquiv n Q Γ i (x 0)
              have hx : x = fun _ ↦ (turingTapeEquiv n Q Γ i).symm z := by
                funext j; rw [Fin.eq_zero j]; simp [z]
              by_cases hz : z - cfg.head i ∈ Finset.Icc (-(k : ℤ)) (k : ℤ)
              · set d : WindowOffset k := ⟨z - cfg.head i, hz⟩
                set e : UpdateEntry (turingFullSig n Q Γ)
                    (SortType.unary (turingTapeSort n i) (turingSymSort n)) :=
                  ⟨fun _ ↦ shiftPosTerm n Q Γ i d.val,
                   GroundTerm.app (S := turingFullSig n Q Γ)
                     (Sum.inl (TuringStaSym.symConst (w' i d))) (fun j ↦ Fin.elim0 j)⟩
                have he : e ∈ P.activeUpdates (turingMsta n Q Γ) (turingConfigToState cfg) ha := by
                  rw [hact, Finset.mem_image]; exact ⟨d, Finset.mem_univ d, rfl⟩
                have hevalArgs : P.evalArgs (turingMsta n Q Γ) (turingConfigToState cfg)
                    ha hb e he = x := by
                  funext j
                  rw [Fin.eq_zero j]
                  simp only [SemialgebraicPresentation.evalArgs_apply, e,
                    eval_turingTapeTerm cfg _ i rfl,
                    Part.get_some, turingTapeTermOffset_shiftPosTerm, d]
                  have : cfg.head i + (z - cfg.head i) = z := by omega
                  rw [this, hx]
                have hxZ : x ∈ P.overrideSet (turingMsta n Q Γ) (turingConfigToState cfg) ha hb :=
                  ⟨e, he, hevalArgs⟩
                have hG := P.overrideGraph_evalArgs (turingMsta n Q Γ) (turingConfigToState cfg)
                  ha hb hc e he
                rw [hevalArgs] at hG
                rw [pfunOverride_apply_of_mem _ _ hxZ, hG]
                simp only [e, eval_turingSymTerm cfg _ rfl, turingSymTermNF,
                  turingConfigToDyn, turingConfigToState, cfg', applyWindowAction,
                  updateWindowTape, z, d]
                split_ifs with hz'
                · rfl
                · exact False.elim (hz' hz)
              · have hxZ : x ∉ P.overrideSet (turingMsta n Q Γ)
                    (turingConfigToState cfg) ha hb := by
                  rintro ⟨e, he, heq⟩
                  rw [hact, Finset.mem_image] at he
                  obtain ⟨d, _, rfl⟩ := he
                  have h0 := congrFun heq 0
                  simp only [SemialgebraicPresentation.evalArgs_apply,
                    eval_turingTapeTerm cfg _ i rfl,
                    Part.get_some, turingTapeTermOffset_shiftPosTerm] at h0
                  have hzeq : cfg.head i + d.val = z := by
                    have := congrArg (turingTapeEquiv n Q Γ i) h0
                    simpa [z] using this
                  have : z - cfg.head i = d.val := by omega
                  rw [this] at hz
                  exact hz d.property
                rw [pfunOverride_apply_of_notMem _ _ hxZ]
                simp [turingConfigToDyn, turingConfigToState, cfg', applyWindowAction,
                  updateWindowTape, z, hz]
          | inr ψ =>
            cases ψ with
            | pos i =>
              set P := partialWindowTMPresentation M (Sum.inr (.pos i))
              have ha := htests (Sum.inr (.pos i))
              have hsing : P.activeUpdates (turingMsta n Q Γ) (turingConfigToState cfg) ha =
                  {⟨fun j ↦ Fin.elim0 j, shiftPosTerm n Q Γ i (m' i).val⟩} := by
                change partialWindowTMUpdates M (Sum.inr (.pos i)) _ = _
                simp only [partialWindowTMUpdates, P, hdec (Sum.inr (.pos i)), htr]
              rw [P.eval_eq_const_of_activeUpdates_singleton rfl _ _ ha _ hsing]
              congr 1; funext _
              simp [eval_turingTapeTerm cfg _ i rfl, turingTapeTermOffset_shiftPosTerm,
                turingConfigToDyn, turingConfigToState, constDType_apply, cfg']
            | state =>
              set P := partialWindowTMPresentation M (Sum.inr .state)
              have ha := htests (Sum.inr .state)
              have hsing : P.activeUpdates (turingMsta n Q Γ) (turingConfigToState cfg) ha =
                  {⟨fun j ↦ Fin.elim0 j,
                    GroundTerm.app (S := turingFullSig n Q Γ)
                      (Sum.inl (TuringStaSym.stateConst q')) (fun j ↦ Fin.elim0 j)⟩} := by
                change partialWindowTMUpdates M (Sum.inr .state) _ = _
                simp only [partialWindowTMUpdates, P, hdec (Sum.inr .state), htr]
              rw [P.eval_eq_const_of_activeUpdates_singleton rfl _ _ ha _ hsing]
              congr 1; funext _
              simp [eval_turingStateTerm cfg _ rfl, turingStateTermNF,
                turingConfigToDyn, turingConfigToState, constDType_apply, cfg']
            | status =>
              set P := partialWindowTMPresentation M (Sum.inr .status)
              have ha := htests (Sum.inr .status)
              have hsing : P.activeUpdates (turingMsta n Q Γ) (turingConfigToState cfg) ha =
                  {⟨fun j ↦ Fin.elim0 j,
                    GroundTerm.app (S := turingFullSig n Q Γ)
                      (Sum.inl (TuringStaSym.statusConst s')) (fun j ↦ Fin.elim0 j)⟩} := by
                change partialWindowTMUpdates M (Sum.inr .status) _ = _
                simp only [partialWindowTMUpdates, P, hdec (Sum.inr .status), htr]
              rw [P.eval_eq_const_of_activeUpdates_singleton rfl _ _ ha _ hsing]
              congr 1; funext _
              simp [eval_turingStatusTerm cfg _ rfl, turingStatusTermNF,
                turingConfigToDyn, turingConfigToState, constDType_apply, cfg']
        constructor
        · intro h
          funext φ
          obtain ⟨hdom, heq⟩ := h φ
          have hmem : G φ ∈ (partialWindowTMPresentation M φ).eval (turingMsta n Q Γ)
              (turingConfigToState cfg) := ⟨hdom, heq⟩
          rw [hcomp φ, Part.mem_some_iff] at hmem
          exact hmem
        · rintro rfl φ
          rw [hcomp φ]
          exact ⟨trivial, rfl⟩
      simp only [DetEMA.step_eq_map, TuringEMA.toDetEMA, PartialWindowTM.toTuringEMA, hst,
        ↓reduceIte, heval]
      apply Part.ext'
      · simp
      · intro _ _
        funext φ
        cases φ with
        | inl ψ => exact PEmpty.elim ψ
        | inr ψ => rfl
  · have hst : getStatusVal (dataDom := turingDataDom n Q Γ)
        (SstaIn := turingSstaIn n) (SdynAll := turingSdynAll n)
        (Sum.inr TuringDynSym.status) rfl (turingConfigToState cfg) ≠
        Part.some (ULift.up Status.go) := by
      rw [getStatusVal_turingConfigToState]
      intro h
      exact hgo (congrArg ULift.down (Part.some_injective h))
    simp only [PartialWindowTM.step, hgo, ↓reduceIte, Part.map_none]
    apply Part.eq_none_iff'.mpr
    simp [DetEMA.step_eq_map, TuringEMA.toDetEMA, PartialWindowTM.toTuringEMA, hst]

/-- Forward representation theorem for deterministic `WindowTM`s (`thm:TuringABRIDGED`):
every `WindowTM` yields an EMA in `𝒞^{(n)}_{wT}` with literally identical one-step transitions
on total configurations. -/
theorem windowTM_to_turingEMA_step {n k : ℕ} {Q Γ : Type u}
    [Fintype Q] [Fintype Γ] [Nonempty Γ]
    (M : WindowTM n k Q Γ) (cfg : WindowTMConfig n Q Γ) :
    M.toPartial.toTuringEMA.toDetEMA.step (turingConfigToState cfg) =
      (M.step cfg).map turingConfigToState := by
  rw [← M.toPartial_step, partialWindowTM_to_turingEMA_step]

end Papers.arxiv_1001_2160
