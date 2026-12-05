module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. J. J. H. van Son, "Quantifying Shannon's
   Work Function for Cryptanalytic Attacks", arXiv:1003.2123, https://arxiv.org/abs/1003.2123.
   Original paper copyright (c) 2010 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Cost Model and Shannon's Work Function

Formalization of Sections 2.1, 2.2, and 3 (intro) of R. J. J. H. van Son,
*Quantifying Shannon's Work Function for Cryptanalytic Attacks* (`arXiv:1003.2123`).

## Main definitions

- `Papers.arxiv_1003_2123.computationalCost`: the cumulative cost function
  `C = ∑ λ ∈ [1, Λ], I(λ)` (Equation 1, `main.tex:272-274`).
- `Papers.arxiv_1003_2123.tmStepInfo`, `Papers.arxiv_1003_2123.tmComputationalCost`:
  instantiation of Equation 1 on `Cslib`'s deterministic multi-tape Turing machines
  (`Turing.MultiTapeTM`).
- `Papers.arxiv_1003_2123.IsEfficientEmulation`: linear cost and step emulation between
  computational devices (`main.tex:264-268`).
- `Papers.arxiv_1003_2123.AttackerMoveKind`, `Papers.arxiv_1003_2123.AttackTrace`:
  the four attacker move classes and run-tape access-once / wait-state play model
  (`main.tex:174-248`).
- `Papers.arxiv_1003_2123.remainingBudget`, `Papers.arxiv_1003_2123.workFunction`:
  step-by-step budget depletion and Shannon's work function as the minimal winning budget in
  `ℝ≥0∞` (`main.tex:582-599`).

## Main results

- `Papers.arxiv_1003_2123.computationalCost_add_steps`,
  `Papers.arxiv_1003_2123.computationalCost_sum_devices`,
  `Papers.arxiv_1003_2123.computationalCost_const`:
  cumulative, sequential-additive, parallel-additive, and constant-hardware identities.
- `Papers.arxiv_1003_2123.computationalCost_blockEmulation_le`,
  `Papers.arxiv_1003_2123.IsEfficientEmulation.trans`:
  efficient emulation bounds and composability.
- `Papers.arxiv_1003_2123.remainingBudget_eq_some_iff`:
  equivalence between step-by-step budget survival and `computationalCost info n ≤ budget`.
- `Papers.arxiv_1003_2123.exists_budget_winnable_iff_workFunction_lt_top`:
  infinite-budget universality limit (`main.tex:588-589`).
- `Papers.arxiv_1003_2123.bruteForceAvgCostExact_eq_mean`:
  exact average key-testing cost over a uniform `k`-bit key space (`main.tex:591-594`).
-/

public section

namespace Papers.arxiv_1003_2123

open scoped ENNReal NNReal

/-! ### Equation (1): Computational Cost Function and Sanity Properties -/

/-- Cumulative computational cost `C = ∑_{λ=1}^{Λ} I(λ)` over `steps` steps, where `info lam`
measures the information content (e.g. in bits or bytes) stored in the computational device
at step `lam` (`main.tex:272-274`, Equation `\ref{CostFunction}`). -/
noncomputable def computationalCost (info : ℕ → ℝ≥0) (steps : ℕ) : ℝ≥0 :=
  ∑ lam ∈ Finset.Icc 1 steps, info lam

/-- Running zero steps incurs zero computational cost. -/
@[simp]
theorem computationalCost_zero (info : ℕ → ℝ≥0) : computationalCost info 0 = 0 := by
  simp [computationalCost]

/-- Advancing from `n` steps to `n + 1` steps adds the information content at step `n + 1`. -/
theorem computationalCost_succ (info : ℕ → ℝ≥0) (n : ℕ) :
    computationalCost info (n + 1) = computationalCost info n + info (n + 1) := by
  unfold computationalCost
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotmem, add_comm]

/-- A single-step computation costs the information stored at step `1`. -/
@[simp]
theorem computationalCost_one (info : ℕ → ℝ≥0) : computationalCost info 1 = info 1 := by
  rw [computationalCost_succ, computationalCost_zero, zero_add]

/-- The cost function is cumulative: executing more steps never decreases total cost
(`main.tex:263-264`). -/
@[gcongr]
theorem computationalCost_mono_steps {info : ℕ → ℝ≥0} {m n : ℕ} (h : m ≤ n) :
    computationalCost info m ≤ computationalCost info n := by
  unfold computationalCost
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right h)

/-- Pointwise smaller stored information at every active step yields smaller total cost. -/
@[gcongr]
theorem computationalCost_mono_info {info₁ info₂ : ℕ → ℝ≥0} {n : ℕ}
    (h : ∀ lam ∈ Finset.Icc 1 n, info₁ lam ≤ info₂ lam) :
    computationalCost info₁ n ≤ computationalCost info₂ n := by
  unfold computationalCost
  exact Finset.sum_le_sum h

/-- Sequential additivity: the cost of `m + n` steps equals the cost of the first `m` steps plus
the cost of the subsequent `n` shifted steps (`main.tex:263-264`). -/
theorem computationalCost_add_steps (info : ℕ → ℝ≥0) (m n : ℕ) :
    computationalCost info (m + n) =
      computationalCost info m + computationalCost (fun lam ↦ info (m + lam)) n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, computationalCost_succ, ih, computationalCost_succ, add_assoc,
      Nat.add_assoc]

/-- Parallel additivity for two devices running synchronously over `n` steps
(`main.tex:263-264`). -/
theorem computationalCost_add_info (info₁ info₂ : ℕ → ℝ≥0) (n : ℕ) :
    computationalCost (fun lam ↦ info₁ lam + info₂ lam) n =
      computationalCost info₁ n + computationalCost info₂ n := by
  unfold computationalCost
  exact Finset.sum_add_distrib

/-- Multi-device additivity: for a finite collection of UTMs or modular components whose combined
step-`lam` information is the sum of component informations, the total cost equals the sum of the
component costs (`main.tex:281-291`). -/
theorem computationalCost_sum_devices {ι : Type*} (s : Finset ι) (info : ι → ℕ → ℝ≥0) (n : ℕ) :
    computationalCost (fun lam ↦ ∑ j ∈ s, info j lam) n =
      ∑ j ∈ s, computationalCost (info j) n := by
  unfold computationalCost
  exact Finset.sum_comm

/-- Constant device information `I₀` over `n` steps incurs cost `n * I₀` (`main.tex:342-345`). -/
theorem computationalCost_const (I₀ : ℝ≥0) (n : ℕ) :
    computationalCost (fun _ ↦ I₀) n = (n : ℝ≥0) * I₀ := by
  unfold computationalCost
  simp [Nat.card_Icc]

/-- Scaling stored information by a nonnegative factor `c` scales the total cost by `c`. -/
theorem computationalCost_smul (c : ℝ≥0) (info : ℕ → ℝ≥0) (n : ℕ) :
    computationalCost (fun lam ↦ c * info lam) n = c * computationalCost info n := by
  unfold computationalCost
  rw [← Finset.mul_sum]

/-- Uniform upper bound on step information gives an upper bound `n * M` on total cost. -/
theorem computationalCost_le_mul_of_le {info : ℕ → ℝ≥0} {M : ℝ≥0} {n : ℕ}
    (h : ∀ lam ∈ Finset.Icc 1 n, info lam ≤ M) :
    computationalCost info n ≤ (n : ℝ≥0) * M := by
  calc computationalCost info n
      ≤ computationalCost (fun _ ↦ M) n := computationalCost_mono_info h
    _ = (n : ℝ≥0) * M := computationalCost_const M n

/-- Uniform lower bound on step information gives a lower bound `n * m` on total cost. -/
theorem mul_le_computationalCost_of_le {info : ℕ → ℝ≥0} {m : ℝ≥0} {n : ℕ}
    (h : ∀ lam ∈ Finset.Icc 1 n, m ≤ info lam) :
    (n : ℝ≥0) * m ≤ computationalCost info n := by
  calc (n : ℝ≥0) * m
      = computationalCost (fun _ ↦ m) n := (computationalCost_const m n).symm
    _ ≤ computationalCost info n := computationalCost_mono_info h

/-! ### Bit-to-Byte Unit Conversion -/

/-- Convert an information quantity in bits to bytes (`1 byte = 8 bits`, `main.tex:368-369`). -/
noncomputable def bitsToBytes (bits : ℝ≥0) : ℝ≥0 :=
  bits / 8

/-- Convert an information quantity in bytes to bits (`1 byte = 8 bits`, `main.tex:368-369`). -/
noncomputable def bytesToBits (bytes : ℝ≥0) : ℝ≥0 :=
  8 * bytes

/-- Explicit quotient formula for `bitsToBytes`. -/
theorem bitsToBytes_eq (bits : ℝ≥0) : bitsToBytes bits = bits / 8 := by
  unfold bitsToBytes
  rfl

/-- Explicit product formula for `bytesToBits`. -/
theorem bytesToBits_eq (bytes : ℝ≥0) : bytesToBits bytes = 8 * bytes := by
  unfold bytesToBits
  rfl

/-- Converting bytes to bits and back to bytes recovers the original value. -/
@[simp]
theorem bitsToBytes_bytesToBits (bytes : ℝ≥0) : bitsToBytes (bytesToBits bytes) = bytes := by
  unfold bitsToBytes bytesToBits
  have h8 : (8 : ℝ≥0) ≠ 0 := by norm_num
  exact mul_div_cancel_left₀ bytes h8

/-- Converting bits to bytes and back to bits recovers the original value. -/
@[simp]
theorem bytesToBits_bitsToBytes (bits : ℝ≥0) : bytesToBits (bitsToBytes bits) = bits := by
  unfold bitsToBytes bytesToBits
  have h8 : (8 : ℝ≥0) ≠ 0 := by norm_num
  exact mul_div_cancel₀ bits h8

/-- `bitsToBytes` commutes with `computationalCost`. -/
theorem bitsToBytes_computationalCost (info : ℕ → ℝ≥0) (n : ℕ) :
    bitsToBytes (computationalCost info n) =
      computationalCost (fun lam ↦ bitsToBytes (info lam)) n := by
  unfold bitsToBytes computationalCost
  exact Finset.sum_div (Finset.Icc 1 n) info 8

/-- `bytesToBits` commutes with `computationalCost`. -/
theorem bytesToBits_computationalCost (info : ℕ → ℝ≥0) (n : ℕ) :
    bytesToBits (computationalCost info n) =
      computationalCost (fun lam ↦ bytesToBits (info lam)) n := by
  unfold bytesToBits
  exact (computationalCost_smul 8 info n).symm

/-! ### Instantiation on `Cslib` Deterministic Multi-Tape Turing Machines -/

section MultiTapeTM

variable {k : ℕ} {Symbol State : Type*} {input : List Symbol}
variable {tm : Turing.MultiTapeTM k Symbol State}

/-- Step-`lam` information content (in bits) of a `Cslib` deterministic multi-tape Turing machine
computation path `p`: the static machine description `descBits` (action tables / finite state
machine) plus `cellBits` per tape cell visited up to step `lam` (`main.tex:176-183, 275-279`). -/
noncomputable def tmStepInfo (descBits cellBits : ℕ)
    (p : tm.ComputationPath input) (lam : ℕ) : ℕ :=
  descBits + cellBits *
    Turing.MultiTapeNTM.RunPath.space
      (p.toRunPath.take ⟨min lam p.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)

/-- Cumulative computational cost (Equation 1) of a `Cslib` multi-tape Turing machine computation
path `p` over its `p.length` steps. -/
noncomputable def tmComputationalCost (descBits cellBits : ℕ)
    (p : tm.ComputationPath input) : ℝ≥0 :=
  computationalCost (fun lam ↦ (tmStepInfo descBits cellBits p lam : ℝ≥0)) p.length

/-- Step-`lam` space of a prefix is bounded by the total space of the computation path. -/
theorem tmStepInfo_le_total (descBits cellBits : ℕ)
    (p : tm.ComputationPath input) (lam : ℕ) :
    tmStepInfo descBits cellBits p lam ≤ descBits + cellBits * p.space := by
  unfold tmStepInfo Turing.MultiTapeNTM.ComputationPath.space
  have htake :
      Turing.MultiTapeNTM.RunPath.space
          (p.toRunPath.take ⟨min lam p.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) ≤
        Turing.MultiTapeNTM.RunPath.space p.toRunPath := by
    apply Turing.MultiTapeNTM.RunPath.space_le_of_subset
    intro c hc
    obtain ⟨j, rfl⟩ := hc
    exact ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.min_le_right _ _))⟩, rfl⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_left cellBits htake) descBits

/-- A space-`s`-bounded deterministic multi-tape Turing machine run incurs cumulative cost at most
`p.length * (descBits + cellBits * s)`. -/
theorem tmComputationalCost_le_of_runsInSpace (descBits cellBits s : ℕ)
    (hs : tm.RunsInSpace input s) (p : tm.ComputationPath input) :
    tmComputationalCost descBits cellBits p ≤
      (p.length : ℝ≥0) * ((descBits : ℝ≥0) + (cellBits : ℝ≥0) * (s : ℝ≥0)) := by
  unfold tmComputationalCost
  apply computationalCost_le_mul_of_le
  intro lam _
  have h1 : tmStepInfo descBits cellBits p lam ≤ descBits + cellBits * s :=
    (tmStepInfo_le_total descBits cellBits p lam).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left cellBits (hs p)) descBits)
  exact_mod_cast h1

/-- Every deterministic multi-tape Turing machine run incurs at least `p.length * descBits` cost
from maintaining its finite-state description at every step. -/
theorem mul_descBits_le_tmComputationalCost (descBits cellBits : ℕ)
    (p : tm.ComputationPath input) :
    (p.length : ℝ≥0) * (descBits : ℝ≥0) ≤ tmComputationalCost descBits cellBits p := by
  unfold tmComputationalCost
  apply mul_le_computationalCost_of_le
  intro lam _
  have hle : descBits ≤ tmStepInfo descBits cellBits p lam := Nat.le_add_right _ _
  exact_mod_cast hle

/-- Recall of `Cslib`'s exponential storage bound for space-bounded multi-tape Turing machines
(`Turing.MultiTapeTM.encard_storages_le_pow`), bounding the number of distinct reachable storage
states of a space-bounded attacker machine. -/
theorem attacker_tm_storages_le_pow [Finite Symbol] [Finite State]
    (m : Turing.MultiTapeTM k Symbol State) :
    ∃ a c : ℕ, ∀ (inp : List Symbol) (s : ℕ),
      m.RunsInSpace inp s →
      (Set.range fun p : m.ComputationPath inp ↦ p.last.storage).encard ≤
        (a : ℕ∞) * (2 : ℕ∞) ^ (c * s) :=
  m.encard_storages_le_pow

end MultiTapeTM

/-! ### Efficient Emulation (`main.tex:264-268`) -/

/-- A device `E` efficiently emulates a target device `T` via simulation map `sim : T → E` if
every target computation of step count `stepsT t` and cost `costT t` is emulated with cost bounded
by a linear function of `costT t` and `stepsT t`, and step count bounded linearly in `stepsT t`
(`main.tex:266-268`). -/
def IsEfficientEmulation {T E : Type*}
    (stepsT : T → ℕ) (costT : T → ℝ≥0)
    (stepsE : E → ℕ) (costE : E → ℝ≥0)
    (sim : T → E) : Prop :=
  ∃ (a b c m d : ℝ≥0), ∀ t : T,
    costE (sim t) ≤ a * costT t + b * (stepsT t : ℝ≥0) + c ∧
    (stepsE (sim t) : ℝ≥0) ≤ m * (stepsT t : ℝ≥0) + d

/-- Characterization of `IsEfficientEmulation` in terms of explicit linear overhead constants. -/
theorem isEfficientEmulation_iff {T E : Type*}
    (stepsT : T → ℕ) (costT : T → ℝ≥0)
    (stepsE : E → ℕ) (costE : E → ℝ≥0)
    (sim : T → E) :
    IsEfficientEmulation stepsT costT stepsE costE sim ↔
      ∃ (a b c m d : ℝ≥0), ∀ t : T,
        costE (sim t) ≤ a * costT t + b * (stepsT t : ℝ≥0) + c ∧
        (stepsE (sim t) : ℝ≥0) ≤ m * (stepsT t : ℝ≥0) + d :=
  Iff.rfl

/-- Every computational device efficiently emulates itself with unit overhead. -/
theorem isEfficientEmulation_refl {T : Type*} (stepsT : T → ℕ) (costT : T → ℝ≥0) :
    IsEfficientEmulation stepsT costT stepsT costT id :=
  ⟨1, 0, 0, 1, 0, fun t ↦ by simp⟩

/-- Composition of efficient emulators is an efficient emulator. -/
theorem IsEfficientEmulation.trans {T E F : Type*}
    {stepsT : T → ℕ} {costT : T → ℝ≥0}
    {stepsE : E → ℕ} {costE : E → ℝ≥0}
    {stepsF : F → ℕ} {costF : F → ℝ≥0}
    {sim₁ : T → E} {sim₂ : E → F}
    (h₁ : IsEfficientEmulation stepsT costT stepsE costE sim₁)
    (h₂ : IsEfficientEmulation stepsE costE stepsF costF sim₂) :
    IsEfficientEmulation stepsT costT stepsF costF (sim₂ ∘ sim₁) := by
  obtain ⟨a₁, b₁, c₁, m₁, d₁, h1⟩ := h₁
  obtain ⟨a₂, b₂, c₂, m₂, d₂, h2⟩ := h₂
  refine ⟨a₂ * a₁, a₂ * b₁ + b₂ * m₁, a₂ * c₁ + b₂ * d₁ + c₂, m₂ * m₁, m₂ * d₁ + d₂, fun t ↦ ?_⟩
  obtain ⟨hc1, hs1⟩ := h1 t
  obtain ⟨hc2, hs2⟩ := h2 (sim₁ t)
  constructor
  · calc costF (sim₂ (sim₁ t))
        ≤ a₂ * costE (sim₁ t) + b₂ * (stepsE (sim₁ t) : ℝ≥0) + c₂ := hc2
      _ ≤ a₂ * (a₁ * costT t + b₁ * (stepsT t : ℝ≥0) + c₁) +
            b₂ * (m₁ * (stepsT t : ℝ≥0) + d₁) + c₂ := by gcongr
      _ = (a₂ * a₁) * costT t + (a₂ * b₁ + b₂ * m₁) * (stepsT t : ℝ≥0) +
            (a₂ * c₁ + b₂ * d₁ + c₂) := by ring
  · calc (stepsF (sim₂ (sim₁ t)) : ℝ≥0)
        ≤ m₂ * (stepsE (sim₁ t) : ℝ≥0) + d₂ := hs2
      _ ≤ m₂ * (m₁ * (stepsT t : ℝ≥0) + d₁) + d₂ := by gcongr
      _ = (m₂ * m₁) * (stepsT t : ℝ≥0) + (m₂ * d₁ + d₂) := by ring

/-- Step-wise block simulation theorem for Equation (1): if each target step `lam ∈ [1, steps]` is
emulated by `m` emulator steps whose per-step information is bounded by `α * infoT lam + β`, then
the total emulator cost is bounded linearly in the target cost and step count. -/
theorem computationalCost_blockEmulation_le
    {infoT infoE : ℕ → ℝ≥0} {α β : ℝ≥0} {m steps : ℕ}
    (hstep : ∀ lam ∈ Finset.Icc 1 steps, ∀ r ∈ Finset.Icc 1 m,
      infoE ((lam - 1) * m + r) ≤ α * infoT lam + β) :
    computationalCost infoE (steps * m) ≤
      ((m : ℝ≥0) * α) * computationalCost infoT steps + ((m : ℝ≥0) * β) * (steps : ℝ≥0) := by
  induction steps with
  | zero => simp
  | succ k ih =>
    have hsplit : (k + 1) * m = k * m + m := by ring
    rw [hsplit, computationalCost_add_steps, computationalCost_succ]
    have ih' : computationalCost infoE (k * m) ≤
        ((m : ℝ≥0) * α) * computationalCost infoT k + ((m : ℝ≥0) * β) * (k : ℝ≥0) :=
      ih fun lam hlam r hr ↦ hstep lam
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hlam).1,
          Nat.le_succ_of_le (Finset.mem_Icc.mp hlam).2⟩) r hr
    have hblock : computationalCost (fun r ↦ infoE (k * m + r)) m ≤
        (m : ℝ≥0) * (α * infoT (k + 1) + β) := by
      apply computationalCost_le_mul_of_le
      intro r hr
      have hk1 : k + 1 ∈ Finset.Icc 1 (k + 1) :=
        Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩
      simpa [Nat.add_sub_cancel] using hstep (k + 1) hk1 r hr
    calc computationalCost infoE (k * m) + computationalCost (fun r ↦ infoE (k * m + r)) m
        ≤ (((m : ℝ≥0) * α) * computationalCost infoT k + ((m : ℝ≥0) * β) * (k : ℝ≥0)) +
            (m : ℝ≥0) * (α * infoT (k + 1) + β) := add_le_add ih' hblock
      _ = ((m : ℝ≥0) * α) * (computationalCost infoT k + infoT (k + 1)) +
            ((m : ℝ≥0) * β) * ((k + 1 : ℕ) : ℝ≥0) := by
          push_cast
          ring

/-! ### Attacker–Environment Play Model (`main.tex:174-248`) -/

/-- The four classes of moves available to the Attacker in the cryptanalytic game
(`main.tex:223-229`). -/
inductive AttackerMoveKind : Type
  /-- General information requests (`main.tex:225`). -/
  | generalInfo
  /-- Structural requests: recruiting or decommissioning daughter UTMs (`main.tex:226, 230-232`). -/
  | structural
  /-- Encryption requests: gathering plaintexts and ciphertexts (`main.tex:227, 233`). -/
  | encryption
  /-- Challenges: attacker-initiated moves to prove compromise (`main.tex:228, 235-240`). -/
  | challenge
  deriving DecidableEq, Repr

/-- An interactive Attacker–Environment execution trace of `steps` steps satisfying the
forward-only ("access once") run-tape discipline and wait-state synchronization rule
(`main.tex:185-241`). -/
@[ext]
structure AttackTrace where
  /-- Total number of computational steps `Λ`. -/
  steps : ℕ
  /-- Class of attacker move at each step. -/
  moveKind : Fin steps → AttackerMoveKind
  /-- Position of the attacker's reading head on the run tape before each step and at the end. -/
  runHead : Fin (steps + 1) → ℕ
  /-- Access-once discipline: the attacker's run-tape reading head moves forward only
  (`main.tex:189-190`). -/
  runHead_mono : Monotone runHead
  /-- Whether the attacker is in the `wait` (sleep) state at each configuration (`main.tex:200`). -/
  waiting : Fin (steps + 1) → Bool
  /-- Whether the environment writes a response move on the run tape at step `t`. -/
  envResponded : Fin steps → Bool
  /-- The environment writes to the run tape only when the attacker has entered the `wait` state
  (`main.tex:198-203`). -/
  env_response_requires_wait : ∀ t : Fin steps, envResponded t = true → waiting t.castSucc = true
  /-- Total stored information `I_Dev(λ)` across active attacker UTMs at step `λ`. -/
  stepInfo : ℕ → ℝ≥0

/-- Total computational cost of an `AttackTrace` under Equation (1). -/
noncomputable def AttackTrace.totalCost (tr : AttackTrace) : ℝ≥0 :=
  computationalCost tr.stepInfo tr.steps

/-- Every run-tape head position during a trace is bounded by the final head position. -/
theorem AttackTrace.runHead_le_last (tr : AttackTrace) (i : Fin (tr.steps + 1)) :
    tr.runHead i ≤ tr.runHead (Fin.last tr.steps) :=
  tr.runHead_mono (Fin.le_last i)

/-- Every intermediate run-tape head position is at least the initial head position. -/
theorem AttackTrace.runHead_zero_le (tr : AttackTrace) (i : Fin (tr.steps + 1)) :
    tr.runHead 0 ≤ tr.runHead i :=
  tr.runHead_mono (Fin.zero_le i)

/-- If the attacker strictly advances the reading head at every step, then no run-tape cell is
ever visited twice (`main.tex:189-190`). -/
theorem AttackTrace.runHead_injective_of_strict (tr : AttackTrace)
    (hstrict : ∀ t : Fin tr.steps, tr.runHead t.castSucc < tr.runHead t.succ) :
    Function.Injective tr.runHead := by
  have hsm : StrictMono tr.runHead := Fin.strictMono_iff_lt_succ.mpr hstrict
  exact hsm.injective

/-! ### Budget-Bounded Execution and Shannon's Work Function (`main.tex:582-599`) -/

/-- Remaining attacker budget after `n` steps of step-by-step resource subtraction starting from
initial budget `budget`; returns `none` as soon as the budget is depleted before a step
(`main.tex:583-585`). -/
noncomputable def remainingBudget (budget : ℝ≥0) (info : ℕ → ℝ≥0) : ℕ → Option ℝ≥0
  | 0 => some budget
  | n + 1 =>
    (remainingBudget budget info n).bind fun rem ↦
      if info (n + 1) ≤ rem then some (rem - info (n + 1)) else none

/-- Zero steps leave the full initial budget intact. -/
@[simp]
theorem remainingBudget_zero (budget : ℝ≥0) (info : ℕ → ℝ≥0) :
    remainingBudget budget info 0 = some budget := by
  unfold remainingBudget
  rfl

/-- Operational step-by-step budget subtraction succeeds with remainder `r` if and only if the
cumulative Equation (1) cost does not exceed `budget` and `r = budget - C`
(`main.tex:583-585`). -/
theorem remainingBudget_eq_some_iff (budget : ℝ≥0) (info : ℕ → ℝ≥0) (n : ℕ) (r : ℝ≥0) :
    remainingBudget budget info n = some r ↔
      computationalCost info n ≤ budget ∧ r = budget - computationalCost info n := by
  induction n generalizing r with
  | zero =>
    simp only [remainingBudget_zero, Option.some.injEq, computationalCost_zero, zero_le,
      tsub_zero, true_and, eq_comm]
  | succ k ih =>
    simp only [remainingBudget, Option.bind_eq_some_iff, computationalCost_succ]
    constructor
    · rintro ⟨rem, hrem, hstep⟩
      obtain ⟨hcost, rfl⟩ := (ih rem).mp hrem
      split_ifs at hstep with hle
      · simp only [Option.some.injEq] at hstep
        refine ⟨?_, ?_⟩
        · exact le_trans (add_le_add le_rfl hle) (add_tsub_cancel_of_le hcost).le
        · rw [← hstep, tsub_tsub]
    · rintro ⟨hcost, rfl⟩
      have hk : computationalCost info k ≤ budget := le_trans le_self_add hcost
      refine ⟨budget - computationalCost info k, (ih _).mpr ⟨hk, rfl⟩, ?_⟩
      have hle : info (k + 1) ≤ budget - computationalCost info k :=
        le_tsub_of_add_le_left hcost
      simp only [hle, ↓reduceIte, tsub_tsub]

/-- An attacker avoids budget depletion across `n` steps if and only if the cumulative cost
does not exceed the allocated budget (`main.tex:583-585`). -/
theorem remainingBudget_isSome_iff (budget : ℝ≥0) (info : ℕ → ℝ≥0) (n : ℕ) :
    (remainingBudget budget info n).isSome ↔ computationalCost info n ≤ budget := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨r, hr⟩
    exact ((remainingBudget_eq_some_iff budget info n r).mp hr).1
  · intro h
    exact ⟨budget - computationalCost info n,
      (remainingBudget_eq_some_iff budget info n _).mpr ⟨h, rfl⟩⟩

/-- A challenge with winning predicate `Wins` on strategies `S` of cost `cost` is winnable within
a finite budget `budget` if some winning strategy has cost at most `budget` (`main.tex:585-588`). -/
def WinnableWithinBudget {S : Type*} (cost : S → ℝ≥0) (Wins : S → Prop) (budget : ℝ≥0) : Prop :=
  ∃ s : S, Wins s ∧ cost s ≤ budget

/-- Shannon's cryptanalysis work function (cryptographic strength): the infimum in `ℝ≥0∞` of
the costs of all winning attack strategies, equal to `⊤` when no attack wins
(`main.tex:586-589`). -/
noncomputable def workFunction {S : Type*} (cost : S → ℝ≥0) (Wins : S → Prop) : ℝ≥0∞ :=
  ⨅ (s : S) (_ : Wins s), (cost s : ℝ≥0∞)

/-- Any winning attack strategy provides an upper bound on the work function. -/
theorem workFunction_le_of_wins {S : Type*} {cost : S → ℝ≥0} {Wins : S → Prop} {s : S}
    (hs : Wins s) : workFunction cost Wins ≤ (cost s : ℝ≥0∞) :=
  iInf₂_le s hs

/-- Universal characterization of lower bounds on `workFunction`. -/
theorem le_workFunction_iff {S : Type*} {cost : S → ℝ≥0} {Wins : S → Prop} {x : ℝ≥0∞} :
    x ≤ workFunction cost Wins ↔ ∀ s : S, Wins s → x ≤ (cost s : ℝ≥0∞) :=
  le_iInf₂_iff

/-- The work function is infinite (`⊤`) if and only if no strategy wins the challenge. -/
theorem workFunction_eq_top_iff {S : Type*} {cost : S → ℝ≥0} {Wins : S → Prop} :
    workFunction cost Wins = ⊤ ↔ ∀ s : S, ¬ Wins s := by
  rw [eq_top_iff, le_workFunction_iff]
  constructor
  · intro h s hs
    have htop := h s hs
    exact ENNReal.coe_ne_top (top_le_iff.mp htop)
  · intro h s hs
    exact (h s hs).elim

/-- The work function is finite (`< ⊤`) if and only if at least one winning strategy exists. -/
theorem workFunction_lt_top_iff_exists_wins {S : Type*} {cost : S → ℝ≥0} {Wins : S → Prop} :
    workFunction cost Wins < ⊤ ↔ ∃ s : S, Wins s := by
  rw [lt_top_iff_ne_top, ne_eq, workFunction_eq_top_iff]
  push Not
  rfl

/-- Infinite-budget universality limit: a challenge is winnable for some finite budget if and only
if it is winnable by an unbounded attacker (`main.tex:588-589`). -/
theorem exists_budget_winnable_iff {S : Type*} {cost : S → ℝ≥0} {Wins : S → Prop} :
    (∃ B : ℝ≥0, WinnableWithinBudget cost Wins B) ↔ ∃ s : S, Wins s := by
  constructor
  · rintro ⟨_, s, hs, _⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨cost s, s, hs, le_rfl⟩

/-- Infinite-budget universality in terms of `workFunction`: some finite budget suffices if and
only if the work function is finite (`< ⊤`). -/
theorem exists_budget_winnable_iff_workFunction_lt_top {S : Type*}
    {cost : S → ℝ≥0} {Wins : S → Prop} :
    (∃ B : ℝ≥0, WinnableWithinBudget cost Wins B) ↔ workFunction cost Wins < ⊤ :=
  exists_budget_winnable_iff.trans workFunction_lt_top_iff_exists_wins.symm

/-- No attack can win with a budget strictly below the work function. -/
theorem not_winnableWithinBudget_of_lt_workFunction {S : Type*}
    {cost : S → ℝ≥0} {Wins : S → Prop} {B : ℝ≥0}
    (hB : (B : ℝ≥0∞) < workFunction cost Wins) :
    ¬ WinnableWithinBudget cost Wins B := by
  rintro ⟨s, hs, hle⟩
  have h1 : workFunction cost Wins ≤ (cost s : ℝ≥0∞) := workFunction_le_of_wins hs
  have h2 : (cost s : ℝ≥0∞) ≤ (B : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hle
  exact not_lt_of_ge (h1.trans h2) hB

/-- Any budget strictly exceeding the work function suffices to win the challenge. -/
theorem winnableWithinBudget_of_workFunction_lt {S : Type*}
    {cost : S → ℝ≥0} {Wins : S → Prop} {B : ℝ≥0}
    (hB : workFunction cost Wins < (B : ℝ≥0∞)) :
    WinnableWithinBudget cost Wins B := by
  unfold workFunction at hB
  rw [iInf_lt_iff] at hB
  obtain ⟨s, hs⟩ := hB
  rw [iInf_lt_iff] at hs
  obtain ⟨hw, hlt⟩ := hs
  exact ⟨s, hw, (ENNReal.coe_lt_coe.mp hlt).le⟩

/-- Stronger winning conditions yield a larger (or equal) work function. -/
theorem workFunction_mono_wins {S : Type*} {cost : S → ℝ≥0} {Wins₁ Wins₂ : S → Prop}
    (h : ∀ s, Wins₂ s → Wins₁ s) :
    workFunction cost Wins₁ ≤ workFunction cost Wins₂ :=
  le_workFunction_iff.mpr fun s hs ↦ workFunction_le_of_wins (h s hs)

/-- Pointwise smaller attack costs yield a smaller (or equal) work function. -/
theorem workFunction_mono_cost {S : Type*} {cost₁ cost₂ : S → ℝ≥0} {Wins : S → Prop}
    (h : ∀ s, Wins s → cost₁ s ≤ cost₂ s) :
    workFunction cost₁ Wins ≤ workFunction cost₂ Wins :=
  le_workFunction_iff.mpr fun s hs ↦
    (workFunction_le_of_wins hs).trans (ENNReal.coe_le_coe.mpr (h s hs))

/-! ### Brute-Force Key-Search Budgets (`main.tex:396-398, 591-594`) -/

/-- Worst-case brute-force budget to test all `2^k` keys of length `k` bits when testing a single
key costs `keyCost` (`main.tex:592-594`). -/
noncomputable def bruteForceWorstCaseCost (keyCost : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  keyCost * (2 : ℝ≥0) ^ k

/-- Exact expected cost of sequential brute-force search over a uniformly random `k`-bit key
without replacement: `keyCost * (2^k + 1) / 2`. -/
noncomputable def bruteForceAvgCostExact (keyCost : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  keyCost * (((2 : ℝ≥0) ^ k + 1) / 2)

/-- Leading-term average brute-force cost `keyCost * 2^(k - 1)` used in Equation (2)
(`main.tex:396-401`). -/
noncomputable def bruteForceAvgCostApprox (keyCost : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  keyCost * (2 : ℝ≥0) ^ (k - 1)

/-- Multiplicative scaling of worst-case brute-force cost in the per-key cost. -/
theorem bruteForceWorstCaseCost_eq (keyCost : ℝ≥0) (k : ℕ) :
    bruteForceWorstCaseCost keyCost k = keyCost * (2 : ℝ≥0) ^ k := by
  unfold bruteForceWorstCaseCost
  rfl

/-- Multiplicative scaling of approximate average brute-force cost in the per-key cost. -/
theorem bruteForceAvgCostApprox_eq (keyCost : ℝ≥0) (k : ℕ) :
    bruteForceAvgCostApprox keyCost k = keyCost * (2 : ℝ≥0) ^ (k - 1) := by
  unfold bruteForceAvgCostApprox
  rfl

/-- Scaling the per-key cost scales the approximate average brute-force cost by the same factor. -/
theorem bruteForceAvgCostApprox_mul_left (c keyCost : ℝ≥0) (k : ℕ) :
    bruteForceAvgCostApprox (c * keyCost) k = c * bruteForceAvgCostApprox keyCost k := by
  unfold bruteForceAvgCostApprox
  ring

/-- The exact mean cost of testing keys `1, 2, …, 2^k` sequentially over a uniform `k`-bit key
space equals `bruteForceAvgCostExact keyCost k`. -/
theorem bruteForceAvgCostExact_eq_mean (keyCost : ℝ≥0) (k : ℕ) :
    (∑ i : Fin (2 ^ k), ((i.val + 1 : ℕ) : ℝ≥0) * keyCost) / ((2 ^ k : ℕ) : ℝ≥0) =
      bruteForceAvgCostExact keyCost k := by
  have hsum2 : ∀ N : ℕ, 2 * ∑ j ∈ Finset.range N, (j + 1) = N * (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hsumNN :
      ∑ i : Fin (2 ^ k), ((i.val + 1 : ℕ) : ℝ≥0) =
        ((2 ^ k : ℕ) : ℝ≥0) * (((2 : ℝ≥0) ^ k + 1) / 2) := by
    have hnat : (2 : ℝ≥0) * ∑ i : Fin (2 ^ k), ((i.val + 1 : ℕ) : ℝ≥0) =
        ((2 ^ k : ℕ) : ℝ≥0) * ((2 : ℝ≥0) ^ k + 1) := by
      have hfin : ∑ i : Fin (2 ^ k), (i.val + 1) = ∑ j ∈ Finset.range (2 ^ k), (j + 1) :=
        Fin.sum_univ_eq_sum_range (fun j ↦ j + 1) (2 ^ k)
      have hcast := congrArg (fun x : ℕ ↦ (x : ℝ≥0)) (hsum2 (2 ^ k))
      rw [← hfin] at hcast
      push_cast at hcast
      simpa using hcast
    have h2 : (2 : ℝ≥0) ≠ 0 := by norm_num
    rw [← mul_div_assoc, eq_div_iff h2, mul_comm _ (2 : ℝ≥0), hnat]
  rw [← Finset.sum_mul, hsumNN]
  unfold bruteForceAvgCostExact
  have hpos : ((2 ^ k : ℕ) : ℝ≥0) ≠ 0 := by positivity
  rw [mul_assoc, mul_div_cancel_left₀ _ hpos, mul_comm]

/-- For `k ≥ 1`, the exact average brute-force cost exceeds the paper's `keyCost * 2^(k - 1)`
approximation by exactly `keyCost / 2`. -/
theorem bruteForceAvgCostExact_eq_approx_add (keyCost : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    bruteForceAvgCostExact keyCost k = bruteForceAvgCostApprox keyCost k + keyCost / 2 := by
  unfold bruteForceAvgCostExact bruteForceAvgCostApprox
  apply NNReal.coe_injective
  push_cast
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  rw [hpow]
  ring

/-- For `k ≥ 1`, the worst-case brute-force cost is twice the average `2^(k - 1)` cost. -/
theorem bruteForceWorstCaseCost_eq_two_mul_approx (keyCost : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    bruteForceWorstCaseCost keyCost k = 2 * bruteForceAvgCostApprox keyCost k := by
  unfold bruteForceWorstCaseCost bruteForceAvgCostApprox
  have hpow : (2 : ℝ≥0) ^ k = 2 * (2 : ℝ≥0) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  rw [hpow]
  ring

/-! ### Non-Degenerate Joint Witnesses -/

/-- Unconditional non-degenerate witness for `AttackTrace`, `remainingBudget`, and `workFunction`:
a 4-step interactive play exercising all four `AttackerMoveKind` classes with strictly advancing
run-tape head, valid wait-state response synchronization, and exact positive finite work function
(`cost = 100`). -/
theorem costModel_nonvacuity_witness :
    ∃ (tr : AttackTrace) (B : ℝ≥0),
      tr.steps = 4 ∧
      Function.Injective tr.runHead ∧
      (∀ k : AttackerMoveKind, ∃ t : Fin tr.steps, tr.moveKind t = k) ∧
      tr.totalCost = 100 ∧
      remainingBudget B tr.stepInfo tr.steps = some 20 ∧
      workFunction AttackTrace.totalCost (fun x ↦ x = tr) = (100 : ℝ≥0∞) := by
  let tr : AttackTrace :=
    { steps := 4
      moveKind := ![.generalInfo, .structural, .encryption, .challenge]
      runHead := fun i ↦ i.val
      runHead_mono := fun _ _ h ↦ h
      waiting := fun i ↦ i.val == 2
      envResponded := fun t ↦ t.val == 2
      env_response_requires_wait := fun t ht ↦ by simpa using ht
      stepInfo := fun _ ↦ 25 }
  refine ⟨tr, 120, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact tr.runHead_injective_of_strict fun t ↦ Nat.lt_succ_self t.val
  · intro k
    cases k with
    | generalInfo => exact ⟨0, rfl⟩
    | structural => exact ⟨1, rfl⟩
    | encryption => exact ⟨2, rfl⟩
    | challenge => exact ⟨3, rfl⟩
  · change computationalCost (fun _ ↦ 25) 4 = 100
    rw [computationalCost_const]
    norm_num
  · rw [remainingBudget_eq_some_iff]
    have hcost : computationalCost tr.stepInfo tr.steps = 100 := by
      change computationalCost (fun _ ↦ 25) 4 = 100
      rw [computationalCost_const]
      norm_num
    rw [hcost]
    refine ⟨by norm_num, ?_⟩
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (by norm_num)]
    norm_num
  · have htr : tr.totalCost = 100 := by
      change computationalCost (fun _ ↦ 25) 4 = 100
      rw [computationalCost_const]
      norm_num
    apply le_antisymm
    · calc workFunction AttackTrace.totalCost (fun x ↦ x = tr)
          ≤ (tr.totalCost : ℝ≥0∞) := workFunction_le_of_wins rfl
        _ = (100 : ℝ≥0∞) := by rw [htr]; norm_num
    · rw [le_workFunction_iff]
      rintro s rfl
      rw [htr]
      norm_num

end Papers.arxiv_1003_2123
