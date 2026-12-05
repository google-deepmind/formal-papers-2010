module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Kellam Meyer, "Cryptographic
   Implications for Artificially Mediated Games", arXiv:1001.0054,
   https://arxiv.org/abs/1001.0054. Original paper copyright (c) 2010 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Bimatrix.CorrelatedPolytope
public import CslibFrontier.GameTheory.Bimatrix.CostGame
public import CslibFrontier.GameTheory.Strategic.Correlated
public import CslibFrontier.GameTheory.Strategic.Nash
public import CslibFrontier.GameTheory.Strategic.Payoff
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Artificially Mediated Games (`arXiv:1001.0054`)

This module defines the game-theoretic carriers for the formalization of Thomas Kellam Meyer,
*Cryptographic Implications for Artificially Mediated Games* (`arXiv:1001.0054`), built directly on
the canonical `CslibFrontier.GameTheory` normal-form, bimatrix, Nash, and correlated-equilibrium
interfaces.

## Main definitions

* `Papers.arxiv_1001_0054.NormalFormGame`: non-cooperative normal-form game
  `X = {(S_i), (u_i)}` (`paper.md:22`), reusing `Cslib.GameTheory.PayoffGame`.
* `Papers.arxiv_1001_0054.expectedPayoff`, `Papers.arxiv_1001_0054.mixedExpectedPayoff`,
  `Papers.arxiv_1001_0054.mixedDeviationPayoff`: expected utilities under correlated and product
  distributions.
* `Papers.arxiv_1001_0054.IsMixedNash`, `Papers.arxiv_1001_0054.IsCorrelatedEquilibrium`,
  `Papers.arxiv_1001_0054.IsApproxCorrelatedEquilibrium`: mixed Nash, correlated, and approximate
  correlated equilibria bridged directly to `Cslib.GameTheory.CostGame`.
* `Papers.arxiv_1001_0054.nashEquilibria`, `Papers.arxiv_1001_0054.equilibriumStrategies`,
  `Papers.arxiv_1001_0054.correlatedEquilibria`, `Papers.arxiv_1001_0054.IsSolvable`: the sets
  `Ξ`, `E_i`, `Ω`, and Nash's solvability (interchangeability) condition (`paper.md:40`).
* `Papers.arxiv_1001_0054.MediatedGame`, `Papers.arxiv_1001_0054.marginalProb`,
  `Papers.arxiv_1001_0054.condExpectedPayoff`, `Papers.arxiv_1001_0054.FullProfileCond`:
  mediated games `Ψ` and conditional expected utility (`paper.md:24-27`).
* `Papers.arxiv_1001_0054.SignalStructure`, `Papers.arxiv_1001_0054.canonicalSignalStructure`,
  `Papers.arxiv_1001_0054.signalExtensionGame`, `Papers.arxiv_1001_0054.inducedOutcomeDist`:
  private-signal extension `Γ` (`paper.md:33-38`).
* `Papers.arxiv_1001_0054.IsPureMinimaxProfile`: pure minimax punishment profile `m_{-i}` against
  player `i` (`paper.md:65`).
* `Papers.arxiv_1001_0054.ArtificialMediator`, `Papers.arxiv_1001_0054.UnfairPlayerStrategy`,
  `Papers.arxiv_1001_0054.UnfairTwoPlayerStrat`: cryptographic mediator protocol and two-player
  unfair-game strategy carriers (`paper.md:56-65`).
* `Papers.arxiv_1001_0054.bimatrixToNormalForm`: bridge from `Cslib.GameTheory.BimatrixGame` to
  two-player `NormalFormGame`.
-/

public section

namespace Papers.arxiv_1001_0054

open Cslib.GameTheory
open Finset Function

/-- A non-cooperative normal-form game `X = {(S_i)_{i ∈ ι}, (u_i)_{i ∈ ι}}` (`paper.md:22`),
represented directly by `Cslib.GameTheory.PayoffGame`. -/
abbrev NormalFormGame := Cslib.GameTheory.PayoffGame

section PayoffBridge

variable {ι : Type*} {S : ι → Type*}

/-- The expected payoff `E_{s ∼ D}[u_i(s)]` of player `i` under a finitely supported outcome
distribution `D` (`paper.md:24-25`). -/
def expectedPayoff (G : NormalFormGame ι S) (D : Convexity.StdSimplex ℝ (∀ j, S j)) (i : ι) : ℝ :=
  D.weights.sum fun s w => w * G.payoff i s

/-- Expansion of `expectedPayoff` as a `Finsupp.sum` over the support of `D`. -/
theorem expectedPayoff_eq_finsupp_sum (G : NormalFormGame ι S)
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) (i : ι) :
    expectedPayoff G D i = D.weights.sum fun s w => w * G.payoff i s := by
  rfl

/-- Under a correlated distribution `D`, `expectedPayoff` is the negation of the corresponding
`CostGame` expected cost. -/
theorem expectedPayoff_eq_neg_cost (G : NormalFormGame ι S)
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) (i : ι) :
    expectedPayoff G D i = -(D.weights.sum fun s w => w * G.toCostGame.cost i s) := by
  simp only [expectedPayoff, PayoffGame.toCostGame_cost, mul_neg, neg_neg, Finsupp.sum,
    Finset.sum_neg_distrib]

/-- Under a correlated distribution `D` on a finite profile space, `expectedPayoff` expands as a
sum over all profiles. -/
theorem expectedPayoff_eq_sum [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : NormalFormGame ι S) (D : Convexity.StdSimplex ℝ (∀ j, S j)) (i : ι) :
    expectedPayoff G D i = ∑ s, D.weights s * G.payoff i s := by
  exact Finsupp.sum_fintype _ _ fun _ => zero_mul _

/-- Expected payoff of player `i` under an independent mixed strategy profile `p`. -/
def mixedExpectedPayoff [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : NormalFormGame ι S) (p : ∀ j, S j → ℝ) (i : ι) : ℝ :=
  -G.toCostGame.expectedCost p i

/-- Negated-cost characterization of `mixedExpectedPayoff`. -/
theorem mixedExpectedPayoff_eq_neg_expectedCost [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : NormalFormGame ι S) (p : ∀ j, S j → ℝ) (i : ι) :
    mixedExpectedPayoff G p i = -G.toCostGame.expectedCost p i := by
  rfl

/-- Expected payoff of player `i` when playing pure strategy `a` against the other players'
independent mixed strategies in `p`. -/
def mixedDeviationPayoff [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : NormalFormGame ι S) (p : ∀ j, S j → ℝ) (i : ι) (a : S i) : ℝ :=
  -G.toCostGame.deviationCost p i a

/-- Explicit product-weight sum formula for `mixedExpectedPayoff`. -/
theorem mixedExpectedPayoff_eq_sum [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : NormalFormGame ι S) (p : ∀ j, S j → ℝ) (i : ι) :
    mixedExpectedPayoff G p i = ∑ s, productWeight p s * G.payoff i s := by
  simp only [mixedExpectedPayoff, CostGame.expectedCost_def, PayoffGame.toCostGame_cost, mul_neg,
    Finset.sum_neg_distrib, neg_neg]

/-- Explicit product-weight sum formula for `mixedDeviationPayoff`. -/
theorem mixedDeviationPayoff_eq_sum [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : NormalFormGame ι S) (p : ∀ j, S j → ℝ) (i : ι) (a : S i) :
    mixedDeviationPayoff G p i a = ∑ s, productWeight p s * G.payoff i (update s i a) := by
  simp only [mixedDeviationPayoff, CostGame.deviationCost_def, PayoffGame.toCostGame_cost,
    mul_neg, Finset.sum_neg_distrib, neg_neg]

/-- A profile `p` of mixed strategies is a **mixed Nash equilibrium** of `G` (`paper.md:40`),
defined directly via `Cslib.GameTheory.CostGame.IsMixedNash` on `G.toCostGame`. -/
def IsMixedNash [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : NormalFormGame ι S) (p : ∀ j, S j → ℝ) : Prop :=
  G.toCostGame.IsMixedNash p

/-- Utility-maximization characterization of mixed Nash equilibria. -/
theorem isMixedNash_iff [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : NormalFormGame ι S) {p : ∀ j, S j → ℝ} :
    IsMixedNash G p ↔
      (∀ i, IsMixedStrategy (p i)) ∧
        ∀ i (a : S i), mixedDeviationPayoff G p i a ≤ mixedExpectedPayoff G p i := by
  simp only [IsMixedNash, CostGame.IsMixedNash, mixedDeviationPayoff, mixedExpectedPayoff,
    neg_le_neg_iff]

/-- Direct equivalence between `IsMixedNash G p` and `G.toCostGame.IsMixedNash p`. -/
theorem isMixedNash_toCostGame_iff [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : NormalFormGame ι S) {p : ∀ j, S j → ℝ} :
    IsMixedNash G p ↔ G.toCostGame.IsMixedNash p :=
  Iff.rfl

/-- A finitely supported distribution `D` on action profiles is a **correlated equilibrium** of `G`
(`paper.md:25-27`), defined via `Cslib.GameTheory.CostGame.IsCorrelatedEquilibrium` on
`G.toCostGame`. -/
def IsCorrelatedEquilibrium [DecidableEq ι] (G : NormalFormGame ι S)
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) : Prop :=
  G.toCostGame.IsCorrelatedEquilibrium D

/-- Direct equivalence between `IsCorrelatedEquilibrium G D` and
`G.toCostGame.IsCorrelatedEquilibrium D`. -/
theorem isCorrelatedEquilibrium_toCostGame_iff [DecidableEq ι] (G : NormalFormGame ι S)
    {D : Convexity.StdSimplex ℝ (∀ j, S j)} :
    IsCorrelatedEquilibrium G D ↔ G.toCostGame.IsCorrelatedEquilibrium D :=
  Iff.rfl

/-- Switching-function utility-maximization characterization of correlated equilibria: no player `i`
can strictly increase expected payoff by applying a deviation map `δ : S i → S i` to its private
recommendation. -/
theorem isCorrelatedEquilibrium_iff_switching [DecidableEq ι] (G : NormalFormGame ι S)
    {D : Convexity.StdSimplex ℝ (∀ j, S j)} :
    IsCorrelatedEquilibrium G D ↔
      ∀ i (δ : S i → S i),
        D.weights.sum (fun s w => w * G.payoff i (update s i (δ (s i)))) ≤
          expectedPayoff G D i := by
  simp only [IsCorrelatedEquilibrium, CostGame.IsCorrelatedEquilibrium, expectedPayoff,
    PayoffGame.toCostGame_cost, mul_neg, Finsupp.sum, Finset.sum_neg_distrib, neg_le_neg_iff]

/-- An **approximate correlated equilibrium** with additive deviation slack `ε : ι → ℝ`, defined
directly via `Cslib.GameTheory.CostGame.IsApproxCorrelatedEquilibrium` on `G.toCostGame`. -/
def IsApproxCorrelatedEquilibrium [DecidableEq ι] (G : NormalFormGame ι S) (ε : ι → ℝ)
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) : Prop :=
  G.toCostGame.IsApproxCorrelatedEquilibrium ε D

/-- Switching-function utility-maximization characterization of approximate correlated
equilibria. -/
theorem isApproxCorrelatedEquilibrium_iff_switching [DecidableEq ι] (G : NormalFormGame ι S)
    {ε : ι → ℝ} {D : Convexity.StdSimplex ℝ (∀ j, S j)} :
    IsApproxCorrelatedEquilibrium G ε D ↔
      ∀ i (δ : S i → S i),
        D.weights.sum (fun s w => w * G.payoff i (update s i (δ (s i)))) ≤
          expectedPayoff G D i + ε i := by
  simp only [IsApproxCorrelatedEquilibrium, CostGame.IsApproxCorrelatedEquilibrium,
    expectedPayoff, PayoffGame.toCostGame_cost, mul_neg, Finsupp.sum, Finset.sum_neg_distrib]
  refine forall₂_congr fun i δ => ?_
  constructor <;> intro h <;> linarith

/-- Zero-slack approximate correlated equilibria coincide with exact correlated equilibria. -/
theorem isApproxCorrelatedEquilibrium_zero_iff [DecidableEq ι] (G : NormalFormGame ι S)
    {D : Convexity.StdSimplex ℝ (∀ j, S j)} :
    IsApproxCorrelatedEquilibrium G 0 D ↔ IsCorrelatedEquilibrium G D :=
  CostGame.isApproxCorrelatedEquilibrium_zero_iff

/-- The set `Ξ` of all mixed Nash equilibria of `G` (`paper.md:40`). -/
def nashEquilibria [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : NormalFormGame ι S) : Set (∀ j, S j → ℝ) :=
  {p | IsMixedNash G p}

/-- Membership in `nashEquilibria G` is `IsMixedNash G`. -/
@[simp]
theorem mem_nashEquilibria_iff [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    {G : NormalFormGame ι S} {p : ∀ j, S j → ℝ} :
    p ∈ nashEquilibria G ↔ IsMixedNash G p :=
  Iff.rfl

/-- The set `E_i = {π_i(ℓ) : ℓ ∈ Ξ}` of mixed Nash equilibrium strategies of player `i`
(`paper.md:40`, citing Nash [4]). -/
def equilibriumStrategies [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : NormalFormGame ι S) (i : ι) : Set (S i → ℝ) :=
  (fun p : ∀ j, S j → ℝ => p i) '' nashEquilibria G

/-- Characterization of membership in `E_i = equilibriumStrategies G i`. -/
theorem mem_equilibriumStrategies_iff [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    {G : NormalFormGame ι S} {i : ι} {x : S i → ℝ} :
    x ∈ equilibriumStrategies G i ↔ ∃ p, IsMixedNash G p ∧ p i = x :=
  Iff.rfl

/-- The set `Ω` of correlated equilibrium distributions in `(∀ j, S j) → ℝ` (`paper.md:40`). -/
def correlatedEquilibria [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : NormalFormGame ι S) : Set ((∀ j, S j) → ℝ) :=
  {w | IsMixedStrategy w ∧
    ∀ i (δ : S i → S i),
      ∑ s, w s * G.payoff i (update s i (δ (s i))) ≤ ∑ s, w s * G.payoff i s}

/-- Membership characterization for `correlatedEquilibria G`. -/
theorem mem_correlatedEquilibria_iff [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    {G : NormalFormGame ι S} {w : (∀ j, S j) → ℝ} :
    w ∈ correlatedEquilibria G ↔
      IsMixedStrategy w ∧
        ∀ i (δ : S i → S i),
          ∑ s, w s * G.payoff i (update s i (δ (s i))) ≤ ∑ s, w s * G.payoff i s := by
  rfl

/-- `correlatedEquilibria G` equals the correlated-equilibrium polytope of `G.toCostGame`. -/
theorem correlatedEquilibria_eq_toCostGame [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : NormalFormGame ι S) :
    correlatedEquilibria G =
      {w : (∀ j, S j) → ℝ | IsMixedStrategy w ∧
        ∀ i (δ : S i → S i),
          ∑ s, w s * G.toCostGame.cost i s ≤
            ∑ s, w s * G.toCostGame.cost i (update s i (δ (s i)))} := by
  ext w
  simp only [correlatedEquilibria, Set.mem_ofPred_eq, PayoffGame.toCostGame_cost, mul_neg,
    Finset.sum_neg_distrib, neg_le_neg_iff]

/-- Nash's **solvability** (equilibrium interchangeability) condition ([4], 1951, Section 5;
`paper.md:40`): replacing any single player's strategy in a mixed Nash equilibrium `p` by that
player's strategy from another mixed Nash equilibrium `q` yields a mixed Nash equilibrium. -/
def IsSolvable [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : NormalFormGame ι S) : Prop :=
  ∀ ⦃p q : ∀ j, S j → ℝ⦄, IsMixedNash G p → IsMixedNash G q →
    ∀ i, IsMixedNash G (update p i (q i))

/-- Characterization of `IsSolvable G`. -/
theorem isSolvable_iff [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    {G : NormalFormGame ι S} :
    IsSolvable G ↔
      ∀ ⦃p q : ∀ j, S j → ℝ⦄, IsMixedNash G p → IsMixedNash G q →
        ∀ i, IsMixedNash G (update p i (q i)) := by
  rfl

end PayoffBridge

section MediatedGame

variable {ι : Type*} {S : ι → Type*}

/-- A **mediated game** `Ψ` (`paper.md:24-25`) pairs a non-cooperative normal-form game `base` with
a mediator's outcome distribution `dist` over pure action profiles. -/
@[ext]
structure MediatedGame (ι : Type*) (S : ι → Type*) where
  /-- The underlying normal-form game `X`. -/
  base : NormalFormGame ι S
  /-- The probability distribution `D` from which the mediator draws recommendation profiles. -/
  dist : Convexity.StdSimplex ℝ (∀ j, S j)

/-- The marginal probability `Pr_{s ∼ D}[s_i = a]` that the mediator recommends strategy `a` to
player `i`. -/
def marginalProb (D : Convexity.StdSimplex ℝ (∀ j, S j)) (i : ι) [DecidableEq (S i)] (a : S i) :
    ℝ :=
  D.weights.sum fun s w => if s i = a then w else 0

/-- Marginal probabilities are nonnegative. -/
theorem marginalProb_nonneg (D : Convexity.StdSimplex ℝ (∀ j, S j)) (i : ι) [DecidableEq (S i)]
    (a : S i) :
    0 ≤ marginalProb D i a := by
  refine Finsupp.sum_nonneg fun s _ => ?_
  split_ifs
  · exact D.weights_nonneg s
  · exact le_rfl

/-- Every outcome `k` in the support of `D` induces a strictly positive marginal probability for
each player's recommendation `k i`. -/
theorem marginalProb_pos_of_mem_support {D : Convexity.StdSimplex ℝ (∀ j, S j)}
    {k : ∀ j, S j} (hk : k ∈ D.weights.support) (i : ι) [DecidableEq (S i)] :
    0 < marginalProb D i (k i) := by
  have hkpos : 0 < D.weights k := (D.weights_nonneg k).lt_of_ne' (Finsupp.mem_support_iff.1 hk)
  have hle : D.weights k ≤ marginalProb D i (k i) := by
    rw [marginalProb, Finsupp.sum]
    refine le_trans ?_ (Finset.single_le_sum (f := fun s => if s i = k i then D.weights s else 0)
      (fun s _ => by split_ifs <;> [exact D.weights_nonneg s; exact le_rfl]) hk)
    simp
  exact hkpos.trans_le hle

/-- The conditional expected utility `u_i(b, s_{-i}^* | s_i^* = a)` of player `i` playing `b` upon
receiving recommendation `a` from mediator distribution `D`, assuming all other players follow
their recommendations (`paper.md:25-27`). Whenever `a = k i` for `k ∈ D.weights.support`, the
denominator `marginalProb D i a` is strictly positive (`marginalProb_pos_of_mem_support`). -/
noncomputable def condExpectedPayoff [DecidableEq ι] (G : NormalFormGame ι S)
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) (i : ι) [DecidableEq (S i)] (a b : S i) : ℝ :=
  (D.weights.sum fun s w => if s i = a then w * G.payoff i (update s i b) else 0) /
    marginalProb D i a

/-- Multiplying `condExpectedPayoff` by a positive marginal probability clears the denominator. -/
theorem marginalProb_mul_condExpectedPayoff [DecidableEq ι] (G : NormalFormGame ι S)
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) (i : ι) [DecidableEq (S i)] (a b : S i)
    (hpos : 0 < marginalProb D i a) :
    marginalProb D i a * condExpectedPayoff G D i a b =
      D.weights.sum fun s w => if s i = a then w * G.payoff i (update s i b) else 0 := by
  rw [condExpectedPayoff, mul_div_cancel₀ _ hpos.ne']

/-- Comparing conditional expected payoffs at a recommendation `a` with positive marginal
probability is equivalent to comparing the unnormalized weighted sums. -/
theorem condExpectedPayoff_le_iff_of_pos [DecidableEq ι] (G : NormalFormGame ι S)
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) (i : ι) [DecidableEq (S i)] (a b c : S i)
    (hpos : 0 < marginalProb D i a) :
    condExpectedPayoff G D i a b ≤ condExpectedPayoff G D i a c ↔
      (D.weights.sum fun s w => if s i = a then w * G.payoff i (update s i b) else 0) ≤
        (D.weights.sum fun s w => if s i = a then w * G.payoff i (update s i c) else 0) :=
  div_le_div_iff_of_pos_right hpos

/-- Full-profile conditioning predicate: every profile `k` drawn with positive probability from `D`
satisfies `u_i(a, k_{-i}) ≤ u_i(k)` for all players `i` and deviations `a`. Used to formalize the
distinction between recommendation-conditioned and full-profile-conditioned readings of Theorem One
(`paper.md:27`). -/
def FullProfileCond [DecidableEq ι] (G : NormalFormGame ι S)
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) : Prop :=
  ∀ k ∈ D.weights.support, ∀ i (a : S i), G.payoff i (update k i a) ≤ G.payoff i k

/-- Equivalence between `FullProfileCond G D` and requiring every profile in the support of `D` to
be a pure Nash equilibrium of `G`. -/
theorem fullProfileCond_iff [DecidableEq ι] (G : NormalFormGame ι S)
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) :
    FullProfileCond G D ↔ ∀ k ∈ D.weights.support, G.IsPureNash k := by
  rfl

end MediatedGame

section SignalExtension

/-- A **private-signal information structure** (`paper.md:33-38`, citing Hart & Mas-Colell [5] and
Aumann [6]): a prior distribution `prior` over a state space `Ω`, together with a private signal
function `signal i : Ω → T i` observed by each player `i`. -/
structure SignalStructure (ι : Type*) (Ω : Type*) (T : ι → Type*) where
  /-- Common prior distribution on states of nature `Ω`. -/
  prior : Convexity.StdSimplex ℝ Ω
  /-- Private signal received by player `i` in state `ω`. -/
  signal : ∀ i, Ω → T i

/-- The canonical direct-recommendation signal structure attached to a distribution `D`: the state
space is the profile space `∀ j, S j` with prior `D`, and player `i` observes only its own
coordinate `s i`. -/
def canonicalSignalStructure {ι : Type*} {S : ι → Type*}
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) :
    SignalStructure ι (∀ j, S j) S where
  prior := D
  signal i s := s i

/-- The prior of `canonicalSignalStructure D` is `D`. -/
@[simp]
theorem canonicalSignalStructure_prior {ι : Type*} {S : ι → Type*}
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) :
    (canonicalSignalStructure D).prior = D := by
  rfl

/-- The private signal of player `i` in `canonicalSignalStructure D` is projection `s i`. -/
@[simp]
theorem canonicalSignalStructure_signal {ι : Type*} {S : ι → Type*}
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) (i : ι) (s : ∀ j, S j) :
    (canonicalSignalStructure D).signal i s = s i := by
  rfl

/-- The **extended game** `Γ` (`paper.md:38`) obtained from a base game `G` and private-signal
structure `I`: each player `i` chooses a signal-contingent action rule `f_i : T_i → S_i`, earning
expected utility `E_{ω ∼ prior}[u_i(f_1(τ_1(ω)), ..., f_n(τ_n(ω)))]`. -/
def signalExtensionGame {ι Ω : Type*} {S T : ι → Type*} (G : NormalFormGame ι S)
    (I : SignalStructure ι Ω T) : NormalFormGame ι (fun i => T i → S i) where
  payoff i f := I.prior.weights.sum fun ω w => w * G.payoff i (fun j => f j (I.signal j ω))

/-- Payoff evaluation in the signal-extended game `Γ`. -/
theorem signalExtensionGame_payoff {ι Ω : Type*} {S T : ι → Type*} (G : NormalFormGame ι S)
    (I : SignalStructure ι Ω T) (i : ι) (f : ∀ j, T j → S j) :
    (signalExtensionGame G I).payoff i f =
      I.prior.weights.sum fun ω w => w * G.payoff i (fun j => f j (I.signal j ω)) := by
  rfl

/-- The action-profile distribution on `∀ i, S i` induced by a strategy profile `f` in the
signal-extended game `Γ` (`paper.md:38`). -/
noncomputable def inducedOutcomeDist {ι Ω : Type*} {S T : ι → Type*}
    (I : SignalStructure ι Ω T) (f : ∀ j, T j → S j) :
    Convexity.StdSimplex ℝ (∀ j, S j) :=
  I.prior.map fun ω j => f j (I.signal j ω)

/-- Pushforward characterization of `inducedOutcomeDist`. -/
theorem inducedOutcomeDist_eq_map {ι Ω : Type*} {S T : ι → Type*}
    (I : SignalStructure ι Ω T) (f : ∀ j, T j → S j) :
    inducedOutcomeDist I f = I.prior.map fun ω j => f j (I.signal j ω) := by
  rfl

/-- Expectation under `inducedOutcomeDist I f` equals the expectation over the signal prior
`I.prior`. -/
theorem inducedOutcomeDist_sum {ι Ω : Type*} {S T : ι → Type*}
    (I : SignalStructure ι Ω T) (f : ∀ j, T j → S j) (h : (∀ j, S j) → ℝ) :
    (inducedOutcomeDist I f).weights.sum (fun s w => w * h s) =
      I.prior.weights.sum fun ω w => w * h (fun j => f j (I.signal j ω)) := by
  classical
  rw [inducedOutcomeDist, Convexity.StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]

end SignalExtension

section PureMinimax

variable {ι : Type*} {S : ι → Type*} [DecidableEq ι]

/-- A profile `m` is a **pure minimax profile** against player `i` (`paper.md:65`) if no
alternative opponent profile `m'` yields a strictly smaller worst-case best-response payoff for
player `i`, i.e. `max_{b} u_i(b, m_{-i}) ≤ max_{a} u_i(a, m'_{-i})`. -/
def IsPureMinimaxProfile (G : NormalFormGame ι S) (i : ι) (m : ∀ j, S j) : Prop :=
  ∀ m' : ∀ j, S j, ∃ a : S i, ∀ b : S i, G.payoff i (update m i b) ≤ G.payoff i (update m' i a)

/-- On finite nonempty strategy sets, `IsPureMinimaxProfile G i m` is equivalent to minimizing
`max_{a ∈ S i} u_i(a, m_{-i})` over all profiles `m'`. -/
theorem isPureMinimaxProfile_iff_sup' (G : NormalFormGame ι S) (i : ι)
    [Fintype (S i)] [Nonempty (S i)] (m : ∀ j, S j) :
    IsPureMinimaxProfile G i m ↔
      ∀ m' : ∀ j, S j,
        Finset.univ.sup' Finset.univ_nonempty (fun b : S i => G.payoff i (update m i b)) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun a : S i => G.payoff i (update m' i a)) := by
  constructor
  · intro hm m'
    obtain ⟨a, ha⟩ := hm m'
    exact Finset.sup'_le _ _ fun b _ =>
      (ha b).trans (Finset.le_sup' (fun c : S i => G.payoff i (update m' i c)) (Finset.mem_univ a))
  · intro hsup m'
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ
      (fun c : S i => G.payoff i (update m' i c)) Finset.univ_nonempty
    refine ⟨a, fun b => ?_⟩
    have h1 : G.payoff i (update m i b) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun c : S i => G.payoff i (update m i c)) :=
      Finset.le_sup' (fun c : S i => G.payoff i (update m i c)) (Finset.mem_univ b)
    have h2 : Finset.univ.sup' Finset.univ_nonempty (fun c : S i => G.payoff i (update m' i c)) ≤
        G.payoff i (update m' i a) :=
      Finset.sup'_le _ _ fun c hc => ha c hc
    exact (h1.trans (hsup m')).trans h2

end PureMinimax

section ProtocolCarriers

universe u v

/-- An **artificial mediator protocol** `Π` (`paper.md:56`), parameterized by a security parameter
`k : ℕ`, producing a distribution `outputDist k` over recommendation profiles `∀ j, S j` during the
cheap-talk phase. -/
@[ext]
structure ArtificialMediator (ι : Type*) (S : ι → Type*) where
  /-- Distribution over recommendation profiles output by `Π` at security parameter `k`. -/
  outputDist : ℕ → PMF (∀ j, S j)

/-- A player's strategy in the two-stage unfair artificially mediated game `Θ'` (`paper.md:63-65`,
Dodis–Halevi–Rabin [3]): upon receiving private recommendation `a`, the player chooses whether to
abort and block the opponent's output (`abort a`), which mixed strategy `play a` to play in Stage 2
when it receives `a`, and which fallback mixed strategy `punish` to play if the opponent aborts and
it receives no output from `Π`. -/
@[ext]
structure UnfairPlayerStrategy (α : Type*) [Fintype α] where
  /-- Whether to abort and block the opponent's recommendation upon seeing `a`. -/
  abort : α → Bool
  /-- Mixed strategy played in Stage 2 upon receiving recommendation `a`. -/
  play : α → α → ℝ
  /-- Proof that `play a` is a valid mixed strategy for every `a`. -/
  play_isMixed : ∀ a, IsMixedStrategy (play a)
  /-- Fallback mixed strategy played in Stage 2 when the opponent aborts and no output arrives. -/
  punish : α → ℝ
  /-- Proof that `punish` is a valid mixed strategy. -/
  punish_isMixed : IsMixedStrategy punish

/-- The strategy type of player `b : Bool` in the two-player unfair game `Θ'`. -/
abbrev UnfairTwoPlayerStrat (M : Type u) (N : Type v) [Fintype M] [Fintype N] (b : Bool) :
    Type (max u v) :=
  UnfairPlayerStrategy (BimatrixGame.PureStrategy M N b)

end ProtocolCarriers

section BimatrixBridge

universe u v

variable {M : Type u} {N : Type v}

/-- Scoped `DecidableEq` instance on `BimatrixGame.PureStrategy M N b`. -/
scoped instance instDecidableEqPureStrategy [DecidableEq M] [DecidableEq N] (b : Bool) :
    DecidableEq (BimatrixGame.PureStrategy M N b) :=
  match b with
  | true => inferInstanceAs (DecidableEq (ULift.{u} N))
  | false => inferInstanceAs (DecidableEq (ULift.{v} M))

/-- View a two-player `BimatrixGame M N` as a two-player `NormalFormGame` indexed by `Bool`
(`false` = row player `P_1`, `true` = column player `P_2`), matching `BimatrixGame.toCostGame`. -/
def bimatrixToNormalForm (G : BimatrixGame M N) :
    NormalFormGame Bool (BimatrixGame.PureStrategy M N) where
  payoff
    | false => fun s => G.A (ULift.down (s false)) (ULift.down (s true))
    | true => fun s => G.B (ULift.down (s false)) (ULift.down (s true))

/-- Row-player payoff evaluation of `bimatrixToNormalForm G`. -/
@[simp]
theorem bimatrixToNormalForm_payoff_false (G : BimatrixGame M N)
    (s : ∀ b, BimatrixGame.PureStrategy M N b) :
    (bimatrixToNormalForm G).payoff false s = G.A (ULift.down (s false)) (ULift.down (s true)) := by
  rfl

/-- Column-player payoff evaluation of `bimatrixToNormalForm G`. -/
@[simp]
theorem bimatrixToNormalForm_payoff_true (G : BimatrixGame M N)
    (s : ∀ b, BimatrixGame.PureStrategy M N b) :
    (bimatrixToNormalForm G).payoff true s = G.B (ULift.down (s false)) (ULift.down (s true)) := by
  rfl

/-- The negated-payoff `CostGame` of `bimatrixToNormalForm G` equals `G.toCostGame`. -/
@[simp]
theorem bimatrixToNormalForm_toCostGame (G : BimatrixGame M N) :
    (bimatrixToNormalForm G).toCostGame = G.toCostGame := by
  cases G
  simp only [PayoffGame.toCostGame, bimatrixToNormalForm, BimatrixGame.toCostGame]
  congr 1
  funext b s
  cases b <;> rfl

/-- Bimatrix Nash equilibria coincide with mixed Nash equilibria of `bimatrixToNormalForm G`. -/
theorem isMixedNash_bimatrixToNormalForm_iff [Fintype M] [Fintype N]
    {G : BimatrixGame M N} {x : M → ℝ} {y : N → ℝ} :
    IsMixedNash (bimatrixToNormalForm G) (BimatrixGame.profile x y) ↔ G.IsNash x y := by
  rw [isMixedNash_toCostGame_iff, bimatrixToNormalForm_toCostGame,
    BimatrixGame.isNash_iff_isMixedNash]

/-- Bimatrix correlated equilibria coincide with correlated equilibria of `bimatrixToNormalForm G`
via `BimatrixGame.jointMatrix`. -/
theorem isCorrelatedEquilibrium_bimatrixToNormalForm_iff [Fintype M] [Fintype N]
    (G : BimatrixGame M N) (D : Convexity.StdSimplex ℝ (∀ b, BimatrixGame.PureStrategy M N b)) :
    IsCorrelatedEquilibrium (bimatrixToNormalForm G) D ↔
      G.IsCorrelated (BimatrixGame.jointMatrix D) := by
  rw [IsCorrelatedEquilibrium, bimatrixToNormalForm_toCostGame,
    BimatrixGame.isCorrelated_jointMatrix_iff]

end BimatrixBridge

end Papers.arxiv_1001_0054
