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

public import Cslib.Crypto.Negligible
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.GameTheory.Bimatrix.ZeroSum
public import CslibFrontier.Probability.Minimax
public import Papers.arxiv_1001_0054.CorrelatedEquilibrium
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Artificial Mediators, Unfair Protocols, and Minimax Punishment (`arXiv:1001.0054`, Section V)

This module formalizes the cryptographic game-theoretic results of Section V of Thomas Kellam
Meyer, *Cryptographic Implications for Artificially Mediated Games* (`arXiv:1001.0054`, §V),
covering Katz [1] and Dodis–Halevi–Rabin [3]:

## Main definitions

* `Papers.arxiv_1001_0054.fairProtocolGame`: the two-stage non-cooperative game `Θ` with a fair
  and secure artificial mediator `Π` (§V).
* `Papers.arxiv_1001_0054.unfairTwoPlayerGame`, `Papers.arxiv_1001_0054.dhrHonestProfile`: the
  two-player unfair mediated game `Θ'` in which a player may abort after seeing its own
  recommendation and the opponent responds with a minimax punishment profile (§V,
  Dodis–Halevi–Rabin [3]).

## Main results

* `Papers.arxiv_1001_0054.fairProtocol_expectedPayoff_eq` and
  `Papers.arxiv_1001_0054.fairProtocol_honest_isPureNash_iff`: exact expected-payoff equivalence
  and equilibrium preservation between `Θ` and the human-mediated game `Ψ` (§V, [1]).
* `Papers.arxiv_1001_0054.approxProtocol_expectedPayoff_abs_sub_le`,
  `Papers.arxiv_1001_0054.approxProtocol_isApproxCorrelatedEquilibrium`,
  `Papers.arxiv_1001_0054.negligible_approxCorrelatedEquilibrium_of_negligible_tv`: quantitative
  statistical-closeness and negligible-error robustness in security parameter `k`.
* `Papers.arxiv_1001_0054.exists_isPureMinimaxProfile`: existence of pure minimax profiles
  `m_{-i}` (§V).
* `Papers.arxiv_1001_0054.isCorrelated_condRowPayoff_ge_minimaxValue` and
  `Papers.arxiv_1001_0054.isCorrelated_condColPayoff_ge_minimaxValue`: conditional individual
  rationality of two-player correlated equilibria at or above each player's minimax value.
* `Papers.arxiv_1001_0054.dhr_unfair_twoPlayer_isPureNash` and
  `Papers.arxiv_1001_0054.dhr_unfair_twoPlayer_payoffs`: **Dodis–Halevi–Rabin Theorem**
  (§V, [1, 3]) — honest non-aborting play backed by off-path minimax punishment forms a
  Nash equilibrium of `Θ'` achieving the correlated equilibrium payoffs of `P`.
* `Papers.arxiv_1001_0054.not_offpath_minimax_isCorrelated`: formalization-note witness showing
  that playing the off-path minimax strategy unconditionally against `r_1^*` is not itself a
  correlated equilibrium of the base game.
* `Papers.arxiv_1001_0054.exists_threePlayer_ce_lt_independent_minimax`: three-player obstruction
  proving why independent minimax punishment does not generalize from two players to `n ≥ 3`
  players (§V).
-/

public section

namespace Papers.arxiv_1001_0054

open Cslib.Crypto Cslib.GameTheory Cslib.Probability.PMF
open scoped Cslib.Probability.PMF NNReal Papers.arxiv_1001_0054
open Finset Function Matrix

section FairProtocol

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]

/-- The **fair, secure artificially mediated game `Θ`** (§V): at security parameter
`k`, `proto` samples `b ∼ outputDist k` and privately delivers `b i` to player `i`, who then
selects a Stage-2 response rule `δ_i : S i → S i`. -/
noncomputable def fairProtocolGame (G : NormalFormGame ι S) (proto : ArtificialMediator ι S)
    (k : ℕ) : NormalFormGame ι (fun i => S i → S i) :=
  signalExtensionGame G (canonicalSignalStructure (toStdSimplex (proto.outputDist k)))

/-- Explicit finite-sum formula for player `i`'s expected payoff in `fairProtocolGame`. -/
theorem fairProtocolGame_payoff_eq_sum (G : NormalFormGame ι S) (proto : ArtificialMediator ι S)
    (k : ℕ) (i : ι) (δ : ∀ j, S j → S j) :
    (fairProtocolGame G proto k).payoff i δ =
      ∑ s, (proto.outputDist k s).toReal * G.payoff i (fun j => δ j (s j)) := by
  rw [fairProtocolGame, signalExtensionGame_payoff,
    Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  simp only [canonicalSignalStructure_prior, canonicalSignalStructure_signal, weights_toStdSimplex]

/-- **Expected payoff equivalence between `Θ` and `Ψ`** (§V, quoting Katz [1]): when a
fair, secure artificial mediator `proto` implements the human mediator's distribution `D` at
security parameter `k`, following its recommendations yields expected payoffs identical to those
in the mediated game `Ψ`. -/
theorem fairProtocol_expectedPayoff_eq (G : NormalFormGame ι S) (proto : ArtificialMediator ι S)
    (k : ℕ) (D : Convexity.StdSimplex ℝ (∀ j, S j))
    (himpl : proto.outputDist k = ofStdSimplex D) (i : ι) :
    (fairProtocolGame G proto k).payoff i (fun _ => id) = expectedPayoff G D i := by
  rw [fairProtocolGame_payoff_eq_sum, expectedPayoff_eq_sum, himpl]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [toReal_ofStdSimplex]
  rfl

/-- **Equilibrium equivalence for fair artificial mediators** (§V): when `proto`
implements `D`, honest compliance `fun _ => id` is a pure Nash equilibrium of `Θ` if and only if
`D` is a correlated equilibrium of `G`. -/
theorem fairProtocol_honest_isPureNash_iff (G : NormalFormGame ι S)
    (proto : ArtificialMediator ι S) (k : ℕ) (D : Convexity.StdSimplex ℝ (∀ j, S j))
    (himpl : proto.outputDist k = ofStdSimplex D) :
    (fairProtocolGame G proto k).IsPureNash (fun _ => id) ↔ IsCorrelatedEquilibrium G D := by
  have hsimp : toStdSimplex (proto.outputDist k) = D := by
    ext s
    rw [weights_toStdSimplex, himpl, toReal_ofStdSimplex]
  rw [fairProtocolGame, hsimp]
  exact isPureNash_canonicalSignalExtension_iff G D

private theorem abs_sum_sub_mul_le_two_mul_dist {α : Type*} [Fintype α] (p q : PMF α)
    (f : α → ℝ) {M : ℝ} (hf : ∀ a, |f a| ≤ M) :
    |∑ a, (p a).toReal * f a - ∑ a, (q a).toReal * f a| ≤ 2 * M * dist p q := by
  rw [← Finset.sum_sub_distrib, Cslib.Probability.PMF.dist_eq]
  calc
    |∑ a, ((p a).toReal * f a - (q a).toReal * f a)|
        ≤ ∑ a, |(p a).toReal * f a - (q a).toReal * f a| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, |(p a).toReal - (q a).toReal| * |f a| :=
        Finset.sum_congr rfl fun a _ => by rw [← sub_mul, abs_mul]
    _ ≤ ∑ a, |(p a).toReal - (q a).toReal| * M :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hf a) (abs_nonneg _)
    _ = 2 * M * ((∑ a, |(p a).toReal - (q a).toReal|) / 2) := by
        rw [← Finset.sum_mul]; ring

/-- **Payoff stability under statistically close artificial mediators**: if `proto.outputDist k` is
`ε`-statistically close to `ofStdSimplex D` and player `i`'s payoffs satisfy `|u_i(s)| ≤ M`, then
for every Stage-2 strategy profile `δ`, expected payoffs in `Θ` and `Ψ` differ by at most
`2 * M * ε`. -/
theorem approxProtocol_expectedPayoff_abs_sub_le (G : NormalFormGame ι S)
    (proto : ArtificialMediator ι S) (k : ℕ) (D : Convexity.StdSimplex ℝ (∀ j, S j))
    {ε : ℝ≥0} (hclose : StatisticallyClose (proto.outputDist k) (ofStdSimplex D) ε)
    (i : ι) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ s, |G.payoff i s| ≤ M) (δ : ∀ j, S j → S j) :
    |(fairProtocolGame G proto k).payoff i δ -
        (signalExtensionGame G (canonicalSignalStructure D)).payoff i δ| ≤ 2 * M * (ε : ℝ) := by
  rw [fairProtocolGame_payoff_eq_sum, signalExtensionGame_payoff,
    Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  have hD : ∑ s, D.weights s * G.payoff i (fun j => δ j (s j)) =
      ∑ s, (ofStdSimplex D s).toReal * G.payoff i (fun j => δ j (s j)) :=
    Finset.sum_congr rfl fun s _ => by rw [toReal_ofStdSimplex]
  simp only [canonicalSignalStructure_prior, canonicalSignalStructure_signal]
  rw [hD]
  refine (abs_sum_sub_mul_le_two_mul_dist (proto.outputDist k) (ofStdSimplex D)
    (fun s => G.payoff i (fun j => δ j (s j))) (fun s => hbd _)).trans ?_
  have hle : dist (proto.outputDist k) (ofStdSimplex D) ≤ (ε : ℝ) := hclose
  nlinarith

/-- **Approximate correlated equilibrium from statistical closeness**: if `D` is a correlated
equilibrium of `G`, all utilities satisfy `|u_i(s)| ≤ M`, and `proto.outputDist k` is
`ε`-statistically close to `ofStdSimplex D`, then `toStdSimplex (proto.outputDist k)` is a
`(4 * M * ε)`-approximate correlated equilibrium of `G`. -/
theorem approxProtocol_isApproxCorrelatedEquilibrium (G : NormalFormGame ι S)
    (proto : ArtificialMediator ι S) (k : ℕ) (D : Convexity.StdSimplex ℝ (∀ j, S j))
    (hD : IsCorrelatedEquilibrium G D) {ε : ℝ≥0}
    (hclose : StatisticallyClose (proto.outputDist k) (ofStdSimplex D) ε)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ i s, |G.payoff i s| ≤ M) :
    IsApproxCorrelatedEquilibrium G (fun _ => 4 * M * (ε : ℝ))
      (toStdSimplex (proto.outputDist k)) := by
  rw [isApproxCorrelatedEquilibrium_iff_switching]
  intro i δ
  have hce : (signalExtensionGame G (canonicalSignalStructure D)).payoff i
        (update (fun _ => id) i δ) ≤
      (signalExtensionGame G (canonicalSignalStructure D)).payoff i (fun _ => id) :=
    ((isPureNash_canonicalSignalExtension_iff G D).2 hD) i δ
  have h1 := abs_sub_le_iff.1 (approxProtocol_expectedPayoff_abs_sub_le G proto k D hclose i hM
    (hbd i) (update (fun _ => id) i δ))
  have h2 := abs_sub_le_iff.1 (approxProtocol_expectedPayoff_abs_sub_le G proto k D hclose i hM
    (hbd i) (fun _ => id))
  have hLHS : (toStdSimplex (proto.outputDist k)).weights.sum
        (fun s w => w * G.payoff i (update s i (δ (s i)))) =
      (fairProtocolGame G proto k).payoff i (update (fun _ => id) i δ) := by
    rw [fairProtocolGame_payoff_eq_sum, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [weights_toStdSimplex]
    congr 2
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hRHS : expectedPayoff G (toStdSimplex (proto.outputDist k)) i =
      (fairProtocolGame G proto k).payoff i (fun _ => id) := by
    rw [expectedPayoff_eq_sum, fairProtocolGame_payoff_eq_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [weights_toStdSimplex]
    rfl
  rw [hLHS, hRHS]
  linarith

/-- **Negligible-error equilibrium stability in security parameter `k`**: if `proto.outputDist k`
is `ε k`-statistically close to a correlated equilibrium `D` with negligible error `ε`, then there
exists a negligible slack function `η : ℕ → ℝ≥0` such that `proto.outputDist k` is an
`η k`-approximate correlated equilibrium for every security parameter `k`. -/
theorem negligible_approxCorrelatedEquilibrium_of_negligible_tv (G : NormalFormGame ι S)
    (proto : ArtificialMediator ι S) (D : Convexity.StdSimplex ℝ (∀ j, S j))
    (hD : IsCorrelatedEquilibrium G D) {ε : ℕ → ℝ≥0} (hneg : Negligible ε)
    (hclose : ∀ k, StatisticallyClose (proto.outputDist k) (ofStdSimplex D) (ε k)) :
    ∃ η : ℕ → ℝ≥0, Negligible η ∧
      ∀ k, IsApproxCorrelatedEquilibrium G (fun _ => (η k : ℝ))
        (toStdSimplex (proto.outputDist k)) := by
  let Sbd : Finset ℝ := Finset.univ.image fun p : ι × (∀ j, S j) => |G.payoff p.1 p.2|
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ i s, |G.payoff i s| ≤ (C : ℝ) := by
    by_cases hne : Sbd.Nonempty
    · obtain ⟨m, hm⟩ := exists_nat_ge (Sbd.max' hne)
      refine ⟨m, fun i s => (Finset.le_max' Sbd _ ?_).trans hm⟩
      exact Finset.mem_image.2 ⟨(i, s), Finset.mem_univ _, rfl⟩
    · refine ⟨0, fun i s => ?_⟩
      exact (hne ⟨|G.payoff i s|, Finset.mem_image.2 ⟨(i, s), Finset.mem_univ _, rfl⟩⟩).elim
  refine ⟨fun k => ((4 * C : ℕ) : ℝ≥0) * ε k, ?_, fun k => ?_⟩
  · exact hneg.polynomiallyBounded_mul
      ⟨1, Filter.eventually_atTop.2 ⟨4 * C, fun k hk => by simpa using hk⟩⟩
  · have happrox := approxProtocol_isApproxCorrelatedEquilibrium G proto k D hD (hclose k)
      (Nat.cast_nonneg C) hC
    have heq : (fun _ : ι => ((↑(4 * C) * ε k : ℝ≥0) : ℝ)) = fun _ => 4 * (C : ℝ) * (ε k : ℝ) := by
      funext _
      push_cast
      ring
    rwa [heq]

end FairProtocol

section PureMinimaxExistence

/-- **Existence of pure minimax profiles** (§V): in any finite normal-form game with
nonempty strategy sets, for every player `i` there exists a pure minimax profile `m` minimizing
`max_{a ∈ S i} u_i(a, m_{-i})`. -/
theorem exists_isPureMinimaxProfile {ι : Type*} {S : ι → Type*}
    [Finite ι] [DecidableEq ι] [∀ j, Finite (S j)] [∀ j, Nonempty (S j)]
    (G : NormalFormGame ι S) (i : ι) :
    ∃ m : ∀ j, S j, IsPureMinimaxProfile G i m := by
  have := Fintype.ofFinite ι
  have := fun j => Fintype.ofFinite (S j)
  let maxPay : (∀ j, S j) → ℝ := fun m =>
    Finset.univ.sup' Finset.univ_nonempty fun b : S i => G.payoff i (update m i b)
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ maxPay Finset.univ_nonempty
  refine ⟨m, (isPureMinimaxProfile_iff_sup' G i m).2 fun m' => hm m' (Finset.mem_univ m')⟩

end PureMinimaxExistence

section TwoPlayerUnfairDHR

universe u v

variable {M : Type u} {N : Type v}

/-- **Conditional individual rationality of correlated equilibria (row player)**: in any finite
nonempty two-player bimatrix game, for every correlated equilibrium `P`, minimax value `v₁` of
player 1, and recommended row `i`, player 1's conditional expected payoff on `{row = i}` is at
least `v₁` (written in denominator-free weighted form `(∑ j, P i j) * v₁ ≤ ∑ j, P i j * G.A i j`).
-/
theorem isCorrelated_condRowPayoff_ge_minimaxValue [Fintype M] [Fintype N] [Nonempty M]
    {G : BimatrixGame M N} {P : Matrix M N ℝ} (hP : G.IsCorrelated P)
    {m₂ : N → ℝ} {v₁ : ℝ} (hm₂ : BimatrixGame.IsMinimaxOptimal G.A m₂ v₁) (i : M) :
    (∑ j : N, P i j) * v₁ ≤ ∑ j : N, P i j * G.A i j := by
  have : Nonempty N := ⟨hm₂.isMinimaxFeasible.isMixedStrategy.exists_pos.choose⟩
  obtain ⟨xStar, yStar, vStar, hxStar, hyStar⟩ :=
    BimatrixGame.exists_isMaximinOptimal_and_isMinimaxOptimal G.A
  have hvEq : vStar = v₁ := BimatrixGame.eq_of_isMaximinOptimal_of_isMinimaxOptimal hxStar hm₂
  subst hvEq
  have hx := hxStar.isMaximinFeasible.isMixedStrategy
  calc
    (∑ j : N, P i j) * vStar
        = ∑ j : N, P i j * vStar := Finset.sum_mul _ _ _
    _ ≤ ∑ j : N, P i j * (xStar ᵥ* G.A) j :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hxStar.isMaximinFeasible.le_vecMul j) (hP.nonneg i j)
    _ = ∑ i' : M, xStar i' * ∑ j : N, P i j * G.A i' j := by
        simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i' : M, xStar i' * ∑ j : N, P i j * G.A i j :=
        Finset.sum_le_sum fun i' _ => mul_le_mul_of_nonneg_left (hP.row_le i i') (hx.nonneg i')
    _ = ∑ j : N, P i j * G.A i j := by
        rw [← Finset.sum_mul, hx.sum_eq_one, one_mul]

/-- **Conditional individual rationality of correlated equilibria (column player)**: for every
correlated equilibrium `P`, minimax value `v₂` of player 2 (`IsMinimaxOptimal G.swap.A m₁ v₂`),
and recommended column `j`, player 2's conditional expected payoff on `{col = j}` is at least `v₂`.
-/
theorem isCorrelated_condColPayoff_ge_minimaxValue [Fintype M] [Fintype N] [Nonempty N]
    {G : BimatrixGame M N} {P : Matrix M N ℝ} (hP : G.IsCorrelated P)
    {m₁ : M → ℝ} {v₂ : ℝ} (hm₁ : BimatrixGame.IsMinimaxOptimal G.swap.A m₁ v₂) (j : N) :
    (∑ i : M, P i j) * v₂ ≤ ∑ i : M, P i j * G.B i j := by
  have hPt : G.swap.IsCorrelated Pᵀ := BimatrixGame.isCorrelated_swap.2 hP
  simpa only [Matrix.transpose_apply, BimatrixGame.swap_A] using
    isCorrelated_condRowPayoff_ge_minimaxValue hPt hm₁ j

/-- **Unconditional individual rationality (row player)**: every correlated equilibrium grants
player 1 expected payoff at least its minimax value `v₁`. -/
theorem isCorrelated_expectedPayoff₁_ge_minimaxValue [Fintype M] [Fintype N] [Nonempty M]
    {G : BimatrixGame M N} {P : Matrix M N ℝ} (hP : G.IsCorrelated P)
    {m₂ : N → ℝ} {v₁ : ℝ} (hm₂ : BimatrixGame.IsMinimaxOptimal G.A m₂ v₁) :
    v₁ ≤ ∑ i : M, ∑ j : N, P i j * G.A i j := by
  calc
    v₁ = (∑ i : M, ∑ j : N, P i j) * v₁ := by rw [hP.sum_eq_one, one_mul]
    _ = ∑ i : M, (∑ j : N, P i j) * v₁ := Finset.sum_mul _ _ _
    _ ≤ ∑ i : M, ∑ j : N, P i j * G.A i j :=
        Finset.sum_le_sum fun i _ => isCorrelated_condRowPayoff_ge_minimaxValue hP hm₂ i

/-- **Unconditional individual rationality (column player)**: every correlated equilibrium grants
player 2 expected payoff at least its minimax value `v₂`. -/
theorem isCorrelated_expectedPayoff₂_ge_minimaxValue [Fintype M] [Fintype N] [Nonempty N]
    {G : BimatrixGame M N} {P : Matrix M N ℝ} (hP : G.IsCorrelated P)
    {m₁ : M → ℝ} {v₂ : ℝ} (hm₁ : BimatrixGame.IsMinimaxOptimal G.swap.A m₁ v₂) :
    v₂ ≤ ∑ i : M, ∑ j : N, P i j * G.B i j := by
  calc
    v₂ = (∑ i : M, ∑ j : N, P i j) * v₂ := by rw [hP.sum_eq_one, one_mul]
    _ = (∑ j : N, ∑ i : M, P i j) * v₂ := by rw [Finset.sum_comm]
    _ = ∑ j : N, (∑ i : M, P i j) * v₂ := Finset.sum_mul _ _ _
    _ ≤ ∑ j : N, ∑ i : M, P i j * G.B i j :=
        Finset.sum_le_sum fun j _ => isCorrelated_condColPayoff_ge_minimaxValue hP hm₁ j
    _ = ∑ i : M, ∑ j : N, P i j * G.B i j := Finset.sum_comm

/-- Stage-2 mixed strategy on `M` induced by `σ₁` against `σ₂` on recommendation pair `(i, j)`. -/
def unfairEffectiveRow [Fintype M] [Fintype N]
    (σ₁ : UnfairPlayerStrategy (BimatrixGame.PureStrategy M N false))
    (σ₂ : UnfairPlayerStrategy (BimatrixGame.PureStrategy M N true))
    (i : M) (j : N) : M → ℝ :=
  fun r =>
    if σ₂.abort (ULift.up j) then σ₁.punish (ULift.up r) else σ₁.play (ULift.up i) (ULift.up r)

/-- Stage-2 mixed strategy on `N` induced by `σ₂` against `σ₁` on recommendation pair `(i, j)`. -/
def unfairEffectiveCol [Fintype M] [Fintype N]
    (σ₁ : UnfairPlayerStrategy (BimatrixGame.PureStrategy M N false))
    (σ₂ : UnfairPlayerStrategy (BimatrixGame.PureStrategy M N true))
    (i : M) (j : N) : N → ℝ :=
  fun c =>
    if σ₁.abort (ULift.up i) then σ₂.punish (ULift.up c) else σ₂.play (ULift.up j) (ULift.up c)

/-- The **two-player unfair artificially mediated game `Θ'`** (§V, [1, 3]): the
protocol samples `(i, j) ∼ P`, either player may block the opponent's output (`abort`), and each
blocked player responds with its fallback punishment strategy `punish`. -/
def unfairTwoPlayerGame [Fintype M] [Fintype N] (G : BimatrixGame M N) (P : Matrix M N ℝ) :
    NormalFormGame Bool (UnfairTwoPlayerStrat M N) where
  payoff
    | false => fun σ =>
        ∑ i : M, ∑ j : N, P i j *
          G.payoff₁ (unfairEffectiveRow (σ false) (σ true) i j)
            (unfairEffectiveCol (σ false) (σ true) i j)
    | true => fun σ =>
        ∑ i : M, ∑ j : N, P i j *
          G.payoff₂ (unfairEffectiveRow (σ false) (σ true) i j)
            (unfairEffectiveCol (σ false) (σ true) i j)

/-- The Dodis–Halevi–Rabin honest minimax-punishment strategy for a player: never abort, follow any
received recommendation faithfully (`Pi.single a 1`), and play the lifted minimax punishment
strategy `punish` if the opponent aborts and no output arrives. -/
def dhrHonestStrategy [Fintype M] [Fintype N] (b : Bool)
    [DecidableEq (BimatrixGame.PureStrategy M N b)]
    (punish : BimatrixGame.PureStrategy M N b → ℝ) (hpunish : IsMixedStrategy punish) :
    UnfairTwoPlayerStrat M N b where
  abort _ := false
  play a := Pi.single a 1
  play_isMixed a := isMixedStrategy_single a
  punish := punish
  punish_isMixed := hpunish

/-- Lift a row mixed strategy `m₁ : M → ℝ` to `PureStrategy M N false → ℝ`. -/
def liftRowStrategy (m₁ : M → ℝ) : BimatrixGame.PureStrategy M N false → ℝ :=
  fun a => m₁ a.down

/-- Lift a column mixed strategy `m₂ : N → ℝ` to `PureStrategy M N true → ℝ`. -/
def liftColStrategy (m₂ : N → ℝ) : BimatrixGame.PureStrategy M N true → ℝ :=
  fun a => m₂ a.down

private theorem isMixedStrategy_liftRow [Fintype M] [Fintype N] {m₁ : M → ℝ}
    (hm₁ : IsMixedStrategy m₁) :
    IsMixedStrategy (liftRowStrategy (N := N) m₁) := by
  rw [isMixedStrategy_iff]
  refine ⟨fun a => hm₁.nonneg a.down, ?_⟩
  have hsum : (∑ i : BimatrixGame.PureStrategy M N false, liftRowStrategy (N := N) m₁ i) =
      ∑ x : M, m₁ x := by
    convert Fintype.sum_equiv (Equiv.ulift.{v} (α := M)) (fun a => m₁ a.down) m₁ fun _ => rfl
    rfl
  exact hsum.trans hm₁.sum_eq_one

private theorem isMixedStrategy_liftCol [Fintype M] [Fintype N] {m₂ : N → ℝ}
    (hm₂ : IsMixedStrategy m₂) :
    IsMixedStrategy (liftColStrategy (M := M) m₂) := by
  rw [isMixedStrategy_iff]
  refine ⟨fun a => hm₂.nonneg a.down, ?_⟩
  have hsum : (∑ i : BimatrixGame.PureStrategy M N true, liftColStrategy (M := M) m₂ i) =
      ∑ x : N, m₂ x := by
    convert Fintype.sum_equiv (Equiv.ulift.{u} (α := N)) (fun a => m₂ a.down) m₂ fun _ => rfl
    rfl
  exact hsum.trans hm₂.sum_eq_one

/-- The **Dodis–Halevi–Rabin honest minimax-punishment profile** in `Θ'`: neither player aborts,
each plays its received recommendation, and each punishes an aborting opponent with its minimax
strategy `m₁` or `m₂`. -/
def dhrHonestProfile [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    {m₁ : M → ℝ} {m₂ : N → ℝ} (hm₁ : IsMixedStrategy m₁) (hm₂ : IsMixedStrategy m₂) :
    ∀ b : Bool, UnfairTwoPlayerStrat M N b
  | false => dhrHonestStrategy false (liftRowStrategy m₁) (isMixedStrategy_liftRow hm₁)
  | true => dhrHonestStrategy true (liftColStrategy m₂) (isMixedStrategy_liftCol hm₂)

private theorem isMixedStrategy_unliftRow [Fintype M] [Fintype N]
    {x : BimatrixGame.PureStrategy M N false → ℝ} (hx : IsMixedStrategy x) :
    IsMixedStrategy (fun r : M => x (ULift.up r)) := by
  rw [isMixedStrategy_iff]
  refine ⟨fun r => hx.nonneg (ULift.up r), ?_⟩
  simpa using (Fintype.sum_equiv (Equiv.ulift (α := M)).symm _ _ fun _ => rfl).trans hx.sum_eq_one

private theorem isMixedStrategy_unliftCol [Fintype M] [Fintype N]
    {y : BimatrixGame.PureStrategy M N true → ℝ} (hy : IsMixedStrategy y) :
    IsMixedStrategy (fun c : N => y (ULift.up c)) := by
  rw [isMixedStrategy_iff]
  refine ⟨fun c => hy.nonneg (ULift.up c), ?_⟩
  simpa using (Fintype.sum_equiv (Equiv.ulift (α := N)).symm _ _ fun _ => rfl).trans hy.sum_eq_one

private theorem payoff₁_single_right [Fintype M] [Fintype N] [DecidableEq N] (G : BimatrixGame M N)
    (x : M → ℝ) (j : N) :
    G.payoff₁ x (fun c => if c = j then 1 else 0) = ∑ i' : M, x i' * G.A i' j := by
  rw [BimatrixGame.payoff₁_eq_dotProduct]
  simp only [dotProduct, Matrix.mulVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private theorem payoff₂_single_left [Fintype M] [Fintype N] [DecidableEq M] (G : BimatrixGame M N)
    (i : M) (y : N → ℝ) :
    G.payoff₂ (fun r => if r = i then 1 else 0) y = ∑ j' : N, y j' * G.B i j' := by
  rw [BimatrixGame.payoff₂_eq_dotProduct]
  simp only [dotProduct, Matrix.vecMul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- **On-path payoffs of the Dodis–Halevi–Rabin profile in `Θ'`**: when both players follow
`dhrHonestProfile`, neither aborts and they achieve the exact correlated equilibrium payoffs of `P`.
-/
theorem dhr_unfair_twoPlayer_payoffs [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (G : BimatrixGame M N) (P : Matrix M N ℝ) {m₁ : M → ℝ} {m₂ : N → ℝ}
    (hm₁ : IsMixedStrategy m₁) (hm₂ : IsMixedStrategy m₂) :
    (unfairTwoPlayerGame G P).payoff false (dhrHonestProfile hm₁ hm₂) =
        ∑ i : M, ∑ j : N, P i j * G.A i j ∧
    (unfairTwoPlayerGame G P).payoff true (dhrHonestProfile hm₁ hm₂) =
        ∑ i : M, ∑ j : N, P i j * G.B i j := by
  have hrow : ∀ i j, unfairEffectiveRow (dhrHonestProfile hm₁ hm₂ false)
      (dhrHonestProfile hm₁ hm₂ true) i j = fun r => if r = i then 1 else 0 := by
    intro i j
    funext r
    by_cases h : r = i
    · subst h
      simp [unfairEffectiveRow, dhrHonestProfile, dhrHonestStrategy]
    · have hne : (ULift.up r : BimatrixGame.PureStrategy M N false) ≠ ULift.up i :=
        fun heq => h (congrArg ULift.down heq)
      simp [unfairEffectiveRow, dhrHonestProfile, dhrHonestStrategy, h, hne]
  have hcol : ∀ i j, unfairEffectiveCol (dhrHonestProfile hm₁ hm₂ false)
      (dhrHonestProfile hm₁ hm₂ true) i j = fun c => if c = j then 1 else 0 := by
    intro i j
    funext c
    by_cases h : c = j
    · subst h
      simp [unfairEffectiveCol, dhrHonestProfile, dhrHonestStrategy]
    · have hne : (ULift.up c : BimatrixGame.PureStrategy M N true) ≠ ULift.up j :=
        fun heq => h (congrArg ULift.down heq)
      simp [unfairEffectiveCol, dhrHonestProfile, dhrHonestStrategy, h, hne]
  constructor
  · simp only [unfairTwoPlayerGame, hrow, hcol, payoff₁_single_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · simp only [unfairTwoPlayerGame, hrow, hcol, payoff₂_single_left]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Dodis–Halevi–Rabin Two-Player Unfair Mediator Theorem** (§V, citing Katz [1] and
Dodis–Halevi–Rabin [3]): for any correlated equilibrium `P` of a finite nonempty two-player game
`G` and minimax punishment strategies `(m₁, m₂)` against players 2 and 1 respectively, the honest
minimax-punishment profile `dhrHonestProfile` is a pure Nash equilibrium of the unfair two-stage
mediated game `Θ' = unfairTwoPlayerGame G P` — neither player can strictly gain by aborting (even
after inspecting its own recommendation) or by deviating in Stage 2. -/
theorem dhr_unfair_twoPlayer_isPureNash [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    [Nonempty M] [Nonempty N]
    {G : BimatrixGame M N} {P : Matrix M N ℝ} (hP : G.IsCorrelated P)
    {m₁ : M → ℝ} {m₂ : N → ℝ} {v₁ v₂ : ℝ}
    (hm₁ : BimatrixGame.IsMinimaxOptimal G.swap.A m₁ v₂)
    (hm₂ : BimatrixGame.IsMinimaxOptimal G.A m₂ v₁) :
    (unfairTwoPlayerGame G P).IsPureNash
      (dhrHonestProfile hm₁.isMinimaxFeasible.isMixedStrategy
        hm₂.isMinimaxFeasible.isMixedStrategy) := by
  set σStar := dhrHonestProfile hm₁.isMinimaxFeasible.isMixedStrategy
    hm₂.isMinimaxFeasible.isMixedStrategy
  obtain ⟨hpay₁, hpay₂⟩ := dhr_unfair_twoPlayer_payoffs G P
    hm₁.isMinimaxFeasible.isMixedStrategy hm₂.isMinimaxFeasible.isMixedStrategy
  intro b σ'
  cases b
  · rw [hpay₁]
    simp only [unfairTwoPlayerGame, update_self, update_of_ne (by decide : true ≠ false)]
    refine Finset.sum_le_sum fun i _ => ?_
    have hrow : ∀ j, unfairEffectiveRow σ' (σStar true) i j =
        fun r => σ'.play (ULift.up i) (ULift.up r) := fun j => by
      funext r
      simp [unfairEffectiveRow, σStar, dhrHonestProfile, dhrHonestStrategy]
    have hmix : IsMixedStrategy (fun r : M => σ'.play (ULift.up i) (ULift.up r)) :=
      isMixedStrategy_unliftRow (σ'.play_isMixed (ULift.up i))
    cases hab : σ'.abort (ULift.up i)
    · have hcol : ∀ j, unfairEffectiveCol σ' (σStar true) i j =
          fun c => if c = j then 1 else 0 := fun j => by
        funext c
        by_cases h : c = j
        · subst h
          simp [unfairEffectiveCol, hab, σStar, dhrHonestProfile, dhrHonestStrategy]
        · have hne : (ULift.up c : BimatrixGame.PureStrategy M N true) ≠ ULift.up j :=
            fun heq => h (congrArg ULift.down heq)
          simp [unfairEffectiveCol, hab, σStar, dhrHonestProfile, dhrHonestStrategy, h, hne]
      simp_rw [hrow, hcol, payoff₁_single_right]
      calc
        ∑ j : N, P i j * ∑ i' : M, σ'.play (ULift.up i) (ULift.up i') * G.A i' j
            = ∑ i' : M, σ'.play (ULift.up i) (ULift.up i') * ∑ j : N, P i j * G.A i' j := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ i' : M, σ'.play (ULift.up i) (ULift.up i') * ∑ j : N, P i j * G.A i j :=
            Finset.sum_le_sum fun i' _ =>
              mul_le_mul_of_nonneg_left (hP.row_le i i') (hmix.nonneg i')
        _ = ∑ j : N, P i j * G.A i j := by
            rw [← Finset.sum_mul, hmix.sum_eq_one, one_mul]
    · have hcol : ∀ j, unfairEffectiveCol σ' (σStar true) i j = m₂ := fun j => by
        funext c
        simp [unfairEffectiveCol, hab, σStar, dhrHonestProfile, dhrHonestStrategy, liftColStrategy]
      simp_rw [hrow, hcol]
      have hle_v₁ : G.payoff₁ (fun r => σ'.play (ULift.up i) (ULift.up r)) m₂ ≤ v₁ := by
        simpa only [BimatrixGame.payoff₁_eq_dotProduct, BimatrixGame.zeroSum_A] using
          hm₂.isMinimaxFeasible.payoff₁_le hmix
      calc
        ∑ j : N, P i j * G.payoff₁ (fun r => σ'.play (ULift.up i) (ULift.up r)) m₂
            = (∑ j : N, P i j) * G.payoff₁ (fun r => σ'.play (ULift.up i) (ULift.up r)) m₂ :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ j : N, P i j) * v₁ :=
            mul_le_mul_of_nonneg_left hle_v₁ (Finset.sum_nonneg fun j _ => hP.nonneg i j)
        _ ≤ ∑ j : N, P i j * G.A i j :=
            isCorrelated_condRowPayoff_ge_minimaxValue hP hm₂ i
  · rw [hpay₂]
    simp only [unfairTwoPlayerGame, update_self, update_of_ne (by decide : false ≠ true)]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcol : ∀ i, unfairEffectiveCol (σStar false) σ' i j =
        fun c => σ'.play (ULift.up j) (ULift.up c) := fun i => by
      funext c
      simp [unfairEffectiveCol, σStar, dhrHonestProfile, dhrHonestStrategy]
    have hmix : IsMixedStrategy (fun c : N => σ'.play (ULift.up j) (ULift.up c)) :=
      isMixedStrategy_unliftCol (σ'.play_isMixed (ULift.up j))
    cases hab : σ'.abort (ULift.up j)
    · have hrow : ∀ i, unfairEffectiveRow (σStar false) σ' i j =
          fun r => if r = i then 1 else 0 := fun i => by
        funext r
        by_cases h : r = i
        · subst h
          simp [unfairEffectiveRow, hab, σStar, dhrHonestProfile, dhrHonestStrategy]
        · have hne : (ULift.up r : BimatrixGame.PureStrategy M N false) ≠ ULift.up i :=
            fun heq => h (congrArg ULift.down heq)
          simp [unfairEffectiveRow, hab, σStar, dhrHonestProfile, dhrHonestStrategy, h, hne]
      simp_rw [hrow, hcol, payoff₂_single_left]
      calc
        ∑ i : M, P i j * ∑ j' : N, σ'.play (ULift.up j) (ULift.up j') * G.B i j'
            = ∑ j' : N, σ'.play (ULift.up j) (ULift.up j') * ∑ i : M, P i j * G.B i j' := by
              simp only [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ j' : N, σ'.play (ULift.up j) (ULift.up j') * ∑ i : M, P i j * G.B i j :=
            Finset.sum_le_sum fun j' _ =>
              mul_le_mul_of_nonneg_left (hP.col_le j j') (hmix.nonneg j')
        _ = ∑ i : M, P i j * G.B i j := by
            rw [← Finset.sum_mul, hmix.sum_eq_one, one_mul]
    · have hrow : ∀ i, unfairEffectiveRow (σStar false) σ' i j = m₁ := fun i => by
        funext r
        simp [unfairEffectiveRow, hab, σStar, dhrHonestProfile, dhrHonestStrategy, liftRowStrategy]
      simp_rw [hrow, hcol]
      have hle_v₂ : G.payoff₂ m₁ (fun c => σ'.play (ULift.up j) (ULift.up c)) ≤ v₂ := by
        rw [← BimatrixGame.payoff₁_swap]
        simpa only [BimatrixGame.payoff₁_eq_dotProduct, BimatrixGame.zeroSum_A] using
          hm₁.isMinimaxFeasible.payoff₁_le hmix
      calc
        ∑ i : M, P i j * G.payoff₂ m₁ (fun c => σ'.play (ULift.up j) (ULift.up c))
            = (∑ i : M, P i j) * G.payoff₂ m₁ (fun c => σ'.play (ULift.up j) (ULift.up c)) :=
              (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ i : M, P i j) * v₂ :=
            mul_le_mul_of_nonneg_left hle_v₂ (Finset.sum_nonneg fun i _ => hP.nonneg i j)
        _ ≤ ∑ i : M, P i j * G.B i j :=
            isCorrelated_condColPayoff_ge_minimaxValue hP hm₁ j

/-- **Non-vacuity witness for the Dodis–Halevi–Rabin Theorem**: on the `2 × 2` Chicken game with
`chickenOptimalCorrelated`, the minimax strategies `(![0, 1], ![0, 1])` achieve minimax value `1`
for both players and induce a non-degenerate Nash equilibrium of `unfairTwoPlayerGame`. -/
theorem dhr_unfair_chicken_nonvacuity :
    BimatrixGame.IsMinimaxOptimal BimatrixGame.chickenGame.swap.A (![(0 : ℝ), 1]) 1 ∧
      BimatrixGame.IsMinimaxOptimal BimatrixGame.chickenGame.A (![(0 : ℝ), 1]) 1 ∧
      (unfairTwoPlayerGame BimatrixGame.chickenGame
          BimatrixGame.chickenOptimalCorrelated).IsPureNash
        (dhrHonestProfile (m₁ := ![(0 : ℝ), 1]) (m₂ := ![(0 : ℝ), 1])
          (isMixedStrategy_iff.2 ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩,
            by norm_num [Fin.sum_univ_two]⟩)
          (isMixedStrategy_iff.2 ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩,
            by norm_num [Fin.sum_univ_two]⟩)) := by
  have hm_mix : IsMixedStrategy (![(0 : ℝ), 1]) :=
    isMixedStrategy_iff.2 ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩,
      by norm_num [Fin.sum_univ_two]⟩
  have hx_mix : IsMixedStrategy (![(1 : ℝ), 0]) :=
    isMixedStrategy_iff.2 ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩,
      by norm_num [Fin.sum_univ_two]⟩
  have hm_opt : BimatrixGame.IsMinimaxOptimal BimatrixGame.chickenGame.A (![(0 : ℝ), 1]) 1 := by
    have hfeas_max : BimatrixGame.IsMaximinFeasible BimatrixGame.chickenGame.A (![(1 : ℝ), 0]) 1 :=
      ⟨hx_mix, Fin.forall_fin_two.2 ⟨by norm_num [BimatrixGame.chickenGame_A, Matrix.vecMul,
          dotProduct, Fin.sum_univ_two],
        by norm_num [BimatrixGame.chickenGame_A, Matrix.vecMul, dotProduct, Fin.sum_univ_two]⟩⟩
    have hfeas_min : BimatrixGame.IsMinimaxFeasible BimatrixGame.chickenGame.A (![(0 : ℝ), 1]) 1 :=
      ⟨hm_mix, Fin.forall_fin_two.2 ⟨by norm_num [BimatrixGame.chickenGame_A, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two],
        by norm_num [BimatrixGame.chickenGame_A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩⟩
    exact (BimatrixGame.isMaximinOptimal_and_isMinimaxOptimal_of_feasible hfeas_max hfeas_min).2
  have hm_swap :
      BimatrixGame.IsMinimaxOptimal BimatrixGame.chickenGame.swap.A (![(0 : ℝ), 1]) 1 := by
    rwa [BimatrixGame.chickenGame_isSymmetric.swap_eq]
  exact ⟨hm_swap, hm_opt, dhr_unfair_twoPlayer_isPureNash
    (BimatrixGame.mem_correlatedPolytope_iff.1
      BimatrixGame.chickenOptimalCorrelated_mem_correlatedPolytope)
    hm_swap hm_opt⟩

/-! ### Formalization Note: Off-Path Minimax Profile Is Not a Base-Game Correlated Equilibrium -/

/-- A `2 × 2` bimatrix game where player 2's unique minimax strategy against player 1 is
`![1 / 2, 1 / 2]`, while player 2 strictly prefers column `0` over column `1` regardless of
player 1's action. -/
def offPathCounterexampleGame : BimatrixGame (Fin 2) (Fin 2) where
  A := Matrix.of fun i j => if i = j then 1 else 0
  B := Matrix.of fun _ j => if j = 0 then 1 else 0

/-- **Formalization Note witness (§V)**: `![1 / 2, 1 / 2]` is player 2's minimax-optimal
punishment strategy against player 1 in `offPathCounterexampleGame` (value `1 / 2`), yet for EVERY
mixed strategy `x` of player 1, the unconditional product distribution `vecMulVec x ![1 / 2, 1 / 2]`
fails to be a correlated equilibrium of the base game (since player 2 strictly prefers column `0`).
Thus Dodis–Halevi–Rabin's minimax strategy operates as an off-path punishment threat in `Θ'` rather
than a standalone base-game correlated equilibrium. -/
theorem not_offpath_minimax_isCorrelated :
    BimatrixGame.IsMinimaxOptimal offPathCounterexampleGame.A (![(1 / 2 : ℝ), 1 / 2]) (1 / 2) ∧
      ∀ x : Fin 2 → ℝ, IsMixedStrategy x →
        ¬ offPathCounterexampleGame.IsCorrelated (Matrix.vecMulVec x (![(1 / 2 : ℝ), 1 / 2])) := by
  have hhalf : IsMixedStrategy (![(1 / 2 : ℝ), 1 / 2]) :=
    isMixedStrategy_iff.2 ⟨Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩,
      by norm_num [Fin.sum_univ_two]⟩
  have hm_opt : BimatrixGame.IsMinimaxOptimal
      offPathCounterexampleGame.A (![(1 / 2 : ℝ), 1 / 2]) (1 / 2) := by
    have hmax : BimatrixGame.IsMaximinFeasible offPathCounterexampleGame.A
        (![(1 / 2 : ℝ), 1 / 2]) (1 / 2) :=
      ⟨hhalf, Fin.forall_fin_two.2 ⟨by norm_num [offPathCounterexampleGame, Matrix.vecMul,
          dotProduct, Fin.sum_univ_two],
        by norm_num [offPathCounterexampleGame, Matrix.vecMul, dotProduct, Fin.sum_univ_two]⟩⟩
    have hmin : BimatrixGame.IsMinimaxFeasible offPathCounterexampleGame.A
        (![(1 / 2 : ℝ), 1 / 2]) (1 / 2) :=
      ⟨hhalf, Fin.forall_fin_two.2 ⟨by norm_num [offPathCounterexampleGame, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two],
        by norm_num [offPathCounterexampleGame, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩⟩
    exact (BimatrixGame.isMaximinOptimal_and_isMinimaxOptimal_of_feasible hmax hmin).2
  refine ⟨hm_opt, fun x hx hcorr => ?_⟩
  have hcol := hcorr.col_le 1 0
  have hxsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.sum_eq_one
  simp only [Matrix.vecMulVec_apply, offPathCounterexampleGame, Matrix.of_apply,
    Fin.sum_univ_two, Matrix.cons_val_one] at hcol
  norm_num at hcol
  linarith

end TwoPlayerUnfairDHR

section ThreePlayerObstruction

/-- A 3-player, 2-action normal-form game witnessing why two-player minimax punishment does not
generalize to `n ≥ 3` players (§V): when players 1 and 2 match (`s 1 = s 2`), player 0
plays Matching Pennies (`1` if `s 0 = s 1`, `0` otherwise); when players 1 and 2 mismatch
(`s 1 ≠ s 2`), player 0 earns `2`. Players 1 and 2 have constant payoff `0`. -/
def threePlayerObstructionGame : NormalFormGame (Fin 3) (fun _ => Bool) where
  payoff
    | 0 => fun s => if s 1 = s 2 then (if s 0 = s 1 then 1 else 0) else 2
    | 1 => fun _ => 0
    | 2 => fun _ => 0

/-- Correlated equilibrium of `threePlayerObstructionGame` placing probability `1 / 4` on each of
the four profiles with `s 1 = s 2`, giving player 0 expected payoff `1 / 2`. -/
noncomputable def threePlayerObstructionCE : Convexity.StdSimplex ℝ (Fin 3 → Bool) where
  weights := Finsupp.equivFunOnFinite.symm fun s => if s 1 = s 2 then (1 / 4 : ℝ) else 0
  nonneg s := by
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_equivFunOnFinite_symm]
    split_ifs <;> norm_num
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun s => (s 0, s 1, s 2)
        invFun := fun t => ![t.1, t.2.1, t.2.2]
        left_inv := fun s => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← e.symm.sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_symm_mk]
    norm_num

/-- `threePlayerObstructionCE` is a correlated equilibrium of `threePlayerObstructionGame`. -/
theorem threePlayerObstructionCE_isCorrelated :
    IsCorrelatedEquilibrium threePlayerObstructionGame threePlayerObstructionCE := by
  rw [isCorrelatedEquilibrium_iff_switching]
  intro i δ
  rw [expectedPayoff_eq_sum, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun s => (s 0, s 1, s 2)
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun s => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← e.symm.sum_comp, ← e.symm.sum_comp]
  fin_cases i
  · cases h0 : δ false <;> cases h1 : δ true <;>
      simp [Fintype.sum_prod_type, e, threePlayerObstructionCE,
        threePlayerObstructionGame, h0, h1]
  · simp [threePlayerObstructionGame]
  · simp [threePlayerObstructionGame]

/-- Under `threePlayerObstructionCE`, player 0 earns expected payoff `1 / 2`. -/
theorem threePlayerObstructionCE_payoff_zero :
    expectedPayoff threePlayerObstructionGame threePlayerObstructionCE 0 = 1 / 2 := by
  rw [expectedPayoff_eq_sum]
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun s => (s 0, s 1, s 2)
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun s => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_symm_mk,
    threePlayerObstructionCE, Finsupp.coe_equivFunOnFinite_symm, threePlayerObstructionGame]
  norm_num

/-- **Three-player independent minimax lower bound**: against EVERY independent mixed punishment
profile `(y₁, y₂)` chosen by players 1 and 2 without a mediator, player 0 has a pure best response
yielding expected payoff at least `1` (strictly exceeding its correlated equilibrium payoff
`1 / 2`). -/
theorem threePlayerObstruction_independent_minimax_ge_one (y₁ y₂ : Bool → ℝ)
    (hy₁ : IsMixedStrategy y₁) (hy₂ : IsMixedStrategy y₂) :
    ∃ a : Bool, 1 ≤ ∑ s₁ : Bool, ∑ s₂ : Bool,
      y₁ s₁ * y₂ s₂ * threePlayerObstructionGame.payoff 0 ![a, s₁, s₂] := by
  set p : ℝ := y₁ false
  set q : ℝ := y₂ false
  have hp0 : 0 ≤ p := hy₁.nonneg false
  have hq0 : 0 ≤ q := hy₂.nonneg false
  have hp1 : y₁ true = 1 - p := by
    have h := hy₁.sum_eq_one
    rw [Fintype.sum_bool] at h
    linarith
  have hq1 : y₂ true = 1 - q := by
    have h := hy₂.sum_eq_one
    rw [Fintype.sum_bool] at h
    linarith
  have hp1_nn : 0 ≤ 1 - p := hp1 ▸ hy₁.nonneg true
  have hq1_nn : 0 ≤ 1 - q := hq1 ▸ hy₂.nonneg true
  have hfalse : (∑ s₁ : Bool, ∑ s₂ : Bool,
        y₁ s₁ * y₂ s₂ * threePlayerObstructionGame.payoff 0 ![false, s₁, s₂]) =
      p * q + 2 * (p * (1 - q) + (1 - p) * q) := by
    simp only [Fintype.sum_bool, threePlayerObstructionGame, hp1, hq1]
    norm_num
    ring
  have htrue : (∑ s₁ : Bool, ∑ s₂ : Bool,
        y₁ s₁ * y₂ s₂ * threePlayerObstructionGame.payoff 0 ![true, s₁, s₂]) =
      (1 - p) * (1 - q) + 2 * (p * (1 - q) + (1 - p) * q) := by
    simp only [Fintype.sum_bool, threePlayerObstructionGame, hp1, hq1]
    norm_num
    ring
  by_contra hlt
  push Not at hlt
  have hf := hlt false
  have ht := hlt true
  rw [hfalse] at hf
  rw [htrue] at ht
  set a : ℝ := p * q
  set b : ℝ := (1 - p) * (1 - q)
  set c : ℝ := p * (1 - q) + (1 - p) * q
  have habc : a + b + c = 1 := by simp only [a, b, c]; ring
  have hc_nn : 0 ≤ c := add_nonneg (mul_nonneg hp0 hq1_nn) (mul_nonneg hp1_nn hq0)
  have hdisc : 4 * a * b ≤ c ^ 2 := by
    have hid : c ^ 2 - 4 * a * b = (p - q) ^ 2 := by simp only [a, b, c]; ring
    nlinarith [sq_nonneg (p - q)]
  have hc3 : 3 * c < 1 := by linarith
  have hprod : 0 < (1 - 2 * c - a) * (1 - 2 * c - b) := mul_pos (by linarith) (by linarith)
  have hexp : (1 - 2 * c - a) * (1 - 2 * c - b) = a * b - c * (1 - 2 * c) := by nlinarith
  nlinarith

/-- **Non-generalization of two-player minimax punishment to `n ≥ 3` players** (§V):
there exists a finite 3-player normal-form game and a correlated equilibrium `D` in which player 0
receives strictly less expected payoff than player 0 can guarantee against ANY independent mixed
punishment profile of players 1 and 2. -/
theorem exists_threePlayer_ce_lt_independent_minimax :
    ∃ (G : NormalFormGame (Fin 3) (fun _ => Bool))
      (D : Convexity.StdSimplex ℝ (Fin 3 → Bool)),
      IsCorrelatedEquilibrium G D ∧
        ∀ y₁ y₂ : Bool → ℝ, IsMixedStrategy y₁ → IsMixedStrategy y₂ →
          ∃ a : Bool, expectedPayoff G D 0 <
            ∑ s₁ : Bool, ∑ s₂ : Bool, y₁ s₁ * y₂ s₂ * G.payoff 0 ![a, s₁, s₂] := by
  refine ⟨threePlayerObstructionGame, threePlayerObstructionCE,
    threePlayerObstructionCE_isCorrelated, fun y₁ y₂ hy₁ hy₂ => ?_⟩
  obtain ⟨a, ha⟩ := threePlayerObstruction_independent_minimax_ge_one y₁ y₂ hy₁ hy₂
  exact ⟨a, by linarith [threePlayerObstructionCE_payoff_zero]⟩

end ThreePlayerObstruction

end Papers.arxiv_1001_0054
