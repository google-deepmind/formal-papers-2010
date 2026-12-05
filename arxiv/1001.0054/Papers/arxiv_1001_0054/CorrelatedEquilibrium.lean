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

public import Papers.arxiv_1001_0054.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Theorem One, Private-Signal Equivalence, and Correlated Equilibrium Benefits (`arXiv:1001.0054`)

This module formalizes the core equilibrium results of Sections II and III of Thomas Kellam Meyer,
*Cryptographic Implications for Artificially Mediated Games* (`arXiv:1001.0054`):

## Main results

* `Papers.arxiv_1001_0054.theorem_one`: **Theorem One** (`paper.md:27`, citing Katz [1]) — a
  distribution `D` leads to a correlated equilibrium of `X` if and only if for every profile `k` in
  the support of `D`, every player `i`, and every alternative strategy `s'`, the conditional
  expected payoff `u_i(s', s_{-i}^* | s_i^* = k_i)` does not exceed `u_i(k_i, s_{-i}^* | s_i^* =
  k_i)`.
* `Papers.arxiv_1001_0054.fullProfileCond_iff_support_isPureNash` and
  `Papers.arxiv_1001_0054.not_fullProfileCond_chickenOptimalCorrelated`: formalization-note
  comparison proving that literal conditioning on the full outcome vector `k` characterizes
  mixtures of pure Nash equilibria and fails on `chickenOptimalCorrelated`.
* `Papers.arxiv_1001_0054.isCorrelatedEquilibrium_inducedOutcomeDist_of_isPureNash` and
  `Papers.arxiv_1001_0054.exists_signalExtension_isPureNash_of_isCorrelatedEquilibrium`:
  Aumann's / Hart–Mas-Colell's equivalence between correlated equilibria of `X` and pure Nash
  equilibria of private-signal extensions `Γ` (`paper.md:33-38`, citing [5, 6]).
* `Papers.arxiv_1001_0054.chicken_correlated_mem_sdiff_convexHull_isNash` and
  `Papers.arxiv_1001_0054.chicken_correlated_payoffVec_notMem_convexHull_nashPayoffs`:
  correlated equilibria achieving distributions and payoff vectors strictly outside the convex hull
  of all Nash equilibria (`paper.md:18`, citing Katz [1]).
* `Papers.arxiv_1001_0054.exists_correlated_strictly_better_than_all_nash`: existence of a finite
  normal-form game admitting a correlated equilibrium that gives every player strictly higher
  expected payoff than every mixed Nash equilibrium (`paper.md:40`, citing Katz [1]).
-/

public section

namespace Papers.arxiv_1001_0054

open Cslib.GameTheory
open Finset Function Matrix

section TheoremOne

variable {ι : Type*} {S : ι → Type*} [DecidableEq ι]

/-- Weighted conditional characterization of correlated equilibria on a `NormalFormGame`, derived
directly from `Cslib.GameTheory.CostGame.isCorrelatedEquilibrium_iff`. -/
theorem isCorrelatedEquilibrium_iff_weighted_cond [∀ j, DecidableEq (S j)] (G : NormalFormGame ι S)
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) :
    IsCorrelatedEquilibrium G D ↔
      ∀ i (a b : S i),
        (D.weights.sum fun s w => if s i = a then w * G.payoff i (update s i b) else 0) ≤
        (D.weights.sum fun s w => if s i = a then w * G.payoff i (update s i a) else 0) := by
  rw [isCorrelatedEquilibrium_toCostGame_iff, CostGame.isCorrelatedEquilibrium_iff]
  refine forall₃_congr fun i a b => ?_
  have hL :
      D.weights.sum (fun s w => w * if s i = a then G.toCostGame.cost i s else 0) =
        -(D.weights.sum fun s w => if s i = a then w * G.payoff i (update s i a) else 0) := by
    simp only [Finsupp.sum, PayoffGame.toCostGame_cost, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with hs
    · rw [← hs, update_eq_self, mul_neg]
    · simp
  have hR :
      D.weights.sum (fun s w => w * if s i = a then G.toCostGame.cost i (update s i b) else 0) =
        -(D.weights.sum fun s w => if s i = a then w * G.payoff i (update s i b) else 0) := by
    simp only [Finsupp.sum, PayoffGame.toCostGame_cost, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · rw [mul_neg]
    · simp
  rw [hL, hR, neg_le_neg_iff]

/-- **Theorem One** (`paper.md:27`, citing Katz [1]): a distribution `D` over outcomes leads to a
correlated equilibrium of `G` if and only if for every profile `k` in the support of `D`, every
player `i`, and every alternative strategy `s' : S i`, the conditional expected payoff of deviating
to `s'` given recommendation `k i` does not exceed the conditional expected payoff of following
`k i`. -/
theorem theorem_one [∀ j, DecidableEq (S j)] (G : NormalFormGame ι S)
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) :
    IsCorrelatedEquilibrium G D ↔
      ∀ k ∈ D.weights.support, ∀ i (s' : S i),
        condExpectedPayoff G D i (k i) s' ≤ condExpectedPayoff G D i (k i) (k i) := by
  rw [isCorrelatedEquilibrium_iff_weighted_cond]
  constructor
  · intro h k hk i s'
    have hpos : 0 < marginalProb D i (k i) := marginalProb_pos_of_mem_support hk i
    exact (condExpectedPayoff_le_iff_of_pos G D i (k i) s' (k i) hpos).2 (h i (k i) s')
  · intro h i a b
    by_cases hex : ∃ k ∈ D.weights.support, k i = a
    · rcases hex with ⟨k, hk, rfl⟩
      have hpos : 0 < marginalProb D i (k i) := marginalProb_pos_of_mem_support hk i
      exact (condExpectedPayoff_le_iff_of_pos G D i (k i) b (k i) hpos).1 (h k hk i b)
    · have hzero : ∀ c : S i,
          (D.weights.sum fun s w => if s i = a then w * G.payoff i (update s i c) else 0) = 0 := by
        intro c
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hne : s i ≠ a := fun hEq => hex ⟨s, hs, hEq⟩
        simp [hne]
      rw [hzero b, hzero a]

/-- **Theorem One for a mediated game `Ψ`** (`paper.md:24-27`): the mediator's distribution
`Ψ.dist` forms a correlated equilibrium of `Ψ.base` iff recommendation-conditioned expected utility
is maximized by following every recommendation in `Ψ.dist.weights.support`. -/
theorem mediatedGame_isCorrelatedEquilibrium_iff [∀ j, DecidableEq (S j)]
    (Ψ : MediatedGame ι S) :
    IsCorrelatedEquilibrium Ψ.base Ψ.dist ↔
      ∀ k ∈ Ψ.dist.weights.support, ∀ i (s' : S i),
        condExpectedPayoff Ψ.base Ψ.dist i (k i) s' ≤
          condExpectedPayoff Ψ.base Ψ.dist i (k i) (k i) :=
  theorem_one Ψ.base Ψ.dist

/-- **Full-profile conditioning characterizes mixtures of pure Nash equilibria** (Formalization Note
on `paper.md:27`): requiring `u_i(a, k_{-i}) ≤ u_i(k)` for every `k` in the support of `D` is
equivalent to requiring every profile in the support of `D` to be a pure Nash equilibrium. -/
theorem fullProfileCond_iff_support_isPureNash (G : NormalFormGame ι S)
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) :
    FullProfileCond G D ↔ ∀ k ∈ D.weights.support, G.IsPureNash k :=
  fullProfileCond_iff G D

/-- Every distribution satisfying `FullProfileCond G D` is a correlated equilibrium. -/
theorem FullProfileCond.isCorrelatedEquilibrium {G : NormalFormGame ι S}
    {D : Convexity.StdSimplex ℝ (∀ j, S j)} (h : FullProfileCond G D) :
    IsCorrelatedEquilibrium G D := by
  rw [fullProfileCond_iff] at h
  rw [isCorrelatedEquilibrium_iff_switching]
  intro i δ
  rw [expectedPayoff_eq_finsupp_sum]
  simp only [Finsupp.sum]
  refine Finset.sum_le_sum fun k hk => ?_
  exact mul_le_mul_of_nonneg_left (h k hk i (δ (k i))) (D.weights_nonneg k)

end TheoremOne

section SignalEquivalence

/-- **Aumann / Hart–Mas-Colell Theorem, forward direction** (`paper.md:33-38`, citing [5, 6]):
if `f` is a pure Nash equilibrium of the private-signal extension `Γ = signalExtensionGame G I`,
then its induced distribution `inducedOutcomeDist I f` on action profiles is a correlated
equilibrium of the base game `G`. -/
theorem isCorrelatedEquilibrium_inducedOutcomeDist_of_isPureNash
    {ι Ω : Type*} {S T : ι → Type*} [DecidableEq ι]
    (G : NormalFormGame ι S) (I : SignalStructure ι Ω T) {f : ∀ j, T j → S j}
    (hf : (signalExtensionGame G I).IsPureNash f) :
    IsCorrelatedEquilibrium G (inducedOutcomeDist I f) := by
  rw [isCorrelatedEquilibrium_iff_switching]
  intro i δ
  rw [expectedPayoff_eq_finsupp_sum, inducedOutcomeDist_sum, inducedOutcomeDist_sum]
  have hdev := hf i (δ ∘ f i)
  rw [signalExtensionGame_payoff, signalExtensionGame_payoff] at hdev
  have hfun : ∀ ω : Ω,
      update (fun j => f j (I.signal j ω)) i (δ (f i (I.signal i ω))) =
        fun j => update f i (δ ∘ f i) j (I.signal j ω) := fun ω => by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simpa only [hfun] using hdev

/-- Truthful play `fun _ => id` under `canonicalSignalStructure D` induces the distribution `D`. -/
theorem inducedOutcomeDist_canonicalSignalStructure {ι : Type*} {S : ι → Type*}
    (D : Convexity.StdSimplex ℝ (∀ j, S j)) :
    inducedOutcomeDist (canonicalSignalStructure D) (fun _ => id) = D := by
  rw [inducedOutcomeDist_eq_map, canonicalSignalStructure_prior]
  have hid : (fun (ω : ∀ j, S j) j => id ((canonicalSignalStructure D).signal j ω)) = id := by
    funext ω j
    simp only [canonicalSignalStructure_signal, id_eq]
  rw [hid, Convexity.StdSimplex.map_id]

/-- Truthful play in the canonical signal extension of `D` is a pure Nash equilibrium iff `D` is a
correlated equilibrium of `G`. -/
theorem isPureNash_canonicalSignalExtension_iff {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    (G : NormalFormGame ι S) (D : Convexity.StdSimplex ℝ (∀ j, S j)) :
    (signalExtensionGame G (canonicalSignalStructure D)).IsPureNash (fun _ => id) ↔
      IsCorrelatedEquilibrium G D := by
  rw [isCorrelatedEquilibrium_iff_switching]
  refine forall₂_congr fun i δ => ?_
  have hupd : ∀ s : ∀ j, S j,
      (fun j => update (fun k => (id : S k → S k)) i δ j (s j)) = update s i (δ (s i)) := by
    intro s
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp only [signalExtensionGame_payoff, canonicalSignalStructure_prior,
    canonicalSignalStructure_signal, expectedPayoff_eq_finsupp_sum, id_eq, hupd]

/-- **Aumann / Hart–Mas-Colell Theorem, converse direction** (`paper.md:33-38`, citing [5, 6]):
every correlated equilibrium `D` of `G` arises as the induced outcome distribution of a pure Nash
equilibrium in a private-signal extension `Γ` of `G`. -/
theorem exists_signalExtension_isPureNash_of_isCorrelatedEquilibrium
    {ι : Type*} {S : ι → Type*} [DecidableEq ι]
    {G : NormalFormGame ι S} {D : Convexity.StdSimplex ℝ (∀ j, S j)}
    (hD : IsCorrelatedEquilibrium G D) :
    ∃ (I : SignalStructure ι (∀ j, S j) S) (f : ∀ j, S j → S j),
      (signalExtensionGame G I).IsPureNash f ∧ inducedOutcomeDist I f = D :=
  ⟨canonicalSignalStructure D, fun _ => id,
    (isPureNash_canonicalSignalExtension_iff G D).2 hD,
    inducedOutcomeDist_canonicalSignalStructure D⟩

end SignalEquivalence

section CorrelatedBenefits

/-- Convert a bimatrix joint probability matrix `P` into a `StdSimplex` distribution on
`∀ b, PureStrategy M N b`. -/
noncomputable def matrixToSimplex {M N : Type*} [Fintype M] [Fintype N]
    {P : Matrix M N ℝ} (hnn : ∀ i j, 0 ≤ P i j) (hsum : ∑ i, ∑ j, P i j = 1) :
    Convexity.StdSimplex ℝ (∀ b, BimatrixGame.PureStrategy M N b) where
  weights := Finsupp.equivFunOnFinite.symm (BimatrixGame.jointWeight P)
  nonneg s := by
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_equivFunOnFinite_symm,
      BimatrixGame.jointWeight_apply]
    exact hnn _ _
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    let e : (∀ b, BimatrixGame.PureStrategy M N b) ≃ M × N :=
      { toFun := fun s => (ULift.down (s false), ULift.down (s true))
        invFun := fun p b => match b with | false => ULift.up p.1 | true => ULift.up p.2
        left_inv := fun s => by funext b; cases b <;> rfl
        right_inv := fun _ => rfl }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simpa [e, BimatrixGame.jointWeight_apply] using hsum

/-- Recovering the matrix from `matrixToSimplex` yields `P`. -/
theorem jointMatrix_matrixToSimplex {M N : Type*} [Fintype M] [Fintype N]
    {P : Matrix M N ℝ} (hnn : ∀ i j, 0 ≤ P i j) (hsum : ∑ i, ∑ j, P i j = 1) :
    BimatrixGame.jointMatrix (matrixToSimplex hnn hsum) = P := by
  ext i j
  simp [BimatrixGame.jointMatrix_apply, matrixToSimplex, BimatrixGame.jointWeight_apply]

/-- Expected payoff pair `(E_P[u_1], E_P[u_2])` of a two-player bimatrix game under a joint
distribution matrix `P`. -/
def bimatrixPayoffVec {M N : Type*} [Fintype M] [Fintype N]
    (G : BimatrixGame M N) (P : Matrix M N ℝ) : ℝ × ℝ :=
  (∑ i, ∑ j, P i j * G.A i j, ∑ i, ∑ j, P i j * G.B i j)

/-- **Correlated equilibrium outside the convex hull of Nash distributions** (`paper.md:18`, citing
Katz [1]), recalled directly from `CslibFrontier.GameTheory.Bimatrix.CorrelatedPolytope`. -/
theorem chicken_correlated_mem_sdiff_convexHull_isNash :
    BimatrixGame.chickenOptimalCorrelated ∈
      BimatrixGame.chickenGame.correlatedPolytope \
        convexHull ℝ
          {Q | ∃ x y, BimatrixGame.chickenGame.IsNash x y ∧ Matrix.vecMulVec x y = Q} :=
  BimatrixGame.chickenOptimalCorrelated_mem_sdiff_convexHull_isNash

/-- **Correlated equilibrium payoff vector outside the convex hull of all Nash payoff vectors**
(`paper.md:18`, citing Katz [1]): in the `2 × 2` Chicken game, `chickenOptimalCorrelated` achieves
payoffs summing to `20 / 3`, strictly exceeding the maximum Nash payoff sum `6`, placing it
strictly outside the convex hull of all Nash equilibrium payoff vectors. -/
theorem chicken_correlated_payoffVec_notMem_convexHull_nashPayoffs :
    bimatrixPayoffVec BimatrixGame.chickenGame BimatrixGame.chickenOptimalCorrelated ∉
      convexHull ℝ {v : ℝ × ℝ | ∃ x y, BimatrixGame.chickenGame.IsNash x y ∧
        v = (BimatrixGame.chickenGame.payoff₁ x y, BimatrixGame.chickenGame.payoff₂ x y)} := by
  intro hmem
  have hconv : Convex ℝ {v : ℝ × ℝ | v.1 + v.2 ≤ 6} := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ s t hs ht hst
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    nlinarith
  have hle : (bimatrixPayoffVec BimatrixGame.chickenGame
        BimatrixGame.chickenOptimalCorrelated).1 +
      (bimatrixPayoffVec BimatrixGame.chickenGame
        BimatrixGame.chickenOptimalCorrelated).2 ≤ 6 := by
    refine convexHull_min (fun v hv => ?_) hconv hmem
    rcases hv with ⟨x, y, hNash, rfl⟩
    rw [Set.mem_ofPred_eq]
    rcases BimatrixGame.chickenGame_isNash_iff.1 hNash with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [BimatrixGame.payoff₁_eq_dotProduct, BimatrixGame.payoff₂_eq_dotProduct,
        BimatrixGame.chickenGame_A, BimatrixGame.chickenGame_B, Matrix.mulVec, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two]
  have hsum_eq :
      (bimatrixPayoffVec BimatrixGame.chickenGame BimatrixGame.chickenOptimalCorrelated).1 +
        (bimatrixPayoffVec BimatrixGame.chickenGame BimatrixGame.chickenOptimalCorrelated).2 =
        BimatrixGame.chickenGame.socialWelfare BimatrixGame.chickenOptimalCorrelated := by
    simp only [bimatrixPayoffVec, BimatrixGame.socialWelfare_def, ← Finset.sum_add_distrib,
      ← mul_add]
  rw [hsum_eq, BimatrixGame.chickenGame_socialWelfare_optimalCorrelated] at hle
  linarith

/-- The simplex distribution corresponding to `BimatrixGame.chickenOptimalCorrelated`. -/
noncomputable def chickenOptimalCorrelatedDist :
    Convexity.StdSimplex ℝ (∀ b, BimatrixGame.PureStrategy (Fin 2) (Fin 2) b) :=
  matrixToSimplex
    (P := BimatrixGame.chickenOptimalCorrelated)
    (BimatrixGame.mem_correlatedPolytope_iff.1
      BimatrixGame.chickenOptimalCorrelated_mem_correlatedPolytope).nonneg
    (BimatrixGame.mem_correlatedPolytope_iff.1
      BimatrixGame.chickenOptimalCorrelated_mem_correlatedPolytope).sum_eq_one

/-- **Non-vacuity witness for `MediatedGame` and `theorem_one`**: the Chicken game equipped with
`chickenOptimalCorrelatedDist` is a non-degenerate correlated equilibrium (whose joint matrix is
not even in the convex hull of Nash equilibria). -/
theorem mediatedGame_chicken_nonvacuity :
    let Ψ : MediatedGame Bool (BimatrixGame.PureStrategy (Fin 2) (Fin 2)) :=
      ⟨bimatrixToNormalForm BimatrixGame.chickenGame, chickenOptimalCorrelatedDist⟩
    IsCorrelatedEquilibrium Ψ.base Ψ.dist ∧
      (∀ k ∈ Ψ.dist.weights.support, ∀ i (s' : BimatrixGame.PureStrategy (Fin 2) (Fin 2) i),
        condExpectedPayoff Ψ.base Ψ.dist i (k i) s' ≤
          condExpectedPayoff Ψ.base Ψ.dist i (k i) (k i)) := by
  have hce : IsCorrelatedEquilibrium (bimatrixToNormalForm BimatrixGame.chickenGame)
      chickenOptimalCorrelatedDist := by
    rw [isCorrelatedEquilibrium_bimatrixToNormalForm_iff, chickenOptimalCorrelatedDist,
      jointMatrix_matrixToSimplex]
    exact BimatrixGame.mem_correlatedPolytope_iff.1
      BimatrixGame.chickenOptimalCorrelated_mem_correlatedPolytope
  exact ⟨hce, (theorem_one _ _).1 hce⟩

/-- **Formalization Note witness on Theorem One (`paper.md:27`)**: `chickenOptimalCorrelatedDist`
is a genuine correlated equilibrium of Chicken, yet it violates `FullProfileCond` because every
pure Nash equilibrium of Chicken has social welfare at most `6`, whereas
`chickenOptimalCorrelated` achieves social welfare `20 / 3 > 6`. -/
theorem not_fullProfileCond_chickenOptimalCorrelated :
    IsCorrelatedEquilibrium (bimatrixToNormalForm BimatrixGame.chickenGame)
      chickenOptimalCorrelatedDist ∧
    ¬ FullProfileCond (bimatrixToNormalForm BimatrixGame.chickenGame)
        chickenOptimalCorrelatedDist := by
  refine ⟨mediatedGame_chicken_nonvacuity.1, fun hfull => ?_⟩
  rw [fullProfileCond_iff] at hfull
  have hpure_le : ∀ k ∈ chickenOptimalCorrelatedDist.weights.support,
      (bimatrixToNormalForm BimatrixGame.chickenGame).payoff false k +
        (bimatrixToNormalForm BimatrixGame.chickenGame).payoff true k ≤ 6 := by
    intro k hk
    have hne := hfull k hk
    have h0 := hne false (ULift.up 0)
    have h1 := hne false (ULift.up 1)
    have h2 := hne true (ULift.up 0)
    have h3 := hne true (ULift.up 1)
    rcases hkf : k false with ⟨r⟩
    rcases hkt : k true with ⟨c⟩
    fin_cases r <;> fin_cases c <;>
      simp only [bimatrixToNormalForm_payoff_false, bimatrixToNormalForm_payoff_true,
        BimatrixGame.chickenGame_A, BimatrixGame.chickenGame_B, update_self,
        update_of_ne (by decide : true ≠ false), update_of_ne (by decide : false ≠ true),
        hkf, hkt, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one] at h0 h1 h2 h3 ⊢
    · norm_num at h1
    · norm_num
    · norm_num
    · norm_num at h0
  have hsum_le :
      chickenOptimalCorrelatedDist.weights.sum (fun k w =>
        w * ((bimatrixToNormalForm BimatrixGame.chickenGame).payoff false k +
          (bimatrixToNormalForm BimatrixGame.chickenGame).payoff true k)) ≤ 6 := by
    have htot :
        ∑ k ∈ chickenOptimalCorrelatedDist.weights.support,
          chickenOptimalCorrelatedDist.weights k = 1 :=
      chickenOptimalCorrelatedDist.total
    calc
      chickenOptimalCorrelatedDist.weights.sum (fun k w =>
            w * ((bimatrixToNormalForm BimatrixGame.chickenGame).payoff false k +
              (bimatrixToNormalForm BimatrixGame.chickenGame).payoff true k))
          ≤ chickenOptimalCorrelatedDist.weights.sum (fun _ w => w * 6) := by
            simp only [Finsupp.sum]
            exact Finset.sum_le_sum fun k hk =>
              mul_le_mul_of_nonneg_left (hpure_le k hk)
                (chickenOptimalCorrelatedDist.weights_nonneg k)
      _ = 6 := by
            rw [Finsupp.sum, ← Finset.sum_mul, htot, one_mul]
  have hsw :
      chickenOptimalCorrelatedDist.weights.sum (fun k w =>
        w * ((bimatrixToNormalForm BimatrixGame.chickenGame).payoff false k +
          (bimatrixToNormalForm BimatrixGame.chickenGame).payoff true k)) =
      BimatrixGame.chickenGame.socialWelfare BimatrixGame.chickenOptimalCorrelated := by
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    let e : (∀ b, BimatrixGame.PureStrategy (Fin 2) (Fin 2) b) ≃ Fin 2 × Fin 2 :=
      { toFun := fun s => (ULift.down (s false), ULift.down (s true))
        invFun := fun q b => match b with | false => ULift.up q.1 | true => ULift.up q.2
        left_inv := fun s => by funext b; cases b <;> rfl
        right_inv := fun _ => rfl }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp only [BimatrixGame.socialWelfare_def, e, Equiv.coe_fn_symm_mk,
      chickenOptimalCorrelatedDist, matrixToSimplex, Finsupp.coe_equivFunOnFinite_symm,
      BimatrixGame.jointWeight_apply, bimatrixToNormalForm_payoff_false,
      bimatrixToNormalForm_payoff_true]
  rw [hsw, BimatrixGame.chickenGame_socialWelfare_optimalCorrelated] at hsum_le
  linarith

/-! ### Strict Payoff Superiority Over All Nash Equilibria (`paper.md:40`, Katz [1]) -/

/-- Symmetric `3 × 3` generalized Rock–Paper–Scissors payoff matrix: ties yield `0`, beating the
opponent yields `3`, and losing yields `1`. -/
def superiorityPayoffMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    if i = j then 0 else if (i.val + 1) % 3 = j.val then 1 else 3

/-- Symmetric `3 × 3` bimatrix game witnessing strict Pareto superiority of a correlated
equilibrium over every Nash equilibrium (`paper.md:40`, quoting Katz [1]). -/
def superiorityGame : BimatrixGame (Fin 3) (Fin 3) :=
  BimatrixGame.ofSymmetric superiorityPayoffMatrix

/-- Uniform off-diagonal correlated equilibrium of `superiorityGame`, placing weight `1 / 6` on
each of the six distinct strategy pairs `(i, j)` with `i ≠ j`. -/
noncomputable def superiorityCorrelated : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = j then 0 else 1 / 6

/-- `superiorityCorrelated` is a correlated equilibrium of `superiorityGame`. -/
theorem superiorityCorrelated_isCorrelated :
    superiorityGame.IsCorrelated superiorityCorrelated := by
  refine ⟨fun i j => ?_, ?_, fun i i' => ?_, fun j j' => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [superiorityCorrelated]
  · norm_num [superiorityCorrelated, Fin.sum_univ_three]
  · fin_cases i <;> fin_cases i' <;>
      norm_num [superiorityCorrelated, superiorityGame, superiorityPayoffMatrix, Fin.sum_univ_three]
  · fin_cases j <;> fin_cases j' <;>
      norm_num [superiorityCorrelated, superiorityGame, superiorityPayoffMatrix, Fin.sum_univ_three]

private theorem superiority_mulVec_eval (y : Fin 3 → ℝ) :
    (superiorityGame.A *ᵥ y) 0 = y 1 + 3 * y 2 ∧
    (superiorityGame.A *ᵥ y) 1 = 3 * y 0 + y 2 ∧
    (superiorityGame.A *ᵥ y) 2 = y 0 + 3 * y 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [superiorityGame, superiorityPayoffMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem superiority_vecMul_eval (x : Fin 3 → ℝ) :
    (x ᵥ* superiorityGame.B) 0 = x 1 + 3 * x 2 ∧
    (x ᵥ* superiorityGame.B) 1 = 3 * x 0 + x 2 ∧
    (x ᵥ* superiorityGame.B) 2 = x 0 + 3 * x 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [superiorityGame, superiorityPayoffMatrix, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      mul_comm]

private theorem superiorityGame_unique_nash_aux {x y : Fin 3 → ℝ}
    (h : superiorityGame.IsNash x y) :
    (∀ i : Fin 3, 0 < y i) ∧ (∀ i : Fin 3, 0 < x i) := by
  obtain ⟨h₁, h₂⟩ := BimatrixGame.isNash_iff.1 h
  have hx := h₁.isMixedStrategy
  have hy := h₂.isMixedStrategy
  have hxsum : x 0 + x 1 + x 2 = 1 := by simpa [Fin.sum_univ_three] using hx.sum_eq_one
  have hysum : y 0 + y 1 + y 2 = 1 := by simpa [Fin.sum_univ_three] using hy.sum_eq_one
  have hxnn : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 := ⟨hx.nonneg 0, hx.nonneg 1, hx.nonneg 2⟩
  have hynn : 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 := ⟨hy.nonneg 0, hy.nonneg 1, hy.nonneg 2⟩
  have hAy := superiority_mulVec_eval y
  have hxB := superiority_vecMul_eval x
  have hzero₁ : ∀ i i' : Fin 3,
      (superiorityGame.A *ᵥ y) i < (superiorityGame.A *ᵥ y) i' → x i = 0 := fun i i' hlt =>
    by_contra fun hne => not_le_of_gt hlt <| BimatrixGame.isPureBestResponse₁_iff.1
      ((BimatrixGame.isBestResponse₁_iff.1 h₁).2 i ((hx.nonneg i).lt_of_ne' hne)) i'
  have hzero₂ : ∀ j j' : Fin 3,
      (x ᵥ* superiorityGame.B) j < (x ᵥ* superiorityGame.B) j' → y j = 0 := fun j j' hlt =>
    by_contra fun hne => not_le_of_gt hlt <| BimatrixGame.isPureBestResponse₂_iff.1
      ((BimatrixGame.isBestResponse₂_iff.1 h₂).2 j ((hy.nonneg j).lt_of_ne' hne)) j'
  have hy_pos : ∀ i : Fin 3, 0 < y i := by
    intro i
    fin_cases i
    · refine hynn.1.lt_of_ne' fun hy0 => ?_
      have hx1 : x 1 = 0 := hzero₁ 1 0 (by linarith)
      have hy2 : y 2 = 0 := hzero₂ 2 1 (by linarith)
      have hy1 : y 1 = 1 := by linarith
      have hx0 : x 0 = 0 := hzero₁ 0 2 (by linarith)
      have hx2 : x 2 = 1 := by linarith
      have hy1' : y 1 = 0 := hzero₂ 1 0 (by linarith)
      linarith
    · refine hynn.2.1.lt_of_ne' fun hy1 => ?_
      have hx2 : x 2 = 0 := hzero₁ 2 1 (by linarith)
      have hy0 : y 0 = 0 := hzero₂ 0 2 (by linarith)
      have hy2 : y 2 = 1 := by linarith
      have hx1 : x 1 = 0 := hzero₁ 1 0 (by linarith)
      have hx0 : x 0 = 1 := by linarith
      have hy2' : y 2 = 0 := hzero₂ 2 1 (by linarith)
      linarith
    · refine hynn.2.2.lt_of_ne' fun hy2 => ?_
      have hx0 : x 0 = 0 := hzero₁ 0 2 (by linarith)
      have hy1 : y 1 = 0 := hzero₂ 1 0 (by linarith)
      have hy0 : y 0 = 1 := by linarith
      have hx2 : x 2 = 0 := hzero₁ 2 1 (by linarith)
      have hx1 : x 1 = 1 := by linarith
      have hy0' : y 0 = 0 := hzero₂ 0 2 (by linarith)
      linarith
  have hx_pos : ∀ i : Fin 3, 0 < x i := by
    intro i
    fin_cases i
    · refine hxnn.1.lt_of_ne' fun hx0 => ?_
      have hy1 : y 1 = 0 := hzero₂ 1 0 (by linarith)
      linarith [hy_pos 1]
    · refine hxnn.2.1.lt_of_ne' fun hx1 => ?_
      have hy2 : y 2 = 0 := hzero₂ 2 1 (by linarith)
      linarith [hy_pos 2]
    · refine hxnn.2.2.lt_of_ne' fun hx2 => ?_
      have hy0 : y 0 = 0 := hzero₂ 0 2 (by linarith)
      linarith [hy_pos 0]
  exact ⟨hy_pos, hx_pos⟩

/-- **Unique Nash equilibrium of `superiorityGame`**: the uniform pair `(1/3, 1/3, 1/3)` is the
unique mixed Nash equilibrium of `superiorityGame`. -/
theorem superiorityGame_isNash_iff {x y : Fin 3 → ℝ} :
    superiorityGame.IsNash x y ↔ x = (fun _ => 1 / 3) ∧ y = (fun _ => 1 / 3) := by
  constructor
  · intro h
    obtain ⟨hy_pos, hx_pos⟩ := superiorityGame_unique_nash_aux h
    obtain ⟨h₁, h₂⟩ := BimatrixGame.isNash_iff.1 h
    have hxsum : x 0 + x 1 + x 2 = 1 := by
      simpa [Fin.sum_univ_three] using h₁.isMixedStrategy.sum_eq_one
    have hysum : y 0 + y 1 + y 2 = 1 := by
      simpa [Fin.sum_univ_three] using h₂.isMixedStrategy.sum_eq_one
    have hAy := superiority_mulVec_eval y
    have hxB := superiority_vecMul_eval x
    have hbr₁ : ∀ i i' : Fin 3, (superiorityGame.A *ᵥ y) i' ≤ (superiorityGame.A *ᵥ y) i :=
      fun i i' => BimatrixGame.isPureBestResponse₁_iff.1
        ((BimatrixGame.isBestResponse₁_iff.1 h₁).2 i (hx_pos i)) i'
    have hbr₂ : ∀ j j' : Fin 3, (x ᵥ* superiorityGame.B) j' ≤ (x ᵥ* superiorityGame.B) j :=
      fun j j' => BimatrixGame.isPureBestResponse₂_iff.1
        ((BimatrixGame.isBestResponse₂_iff.1 h₂).2 j (hy_pos j)) j'
    have hy01 : (superiorityGame.A *ᵥ y) 0 = (superiorityGame.A *ᵥ y) 1 :=
      le_antisymm (hbr₁ 1 0) (hbr₁ 0 1)
    have hy12 : (superiorityGame.A *ᵥ y) 1 = (superiorityGame.A *ᵥ y) 2 :=
      le_antisymm (hbr₁ 2 1) (hbr₁ 1 2)
    have hx01 : (x ᵥ* superiorityGame.B) 0 = (x ᵥ* superiorityGame.B) 1 :=
      le_antisymm (hbr₂ 1 0) (hbr₂ 0 1)
    have hx12 : (x ᵥ* superiorityGame.B) 1 = (x ᵥ* superiorityGame.B) 2 :=
      le_antisymm (hbr₂ 2 1) (hbr₂ 1 2)
    constructor
    · funext i
      fin_cases i
      · change x 0 = 1 / 3; linarith
      · change x 1 = 1 / 3; linarith
      · change x 2 = 1 / 3; linarith
    · funext j
      fin_cases j
      · change y 0 = 1 / 3; linarith
      · change y 1 = 1 / 3; linarith
      · change y 2 = 1 / 3; linarith
  · rintro ⟨rfl, rfl⟩
    have hunif : IsMixedStrategy (fun _ : Fin 3 => (1 / 3 : ℝ)) :=
      isMixedStrategy_iff.2 ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_three]⟩
    have hA_unif : ∀ i : Fin 3, (superiorityGame.A *ᵥ fun _ => (1 / 3 : ℝ)) i = 4 / 3 := by
      intro i
      fin_cases i <;>
        norm_num [superiorityGame, superiorityPayoffMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
    have hB_unif : ∀ j : Fin 3, ((fun _ => (1 / 3 : ℝ)) ᵥ* superiorityGame.B) j = 4 / 3 := by
      intro j
      fin_cases j <;>
        norm_num [superiorityGame, superiorityPayoffMatrix, Matrix.vecMul, dotProduct,
          Fin.sum_univ_three]
    refine BimatrixGame.isNash_iff.2
      ⟨BimatrixGame.isBestResponse₁_iff.2 ⟨hunif, fun i _ =>
          BimatrixGame.isPureBestResponse₁_iff.2 fun i' => by rw [hA_unif i, hA_unif i']⟩,
        BimatrixGame.isBestResponse₂_iff.2 ⟨hunif, fun j _ =>
          BimatrixGame.isPureBestResponse₂_iff.2 fun j' => by rw [hB_unif j, hB_unif j']⟩⟩

/-- **Correlated equilibrium strictly dominates every Nash equilibrium for every player**
(`paper.md:40`, quoting Katz [1]): in the normal-form game `bimatrixToNormalForm superiorityGame`,
the off-diagonal correlated equilibrium yields expected payoff `2` to both players, strictly
exceeding the unique Nash equilibrium payoff `4 / 3` for every player. -/
theorem exists_correlated_strictly_better_than_all_nash :
    ∃ (G : NormalFormGame Bool (BimatrixGame.PureStrategy (Fin 3) (Fin 3)))
      (D : Convexity.StdSimplex ℝ (∀ b, BimatrixGame.PureStrategy (Fin 3) (Fin 3) b)),
      IsCorrelatedEquilibrium G D ∧
        ∀ p, IsMixedNash G p → ∀ i : Bool,
          mixedExpectedPayoff G p i < expectedPayoff G D i := by
  let D := matrixToSimplex superiorityCorrelated_isCorrelated.nonneg
    superiorityCorrelated_isCorrelated.sum_eq_one
  refine ⟨bimatrixToNormalForm superiorityGame, D, ?_, fun p hp i => ?_⟩
  · rw [isCorrelatedEquilibrium_bimatrixToNormalForm_iff, jointMatrix_matrixToSimplex]
    exact superiorityCorrelated_isCorrelated
  · have hp_eq : p = BimatrixGame.profile (fun r => p false (ULift.up r))
        (fun c => p true (ULift.up c)) := BimatrixGame.eq_profile p
    rw [hp_eq] at hp ⊢
    have hNash : superiorityGame.IsNash (fun r => p false (ULift.up r))
        (fun c => p true (ULift.up c)) :=
      (isMixedNash_bimatrixToNormalForm_iff).1 hp
    obtain ⟨hx_eq, hy_eq⟩ := superiorityGame_isNash_iff.1 hNash
    rw [hx_eq, hy_eq]
    have hsum1 : ∑ _r : Fin 3, (1 / 3 : ℝ) = 1 := by norm_num [Fin.sum_univ_three]
    have hExpD : expectedPayoff (bimatrixToNormalForm superiorityGame) D i = 2 := by
      rw [expectedPayoff_eq_sum]
      let e : (∀ b, BimatrixGame.PureStrategy (Fin 3) (Fin 3) b) ≃ Fin 3 × Fin 3 :=
        { toFun := fun s => (ULift.down (s false), ULift.down (s true))
          invFun := fun q b => match b with | false => ULift.up q.1 | true => ULift.up q.2
          left_inv := fun s => by funext b; cases b <;> rfl
          right_inv := fun _ => rfl }
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      cases i <;>
        norm_num [e, D, matrixToSimplex, BimatrixGame.jointWeight_apply,
          bimatrixToNormalForm_payoff_false, bimatrixToNormalForm_payoff_true,
          superiorityCorrelated, superiorityGame, superiorityPayoffMatrix, Fin.sum_univ_three]
    have hExpP : mixedExpectedPayoff (bimatrixToNormalForm superiorityGame)
        (BimatrixGame.profile (fun _ => 1 / 3) (fun _ => 1 / 3)) i = 4 / 3 := by
      cases i
      · rw [mixedExpectedPayoff_eq_neg_expectedCost, bimatrixToNormalForm_toCostGame,
          BimatrixGame.expectedCost_toCostGame_false superiorityGame _ hsum1, neg_neg,
          BimatrixGame.payoff₁_eq_dotProduct]
        norm_num [superiorityGame, superiorityPayoffMatrix, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three]
      · rw [mixedExpectedPayoff_eq_neg_expectedCost, bimatrixToNormalForm_toCostGame,
          BimatrixGame.expectedCost_toCostGame_true superiorityGame _ hsum1, neg_neg,
          BimatrixGame.payoff₂_eq_dotProduct]
        norm_num [superiorityGame, superiorityPayoffMatrix, Matrix.vecMul, dotProduct,
          Fin.sum_univ_three]
    linarith

end CorrelatedBenefits

end Papers.arxiv_1001_0054
