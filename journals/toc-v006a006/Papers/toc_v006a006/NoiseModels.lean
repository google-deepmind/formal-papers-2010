module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navin Goyal and Michael Saks, "Rounds vs.
   Queries Tradeoff in Noisy Computation", toc-v006a006, DOI:
   https://doi.org/10.4086/toc.2010.v006a006. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Noise Models and Monotonicity Lemma (Section 2.1)

This module formalizes Section 2.1 of Goyal and Saks (*Rounds vs. Queries Tradeoff in Noisy
Computation*, Theory of Computing 6(6), 2010, doi:10.4086/toc.2010.v006a006):

* The random noise model (`randomDist`), static adversary model (`IsStaticDist`), and clairvoyant
  adversary model (`IsClairvoyantDist`) over a finite type of query sites `S`.
* The inclusion hierarchy `Random ⊆ Static ⊆ Clairvoyant` (`isStaticDist_randomDist`,
  `IsStaticDist.isClairvoyantDist`).
* Closure of `IsClairvoyantDist` under marginalization (`IsClairvoyantDist.map_restrict`) and
  conditioning on disjoint sites (`IsClairvoyantDist.filter_disjoint`).
* **Lemma 2.1** (stochastic domination): refutation of the literal downward-closed wording
  (`lemma_2_1_counterexample`) and proof of the repaired upward-closed theorem
  (`lemma_2_1_repaired`).
* Majority-vote error bound `(2 * √(ε * (1 - ε))) ^ k` under any clairvoyant adversary
  (`clairvoyant_majority_error_le`).

## Main definitions

* `Papers.toc_v006a006.bernoulliPMF`: clamped Bernoulli coin `PMF Bool`.
* `Papers.toc_v006a006.randomDist`: i.i.d. random noise distribution on `S → Bool`.
* `Papers.toc_v006a006.IsStaticDist`: static adversary noise model.
* `Papers.toc_v006a006.IsClairvoyantDist`: clairvoyant adversary noise model.
* `Papers.toc_v006a006.IsMonotoneUp`, `IsMonotoneDown`: upward/downward monotonicity in noise.

## Main results

* `Papers.toc_v006a006.lemma_2_1_counterexample`: counterexample to the literal downward-closed
  wording of Lemma 2.1.
* `Papers.toc_v006a006.lemma_2_1_repaired`: repaired Lemma 2.1 for upward-closed events.
* `Papers.toc_v006a006.clairvoyant_majority_error_le`: majority-vote error bound under any
  clairvoyant adversary.
-/

public section

namespace Papers.toc_v006a006

open scoped unitInterval
open Cslib.Probability.PMF

/-! ### Clamped Bernoulli Coin and Finite Noise Distributions -/

/-- Clamp a real number `p` into the unit interval `[0, 1]`. -/
noncomputable def clampUnit (p : ℝ) : I :=
  ⟨max 0 (min 1 p), le_max_left 0 _, max_le zero_le_one (min_le_left 1 p)⟩

theorem clampUnit_val_of_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (clampUnit p : ℝ) = p := by
  simp [clampUnit, min_eq_right hp1, max_eq_right hp0]

/-- Bernoulli `PMF` on `Bool` returning `true` with probability `p` (for `p ∈ [0, 1]`). -/
noncomputable def bernoulliPMF (p : ℝ) : PMF Bool :=
  Cslib.Probability.PMF.coin (clampUnit p)

theorem bernoulliPMF_apply_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p true).toReal = p := by
  rw [bernoulliPMF, coin_apply_toReal]
  simp [clampUnit_val_of_mem hp0 hp1]

theorem bernoulliPMF_apply_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p false).toReal = 1 - p := by
  rw [bernoulliPMF, coin_apply_toReal]
  simp [clampUnit_val_of_mem hp0 hp1]

theorem bernoulliPMF_apply_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (bernoulliPMF p b).toReal = if b then p else 1 - p := by
  cases b
  · simp [bernoulliPMF_apply_false hp0 hp1]
  · simp [bernoulliPMF_apply_true hp0 hp1]

/-- The i.i.d. random noise distribution on a finite set of sites `S` with parameter `ε`. -/
noncomputable def randomDist (S : Type*) [Fintype S] (ε : ℝ) : PMF (S → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : S => bernoulliPMF ε)

/-- Pointwise mass of `randomDist S ε`. -/
theorem randomDist_apply (S : Type*) [Fintype S] (ε : ℝ) (η : S → Bool) :
    randomDist S ε η = ∏ s : S, bernoulliPMF ε (η s) := by
  simp [randomDist, pi_apply]

/-- A distribution on `S → Bool` belongs to the static adversary model with parameter `ε` if its
coordinates are mutually independent Bernoulli variables with probabilities in `[0, ε]`. -/
def IsStaticDist {S : Type*} [Fintype S] (ε : ℝ) (μ : PMF (S → Bool)) : Prop :=
  ∃ p : S → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ ε) ∧
    μ = Cslib.Probability.PMF.pi (fun s => bernoulliPMF (p s))

/-- A distribution on `S → Bool` belongs to the clairvoyant adversary model with parameter `ε` if
for every site `s` and every pair of noise assignments agreeing off `s` with `η₀ s = false` and
`η₁ s = true`, the conditional probability bound `(1 - ε) * μ(η₁) ≤ ε * μ(η₀)` holds. -/
def IsClairvoyantDist {S : Type*} (ε : ℝ) (μ : PMF (S → Bool)) : Prop :=
  ∀ (s : S) (η₀ η₁ : S → Bool),
    η₀ s = false → η₁ s = true → (∀ s', s' ≠ s → η₀ s' = η₁ s') →
    (1 - ε) * (μ η₁).toReal ≤ ε * (μ η₀).toReal

/-- Update-based form of `IsClairvoyantDist`. -/
theorem IsClairvoyantDist.update {S : Type*} [DecidableEq S] {ε : ℝ} {μ : PMF (S → Bool)}
    (hμ : IsClairvoyantDist ε μ) (s : S) (η : S → Bool) :
    (1 - ε) * (μ (Function.update η s true)).toReal ≤
      ε * (μ (Function.update η s false)).toReal :=
  hμ s (Function.update η s false) (Function.update η s true)
    (by simp) (by simp) (fun s' hne => by simp [Function.update_of_ne hne])

/-- Equivalent conditional-probability form of `IsClairvoyantDist`:
`μ(η₁) ≤ ε * (μ(η₀) + μ(η₁))` whenever `η₀, η₁` differ only at site `s`. -/
theorem isClairvoyantDist_iff_cond {S : Type*} {ε : ℝ} {μ : PMF (S → Bool)} :
    IsClairvoyantDist ε μ ↔
      ∀ (s : S) (η₀ η₁ : S → Bool),
        η₀ s = false → η₁ s = true → (∀ s', s' ≠ s → η₀ s' = η₁ s') →
        (μ η₁).toReal ≤ ε * ((μ η₀).toReal + (μ η₁).toReal) := by
  constructor <;> intro h s η₀ η₁ h0 h1 hne <;> linarith [h s η₀ η₁ h0 h1 hne]

/-- The random noise distribution is a static adversary distribution. -/
theorem isStaticDist_randomDist {S : Type*} [Fintype S] {ε : ℝ} (hε0 : 0 ≤ ε) :
    IsStaticDist ε (randomDist S ε) :=
  ⟨fun _ => ε, fun _ => ⟨hε0, le_rfl⟩, rfl⟩

/-- Every static adversary distribution is a clairvoyant adversary distribution. -/
theorem IsStaticDist.isClairvoyantDist {S : Type*} [Fintype S] {ε : ℝ} {μ : PMF (S → Bool)}
    (hε1 : ε ≤ 1) (h : IsStaticDist ε μ) : IsClairvoyantDist ε μ := by
  classical
  rcases h with ⟨p, hp, rfl⟩
  intro s η₀ η₁ h0 h1 hagree
  simp only [pi_apply, ENNReal.toReal_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  have hprod :
      ∏ i ∈ Finset.univ.erase s, (bernoulliPMF (p i) (η₁ i)).toReal =
      ∏ i ∈ Finset.univ.erase s, (bernoulliPMF (p i) (η₀ i)).toReal := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hagree i (Finset.mem_erase.mp hi).1]
  rw [hprod, h0, h1]
  have hp0 : 0 ≤ p s := (hp s).1
  have hp1 : p s ≤ 1 := le_trans (hp s).2 hε1
  have hps : p s ≤ ε := (hp s).2
  rw [bernoulliPMF_apply_true hp0 hp1, bernoulliPMF_apply_false hp0 hp1]
  have hnn : 0 ≤ ∏ i ∈ Finset.univ.erase s, (bernoulliPMF (p i) (η₀ i)).toReal :=
    Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hcoeff : (1 - ε) * p s ≤ ε * (1 - p s) := by nlinarith
  nlinarith

/-- The random noise distribution is a clairvoyant adversary distribution. -/
theorem isClairvoyantDist_randomDist {S : Type*} [Fintype S] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : IsClairvoyantDist ε (randomDist S ε) :=
  (isStaticDist_randomDist hε0).isClairvoyantDist hε1

/-- Marginalizing a clairvoyant distribution along any injective map of sites preserves
`IsClairvoyantDist`. -/
theorem IsClairvoyantDist.map_restrict {S₁ S : Type*} [Finite S₁] [Finite S]
    {ε : ℝ} {μ : PMF (S → Bool)} (hμ : IsClairvoyantDist ε μ) (e : S₁ ↪ S) :
    IsClairvoyantDist ε (μ.map (fun η s₁ => η (e s₁))) := by
  classical
  let _ := Fintype.ofFinite S₁
  let _ := Fintype.ofFinite S
  intro s₁ y₀ y₁ hy0 hy1 hagree
  have hmap (y : S₁ → Bool) :
      ((μ.map (fun η s₁ => η (e s₁))) y).toReal =
        ∑ η ∈ Finset.univ.filter (fun η : S → Bool => (fun j => η (e j)) = y),
          (μ η).toReal := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun η _ => by split_ifs <;> simp [PMF.apply_ne_top])]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases h : (fun j => η (e j)) = y
    · simp [h]
    · simp [Ne.symm h, h]
  rw [hmap y₁, hmap y₀, Finset.mul_sum, Finset.mul_sum]
  have hreindex :
      ∑ η ∈ Finset.univ.filter (fun η : S → Bool => (fun j => η (e j)) = y₁),
        ε * (μ (Function.update η (e s₁) false)).toReal =
      ∑ η' ∈ Finset.univ.filter (fun η : S → Bool => (fun j => η (e j)) = y₀),
        ε * (μ η').toReal := by
    refine Finset.sum_bij (fun η _ => Function.update η (e s₁) false) ?_ ?_ ?_ ?_
    · intro η hη
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
      funext j
      by_cases hj : j = s₁
      · subst hj; simp [hy0]
      · have hne : e j ≠ e s₁ := fun he => hj (e.injective he)
        rw [Function.update_of_ne hne, hagree j hj]
        exact congrFun hη j
    · intro ηa hηa ηb hηb heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hηa hηb
      funext s
      by_cases hs : s = e s₁
      · subst hs
        have ha := congrFun hηa s₁
        have hb := congrFun hηb s₁
        rw [ha, hb]
      · have := congrFun heq s
        rwa [Function.update_of_ne hs, Function.update_of_ne hs] at this
    · intro η' hη'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη'
      refine ⟨Function.update η' (e s₁) true, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        funext j
        by_cases hj : j = s₁
        · subst hj; simp [hy1]
        · have hne : e j ≠ e s₁ := fun he => hj (e.injective he)
          rw [Function.update_of_ne hne, ← hagree j hj]
          exact congrFun hη' j
      · funext s
        by_cases hs : s = e s₁
        · subst hs
          have h1 := congrFun hη' s₁
          simp [h1, hy0]
        · simp [Function.update_of_ne hs]
    · intro _ _; rfl
  rw [← hreindex]
  refine Finset.sum_le_sum fun η hη => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη
  have hself : Function.update η (e s₁) true = η := by
    have h1 := congrFun hη s₁
    exact Function.update_eq_self_iff.mpr (by rw [h1, hy1])
  simpa [hself] using hμ.update (e s₁) η

/-- Conditioning a clairvoyant distribution on a fixed assignment to a disjoint subset of sites
preserves `IsClairvoyantDist` on the remaining sites. -/
theorem IsClairvoyantDist.filter_disjoint {S₁ S₂ S : Type*} [Finite S₁] [Finite S₂] [Finite S]
    {ε : ℝ} {μ : PMF (S → Bool)} (hμ : IsClairvoyantDist ε μ)
    (e₁ : S₁ ↪ S) (e₂ : S₂ ↪ S) (hdisj : ∀ s₁ s₂, e₁ s₁ ≠ e₂ s₂)
    (y₂ : S₂ → Bool)
    (hpos : ∃ η ∈ {η : S → Bool | (fun j => η (e₂ j)) = y₂}, η ∈ μ.support) :
    IsClairvoyantDist ε
      ((μ.filter {η : S → Bool | (fun j => η (e₂ j)) = y₂} hpos).map
        (fun η s₁ => η (e₁ s₁))) := by
  classical
  let _ := Fintype.ofFinite S₁
  let _ := Fintype.ofFinite S₂
  let _ := Fintype.ofFinite S
  set E : Set (S → Bool) := {η : S → Bool | (fun j => η (e₂ j)) = y₂}
  have hP_pos : 0 < (μ.toOuterMeasure E).toReal :=
    (toOuterMeasure_toReal_pos_iff μ E).mpr hpos
  intro s₁ y₀ y₁ hy0 hy1 hagree
  have hmap (y : S₁ → Bool) :
      (((μ.filter E hpos).map (fun η s₁ => η (e₁ s₁))) y).toReal =
        (∑ η ∈ Finset.univ.filter (fun η : S → Bool =>
            (fun j => η (e₂ j)) = y₂ ∧ (fun j => η (e₁ j)) = y),
          (μ η).toReal) / (μ.toOuterMeasure E).toReal := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun η _ => by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
    rw [Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases h2 : (fun j => η (e₁ j)) = y
    · have h2' : y = fun j => η (e₁ j) := h2.symm
      rw [ite_eq_left h2', filter_apply_toReal μ E hpos η]
      by_cases h1 : (fun j => η (e₂ j)) = y₂
      · have hE : η ∈ E := h1
        simp [h1, h2, hE]
      · have hE : η ∉ E := h1
        simp [h1, h2, hE]
    · have h2' : y ≠ fun j => η (e₁ j) := Ne.symm h2
      simp [h2, h2']
  rw [hmap y₁, hmap y₀, ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hP_pos.le
  rw [Finset.mul_sum, Finset.mul_sum]
  have hreindex :
      ∑ η ∈ Finset.univ.filter (fun η : S → Bool =>
          (fun j => η (e₂ j)) = y₂ ∧ (fun j => η (e₁ j)) = y₁),
        ε * (μ (Function.update η (e₁ s₁) false)).toReal =
      ∑ η' ∈ Finset.univ.filter (fun η : S → Bool =>
          (fun j => η (e₂ j)) = y₂ ∧ (fun j => η (e₁ j)) = y₀),
        ε * (μ η').toReal := by
    refine Finset.sum_bij (fun η _ => Function.update η (e₁ s₁) false) ?_ ?_ ?_ ?_
    · intro η hη
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
      refine ⟨?_, ?_⟩
      · funext j
        rw [Function.update_of_ne (hdisj s₁ j).symm]
        exact congrFun hη.1 j
      · funext j
        by_cases hj : j = s₁
        · subst hj; simp [hy0]
        · have hne : e₁ j ≠ e₁ s₁ := fun h => hj (e₁.injective h)
          rw [Function.update_of_ne hne, hagree j hj]
          exact congrFun hη.2 j
    · intro ηa hηa ηb hηb heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hηa hηb
      funext s
      by_cases hs : s = e₁ s₁
      · subst hs
        have ha := congrFun hηa.2 s₁
        have hb := congrFun hηb.2 s₁
        rw [ha, hb]
      · have := congrFun heq s
        rwa [Function.update_of_ne hs, Function.update_of_ne hs] at this
    · intro η' hη'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη'
      refine ⟨Function.update η' (e₁ s₁) true, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · funext j
          rw [Function.update_of_ne (hdisj s₁ j).symm]
          exact congrFun hη'.1 j
        · funext j
          by_cases hj : j = s₁
          · subst hj; simp [hy1]
          · have hne : e₁ j ≠ e₁ s₁ := fun h => hj (e₁.injective h)
            rw [Function.update_of_ne hne, ← hagree j hj]
            exact congrFun hη'.2 j
      · funext s
        by_cases hs : s = e₁ s₁
        · subst hs
          have h1 := congrFun hη'.2 s₁
          simp [h1, hy0]
        · simp [Function.update_of_ne hs]
    · intro _ _; rfl
  rw [← hreindex]
  refine Finset.sum_le_sum fun η hη => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη
  have hself : Function.update η (e₁ s₁) true = η := by
    have h1 := congrFun hη.2 s₁
    exact Function.update_eq_self_iff.mpr (by rw [h1, hy1])
  simpa [hself] using hμ.update (e₁ s₁) η

/-! ### Lemma 2.1: Monotonicity with Respect to Noise -/

/-- Upward-closed (noise-increasing) event: flipping any noise bit from `false` to `true`
preserves membership in `B`. -/
def IsMonotoneUp {S : Type*} (B : Set (S → Bool)) : Prop :=
  ∀ ⦃η₁ η₂ : S → Bool⦄, η₁ ∈ B → (∀ s, η₁ s = true → η₂ s = true) → η₂ ∈ B

/-- Downward-closed (noise-decreasing) event: flipping any noise bit from `true` to `false`
preserves membership in `B` (the literal wording in Section 2.1 of Goyal–Saks). -/
def IsMonotoneDown {S : Type*} (B : Set (S → Bool)) : Prop :=
  ∀ ⦃η₁ η₂ : S → Bool⦄, η₁ ∈ B → (∀ s, η₂ s = true → η₁ s = true) → η₂ ∈ B

/-- Counterexample to the literal downward-closed wording of Lemma 2.1:
on `S = Unit` with `ε = 1/4`, the event `B = {η | η () = false}` is downward-closed and has
probability `3/4` under random noise, but probability `1 > 3/4` under the noiseless clairvoyant
adversary. -/
theorem lemma_2_1_counterexample :
    ∃ (B : Set (Unit → Bool)) (μ : PMF (Unit → Bool)),
      IsMonotoneDown B ∧
      IsClairvoyantDist (1 / 4 : ℝ) μ ∧
      ((randomDist Unit (1 / 4 : ℝ)).toOuterMeasure B).toReal = 3 / 4 ∧
      (μ.toOuterMeasure B).toReal = 1 := by
  let B : Set (Unit → Bool) := {η | η () = false}
  let μ : PMF (Unit → Bool) := PMF.pure (fun _ => false)
  refine ⟨B, μ, ?_, ?_, ?_, ?_⟩
  · intro η₁ η₂ h₁ hle
    change η₂ () = false
    cases h : η₂ ()
    · rfl
    · have := hle () h
      simp only [B, Set.mem_ofPred_eq] at h₁
      rw [this] at h₁
      exact absurd h₁ (by decide)
  · intro s η₀ η₁ _ h1 _
    have hneq : η₁ ≠ (fun _ => false) := by
      intro heq
      have := congrFun heq s
      rw [h1] at this
      exact absurd this (by decide)
    have hzero : (μ η₁).toReal = 0 := by
      simp [μ, PMF.pure_apply, hneq]
    rw [hzero, mul_zero]
    exact mul_nonneg (by norm_num) ENNReal.toReal_nonneg
  · rw [toOuterMeasure_apply_toReal]
    rw [Finset.sum_eq_single (fun _ => false)]
    · have hmem : (fun _ : Unit => false) ∈ B := rfl
      rw [ite_eq_left hmem, randomDist, pi_apply, Fintype.prod_unique,
        bernoulliPMF_apply_false (by norm_num) (by norm_num)]
      norm_num
    · intro η _ hne
      have hnot : η ∉ B := by
        intro hmem
        apply hne
        funext u
        cases u
        exact hmem
      exact ite_eq_right hnot
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [toOuterMeasure_apply_toReal]
    rw [Finset.sum_eq_single (fun _ => false)]
    · have hmem : (fun _ : Unit => false) ∈ B := rfl
      rw [ite_eq_left hmem]
      simp [μ]
    · intro η _ hne
      simp [μ, PMF.pure_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Repaired **Lemma 2.1** (general finite-domain form): for any upward-closed (noise-increasing)
event `B` on `S → Bool` and any clairvoyant adversary distribution `μ` with parameter `ε ∈ [0, 1]`,
`Pr_μ[B] ≤ Pr_{random(ε)}[B]`. -/
theorem clairvoyant_le_random_of_monotoneUp :
    ∀ (n : ℕ) {S : Type*} [Fintype S] (_hcard : Fintype.card S = n)
      {ε : ℝ} (_hε0 : 0 ≤ ε) (_hε1 : ε ≤ 1)
      {μ : PMF (S → Bool)} (_hμ : IsClairvoyantDist ε μ)
      {B : Set (S → Bool)} (_hB : IsMonotoneUp B),
      (μ.toOuterMeasure B).toReal ≤ ((randomDist S ε).toOuterMeasure B).toReal
  | 0, S, _, hcard, ε, _, _, μ, _, B, _ => by
    classical
    have hempty : IsEmpty S := Fintype.card_eq_zero_iff.mp hcard
    have hsub : Subsingleton (S → Bool) := inferInstance
    let η₀ : S → Bool := fun s => hempty.elim s
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
    by_cases hmem : η₀ ∈ B
    · have hall : ∀ η : S → Bool, η ∈ B := fun η => by rwa [Subsingleton.elim η η₀]
      simp only [hall, ↓reduceIte, sum_toReal, le_refl]
    · have hnone : ∀ η : S → Bool, η ∉ B := fun η => by rwa [Subsingleton.elim η η₀]
      simp only [hnone, ↓reduceIte, Finset.sum_const_zero, le_refl]
  | n + 1, S, _, hcard, ε, hε0, hε1, μ, hμ, B, hB => by
    classical
    have hne : Nonempty S := Fintype.card_pos_iff.mp (by omega)
    let s₀ : S := Classical.arbitrary S
    let S' := {s : S // s ≠ s₀}
    have hcard' : Fintype.card S' = n := by
      have h1 : Fintype.card {s : S // s ≠ s₀} = Fintype.card S - Fintype.card {s : S // s = s₀} :=
        Fintype.card_subtype_compl (fun s : S => s = s₀)
      have h2 : Fintype.card {s : S // s = s₀} = 1 := Fintype.card_unique
      change Fintype.card {s : S // s ≠ s₀} = n
      omega
    let e : S' ↪ S := Function.Embedding.subtype _
    let ext (y : S' → Bool) (b : Bool) : S → Bool :=
      fun s => if hs : s = s₀ then b else y ⟨s, hs⟩
    let B₀ : Set (S' → Bool) := {y | ext y false ∈ B}
    let B₁ : Set (S' → Bool) := {y | ext y true ∈ B}
    have hB₀_sub : B₀ ⊆ B₁ := by
      intro y hy
      refine hB hy fun s hs => ?_
      by_cases h : s = s₀
      · subst h; simp [ext]
      · simpa [ext, h] using hs
    have hB₀_up : IsMonotoneUp B₀ := by
      intro y₁ y₂ hy₁ hle
      refine hB hy₁ fun s hs => ?_
      by_cases h : s = s₀
      · subst h; simp [ext] at hs
      · simpa [ext, h] using hle ⟨s, h⟩ (by simpa [ext, h] using hs)
    have hB₁_up : IsMonotoneUp B₁ := by
      intro y₁ y₂ hy₁ hle
      refine hB hy₁ fun s hs => ?_
      by_cases h : s = s₀
      · subst h; simp [ext]
      · simpa [ext, h] using hle ⟨s, h⟩ (by simpa [ext, h] using hs)
    let μ' : PMF (S' → Bool) := μ.map (fun η j => η (e j))
    have hμ' : IsClairvoyantDist ε μ' := hμ.map_restrict e
    let equiv : (S → Bool) ≃ (S' → Bool) × Bool :=
      { toFun := fun η => (fun j => η j.1, η s₀)
        invFun := fun p => ext p.1 p.2
        left_inv := fun η => by
          funext s
          by_cases h : s = s₀
          · subst h; simp [ext]
          · simp [ext, h]
        right_inv := fun ⟨y, b⟩ => by
          ext j
          · simp [ext, j.2]
          · simp [ext] }
    have hrest (y : S' → Bool) (b : Bool) : (fun j : S' => ext y b (e j)) = y := by
      funext j
      change (if hs : j.1 = s₀ then b else y ⟨j.1, hs⟩) = y j
      rw [dite_eq_right j.2]
    have hμ'_apply (y : S' → Bool) :
        (μ' y).toReal = (μ (ext y false)).toReal + (μ (ext y true)).toReal := by
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun η _ => by split_ifs <;> simp [PMF.apply_ne_top])]
      rw [← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
      simp only [equiv, Equiv.coe_fn_symm_mk]
      rw [Finset.sum_eq_single y]
      · rw [Fintype.sum_bool]
        rw [ite_eq_left (hrest y false).symm, ite_eq_left (hrest y true).symm, add_comm]
      · intro y' _ hne'
        rw [Fintype.sum_bool]
        have h1 : y ≠ fun j : S' => ext y' false (e j) := by rw [hrest]; exact hne'.symm
        have h2 : y ≠ fun j : S' => ext y' true (e j) := by rw [hrest]; exact hne'.symm
        rw [ite_eq_right h1, ite_eq_right h2]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcond_y (y : S' → Bool) :
        (μ (ext y true)).toReal ≤ ε * (μ' y).toReal := by
      have hc := (isClairvoyantDist_iff_cond.mp hμ) s₀ (ext y false) (ext y true)
        (by simp [ext]) (by simp [ext]) (fun s hne => by simp [ext, hne])
      rwa [hμ'_apply y]
    have hLHS :
        (μ.toOuterMeasure B).toReal ≤
          (1 - ε) * (μ'.toOuterMeasure B₀).toReal + ε * (μ'.toOuterMeasure B₁).toReal := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
      rw [← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
      simp only [equiv, Equiv.coe_fn_symm_mk]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [Fintype.sum_bool]
      by_cases hy0 : y ∈ B₀
      · have hy1 : y ∈ B₁ := hB₀_sub hy0
        have hy0' : ext y false ∈ B := hy0
        have hy1' : ext y true ∈ B := hy1
        rw [ite_eq_left hy0, ite_eq_left hy1, ite_eq_left hy0', ite_eq_left hy1']
        have := hμ'_apply y
        linarith
      · by_cases hy1 : y ∈ B₁
        · have hy0' : ext y false ∉ B := hy0
          have hy1' : ext y true ∈ B := hy1
          rw [ite_eq_right hy0, ite_eq_left hy1, ite_eq_right hy0', ite_eq_left hy1']
          have := hcond_y y
          linarith
        · have hy0' : ext y false ∉ B := hy0
          have hy1' : ext y true ∉ B := hy1
          rw [ite_eq_right hy0, ite_eq_right hy1, ite_eq_right hy0', ite_eq_right hy1']
          simp
    have hRHS :
        ((randomDist S ε).toOuterMeasure B).toReal =
          (1 - ε) * ((randomDist S' ε).toOuterMeasure B₀).toReal +
          ε * ((randomDist S' ε).toOuterMeasure B₁).toReal := by
      rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
      rw [← Equiv.sum_comp equiv.symm, Fintype.sum_prod_type]
      simp only [equiv, Equiv.coe_fn_symm_mk]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_bool]
      have hfact (b : Bool) :
          (randomDist S ε (ext y b)).toReal =
            (bernoulliPMF ε b).toReal * (randomDist S' ε y).toReal := by
        simp only [randomDist, pi_apply, ENNReal.toReal_prod]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
        have hself : ext y b s₀ = b := by simp [ext]
        rw [hself]
        congr 1
        refine Finset.prod_bij (fun s hs => ⟨s, (Finset.mem_erase.mp hs).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun s hs => by simp [ext, (Finset.mem_erase.mp hs).1])
      rw [hfact true, hfact false, bernoulliPMF_apply_true hε0 hε1,
        bernoulliPMF_apply_false hε0 hε1]
      by_cases hy0 : y ∈ B₀
      · have hy1 : y ∈ B₁ := hB₀_sub hy0
        have hy0' : ext y false ∈ B := hy0
        have hy1' : ext y true ∈ B := hy1
        rw [ite_eq_left hy0, ite_eq_left hy1, ite_eq_left hy0', ite_eq_left hy1']
        ring
      · by_cases hy1 : y ∈ B₁
        · have hy0' : ext y false ∉ B := hy0
          have hy1' : ext y true ∈ B := hy1
          rw [ite_eq_right hy0, ite_eq_left hy1, ite_eq_right hy0', ite_eq_left hy1']
          ring
        · have hy0' : ext y false ∉ B := hy0
          have hy1' : ext y true ∉ B := hy1
          rw [ite_eq_right hy0, ite_eq_right hy1, ite_eq_right hy0', ite_eq_right hy1']
          simp
    have ih₀ := clairvoyant_le_random_of_monotoneUp n hcard' hε0 hε1 hμ' hB₀_up
    have ih₁ := clairvoyant_le_random_of_monotoneUp n hcard' hε0 hε1 hμ' hB₁_up
    rw [hRHS]
    have h1 : (1 - ε) * (μ'.toOuterMeasure B₀).toReal ≤
        (1 - ε) * ((randomDist S' ε).toOuterMeasure B₀).toReal :=
      mul_le_mul_of_nonneg_left ih₀ (by linarith)
    have h2 : ε * (μ'.toOuterMeasure B₁).toReal ≤
        ε * ((randomDist S' ε).toOuterMeasure B₁).toReal :=
      mul_le_mul_of_nonneg_left ih₁ hε0
    linarith

/-- Convenient wrapper for repaired Lemma 2.1 without explicit cardinality argument. -/
theorem lemma_2_1_repaired {S : Type*} [Fintype S] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {μ : PMF (S → Bool)} (hμ : IsClairvoyantDist ε μ)
    {B : Set (S → Bool)} (hB : IsMonotoneUp B) :
    (μ.toOuterMeasure B).toReal ≤ ((randomDist S ε).toOuterMeasure B).toReal :=
  clairvoyant_le_random_of_monotoneUp (Fintype.card S) rfl hε0 hε1 hμ hB

/-! ### Majority-Vote Error Bounds -/

/-- Under i.i.d. `Bernoulli(ε)` noise (`0 ≤ ε < 1/2`), the probability that at least half of `k`
bits are `true` is at most `(2 * √(ε * (1 - ε))) ^ k`. -/
theorem random_majority_error_le {k : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2) :
    ((randomDist (Fin k) ε).toOuterMeasure
      {η | k ≤ 2 * (Finset.univ.filter fun i => η i = true).card}).toReal ≤
      (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
  classical
  rcases eq_or_lt_of_le hε0 with rfl | hε_pos
  · cases k with
    | zero =>
      rw [pow_zero]
      exact (ENNReal.toReal_le_toReal (toOuterMeasure_ne_top _ _) ENNReal.one_ne_top).mpr
        (toOuterMeasure_le_one _ _)
    | succ k' =>
      have h0 : ((randomDist (Fin (k' + 1)) 0).toOuterMeasure
          {η | k' + 1 ≤ 2 * (Finset.univ.filter fun i => η i = true).card}).toReal = 0 := by
        rw [toOuterMeasure_apply_toReal]
        refine Finset.sum_eq_zero fun η _ => ?_
        split_ifs with hmem
        · simp only [Set.mem_ofPred_eq] at hmem
          have hne : (Finset.univ.filter fun i => η i = true).Nonempty :=
            Finset.card_pos.mp (by omega)
          obtain ⟨i, hi⟩ := hne
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [randomDist, pi_apply, ENNReal.toReal_prod]
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          rw [hi, bernoulliPMF_apply_true le_rfl zero_le_one]
        · rfl
      rw [h0]
      positivity
  · have hε1 : ε ≤ 1 := by linarith
    have h1m_pos : 0 < 1 - ε := by linarith
    set lam : ℝ := (1 - ε) / ε
    have hlam_gt : 1 < lam := by
      rw [one_lt_div hε_pos]
      linarith
    have hlam_pos : 0 < lam := by linarith
    set cnt : (Fin k → Bool) → ℕ := fun η => (Finset.univ.filter fun i => η i = true).card
    have hE :
        ∑ η : Fin k → Bool, (randomDist (Fin k) ε η).toReal * lam ^ (cnt η) =
          (2 * (1 - ε)) ^ k := by
      have hterm (η : Fin k → Bool) :
          (randomDist (Fin k) ε η).toReal * lam ^ (cnt η) =
            ∏ i : Fin k, ((bernoulliPMF ε (η i)).toReal * if η i = true then lam else 1) := by
        simp only [randomDist, pi_apply, ENNReal.toReal_prod, Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.prod_filter, Finset.prod_const]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) =>
        (bernoulliPMF ε b).toReal * if b = true then lam else 1)]
      have hfac :
          ∑ b : Bool, (bernoulliPMF ε b).toReal * (if b = true then lam else 1) =
            2 * (1 - ε) := by
        rw [Fintype.sum_bool]
        simp only [bernoulliPMF_apply_true hε0 hε1, bernoulliPMF_apply_false hε0 hε1,
          ↓reduceIte, Bool.false_eq_true, mul_one, lam]
        field_simp
        ring
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hfac]
    have hmarkov :
        lam ^ ((k : ℝ) / 2) *
          ((randomDist (Fin k) ε).toOuterMeasure {η | k ≤ 2 * cnt η}).toReal ≤
            (2 * (1 - ε)) ^ k := by
      rw [toOuterMeasure_apply_toReal, Finset.mul_sum, ← hE]
      refine Finset.sum_le_sum fun η _ => ?_
      split_ifs with hmem
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hk_le : (k : ℝ) / 2 ≤ (cnt η : ℝ) := by
          have : (k : ℝ) ≤ 2 * (cnt η : ℝ) := by exact_mod_cast hmem
          linarith
        rw [← Real.rpow_natCast lam (cnt η)]
        exact Real.rpow_le_rpow_of_exponent_le hlam_gt.le hk_le
      · rw [mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hlam_pos.le _)
    have hbase :
        (2 * (1 - ε)) ^ k / lam ^ ((k : ℝ) / 2) = (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
      rw [← Real.rpow_natCast (2 * (1 - ε)) k, ← Real.rpow_natCast (2 * Real.sqrt (ε * (1 - ε))) k]
      have h1 : lam ^ ((k : ℝ) / 2) = (Real.sqrt lam) ^ (k : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam_pos.le]
        ring_nf
      rw [h1, ← Real.div_rpow (by positivity) (Real.sqrt_nonneg lam)]
      congr 1
      have hsq : Real.sqrt lam = Real.sqrt (1 - ε) / Real.sqrt ε :=
        Real.sqrt_div h1m_pos.le ε
      rw [hsq, div_div_eq_mul_div, Real.sqrt_mul hε0]
      have hsq_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr h1m_pos
      have hsq_mul : Real.sqrt (1 - ε) * Real.sqrt (1 - ε) = 1 - ε :=
        Real.mul_self_sqrt h1m_pos.le
      field_simp
      nlinarith [hsq_mul]
    rw [← hbase, le_div_iff₀ (Real.rpow_pos_of_pos hlam_pos _), mul_comm]
    exact hmarkov

/-- Under ANY clairvoyant adversary with parameter `ε ∈ [0, 1/2)`, the probability that at least
half of `k` bits are `true` is at most `(2 * √(ε * (1 - ε))) ^ k`. -/
theorem clairvoyant_majority_error_le {k : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2)
    {μ : PMF (Fin k → Bool)} (hμ : IsClairvoyantDist ε μ) :
    (μ.toOuterMeasure
      {η | k ≤ 2 * (Finset.univ.filter fun i => η i = true).card}).toReal ≤
      (2 * Real.sqrt (ε * (1 - ε))) ^ k := by
  have hup : IsMonotoneUp {η : Fin k → Bool |
      k ≤ 2 * (Finset.univ.filter fun i => η i = true).card} := by
    intro η₁ η₂ h₁ hle
    have hsub : (Finset.univ.filter fun i => η₁ i = true) ⊆
        (Finset.univ.filter fun i => η₂ i = true) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hle i hi
    have hcard := Finset.card_le_card hsub
    exact le_trans h₁ (Nat.mul_le_mul_left 2 hcard)
  exact le_trans (lemma_2_1_repaired hε0 (by linarith) hμ hup)
    (random_majority_error_le hε0 hε_half)

/-- The base constant `2 * √(ε * (1 - ε))` is strictly less than `1` for `0 ≤ ε < 1/2`. -/
theorem two_mul_sqrt_mul_one_sub_lt_one {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε < 1 / 2) :
    2 * Real.sqrt (ε * (1 - ε)) < 1 := by
  have hsq : 4 * (ε * (1 - ε)) < 1 := by nlinarith
  have hnn : 0 ≤ ε * (1 - ε) := mul_nonneg hε0 (by linarith)
  have hlt : Real.sqrt (ε * (1 - ε)) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  linarith

end Papers.toc_v006a006
